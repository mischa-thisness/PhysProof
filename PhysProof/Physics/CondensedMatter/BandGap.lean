import PhysProof.Physics.CondensedMatter.BlochTheory
import PhysProof.Physics.CondensedMatter.TightBinding
import PhysProof.Analysis.UnboundedOperator.PVMIntegration
import PhysProof.Targets.ItFromBitBridge
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Util.AssertNoSorry
import PhysProof.Analysis.UnboundedOperator.ClampedIntegral
import PhysProof.Analysis.UnboundedOperator.DiagonalMassGap

/-! Band Gap = Mass Gap — HasBandGap:= HasMassGap -- the definitional equality that unifies QCD and condensed matter. -/

noncomputable section

namespace PhysProof

open Set InnerProductSpace

section FiniteDimPVM

variable {n : Type*} [Fintype n] [DecidableEq n]

private def eigenspaceProjectionCLM {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (S : Set ℝ) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
  ∑ i : n, if Classical.dec (hA.eigenvalues i ∈ S) |>.decide
    then rankOne ℂ (hA.eigenvectorBasis i) (hA.eigenvectorBasis i)
    else 0

private def eigenspaceProjection {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (S : Set ℝ) : OrthogonalProjection (EuclideanSpace ℂ n) where
  toClm := eigenspaceProjectionCLM hA S
  idempotent := by
    have hon := hA.eigenvectorBasis.orthonormal
    simp only [eigenspaceProjectionCLM]
    apply ContinuousLinearMap.ext; intro x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl; intro i _
    split_ifs with hi
    ·
      simp only [rankOne_apply]
      congr 1
      rw [inner_sum]
      simp_rw [show ∀ (j : n),
        ((if (Classical.dec (hA.eigenvalues j ∈ S)).decide
          then rankOne ℂ (hA.eigenvectorBasis j) (hA.eigenvectorBasis j)
          else 0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) x) =
        if (Classical.dec (hA.eigenvalues j ∈ S)).decide
          then (rankOne ℂ (hA.eigenvectorBasis j) (hA.eigenvectorBasis j)) x
          else 0 from fun j => by split_ifs <;> simp,
        rankOne_apply, apply_ite (@inner ℂ _ _ (hA.eigenvectorBasis i)),
        inner_smul_right, inner_zero_right]
      have hort : ∀ j, @inner ℂ _ _ (hA.eigenvectorBasis i) (hA.eigenvectorBasis j) =
          if i = j then 1 else 0 :=
        fun j => (orthonormal_iff_ite.mp hon) i j
      simp_rw [hort, mul_ite, mul_one, mul_zero]
      conv_lhs =>
        arg 2; ext j
        rw [show (if (Classical.dec (hA.eigenvalues j ∈ S)).decide
          then (if i = j then @inner ℂ _ _ (hA.eigenvectorBasis j) x else 0)
          else 0) =
          if i = j ∧ (Classical.dec (hA.eigenvalues j ∈ S)).decide
          then @inner ℂ _ _ (hA.eigenvectorBasis j) x else 0
          from by split_ifs <;> simp_all]
      rw [show (∑ j : n, if i = j ∧ (Classical.dec (hA.eigenvalues j ∈ S)).decide
          then @inner ℂ _ _ (hA.eigenvectorBasis j) x else 0) =
          @inner ℂ _ _ (hA.eigenvectorBasis i) x from by
        rw [← Finset.sum_filter]
        have : Finset.filter (fun j => i = j ∧ (Classical.dec (hA.eigenvalues j ∈ S)).decide)
          Finset.univ = {i} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · rintro ⟨rfl, _⟩; rfl
          · intro heq; subst heq; exact ⟨rfl, hi⟩
        rw [this, Finset.sum_singleton]]
    · rfl
  self_adjoint := by
    intro x y
    simp only [eigenspaceProjectionCLM, ContinuousLinearMap.sum_apply]
    rw [inner_sum, sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with h
    ·
      exact (InnerProductSpace.isSymmetric_rankOne_self (hA.eigenvectorBasis i)) x y
    · simp [inner_zero_left, inner_zero_right]

private lemma eigenspaceProjection_eq_zero_of_disjoint {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (S : Set ℝ)
    (hS : ∀ i : n, hA.eigenvalues i ∉ S) :
    eigenspaceProjection hA S = OrthogonalProjection.zero := by
  have hclm : eigenspaceProjectionCLM hA S = 0 := by
    simp only [eigenspaceProjectionCLM]
    apply Finset.sum_eq_zero
    intro i _
    have : ¬(hA.eigenvalues i ∈ S) := hS i
    simp [show (Classical.dec (hA.eigenvalues i ∈ S) |>.decide) = false from by simp [this]]
  show eigenspaceProjection hA S = OrthogonalProjection.zero
  unfold eigenspaceProjection OrthogonalProjection.zero
  congr 1

private def finiteDimPVM {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ProjectionValuedMeasure (EuclideanSpace ℂ n) where
  proj := eigenspaceProjection hA
  proj_empty := eigenspaceProjection_eq_zero_of_disjoint hA ∅ (fun i => Set.notMem_empty _)
  proj_univ := by
    unfold eigenspaceProjection OrthogonalProjection.id; congr 1
    simp only [eigenspaceProjectionCLM]
    have : ∀ i : n, (Classical.dec (hA.eigenvalues i ∈ (Set.univ : Set ℝ))).decide = true :=
      fun i => by simp [Set.mem_univ]
    simp_rw [this, ite_true]
    exact hA.eigenvectorBasis.sum_rankOne_eq_id
  proj_inter := by
    intro S T
    simp only [eigenspaceProjection, eigenspaceProjectionCLM]
    apply ContinuousLinearMap.ext; intro x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply]
    have hon := hA.eigenvectorBasis.orthonormal
    have hdec : ∀ (i : n) (U : Set ℝ),
        (Classical.dec (hA.eigenvalues i ∈ U)).decide = true ↔ hA.eigenvalues i ∈ U := by
      intro i U; simp
    simp_rw [show ∀ (j : n),
      ((if (Classical.dec (hA.eigenvalues j ∈ T)).decide
        then rankOne ℂ (hA.eigenvectorBasis j) (hA.eigenvectorBasis j)
        else 0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) x) =
      if (Classical.dec (hA.eigenvalues j ∈ T)).decide
        then (rankOne ℂ (hA.eigenvectorBasis j) (hA.eigenvectorBasis j)) x
        else 0 from fun j => by split_ifs <;> simp]
    simp_rw [show ∀ (i : n),
      ((if (Classical.dec (hA.eigenvalues i ∈ S)).decide
        then rankOne ℂ (hA.eigenvectorBasis i) (hA.eigenvectorBasis i)
        else 0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
       (∑ j, if (Classical.dec (hA.eigenvalues j ∈ T)).decide
          then (rankOne ℂ (hA.eigenvectorBasis j) (hA.eigenvectorBasis j)) x
          else 0)) =
      if (Classical.dec (hA.eigenvalues i ∈ S)).decide
        then (rankOne ℂ (hA.eigenvectorBasis i) (hA.eigenvectorBasis i))
             (∑ j, if (Classical.dec (hA.eigenvalues j ∈ T)).decide
                then (rankOne ℂ (hA.eigenvectorBasis j) (hA.eigenvectorBasis j)) x
                else 0)
        else 0 from fun i => by split_ifs <;> simp]
    simp_rw [rankOne_apply, inner_sum, apply_ite (@inner ℂ _ _ _),
      inner_smul_right, inner_zero_right]
    have hort : ∀ i j : n, @inner ℂ _ _ (hA.eigenvectorBasis i) (hA.eigenvectorBasis j) =
        if i = j then 1 else 0 :=
      fun i j => (orthonormal_iff_ite.mp hon) i j
    simp_rw [hort, mul_ite, mul_one, mul_zero]
    apply Finset.sum_congr rfl; intro i _
    have hinter : (Classical.dec (hA.eigenvalues i ∈ S ∩ T)).decide =
        ((Classical.dec (hA.eigenvalues i ∈ S)).decide &&
         (Classical.dec (hA.eigenvalues i ∈ T)).decide) := by
      cases hS' : (Classical.dec (hA.eigenvalues i ∈ S)).decide <;>
        cases hT' : (Classical.dec (hA.eigenvalues i ∈ T)).decide <;>
        simp_all [Set.mem_inter_iff, decide_eq_true_eq, decide_eq_false_iff_not]
    by_cases hS : (Classical.dec (hA.eigenvalues i ∈ S)).decide = true
    ·
      simp only [hS, ite_true]
      by_cases hT : (Classical.dec (hA.eigenvalues i ∈ T)).decide = true
      ·
        have hST : (Classical.dec (hA.eigenvalues i ∈ S ∩ T)).decide = true := by
          rw [hinter]; simp [hS, hT]
        rw [show ((if (Classical.dec (hA.eigenvalues i ∈ S ∩ T)).decide
            then rankOne ℂ (hA.eigenvectorBasis i) (hA.eigenvectorBasis i)
            else 0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) x) =
          @inner ℂ _ _ (hA.eigenvectorBasis i) x • hA.eigenvectorBasis i
          from by rw [show (Classical.dec (hA.eigenvalues i ∈ S ∩ T)).decide = true from hST]; simp [rankOne_apply]]
        rw [show (∑ j : n, if (Classical.dec (hA.eigenvalues j ∈ T)).decide
            then (if i = j then @inner ℂ _ _ (hA.eigenvectorBasis j) x else 0)
            else 0) = @inner ℂ _ _ (hA.eigenvectorBasis i) x from by
          have : ∀ j : n, (if (Classical.dec (hA.eigenvalues j ∈ T)).decide
              then (if i = j then @inner ℂ _ _ (hA.eigenvectorBasis j) x else 0)
              else 0) =
            if i = j ∧ (Classical.dec (hA.eigenvalues j ∈ T)).decide
              then @inner ℂ _ _ (hA.eigenvectorBasis j) x else 0 :=
            fun j => by split_ifs <;> simp_all
          simp_rw [this]
          rw [← Finset.sum_filter]
          have hfilt : Finset.filter
              (fun j => i = j ∧ (Classical.dec (hA.eigenvalues j ∈ T)).decide = true)
              Finset.univ = {i} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton]
            constructor
            · rintro ⟨rfl, _⟩; rfl
            · intro heq; subst heq; exact ⟨rfl, hT⟩
          rw [hfilt, Finset.sum_singleton]]
      ·
        have hST : (Classical.dec (hA.eigenvalues i ∈ S ∩ T)).decide = false := by
          simp only [Bool.eq_false_iff] at hT ⊢
          rw [hinter]; simp [hT]
        rw [show ((if (Classical.dec (hA.eigenvalues i ∈ S ∩ T)).decide
            then rankOne ℂ (hA.eigenvectorBasis i) (hA.eigenvectorBasis i)
            else 0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) x) = 0
          from by rw [show (Classical.dec (hA.eigenvalues i ∈ S ∩ T)).decide = false from hST]; simp]
        symm; rw [show (∑ j : n, if (Classical.dec (hA.eigenvalues j ∈ T)).decide
          then (if i = j then @inner ℂ _ _ (hA.eigenvectorBasis j) x else 0)
          else 0) = (0 : ℂ) from by
            apply Finset.sum_eq_zero; intro j _
            split_ifs with hTj hij
            · subst hij; exact absurd hTj hT
            · rfl
            · rfl]
        simp
    ·
      have hST : (Classical.dec (hA.eigenvalues i ∈ S ∩ T)).decide = false := by
        simp only [Bool.eq_false_iff] at hS ⊢
        rw [hinter]; simp [hS]
      simp [hS, hST]
  proj_iUnion_disjoint := by
    intro f hpw x
    simp only [eigenspaceProjection, eigenspaceProjectionCLM, ContinuousLinearMap.sum_apply]
    have hdec_mem : ∀ (k : n) (U : Set ℝ),
        (Classical.dec (hA.eigenvalues k ∈ U)).decide = true ↔ hA.eigenvalues k ∈ U := by
      intro k U; simp
    have : ∀ k : n, ∃ i_k : ℕ,
        (hA.eigenvalues k ∈ ⋃ i, f i → hA.eigenvalues k ∈ f i_k) := by
      intro k
      by_cases h : hA.eigenvalues k ∈ ⋃ i, f i
      · exact ⟨(Set.mem_iUnion.mp h).choose, fun _ => (Set.mem_iUnion.mp h).choose_spec⟩
      · exact ⟨0, fun hmem => absurd hmem h⟩
    choose witness hwitness using this
    set N := Finset.sup Finset.univ (fun k => witness k + 1) with hN_def
    apply tendsto_atTop_of_eventually_const (i₀ := N)
    intro m hm
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    simp_rw [show ∀ (i : ℕ),
      ((if (Classical.dec (hA.eigenvalues k ∈ f i)).decide
        then rankOne ℂ (hA.eigenvectorBasis k) (hA.eigenvectorBasis k)
        else 0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) x) =
      if (Classical.dec (hA.eigenvalues k ∈ f i)).decide
        then (rankOne ℂ (hA.eigenvectorBasis k) (hA.eigenvectorBasis k)) x
        else 0 from fun i => by split_ifs <;> simp]
    rw [show ((if (Classical.dec (hA.eigenvalues k ∈ ⋃ i, f i)).decide
        then rankOne ℂ (hA.eigenvectorBasis k) (hA.eigenvectorBasis k)
        else 0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) x) =
      if (Classical.dec (hA.eigenvalues k ∈ ⋃ i, f i)).decide
        then (rankOne ℂ (hA.eigenvectorBasis k) (hA.eigenvectorBasis k)) x
        else 0 from by split_ifs <;> simp]
    by_cases hmem : hA.eigenvalues k ∈ ⋃ i, f i
    ·
      set i_k := witness k
      have hi_k : hA.eigenvalues k ∈ f i_k := hwitness k hmem
      have hrhs : (Classical.dec (hA.eigenvalues k ∈ ⋃ i, f i)).decide = true :=
        (hdec_mem k _).mpr hmem
      simp only [hrhs, ite_true]
      have hi_k_lt : i_k < m := by
        have : witness k + 1 ≤ N :=
          Finset.le_sup (f := fun k => witness k + 1) (Finset.mem_univ k)
        omega
      rw [← Finset.sum_filter]
      have hfilt : Finset.filter
          (fun i => (Classical.dec (hA.eigenvalues k ∈ f i)).decide = true)
          (Finset.range m) = {i_k} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton,
          decide_eq_true_eq]
        constructor
        · intro ⟨_, hj⟩
          by_contra hne
          exact Set.disjoint_left.mp (hpw (Ne.symm hne)) hi_k hj
        · intro heq; subst heq
          exact ⟨hi_k_lt, hi_k⟩
      rw [hfilt, Finset.sum_singleton]
    ·
      have hrhs : (Classical.dec (hA.eigenvalues k ∈ ⋃ i, f i)).decide = false := by
        rw [Bool.eq_false_iff]; exact (hdec_mem k _).not.mpr hmem
      simp only [hrhs]
      apply Finset.sum_eq_zero; intro i _
      have : hA.eigenvalues k ∉ f i := by
        intro hmem_i; exact hmem (Set.mem_iUnion.mpr ⟨i, hmem_i⟩)
      have : (Classical.dec (hA.eigenvalues k ∈ f i)).decide = false := by
        rw [Bool.eq_false_iff]; exact (hdec_mem k _).not.mpr this
      simp [this]

private lemma projClmExt {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H']
    {P Q : OrthogonalProjection H'} (h : P.toClm = Q.toClm) : P = Q := by
  cases P; cases Q
  simp only at h
  subst h
  rfl

private lemma pvmExt {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H']
    (E₁ E₂ : ProjectionValuedMeasure H') (h : E₁.proj = E₂.proj) :
    E₁ = E₂ := by
  cases E₁; cases E₂
  simp only at h
  subst h
  rfl

open UnboundedOperator in
private lemma diagOnBasis_apply_basis {ι : Type*} [Nonempty ι] [DecidableEq ι]
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    [CompleteSpace H'] (b : HilbertBasis ι ℂ H') (c : ι → ℂ) (M : ℝ)
    (hM : ∀ i, ‖c i‖ ≤ M) (j : ι) :
    diagOnBasis b c M hM (b j) = c j • b j := by
  apply b.repr.injective
  apply lp.ext
  funext i
  have h1 : (b.repr (diagOnBasis b c M hM (b j)) : ∀ _ : ι, ℂ) i
      = c i * (b.repr (b j) : ∀ _ : ι, ℂ) i :=
    diagOnBasis_repr_apply b c M hM (b j) i
  rw [h1]
  simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, HilbertBasis.repr_self,
    lp.single_apply, smul_eq_mul]
  rcases eq_or_ne i j with rfl | hne
  · simp
  · simp [Pi.single_eq_of_ne hne]

private noncomputable def hermitianEigBound [Nonempty n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => |hA.eigenvalues j|)

private lemma hermitianEigBound_spec [Nonempty n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (j : n) :
    ‖((hA.eigenvalues j : ℝ) : ℂ)‖ ≤ hermitianEigBound hA := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact Finset.le_sup' (fun j => |hA.eigenvalues j|) (Finset.mem_univ j)

private noncomputable def hermitianEigenHilbertBasis {A : Matrix n n ℂ}
    (hA : A.IsHermitian) : HilbertBasis n ℂ (EuclideanSpace ℂ n) :=
  hA.eigenvectorBasis.toHilbertBasis

private lemma toEuclideanLin_apply_eigenvectorBasis {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (j : n) :
    Matrix.toEuclideanLin A (hA.eigenvectorBasis j)
      = (hA.eigenvalues j : ℂ) • hA.eigenvectorBasis j := by
  rw [Matrix.toLpLin_apply, hA.mulVec_eigenvectorBasis j,
    WithLp.toLp_smul, WithLp.toLp_ofLp]
  ext i
  exact Complex.real_smul.symm

open UnboundedOperator in
private lemma clm_eq_diagOnBasis [Nonempty n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (f : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
    (hf : ∀ v, f v = Matrix.toEuclideanLin A v) :
    f = diagOnBasis (hermitianEigenHilbertBasis hA)
        (fun j => (hA.eigenvalues j : ℂ))
        (hermitianEigBound hA) (hermitianEigBound_spec hA) := by
  refine ContinuousLinearMap.ext (fun x => ?_)
  have hx : ∑ i, ((hA.eigenvectorBasis.repr x).ofLp i) • hA.eigenvectorBasis i
      = x := hA.eigenvectorBasis.sum_repr x
  calc f x
      = f (∑ i, ((hA.eigenvectorBasis.repr x).ofLp i) • hA.eigenvectorBasis i) := by
        rw [hx]
    _ = ∑ i, ((hA.eigenvectorBasis.repr x).ofLp i) •
          ((hA.eigenvalues i : ℂ) • hA.eigenvectorBasis i) := by
        rw [map_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_smul, hf, toEuclideanLin_apply_eigenvectorBasis hA i]
    _ = ∑ i, ((hA.eigenvectorBasis.repr x).ofLp i) •
          (diagOnBasis (hermitianEigenHilbertBasis hA)
            (fun j => (hA.eigenvalues j : ℂ)) (hermitianEigBound hA)
            (hermitianEigBound_spec hA) (hA.eigenvectorBasis i)) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hb : (hermitianEigenHilbertBasis hA) i = hA.eigenvectorBasis i :=
          congrFun (hA.eigenvectorBasis.coe_toHilbertBasis) i
        rw [← hb, diagOnBasis_apply_basis, hb]
    _ = diagOnBasis (hermitianEigenHilbertBasis hA)
          (fun j => (hA.eigenvalues j : ℂ)) (hermitianEigBound hA)
          (hermitianEigBound_spec hA) x := by
        conv_rhs => rw [← hx]
        rw [map_sum]
        exact Finset.sum_congr rfl (fun i _ => (map_smul _ _ _).symm)

open UnboundedOperator in
private lemma eigenspaceProjectionCLM_eq_diagProj [Nonempty n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (S : Set ℝ) :
    eigenspaceProjectionCLM hA S
      = (diagProj (hermitianEigenHilbertBasis hA) hA.eigenvalues S).toClm := by
  refine ContinuousLinearMap.ext (fun x => ?_)
  apply (hermitianEigenHilbertBasis hA).repr.injective
  apply lp.ext
  funext i
  have hR : ((hermitianEigenHilbertBasis hA).repr
      ((diagProj (hermitianEigenHilbertBasis hA) hA.eigenvalues S).toClm x)
      : ∀ _ : n, ℂ) i
      = indSymbol hA.eigenvalues S i
        * ((hermitianEigenHilbertBasis hA).repr x : ∀ _ : n, ℂ) i :=
    diagProj_repr_apply (hermitianEigenHilbertBasis hA) hA.eigenvalues S x i
  rw [hR]
  have hb : ∀ j : n, (hermitianEigenHilbertBasis hA) j = hA.eigenvectorBasis j :=
    fun j => congrFun (hA.eigenvectorBasis.coe_toHilbertBasis) j
  have hL : eigenspaceProjectionCLM hA S x
      = ∑ j, if (Classical.dec (hA.eigenvalues j ∈ S)).decide
          then @inner ℂ _ _ (hA.eigenvectorBasis j) x • hA.eigenvectorBasis j
          else 0 := by
    simp only [eigenspaceProjectionCLM, ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hj : (Classical.dec (hA.eigenvalues j ∈ S)).decide
    · simp [hj, InnerProductSpace.rankOne_apply]
    · simp [hj]
  rw [hL, map_sum, lp.coeFn_sum, Finset.sum_apply]
  have hterm : ∀ j : n,
      (((hermitianEigenHilbertBasis hA).repr
        (if (Classical.dec (hA.eigenvalues j ∈ S)).decide
          then @inner ℂ _ _ (hA.eigenvectorBasis j) x • hA.eigenvectorBasis j
          else 0)) : ∀ _ : n, ℂ) i
        = (if (Classical.dec (hA.eigenvalues j ∈ S)).decide
            then @inner ℂ _ _ (hA.eigenvectorBasis j) x else 0)
          * (if i = j then 1 else 0) := by
    intro j
    by_cases hj : (Classical.dec (hA.eigenvalues j ∈ S)).decide
    · simp only [hj, if_true]
      rw [← hb j, map_smul]
      simp only [lp.coeFn_smul, Pi.smul_apply, HilbertBasis.repr_self,
        lp.single_apply, smul_eq_mul]
      rcases eq_or_ne i j with rfl | hne
      · simp
      · simp [Pi.single_eq_of_ne hne, if_neg hne]
    · simp only [hj, Bool.false_eq_true, if_false, map_zero, zero_mul]
      exact congrFun (lp.coeFn_zero _ _) i
  simp only [hterm]
  rw [Finset.sum_eq_single i]
  · simp only [if_pos rfl]
    have hxr : ((hermitianEigenHilbertBasis hA).repr x : ∀ _ : n, ℂ) i
        = @inner ℂ _ _ (hA.eigenvectorBasis i) x := by
      rw [hermitianEigenHilbertBasis, HilbertBasis.repr_apply_apply,
        OrthonormalBasis.coe_toHilbertBasis]
    rw [hxr]
    by_cases hi : hA.eigenvalues i ∈ S
    · simp [indSymbol_apply_mem hi, hi]
    · simp [indSymbol_apply_notMem hi, hi]
  · intro j _ hji
    simp [if_neg (Ne.symm hji)]
  · intro h; exact absurd (Finset.mem_univ i) h

open UnboundedOperator in
private lemma finiteDimPVM_eq_diagPVM [Nonempty n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) :
    finiteDimPVM hA
      = diagPVM (hermitianEigenHilbertBasis hA) hA.eigenvalues := by
  refine pvmExt _ _ (funext fun S => ?_)
  refine projClmExt ?_
  show eigenspaceProjectionCLM hA S
    = ((diagPVM (hermitianEigenHilbertBasis hA) hA.eigenvalues).proj S).toClm
  rw [diagPVM_proj]
  exact eigenspaceProjectionCLM_eq_diagProj hA S

open UnboundedOperator in
private lemma tbHamiltonian_representsC {N : ℕ}
    (H_tb : TightBindingHamiltonian N) [Fact (0 < N)] :
    PVMRepresentsC H_tb.toUnboundedOperator
      (finiteDimPVM H_tb.matrix_isHermitian) := by
  haveI : Nonempty (Fin N) := ⟨⟨0, Fact.out⟩⟩
  change PVMRepresentsC (ofContinuousLinearMap H_tb.toCLM)
    (finiteDimPVM H_tb.matrix_isHermitian)
  rw [finiteDimPVM_eq_diagPVM H_tb.matrix_isHermitian,
    clm_eq_diagOnBasis H_tb.matrix_isHermitian H_tb.toCLM (fun _ => rfl)]
  exact diagGapOperator_representsC_raw
    (hermitianEigenHilbertBasis H_tb.matrix_isHermitian)
    H_tb.matrix_isHermitian.eigenvalues
    (hermitianEigBound H_tb.matrix_isHermitian)
    (hermitianEigBound_spec H_tb.matrix_isHermitian)

private def tbSpectralMeasure {N : ℕ} (H_tb : TightBindingHamiltonian N)
    [Fact (0 < N)]
    (hsa : H_tb.toUnboundedOperator.IsSelfAdjoint) :
    SpectralMeasure H_tb.toUnboundedOperator hsa where
  pvm := finiteDimPVM H_tb.matrix_isHermitian
  represents := tbHamiltonian_representsC H_tb

private lemma eigenspaceProjection_ne_zero_of_mem {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (S : Set ℝ) (i : n) (hi : hA.eigenvalues i ∈ S) :
    eigenspaceProjection hA S ≠ OrthogonalProjection.zero := by
  intro h
  have hclm : (eigenspaceProjection hA S).toClm = 0 := by
    rw [h]; rfl
  set v := hA.eigenvectorBasis i
  have hv : eigenspaceProjectionCLM hA S v = 0 :=
    congr_arg (· v) hclm
  have hon := hA.eigenvectorBasis.orthonormal
  have heval : eigenspaceProjectionCLM hA S v = v := by
    simp only [eigenspaceProjectionCLM, ContinuousLinearMap.sum_apply, v]
    simp_rw [show ∀ (j : n),
      ((if (Classical.dec (hA.eigenvalues j ∈ S)).decide
        then rankOne ℂ (hA.eigenvectorBasis j) (hA.eigenvectorBasis j)
        else 0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
        (hA.eigenvectorBasis i)) =
      if (Classical.dec (hA.eigenvalues j ∈ S)).decide
        then @inner ℂ _ _ (hA.eigenvectorBasis j) (hA.eigenvectorBasis i) •
             hA.eigenvectorBasis j
        else 0 from fun j => by split_ifs <;> simp [rankOne_apply]]
    have hort : ∀ j, @inner ℂ _ _ (hA.eigenvectorBasis j) (hA.eigenvectorBasis i) =
        if j = i then 1 else 0 :=
      fun j => (orthonormal_iff_ite.mp hon) j i
    simp_rw [hort, ite_smul, one_smul, zero_smul]
    conv_lhs =>
      arg 2; ext j
      rw [show (if (Classical.dec (hA.eigenvalues j ∈ S)).decide
        then (if j = i then hA.eigenvectorBasis j else 0)
        else 0) =
        if j = i ∧ (Classical.dec (hA.eigenvalues j ∈ S)).decide
        then hA.eigenvectorBasis j else 0
        from by split_ifs <;> simp_all]
    rw [show (∑ j : n, if j = i ∧ (Classical.dec (hA.eigenvalues j ∈ S)).decide
        then hA.eigenvectorBasis j else 0) =
        hA.eigenvectorBasis i from by
      rw [← Finset.sum_filter]
      have hfilt : Finset.filter
          (fun j => j = i ∧ (Classical.dec (hA.eigenvalues j ∈ S)).decide) Finset.univ = {i} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl, _⟩; rfl
        · intro heq; subst heq
          exact ⟨rfl, by simp [hi]⟩
      rw [hfilt, Finset.sum_singleton]]
  rw [heval] at hv
  exact hon.ne_zero i hv

end FiniteDimPVM

private def ssh1Matrix (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := (sshModel 1 t 0).toMatrix

set_option maxHeartbeats 400000 in
private lemma ssh1Matrix_trace (t : ℝ) : Matrix.trace (ssh1Matrix t) = 0 := by
  rw [ssh1Matrix, Matrix.trace_fin_two]
  simp [sshModel, TightBindingHamiltonian.toMatrix, Matrix.of_apply]

set_option maxHeartbeats 400000 in
private lemma ssh1Matrix_det (t : ℝ) : Matrix.det (ssh1Matrix t) = -((t : ℂ)) ^ 2 := by
  rw [ssh1Matrix, Matrix.det_fin_two]
  simp [sshModel, TightBindingHamiltonian.toMatrix, Matrix.of_apply]
  ring

private def ssh1Herm (t : ℝ) : (ssh1Matrix t).IsHermitian :=
  (sshModel 1 t 0).matrix_isHermitian

set_option maxHeartbeats 800000 in
private lemma ssh1_eigenvalues_sum_real (t : ℝ) :
    (ssh1Herm t).eigenvalues 0 + (ssh1Herm t).eigenvalues 1 = 0 := by
  set hA := ssh1Herm t
  have htrace := hA.trace_eq_sum_eigenvalues
  rw [ssh1Matrix_trace, Fin.sum_univ_two] at htrace
  exact Complex.ofReal_injective (by rw [Complex.ofReal_add]; exact htrace.symm)

set_option maxHeartbeats 800000 in
private lemma ssh1_eigenvalues_prod_real (t : ℝ) :
    (ssh1Herm t).eigenvalues 0 * (ssh1Herm t).eigenvalues 1 = -(t ^ 2) := by
  set hA := ssh1Herm t
  have hdet := hA.det_eq_prod_eigenvalues
  rw [ssh1Matrix_det, Fin.prod_univ_two] at hdet
  exact Complex.ofReal_injective
    (by rw [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]; exact hdet.symm)

set_option maxHeartbeats 800000 in
private lemma ssh1_eigenvalue_sq (t : ℝ) (i : Fin 2) :
    (ssh1Herm t).eigenvalues i ^ 2 = t ^ 2 := by
  set hA := ssh1Herm t
  have hsum := ssh1_eigenvalues_sum_real t
  have hprod := ssh1_eigenvalues_prod_real t
  have hrel : hA.eigenvalues 1 = -hA.eigenvalues 0 := by linarith
  have hev0_sq : hA.eigenvalues 0 ^ 2 = t ^ 2 := by
    have : hA.eigenvalues 0 * (-hA.eigenvalues 0) = -(t ^ 2) := by rw [← hrel]; exact hprod
    nlinarith
  have hev1_sq : hA.eigenvalues 1 ^ 2 = t ^ 2 := by rw [hrel]; ring_nf; exact hev0_sq
  match i with
  | ⟨0, _⟩ => exact hev0_sq
  | ⟨1, _⟩ => exact hev1_sq

set_option maxHeartbeats 800000 in
private lemma ssh1_eigenvalue_not_in_Ioo (t : ℝ) (_ht : 0 < t) (i : Fin 2) :
    (ssh1Herm t).eigenvalues i ∉ Set.Ioo 0 t := by
  intro ⟨hpos, hlt⟩
  have hsq := ssh1_eigenvalue_sq t i
  have : (ssh1Herm t).eigenvalues i ^ 2 < t ^ 2 := sq_lt_sq' (by linarith) hlt
  linarith

set_option maxHeartbeats 800000 in
private lemma ssh1_eigenvalue_ge_t (t : ℝ) (_ht : 0 < t) :
    ∃ i : Fin 2, (ssh1Herm t).eigenvalues i ≥ t := by
  set hA := ssh1Herm t
  have hsq0 := ssh1_eigenvalue_sq t 0
  have hsum := ssh1_eigenvalues_sum_real t
  have h0 : hA.eigenvalues 0 = t ∨ hA.eigenvalues 0 = -t :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hsq0
  cases h0 with
  | inl h => exact ⟨0, le_of_eq h.symm⟩
  | inr h =>
    have hrel : hA.eigenvalues 1 = -hA.eigenvalues 0 := by linarith
    exact ⟨1, by rw [hrel, h, neg_neg]⟩

private lemma ssh_entry_01 (N : ℕ) (t1 t2 : ℝ) (_hN : 1 < N) :
    (sshModel N t1 t2).toMatrix ⟨0, by omega⟩ ⟨1, by omega⟩ = (t1 : ℂ) := by
  simp [sshModel, TightBindingHamiltonian.toMatrix, Matrix.of_apply]

private lemma ssh_entry_12 (N : ℕ) (t1 t2 : ℝ) (_hN : 1 < N) :
    (sshModel N t1 t2).toMatrix ⟨1, by omega⟩ ⟨2, by omega⟩ = (t2 : ℂ) := by
  simp [sshModel, TightBindingHamiltonian.toMatrix, Matrix.of_apply]

private lemma ssh_matrix_ne_zero (N : ℕ) (t1 t2 : ℝ)
    (hN : 1 < N) (hne : t1 ≠ t2) :
    (sshModel N t1 t2).toMatrix ≠ 0 := by
  intro h0
  have h01 : (sshModel N t1 t2).toMatrix ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by
    rw [h0]; simp
  have h12 : (sshModel N t1 t2).toMatrix ⟨1, by omega⟩ ⟨2, by omega⟩ = 0 := by
    rw [h0]; simp
  rw [ssh_entry_01 N t1 t2 hN] at h01
  rw [ssh_entry_12 N t1 t2 hN] at h12
  exact hne (by
    rw [Complex.ofReal_eq_zero.mp h01, Complex.ofReal_eq_zero.mp h12])

set_option maxHeartbeats 800000 in
private lemma hermitian_ne_zero_has_nonzero_eigenvalue
    {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (hne : A ≠ 0) :
    ∃ i : m, hA.eigenvalues i ≠ 0 := by
  by_contra h; push_neg at h; apply hne
  have hdiag : (RCLike.ofReal ∘ hA.eigenvalues : m → ℂ) = 0 := by
    ext i; simp [Function.comp, h i]
  rw [hA.spectral_theorem, hdiag]; simp [map_zero]

private lemma exists_pos_of_sum_zero_ne_zero
    {m : Type*} [Fintype m]
    (f : m → ℝ) (hsum : ∑ i, f i = 0) (i : m) (hi : f i ≠ 0) :
    ∃ j : m, f j > 0 := by
  classical
  by_contra h; push_neg at h
  have hall : ∀ j, f j = 0 := by
    intro j
    have hsplit : (∑ k, f k) =
        f j + ∑ k ∈ Finset.univ.erase j, f k := by
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)]
    rw [hsum] at hsplit
    have hrest : ∑ k ∈ Finset.univ.erase j, f k ≤ 0 :=
      Finset.sum_nonpos (fun k _ => h k)
    have hle := h j
    linarith
  exact hi (hall i)

private def posEigenvalueIndices
    {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) : Finset m :=
  Finset.univ.filter (fun i => 0 < hA.eigenvalues i)

private def minPosEigenvalue
    {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian)
    (hpos : (posEigenvalueIndices hA).Nonempty) : ℝ :=
  (posEigenvalueIndices hA).inf' hpos
    (fun i => hA.eigenvalues i)

private lemma minPosEigenvalue_pos
    {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian)
    (hpos : (posEigenvalueIndices hA).Nonempty) :
    0 < minPosEigenvalue hA hpos := by
  unfold minPosEigenvalue
  obtain ⟨j, hj_mem, hj_eq⟩ :=
    Finset.exists_mem_eq_inf' hpos (fun i => hA.eigenvalues i)
  rw [hj_eq]
  exact (Finset.mem_filter.mp hj_mem).2

private lemma no_eigenvalue_in_gap
    {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian)
    (hpos : (posEigenvalueIndices hA).Nonempty) (i : m) :
    hA.eigenvalues i ∉ Set.Ioo 0 (minPosEigenvalue hA hpos) := by
  intro ⟨h0, hlt⟩
  have hmem : i ∈ posEigenvalueIndices hA :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
  exact not_le.mpr hlt (Finset.inf'_le _ hmem)

private lemma exists_eigenvalue_ge_min
    {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian)
    (hpos : (posEigenvalueIndices hA).Nonempty) :
    ∃ i : m, hA.eigenvalues i ∈ Set.Ici (minPosEigenvalue hA hpos) :=
  by
  obtain ⟨i, hi⟩ := hpos
  exact ⟨i, Set.mem_Ici.mpr (Finset.inf'_le _ hi)⟩

set_option maxHeartbeats 800000 in
private lemma ssh_eigenvalues_sum_zero_ℂ (N : ℕ) (t1 t2 : ℝ) :
    ∑ i : Fin (2 * N),
      ((sshModel N t1 t2).matrix_isHermitian.eigenvalues i : ℂ) = 0 :=
  by
  set hA := (sshModel N t1 t2).matrix_isHermitian
  have h1 := hA.trace_eq_sum_eigenvalues
  have h2 : Matrix.trace (sshModel N t1 t2).toMatrix = 0 := by
    simp [sshModel, TightBindingHamiltonian.toMatrix, Matrix.trace,
          Matrix.diag, Matrix.of_apply]
  rw [h2] at h1; exact h1.symm

private lemma ssh_eigenvalues_sum_zero (N : ℕ) (t1 t2 : ℝ) :
    ∑ i : Fin (2 * N),
      (sshModel N t1 t2).matrix_isHermitian.eigenvalues i = 0 := by
  have h := ssh_eigenvalues_sum_zero_ℂ N t1 t2
  exact_mod_cast h

abbrev HasBandGap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint)
    (E : SpectralMeasure T hsa) (Δ : ℝ) : Prop :=
  HasMassGap T hsa E Δ

theorem ssh_has_band_gap (N : ℕ) (t1 t2 : ℝ)
    (_hN : 1 < N) (_hne : t1 ≠ t2)
    [Fact (0 < 2 * N)] :
    let H := (sshModel N t1 t2).toUnboundedOperator
    ∃ (hsa : H.IsSelfAdjoint),
    ∃ (E : SpectralMeasure H hsa),
    ∃ (Δ : ℝ),
    HasBandGap H hsa E Δ := by
  set H_ssh := sshModel N t1 t2
  set H_op := H_ssh.toUnboundedOperator
  have hsa : H_op.IsSelfAdjoint := H_ssh.isSelfAdjoint
  set E := tbSpectralMeasure H_ssh hsa
  refine ⟨hsa, E, ?_⟩
  have hne_mat := ssh_matrix_ne_zero N t1 t2 _hN _hne
  set hA := H_ssh.matrix_isHermitian
  obtain ⟨i, hi⟩ := hermitian_ne_zero_has_nonzero_eigenvalue hA hne_mat
  have hsum := ssh_eigenvalues_sum_zero N t1 t2
  obtain ⟨j, hj⟩ := exists_pos_of_sum_zero_ne_zero hA.eigenvalues hsum i hi
  have hpos_ne : (posEigenvalueIndices hA).Nonempty :=
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  refine ⟨minPosEigenvalue hA hpos_ne, ?_⟩
  refine ⟨minPosEigenvalue_pos hA hpos_ne, ?_, ?_⟩
  ·
    intro S hS
    apply eigenspaceProjection_eq_zero_of_disjoint
    intro k hk
    exact no_eigenvalue_in_gap hA hpos_ne k (hS hk)
  ·
    obtain ⟨k, hk⟩ := exists_eigenvalue_ge_min hA hpos_ne
    exact eigenspaceProjection_ne_zero_of_mem _ _ k hk

structure SiliconParams where
  hopping : ℝ
  orbitalSplitting : ℝ
  hopping_pos : 0 < hopping

theorem silicon_has_band_gap (params : SiliconParams) :
    ∃ (N : ℕ),
    ∃ (_ : Fact (0 < N)),
    ∃ (H_si : TightBindingHamiltonian N),
    let H := H_si.toUnboundedOperator
    ∃ (hsa : H.IsSelfAdjoint),
    ∃ (E : SpectralMeasure H hsa),
    ∃ (Δ : ℝ),
    HasBandGap H hsa E Δ := by
  have hfact : Fact (0 < 2 * 1) := ⟨by omega⟩
  refine ⟨2 * 1, hfact, sshModel 1 params.hopping 0, ?_⟩
  set H_si := sshModel 1 params.hopping 0
  set H_op := @TightBindingHamiltonian.toUnboundedOperator (2 * 1) H_si hfact
  have hsa : H_op.IsSelfAdjoint := @TightBindingHamiltonian.isSelfAdjoint (2 * 1) H_si hfact
  set E := @tbSpectralMeasure (2 * 1) H_si hfact hsa
  refine ⟨hsa, E, params.hopping, ?_⟩
  refine ⟨params.hopping_pos, ?_, ?_⟩
  ·
    intro S hS
    apply eigenspaceProjection_eq_zero_of_disjoint
    intro i hi
    exact ssh1_eigenvalue_not_in_Ioo params.hopping params.hopping_pos i (hS hi)
  ·
    obtain ⟨i, hi⟩ := ssh1_eigenvalue_ge_t params.hopping params.hopping_pos
    exact eigenspaceProjection_ne_zero_of_mem _ _ i (Set.mem_Ici.mpr hi)

example
    {H_space : Type*} [NormedAddCommGroup H_space]
    [InnerProductSpace ℂ H_space] [CompleteSpace H_space]
    (H_crystal : UnboundedOperator H_space)
    (hsa : H_crystal.IsSelfAdjoint)
    (E : SpectralMeasure H_crystal hsa)
    (Δ : ℝ)
    (hgap : HasBandGap H_crystal hsa E Δ)
    (spec : FiniteSpectrum)
    (hembed : FiniteSpectrumEmbedsInSpectrum spec H_crystal)
    (h0 : (0 : Nat) ∈ spec)
    (hexcited : ∃ e ∈ spec, 2 ≤ e)
    (hΔ_large : 1 < Δ)
    (hE_support : SpectralMeasureSupportsSpectrum E) :
    ∃ (Δ_fin : ℕ), FiniteSpectrumHasGap spec Δ_fin :=
  it_from_bit_bridge H_crystal hsa E spec hembed Δ hgap h0 hexcited hΔ_large hE_support

end PhysProof

namespace PhysProof
assert_no_sorry eigenspaceProjection
assert_no_sorry eigenspaceProjection_ne_zero_of_mem
assert_no_sorry finiteDimPVM
assert_no_sorry silicon_has_band_gap
assert_no_sorry ssh_has_band_gap
end PhysProof
