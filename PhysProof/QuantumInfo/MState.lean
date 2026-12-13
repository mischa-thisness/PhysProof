import PhysProof.QuantumInfo.Ket

/-! Mixed Quantum States — Density matrices, marginals, relabeling, purity, and purifications. -/

set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

noncomputable section

open scoped BigOperators ComplexOrder Matrix MatrixOrder Kronecker RealInnerProductSpace

structure MState (d : Type*) [Fintype d] [DecidableEq d] where
  M : HermitianMat d ℂ
  nonneg : 0 ≤ M
  tr : M.trace = 1

namespace MState

variable {d e a b c : Type*}
  [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c]

abbrev m (ρ : MState d) : Matrix d d ℂ := ρ.M.mat

theorem mat_M (ρ : MState d) : ρ.M.mat = ρ.m := rfl

theorem Hermitian (ρ : MState d) : ρ.m.IsHermitian := ρ.M.H

theorem psd (ρ : MState d) : ρ.m.PosSemidef := HermitianMat.zero_le_iff.mp ρ.nonneg

theorem tr' (ρ : MState d) : ∑ x : d, ρ.m x x = 1 :=
  (HermitianMat.trace_eq_one_iff ρ.M).mp ρ.tr

@[simp]
theorem trace_M (ρ : MState d) : ρ.M.trace = 1 := ρ.tr

@[simp]
theorem trace_m (ρ : MState d) : ρ.m.trace = 1 :=
  (HermitianMat.trace_eq_one_iff ρ.M).mp ρ.tr

theorem nonempty (ρ : MState d) : Nonempty d := by
  by_contra h
  have : IsEmpty d := not_nonempty_iff.mp h
  have h0 : ρ.M.trace = 0 := by simp [HermitianMat.trace, Matrix.trace]
  linarith [ρ.tr]

theorem le_one (ρ : MState d) : ρ.M ≤ 1 := by
  simpa [ρ.tr] using HermitianMat.le_trace_smul_one ρ.nonneg

@[ext]
theorem ext {ρ σ : MState d} (h : ρ.M = σ.M) : ρ = σ := by
  cases ρ
  cases σ
  congr

theorem ext_m {ρ σ : MState d} (h : ρ.m = σ.m) : ρ = σ :=
  ext (HermitianMat.ext h)

instance : TopologicalSpace (MState d) :=
  TopologicalSpace.induced MState.M inferInstance

instance [Subsingleton d] : Subsingleton (MState d) where
  allEq ρ σ := by
    apply ext_m
    ext i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    have hρ : ρ.m i i = 1 := by
      have h1 := ρ.tr'
      rw [Fintype.sum_subsingleton _ i] at h1
      exact h1
    have hσ : σ.m i i = 1 := by
      have h1 := σ.tr'
      rw [Fintype.sum_subsingleton _ i] at h1
      exact h1
    exact hρ.trans hσ.symm

instance : Inhabited (MState (Fin 1)) :=
  ⟨{ M := 1
     nonneg := zero_le_one
     tr := by simp }⟩

theorem M_default : (default : MState (Fin 1)).M = 1 := rfl

def pure (ψ : Ket d) : MState d where
  M := ⟨Matrix.vecMulVec ψ.vec (star ψ.vec), (Matrix.PosSemidef.outer_self_conj ψ.vec).isHermitian⟩
  nonneg := HermitianMat.zero_le_iff.mpr (Matrix.PosSemidef.outer_self_conj ψ.vec)
  tr := by
    change (Matrix.vecMulVec ψ.vec (star ψ.vec)).trace.re = 1
    have htr : (Matrix.vecMulVec ψ.vec (star ψ.vec)).trace =
        ∑ x : d, ((‖ψ.vec x‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [htr]
    simpa only [Complex.re_sum, Complex.ofReal_re] using ψ.normalized'

@[simp]
theorem pure_apply (ψ : Ket d) (i j : d) : (pure ψ).m i j = ψ i * star (ψ j) := rfl

def ofClassical (p : ProbDistribution d) : MState d where
  M := HermitianMat.diagonal ℂ (fun x => (p x : ℝ))
  nonneg := by
    rw [HermitianMat.zero_le_iff, HermitianMat.diagonal_mat, Matrix.posSemidef_diagonal_iff]
    intro x
    exact Complex.zero_le_real.mpr (p x).2.1
  tr := by
    rw [HermitianMat.trace_diagonal]
    exact p.normalized

theorem coe_ofClassical (p : ProbDistribution d) :
    (ofClassical p).M = HermitianMat.diagonal ℂ (fun x => (p x : ℝ)) := rfl

def uniform [Nonempty d] : MState d :=
  ofClassical ProbDistribution.uniform

def exp_val (ρ : MState d) (H : HermitianMat d ℂ) : ℝ := ⟪ρ.M, H⟫

@[simp]
theorem exp_val_zero (ρ : MState d) : ρ.exp_val 0 = 0 := by
  simp [exp_val]

def U_conj (ρ : MState d) (U : 𝐔[d]) : MState d where
  M := ρ.M.conj U.val
  nonneg := HermitianMat.conj_nonneg U.val ρ.nonneg
  tr := by
    change (U.val * ρ.m * U.valᴴ).trace.re = 1
    rw [Matrix.trace_mul_cycle]
    have hU : U.valᴴ * U.val = 1 := Unitary.coe_star_mul_self U
    rw [hU, Matrix.one_mul]
    exact ρ.tr

def relabel (ρ : MState d) (f : e ≃ d) : MState e where
  M := ⟨ρ.m.submatrix f f, by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply]
    have h := congrFun₂ ρ.Hermitian.eq (f i) (f j)
    simpa [Matrix.conjTranspose_apply] using h⟩
  nonneg := HermitianMat.zero_le_iff.mpr (ρ.psd.submatrix f)
  tr := by
    change (ρ.m.submatrix f f).trace.re = 1
    have htr : (ρ.m.submatrix f f).trace = ρ.m.trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
      exact f.sum_comp (fun x => ρ.m x x)
    rw [htr]
    exact ρ.tr

@[simp]
theorem relabel_m (ρ : MState d) (f : e ≃ d) : (ρ.relabel f).m = ρ.m.submatrix f f := rfl

@[simp]
theorem relabel_refl (ρ : MState d) : ρ.relabel (Equiv.refl d) = ρ := by
  apply ext_m
  ext i j
  rfl

theorem relabel_pure_exists (ψ : Ket d) (f : e ≃ d) :
    ∃ φ : Ket e, (pure ψ).relabel f = pure φ := by
  refine ⟨⟨fun i => ψ (f i), (f.sum_comp (fun x => ‖ψ x‖ ^ 2)).trans ψ.normalized'⟩, ?_⟩
  apply ext_m
  ext i j
  rfl

def prod (ρ : MState a) (σ : MState b) : MState (a × b) where
  M := ρ.M ⊗ₖ σ.M
  nonneg := HermitianMat.kronecker_nonneg ρ.nonneg σ.nonneg
  tr := by
    change (ρ.m ⊗ₖ σ.m).trace.re = 1
    rw [Matrix.trace_kronecker, ← HermitianMat.trace_eq_trace_complex ρ.M,
      ← HermitianMat.trace_eq_trace_complex σ.M, ρ.tr, σ.tr]
    simp

infixl:70 " ⊗ᴹ " => MState.prod

theorem pure_prod_pure (ψ : Ket a) (φ : Ket b) :
    pure (ψ.prod φ) = (pure ψ).prod (pure φ) := by
  apply ext_m
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [pure_apply, prod, m, HermitianMat.kronecker_mat, Matrix.kronecker_apply,
    Ket.prod, Ket.apply, star_mul']
  ring

def SWAP (ρ : MState (a × b)) : MState (b × a) :=
  ρ.relabel (Equiv.prodComm b a)

@[simp]
theorem SWAP_SWAP (ρ : MState (a × b)) : ρ.SWAP.SWAP = ρ := by
  apply ext_m
  ext ⟨i, j⟩ ⟨k, l⟩
  rfl

def assoc (ρ : MState ((a × b) × c)) : MState (a × b × c) :=
  ρ.relabel (Equiv.prodAssoc a b c).symm

def assoc' (ρ : MState (a × b × c)) : MState ((a × b) × c) :=
  ρ.relabel (Equiv.prodAssoc a b c)

@[simp]
theorem assoc'_assoc (ρ : MState ((a × b) × c)) : ρ.assoc.assoc' = ρ := by
  apply ext_m
  ext ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩
  rfl

@[simp]
theorem assoc_assoc' (ρ : MState (a × b × c)) : ρ.assoc'.assoc = ρ := by
  apply ext_m
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  rfl

theorem prod_assoc (ρ : MState a) (σ : MState b) (τ : MState c) :
    ρ.prod (σ.prod τ) = ((ρ.prod σ).prod τ).assoc := by
  apply ext_m
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  simp only [assoc, relabel_m, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply,
    prod, m, HermitianMat.kronecker_mat, Matrix.kronecker_apply, mul_assoc]

def traceLeft (ρ : MState (a × b)) : MState b where
  M := ρ.M.traceLeft
  nonneg := HermitianMat.traceLeft_nonneg ρ.nonneg
  tr := by
    change ρ.m.traceLeft.trace.re = 1
    rw [Matrix.traceLeft_trace]
    exact ρ.tr

def traceRight (ρ : MState (a × b)) : MState a where
  M := ρ.M.traceRight
  nonneg := HermitianMat.traceRight_nonneg ρ.nonneg
  tr := by
    change ρ.m.traceRight.trace.re = 1
    rw [Matrix.traceRight_trace]
    exact ρ.tr

@[simp]
theorem traceLeft_M (ρ : MState (a × b)) : ρ.traceLeft.M = ρ.M.traceLeft := rfl

@[simp]
theorem traceRight_M (ρ : MState (a × b)) : ρ.traceRight.M = ρ.M.traceRight := rfl

@[simp]
theorem traceLeft_prod_eq (ρ : MState a) (σ : MState b) : (ρ.prod σ).traceLeft = σ := by
  apply ext_m
  ext i j
  change (∑ k : a, ρ.m k k * σ.m i j) = σ.m i j
  rw [← Finset.sum_mul, ρ.tr', one_mul]

@[simp]
theorem traceRight_prod_eq (ρ : MState a) (σ : MState b) : (ρ.prod σ).traceRight = ρ := by
  apply ext_m
  ext i j
  change (∑ k : b, ρ.m i j * σ.m k k) = ρ.m i j
  rw [← Finset.mul_sum, σ.tr', mul_one]

@[simp]
theorem traceLeft_SWAP (ρ : MState (a × b)) : ρ.SWAP.traceLeft = ρ.traceRight := by
  apply ext_m
  ext i j
  rfl

@[simp]
theorem traceRight_SWAP (ρ : MState (a × b)) : ρ.SWAP.traceRight = ρ.traceLeft := by
  apply ext_m
  ext i j
  rfl

theorem traceLeft_right_assoc (ρ : MState ((a × b) × c)) :
    ρ.assoc.traceLeft.traceRight = ρ.traceRight.traceLeft := by
  apply ext_m
  ext i j
  change (∑ k : c, ∑ l : a, ρ.m ((l, i), k) ((l, j), k)) =
    ∑ l : a, ∑ k : c, ρ.m ((l, i), k) ((l, j), k)
  exact Finset.sum_comm

theorem traceRight_assoc (ρ : MState ((a × b) × c)) :
    ρ.assoc.traceRight = ρ.traceRight.traceRight := by
  apply ext_m
  ext i j
  change (∑ p : b × c, ρ.m ((i, p.1), p.2) ((j, p.1), p.2)) =
    ∑ k : b, ∑ l : c, ρ.m ((i, k), l) ((j, k), l)
  exact Fintype.sum_prod_type _

theorem traceRight_left_assoc' (ρ : MState (a × b × c)) :
    ρ.assoc'.traceRight.traceLeft = ρ.traceLeft.traceRight := by
  apply ext_m
  ext i j
  change (∑ l : a, ∑ k : c, ρ.m (l, i, k) (l, j, k)) =
    ∑ k : c, ∑ l : a, ρ.m (l, i, k) (l, j, k)
  exact Finset.sum_comm

@[simp]
theorem traceRight_right_assoc' (ρ : MState (a × b × c)) :
    ρ.assoc'.traceRight.traceRight = ρ.traceRight := by
  apply ext_m
  ext i j
  change (∑ k : b, ∑ l : c, ρ.m (i, k, l) (j, k, l)) =
    ∑ p : b × c, ρ.m (i, p.1, p.2) (j, p.1, p.2)
  exact (Fintype.sum_prod_type (fun p : b × c => ρ.m (i, p.1, p.2) (j, p.1, p.2))).symm

def spectrum (ρ : MState d) : ProbDistribution d :=
  ProbDistribution.mk' ρ.M.H.eigenvalues
    (fun i => ρ.psd.eigenvalues_nonneg i)
    (by rw [HermitianMat.sum_eigenvalues_eq_trace, ρ.tr])

theorem eigenvalue_nonneg (ρ : MState d) (k : d) : 0 ≤ ρ.M.H.eigenvalues k :=
  ρ.psd.eigenvalues_nonneg k

theorem eigenvalues_eq_of_charpoly_eq {A B : HermitianMat d ℂ}
    (hcp : A.mat.charpoly = B.mat.charpoly) :
    A.H.eigenvalues = B.H.eigenvalues := by
  have h0 : A.H.eigenvalues₀ = B.H.eigenvalues₀ := by
    have hsort : (Finset.univ.val.map A.H.eigenvalues₀) = (Finset.univ.val.map B.H.eigenvalues₀) := by
      have hA := A.H.roots_charpoly_eq_eigenvalues
      have hB := B.H.roots_charpoly_eq_eigenvalues
      rw [hcp] at hA
      have heq : (Finset.univ.val.map (Complex.ofReal ∘ A.H.eigenvalues)) =
          (Finset.univ.val.map (Complex.ofReal ∘ B.H.eigenvalues)) := by
        simpa [Function.comp_def] using hA.symm.trans hB
      have hmap : ∀ (M : HermitianMat d ℂ),
          Finset.univ.val.map (Complex.ofReal ∘ M.H.eigenvalues) =
          (Finset.univ.val.map M.H.eigenvalues₀).map Complex.ofReal := fun M => by
        rw [Multiset.map_map]
        have hperm : Finset.univ.val.map M.H.eigenvalues = Finset.univ.val.map M.H.eigenvalues₀ := by
          let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d))).symm
          have huniv : Finset.univ.val.map e = (Finset.univ : Finset (Fin (Fintype.card d))).val := by
            simpa [Finset.map_eq_image] using congrArg Finset.val (Finset.map_univ_equiv e)
          change Finset.univ.val.map (M.H.eigenvalues₀ ∘ e) = _
          rw [← Multiset.map_map, huniv]
        rw [← Multiset.map_map, hperm, Multiset.map_map]
      rw [hmap A, hmap B] at heq
      exact Multiset.map_injective Complex.ofReal_injective heq
    have hA_anti := A.H.eigenvalues₀_antitone
    have hB_anti := B.H.eigenvalues₀_antitone
    have hcnt : ∀ (r : ℝ),
        (Finset.univ.filter (fun i : Fin (Fintype.card d) => r ≤ A.H.eigenvalues₀ i)).card =
        (Finset.univ.filter (fun i : Fin (Fintype.card d) => r ≤ B.H.eigenvalues₀ i)).card := by
      intro r
      have h1 : ∀ (f : Fin (Fintype.card d) → ℝ),
          (Finset.univ.filter (fun i => r ≤ f i)).card =
          Multiset.countP (fun x => r ≤ x) (Finset.univ.val.map f) := fun f => by
        rw [Multiset.countP_map]
        rfl
      rw [h1, h1, hsort]
    funext i
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle_B : i.val + 1 ≤ (Finset.univ.filter (fun j : Fin (Fintype.card d) =>
          B.H.eigenvalues₀ i ≤ B.H.eigenvalues₀ j)).card := by
        have hsub : Finset.univ.filter (fun j : Fin (Fintype.card d) => j ≤ i) ⊆
            Finset.univ.filter (fun j : Fin (Fintype.card d) => B.H.eigenvalues₀ i ≤ B.H.eigenvalues₀ j) := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact hB_anti hj
        have hcard : (Finset.univ.filter (fun j : Fin (Fintype.card d) => j ≤ i)).card = i.val + 1 := by
          have hset : Finset.univ.filter (fun j : Fin (Fintype.card d) => j ≤ i) = Finset.Iic i := by
            ext j; simp
          rw [hset, Fin.card_Iic]
        rw [← hcard]
        exact Finset.card_le_card hsub
      have hlt_A : (Finset.univ.filter (fun j : Fin (Fintype.card d) =>
          B.H.eigenvalues₀ i ≤ A.H.eigenvalues₀ j)).card ≤ i.val := by
        have hsub : Finset.univ.filter (fun j : Fin (Fintype.card d) =>
            B.H.eigenvalues₀ i ≤ A.H.eigenvalues₀ j) ⊆
            Finset.univ.filter (fun j : Fin (Fintype.card d) => j < i) := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          by_contra hji
          have hij : i ≤ j := not_lt.mp hji
          linarith [hA_anti hij]
        have hcard : (Finset.univ.filter (fun j : Fin (Fintype.card d) => j < i)).card = i.val := by
          have hset : Finset.univ.filter (fun j : Fin (Fintype.card d) => j < i) = Finset.Iio i := by
            ext j; simp
          rw [hset, Fin.card_Iio]
        rw [← hcard]
        exact Finset.card_le_card hsub
      have heq := hcnt (B.H.eigenvalues₀ i)
      omega
    · have hle_A : i.val + 1 ≤ (Finset.univ.filter (fun j : Fin (Fintype.card d) =>
          A.H.eigenvalues₀ i ≤ A.H.eigenvalues₀ j)).card := by
        have hsub : Finset.univ.filter (fun j : Fin (Fintype.card d) => j ≤ i) ⊆
            Finset.univ.filter (fun j : Fin (Fintype.card d) => A.H.eigenvalues₀ i ≤ A.H.eigenvalues₀ j) := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact hA_anti hj
        have hcard : (Finset.univ.filter (fun j : Fin (Fintype.card d) => j ≤ i)).card = i.val + 1 := by
          have hset : Finset.univ.filter (fun j : Fin (Fintype.card d) => j ≤ i) = Finset.Iic i := by
            ext j; simp
          rw [hset, Fin.card_Iic]
        rw [← hcard]
        exact Finset.card_le_card hsub
      have hlt_B : (Finset.univ.filter (fun j : Fin (Fintype.card d) =>
          A.H.eigenvalues₀ i ≤ B.H.eigenvalues₀ j)).card ≤ i.val := by
        have hsub : Finset.univ.filter (fun j : Fin (Fintype.card d) =>
            A.H.eigenvalues₀ i ≤ B.H.eigenvalues₀ j) ⊆
            Finset.univ.filter (fun j : Fin (Fintype.card d) => j < i) := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          by_contra hji
          have hij : i ≤ j := not_lt.mp hji
          linarith [hB_anti hij]
        have hcard : (Finset.univ.filter (fun j : Fin (Fintype.card d) => j < i)).card = i.val := by
          have hset : Finset.univ.filter (fun j : Fin (Fintype.card d) => j < i) = Finset.Iio i := by
            ext j; simp
          rw [hset, Fin.card_Iio]
        rw [← hcard]
        exact Finset.card_le_card hsub
      have heq := hcnt (A.H.eigenvalues₀ i)
      omega
  funext i
  change A.H.eigenvalues₀ _ = B.H.eigenvalues₀ _
  rw [h0]

theorem U_conj_spectrum_eq (ρ : MState d) (U : 𝐔[d]) :
    (ρ.U_conj U).spectrum = ρ.spectrum := by
  have hcp : (ρ.U_conj U).m.charpoly = ρ.m.charpoly := by
    change (U.val * ρ.m * U.valᴴ).charpoly = ρ.m.charpoly
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
    have hU : U.valᴴ * U.val = 1 := Unitary.coe_star_mul_self U
    rw [hU, Matrix.one_mul]
  have hev := eigenvalues_eq_of_charpoly_eq hcp
  ext i
  exact congrFun hev i

theorem spectrum_prod (ρ : MState a) (σ : MState b) :
    ∃ e : a × b ≃ a × b, ∀ p : a × b,
      (ρ.prod σ).spectrum (e p) = ρ.spectrum p.1 * σ.spectrum p.2 := by
  let f : a × b → ℝ := (ρ.prod σ).M.H.eigenvalues
  let g : a × b → ℝ := fun p => ρ.M.H.eigenvalues p.1 * σ.M.H.eigenvalues p.2
  let D : HermitianMat (a × b) ℂ := HermitianMat.diagonal ℂ g
  let Uρ := ρ.M.H.eigenvectorUnitary
  let Uσ := σ.M.H.eigenvectorUnitary
  let W : 𝐔[a × b] := ⟨Uρ.val ⊗ₖ Uσ.val, Matrix.kronecker_mem_unitary Uρ.2 Uσ.2⟩
  have hconj : (ρ.prod σ).m = W.val * D.mat * W.valᴴ := by
    have hsρ : ρ.m = Uρ.val * Matrix.diagonal (fun i => (ρ.M.H.eigenvalues i : ℂ)) * Uρ.valᴴ := by
      simpa [Uρ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        ρ.M.H.spectral_theorem
    have hsσ : σ.m = Uσ.val * Matrix.diagonal (fun j => (σ.M.H.eigenvalues j : ℂ)) * Uσ.valᴴ := by
      simpa [Uσ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        σ.M.H.spectral_theorem
    change ρ.m ⊗ₖ σ.m = (Uρ.val ⊗ₖ Uσ.val) * D.mat * (Uρ.val ⊗ₖ Uσ.val)ᴴ
    rw [Matrix.conjTranspose_kronecker]
    conv_lhs => rw [hsρ, hsσ]
    rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
    congr 2
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [D, g, HermitianMat.diagonal_mat, Matrix.diagonal_apply, Matrix.kronecker_apply,
      Prod.mk.injEq, Complex.ofReal_mul]
    by_cases h1 : i = i' <;> by_cases h2 : j = j' <;> simp [h1, h2]
  have hcp : (ρ.prod σ).m.charpoly = D.mat.charpoly := by
    rw [hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
    have hW : W.valᴴ * W.val = 1 := Unitary.coe_star_mul_self W
    rw [hW, Matrix.one_mul]
  have hroots : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val := by
    have h1 := (ρ.prod σ).M.H.roots_charpoly_eq_eigenvalues
    rw [hcp] at h1
    have hD : D.mat.charpoly.roots = Multiset.map (fun p => (g p : ℂ)) Finset.univ.val := by
      rw [HermitianMat.diagonal_mat, Matrix.charpoly_diagonal]
      have hprod : (∏ p : a × b, (Polynomial.X - Polynomial.C (g p : ℂ))).roots =
          (Finset.univ.val.map fun p => (g p : ℂ)) := by
        simpa [Multiset.map_map] using
          Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map fun p => (g p : ℂ))
      simpa [Function.comp_def] using hprod
    rw [hD] at h1
    have hmap : Multiset.map Complex.ofReal (Multiset.map f Finset.univ.val) =
        Multiset.map Complex.ofReal (Multiset.map g Finset.univ.val) := by
      simpa [Multiset.map_map, Function.comp_def, f] using h1.symm
    exact Multiset.map_injective Complex.ofReal_injective hmap
  let eqF : a × b ≃ Fin (Fintype.card (a × b)) := Fintype.equivFin (a × b)
  let sf := Tuple.sort (f ∘ eqF.symm)
  let sg := Tuple.sort (g ∘ eqF.symm)
  have hmono_eq : ∀ i : Fin (Fintype.card (a × b)),
      (f ∘ eqF.symm ∘ sf) i = (g ∘ eqF.symm ∘ sg) i := by
    let F1 := f ∘ eqF.symm ∘ sf
    let G1 := g ∘ eqF.symm ∘ sg
    have hF1 : Monotone F1 := Tuple.monotone_sort (f ∘ eqF.symm)
    have hG1 : Monotone G1 := Tuple.monotone_sort (g ∘ eqF.symm)
    have hm1 : Multiset.map F1 Finset.univ.val = Multiset.map G1 Finset.univ.val := by
      have hmap_equiv : ∀ (q : Fin (Fintype.card (a × b)) ≃ a × b) (h : a × b → ℝ),
          Multiset.map (h ∘ q) Finset.univ.val = Multiset.map h Finset.univ.val := fun q h => by
        rw [← Multiset.map_map]
        congr 1
        exact congrArg Finset.val (Finset.map_univ_equiv q)
      have h1 : Multiset.map F1 Finset.univ.val = Multiset.map f Finset.univ.val :=
        hmap_equiv (sf.trans eqF.symm) f
      have h2 : Multiset.map G1 Finset.univ.val = Multiset.map g Finset.univ.val :=
        hmap_equiv (sg.trans eqF.symm) g
      rw [h1, h2, hroots]
    have hcnt : ∀ c : ℝ,
        (Finset.univ.filter (fun j => F1 j ≤ c)).card =
        (Finset.univ.filter (fun j => G1 j ≤ c)).card := fun c => by
      have hcf : ∀ (H : Fin (Fintype.card (a × b)) → ℝ),
          (Finset.univ.filter (fun j => H j ≤ c)).card =
          Multiset.countP (fun x => x ≤ c) (Finset.univ.val.map H) := fun H => by
        rw [Multiset.countP_map]
        rfl
      rw [hcf F1, hcf G1, hm1]
    intro i
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hge_F : i.val + 1 ≤ (Finset.univ.filter (fun j => F1 j ≤ F1 i)).card := by
        have hsub : Finset.univ.filter (fun j => j ≤ i) ⊆
            Finset.univ.filter (fun j => F1 j ≤ F1 i) := fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact hF1 hj
        have hcard : (Finset.univ.filter (fun j => j ≤ i)).card = i.val + 1 := by
          have : Finset.univ.filter (fun j => j ≤ i) = Finset.Iic i := by ext j; simp
          rw [this, Fin.card_Iic]
        rw [← hcard]; exact Finset.card_le_card hsub
      have hlt_G : (Finset.univ.filter (fun j => G1 j ≤ F1 i)).card ≤ i.val := by
        have hsub : Finset.univ.filter (fun j => G1 j ≤ F1 i) ⊆
            Finset.univ.filter (fun j => j < i) := fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          by_contra hji
          linarith [hG1 (not_lt.mp hji)]
        have hcard : (Finset.univ.filter (fun j => j < i)).card = i.val := by
          have : Finset.univ.filter (fun j => j < i) = Finset.Iio i := by ext j; simp
          rw [this, Fin.card_Iio]
        rw [← hcard]; exact Finset.card_le_card hsub
      have := hcnt (F1 i); omega
    · have hge_G : i.val + 1 ≤ (Finset.univ.filter (fun j => G1 j ≤ G1 i)).card := by
        have hsub : Finset.univ.filter (fun j => j ≤ i) ⊆
            Finset.univ.filter (fun j => G1 j ≤ G1 i) := fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact hG1 hj
        have hcard : (Finset.univ.filter (fun j => j ≤ i)).card = i.val + 1 := by
          have : Finset.univ.filter (fun j => j ≤ i) = Finset.Iic i := by ext j; simp
          rw [this, Fin.card_Iic]
        rw [← hcard]; exact Finset.card_le_card hsub
      have hlt_F : (Finset.univ.filter (fun j => F1 j ≤ G1 i)).card ≤ i.val := by
        have hsub : Finset.univ.filter (fun j => F1 j ≤ G1 i) ⊆
            Finset.univ.filter (fun j => j < i) := fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          by_contra hji
          linarith [hF1 (not_lt.mp hji)]
        have hcard : (Finset.univ.filter (fun j => j < i)).card = i.val := by
          have : Finset.univ.filter (fun j => j < i) = Finset.Iio i := by ext j; simp
          rw [this, Fin.card_Iio]
        rw [← hcard]; exact Finset.card_le_card hsub
      have := hcnt (G1 i); omega
  refine ⟨eqF.trans (sg.symm.trans (sf.trans eqF.symm)), fun p => ?_⟩
  apply Prob.ext
  have h := hmono_eq (sg.symm (eqF p))
  simpa [Function.comp_def, f, g, MState.spectrum, ProbDistribution.mk'] using h

theorem spectrum_pure_eq_constant (ψ : Ket d) :
    ∃ i₀ : d, (pure ψ).spectrum = ProbDistribution.constant i₀ := by
  have hsq : (pure ψ).m * (pure ψ).m = (pure ψ).m := by
    ext i j
    simp only [Matrix.mul_apply, pure_apply, Ket.apply]
    have h1 : (∑ k : d, ψ.vec i * star (ψ.vec k) * (ψ.vec k * star (ψ.vec j))) =
        ψ.vec i * (∑ k : d, ((‖ψ.vec k‖ ^ 2 : ℝ) : ℂ)) * star (ψ.vec j) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hc : star (ψ.vec k) * ψ.vec k = ((‖ψ.vec k‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      calc ψ.vec i * star (ψ.vec k) * (ψ.vec k * star (ψ.vec j))
        _ = ψ.vec i * (star (ψ.vec k) * ψ.vec k) * star (ψ.vec j) := by ring
        _ = ψ.vec i * ((‖ψ.vec k‖ ^ 2 : ℝ) : ℂ) * star (ψ.vec j) := by rw [hc]
    rw [h1]
    have hnorm : (∑ k : d, ((‖ψ.vec k‖ ^ 2 : ℝ) : ℂ)) = 1 := by
      exact_mod_cast ψ.normalized'
    rw [hnorm, mul_one]
  have hev01 : ∀ i : d, (pure ψ).M.H.eigenvalues i = 0 ∨ (pure ψ).M.H.eigenvalues i = 1 := by
    intro i
    have hnorm_sq : ‖(pure ψ).M‖ ^ 2 = (pure ψ).M.trace := by
      rw [← real_inner_self_eq_norm_sq, HermitianMat.inner_eq_re_trace, hsq,
        HermitianMat.trace_eq_re_trace]
    rw [HermitianMat.norm_eq_sum_eigenvalues_sq, ← HermitianMat.sum_eigenvalues_eq_trace] at hnorm_sq
    have hdiff : ∑ k : d, (pure ψ).M.H.eigenvalues k * (1 - (pure ψ).M.H.eigenvalues k) = 0 := by
      have : ∑ k : d, (pure ψ).M.H.eigenvalues k * (1 - (pure ψ).M.H.eigenvalues k) =
          (∑ k : d, (pure ψ).M.H.eigenvalues k) - ∑ k : d, (pure ψ).M.H.eigenvalues k ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      linarith
    have hnn : ∀ k ∈ Finset.univ,
        0 ≤ (pure ψ).M.H.eigenvalues k * (1 - (pure ψ).M.H.eigenvalues k) := fun k _ =>
      mul_nonneg ((pure ψ).spectrum k).2.1 (sub_nonneg.mpr ((pure ψ).spectrum k).2.2)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  have hsum : ∑ i : d, (pure ψ).M.H.eigenvalues i = 1 := (pure ψ).spectrum.normalized
  have hex : ∃ i₀ : d, (pure ψ).M.H.eigenvalues i₀ = 1 := by
    by_contra h
    push_neg at h
    have hall0 : ∀ i : d, (pure ψ).M.H.eigenvalues i = 0 := fun i =>
      (hev01 i).resolve_right (h i)
    simp [hall0] at hsum
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨i₀, ProbDistribution.constant_of_exists_one (Prob.ext hi₀)⟩

theorem spectralDecomposition (ρ : MState d) :
    ∃ ψs : d → Ket d, ρ.M = ∑ i, (ρ.spectrum i : ℝ) • (pure (ψs i)).M := by
  let ψs : d → Ket d := fun i =>
    ⟨(ρ.M.H.eigenvectorBasis i).ofLp, by
      have h1 := ρ.M.H.eigenvectorBasis.orthonormal.1 i
      rw [← EuclideanSpace.norm_sq_eq, h1]
      norm_num⟩
  refine ⟨ψs, ?_⟩
  apply HermitianMat.ext
  rw [HermitianMat.mat_finset_sum]
  have hspec : ρ.m = ρ.M.H.eigenvectorUnitary.val *
      Matrix.diagonal (fun i => (ρ.M.H.eigenvalues i : ℂ)) *
      ρ.M.H.eigenvectorUnitary.valᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      ρ.M.H.spectral_theorem
  rw [mat_M, hspec]
  ext j k
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    Matrix.IsHermitian.eigenvectorUnitary_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (ρ.M.H.eigenvectorBasis i).ofLp j * (ρ.M.H.eigenvalues i : ℂ) *
      star ((ρ.M.H.eigenvectorBasis i).ofLp k) =
    (ρ.M.H.eigenvalues i : ℂ) * ((ρ.M.H.eigenvectorBasis i).ofLp j *
      star ((ρ.M.H.eigenvectorBasis i).ofLp k))
  ring

def purify (ρ : MState d) : Ket (d × d) where
  vec p := ((Real.sqrt (ρ.M.H.eigenvalues p.2) : ℝ) : ℂ) * (ρ.M.H.eigenvectorBasis p.2).ofLp p.1
  normalized' := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hcol : ∀ k : d, ∑ i : d, ‖((Real.sqrt (ρ.M.H.eigenvalues k) : ℝ) : ℂ) *
        (ρ.M.H.eigenvectorBasis k).ofLp i‖ ^ 2 = ρ.M.H.eigenvalues k := fun k => by
      simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (ρ.psd.eigenvalues_nonneg k), ← Finset.mul_sum]
      have h1 := ρ.M.H.eigenvectorBasis.orthonormal.1 k
      rw [← EuclideanSpace.norm_sq_eq, h1]
      norm_num
    simp_rw [hcol]
    rw [HermitianMat.sum_eigenvalues_eq_trace, ρ.tr]

theorem purify_spec (ρ : MState d) : (pure ρ.purify).traceRight = ρ := by
  apply ext_m
  have hspec : ρ.m = ρ.M.H.eigenvectorUnitary.val *
      Matrix.diagonal (fun i => (ρ.M.H.eigenvalues i : ℂ)) *
      ρ.M.H.eigenvectorUnitary.valᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      ρ.M.H.spectral_theorem
  rw [hspec]
  ext i j
  change (∑ k : d, (pure ρ.purify).m (i, k) (j, k)) = _
  simp only [pure_apply, purify, Ket.apply, star_mul', Complex.star_def, Complex.conj_ofReal,
    Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    Matrix.IsHermitian.eigenvectorUnitary_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsq : ((Real.sqrt (ρ.M.H.eigenvalues k) : ℝ) : ℂ) *
      ((Real.sqrt (ρ.M.H.eigenvalues k) : ℝ) : ℂ) = (ρ.M.H.eigenvalues k : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (ρ.psd.eigenvalues_nonneg k)
  calc ((Real.sqrt (ρ.M.H.eigenvalues k) : ℝ) : ℂ) * (ρ.M.H.eigenvectorBasis k).ofLp i *
        (((Real.sqrt (ρ.M.H.eigenvalues k) : ℝ) : ℂ) *
          (starRingEnd ℂ) ((ρ.M.H.eigenvectorBasis k).ofLp j))
    _ = (ρ.M.H.eigenvectorBasis k).ofLp i *
        (((Real.sqrt (ρ.M.H.eigenvalues k) : ℝ) : ℂ) *
          ((Real.sqrt (ρ.M.H.eigenvalues k) : ℝ) : ℂ)) *
        (starRingEnd ℂ) ((ρ.M.H.eigenvectorBasis k).ofLp j) := by ring
    _ = (ρ.M.H.eigenvectorBasis k).ofLp i * (ρ.M.H.eigenvalues k : ℂ) *
        (starRingEnd ℂ) ((ρ.M.H.eigenvectorBasis k).ofLp j) := by rw [hsq]

def purity (ρ : MState d) : ℝ := ⟪ρ.M, ρ.M⟫

theorem purity_le_one (ρ : MState d) : ρ.purity ≤ 1 := by
  have h1 : ρ.purity = ∑ i : d, ρ.M.H.eigenvalues i ^ 2 := by
    rw [purity, real_inner_self_eq_norm_sq, HermitianMat.norm_eq_sum_eigenvalues_sq]
  rw [h1, ← ρ.spectrum.normalized]
  refine Finset.sum_le_sum fun i _ => ?_
  have h0 : 0 ≤ ρ.M.H.eigenvalues i := (ρ.spectrum i).2.1
  have hle : ρ.M.H.eigenvalues i ≤ 1 := (ρ.spectrum i).2.2
  change ρ.M.H.eigenvalues i ^ 2 ≤ ρ.M.H.eigenvalues i
  nlinarith

theorem pure_iff_purity_one (ρ : MState d) :
    (∃ ψ : Ket d, ρ = pure ψ) ↔ ρ.purity = 1 := by
  constructor
  · rintro ⟨ψ, rfl⟩
    rw [purity, real_inner_self_eq_norm_sq, HermitianMat.norm_eq_sum_eigenvalues_sq]
    obtain ⟨i₀, hi₀⟩ := spectrum_pure_eq_constant ψ
    have hval : ∀ i : d, (pure ψ).M.H.eigenvalues i = if i₀ = i then 1 else 0 := fun i => by
      have h := congrArg (fun p : ProbDistribution d => (p i : ℝ)) hi₀
      change (pure ψ).M.H.eigenvalues i = ((ProbDistribution.constant i₀ i : Prob) : ℝ) at h
      rw [ProbDistribution.constant_eq] at h
      split_ifs at h ⊢ <;> simpa using h
    simp [hval]
  · intro hp
    have hsum : ∑ i : d, ρ.M.H.eigenvalues i * (1 - ρ.M.H.eigenvalues i) = 0 := by
      have h1 : ρ.purity = ∑ i : d, ρ.M.H.eigenvalues i ^ 2 := by
        rw [purity, real_inner_self_eq_norm_sq, HermitianMat.norm_eq_sum_eigenvalues_sq]
      have htr : ∑ i : d, ρ.M.H.eigenvalues i = 1 := ρ.spectrum.normalized
      have heq : ∑ i : d, ρ.M.H.eigenvalues i * (1 - ρ.M.H.eigenvalues i) =
          (∑ i : d, ρ.M.H.eigenvalues i) - ∑ i : d, ρ.M.H.eigenvalues i ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ ρ.M.H.eigenvalues i * (1 - ρ.M.H.eigenvalues i) := fun i _ =>
      mul_nonneg (ρ.spectrum i).2.1 (sub_nonneg.mpr (ρ.spectrum i).2.2)
    have h01 : ∀ i : d, ρ.M.H.eigenvalues i = 0 ∨ ρ.M.H.eigenvalues i = 1 := fun i => by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hi with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    have hex : ∃ i₀ : d, ρ.M.H.eigenvalues i₀ = 1 := by
      by_contra h
      push_neg at h
      have hall : ∀ i : d, ρ.M.H.eigenvalues i = 0 := fun i => (h01 i).resolve_right (h i)
      have htr : ∑ i : d, ρ.M.H.eigenvalues i = 1 := ρ.spectrum.normalized
      simp [hall] at htr
    obtain ⟨i₀, hi₀⟩ := hex
    have hconst : ρ.spectrum = ProbDistribution.constant i₀ :=
      ProbDistribution.constant_of_exists_one (Prob.ext hi₀)
    obtain ⟨ψs, hdecomp⟩ := ρ.spectralDecomposition
    refine ⟨ψs i₀, ext ?_⟩
    rw [hdecomp, hconst]
    have hterm : ∀ i : d, ((ProbDistribution.constant i₀ i : Prob) : ℝ) • (pure (ψs i)).M =
        if i₀ = i then (pure (ψs i₀)).M else 0 := fun i => by
      rw [ProbDistribution.constant_eq]
      split_ifs with h
      · subst h; simp
      · simp
    simp_rw [hterm]
    simp

theorem eq_of_sum_eq_pure {ι : Type*} {s : Finset ι} {p : ι → ℝ} {ρs : ι → MState d}
    {ρ : MState d} (hpure : ρ.purity = 1) (hsum : ρ.M = ∑ i ∈ s, p i • (ρs i).M)
    (hnn : ∀ i ∈ s, 0 ≤ p i) (hsum1 : ∑ i ∈ s, p i = 1) :
    ∀ i ∈ s, 0 < p i → ρs i = ρ := by
  have hnorm : ‖ρ.M‖ = 1 := by
    have hsq : ‖ρ.M‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      exact hpure
    nlinarith [norm_nonneg ρ.M]
  have hle1 : ∀ i : ι, ‖(ρs i).M‖ ≤ 1 := fun i => by
    have hsq : ‖(ρs i).M‖ ^ 2 ≤ 1 := by
      rw [← real_inner_self_eq_norm_sq]
      exact (ρs i).purity_le_one
    nlinarith [norm_nonneg (ρs i).M]
  have hinner_le : ∀ i : ι, ⟪ρ.M, (ρs i).M⟫ ≤ 1 := fun i => by
    calc ⟪ρ.M, (ρs i).M⟫ ≤ ‖ρ.M‖ * ‖(ρs i).M‖ := real_inner_le_norm ρ.M (ρs i).M
      _ ≤ 1 * 1 := mul_le_mul hnorm.le (hle1 i) (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  have hsum_inner : ∑ i ∈ s, p i * (1 - ⟪ρ.M, (ρs i).M⟫) = 0 := by
    have h1 : ∑ i ∈ s, p i * ⟪ρ.M, (ρs i).M⟫ = 1 := by
      have hl : ⟪ρ.M, ∑ i ∈ s, p i • (ρs i).M⟫ = ∑ i ∈ s, p i * ⟪ρ.M, (ρs i).M⟫ := by
        change (HermitianMat.innerₗ ρ.M) (∑ i ∈ s, p i • (ρs i).M) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul]
        rfl
      rw [← hl, ← hsum]
      exact hpure
    have h2 : ∑ i ∈ s, p i * (1 - ⟪ρ.M, (ρs i).M⟫) =
        (∑ i ∈ s, p i) - ∑ i ∈ s, p i * ⟪ρ.M, (ρs i).M⟫ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  intro i hi hpi
  have hterm0 : p i * (1 - ⟪ρ.M, (ρs i).M⟫) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j hj =>
      mul_nonneg (hnn j hj) (sub_nonneg.mpr (hinner_le j))).mp hsum_inner i hi
  have hinner1 : ⟪ρ.M, (ρs i).M⟫ = 1 := by
    have := (mul_eq_zero.mp hterm0).resolve_left hpi.ne'
    linarith
  have hdist : ‖(ρs i).M - ρ.M‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, real_inner_comm, hinner1, hnorm]
    have hsq : ‖(ρs i).M‖ ^ 2 ≤ 1 := by
      rw [← real_inner_self_eq_norm_sq]
      exact (ρs i).purity_le_one
    linarith
  have hzero : (ρs i).M - ρ.M = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hdist (sq_nonneg _)))
  exact ext (sub_eq_zero.mp hzero)

end MState

theorem traceRight_pure_MES {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] :
    (MState.pure (Ket.MES d)).traceRight = MState.uniform := by
  apply MState.ext_m
  ext i j
  change (∑ k : d, (MState.pure (Ket.MES d)).m (i, k) (j, k)) =
    (MState.uniform (d := d)).m i j
  have hcard : (0 : ℝ) < Fintype.card d := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : (((Real.sqrt (Fintype.card d) : ℝ) : ℂ)⁻¹) *
      (((Real.sqrt (Fintype.card d) : ℝ) : ℂ)⁻¹) = ((Fintype.card d : ℝ)⁻¹ : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hcard.le]
  simp only [MState.pure_apply, Ket.MES, Ket.apply, MState.uniform, MState.ofClassical,
    MState.m, HermitianMat.diagonal_mat, Matrix.diagonal_apply, ProbDistribution.uniform_def]
  by_cases hij : i = j
  · subst hij
    have hite : ∀ k : d, (if i = k then (((Real.sqrt (Fintype.card d) : ℝ) : ℂ)⁻¹) else 0) *
        star (if i = k then (((Real.sqrt (Fintype.card d) : ℝ) : ℂ)⁻¹) else 0) =
        if k = i then ((Fintype.card d : ℝ)⁻¹ : ℂ) else 0 := fun k => by
      by_cases hki : k = i
      · subst hki
        simp only [ite_true, star_inv₀, Complex.star_def, Complex.conj_ofReal]
        exact hsq
      · have hik : i ≠ k := Ne.symm hki
        simp [hik, hki]
    simp_rw [hite]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact (Complex.ofReal_inv (Fintype.card d : ℝ)).symm
  · simp only [hij, ite_false]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hik : i = k
    · subst hik
      simp [Ne.symm hij]
    · simp [hik]
