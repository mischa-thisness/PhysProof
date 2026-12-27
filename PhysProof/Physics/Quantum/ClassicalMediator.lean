import PhysProof.QuantumInfo.Entanglement
import PhysProof.Util.AssertPureKernel
import TauCeti.Analysis.Convex.Caratheodory

/-! Classical Mediators Do Not Entangle — Local steps through a finite mediator, exactly classical before each step and uncorrelated at the start, keep separable systems separable. Assumed: no direct coupling. Test: BMV, not done. -/

noncomputable section

open scoped BigOperators ComplexOrder Matrix MatrixOrder Kronecker

namespace PhysProof.Quantum.ClassicalMediator

variable {a b g : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype g] [DecidableEq g]

def firstWithMediator (a b g : Type*) : (a × b) × g ≃ (a × g) × b where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def secondWithMediator (a b g : Type*) : (a × b) × g ≃ (b × g) × a where
  toFun p := ((p.1.2, p.2), p.1.1)
  invFun p := ((p.2, p.1.1), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

set_option genInjectivity false in
set_option genSizeOfSpec false in
inductive LocalStep (a b g : Type*) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype g] [DecidableEq g] where
  | first (T : CPTPMap (a × g) (a × g))
  | second (T : CPTPMap (b × g) (b × g))

def LocalStep.apply : LocalStep a b g → MState ((a × b) × g) → MState ((a × b) × g)
  | .first T, ρ => ((T.prod (CPTPMap.id : CPTPMap b b)) (ρ.relabel (firstWithMediator a b g).symm)).relabel
      (firstWithMediator a b g)
  | .second T, ρ => ((T.prod (CPTPMap.id : CPTPMap a a)) (ρ.relabel (secondWithMediator a b g).symm)).relabel
      (secondWithMediator a b g)

def run : List (LocalStep a b g) → MState ((a × b) × g) → MState ((a × b) × g)
  | [], ρ => ρ
  | s :: l, ρ => run l (s.apply ρ)

def IsClassicalMediator (ρ : MState ((a × b) × g)) : Prop :=
  ∀ p q : a × b, ∀ k l : g, k ≠ l → ρ.m (p, k) (q, l) = 0

def ClassicalBeforeEachStep : List (LocalStep a b g) → MState ((a × b) × g) → Prop
  | [], _ => True
  | s :: l, ρ => IsClassicalMediator ρ ∧ ClassicalBeforeEachStep l (s.apply ρ)

def LocallyClassicallyMediated (ρ : MState (a × b)) : Prop :=
  ∃ (n : ℕ) (steps : List (LocalStep a b (Fin n))) (σ : MState (a × b)) (τ : MState (Fin n)),
    σ.IsSeparable ∧ ClassicalBeforeEachStep steps (σ.prod τ) ∧
      ρ = (run steps (σ.prod τ)).traceRight

def productCone (a b : Type*) [Fintype a] [Fintype b] :
    AddSubmonoid (Matrix (a × b) (a × b) ℂ) :=
  AddSubmonoid.closure
    {M | ∃ (A : Matrix a a ℂ) (B : Matrix b b ℂ), A.PosSemidef ∧ B.PosSemidef ∧ M = A ⊗ₖ B}

omit [DecidableEq a] in
theorem conj_first_mem {M : Matrix (a × b) (a × b) ℂ} (hM : M ∈ productCone a b)
    (K : Matrix a a ℂ) :
    (K ⊗ₖ (1 : Matrix b b ℂ)) * M * (K ⊗ₖ (1 : Matrix b b ℂ))ᴴ ∈ productCone a b := by
  induction hM using AddSubmonoid.closure_induction with
  | mem M h =>
    obtain ⟨A, B, hA, hB, rfl⟩ := h
    refine AddSubmonoid.subset_closure ⟨K * A * Kᴴ, B, hA.mul_mul_conjTranspose_same K, hB, ?_⟩
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  | zero => simp
  | add M N _ _ hM hN => rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hM hN

omit [DecidableEq b] in
theorem conj_second_mem {M : Matrix (a × b) (a × b) ℂ} (hM : M ∈ productCone a b)
    (K : Matrix b b ℂ) :
    ((1 : Matrix a a ℂ) ⊗ₖ K) * M * ((1 : Matrix a a ℂ) ⊗ₖ K)ᴴ ∈ productCone a b := by
  induction hM using AddSubmonoid.closure_induction with
  | mem M h =>
    obtain ⟨A, B, hA, hB, rfl⟩ := h
    refine AddSubmonoid.subset_closure ⟨A, K * B * Kᴴ, hA, hB.mul_mul_conjTranspose_same K, ?_⟩
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  | zero => simp
  | add M N _ _ hM hN => rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hM hN

omit [DecidableEq a] [DecidableEq b] in
theorem smul_mem_productCone {M : Matrix (a × b) (a × b) ℂ} (hM : M ∈ productCone a b)
    {r : ℂ} (hr : 0 ≤ r) : r • M ∈ productCone a b := by
  induction hM using AddSubmonoid.closure_induction with
  | mem M h =>
    obtain ⟨A, B, hA, hB, rfl⟩ := h
    exact AddSubmonoid.subset_closure ⟨r • A, B, hA.smul hr, hB, (Matrix.smul_kronecker r A B).symm⟩
  | zero => simp
  | add M N _ _ hM hN => rw [smul_add]; exact add_mem hM hN

def productStates (a b : Type*) [Fintype a] [Fintype b] : Set (Matrix (a × b) (a × b) ℂ) :=
  {M | ∃ (A : Matrix a a ℂ) (B : Matrix b b ℂ), (A.PosSemidef ∧ A.trace = 1) ∧
    (B.PosSemidef ∧ B.trace = 1) ∧ M = A ⊗ₖ B}

omit [Fintype b] [DecidableEq a] in
theorem normalize {A : Matrix a a ℂ} (hA : A.PosSemidef) (h0 : A ≠ 0) :
    ∃ (t : ℝ) (A' : Matrix a a ℂ), 0 ≤ t ∧ A'.PosSemidef ∧ A'.trace = 1 ∧ A = (t : ℂ) • A' := by
  classical
  have ht : 0 ≤ A.trace := hA.trace_nonneg
  have hne : A.trace ≠ 0 := fun h => h0 (hA.trace_eq_zero_iff.mp h)
  have hre : ((A.trace.re : ℝ) : ℂ) = A.trace := by
    apply Complex.ext
    · simp
    · simpa using (Complex.le_def.mp ht).2
  refine ⟨A.trace.re, A.trace⁻¹ • A, (Complex.le_def.mp ht).1, hA.smul (inv_nonneg.mpr ht), ?_, ?_⟩
  · rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ hne]
  · rw [hre, smul_smul, mul_inv_cancel₀ hne, one_smul]

omit [DecidableEq a] [DecidableEq b] in
theorem trace_eq_one_of_mem_hull {M : Matrix (a × b) (a × b) ℂ}
    (hM : M ∈ convexHull ℝ (productStates a b)) : M.trace = 1 := by
  have hc : Convex ℝ {M : Matrix (a × b) (a × b) ℂ | M.trace = 1} := by
    intro X hX Y hY s t _ _ hst
    simp only [Set.mem_ofPred_eq] at hX hY ⊢
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hX, hY]
    simp only [Complex.real_smul, mul_one]
    exact_mod_cast hst
  refine convexHull_min ?_ hc hM
  rintro _ ⟨A, B, ⟨_, hA⟩, ⟨_, hB⟩, rfl⟩
  simp [Matrix.trace_kronecker, hA, hB]

omit [DecidableEq a] [DecidableEq b] in
theorem exists_hull_of_mem_productCone {M : Matrix (a × b) (a × b) ℂ}
    (hM : M ∈ productCone a b) :
    M = 0 ∨ ∃ t : ℝ, 0 < t ∧ ∃ X ∈ convexHull ℝ (productStates a b), M = t • X := by
  induction hM using AddSubmonoid.closure_induction with
  | mem M h =>
    obtain ⟨A, B, hA, hB, rfl⟩ := h
    by_cases hA0 : A = 0
    · exact Or.inl (by simp [hA0])
    by_cases hB0 : B = 0
    · exact Or.inl (by simp [hB0])
    obtain ⟨s, A', hs, hA', htA, rfl⟩ := normalize hA hA0
    obtain ⟨t, B', ht, hB', htB, rfl⟩ := normalize hB hB0
    have hs' : 0 < s := lt_of_le_of_ne hs fun h => hA0 (by simp [← h])
    have ht' : 0 < t := lt_of_le_of_ne ht fun h => hB0 (by simp [← h])
    refine Or.inr ⟨s * t, mul_pos hs' ht', A' ⊗ₖ B',
      subset_convexHull ℝ _ ⟨A', B', ⟨hA', htA⟩, ⟨hB', htB⟩, rfl⟩, ?_⟩
    ext i j
    simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast
    ring
  | zero => exact Or.inl rfl
  | add M N _ _ hM hN =>
    rcases hM with rfl | ⟨s, hs, X, hX, rfl⟩
    · simpa using hN
    rcases hN with rfl | ⟨t, ht, Y, hY, rfl⟩
    · exact Or.inr ⟨s, hs, X, hX, by simp⟩
    have hst : 0 < s + t := add_pos hs ht
    refine Or.inr ⟨s + t, hst, (s / (s + t)) • X + (t / (s + t)) • Y,
      convex_convexHull ℝ _ hX hY (by positivity) (by positivity) (by field_simp), ?_⟩
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hst.ne', mul_div_cancel₀ _ hst.ne']

def stateOf {A : Matrix a a ℂ} (hA : A.PosSemidef ∧ A.trace = 1) : MState a where
  M := ⟨A, hA.1.isHermitian⟩
  nonneg := HermitianMat.zero_le_iff.mpr hA.1
  tr := (HermitianMat.trace_eq_one_iff _).mpr hA.2

theorem isSeparable_of_mem_hull {ρ : MState (a × b)}
    (hρ : ρ.m ∈ convexHull ℝ (productStates a b)) : ρ.IsSeparable := by
  classical
  obtain ⟨ι, _, w, z, hw, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hρ
  choose A B hA hB hAB using hz
  let f : ι → MState a × MState b := fun i => (stateOf (hA i), stateOf (hB i))
  let S : Finset (MState a × MState b) := Finset.univ.image f
  have hfS : ∀ i, f i ∈ S := fun i => Finset.mem_image_of_mem f (Finset.mem_univ i)
  let F : ι → S := fun i => ⟨f i, hfS i⟩
  let v : S → ℝ := fun s => ∑ i with F i = s, w i
  have hv0 : ∀ s, 0 ≤ v s := fun s => Finset.sum_nonneg fun i _ => hw i
  have hv1 : ∑ s, v s = 1 := by
    rw [← hw1]
    exact Finset.sum_fiberwise Finset.univ F w
  refine ⟨S, ProbDistribution.mk' v hv0 hv1, ?_⟩
  apply HermitianMat.ext
  rw [HermitianMat.mat_finset_sum]
  change ρ.m = ∑ s : S, v s • (s.val.1.prod s.val.2).m
  rw [← hsum]
  have hF : ∀ i, z i = ((F i).val.1.prod (F i).val.2).m := fun i => hAB i
  calc ∑ i, w i • z i = ∑ s : S, ∑ i with F i = s, w i • z i :=
        (Finset.sum_fiberwise Finset.univ F _).symm
    _ = ∑ s : S, v s • (s.val.1.prod s.val.2).m := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hF i, (Finset.mem_filter.mp hi).2]

theorem mem_productCone_of_isSeparable {ρ : MState (a × b)} (h : ρ.IsSeparable) :
    ρ.m ∈ productCone a b := by
  obtain ⟨S, w, hρ⟩ := h
  have hm : ρ.m = ∑ s : S, ((w s : ℝ) : ℂ) • (s.val.1.m ⊗ₖ s.val.2.m) := by
    have := congrArg HermitianMat.mat hρ
    rw [HermitianMat.mat_finset_sum] at this
    exact this
  rw [hm]
  exact sum_mem fun s _ => smul_mem_productCone
    (AddSubmonoid.subset_closure ⟨_, _, s.val.1.psd, s.val.2.psd, rfl⟩)
    (Complex.zero_le_real.mpr (w s).2.1)

theorem isSeparable_of_mem_productCone {ρ : MState (a × b)} (h : ρ.m ∈ productCone a b) :
    ρ.IsSeparable := by
  rcases exists_hull_of_mem_productCone h with h0 | ⟨t, _, X, hX, hM⟩
  · have := ρ.trace_m
    rw [h0, Matrix.trace_zero] at this
    exact absurd this zero_ne_one
  · have ht := congrArg Matrix.trace hM
    rw [ρ.trace_m, Matrix.trace_smul, trace_eq_one_of_mem_hull hX, Complex.real_smul, mul_one] at ht
    have ht1 : t = 1 := by exact_mod_cast ht.symm
    apply isSeparable_of_mem_hull
    rwa [hM, ht1, one_smul]

theorem isSeparable_iff_mem_productCone (ρ : MState (a × b)) :
    ρ.IsSeparable ↔ ρ.m ∈ productCone a b :=
  ⟨mem_productCone_of_isSeparable, isSeparable_of_mem_productCone⟩

theorem mem_hull_of_isSeparable {ρ : MState (a × b)} (h : ρ.IsSeparable) :
    ρ.m ∈ convexHull ℝ (productStates a b) := by
  rcases exists_hull_of_mem_productCone (mem_productCone_of_isSeparable h) with h0 | ⟨t, _, X, hX, hM⟩
  · have := ρ.trace_m
    rw [h0, Matrix.trace_zero] at this
    exact absurd this zero_ne_one
  · have ht := congrArg Matrix.trace hM
    rw [ρ.trace_m, Matrix.trace_smul, trace_eq_one_of_mem_hull hX, Complex.real_smul, mul_one] at ht
    have ht1 : t = 1 := by exact_mod_cast ht.symm
    rwa [hM, ht1, one_smul]

def block (ρ : MState ((a × b) × g)) (k : g) : Matrix (a × b) (a × b) ℂ :=
  ρ.m.submatrix (fun p => (p, k)) (fun p => (p, k))

theorem traceRight_eq_sum_block (ρ : MState ((a × b) × g)) :
    ρ.traceRight.m = ∑ k, block ρ k := by
  ext p q
  rw [Matrix.sum_apply]
  rfl

omit [Fintype a] [DecidableEq a] in
theorem kron_id_apply {c : Type*} [Fintype c] [DecidableEq c]
    (Φ : MatrixMap c c ℂ) (X : Matrix (c × b) (c × b) ℂ) (p q : c × b) :
    MatrixMap.kron Φ (MatrixMap.id b ℂ) X p q =
      Φ (X.submatrix (fun u => (u, p.2)) (fun u => (u, q.2))) p.1 q.1 := by
  rw [MatrixMap.kron_def]
  conv_rhs => rw [MatrixMap.matrix_eq_sum_single (X.submatrix _ _)]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.submatrix_apply, MatrixMap.id_apply]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single p.2, Finset.sum_eq_single q.2]
  · simp [mul_comm]
  · intro y _ hy; simp [hy]
  · simp
  · intro x _ hx; simp [hx]
  · simp

def krausBlock {c : Type*} (K : Matrix (c × g) (c × g) ℂ) (k l : g) : Matrix c c ℂ :=
  K.submatrix (fun x => (x, k)) (fun x => (x, l))

theorem block_first {ρ : MState ((a × b) × g)} (hρ : IsClassicalMediator ρ)
    {T : CPTPMap (a × g) (a × g)} {ι : Type*} [Fintype ι]
    {K : ι → Matrix (a × g) (a × g) ℂ} (hK : T.map = MatrixMap.of_kraus K K) (k : g) :
    block (LocalStep.apply (.first T) ρ) k =
      ∑ μ, ∑ l, (krausBlock (K μ) k l ⊗ₖ (1 : Matrix b b ℂ)) * block ρ l *
        (krausBlock (K μ) k l ⊗ₖ (1 : Matrix b b ℂ))ᴴ := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  change MatrixMap.kron T.map (MatrixMap.id b ℂ)
    (ρ.relabel (firstWithMediator a b g).symm).m ((x, k), y) ((x', k), y') = _
  rw [kron_id_apply, hK, MatrixMap.of_kraus_apply]
  simp only [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hR : ∀ l, ((krausBlock (K μ) k l ⊗ₖ (1 : Matrix b b ℂ)) * block ρ l *
      (krausBlock (K μ) k l ⊗ₖ (1 : Matrix b b ℂ))ᴴ) (x, y) (x', y') =
        ∑ u', ∑ u, K μ (x, k) (u, l) * ρ.m ((u, y), l) ((u', y'), l) * star (K μ (x', k) (u', l)) := by
    intro l
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, krausBlock,
      block, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    simp [Finset.sum_mul]
  have hL : (K μ * ((ρ.relabel (firstWithMediator a b g).symm).m.submatrix
      (fun u => (u, y)) (fun u => (u, y'))) * (K μ)ᴴ) (x, k) (x', k) =
        ∑ u', ∑ l', ∑ u, ∑ l, K μ (x, k) (u, l) * ρ.m ((u, y), l) ((u', y'), l') *
          star (K μ (x', k) (u', l')) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
      Finset.sum_mul]
    rfl
  refine hL.trans ?_
  simp_rw [hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun u' _ =>
    Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single l']
  · intro l _ hl
    rw [hρ _ _ _ _ hl, mul_zero, zero_mul]
  · simp

theorem block_second {ρ : MState ((a × b) × g)} (hρ : IsClassicalMediator ρ)
    {T : CPTPMap (b × g) (b × g)} {ι : Type*} [Fintype ι]
    {K : ι → Matrix (b × g) (b × g) ℂ} (hK : T.map = MatrixMap.of_kraus K K) (k : g) :
    block (LocalStep.apply (.second T) ρ) k =
      ∑ μ, ∑ l, ((1 : Matrix a a ℂ) ⊗ₖ krausBlock (K μ) k l) * block ρ l *
        ((1 : Matrix a a ℂ) ⊗ₖ krausBlock (K μ) k l)ᴴ := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  change MatrixMap.kron T.map (MatrixMap.id a ℂ)
    (ρ.relabel (secondWithMediator a b g).symm).m ((y, k), x) ((y', k), x') = _
  rw [kron_id_apply, hK, MatrixMap.of_kraus_apply]
  simp only [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hR : ∀ l, (((1 : Matrix a a ℂ) ⊗ₖ krausBlock (K μ) k l) * block ρ l *
      ((1 : Matrix a a ℂ) ⊗ₖ krausBlock (K μ) k l)ᴴ) (x, y) (x', y') =
        ∑ u', ∑ u, K μ (y, k) (u, l) * ρ.m ((x, u), l) ((x', u'), l) * star (K μ (y', k) (u', l)) := by
    intro l
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, krausBlock,
      block, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    simp [Finset.sum_mul]
  have hL : (K μ * ((ρ.relabel (secondWithMediator a b g).symm).m.submatrix
      (fun u => (u, x)) (fun u => (u, x'))) * (K μ)ᴴ) (y, k) (y', k) =
        ∑ u', ∑ l', ∑ u, ∑ l, K μ (y, k) (u, l) * ρ.m ((x, u), l) ((x', u'), l') *
          star (K μ (y', k) (u', l')) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
      Finset.sum_mul]
    rfl
  refine hL.trans ?_
  simp_rw [hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun u' _ =>
    Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single l']
  · intro l _ hl
    rw [hρ _ _ _ _ hl, mul_zero, zero_mul]
  · simp

theorem block_apply_mem {ρ : MState ((a × b) × g)} (hρ : IsClassicalMediator ρ)
    (h : ∀ k, block ρ k ∈ productCone a b) (s : LocalStep a b g) (k : g) :
    block (s.apply ρ) k ∈ productCone a b := by
  cases s with
  | first T =>
    obtain ⟨K, hK⟩ := MatrixMap.exists_kraus T.map T.cp
    rw [block_first hρ hK]
    exact sum_mem fun μ _ => sum_mem fun l _ => conj_first_mem (h l) _
  | second T =>
    obtain ⟨K, hK⟩ := MatrixMap.exists_kraus T.map T.cp
    rw [block_second hρ hK]
    exact sum_mem fun μ _ => sum_mem fun l _ => conj_second_mem (h l) _

theorem block_run_mem (steps : List (LocalStep a b g)) {ρ : MState ((a × b) × g)}
    (h : ∀ k, block ρ k ∈ productCone a b) (hc : ClassicalBeforeEachStep steps ρ) (k : g) :
    block (run steps ρ) k ∈ productCone a b := by
  induction steps generalizing ρ with
  | nil => exact h k
  | cons s l ih => exact ih (block_apply_mem hc.1 h s) hc.2

theorem isSeparable_run (steps : List (LocalStep a b g)) {ρ : MState ((a × b) × g)}
    (h : ∀ k, block ρ k ∈ productCone a b) (hc : ClassicalBeforeEachStep steps ρ) :
    (run steps ρ).traceRight.IsSeparable := by
  apply isSeparable_of_mem_productCone
  rw [traceRight_eq_sum_block]
  exact sum_mem fun k _ => block_run_mem steps h hc k

theorem isSeparable_of_classical_mediator (steps : List (LocalStep a b g)) (σ : MState (a × b))
    (τ : MState g) (hσ : σ.IsSeparable) (hc : ClassicalBeforeEachStep steps (σ.prod τ)) :
    (run steps (σ.prod τ)).traceRight.IsSeparable := by
  refine isSeparable_run steps (fun k => ?_) hc
  have h : block (σ.prod τ) k = τ.m k k • σ.m := by
    ext p q
    change σ.m p q * τ.m k k = τ.m k k * σ.m p q
    ring
  rw [h]
  exact smul_mem_productCone (mem_productCone_of_isSeparable hσ) τ.psd.diag_nonneg

theorem isSeparable_of_classical_mediator_same_universe.{u} {a b g : Type u} [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype g] [DecidableEq g]
    (steps : List (LocalStep a b g)) (σ : MState (a × b)) (τ : MState g) (hσ : σ.IsSeparable)
    (hc : ClassicalBeforeEachStep steps (σ.prod τ)) :
    (run steps (σ.prod τ)).traceRight.IsSeparable :=
  isSeparable_of_classical_mediator steps σ τ hσ hc

theorem isCompact_states (a : Type*) [Fintype a] [DecidableEq a] :
    IsCompact {A : Matrix a a ℂ | A.PosSemidef ∧ A.trace = 1} := by
  have hbox : IsCompact (Set.univ.pi fun _ : a => Set.univ.pi fun _ : a => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine hbox.of_isClosed_subset (IsClosed.inter isClosed_setOfPred_posSemidef
    (isClosed_eq (by fun_prop) continuous_const)) ?_
  rintro A ⟨hA, htr⟩ i - j -
  rw [mem_closedBall_zero_iff]
  have hdiag : ∀ i, 0 ≤ (A i i).re := fun i => (Complex.le_def.mp hA.diag_nonneg).1
  have hsum : ∑ i, (A i i).re = 1 := by
    have h : (∑ i, A i i).re = 1 := congrArg Complex.re htr
    rwa [Complex.re_sum] at h
  have hle : ∀ i, (A i i).re ≤ 1 := fun i => by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun i => (A i i).re) (fun i _ => hdiag i) (Finset.mem_univ i)
  have hji : A j i = star (A i j) := (hA.isHermitian.apply j i).symm
  have hdet : 0 ≤ A i i * A j j - A i j * A j i := by
    have h := (hA.submatrix ![i, j]).det_nonneg
    rw [Matrix.det_fin_two] at h
    exact h
  rw [hji, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hdet
  have hre := (Complex.le_def.mp hdet).1
  have hii := (Complex.le_def.mp (hA.diag_nonneg (i := i))).2
  have hjj := (Complex.le_def.mp (hA.diag_nonneg (i := j))).2
  simp only [Complex.zero_im] at hii hjj
  simp only [Complex.zero_re, Complex.sub_re, Complex.mul_re, ← hii, ← hjj, mul_zero,
    sub_zero, Complex.ofReal_re] at hre
  have h1 : (A i i).re * (A j j).re ≤ 1 := by
    nlinarith [hle i, hle j, hdiag i, hdiag j]
  nlinarith [norm_nonneg (A i j)]

theorem isCompact_productStates : IsCompact (productStates a b) := by
  have h := (isCompact_states a).prod (isCompact_states b)
  have hf : Continuous fun p : Matrix a a ℂ × Matrix b b ℂ => p.1 ⊗ₖ p.2 := by
    refine continuous_matrix fun i j => ?_
    simp only [Matrix.kroneckerMap_apply]
    fun_prop
  convert h.image hf using 1
  ext M
  constructor
  · rintro ⟨A, B, hA, hB, rfl⟩
    exact ⟨(A, B), ⟨hA, hB⟩, rfl⟩
  · rintro ⟨⟨A, B⟩, ⟨hA, hB⟩, rfl⟩
    exact ⟨A, B, hA, hB, rfl⟩

theorem continuous_mat : Continuous fun ρ : MState a => ρ.m := by
  let f : HermitianMat a ℂ →ₗ[ℝ] Matrix a a ℂ :=
    { toFun := fun A => A.mat, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (LinearMap.continuous_of_finiteDimensional f).comp continuous_induced_dom

theorem isClosed_separable : IsClosed {ρ : MState (a × b) | ρ.IsSeparable} := by
  have h : {ρ : MState (a × b) | ρ.IsSeparable} =
      (fun ρ : MState (a × b) => ρ.m) ⁻¹' convexHull ℝ (productStates a b) :=
    Set.ext fun ρ => ⟨mem_hull_of_isSeparable, isSeparable_of_mem_hull⟩
  rw [h]
  exact (isCompact_productStates.convexHull (𝕜 := ℝ)).isClosed.preimage continuous_mat

theorem LocallyClassicallyMediated.isSeparable {ρ : MState (a × b)} (h : LocallyClassicallyMediated ρ) :
    ρ.IsSeparable := by
  obtain ⟨n, steps, σ, τ, hσ, hc, rfl⟩ := h
  exact isSeparable_of_classical_mediator steps σ τ hσ hc

theorem locallyClassicallyMediated_iff_isSeparable (ρ : MState (a × b)) :
    LocallyClassicallyMediated ρ ↔ ρ.IsSeparable :=
  ⟨LocallyClassicallyMediated.isSeparable, fun h => ⟨1, [], ρ, default, h, trivial, by simp [run]⟩⟩

theorem isSeparable_of_mem_closure_locallyClassicallyMediated {ρ : MState (a × b)}
    (h : ρ ∈ closure {ρ : MState (a × b) | LocallyClassicallyMediated ρ}) : ρ.IsSeparable :=
  closure_minimal (fun _ hσ => LocallyClassicallyMediated.isSeparable hσ) isClosed_separable h

theorem ofEquiv_apply (e : a ≃ a) (X : Matrix a a ℂ) (i j : a) :
    (CPTPMap.ofEquiv e).map X i j = X (e.symm i) (e.symm j) := by
  change ((Matrix.of fun i j => if e j = i then (1 : ℂ) else 0) * X *
    (Matrix.of fun i j => if e j = i then (1 : ℂ) else 0)ᴴ) i j = _
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply]
  have h : ∀ u v : a, (e u = v) ↔ (u = e.symm v) := fun u v => by
    rw [Equiv.eq_symm_apply]
  simp [h, apply_ite]

def copyPerm : Fin 2 × Fin 2 ≃ Fin 2 × Fin 2 where
  toFun p := (p.1, p.2 + p.1)
  invFun p := (p.1, p.2 + p.1)
  left_inv := by decide
  right_inv := by decide

def swapPerm : Fin 2 × Fin 2 ≃ Fin 2 × Fin 2 := Equiv.prodComm _ _

def quantumSteps : List (LocalStep (Fin 2) (Fin 2) (Fin 2)) :=
  [.first (CPTPMap.ofEquiv copyPerm), .second (CPTPMap.ofEquiv swapPerm)]

def plusKet : Ket (Fin 2) where
  vec _ := ((√2 : ℝ) : ℂ)⁻¹
  normalized' := by
    rw [Fin.sum_univ_two, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num

def quantumStart : MState (Fin 2 × Fin 2) := (MState.pure plusKet).prod (MState.pure (Ket.basis 0))

theorem quantum_run_eq : (run quantumSteps (quantumStart.prod (MState.pure (Ket.basis 0)))).traceRight =
    MState.pure (Ket.MES (Fin 2)) := by
  apply MState.ext_m
  ext ⟨x, y⟩ ⟨x', y'⟩
  have h1 : ∀ (ρ : MState ((Fin 2 × Fin 2) × Fin 2)) (p q : (Fin 2 × Fin 2) × Fin 2),
      (LocalStep.apply (.first (CPTPMap.ofEquiv copyPerm)) ρ).m p q =
        ρ.m ((p.1.1, p.1.2), p.2 + p.1.1) ((q.1.1, q.1.2), q.2 + q.1.1) := by
    intro ρ p q
    change MatrixMap.kron (CPTPMap.ofEquiv copyPerm).map (MatrixMap.id (Fin 2) ℂ)
      (ρ.relabel (firstWithMediator _ _ _).symm).m ((p.1.1, p.2), p.1.2) ((q.1.1, q.2), q.1.2) = _
    rw [kron_id_apply, ofEquiv_apply]
    rfl
  have h2 : ∀ (ρ : MState ((Fin 2 × Fin 2) × Fin 2)) (p q : (Fin 2 × Fin 2) × Fin 2),
      (LocalStep.apply (.second (CPTPMap.ofEquiv swapPerm)) ρ).m p q =
        ρ.m ((p.1.1, p.2), p.1.2) ((q.1.1, q.2), q.1.2) := by
    intro ρ p q
    change MatrixMap.kron (CPTPMap.ofEquiv swapPerm).map (MatrixMap.id (Fin 2) ℂ)
      (ρ.relabel (secondWithMediator _ _ _).symm).m ((p.1.2, p.2), p.1.1) ((q.1.2, q.2), q.1.1) = _
    rw [kron_id_apply, ofEquiv_apply]
    rfl
  change ∑ k, (run quantumSteps (quantumStart.prod (MState.pure (Ket.basis 0)))).m ((x, y), k)
    ((x', y'), k) = _
  simp only [run, quantumSteps, h1, h2]
  have hs : ∀ p q : (Fin 2 × Fin 2) × Fin 2,
      (quantumStart.prod (MState.pure (Ket.basis 0))).m p q =
        (plusKet p.1.1 * star (plusKet q.1.1)) * (Ket.basis (0 : Fin 2) p.1.2 *
          star (Ket.basis (0 : Fin 2) q.1.2)) * (Ket.basis (0 : Fin 2) p.2 *
            star (Ket.basis (0 : Fin 2) q.2)) := fun p q => rfl
  simp only [hs, MState.pure_apply, Fin.sum_univ_two]
  fin_cases x <;> fin_cases y <;> fin_cases x' <;> fin_cases y' <;>
    simp [plusKet, Ket.basis, Ket.MES, Ket.apply]

theorem quantum_mediator_entangles :
    quantumStart.IsSeparable ∧
      ¬ (run quantumSteps (quantumStart.prod (MState.pure (Ket.basis 0)))).traceRight.IsSeparable := by
  refine ⟨MState.IsSeparable_prod _ _, ?_⟩
  rw [quantum_run_eq, MState.pure_separable_iff_IsProd]
  exact Ket.MES_isEntangled

theorem quantum_steps_not_classical :
    ¬ ClassicalBeforeEachStep quantumSteps (quantumStart.prod (MState.pure (Ket.basis 0))) :=
  fun h => quantum_mediator_entangles.2
    (isSeparable_of_classical_mediator _ _ _ quantum_mediator_entangles.1 h)

def directStep (T : CPTPMap (a × b) (a × b)) (ρ : MState ((a × b) × g)) : MState ((a × b) × g) :=
  (T.prod (CPTPMap.id : CPTPMap g g)) ρ

theorem directStep_prod (T : CPTPMap (a × b) (a × b)) (σ : MState (a × b)) (τ : MState g) :
    directStep T (σ.prod τ) = (T σ).prod τ := by
  apply MState.ext_m
  ext ⟨p, k⟩ ⟨q, l⟩
  change MatrixMap.kron T.map (MatrixMap.id g ℂ) (σ.prod τ).m (p, k) (q, l) = T.map σ.m p q * τ.m k l
  rw [kron_id_apply]
  have h : (σ.prod τ).m.submatrix (fun u => (u, k)) (fun u => (u, l)) = τ.m k l • σ.m := by
    ext u v
    change σ.m u v * τ.m k l = τ.m k l * σ.m u v
    ring
  rw [h, map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]

theorem isClassicalMediator_prod (σ : MState (a × b)) {τ : MState g}
    (hτ : ∀ k l, k ≠ l → τ.m k l = 0) : IsClassicalMediator (σ.prod τ) := by
  intro p q k l hkl
  change σ.m p q * τ.m k l = 0
  rw [hτ k l hkl, mul_zero]

theorem classicalBeforeEachStep_first (T : CPTPMap (a × g) (a × g)) (σ : MState (a × b))
    {τ : MState g} (hτ : ∀ k l, k ≠ l → τ.m k l = 0) :
    ClassicalBeforeEachStep [.first T] (σ.prod τ) :=
  ⟨isClassicalMediator_prod σ hτ, trivial⟩

assert_pure_kernel isSeparable_of_classical_mediator
assert_pure_kernel isSeparable_of_classical_mediator_same_universe
assert_pure_kernel isClosed_separable
assert_pure_kernel locallyClassicallyMediated_iff_isSeparable
assert_pure_kernel isSeparable_of_mem_closure_locallyClassicallyMediated
assert_pure_kernel quantum_mediator_entangles
assert_pure_kernel quantum_steps_not_classical
assert_pure_kernel directStep_prod
assert_pure_kernel classicalBeforeEachStep_first

end PhysProof.Quantum.ClassicalMediator
