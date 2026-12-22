import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.MutuallySingular
import PhysProof.QuantumInfo.POVM
import PhysProof.QuantumInfo.Qubit
import PhysProof.Util.AssertPureKernel

/-! PBR Theorem — Preparation-independent ontological models give distinct pure states mutually singular ontic distributions; without independence, every non-orthogonal pair has models with overlapping single-system distributions. -/

noncomputable section

open MeasureTheory
open scoped BigOperators ComplexOrder ENNReal Matrix RealInnerProductSpace

namespace PhysProof.PBR

variable {d P Λ : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Λ]

def productKet {n : ℕ} (ψ : Fin n → Ket d) : Ket (Fin n → d) where
  vec x := ∏ j, ψ j (x j)
  normalized' := by
    have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset d))
      (fun j y => ‖ψ j y‖ ^ 2)
    simp only [Ket.normalized, Finset.prod_const_one, Fintype.piFinset_univ] at h
    simp only [norm_prod, ← Finset.prod_pow]
    exact h.symm

structure Response (K Ω : Type*) [Fintype K] [MeasurableSpace Ω] where
  prob : K → Ω → ℝ≥0∞
  measurable : ∀ k, Measurable (prob k)
  normalized : ∀ ω, ∑ k, prob k ω = 1

structure OntologicalModel (ket : P → Ket d) (prep : P → Measure Λ) (n : ℕ) where
  joint : (Fin n → P) → Measure (Fin n → Λ)
  marginal : ∀ p j, (joint p).map (fun l => l j) = prep (p j)
  response : ∀ {k : ℕ}, POVM (Fin k) (Fin n → d) → Response (Fin k) (Fin n → Λ)
  born : ∀ {k : ℕ} (E : POVM (Fin k) (Fin n → d)) (p : Fin n → P) (i : Fin k),
    ∫⁻ l, (response E).prob i l ∂joint p =
      ENNReal.ofReal (E.measure (MState.pure (productKet fun j => ket (p j))) i)

def OntologicalModel.PreparationIndependent {ket : P → Ket d} {prep : P → Measure Λ} {n : ℕ}
    (M : OntologicalModel ket prep n) : Prop :=
  ∀ p, M.joint p = Measure.pi fun j => prep (p j)

theorem measure_pi_mono {ι : Type*} [Fintype ι] {κ μ : ι → Measure Λ}
    [∀ i, SigmaFinite (κ i)] (h : ∀ i, κ i ≤ μ i) : Measure.pi κ ≤ Measure.pi μ := by
  have ho : (Measure.pi κ).toOuterMeasure ≤
      OuterMeasure.pi fun i => (μ i).toOuterMeasure := by
    rw [OuterMeasure.le_pi]
    intro s _
    change Measure.pi κ (Set.univ.pi s) ≤ ∏ i, μ i (s i)
    rw [Measure.pi_pi]
    exact Finset.prod_le_prod fun i _ => h i (s i)
  refine Measure.le_iff.2 fun s hs => ?_
  conv_rhs => rw [Measure.pi, toMeasure_apply _ _ hs]
  exact ho s

theorem overlap_pow_le {n : ℕ} {K : Type*} [Fintype K] {prep : P → Measure Λ}
    [∀ p, IsFiniteMeasure (prep p)] (ξ : Response K (Fin n → Λ)) {p q : P}
    (x : K → Fin n → P) (hx : ∀ k j, x k j = p ∨ x k j = q) (ε : ℝ≥0∞)
    (h : ∀ k, ∫⁻ l, ξ.prob k l ∂Measure.pi (fun j => prep (x k j)) ≤ ε) :
    (prep p ⊓ prep q) Set.univ ^ n ≤ Fintype.card K * ε := by
  have hp : prep p ⊓ prep q ≤ prep p := inf_le_left
  have hq : prep p ⊓ prep q ≤ prep q := inf_le_right
  have : IsFiniteMeasure (prep p ⊓ prep q) := isFiniteMeasure_of_le (prep p) hp
  have hle : ∀ k, Measure.pi (fun _ : Fin n => prep p ⊓ prep q) ≤
      Measure.pi fun j => prep (x k j) := fun k => measure_pi_mono fun j => by
    rcases hx k j with hj | hj
    · rw [hj]; exact hp
    · rw [hj]; exact hq
  calc (prep p ⊓ prep q) Set.univ ^ n
      = Measure.pi (fun _ : Fin n => prep p ⊓ prep q) Set.univ := by
        rw [Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = ∫⁻ l, ∑ k, ξ.prob k l ∂Measure.pi (fun _ : Fin n => prep p ⊓ prep q) := by
        simp only [ξ.normalized, lintegral_one]
    _ = ∑ k, ∫⁻ l, ξ.prob k l ∂Measure.pi (fun _ : Fin n => prep p ⊓ prep q) :=
        lintegral_finsetSum _ fun k _ => ξ.measurable k
    _ ≤ ∑ _k : K, ε :=
        Finset.sum_le_sum fun k _ => (lintegral_mono' (hle k) le_rfl).trans (h k)
    _ = Fintype.card K * ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem mutuallySingular_of_exclusion {n : ℕ} {K : Type*} [Fintype K] {prep : P → Measure Λ}
    [∀ p, IsFiniteMeasure (prep p)] (ξ : Response K (Fin n → Λ)) {p q : P}
    (x : K → Fin n → P) (hx : ∀ k j, x k j = p ∨ x k j = q)
    (h : ∀ k, ∫⁻ l, ξ.prob k l ∂Measure.pi (fun j => prep (x k j)) = 0) :
    prep p ⟂ₘ prep q := by
  have h0 := overlap_pow_le ξ x hx 0 fun k => (h k).le
  rw [mul_zero] at h0
  have hu : (prep p ⊓ prep q) Set.univ = 0 := by
    by_contra hne
    exact pow_ne_zero n hne (le_antisymm h0 bot_le)
  exact Measure.mutuallySingular_of_disjoint
    (disjoint_iff.2 (Measure.measure_univ_eq_zero.1 hu))

theorem mutuallySingular_of_measurement {ket : P → Ket d} {prep : P → Measure Λ}
    [∀ p, IsProbabilityMeasure (prep p)] {n k : ℕ} (M : OntologicalModel ket prep n)
    (hM : M.PreparationIndependent) (E : POVM (Fin k) (Fin n → d)) {p q : P}
    (x : Fin k → Fin n → P) (hx : ∀ i j, x i j = p ∨ x i j = q)
    (hE : ∀ i, (E.measure (MState.pure (productKet fun j => ket (x i j))) i : ℝ) = 0) :
    prep p ⟂ₘ prep q :=
  mutuallySingular_of_exclusion (M.response E) x hx fun i => by
    rw [← hM (x i), M.born E (x i) i, hE i, ENNReal.ofReal_zero]

def ketZero : Ket (Fin 2) := Ket.basis 0

def ketPlus : Ket (Fin 2) where
  vec _ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  normalized' := by
    rw [Fin.sum_univ_two, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt zero_le_two]
    norm_num

def outer {e : Type*} [Fintype e] (v : e → ℂ) : HermitianMat e ℂ :=
  ⟨Matrix.vecMulVec v (star v), (Matrix.PosSemidef.outer_self_conj v).isHermitian⟩

theorem inner_outer_pure_eq_zero {e : Type*} [Fintype e] [DecidableEq e] {v : e → ℂ} {ψ : Ket e}
    (h : star v ⬝ᵥ ψ.vec = 0) : ⟪outer v, (MState.pure ψ).M⟫ = 0 := by
  rw [HermitianMat.inner_eq_re_trace]
  change (Matrix.vecMulVec v (star v) * Matrix.vecMulVec ψ.vec (star ψ.vec)).trace.re = 0
  rw [Matrix.vecMulVec_mul_vecMulVec, h, zero_smul, Matrix.vecMulVec_zero, Matrix.trace_zero,
    Complex.zero_re]

def exclusionVector (k : Fin 4) (x : Fin 2 → Fin 2) : ℂ :=
  let r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  (![!![0, r; r, 0], !![1 / 2, -(1 / 2); 1 / 2, 1 / 2], !![1 / 2, 1 / 2; -(1 / 2), 1 / 2],
    !![r, 0; 0, -r]] : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) k (x 0) (x 1)

theorem inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
  norm_num

def exclusionPOVM : POVM (Fin 4) (Fin 2 → Fin 2) where
  mats k := outer (exclusionVector k)
  nonneg k := HermitianMat.zero_le_iff.mpr (Matrix.PosSemidef.outer_self_conj _)
  normalized := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
    ext x y
    have hr := inv_sqrt_two_mul_self
    have hxy : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
      rw [funext_iff, Fin.forall_fin_two]
    rw [Matrix.sum_apply, Matrix.one_apply]
    simp only [outer, HermitianMat.mat_mk, Matrix.vecMulVec_apply, Pi.star_apply, exclusionVector,
      hxy, Fin.sum_univ_four]
    generalize x 0 = a
    generalize x 1 = b
    generalize y 0 = a'
    generalize y 1 = b'
    fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
      simp [hr] <;> norm_num

def excludedPreparation (p q : P) : Fin 4 → Fin 2 → P :=
  ![![p, p], ![p, q], ![q, p], ![q, q]]

theorem exclusionPOVM_excludes {ket : P → Ket (Fin 2)} {p q : P} (hp : ket p = ketZero)
    (hq : ket q = ketPlus) (i : Fin 4) :
    (exclusionPOVM.measure
      (MState.pure (productKet fun j => ket (excludedPreparation p q i j))) i : ℝ) = 0 := by
  change ⟪outer (exclusionVector i), _⟫ = 0
  apply inner_outer_pure_eq_zero
  rw [dotProduct, ← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  fin_cases i <;>
    simp [exclusionVector, productKet, excludedPreparation, hp, hq, ketZero, ketPlus, Ket.basis,
      Ket.apply, Fin.sum_univ_two, Fin.prod_univ_two, finTwoArrowEquiv]

theorem pbr_zero_plus {ket : P → Ket (Fin 2)} {prep : P → Measure Λ}
    [∀ p, IsProbabilityMeasure (prep p)] (M : OntologicalModel ket prep 2)
    (hM : M.PreparationIndependent) {p q : P} (hp : ket p = ketZero) (hq : ket q = ketPlus) :
    prep p ⟂ₘ prep q :=
  mutuallySingular_of_measurement M hM exclusionPOVM (excludedPreparation p q)
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [excludedPreparation])
    (exclusionPOVM_excludes hp hq)

def tensorPow {a b : Type*} (n : ℕ) (A : Matrix a b ℂ) : Matrix (Fin n → a) (Fin n → b) ℂ :=
  Matrix.of fun s t => ∏ j, A (s j) (t j)

theorem tensorPow_mul {a b c : Type*} [Fintype b] (n : ℕ) (A : Matrix a b ℂ)
    (B : Matrix b c ℂ) : tensorPow n A * tensorPow n B = tensorPow n (A * B) := by
  ext s t
  simp only [tensorPow, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun j y => A (s j) y * B y (t j)).symm

theorem tensorPow_conjTranspose {a b : Type*} (n : ℕ) (A : Matrix a b ℂ) :
    (tensorPow n A)ᴴ = tensorPow n Aᴴ := by
  ext s t
  simp only [tensorPow, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]

theorem tensorPow_one {a : Type*} [DecidableEq a] (n : ℕ) :
    tensorPow n (1 : Matrix a a ℂ) = 1 := by
  ext s t
  by_cases h : s = t
  · subst h
    simp [tensorPow]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)

theorem tensorPow_mulVec {a b : Type*} [Fintype b] {n : ℕ} (A : Matrix a b ℂ)
    (v : Fin n → b → ℂ) :
    tensorPow n A *ᵥ (fun t => ∏ j, v j (t j)) = fun s => ∏ j, (A *ᵥ v j) (s j) := by
  ext s
  simp only [tensorPow, Matrix.mulVec, dotProduct, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun j y => A (s j) y * v j y).symm

theorem star_mul_self_of_norm_eq_one {z : ℂ} (h : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, h]
  norm_num

theorem exists_phases {c s : ℝ} (hs : 0 < s) (hsc : s ≤ c) :
    ∃ (n : ℕ) (u : (Fin n → Fin 2) → ℂ), (∀ y, star (u y) * u y = 1) ∧
      ∑ y, u y * ∏ j, ![(c : ℂ), (s : ℂ)] (y j) = 0 := by
  have hc : 0 < c := hs.trans_le hsc
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt 2
    (show 1 < (c + s) / c by rw [one_lt_div hc]; linarith)
  have hcn : 0 < c ^ n := pow_pos hc n
  rw [div_pow, lt_div_iff₀ hcn] at hn
  let g : ℝ → ℝ := fun b => ‖((c : ℂ) + s * Complex.exp (b * Complex.I)) ^ n - (c : ℂ) ^ n‖
  have hg : Continuous g := by fun_prop
  have h0 : c ^ n ≤ g 0 := by
    have he : g 0 = |(c + s) ^ n - c ^ n| := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      simp [g]
    rw [he]
    exact le_trans (by linarith) (le_abs_self _)
  have h1 : g Real.pi ≤ c ^ n := by
    have he : g Real.pi = |(c - s) ^ n - c ^ n| := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      simp [g, Complex.exp_pi_mul_I, sub_eq_add_neg]
    have hle : (c - s) ^ n ≤ c ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    have hnn : 0 ≤ (c - s) ^ n := pow_nonneg (by linarith) n
    rw [he, abs_le]
    constructor <;> linarith
  obtain ⟨b, -, hb⟩ := intermediate_value_Icc' Real.pi_pos.le hg.continuousOn ⟨h1, h0⟩
  have hβ : ‖Complex.exp (b * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I b
  change ‖((c : ℂ) + s * Complex.exp (b * Complex.I)) ^ n - (c : ℂ) ^ n‖ = c ^ n at hb
  generalize Complex.exp (b * Complex.I) = β at hβ hb
  have hcC : (c : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.2 hc.ne')
  obtain ⟨w, hw, hwc⟩ : ∃ w : ℂ, ‖w‖ = 1 ∧
      w * (c : ℂ) ^ n = -(((c : ℂ) + s * β) ^ n - (c : ℂ) ^ n) := by
    refine ⟨-(((c : ℂ) + s * β) ^ n - (c : ℂ) ^ n) / (c : ℂ) ^ n, ?_, div_mul_cancel₀ _ hcC⟩
    rw [norm_div, norm_neg, hb, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc.le,
      div_self hcn.ne']
  refine ⟨n, fun y => if y = 0 then w else ∏ j, ![1, β] (y j), fun y => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact star_mul_self_of_norm_eq_one hw
    · rw [star_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun j _ => star_mul_self_of_norm_eq_one ?_
      generalize y j = i
      fin_cases i
      · simp
      · simpa using hβ
  · have hterm : ∀ y : Fin n → Fin 2,
        (if y = 0 then w else ∏ j, ![1, β] (y j)) * ∏ j, ![(c : ℂ), (s : ℂ)] (y j) =
          ∏ j, (![1, β] (y j) * ![(c : ℂ), (s : ℂ)] (y j)) +
            if y = 0 then (w - 1) * (c : ℂ) ^ n else 0 := by
      intro y
      split_ifs with h
      · subst h
        simp
        ring
      · rw [Finset.prod_mul_distrib, add_zero]
    rw [Finset.sum_congr rfl fun y _ => hterm y, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ (0 : Fin n → Fin 2), ite_eq_left (Finset.mem_univ _),
      ← Fintype.sum_pow (fun i : Fin 2 => ![1, β] i * ![(c : ℂ), (s : ℂ)] i), Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    linear_combination hwc

omit [DecidableEq d] in
theorem ket_star_dotProduct_self (ψ : Ket d) : star ψ.vec ⬝ᵥ ψ.vec = 1 := by
  have h : ((∑ x, ‖ψ.vec x‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [ψ.normalized', Complex.ofReal_one]
  rw [← h, dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq]

theorem exists_polar_pair (ψ φ : Ket d) (h : MState.pure ψ ≠ MState.pure φ) :
    ∃ (c s : ℝ) (w : ℂ) (B : Matrix d (Fin 2) ℂ), 0 < s ∧ s ≤ c ∧ Bᴴ * B = 1 ∧
      ψ.vec = B *ᵥ ![(c : ℂ), (s : ℂ)] ∧ φ.vec = B *ᵥ ![w * c, -(w * s)] := by
  have hψ := ket_star_dotProduct_self ψ
  have hφ := ket_star_dotProduct_self φ
  obtain ⟨w, r, hr0, hw, hz⟩ : ∃ (w : ℂ) (r : ℝ), 0 ≤ r ∧ star w * w = 1 ∧
      star ψ.vec ⬝ᵥ φ.vec = w * r := by
    generalize star ψ.vec ⬝ᵥ φ.vec = z
    by_cases hz0 : z = 0
    · exact ⟨1, 0, le_rfl, by simp, by simp [hz0]⟩
    · have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz0)
      refine ⟨z / ‖z‖, ‖z‖, norm_nonneg z, star_mul_self_of_norm_eq_one ?_,
        (div_mul_cancel₀ z hn).symm⟩
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz0)]
  obtain ⟨χ, hχ⟩ : ∃ χ : d → ℂ, χ = star w • φ.vec := ⟨_, rfl⟩
  have hφχ : φ.vec = w • χ := by
    rw [hχ, smul_smul, mul_comm, hw, one_smul]
  have hχχ : star χ ⬝ᵥ χ = 1 := by
    rw [hχ, star_smul, star_star, smul_dotProduct, dotProduct_smul, hφ, smul_eq_mul, smul_eq_mul,
      mul_one, mul_comm, hw]
  have hψχ : star ψ.vec ⬝ᵥ χ = r := by
    rw [hχ, dotProduct_smul, hz, smul_eq_mul, ← mul_assoc, hw, one_mul]
  have hχψ : star χ ⬝ᵥ ψ.vec = r := by
    rw [Matrix.star_dotProduct, hψχ, Complex.star_def, Complex.conj_ofReal]
  have hd : star (ψ.vec - χ) ⬝ᵥ (ψ.vec - χ) = ((2 - 2 * r : ℝ) : ℂ) := by
    rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hψ, hψχ, hχψ, hχχ]
    push_cast
    ring
  have hr1 : r < 1 := by
    have h0 : (0 : ℂ) ≤ star (ψ.vec - χ) ⬝ᵥ (ψ.vec - χ) := dotProduct_star_self_nonneg _
    rw [hd, Complex.zero_le_real] at h0
    rcases h0.lt_or_eq with h1 | h1
    · linarith
    · exfalso
      have he : ψ.vec - χ = 0 := dotProduct_star_self_eq_zero.1 (by
        rw [hd, ← h1, Complex.ofReal_zero])
      apply h
      apply MState.ext_m
      ext i j
      have hi : ∀ i, φ i = w * ψ i := fun i => by
        change φ.vec i = w * ψ.vec i
        rw [hφχ, ← sub_eq_zero.1 he]
        rfl
      rw [MState.pure_apply, MState.pure_apply, hi, hi, star_mul']
      linear_combination -(ψ i * star (ψ j)) * hw
  have hc2 : ((Real.sqrt ((1 + r) / 2) : ℝ) : ℂ) ^ 2 = (1 + r) / 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast
    ring
  have hs2 : ((Real.sqrt ((1 - r) / 2) : ℝ) : ℂ) ^ 2 = (1 - r) / 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast
    ring
  have hs : 0 < Real.sqrt ((1 - r) / 2) := Real.sqrt_pos.2 (by linarith)
  have hsc : Real.sqrt ((1 - r) / 2) ≤ Real.sqrt ((1 + r) / 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hcC := Complex.ofReal_ne_zero.2 (hs.trans_le hsc).ne'
  have hsC := Complex.ofReal_ne_zero.2 hs.ne'
  generalize Real.sqrt ((1 + r) / 2) = c at *
  generalize Real.sqrt ((1 - r) / 2) = s at *
  let b : Fin 2 → d → ℂ :=
    ![(2 * (c : ℂ))⁻¹ • (ψ.vec + χ), (2 * (s : ℂ))⁻¹ • (ψ.vec - χ)]
  refine ⟨c, s, w, Matrix.of fun t i => b i t, hs, hsc, ?_, ?_, ?_⟩
  · ext i j
    change star (b i) ⬝ᵥ b j = _
    fin_cases i <;> fin_cases j
    · simp [b, star_smul, smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, hψ,
        hψχ, hχψ, hχχ]
      field_simp
      linear_combination -4 * hc2
    · simp [b, star_smul, smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_sub, hψ,
        hψχ, hχψ, hχχ]
      exact Or.inr (by ring)
    · simp [b, star_smul, smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_add, hψ,
        hψχ, hχψ, hχχ]
      ring
    · simp [b, star_smul, smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub, hψ,
        hψχ, hχψ, hχχ]
      field_simp
      linear_combination -4 * hs2
  · ext t
    simp [b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    field_simp
    ring
  · rw [hφχ]
    ext t
    simp [b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    field_simp
    ring

theorem exists_povm_of_isometry {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (Z : Matrix m ι ℂ) (hZ : Zᴴ * Z = 1) (Ψ : ι → Ket m)
    (h0 : ∀ i, (Zᴴ *ᵥ (Ψ i).vec) i = 0) (hs : ∀ i, (Z * Zᴴ) *ᵥ (Ψ i).vec = (Ψ i).vec) :
    ∃ (k : ℕ) (E : POVM (Fin k) m) (x : Fin k → ι), ∀ i,
      (E.measure (MState.pure (Ψ (x i))) i : ℝ) = 0 := by
  have hR : (1 - Z * Zᴴ).PosSemidef := by
    have hp : Z * Zᴴ * (Z * Zᴴ) = Z * Zᴴ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Zᴴ, hZ, Matrix.one_mul]
    have he : 1 - Z * Zᴴ = (1 - Z * Zᴴ)ᴴ * (1 - Z * Zᴴ) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hp]
      simp
    rw [he]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  let F : Option ι → HermitianMat m ℂ := fun o =>
    o.elim ⟨1 - Z * Zᴴ, hR.isHermitian⟩ fun i => outer fun t => Z t i
  have hF : ∀ o, 0 ≤ F o := by
    rintro (_ | i)
    · exact HermitianMat.zero_le_iff.mpr hR
    · exact HermitianMat.zero_le_iff.mpr (Matrix.PosSemidef.outer_self_conj _)
  have hsum : ∑ o, F o = 1 := by
    apply HermitianMat.ext
    rw [Fintype.sum_option, HermitianMat.mat_add, HermitianMat.mat_finset_sum,
      HermitianMat.mat_one]
    have he : ∑ i, (F (some i)).mat = Z * Zᴴ := by
      ext a b
      rw [Matrix.sum_apply, Matrix.mul_apply]
      rfl
    rw [he]
    exact sub_add_cancel _ _
  let e := (Fintype.equivFin (Option ι)).symm
  refine ⟨Fintype.card (Option ι),
    ⟨fun i => F (e i), fun i => hF _, (e.sum_comp F).trans hsum⟩,
    fun i => (e i).elim (Classical.arbitrary ι) id, fun i => ?_⟩
  change ⟪F (e i), (MState.pure (Ψ ((e i).elim (Classical.arbitrary ι) id))).M⟫ = 0
  generalize e i = o
  rcases o with _ | a
  · rw [HermitianMat.inner_eq_re_trace]
    change ((1 - Z * Zᴴ) * Matrix.vecMulVec (Ψ (Classical.arbitrary ι)).vec
      (star (Ψ (Classical.arbitrary ι)).vec)).trace.re = 0
    rw [Matrix.mul_vecMulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hs, sub_self,
      Matrix.zero_vecMulVec, Matrix.trace_zero, Complex.zero_re]
  · exact inner_outer_pure_eq_zero (h0 a)

theorem exists_antidistinguishing_measurement (ψ φ : Ket d)
    (h : MState.pure ψ ≠ MState.pure φ) :
    ∃ (n k : ℕ) (E : POVM (Fin k) (Fin n → d)) (x : Fin k → Fin n → Bool), ∀ i,
      (E.measure (MState.pure (productKet fun j => if x i j then φ else ψ)) i : ℝ) = 0 := by
  obtain ⟨c, s, w, B, hs, hsc, hB, hψ, hφ⟩ := exists_polar_pair ψ φ h
  obtain ⟨n, u, hu, hsum⟩ := exists_phases hs hsc
  let v : Fin 2 → Fin 2 → ℂ := ![![(c : ℂ), (s : ℂ)], ![w * c, -(w * s)]]
  let V := tensorPow n B
  let D := Matrix.diagonal (star u)
  let W := tensorPow n Qubit.H.val
  let Z := V * D * W
  let Ψ : (Fin n → Fin 2) → Ket (Fin n → d) := fun x =>
    productKet fun j => if x j = 1 then φ else ψ
  have hΨ : ∀ x, (Ψ x).vec = V *ᵥ fun y => ∏ j, v (x j) (y j) := by
    intro x
    rw [tensorPow_mulVec]
    ext t
    change ∏ j, (if x j = 1 then φ else ψ).vec (t j) = ∏ j, (B *ᵥ v (x j)) (t j)
    refine Finset.prod_congr rfl fun j _ => ?_
    generalize x j = i
    fin_cases i
    · exact congrFun hψ (t j)
    · exact congrFun hφ (t j)
  have hV : Vᴴ * V = 1 := by
    rw [tensorPow_conjTranspose, tensorPow_mul, hB, tensorPow_one]
  have hW : Wᴴ * W = 1 := by
    rw [tensorPow_conjTranspose, tensorPow_mul]
    exact (congrArg (tensorPow n) (Unitary.coe_star_mul_self Qubit.H)).trans (tensorPow_one n)
  have hW' : W * Wᴴ = 1 := by
    rw [tensorPow_conjTranspose, tensorPow_mul]
    exact (congrArg (tensorPow n) (Unitary.coe_mul_star_self Qubit.H)).trans (tensorPow_one n)
  have hDs : Dᴴ = Matrix.diagonal u := by
    rw [Matrix.diagonal_conjTranspose, star_star]
  have hD : Dᴴ * D = 1 := by
    rw [hDs, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun y => (mul_comm (u y) (star (u y))).trans (hu y))
  have hD' : D * Dᴴ = 1 := by
    rw [hDs, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext hu)
  have hZs : Zᴴ = Wᴴ * (Dᴴ * Vᴴ) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  have hZV : Zᴴ * V = Wᴴ * Dᴴ := by
    rw [hZs, Matrix.mul_assoc, Matrix.mul_assoc, hV, Matrix.mul_one]
  have hZ : Zᴴ * Z = 1 := by
    change Zᴴ * (V * D * W) = 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hZV, Matrix.mul_assoc Wᴴ, hD, Matrix.mul_one, hW]
  have hZZ : Z * Zᴴ * V = V := by
    rw [Matrix.mul_assoc, hZV]
    change V * D * W * (Wᴴ * Dᴴ) = V
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc W, hW', Matrix.one_mul, Matrix.mul_assoc, hD',
      Matrix.mul_one]
  have hkey : ∀ i k : Fin 2, star (Qubit.H.val k i) * v i k =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ![1, w] i * ![(c : ℂ), (s : ℂ)] k := by
    intro i k
    fin_cases i <;> fin_cases k <;> simp [Qubit.H, v] <;> ring
  have hex : ∀ x, (Zᴴ *ᵥ (Ψ x).vec) x = 0 := by
    intro x
    rw [hΨ, Matrix.mulVec_mulVec, hZV, hDs, ← Matrix.mulVec_mulVec]
    have he : (Wᴴ *ᵥ (Matrix.diagonal u *ᵥ fun y => ∏ j, v (x j) (y j))) x =
        (∏ j, (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ![1, w] (x j))) *
          ∑ y, u y * ∏ j, ![(c : ℂ), (s : ℂ)] (y j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Matrix.mulVec_diagonal]
      change star (∏ j, Qubit.H.val (y j) (x j)) * (u y * ∏ j, v (x j) (y j)) = _
      rw [star_prod, mul_left_comm, ← Finset.prod_mul_distrib,
        Finset.prod_congr rfl fun j _ => hkey (x j) (y j), Finset.prod_mul_distrib]
      ring
    rw [he, hsum, mul_zero]
  obtain ⟨k, E, x, hE⟩ := exists_povm_of_isometry Z hZ Ψ hex fun x => by
    rw [hΨ, Matrix.mulVec_mulVec, hZZ]
  refine ⟨n, k, E, fun i j => decide (x i j = 1), fun i => ?_⟩
  simpa only [decide_eq_true_eq] using hE i

theorem pbr_theorem {ket : P → Ket d} {prep : P → Measure Λ}
    [∀ p, IsProbabilityMeasure (prep p)] (M : ∀ n, OntologicalModel ket prep n)
    (hM : ∀ n, (M n).PreparationIndependent) {p q : P}
    (hpq : MState.pure (ket p) ≠ MState.pure (ket q)) : prep p ⟂ₘ prep q := by
  obtain ⟨n, k, E, x, hE⟩ := exists_antidistinguishing_measurement (ket p) (ket q) hpq
  refine mutuallySingular_of_measurement (M n) (hM n) E (fun i j => if x i j then q else p)
    (fun i j => by by_cases hx : x i j <;> simp [hx]) fun i => ?_
  simpa only [apply_ite ket] using hE i

theorem sum_ofReal_measure {ι e : Type*} [Fintype ι] [Fintype e] [DecidableEq e] (E : POVM ι e)
    (ρ : MState e) : ∑ i, ENNReal.ofReal (E.measure ρ i : ℝ) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => (E.measure ρ i).2.1, ProbDistribution.normalized,
    ENNReal.ofReal_one]

def diracModel [Countable P] [MeasurableSpace P] [MeasurableSingletonClass P] (ket : P → Ket d)
    (n : ℕ) : OntologicalModel ket (fun p : P => Measure.dirac p) n where
  joint p := Measure.dirac p
  marginal p j := Measure.map_dirac' (measurable_pi_apply j) p
  response E :=
    { prob := fun i l =>
        ENNReal.ofReal (E.measure (MState.pure (productKet fun j => ket (l j))) i)
      measurable := fun _ => measurable_of_countable _
      normalized := fun _ => sum_ofReal_measure _ _ }
  born _ p _ := lintegral_dirac p _

theorem diracModel_preparationIndependent [Countable P] [MeasurableSpace P]
    [MeasurableSingletonClass P] (ket : P → Ket d) (n : ℕ) :
    (diracModel ket n).PreparationIndependent := by
  intro p
  refine (Measure.pi_eq fun s _ => ?_).symm
  change Measure.dirac p (Set.univ.pi s) = _
  simp only [Measure.dirac_apply]
  by_cases h : ∀ j, p j ∈ s j
  · rw [Set.indicator_of_mem (fun j _ => h j)]
    simp [h]
  · obtain ⟨j, hj⟩ := not_forall.1 h
    rw [Set.indicator_of_notMem (fun hs : p ∈ Set.univ.pi s => hj (hs j trivial)),
      Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)]

theorem pbr_premises_satisfiable :
    MState.pure ketZero ≠ MState.pure ketPlus ∧
      ∀ n, (diracModel ![ketZero, ketPlus] n).PreparationIndependent := by
  refine ⟨fun h => ?_, diracModel_preparationIndependent _⟩
  have h01 := congrArg (fun ρ : MState (Fin 2) => ρ.M.mat 0 1) h
  change ketZero.vec 0 * star (ketZero.vec 1) = ketPlus.vec 0 * star (ketPlus.vec 1) at h01
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 zero_lt_two)
  simp [ketZero, ketPlus, Ket.basis, hs] at h01

theorem norm_dotProduct_sq_le {e : Type*} [Fintype e] (u v : e → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ (∑ y, ‖u y‖ ^ 2) * ∑ y, ‖v y‖ ^ 2 := by
  have h : ‖star u ⬝ᵥ v‖ ≤ ∑ y, ‖u y‖ * ‖v y‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_))
    rw [norm_mul, Pi.star_apply, norm_star]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

open scoped MatrixOrder in
theorem overlap_sq_le_sum_min {ι e : Type*} [Fintype ι] [Fintype e] [DecidableEq e]
    (E : POVM ι e) (ψ φ : Ket e) :
    ‖star ψ.vec ⬝ᵥ φ.vec‖ ^ 2 ≤ 2 * ∑ i, min (E.measure (MState.pure ψ) i : ℝ)
      (E.measure (MState.pure φ) i : ℝ) := by
  have hB : ∀ i, ∃ B : Matrix e e ℂ, (E.mats i).mat = Bᴴ * B := fun i =>
    CStarAlgebra.nonneg_iff_eq_star_mul_self.1
      (HermitianMat.zero_le_iff.1 (E.nonneg i)).nonneg
  choose B hB using hB
  have hval : ∀ (χ : Ket e) (i : ι),
      (E.measure (MState.pure χ) i : ℝ) = ∑ y, ‖(B i *ᵥ χ.vec) y‖ ^ 2 := by
    intro χ i
    change ⟪E.mats i, (MState.pure χ).M⟫ = _
    rw [HermitianMat.inner_eq_re_trace, hB i]
    change (((B i)ᴴ * B i) * Matrix.vecMulVec χ.vec (star χ.vec)).trace.re = _
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      ← Matrix.star_mulVec, Matrix.trace_vecMulVec, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hsplit : star ψ.vec ⬝ᵥ φ.vec =
      ∑ i, star (B i *ᵥ ψ.vec) ⬝ᵥ (B i *ᵥ φ.vec) := by
    have h1 : ∑ i, (E.mats i).mat = 1 := by
      rw [← HermitianMat.mat_finset_sum, E.normalized, HermitianMat.mat_one]
    calc star ψ.vec ⬝ᵥ φ.vec = star ψ.vec ⬝ᵥ ((∑ i, (E.mats i).mat) *ᵥ φ.vec) := by
          rw [h1, Matrix.one_mulVec]
      _ = ∑ i, star ψ.vec ⬝ᵥ ((E.mats i).mat *ᵥ φ.vec) := by
          rw [Matrix.sum_mulVec, dotProduct_sum]
      _ = _ := Finset.sum_congr rfl fun i _ => by
          rw [hB i, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  set a : ι → ℝ := fun i => (E.measure (MState.pure ψ) i : ℝ) with ha
  set b : ι → ℝ := fun i => (E.measure (MState.pure φ) i : ℝ) with hb
  have ha0 : ∀ i, 0 ≤ a i := fun i => (E.measure (MState.pure ψ) i).2.1
  have hb0 : ∀ i, 0 ≤ b i := fun i => (E.measure (MState.pure φ) i).2.1
  have hterm : ∀ i, ‖star (B i *ᵥ ψ.vec) ⬝ᵥ (B i *ᵥ φ.vec)‖ ≤
      Real.sqrt (min (a i) (b i)) * Real.sqrt (max (a i) (b i)) := fun i => by
    rw [← Real.sqrt_mul (le_min (ha0 i) (hb0 i)), min_mul_max]
    refine Real.le_sqrt_of_sq_le ((norm_dotProduct_sq_le _ _).trans (le_of_eq ?_))
    rw [ha, hb]
    simp only [hval]
  have hmax : ∑ i, max (a i) (b i) ≤ 2 := by
    calc ∑ i, max (a i) (b i) ≤ ∑ i, (a i + b i) :=
          Finset.sum_le_sum fun i _ => max_le_add_of_nonneg (ha0 i) (hb0 i)
      _ = 2 := by
          rw [Finset.sum_add_distrib, ha, hb, ProbDistribution.normalized,
            ProbDistribution.normalized]
          norm_num
  have hmin0 : 0 ≤ ∑ i, min (a i) (b i) :=
    Finset.sum_nonneg fun i _ => le_min (ha0 i) (hb0 i)
  calc ‖star ψ.vec ⬝ᵥ φ.vec‖ ^ 2
      ≤ (∑ i, Real.sqrt (min (a i) (b i)) * Real.sqrt (max (a i) (b i))) ^ 2 := by
        rw [hsplit]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hterm i)) 2
    _ ≤ (∑ i, Real.sqrt (min (a i) (b i)) ^ 2) * ∑ i, Real.sqrt (max (a i) (b i)) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ i, min (a i) (b i)) * ∑ i, max (a i) (b i) := by
        simp only [Real.sq_sqrt (le_min (ha0 _) (hb0 _)),
          Real.sq_sqrt ((ha0 _).trans (le_max_left _ _))]
    _ ≤ (∑ i, min (a i) (b i)) * 2 := mul_le_mul_of_nonneg_left hmax hmin0
    _ = 2 * ∑ i, min (a i) (b i) := mul_comm _ _

def uniformCode : Measure (Fin 2 × Fin 2) := (4 : ℝ≥0∞)⁻¹ • Measure.count

local instance : IsProbabilityMeasure uniformCode := by
  constructor
  rw [uniformCode, smul_apply, Measure.count_univ, smul_eq_mul]
  simpa using ENNReal.inv_mul_cancel (a := 4) (by norm_num) (by norm_num)

theorem uniformCode_map_add (c : Fin 2 × Fin 2) :
    uniformCode.map (fun r => r + c) = uniformCode := by
  rw [uniformCode, Measure.map_smul]
  · congr 1
    exact map_add_right_eq_self Measure.count c
  · exact (measurable_of_countable _).aemeasurable

def codedModel (ket : Fin 2 → Ket d) (κ : Fin 2 → Measure (Fin 3))
    [∀ t, IsProbabilityMeasure (κ t)] (n : ℕ)
    (c : (Fin n → Fin 2) → Fin n → Fin 2 × Fin 2)
    (dec : (Fin n → Fin 3 × Fin 2 × Fin 2) → Fin n → Fin 2)
    (hdec : ∀ p (z : (Fin n → Fin 3) × Fin 2 × Fin 2), dec (fun j => (z.1 j, z.2 + c p j)) = p) :
    OntologicalModel ket (fun t => (κ t).prod uniformCode) n where
  joint p := ((Measure.pi fun j => κ (p j)).prod uniformCode).map
    fun z j => (z.1 j, z.2 + c p j)
  marginal p j := by
    rw [Measure.map_map (measurable_pi_apply j) (measurable_of_countable _)]
    exact ((measurePreserving_eval (fun j => κ (p j)) j).prod
      ⟨measurable_of_countable _, uniformCode_map_add (c p j)⟩).map_eq
  response E :=
    { prob := fun i l =>
        ENNReal.ofReal (E.measure (MState.pure (productKet fun j => ket (dec l j))) i)
      measurable := fun _ => measurable_of_countable _
      normalized := fun _ => sum_ofReal_measure _ _ }
  born E p i := by
    rw [lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
    simp only [hdec, lintegral_const, measure_univ, mul_one]

def overlapLabel (ε : ℝ) (t : Fin 2) : Measure (Fin 3) :=
  ENNReal.ofReal (1 - ε) • Measure.dirac t.castSucc + ENNReal.ofReal ε • Measure.dirac 2

theorem overlapLabel_isProbabilityMeasure {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (t : Fin 2) :
    IsProbabilityMeasure (overlapLabel ε t) := by
  constructor
  rw [overlapLabel, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (sub_nonneg.2 h1) h0,
    sub_add_cancel, ENNReal.ofReal_one]

def overlapResponse {k : ℕ} (ε : ℝ) (g : Fin 2 → Fin k → ℝ) (i : Fin k) : Fin 3 → ℝ :=
  let m := min (g 0 i) (g 1 i) / ∑ i, min (g 0 i) (g 1 i)
  ![(g 0 i - ε * m) / (1 - ε), (g 1 i - ε * m) / (1 - ε), m]

theorem overlapResponse_nonneg {k : ℕ} {ε : ℝ} {g : Fin 2 → Fin k → ℝ} (hg : ∀ t i, 0 ≤ g t i)
    (h0 : 0 < ε) (h1 : ε < 1) (hS : ε ≤ ∑ i, min (g 0 i) (g 1 i)) (i : Fin k) (s : Fin 3) :
    0 ≤ overlapResponse ε g i s := by
  have hm : 0 ≤ min (g 0 i) (g 1 i) := le_min (hg 0 i) (hg 1 i)
  have hS0 := h0.trans_le hS
  have hle : ε * (min (g 0 i) (g 1 i) / ∑ i, min (g 0 i) (g 1 i)) ≤ min (g 0 i) (g 1 i) := by
    rw [mul_div_assoc', div_le_iff₀ hS0, mul_comm]
    exact mul_le_mul_of_nonneg_left hS hm
  have h1' : 0 ≤ 1 - ε := (sub_pos.2 h1).le
  fin_cases s
  · exact div_nonneg (sub_nonneg.2 (hle.trans (min_le_left _ _))) h1'
  · exact div_nonneg (sub_nonneg.2 (hle.trans (min_le_right _ _))) h1'
  · exact div_nonneg hm hS0.le

theorem overlapResponse_sum {k : ℕ} {ε : ℝ} {g : Fin 2 → Fin k → ℝ} (hg : ∀ t, ∑ i, g t i = 1)
    (h0 : 0 < ε) (h1 : ε < 1) (hS : ε ≤ ∑ i, min (g 0 i) (g 1 i)) (s : Fin 3) :
    ∑ i, overlapResponse ε g i s = 1 := by
  have hm : ∑ i, min (g 0 i) (g 1 i) / ∑ i, min (g 0 i) (g 1 i) = 1 := by
    rw [← Finset.sum_div, div_self (h0.trans_le hS).ne']
  have h1' : 1 - ε ≠ 0 := (sub_pos.2 h1).ne'
  have hd : ∀ t, ∑ i, (g t i - ε * (min (g 0 i) (g 1 i) / ∑ i, min (g 0 i) (g 1 i))) / (1 - ε) =
      1 := fun t => by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hm, hg t, mul_one,
      div_self h1']
  fin_cases s
  · exact hd 0
  · exact hd 1
  · exact hm

theorem overlapResponse_mix {k : ℕ} {ε : ℝ} (g : Fin 2 → Fin k → ℝ) (h1 : ε < 1) (i : Fin k)
    (t : Fin 2) : (1 - ε) * overlapResponse ε g i t.castSucc + ε * overlapResponse ε g i 2 =
      g t i := by
  have h1' : 1 - ε ≠ 0 := (sub_pos.2 h1).ne'
  have h : ∀ m : ℝ, (1 - ε) * ((g t i - ε * m) / (1 - ε)) + ε * m = g t i := fun m => by
    rw [mul_div_cancel₀ _ h1', sub_add_cancel]
  fin_cases t <;> exact h _

theorem exists_single_model (ket : Fin 2 → Ket d) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1)
    (hE : ∀ {k : ℕ} (E : POVM (Fin k) (Fin 1 → d)), ε ≤ ∑ i,
      min (E.measure (MState.pure (productKet fun _ => ket 0)) i : ℝ)
        (E.measure (MState.pure (productKet fun _ => ket 1)) i : ℝ)) :
    Nonempty (OntologicalModel ket (fun t => (overlapLabel ε t).prod uniformCode) 1) := by
  have := overlapLabel_isProbabilityMeasure h0.le h1.le
  let g : ∀ {k : ℕ}, POVM (Fin k) (Fin 1 → d) → Fin 2 → Fin k → ℝ := fun E t i =>
    (E.measure (MState.pure (productKet fun _ => ket t)) i : ℝ)
  have hg0 : ∀ {k : ℕ} (E : POVM (Fin k) (Fin 1 → d)) t i, 0 ≤ g E t i :=
    fun E t i => (E.measure _ i).2.1
  have hg1 : ∀ {k : ℕ} (E : POVM (Fin k) (Fin 1 → d)) t, ∑ i, g E t i = 1 :=
    fun E t => ProbDistribution.normalized _
  refine ⟨{
    joint := fun p => ((overlapLabel ε (p 0)).prod uniformCode).map fun l _ => l
    marginal := fun p j => ?_
    response := fun E =>
      { prob := fun i l => ENNReal.ofReal (overlapResponse ε (g E) i (l 0).1)
        measurable := fun _ => measurable_of_countable _
        normalized := fun l => ?_ }
    born := fun E p i => ?_ }⟩
  · rw [Measure.map_map (measurable_pi_apply j) (measurable_of_countable _), Subsingleton.elim j 0]
    exact Measure.map_id
  · rw [← ENNReal.ofReal_sum_of_nonneg fun i _ =>
      overlapResponse_nonneg (hg0 E) h0 h1 (hE E) i _,
      overlapResponse_sum (hg1 E) h0 h1 (hE E), ENNReal.ofReal_one]
  · have hp : (fun j => ket (p j)) = fun _ => ket (p 0) :=
      funext fun j => by rw [Subsingleton.elim j 0]
    have hn := overlapResponse_nonneg (hg0 E) h0 h1 (hE E) i
    rw [lintegral_map (measurable_of_countable _) (measurable_of_countable _), hp]
    refine (measurePreserving_fst (μ := overlapLabel ε (p 0)) (ν := uniformCode)).lintegral_comp
      (f := fun s => ENNReal.ofReal (overlapResponse ε (g E) i s))
      (measurable_of_countable _) |>.trans ?_
    change _ = ENNReal.ofReal (g E (p 0) i)
    rw [overlapLabel,
      lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
      lintegral_dirac, smul_eq_mul, smul_eq_mul, ← ENNReal.ofReal_mul (sub_pos.2 h1).le,
      ← ENNReal.ofReal_mul h0.le, ← ENNReal.ofReal_add
        (mul_nonneg (sub_pos.2 h1).le (hn _)) (mul_nonneg h0.le (hn _)),
      overlapResponse_mix (g E) h1]

theorem overlapping_models_without_independence (ket : Fin 2 → Ket d)
    (h : star (ket 0).vec ⬝ᵥ (ket 1).vec ≠ 0) :
    ∃ (prep : Fin 2 → Measure (Fin 3 × Fin 2 × Fin 2)) (_ : ∀ n, OntologicalModel ket prep n),
      (∀ t, IsProbabilityMeasure (prep t)) ∧ ¬ prep 0 ⟂ₘ prep 1 := by
  let ε : ℝ := min (‖star (ket 0).vec ⬝ᵥ (ket 1).vec‖ ^ 2 / 2) (1 / 2)
  have h0 : 0 < ε := lt_min (by positivity) (by norm_num)
  have h1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have := overlapLabel_isProbabilityMeasure h0.le h1.le
  have hin : star (productKet fun _ : Fin 1 => ket 0).vec ⬝ᵥ (productKet fun _ : Fin 1 => ket 1).vec
      = star (ket 0).vec ⬝ᵥ (ket 1).vec := by
    rw [dotProduct, dotProduct, ← (Equiv.funUnique (Fin 1) d).sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [productKet, Ket.apply]
  obtain ⟨M1⟩ := exists_single_model ket h0 h1 fun E => by
    have hE := overlap_sq_le_sum_min E (productKet fun _ => ket 0) (productKet fun _ => ket 1)
    rw [hin] at hE
    exact (min_le_left _ _).trans (by linarith)
  refine ⟨fun t => (overlapLabel ε t).prod uniformCode, fun
    | 0 => codedModel ket _ 0 (fun _ _ => 0) (fun _ j => j.elim0) fun _ _ => Subsingleton.elim _ _
    | 1 => M1
    | n + 2 => codedModel ket _ (n + 2) (fun p j => if j = 0 then 0 else (p 0, p j))
        (fun l j => if j = 0 then ((l 1).2 - (l 0).2).1 else ((l j).2 - (l 0).2).2) fun p z => by
          ext j
          by_cases hj : j = 0 <;> simp [hj], fun _ => inferInstance, ?_⟩
  rintro ⟨s, _, hs0, hs1⟩
  have hx : ∀ t, ((overlapLabel ε t).prod uniformCode) {(2, 0)} ≠ 0 := fun t => by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    refine mul_ne_zero ?_ ?_
    · simp [overlapLabel, h0]
    · simp [uniformCode]
  by_cases hs : ((2, 0) : Fin 3 × Fin 2 × Fin 2) ∈ s
  · exact hx 0 (measure_mono_null (Set.singleton_subset_iff.2 hs) hs0)
  · exact hx 1 (measure_mono_null (Set.singleton_subset_iff.2 hs) hs1)

theorem independence_not_removable :
    MState.pure ketZero ≠ MState.pure ketPlus ∧
      ∃ (prep : Fin 2 → Measure (Fin 3 × Fin 2 × Fin 2))
        (_ : ∀ n, OntologicalModel ![ketZero, ketPlus] prep n),
        (∀ t, IsProbabilityMeasure (prep t)) ∧ ¬ prep 0 ⟂ₘ prep 1 := by
  refine ⟨pbr_premises_satisfiable.1, overlapping_models_without_independence _ ?_⟩
  simp [ketZero, ketPlus, Ket.basis, dotProduct]

assert_pure_kernel measure_pi_mono
assert_pure_kernel overlap_pow_le
assert_pure_kernel mutuallySingular_of_exclusion
assert_pure_kernel mutuallySingular_of_measurement
assert_pure_kernel exclusionPOVM_excludes
assert_pure_kernel pbr_zero_plus
assert_pure_kernel exists_phases
assert_pure_kernel exists_polar_pair
assert_pure_kernel exists_povm_of_isometry
assert_pure_kernel exists_antidistinguishing_measurement
assert_pure_kernel pbr_theorem
assert_pure_kernel diracModel_preparationIndependent
assert_pure_kernel pbr_premises_satisfiable
assert_pure_kernel overlap_sq_le_sum_min
assert_pure_kernel exists_single_model
assert_pure_kernel overlapping_models_without_independence
assert_pure_kernel independence_not_removable

end PhysProof.PBR
