import PhysProof.QuantumInfo.MState
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Metatheory.StatementCoupling

/-! Haar Average Subsystem Purity — Exact unitary-invariant probability-measure mean purity (m + n) / (m * n + 1) and measure existence for nonempty finite-dimensional bipartite pure states; no gravity or black-hole dynamics proved. -/

noncomputable section

namespace PhysProof.HaarRandomStatePurity

open scoped BigOperators Matrix
open MeasureTheory

abbrev ketTopologicalSpace {d : Type*} [Fintype d] : TopologicalSpace (Ket d) :=
  TopologicalSpace.induced Ket.vec inferInstance

attribute [local instance] ketTopologicalSpace

abbrev ketMeasurableSpace {d : Type*} [Fintype d] : MeasurableSpace (Ket d) :=
  borel (Ket d)

attribute [local instance] ketMeasurableSpace

theorem ketBorelSpace {d : Type*} [Fintype d] : BorelSpace (Ket d) :=
  ⟨rfl⟩

attribute [local instance] ketBorelSpace

def applyUnitary {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (ψ : Ket d) : Ket d where
  vec := U.val.mulVec ψ.vec
  normalized' := by
    have hdot : ∀ v : d → ℂ, star v ⬝ᵥ v = ∑ x : d, ((‖v x‖ ^ 2 : ℝ) : ℂ) := fun v => by
      simp only [dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have h1 : ∑ x : d, ((‖U.val.mulVec ψ.vec x‖ ^ 2 : ℝ) : ℂ) =
        ∑ x : d, ((‖ψ.vec x‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hdot, ← hdot]
      have hU : U.valᴴ * U.val = 1 := Unitary.coe_star_mul_self U
      calc star (U.val.mulVec ψ.vec) ⬝ᵥ U.val.mulVec ψ.vec
          = (star ψ.vec ᵥ* U.valᴴ) ⬝ᵥ U.val.mulVec ψ.vec := by
              rw [Matrix.star_mulVec]
        _ = star ψ.vec ⬝ᵥ (U.valᴴ * U.val).mulVec ψ.vec := by
              rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
        _ = star ψ.vec ⬝ᵥ ψ.vec := by
              rw [hU, Matrix.one_mulVec]
    have hre := congrArg Complex.re h1
    simp only [Complex.re_sum, Complex.ofReal_re] at hre
    exact hre.trans ψ.normalized'

def IsUnitaryInvariant {d : Type*} [Fintype d] [DecidableEq d]
    (μ : Measure (Ket d)) : Prop :=
  ∀ U : Matrix.unitaryGroup d ℂ, μ.map (applyUnitary U) = μ

private theorem continuous_ket_apply {d : Type*} [Fintype d] (x : d) :
    Continuous (fun ψ : Ket d => ψ.vec x) :=
  (continuous_apply x).comp continuous_induced_dom

private theorem ket_norm_le_one {d : Type*} [Fintype d] (ψ : Ket d) (x : d) :
    ‖ψ.vec x‖ ≤ 1 := by
  have hsq : ‖ψ.vec x‖ ^ 2 ≤ 1 := by
    calc ‖ψ.vec x‖ ^ 2
        ≤ ∑ y : d, ‖ψ.vec y‖ ^ 2 :=
          Finset.single_le_sum (fun y _ => sq_nonneg ‖ψ.vec y‖) (Finset.mem_univ x)
      _ = 1 := ψ.normalized'
  nlinarith [norm_nonneg (ψ.vec x)]

private theorem continuous_applyUnitary {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) : Continuous (applyUnitary U) := by
  rw [continuous_induced_rng]
  refine continuous_pi fun x => ?_
  change Continuous fun ψ : Ket d => ∑ y : d, U.val x y * ψ.vec y
  exact continuous_finsetSum _ fun y _ => continuous_const.mul (continuous_ket_apply y)

private theorem applyUnitary_mul {d : Type*} [Fintype d] [DecidableEq d]
    (U V : Matrix.unitaryGroup d ℂ) (ψ : Ket d) :
    applyUnitary U (applyUnitary V ψ) = applyUnitary (U * V) ψ := by
  apply Ket.ext
  intro x
  change (U.val.mulVec (V.val.mulVec ψ.vec)) x = ((U.val * V.val).mulVec ψ.vec) x
  rw [Matrix.mulVec_mulVec]

private theorem integral_applyUnitary_eq {d : Type*} [Fintype d] [DecidableEq d]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    {μ : Measure (Ket d)} (hμ : IsUnitaryInvariant μ)
    (U : Matrix.unitaryGroup d ℂ) {f : Ket d → E} (hf : Continuous f) :
    ∫ ψ, f (applyUnitary U ψ) ∂μ = ∫ ψ, f ψ ∂μ := by
  have hm : AEMeasurable (applyUnitary U) μ :=
    (continuous_applyUnitary U).measurable.aemeasurable
  calc ∫ ψ, f (applyUnitary U ψ) ∂μ
      = ∫ ψ, f ψ ∂(μ.map (applyUnitary U)) := (integral_map hm hf.aestronglyMeasurable).symm
    _ = ∫ ψ, f ψ ∂μ := by rw [hμ U]

private theorem continuous_monomial4 {d : Type*} [Fintype d] (p q r s : d) :
    Continuous (fun ψ : Ket d => ψ.vec p * star (ψ.vec q) * ψ.vec r * star (ψ.vec s)) :=
  (((continuous_ket_apply p).mul (continuous_star.comp (continuous_ket_apply q))).mul
    (continuous_ket_apply r)).mul (continuous_star.comp (continuous_ket_apply s))

private theorem integrable_monomial4 {d : Type*} [Fintype d]
    {μ : Measure (Ket d)} [IsProbabilityMeasure μ] (p q r s : d) :
    Integrable (fun ψ : Ket d => ψ.vec p * star (ψ.vec q) * ψ.vec r * star (ψ.vec s)) μ := by
  refine Integrable.of_bound (continuous_monomial4 p q r s).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ψ => ?_)
  have hp := ket_norm_le_one ψ p
  have hq := ket_norm_le_one ψ q
  have hr := ket_norm_le_one ψ r
  have hs := ket_norm_le_one ψ s
  simp only [norm_mul, norm_star]
  have h1 : ‖ψ.vec p‖ * ‖ψ.vec q‖ ≤ 1 := by
    nlinarith [norm_nonneg (ψ.vec p), norm_nonneg (ψ.vec q)]
  have h2 : ‖ψ.vec p‖ * ‖ψ.vec q‖ * ‖ψ.vec r‖ ≤ 1 := by
    nlinarith [mul_nonneg (norm_nonneg (ψ.vec p)) (norm_nonneg (ψ.vec q)), norm_nonneg (ψ.vec r)]
  nlinarith [mul_nonneg (mul_nonneg (norm_nonneg (ψ.vec p)) (norm_nonneg (ψ.vec q)))
    (norm_nonneg (ψ.vec r)), norm_nonneg (ψ.vec s)]

private theorem mul_star_self_eq_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem continuous_norm_sq_mul {d : Type*} [Fintype d] (p q : d) :
    Continuous (fun ψ : Ket d => ‖ψ.vec p‖ ^ 2 * ‖ψ.vec q‖ ^ 2) :=
  ((continuous_norm.comp (continuous_ket_apply p)).pow 2).mul
    ((continuous_norm.comp (continuous_ket_apply q)).pow 2)

private theorem integrable_norm_sq_mul {d : Type*} [Fintype d]
    {μ : Measure (Ket d)} [IsProbabilityMeasure μ] (p q : d) :
    Integrable (fun ψ : Ket d => ‖ψ.vec p‖ ^ 2 * ‖ψ.vec q‖ ^ 2) μ := by
  refine Integrable.of_bound (continuous_norm_sq_mul p q).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ψ => ?_)
  have hp := ket_norm_le_one ψ p
  have hq := ket_norm_le_one ψ q
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  have hp2 : ‖ψ.vec p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (ψ.vec p)]
  have hq2 : ‖ψ.vec q‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (ψ.vec q)]
  nlinarith [sq_nonneg ‖ψ.vec p‖, sq_nonneg ‖ψ.vec q‖]

private theorem monomial4_phase_zero {d : Type*} [Fintype d] [DecidableEq d]
    {μ : Measure (Ket d)} (hμ : IsUnitaryInvariant μ)
    (x₀ p q r s : d)
    (hphase : (if p = x₀ then Complex.I else (1 : ℂ)) *
        star (if q = x₀ then Complex.I else (1 : ℂ)) *
        (if r = x₀ then Complex.I else (1 : ℂ)) *
        star (if s = x₀ then Complex.I else (1 : ℂ)) ≠ 1) :
    ∫ ψ, ψ.vec p * star (ψ.vec q) * ψ.vec r * star (ψ.vec s) ∂μ = 0 := by
  let χ : d → ℂ := fun x => if x = x₀ then Complex.I else 1
  have hχ : ∀ x : d, χ x * star (χ x) = 1 := fun x => by
    dsimp [χ]
    split_ifs <;> simp [Complex.I_mul_I]
  let Umat : Matrix d d ℂ := Matrix.diagonal χ
  have hUmem : Umat ∈ Matrix.unitaryGroup d ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [Umat, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
    split_ifs with hij
    · subst hij
      exact hχ i
    · rfl
  let U : Matrix.unitaryGroup d ℂ := ⟨Umat, hUmem⟩
  have hUact : ∀ (ψ : Ket d) (x : d), (applyUnitary U ψ).vec x = χ x * ψ.vec x := fun ψ x => by
    change (Matrix.diagonal χ).mulVec ψ.vec x = χ x * ψ.vec x
    rw [Matrix.mulVec_diagonal]
  have hinv := integral_applyUnitary_eq hμ U (continuous_monomial4 p q r s)
  have hfun : (fun ψ : Ket d =>
      (applyUnitary U ψ).vec p * star ((applyUnitary U ψ).vec q) *
        (applyUnitary U ψ).vec r * star ((applyUnitary U ψ).vec s)) =
      fun ψ : Ket d =>
        (χ p * star (χ q) * χ r * star (χ s)) *
          (ψ.vec p * star (ψ.vec q) * ψ.vec r * star (ψ.vec s)) := by
    funext ψ
    simp only [hUact, star_mul']
    ring
  rw [hfun, integral_const_mul] at hinv
  have hsub : (χ p * star (χ q) * χ r * star (χ s) - 1) *
      (∫ ψ, ψ.vec p * star (ψ.vec q) * ψ.vec r * star (ψ.vec s) ∂μ) = 0 := by
    linear_combination hinv
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hphase)

private theorem integral_monomial4_eq_zero_of_unmatched {d : Type*} [Fintype d] [DecidableEq d]
    {μ : Measure (Ket d)} (hμ : IsUnitaryInvariant μ)
    {p q r s : d} (h1 : ¬ (p = q ∧ r = s)) (h2 : ¬ (p = s ∧ r = q)) :
    ∫ ψ, ψ.vec p * star (ψ.vec q) * ψ.vec r * star (ψ.vec s) ∂μ = 0 := by
  have hI_ne_one : (Complex.I : ℂ) ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    norm_num at this
  have hneg_one_ne_one : (-1 : ℂ) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  by_cases hpq : p = q
  · subst hpq
    have hrs : r ≠ s := fun h => h1 ⟨rfl, h⟩
    refine monomial4_phase_zero hμ r p p r s ?_
    have hpp : (if p = r then Complex.I else (1 : ℂ)) *
        star (if p = r then Complex.I else (1 : ℂ)) = 1 := by
      split_ifs <;> simp [Complex.I_mul_I]
    simp only [hpp, one_mul, ite_true, hrs.symm, ite_false, star_one, mul_one]
    exact hI_ne_one
  · by_cases hps : p = s
    · subst hps
      have hrq : r ≠ q := fun h => h2 ⟨rfl, h⟩
      refine monomial4_phase_zero hμ r p q r p ?_
      have hpp : (if p = r then Complex.I else (1 : ℂ)) *
          star (if p = r then Complex.I else (1 : ℂ)) = 1 := by
        split_ifs <;> simp [Complex.I_mul_I]
      have hsimp : (if p = r then Complex.I else (1 : ℂ)) *
          star (if q = r then Complex.I else (1 : ℂ)) *
          (if r = r then Complex.I else (1 : ℂ)) *
          star (if p = r then Complex.I else (1 : ℂ)) =
          ((if p = r then Complex.I else (1 : ℂ)) *
            star (if p = r then Complex.I else (1 : ℂ))) *
          star (if q = r then Complex.I else (1 : ℂ)) *
          (if r = r then Complex.I else (1 : ℂ)) := by ring
      rw [hsimp, hpp]
      simp only [one_mul, hrq.symm, ite_false, star_one, ite_true]
      exact hI_ne_one
    · refine monomial4_phase_zero hμ p p q r s ?_
      have hqp : q ≠ p := Ne.symm hpq
      have hsp : s ≠ p := Ne.symm hps
      simp only [ite_true, hqp, hsp, ite_false, star_one, mul_one]
      split_ifs
      · rw [Complex.I_mul_I]
        exact hneg_one_ne_one
      · rw [mul_one]
        exact hI_ne_one

private theorem integral_perm_eq {d : Type*} [Fintype d] [DecidableEq d]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    {μ : Measure (Ket d)} (hμ : IsUnitaryInvariant μ)
    (σ : Equiv.Perm d) {f : (d → ℂ) → E} (hf : Continuous f) :
    ∫ ψ, f (fun x => ψ.vec (σ x)) ∂μ = ∫ ψ, f ψ.vec ∂μ := by
  let Pmat : Matrix d d ℂ := Matrix.of fun i j => if σ i = j then 1 else 0
  have hPmem : Pmat ∈ Matrix.unitaryGroup d ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [Pmat, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply]
    have hterm : ∀ k : d, (if σ i = k then (1 : ℂ) else 0) *
        star (if σ j = k then (1 : ℂ) else 0) =
        if k = σ i then (if σ j = σ i then 1 else 0) else 0 := fun k => by
      by_cases hk : k = σ i
      · subst hk
        simp only [ite_true, one_mul]
        split_ifs <;> simp
      · have hne : σ i ≠ k := Ne.symm hk
        simp [hk, hne]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, σ.injective.eq_iff]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  let P : Matrix.unitaryGroup d ℂ := ⟨Pmat, hPmem⟩
  have hPact : ∀ (ψ : Ket d), (applyUnitary P ψ).vec = fun x => ψ.vec (σ x) := fun ψ => by
    funext x
    change ∑ k : d, (if σ x = k then (1 : ℂ) else 0) * ψ.vec k = ψ.vec (σ x)
    have hterm : ∀ k : d, (if σ x = k then (1 : ℂ) else 0) * ψ.vec k =
        if k = σ x then ψ.vec k else 0 := fun k => by
      by_cases hk : k = σ x
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    simp_rw [hterm]
    simp
  have hcont : Continuous (fun ψ : Ket d => f ψ.vec) := hf.comp continuous_induced_dom
  have hinv := integral_applyUnitary_eq hμ P hcont
  simpa only [hPact] using hinv

private theorem integral_norm_pow_four_eq {d : Type*} [Fintype d] [DecidableEq d]
    {μ : Measure (Ket d)} (hμ : IsUnitaryInvariant μ) (p r : d) :
    ∫ ψ, ‖ψ.vec p‖ ^ 4 ∂μ = ∫ ψ, ‖ψ.vec r‖ ^ 4 ∂μ := by
  have hcont : Continuous (fun v : d → ℂ => ‖v p‖ ^ 4) :=
    (continuous_norm.comp (continuous_apply p)).pow 4
  have h := integral_perm_eq hμ (Equiv.swap p r) hcont
  simpa only [Equiv.swap_apply_left] using h.symm

private theorem integral_norm_sq_mul_eq {d : Type*} [Fintype d] [DecidableEq d]
    {μ : Measure (Ket d)} (hμ : IsUnitaryInvariant μ)
    {p q r s : d} (hpq : p ≠ q) (hrs : r ≠ s) :
    ∫ ψ, ‖ψ.vec p‖ ^ 2 * ‖ψ.vec q‖ ^ 2 ∂μ = ∫ ψ, ‖ψ.vec r‖ ^ 2 * ‖ψ.vec s‖ ^ 2 ∂μ := by
  let σ₁ : Equiv.Perm d := Equiv.swap p r
  let q' : d := σ₁ q
  have hq'r : q' ≠ r := by
    intro h
    have h1 : σ₁ q = σ₁ p := h.trans (Equiv.swap_apply_left p r).symm
    exact hpq (σ₁.injective h1).symm
  let σ : Equiv.Perm d := Equiv.swap q' s * σ₁
  have hσp : σ p = r := by
    change Equiv.swap q' s (σ₁ p) = r
    rw [Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hq'r.symm hrs
  have hσq : σ q = s := by
    change Equiv.swap q' s q' = s
    exact Equiv.swap_apply_left q' s
  have hcont : Continuous (fun v : d → ℂ => ‖v p‖ ^ 2 * ‖v q‖ ^ 2) :=
    ((continuous_norm.comp (continuous_apply p)).pow 2).mul
      ((continuous_norm.comp (continuous_apply q)).pow 2)
  have h := integral_perm_eq hμ σ hcont
  simpa only [hσp, hσq] using h.symm

private theorem exists_rot45_unitary {d : Type*} [Fintype d] [DecidableEq d]
    {p q : d} (hpq : p ≠ q) :
    ∃ (c : ℂ) (R : Matrix.unitaryGroup d ℂ),
      star c = c ∧ c * c + c * c = 1 ∧
      ∀ ψ : Ket d, (applyUnitary R ψ).vec p = c * (ψ.vec p + ψ.vec q) := by
  let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hc_star : star c = c := by
    simp only [c, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hc_sq : c * c = (2 : ℂ)⁻¹ := by
    simp only [c, ← mul_inv, ← Complex.ofReal_mul]
    rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hc_two : c * c + c * c = 1 := by
    rw [hc_sq]
    norm_num
  let Rmat : Matrix d d ℂ := Matrix.of fun i j =>
    if i = p then (if j = p then c else if j = q then c else 0)
    else if i = q then (if j = p then c else if j = q then -c else 0)
    else if i = j then 1 else 0
  have hsum_pq : ∀ f : d → ℂ, (∀ k : d, k ≠ p → k ≠ q → f k = 0) →
      ∑ k : d, f k = f p + f q := fun f hf => by
    rw [Finset.sum_eq_add p q hpq
      (fun k _ h => hf k h.1 h.2)
      (fun hp => absurd (Finset.mem_univ p) hp)
      (fun hq => absurd (Finset.mem_univ q) hq)]
  have hRmem : Rmat ∈ Matrix.unitaryGroup d ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply]
    by_cases hip : i = p
    · rw [hip, hsum_pq]
      · simp only [Rmat, Matrix.of_apply, ite_true, hpq.symm, ite_false]
        by_cases hjp : j = p
        · rw [hjp]
          simp only [ite_true, hc_star, hc_two]
        · by_cases hjq : j = q
          · rw [hjq]
            simp only [hpq.symm, hpq, ite_false, ite_true, star_neg, hc_star, mul_neg,
              add_neg_cancel]
          · simp only [hjp, hjq, ite_false, Ne.symm hjp, star_zero, mul_zero, add_zero]
      · intro k hkp hkq
        simp [Rmat, hkp, hkq]
    · by_cases hiq : i = q
      · rw [hiq, hsum_pq]
        · simp only [Rmat, Matrix.of_apply, hpq.symm, ite_false, ite_true]
          by_cases hjp : j = p
          · rw [hjp]
            simp only [ite_true, hpq.symm, ite_false, hc_star, neg_mul, add_neg_cancel]
          · by_cases hjq : j = q
            · rw [hjq]
              simp only [hpq.symm, ite_false, ite_true, star_neg, hc_star, neg_mul, mul_neg,
                neg_neg, hc_two]
            · simp only [hjp, hjq, ite_false, Ne.symm hjq, star_zero, mul_zero, add_zero]
        · intro k hkp hkq
          simp [Rmat, hpq.symm, hkp, hkq]
      · rw [Finset.sum_eq_single i]
        · simp only [Rmat, Matrix.of_apply, hip, hiq, ite_false, ite_true, one_mul]
          by_cases hjp : j = p
          · rw [hjp]
            simp only [ite_true, hip, ite_false, star_zero]
          · by_cases hjq : j = q
            · rw [hjq]
              simp only [hpq.symm, ite_false, ite_true, hiq, star_zero]
            · simp only [hjp, hjq, ite_false]
              by_cases hij : i = j
              · rw [hij]; simp
              · simp [hij, Ne.symm hij]
        · intro k _ hki
          simp [Rmat, hip, hiq, Ne.symm hki]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
  refine ⟨c, ⟨Rmat, hRmem⟩, hc_star, hc_two, fun ψ => ?_⟩
  change ∑ k : d, Rmat p k * ψ.vec k = c * (ψ.vec p + ψ.vec q)
  rw [hsum_pq]
  · simp only [Rmat, Matrix.of_apply, ite_true, hpq.symm, ite_false]
    ring
  · intro k hkp hkq
    simp [Rmat, hkp, hkq]

private theorem integral_norm_pow_four_eq_two_mul {d : Type*} [Fintype d] [DecidableEq d]
    {μ : Measure (Ket d)} [IsProbabilityMeasure μ] (hμ : IsUnitaryInvariant μ)
    {p q : d} (hpq : p ≠ q) :
    ∫ ψ, ‖ψ.vec p‖ ^ 4 ∂μ = 2 * ∫ ψ, ‖ψ.vec p‖ ^ 2 * ‖ψ.vec q‖ ^ 2 ∂μ := by
  obtain ⟨c, R, hc_star, hc_two, hRact⟩ := exists_rot45_unitary hpq
  have hc_sq : c * c = (2 : ℂ)⁻¹ := by
    have h2 : (2 : ℂ) * (c * c) = 1 := by linear_combination hc_two
    calc c * c = (2 : ℂ)⁻¹ * ((2 : ℂ) * (c * c)) := by ring
      _ = (2 : ℂ)⁻¹ * 1 := by rw [h2]
      _ = (2 : ℂ)⁻¹ := mul_one _
  let A : ℝ := ∫ ψ, ‖ψ.vec p‖ ^ 4 ∂μ
  let B : ℝ := ∫ ψ, ‖ψ.vec p‖ ^ 2 * ‖ψ.vec q‖ ^ 2 ∂μ
  have hAq : ∫ ψ, ‖ψ.vec q‖ ^ 4 ∂μ = A := integral_norm_pow_four_eq hμ q p
  have hBqp : ∫ ψ, ‖ψ.vec q‖ ^ 2 * ‖ψ.vec p‖ ^ 2 ∂μ = B :=
    integral_norm_sq_mul_eq hμ hpq.symm hpq
  have hA_eq : ∫ ψ, ψ.vec p * star (ψ.vec p) * ψ.vec p * star (ψ.vec p) ∂μ = (A : ℂ) := by
    have hf : (fun ψ : Ket d => ψ.vec p * star (ψ.vec p) * ψ.vec p * star (ψ.vec p)) =
        fun ψ : Ket d => ((‖ψ.vec p‖ ^ 4 : ℝ) : ℂ) := by
      funext ψ
      calc ψ.vec p * star (ψ.vec p) * ψ.vec p * star (ψ.vec p)
          = (ψ.vec p * star (ψ.vec p)) * (ψ.vec p * star (ψ.vec p)) := by ring
        _ = ((‖ψ.vec p‖ ^ 2 : ℝ) : ℂ) * ((‖ψ.vec p‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_star_self_eq_norm_sq]
        _ = ((‖ψ.vec p‖ ^ 4 : ℝ) : ℂ) := by
            push_cast
            ring
    rw [hf, integral_complex_ofReal]
  have hAq_eq : ∫ ψ, ψ.vec q * star (ψ.vec q) * ψ.vec q * star (ψ.vec q) ∂μ = (A : ℂ) := by
    have hf : (fun ψ : Ket d => ψ.vec q * star (ψ.vec q) * ψ.vec q * star (ψ.vec q)) =
        fun ψ : Ket d => ((‖ψ.vec q‖ ^ 4 : ℝ) : ℂ) := by
      funext ψ
      calc ψ.vec q * star (ψ.vec q) * ψ.vec q * star (ψ.vec q)
          = (ψ.vec q * star (ψ.vec q)) * (ψ.vec q * star (ψ.vec q)) := by ring
        _ = ((‖ψ.vec q‖ ^ 2 : ℝ) : ℂ) * ((‖ψ.vec q‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_star_self_eq_norm_sq]
        _ = ((‖ψ.vec q‖ ^ 4 : ℝ) : ℂ) := by
            push_cast
            ring
    rw [hf, integral_complex_ofReal, hAq]
  have hB_eq1 : ∫ ψ, ψ.vec p * star (ψ.vec p) * ψ.vec q * star (ψ.vec q) ∂μ = (B : ℂ) := by
    have hf : (fun ψ : Ket d => ψ.vec p * star (ψ.vec p) * ψ.vec q * star (ψ.vec q)) =
        fun ψ : Ket d => ((‖ψ.vec p‖ ^ 2 * ‖ψ.vec q‖ ^ 2 : ℝ) : ℂ) := by
      funext ψ
      calc ψ.vec p * star (ψ.vec p) * ψ.vec q * star (ψ.vec q)
          = (ψ.vec p * star (ψ.vec p)) * (ψ.vec q * star (ψ.vec q)) := by ring
        _ = ((‖ψ.vec p‖ ^ 2 : ℝ) : ℂ) * ((‖ψ.vec q‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_star_self_eq_norm_sq, mul_star_self_eq_norm_sq]
        _ = ((‖ψ.vec p‖ ^ 2 * ‖ψ.vec q‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hf, integral_complex_ofReal]
  have hB_eq2 : ∫ ψ, ψ.vec q * star (ψ.vec q) * ψ.vec p * star (ψ.vec p) ∂μ = (B : ℂ) := by
    have hf : (fun ψ : Ket d => ψ.vec q * star (ψ.vec q) * ψ.vec p * star (ψ.vec p)) =
        fun ψ : Ket d => ((‖ψ.vec q‖ ^ 2 * ‖ψ.vec p‖ ^ 2 : ℝ) : ℂ) := by
      funext ψ
      calc ψ.vec q * star (ψ.vec q) * ψ.vec p * star (ψ.vec p)
          = (ψ.vec q * star (ψ.vec q)) * (ψ.vec p * star (ψ.vec p)) := by ring
        _ = ((‖ψ.vec q‖ ^ 2 : ℝ) : ℂ) * ((‖ψ.vec p‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_star_self_eq_norm_sq, mul_star_self_eq_norm_sq]
        _ = ((‖ψ.vec q‖ ^ 2 * ‖ψ.vec p‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hf, integral_complex_ofReal, hBqp]
  have hB_eq3 : ∫ ψ, ψ.vec p * star (ψ.vec q) * ψ.vec q * star (ψ.vec p) ∂μ = (B : ℂ) := by
    have hf : (fun ψ : Ket d => ψ.vec p * star (ψ.vec q) * ψ.vec q * star (ψ.vec p)) =
        fun ψ : Ket d => ψ.vec p * star (ψ.vec p) * ψ.vec q * star (ψ.vec q) := by
      funext ψ; ring
    rw [hf, hB_eq1]
  have hB_eq4 : ∫ ψ, ψ.vec q * star (ψ.vec p) * ψ.vec p * star (ψ.vec q) ∂μ = (B : ℂ) := by
    have hf : (fun ψ : Ket d => ψ.vec q * star (ψ.vec p) * ψ.vec p * star (ψ.vec q)) =
        fun ψ : Ket d => ψ.vec p * star (ψ.vec p) * ψ.vec q * star (ψ.vec q) := by
      funext ψ; ring
    rw [hf, hB_eq1]
  let idx : Bool → d := fun b => if b then p else q
  have hinv := integral_applyUnitary_eq hμ R (continuous_monomial4 p p p p)
  have hexpand : ∀ ψ : Ket d,
      (applyUnitary R ψ).vec p * star ((applyUnitary R ψ).vec p) *
        (applyUnitary R ψ).vec p * star ((applyUnitary R ψ).vec p) =
      (4 : ℂ)⁻¹ * ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, ∑ b₄ : Bool,
        ψ.vec (idx b₁) * star (ψ.vec (idx b₂)) * ψ.vec (idx b₃) * star (ψ.vec (idx b₄)) := by
    intro ψ
    rw [hRact ψ]
    have h4 : c * star c * c * star c = (4 : ℂ)⁻¹ := by
      rw [hc_star]
      calc c * c * c * c = (c * c) * (c * c) := by ring
        _ = (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ := by rw [hc_sq]
        _ = (4 : ℂ)⁻¹ := by norm_num
    simp only [Fintype.sum_bool, idx, ite_true, Bool.false_eq_true, ite_false,
      star_mul', star_add]
    trans ((c * star c * c * star c) *
      ((ψ.vec p + ψ.vec q) * (star (ψ.vec p) + star (ψ.vec q)) *
        (ψ.vec p + ψ.vec q) * (star (ψ.vec p) + star (ψ.vec q))))
    · ring
    · rw [h4]
      ring
  simp_rw [hexpand] at hinv
  rw [integral_const_mul, hA_eq] at hinv
  have hsum_int :
      ∫ ψ, (∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, ∑ b₄ : Bool,
        ψ.vec (idx b₁) * star (ψ.vec (idx b₂)) *
          ψ.vec (idx b₃) * star (ψ.vec (idx b₄))) ∂μ =
      ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, ∑ b₄ : Bool,
        ∫ ψ, ψ.vec (idx b₁) * star (ψ.vec (idx b₂)) *
          ψ.vec (idx b₃) * star (ψ.vec (idx b₄)) ∂μ := by
    rw [integral_finsetSum _ fun b₁ _ =>
      integrable_finsetSum _ fun b₂ _ =>
        integrable_finsetSum _ fun b₃ _ =>
          integrable_finsetSum _ fun b₄ _ => integrable_monomial4 _ _ _ _]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [integral_finsetSum _ fun b₂ _ =>
      integrable_finsetSum _ fun b₃ _ =>
        integrable_finsetSum _ fun b₄ _ => integrable_monomial4 _ _ _ _]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    rw [integral_finsetSum _ fun b₃ _ =>
      integrable_finsetSum _ fun b₄ _ => integrable_monomial4 _ _ _ _]
    refine Finset.sum_congr rfl fun b₃ _ => ?_
    rw [integral_finsetSum _ fun b₄ _ => integrable_monomial4 _ _ _ _]
  rw [hsum_int] at hinv
  have hsum_val :
      (∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, ∑ b₄ : Bool,
        ∫ ψ, ψ.vec (idx b₁) * star (ψ.vec (idx b₂)) * ψ.vec (idx b₃) * star (ψ.vec (idx b₄)) ∂μ) =
      (A : ℂ) + (A : ℂ) + 4 * (B : ℂ) := by
    simp only [Fintype.sum_bool, idx, ite_true, Bool.false_eq_true, ite_false]
    rw [hA_eq, hAq_eq, hB_eq1, hB_eq2, hB_eq3, hB_eq4]
    have z1 : ∫ ψ, ψ.vec p * star (ψ.vec p) * ψ.vec p * star (ψ.vec q) ∂μ = 0 :=
      integral_monomial4_eq_zero_of_unmatched hμ (fun h => hpq h.2) (fun h => hpq h.1)
    have z2 : ∫ ψ, ψ.vec p * star (ψ.vec p) * ψ.vec q * star (ψ.vec p) ∂μ = 0 :=
      integral_monomial4_eq_zero_of_unmatched hμ (fun h => hpq h.2.symm) (fun h => hpq h.2.symm)
    have z3 : ∫ ψ, ψ.vec p * star (ψ.vec q) * ψ.vec p * star (ψ.vec p) ∂μ = 0 :=
      integral_monomial4_eq_zero_of_unmatched hμ (fun h => hpq h.1) (fun h => hpq h.2)
    have z4 : ∫ ψ, ψ.vec p * star (ψ.vec q) * ψ.vec p * star (ψ.vec q) ∂μ = 0 :=
      integral_monomial4_eq_zero_of_unmatched hμ (fun h => hpq h.1) (fun h => hpq h.1)
    have z5 : ∫ ψ, ψ.vec p * star (ψ.vec q) * ψ.vec q * star (ψ.vec q) ∂μ = 0 :=
      integral_monomial4_eq_zero_of_unmatched hμ (fun h => hpq h.1) (fun h => hpq h.1)
    have z6 : ∫ ψ, ψ.vec q * star (ψ.vec p) * ψ.vec p * star (ψ.vec p) ∂μ = 0 :=
      integral_monomial4_eq_zero_of_unmatched hμ (fun h => hpq h.1.symm) (fun h => hpq h.1.symm)
    have z7 : ∫ ψ, ψ.vec q * star (ψ.vec p) * ψ.vec q * star (ψ.vec p) ∂μ = 0 :=
      integral_monomial4_eq_zero_of_unmatched hμ (fun h => hpq h.1.symm) (fun h => hpq h.1.symm)
    have z8 : ∫ ψ, ψ.vec q * star (ψ.vec p) * ψ.vec q * star (ψ.vec q) ∂μ = 0 :=
      integral_monomial4_eq_zero_of_unmatched hμ (fun h => hpq h.1.symm) (fun h => hpq h.2.symm)
    have z9 : ∫ ψ, ψ.vec q * star (ψ.vec q) * ψ.vec p * star (ψ.vec q) ∂μ = 0 :=
      integral_monomial4_eq_zero_of_unmatched hμ (fun h => hpq h.2) (fun h => hpq h.2)
    have z10 : ∫ ψ, ψ.vec q * star (ψ.vec q) * ψ.vec q * star (ψ.vec p) ∂μ = 0 :=
      integral_monomial4_eq_zero_of_unmatched hμ (fun h => hpq h.2.symm) (fun h => hpq h.1.symm)
    rw [z1, z2, z3, z4, z5, z6, z7, z8, z9, z10]
    ring
  rw [hsum_val] at hinv
  have hre := congrArg Complex.re hinv
  have hinv_re : ((4 : ℂ)⁻¹ * ((A : ℂ) + (A : ℂ) + 4 * (B : ℂ))).re = (A + A + 4 * B) / 4 := by
    have hcast : (4 : ℂ)⁻¹ * ((A : ℂ) + (A : ℂ) + 4 * (B : ℂ)) =
        (((A + A + 4 * B) / 4 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.ofReal_re]
  rw [hinv_re, Complex.ofReal_re] at hre
  linarith

private theorem purity_traceRight_pure_eq {a b : Type*}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : Ket (a × b)) :
    (MState.pure ψ).traceRight.purity =
      (∑ i₁ : a, ∑ i₂ : a, ∑ j₁ : b, ∑ j₂ : b,
        ψ.vec (i₁, j₁) * star (ψ.vec (i₂, j₁)) *
          ψ.vec (i₂, j₂) * star (ψ.vec (i₁, j₂))).re := by
  rw [MState.purity, HermitianMat.inner_eq_re_trace]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  refine Finset.sum_congr rfl fun i₂ _ => ?_
  change (∑ j₁ : b, ψ.vec (i₁, j₁) * star (ψ.vec (i₂, j₁))) *
      (∑ j₂ : b, ψ.vec (i₂, j₂) * star (ψ.vec (i₁, j₂))) =
    ∑ j₁ : b, ∑ j₂ : b,
      ψ.vec (i₁, j₁) * star (ψ.vec (i₂, j₁)) * ψ.vec (i₂, j₂) * star (ψ.vec (i₁, j₂))
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₂ _ => ?_
  ring

private theorem purity_traceRight_eq_one_of_subsingleton_left {a b : Type*}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Subsingleton a]
    (ψ : Ket (a × b)) :
    (MState.pure ψ).traceRight.purity = 1 := by
  obtain ⟨a₀⟩ := (MState.pure ψ).traceRight.nonempty
  rw [MState.purity, HermitianMat.inner_eq_re_trace]
  have htr := (MState.pure ψ).traceRight.tr'
  rw [Fintype.sum_subsingleton _ a₀] at htr
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Fintype.sum_subsingleton _ a₀, Fintype.sum_subsingleton _ a₀]
  change ((MState.pure ψ).traceRight.m a₀ a₀ * (MState.pure ψ).traceRight.m a₀ a₀).re = 1
  rw [htr, mul_one, Complex.one_re]

private theorem purity_traceRight_eq_one_of_subsingleton_right {a b : Type*}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Subsingleton b]
    (ψ : Ket (a × b)) :
    (MState.pure ψ).traceRight.purity = 1 := by
  obtain ⟨b₀⟩ : Nonempty b := by
    obtain ⟨p⟩ := (MState.pure ψ).nonempty
    exact ⟨p.2⟩
  refine (MState.pure_iff_purity_one _).mp ?_
  refine ⟨⟨fun i => ψ.vec (i, b₀), ?_⟩, ?_⟩
  · have hnorm := ψ.normalized'
    rw [Fintype.sum_prod_type] at hnorm
    simpa only [Fintype.sum_subsingleton _ b₀] using hnorm
  · apply MState.ext_m
    ext i j
    change ∑ k : b, ψ.vec (i, k) * star (ψ.vec (j, k)) = ψ.vec (i, b₀) * star (ψ.vec (j, b₀))
    rw [Fintype.sum_subsingleton _ b₀]

private theorem continuous_matrix_entry {d : Type*} (i j : d) :
    Continuous (fun A : Matrix d d ℂ => A i j) :=
  (continuous_apply j).comp (continuous_apply i)

private theorem exists_unitary_invariant_prob (d : Type*)
    [Fintype d] [DecidableEq d] [Nonempty d] :
    ∃ μ : Measure (Ket d), IsProbabilityMeasure μ ∧ IsUnitaryInvariant μ := by
  let : MeasurableSpace (Matrix.unitaryGroup d ℂ) := borel (Matrix.unitaryGroup d ℂ)
  have : BorelSpace (Matrix.unitaryGroup d ℂ) := ⟨rfl⟩
  have hS_closed : IsClosed (Matrix.unitaryGroup d ℂ : Set (Matrix d d ℂ)) := by
    have heq : (Matrix.unitaryGroup d ℂ : Set (Matrix d d ℂ)) =
        (fun A : Matrix d d ℂ => A * Aᴴ) ⁻¹' {1} := by
      ext A
      simp [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    rw [heq]
    have hcont : Continuous (fun A : Matrix d d ℂ => A * Aᴴ) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      change Continuous fun A : Matrix d d ℂ => ∑ k : d, A i k * star (A j k)
      exact continuous_finsetSum _ fun k _ =>
        (continuous_matrix_entry i k).mul (continuous_star.comp (continuous_matrix_entry j k))
    exact isClosed_singleton.preimage hcont
  have hS_sub : (Matrix.unitaryGroup d ℂ : Set (Matrix d d ℂ)) ⊆
      Set.univ.pi fun _ : d => Set.univ.pi fun _ : d => Metric.closedBall (0 : ℂ) 1 := by
    intro A hA i _ j _
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hAA : A * Aᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp hA)
    have hdiag : (A * Aᴴ) i i = 1 := by rw [hAA, Matrix.one_apply_eq]
    have hsum : (∑ k : d, ((‖A i k‖ ^ 2 : ℝ) : ℂ)) = 1 := by
      rw [← hdiag]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact (mul_star_self_eq_norm_sq (A i k)).symm
    have hre := congrArg Complex.re hsum
    simp only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] at hre
    have hsq : ‖A i j‖ ^ 2 ≤ 1 := by
      calc ‖A i j‖ ^ 2
          ≤ ∑ k : d, ‖A i k‖ ^ 2 :=
            Finset.single_le_sum (fun k _ => sq_nonneg ‖A i k‖) (Finset.mem_univ j)
        _ = 1 := hre
    nlinarith [norm_nonneg (A i j)]
  have hbox_compact : IsCompact
      (Set.univ.pi fun _ : d => Set.univ.pi fun _ : d => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  have : CompactSpace (Matrix.unitaryGroup d ℂ) :=
    isCompact_iff_compactSpace.mp (hbox_compact.of_isClosed_subset hS_closed hS_sub)
  have : ContinuousMul (Matrix.unitaryGroup d ℂ) := by
    refine ⟨continuous_induced_rng.mpr ?_⟩
    refine continuous_pi fun i => continuous_pi fun j => ?_
    change Continuous fun p : Matrix.unitaryGroup d ℂ × Matrix.unitaryGroup d ℂ =>
      ∑ k : d, p.1.val i k * p.2.val k j
    exact continuous_finsetSum _ fun k _ =>
      ((continuous_matrix_entry i k).comp (continuous_subtypeVal.comp continuous_fst)).mul
        ((continuous_matrix_entry k j).comp (continuous_subtypeVal.comp continuous_snd))
  have : ContinuousInv (Matrix.unitaryGroup d ℂ) := by
    refine ⟨continuous_induced_rng.mpr ?_⟩
    refine continuous_pi fun i => continuous_pi fun j => ?_
    change Continuous fun U : Matrix.unitaryGroup d ℂ => star (U.val j i)
    exact continuous_star.comp ((continuous_matrix_entry j i).comp continuous_subtypeVal)
  have : IsTopologicalGroup (Matrix.unitaryGroup d ℂ) := {}
  let μG : Measure (Matrix.unitaryGroup d ℂ) :=
    Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup d ℂ))
  have : IsProbabilityMeasure μG :=
    ⟨by simpa [μG] using Measure.haarMeasure_self (G := Matrix.unitaryGroup d ℂ) (K₀ := ⊤)⟩
  have : Measure.IsMulLeftInvariant μG := by
    dsimp [μG]
    infer_instance
  obtain ⟨x₀⟩ := ‹Nonempty d›
  let ψ₀ : Ket d := Ket.basis x₀
  let φ : Matrix.unitaryGroup d ℂ → Ket d := fun U => applyUnitary U ψ₀
  have hφ_cont : Continuous φ := by
    rw [continuous_induced_rng]
    refine continuous_pi fun i => ?_
    change Continuous fun U : Matrix.unitaryGroup d ℂ => ∑ k : d, U.val i k * ψ₀.vec k
    exact continuous_finsetSum _ fun k _ =>
      ((continuous_matrix_entry i k).comp continuous_subtypeVal).mul continuous_const
  refine ⟨μG.map φ,
    (Measure.isProbabilityMeasure_map_iff hφ_cont.measurable.aemeasurable).mpr inferInstance, ?_⟩
  intro V
  rw [Measure.map_map (continuous_applyUnitary V).measurable hφ_cont.measurable]
  have hcomp : applyUnitary V ∘ φ = φ ∘ (V * ·) := by
    funext U
    exact applyUnitary_mul V U ψ₀
  rw [hcomp, ← Measure.map_map hφ_cont.measurable (continuous_const_mul V).measurable,
    map_mul_left_eq_self μG V]

private theorem haar_bipartite_monomial_re_eq {a b : Type*}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {μ : Measure (Ket (a × b))} [IsProbabilityMeasure μ]
    (hμ : IsUnitaryInvariant μ) {p₀ q₀ : a × b} (hpq₀ : p₀ ≠ q₀)
    (i₁ i₂ : a) (j₁ j₂ : b) :
    (∫ ψ, ψ.vec (i₁, j₁) * star (ψ.vec (i₂, j₁)) *
      ψ.vec (i₂, j₂) * star (ψ.vec (i₁, j₂)) ∂μ).re =
    (if i₁ = i₂ then ∫ ψ, ‖ψ.vec p₀‖ ^ 2 * ‖ψ.vec q₀‖ ^ 2 ∂μ else 0) +
      (if j₁ = j₂ then ∫ ψ, ‖ψ.vec p₀‖ ^ 2 * ‖ψ.vec q₀‖ ^ 2 ∂μ else 0) := by
  let B : ℝ := ∫ ψ, ‖ψ.vec p₀‖ ^ 2 * ‖ψ.vec q₀‖ ^ 2 ∂μ
  have hA_val : ∀ x : a × b, ∫ ψ, ‖ψ.vec x‖ ^ 4 ∂μ = 2 * B := fun x => by
    rw [integral_norm_pow_four_eq hμ x p₀]
    exact integral_norm_pow_four_eq_two_mul hμ hpq₀
  have hB_val : ∀ x y : a × b, x ≠ y → ∫ ψ, ‖ψ.vec x‖ ^ 2 * ‖ψ.vec y‖ ^ 2 ∂μ = B :=
    fun x y hxy => integral_norm_sq_mul_eq hμ hxy hpq₀
  by_cases hi : i₁ = i₂
  · subst hi
    by_cases hj : j₁ = j₂
    · subst hj
      have hf : (fun ψ : Ket (a × b) =>
          ψ.vec (i₁, j₁) * star (ψ.vec (i₁, j₁)) *
            ψ.vec (i₁, j₁) * star (ψ.vec (i₁, j₁))) =
          fun ψ : Ket (a × b) => ((‖ψ.vec (i₁, j₁)‖ ^ 4 : ℝ) : ℂ) := by
        funext ψ
        calc ψ.vec (i₁, j₁) * star (ψ.vec (i₁, j₁)) *
                ψ.vec (i₁, j₁) * star (ψ.vec (i₁, j₁))
            = (ψ.vec (i₁, j₁) * star (ψ.vec (i₁, j₁))) *
                (ψ.vec (i₁, j₁) * star (ψ.vec (i₁, j₁))) := by ring
          _ = ((‖ψ.vec (i₁, j₁)‖ ^ 2 : ℝ) : ℂ) * ((‖ψ.vec (i₁, j₁)‖ ^ 2 : ℝ) : ℂ) := by
              rw [mul_star_self_eq_norm_sq]
          _ = ((‖ψ.vec (i₁, j₁)‖ ^ 4 : ℝ) : ℂ) := by push_cast; ring
      rw [hf, integral_complex_ofReal, Complex.ofReal_re, hA_val (i₁, j₁)]
      simp [B, two_mul]
    · have hne : (i₁, j₁) ≠ (i₁, j₂) := fun h => hj (congrArg Prod.snd h)
      have hf : (fun ψ : Ket (a × b) =>
          ψ.vec (i₁, j₁) * star (ψ.vec (i₁, j₁)) *
            ψ.vec (i₁, j₂) * star (ψ.vec (i₁, j₂))) =
          fun ψ : Ket (a × b) =>
            ((‖ψ.vec (i₁, j₁)‖ ^ 2 * ‖ψ.vec (i₁, j₂)‖ ^ 2 : ℝ) : ℂ) := by
        funext ψ
        calc ψ.vec (i₁, j₁) * star (ψ.vec (i₁, j₁)) *
                ψ.vec (i₁, j₂) * star (ψ.vec (i₁, j₂))
            = (ψ.vec (i₁, j₁) * star (ψ.vec (i₁, j₁))) *
                (ψ.vec (i₁, j₂) * star (ψ.vec (i₁, j₂))) := by ring
          _ = ((‖ψ.vec (i₁, j₁)‖ ^ 2 : ℝ) : ℂ) * ((‖ψ.vec (i₁, j₂)‖ ^ 2 : ℝ) : ℂ) := by
              rw [mul_star_self_eq_norm_sq, mul_star_self_eq_norm_sq]
          _ = ((‖ψ.vec (i₁, j₁)‖ ^ 2 * ‖ψ.vec (i₁, j₂)‖ ^ 2 : ℝ) : ℂ) := by
              push_cast; rfl
      rw [hf, integral_complex_ofReal, Complex.ofReal_re, hB_val (i₁, j₁) (i₁, j₂) hne]
      simp [B, hj]
  · by_cases hj : j₁ = j₂
    · subst hj
      have hne : (i₁, j₁) ≠ (i₂, j₁) := fun h => hi (congrArg Prod.fst h)
      have hf : (fun ψ : Ket (a × b) =>
          ψ.vec (i₁, j₁) * star (ψ.vec (i₂, j₁)) *
            ψ.vec (i₂, j₁) * star (ψ.vec (i₁, j₁))) =
          fun ψ : Ket (a × b) =>
            ((‖ψ.vec (i₁, j₁)‖ ^ 2 * ‖ψ.vec (i₂, j₁)‖ ^ 2 : ℝ) : ℂ) := by
        funext ψ
        calc ψ.vec (i₁, j₁) * star (ψ.vec (i₂, j₁)) *
                ψ.vec (i₂, j₁) * star (ψ.vec (i₁, j₁))
            = (ψ.vec (i₁, j₁) * star (ψ.vec (i₁, j₁))) *
                (ψ.vec (i₂, j₁) * star (ψ.vec (i₂, j₁))) := by ring
          _ = ((‖ψ.vec (i₁, j₁)‖ ^ 2 : ℝ) : ℂ) * ((‖ψ.vec (i₂, j₁)‖ ^ 2 : ℝ) : ℂ) := by
              rw [mul_star_self_eq_norm_sq, mul_star_self_eq_norm_sq]
          _ = ((‖ψ.vec (i₁, j₁)‖ ^ 2 * ‖ψ.vec (i₂, j₁)‖ ^ 2 : ℝ) : ℂ) := by
              push_cast; rfl
      rw [hf, integral_complex_ofReal, Complex.ofReal_re, hB_val (i₁, j₁) (i₂, j₁) hne]
      simp [B, hi]
    · have hz : ∫ ψ, ψ.vec (i₁, j₁) * star (ψ.vec (i₂, j₁)) *
          ψ.vec (i₂, j₂) * star (ψ.vec (i₁, j₂)) ∂μ = 0 :=
        integral_monomial4_eq_zero_of_unmatched hμ
          (fun h => hi (congrArg Prod.fst h.1))
          (fun h => hj (congrArg Prod.snd h.1))
      rw [hz, Complex.zero_re]
      simp [hi, hj]

private theorem haar_average_purity_nontrivial_eq {a b : Type*}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b]
    (μ : Measure (Ket (a × b))) [IsProbabilityMeasure μ]
    (hμ : IsUnitaryInvariant μ) {p₀ q₀ : a × b} (hpq₀ : p₀ ≠ q₀) :
    ∫ ψ, (MState.pure ψ).traceRight.purity ∂μ =
      ((Fintype.card a : ℝ) + (Fintype.card b : ℝ)) /
        ((Fintype.card a : ℝ) * (Fintype.card b : ℝ) + 1) := by
  let B : ℝ := ∫ ψ, ‖ψ.vec p₀‖ ^ 2 * ‖ψ.vec q₀‖ ^ 2 ∂μ
  have hA_val : ∀ x : a × b, ∫ ψ, ‖ψ.vec x‖ ^ 4 ∂μ = 2 * B := fun x => by
    rw [integral_norm_pow_four_eq hμ x p₀]
    exact integral_norm_pow_four_eq_two_mul hμ hpq₀
  have hB_val : ∀ x y : a × b, x ≠ y → ∫ ψ, ‖ψ.vec x‖ ^ 2 * ‖ψ.vec y‖ ^ 2 ∂μ = B :=
    fun x y hxy => integral_norm_sq_mul_eq hμ hxy hpq₀
  have hpair : ∀ x y : a × b,
      ∫ ψ, ‖ψ.vec x‖ ^ 2 * ‖ψ.vec y‖ ^ 2 ∂μ = (if x = y then B else 0) + B := fun x y => by
    by_cases hxy : x = y
    · subst hxy
      have h4 : (fun ψ : Ket (a × b) => ‖ψ.vec x‖ ^ 2 * ‖ψ.vec x‖ ^ 2) =
          fun ψ : Ket (a × b) => ‖ψ.vec x‖ ^ 4 := by funext ψ; ring
      rw [h4, hA_val x]
      simp [two_mul]
    · simp [hxy, hB_val x y hxy]
  have hnorm_pt : ∀ ψ : Ket (a × b),
      (1 : ℝ) = ∑ x : a × b, ∑ y : a × b, ‖ψ.vec x‖ ^ 2 * ‖ψ.vec y‖ ^ 2 := fun ψ => by
    have h1 := ψ.normalized'
    calc (1 : ℝ) = (∑ x : a × b, ‖ψ.vec x‖ ^ 2) * (∑ y : a × b, ‖ψ.vec y‖ ^ 2) := by
            rw [h1, mul_one]
      _ = ∑ x : a × b, ∑ y : a × b, ‖ψ.vec x‖ ^ 2 * ‖ψ.vec y‖ ^ 2 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
  have hnorm_eq : (1 : ℝ) =
      ((Fintype.card a : ℝ) * (Fintype.card b : ℝ)) *
        ((Fintype.card a : ℝ) * (Fintype.card b : ℝ) + 1) * B := by
    have hinner : ∀ x : a × b,
        (∫ ψ, ∑ y : a × b, ‖ψ.vec x‖ ^ 2 * ‖ψ.vec y‖ ^ 2 ∂μ) =
        B + (Fintype.card (a × b) : ℝ) * B := fun x => by
      rw [integral_finsetSum _ fun y _ => integrable_norm_sq_mul x y]
      simp_rw [hpair x]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
    calc (1 : ℝ)
        = ∫ _ : Ket (a × b), (1 : ℝ) ∂μ := by
            rw [integral_const, probReal_univ, one_smul]
      _ = ∫ ψ : Ket (a × b), ∑ x : a × b, ∑ y : a × b, ‖ψ.vec x‖ ^ 2 * ‖ψ.vec y‖ ^ 2 ∂μ := by
            rw [show (fun _ : Ket (a × b) => (1 : ℝ)) =
              fun ψ => ∑ x : a × b, ∑ y : a × b, ‖ψ.vec x‖ ^ 2 * ‖ψ.vec y‖ ^ 2
              from funext hnorm_pt]
      _ = ∑ x : a × b, ∫ ψ : Ket (a × b), ∑ y : a × b, ‖ψ.vec x‖ ^ 2 * ‖ψ.vec y‖ ^ 2 ∂μ :=
            integral_finsetSum _ fun x _ =>
              integrable_finsetSum _ fun y _ => integrable_norm_sq_mul x y
      _ = ∑ _x : a × b, (B + (Fintype.card (a × b) : ℝ) * B) := by
            simp_rw [hinner]
      _ = ((Fintype.card a : ℝ) * (Fintype.card b : ℝ)) *
            ((Fintype.card a : ℝ) * (Fintype.card b : ℝ) + 1) * B := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
              Nat.cast_mul]
            ring
  have hterm_re : ∀ (i₁ i₂ : a) (j₁ j₂ : b),
      (∫ ψ, ψ.vec (i₁, j₁) * star (ψ.vec (i₂, j₁)) *
        ψ.vec (i₂, j₂) * star (ψ.vec (i₁, j₂)) ∂μ).re =
      (if i₁ = i₂ then B else 0) + (if j₁ = j₂ then B else 0) :=
    fun i₁ i₂ j₁ j₂ => haar_bipartite_monomial_re_eq hμ hpq₀ i₁ i₂ j₁ j₂
  have hint_sum : Integrable
      (fun ψ : Ket (a × b) =>
        ∑ i₁ : a, ∑ i₂ : a, ∑ j₁ : b, ∑ j₂ : b,
          ψ.vec (i₁, j₁) * star (ψ.vec (i₂, j₁)) *
            ψ.vec (i₂, j₂) * star (ψ.vec (i₁, j₂))) μ :=
    integrable_finsetSum _ fun i₁ _ =>
      integrable_finsetSum _ fun i₂ _ =>
        integrable_finsetSum _ fun j₁ _ =>
          integrable_finsetSum _ fun j₂ _ => integrable_monomial4 _ _ _ _
  have hpurity_int :
      ∫ ψ, (MState.pure ψ).traceRight.purity ∂μ =
        (Fintype.card a : ℝ) * (Fintype.card b : ℝ) *
          ((Fintype.card a : ℝ) + (Fintype.card b : ℝ)) * B := by
    simp_rw [purity_traceRight_pure_eq]
    have hre_comm := Complex.reCLM.integral_comp_comm hint_sum
    change ∫ ψ, Complex.reCLM (∑ i₁ : a, ∑ i₂ : a, ∑ j₁ : b, ∑ j₂ : b,
      ψ.vec (i₁, j₁) * star (ψ.vec (i₂, j₁)) *
        ψ.vec (i₂, j₂) * star (ψ.vec (i₁, j₂))) ∂μ = _
    rw [hre_comm]
    change (∫ ψ, ∑ i₁ : a, ∑ i₂ : a, ∑ j₁ : b, ∑ j₂ : b,
      ψ.vec (i₁, j₁) * star (ψ.vec (i₂, j₁)) *
        ψ.vec (i₂, j₂) * star (ψ.vec (i₁, j₂)) ∂μ).re = _
    rw [integral_finsetSum _ fun i₁ _ =>
      integrable_finsetSum _ fun i₂ _ =>
        integrable_finsetSum _ fun j₁ _ =>
          integrable_finsetSum _ fun j₂ _ => integrable_monomial4 _ _ _ _]
    simp only [Complex.re_sum]
    have hstep : ∀ i₁ : a,
        (∫ ψ, ∑ i₂ : a, ∑ j₁ : b, ∑ j₂ : b,
          ψ.vec (i₁, j₁) * star (ψ.vec (i₂, j₁)) *
            ψ.vec (i₂, j₂) * star (ψ.vec (i₁, j₂)) ∂μ).re =
        (Fintype.card b : ℝ) * ((Fintype.card a : ℝ) + (Fintype.card b : ℝ)) * B := by
      intro i₁
      rw [integral_finsetSum _ fun i₂ _ =>
        integrable_finsetSum _ fun j₁ _ =>
          integrable_finsetSum _ fun j₂ _ => integrable_monomial4 _ _ _ _]
      simp only [Complex.re_sum]
      have hstep2 : ∀ i₂ : a,
          (∫ ψ, ∑ j₁ : b, ∑ j₂ : b,
            ψ.vec (i₁, j₁) * star (ψ.vec (i₂, j₁)) *
              ψ.vec (i₂, j₂) * star (ψ.vec (i₁, j₂)) ∂μ).re =
          (Fintype.card b : ℝ) * (Fintype.card b : ℝ) * (if i₁ = i₂ then B else 0) +
            (Fintype.card b : ℝ) * B := by
        intro i₂
        rw [integral_finsetSum _ fun j₁ _ =>
          integrable_finsetSum _ fun j₂ _ => integrable_monomial4 _ _ _ _]
        simp only [Complex.re_sum]
        have hstep3 : ∀ j₁ : b,
            (∫ ψ, ∑ j₂ : b,
              ψ.vec (i₁, j₁) * star (ψ.vec (i₂, j₁)) *
                ψ.vec (i₂, j₂) * star (ψ.vec (i₁, j₂)) ∂μ).re =
            (Fintype.card b : ℝ) * (if i₁ = i₂ then B else 0) + B := by
          intro j₁
          rw [integral_finsetSum _ fun j₂ _ => integrable_monomial4 _ _ _ _]
          simp only [Complex.re_sum]
          simp_rw [hterm_re i₁ i₂ j₁]
          rw [Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
        simp_rw [hstep3]
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      simp_rw [hstep2]
      rw [Finset.sum_add_distrib]
      simp only [← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    simp_rw [hstep]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hpurity_int]
  have hm_pos : (0 : ℝ) < (Fintype.card a : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn_pos : (0 : ℝ) < (Fintype.card b : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hden_ne : (Fintype.card a : ℝ) * (Fintype.card b : ℝ) + 1 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (mul_pos hm_pos hn_pos).le zero_lt_one).ne'
  rw [eq_div_iff hden_ne]
  calc (Fintype.card a : ℝ) * (Fintype.card b : ℝ) *
        ((Fintype.card a : ℝ) + (Fintype.card b : ℝ)) * B *
        ((Fintype.card a : ℝ) * (Fintype.card b : ℝ) + 1)
      = ((Fintype.card a : ℝ) + (Fintype.card b : ℝ)) *
          (((Fintype.card a : ℝ) * (Fintype.card b : ℝ)) *
            ((Fintype.card a : ℝ) * (Fintype.card b : ℝ) + 1) * B) := by ring
    _ = ((Fintype.card a : ℝ) + (Fintype.card b : ℝ)) * 1 := by rw [← hnorm_eq]
    _ = (Fintype.card a : ℝ) + (Fintype.card b : ℝ) := mul_one _

theorem haar_average_purity_eq {a b : Type*}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (μ : Measure (Ket (a × b))) [IsProbabilityMeasure μ]
    (hμ : IsUnitaryInvariant μ) :
    ∫ ψ, (MState.pure ψ).traceRight.purity ∂μ =
      ((Fintype.card a : ℝ) + (Fintype.card b : ℝ)) /
        ((Fintype.card a : ℝ) * (Fintype.card b : ℝ) + 1) := by
  have hne_ket : Nonempty (Ket (a × b)) := by
    by_contra h
    have : IsEmpty (Ket (a × b)) := not_nonempty_iff.mp h
    have h1 : μ Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr ‹IsEmpty (Ket (a × b))›, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨ψ_wit⟩ := hne_ket
  have hne_ab : Nonempty (a × b) := (MState.pure ψ_wit).nonempty
  obtain ⟨⟨a₀, b₀⟩⟩ := hne_ab
  have : Nonempty a := ⟨a₀⟩
  have : Nonempty b := ⟨b₀⟩
  by_cases hsub : Subsingleton (a × b)
  · have hsub_a : Subsingleton a := ⟨fun x y => congrArg Prod.fst (hsub.elim (x, b₀) (y, b₀))⟩
    have hsub_b : Subsingleton b := ⟨fun x y => congrArg Prod.snd (hsub.elim (a₀, x) (a₀, y))⟩
    have hca : Fintype.card a = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨a₀, fun x => hsub_a.elim x a₀⟩
    have hcb : Fintype.card b = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨b₀, fun x => hsub_b.elim x b₀⟩
    have hpt : ∀ ψ : Ket (a × b), (MState.pure ψ).traceRight.purity = 1 :=
      @purity_traceRight_eq_one_of_subsingleton_left _ _ _ _ _ _ hsub_a
    simp_rw [hpt]
    rw [integral_const, probReal_univ, one_smul, hca, hcb]
    norm_num
  · have hnt : Nontrivial (a × b) := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨p₀, q₀, hpq₀⟩ := hnt.exists_pair_ne
    exact haar_average_purity_nontrivial_eq μ hμ hpq₀

theorem haar_purity_exists_measure_and_witnesses :
    (∀ (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
        [Nonempty a] [Nonempty b],
      ∃ μ : Measure (Ket (a × b)),
        IsProbabilityMeasure μ ∧ IsUnitaryInvariant μ) ∧
    (∀ (n : ℕ) (μ : Measure (Ket (Fin 1 × Fin n))) [IsProbabilityMeasure μ],
      ∫ ψ, (MState.pure ψ).traceRight.purity ∂μ = 1) ∧
    (∀ (m : ℕ) (μ : Measure (Ket (Fin m × Fin 1))) [IsProbabilityMeasure μ],
      ∫ ψ, (MState.pure ψ).traceRight.purity ∂μ = 1) ∧
    (∃ μ : Measure (Ket (Fin 2 × Fin 2)),
      IsProbabilityMeasure μ ∧ IsUnitaryInvariant μ ∧
      ∫ ψ, (MState.pure ψ).traceRight.purity ∂μ = 4 / 5 ∧
      ∫ ψ, (MState.pure ψ).traceRight.purity ∂μ < 1) ∧
    (∃ μ : Measure (Ket (Fin 2 × Fin 4)),
      IsProbabilityMeasure μ ∧ IsUnitaryInvariant μ ∧
      ∫ ψ, (MState.pure ψ).traceRight.purity ∂μ = 2 / 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b _ _ _ _ _ _
    exact exists_unitary_invariant_prob (a × b)
  · intro n μ _
    simp_rw [purity_traceRight_eq_one_of_subsingleton_left]
    rw [integral_const, probReal_univ, one_smul]
  · intro m μ _
    simp_rw [purity_traceRight_eq_one_of_subsingleton_right]
    rw [integral_const, probReal_univ, one_smul]
  · obtain ⟨μ, hprob, hinv⟩ := exists_unitary_invariant_prob (Fin 2 × Fin 2)
    have hval : ∫ ψ, (MState.pure ψ).traceRight.purity ∂μ = 4 / 5 := by
      have h := haar_average_purity_eq μ hinv
      simp only [Fintype.card_fin] at h
      norm_num at h
      exact h
    exact ⟨μ, hprob, hinv, hval, by rw [hval]; norm_num⟩
  · obtain ⟨μ, hprob, hinv⟩ := exists_unitary_invariant_prob (Fin 2 × Fin 4)
    have hval : ∫ ψ, (MState.pure ψ).traceRight.purity ∂μ = 2 / 3 := by
      have h := haar_average_purity_eq μ hinv
      simp only [Fintype.card_fin] at h
      norm_num at h
      exact h
    exact ⟨μ, hprob, hinv, hval⟩

theorem haar_average_purity_eq_same_univ.{u} {a b : Type u}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (μ : Measure (Ket (a × b))) [IsProbabilityMeasure μ]
    (hμ : IsUnitaryInvariant μ) :
    ∫ ψ, (MState.pure ψ).traceRight.purity ∂μ =
      ((Fintype.card a : ℝ) + (Fintype.card b : ℝ)) /
        ((Fintype.card a : ℝ) * (Fintype.card b : ℝ) + 1) :=
  haar_average_purity_eq μ hμ

assert_no_sorry haar_average_purity_eq
assert_no_sorry haar_average_purity_eq_same_univ
assert_no_sorry haar_purity_exists_measure_and_witnesses
assert_pure_kernel haar_average_purity_eq
assert_pure_kernel haar_average_purity_eq_same_univ
assert_pure_kernel haar_purity_exists_measure_and_witnesses
assert_statement_coupled haar_average_purity_eq
  [IsUnitaryInvariant, applyUnitary, MState.pure, MState.traceRight, MState.purity]
assert_statement_coupled haar_average_purity_eq_same_univ
  [IsUnitaryInvariant, applyUnitary, MState.pure, MState.traceRight, MState.purity]
assert_statement_coupled haar_purity_exists_measure_and_witnesses
  [IsUnitaryInvariant, applyUnitary, MState.pure, MState.traceRight, MState.purity]

end PhysProof.HaarRandomStatePurity
