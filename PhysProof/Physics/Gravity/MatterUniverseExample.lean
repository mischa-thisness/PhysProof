import PhysProof.Physics.Gravity.StrengthOfGravityFromEntropy
import PhysProof.Physics.Gravity.SameFactorExamples

/-! A Dust Universe Obeys the Heat Rule — The flat expanding universe filled with dust of density 6ħη/(πτ⁶) meets every assumption of the weighing result, for all ħ, η > 0, so they can hold together. -/

noncomputable section

open Set Matrix PhysProof.CoordinateCurvature PhysProof.EinsteinFromClausius
  PhysProof.Gravity.SameFactorForMatter PhysProof.Gravity.SameFactorExamples
  PhysProof.Gravity.StrengthOfGravityFromEntropy
open scoped ContDiff

namespace PhysProof.Gravity.MatterUniverseExample

def later : Set Coordinates := {x | 0 < x 0}

def cosmos (x : Coordinates) : Matrix (Fin 4) (Fin 4) ℝ := x 0 ^ 4 • eta

def restFlow (x : Coordinates) : Coordinates := Pi.single 0 ((x 0 ^ 2)⁻¹)

def dustDensity (ħ η : ℝ) (x : Coordinates) : ℝ := 6 * ħ * η / (Real.pi * x 0 ^ 6)

def dustSource (ħ η : ℝ) (x : Coordinates) : Matrix (Fin 4) (Fin 4) ℝ :=
  dustDensity ħ η x • vecMulVec (cosmos x *ᵥ restFlow x) (cosmos x *ᵥ restFlow x)

theorem isOpen_later : IsOpen later := isOpen_lt continuous_const (continuous_apply 0)

theorem isPreconnected_later : IsPreconnected later := by
  refine Convex.isPreconnected fun x hx y hy a b ha hb hab => ?_
  change 0 < a * x 0 + b * y 0
  have hx' : 0 < x 0 := hx
  have hy' : 0 < y 0 := hy
  rcases ha.eq_or_lt with h | h
  · obtain rfl : b = 1 := by linarith
    rw [← h]
    linarith
  · have h1 : 0 ≤ b * y 0 := by positivity
    have h2 : 0 < a * x 0 := by positivity
    linarith

theorem eta_mul_eta : eta * eta = 1 := by
  rw [eta, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

theorem cosmos_inv {x : Coordinates} (hx : 0 < x 0) :
    (cosmos x)⁻¹ = (x 0 ^ 4)⁻¹ • eta := by
  have h : x 0 ≠ 0 := ne_of_gt hx
  refine Matrix.inv_eq_right_inv ?_
  rw [cosmos, Matrix.smul_mul, Matrix.mul_smul, smul_smul, eta_mul_eta, mul_inv_cancel₀, one_smul]
  positivity

theorem pd_comp_time {f : ℝ → ℝ} {f' : ℝ} {x : Coordinates} (h : HasDerivAt f f' (x 0))
    (d : Fin 4) : pd d (fun y : Coordinates => f (y 0)) x = if d = 0 then f' else 0 := by
  have h1 : HasFDerivAt (fun y : Coordinates => f (y 0)) _ x :=
    h.comp_hasFDerivAt x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt
  rw [pd, h1.fderiv]
  by_cases hd : d = 0
  · subst hd
    simp
  · simp [hd]

theorem pd_cosmos (a b d : Fin 4) (x : Coordinates) :
    pd d (fun y => cosmos y a b) x = if d = 0 then 4 * x 0 ^ 3 * eta a b else 0 := by
  have h : HasDerivAt (fun t : ℝ => t ^ 4 * eta a b) (4 * x 0 ^ 3 * eta a b) (x 0) := by
    simpa using (hasDerivAt_pow 4 (x 0)).mul_const (eta a b)
  exact pd_comp_time h d

theorem christoffel_cosmos {x : Coordinates} (hx : 0 < x 0) (a b c : Fin 4) :
    christoffel cosmos a b c x = 2 * symbols a b c * (x 0)⁻¹ := by
  have h : x 0 ≠ 0 := ne_of_gt hx
  simp only [christoffel, pd_cosmos, cosmos_inv hx, Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [eta, symbols] <;> field_simp <;> norm_num

theorem pd_christoffel_cosmos {x : Coordinates} (hx : 0 < x 0) (a b c d : Fin 4) :
    pd d (christoffel cosmos a b c) x =
      if d = 0 then -(2 * symbols a b c) * (x 0 ^ 2)⁻¹ else 0 := by
  rw [pd_congr isOpen_later (fun y hy => christoffel_cosmos hy a b c) hx d]
  have h := (hasDerivAt_inv (ne_of_gt hx : x 0 ≠ 0)).const_mul (2 * symbols a b c)
  rw [pd_comp_time h d]
  split_ifs <;> ring

theorem ricci_cosmos {x : Coordinates} (hx : 0 < x 0) :
    ricciMatrix cosmos x = (6 * (x 0 ^ 2)⁻¹) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  have h : x 0 ≠ 0 := ne_of_gt hx
  ext b d
  simp only [ricciMatrix, Matrix.of_apply, ricci, riemann, christoffel_cosmos hx,
    pd_christoffel_cosmos hx, Fin.sum_univ_four]
  fin_cases b <;> fin_cases d <;> simp [symbols] <;> field_simp <;> norm_num

theorem isMetricOn_cosmos : IsMetricOn cosmos later where
  isOpen := isOpen_later
  smooth a b := by
    have : ContDiff ℝ ∞ fun x : Coordinates => x 0 ^ 4 * eta a b := by fun_prop
    exact this.contDiffOn
  symm x _ := by simp [cosmos, eta]
  det_ne_zero x hx := by
    have h : x 0 ≠ 0 := ne_of_gt hx
    simp [cosmos, eta, Matrix.det_diagonal, Fin.prod_univ_four, h]

theorem isLorentzian_cosmos {x : Coordinates} (hx : x ∈ later) : IsLorentzianAt cosmos x := by
  have h : x 0 ≠ 0 := ne_of_gt hx
  refine ⟨(x 0 ^ 2)⁻¹ • 1, by simp [h], ?_⟩
  simp only [cosmos, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  rw [show (x 0 ^ 2)⁻¹ * (x 0 ^ 4 * (x 0 ^ 2)⁻¹) = 1 by field_simp, one_smul]

theorem scalarCurvature_cosmos {x : Coordinates} (hx : 0 < x 0) :
    scalarCurvature cosmos x = 12 * (x 0 ^ 6)⁻¹ := by
  have h : x 0 ≠ 0 := ne_of_gt hx
  have h1 : ∀ b d, ricci cosmos b d x = ((6 * (x 0 ^ 2)⁻¹) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) b d :=
    fun b d => by
      rw [← ricci_cosmos hx]
      rfl
  simp only [scalarCurvature, h1, cosmos_inv hx, Fin.sum_univ_four]
  simp [eta]
  field_simp
  norm_num

theorem cosmos_mulVec_restFlow {x : Coordinates} (hx : x ∈ later) :
    cosmos x *ᵥ restFlow x = Pi.single 0 (-x 0 ^ 2) := by
  have h : x 0 ≠ 0 := ne_of_gt hx
  funext j
  fin_cases j <;>
    simp [cosmos, restFlow, eta]
  field_simp

theorem dustSource_eq {ħ η : ℝ} {x : Coordinates} (hx : 0 < x 0) :
    dustSource ħ η x = Matrix.diagonal ![6 * ħ * η / Real.pi * (x 0 ^ 2)⁻¹, 0, 0, 0] := by
  have h : x 0 ≠ 0 := ne_of_gt hx
  have := Real.pi_pos
  rw [dustSource, cosmos_mulVec_restFlow hx]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [vecMulVec, dustDensity]
  field_simp

theorem einstein_cosmos {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) {x : Coordinates} (hx : x ∈ later) :
    ricciMatrix cosmos x - (scalarCurvature cosmos x / 2) • cosmos x + (0 : ℝ) • cosmos x =
      (2 * Real.pi / (ħ * η)) • dustSource ħ η x := by
  have h : x 0 ≠ 0 := ne_of_gt hx
  have := Real.pi_pos
  rw [ricci_cosmos hx, scalarCurvature_cosmos hx, dustSource_eq hx, cosmos]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [eta] <;> field_simp <;> norm_num

theorem smooth_of_mul_time {f : Coordinates → ℝ} {c : ℝ}
    (h : ∀ x : Coordinates, 0 < x 0 → f x * x 0 ^ 2 = c) : ContDiffOn ℝ ∞ f later := by
  have h1 : ContDiff ℝ ∞ fun x : Coordinates => x 0 ^ 2 := by fun_prop
  refine (contDiffOn_const (c := c).div h1.contDiffOn fun x hx => ?_).congr fun x hx => ?_
  · exact pow_ne_zero 2 (ne_of_gt hx)
  · exact eq_div_of_mul_eq (pow_ne_zero 2 (ne_of_gt hx)) (h x hx)

theorem smooth_dustSource (ħ η : ℝ) : Smooth later (dustSource ħ η) := fun a b => by
  refine smooth_of_mul_time (c := if a = 0 ∧ b = 0 then 6 * ħ * η / Real.pi else 0) fun x hx => ?_
  have h : x 0 ≠ 0 := ne_of_gt hx
  rw [dustSource_eq hx]
  fin_cases a <;> fin_cases b <;> simp [h]

theorem isFallingDust_cosmos (ħ η : ℝ) :
    IsFallingDust cosmos (dustSource ħ η) restFlow (dustDensity ħ η) later where
  smooth a := by
    refine smooth_of_mul_time (c := if a = 0 then 1 else 0) fun x hx => ?_
    have h : x 0 ≠ 0 := ne_of_gt hx
    by_cases ha : a = 0
    · subst ha
      simp [restFlow, h]
    · simp [restFlow, ha]
  geodesic x hx a := by
    have h : x 0 ≠ 0 := ne_of_gt hx
    have h1 : pd 0 (fun y => restFlow y a) x =
        if a = 0 then -(2 * x 0) / (x 0 ^ 2) ^ 2 else 0 := by
      by_cases ha : a = 0
      · subst ha
        have h2 : HasDerivAt (fun t : ℝ => (t ^ 2)⁻¹) (-(2 * x 0) / (x 0 ^ 2) ^ 2) (x 0) := by
          have h3 := (hasDerivAt_pow 2 (x 0)).fun_inv (pow_ne_zero 2 h)
          simpa using h3
        have h4 := pd_comp_time h2 0
        simpa [restFlow] using h4
      · simp [restFlow, ha, pd_const]
    rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [restFlow, hb]) (by simp), covDeriv, h1,
      Finset.sum_eq_single 0 (fun b _ hb => by simp [restFlow, hb]) (by simp),
      christoffel_cosmos hx]
    have h5 : -(2 * x 0) / (x 0 ^ 2) ^ 2 + 2 * 1 * (x 0)⁻¹ * (x 0 ^ 2)⁻¹ = 0 := by
      field_simp
      norm_num
    fin_cases a
    · simpa [restFlow, symbols] using Or.inr h5
    all_goals simp [restFlow, symbols]
  unit x hx := by
    have h : x 0 ≠ 0 := ne_of_gt hx
    rw [cosmos_mulVec_restFlow hx, restFlow]
    simp [h]
  source x _ := rfl

theorem heatRule_cosmos {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) :
    ClausiusOnLocalHorizons cosmos (dustSource ħ η) later ħ η := by
  have hsm := smooth_dustSource ħ η
  rw [← clausius_on_every_localHorizon_iff_on_one isMetricOn_cosmos hsm hħ hη,
    clausius_on_every_localHorizon_iff_null_equation isMetricOn_cosmos hsm hħ hη]
  intro x hx k hk
  have h1 := congrArg (fun M => quad M k k) (einstein_cosmos hħ hη hx)
  simp only [quad, add_mulVec, sub_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at h1 hk ⊢
  rw [hk] at h1
  linarith

theorem attraction_cosmos {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) {x : Coordinates} (hx : x ∈ later)
    {r : ℝ} (hr : 0 < r) : attraction cosmos restFlow x =
      newtonAttraction 3 (1 / (4 * ħ * η)) (dustDensity ħ η x) r := by
  have h := attraction_of_dust isMetricOn_cosmos (isFallingDust_cosmos ħ η)
    (fun y hy => einstein_cosmos hħ hη hy) hx
  rw [Fintype.card_fin] at h
  push_cast at h
  have h1 : attraction cosmos restFlow x = 2 * Real.pi / (ħ * η) * dustDensity ħ η x / 2 := by
    linarith
  rw [h1, newtonAttraction_three _ _ hr]
  field_simp

theorem matter_universe_meets_every_assumption {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) :
    IsMetricOn cosmos later ∧ IsPreconnected later ∧ (∀ x ∈ later, IsLorentzianAt cosmos x) ∧
    Smooth later (dustSource ħ η) ∧ (∀ x ∈ later, (dustSource ħ η x)ᵀ = dustSource ħ η x) ∧
    (∀ x ∈ later, ∀ e, divergence cosmos (dustSource ħ η) e x = 0) ∧
    ClausiusOnLocalHorizons cosmos (dustSource ħ η) later ħ η ∧
    IsFallingDust cosmos (dustSource ħ η) restFlow (dustDensity ħ η) later ∧
    (∀ x ∈ later, 0 < dustDensity ħ η x) ∧
    (∃ x ∈ later, ∃ y ∈ later, dustDensity ħ η x ≠ dustDensity ħ η y) ∧
    ∃ G > 0, η = 1 / (4 * G * ħ) ∧ ∀ x ∈ later, ∀ r > 0,
      attraction cosmos restFlow x = newtonAttraction 3 G (dustDensity ħ η x) r := by
  have hπ := Real.pi_pos
  refine ⟨isMetricOn_cosmos, isPreconnected_later, fun x hx => isLorentzian_cosmos hx,
    smooth_dustSource ħ η, fun x hx => ?_, ?_, heatRule_cosmos hħ hη, isFallingDust_cosmos ħ η,
    fun x hx => ?_, ⟨fun _ => 1, ?_, fun _ => 2, ?_, ?_⟩, 1 / (4 * ħ * η), by positivity, ?_,
    fun x hx r hr => attraction_cosmos hħ hη hx hr⟩
  · rw [dustSource_eq hx, diagonal_transpose]
  · exact conservation_of_einstein_equation isMetricOn_cosmos (by positivity) fun x hx =>
      einstein_cosmos hħ hη hx
  · have h : 0 < x 0 := hx
    rw [dustDensity]
    positivity
  · exact (one_pos : (0 : ℝ) < 1)
  · exact (two_pos : (0 : ℝ) < 2)
  · simp only [dustDensity]
    intro h
    field_simp at h
    norm_num at h
  · field_simp

assert_no_sorry matter_universe_meets_every_assumption
assert_pure_kernel attraction_cosmos
assert_pure_kernel matter_universe_meets_every_assumption

end PhysProof.Gravity.MatterUniverseExample
