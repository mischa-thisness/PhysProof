import PhysProof.Physics.Gravity.QuarterInThreeDimensions

/-! Weighing Dust in Four Space Dimensions — The flat expanding dust universe with four space dimensions meets every assumption of the weighing result there. Its entropy per area is 2/(3πGħ) instead of 1/(4Għ). -/

noncomputable section

open Set Matrix PhysProof.CoordinateCurvature PhysProof.Gravity.StrengthOfGravityFromEntropy
  PhysProof.Gravity.QuarterInThreeDimensions
open scoped ContDiff

namespace PhysProof.Gravity.DustInFourSpaceDimensions

abbrev Event := Fin 5 → ℝ

def flat : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal ![-1, 1, 1, 1, 1]

def later : Set Event := {x | 0 < x 0}

def cosmos (x : Event) : Matrix (Fin 5) (Fin 5) ℝ := x 0 ^ 2 • flat

def restFlow (x : Event) : Event := Pi.single 0 ((x 0)⁻¹)

def dustDensity (ħ η : ℝ) (x : Event) : ℝ := 3 * ħ * η / (Real.pi * x 0 ^ 4)

def dustSource (ħ η : ℝ) (x : Event) : Matrix (Fin 5) (Fin 5) ℝ :=
  dustDensity ħ η x • vecMulVec (cosmos x *ᵥ restFlow x) (cosmos x *ᵥ restFlow x)

def symbols (a b c : Fin 5) : ℝ :=
  if a = 0 then (if b = c then 1 else 0) else
    if b = 0 then (if a = c then 1 else 0) else if c = 0 then (if a = b then 1 else 0) else 0

theorem isOpen_later : IsOpen later := isOpen_lt continuous_const (continuous_apply 0)

theorem flat_mul_flat : flat * flat = 1 := by
  rw [flat, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

theorem cosmos_inv {x : Event} (hx : 0 < x 0) : (cosmos x)⁻¹ = (x 0 ^ 2)⁻¹ • flat := by
  refine Matrix.inv_eq_right_inv ?_
  rw [cosmos, Matrix.smul_mul, Matrix.mul_smul, smul_smul, flat_mul_flat, mul_inv_cancel₀, one_smul]
  positivity

theorem pd_comp_time {f : ℝ → ℝ} {f' : ℝ} {x : Event} (h : HasDerivAt f f' (x 0)) (d : Fin 5) :
    pd d (fun y : Event => f (y 0)) x = if d = 0 then f' else 0 := by
  have h1 : HasFDerivAt (fun y : Event => f (y 0)) _ x :=
    h.comp_hasFDerivAt x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) 0).hasFDerivAt
  rw [pd, h1.fderiv]
  by_cases hd : d = 0
  · subst hd
    simp
  · simp [hd]

theorem pd_cosmos (a b d : Fin 5) (x : Event) :
    pd d (fun y => cosmos y a b) x = if d = 0 then 2 * x 0 * flat a b else 0 := by
  have h : HasDerivAt (fun t : ℝ => t ^ 2 * flat a b) (2 * x 0 * flat a b) (x 0) := by
    simpa using (hasDerivAt_pow 2 (x 0)).mul_const (flat a b)
  exact pd_comp_time h d

theorem christoffel_cosmos {x : Event} (hx : 0 < x 0) (a b c : Fin 5) :
    christoffel cosmos a b c x = symbols a b c * (x 0)⁻¹ := by
  have h : x 0 ≠ 0 := hx.ne'
  simp only [christoffel, pd_cosmos, cosmos_inv hx, Fin.sum_univ_five]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [flat, symbols] <;> field_simp

theorem pd_christoffel_cosmos {x : Event} (hx : 0 < x 0) (a b c d : Fin 5) :
    pd d (christoffel cosmos a b c) x =
      if d = 0 then -symbols a b c * (x 0 ^ 2)⁻¹ else 0 := by
  rw [pd_congr isOpen_later (fun y hy => christoffel_cosmos hy a b c) hx d]
  have h := (hasDerivAt_inv hx.ne').const_mul (symbols a b c)
  rw [pd_comp_time h d]
  split_ifs <;> ring

theorem ricci_cosmos {x : Event} (hx : 0 < x 0) :
    ricciMatrix cosmos x = (x 0 ^ 2)⁻¹ • Matrix.diagonal ![4, 2, 2, 2, 2] := by
  have h : x 0 ≠ 0 := hx.ne'
  ext b d
  simp only [ricciMatrix, Matrix.of_apply, ricci, riemann, christoffel_cosmos hx,
    pd_christoffel_cosmos hx, Fin.sum_univ_five]
  fin_cases b <;> fin_cases d <;> simp [symbols] <;> field_simp <;> norm_num

theorem isMetricOn_cosmos : IsMetricOn cosmos later where
  isOpen := isOpen_later
  smooth a b := by
    have : ContDiff ℝ ∞ fun x : Event => x 0 ^ 2 * flat a b := by fun_prop
    exact this.contDiffOn
  symm x _ := by simp [cosmos, flat]
  det_ne_zero x hx := by
    have h : x 0 ≠ 0 := ne_of_gt hx
    simp [cosmos, flat, Matrix.det_diagonal, Fin.prod_univ_five, h]

theorem scalarCurvature_cosmos {x : Event} (hx : 0 < x 0) :
    scalarCurvature cosmos x = 4 * (x 0 ^ 4)⁻¹ := by
  have h : x 0 ≠ 0 := hx.ne'
  rw [show scalarCurvature cosmos x = ((cosmos x)⁻¹ * ricciMatrix cosmos x).trace from
    scalarCurvature_eq isMetricOn_cosmos hx, cosmos_inv hx, ricci_cosmos hx, flat,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.diagonal_mul_diagonal, trace_smul, trace_smul,
    trace_diagonal, Fin.sum_univ_five]
  simp
  field_simp
  norm_num

theorem cosmos_mulVec_restFlow {x : Event} (hx : 0 < x 0) :
    cosmos x *ᵥ restFlow x = Pi.single 0 (-x 0) := by
  have h : x 0 ≠ 0 := hx.ne'
  funext j
  fin_cases j <;>
    simp [cosmos, restFlow, flat]
  field_simp

theorem dustSource_eq {ħ η : ℝ} {x : Event} (hx : 0 < x 0) :
    dustSource ħ η x = Matrix.diagonal ![3 * ħ * η / Real.pi * (x 0 ^ 2)⁻¹, 0, 0, 0, 0] := by
  have h : x 0 ≠ 0 := hx.ne'
  have := Real.pi_pos
  rw [dustSource, cosmos_mulVec_restFlow hx]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [vecMulVec, dustDensity]
  field_simp

theorem einstein_cosmos {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) {x : Event} (hx : 0 < x 0) :
    ricciMatrix cosmos x - (scalarCurvature cosmos x / 2) • cosmos x + (0 : ℝ) • cosmos x =
      (2 * Real.pi / (ħ * η)) • dustSource ħ η x := by
  have h : x 0 ≠ 0 := hx.ne'
  have := Real.pi_pos
  rw [ricci_cosmos hx, scalarCurvature_cosmos hx, dustSource_eq hx, cosmos]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [flat] <;> field_simp <;> norm_num

theorem isFallingDust_cosmos (ħ η : ℝ) :
    IsFallingDust cosmos (dustSource ħ η) restFlow (dustDensity ħ η) later where
  smooth a := by
    have h1 : ContDiff ℝ ∞ fun x : Event => x 0 := by fun_prop
    have h2 : ContDiffOn ℝ ∞ (fun x : Event => (if a = 0 then 1 else 0) * (x 0)⁻¹) later :=
      contDiffOn_const.mul (h1.contDiffOn.inv fun x hx => ne_of_gt hx)
    refine h2.congr fun x _ => ?_
    by_cases ha : a = 0
    · subst ha
      simp [restFlow]
    · simp [restFlow, ha]
  geodesic x hx a := by
    have h : x 0 ≠ 0 := ne_of_gt hx
    have h1 : pd 0 (fun y => restFlow y a) x = if a = 0 then -(x 0 ^ 2)⁻¹ else 0 := by
      by_cases ha : a = 0
      · subst ha
        have h4 := pd_comp_time (hasDerivAt_inv h) 0
        simpa [restFlow] using h4
      · simp [restFlow, ha, pd_const]
    rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [restFlow, hb]) (by simp), covDeriv, h1,
      Finset.sum_eq_single 0 (fun b _ hb => by simp [restFlow, hb]) (by simp),
      christoffel_cosmos hx]
    have h5 : -(x 0 ^ 2)⁻¹ + 1 * (x 0)⁻¹ * (x 0)⁻¹ = 0 := by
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

theorem attraction_cosmos {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) {x : Event} (hx : 0 < x 0)
    {r : ℝ} (hr : 0 < r) : attraction cosmos restFlow x =
      newtonAttraction 4 (2 / (3 * Real.pi * η * ħ)) (dustDensity ħ η x) r := by
  have h := attraction_of_dust isMetricOn_cosmos (isFallingDust_cosmos ħ η)
    (fun y hy => einstein_cosmos hħ hη hy) hx
  rw [Fintype.card_fin] at h
  push_cast at h
  have h1 : attraction cosmos restFlow x =
      2 * Real.pi / (ħ * η) * dustDensity ħ η x * 2 / 3 := by linarith
  have hπ := Real.pi_pos
  have h2 : unitBall 4 = Real.pi ^ 2 / 2 := unitBall_four
  rw [h1, newtonAttraction_eq four_ne_zero _ _ hr, ← unitBall, h2]
  push_cast
  field_simp
  ring

theorem four_dimensional_dust_meets_every_assumption {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) :
    IsMetricOn cosmos later ∧
    IsFallingDust cosmos (dustSource ħ η) restFlow (dustDensity ħ η) later ∧
    (∀ x ∈ later, ricciMatrix cosmos x - (scalarCurvature cosmos x / 2) • cosmos x +
      (0 : ℝ) • cosmos x = (2 * Real.pi / (ħ * η)) • dustSource ħ η x) ∧
    (∃ x ∈ later, ∃ y ∈ later, dustDensity ħ η x ≠ dustDensity ħ η y) ∧
    ∃ G > 0, η = 2 / (3 * Real.pi) / (G * ħ) ∧ ∀ x ∈ later, ∀ r > 0,
      attraction cosmos restFlow x = newtonAttraction 4 G (dustDensity ħ η x) r := by
  have hπ := Real.pi_pos
  refine ⟨isMetricOn_cosmos, isFallingDust_cosmos ħ η, fun x hx => einstein_cosmos hħ hη hx,
    ⟨fun _ => 1, ?_, fun _ => 2, ?_, ?_⟩, 2 / (3 * Real.pi * η * ħ),
    by positivity, ?_,
    fun x hx r hr => attraction_cosmos hħ hη hx hr⟩
  · exact (one_pos : (0 : ℝ) < 1)
  · exact (two_pos : (0 : ℝ) < 2)
  · simp only [dustDensity]
    intro h
    field_simp at h
    norm_num at h
  · field_simp

assert_no_sorry four_dimensional_dust_meets_every_assumption
assert_pure_kernel four_dimensional_dust_meets_every_assumption

end PhysProof.Gravity.DustInFourSpaceDimensions
