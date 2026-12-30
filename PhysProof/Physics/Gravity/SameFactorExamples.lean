import PhysProof.Physics.Gravity.SameFactorEverywhere

/-! Test Cases in an Expanding Universe — Two fluids, one with negative pressure, swap energy and meet every assumption of the one-factor rule. Even dust allows a rate drifting in time, uneven dust one varying in space and time. -/

open Set PhysProof.CoordinateCurvature PhysProof.EinsteinFromClausius PhysProof.ClausiusHorizon
  PhysProof.Gravity.SameFactorForMatter PhysProof.Gravity.SameFactorEverywhere
open scoped Matrix ContDiff

noncomputable section

namespace PhysProof.Gravity.SameFactorExamples

def expanding (x : Coordinates) : Matrix (Fin 4) (Fin 4) ℝ := Real.exp (2 * x 0) • eta

theorem expanding_inv (x : Coordinates) : (expanding x)⁻¹ = Real.exp (-(2 * x 0)) • eta := by
  refine Matrix.inv_eq_right_inv ?_
  have h : eta * eta = 1 := by
    rw [eta, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp
  rw [expanding, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Real.exp_add, h]
  simp

theorem pd_exp (c p q : ℝ) (d : Fin 4) (x : Coordinates) :
    pd d (fun y : Coordinates => c * Real.exp (p * y 0 + q * y 1)) x =
      (if d = 0 then p else if d = 1 then q else 0) * (c * Real.exp (p * x 0 + q * x 1)) := by
  have hc (d : Fin 4) : HasFDerivAt (fun y : Coordinates => y d)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) d) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) d).hasFDerivAt
  have h : HasFDerivAt (fun y : Coordinates => c * Real.exp (p * y 0 + q * y 1)) _ x :=
    ((((hc 0).const_mul p).add ((hc 1).const_mul q)).exp).const_mul c
  rw [pd, HasFDerivAt.fderiv h]
  fin_cases d <;> simp <;> ring

theorem pd_expanding (a b d : Fin 4) (x : Coordinates) :
    pd d (fun y => expanding y a b) x = if d = 0 then 2 * expanding x a b else 0 := by
  have h : (fun y => expanding y a b) =
      fun y : Coordinates => eta a b * Real.exp (2 * y 0 + 0 * y 1) := by
    funext y
    simp [expanding, mul_comm]
  rw [h, pd_exp]
  by_cases hd : d = 0
  · simp [hd, expanding]
    ring
  · simp [hd]

def symbols (a b c : Fin 4) : ℝ :=
  if a = 0 then (if b = c then 1 else 0) else
    if b = 0 then (if a = c then 1 else 0) else if c = 0 then (if a = b then 1 else 0) else 0

theorem christoffel_expanding (a b c : Fin 4) :
    christoffel expanding a b c = fun _ => symbols a b c := by
  funext x
  have he : Real.exp (-(2 * x 0)) * Real.exp (2 * x 0) = 1 := by
    rw [← Real.exp_add]
    simp
  simp only [christoffel, pd_expanding, expanding_inv, Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [eta, expanding, symbols] <;> linear_combination he

def curvature : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![0, 2, 2, 2]

theorem ricci_expanding (x : Coordinates) : ricciMatrix expanding x = curvature := by
  ext b d
  simp only [ricciMatrix, Matrix.of_apply, ricci, riemann, christoffel_expanding, pd_const,
    Fin.sum_univ_four]
  fin_cases b <;> fin_cases d <;> simp [symbols, curvature] <;> norm_num

theorem isMetricOn_expanding : IsMetricOn expanding univ where
  isOpen := isOpen_univ
  smooth a b := by
    have : ContDiff ℝ ∞ fun x : Coordinates => Real.exp (2 * x 0) * eta a b := by fun_prop
    exact this.contDiffOn
  symm x _ := by simp [expanding, eta]
  det_ne_zero x _ := by
    simp [expanding, eta, Matrix.det_diagonal, Fin.prod_univ_four, Real.exp_ne_zero]

theorem isLorentzian_expanding (x : Coordinates) : IsLorentzianAt expanding x := by
  refine ⟨Real.exp (-x 0) • 1, by simp [Real.exp_ne_zero], ?_⟩
  simp only [expanding, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, ← Real.exp_add]
  rw [show -x 0 + (2 * x 0 + -x 0) = 0 by ring]
  simp

def dust (c p q : ℝ) (x : Coordinates) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b => if a = 0 ∧ b = 0 then
    Real.exp (2 * x 0) * (c * Real.exp (p * x 0 + q * x 1)) else 0

def density (c p q : ℝ) (x : Coordinates) : ℝ := c * Real.exp (p * x 0 + q * x 1)

theorem dust_atRest (c p q : ℝ) :
    IsDustAtRest expanding (dust c p q) (density c p q) univ := fun x _ d e => by
  have he : Real.exp (-(2 * x 0)) * Real.exp (2 * x 0) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [raise, expanding_inv, eta, Matrix.smul_mul, Matrix.smul_apply, Matrix.diagonal_mul]
  fin_cases d <;> fin_cases e <;> simp [dust, density]
  linear_combination c * Real.exp (p * x 0 + q * x 1) * he

theorem smooth_exp (c p q : ℝ) :
    ContDiff ℝ ∞ fun x : Coordinates => c * Real.exp (p * x 0 + q * x 1) := by fun_prop

theorem smooth_dust (c p q : ℝ) : Smooth univ (dust c p q) := fun a b => by
  by_cases h : a = 0 ∧ b = 0
  · simp only [dust, Matrix.of_apply, h, and_self, ite_true]
    have h1 : ContDiff ℝ ∞ fun x : Coordinates => Real.exp (2 * x 0) := by fun_prop
    exact (h1.mul (smooth_exp c p q)).contDiffOn
  · simp only [dust, Matrix.of_apply, h, ite_false]
    exact contDiffOn_const

theorem dust_symm (c p q : ℝ) (x : Coordinates) : (dust c p q x)ᵀ = dust c p q x := by
  ext a b
  simp [dust, and_comm]

theorem divergence_dust (c p q : ℝ) (x : Coordinates) (e : Fin 4) :
    divergence expanding (dust c p q) e x =
      if e = 0 then -(p + 3) * density c p q x else 0 := by
  have h0 : ∀ y d e, raise expanding (dust c p q) y d e =
      if d = 0 ∧ e = 0 then -density c p q y else 0 :=
    fun y d e => dust_atRest c p q y (mem_univ y) d e
  have h : ∀ d e : Fin 4, (fun y => raise expanding (dust c p q) y d e) =
      fun y => (if d = 0 ∧ e = 0 then -c else 0) * Real.exp (p * y 0 + q * y 1) := by
    intro d e
    funext y
    rw [h0, density]
    split_ifs <;> ring
  simp only [divergence, h, pd_exp]
  simp only [h0, christoffel_expanding, Fin.sum_univ_four, density]
  fin_cases e <;> simp [symbols] <;> ring

def rate (q ħ : ℝ) : Coordinates → ℝ := density (ħ / Real.pi) 1 (-q)

theorem quad_expanding (x k : Coordinates) : quad (expanding x) k k =
    Real.exp (2 * x 0) * (-(k 0 * k 0) + k 1 * k 1 + k 2 * k 2 + k 3 * k 3) := by
  simp [quad, expanding, eta, Matrix.smul_mulVec, Matrix.mulVec_diagonal, dotProduct,
    Fin.sum_univ_four]
  ring

theorem heatRule_dust (q : ℝ) {ħ : ℝ} (hħ : 0 < ħ) :
    HeatRuleVarying expanding (dust 1 (-3) q) (rate q ħ) univ ħ := by
  have hsm : Smooth univ fun x => rate q ħ x • dust 1 (-3) q x := fun a b =>
    (smooth_exp _ _ _).contDiffOn.mul (smooth_dust 1 (-3) q a b)
  unfold HeatRuleVarying
  rw [← clausius_on_every_localHorizon_iff_on_one isMetricOn_expanding hsm hħ one_pos,
    clausius_on_every_localHorizon_iff_null_equation isMetricOn_expanding hsm hħ one_pos]
  intro x _ k hk
  rw [quad_expanding] at hk
  have hk' := (mul_eq_zero.mp hk).resolve_left (Real.exp_ne_zero _)
  have h1 : quad (ricciMatrix expanding x) k k = 2 * (k 0 * k 0) := by
    rw [ricci_expanding]
    simp [quad, curvature, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_four]
    linear_combination 2 * hk'
  have h2 : quad (rate q ħ x • dust 1 (-3) q x) k k = ħ / Real.pi * (k 0 * k 0) := by
    have hx : Real.exp (x 0 + -(q * x 1)) *
        (Real.exp (2 * x 0) * Real.exp (-(3 * x 0) + q * x 1)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      ring_nf
      simp
    simp [quad, dust, Matrix.mulVec, dotProduct, Fin.sum_univ_four, rate, density]
    linear_combination (ħ / Real.pi * (k 0 * k 0)) * hx
  rw [h1, h2]
  have := Real.pi_pos
  field_simp

theorem dust_with_drifting_rate (q : ℝ) {ħ : ℝ} (hħ : 0 < ħ) :
    IsMetricOn expanding univ ∧ (∀ x, IsLorentzianAt expanding x) ∧
    Smooth univ (dust 1 (-3) q) ∧ (∀ x, (dust 1 (-3) q x)ᵀ = dust 1 (-3) q x) ∧
    (∀ x e, divergence expanding (dust 1 (-3) q) e x = 0) ∧ ContDiffOn ℝ ∞ (rate q ħ) univ ∧
    HeatRuleVarying expanding (dust 1 (-3) q) (rate q ħ) univ ħ ∧
    IsDustAtRest expanding (dust 1 (-3) q) (density 1 (-3) q) univ ∧
    (∀ x, 0 < density 1 (-3) q x ∧ 0 < rate q ħ x) ∧ (∀ x, pd 0 (rate q ħ) x ≠ 0) ∧
    (∀ x, pd 1 (rate q ħ) x = -q * rate q ħ x) ∧
    ∀ x, pd 1 (density 1 (-3) q) x = q * density 1 (-3) q x := by
  have hr : ∀ x, 0 < rate q ħ x := fun x => by
    have := Real.pi_pos
    unfold rate density
    positivity
  refine ⟨isMetricOn_expanding, isLorentzian_expanding, smooth_dust _ _ _, dust_symm _ _ _,
    fun x e => by rw [divergence_dust]; simp, (smooth_exp _ _ _).contDiffOn, heatRule_dust q hħ,
    dust_atRest _ _ _, fun x => ⟨by unfold density; positivity, hr x⟩, fun x => ?_, fun x => ?_,
    fun x => ?_⟩
  · have h := pd_exp (ħ / Real.pi) 1 (-q) 0 x
    change pd 0 (rate q ħ) x = _ * rate q ħ x at h
    rw [h]
    simpa using (hr x).ne'
  · have h := pd_exp (ħ / Real.pi) 1 (-q) 1 x
    change pd 1 (rate q ħ) x = _ * rate q ħ x at h
    simpa using h
  · have h := pd_exp 1 (-3) q 1 x
    change pd 1 (density 1 (-3) q) x = _ * density 1 (-3) q x at h
    simpa using h

theorem scalarCurvature_expanding (x : Coordinates) :
    scalarCurvature expanding x = 6 * Real.exp (-(2 * x 0)) := by
  have h : ∀ b d, ricci expanding b d x = curvature b d := fun b d => by
    rw [← ricci_expanding x]
    rfl
  simp only [scalarCurvature, h, expanding_inv, Fin.sum_univ_four]
  simp [eta, curvature]
  ring

theorem totalSource_expanding {ħ : ℝ} (hħ : 0 < ħ) (x : Coordinates) :
    totalSource expanding ħ x = (ħ / (2 * Real.pi)) • Matrix.diagonal ![3, -1, -1, -1] := by
  have he : Real.exp (-(2 * x 0)) * Real.exp (2 * x 0) = 1 := by
    rw [← Real.exp_add]
    simp
  have hc : 1 / (8 * Real.pi * (1 / (4 * ħ))) = ħ / (2 * Real.pi) := by
    have := Real.pi_pos
    field_simp
    norm_num
  rw [totalSource, einsteinSource, ricci_expanding, scalarCurvature_expanding, hc]
  congr 1
  have h : (6 * Real.exp (-(2 * x 0)) / 2) • expanding x = (3 : ℝ) • eta := by
    rw [expanding, smul_smul]
    congr 1
    linear_combination 3 * he
  rw [h]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [curvature, eta] <;> norm_num

def unevenDust (ħ η : ℝ) : Coordinates → Matrix (Fin 4) (Fin 4) ℝ :=
  dust (η * ħ / (2 * Real.pi)) (-2) 1

theorem two_fluids_swap_energy {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η) :
    let T₁ := unevenDust ħ η
    let T₂ := partner expanding T₁ ħ η η
    Smooth univ T₁ ∧ Smooth univ T₂ ∧ (∀ x, (T₁ x)ᵀ = T₁ x) ∧ (∀ x, (T₂ x)ᵀ = T₂ x) ∧
    HeatRuleTwoKinds expanding T₁ T₂ univ ħ η η ∧
    (∀ x e, divergence expanding T₁ e x + divergence expanding T₂ e x = 0) ∧
    (∀ x, pd 1 (divergence expanding T₁ 0) x ≠ pd 0 (divergence expanding T₁ 1) x) ∧
    (∀ x, 0 < T₁ x 0 0) ∧
    ∀ x, x 1 < 1 / 2 → 0 < -T₂ x 1 1 ∧ -T₂ x 1 1 < T₂ x 0 0 := by
  intro T₁ T₂
  have hπ := Real.pi_pos
  have hK : 0 < η * ħ / (2 * Real.pi) := by positivity
  have hT₁ : Smooth univ T₁ := smooth_dust _ _ _
  obtain ⟨h1, h2, h3⟩ := partner_obeys_heat_rule isMetricOn_expanding hT₁ hħ hη.ne' hη.ne'
  have hval (x : Coordinates) : T₂ x = (-1 : ℝ) • T₁ x +
      (η * ħ / (2 * Real.pi)) • Matrix.diagonal ![3, -1, -1, -1] := by
    simp only [T₂, partner]
    rw [totalSource_expanding hħ, smul_smul, div_self hη.ne', mul_div_assoc]
  refine ⟨hT₁, h1, dust_symm _ _ _, fun x => ?_, h2, fun x e => ?_, fun x => ?_, fun x => ?_,
    fun x hx => ?_⟩
  · rw [hval, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.diagonal_transpose, show (T₁ x)ᵀ = T₁ x from dust_symm _ _ _ x]
  · rw [h3 x (mem_univ x) e, div_self hη.ne']
    ring
  · have h4 : divergence expanding T₁ 0 =
        fun y => -(η * ħ / (2 * Real.pi)) * Real.exp ((-2) * y 0 + 1 * y 1) := by
      funext y
      simp only [T₁, unevenDust, divergence_dust, density, ite_true]
      ring
    have h5 : divergence expanding T₁ 1 = fun _ => 0 := by
      funext y
      simp only [T₁, unevenDust, divergence_dust]
      simp
    rw [h4, h5, pd_const, pd_exp]
    simp [hη.ne', hħ.ne', hπ.ne', Real.exp_ne_zero]
  · simp only [T₁, unevenDust, dust, Matrix.of_apply, and_self, ite_true]
    positivity
  · have h4 : T₁ x 0 0 = η * ħ / (2 * Real.pi) * Real.exp (x 1) := by
      simp only [T₁, unevenDust, dust, Matrix.of_apply, and_self, ite_true]
      rw [mul_left_comm, ← Real.exp_add]
      ring_nf
    have h5 : T₁ x 1 1 = 0 := by simp [T₁, unevenDust, dust]
    have h6 : T₂ x 1 1 = -(η * ħ / (2 * Real.pi)) := by
      rw [hval]
      simp [h5]
    have h7 : T₂ x 0 0 = η * ħ / (2 * Real.pi) * (3 - Real.exp (x 1)) := by
      rw [hval]
      simp [h4]
      ring
    have he : Real.exp (x 1) < 2 := by
      have h8 : Real.exp (x 1) < Real.exp (1 / 2) := Real.exp_lt_exp.mpr hx
      have h9 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
        rw [← Real.exp_add]
        norm_num
      have := Real.exp_one_lt_d9
      nlinarith [Real.exp_pos (1 / 2)]
    rw [h6, h7]
    exact ⟨by linarith, by nlinarith⟩

assert_no_sorry two_fluids_swap_energy
assert_pure_kernel dust_with_drifting_rate
assert_pure_kernel two_fluids_swap_energy

end PhysProof.Gravity.SameFactorExamples
