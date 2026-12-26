import PhysProof.Physics.QFT.Axioms.HermitianCyclicFields
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Complex Boosts of a Spin Representation — Boost matrices that form a continuous one-parameter group extend to entire functions, which give a full turn at 2πi and a half-turn product that commutes with every spin matrix. -/

noncomputable section
open Filter
open scoped Topology

namespace PhysProof.PCT

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

theorem eq_of_eq_on_real {f g : ℂ → 𝔸} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ t : ℝ, f t = g t) : f = g := by
  have hseq : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h0 := (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [Complex.ofReal_zero] at h0
      exact h0
    · exact Complex.ofReal_ne_zero.mpr Nat.one_div_pos_of_nat.ne'
  exact AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0) (fun w _ => hf.analyticAt w)
    (fun w _ => hg.analyticAt w) (hseq.frequently (Frequently.of_forall fun n => h _))

theorem exp_conj {b c : 𝔸} (h : c * b = 1) (h' : b * c = 1) (x : 𝔸) :
    b * NormedSpace.exp x * c = NormedSpace.exp (b * x * c) := by
  let u : 𝔸ˣ := ⟨b, c, h', h⟩
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  exact (NormedSpace.exp_units_conj u x).symm

theorem group_eq_exp {h : ℝ → 𝔸} (h0 : h 0 = 1) {X : 𝔸} (hX : ∀ y, HasDerivAt h (X * h y) y)
    (y : ℝ) : h y = NormedSpace.exp ((y : ℂ) • X) := by
  have hE : ∀ y : ℝ, HasDerivAt (fun x : ℝ => NormedSpace.exp ((x : ℂ) • (-X)))
      (NormedSpace.exp ((y : ℂ) • (-X)) * (-X)) y := fun y => by
    have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℂ) (-X) (y : ℂ)).scomp_of_eq y
      Complex.ofRealCLM.hasDerivAt rfl
    exact h1.congr_deriv (by rw [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul])
  have hconst : ∀ y : ℝ, HasDerivAt (fun x : ℝ => NormedSpace.exp ((x : ℂ) • (-X)) * h x) 0 y :=
    fun y => by
      have h1 := (hE y).mul (hX y)
      refine h1.congr_deriv ?_
      rw [mul_assoc, ← mul_add, neg_mul, neg_add_cancel, mul_zero]
  have h2 := is_const_of_deriv_eq_zero (fun y => (hconst y).differentiableAt)
    (fun y => (hconst y).deriv) y 0
  simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, h0, one_mul] at h2
  have h3 : NormedSpace.exp ((y : ℂ) • X) * NormedSpace.exp ((y : ℂ) • (-X)) = 1 := by
    let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
    rw [smul_neg, ← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _)),
      add_neg_cancel, NormedSpace.exp_zero]
  calc h y = NormedSpace.exp ((y : ℂ) • X) * NormedSpace.exp ((y : ℂ) • (-X)) * h y := by
        rw [h3, one_mul]
    _ = _ := by rw [mul_assoc, h2, mul_one]

theorem exists_generator {b : ℂ → 𝔸} (hb : Differentiable ℂ b) (hb0 : ∀ t : ℝ, b (-t) * b t = 1)
    {h : ℝ → 𝔸} (h0 : h 0 = 1) (hadd : ∀ x y, h (x + y) = h x * h y) (σ : ℝ) (hσ : σ ≠ 0)
    (hs : ∀ t y : ℝ, b t * h y * b (-t) = h (Real.exp (σ * t) * y)) :
    ∃ X : 𝔸, (∀ y : ℝ, h y = NormedSpace.exp ((y : ℂ) • X)) ∧
      ∀ (s : ℂ) (y : ℂ), b s * NormedSpace.exp (y • X) * b (-s) =
        NormedSpace.exp ((Complex.exp (σ * s) * y) • X) := by
  have hinv : ∀ y, h (-y) * h y = 1 := fun y => by rw [← hadd, neg_add_cancel, h0]
  have hinv' : ∀ y, h y * h (-y) = 1 := fun y => by rw [← hadd, add_neg_cancel, h0]
  have hd1 : DifferentiableAt ℝ h 1 := by
    have hR : Differentiable ℝ fun t : ℝ => b t * h 1 * b (-t) := by
      have h1 : Differentiable ℝ fun t : ℝ => b t :=
        (hb.restrictScalars ℝ).comp Complex.ofRealCLM.differentiable
      have h2 : Differentiable ℝ fun t : ℝ => b (-(t : ℂ)) :=
        (hb.restrictScalars ℝ).comp Complex.ofRealCLM.differentiable.neg
      exact (h1.mul_const _).mul h2
    have h3 : (fun y : ℝ => b ((Real.log y / σ : ℝ) : ℂ) * h 1 * b (-((Real.log y / σ : ℝ) : ℂ)))
        =ᶠ[𝓝 1] h := by
      filter_upwards [lt_mem_nhds (zero_lt_one (α := ℝ))] with y hy
      rw [hs, mul_one, mul_div_cancel₀ _ hσ, Real.exp_log hy]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ h3.symm
    exact (hR (Real.log 1 / σ)).comp (1 : ℝ)
      ((Real.differentiableAt_log one_ne_zero).div_const σ)
  obtain ⟨X, hX⟩ : ∃ X : 𝔸, ∀ y, HasDerivAt h (X * h y) y := by
    refine ⟨deriv h 1 * h (-1), fun y => ?_⟩
    have h1 : HasDerivAt (fun x => h (x - y + 1)) (deriv h 1) y := by
      have h2 : HasDerivAt (fun x : ℝ => x - y + 1) 1 y :=
        ((hasDerivAt_id y).sub_const y).add_const 1
      have h3 : HasDerivAt h (deriv h 1) (y - y + 1) := by
        rw [sub_self, zero_add]
        exact hd1.hasDerivAt
      exact (h3.scomp y h2).congr_deriv (one_smul _ _)
    have h4 := h1.mul_const (h (-1) * h y)
    rw [← mul_assoc] at h4
    refine h4.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    show h x = h (x - y + 1) * (h (-1) * h y)
    rw [← hadd, ← hadd]
    congr 1
    ring
  have hexp := group_eq_exp h0 hX
  have hbs : ∀ s : ℂ, b (-s) * b s = 1 := fun s =>
    congrFun (eq_of_eq_on_real (f := fun s => b (-s) * b s) (g := fun _ => 1)
      ((hb.comp differentiable_neg).mul hb) (differentiable_const _) hb0) s
  have hbs' : ∀ s : ℂ, b s * b (-s) = 1 := fun s => by simpa using hbs (-s)
  have hXs : ∀ s : ℂ, b s * X * b (-s) = Complex.exp (σ * s) • X := by
    refine fun s => congrFun (eq_of_eq_on_real (f := fun s => b s * X * b (-s))
      (g := fun s => Complex.exp (σ * s) • X)
      ((hb.mul_const _).mul (hb.comp differentiable_neg))
      (((Complex.differentiable_exp.comp (differentiable_id.const_mul (σ : ℂ)))).smul_const _)
      fun t => ?_) s
    have h1 : HasDerivAt (fun y : ℝ => b t * h y * b (-t)) (b t * X * b (-t)) 0 := by
      have := ((hX 0).const_mul (b t)).mul_const (b (-t))
      simpa [h0] using this
    have h2 : HasDerivAt (fun y : ℝ => h (Real.exp (σ * t) * y)) (Real.exp (σ * t) • X) 0 := by
      have h3 : HasDerivAt (fun y : ℝ => Real.exp (σ * t) * y) (Real.exp (σ * t)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (Real.exp (σ * t))
      have h4 : HasDerivAt h X (Real.exp (σ * t) * 0) := by simpa [h0] using hX 0
      exact h4.scomp 0 h3
    simp only [hs] at h1
    have h5 := h1.unique h2
    show b t * X * b (-t) = _
    rw [h5, ← Complex.coe_smul]
    congr 1
    push_cast
    rfl
  refine ⟨X, hexp, fun s y => ?_⟩
  rw [exp_conj (hbs s) (hbs' s), mul_smul_comm, smul_mul_assoc, hXs, smul_smul, mul_comm y]

end PhysProof.PCT

end

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace PhysProof.PCT

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

theorem hasDerivAt_of_group {a : ℝ → 𝔸} (hc : Continuous a) (h0 : a 0 = 1)
    (hadd : ∀ s t, a (s + t) = a s * a t) : ∃ X, HasDerivAt a X 0 := by
  have hi : ∀ s t : ℝ, IntervalIntegrable a volume s t := fun s t => hc.intervalIntegrable s t
  let J : ℝ → 𝔸 := fun t => ∫ s in (0 : ℝ)..t, a s
  have hJ : ∀ t, HasDerivAt J (a t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hi 0 t) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have h1 : Tendsto (fun t : ℝ => t⁻¹ • J t) (𝓝[≠] 0) (𝓝 1) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp (hJ 0))
    rw [h0] at h
    refine h.congr fun t => ?_
    simp [J]
  obtain ⟨δ, hδ, hu⟩ : ∃ δ : ℝ, δ ≠ 0 ∧ IsUnit (δ⁻¹ • J δ) := by
    have h := (h1.eventually (Units.isOpen.mem_nhds isUnit_one)).and self_mem_nhdsWithin
    obtain ⟨δ, h2, h3⟩ := h.exists
    exact ⟨δ, h3, h2⟩
  have hu' : IsUnit (J δ) := by
    have h := hu.smul (Units.mk0 δ hδ)
    rwa [Units.smul_def, Units.val_mk0, smul_inv_smul₀ hδ] at h
  obtain ⟨c, hc'⟩ := hu'
  have h2 : ∀ t, a t = (J (t + δ) - J t) * ((c⁻¹ : 𝔸ˣ) : 𝔸) := fun t => by
    have h3 : J (t + δ) - J t = a t * J δ := by
      show (∫ s in (0 : ℝ)..(t + δ), a s) - ∫ s in (0 : ℝ)..t, a s = a t * ∫ s in (0 : ℝ)..δ, a s
      have h4 := (ContinuousLinearMap.mul ℝ 𝔸 (a t)).intervalIntegral_comp_comm (hi 0 δ)
      simp only [ContinuousLinearMap.mul_apply', ← hadd] at h4
      rw [intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _), ← h4,
        intervalIntegral.integral_comp_add_left, add_zero]
    rw [h3, ← hc', mul_assoc, Units.mul_inv, mul_one]
  refine ⟨(a (0 + δ) - a 0) * ((c⁻¹ : 𝔸ˣ) : 𝔸), ?_⟩
  rw [show a = fun t => (J (t + δ) - J t) * ((c⁻¹ : 𝔸ˣ) : 𝔸) from funext h2]
  have h4 : HasDerivAt (fun t => J (t + δ)) (a (0 + δ)) 0 := (hJ (0 + δ)).comp_add_const 0 δ
  have h5 := (h4.sub (hJ 0)).mul_const ((c⁻¹ : 𝔸ˣ) : 𝔸)
  rw [funext h2] at h5
  exact h5

theorem exists_entire_group {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℂ 𝔹] [CompleteSpace 𝔹]
    {a : ℝ → 𝔹} (hc : Continuous a) (h0 : a 0 = 1) (hadd : ∀ s t, a (s + t) = a s * a t) :
    ∃ b : ℂ → 𝔹, Differentiable ℂ b ∧ ∀ t : ℝ, b t = a t := by
  let _ : NormedAlgebra ℝ 𝔹 := NormedAlgebra.restrictScalars ℝ ℂ 𝔹
  obtain ⟨X, hX⟩ := hasDerivAt_of_group hc h0 hadd
  have h1 : ∀ y, HasDerivAt a (X * a y) y := fun y => by
    have h2 : HasDerivAt (fun x => a (x - y)) X y := by
      rw [← sub_self y] at hX
      exact hX.comp_sub_const y y
    refine (h2.mul_const (a y)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    show a x = a (x - y) * a y
    rw [← hadd, sub_add_cancel]
  exact ⟨fun s => NormedSpace.exp (s • X), fun s =>
    (hasDerivAt_exp_smul_const (𝕂 := ℂ) X s).differentiableAt, fun t => (group_eq_exp h0 h1 t).symm⟩

open scoped Matrix.Norms.Operator in
theorem exists_complexBoost {FI : Type*} [Fintype FI] [DecidableEq FI]
    (S : SL2C → FI → FI → ℂ) (hc : ∀ α β, Continuous fun t : ℝ => S (zBoost t) α β)
    (h0 : Matrix.of (S (zBoost 0)) = 1) (hadd : ∀ s t : ℝ,
      Matrix.of (S (zBoost (s + t))) = Matrix.of (S (zBoost s)) * Matrix.of (S (zBoost t))) :
    ∃ B : ℂ → Matrix FI FI ℂ, (∀ α β, Differentiable ℂ fun z => B z α β) ∧
      ∀ t : ℝ, B t = Matrix.of (S (zBoost t)) := by
  obtain ⟨B, hB, hB'⟩ := exists_entire_group (a := fun t : ℝ => Matrix.of (S (zBoost t)))
    (continuous_matrix hc) h0 hadd
  exact ⟨B, fun α β => (LinearMap.toContinuousLinearMap
    (Matrix.entryLinearMap ℂ ℂ α β)).differentiable.comp hB, hB'⟩

end PhysProof.PCT

end

noncomputable section
open Filter
open scoped Topology

namespace PhysProof.PCT

def up (c : ℂ) : SL2C := ⟨!![1, c; 0, 1], by rw [Matrix.det_fin_two_of]; ring⟩

def lo (c : ℂ) : SL2C := ⟨!![1, 0; c, 1], by rw [Matrix.det_fin_two_of]; ring⟩

theorem up_val (c : ℂ) : (up c : Matrix (Fin 2) (Fin 2) ℂ) = !![1, c; 0, 1] := rfl

theorem lo_val (c : ℂ) : (lo c : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; c, 1] := rfl

theorem zBoost_val (t : ℝ) : (zBoost t : Matrix (Fin 2) (Fin 2) ℂ) =
    !![((Real.exp (t / 2) : ℝ) : ℂ), 0; 0, ((Real.exp (-(t / 2)) : ℝ) : ℂ)] := rfl

theorem up_add (a b : ℂ) : up (a + b) = up a * up b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [up_val, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem lo_add (a b : ℂ) : lo (a + b) = lo a * lo b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lo_val, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem up_zero : up 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [up_val]

theorem lo_zero : lo 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lo_val]

theorem exp_half (t : ℝ) : ((Real.exp (t / 2) : ℝ) : ℂ) * (Real.exp (t / 2) : ℝ) = (Real.exp t : ℝ) := by
  rw [← Complex.ofReal_mul, ← Real.exp_add, add_halves]

theorem exp_half_neg (t : ℝ) :
    ((Real.exp (t / 2) : ℝ) : ℂ) * (Real.exp (-(t / 2)) : ℝ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]

theorem zBoost_zero : zBoost 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zBoost_val]

theorem zBoost_add (s t : ℝ) : zBoost (s + t) = zBoost s * zBoost t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [zBoost_val, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, add_div, Complex.exp_add, mul_comm]

theorem zBoost_up (t : ℝ) (c : ℂ) :
    zBoost t * up c * zBoost (-t) = up ((Real.exp t : ℝ) * c) := by
  ext i j
  have h1 := exp_half_neg t
  have h2 := exp_half t
  fin_cases i <;> fin_cases j <;>
    simp only [zBoost_val, up_val, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      neg_div, neg_neg, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_fin_one]
  · linear_combination h1
  · linear_combination c * h2
  · ring
  · linear_combination h1

theorem zBoost_lo (t : ℝ) (c : ℂ) :
    zBoost t * lo c * zBoost (-t) = lo ((Real.exp (-t) : ℝ) * c) := by
  ext i j
  have h1 := exp_half_neg t
  have h2 := exp_half (-t)
  rw [neg_div] at h2
  fin_cases i <;> fin_cases j <;>
    simp only [zBoost_val, lo_val, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      neg_div, neg_neg, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_fin_one]
  · linear_combination h1
  · ring
  · linear_combination c * h2
  · linear_combination h1

theorem zRot_pi : (zRotation Real.pi : Matrix (Fin 2) (Fin 2) ℂ) = !![-Complex.I, 0; 0, Complex.I] := by
  have h : Complex.exp ((Real.pi : ℂ) / 2 * Complex.I) = Complex.I := Complex.exp_pi_div_two_mul_I
  have h' : Complex.exp (-((Real.pi : ℂ) / 2 * Complex.I)) = -Complex.I := by
    rw [Complex.exp_neg, h, Complex.inv_I]
  show !![_, _; _, _] = _
  rw [h, h']

theorem zRot_up (c : ℂ) : zRotation Real.pi * up c = up (-c) * zRotation Real.pi := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, zRot_pi]
  fin_cases i <;> fin_cases j <;> simp [up_val, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

theorem zRot_lo (c : ℂ) : zRotation Real.pi * lo c = lo (-c) * zRotation Real.pi := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, zRot_pi]
  fin_cases i <;> fin_cases j <;> simp [lo_val, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

theorem zRot_boost (t : ℝ) : zRotation Real.pi * zBoost t = zBoost t * zRotation Real.pi := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, zRot_pi]
  fin_cases i <;> fin_cases j <;> simp [zBoost_val, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

theorem zRot_sq : zRotation Real.pi * zRotation Real.pi = -1 := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, zRot_pi]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem zBoost_eq (t : ℝ) : zBoost t = up (Real.exp (t / 2) : ℝ) * lo (-(Real.exp (-(t / 2)) : ℝ)) *
    up (Real.exp (t / 2) : ℝ) * (up (-1) * lo 1 * up (-1)) := by
  have h1 := exp_half_neg t
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [zBoost_val, up_val, lo_val, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_fin_one]
  · linear_combination (((Real.exp (t / 2) : ℝ) : ℂ)) * h1
  · linear_combination (-1 : ℂ) * h1
  · linear_combination (1 : ℂ) * h1
  · ring

theorem neg_one_eq : (-1 : SL2C) = up (-1) * lo 1 * up (-1) * (up (-1) * lo 1 * up (-1)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [up_val, lo_val, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem sl2_induction {p : SL2C → Prop} (hup : ∀ c, p (up c)) (hlo : ∀ c, p (lo c))
    (hmul : ∀ A B, p A → p B → p (A * B)) (A : SL2C) : p A := by
  have key : ∀ A : SL2C, (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0 → p A := by
    intro A hc
    have hdet : (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 - (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact A.2
    have h : A = up (((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 - 1) / (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0) * lo ((A : Matrix (Fin 2) (Fin 2) ℂ) 1 0) * up (((A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 - 1) / (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [up_val, lo_val, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.zero_eta, Fin.mk_one, Matrix.cons_val_fin_one]
      · field_simp; ring
      · field_simp; linear_combination (-1 : ℂ) * hdet
      · ring
      · field_simp; ring
    rw [h]
    exact hmul _ _ (hmul _ _ (hup _) (hlo _)) (hup _)
  by_cases hc : (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
  · have hdet : (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 - (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact A.2
    have hd : (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 := fun h => by simp [h, hc] at hdet
    have h : A = A * lo 1 * lo (-1) := by
      rw [mul_assoc, ← lo_add, add_neg_cancel, lo_zero, mul_one]
    rw [h]
    refine hmul _ _ (key _ ?_) (hlo _)
    show ((A * lo 1 : SL2C) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simpa [lo, hc] using hd
  · exact key A hc

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

theorem boost_add {ρ : SL2C →* 𝔸} {b : ℂ → 𝔸} (hb : Differentiable ℂ b)
    (hρ : ∀ t : ℝ, b t = ρ (zBoost t)) (s u : ℂ) : b (s + u) = b s * b u := by
  have h1 : ∀ (t : ℝ) (u : ℂ), b (t + u) = b t * b u := fun t u =>
    congrFun (eq_of_eq_on_real (f := fun u => b (t + u)) (g := fun u => b t * b u)
      (hb.comp (differentiable_id.const_add _)) (hb.const_mul _) fun v => by
        rw [← Complex.ofReal_add, hρ, hρ, hρ, zBoost_add, map_mul]) u
  exact congrFun (eq_of_eq_on_real (f := fun s => b (s + u)) (g := fun s => b s * b u)
      (hb.comp (differentiable_id.add_const _)) (hb.mul_const _) fun t => h1 t u) s

omit [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] in
theorem boost_zero {ρ : SL2C →* 𝔸} {b : ℂ → 𝔸} (hρ : ∀ t : ℝ, b t = ρ (zBoost t)) : b 0 = 1 := by
  have := hρ 0
  rwa [zBoost_zero, map_one, Complex.ofReal_zero] at this

theorem boost_neg {ρ : SL2C →* 𝔸} {b : ℂ → 𝔸} (hb : Differentiable ℂ b)
    (hρ : ∀ t : ℝ, b t = ρ (zBoost t)) (t : ℝ) : b (-t) * b t = 1 := by
  rw [← boost_add hb hρ, neg_add_cancel, boost_zero hρ]

theorem up_generator {ρ : SL2C →* 𝔸} {b : ℂ → 𝔸} (hb : Differentiable ℂ b)
    (hρ : ∀ t : ℝ, b t = ρ (zBoost t)) (c : ℂ) :
    ∃ X : 𝔸, (∀ y : ℝ, ρ (up (y * c)) = NormedSpace.exp ((y : ℂ) • X)) ∧
      ∀ (s : ℂ) (y : ℂ), b s * NormedSpace.exp (y • X) * b (-s) =
        NormedSpace.exp ((Complex.exp s * y) • X) := by
  have h := exists_generator hb (boost_neg hb hρ) (h := fun y : ℝ => ρ (up (y * c)))
    (by simp [up_zero]) (fun x y => by
      rw [← map_mul, ← up_add, ← add_mul, Complex.ofReal_add]) 1 one_ne_zero (fun t y => by
      rw [← Complex.ofReal_neg, hρ, hρ, ← map_mul, ← map_mul, zBoost_up, one_mul, ← mul_assoc,
        Complex.ofReal_mul])
  simpa using h

theorem lo_generator {ρ : SL2C →* 𝔸} {b : ℂ → 𝔸} (hb : Differentiable ℂ b)
    (hρ : ∀ t : ℝ, b t = ρ (zBoost t)) (c : ℂ) :
    ∃ X : 𝔸, (∀ y : ℝ, ρ (lo (y * c)) = NormedSpace.exp ((y : ℂ) • X)) ∧
      ∀ (s : ℂ) (y : ℂ), b s * NormedSpace.exp (y • X) * b (-s) =
        NormedSpace.exp ((Complex.exp (-s) * y) • X) := by
  have h := exists_generator hb (boost_neg hb hρ) (h := fun y : ℝ => ρ (lo (y * c)))
    (by simp [lo_zero]) (fun x y => by
      rw [← map_mul, ← lo_add, ← add_mul, Complex.ofReal_add]) (-1) (by norm_num) (fun t y => by
      rw [← Complex.ofReal_neg, hρ, hρ, ← map_mul, ← map_mul, zBoost_lo, neg_one_mul, ← mul_assoc,
        Complex.ofReal_mul])
  simpa using h

theorem boost_two_pi {ρ : SL2C →* 𝔸} {b : ℂ → 𝔸} (hb : Differentiable ℂ b)
    (hρ : ∀ t : ℝ, b t = ρ (zBoost t)) : b (2 * Real.pi * Complex.I) = ρ (-1) := by
  obtain ⟨X, hX, -⟩ := up_generator hb hρ 1
  obtain ⟨Y, hY, -⟩ := lo_generator hb hρ 1
  have hexp : ∀ Z : 𝔸, Differentiable ℂ fun z : ℂ => NormedSpace.exp (z • Z) := fun Z z =>
    (hasDerivAt_exp_smul_const (𝕂 := ℂ) Z z).differentiableAt
  have hhalf : Differentiable ℂ fun s : ℂ => Complex.exp (s / 2) :=
    Complex.differentiable_exp.comp (differentiable_id.div_const 2)
  have hhalf' : Differentiable ℂ fun s : ℂ => -Complex.exp (-(s / 2)) :=
    (Complex.differentiable_exp.comp (differentiable_id.div_const 2).neg).neg
  have h := congrFun (eq_of_eq_on_real (f := b)
    (g := fun s => NormedSpace.exp (Complex.exp (s / 2) • X) *
      NormedSpace.exp ((-Complex.exp (-(s / 2))) • Y) * NormedSpace.exp (Complex.exp (s / 2) • X) *
        ρ (up (-1) * lo 1 * up (-1))) hb
      (((((hexp X).comp hhalf).mul ((hexp Y).comp hhalf')).mul ((hexp X).comp hhalf)).mul_const _)
      fun t => by
        have h1 := hX (Real.exp (t / 2))
        have h2 := hY (-Real.exp (-(t / 2)))
        rw [mul_one] at h1 h2
        rw [hρ, zBoost_eq, map_mul, map_mul, map_mul, h1, ← Complex.ofReal_neg, h2]
        push_cast
        rfl) (2 * Real.pi * Complex.I)
  have h3 : Complex.exp (2 * Real.pi * Complex.I / 2) = -1 := by
    rw [mul_assoc, mul_div_cancel_left₀ _ two_ne_zero, Complex.exp_pi_mul_I]
  have h4 : Complex.exp (-(2 * Real.pi * Complex.I / 2)) = -1 := by
    rw [Complex.exp_neg, h3]; norm_num
  have h1 := hX (-1)
  have h2 := hY 1
  rw [mul_one] at h1 h2
  push_cast at h1 h2
  rw [h]
  simp only [h3, h4, neg_neg]
  rw [← h1, ← h2, neg_one_eq]
  simp only [map_mul]

def pctOp (ρ : SL2C →* 𝔸) (b : ℂ → 𝔸) : 𝔸 := b (Real.pi * Complex.I) * ρ (zRotation Real.pi)

theorem pctOp_comm {ρ : SL2C →* 𝔸} {b : ℂ → 𝔸} (hb : Differentiable ℂ b)
    (hρ : ∀ t : ℝ, b t = ρ (zBoost t)) (A : SL2C) : pctOp ρ b * ρ A = ρ A * pctOp ρ b := by
  have hs : b (-(Real.pi * Complex.I)) * b (Real.pi * Complex.I) = 1 := by
    rw [← boost_add hb hρ, neg_add_cancel, boost_zero hρ]
  have hc : ∀ {x y : 𝔸}, b (Real.pi * Complex.I) * x * b (-(Real.pi * Complex.I)) = y →
      b (Real.pi * Complex.I) * x = y * b (Real.pi * Complex.I) := fun {x y} h => by
    rw [← h, mul_assoc _ _ (b (Real.pi * Complex.I)), hs, mul_one]
  induction A using sl2_induction with
  | hup c =>
    obtain ⟨X, hX, hb'⟩ := up_generator hb hρ c
    have h1 := hc (hb' (Real.pi * Complex.I) (-1))
    rw [Complex.exp_pi_mul_I] at h1
    have h2 := hX (-1)
    have h3 := hX 1
    push_cast at h2 h3
    rw [show (-1 : ℂ) * -1 = 1 by norm_num, ← h2, ← h3, neg_one_mul, one_mul] at h1
    rw [pctOp, mul_assoc, ← map_mul, zRot_up, map_mul, ← mul_assoc, h1, mul_assoc]
  | hlo c =>
    obtain ⟨X, hX, hb'⟩ := lo_generator hb hρ c
    have h1 := hc (hb' (Real.pi * Complex.I) (-1))
    rw [Complex.exp_neg, Complex.exp_pi_mul_I] at h1
    have h2 := hX (-1)
    have h3 := hX 1
    push_cast at h2 h3
    rw [show ((-1 : ℂ))⁻¹ * -1 = 1 by norm_num, ← h2, ← h3, neg_one_mul, one_mul] at h1
    rw [pctOp, mul_assoc, ← map_mul, zRot_lo, map_mul, ← mul_assoc, h1, mul_assoc]
  | hmul A B hA hB => rw [map_mul, ← mul_assoc, hA, mul_assoc, hB, mul_assoc]

theorem pctOp_sq {ρ : SL2C →* 𝔸} {b : ℂ → 𝔸} (hb : Differentiable ℂ b)
    (hρ : ∀ t : ℝ, b t = ρ (zBoost t)) : pctOp ρ b * pctOp ρ b = 1 := by
  have h1 : ρ (zRotation Real.pi) * b (Real.pi * Complex.I) =
      b (Real.pi * Complex.I) * ρ (zRotation Real.pi) :=
    congrFun (eq_of_eq_on_real (f := fun s => ρ (zRotation Real.pi) * b s)
      (g := fun s => b s * ρ (zRotation Real.pi)) (hb.const_mul _) (hb.mul_const _) fun t => by
        rw [hρ, ← map_mul, ← map_mul, zRot_boost]) _
  calc pctOp ρ b * pctOp ρ b = b (Real.pi * Complex.I) *
        (ρ (zRotation Real.pi) * b (Real.pi * Complex.I)) * ρ (zRotation Real.pi) := by
        rw [pctOp]; noncomm_ring
    _ = b (Real.pi * Complex.I) * b (Real.pi * Complex.I) *
        (ρ (zRotation Real.pi) * ρ (zRotation Real.pi)) := by rw [h1]; noncomm_ring
    _ = b (2 * Real.pi * Complex.I) * ρ (-1) := by
        rw [← boost_add hb hρ, ← map_mul, zRot_sq]
        congr 2
        ring
    _ = 1 := by rw [boost_two_pi hb hρ, ← map_mul, neg_mul_neg, one_mul, map_one]

theorem boost_neg_pi {ρ : SL2C →* 𝔸} {b : ℂ → 𝔸} (hb : Differentiable ℂ b)
    (hρ : ∀ t : ℝ, b t = ρ (zBoost t)) (h1 : ρ (-1) = 1) :
    b (-(Real.pi * Complex.I)) = b (Real.pi * Complex.I) := by
  have h := boost_add hb hρ (-(Real.pi * Complex.I)) (2 * Real.pi * Complex.I)
  rw [boost_two_pi hb hρ, h1, mul_one] at h
  rw [← h]
  congr 1
  ring

end PhysProof.PCT
