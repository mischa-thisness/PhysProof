import PhysProof.Physics.QFT.Reconstruction.BorchersSpace
import PhysProof.Physics.QFT.Reconstruction.ContinuationData
import PhysProof.Physics.QFT.Reconstruction.SchwingerBridge
import PhysProof.Physics.QFT.Reconstruction.SpinMatrices
import OSReconstruction.ComplexLieGroups.LorentzLieGroup
import OSReconstruction.PhysProofBridge.BoostFlow
import OSReconstruction.PhysProofBridge.ConeDuality
import OSReconstruction.PhysProofBridge.ConeTransport
import OSReconstruction.PhysProofBridge.Generators
import OSReconstruction.PhysProofBridge.StageDerivative
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIFlatWickMovingSlice
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIForwardTubeBoundaryIdentification
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIOrderedProductReducedSupport
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIITimeDomainGeometry
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanReducedForwardTubeControl

/-! Lorentz Covariance on the Tube — Euclidean rotations of tensor fields continue to boosts, by the differential equations of the generators, and the spectrum lies in the forward cone. -/

noncomputable section

open Matrix PhysProof.OSSchwartz

namespace PhysProof.Bridge

def axisMatrix (a : Fin 3) (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  match a with
  | 0 => !![(c : ℂ), s; s, c]
  | 1 => !![(c : ℂ), -(s * Complex.I); s * Complex.I, c]
  | 2 => !![(c : ℂ) + s, 0; 0, (c : ℂ) - s]

theorem det_axisMatrix (a : Fin 3) {c s : ℝ} (h : c ^ 2 - s ^ 2 = 1) :
    (axisMatrix a c s).det = 1 := by
  have h' : (c : ℂ) ^ 2 - (s : ℂ) ^ 2 = 1 := by exact_mod_cast h
  fin_cases a <;> simp only [axisMatrix, det_fin_two_of]
  · linear_combination h'
  · linear_combination h' + (s : ℂ) ^ 2 * Complex.I_sq
  · linear_combination h'

def axisBoost (a : Fin 3) (t : ℝ) : SL2C :=
  ⟨axisMatrix a (Real.cosh (t / 2)) (Real.sinh (t / 2)),
    det_axisMatrix a (Real.cosh_sq_sub_sinh_sq _)⟩

theorem sl2c_matrix_axis (A : SL2C) (a : Fin 3) {c s : ℝ} (hA : A.val = axisMatrix a c s)
    (h : c ^ 2 - s ^ 2 = 1) :
    sl2cToLorentzMatrix A = 1 +
      (2 * s * c) • (Matrix.single 0 a.succ 1 + Matrix.single a.succ 0 (1 : ℝ)) +
      (c ^ 2 + s ^ 2 - 1) • (Matrix.single 0 0 1 + Matrix.single a.succ a.succ (1 : ℝ)) := by
  ext μ ν
  fin_cases a <;> fin_cases μ <;> fin_cases ν <;>
    simp [sl2cToLorentzMatrix, fromHermitian2, toHermitian2, sl2cAct, hA, axisMatrix,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;> linarith [h]

theorem lorentz_axisBoost (a : Fin 3) (t : ℝ) :
    (sl2c_to_lorentz (axisBoost a t)).val = LorentzLieGroup.planarBoost 3 a t := by
  have h1 : Real.cosh t = Real.cosh (t / 2) ^ 2 + Real.sinh (t / 2) ^ 2 := by
    rw [← Real.cosh_two_mul]; ring_nf
  have h2 : Real.sinh t = 2 * Real.sinh (t / 2) * Real.cosh (t / 2) := by
    rw [← Real.sinh_two_mul]; ring_nf
  rw [LorentzLieGroup.planarBoost, h1, h2]
  exact sl2c_matrix_axis _ a rfl (Real.cosh_sq_sub_sinh_sq _)

def boostGroup : Subgroup SL2C := Subgroup.closure (Set.range fun p : Fin 3 × ℝ => axisBoost p.1 p.2)

theorem mem_of_axisMatrix (A : SL2C) (a : Fin 3) {c s : ℝ} (hA : A.val = axisMatrix a c s)
    (h : c ^ 2 - s ^ 2 = 1) (hc : 0 < c) : A ∈ boostGroup := by
  have hs : 0 < c + s := by nlinarith
  have hi : (c + s)⁻¹ = c - s := inv_eq_of_mul_eq_one_right (by linarith)
  refine Subgroup.subset_closure ⟨(a, 2 * Real.log (c + s)), Subtype.ext ?_⟩
  change axisMatrix a (Real.cosh (2 * Real.log (c + s) / 2)) (Real.sinh (2 * Real.log (c + s) / 2)) = _
  rw [mul_div_cancel_left₀ _ two_ne_zero, Real.cosh_log hs, Real.sinh_log hs, hi, hA]
  congr 1 <;> ring

def upper (x : ℂ) : SL2C := ⟨!![1, x; 0, 1], by simp⟩

def lower (x : ℂ) : SL2C := ⟨!![1, 0; x, 1], by simp⟩

def dilation {p q : ℝ} (h : p * q = 1) : SL2C :=
  ⟨!![(p : ℂ), 0; 0, (q : ℂ)], by
    rw [det_fin_two_of, ← Complex.ofReal_mul, h]
    simp⟩

theorem dilation_mem {p q : ℝ} (hp : 0 < p) (h : p * q = 1) : dilation h ∈ boostGroup := by
  have hq : 0 < q := pos_of_mul_pos_right (h ▸ one_pos) hp.le
  refine mem_of_axisMatrix _ 2 (c := (p + q) / 2) (s := (p - q) / 2) ?_ (by linarith) (by positivity)
  simp only [dilation, axisMatrix]
  push_cast
  congr 3 <;> ring_nf

theorem upper_add (x y : ℂ) : upper x * upper y = upper (x + y) := by
  apply Subtype.ext
  change !![1, x; 0, 1] * !![1, y; 0, 1] = (!![1, x + y; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ)
  simp [add_comm]

theorem lower_add (x y : ℂ) : lower x * lower y = lower (x + y) := by
  apply Subtype.ext
  change !![1, 0; x, 1] * !![1, 0; y, 1] = (!![1, 0; x + y, 1] : Matrix (Fin 2) (Fin 2) ℂ)
  simp

def crossing (a : Fin 3) {p q r s : ℝ} (h : p * q = 1) (h' : r * s = 1) : SL2C :=
  ⟨axisMatrix a (5 / 4) (3 / 4), det_axisMatrix a (by norm_num)⟩ * dilation h *
    ⟨axisMatrix a (13 / 12) (-5 / 12), det_axisMatrix a (by norm_num)⟩ * dilation h'

theorem crossing_mem (a : Fin 3) {p q r s : ℝ} (h : p * q = 1) (h' : r * s = 1) (hp : 0 < p)
    (hr : 0 < r) : crossing a h h' ∈ boostGroup :=
  mul_mem (mul_mem (mul_mem (mem_of_axisMatrix _ a rfl (by norm_num) (by norm_num))
    (dilation_mem hp h)) (mem_of_axisMatrix _ a rfl (by norm_num) (by norm_num)))
    (dilation_mem hr h')

theorem mat_eq {a b c d a' b' c' d' : ℂ} (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') :
    !![a, b; c, d] = !![a', b'; c', d'] := by rw [h1, h2, h3, h4]

theorem crossing_eq {p q : ℝ} (h : p * q = 1) (h2 : 39 * p ^ 2 = 25) :
    crossing 0 h (show (9 / 5 * p) * (5 / 9 * q) = 1 by linarith) = upper (56 / 135) ∧
    crossing 1 h (show (9 / 5 * p) * (5 / 9 * q) = 1 by linarith) =
      upper (56 / 135 * -Complex.I) ∧
    crossing 0 (show q * p = 1 by linarith) (show (5 / 9 * q) * (9 / 5 * p) = 1 by linarith) =
      lower (56 / 135) ∧
    crossing 1 (show q * p = 1 by linarith) (show (5 / 9 * q) * (9 / 5 * p) = 1 by linarith) =
      lower (56 / 135 * Complex.I) := by
  have h3 : 25 * q ^ 2 = 39 := by linear_combination (-q ^ 2) * h2 + 39 * (p * q + 1) * h
  have hc : (p : ℂ) * q = 1 := by exact_mod_cast h
  have hp : (39 : ℂ) * (p : ℂ) ^ 2 = 25 := by exact_mod_cast h2
  have hq : (25 : ℂ) * (q : ℂ) ^ 2 = 39 := by exact_mod_cast h3
  have hI := Complex.I_sq
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · change axisMatrix 0 _ _ * !![_, _; _, _] * axisMatrix 0 _ _ * !![_, _; _, _] = !![_, _; _, _]
    simp only [axisMatrix, Matrix.mul_fin_two]
    push_cast
    exact mat_eq (by linear_combination 1 / 16 * hp - 9 / 16 * hc) (by linear_combination 13 / 720 * hq - 125 / 432 * hc) (by linear_combination 351 / 9360 * hp - 15 / 16 * hc) (by linear_combination 13 / 432 * hq - 25 / 144 * hc)
  · change axisMatrix 1 _ _ * !![_, _; _, _] * axisMatrix 1 _ _ * !![_, _; _, _] = !![_, _; _, _]
    simp only [axisMatrix, Matrix.mul_fin_two]
    push_cast
    exact mat_eq (by linear_combination 1 / 16 * hp - 9 / 16 * hc + 9 / 16 * p * q * hI) (by linear_combination (-(13 / 720) * Complex.I) * hq + (125 / 432 * Complex.I) * hc) (by linear_combination (351 / 9360 * Complex.I) * hp - (15 / 16 * Complex.I) * hc) (by linear_combination 13 / 432 * hq - 25 / 144 * hc + 25 / 144 * p * q * hI)
  · change axisMatrix 0 _ _ * !![_, _; _, _] * axisMatrix 0 _ _ * !![_, _; _, _] = !![_, _; _, _]
    simp only [axisMatrix, Matrix.mul_fin_two]
    push_cast
    exact mat_eq (by linear_combination 13 / 432 * hq - 25 / 144 * hc) (by linear_combination 351 / 9360 * hp - 15 / 16 * hc) (by linear_combination 13 / 720 * hq - 125 / 432 * hc) (by linear_combination 1 / 16 * hp - 9 / 16 * hc)
  · change axisMatrix 1 _ _ * !![_, _; _, _] * axisMatrix 1 _ _ * !![_, _; _, _] = !![_, _; _, _]
    simp only [axisMatrix, Matrix.mul_fin_two]
    push_cast
    exact mat_eq (by linear_combination 13 / 432 * hq - 25 / 144 * hc + 25 / 144 * p * q * hI) (by linear_combination (-(351 / 9360) * Complex.I) * hp + (15 / 16 * Complex.I) * hc) (by linear_combination (13 / 720 * Complex.I) * hq - (125 / 432 * Complex.I) * hc) (by linear_combination 1 / 16 * hp - 9 / 16 * hc + 9 / 16 * p * q * hI)

theorem upper_scale {w : ℂ} (hw : upper w ∈ boostGroup) (r : ℝ) : upper (r * w) ∈ boostGroup := by
  have key : ∀ r : ℝ, 0 < r → upper (r * w) ∈ boostGroup := fun r hr => by
    have hs := Real.sqrt_pos.mpr hr
    have h1 : √r * (√r)⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
    have h2 : (√r)⁻¹ * √r = 1 := inv_mul_cancel₀ hs.ne'
    have h3 : dilation h1 * upper w * dilation h2 = upper (r * w) := by
      apply Subtype.ext
      change !![_, _; _, _] * !![_, _; _, _] * !![_, _; _, _] = !![_, _; _, _]
      have h4 : ((√r : ℝ) : ℂ) * ((√r)⁻¹ : ℝ) = 1 := by exact_mod_cast h1
      have h5 : ((√r : ℝ) : ℂ) * (√r : ℝ) = r := by exact_mod_cast Real.mul_self_sqrt hr.le
      simp only [Matrix.mul_fin_two]
      exact mat_eq (by linear_combination h4) (by linear_combination w * h5) (by ring)
        (by linear_combination h4)
    exact h3 ▸ mul_mem (mul_mem (dilation_mem hs h1) hw) (dilation_mem (inv_pos.mpr hs) h2)
  rcases lt_trichotomy r 0 with hr | hr | hr
  · have h1 : upper ((-r : ℝ) * w) * upper (r * w) = 1 := by
      rw [upper_add]
      apply Subtype.ext
      change !![1, _; 0, 1] = (1 : Matrix (Fin 2) (Fin 2) ℂ)
      rw [Matrix.one_fin_two]
      exact mat_eq rfl (by push_cast; ring) rfl rfl
    rw [← inv_eq_of_mul_eq_one_right h1]
    exact inv_mem (key _ (neg_pos.mpr hr))
  · have h1 : upper (r * w) = 1 := by
      apply Subtype.ext
      change !![1, _; 0, 1] = (1 : Matrix (Fin 2) (Fin 2) ℂ)
      rw [Matrix.one_fin_two]
      exact mat_eq rfl (by rw [hr]; simp) rfl rfl
    exact h1 ▸ one_mem _
  · exact key r hr

theorem lower_scale {w : ℂ} (hw : lower w ∈ boostGroup) (r : ℝ) : lower (r * w) ∈ boostGroup := by
  have key : ∀ r : ℝ, 0 < r → lower (r * w) ∈ boostGroup := fun r hr => by
    have hs := Real.sqrt_pos.mpr hr
    have h1 : √r * (√r)⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
    have h2 : (√r)⁻¹ * √r = 1 := inv_mul_cancel₀ hs.ne'
    have h3 : dilation h2 * lower w * dilation h1 = lower (r * w) := by
      apply Subtype.ext
      change !![_, _; _, _] * !![_, _; _, _] * !![_, _; _, _] = !![_, _; _, _]
      have h4 : ((√r : ℝ) : ℂ) * ((√r)⁻¹ : ℝ) = 1 := by exact_mod_cast h1
      have h5 : ((√r : ℝ) : ℂ) * (√r : ℝ) = r := by exact_mod_cast Real.mul_self_sqrt hr.le
      simp only [Matrix.mul_fin_two]
      exact mat_eq (by linear_combination h4) (by ring) (by linear_combination w * h5)
        (by linear_combination h4)
    exact h3 ▸ mul_mem (mul_mem (dilation_mem (inv_pos.mpr hs) h2) hw) (dilation_mem hs h1)
  rcases lt_trichotomy r 0 with hr | hr | hr
  · have h1 : lower ((-r : ℝ) * w) * lower (r * w) = 1 := by
      rw [lower_add]
      apply Subtype.ext
      change !![1, 0; _, 1] = (1 : Matrix (Fin 2) (Fin 2) ℂ)
      rw [Matrix.one_fin_two]
      exact mat_eq rfl rfl (by push_cast; ring) rfl
    rw [← inv_eq_of_mul_eq_one_right h1]
    exact inv_mem (key _ (neg_pos.mpr hr))
  · have h1 : lower (r * w) = 1 := by
      apply Subtype.ext
      change !![1, 0; _, 1] = (1 : Matrix (Fin 2) (Fin 2) ℂ)
      rw [Matrix.one_fin_two]
      exact mat_eq rfl rfl (by rw [hr]; simp) rfl
    exact h1 ▸ one_mem _
  · exact key r hr

theorem upper_lower_mem (x : ℂ) : upper x ∈ boostGroup ∧ lower x ∈ boostGroup := by
  obtain ⟨p, hp, h2⟩ : ∃ p : ℝ, 0 < p ∧ 39 * p ^ 2 = 25 :=
    ⟨√(25 / 39), by positivity, by rw [Real.sq_sqrt (by positivity)]; norm_num⟩
  have h : p * p⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  have hq := inv_pos.mpr hp
  obtain ⟨e1, e2, e3, e4⟩ := crossing_eq h h2
  have m1 := upper_scale (e1 ▸ crossing_mem _ _ _ hp (by positivity)) (135 / 56 * x.re)
  have m2 := upper_scale (e2 ▸ crossing_mem _ _ _ hp (by positivity)) (-(135 / 56 * x.im))
  have m3 := lower_scale (e3 ▸ crossing_mem _ _ _ hq (by positivity)) (135 / 56 * x.re)
  have m4 := lower_scale (e4 ▸ crossing_mem _ _ _ hq (by positivity)) (135 / 56 * x.im)
  have hx := Complex.re_add_im x
  constructor
  · have m := mul_mem m1 m2
    rw [upper_add] at m
    convert m using 2
    push_cast
    linear_combination -hx
  · have m := mul_mem m3 m4
    rw [lower_add] at m
    convert m using 2
    push_cast
    linear_combination -hx

theorem mem_of_lower_ne {A : SL2C} (h : A.val 1 0 ≠ 0) : A ∈ boostGroup := by
  have hd : A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact A.2
  have hA : upper ((A.val 0 0 - 1) / A.val 1 0) * lower (A.val 1 0) *
      upper ((A.val 1 1 - 1) / A.val 1 0) = A := by
    refine Subtype.ext (Eq.trans ?_ (Matrix.eta_fin_two A.val).symm)
    change !![1, _; 0, 1] * !![1, 0; _, 1] * !![1, _; 0, 1] = !![_, _; _, _]
    simp only [Matrix.mul_fin_two]
    refine mat_eq ?_ ?_ ?_ ?_
    · field_simp; ring
    · field_simp; linear_combination hd
    · ring
    · field_simp; ring
  exact hA ▸ mul_mem (mul_mem (upper_lower_mem _).1 (upper_lower_mem _).2) (upper_lower_mem _).1

theorem mem_boostGroup (A : SL2C) : A ∈ boostGroup := by
  by_cases h : A.val 1 0 = 0
  · have hd : A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0 = 1 := by
      rw [← Matrix.det_fin_two]
      exact A.2
    have h1 : (A * lower 1).val 1 0 ≠ 0 := by
      have h2 : (A * lower 1).val 1 0 = A.val 1 0 * 1 + A.val 1 1 * 1 := by
        change ((A.val : Matrix (Fin 2) (Fin 2) ℂ) * (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℂ)) 1 0 = _
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [h2, h]
      intro h3
      rw [h] at hd
      simp only [mul_one, zero_add] at h3
      rw [h3] at hd
      simp at hd
    exact (Subgroup.mul_mem_cancel_right _ (upper_lower_mem 1).2).mp (mem_of_lower_ne h1)
  · exact mem_of_lower_ne h

theorem axisBoost_inv (a : Fin 3) (t : ℝ) : (axisBoost a t)⁻¹ = axisBoost a (-t) := by
  refine inv_eq_of_mul_eq_one_right (Subtype.ext ?_)
  have h := Real.cosh_sq_sub_sinh_sq (t / 2)
  have h' : (Real.cosh (t / 2) : ℂ) ^ 2 - (Real.sinh (t / 2) : ℂ) ^ 2 = 1 := by exact_mod_cast h
  change axisMatrix a _ _ * axisMatrix a _ _ = 1
  rw [neg_div, Real.cosh_neg, Real.sinh_neg, Matrix.one_fin_two]
  have hI := Complex.I_sq
  fin_cases a <;> simp only [axisMatrix, Matrix.mul_fin_two, Complex.ofReal_neg]
  · exact mat_eq (by linear_combination h') (by ring) (by ring) (by linear_combination h')
  · exact mat_eq (by linear_combination h' + (Real.sinh (t / 2) : ℂ) ^ 2 * hI) (by ring) (by ring)
      (by linear_combination h' + (Real.sinh (t / 2) : ℂ) ^ 2 * hI)
  · exact mat_eq (by linear_combination h') (by ring) (by ring) (by linear_combination h')

theorem boost_induction {P : SL2C → Prop} (hb : ∀ a t, P (axisBoost a t))
    (hm : ∀ A B, P A → P B → P (A * B)) (A : SL2C) : P A := by
  have h1 : P 1 := by
    have h : axisBoost 0 0 = 1 := by
      apply Subtype.ext
      change !![_, _; _, _] = (1 : Matrix (Fin 2) (Fin 2) ℂ)
      rw [Matrix.one_fin_two]
      exact mat_eq (by simp) (by simp) (by simp) (by simp)
    exact h ▸ hb 0 0
  refine Subgroup.closure_induction'' (p := fun A _ => P A) ?_ ?_ h1 (fun A B _ _ => hm A B)
    (mem_boostGroup A)
  · rintro _ ⟨x, rfl⟩
    exact hb _ _
  · rintro _ ⟨x, rfl⟩
    exact axisBoost_inv _ _ ▸ hb _ _

end PhysProof.Bridge

end

noncomputable section

open Matrix PhysProof.OSSchwartz PhysProof.Spin

namespace PhysProof.Bridge

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

def wordRep (T : TensorType ι) (Λ : Mat ℂ) (α β : Fin n → ι) : ℂ :=
  ∏ i, lorentzRep T Λ (α i) (β i)

theorem wordRep_mul (T : TensorType ι) {Λ Λ' : Mat ℂ} (h : IsLorentz Λ) (h' : IsLorentz Λ')
    (α γ : Fin n → ι) :
    wordRep T (Λ * Λ') α γ = ∑ β, wordRep T Λ α β * wordRep T Λ' β γ := by
  simp only [wordRep, lorentzRep_mul T h h', Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum fun i j => lorentzRep T Λ (α i) j * lorentzRep T Λ' j (γ i)

theorem wordRep_one (T : TensorType ι) (α β : Fin n → ι) :
    wordRep T 1 α β = if α = β then 1 else 0 := by
  rw [wordRep, lorentzRep_one]
  by_cases h : α = β
  · subst h
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

def cBoost (a : Fin 3) (z : ℂ) : Mat ℂ :=
  1 + Complex.sinh z • (Matrix.single 0 a.succ 1 + Matrix.single a.succ 0 (1 : ℂ)) +
    (Complex.cosh z - 1) • (Matrix.single 0 0 1 + Matrix.single a.succ a.succ (1 : ℂ))

theorem complexify_planarBoost (a : Fin 3) (t : ℝ) :
    complexify (LorentzLieGroup.planarBoost 3 a t) = cBoost a t := by
  ext μ ν
  fin_cases a <;> fin_cases μ <;> fin_cases ν <;>
    simp [complexify, LorentzLieGroup.planarBoost, cBoost]

theorem cBoost_zero (a : Fin 3) : cBoost a 0 = 1 := by simp [cBoost]

theorem cBoost_add (a : Fin 3) (z w : ℂ) : cBoost a (z + w) = cBoost a z * cBoost a w := by
  ext μ ν
  fin_cases a <;> fin_cases μ <;> fin_cases ν <;>
    simp [cBoost, Matrix.mul_apply, Fin.sum_univ_four, Complex.cosh_add, Complex.sinh_add] <;> ring

theorem cBoost_entries (z : ℂ) :
    cBoost 0 z = !![Complex.cosh z, Complex.sinh z, 0, 0; Complex.sinh z, Complex.cosh z, 0, 0;
      0, 0, 1, 0; 0, 0, 0, 1] ∧
    cBoost 1 z = !![Complex.cosh z, 0, Complex.sinh z, 0; 0, 1, 0, 0;
      Complex.sinh z, 0, Complex.cosh z, 0; 0, 0, 0, 1] ∧
    cBoost 2 z = !![Complex.cosh z, 0, 0, Complex.sinh z; 0, 1, 0, 0; 0, 0, 1, 0;
      Complex.sinh z, 0, 0, Complex.cosh z] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext μ ν <;> fin_cases μ <;> fin_cases ν <;> simp [cBoost]

theorem isLorentz_cBoost (a : Fin 3) (z : ℂ) : IsLorentz (cBoost a z) := by
  have h := Complex.cosh_sq_sub_sinh_sq z
  refine ⟨?_, ?_⟩
  · rw [complexify_metric]
    ext μ ν
    fin_cases a <;> fin_cases μ <;> fin_cases ν <;>
      simp [cBoost, reflectionMatrix, Matrix.mul_apply, Fin.sum_univ_four, diagonal_apply] <;>
      first | linear_combination -h | linear_combination h | ring
  · obtain ⟨h0, h1, h2⟩ := cBoost_entries z
    fin_cases a
    · exact h0 ▸ by simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]; linear_combination h
    · exact h1 ▸ by simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]; linear_combination h
    · exact h2 ▸ by simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]; linear_combination h

theorem differentiable_wordRep (T : TensorType ι) (a : Fin 3) (α β : Fin n → ι) :
    Differentiable ℂ fun z => wordRep T (cBoost a z) α β := by
  obtain ⟨p, hp⟩ := lorentzRep_polynomial T
  have hd : ∀ i j, Differentiable ℂ fun z => cBoost a z i j := fun i j => by
    simp only [cBoost, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  refine Differentiable.fun_finsetProd fun i _ => ?_
  simp only [hp]
  exact fun z => differentiableAt_eval (fun i j => hd i j z) (p _ _)

def boostGen (T : TensorType ι) (a : Fin 3) (α β : Fin n → ι) : ℂ :=
  deriv (fun z => wordRep T (cBoost a z) α β) 0

theorem hasDerivAt_boostGen (T : TensorType ι) (a : Fin 3) (α β : Fin n → ι) {w : ℂ} (hw : w = 0) :
    HasDerivAt (fun z => wordRep T (cBoost a z) α β) (boostGen T a α β) w :=
  hw ▸ (differentiable_wordRep T a α β 0).hasDerivAt

theorem hasDerivAt_wordRep (T : TensorType ι) (a : Fin 3) (α γ : Fin n → ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ => wordRep T (cBoost a s) α γ)
      (∑ β, wordRep T (cBoost a t) α β * boostGen T a β γ) t := by
  have h1 : (fun z : ℂ => wordRep T (cBoost a z) α γ) =
      fun z => ∑ β, wordRep T (cBoost a t) α β * wordRep T (cBoost a (z - t)) β γ := by
    funext z
    rw [← wordRep_mul T (isLorentz_cBoost a _) (isLorentz_cBoost a _), ← cBoost_add]
    simp
  have h2 : HasDerivAt (fun z : ℂ => wordRep T (cBoost a z) α γ)
      (∑ β, wordRep T (cBoost a t) α β * boostGen T a β γ) (t : ℂ) := by
    rw [h1]
    refine HasDerivAt.fun_sum fun β _ => HasDerivAt.const_mul _ ?_
    exact HasDerivAt.comp_sub_const (t : ℂ) (t : ℂ) (hasDerivAt_boostGen T a β γ (sub_self _))
  exact h2.comp_ofReal

def planarRot (a : Fin 3) (θ : ℝ) : Mat ℝ :=
  1 + Real.sin θ • (Matrix.single 0 a.succ 1 - Matrix.single a.succ 0 (1 : ℝ)) +
    (Real.cos θ - 1) • (Matrix.single 0 0 1 + Matrix.single a.succ a.succ (1 : ℝ))

theorem planarRot_neg_mul (a : Fin 3) (θ : ℝ) : planarRot a (-θ) * planarRot a θ = 1 := by
  have h := Real.sin_sq_add_cos_sq θ
  ext μ ν
  fin_cases a <;> fin_cases μ <;> fin_cases ν <;>
    simp [planarRot, Matrix.mul_apply, Fin.sum_univ_four] <;>
    first | linear_combination h | ring

theorem planarRot_transpose (a : Fin 3) (θ : ℝ) : (planarRot a θ)ᵀ = planarRot a (-θ) := by
  ext μ ν
  fin_cases a <;> fin_cases μ <;> fin_cases ν <;> simp [planarRot]

def rotElement (a : Fin 3) (θ : ℝ) : Rotation :=
  ⟨planarRot a θ, by
    rw [Matrix.mem_orthogonalGroup_iff', planarRot_transpose, planarRot_neg_mul]⟩

theorem wick_planarRot (a : Fin 3) (θ : ℝ) :
    wickMatrix * complexify (planarRot a θ) * wickMatrix⁻¹ = cBoost a (θ * Complex.I) := by
  rw [wickMatrix_inv, wickMatrix]
  ext μ ν
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases a <;> fin_cases μ <;> fin_cases ν <;>
    simp [planarRot, cBoost, complexify, timeFactor, Complex.sinh_mul_I, Complex.cosh_mul_I] <;>
    first | linear_combination (-Complex.cos θ) * Complex.I_sq | ring

theorem prod_complexRep_rot (T : TensorType ι) (a : Fin 3) (θ : ℝ) (α β : Fin n → ι) :
    ∏ i, complexRep T (rotElement a θ) (α i) (β i) = wordRep T (cBoost a (θ * Complex.I)) α β := by
  rw [complexRep_eq_lorentzRep, ← wick_planarRot]
  rfl

theorem hasDerivAt_rot (T : TensorType ι) (a : Fin 3) (α β : Fin n → ι) :
    HasDerivAt (fun θ : ℝ => ∏ i, complexRep T (rotElement a (-θ)) (α i) (β i))
      (-Complex.I * boostGen T a α β) 0 := by
  simp only [prod_complexRep_rot]
  have h1 : HasDerivAt (fun z : ℂ => -z * Complex.I) (-Complex.I) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).neg.mul_const Complex.I)
  have h2 := hasDerivAt_boostGen T a α β (w := -0 * Complex.I) (by simp)
  have h3 := h2.comp (0 : ℂ) h1
  rw [mul_comm, ← Complex.ofReal_zero] at h3
  simpa using h3.comp_ofReal

end PhysProof.Bridge

end

noncomputable section

open MeasureTheory OSReconstruction OSReconstruction.OSIIChapterV OSReconstruction.OSIIChapterVI Matrix Topology
open PhysProof.Spin (Mat)
open scoped SchwartzMap ContDiff

namespace PhysProof.Bridge

variable {ι : Type} {S : FamilyFunctions ι 3} {k : ℕ}

def rotPt (a : Fin 3) (θ : ℝ) : SpacetimeDim 3 ≃L[ℝ] SpacetimeDim 3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := (planarRot a θ).mulVec
      invFun := (planarRot a (-θ)).mulVec
      map_add' := fun x y => Matrix.mulVec_add _ x y
      map_smul' := fun c x => Matrix.mulVec_smul _ c x
      left_inv := fun x => by
        rw [Matrix.mulVec_mulVec, planarRot_neg_mul, Matrix.one_mulVec]
      right_inv := fun x => by
        have h := planarRot_neg_mul a (-θ)
        rw [neg_neg] at h
        rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] }

def rotN (k : ℕ) (a : Fin 3) (θ : ℝ) : NPointDomain 3 k ≃L[ℝ] NPointDomain 3 k :=
  ContinuousLinearEquiv.piCongrRight fun _ => rotPt a θ

theorem rotN_apply (a : Fin 3) (θ : ℝ) (x : NPointDomain 3 k) (j : Fin k) :
    rotN k a θ x j = (planarRot a θ).mulVec (x j) := rfl

theorem rotN_symm (a : Fin 3) (θ : ℝ) : (rotN k a θ).symm = rotN k a (-θ) := by
  ext x j
  rfl

theorem rotN_zero (a : Fin 3) (x : NPointDomain 3 k) : rotN k a 0 x = x := by
  funext j
  simp [rotN_apply, planarRot]

theorem contDiff_rotN (a : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × NPointDomain 3 k => rotN k a p.1 p.2 := by
  refine contDiff_pi.mpr fun j => contDiff_pi.mpr fun μ => ?_
  simp only [rotN_apply, Matrix.mulVec, dotProduct, planarRot, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  fun_prop

theorem hasDerivAt_rotN (a : Fin 3) (x : NPointDomain 3 k) :
    HasDerivAt (fun θ : ℝ => rotN k a θ x)
      (osiiDiagonalRealMatrixCLM (osiiEuclideanTimeSpaceGenerator a) x) 0 := by
  refine hasDerivAt_pi.mpr fun j => hasDerivAt_pi.mpr fun μ => ?_
  simp only [rotN_apply, osiiDiagonalRealMatrixCLM_apply, Matrix.mulVec, dotProduct]
  refine HasDerivAt.fun_sum fun ν _ => HasDerivAt.mul_const ?_ _
  have h1 : HasDerivAt (fun θ : ℝ => (1 : Mat ℝ) μ ν + Real.sin θ *
      (Matrix.single 0 a.succ 1 - Matrix.single a.succ 0 (1 : ℝ) : Mat ℝ) μ ν + (Real.cos θ - 1) *
        (Matrix.single 0 0 1 + Matrix.single a.succ a.succ (1 : ℝ) : Mat ℝ) μ ν)
      (0 + 1 * (Matrix.single 0 a.succ 1 - Matrix.single a.succ 0 (1 : ℝ) : Mat ℝ) μ ν + 0 *
        (Matrix.single 0 0 1 + Matrix.single a.succ a.succ (1 : ℝ) : Mat ℝ) μ ν) 0 := by
    have hs : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
    have hc : HasDerivAt (fun θ => Real.cos θ - 1) 0 0 := by
      simpa using (Real.hasDerivAt_cos 0).sub_const 1
    exact ((hasDerivAt_const _ _).add (hs.mul_const _)).add (hc.mul_const _)
  exact h1.congr_deriv (by simp [osiiEuclideanTimeSpaceGenerator])

theorem det_planarRot (a : Fin 3) (θ : ℝ) : (planarRot a θ).det = 1 := by
  have h := Real.sin_sq_add_cos_sq θ
  have h0 : planarRot 0 θ = !![Real.cos θ, Real.sin θ, 0, 0; -Real.sin θ, Real.cos θ, 0, 0;
      0, 0, 1, 0; 0, 0, 0, 1] := by
    ext μ ν; fin_cases μ <;> fin_cases ν <;> simp [planarRot]
  have h1 : planarRot 1 θ = !![Real.cos θ, 0, Real.sin θ, 0; 0, 1, 0, 0;
      -Real.sin θ, 0, Real.cos θ, 0; 0, 0, 0, 1] := by
    ext μ ν; fin_cases μ <;> fin_cases ν <;> simp [planarRot]
  have h2 : planarRot 2 θ = !![Real.cos θ, 0, 0, Real.sin θ; 0, 1, 0, 0; 0, 0, 1, 0;
      -Real.sin θ, 0, 0, Real.cos θ] := by
    ext μ ν; fin_cases μ <;> fin_cases ν <;> simp [planarRot]
  fin_cases a
  · exact h0 ▸ by simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]; linear_combination h
  · exact h1 ▸ by simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]; linear_combination h
  · exact h2 ▸ by simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]; linear_combination h

def gapRegion (k : ℕ) : Set (NPointDomain 3 k) :=
  section43QTimeCLM 3 k ⁻¹' section43TimeStrictPositiveRegion k

theorem isOpen_gapRegion (k : ℕ) : IsOpen (gapRegion k) :=
  (isOpen_section43TimeStrictPositiveRegion k).preimage (section43QTimeCLM 3 k).continuous

theorem lift_ordered (χ : 𝓢(SpacetimeDim 3, ℂ)) (Φ : SchwartzNPoint 3 k)
    (hΦ : tsupport (Φ : NPointDomain 3 k → ℂ) ⊆ gapRegion k) :
    ∀ x ∈ tsupport (BHW.reducedTestLift k 3 χ Φ : NPointDomain 3 (k + 1) → ℂ),
      ∀ i j : Fin (k + 1), i < j → x i 0 < x j 0 := by
  intro x hx i j hij
  have h1 := hΦ (reducedTestLift_tsupport_subset_reducedDiff_preimage_tsupport χ Φ hx)
  refine (Fin.strictMono_iff_lt_succ (f := fun i => x i 0)).mpr (fun i => ?_) hij
  have h2 : 0 < x i.succ 0 - x i.castSucc 0 := h1 i
  exact sub_pos.mp h2

def zeroLift (χ : 𝓢(SpacetimeDim 3, ℂ)) (Φ : SchwartzNPoint 3 k)
    (hΦ : tsupport (Φ : NPointDomain 3 k → ℂ) ⊆ gapRegion k) :
    _root_.ZeroDiagonalSchwartz 3 (k + 1) :=
  ⟨BHW.reducedTestLift k 3 χ Φ, _root_.VanishesToInfiniteOrderOnCoincidence_of_tsupport_disjoint _
    (Set.disjoint_left.mpr fun x hx ⟨i, j, hij, he⟩ => (lt_or_gt_of_ne hij).elim
      (fun h => (lift_ordered χ Φ hΦ x hx i j h).ne he)
      fun h => (lift_ordered χ Φ hΦ x hx j i h).ne' he)⟩

namespace WordContinuation

variable {α : Fin (k + 1) → ι} (C : WordContinuation S k α)

def edge (Φ : SchwartzNPoint 3 k) : ℂ :=
  ∫ τ : Fin k → ℝ, C.stage.distribution (fun i => (τ i : ℂ)) (osiiFullSourceSpatialSlice Φ τ)

theorem edge_eq (χ : BHW.NormalizedBasepointCutoff 3)
    (hχ : HasCompactSupport (χ.toSchwartz : SpacetimeDim 3 → ℂ)) (Φ : SchwartzNPoint 3 k)
    (hc : HasCompactSupport (Φ : NPointDomain 3 k → ℂ))
    (hΦ : tsupport (Φ : NPointDomain 3 k → ℂ) ⊆ gapRegion k) :
    C.edge Φ = S (k + 1) α (ofEqualTime (zeroLift χ.toSchwartz Φ hΦ)) := by
  have h1 := C.euclidean (zeroLift χ.toSchwartz Φ hΦ) (reducedTestLift_hasCompactSupport _ _ hχ hc)
    (lift_ordered _ _ hΦ)
  have h2 : diffVarReduction 3 k (zeroLift χ.toSchwartz Φ hΦ).1 = Φ :=
    diffVarReduction_reducedTestLift χ Φ
  rw [h2] at h1
  exact h1

theorem zero_mem_carrier (ρ : 𝓢(Fin k → ℝ, ℂ))
    (hρ : tsupport (ρ : (Fin k → ℝ) → ℂ) ⊆ section43TimeStrictPositiveRegion k) :
    0 ∈ osiiStageMovingSliceCarrier C.stage ρ := by
  intro τ hτ
  change 0 + osiiPositiveRealTimeEmbed τ ∈ C.stage.carrier
  rw [zero_add, C.growth.fullCarrier]
  exact (osiiPositiveRealTimeEmbed_mem_rightHalfPlane_iff τ).mpr (hρ hτ)

def cutEdge (ρ : 𝓢(Fin k → ℝ, ℂ)) (hc : HasCompactSupport (ρ : (Fin k → ℝ) → ℂ)) :
    SchwartzNPoint 3 k →L[ℂ] ℂ := osiiStageMovingSliceDistribution C.stage ρ hc 0

theorem cutEdge_apply {ρ : 𝓢(Fin k → ℝ, ℂ)} (hc : HasCompactSupport (ρ : (Fin k → ℝ) → ℂ))
    (hρ : tsupport (ρ : (Fin k → ℝ) → ℂ) ⊆ section43TimeStrictPositiveRegion k)
    (Φ : SchwartzNPoint 3 k) :
    C.cutEdge ρ hc Φ = ∫ τ : Fin k → ℝ, ρ τ *
      C.stage.distribution (fun i => (τ i : ℂ)) (osiiFullSourceSpatialSlice Φ τ) := by
  rw [cutEdge, osiiStageMovingSliceDistribution_apply_of_mem _ _ _ _ (C.zero_mem_carrier ρ hρ)]
  change (∫ τ : Fin k → ℝ, ρ τ * C.stage.distribution (0 + osiiPositiveRealTimeEmbed τ)
    (osiiFullSourceSpatialSlice Φ τ)) = _
  simp only [zero_add]
  rfl

theorem slice_eq_zero {Φ : SchwartzNPoint 3 k} {K : Set (Fin k → ℝ)}
    (hΦ : ∀ x ∈ tsupport (Φ : NPointDomain 3 k → ℂ), section43QTimeCLM 3 k x ∈ K)
    {τ : Fin k → ℝ} (hτ : τ ∉ K) : osiiFullSourceSpatialSlice Φ τ = 0 := by
  ext y
  rw [osiiFullSourceSpatialSlice_apply]
  refine image_eq_zero_of_notMem_tsupport fun hx => hτ ?_
  have h := hΦ _ hx
  simpa [section43QTime] using h

theorem cutEdge_eq_edge {ρ : 𝓢(Fin k → ℝ, ℂ)} (hc : HasCompactSupport (ρ : (Fin k → ℝ) → ℂ))
    (hρ : tsupport (ρ : (Fin k → ℝ) → ℂ) ⊆ section43TimeStrictPositiveRegion k)
    {K : Set (Fin k → ℝ)} (h1 : ∀ τ ∈ K, ρ τ = 1) {Φ : SchwartzNPoint 3 k}
    (hΦ : ∀ x ∈ tsupport (Φ : NPointDomain 3 k → ℂ), section43QTimeCLM 3 k x ∈ K) :
    C.cutEdge ρ hc Φ = C.edge Φ := by
  rw [C.cutEdge_apply hc hρ, edge]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  by_cases hτ : τ ∈ K
  · simp only [h1 τ hτ, one_mul]
  · simp only [slice_eq_zero hΦ hτ, map_zero, mul_zero]

theorem edge_tensor (φ : 𝓢(Fin k → ℝ, ℂ)) (χ : 𝓢(Section43SpatialSpace 3 k, ℂ)) :
    C.edge (section43NPointTimeSpatialTensor 3 k φ χ) =
      ∫ τ, C.stage.distribution (osiiPositiveRealTimeEmbed τ) χ * φ τ := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  simp only [osiiFullSourceSpatialSlice_timeSpatialTensor, map_smul, smul_eq_mul]
  exact mul_comm _ _

end WordContinuation

end PhysProof.Bridge

end

noncomputable section

open MeasureTheory OSReconstruction Set
open scoped SchwartzMap

namespace PhysProof.Bridge

variable {k : ℕ} {W : SchwartzNPoint 3 k →L[ℂ] ℂ} (H : OSIIReducedForwardTubeBoundaryData W)

theorem continuousOn_wickKernel :
    ContinuousOn (fun q : NPointDomain 3 k => H.kernel fun j => wickRotatePoint (q j))
      (gapRegion k) :=
  H.holomorphic.continuousOn.comp continuous_osiiReducedWickRotateConfig.continuousOn fun q hq =>
    osiiReducedWickRotateConfig_mem_productForwardTube_of_strictPositive q hq

theorem integral_wickKernel {A : OSIITimeContinuationStage 3 k}
    (R : OSIIReducedForwardTubeTimeSliceRealizationData (A := A) H) (F : SchwartzNPoint 3 k)
    (hc : HasCompactSupport (F : NPointDomain 3 k → ℂ))
    (hF : tsupport (F : NPointDomain 3 k → ℂ) ⊆ gapRegion k) :
    (∫ q, H.kernel (fun j => wickRotatePoint (q j)) * F q) =
      ∫ τ : Fin k → ℝ, A.distribution (fun i => (τ i : ℂ)) (osiiFullSourceSpatialSlice F τ) := by
  let e := section43NPointTimeSpatialMeasurableEquiv 3 k
  let f : NPointDomain 3 k → ℂ := fun q => H.kernel (fun j => wickRotatePoint (q j)) * F q
  have hf : Integrable f := SCV.integrable_continuousOn_mul_schwartz_of_supportsInOpen
    (isOpen_gapRegion k) (continuousOn_wickKernel H) ⟨hc, hF⟩
  have he : MeasurePreserving e.symm volume volume :=
    MeasurePreserving.symm e (section43NPointTimeSpatialCLE_measurePreserving 3 k)
  have hs : ∀ τ y, F (e.symm (τ, y)) = osiiFullSourceSpatialSlice F τ y := fun τ y => by
    rw [osiiFullSourceSpatialSlice_apply]
    refine congrArg F ((nPointTimeSpatialCLE (d := 3) k).injective ?_)
    rw [← section43NPointTimeSpatialMeasurableEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact e.apply_symm_apply (τ, y)
  have hi : ∀ τ, (∫ y, f (e.symm (τ, y))) =
      A.distribution (fun i => (τ i : ℂ)) (osiiFullSourceSpatialSlice F τ) := fun τ => by
    by_cases hτ : τ ∈ osiiTimePositiveCone k
    · have h1 := R.spatialSlice τ hτ 1 one_pos 0 (osiiFullSourceSpatialSlice F τ)
      rw [osiiMinkowskiTimeApproach_zero_one] at h1
      refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)) h1
      simp only [f, hs]
      exact congrArg (· * _) (congrArg H.kernel (wickRotate_timeSpatial_eq_pureTimeShift τ y))
    · have h0 : osiiFullSourceSpatialSlice F τ = 0 :=
        WordContinuation.slice_eq_zero (K := osiiTimePositiveCone k) (fun x hx => hF hx) hτ
      simp only [f, hs, h0, map_zero, zero_apply, mul_zero, integral_zero]
  calc (∫ q, f q) = ∫ p, f (e.symm p) := (he.integral_comp' (g := f)).symm
    _ = ∫ τ, ∫ y, f (e.symm (τ, y)) :=
      integral_prod (fun p => f (e.symm p)) (he.integrable_comp_of_integrable hf)
    _ = _ := by simp only [hi]

theorem gaps_euclid (x : NPointDomain 3 (k + 1)) :
    gaps (Gap.euclid x) = fun j => wickRotatePoint (BHW.reducedDiffMapReal (k + 1) 3 x j) := by
  funext j μ
  change Gap.euclid x j.succ μ - Gap.euclid x j.castSucc μ =
    if μ = 0 then Complex.I * ((x j.succ 0 - x j.castSucc 0 : ℝ) : ℂ)
    else ((x j.succ μ - x j.castSucc μ : ℝ) : ℂ)
  by_cases h : μ = 0 <;> simp only [Gap.euclid, h, ite_true, ite_false] <;> push_cast <;> ring

theorem integral_kernel_euclid {ι : Type} {S : FamilyFunctions ι 3} {α : Fin (k + 1) → ι}
    (C : WordContinuation S k α) (H : OSIIReducedForwardTubeBoundaryData C.boundary.reducedBoundary)
    (f : _root_.ZeroDiagonalSchwartz 3 (k + 1))
    (hc : HasCompactSupport (f.1 : NPointDomain 3 (k + 1) → ℂ))
    (ho : ∀ x ∈ tsupport (f.1 : NPointDomain 3 (k + 1) → ℂ),
      ∀ i j : Fin (k + 1), i < j → x i 0 < x j 0) :
    (∫ x, H.kernel (gaps (Gap.euclid x)) * f.1 x) = S (k + 1) α (ofEqualTime f) := by
  have hD : Continuous (BHW.reducedDiffMapReal (k + 1) 3) :=
    (BHW.reducedDiffMapRealCLM (k + 1) 3).continuous
  have hg : MapsTo (BHW.reducedDiffMapReal (k + 1) 3)
      (tsupport (f.1 : NPointDomain 3 (k + 1) → ℂ)) (gapRegion k) := fun x hx i =>
    sub_pos.mpr (ho x hx i.castSucc i.succ Fin.castSucc_lt_succ)
  have hred := diffVarReduction_tsupport_subset_reducedDiff_image_tsupport_of_compact f.1 hc
  have hint : Integrable fun x : NPointDomain 3 (k + 1) =>
      H.kernel (fun j => wickRotatePoint (BHW.reducedDiffMapReal (k + 1) 3 x j)) * f.1 x :=
    SCV.integrable_continuousOn_mul_schwartz_of_supportsInOpen ((isOpen_gapRegion k).preimage hD)
      ((continuousOn_wickKernel H).comp hD.continuousOn fun _ hx => hx) ⟨hc, hg⟩
  simp only [gaps_euclid]
  refine (OSIIReducedForwardTubeBoundaryData.integral_reducedDiffKernel_eq_diffVarReduction f.1
    (fun q : NPointDomain 3 k => H.kernel fun j => wickRotatePoint (q j)) hint).trans ?_
  refine (integral_wickKernel H (C.boundary.toForwardTubeTimeSliceRealizationData H) _
    ((hc.image hD).of_isClosed_subset (isClosed_tsupport _) hred)
    (hred.trans (image_subset_iff.mpr hg))).trans ?_
  exact C.euclidean f hc ho

end PhysProof.Bridge

end

noncomputable section

open MeasureTheory OSReconstruction OSReconstruction.OSIIChapterV OSReconstruction.OSIIChapterVI Matrix Topology
open PhysProof.Spin (Mat)
open PhysProof.OSSchwartz (TensorType)
open scoped SchwartzMap ContDiff LineDeriv

namespace PhysProof.Bridge

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : TensorType ι} {S : FamilyFunctions ι 3} {k : ℕ}

def rotTest (k : ℕ) (a : Fin 3) (θ : ℝ) : SchwartzNPoint 3 k →L[ℂ] SchwartzNPoint 3 k :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (rotN k a θ)

def rotCutoff (a : Fin 3) (θ : ℝ) (χ : BHW.NormalizedBasepointCutoff 3) :
    BHW.NormalizedBasepointCutoff 3 :=
  osiiEuclideanRotateBasepointCutoff (planarRot a (-θ))
    (by have h := planarRot_neg_mul a (-θ); rwa [← planarRot_transpose] at h) (det_planarRot a _) χ

theorem rotCutoff_apply (a : Fin 3) (θ : ℝ) (χ : BHW.NormalizedBasepointCutoff 3)
    (x : SpacetimeDim 3) :
    (rotCutoff a θ χ).toSchwartz x = χ.toSchwartz ((planarRot a θ).mulVec x) := by
  rw [rotCutoff, osiiEuclideanRotateBasepointCutoff_apply, planarRot_transpose, neg_neg]

theorem planarRot_cancel (a : Fin 3) (θ : ℝ) (y : SpacetimeDim 3) :
    (planarRot a θ).mulVec ((planarRot a (-θ)).mulVec y) = y := by
  have h1 := planarRot_neg_mul a (-θ)
  rw [neg_neg] at h1
  rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]

theorem lift_rotate (a : Fin 3) (θ : ℝ) (χ : BHW.NormalizedBasepointCutoff 3)
    (Φ : SchwartzNPoint 3 k) (x : NPointDomain 3 (k + 1)) :
    BHW.reducedTestLift k 3 (rotCutoff a θ χ).toSchwartz (rotTest k a θ Φ)
      (fun i => (planarRot a (-θ)).mulVec (x i)) = BHW.reducedTestLift k 3 χ.toSchwartz Φ x := by
  have h1 : rotTest k a θ Φ (fun j => (planarRot a (-θ)).mulVec
      (BHW.reducedDiffMapReal (k + 1) 3 x j)) = Φ (BHW.reducedDiffMapReal (k + 1) 3 x) := by
    change Φ (fun j => (planarRot a θ).mulVec ((planarRot a (-θ)).mulVec _)) = _
    simp only [planarRot_cancel]
  rw [BHW.reducedTestLift_apply, BHW.reducedTestLift_apply, rotCutoff_apply, planarRot_cancel,
    osiiEuclideanRotation_reducedDiffMapReal]
  exact congrArg (_ * ·) h1

theorem hasCompactSupport_rotCutoff (a : Fin 3) (θ : ℝ) (χ : BHW.NormalizedBasepointCutoff 3)
    (hχ : HasCompactSupport (χ.toSchwartz : SpacetimeDim 3 → ℂ)) :
    HasCompactSupport ((rotCutoff a θ χ).toSchwartz : SpacetimeDim 3 → ℂ) := by
  rw [show ((rotCutoff a θ χ).toSchwartz : SpacetimeDim 3 → ℂ) = χ.toSchwartz ∘ rotPt a θ from
    funext (rotCutoff_apply a θ χ)]
  exact hχ.comp_homeomorph (rotPt a θ).toHomeomorph

theorem edge_rotate (h : IsComplexFamily 3 (complexRep T) S)
    (C : ∀ β : Fin (k + 1) → ι, WordContinuation S k β) (a : Fin 3) (θ : ℝ)
    (α : Fin (k + 1) → ι) (Φ : SchwartzNPoint 3 k)
    (hc : HasCompactSupport (Φ : NPointDomain 3 k → ℂ))
    (hΦ : tsupport (Φ : NPointDomain 3 k → ℂ) ⊆ gapRegion k)
    (hr : tsupport (rotTest k a θ Φ : NPointDomain 3 k → ℂ) ⊆ gapRegion k) :
    (C α).edge (rotTest k a θ Φ) =
      ∑ β, (∏ i, complexRep T (rotElement a (-θ)) (α i) (β i)) * (C β).edge Φ := by
  have hχ := BHW.normalizedCutoffOfBump_hasCompactSupport 3
  have hrc : HasCompactSupport (rotTest k a θ Φ : NPointDomain 3 k → ℂ) :=
    hc.comp_homeomorph (rotN k a θ).toHomeomorph
  have h1 := (C α).edge_eq (rotCutoff a θ (BHW.normalizedCutoffOfBump 3))
    (hasCompactSupport_rotCutoff a θ _ hχ) _ hrc hr
  have h2 := h.rotation (k + 1) (rotElement a (-θ)) α
    (ofEqualTime (zeroLift (BHW.normalizedCutoffOfBump 3).toSchwartz Φ hΦ))
    (ofEqualTime (zeroLift _ _ hr)) fun x => lift_rotate a θ _ Φ x
  exact h1.trans (h2.trans (Finset.sum_congr rfl fun β _ =>
    congrArg _ ((C β).edge_eq _ hχ Φ hc hΦ).symm))

theorem continuous_rotN_symm (a : Fin 3) :
    Continuous fun p : ℝ × NPointDomain 3 k => (rotN k a p.1).symm p.2 := by
  have h1 : Continuous ((fun q : ℝ × NPointDomain 3 k => rotN k a q.1 q.2) ∘
      fun p : ℝ × NPointDomain 3 k => (-p.1, p.2)) :=
    (contDiff_rotN a).continuous.comp (continuous_fst.neg.prodMk continuous_snd)
  exact h1

def rotField (k : ℕ) (a : Fin 3) : SchwartzNPoint 3 k →L[ℂ] SchwartzNPoint 3 k :=
  linearVectorFieldCLM (osiiDiagonalRealMatrixCLM (osiiEuclideanTimeSpaceGenerator a))

theorem edge_rotField (h : IsComplexFamily 3 (complexRep T) S)
    (C : ∀ β : Fin (k + 1) → ι, WordContinuation S k β) (a : Fin 3)
    (α : Fin (k + 1) → ι) (Φ : SchwartzNPoint 3 k)
    (hc : HasCompactSupport (Φ : NPointDomain 3 k → ℂ))
    (hΦ : tsupport (Φ : NPointDomain 3 k → ℂ) ⊆ gapRegion k) :
    (C α).edge (rotField k a Φ) = -Complex.I * ∑ β, boostGen T a α β * (C β).edge Φ := by
  have hinv := continuous_rotN_symm (k := k) a
  obtain ⟨K, hK, hKU, hnear⟩ := exists_compact_tsupport_linearAction_subset (rotN k a) hinv Φ hc
    (gapRegion k) (isOpen_gapRegion k) fun x hx => by
      rw [rotN_symm, neg_zero, rotN_zero]
      exact hΦ hx
  have h0 : rotTest k a 0 Φ = Φ := by
    ext x
    exact congrArg Φ (rotN_zero a x)
  have hKt : section43QTimeCLM 3 k '' K ⊆ section43TimeStrictPositiveRegion k := by
    rintro _ ⟨x, hx, rfl⟩
    exact hKU hx
  obtain ⟨ρ, hρ1, hρs, hρc⟩ := exists_compact_schwartz_cutoff_eq_one_on_compact_subset_open
    (hK.image (section43QTimeCLM 3 k).continuous) (isOpen_section43TimeStrictPositiveRegion k) hKt
  have hcut : ∀ Ψ : SchwartzNPoint 3 k, tsupport (Ψ : NPointDomain 3 k → ℂ) ⊆ K →
      (C α).cutEdge ρ hρc Ψ = (C α).edge Ψ := fun Ψ hΨ =>
    (C α).cutEdge_eq_edge hρc hρs hρ1 fun x hx => ⟨x, hΨ hx, rfl⟩
  have hΦK : tsupport (Φ : NPointDomain 3 k → ℂ) ⊆ K := by
    have h1 := hnear.self_of_nhds
    change tsupport (rotTest k a 0 Φ : NPointDomain 3 k → ℂ) ⊆ K at h1
    rwa [h0] at h1
  have hd1 := hasDerivAt_compactLinearAction_pairing ((C α).cutEdge ρ hρc) (rotN k a)
    (contDiff_rotN a) hinv Φ hc 0 (rotField k a Φ) fun x => by
      have h1 := (Φ.hasFDerivAt (rotN k a 0 x)).comp_hasDerivAt 0 (hasDerivAt_rotN a x)
      rw [rotN_zero] at h1
      exact h1
  have hd2 : HasDerivAt (fun θ : ℝ => ∑ β,
      (∏ i, complexRep T (rotElement a (-θ)) (α i) (β i)) * (C β).edge Φ)
      (∑ β, -Complex.I * boostGen T a α β * (C β).edge Φ) 0 :=
    HasDerivAt.fun_sum fun β _ => (hasDerivAt_rot T a α β).mul_const _
  have he : (fun θ : ℝ => (C α).cutEdge ρ hρc
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (rotN k a θ) Φ)) =ᶠ[𝓝 0] fun θ => ∑ β,
        (∏ i, complexRep T (rotElement a (-θ)) (α i) (β i)) * (C β).edge Φ := by
    filter_upwards [hnear] with θ hθ
    rw [hcut _ hθ]
    exact edge_rotate h C a θ α Φ hc hΦ (hθ.trans hKU)
  rw [← hcut (rotField k a Φ) ((tsupport_linearVectorFieldCLM_subset _ Φ).trans hΦK), hd1.unique
    (hd2.congr_of_eventuallyEq he), Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ => mul_assoc _ _ _

theorem edge_ward (h : IsComplexFamily 3 (complexRep T) S)
    (C : ∀ β : Fin (k + 1) → ι, WordContinuation S k β) (a : Fin 3)
    (α : Fin (k + 1) → ι) (φ : 𝓢(Fin k → ℝ, ℂ)) (χ : 𝓢(Section43SpatialSpace 3 k, ℂ))
    (hφ : SCV.SupportsInOpen (φ : (Fin k → ℝ) → ℂ) (section43TimeStrictPositiveRegion k)) :
    (∑ j : Fin k,
      ((∫ t, (C α).stage.distribution (osiiPositiveRealTimeEmbed t)
          (spatialCoordinateMultiplier j a χ) *
          (∂_{(Pi.single j (1 : ℝ) : Fin k → ℝ)} φ) t) -
      (∫ t, (C α).stage.distribution (osiiPositiveRealTimeEmbed t)
          (∂_{EuclideanSpace.single (j, a) (1 : ℝ)} χ) *
          timeCoordinateMultiplier j φ t))) =
      -Complex.I * ∑ β, boostGen T a α β *
        ∫ t, (C β).stage.distribution (osiiPositiveRealTimeEmbed t) χ * φ t := by
  obtain ⟨ρ, hρ1, hρs, hρc⟩ := exists_compact_schwartz_cutoff_eq_one_on_compact_subset_open
    hφ.1.isCompact (isOpen_section43TimeStrictPositiveRegion k) hφ.2
  have hcut : ∀ (β : Fin (k + 1) → ι) (ψ : 𝓢(Fin k → ℝ, ℂ)) (κ : 𝓢(Section43SpatialSpace 3 k, ℂ)),
      tsupport (ψ : (Fin k → ℝ) → ℂ) ⊆ tsupport (φ : (Fin k → ℝ) → ℂ) →
      (C β).cutEdge ρ hρc (section43NPointTimeSpatialTensor 3 k ψ κ) =
        ∫ t, (C β).stage.distribution (osiiPositiveRealTimeEmbed t) κ * ψ t := fun β ψ κ hψ => by
    rw [← (C β).edge_tensor]
    exact (C β).cutEdge_eq_edge hρc hρs hρ1 fun x hx =>
      hψ (tsupport_section43NPointTimeSpatialTensor_subset_time_preimage 3 k ψ κ hx)
  have key : ∀ κ : 𝓢(Section43SpatialSpace 3 k, ℂ),
      (C α).cutEdge ρ hρc (rotField k a (section43NPointTimeSpatialTensor 3 k φ κ)) =
        -Complex.I * ∑ β, boostGen T a α β *
          (C β).cutEdge ρ hρc (section43NPointTimeSpatialTensor 3 k φ κ) := by
    have hT := (section43TimeSpatialTensorSpatialCLM 3 k φ).continuous
    refine fun κ => (dense_section43Spatial_hasCompactSupport 3 k).induction ?_ (isClosed_eq
      (((C α).cutEdge ρ hρc).continuous.comp ((rotField k a).continuous.comp hT))
      (continuous_const.mul (continuous_finsetSum _ fun β _ =>
        continuous_const.mul (((C β).cutEdge ρ hρc).continuous.comp hT)))) κ
    intro κ hκ
    have h1 : ∀ x ∈ tsupport (section43NPointTimeSpatialTensor 3 k φ κ : NPointDomain 3 k → ℂ),
        section43QTimeCLM 3 k x ∈ tsupport (φ : (Fin k → ℝ) → ℂ) := fun x hx =>
      tsupport_section43NPointTimeSpatialTensor_subset_time_preimage 3 k φ κ hx
    simp only [fun β => (C β).cutEdge_eq_edge hρc hρs hρ1 h1]
    rw [(C α).cutEdge_eq_edge (Φ := rotField k a _) hρc hρs hρ1 fun x hx =>
      h1 x (tsupport_linearVectorFieldCLM_subset _ _ hx)]
    exact edge_rotField h C a α _
      (hasCompactSupport_section43NPointTimeSpatialTensor 3 k φ κ hφ.1 hκ) fun x hx => hφ.2 (h1 x hx)
  have h2 := key χ
  simp only [fun β => hcut β φ χ subset_rfl] at h2
  rw [← h2, rotField, euclideanWard_timeSpatialTensor, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sub, hcut _ _ _ (SchwartzMap.tsupport_lineDerivOp_subset _ _),
    hcut α (timeCoordinateMultiplier j φ) _ ((SchwartzMap.tsupport_smulLeftCLM_subset
      (fun t : Fin k → ℝ => (t j : ℂ)) φ).trans Set.inter_subset_left)]

end PhysProof.Bridge

end

noncomputable section

open MeasureTheory OSReconstruction OSReconstruction.OSIIChapterV OSReconstruction.OSIIChapterVI Set Topology
open PhysProof.OSSchwartz (TensorType)
open scoped SchwartzMap LineDeriv

namespace PhysProof.Bridge

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : TensorType ι} {S : FamilyFunctions ι 3} {k : ℕ}

def stageField (A : OSIITimeContinuationStage 3 k) (a : Fin 3)
    (χ : 𝓢(Section43SpatialSpace 3 k, ℂ)) (z : OSIITimeGapSpace k) : ℂ :=
  ∑ j : Fin k, (timePairingPartial A (spatialCoordinateMultiplier j a χ) j z +
    z j * A.distribution z (∂_{EuclideanSpace.single (j, a) (1 : ℝ)} χ))

theorem differentiableOn_stageField (A : OSIITimeContinuationStage 3 k) (a : Fin 3)
    (χ : 𝓢(Section43SpatialSpace 3 k, ℂ)) : DifferentiableOn ℂ (stageField A a χ) A.carrier :=
  DifferentiableOn.fun_sum fun j _ => (differentiableOn_timePairingPartial A _ j).add
    ((differentiable_apply j).differentiableOn.mul (A.weaklyHolomorphic _))

def wardDefect (T : TensorType ι) (C : ∀ β : Fin (k + 1) → ι, WordContinuation S k β) (a : Fin 3)
    (α : Fin (k + 1) → ι) (χ : 𝓢(Section43SpatialSpace 3 k, ℂ)) (z : OSIITimeGapSpace k) : ℂ :=
  stageField (C α).stage a χ z -
    Complex.I * ∑ β, boostGen T a α β * (C β).stage.distribution z χ

omit [Fintype ι] [DecidableEq ι] in
theorem differentiableOn_stage (C : ∀ β : Fin (k + 1) → ι, WordContinuation S k β)
    (β : Fin (k + 1) → ι) (χ : 𝓢(Section43SpatialSpace 3 k, ℂ)) :
    DifferentiableOn ℂ (fun z => (C β).stage.distribution z χ) (osiiTimeRightHalfPlane k) := by
  rw [← (C β).growth.fullCarrier]
  exact (C β).stage.weaklyHolomorphic χ

theorem differentiableOn_wardDefect (T : TensorType ι)
    (C : ∀ β : Fin (k + 1) → ι, WordContinuation S k β) (a : Fin 3) (α : Fin (k + 1) → ι)
    (χ : 𝓢(Section43SpatialSpace 3 k, ℂ)) :
    DifferentiableOn ℂ (wardDefect T C a α χ) (osiiTimeRightHalfPlane k) := by
  have h1 := differentiableOn_stageField (C α).stage a χ
  rw [(C α).growth.fullCarrier] at h1
  exact h1.sub ((differentiableOn_const _).mul (DifferentiableOn.fun_sum fun β _ =>
    (differentiableOn_const _).mul (differentiableOn_stage C β χ)))

theorem mapsTo_positiveReal (k : ℕ) : MapsTo (osiiPositiveRealTimeEmbed (k := k))
    (section43TimeStrictPositiveRegion k) (osiiTimeRightHalfPlane k) :=
  fun t ht => (osiiPositiveRealTimeEmbed_mem_rightHalfPlane_iff t).mpr ht

theorem integrable_positiveReal {F : OSIITimeGapSpace k → ℂ}
    (hF : DifferentiableOn ℂ F (osiiTimeRightHalfPlane k)) (φ : 𝓢(Fin k → ℝ, ℂ))
    (hφ : SCV.SupportsInOpen (φ : (Fin k → ℝ) → ℂ) (section43TimeStrictPositiveRegion k)) :
    Integrable fun t => F (osiiPositiveRealTimeEmbed t) * φ t :=
  SCV.integrable_continuousOn_mul_schwartz_of_supportsInOpen
    (isOpen_section43TimeStrictPositiveRegion k)
    (hF.continuousOn.comp continuous_osiiPositiveRealTimeEmbed.continuousOn (mapsTo_positiveReal k)) hφ

theorem integral_stageField (A : OSIITimeContinuationStage 3 k)
    (hA : A.carrier = osiiTimeRightHalfPlane k) (a : Fin 3) (φ : 𝓢(Fin k → ℝ, ℂ))
    (χ : 𝓢(Section43SpatialSpace 3 k, ℂ))
    (hφ : SCV.SupportsInOpen (φ : (Fin k → ℝ) → ℂ) (section43TimeStrictPositiveRegion k)) :
    (∫ t, stageField A a χ (osiiPositiveRealTimeEmbed t) * φ t) = -∑ j : Fin k,
      ((∫ t, A.distribution (osiiPositiveRealTimeEmbed t) (spatialCoordinateMultiplier j a χ) *
          (∂_{(Pi.single j (1 : ℝ) : Fin k → ℝ)} φ) t) -
      (∫ t, A.distribution (osiiPositiveRealTimeEmbed t)
          (∂_{EuclideanSpace.single (j, a) (1 : ℝ)} χ) * timeCoordinateMultiplier j φ t)) := by
  have hp : ∀ j : Fin k, Integrable fun t =>
      timePairingPartial A (spatialCoordinateMultiplier j a χ) j (osiiPositiveRealTimeEmbed t) *
        φ t := fun j =>
    integrable_positiveReal (hA ▸ differentiableOn_timePairingPartial A _ j) φ hφ
  have hq : ∀ j : Fin k, Integrable fun t => osiiPositiveRealTimeEmbed t j *
      A.distribution (osiiPositiveRealTimeEmbed t) (∂_{EuclideanSpace.single (j, a) (1 : ℝ)} χ) *
        φ t := fun j => integrable_positiveReal (F := fun z => z j * A.distribution z
          (∂_{EuclideanSpace.single (j, a) (1 : ℝ)} χ))
        ((differentiable_apply j).differentiableOn.mul (hA ▸ A.weaklyHolomorphic _)) φ hφ
  simp only [stageField, Finset.sum_mul, add_mul]
  refine (integral_finsetSum _ fun j _ => (hp j).add (hq j)).trans ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => (integral_add (hp j) (hq j)).trans ?_
  rw [integral_realTrace_mul_lineDeriv hA _ j φ hφ, neg_sub,
    sub_neg_eq_add, add_comm]
  refine congrArg (· + _) (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))
  simp only [timeCoordinateMultiplier_apply, osiiPositiveRealTimeEmbed]
  ring

theorem wardDefect_positiveReal (h : IsComplexFamily 3 (complexRep T) S)
    (C : ∀ β : Fin (k + 1) → ι, WordContinuation S k β) (a : Fin 3) (α : Fin (k + 1) → ι)
    (χ : 𝓢(Section43SpatialSpace 3 k, ℂ)) {t : Fin k → ℝ}
    (ht : t ∈ section43TimeStrictPositiveRegion k) :
    wardDefect T C a α χ (osiiPositiveRealTimeEmbed t) = 0 := by
  have hz : EqOn (fun t => wardDefect T C a α χ (osiiPositiveRealTimeEmbed t)) (fun _ => (0 : ℂ))
      (section43TimeStrictPositiveRegion k) := by
    refine SCV.eqOn_open_of_compactSupport_schwartz_integral_eq_of_continuousOn
      (isOpen_section43TimeStrictPositiveRegion k)
      ((differentiableOn_wardDefect T C a α χ).continuousOn.comp
        continuous_osiiPositiveRealTimeEmbed.continuousOn (mapsTo_positiveReal k))
      continuousOn_const fun φ hc hs => ?_
    have hφ : SCV.SupportsInOpen (φ : (Fin k → ℝ) → ℂ) (section43TimeStrictPositiveRegion k) :=
      ⟨hc, hs⟩
    have h1 := differentiableOn_stageField (C α).stage a χ
    rw [(C α).growth.fullCarrier] at h1
    have h2 := integrable_positiveReal h1 φ hφ
    have h3 : ∀ β, Integrable fun t => boostGen T a α β *
        ((C β).stage.distribution (osiiPositiveRealTimeEmbed t) χ * φ t) := fun β =>
      (integrable_positiveReal (differentiableOn_stage C β χ) φ hφ).const_mul _
    have h4 : ∀ t, wardDefect T C a α χ (osiiPositiveRealTimeEmbed t) * φ t =
        stageField (C α).stage a χ (osiiPositiveRealTimeEmbed t) * φ t -
          Complex.I * ∑ β, boostGen T a α β *
            ((C β).stage.distribution (osiiPositiveRealTimeEmbed t) χ * φ t) := fun t => by
      rw [wardDefect, sub_mul, mul_assoc, Finset.sum_mul]
      simp only [mul_assoc]
    simp only [h4, zero_mul, integral_zero]
    rw [integral_sub h2 ((integrable_finsetSum _ fun β _ => h3 β).const_mul _), integral_const_mul,
      integral_finsetSum _ fun β _ => h3 β,
      integral_stageField _ (C α).growth.fullCarrier a φ χ hφ, edge_ward h C a α φ χ hφ]
    simp only [integral_const_mul]
    ring
  exact hz ht

theorem wardDefect_eq_zero (h : IsComplexFamily 3 (complexRep T) S)
    (C : ∀ β : Fin (k + 1) → ι, WordContinuation S k β) (a : Fin 3) (α : Fin (k + 1) → ι)
    (χ : 𝓢(Section43SpatialSpace 3 k, ℂ)) {z : OSIITimeGapSpace k}
    (hz : z ∈ osiiTimeRightHalfPlane k) : wardDefect T C a α χ z = 0 :=
  SCV.identity_theorem_totally_real (isOpen_osiiTimeRightHalfPlane k)
    (isConnected_osiiTimeRightHalfPlane k) (differentiableOn_wardDefect T C a α χ)
    (isOpen_section43TimeStrictPositiveRegion k) ⟨fun _ => 1, fun _ => one_pos⟩
    (fun _ ht => mapsTo_positiveReal k ht) (fun _ ht => wardDefect_positiveReal h C a α χ ht) z hz

end PhysProof.Bridge

end

noncomputable section

open MeasureTheory OSReconstruction OSReconstruction.OSIIChapterV OSReconstruction.OSIIChapterVI Set Topology Filter
open PhysProof.OSSchwartz (TensorType)
open scoped SchwartzMap LineDeriv

namespace PhysProof.Bridge

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : TensorType ι} {S : FamilyFunctions ι 3} {k : ℕ}

theorem continuous_wick {F : OSIITimeGapSpace k → ℂ}
    (hF : DifferentiableOn ℂ F (osiiTimeRightHalfPlane k)) {y : Fin k → ℝ}
    (hy : y ∈ osiiTimePositiveCone k) :
    Continuous fun x => F (osiiMinkowskiTimeApproach y x 1) := by
  refine continuousOn_univ.mp (hF.continuousOn.comp (t := osiiTimeRightHalfPlane k)
    (f := fun x => osiiMinkowskiTimeApproach y x 1) (Continuous.continuousOn ?_)
    fun x _ => osiiMinkowskiTimeApproach_mem hy one_pos)
  unfold osiiMinkowskiTimeApproach
  fun_prop

theorem integrable_wick {F : OSIITimeGapSpace k → ℂ}
    (hF : DifferentiableOn ℂ F (osiiTimeRightHalfPlane k)) {y : Fin k → ℝ}
    (hy : y ∈ osiiTimePositiveCone k) (φ : 𝓢(Fin k → ℝ, ℂ))
    (hφ : HasCompactSupport (φ : (Fin k → ℝ) → ℂ)) :
    Integrable fun x => F (osiiMinkowskiTimeApproach y x 1) * φ x :=
  SCV.integrable_continuousOn_mul_schwartz_of_supportsInOpen isOpen_univ
    (continuous_wick hF hy).continuousOn ⟨hφ, subset_univ _⟩

theorem slice_tensor (A : OSIITimeContinuationStage 3 k) (y : Fin k → ℝ) (φ : 𝓢(Fin k → ℝ, ℂ))
    (χ : 𝓢(Section43SpatialSpace 3 k, ℂ)) :
    osiiCoupledTimeSlice A y (section43TimeSpatialTensor 3 k φ χ) =
      ∫ x, A.distribution (osiiMinkowskiTimeApproach y x 1) χ * φ x := by
  have h := osiiCoupledTimeSlice_tensor A y 1 φ χ
  rwa [one_smul] at h

theorem slice_boost_eq (A : OSIITimeContinuationStage 3 k)
    (G : OSIIFullTimeStageVladimirovGrowthData A) (a : Fin 3) {y : Fin k → ℝ}
    (hy : y ∈ osiiTimePositiveCone k) (φ : 𝓢(Fin k → ℝ, ℂ))
    (hφ : HasCompactSupport (φ : (Fin k → ℝ) → ℂ)) (χ : 𝓢(Section43SpatialSpace 3 k, ℂ)) :
    osiiCoupledTimeSlice A y
        (osiiCoupledBoostDeriv 3 k a (section43TimeSpatialTensor 3 k φ χ)) =
      Complex.I * (∫ x, stageField A a χ (osiiMinkowskiTimeApproach y x 1) * φ x) -
        Complex.I * osiiCoupledTimeSlice A y
          (osiiCoupledSpatialDeriv 3 k (osiiSpatialAxisCLM 3 k a y)
            (section43TimeSpatialTensor 3 k φ χ)) := by
  have hA := G.fullCarrier
  let z := fun x : Fin k → ℝ => osiiMinkowskiTimeApproach y x 1
  let P (j : Fin k) (x : Fin k → ℝ) :=
    timePairingPartial A (spatialCoordinateMultiplier j a χ) j (z x) * φ x
  let Q (j : Fin k) (x : Fin k → ℝ) :=
    A.distribution (z x) (∂_{EuclideanSpace.single (j, a) (1 : ℝ)} χ) * φ x
  let R (j : Fin k) (x : Fin k → ℝ) :=
    A.distribution (z x) (∂_{EuclideanSpace.single (j, a) (1 : ℝ)} χ) *
      timeCoordinateMultiplier j φ x
  have hw : ∀ κ : 𝓢(Section43SpatialSpace 3 k, ℂ),
      DifferentiableOn ℂ (fun z => A.distribution z κ) (osiiTimeRightHalfPlane k) := fun κ => by
    rw [← hA]
    exact A.weaklyHolomorphic κ
  have hw' : ∀ j, DifferentiableOn ℂ (timePairingPartial A (spatialCoordinateMultiplier j a χ) j)
      (osiiTimeRightHalfPlane k) := fun j => by
    rw [← hA]
    exact differentiableOn_timePairingPartial A _ j
  have hP : ∀ j, Integrable (P j) := fun j => integrable_wick (hw' j) hy φ hφ
  have hQ : ∀ j, Integrable (Q j) := fun j => integrable_wick (hw _) hy φ hφ
  have hR : ∀ j, Integrable (R j) := fun j => integrable_wick (hw _) hy (timeCoordinateMultiplier j φ)
      (hφ.of_isClosed_subset (isClosed_tsupport _) ((SchwartzMap.tsupport_smulLeftCLM_subset
        (fun t : Fin k → ℝ => (t j : ℂ)) φ).trans inter_subset_left))
  have h1 : ∀ x, stageField A a χ (z x) * φ x =
      ∑ j, (P j x + ((y j : ℂ) * Q j x - Complex.I * R j x)) := fun x => by
    rw [stageField, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [P, Q, R, z, timeCoordinateMultiplier_apply, osiiMinkowskiTimeApproach]
    push_cast
    ring
  have h2 : (∫ x, stageField A a χ (z x) * φ x) =
      ∑ j, ((∫ x, P j x) + ((y j : ℂ) * (∫ x, Q j x) - Complex.I * ∫ x, R j x)) := by
    simp only [h1]
    refine (integral_finsetSum _ fun j _ => (hP j).add (((hQ j).const_mul _).sub
      ((hR j).const_mul _))).trans (Finset.sum_congr rfl fun j _ => ?_)
    refine (integral_add (hP j) (((hQ j).const_mul _).sub ((hR j).const_mul _))).trans ?_
    refine congrArg (_ + ·) ((integral_sub ((hQ j).const_mul _) ((hR j).const_mul _)).trans ?_)
    rw [integral_const_mul, integral_const_mul]
  change G.coupledTimeSliceCLM y hy _ = _ - _ * G.coupledTimeSliceCLM y hy _
  rw [osiiCoupledBoostDeriv_tensor, osiiCoupledSpatialDeriv_axis_tensor, map_sum, map_sum]
  simp only [map_add, map_smul, smul_eq_mul]
  simp only [G.coupledTimeSliceCLM_apply, slice_tensor]
  rw [h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_wickTrace_mul_lineDeriv hA _ y hy j φ hφ]
  change Complex.I * (∫ x, P j x) + (∫ x, R j x) = Complex.I * ((∫ x, P j x) +
    ((y j : ℂ) * (∫ x, Q j x) - Complex.I * ∫ x, R j x)) - Complex.I * ((y j : ℂ) * ∫ x, Q j x)
  linear_combination (∫ x, R j x) * Complex.I_sq

theorem slice_ward (h : IsComplexFamily 3 (complexRep T) S)
    (C : ∀ β : Fin (k + 1) → ι, WordContinuation S k β) (a : Fin 3) (α : Fin (k + 1) → ι)
    {y : Fin k → ℝ} (hy : y ∈ osiiTimePositiveCone k)
    (Φ : 𝓢(Section43TimeSpatialSpace 3 k, ℂ)) :
    osiiCoupledTimeSlice (C α).stage y (osiiCoupledBoostDeriv 3 k a Φ) =
      -(∑ β, boostGen T a α β * osiiCoupledTimeSlice (C β).stage y Φ) -
        Complex.I * osiiCoupledTimeSlice (C α).stage y
          (osiiCoupledSpatialDeriv 3 k (osiiSpatialAxisCLM 3 k a y) Φ) := by
  let J := fun β => (C β).growth.coupledTimeSliceCLM y hy
  let L := (J α).comp (osiiCoupledBoostDeriv 3 k a)
  let M := -(∑ β, boostGen T a α β • J β) - Complex.I •
    (J α).comp (osiiCoupledSpatialDeriv 3 k (osiiSpatialAxisCLM 3 k a y))
  have hM : ∀ Ψ, M Ψ = -(∑ β, boostGen T a α β * osiiCoupledTimeSlice (C β).stage y Ψ) -
      Complex.I * osiiCoupledTimeSlice (C α).stage y
        (osiiCoupledSpatialDeriv 3 k (osiiSpatialAxisCLM 3 k a y) Ψ) := fun Ψ => by
    simp only [M, J, sub_apply, neg_apply, sum_apply, smul_apply, smul_eq_mul]
    rfl
  suffices hLM : L = M from (DFunLike.congr_fun hLM Φ).trans (hM Φ)
  refine OSIIFullTimeStageVladimirovGrowthData.section43TimeSpatial_clm_eq_of_eq_on_timeSpatialTensor
    L M fun φ χ => ?_
  have hT : Continuous fun ψ : 𝓢(Fin k → ℝ, ℂ) => section43TimeSpatialTensor 3 k ψ χ := by
    have h1 := (nPointTimeSpatialSchwartzCLE (d := 3) (n := k)).continuous.comp
      (section43TimeSpatialTensorCLM 3 k χ).continuous
    refine h1.congr fun ψ => ?_
    simp only [Function.comp_apply, section43TimeSpatialTensorCLM_apply,
      section43NPointTimeSpatialTensor, ContinuousLinearEquiv.apply_symm_apply]
  refine (SchwartzMap.dense_hasCompactSupport_osr (m := k)).induction (fun ψ hψ => ?_)
    (isClosed_eq (L.continuous.comp hT) (M.continuous.comp hT)) φ
  refine (slice_boost_eq _ (C α).growth a hy ψ hψ χ).trans (Eq.trans ?_ (hM _).symm)
  refine congrArg (· - _) ?_
  have h1 : ∀ x, stageField (C α).stage a χ (osiiMinkowskiTimeApproach y x 1) * ψ x =
      Complex.I * ∑ β, boostGen T a α β *
        ((C β).stage.distribution (osiiMinkowskiTimeApproach y x 1) χ * ψ x) := fun x => by
    have h2 := wardDefect_eq_zero h C a α χ (osiiMinkowskiTimeApproach_mem (t := x) hy one_pos)
    rw [wardDefect, sub_eq_zero] at h2
    rw [h2, mul_assoc, Finset.sum_mul]
    simp only [mul_assoc]
  simp only [h1, slice_tensor]
  rw [integral_const_mul, integral_finsetSum _ fun β _ =>
    (integrable_wick (differentiableOn_stage C β χ) hy ψ hψ).const_mul _]
  simp only [integral_const_mul]
  linear_combination (∑ β, boostGen T a α β * ∫ x,
    (C β).stage.distribution (osiiMinkowskiTimeApproach y x 1) χ * ψ x) * Complex.I_sq

theorem boundary_ward (h : IsComplexFamily 3 (complexRep T) S)
    (C : ∀ β : Fin (k + 1) → ι, WordContinuation S k β) (a : Fin 3) (α : Fin (k + 1) → ι)
    (Φ : 𝓢(Section43TimeSpatialSpace 3 k, ℂ)) :
    (C α).boundary.timeSpatialBoundary (osiiCoupledBoostDeriv 3 k a Φ) =
      -∑ β, boostGen T a α β * (C β).boundary.timeSpatialBoundary Φ := by
  let η : Fin k → ℝ := fun _ => 1
  have hη : η ∈ osiiTimePositiveCone k := fun _ => one_pos
  let Ψ := osiiCoupledSpatialDeriv 3 k (osiiSpatialAxisCLM 3 k a η) Φ
  have hl := fun β Θ => (C β).growth.tendsto_coupledTimeBoundary (C β).boundary η hη Θ
  have hu : Tendsto (fun u : ℝ => Complex.I * ((u : ℂ) *
      osiiCoupledTimeSlice (C α).stage (u • η) Ψ)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using (h1.mul (hl α Ψ)).const_mul Complex.I
  have hr : Tendsto (fun u : ℝ => -(∑ β, boostGen T a α β *
      osiiCoupledTimeSlice (C β).stage (u • η) Φ) - Complex.I * ((u : ℂ) *
        osiiCoupledTimeSlice (C α).stage (u • η) Ψ)) (𝓝[>] 0)
      (𝓝 (-(∑ β, boostGen T a α β * (C β).boundary.timeSpatialBoundary Φ) - 0)) :=
    (tendsto_finsetSum _ fun β _ => (hl β Φ).const_mul _).neg.sub hu
  rw [sub_zero] at hr
  refine tendsto_nhds_unique (hl α _) (hr.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hy := osiiTimePositiveCone_isCone k η hη u hu
  rw [slice_ward h C a α hy Φ, map_smul, osiiCoupledSpatialDeriv_smul]
  refine congrArg (fun c => -(∑ β, boostGen T a α β *
    osiiCoupledTimeSlice (C β).stage (u • η) Φ) - Complex.I * c) ?_
  exact (((C α).growth.coupledTimeSliceCLM (u • η) hy).map_smul (u : ℂ) Ψ).symm

end PhysProof.Bridge

end

noncomputable section

open MeasureTheory OSReconstruction OSReconstruction.OSIIChapterVI Set Topology
open PhysProof.OSSchwartz (TensorType)
open PhysProof.Spin (lorentzRep)
open scoped SchwartzMap

namespace PhysProof.Bridge

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : TensorType ι} {S : FamilyFunctions ι 3} {k : ℕ}

def coupledMove (k : ℕ) (a : Fin 3) (t : ℝ) :
    𝓢(Section43TimeSpatialSpace 3 k, ℂ) →L[ℂ] 𝓢(Section43TimeSpatialSpace 3 k, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (osiiCoupledBoostCLE 3 k a t)

theorem hasDerivAt_move (B : 𝓢(Section43TimeSpatialSpace 3 k, ℂ) →L[ℂ] ℂ) (a : Fin 3)
    (Φ : 𝓢(Section43TimeSpatialSpace 3 k, ℂ))
    (hΦ : HasCompactSupport (Φ : Section43TimeSpatialSpace 3 k → ℂ)) (t : ℝ) :
    HasDerivAt (fun u => B (coupledMove k a u Φ))
      (B (osiiCoupledBoostDeriv 3 k a (coupledMove k a t Φ))) t := by
  have hinv : Continuous fun p : ℝ × Section43TimeSpatialSpace 3 k =>
      (osiiCoupledBoostCLE 3 k a p.1).symm p.2 := by
    have h1 := (contDiff_osiiCoupledBoostCLE (d := 3) (k := k) a).continuous.comp
      ((continuous_fst (X := ℝ) (Y := Section43TimeSpatialSpace 3 k)).neg.prodMk continuous_snd)
    exact h1.congr fun p => by rw [osiiCoupledBoostCLE_symm]; rfl
  refine hasDerivAt_compactLinearAction_pairing B (osiiCoupledBoostCLE 3 k a)
    (contDiff_osiiCoupledBoostCLE a) hinv Φ hΦ t _ fun x => ?_
  have h1 : osiiCoupledBoostDeriv 3 k a (coupledMove k a t Φ) x =
      fderiv ℝ (Φ : Section43TimeSpatialSpace 3 k → ℂ) (osiiCoupledBoostCLE 3 k a t x)
        (osiiCoupledBoostCLE 3 k a t (osiiCoupledBoostGenerator 3 k a x)) := by
    change fderiv ℝ ((Φ : Section43TimeSpatialSpace 3 k → ℂ) ∘ osiiCoupledBoostCLE 3 k a t) x
      (osiiCoupledBoostGenerator 3 k a x) = _
    rw [(osiiCoupledBoostCLE 3 k a t).comp_right_fderiv]
    rfl
  rw [h1]
  exact (Φ.hasFDerivAt _).comp_hasDerivAt t (hasDerivAt_osiiCoupledBoostCLE a x t)

theorem timeSpatial_boost (h : IsComplexFamily 3 (complexRep T) S)
    (C : ∀ β : Fin (k + 1) → ι, WordContinuation S k β) (a : Fin 3) (t : ℝ)
    (α : Fin (k + 1) → ι) (Φ : 𝓢(Section43TimeSpatialSpace 3 k, ℂ)) :
    (C α).boundary.timeSpatialBoundary Φ = ∑ β, wordRep T (cBoost a t) α β *
      (C β).boundary.timeSpatialBoundary (coupledMove k a t Φ) := by
  refine dense_compact_schwartz.induction (fun Ψ hΨ => ?_) (isClosed_eq
    (ContinuousLinearMap.continuous _) (continuous_finsetSum _ fun β _ => continuous_const.mul
      ((ContinuousLinearMap.continuous _).comp (ContinuousLinearMap.continuous _)))) Φ
  let F : ℝ → ℂ := fun s => ∑ β, wordRep T (cBoost a s) α β *
    (C β).boundary.timeSpatialBoundary (coupledMove k a s Ψ)
  have hd : ∀ s, HasDerivAt F 0 s := fun s => by
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun β _ =>
      (hasDerivAt_wordRep T a α β s).mul
        (hasDerivAt_move (C β).boundary.timeSpatialBoundary a Ψ hΨ s)
    refine h1.congr_deriv ?_
    simp only [boundary_ward h C a, Finset.sum_add_distrib, Finset.sum_mul, mul_neg,
      Finset.sum_neg_distrib, Finset.mul_sum]
    rw [Finset.sum_comm, ← sub_eq_add_neg, sub_eq_zero]
    exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => mul_assoc _ _ _
  have h2 : F 0 = F t := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) 0 t
  have h3 : coupledMove k a 0 Ψ = Ψ := by
    refine SchwartzMap.ext fun x => ?_
    change Ψ (osiiCoupledBoostCLE 3 k a 0 x) = Ψ x
    rw [osiiCoupledBoostCLE_zero]
    rfl
  refine Eq.trans ?_ h2
  simp only [F, h3, Complex.ofReal_zero, cBoost_zero, wordRep_one, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem reduced_boost (h : IsComplexFamily 3 (complexRep T) S)
    (C : ∀ β : Fin (k + 1) → ι, WordContinuation S k β) (a : Fin 3) (t : ℝ)
    (α : Fin (k + 1) → ι) (f : SchwartzNPoint 3 k) :
    (C α).boundary.reducedBoundary f = ∑ β, wordRep T (cBoost a t) α β *
      (C β).boundary.reducedBoundary
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (osiiNPointBoostCLE 3 k a t) f) := by
  let E := nPointTimeSpatialSchwartzCLE (d := 3) (n := k)
  have key : ∀ β g, (C β).boundary.reducedBoundary g =
      (C β).boundary.timeSpatialBoundary (E g) := fun β g => by
    change _ = (C β).boundary.reducedBoundary (E.symm (E g))
    rw [E.symm_apply_apply]
  rw [key, timeSpatial_boost h C a t α]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [key, nPointTimeSpatialSchwartzCLE_boost]
  rfl

theorem reduced_covariant (h : IsComplexFamily 3 (complexRep T) S)
    (C : ∀ β : Fin (k + 1) → ι, WordContinuation S k β) (A : SL2C)
    (α : Fin (k + 1) → ι) (f : SchwartzNPoint 3 k) :
    (C α).boundary.reducedBoundary f = ∑ β, (∏ i, Spin.spin T A (α i) (β i)) *
      (C β).boundary.reducedBoundary (GNS.act (0, A) k f) := by
  revert α f
  refine boost_induction (P := fun A => ∀ (α : Fin (k + 1) → ι) (f : SchwartzNPoint 3 k),
    (C α).boundary.reducedBoundary f = ∑ β, (∏ i, Spin.spin T A (α i) (β i)) *
      (C β).boundary.reducedBoundary (GNS.act (0, A) k f)) (fun a t α f => ?_)
    (fun A B hA hB α f => ?_) A
  · have h1 : ((sl2c_to_lorentz (axisBoost a t))⁻¹).val = LorentzLieGroup.planarBoost 3 a (-t) := by
      rw [← map_inv, axisBoost_inv, lorentz_axisBoost]
    have h2 : Spin.spin T (axisBoost a t) = lorentzRep T (cBoost a ((-t : ℝ) : ℂ)) := by
      rw [← complexify_planarBoost, ← h1]
      rfl
    have h3 : GNS.act (0, axisBoost a t) k f =
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (osiiNPointBoostCLE 3 k a (-t)) f := by
      refine SchwartzMap.ext fun x => congrArg f (funext fun j => ?_)
      change ((sl2c_to_lorentz (axisBoost a t))⁻¹).val.mulVec (x j - 0) =
        (LorentzLieGroup.planarBoost 3 a (-t)).mulVec (x j)
      rw [h1, sub_zero]
    rw [reduced_boost h C a (-t) α f, h2, h3]
    rfl
  · have h1 : GNS.act (0, A * B) k f = GNS.act (0, A) k (GNS.act (0, B) k f) := by
      refine Eq.trans ?_ (GNS.act_mul _ _ f)
      refine congrArg (fun g => GNS.act g k f) (Prod.ext ?_ rfl)
      change (0 : Fin 4 → ℝ) = 0 + lorentzAction (sl2c_to_lorentz A) 0
      rw [zero_add, lorentzAction, Matrix.mulVec_zero]
    have h2 : ∀ γ : Fin (k + 1) → ι, ∏ i, Spin.spin T (A * B) (α i) (γ i) =
        ∑ β : Fin (k + 1) → ι, (∏ i, Spin.spin T B (α i) (β i)) *
          ∏ i, Spin.spin T A (β i) (γ i) := fun γ => by
      simp only [Spin.spin_mul, Matrix.mul_apply, ← Finset.prod_mul_distrib]
      exact Fintype.prod_sum fun i j => Spin.spin T B (α i) j * Spin.spin T A j (γ i)
    rw [hB α f, h1]
    simp only [h2, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hA β, Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ => (mul_assoc _ _ _).symm

end PhysProof.Bridge

end

noncomputable section

open MeasureTheory OSReconstruction Set
open PhysProof.OSSchwartz (TensorType)
open scoped SchwartzMap

namespace PhysProof.Bridge

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : TensorType ι} {S : FamilyFunctions ι 3} {k : ℕ}

theorem frequency_boost (h : IsComplexFamily 3 (complexRep T) S)
    (C : ∀ β : Fin (k + 1) → ι, WordContinuation S k β) (a : Fin 3) (t : ℝ)
    (α : Fin (k + 1) → ι) (φ : 𝓢(Fin (k * (3 + 1)) → ℝ, ℂ)) :
    osiiCanonicalFrequencyDistribution (C α).boundary.reducedBoundary φ =
      ∑ β, wordRep T (cBoost a t) α β *
        osiiCanonicalFrequencyDistribution (C β).boundary.reducedBoundary
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (osiiFlatBoostCLE 3 k a t).symm φ) := by
  refine (reduced_boost h C a t α (_root_.unflattenSchwartzNPoint (d := 3)
    (physicsFourierFlatInvCLM φ))).trans (Finset.sum_congr rfl fun β _ => ?_)
  exact congrArg (fun f => _ * (C β).boundary.reducedBoundary f) (unflatten_flatBoost a t φ).symm

theorem frequency_boostWord (h : IsComplexFamily 3 (complexRep T) S)
    (C : ∀ β : Fin (k + 1) → ι, WordContinuation S k β) (w : List (Fin 3 × ℝ)) :
    ∃ N : (Fin (k + 1) → ι) → (Fin (k + 1) → ι) → ℂ, ∀ α φ,
      osiiCanonicalFrequencyDistribution (C α).boundary.reducedBoundary φ =
        ∑ β, N α β * osiiCanonicalFrequencyDistribution (C β).boundary.reducedBoundary
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (osiiFlatBoostWordCLE 3 k w).symm φ) := by
  induction w with
  | nil =>
    refine ⟨fun α β => if α = β then 1 else 0, fun α φ => ?_⟩
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  | cons b w ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨fun α γ => ∑ β, wordRep T (cBoost b.1 b.2) α β * N β γ, fun α φ => ?_⟩
    rw [frequency_boost h C b.1 b.2 α φ]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hN β, Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ => (mul_assoc _ _ _).symm

theorem reduced_support (h : IsComplexFamily 3 (complexRep T) S)
    (C : ∀ β : Fin (k + 1) → ι, WordContinuation S k β) (α : Fin (k + 1) → ι) :
    HasFourierSupportInDualCone (osiiReducedForwardFlatCone 3 k)
      (osiiCanonicalFrequencyDistribution (C α).boundary.reducedBoundary) := by
  refine hasFourierSupportInDualCone_osiiReducedForwardFlatCone_of_dsupport_subset
    (dsupport_subset_osiiCanonicalFrequencyProductForwardCone_of_vanishing _ fun j y hy φ hφ => ?_)
  obtain ⟨w, hw⟩ := osiiFlatBoostWordCLE_mem_compl j hy
  obtain ⟨N, hN⟩ := frequency_boostWord h C w
  rw [hN α φ]
  refine Finset.sum_eq_zero fun β _ => ?_
  rw [(C β).energy _ (tsupport_boostWord_subset w hw φ hφ), mul_zero]

end PhysProof.Bridge

end

noncomputable section

open OSReconstruction
open PhysProof.OSSchwartz (TensorType)

namespace PhysProof.Bridge

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : TensorType ι} {S : FamilyFunctions ι 3}

def tubeFamily (h : IsComplexFamily 3 (complexRep T) S) (C : FamilyContinuation S) :
    TubeFamily T S where
  w k α := (C k α).boundary.reducedBoundary
  support k α := reduced_support h (C k) α
  covariant k α A f := reduced_covariant h (C k) A α f
  euclidean k α f hc ho := by
    let P : OSIIReducedForwardTubeBoundarySpectralData 3 k :=
      ⟨(C k α).boundary.reducedBoundary, reduced_support h (C k) α⟩
    let H := P.toSpectralData.toForwardTubeBoundaryData.congrBoundary
      P.toSpectralData_reducedBoundaryDistribution
    have hH : H.kernel = P.toSpectralData.kernel :=
      OSIIReducedForwardTubeBoundaryData.congrBoundary_kernel _ _
    have h1 := integral_kernel_euclid (C k α) H f hc ho
    rw [hH] at h1
    exact h1

theorem exists_tubeFamily (h : IsComplexFamily 3 (complexRep T) S) (C : FamilyContinuation S) :
    Nonempty (TubeFamily T S) :=
  ⟨tubeFamily h C⟩

end PhysProof.Bridge

end
