import PhysProof.Linter
import PhysProof.Physics.Gravity.ContractedBianchi
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Util.AssertNoSorry

/-! Charged & de Sitter Black Holes — Exact 4D Reissner–Nordström and Schwarzschild–de Sitter GR. -/

noncomputable section

open Set Filter Topology Matrix
open PhysProof.CoordinateCurvature
open scoped ContDiff

namespace PhysProof.ChargedAndDeSitterBlackHoles

abbrev Coord4 := Fin 4 → ℝ

def einsteinMatrix (g : Coord4 → Matrix (Fin 4) (Fin 4) ℝ) (x : Coord4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  ricciMatrix g x - (scalarCurvature g x / 2) • g x

section StaticSphericalCore

def sphericalMetric (f : ℝ → ℝ) (x : Coord4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-f (x 1), (f (x 1))⁻¹, x 1 ^ 2, x 1 ^ 2 * Real.sin (x 2) ^ 2]

def sphericalMetricInv (f : ℝ → ℝ) (x : Coord4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-(f (x 1))⁻¹, f (x 1), (x 1 ^ 2)⁻¹, (x 1 ^ 2 * Real.sin (x 2) ^ 2)⁻¹]

def sphericalChristoffel (f : ℝ → ℝ) (a b c : Fin 4) : Coord4 → ℝ :=
  match a.val, b.val, c.val with
  | 0, 0, 1 | 0, 1, 0 => fun x => deriv f (x 1) / (2 * f (x 1))
  | 1, 0, 0 => fun x => f (x 1) * deriv f (x 1) / 2
  | 1, 1, 1 => fun x => -(deriv f (x 1) / (2 * f (x 1)))
  | 1, 2, 2 => fun x => -(x 1 * f (x 1))
  | 1, 3, 3 => fun x => -(x 1 * f (x 1)) * Real.sin (x 2) ^ 2
  | 2, 1, 2 | 2, 2, 1 => fun x => (x 1)⁻¹
  | 2, 3, 3 => fun x => -(Real.sin (x 2) * Real.cos (x 2))
  | 3, 1, 3 | 3, 3, 1 => fun x => (x 1)⁻¹
  | 3, 2, 3 | 3, 3, 2 => fun x => Real.cos (x 2) / Real.sin (x 2)
  | _, _, _ => fun _ => 0

structure SphericalHyp (f : ℝ → ℝ) (U : Set Coord4) : Prop where
  isOpen : IsOpen U
  r_ne_zero : ∀ y ∈ U, y 1 ≠ 0
  sin_ne_zero : ∀ y ∈ U, Real.sin (y 2) ≠ 0
  f_ne_zero : ∀ y ∈ U, f (y 1) ≠ 0
  f_diff : ∀ y ∈ U, DifferentiableAt ℝ f (y 1)

private theorem fin4_val_three : ((3 : Fin 4) : ℕ) = 3 := rfl

theorem pd_comp_coord {φ : ℝ → ℝ} {φ' : ℝ} {c : Fin 4} {x : Coord4}
    (hφ : HasDerivAt φ φ' (x c)) (e : Fin 4) :
    pd e (fun y : Coord4 => φ (y c)) x = if e = c then φ' else 0 := by
  have hproj : HasFDerivAt (fun y : Coord4 => y c)
      (ContinuousLinearMap.proj c : Coord4 →L[ℝ] ℝ) x :=
    (ContinuousLinearMap.proj c : Coord4 →L[ℝ] ℝ).hasFDerivAt
  have hcomp : HasFDerivAt (fun y : Coord4 => φ (y c))
      (φ' • (ContinuousLinearMap.proj c : Coord4 →L[ℝ] ℝ)) x :=
    hφ.comp_hasFDerivAt x hproj
  rw [pd, hcomp.fderiv]
  change φ' * (Pi.single e (1 : ℝ) : Coord4) c = _
  simp [Pi.single_apply, eq_comm]

theorem pd_mul_r_theta {φ ψ : ℝ → ℝ} {φ' ψ' : ℝ} {x : Coord4}
    (hφ : HasDerivAt φ φ' (x 1)) (hψ : HasDerivAt ψ ψ' (x 2)) (e : Fin 4) :
    pd e (fun y : Coord4 => φ (y 1) * ψ (y 2)) x =
      (if e = 1 then φ' * ψ (x 2) else 0) + (if e = 2 then φ (x 1) * ψ' else 0) := by
  have h1 : DifferentiableAt ℝ (fun y : Coord4 => φ (y 1)) x :=
    hφ.differentiableAt.comp x (differentiableAt_apply 1 x)
  have h2 : DifferentiableAt ℝ (fun y : Coord4 => ψ (y 2)) x :=
    hψ.differentiableAt.comp x (differentiableAt_apply 2 x)
  rw [pd_mul h1 h2 e, pd_comp_coord hφ e, pd_comp_coord hψ e]
  fin_cases e <;> simp

theorem pd_eq_zero_of_coord_indep {c : Fin 4} {φ : ℝ → ℝ} {e : Fin 4} {x : Coord4}
    (he : e ≠ c) : pd e (fun y : Coord4 => φ (y c)) x = 0 := by
  let v : Coord4 := Pi.single e (1 : ℝ)
  have hv : v c = 0 := by simp [v, Ne.symm he]
  rw [pd]
  by_cases hdiff : DifferentiableAt ℝ (fun y : Coord4 => φ (y c)) x
  · have hline : HasDerivAt ((fun y : Coord4 => φ (y c)) ∘ fun t : ℝ => x + t • v) 0 0 := by
      have hfeq : ((fun y : Coord4 => φ (y c)) ∘ fun t : ℝ => x + t • v) =
          fun _ => φ (x c) := by
        funext t
        simp [hv]
      rw [hfeq]
      exact hasDerivAt_const 0 _
    have hp : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hfd : HasFDerivAt (fun y : Coord4 => φ (y c))
        (fderiv ℝ (fun y : Coord4 => φ (y c)) x) (x + (0 : ℝ) • v) := by
      simpa using hdiff.hasFDerivAt
    exact (hfd.comp_hasDerivAt 0 hp).unique hline
  · rw [fderiv_zero_of_not_differentiableAt hdiff]
    simp

theorem riemann_self_zero (g : Coord4 → Matrix (Fin 4) (Fin 4) ℝ) (a b c : Fin 4) (x : Coord4) :
    riemann g a b c c x = 0 := by
  unfold riemann; simp

theorem sphericalMetric_inv {f : ℝ → ℝ} {x : Coord4}
    (hr : x 1 ≠ 0) (hs : Real.sin (x 2) ≠ 0) (hf : f (x 1) ≠ 0) :
    (sphericalMetric f x)⁻¹ = sphericalMetricInv f x := by
  have hmul : sphericalMetric f x * sphericalMetricInv f x = 1 := by
    unfold sphericalMetric sphericalMetricInv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hf, hr]
    field_simp [hr, hs]
  exact Matrix.inv_eq_right_inv hmul

theorem christoffel_diagonal_four {d : Coord4 → Fin 4 → ℝ} {x : Coord4}
    (hd : ∀ i, d x i ≠ 0) (a b c : Fin 4) :
    2 * d x a * christoffel (fun y => Matrix.diagonal (d y)) a b c x =
      pd b (fun y => Matrix.diagonal (d y) c a) x +
        pd c (fun y => Matrix.diagonal (d y) b a) x -
        pd a (fun y => Matrix.diagonal (d y) b c) x := by
  have hmul : Matrix.diagonal (d x) * Matrix.diagonal (fun i => (d x i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hd i)]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hinv : (Matrix.diagonal (d x))⁻¹ = Matrix.diagonal (fun i => (d x i)⁻¹) :=
    Matrix.inv_eq_right_inv hmul
  have hda : d x a ≠ 0 := hd a
  unfold christoffel
  rw [hinv, Finset.sum_eq_single a]
  · simp only [Matrix.diagonal_apply_eq]
    field_simp [hda]
  · intro k _ hka
    simp [Matrix.diagonal_apply_ne _ (Ne.symm hka)]
  · intro ha
    exact False.elim (ha (Finset.mem_univ a))

theorem christoffel_spherical {f : ℝ → ℝ} {U : Set Coord4} {x : Coord4}
    (h : SphericalHyp f U) (hx : x ∈ U) (a b c : Fin 4) :
    christoffel (sphericalMetric f) a b c x = sphericalChristoffel f a b c x := by
  have hr : x 1 ≠ 0 := h.r_ne_zero x hx
  have hs : Real.sin (x 2) ≠ 0 := h.sin_ne_zero x hx
  have hf0 : f (x 1) ≠ 0 := h.f_ne_zero x hx
  have hfd : HasDerivAt f (deriv f (x 1)) (x 1) := (h.f_diff x hx).hasDerivAt
  have hd_ne : ∀ i : Fin 4,
      (![-f (x 1), (f (x 1))⁻¹, x 1 ^ 2, x 1 ^ 2 * Real.sin (x 2) ^ 2] : Fin 4 → ℝ) i ≠ 0 := by
    intro i; fin_cases i <;> simp [hf0, hr, hs]
  have hpd0 : ∀ e : Fin 4, pd e (fun y : Coord4 => -f (y 1)) x =
      if e = 1 then -deriv f (x 1) else 0 := fun e => pd_comp_coord hfd.neg e
  have hpd1 : ∀ e : Fin 4, pd e (fun y : Coord4 => (f (y 1))⁻¹) x =
      if e = 1 then -(deriv f (x 1) / f (x 1) ^ 2) else 0 := fun e => by
    have hinvd : HasDerivAt (fun r => (f r)⁻¹) (-(deriv f (x 1) / f (x 1) ^ 2)) (x 1) := by
      have := hfd.inv hf0
      convert this using 1
      ring
    exact pd_comp_coord hinvd e
  have hpd2 : ∀ e : Fin 4, pd e (fun y : Coord4 => y 1 ^ 2) x =
      if e = 1 then 2 * x 1 else 0 := fun e => by
    have hsq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * x 1) (x 1) := by
      simpa using hasDerivAt_pow 2 (x 1)
    exact pd_comp_coord hsq e
  have hpd3 : ∀ e : Fin 4, pd e (fun y : Coord4 => y 1 ^ 2 * Real.sin (y 2) ^ 2) x =
      (if e = 1 then 2 * x 1 * Real.sin (x 2) ^ 2 else 0) +
        (if e = 2 then x 1 ^ 2 * (2 * Real.sin (x 2) * Real.cos (x 2)) else 0) := fun e => by
    have hsq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * x 1) (x 1) := by
      simpa using hasDerivAt_pow 2 (x 1)
    have hsin2 : HasDerivAt (fun θ : ℝ => Real.sin θ ^ 2)
        (2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
      have := (Real.hasDerivAt_sin (x 2)).pow 2
      convert this using 1
      ring
    exact pd_mul_r_theta hsq hsin2 e
  have hpd_entry : ∀ e i j : Fin 4,
      pd e (fun y => Matrix.diagonal
        ![-f (y 1), (f (y 1))⁻¹, y 1 ^ 2, y 1 ^ 2 * Real.sin (y 2) ^ 2] i j) x =
      if i = j then
        match i.val with
        | 0 => if e = 1 then -deriv f (x 1) else 0
        | 1 => if e = 1 then -(deriv f (x 1) / f (x 1) ^ 2) else 0
        | 2 => if e = 1 then 2 * x 1 else 0
        | 3 => (if e = 1 then 2 * x 1 * Real.sin (x 2) ^ 2 else 0) +
               (if e = 2 then x 1 ^ 2 * (2 * Real.sin (x 2) * Real.cos (x 2)) else 0)
        | _ => 0
      else 0 := by
    intro e i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, pd_const, hpd0, hpd1, hpd2, hpd3]
  have hdiag := christoffel_diagonal_four
    (d := fun y => ![-f (y 1), (f (y 1))⁻¹, y 1 ^ 2, y 1 ^ 2 * Real.sin (y 2) ^ 2]) hd_ne a b c
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (hd_ne a))
  change 2 * (![-f (x 1), (f (x 1))⁻¹, x 1 ^ 2, x 1 ^ 2 * Real.sin (x 2) ^ 2] : Fin 4 → ℝ) a *
    christoffel (fun y => Matrix.diagonal
      ![-f (y 1), (f (y 1))⁻¹, y 1 ^ 2, y 1 ^ 2 * Real.sin (y 2) ^ 2]) a b c x = _
  rw [hdiag, hpd_entry, hpd_entry, hpd_entry]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [sphericalChristoffel] <;>
    field_simp [hr, hs, hf0]

theorem pd_sph_001 {f : ℝ → ℝ} {x : Coord4} {f' f'' : ℝ} (hf0 : f (x 1) ≠ 0)
    (hfd : HasDerivAt f f' (x 1)) (hfd2 : HasDerivAt (deriv f) f'' (x 1)) (e : Fin 4) :
    pd e (sphericalChristoffel f 0 0 1) x =
      if e = 1 then (f'' * f (x 1) - f' ^ 2) / (2 * f (x 1) ^ 2) else 0 := by
  have hden : HasDerivAt (fun r => 2 * f r) (2 * f') (x 1) := hfd.const_mul 2
  have hq : HasDerivAt (fun r => deriv f r / (2 * f r))
      ((f'' * (2 * f (x 1)) - deriv f (x 1) * (2 * f')) / (2 * f (x 1)) ^ 2) (x 1) :=
    hfd2.div hden (mul_ne_zero two_ne_zero hf0)
  change pd e (fun y : Coord4 => deriv f (y 1) / (2 * f (y 1))) x = _
  rw [pd_comp_coord hq e]
  split_ifs with he
  · rw [hfd.deriv]; field_simp [hf0]
  · rfl

theorem pd_sph_100 {f : ℝ → ℝ} {x : Coord4} {f' f'' : ℝ}
    (hfd : HasDerivAt f f' (x 1)) (hfd2 : HasDerivAt (deriv f) f'' (x 1)) (e : Fin 4) :
    pd e (sphericalChristoffel f 1 0 0) x =
      if e = 1 then (f' ^ 2 + f (x 1) * f'') / 2 else 0 := by
  have hp : HasDerivAt (fun r => f r * deriv f r / 2)
      ((f' * deriv f (x 1) + f (x 1) * f'') / 2) (x 1) :=
    (hfd.mul hfd2).div_const 2
  change pd e (fun y : Coord4 => f (y 1) * deriv f (y 1) / 2) x = _
  rw [pd_comp_coord hp e]
  split_ifs with he
  · rw [hfd.deriv]; ring
  · rfl

theorem pd_sph_122 {f : ℝ → ℝ} {x : Coord4} {f' : ℝ}
    (hfd : HasDerivAt f f' (x 1)) (e : Fin 4) :
    pd e (sphericalChristoffel f 1 2 2) x =
      if e = 1 then -(f (x 1) + x 1 * f') else 0 := by
  have hp : HasDerivAt (fun r => -(r * f r)) (-(1 * f (x 1) + x 1 * f')) (x 1) :=
    ((hasDerivAt_id (x 1)).mul hfd).neg
  change pd e (fun y : Coord4 => -(y 1 * f (y 1))) x = _
  rw [pd_comp_coord hp e]
  split_ifs with he
  · ring
  · rfl

theorem pd_sph_133 {f : ℝ → ℝ} {x : Coord4} {f' : ℝ}
    (hfd : HasDerivAt f f' (x 1)) (e : Fin 4) :
    pd e (sphericalChristoffel f 1 3 3) x =
      (if e = 1 then -(f (x 1) + x 1 * f') * Real.sin (x 2) ^ 2 else 0) +
        (if e = 2 then -(x 1 * f (x 1)) * (2 * Real.sin (x 2) * Real.cos (x 2)) else 0) := by
  have hp : HasDerivAt (fun r => -(r * f r)) (-(1 * f (x 1) + x 1 * f')) (x 1) :=
    ((hasDerivAt_id (x 1)).mul hfd).neg
  have hsin2 : HasDerivAt (fun θ : ℝ => Real.sin θ ^ 2)
      (2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
    have := (Real.hasDerivAt_sin (x 2)).pow 2
    convert this using 1; ring
  change pd e (fun y : Coord4 => -(y 1 * f (y 1)) * Real.sin (y 2) ^ 2) x = _
  rw [pd_mul_r_theta hp hsin2 e]
  fin_cases e <;> simp

theorem pd_sph_221 {f : ℝ → ℝ} {x : Coord4} (hr : x 1 ≠ 0) (e : Fin 4) :
    pd e (sphericalChristoffel f 2 2 1) x = if e = 1 then -(x 1 ^ 2)⁻¹ else 0 :=
  pd_comp_coord (hasDerivAt_inv hr) e

theorem pd_sph_331 {f : ℝ → ℝ} {x : Coord4} (hr : x 1 ≠ 0) (e : Fin 4) :
    pd e (sphericalChristoffel f 3 3 1) x = if e = 1 then -(x 1 ^ 2)⁻¹ else 0 :=
  pd_comp_coord (hasDerivAt_inv hr) e

theorem pd_sph_233 {f : ℝ → ℝ} {x : Coord4} (e : Fin 4) :
    pd e (sphericalChristoffel f 2 3 3) x =
      if e = 2 then -(Real.cos (x 2) ^ 2 - Real.sin (x 2) ^ 2) else 0 := by
  have hsc : HasDerivAt (fun θ : ℝ => -(Real.sin θ * Real.cos θ))
      (-(Real.cos (x 2) ^ 2 - Real.sin (x 2) ^ 2)) (x 2) := by
    have := ((Real.hasDerivAt_sin (x 2)).mul (Real.hasDerivAt_cos (x 2))).neg
    convert this using 1; ring
  exact pd_comp_coord hsc e

theorem pd_sph_332 {f : ℝ → ℝ} {x : Coord4} (hs : Real.sin (x 2) ≠ 0) (e : Fin 4) :
    pd e (sphericalChristoffel f 3 3 2) x = if e = 2 then -(Real.sin (x 2) ^ 2)⁻¹ else 0 := by
  have hq : HasDerivAt (fun θ => Real.cos θ / Real.sin θ)
      ((-Real.sin (x 2) * Real.sin (x 2) - Real.cos (x 2) * Real.cos (x 2)) /
        Real.sin (x 2) ^ 2) (x 2) :=
    (Real.hasDerivAt_cos (x 2)).div (Real.hasDerivAt_sin (x 2)) hs
  change pd e (fun y : Coord4 => Real.cos (y 2) / Real.sin (y 2)) x = _
  rw [pd_comp_coord hq e]
  split_ifs with he
  · have htrig : Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x 2)
    field_simp [hs]
    linear_combination -htrig
  · rfl

theorem ricci_spherical_00 {f : ℝ → ℝ} {U : Set Coord4} {x : Coord4}
    (h : SphericalHyp f U) (hx : x ∈ U) {f' f'' : ℝ}
    (hfd : HasDerivAt f f' (x 1)) (hfd2 : HasDerivAt (deriv f) f'' (x 1)) :
    2 * x 1 * ricci (sphericalMetric f) 0 0 x = f (x 1) * (x 1 * f'' + 2 * f') := by
  have hr := h.r_ne_zero x hx
  have hf0 := h.f_ne_zero x hx
  have hG := christoffel_spherical h hx
  have hpd : ∀ e a b c, pd e (christoffel (sphericalMetric f) a b c) x =
      pd e (sphericalChristoffel f a b c) x := fun e a b c =>
    pd_congr h.isOpen (fun y hy => christoffel_spherical h hy a b c) hx e
  rw [ricci, Fin.sum_univ_four, riemann_self_zero]
  simp only [riemann, Fin.sum_univ_four, hpd, hG, pd_sph_100 hfd hfd2, ite_true]
  simp only [sphericalChristoffel, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
    pd_const]
  rw [hfd.deriv]
  field_simp [hr, hf0]
  ring

theorem ricci_spherical_11 {f : ℝ → ℝ} {U : Set Coord4} {x : Coord4}
    (h : SphericalHyp f U) (hx : x ∈ U) {f' f'' : ℝ}
    (hfd : HasDerivAt f f' (x 1)) (hfd2 : HasDerivAt (deriv f) f'' (x 1)) :
    2 * x 1 * f (x 1) * ricci (sphericalMetric f) 1 1 x = -(x 1 * f'' + 2 * f') := by
  have hr := h.r_ne_zero x hx
  have hf0 := h.f_ne_zero x hx
  have hG := christoffel_spherical h hx
  have hpd : ∀ e a b c, pd e (christoffel (sphericalMetric f) a b c) x =
      pd e (sphericalChristoffel f a b c) x := fun e a b c =>
    pd_congr h.isOpen (fun y hy => christoffel_spherical h hy a b c) hx e
  rw [ricci, Fin.sum_univ_four, riemann_self_zero]
  simp only [riemann, Fin.sum_univ_four, hpd, hG,
    pd_sph_001 hf0 hfd hfd2, pd_sph_221 hr, pd_sph_331 hr, ite_true]
  simp only [sphericalChristoffel, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
    pd_const]
  rw [hfd.deriv]
  field_simp [hr, hf0]
  ring

theorem ricci_spherical_22 {f : ℝ → ℝ} {U : Set Coord4} {x : Coord4}
    (h : SphericalHyp f U) (hx : x ∈ U) {f' : ℝ} (hfd : HasDerivAt f f' (x 1)) :
    ricci (sphericalMetric f) 2 2 x = 1 - f (x 1) - x 1 * f' := by
  have hr := h.r_ne_zero x hx
  have hs := h.sin_ne_zero x hx
  have hf0 := h.f_ne_zero x hx
  have hG := christoffel_spherical h hx
  have hpd : ∀ e a b c, pd e (christoffel (sphericalMetric f) a b c) x =
      pd e (sphericalChristoffel f a b c) x := fun e a b c =>
    pd_congr h.isOpen (fun y hy => christoffel_spherical h hy a b c) hx e
  rw [ricci, Fin.sum_univ_four, riemann_self_zero]
  simp only [riemann, Fin.sum_univ_four, hpd, hG,
    pd_sph_122 hfd, pd_sph_332 hs, ite_true]
  simp only [sphericalChristoffel, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
    pd_const]
  rw [hfd.deriv]
  have hcos : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  field_simp [hr, hs, hf0]
  rw [hcos]
  ring

theorem ricci_spherical_33 {f : ℝ → ℝ} {U : Set Coord4} {x : Coord4}
    (h : SphericalHyp f U) (hx : x ∈ U) {f' : ℝ} (hfd : HasDerivAt f f' (x 1)) :
    ricci (sphericalMetric f) 3 3 x = Real.sin (x 2) ^ 2 * (1 - f (x 1) - x 1 * f') := by
  have hr := h.r_ne_zero x hx
  have hs := h.sin_ne_zero x hx
  have hf0 := h.f_ne_zero x hx
  have hG := christoffel_spherical h hx
  have hpd : ∀ e a b c, pd e (christoffel (sphericalMetric f) a b c) x =
      pd e (sphericalChristoffel f a b c) x := fun e a b c =>
    pd_congr h.isOpen (fun y hy => christoffel_spherical h hy a b c) hx e
  rw [ricci, Fin.sum_univ_four, riemann_self_zero]
  simp only [riemann, Fin.sum_univ_four, hpd, hG,
    pd_sph_133 hfd, pd_sph_233, Fin.reduceEq, ite_true, ite_false]
  simp only [sphericalChristoffel, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
    pd_const]
  rw [hfd.deriv]
  field_simp [hr, hs, hf0]
  ring

theorem ricci_spherical_offdiag {f : ℝ → ℝ} {U : Set Coord4} {x : Coord4}
    (h : SphericalHyp f U) (hx : x ∈ U) {b d : Fin 4} (hbd : b ≠ d) :
    ricci (sphericalMetric f) b d x = 0 := by
  have hG := christoffel_spherical h hx
  have hpd : ∀ e a i j, pd e (christoffel (sphericalMetric f) a i j) x =
      pd e (sphericalChristoffel f a i j) x := fun e a i j =>
    pd_congr h.isOpen (fun y hy => christoffel_spherical h hy a i j) hx e
  have hr0 : ∀ φ : ℝ → ℝ, pd 0 (fun y : Coord4 => φ (y 1)) x = 0 := fun _ =>
    pd_eq_zero_of_coord_indep (c := 1) (e := 0) (by decide)
  have hr2 : ∀ φ : ℝ → ℝ, pd 2 (fun y : Coord4 => φ (y 1)) x = 0 := fun _ =>
    pd_eq_zero_of_coord_indep (c := 1) (e := 2) (by decide)
  have hr3 : ∀ φ : ℝ → ℝ, pd 3 (fun y : Coord4 => φ (y 1)) x = 0 := fun _ =>
    pd_eq_zero_of_coord_indep (c := 1) (e := 3) (by decide)
  have ht0 : ∀ φ : ℝ → ℝ, pd 0 (fun y : Coord4 => φ (y 2)) x = 0 := fun _ =>
    pd_eq_zero_of_coord_indep (c := 2) (e := 0) (by decide)
  have ht1 : ∀ φ : ℝ → ℝ, pd 1 (fun y : Coord4 => φ (y 2)) x = 0 := fun _ =>
    pd_eq_zero_of_coord_indep (c := 2) (e := 1) (by decide)
  have ht3 : ∀ φ : ℝ → ℝ, pd 3 (fun y : Coord4 => φ (y 2)) x = 0 := fun _ =>
    pd_eq_zero_of_coord_indep (c := 2) (e := 3) (by decide)
  fin_cases b <;> fin_cases d
  · exact absurd rfl hbd
  · change ricci (sphericalMetric f) 0 1 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, sphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const,
      hr0 (fun r => deriv f r / (2 * f r))]
    ring
  · change ricci (sphericalMetric f) 0 2 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, sphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const]
    ring
  · change ricci (sphericalMetric f) 0 3 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, sphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const]
    ring
  · change ricci (sphericalMetric f) 1 0 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, sphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const,
      hr0 (fun r => deriv f r / (2 * f r)), hr0 (fun r => -(deriv f r / (2 * f r))),
      hr0 (fun r => r⁻¹)]
    ring
  · exact absurd rfl hbd
  · change ricci (sphericalMetric f) 1 2 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, sphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const,
      hr2 (fun r => deriv f r / (2 * f r)), hr2 (fun r => -(deriv f r / (2 * f r))),
      hr2 (fun r => r⁻¹)]
    ring
  · change ricci (sphericalMetric f) 1 3 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, sphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const,
      hr3 (fun r => deriv f r / (2 * f r)), hr3 (fun r => -(deriv f r / (2 * f r))),
      hr3 (fun r => r⁻¹)]
    ring
  · change ricci (sphericalMetric f) 2 0 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, sphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const,
      ht0 (fun θ => Real.cos θ / Real.sin θ)]
    ring
  · change ricci (sphericalMetric f) 2 1 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, sphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const,
      hr2 (fun r => r⁻¹), ht1 (fun θ => Real.cos θ / Real.sin θ)]
    ring
  · exact absurd rfl hbd
  · change ricci (sphericalMetric f) 2 3 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, sphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const,
      ht3 (fun θ => Real.cos θ / Real.sin θ)]
    ring
  · change ricci (sphericalMetric f) 3 0 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, sphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const]
    ring
  · change ricci (sphericalMetric f) 3 1 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, sphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const,
      hr3 (fun r => r⁻¹)]
    ring
  · change ricci (sphericalMetric f) 3 2 x = 0
    rw [ricci, Fin.sum_univ_four]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, sphericalChristoffel,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, pd_const,
      ht3 (fun θ => Real.cos θ / Real.sin θ)]
    ring
  · exact absurd rfl hbd

theorem scalarCurvature_spherical {f : ℝ → ℝ} {U : Set Coord4} {x : Coord4}
    (h : SphericalHyp f U) (hx : x ∈ U) {f' f'' : ℝ}
    (hfd : HasDerivAt f f' (x 1)) (hfd2 : HasDerivAt (deriv f) f'' (x 1)) :
    x 1 ^ 2 * scalarCurvature (sphericalMetric f) x =
      -(x 1 ^ 2 * f'' + 4 * x 1 * f') + 2 * (1 - f (x 1)) := by
  have hr := h.r_ne_zero x hx
  have hs := h.sin_ne_zero x hx
  have hf0 := h.f_ne_zero x hx
  have h00 : ricci (sphericalMetric f) 0 0 x =
      f (x 1) * (x 1 * f'' + 2 * f') / (2 * x 1) := by
    have h0 := ricci_spherical_00 h hx hfd hfd2
    field_simp [hr]; linarith
  have h11 : ricci (sphericalMetric f) 1 1 x =
      -(x 1 * f'' + 2 * f') / (2 * x 1 * f (x 1)) := by
    have h1 := ricci_spherical_11 h hx hfd hfd2
    field_simp [hr, hf0]; linarith
  unfold scalarCurvature
  rw [sphericalMetric_inv hr hs hf0]
  simp [Fin.sum_univ_four, sphericalMetricInv, h00, h11,
    ricci_spherical_22 h hx hfd, ricci_spherical_33 h hx hfd]
  field_simp [hr, hs, hf0]
  ring

end StaticSphericalCore

section ReissnerNordstrom

def rnF (M Q r : ℝ) : ℝ := 1 - 2 * M / r + Q ^ 2 / r ^ 2

def rnDomain (M Q : ℝ) : Set Coord4 :=
  {x | 0 < x 1 ∧ rnF M Q (x 1) ≠ 0 ∧ Real.sin (x 2) ≠ 0}

def rnMetric (M Q : ℝ) : Coord4 → Matrix (Fin 4) (Fin 4) ℝ :=
  sphericalMetric (rnF M Q)

def radialElectricField (Q : ℝ) (x : Coord4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b =>
    if a = 0 ∧ b = 1 then Q / x 1 ^ 2
    else if a = 1 ∧ b = 0 then -(Q / x 1 ^ 2)
    else 0

def emFieldUpper (g F : Coord4 → Matrix (Fin 4) (Fin 4) ℝ) (x : Coord4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (g x)⁻¹ * F x * (g x)⁻¹

def maxwellBianchi (F : Coord4 → Matrix (Fin 4) (Fin 4) ℝ) (a b c : Fin 4) (x : Coord4) : ℝ :=
  pd a (fun y => F y b c) x + pd b (fun y => F y c a) x + pd c (fun y => F y a b) x

def maxwellDiv (g F : Coord4 → Matrix (Fin 4) (Fin 4) ℝ) (ν : Fin 4) (x : Coord4) : ℝ :=
  ∑ μ : Fin 4, pd μ (fun y => emFieldUpper g F y μ ν) x +
    ∑ μ : Fin 4, ∑ α : Fin 4, christoffel g μ μ α x * emFieldUpper g F x α ν +
    ∑ μ : Fin 4, ∑ α : Fin 4, christoffel g ν μ α x * emFieldUpper g F x μ α

def emStressEnergy (g F : Coord4 → Matrix (Fin 4) (Fin 4) ℝ) (x : Coord4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν =>
    1 / (4 * Real.pi) *
      ((∑ α : Fin 4, ∑ β : Fin 4, F x μ α * (g x)⁻¹ α β * F x ν β) -
        1 / 4 * g x μ ν *
          ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
            F x α β * (g x)⁻¹ α γ * (g x)⁻¹ β δ * F x γ δ)

def invPowTerm (c : ℝ) (n : ℕ) (r : ℝ) : ℝ := c / r ^ n

theorem hasDerivAt_invPowTerm (c : ℝ) (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (invPowTerm c n) (-(n : ℝ) * c / r ^ (n + 1)) r := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ n) ((n : ℝ) * r ^ (n - 1)) r := hasDerivAt_pow n r
  have h2 := h1.fun_inv (pow_ne_zero n hr)
  have h3 := h2.const_mul c
  have heq : invPowTerm c n = fun t => c * (t ^ n)⁻¹ :=
    funext fun t => div_eq_mul_inv c (t ^ n)
  rw [heq]
  refine h3.congr_deriv ?_
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]
    field_simp [hr]

theorem rnF_hasDerivAt (M Q : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (rnF M Q) (2 * M / r ^ 2 - 2 * Q ^ 2 / r ^ 3) r := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * M / t) (-(2 * M) / r ^ 2) r := by
    have h : HasDerivAt (fun t : ℝ => 2 * M / t ^ 1) (-(1 : ℝ) * (2 * M) / r ^ (1 + 1)) r :=
      hasDerivAt_invPowTerm (2 * M) 1 hr
    simp only [pow_one] at h
    exact h.congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => Q ^ 2 / t ^ 2) (-(2 * Q ^ 2) / r ^ 3) r := by
    have h : HasDerivAt (fun t : ℝ => Q ^ 2 / t ^ 2) (-(2 : ℝ) * Q ^ 2 / r ^ (2 + 1)) r :=
      hasDerivAt_invPowTerm (Q ^ 2) 2 hr
    exact h.congr_deriv (by ring)
  have hfun : rnF M Q = fun t => (1 - 2 * M / t) + Q ^ 2 / t ^ 2 := rfl
  rw [hfun]
  exact (((hasDerivAt_const r (1 : ℝ)).fun_sub h1).fun_add h2).congr_deriv (by ring)

theorem rnF_hasDerivAt2 (M Q : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (deriv (rnF M Q)) (-(4 * M) / r ^ 3 + 6 * Q ^ 2 / r ^ 4) r := by
  have hev : deriv (rnF M Q) =ᶠ[𝓝 r] fun t => 2 * M / t ^ 2 - 2 * Q ^ 2 / t ^ 3 := by
    filter_upwards [isOpen_ne.mem_nhds hr] with t ht
    exact (rnF_hasDerivAt M Q ht).deriv
  have h1 : HasDerivAt (fun t : ℝ => 2 * M / t ^ 2) (-(4 * M) / r ^ 3) r := by
    have h : HasDerivAt (fun t : ℝ => 2 * M / t ^ 2) (-(2 : ℝ) * (2 * M) / r ^ (2 + 1)) r :=
      hasDerivAt_invPowTerm (2 * M) 2 hr
    exact h.congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => 2 * Q ^ 2 / t ^ 3) (-(6 * Q ^ 2) / r ^ 4) r := by
    have h : HasDerivAt (fun t : ℝ => 2 * Q ^ 2 / t ^ 3)
        (-(3 : ℝ) * (2 * Q ^ 2) / r ^ (3 + 1)) r :=
      hasDerivAt_invPowTerm (2 * Q ^ 2) 3 hr
    exact h.congr_deriv (by ring)
  exact ((h1.fun_sub h2).congr_of_eventuallyEq hev).congr_deriv (by ring)

theorem rnDomain_sphericalHyp (M Q : ℝ) : SphericalHyp (rnF M Q) (rnDomain M Q) := by
  have hU_open : IsOpen (rnDomain M Q) := by
    have h1 : IsOpen {x : Coord4 | 0 < x 1} :=
      isOpen_lt continuous_const (continuous_apply (1 : Fin 4))
    have hcont : ContinuousOn (fun x : Coord4 => rnF M Q (x 1)) {x : Coord4 | 0 < x 1} := by
      intro x hx
      have h1' : ContinuousAt (rnF M Q) (x 1) := (rnF_hasDerivAt M Q (ne_of_gt hx)).continuousAt
      have h2' : ContinuousAt (fun y : Coord4 => y 1) x :=
        (continuous_apply (1 : Fin 4)).continuousAt
      exact (ContinuousAt.comp (g := rnF M Q)
        (f := fun y : Coord4 => y 1) h1' h2').continuousWithinAt
    have h12 : IsOpen {x : Coord4 | 0 < x 1 ∧ rnF M Q (x 1) ≠ 0} :=
      hcont.isOpen_inter_preimage h1 isOpen_ne
    have h3 : IsOpen {x : Coord4 | Real.sin (x 2) ≠ 0} :=
      isOpen_ne.preimage (Real.continuous_sin.comp (continuous_apply (2 : Fin 4)))
    have heq : rnDomain M Q = {x : Coord4 | 0 < x 1 ∧ rnF M Q (x 1) ≠ 0} ∩
        {x : Coord4 | Real.sin (x 2) ≠ 0} := by
      ext x; simp [rnDomain, and_assoc]
    rw [heq]
    exact h12.inter h3
  exact ⟨hU_open, fun y hy => ne_of_gt hy.1, fun y hy => hy.2.2, fun y hy => hy.2.1,
    fun y hy => (rnF_hasDerivAt M Q (ne_of_gt hy.1)).differentiableAt⟩

theorem radialElectricField_antisymm (Q : ℝ) (x : Coord4) :
    (radialElectricField Q x)ᵀ = -radialElectricField Q x := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [radialElectricField]

theorem radialElectricField_bianchi (Q : ℝ) {x : Coord4} (hr : x 1 ≠ 0) (a b c : Fin 4) :
    maxwellBianchi (radialElectricField Q) a b c x = 0 := by
  have hderiv : HasDerivAt (fun r : ℝ => Q / r ^ 2) (-(2 * Q) / x 1 ^ 3) (x 1) := by
    have h : HasDerivAt (fun r : ℝ => Q / r ^ 2) (-(2 : ℝ) * Q / x 1 ^ (2 + 1)) (x 1) :=
      hasDerivAt_invPowTerm Q 2 hr
    exact h.congr_deriv (by ring)
  have hpe : ∀ e i j : Fin 4, pd e (fun y => radialElectricField Q y i j) x =
      if i = 0 ∧ j = 1 then (if e = 1 then -(2 * Q) / x 1 ^ 3 else 0)
      else if i = 1 ∧ j = 0 then (if e = 1 then 2 * Q / x 1 ^ 3 else 0)
      else 0 := by
    intro e i j
    fin_cases i <;> fin_cases j
    all_goals simp only [radialElectricField, Matrix.of_apply]
    all_goals try (simp [pd_const]; done)
    · simpa using pd_comp_coord hderiv e
    · have h := pd_comp_coord hderiv.fun_neg e
      simpa [neg_div] using h
  unfold maxwellBianchi
  rw [hpe, hpe, hpe]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp <;> ring

theorem rn_emFieldUpper (M Q : ℝ) {x : Coord4} (hx : x ∈ rnDomain M Q) :
    emFieldUpper (rnMetric M Q) (radialElectricField Q) x = -radialElectricField Q x := by
  have hr : x 1 ≠ 0 := ne_of_gt hx.1
  have hs : Real.sin (x 2) ≠ 0 := hx.2.2
  have hf0 : rnF M Q (x 1) ≠ 0 := hx.2.1
  unfold emFieldUpper rnMetric
  rw [sphericalMetric_inv hr hs hf0]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, sphericalMetricInv, radialElectricField] <;>
    field_simp [hr, hf0]

theorem reissnerNordstrom_maxwell_equations (M Q : ℝ) {x : Coord4} (hx : x ∈ rnDomain M Q) :
    (∀ a b c : Fin 4, maxwellBianchi (radialElectricField Q) a b c x = 0) ∧
    (∀ ν : Fin 4, maxwellDiv (rnMetric M Q) (radialElectricField Q) ν x = 0) := by
  have hhyp := rnDomain_sphericalHyp M Q
  have hr : x 1 ≠ 0 := ne_of_gt hx.1
  have hderiv : HasDerivAt (fun r : ℝ => Q / r ^ 2) (-(2 * Q) / x 1 ^ 3) (x 1) := by
    have h : HasDerivAt (fun r : ℝ => Q / r ^ 2) (-(2 : ℝ) * Q / x 1 ^ (2 + 1)) (x 1) :=
      hasDerivAt_invPowTerm Q 2 hr
    exact h.congr_deriv (by ring)
  have hpd_up : ∀ μ ν : Fin 4,
      pd μ (fun y => emFieldUpper (rnMetric M Q) (radialElectricField Q) y μ ν) x =
        if μ = 1 ∧ ν = 0 then -(2 * Q) / x 1 ^ 3 else 0 := by
    intro μ ν
    rw [pd_congr hhyp.isOpen (fun y hy => congrFun (congrFun (rn_emFieldUpper M Q hy) μ) ν) hx μ]
    fin_cases μ <;> fin_cases ν
    all_goals simp only [Matrix.neg_apply, radialElectricField, Matrix.of_apply]
    all_goals try (simp [pd_const]; done)
    · simpa using pd_comp_coord hderiv.fun_neg 0
    · simpa [neg_neg] using pd_comp_coord hderiv 1
  refine ⟨fun a b c => radialElectricField_bianchi Q hr a b c, fun ν => ?_⟩
  unfold maxwellDiv
  simp only [hpd_up, rn_emFieldUpper M Q hx]
  simp only [rnMetric, christoffel_spherical hhyp hx]
  fin_cases ν
  · simp [Fin.sum_univ_four, sphericalChristoffel, radialElectricField]
    field_simp [hr, hx.2.1, hx.2.2]
    ring
  · simp [Fin.sum_univ_four, sphericalChristoffel, radialElectricField]
  · simp [Fin.sum_univ_four, sphericalChristoffel, radialElectricField]
  · simp [Fin.sum_univ_four, sphericalChristoffel, radialElectricField]

theorem reissnerNordstrom_einstein_maxwell (M Q : ℝ) {x : Coord4} (hx : x ∈ rnDomain M Q) :
    scalarCurvature (rnMetric M Q) x = 0 ∧
    ricciMatrix (rnMetric M Q) x =
      (8 * Real.pi) • emStressEnergy (rnMetric M Q) (radialElectricField Q) x ∧
    einsteinMatrix (rnMetric M Q) x =
      (8 * Real.pi) • emStressEnergy (rnMetric M Q) (radialElectricField Q) x := by
  have hhyp := rnDomain_sphericalHyp M Q
  have hr : x 1 ≠ 0 := ne_of_gt hx.1
  have hs : Real.sin (x 2) ≠ 0 := hx.2.2
  have hf0 : rnF M Q (x 1) ≠ 0 := hx.2.1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hfd := rnF_hasDerivAt M Q hr
  have hfd2 := rnF_hasDerivAt2 M Q hr
  have hsc : scalarCurvature (rnMetric M Q) x = 0 := by
    have hsc' := scalarCurvature_spherical hhyp hx hfd hfd2
    apply mul_left_cancel₀ (pow_ne_zero 2 hr)
    rw [mul_zero, rnMetric, hsc']
    unfold rnF
    field_simp [hr]
    ring
  have hric : ricciMatrix (rnMetric M Q) x =
      (8 * Real.pi) • emStressEnergy (rnMetric M Q) (radialElectricField Q) x := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [ricciMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, emStressEnergy,
        rnMetric]
      rw [sphericalMetric_inv hr hs hf0]
      fin_cases a
      · have h00 : ricci (sphericalMetric (rnF M Q)) 0 0 x =
            rnF M Q (x 1) * (x 1 * (-(4 * M) / x 1 ^ 3 + 6 * Q ^ 2 / x 1 ^ 4) +
              2 * (2 * M / x 1 ^ 2 - 2 * Q ^ 2 / x 1 ^ 3)) / (2 * x 1) := by
          rw [eq_div_iff (mul_ne_zero two_ne_zero hr), mul_comm]
          exact ricci_spherical_00 hhyp hx hfd hfd2
        change ricci (sphericalMetric (rnF M Q)) 0 0 x = _
        rw [h00]
        simp [Fin.sum_univ_four, sphericalMetric, sphericalMetricInv, radialElectricField]
        field_simp [hr, hf0, hpi]
        ring
      · have h11 : ricci (sphericalMetric (rnF M Q)) 1 1 x =
            -(x 1 * (-(4 * M) / x 1 ^ 3 + 6 * Q ^ 2 / x 1 ^ 4) +
              2 * (2 * M / x 1 ^ 2 - 2 * Q ^ 2 / x 1 ^ 3)) / (2 * x 1 * rnF M Q (x 1)) := by
          rw [eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hr) hf0), mul_comm]
          exact ricci_spherical_11 hhyp hx hfd hfd2
        change ricci (sphericalMetric (rnF M Q)) 1 1 x = _
        rw [h11]
        simp [Fin.sum_univ_four, sphericalMetric, sphericalMetricInv, radialElectricField]
        field_simp [hr, hf0, hpi]
        ring
      · change ricci (sphericalMetric (rnF M Q)) 2 2 x = _
        rw [ricci_spherical_22 hhyp hx hfd]
        simp [Fin.sum_univ_four, sphericalMetric, sphericalMetricInv, radialElectricField]
        field_simp [hr, hf0, hpi]
        unfold rnF
        field_simp [hr]
        ring
      · change ricci (sphericalMetric (rnF M Q)) 3 3 x = _
        rw [ricci_spherical_33 hhyp hx hfd]
        simp [Fin.sum_univ_four, sphericalMetric, sphericalMetricInv, radialElectricField]
        field_simp [hr, hs, hf0, hpi]
        unfold rnF
        field_simp [hr]
        ring
    · simp only [ricciMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, emStressEnergy,
        rnMetric]
      rw [ricci_spherical_offdiag hhyp hx hab, sphericalMetric_inv hr hs hf0]
      fin_cases a <;> fin_cases b
      all_goals try exact absurd rfl hab
      all_goals
        simp [Fin.sum_univ_four, sphericalMetric, sphericalMetricInv, radialElectricField]
  refine ⟨hsc, hric, ?_⟩
  unfold einsteinMatrix
  rw [hsc, zero_div, zero_smul, sub_zero, hric]

theorem reissnerNordstrom_4d_witness :
    let x : Coord4 := ![0, 4, Real.pi / 2, 0]
    x ∈ rnDomain 1 (1 / 2) ∧
    scalarCurvature (rnMetric 1 (1 / 2)) x = 0 ∧
    (∀ ν : Fin 4, maxwellDiv (rnMetric 1 (1 / 2)) (radialElectricField (1 / 2)) ν x = 0) ∧
    einsteinMatrix (rnMetric 1 (1 / 2)) x =
      (8 * Real.pi) • emStressEnergy (rnMetric 1 (1 / 2)) (radialElectricField (1 / 2)) x ∧
    ricciMatrix (rnMetric 1 (1 / 2)) x ≠ 0 := by
  intro x
  have hx : x ∈ rnDomain 1 (1 / 2) := by
    refine ⟨by simp [x], ?_, ?_⟩
    · simp [x, rnF]; norm_num
    · simp [x, Real.sin_pi_div_two]
  obtain ⟨hsc, hric, hein⟩ := reissnerNordstrom_einstein_maxwell 1 (1 / 2) hx
  have hmax := (reissnerNordstrom_maxwell_equations 1 (1 / 2) hx).2
  refine ⟨hx, hsc, hmax, hein, ?_⟩
  intro h0
  have h22 := congrFun (congrFun h0 2) 2
  have hval := ricci_spherical_22 (rnDomain_sphericalHyp 1 (1 / 2)) hx
    (rnF_hasDerivAt 1 (1 / 2) (ne_of_gt hx.1))
  simp only [rnMetric, ricciMatrix, Matrix.of_apply, Matrix.zero_apply] at h22
  rw [hval] at h22
  simp [x, rnF] at h22
  norm_num at h22

end ReissnerNordstrom

section SchwarzschildDeSitter

def sdsF (M Λ r : ℝ) : ℝ := 1 - 2 * M / r - Λ / 3 * r ^ 2

def sdsDomain (M Λ : ℝ) : Set Coord4 :=
  {x | 0 < x 1 ∧ sdsF M Λ (x 1) ≠ 0 ∧ Real.sin (x 2) ≠ 0}

def sdsMetric (M Λ : ℝ) : Coord4 → Matrix (Fin 4) (Fin 4) ℝ :=
  sphericalMetric (sdsF M Λ)

theorem sdsF_hasDerivAt (M Λ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (sdsF M Λ) (2 * M / r ^ 2 - 2 * Λ / 3 * r) r := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * M / t) (-(2 * M) / r ^ 2) r := by
    have h : HasDerivAt (fun t : ℝ => 2 * M / t ^ 1) (-(1 : ℝ) * (2 * M) / r ^ (1 + 1)) r :=
      hasDerivAt_invPowTerm (2 * M) 1 hr
    simp only [pow_one] at h
    exact h.congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => Λ / 3 * t ^ 2) (2 * Λ / 3 * r) r := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    exact (hsq.const_mul (Λ / 3)).congr_deriv (by ring)
  have hfun : sdsF M Λ = fun t => (1 - 2 * M / t) - Λ / 3 * t ^ 2 := rfl
  rw [hfun]
  exact (((hasDerivAt_const r (1 : ℝ)).fun_sub h1).fun_sub h2).congr_deriv (by ring)

theorem sdsF_hasDerivAt2 (M Λ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (deriv (sdsF M Λ)) (-(4 * M) / r ^ 3 - 2 * Λ / 3) r := by
  have hev : deriv (sdsF M Λ) =ᶠ[𝓝 r] fun t => 2 * M / t ^ 2 - 2 * Λ / 3 * t := by
    filter_upwards [isOpen_ne.mem_nhds hr] with t ht
    exact (sdsF_hasDerivAt M Λ ht).deriv
  have h1 : HasDerivAt (fun t : ℝ => 2 * M / t ^ 2) (-(4 * M) / r ^ 3) r := by
    have h : HasDerivAt (fun t : ℝ => 2 * M / t ^ 2) (-(2 : ℝ) * (2 * M) / r ^ (2 + 1)) r :=
      hasDerivAt_invPowTerm (2 * M) 2 hr
    exact h.congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => 2 * Λ / 3 * t) (2 * Λ / 3) r := by
    simpa using (hasDerivAt_id r).const_mul (2 * Λ / 3)
  exact ((h1.fun_sub h2).congr_of_eventuallyEq hev).congr_deriv (by ring)

theorem sdsDomain_sphericalHyp (M Λ : ℝ) : SphericalHyp (sdsF M Λ) (sdsDomain M Λ) := by
  have hU_open : IsOpen (sdsDomain M Λ) := by
    have h1 : IsOpen {x : Coord4 | 0 < x 1} :=
      isOpen_lt continuous_const (continuous_apply (1 : Fin 4))
    have hcont : ContinuousOn (fun x : Coord4 => sdsF M Λ (x 1)) {x : Coord4 | 0 < x 1} := by
      intro x hx
      have h1' : ContinuousAt (sdsF M Λ) (x 1) := (sdsF_hasDerivAt M Λ (ne_of_gt hx)).continuousAt
      have h2' : ContinuousAt (fun y : Coord4 => y 1) x :=
        (continuous_apply (1 : Fin 4)).continuousAt
      exact (ContinuousAt.comp (g := sdsF M Λ)
        (f := fun y : Coord4 => y 1) h1' h2').continuousWithinAt
    have h12 : IsOpen {x : Coord4 | 0 < x 1 ∧ sdsF M Λ (x 1) ≠ 0} :=
      hcont.isOpen_inter_preimage h1 isOpen_ne
    have h3 : IsOpen {x : Coord4 | Real.sin (x 2) ≠ 0} :=
      isOpen_ne.preimage (Real.continuous_sin.comp (continuous_apply (2 : Fin 4)))
    have heq : sdsDomain M Λ = {x : Coord4 | 0 < x 1 ∧ sdsF M Λ (x 1) ≠ 0} ∩
        {x : Coord4 | Real.sin (x 2) ≠ 0} := by
      ext x; simp [sdsDomain, and_assoc]
    rw [heq]
    exact h12.inter h3
  exact ⟨hU_open, fun y hy => ne_of_gt hy.1, fun y hy => hy.2.2, fun y hy => hy.2.1,
    fun y hy => (sdsF_hasDerivAt M Λ (ne_of_gt hy.1)).differentiableAt⟩

theorem schwarzschildDeSitter_einstein_lambda (M Λ : ℝ) {x : Coord4} (hx : x ∈ sdsDomain M Λ) :
    scalarCurvature (sdsMetric M Λ) x = 4 * Λ ∧
    ricciMatrix (sdsMetric M Λ) x = Λ • sdsMetric M Λ x ∧
    einsteinMatrix (sdsMetric M Λ) x + Λ • sdsMetric M Λ x = 0 := by
  have hhyp := sdsDomain_sphericalHyp M Λ
  have hr : x 1 ≠ 0 := ne_of_gt hx.1
  have hf0 : sdsF M Λ (x 1) ≠ 0 := hx.2.1
  have hfd := sdsF_hasDerivAt M Λ hr
  have hfd2 := sdsF_hasDerivAt2 M Λ hr
  have hsc : scalarCurvature (sdsMetric M Λ) x = 4 * Λ := by
    have hsc' := scalarCurvature_spherical hhyp hx hfd hfd2
    apply mul_left_cancel₀ (pow_ne_zero 2 hr)
    rw [sdsMetric, hsc']
    unfold sdsF
    field_simp [hr]
    ring
  have hric : ricciMatrix (sdsMetric M Λ) x = Λ • sdsMetric M Λ x := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [ricciMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, sdsMetric]
      fin_cases a
      · apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hr)
        change 2 * x 1 * ricci (sphericalMetric (sdsF M Λ)) 0 0 x =
          2 * x 1 * (Λ * sphericalMetric (sdsF M Λ) x 0 0)
        rw [ricci_spherical_00 hhyp hx hfd hfd2]
        simp only [sphericalMetric, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
        field_simp [hr]; ring
      · apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hr) hf0)
        change 2 * x 1 * sdsF M Λ (x 1) * ricci (sphericalMetric (sdsF M Λ)) 1 1 x =
          2 * x 1 * sdsF M Λ (x 1) * (Λ * sphericalMetric (sdsF M Λ) x 1 1)
        rw [ricci_spherical_11 hhyp hx hfd hfd2]
        simp [sphericalMetric]
        field_simp [hr, hf0]; ring
      · change ricci (sphericalMetric (sdsF M Λ)) 2 2 x = Λ * sphericalMetric (sdsF M Λ) x 2 2
        rw [ricci_spherical_22 hhyp hx hfd]
        simp only [sphericalMetric, Matrix.diagonal_apply_eq, Matrix.cons_val]
        unfold sdsF; field_simp [hr]; ring
      · change ricci (sphericalMetric (sdsF M Λ)) 3 3 x = Λ * sphericalMetric (sdsF M Λ) x 3 3
        rw [ricci_spherical_33 hhyp hx hfd]
        simp only [sphericalMetric, Matrix.diagonal_apply_eq, Matrix.cons_val]
        unfold sdsF; field_simp [hr]; ring
    · simp only [ricciMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, sdsMetric]
      rw [ricci_spherical_offdiag hhyp hx hab]
      simp [sphericalMetric, Matrix.diagonal_apply_ne _ hab]
  refine ⟨hsc, hric, ?_⟩
  unfold einsteinMatrix
  rw [hsc, hric]
  ext a b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  ring

theorem schwarzschildDeSitter_nariai_horizons {M Λ : ℝ}
    (hM : 0 < M) (hΛ : 0 < Λ) (hNar : 9 * Λ * M ^ 2 < 1) :
    ∃ r_b r_c : ℝ,
      2 * M < r_b ∧ r_b < 3 * M ∧ 3 * M < r_c ∧
      sdsF M Λ r_b = 0 ∧ sdsF M Λ r_c = 0 ∧
      0 < deriv (sdsF M Λ) r_b ∧ deriv (sdsF M Λ) r_c < 0 ∧
      0 < -(deriv (sdsF M Λ) r_c / 2) ∧
      -(deriv (sdsF M Λ) r_c / 2) < deriv (sdsF M Λ) r_b / 2 := by
  let p : ℝ → ℝ := fun r => r - 2 * M - Λ / 3 * r ^ 3
  have hp_cont : Continuous p :=
    (continuous_id.sub continuous_const).sub (continuous_const.mul (continuous_pow 3))
  have hp2 : p (2 * M) < 0 := by
    have hcube : 0 < Λ / 3 * (2 * M) ^ 3 := by positivity
    simp only [p]
    linarith
  have hp3 : 0 < p (3 * M) := by
    have heq : p (3 * M) = M * (1 - 9 * Λ * M ^ 2) := by simp only [p]; ring
    rw [heq]
    exact mul_pos hM (by linarith)
  let R : ℝ := 3 * M + 3 / Λ + 2
  have h3R : 3 * M < R := by
    have : 0 < 3 / Λ := div_pos (by norm_num) hΛ
    linarith
  have hR_pos : 0 < R := by linarith
  have hpR : p R < 0 := by
    have hfac : 1 < Λ / 3 * R ^ 2 := by
      rcases le_or_gt Λ 3 with hle | hgt
      · have h1 : 3 / Λ < R := by linarith
        have h2 : 1 ≤ 3 / Λ := (one_le_div hΛ).2 hle
        have h3 : (3 / Λ) ^ 2 < R ^ 2 := by nlinarith
        have h4 : 1 ≤ Λ / 3 * (3 / Λ) ^ 2 := by
          have : Λ / 3 * (3 / Λ) ^ 2 = 3 / Λ := by field_simp [hΛ.ne']
          linarith
        nlinarith
      · have h1 : 2 < R := by
          have : 0 < 3 / Λ := div_pos (by norm_num) hΛ
          linarith
        nlinarith
    have hprod : R < Λ / 3 * R ^ 3 := by nlinarith
    simp only [p]
    linarith
  have hmem_b : (0 : ℝ) ∈ Ioo (p (2 * M)) (p (3 * M)) := ⟨hp2, hp3⟩
  obtain ⟨r_b, ⟨hrb_gt, hrb_lt⟩, hpb⟩ :=
    intermediate_value_Ioo (by linarith : 2 * M ≤ 3 * M) hp_cont.continuousOn hmem_b
  have hmem_c : (0 : ℝ) ∈ Ioo (p R) (p (3 * M)) := ⟨hpR, hp3⟩
  obtain ⟨r_c, ⟨hrc_gt, _⟩, hpc⟩ :=
    intermediate_value_Ioo' (by linarith : 3 * M ≤ R) hp_cont.continuousOn hmem_c
  have hrb_pos : 0 < r_b := by linarith
  have hrc_pos : 0 < r_c := by linarith
  have hfb : sdsF M Λ r_b = 0 := by
    have hEq : r_b * sdsF M Λ r_b = p r_b := by
      unfold sdsF; simp only [p]; field_simp [hrb_pos.ne']
    exact (mul_eq_zero.1 (hEq.trans hpb)).resolve_left hrb_pos.ne'
  have hfc : sdsF M Λ r_c = 0 := by
    have hEq : r_c * sdsF M Λ r_c = p r_c := by
      unfold sdsF; simp only [p]; field_simp [hrc_pos.ne']
    exact (mul_eq_zero.1 (hEq.trans hpc)).resolve_left hrc_pos.ne'
  have hvieta : Λ * (r_c ^ 2 + r_c * r_b + r_b ^ 2) = 3 := by
    have hdiff : (r_c - r_b) * (Λ / 3 * (r_c ^ 2 + r_c * r_b + r_b ^ 2) - 1) = 0 := by
      have : (r_c - r_b) * (Λ / 3 * (r_c ^ 2 + r_c * r_b + r_b ^ 2) - 1) = p r_b - p r_c := by
        simp only [p]; ring
      rw [this, hpb, hpc, sub_self]
    have hrcb : r_c - r_b ≠ 0 := by linarith
    have h0 := (mul_eq_zero.1 hdiff).resolve_left hrcb
    linarith
  have hdb : deriv (sdsF M Λ) r_b = (1 - Λ * r_b ^ 2) / r_b := by
    rw [(sdsF_hasDerivAt M Λ hrb_pos.ne').deriv]
    have h2M : 2 * M = r_b - Λ / 3 * r_b ^ 3 := by simp only [p] at hpb; linarith
    rw [h2M]; field_simp [hrb_pos.ne']; ring
  have hdc : deriv (sdsF M Λ) r_c = (1 - Λ * r_c ^ 2) / r_c := by
    rw [(sdsF_hasDerivAt M Λ hrc_pos.ne').deriv]
    have h2M : 2 * M = r_c - Λ / 3 * r_c ^ 3 := by simp only [p] at hpc; linarith
    rw [h2M]; field_simp [hrc_pos.ne']; ring
  have hΛb : Λ * r_b ^ 2 < 1 := by nlinarith
  have hΛc : 1 < Λ * r_c ^ 2 := by nlinarith
  have hdb_pos : 0 < deriv (sdsF M Λ) r_b := by
    rw [hdb]; exact div_pos (by linarith) hrb_pos
  have hdc_neg : deriv (sdsF M Λ) r_c < 0 := by
    rw [hdc]; exact div_neg_of_neg_of_pos (by linarith) hrc_pos
  have hdiff_k : deriv (sdsF M Λ) r_b / 2 - -(deriv (sdsF M Λ) r_c / 2) =
      Λ * (r_c - r_b) ^ 2 * (r_c + r_b) / (6 * r_b * r_c) := by
    have hone : (1 : ℝ) = Λ * (r_c ^ 2 + r_c * r_b + r_b ^ 2) / 3 := by linarith
    rw [hdb, hdc, hone]
    field_simp [hrb_pos.ne', hrc_pos.ne']
    ring
  have hdiff_pos : 0 < deriv (sdsF M Λ) r_b / 2 - -(deriv (sdsF M Λ) r_c / 2) := by
    rw [hdiff_k]
    have hsub_pos : 0 < r_c - r_b := by linarith
    positivity
  exact ⟨r_b, r_c, hrb_gt, hrb_lt, hrc_gt, hfb, hfc, hdb_pos, hdc_neg,
    by linarith, by linarith⟩

theorem schwarzschildDeSitter_superNariai_no_horizon {M Λ : ℝ}
    (hM : 0 < M) (hΛ : 0 < Λ) (hSuper : 1 < 9 * Λ * M ^ 2) :
    ∀ r : ℝ, 0 < r → sdsF M Λ r < 0 := by
  intro r hr
  have hcub : r - 2 * M - Λ / 3 * r ^ 3 < 0 := by
    rcases le_or_gt r (2 * M) with hle | hgt
    · have hpos : 0 < Λ / 3 * r ^ 3 := by positivity
      linarith
    · have h1 : 0 ≤ Λ / 3 * (r - 3 * M) ^ 2 * (r + 6 * M) := by positivity
      have h2 : r - 2 * M - Λ / 3 * r ^ 3 =
          (1 - 9 * Λ * M ^ 2) * (r - 2 * M) -
            Λ / 3 * (r - 3 * M) ^ 2 * (r + 6 * M) := by ring
      have h3 : (1 - 9 * Λ * M ^ 2) * (r - 2 * M) < 0 := by nlinarith
      linarith
  have hEq : r * sdsF M Λ r = r - 2 * M - Λ / 3 * r ^ 3 := by
    unfold sdsF; field_simp [hr.ne']
  nlinarith

theorem schwarzschildDeSitter_4d_witness :
    let M : ℝ := 1
    let Λ : ℝ := 1 / 27
    let x : Coord4 := ![0, 3, Real.pi / 2, 0]
    0 < M ∧ 0 < Λ ∧ 9 * Λ * M ^ 2 < 1 ∧
    x ∈ sdsDomain M Λ ∧
    scalarCurvature (sdsMetric M Λ) x = 4 * Λ ∧
    ricciMatrix (sdsMetric M Λ) x = Λ • sdsMetric M Λ x ∧
    einsteinMatrix (sdsMetric M Λ) x + Λ • sdsMetric M Λ x = 0 := by
  intro M Λ x
  have hx : x ∈ sdsDomain M Λ := by
    refine ⟨by simp [x], ?_, ?_⟩
    · simp [x, M, Λ, sdsF]; norm_num
    · simp [x, Real.sin_pi_div_two]
  obtain ⟨hsc, hric, hein⟩ := schwarzschildDeSitter_einstein_lambda M Λ hx
  exact ⟨by norm_num [M], by norm_num [Λ], by norm_num [M, Λ], hx, hsc, hric, hein⟩

end SchwarzschildDeSitter

end PhysProof.ChargedAndDeSitterBlackHoles

namespace PhysProof.ChargedAndDeSitterBlackHoles
assert_no_sorry radialElectricField_antisymm
assert_no_sorry reissnerNordstrom_maxwell_equations
assert_no_sorry reissnerNordstrom_einstein_maxwell
assert_no_sorry reissnerNordstrom_4d_witness
assert_no_sorry schwarzschildDeSitter_einstein_lambda
assert_no_sorry schwarzschildDeSitter_nariai_horizons
assert_no_sorry schwarzschildDeSitter_superNariai_no_horizon
assert_no_sorry schwarzschildDeSitter_4d_witness
assert_pure_kernel radialElectricField_antisymm
assert_pure_kernel reissnerNordstrom_maxwell_equations
assert_pure_kernel reissnerNordstrom_einstein_maxwell
assert_pure_kernel reissnerNordstrom_4d_witness
assert_pure_kernel schwarzschildDeSitter_einstein_lambda
assert_pure_kernel schwarzschildDeSitter_nariai_horizons
assert_pure_kernel schwarzschildDeSitter_superNariai_no_horizon
assert_pure_kernel schwarzschildDeSitter_4d_witness
end PhysProof.ChargedAndDeSitterBlackHoles
