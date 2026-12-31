import PhysProof.Physics.QuantumGravity.Extremal5DBlackHoleCounting
import PhysProof.Physics.Gravity.ContractedBianchi
import PhysProof.Physics.Gravity.DiffeoInvariantMatterConservation
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Metatheory.StatementCoupling
import Mathlib.Util.AssertNoSorry

/-! 5D Equal-Charge Extremal Einstein–Maxwell — Equal-charge `threeChargeMetric5D` solves 5D Einstein–Maxwell outside the horizon exactly if 2κq² = 3; the field is put in by hand, no string derivation, horizon or entropy. -/

noncomputable section

open Set Filter Topology Matrix
open PhysProof.CoordinateCurvature
open PhysProof.CurvedDivergenceTheorem
open PhysProof.CurvedFieldConservation
open PhysProof.DiffeoInvariantMatterConservation
open PhysProof.QuantumGravity.Extremal5DBlackHoleCounting
open scoped BigOperators ContDiff

namespace PhysProof.QuantumGravity.Extremal5DEinsteinMaxwell

abbrev Coord5 := Fin 5 → ℝ

def exteriorChart5D : Set Coord5 :=
  {x : Coord5 | 0 < x 1 ∧ Real.sin (x 2) ≠ 0 ∧ Real.sin (x 3) ≠ 0}

def minkowskiDiag5D : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal ![-1, 1, 1, 1, 1]

def IsLorentzianMetricAt5D (g : Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  ∃ P : Matrix (Fin 5) (Fin 5) ℝ, P.det ≠ 0 ∧ Pᵀ * g * P = minkowskiDiag5D

def einsteinMatrix5D (g : Coord5 → Matrix (Fin 5) (Fin 5) ℝ) (x : Coord5) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  ricciMatrix g x - (scalarCurvature g x / 2) • g x

def maxwellBianchi5D (F : Coord5 → Matrix (Fin 5) (Fin 5) ℝ) (a b c : Fin 5) (x : Coord5) : ℝ :=
  pd c (fun y => F y a b) x + pd a (fun y => F y b c) x + pd b (fun y => F y c a) x

def maxwellFluxDiv5D (g : Coord5 → Matrix (Fin 5) (Fin 5) ℝ) (A : Coord5 → Coord5)
    (b : Fin 5) (x : Coord5) : ℝ :=
  (volDensity g x)⁻¹ *
    ∑ a : Fin 5, pd a (fun y => volDensity g y * raise2 g (emFieldStrength A) y a b) x

def equalChargeParams (r0 : ℝ) (hr0 : 0 < r0) : FiveDimExtremalMetricParams :=
  ⟨r0, r0, r0, hr0, hr0, hr0⟩

def equalChargeMetric5D (r0 : ℝ) (hr0 : 0 < r0) (x : Coord5) : Matrix (Fin 5) (Fin 5) ℝ :=
  threeChargeMetric5D (equalChargeParams r0 hr0) (x 1) (x 2) (x 3)

def isotropicHarmonicMetric5D (r0 : ℝ) (x : Coord5) : Matrix (Fin 5) (Fin 5) ℝ :=
  let H := harmonicFn r0 (x 1)
  let arealSq := H * x 1 ^ 2
  Matrix.diagonal ![-(H ^ 2)⁻¹, H,
    arealSq, arealSq * Real.sin (x 2) ^ 2, arealSq * Real.sin (x 2) ^ 2 * Real.sin (x 3) ^ 2]

def isotropicHarmonicMetricInv5D (r0 : ℝ) (x : Coord5) : Matrix (Fin 5) (Fin 5) ℝ :=
  let H := harmonicFn r0 (x 1)
  let arealSq := H * x 1 ^ 2
  Matrix.diagonal ![-(H ^ 2), H⁻¹,
    arealSq⁻¹, (arealSq * Real.sin (x 2) ^ 2)⁻¹,
    (arealSq * Real.sin (x 2) ^ 2 * Real.sin (x 3) ^ 2)⁻¹]

def electricPotential5D (q r0 : ℝ) (x : Coord5) : Coord5 :=
  fun a => if a = 0 then q * (harmonicFn r0 (x 1))⁻¹ else 0

section PrivateCore

private theorem fin5_val_three : ((3 : Fin 5) : ℕ) = 3 := rfl
private theorem fin5_val_four : ((4 : Fin 5) : ℕ) = 4 := rfl

private theorem harmonicFn_pos (r0 r : ℝ) : 0 < harmonicFn r0 r := by
  unfold harmonicFn
  have h : 0 ≤ r0 ^ 2 / r ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

private theorem harmonicFn_eq_div (r0 : ℝ) {r : ℝ} (hr : r ≠ 0) :
    harmonicFn r0 r = (r ^ 2 + r0 ^ 2) / r ^ 2 := by
  unfold harmonicFn
  field_simp [hr]

private theorem radialSq_pos (r0 : ℝ) {r : ℝ} (hr : 0 < r) : 0 < r ^ 2 + r0 ^ 2 := by
  have h1 : 0 < r ^ 2 := sq_pos_of_pos hr
  have h2 : 0 ≤ r0 ^ 2 := sq_nonneg r0
  linarith

private theorem exteriorChart5D_isOpen : IsOpen exteriorChart5D := by
  have h1 : IsOpen {x : Coord5 | 0 < x 1} :=
    isOpen_lt continuous_const (continuous_apply (1 : Fin 5))
  have h2 : IsOpen {x : Coord5 | Real.sin (x 2) ≠ 0} :=
    isOpen_ne.preimage (Real.continuous_sin.comp (continuous_apply (2 : Fin 5)))
  have h3 : IsOpen {x : Coord5 | Real.sin (x 3) ≠ 0} :=
    isOpen_ne.preimage (Real.continuous_sin.comp (continuous_apply (3 : Fin 5)))
  have heq : exteriorChart5D =
      {x : Coord5 | 0 < x 1} ∩ ({x : Coord5 | Real.sin (x 2) ≠ 0} ∩
        {x : Coord5 | Real.sin (x 3) ≠ 0}) := by
    ext x; simp [exteriorChart5D]
  rw [heq]
  exact h1.inter (h2.inter h3)

private theorem contDiffOn_coord5 (c : Fin 5) :
    ContDiffOn ℝ ∞ (fun y : Coord5 => y c) exteriorChart5D :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) c).contDiff.contDiffOn

private theorem contDiffOn_harmonicFn5D (r0 : ℝ) :
    ContDiffOn ℝ ∞ (fun y : Coord5 => harmonicFn r0 (y 1)) exteriorChart5D := by
  unfold harmonicFn
  exact contDiffOn_const.add
    (contDiffOn_const.div ((contDiffOn_coord5 1).pow 2)
      (fun y hy => pow_ne_zero 2 hy.1.ne'))

private theorem pd5_comp_coord {φ : ℝ → ℝ} {φ' : ℝ} {c : Fin 5} {x : Coord5}
    (hφ : HasDerivAt φ φ' (x c)) (e : Fin 5) :
    pd e (fun y : Coord5 => φ (y c)) x = if e = c then φ' else 0 := by
  have hproj : HasFDerivAt (fun y : Coord5 => y c)
      (ContinuousLinearMap.proj c : Coord5 →L[ℝ] ℝ) x :=
    (ContinuousLinearMap.proj c : Coord5 →L[ℝ] ℝ).hasFDerivAt
  have hcomp : HasFDerivAt (fun y : Coord5 => φ (y c))
      (φ' • (ContinuousLinearMap.proj c : Coord5 →L[ℝ] ℝ)) x :=
    hφ.comp_hasFDerivAt x hproj
  rw [pd, hcomp.fderiv]
  change φ' * (Pi.single e (1 : ℝ) : Coord5) c = _
  simp [Pi.single_apply, eq_comm]

private theorem pd5_eq_zero_of_const_along {f : Coord5 → ℝ} {e : Fin 5} {x : Coord5}
    (hconst : ∀ t : ℝ, f (x + t • Pi.single e (1 : ℝ)) = f x) :
    pd e f x = 0 := by
  let v : Coord5 := Pi.single e (1 : ℝ)
  rw [pd]
  by_cases hdiff : DifferentiableAt ℝ f x
  · have hline : HasDerivAt (f ∘ fun t : ℝ => x + t • v) 0 0 := by
      have hfeq : (f ∘ fun t : ℝ => x + t • v) = fun _ => f x := funext hconst
      rw [hfeq]
      exact hasDerivAt_const 0 _
    have hp : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hfd : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
      simpa using hdiff.hasFDerivAt
    exact (hfd.comp_hasDerivAt 0 hp).unique hline
  · rw [fderiv_zero_of_not_differentiableAt hdiff]
    simp

private theorem pd5_mul2 {φ ψ : ℝ → ℝ} {φ' ψ' : ℝ} {c1 c2 : Fin 5} {x : Coord5}
    (hφ : HasDerivAt φ φ' (x c1)) (hψ : HasDerivAt ψ ψ' (x c2)) (e : Fin 5) :
    pd e (fun y : Coord5 => φ (y c1) * ψ (y c2)) x =
      (if e = c1 then φ' * ψ (x c2) else 0) + (if e = c2 then φ (x c1) * ψ' else 0) := by
  have h1 : DifferentiableAt ℝ (fun y : Coord5 => φ (y c1)) x :=
    hφ.differentiableAt.comp x (differentiableAt_apply c1 x)
  have h2 : DifferentiableAt ℝ (fun y : Coord5 => ψ (y c2)) x :=
    hψ.differentiableAt.comp x (differentiableAt_apply c2 x)
  rw [pd_mul h1 h2 e, pd5_comp_coord hφ e, pd5_comp_coord hψ e]
  split_ifs <;> ring

private theorem pd5_mul3 {φ ψ ξ : ℝ → ℝ} {φ' ψ' ξ' : ℝ} {x : Coord5}
    (hφ : HasDerivAt φ φ' (x 1)) (hψ : HasDerivAt ψ ψ' (x 2)) (hξ : HasDerivAt ξ ξ' (x 3))
    (e : Fin 5) :
    pd e (fun y : Coord5 => φ (y 1) * ψ (y 2) * ξ (y 3)) x =
      (if e = 1 then φ' * ψ (x 2) * ξ (x 3) else 0) +
      (if e = 2 then φ (x 1) * ψ' * ξ (x 3) else 0) +
      (if e = 3 then φ (x 1) * ψ (x 2) * ξ' else 0) := by
  have h1 : DifferentiableAt ℝ (fun y : Coord5 => φ (y 1)) x :=
    hφ.differentiableAt.comp x (differentiableAt_apply 1 x)
  have h2 : DifferentiableAt ℝ (fun y : Coord5 => ψ (y 2)) x :=
    hψ.differentiableAt.comp x (differentiableAt_apply 2 x)
  have h3 : DifferentiableAt ℝ (fun y : Coord5 => ξ (y 3)) x :=
    hξ.differentiableAt.comp x (differentiableAt_apply 3 x)
  rw [pd_mul (h1.fun_mul h2) h3 e, pd5_mul2 hφ hψ e, pd5_comp_coord hξ e]
  fin_cases e <;> simp

private theorem isotropicHarmonicMetric5D_diag_rational (r0 : ℝ) {x : Coord5} (hr : 0 < x 1) :
    isotropicHarmonicMetric5D r0 x =
      Matrix.diagonal
        ![-(x 1 ^ 4 / (x 1 ^ 2 + r0 ^ 2) ^ 2),
          (x 1 ^ 2 + r0 ^ 2) / x 1 ^ 2,
          x 1 ^ 2 + r0 ^ 2,
          (x 1 ^ 2 + r0 ^ 2) * Real.sin (x 2) ^ 2,
          (x 1 ^ 2 + r0 ^ 2) * Real.sin (x 2) ^ 2 * Real.sin (x 3) ^ 2] := by
  have hrne : x 1 ≠ 0 := hr.ne'
  have hu : x 1 ^ 2 + r0 ^ 2 ≠ 0 := (radialSq_pos r0 hr).ne'
  have hH : harmonicFn r0 (x 1) = (x 1 ^ 2 + r0 ^ 2) / x 1 ^ 2 := harmonicFn_eq_div r0 hrne
  have har : harmonicFn r0 (x 1) * x 1 ^ 2 = x 1 ^ 2 + r0 ^ 2 := by
    rw [hH]; field_simp [hrne]
  have hg0 : -(harmonicFn r0 (x 1) ^ 2)⁻¹ = -(x 1 ^ 4 / (x 1 ^ 2 + r0 ^ 2) ^ 2) := by
    rw [hH]; field_simp [hrne, hu]
  dsimp only [isotropicHarmonicMetric5D]
  rw [hg0, har, hH]

private theorem isotropicHarmonicMetric5D_det_aux (r0 : ℝ) {x : Coord5}
    (hx : x ∈ exteriorChart5D) :
    (isotropicHarmonicMetric5D r0 x).det =
      -(x 1 ^ 2 * (x 1 ^ 2 + r0 ^ 2) ^ 2 * Real.sin (x 2) ^ 4 * Real.sin (x 3) ^ 2) ∧
    (isotropicHarmonicMetric5D r0 x).det ≠ 0 := by
  have hr : 0 < x 1 := hx.1
  have hrne : x 1 ≠ 0 := hr.ne'
  have hu : 0 < x 1 ^ 2 + r0 ^ 2 := radialSq_pos r0 hr
  have hs2 : Real.sin (x 2) ≠ 0 := hx.2.1
  have hs3 : Real.sin (x 3) ≠ 0 := hx.2.2
  have hdet : (isotropicHarmonicMetric5D r0 x).det =
      -(x 1 ^ 2 * (x 1 ^ 2 + r0 ^ 2) ^ 2 * Real.sin (x 2) ^ 4 * Real.sin (x 3) ^ 2) := by
    rw [isotropicHarmonicMetric5D_diag_rational r0 hr, Matrix.det_diagonal, Fin.prod_univ_five]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hrne, hu.ne']
  refine ⟨hdet, ?_⟩
  rw [hdet]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero 2 hrne) (pow_ne_zero 2 hu.ne')) (pow_ne_zero 4 hs2)) (pow_ne_zero 2 hs3))

private theorem isotropicHarmonicMetric5D_mul_inv_aux (r0 : ℝ) {x : Coord5}
    (hx : x ∈ exteriorChart5D) :
    isotropicHarmonicMetric5D r0 x * isotropicHarmonicMetricInv5D r0 x = 1 := by
  have hrne : x 1 ≠ 0 := hx.1.ne'
  have hH : harmonicFn r0 (x 1) ≠ 0 := (harmonicFn_pos r0 (x 1)).ne'
  have har : harmonicFn r0 (x 1) * x 1 ^ 2 ≠ 0 := mul_ne_zero hH (pow_ne_zero 2 hrne)
  have hs2 : Real.sin (x 2) ≠ 0 := hx.2.1
  have hs3 : Real.sin (x 3) ≠ 0 := hx.2.2
  unfold isotropicHarmonicMetric5D isotropicHarmonicMetricInv5D
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  · field_simp [hH]
  · field_simp [hH]
  · field_simp [har]
  · field_simp [har, hs2]
  · field_simp [har, hs2, hs3]

private theorem isotropicHarmonicMetric5D_inv_aux (r0 : ℝ) {x : Coord5}
    (hx : x ∈ exteriorChart5D) :
    (isotropicHarmonicMetric5D r0 x)⁻¹ = isotropicHarmonicMetricInv5D r0 x :=
  Matrix.inv_eq_right_inv (isotropicHarmonicMetric5D_mul_inv_aux r0 hx)

private theorem isotropicHarmonicMetric5D_lorentzian_aux (r0 : ℝ) {x : Coord5}
    (hx : x ∈ exteriorChart5D) :
    IsLorentzianMetricAt5D (isotropicHarmonicMetric5D r0 x) := by
  have hr : 0 < x 1 := hx.1
  have hH : 0 < harmonicFn r0 (x 1) := harmonicFn_pos r0 (x 1)
  let sH := Real.sqrt (harmonicFn r0 (x 1))
  have hsH : 0 < sH := Real.sqrt_pos.mpr hH
  have hsqH : sH ^ 2 = harmonicFn r0 (x 1) := Real.sq_sqrt hH.le
  have hs2 : Real.sin (x 2) ≠ 0 := hx.2.1
  have hs3 : Real.sin (x 3) ≠ 0 := hx.2.2
  let P : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal
    ![harmonicFn r0 (x 1), sH⁻¹, (sH * x 1)⁻¹,
      (sH * x 1 * Real.sin (x 2))⁻¹,
      (sH * x 1 * Real.sin (x 2) * Real.sin (x 3))⁻¹]
  refine ⟨P, ?_, ?_⟩
  · rw [Matrix.det_diagonal, Fin.prod_univ_five]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hH.ne' (inv_ne_zero hsH.ne'))
      (inv_ne_zero (mul_ne_zero hsH.ne' hr.ne')))
      (inv_ne_zero (mul_ne_zero (mul_ne_zero hsH.ne' hr.ne') hs2)))
      (inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hsH.ne' hr.ne') hs2) hs3))
  · unfold isotropicHarmonicMetric5D minkowskiDiag5D
    simp only [P, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
    · field_simp [hH.ne']
    · field_simp [hsH.ne']; exact hsqH.symm
    · field_simp [hsH.ne', hr.ne']; rw [← hsqH]
    · field_simp [hsH.ne', hr.ne', hs2]; rw [← hsqH]
    · field_simp [hsH.ne', hr.ne', hs2, hs3]; rw [← hsqH]

private def rDivU (r0 t : ℝ) : ℝ := t / (t ^ 2 + r0 ^ 2)

private def negRCubeDivU (r0 t : ℝ) : ℝ := -(t ^ 3 / (t ^ 2 + r0 ^ 2))

private def cotFn (θ : ℝ) : ℝ := Real.cos θ / Real.sin θ

private def isoChristoffel5D (r0 : ℝ) (a b c : Fin 5) : Coord5 → ℝ :=
  match a.val, b.val, c.val with
  | 0, 0, 1 | 0, 1, 0 => fun x => 2 * r0 ^ 2 / (x 1 * (x 1 ^ 2 + r0 ^ 2))
  | 1, 0, 0 => fun x => 2 * r0 ^ 2 * x 1 ^ 5 / (x 1 ^ 2 + r0 ^ 2) ^ 4
  | 1, 1, 1 => fun x => -(r0 ^ 2 / (x 1 * (x 1 ^ 2 + r0 ^ 2)))
  | 1, 2, 2 => fun x => -(x 1 ^ 3 / (x 1 ^ 2 + r0 ^ 2))
  | 1, 3, 3 => fun x => -(x 1 ^ 3 / (x 1 ^ 2 + r0 ^ 2)) * Real.sin (x 2) ^ 2
  | 1, 4, 4 => fun x =>
      -(x 1 ^ 3 / (x 1 ^ 2 + r0 ^ 2)) * Real.sin (x 2) ^ 2 * Real.sin (x 3) ^ 2
  | 2, 1, 2 | 2, 2, 1 => fun x => rDivU r0 (x 1)
  | 2, 3, 3 => fun x => -(Real.sin (x 2) * Real.cos (x 2))
  | 2, 4, 4 => fun x => -(Real.sin (x 2) * Real.cos (x 2)) * Real.sin (x 3) ^ 2
  | 3, 1, 3 | 3, 3, 1 => fun x => rDivU r0 (x 1)
  | 3, 2, 3 | 3, 3, 2 => fun x => cotFn (x 2)
  | 3, 4, 4 => fun x => -(Real.sin (x 3) * Real.cos (x 3))
  | 4, 1, 4 | 4, 4, 1 => fun x => rDivU r0 (x 1)
  | 4, 2, 4 | 4, 4, 2 => fun x => cotFn (x 2)
  | 4, 3, 4 | 4, 4, 3 => fun x => cotFn (x 3)
  | _, _, _ => fun _ => 0

private theorem christoffel_diagonal_five {d : Coord5 → Fin 5 → ℝ} {x : Coord5}
    (hd : ∀ i, d x i ≠ 0) (a b c : Fin 5) :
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

private theorem hasDerivAt_radialSq (r0 r : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ 2 + r0 ^ 2) (2 * r) r := by
  have h := (hasDerivAt_pow 2 r).add_const (r0 ^ 2)
  convert h using 1
  ring

private theorem hasDerivAt_sinSq (θ : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
  have h := (Real.hasDerivAt_sin θ).pow 2
  convert h using 1
  ring

private theorem pd_isoMetric_entry (r0 : ℝ) {x : Coord5} (hr : 0 < x 1)
    (e i j : Fin 5) :
    pd e (fun y => isotropicHarmonicMetric5D r0 y i j) x =
      if i = j then
        match i.val with
        | 0 => if e = 1 then -(4 * r0 ^ 2 * x 1 ^ 3 / (x 1 ^ 2 + r0 ^ 2) ^ 3) else 0
        | 1 => if e = 1 then -(2 * r0 ^ 2 / x 1 ^ 3) else 0
        | 2 => if e = 1 then 2 * x 1 else 0
        | 3 => (if e = 1 then 2 * x 1 * Real.sin (x 2) ^ 2 else 0) +
               (if e = 2 then (x 1 ^ 2 + r0 ^ 2) * (2 * Real.sin (x 2) * Real.cos (x 2)) else 0)
        | 4 => (if e = 1 then 2 * x 1 * Real.sin (x 2) ^ 2 * Real.sin (x 3) ^ 2 else 0) +
               (if e = 2 then (x 1 ^ 2 + r0 ^ 2) * (2 * Real.sin (x 2) * Real.cos (x 2)) *
                 Real.sin (x 3) ^ 2 else 0) +
               (if e = 3 then (x 1 ^ 2 + r0 ^ 2) * Real.sin (x 2) ^ 2 *
                 (2 * Real.sin (x 3) * Real.cos (x 3)) else 0)
        | _ => 0
      else 0 := by
  have hopen : IsOpen {y : Coord5 | 0 < y 1} :=
    isOpen_lt continuous_const (continuous_apply (1 : Fin 5))
  have hcongr : pd e (fun y => isotropicHarmonicMetric5D r0 y i j) x =
      pd e (fun y => Matrix.diagonal
        ![-(y 1 ^ 4 / (y 1 ^ 2 + r0 ^ 2) ^ 2),
          (y 1 ^ 2 + r0 ^ 2) / y 1 ^ 2,
          y 1 ^ 2 + r0 ^ 2,
          (y 1 ^ 2 + r0 ^ 2) * Real.sin (y 2) ^ 2,
          (y 1 ^ 2 + r0 ^ 2) * Real.sin (y 2) ^ 2 * Real.sin (y 3) ^ 2] i j) x :=
    pd_congr hopen
      (fun y hy => congrFun (congrFun (isotropicHarmonicMetric5D_diag_rational r0 hy) i) j) hr e
  rw [hcongr]
  have hu : x 1 ^ 2 + r0 ^ 2 ≠ 0 := (radialSq_pos r0 hr).ne'
  have hrne : x 1 ≠ 0 := hr.ne'
  have hg00 : HasDerivAt (fun t : ℝ => -(t ^ 4 / (t ^ 2 + r0 ^ 2) ^ 2))
      (-(4 * r0 ^ 2 * x 1 ^ 3 / (x 1 ^ 2 + r0 ^ 2) ^ 3)) (x 1) := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 4) (4 * x 1 ^ 3) (x 1) := by
      simpa using hasDerivAt_pow 4 (x 1)
    have h2 : HasDerivAt (fun t : ℝ => (t ^ 2 + r0 ^ 2) ^ 2)
        (4 * x 1 * (x 1 ^ 2 + r0 ^ 2)) (x 1) := by
      have h := (hasDerivAt_radialSq r0 (x 1)).pow 2
      convert h using 1; ring
    have hq := (h1.div h2 (pow_ne_zero 2 hu)).neg
    refine hq.congr_deriv ?_
    field_simp [hu]
    ring
  have hg11 : HasDerivAt (fun t : ℝ => (t ^ 2 + r0 ^ 2) / t ^ 2)
      (-(2 * r0 ^ 2 / x 1 ^ 3)) (x 1) := by
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x 1) (x 1) := by
      simpa using hasDerivAt_pow 2 (x 1)
    have hq := (hasDerivAt_radialSq r0 (x 1)).div h2 (pow_ne_zero 2 hrne)
    refine hq.congr_deriv ?_
    field_simp [hrne]
    ring
  have h0 := pd5_comp_coord (c := 1) hg00 e
  have h1 := pd5_comp_coord (c := 1) hg11 e
  have h2 := pd5_comp_coord (c := 1) (hasDerivAt_radialSq r0 (x 1)) e
  have h3 := pd5_mul2 (c1 := 1) (c2 := 2) (hasDerivAt_radialSq r0 (x 1))
    (hasDerivAt_sinSq (x 2)) e
  have h4 := pd5_mul3 (hasDerivAt_radialSq r0 (x 1)) (hasDerivAt_sinSq (x 2))
    (hasDerivAt_sinSq (x 3)) e
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, pd_const, h0, h1, h2, h3, h4]

private theorem christoffel_iso_scaled (r0 : ℝ) {x : Coord5} (hx : x ∈ exteriorChart5D)
    (a b c : Fin 5) :
    2 * isotropicHarmonicMetric5D r0 x a a *
        christoffel (isotropicHarmonicMetric5D r0) a b c x =
      pd b (fun y => isotropicHarmonicMetric5D r0 y c a) x +
      pd c (fun y => isotropicHarmonicMetric5D r0 y b a) x -
      pd a (fun y => isotropicHarmonicMetric5D r0 y b c) x := by
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hH : harmonicFn r0 (x 1) ≠ 0 := (harmonicFn_pos r0 (x 1)).ne'
  have hs2 : Real.sin (x 2) ≠ 0 := hx.2.1
  have hs3 : Real.sin (x 3) ≠ 0 := hx.2.2
  have hd_ne : ∀ i : Fin 5,
      (![-(harmonicFn r0 (x 1) ^ 2)⁻¹, harmonicFn r0 (x 1),
        harmonicFn r0 (x 1) * x 1 ^ 2,
        harmonicFn r0 (x 1) * x 1 ^ 2 * Real.sin (x 2) ^ 2,
        harmonicFn r0 (x 1) * x 1 ^ 2 * Real.sin (x 2) ^ 2 * Real.sin (x 3) ^ 2] :
        Fin 5 → ℝ) i ≠ 0 := by
    intro i; fin_cases i <;> simp [hH, hr, hs2, hs3]
  have h := christoffel_diagonal_five
    (d := fun y =>
      ![-(harmonicFn r0 (y 1) ^ 2)⁻¹, harmonicFn r0 (y 1),
        harmonicFn r0 (y 1) * y 1 ^ 2,
        harmonicFn r0 (y 1) * y 1 ^ 2 * Real.sin (y 2) ^ 2,
        harmonicFn r0 (y 1) * y 1 ^ 2 * Real.sin (y 2) ^ 2 * Real.sin (y 3) ^ 2]) hd_ne a b c
  have hfun : isotropicHarmonicMetric5D r0 = fun y =>
      Matrix.diagonal
        ![-(harmonicFn r0 (y 1) ^ 2)⁻¹, harmonicFn r0 (y 1),
          harmonicFn r0 (y 1) * y 1 ^ 2,
          harmonicFn r0 (y 1) * y 1 ^ 2 * Real.sin (y 2) ^ 2,
          harmonicFn r0 (y 1) * y 1 ^ 2 * Real.sin (y 2) ^ 2 * Real.sin (y 3) ^ 2] := rfl
  rw [hfun]
  simpa only [Matrix.diagonal_apply_eq] using h

private theorem christoffel_iso_of_a (r0 : ℝ) {x : Coord5} (hx : x ∈ exteriorChart5D)
    (a b c : Fin 5) :
    christoffel (isotropicHarmonicMetric5D r0) a b c x = isoChristoffel5D r0 a b c x := by
  have hr : 0 < x 1 := hx.1
  have hrne : x 1 ≠ 0 := hr.ne'
  have hu : x 1 ^ 2 + r0 ^ 2 ≠ 0 := (radialSq_pos r0 hr).ne'
  have hs2 : Real.sin (x 2) ≠ 0 := hx.2.1
  have hs3 : Real.sin (x 3) ≠ 0 := hx.2.2
  have hga_eq : isotropicHarmonicMetric5D r0 x a a =
      (![-(x 1 ^ 4 / (x 1 ^ 2 + r0 ^ 2) ^ 2),
        (x 1 ^ 2 + r0 ^ 2) / x 1 ^ 2,
        x 1 ^ 2 + r0 ^ 2,
        (x 1 ^ 2 + r0 ^ 2) * Real.sin (x 2) ^ 2,
        (x 1 ^ 2 + r0 ^ 2) * Real.sin (x 2) ^ 2 * Real.sin (x 3) ^ 2] : Fin 5 → ℝ) a := by
    have h := congrFun (congrFun (isotropicHarmonicMetric5D_diag_rational r0 hr) a) a
    simpa only [Matrix.diagonal_apply_eq] using h
  have hga_ne : isotropicHarmonicMetric5D r0 x a a ≠ 0 := by
    rw [hga_eq]; fin_cases a <;> simp [hrne, hu, hs2, hs3]
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hga_ne)
  rw [christoffel_iso_scaled r0 hx a b c, hga_eq,
    pd_isoMetric_entry r0 hr, pd_isoMetric_entry r0 hr, pd_isoMetric_entry r0 hr]
  fin_cases a
  · fin_cases b <;> fin_cases c <;> simp [isoChristoffel5D] <;> field_simp [hrne, hu] <;> ring
  · fin_cases b <;> fin_cases c <;> simp [isoChristoffel5D] <;>
      field_simp [hrne, hu, hs2, hs3]
    ring
  · fin_cases b <;> fin_cases c <;> simp [isoChristoffel5D, rDivU] <;>
      field_simp [hrne, hu, hs2, hs3]
  · fin_cases b <;> fin_cases c <;> simp [isoChristoffel5D, rDivU, cotFn] <;>
      field_simp [hrne, hu, hs2, hs3]
  · fin_cases b <;> fin_cases c <;> simp [isoChristoffel5D, rDivU, cotFn] <;>
      field_simp [hrne, hu, hs2, hs3]

private theorem pd_iso_001 (r0 : ℝ) {x : Coord5} (hr : 0 < x 1) (e : Fin 5) :
    pd e (isoChristoffel5D r0 0 0 1) x =
      if e = 1 then -(2 * r0 ^ 2 * (3 * x 1 ^ 2 + r0 ^ 2) / (x 1 ^ 2 * (x 1 ^ 2 + r0 ^ 2) ^ 2))
      else 0 := by
  have hrne : x 1 ≠ 0 := hr.ne'
  have hu : x 1 ^ 2 + r0 ^ 2 ≠ 0 := (radialSq_pos r0 hr).ne'
  have hden : HasDerivAt (fun t : ℝ => t * (t ^ 2 + r0 ^ 2))
      (3 * x 1 ^ 2 + r0 ^ 2) (x 1) := by
    have h := (hasDerivAt_id (x 1)).fun_mul (hasDerivAt_radialSq r0 (x 1))
    exact h.congr_deriv (by dsimp only [id_eq]; ring)
  have hq := (hasDerivAt_const (x 1) (2 * r0 ^ 2)).div hden (mul_ne_zero hrne hu)
  have hq' : HasDerivAt (fun t : ℝ => 2 * r0 ^ 2 / (t * (t ^ 2 + r0 ^ 2)))
      (-(2 * r0 ^ 2 * (3 * x 1 ^ 2 + r0 ^ 2) / (x 1 ^ 2 * (x 1 ^ 2 + r0 ^ 2) ^ 2))) (x 1) := by
    refine hq.congr_deriv ?_; field_simp [hrne, hu]; ring
  exact pd5_comp_coord (c := 1) hq' e

private theorem pd_iso_100 (r0 : ℝ) {x : Coord5} (hr : 0 < x 1) (e : Fin 5) :
    pd e (isoChristoffel5D r0 1 0 0) x =
      if e = 1 then 2 * r0 ^ 2 * x 1 ^ 4 * (5 * r0 ^ 2 - 3 * x 1 ^ 2) / (x 1 ^ 2 + r0 ^ 2) ^ 5
      else 0 := by
  have hu : x 1 ^ 2 + r0 ^ 2 ≠ 0 := (radialSq_pos r0 hr).ne'
  have hnum : HasDerivAt (fun t : ℝ => 2 * r0 ^ 2 * t ^ 5)
      (10 * r0 ^ 2 * x 1 ^ 4) (x 1) := by
    have h := (hasDerivAt_pow 5 (x 1)).const_mul (2 * r0 ^ 2)
    convert h using 1; ring
  have hden : HasDerivAt (fun t : ℝ => (t ^ 2 + r0 ^ 2) ^ 4)
      (8 * x 1 * (x 1 ^ 2 + r0 ^ 2) ^ 3) (x 1) := by
    have h := (hasDerivAt_radialSq r0 (x 1)).pow 4
    convert h using 1; ring
  have hq := hnum.div hden (pow_ne_zero 4 hu)
  have hq' : HasDerivAt (fun t : ℝ => 2 * r0 ^ 2 * t ^ 5 / (t ^ 2 + r0 ^ 2) ^ 4)
      (2 * r0 ^ 2 * x 1 ^ 4 * (5 * r0 ^ 2 - 3 * x 1 ^ 2) / (x 1 ^ 2 + r0 ^ 2) ^ 5) (x 1) := by
    refine hq.congr_deriv ?_; field_simp [hu]; ring
  exact pd5_comp_coord (c := 1) hq' e

private theorem pd_iso_111 (r0 : ℝ) {x : Coord5} (hr : 0 < x 1) (e : Fin 5) :
    pd e (isoChristoffel5D r0 1 1 1) x =
      if e = 1 then r0 ^ 2 * (3 * x 1 ^ 2 + r0 ^ 2) / (x 1 ^ 2 * (x 1 ^ 2 + r0 ^ 2) ^ 2)
      else 0 := by
  have hrne : x 1 ≠ 0 := hr.ne'
  have hu : x 1 ^ 2 + r0 ^ 2 ≠ 0 := (radialSq_pos r0 hr).ne'
  have hden : HasDerivAt (fun t : ℝ => t * (t ^ 2 + r0 ^ 2))
      (3 * x 1 ^ 2 + r0 ^ 2) (x 1) := by
    have h := (hasDerivAt_id (x 1)).fun_mul (hasDerivAt_radialSq r0 (x 1))
    exact h.congr_deriv (by dsimp only [id_eq]; ring)
  have hq := ((hasDerivAt_const (x 1) (r0 ^ 2)).div hden (mul_ne_zero hrne hu)).neg
  have hq' : HasDerivAt (fun t : ℝ => -(r0 ^ 2 / (t * (t ^ 2 + r0 ^ 2))))
      (r0 ^ 2 * (3 * x 1 ^ 2 + r0 ^ 2) / (x 1 ^ 2 * (x 1 ^ 2 + r0 ^ 2) ^ 2)) (x 1) := by
    refine hq.congr_deriv ?_; field_simp [hrne, hu]; ring
  exact pd5_comp_coord (c := 1) hq' e

private theorem hasDerivAt_negRCubeDivU (r0 : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (negRCubeDivU r0)
      (-(r ^ 2 * (r ^ 2 + 3 * r0 ^ 2) / (r ^ 2 + r0 ^ 2) ^ 2)) r := by
  unfold negRCubeDivU
  have hu : r ^ 2 + r0 ^ 2 ≠ 0 := (radialSq_pos r0 hr).ne'
  have hnum : HasDerivAt (fun t : ℝ => t ^ 3) (3 * r ^ 2) r := by
    simpa using hasDerivAt_pow 3 r
  have hq := (hnum.div (hasDerivAt_radialSq r0 r) hu).neg
  refine hq.congr_deriv ?_
  field_simp [hu]
  ring

private theorem pd_iso_122 (r0 : ℝ) {x : Coord5} (hr : 0 < x 1) (e : Fin 5) :
    pd e (isoChristoffel5D r0 1 2 2) x =
      if e = 1 then -(x 1 ^ 2 * (x 1 ^ 2 + 3 * r0 ^ 2) / (x 1 ^ 2 + r0 ^ 2) ^ 2) else 0 :=
  pd5_comp_coord (c := 1) (hasDerivAt_negRCubeDivU r0 hr) e

private theorem pd_iso_133 (r0 : ℝ) {x : Coord5} (hr : 0 < x 1) (e : Fin 5) :
    pd e (isoChristoffel5D r0 1 3 3) x =
      (if e = 1 then
        -(x 1 ^ 2 * (x 1 ^ 2 + 3 * r0 ^ 2) / (x 1 ^ 2 + r0 ^ 2) ^ 2) * Real.sin (x 2) ^ 2
       else 0) +
      (if e = 2 then
        -(x 1 ^ 3 / (x 1 ^ 2 + r0 ^ 2)) * (2 * Real.sin (x 2) * Real.cos (x 2))
       else 0) :=
  pd5_mul2 (c1 := 1) (c2 := 2) (hasDerivAt_negRCubeDivU r0 hr) (hasDerivAt_sinSq (x 2)) e

private theorem pd_iso_144 (r0 : ℝ) {x : Coord5} (hr : 0 < x 1) (e : Fin 5) :
    pd e (isoChristoffel5D r0 1 4 4) x =
      (if e = 1 then
        -(x 1 ^ 2 * (x 1 ^ 2 + 3 * r0 ^ 2) / (x 1 ^ 2 + r0 ^ 2) ^ 2) *
          Real.sin (x 2) ^ 2 * Real.sin (x 3) ^ 2
       else 0) +
      (if e = 2 then
        -(x 1 ^ 3 / (x 1 ^ 2 + r0 ^ 2)) * (2 * Real.sin (x 2) * Real.cos (x 2)) *
          Real.sin (x 3) ^ 2
       else 0) +
      (if e = 3 then
        -(x 1 ^ 3 / (x 1 ^ 2 + r0 ^ 2)) * Real.sin (x 2) ^ 2 *
          (2 * Real.sin (x 3) * Real.cos (x 3))
       else 0) :=
  pd5_mul3 (hasDerivAt_negRCubeDivU r0 hr) (hasDerivAt_sinSq (x 2)) (hasDerivAt_sinSq (x 3)) e

private theorem hasDerivAt_rDivU (r0 : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (rDivU r0) ((r0 ^ 2 - r ^ 2) / (r ^ 2 + r0 ^ 2) ^ 2) r := by
  unfold rDivU
  have hu : r ^ 2 + r0 ^ 2 ≠ 0 := (radialSq_pos r0 hr).ne'
  have hq := (hasDerivAt_id r).fun_div (hasDerivAt_radialSq r0 r) hu
  refine hq.congr_deriv ?_
  dsimp only [id_eq]
  field_simp [hu]
  ring

private theorem pd_iso_rDivU (r0 : ℝ) {x : Coord5} (hr : 0 < x 1) (e : Fin 5) :
    pd e (fun y : Coord5 => rDivU r0 (y 1)) x =
      if e = 1 then (r0 ^ 2 - x 1 ^ 2) / (x 1 ^ 2 + r0 ^ 2) ^ 2 else 0 :=
  pd5_comp_coord (c := 1) (hasDerivAt_rDivU r0 hr) e

private theorem hasDerivAt_negSinCos (θ : ℝ) :
    HasDerivAt (fun t : ℝ => -(Real.sin t * Real.cos t))
      (-(Real.cos θ ^ 2 - Real.sin θ ^ 2)) θ := by
  have h := ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).neg
  convert h using 1
  ring

private theorem pd_iso_233 (r0 : ℝ) (x : Coord5) (e : Fin 5) :
    pd e (isoChristoffel5D r0 2 3 3) x =
      if e = 2 then -(Real.cos (x 2) ^ 2 - Real.sin (x 2) ^ 2) else 0 :=
  pd5_comp_coord (c := 2) (hasDerivAt_negSinCos (x 2)) e

private theorem pd_iso_244 (r0 : ℝ) (x : Coord5) (e : Fin 5) :
    pd e (isoChristoffel5D r0 2 4 4) x =
      (if e = 2 then -(Real.cos (x 2) ^ 2 - Real.sin (x 2) ^ 2) * Real.sin (x 3) ^ 2 else 0) +
      (if e = 3 then
        -(Real.sin (x 2) * Real.cos (x 2)) * (2 * Real.sin (x 3) * Real.cos (x 3)) else 0) :=
  pd5_mul2 (c1 := 2) (c2 := 3) (hasDerivAt_negSinCos (x 2)) (hasDerivAt_sinSq (x 3)) e

private theorem pd_iso_344 (r0 : ℝ) (x : Coord5) (e : Fin 5) :
    pd e (isoChristoffel5D r0 3 4 4) x =
      if e = 3 then -(Real.cos (x 3) ^ 2 - Real.sin (x 3) ^ 2) else 0 :=
  pd5_comp_coord (c := 3) (hasDerivAt_negSinCos (x 3)) e

private theorem hasDerivAt_cot {θ : ℝ} (hs : Real.sin θ ≠ 0) :
    HasDerivAt cotFn (-(Real.sin θ ^ 2)⁻¹) θ := by
  unfold cotFn
  have hq := (Real.hasDerivAt_cos θ).div (Real.hasDerivAt_sin θ) hs
  refine hq.congr_deriv ?_
  have htrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  field_simp [hs]
  linear_combination -htrig

private theorem pd_iso_cot2 {x : Coord5} (hs2 : Real.sin (x 2) ≠ 0) (e : Fin 5) :
    pd e (fun y : Coord5 => cotFn (y 2)) x =
      if e = 2 then -(Real.sin (x 2) ^ 2)⁻¹ else 0 :=
  pd5_comp_coord (c := 2) (hasDerivAt_cot hs2) e

private theorem pd_iso_cot3 {x : Coord5} (hs3 : Real.sin (x 3) ≠ 0) (e : Fin 5) :
    pd e (fun y : Coord5 => cotFn (y 3)) x =
      if e = 3 then -(Real.sin (x 3) ^ 2)⁻¹ else 0 :=
  pd5_comp_coord (c := 3) (hasDerivAt_cot hs3) e

private theorem pd_iso_010 (r0 : ℝ) {x : Coord5} (hr : 0 < x 1) (e : Fin 5) :
    pd e (isoChristoffel5D r0 0 1 0) x =
      if e = 1 then -(2 * r0 ^ 2 * (3 * x 1 ^ 2 + r0 ^ 2) / (x 1 ^ 2 * (x 1 ^ 2 + r0 ^ 2) ^ 2))
      else 0 :=
  pd_iso_001 r0 hr e

private theorem pd_christoffel_iso (r0 : ℝ) {x : Coord5} (hx : x ∈ exteriorChart5D)
    (e a b c : Fin 5) :
    pd e (christoffel (isotropicHarmonicMetric5D r0) a b c) x =
      pd e (isoChristoffel5D r0 a b c) x :=
  pd_congr exteriorChart5D_isOpen (fun _ hy => christoffel_iso_of_a r0 hy a b c) hx e

private theorem riemann_self_zero5 (g : Coord5 → Matrix (Fin 5) (Fin 5) ℝ)
    (a b c : Fin 5) (x : Coord5) :
    riemann g a b c c x = 0 := by
  unfold riemann
  simp

private theorem ricci_iso_00 (r0 : ℝ) {x : Coord5} (hr : 0 < x 1)
    (hs2 : Real.sin (x 2) ≠ 0) (hs3 : Real.sin (x 3) ≠ 0) :
    ricci (isotropicHarmonicMetric5D r0) 0 0 x =
      4 * r0 ^ 4 * x 1 ^ 4 / (x 1 ^ 2 + r0 ^ 2) ^ 5 := by
  have hx : x ∈ exteriorChart5D := ⟨hr, hs2, hs3⟩
  have hrne : x 1 ≠ 0 := hr.ne'
  have hu : x 1 ^ 2 + r0 ^ 2 ≠ 0 := (radialSq_pos r0 hr).ne'
  have hG := christoffel_iso_of_a r0 hx
  have hpd := pd_christoffel_iso r0 hx
  rw [ricci, Fin.sum_univ_five, riemann_self_zero5]
  simp only [riemann, Fin.sum_univ_five, hpd, hG, pd_iso_100 r0 hr]
  simp only [isoChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
    fin5_val_four, pd_const, ite_true]
  simp only [rDivU]
  field_simp [hrne, hu]
  ring

private theorem ricci_iso_11 (r0 : ℝ) {x : Coord5} (hr : 0 < x 1)
    (hs2 : Real.sin (x 2) ≠ 0) (hs3 : Real.sin (x 3) ≠ 0) :
    ricci (isotropicHarmonicMetric5D r0) 1 1 x =
      -(4 * r0 ^ 4 / (x 1 ^ 2 * (x 1 ^ 2 + r0 ^ 2) ^ 2)) := by
  have hx : x ∈ exteriorChart5D := ⟨hr, hs2, hs3⟩
  have hrne : x 1 ≠ 0 := hr.ne'
  have hu : x 1 ^ 2 + r0 ^ 2 ≠ 0 := (radialSq_pos r0 hr).ne'
  have hG := christoffel_iso_of_a r0 hx
  have hpd := pd_christoffel_iso r0 hx
  rw [ricci, Fin.sum_univ_five, riemann_self_zero5]
  simp only [riemann, Fin.sum_univ_five, hpd, hG, pd_iso_001 r0 hr]
  simp only [isoChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
    fin5_val_four, pd_const, pd_iso_rDivU r0 hr, ite_true]
  simp only [rDivU]
  field_simp [hrne, hu]
  ring

private theorem ricci_iso_22 (r0 : ℝ) {x : Coord5} (hr : 0 < x 1)
    (hs2 : Real.sin (x 2) ≠ 0) (hs3 : Real.sin (x 3) ≠ 0) :
    ricci (isotropicHarmonicMetric5D r0) 2 2 x =
      2 * r0 ^ 4 / (x 1 ^ 2 + r0 ^ 2) ^ 2 := by
  have hx : x ∈ exteriorChart5D := ⟨hr, hs2, hs3⟩
  have hrne : x 1 ≠ 0 := hr.ne'
  have hu : x 1 ^ 2 + r0 ^ 2 ≠ 0 := (radialSq_pos r0 hr).ne'
  have hG := christoffel_iso_of_a r0 hx
  have hpd := pd_christoffel_iso r0 hx
  have hcos : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  rw [ricci, Fin.sum_univ_five, riemann_self_zero5]
  simp only [riemann, Fin.sum_univ_five, hpd, hG, pd_iso_122 r0 hr]
  simp only [isoChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
    fin5_val_four, pd_const, pd_iso_cot2 hs2, ite_true]
  simp only [rDivU, cotFn]
  field_simp [hrne, hu, hs2]
  rw [hcos]
  ring

private theorem ricci_iso_33 (r0 : ℝ) {x : Coord5} (hr : 0 < x 1)
    (hs2 : Real.sin (x 2) ≠ 0) (hs3 : Real.sin (x 3) ≠ 0) :
    ricci (isotropicHarmonicMetric5D r0) 3 3 x =
      2 * r0 ^ 4 / (x 1 ^ 2 + r0 ^ 2) ^ 2 * Real.sin (x 2) ^ 2 := by
  have hx : x ∈ exteriorChart5D := ⟨hr, hs2, hs3⟩
  have hrne : x 1 ≠ 0 := hr.ne'
  have hu : x 1 ^ 2 + r0 ^ 2 ≠ 0 := (radialSq_pos r0 hr).ne'
  have hG := christoffel_iso_of_a r0 hx
  have hpd := pd_christoffel_iso r0 hx
  have hcos2 : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  have hcos3 : Real.cos (x 3) ^ 2 = 1 - Real.sin (x 3) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 3)]
  rw [ricci, Fin.sum_univ_five, riemann_self_zero5]
  simp only [riemann, Fin.sum_univ_five, hpd, hG, pd_iso_133 r0 hr, pd_iso_233 r0 x]
  simp only [isoChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
    fin5_val_four, pd_const, pd_iso_cot3 hs3, Fin.reduceEq, ite_true, ite_false]
  simp only [rDivU, cotFn]
  field_simp [hrne, hu, hs2, hs3]
  rw [hcos2, hcos3]
  ring

private theorem ricci_iso_44 (r0 : ℝ) {x : Coord5} (hr : 0 < x 1)
    (hs2 : Real.sin (x 2) ≠ 0) (hs3 : Real.sin (x 3) ≠ 0) :
    ricci (isotropicHarmonicMetric5D r0) 4 4 x =
      2 * r0 ^ 4 / (x 1 ^ 2 + r0 ^ 2) ^ 2 * Real.sin (x 2) ^ 2 * Real.sin (x 3) ^ 2 := by
  have hx : x ∈ exteriorChart5D := ⟨hr, hs2, hs3⟩
  have hrne : x 1 ≠ 0 := hr.ne'
  have hu : x 1 ^ 2 + r0 ^ 2 ≠ 0 := (radialSq_pos r0 hr).ne'
  have hG := christoffel_iso_of_a r0 hx
  have hpd := pd_christoffel_iso r0 hx
  have hcos2 : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 2)]
  have hcos3 : Real.cos (x 3) ^ 2 = 1 - Real.sin (x 3) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 3)]
  rw [ricci, Fin.sum_univ_five, riemann_self_zero5]
  simp only [riemann, Fin.sum_univ_five, hpd, hG, pd_iso_144 r0 hr, pd_iso_244 r0 x,
    pd_iso_344 r0 x]
  simp only [isoChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
    fin5_val_four, pd_const, Fin.reduceEq, ite_true, ite_false]
  simp only [rDivU, cotFn]
  field_simp [hrne, hu, hs2, hs3]
  rw [hcos2, hcos3]
  ring

private theorem ricci_iso_offdiag_b01 (r0 : ℝ) {x : Coord5} (hx : x ∈ exteriorChart5D)
    {b d : Fin 5} (hb : b = 0 ∨ b = 1) (hbd : b ≠ d) :
    ricci (isotropicHarmonicMetric5D r0) b d x = 0 := by
  have hr := hx.1
  have hG := christoffel_iso_of_a r0 hx
  have hpd := pd_christoffel_iso r0 hx
  rcases hb with rfl | rfl
  · fin_cases d
    · exact absurd rfl hbd
    · change ricci (isotropicHarmonicMetric5D r0) 0 1 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG, pd_iso_010 r0 hr]
      simp only [isoChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
        fin5_val_four, pd_const, Fin.reduceEq, ite_false]
      ring
    · change ricci (isotropicHarmonicMetric5D r0) 0 2 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG, isoChristoffel5D, Fin.val_zero, Fin.val_one,
        Fin.val_two, fin5_val_three, fin5_val_four, pd_const]
      ring
    · change ricci (isotropicHarmonicMetric5D r0) 0 3 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG, isoChristoffel5D, Fin.val_zero, Fin.val_one,
        Fin.val_two, fin5_val_three, fin5_val_four, pd_const]
      ring
    · change ricci (isotropicHarmonicMetric5D r0) 0 4 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG, isoChristoffel5D, Fin.val_zero, Fin.val_one,
        Fin.val_two, fin5_val_three, fin5_val_four, pd_const]
      ring
  · fin_cases d
    · change ricci (isotropicHarmonicMetric5D r0) 1 0 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG, pd_iso_001 r0 hr, pd_iso_111 r0 hr]
      simp only [isoChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
        fin5_val_four, pd_const, pd_iso_rDivU r0 hr, Fin.reduceEq, ite_false]
      ring
    · exact absurd rfl hbd
    · change ricci (isotropicHarmonicMetric5D r0) 1 2 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG, pd_iso_001 r0 hr, pd_iso_111 r0 hr]
      simp only [isoChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
        fin5_val_four, pd_const, pd_iso_rDivU r0 hr, Fin.reduceEq, ite_false]
      ring
    · change ricci (isotropicHarmonicMetric5D r0) 1 3 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG, pd_iso_001 r0 hr, pd_iso_111 r0 hr]
      simp only [isoChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
        fin5_val_four, pd_const, pd_iso_rDivU r0 hr, Fin.reduceEq, ite_false]
      ring
    · change ricci (isotropicHarmonicMetric5D r0) 1 4 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG, pd_iso_001 r0 hr, pd_iso_111 r0 hr]
      simp only [isoChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
        fin5_val_four, pd_const, pd_iso_rDivU r0 hr, Fin.reduceEq, ite_false]
      ring

private theorem ricci_iso_offdiag_b234 (r0 : ℝ) {x : Coord5} (hx : x ∈ exteriorChart5D)
    {b d : Fin 5} (hb : b = 2 ∨ b = 3 ∨ b = 4) (hbd : b ≠ d) :
    ricci (isotropicHarmonicMetric5D r0) b d x = 0 := by
  have hr := hx.1
  have hs2 := hx.2.1
  have hs3 := hx.2.2
  have hG := christoffel_iso_of_a r0 hx
  have hpd := pd_christoffel_iso r0 hx
  rcases hb with rfl | rfl | rfl
  · fin_cases d
    · change ricci (isotropicHarmonicMetric5D r0) 2 0 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG]
      simp only [isoChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
        fin5_val_four, pd_const, pd_iso_cot2 hs2, Fin.reduceEq, ite_false]
      ring
    · change ricci (isotropicHarmonicMetric5D r0) 2 1 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG]
      simp only [isoChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
        fin5_val_four, pd_const, pd_iso_rDivU r0 hr, pd_iso_cot2 hs2, Fin.reduceEq, ite_false]
      ring
    · exact absurd rfl hbd
    · change ricci (isotropicHarmonicMetric5D r0) 2 3 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG]
      simp only [isoChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
        fin5_val_four, pd_const, pd_iso_cot2 hs2, Fin.reduceEq, ite_false]
      ring
    · change ricci (isotropicHarmonicMetric5D r0) 2 4 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG]
      simp only [isoChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
        fin5_val_four, pd_const, pd_iso_cot2 hs2, Fin.reduceEq, ite_false]
      ring
  · fin_cases d
    · change ricci (isotropicHarmonicMetric5D r0) 3 0 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG]
      simp only [isoChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
        fin5_val_four, pd_const, pd_iso_cot3 hs3, Fin.reduceEq, ite_false]
      ring
    · change ricci (isotropicHarmonicMetric5D r0) 3 1 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG]
      simp only [isoChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
        fin5_val_four, pd_const, pd_iso_rDivU r0 hr, pd_iso_cot3 hs3, Fin.reduceEq, ite_false]
      ring
    · change ricci (isotropicHarmonicMetric5D r0) 3 2 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG]
      simp only [isoChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
        fin5_val_four, pd_const, pd_iso_cot2 hs2, pd_iso_cot3 hs3, Fin.reduceEq, ite_false]
      ring
    · exact absurd rfl hbd
    · change ricci (isotropicHarmonicMetric5D r0) 3 4 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG]
      simp only [isoChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
        fin5_val_four, pd_const, pd_iso_cot3 hs3, Fin.reduceEq, ite_false]
      ring
  · fin_cases d
    · change ricci (isotropicHarmonicMetric5D r0) 4 0 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG, isoChristoffel5D, Fin.val_zero, Fin.val_one,
        Fin.val_two, fin5_val_three, fin5_val_four, pd_const]
      ring
    · change ricci (isotropicHarmonicMetric5D r0) 4 1 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG]
      simp only [isoChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
        fin5_val_four, pd_const, pd_iso_rDivU r0 hr, Fin.reduceEq, ite_false]
      ring
    · change ricci (isotropicHarmonicMetric5D r0) 4 2 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG]
      simp only [isoChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
        fin5_val_four, pd_const, pd_iso_cot2 hs2, Fin.reduceEq, ite_false]
      ring
    · change ricci (isotropicHarmonicMetric5D r0) 4 3 x = 0
      rw [ricci, Fin.sum_univ_five]
      simp only [riemann, Fin.sum_univ_five, hpd, hG]
      simp only [isoChristoffel5D, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_val_three,
        fin5_val_four, pd_const, pd_iso_cot3 hs3, Fin.reduceEq, ite_false]
      ring
    · exact absurd rfl hbd

private theorem ricci_iso_offdiag (r0 : ℝ) {x : Coord5} (hx : x ∈ exteriorChart5D)
    {b d : Fin 5} (hbd : b ≠ d) :
    ricci (isotropicHarmonicMetric5D r0) b d x = 0 := by
  fin_cases b
  · exact ricci_iso_offdiag_b01 r0 hx (Or.inl rfl) hbd
  · exact ricci_iso_offdiag_b01 r0 hx (Or.inr rfl) hbd
  · exact ricci_iso_offdiag_b234 r0 hx (Or.inl rfl) hbd
  · exact ricci_iso_offdiag_b234 r0 hx (Or.inr (Or.inl rfl)) hbd
  · exact ricci_iso_offdiag_b234 r0 hx (Or.inr (Or.inr rfl)) hbd

private theorem scalarCurvature_iso_exact (r0 : ℝ) {x : Coord5} (hr : 0 < x 1)
    (hs2 : Real.sin (x 2) ≠ 0) (hs3 : Real.sin (x 3) ≠ 0) :
    scalarCurvature (isotropicHarmonicMetric5D r0) x =
      -(2 * r0 ^ 4) / (x 1 ^ 2 + r0 ^ 2) ^ 3 := by
  have hx : x ∈ exteriorChart5D := ⟨hr, hs2, hs3⟩
  have hrne : x 1 ≠ 0 := hr.ne'
  have hu : x 1 ^ 2 + r0 ^ 2 ≠ 0 := (radialSq_pos r0 hr).ne'
  have hH : harmonicFn r0 (x 1) = (x 1 ^ 2 + r0 ^ 2) / x 1 ^ 2 := harmonicFn_eq_div r0 hrne
  unfold scalarCurvature
  rw [isotropicHarmonicMetric5D_inv_aux r0 hx]
  simp only [Fin.sum_univ_five, isotropicHarmonicMetricInv5D, Matrix.diagonal_apply, Fin.reduceEq,
    ite_true, ite_false, zero_mul, add_zero, zero_add,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons]
  rw [ricci_iso_00 r0 hr hs2 hs3, ricci_iso_11 r0 hr hs2 hs3, ricci_iso_22 r0 hr hs2 hs3,
    ricci_iso_33 r0 hr hs2 hs3, ricci_iso_44 r0 hr hs2 hs3, hH]
  field_simp [hrne, hu, hs2, hs3]
  ring

private theorem ricci_iso_block_exact (r0 : ℝ) {x : Coord5} (hr : 0 < x 1)
    (hs2 : Real.sin (x 2) ≠ 0) (hs3 : Real.sin (x 3) ≠ 0) (a b : Fin 5) :
    ricciMatrix (isotropicHarmonicMetric5D r0) x a b =
      (if a.val < 2 then -(4 * r0 ^ 4) / (x 1 ^ 2 + r0 ^ 2) ^ 3
       else 2 * r0 ^ 4 / (x 1 ^ 2 + r0 ^ 2) ^ 3) * isotropicHarmonicMetric5D r0 x a b := by
  have hx : x ∈ exteriorChart5D := ⟨hr, hs2, hs3⟩
  have hrne : x 1 ≠ 0 := hr.ne'
  have hu : x 1 ^ 2 + r0 ^ 2 ≠ 0 := (radialSq_pos r0 hr).ne'
  by_cases hab : a = b
  · subst hab
    rw [ricciMatrix, Matrix.of_apply, isotropicHarmonicMetric5D_diag_rational r0 hr]
    fin_cases a
    · change ricci (isotropicHarmonicMetric5D r0) 0 0 x = _
      rw [ricci_iso_00 r0 hr hs2 hs3]
      simp [Matrix.diagonal]; field_simp [hu]
    · change ricci (isotropicHarmonicMetric5D r0) 1 1 x = _
      rw [ricci_iso_11 r0 hr hs2 hs3]
      simp [Matrix.diagonal]; field_simp [hrne, hu]
    · change ricci (isotropicHarmonicMetric5D r0) 2 2 x = _
      rw [ricci_iso_22 r0 hr hs2 hs3]
      simp [Matrix.diagonal]; field_simp [hu]
    · change ricci (isotropicHarmonicMetric5D r0) 3 3 x = _
      rw [ricci_iso_33 r0 hr hs2 hs3]
      simp [Matrix.diagonal]; field_simp [hu]
    · change ricci (isotropicHarmonicMetric5D r0) 4 4 x = _
      rw [ricci_iso_44 r0 hr hs2 hs3]
      simp [Matrix.diagonal]; field_simp [hu]
  · rw [ricciMatrix, Matrix.of_apply, ricci_iso_offdiag r0 hx hab]
    have hg0 : isotropicHarmonicMetric5D r0 x a b = 0 := by
      unfold isotropicHarmonicMetric5D
      exact Matrix.diagonal_apply_ne _ hab
    rw [hg0, mul_zero]

private theorem einstein_iso_block_exact (r0 : ℝ) {x : Coord5} (hr : 0 < x 1)
    (hs2 : Real.sin (x 2) ≠ 0) (hs3 : Real.sin (x 3) ≠ 0) (a b : Fin 5) :
    einsteinMatrix5D (isotropicHarmonicMetric5D r0) x a b =
      (if a.val < 2 then -(3 * r0 ^ 4) / (x 1 ^ 2 + r0 ^ 2) ^ 3
       else 3 * r0 ^ 4 / (x 1 ^ 2 + r0 ^ 2) ^ 3) * isotropicHarmonicMetric5D r0 x a b := by
  unfold einsteinMatrix5D
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [ricci_iso_block_exact r0 hr hs2 hs3 a b, scalarCurvature_iso_exact r0 hr hs2 hs3]
  split_ifs <;> ring

private theorem emFieldStrength_potential_aux (q r0 : ℝ) {x : Coord5} (hr : 0 < x 1)
    (a b : Fin 5) :
    emFieldStrength (electricPotential5D q r0) x a b =
      if a = 0 ∧ b = 1 then -(2 * q * x 1 * r0 ^ 2 / (x 1 ^ 2 + r0 ^ 2) ^ 2)
      else if a = 1 ∧ b = 0 then 2 * q * x 1 * r0 ^ 2 / (x 1 ^ 2 + r0 ^ 2) ^ 2
      else 0 := by
  have hu : x 1 ^ 2 + r0 ^ 2 ≠ 0 := (radialSq_pos r0 hr).ne'
  have hopen : IsOpen {y : Coord5 | 0 < y 1} :=
    isOpen_lt continuous_const (continuous_apply (1 : Fin 5))
  have hA0_eq : ∀ y ∈ {z : Coord5 | 0 < z 1},
      electricPotential5D q r0 y 0 = q * y 1 ^ 2 / (y 1 ^ 2 + r0 ^ 2) := by
    intro y hy
    have hyne : y 1 ≠ 0 := hy.ne'
    have hyu : y 1 ^ 2 + r0 ^ 2 ≠ 0 := (radialSq_pos r0 hy).ne'
    simp only [electricPotential5D, ite_true, harmonicFn_eq_div r0 hyne]
    field_simp [hyne, hyu]
  have hd_r : HasDerivAt (fun t : ℝ => q * t ^ 2 / (t ^ 2 + r0 ^ 2))
      (2 * q * x 1 * r0 ^ 2 / (x 1 ^ 2 + r0 ^ 2) ^ 2) (x 1) := by
    have hnum : HasDerivAt (fun t : ℝ => q * t ^ 2) (2 * q * x 1) (x 1) := by
      have h := (hasDerivAt_pow 2 (x 1)).const_mul q
      convert h using 1; ring
    have hq := hnum.div (hasDerivAt_radialSq r0 (x 1)) hu
    refine hq.congr_deriv ?_
    field_simp [hu]
    ring
  have hpdA : ∀ e c : Fin 5, pd e (fun y => electricPotential5D q r0 y c) x =
      if c = 0 ∧ e = 1 then 2 * q * x 1 * r0 ^ 2 / (x 1 ^ 2 + r0 ^ 2) ^ 2 else 0 := by
    intro e c
    by_cases hc : c = 0
    · subst hc
      rw [pd_congr hopen hA0_eq hr e, pd5_comp_coord (c := 1) hd_r e]
      simp
    · have h0 : (fun y : Coord5 => electricPotential5D q r0 y c) = fun _ => 0 := by
        funext y; simp [electricPotential5D, hc]
      simp [h0, pd_const, hc]
  unfold emFieldStrength
  simp only [Matrix.of_apply, hpdA]
  fin_cases a <;> fin_cases b <;> simp

private theorem raise2_emFieldStrength_iso (q r0 : ℝ) {x : Coord5} (hr : 0 < x 1)
    (hs2 : Real.sin (x 2) ≠ 0) (hs3 : Real.sin (x 3) ≠ 0) (a b : Fin 5) :
    raise2 (isotropicHarmonicMetric5D r0) (emFieldStrength (electricPotential5D q r0)) x a b =
      if a = 0 ∧ b = 1 then 2 * q * r0 ^ 2 / (x 1 * (x 1 ^ 2 + r0 ^ 2))
      else if a = 1 ∧ b = 0 then -(2 * q * r0 ^ 2 / (x 1 * (x 1 ^ 2 + r0 ^ 2)))
      else 0 := by
  have hx : x ∈ exteriorChart5D := ⟨hr, hs2, hs3⟩
  have hrne : x 1 ≠ 0 := hr.ne'
  have hu : x 1 ^ 2 + r0 ^ 2 ≠ 0 := (radialSq_pos r0 hr).ne'
  have hH : harmonicFn r0 (x 1) = (x 1 ^ 2 + r0 ^ 2) / x 1 ^ 2 := harmonicFn_eq_div r0 hrne
  unfold raise2
  rw [isotropicHarmonicMetric5D_inv_aux r0 hx]
  simp only [Matrix.mul_apply, Fin.sum_univ_five, isotropicHarmonicMetricInv5D,
    Matrix.diagonal_apply, emFieldStrength_potential_aux q r0 hr]
  fin_cases a <;> fin_cases b <;> simp [hH] <;> field_simp [hrne, hu]

private theorem volDensity_iso_eq (r0 : ℝ) {x : Coord5} (hx : x ∈ exteriorChart5D) :
    volDensity (isotropicHarmonicMetric5D r0) x =
      x 1 * (x 1 ^ 2 + r0 ^ 2) * Real.sin (x 2) ^ 2 * |Real.sin (x 3)| := by
  have hr : 0 < x 1 := hx.1
  have hu : 0 < x 1 ^ 2 + r0 ^ 2 := radialSq_pos r0 hr
  have hdet := (isotropicHarmonicMetric5D_det_aux r0 hx).1
  have hnn : 0 ≤ x 1 ^ 2 * (x 1 ^ 2 + r0 ^ 2) ^ 2 * Real.sin (x 2) ^ 4 * Real.sin (x 3) ^ 2 := by
    positivity
  unfold volDensity
  rw [hdet, abs_neg, abs_of_nonneg hnn]
  have hsq : x 1 ^ 2 * (x 1 ^ 2 + r0 ^ 2) ^ 2 * Real.sin (x 2) ^ 4 * Real.sin (x 3) ^ 2 =
      (x 1 * (x 1 ^ 2 + r0 ^ 2) * Real.sin (x 2) ^ 2 * |Real.sin (x 3)|) ^ 2 := by
    have hs : |Real.sin (x 3)| ^ 2 = Real.sin (x 3) ^ 2 := sq_abs (Real.sin (x 3))
    calc x 1 ^ 2 * (x 1 ^ 2 + r0 ^ 2) ^ 2 * Real.sin (x 2) ^ 4 * Real.sin (x 3) ^ 2
        = x 1 ^ 2 * (x 1 ^ 2 + r0 ^ 2) ^ 2 * Real.sin (x 2) ^ 4 * |Real.sin (x 3)| ^ 2 := by
          rw [hs]
      _ = (x 1 * (x 1 ^ 2 + r0 ^ 2) * Real.sin (x 2) ^ 2 * |Real.sin (x 3)|) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by positivity)]

private theorem maxwellInvariant_iso_exact (q r0 : ℝ) {x : Coord5} (hr : 0 < x 1)
    (hs2 : Real.sin (x 2) ≠ 0) (hs3 : Real.sin (x 3) ≠ 0) :
    maxwellInvariant (isotropicHarmonicMetric5D r0) (electricPotential5D q r0) x =
      -(8 * q ^ 2 * r0 ^ 4) / (x 1 ^ 2 + r0 ^ 2) ^ 3 := by
  have hx : x ∈ exteriorChart5D := ⟨hr, hs2, hs3⟩
  have hrne : x 1 ≠ 0 := hr.ne'
  have hu : x 1 ^ 2 + r0 ^ 2 ≠ 0 := (radialSq_pos r0 hr).ne'
  have hH : harmonicFn r0 (x 1) = (x 1 ^ 2 + r0 ^ 2) / x 1 ^ 2 := harmonicFn_eq_div r0 hrne
  unfold maxwellInvariant
  rw [isotropicHarmonicMetric5D_inv_aux r0 hx]
  simp only [Fin.sum_univ_five, isotropicHarmonicMetricInv5D, Matrix.diagonal_apply,
    emFieldStrength_potential_aux q r0 hr, Fin.reduceEq, and_self, and_false, false_and,
    ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, hH]
  field_simp [hrne, hu]
  ring

private theorem maxwellStressEnergy_iso_exact (q r0 : ℝ) {x : Coord5} (hr : 0 < x 1)
    (hs2 : Real.sin (x 2) ≠ 0) (hs3 : Real.sin (x 3) ≠ 0) (a c : Fin 5) :
    maxwellStressEnergy (isotropicHarmonicMetric5D r0) (electricPotential5D q r0) x a c =
      (if a.val < 2 then -(2 * q ^ 2 * r0 ^ 4) / (x 1 ^ 2 + r0 ^ 2) ^ 3
       else 2 * q ^ 2 * r0 ^ 4 / (x 1 ^ 2 + r0 ^ 2) ^ 3) *
      isotropicHarmonicMetric5D r0 x a c := by
  have hx : x ∈ exteriorChart5D := ⟨hr, hs2, hs3⟩
  have hrne : x 1 ≠ 0 := hr.ne'
  have hu : x 1 ^ 2 + r0 ^ 2 ≠ 0 := (radialSq_pos r0 hr).ne'
  have hH : harmonicFn r0 (x 1) = (x 1 ^ 2 + r0 ^ 2) / x 1 ^ 2 := harmonicFn_eq_div r0 hrne
  unfold maxwellStressEnergy
  rw [Matrix.of_apply, isotropicHarmonicMetric5D_inv_aux r0 hx,
    maxwellInvariant_iso_exact q r0 hr hs2 hs3, isotropicHarmonicMetric5D_diag_rational r0 hr]
  simp only [Fin.sum_univ_five, isotropicHarmonicMetricInv5D, Matrix.diagonal_apply,
    emFieldStrength_potential_aux q r0 hr, hH]
  fin_cases a <;> fin_cases c <;> simp <;> field_simp [hrne, hu] <;> ring

end PrivateCore

theorem equalChargeMetric5D_eq_isotropicHarmonicMetric5D (r0 : ℝ) (hr0 : 0 < r0) :
    equalChargeMetric5D r0 hr0 = isotropicHarmonicMetric5D r0 := by
  funext x
  have hh : 0 < harmonicFn r0 (x 1) := harmonicFn_pos r0 (x 1)
  have hprod : threeChargeHarmonicProd (equalChargeParams r0 hr0) (x 1) =
      harmonicFn r0 (x 1) ^ 3 := by
    unfold threeChargeHarmonicProd equalChargeParams
    ring
  have h13 : threeChargeHarmonicProd (equalChargeParams r0 hr0) (x 1) ^ ((1 : ℝ) / 3) =
      harmonicFn r0 (x 1) := by
    rw [hprod, ← Real.rpow_natCast (harmonicFn r0 (x 1)) 3, ← Real.rpow_mul hh.le]
    norm_num
  have h23 : threeChargeHarmonicProd (equalChargeParams r0 hr0) (x 1) ^ (-(2 : ℝ) / 3) =
      (harmonicFn r0 (x 1) ^ 2)⁻¹ := by
    rw [hprod, ← Real.rpow_natCast (harmonicFn r0 (x 1)) 3, ← Real.rpow_mul hh.le]
    have harg : ((3 : ℕ) : ℝ) * (-(2 : ℝ) / 3) = -((2 : ℕ) : ℝ) := by norm_num
    rw [harg, Real.rpow_neg hh.le, Real.rpow_natCast]
  dsimp only [equalChargeMetric5D, threeChargeMetric5D, isotropicHarmonicMetric5D]
  rw [h13, h23]

theorem isotropicHarmonicMetric5D_isMetricOn (r0 : ℝ) :
    IsMetricOn (isotropicHarmonicMetric5D r0) exteriorChart5D := by
  refine ⟨exteriorChart5D_isOpen, ?_, ?_, fun x hx => (isotropicHarmonicMetric5D_det_aux r0 hx).2⟩
  · intro a b
    have hH : ContDiffOn ℝ ∞ (fun y : Coord5 => harmonicFn r0 (y 1)) exteriorChart5D :=
      contDiffOn_harmonicFn5D r0
    have hr2 : ContDiffOn ℝ ∞ (fun y : Coord5 => y 1 ^ 2) exteriorChart5D :=
      (contDiffOn_coord5 1).pow 2
    have har : ContDiffOn ℝ ∞ (fun y : Coord5 => harmonicFn r0 (y 1) * y 1 ^ 2) exteriorChart5D :=
      hH.mul hr2
    have hs2 : ContDiffOn ℝ ∞ (fun y : Coord5 => Real.sin (y 2) ^ 2) exteriorChart5D :=
      (Real.contDiff_sin.comp_contDiffOn (contDiffOn_coord5 2)).pow 2
    have hs3 : ContDiffOn ℝ ∞ (fun y : Coord5 => Real.sin (y 3) ^ 2) exteriorChart5D :=
      (Real.contDiff_sin.comp_contDiffOn (contDiffOn_coord5 3)).pow 2
    have hg0 : ContDiffOn ℝ ∞ (fun y : Coord5 => -(harmonicFn r0 (y 1) ^ 2)⁻¹) exteriorChart5D :=
      ((hH.pow 2).inv (fun y _ => pow_ne_zero 2 (harmonicFn_pos r0 (y 1)).ne')).neg
    by_cases hab : a = b
    · subst hab
      have hdiag : (fun y : Coord5 => isotropicHarmonicMetric5D r0 y a a) =
          fun y => (![-(harmonicFn r0 (y 1) ^ 2)⁻¹, harmonicFn r0 (y 1),
            harmonicFn r0 (y 1) * y 1 ^ 2,
            harmonicFn r0 (y 1) * y 1 ^ 2 * Real.sin (y 2) ^ 2,
            harmonicFn r0 (y 1) * y 1 ^ 2 * Real.sin (y 2) ^ 2 * Real.sin (y 3) ^ 2] :
            Fin 5 → ℝ) a := by
        funext y; simp only [isotropicHarmonicMetric5D, Matrix.diagonal_apply_eq]
      rw [hdiag]
      fin_cases a
      · exact hg0
      · exact hH
      · exact har
      · exact har.mul hs2
      · exact (har.mul hs2).mul hs3
    · have hzero : (fun y : Coord5 => isotropicHarmonicMetric5D r0 y a b) = fun _ => 0 := by
        funext y; simp only [isotropicHarmonicMetric5D, Matrix.diagonal_apply, hab, ite_false]
      rw [hzero]
      exact contDiffOn_const
  · intro x _
    unfold isotropicHarmonicMetric5D
    exact Matrix.diagonal_transpose _

theorem equalChargeMetric5D_isMetricOn (r0 : ℝ) (hr0 : 0 < r0) :
    IsMetricOn (equalChargeMetric5D r0 hr0) exteriorChart5D := by
  rw [equalChargeMetric5D_eq_isotropicHarmonicMetric5D r0 hr0]
  exact isotropicHarmonicMetric5D_isMetricOn r0

theorem equalChargeMetric5D_det_inv_lorentzian (r0 : ℝ) (hr0 : 0 < r0)
    {x : Coord5} (hx : x ∈ exteriorChart5D) :
    (equalChargeMetric5D r0 hr0 x).det =
      -(x 1 ^ 2 * (x 1 ^ 2 + r0 ^ 2) ^ 2 * Real.sin (x 2) ^ 4 * Real.sin (x 3) ^ 2) ∧
    (equalChargeMetric5D r0 hr0 x).det ≠ 0 ∧
    equalChargeMetric5D r0 hr0 x * isotropicHarmonicMetricInv5D r0 x = 1 ∧
    (equalChargeMetric5D r0 hr0 x)⁻¹ = isotropicHarmonicMetricInv5D r0 x ∧
    IsLorentzianMetricAt5D (equalChargeMetric5D r0 hr0 x) := by
  rw [equalChargeMetric5D_eq_isotropicHarmonicMetric5D r0 hr0]
  have hd := isotropicHarmonicMetric5D_det_aux r0 hx
  exact ⟨hd.1, hd.2, isotropicHarmonicMetric5D_mul_inv_aux r0 hx,
    isotropicHarmonicMetric5D_inv_aux r0 hx,
    isotropicHarmonicMetric5D_lorentzian_aux r0 hx⟩

theorem equalChargeMetric5D_curvature_exact (r0 : ℝ) (hr0 : 0 < r0)
    {x : Coord5} (hx : x ∈ exteriorChart5D) :
    scalarCurvature (equalChargeMetric5D r0 hr0) x =
      -(2 * r0 ^ 4) / (x 1 ^ 2 + r0 ^ 2) ^ 3 ∧
    (∀ a b : Fin 5, ricciMatrix (equalChargeMetric5D r0 hr0) x a b =
      (if a.val < 2 then -(4 * r0 ^ 4) / (x 1 ^ 2 + r0 ^ 2) ^ 3
       else 2 * r0 ^ 4 / (x 1 ^ 2 + r0 ^ 2) ^ 3) * equalChargeMetric5D r0 hr0 x a b) ∧
    (∀ a b : Fin 5, einsteinMatrix5D (equalChargeMetric5D r0 hr0) x a b =
      (if a.val < 2 then -(3 * r0 ^ 4) / (x 1 ^ 2 + r0 ^ 2) ^ 3
       else 3 * r0 ^ 4 / (x 1 ^ 2 + r0 ^ 2) ^ 3) * equalChargeMetric5D r0 hr0 x a b) := by
  rw [equalChargeMetric5D_eq_isotropicHarmonicMetric5D r0 hr0]
  exact ⟨scalarCurvature_iso_exact r0 hx.1 hx.2.1 hx.2.2,
    ricci_iso_block_exact r0 hx.1 hx.2.1 hx.2.2,
    einstein_iso_block_exact r0 hx.1 hx.2.1 hx.2.2⟩

theorem electricPotential5D_smooth (q r0 : ℝ) :
    ContDiffOn ℝ ∞ (electricPotential5D q r0) exteriorChart5D := by
  refine contDiffOn_pi.mpr fun a => ?_
  by_cases ha : a = 0
  · subst ha
    have heq : (fun y : Coord5 => electricPotential5D q r0 y 0) =
        fun y => q * (harmonicFn r0 (y 1))⁻¹ := by
      funext y; simp [electricPotential5D]
    rw [heq]
    exact contDiffOn_const.mul
      ((contDiffOn_harmonicFn5D r0).inv (fun y _ => (harmonicFn_pos r0 (y 1)).ne'))
  · have heq : (fun y : Coord5 => electricPotential5D q r0 y a) = fun _ => 0 := by
      funext y; simp [electricPotential5D, ha]
    rw [heq]
    exact contDiffOn_const

theorem electricPotential5D_emFieldStrength_eq (q r0 : ℝ) {x : Coord5}
    (hr : 0 < x 1) (a b : Fin 5) :
    emFieldStrength (electricPotential5D q r0) x a b =
      if a = 0 ∧ b = 1 then -(2 * q * x 1 * r0 ^ 2 / (x 1 ^ 2 + r0 ^ 2) ^ 2)
      else if a = 1 ∧ b = 0 then 2 * q * x 1 * r0 ^ 2 / (x 1 ^ 2 + r0 ^ 2) ^ 2
      else 0 :=
  emFieldStrength_potential_aux q r0 hr a b

theorem equalCharge_maxwell_equations (q r0 : ℝ) (hr0 : 0 < r0)
    {x : Coord5} (hx : x ∈ exteriorChart5D) :
    (∀ a b c : Fin 5,
      maxwellBianchi5D (emFieldStrength (electricPotential5D q r0)) a b c x = 0) ∧
    (∀ b : Fin 5,
      covDivContravariant2 (equalChargeMetric5D r0 hr0)
        (raise2 (equalChargeMetric5D r0 hr0)
          (emFieldStrength (electricPotential5D q r0))) b x = 0) ∧
    (∀ b : Fin 5,
      maxwellFluxDiv5D (equalChargeMetric5D r0 hr0) (electricPotential5D q r0) b x = 0) := by
  rw [equalChargeMetric5D_eq_isotropicHarmonicMetric5D r0 hr0]
  have hr := hx.1
  have hrne : x 1 ≠ 0 := hr.ne'
  have hu : x 1 ^ 2 + r0 ^ 2 ≠ 0 := (radialSq_pos r0 hr).ne'
  have hs2 := hx.2.1
  have hs3 := hx.2.2
  have hAsmooth : ∀ i : Fin 5,
      ContDiffOn ℝ ∞ (fun y : Coord5 => electricPotential5D q r0 y i) exteriorChart5D := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i).contDiff.comp_contDiffOn
      (electricPotential5D_smooth q r0)
  have hbianchi : ∀ a b c : Fin 5,
      maxwellBianchi5D (emFieldStrength (electricPotential5D q r0)) a b c x = 0 := by
    intro a b c
    have hpdF : ∀ u i j : Fin 5,
        pd u (fun y => emFieldStrength (electricPotential5D q r0) y i j) x =
          pd u (pd i (fun y => electricPotential5D q r0 y j)) x -
          pd u (pd j (fun y => electricPotential5D q r0 y i)) x := fun u i j =>
      pd_sub (differentiableAt_of_smoothOn exteriorChart5D_isOpen
          (smooth_pd exteriorChart5D_isOpen (hAsmooth j) i) hx)
        (differentiableAt_of_smoothOn exteriorChart5D_isOpen
          (smooth_pd exteriorChart5D_isOpen (hAsmooth i) j) hx) u
    unfold maxwellBianchi5D
    rw [hpdF c a b, hpdF a b c, hpdF b c a,
      pd_comm exteriorChart5D_isOpen (hAsmooth b) hx c a,
      pd_comm exteriorChart5D_isOpen (hAsmooth a) hx c b,
      pd_comm exteriorChart5D_isOpen (hAsmooth c) hx a b]
    ring
  have hF10_deriv : HasDerivAt (fun t : ℝ => -(2 * q * r0 ^ 2 / (t * (t ^ 2 + r0 ^ 2))))
      (2 * q * r0 ^ 2 * (3 * x 1 ^ 2 + r0 ^ 2) / (x 1 ^ 2 * (x 1 ^ 2 + r0 ^ 2) ^ 2)) (x 1) := by
    have hden : HasDerivAt (fun t : ℝ => t * (t ^ 2 + r0 ^ 2))
        (3 * x 1 ^ 2 + r0 ^ 2) (x 1) := by
      have h := (hasDerivAt_id (x 1)).fun_mul (hasDerivAt_radialSq r0 (x 1))
      exact h.congr_deriv (by dsimp only [id_eq]; ring)
    have hq := ((hasDerivAt_const (x 1) (2 * q * r0 ^ 2)).div hden (mul_ne_zero hrne hu)).neg
    refine hq.congr_deriv ?_
    field_simp [hrne, hu]
    ring
  have hpd_up : ∀ a b : Fin 5,
      pd a (fun y => raise2 (isotropicHarmonicMetric5D r0)
        (emFieldStrength (electricPotential5D q r0)) y a b) x =
      if a = 1 ∧ b = 0 then
        2 * q * r0 ^ 2 * (3 * x 1 ^ 2 + r0 ^ 2) / (x 1 ^ 2 * (x 1 ^ 2 + r0 ^ 2) ^ 2)
      else 0 := by
    intro a b
    rw [pd_congr exteriorChart5D_isOpen
      (fun y hy => raise2_emFieldStrength_iso q r0 hy.1 hy.2.1 hy.2.2 a b) hx a]
    by_cases h01 : a = 0 ∧ b = 1
    · rcases h01 with ⟨rfl, rfl⟩
      simp only [ite_eq_right (show ¬((0 : Fin 5) = 1 ∧ (1 : Fin 5) = 0) by decide)]
      have h0 := pd5_comp_coord (c := 1) hF10_deriv.neg 0
      simpa [neg_neg] using h0
    · by_cases h10 : a = 1 ∧ b = 0
      · rcases h10 with ⟨rfl, rfl⟩
        simp only [ite_eq_right (show ¬((1 : Fin 5) = 0 ∧ (0 : Fin 5) = 1) by decide)]
        simpa using pd5_comp_coord (c := 1) hF10_deriv 1
      · simp only [ite_eq_right h01, ite_eq_right h10]
        exact pd_const 0 _
  have hcov : ∀ b : Fin 5,
      covDivContravariant2 (isotropicHarmonicMetric5D r0)
        (raise2 (isotropicHarmonicMetric5D r0)
          (emFieldStrength (electricPotential5D q r0))) b x = 0 := by
    intro b
    unfold covDivContravariant2
    simp only [hpd_up, Fin.sum_univ_five, christoffel_iso_of_a r0 hx,
      raise2_emFieldStrength_iso q r0 hr hs2 hs3]
    fin_cases b
    · dsimp only
      simp [isoChristoffel5D, rDivU]
      field_simp [hrne, hu]
      ring
    all_goals
      dsimp only
      simp [isoChristoffel5D]
  have hflux : ∀ b : Fin 5,
      maxwellFluxDiv5D (isotropicHarmonicMetric5D r0) (electricPotential5D q r0) b x = 0 := by
    intro b
    unfold maxwellFluxDiv5D
    have hsum : ∑ a : Fin 5,
        pd a (fun y => volDensity (isotropicHarmonicMetric5D r0) y *
          raise2 (isotropicHarmonicMetric5D r0)
            (emFieldStrength (electricPotential5D q r0)) y a b) x = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      have heq_fn : ∀ y ∈ exteriorChart5D,
          volDensity (isotropicHarmonicMetric5D r0) y *
            raise2 (isotropicHarmonicMetric5D r0)
              (emFieldStrength (electricPotential5D q r0)) y a b =
          if a = 0 ∧ b = 1 then
            2 * q * r0 ^ 2 * Real.sin (y 2) ^ 2 * |Real.sin (y 3)|
          else if a = 1 ∧ b = 0 then
            -(2 * q * r0 ^ 2 * Real.sin (y 2) ^ 2 * |Real.sin (y 3)|)
          else 0 := by
        intro y hy
        rw [volDensity_iso_eq r0 hy, raise2_emFieldStrength_iso q r0 hy.1 hy.2.1 hy.2.2 a b]
        have hyr : y 1 ≠ 0 := hy.1.ne'
        have hyu : y 1 ^ 2 + r0 ^ 2 ≠ 0 := (radialSq_pos r0 hy.1).ne'
        split_ifs
        · field_simp [hyr, hyu]
        · field_simp [hyr, hyu]
        · ring
      rw [pd_congr exteriorChart5D_isOpen heq_fn hx a]
      by_cases h01 : a = 0 ∧ b = 1
      · rcases h01 with ⟨rfl, rfl⟩
        simp only
        exact pd5_eq_zero_of_const_along fun t => by simp
      · by_cases h10 : a = 1 ∧ b = 0
        · rcases h10 with ⟨rfl, rfl⟩
          simp only [ite_eq_right (show ¬((1 : Fin 5) = 0 ∧ (0 : Fin 5) = 1) by decide)]
          exact pd5_eq_zero_of_const_along fun t => by simp
        · simp only [ite_eq_right h01, ite_eq_right h10]
          exact pd_const 0 _
    rw [hsum, mul_zero]
  exact ⟨hbianchi, hcov, hflux⟩

theorem equalCharge_maxwell_stationary_and_conserved (q r0 : ℝ) (hr0 : 0 < r0) :
    IsMatterStationary maxwellAction exteriorChart5D
      (equalChargeMetric5D r0 hr0) (electricPotential5D q r0) ∧
    (∀ x ∈ exteriorChart5D, ∀ e : Fin 5,
      divergence (equalChargeMetric5D r0 hr0)
        (maxwellStressEnergy (equalChargeMetric5D r0 hr0) (electricPotential5D q r0)) e x = 0) ∧
    (∀ x ∈ exteriorChart5D, ∀ e : Fin 5,
      divergence (equalChargeMetric5D r0 hr0)
        (einsteinMatrix5D (equalChargeMetric5D r0 hr0)) e x = 0) := by
  have hg := equalChargeMetric5D_isMetricOn r0 hr0
  have hA := electricPotential5D_smooth q r0
  have heom : ∀ x ∈ exteriorChart5D, ∀ b : Fin 5,
      covDivContravariant2 (equalChargeMetric5D r0 hr0)
        (raise2 (equalChargeMetric5D r0 hr0)
          (emFieldStrength (electricPotential5D q r0))) b x = 0 :=
    fun x hx => (equalCharge_maxwell_equations q r0 hr0 hx).2.1
  refine ⟨(maxwell_isMatterStationary_iff hg hA).mpr heom,
    maxwellStressEnergy_conserved_on_shell hg hA heom, fun x hx e => ?_⟩
  have hR_sm : Smooth exteriorChart5D (ricciMatrix (equalChargeMetric5D r0 hr0)) := fun a b => by
    unfold ricciMatrix
    simp only [Matrix.of_apply, ricci]
    exact ContDiffOn.sum fun c _ => by
      have hcurv : ContDiffOn ℝ ∞
          (fun y => curv (equalChargeMetric5D r0 hr0) c b y c a) exteriorChart5D :=
        hg.smooth_curv c b c a
      exact hcurv.congr fun y _ => (curv_apply c a c b).symm
  have hsc_sm : ContDiffOn ℝ ∞ (scalarCurvature (equalChargeMetric5D r0 hr0)) exteriorChart5D :=
    hg.smooth_scalarCurvature
  have hterm_sm : Smooth exteriorChart5D
      (fun y => (scalarCurvature (equalChargeMetric5D r0 hr0) y / 2) •
        equalChargeMetric5D r0 hr0 y) := fun a b =>
    (hsc_sm.div_const 2).mul (hg.smooth a b)
  have hdiv : divergence (equalChargeMetric5D r0 hr0)
      (einsteinMatrix5D (equalChargeMetric5D r0 hr0)) e x =
      divergence (equalChargeMetric5D r0 hr0) (ricciMatrix (equalChargeMetric5D r0 hr0)) e x -
      divergence (equalChargeMetric5D r0 hr0)
        (fun y => (scalarCurvature (equalChargeMetric5D r0 hr0) y / 2) •
          equalChargeMetric5D r0 hr0 y) e x :=
    divergence_sub hg hR_sm hterm_sm hx e
  rw [hdiv, contracted_bianchi hg hx e, divergence_smul_metric hg hx e]
  have hhalf : pd e (fun y => scalarCurvature (equalChargeMetric5D r0 hr0) y / 2) x =
      1 / 2 * pd e (scalarCurvature (equalChargeMetric5D r0 hr0)) x := by
    have hfun : (fun y => scalarCurvature (equalChargeMetric5D r0 hr0) y / 2) =
        fun y => (1 / 2 : ℝ) * scalarCurvature (equalChargeMetric5D r0 hr0) y := by
      funext y; ring
    rw [hfun, pd_const_mul (1 / 2)
      (differentiableAt_of_smoothOn hg.isOpen hsc_sm hx) e]
  rw [hhalf]
  ring

theorem equalCharge_maxwellStressEnergy_and_trace (q r0 : ℝ) (hr0 : 0 < r0)
    {x : Coord5} (hx : x ∈ exteriorChart5D) :
    maxwellInvariant (equalChargeMetric5D r0 hr0) (electricPotential5D q r0) x =
      -(8 * q ^ 2 * r0 ^ 4) / (x 1 ^ 2 + r0 ^ 2) ^ 3 ∧
    (∀ a b : Fin 5,
      maxwellStressEnergy (equalChargeMetric5D r0 hr0) (electricPotential5D q r0) x a b =
        (if a.val < 2 then -(2 * q ^ 2 * r0 ^ 4) / (x 1 ^ 2 + r0 ^ 2) ^ 3
         else 2 * q ^ 2 * r0 ^ 4 / (x 1 ^ 2 + r0 ^ 2) ^ 3) *
        equalChargeMetric5D r0 hr0 x a b) ∧
    ∑ a : Fin 5,
      raise (equalChargeMetric5D r0 hr0)
        (maxwellStressEnergy (equalChargeMetric5D r0 hr0) (electricPotential5D q r0)) x a a =
      -(1 / 4) * maxwellInvariant (equalChargeMetric5D r0 hr0) (electricPotential5D q r0) x := by
  rw [equalChargeMetric5D_eq_isotropicHarmonicMetric5D r0 hr0]
  have hr := hx.1
  have hs2 := hx.2.1
  have hs3 := hx.2.2
  have hinv := maxwellInvariant_iso_exact q r0 hr hs2 hs3
  have hT := maxwellStressEnergy_iso_exact q r0 hr hs2 hs3
  refine ⟨hinv, hT, ?_⟩
  have hinv_mul : (isotropicHarmonicMetric5D r0 x)⁻¹ * isotropicHarmonicMetric5D r0 x = 1 := by
    have hdet := (isotropicHarmonicMetric5D_det_aux r0 hx).2
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hraise_diag : ∀ a : Fin 5,
      raise (isotropicHarmonicMetric5D r0)
        (maxwellStressEnergy (isotropicHarmonicMetric5D r0) (electricPotential5D q r0)) x a a =
      if a.val < 2 then -(2 * q ^ 2 * r0 ^ 4) / (x 1 ^ 2 + r0 ^ 2) ^ 3
      else 2 * q ^ 2 * r0 ^ 4 / (x 1 ^ 2 + r0 ^ 2) ^ 3 := by
    intro a
    unfold raise
    rw [Matrix.mul_apply, isotropicHarmonicMetric5D_inv_aux r0 hx]
    rw [Finset.sum_eq_single a]
    · rw [hT a a]
      have h1 : isotropicHarmonicMetricInv5D r0 x a a * isotropicHarmonicMetric5D r0 x a a = 1 := by
        have h := congrFun (congrFun hinv_mul a) a
        rw [isotropicHarmonicMetric5D_inv_aux r0 hx, Matrix.mul_apply, Matrix.one_apply_eq] at h
        rw [Finset.sum_eq_single a] at h
        · exact h
        · intro k _ hka
          unfold isotropicHarmonicMetricInv5D
          rw [Matrix.diagonal_apply_ne _ (Ne.symm hka), zero_mul]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      calc isotropicHarmonicMetricInv5D r0 x a a *
            ((if a.val < 2 then -(2 * q ^ 2 * r0 ^ 4) / (x 1 ^ 2 + r0 ^ 2) ^ 3
              else 2 * q ^ 2 * r0 ^ 4 / (x 1 ^ 2 + r0 ^ 2) ^ 3) *
              isotropicHarmonicMetric5D r0 x a a)
          = (if a.val < 2 then -(2 * q ^ 2 * r0 ^ 4) / (x 1 ^ 2 + r0 ^ 2) ^ 3
             else 2 * q ^ 2 * r0 ^ 4 / (x 1 ^ 2 + r0 ^ 2) ^ 3) *
            (isotropicHarmonicMetricInv5D r0 x a a * isotropicHarmonicMetric5D r0 x a a) := by ring
        _ = _ := by rw [h1, mul_one]
    · intro k _ hka
      unfold isotropicHarmonicMetricInv5D
      rw [Matrix.diagonal_apply_ne _ (Ne.symm hka), zero_mul]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  simp only [Fin.sum_univ_five, hraise_diag, Fin.val_zero, Fin.val_one, Fin.val_two,
    fin5_val_three, fin5_val_four, hinv]
  norm_num
  ring

theorem equalCharge_einstein_maxwell_iff (r0 κ q : ℝ) (hr0 : 0 < r0)
    {x : Coord5} (hx : x ∈ exteriorChart5D) :
    einsteinMatrix5D (equalChargeMetric5D r0 hr0) x =
      κ • maxwellStressEnergy (equalChargeMetric5D r0 hr0) (electricPotential5D q r0) x ↔
    2 * κ * q ^ 2 = 3 := by
  have hcurv := (equalChargeMetric5D_curvature_exact r0 hr0 hx).2.2
  have hT := (equalCharge_maxwellStressEnergy_and_trace q r0 hr0 hx).2.1
  constructor
  · intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp only [Matrix.smul_apply, smul_eq_mul] at h00
    rw [hcurv 0 0, hT 0 0] at h00
    simp only [Fin.val_zero, Nat.zero_lt_two, ite_true] at h00
    have hg00 : equalChargeMetric5D r0 hr0 x 0 0 ≠ 0 := by
      rw [equalChargeMetric5D_eq_isotropicHarmonicMetric5D r0 hr0,
        isotropicHarmonicMetric5D_diag_rational r0 hx.1]
      simp [Matrix.diagonal, hx.1.ne', (radialSq_pos r0 hx.1).ne']
    have hfac : -(3 * r0 ^ 4) / (x 1 ^ 2 + r0 ^ 2) ^ 3 =
        κ * (-(2 * q ^ 2 * r0 ^ 4) / (x 1 ^ 2 + r0 ^ 2) ^ 3) := by
      apply mul_right_cancel₀ hg00
      linarith
    have hu3 : (x 1 ^ 2 + r0 ^ 2) ^ 3 ≠ 0 := pow_ne_zero 3 (radialSq_pos r0 hx.1).ne'
    have hr04 : r0 ^ 4 ≠ 0 := pow_ne_zero 4 hr0.ne'
    have hnum : -(3 * r0 ^ 4) = -(2 * κ * q ^ 2 * r0 ^ 4) := by
      have hmul' := congrArg (fun t => t * (x 1 ^ 2 + r0 ^ 2) ^ 3) hfac
      have hl : -(3 * r0 ^ 4) / (x 1 ^ 2 + r0 ^ 2) ^ 3 * (x 1 ^ 2 + r0 ^ 2) ^ 3 =
          -(3 * r0 ^ 4) := div_mul_cancel₀ _ hu3
      have hr' : κ * (-(2 * q ^ 2 * r0 ^ 4) / (x 1 ^ 2 + r0 ^ 2) ^ 3) * (x 1 ^ 2 + r0 ^ 2) ^ 3 =
          -(2 * κ * q ^ 2 * r0 ^ 4) := by
        rw [mul_assoc, div_mul_cancel₀ _ hu3]; ring
      rw [hl, hr'] at hmul'
      exact hmul'
    have hmul : (2 * κ * q ^ 2 - 3) * r0 ^ 4 = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · linarith
    · exact absurd h2 hr04
  · intro hκq
    ext a b
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [hcurv a b, hT a b]
    split_ifs
    · have hnum : -(3 * r0 ^ 4) = κ * -(2 * q ^ 2 * r0 ^ 4) := by
        calc -(3 * r0 ^ 4) = -((2 * κ * q ^ 2) * r0 ^ 4) := by rw [hκq]
          _ = κ * -(2 * q ^ 2 * r0 ^ 4) := by ring
      rw [hnum]; ring
    · have hnum : 3 * r0 ^ 4 = κ * (2 * q ^ 2 * r0 ^ 4) := by
        calc 3 * r0 ^ 4 = (2 * κ * q ^ 2) * r0 ^ 4 := by rw [hκq]
          _ = κ * (2 * q ^ 2 * r0 ^ 4) := by ring
      rw [hnum]; ring

theorem threeChargeMetric5D_equalCharge_einstein_maxwell_geometrized
    (r0 : ℝ) (hr0 : 0 < r0) {x : Coord5} (hx : x ∈ exteriorChart5D) :
    let g : Coord5 → Matrix (Fin 5) (Fin 5) ℝ :=
      fun y => threeChargeMetric5D ⟨r0, r0, r0, hr0, hr0, hr0⟩ (y 1) (y 2) (y 3)
    let Apos := electricPotential5D (Real.sqrt 3 / 2) r0
    let Aneg := electricPotential5D (-(Real.sqrt 3 / 2)) r0
    IsMetricOn g exteriorChart5D ∧
    IsLorentzianMetricAt5D (g x) ∧
    (∀ a b c : Fin 5, maxwellBianchi5D (emFieldStrength Apos) a b c x = 0) ∧
    (∀ b : Fin 5, covDivContravariant2 g (raise2 g (emFieldStrength Apos)) b x = 0) ∧
    (∀ b : Fin 5, maxwellFluxDiv5D g Apos b x = 0) ∧
    einsteinMatrix5D g x = (2 : ℝ) • maxwellStressEnergy g Apos x ∧
    einsteinMatrix5D g x = (2 : ℝ) • maxwellStressEnergy g Aneg x := by
  have hmax := equalCharge_maxwell_equations (Real.sqrt 3 / 2) r0 hr0 hx
  have hpos_sq : 2 * (2 : ℝ) * (Real.sqrt 3 / 2) ^ 2 = 3 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ring_nf; rw [h3]
  have hneg_sq : 2 * (2 : ℝ) * (-(Real.sqrt 3 / 2)) ^ 2 = 3 := by
    rw [neg_sq]; exact hpos_sq
  refine ⟨equalChargeMetric5D_isMetricOn r0 hr0,
    (equalChargeMetric5D_det_inv_lorentzian r0 hr0 hx).2.2.2.2,
    hmax.1, hmax.2.1, hmax.2.2,
    (equalCharge_einstein_maxwell_iff r0 2 (Real.sqrt 3 / 2) hr0 hx).mpr hpos_sq,
    (equalCharge_einstein_maxwell_iff r0 2 (-(Real.sqrt 3 / 2)) hr0 hx).mpr hneg_sq⟩

theorem threeChargeMetric5D_equalCharge_einstein_maxwell_with_G5
    (r0 G5 : ℝ) (hr0 : 0 < r0) (hG5 : 0 < G5) {x : Coord5} (hx : x ∈ exteriorChart5D) :
    let g : Coord5 → Matrix (Fin 5) (Fin 5) ℝ :=
      fun y => threeChargeMetric5D ⟨r0, r0, r0, hr0, hr0, hr0⟩ (y 1) (y 2) (y 3)
    let qExt := Real.sqrt (3 / (16 * Real.pi * G5))
    let Apos := electricPotential5D qExt r0
    let Aneg := electricPotential5D (-qExt) r0
    IsMetricOn g exteriorChart5D ∧
    IsLorentzianMetricAt5D (g x) ∧
    (∀ a b c : Fin 5, maxwellBianchi5D (emFieldStrength Apos) a b c x = 0) ∧
    (∀ b : Fin 5, covDivContravariant2 g (raise2 g (emFieldStrength Apos)) b x = 0) ∧
    (∀ b : Fin 5, maxwellFluxDiv5D g Apos b x = 0) ∧
    einsteinMatrix5D g x = (8 * Real.pi * G5) • maxwellStressEnergy g Apos x ∧
    einsteinMatrix5D g x = (8 * Real.pi * G5) • maxwellStressEnergy g Aneg x := by
  let qExt := Real.sqrt (3 / (16 * Real.pi * G5))
  have hmax := equalCharge_maxwell_equations qExt r0 hr0 hx
  have hden : 0 < 16 * Real.pi * G5 := by positivity
  have hsq : qExt ^ 2 = 3 / (16 * Real.pi * G5) := Real.sq_sqrt (div_pos (by norm_num) hden).le
  have hpos_eq : 2 * (8 * Real.pi * G5) * qExt ^ 2 = 3 := by
    rw [hsq]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi, hG5.ne']
    ring
  have hneg_eq : 2 * (8 * Real.pi * G5) * (-qExt) ^ 2 = 3 := by
    rw [neg_sq]; exact hpos_eq
  refine ⟨equalChargeMetric5D_isMetricOn r0 hr0,
    (equalChargeMetric5D_det_inv_lorentzian r0 hr0 hx).2.2.2.2,
    hmax.1, hmax.2.1, hmax.2.2,
    (equalCharge_einstein_maxwell_iff r0 (8 * Real.pi * G5) qExt hr0 hx).mpr hpos_eq,
    (equalCharge_einstein_maxwell_iff r0 (8 * Real.pi * G5) (-qExt) hr0 hx).mpr hneg_eq⟩

theorem negative_control_not_vacuum (r0 : ℝ) (hr0 : 0 < r0)
    {x : Coord5} (hx : x ∈ exteriorChart5D) :
    scalarCurvature (equalChargeMetric5D r0 hr0) x < 0 ∧
    scalarCurvature (equalChargeMetric5D r0 hr0) x ≠ 0 ∧
    0 < einsteinMatrix5D (equalChargeMetric5D r0 hr0) x 0 0 ∧
    einsteinMatrix5D (equalChargeMetric5D r0 hr0) x 0 0 ≠ 0 ∧
    einsteinMatrix5D (equalChargeMetric5D r0 hr0) x ≠ 0 ∧
    maxwellStressEnergy (equalChargeMetric5D r0 hr0) (electricPotential5D 0 r0) x = 0 := by
  rw [equalChargeMetric5D_eq_isotropicHarmonicMetric5D r0 hr0]
  have hr : 0 < x 1 := hx.1
  have hu : 0 < x 1 ^ 2 + r0 ^ 2 := radialSq_pos r0 hr
  have hR_val : scalarCurvature (isotropicHarmonicMetric5D r0) x =
      -(2 * r0 ^ 4) / (x 1 ^ 2 + r0 ^ 2) ^ 3 :=
    scalarCurvature_iso_exact r0 hx.1 hx.2.1 hx.2.2
  have hRval_neg : -(2 * r0 ^ 4) / (x 1 ^ 2 + r0 ^ 2) ^ 3 < 0 := by
    rw [neg_div]
    exact neg_lt_zero.mpr (div_pos (mul_pos two_pos (pow_pos hr0 4)) (pow_pos hu 3))
  have hG00_val : einsteinMatrix5D (isotropicHarmonicMetric5D r0) x 0 0 =
      3 * r0 ^ 4 * x 1 ^ 4 / (x 1 ^ 2 + r0 ^ 2) ^ 5 := by
    rw [einstein_iso_block_exact r0 hx.1 hx.2.1 hx.2.2 0 0,
      isotropicHarmonicMetric5D_diag_rational r0 hr]
    simp only [Fin.val_zero, Nat.zero_lt_two, ite_true, Matrix.diagonal_apply_eq,
      Matrix.cons_val_zero]
    field_simp [hu.ne']
  have hG00val_pos : 0 < 3 * r0 ^ 4 * x 1 ^ 4 / (x 1 ^ 2 + r0 ^ 2) ^ 5 :=
    div_pos (mul_pos (mul_pos (by norm_num) (pow_pos hr0 4)) (pow_pos hr 4)) (pow_pos hu 5)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hR_val]; exact hRval_neg
  · rw [hR_val]; exact hRval_neg.ne
  · rw [hG00_val]; exact hG00val_pos
  · rw [hG00_val]; exact hG00val_pos.ne'
  · intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp only [Matrix.zero_apply] at h00
    rw [hG00_val] at h00
    exact hG00val_pos.ne' h00
  · ext a b
    rw [maxwellStressEnergy_iso_exact 0 r0 hx.1 hx.2.1 hx.2.2 a b]
    simp

theorem negative_control_wrong_charge (r0 κ q : ℝ) (hr0 : 0 < r0)
    (hne : 2 * κ * q ^ 2 ≠ 3) {x : Coord5} (hx : x ∈ exteriorChart5D) :
    einsteinMatrix5D (equalChargeMetric5D r0 hr0) x ≠
      κ • maxwellStressEnergy (equalChargeMetric5D r0 hr0) (electricPotential5D q r0) x ∧
    einsteinMatrix5D (equalChargeMetric5D r0 hr0) x 0 0 ≠
      (κ • maxwellStressEnergy (equalChargeMetric5D r0 hr0) (electricPotential5D q r0) x) 0 0 := by
  have hmat : einsteinMatrix5D (equalChargeMetric5D r0 hr0) x ≠
      κ • maxwellStressEnergy (equalChargeMetric5D r0 hr0) (electricPotential5D q r0) x :=
    fun h => hne ((equalCharge_einstein_maxwell_iff r0 κ q hr0 hx).mp h)
  refine ⟨hmat, fun h00 => ?_⟩
  have hcurv := (equalChargeMetric5D_curvature_exact r0 hr0 hx).2.2 0 0
  have hT := (equalCharge_maxwellStressEnergy_and_trace q r0 hr0 hx).2.1 0 0
  simp only [Matrix.smul_apply, smul_eq_mul] at h00
  rw [hcurv, hT] at h00
  simp only [Fin.val_zero, Nat.zero_lt_two, ite_true] at h00
  have hg00 : equalChargeMetric5D r0 hr0 x 0 0 ≠ 0 := by
    rw [equalChargeMetric5D_eq_isotropicHarmonicMetric5D r0 hr0,
      isotropicHarmonicMetric5D_diag_rational r0 hx.1]
    simp [Matrix.diagonal, hx.1.ne', (radialSq_pos r0 hx.1).ne']
  have hfac : -(3 * r0 ^ 4) / (x 1 ^ 2 + r0 ^ 2) ^ 3 =
      κ * (-(2 * q ^ 2 * r0 ^ 4) / (x 1 ^ 2 + r0 ^ 2) ^ 3) := by
    apply mul_right_cancel₀ hg00; linarith
  have hu3 : (x 1 ^ 2 + r0 ^ 2) ^ 3 ≠ 0 := pow_ne_zero 3 (radialSq_pos r0 hx.1).ne'
  have hr04 : r0 ^ 4 ≠ 0 := pow_ne_zero 4 hr0.ne'
  have hnum : -(3 * r0 ^ 4) = -(2 * κ * q ^ 2 * r0 ^ 4) := by
    have hmul' := congrArg (fun t => t * (x 1 ^ 2 + r0 ^ 2) ^ 3) hfac
    have hl : -(3 * r0 ^ 4) / (x 1 ^ 2 + r0 ^ 2) ^ 3 * (x 1 ^ 2 + r0 ^ 2) ^ 3 =
        -(3 * r0 ^ 4) := div_mul_cancel₀ _ hu3
    have hr' : κ * (-(2 * q ^ 2 * r0 ^ 4) / (x 1 ^ 2 + r0 ^ 2) ^ 3) * (x 1 ^ 2 + r0 ^ 2) ^ 3 =
        -(2 * κ * q ^ 2 * r0 ^ 4) := by
      rw [mul_assoc, div_mul_cancel₀ _ hu3]; ring
    rw [hl, hr'] at hmul'
    exact hmul'
  have hmul : (2 * κ * q ^ 2 - 3) * r0 ^ 4 = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h1 | h2
  · exact hne (by linarith)
  · exact hr04 h2

theorem negative_control_wrong_charge_geometrized (r0 q : ℝ) (hr0 : 0 < r0)
    (hq : q ^ 2 ≠ 3 / 4) {x : Coord5} (hx : x ∈ exteriorChart5D) :
    einsteinMatrix5D (equalChargeMetric5D r0 hr0) x ≠
      (2 : ℝ) • maxwellStressEnergy (equalChargeMetric5D r0 hr0) (electricPotential5D q r0) x := by
  have hne : 2 * (2 : ℝ) * q ^ 2 ≠ 3 := fun h => hq (by linarith)
  exact (negative_control_wrong_charge r0 2 q hr0 hne hx).1

theorem flat_limit_r0_zero (q : ℝ) {x : Coord5} (hx : x ∈ exteriorChart5D) :
    IsMetricOn (isotropicHarmonicMetric5D 0) exteriorChart5D ∧
    IsLorentzianMetricAt5D (isotropicHarmonicMetric5D 0 x) ∧
    ricciMatrix (isotropicHarmonicMetric5D 0) x = 0 ∧
    scalarCurvature (isotropicHarmonicMetric5D 0) x = 0 ∧
    einsteinMatrix5D (isotropicHarmonicMetric5D 0) x = 0 ∧
    emFieldStrength (electricPotential5D q 0) x = 0 ∧
    maxwellStressEnergy (isotropicHarmonicMetric5D 0) (electricPotential5D q 0) x = 0 := by
  refine ⟨isotropicHarmonicMetric5D_isMetricOn 0,
    isotropicHarmonicMetric5D_lorentzian_aux 0 hx, ?_, ?_, ?_, ?_, ?_⟩
  · ext a b
    rw [ricci_iso_block_exact 0 hx.1 hx.2.1 hx.2.2 a b]
    simp
  · rw [scalarCurvature_iso_exact 0 hx.1 hx.2.1 hx.2.2]
    simp
  · ext a b
    rw [einstein_iso_block_exact 0 hx.1 hx.2.1 hx.2.2 a b]
    simp
  · ext a b
    rw [emFieldStrength_potential_aux q 0 hx.1 a b]
    simp
  · ext a b
    rw [maxwellStressEnergy_iso_exact q 0 hx.1 hx.2.1 hx.2.2 a b]
    simp

theorem equalCharge_flat_limit_tendsto (q : ℝ) {x : Coord5} (hx : x ∈ exteriorChart5D) :
    Tendsto (fun r0 : ℝ => isotropicHarmonicMetric5D r0 x) (𝓝 0)
      (𝓝 (isotropicHarmonicMetric5D 0 x)) ∧
    Tendsto (fun r0 : ℝ => einsteinMatrix5D (isotropicHarmonicMetric5D r0) x) (𝓝 0) (𝓝 0) ∧
    Tendsto (fun r0 : ℝ => emFieldStrength (electricPotential5D q r0) x) (𝓝 0) (𝓝 0) := by
  have hr : 0 < x 1 := hx.1
  have hr2 : x 1 ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  have hH_cont : ContinuousAt (fun r0 : ℝ => harmonicFn r0 (x 1)) 0 := by
    unfold harmonicFn
    fun_prop
  have hg_entry : ∀ a b : Fin 5,
      Tendsto (fun r0 : ℝ => isotropicHarmonicMetric5D r0 x a b) (𝓝 0)
        (𝓝 (isotropicHarmonicMetric5D 0 x a b)) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have hdiag : ∀ r0 : ℝ, isotropicHarmonicMetric5D r0 x a a =
          (![-(harmonicFn r0 (x 1) ^ 2)⁻¹, harmonicFn r0 (x 1),
            harmonicFn r0 (x 1) * x 1 ^ 2,
            harmonicFn r0 (x 1) * x 1 ^ 2 * Real.sin (x 2) ^ 2,
            harmonicFn r0 (x 1) * x 1 ^ 2 * Real.sin (x 2) ^ 2 * Real.sin (x 3) ^ 2] :
            Fin 5 → ℝ) a := fun r0 => by
        simp only [isotropicHarmonicMetric5D, Matrix.diagonal_apply_eq]
      simp_rw [hdiag]
      fin_cases a
      · exact (((hH_cont.pow 2).inv₀ (pow_ne_zero 2 (harmonicFn_pos 0 (x 1)).ne')).neg).tendsto
      · exact hH_cont.tendsto
      · exact (hH_cont.mul continuousAt_const).tendsto
      · exact ((hH_cont.mul continuousAt_const).mul continuousAt_const).tendsto
      · exact (((hH_cont.mul continuousAt_const).mul continuousAt_const).mul
          continuousAt_const).tendsto
    · have hzero : ∀ r0 : ℝ, isotropicHarmonicMetric5D r0 x a b = 0 := fun r0 => by
        simp only [isotropicHarmonicMetric5D, Matrix.diagonal_apply, hab, ite_false]
      simp_rw [hzero]
      exact tendsto_const_nhds
  have hg_lim : Tendsto (fun r0 : ℝ => isotropicHarmonicMetric5D r0 x) (𝓝 0)
      (𝓝 (isotropicHarmonicMetric5D 0 x)) :=
    tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => hg_entry a b
  have hu0 : x 1 ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by simp [hr2]
  have hu_cont : ContinuousAt (fun r0 : ℝ => x 1 ^ 2 + r0 ^ 2) 0 := by fun_prop
  have hG_lim : Tendsto (fun r0 : ℝ => einsteinMatrix5D (isotropicHarmonicMetric5D r0) x)
      (𝓝 0) (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
    have hfun : (fun r0 : ℝ => einsteinMatrix5D (isotropicHarmonicMetric5D r0) x a b) =
        fun r0 => (if a.val < 2 then -(3 * r0 ^ 4) / (x 1 ^ 2 + r0 ^ 2) ^ 3
          else 3 * r0 ^ 4 / (x 1 ^ 2 + r0 ^ 2) ^ 3) * isotropicHarmonicMetric5D r0 x a b :=
      funext fun r0 => einstein_iso_block_exact r0 hx.1 hx.2.1 hx.2.2 a b
    rw [hfun]
    have hcoef : Tendsto (fun r0 : ℝ =>
        if a.val < 2 then -(3 * r0 ^ 4) / (x 1 ^ 2 + r0 ^ 2) ^ 3
        else 3 * r0 ^ 4 / (x 1 ^ 2 + r0 ^ 2) ^ 3) (𝓝 0) (𝓝 0) := by
      split_ifs
      · have hc : ContinuousAt (fun r0 : ℝ => -(3 * r0 ^ 4) / (x 1 ^ 2 + r0 ^ 2) ^ 3) 0 :=
          ((continuousAt_const.mul (continuous_id.pow 4).continuousAt).neg).div
            (hu_cont.pow 3) (pow_ne_zero 3 hu0)
        simpa using hc.tendsto
      · have hc : ContinuousAt (fun r0 : ℝ => 3 * r0 ^ 4 / (x 1 ^ 2 + r0 ^ 2) ^ 3) 0 :=
          (continuousAt_const.mul (continuous_id.pow 4).continuousAt).div
            (hu_cont.pow 3) (pow_ne_zero 3 hu0)
        simpa using hc.tendsto
    simpa [zero_mul] using hcoef.mul (hg_entry a b)
  have hF_lim : Tendsto (fun r0 : ℝ => emFieldStrength (electricPotential5D q r0) x)
      (𝓝 0) (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
    have hfun : (fun r0 : ℝ => emFieldStrength (electricPotential5D q r0) x a b) =
        fun r0 =>
          if a = 0 ∧ b = 1 then -(2 * q * x 1 * r0 ^ 2 / (x 1 ^ 2 + r0 ^ 2) ^ 2)
          else if a = 1 ∧ b = 0 then 2 * q * x 1 * r0 ^ 2 / (x 1 ^ 2 + r0 ^ 2) ^ 2
          else 0 :=
      funext fun r0 => emFieldStrength_potential_aux q r0 hx.1 a b
    rw [hfun]
    split_ifs
    · have hc : ContinuousAt (fun r0 : ℝ =>
          -(2 * q * x 1 * r0 ^ 2 / (x 1 ^ 2 + r0 ^ 2) ^ 2)) 0 :=
        ((continuousAt_const.mul (continuous_id.pow 2).continuousAt).div
          (hu_cont.pow 2) (pow_ne_zero 2 hu0)).neg
      simpa using hc.tendsto
    · have hc : ContinuousAt (fun r0 : ℝ =>
          2 * q * x 1 * r0 ^ 2 / (x 1 ^ 2 + r0 ^ 2) ^ 2) 0 :=
        (continuousAt_const.mul (continuous_id.pow 2).continuousAt).div
          (hu_cont.pow 2) (pow_ne_zero 2 hu0)
      simpa using hc.tendsto
    · exact tendsto_const_nhds
  exact ⟨hg_lim, hG_lim, hF_lim⟩

theorem witness_parametric_exterior_point (r0 : ℝ) (hr0 : 0 < r0) :
    let x0 : Coord5 := ![0, 1, Real.pi / 2, Real.pi / 2, 0]
    let g : Coord5 → Matrix (Fin 5) (Fin 5) ℝ :=
      fun y => threeChargeMetric5D ⟨r0, r0, r0, hr0, hr0, hr0⟩ (y 1) (y 2) (y 3)
    let Aext := electricPotential5D (Real.sqrt 3 / 2) r0
    x0 ∈ exteriorChart5D ∧
    IsLorentzianMetricAt5D (g x0) ∧
    scalarCurvature g x0 = -(2 * r0 ^ 4) / (1 + r0 ^ 2) ^ 3 ∧
    einsteinMatrix5D g x0 0 0 = 3 * r0 ^ 4 / (1 + r0 ^ 2) ^ 5 ∧
    (∀ a b c : Fin 5, maxwellBianchi5D (emFieldStrength Aext) a b c x0 = 0) ∧
    (∀ b : Fin 5, covDivContravariant2 g (raise2 g (emFieldStrength Aext)) b x0 = 0) ∧
    einsteinMatrix5D g x0 = (2 : ℝ) • maxwellStressEnergy g Aext x0 ∧
    einsteinMatrix5D g x0 ≠ 0 ∧
    einsteinMatrix5D g x0 ≠
      (2 : ℝ) • maxwellStressEnergy g (electricPotential5D 1 r0) x0 := by
  intro x0 g Aext
  have hx0 : x0 ∈ exteriorChart5D := by
    refine ⟨by simp [x0], ?_, ?_⟩
    · simp [x0, Real.sin_pi_div_two]
    · simp [x0, Real.sin_pi_div_two]
  have hmain := threeChargeMetric5D_equalCharge_einstein_maxwell_geometrized r0 hr0 hx0
  have hcurv := equalChargeMetric5D_curvature_exact r0 hr0 hx0
  have hnv := negative_control_not_vacuum r0 hr0 hx0
  have hwc := negative_control_wrong_charge_geometrized r0 1 hr0 (by norm_num) hx0
  have hx1 : x0 1 = 1 := by simp [x0]
  have hR : scalarCurvature g x0 = -(2 * r0 ^ 4) / (1 + r0 ^ 2) ^ 3 := by
    change scalarCurvature (equalChargeMetric5D r0 hr0) x0 = _
    rw [hcurv.1, hx1]; ring
  have hG00 : einsteinMatrix5D g x0 0 0 = 3 * r0 ^ 4 / (1 + r0 ^ 2) ^ 5 := by
    change einsteinMatrix5D (equalChargeMetric5D r0 hr0) x0 0 0 = _
    rw [hcurv.2.2 0 0, equalChargeMetric5D_eq_isotropicHarmonicMetric5D r0 hr0,
      isotropicHarmonicMetric5D_diag_rational r0 hx0.1]
    simp only [Fin.val_zero, Nat.zero_lt_two, ite_true, Matrix.diagonal_apply_eq,
      Matrix.cons_val_zero, hx1]
    have hu : (1 : ℝ) + r0 ^ 2 ≠ 0 := by positivity
    field_simp [hu]
  exact ⟨hx0, hmain.2.1, hR, hG00, hmain.2.2.1, hmain.2.2.2.1,
    hmain.2.2.2.2.2.1, hnv.2.2.2.2.1, hwc⟩

theorem witness_concrete_unit_point :
    let x0 : Coord5 := ![0, 1, Real.pi / 2, Real.pi / 2, 0]
    let g := equalChargeMetric5D 1 zero_lt_one
    let qExt := Real.sqrt (3 / (16 * Real.pi * 1))
    x0 ∈ exteriorChart5D ∧
    (g x0).det = -4 ∧
    volDensity g x0 = 2 ∧
    scalarCurvature g x0 = -(1 / 4) ∧
    einsteinMatrix5D g x0 0 0 = 3 / 32 ∧
    einsteinMatrix5D g x0 =
      (8 * Real.pi * 1) • maxwellStressEnergy g (electricPotential5D qExt 1) x0 ∧
    horizonArea (equalChargeParams 1 zero_lt_one) = 2 * Real.pi ^ 2 := by
  intro x0 g qExt
  have hx0 : x0 ∈ exteriorChart5D := by
    refine ⟨by simp [x0], ?_, ?_⟩
    · simp [x0, Real.sin_pi_div_two]
    · simp [x0, Real.sin_pi_div_two]
  have hdet_eq : (g x0).det = -4 := by
    rw [(equalChargeMetric5D_det_inv_lorentzian 1 zero_lt_one hx0).1]
    simp only [x0, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons, Real.sin_pi_div_two]
    norm_num
  have hvol : volDensity g x0 = 2 := by
    unfold volDensity
    rw [hdet_eq, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hw := witness_parametric_exterior_point 1 zero_lt_one
  have hR : scalarCurvature g x0 = -(1 / 4) := by
    have h := hw.2.2.1
    change scalarCurvature g x0 = -(2 * (1 : ℝ) ^ 4) / (1 + 1 ^ 2) ^ 3 at h
    rw [h]; norm_num
  have hG00 : einsteinMatrix5D g x0 0 0 = 3 / 32 := by
    have h := hw.2.2.2.1
    change einsteinMatrix5D g x0 0 0 = 3 * (1 : ℝ) ^ 4 / (1 + 1 ^ 2) ^ 5 at h
    rw [h]; norm_num
  have hG5 := threeChargeMetric5D_equalCharge_einstein_maxwell_with_G5 1 1 zero_lt_one
    zero_lt_one hx0
  have harea : horizonArea (equalChargeParams 1 zero_lt_one) = 2 * Real.pi ^ 2 := by
    unfold horizonArea equalChargeParams
    rw [unitThreeSphereVolume_eq]
    ring
  exact ⟨hx0, hdet_eq, hvol, hR, hG00, hG5.2.2.2.2.2.1, harea⟩

assert_pure_kernel exteriorChart5D
assert_pure_kernel minkowskiDiag5D
assert_pure_kernel IsLorentzianMetricAt5D
assert_pure_kernel einsteinMatrix5D
assert_pure_kernel maxwellBianchi5D
assert_pure_kernel maxwellFluxDiv5D
assert_pure_kernel equalChargeParams
assert_pure_kernel equalChargeMetric5D
assert_pure_kernel isotropicHarmonicMetric5D
assert_pure_kernel isotropicHarmonicMetricInv5D
assert_pure_kernel electricPotential5D
assert_pure_kernel equalChargeMetric5D_eq_isotropicHarmonicMetric5D
assert_pure_kernel isotropicHarmonicMetric5D_isMetricOn
assert_pure_kernel equalChargeMetric5D_isMetricOn
assert_pure_kernel equalChargeMetric5D_det_inv_lorentzian
assert_pure_kernel equalChargeMetric5D_curvature_exact
assert_pure_kernel electricPotential5D_smooth
assert_pure_kernel electricPotential5D_emFieldStrength_eq
assert_pure_kernel equalCharge_maxwell_equations
assert_pure_kernel equalCharge_maxwell_stationary_and_conserved
assert_pure_kernel equalCharge_maxwellStressEnergy_and_trace
assert_pure_kernel equalCharge_einstein_maxwell_iff
assert_pure_kernel threeChargeMetric5D_equalCharge_einstein_maxwell_geometrized
assert_pure_kernel threeChargeMetric5D_equalCharge_einstein_maxwell_with_G5
assert_pure_kernel negative_control_not_vacuum
assert_pure_kernel negative_control_wrong_charge
assert_pure_kernel negative_control_wrong_charge_geometrized
assert_pure_kernel flat_limit_r0_zero
assert_pure_kernel equalCharge_flat_limit_tendsto
assert_pure_kernel witness_parametric_exterior_point
assert_pure_kernel witness_concrete_unit_point

assert_no_sorry equalChargeMetric5D_eq_isotropicHarmonicMetric5D
assert_no_sorry isotropicHarmonicMetric5D_isMetricOn
assert_no_sorry equalChargeMetric5D_isMetricOn
assert_no_sorry equalChargeMetric5D_det_inv_lorentzian
assert_no_sorry equalChargeMetric5D_curvature_exact
assert_no_sorry electricPotential5D_smooth
assert_no_sorry electricPotential5D_emFieldStrength_eq
assert_no_sorry equalCharge_maxwell_equations
assert_no_sorry equalCharge_maxwell_stationary_and_conserved
assert_no_sorry equalCharge_maxwellStressEnergy_and_trace
assert_no_sorry equalCharge_einstein_maxwell_iff
assert_no_sorry threeChargeMetric5D_equalCharge_einstein_maxwell_geometrized
assert_no_sorry threeChargeMetric5D_equalCharge_einstein_maxwell_with_G5
assert_no_sorry negative_control_not_vacuum
assert_no_sorry negative_control_wrong_charge
assert_no_sorry negative_control_wrong_charge_geometrized
assert_no_sorry flat_limit_r0_zero
assert_no_sorry equalCharge_flat_limit_tendsto
assert_no_sorry witness_parametric_exterior_point
assert_no_sorry witness_concrete_unit_point

assert_statement_coupled equalChargeMetric5D_eq_isotropicHarmonicMetric5D
  [equalChargeMetric5D, isotropicHarmonicMetric5D]
assert_statement_coupled isotropicHarmonicMetric5D_isMetricOn
  [IsMetricOn, isotropicHarmonicMetric5D, exteriorChart5D]
assert_statement_coupled equalChargeMetric5D_isMetricOn
  [IsMetricOn, equalChargeMetric5D, exteriorChart5D]
assert_statement_coupled equalChargeMetric5D_det_inv_lorentzian
  [equalChargeMetric5D, isotropicHarmonicMetricInv5D, IsLorentzianMetricAt5D, exteriorChart5D]
assert_statement_coupled equalChargeMetric5D_curvature_exact
  [equalChargeMetric5D, scalarCurvature, ricciMatrix, einsteinMatrix5D, exteriorChart5D]
assert_statement_coupled electricPotential5D_smooth
  [electricPotential5D, exteriorChart5D]
assert_statement_coupled electricPotential5D_emFieldStrength_eq
  [emFieldStrength, electricPotential5D]
assert_statement_coupled equalCharge_maxwell_equations
  [equalChargeMetric5D, electricPotential5D, emFieldStrength, maxwellBianchi5D,
   covDivContravariant2, raise2, maxwellFluxDiv5D, exteriorChart5D]
assert_statement_coupled equalCharge_maxwell_stationary_and_conserved
  [IsMatterStationary, maxwellAction, equalChargeMetric5D, electricPotential5D,
   divergence, maxwellStressEnergy, einsteinMatrix5D, exteriorChart5D]
assert_statement_coupled equalCharge_maxwellStressEnergy_and_trace
  [equalChargeMetric5D, electricPotential5D, maxwellInvariant, maxwellStressEnergy,
   raise, exteriorChart5D]
assert_statement_coupled equalCharge_einstein_maxwell_iff
  [equalChargeMetric5D, electricPotential5D, einsteinMatrix5D, maxwellStressEnergy,
   exteriorChart5D]
assert_statement_coupled threeChargeMetric5D_equalCharge_einstein_maxwell_geometrized
  [threeChargeMetric5D, FiveDimExtremalMetricParams.mk, IsMetricOn, IsLorentzianMetricAt5D,
   electricPotential5D, maxwellBianchi5D, emFieldStrength, covDivContravariant2, raise2,
   maxwellFluxDiv5D, einsteinMatrix5D, maxwellStressEnergy, exteriorChart5D]
assert_statement_coupled threeChargeMetric5D_equalCharge_einstein_maxwell_with_G5
  [threeChargeMetric5D, FiveDimExtremalMetricParams.mk, IsMetricOn, IsLorentzianMetricAt5D,
   electricPotential5D, maxwellBianchi5D, emFieldStrength, covDivContravariant2, raise2,
   maxwellFluxDiv5D, einsteinMatrix5D, maxwellStressEnergy, exteriorChart5D]
assert_statement_coupled negative_control_not_vacuum
  [equalChargeMetric5D, scalarCurvature, einsteinMatrix5D, maxwellStressEnergy,
   electricPotential5D, exteriorChart5D]
assert_statement_coupled negative_control_wrong_charge
  [equalChargeMetric5D, einsteinMatrix5D, maxwellStressEnergy, electricPotential5D,
   exteriorChart5D]
assert_statement_coupled negative_control_wrong_charge_geometrized
  [equalChargeMetric5D, einsteinMatrix5D, maxwellStressEnergy, electricPotential5D,
   exteriorChart5D]
assert_statement_coupled flat_limit_r0_zero
  [IsMetricOn, IsLorentzianMetricAt5D, isotropicHarmonicMetric5D, ricciMatrix,
   scalarCurvature, einsteinMatrix5D, emFieldStrength, maxwellStressEnergy,
   electricPotential5D, exteriorChart5D]
assert_statement_coupled equalCharge_flat_limit_tendsto
  [isotropicHarmonicMetric5D, einsteinMatrix5D, emFieldStrength, electricPotential5D,
   exteriorChart5D]
assert_statement_coupled witness_parametric_exterior_point
  [threeChargeMetric5D, FiveDimExtremalMetricParams.mk, exteriorChart5D, IsLorentzianMetricAt5D,
   scalarCurvature, einsteinMatrix5D, electricPotential5D, maxwellBianchi5D, emFieldStrength,
   covDivContravariant2, raise2, maxwellStressEnergy]
assert_statement_coupled witness_concrete_unit_point
  [equalChargeMetric5D, exteriorChart5D, volDensity, scalarCurvature, einsteinMatrix5D,
   maxwellStressEnergy, electricPotential5D, horizonArea, equalChargeParams]

end PhysProof.QuantumGravity.Extremal5DEinsteinMaxwell
