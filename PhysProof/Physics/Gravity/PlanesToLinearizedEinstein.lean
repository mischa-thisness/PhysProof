import PhysProof.Linter
import PhysProof.Physics.Gravity.LinearizedGravitationalWaves
import PhysProof.Physics.Gravity.EinsteinFromClausius
import PhysProof.Physics.Gravity.PlaneRadonInjectivity
import PhysProof.Physics.QFT.Axioms.HaagKastler
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Util.AssertNoSorry

/-! Planes to Linearized Einstein — Wedge-edge coverage, plane-to-point null recovery, linearized Bianchi, and linearized Einstein recovery from null vanishing, conservation, and decay; flat 4D linearized gravity only. -/

noncomputable section

open Set Filter Topology Matrix MeasureTheory
open PhysProof.CoordinateCurvature
open PhysProof.CurvedNullToTensor
open PhysProof.LinearizedGravitationalWaves
open PhysProof.EinsteinFromClausius
open scoped ContDiff

namespace PhysProof.PlanesToLinearizedEinstein

section WedgeEdgeGeometry

def stdNullVec : MinkowskiSpace := ![1, 1, 0, 0]

def stdEdgePlane : Set MinkowskiSpace := {x | x 0 = 0 ∧ x 1 = 0}

def stdEdgePlaneAt (s : ℝ) : Set MinkowskiSpace := {x | x 0 = s ∧ x 1 = s}

def stdEdgeParam (s : ℝ) (y : Fin 2 → ℝ) : MinkowskiSpace := ![s, s, y 0, y 1]

def nullHyperplane (p k : MinkowskiSpace) : Set MinkowskiSpace :=
  {x | lorentzInner k (x - p) = 0}

def poincareNullDir (g : PoincareCover) : MinkowskiSpace :=
  lorentzAction (sl2c_to_lorentz g.2) stdNullVec

def poincareEdgeParam (g : PoincareCover) (s : ℝ) (y : Fin 2 → ℝ) : MinkowskiSpace :=
  lorentzAction (sl2c_to_lorentz g.2) (stdEdgeParam s y) + g.1

def nullRotSL2C (b : Fin 2 → ℝ) : SL2C :=
  let z : ℂ := ((b 1 / 2 : ℝ) : ℂ) + ((b 0 / 2 : ℝ) : ℂ) * Complex.I
  ⟨!![1 + z, -z; z, 1 - z], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring⟩

theorem minkowskiMat_four_eq_minkowskiMetric :
    minkowskiMat (d := 4) = minkowskiMetric := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [minkowskiMat, minkowskiDiag, minkowskiMetric]

theorem quad_minkowskiMat_eq_lorentzInner (u v : MinkowskiSpace) :
    quad (minkowskiMat (d := 4)) u v = lorentzInner u v := by
  rw [quad, lorentzInner, minkowskiMat_four_eq_minkowskiMetric]
  simp only [dotProduct, Matrix.mulVec, minkowskiMetric, Matrix.diagonal_apply, Fin.sum_univ_four]
  simp only [Fin.isValue, ite_true, ite_false, zero_mul, add_zero, zero_add, Fin.reduceEq]
  ring

private theorem lorentzInner_expand (u v : MinkowskiSpace) :
    lorentzInner u v = -(u 0 * v 0) + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  rw [lorentzInner]
  simp only [dotProduct, Matrix.mulVec, minkowskiMetric, Matrix.diagonal_apply, Fin.sum_univ_four]
  simp only [Fin.isValue, ite_true, ite_false, zero_mul, add_zero, zero_add, Fin.reduceEq]
  ring

private theorem lorentzAction_preserves_lorentzInner (Λ : RestrictedLorentzGroup)
    (u v : MinkowskiSpace) :
    lorentzInner (lorentzAction Λ u) (lorentzAction Λ v) = lorentzInner u v := by
  rw [← quad_minkowskiMat_eq_lorentzInner, ← quad_minkowskiMat_eq_lorentzInner,
    quad, quad, minkowskiMat_four_eq_minkowskiMetric, lorentzAction, lorentzAction]
  calc (Λ.val *ᵥ u) ⬝ᵥ (minkowskiMetric *ᵥ (Λ.val *ᵥ v))
      = u ⬝ᵥ (Λ.valᵀ *ᵥ (minkowskiMetric *ᵥ (Λ.val *ᵥ v))) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    _ = u ⬝ᵥ ((Λ.valᵀ * minkowskiMetric * Λ.val) *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = u ⬝ᵥ (minkowskiMetric *ᵥ v) := by rw [Λ.prop.1]

private theorem lorentzAction_add (Λ : RestrictedLorentzGroup) (u v : MinkowskiSpace) :
    lorentzAction Λ (u + v) = lorentzAction Λ u + lorentzAction Λ v :=
  Matrix.mulVec_add Λ.val u v

private theorem lorentzAction_sub (Λ : RestrictedLorentzGroup) (u v : MinkowskiSpace) :
    lorentzAction Λ (u - v) = lorentzAction Λ u - lorentzAction Λ v :=
  Matrix.mulVec_sub Λ.val u v

private theorem lorentzAction_smul (Λ : RestrictedLorentzGroup) (r : ℝ) (u : MinkowskiSpace) :
    lorentzAction Λ (r • u) = r • lorentzAction Λ u :=
  Matrix.mulVec_smul Λ.val r u

private theorem lorentzAction_mul (Λ₁ Λ₂ : RestrictedLorentzGroup) (u : MinkowskiSpace) :
    lorentzAction (Λ₁ * Λ₂) u = lorentzAction Λ₁ (lorentzAction Λ₂ u) := by
  change (Λ₁.val * Λ₂.val) *ᵥ u = Λ₁.val *ᵥ (Λ₂.val *ᵥ u)
  exact (Matrix.mulVec_mulVec u Λ₁.val Λ₂.val).symm

private theorem lorentzAction_one (u : MinkowskiSpace) :
    lorentzAction (1 : RestrictedLorentzGroup) u = u := by
  change (1 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ u = u
  exact Matrix.one_mulVec u

private theorem lorentzAction_inv_apply (Λ : RestrictedLorentzGroup) (u : MinkowskiSpace) :
    lorentzAction Λ⁻¹ (lorentzAction Λ u) = u := by
  rw [← lorentzAction_mul, inv_mul_cancel, lorentzAction_one]

private theorem lorentzAction_apply_inv (Λ : RestrictedLorentzGroup) (u : MinkowskiSpace) :
    lorentzAction Λ (lorentzAction Λ⁻¹ u) = u := by
  rw [← lorentzAction_mul, mul_inv_cancel, lorentzAction_one]

private def lorentzLinearEquiv (Λ : RestrictedLorentzGroup) :
    MinkowskiSpace ≃ₗ[ℝ] MinkowskiSpace where
  toFun := lorentzAction Λ
  invFun := lorentzAction Λ⁻¹
  map_add' := lorentzAction_add Λ
  map_smul' := lorentzAction_smul Λ
  left_inv := lorentzAction_inv_apply Λ
  right_inv := lorentzAction_apply_inv Λ

private theorem toHermitian2_add_aux (x y : MinkowskiSpace) :
    toHermitian2 (x + y) = toHermitian2 x + toHermitian2 y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toHermitian2, Matrix.of_apply, Complex.ofReal_add, add_mul] <;> ring

private theorem toHermitian2_smul_aux (c : ℝ) (x : MinkowskiSpace) :
    toHermitian2 (c • x) = (c : ℂ) • toHermitian2 x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toHermitian2, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_mul] <;> ring

private theorem fromHermitian2_add_aux (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    fromHermitian2 (X + Y) = fromHermitian2 X + fromHermitian2 Y := by
  ext i
  fin_cases i <;> simp [fromHermitian2, Pi.add_apply, Complex.add_re, Complex.add_im] <;> ring

private theorem fromHermitian2_smul_aux (c : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    fromHermitian2 ((c : ℂ) • X) = c • fromHermitian2 X := by
  ext i
  fin_cases i <;>
    simp [fromHermitian2, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring

private theorem sl2c_lorentzAction_eq (A : SL2C) (x : MinkowskiSpace) :
    lorentzAction (sl2c_to_lorentz A) x = fromHermitian2 (sl2cAct A (toHermitian2 x)) := by
  let e : Fin 4 → MinkowskiSpace := fun ν j => if j = ν then 1 else 0
  have hx : x = x 0 • e 0 + x 1 • e 1 + x 2 • e 2 + x 3 • e 3 := by
    ext j
    fin_cases j <;> simp [e]
  have hact_add : ∀ X Y, sl2cAct A (X + Y) = sl2cAct A X + sl2cAct A Y := fun X Y => by
    simp [sl2cAct, Matrix.mul_add, Matrix.add_mul]
  have hact_smul : ∀ (c : ℂ) X, sl2cAct A (c • X) = c • sl2cAct A X := fun c X => by
    simp [sl2cAct]
  ext μ
  change ((sl2cToLorentzMatrix A) *ᵥ x) μ = _
  simp only [Matrix.mulVec, dotProduct, sl2cToLorentzMatrix, Matrix.of_apply, Fin.sum_univ_four]
  conv_rhs => rw [hx]
  rw [toHermitian2_add_aux, toHermitian2_add_aux, toHermitian2_add_aux,
    toHermitian2_smul_aux, toHermitian2_smul_aux, toHermitian2_smul_aux, toHermitian2_smul_aux,
    hact_add, hact_add, hact_add, hact_smul, hact_smul, hact_smul, hact_smul,
    fromHermitian2_add_aux, fromHermitian2_add_aux, fromHermitian2_add_aux,
    fromHermitian2_smul_aux, fromHermitian2_smul_aux, fromHermitian2_smul_aux,
    fromHermitian2_smul_aux]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e]
  ring

theorem stdEdgePlane_eq_inter_closedWedges :
    stdEdgePlane = closedRightWedge 0 ∩ closedLeftWedge 0 := by
  ext x
  simp only [stdEdgePlane, closedRightWedge, closedLeftWedge, mem_inter_iff, mem_ofPred_eq,
    sub_zero, zero_sub]
  constructor
  · rintro ⟨h0, h1⟩
    simp [h0, h1]
  · rintro ⟨hr, hl⟩
    have h1 : x 1 = 0 := by linarith [abs_nonneg (x 0)]
    have h0 : |x 0| = 0 := le_antisymm (by linarith) (abs_nonneg (x 0))
    exact ⟨abs_eq_zero.mp h0, h1⟩

theorem stdEdgePlaneAt_eq_range (s : ℝ) :
    stdEdgePlaneAt s = Set.range (stdEdgeParam s) := by
  ext x
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨![x 2, x 3], ?_⟩
    ext i
    fin_cases i <;> simp [stdEdgeParam, h0, h1]
  · rintro ⟨y, rfl⟩
    simp [stdEdgePlaneAt, stdEdgeParam]

theorem stdEdgePlaneAt_eq_poincareAct (s : ℝ) :
    stdEdgePlaneAt s = poincareActOnRegion (s • stdNullVec, (1 : SL2C)) stdEdgePlane := by
  ext x
  simp only [stdEdgePlaneAt, poincareActOnRegion, stdEdgePlane, mem_image, mem_ofPred_eq,
    map_one, lorentzAction_one]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨![0, 0, x 2, x 3], ⟨rfl, rfl⟩, ?_⟩
    ext i
    fin_cases i <;> simp [stdNullVec, h0, h1]
  · rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩
    simp [stdNullVec, hy0, hy1]

theorem poincareActOnRegion_stdEdgePlaneAt_eq_range (g : PoincareCover) (s : ℝ) :
    poincareActOnRegion g (stdEdgePlaneAt s) = Set.range (poincareEdgeParam g s) := by
  rcases g with ⟨a, A⟩
  rw [stdEdgePlaneAt_eq_range, poincareActOnRegion, ← Set.range_comp]
  rfl

private theorem stdEdgeParam_eq_zero_add_smul (s : ℝ) (y : Fin 2 → ℝ) :
    stdEdgeParam s y = stdEdgeParam 0 y + s • stdNullVec := by
  ext i
  fin_cases i <;> simp [stdEdgeParam, stdNullVec]

theorem poincareEdgeParam_shift_eq (g : PoincareCover) (s : ℝ) (y : Fin 2 → ℝ) :
    poincareEdgeParam g s y = poincareEdgeParam (g.1 + s • poincareNullDir g, g.2) 0 y ∧
      poincareNullDir (g.1 + s • poincareNullDir g, g.2) = poincareNullDir g := by
  refine ⟨?_, rfl⟩
  simp only [poincareEdgeParam, poincareNullDir]
  rw [stdEdgeParam_eq_zero_add_smul s y, lorentzAction_add, lorentzAction_smul]
  abel

private theorem sl2cAct_stdNullVec (A : SL2C) :
    let v0 : ℂ := A.val 0 0 + A.val 0 1
    let v1 : ℂ := A.val 1 0 + A.val 1 1
    sl2cAct A (toHermitian2 stdNullVec) =
      !![v0 * star v0, v0 * star v1;
         v1 * star v0, v1 * star v1] := by
  intro v0 v1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2cAct, toHermitian2, stdNullVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, v0, v1] <;> ring

theorem nullRotSL2C_fixes_stdNullVec (b : Fin 2 → ℝ) :
    lorentzAction (sl2c_to_lorentz (nullRotSL2C b)) stdNullVec = stdNullVec := by
  rw [sl2c_lorentzAction_eq, sl2cAct_stdNullVec]
  have hv0 : (nullRotSL2C b).val 0 0 + (nullRotSL2C b).val 0 1 = 1 := by
    simp [nullRotSL2C]; ring
  have hv1 : (nullRotSL2C b).val 1 0 + (nullRotSL2C b).val 1 1 = 1 := by
    simp [nullRotSL2C]
  rw [hv0, hv1]
  ext i
  fin_cases i <;> simp [fromHermitian2, stdNullVec] <;> norm_num

private theorem sl2cAct_nullRot_e2 (z : ℂ) :
    !![1 + z, -z; z, 1 - z] * !![(0 : ℂ), -Complex.I; Complex.I, 0] *
      (!![1 + z, -z; z, 1 - z])ᴴ =
      !![((2 * z.im : ℝ) : ℂ), ((2 * z.im : ℝ) : ℂ) - Complex.I;
         ((2 * z.im : ℝ) : ℂ) + Complex.I, ((2 * z.im : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.zero_eta, Fin.mk_one,
        show (Star.star : ℂ → ℂ) = starRingEnd ℂ from Complex.star_def];
      apply Complex.ext <;>
        simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> ring)

private theorem nullRotSL2C_e2 (b : Fin 2 → ℝ) :
    lorentzAction (sl2c_to_lorentz (nullRotSL2C b)) (Pi.single 2 1) =
      ![b 0, b 0, 1, 0] := by
  rw [sl2c_lorentzAction_eq]
  have hH : toHermitian2 (Pi.single 2 (1 : ℝ)) = !![(0 : ℂ), -Complex.I; Complex.I, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toHermitian2]
  rw [hH]
  set z : ℂ := ((b 1 / 2 : ℝ) : ℂ) + ((b 0 / 2 : ℝ) : ℂ) * Complex.I
  have h2im : 2 * z.im = b 0 := by
    have : z.im = b 0 / 2 := by simp [z]
    linarith
  have hact : sl2cAct (nullRotSL2C b) !![(0 : ℂ), -Complex.I; Complex.I, 0] =
      !![(b 0 : ℂ), (b 0 : ℂ) - Complex.I; (b 0 : ℂ) + Complex.I, (b 0 : ℂ)] := by
    change !![1 + z, -z; z, 1 - z] * !![(0 : ℂ), -Complex.I; Complex.I, 0] *
      (!![1 + z, -z; z, 1 - z])ᴴ = _
    rw [sl2cAct_nullRot_e2 z, h2im]
  rw [hact]
  ext i
  fin_cases i <;> simp [fromHermitian2]

private theorem sl2cAct_nullRot_e3 (z : ℂ) :
    !![1 + z, -z; z, 1 - z] * !![(1 : ℂ), 0; 0, -1] *
      (!![1 + z, -z; z, 1 - z])ᴴ =
      !![(1 : ℂ) + ((2 * z.re : ℝ) : ℂ), ((2 * z.re : ℝ) : ℂ);
         ((2 * z.re : ℝ) : ℂ), -1 + ((2 * z.re : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.zero_eta, Fin.mk_one,
        show (Star.star : ℂ → ℂ) = starRingEnd ℂ from Complex.star_def];
      apply Complex.ext <;>
        simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> ring)

private theorem nullRotSL2C_e3 (b : Fin 2 → ℝ) :
    lorentzAction (sl2c_to_lorentz (nullRotSL2C b)) (Pi.single 3 1) =
      ![b 1, b 1, 0, 1] := by
  rw [sl2c_lorentzAction_eq]
  have hH : toHermitian2 (Pi.single 3 (1 : ℝ)) = !![(1 : ℂ), 0; 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toHermitian2]
  rw [hH]
  set z : ℂ := ((b 1 / 2 : ℝ) : ℂ) + ((b 0 / 2 : ℝ) : ℂ) * Complex.I
  have h2re : 2 * z.re = b 1 := by
    have : z.re = b 1 / 2 := by simp [z]
    linarith
  have hact : sl2cAct (nullRotSL2C b) !![(1 : ℂ), 0; 0, -1] =
      !![(1 : ℂ) + (b 1 : ℂ), (b 1 : ℂ); (b 1 : ℂ), -1 + (b 1 : ℂ)] := by
    change !![1 + z, -z; z, 1 - z] * !![(1 : ℂ), 0; 0, -1] *
      (!![1 + z, -z; z, 1 - z])ᴴ = _
    rw [sl2cAct_nullRot_e3 z, h2re]
  rw [hact]
  ext i
  fin_cases i <;> simp [fromHermitian2] <;> ring

theorem nullRotSL2C_stdEdgeParam (b : Fin 2 → ℝ) (s : ℝ) (y : Fin 2 → ℝ) :
    lorentzAction (sl2c_to_lorentz (nullRotSL2C b)) (stdEdgeParam s y) =
      stdEdgeParam (s + b ⬝ᵥ y) y := by
  have hdecomp : stdEdgeParam s y =
      s • stdNullVec + y 0 • Pi.single 2 (1 : ℝ) + y 1 • Pi.single 3 (1 : ℝ) := by
    ext i
    fin_cases i
    · change s = s * 1 + y 0 * (Pi.single 2 (1 : ℝ) : MinkowskiSpace) 0 +
        y 1 * (Pi.single 3 (1 : ℝ) : MinkowskiSpace) 0
      simp
    · change s = s * 1 + y 0 * (Pi.single 2 (1 : ℝ) : MinkowskiSpace) 1 +
        y 1 * (Pi.single 3 (1 : ℝ) : MinkowskiSpace) 1
      simp
    · change y 0 = s * 0 + y 0 * (Pi.single 2 (1 : ℝ) : MinkowskiSpace) 2 +
        y 1 * (Pi.single 3 (1 : ℝ) : MinkowskiSpace) 2
      simp
    · change y 1 = s * 0 + y 0 * (Pi.single 2 (1 : ℝ) : MinkowskiSpace) 3 +
        y 1 * (Pi.single 3 (1 : ℝ) : MinkowskiSpace) 3
      simp
  rw [hdecomp, lorentzAction_add, lorentzAction_add, lorentzAction_smul, lorentzAction_smul,
    lorentzAction_smul, nullRotSL2C_fixes_stdNullVec, nullRotSL2C_e2, nullRotSL2C_e3]
  ext i
  fin_cases i <;> simp [stdEdgeParam, stdNullVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem poincareEdgeParam_nullRot_eq (p : MinkowskiSpace) (A : SL2C) (a₀ : ℝ)
    (b : Fin 2 → ℝ) (s : ℝ) (y : Fin 2 → ℝ) :
    let k := lorentzAction (sl2c_to_lorentz A) stdNullVec
    let g : PoincareCover := (p + a₀ • k, A * nullRotSL2C b)
    poincareNullDir g = k ∧
      poincareEdgeParam g s y = poincareEdgeParam (p, A) (a₀ + s + b ⬝ᵥ y) y := by
  intro k g
  have hk : poincareNullDir g = k := by
    simp only [poincareNullDir, g, map_mul, lorentzAction_mul, nullRotSL2C_fixes_stdNullVec, k]
  refine ⟨hk, ?_⟩
  simp only [poincareEdgeParam, g, map_mul, lorentzAction_mul, nullRotSL2C_stdEdgeParam]
  have hshift : stdEdgeParam (a₀ + s + b ⬝ᵥ y) y =
      stdEdgeParam (s + b ⬝ᵥ y) y + a₀ • stdNullVec := by
    ext i
    fin_cases i <;> simp [stdEdgeParam, stdNullVec] <;> ring
  rw [hshift, lorentzAction_add, lorentzAction_smul]
  change lorentzAction (sl2c_to_lorentz A) (stdEdgeParam (s + b ⬝ᵥ y) y) + (p + a₀ • k) =
    lorentzAction (sl2c_to_lorentz A) (stdEdgeParam (s + b ⬝ᵥ y) y) + a₀ • k + p
  abel

theorem poincareEdgeParam_tangent_orthonormal (g : PoincareCover) :
    let Λ := sl2c_to_lorentz g.2
    let k := poincareNullDir g
    let e₂ := lorentzAction Λ (Pi.single 2 1)
    let e₃ := lorentzAction Λ (Pi.single 3 1)
    lorentzInner k k = 0 ∧ 0 < k 0 ∧
      lorentzInner e₂ e₂ = 1 ∧ lorentzInner e₃ e₃ = 1 ∧ lorentzInner e₂ e₃ = 0 ∧
      lorentzInner k e₂ = 0 ∧ lorentzInner k e₃ = 0 := by
  intro Λ k e₂ e₃
  have hk0 : 0 < k 0 := by
    have hact := congrFun (sl2c_lorentzAction_eq g.2 stdNullVec) 0
    rw [sl2cAct_stdNullVec] at hact
    set v0 : ℂ := g.2.val 0 0 + g.2.val 0 1
    set v1 : ℂ := g.2.val 1 0 + g.2.val 1 1
    have hval : k 0 = (Complex.normSq v0 + Complex.normSq v1) / 2 := by
      change (lorentzAction (sl2c_to_lorentz g.2) stdNullVec) 0 = _
      rw [hact]
      simp only [fromHermitian2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        show (Star.star : ℂ → ℂ) = starRingEnd ℂ from Complex.star_def,
        Complex.mul_conj, Complex.ofReal_re]
      ring
    rw [hval]
    have hne : v0 ≠ 0 ∨ v1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      have hdet : g.2.val.det = 1 := g.2.prop
      rw [Matrix.det_fin_two] at hdet
      have h0 : g.2.val 0 0 = -g.2.val 0 1 := eq_neg_of_add_eq_zero_left hboth.1
      have h1 : g.2.val 1 0 = -g.2.val 1 1 := eq_neg_of_add_eq_zero_left hboth.2
      rw [h0, h1] at hdet
      have hz : (0 : ℂ) = 1 := by linear_combination hdet
      exact zero_ne_one hz
    rcases hne with h0 | h1
    · have hp : 0 < Complex.normSq v0 := Complex.normSq_pos.mpr h0
      linarith [Complex.normSq_nonneg v1]
    · have hp : 0 < Complex.normSq v1 := Complex.normSq_pos.mpr h1
      linarith [Complex.normSq_nonneg v0]
  refine ⟨?_, hk0, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [k, poincareNullDir]
    rw [lorentzAction_preserves_lorentzInner]
    simp [lorentzInner_expand, stdNullVec]
  · dsimp only [e₂]
    rw [lorentzAction_preserves_lorentzInner]
    simp [lorentzInner_expand]
  · dsimp only [e₃]
    rw [lorentzAction_preserves_lorentzInner]
    simp [lorentzInner_expand]
  · dsimp only [e₂, e₃]
    rw [lorentzAction_preserves_lorentzInner]
    simp [lorentzInner_expand]
  · dsimp only [k, e₂, poincareNullDir, Λ]
    rw [lorentzAction_preserves_lorentzInner]
    simp [lorentzInner_expand, stdNullVec]
  · dsimp only [k, e₃, poincareNullDir, Λ]
    rw [lorentzAction_preserves_lorentzInner]
    simp [lorentzInner_expand, stdNullVec]

private theorem exists_sl2c_of_spinor (v0 v1 : ℂ) {r : ℝ} (hr : 0 < r)
    (hnorm : Complex.normSq v0 + Complex.normSq v1 = r) :
    ∃ A : SL2C, A.val 0 0 + A.val 0 1 = v0 ∧ A.val 1 0 + A.val 1 1 = v1 := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let B : Matrix (Fin 2) (Fin 2) ℂ :=
    !![v0, -(starRingEnd ℂ v1) / (r : ℂ);
       v1, (starRingEnd ℂ v0) / (r : ℂ)]
  let C : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(1 / 2 : ℂ), (1 / 2 : ℂ); (-1 : ℂ), (1 : ℂ)]
  have hdetB : B.det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [B, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hmul : v0 * (starRingEnd ℂ v0 / (r : ℂ)) - -(starRingEnd ℂ v1) / (r : ℂ) * v1 =
        (v0 * starRingEnd ℂ v0 + v1 * starRingEnd ℂ v1) / (r : ℂ) := by ring
    rw [hmul, Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, hnorm, div_self hrC]
  have hdetC : C.det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [C, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  refine ⟨⟨B * C, by rw [Matrix.det_mul, hdetB, hdetC, mul_one]⟩, ?_, ?_⟩ <;>
    simp [B, C, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem exists_sl2c_maps_stdNullVec (k : MinkowskiSpace)
    (hnull : lorentzInner k k = 0) (hfut : 0 < k 0) :
    ∃ A : SL2C, lorentzAction (sl2c_to_lorentz A) stdNullVec = k := by
  have hsq : k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 = k 0 ^ 2 := by
    rw [lorentzInner_expand] at hnull
    nlinarith
  have h2k : 0 < 2 * k 0 := by linarith
  by_cases hpos : 0 < k 0 + k 3
  · set s := Real.sqrt (k 0 + k 3)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hs_sq : s ^ 2 = k 0 + k 3 := Real.sq_sqrt hpos.le
    let v0 : ℂ := (s : ℂ)
    let v1 : ℂ := ((k 1 : ℂ) + (k 2 : ℂ) * Complex.I) / (s : ℂ)
    have hn1 : Complex.normSq v1 = k 0 - k 3 := by
      simp only [v1, map_div₀, Complex.normSq_ofReal]
      have hnum : Complex.normSq ((k 1 : ℂ) + (k 2 : ℂ) * Complex.I) = k 1 ^ 2 + k 2 ^ 2 := by
        simp [Complex.normSq_apply, sq]
      rw [hnum, ← sq, hs_sq]
      have h12 : k 1 ^ 2 + k 2 ^ 2 = (k 0 - k 3) * (k 0 + k 3) := by nlinarith
      rw [h12, mul_div_cancel_right₀ _ hpos.ne']
    have hnorm : Complex.normSq v0 + Complex.normSq v1 = 2 * k 0 := by
      have hn0 : Complex.normSq v0 = k 0 + k 3 := by
        rw [show Complex.normSq v0 = s ^ 2 by simp [v0, Complex.normSq_ofReal, sq], hs_sq]
      linarith
    obtain ⟨A, hA0, hA1⟩ := exists_sl2c_of_spinor v0 v1 h2k hnorm
    refine ⟨A, ?_⟩
    rw [sl2c_lorentzAction_eq, sl2cAct_stdNullVec, hA0, hA1]
    have hH : !![v0 * star v0, v0 * star v1; v1 * star v0, v1 * star v1] = toHermitian2 k := by
      have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_ne
      ext i j
      fin_cases i <;> fin_cases j
      · change v0 * star v0 = (k 0 : ℂ) + (k 3 : ℂ)
        simp only [v0, show (Star.star : ℂ → ℂ) = starRingEnd ℂ from Complex.star_def,
          Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, ← sq, hs_sq, Complex.ofReal_add]
      · change v0 * star v1 = (k 1 : ℂ) - (k 2 : ℂ) * Complex.I
        simp only [v0, v1, show (Star.star : ℂ → ℂ) = starRingEnd ℂ from Complex.star_def,
          map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
        rw [mul_div_cancel₀ _ hsC]
        ring
      · change v1 * star v0 = (k 1 : ℂ) + (k 2 : ℂ) * Complex.I
        simp only [v0, v1, show (Star.star : ℂ → ℂ) = starRingEnd ℂ from Complex.star_def,
          Complex.conj_ofReal]
        rw [div_mul_cancel₀ _ hsC]
      · change v1 * star v1 = (k 0 : ℂ) - (k 3 : ℂ)
        rw [show (Star.star : ℂ → ℂ) = starRingEnd ℂ from Complex.star_def,
          Complex.mul_conj, hn1, Complex.ofReal_sub]
    rw [hH, fromHermitian2_toHermitian2]
  · push Not at hpos
    have hk3 : k 3 = -k 0 := by nlinarith [sq_nonneg (k 1), sq_nonneg (k 2)]
    have hk1 : k 1 = 0 := by nlinarith [sq_nonneg (k 1), sq_nonneg (k 2), hk3]
    have hk2 : k 2 = 0 := by nlinarith [sq_nonneg (k 1), sq_nonneg (k 2), hk3]
    set s := Real.sqrt (2 * k 0)
    have hs_sq : s ^ 2 = 2 * k 0 := Real.sq_sqrt h2k.le
    let v0 : ℂ := 0
    let v1 : ℂ := (s : ℂ)
    have hnorm : Complex.normSq v0 + Complex.normSq v1 = 2 * k 0 := by
      simp [v0, v1, Complex.normSq_ofReal, ← sq, hs_sq]
    obtain ⟨A, hA0, hA1⟩ := exists_sl2c_of_spinor v0 v1 h2k hnorm
    refine ⟨A, ?_⟩
    rw [sl2c_lorentzAction_eq, sl2cAct_stdNullVec, hA0, hA1]
    have hH : !![v0 * star v0, v0 * star v1; v1 * star v0, v1 * star v1] = toHermitian2 k := by
      ext i j
      fin_cases i <;> fin_cases j
      · change v0 * star v0 = (k 0 : ℂ) + (k 3 : ℂ)
        simp [v0, hk3]
      · change v0 * star v1 = (k 1 : ℂ) - (k 2 : ℂ) * Complex.I
        simp [v0, hk1, hk2]
      · change v1 * star v0 = (k 1 : ℂ) + (k 2 : ℂ) * Complex.I
        simp [v0, hk1, hk2]
      · change v1 * star v1 = (k 0 : ℂ) - (k 3 : ℂ)
        simp only [v1, show (Star.star : ℂ → ℂ) = starRingEnd ℂ from Complex.star_def,
          Complex.conj_ofReal, hk3]
        rw [← Complex.ofReal_mul, ← sq, hs_sq]
        push_cast
        ring
    rw [hH, fromHermitian2_toHermitian2]

private theorem stdNullVec_orth_iff (v : MinkowskiSpace) :
    lorentzInner stdNullVec v = 0 ↔ v 0 = v 1 := by
  rw [lorentzInner_expand]
  simp only [stdNullVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  constructor <;> intro h <;> linarith

private theorem stdNullVec_orth_inner_eq (v : MinkowskiSpace) (hv : lorentzInner stdNullVec v = 0) :
    lorentzInner v v = v 2 ^ 2 + v 3 ^ 2 := by
  have h01 : v 0 = v 1 := (stdNullVec_orth_iff v).mp hv
  rw [lorentzInner_expand, h01]
  ring

theorem spacelike_iff_not_mem_null_in_nullHyperplane (k : MinkowskiSpace)
    (hnull : lorentzInner k k = 0) (hfut : 0 < k 0)
    (W : Submodule ℝ MinkowskiSpace) (hW_orth : ∀ w ∈ W, lorentzInner k w = 0) :
    (∀ w ∈ W, w ≠ 0 → 0 < lorentzInner w w) ↔ k ∉ W := by
  constructor
  · intro hsp hkW
    have hkne : k ≠ 0 := fun h => by rw [h] at hfut; exact lt_irrefl 0 hfut
    have hpos := hsp k hkW hkne
    linarith
  · intro hkW w hw hne
    obtain ⟨A, hA⟩ := exists_sl2c_maps_stdNullVec k hnull hfut
    let Λ := sl2c_to_lorentz A
    let v := lorentzAction Λ⁻¹ w
    have hv_orth : lorentzInner stdNullVec v = 0 := by
      have h1 : lorentzInner (lorentzAction Λ stdNullVec) (lorentzAction Λ v) =
          lorentzInner stdNullVec v := lorentzAction_preserves_lorentzInner Λ stdNullVec v
      rw [← h1, hA, lorentzAction_apply_inv]
      exact hW_orth w hw
    have hv_inner : lorentzInner w w = v 2 ^ 2 + v 3 ^ 2 := by
      have h1 : lorentzInner v v = lorentzInner w w := by
        simpa only [v, lorentzAction_apply_inv] using
          lorentzAction_preserves_lorentzInner Λ⁻¹ w w
      rw [← h1, stdNullVec_orth_inner_eq v hv_orth]
    rw [hv_inner]
    by_contra hle
    push Not at hle
    have hv2 : v 2 = 0 := by nlinarith [sq_nonneg (v 2), sq_nonneg (v 3)]
    have hv3 : v 3 = 0 := by nlinarith [sq_nonneg (v 2), sq_nonneg (v 3)]
    have hv01 : v 0 = v 1 := (stdNullVec_orth_iff v).mp hv_orth
    have hv_eq : v = v 0 • stdNullVec := by
      ext i
      fin_cases i <;> simp [stdNullVec, hv01, hv2, hv3]
    have hw_eq : w = v 0 • k := by
      calc w = lorentzAction Λ v := (lorentzAction_apply_inv Λ w).symm
        _ = lorentzAction Λ (v 0 • stdNullVec) := congrArg (lorentzAction Λ) hv_eq
        _ = v 0 • k := by rw [lorentzAction_smul, hA]
    have hv0_ne : v 0 ≠ 0 := by
      intro hz
      rw [hz, zero_smul] at hw_eq
      exact hne hw_eq
    have hk_in : k ∈ W := by
      have hsmul := W.smul_mem (v 0)⁻¹ hw
      rw [hw_eq, smul_smul, inv_mul_cancel₀ hv0_ne, one_smul] at hsmul
      exact hsmul
    exact hkW hk_in

theorem exists_poincare_wedge_of_spacelike_plane_in_nullHyperplane
    (p k q : MinkowskiSpace) (hnull : lorentzInner k k = 0) (hfut : 0 < k 0)
    (hq : q ∈ nullHyperplane p k)
    (W : Submodule ℝ MinkowskiSpace) (hdim : Module.finrank ℝ W = 2)
    (hW_orth : ∀ w ∈ W, lorentzInner k w = 0)
    (hW_space : ∀ w ∈ W, w ≠ 0 → 0 < lorentzInner w w) :
    ∃ g : PoincareCover,
      poincareNullDir g = k ∧
      poincareActOnRegion g stdEdgePlane = (fun w => q + w) '' (W : Set MinkowskiSpace) ∧
      (∀ s : ℝ, poincareActOnRegion g (poincareActOnRegion (s • stdNullVec, (1 : SL2C)) (rightWedge 0)) =
        poincareActOnRegion (g.1 + s • k, g.2) (rightWedge 0)) ∧
      (∀ s : ℝ, poincareActOnRegion g (stdEdgePlaneAt s) ⊆ nullHyperplane p k) := by
  obtain ⟨A, hA⟩ := exists_sl2c_maps_stdNullVec k hnull hfut
  let Λ := sl2c_to_lorentz A
  let eInv : MinkowskiSpace ≃ₗ[ℝ] MinkowskiSpace := lorentzLinearEquiv Λ⁻¹
  let W' : Submodule ℝ MinkowskiSpace := W.map eInv.toLinearMap
  have hdimW' : Module.finrank ℝ W' = 2 := by
    rw [LinearEquiv.finrank_map_eq, hdim]
  have hW'_orth : ∀ v ∈ W', v 0 = v 1 := by
    rintro v ⟨w, hw, rfl⟩
    apply (stdNullVec_orth_iff _).mp
    have h1 := lorentzAction_preserves_lorentzInner Λ stdNullVec (lorentzAction Λ⁻¹ w)
    rw [hA, lorentzAction_apply_inv] at h1
    exact h1.symm.trans (hW_orth w hw)
  have hk_not_W : k ∉ W :=
    (spacelike_iff_not_mem_null_in_nullHyperplane k hnull hfut W hW_orth).mp hW_space
  have hstd_not_W' : stdNullVec ∉ W' := by
    rintro ⟨w, hw, hw_eq⟩
    have hwk : w = k := by
      have h1 := congrArg (lorentzAction Λ) hw_eq
      change lorentzAction Λ (lorentzAction Λ⁻¹ w) = lorentzAction Λ stdNullVec at h1
      rw [lorentzAction_apply_inv, hA] at h1
      exact h1
    exact hk_not_W (hwk ▸ hw)
  let π : W' →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v => ![v.val 2, v.val 3]
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun r v => by ext i; fin_cases i <;> simp }
  have hπ_inj : Function.Injective π := by
    intro u v huv
    apply Subtype.ext
    have hsub : (u.val - v.val) ∈ W' := W'.sub_mem u.property v.property
    have h01 : (u.val - v.val) 0 = (u.val - v.val) 1 := hW'_orth _ hsub
    have h2 : (u.val - v.val) 2 = 0 := by
      have h2' : u.val 2 = v.val 2 := by simpa [π] using congrFun huv 0
      exact sub_eq_zero.mpr h2'
    have h3 : (u.val - v.val) 3 = 0 := by
      have h3' : u.val 3 = v.val 3 := by simpa [π] using congrFun huv 1
      exact sub_eq_zero.mpr h3'
    have hdiff : u.val - v.val = (u.val - v.val) 0 • stdNullVec := by
      ext i
      fin_cases i <;> simp [stdNullVec, h01, h2, h3]
    by_cases hc : (u.val - v.val) 0 = 0
    · rw [hc, zero_smul] at hdiff
      exact sub_eq_zero.mp hdiff
    · exfalso
      have hmem : ((u.val - v.val) 0)⁻¹ • ((u.val - v.val) 0 • stdNullVec) ∈ W' :=
        hdiff ▸ W'.smul_mem ((u.val - v.val) 0)⁻¹ hsub
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at hmem
      exact hstd_not_W' hmem
  have hfin_eq : Module.finrank ℝ W' = Module.finrank ℝ (Fin 2 → ℝ) := by
    rw [hdimW', Module.finrank_pi, Fintype.card_fin]
  have hπ_surj : Function.Surjective π :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hπ_inj
  obtain ⟨⟨u₁, hu₁W'⟩, hu₁π⟩ := hπ_surj ![1, 0]
  obtain ⟨⟨u₂, hu₂W'⟩, hu₂π⟩ := hπ_surj ![0, 1]
  let b : Fin 2 → ℝ := ![u₁ 0, u₂ 0]
  have hu₁_eq : u₁ = ![b 0, b 0, 1, 0] := by
    have h01 := hW'_orth u₁ hu₁W'
    have h2 : u₁ 2 = 1 := by simpa [π] using congrFun hu₁π 0
    have h3 : u₁ 3 = 0 := by simpa [π] using congrFun hu₁π 1
    ext i
    fin_cases i <;> simp [b, h01, h2, h3]
  have hu₂_eq : u₂ = ![b 1, b 1, 0, 1] := by
    have h01 := hW'_orth u₂ hu₂W'
    have h2 : u₂ 2 = 0 := by simpa [π] using congrFun hu₂π 0
    have h3 : u₂ 3 = 1 := by simpa [π] using congrFun hu₂π 1
    ext i
    fin_cases i <;> simp [b, h01, h2, h3]
  have hW'_char : ∀ v : MinkowskiSpace, v ∈ W' ↔ ∃ y : Fin 2 → ℝ, v = stdEdgeParam (b ⬝ᵥ y) y := by
    intro v
    constructor
    · intro hv
      let y : Fin 2 → ℝ := ![v 2, v 3]
      have hcomb : y 0 • u₁ + y 1 • u₂ ∈ W' :=
        W'.add_mem (W'.smul_mem _ hu₁W') (W'.smul_mem _ hu₂W')
      have hsame_π : π ⟨v, hv⟩ = π ⟨y 0 • u₁ + y 1 • u₂, hcomb⟩ := by
        ext i
        fin_cases i <;> simp [π, y, hu₁_eq, hu₂_eq]
      have heq : v = y 0 • u₁ + y 1 • u₂ := congrArg Subtype.val (hπ_inj hsame_π)
      refine ⟨y, ?_⟩
      rw [heq, hu₁_eq, hu₂_eq]
      ext i
      fin_cases i <;> simp [stdEdgeParam, dotProduct, Fin.sum_univ_two] <;> ring
    · rintro ⟨y, rfl⟩
      have heq : stdEdgeParam (b ⬝ᵥ y) y = y 0 • u₁ + y 1 • u₂ := by
        rw [hu₁_eq, hu₂_eq]
        ext i
        fin_cases i <;> simp [stdEdgeParam, dotProduct, Fin.sum_univ_two] <;> ring
      rw [heq]
      exact W'.add_mem (W'.smul_mem _ hu₁W') (W'.smul_mem _ hu₂W')
  let q' : MinkowskiSpace := lorentzAction Λ⁻¹ (q - p)
  have hq'01 : q' 0 = q' 1 := by
    apply (stdNullVec_orth_iff q').mp
    have h1 := lorentzAction_preserves_lorentzInner Λ stdNullVec q'
    rw [hA, lorentzAction_apply_inv] at h1
    exact h1.symm.trans hq
  let a₀ : ℝ := q' 0 - b 0 * q' 2 - b 1 * q' 3
  have hq'_shift : q' - a₀ • stdNullVec ∈ W' := by
    rw [hW'_char]
    refine ⟨![q' 2, q' 3], ?_⟩
    ext i
    fin_cases i <;> simp [a₀, stdEdgeParam, stdNullVec, dotProduct, Fin.sum_univ_two, hq'01] <;> ring
  let g : PoincareCover := (p + a₀ • lorentzAction (sl2c_to_lorentz A) stdNullVec, A * nullRotSL2C b)
  have hg_dir : poincareNullDir g = k :=
    (poincareEdgeParam_nullRot_eq p A a₀ b 0 0).1.trans hA
  refine ⟨g, hg_dir, ?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz_range : z ∈ Set.range (stdEdgeParam 0) := by
        rw [← stdEdgePlaneAt_eq_range]
        exact hz
      obtain ⟨y, rfl⟩ := hz_range
      have hedge := (poincareEdgeParam_nullRot_eq p A a₀ b 0 y).2
      change poincareEdgeParam g 0 y ∈ _
      rw [hedge]
      simp only [poincareEdgeParam, add_zero]
      let v : MinkowskiSpace := stdEdgeParam (b ⬝ᵥ y) y - (q' - a₀ • stdNullVec)
      have hvW' : v ∈ W' := W'.sub_mem ((hW'_char _).mpr ⟨y, rfl⟩) hq'_shift
      obtain ⟨w, hwW, hweq⟩ := hvW'
      refine ⟨w, hwW, ?_⟩
      have hw_eq : w = lorentzAction Λ v := by
        have h1 := congrArg (lorentzAction Λ) hweq
        change lorentzAction Λ (lorentzAction Λ⁻¹ w) = lorentzAction Λ v at h1
        rw [lorentzAction_apply_inv] at h1
        exact h1
      have hstd_add : stdEdgeParam (a₀ + b ⬝ᵥ y) y = v + q' := by
        have h1 : stdEdgeParam (a₀ + b ⬝ᵥ y) y = stdEdgeParam (b ⬝ᵥ y) y + a₀ • stdNullVec := by
          ext i
          fin_cases i <;> simp [stdEdgeParam, stdNullVec] <;> ring
        rw [h1]
        dsimp only [v]
        abel
      change q + w = lorentzAction Λ (stdEdgeParam (a₀ + b ⬝ᵥ y) y) + p
      rw [hw_eq, hstd_add, lorentzAction_add]
      have hΛq' : lorentzAction Λ q' = q - p := lorentzAction_apply_inv Λ (q - p)
      rw [hΛq']
      abel
    · rintro ⟨w, hwW, rfl⟩
      have hv_mem : lorentzAction Λ⁻¹ w + (q' - a₀ • stdNullVec) ∈ W' :=
        W'.add_mem ⟨w, hwW, rfl⟩ hq'_shift
      obtain ⟨y, hy⟩ := (hW'_char _).mp hv_mem
      refine ⟨stdEdgeParam 0 y, ⟨rfl, rfl⟩, ?_⟩
      change poincareEdgeParam g 0 y = q + w
      rw [(poincareEdgeParam_nullRot_eq p A a₀ b 0 y).2]
      simp only [poincareEdgeParam, add_zero]
      have hstd_eq : stdEdgeParam (a₀ + b ⬝ᵥ y) y = lorentzAction Λ⁻¹ w + q' := by
        have h1 : stdEdgeParam (a₀ + b ⬝ᵥ y) y = stdEdgeParam (b ⬝ᵥ y) y + a₀ • stdNullVec := by
          ext i
          fin_cases i <;> simp [stdEdgeParam, stdNullVec] <;> ring
        rw [h1, ← hy]
        abel
      change lorentzAction Λ (stdEdgeParam (a₀ + b ⬝ᵥ y) y) + p = q + w
      rw [hstd_eq, lorentzAction_add, lorentzAction_apply_inv, lorentzAction_apply_inv]
      abel
  · intro s
    ext x
    simp only [poincareActOnRegion, mem_image, map_one, lorentzAction_one]
    have hdir : lorentzAction (sl2c_to_lorentz (A * nullRotSL2C b)) stdNullVec = k := hg_dir
    constructor
    · rintro ⟨z, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨u, hu, ?_⟩
      change lorentzAction (sl2c_to_lorentz (A * nullRotSL2C b)) u + (g.1 + s • k) =
        lorentzAction (sl2c_to_lorentz (A * nullRotSL2C b)) (u + s • stdNullVec) + g.1
      rw [lorentzAction_add, lorentzAction_smul, hdir]
      abel
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u + s • stdNullVec, ⟨u, hu, rfl⟩, ?_⟩
      change lorentzAction (sl2c_to_lorentz (A * nullRotSL2C b)) (u + s • stdNullVec) + g.1 =
        lorentzAction (sl2c_to_lorentz (A * nullRotSL2C b)) u + (g.1 + s • k)
      rw [lorentzAction_add, lorentzAction_smul, hdir]
      abel
  · intro s x hx
    rw [poincareActOnRegion_stdEdgePlaneAt_eq_range] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [(poincareEdgeParam_nullRot_eq p A a₀ b s y).2]
    simp only [nullHyperplane, mem_ofPred_eq, poincareEdgeParam, add_sub_cancel_right]
    have h1 := lorentzAction_preserves_lorentzInner Λ stdNullVec (stdEdgeParam (a₀ + s + b ⬝ᵥ y) y)
    rw [hA] at h1
    rw [h1]
    exact (stdNullVec_orth_iff _).mpr rfl

end WedgeEdgeGeometry

section PlaneIntegralsToNull

def linRicciMatrix (h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ)
    (x : MinkowskiSpace) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun b d => linRicci h b d x

def linEinsteinMatrix (h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ)
    (x : MinkowskiSpace) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun b d => linEinstein h b d x

private theorem plane_radon_dim2_hook
    (F : ℝ × (Fin 2 → ℝ) → ℝ) (hcont : Continuous F) (hint : Integrable F)
    (hzero : ∀ (a : ℝ) (b : Fin 2 → ℝ), ∫ y : Fin 2 → ℝ, F (a + b ⬝ᵥ y, y) = 0) :
    F (0, 0) = 0 :=
  PhysProof.PlaneRadonInjectivity.plane_radon_injective hcont hint hzero (0, 0)

theorem null_hyperplane_plane_integrals_zero_of_poincare_edge_integrals_zero
    (M : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ)
    (hplanes : ∀ g : PoincareCover,
      ∫ y : Fin 2 → ℝ,
        quad (M (poincareEdgeParam g 0 y)) (poincareNullDir g) (poincareNullDir g) = 0)
    (p : MinkowskiSpace) (A : SL2C) (a₀ : ℝ) (b : Fin 2 → ℝ) :
    let k := lorentzAction (sl2c_to_lorentz A) stdNullVec
    ∫ y : Fin 2 → ℝ, quad (M (poincareEdgeParam (p, A) (a₀ + b ⬝ᵥ y) y)) k k = 0 := by
  intro k
  let g : PoincareCover := (p + a₀ • k, A * nullRotSL2C b)
  have hg := hplanes g
  have hfun : (fun y : Fin 2 → ℝ =>
      quad (M (poincareEdgeParam g 0 y)) (poincareNullDir g) (poincareNullDir g)) =
      fun y : Fin 2 → ℝ => quad (M (poincareEdgeParam (p, A) (a₀ + b ⬝ᵥ y) y)) k k := by
    ext y
    obtain ⟨hdir, hedge⟩ := poincareEdgeParam_nullRot_eq p A a₀ b 0 y
    rw [hdir, hedge, add_zero]
  rwa [hfun] at hg

private theorem continuous_poincareEdgeParam (g : PoincareCover) :
    Continuous (fun z : ℝ × (Fin 2 → ℝ) => poincareEdgeParam g z.1 z.2) := by
  have hstd : Continuous (fun z : ℝ × (Fin 2 → ℝ) => stdEdgeParam z.1 z.2) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_fst
    · exact continuous_fst
    · exact (continuous_apply 0).comp continuous_snd
    · exact (continuous_apply 1).comp continuous_snd
  have hl : Continuous (fun v : MinkowskiSpace => lorentzAction (sl2c_to_lorentz g.2) v) :=
    (lorentzLinearEquiv (sl2c_to_lorentz g.2)).toLinearMap.continuous_of_finiteDimensional
  exact (hl.comp hstd).add continuous_const

private theorem continuous_quad_matrix (k : MinkowskiSpace) :
    Continuous (fun N : Matrix (Fin 4) (Fin 4) ℝ => quad N k k) := by
  have hentry : ∀ i j : Fin 4, Continuous (fun N : Matrix (Fin 4) (Fin 4) ℝ => N i j) :=
    fun i j => (continuous_apply j).comp (continuous_apply i)
  have hterm : ∀ i j : Fin 4, Continuous (fun N : Matrix (Fin 4) (Fin 4) ℝ => N i j * k j) :=
    fun i j => (hentry i j).mul continuous_const
  have hrow : ∀ i : Fin 4, Continuous (fun N : Matrix (Fin 4) (Fin 4) ℝ =>
      N i 0 * k 0 + N i 1 * k 1 + N i 2 * k 2 + N i 3 * k 3) := fun i =>
    (((hterm i 0).add (hterm i 1)).add (hterm i 2)).add (hterm i 3)
  have hmul : ∀ i : Fin 4, Continuous (fun N : Matrix (Fin 4) (Fin 4) ℝ =>
      k i * (N i 0 * k 0 + N i 1 * k 1 + N i 2 * k 2 + N i 3 * k 3)) := fun i =>
    continuous_const.mul (hrow i)
  have hfull : (fun N : Matrix (Fin 4) (Fin 4) ℝ => quad N k k) =
      fun N =>
        k 0 * (N 0 0 * k 0 + N 0 1 * k 1 + N 0 2 * k 2 + N 0 3 * k 3) +
        k 1 * (N 1 0 * k 0 + N 1 1 * k 1 + N 1 2 * k 2 + N 1 3 * k 3) +
        k 2 * (N 2 0 * k 0 + N 2 1 * k 1 + N 2 2 * k 2 + N 2 3 * k 3) +
        k 3 * (N 3 0 * k 0 + N 3 1 * k 1 + N 3 2 * k 2 + N 3 3 * k 3) := by
    ext N
    simp only [quad, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  rw [hfull]
  exact (((hmul 0).add (hmul 1)).add (hmul 2)).add (hmul 3)

theorem pointwise_null_of_poincare_edge_integrals_zero
    (M : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ)
    (hM_cont : Continuous M)
    (hM_int : ∀ g : PoincareCover,
      Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (M (poincareEdgeParam g z.1 z.2)) (poincareNullDir g) (poincareNullDir g)))
    (hplanes : ∀ g : PoincareCover,
      ∫ y : Fin 2 → ℝ,
        quad (M (poincareEdgeParam g 0 y)) (poincareNullDir g) (poincareNullDir g) = 0) :
    ∀ x : MinkowskiSpace, ∀ k : MinkowskiSpace,
      lorentzInner k k = 0 → quad (M x) k k = 0 := by
  have hfut_case : ∀ x k : MinkowskiSpace,
      lorentzInner k k = 0 → 0 < k 0 → quad (M x) k k = 0 := by
    intro x k hnull hfut
    obtain ⟨A, hA⟩ := exists_sl2c_maps_stdNullVec k hnull hfut
    let F : ℝ × (Fin 2 → ℝ) → ℝ := fun z =>
      quad (M (poincareEdgeParam (x, A) z.1 z.2)) k k
    have hF_cont : Continuous F :=
      (continuous_quad_matrix k).comp (hM_cont.comp (continuous_poincareEdgeParam (x, A)))
    have hF_int : Integrable F := by
      have h1 := hM_int (x, A)
      simpa only [F, poincareNullDir, hA] using h1
    have hF_zero : ∀ (a : ℝ) (b : Fin 2 → ℝ), ∫ y : Fin 2 → ℝ, F (a + b ⬝ᵥ y, y) = 0 := by
      intro a b
      have h1 := null_hyperplane_plane_integrals_zero_of_poincare_edge_integrals_zero M hplanes x A a b
      simpa only [F, hA] using h1
    have h0 := plane_radon_dim2_hook F hF_cont hF_int hF_zero
    have hpt : poincareEdgeParam (x, A) 0 0 = x := by
      have hz : stdEdgeParam 0 0 = (0 : MinkowskiSpace) := by
        ext i; fin_cases i <;> simp [stdEdgeParam]
      simp [poincareEdgeParam, hz, lorentzAction, Matrix.mulVec_zero]
    simpa only [F, hpt] using h0
  intro x k hnull
  rcases lt_trichotomy (k 0) 0 with hneg | hzero | hpos
  · have hneg_null : lorentzInner (-k) (-k) = 0 := by
      rw [lorentzInner_expand] at hnull ⊢
      simp only [Pi.neg_apply]
      linarith
    have hneg_fut : 0 < (-k) 0 := by simp [hneg]
    have hq := hfut_case x (-k) hneg_null hneg_fut
    simpa [quad, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct] using hq
  · rw [lorentzInner_expand, hzero] at hnull
    have hk1 : k 1 = 0 := by nlinarith [sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3)]
    have hk2 : k 2 = 0 := by nlinarith [sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3)]
    have hk3 : k 3 = 0 := by nlinarith [sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3)]
    have hk0 : k = 0 := by ext i; fin_cases i <;> assumption
    simp [hk0, quad]
  · exact hfut_case x k hnull hpos

end PlaneIntegralsToNull

section LinearizedBianchi

def flatDiv (A : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) (ν : Fin 4)
    (x : MinkowskiSpace) : ℝ :=
  ∑ μ : Fin 4, minkowskiMat (d := 4) μ μ * pd μ (fun y => A y μ ν) x

theorem flatDiv_eq_minkowski_divergence {U : Set MinkowskiSpace}
    {A : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hA : Smooth U A) {x : MinkowskiSpace} (hx : x ∈ U) (ν : Fin 4) :
    flatDiv A ν x = divergence (fun _ => minkowskiMat (d := 4)) A ν x := by
  have hchr : ∀ a b c, christoffel (fun _ => minkowskiMat (d := 4)) a b c x = 0 := fun a b c => by
    simp [christoffel, pd_const]
  have hraise : ∀ y d, raise (fun _ => minkowskiMat (d := 4)) A y d ν =
      minkowskiMat (d := 4) d d * A y d ν := fun y d => by
    simp only [raise, minkowskiMat_inv_four, Matrix.mul_apply]
    rw [Finset.sum_eq_single d]
    · intro b _ hbd
      rw [minkowskiMat_offdiag (Ne.symm hbd), zero_mul]
    · simp
  unfold flatDiv divergence
  simp only [hchr, zero_mul, Finset.sum_const_zero, add_zero, sub_zero]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [pd_congr hU (fun y _ => hraise y μ) hx μ,
    pd_const_mul _ (hA.apply_differentiableAt hU hx μ ν)]

theorem linRicciMatrix_symm {U : Set MinkowskiSpace}
    {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) (hsymm : ∀ y ∈ U, (h y)ᵀ = h y)
    {x : MinkowskiSpace} (hx : x ∈ U) :
    (linRicciMatrix h x)ᵀ = linRicciMatrix h x := by
  ext b d
  simp only [Matrix.transpose_apply, linRicciMatrix, Matrix.of_apply]
  rw [linRicci_eq_dalembertian_add_lorenz hU hh hsymm hx d b,
    linRicci_eq_dalembertian_add_lorenz hU hh hsymm hx b d]
  have hbox : flatDalembertian (fun y => h y d b) x = flatDalembertian (fun y => h y b d) x := by
    unfold flatDalembertian
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    refine pd_congr hU (fun y hy => ?_) hx a
    exact pd_congr hU (fun z hz => congrFun (congrFun (hsymm z hz) b) d) hy a
  rw [hbox]
  ring

theorem linEinsteinMatrix_symm {U : Set MinkowskiSpace}
    {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) (hsymm : ∀ y ∈ U, (h y)ᵀ = h y)
    {x : MinkowskiSpace} (hx : x ∈ U) :
    (linEinsteinMatrix h x)ᵀ = linEinsteinMatrix h x := by
  ext b d
  have hric := congrFun (congrFun (linRicciMatrix_symm hU hh hsymm hx) b) d
  simp only [Matrix.transpose_apply, linRicciMatrix, Matrix.of_apply] at hric
  simp only [Matrix.transpose_apply, linEinsteinMatrix, Matrix.of_apply, linEinstein, hric]
  have hη : minkowskiMat (d := 4) d b = minkowskiMat (d := 4) b d := by
    simp [minkowskiMat, minkowskiDiag_symm]
  rw [hη]

private theorem smooth_linChristoffel {U : Set MinkowskiSpace}
    {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) (a b c : Fin 4) :
    ContDiffOn ℝ ∞ (linChristoffel h a b c) U :=
  contDiffOn_const.mul (ContDiffOn.sum fun e _ =>
    contDiffOn_const.mul (smooth_metricDerivComb hU hh e b c))

theorem smooth_linRicciMatrix {U : Set MinkowskiSpace}
    {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) :
    Smooth U (linRicciMatrix h) := fun b d => by
  change ContDiffOn ℝ ∞
    (fun x => ∑ a ∈ Finset.univ, (pd a (linChristoffel h a d b) x - pd d (linChristoffel h a a b) x)) U
  exact ContDiffOn.sum fun a _ =>
    (smooth_pd hU (smooth_linChristoffel hU hh a d b) a).sub
      (smooth_pd hU (smooth_linChristoffel hU hh a a b) d)

theorem smooth_linScalarCurvature {U : Set MinkowskiSpace}
    {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) :
    ContDiffOn ℝ ∞ (linScalarCurvature h) U :=
  ContDiffOn.sum fun b _ => ContDiffOn.sum fun d _ =>
    contDiffOn_const.mul (smooth_linRicciMatrix hU hh b d)

theorem smooth_linEinsteinMatrix {U : Set MinkowskiSpace}
    {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) :
    Smooth U (linEinsteinMatrix h) := fun b d =>
  (smooth_linRicciMatrix hU hh b d).sub
    (((smooth_linScalarCurvature hU hh).div_const 2).mul contDiffOn_const)

private theorem smooth_lorenzDiv {U : Set MinkowskiSpace}
    {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) (d : Fin 4) :
    ContDiffOn ℝ ∞ (lorenzDiv h d) U :=
  ContDiffOn.sum fun a _ => ContDiffOn.sum fun ρ _ =>
    contDiffOn_const.mul (smooth_pd hU (smooth_traceReversed hh a d) ρ)

private theorem smooth_flatDalembertian {U : Set MinkowskiSpace} {f : MinkowskiSpace → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (flatDalembertian f) U :=
  ContDiffOn.sum fun a _ => contDiffOn_const.mul (smooth_pd hU (smooth_pd hU hf a) a)

private theorem pd_flatDalembertian_comm {U : Set MinkowskiSpace} {f : MinkowskiSpace → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {x : MinkowskiSpace} (hx : x ∈ U) (μ : Fin 4) :
    pd μ (flatDalembertian f) x = flatDalembertian (pd μ f) x := by
  unfold flatDalembertian
  rw [pd_sum Finset.univ (fun a _ =>
    (differentiableAt_of_smoothOn hU (smooth_pd hU (smooth_pd hU hf a) a) hx).const_mul _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pd_const_mul _ (differentiableAt_of_smoothOn hU (smooth_pd hU (smooth_pd hU hf a) a) hx),
    pd_comm hU (smooth_pd hU hf a) hx μ a]
  congr 1
  exact pd_congr hU (fun y hy => pd_comm hU hf hy μ a) hx a

theorem linearized_contracted_bianchi {U : Set MinkowskiSpace}
    {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) (hsymm : ∀ y ∈ U, (h y)ᵀ = h y)
    {x : MinkowskiSpace} (hx : x ∈ U) (ν : Fin 4) :
    flatDiv (linEinsteinMatrix h) ν x = 0 := by
  have htr : Smooth U (traceReversed h) := smooth_traceReversed hh
  have hL : ∀ d, ContDiffOn ℝ ∞ (lorenzDiv h d) U := fun d => smooth_lorenzDiv hU hh d
  have hdivL_smooth : ContDiffOn ℝ ∞
      (fun y => ∑ a : Fin 4, minkowskiMat (d := 4) a a * pd a (lorenzDiv h a) y) U :=
    ContDiffOn.sum fun a _ => contDiffOn_const.mul (smooth_pd hU (hL a) a)
  have hterm : ∀ μ : Fin 4,
      pd μ (fun y => linEinsteinMatrix h y μ ν) x =
        -(1 / 2) * flatDalembertian (pd μ (fun y => traceReversed h y μ ν)) x +
        1 / 2 * (pd μ (pd μ (lorenzDiv h ν)) x + pd μ (pd ν (lorenzDiv h μ)) x -
          minkowskiMat (d := 4) μ ν *
            pd μ (fun y => ∑ a : Fin 4, minkowskiMat (d := 4) a a * pd a (lorenzDiv h a) y) x) := by
    intro μ
    have hcongr : ∀ y ∈ U, linEinsteinMatrix h y μ ν =
        -(1 / 2) * flatDalembertian (fun z => traceReversed h z μ ν) y +
          1 / 2 * (pd μ (lorenzDiv h ν) y + pd ν (lorenzDiv h μ) y -
            minkowskiMat (d := 4) μ ν *
              ∑ a : Fin 4, minkowskiMat (d := 4) a a * pd a (lorenzDiv h a) y) :=
      fun y hy => linEinstein_eq_dalembertian_add_lorenz hU hh hsymm hy μ ν
    have hd1 : DifferentiableAt ℝ (flatDalembertian (fun z => traceReversed h z μ ν)) x :=
      differentiableAt_of_smoothOn hU (smooth_flatDalembertian hU (htr μ ν)) hx
    have hd2 : DifferentiableAt ℝ (pd μ (lorenzDiv h ν)) x :=
      differentiableAt_of_smoothOn hU (smooth_pd hU (hL ν) μ) hx
    have hd3 : DifferentiableAt ℝ (pd ν (lorenzDiv h μ)) x :=
      differentiableAt_of_smoothOn hU (smooth_pd hU (hL μ) ν) hx
    have hd4 : DifferentiableAt ℝ
        (fun y => ∑ a : Fin 4, minkowskiMat (d := 4) a a * pd a (lorenzDiv h a) y) x :=
      differentiableAt_of_smoothOn hU hdivL_smooth hx
    rw [pd_congr hU hcongr hx μ,
      pd_add (hd1.const_mul _) (((hd2.fun_add hd3).fun_sub (hd4.const_mul _)).const_mul _),
      pd_const_mul _ hd1, pd_const_mul _ ((hd2.fun_add hd3).fun_sub (hd4.const_mul _)),
      pd_sub (hd2.fun_add hd3) (hd4.const_mul _), pd_add hd2 hd3, pd_const_mul _ hd4,
      pd_flatDalembertian_comm hU (htr μ ν) hx μ]
  have hpart1 : ∑ μ : Fin 4, minkowskiMat (d := 4) μ μ *
      flatDalembertian (pd μ (fun y => traceReversed h y μ ν)) x =
      flatDalembertian (lorenzDiv h ν) x := by
    have hpd_tr : ∀ a : Fin 4,
        pd a (pd a (lorenzDiv h ν)) x =
          ∑ μ : Fin 4, minkowskiMat (d := 4) μ μ *
            pd a (pd a (pd μ (fun y => traceReversed h y μ ν))) x := by
      intro a
      have h1 : ∀ y ∈ U, pd a (lorenzDiv h ν) y =
          ∑ μ : Fin 4, minkowskiMat (d := 4) μ μ *
            pd a (pd μ (fun z => traceReversed h z μ ν)) y := fun y hy => by
        rw [pd_congr hU (fun z _ => lorenzDiv_eq_diag h ν z) hy a,
          pd_sum Finset.univ (fun μ _ =>
            (differentiableAt_of_smoothOn hU (smooth_pd hU (htr μ ν) μ) hy).const_mul _)]
        exact Finset.sum_congr rfl fun μ _ =>
          pd_const_mul _ (differentiableAt_of_smoothOn hU (smooth_pd hU (htr μ ν) μ) hy) a
      rw [pd_congr hU h1 hx a,
        pd_sum Finset.univ (fun μ _ =>
          (differentiableAt_of_smoothOn hU (smooth_pd hU (smooth_pd hU (htr μ ν) μ) a) hx).const_mul _)]
      exact Finset.sum_congr rfl fun μ _ =>
        pd_const_mul _ (differentiableAt_of_smoothOn hU (smooth_pd hU (smooth_pd hU (htr μ ν) μ) a) hx) a
    unfold flatDalembertian
    simp only [hpd_tr, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  have hpart3 : ∑ μ : Fin 4, minkowskiMat (d := 4) μ μ * pd μ (pd ν (lorenzDiv h μ)) x =
      pd ν (fun y => ∑ a : Fin 4, minkowskiMat (d := 4) a a * pd a (lorenzDiv h a) y) x := by
    rw [pd_sum Finset.univ (fun a _ =>
      (differentiableAt_of_smoothOn hU (smooth_pd hU (hL a) a) hx).const_mul _)]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [pd_const_mul _ (differentiableAt_of_smoothOn hU (smooth_pd hU (hL μ) μ) hx),
      pd_comm hU (hL μ) hx μ ν]
  have hpart4 : ∑ μ : Fin 4, minkowskiMat (d := 4) μ μ *
      (minkowskiMat (d := 4) μ ν *
        pd μ (fun y => ∑ a : Fin 4, minkowskiMat (d := 4) a a * pd a (lorenzDiv h a) y) x) =
      pd ν (fun y => ∑ a : Fin 4, minkowskiMat (d := 4) a a * pd a (lorenzDiv h a) y) x := by
    rw [Finset.sum_eq_single ν]
    · rw [← mul_assoc, minkowskiMat_diag_mul ν, one_mul]
    · intro μ _ hμν
      rw [minkowskiMat_offdiag hμν, zero_mul, mul_zero]
    · simp
  unfold flatDiv
  simp only [hterm, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hf1 : ∑ μ : Fin 4, minkowskiMat (d := 4) μ μ *
      (-(1 / 2) * flatDalembertian (pd μ (fun y => traceReversed h y μ ν)) x) =
      -(1 / 2) * flatDalembertian (lorenzDiv h ν) x := by
    rw [← hpart1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => by ring
  have hf2 : ∑ μ : Fin 4, minkowskiMat (d := 4) μ μ * (1 / 2 * pd μ (pd μ (lorenzDiv h ν)) x) =
      1 / 2 * flatDalembertian (lorenzDiv h ν) x := by
    unfold flatDalembertian
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => by ring
  have hf3 : ∑ μ : Fin 4, minkowskiMat (d := 4) μ μ * (1 / 2 * pd μ (pd ν (lorenzDiv h μ)) x) =
      1 / 2 * pd ν (fun y => ∑ a : Fin 4, minkowskiMat (d := 4) a a * pd a (lorenzDiv h a) y) x := by
    rw [← hpart3, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => by ring
  have hf4 : ∑ μ : Fin 4, minkowskiMat (d := 4) μ μ *
      (1 / 2 * (minkowskiMat (d := 4) μ ν *
        pd μ (fun y => ∑ a : Fin 4, minkowskiMat (d := 4) a a * pd a (lorenzDiv h a) y) x)) =
      1 / 2 * pd ν (fun y => ∑ a : Fin 4, minkowskiMat (d := 4) a a * pd a (lorenzDiv h a) y) x := by
    rw [← hpart4, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => by ring
  have hre : ∀ μ : Fin 4,
      minkowskiMat (d := 4) μ μ *
        (1 / 2 * (pd μ (pd μ (lorenzDiv h ν)) x + pd μ (pd ν (lorenzDiv h μ)) x) -
          1 / 2 * (minkowskiMat (d := 4) μ ν *
            pd μ (fun y => ∑ a : Fin 4, minkowskiMat (d := 4) a a * pd a (lorenzDiv h a) y) x)) =
      minkowskiMat (d := 4) μ μ * (1 / 2 * pd μ (pd μ (lorenzDiv h ν)) x) +
        minkowskiMat (d := 4) μ μ * (1 / 2 * pd μ (pd ν (lorenzDiv h μ)) x) -
        minkowskiMat (d := 4) μ μ *
          (1 / 2 * (minkowskiMat (d := 4) μ ν *
            pd μ (fun y => ∑ a : Fin 4, minkowskiMat (d := 4) a a * pd a (lorenzDiv h a) y) x)) :=
    fun μ => by ring
  simp only [mul_add, mul_sub] at *
  have hsum2 : ∑ μ : Fin 4,
      (minkowskiMat (d := 4) μ μ * (1 / 2 * pd μ (pd μ (lorenzDiv h ν)) x) +
       minkowskiMat (d := 4) μ μ * (1 / 2 * pd μ (pd ν (lorenzDiv h μ)) x) -
       minkowskiMat (d := 4) μ μ * (1 / 2 * (minkowskiMat (d := 4) μ ν *
         pd μ (fun y => ∑ a : Fin 4, minkowskiMat (d := 4) a a * pd a (lorenzDiv h a) y) x))) =
      1 / 2 * flatDalembertian (lorenzDiv h ν) x := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hf2, hf3, hf4]
    ring
  have hmatch : ∑ μ : Fin 4, minkowskiMat (d := 4) μ μ *
      (1 / 2 * pd μ (pd μ (lorenzDiv h ν)) x + 1 / 2 * pd μ (pd ν (lorenzDiv h μ)) x) -
      ∑ μ : Fin 4, minkowskiMat (d := 4) μ μ *
        (1 / 2 * (minkowskiMat (d := 4) μ ν *
          pd μ (fun y => ∑ a : Fin 4, minkowskiMat (d := 4) a a * pd a (lorenzDiv h a) y) x)) =
      1 / 2 * flatDalembertian (lorenzDiv h ν) x := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_congr rfl fun μ _ => by ring).trans hsum2
  rw [hf1]
  linarith

private theorem flatDiv_smul_minkowskiMat {U : Set MinkowskiSpace} {f : MinkowskiSpace → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {x : MinkowskiSpace} (hx : x ∈ U) (ν : Fin 4) :
    flatDiv (fun y => f y • minkowskiMat (d := 4)) ν x = pd ν f x := by
  have hdf := differentiableAt_of_smoothOn hU hf hx
  unfold flatDiv
  have hterm : ∀ μ : Fin 4,
      minkowskiMat (d := 4) μ μ * pd μ (fun y => (f y • minkowskiMat (d := 4)) μ ν) x =
        minkowskiMat (d := 4) μ μ * minkowskiMat (d := 4) μ ν * pd μ f x := fun μ => by
    have hfun : (fun y => (f y • minkowskiMat (d := 4)) μ ν) =
        fun y => minkowskiMat (d := 4) μ ν * f y := by
      ext y; simp [Matrix.smul_apply, smul_eq_mul, mul_comm]
    rw [hfun, pd_const_mul _ hdf]
    ring
  simp only [hterm]
  rw [Finset.sum_eq_single ν]
  · rw [minkowskiMat_diag_mul ν, one_mul]
  · intro μ _ hμν
    rw [minkowskiMat_offdiag hμν, mul_zero, zero_mul]
  · simp

theorem linearized_contracted_bianchi_ricci {U : Set MinkowskiSpace}
    {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) (hsymm : ∀ y ∈ U, (h y)ᵀ = h y)
    {x : MinkowskiSpace} (hx : x ∈ U) (ν : Fin 4) :
    flatDiv (linRicciMatrix h) ν x = 1 / 2 * pd ν (linScalarCurvature h) x := by
  have hb := linearized_contracted_bianchi hU hh hsymm hx ν
  have hR := smooth_linScalarCurvature hU hh
  have hRic := smooth_linRicciMatrix hU hh
  have hsub : flatDiv (linEinsteinMatrix h) ν x =
      flatDiv (linRicciMatrix h) ν x -
        flatDiv (fun y => (linScalarCurvature h y / 2) • minkowskiMat (d := 4)) ν x := by
    unfold flatDiv
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hd1 := hRic.apply_differentiableAt hU hx μ ν
    have hd2 : DifferentiableAt ℝ
        (fun y => (linScalarCurvature h y / 2) * minkowskiMat (d := 4) μ ν) x := by
      have hdiv : (fun y => (linScalarCurvature h y / 2) * minkowskiMat (d := 4) μ ν) =
          fun y => linScalarCurvature h y * ((1 / 2 : ℝ) * minkowskiMat (d := 4) μ ν) := by
        ext y; ring
      rw [hdiv]
      exact (differentiableAt_of_smoothOn hU hR hx).mul_const _
    have hfun : (fun y => linEinsteinMatrix h y μ ν) =
        fun y => linRicciMatrix h y μ ν - (linScalarCurvature h y / 2) * minkowskiMat (d := 4) μ ν := by
      ext y; rfl
    rw [hfun, pd_sub hd1 hd2]
    change _ = _ - minkowskiMat (d := 4) μ μ * pd μ (fun y => (linScalarCurvature h y / 2) * minkowskiMat (d := 4) μ ν) x
    ring
  rw [hsub, flatDiv_smul_minkowskiMat hU (hR.div_const 2) hx ν] at hb
  have hhalf : pd ν (fun y => linScalarCurvature h y / 2) x =
      1 / 2 * pd ν (linScalarCurvature h) x := by
    have hfun : (fun y => linScalarCurvature h y / 2) = fun y => (1 / 2 : ℝ) * linScalarCurvature h y := by
      ext y; ring
    rw [hfun, pd_const_mul _ (differentiableAt_of_smoothOn hU hR hx)]
  rw [hhalf] at hb
  linarith

end LinearizedBianchi

section PlaneIntegralsToNullLinRicci

theorem linRicci_sub_stress_null_of_edge_integrals_zero
    {h T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth univ h) (hT_cont : Continuous T) (c : ℝ)
    (hh_int : ∀ g : PoincareCover,
      Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (linRicciMatrix h (poincareEdgeParam g z.1 z.2))
          (poincareNullDir g) (poincareNullDir g)))
    (hT_int : ∀ g : PoincareCover,
      Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (T (poincareEdgeParam g z.1 z.2))
          (poincareNullDir g) (poincareNullDir g)))
    (hplanes : ∀ g : PoincareCover,
      ∫ y : Fin 2 → ℝ,
        quad (linRicciMatrix h (poincareEdgeParam g 0 y) - c • T (poincareEdgeParam g 0 y))
          (poincareNullDir g) (poincareNullDir g) = 0) :
    ∀ x : MinkowskiSpace, ∀ k : MinkowskiSpace,
      lorentzInner k k = 0 →
      quad (linRicciMatrix h x) k k = c * quad (T x) k k := by
  let M : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ :=
    fun x => linRicciMatrix h x - c • T x
  have hRic_cont : Continuous (linRicciMatrix h) := by
    refine continuous_pi fun a => continuous_pi fun b => ?_
    exact continuousOn_univ.mp (smooth_linRicciMatrix isOpen_univ hh a b).continuousOn
  have hM_cont : Continuous M := hRic_cont.sub (hT_cont.const_smul c)
  have hM_int : ∀ g : PoincareCover,
      Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (M (poincareEdgeParam g z.1 z.2)) (poincareNullDir g) (poincareNullDir g)) := by
    intro g
    have heq : (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (M (poincareEdgeParam g z.1 z.2)) (poincareNullDir g) (poincareNullDir g)) =
        fun z => quad (linRicciMatrix h (poincareEdgeParam g z.1 z.2))
          (poincareNullDir g) (poincareNullDir g) -
          c * quad (T (poincareEdgeParam g z.1 z.2)) (poincareNullDir g) (poincareNullDir g) := by
      ext z
      simp [M, quad, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
    rw [heq]
    exact (hh_int g).sub ((hT_int g).const_mul c)
  intro x k hnull
  have h0 := pointwise_null_of_poincare_edge_integrals_zero M hM_cont hM_int hplanes x k hnull
  simp only [M, quad, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at h0
  exact sub_eq_zero.mp h0

theorem linRicci_eq_stress_null_of_edge_integral_eq
    {h T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth univ h) (hT_cont : Continuous T) (c : ℝ)
    (hh_int : ∀ g : PoincareCover,
      Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (linRicciMatrix h (poincareEdgeParam g z.1 z.2))
          (poincareNullDir g) (poincareNullDir g)))
    (hT_int : ∀ g : PoincareCover,
      Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (T (poincareEdgeParam g z.1 z.2))
          (poincareNullDir g) (poincareNullDir g)))
    (hh_plane_int : ∀ g : PoincareCover,
      Integrable (fun y : Fin 2 → ℝ =>
        quad (linRicciMatrix h (poincareEdgeParam g 0 y))
          (poincareNullDir g) (poincareNullDir g)))
    (hT_plane_int : ∀ g : PoincareCover,
      Integrable (fun y : Fin 2 → ℝ =>
        quad (T (poincareEdgeParam g 0 y))
          (poincareNullDir g) (poincareNullDir g)))
    (hplanes : ∀ g : PoincareCover,
      ∫ y : Fin 2 → ℝ,
        quad (linRicciMatrix h (poincareEdgeParam g 0 y))
          (poincareNullDir g) (poincareNullDir g) =
      c * ∫ y : Fin 2 → ℝ,
        quad (T (poincareEdgeParam g 0 y))
          (poincareNullDir g) (poincareNullDir g)) :
    ∀ x : MinkowskiSpace, ∀ k : MinkowskiSpace,
      lorentzInner k k = 0 →
      quad (linRicciMatrix h x) k k = c * quad (T x) k k := by
  refine linRicci_sub_stress_null_of_edge_integrals_zero hh hT_cont c hh_int hT_int (fun g => ?_)
  have heq : (fun y : Fin 2 → ℝ =>
      quad (linRicciMatrix h (poincareEdgeParam g 0 y) - c • T (poincareEdgeParam g 0 y))
        (poincareNullDir g) (poincareNullDir g)) =
      fun y => quad (linRicciMatrix h (poincareEdgeParam g 0 y))
        (poincareNullDir g) (poincareNullDir g) -
        c * quad (T (poincareEdgeParam g 0 y)) (poincareNullDir g) (poincareNullDir g) := by
    ext y
    simp [quad, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [heq, integral_sub (hh_plane_int g) ((hT_plane_int g).const_mul c),
    integral_const_mul, hplanes g, sub_self]

end PlaneIntegralsToNullLinRicci

section NullToLinearizedEinstein

private theorem minkowskiMat_hasLorentzianSignature :
    HasLorentzianSignature (matrixBilin (minkowskiMat (d := 4))) := by
  have hsym : ∀ u v, matrixBilin (minkowskiMat (d := 4)) u v =
      matrixBilin (minkowskiMat (d := 4)) v u :=
    matrixBilin_symm (by ext i j; exact minkowskiDiag_symm j i)
  refine ⟨hsym, 4, inferInstance, by norm_num, ⟨⟨Pi.basisFun ℝ (Fin 4), fun i j => ?_⟩⟩⟩
  rw [matrixBilin_apply]
  simp [Pi.basisFun_apply, minkowskiMat]

theorem linRicci_pointwise_of_null {U : Set MinkowskiSpace}
    {h T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) (hsymm : ∀ y ∈ U, (h y)ᵀ = h y)
    (hTsymm : ∀ y ∈ U, (T y)ᵀ = T y) (c : ℝ)
    (hnull : ∀ x ∈ U, ∀ k : MinkowskiSpace,
      lorentzInner k k = 0 → quad (linRicciMatrix h x) k k = c * quad (T x) k k) :
    ∀ x ∈ U,
      (∃! f : ℝ, linRicciMatrix h x = c • T x + f • minkowskiMat (d := 4)) ∧
      linRicciMatrix h x = c • T x +
        ((linScalarCurvature h x - c * metricTraceFlat T x) / 4) • minkowskiMat (d := 4) := by
  intro x hx
  have hsig := minkowskiMat_hasLorentzianSignature
  have hS : ∀ u v, matrixBilin (linRicciMatrix h x) u v = matrixBilin (linRicciMatrix h x) v u :=
    matrixBilin_symm (linRicciMatrix_symm hU hh hsymm hx)
  have hT' : ∀ u v, matrixBilin (T x) u v = matrixBilin (T x) v u :=
    matrixBilin_symm (hTsymm x hx)
  have hnull' : ∀ k : MinkowskiSpace,
      matrixBilin (minkowskiMat (d := 4)) k k = 0 →
      matrixBilin (linRicciMatrix h x) k k = c * matrixBilin (T x) k k := fun k hk => by
    rw [matrixBilin_apply] at hk ⊢
    rw [matrixBilin_apply]
    have hk' : lorentzInner k k = 0 := by
      rw [← quad_minkowskiMat_eq_lorentzInner, quad]
      exact hk
    exact hnull x hx k hk'
  obtain ⟨⟨f, hf_eq, hf_uniq⟩, -, hf_form⟩ :=
    null_to_tensor_unique_trace hsig hS hT' c hnull'
  have hmat_iff : ∀ s : ℝ,
      (linRicciMatrix h x = c • T x + s • minkowskiMat (d := 4)) ↔
      (∀ u v : MinkowskiSpace, matrixBilin (linRicciMatrix h x) u v =
        c * matrixBilin (T x) u v + s * matrixBilin (minkowskiMat (d := 4)) u v) := by
    intro s
    constructor
    · intro hEq u v
      rw [hEq, matrixBilin_apply, matrixBilin_apply, matrixBilin_apply]
      simp [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
    · intro hEq
      ext a b
      have hab := hEq (Pi.single a 1) (Pi.single b 1)
      simp only [matrixBilin_apply, single_dot_mulVec_single, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul] at hab ⊢
      exact hab
  have hdet : (minkowskiMat (d := 4)).det ≠ 0 := by
    rw [minkowskiMat_det_four]; norm_num
  have htrR : metricTrace (matrixBilin (minkowskiMat (d := 4))) hsig.nondegenerate
      (matrixBilin (linRicciMatrix h x)) = linScalarCurvature h x := by
    rw [metricTrace_matrixBilin hdet, minkowskiMat_inv_four]
    simp only [Matrix.mul_apply, linRicciMatrix, Matrix.of_apply, linScalarCurvature]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
    have hη : minkowskiMat (d := 4) b d = minkowskiMat (d := 4) d b := by
      simp [minkowskiMat, minkowskiDiag_symm]
    rw [hη]
    have hric_s : linRicci h d b x = linRicci h b d x := by
      have hs := congrFun (congrFun (linRicciMatrix_symm hU hh hsymm hx) b) d
      simpa [linRicciMatrix] using hs
    rw [hric_s]
  have htrT : metricTrace (matrixBilin (minkowskiMat (d := 4))) hsig.nondegenerate
      (matrixBilin (T x)) = metricTraceFlat T x := by
    rw [metricTrace_matrixBilin hdet, minkowskiMat_inv_four]
    simp only [Matrix.mul_apply, metricTraceFlat]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
    have hTs : T x d b = T x b d := congrFun (congrFun (hTsymm x hx) b) d
    rw [hTs]
  have hfin : (Module.finrank ℝ (Fin 4 → ℝ) : ℝ) = 4 := by
    rw [Module.finrank_pi, Fintype.card_fin]
    norm_num
  refine ⟨⟨f, (hmat_iff f).mpr hf_eq, fun f' hf' => hf_uniq f' ((hmat_iff f').mp hf')⟩, ?_⟩
  rw [hmat_iff]
  simpa only [htrR, htrT, hfin] using hf_form

private theorem flatDiv_congr {U : Set MinkowskiSpace}
    {A B : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hAB : ∀ y ∈ U, A y = B y) {x : MinkowskiSpace} (hx : x ∈ U) (ν : Fin 4) :
    flatDiv A ν x = flatDiv B ν x := by
  unfold flatDiv
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [pd_congr hU (fun y hy => congrFun (congrFun (hAB y hy) μ) ν) hx μ]

private theorem flatDiv_smul_add {U : Set MinkowskiSpace}
    {A B : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hA : Smooth U A) (hB : Smooth U B) (c : ℝ)
    {x : MinkowskiSpace} (hx : x ∈ U) (ν : Fin 4) :
    flatDiv (fun y => c • A y + B y) ν x = c * flatDiv A ν x + flatDiv B ν x := by
  unfold flatDiv
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hdA := hA.apply_differentiableAt hU hx μ ν
  have hdB := hB.apply_differentiableAt hU hx μ ν
  change minkowskiMat (d := 4) μ μ * pd μ (fun y => c * A y μ ν + B y μ ν) x = _
  rw [pd_add (hdA.const_mul c) hdB, pd_const_mul c hdA]
  ring

private theorem flatDiv_const_smul {U : Set MinkowskiSpace}
    {A : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hA : Smooth U A) (c : ℝ)
    {x : MinkowskiSpace} (hx : x ∈ U) (ν : Fin 4) :
    flatDiv (fun y => c • A y) ν x = c * flatDiv A ν x := by
  unfold flatDiv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hdA := hA.apply_differentiableAt hU hx μ ν
  change minkowskiMat (d := 4) μ μ * pd μ (fun y => c * A y μ ν) x = _
  rw [pd_const_mul c hdA]
  ring

theorem linearized_einstein_up_to_cosmological_constant {U : Set MinkowskiSpace}
    {h T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hconn : IsPreconnected U)
    (hh : Smooth U h) (hsymm : ∀ y ∈ U, (h y)ᵀ = h y)
    (hT : Smooth U T) (hTsymm : ∀ y ∈ U, (T y)ᵀ = T y)
    (hcons : ∀ x ∈ U, ∀ ν : Fin 4, flatDiv T ν x = 0) (c : ℝ)
    (hnull : ∀ x ∈ U, ∀ k : MinkowskiSpace,
      lorentzInner k k = 0 → quad (linRicciMatrix h x) k k = c * quad (T x) k k) :
    ∃ Λ : ℝ, ∀ x ∈ U,
      linEinsteinMatrix h x + Λ • minkowskiMat (d := 4) = c • T x := by
  set f : MinkowskiSpace → ℝ := fun x =>
    (linScalarCurvature h x - c * metricTraceFlat T x) / 4
  set g : MinkowskiSpace → ℝ := fun x => f x - linScalarCurvature h x / 2
  have hfs : ContDiffOn ℝ ∞ f U :=
    ((smooth_linScalarCurvature hU hh).sub (contDiffOn_const.mul (smooth_metricTraceFlat hT))).div_const 4
  have hgs : ContDiffOn ℝ ∞ g U :=
    hfs.sub ((smooth_linScalarCurvature hU hh).div_const 2)
  have hGeq : ∀ y ∈ U, linEinsteinMatrix h y = c • T y + g y • minkowskiMat (d := 4) := by
    intro y hy
    have hric := (linRicci_pointwise_of_null hU hh hsymm hTsymm c hnull y hy).2
    ext a b
    have hr := congrFun (congrFun hric a) b
    simp only [linRicciMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul] at hr
    simp only [linEinsteinMatrix, Matrix.of_apply, linEinstein, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, g, f]
    linarith
  have hpd_zero : ∀ x ∈ U, ∀ ν : Fin 4, pd ν g x = 0 := by
    intro x hx ν
    have hb := linearized_contracted_bianchi hU hh hsymm hx ν
    have hgmat : Smooth U (fun y => g y • minkowskiMat (d := 4)) := fun a b =>
      hgs.mul contDiffOn_const
    rw [flatDiv_congr hU hGeq hx ν, flatDiv_smul_add hU hT hgmat c hx ν,
      hcons x hx ν, mul_zero, zero_add, flatDiv_smul_minkowskiMat hU hgs hx ν] at hb
    exact hb
  obtain ⟨a, ha⟩ := hU.exists_is_const_of_fderiv_eq_zero hconn (hgs.differentiableOn (by simp))
    (fun x hx => by
      ext v
      have hv : v = ∑ ν : Fin 4, v ν • (Pi.single ν 1 : MinkowskiSpace) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv, map_sum]
      exact Finset.sum_eq_zero fun ν _ => by
        rw [map_smul]
        exact (congrArg (v ν • ·) (hpd_zero x hx ν)).trans (smul_zero _))
  refine ⟨-a, fun x hx => ?_⟩
  rw [hGeq x hx, ha x hx, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]

theorem linearized_einstein_of_null_and_decay
    {h T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth univ h) (hsymm : ∀ x, (h x)ᵀ = h x)
    (hT : Smooth univ T) (hTsymm : ∀ x, (T x)ᵀ = T x)
    (hcons : ∀ x, ∀ ν : Fin 4, flatDiv T ν x = 0) (c : ℝ)
    (hnull : ∀ x, ∀ k : MinkowskiSpace,
      lorentzInner k k = 0 → quad (linRicciMatrix h x) k k = c * quad (T x) k k)
    (hdecay : ∃ seq : ℕ → MinkowskiSpace,
      Tendsto (fun n => linEinstein h 0 0 (seq n)) atTop (𝓝 0) ∧
      Tendsto (fun n => T (seq n) 0 0) atTop (𝓝 0)) :
    ∀ x : MinkowskiSpace, linEinsteinMatrix h x = c • T x := by
  obtain ⟨Λ, hΛ⟩ := linearized_einstein_up_to_cosmological_constant isOpen_univ isPreconnected_univ
    hh (fun y _ => hsymm y) hT (fun y _ => hTsymm y) (fun x _ => hcons x) c
    (fun x _ => hnull x)
  obtain ⟨seq, hseqG, hseqT⟩ := hdecay
  have hΛ_eq : ∀ n : ℕ, Λ = linEinstein h 0 0 (seq n) - c * T (seq n) 0 0 := fun n => by
    have h00 := congrFun (congrFun (hΛ (seq n) (mem_univ _)) 0) 0
    simp only [linEinsteinMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, minkowskiMat, minkowskiDiag, ↓reduceIte] at h00
    linarith
  have htend : Tendsto (fun _ : ℕ => Λ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => linEinstein h 0 0 (seq n) - c * T (seq n) 0 0) atTop (𝓝 0) := by
      simpa only [mul_zero, sub_zero] using hseqG.sub (hseqT.const_mul c)
    exact h1.congr (fun n => (hΛ_eq n).symm)
  have hΛ0 : Λ = 0 := tendsto_nhds_unique tendsto_const_nhds htend
  intro x
  have hx := hΛ x (mem_univ x)
  rw [hΛ0, zero_smul, add_zero] at hx
  exact hx

theorem linearized_einstein_iff_null_of_conservation_and_decay
    {h T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth univ h) (hsymm : ∀ x, (h x)ᵀ = h x)
    (hT : Smooth univ T) (hTsymm : ∀ x, (T x)ᵀ = T x)
    (hcons : ∀ x, ∀ ν : Fin 4, flatDiv T ν x = 0) (c : ℝ)
    (hdecay : ∃ seq : ℕ → MinkowskiSpace,
      Tendsto (fun n => linEinstein h 0 0 (seq n)) atTop (𝓝 0) ∧
      Tendsto (fun n => T (seq n) 0 0) atTop (𝓝 0)) :
    (∀ x, linEinsteinMatrix h x = c • T x) ↔
      (∀ x, ∀ k : MinkowskiSpace,
        lorentzInner k k = 0 → quad (linRicciMatrix h x) k k = c * quad (T x) k k) := by
  constructor
  · intro hE x k hnull
    have hEq := congrArg (fun M => quad M k k) (hE x)
    have hdecomp : linEinsteinMatrix h x =
        linRicciMatrix h x - (linScalarCurvature h x / 2) • minkowskiMat (d := 4) := by
      ext a b; rfl
    rw [hdecomp] at hEq
    simp only [quad, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul] at hEq
    have hkη : k ⬝ᵥ (minkowskiMat (d := 4) *ᵥ k) = 0 := by
      rw [← quad, quad_minkowskiMat_eq_lorentzInner]
      exact hnull
    rw [hkη, mul_zero, sub_zero] at hEq
    exact hEq
  · intro hnull
    exact linearized_einstein_of_null_and_decay hh hsymm hT hTsymm hcons c hnull hdecay

theorem tendsto_linEinstein_of_second_deriv_decay
    {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth univ h) {C : ℝ}
    (hbd : ∀ (y : Fin 2 → ℝ) (a b c d : Fin 4),
      |pd c (pd d (fun z => h z a b)) (stdEdgeParam 0 y)| ≤ C / (1 + ‖y‖) ^ 3) :
    Tendsto (fun n : ℕ => linEinstein h 0 0 (stdEdgeParam 0 ![(n : ℝ), 0])) atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := by
    have h0 := hbd 0 0 0 0 0
    have hden : 0 < (1 + ‖(0 : Fin 2 → ℝ)‖) ^ 3 := by positivity
    have hnn : 0 ≤ C / (1 + ‖(0 : Fin 2 → ℝ)‖) ^ 3 := le_trans (abs_nonneg _) h0
    exact (div_nonneg_iff.mp hnn).elim (fun h => h.1) (fun h => by linarith)
  have hRiem_bd : ∀ (y : Fin 2 → ℝ) (a b c d : Fin 4),
      |linRiemann h a b c d (stdEdgeParam 0 y)| ≤ 2 * (C / (1 + ‖y‖) ^ 3) := by
    intro y a b c d
    rw [linRiemann_formula isOpen_univ hh (mem_univ _) a b c d, abs_mul, abs_mul]
    have hη : |minkowskiMat (d := 4) a a| = 1 := by
      fin_cases a <;> simp [minkowskiMat, minkowskiDiag]
    rw [hη, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    set M := C / (1 + ‖y‖) ^ 3
    have h1 := hbd y d a c b
    have h2 := hbd y d b c a
    have h3 := hbd y c a d b
    have h4 := hbd y c b d a
    set t1 := pd c (pd b (fun z => h z d a)) (stdEdgeParam 0 y)
    set t2 := pd c (pd a (fun z => h z d b)) (stdEdgeParam 0 y)
    set t3 := pd d (pd b (fun z => h z c a)) (stdEdgeParam 0 y)
    set t4 := pd d (pd a (fun z => h z c b)) (stdEdgeParam 0 y)
    have htri : |t1 - t2 - t3 + t4| ≤ 4 * M := by
      have ha1 : |t1 - t2 - t3 + t4| ≤ |t1 - t2 - t3| + |t4| := abs_add_le _ _
      have ha2 : |t1 - t2 - t3| ≤ |t1 - t2| + |t3| := abs_sub _ _
      have ha3 : |t1 - t2| ≤ |t1| + |t2| := abs_sub _ _
      linarith
    linarith
  have hRic_bd : ∀ (y : Fin 2 → ℝ) (b d : Fin 4),
      |linRicci h b d (stdEdgeParam 0 y)| ≤ 8 * (C / (1 + ‖y‖) ^ 3) := by
    intro y b d
    calc |linRicci h b d (stdEdgeParam 0 y)|
        ≤ ∑ a : Fin 4, |linRiemann h a b a d (stdEdgeParam 0 y)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin 4, 2 * (C / (1 + ‖y‖) ^ 3) :=
          Finset.sum_le_sum fun a _ => hRiem_bd y a b a d
      _ = 8 * (C / (1 + ‖y‖) ^ 3) := by simp; ring
  have hSc_bd : ∀ (y : Fin 2 → ℝ),
      |linScalarCurvature h (stdEdgeParam 0 y)| ≤ 32 * (C / (1 + ‖y‖) ^ 3) := by
    intro y
    have hdiag : linScalarCurvature h (stdEdgeParam 0 y) =
        ∑ b : Fin 4, minkowskiMat (d := 4) b b * linRicci h b b (stdEdgeParam 0 y) := by
      unfold linScalarCurvature
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single b]
      · intro d _ hdb; rw [minkowskiMat_offdiag (Ne.symm hdb), zero_mul]
      · simp
    rw [hdiag]
    calc |∑ b : Fin 4, minkowskiMat (d := 4) b b * linRicci h b b (stdEdgeParam 0 y)|
        ≤ ∑ b : Fin 4, |minkowskiMat (d := 4) b b * linRicci h b b (stdEdgeParam 0 y)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : Fin 4, 8 * (C / (1 + ‖y‖) ^ 3) := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [abs_mul]
          have hη : |minkowskiMat (d := 4) b b| = 1 := by
            fin_cases b <;> simp [minkowskiMat, minkowskiDiag]
          rw [hη, one_mul]
          exact hRic_bd y b b
      _ = 32 * (C / (1 + ‖y‖) ^ 3) := by simp; ring
  have hEin_bd : ∀ n : ℕ,
      ‖linEinstein h 0 0 (stdEdgeParam 0 ![(n : ℝ), 0])‖ ≤ 24 * C / (1 + (n : ℝ)) := by
    intro n
    rw [Real.norm_eq_abs, linEinstein]
    have hnorm_y : (n : ℝ) ≤ ‖(![(n : ℝ), 0] : Fin 2 → ℝ)‖ := by
      simpa using norm_le_pi_norm (![(n : ℝ), 0] : Fin 2 → ℝ) 0
    have h1n : (1 : ℝ) + (n : ℝ) ≤ 1 + ‖(![(n : ℝ), 0] : Fin 2 → ℝ)‖ := by linarith
    have h1n_pos : (0 : ℝ) < 1 + (n : ℝ) := by positivity
    have hcube : (1 + (n : ℝ)) ≤ (1 + ‖(![(n : ℝ), 0] : Fin 2 → ℝ)‖) ^ 3 := by
      have hge1 : (1 : ℝ) ≤ 1 + ‖(![(n : ℝ), 0] : Fin 2 → ℝ)‖ := by linarith [norm_nonneg (![(n : ℝ), 0] : Fin 2 → ℝ)]
      nlinarith [sq_nonneg (1 + ‖(![(n : ℝ), 0] : Fin 2 → ℝ)‖)]
    have hdiv : C / (1 + ‖(![(n : ℝ), 0] : Fin 2 → ℝ)‖) ^ 3 ≤ C / (1 + (n : ℝ)) :=
      div_le_div_of_nonneg_left hC0 h1n_pos hcube
    have hη0 : minkowskiMat (d := 4) 0 0 = -1 := by simp [minkowskiMat, minkowskiDiag]
    rw [hη0]
    have htri : |linRicci h 0 0 (stdEdgeParam 0 ![(n : ℝ), 0]) -
        linScalarCurvature h (stdEdgeParam 0 ![(n : ℝ), 0]) / 2 * (-1)| ≤
        |linRicci h 0 0 (stdEdgeParam 0 ![(n : ℝ), 0])| +
        |linScalarCurvature h (stdEdgeParam 0 ![(n : ℝ), 0])| / 2 := by
      have heq : linRicci h 0 0 (stdEdgeParam 0 ![(n : ℝ), 0]) -
          linScalarCurvature h (stdEdgeParam 0 ![(n : ℝ), 0]) / 2 * (-1) =
          linRicci h 0 0 (stdEdgeParam 0 ![(n : ℝ), 0]) +
          linScalarCurvature h (stdEdgeParam 0 ![(n : ℝ), 0]) / 2 := by ring
      rw [heq]
      calc |linRicci h 0 0 (stdEdgeParam 0 ![(n : ℝ), 0]) +
            linScalarCurvature h (stdEdgeParam 0 ![(n : ℝ), 0]) / 2|
          ≤ |linRicci h 0 0 (stdEdgeParam 0 ![(n : ℝ), 0])| +
            |linScalarCurvature h (stdEdgeParam 0 ![(n : ℝ), 0]) / 2| := abs_add_le _ _
        _ = |linRicci h 0 0 (stdEdgeParam 0 ![(n : ℝ), 0])| +
            |linScalarCurvature h (stdEdgeParam 0 ![(n : ℝ), 0])| / 2 := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hr := hRic_bd ![(n : ℝ), 0] 0 0
    have hs := hSc_bd ![(n : ℝ), 0]
    linarith [show 24 * (C / (1 + (n : ℝ))) = 24 * C / (1 + (n : ℝ)) by ring]
  have hlim : Tendsto (fun n : ℕ => 24 * C / (1 + (n : ℝ))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => (1 + (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul (24 * C)
  exact squeeze_zero_norm hEin_bd hlim

theorem linearized_einstein_iff_poincare_edge_integrals
    {h T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth univ h) (hsymm : ∀ x, (h x)ᵀ = h x)
    (hT : Smooth univ T) (hTsymm : ∀ x, (T x)ᵀ = T x)
    (hcons : ∀ x, ∀ ν : Fin 4, flatDiv T ν x = 0) (c : ℝ)
    (hh_int : ∀ g : PoincareCover,
      Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (linRicciMatrix h (poincareEdgeParam g z.1 z.2))
          (poincareNullDir g) (poincareNullDir g)))
    (hT_int : ∀ g : PoincareCover,
      Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (T (poincareEdgeParam g z.1 z.2))
          (poincareNullDir g) (poincareNullDir g)))
    (hdecay : ∃ seq : ℕ → MinkowskiSpace,
      Tendsto (fun n => linEinstein h 0 0 (seq n)) atTop (𝓝 0) ∧
      Tendsto (fun n => T (seq n) 0 0) atTop (𝓝 0)) :
    (∀ x, linEinsteinMatrix h x = c • T x) ↔
      (∀ g : PoincareCover, ∀ s : ℝ,
        ∫ y : Fin 2 → ℝ,
          quad (linRicciMatrix h (poincareEdgeParam g s y) -
            c • T (poincareEdgeParam g s y))
            (poincareNullDir g) (poincareNullDir g) = 0) := by
  constructor
  · intro hE g s
    have hnull_pt := (linearized_einstein_iff_null_of_conservation_and_decay hh hsymm hT hTsymm
      hcons c hdecay).mp hE
    have hdir_null : lorentzInner (poincareNullDir g) (poincareNullDir g) = 0 :=
      (poincareEdgeParam_tangent_orthonormal g).1
    have hzero : (fun y : Fin 2 → ℝ =>
        quad (linRicciMatrix h (poincareEdgeParam g s y) - c • T (poincareEdgeParam g s y))
          (poincareNullDir g) (poincareNullDir g)) = fun _ => 0 := by
      ext y
      simp only [quad, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
      rw [← quad, ← quad, hnull_pt _ _ hdir_null, sub_self]
    rw [hzero, integral_zero]
  · intro hplanes
    have hT_cont : Continuous T := by
      refine continuous_pi fun a => continuous_pi fun b => ?_
      exact continuousOn_univ.mp (hT a b).continuousOn
    have hnull := linRicci_sub_stress_null_of_edge_integrals_zero hh hT_cont c hh_int hT_int
      (fun g => hplanes g 0)
    exact linearized_einstein_of_null_and_decay hh hsymm hT hTsymm hcons c hnull hdecay

theorem linearized_einstein_iff_poincare_edge_integral_eq
    {h T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth univ h) (hsymm : ∀ x, (h x)ᵀ = h x)
    (hT : Smooth univ T) (hTsymm : ∀ x, (T x)ᵀ = T x)
    (hcons : ∀ x, ∀ ν : Fin 4, flatDiv T ν x = 0) (c : ℝ)
    (hh_int : ∀ g : PoincareCover,
      Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (linRicciMatrix h (poincareEdgeParam g z.1 z.2))
          (poincareNullDir g) (poincareNullDir g)))
    (hT_int : ∀ g : PoincareCover,
      Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (T (poincareEdgeParam g z.1 z.2))
          (poincareNullDir g) (poincareNullDir g)))
    (hh_plane_int : ∀ g : PoincareCover,
      Integrable (fun y : Fin 2 → ℝ =>
        quad (linRicciMatrix h (poincareEdgeParam g 0 y))
          (poincareNullDir g) (poincareNullDir g)))
    (hT_plane_int : ∀ g : PoincareCover,
      Integrable (fun y : Fin 2 → ℝ =>
        quad (T (poincareEdgeParam g 0 y))
          (poincareNullDir g) (poincareNullDir g)))
    (hdecay : ∃ seq : ℕ → MinkowskiSpace,
      Tendsto (fun n => linEinstein h 0 0 (seq n)) atTop (𝓝 0) ∧
      Tendsto (fun n => T (seq n) 0 0) atTop (𝓝 0)) :
    (∀ x, linEinsteinMatrix h x = c • T x) ↔
      (∀ g : PoincareCover, ∀ s : ℝ,
        ∫ y : Fin 2 → ℝ,
          quad (linRicciMatrix h (poincareEdgeParam g s y))
            (poincareNullDir g) (poincareNullDir g) =
        c * ∫ y : Fin 2 → ℝ,
          quad (T (poincareEdgeParam g s y))
            (poincareNullDir g) (poincareNullDir g)) := by
  constructor
  · intro hE g s
    have hnull_pt := (linearized_einstein_iff_null_of_conservation_and_decay hh hsymm hT hTsymm
      hcons c hdecay).mp hE
    have hdir_null : lorentzInner (poincareNullDir g) (poincareNullDir g) = 0 :=
      (poincareEdgeParam_tangent_orthonormal g).1
    have hfun : (fun y : Fin 2 → ℝ =>
        quad (linRicciMatrix h (poincareEdgeParam g s y))
          (poincareNullDir g) (poincareNullDir g)) =
        fun y => c * quad (T (poincareEdgeParam g s y))
          (poincareNullDir g) (poincareNullDir g) := by
      ext y
      exact hnull_pt _ _ hdir_null
    rw [hfun, integral_const_mul]
  · intro hplanes
    have hT_cont : Continuous T := by
      refine continuous_pi fun a => continuous_pi fun b => ?_
      exact continuousOn_univ.mp (hT a b).continuousOn
    have hnull := linRicci_eq_stress_null_of_edge_integral_eq hh hT_cont c hh_int hT_int
      hh_plane_int hT_plane_int (fun g => hplanes g 0)
    exact linearized_einstein_of_null_and_decay hh hsymm hT hTsymm hcons c hnull hdecay

end NullToLinearizedEinstein

section Witnesses

def gaussScalar4 (x : MinkowskiSpace) : ℝ :=
  Real.exp (-(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2))

def gaussConformalPerturbation (x : MinkowskiSpace) : Matrix (Fin 4) (Fin 4) ℝ :=
  gaussScalar4 x • minkowskiMat (d := 4)

theorem tilted_spacelike_plane_and_rotated_null_witness :
    let W : Submodule ℝ MinkowskiSpace :=
      Submodule.span ℝ ({![2, 2, 1, 0], ![-3, -3, 0, 1]} : Set MinkowskiSpace)
    let P : Set MinkowskiSpace := (fun w => (7 : ℝ) • stdNullVec + w) '' (W : Set MinkowskiSpace)
    Module.finrank ℝ W = 2 ∧
      (∀ w ∈ W, lorentzInner stdNullVec w = 0) ∧
      (∀ w ∈ W, w ≠ 0 → 0 < lorentzInner w w) ∧
      (∃ g : PoincareCover,
        poincareNullDir g = stdNullVec ∧
        poincareActOnRegion g stdEdgePlane = P ∧
        ∀ s : ℝ, P ≠ stdEdgePlaneAt s) ∧
      lorentzInner ![5, 3, 4, 0] ![5, 3, 4, 0] = 0 ∧
      (0 : ℝ) < (![5, 3, 4, 0] : MinkowskiSpace) 0 ∧
      (∃ A : SL2C, lorentzAction (sl2c_to_lorentz A) stdNullVec = ![5, 3, 4, 0]) := by
  intro W P
  let v : Fin 2 → MinkowskiSpace := ![![2, 2, 1, 0], ![-3, -3, 0, 1]]
  have hv_span : Submodule.span ℝ (Set.range v) = W := by
    congr 1
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff, v]
    tauto
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h2 := congrFun hc 2
    have h3 := congrFun hc 3
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, mul_one, mul_zero, add_zero, zero_add] at h2 h3
    intro i
    fin_cases i <;> assumption
  have hdim : Module.finrank ℝ W = 2 := by
    rw [← hv_span, finrank_span_eq_card hv_li, Fintype.card_fin]
  have hW_orth : ∀ w ∈ W, lorentzInner stdNullVec w = 0 := by
    intro w hw
    rw [← hv_span, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨c, rfl⟩ := hw
    rw [lorentzInner_expand]
    simp [Fin.sum_univ_two, stdNullVec, v]
  have hW_space : ∀ w ∈ W, w ≠ 0 → 0 < lorentzInner w w := by
    intro w hw hne
    rw [← hv_span, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨c, rfl⟩ := hw
    rw [lorentzInner_expand]
    have hval : -(∑ i : Fin 2, c i • v i) 0 * (∑ i : Fin 2, c i • v i) 0 +
        (∑ i : Fin 2, c i • v i) 1 * (∑ i : Fin 2, c i • v i) 1 +
        (∑ i : Fin 2, c i • v i) 2 * (∑ i : Fin 2, c i • v i) 2 +
        (∑ i : Fin 2, c i • v i) 3 * (∑ i : Fin 2, c i • v i) 3 =
        c 0 ^ 2 + c 1 ^ 2 := by
      simp [Fin.sum_univ_two, v]
      ring
    have hne_c : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hne
      ext i
      simp [Fin.sum_univ_two, hboth.1, hboth.2]
    rcases hne_c with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (c 1), hval]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (c 0), hval]
  have hq : (7 : ℝ) • stdNullVec ∈ nullHyperplane 0 stdNullVec := by
    simp [nullHyperplane, lorentzInner_expand, stdNullVec]
  obtain ⟨g, hg_dir, hg_edge, -, -⟩ :=
    exists_poincare_wedge_of_spacelike_plane_in_nullHyperplane 0 stdNullVec ((7 : ℝ) • stdNullVec)
      (by simp [lorentzInner_expand, stdNullVec]) (by simp [stdNullVec]) hq W hdim hW_orth hW_space
  have hP_ne : ∀ s : ℝ, P ≠ stdEdgePlaneAt s := by
    intro s hEq
    have h7 : (7 : ℝ) • stdNullVec ∈ P := ⟨0, W.zero_mem, by simp⟩
    have h9 : (7 : ℝ) • stdNullVec + ![2, 2, 1, 0] ∈ P :=
      ⟨![2, 2, 1, 0], Submodule.subset_span (by simp), rfl⟩
    rw [hEq] at h7 h9
    have hs7 : ((7 : ℝ) • stdNullVec) 0 = s := h7.1
    have hs9 : ((7 : ℝ) • stdNullVec + (![2, 2, 1, 0] : MinkowskiSpace)) 0 = s := h9.1
    simp [stdNullVec] at hs7 hs9
    linarith
  have h5_null : lorentzInner ![5, 3, 4, 0] ![5, 3, 4, 0] = 0 := by
    rw [lorentzInner_expand]; norm_num
  have h5_fut : (0 : ℝ) < (![5, 3, 4, 0] : MinkowskiSpace) 0 := by norm_num
  exact ⟨hdim, hW_orth, hW_space, ⟨g, hg_dir, hg_edge, hP_ne⟩, h5_null, h5_fut,
    exists_sl2c_maps_stdNullVec ![5, 3, 4, 0] h5_null h5_fut⟩

theorem null_containing_plane_not_poincare_edge_control :
    let W : Submodule ℝ MinkowskiSpace :=
      Submodule.span ℝ ({stdNullVec, Pi.single 2 (1 : ℝ)} : Set MinkowskiSpace)
    Module.finrank ℝ W = 2 ∧
      (∀ w ∈ W, lorentzInner stdNullVec w = 0) ∧
      ¬ (∀ w ∈ W, w ≠ 0 → 0 < lorentzInner w w) ∧
      ¬ ∃ g : PoincareCover, poincareActOnRegion g stdEdgePlane = (W : Set MinkowskiSpace) := by
  intro W
  let v : Fin 2 → MinkowskiSpace := ![stdNullVec, Pi.single 2 (1 : ℝ)]
  have hv_span : Submodule.span ℝ (Set.range v) = W := by
    congr 1
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff, v]
    tauto
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congrFun hc 0
    have h2 := congrFun hc 2
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v,
      stdNullVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Pi.single_apply, Fin.reduceEq, ite_false, ite_true,
      mul_one, mul_zero, add_zero, zero_add] at h0 h2
    intro i
    fin_cases i <;> assumption
  have hdim : Module.finrank ℝ W = 2 := by
    rw [← hv_span, finrank_span_eq_card hv_li, Fintype.card_fin]
  have hW_orth : ∀ w ∈ W, lorentzInner stdNullVec w = 0 := by
    intro w hw
    rw [← hv_span, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨c, rfl⟩ := hw
    rw [lorentzInner_expand]
    simp [Fin.sum_univ_two, stdNullVec, v]
  have hnot_space : ¬ (∀ w ∈ W, w ≠ 0 → 0 < lorentzInner w w) := by
    intro hsp
    have hmem : stdNullVec ∈ W := Submodule.subset_span (by simp)
    have hne : stdNullVec ≠ 0 := by
      intro h
      have := congrFun h 0
      simp [stdNullVec] at this
    have hpos := hsp stdNullVec hmem hne
    have hz : lorentzInner stdNullVec stdNullVec = 0 := by simp [lorentzInner_expand, stdNullVec]
    linarith
  have hnot_edge : ¬ ∃ g : PoincareCover, poincareActOnRegion g stdEdgePlane = (W : Set MinkowskiSpace) := by
    rintro ⟨⟨a, A⟩, hg⟩
    have h0_in : (0 : MinkowskiSpace) ∈ poincareActOnRegion (a, A) stdEdgePlane := by
      rw [hg]; exact W.zero_mem
    have hk_in : stdNullVec ∈ poincareActOnRegion (a, A) stdEdgePlane := by
      rw [hg]; exact Submodule.subset_span (by simp)
    rcases h0_in with ⟨x₀, hx₀, hx₀_eq⟩
    rcases hk_in with ⟨x₁, hx₁, hx₁_eq⟩
    dsimp only at hx₀_eq hx₁_eq
    have hdiff : stdNullVec = lorentzAction (sl2c_to_lorentz A) (x₁ - x₀) := by
      rw [lorentzAction_sub]
      calc stdNullVec = stdNullVec - 0 := (sub_zero _).symm
        _ = (lorentzAction (sl2c_to_lorentz A) x₁ + a) -
            (lorentzAction (sl2c_to_lorentz A) x₀ + a) := by rw [← hx₁_eq, ← hx₀_eq]
        _ = lorentzAction (sl2c_to_lorentz A) x₁ - lorentzAction (sl2c_to_lorentz A) x₀ := by abel
    have hinner : lorentzInner (x₁ - x₀) (x₁ - x₀) = 0 := by
      have h1 := lorentzAction_preserves_lorentzInner (sl2c_to_lorentz A) (x₁ - x₀) (x₁ - x₀)
      rw [← hdiff] at h1
      rw [← h1]
      simp [lorentzInner_expand, stdNullVec]
    rw [lorentzInner_expand] at hinner
    have hd0 : (x₁ - x₀) 0 = 0 := by simp [hx₁.1, hx₀.1]
    have hd1 : (x₁ - x₀) 1 = 0 := by simp [hx₁.2, hx₀.2]
    rw [hd0, hd1] at hinner
    have hd2 : (x₁ - x₀) 2 = 0 := by nlinarith [sq_nonneg ((x₁ - x₀) 2), sq_nonneg ((x₁ - x₀) 3)]
    have hd3 : (x₁ - x₀) 3 = 0 := by nlinarith [sq_nonneg ((x₁ - x₀) 2), sq_nonneg ((x₁ - x₀) 3)]
    have hxz : x₁ - x₀ = 0 := by ext i; fin_cases i <;> assumption
    rw [hxz, lorentzAction, Matrix.mulVec_zero] at hdiff
    have h10 := congrFun hdiff 0
    simp [stdNullVec] at h10
  exact ⟨hdim, hW_orth, hnot_space, hnot_edge⟩

private theorem contDiff_gaussScalar4 : ContDiff ℝ ∞ gaussScalar4 := by
  have hp : ∀ i : Fin 4, ContDiff ℝ ∞ (fun x : MinkowskiSpace => x i) := fun i =>
    (ContinuousLinearMap.proj i : MinkowskiSpace →L[ℝ] ℝ).contDiff
  exact Real.contDiff_exp.comp
    (((((hp 0).pow 2).add ((hp 1).pow 2)).add ((hp 2).pow 2)).add ((hp 3).pow 2)).neg

private theorem pd_gaussScalar4 (a : Fin 4) (x : MinkowskiSpace) :
    pd a gaussScalar4 x = -2 * x a * gaussScalar4 x := by
  have hcoord : ∀ i : Fin 4, HasFDerivAt (fun y : MinkowskiSpace => y i ^ 2)
      ((2 * x i) • (ContinuousLinearMap.proj i : MinkowskiSpace →L[ℝ] ℝ)) x := fun i => by
    have h1 := (ContinuousLinearMap.proj i : MinkowskiSpace →L[ℝ] ℝ).hasFDerivAt (x := x)
    simpa [pow_two, mul_comm, mul_assoc] using h1.pow 2
  have hsum := (((hcoord 0).add (hcoord 1)).add (hcoord 2)).add (hcoord 3)
  have hexp := hsum.neg.exp
  have hfg : fderiv ℝ gaussScalar4 x =
      gaussScalar4 x •
        -((2 * x 0) • (ContinuousLinearMap.proj 0 : MinkowskiSpace →L[ℝ] ℝ) +
          (2 * x 1) • (ContinuousLinearMap.proj 1 : MinkowskiSpace →L[ℝ] ℝ) +
          (2 * x 2) • (ContinuousLinearMap.proj 2 : MinkowskiSpace →L[ℝ] ℝ) +
          (2 * x 3) • (ContinuousLinearMap.proj 3 : MinkowskiSpace →L[ℝ] ℝ)) := hexp.fderiv
  rw [pd, hfg]
  change gaussScalar4 x *
    (-((2 * x 0 * (Pi.single a (1 : ℝ) : MinkowskiSpace) 0 +
        2 * x 1 * (Pi.single a (1 : ℝ) : MinkowskiSpace) 1) +
        2 * x 2 * (Pi.single a (1 : ℝ) : MinkowskiSpace) 2 +
        2 * x 3 * (Pi.single a (1 : ℝ) : MinkowskiSpace) 3)) = _
  fin_cases a <;> simp <;> ring

private theorem pd2_gaussScalar4 (a b : Fin 4) (x : MinkowskiSpace) :
    pd a (pd b gaussScalar4) x =
      (-2 * (if a = b then (1 : ℝ) else 0) + 4 * x a * x b) * gaussScalar4 x := by
  have h1 : pd b gaussScalar4 = fun y => (-2 * y b) * gaussScalar4 y := by
    ext y; rw [pd_gaussScalar4]
  rw [h1]
  have hdx : DifferentiableAt ℝ (fun y : MinkowskiSpace => -2 * y b) x :=
    ((ContinuousLinearMap.proj b : MinkowskiSpace →L[ℝ] ℝ).differentiableAt).const_mul (-2)
  have hdg : DifferentiableAt ℝ gaussScalar4 x :=
    (contDiff_gaussScalar4.differentiable (by simp) x)
  rw [pd_mul hdx hdg, pd_gaussScalar4]
  have hpx : pd a (fun y : MinkowskiSpace => -2 * y b) x = -2 * (if a = b then (1 : ℝ) else 0) := by
    have hproj_diff : DifferentiableAt ℝ (fun y : MinkowskiSpace => y b) x :=
      (ContinuousLinearMap.proj b : MinkowskiSpace →L[ℝ] ℝ).differentiableAt
    rw [pd_const_mul (-2) hproj_diff]
    have hpb : pd a (fun y : MinkowskiSpace => y b) x = if a = b then (1 : ℝ) else 0 := by
      have hfp : fderiv ℝ (fun y : MinkowskiSpace => y b) x =
          (ContinuousLinearMap.proj b : MinkowskiSpace →L[ℝ] ℝ) :=
        (ContinuousLinearMap.proj b : MinkowskiSpace →L[ℝ] ℝ).hasFDerivAt.fderiv
      rw [pd, hfp]
      change (Pi.single a (1 : ℝ) : MinkowskiSpace) b = _
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Ne.symm hab]
    rw [hpb]
  rw [hpx]
  ring

private theorem linRicci_conformal {Φ : MinkowskiSpace → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (b d : Fin 4) (x : MinkowskiSpace) :
    linRicci (fun y => Φ y • minkowskiMat (d := 4)) b d x =
      -(1 / 2) * minkowskiMat (d := 4) b d * flatDalembertian Φ x - pd b (pd d Φ) x := by
  let h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ := fun y => Φ y • minkowskiMat (d := 4)
  have hh : Smooth univ h := fun i j => (hΦ.mul contDiff_const).contDiffOn
  have hsymm : ∀ y ∈ (univ : Set MinkowskiSpace), (h y)ᵀ = h y := fun y _ => by
    ext i j; simp [h, minkowskiMat, minkowskiDiag_symm]
  have htr : ∀ y, metricTraceFlat h y = 4 * Φ y := fun y => by
    rw [metricTraceFlat_eq_diag]
    simp only [h, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four, minkowskiMat, Matrix.of_apply,
      minkowskiDiag, ↓reduceIte, Fin.reduceEq]
    ring
  have hrev : ∀ y, traceReversed h y = (-Φ y) • minkowskiMat (d := 4) := fun y => by
    ext i j
    simp only [traceReversed, h, htr y, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hlor : ∀ a y, lorenzDiv h a y = -pd a Φ y := fun a y => by
    rw [lorenzDiv_eq_diag]
    have hd : ∀ c : Fin 4, pd c (fun z => traceReversed h z c a) y =
        -minkowskiMat (d := 4) c a * pd c Φ y := fun c => by
      have hfun : (fun z => traceReversed h z c a) = fun z => (-minkowskiMat (d := 4) c a) * Φ z := by
        ext z; rw [hrev z]; simp [Matrix.smul_apply, smul_eq_mul]; ring
      rw [hfun, pd_const_mul _ (hΦ.differentiable (by simp) y)]
    simp only [hd]
    rw [Finset.sum_eq_single a]
    · have := minkowskiMat_diag_mul a
      linear_combination -(pd a Φ y) * this
    · intro c _ hca
      rw [minkowskiMat_offdiag hca, neg_zero, zero_mul, mul_zero]
    · simp
  have hpd_lor : ∀ u v, pd u (lorenzDiv h v) x = -pd u (pd v Φ) x := fun u v => by
    have hfun : lorenzDiv h v = fun y => (-1 : ℝ) * pd v Φ y := by
      ext y; rw [hlor v y]; ring
    rw [hfun, pd_const_mul (-1) (differentiableAt_of_smoothOn isOpen_univ
      (smooth_pd isOpen_univ hΦ.contDiffOn v) (mem_univ x))]
    ring
  have hbox : flatDalembertian (fun y => h y b d) x = minkowskiMat (d := 4) b d * flatDalembertian Φ x := by
    unfold flatDalembertian
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : pd a (fun y => h y b d) = fun y => minkowskiMat (d := 4) b d * pd a Φ y := by
      ext y
      have hfun : (fun z => h z b d) = fun z => minkowskiMat (d := 4) b d * Φ z := by
        ext z; simp [h, Matrix.smul_apply, smul_eq_mul, mul_comm]
      rw [hfun, pd_const_mul _ (hΦ.differentiable (by simp) y)]
    rw [h1, pd_const_mul _ (differentiableAt_of_smoothOn isOpen_univ
      (smooth_pd isOpen_univ hΦ.contDiffOn a) (mem_univ x))]
    ring
  rw [linRicci_eq_dalembertian_add_lorenz isOpen_univ hh hsymm (mem_univ x) b d, hbox,
    hpd_lor b d, hpd_lor d b, pd_comm isOpen_univ hΦ.contDiffOn (mem_univ x) d b]
  ring

private theorem linEinstein_conformal {Φ : MinkowskiSpace → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (b d : Fin 4) (x : MinkowskiSpace) :
    linEinstein (fun y => Φ y • minkowskiMat (d := 4)) b d x =
      minkowskiMat (d := 4) b d * flatDalembertian Φ x - pd b (pd d Φ) x := by
  have hR : linScalarCurvature (fun y => Φ y • minkowskiMat (d := 4)) x =
      -3 * flatDalembertian Φ x := by
    unfold linScalarCurvature
    have hdiag : ∀ a : Fin 4, ∑ e : Fin 4,
        minkowskiMat (d := 4) a e * linRicci (fun y => Φ y • minkowskiMat (d := 4)) a e x =
        minkowskiMat (d := 4) a a * linRicci (fun y => Φ y • minkowskiMat (d := 4)) a a x := fun a => by
      rw [Finset.sum_eq_single a]
      · intro e _ hea; rw [minkowskiMat_offdiag (Ne.symm hea), zero_mul]
      · simp
    rw [Finset.sum_congr rfl fun a _ => hdiag a]
    simp only [linRicci_conformal hΦ, mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ a : Fin 4, minkowskiMat (d := 4) a a *
        (-(1 / 2) * minkowskiMat (d := 4) a a * flatDalembertian Φ x) =
        -2 * flatDalembertian Φ x := by
      simp only [Fin.sum_univ_four, minkowskiMat, Matrix.of_apply, minkowskiDiag, ↓reduceIte,
        Fin.reduceEq]
      ring
    rw [h1]
    change -2 * flatDalembertian Φ x - flatDalembertian Φ x = _
    ring
  rw [linEinstein, linRicci_conformal hΦ, hR]
  ring

private theorem exp_neg_half_dom (t : ℝ) :
    (1 + t) * Real.exp (-t) ≤ 2 * Real.exp (-(t / 2)) := by
  have h1 : t / 2 + 1 ≤ Real.exp (t / 2) := Real.add_one_le_exp (t / 2)
  have h2 : 1 + t ≤ 2 * Real.exp (t / 2) := by linarith
  have hexp : Real.exp (-t) = Real.exp (-(t / 2)) * Real.exp (-(t / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hcancel : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc (1 + t) * Real.exp (-t)
      ≤ (2 * Real.exp (t / 2)) * (Real.exp (-(t / 2)) * Real.exp (-(t / 2))) := by
        rw [← hexp]
        exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = 2 * (Real.exp (t / 2) * Real.exp (-(t / 2))) * Real.exp (-(t / 2)) := by ring
    _ = 2 * Real.exp (-(t / 2)) := by rw [hcancel, mul_one]

private theorem gauss_poly_bound (x : MinkowskiSpace) :
    (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) * gaussScalar4 x ≤
      2 * Real.exp (-(1 / 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) := by
  have h := exp_neg_half_dom (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)
  have heq : -((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) / 2) =
      -(1 / 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by ring
  simpa only [gaussScalar4, heq] using h

private theorem lorentz_sq_coercive (Λ : RestrictedLorentzGroup) :
    ∃ α : ℝ, 0 < α ∧ ∀ v : MinkowskiSpace,
      α * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) ≤
        lorentzAction Λ v 0 ^ 2 + lorentzAction Λ v 1 ^ 2 +
        lorentzAction Λ v 2 ^ 2 + lorentzAction Λ v 3 ^ 2 := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := (Λ⁻¹).val
  let K : ℝ := (∑ i : Fin 4, ∑ j : Fin 4, M i j ^ 2) + 1
  have hK : 0 < K := by
    have : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, M i j ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    linarith
  refine ⟨K⁻¹, inv_pos.mpr hK, fun v => ?_⟩
  let w := lorentzAction Λ v
  have hv : v = M *ᵥ w := (lorentzAction_inv_apply Λ v).symm
  have hrow : ∀ i : Fin 4, v i ^ 2 ≤
      (∑ j : Fin 4, M i j ^ 2) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) := by
    intro i
    have hvi : v i = M i 0 * w 0 + M i 1 * w 1 + M i 2 * w 2 + M i 3 * w 3 := by
      have := congrFun hv i
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using this
    rw [hvi, Fin.sum_univ_four]
    nlinarith [sq_nonneg (M i 0 * w 1 - M i 1 * w 0), sq_nonneg (M i 0 * w 2 - M i 2 * w 0),
      sq_nonneg (M i 0 * w 3 - M i 3 * w 0), sq_nonneg (M i 1 * w 2 - M i 2 * w 1),
      sq_nonneg (M i 1 * w 3 - M i 3 * w 1), sq_nonneg (M i 2 * w 3 - M i 3 * w 2)]
  have hsum : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 ≤
      K * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) := by
    have h1 := add_le_add (add_le_add (add_le_add (hrow 0) (hrow 1)) (hrow 2)) (hrow 3)
    have hKsum : (∑ j : Fin 4, M 0 j ^ 2) + (∑ j : Fin 4, M 1 j ^ 2) +
        (∑ j : Fin 4, M 2 j ^ 2) + (∑ j : Fin 4, M 3 j ^ 2) ≤ K := by
      simp only [K, Fin.sum_univ_four]; linarith
    have hwnn : 0 ≤ w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := by positivity
    nlinarith
  rw [inv_mul_le_iff₀ hK]
  exact hsum

private theorem integrable_gauss_prod2 {β : ℝ} (hβ : 0 < β) :
    Integrable (fun y : Fin 2 → ℝ => ∏ i : Fin 2, Real.exp (-β * y i ^ 2)) volume :=
  Integrable.fin_nat_prod (n := 2) (E := fun _ => ℝ) (μ := fun _ => (volume : Measure ℝ))
    (f := fun _ u => Real.exp (-β * u ^ 2)) (fun _ => integrable_exp_neg_mul_sq hβ)

private theorem integrable_gauss_prod3 {β : ℝ} (hβ : 0 < β) :
    Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
      Real.exp (-β * z.1 ^ 2) * ∏ i : Fin 2, Real.exp (-β * z.2 i ^ 2)) volume := by
  rw [Measure.volume_eq_prod]
  exact Integrable.mul_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Fin 2 → ℝ)))
    (f := fun u : ℝ => Real.exp (-β * u ^ 2))
    (g := fun y : Fin 2 → ℝ => ∏ i : Fin 2, Real.exp (-β * y i ^ 2))
    (integrable_exp_neg_mul_sq hβ) (integrable_gauss_prod2 hβ)

private theorem integrable_gauss_half_3d (g : PoincareCover) :
    Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
      let x := poincareEdgeParam g z.1 z.2
      Real.exp (-(1 / 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2))) := by
  obtain ⟨α, hα, hcoerc⟩ := lorentz_sq_coercive (sl2c_to_lorentz g.2)
  set B : ℝ := g.1 0 ^ 2 + g.1 1 ^ 2 + g.1 2 ^ 2 + g.1 3 ^ 2
  let β : ℝ := α / 4
  have hβ : 0 < β := by positivity
  have hdom : Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
      Real.exp (B / 2) * (Real.exp (-β * z.1 ^ 2) * ∏ i : Fin 2, Real.exp (-β * z.2 i ^ 2)))
      volume :=
    (integrable_gauss_prod3 hβ).const_mul (Real.exp (B / 2))
  have hcont : Continuous (fun z : ℝ × (Fin 2 → ℝ) =>
      let x := poincareEdgeParam g z.1 z.2
      Real.exp (-(1 / 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2))) := by
    have hp := continuous_poincareEdgeParam g
    have hc : ∀ i : Fin 4, Continuous (fun z : ℝ × (Fin 2 → ℝ) => poincareEdgeParam g z.1 z.2 i) :=
      fun i => (continuous_apply i).comp hp
    exact Real.continuous_exp.comp
      (continuous_const.mul (((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)).add ((hc 3).pow 2)))
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  let v := stdEdgeParam z.1 z.2
  let w := lorentzAction (sl2c_to_lorentz g.2) v
  have hsq_add : ∀ a b : ℝ, a ^ 2 / 2 - b ^ 2 ≤ (a + b) ^ 2 := fun a b => by
    nlinarith [sq_nonneg (a + 2 * b)]
  have hx_lb : (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) / 2 - B ≤
      (poincareEdgeParam g z.1 z.2 0 ^ 2 + poincareEdgeParam g z.1 z.2 1 ^ 2 +
        poincareEdgeParam g z.1 z.2 2 ^ 2 + poincareEdgeParam g z.1 z.2 3 ^ 2) := by
    simp only [poincareEdgeParam, Pi.add_apply, B]
    linarith [hsq_add (w 0) (g.1 0), hsq_add (w 1) (g.1 1), hsq_add (w 2) (g.1 2), hsq_add (w 3) (g.1 3)]
  have hv_lb : α * (z.1 ^ 2 + z.2 0 ^ 2 + z.2 1 ^ 2) ≤
      w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := by
    have hc := hcoerc v
    have hv_eq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 2 * z.1 ^ 2 + z.2 0 ^ 2 + z.2 1 ^ 2 := by
      simp [v, stdEdgeParam]; ring
    rw [hv_eq] at hc
    nlinarith [sq_nonneg z.1]
  have hexp_eq : Real.exp (B / 2) *
      (Real.exp (-β * z.1 ^ 2) * ∏ i : Fin 2, Real.exp (-β * z.2 i ^ 2)) =
      Real.exp (B / 2 - β * (z.1 ^ 2 + z.2 0 ^ 2 + z.2 1 ^ 2)) := by
    simp only [Fin.prod_univ_two, ← Real.exp_add]
    congr 1; ring
  rw [hexp_eq]
  apply Real.exp_le_exp.mpr
  simp only [β]
  linarith

private theorem integrable_gauss_half_2d (g : PoincareCover) :
    Integrable (fun y : Fin 2 → ℝ =>
      let x := poincareEdgeParam g 0 y
      Real.exp (-(1 / 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2))) := by
  obtain ⟨α, hα, hcoerc⟩ := lorentz_sq_coercive (sl2c_to_lorentz g.2)
  set B : ℝ := g.1 0 ^ 2 + g.1 1 ^ 2 + g.1 2 ^ 2 + g.1 3 ^ 2
  let β : ℝ := α / 4
  have hβ : 0 < β := by positivity
  have hdom : Integrable (fun y : Fin 2 → ℝ =>
      Real.exp (B / 2) * ∏ i : Fin 2, Real.exp (-β * y i ^ 2)) volume :=
    (Integrable.fin_nat_prod fun _ => integrable_exp_neg_mul_sq hβ).const_mul (Real.exp (B / 2))
  have hcont : Continuous (fun y : Fin 2 → ℝ =>
      let x := poincareEdgeParam g 0 y
      Real.exp (-(1 / 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2))) := by
    have hp : Continuous (fun y : Fin 2 → ℝ => poincareEdgeParam g 0 y) :=
      (continuous_poincareEdgeParam g).comp (continuous_const.prodMk continuous_id)
    have hc : ∀ i : Fin 4, Continuous (fun y : Fin 2 → ℝ => poincareEdgeParam g 0 y i) :=
      fun i => (continuous_apply i).comp hp
    exact Real.continuous_exp.comp
      (continuous_const.mul (((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)).add ((hc 3).pow 2)))
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  let v := stdEdgeParam 0 y
  let w := lorentzAction (sl2c_to_lorentz g.2) v
  have hsq_add : ∀ a b : ℝ, a ^ 2 / 2 - b ^ 2 ≤ (a + b) ^ 2 := fun a b => by
    nlinarith [sq_nonneg (a + 2 * b)]
  have hx_lb : (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) / 2 - B ≤
      (poincareEdgeParam g 0 y 0 ^ 2 + poincareEdgeParam g 0 y 1 ^ 2 +
        poincareEdgeParam g 0 y 2 ^ 2 + poincareEdgeParam g 0 y 3 ^ 2) := by
    simp only [poincareEdgeParam, Pi.add_apply, B]
    linarith [hsq_add (w 0) (g.1 0), hsq_add (w 1) (g.1 1), hsq_add (w 2) (g.1 2), hsq_add (w 3) (g.1 3)]
  have hv_lb : α * (y 0 ^ 2 + y 1 ^ 2) ≤ w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := by
    have hc := hcoerc v
    have hv_eq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
      simp [v, stdEdgeParam]
    rwa [hv_eq] at hc
  have hexp_eq : Real.exp (B / 2) * ∏ i : Fin 2, Real.exp (-β * y i ^ 2) =
      Real.exp (B / 2 - β * (y 0 ^ 2 + y 1 ^ 2)) := by
    simp only [Fin.prod_univ_two, ← Real.exp_add]
    congr 1; ring
  rw [hexp_eq]
  apply Real.exp_le_exp.mpr
  simp only [β]
  linarith

private theorem coord_sq_le_sum_sq (x : MinkowskiSpace) (i : Fin 4) :
    x i ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  fin_cases i
  · change x 0 ^ 2 ≤ _; nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  · change x 1 ^ 2 ≤ _; nlinarith [sq_nonneg (x 0), sq_nonneg (x 2), sq_nonneg (x 3)]
  · change x 2 ^ 2 ≤ _; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 3)]
  · change x 3 ^ 2 ≤ _; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

theorem gaussConformal_nonvacuum_witness (G : ℝ) (hG : G ≠ 0) :
    let h := gaussConformalPerturbation
    let T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ :=
      fun x => (1 / (8 * Real.pi * G)) • linEinsteinMatrix h x
    Smooth univ h ∧ (∀ x, (h x)ᵀ = h x) ∧
      Smooth univ T ∧ (∀ x, (T x)ᵀ = T x) ∧
      (∀ x ν, flatDiv (linEinsteinMatrix h) ν x = 0) ∧
      (∀ x ν, flatDiv T ν x = 0) ∧
      linEinstein h 0 0 0 = 6 ∧
      quad (linRicciMatrix h 0) stdNullVec stdNullVec = 4 ∧
      (∃ C : ℝ, ∀ (y : Fin 2 → ℝ) (a b c d : Fin 4),
        |pd c (pd d (fun z => h z a b)) (stdEdgeParam 0 y)| ≤ C / (1 + ‖y‖) ^ 3) ∧
      (∀ g : PoincareCover,
        Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
          quad (linRicciMatrix h (poincareEdgeParam g z.1 z.2))
            (poincareNullDir g) (poincareNullDir g))) ∧
      (∀ g : PoincareCover,
        Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
          quad (T (poincareEdgeParam g z.1 z.2))
            (poincareNullDir g) (poincareNullDir g))) ∧
      (∀ g : PoincareCover,
        Integrable (fun y : Fin 2 → ℝ =>
          quad (linRicciMatrix h (poincareEdgeParam g 0 y))
            (poincareNullDir g) (poincareNullDir g))) ∧
      (∀ g : PoincareCover,
        Integrable (fun y : Fin 2 → ℝ =>
          quad (T (poincareEdgeParam g 0 y))
            (poincareNullDir g) (poincareNullDir g))) ∧
      (Tendsto (fun n : ℕ => linEinstein h 0 0 (stdEdgeParam 0 ![(n : ℝ), 0])) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ => T (stdEdgeParam 0 ![(n : ℝ), 0]) 0 0) atTop (𝓝 0)) ∧
      (∀ x, linEinsteinMatrix h x = (8 * Real.pi * G) • T x) := by
  intro h T
  have h8piG : 8 * Real.pi * G ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hG
  have hh : Smooth univ h := fun a b => (contDiff_gaussScalar4.mul contDiff_const).contDiffOn
  have hsymm : ∀ x, (h x)ᵀ = h x := fun x => by
    ext a b; simp [h, gaussConformalPerturbation, minkowskiMat, minkowskiDiag_symm]
  have hG_smooth : Smooth univ (linEinsteinMatrix h) := smooth_linEinsteinMatrix isOpen_univ hh
  have hT_smooth : Smooth univ T := fun a b => contDiffOn_const.mul (hG_smooth a b)
  have hT_symm : ∀ x, (T x)ᵀ = T x := fun x => by
    simp [T, Matrix.transpose_smul, linEinsteinMatrix_symm isOpen_univ hh (fun y _ => hsymm y) (mem_univ x)]
  have hbianchi : ∀ x ν, flatDiv (linEinsteinMatrix h) ν x = 0 := fun x ν =>
    linearized_contracted_bianchi isOpen_univ hh (fun y _ => hsymm y) (mem_univ x) ν
  have hT_cons : ∀ x ν, flatDiv T ν x = 0 := fun x ν => by
    change flatDiv (fun y => (1 / (8 * Real.pi * G)) • linEinsteinMatrix h y) ν x = 0
    rw [flatDiv_const_smul isOpen_univ hG_smooth (1 / (8 * Real.pi * G)) (mem_univ x) ν,
      hbianchi x ν, mul_zero]
  have hg_pos : ∀ z : MinkowskiSpace, 0 < gaussScalar4 z := fun z => Real.exp_pos _
  have hbox0 : flatDalembertian gaussScalar4 0 = -4 := by
    unfold flatDalembertian
    simp only [Fin.sum_univ_four, pd2_gaussScalar4, minkowskiMat, Matrix.of_apply, minkowskiDiag,
      gaussScalar4, Pi.zero_apply, ↓reduceIte, Fin.reduceEq]
    norm_num
  have hG00 : linEinstein h 0 0 0 = 6 := by
    change linEinstein (fun y => gaussScalar4 y • minkowskiMat (d := 4)) 0 0 0 = 6
    rw [linEinstein_conformal contDiff_gaussScalar4 0 0 0, hbox0, pd2_gaussScalar4]
    simp [minkowskiMat, minkowskiDiag, gaussScalar4]
    norm_num
  have hRic_null0 : quad (linRicciMatrix h 0) stdNullVec stdNullVec = 4 := by
    have h00 : linRicci h 0 0 0 = 0 := by
      change linRicci (fun y => gaussScalar4 y • minkowskiMat (d := 4)) 0 0 0 = 0
      rw [linRicci_conformal contDiff_gaussScalar4 0 0 0, hbox0, pd2_gaussScalar4]
      simp [minkowskiMat, minkowskiDiag, gaussScalar4]; norm_num
    have h01 : linRicci h 0 1 0 = 0 := by
      change linRicci (fun y => gaussScalar4 y • minkowskiMat (d := 4)) 0 1 0 = 0
      rw [linRicci_conformal contDiff_gaussScalar4 0 1 0, hbox0, pd2_gaussScalar4]
      simp [minkowskiMat, minkowskiDiag, gaussScalar4]
    have h10 : linRicci h 1 0 0 = 0 := by
      change linRicci (fun y => gaussScalar4 y • minkowskiMat (d := 4)) 1 0 0 = 0
      rw [linRicci_conformal contDiff_gaussScalar4 1 0 0, hbox0, pd2_gaussScalar4]
      simp [minkowskiMat, minkowskiDiag, gaussScalar4]
    have h11 : linRicci h 1 1 0 = 4 := by
      change linRicci (fun y => gaussScalar4 y • minkowskiMat (d := 4)) 1 1 0 = 4
      rw [linRicci_conformal contDiff_gaussScalar4 1 1 0, hbox0, pd2_gaussScalar4]
      simp [minkowskiMat, minkowskiDiag, gaussScalar4]; norm_num
    simp [quad, dotProduct, Matrix.mulVec, Fin.sum_univ_four, linRicciMatrix, stdNullVec,
      h00, h01, h10, h11]
  have hpd2_bd : ∃ C : ℝ, ∀ (y : Fin 2 → ℝ) (a b c d : Fin 4),
      |pd c (pd d (fun z => h z a b)) (stdEdgeParam 0 y)| ≤ C / (1 + ‖y‖) ^ 3 := by
    refine ⟨4096, fun y a b c d => ?_⟩
    have hpd_eq : pd c (pd d (fun z => h z a b)) (stdEdgeParam 0 y) =
        minkowskiMat (d := 4) a b * pd c (pd d gaussScalar4) (stdEdgeParam 0 y) := by
      have h1 : pd d (fun z => h z a b) = fun z => minkowskiMat (d := 4) a b * pd d gaussScalar4 z := by
        ext z
        have hfun : (fun w => h w a b) = fun w => minkowskiMat (d := 4) a b * gaussScalar4 w := by
          ext w; simp [h, gaussConformalPerturbation, Matrix.smul_apply, smul_eq_mul, mul_comm]
        rw [hfun, pd_const_mul _ (contDiff_gaussScalar4.differentiable (by simp) z)]
      rw [h1, pd_const_mul _ (differentiableAt_of_smoothOn isOpen_univ
        (smooth_pd isOpen_univ contDiff_gaussScalar4.contDiffOn d) (mem_univ _))]
    rw [hpd_eq, abs_mul]
    have hη_le : |minkowskiMat (d := 4) a b| ≤ 1 := by
      fin_cases a <;> fin_cases b <;> simp [minkowskiMat, minkowskiDiag]
    rw [pd2_gaussScalar4, abs_mul, abs_of_pos (hg_pos _)]
    set x := stdEdgeParam 0 y
    set r := ‖y‖
    have hr0 : 0 ≤ r := norm_nonneg y
    have hsq_ge : r ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
      have hy0 : |y 0| ≤ r := norm_le_pi_norm y 0
      have hy1 : |y 1| ≤ r := norm_le_pi_norm y 1
      have hmax : r = max |y 0| |y 1| := by
        rw [show r = ‖y‖ from rfl, Pi.norm_def]
        simp [Fin.univ_succ, Real.norm_eq_abs]
      simp only [x, stdEdgeParam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zero_pow (by norm_num : 2 ≠ 0),
        zero_add]
      rcases le_total |y 0| |y 1| with hle | hle
      · have hr1 : r = |y 1| := by rw [hmax, max_eq_right hle]
        rw [hr1, sq_abs]; nlinarith [sq_nonneg (y 0)]
      · have hr0' : r = |y 0| := by rw [hmax, max_eq_left hle]
        rw [hr0', sq_abs]; nlinarith [sq_nonneg (y 1)]
    have hx_le : |x c * x d| ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
      have hab : |x c * x d| ≤ (x c ^ 2 + x d ^ 2) / 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|x c| - |x d|), sq_abs (x c), sq_abs (x d)]
      linarith [coord_sq_le_sum_sq x c, coord_sq_le_sum_sq x d]
    have hcoeff : |-2 * (if c = d then (1 : ℝ) else 0) + 4 * x c * x d| ≤
        4 * (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) := by
      have hite : |-2 * (if c = d then (1 : ℝ) else 0)| ≤ 2 := by split_ifs <;> norm_num
      have h4 : |4 * x c * x d| = 4 * |x c * x d| := by
        rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [abs_add_le (-2 * (if c = d then (1 : ℝ) else 0)) (4 * x c * x d)]
    have hstep1 : |minkowskiMat (d := 4) a b| *
        (|-2 * (if c = d then (1 : ℝ) else 0) + 4 * x c * x d| * gaussScalar4 x) ≤
        8 * Real.exp (-(r ^ 2 / 2)) := by
      have hgp := gauss_poly_bound x
      have hexp_le : Real.exp (-(1 / 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) ≤
          Real.exp (-(r ^ 2 / 2)) := Real.exp_le_exp.mpr (by linarith)
      have hpos1 : 0 ≤ |-2 * (if c = d then (1 : ℝ) else 0) + 4 * x c * x d| * gaussScalar4 x :=
        mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
      calc |minkowskiMat (d := 4) a b| *
            (|-2 * (if c = d then (1 : ℝ) else 0) + 4 * x c * x d| * gaussScalar4 x)
          ≤ 1 * (4 * (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) * gaussScalar4 x) := by
            refine mul_le_mul hη_le (mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le) hpos1 (by norm_num)
        _ ≤ 8 * Real.exp (-(1 / 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) := by linarith
        _ ≤ 8 * Real.exp (-(r ^ 2 / 2)) := by linarith
    have hpoly_exp : (1 + r) ^ 3 ≤ 512 * Real.exp (r ^ 2 / 2) := by
      have he : 1 + r ^ 2 / 2 ≤ Real.exp (r ^ 2 / 2) := by linarith [Real.add_one_le_exp (r ^ 2 / 2)]
      have he2 : (1 + r ^ 2 / 4) ^ 2 ≤ Real.exp (r ^ 2 / 2) := by
        have hq : 1 + r ^ 2 / 4 ≤ Real.exp (r ^ 2 / 4) := by linarith [Real.add_one_le_exp (r ^ 2 / 4)]
        have hsq' : (1 + r ^ 2 / 4) ^ 2 ≤ (Real.exp (r ^ 2 / 4)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hq 2
        have h2e : (Real.exp (r ^ 2 / 4)) ^ 2 = Real.exp (r ^ 2 / 2) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rwa [h2e] at hsq'
      have halg : (1 + r) ^ 3 ≤ 512 * (1 + r ^ 2 / 4) ^ 2 := by
        nlinarith [sq_nonneg (r - 1), sq_nonneg (r ^ 2 - 4), sq_nonneg r]
      linarith
    have hden : 0 < (1 + r) ^ 3 := by positivity
    rw [le_div_iff₀ hden]
    calc |minkowskiMat (d := 4) a b| *
          (|-2 * (if c = d then (1 : ℝ) else 0) + 4 * x c * x d| * gaussScalar4 x) * (1 + r) ^ 3
        ≤ 8 * Real.exp (-(r ^ 2 / 2)) * (512 * Real.exp (r ^ 2 / 2)) := by
          refine mul_le_mul hstep1 hpoly_exp hden.le (by positivity)
      _ = 4096 * (Real.exp (-(r ^ 2 / 2)) * Real.exp (r ^ 2 / 2)) := by ring
      _ = 4096 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hquad_bound : ∀ (k : MinkowskiSpace), ∃ K : ℝ, 0 ≤ K ∧ ∀ x : MinkowskiSpace,
      |quad (linRicciMatrix h x) k k| ≤
        K * Real.exp (-(1 / 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) := by
    intro k
    let M := ∑ i : Fin 4, |k i|
    refine ⟨40 * M ^ 2, by positivity, fun x => ?_⟩
    have hentry : ∀ b d : Fin 4, |linRicci h b d x| ≤
        20 * (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) * gaussScalar4 x := by
      intro b d
      change |linRicci (fun y => gaussScalar4 y • minkowskiMat (d := 4)) b d x| ≤ _
      rw [linRicci_conformal contDiff_gaussScalar4 b d x]
      have hpd_one : ∀ u v : Fin 4, |pd u (pd v gaussScalar4) x| ≤
          4 * (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) * gaussScalar4 x := fun u v => by
        rw [pd2_gaussScalar4, abs_mul, abs_of_pos (hg_pos _)]
        have hx_le : |x u * x v| ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
          have hab : |x u * x v| ≤ (x u ^ 2 + x v ^ 2) / 2 := by
            rw [abs_mul]; nlinarith [sq_nonneg (|x u| - |x v|), sq_abs (x u), sq_abs (x v)]
          linarith [coord_sq_le_sum_sq x u, coord_sq_le_sum_sq x v]
        have hite : |-2 * (if u = v then (1 : ℝ) else 0)| ≤ 2 := by split_ifs <;> norm_num
        have h4 : |4 * x u * x v| = 4 * |x u * x v| := by
          rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        have hcoeff : |-2 * (if u = v then (1 : ℝ) else 0) + 4 * x u * x v| ≤
            4 * (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) := by
          linarith [abs_add_le (-2 * (if u = v then (1 : ℝ) else 0)) (4 * x u * x v)]
        exact mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
      have hbox_le : |flatDalembertian gaussScalar4 x| ≤
          16 * (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) * gaussScalar4 x := by
        unfold flatDalembertian
        calc |∑ a : Fin 4, minkowskiMat (d := 4) a a * pd a (pd a gaussScalar4) x|
            ≤ ∑ a : Fin 4, |minkowskiMat (d := 4) a a * pd a (pd a gaussScalar4) x| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _a : Fin 4, 4 * (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) * gaussScalar4 x := by
              refine Finset.sum_le_sum fun a _ => ?_
              rw [abs_mul]
              have hη : |minkowskiMat (d := 4) a a| = 1 := by
                fin_cases a <;> simp [minkowskiMat, minkowskiDiag]
              rw [hη, one_mul]
              exact hpd_one a a
          _ = 16 * (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) * gaussScalar4 x := by simp; ring
      have hη_le : |minkowskiMat (d := 4) b d| ≤ 1 := by
        fin_cases b <;> fin_cases d <;> simp [minkowskiMat, minkowskiDiag]
      have hterm1 : |-(1 / 2) * minkowskiMat (d := 4) b d * flatDalembertian gaussScalar4 x| ≤
          8 * (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) * gaussScalar4 x := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hmul1 : 1 / 2 * |minkowskiMat (d := 4) b d| ≤ 1 / 2 := by linarith
        nlinarith [abs_nonneg (flatDalembertian gaussScalar4 x), hbox_le]
      calc |-(1 / 2) * minkowskiMat (d := 4) b d * flatDalembertian gaussScalar4 x -
            pd b (pd d gaussScalar4) x|
          ≤ |-(1 / 2) * minkowskiMat (d := 4) b d * flatDalembertian gaussScalar4 x| +
            |pd b (pd d gaussScalar4) x| := abs_sub _ _
        _ ≤ 20 * (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) * gaussScalar4 x := by
            have hnn : 0 ≤ (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) * gaussScalar4 x :=
              mul_nonneg (by positivity) (hg_pos x).le
            linarith [hpd_one b d]
    have hq_le : |quad (linRicciMatrix h x) k k| ≤
        (20 * (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) * gaussScalar4 x) * M ^ 2 := by
      have hsum_eq : quad (linRicciMatrix h x) k k =
          ∑ b : Fin 4, ∑ d : Fin 4, k b * linRicci h b d x * k d := by
        simp only [quad, dotProduct, Matrix.mulVec, linRicciMatrix, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring
      rw [hsum_eq]
      calc |∑ b : Fin 4, ∑ d : Fin 4, k b * linRicci h b d x * k d|
          ≤ ∑ b : Fin 4, |∑ d : Fin 4, k b * linRicci h b d x * k d| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ b : Fin 4, ∑ d : Fin 4, |k b * linRicci h b d x * k d| :=
            Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ b : Fin 4, ∑ d : Fin 4,
              (20 * (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) * gaussScalar4 x) *
                (|k b| * |k d|) := by
            refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun d _ => ?_
            rw [abs_mul, abs_mul]
            calc |k b| * |linRicci h b d x| * |k d|
                = |linRicci h b d x| * (|k b| * |k d|) := by ring
              _ ≤ (20 * (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) * gaussScalar4 x) *
                    (|k b| * |k d|) :=
                  mul_le_mul_of_nonneg_right (hentry b d) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = (20 * (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) * gaussScalar4 x) * M ^ 2 := by
            simp only [M, sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring
    have hgp := gauss_poly_bound x
    nlinarith [sq_nonneg M]
  have hh_int : ∀ g : PoincareCover,
      Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (linRicciMatrix h (poincareEdgeParam g z.1 z.2))
          (poincareNullDir g) (poincareNullDir g)) := by
    intro g
    obtain ⟨K, -, hK⟩ := hquad_bound (poincareNullDir g)
    have hcont : Continuous (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (linRicciMatrix h (poincareEdgeParam g z.1 z.2))
          (poincareNullDir g) (poincareNullDir g)) := by
      have hRic_c : Continuous (linRicciMatrix h) := continuous_pi fun a => continuous_pi fun b =>
        continuousOn_univ.mp (smooth_linRicciMatrix isOpen_univ hh a b).continuousOn
      exact (continuous_quad_matrix (poincareNullDir g)).comp
        (hRic_c.comp (continuous_poincareEdgeParam g))
    exact ((integrable_gauss_half_3d g).const_mul K).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hK _)
  have hh_plane_int : ∀ g : PoincareCover,
      Integrable (fun y : Fin 2 → ℝ =>
        quad (linRicciMatrix h (poincareEdgeParam g 0 y))
          (poincareNullDir g) (poincareNullDir g)) := by
    intro g
    obtain ⟨K, -, hK⟩ := hquad_bound (poincareNullDir g)
    have hcont : Continuous (fun y : Fin 2 → ℝ =>
        quad (linRicciMatrix h (poincareEdgeParam g 0 y))
          (poincareNullDir g) (poincareNullDir g)) := by
      have hRic_c : Continuous (linRicciMatrix h) := continuous_pi fun a => continuous_pi fun b =>
        continuousOn_univ.mp (smooth_linRicciMatrix isOpen_univ hh a b).continuousOn
      exact (continuous_quad_matrix (poincareNullDir g)).comp
        (hRic_c.comp ((continuous_poincareEdgeParam g).comp
          (continuous_const.prodMk continuous_id)))
    exact ((integrable_gauss_half_2d g).const_mul K).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hK _)
  have hT_null_eq : ∀ (g : PoincareCover) (x : MinkowskiSpace),
      quad (T x) (poincareNullDir g) (poincareNullDir g) =
        (1 / (8 * Real.pi * G)) * quad (linRicciMatrix h x) (poincareNullDir g) (poincareNullDir g) := by
    intro g x
    have hkη : poincareNullDir g ⬝ᵥ (minkowskiMat (d := 4) *ᵥ poincareNullDir g) = 0 := by
      rw [← quad, quad_minkowskiMat_eq_lorentzInner]
      exact (poincareEdgeParam_tangent_orthonormal g).1
    have hdecomp : linEinsteinMatrix h x =
        linRicciMatrix h x - (linScalarCurvature h x / 2) • minkowskiMat (d := 4) := by
      ext a b; rfl
    simp only [T, hdecomp, quad, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    rw [hkη, mul_zero, sub_zero]
  have hT_int : ∀ g : PoincareCover,
      Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (T (poincareEdgeParam g z.1 z.2)) (poincareNullDir g) (poincareNullDir g)) := by
    intro g
    have heq : (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (T (poincareEdgeParam g z.1 z.2)) (poincareNullDir g) (poincareNullDir g)) =
        fun z => (1 / (8 * Real.pi * G)) *
          quad (linRicciMatrix h (poincareEdgeParam g z.1 z.2))
            (poincareNullDir g) (poincareNullDir g) := by
      ext z; exact hT_null_eq g _
    rw [heq]
    exact (hh_int g).const_mul _
  have hT_plane_int : ∀ g : PoincareCover,
      Integrable (fun y : Fin 2 → ℝ =>
        quad (T (poincareEdgeParam g 0 y)) (poincareNullDir g) (poincareNullDir g)) := by
    intro g
    have heq : (fun y : Fin 2 → ℝ =>
        quad (T (poincareEdgeParam g 0 y)) (poincareNullDir g) (poincareNullDir g)) =
        fun y => (1 / (8 * Real.pi * G)) *
          quad (linRicciMatrix h (poincareEdgeParam g 0 y))
            (poincareNullDir g) (poincareNullDir g) := by
      ext y; exact hT_null_eq g _
    rw [heq]
    exact (hh_plane_int g).const_mul _
  obtain ⟨C, hC⟩ := hpd2_bd
  have hdecayG : Tendsto (fun n : ℕ => linEinstein h 0 0 (stdEdgeParam 0 ![(n : ℝ), 0])) atTop (𝓝 0) :=
    tendsto_linEinstein_of_second_deriv_decay hh hC
  have hdecayT : Tendsto (fun n : ℕ => T (stdEdgeParam 0 ![(n : ℝ), 0]) 0 0) atTop (𝓝 0) := by
    have heq : (fun n : ℕ => T (stdEdgeParam 0 ![(n : ℝ), 0]) 0 0) =
        fun n : ℕ => (1 / (8 * Real.pi * G)) * linEinstein h 0 0 (stdEdgeParam 0 ![(n : ℝ), 0]) := by
      ext n; rfl
    rw [heq]
    simpa only [mul_zero] using hdecayG.const_mul (1 / (8 * Real.pi * G))
  have hEin_eq : ∀ x, linEinsteinMatrix h x = (8 * Real.pi * G) • T x := fun x => by
    simp only [T, smul_smul, one_div, mul_inv_cancel₀ h8piG, one_smul]
  exact ⟨hh, hsymm, hT_smooth, hT_symm, hbianchi, hT_cons, hG00, hRic_null0, ⟨C, hC⟩,
    hh_int, hT_int, hh_plane_int, hT_plane_int, ⟨hdecayG, hdecayT⟩, hEin_eq⟩

private theorem linChristoffel_zero (a b c : Fin 4) :
    linChristoffel (fun _ : MinkowskiSpace => (0 : Matrix (Fin 4) (Fin 4) ℝ)) a b c = fun _ => 0 := by
  funext x
  simp [linChristoffel, metricDerivComb, pd_const]

private theorem linRicciMatrix_zero (x : MinkowskiSpace) :
    linRicciMatrix (fun _ : MinkowskiSpace => (0 : Matrix (Fin 4) (Fin 4) ℝ)) x = 0 := by
  ext b d
  simp [linRicciMatrix, linRicci, linRiemann, linChristoffel_zero, pd_const]

private theorem linEinsteinMatrix_zero (x : MinkowskiSpace) :
    linEinsteinMatrix (fun _ : MinkowskiSpace => (0 : Matrix (Fin 4) (Fin 4) ℝ)) x = 0 := by
  ext b d
  have hR : linScalarCurvature (fun _ : MinkowskiSpace => (0 : Matrix (Fin 4) (Fin 4) ℝ)) x = 0 := by
    simp [linScalarCurvature, linRicci, linRiemann, linChristoffel_zero, pd_const]
  have hrc : linRicci (fun _ : MinkowskiSpace => (0 : Matrix (Fin 4) (Fin 4) ℝ)) b d x = 0 := by
    simpa [linRicciMatrix] using congrFun (congrFun (linRicciMatrix_zero x) b) d
  simp [linEinsteinMatrix, linEinstein, hrc, hR]

theorem cosmological_constant_requires_decay_control :
    let h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ := fun _ => 0
    let T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ := fun _ => minkowskiMat (d := 4)
    Smooth univ h ∧ (∀ x, (h x)ᵀ = h x) ∧
      Smooth univ T ∧ (∀ x, (T x)ᵀ = T x) ∧
      (∀ x ν, flatDiv T ν x = 0) ∧
      (∀ x k, lorentzInner k k = 0 → quad (linRicciMatrix h x) k k = 1 * quad (T x) k k) ∧
      (∀ x, linEinsteinMatrix h x + (1 : ℝ) • minkowskiMat (d := 4) = (1 : ℝ) • T x) ∧
      linEinsteinMatrix h 0 ≠ (1 : ℝ) • T 0 := by
  intro h T
  refine ⟨fun _ _ => contDiffOn_const, fun _ => Matrix.transpose_zero,
    fun _ _ => contDiffOn_const, fun _ => by ext a b; simp [T, minkowskiMat, minkowskiDiag_symm],
    fun _ _ => by simp [flatDiv, T, pd_const], fun x k hnull => ?_, fun x => ?_, ?_⟩
  · rw [linRicciMatrix_zero x, one_mul, quad_minkowskiMat_eq_lorentzInner, hnull]
    simp [quad]
  · rw [linEinsteinMatrix_zero x, zero_add]
  · intro hEq
    have h00 := congrFun (congrFun hEq 0) 0
    rw [linEinsteinMatrix_zero 0] at h00
    simp [T, minkowskiMat, minkowskiDiag] at h00

theorem nonconserved_gaussian_stress_control :
    let h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ := fun _ => 0
    let T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ := gaussConformalPerturbation
    Smooth univ h ∧ (∀ x, (h x)ᵀ = h x) ∧
      Smooth univ T ∧ (∀ x, (T x)ᵀ = T x) ∧
      (∀ x k, lorentzInner k k = 0 → quad (linRicciMatrix h x) k k = 1 * quad (T x) k k) ∧
      (Tendsto (fun n : ℕ => linEinstein h 0 0 (stdEdgeParam 0 ![(n : ℝ), 0])) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ => T (stdEdgeParam 0 ![(n : ℝ), 0]) 0 0) atTop (𝓝 0)) ∧
      flatDiv T 0 ![1, 0, 0, 0] ≠ 0 ∧
      linEinsteinMatrix h 0 ≠ (1 : ℝ) • T 0 := by
  intro h T
  have hT_decay : Tendsto (fun n : ℕ => T (stdEdgeParam 0 ![(n : ℝ), 0]) 0 0) atTop (𝓝 0) := by
    have heq : (fun n : ℕ => T (stdEdgeParam 0 ![(n : ℝ), 0]) 0 0) =
        fun n : ℕ => -Real.exp (-((n : ℝ) ^ 2)) := by
      ext n
      simp [T, gaussConformalPerturbation, gaussScalar4, stdEdgeParam, minkowskiMat, minkowskiDiag]
    rw [heq]
    have hsq : Tendsto (fun n : ℕ => -((n : ℝ) ^ 2)) atTop atBot := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
      exact tendsto_neg_atTop_atBot.comp h1
    simpa only [Function.comp_def, neg_zero] using (Real.tendsto_exp_atBot.comp hsq).neg
  have hdiv_ne : flatDiv T 0 ![1, 0, 0, 0] ≠ 0 := by
    change flatDiv (fun y => gaussScalar4 y • minkowskiMat (d := 4)) 0 ![1, 0, 0, 0] ≠ 0
    rw [flatDiv_smul_minkowskiMat isOpen_univ contDiff_gaussScalar4.contDiffOn (mem_univ _) 0,
      pd_gaussScalar4]
    simp only [Matrix.cons_val_zero]
    exact mul_ne_zero (by norm_num) (Real.exp_pos _).ne'
  refine ⟨fun _ _ => contDiffOn_const, fun _ => Matrix.transpose_zero,
    fun _ _ => (contDiff_gaussScalar4.mul contDiff_const).contDiffOn,
    fun _ => by ext a b; simp [T, gaussConformalPerturbation, minkowskiMat, minkowskiDiag_symm],
    fun x k hnull => ?_, ⟨?_, hT_decay⟩, hdiv_ne, ?_⟩
  · rw [linRicciMatrix_zero x, one_mul]
    simp only [T, gaussConformalPerturbation, quad, Matrix.zero_mulVec, dotProduct_zero,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [← quad, quad_minkowskiMat_eq_lorentzInner, hnull, mul_zero]
  · have hz : (fun n : ℕ => linEinstein h 0 0 (stdEdgeParam 0 ![(n : ℝ), 0])) = fun _ => 0 := by
      ext n; simpa [linEinsteinMatrix] using congrFun (congrFun (linEinsteinMatrix_zero _) 0) 0
    rw [hz]
    exact tendsto_const_nhds
  · intro hEq
    have h00 := congrFun (congrFun hEq 0) 0
    rw [linEinsteinMatrix_zero 0] at h00
    simp [T, gaussConformalPerturbation, gaussScalar4, minkowskiMat, minkowskiDiag] at h00

end Witnesses

end PhysProof.PlanesToLinearizedEinstein

namespace PhysProof.PlanesToLinearizedEinstein
assert_no_sorry minkowskiMat_four_eq_minkowskiMetric
assert_no_sorry quad_minkowskiMat_eq_lorentzInner
assert_no_sorry stdEdgePlane_eq_inter_closedWedges
assert_no_sorry stdEdgePlaneAt_eq_range
assert_no_sorry stdEdgePlaneAt_eq_poincareAct
assert_no_sorry poincareActOnRegion_stdEdgePlaneAt_eq_range
assert_no_sorry poincareEdgeParam_shift_eq
assert_no_sorry nullRotSL2C_fixes_stdNullVec
assert_no_sorry nullRotSL2C_stdEdgeParam
assert_no_sorry poincareEdgeParam_nullRot_eq
assert_no_sorry poincareEdgeParam_tangent_orthonormal
assert_no_sorry exists_sl2c_maps_stdNullVec
assert_no_sorry spacelike_iff_not_mem_null_in_nullHyperplane
assert_no_sorry exists_poincare_wedge_of_spacelike_plane_in_nullHyperplane
assert_no_sorry null_hyperplane_plane_integrals_zero_of_poincare_edge_integrals_zero
assert_no_sorry pointwise_null_of_poincare_edge_integrals_zero
assert_no_sorry flatDiv_eq_minkowski_divergence
assert_no_sorry linRicciMatrix_symm
assert_no_sorry linEinsteinMatrix_symm
assert_no_sorry smooth_linRicciMatrix
assert_no_sorry smooth_linScalarCurvature
assert_no_sorry smooth_linEinsteinMatrix
assert_no_sorry linearized_contracted_bianchi
assert_no_sorry linearized_contracted_bianchi_ricci
assert_no_sorry linRicci_sub_stress_null_of_edge_integrals_zero
assert_no_sorry linRicci_eq_stress_null_of_edge_integral_eq
assert_no_sorry linRicci_pointwise_of_null
assert_no_sorry linearized_einstein_up_to_cosmological_constant
assert_no_sorry linearized_einstein_of_null_and_decay
assert_no_sorry linearized_einstein_iff_null_of_conservation_and_decay
assert_no_sorry tendsto_linEinstein_of_second_deriv_decay
assert_no_sorry linearized_einstein_iff_poincare_edge_integrals
assert_no_sorry linearized_einstein_iff_poincare_edge_integral_eq
assert_no_sorry tilted_spacelike_plane_and_rotated_null_witness
assert_no_sorry null_containing_plane_not_poincare_edge_control
assert_no_sorry gaussConformal_nonvacuum_witness
assert_no_sorry cosmological_constant_requires_decay_control
assert_no_sorry nonconserved_gaussian_stress_control
assert_pure_kernel exists_sl2c_maps_stdNullVec
assert_pure_kernel spacelike_iff_not_mem_null_in_nullHyperplane
assert_pure_kernel exists_poincare_wedge_of_spacelike_plane_in_nullHyperplane
assert_pure_kernel null_hyperplane_plane_integrals_zero_of_poincare_edge_integrals_zero
assert_pure_kernel pointwise_null_of_poincare_edge_integrals_zero
assert_pure_kernel flatDiv_eq_minkowski_divergence
assert_pure_kernel linearized_contracted_bianchi
assert_pure_kernel linearized_contracted_bianchi_ricci
assert_pure_kernel linRicci_sub_stress_null_of_edge_integrals_zero
assert_pure_kernel linRicci_eq_stress_null_of_edge_integral_eq
assert_pure_kernel linRicci_pointwise_of_null
assert_pure_kernel linearized_einstein_up_to_cosmological_constant
assert_pure_kernel linearized_einstein_of_null_and_decay
assert_pure_kernel linearized_einstein_iff_null_of_conservation_and_decay
assert_pure_kernel tendsto_linEinstein_of_second_deriv_decay
assert_pure_kernel linearized_einstein_iff_poincare_edge_integrals
assert_pure_kernel linearized_einstein_iff_poincare_edge_integral_eq
assert_pure_kernel tilted_spacelike_plane_and_rotated_null_witness
assert_pure_kernel null_containing_plane_not_poincare_edge_control
assert_pure_kernel gaussConformal_nonvacuum_witness
assert_pure_kernel cosmological_constant_requires_decay_control
assert_pure_kernel nonconserved_gaussian_stress_control
assert_statement_coupled exists_sl2c_maps_stdNullVec [lorentzInner, lorentzAction, sl2c_to_lorentz]
assert_statement_coupled exists_poincare_wedge_of_spacelike_plane_in_nullHyperplane [poincareActOnRegion, rightWedge, lorentzInner]
assert_statement_coupled flatDiv_eq_minkowski_divergence [divergence, minkowskiMat, Smooth]
assert_statement_coupled linearized_contracted_bianchi [flatDiv, linEinsteinMatrix, Smooth]
assert_statement_coupled linearized_contracted_bianchi_ricci [flatDiv, linRicciMatrix, linScalarCurvature, pd, Smooth]
assert_statement_coupled linRicci_pointwise_of_null [linRicciMatrix, linScalarCurvature, metricTraceFlat, minkowskiMat, quad, lorentzInner, Smooth]
assert_statement_coupled linearized_einstein_up_to_cosmological_constant [linEinsteinMatrix, linRicciMatrix, flatDiv, minkowskiMat, quad, lorentzInner, Smooth]
assert_statement_coupled linearized_einstein_of_null_and_decay [linEinstein, linEinsteinMatrix, linRicciMatrix, flatDiv, quad, lorentzInner, Smooth]
assert_statement_coupled linearized_einstein_iff_null_of_conservation_and_decay [linEinstein, linEinsteinMatrix, linRicciMatrix, flatDiv, quad, lorentzInner, Smooth]
assert_statement_coupled tendsto_linEinstein_of_second_deriv_decay [linEinstein, pd, Smooth]
assert_statement_coupled pointwise_null_of_poincare_edge_integrals_zero [PoincareCover, poincareEdgeParam, poincareNullDir, quad, lorentzInner]
assert_statement_coupled linRicci_sub_stress_null_of_edge_integrals_zero [Smooth, PoincareCover, poincareEdgeParam, poincareNullDir, linRicciMatrix, quad, lorentzInner]
assert_statement_coupled linRicci_eq_stress_null_of_edge_integral_eq [Smooth, PoincareCover, poincareEdgeParam, poincareNullDir, linRicciMatrix, quad, lorentzInner]
assert_statement_coupled linearized_einstein_iff_poincare_edge_integrals [linEinstein, linEinsteinMatrix, linRicciMatrix, flatDiv, PoincareCover, poincareEdgeParam, poincareNullDir, quad, Smooth]
assert_statement_coupled linearized_einstein_iff_poincare_edge_integral_eq [linEinstein, linEinsteinMatrix, linRicciMatrix, flatDiv, PoincareCover, poincareEdgeParam, poincareNullDir, quad, Smooth]
end PhysProof.PlanesToLinearizedEinstein
