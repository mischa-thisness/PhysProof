import PhysProof.Physics.QFT.FreeField.FreeScalarJointAnalyticity
import PhysProof.Physics.QFT.FreeField.FreeScalarCPTWitness
import PhysProof.Physics.QFT.FreeField.FreeScalarTimelikeNoncommutation
import PhysProof.Analysis.ModularTheory.FiniteGNSBridge
import PhysProof.Analysis.UnboundedOperator.AntiunitaryBorelConjugation
import PhysProof.Analysis.ComplexAnalysis.RealAxisGluing
import PhysProof.Physics.Gravity.ClausiusHorizon
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Bisognano-Wichmann Theorem — 4D free massive scalar wedge modular flow and Rindler KMS. -/

namespace PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar

open Filter MeasureTheory Set Topology ProbabilityTheory
open PhysProof.BoseFockSpace PhysProof.FockAntiunitary PhysProof.FreeScalarLocalAlgebras
open PhysProof.FreeScalarVacuumAlgebraNet PhysProof.FreeScalarJointAnalyticity
open PhysProof.ModularTheory.BoundedRecovery PhysProof.Analysis.ModularTheory.FiniteGNSBridge
open scoped BigOperators Matrix ComplexConjugate NNReal

noncomputable section

section RindlerGeometry

def rightRindlerWedge : Set MinkowskiSpace := {x | |x 0| < x 1}

def leftRindlerWedge : Set MinkowskiSpace := {x | |x 0| < -x 1}

theorem isOpen_rightRindlerWedge : IsOpen rightRindlerWedge :=
  isOpen_lt (continuous_apply (0 : Fin 4)).abs (continuous_apply (1 : Fin 4))

theorem isOpen_leftRindlerWedge : IsOpen leftRindlerWedge :=
  isOpen_lt (continuous_apply (0 : Fin 4)).abs (continuous_apply (1 : Fin 4)).neg

theorem rightRindlerWedge_nonempty : rightRindlerWedge.Nonempty :=
  ⟨![0, 1, 0, 0], by simp [rightRindlerWedge]⟩

theorem leftRindlerWedge_nonempty : leftRindlerWedge.Nonempty :=
  ⟨![0, -1, 0, 0], by simp [leftRindlerWedge]⟩

theorem leftRindlerWedge_subset_causalComplement :
    leftRindlerWedge ⊆ causalComplement rightRindlerWedge := by
  intro y hy x hx
  have hx' : |x 0| < x 1 := hx
  have hy' : |y 0| < -y 1 := hy
  have h1 : |y 0 - x 0| < x 1 - y 1 := by
    have htri : |y 0 - x 0| ≤ |y 0| + |x 0| := abs_sub (y 0) (x 0)
    linarith
  have hsq : (y 0 - x 0) ^ 2 < (y 1 - x 1) ^ 2 := by
    have hneg : -(y 1 - x 1) = x 1 - y 1 := by ring
    have hpos : 0 < x 1 - y 1 := lt_of_le_of_lt (abs_nonneg _) h1
    have hlt : |y 0 - x 0| ^ 2 < (x 1 - y 1) ^ 2 :=
      sq_lt_sq' (by linarith [abs_nonneg (y 0 - x 0)]) h1
    rw [sq_abs] at hlt
    nlinarith [hneg]
  change 0 < lorentzInner (y - x) (y - x)
  rw [lorentzInner_apply]
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg (y 2 - x 2), sq_nonneg (y 3 - x 3)]

def xBoost (s : ℝ) : SL2C :=
  ⟨!![(Real.cosh (s / 2) : ℂ), (Real.sinh (s / 2) : ℂ);
      (Real.sinh (s / 2) : ℂ), (Real.cosh (s / 2) : ℂ)], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      ← sq, ← sq, Real.cosh_sq_sub_sinh_sq, Complex.ofReal_one]⟩

theorem xBoost_zero : xBoost 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [xBoost]

theorem xBoost_add (s t : ℝ) : xBoost (s + t) = xBoost s * xBoost t := by
  apply Subtype.ext
  ext i j
  change (xBoost (s + t)).val i j = ((xBoost s).val * (xBoost t).val) i j
  have hdiv : (s + t) / 2 = s / 2 + t / 2 := by ring
  fin_cases i <;> fin_cases j <;>
    simp [xBoost, hdiv, Real.cosh_add, Real.sinh_add, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

theorem xBoost_inv (s : ℝ) : (xBoost s)⁻¹ = xBoost (-s) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← xBoost_add, add_neg_cancel, xBoost_zero]

theorem continuous_xBoost : Continuous xBoost := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply] <;> fun_prop

def xRotPi : SL2C :=
  ⟨!![(0 : ℂ), -Complex.I; -Complex.I, 0], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring_nf
    simp [Complex.I_sq]⟩

theorem xRotPi_mul_xBoost (s : ℝ) : xRotPi * xBoost s = xBoost s * xRotPi := by
  apply Subtype.ext
  ext i j
  change ((xRotPi).val * (xBoost s).val) i j = ((xBoost s).val * (xRotPi).val) i j
  fin_cases i <;> fin_cases j <;>
    simp [xRotPi, xBoost, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem sl2c_to_lorentz_apply (A : SL2C) (μ ν : Fin 4) :
    (sl2c_to_lorentz A).val μ ν =
      (fromHermitian2 (sl2cAct A (toHermitian2 (fun j => if j = ν then 1 else 0)))) μ := rfl

private theorem sl2cAct_entry (A : SL2C) (X : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    sl2cAct A X i j =
      (A.val i 0 * X 0 0 + A.val i 1 * X 1 0) * star (A.val j 0) +
      (A.val i 0 * X 0 1 + A.val i 1 * X 1 1) * star (A.val j 1) := by
  simp only [sl2cAct, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

theorem sl2c_to_lorentz_xBoost_val (s : ℝ) :
    (sl2c_to_lorentz (xBoost s)).val =
      !![Real.cosh s, Real.sinh s, 0, 0;
         Real.sinh s, Real.cosh s, 0, 0;
         0, 0, 1, 0;
         0, 0, 0, 1] := by
  let c : ℝ := Real.cosh (s / 2)
  let sh : ℝ := Real.sinh (s / 2)
  have hc : c ^ 2 + sh ^ 2 = Real.cosh s := by
    have h := Real.cosh_add (s / 2) (s / 2)
    rw [add_halves] at h
    dsimp only [c, sh]
    nlinarith [sq (Real.cosh (s / 2)), sq (Real.sinh (s / 2))]
  have hs : 2 * sh * c = Real.sinh s := by
    have h := Real.sinh_add (s / 2) (s / 2)
    rw [add_halves] at h
    dsimp only [c, sh]
    linarith
  have hd : c ^ 2 - sh ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (s / 2)
  have h00 : (xBoost s).val 0 0 = (c : ℂ) := rfl
  have h01 : (xBoost s).val 0 1 = (sh : ℂ) := rfl
  have h10 : (xBoost s).val 1 0 = (sh : ℂ) := rfl
  have h11 : (xBoost s).val 1 1 = (c : ℂ) := rfl
  ext μ ν
  rw [sl2c_to_lorentz_apply]
  fin_cases μ <;> fin_cases ν <;>
    simp only [fromHermitian2, toHermitian2, sl2cAct_entry, h00, h01, h10, h11,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue, Complex.star_def, Complex.conj_ofReal] <;>
    norm_num [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
    nlinarith [hc, hs, hd]

theorem sl2c_to_lorentz_xBoost_transpose (s : ℝ) :
    (sl2c_to_lorentz (xBoost s)).val.transpose = (sl2c_to_lorentz (xBoost s)).val := by
  rw [sl2c_to_lorentz_xBoost_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem lorentzAction_xBoost (s : ℝ) (x : MinkowskiSpace) :
    lorentzAction (sl2c_to_lorentz (xBoost s)) x = boostX s x := by
  ext i
  change ((sl2c_to_lorentz (xBoost s)).val.mulVec x) i = boostX s x i
  rw [sl2c_to_lorentz_xBoost_val]
  fin_cases i <;>
    simp [boostX, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem sl2c_to_lorentz_xRotPi_val :
    (sl2c_to_lorentz xRotPi).val = Matrix.diagonal ![1, 1, -1, -1] := by
  have h00 : xRotPi.val 0 0 = 0 := rfl
  have h01 : xRotPi.val 0 1 = -Complex.I := rfl
  have h10 : xRotPi.val 1 0 = -Complex.I := rfl
  have h11 : xRotPi.val 1 1 = 0 := rfl
  ext μ ν
  rw [sl2c_to_lorentz_apply]
  fin_cases μ <;> fin_cases ν <;>
    simp only [fromHermitian2, toHermitian2, sl2cAct_entry, h00, h01, h10, h11,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.diagonal_apply, Fin.isValue, Complex.star_def, Complex.conj_I, map_neg, map_zero,
      ite_true] <;>
    norm_num [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]

theorem sl2c_to_lorentz_xRotPi_sq :
    sl2c_to_lorentz xRotPi * sl2c_to_lorentz xRotPi = 1 := by
  apply Subtype.ext
  change (sl2c_to_lorentz xRotPi).val * (sl2c_to_lorentz xRotPi).val = 1
  rw [sl2c_to_lorentz_xRotPi_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

theorem lorentzAction_xRotPi (x : MinkowskiSpace) :
    lorentzAction (sl2c_to_lorentz xRotPi) x = ![x 0, x 1, -x 2, -x 3] := by
  ext i
  change ((sl2c_to_lorentz xRotPi).val.mulVec x) i = _
  rw [sl2c_to_lorentz_xRotPi_val]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem boostX_mem_rightRindlerWedge_iff (s : ℝ) (x : MinkowskiSpace) :
    boostX s x ∈ rightRindlerWedge ↔ x ∈ rightRindlerWedge := by
  have hiff : ∀ y : MinkowskiSpace, y ∈ rightRindlerWedge ↔ 0 < y 1 - y 0 ∧ 0 < y 1 + y 0 := by
    intro y
    change |y 0| < y 1 ↔ _
    rw [abs_lt]
    constructor <;> intro h <;> constructor <;> linarith
  rw [hiff, hiff]
  have h1 : boostX s x 1 - boostX s x 0 = Real.exp (-s) * (x 1 - x 0) := by
    simp only [boostX, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.cosh_eq, Real.sinh_eq]
    ring
  have h2 : boostX s x 1 + boostX s x 0 = Real.exp s * (x 1 + x 0) := by
    simp only [boostX, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.cosh_eq, Real.sinh_eq]
    ring
  rw [h1, h2]
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨pos_of_mul_pos_right ha (Real.exp_pos (-s)).le,
      pos_of_mul_pos_right hb (Real.exp_pos s).le⟩
  · rintro ⟨ha, hb⟩
    exact ⟨mul_pos (Real.exp_pos (-s)) ha, mul_pos (Real.exp_pos s) hb⟩

theorem poincareActOnRegion_xBoost_rightRindlerWedge (s : ℝ) :
    poincareActOnRegion ((0 : MinkowskiSpace), xBoost s) rightRindlerWedge =
      rightRindlerWedge := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change lorentzAction (sl2c_to_lorentz (xBoost s)) x + 0 ∈ rightRindlerWedge
    rw [add_zero, lorentzAction_xBoost]
    exact (boostX_mem_rightRindlerWedge_iff s x).mpr hx
  · intro hy
    refine ⟨boostX (-s) y, (boostX_mem_rightRindlerWedge_iff (-s) y).mpr hy, ?_⟩
    change lorentzAction (sl2c_to_lorentz (xBoost s)) (boostX (-s) y) + 0 = y
    rw [add_zero, ← lorentzAction_xBoost (-s) y]
    change (sl2c_to_lorentz (xBoost s)).val.mulVec
      ((sl2c_to_lorentz (xBoost (-s))).val.mulVec y) = y
    rw [Matrix.mulVec_mulVec, ← RestrictedLorentzGroup.mul_val, ← map_mul,
      ← xBoost_add, add_neg_cancel, xBoost_zero, map_one,
      RestrictedLorentzGroup.one_val, Matrix.one_mulVec]

def wedgeReflection (x : MinkowskiSpace) : MinkowskiSpace := ![-x 0, -x 1, x 2, x 3]

theorem wedgeReflection_involutive (x : MinkowskiSpace) :
    wedgeReflection (wedgeReflection x) = x := by
  ext i
  fin_cases i <;> simp [wedgeReflection]

theorem wedgeReflection_mem_left_iff (x : MinkowskiSpace) :
    wedgeReflection x ∈ leftRindlerWedge ↔ x ∈ rightRindlerWedge := by
  change |(-x 0)| < -(-x 1) ↔ |x 0| < x 1
  simp [abs_neg]

theorem poincareOneParticle_xRotPi_sq (m : ℝ) (hm : 0 < m) (u : OneParticleSpace m hm) :
    poincareOneParticle m hm ((0, xRotPi) : PoincareCover)
      (poincareOneParticle m hm ((0, xRotPi) : PoincareCover) u) = u := by
  have h1 : ∀ A : SL2C, poincareOneParticle m hm ((0, A) : PoincareCover) =
      lorentzPullback m hm (sl2c_to_lorentz A) := fun A => by
    unfold poincareOneParticle
    rw [oneParticleTranslation_zero]
    rfl
  let g : PoincareCover := (0, xRotPi)
  have hmul : g * g = ((0, xRotPi * xRotPi) : PoincareCover) := by
    change (0 + lorentzAction (sl2c_to_lorentz xRotPi) 0, xRotPi * xRotPi) = _
    simp [lorentzAction]
  have hcomp : poincareOneParticle m hm g (poincareOneParticle m hm g u) =
      poincareOneParticle m hm (g * g) u := by
    rw [poincareOneParticle_mul m hm g g]
    rfl
  rw [hcomp, hmul, h1, map_mul, sl2c_to_lorentz_xRotPi_sq]
  have hid : lorentzPullback m hm 1 u = u := by
    have h := congrArg (fun T : OneParticleSpace m hm →ₗᵢ[ℂ] OneParticleSpace m hm => T u)
      (poincareOneParticle_one m hm)
    have h1' : poincareOneParticle m hm 1 = lorentzPullback m hm 1 := by
      have := h1 (1 : SL2C)
      rw [map_one] at this
      exact this
    rwa [h1'] at h
  exact hid

def wedgeOneParticleConj (m : ℝ) (hm : 0 < m) :
    AntiunitaryInvolution (OneParticleSpace m hm) where
  toFun u := MassShellConjugation.conjugate m hm
    (poincareOneParticle m hm ((0, xRotPi) : PoincareCover) u)
  antilinear α β u v := by
    rw [map_add, map_smul, map_smul, map_add, map_smulₛₗ, map_smulₛₗ]
  antiunitary u v := by
    rw [MassShellConjugation.conjugate_inner, LinearIsometry.inner_map_map]
  involution u := by
    let g : PoincareCover := (0, xRotPi)
    change MassShellConjugation.conjugate m hm (poincareOneParticle m hm g
      (MassShellConjugation.conjugate m hm (poincareOneParticle m hm g u))) = u
    rw [conjugate_poincareOneParticle m hm g]
    have hneg : (-g.1, g.2) = g := by simp [g]
    rw [hneg, MassShellConjugation.conjugate_conjugate]
    exact poincareOneParticle_xRotPi_sq m hm u

theorem wedgeOneParticleConj_apply (m : ℝ) (hm : 0 < m) (u : OneParticleSpace m hm) :
    (wedgeOneParticleConj m hm).toFun u =
      MassShellConjugation.conjugate m hm
        (poincareOneParticle m hm ((0, xRotPi) : PoincareCover) u) := rfl

theorem wedgeOneParticleConj_restriction (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    (wedgeOneParticleConj m hm).toFun (massShellRestriction m hm f) =
      massShellRestriction m hm
        (PauliJordan.reflect (poincareActTestFn ((0, xRotPi) : PoincareCover) f)) := by
  let g : PoincareCover := (0, xRotPi)
  change MassShellConjugation.conjugate m hm
    (poincareOneParticle m hm g (massShellRestriction m hm f)) = _
  rw [poincareOneParticle_restriction m hm g f, MassShellConjugation.conjugate_restriction]

theorem reflect_xRotPi_apply (f : SchwartzSpace4) (x : PauliJordan.Position) :
    PauliJordan.reflect (poincareActTestFn ((0, xRotPi) : PoincareCover) f) x =
      f (WithLp.toLp 2 (wedgeReflection (WithLp.ofLp x))) := by
  let g : PoincareCover := (0, xRotPi)
  change (poincareActTestFn g f) (-x) = _
  rw [poincareActTestFn_eq_inverse g f (-x)]
  congr 1
  apply WithLp.ofLp_injective 2
  change ((sl2c_to_lorentz xRotPi)⁻¹).val.mulVec (WithLp.ofLp (-x) - 0) =
    wedgeReflection (WithLp.ofLp x)
  have hinv : (sl2c_to_lorentz xRotPi)⁻¹ = sl2c_to_lorentz xRotPi :=
    inv_eq_of_mul_eq_one_right sl2c_to_lorentz_xRotPi_sq
  rw [sub_zero, hinv]
  have heq := lorentzAction_xRotPi (WithLp.ofLp (-x))
  change (sl2c_to_lorentz xRotPi).val.mulVec (WithLp.ofLp (-x)) = _ at heq
  rw [heq]
  ext i
  fin_cases i <;> simp [wedgeReflection]

private theorem wedgeOneParticleConj_comm_of_comm (m : ℝ) (hm : 0 < m)
    (gr g : PoincareCover) (hg0 : g.1 = 0) (hcomm : gr * g = g * gr)
    (u : OneParticleSpace m hm) :
    MassShellConjugation.conjugate m hm
        (poincareOneParticle m hm gr (poincareOneParticle m hm g u)) =
      poincareOneParticle m hm g
        (MassShellConjugation.conjugate m hm (poincareOneParticle m hm gr u)) := by
  have hL : poincareOneParticle m hm gr (poincareOneParticle m hm g u) =
      poincareOneParticle m hm (gr * g) u := by
    rw [poincareOneParticle_mul m hm gr g]; rfl
  have hR : poincareOneParticle m hm g (poincareOneParticle m hm gr u) =
      poincareOneParticle m hm (g * gr) u := by
    rw [poincareOneParticle_mul m hm g gr]; rfl
  have h1 : poincareOneParticle m hm gr (poincareOneParticle m hm g u) =
      poincareOneParticle m hm g (poincareOneParticle m hm gr u) := by
    rw [hL, hcomm, ← hR]
  have hneg : (-g.1, g.2) = g := Prod.ext (by rw [hg0, neg_zero]) rfl
  have hc := conjugate_poincareOneParticle m hm g (poincareOneParticle m hm gr u)
  rw [hneg] at hc
  exact (congrArg (MassShellConjugation.conjugate m hm) h1).trans hc

theorem wedgeOneParticleConj_comm_xBoost (m : ℝ) (hm : 0 < m) (s : ℝ)
    (u : OneParticleSpace m hm) :
    (wedgeOneParticleConj m hm).toFun
        (poincareOneParticle m hm ((0, xBoost s) : PoincareCover) u) =
      poincareOneParticle m hm ((0, xBoost s) : PoincareCover)
        ((wedgeOneParticleConj m hm).toFun u) := by
  refine wedgeOneParticleConj_comm_of_comm m hm (0, xRotPi) (0, xBoost s) rfl ?_ u
  apply Prod.ext
  · change (0 : MinkowskiSpace) + lorentzAction (sl2c_to_lorentz xRotPi) 0 =
      0 + lorentzAction (sl2c_to_lorentz (xBoost s)) 0
    simp [lorentzAction]
  · exact xRotPi_mul_xBoost s

def wedgeFockConj (m : ℝ) (hm : 0 < m) : AntiunitaryInvolution (ScalarFockSpace m hm) :=
  FockAntiunitary.involution (OneParticleSpace m hm) (wedgeOneParticleConj m hm)

theorem wedgeFockConj_eq_cpt_comp_rotPi (m : ℝ) (hm : 0 < m) (x : ScalarFockSpace m hm) :
    (wedgeFockConj m hm).toFun x =
      (FreeScalarCPT.operator m hm).toFun (poincare m hm ((0, xRotPi) : PoincareCover) x) := by
  let g : PoincareCover := (0, xRotPi)
  let A : ScalarFockSpace m hm →L⋆[ℂ] ScalarFockSpace m hm :=
    FockAntiunitary.lift (OneParticleSpace m hm) (wedgeOneParticleConj m hm)
  let B : ScalarFockSpace m hm →L⋆[ℂ] ScalarFockSpace m hm :=
    (FockAntiunitary.lift (OneParticleSpace m hm) (MassShellConjugation.involution m hm)).comp
      (poincare m hm g)
  have hd : Dense (SetLike.coe
      (FockIsometricIntertwiner.pureSpan (OneParticleSpace m hm) Set.univ) :
      Set (ScalarFockSpace m hm)) :=
    FockIsometricIntertwiner.dense_pureSpan (OneParticleSpace m hm) Set.univ
      (by simpa only [Submodule.span_univ, Submodule.top_coe] using
        (dense_univ : Dense (Set.univ : Set (OneParticleSpace m hm))))
  have hspan : Set.EqOn A B
      (SetLike.coe (FockIsometricIntertwiner.pureSpan (OneParticleSpace m hm) Set.univ) :
        Set (ScalarFockSpace m hm)) := by
    refine LinearMap.eqOn_span' (f := A.toLinearMap) (g := B.toLinearMap) ?_
    rintro _ ⟨n, v, _, rfl⟩
    change FockAntiunitary.lift _ (wedgeOneParticleConj m hm) (pureFock _ n v) =
      FockAntiunitary.lift _ (MassShellConjugation.involution m hm)
        (secondQuantization _ (poincareOneParticle m hm g) (pureFock _ n v))
    rw [FockAntiunitary.lift_pureFock, secondQuantization_pureFock,
      FockAntiunitary.lift_pureFock]
    rfl
  exact congrFun (Continuous.ext_on hd A.continuous B.continuous hspan) x

theorem wedgeFockConj_vacuum (m : ℝ) (hm : 0 < m) :
    (wedgeFockConj m hm).toFun (vacuum (OneParticleSpace m hm)) =
      vacuum (OneParticleSpace m hm) :=
  FockAntiunitary.lift_vacuum _ (wedgeOneParticleConj m hm)

theorem wedgeFockConj_comm_xBoost (m : ℝ) (hm : 0 < m) (s : ℝ)
    (x : ScalarFockSpace m hm) :
    (wedgeFockConj m hm).toFun (poincare m hm (0, xBoost s) x) =
      poincare m hm (0, xBoost s) ((wedgeFockConj m hm).toFun x) :=
  FockAntiunitary.lift_secondQuantization _ _ _ _ (wedgeOneParticleConj_comm_xBoost m hm s) x

private theorem lift_iteratedSegalField {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Θ : AntiunitaryInvolution H)
    (f : H) {Ψ : BoseFockSpace H} (hΨ : Ψ ∈ finiteParticle H) (n : ℕ) :
    FockAntiunitary.lift H Θ (iteratedSegalField f Ψ n) =
      iteratedSegalField (Θ.toFun f) (FockAntiunitary.lift H Θ Ψ) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedSegalField, FockAntiunitary.lift_segalField H Θ f
      (iteratedSegalField_mem f hΨ n), ih, iteratedSegalField]

theorem lift_segalUnitaryGroup {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Θ : AntiunitaryInvolution H)
    (f : H) (t : ℝ) (Ψ : BoseFockSpace H) :
    FockAntiunitary.lift H Θ (((segalUnitaryGroup f).U t).toClm Ψ) =
      ((segalUnitaryGroup (Θ.toFun f)).U (-t)).toClm (FockAntiunitary.lift H Θ Ψ) := by
  have hlocal (s : ℝ) (hs : |s| < segalAnalyticRadius f / 2) (Φ : BoseFockSpace H) :
      FockAntiunitary.lift H Θ (((segalUnitaryGroup f).U s).toClm Φ) =
        ((segalUnitaryGroup (Θ.toFun f)).U (-s)).toClm (FockAntiunitary.lift H Θ Φ) := by
    have hr : segalAnalyticRadius (Θ.toFun f) = segalAnalyticRadius f := by
      simp only [segalAnalyticRadius, Θ.norm_map]
    have hcore (x : BoseFockSpace H) (hx : x ∈ finiteParticle H) :
        FockAntiunitary.lift H Θ (((segalUnitaryGroup f).U s).toClm x) =
          ((segalUnitaryGroup (Θ.toFun f)).U (-s)).toClm (FockAntiunitary.lift H Θ x) := by
      have h1 := (FockAntiunitary.lift H Θ).hasSum (segalUnitaryGroup_hasSum f x hx s hs)
      have hterm (n : ℕ) :
          FockAntiunitary.lift H Θ
            (((Complex.I * (s : ℂ)) ^ n / (n.factorial : ℂ)) • iteratedSegalField f x n) =
          ((Complex.I * ((-s : ℝ) : ℂ)) ^ n / (n.factorial : ℂ)) •
            iteratedSegalField (Θ.toFun f) (FockAntiunitary.lift H Θ x) n := by
        rw [map_smulₛₗ, lift_iteratedSegalField Θ f hx]
        congr 1
        simp only [map_div₀, map_pow, map_mul, Complex.conj_I, Complex.conj_ofReal,
          map_natCast, Complex.ofReal_neg, mul_neg, neg_mul]
      simp_rw [hterm] at h1
      have hs' : |-s| < segalAnalyticRadius (Θ.toFun f) / 2 := by rwa [abs_neg, hr]
      exact h1.unique (segalUnitaryGroup_hasSum (Θ.toFun f) (FockAntiunitary.lift H Θ x)
        (FockAntiunitary.lift_mem_finiteParticle H Θ hx) (-s) hs')
    let L₁ : BoseFockSpace H →L⋆[ℂ] BoseFockSpace H :=
      (FockAntiunitary.lift H Θ).comp ((segalUnitaryGroup f).U s).toClm
    let L₂ : BoseFockSpace H →L⋆[ℂ] BoseFockSpace H :=
      ((segalUnitaryGroup (Θ.toFun f)).U (-s)).toClm.comp (FockAntiunitary.lift H Θ)
    have hcl : IsClosed {x : BoseFockSpace H | L₁ x = L₂ x} :=
      isClosed_eq L₁.continuous L₂.continuous
    exact (finiteParticle_dense H).induction (fun x hx => hcore x hx) hcl Φ
  have hr := half_pos (segalAnalyticRadius_pos f)
  obtain ⟨n, hn⟩ := exists_nat_gt (|t| / (segalAnalyticRadius f / 2))
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (abs_nonneg t) hr.le) hn
  have ht : |t / (n : ℝ)| < segalAnalyticRadius f / 2 := by
    rw [abs_div, abs_of_pos hn0, div_lt_iff₀ hn0]
    simpa only [mul_comm] using (div_lt_iff₀ hr).mp hn
  have hc : Function.Semiconj (FockAntiunitary.lift H Θ)
      (fun Φ => ((segalUnitaryGroup f).U (t / n)).toClm Φ)
      (fun Φ => ((segalUnitaryGroup (Θ.toFun f)).U (-(t / n))).toClm Φ) :=
    hlocal (t / n) ht
  have hit := hc.iterate_right n Ψ
  have h1 : (n : ℝ) * (t / n) = t := mul_div_cancel₀ _ hn0.ne'
  have h2 : (n : ℝ) * (-(t / n)) = -t := by rw [mul_neg, h1]
  simpa only [segalUnitaryGroup_iterate, h1, h2] using hit

def antiunitaryEquiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Θ : AntiunitaryInvolution H) : H ≃ₗᵢ⋆[ℂ] H where
  toFun := Θ.toFun
  invFun := Θ.toFun
  left_inv := Θ.involution
  right_inv := Θ.involution
  map_add' x y := by simpa using Θ.antilinear 1 1 x y
  map_smul' c x := by
    have h := Θ.antilinear c 0 x 0
    simpa using h
  norm_map' := Θ.norm_map

def antiunitaryConj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Θ : AntiunitaryInvolution H) (A : H →L[ℂ] H) : H →L[ℂ] H where
  toFun x := Θ.toFun (A (Θ.toFun x))
  map_add' x y := by
    change (antiunitaryEquiv Θ) (A ((antiunitaryEquiv Θ) (x + y))) =
      (antiunitaryEquiv Θ) (A ((antiunitaryEquiv Θ) x)) +
      (antiunitaryEquiv Θ) (A ((antiunitaryEquiv Θ) y))
    rw [map_add, map_add, map_add]
  map_smul' c x := by
    change (antiunitaryEquiv Θ) (A ((antiunitaryEquiv Θ) (c • x))) =
      c • (antiunitaryEquiv Θ) (A ((antiunitaryEquiv Θ) x))
    rw [map_smulₛₗ, map_smul, map_smulₛₗ, starRingEnd_self_apply]
  cont := Θ.continuous.comp (A.continuous.comp Θ.continuous)

theorem antiunitaryConj_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Θ : AntiunitaryInvolution H) (A : H →L[ℂ] H) (x : H) :
    antiunitaryConj Θ A x = Θ.toFun (A (Θ.toFun x)) := rfl

theorem antiunitaryConj_involutive {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Θ : AntiunitaryInvolution H) (A : H →L[ℂ] H) :
    antiunitaryConj Θ (antiunitaryConj Θ A) = A := by
  ext x
  simp only [antiunitaryConj_apply, Θ.involution]

theorem antiunitaryConj_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Θ : AntiunitaryInvolution H) (A B : H →L[ℂ] H) :
    antiunitaryConj Θ (A * B) = antiunitaryConj Θ A * antiunitaryConj Θ B := by
  ext x
  change Θ.toFun (A (B (Θ.toFun x))) = Θ.toFun (A (Θ.toFun (Θ.toFun (B (Θ.toFun x)))))
  rw [Θ.involution]

theorem antiunitaryConj_star {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Θ : AntiunitaryInvolution H) (A : H →L[ℂ] H) :
    antiunitaryConj Θ (star A) = star (antiunitaryConj Θ A) := by
  ext x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint (antiunitaryConj Θ A),
    ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ y (Θ.toFun ((star A) (Θ.toFun x))) = inner ℂ (Θ.toFun (A (Θ.toFun y))) x
  have hL : inner ℂ y (Θ.toFun ((star A) (Θ.toFun x))) =
      inner ℂ ((star A) (Θ.toFun x)) (Θ.toFun y) := by
    have h := Θ.antiunitary (Θ.toFun y) ((star A) (Θ.toFun x))
    rwa [Θ.involution] at h
  have hR : inner ℂ (Θ.toFun (A (Θ.toFun y))) x =
      inner ℂ (Θ.toFun x) (A (Θ.toFun y)) := by
    have h := Θ.antiunitary (A (Θ.toFun y)) (Θ.toFun x)
    rwa [Θ.involution] at h
  rw [hL, hR, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

theorem antiunitaryConj_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Θ : AntiunitaryInvolution H) (A : H →L[ℂ] H) :
    ‖antiunitaryConj Θ A‖ = ‖A‖ := by
  have hle (T : H →L[ℂ] H) : ‖antiunitaryConj Θ T‖ ≤ ‖T‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
    intro x
    rw [antiunitaryConj_apply, Θ.norm_map]
    simpa only [Θ.norm_map] using T.le_opNorm (Θ.toFun x)
  exact le_antisymm (hle A)
    (by simpa only [antiunitaryConj_involutive] using hle (antiunitaryConj Θ A))

theorem antiunitaryConj_continuous {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Θ : AntiunitaryInvolution H) : Continuous (antiunitaryConj Θ) := by
  have hdist : ∀ A B : H →L[ℂ] H, dist (antiunitaryConj Θ A) (antiunitaryConj Θ B) = dist A B := by
    intro A B
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : antiunitaryConj Θ A - antiunitaryConj Θ B = antiunitaryConj Θ (A - B) := by
      ext x
      change (antiunitaryEquiv Θ) (A (Θ.toFun x)) - (antiunitaryEquiv Θ) (B (Θ.toFun x)) =
        (antiunitaryEquiv Θ) (A (Θ.toFun x) - B (Θ.toFun x))
      rw [(antiunitaryEquiv Θ).map_sub]
    rw [hsub, antiunitaryConj_norm]
  exact (Isometry.of_dist_eq hdist).continuous

def bicommutantVN {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : StarSubalgebra ℂ (H →L[ℂ] H)) : VonNeumannAlgebra H where
  carrier := Set.centralizer (Set.centralizer (A : Set (H →L[ℂ] H)))
  mul_mem' {a b} ha hb x hx := by
    rw [← mul_assoc, ha x hx, mul_assoc, hb x hx, ← mul_assoc]
  one_mem' x _ := by simp
  add_mem' {a b} ha hb x hx := by
    rw [mul_add, add_mul, ha x hx, hb x hx]
  zero_mem' x _ := by simp
  algebraMap_mem' c x _ := by
    ext v
    simp [Algebra.algebraMap_eq_smul_one]
  star_mem' {a} ha x hx := by
    have hxstar : star x ∈ Set.centralizer (A : Set (H →L[ℂ] H)) := by
      intro y hy
      have hc := hx (star y) (star_mem hy)
      have hconj := congrArg star hc
      simpa only [star_mul, star_star] using hconj.symm
    have h1 := ha (star x) hxstar
    have h2 := congrArg star h1
    simpa only [star_mul, star_star] using h2.symm
  centralizer_centralizer' := by
    apply Set.Subset.antisymm
    · intro a ha b hb
      exact ha b (Set.subset_centralizer_centralizer hb)
    · exact Set.subset_centralizer_centralizer

theorem le_bicommutantVN {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : StarSubalgebra ℂ (H →L[ℂ] H)) :
    (A : Set (H →L[ℂ] H)) ⊆ (bicommutantVN A : Set (H →L[ℂ] H)) :=
  Set.subset_centralizer_centralizer

theorem bicommutantVN_commutant {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : StarSubalgebra ℂ (H →L[ℂ] H)) :
    ((bicommutantVN A).commutant : Set (H →L[ℂ] H)) =
      Set.centralizer (A : Set (H →L[ℂ] H)) := by
  ext x
  simp only [SetLike.mem_coe, VonNeumannAlgebra.mem_commutant_iff]
  change (∀ y ∈ Set.centralizer (Set.centralizer (A : Set (H →L[ℂ] H))), y * x = x * y) ↔
    ∀ y ∈ (A : Set (H →L[ℂ] H)), y * x = x * y
  constructor
  · intro hx y hy
    exact hx y (Set.subset_centralizer_centralizer hy)
  · intro hx y hy
    exact (hy x hx).symm

theorem antiunitaryConj_centralizer {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Θ : AntiunitaryInvolution H) (S : Set (H →L[ℂ] H)) :
    antiunitaryConj Θ '' Set.centralizer S = Set.centralizer (antiunitaryConj Θ '' S) := by
  ext T
  constructor
  · rintro ⟨A, hA, rfl⟩ B ⟨C, hC, rfl⟩
    rw [← antiunitaryConj_mul, ← antiunitaryConj_mul, hA C hC]
  · intro hT
    refine ⟨antiunitaryConj Θ T, ?_, antiunitaryConj_involutive Θ T⟩
    intro C hC
    have h1 := hT (antiunitaryConj Θ C) ⟨C, hC, rfl⟩
    have h2 := congrArg (antiunitaryConj Θ) h1
    simpa only [antiunitaryConj_mul, antiunitaryConj_involutive] using h2

theorem wedgeFockConj_regionAlgebra_right (m : ℝ) (hm : 0 < m) :
    antiunitaryConj (wedgeFockConj m hm) '' (regionAlgebra m hm rightRindlerWedge : Set _) =
      (regionAlgebra m hm leftRindlerWedge : Set _) := by
  let J := wedgeFockConj m hm
  have hgen : antiunitaryConj J '' segalUnitaryGenerators
        (localizedOneParticle m hm (WithLp.ofLp ⁻¹' rightRindlerWedge)) =
      segalUnitaryGenerators
        (localizedOneParticle m hm (WithLp.ofLp ⁻¹' leftRindlerWedge)) := by
    ext A
    constructor
    · rintro ⟨B, ⟨v, ⟨f, hf, rfl⟩, t, rfl⟩, rfl⟩
      refine ⟨(wedgeOneParticleConj m hm).toFun (massShellRestriction m hm f), ?_, -t, ?_⟩
      · refine ⟨PauliJordan.reflect (poincareActTestFn ((0, xRotPi) : PoincareCover) f), ?_,
          wedgeOneParticleConj_restriction m hm f⟩
        intro x hx
        rw [Function.mem_support, reflect_xRotPi_apply] at hx
        have hmem : WithLp.toLp 2 (wedgeReflection (WithLp.ofLp x)) ∈
            WithLp.ofLp ⁻¹' rightRindlerWedge := hf hx
        change wedgeReflection (WithLp.ofLp x) ∈ rightRindlerWedge at hmem
        have hl : wedgeReflection (wedgeReflection (WithLp.ofLp x)) ∈ leftRindlerWedge :=
          (wedgeReflection_mem_left_iff _).mpr hmem
        rwa [wedgeReflection_involutive] at hl
      · ext Ψ
        change FockAntiunitary.lift _ (wedgeOneParticleConj m hm)
          (((segalUnitaryGroup (massShellRestriction m hm f)).U t).toClm
            (FockAntiunitary.lift _ (wedgeOneParticleConj m hm) Ψ)) = _
        rw [lift_segalUnitaryGroup]
        have hll : FockAntiunitary.lift (OneParticleSpace m hm) (wedgeOneParticleConj m hm)
            (FockAntiunitary.lift (OneParticleSpace m hm) (wedgeOneParticleConj m hm) Ψ) = Ψ :=
          FockAntiunitary.lift_lift (OneParticleSpace m hm) (wedgeOneParticleConj m hm) Ψ
        rw [hll]
        rfl
    · rintro ⟨v, ⟨f, hf, rfl⟩, t, rfl⟩
      refine ⟨((segalUnitaryGroup ((wedgeOneParticleConj m hm).toFun
          (massShellRestriction m hm f))).U (-t)).toClm, ?_, ?_⟩
      · refine ⟨(wedgeOneParticleConj m hm).toFun (massShellRestriction m hm f), ?_, -t, rfl⟩
        refine ⟨PauliJordan.reflect (poincareActTestFn ((0, xRotPi) : PoincareCover) f), ?_,
          wedgeOneParticleConj_restriction m hm f⟩
        intro x hx
        rw [Function.mem_support, reflect_xRotPi_apply] at hx
        have hmem : WithLp.toLp 2 (wedgeReflection (WithLp.ofLp x)) ∈
            WithLp.ofLp ⁻¹' leftRindlerWedge := hf hx
        change wedgeReflection (WithLp.ofLp x) ∈ leftRindlerWedge at hmem
        exact (wedgeReflection_mem_left_iff _).mp hmem
      · ext Ψ
        change FockAntiunitary.lift _ (wedgeOneParticleConj m hm)
          (((segalUnitaryGroup _).U (-t)).toClm
            (FockAntiunitary.lift _ (wedgeOneParticleConj m hm) Ψ)) = _
        rw [lift_segalUnitaryGroup]
        have hll : FockAntiunitary.lift (OneParticleSpace m hm) (wedgeOneParticleConj m hm)
            (FockAntiunitary.lift (OneParticleSpace m hm) (wedgeOneParticleConj m hm) Ψ) = Ψ :=
          FockAntiunitary.lift_lift (OneParticleSpace m hm) (wedgeOneParticleConj m hm) Ψ
        rw [hll, (wedgeOneParticleConj m hm).involution, neg_neg]
        rfl
  have hsub (O V : Set MinkowskiSpace)
      (h : antiunitaryConj J '' segalUnitaryGenerators
          (localizedOneParticle m hm (WithLp.ofLp ⁻¹' O)) ⊆
        segalUnitaryGenerators (localizedOneParticle m hm (WithLp.ofLp ⁻¹' V))) :
      antiunitaryConj J '' (regionAlgebra m hm O : Set _) ⊆ (regionAlgebra m hm V : Set _) := by
    let P : StarSubalgebra ℂ (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) :=
      { carrier := {A | antiunitaryConj J A ∈ regionAlgebra m hm V}
        mul_mem' := fun {a b} ha hb => by
          show antiunitaryConj J (a * b) ∈ regionAlgebra m hm V
          rw [antiunitaryConj_mul]
          exact mul_mem ha hb
        add_mem' := fun {a b} ha hb => by
          show antiunitaryConj J (a + b) ∈ regionAlgebra m hm V
          have hadd : antiunitaryConj J (a + b) = antiunitaryConj J a + antiunitaryConj J b := by
            ext x
            change (antiunitaryEquiv J) (a (J.toFun x) + b (J.toFun x)) =
              (antiunitaryEquiv J) (a (J.toFun x)) + (antiunitaryEquiv J) (b (J.toFun x))
            exact (antiunitaryEquiv J).map_add _ _
          rw [hadd]
          exact add_mem ha hb
        algebraMap_mem' := fun c => by
          show antiunitaryConj J (algebraMap ℂ _ c) ∈ regionAlgebra m hm V
          have hsc : antiunitaryConj J (algebraMap ℂ _ c) = algebraMap ℂ _ (star c) := by
            ext x
            rw [antiunitaryConj_apply, Algebra.algebraMap_eq_smul_one,
              Algebra.algebraMap_eq_smul_one]
            change (antiunitaryEquiv J) (c • J.toFun x) = star c • x
            rw [map_smulₛₗ, show (antiunitaryEquiv J) (J.toFun x) = x from J.involution x]
            rfl
          rw [hsc]
          exact algebraMap_mem _ _
        star_mem' := fun {a} ha => by
          show antiunitaryConj J (star a) ∈ regionAlgebra m hm V
          rw [antiunitaryConj_star]
          exact star_mem ha }
    have hPcl : IsClosed (P : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) :=
      (regionAlgebra_closed m hm V).preimage (antiunitaryConj_continuous J)
    have hle : regionAlgebra m hm O ≤ P :=
      StarSubalgebra.topologicalClosure_minimal
        (StarAlgebra.adjoin_le fun A hA =>
          StarSubalgebra.le_topologicalClosure _
            (StarAlgebra.subset_adjoin ℂ _ (h ⟨A, hA, rfl⟩))) hPcl
    rintro _ ⟨A, hA, rfl⟩
    exact hle hA
  apply Set.Subset.antisymm
  · exact hsub rightRindlerWedge leftRindlerWedge hgen.subset
  · intro A hA
    refine ⟨antiunitaryConj J A, ?_, antiunitaryConj_involutive J A⟩
    have hgen' : antiunitaryConj J '' segalUnitaryGenerators
          (localizedOneParticle m hm (WithLp.ofLp ⁻¹' leftRindlerWedge)) ⊆
        segalUnitaryGenerators
          (localizedOneParticle m hm (WithLp.ofLp ⁻¹' rightRindlerWedge)) := by
      rintro _ ⟨B, hB, rfl⟩
      rw [← hgen] at hB
      rcases hB with ⟨C, hC, rfl⟩
      rwa [antiunitaryConj_involutive]
    exact hsub leftRindlerWedge rightRindlerWedge hgen' ⟨A, hA, rfl⟩

def wedgeVN (m : ℝ) (hm : 0 < m) : VonNeumannAlgebra (ScalarFockSpace m hm) :=
  bicommutantVN (regionAlgebra m hm rightRindlerWedge)

def leftWedgeVN (m : ℝ) (hm : 0 < m) : VonNeumannAlgebra (ScalarFockSpace m hm) :=
  bicommutantVN (regionAlgebra m hm leftRindlerWedge)

theorem wedgeFockConj_wedgeVN (m : ℝ) (hm : 0 < m) :
    antiunitaryConj (wedgeFockConj m hm) '' (wedgeVN m hm : Set _) =
      (leftWedgeVN m hm : Set _) := by
  change antiunitaryConj (wedgeFockConj m hm) ''
      Set.centralizer (Set.centralizer (regionAlgebra m hm rightRindlerWedge : Set _)) =
    Set.centralizer (Set.centralizer (regionAlgebra m hm leftRindlerWedge : Set _))
  rw [antiunitaryConj_centralizer, antiunitaryConj_centralizer,
    wedgeFockConj_regionAlgebra_right m hm]

theorem wedge_vacuum_cyclic (m : ℝ) (hm : 0 < m) :
    Dense {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ wedgeVN m hm ∧ a (vacuum (OneParticleSpace m hm)) = h} := by
  have hd := local_reeh_schlieder m hm isOpen_rightRindlerWedge rightRindlerWedge_nonempty
  refine hd.mono ?_
  rintro _ ⟨A, rfl⟩
  exact ⟨A.val, le_bicommutantVN _ A.property, rfl⟩

theorem wedge_vacuum_separating (m : ℝ) (hm : 0 < m) :
    ∀ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ wedgeVN m hm → a (vacuum (OneParticleSpace m hm)) = 0 → a = 0 := by
  intro a ha h0
  have hd := local_reeh_schlieder m hm isOpen_leftRindlerWedge leftRindlerWedge_nonempty
  have hcomm_L : ∀ b ∈ regionAlgebra m hm leftRindlerWedge, b * a = a * b := by
    intro b hb
    have hbc : b ∈ Set.centralizer (regionAlgebra m hm rightRindlerWedge : Set _) := by
      intro c hc
      have hloc := FreeScalarVacuumAlgebraNet.locality m hm rightRindlerWedge leftRindlerWedge
        leftRindlerWedge_subset_causalComplement ⟨c, hc⟩ ⟨b, hb⟩
      have heq := congrArg (fun X : globalAlgebra m hm =>
        (X : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) hloc.eq
      simpa [embed_coe] using heq
    exact ha b hbc
  apply ContinuousLinearMap.ext
  intro ψ
  refine congrFun (hd.equalizer a.continuous continuous_const ?_) ψ
  funext B
  change a ((B : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (vacuum (OneParticleSpace m hm))) = 0
  have hmul : a ((B : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
      (vacuum (OneParticleSpace m hm))) =
      ((B : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) * a)
        (vacuum (OneParticleSpace m hm)) := by
    rw [hcomm_L B.val B.property]
    rfl
  rw [hmul]
  change (B : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (a (vacuum (OneParticleSpace m hm))) = 0
  rw [h0, map_zero]

end RindlerGeometry

section BorelSpectralBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def compactBump (n : ℕ) : BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u : ℝ => ((max 0 (min 1 ((n : ℝ) + 1 - |u|)) : ℝ) : ℂ))
    (by fun_prop) 1 (fun u => by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _))

private theorem compactBump_hasCompactSupport (n : ℕ) :
    HasCompactSupport (compactBump n : ℝ → ℂ) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -((n : ℝ) + 1)) (b := (n : ℝ) + 1)) ?_
  intro u hu
  rw [Function.mem_support] at hu
  by_contra hnot
  apply hu
  have hgt : (n : ℝ) + 1 < |u| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with h1 | h2
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  change ((max 0 (min 1 ((n : ℝ) + 1 - |u|)) : ℝ) : ℂ) = 0
  rw [min_eq_right (by linarith), max_eq_left (by linarith), Complex.ofReal_zero]

private theorem compactBump_tendsto (u : ℝ) :
    Tendsto (fun n : ℕ => compactBump n u) atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := exists_nat_ge |u|
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  have hle : |u| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
  symm
  change ((max 0 (min 1 ((n : ℝ) + 1 - |u|)) : ℝ) : ℂ) = 1
  rw [min_eq_left (by linarith), max_eq_right zero_le_one, Complex.ofReal_one]

def borelCalculusHom (E : BorelPVM H) :
    BoundedContinuousFunction ℝ ℂ →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun f := BorelPVM.offDiagOpB E f f.continuous.measurable (C := ‖f‖) f.norm_coe_le_norm
  map_one' := by
    have h1 : (⇑(1 : BoundedContinuousFunction ℝ ℂ) : ℝ → ℂ) = fun _ => 1 := rfl
    rw [BorelPVM.offDiagOpB_congr E h1 _ _ measurable_const (C₂ := 1) (fun _ => by simp),
      BorelPVM.offDiagOpB_one]
  map_zero' := by
    have h0 : (⇑(0 : BoundedContinuousFunction ℝ ℂ) : ℝ → ℂ) = fun _ => 0 := rfl
    rw [BorelPVM.offDiagOpB_congr E h0 _ _ measurable_const (C₂ := 0) (fun _ => by simp),
      BorelPVM.offDiagOpB_zero]
  map_add' f g :=
    BorelPVM.offDiagOpB_add E f g f.continuous.measurable f.norm_coe_le_norm
      g.continuous.measurable g.norm_coe_le_norm (f + g).continuous.measurable
      (f + g).norm_coe_le_norm
  map_mul' f g := by
    change BorelPVM.offDiagOpB E (fun t => f t * g t) _ _ =
      (BorelPVM.offDiagOpB E f _ _).comp (BorelPVM.offDiagOpB E g _ _)
    rw [BorelPVM.offDiagOpB_mul E f g f.continuous.measurable f.norm_coe_le_norm
      g.continuous.measurable g.norm_coe_le_norm
      (g.continuous.measurable.mul f.continuous.measurable)
      (Cp := ‖g‖ * ‖f‖) (fun t => by
        rw [norm_mul]
        exact mul_le_mul (g.norm_coe_le_norm t) (f.norm_coe_le_norm t) (norm_nonneg _)
          (norm_nonneg _))]
    exact BorelPVM.offDiagOpB_congr E (funext fun t => mul_comm (f t) (g t)) _ _ _ _
  commutes' c := by
    have hsm : (⇑(algebraMap ℂ (BoundedContinuousFunction ℝ ℂ) c) : ℝ → ℂ) =
        fun _ => c • (1 : ℂ) := by
      funext _; simp [Algebra.algebraMap_eq_smul_one]
    rw [BorelPVM.offDiagOpB_congr E hsm _ _ measurable_const (C₂ := ‖c‖)
      (fun _ => by simp),
      BorelPVM.offDiagOpB_const_smul E c (fun _ => (1 : ℂ)) measurable_const
        (C := 1) (fun _ => by simp) measurable_const (Cs := ‖c‖) (fun _ => by simp),
      BorelPVM.offDiagOpB_one, Algebra.algebraMap_eq_smul_one]
  map_star' f := by
    rw [ContinuousLinearMap.star_eq_adjoint, BorelPVM.offDiagOpB_adjoint]
    exact BorelPVM.offDiagOpB_congr E rfl _ _ _ _

def borelRealSpectralCalculus (E : BorelPVM H) : RealSpectralCalculus H where
  calculus := borelCalculusHom E
  nondegenerate := by
    rw [dense_iff_closure_eq]
    ext x
    simp only [Set.mem_univ, iff_true]
    have ht : Tendsto (fun n : ℕ => borelCalculusHom E (compactBump n) x) atTop (𝓝 x) := by
      have h := BorelPVM.offDiagOpB_tendsto_strong E
        (g := fun n => (compactBump n : ℝ → ℂ)) (G := fun _ => (1 : ℂ)) (C := 1)
        (fun n => (compactBump n).continuous.measurable)
        (fun n u => by
          change ‖((max 0 (min 1 ((n : ℝ) + 1 - |u|)) : ℝ) : ℂ)‖ ≤ 1
          rw [Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
          exact max_le zero_le_one (min_le_left _ _))
        measurable_const (fun _ => by simp) compactBump_tendsto x
      rw [BorelPVM.offDiagOpB_one, _root_.one_apply_eq_self] at h
      refine h.congr fun n => ?_
      exact congrArg (fun T : H →L[ℂ] H => T x) (BorelPVM.offDiagOpB_congr E rfl _ _ _ _)
    exact mem_closure_of_tendsto ht (Eventually.of_forall fun n =>
      ⟨compactBump n, compactBump_hasCompactSupport n, x, rfl⟩)

theorem borelRealSpectralCalculus_unitary_eq (E : BorelPVM H) (t : ℝ) :
    (borelRealSpectralCalculus E).unitary t = ((BorelPVM.stoneGroupB E).U t).toClm := by
  rw [BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB]
  change BorelPVM.offDiagOpB E (spectralCharacter t) _ _ =
    BorelPVM.offDiagOpB E (expFun t) _ _
  refine BorelPVM.offDiagOpB_congr E (funext fun u => ?_) _ _ _ _
  change Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) =
    Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))
  congr 1
  push_cast
  ring

theorem strip_eq_zero_of_real_eq_zero {b : ℝ} (hb : 0 < b) {f : ℂ → ℂ}
    (hcont : ContinuousOn f {z : ℂ | 0 ≤ z.im ∧ z.im ≤ b})
    (hdiff : ∀ z : ℂ, 0 < z.im → z.im < b → DifferentiableAt ℂ f z)
    (hreal : ∀ t : ℝ, f (t : ℂ) = 0) :
    ∀ z : ℂ, 0 ≤ z.im → z.im ≤ b → f z = 0 := by
  let U : Set ℂ := {z : ℂ | -b < z.im ∧ z.im < b}
  have hUopen : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hUconn : IsPreconnected U := by
    have hconv : Convex ℝ U := by
      intro x hx y hy a b' ha hb' hab
      refine ⟨?_, ?_⟩
      · change -b < (a • x + b' • y).im
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        by_cases ha0 : a = 0
        · subst ha0; simp at hab; subst hab; linarith [hy.1]
        · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have h1 : a * (-b) < a * x.im := mul_lt_mul_of_pos_left hx.1 hap
          have h2 : b' * (-b) ≤ b' * y.im := mul_le_mul_of_nonneg_left hy.1.le hb'
          nlinarith
      · change (a • x + b' • y).im < b
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        by_cases ha0 : a = 0
        · subst ha0; simp at hab; subst hab; linarith [hy.2]
        · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have h1 : a * x.im < a * b := mul_lt_mul_of_pos_left hx.2 hap
          have h2 : b' * y.im ≤ b' * b := mul_le_mul_of_nonneg_left hy.2.le hb'
          nlinarith
    exact hconv.isPreconnected
  let g : ℂ → ℂ := fun z => if 0 ≤ z.im then f z else 0
  have hgcont : ContinuousOn g U := by
    have hp : closure {z : ℂ | 0 ≤ z.im} ⊆ {z | 0 ≤ z.im} :=
      closure_minimal subset_rfl (isClosed_le continuous_const Complex.continuous_im)
    have hm : closure {z : ℂ | ¬0 ≤ z.im} ⊆ {z | z.im ≤ 0} :=
      closure_minimal (fun _ hz => le_of_not_ge hz)
        (isClosed_le Complex.continuous_im continuous_const)
    apply ContinuousOn.if
    · intro z hz
      have hfront := hz.2
      rw [frontier_eq_closure_inter_closure] at hfront
      have him : z.im = 0 := le_antisymm (hm hfront.2) (hp hfront.1)
      have he : (z.re : ℂ) = z := Complex.ext rfl (by simpa using him.symm)
      simpa only [he] using hreal z.re
    · exact hcont.mono (fun z hz => ⟨hp hz.2, hz.1.2.le⟩)
    · exact continuousOn_const
  have hgdiff : DifferentiableOn ℂ g U := by
    apply RealAxisGluing.differentiableOn_of_off_axis hUopen hgcont
    intro z hz hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · apply (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hneg] with w hw
      have hw' : ¬(0 ≤ w.im) := not_le.mpr hw
      simp only [g, hw', ↓reduceIte]
    · apply (hdiff z hpos hz.2).congr_of_eventuallyEq
      have hop : IsOpen {w : ℂ | (0 : ℝ) < w.im} := isOpen_lt continuous_const Complex.continuous_im
      filter_upwards [hop.mem_nhds hpos] with w hw
      simp only [g, le_of_lt hw, ↓reduceIte]
  have hgan : AnalyticOnNhd ℂ g U := hgdiff.analyticOnNhd hUopen
  let z₀ : ℂ := -(b / 2) * Complex.I
  have hz₀U : z₀ ∈ U := by
    refine ⟨?_, ?_⟩ <;> simp [z₀] <;> linarith
  have hgev : g =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds
      (show z₀.im < 0 by simp [z₀]; linarith)] with w hw
    have hw' : ¬(0 ≤ w.im) := not_le.mpr hw
    simp only [g, hw', ↓reduceIte]
    rfl
  have hzeroU : EqOn g 0 U :=
    hgan.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUconn hz₀U hgev
  intro z hz0 hzb
  by_cases hlt : z.im < b
  · have hgz := hzeroU ⟨by linarith, hlt⟩
    simpa only [g, hz0, ↓reduceIte, Pi.zero_apply] using hgz
  · have heq : z.im = b := le_antisymm hzb (le_of_not_gt hlt)
    let seq : ℕ → ℂ := fun n => (z.re : ℂ) + (((b - b / (n + 2 : ℝ)) : ℝ) : ℂ) * Complex.I
    have hlim : Tendsto seq atTop (𝓝 z) := by
      have hre : Tendsto (fun _ : ℕ => z.re) atTop (𝓝 z.re) := tendsto_const_nhds
      have him : Tendsto (fun n : ℕ => b - b / (n + 2 : ℝ)) atTop (𝓝 z.im) := by
        rw [heq]
        have hdiv : Tendsto (fun n : ℕ => b / (n + 2 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
      have hc := (Complex.continuous_ofReal.tendsto z.re).comp hre
      have hi := ((Complex.continuous_ofReal.tendsto z.im).comp him).mul
        (tendsto_const_nhds (x := Complex.I))
      have hadd := hc.add hi
      rw [Complex.re_add_im z] at hadd
      exact hadd
    have hmem : ∀ n : ℕ, seq n ∈ {w : ℂ | 0 ≤ w.im ∧ w.im ≤ b} := by
      intro n
      have hp : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hle : b / ((n : ℝ) + 2) ≤ b :=
        div_le_self hb.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      refine ⟨?_, ?_⟩
      · simp only [seq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add]
        linarith
      · simp only [seq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add]
        have : 0 < b / ((n : ℝ) + 2) := div_pos hb hp
        linarith
    have hseq0 : ∀ n : ℕ, f (seq n) = 0 := by
      intro n
      have hp : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hdiv_pos : 0 < b / ((n : ℝ) + 2) := div_pos hb hp
      have h1 := hmem n
      have h2 : (seq n).im < b := by
        simp only [seq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add]
        linarith
      have hgz := hzeroU ⟨by linarith [h1.1], h2⟩
      simpa only [g, h1.1, ↓reduceIte, Pi.zero_apply] using hgz
    have hft : Tendsto (fun n => f (seq n)) atTop (𝓝 (f z)) :=
      (hcont z ⟨hz0, hzb⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
          (Eventually.of_forall hmem))
    exact tendsto_nhds_unique hft (by simpa only [hseq0] using tendsto_const_nhds)

private theorem proj_Icc_tendsto_self (E : BorelPVM H) (x : H) :
    Tendsto (fun n : ℕ => (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm x)
      atTop (𝓝 x) := by
  have h := BorelPVM.offDiagOpB_tendsto_strong E
    (g := fun n u => (Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) u)
    (G := fun _ => (1 : ℂ)) (C := 1)
    (fun n => measurable_const.indicator measurableSet_Icc)
    (fun n u => by
      by_cases hu : u ∈ Icc (-(n : ℝ)) n <;>
        simp [indicator_of_mem, indicator_of_notMem, hu])
    measurable_const (fun _ => by simp)
    (fun u => by
      obtain ⟨N, hN⟩ := exists_nat_ge |u|
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [indicator_of_mem (abs_le.mp (hN.trans (Nat.cast_le.mpr hn)))]) x
  rw [BorelPVM.offDiagOpB_one, _root_.one_apply_eq_self] at h
  refine h.congr fun n => ?_
  rw [BorelPVM.offDiagOpB_indicator]

private theorem integrable_exp_of_Icc_bound (μ : Measure ℝ) [IsFiniteMeasure μ] (B : ℝ)
    (hB : ∀ n : ℕ, ∫ u, (Icc (-(n : ℝ)) n).indicator (fun u => Real.exp u) u ∂μ ≤ B) :
    Integrable (fun u : ℝ => Real.exp u) μ := by
  refine ⟨Real.continuous_exp.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hmono : ∀ u : ℝ, ENNReal.ofReal (Real.exp u) =
      ⨆ n : ℕ, ENNReal.ofReal ((Icc (-(n : ℝ)) n).indicator (fun u => Real.exp u) u) := by
    intro u
    apply le_antisymm
    · obtain ⟨N, hN⟩ := exists_nat_ge |u|
      refine le_iSup_of_le N ?_
      rw [indicator_of_mem (abs_le.mp hN)]
    · refine iSup_le fun n => ENNReal.ofReal_le_ofReal ?_
      by_cases hu : u ∈ Icc (-(n : ℝ)) n
      · rw [indicator_of_mem hu]
      · rw [indicator_of_notMem hu]; exact (Real.exp_pos u).le
  have hmeas (n : ℕ) : Measurable (fun u : ℝ =>
      ENNReal.ofReal ((Icc (-(n : ℝ)) n).indicator (fun u => Real.exp u) u)) :=
    (Real.continuous_exp.measurable.indicator measurableSet_Icc).ennreal_ofReal
  have hmon : Monotone (fun n : ℕ => fun u : ℝ =>
      ENNReal.ofReal ((Icc (-(n : ℝ)) n).indicator (fun u => Real.exp u) u)) := by
    intro m n hmn u
    apply ENNReal.ofReal_le_ofReal
    by_cases hm : u ∈ Icc (-(m : ℝ)) m
    · have hn : u ∈ Icc (-(n : ℝ)) n :=
        ⟨by linarith [Nat.cast_le (α := ℝ).mpr hmn, hm.1],
         hm.2.trans (Nat.cast_le.mpr hmn)⟩
      rw [indicator_of_mem hm, indicator_of_mem hn]
    · rw [indicator_of_notMem hm]
      by_cases hn : u ∈ Icc (-(n : ℝ)) n
      · rw [indicator_of_mem hn]; exact (Real.exp_pos u).le
      · rw [indicator_of_notMem hn]
  have hnorm : (fun u : ℝ => (‖Real.exp u‖ₑ : ENNReal)) =
      fun u => ENNReal.ofReal (Real.exp u) :=
    funext fun u => Real.eNorm_eq_ofReal (Real.exp_pos u).le
  rw [hnorm]
  simp_rw [hmono]
  rw [lintegral_iSup hmeas hmon]
  refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := B))
  have hi_n : Integrable (fun u : ℝ =>
      (Icc (-(n : ℝ)) n).indicator (fun u => Real.exp u) u) μ := by
    refine (integrable_const (Real.exp n)).mono'
      (Real.continuous_exp.measurable.indicator measurableSet_Icc).aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    by_cases hu : u ∈ Icc (-(n : ℝ)) n
    · rw [indicator_of_mem hu, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr hu.2
    · rw [indicator_of_notMem hu, norm_zero]
      exact (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hi_n (ae_of_all _ fun u => by
    change 0 ≤ (Icc (-(n : ℝ)) n).indicator (fun u => Real.exp u) u
    by_cases hu : u ∈ Icc (-(n : ℝ)) n
    · rw [indicator_of_mem hu]; exact (Real.exp_pos _).le
    · rw [indicator_of_notMem hu])]
  exact ENNReal.ofReal_le_ofReal (hB n)

private theorem borelPVM_proj_compl_apply (E : BorelPVM H) {S : Set ℝ}
    (hS : MeasurableSet S) (x : H) :
    (E.proj Sᶜ hS.compl).toClm x = x - (E.proj S hS).toClm x := by
  have hpair := E.proj_pair_add hS hS.compl disjoint_compl_right x
  have hu : E.proj (S ∪ Sᶜ) (hS.union hS.compl) = E.proj Set.univ MeasurableSet.univ := by
    congr 1; exact Set.union_compl_self S
  rw [hu, E.proj_univ] at hpair
  have h1 : (OrthogonalProjection.id : OrthogonalProjection H).toClm x = x := rfl
  rw [h1] at hpair
  exact eq_sub_of_add_eq' hpair.symm

theorem halfGraph_of_proj_Icc_eq (E : BorelPVM H) {x y : H}
    (hproj : ∀ n : ℕ,
      (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm y =
        (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
          ((borelRealSpectralCalculus E).calculus (halfExponentialCutoff n) x)) :
    (x, y) ∈ (borelRealSpectralCalculus E).halfGraph := by
  let μ := BorelPVM.scalarPVMMeasureB E x
  let D := borelRealSpectralCalculus E
  have hnorm_trunc (n : ℕ) :
      ∫ u, (Icc (-(n : ℝ)) n).indicator (fun u => Real.exp u) u ∂μ ≤ ‖y‖ ^ 2 := by
    let g : ℝ → ℂ := fun u =>
      (Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) u * (halfExponentialCutoff n u)
    have hmg : Measurable g :=
      (measurable_const.indicator measurableSet_Icc).mul
        (halfExponentialCutoff n).continuous.measurable
    have hbg : ∀ u, ‖g u‖ ≤ ‖halfExponentialCutoff n‖ := fun u => by
      by_cases hu : u ∈ Icc (-(n : ℝ)) n
      · simp only [g, indicator_of_mem hu, one_mul]
        exact (halfExponentialCutoff n).norm_coe_le_norm u
      · simp only [g, indicator_of_notMem hu, zero_mul, norm_zero]
        exact norm_nonneg _
    have hop : (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
          (D.calculus (halfExponentialCutoff n) x) =
        BorelPVM.offDiagOpB E g hmg hbg x :=
      congrArg (fun T : H →L[ℂ] H => T x) (BorelPVM.offDiagOpB_proj_left_of E
        (halfExponentialCutoff n) (halfExponentialCutoff n).continuous.measurable
        (halfExponentialCutoff n).norm_coe_le_norm measurableSet_Icc hmg hbg)
    have hsq := BorelPVM.norm_offDiagOpB_apply_sq E g hmg hbg x
    rw [← hop, ← hproj n] at hsq
    have hle : ‖(E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm y‖ ^ 2 ≤ ‖y‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).norm_apply_le y) 2
    have hfun : (fun u => ‖g u‖ ^ 2) =
        fun u => (Icc (-(n : ℝ)) n).indicator (fun u => Real.exp u) u := by
      funext u
      by_cases hu : u ∈ Icc (-(n : ℝ)) n
      · simp only [g, indicator_of_mem hu, one_mul]
        change ‖(Real.exp (min (n : ℝ) u / 2) : ℂ)‖ ^ 2 = Real.exp u
        rw [min_eq_right hu.2, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          sq, ← Real.exp_add, add_halves]
      · simp [g, indicator_of_notMem hu]
    rw [hfun] at hsq
    linarith
  have hint_exp : Integrable (fun u : ℝ => Real.exp u) μ :=
    integrable_exp_of_Icc_bound μ (‖y‖ ^ 2) hnorm_trunc
  have h1 : Tendsto (fun n : ℕ =>
      (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm y) atTop (𝓝 y) :=
    proj_Icc_tendsto_self E y
  have h2 : Tendsto (fun n : ℕ =>
      D.calculus (halfExponentialCutoff n) x -
        (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
          (D.calculus (halfExponentialCutoff n) x)) atTop (𝓝 0) := by
    have htail (n : ℕ) :
        ‖D.calculus (halfExponentialCutoff n) x -
          (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
            (D.calculus (halfExponentialCutoff n) x)‖ ^ 2 ≤
          ∫ u, (Icc (-(n : ℝ)) n)ᶜ.indicator (fun u => Real.exp u) u ∂μ := by
      let S := Icc (-(n : ℝ)) n
      let f : ℝ → ℂ := fun u => Sᶜ.indicator (fun _ => (1 : ℂ)) u * halfExponentialCutoff n u
      have hmf : Measurable f :=
        (measurable_const.indicator measurableSet_Icc.compl).mul
          (halfExponentialCutoff n).continuous.measurable
      have hbf : ∀ u, ‖f u‖ ≤ ‖halfExponentialCutoff n‖ := fun u => by
        by_cases hu : u ∈ Sᶜ
        · simp only [f, indicator_of_mem hu, one_mul]
          exact (halfExponentialCutoff n).norm_coe_le_norm u
        · simp only [f, indicator_of_notMem hu, zero_mul, norm_zero]
          exact norm_nonneg _
      have hdiff : D.calculus (halfExponentialCutoff n) x -
          (E.proj S measurableSet_Icc).toClm (D.calculus (halfExponentialCutoff n) x) =
          BorelPVM.offDiagOpB E f hmf hbf x := by
        rw [← borelPVM_proj_compl_apply E measurableSet_Icc]
        exact congrArg (fun T : H →L[ℂ] H => T x) (BorelPVM.offDiagOpB_proj_left_of E
          (halfExponentialCutoff n) (halfExponentialCutoff n).continuous.measurable
          (halfExponentialCutoff n).norm_coe_le_norm measurableSet_Icc.compl hmf hbf)
      rw [hdiff, BorelPVM.norm_offDiagOpB_apply_sq]
      apply integral_mono_of_nonneg (ae_of_all _ fun u => sq_nonneg _)
        (hint_exp.indicator measurableSet_Icc.compl)
      refine ae_of_all _ fun u => ?_
      by_cases hu : u ∈ Sᶜ
      · simp only [f, indicator_of_mem hu, one_mul]
        rw [indicator_of_mem hu]
        change ‖(Real.exp (min (n : ℝ) u / 2) : ℂ)‖ ^ 2 ≤ Real.exp u
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          sq, ← Real.exp_add, add_halves]
        exact Real.exp_le_exp.mpr (min_le_right _ _)
      · simp only [f, indicator_of_notMem hu, zero_mul, norm_zero, zero_pow (by decide : 2 ≠ 0)]
        rw [indicator_of_notMem hu]
    have hdom : Tendsto (fun n : ℕ =>
        ∫ u, (Icc (-(n : ℝ)) n)ᶜ.indicator (fun u => Real.exp u) u ∂μ) atTop (𝓝 0) := by
      have ht := tendsto_integral_of_dominated_convergence (fun u => Real.exp u)
        (fun n =>
          (Real.continuous_exp.measurable.indicator measurableSet_Icc.compl).aestronglyMeasurable)
        hint_exp
        (fun n => ae_of_all _ fun u => by
          by_cases hu : u ∈ (Icc (-(n : ℝ)) n)ᶜ
          · rw [indicator_of_mem hu, Real.norm_of_nonneg (Real.exp_pos _).le]
          · rw [indicator_of_notMem hu, norm_zero]; exact (Real.exp_pos _).le)
        (ae_of_all _ fun u => by
          obtain ⟨N, hN⟩ := exists_nat_ge |u|
          apply tendsto_const_nhds.congr'
          filter_upwards [eventually_ge_atTop N] with n hn
          have hu : u ∉ (Icc (-(n : ℝ)) n)ᶜ :=
            not_not.mpr (abs_le.mp (hN.trans (Nat.cast_le.mpr hn)))
          exact (indicator_of_notMem hu _).symm)
      simpa only [integral_zero] using ht
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq0 : Tendsto (fun n : ℕ =>
        ‖D.calculus (halfExponentialCutoff n) x -
          (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
            (D.calculus (halfExponentialCutoff n) x)‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun n => sq_nonneg _) htail hdom
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have hsum := h2.add h1
  rw [zero_add] at hsum
  refine hsum.congr fun n => ?_
  rw [hproj n, sub_add_cancel]

private def stripPhase (n : ℕ) (z : ℂ) (u : ℝ) : ℂ :=
  (Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) u *
    Complex.exp (-Complex.I * z * (u : ℂ) / (2 * (Real.pi : ℂ)))

private def stripPhaseDeriv (n : ℕ) (z : ℂ) (u : ℝ) : ℂ :=
  (-Complex.I * (u : ℂ) / (2 * (Real.pi : ℂ))) * stripPhase n z u

private theorem stripPhase_measurable (n : ℕ) (z : ℂ) : Measurable (stripPhase n z) := by
  unfold stripPhase
  exact (measurable_const.indicator measurableSet_Icc).mul (by fun_prop)

private theorem stripPhase_bound (n : ℕ) (z : ℂ) (u : ℝ) :
    ‖stripPhase n z u‖ ≤ Real.exp (|z.im| * (n : ℝ) / (2 * Real.pi)) := by
  by_cases hu : u ∈ Icc (-(n : ℝ)) n
  · rw [stripPhase, indicator_of_mem hu, one_mul, Complex.norm_exp]
    have hre : (-Complex.I * z * (u : ℂ) / (2 * (Real.pi : ℂ))).re =
        z.im * u / (2 * Real.pi) := by
      have hnum : -Complex.I * z * (u : ℂ) / (2 * (Real.pi : ℂ)) =
          (-Complex.I * z * (u : ℂ)) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
        push_cast; ring
      rw [hnum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.mul_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hre]
    apply Real.exp_le_exp.mpr
    have hu_le : |u| ≤ (n : ℝ) := abs_le.mpr hu
    have hmul : z.im * u ≤ |z.im| * (n : ℝ) :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hu_le (abs_nonneg _))
    exact div_le_div_of_nonneg_right hmul (by positivity)
  · rw [stripPhase, indicator_of_notMem hu, zero_mul, norm_zero]
    exact (Real.exp_pos _).le

private theorem stripPhase_hasDerivAt (n : ℕ) (u : ℝ) (z : ℂ) :
    HasDerivAt (fun w => stripPhase n w u) (stripPhaseDeriv n z u) z := by
  have h1 : HasDerivAt (fun w : ℂ => -Complex.I * w * (u : ℂ) / (2 * (Real.pi : ℂ)))
      (-Complex.I * (u : ℂ) / (2 * (Real.pi : ℂ))) z := by
    have h := ((((hasDerivAt_id z).const_mul (-Complex.I)).mul_const (u : ℂ)).div_const
      (2 * (Real.pi : ℂ)))
    refine h.congr_deriv ?_
    ring
  have h2 := (h1.cexp).const_mul ((Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) u)
  refine h2.congr_deriv ?_
  unfold stripPhaseDeriv stripPhase
  ring

private theorem differentiable_integral_stripPhase (n : ℕ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Differentiable ℂ (fun z : ℂ => ∫ u, stripPhase n z u ∂μ) := by
  intro z₀
  let R : ℝ := |z₀.im| + 1
  have hball : Metric.ball z₀ 1 ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ zero_lt_one
  have hi : Integrable (stripPhase n z₀) μ :=
    (integrable_const _).mono' (stripPhase_measurable n z₀).aestronglyMeasurable
      (ae_of_all _ (stripPhase_bound n z₀))
  have hdm : AEStronglyMeasurable (stripPhaseDeriv n z₀) μ :=
    ((measurable_const.mul Complex.measurable_ofReal).div_const _ |>.mul
      (stripPhase_measurable n z₀)).aestronglyMeasurable
  let B : ℝ := ((n : ℝ) / (2 * Real.pi)) * Real.exp (R * (n : ℝ) / (2 * Real.pi))
  have hd_bound : ∀ᵐ u ∂μ, ∀ w ∈ Metric.ball z₀ 1, ‖stripPhaseDeriv n w u‖ ≤ B := by
    refine ae_of_all _ fun u w hw => ?_
    by_cases hu : u ∈ Icc (-(n : ℝ)) n
    · have hwim : |w.im| ≤ R := by
        have hd : ‖w - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have him : |w.im - z₀.im| ≤ ‖w - z₀‖ := by
          simpa only [Complex.sub_im] using Complex.abs_im_le_norm (w - z₀)
        have htri : |w.im| ≤ |w.im - z₀.im| + |z₀.im| := by
          simpa [sub_add_cancel] using abs_add_le (w.im - z₀.im) z₀.im
        dsimp [R]
        linarith
      rw [stripPhaseDeriv, norm_mul, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      refine mul_le_mul (div_le_div_of_nonneg_right (abs_le.mpr hu) (by positivity))
        ((stripPhase_bound n w u).trans (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hwim (Nat.cast_nonneg n)) (by positivity))))
        (norm_nonneg _) (by positivity)
    · simp only [stripPhaseDeriv, stripPhase, indicator_of_notMem hu, zero_mul, mul_zero,
        norm_zero]
      dsimp [B]
      positivity
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball
    (Eventually.of_forall fun w => (stripPhase_measurable n w).aestronglyMeasurable) hi hdm
    hd_bound (integrable_const B)
    (ae_of_all _ fun u w _ => stripPhase_hasDerivAt n u w)).2.differentiableAt

private theorem differentiable_offDiagIntegralB_stripPhase (E : BorelPVM H) (n : ℕ) (w x : H) :
    Differentiable ℂ (fun z : ℂ => BorelPVM.offDiagIntegralB E (stripPhase n z) w x) := by
  unfold BorelPVM.offDiagIntegralB
  exact ((((differentiable_integral_stripPhase n _).sub
    (differentiable_integral_stripPhase n _)).add
      (((differentiable_integral_stripPhase n _).sub
        (differentiable_integral_stripPhase n _)).mul_const Complex.I)).div_const 4)

theorem halfGraph_of_weak_strip (E : BorelPVM H) {x y : H} {F : ℂ → H}
    (hcont : ∀ v : H, ContinuousOn (fun z => inner ℂ v (F z))
      {z : ℂ | 0 ≤ z.im ∧ z.im ≤ Real.pi})
    (hdiff : ∀ v : H, ∀ z : ℂ, 0 < z.im → z.im < Real.pi →
      DifferentiableAt ℂ (fun w => inner ℂ v (F w)) z)
    (hreal : ∀ σ : ℝ, F (σ : ℂ) =
      (borelRealSpectralCalculus E).unitary (-σ / (2 * Real.pi)) x)
    (htop : F ((Real.pi : ℂ) * Complex.I) = y) :
    (x, y) ∈ (borelRealSpectralCalculus E).halfGraph := by
  apply halfGraph_of_proj_Icc_eq E
  intro n
  let S := Icc (-(n : ℝ)) n
  let P := (E.proj S measurableSet_Icc).toClm
  apply ext_inner_left ℂ
  intro v
  let w : H := P v
  have hPsa : ∀ a b : H, inner ℂ a (P b) = inner ℂ (P a) b := fun a b =>
    ((E.proj S measurableSet_Icc).self_adjoint a b).symm
  have hPid : P w = w := by
    have hsq := (E.proj S measurableSet_Icc).idempotent
    exact congrArg (fun T : H →L[ℂ] H => T v) hsq
  let g : ℂ → ℂ := fun z => BorelPVM.offDiagIntegralB E (stripPhase n z) w x
  have hg_diff : Differentiable ℂ g := differentiable_offDiagIntegralB_stripPhase E n w x
  have hmatch_real : ∀ σ : ℝ, inner ℂ w (F (σ : ℂ)) - g (σ : ℂ) = 0 := by
    intro σ
    rw [hreal σ, sub_eq_zero]
    have h1 : g (σ : ℂ) = inner ℂ w
        (BorelPVM.offDiagOpB E (stripPhase n (σ : ℂ)) (stripPhase_measurable n _)
          (stripPhase_bound n _) x) :=
      (BorelPVM.offDiagOpB_inner E _ _ _ w x).symm
    have hfun : stripPhase n (σ : ℂ) =
        fun u => S.indicator (fun _ => (1 : ℂ)) u *
          spectralCharacter (-σ / (2 * Real.pi)) u := by
      funext u
      unfold stripPhase
      congr 1
      change Complex.exp (-Complex.I * (σ : ℂ) * (u : ℂ) / (2 * (Real.pi : ℂ))) =
        Complex.exp (((-σ / (2 * Real.pi) * u : ℝ) : ℂ) * Complex.I)
      congr 1
      push_cast
      ring
    have hbd1 : ∀ u, ‖S.indicator (fun _ => (1 : ℂ)) u *
        spectralCharacter (-σ / (2 * Real.pi)) u‖ ≤ ‖spectralCharacter (-σ / (2 * Real.pi))‖ := by
      intro u
      by_cases hu : u ∈ S
      · simp only [indicator_of_mem hu, one_mul]
        exact (spectralCharacter (-σ / (2 * Real.pi))).norm_coe_le_norm u
      · simp only [indicator_of_notMem hu, zero_mul, norm_zero]
        exact norm_nonneg _
    have hm1 : Measurable (fun u => S.indicator (fun _ => (1 : ℂ)) u *
        spectralCharacter (-σ / (2 * Real.pi)) u) :=
      (measurable_const.indicator measurableSet_Icc).mul
        (spectralCharacter _).continuous.measurable
    rw [h1, BorelPVM.offDiagOpB_congr E hfun _ _ hm1 hbd1]
    have hpl := BorelPVM.offDiagOpB_proj_left_of E (spectralCharacter (-σ / (2 * Real.pi)))
      (spectralCharacter _).continuous.measurable
      (spectralCharacter _).norm_coe_le_norm measurableSet_Icc hm1 hbd1
    have hplx := congrArg (fun T : H →L[ℂ] H => T x) hpl
    rw [← hplx]
    change inner ℂ w ((borelRealSpectralCalculus E).unitary (-σ / (2 * Real.pi)) x) =
      inner ℂ w (P ((borelRealSpectralCalculus E).unitary (-σ / (2 * Real.pi)) x))
    rw [hPsa, hPid]
  have hzero := strip_eq_zero_of_real_eq_zero Real.pi_pos
    ((hcont w).sub hg_diff.continuous.continuousOn)
    (fun z hz0 hzpi => (hdiff w z hz0 hzpi).sub (hg_diff z))
    hmatch_real ((Real.pi : ℂ) * Complex.I) (by simp [Real.pi_pos.le]) (by simp)
  dsimp only [Pi.sub_apply] at hzero
  rw [htop, sub_eq_zero] at hzero
  have htop_eq : g ((Real.pi : ℂ) * Complex.I) =
      inner ℂ v (P ((borelRealSpectralCalculus E).calculus (halfExponentialCutoff n) x)) := by
    have h1 : g ((Real.pi : ℂ) * Complex.I) = inner ℂ w
        (BorelPVM.offDiagOpB E (stripPhase n ((Real.pi : ℂ) * Complex.I))
          (stripPhase_measurable n _) (stripPhase_bound n _) x) :=
      (BorelPVM.offDiagOpB_inner E _ _ _ w x).symm
    have hfun : stripPhase n ((Real.pi : ℂ) * Complex.I) =
        fun u => S.indicator (fun _ => (1 : ℂ)) u * halfExponentialCutoff n u := by
      funext u
      by_cases hu : u ∈ S
      · rw [stripPhase, indicator_of_mem hu, one_mul, one_mul]
        change Complex.exp (-Complex.I * ((Real.pi : ℂ) * Complex.I) * (u : ℂ) /
          (2 * (Real.pi : ℂ))) = (Real.exp (min (n : ℝ) u / 2) : ℂ)
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
        have hexp : -Complex.I * ((Real.pi : ℂ) * Complex.I) * (u : ℂ) /
            (2 * (Real.pi : ℂ)) = ((u / 2 : ℝ) : ℂ) := by
          have hi : -Complex.I * ((Real.pi : ℂ) * Complex.I) = (Real.pi : ℂ) := by
            linear_combination -(Real.pi : ℂ) * Complex.I_sq
          rw [hi, Complex.ofReal_div, Complex.ofReal_ofNat]
          field_simp [hpi]
        rw [hexp, Complex.ofReal_exp, min_eq_right hu.2]
      · have hu' : u ∉ Icc (-(n : ℝ)) n := hu
        rw [stripPhase, indicator_of_notMem hu', zero_mul, zero_mul]
    have hm1 : Measurable (fun u => S.indicator (fun _ => (1 : ℂ)) u *
        halfExponentialCutoff n u) :=
      (measurable_const.indicator measurableSet_Icc).mul
        (halfExponentialCutoff n).continuous.measurable
    have hb1 : ∀ u, ‖S.indicator (fun _ => (1 : ℂ)) u * halfExponentialCutoff n u‖ ≤
        ‖halfExponentialCutoff n‖ := fun u => by
      by_cases hu : u ∈ S
      · simp only [indicator_of_mem hu, one_mul]
        exact (halfExponentialCutoff n).norm_coe_le_norm u
      · simp only [indicator_of_notMem hu, zero_mul, norm_zero]
        exact norm_nonneg _
    rw [h1, BorelPVM.offDiagOpB_congr E hfun _ _ hm1 hb1]
    have hpl := BorelPVM.offDiagOpB_proj_left_of E (halfExponentialCutoff n)
      (halfExponentialCutoff n).continuous.measurable
      (halfExponentialCutoff n).norm_coe_le_norm measurableSet_Icc hm1 hb1
    have hplx := congrArg (fun T : H →L[ℂ] H => T x) hpl
    rw [← hplx]
    change inner ℂ (P v)
      (P ((borelRealSpectralCalculus E).calculus (halfExponentialCutoff n) x)) = _
    rw [← hPsa, ← ContinuousLinearMap.comp_apply, (E.proj S measurableSet_Icc).idempotent]
  rw [hPsa, hzero, htop_eq]

def flipBorelPVM (E : BorelPVM H) : BorelPVM H where
  proj S hS := E.proj (Neg.neg ⁻¹' S) (measurable_neg hS)
  proj_empty := by simpa only [Set.preimage_empty] using E.proj_empty
  proj_univ := by simpa only [Set.preimage_univ] using E.proj_univ
  proj_inter S T hS hT := by
    have h : Neg.neg ⁻¹' (S ∩ T) = (Neg.neg ⁻¹' S) ∩ (Neg.neg ⁻¹' T) := rfl
    simpa only [h] using E.proj_inter (Neg.neg ⁻¹' S) (Neg.neg ⁻¹' T)
      (measurable_neg hS) (measurable_neg hT)
  proj_iUnion_disjoint f hf hdisj x := by
    have hneg_disj : Pairwise (Function.onFun Disjoint fun n => Neg.neg ⁻¹' (f n)) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro a hai haj
      exact Set.disjoint_left.mp (hdisj hij) hai haj
    have hU : Neg.neg ⁻¹' (⋃ n, f n) = ⋃ n, Neg.neg ⁻¹' (f n) := Set.preimage_iUnion
    simpa only [hU] using E.proj_iUnion_disjoint (fun n => Neg.neg ⁻¹' (f n))
      (fun n => measurable_neg (hf n)) hneg_disj x

theorem scalarPVMMeasureB_flipBorelPVM (E : BorelPVM H) (x : H) :
    BorelPVM.scalarPVMMeasureB (flipBorelPVM E) x =
      (BorelPVM.scalarPVMMeasureB E x).map Neg.neg := by
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply measurable_neg hS, BorelPVM.scalarPVMMeasureB_apply _ x S hS,
    BorelPVM.scalarPVMMeasureB_apply _ x (Neg.neg ⁻¹' S) (measurable_neg hS)]
  rfl

private theorem offDiagIntegralB_conjBorelPVM (Θ : AntiunitaryInvolution H)
    (E : BorelPVM H) {f : ℝ → ℂ} (x y : H) :
    BorelPVM.offDiagIntegralB (Θ.conjBorelPVM E) f x y =
      starRingEnd ℂ (BorelPVM.offDiagIntegralB E (fun u => starRingEnd ℂ (f u))
        (Θ.toFun x) (Θ.toFun y)) := by
  have hs3 : Θ.toFun (x - Complex.I • y) = Θ.toFun x + Complex.I • Θ.toFun y := by
    rw [Θ.map_sub, Θ.map_smulc]
    simp [Complex.conj_I, sub_neg_eq_add]
  have hs4 : Θ.toFun (x + Complex.I • y) = Θ.toFun x - Complex.I • Θ.toFun y := by
    rw [Θ.map_add, Θ.map_smulc]
    simp [Complex.conj_I, sub_eq_add_neg]
  simp only [BorelPVM.offDiagIntegralB, Θ.scalarPVMMeasureB_conjBorelPVM,
    Θ.map_add x y, Θ.map_sub x y, hs3, hs4]
  simp only [map_div₀, map_add, map_sub, map_mul, Complex.conj_I, map_ofNat]
  rw [integral_conj, integral_conj, integral_conj, integral_conj]
  simp only [starRingEnd_self_apply]
  ring

private theorem offDiagIntegralB_flipBorelPVM (E : BorelPVM H) {f : ℝ → ℂ}
    (hf : Measurable f) (x y : H) :
    BorelPVM.offDiagIntegralB (flipBorelPVM E) f x y =
      BorelPVM.offDiagIntegralB E (fun u => f (-u)) x y := by
  simp only [BorelPVM.offDiagIntegralB, scalarPVMMeasureB_flipBorelPVM]
  rw [integral_map measurable_neg.aemeasurable hf.aestronglyMeasurable,
    integral_map measurable_neg.aemeasurable hf.aestronglyMeasurable,
    integral_map measurable_neg.aemeasurable hf.aestronglyMeasurable,
    integral_map measurable_neg.aemeasurable hf.aestronglyMeasurable]

private theorem expFun_norm_le_one (t u : ℝ) : ‖expFun t u‖ ≤ 1 := by
  unfold expFun
  have h : Complex.I * (t : ℂ) * (u : ℂ) = ((t * u : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem borel_antiunitary_flip [Nontrivial H] (E : BorelPVM H) (Θ : AntiunitaryInvolution H)
    (hcomm : ∀ (t : ℝ) (x : H),
      Θ.toFun (((BorelPVM.stoneGroupB E).U t).toClm x) =
        ((BorelPVM.stoneGroupB E).U t).toClm (Θ.toFun x)) :
    Θ.conjBorelPVM (flipBorelPVM E) = E := by
  let F := Θ.conjBorelPVM (flipBorelPVM E)
  have hUeq : (BorelPVM.stoneGroupB F).U = (BorelPVM.stoneGroupB E).U := by
    funext t
    apply UnitaryOp.ext'
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB, BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB,
      BorelPVM.offDiagOpB_inner, offDiagIntegralB_conjBorelPVM Θ (flipBorelPVM E),
      offDiagIntegralB_flipBorelPVM E (f := fun u => (starRingEnd ℂ) (expFun t u))
        (Complex.continuous_conj.measurable.comp (expFun_measurable t))]
    have hfun : (fun u => (starRingEnd ℂ) (expFun t (-u))) = expFun t := by
      funext u
      simp only [expFun, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
        Complex.conj_ofReal, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]
    rw [hfun, ← BorelPVM.offDiagOpB_inner E (expFun t) (expFun_measurable t) (expFun_norm_le_one t),
      ← BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB, inner_conj_symm]
    have hΘ := Θ.antiunitary (Θ.toFun x) (((BorelPVM.stoneGroupB E).U t).toClm (Θ.toFun y))
    rw [Θ.involution, hcomm t (Θ.toFun y), Θ.involution] at hΘ
    exact hΘ.symm
  have hG : BorelPVM.stoneGroupB F = BorelPVM.stoneGroupB E := by
    cases h1 : BorelPVM.stoneGroupB F
    cases h2 : BorelPVM.stoneGroupB E
    rw [h1, h2] at hUeq
    cases hUeq
    rfl
  have hgen : (BorelPVM.stoneGroupB F).generator = (BorelPVM.stoneGroupB E).generator :=
    congrArg StronglyContUnitaryGroup.generator hG
  let sE : SpectralMeasureB (BorelPVM.stoneGroupB E).generator (stones_theorem_reverse _) :=
    ⟨E, BorelPVM.representsBW_of_eq_unbOperatorB _ _ E (BorelPVM.generator_stoneGroupB E)⟩
  let sF : SpectralMeasureB (BorelPVM.stoneGroupB E).generator (stones_theorem_reverse _) :=
    ⟨F, BorelPVM.representsBW_of_eq_unbOperatorB _ _ F
      (hgen.symm.trans (BorelPVM.generator_stoneGroupB F))⟩
  exact congrArg SpectralMeasureB.pvm (spectralMeasureB_subsingleton sF sE)

theorem borel_antiunitary_calculus [Nontrivial H] (E : BorelPVM H) (Θ : AntiunitaryInvolution H)
    (hcomm : ∀ (t : ℝ) (x : H),
      Θ.toFun (((BorelPVM.stoneGroupB E).U t).toClm x) =
        ((BorelPVM.stoneGroupB E).U t).toClm (Θ.toFun x))
    (f : BoundedContinuousFunction ℝ ℂ) (x : H) :
    Θ.toFun ((borelRealSpectralCalculus E).calculus f x) =
      BorelPVM.offDiagOpB E (fun u => starRingEnd ℂ (f (-u)))
        (Complex.continuous_conj.measurable.comp (f.continuous.comp continuous_neg).measurable)
        (C := ‖f‖) (fun u => by
          rw [Complex.norm_conj]
          exact f.norm_coe_le_norm (-u)) (Θ.toFun x) := by
  have hflip := borel_antiunitary_flip E Θ hcomm
  apply ext_inner_left ℂ
  intro w
  have hL : inner ℂ w (Θ.toFun ((borelRealSpectralCalculus E).calculus f x)) =
      (starRingEnd ℂ) (inner ℂ (Θ.toFun w) ((borelRealSpectralCalculus E).calculus f x)) := by
    have h := Θ.antiunitary (Θ.toFun w) ((borelRealSpectralCalculus E).calculus f x)
    rw [Θ.involution] at h
    rw [h, inner_conj_symm]
  rw [hL]
  change (starRingEnd ℂ) (inner ℂ (Θ.toFun w) (BorelPVM.offDiagOpB E f _ _ x)) =
    inner ℂ w (BorelPVM.offDiagOpB E (fun u => (starRingEnd ℂ) (f (-u))) _ _ (Θ.toFun x))
  rw [BorelPVM.offDiagOpB_inner, BorelPVM.offDiagOpB_inner]
  have h1 : BorelPVM.offDiagIntegralB E f (Θ.toFun w) x =
      BorelPVM.offDiagIntegralB (Θ.conjBorelPVM (flipBorelPVM E)) f (Θ.toFun w) x := by
    rw [hflip]
  rw [h1, offDiagIntegralB_conjBorelPVM Θ (flipBorelPVM E), Θ.involution,
    offDiagIntegralB_flipBorelPVM E (f := fun u => (starRingEnd ℂ) (f u))
      (Complex.continuous_conj.measurable.comp f.continuous.measurable),
    starRingEnd_self_apply]

theorem borel_antiunitary_proj_Icc [Nontrivial H] (E : BorelPVM H) (Θ : AntiunitaryInvolution H)
    (hcomm : ∀ (t : ℝ) (x : H),
      Θ.toFun (((BorelPVM.stoneGroupB E).U t).toClm x) =
        ((BorelPVM.stoneGroupB E).U t).toClm (Θ.toFun x)) (n : ℕ) (x : H) :
    Θ.toFun ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm x) =
      (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm (Θ.toFun x) := by
  have hflip := borel_antiunitary_flip E Θ hcomm
  have hS : Neg.neg ⁻¹' (Icc (-(n : ℝ)) n) = Icc (-(n : ℝ)) n := by
    ext u
    simp only [Set.mem_preimage, mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hp := congrArg (fun F : BorelPVM H =>
    (F.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm (Θ.toFun x)) hflip
  change Θ.toFun ((E.proj (Neg.neg ⁻¹' (Icc (-(n : ℝ)) n)) (measurable_neg measurableSet_Icc)).toClm
      (Θ.toFun (Θ.toFun x))) =
    (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm (Θ.toFun x) at hp
  rw [Θ.involution] at hp
  have heq : E.proj (Neg.neg ⁻¹' (Icc (-(n : ℝ)) n)) (measurable_neg measurableSet_Icc) =
      E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc := by
    congr 1
  rwa [heq] at hp

private def gaussBCF (ε : ℝ) (hε : 0 < ε) : BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u : ℝ => ((Real.exp (-ε * u ^ 2) : ℝ) : ℂ))
    (by fun_prop) 1 (fun u => by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u]))

private def shiftedGaussBCF (ε : ℝ) (hε : 0 < ε) : BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u : ℝ => ((Real.exp (u / 2 - ε * u ^ 2) : ℝ) : ℂ))
    (by fun_prop) (Real.exp (1 / (16 * ε))) (fun u => by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      have hsq : 0 ≤ ε * (u - 1 / (4 * ε)) ^ 2 := mul_nonneg hε.le (sq_nonneg _)
      have hid : 1 / (16 * ε) - (u / 2 - ε * u ^ 2) = ε * (u - 1 / (4 * ε)) ^ 2 := by
        field_simp [hε.ne']
        ring
      linarith)

private theorem borel_gaussian_smear_eq_aux (E : BorelPVM H) (v : ℝ≥0)
    (g : BoundedContinuousFunction ℝ ℂ)
    (hg : ∀ u : ℝ, g u = ((Real.exp (-(v : ℝ) / 2 * u ^ 2) : ℝ) : ℂ)) (x : H) :
    (borelRealSpectralCalculus E).calculus g x =
      ∫ t : ℝ, (borelRealSpectralCalculus E).unitary t x ∂(gaussianReal 0 v) := by
  have hcont : Continuous (fun t : ℝ => (borelRealSpectralCalculus E).unitary t x) :=
    (borelRealSpectralCalculus E).continuous_unitary_apply x
  have hint : Integrable (fun t : ℝ => (borelRealSpectralCalculus E).unitary t x)
      (gaussianReal 0 v) :=
    (integrable_const ‖x‖).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun t => by
        rw [(borelRealSpectralCalculus E).norm_unitary_apply])
  apply ext_inner_left ℂ
  intro w
  rw [← integral_inner hint]
  have hfub (y : H) :
      ∫ t : ℝ, (∫ u : ℝ, expFun t u ∂(BorelPVM.scalarPVMMeasureB E y)) ∂(gaussianReal 0 v) =
        ∫ u : ℝ, g u ∂(BorelPVM.scalarPVMMeasureB E y) := by
    let μ := BorelPVM.scalarPVMMeasureB E y
    have hprod : Integrable (Function.uncurry fun t u => expFun t u)
        ((gaussianReal 0 v).prod μ) := by
      refine (integrable_const (1 : ℝ)).mono' ?_
        (ae_of_all _ fun p => expFun_norm_le_one p.1 p.2)
      have hmc : Continuous (fun p : ℝ × ℝ => Complex.exp (Complex.I * (p.1 : ℂ) * (p.2 : ℂ))) := by
        fun_prop
      exact hmc.aestronglyMeasurable
    rw [integral_integral_swap hprod]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    have hcf : ∫ t : ℝ, expFun t u ∂(gaussianReal 0 v) = charFun (gaussianReal 0 v) u := by
      rw [MeasureTheory.charFun_apply_real]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [expFun]
      congr 1
      ring
    rw [hcf, ProbabilityTheory.charFun_gaussianReal, hg u, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hstep : ∀ t : ℝ, inner ℂ w ((borelRealSpectralCalculus E).unitary t x) =
      BorelPVM.offDiagIntegralB E (expFun t) w x := fun t => by
    rw [borelRealSpectralCalculus_unitary_eq, BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB,
      BorelPVM.offDiagOpB_inner]
  simp_rw [hstep]
  change inner ℂ w (BorelPVM.offDiagOpB E g _ _ x) =
    ∫ t : ℝ, BorelPVM.offDiagIntegralB E (expFun t) w x ∂(gaussianReal 0 v)
  rw [BorelPVM.offDiagOpB_inner]
  have hint_sc (y : H) : Integrable (fun t : ℝ =>
      ∫ u : ℝ, expFun t u ∂(BorelPVM.scalarPVMMeasureB E y)) (gaussianReal 0 v) := by
    refine (integrable_const (1 * ‖y‖ ^ 2)).mono' ?_
      (ae_of_all _ fun t => BorelPVM.norm_integral_scalarPVMMeasureB_le E y (expFun_norm_le_one t))
    have hmc : Continuous (fun t : ℝ =>
        ∫ u : ℝ, expFun t u ∂(BorelPVM.scalarPVMMeasureB E y)) := by
      have hc (t : ℝ) : ∫ u : ℝ, expFun t u ∂(BorelPVM.scalarPVMMeasureB E y) =
          inner ℂ y (((BorelPVM.stoneGroupB E).U t).toClm y) := by
        rw [BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB, BorelPVM.inner_offDiagOpB_self]
      simp_rw [hc]
      exact continuous_const.inner ((BorelPVM.stoneGroupB E).strong_continuity y)
    exact hmc.aestronglyMeasurable
  unfold BorelPVM.offDiagIntegralB
  rw [integral_div]
  congr 1
  have h1 : Integrable (fun a : ℝ =>
      ∫ u : ℝ, expFun a u ∂(BorelPVM.scalarPVMMeasureB E (w + x)) -
      ∫ u : ℝ, expFun a u ∂(BorelPVM.scalarPVMMeasureB E (w - x))) (gaussianReal 0 v) :=
    (hint_sc (w + x)).sub (hint_sc (w - x))
  have h2 : Integrable (fun a : ℝ =>
      (∫ u : ℝ, expFun a u ∂(BorelPVM.scalarPVMMeasureB E (w - Complex.I • x)) -
      ∫ u : ℝ, expFun a u ∂(BorelPVM.scalarPVMMeasureB E (w + Complex.I • x))) * Complex.I)
      (gaussianReal 0 v) :=
    ((hint_sc (w - Complex.I • x)).sub (hint_sc (w + Complex.I • x))).mul_const Complex.I
  rw [integral_add h1 h2, integral_sub (hint_sc _) (hint_sc _), integral_mul_const,
    integral_sub (hint_sc _) (hint_sc _), hfub, hfub, hfub, hfub]

theorem borel_gaussian_smear_eq (E : BorelPVM H) {ε : ℝ} (hε : 0 < ε) (x : H) :
    (borelRealSpectralCalculus E).calculus (gaussBCF ε hε) x =
      ∫ t : ℝ, (borelRealSpectralCalculus E).unitary t x
        ∂(gaussianReal 0 ⟨2 * ε, by positivity⟩) :=
  borel_gaussian_smear_eq_aux E ⟨2 * ε, by positivity⟩ (gaussBCF ε hε)
    (fun u => by
      change ((Real.exp (-ε * u ^ 2) : ℝ) : ℂ) = ((Real.exp (-(2 * ε) / 2 * u ^ 2) : ℝ) : ℂ)
      congr 2
      ring) x

theorem borel_halfGraph_symmetric [Nontrivial H] (E : BorelPVM H) (Θ : AntiunitaryInvolution H)
    (hcomm : ∀ (t : ℝ) (x : H),
      Θ.toFun (((BorelPVM.stoneGroupB E).U t).toClm x) =
        ((BorelPVM.stoneGroupB E).U t).toClm (Θ.toFun x))
    {u v : H} (huv : (u, Θ.toFun v) ∈ (borelRealSpectralCalculus E).halfGraph) :
    (v, Θ.toFun u) ∈ (borelRealSpectralCalculus E).halfGraph := by
  let D := borelRealSpectralCalculus E
  apply halfGraph_of_proj_Icc_eq E
  intro n
  let S := Icc (-(n : ℝ)) n
  let P := (E.proj S measurableSet_Icc).toClm
  have hPn_uv : P (Θ.toFun v) = P (D.calculus (halfExponentialCutoff n) u) := by
    have ht1 : Tendsto (fun k : ℕ => P (D.calculus (halfExponentialCutoff k) u)) atTop
        (𝓝 (P (Θ.toFun v))) := (P.continuous.tendsto _).comp huv
    have ht2 : Tendsto (fun k : ℕ => P (D.calculus (halfExponentialCutoff k) u)) atTop
        (𝓝 (P (D.calculus (halfExponentialCutoff n) u))) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop n] with k hk
      have h1 := BorelPVM.offDiagOpB_proj_left_of E (halfExponentialCutoff n)
        (halfExponentialCutoff n).continuous.measurable
        (halfExponentialCutoff n).norm_coe_le_norm measurableSet_Icc
        ((measurable_const.indicator measurableSet_Icc).mul
          (halfExponentialCutoff n).continuous.measurable)
        (fun r => by
          change ‖(Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) r *
            halfExponentialCutoff n r‖ ≤ ‖halfExponentialCutoff n‖
          by_cases hr : r ∈ Icc (-(n : ℝ)) n
          · rw [indicator_of_mem hr, one_mul]
            exact (halfExponentialCutoff n).norm_coe_le_norm r
          · rw [indicator_of_notMem hr, zero_mul, norm_zero]
            exact norm_nonneg _)
      have h2 := BorelPVM.offDiagOpB_proj_left_of E (halfExponentialCutoff k)
        (halfExponentialCutoff k).continuous.measurable
        (halfExponentialCutoff k).norm_coe_le_norm measurableSet_Icc
        ((measurable_const.indicator measurableSet_Icc).mul
          (halfExponentialCutoff k).continuous.measurable)
        (fun r => by
          change ‖(Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) r *
            halfExponentialCutoff k r‖ ≤ ‖halfExponentialCutoff k‖
          by_cases hr : r ∈ Icc (-(n : ℝ)) n
          · rw [indicator_of_mem hr, one_mul]
            exact (halfExponentialCutoff k).norm_coe_le_norm r
          · rw [indicator_of_notMem hr, zero_mul, norm_zero]
            exact norm_nonneg _)
      change ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm.comp
          (BorelPVM.offDiagOpB E (halfExponentialCutoff n)
            (halfExponentialCutoff n).continuous.measurable
            (halfExponentialCutoff n).norm_coe_le_norm)) u =
        ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm.comp
          (BorelPVM.offDiagOpB E (halfExponentialCutoff k)
            (halfExponentialCutoff k).continuous.measurable
            (halfExponentialCutoff k).norm_coe_le_norm)) u
      rw [h1, h2]
      refine congrArg (fun T : H →L[ℂ] H => T u) (BorelPVM.offDiagOpB_congr E (funext fun r => ?_)
        _ _ _ _)
      by_cases hr : r ∈ Icc (-(n : ℝ)) n
      · simp only [indicator_of_mem hr, one_mul]
        change (Real.exp (min (n : ℝ) r / 2) : ℂ) = (Real.exp (min (k : ℝ) r / 2) : ℂ)
        rw [min_eq_right hr.2, min_eq_right (hr.2.trans (Nat.cast_le.mpr hk))]
      · simp only [indicator_of_notMem hr, zero_mul]
    exact tendsto_nhds_unique ht1 ht2
  have hΘ := congrArg Θ.toFun hPn_uv
  rw [borel_antiunitary_proj_Icc E Θ hcomm n, Θ.involution,
    borel_antiunitary_proj_Icc E Θ hcomm n, borel_antiunitary_calculus E Θ hcomm] at hΘ
  let g_plus : ℝ → ℂ := fun r => S.indicator (fun _ => (1 : ℂ)) r * halfExponentialCutoff n r
  let g_minus : ℝ → ℂ := fun r =>
    S.indicator (fun _ => (1 : ℂ)) r * (starRingEnd ℂ) (halfExponentialCutoff n (-r))
  have hmp : Measurable g_plus :=
    (measurable_const.indicator measurableSet_Icc).mul
      (halfExponentialCutoff n).continuous.measurable
  have hbp : ∀ r, ‖g_plus r‖ ≤ ‖halfExponentialCutoff n‖ := fun r => by
    by_cases hr : r ∈ S
    · simp only [g_plus, indicator_of_mem hr, one_mul]
      exact (halfExponentialCutoff n).norm_coe_le_norm r
    · simp only [g_plus, indicator_of_notMem hr, zero_mul, norm_zero]
      exact norm_nonneg _
  have hmm : Measurable g_minus :=
    (measurable_const.indicator measurableSet_Icc).mul
      (Complex.continuous_conj.measurable.comp
        ((halfExponentialCutoff n).continuous.comp continuous_neg).measurable)
  have hbm : ∀ r, ‖g_minus r‖ ≤ ‖halfExponentialCutoff n‖ := fun r => by
    by_cases hr : r ∈ S
    · simp only [g_minus, indicator_of_mem hr, one_mul, Complex.norm_conj]
      exact (halfExponentialCutoff n).norm_coe_le_norm (-r)
    · simp only [g_minus, indicator_of_notMem hr, zero_mul, norm_zero]
      exact norm_nonneg _
  have hpm : (BorelPVM.offDiagOpB E g_plus hmp hbp).comp (BorelPVM.offDiagOpB E g_minus hmm hbm) =
      P := by
    rw [BorelPVM.offDiagOpB_mul E g_plus g_minus hmp hbp hmm hbm (hmm.mul hmp)
      (Cp := ‖halfExponentialCutoff n‖ * ‖halfExponentialCutoff n‖)
      (fun r => by
        rw [norm_mul]
        exact mul_le_mul (hbm r) (hbp r) (norm_nonneg _) (norm_nonneg _))]
    have hprod : (fun r => g_minus r * g_plus r) =
        fun r => S.indicator (fun _ => (1 : ℂ)) r := by
      funext r
      by_cases hr : r ∈ S
      · simp only [g_minus, g_plus, indicator_of_mem hr, one_mul]
        change (starRingEnd ℂ) (Real.exp (min (n : ℝ) (-r) / 2) : ℂ) *
          (Real.exp (min (n : ℝ) r / 2) : ℂ) = 1
        rw [Complex.conj_ofReal, min_eq_right (by linarith [hr.1]), min_eq_right hr.2,
          ← Complex.ofReal_mul, ← Real.exp_add]
        have hz : -r / 2 + r / 2 = 0 := by ring
        rw [hz, Real.exp_zero, Complex.ofReal_one]
      · simp only [g_minus, g_plus, indicator_of_notMem hr, zero_mul]
    rw [BorelPVM.offDiagOpB_congr E hprod _ _ (measurable_const.indicator measurableSet_Icc)
      (C₂ := 1) (fun r => by
        by_cases hr : r ∈ S <;> simp [indicator_of_mem, indicator_of_notMem, hr]),
      BorelPVM.offDiagOpB_indicator]
  have h1 : P (D.calculus (halfExponentialCutoff n) v) =
      BorelPVM.offDiagOpB E g_plus hmp hbp (P v) := by
    have hpl := BorelPVM.offDiagOpB_proj_left_of E (halfExponentialCutoff n)
      (halfExponentialCutoff n).continuous.measurable
      (halfExponentialCutoff n).norm_coe_le_norm measurableSet_Icc hmp hbp
    have hpr := BorelPVM.offDiagOpB_proj_right_of E g_plus hmp hbp measurableSet_Icc
      ((measurable_const.indicator measurableSet_Icc).mul hmp)
      (fun r => by
        change ‖(Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) r * g_plus r‖ ≤
          ‖halfExponentialCutoff n‖
        by_cases hr : r ∈ Icc (-(n : ℝ)) n
        · rw [indicator_of_mem hr, one_mul]; exact hbp r
        · rw [indicator_of_notMem hr, zero_mul, norm_zero]; exact norm_nonneg _)
    have hpr' : (BorelPVM.offDiagOpB E g_plus hmp hbp).comp P =
        BorelPVM.offDiagOpB E g_plus hmp hbp := by
      rw [hpr]
      refine BorelPVM.offDiagOpB_congr E (funext fun r => ?_) _ _ _ _
      by_cases hr : r ∈ Icc (-(n : ℝ)) n
      · simp only [g_plus, S, indicator_of_mem hr, one_mul]
      · simp only [g_plus, S, indicator_of_notMem hr, zero_mul]
    change ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm.comp
        (BorelPVM.offDiagOpB E (halfExponentialCutoff n)
          (halfExponentialCutoff n).continuous.measurable
          (halfExponentialCutoff n).norm_coe_le_norm)) v =
      ((BorelPVM.offDiagOpB E g_plus hmp hbp).comp P) v
    rw [hpl, hpr']
  have h2 : P (BorelPVM.offDiagOpB E (fun r => (starRingEnd ℂ) (halfExponentialCutoff n (-r)))
        (Complex.continuous_conj.measurable.comp
          ((halfExponentialCutoff n).continuous.comp continuous_neg).measurable)
        (C := ‖halfExponentialCutoff n‖)
        (fun r => by rw [Complex.norm_conj]; exact (halfExponentialCutoff n).norm_coe_le_norm (-r))
        (Θ.toFun u)) = BorelPVM.offDiagOpB E g_minus hmm hbm (Θ.toFun u) := by
    have hpl := BorelPVM.offDiagOpB_proj_left_of E
      (fun r => (starRingEnd ℂ) (halfExponentialCutoff n (-r)))
      (Complex.continuous_conj.measurable.comp
        ((halfExponentialCutoff n).continuous.comp continuous_neg).measurable)
      (C := ‖halfExponentialCutoff n‖)
      (fun r => by rw [Complex.norm_conj]; exact (halfExponentialCutoff n).norm_coe_le_norm (-r))
      measurableSet_Icc hmm hbm
    exact congrArg (fun T : H →L[ℂ] H => T (Θ.toFun u)) hpl
  rw [h1, hΘ, h2]
  change P (Θ.toFun u) =
    ((BorelPVM.offDiagOpB E g_plus hmp hbp).comp (BorelPVM.offDiagOpB E g_minus hmm hbm))
      (Θ.toFun u)
  rw [hpm]

set_option backward.isDefEq.respectTransparency false in
theorem longo_borchers_standard_subspace_eq [Nontrivial H] (E : BorelPVM H)
    (Θ : AntiunitaryInvolution H)
    (hcomm : ∀ (t : ℝ) (x : H),
      Θ.toFun (((BorelPVM.stoneGroupB E).U t).toClm x) =
        ((BorelPVM.stoneGroupB E).U t).toClm (Θ.toFun x))
    (K : Submodule ℝ H) (hKclosed : IsClosed (K : Set H))
    (hKsub : ∀ x ∈ K, (x, Θ.toFun x) ∈ (borelRealSpectralCalculus E).halfGraph)
    (hKinv : ∀ (t : ℝ) (x : H), x ∈ K → (borelRealSpectralCalculus E).unitary t x ∈ K)
    (hKdense : Dense {z : H | ∃ a ∈ K, ∃ b ∈ K, z = a + Complex.I • b}) :
    ∀ x : H, (x, Θ.toFun x) ∈ (borelRealSpectralCalculus E).halfGraph → x ∈ K := by
  let D := borelRealSpectralCalculus E
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  have _ : CompleteSpace K := hKclosed.completeSpace_coe
  have _ : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  have hsmear_mem : ∀ {ε : ℝ} (hε : 0 < ε) (x : H), x ∈ K → D.calculus (gaussBCF ε hε) x ∈ K := by
    intro ε hε x hx
    rw [borel_gaussian_smear_eq E hε x]
    have horth : ∀ w ∈ Kᗮ,
        inner ℝ w (∫ t : ℝ, D.unitary t x ∂(gaussianReal 0 ⟨2 * ε, by positivity⟩)) = 0 := by
      intro w hw
      have hint : Integrable (fun t : ℝ => D.unitary t x)
          (gaussianReal 0 ⟨2 * ε, by positivity⟩) :=
        (integrable_const ‖x‖).mono' (D.continuous_unitary_apply x).aestronglyMeasurable
          (ae_of_all _ fun t => by rw [D.norm_unitary_apply])
      rw [← integral_inner hint]
      have h0 : ∀ t : ℝ, inner ℝ w (D.unitary t x) = 0 := fun t =>
        real_inner_comm (D.unitary t x) w ▸ (Submodule.mem_orthogonal K w).mp hw _ (hKinv t x hx)
      simp_rw [h0]
      exact integral_zero _ _
    have hmem : (∫ t : ℝ, D.unitary t x ∂(gaussianReal 0 ⟨2 * ε, by positivity⟩)) ∈ Kᗮᗮ :=
      (Submodule.mem_orthogonal Kᗮ _).mpr fun w hw => horth w hw
    rw [Submodule.orthogonal_orthogonal_eq_closure] at hmem
    change (∫ t : ℝ, D.unitary t x ∂(gaussianReal 0 ⟨2 * ε, by positivity⟩)) ∈ (K : Set H)
    rw [← hKclosed.closure_eq]
    exact hmem
  have hS_eq : ∀ {ε : ℝ} (hε : 0 < ε) (y : H),
      (y, Θ.toFun y) ∈ D.halfGraph →
        Θ.toFun (D.calculus (shiftedGaussBCF ε hε) y) = D.calculus (gaussBCF ε hε) y := by
    intro ε hε y hy
    have ht1 : Tendsto (fun n : ℕ =>
        D.calculus (gaussBCF ε hε) (D.calculus (halfExponentialCutoff n) y)) atTop
        (𝓝 (D.calculus (gaussBCF ε hε) (Θ.toFun y))) :=
      ((D.calculus (gaussBCF ε hε)).continuous.tendsto _).comp hy
    have ht2 : Tendsto (fun n : ℕ =>
        D.calculus (gaussBCF ε hε) (D.calculus (halfExponentialCutoff n) y)) atTop
        (𝓝 (D.calculus (shiftedGaussBCF ε hε) y)) := by
      have h := BorelPVM.offDiagOpB_tendsto_strong E
        (g := fun n u => (gaussBCF ε hε * halfExponentialCutoff n) u)
        (G := (shiftedGaussBCF ε hε : ℝ → ℂ))
        (C := Real.exp (1 / (16 * ε)))
        (fun n => (gaussBCF ε hε * halfExponentialCutoff n).continuous.measurable)
        (fun n u => by
          change ‖((Real.exp (-ε * u ^ 2) : ℝ) : ℂ) * (Real.exp (min (n : ℝ) u / 2) : ℂ)‖ ≤ _
          rw [← Complex.ofReal_mul, ← Real.exp_add, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le]
          apply Real.exp_le_exp.mpr
          have h1 : min (n : ℝ) u / 2 ≤ u / 2 :=
            div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
          have h2 : u / 2 - ε * u ^ 2 ≤ 1 / (16 * ε) := by
            have hsq : 0 ≤ ε * (u - 1 / (4 * ε)) ^ 2 := mul_nonneg hε.le (sq_nonneg _)
            have hid : 1 / (16 * ε) - (u / 2 - ε * u ^ 2) = ε * (u - 1 / (4 * ε)) ^ 2 := by
              field_simp [hε.ne']; ring
            linarith
          linarith)
        (shiftedGaussBCF ε hε).continuous.measurable
        (fun u => by
          change ‖((Real.exp (u / 2 - ε * u ^ 2) : ℝ) : ℂ)‖ ≤ Real.exp (1 / (16 * ε))
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          apply Real.exp_le_exp.mpr
          have hsq : 0 ≤ ε * (u - 1 / (4 * ε)) ^ 2 := mul_nonneg hε.le (sq_nonneg _)
          have hid : 1 / (16 * ε) - (u / 2 - ε * u ^ 2) = ε * (u - 1 / (4 * ε)) ^ 2 := by
            field_simp [hε.ne']; ring
          linarith)
        (fun u => by
          obtain ⟨N, hN⟩ := exists_nat_ge u
          apply tendsto_const_nhds.congr'
          filter_upwards [eventually_ge_atTop N] with n hn
          symm
          change ((Real.exp (-ε * u ^ 2) : ℝ) : ℂ) * (Real.exp (min (n : ℝ) u / 2) : ℂ) =
            ((Real.exp (u / 2 - ε * u ^ 2) : ℝ) : ℂ)
          rw [min_eq_right (hN.trans (Nat.cast_le.mpr hn)), ← Complex.ofReal_mul, ← Real.exp_add]
          congr 2
          ring) y
      refine h.congr fun n => ?_
      change BorelPVM.offDiagOpB E _ _ _ y =
        (D.calculus (gaussBCF ε hε) * D.calculus (halfExponentialCutoff n)) y
      rw [← map_mul]
      exact congrArg (fun T : H →L[ℂ] H => T y) (BorelPVM.offDiagOpB_congr E rfl _ _ _ _)
    have heq := tendsto_nhds_unique ht1 ht2
    have hΘ := congrArg Θ.toFun heq.symm
    rw [borel_antiunitary_calculus E Θ hcomm (gaussBCF ε hε)] at hΘ
    have heven : (fun u : ℝ => (starRingEnd ℂ) (gaussBCF ε hε (-u))) = (gaussBCF ε hε : ℝ → ℂ) := by
      funext u
      change (starRingEnd ℂ) ((Real.exp (-ε * (-u) ^ 2) : ℝ) : ℂ) =
        ((Real.exp (-ε * u ^ 2) : ℝ) : ℂ)
      rw [Complex.conj_ofReal, neg_sq]
    rw [BorelPVM.offDiagOpB_congr E heven _ _ (gaussBCF ε hε).continuous.measurable
      (gaussBCF ε hε).norm_coe_le_norm, Θ.involution] at hΘ
    exact hΘ
  intro x hx
  have hsmear_x : ∀ ε : ℝ, (hε : 0 < ε) → D.calculus (gaussBCF ε hε) x ∈ K := by
    intro ε hε
    let T := D.calculus (gaussBCF ε hε)
    let S : H → H := fun v => Θ.toFun (D.calculus (shiftedGaussBCF ε hε) v)
    have hScont : Continuous S := Θ.continuous.comp (D.calculus (shiftedGaussBCF ε hε)).continuous
    have h2mem : (2 : ℝ) • T x ∈ K := by
      let F : H → H := fun v => T v + S v
      have hFcont : Continuous F := T.continuous.add hScont
      have hFx : F x = (2 : ℝ) • T x := by
        dsimp [F, S]
        rw [hS_eq hε x hx, two_smul]
      rw [← hFx]
      have hmem_pre : x ∈ F ⁻¹' (K : Set H) := by
        refine (hKdense.induction ?_ (hKclosed.preimage hFcont) x)
        rintro _ ⟨a, ha, b, hb, rfl⟩
        change T (a + Complex.I • b) + S (a + Complex.I • b) ∈ K
        have hSa : S a = T a := hS_eq hε a (hKsub a ha)
        have hSb : S (Complex.I • b) = -(Complex.I • T b) := by
          dsimp [S]
          rw [map_smul, Θ.map_smulc, Complex.conj_I, neg_smul, hS_eq hε b (hKsub b hb)]
        have hSadd : S (a + Complex.I • b) = S a + S (Complex.I • b) := by
          dsimp [S]
          rw [map_add, Θ.map_add]
        rw [map_add, map_smul, hSadd, hSa, hSb]
        have hcancel : T a + Complex.I • T b + (T a + -(Complex.I • T b)) = (2 : ℝ) • T a := by
          rw [two_smul]
          abel
        rw [hcancel]
        exact K.smul_mem (2 : ℝ) (hsmear_mem hε a ha)
      exact hmem_pre
    have hhalf := K.smul_mem (1 / 2 : ℝ) h2mem
    simpa [smul_smul] using hhalf
  have hlim : Tendsto (fun n : ℕ => D.calculus (gaussBCF (1 / ((n : ℝ) + 1)) (by positivity)) x)
      atTop (𝓝 x) := by
    have h := BorelPVM.offDiagOpB_tendsto_strong E
      (g := fun n => (gaussBCF (1 / ((n : ℝ) + 1)) (by positivity) : ℝ → ℂ))
      (G := fun _ => (1 : ℂ)) (C := 1)
      (fun n => (gaussBCF _ _).continuous.measurable)
      (fun n u => by
        change ‖((Real.exp (-(1 / ((n : ℝ) + 1)) * u ^ 2) : ℝ) : ℂ)‖ ≤ 1
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by
          have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          nlinarith [div_nonneg zero_le_one hp.le, sq_nonneg u]))
      measurable_const (fun _ => by simp)
      (fun u => by
        have ht : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1)) * u ^ 2) atTop (𝓝 0) := by
          have hd : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using (hd.neg).mul_const (u ^ 2)
        have he := (Complex.continuous_ofReal.comp Real.continuous_exp).tendsto 0 |>.comp ht
        change Tendsto (fun n : ℕ => ((Real.exp (-(1 / ((n : ℝ) + 1)) * u ^ 2) : ℝ) : ℂ))
          atTop (𝓝 1)
        simpa only [Function.comp_def, Real.exp_zero, Complex.ofReal_one] using he) x
    rw [BorelPVM.offDiagOpB_one, _root_.one_apply_eq_self] at h
    refine h.congr fun n => ?_
    exact congrArg (fun T : H →L[ℂ] H => T x) (BorelPVM.offDiagOpB_congr E rfl _ _ _ _)
  exact hKclosed.mem_of_tendsto hlim (Eventually.of_forall fun n => hsmear_x _ (by positivity))

private theorem halfGraph_integrable_exp (E : BorelPVM H) {x y : H}
    (hxy : (x, y) ∈ (borelRealSpectralCalculus E).halfGraph) :
    Integrable (fun u : ℝ => Real.exp u) (BorelPVM.scalarPVMMeasureB E x) := by
  let μ := BorelPVM.scalarPVMMeasureB E x
  let D := borelRealSpectralCalculus E
  have hbound : ∀ n : ℕ,
      ∫ u, (Icc (-(n : ℝ)) n).indicator (fun u => Real.exp u) u ∂μ ≤ ‖y‖ ^ 2 := by
    intro n
    have ht1 : Tendsto (fun k : ℕ =>
        (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
          (D.calculus (halfExponentialCutoff k) x))
        atTop (𝓝 ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm y)) :=
      ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm.continuous.tendsto _).comp hxy
    have hconst : ∀ k : ℕ, n ≤ k →
        (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
          (D.calculus (halfExponentialCutoff k) x) =
        (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
          (D.calculus (halfExponentialCutoff n) x) := by
      intro k hk
      let S := Icc (-(n : ℝ)) n
      have h1 := BorelPVM.offDiagOpB_proj_left_of E (halfExponentialCutoff n)
        (halfExponentialCutoff n).continuous.measurable
        (halfExponentialCutoff n).norm_coe_le_norm measurableSet_Icc
        ((measurable_const.indicator measurableSet_Icc).mul
          (halfExponentialCutoff n).continuous.measurable)
        (fun r => by
          change ‖(Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) r *
            halfExponentialCutoff n r‖ ≤ ‖halfExponentialCutoff n‖
          by_cases hr : r ∈ Icc (-(n : ℝ)) n
          · rw [indicator_of_mem hr, one_mul]
            exact (halfExponentialCutoff n).norm_coe_le_norm r
          · rw [indicator_of_notMem hr, zero_mul, norm_zero]
            exact norm_nonneg _)
      have h2 := BorelPVM.offDiagOpB_proj_left_of E (halfExponentialCutoff k)
        (halfExponentialCutoff k).continuous.measurable
        (halfExponentialCutoff k).norm_coe_le_norm measurableSet_Icc
        ((measurable_const.indicator measurableSet_Icc).mul
          (halfExponentialCutoff k).continuous.measurable)
        (fun r => by
          change ‖(Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) r *
            halfExponentialCutoff k r‖ ≤ ‖halfExponentialCutoff k‖
          by_cases hr : r ∈ Icc (-(n : ℝ)) n
          · rw [indicator_of_mem hr, one_mul]
            exact (halfExponentialCutoff k).norm_coe_le_norm r
          · rw [indicator_of_notMem hr, zero_mul, norm_zero]
            exact norm_nonneg _)
      change ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm.comp
          (BorelPVM.offDiagOpB E (halfExponentialCutoff k)
            (halfExponentialCutoff k).continuous.measurable
            (halfExponentialCutoff k).norm_coe_le_norm)) x =
        ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm.comp
          (BorelPVM.offDiagOpB E (halfExponentialCutoff n)
            (halfExponentialCutoff n).continuous.measurable
            (halfExponentialCutoff n).norm_coe_le_norm)) x
      rw [h1, h2]
      refine congrArg (fun T : H →L[ℂ] H => T x) (BorelPVM.offDiagOpB_congr E (funext fun r => ?_)
        _ _ _ _)
      by_cases hr : r ∈ Icc (-(n : ℝ)) n
      · simp only [indicator_of_mem hr, one_mul]
        change (Real.exp (min (k : ℝ) r / 2) : ℂ) = (Real.exp (min (n : ℝ) r / 2) : ℂ)
        rw [min_eq_right hr.2, min_eq_right (hr.2.trans (Nat.cast_le.mpr hk))]
      · simp only [indicator_of_notMem hr, zero_mul]
    have hpeq : (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm y =
        (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
          (D.calculus (halfExponentialCutoff n) x) :=
      tendsto_nhds_unique ht1 (tendsto_const_nhds.congr'
        (by filter_upwards [eventually_ge_atTop n] with k hk; exact (hconst k hk).symm))
    let g : ℝ → ℂ := fun u =>
      (Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) u * halfExponentialCutoff n u
    have hmg : Measurable g :=
      (measurable_const.indicator measurableSet_Icc).mul
        (halfExponentialCutoff n).continuous.measurable
    have hbg : ∀ u, ‖g u‖ ≤ ‖halfExponentialCutoff n‖ := fun u => by
      by_cases hu : u ∈ Icc (-(n : ℝ)) n
      · simp only [g, indicator_of_mem hu, one_mul]
        exact (halfExponentialCutoff n).norm_coe_le_norm u
      · simp only [g, indicator_of_notMem hu, zero_mul, norm_zero]
        exact norm_nonneg _
    have hop : (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
          (D.calculus (halfExponentialCutoff n) x) = BorelPVM.offDiagOpB E g hmg hbg x :=
      congrArg (fun T : H →L[ℂ] H => T x) (BorelPVM.offDiagOpB_proj_left_of E
        (halfExponentialCutoff n) (halfExponentialCutoff n).continuous.measurable
        (halfExponentialCutoff n).norm_coe_le_norm measurableSet_Icc hmg hbg)
    have hsq := BorelPVM.norm_offDiagOpB_apply_sq E g hmg hbg x
    rw [← hop, ← hpeq] at hsq
    have hfun : (fun u => ‖g u‖ ^ 2) =
        fun u => (Icc (-(n : ℝ)) n).indicator (fun u => Real.exp u) u := by
      funext u
      by_cases hu : u ∈ Icc (-(n : ℝ)) n
      · simp only [g, indicator_of_mem hu, one_mul]
        change ‖(Real.exp (min (n : ℝ) u / 2) : ℂ)‖ ^ 2 = Real.exp u
        rw [min_eq_right hu.2, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          sq, ← Real.exp_add, add_halves]
      · simp [g, indicator_of_notMem hu]
    rw [hfun] at hsq
    have hle : ‖(E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm y‖ ^ 2 ≤ ‖y‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).norm_apply_le y) 2
    linarith
  exact integrable_exp_of_Icc_bound μ (‖y‖ ^ 2) hbound

private theorem kms_strip_tail_bound (E : BorelPVM H) (x y : H) (n m : ℕ) (hnm : n ≤ m)
    {z : ℂ} (hz0 : 0 ≤ z.im) (hz2 : z.im ≤ 2 * Real.pi)
    (hx : Integrable (fun u : ℝ => Real.exp u) (BorelPVM.scalarPVMMeasureB E x))
    (hy : Integrable (fun u : ℝ => Real.exp u) (BorelPVM.scalarPVMMeasureB E y)) :
    ‖BorelPVM.offDiagIntegralB E (stripPhase m z) x y -
      BorelPVM.offDiagIntegralB E (stripPhase n z) x y‖ ^ 2 ≤
      (∫ u, (Icc (-(n : ℝ)) n)ᶜ.indicator (fun u => 1 + Real.exp u) u
        ∂(BorelPVM.scalarPVMMeasureB E x)) *
      (∫ u, (Icc (-(n : ℝ)) n)ᶜ.indicator (fun u => 1 + Real.exp u) u
        ∂(BorelPVM.scalarPVMMeasureB E y)) := by
  let S : Set ℝ := Icc (-(m : ℝ)) m \ Icc (-(n : ℝ)) n
  have hSm : MeasurableSet S := measurableSet_Icc.diff measurableSet_Icc
  let α : ℝ → ℂ := fun u =>
    S.indicator (fun _ => (1 : ℂ)) u *
      Complex.exp (Complex.I * ((starRingEnd ℂ) z / 2) * (u : ℂ) / (2 * (Real.pi : ℂ)))
  let β : ℝ → ℂ := fun u =>
    S.indicator (fun _ => (1 : ℂ)) u *
      Complex.exp (-Complex.I * (z / 2) * (u : ℂ) / (2 * (Real.pi : ℂ)))
  have hmα : Measurable α := (measurable_const.indicator hSm).mul (by fun_prop)
  have hmβ : Measurable β := (measurable_const.indicator hSm).mul (by fun_prop)
  have hreα (u : ℝ) :
      (Complex.I * ((starRingEnd ℂ) z / 2) * (u : ℂ) / (2 * (Real.pi : ℂ))).re =
        z.im * u / (4 * Real.pi) := by
    have hnum : Complex.I * ((starRingEnd ℂ) z / 2) * (u : ℂ) / (2 * (Real.pi : ℂ)) =
        (Complex.I * (starRingEnd ℂ) z * (u : ℂ)) * (((4 * Real.pi)⁻¹ : ℝ) : ℂ) := by
      push_cast; ring
    rw [hnum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.mul_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hreβ (u : ℝ) :
      (-Complex.I * (z / 2) * (u : ℂ) / (2 * (Real.pi : ℂ))).re =
        z.im * u / (4 * Real.pi) := by
    have hnum : -Complex.I * (z / 2) * (u : ℂ) / (2 * (Real.pi : ℂ)) =
        (-Complex.I * z * (u : ℂ)) * (((4 * Real.pi)⁻¹ : ℝ) : ℂ) := by
      push_cast; ring
    rw [hnum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.mul_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hbα : ∀ u, ‖α u‖ ≤ Real.exp ((m : ℝ) / 2) := fun u => by
    by_cases hu : u ∈ S
    · rw [show α u = Complex.exp (Complex.I * ((starRingEnd ℂ) z / 2) * (u : ℂ) /
          (2 * (Real.pi : ℂ))) by simp [α, indicator_of_mem hu], Complex.norm_exp, hreα]
      apply Real.exp_le_exp.mpr
      have h1 : z.im * u ≤ 2 * Real.pi * (m : ℝ) := by
        have hum : u ≤ (m : ℝ) := hu.1.2
        rcases le_or_gt 0 u with h0 | h0
        · exact mul_le_mul hz2 hum h0 (by positivity)
        · exact (mul_nonpos_of_nonneg_of_nonpos hz0 h0.le).trans (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    · simp [α, indicator_of_notMem hu, (Real.exp_pos _).le]
  have hbβ : ∀ u, ‖β u‖ ≤ Real.exp ((m : ℝ) / 2) := fun u => by
    by_cases hu : u ∈ S
    · rw [show β u = Complex.exp (-Complex.I * (z / 2) * (u : ℂ) / (2 * (Real.pi : ℂ))) by
          simp [β, indicator_of_mem hu], Complex.norm_exp, hreβ]
      apply Real.exp_le_exp.mpr
      have h1 : z.im * u ≤ 2 * Real.pi * (m : ℝ) := by
        have hum : u ≤ (m : ℝ) := hu.1.2
        rcases le_or_gt 0 u with h0 | h0
        · exact mul_le_mul hz2 hum h0 (by positivity)
        · exact (mul_nonpos_of_nonneg_of_nonpos hz0 h0.le).trans (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    · simp [β, indicator_of_notMem hu, (Real.exp_pos _).le]
  have hprod : (fun u => (starRingEnd ℂ) (α u) * β u) =
      fun u => stripPhase m z u - stripPhase n z u := by
    funext u
    have hsub_ind : (Icc (-(m : ℝ)) m).indicator (fun _ => (1 : ℂ)) u -
        (Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) u = S.indicator (fun _ => (1 : ℂ)) u := by
      by_cases hm : u ∈ Icc (-(m : ℝ)) m <;> by_cases hn : u ∈ Icc (-(n : ℝ)) n
      · simp [S, indicator_of_mem, indicator_of_notMem, hm, hn]
      · simp [S, indicator_of_mem, indicator_of_notMem, hm, hn]
      · exfalso
        exact hm ⟨by linarith [Nat.cast_le (α := ℝ).mpr hnm, hn.1],
          hn.2.trans (Nat.cast_le.mpr hnm)⟩
      · simp [S, indicator_of_notMem, hm, hn]
    by_cases hu : u ∈ S
    · have h1 : (Icc (-(m : ℝ)) m).indicator (fun _ => (1 : ℂ)) u -
          (Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) u = 1 := by
        rw [hsub_ind, indicator_of_mem hu]
      simp only [stripPhase]
      rw [← sub_mul, h1, one_mul]
      simp only [α, β, indicator_of_mem hu, one_mul, ← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_div₀, map_mul, Complex.conj_I, starRingEnd_self_apply, Complex.conj_ofReal,
        map_ofNat]
      ring
    · have h0 : (Icc (-(m : ℝ)) m).indicator (fun _ => (1 : ℂ)) u -
          (Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) u = 0 := by
        rw [hsub_ind, indicator_of_notMem hu]
      simp only [α, β, indicator_of_notMem hu, zero_mul, map_zero, stripPhase]
      rw [← sub_mul, h0, zero_mul]
  have hdiff_eq : BorelPVM.offDiagIntegralB E (stripPhase m z) x y -
      BorelPVM.offDiagIntegralB E (stripPhase n z) x y =
      inner ℂ (BorelPVM.offDiagOpB E α hmα hbα x) (BorelPVM.offDiagOpB E β hmβ hbβ y) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, BorelPVM.offDiagOpB_adjoint,
      ← ContinuousLinearMap.comp_apply,
      BorelPVM.offDiagOpB_mul E (fun u => (starRingEnd ℂ) (α u)) β
        (Complex.continuous_conj.measurable.comp hmα)
        (fun u => by rw [Complex.norm_conj]; exact hbα u) hmβ hbβ
        (hmβ.mul (Complex.continuous_conj.measurable.comp hmα))
        (Cp := Real.exp ((m : ℝ) / 2) * Real.exp ((m : ℝ) / 2))
        (fun u => by
          rw [norm_mul, Complex.norm_conj]
          exact mul_le_mul (hbβ u) (hbα u) (norm_nonneg _) (Real.exp_pos _).le)]
    have hcomm : (fun u => β u * (starRingEnd ℂ) (α u)) =
        fun u => stripPhase m z u - stripPhase n z u := by
      funext u; rw [mul_comm]; exact congrFun hprod u
    rw [BorelPVM.offDiagOpB_congr E hcomm _ _
      ((stripPhase_measurable m z).sub (stripPhase_measurable n z))
      (C₂ := Real.exp (|z.im| * (m : ℝ) / (2 * Real.pi)) +
        Real.exp (|z.im| * (n : ℝ) / (2 * Real.pi)))
      (fun u => (norm_sub_le _ _).trans
        (add_le_add (stripPhase_bound m z u) (stripPhase_bound n z u))),
      BorelPVM.offDiagOpB_inner,
      BorelPVM.offDiagIntegralB_sub_of_bounded E (stripPhase m z) (stripPhase n z) x y
        (stripPhase_measurable m z) (stripPhase_measurable n z)
        (stripPhase_bound m z) (stripPhase_bound n z)]
  rw [hdiff_eq]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (BorelPVM.offDiagOpB E α hmα hbα x)
    (BorelPVM.offDiagOpB E β hmβ hbβ y)
  have hle_exp : ∀ u : ℝ, Real.exp (z.im * u / (2 * Real.pi)) ≤ 1 + Real.exp u := fun u => by
    rcases le_or_gt u 0 with hu | hu
    · have h1 : z.im * u / (2 * Real.pi) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hz0 hu) (by positivity)
      linarith [Real.exp_le_one_iff.mpr h1, Real.exp_pos u]
    · have h1 : z.im * u / (2 * Real.pi) ≤ u := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hz2, hu]
      linarith [Real.exp_le_exp.mpr h1]
  have hnorm_α : ‖BorelPVM.offDiagOpB E α hmα hbα x‖ ^ 2 ≤
      ∫ u, (Icc (-(n : ℝ)) n)ᶜ.indicator (fun u => 1 + Real.exp u) u
        ∂(BorelPVM.scalarPVMMeasureB E x) := by
    rw [BorelPVM.norm_offDiagOpB_apply_sq]
    apply integral_mono_of_nonneg (ae_of_all _ fun u => sq_nonneg _)
      (((integrable_const (1 : ℝ)).add hx).indicator measurableSet_Icc.compl)
    refine ae_of_all _ fun u => ?_
    change ‖α u‖ ^ 2 ≤ (Icc (-(n : ℝ)) n)ᶜ.indicator (fun u => 1 + Real.exp u) u
    by_cases hu : u ∈ S
    · rw [indicator_of_mem hu.2]
      rw [show α u = Complex.exp (Complex.I * ((starRingEnd ℂ) z / 2) * (u : ℂ) /
          (2 * (Real.pi : ℂ))) by simp [α, indicator_of_mem hu], Complex.norm_exp, hreα,
        sq, ← Real.exp_add]
      have ha : z.im * u / (4 * Real.pi) + z.im * u / (4 * Real.pi) =
          z.im * u / (2 * Real.pi) := by ring
      rw [ha]
      exact hle_exp u
    · simp only [α, indicator_of_notMem hu, zero_mul, norm_zero, sq, mul_zero]
      by_cases hn : u ∈ (Icc (-(n : ℝ)) n)ᶜ
      · rw [indicator_of_mem hn]; linarith [Real.exp_pos u]
      · rw [indicator_of_notMem hn]
  have hnorm_β : ‖BorelPVM.offDiagOpB E β hmβ hbβ y‖ ^ 2 ≤
      ∫ u, (Icc (-(n : ℝ)) n)ᶜ.indicator (fun u => 1 + Real.exp u) u
        ∂(BorelPVM.scalarPVMMeasureB E y) := by
    rw [BorelPVM.norm_offDiagOpB_apply_sq]
    apply integral_mono_of_nonneg (ae_of_all _ fun u => sq_nonneg _)
      (((integrable_const (1 : ℝ)).add hy).indicator measurableSet_Icc.compl)
    refine ae_of_all _ fun u => ?_
    change ‖β u‖ ^ 2 ≤ (Icc (-(n : ℝ)) n)ᶜ.indicator (fun u => 1 + Real.exp u) u
    by_cases hu : u ∈ S
    · rw [indicator_of_mem hu.2]
      rw [show β u = Complex.exp (-Complex.I * (z / 2) * (u : ℂ) / (2 * (Real.pi : ℂ))) by
          simp [β, indicator_of_mem hu], Complex.norm_exp, hreβ, sq, ← Real.exp_add]
      have ha : z.im * u / (4 * Real.pi) + z.im * u / (4 * Real.pi) =
          z.im * u / (2 * Real.pi) := by ring
      rw [ha]
      exact hle_exp u
    · simp only [β, indicator_of_notMem hu, zero_mul, norm_zero, sq, mul_zero]
      by_cases hn : u ∈ (Icc (-(n : ℝ)) n)ᶜ
      · rw [indicator_of_mem hn]; linarith [Real.exp_pos u]
      · rw [indicator_of_notMem hn]
  have hcs2 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
  rw [mul_pow] at hcs2
  exact hcs2.trans (mul_le_mul hnorm_α hnorm_β (sq_nonneg _)
    ((sq_nonneg _).trans hnorm_α))

private theorem kms_strip_approx_real (E : BorelPVM H) (xa xb : H) (s : ℝ) :
    Tendsto (fun n : ℕ => BorelPVM.offDiagIntegralB E (stripPhase n (s : ℂ)) xa xb)
      atTop (𝓝 (inner ℂ xa ((borelRealSpectralCalculus E).unitary (-s / (2 * Real.pi)) xb))) := by
  let D := borelRealSpectralCalculus E
  have hproj := proj_Icc_tendsto_self E (D.unitary (-s / (2 * Real.pi)) xb)
  refine ((continuous_const.inner continuous_id).tendsto _).comp hproj |>.congr fun n => ?_
  change inner ℂ xa ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
    (D.unitary (-s / (2 * Real.pi)) xb)) =
    BorelPVM.offDiagIntegralB E (stripPhase n (s : ℂ)) xa xb
  have hfun : stripPhase n (s : ℂ) =
      fun u => (Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) u *
        spectralCharacter (-s / (2 * Real.pi)) u := by
    funext u
    unfold stripPhase
    congr 1
    change Complex.exp (-Complex.I * (s : ℂ) * (u : ℂ) / (2 * (Real.pi : ℂ))) =
      Complex.exp (((-s / (2 * Real.pi) * u : ℝ) : ℂ) * Complex.I)
    congr 1
    push_cast
    ring
  have hm1 : Measurable (fun u => (Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) u *
      spectralCharacter (-s / (2 * Real.pi)) u) :=
    (measurable_const.indicator measurableSet_Icc).mul
      (spectralCharacter _).continuous.measurable
  have hb1 : ∀ u, ‖(Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) u *
      spectralCharacter (-s / (2 * Real.pi)) u‖ ≤ ‖spectralCharacter (-s / (2 * Real.pi))‖ :=
    fun u => by
      by_cases hu : u ∈ Icc (-(n : ℝ)) n
      · simp only [indicator_of_mem hu, one_mul]
        exact (spectralCharacter (-s / (2 * Real.pi))).norm_coe_le_norm u
      · simp only [indicator_of_notMem hu, zero_mul, norm_zero]
        exact norm_nonneg _
  have hpl := congrArg (fun T : H →L[ℂ] H => T xb) (BorelPVM.offDiagOpB_proj_left_of E
    (spectralCharacter (-s / (2 * Real.pi))) (spectralCharacter _).continuous.measurable
    (spectralCharacter _).norm_coe_le_norm measurableSet_Icc hm1 hb1)
  change inner ℂ xa (((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm.comp
    (BorelPVM.offDiagOpB E (spectralCharacter (-s / (2 * Real.pi))) _ _)) xb) = _
  rw [hpl, BorelPVM.offDiagOpB_congr E hfun.symm _ _ (stripPhase_measurable n _)
    (stripPhase_bound n _), BorelPVM.offDiagOpB_inner]

private theorem kms_strip_approx_top (E : BorelPVM H) {xa ya xb yb : H}
    (hxa : (xa, ya) ∈ (borelRealSpectralCalculus E).halfGraph)
    (hxb : (xb, yb) ∈ (borelRealSpectralCalculus E).halfGraph) (s : ℝ) :
    Tendsto (fun n : ℕ =>
      BorelPVM.offDiagIntegralB E
        (stripPhase n ((s : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I)) xa xb)
      atTop (𝓝 (inner ℂ ya ((borelRealSpectralCalculus E).unitary (-s / (2 * Real.pi)) yb))) := by
  let D := borelRealSpectralCalculus E
  let z : ℂ := (s : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I
  have hFn (n : ℕ) : BorelPVM.offDiagIntegralB E (stripPhase n z) xa xb =
      inner ℂ ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
          (D.calculus (halfExponentialCutoff n) xa))
        (D.unitary (-s / (2 * Real.pi))
          ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
            (D.calculus (halfExponentialCutoff n) xb))) := by
    let Sn := Icc (-(n : ℝ)) n
    let g₁ : ℝ → ℂ := fun u => Sn.indicator (fun _ => (1 : ℂ)) u * halfExponentialCutoff n u
    let g₂ : ℝ → ℂ := fun u =>
      Sn.indicator (fun _ => (1 : ℂ)) u *
        (spectralCharacter (-s / (2 * Real.pi)) u * halfExponentialCutoff n u)
    have hmg₁ : Measurable g₁ :=
      (measurable_const.indicator measurableSet_Icc).mul
        (halfExponentialCutoff n).continuous.measurable
    have hbg₁ : ∀ u, ‖g₁ u‖ ≤ ‖halfExponentialCutoff n‖ := fun u => by
      by_cases hu : u ∈ Sn
      · simp only [g₁, indicator_of_mem hu, one_mul]
        exact (halfExponentialCutoff n).norm_coe_le_norm u
      · simp only [g₁, indicator_of_notMem hu, zero_mul, norm_zero]
        exact norm_nonneg _
    have hmg₂ : Measurable g₂ :=
      (measurable_const.indicator measurableSet_Icc).mul
        ((spectralCharacter _).continuous.measurable.mul
          (halfExponentialCutoff n).continuous.measurable)
    have hbg₂ : ∀ u, ‖g₂ u‖ ≤ ‖halfExponentialCutoff n‖ := fun u => by
      by_cases hu : u ∈ Sn
      · simp only [g₂, indicator_of_mem hu, one_mul, norm_mul, spectralCharacter_norm, one_mul]
        exact (halfExponentialCutoff n).norm_coe_le_norm u
      · simp only [g₂, indicator_of_notMem hu, zero_mul, norm_zero]
        exact norm_nonneg _
    have hL : (E.proj Sn measurableSet_Icc).toClm (D.calculus (halfExponentialCutoff n) xa) =
        BorelPVM.offDiagOpB E g₁ hmg₁ hbg₁ xa :=
      congrArg (fun T : H →L[ℂ] H => T xa) (BorelPVM.offDiagOpB_proj_left_of E
        (halfExponentialCutoff n) (halfExponentialCutoff n).continuous.measurable
        (halfExponentialCutoff n).norm_coe_le_norm measurableSet_Icc hmg₁ hbg₁)
    have hR : D.unitary (-s / (2 * Real.pi))
          ((E.proj Sn measurableSet_Icc).toClm (D.calculus (halfExponentialCutoff n) xb)) =
        BorelPVM.offDiagOpB E g₂ hmg₂ hbg₂ xb := by
      have h1 : (E.proj Sn measurableSet_Icc).toClm (D.calculus (halfExponentialCutoff n) xb) =
          BorelPVM.offDiagOpB E g₁ hmg₁ hbg₁ xb :=
        congrArg (fun T : H →L[ℂ] H => T xb) (BorelPVM.offDiagOpB_proj_left_of E
          (halfExponentialCutoff n) (halfExponentialCutoff n).continuous.measurable
          (halfExponentialCutoff n).norm_coe_le_norm measurableSet_Icc hmg₁ hbg₁)
      rw [h1]
      change ((BorelPVM.offDiagOpB E (spectralCharacter (-s / (2 * Real.pi))) _ _).comp
        (BorelPVM.offDiagOpB E g₁ hmg₁ hbg₁)) xb = _
      rw [BorelPVM.offDiagOpB_mul E _ g₁ _ _ hmg₁ hbg₁
        (hmg₁.mul (spectralCharacter _).continuous.measurable)
        (Cp := ‖halfExponentialCutoff n‖) (fun u => by
          rw [norm_mul, spectralCharacter_norm, mul_one]; exact hbg₁ u)]
      refine congrArg (fun T : H →L[ℂ] H => T xb) (BorelPVM.offDiagOpB_congr E
        (funext fun u => by
          by_cases hu : u ∈ Sn <;>
            simp [g₁, g₂, indicator_of_mem, indicator_of_notMem, hu, mul_comm]) _ _ _ _)
    rw [hL, hR, ← ContinuousLinearMap.adjoint_inner_right, BorelPVM.offDiagOpB_adjoint,
      ← ContinuousLinearMap.comp_apply,
      BorelPVM.offDiagOpB_mul E (fun t => (starRingEnd ℂ) (g₁ t)) g₂
        (Complex.continuous_conj.measurable.comp hmg₁)
        (fun t => by rw [Complex.norm_conj]; exact hbg₁ t) hmg₂ hbg₂
        (hmg₂.mul (Complex.continuous_conj.measurable.comp hmg₁))
        (Cp := ‖halfExponentialCutoff n‖ * ‖halfExponentialCutoff n‖)
        (fun u => by
          rw [norm_mul, Complex.norm_conj]
          exact mul_le_mul (hbg₂ u) (hbg₁ u) (norm_nonneg _) (norm_nonneg _))]
    have hmatch : (fun u => g₂ u * (starRingEnd ℂ) (g₁ u)) = stripPhase n z := by
      funext u
      by_cases hu : u ∈ Icc (-(n : ℝ)) n
      · simp only [g₁, g₂, Sn, stripPhase, indicator_of_mem hu, one_mul,
          spectralCharacter, halfExponentialCutoff]
        change Complex.exp (((-s / (2 * Real.pi) * u : ℝ) : ℂ) * Complex.I) *
            (Real.exp (min (n : ℝ) u / 2) : ℂ) *
            (starRingEnd ℂ) (Real.exp (min (n : ℝ) u / 2) : ℂ) =
          Complex.exp (-Complex.I * z * (u : ℂ) / (2 * (Real.pi : ℂ)))
        rw [Complex.conj_ofReal, min_eq_right hu.2, mul_assoc, ← Complex.ofReal_mul,
          ← Real.exp_add, add_halves, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
        dsimp [z]
        push_cast
        field_simp [hpi]
        linear_combination (2 * (Real.pi : ℂ) * (u : ℂ)) * Complex.I_sq
      · simp only [g₁, g₂, Sn, stripPhase, indicator_of_notMem hu, zero_mul, map_zero, mul_zero]
    rw [BorelPVM.offDiagOpB_congr E hmatch _ _ (stripPhase_measurable n z)
      (stripPhase_bound n z), BorelPVM.offDiagOpB_inner]
  change Tendsto (fun n : ℕ => BorelPVM.offDiagIntegralB E (stripPhase n z) xa xb) atTop _
  simp_rw [hFn]
  have hproj_conv (v w : H) (hvw : (v, w) ∈ D.halfGraph) :
      Tendsto (fun n : ℕ =>
        (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
          (D.calculus (halfExponentialCutoff n) v)) atTop (𝓝 w) := by
    have h1 := proj_Icc_tendsto_self E w
    have hdiff : Tendsto (fun n : ℕ =>
        (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
          (D.calculus (halfExponentialCutoff n) v - w)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n =>
        (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).norm_apply_le _) ?_
      have hsub := hvw.sub_const w
      rw [sub_self] at hsub
      exact tendsto_zero_iff_norm_tendsto_zero.mp hsub
    have hsum := hdiff.add h1
    rw [zero_add] at hsum
    refine hsum.congr fun n => ?_
    rw [map_sub, sub_add_cancel]
  exact (hproj_conv xa ya hxa).inner
    (((D.unitary (-s / (2 * Real.pi))).continuous.tendsto _).comp (hproj_conv xb yb hxb))

theorem borel_kms_strip_of_standardModularData [Nontrivial H] (E : BorelPVM H)
    (Θ : AntiunitaryInvolution H) (S : StandardModularData H)
    (hSD : S.D = borelRealSpectralCalculus E)
    (hSJ : S.J = antiunitaryEquiv Θ)
    (hcomm : ∀ (t : ℝ) (x : H),
      Θ.toFun (((BorelPVM.stoneGroupB E).U t).toClm x) =
        ((BorelPVM.stoneGroupB E).U t).toClm (Θ.toFun x))
    (hfix : ∀ t : ℝ, (borelRealSpectralCalculus E).unitary t S.xi = S.xi)
    {a b : H →L[ℂ] H} (ha : a ∈ S.M) (hb : b ∈ S.M) :
    ∃ F : ℂ → ℂ,
      ContinuousOn F {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 2 * Real.pi} ∧
      (∀ z : ℂ, 0 < z.im → z.im < 2 * Real.pi → DifferentiableAt ℂ F z) ∧
      (∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ 2 * Real.pi → ‖F z‖ ≤ C) ∧
      (∀ s : ℝ, F (s : ℂ) =
        inner ℂ S.xi ((a * (S.D.unitary (-s / (2 * Real.pi)) * b *
          S.D.unitary (s / (2 * Real.pi)))) S.xi)) ∧
      (∀ s : ℝ, F ((s : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        inner ℂ S.xi (((S.D.unitary (-s / (2 * Real.pi)) * b *
          S.D.unitary (s / (2 * Real.pi))) * a) S.xi)) := by
  let D := borelRealSpectralCalculus E
  let xa : H := (star a) S.xi
  let ya : H := Θ.toFun (a S.xi)
  let xb : H := b S.xi
  let yb : H := Θ.toFun ((star b) S.xi)
  have hmem_hg (c : H →L[ℂ] H) (hc : c ∈ S.M) :
      (c S.xi, Θ.toFun ((star c) S.xi)) ∈ D.halfGraph := by
    have hmem : (c S.xi, (star c) S.xi) ∈ closure {p : H × H | ∃ d : H →L[ℂ] H,
        d ∈ S.M ∧ p = (d S.xi, (star d) S.xi)} :=
      subset_closure ⟨c, hc, rfl⟩
    rw [S.tomita_graph] at hmem
    rcases hmem with ⟨q, hq, hcq⟩
    have hqeq : q = Θ.toFun ((star c) S.xi) := by
      have h1 := congrArg Θ.toFun hcq
      rw [hSJ] at h1
      change Θ.toFun ((star c) S.xi) = Θ.toFun (Θ.toFun q) at h1
      rw [Θ.involution] at h1
      exact h1.symm
    dsimp only [D]
    rw [← hqeq, ← hSD]
    exact hq
  have hxa_hg : (xa, ya) ∈ D.halfGraph := by
    simpa only [xa, ya, star_star] using hmem_hg (star a) (star_mem ha)
  have hxb_hg : (xb, yb) ∈ D.halfGraph := hmem_hg b hb
  have hxa_int := halfGraph_integrable_exp E hxa_hg
  have hxb_int := halfGraph_integrable_exp E hxb_hg
  let K : Set ℂ := {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 2 * Real.pi}
  let Fn : ℕ → ℂ → ℂ := fun n z => BorelPVM.offDiagIntegralB E (stripPhase n z) xa xb
  have htail_zero (v : H) (hv : Integrable (fun u : ℝ => Real.exp u)
      (BorelPVM.scalarPVMMeasureB E v)) :
      Tendsto (fun n : ℕ => Real.sqrt (∫ u, (Icc (-(n : ℝ)) n)ᶜ.indicator
        (fun u => 1 + Real.exp u) u ∂(BorelPVM.scalarPVMMeasureB E v))) atTop (𝓝 0) := by
    have ht := tendsto_integral_of_dominated_convergence (fun u => 1 + Real.exp u)
      (fun n => ((continuous_const.add Real.continuous_exp).measurable.indicator
        measurableSet_Icc.compl).aestronglyMeasurable)
      ((integrable_const (1 : ℝ)).add hv)
      (fun n => ae_of_all _ fun u => by
        change ‖(Icc (-(n : ℝ)) n)ᶜ.indicator (fun u => 1 + Real.exp u) u‖ ≤ 1 + Real.exp u
        by_cases hu : u ∈ (Icc (-(n : ℝ)) n)ᶜ
        · rw [indicator_of_mem hu, Real.norm_of_nonneg (by positivity)]
        · rw [indicator_of_notMem hu, norm_zero]; positivity)
      (ae_of_all _ fun u => by
        obtain ⟨N, hN⟩ := exists_nat_ge |u|
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop N] with n hn
        have hu : u ∉ (Icc (-(n : ℝ)) n)ᶜ :=
          not_not.mpr (abs_le.mp (hN.trans (Nat.cast_le.mpr hn)))
        exact (indicator_of_notMem hu _).symm)
    rw [integral_zero] at ht
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp ht
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt
  have hprod_zero : Tendsto (fun n : ℕ =>
      Real.sqrt (∫ u, (Icc (-(n : ℝ)) n)ᶜ.indicator (fun u => 1 + Real.exp u) u
        ∂(BorelPVM.scalarPVMMeasureB E xa)) *
      Real.sqrt (∫ u, (Icc (-(n : ℝ)) n)ᶜ.indicator (fun u => 1 + Real.exp u) u
        ∂(BorelPVM.scalarPVMMeasureB E xb))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (htail_zero xa hxa_int).mul (htail_zero xb hxb_int)
  have htail_bound (n m : ℕ) (hnm : n ≤ m) {z : ℂ} (hz0 : 0 ≤ z.im) (hz2 : z.im ≤ 2 * Real.pi) :
      ‖Fn m z - Fn n z‖ ≤
        Real.sqrt (∫ u, (Icc (-(n : ℝ)) n)ᶜ.indicator (fun u => 1 + Real.exp u) u
          ∂(BorelPVM.scalarPVMMeasureB E xa)) *
        Real.sqrt (∫ u, (Icc (-(n : ℝ)) n)ᶜ.indicator (fun u => 1 + Real.exp u) u
          ∂(BorelPVM.scalarPVMMeasureB E xb)) := by
    have hnn : 0 ≤ ∫ u, (Icc (-(n : ℝ)) n)ᶜ.indicator (fun u => 1 + Real.exp u) u
        ∂(BorelPVM.scalarPVMMeasureB E xa) :=
      integral_nonneg fun u => by
        by_cases hu : u ∈ (Icc (-(n : ℝ)) n)ᶜ
        · rw [indicator_of_mem hu]; positivity
        · rw [indicator_of_notMem hu]; exact le_refl 0
    rw [← Real.sqrt_mul hnn, ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (kms_strip_tail_bound E xa xb n m hnm hz0 hz2 hxa_int hxb_int)
  have hcauchy : UniformCauchySeqOn Fn atTop K := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hprod_zero) ε hε
    refine ⟨N, fun m hm k hk z hz => ?_⟩
    rcases le_total m k with hmk | hkm
    · rw [dist_comm, dist_eq_norm]
      refine (htail_bound m k hmk hz.1 hz.2).trans_lt ?_
      have hlt := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _))] at hlt
      exact hlt
    · rw [dist_eq_norm]
      refine (htail_bound k m hkm hz.1 hz.2).trans_lt ?_
      have hlt := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _))] at hlt
      exact hlt
  let F : ℂ → ℂ := fun z => limUnder atTop (fun n => Fn n z)
  have hFu : TendstoUniformlyOn Fn F atTop K := by
    refine hcauchy.tendstoUniformlyOn_of_tendsto fun z hz => ?_
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (hcauchy.cauchySeq hz)
    dsimp only [F]
    rwa [hl.limUnder_eq]
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · exact hFu.continuousOn (Eventually.of_forall (p := fun n => ContinuousOn (Fn n) K) fun n =>
      (differentiable_offDiagIntegralB_stripPhase E n xa xb).continuous.continuousOn).frequently
  · intro z hz0 hz2
    let U : Set ℂ := {w : ℂ | 0 < w.im} ∩ {w : ℂ | w.im < 2 * Real.pi}
    have hUopen : IsOpen U :=
      (isOpen_lt (continuous_const : Continuous fun _ : ℂ => (0 : ℝ)) Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im
          (continuous_const : Continuous fun _ : ℂ => 2 * Real.pi))
    have hUsub : U ⊆ K := fun w hw => ⟨hw.1.le, hw.2.le⟩
    have hdiffU : DifferentiableOn ℂ F U :=
      (hFu.mono hUsub).tendstoLocallyUniformlyOn.differentiableOn
        (Eventually.of_forall fun n =>
          (differentiable_offDiagIntegralB_stripPhase E n xa xb).differentiableOn) hUopen
    exact hdiffU.differentiableAt (hUopen.mem_nhds ⟨hz0, hz2⟩)
  · refine ⟨‖Fn 0 ((0 : ℂ))‖ +
        Real.sqrt (∫ u, (1 + Real.exp u) ∂(BorelPVM.scalarPVMMeasureB E xa)) *
        Real.sqrt (∫ u, (1 + Real.exp u) ∂(BorelPVM.scalarPVMMeasureB E xb)) +
        ‖xa‖ * ‖xb‖, fun z hz0 hz2 => ?_⟩
    have h0z : ‖Fn 0 z‖ ≤ ‖xa‖ * ‖xb‖ := by
      have h1 : Fn 0 z = inner ℂ xa (BorelPVM.offDiagOpB E (stripPhase 0 z)
          (stripPhase_measurable 0 z) (stripPhase_bound 0 z) xb) :=
        (BorelPVM.offDiagOpB_inner E _ _ _ xa xb).symm
      rw [h1]
      have hbd1 : ∀ u, ‖stripPhase 0 z u‖ ≤ 1 := fun u => by simpa using stripPhase_bound 0 z u
      have hnorm : ‖BorelPVM.offDiagOpB E (stripPhase 0 z) (stripPhase_measurable 0 z)
          (stripPhase_bound 0 z) xb‖ ≤ ‖xb‖ := by
        rw [BorelPVM.offDiagOpB_congr E rfl _ _ (stripPhase_measurable 0 z) hbd1]
        simpa using BorelPVM.norm_offDiagOpB_apply_le_sharp E (stripPhase 0 z)
          (stripPhase_measurable 0 z) (C := 1) hbd1 xb
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
    apply le_of_tendsto (hFu.tendsto_at ⟨hz0, hz2⟩).norm
    refine Eventually.of_forall fun n => ?_
    have htri : ‖Fn n z‖ ≤ ‖Fn 0 z‖ + ‖Fn n z - Fn 0 z‖ := by
      simpa [add_sub_cancel] using norm_add_le (Fn 0 z) (Fn n z - Fn 0 z)
    have hdiff := htail_bound 0 n (Nat.zero_le n) hz0 hz2
    simp only [Nat.cast_zero] at hdiff
    have hle1 (v : H) (hv : Integrable (fun u : ℝ => Real.exp u)
        (BorelPVM.scalarPVMMeasureB E v)) :
        Real.sqrt (∫ u, (Icc (-(0 : ℝ)) 0)ᶜ.indicator (fun u => 1 + Real.exp u) u
          ∂(BorelPVM.scalarPVMMeasureB E v)) ≤
          Real.sqrt (∫ u, (1 + Real.exp u) ∂(BorelPVM.scalarPVMMeasureB E v)) := by
      apply Real.sqrt_le_sqrt
      apply integral_mono_of_nonneg
        (ae_of_all _ fun u => by
          change 0 ≤ (Icc (-(0 : ℝ)) 0)ᶜ.indicator (fun u => 1 + Real.exp u) u
          by_cases hu : u ∈ (Icc (-(0 : ℝ)) 0)ᶜ
          · rw [indicator_of_mem hu]; positivity
          · rw [indicator_of_notMem hu])
        ((integrable_const (1 : ℝ)).add hv)
      refine ae_of_all _ fun u => ?_
      change (Icc (-(0 : ℝ)) 0)ᶜ.indicator (fun u => 1 + Real.exp u) u ≤ 1 + Real.exp u
      by_cases hu : u ∈ (Icc (-(0 : ℝ)) 0)ᶜ
      · rw [indicator_of_mem hu]
      · rw [indicator_of_notMem hu]; positivity
    have hsq := mul_le_mul (hle1 xa hxa_int) (hle1 xb hxb_int)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith [htri, h0z, hdiff, hsq, norm_nonneg (Fn 0 (0 : ℂ))]
  · intro s
    have hsK : (s : ℂ) ∈ K := by
      refine ⟨?_, ?_⟩
      · simp
      · simp only [Complex.ofReal_im]; positivity
    rw [tendsto_nhds_unique (hFu.tendsto_at hsK)
      (kms_strip_approx_real E xa xb s), hSD]
    change inner ℂ ((star a) S.xi) (D.unitary (-s / (2 * Real.pi)) (b S.xi)) =
      inner ℂ S.xi (a (D.unitary (-s / (2 * Real.pi)) (b (D.unitary (s / (2 * Real.pi)) S.xi))))
    rw [hfix, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  · intro s
    have hzK : (s : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I ∈ K := by
      refine ⟨?_, ?_⟩
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add]
        positivity
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add, le_refl]
    rw [tendsto_nhds_unique (hFu.tendsto_at hzK)
      (kms_strip_approx_top E hxa_hg hxb_hg s), hSD]
    have hUcomm : D.unitary (-s / (2 * Real.pi)) (Θ.toFun ((star b) S.xi)) =
        Θ.toFun (D.unitary (-s / (2 * Real.pi)) ((star b) S.xi)) := by
      rw [borelRealSpectralCalculus_unitary_eq]
      exact (hcomm (-s / (2 * Real.pi)) ((star b) S.xi)).symm
    change inner ℂ (Θ.toFun (a S.xi))
      (D.unitary (-s / (2 * Real.pi)) (Θ.toFun ((star b) S.xi))) = _
    rw [hUcomm, Θ.antiunitary]
    change inner ℂ (D.unitary (-s / (2 * Real.pi)) ((star b) S.xi)) (a S.xi) =
      inner ℂ S.xi (D.unitary (-s / (2 * Real.pi))
        (b (D.unitary (s / (2 * Real.pi)) (a S.xi))))
    have hstar : star (D.unitary (-s / (2 * Real.pi)) * b * D.unitary (s / (2 * Real.pi))) =
        D.unitary (-s / (2 * Real.pi)) * star b * D.unitary (s / (2 * Real.pi)) := by
      simp only [star_mul, D.unitary_star, neg_div, neg_neg, mul_assoc]
    have hlhs : D.unitary (-s / (2 * Real.pi)) ((star b) S.xi) =
        (star (D.unitary (-s / (2 * Real.pi)) * b * D.unitary (s / (2 * Real.pi)))) S.xi := by
      rw [hstar]
      change D.unitary (-s / (2 * Real.pi)) ((star b) S.xi) =
        D.unitary (-s / (2 * Real.pi)) ((star b) (D.unitary (s / (2 * Real.pi)) S.xi))
      rw [hfix]
    rw [hlhs, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    rfl

end BorelSpectralBridge

section OneParticleStrip

open PauliJordan (Position)

private def complexBoostShell (m : ℝ) (hm : 0 < m) (z : ℂ) (p : PauliJordan.Momentum) :
    Fin 4 → ℂ :=
  ![Complex.cosh z * (onShellEnergy m hm p : ℂ) + Complex.sinh z * (p 0 : ℂ),
    Complex.sinh z * (onShellEnergy m hm p : ℂ) + Complex.cosh z * (p 0 : ℂ),
    (p 1 : ℂ),
    (p 2 : ℂ)]

private def expPhase (k : Fin 4 → ℂ) (x : Position) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin 4, (x j : ℂ) * k j)

private theorem complex_cosh_im (z : ℂ) : (Complex.cosh z).im = Real.sinh z.re * Real.sin z.im := by
  rw [Complex.cosh, Complex.div_ofNat_im, Complex.add_im, Complex.exp_im, Complex.exp_im,
    Complex.neg_re, Complex.neg_im, Real.sin_neg, Real.sinh_eq]
  ring

private theorem complex_sinh_im (z : ℂ) : (Complex.sinh z).im = Real.cosh z.re * Real.sin z.im := by
  rw [Complex.sinh, Complex.div_ofNat_im, Complex.sub_im, Complex.exp_im, Complex.exp_im,
    Complex.neg_re, Complex.neg_im, Real.sin_neg, Real.cosh_eq]
  ring

private theorem norm_expPhase_complexBoostShell_le_one (m : ℝ) (hm : 0 < m) {z : ℂ}
    (hz0 : 0 ≤ z.im) (hzp : z.im ≤ Real.pi) (p : PauliJordan.Momentum) {x : Position}
    (hx : WithLp.ofLp x ∈ rightRindlerWedge) :
    ‖expPhase (complexBoostShell m hm z p) x‖ ≤ 1 := by
  rw [expPhase, Complex.norm_exp]
  apply Real.exp_le_one_iff.mpr
  have hre : (2 * (Real.pi : ℂ) * Complex.I *
      ∑ j : Fin 4, (x j : ℂ) * complexBoostShell m hm z p j).re =
      -(2 * Real.pi * Real.sin z.im *
        ((x 1 * Real.cosh z.re + x 0 * Real.sinh z.re) * onShellEnergy m hm p +
          (x 0 * Real.cosh z.re + x 1 * Real.sinh z.re) * p 0)) := by
    have hcoeff : (2 * (Real.pi : ℂ) * Complex.I).re = 0 ∧
        (2 * (Real.pi : ℂ) * Complex.I).im = 2 * Real.pi := by
      constructor <;> simp
    rw [Complex.mul_re, hcoeff.1, hcoeff.2, zero_mul, zero_sub]
    simp only [Fin.sum_univ_four, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, complexBoostShell, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, complex_cosh_im, complex_sinh_im]
    ring
  rw [hre]
  have hy : boostX z.re (WithLp.ofLp x) ∈ rightRindlerWedge := by
    have h := poincareActOnRegion_xBoost_rightRindlerWedge z.re
    have hmem : lorentzAction (sl2c_to_lorentz (xBoost z.re)) (WithLp.ofLp x) ∈
        rightRindlerWedge := by
      rw [← h]
      refine ⟨WithLp.ofLp x, hx, ?_⟩
      change lorentzAction (sl2c_to_lorentz (xBoost z.re)) (WithLp.ofLp x) + 0 = _
      simp
    rwa [lorentzAction_xBoost] at hmem
  have hy0 : boostX z.re (WithLp.ofLp x) 0 = x 0 * Real.cosh z.re + x 1 * Real.sinh z.re := by
    simp [boostX]; ring
  have hy1 : boostX z.re (WithLp.ofLp x) 1 = x 1 * Real.cosh z.re + x 0 * Real.sinh z.re := by
    simp [boostX]; ring
  have hlt : |boostX z.re (WithLp.ofLp x) 0| < boostX z.re (WithLp.ofLp x) 1 := hy
  have hp0 : |p 0| ≤ onShellEnergy m hm p := by
    have h1 : |p 0| ≤ ‖p‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p := (2 : ENNReal)) p (0 : Fin 3)
    have h2 : ‖p‖ ≤ onShellEnergy m hm p := by
      rw [onShellEnergy]
      have hsq : ‖p‖ ^ 2 ≤ ‖p‖ ^ 2 + m ^ 2 := by linarith [sq_nonneg m]
      simpa only [Real.sqrt_sq (norm_nonneg p)] using Real.sqrt_le_sqrt hsq
    exact h1.trans h2
  have hprod : 0 ≤ (x 1 * Real.cosh z.re + x 0 * Real.sinh z.re) * onShellEnergy m hm p +
      (x 0 * Real.cosh z.re + x 1 * Real.sinh z.re) * p 0 := by
    rw [← hy0, ← hy1]
    have hneg : -(boostX z.re (WithLp.ofLp x) 0 * p 0) ≤
        |boostX z.re (WithLp.ofLp x) 0| * |p 0| := by
      rw [← abs_mul]
      exact neg_le_abs _
    have hmul : |boostX z.re (WithLp.ofLp x) 0| * |p 0| ≤
        boostX z.re (WithLp.ofLp x) 1 * onShellEnergy m hm p :=
      mul_le_mul hlt.le hp0 (abs_nonneg _) (lt_of_le_of_lt (abs_nonneg _) hlt).le
    linarith
  have hsin : 0 ≤ Real.sin z.im := Real.sin_nonneg_of_nonneg_of_le_pi hz0 hzp
  have hpos : 0 ≤ 2 * Real.pi * Real.sin z.im *
      ((x 1 * Real.cosh z.re + x 0 * Real.sinh z.re) * onShellEnergy m hm p +
        (x 0 * Real.cosh z.re + x 1 * Real.sinh z.re) * p 0) :=
    mul_nonneg (mul_nonneg (by positivity) hsin) hprod
  linarith

private theorem complexBoostShell_real (m : ℝ) (hm : 0 < m) (σ : ℝ) (p : PauliJordan.Momentum) :
    complexBoostShell m hm (σ : ℂ) p = fun j =>
      ((WithLp.ofLp (massShellEmbed m hm
        (lorentzShellMap m (sl2c_to_lorentz (xBoost σ)) p)) j : ℝ) : ℂ) := by
  funext j
  rw [embed_lorentzShellMap, WithLp.ofLp_toLp, sl2c_to_lorentz_xBoost_transpose,
    sl2c_to_lorentz_xBoost_val]
  fin_cases j <;>
    simp [complexBoostShell, massShellEmbed, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Complex.ofReal_cosh, Complex.ofReal_sinh]

private theorem complexBoostShell_pi (m : ℝ) (hm : 0 < m) (p : PauliJordan.Momentum) :
    complexBoostShell m hm ((Real.pi : ℂ) * Complex.I) p =
      ![-(onShellEnergy m hm p : ℂ), -(p 0 : ℂ), (p 1 : ℂ), (p 2 : ℂ)] := by
  have hc : Complex.cosh ((Real.pi : ℂ) * Complex.I) = -1 := by
    rw [Complex.cosh_mul_I, Complex.cos_pi]
  have hs : Complex.sinh ((Real.pi : ℂ) * Complex.I) = 0 := by
    rw [Complex.sinh_mul_I, Complex.sin_pi, zero_mul]
  funext j
  fin_cases j <;> simp [complexBoostShell, hc, hs]

private def partialCoord (j : Fin 4) (g : Position → ℂ) (x : Position) : ℂ :=
  fderiv ℝ g x (EuclideanSpace.single j (1 : ℝ))

private theorem partialCoord_contDiff (j : Fin 4) {g : Position → ℂ}
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (partialCoord j g) :=
  ((ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j (1 : ℝ))).contDiff).comp
    (hg.fderiv_right (by simp))

private theorem partialCoord_tsupport_subset (j : Fin 4) {g : Position → ℂ} :
    tsupport (partialCoord j g) ⊆ tsupport g := by
  have hsub : Function.support (partialCoord j g) ⊆ tsupport g := by
    intro x hx
    by_contra hnot
    have hev : g =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have h0 : partialCoord j g x = 0 := by
      unfold partialCoord
      rw [hev.fderiv_eq]
      change fderiv ℝ (Function.const Position (0 : ℂ)) x (EuclideanSpace.single j (1 : ℝ)) = 0
      rw [fderiv_const]
      simp
    exact hx h0
  exact closure_minimal hsub (isClosed_tsupport g)

private theorem partialCoord_hasCompactSupport (j : Fin 4) {g : Position → ℂ}
    (hg : HasCompactSupport g) : HasCompactSupport (partialCoord j g) :=
  HasCompactSupport.of_support_subset_isCompact hg.isCompact
    ((subset_tsupport _).trans (partialCoord_tsupport_subset j))

private theorem partialCoord_add (j : Fin 4) {g₁ g₂ : Position → ℂ}
    (hg₁ : ContDiff ℝ (↑(⊤ : ℕ∞)) g₁) (hg₂ : ContDiff ℝ (↑(⊤ : ℕ∞)) g₂) :
    partialCoord j (fun x => g₁ x + g₂ x) = fun x => partialCoord j g₁ x + partialCoord j g₂ x := by
  funext x
  unfold partialCoord
  rw [fderiv_fun_add (hg₁.differentiable (by simp) x) (hg₂.differentiable (by simp) x)]
  rfl

private theorem partialCoord_sub (j : Fin 4) {g₁ g₂ : Position → ℂ}
    (hg₁ : ContDiff ℝ (↑(⊤ : ℕ∞)) g₁) (hg₂ : ContDiff ℝ (↑(⊤ : ℕ∞)) g₂) :
    partialCoord j (fun x => g₁ x - g₂ x) = fun x => partialCoord j g₁ x - partialCoord j g₂ x := by
  funext x
  unfold partialCoord
  rw [fderiv_fun_sub (hg₁.differentiable (by simp) x) (hg₂.differentiable (by simp) x)]
  rfl

private theorem partialCoord_const_mul (j : Fin 4) (c : ℂ) {g : Position → ℂ}
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    partialCoord j (fun x => c * g x) = fun x => c * partialCoord j g x := by
  funext x
  unfold partialCoord
  have hd : DifferentiableAt ℝ g x := hg.differentiable (by simp) x
  have h : fderiv ℝ (fun y => c • g y) x = c • fderiv ℝ g x := fderiv_const_smul hd c
  have happ := congrArg (fun L : Position →L[ℝ] ℂ => L (EuclideanSpace.single j (1 : ℝ))) h
  exact happ

private theorem ibp_coord (j : Fin 4) (k : Fin 4 → ℂ) {g : Position → ℂ}
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (hsupp : HasCompactSupport g) :
    (∫ x : Position, expPhase k x * partialCoord j g x) =
      -(2 * (Real.pi : ℂ) * Complex.I * k j) * ∫ x : Position, expPhase k x * g x := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : Position)
  let R' : ℝ := max R 1
  have hR'pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hR'sub : tsupport g ⊆ Metric.closedBall (0 : Position) R' :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
  let toPos : ℝ × (Fin 3 → ℝ) → Position := fun u =>
    WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) j).symm u)
  have hmp_lp : MeasurePreserving (WithLp.toLp 2 : (Fin 4 → ℝ) → Position) volume volume :=
    PiLp.volume_preserving_toLp (Fin 4)
  have hmp_ins : MeasurePreserving
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) j).symm) volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) j).symm
  have hmp : MeasurePreserving toPos volume volume := hmp_lp.comp hmp_ins
  have hemb : MeasurableEmbedding toPos :=
    (PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ)).symm.measurableEmbedding.comp
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) j).symm.measurableEmbedding
  have hline_deriv (y : Fin 3 → ℝ) (t : ℝ) :
      HasDerivAt (fun s : ℝ => toPos (s, y)) (EuclideanSpace.single j (1 : ℝ)) t := by
    have hfun : (fun s : ℝ => toPos (s, y)) =
        fun s : ℝ => toPos (0, y) + s • EuclideanSpace.single j (1 : ℝ) := by
      funext s
      ext i
      change (j.insertNth (α := fun _ : Fin 4 => ℝ) s y) i =
        (j.insertNth (α := fun _ : Fin 4 => ℝ) (0 : ℝ) y) i +
          s * (EuclideanSpace.single j (1 : ℝ) i)
      by_cases hi : i = j
      · subst hi
        simp
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
        simp [Fin.insertNth_apply_succAbove, hi]
    rw [hfun]
    exact (((hasDerivAt_id t).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add
      (toPos (0, y))).congr_deriv (one_smul ℝ _)
  have h1d (y : Fin 3 → ℝ) :
      (∫ t : ℝ, expPhase k (toPos (t, y)) * partialCoord j g (toPos (t, y))) =
        -(2 * (Real.pi : ℂ) * Complex.I * k j) *
          ∫ t : ℝ, expPhase k (toPos (t, y)) * g (toPos (t, y)) := by
    let F : ℝ → ℂ := fun t => expPhase k (toPos (t, y)) * g (toPos (t, y))
    let F' : ℝ → ℂ := fun t =>
      (2 * (Real.pi : ℂ) * Complex.I * k j) * (expPhase k (toPos (t, y)) * g (toPos (t, y))) +
        expPhase k (toPos (t, y)) * partialCoord j g (toPos (t, y))
    have hFderiv (t : ℝ) : HasDerivAt F (F' t) t := by
      have hphase : HasDerivAt (fun s : ℝ => expPhase k (toPos (s, y)))
          ((2 * (Real.pi : ℂ) * Complex.I * k j) * expPhase k (toPos (t, y))) t := by
        have hsum : HasDerivAt (fun s : ℝ => ∑ i : Fin 4, ((toPos (s, y) i : ℝ) : ℂ) * k i)
            (k j) t := by
          have h1 : (fun s : ℝ => ∑ i : Fin 4, ((toPos (s, y) i : ℝ) : ℂ) * k i) =
              fun s : ℝ => (s : ℂ) * k j +
                ∑ i ∈ Finset.univ.erase j,
                  ((j.insertNth (α := fun _ : Fin 4 => ℝ) (0 : ℝ) y i : ℝ) : ℂ) * k i := by
            funext s
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
            congr 1
            · change ((j.insertNth (α := fun _ : Fin 4 => ℝ) s y j : ℝ) : ℂ) * k j = (s : ℂ) * k j
              simp
            · refine Finset.sum_congr rfl fun i hi => ?_
              obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hi)
              change ((j.insertNth (α := fun _ : Fin 4 => ℝ) s y (j.succAbove r) : ℝ) : ℂ) *
                  k (j.succAbove r) =
                ((j.insertNth (α := fun _ : Fin 4 => ℝ) (0 : ℝ) y (j.succAbove r) : ℝ) : ℂ) *
                  k (j.succAbove r)
              simp [Fin.insertNth_apply_succAbove]
          rw [h1]
          simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
            ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (k j)).add_const _
        have hmul := hsum.const_mul (2 * (Real.pi : ℂ) * Complex.I)
        have hexp := hmul.cexp
        refine hexp.congr_deriv ?_
        unfold expPhase
        ring
      have hgderiv : HasDerivAt (fun s : ℝ => g (toPos (s, y)))
          (partialCoord j g (toPos (t, y))) t :=
        ((hg.differentiable (by simp) (toPos (t, y))).hasFDerivAt).comp_hasDerivAt t
          (hline_deriv y t)
      refine (hphase.mul hgderiv).congr_deriv ?_
      dsimp [F']
      ring
    have hout (h : Position → ℂ) (hh : tsupport h ⊆ tsupport g) {t : ℝ} (ht : R' < |t|) :
        h (toPos (t, y)) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have hball := hR'sub (hh hmem)
      rw [Metric.mem_closedBall, dist_zero_right] at hball
      have hcoord : |t| ≤ ‖toPos (t, y)‖ := by
        have h1 := PiLp.norm_apply_le (p := (2 : ENNReal)) (toPos (t, y)) j
        simpa [toPos, Real.norm_eq_abs] using h1
      linarith
    have hF_R : F (R' + 1) = 0 := by
      have hgt : R' < |R' + 1| := by rw [abs_of_pos (by linarith)]; linarith
      dsimp only [F]
      rw [hout g subset_rfl hgt, mul_zero]
    have hF_negR : F (-(R' + 1)) = 0 := by
      have hgt : R' < |-(R' + 1)| := by rw [abs_neg, abs_of_pos (by linarith)]; linarith
      dsimp only [F]
      rw [hout g subset_rfl hgt, mul_zero]
    have hF'cont : Continuous F' := by
      have htp : Continuous (fun s : ℝ => toPos (s, y)) :=
        (PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun i => by
            by_cases hi : i = j
            · subst hi; simp [Fin.insertNth_apply_same]; exact continuous_id
            · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
              simp [Fin.insertNth_apply_succAbove]; exact continuous_const)
      have hexp : Continuous (fun s : ℝ => expPhase k (toPos (s, y))) := by
        unfold expPhase
        exact Complex.continuous_exp.comp (continuous_const.mul
          (continuous_finsetSum _ fun i _ =>
            (Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ i).comp htp)).mul
              continuous_const))
      exact (continuous_const.mul (hexp.mul (hg.continuous.comp htp))).add
        (hexp.mul ((partialCoord_contDiff j hg).continuous.comp htp))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := -(R' + 1)) (b := R' + 1)
      (fun t _ => hFderiv t) (hF'cont.intervalIntegrable _ _)
    rw [hF_R, hF_negR, sub_self] at hftc
    have h_eq_iv (h : Position → ℂ) (hh : tsupport h ⊆ tsupport g) :
        (∫ t : ℝ, expPhase k (toPos (t, y)) * h (toPos (t, y))) =
          ∫ t in (-(R' + 1))..(R' + 1), expPhase k (toPos (t, y)) * h (toPos (t, y)) := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      symm
      apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      have hgt : R' < |t| := by
        rcases ht with hle | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      simp [hout h hh hgt]
    rw [h_eq_iv (partialCoord j g) (partialCoord_tsupport_subset j), h_eq_iv g subset_rfl]
    have hcont1 : Continuous (fun t : ℝ => expPhase k (toPos (t, y)) * g (toPos (t, y))) := by
      have htp : Continuous (fun s : ℝ => toPos (s, y)) :=
        (PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun i => by
            by_cases hi : i = j
            · subst hi; simp [Fin.insertNth_apply_same]; exact continuous_id
            · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
              simp [Fin.insertNth_apply_succAbove]; exact continuous_const)
      have hexp : Continuous (fun s : ℝ => expPhase k (toPos (s, y))) := by
        unfold expPhase
        exact Complex.continuous_exp.comp (continuous_const.mul
          (continuous_finsetSum _ fun i _ =>
            (Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ i).comp htp)).mul
              continuous_const))
      exact hexp.mul (hg.continuous.comp htp)
    have hcont2 : Continuous
        (fun t : ℝ => expPhase k (toPos (t, y)) * partialCoord j g (toPos (t, y))) := by
      have htp : Continuous (fun s : ℝ => toPos (s, y)) :=
        (PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun i => by
            by_cases hi : i = j
            · subst hi; simp [Fin.insertNth_apply_same]; exact continuous_id
            · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
              simp [Fin.insertNth_apply_succAbove]; exact continuous_const)
      have hexp : Continuous (fun s : ℝ => expPhase k (toPos (s, y))) := by
        unfold expPhase
        exact Complex.continuous_exp.comp (continuous_const.mul
          (continuous_finsetSum _ fun i _ =>
            (Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ i).comp htp)).mul
              continuous_const))
      exact hexp.mul ((partialCoord_contDiff j hg).continuous.comp htp)
    have hadd := intervalIntegral.integral_add (μ := volume)
      ((hcont1.const_mul (2 * (Real.pi : ℂ) * Complex.I * k j)).intervalIntegrable
        (μ := volume) (-(R' + 1)) (R' + 1))
      (hcont2.intervalIntegrable (μ := volume) (-(R' + 1)) (R' + 1))
    rw [intervalIntegral.integral_const_mul] at hadd
    have hzero : (2 * (Real.pi : ℂ) * Complex.I * k j) *
        (∫ t in (-(R' + 1))..(R' + 1), expPhase k (toPos (t, y)) * g (toPos (t, y))) +
        (∫ t in (-(R' + 1))..(R' + 1),
          expPhase k (toPos (t, y)) * partialCoord j g (toPos (t, y))) = 0 := by
      rw [← hadd]
      exact hftc
    linear_combination hzero
  have hint_pos (h : Position → ℂ) (hhc : Continuous h) (hhs : HasCompactSupport h) :
      Integrable (fun u : ℝ × (Fin 3 → ℝ) => expPhase k (toPos u) * h (toPos u)) volume := by
    have hexp_cont : Continuous (expPhase k) := by
      unfold expPhase
      exact Complex.continuous_exp.comp (continuous_const.mul
        (continuous_finsetSum _ fun i _ =>
          (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i)).mul continuous_const))
    have hint : Integrable (fun x : Position => expPhase k x * h x) volume :=
      (hexp_cont.mul hhc).integrable_of_hasCompactSupport (hhs.mul_left)
    exact (hmp.integrable_comp_emb hemb).mpr hint
  rw [← hmp.integral_comp hemb, ← hmp.integral_comp hemb]
  rw [Measure.volume_eq_prod,
    MeasureTheory.integral_prod_symm _ (hint_pos (partialCoord j g)
      (partialCoord_contDiff j hg).continuous (partialCoord_hasCompactSupport j hsupp)),
    MeasureTheory.integral_prod_symm _ (hint_pos g hg.continuous hsupp)]
  simp_rw [h1d]
  rw [MeasureTheory.integral_const_mul]

private def wedgeDiff1 (z : ℂ) (g : Position → ℂ) (x : Position) : ℂ :=
  (-Complex.sinh z) * partialCoord 0 g x + Complex.cosh z * partialCoord 1 g x

private def wedgeLap (z : ℂ) (g : Position → ℂ) (x : Position) : ℂ :=
  g x - wedgeDiff1 z (wedgeDiff1 z g) x -
    partialCoord 2 (partialCoord 2 g) x - partialCoord 3 (partialCoord 3 g) x

private theorem wedgeDiff1_contDiff (z : ℂ) {g : Position → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (wedgeDiff1 z g) :=
  (contDiff_const.mul (partialCoord_contDiff 0 hg)).add
    (contDiff_const.mul (partialCoord_contDiff 1 hg))

private theorem wedgeDiff1_tsupport_subset (z : ℂ) {g : Position → ℂ} :
    tsupport (wedgeDiff1 z g) ⊆ tsupport g := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport g)
  by_contra hnot
  have h0 : partialCoord 0 g x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hnot (partialCoord_tsupport_subset 0 h))
  have h1 : partialCoord 1 g x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hnot (partialCoord_tsupport_subset 1 h))
  exact hx (by simp [wedgeDiff1, h0, h1])

private theorem wedgeDiff1_hasCompactSupport (z : ℂ) {g : Position → ℂ}
    (hg : HasCompactSupport g) : HasCompactSupport (wedgeDiff1 z g) :=
  HasCompactSupport.of_support_subset_isCompact hg.isCompact
    ((subset_tsupport _).trans (wedgeDiff1_tsupport_subset z))

private theorem wedgeLap_contDiff (z : ℂ) {g : Position → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (wedgeLap z g) :=
  ((hg.sub (wedgeDiff1_contDiff z (wedgeDiff1_contDiff z hg))).sub
    (partialCoord_contDiff 2 (partialCoord_contDiff 2 hg))).sub
    (partialCoord_contDiff 3 (partialCoord_contDiff 3 hg))

private theorem wedgeLap_tsupport_subset (z : ℂ) {g : Position → ℂ} :
    tsupport (wedgeLap z g) ⊆ tsupport g := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport g)
  by_contra hnot
  have h0 : g x = 0 := image_eq_zero_of_notMem_tsupport hnot
  have h1 : wedgeDiff1 z (wedgeDiff1 z g) x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h =>
      hnot (wedgeDiff1_tsupport_subset z (wedgeDiff1_tsupport_subset z h))
  have h2 : partialCoord 2 (partialCoord 2 g) x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h =>
      hnot (partialCoord_tsupport_subset 2 (partialCoord_tsupport_subset 2 h))
  have h3 : partialCoord 3 (partialCoord 3 g) x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h =>
      hnot (partialCoord_tsupport_subset 3 (partialCoord_tsupport_subset 3 h))
  exact hx (by simp [wedgeLap, h0, h1, h2, h3])

private theorem wedgeLap_hasCompactSupport (z : ℂ) {g : Position → ℂ}
    (hg : HasCompactSupport g) : HasCompactSupport (wedgeLap z g) :=
  HasCompactSupport.of_support_subset_isCompact hg.isCompact
    ((subset_tsupport _).trans (wedgeLap_tsupport_subset z))

private theorem wedgeLap_iter_props (z : ℂ) (N : ℕ) {g : Position → ℂ}
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (hsupp : HasCompactSupport g) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) ((wedgeLap z)^[N] g) ∧
      HasCompactSupport ((wedgeLap z)^[N] g) ∧
      tsupport ((wedgeLap z)^[N] g) ⊆ tsupport g := by
  induction N with
  | zero => exact ⟨hg, hsupp, subset_rfl⟩
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨wedgeLap_contDiff z ih.1, wedgeLap_hasCompactSupport z ih.2.1,
      (wedgeLap_tsupport_subset z).trans ih.2.2⟩

private theorem wedgeLap_iter_contDiff (z : ℂ) (N : ℕ) {g : Position → ℂ}
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) ((wedgeLap z)^[N] g) := by
  induction N with
  | zero => exact hg
  | succ N ih => rw [Function.iterate_succ_apply']; exact wedgeLap_contDiff z ih

private theorem wedgeLap_iter_linear (z : ℂ) (N : ℕ) :
    (∀ {g₁ g₂ : Position → ℂ}, ContDiff ℝ (↑(⊤ : ℕ∞)) g₁ → ContDiff ℝ (↑(⊤ : ℕ∞)) g₂ →
      (wedgeLap z)^[N] (fun x => g₁ x + g₂ x) =
        fun x => (wedgeLap z)^[N] g₁ x + (wedgeLap z)^[N] g₂ x) ∧
    (∀ (c : ℂ) {g : Position → ℂ}, ContDiff ℝ (↑(⊤ : ℕ∞)) g →
      (wedgeLap z)^[N] (fun x => c * g x) = fun x => c * (wedgeLap z)^[N] g x) := by
  have h1_add : ∀ {g₁ g₂ : Position → ℂ}, ContDiff ℝ (↑(⊤ : ℕ∞)) g₁ → ContDiff ℝ (↑(⊤ : ℕ∞)) g₂ →
      wedgeLap z (fun x => g₁ x + g₂ x) = fun x => wedgeLap z g₁ x + wedgeLap z g₂ x := by
    intro g₁ g₂ h1 h2
    have hwd : wedgeDiff1 z (fun x => g₁ x + g₂ x) =
        fun x => wedgeDiff1 z g₁ x + wedgeDiff1 z g₂ x := by
      funext x
      simp only [wedgeDiff1, partialCoord_add _ h1 h2]
      ring
    funext x
    have h0 := partialCoord_add 0 (wedgeDiff1_contDiff z h1) (wedgeDiff1_contDiff z h2)
    have h1' := partialCoord_add 1 (wedgeDiff1_contDiff z h1) (wedgeDiff1_contDiff z h2)
    have h2p := partialCoord_add 2 h1 h2
    have h3p := partialCoord_add 3 h1 h2
    have h22 := partialCoord_add 2 (partialCoord_contDiff 2 h1) (partialCoord_contDiff 2 h2)
    have h33 := partialCoord_add 3 (partialCoord_contDiff 3 h1) (partialCoord_contDiff 3 h2)
    unfold wedgeLap
    rw [hwd, h2p, h3p]
    change (g₁ x + g₂ x) - ((-Complex.sinh z) * partialCoord 0 (fun y => wedgeDiff1 z g₁ y +
        wedgeDiff1 z g₂ y) x + Complex.cosh z * partialCoord 1 (fun y => wedgeDiff1 z g₁ y +
        wedgeDiff1 z g₂ y) x) -
      partialCoord 2 (fun y => partialCoord 2 g₁ y + partialCoord 2 g₂ y) x -
      partialCoord 3 (fun y => partialCoord 3 g₁ y + partialCoord 3 g₂ y) x = _
    rw [h0, h1', h22, h33]
    unfold wedgeDiff1
    ring
  have h1_mul : ∀ (c : ℂ) {g : Position → ℂ}, ContDiff ℝ (↑(⊤ : ℕ∞)) g →
      wedgeLap z (fun x => c * g x) = fun x => c * wedgeLap z g x := by
    intro c g hg
    have hwd : wedgeDiff1 z (fun x => c * g x) = fun x => c * wedgeDiff1 z g x := by
      funext x
      simp only [wedgeDiff1, partialCoord_const_mul _ c hg]
      ring
    funext x
    have h0 := partialCoord_const_mul 0 c (wedgeDiff1_contDiff z hg)
    have h1' := partialCoord_const_mul 1 c (wedgeDiff1_contDiff z hg)
    have h2 := partialCoord_const_mul 2 c hg
    have h3 := partialCoord_const_mul 3 c hg
    have h22 := partialCoord_const_mul 2 c (partialCoord_contDiff 2 hg)
    have h33 := partialCoord_const_mul 3 c (partialCoord_contDiff 3 hg)
    unfold wedgeLap
    rw [hwd, h2, h3]
    change c * g x - ((-Complex.sinh z) * partialCoord 0 (fun y => c * wedgeDiff1 z g y) x +
        Complex.cosh z * partialCoord 1 (fun y => c * wedgeDiff1 z g y) x) -
      partialCoord 2 (fun y => c * partialCoord 2 g y) x -
      partialCoord 3 (fun y => c * partialCoord 3 g y) x = _
    rw [h0, h1', h22, h33]
    unfold wedgeDiff1
    ring
  induction N with
  | zero => exact ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  | succ N ih =>
    constructor
    · intro g₁ g₂ h1 h2
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih.1 h1 h2]
      exact h1_add (wedgeLap_iter_contDiff z N h1) (wedgeLap_iter_contDiff z N h2)
    · intro c g hg
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.2 c hg]
      exact h1_mul c (wedgeLap_iter_contDiff z N hg)

private theorem norm_cosh_sinh_le_exp {R : ℝ} {z : ℂ} (hz : |z.re| ≤ R) :
    ‖Complex.cosh z‖ ≤ Real.exp R ∧ ‖Complex.sinh z‖ ≤ Real.exp R := by
  have h1 : Real.exp z.re ≤ Real.exp R := Real.exp_le_exp.mpr ((le_abs_self z.re).trans hz)
  have h2 : Real.exp (-z.re) ≤ Real.exp R := Real.exp_le_exp.mpr ((neg_le_abs z.re).trans hz)
  constructor
  · rw [Complex.cosh, norm_div, Complex.norm_ofNat]
    have hadd : ‖Complex.exp z + Complex.exp (-z)‖ ≤ 2 * Real.exp R := by
      calc ‖Complex.exp z + Complex.exp (-z)‖
          ≤ ‖Complex.exp z‖ + ‖Complex.exp (-z)‖ := norm_add_le _ _
        _ = Real.exp z.re + Real.exp (-z.re) := by
          rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re]
        _ ≤ 2 * Real.exp R := by linarith
    linarith
  · rw [Complex.sinh, norm_div, Complex.norm_ofNat]
    have hsub : ‖Complex.exp z - Complex.exp (-z)‖ ≤ 2 * Real.exp R := by
      calc ‖Complex.exp z - Complex.exp (-z)‖
          ≤ ‖Complex.exp z‖ + ‖Complex.exp (-z)‖ := norm_sub_le _ _
        _ = Real.exp z.re + Real.exp (-z.re) := by
          rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re]
        _ ≤ 2 * Real.exp R := by linarith
    linarith

private theorem wedgeLap_expand (z : ℂ) {g : Position → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    wedgeLap z g = fun x =>
      g x + (-(Complex.sinh z) ^ 2) * partialCoord 0 (partialCoord 0 g) x +
        (Complex.sinh z * Complex.cosh z) * partialCoord 0 (partialCoord 1 g) x +
        (Complex.sinh z * Complex.cosh z) * partialCoord 1 (partialCoord 0 g) x +
        (-(Complex.cosh z) ^ 2) * partialCoord 1 (partialCoord 1 g) x +
        (-1 : ℂ) * partialCoord 2 (partialCoord 2 g) x +
        (-1 : ℂ) * partialCoord 3 (partialCoord 3 g) x := by
  have h0 := partialCoord_contDiff 0 hg
  have h1 := partialCoord_contDiff 1 hg
  have hwd0 : partialCoord 0 (wedgeDiff1 z g) = fun x =>
      (-Complex.sinh z) * partialCoord 0 (partialCoord 0 g) x +
        Complex.cosh z * partialCoord 0 (partialCoord 1 g) x := by
    unfold wedgeDiff1
    rw [partialCoord_add 0 (contDiff_const.mul h0) (contDiff_const.mul h1),
      partialCoord_const_mul 0 _ h0, partialCoord_const_mul 0 _ h1]
  have hwd1 : partialCoord 1 (wedgeDiff1 z g) = fun x =>
      (-Complex.sinh z) * partialCoord 1 (partialCoord 0 g) x +
        Complex.cosh z * partialCoord 1 (partialCoord 1 g) x := by
    unfold wedgeDiff1
    rw [partialCoord_add 1 (contDiff_const.mul h0) (contDiff_const.mul h1),
      partialCoord_const_mul 1 _ h0, partialCoord_const_mul 1 _ h1]
  funext x
  unfold wedgeLap
  change g x - ((-Complex.sinh z) * partialCoord 0 (wedgeDiff1 z g) x +
      Complex.cosh z * partialCoord 1 (wedgeDiff1 z g) x) -
    partialCoord 2 (partialCoord 2 g) x - partialCoord 3 (partialCoord 3 g) x = _
  rw [hwd0, hwd1]
  ring

private theorem wedgeLap_iter_bound (N : ℕ) :
    ∀ {g : Position → ℂ}, ContDiff ℝ (↑(⊤ : ℕ∞)) g → HasCompactSupport g →
      ∀ {R : ℝ}, 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
        ∀ z : ℂ, |z.re| ≤ R → ∀ x : Position, ‖(wedgeLap z)^[N] g x‖ ≤ C := by
  induction N with
  | zero =>
    intro g hg hsupp R _
    obtain ⟨C, hC⟩ := hg.continuous.bounded_above_of_compact_support hsupp
    exact ⟨max C 0, le_max_right _ _, fun _ _ x => (hC x).trans (le_max_left _ _)⟩
  | succ N ih =>
    intro g hg hsupp R hR
    have h00 : ContDiff ℝ (↑(⊤ : ℕ∞)) (partialCoord 0 (partialCoord 0 g)) ∧
        HasCompactSupport (partialCoord 0 (partialCoord 0 g)) :=
      ⟨partialCoord_contDiff 0 (partialCoord_contDiff 0 hg),
        partialCoord_hasCompactSupport 0 (partialCoord_hasCompactSupport 0 hsupp)⟩
    have h01 : ContDiff ℝ (↑(⊤ : ℕ∞)) (partialCoord 0 (partialCoord 1 g)) ∧
        HasCompactSupport (partialCoord 0 (partialCoord 1 g)) :=
      ⟨partialCoord_contDiff 0 (partialCoord_contDiff 1 hg),
        partialCoord_hasCompactSupport 0 (partialCoord_hasCompactSupport 1 hsupp)⟩
    have h10 : ContDiff ℝ (↑(⊤ : ℕ∞)) (partialCoord 1 (partialCoord 0 g)) ∧
        HasCompactSupport (partialCoord 1 (partialCoord 0 g)) :=
      ⟨partialCoord_contDiff 1 (partialCoord_contDiff 0 hg),
        partialCoord_hasCompactSupport 1 (partialCoord_hasCompactSupport 0 hsupp)⟩
    have h11 : ContDiff ℝ (↑(⊤ : ℕ∞)) (partialCoord 1 (partialCoord 1 g)) ∧
        HasCompactSupport (partialCoord 1 (partialCoord 1 g)) :=
      ⟨partialCoord_contDiff 1 (partialCoord_contDiff 1 hg),
        partialCoord_hasCompactSupport 1 (partialCoord_hasCompactSupport 1 hsupp)⟩
    have h22 : ContDiff ℝ (↑(⊤ : ℕ∞)) (partialCoord 2 (partialCoord 2 g)) ∧
        HasCompactSupport (partialCoord 2 (partialCoord 2 g)) :=
      ⟨partialCoord_contDiff 2 (partialCoord_contDiff 2 hg),
        partialCoord_hasCompactSupport 2 (partialCoord_hasCompactSupport 2 hsupp)⟩
    have h33 : ContDiff ℝ (↑(⊤ : ℕ∞)) (partialCoord 3 (partialCoord 3 g)) ∧
        HasCompactSupport (partialCoord 3 (partialCoord 3 g)) :=
      ⟨partialCoord_contDiff 3 (partialCoord_contDiff 3 hg),
        partialCoord_hasCompactSupport 3 (partialCoord_hasCompactSupport 3 hsupp)⟩
    obtain ⟨C, hC0, hC⟩ := ih hg hsupp hR
    obtain ⟨C00, hC00_0, hC00⟩ := ih h00.1 h00.2 hR
    obtain ⟨C01, hC01_0, hC01⟩ := ih h01.1 h01.2 hR
    obtain ⟨C10, hC10_0, hC10⟩ := ih h10.1 h10.2 hR
    obtain ⟨C11, hC11_0, hC11⟩ := ih h11.1 h11.2 hR
    obtain ⟨C22, hC22_0, hC22⟩ := ih h22.1 h22.2 hR
    obtain ⟨C33, hC33_0, hC33⟩ := ih h33.1 h33.2 hR
    let M : ℝ := Real.exp R ^ 2
    refine ⟨C + M * C00 + M * C01 + M * C10 + M * C11 + C22 + C33, by positivity, fun z hz x => ?_⟩
    rw [Function.iterate_succ_apply, wedgeLap_expand z hg]
    have hlin := wedgeLap_iter_linear z N
    have hd00 : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y => -(Complex.sinh z) ^ 2 *
        partialCoord 0 (partialCoord 0 g) y) := contDiff_const.mul h00.1
    have hd01 : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y => (Complex.sinh z * Complex.cosh z) *
        partialCoord 0 (partialCoord 1 g) y) := contDiff_const.mul h01.1
    have hd10 : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y => (Complex.sinh z * Complex.cosh z) *
        partialCoord 1 (partialCoord 0 g) y) := contDiff_const.mul h10.1
    have hd11 : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y => -(Complex.cosh z) ^ 2 *
        partialCoord 1 (partialCoord 1 g) y) := contDiff_const.mul h11.1
    have hd22 : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y => (-1 : ℂ) *
        partialCoord 2 (partialCoord 2 g) y) := contDiff_const.mul h22.1
    have hd33 : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y => (-1 : ℂ) *
        partialCoord 3 (partialCoord 3 g) y) := contDiff_const.mul h33.1
    rw [congrFun (hlin.1 (((((hg.add hd00).add hd01).add hd10).add hd11).add hd22) hd33) x,
      congrFun (hlin.1 ((((hg.add hd00).add hd01).add hd10).add hd11) hd22) x,
      congrFun (hlin.1 (((hg.add hd00).add hd01).add hd10) hd11) x,
      congrFun (hlin.1 ((hg.add hd00).add hd01) hd10) x,
      congrFun (hlin.1 (hg.add hd00) hd01) x,
      congrFun (hlin.1 hg hd00) x,
      congrFun (hlin.2 _ h00.1) x, congrFun (hlin.2 _ h01.1) x,
      congrFun (hlin.2 _ h10.1) x, congrFun (hlin.2 _ h11.1) x,
      congrFun (hlin.2 _ h22.1) x, congrFun (hlin.2 _ h33.1) x]
    obtain ⟨hc, hs⟩ := norm_cosh_sinh_le_exp hz
    have hM1 : ‖-(Complex.sinh z) ^ 2‖ ≤ M := by
      rw [norm_neg, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hs 2
    have hM2 : ‖Complex.sinh z * Complex.cosh z‖ ≤ M := by
      rw [norm_mul]
      dsimp only [M]
      rw [sq]
      exact mul_le_mul hs hc (norm_nonneg _) (Real.exp_pos R).le
    have hM3 : ‖-(Complex.cosh z) ^ 2‖ ≤ M := by
      rw [norm_neg, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hc 2
    have hb00 : ‖-(Complex.sinh z) ^ 2 * (wedgeLap z)^[N]
        (partialCoord 0 (partialCoord 0 g)) x‖ ≤ M * C00 := by
      rw [norm_mul]
      exact mul_le_mul hM1 (hC00 z hz x) (norm_nonneg _) (by positivity)
    have hb01 : ‖Complex.sinh z * Complex.cosh z * (wedgeLap z)^[N]
        (partialCoord 0 (partialCoord 1 g)) x‖ ≤ M * C01 := by
      rw [norm_mul]
      exact mul_le_mul hM2 (hC01 z hz x) (norm_nonneg _) (by positivity)
    have hb10 : ‖Complex.sinh z * Complex.cosh z * (wedgeLap z)^[N]
        (partialCoord 1 (partialCoord 0 g)) x‖ ≤ M * C10 := by
      rw [norm_mul]
      exact mul_le_mul hM2 (hC10 z hz x) (norm_nonneg _) (by positivity)
    have hb11 : ‖-(Complex.cosh z) ^ 2 * (wedgeLap z)^[N]
        (partialCoord 1 (partialCoord 1 g)) x‖ ≤ M * C11 := by
      rw [norm_mul]
      exact mul_le_mul hM3 (hC11 z hz x) (norm_nonneg _) (by positivity)
    have hb22 : ‖(-1 : ℂ) * (wedgeLap z)^[N] (partialCoord 2 (partialCoord 2 g)) x‖ ≤ C22 := by
      simpa [norm_mul] using hC22 z hz x
    have hb33 : ‖(-1 : ℂ) * (wedgeLap z)^[N] (partialCoord 3 (partialCoord 3 g)) x‖ ≤ C33 := by
      simpa [norm_mul] using hC33 z hz x
    have htri : ∀ a₀ a₁ a₂ a₃ a₄ a₅ a₆ : ℂ,
        ‖a₀ + a₁ + a₂ + a₃ + a₄ + a₅ + a₆‖ ≤
          ‖a₀‖ + ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ + ‖a₅‖ + ‖a₆‖ := fun a₀ a₁ a₂ a₃ a₄ a₅ a₆ => by
      linarith [norm_add_le (a₀ + a₁ + a₂ + a₃ + a₄ + a₅) a₆,
        norm_add_le (a₀ + a₁ + a₂ + a₃ + a₄) a₅,
        norm_add_le (a₀ + a₁ + a₂ + a₃) a₄,
        norm_add_le (a₀ + a₁ + a₂) a₃,
        norm_add_le (a₀ + a₁) a₂,
        norm_add_le a₀ a₁]
    exact (htri _ _ _ _ _ _ _).trans (by linarith [hC z hz x])

private def wedgeTransform (m : ℝ) (hm : 0 < m) (g : Position → ℂ) (z : ℂ)
    (p : PauliJordan.Momentum) : ℂ :=
  ∫ x : Position, expPhase (complexBoostShell m hm z p) x * g x

private theorem wedgeTransform_wedgeDiff1 (m : ℝ) (hm : 0 < m) (z : ℂ)
    (p : PauliJordan.Momentum) {g : Position → ℂ}
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (hsupp : HasCompactSupport g) :
    wedgeTransform m hm (wedgeDiff1 z g) z p =
      -(2 * (Real.pi : ℂ) * Complex.I * (p 0 : ℂ)) * wedgeTransform m hm g z p := by
  let k := complexBoostShell m hm z p
  have hexp_cont : Continuous (expPhase k) := by
    unfold expPhase
    exact Complex.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun i _ =>
        (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i)).mul continuous_const))
  have hi0 : Integrable (fun x : Position => expPhase k x * partialCoord 0 g x) volume :=
    (hexp_cont.mul (partialCoord_contDiff 0 hg).continuous).integrable_of_hasCompactSupport
      (partialCoord_hasCompactSupport 0 hsupp).mul_left
  have hi1 : Integrable (fun x : Position => expPhase k x * partialCoord 1 g x) volume :=
    (hexp_cont.mul (partialCoord_contDiff 1 hg).continuous).integrable_of_hasCompactSupport
      (partialCoord_hasCompactSupport 1 hsupp).mul_left
  have hfun : (fun x : Position => expPhase k x * wedgeDiff1 z g x) =
      fun x : Position => (-Complex.sinh z) * (expPhase k x * partialCoord 0 g x) +
        Complex.cosh z * (expPhase k x * partialCoord 1 g x) := by
    funext x; unfold wedgeDiff1; ring
  unfold wedgeTransform
  change (∫ x : Position, expPhase k x * wedgeDiff1 z g x) = _
  rw [hfun, integral_add (hi0.const_mul _) (hi1.const_mul _),
    integral_const_mul, integral_const_mul,
    ibp_coord 0 k hg hsupp, ibp_coord 1 k hg hsupp]
  have hid : (-Complex.sinh z) * k 0 + Complex.cosh z * k 1 = (p 0 : ℂ) := by
    simp only [k, complexBoostShell, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (p 0 : ℂ) * Complex.cosh_sq_sub_sinh_sq z
  linear_combination -(2 * (Real.pi : ℂ) * Complex.I * ∫ x, expPhase k x * g x) * hid

private theorem wedgeTransform_wedgeLap (m : ℝ) (hm : 0 < m) (z : ℂ)
    (p : PauliJordan.Momentum) {g : Position → ℂ}
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (hsupp : HasCompactSupport g) :
    wedgeTransform m hm (wedgeLap z g) z p =
      ((1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2 : ℝ) : ℂ) * wedgeTransform m hm g z p := by
  let k := complexBoostShell m hm z p
  have hexp_cont : Continuous (expPhase k) := by
    unfold expPhase
    exact Complex.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun i _ =>
        (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i)).mul continuous_const))
  have hint (h : Position → ℂ) (hh : ContDiff ℝ (↑(⊤ : ℕ∞)) h) (hhs : HasCompactSupport h) :
      Integrable (fun x : Position => expPhase k x * h x) volume :=
    (hexp_cont.mul hh.continuous).integrable_of_hasCompactSupport hhs.mul_left
  have h1 := hint g hg hsupp
  have h2 := hint (wedgeDiff1 z (wedgeDiff1 z g))
    (wedgeDiff1_contDiff z (wedgeDiff1_contDiff z hg))
    (wedgeDiff1_hasCompactSupport z (wedgeDiff1_hasCompactSupport z hsupp))
  have h3 := hint (partialCoord 2 (partialCoord 2 g))
    (partialCoord_contDiff 2 (partialCoord_contDiff 2 hg))
    (partialCoord_hasCompactSupport 2 (partialCoord_hasCompactSupport 2 hsupp))
  have h4 := hint (partialCoord 3 (partialCoord 3 g))
    (partialCoord_contDiff 3 (partialCoord_contDiff 3 hg))
    (partialCoord_hasCompactSupport 3 (partialCoord_hasCompactSupport 3 hsupp))
  have hfun : (fun x : Position => expPhase k x * wedgeLap z g x) =
      fun x : Position => expPhase k x * g x -
        expPhase k x * wedgeDiff1 z (wedgeDiff1 z g) x -
        expPhase k x * partialCoord 2 (partialCoord 2 g) x -
        expPhase k x * partialCoord 3 (partialCoord 3 g) x := by
    funext x; unfold wedgeLap; ring
  unfold wedgeTransform
  change (∫ x : Position, expPhase k x * wedgeLap z g x) = _
  rw [hfun]
  have hs1 : (∫ x : Position, expPhase k x * g x -
      expPhase k x * wedgeDiff1 z (wedgeDiff1 z g) x -
      expPhase k x * partialCoord 2 (partialCoord 2 g) x -
      expPhase k x * partialCoord 3 (partialCoord 3 g) x) =
      (∫ x : Position, expPhase k x * g x -
        expPhase k x * wedgeDiff1 z (wedgeDiff1 z g) x -
        expPhase k x * partialCoord 2 (partialCoord 2 g) x) -
      ∫ x : Position, expPhase k x * partialCoord 3 (partialCoord 3 g) x :=
    integral_sub ((h1.sub h2).sub h3) h4
  have hs2 : (∫ x : Position, expPhase k x * g x -
      expPhase k x * wedgeDiff1 z (wedgeDiff1 z g) x -
      expPhase k x * partialCoord 2 (partialCoord 2 g) x) =
      (∫ x : Position, expPhase k x * g x -
        expPhase k x * wedgeDiff1 z (wedgeDiff1 z g) x) -
      ∫ x : Position, expPhase k x * partialCoord 2 (partialCoord 2 g) x :=
    integral_sub (h1.sub h2) h3
  have hs3 : (∫ x : Position, expPhase k x * g x -
      expPhase k x * wedgeDiff1 z (wedgeDiff1 z g) x) =
      (∫ x : Position, expPhase k x * g x) -
      ∫ x : Position, expPhase k x * wedgeDiff1 z (wedgeDiff1 z g) x :=
    integral_sub h1 h2
  rw [hs1, hs2, hs3]
  have hw2 : (∫ x, expPhase k x * wedgeDiff1 z (wedgeDiff1 z g) x) =
      (4 * (Real.pi : ℂ) ^ 2 * (p 0 : ℂ) ^ 2 * Complex.I ^ 2) *
        (∫ x, expPhase k x * g x) := by
    change wedgeTransform m hm (wedgeDiff1 z (wedgeDiff1 z g)) z p = _
    rw [wedgeTransform_wedgeDiff1 m hm z p (wedgeDiff1_contDiff z hg)
        (wedgeDiff1_hasCompactSupport z hsupp),
      wedgeTransform_wedgeDiff1 m hm z p hg hsupp]
    unfold wedgeTransform
    ring
  have hp2 : (∫ x, expPhase k x * partialCoord 2 (partialCoord 2 g) x) =
      (4 * (Real.pi : ℂ) ^ 2 * (p 1 : ℂ) ^ 2 * Complex.I ^ 2) *
        (∫ x, expPhase k x * g x) := by
    rw [ibp_coord 2 k (partialCoord_contDiff 2 hg) (partialCoord_hasCompactSupport 2 hsupp),
      ibp_coord 2 k hg hsupp]
    have hk2 : k 2 = (p 1 : ℂ) := rfl
    rw [hk2]
    ring
  have hp3 : (∫ x, expPhase k x * partialCoord 3 (partialCoord 3 g) x) =
      (4 * (Real.pi : ℂ) ^ 2 * (p 2 : ℂ) ^ 2 * Complex.I ^ 2) *
        (∫ x, expPhase k x * g x) := by
    rw [ibp_coord 3 k (partialCoord_contDiff 3 hg) (partialCoord_hasCompactSupport 3 hsupp),
      ibp_coord 3 k hg hsupp]
    have hk3 : k 3 = (p 2 : ℂ) := rfl
    rw [hk3]
    ring
  rw [hw2, hp2, hp3, Complex.I_sq]
  have hnorm : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_three]
  rw [hnorm]
  push_cast
  ring

private theorem wedgeTransform_wedgeLap_iter (m : ℝ) (hm : 0 < m) (z : ℂ)
    (p : PauliJordan.Momentum) (N : ℕ) {g : Position → ℂ}
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (hsupp : HasCompactSupport g) :
    wedgeTransform m hm ((wedgeLap z)^[N] g) z p =
      ((1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2 : ℝ) : ℂ) ^ N * wedgeTransform m hm g z p := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hprops := wedgeLap_iter_props z N hg hsupp
    rw [Function.iterate_succ_apply',
      wedgeTransform_wedgeLap m hm z p hprops.1 hprops.2.1, ih, pow_succ']
    ring

private theorem norm_wedgeTransform_le (m : ℝ) (hm : 0 < m) {g : Position → ℂ}
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (hsupp : HasCompactSupport g)
    (hW : tsupport g ⊆ WithLp.toLp 2 '' rightRindlerWedge) (N : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, |z.re| ≤ R → 0 ≤ z.im → z.im ≤ Real.pi →
      ∀ p : PauliJordan.Momentum,
        ‖wedgeTransform m hm g z p‖ ≤ C / (1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) ^ N := by
  obtain ⟨B, hB0, hB⟩ := wedgeLap_iter_bound N hg hsupp hR
  have hvol_lt : volume (tsupport g) < ⊤ := hsupp.isCompact.measure_lt_top
  refine ⟨B * (volume (tsupport g)).toReal, mul_nonneg hB0 ENNReal.toReal_nonneg,
    fun z hzR hz0 hzp p => ?_⟩
  have hpos : (0 : ℝ) < (1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) ^ N := by positivity
  rw [le_div_iff₀ hpos]
  have hid := wedgeTransform_wedgeLap_iter m hm z p N hg hsupp
  have hprops := wedgeLap_iter_props z N hg hsupp
  have hnorm_id : (1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) ^ N * ‖wedgeTransform m hm g z p‖ =
      ‖wedgeTransform m hm ((wedgeLap z)^[N] g) z p‖ := by
    rw [hid, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2)]
  rw [mul_comm, hnorm_id]
  have hsub : tsupport ((wedgeLap z)^[N] g) ⊆ tsupport g := hprops.2.2
  have hdom : ∀ x : Position,
      ‖expPhase (complexBoostShell m hm z p) x * (wedgeLap z)^[N] g x‖ ≤
        (tsupport g).indicator (fun _ => B) x := by
    intro x
    by_cases hx : x ∈ tsupport g
    · rw [indicator_of_mem hx, norm_mul]
      obtain ⟨y, hy, rfl⟩ := hW hx
      have he1 := norm_expPhase_complexBoostShell_le_one m hm hz0 hzp p (x := WithLp.toLp 2 y)
        (by simpa using hy)
      calc ‖expPhase (complexBoostShell m hm z p) (WithLp.toLp 2 y)‖ *
            ‖(wedgeLap z)^[N] g (WithLp.toLp 2 y)‖
          ≤ 1 * B := mul_le_mul he1 (hB z hzR _) (norm_nonneg _) zero_le_one
        _ = B := one_mul B
    · have h0 : (wedgeLap z)^[N] g x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hx (hsub h))
      rw [indicator_of_notMem hx, h0, mul_zero, norm_zero]
  have hint_ind : Integrable ((tsupport g).indicator (fun _ : Position => B)) volume :=
    (integrableOn_const hvol_lt.ne).integrable_indicator (isClosed_tsupport g).measurableSet
  calc ‖wedgeTransform m hm ((wedgeLap z)^[N] g) z p‖
      ≤ ∫ x : Position, ‖expPhase (complexBoostShell m hm z p) x *
          (wedgeLap z)^[N] g x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : Position, (tsupport g).indicator (fun _ => B) x := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hint_ind
          (ae_of_all _ hdom)
    _ = (volume (tsupport g)).toReal * B := by
        rw [integral_indicator (isClosed_tsupport g).measurableSet, setIntegral_const,
          Measure.real, smul_eq_mul]
    _ = B * (volume (tsupport g)).toReal := mul_comm _ _

private theorem exists_pow_integrable_massShell (m : ℝ) (hm : 0 < m) :
    ∃ N : ℕ, Integrable (fun p : PauliJordan.Momentum =>
      ((1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) ^ N)⁻¹ ^ 2) (massShellMeasure m hm) := by
  obtain ⟨k, hk⟩ := (massShellMeasure_hasTemperateGrowth m hm).exists_integrable
  refine ⟨k, (hk.const_mul ((2 : ℝ) ^ k)).mono' (by fun_prop) (ae_of_all _ fun p => ?_)⟩
  rw [Real.norm_of_nonneg (by positivity),
    Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hpi : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by
    have := Real.pi_gt_three
    nlinarith
  have h1 : 1 + ‖p‖ ≤ 2 * (1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) := by
    have hnp : 0 ≤ ‖p‖ := norm_nonneg p
    have ha : ‖p‖ ≤ 1 + ‖p‖ ^ 2 := by nlinarith [sq_nonneg (‖p‖ - 1)]
    have hb : ‖p‖ ^ 2 ≤ 4 * Real.pi ^ 2 * ‖p‖ ^ 2 := by nlinarith [sq_nonneg ‖p‖]
    have hc : 0 ≤ 4 * Real.pi ^ 2 * ‖p‖ ^ 2 := by positivity
    linarith
  have hpow : (1 + ‖p‖) ^ k ≤ 2 ^ k * (1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 k
  have hge1 : (1 : ℝ) ≤ (1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) ^ k :=
    one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  have hinv_le1 : ((1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
  have hsq_le : ((1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) ^ k)⁻¹ ^ 2 ≤
      ((1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) ^ k)⁻¹ := by
    rw [sq]
    exact mul_le_of_le_one_right (by positivity) hinv_le1
  have hinv : ((1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) ^ k)⁻¹ ≤ 2 ^ k * ((1 + ‖p‖) ^ k)⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact hsq_le.trans hinv

private theorem wedgeTransform_continuous_p (m : ℝ) (hm : 0 < m) {g : Position → ℂ}
    (hg : Continuous g) (hsupp : HasCompactSupport g) (z : ℂ) :
    Continuous (wedgeTransform m hm g z) := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : Position)
  refine continuous_iff_continuousAt.mpr fun p₀ => ?_
  have hF_meas : ∀ᶠ p in 𝓝 p₀,
      AEStronglyMeasurable (fun x : Position => expPhase (complexBoostShell m hm z p) x * g x)
        volume :=
    Eventually.of_forall fun p =>
      ((Complex.continuous_exp.comp (continuous_const.mul
        (continuous_finsetSum _ fun i _ =>
          (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i)).mul
            continuous_const))).mul hg).aestronglyMeasurable
  obtain ⟨Mg, hMg⟩ := hg.bounded_above_of_compact_support hsupp
  let Rp : ℝ := ‖p₀‖ + 1
  let Mω : ℝ := Real.sqrt (Rp ^ 2 + m ^ 2)
  let Mk : ℝ := (Real.exp |z.re| * (Mω + Rp) + Rp)
  let B : ℝ := Real.exp (2 * Real.pi * 4 * max R 0 * Mk) * max Mg 0
  have hbound : ∀ᶠ p in 𝓝 p₀, ∀ᵐ x : Position,
      ‖expPhase (complexBoostShell m hm z p) x * g x‖ ≤
        (tsupport g).indicator (fun _ => B) x := by
    filter_upwards [Metric.ball_mem_nhds p₀ zero_lt_one] with p hp
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ tsupport g
    · rw [indicator_of_mem hx, norm_mul, expPhase, Complex.norm_exp]
      have hxnorm : ‖x‖ ≤ max R 0 := by
        have h1 := hR hx
        rw [Metric.mem_closedBall, dist_zero_right] at h1
        exact h1.trans (le_max_left R 0)
      have hpnorm : ‖p‖ ≤ Rp := by
        have hd : ‖p - p₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hp
        have htri : ‖p‖ ≤ ‖p - p₀‖ + ‖p₀‖ := by simpa [sub_add_cancel] using norm_add_le (p - p₀) p₀
        dsimp [Rp]; linarith
      have hω : onShellEnergy m hm p ≤ Mω := by
        unfold onShellEnergy
        exact Real.sqrt_le_sqrt (by gcongr)
      obtain ⟨hc, hs⟩ := norm_cosh_sinh_le_exp (le_refl |z.re|)
      have hk_le (j : Fin 4) : ‖complexBoostShell m hm z p j‖ ≤ Mk := by
        have hpj (i : Fin 3) : ‖(p i : ℂ)‖ ≤ Rp := by
          rw [Complex.norm_real]
          exact (PiLp.norm_apply_le (p := (2 : ENNReal)) p i).trans hpnorm
        fin_cases j
        · refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (onShellEnergy_pos m hm p).le]
          have h1 := mul_le_mul hc hω (onShellEnergy_pos m hm p).le (Real.exp_pos _).le
          have h2 := mul_le_mul hs (hpj 0) (norm_nonneg _) (Real.exp_pos _).le
          dsimp [Mk]; linarith [norm_nonneg p₀]
        · refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (onShellEnergy_pos m hm p).le]
          have h1 := mul_le_mul hs hω (onShellEnergy_pos m hm p).le (Real.exp_pos _).le
          have h2 := mul_le_mul hc (hpj 0) (norm_nonneg _) (Real.exp_pos _).le
          dsimp [Mk]; linarith [norm_nonneg p₀]
        · exact (hpj 1).trans (by
            dsimp [Mk]
            nlinarith [Real.exp_pos |z.re|, Real.sqrt_nonneg (Rp ^ 2 + m ^ 2), norm_nonneg p₀])
        · exact (hpj 2).trans (by
            dsimp [Mk]
            nlinarith [Real.exp_pos |z.re|, Real.sqrt_nonneg (Rp ^ 2 + m ^ 2), norm_nonneg p₀])
      have hre_le : (2 * (Real.pi : ℂ) * Complex.I *
          ∑ j : Fin 4, (x j : ℂ) * complexBoostShell m hm z p j).re ≤
          2 * Real.pi * 4 * max R 0 * Mk := by
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
        have hsum : ‖∑ j : Fin 4, (x j : ℂ) * complexBoostShell m hm z p j‖ ≤
            4 * max R 0 * Mk := by
          refine (norm_sum_le _ _).trans ?_
          calc ∑ j : Fin 4, ‖(x j : ℂ) * complexBoostShell m hm z p j‖
              ≤ ∑ _j : Fin 4, max R 0 * Mk := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [norm_mul, Complex.norm_real]
                have hxj : ‖x j‖ ≤ max R 0 :=
                  (PiLp.norm_apply_le (p := (2 : ENNReal)) x j).trans hxnorm
                exact mul_le_mul hxj (hk_le j) (norm_nonneg _) (le_max_right R 0)
            _ = 4 * (max R 0 * Mk) := by simp [Finset.sum_const]
            _ = 4 * max R 0 * Mk := by ring
        calc 2 * Real.pi * ‖∑ j : Fin 4, (x j : ℂ) * complexBoostShell m hm z p j‖
            ≤ 2 * Real.pi * (4 * max R 0 * Mk) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = 2 * Real.pi * 4 * max R 0 * Mk := by ring
      exact mul_le_mul (Real.exp_le_exp.mpr hre_le) ((hMg x).trans (le_max_left _ _))
        (norm_nonneg _) (Real.exp_pos _).le
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, mul_zero, norm_zero]
  have hbi : Integrable ((tsupport g).indicator (fun _ : Position => B)) volume :=
    (integrableOn_const hsupp.isCompact.measure_lt_top.ne).integrable_indicator
      (isClosed_tsupport g).measurableSet
  have hcont_x : ∀ᵐ x : Position,
      ContinuousAt (fun p => expPhase (complexBoostShell m hm z p) x * g x) p₀ :=
    ae_of_all _ fun x => by
      have hkc (j : Fin 4) : Continuous (fun p => complexBoostShell m hm z p j) := by
        fin_cases j
        · exact (continuous_const.mul (Complex.continuous_ofReal.comp
            (onShellEnergy_contDiff m hm).continuous)).add
            (continuous_const.mul (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 0)))
        · exact (continuous_const.mul (Complex.continuous_ofReal.comp
            (onShellEnergy_contDiff m hm).continuous)).add
            (continuous_const.mul (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 0)))
        · exact Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 1)
        · exact Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 2)
      exact ((Complex.continuous_exp.comp (continuous_const.mul
        (continuous_finsetSum _ fun j _ => continuous_const.mul (hkc j)))).mul
        continuous_const).continuousAt
  exact continuousAt_of_dominated hF_meas hbound hbi hcont_x

private def wedgeTransformDeriv (m : ℝ) (hm : 0 < m) (g : Position → ℂ) (z : ℂ)
    (p : PauliJordan.Momentum) : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I *
    ((Complex.sinh z * (onShellEnergy m hm p : ℂ) + Complex.cosh z * (p 0 : ℂ)) *
      wedgeTransform m hm (fun x => (x 0 : ℂ) * g x) z p +
    (Complex.cosh z * (onShellEnergy m hm p : ℂ) + Complex.sinh z * (p 0 : ℂ)) *
      wedgeTransform m hm (fun x => (x 1 : ℂ) * g x) z p)

private def wedgeTransformDerivKernel (m : ℝ) (hm : 0 < m) (p : PauliJordan.Momentum)
    (z : ℂ) (x : Position) : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I *
    ((x 0 : ℂ) * (Complex.sinh z * (onShellEnergy m hm p : ℂ) + Complex.cosh z * (p 0 : ℂ)) +
     (x 1 : ℂ) * (Complex.cosh z * (onShellEnergy m hm p : ℂ) + Complex.sinh z * (p 0 : ℂ)))

private def derivBoundConst (m : ℝ) (hm : 0 < m) (p : PauliJordan.Momentum)
    (z₀ : ℂ) (R Mg : ℝ) : ℝ :=
  let Rz : ℝ := |z₀.re| + 1
  let M0 : ℝ := Real.exp Rz * (onShellEnergy m hm p + |p 0|) + ‖p‖
  2 * Real.pi * (2 * max R 0 * M0) * Real.exp (2 * Real.pi * 4 * max R 0 * M0) * max Mg 0

private theorem hasDerivAt_wedgeTransform_bound (m : ℝ) (hm : 0 < m) {g : Position → ℂ}
    (p : PauliJordan.Momentum) (z₀ : ℂ) {R Mg : ℝ}
    (hR : tsupport g ⊆ Metric.closedBall (0 : Position) R)
    (hMg : ∀ x : Position, ‖g x‖ ≤ Mg) :
    ∀ x : Position, ∀ w ∈ Metric.ball z₀ 1,
      ‖wedgeTransformDerivKernel m hm p w x * (expPhase (complexBoostShell m hm w p) x * g x)‖ ≤
        (tsupport g).indicator (fun _ => derivBoundConst m hm p z₀ R Mg) x := by
  intro x w hw
  let Rz : ℝ := |z₀.re| + 1
  let M0 : ℝ := Real.exp Rz * (onShellEnergy m hm p + |p 0|) + ‖p‖
  have hω_nn : 0 ≤ onShellEnergy m hm p := (onShellEnergy_pos m hm p).le
  have hM0_nn : 0 ≤ M0 :=
    add_nonneg (mul_nonneg (Real.exp_pos Rz).le (add_nonneg hω_nn (abs_nonneg _))) (norm_nonneg p)
  by_cases hx : x ∈ tsupport g
  · rw [indicator_of_mem hx, derivBoundConst]
    have hxnorm : ‖x‖ ≤ max R 0 := by
      have h1 := hR hx
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      exact h1.trans (le_max_left R 0)
    have hwre : |w.re| ≤ Rz := by
      have hd : ‖w - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hre : |w.re - z₀.re| ≤ ‖w - z₀‖ := by
        simpa only [Complex.sub_re] using Complex.abs_re_le_norm (w - z₀)
      have htri : |w.re| ≤ |w.re - z₀.re| + |z₀.re| := by
        simpa [sub_add_cancel] using abs_add_le (w.re - z₀.re) z₀.re
      dsimp [Rz]; linarith
    obtain ⟨hc, hs⟩ := norm_cosh_sinh_le_exp hwre
    have hcomb1 : ‖Complex.sinh w * (onShellEnergy m hm p : ℂ) +
        Complex.cosh w * (p 0 : ℂ)‖ ≤ M0 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hω_nn, Real.norm_eq_abs]
      have h1 := mul_le_mul_of_nonneg_right hs hω_nn
      have h2 := mul_le_mul_of_nonneg_right hc (abs_nonneg (p 0))
      dsimp [M0]; linarith [norm_nonneg p]
    have hcomb2 : ‖Complex.cosh w * (onShellEnergy m hm p : ℂ) +
        Complex.sinh w * (p 0 : ℂ)‖ ≤ M0 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hω_nn, Real.norm_eq_abs]
      have h1 := mul_le_mul_of_nonneg_right hc hω_nn
      have h2 := mul_le_mul_of_nonneg_right hs (abs_nonneg (p 0))
      dsimp [M0]; linarith [norm_nonneg p]
    have hxj (j : Fin 4) : ‖(x j : ℂ)‖ ≤ max R 0 := by
      rw [Complex.norm_real]
      exact (PiLp.norm_apply_le (p := (2 : ENNReal)) x j).trans hxnorm
    have hk'_le : ‖wedgeTransformDerivKernel m hm p w x‖ ≤ 2 * Real.pi * (2 * max R 0 * M0) := by
      unfold wedgeTransformDerivKernel
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have ha := mul_le_mul (hxj 0) hcomb1 (norm_nonneg _) (le_max_right R 0)
      have hb := mul_le_mul (hxj 1) hcomb2 (norm_nonneg _) (le_max_right R 0)
      linarith
    have hpos_m : 0 ≤ Real.exp Rz * (onShellEnergy m hm p + |p 0|) :=
      mul_nonneg (Real.exp_pos Rz).le (add_nonneg hω_nn (abs_nonneg _))
    have hk_le (j : Fin 4) : ‖complexBoostShell m hm w p j‖ ≤ M0 := by
      fin_cases j
      · exact hcomb2
      · exact hcomb1
      · rw [complexBoostShell]; change ‖(p 1 : ℂ)‖ ≤ M0
        rw [Complex.norm_real]
        exact (PiLp.norm_apply_le (p := (2 : ENNReal)) p 1).trans (by dsimp [M0]; linarith)
      · rw [complexBoostShell]; change ‖(p 2 : ℂ)‖ ≤ M0
        rw [Complex.norm_real]
        exact (PiLp.norm_apply_le (p := (2 : ENNReal)) p 2).trans (by dsimp [M0]; linarith)
    have hexp_le : ‖expPhase (complexBoostShell m hm w p) x‖ ≤
        Real.exp (2 * Real.pi * 4 * max R 0 * M0) := by
      rw [expPhase, Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have hsum : ‖∑ j : Fin 4, (x j : ℂ) * complexBoostShell m hm w p j‖ ≤ 4 * max R 0 * M0 := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j : Fin 4, ‖(x j : ℂ) * complexBoostShell m hm w p j‖
            ≤ ∑ _j : Fin 4, max R 0 * M0 := Finset.sum_le_sum fun j _ => by
              rw [norm_mul]
              exact mul_le_mul (hxj j) (hk_le j) (norm_nonneg _) (le_max_right R 0)
          _ = 4 * max R 0 * M0 := by simp [Finset.sum_const]; ring
      calc 2 * Real.pi * ‖∑ j : Fin 4, (x j : ℂ) * complexBoostShell m hm w p j‖
          ≤ 2 * Real.pi * (4 * max R 0 * M0) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 2 * Real.pi * 4 * max R 0 * M0 := by ring
    have hmul_eq : ‖wedgeTransformDerivKernel m hm p w x *
          (expPhase (complexBoostShell m hm w p) x * g x)‖ =
        (‖wedgeTransformDerivKernel m hm p w x‖ * ‖expPhase (complexBoostShell m hm w p) x‖) *
          ‖g x‖ := by
      rw [norm_mul, norm_mul, mul_assoc]
    rw [hmul_eq]
    have hprod1 : ‖wedgeTransformDerivKernel m hm p w x‖ *
          ‖expPhase (complexBoostShell m hm w p) x‖ ≤
        2 * Real.pi * (2 * max R 0 * M0) * Real.exp (2 * Real.pi * 4 * max R 0 * M0) :=
      mul_le_mul hk'_le hexp_le (norm_nonneg _) (by positivity)
    exact mul_le_mul hprod1 ((hMg x).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
  · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx,
      mul_zero, mul_zero, norm_zero]

private theorem hasDerivAt_wedgeTransform_pt (m : ℝ) (hm : 0 < m) {g : Position → ℂ}
    (p : PauliJordan.Momentum) (x : Position) (z : ℂ) :
    HasDerivAt (fun w => expPhase (complexBoostShell m hm w p) x * g x)
      (wedgeTransformDerivKernel m hm p z x *
        (expPhase (complexBoostShell m hm z p) x * g x)) z := by
  have h0 : HasDerivAt (fun w => complexBoostShell m hm w p 0)
      (Complex.sinh z * (onShellEnergy m hm p : ℂ) + Complex.cosh z * (p 0 : ℂ)) z :=
    ((Complex.hasDerivAt_cosh z).mul_const _).add ((Complex.hasDerivAt_sinh z).mul_const _)
  have h1 : HasDerivAt (fun w => complexBoostShell m hm w p 1)
      (Complex.cosh z * (onShellEnergy m hm p : ℂ) + Complex.sinh z * (p 0 : ℂ)) z :=
    ((Complex.hasDerivAt_sinh z).mul_const _).add ((Complex.hasDerivAt_cosh z).mul_const _)
  have hsum : HasDerivAt (fun w => ∑ j : Fin 4, (x j : ℂ) * complexBoostShell m hm w p j)
      ((x 0 : ℂ) * (Complex.sinh z * (onShellEnergy m hm p : ℂ) + Complex.cosh z * (p 0 : ℂ)) +
       (x 1 : ℂ) * (Complex.cosh z * (onShellEnergy m hm p : ℂ) + Complex.sinh z * (p 0 : ℂ)))
      z := by
    simp only [Fin.sum_univ_four]
    have h2 := ((h0.const_mul (x 0 : ℂ)).add (h1.const_mul (x 1 : ℂ))).add
      (hasDerivAt_const z ((x 2 : ℂ) * (p 1 : ℂ)))
    have h3 := h2.add (hasDerivAt_const z ((x 3 : ℂ) * (p 2 : ℂ)))
    refine h3.congr_deriv ?_
    ring
  have hexp := (hsum.const_mul (2 * (Real.pi : ℂ) * Complex.I)).cexp
  refine (hexp.mul_const (g x)).congr_deriv ?_
  unfold wedgeTransformDerivKernel expPhase
  ring

private theorem wedgeTransform_deriv_integral_eq (m : ℝ) (hm : 0 < m) {g : Position → ℂ}
    (hg : Continuous g) (hsupp : HasCompactSupport g) (p : PauliJordan.Momentum) (z₀ : ℂ) :
    (∫ x : Position, wedgeTransformDerivKernel m hm p z₀ x *
      (expPhase (complexBoostShell m hm z₀ p) x * g x)) =
      wedgeTransformDeriv m hm g z₀ p := by
  have hexp_cont : Continuous (expPhase (complexBoostShell m hm z₀ p)) := by
    unfold expPhase
    exact Complex.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun i _ =>
        (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i)).mul continuous_const))
  have h0i : Integrable (fun x : Position =>
      expPhase (complexBoostShell m hm z₀ p) x * ((x 0 : ℂ) * g x)) volume :=
    (hexp_cont.mul ((Complex.continuous_ofReal.comp
      (PiLp.continuous_apply 2 _ 0)).mul hg)).integrable_of_hasCompactSupport
      (hsupp.mul_left.mul_left)
  have h1i : Integrable (fun x : Position =>
      expPhase (complexBoostShell m hm z₀ p) x * ((x 1 : ℂ) * g x)) volume :=
    (hexp_cont.mul ((Complex.continuous_ofReal.comp
      (PiLp.continuous_apply 2 _ 1)).mul hg)).integrable_of_hasCompactSupport
      (hsupp.mul_left.mul_left)
  have heq : (fun x : Position => wedgeTransformDerivKernel m hm p z₀ x *
        (expPhase (complexBoostShell m hm z₀ p) x * g x)) =
      fun x : Position =>
        (2 * (Real.pi : ℂ) * Complex.I *
          (Complex.sinh z₀ * (onShellEnergy m hm p : ℂ) + Complex.cosh z₀ * (p 0 : ℂ))) *
          (expPhase (complexBoostShell m hm z₀ p) x * ((x 0 : ℂ) * g x)) +
        (2 * (Real.pi : ℂ) * Complex.I *
          (Complex.cosh z₀ * (onShellEnergy m hm p : ℂ) + Complex.sinh z₀ * (p 0 : ℂ))) *
          (expPhase (complexBoostShell m hm z₀ p) x * ((x 1 : ℂ) * g x)) := by
    funext x; unfold wedgeTransformDerivKernel; ring
  rw [heq, integral_add (h0i.const_mul _) (h1i.const_mul _),
    integral_const_mul, integral_const_mul]
  unfold wedgeTransformDeriv wedgeTransform
  ring

private theorem hasDerivAt_wedgeTransform (m : ℝ) (hm : 0 < m) {g : Position → ℂ}
    (hg : Continuous g) (hsupp : HasCompactSupport g) (p : PauliJordan.Momentum) (z₀ : ℂ) :
    HasDerivAt (fun z => wedgeTransform m hm g z p) (wedgeTransformDeriv m hm g z₀ p) z₀ := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : Position)
  obtain ⟨Mg, hMg⟩ := hg.bounded_above_of_compact_support hsupp
  have hball : Metric.ball z₀ 1 ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ zero_lt_one
  have hexp_cont (w : ℂ) : Continuous (expPhase (complexBoostShell m hm w p)) := by
    unfold expPhase
    exact Complex.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun i _ =>
        (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i)).mul continuous_const))
  have hmeas : ∀ᶠ w in 𝓝 z₀,
      AEStronglyMeasurable (fun x => expPhase (complexBoostShell m hm w p) x * g x) volume :=
    Eventually.of_forall fun w => ((hexp_cont w).mul hg).aestronglyMeasurable
  have hint0 : Integrable (fun x => expPhase (complexBoostShell m hm z₀ p) x * g x) volume :=
    ((hexp_cont z₀).mul hg).integrable_of_hasCompactSupport hsupp.mul_left
  have hdm : AEStronglyMeasurable
      (fun x => wedgeTransformDerivKernel m hm p z₀ x *
        (expPhase (complexBoostShell m hm z₀ p) x * g x)) volume := by
    have hk'c : Continuous (wedgeTransformDerivKernel m hm p z₀) := by
      unfold wedgeTransformDerivKernel
      exact continuous_const.mul
        (((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 0)).mul continuous_const).add
          ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 1)).mul continuous_const))
    exact (hk'c.mul ((hexp_cont z₀).mul hg)).aestronglyMeasurable
  have hbound : ∀ᵐ x : Position, ∀ w ∈ Metric.ball z₀ 1,
      ‖wedgeTransformDerivKernel m hm p w x * (expPhase (complexBoostShell m hm w p) x * g x)‖ ≤
        (tsupport g).indicator (fun _ => derivBoundConst m hm p z₀ R Mg) x :=
    ae_of_all _ (hasDerivAt_wedgeTransform_bound m hm p z₀ hR hMg)
  have hbi : Integrable
      ((tsupport g).indicator (fun _ : Position => derivBoundConst m hm p z₀ R Mg)) volume :=
    (integrableOn_const hsupp.isCompact.measure_lt_top.ne).integrable_indicator
      (isClosed_tsupport g).measurableSet
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w x => expPhase (complexBoostShell m hm w p) x * g x)
    (F' := fun w x => wedgeTransformDerivKernel m hm p w x *
      (expPhase (complexBoostShell m hm w p) x * g x))
    (bound := (tsupport g).indicator (fun _ => derivBoundConst m hm p z₀ R Mg))
    hball hmeas hint0 hdm hbound hbi
    (ae_of_all _ fun x w _ => hasDerivAt_wedgeTransform_pt m hm p x w)).2
  exact hd.congr_deriv (wedgeTransform_deriv_integral_eq m hm hg hsupp p z₀)

private theorem wedgeTransform_memLp (m : ℝ) (hm : 0 < m) {g : Position → ℂ}
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (hsupp : HasCompactSupport g)
    (hW : tsupport g ⊆ WithLp.toLp 2 '' rightRindlerWedge) {z : ℂ}
    (hz0 : 0 ≤ z.im) (hzp : z.im ≤ Real.pi) :
    MemLp (wedgeTransform m hm g z) 2 (massShellMeasure m hm) := by
  obtain ⟨N, hN⟩ := exists_pow_integrable_massShell m hm
  obtain ⟨C, hC0, hC⟩ := norm_wedgeTransform_le m hm hg hsupp hW N (abs_nonneg z.re)
  rw [memLp_two_iff_integrable_sq_norm
    (wedgeTransform_continuous_p m hm hg.continuous hsupp z).aestronglyMeasurable]
  refine (hN.const_mul (C ^ 2)).mono'
    ((wedgeTransform_continuous_p m hm hg.continuous hsupp z).norm.pow 2).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 := hC z (le_refl _) hz0 hzp p
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  simpa only [div_eq_mul_inv, mul_pow] using h2

private theorem wedgeTransformDeriv_memLp (m : ℝ) (hm : 0 < m) {g : Position → ℂ}
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (hsupp : HasCompactSupport g)
    (hW : tsupport g ⊆ WithLp.toLp 2 '' rightRindlerWedge) {R : ℝ} (hR : 0 ≤ R) :
    ∃ (N : ℕ) (D : ℝ), 0 ≤ D ∧
      Integrable (fun p : PauliJordan.Momentum =>
        ((1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) ^ N)⁻¹ ^ 2) (massShellMeasure m hm) ∧
      ∀ z : ℂ, |z.re| ≤ R → 0 ≤ z.im → z.im ≤ Real.pi → ∀ p : PauliJordan.Momentum,
        ‖wedgeTransformDeriv m hm g z p‖ ≤ D / (1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) ^ N := by
  obtain ⟨N, hN⟩ := exists_pow_integrable_massShell m hm
  have hcoord (j : Fin 4) : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : Position => (x j : ℂ) * g x) ∧
      HasCompactSupport (fun x : Position => (x j : ℂ) * g x) ∧
      tsupport (fun x : Position => (x j : ℂ) * g x) ⊆ WithLp.toLp 2 '' rightRindlerWedge := by
    refine ⟨?_, hsupp.mul_left, ?_⟩
    · change ContDiff ℝ (↑(⊤ : ℕ∞))
        (fun x : Position =>
          (Complex.ofRealCLM ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) j) x)) * g x)
      exact (Complex.ofRealCLM.contDiff.comp
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) j).contDiff).mul hg
    · exact (tsupport_mul_subset_right (f := fun x : Position => (x j : ℂ)) (g := g)).trans hW
  obtain ⟨C0, hC0_0, hC0⟩ := norm_wedgeTransform_le m hm (hcoord 0).1 (hcoord 0).2.1 (hcoord 0).2.2
    (N + 1) hR
  obtain ⟨C1, hC1_0, hC1⟩ := norm_wedgeTransform_le m hm (hcoord 1).1 (hcoord 1).2.1 (hcoord 1).2.2
    (N + 1) hR
  let K : ℝ := 2 * Real.pi * (Real.exp R * (m + 2) * (C0 + C1))
  refine ⟨N, K, by positivity, hN, fun z hzR hz0 hzp p => ?_⟩
  obtain ⟨hc, hs⟩ := norm_cosh_sinh_le_exp hzR
  have hω : onShellEnergy m hm p ≤ m + ‖p‖ := by
    rw [onShellEnergy]
    have hsq : ‖p‖ ^ 2 + m ^ 2 ≤ (m + ‖p‖) ^ 2 := by nlinarith [hm.le, norm_nonneg p]
    have hnn : 0 ≤ m + ‖p‖ := by linarith [hm.le, norm_nonneg p]
    calc Real.sqrt (‖p‖ ^ 2 + m ^ 2) ≤ Real.sqrt ((m + ‖p‖) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = m + ‖p‖ := Real.sqrt_sq hnn
  have hp0 : |p 0| ≤ ‖p‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p := (2 : ENNReal)) p 0
  have hlin_le : m + 2 * ‖p‖ ≤ (m + 2) * (1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) := by
    have hpi : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by have := Real.pi_gt_three; nlinarith
    have hnp : 0 ≤ ‖p‖ := norm_nonneg p
    have h1 : ‖p‖ ≤ 1 + ‖p‖ ^ 2 := by nlinarith [sq_nonneg (‖p‖ - 1)]
    have h2 : 1 + ‖p‖ ^ 2 ≤ 1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2 := by nlinarith [sq_nonneg ‖p‖]
    nlinarith [hm.le]
  have hcoef1 : ‖Complex.sinh z * (onShellEnergy m hm p : ℂ) + Complex.cosh z * (p 0 : ℂ)‖ ≤
      Real.exp R * (m + 2 * ‖p‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (onShellEnergy_pos m hm p).le, Real.norm_eq_abs]
    have ha := mul_le_mul hs hω (onShellEnergy_pos m hm p).le (Real.exp_pos R).le
    have hb := mul_le_mul hc hp0 (abs_nonneg _) (Real.exp_pos R).le
    linarith
  have hcoef2 : ‖Complex.cosh z * (onShellEnergy m hm p : ℂ) + Complex.sinh z * (p 0 : ℂ)‖ ≤
      Real.exp R * (m + 2 * ‖p‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (onShellEnergy_pos m hm p).le, Real.norm_eq_abs]
    have ha := mul_le_mul hc hω (onShellEnergy_pos m hm p).le (Real.exp_pos R).le
    have hb := mul_le_mul hs hp0 (abs_nonneg _) (Real.exp_pos R).le
    linarith
  have hden : (0 : ℝ) < 1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2 := by positivity
  have hdenN : (0 : ℝ) < (1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) ^ N := by positivity
  unfold wedgeTransformDeriv
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  rw [norm_mul, norm_mul]
  have ht0 := mul_le_mul hcoef1 (hC0 z hzR hz0 hzp p) (norm_nonneg _) (by positivity)
  have ht1 := mul_le_mul hcoef2 (hC1 z hzR hz0 hzp p) (norm_nonneg _) (by positivity)
  have hcomb : Real.exp R * (m + 2 * ‖p‖) * (C0 / (1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) ^ (N + 1)) +
      Real.exp R * (m + 2 * ‖p‖) * (C1 / (1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) ^ (N + 1)) ≤
      Real.exp R * (m + 2) * (C0 + C1) / (1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) ^ N := by
    rw [pow_succ, ← mul_add, ← add_div, mul_div_assoc', div_le_div_iff₀ (mul_pos hdenN hden) hdenN]
    have hmul := mul_le_mul_of_nonneg_left hlin_le (Real.exp_pos R).le
    have hmul2 := mul_le_mul_of_nonneg_right hmul (add_nonneg hC0_0 hC1_0)
    have hmul3 := mul_le_mul_of_nonneg_right hmul2 hdenN.le
    linarith
  calc 2 * Real.pi * (‖Complex.sinh z * (onShellEnergy m hm p : ℂ) +
          Complex.cosh z * (p 0 : ℂ)‖ *
        ‖wedgeTransform m hm (fun x => (x 0 : ℂ) * g x) z p‖ +
        ‖Complex.cosh z * (onShellEnergy m hm p : ℂ) + Complex.sinh z * (p 0 : ℂ)‖ *
        ‖wedgeTransform m hm (fun x => (x 1 : ℂ) * g x) z p‖)
      ≤ 2 * Real.pi * (Real.exp R * (m + 2) * (C0 + C1) /
          (1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) ^ N) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = K / (1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) ^ N := by dsimp [K]; ring

local instance (m : ℝ) (hm : 0 < m) :
    CoeFun (OneParticleSpace m hm) (fun _ => PauliJordan.Momentum → ℂ) := Lp.instCoeFun

def oneParticleWedgeStrip (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (hsupp : HasCompactSupport (f : Position → ℝ))
    (hW : tsupport (f : Position → ℝ) ⊆ WithLp.toLp 2 '' rightRindlerWedge)
    (z : ℂ) : OneParticleSpace m hm :=
  if hz : 0 ≤ z.im ∧ z.im ≤ Real.pi then
    (wedgeTransform_memLp m hm (toComplexSchwartz f).smooth'
      (hsupp.comp_left Complex.ofReal_zero)
      ((tsupport_comp_subset Complex.ofReal_zero _).trans hW) hz.1 hz.2).toLp _
  else 0

private theorem oneParticleWedgeStrip_of_mem (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (hsupp : HasCompactSupport (f : Position → ℝ))
    (hW : tsupport (f : Position → ℝ) ⊆ WithLp.toLp 2 '' rightRindlerWedge)
    {z : ℂ} (hz : 0 ≤ z.im ∧ z.im ≤ Real.pi) :
    oneParticleWedgeStrip m hm f hsupp hW z =
      (wedgeTransform_memLp m hm (toComplexSchwartz f).smooth'
        (hsupp.comp_left Complex.ofReal_zero)
        ((tsupport_comp_subset Complex.ofReal_zero _).trans hW) hz.1 hz.2).toLp _ := by
  unfold oneParticleWedgeStrip
  exact dite_eq_left hz

theorem oneParticleWedgeStrip_real (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (hsupp : HasCompactSupport (f : Position → ℝ))
    (hW : tsupport (f : Position → ℝ) ⊆ WithLp.toLp 2 '' rightRindlerWedge) (σ : ℝ) :
    oneParticleWedgeStrip m hm f hsupp hW (σ : ℂ) =
      poincareOneParticle m hm (0, xBoost σ) (massShellRestriction m hm f) := by
  have hz : 0 ≤ (σ : ℂ).im ∧ (σ : ℂ).im ≤ Real.pi := by simp [Real.pi_pos.le]
  rw [oneParticleWedgeStrip_of_mem m hm f hsupp hW hz]
  have hpoinc : poincareOneParticle m hm (0, xBoost σ) (massShellRestriction m hm f) =
      lorentzPullback m hm (sl2c_to_lorentz (xBoost σ)) (massShellRestriction m hm f) := by
    unfold poincareOneParticle
    simp [oneParticleTranslation_zero]
  rw [hpoinc]
  let φ := lorentzShellMap m (sl2c_to_lorentz (xBoost σ))
  have hφ := lorentzShellMap_measurePreserving m hm (sl2c_to_lorentz (xBoost σ))
  apply Lp.ext
  have hL := (wedgeTransform_memLp m hm (toComplexSchwartz f).smooth'
    (hsupp.comp_left Complex.ofReal_zero)
    ((tsupport_comp_subset Complex.ofReal_zero _).trans hW) hz.1 hz.2).coeFn_toLp
  have hR1 := Lp.coeFn_compMeasurePreserving
    (massShellRestriction m hm f : Lp ℂ 2 (massShellMeasure m hm)) hφ
  have hR2 := hφ.quasiMeasurePreserving.ae_eq_comp
    (massShellRestrictionFn_memLp m hm f).coeFn_toLp
  filter_upwards [hL, hR1, hR2] with p hpL hpR1 hpR2
  change _ = ((Lp.compMeasurePreserving φ hφ)
    (massShellRestriction m hm f) : Lp ℂ 2 (massShellMeasure m hm)) p
  rw [hpL, hpR1]
  change _ = (((massShellRestrictionFn_memLp m hm f).toLp (massShellRestrictionFn m hm f) :
    Lp ℂ 2 (massShellMeasure m hm)) ∘ φ) p
  rw [hpR2]
  dsimp only [Function.comp_apply]
  unfold wedgeTransform massShellRestrictionFn
  have hFourier := congrFun (SchwartzMap.fourierInv_coe (toComplexSchwartz f))
    (massShellEmbed m hm (φ p))
  rw [hFourier, Real.fourierInv_eq']
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [smul_eq_mul, expPhase, complexBoostShell_real]
  congr 2
  have hinner : @inner ℝ Position _ x (massShellEmbed m hm (φ p)) =
      ∑ j : Fin 4, x j * WithLp.ofLp (massShellEmbed m hm (φ p)) j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  rw [hinner]
  push_cast
  ring

theorem oneParticleWedgeStrip_pi (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (hsupp : HasCompactSupport (f : Position → ℝ))
    (hW : tsupport (f : Position → ℝ) ⊆ WithLp.toLp 2 '' rightRindlerWedge) :
    oneParticleWedgeStrip m hm f hsupp hW ((Real.pi : ℂ) * Complex.I) =
      (wedgeOneParticleConj m hm).toFun (massShellRestriction m hm f) := by
  have hz : 0 ≤ ((Real.pi : ℂ) * Complex.I).im ∧
      ((Real.pi : ℂ) * Complex.I).im ≤ Real.pi := by simp [Real.pi_pos.le]
  rw [oneParticleWedgeStrip_of_mem m hm f hsupp hW hz]
  let φ := lorentzShellMap m (sl2c_to_lorentz xRotPi)
  have hφ := lorentzShellMap_measurePreserving m hm (sl2c_to_lorentz xRotPi)
  apply Lp.ext
  have hL := (wedgeTransform_memLp m hm (toComplexSchwartz f).smooth'
    (hsupp.comp_left Complex.ofReal_zero)
    ((tsupport_comp_subset Complex.ofReal_zero _).trans hW) hz.1 hz.2).coeFn_toLp
  have hC := MassShellConjugation.conjugate_coeFn m hm
    (lorentzPullback m hm (sl2c_to_lorentz xRotPi) (massShellRestriction m hm f))
  have hR1 := Lp.coeFn_compMeasurePreserving
    (massShellRestriction m hm f : Lp ℂ 2 (massShellMeasure m hm)) hφ
  have hR2 := hφ.quasiMeasurePreserving.ae_eq_comp
    (massShellRestrictionFn_memLp m hm f).coeFn_toLp
  filter_upwards [hL, hC, hR1, hR2] with p hpL hpC hpR1 hpR2
  have hwc : (wedgeOneParticleConj m hm).toFun (massShellRestriction m hm f) =
      MassShellConjugation.conjugate m hm
        (lorentzPullback m hm (sl2c_to_lorentz xRotPi) (massShellRestriction m hm f)) := by
    change MassShellConjugation.conjugate m hm
      (poincareOneParticle m hm (0, xRotPi) (massShellRestriction m hm f)) = _
    unfold poincareOneParticle
    simp [oneParticleTranslation_zero]
  rw [hwc]
  change _ = (MassShellConjugation.conjugate m hm
    (lorentzPullback m hm (sl2c_to_lorentz xRotPi)
      (massShellRestriction m hm f)) : Lp ℂ 2 (massShellMeasure m hm)) p
  rw [hpL, hpC]
  change _ = (starRingEnd ℂ) (((Lp.compMeasurePreserving φ hφ)
    (massShellRestriction m hm f) : Lp ℂ 2 (massShellMeasure m hm)) p)
  rw [hpR1]
  change _ = (starRingEnd ℂ) ((((massShellRestrictionFn_memLp m hm f).toLp
    (massShellRestrictionFn m hm f) : Lp ℂ 2 (massShellMeasure m hm)) ∘ φ) p)
  rw [hpR2]
  dsimp only [Function.comp_apply]
  unfold wedgeTransform massShellRestrictionFn
  have hFourier := congrFun (SchwartzMap.fourierInv_coe (toComplexSchwartz f))
    (massShellEmbed m hm (φ p))
  rw [hFourier, Real.fourierInv_eq', ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [smul_eq_mul, map_mul, ← Complex.exp_conj]
  change expPhase (complexBoostShell m hm ((Real.pi : ℂ) * Complex.I) p) x * (f x : ℂ) =
    Complex.exp _ * conj (f x : ℂ)
  rw [Complex.conj_ofReal]
  congr 1
  rw [expPhase, complexBoostShell_pi]
  congr 1
  have hφe : massShellEmbed m hm (φ p) =
      WithLp.toLp 2 ![onShellEnergy m hm p, p 0, -p 1, -p 2] := by
    rw [embed_lorentzShellMap]
    ext i
    rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, sl2c_to_lorentz_xRotPi_val]
    fin_cases i <;>
      simp [massShellEmbed, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hinner : @inner ℝ Position _ x (massShellEmbed m hm (φ p)) =
      x 0 * onShellEnergy m hm p + x 1 * p 0 - x 2 * p 1 - x 3 * p 2 := by
    rw [hφe, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_four]
    ring
  rw [hinner]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  push_cast
  ring

theorem continuousOn_oneParticleWedgeStrip (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (hsupp : HasCompactSupport (f : Position → ℝ))
    (hW : tsupport (f : Position → ℝ) ⊆ WithLp.toLp 2 '' rightRindlerWedge) :
    ContinuousOn (oneParticleWedgeStrip m hm f hsupp hW)
      {z : ℂ | 0 ≤ z.im ∧ z.im ≤ Real.pi} := by
  let g : Position → ℂ := toComplexSchwartz f
  have hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g := (toComplexSchwartz f).smooth'
  have hgs : HasCompactSupport g := hsupp.comp_left Complex.ofReal_zero
  have hgW : tsupport g ⊆ WithLp.toLp 2 '' rightRindlerWedge :=
    (tsupport_comp_subset Complex.ofReal_zero _).trans hW
  intro z₀ hz₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨N, hN⟩ := exists_pow_integrable_massShell m hm
  let R : ℝ := |z₀.re| + 1
  obtain ⟨C, hC0, hC⟩ := norm_wedgeTransform_le m hm hg hgs hgW N (by positivity : 0 ≤ R)
  have hsq : Tendsto (fun z : ℂ =>
      ∫ p : PauliJordan.Momentum,
        ‖wedgeTransform m hm g z p - wedgeTransform m hm g z₀ p‖ ^ 2
        ∂(massShellMeasure m hm))
      (𝓝[{z : ℂ | 0 ≤ z.im ∧ z.im ≤ Real.pi}] z₀) (𝓝 0) := by
    have h0 := tendsto_integral_filter_of_dominated_convergence
      (fun p : PauliJordan.Momentum => (2 * C) ^ 2 * ((1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) ^ N)⁻¹ ^ 2)
      (F := fun z p => ‖wedgeTransform m hm g z p - wedgeTransform m hm g z₀ p‖ ^ 2)
      (f := fun _ => (0 : ℝ))
      (Eventually.of_forall fun z =>
        (((wedgeTransform_continuous_p m hm hg.continuous hgs z).sub
          (wedgeTransform_continuous_p m hm hg.continuous hgs z₀)).norm.pow 2).aestronglyMeasurable)
      (by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ zero_lt_one),
          self_mem_nhdsWithin (s := {z : ℂ | 0 ≤ z.im ∧ z.im ≤ Real.pi})] with z hzball hzS
        refine ae_of_all _ fun p => ?_
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hzR : |z.re| ≤ R := by
          have hd : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hzball
          have hre : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
            simpa only [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
          have htri : |z.re| ≤ |z.re - z₀.re| + |z₀.re| := by
            simpa [sub_add_cancel] using abs_add_le (z.re - z₀.re) z₀.re
          dsimp [R]; linarith
        have hz₀R : |z₀.re| ≤ R := by dsimp [R]; linarith
        have hzS' : 0 ≤ z.im ∧ z.im ≤ Real.pi := hzS
        have hb1 := hC z hzR hzS'.1 hzS'.2 p
        have hb0 := hC z₀ hz₀R hz₀.1 hz₀.2 p
        have htri : ‖wedgeTransform m hm g z p - wedgeTransform m hm g z₀ p‖ ≤
            (2 * C) * ((1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) ^ N)⁻¹ := by
          calc ‖wedgeTransform m hm g z p - wedgeTransform m hm g z₀ p‖
              ≤ ‖wedgeTransform m hm g z p‖ + ‖wedgeTransform m hm g z₀ p‖ := norm_sub_le _ _
            _ ≤ C / (1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) ^ N +
                C / (1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) ^ N := add_le_add hb1 hb0
            _ = (2 * C) * ((1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) ^ N)⁻¹ := by ring
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) htri 2)
      (hN.const_mul ((2 * C) ^ 2))
      (ae_of_all _ fun p => by
        have hc := (hasDerivAt_wedgeTransform m hm hg.continuous hgs p z₀).continuousAt
        have hlim : Tendsto (fun z => ‖wedgeTransform m hm g z p - wedgeTransform m hm g z₀ p‖ ^ 2)
            (𝓝[{z : ℂ | 0 ≤ z.im ∧ z.im ≤ Real.pi}] z₀)
            (𝓝 (‖wedgeTransform m hm g z₀ p - wedgeTransform m hm g z₀ p‖ ^ 2)) :=
          ((hc.sub (continuousAt_const (y := wedgeTransform m hm g z₀ p))).norm.pow
            2).tendsto.mono_left
            (nhdsWithin_le_nhds (s := {z : ℂ | 0 ≤ z.im ∧ z.im ≤ Real.pi}))
        simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using hlim)
    simpa only [integral_zero] using h0
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hzS
  have hzS' : 0 ≤ z.im ∧ z.im ≤ Real.pi := hzS
  have hz₀' : 0 ≤ z₀.im ∧ z₀.im ≤ Real.pi := hz₀
  have hnorm_sq : ‖oneParticleWedgeStrip m hm f hsupp hW z -
      oneParticleWedgeStrip m hm f hsupp hW z₀‖ ^ 2 =
      ∫ p : PauliJordan.Momentum,
        ‖wedgeTransform m hm g z p - wedgeTransform m hm g z₀ p‖ ^ 2
        ∂(massShellMeasure m hm) := by
    rw [oneParticleWedgeStrip_of_mem m hm f hsupp hW hzS',
      oneParticleWedgeStrip_of_mem m hm f hsupp hW hz₀']
    have hmem1 := wedgeTransform_memLp m hm hg hgs hgW hzS'.1 hzS'.2
    have hmem0 := wedgeTransform_memLp m hm hg hgs hgW hz₀'.1 hz₀'.2
    have hmem := hmem1.sub hmem0
    change ‖hmem1.toLp (wedgeTransform m hm g z) - hmem0.toLp (wedgeTransform m hm g z₀)‖ ^ 2 = _
    rw [← MemLp.toLp_sub, ← inner_self_eq_norm_sq (𝕜 := ℂ), MeasureTheory.L2.inner_def]
    refine (congrArg _ (integral_congr_ae
      (g := fun p => ((‖wedgeTransform m hm g z p - wedgeTransform m hm g z₀ p‖ ^ 2 : ℝ) : ℂ))
      ?_)).trans ?_
    · filter_upwards [hmem.coeFn_toLp] with p hp
      rw [hp, Pi.sub_apply, inner_self_eq_norm_sq_to_K]; push_cast; rfl
    · rw [integral_complex_ofReal]; rfl
  dsimp only [Function.comp_def]
  rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem differentiableAt_oneParticleWedgeStrip (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (hsupp : HasCompactSupport (f : Position → ℝ))
    (hW : tsupport (f : Position → ℝ) ⊆ WithLp.toLp 2 '' rightRindlerWedge)
    {z₀ : ℂ} (hz0 : 0 < z₀.im) (hzp : z₀.im < Real.pi) :
    DifferentiableAt ℂ (oneParticleWedgeStrip m hm f hsupp hW) z₀ := by
  let g : Position → ℂ := toComplexSchwartz f
  have hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g := (toComplexSchwartz f).smooth'
  have hgs : HasCompactSupport g := hsupp.comp_left Complex.ofReal_zero
  have hgW : tsupport g ⊆ WithLp.toLp 2 '' rightRindlerWedge :=
    (tsupport_comp_subset Complex.ofReal_zero _).trans hW
  let r : ℝ := min 1 (min (z₀.im / 2) ((Real.pi - z₀.im) / 2))
  have hr : 0 < r := lt_min zero_lt_one (lt_min (half_pos hz0) (half_pos (sub_pos.mpr hzp)))
  let R : ℝ := |z₀.re| + 1
  obtain ⟨N, D, hD0, hN, hD⟩ := wedgeTransformDeriv_memLp m hm hg hgs hgW (by positivity : 0 ≤ R)
  have hball_sub : ∀ w ∈ Metric.ball z₀ r, |w.re| ≤ R ∧ 0 ≤ w.im ∧ w.im ≤ Real.pi := by
    intro w hw
    have hd : ‖w - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hre : |w.re - z₀.re| ≤ ‖w - z₀‖ := by
      simpa only [Complex.sub_re] using Complex.abs_re_le_norm (w - z₀)
    have him : |w.im - z₀.im| ≤ ‖w - z₀‖ := by
      simpa only [Complex.sub_im] using Complex.abs_im_le_norm (w - z₀)
    have hr1 : r ≤ 1 := min_le_left _ _
    have hr2 : r ≤ z₀.im / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hr3 : r ≤ (Real.pi - z₀.im) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have htri : |w.re| ≤ |w.re - z₀.re| + |z₀.re| := by
      simpa [sub_add_cancel] using abs_add_le (w.re - z₀.re) z₀.re
    refine ⟨by dsimp [R]; linarith, ?_, ?_⟩
    · linarith [(abs_le.mp (him.trans (hd.le.trans hr2))).1]
    · linarith [(abs_le.mp (him.trans (hd.le.trans hr3))).2]
  have hderiv_cont : Continuous (wedgeTransformDeriv m hm g z₀) := by
    unfold wedgeTransformDeriv
    have h0c := wedgeTransform_continuous_p m hm
      ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 0)).mul hg.continuous)
      hgs.mul_left z₀
    have h1c := wedgeTransform_continuous_p m hm
      ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 1)).mul hg.continuous)
      hgs.mul_left z₀
    exact continuous_const.mul
      ((((continuous_const.mul (Complex.continuous_ofReal.comp
          (onShellEnergy_contDiff m hm).continuous)).add
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (PiLp.continuous_apply 2 _ 0)))).mul h0c).add
      (((continuous_const.mul (Complex.continuous_ofReal.comp
          (onShellEnergy_contDiff m hm).continuous)).add
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (PiLp.continuous_apply 2 _ 0)))).mul h1c))
  have hderiv_mem : MemLp (wedgeTransformDeriv m hm g z₀) 2 (massShellMeasure m hm) := by
    rw [memLp_two_iff_integrable_sq_norm hderiv_cont.aestronglyMeasurable]
    refine (hN.const_mul (D ^ 2)).mono' (hderiv_cont.norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hb := hD z₀ (by dsimp [R]; linarith) hz0.le hzp.le p
    simpa only [div_eq_mul_inv, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hb 2
  let v' : OneParticleSpace m hm := hderiv_mem.toLp _
  suffices hhas : HasDerivAt (oneParticleWedgeStrip m hm f hsupp hW) v' z₀ from
    hhas.differentiableAt
  rw [hasDerivAt_iff_tendsto_slope]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun z : ℂ =>
      ∫ p : PauliJordan.Momentum,
        ‖(z - z₀)⁻¹ * (wedgeTransform m hm g z p - wedgeTransform m hm g z₀ p) -
          wedgeTransformDeriv m hm g z₀ p‖ ^ 2 ∂(massShellMeasure m hm))
      (𝓝[≠] z₀) (𝓝 0) := by
    have h0 := tendsto_integral_filter_of_dominated_convergence
      (fun p : PauliJordan.Momentum => (2 * D) ^ 2 * ((1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) ^ N)⁻¹ ^ 2)
      (F := fun z p =>
        ‖(z - z₀)⁻¹ * (wedgeTransform m hm g z p - wedgeTransform m hm g z₀ p) -
          wedgeTransformDeriv m hm g z₀ p‖ ^ 2)
      (f := fun _ => (0 : ℝ))
      (Eventually.of_forall fun z =>
        ((((continuous_const.mul ((wedgeTransform_continuous_p m hm hg.continuous hgs z).sub
          (wedgeTransform_continuous_p m hm hg.continuous hgs z₀))).sub
          hderiv_cont).norm.pow 2).aestronglyMeasurable))
      (by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ hr),
          self_mem_nhdsWithin] with z hzball hzne
        refine ae_of_all _ fun p => ?_
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hmv := (convex_ball z₀ r).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun w => wedgeTransform m hm g w p)
          (f' := fun w => wedgeTransformDeriv m hm g w p)
          (C := D / (1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) ^ N)
          (fun w _ => (hasDerivAt_wedgeTransform m hm hg.continuous hgs p w).hasDerivWithinAt)
          (fun w hw => by
            obtain ⟨h1, h2, h3⟩ := hball_sub w hw
            exact hD w h1 h2 h3 p)
          (Metric.mem_ball_self hr) hzball
        have hne : ‖z - z₀‖ ≠ 0 :=
          norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hzne))
        have hq : ‖(z - z₀)⁻¹ * (wedgeTransform m hm g z p - wedgeTransform m hm g z₀ p)‖ ≤
            D / (1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) ^ N := by
          rw [norm_mul, norm_inv]
          calc ‖z - z₀‖⁻¹ * ‖wedgeTransform m hm g z p - wedgeTransform m hm g z₀ p‖
              ≤ ‖z - z₀‖⁻¹ * (D / (1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) ^ N * ‖z - z₀‖) :=
                mul_le_mul_of_nonneg_left hmv (inv_nonneg.mpr (norm_nonneg _))
            _ = D / (1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) ^ N := by field_simp [hne]
        have hb0 := hD z₀ (by dsimp [R]; linarith) hz0.le hzp.le p
        have htri : ‖(z - z₀)⁻¹ * (wedgeTransform m hm g z p - wedgeTransform m hm g z₀ p) -
            wedgeTransformDeriv m hm g z₀ p‖ ≤
            (2 * D) * ((1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) ^ N)⁻¹ := by
          calc _ ≤ ‖(z - z₀)⁻¹ * (wedgeTransform m hm g z p - wedgeTransform m hm g z₀ p)‖ +
                ‖wedgeTransformDeriv m hm g z₀ p‖ := norm_sub_le _ _
            _ ≤ D / (1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) ^ N +
                D / (1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) ^ N := add_le_add hq hb0
            _ = (2 * D) * ((1 + 4 * Real.pi ^ 2 * ‖p‖ ^ 2) ^ N)⁻¹ := by ring
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) htri 2)
      (hN.const_mul ((2 * D) ^ 2))
      (ae_of_all _ fun p => by
        have hd := hasDerivAt_iff_tendsto_slope.mp
          (hasDerivAt_wedgeTransform m hm hg.continuous hgs p z₀)
        have h1 := ((tendsto_iff_norm_sub_tendsto_zero.mp hd).pow 2)
        simpa only [slope_def_field, smul_eq_mul, div_eq_inv_mul,
          zero_pow (by decide : 2 ≠ 0)] using h1)
    simpa only [integral_zero] using h0
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ hr),
    self_mem_nhdsWithin] with z hzball _
  obtain ⟨_, hz1, hz2⟩ := hball_sub z hzball
  have hz_mem : 0 ≤ z.im ∧ z.im ≤ Real.pi := ⟨hz1, hz2⟩
  have hz₀_mem : 0 ≤ z₀.im ∧ z₀.im ≤ Real.pi := ⟨hz0.le, hzp.le⟩
  have hnorm_sq : ‖slope (oneParticleWedgeStrip m hm f hsupp hW) z₀ z - v'‖ ^ 2 =
      ∫ p : PauliJordan.Momentum,
        ‖(z - z₀)⁻¹ * (wedgeTransform m hm g z p - wedgeTransform m hm g z₀ p) -
          wedgeTransformDeriv m hm g z₀ p‖ ^ 2 ∂(massShellMeasure m hm) := by
    rw [slope_def_module, oneParticleWedgeStrip_of_mem m hm f hsupp hW hz_mem,
      oneParticleWedgeStrip_of_mem m hm f hsupp hW hz₀_mem]
    have hmem1 := wedgeTransform_memLp m hm hg hgs hgW hz1 hz2
    have hmem0 := wedgeTransform_memLp m hm hg hgs hgW hz0.le hzp.le
    have hmem := ((hmem1.sub hmem0).const_smul (z - z₀)⁻¹).sub hderiv_mem
    change ‖(z - z₀)⁻¹ • (hmem1.toLp (wedgeTransform m hm g z) -
        hmem0.toLp (wedgeTransform m hm g z₀)) - hderiv_mem.toLp _‖ ^ 2 = _
    rw [← MemLp.toLp_sub, ← MemLp.toLp_const_smul, ← MemLp.toLp_sub,
      ← inner_self_eq_norm_sq (𝕜 := ℂ), MeasureTheory.L2.inner_def]
    refine (congrArg _ (integral_congr_ae
      (g := fun p => ((‖(z - z₀)⁻¹ * (wedgeTransform m hm g z p - wedgeTransform m hm g z₀ p) -
        wedgeTransformDeriv m hm g z₀ p‖ ^ 2 : ℝ) : ℂ)) ?_)).trans ?_
    · filter_upwards [hmem.coeFn_toLp] with p hp
      rw [hp, Pi.sub_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        inner_self_eq_norm_sq_to_K]; push_cast; rfl
    · rw [integral_complex_ofReal]; rfl
  dsimp only [Function.comp_def]
  rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]

end OneParticleStrip

section CoherentStatesWeyl

variable {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]

private theorem inner_pureTensor_const (n : ℕ) (u v : h) :
    inner ℂ (pureTensor h n (fun _ => u)) (pureTensor h n (fun _ => v)) =
      (n.factorial : ℂ) * (inner ℂ u v) ^ n := by
  rw [inner_pureTensor]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_const, Fintype.card_perm, nsmul_eq_mul]

private theorem norm_pureTensor_const_sq (n : ℕ) (w : h) :
    ‖pureTensor h n (fun _ => w)‖ ^ 2 = (n.factorial : ℝ) * (‖w‖ ^ 2) ^ n := by
  have h1 := inner_pureTensor_const n w w
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ((‖pureTensor h n (fun _ => w)‖ ^ 2 : ℝ) : ℂ) =
      (((n.factorial : ℝ) * (‖w‖ ^ 2) ^ n : ℝ) : ℂ) := by
    push_cast
    exact h1
  exact Complex.ofReal_injective h2

private def expVecSector (n : ℕ) (w : h) : BosonNParticleSpace h n :=
  ((n.factorial : ℂ)⁻¹) • pureTensor h n (fun _ => w)

private theorem norm_expVecSector_sq (n : ℕ) (w : h) :
    ‖expVecSector n w‖ ^ 2 = (‖w‖ ^ 2) ^ n / (n.factorial : ℝ) := by
  unfold expVecSector
  rw [norm_smul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow, norm_pureTensor_const_sq]
  have hne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hne]

private theorem memLp_expVecSector (w : h) :
    Memℓp (fun n : ℕ => expVecSector n w) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_expVecSector_sq]
  exact Real.summable_pow_div_factorial (‖w‖ ^ 2)

def expVec (w : h) : BoseFockSpace h :=
  ⟨fun n => expVecSector n w, memLp_expVecSector w⟩

private theorem expVec_apply (w : h) (n : ℕ) :
    (expVec w).1 n = ((n.factorial : ℂ)⁻¹) • pureTensor h n (fun _ => w) := rfl

omit [CompleteSpace h] in
private theorem lp_single_toFun_self (n : ℕ) (a : BosonNParticleSpace h n) :
    (lp.single 2 n a).1 n = a :=
  lp.single_apply_self 2 n a

omit [CompleteSpace h] in
private theorem lp_single_toFun_ne {n k : ℕ} (a : BosonNParticleSpace h n) (hkn : k ≠ n) :
    (lp.single 2 n a).1 k = 0 :=
  lp.single_apply_ne 2 n a hkn

private theorem lp_add_toFun (x y : BoseFockSpace h) (n : ℕ) :
    (x + y).1 n = x.1 n + y.1 n := rfl

private theorem lp_smul_toFun (c : ℂ) (x : BoseFockSpace h) (n : ℕ) :
    (c • x).1 n = c • x.1 n := rfl

theorem expVec_zero : expVec (0 : h) = vacuum h := by
  apply lp.ext
  funext n
  cases n with
  | zero =>
    change (((0 : ℕ).factorial : ℂ)⁻¹) • pureTensor h 0 (fun _ => (0 : h)) = (vacuum h).1 0
    have hfun : (fun _ : Fin 0 => (0 : h)) = Fin.elim0 := funext fun i => i.elim0
    rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, hfun]
    have h0 := pureFock_zero h Fin.elim0
    have hv := congrArg (fun x : BoseFockSpace h => x.1 0) h0
    simpa only [pureFock_apply, lp_single_toFun_self] using hv
  | succ n =>
    have hv0 : (vacuum h).1 (n + 1) = 0 := by
      have hv := congrArg (fun x : BoseFockSpace h => x.1 (n + 1)) (pureFock_zero h Fin.elim0)
      simpa only [pureFock_apply, lp_single_toFun_ne _ (Nat.succ_ne_zero n)] using hv.symm
    change (expVec (0 : h)).1 (n + 1) = (vacuum h).1 (n + 1)
    rw [hv0]
    have hsq : ‖(expVec (0 : h)).1 (n + 1)‖ ^ 2 = 0 := by
      change ‖expVecSector (n + 1) (0 : h)‖ ^ 2 = 0
      rw [norm_expVecSector_sq, norm_zero, zero_pow (by decide : 2 ≠ 0),
        zero_pow (Nat.succ_ne_zero n), zero_div]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

theorem inner_expVec (u v : h) :
    inner ℂ (expVec u) (expVec v) = Complex.exp (inner ℂ u v) := by
  have hsum : HasSum (fun n : ℕ => inner ℂ ((expVec u).1 n) ((expVec v).1 n))
      (inner ℂ (expVec u) (expVec v)) := lp.hasSum_inner (expVec u) (expVec v)
  have hterm (n : ℕ) : inner ℂ ((expVec u).1 n) ((expVec v).1 n) =
      (inner ℂ u v) ^ n / (n.factorial : ℂ) := by
    rw [expVec_apply, expVec_apply, inner_smul_left, inner_smul_right, inner_pureTensor_const,
      map_inv₀, map_natCast]
    have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hne]
  simp_rw [hterm] at hsum
  have hexp : HasSum (fun n : ℕ => (inner ℂ u v) ^ n / (n.factorial : ℂ))
      (Complex.exp (inner ℂ u v)) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable (𝔸 := ℂ) (inner ℂ u v)).hasSum
  exact hsum.unique hexp

theorem continuous_expVec : Continuous (expVec (h := h)) := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun v : h => ‖expVec v - expVec u‖ ^ 2) (𝓝 u) (𝓝 0) := by
    have heq (v : h) : ‖expVec v - expVec u‖ ^ 2 =
        Real.exp (‖v‖ ^ 2) + Real.exp (‖u‖ ^ 2) - 2 * (Complex.exp (inner ℂ u v)).re := by
      have hre_sq (z : BoseFockSpace h) : (inner ℂ z z).re = ‖z‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
        change ((‖z‖ : ℂ) ^ 2).re = ‖z‖ ^ 2
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      have hre : ‖expVec v - expVec u‖ ^ 2 =
          ‖expVec v‖ ^ 2 - (inner ℂ (expVec v) (expVec u)).re -
            ((inner ℂ (expVec u) (expVec v)).re - ‖expVec u‖ ^ 2) := by
        rw [← hre_sq (expVec v - expVec u), inner_sub_left, inner_sub_right, inner_sub_right,
          Complex.sub_re, Complex.sub_re, Complex.sub_re, hre_sq, hre_sq]
      rw [hre]
      have hv : ‖expVec v‖ ^ 2 = Real.exp (‖v‖ ^ 2) := by
        have h1 := inner_expVec v v
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h1
        change ((‖expVec v‖ : ℂ) ^ 2) = Complex.exp ((‖v‖ : ℂ) ^ 2) at h1
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_exp] at h1
        exact Complex.ofReal_injective h1
      have hu : ‖expVec u‖ ^ 2 = Real.exp (‖u‖ ^ 2) := by
        have h1 := inner_expVec u u
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h1
        change ((‖expVec u‖ : ℂ) ^ 2) = Complex.exp ((‖u‖ : ℂ) ^ 2) at h1
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_exp] at h1
        exact Complex.ofReal_injective h1
      have hvu : (inner ℂ (expVec v) (expVec u)).re = (Complex.exp (inner ℂ u v)).re := by
        rw [inner_expVec, ← Complex.conj_re, ← Complex.exp_conj, inner_conj_symm]
      have huv : (inner ℂ (expVec u) (expVec v)).re = (Complex.exp (inner ℂ u v)).re := by
        rw [inner_expVec]
      rw [hv, hu, hvu, huv]
      ring
    simp_rw [heq]
    have hcont : Continuous (fun v : h =>
        Real.exp (‖v‖ ^ 2) + Real.exp (‖u‖ ^ 2) - 2 * (Complex.exp (inner ℂ u v)).re) :=
      ((Real.continuous_exp.comp (continuous_norm.pow 2)).add continuous_const).sub
        (continuous_const.mul (Complex.continuous_re.comp
          (Complex.continuous_exp.comp (continuous_const.inner continuous_id))))
    have h0 : Real.exp (‖u‖ ^ 2) + Real.exp (‖u‖ ^ 2) - 2 * (Complex.exp (inner ℂ u u)).re = 0 := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      change Real.exp (‖u‖ ^ 2) + Real.exp (‖u‖ ^ 2) - 2 * (Complex.exp ((‖u‖ : ℂ) ^ 2)).re = 0
      rw [← Complex.ofReal_pow, ← Complex.ofReal_exp, Complex.ofReal_re]
      ring
    simpa only [h0] using hcont.tendsto u
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

theorem secondQuantization_expVec (T : h →ₗᵢ[ℂ] h) (w : h) :
    secondQuantization h T (expVec w) = expVec (T w) := by
  apply lp.ext
  funext n
  change (secondQuantization h T (expVec w)).1 n = (expVec (T w)).1 n
  rw [secondQuantization_apply, expVec_apply, expVec_apply, map_smul,
    secondQuantizationSector_pureTensor]

private def expVecTrunc (N : ℕ) (w : h) : BoseFockSpace h :=
  ∑ n ∈ Finset.range N, ((n.factorial : ℂ)⁻¹) • pureFock h n (fun _ => w)

private theorem expVecTrunc_apply (N : ℕ) (w : h) (k : ℕ) :
    (expVecTrunc N w).1 k = if k < N then (expVec w).1 k else 0 := by
  induction N with
  | zero =>
    simp only [expVecTrunc, Finset.range_zero, Finset.sum_empty, Nat.not_lt_zero, ite_false]
    rfl
  | succ N ih =>
    have hsucc : expVecTrunc (N + 1) w =
        expVecTrunc N w + ((N.factorial : ℂ)⁻¹) • pureFock h N (fun _ => w) := by
      unfold expVecTrunc
      rw [Finset.sum_range_succ]
    rw [hsucc, lp_add_toFun, ih, lp_smul_toFun, pureFock_apply]
    by_cases hkN : k = N
    · subst hkN
      rw [lp_single_toFun_self]
      simp only [lt_irrefl, Nat.lt_succ_self, ↓reduceIte, zero_add]
      rfl
    · rw [lp_single_toFun_ne _ hkN, smul_zero, add_zero]
      by_cases hk : k < N
      · simp only [hk, Nat.lt_succ_of_lt hk, ↓reduceIte]
      · simp only [hk, show ¬(k < N + 1) by omega, ↓reduceIte]

private theorem expVecTrunc_mem_finiteParticle (N : ℕ) (w : h) :
    expVecTrunc N w ∈ finiteParticle h :=
  ⟨N, fun k hk => by rw [expVecTrunc_apply]; simp only [show ¬(k < N) by omega, ↓reduceIte]⟩

private theorem tendsto_expVecTrunc (w : h) :
    Tendsto (fun N : ℕ => expVecTrunc N w) atTop (𝓝 (expVec w)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun N : ℕ => ‖expVecTrunc N w - expVec w‖ ^ 2) atTop (𝓝 0) := by
    have heq (N : ℕ) : ‖expVecTrunc N w - expVec w‖ ^ 2 =
        ∑' k : ℕ, if k < N then 0 else (‖w‖ ^ 2) ^ k / (k.factorial : ℝ) := by
      rw [norm_sq_eq_tsum_sector]
      congr 1
      funext k
      change ‖(expVecTrunc N w).1 k - (expVec w).1 k‖ ^ 2 = _
      rw [expVecTrunc_apply]
      by_cases hk : k < N
      · simp only [hk, ↓reduceIte, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      · simp only [hk, ↓reduceIte, zero_sub, norm_neg]
        exact norm_expVecSector_sq k w
    simp_rw [heq]
    have ht := tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial (‖w‖ ^ 2))
      (f := fun N k => if k < N then (0 : ℝ) else (‖w‖ ^ 2) ^ k / (k.factorial : ℝ))
      (g := fun _ => (0 : ℝ))
      (fun k => by
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop (k + 1)] with N hN
        simp only [show k < N by omega, ↓reduceIte])
      (Eventually.of_forall fun N k => by
        by_cases hk : k < N
        · simp only [hk, ↓reduceIte, norm_zero]; positivity
        · simp only [hk, ↓reduceIte]; rw [Real.norm_of_nonneg (by positivity)])
    simpa only [tsum_zero] using ht
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

theorem lift_expVec (Θ : AntiunitaryInvolution h) (w : h) :
    FockAntiunitary.lift h Θ (expVec w) = expVec (Θ.toFun w) := by
  have h1 : Tendsto (fun N : ℕ => FockAntiunitary.lift h Θ (expVecTrunc N w)) atTop
      (𝓝 (FockAntiunitary.lift h Θ (expVec w))) :=
    ((FockAntiunitary.lift h Θ).continuous.tendsto (expVec w)).comp (tendsto_expVecTrunc w)
  have heq (N : ℕ) : FockAntiunitary.lift h Θ (expVecTrunc N w) = expVecTrunc N (Θ.toFun w) := by
    unfold expVecTrunc
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_smulₛₗ, FockAntiunitary.lift_pureFock]
    simp only [map_inv₀, map_natCast]
  simp_rw [heq] at h1
  exact tendsto_nhds_unique h1 (tendsto_expVecTrunc (Θ.toFun w))

private theorem creationH_add_left (f₁ f₂ : h) (n : ℕ) (x : BosonNParticleSpace h n) :
    creationH h (f₁ + f₂) n x = creationH h f₁ n x + creationH h f₂ n x := by
  have he : creationH h (f₁ + f₂) n = creationH h f₁ n + creationH h f₂ n := by
    apply continuousLinearMap_ext_pureTensor
    intro v
    have hfp := pureFock_mem_finiteParticle h n v
    have h1 := congrArg (fun Ψ : BoseFockSpace h => Ψ.1 (n + 1))
      (creation_add_left f₁ f₂ hfp)
    have h2 (u : h) : (creation h u (pureFock h n v)).1 (n + 1) =
        creationH h u n (pureTensor h n v) := by
      rw [DomainEscaper.creation_coe_succ u _ hfp, pureFock_apply, lp_single_toFun_self]
    rw [lp_add_toFun, h2, h2, h2] at h1
    exact h1
  exact DFunLike.congr_fun he x

private theorem creationH_smul_left (c : ℂ) (f : h) (n : ℕ) (x : BosonNParticleSpace h n) :
    creationH h (c • f) n x = c • creationH h f n x := by
  have he : creationH h (c • f) n = c • creationH h f n := by
    apply continuousLinearMap_ext_pureTensor
    intro v
    have hfp := pureFock_mem_finiteParticle h n v
    have h1 := congrArg (fun Ψ : BoseFockSpace h => Ψ.1 (n + 1))
      (creation_smul_left c f hfp)
    have h2 (u : h) : (creation h u (pureFock h n v)).1 (n + 1) =
        creationH h u n (pureTensor h n v) := by
      rw [DomainEscaper.creation_coe_succ u _ hfp, pureFock_apply, lp_single_toFun_self]
    rw [lp_smul_toFun, h2, h2] at h1
    exact h1
  exact DFunLike.congr_fun he x

private theorem creationH_comm (f g : h) (n : ℕ) (x : BosonNParticleSpace h n) :
    creationH h f (n + 1) (creationH h g n x) = creationH h g (n + 1) (creationH h f n x) := by
  have he : (creationH h f (n + 1)).comp (creationH h g n) =
      (creationH h g (n + 1)).comp (creationH h f n) := by
    apply continuousLinearMap_ext_pureTensor
    intro v
    have hfp := pureFock_mem_finiteParticle h n v
    have h1 := congrArg (fun Ψ : BoseFockSpace h => Ψ.1 (n + 2))
      (creation_comm f g hfp)
    have h2 (u w : h) : (creation h u (creation h w (pureFock h n v))).1 (n + 2) =
        creationH h u (n + 1) (creationH h w n (pureTensor h n v)) := by
      rw [DomainEscaper.creation_coe_succ u _ (creation_mem_finiteParticle h w hfp),
        DomainEscaper.creation_coe_succ w _ hfp, pureFock_apply, lp_single_toFun_self]
    simpa only [ContinuousLinearMap.comp_apply, h2] using h1
  exact DFunLike.congr_fun he x

private def creationHCLM (h : Type*) [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [CompleteSpace h] (n : ℕ) :
    h →L[ℂ] (BosonNParticleSpace h n →L[ℂ] BosonNParticleSpace h (n + 1)) :=
  LinearMap.mkContinuous
    { toFun := fun f => creationH h f n
      map_add' := fun f₁ f₂ => ContinuousLinearMap.ext fun x => creationH_add_left f₁ f₂ n x
      map_smul' := fun c f => ContinuousLinearMap.ext fun x => creationH_smul_left c f n x }
    (Real.sqrt (n + 1 : ℝ))
    (fun f => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => by
      change ‖creationH h f n x‖ ≤ Real.sqrt (n + 1 : ℝ) * ‖f‖ * ‖x‖
      simpa only [mul_assoc] using creationH_norm_le f n x)

private theorem hasDerivAt_pureTensor_const {g : ℂ → h} {g' : h} {t : ℂ}
    (hg : HasDerivAt g g' t) :
    ∀ n : ℕ, HasDerivAt (fun s => pureTensor h (n + 1) (fun _ => g s))
      (((n + 1 : ℂ)) • creationH h g' n (pureTensor h n (fun _ => g t))) t := by
  intro n
  induction n with
  | zero =>
    have hfun : (fun s => pureTensor h 1 (fun _ => g s)) =
        fun s => creationHCLM h 0 (g s) (pureTensor h 0 Fin.elim0) := by
      funext s
      change pureTensor h 1 (fun _ => g s) = creationH h (g s) 0 (pureTensor h 0 Fin.elim0)
      rw [creationH_pureTensor]
      congr 1
      funext i
      fin_cases i
      rfl
    rw [hfun]
    let L0 : h →L[ℂ] BosonNParticleSpace h 1 :=
      (ContinuousLinearMap.apply ℂ (BosonNParticleSpace h 1)
        (pureTensor h 0 Fin.elim0)).comp (creationHCLM h 0)
    have hd := L0.hasFDerivAt.comp_hasDerivAt t hg
    refine hd.congr_deriv ?_
    have h0 : (fun _ : Fin 0 => g t) = Fin.elim0 := funext fun i => i.elim0
    rw [h0]
    change creationH h g' 0 (pureTensor h 0 Fin.elim0) =
      (((0 : ℕ) + 1 : ℂ)) • creationH h g' 0 (pureTensor h 0 Fin.elim0)
    simp
  | succ n ih =>
    have hfun : (fun s => pureTensor h (n + 2) (fun _ => g s)) =
        fun s => creationHCLM h (n + 1) (g s) (pureTensor h (n + 1) (fun _ => g s)) := by
      funext s
      change pureTensor h (n + 2) (fun _ => g s) =
        creationH h (g s) (n + 1) (pureTensor h (n + 1) (fun _ => g s))
      rw [creationH_pureTensor]
      congr 1
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [hfun]
    have hA : HasDerivAt (fun s => creationHCLM h (n + 1) (g s))
        (creationHCLM h (n + 1) g') t :=
      (creationHCLM h (n + 1)).hasFDerivAt.comp_hasDerivAt t hg
    have hprod := hA.clm_apply ih
    refine hprod.congr_deriv ?_
    change creationH h g' (n + 1) (pureTensor h (n + 1) (fun _ => g t)) +
        creationH h (g t) (n + 1)
          (((n + 1 : ℂ)) • creationH h g' n (pureTensor h n (fun _ => g t))) =
      ((((n + 1 : ℕ) : ℂ) + 1)) • creationH h g' (n + 1) (pureTensor h (n + 1) (fun _ => g t))
    rw [map_smul, creationH_comm]
    have hstep : creationH h (g t) n (pureTensor h n (fun _ => g t)) =
        pureTensor h (n + 1) (fun _ => g t) := by
      rw [creationH_pureTensor]
      congr 1
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [hstep, Nat.cast_succ, add_smul, add_smul, add_smul, one_smul]
    abel

private theorem inner_lp_single_right (v : BoseFockSpace h) (n : ℕ) (x : BosonNParticleSpace h n) :
    inner ℂ v (lp.single 2 n x) = inner ℂ (v.1 n) x := by
  have hs := lp.hasSum_inner (𝕜 := ℂ) v (lp.single 2 n x)
  have h1 : HasSum (fun k : ℕ => inner ℂ (v.1 k) ((lp.single 2 n x).1 k))
      (inner ℂ (v.1 n) x) := by
    have h2 : HasSum (fun k : ℕ => inner ℂ (v.1 k) ((lp.single 2 n x).1 k))
        (inner ℂ (v.1 n) ((lp.single 2 n x).1 n)) :=
      hasSum_single n fun k hk => by rw [lp_single_toFun_ne x hk, inner_zero_right]
    rwa [lp_single_toFun_self] at h2
  exact hs.unique h1

private theorem differentiableAt_inner_expVec {g : ℂ → h} {z₀ : ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hg : ∀ z ∈ U, DifferentiableAt ℂ g z)
    (v : BoseFockSpace h) :
    DifferentiableAt ℂ (fun z => inner ℂ v (expVec (g z))) z₀ := by
  have hgcont : ContinuousOn g U := fun z hz => (hg z hz).continuousAt.continuousWithinAt
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  let r' : ℝ := r / 2
  have hr' : 0 < r' := half_pos hr
  have hcb_sub : Metric.closedBall z₀ r' ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ r').exists_bound_of_continuousOn (hgcont.mono hcb_sub)
  let M' : ℝ := max M 0
  let Sn : ℕ → ℂ → ℂ := fun N z =>
    ∑ n ∈ Finset.range N, inner ℂ (v.1 n) (expVecSector n (g z))
  have hSn_diff (N : ℕ) : DifferentiableOn ℂ (Sn N) (Metric.ball z₀ r') := by
    intro z hz
    have hterm (n : ℕ) :
        DifferentiableAt ℂ (fun w => inner ℂ (v.1 n) (expVecSector n (g w))) z := by
      cases n with
      | zero =>
        have hconst : (fun w : ℂ => inner ℂ (v.1 0) (expVecSector 0 (g w))) =
            fun _ => inner ℂ (v.1 0) (pureTensor h 0 Fin.elim0) := by
          funext w
          have h0 : (fun _ : Fin 0 => g w) = Fin.elim0 := funext fun i => i.elim0
          simp only [expVecSector, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, h0]
        rw [hconst]
        exact differentiableAt_const _
      | succ n =>
        have hzU : z ∈ U := hcb_sub (Metric.ball_subset_closedBall hz)
        have hsec : DifferentiableAt ℂ (fun w => expVecSector (n + 1) (g w)) z :=
          ((hasDerivAt_pureTensor_const (hg z hzU).hasDerivAt n).const_smul
            (((n + 1).factorial : ℂ)⁻¹)).differentiableAt
        exact ((innerSL ℂ (v.1 (n + 1))).differentiableAt).comp z hsec
    exact (DifferentiableAt.fun_sum fun n _ => hterm n).differentiableWithinAt
  have htail_zero : Tendsto (fun N : ℕ =>
      ‖v‖ * Real.sqrt (∑' n : ℕ, if n < N then 0 else (M' ^ 2) ^ n / (n.factorial : ℝ)))
      atTop (𝓝 0) := by
    have ht := tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial (M' ^ 2))
      (f := fun N n => if n < N then (0 : ℝ) else (M' ^ 2) ^ n / (n.factorial : ℝ))
      (g := fun _ => (0 : ℝ))
      (fun n => by
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop (n + 1)] with N hN
        simp only [show n < N by omega, ↓reduceIte])
      (Eventually.of_forall fun N n => by
        by_cases hn : n < N
        · simp only [hn, ↓reduceIte, norm_zero]; positivity
        · simp only [hn, ↓reduceIte]; rw [Real.norm_of_nonneg (by positivity)])
    rw [tsum_zero] at ht
    simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
      tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto 0).comp ht)
  have hunif : TendstoUniformlyOn Sn (fun z => inner ℂ v (expVec (g z))) atTop
      (Metric.ball z₀ r') := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htail_zero) ε hε
    filter_upwards [eventually_ge_atTop N₀] with N hN z hz
    rw [dist_eq_norm]
    have hdiff : inner ℂ v (expVec (g z)) - Sn N z =
        inner ℂ v (expVec (g z) - expVecTrunc N (g z)) := by
      rw [inner_sub_right]
      congr 1
      unfold Sn expVecTrunc
      rw [inner_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [inner_smul_right, pureFock_apply, inner_lp_single_right, expVecSector, inner_smul_right]
    rw [hdiff]
    have hgz : ‖g z‖ ≤ M' := (hM z (Metric.ball_subset_closedBall hz)).trans (le_max_left M 0)
    have hnorm_diff : ‖expVec (g z) - expVecTrunc N (g z)‖ ≤
        Real.sqrt (∑' n : ℕ, if n < N then 0 else (M' ^ 2) ^ n / (n.factorial : ℝ)) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      apply Real.sqrt_le_sqrt
      rw [norm_sq_eq_tsum_sector]
      have h1 (n : ℕ) : ‖(expVec (g z) - expVecTrunc N (g z)).1 n‖ ^ 2 ≤
          if n < N then 0 else (M' ^ 2) ^ n / (n.factorial : ℝ) := by
        change ‖(expVec (g z)).1 n - (expVecTrunc N (g z)).1 n‖ ^ 2 ≤ _
        rw [expVecTrunc_apply]
        by_cases hn : n < N
        · simp only [hn, ↓reduceIte, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
          exact le_refl 0
        · simp only [hn, ↓reduceIte, sub_zero]
          change ‖expVecSector n (g z)‖ ^ 2 ≤ _
          rw [norm_expVecSector_sq]
          gcongr
      refine Summable.tsum_le_tsum h1 (summable_norm_sq_sector _) ?_
      exact (Real.summable_pow_div_factorial (M' ^ 2)).of_nonneg_of_le
        (fun n => by split_ifs; exact le_refl 0; positivity)
        (fun n => by split_ifs; positivity; exact le_refl _)
    have hcs : ‖inner ℂ v (expVec (g z) - expVecTrunc N (g z))‖ ≤
        ‖v‖ * Real.sqrt (∑' n : ℕ, if n < N then 0 else (M' ^ 2) ^ n / (n.factorial : ℝ)) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hnorm_diff (norm_nonneg v))
    have hlt := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg v)
      (Real.sqrt_nonneg _))] at hlt
    exact hcs.trans_lt hlt
  have hdiffOn : DifferentiableOn ℂ (fun z => inner ℂ v (expVec (g z))) (Metric.ball z₀ r') :=
    hunif.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hSn_diff)
      Metric.isOpen_ball
  exact hdiffOn.differentiableAt (Metric.ball_mem_nhds z₀ hr')

private def expVecDerivSector (f w : h) : (n : ℕ) → BosonNParticleSpace h n
  | 0 => 0
  | n + 1 => ((n.factorial : ℂ)⁻¹) • creationH h f n (pureTensor h n (fun _ => w))

private theorem norm_expVecDerivSector_sq_le (f w : h) (n : ℕ) :
    ‖expVecDerivSector f w (n + 1)‖ ^ 2 ≤
      ‖f‖ ^ 2 * (((n + 1 : ℝ)) * (‖w‖ ^ 2) ^ n / (n.factorial : ℝ)) := by
  unfold expVecDerivSector
  rw [norm_smul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
  have hc := creationH_norm_le f n (pureTensor h n (fun _ => w))
  have hc2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ)),
    norm_pureTensor_const_sq] at hc2
  have hne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc ((n.factorial : ℝ) ^ 2)⁻¹ * ‖creationH h f n (pureTensor h n (fun _ => w))‖ ^ 2
      ≤ ((n.factorial : ℝ) ^ 2)⁻¹ *
          ((n + 1 : ℝ) * ‖f‖ ^ 2 * ((n.factorial : ℝ) * (‖w‖ ^ 2) ^ n)) :=
        mul_le_mul_of_nonneg_left hc2 (by positivity)
    _ = ‖f‖ ^ 2 * ((n + 1 : ℝ) * (‖w‖ ^ 2) ^ n / (n.factorial : ℝ)) := by
        field_simp [hne]

private theorem summable_succ_mul_pow_div_factorial (x : ℝ) :
    Summable (fun n : ℕ => ((n + 1 : ℝ)) * x ^ n / (n.factorial : ℝ)) := by
  have h1 : Summable (fun n : ℕ => x ^ n / (n.factorial : ℝ)) :=
    Real.summable_pow_div_factorial x
  have h2 : Summable (fun n : ℕ => x * (x ^ n / (n.factorial : ℝ))) := h1.mul_left x
  have h3 : Summable (fun n : ℕ => (n : ℝ) * x ^ n / (n.factorial : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    refine h2.congr fun n => ?_
    rw [Nat.factorial_succ, pow_succ]
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  refine (h3.add h1).congr fun n => ?_
  ring

private theorem memLp_expVecDerivSector (f w : h) :
    Memℓp (expVecDerivSector f w) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← summable_nat_add_iff 1]
  exact ((summable_succ_mul_pow_div_factorial (‖w‖ ^ 2)).mul_left (‖f‖ ^ 2)).of_nonneg_of_le
    (fun _ => sq_nonneg _) (fun n => norm_expVecDerivSector_sq_le f w n)

private def expVecDeriv (f w : h) : BoseFockSpace h :=
  ⟨expVecDerivSector f w, memLp_expVecDerivSector f w⟩

private theorem expVec_mem_segalClosure_domain (f w : h) :
    ∃ hmem : expVec w ∈ (UnboundedOperator.closure (segalOperator f)).domain,
      (UnboundedOperator.closure (segalOperator f)).toFun ⟨expVec w, hmem⟩ =
        (inner ℂ f w) • expVec w + expVecDeriv f w := by
  let A := UnboundedOperator.closure (segalOperator f)
  have hlim_x : Tendsto (fun N : ℕ => expVecTrunc (N + 1) w) atTop (𝓝 (expVec w)) :=
    (tendsto_expVecTrunc w).comp (tendsto_add_atTop_nat 1)
  have hann (N : ℕ) : annihilation h f (expVecTrunc (N + 1) w) =
      (inner ℂ f w) • expVecTrunc N w := by
    apply lp.ext
    funext k
    change (annihilation h f (expVecTrunc (N + 1) w)).1 k = ((inner ℂ f w) • expVecTrunc N w).1 k
    rw [DomainEscaper.annihilation_coe f _ (expVecTrunc_mem_finiteParticle (N + 1) w),
      expVecTrunc_apply, lp_smul_toFun, expVecTrunc_apply]
    by_cases hk : k < N
    · simp only [show k + 1 < N + 1 by omega, hk, ↓reduceIte]
      rw [expVec_apply, expVec_apply, map_smul, annihilationH_pureTensor]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℂ (k + 1), smul_smul, smul_smul, smul_smul]
      congr 1
      rw [Nat.factorial_succ]
      have hne : ((k + 1 : ℕ) : ℂ) ≠ 0 := by positivity
      have hfn : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      push_cast
      field_simp [hne, hfn]
    · simp only [show ¬(k + 1 < N + 1) by omega, hk, ↓reduceIte, map_zero, smul_zero]
  have hcre_tend : Tendsto (fun N : ℕ => creation h f (expVecTrunc (N + 1) w)) atTop
      (𝓝 (expVecDeriv f w)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun N : ℕ => ‖creation h f (expVecTrunc (N + 1) w) - expVecDeriv f w‖ ^ 2)
        atTop (𝓝 0) := by
      have heq (N : ℕ) : ‖creation h f (expVecTrunc (N + 1) w) - expVecDeriv f w‖ ^ 2 =
          ∑' k : ℕ, if k < N + 2 then 0 else ‖expVecDerivSector f w k‖ ^ 2 := by
        rw [norm_sq_eq_tsum_sector]
        congr 1
        funext k
        cases k with
        | zero =>
          change ‖(creation h f (expVecTrunc (N + 1) w)).1 0 - expVecDerivSector f w 0‖ ^ 2 = _
          rw [creation_sector0]
          simp only [show 0 < N + 2 by omega, ↓reduceIte, expVecDerivSector, sub_self, norm_zero,
            zero_pow (by decide : 2 ≠ 0)]
        | succ k =>
          change ‖(creation h f (expVecTrunc (N + 1) w)).1 (k + 1) -
            expVecDerivSector f w (k + 1)‖ ^ 2 = _
          rw [DomainEscaper.creation_coe_succ f _ (expVecTrunc_mem_finiteParticle (N + 1) w),
            expVecTrunc_apply]
          by_cases hk : k < N + 1
          · simp only [hk, show k + 1 < N + 2 by omega, ↓reduceIte]
            rw [expVec_apply, map_smul]
            simp [expVecDerivSector]
          · simp only [hk, show ¬(k + 1 < N + 2) by omega, ↓reduceIte, map_zero, zero_sub,
              norm_neg]
      simp_rw [heq]
      have hsum_d : Summable (fun k : ℕ => ‖expVecDerivSector f w k‖ ^ 2) :=
        summable_norm_sq_sector (expVecDeriv f w)
      have ht := tendsto_tsum_of_dominated_convergence hsum_d
        (f := fun N k => if k < N + 2 then (0 : ℝ) else ‖expVecDerivSector f w k‖ ^ 2)
        (g := fun _ => (0 : ℝ))
        (fun k => by
          apply tendsto_const_nhds.congr'
          filter_upwards [eventually_ge_atTop k] with N hN
          simp only [show k < N + 2 by omega, ↓reduceIte])
        (Eventually.of_forall fun N k => by
          by_cases hk : k < N + 2
          · simp only [hk, ↓reduceIte, norm_zero]; exact sq_nonneg _
          · simp only [hk, ↓reduceIte]; rw [Real.norm_of_nonneg (sq_nonneg _)])
      simpa only [tsum_zero] using ht
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have hlim_y : Tendsto (fun N : ℕ => segalField f (expVecTrunc (N + 1) w)) atTop
      (𝓝 ((inner ℂ f w) • expVec w + expVecDeriv f w)) := by
    have hfun : (fun N : ℕ => segalField f (expVecTrunc (N + 1) w)) =
        fun N => (inner ℂ f w) • expVecTrunc N w + creation h f (expVecTrunc (N + 1) w) := by
      funext N; unfold segalField; rw [hann N]
    rw [hfun]
    exact ((tendsto_expVecTrunc w).const_smul (inner ℂ f w)).add hcre_tend
  have hgraph : (expVec w, (inner ℂ f w) • expVec w + expVecDeriv f w) ∈
      (A.graph : Set (BoseFockSpace h × BoseFockSpace h)) := by
    rw [segalOperator_closure_graph f]
    exact mem_closure_of_tendsto (hlim_x.prodMk_nhds hlim_y) (Eventually.of_forall fun N =>
      ⟨⟨expVecTrunc (N + 1) w, expVecTrunc_mem_finiteParticle (N + 1) w⟩, rfl⟩)
  rcases hgraph with ⟨⟨x, hx⟩, hpair⟩
  have hxeq : x = expVec w := congrArg Prod.fst hpair
  have hyeq : A.toFun ⟨x, hx⟩ = (inner ℂ f w) • expVec w + expVecDeriv f w :=
    congrArg Prod.snd hpair
  subst hxeq
  exact ⟨hx, hyeq⟩

private theorem hasDerivAt_expVec_line (f w : h) (t₀ : ℝ) :
    HasDerivAt (fun s : ℝ => expVec (w + (Complex.I * (s : ℂ)) • f))
      (Complex.I • expVecDeriv f (w + (Complex.I * (t₀ : ℂ)) • f)) t₀ := by
  let γℂ : ℂ → h := fun z => w + (Complex.I * z) • f
  let γ : ℝ → h := fun s => γℂ (s : ℂ)
  have hγℂ (z : ℂ) : HasDerivAt γℂ (Complex.I • f) z := by
    have h1 : HasDerivAt (fun u : ℂ => Complex.I * u) Complex.I z :=
      ((hasDerivAt_id z).const_mul Complex.I).congr_deriv (mul_one Complex.I)
    exact (h1.smul_const f).const_add w
  have hsec_deriv (n : ℕ) (s : ℝ) :
      HasDerivAt (fun r : ℝ => expVecSector n (γ r))
        (Complex.I • expVecDerivSector f (γ s) n) s := by
    cases n with
    | zero =>
      have hconst : (fun r : ℝ => expVecSector 0 (γ r)) =
          fun _ => pureTensor h 0 Fin.elim0 := by
        funext r
        have h0 : (fun _ : Fin 0 => γ r) = Fin.elim0 := funext fun i => i.elim0
        simp only [expVecSector, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, h0]
      rw [hconst]
      simpa [expVecDerivSector] using hasDerivAt_const s (pureTensor h 0 Fin.elim0)
    | succ n =>
      let _ : NormedSpace ℝ (BosonNParticleSpace h (n + 1)) := NormedSpace.restrictScalars ℝ ℂ _
      have hc := (hasDerivAt_pureTensor_const (hγℂ (s : ℂ)) n).hasFDerivAt.restrictScalars ℝ
      have hreal : HasDerivAt (fun r : ℝ => pureTensor h (n + 1) (fun _ => γ r))
          (((n + 1 : ℂ)) • creationH h (Complex.I • f) n (pureTensor h n (fun _ => γ s))) s := by
        refine (hc.comp_hasDerivAt s (Complex.ofRealCLM.hasDerivAt (x := s))).congr_deriv ?_
        simp [γ]
      have h1 := hreal.const_smul (((n + 1).factorial : ℂ)⁻¹)
      refine h1.congr_deriv ?_
      change (((n + 1).factorial : ℂ)⁻¹) •
          (((n + 1 : ℂ)) • creationH h (Complex.I • f) n (pureTensor h n (fun _ => γ s))) =
        Complex.I • (((n.factorial : ℂ)⁻¹) • creationH h f n (pureTensor h n (fun _ => γ s)))
      rw [creationH_smul_left, smul_smul, smul_smul, smul_smul]
      congr 1
      rw [Nat.factorial_succ]
      have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by positivity
      have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      push_cast
      field_simp [hne, hfn]
  let M : ℝ := ‖w‖ + (|t₀| + 1) * ‖f‖
  have hγ_le {s : ℝ} (hs : s ∈ Metric.ball t₀ 1) : ‖γ s‖ ≤ M := by
    have hd : |s - t₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    have habs : |s| ≤ |t₀| + 1 := by
      have htri : |s| ≤ |s - t₀| + |t₀| := by simpa [sub_add_cancel] using abs_add_le (s - t₀) t₀
      linarith
    calc ‖w + (Complex.I * (s : ℂ)) • f‖
        ≤ ‖w‖ + ‖(Complex.I * (s : ℂ)) • f‖ := norm_add_le _ _
      _ = ‖w‖ + |s| * ‖f‖ := by
          rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ M := by dsimp [M]; gcongr
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  let dom : ℕ → ℝ := fun n =>
    match n with
    | 0 => 0
    | k + 1 => 4 * ‖f‖ ^ 2 * (((k + 1 : ℝ)) * (M ^ 2) ^ k / (k.factorial : ℝ))
  have hdom_sum : Summable dom := by
    rw [← summable_nat_add_iff 1]
    exact ((summable_succ_mul_pow_div_factorial (M ^ 2)).mul_left (4 * ‖f‖ ^ 2))
  have hsq : Tendsto (fun s : ℝ =>
      ‖slope (fun r => expVec (γ r)) t₀ s - Complex.I • expVecDeriv f (γ t₀)‖ ^ 2)
      (𝓝[≠] t₀) (𝓝 0) := by
    have heq (s : ℝ) : ‖slope (fun r => expVec (γ r)) t₀ s - Complex.I • expVecDeriv f (γ t₀)‖ ^ 2 =
        ∑' n : ℕ, ‖slope (fun r => expVecSector n (γ r)) t₀ s -
          Complex.I • expVecDerivSector f (γ t₀) n‖ ^ 2 := by
      rw [norm_sq_eq_tsum_sector]
      congr 1
    simp_rw [heq]
    have ht := tendsto_tsum_of_dominated_convergence hdom_sum
      (f := fun s n => ‖slope (fun r => expVecSector n (γ r)) t₀ s -
        Complex.I • expVecDerivSector f (γ t₀) n‖ ^ 2)
      (g := fun _ => (0 : ℝ))
      (fun n => by
        have hd := hasDerivAt_iff_tendsto_slope.mp (hsec_deriv n t₀)
        simpa only [zero_pow (by decide : 2 ≠ 0)] using
          (tendsto_iff_norm_sub_tendsto_zero.mp hd).pow 2)
      (by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ zero_lt_one),
          self_mem_nhdsWithin] with s hsball hsne n
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        cases n with
        | zero =>
          have h0 (r : ℝ) : expVecSector 0 (γ r) = pureTensor h 0 Fin.elim0 := by
            have he : (fun _ : Fin 0 => γ r) = Fin.elim0 := funext fun i => i.elim0
            simp only [expVecSector, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, he]
          simp only [slope_def_module, h0, sub_self, smul_zero, expVecDerivSector,
            norm_zero, zero_pow (by decide : 2 ≠ 0), dom, le_refl]
        | succ k =>
          let Ck : ℝ := Real.sqrt (‖f‖ ^ 2 * (((k + 1 : ℝ)) * (M ^ 2) ^ k / (k.factorial : ℝ)))
          have hCk_le (u : ℝ) (hu : u ∈ Metric.ball t₀ 1) :
              ‖Complex.I • expVecDerivSector f (γ u) (k + 1)‖ ≤ Ck := by
            rw [norm_smul, Complex.norm_I, one_mul, ← Real.sqrt_sq (norm_nonneg _)]
            apply Real.sqrt_le_sqrt
            refine (norm_expVecDerivSector_sq_le f (γ u) k).trans ?_
            have hgu := hγ_le hu
            have hsq_le : ‖γ u‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgu 2
            gcongr
          have hmv := (convex_ball t₀ 1).norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := fun r => expVecSector (k + 1) (γ r))
            (f' := fun r => Complex.I • expVecDerivSector f (γ r) (k + 1))
            (C := Ck)
            (fun r _ => (hsec_deriv (k + 1) r).hasDerivWithinAt)
            (fun r hr => hCk_le r hr)
            (Metric.mem_ball_self zero_lt_one) hsball
          have hne : ‖s - t₀‖ ≠ 0 :=
            norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hsne))
          have hsl : ‖slope (fun r => expVecSector (k + 1) (γ r)) t₀ s‖ ≤ Ck := by
            rw [slope_def_module, norm_smul, norm_inv]
            calc ‖s - t₀‖⁻¹ * ‖expVecSector (k + 1) (γ s) - expVecSector (k + 1) (γ t₀)‖
                ≤ ‖s - t₀‖⁻¹ * (Ck * ‖s - t₀‖) :=
                  mul_le_mul_of_nonneg_left hmv (inv_nonneg.mpr (norm_nonneg _))
              _ = Ck := by field_simp [hne]
          have h0le := hCk_le t₀ (Metric.mem_ball_self zero_lt_one)
          have htri : ‖slope (fun r => expVecSector (k + 1) (γ r)) t₀ s -
              Complex.I • expVecDerivSector f (γ t₀) (k + 1)‖ ≤ 2 * Ck := by
            calc _ ≤ ‖slope (fun r => expVecSector (k + 1) (γ r)) t₀ s‖ +
                  ‖Complex.I • expVecDerivSector f (γ t₀) (k + 1)‖ := norm_sub_le _ _
              _ ≤ Ck + Ck := add_le_add hsl h0le
              _ = 2 * Ck := by ring
          calc _ ≤ (2 * Ck) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
            _ = 4 * Ck ^ 2 := by ring
            _ = dom (k + 1) := by
                dsimp [Ck, dom]
                rw [Real.sq_sqrt (by positivity)]
                ring)
    simpa only [tsum_zero] using ht
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

theorem segalUnitaryGroup_expVec (f w : h) (t : ℝ) :
    ((segalUnitaryGroup f).U t).toClm (expVec w) =
      Complex.exp ((-(t ^ 2 / 2 * ‖f‖ ^ 2) : ℝ) + Complex.I * (t : ℂ) * inner ℂ f w) •
        expVec (w + (Complex.I * (t : ℂ)) • f) := by
  let A := UnboundedOperator.closure (segalOperator f)
  let G := segalUnitaryGroup f
  have hGA : G.generator = A := segalUnitaryGroup_generator f
  have hsym : A.IsSymmetric := (segalOperator_closure_selfAdjoint f).isSymmetric
  obtain ⟨hmem0, _⟩ := expVec_mem_segalClosure_domain f w
  let x : A.domain := ⟨expVec w, hmem0⟩
  let u : ℝ → BoseFockSpace h := fun s => (G.U s).toClm (expVec w)
  let φ : ℝ → ℂ := fun s => (-(s ^ 2 / 2 * ‖f‖ ^ 2) : ℝ) + Complex.I * (s : ℂ) * inner ℂ f w
  let v : ℝ → BoseFockSpace h := fun s => Complex.exp (φ s) • expVec (w + (Complex.I * (s : ℂ)) • f)
  have hu_mem (s : ℝ) : u s ∈ A.domain := G.orbit_mem_domain A hGA x s
  have hu_deriv (s : ℝ) : HasDerivAt u (Complex.I • A.toFun ⟨u s, hu_mem s⟩) s := by
    rw [G.toFun_orbit A hGA x s]
    exact G.hasDerivAt_orbit_of_generator_eq A hGA x s
  have hv_ode (s : ℝ) :
      ∃ hm : v s ∈ A.domain, HasDerivAt v (Complex.I • A.toFun ⟨v s, hm⟩) s := by
    obtain ⟨hm_e, hA_e⟩ := expVec_mem_segalClosure_domain f (w + (Complex.I * (s : ℂ)) • f)
    have hmv : v s ∈ A.domain := A.domain.smul_mem (Complex.exp (φ s)) hm_e
    refine ⟨hmv, ?_⟩
    have hφ_d : HasDerivAt φ ((-(s * ‖f‖ ^ 2) : ℝ) + Complex.I * inner ℂ f w) s := by
      have h1 : HasDerivAt (fun r : ℝ => -(r ^ 2 / 2 * ‖f‖ ^ 2)) (-(s * ‖f‖ ^ 2)) s := by
        have hp := (((hasDerivAt_pow 2 s).div_const 2).mul_const (‖f‖ ^ 2)).neg
        refine hp.congr_deriv ?_
        push_cast; ring
      have h2 : HasDerivAt (fun r : ℝ => ((-(r ^ 2 / 2 * ‖f‖ ^ 2) : ℝ) : ℂ))
          ((-(s * ‖f‖ ^ 2) : ℝ) : ℂ) s :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1).congr_deriv (by simp)
      have h3 : HasDerivAt (fun r : ℝ => Complex.I * (r : ℂ) * inner ℂ f w)
          (Complex.I * inner ℂ f w) s := by
        have hc := ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I).mul_const
          (inner ℂ f w)
        refine hc.congr_deriv ?_
        simp
      exact h2.add h3
    have hd := (hφ_d.cexp).smul (hasDerivAt_expVec_line f w s)
    refine hd.congr_deriv ?_
    have hA_v : A.toFun ⟨v s, hmv⟩ =
        Complex.exp (φ s) • A.toFun ⟨expVec (w + (Complex.I * (s : ℂ)) • f), hm_e⟩ :=
      A.toFun.map_smul (Complex.exp (φ s)) ⟨expVec (w + (Complex.I * (s : ℂ)) • f), hm_e⟩
    rw [hA_v, hA_e, smul_add, smul_add, smul_smul, smul_smul, smul_smul, add_comm]
    congr 1
    · congr 1
      rw [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
      push_cast
      linear_combination -(s : ℂ) * (‖f‖ : ℂ) ^ 2 * Complex.I_sq * Complex.exp (φ s)
    · rw [smul_smul]
      congr 1
      ring
  let d : ℝ → BoseFockSpace h := fun s => u s - v s
  have hd_mem (s : ℝ) : d s ∈ A.domain := A.domain.sub_mem (hu_mem s) (hv_ode s).choose
  have hd_deriv (s : ℝ) : HasDerivAt d (Complex.I • A.toFun ⟨d s, hd_mem s⟩) s := by
    have he : (⟨d s, hd_mem s⟩ : A.domain) = ⟨u s, hu_mem s⟩ - ⟨v s, (hv_ode s).choose⟩ := rfl
    rw [he, map_sub, smul_sub]
    exact (hu_deriv s).sub (hv_ode s).choose_spec
  have hnorm_deriv (s : ℝ) :
      HasDerivAt (fun r => @inner ℂ (BoseFockSpace h) _ (d r) (d r)) 0 s := by
    refine ((hd_deriv s).inner ℂ (hd_deriv s)).congr_deriv ?_
    rw [inner_smul_right, inner_smul_left, Complex.conj_I]
    have he := hsym ⟨d s, hd_mem s⟩ ⟨d s, hd_mem s⟩
    linear_combination -Complex.I * he
  have hconst : @inner ℂ (BoseFockSpace h) _ (d t) (d t) =
      @inner ℂ (BoseFockSpace h) _ (d 0) (d 0) :=
    is_const_of_deriv_eq_zero (fun s => (hnorm_deriv s).differentiableAt)
      (fun s => (hnorm_deriv s).deriv) t 0
  have hd0 : d 0 = 0 := by
    simp [d, u, v, φ, G, segalUnitaryGroup_zero]
  have hdt : d t = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    exact hconst.trans (by rw [hd0]; exact inner_zero_left (𝕜 := ℂ) (E := BoseFockSpace h) 0)
  exact sub_eq_zero.mp hdt

end CoherentStatesWeyl

section BisognanoWichmannMain

open PauliJordan (Position)

private theorem scalarFockNontrivial (m : ℝ) (hm : 0 < m) : Nontrivial (ScalarFockSpace m hm) :=
  segalFockNontrivial

attribute [local instance] scalarFockNontrivial segalFockNontrivial

private theorem segalLocalAlgebra_le_of_generators {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h] {K : Set h}
    {T : StarSubalgebra ℂ (BoseFockSpace h →L[ℂ] BoseFockSpace h)}
    (hT : IsClosed (T : Set (BoseFockSpace h →L[ℂ] BoseFockSpace h)))
    (hgen : ∀ v ∈ K, ∀ t : ℝ, ((segalUnitaryGroup v).U t).toClm ∈ T) :
    segalLocalAlgebra K ≤ T := by
  refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_) hT
  rintro _ ⟨v, hv, t, rfl⟩
  exact hgen v hv t

private theorem clm_map_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*}
    (s : Finset ι) (A : E →L[ℂ] E) (g : ι → E) :
    A (∑ i ∈ s, g i) = ∑ i ∈ s, A (g i) :=
  map_sum A g s

private theorem smul_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*}
    (s : Finset ι) (z : ℂ) (g : ι → E) :
    z • ∑ i ∈ s, g i = ∑ i ∈ s, z • g i :=
  Finset.smul_sum

private def expVecS (m : ℝ) (hm : 0 < m) (w : OneParticleSpace m hm) : ScalarFockSpace m hm :=
  expVec w

private theorem expVecS_zero (m : ℝ) (hm : 0 < m) :
    expVecS m hm 0 = vacuum (OneParticleSpace m hm) :=
  expVec_zero

private theorem continuous_expVecS (m : ℝ) (hm : 0 < m) : Continuous (expVecS m hm) :=
  continuous_expVec

private theorem secondQuantization_expVecS (m : ℝ) (hm : 0 < m)
    (T : OneParticleSpace m hm →ₗᵢ[ℂ] OneParticleSpace m hm) (w : OneParticleSpace m hm) :
    secondQuantization (OneParticleSpace m hm) T (expVecS m hm w) = expVecS m hm (T w) :=
  secondQuantization_expVec T w

private theorem lift_expVecS (m : ℝ) (hm : 0 < m)
    (Θ : AntiunitaryInvolution (OneParticleSpace m hm)) (w : OneParticleSpace m hm) :
    FockAntiunitary.lift (OneParticleSpace m hm) Θ (expVecS m hm w) = expVecS m hm (Θ.toFun w) :=
  lift_expVec Θ w

private def segalWeyl (m : ℝ) (hm : 0 < m) (f : OneParticleSpace m hm) (t : ℝ) :
    ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm :=
  ((segalUnitaryGroup f).U t).toClm

private theorem segalWeyl_expVecS (m : ℝ) (hm : 0 < m)
    (f w : OneParticleSpace m hm) (t : ℝ) :
    segalWeyl m hm f t (expVecS m hm w) =
      Complex.exp ((-(t ^ 2 / 2 * ‖f‖ ^ 2) : ℝ) + Complex.I * (t : ℂ) * inner ℂ f w) •
        expVecS m hm (w + (Complex.I * (t : ℂ)) • f) :=
  segalUnitaryGroup_expVec f w t

private theorem segalWeyl_star (m : ℝ) (hm : 0 < m) (f : OneParticleSpace m hm) (t : ℝ) :
    star (segalWeyl m hm f t) = segalWeyl m hm f (-t) :=
  segalUnitaryGroup_star (h := OneParticleSpace m hm) f t

private theorem differentiableAt_inner_expVecS (m : ℝ) (hm : 0 < m)
    {g : ℂ → OneParticleSpace m hm} {z₀ : ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hg : ∀ z ∈ U, DifferentiableAt ℂ g z)
    (v : ScalarFockSpace m hm) :
    DifferentiableAt ℂ (fun z => inner ℂ v (expVecS m hm (g z))) z₀ :=
  differentiableAt_inner_expVec hU hz₀ hg v

private def boostPoincare (s : ℝ) : PoincareCover := (0, xBoost s)

private theorem boostPoincare_mul (s t : ℝ) :
    boostPoincare s * boostPoincare t = boostPoincare (s + t) := by
  apply Prod.ext
  · change (0 : MinkowskiSpace) + lorentzAction (sl2c_to_lorentz (xBoost s)) 0 = 0
    simp [lorentzAction]
  · change xBoost s * xBoost t = xBoost (s + t)
    exact (xBoost_add s t).symm

private theorem boostPoincare_zero : boostPoincare 0 = 1 := by
  apply Prod.ext
  · rfl
  · exact xBoost_zero

private theorem continuousOn_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℂ} {S : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using continuousOn_const
  | insert a t ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem sum_fin_mul {α : Type*} [AddCommMonoid α] (n₁ n₂ : ℕ)
    (g : Fin n₁ → Fin n₂ → α) :
    ∑ i : Fin n₁, ∑ j : Fin n₂, g i j =
      ∑ k : Fin (n₁ * n₂),
        g ((finProdFinEquiv (m := n₁) (n := n₂)).symm k).1
          ((finProdFinEquiv (m := n₁) (n := n₂)).symm k).2 := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp (finProdFinEquiv (m := n₁) (n := n₂)).symm
    (fun ij : Fin n₁ × Fin n₂ => g ij.1 ij.2)).symm

def fockBoostGroup (m : ℝ) (hm : 0 < m) : StronglyContUnitaryGroup (ScalarFockSpace m hm) where
  U t :=
    { toClm := poincare m hm (boostPoincare (-2 * Real.pi * t))
      inner_preserving := fun x y =>
        secondQuantization_inner (OneParticleSpace m hm)
          (poincareOneParticle m hm (boostPoincare (-2 * Real.pi * t))) x y
      surjective := fun y => by
        refine ⟨poincare m hm (boostPoincare (2 * Real.pi * t)) y, ?_⟩
        have hmul : boostPoincare (-2 * Real.pi * t) * boostPoincare (2 * Real.pi * t) = 1 := by
          rw [boostPoincare_mul]
          have h0 : -2 * Real.pi * t + 2 * Real.pi * t = 0 := by ring
          rw [h0, boostPoincare_zero]
        have hm1 := congrArg (fun L : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm => L y)
          (poincare_mul m hm (boostPoincare (-2 * Real.pi * t))
            (boostPoincare (2 * Real.pi * t))).symm
        rw [hmul, poincare_one] at hm1
        exact hm1 }
  map_zero := by
    apply UnitaryOp.ext'
    ext x
    change poincare m hm (boostPoincare (-2 * Real.pi * 0)) x = x
    rw [mul_zero, boostPoincare_zero]
    exact congrArg (fun T : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm => T x)
      (poincare_one m hm)
  map_add s t := by
    ext x
    have hmul : boostPoincare (-2 * Real.pi * s) * boostPoincare (-2 * Real.pi * t) =
        boostPoincare (-2 * Real.pi * (s + t)) := by
      rw [boostPoincare_mul]
      congr 1
      ring
    have hm1 := congrArg (fun L : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm => L x)
      (poincare_mul m hm (boostPoincare (-2 * Real.pi * s)) (boostPoincare (-2 * Real.pi * t)))
    rw [hmul] at hm1
    exact hm1
  strong_continuity x :=
    (continuous_poincare m hm x).comp
      (continuous_const.prodMk (continuous_xBoost.comp (continuous_const.mul continuous_id)))

def fockBoostPVM (m : ℝ) (hm : 0 < m) : BorelPVM (ScalarFockSpace m hm) :=
  stoneSpectralPVMB (stonesEquivB.symm (fockBoostGroup m hm))

theorem stoneGroupB_fockBoostPVM (m : ℝ) (hm : 0 < m) :
    BorelPVM.stoneGroupB (fockBoostPVM m hm) = fockBoostGroup m hm := by
  change stonesEquivB (stonesEquivB.symm (fockBoostGroup m hm)) = fockBoostGroup m hm
  exact stonesEquivB.apply_symm_apply (fockBoostGroup m hm)

theorem fockBoostCalculus_unitary (m : ℝ) (hm : 0 < m) (t : ℝ) (x : ScalarFockSpace m hm) :
    (borelRealSpectralCalculus (fockBoostPVM m hm)).unitary t x =
      poincare m hm (0, xBoost (-2 * Real.pi * t)) x := by
  rw [borelRealSpectralCalculus_unitary_eq, stoneGroupB_fockBoostPVM]
  rfl

theorem fockBoostCalculus_unitary_vacuum (m : ℝ) (hm : 0 < m) (t : ℝ) :
    (borelRealSpectralCalculus (fockBoostPVM m hm)).unitary t
        (vacuum (OneParticleSpace m hm)) =
      vacuum (OneParticleSpace m hm) := by
  rw [fockBoostCalculus_unitary m hm t (vacuum (OneParticleSpace m hm))]
  exact secondQuantization_vacuum (h := OneParticleSpace m hm) _

theorem wedgeFockConj_comm_fockBoost (m : ℝ) (hm : 0 < m) (t : ℝ) (x : ScalarFockSpace m hm) :
    (wedgeFockConj m hm).toFun
        (((BorelPVM.stoneGroupB (fockBoostPVM m hm)).U t).toClm x) =
      ((BorelPVM.stoneGroupB (fockBoostPVM m hm)).U t).toClm
        ((wedgeFockConj m hm).toFun x) := by
  rw [stoneGroupB_fockBoostPVM]
  exact wedgeFockConj_comm_xBoost m hm (-2 * Real.pi * t) x

def compactWedgeGenerators (m : ℝ) (hm : 0 < m) :
    Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) :=
  {A | ∃ f : SchwartzSpace4, HasCompactSupport (f : Position → ℝ) ∧
    tsupport (f : Position → ℝ) ⊆ WithLp.toLp 2 '' rightRindlerWedge ∧
    ∃ t : ℝ, A = ((segalUnitaryGroup (massShellRestriction m hm f)).U t).toClm}

def compactWedgeAlg (m : ℝ) (hm : 0 < m) :
    StarSubalgebra ℂ (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) :=
  StarAlgebra.adjoin ℂ (compactWedgeGenerators m hm)

private theorem compactWedgeAlg_le_regionAlgebra (m : ℝ) (hm : 0 < m) :
    compactWedgeAlg m hm ≤ regionAlgebra m hm rightRindlerWedge := by
  refine StarAlgebra.adjoin_le ?_
  rintro A ⟨f, _, hW, t, rfl⟩
  refine FreeScalarLocalAlgebras.generator_mem m hm (WithLp.ofLp ⁻¹' rightRindlerWedge) f ?_ t
  intro x hx
  obtain ⟨y, hy, hyx⟩ := hW (subset_tsupport _ hx)
  rw [← hyx]
  exact hy

private theorem compactWedgeAlg_le_wedgeVN (m : ℝ) (hm : 0 < m) :
    (compactWedgeAlg m hm : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) ⊆
      (wedgeVN m hm : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) :=
  fun _ ha => le_bicommutantVN _ (compactWedgeAlg_le_regionAlgebra m hm ha)

private def HasWeylActionPair (m : ℝ) (hm : 0 < m)
    (A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → SchwartzSpace4),
    (∀ k, HasCompactSupport (f k : Position → ℝ) ∧
      tsupport (f k : Position → ℝ) ⊆ WithLp.toLp 2 '' rightRindlerWedge) ∧
    (∀ w : OneParticleSpace m hm,
      A (expVecS m hm w) = ∑ k : Fin n,
        (c k * Complex.exp ((-(‖massShellRestriction m hm (f k)‖ ^ 2 / 2) : ℝ) +
          Complex.I * inner ℂ (massShellRestriction m hm (f k)) w)) •
          expVecS m hm (w + Complex.I • massShellRestriction m hm (f k))) ∧
    (∀ w : OneParticleSpace m hm,
      (star A) (expVecS m hm w) = ∑ k : Fin n,
        ((starRingEnd ℂ) (c k) *
          Complex.exp ((-(‖massShellRestriction m hm (f k)‖ ^ 2 / 2) : ℝ) -
            Complex.I * inner ℂ (massShellRestriction m hm (f k)) w)) •
          expVecS m hm (w - Complex.I • massShellRestriction m hm (f k)))

private theorem hasWeylActionPair_one (m : ℝ) (hm : 0 < m) :
    HasWeylActionPair m hm (1 : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) := by
  refine ⟨1, fun _ => 1, fun _ => 0, fun _ => ⟨HasCompactSupport.zero, by simp⟩,
    fun w => ?_, fun w => ?_⟩
  · simp [massShellRestriction_zero]
  · simp [massShellRestriction_zero]

private theorem hasWeylActionPair_zero (m : ℝ) (hm : 0 < m) :
    HasWeylActionPair m hm (0 : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) :=
  ⟨0, Fin.elim0, Fin.elim0, fun k => k.elim0,
    fun _ => by simp only [Finset.univ_eq_empty, Finset.sum_empty]; rfl,
    fun _ => by simp only [star_zero, Finset.univ_eq_empty, Finset.sum_empty]; rfl⟩

private theorem hasWeylActionPair_add (m : ℝ) (hm : 0 < m)
    {A B : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm}
    (hA : HasWeylActionPair m hm A) (hB : HasWeylActionPair m hm B) :
    HasWeylActionPair m hm (A + B) := by
  rcases hA with ⟨n₁, c₁, f₁, hf₁, hA1, hA2⟩
  rcases hB with ⟨n₂, c₂, f₂, hf₂, hB1, hB2⟩
  let c : Fin (n₁ + n₂) → ℂ := fun k =>
    if h : k.1 < n₁ then c₁ ⟨k.1, h⟩ else c₂ ⟨k.1 - n₁, by omega⟩
  let f : Fin (n₁ + n₂) → SchwartzSpace4 := fun k =>
    if h : k.1 < n₁ then f₁ ⟨k.1, h⟩ else f₂ ⟨k.1 - n₁, by omega⟩
  have hcL (i : Fin n₁) : c (Fin.castAdd n₂ i) = c₁ i := by
    simp only [c, Fin.val_castAdd, i.2, ↓reduceDIte, Fin.eta]
  have hcR (j : Fin n₂) : c (Fin.natAdd n₁ j) = c₂ j := by
    simp only [c, Fin.val_natAdd, show ¬(n₁ + j.1 < n₁) by omega, ↓reduceDIte,
      Nat.add_sub_cancel_left, Fin.eta]
  have hfL (i : Fin n₁) : f (Fin.castAdd n₂ i) = f₁ i := by
    simp only [f, Fin.val_castAdd, i.2, ↓reduceDIte, Fin.eta]
  have hfR (j : Fin n₂) : f (Fin.natAdd n₁ j) = f₂ j := by
    simp only [f, Fin.val_natAdd, show ¬(n₁ + j.1 < n₁) by omega, ↓reduceDIte,
      Nat.add_sub_cancel_left, Fin.eta]
  refine ⟨n₁ + n₂, c, f, fun k => ?_, fun w => ?_, fun w => ?_⟩
  · by_cases hk : k.1 < n₁
    · simp only [f, hk, ↓reduceDIte]; exact hf₁ ⟨k.1, hk⟩
    · simp only [f, hk, ↓reduceDIte]; exact hf₂ ⟨k.1 - n₁, by omega⟩
  · change A (expVecS m hm w) + B (expVecS m hm w) = _
    rw [hA1 w, hB1 w, Fin.sum_univ_add]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ => by rw [hcL i, hfL i])
      (Finset.sum_congr rfl fun j _ => by rw [hcR j, hfR j])
  · rw [star_add]
    change (star A) (expVecS m hm w) + (star B) (expVecS m hm w) = _
    rw [hA2 w, hB2 w, Fin.sum_univ_add]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ => by rw [hcL i, hfL i])
      (Finset.sum_congr rfl fun j _ => by rw [hcR j, hfR j])

private theorem hasWeylActionPair_smul (m : ℝ) (hm : 0 < m) (z : ℂ)
    {A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm}
    (hA : HasWeylActionPair m hm A) :
    HasWeylActionPair m hm (z • A) := by
  rcases hA with ⟨n, c, f, hf, hA1, hA2⟩
  refine ⟨n, fun k => z * c k, f, hf, fun w => ?_, fun w => ?_⟩
  · change z • A (expVecS m hm w) = _
    rw [hA1 w, smul_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, mul_assoc]
  · rw [star_smul]
    change (starRingEnd ℂ) z • (star A) (expVecS m hm w) = _
    rw [hA2 w, smul_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, map_mul, mul_assoc]

private theorem hasWeylActionPair_star (m : ℝ) (hm : 0 < m)
    {A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm}
    (hA : HasWeylActionPair m hm A) :
    HasWeylActionPair m hm (star A) := by
  rcases hA with ⟨n, c, f, hf, hA1, hA2⟩
  refine ⟨n, fun k => (starRingEnd ℂ) (c k), fun k => -f k, fun k => ?_, fun w => ?_, fun w => ?_⟩
  · refine ⟨(hf k).1.neg, ?_⟩
    exact (tsupport_neg (f k : Position → ℝ)).subset.trans (hf k).2
  · rw [hA2 w]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [massShellRestriction_neg, norm_neg, inner_neg_left, smul_neg, sub_eq_add_neg, mul_neg,
      sub_eq_add_neg]
  · rw [star_star, hA1 w]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [starRingEnd_self_apply, massShellRestriction_neg, norm_neg, inner_neg_left,
      mul_neg, sub_neg_eq_add, smul_neg, sub_neg_eq_add]

private theorem norm_add_sq_half_complex {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] (u v : h) :
    ((-(‖u + v‖ ^ 2 / 2) : ℝ) : ℂ) - Complex.I * ((inner ℂ u v).im : ℂ) =
      ((-(‖u‖ ^ 2 / 2) : ℝ) : ℂ) + ((-(‖v‖ ^ 2 / 2) : ℝ) : ℂ) - inner ℂ u v := by
  have hre : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (inner ℂ u v).re := by
    have hsq (z : h) : (inner ℂ z z).re = ‖z‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      change ((‖z‖ : ℂ) ^ 2).re = ‖z‖ ^ 2
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [← hsq (u + v), inner_add_left, inner_add_right, inner_add_right,
      Complex.add_re, Complex.add_re, Complex.add_re, hsq u, hsq v]
    have hsym : (inner ℂ v u).re = (inner ℂ u v).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    rw [hsym]
    ring
  rw [hre]
  have hdec := Complex.re_add_im (inner ℂ u v)
  push_cast
  linear_combination -hdec

private theorem weyl_mul_coeff_add {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    (c₁ c₂ : ℂ) (u v w : h) :
    c₂ * Complex.exp ((-(‖v‖ ^ 2 / 2) : ℝ) + Complex.I * inner ℂ v w) *
      (c₁ * Complex.exp ((-(‖u‖ ^ 2 / 2) : ℝ) + Complex.I * inner ℂ u (w + Complex.I • v))) =
    c₁ * c₂ * Complex.exp (-Complex.I * ((inner ℂ u v).im : ℂ)) *
      Complex.exp ((-(‖u + v‖ ^ 2 / 2) : ℝ) + Complex.I * inner ℂ (u + v) w) := by
  have hid := norm_add_sq_half_complex u v
  have hi2 : Complex.I * (Complex.I * inner ℂ u v) = -inner ℂ u v := by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  have hexp : ((-(‖v‖ ^ 2 / 2) : ℝ) + Complex.I * inner ℂ v w) +
      ((-(‖u‖ ^ 2 / 2) : ℝ) + Complex.I * inner ℂ u (w + Complex.I • v)) =
      (-Complex.I * ((inner ℂ u v).im : ℂ)) +
      ((-(‖u + v‖ ^ 2 / 2) : ℝ) + Complex.I * inner ℂ (u + v) w) := by
    rw [inner_add_right, inner_smul_right, inner_add_left]
    linear_combination -hid + hi2
  calc c₂ * Complex.exp ((-(‖v‖ ^ 2 / 2) : ℝ) + Complex.I * inner ℂ v w) *
        (c₁ * Complex.exp ((-(‖u‖ ^ 2 / 2) : ℝ) + Complex.I * inner ℂ u (w + Complex.I • v)))
      = c₁ * c₂ * (Complex.exp ((-(‖v‖ ^ 2 / 2) : ℝ) + Complex.I * inner ℂ v w) *
          Complex.exp ((-(‖u‖ ^ 2 / 2) : ℝ) + Complex.I * inner ℂ u (w + Complex.I • v))) := by
        ring
    _ = c₁ * c₂ * Complex.exp (((-(‖v‖ ^ 2 / 2) : ℝ) + Complex.I * inner ℂ v w) +
          ((-(‖u‖ ^ 2 / 2) : ℝ) + Complex.I * inner ℂ u (w + Complex.I • v))) := by
        rw [← Complex.exp_add]
    _ = c₁ * c₂ * Complex.exp ((-Complex.I * ((inner ℂ u v).im : ℂ)) +
          ((-(‖u + v‖ ^ 2 / 2) : ℝ) + Complex.I * inner ℂ (u + v) w)) := by
        rw [hexp]
    _ = c₁ * c₂ * Complex.exp (-Complex.I * ((inner ℂ u v).im : ℂ)) *
          Complex.exp ((-(‖u + v‖ ^ 2 / 2) : ℝ) + Complex.I * inner ℂ (u + v) w) := by
        rw [Complex.exp_add]; ring

private theorem weyl_mul_coeff_sub {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    (c₁ c₂ : ℂ) (u v w : h) :
    (starRingEnd ℂ) c₁ * Complex.exp ((-(‖u‖ ^ 2 / 2) : ℝ) - Complex.I * inner ℂ u w) *
      ((starRingEnd ℂ) c₂ *
        Complex.exp ((-(‖v‖ ^ 2 / 2) : ℝ) - Complex.I * inner ℂ v (w - Complex.I • u))) =
    (starRingEnd ℂ) (c₁ * c₂ * Complex.exp (-Complex.I * ((inner ℂ u v).im : ℂ))) *
      Complex.exp ((-(‖u + v‖ ^ 2 / 2) : ℝ) - Complex.I * inner ℂ (u + v) w) := by
  have hid2 := norm_add_sq_half_complex v u
  rw [add_comm v u] at hid2
  have him_sym : (inner ℂ v u).im = -(inner ℂ u v).im := by
    rw [← inner_conj_symm, Complex.conj_im]
  rw [him_sym] at hid2
  have hi2 : Complex.I * (Complex.I * inner ℂ v u) = -inner ℂ v u := by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  have hexp : ((-(‖u‖ ^ 2 / 2) : ℝ) - Complex.I * inner ℂ u w) +
      ((-(‖v‖ ^ 2 / 2) : ℝ) - Complex.I * inner ℂ v (w - Complex.I • u)) =
      (Complex.I * ((inner ℂ u v).im : ℂ)) +
      ((-(‖u + v‖ ^ 2 / 2) : ℝ) - Complex.I * inner ℂ (u + v) w) := by
    rw [inner_sub_right, inner_smul_right, inner_add_left]
    push_cast at hid2 ⊢
    linear_combination -hid2 + hi2
  simp only [map_mul, ← Complex.exp_conj, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  calc (starRingEnd ℂ) c₁ * Complex.exp ((-(‖u‖ ^ 2 / 2) : ℝ) - Complex.I * inner ℂ u w) *
        ((starRingEnd ℂ) c₂ *
          Complex.exp ((-(‖v‖ ^ 2 / 2) : ℝ) - Complex.I * inner ℂ v (w - Complex.I • u)))
      = (starRingEnd ℂ) c₁ * (starRingEnd ℂ) c₂ *
          (Complex.exp ((-(‖u‖ ^ 2 / 2) : ℝ) - Complex.I * inner ℂ u w) *
            Complex.exp ((-(‖v‖ ^ 2 / 2) : ℝ) - Complex.I * inner ℂ v (w - Complex.I • u))) := by
        ring
    _ = (starRingEnd ℂ) c₁ * (starRingEnd ℂ) c₂ *
          Complex.exp (((-(‖u‖ ^ 2 / 2) : ℝ) - Complex.I * inner ℂ u w) +
            ((-(‖v‖ ^ 2 / 2) : ℝ) - Complex.I * inner ℂ v (w - Complex.I • u))) := by
        rw [← Complex.exp_add]
    _ = (starRingEnd ℂ) c₁ * (starRingEnd ℂ) c₂ *
          Complex.exp ((Complex.I * ((inner ℂ u v).im : ℂ)) +
            ((-(‖u + v‖ ^ 2 / 2) : ℝ) - Complex.I * inner ℂ (u + v) w)) := by
        rw [hexp]
    _ = (starRingEnd ℂ) c₁ * (starRingEnd ℂ) c₂ *
          Complex.exp (Complex.I * ((inner ℂ u v).im : ℂ)) *
          Complex.exp ((-(‖u + v‖ ^ 2 / 2) : ℝ) - Complex.I * inner ℂ (u + v) w) := by
        rw [Complex.exp_add]; ring

private theorem hasWeylActionPair_mul (m : ℝ) (hm : 0 < m)
    {A B : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm}
    (hA : HasWeylActionPair m hm A) (hB : HasWeylActionPair m hm B) :
    HasWeylActionPair m hm (A * B) := by
  rcases hA with ⟨n₁, c₁, f₁, hf₁, hA1, hA2⟩
  rcases hB with ⟨n₂, c₂, f₂, hf₂, hB1, hB2⟩
  let e := (finProdFinEquiv (m := n₁) (n := n₂)).symm
  let c' : Fin (n₁ * n₂) → ℂ := fun k =>
    c₁ (e k).1 * c₂ (e k).2 *
      Complex.exp (-Complex.I *
        ((inner ℂ (massShellRestriction m hm (f₁ (e k).1))
          (massShellRestriction m hm (f₂ (e k).2))).im : ℂ))
  let f' : Fin (n₁ * n₂) → SchwartzSpace4 := fun k => f₁ (e k).1 + f₂ (e k).2
  refine ⟨n₁ * n₂, c', f', fun k => ?_, fun w => ?_, fun w => ?_⟩
  · refine ⟨(hf₁ (e k).1).1.add (hf₂ (e k).2).1, ?_⟩
    exact (tsupport_add _ _).trans (Set.union_subset (hf₁ (e k).1).2 (hf₂ (e k).2).2)
  · change A (B (expVecS m hm w)) = _
    rw [hB1 w, clm_map_sum]
    have hstep (j : Fin n₂) :
        A ((c₂ j * Complex.exp ((-(‖massShellRestriction m hm (f₂ j)‖ ^ 2 / 2) : ℝ) +
            Complex.I * inner ℂ (massShellRestriction m hm (f₂ j)) w)) •
          expVecS m hm (w + Complex.I • massShellRestriction m hm (f₂ j))) =
        ∑ i : Fin n₁,
          (c₁ i * c₂ j *
            Complex.exp (-Complex.I *
              ((inner ℂ (massShellRestriction m hm (f₁ i))
                (massShellRestriction m hm (f₂ j))).im : ℂ)) *
            Complex.exp ((-(‖massShellRestriction m hm (f₁ i + f₂ j)‖ ^ 2 / 2) : ℝ) +
              Complex.I * inner ℂ (massShellRestriction m hm (f₁ i + f₂ j)) w)) •
            expVecS m hm (w + Complex.I • massShellRestriction m hm (f₁ i + f₂ j)) := by
      rw [map_smul, hA1, smul_finset_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, massShellRestriction_add, smul_add, ← add_assoc,
        weyl_mul_coeff_add (c₁ i) (c₂ j)
          (massShellRestriction m hm (f₁ i)) (massShellRestriction m hm (f₂ j)) w,
        add_right_comm w (Complex.I • massShellRestriction m hm (f₂ j))]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    exact sum_fin_mul n₁ n₂ fun i j =>
      (c₁ i * c₂ j *
        Complex.exp (-Complex.I *
          ((inner ℂ (massShellRestriction m hm (f₁ i))
            (massShellRestriction m hm (f₂ j))).im : ℂ)) *
        Complex.exp ((-(‖massShellRestriction m hm (f₁ i + f₂ j)‖ ^ 2 / 2) : ℝ) +
          Complex.I * inner ℂ (massShellRestriction m hm (f₁ i + f₂ j)) w)) •
        expVecS m hm (w + Complex.I • massShellRestriction m hm (f₁ i + f₂ j))
  · rw [star_mul]
    change (star B) ((star A) (expVecS m hm w)) = _
    rw [hA2 w, clm_map_sum]
    have hstep (i : Fin n₁) :
        (star B) (((starRingEnd ℂ) (c₁ i) *
            Complex.exp ((-(‖massShellRestriction m hm (f₁ i)‖ ^ 2 / 2) : ℝ) -
              Complex.I * inner ℂ (massShellRestriction m hm (f₁ i)) w)) •
          expVecS m hm (w - Complex.I • massShellRestriction m hm (f₁ i))) =
        ∑ j : Fin n₂,
          ((starRingEnd ℂ) (c₁ i * c₂ j *
            Complex.exp (-Complex.I *
              ((inner ℂ (massShellRestriction m hm (f₁ i))
                (massShellRestriction m hm (f₂ j))).im : ℂ))) *
            Complex.exp ((-(‖massShellRestriction m hm (f₁ i + f₂ j)‖ ^ 2 / 2) : ℝ) -
              Complex.I * inner ℂ (massShellRestriction m hm (f₁ i + f₂ j)) w)) •
            expVecS m hm (w - Complex.I • massShellRestriction m hm (f₁ i + f₂ j)) := by
      rw [map_smul, hB2, smul_finset_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, massShellRestriction_add, smul_add, ← sub_sub,
        weyl_mul_coeff_sub (c₁ i) (c₂ j)
          (massShellRestriction m hm (f₁ i)) (massShellRestriction m hm (f₂ j)) w]
    simp_rw [hstep]
    exact sum_fin_mul n₁ n₂ fun i j =>
      ((starRingEnd ℂ) (c₁ i * c₂ j *
        Complex.exp (-Complex.I *
          ((inner ℂ (massShellRestriction m hm (f₁ i))
            (massShellRestriction m hm (f₂ j))).im : ℂ))) *
        Complex.exp ((-(‖massShellRestriction m hm (f₁ i + f₂ j)‖ ^ 2 / 2) : ℝ) -
          Complex.I * inner ℂ (massShellRestriction m hm (f₁ i + f₂ j)) w)) •
        expVecS m hm (w - Complex.I • massShellRestriction m hm (f₁ i + f₂ j))

private theorem hasWeylActionPair_generator (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (hsupp : HasCompactSupport (f : Position → ℝ))
    (hW : tsupport (f : Position → ℝ) ⊆ WithLp.toLp 2 '' rightRindlerWedge) (t : ℝ) :
    HasWeylActionPair m hm (segalWeyl m hm (massShellRestriction m hm f) t) := by
  refine ⟨1, fun _ => 1, fun _ => t • f, fun _ => ?_, fun w => ?_, fun w => ?_⟩
  · refine ⟨hsupp.smul_left, ?_⟩
    exact (tsupport_smul_subset_right (fun _ : Position => t) (f : Position → ℝ)).trans hW
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul,
      massShellRestriction_smul]
    rw [segalWeyl_expVecS m hm (massShellRestriction m hm f) w t,
      norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_smul_left, Complex.conj_ofReal, smul_smul]
    congr 2
    · congr 1
      · push_cast; ring
      · ring
  · rw [segalWeyl_star]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, map_one, one_mul,
      massShellRestriction_smul]
    rw [segalWeyl_expVecS m hm (massShellRestriction m hm f) w (-t),
      norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_smul_left, Complex.conj_ofReal, smul_smul, sub_eq_add_neg, sub_eq_add_neg, ← neg_smul]
    congr 2
    · congr 1
      · push_cast; ring
      · push_cast; ring
    · congr 2; push_cast; ring

private theorem compactWedgeAlg_hasWeylActionPair (m : ℝ) (hm : 0 < m)
    {a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm} (ha : a ∈ compactWedgeAlg m hm) :
    HasWeylActionPair m hm a := by
  let S : StarSubalgebra ℂ (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) :=
    { carrier := {A | HasWeylActionPair m hm A}
      mul_mem' := fun h1 h2 => hasWeylActionPair_mul m hm h1 h2
      one_mem' := hasWeylActionPair_one m hm
      add_mem' := fun h1 h2 => hasWeylActionPair_add m hm h1 h2
      zero_mem' := hasWeylActionPair_zero m hm
      algebraMap_mem' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact hasWeylActionPair_smul m hm c (hasWeylActionPair_one m hm)
      star_mem' := fun h1 => hasWeylActionPair_star m hm h1 }
  have hle : compactWedgeAlg m hm ≤ S := by
    refine StarAlgebra.adjoin_le ?_
    rintro A ⟨f, hsupp, hW, t, rfl⟩
    exact hasWeylActionPair_generator m hm f hsupp hW t
  exact hle ha

theorem compactWedge_mem_halfGraph (m : ℝ) (hm : 0 < m)
    {a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm} (ha : a ∈ compactWedgeAlg m hm) :
    (a (vacuum (OneParticleSpace m hm)),
      (wedgeFockConj m hm).toFun ((star a) (vacuum (OneParticleSpace m hm)))) ∈
      (borelRealSpectralCalculus (fockBoostPVM m hm)).halfGraph := by
  obtain ⟨n, c, f, hf, hA1, hA2⟩ := compactWedgeAlg_hasWeylActionPair m hm ha
  let Ω := vacuum (OneParticleSpace m hm)
  let F : ℂ → ScalarFockSpace m hm := fun z =>
    ∑ k : Fin n, (c k * Complex.exp ((-(‖massShellRestriction m hm (f k)‖ ^ 2 / 2) : ℝ))) •
      expVecS m hm (Complex.I • oneParticleWedgeStrip m hm (f k) (hf k).1 (hf k).2 z)
  refine halfGraph_of_weak_strip (fockBoostPVM m hm) (F := F) ?_ ?_ ?_ ?_
  · intro v
    have hfun : (fun z => inner ℂ v (F z)) = fun z =>
        ∑ k : Fin n, (c k * Complex.exp ((-(‖massShellRestriction m hm (f k)‖ ^ 2 / 2) : ℝ))) *
          inner ℂ v
            (expVecS m hm (Complex.I • oneParticleWedgeStrip m hm (f k) (hf k).1 (hf k).2 z)) := by
      funext z
      dsimp only [F]
      rw [inner_sum (𝕜 := ℂ)]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact inner_smul_right _ _ _
    rw [hfun]
    refine continuousOn_sum_finset _ fun k _ => ?_
    refine continuousOn_const.mul ?_
    have h1 := (continuousOn_oneParticleWedgeStrip m hm (f k) (hf k).1 (hf k).2).const_smul
      Complex.I
    have h2 := (continuous_expVecS m hm).comp_continuousOn h1
    exact continuousOn_const.inner h2
  · intro v z hz0 hzp
    have hfun : (fun w => inner ℂ v (F w)) = fun w =>
        ∑ k : Fin n, (c k * Complex.exp ((-(‖massShellRestriction m hm (f k)‖ ^ 2 / 2) : ℝ))) *
          inner ℂ v
            (expVecS m hm (Complex.I • oneParticleWedgeStrip m hm (f k) (hf k).1 (hf k).2 w)) := by
      funext w
      dsimp only [F]
      rw [inner_sum (𝕜 := ℂ)]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact inner_smul_right _ _ _
    rw [hfun]
    let U : Set ℂ := {w : ℂ | 0 < w.im} ∩ {w : ℂ | w.im < Real.pi}
    have hUopen : IsOpen U :=
      (isOpen_lt (continuous_const : Continuous fun _ : ℂ => (0 : ℝ)) Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im (continuous_const : Continuous fun _ : ℂ => Real.pi))
    refine DifferentiableAt.fun_sum fun k _ => ?_
    refine DifferentiableAt.const_mul ?_ _
    refine differentiableAt_inner_expVecS m hm hUopen ⟨hz0, hzp⟩ (fun w hw => ?_) v
    exact (differentiableAt_oneParticleWedgeStrip m hm (f k) (hf k).1 (hf k).2 hw.1 hw.2).const_smul
      Complex.I
  · intro σ
    rw [fockBoostCalculus_unitary]
    have hneg : -2 * Real.pi * (-σ / (2 * Real.pi)) = σ := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi]
    rw [hneg]
    have ha0 : a Ω = ∑ k : Fin n,
        (c k * Complex.exp ((-(‖massShellRestriction m hm (f k)‖ ^ 2 / 2) : ℝ))) •
          expVecS m hm (Complex.I • massShellRestriction m hm (f k)) := by
      change a (vacuum (OneParticleSpace m hm)) = _
      rw [← expVecS_zero m hm, hA1 0]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_zero_right (𝕜 := ℂ), mul_zero, add_zero, zero_add]
    rw [ha0, clm_map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
    change _ = _ • secondQuantization _ (poincareOneParticle m hm (0, xBoost σ))
      (expVecS m hm (Complex.I • massShellRestriction m hm (f k)))
    rw [secondQuantization_expVecS, map_smul, oneParticleWedgeStrip_real]
    rfl
  · have hstar0 : (star a) Ω = ∑ k : Fin n,
        ((starRingEnd ℂ) (c k) *
          Complex.exp ((-(‖massShellRestriction m hm (f k)‖ ^ 2 / 2) : ℝ))) •
          expVecS m hm (-(Complex.I • massShellRestriction m hm (f k))) := by
      change (star a) (vacuum (OneParticleSpace m hm)) = _
      rw [← expVecS_zero m hm, hA2 0]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_zero_right (𝕜 := ℂ), mul_zero, sub_zero, zero_sub]
    rw [hstar0]
    change F ((Real.pi : ℂ) * Complex.I) =
      (antiunitaryEquiv (wedgeFockConj m hm)) _
    have hmap : (antiunitaryEquiv (wedgeFockConj m hm))
        (∑ k : Fin n, ((starRingEnd ℂ) (c k) *
          Complex.exp ((-(‖massShellRestriction m hm (f k)‖ ^ 2 / 2) : ℝ))) •
          expVecS m hm (-(Complex.I • massShellRestriction m hm (f k)))) =
        ∑ k : Fin n, (antiunitaryEquiv (wedgeFockConj m hm))
          (((starRingEnd ℂ) (c k) *
            Complex.exp ((-(‖massShellRestriction m hm (f k)‖ ^ 2 / 2) : ℝ))) •
            expVecS m hm (-(Complex.I • massShellRestriction m hm (f k)))) :=
      map_sum (antiunitaryEquiv (wedgeFockConj m hm)) _ _
    rw [hmap]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smulₛₗ]
    change _ = ((starRingEnd ℂ) ((starRingEnd ℂ) (c k) *
        Complex.exp ((-(‖massShellRestriction m hm (f k)‖ ^ 2 / 2) : ℝ)))) •
      FockAntiunitary.lift _ (wedgeOneParticleConj m hm)
        (expVecS m hm (-(Complex.I • massShellRestriction m hm (f k))))
    rw [map_mul, starRingEnd_self_apply, ← Complex.exp_conj, Complex.conj_ofReal, lift_expVecS]
    have hJneg : (wedgeOneParticleConj m hm).toFun
        (-(Complex.I • massShellRestriction m hm (f k))) =
        Complex.I • (wedgeOneParticleConj m hm).toFun (massShellRestriction m hm (f k)) := by
      change (antiunitaryEquiv (wedgeOneParticleConj m hm))
        (-(Complex.I • massShellRestriction m hm (f k))) = _
      rw [map_neg, map_smulₛₗ, Complex.conj_I, neg_smul, neg_neg]
      rfl
    rw [hJneg, oneParticleWedgeStrip_pi]
    rfl

private theorem compactWedgeAlg_cyclic (m : ℝ) (hm : 0 < m) :
    Dense {x : ScalarFockSpace m hm | ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ compactWedgeAlg m hm ∧ x = a (vacuum (OneParticleSpace m hm))} := by
  let x₀ : MinkowskiSpace := ![0, 2, 0, 0]
  let B : Set MinkowskiSpace := Metric.ball x₀ (1 / 2)
  have hBopen : IsOpen B := Metric.isOpen_ball
  have hBne : B.Nonempty := ⟨x₀, Metric.mem_ball_self (by norm_num)⟩
  have hBsub : Metric.closedBall x₀ (1 / 2) ⊆ rightRindlerWedge := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have h0 : |y 0| ≤ 1 / 2 := by
      have h := (norm_le_pi_norm (y - x₀) 0).trans hy
      simpa [x₀, Real.norm_eq_abs] using h
    have h1 : |y 1 - 2| ≤ 1 / 2 := by
      have h := (norm_le_pi_norm (y - x₀) 1).trans hy
      simpa [x₀, Real.norm_eq_abs] using h
    change |y 0| < y 1
    linarith [(abs_le.mp h1).1]
  have hle : regionAlgebra m hm B ≤ (compactWedgeAlg m hm).topologicalClosure := by
    refine segalLocalAlgebra_le_of_generators (h := OneParticleSpace m hm)
      (T := (compactWedgeAlg m hm).topologicalClosure)
      (StarSubalgebra.isClosed_topologicalClosure (compactWedgeAlg m hm)) ?_
    rintro _ ⟨f, hf, rfl⟩ t
    have hts_sub : tsupport (f : Position → ℝ) ⊆
        WithLp.ofLp ⁻¹' (Metric.closedBall x₀ (1 / 2)) := by
      refine closure_minimal (hf.trans (Set.preimage_mono Metric.ball_subset_closedBall)) ?_
      exact Metric.isClosed_closedBall.preimage (PiLp.continuous_ofLp 2 (fun _ : Fin 4 => ℝ))
    have hcomp_cb : IsCompact (WithLp.ofLp ⁻¹' (Metric.closedBall x₀ (1 / 2)) : Set Position) := by
      have heq : (WithLp.ofLp ⁻¹' (Metric.closedBall x₀ (1 / 2)) : Set Position) =
          WithLp.toLp 2 '' Metric.closedBall x₀ (1 / 2) := by
        ext p
        constructor
        · intro hp; exact ⟨WithLp.ofLp p, hp, rfl⟩
        · rintro ⟨q, hq, rfl⟩; exact hq
      rw [heq]
      exact (isCompact_closedBall x₀ (1 / 2)).image (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ))
    have hsupp : HasCompactSupport (f : Position → ℝ) :=
      HasCompactSupport.of_support_subset_isCompact hcomp_cb ((subset_tsupport _).trans hts_sub)
    have hW : tsupport (f : Position → ℝ) ⊆ WithLp.toLp 2 '' rightRindlerWedge := by
      intro p hp
      exact ⟨WithLp.ofLp p, hBsub (hts_sub hp), rfl⟩
    exact StarSubalgebra.le_topologicalClosure (compactWedgeAlg m hm)
      (StarAlgebra.subset_adjoin ℂ (compactWedgeGenerators m hm) ⟨f, hsupp, hW, t, rfl⟩)
  have hd := local_reeh_schlieder (m := m) (hm := hm) hBopen hBne
  rw [dense_iff_closure_eq]
  ext ψ
  simp only [Set.mem_univ, iff_true]
  have hsub_cl : Set.range (VacuumAlgebraCyclicity.evaluation (regionAlgebra m hm B)
        (vacuum (OneParticleSpace m hm))) ⊆
      closure {x : ScalarFockSpace m hm | ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ compactWedgeAlg m hm ∧ x = a (vacuum (OneParticleSpace m hm))} := by
    rintro _ ⟨a, rfl⟩
    have ha_cl : (a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) ∈
        closure (compactWedgeAlg m hm : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) :=
      hle a.property
    have hcont : Continuous (fun T : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm =>
        T (vacuum (OneParticleSpace m hm))) :=
      (ContinuousLinearMap.apply ℂ (ScalarFockSpace m hm)
        (vacuum (OneParticleSpace m hm))).continuous
    have hmem := image_closure_subset_closure_image hcont ⟨a.val, ha_cl, rfl⟩
    refine closure_mono ?_ hmem
    rintro _ ⟨T, hT, rfl⟩
    exact ⟨T, hT, rfl⟩
  have h1 : closure (Set.range (VacuumAlgebraCyclicity.evaluation (regionAlgebra m hm B)
        (vacuum (OneParticleSpace m hm)))) ⊆
      closure {x : ScalarFockSpace m hm | ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ compactWedgeAlg m hm ∧ x = a (vacuum (OneParticleSpace m hm))} :=
    closure_minimal hsub_cl isClosed_closure
  rw [hd.closure_eq] at h1
  exact h1 (Set.mem_univ ψ)

private def wedgeRealSubspace (m : ℝ) (hm : 0 < m) : Submodule ℝ (ScalarFockSpace m hm) :=
  ({ carrier := {x | ∃ a ∈ compactWedgeAlg m hm, star a = a ∧
      x = a (vacuum (OneParticleSpace m hm))}
     add_mem' := by
       rintro _ _ ⟨a, ha, hsa, rfl⟩ ⟨b, hb, hsb, rfl⟩
       exact ⟨a + b, add_mem ha hb, by rw [star_add, hsa, hsb], rfl⟩
     zero_mem' := ⟨0, zero_mem _, star_zero _, rfl⟩
     smul_mem' := by
       rintro r _ ⟨a, ha, hsa, rfl⟩
       refine ⟨(r : ℂ) • a, (compactWedgeAlg m hm).smul_mem ha (r : ℂ), ?_, ?_⟩
       · rw [star_smul, Complex.star_def, Complex.conj_ofReal, hsa]
       · change r • a _ = ((r : ℂ) • a) _
         exact (Complex.coe_smul r (a _)).symm } :
    Submodule ℝ (ScalarFockSpace m hm)).topologicalClosure

private def poincareHomeo (g : PoincareCover) : Position ≃ₜ Position where
  toEquiv := poincarePositionEquiv g
  continuous_toFun := by
    have hL : Continuous (fun x : Position =>
        (sl2c_to_lorentz g.2).val.mulVec (WithLp.ofLp x) + g.1) :=
      ((sl2c_to_lorentz g.2).val.mulVecLin.toContinuousLinearMap.continuous.comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin 4 => ℝ))).add continuous_const
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp hL
  continuous_invFun := by
    have hL : Continuous (fun x : Position =>
        ((sl2c_to_lorentz g.2)⁻¹).val.mulVec (WithLp.ofLp x - g.1)) :=
      ((sl2c_to_lorentz g.2)⁻¹.val.mulVecLin.toContinuousLinearMap.continuous.comp
        ((PiLp.continuous_ofLp 2 (fun _ : Fin 4 => ℝ)).sub continuous_const))
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp hL

private theorem poincare_conj_compactWedgeAlg (m : ℝ) (hm : 0 < m) (s : ℝ)
    {a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm} (ha : a ∈ compactWedgeAlg m hm) :
    (poincareFockEquiv m hm (0, xBoost s)).conjStarAlgEquiv a ∈ compactWedgeAlg m hm := by
  let g : PoincareCover := (0, xBoost s)
  let e := (poincareFockEquiv m hm g).conjStarAlgEquiv
  have hgen : e '' compactWedgeGenerators m hm ⊆ compactWedgeGenerators m hm := by
    rintro _ ⟨A, ⟨f, hsupp, hW, t, rfl⟩, rfl⟩
    have hconj : e (((segalUnitaryGroup (massShellRestriction m hm f)).U t).toClm) =
        ((segalUnitaryGroup (massShellRestriction m hm (poincareActTestFn g f))).U t).toClm := by
      have h1 := secondQuantizationEquiv_conj_segalUnitaryGroup (h := OneParticleSpace m hm)
        (poincareOneParticleEquiv m hm g) (massShellRestriction m hm f) t
      change (secondQuantizationEquiv (poincareOneParticleEquiv m hm g)).conjStarAlgEquiv
        (((segalUnitaryGroup (massShellRestriction m hm f)).U t).toClm) = _
      rw [h1, poincareOneParticleEquiv_apply, poincareOneParticle_restriction]
    refine ⟨poincareActTestFn g f, ?_, ?_, t, hconj⟩
    · have hfun : (poincareActTestFn g f : Position → ℝ) = fun x => f ((poincareHomeo g).symm x) :=
        rfl
      rw [hfun]
      exact hsupp.comp_homeomorph (poincareHomeo g).symm
    · have hts_eq : tsupport (poincareActTestFn g f : Position → ℝ) =
          (poincareHomeo g).symm ⁻¹' tsupport (f : Position → ℝ) := by
        have hsup : Function.support (poincareActTestFn g f : Position → ℝ) =
            (poincareHomeo g).symm ⁻¹' Function.support (f : Position → ℝ) := by
          ext x; rfl
        rw [tsupport, tsupport, hsup, (poincareHomeo g).symm.preimage_closure]
      intro x hx
      rw [hts_eq, Set.mem_preimage] at hx
      obtain ⟨y, hy, hyx⟩ := hW hx
      have hact : WithLp.ofLp x ∈ poincareActOnRegion g rightRindlerWedge := by
        refine ⟨y, hy, ?_⟩
        have h1 := congrArg (poincareHomeo g) hyx
        rw [(poincareHomeo g).apply_symm_apply] at h1
        have h2 := congrArg WithLp.ofLp h1
        change (sl2c_to_lorentz g.2).val.mulVec y + 0 = WithLp.ofLp x at h2
        exact h2
      rw [poincareActOnRegion_xBoost_rightRindlerWedge] at hact
      exact ⟨WithLp.ofLp x, hact, rfl⟩
  have hle : (compactWedgeAlg m hm).map (e : _ →⋆ₐ[ℂ] _) ≤ compactWedgeAlg m hm := by
    rw [compactWedgeAlg, StarAlgHom.map_adjoin]
    exact StarAlgebra.adjoin_le (hgen.trans (StarAlgebra.subset_adjoin ℂ _))
  exact hle ⟨a, ha, rfl⟩

private theorem halfGraph_proj_Icc_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (E : BorelPVM H) {x y : H}
    (hxy : (x, y) ∈ (borelRealSpectralCalculus E).halfGraph) (n : ℕ) :
    (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm y =
      (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
        ((borelRealSpectralCalculus E).calculus (halfExponentialCutoff n) x) := by
  let D := borelRealSpectralCalculus E
  let P := (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
  have ht1 : Tendsto (fun k : ℕ => P (D.calculus (halfExponentialCutoff k) x)) atTop (𝓝 (P y)) :=
    (P.continuous.tendsto y).comp hxy
  have ht2 : Tendsto (fun k : ℕ => P (D.calculus (halfExponentialCutoff k) x)) atTop
      (𝓝 (P (D.calculus (halfExponentialCutoff n) x))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with k hk
    have h1 := BorelPVM.offDiagOpB_proj_left_of E (halfExponentialCutoff n)
      (halfExponentialCutoff n).continuous.measurable
      (halfExponentialCutoff n).norm_coe_le_norm measurableSet_Icc
      ((measurable_const.indicator measurableSet_Icc).mul
        (halfExponentialCutoff n).continuous.measurable)
      (fun r => by
        change ‖(Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) r *
          halfExponentialCutoff n r‖ ≤ ‖halfExponentialCutoff n‖
        by_cases hr : r ∈ Icc (-(n : ℝ)) n
        · rw [indicator_of_mem hr, one_mul]; exact (halfExponentialCutoff n).norm_coe_le_norm r
        · rw [indicator_of_notMem hr, zero_mul, norm_zero]; exact norm_nonneg _)
    have h2 := BorelPVM.offDiagOpB_proj_left_of E (halfExponentialCutoff k)
      (halfExponentialCutoff k).continuous.measurable
      (halfExponentialCutoff k).norm_coe_le_norm measurableSet_Icc
      ((measurable_const.indicator measurableSet_Icc).mul
        (halfExponentialCutoff k).continuous.measurable)
      (fun r => by
        change ‖(Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) r *
          halfExponentialCutoff k r‖ ≤ ‖halfExponentialCutoff k‖
        by_cases hr : r ∈ Icc (-(n : ℝ)) n
        · rw [indicator_of_mem hr, one_mul]; exact (halfExponentialCutoff k).norm_coe_le_norm r
        · rw [indicator_of_notMem hr, zero_mul, norm_zero]; exact norm_nonneg _)
    change ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm.comp
        (BorelPVM.offDiagOpB E (halfExponentialCutoff n)
          (halfExponentialCutoff n).continuous.measurable
          (halfExponentialCutoff n).norm_coe_le_norm)) x =
      ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm.comp
        (BorelPVM.offDiagOpB E (halfExponentialCutoff k)
          (halfExponentialCutoff k).continuous.measurable
          (halfExponentialCutoff k).norm_coe_le_norm)) x
    rw [h1, h2]
    refine congrArg (fun T : H →L[ℂ] H => T x) (BorelPVM.offDiagOpB_congr E (funext fun r => ?_)
      _ _ _ _)
    by_cases hr : r ∈ Icc (-(n : ℝ)) n
    · simp only [indicator_of_mem hr, one_mul]
      change (Real.exp (min (n : ℝ) r / 2) : ℂ) = (Real.exp (min (k : ℝ) r / 2) : ℂ)
      rw [min_eq_right hr.2, min_eq_right (hr.2.trans (Nat.cast_le.mpr hk))]
    · simp only [indicator_of_notMem hr, zero_mul]
  exact tendsto_nhds_unique ht1 ht2

private theorem proj_Icc_mem_halfGraph {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (E : BorelPVM H) (n : ℕ) (v : H) :
    ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm v,
      (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
        ((borelRealSpectralCalculus E).calculus (halfExponentialCutoff n) v)) ∈
      (borelRealSpectralCalculus E).halfGraph := by
  let S := Icc (-(n : ℝ)) n
  let P := (E.proj S measurableSet_Icc).toClm
  change Tendsto (fun k : ℕ =>
      (borelRealSpectralCalculus E).calculus (halfExponentialCutoff k) (P v))
    atTop (𝓝 (P ((borelRealSpectralCalculus E).calculus (halfExponentialCutoff n) v)))
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with k hk
  have h1 := BorelPVM.offDiagOpB_proj_left_of E (halfExponentialCutoff n)
    (halfExponentialCutoff n).continuous.measurable
    (halfExponentialCutoff n).norm_coe_le_norm measurableSet_Icc
    ((measurable_const.indicator measurableSet_Icc).mul
      (halfExponentialCutoff n).continuous.measurable)
    (fun r => by
      change ‖(Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) r *
        halfExponentialCutoff n r‖ ≤ ‖halfExponentialCutoff n‖
      by_cases hr : r ∈ Icc (-(n : ℝ)) n
      · rw [indicator_of_mem hr, one_mul]; exact (halfExponentialCutoff n).norm_coe_le_norm r
      · rw [indicator_of_notMem hr, zero_mul, norm_zero]; exact norm_nonneg _)
  have h2 := BorelPVM.offDiagOpB_proj_right_of E (halfExponentialCutoff k)
    (halfExponentialCutoff k).continuous.measurable
    (halfExponentialCutoff k).norm_coe_le_norm measurableSet_Icc
    ((measurable_const.indicator measurableSet_Icc).mul
      (halfExponentialCutoff k).continuous.measurable)
    (fun r => by
      change ‖(Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) r *
        halfExponentialCutoff k r‖ ≤ ‖halfExponentialCutoff k‖
      by_cases hr : r ∈ Icc (-(n : ℝ)) n
      · rw [indicator_of_mem hr, one_mul]; exact (halfExponentialCutoff k).norm_coe_le_norm r
      · rw [indicator_of_notMem hr, zero_mul, norm_zero]; exact norm_nonneg _)
  change ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm.comp
      (BorelPVM.offDiagOpB E (halfExponentialCutoff n)
        (halfExponentialCutoff n).continuous.measurable
        (halfExponentialCutoff n).norm_coe_le_norm)) v =
    ((BorelPVM.offDiagOpB E (halfExponentialCutoff k)
        (halfExponentialCutoff k).continuous.measurable
        (halfExponentialCutoff k).norm_coe_le_norm).comp
      (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm) v
  rw [h1, h2]
  refine congrArg (fun T : H →L[ℂ] H => T v) (BorelPVM.offDiagOpB_congr E (funext fun r => ?_)
    _ _ _ _)
  by_cases hr : r ∈ Icc (-(n : ℝ)) n
  · simp only [indicator_of_mem hr, one_mul]
    change (Real.exp (min (n : ℝ) r / 2) : ℂ) = (Real.exp (min (k : ℝ) r / 2) : ℂ)
    rw [min_eq_right hr.2, min_eq_right (hr.2.trans (Nat.cast_le.mpr hk))]
  · simp only [indicator_of_notMem hr, zero_mul]

private theorem wedgeRealSubspace_eq_standard (m : ℝ) (hm : 0 < m) :
    ∀ x : ScalarFockSpace m hm,
      (x, (wedgeFockConj m hm).toFun x) ∈
        (borelRealSpectralCalculus (fockBoostPVM m hm)).halfGraph →
      x ∈ wedgeRealSubspace m hm := by
  let E := fockBoostPVM m hm
  let D := borelRealSpectralCalculus E
  let J := wedgeFockConj m hm
  let K0 : Submodule ℝ (ScalarFockSpace m hm) :=
    { carrier := {x | ∃ a ∈ compactWedgeAlg m hm, star a = a ∧
        x = a (vacuum (OneParticleSpace m hm))}
      add_mem' := by
        rintro _ _ ⟨a, ha, hsa, rfl⟩ ⟨b, hb, hsb, rfl⟩
        exact ⟨a + b, add_mem ha hb, by rw [star_add, hsa, hsb], rfl⟩
      zero_mem' := ⟨0, zero_mem _, star_zero _, rfl⟩
      smul_mem' := by
        rintro r _ ⟨a, ha, hsa, rfl⟩
        refine ⟨(r : ℂ) • a, (compactWedgeAlg m hm).smul_mem ha (r : ℂ), ?_, ?_⟩
        · rw [star_smul, Complex.star_def, Complex.conj_ofReal, hsa]
        · change r • a _ = ((r : ℂ) • a) _
          exact (Complex.coe_smul r (a _)).symm }
  have hKeq : wedgeRealSubspace m hm = K0.topologicalClosure := rfl
  refine longo_borchers_standard_subspace_eq E J (wedgeFockConj_comm_fockBoost m hm)
    (wedgeRealSubspace m hm) ?_ ?_ ?_ ?_
  · exact Submodule.isClosed_topologicalClosure _
  · intro x hx
    apply halfGraph_of_proj_Icc_eq E
    intro n
    let P := (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
    let T := D.calculus (halfExponentialCutoff n)
    have hclosed : IsClosed {y : ScalarFockSpace m hm | P (J.toFun y) = P (T y)} :=
      isClosed_eq (P.continuous.comp J.continuous) (P.continuous.comp T.continuous)
    have hsub : (K0 : Set (ScalarFockSpace m hm)) ⊆
        {y : ScalarFockSpace m hm | P (J.toFun y) = P (T y)} := by
      rintro _ ⟨a, ha, hsa, rfl⟩
      have hhg := compactWedge_mem_halfGraph m hm ha
      rw [hsa] at hhg
      exact halfGraph_proj_Icc_eq E hhg n
    exact closure_minimal hsub hclosed hx
  · intro t x hx
    have hcont : Continuous (fun y : ScalarFockSpace m hm => D.unitary t y) :=
      (D.unitary t).continuous
    have hsub : D.unitary t '' (K0 : Set (ScalarFockSpace m hm)) ⊆
        (K0 : Set (ScalarFockSpace m hm)) := by
      rintro _ ⟨_, ⟨a, ha, hsa, rfl⟩, rfl⟩
      let g : PoincareCover := boostPoincare (-2 * Real.pi * t)
      let b := (poincareFockEquiv m hm g).conjStarAlgEquiv a
      refine ⟨b, poincare_conj_compactWedgeAlg m hm (-2 * Real.pi * t) ha, ?_, ?_⟩
      · dsimp only [b]
        rw [← map_star, hsa]
      · rw [fockBoostCalculus_unitary]
        change poincare m hm g (a (vacuum _)) =
          poincare m hm g (a ((poincareFockEquiv m hm g).symm (vacuum _)))
        congr 2
        change vacuum (OneParticleSpace m hm) =
          secondQuantization _ (poincareOneParticleEquiv m hm g).symm.toLinearIsometry (vacuum _)
        exact (secondQuantization_vacuum (h := OneParticleSpace m hm) _).symm
    have hmem : D.unitary t x ∈ closure (D.unitary t '' (K0 : Set (ScalarFockSpace m hm))) :=
      image_closure_subset_closure_image hcont ⟨x, hx, rfl⟩
    exact closure_mono hsub hmem
  · rw [dense_iff_closure_eq]
    ext ψ
    simp only [Set.mem_univ, iff_true]
    have hsub : {x : ScalarFockSpace m hm | ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ compactWedgeAlg m hm ∧ x = a (vacuum (OneParticleSpace m hm))} ⊆
        {z : ScalarFockSpace m hm | ∃ u ∈ wedgeRealSubspace m hm, ∃ v ∈ wedgeRealSubspace m hm,
          z = u + Complex.I • v} := by
      rintro _ ⟨a, ha, rfl⟩
      let a₁ : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm := ((1 / 2 : ℂ)) • (a + star a)
      let a₂ : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm :=
        ((1 / (2 * Complex.I) : ℂ)) • (a - star a)
      have ha₁ : a₁ ∈ compactWedgeAlg m hm :=
        (compactWedgeAlg m hm).smul_mem (add_mem ha (star_mem ha)) _
      have ha₂ : a₂ ∈ compactWedgeAlg m hm :=
        (compactWedgeAlg m hm).smul_mem (sub_mem ha (star_mem ha)) _
      have hs₁ : star a₁ = a₁ := by
        dsimp only [a₁]
        rw [star_smul, star_add, star_star, add_comm]
        congr 1
        simp
      have hs₂ : star a₂ = a₂ := by
        dsimp only [a₂]
        rw [star_smul, star_sub, star_star, Complex.star_def]
        have hcoef : (starRingEnd ℂ) (1 / (2 * Complex.I)) = -(1 / (2 * Complex.I)) := by
          simp only [map_div₀, map_one, map_mul, map_ofNat, Complex.conj_I]
          ring
        rw [hcoef, neg_smul, ← smul_neg, neg_sub]
      refine ⟨a₁ (vacuum _), subset_closure ⟨a₁, ha₁, hs₁, rfl⟩,
        a₂ (vacuum _), subset_closure ⟨a₂, ha₂, hs₂, rfl⟩, ?_⟩
      have hdecomp : a = a₁ + Complex.I • a₂ := by
        dsimp only [a₁, a₂]
        ext v
        change a v = (1 / 2 : ℂ) • (a v + (star a) v) +
          Complex.I • ((1 / (2 * Complex.I) : ℂ) • (a v - (star a) v))
        simp only [smul_add, smul_sub, smul_smul]
        have hc1 : Complex.I * (1 / (2 * Complex.I)) = (1 / 2 : ℂ) := by
          field_simp [Complex.I_ne_zero]
        rw [hc1]
        have hhalf : (1 / 2 : ℂ) • a v + (1 / 2 : ℂ) • a v = a v := by
          rw [← add_smul]; norm_num
        calc a v = (1 / 2 : ℂ) • a v + (1 / 2 : ℂ) • a v := hhalf.symm
          _ = (1 / 2 : ℂ) • a v + (1 / 2 : ℂ) • (star a) v +
              ((1 / 2 : ℂ) • a v - (1 / 2 : ℂ) • (star a) v) := by abel
      rw [hdecomp]
      rfl
    have h1 := closure_mono hsub
    rw [(compactWedgeAlg_cyclic m hm).closure_eq] at h1
    exact h1 (Set.mem_univ ψ)

private theorem wedgeVN_mem_halfGraph (m : ℝ) (hm : 0 < m)
    {a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm} (ha : a ∈ wedgeVN m hm) :
    (a (vacuum (OneParticleSpace m hm)),
      (wedgeFockConj m hm).toFun ((star a) (vacuum (OneParticleSpace m hm)))) ∈
      (borelRealSpectralCalculus (fockBoostPVM m hm)).halfGraph := by
  let E := fockBoostPVM m hm
  let D := borelRealSpectralCalculus E
  let J := wedgeFockConj m hm
  let Ω := vacuum (OneParticleSpace m hm)
  have hpair_core : ∀ b ∈ compactWedgeAlg m hm, star b = b →
      inner ℂ (J.toFun ((star a) Ω)) (b Ω) = inner ℂ (a Ω) (J.toFun (b Ω)) := by
    intro b hb hsb
    let c := antiunitaryConj J b
    have hcL : c ∈ regionAlgebra m hm leftRindlerWedge := by
      have h1 := wedgeFockConj_regionAlgebra_right m hm
      have hmem : c ∈ antiunitaryConj J '' (regionAlgebra m hm rightRindlerWedge : Set _) :=
        ⟨b, compactWedgeAlg_le_regionAlgebra m hm hb, rfl⟩
      rw [h1] at hmem
      exact hmem
    have hsc : star c = c := by
      dsimp only [c]
      rw [← antiunitaryConj_star, hsb]
    have hccomm : c * a = a * c := by
      have hcc : c ∈ (wedgeVN m hm).commutant := by
        change c ∈ ((bicommutantVN (regionAlgebra m hm rightRindlerWedge)).commutant : Set _)
        rw [bicommutantVN_commutant]
        intro d hd
        have hloc := FreeScalarVacuumAlgebraNet.locality m hm rightRindlerWedge leftRindlerWedge
          leftRindlerWedge_subset_causalComplement ⟨d, hd⟩ ⟨c, hcL⟩
        have heq := congrArg (fun X : globalAlgebra m hm =>
          (X : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) hloc.eq
        simpa [embed_coe] using heq
      exact ((VonNeumannAlgebra.mem_commutant_iff.mp hcc) a ha).symm
    have hcΩ : c Ω = J.toFun (b Ω) := by
      change J.toFun (b (J.toFun Ω)) = J.toFun (b Ω)
      rw [wedgeFockConj_vacuum]
    have h1 : inner ℂ (J.toFun ((star a) Ω)) (b Ω) = inner ℂ (J.toFun (b Ω)) ((star a) Ω) := by
      have h := J.antiunitary ((star a) Ω) (J.toFun (b Ω))
      rwa [J.involution] at h
    rw [h1, ← hcΩ, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right a (c Ω) Ω]
    change inner ℂ ((a * c) Ω) Ω = inner ℂ (a Ω) (c Ω)
    rw [← hccomm]
    change inner ℂ (c (a Ω)) Ω = inner ℂ (a Ω) (c Ω)
    rw [← ContinuousLinearMap.adjoint_inner_right c (a Ω) Ω,
      ← ContinuousLinearMap.star_eq_adjoint, hsc]
  have hpair_K : ∀ y ∈ wedgeRealSubspace m hm,
      inner ℂ (J.toFun ((star a) Ω)) y = inner ℂ (a Ω) (J.toFun y) := by
    intro y hy
    have hcl : IsClosed {z : ScalarFockSpace m hm |
        inner ℂ (J.toFun ((star a) Ω)) z = inner ℂ (a Ω) (J.toFun z)} :=
      isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner J.continuous)
    exact closure_minimal (by rintro _ ⟨b, hb, hsb, rfl⟩; exact hpair_core b hb hsb) hcl hy
  apply halfGraph_of_proj_Icc_eq E
  intro n
  let S := Icc (-(n : ℝ)) n
  let P := (E.proj S measurableSet_Icc).toClm
  let T := D.calculus (halfExponentialCutoff n)
  apply ext_inner_right ℂ
  intro v
  let w := P v
  let S0 := J.toFun (P (T v))
  have hw_hg : (w, J.toFun S0) ∈ D.halfGraph := by
    dsimp only [S0]
    rw [J.involution]
    exact proj_Icc_mem_halfGraph E n v
  have hS0_hg : (S0, J.toFun w) ∈ D.halfGraph :=
    borel_halfGraph_symmetric E J (wedgeFockConj_comm_fockBoost m hm) hw_hg
  let y₁ : ScalarFockSpace m hm := w + S0
  let y₂ : ScalarFockSpace m hm := Complex.I • (w - S0)
  have hy₁_hg : (y₁, J.toFun y₁) ∈ D.halfGraph := by
    have hJy₁ : J.toFun y₁ = J.toFun w + J.toFun S0 := J.map_add w S0
    rw [hJy₁, add_comm (J.toFun w)]
    have hsum : Tendsto (fun k : ℕ =>
        D.calculus (halfExponentialCutoff k) w + D.calculus (halfExponentialCutoff k) S0)
        atTop (𝓝 (J.toFun S0 + J.toFun w)) := hw_hg.add hS0_hg
    refine hsum.congr fun k => ?_
    exact (map_add (D.calculus (halfExponentialCutoff k)) w S0).symm
  have hy₂_hg : (y₂, J.toFun y₂) ∈ D.halfGraph := by
    have hJy₂ : J.toFun y₂ = Complex.I • (J.toFun S0 - J.toFun w) := by
      change (antiunitaryEquiv J) (Complex.I • (w - S0)) = _
      rw [map_smulₛₗ, Complex.conj_I, map_sub, neg_smul, ← smul_neg, neg_sub]
      rfl
    rw [hJy₂]
    have hsub : Tendsto (fun k : ℕ =>
        Complex.I • (D.calculus (halfExponentialCutoff k) w -
          D.calculus (halfExponentialCutoff k) S0))
        atTop (𝓝 (Complex.I • (J.toFun S0 - J.toFun w))) :=
      (hw_hg.sub hS0_hg).const_smul Complex.I
    refine hsub.congr fun k => ?_
    rw [← map_sub, ← map_smul]
  have hy₁_K : y₁ ∈ wedgeRealSubspace m hm := wedgeRealSubspace_eq_standard m hm y₁ hy₁_hg
  have hy₂_K : y₂ ∈ wedgeRealSubspace m hm := wedgeRealSubspace_eq_standard m hm y₂ hy₂_hg
  have hw_dec : w = ((1 / 2 : ℂ)) • y₁ - ((Complex.I / 2 : ℂ)) • y₂ := by
    dsimp only [y₁, y₂]
    have hi : -(Complex.I / 2 : ℂ) * Complex.I = (1 / 2 : ℂ) := by
      linear_combination -(1 / 2 : ℂ) * Complex.I_sq
    rw [sub_eq_add_neg, ← neg_smul, smul_smul, hi, smul_add, smul_sub]
    have hhalf : (1 / 2 : ℂ) • w + (1 / 2 : ℂ) • w = w := by
      rw [← add_smul]
      norm_num
    calc w = (1 / 2 : ℂ) • w + (1 / 2 : ℂ) • w := hhalf.symm
      _ = (1 / 2 : ℂ) • w + (1 / 2 : ℂ) • S0 + ((1 / 2 : ℂ) • w - (1 / 2 : ℂ) • S0) := by abel
  have hPT_dec : P (T v) = ((1 / 2 : ℂ)) • J.toFun y₁ - ((Complex.I / 2 : ℂ)) • J.toFun y₂ := by
    have hJy₁ : J.toFun y₁ = J.toFun w + P (T v) := by
      dsimp only [y₁, S0]; rw [J.map_add, J.involution]
    have hJy₂ : J.toFun y₂ = Complex.I • (P (T v) - J.toFun w) := by
      change (antiunitaryEquiv J) (Complex.I • (w - S0)) = _
      rw [map_smulₛₗ, Complex.conj_I, map_sub, neg_smul, ← smul_neg, neg_sub]
      change Complex.I • (J.toFun S0 - J.toFun w) = _
      dsimp only [S0]; rw [J.involution]
    have hi : -(Complex.I / 2 : ℂ) * Complex.I = (1 / 2 : ℂ) := by
      linear_combination -(1 / 2 : ℂ) * Complex.I_sq
    rw [hJy₁, hJy₂, sub_eq_add_neg, ← neg_smul, smul_smul, hi, smul_add, smul_sub]
    have hhalf : (1 / 2 : ℂ) • P (T v) + (1 / 2 : ℂ) • P (T v) = P (T v) := by
      rw [← add_smul]; norm_num
    calc P (T v) = (1 / 2 : ℂ) • P (T v) + (1 / 2 : ℂ) • P (T v) := hhalf.symm
      _ = (1 / 2 : ℂ) • J.toFun w + (1 / 2 : ℂ) • P (T v) +
          ((1 / 2 : ℂ) • P (T v) - (1 / 2 : ℂ) • J.toFun w) := by abel
  have hL : inner ℂ (P (J.toFun ((star a) Ω))) v = inner ℂ (J.toFun ((star a) Ω)) w :=
    (E.proj S measurableSet_Icc).self_adjoint _ _
  have hTsa : star T = T := by
    have hst : star (halfExponentialCutoff n) = halfExponentialCutoff n := by
      ext r
      exact Complex.conj_ofReal _
    change star (D.calculus (halfExponentialCutoff n)) = D.calculus (halfExponentialCutoff n)
    rw [← map_star, hst]
  have hPcommT : P.comp T = T.comp P := by
    have h1 := BorelPVM.offDiagOpB_proj_left_of E (halfExponentialCutoff n)
      (halfExponentialCutoff n).continuous.measurable
      (halfExponentialCutoff n).norm_coe_le_norm measurableSet_Icc
      ((measurable_const.indicator measurableSet_Icc).mul
        (halfExponentialCutoff n).continuous.measurable)
      (fun r => by
        change ‖(Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) r *
          halfExponentialCutoff n r‖ ≤ ‖halfExponentialCutoff n‖
        by_cases hr : r ∈ Icc (-(n : ℝ)) n
        · rw [indicator_of_mem hr, one_mul]; exact (halfExponentialCutoff n).norm_coe_le_norm r
        · rw [indicator_of_notMem hr, zero_mul, norm_zero]; exact norm_nonneg _)
    have h2 := BorelPVM.offDiagOpB_proj_right_of E (halfExponentialCutoff n)
      (halfExponentialCutoff n).continuous.measurable
      (halfExponentialCutoff n).norm_coe_le_norm measurableSet_Icc
      ((measurable_const.indicator measurableSet_Icc).mul
        (halfExponentialCutoff n).continuous.measurable)
      (fun r => by
        change ‖(Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) r *
          halfExponentialCutoff n r‖ ≤ ‖halfExponentialCutoff n‖
        by_cases hr : r ∈ Icc (-(n : ℝ)) n
        · rw [indicator_of_mem hr, one_mul]; exact (halfExponentialCutoff n).norm_coe_le_norm r
        · rw [indicator_of_notMem hr, zero_mul, norm_zero]; exact norm_nonneg _)
    exact h1.trans h2.symm
  have hR : inner ℂ (P (T (a Ω))) v = inner ℂ (a Ω) (P (T v)) := by
    rw [(E.proj S measurableSet_Icc).self_adjoint (T (a Ω)) v]
    have hTadj : inner ℂ (T (a Ω)) (P v) = inner ℂ (a Ω) (T (P v)) := by
      have h := ContinuousLinearMap.adjoint_inner_left T (P v) (a Ω)
      rw [← ContinuousLinearMap.star_eq_adjoint, hTsa] at h
      exact h
    rw [hTadj]
    congr 1
    exact (congrArg (fun L : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm => L v) hPcommT).symm
  have hK1 := hpair_K y₁ hy₁_K
  have hK2 := hpair_K y₂ hy₂_K
  rw [hL, hR, hw_dec, hPT_dec, inner_sub_right, inner_sub_right,
    inner_smul_right (𝕜 := ℂ) _ y₁, inner_smul_right (𝕜 := ℂ) _ y₂,
    inner_smul_right (𝕜 := ℂ) _ (J.toFun y₁), inner_smul_right (𝕜 := ℂ) _ (J.toFun y₂),
    hK1, hK2]

private theorem wedge_tomita_graph (m : ℝ) (hm : 0 < m) :
    closure {p : ScalarFockSpace m hm × ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ wedgeVN m hm ∧
        p = (a (vacuum (OneParticleSpace m hm)), (star a) (vacuum (OneParticleSpace m hm)))} =
      {p | ∃ q : ScalarFockSpace m hm,
        (p.1, q) ∈ (borelRealSpectralCalculus (fockBoostPVM m hm)).halfGraph ∧
        p.2 = (antiunitaryEquiv (wedgeFockConj m hm)) q} := by
  let E := fockBoostPVM m hm
  let D := borelRealSpectralCalculus E
  let J := wedgeFockConj m hm
  let Ω : ScalarFockSpace m hm := vacuum (OneParticleSpace m hm)
  let G_alg : Set (ScalarFockSpace m hm × ScalarFockSpace m hm) :=
    closure {p | ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ wedgeVN m hm ∧ p = (a Ω, (star a) Ω)}
  let G_geo : Set (ScalarFockSpace m hm × ScalarFockSpace m hm) :=
    {p | ∃ q : ScalarFockSpace m hm, (p.1, q) ∈ D.halfGraph ∧ p.2 = (antiunitaryEquiv J) q}
  have hgeo_cl : IsClosed G_geo := by
    have heq : G_geo = ⋂ n : ℕ, {p : ScalarFockSpace m hm × ScalarFockSpace m hm |
        (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm (J.toFun p.2) =
        (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
          (D.calculus (halfExponentialCutoff n) p.1)} := by
      ext ⟨x, y⟩
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, G_geo]
      constructor
      · rintro ⟨q, hq, hy⟩ n
        have hJq : J.toFun y = q := by
          rw [hy]
          exact J.involution q
        rw [hJq]
        exact halfGraph_proj_Icc_eq E hq n
      · intro h
        exact ⟨J.toFun y, halfGraph_of_proj_Icc_eq E h, (J.involution y).symm⟩
    rw [heq]
    refine isClosed_iInter fun n => ?_
    exact isClosed_eq
      ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm.continuous.comp
        (J.continuous.comp continuous_snd))
      ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm.continuous.comp
        ((D.calculus (halfExponentialCutoff n)).continuous.comp continuous_fst))
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ hgeo_cl
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨J.toFun ((star a) Ω), wedgeVN_mem_halfGraph m hm ha, (J.involution _).symm⟩
  · rintro ⟨x, y⟩ ⟨q, hq, rfl⟩
    have hsym : (J.toFun q, J.toFun x) ∈ D.halfGraph := by
      have hq' : (x, J.toFun (J.toFun q)) ∈ D.halfGraph := by rwa [J.involution]
      exact borel_halfGraph_symmetric E J (wedgeFockConj_comm_fockBoost m hm) hq'
    let x₁ : ScalarFockSpace m hm := ((1 / 2 : ℂ)) • (x + J.toFun q)
    let x₂ : ScalarFockSpace m hm := ((1 / (2 * Complex.I) : ℂ)) • (x - J.toFun q)
    have hx₁_hg : (x₁, J.toFun x₁) ∈ D.halfGraph := by
      have hJx₁ : J.toFun x₁ = ((1 / 2 : ℂ)) • (q + J.toFun x) := by
        change (antiunitaryEquiv J) (((1 / 2 : ℂ)) • (x + J.toFun q)) = _
        rw [map_smulₛₗ, map_add]
        change (starRingEnd ℂ) (1 / 2 : ℂ) • (J.toFun x + J.toFun (J.toFun q)) = _
        have hhalf : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by
          simp only [map_div₀, map_one, map_ofNat]
        rw [hhalf, J.involution, add_comm]
      rw [hJx₁]
      have ht := (hq.add hsym).const_smul (1 / 2 : ℂ)
      refine ht.congr fun k => ?_
      rw [← map_add, ← map_smul]
    have hx₂_hg : (x₂, J.toFun x₂) ∈ D.halfGraph := by
      have hJx₂ : J.toFun x₂ = ((1 / (2 * Complex.I) : ℂ)) • (q - J.toFun x) := by
        change (antiunitaryEquiv J) (((1 / (2 * Complex.I) : ℂ)) • (x - J.toFun q)) = _
        rw [map_smulₛₗ, map_sub]
        change (starRingEnd ℂ) (1 / (2 * Complex.I)) • (J.toFun x - J.toFun (J.toFun q)) = _
        rw [J.involution]
        have hcoef : (starRingEnd ℂ) (1 / (2 * Complex.I)) = -(1 / (2 * Complex.I)) := by
          simp only [map_div₀, map_one, map_mul, map_ofNat, Complex.conj_I]; ring
        rw [hcoef, neg_smul, ← smul_neg, neg_sub]
      rw [hJx₂]
      have ht := (hq.sub hsym).const_smul (1 / (2 * Complex.I) : ℂ)
      refine ht.congr fun k => ?_
      rw [← map_sub, ← map_smul]
    have hx₁_K : x₁ ∈ wedgeRealSubspace m hm := wedgeRealSubspace_eq_standard m hm x₁ hx₁_hg
    have hx₂_K : x₂ ∈ wedgeRealSubspace m hm := wedgeRealSubspace_eq_standard m hm x₂ hx₂_hg
    have hdiag (u : ScalarFockSpace m hm) (hu : u ∈ wedgeRealSubspace m hm) :
        (u, u) ∈ G_alg := by
      have hcl : IsClosed {z : ScalarFockSpace m hm | (z, z) ∈ G_alg} :=
        isClosed_closure.preimage (continuous_id.prodMk continuous_id)
      refine closure_minimal ?_ hcl hu
      rintro _ ⟨b, hb, hsb, rfl⟩
      exact subset_closure ⟨b, compactWedgeAlg_le_wedgeVN m hm hb, by rw [hsb]⟩
    have himag (u : ScalarFockSpace m hm) (hu : u ∈ wedgeRealSubspace m hm) :
        (Complex.I • u, -Complex.I • u) ∈ G_alg := by
      have hcl : IsClosed {z : ScalarFockSpace m hm | (Complex.I • z, -Complex.I • z) ∈ G_alg} :=
        isClosed_closure.preimage ((continuous_const_smul Complex.I).prodMk
          (continuous_const_smul (-Complex.I)))
      refine closure_minimal ?_ hcl hu
      rintro _ ⟨b, hb, hsb, rfl⟩
      refine subset_closure ⟨Complex.I • b,
        (wedgeVN m hm).smul_mem (compactWedgeAlg_le_wedgeVN m hm hb) Complex.I, ?_⟩
      apply Prod.ext
      · rfl
      · change -Complex.I • b Ω = (star (Complex.I • b)) Ω
        rw [star_smul, Complex.star_def, Complex.conj_I, hsb]
        rfl
    have hadd_alg : ∀ p₁ ∈ G_alg, ∀ p₂ ∈ G_alg, p₁ + p₂ ∈ G_alg := by
      let G0 : Submodule ℝ (ScalarFockSpace m hm × ScalarFockSpace m hm) :=
        { carrier := {p | ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
            a ∈ wedgeVN m hm ∧ p = (a Ω, (star a) Ω)}
          add_mem' := by
            rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
            refine ⟨a + b, add_mem ha hb, ?_⟩
            apply Prod.ext
            · rfl
            · change (star a) Ω + (star b) Ω = (star (a + b)) Ω
              rw [star_add]
              rfl
          zero_mem' := by
            refine ⟨0, zero_mem _, ?_⟩
            apply Prod.ext
            · rfl
            · change (0 : ScalarFockSpace m hm) =
                (star (0 : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) Ω
              rw [star_zero]
              rfl
          smul_mem' := by
            rintro r _ ⟨a, ha, rfl⟩
            refine ⟨(r : ℂ) • a, (wedgeVN m hm).smul_mem ha (r : ℂ), ?_⟩
            apply Prod.ext
            · change r • a Ω = ((r : ℂ) • a) Ω
              exact (Complex.coe_smul r (a Ω)).symm
            · change r • (star a) Ω = (star ((r : ℂ) • a)) Ω
              rw [star_smul, Complex.star_def, Complex.conj_ofReal]
              exact (Complex.coe_smul r ((star a) Ω)).symm }
      intro p₁ hp₁ p₂ hp₂
      exact G0.topologicalClosure.add_mem hp₁ hp₂
    have hpair_eq : (x₁, x₁) + (Complex.I • x₂, -Complex.I • x₂) =
        (x, (antiunitaryEquiv J) q) := by
      have hc1 : (1 / 2 : ℂ) + Complex.I * (1 / (2 * Complex.I)) = 1 := by
        field_simp [Complex.I_ne_zero]; ring
      have hc2 : (1 / 2 : ℂ) - Complex.I * (1 / (2 * Complex.I)) = 0 := by
        field_simp [Complex.I_ne_zero]; ring
      apply Prod.ext
      · change x₁ + Complex.I • x₂ = x
        dsimp only [x₁, x₂]
        rw [smul_add, smul_smul, smul_sub]
        calc (1 / 2 : ℂ) • x + (1 / 2 : ℂ) • J.toFun q +
              ((Complex.I * (1 / (2 * Complex.I))) • x -
                (Complex.I * (1 / (2 * Complex.I))) • J.toFun q)
            = ((1 / 2 : ℂ) + Complex.I * (1 / (2 * Complex.I))) • x +
              ((1 / 2 : ℂ) - Complex.I * (1 / (2 * Complex.I))) • J.toFun q := by
              rw [add_smul, sub_smul]; abel
          _ = x := by rw [hc1, hc2, one_smul, zero_smul, add_zero]
      · change x₁ + -Complex.I • x₂ = J.toFun q
        dsimp only [x₁, x₂]
        rw [neg_smul, smul_add, smul_smul, smul_sub]
        calc (1 / 2 : ℂ) • x + (1 / 2 : ℂ) • J.toFun q +
              -((Complex.I * (1 / (2 * Complex.I))) • x -
                (Complex.I * (1 / (2 * Complex.I))) • J.toFun q)
            = ((1 / 2 : ℂ) - Complex.I * (1 / (2 * Complex.I))) • x +
              ((1 / 2 : ℂ) + Complex.I * (1 / (2 * Complex.I))) • J.toFun q := by
              rw [add_smul, sub_smul]; abel
          _ = J.toFun q := by rw [hc1, hc2, one_smul, zero_smul, zero_add]
    rw [← hpair_eq]
    exact hadd_alg _ (hdiag x₁ hx₁_K) _ (himag x₂ hx₂_K)

def wedgeStandardModularData (m : ℝ) (hm : 0 < m) :
    StandardModularData (ScalarFockSpace m hm) where
  M := wedgeVN m hm
  xi := vacuum (OneParticleSpace m hm)
  norm_xi := vacuum_norm (OneParticleSpace m hm)
  cyclic := by
    have hd := wedge_vacuum_cyclic m hm
    refine hd.mono ?_
    rintro x ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfl⟩
  separating := wedge_vacuum_separating m hm
  D := borelRealSpectralCalculus (fockBoostPVM m hm)
  J := antiunitaryEquiv (wedgeFockConj m hm)
  conjugation := (wedgeFockConj m hm).involution
  tomita_graph := wedge_tomita_graph m hm

theorem bisognano_wichmann_modular_conjugation (m : ℝ) (hm : 0 < m)
    (x : ScalarFockSpace m hm) :
    (wedgeStandardModularData m hm).J x =
      (FreeScalarCPT.operator m hm).toFun (poincare m hm ((0, xRotPi) : PoincareCover) x) :=
  wedgeFockConj_eq_cpt_comp_rotPi m hm x

theorem bisognano_wichmann_modular_flow (m : ℝ) (hm : 0 < m) (t : ℝ)
    (x : ScalarFockSpace m hm) :
    (wedgeStandardModularData m hm).D.unitary t x =
      poincare m hm (0, xBoost (-2 * Real.pi * t)) x :=
  fockBoostCalculus_unitary m hm t x

theorem bisognano_wichmann_wedge_haag_duality (m : ℝ) (hm : 0 < m) :
    ((wedgeVN m hm).commutant :
      Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) =
      (leftWedgeVN m hm : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) := by
  have h1 := jConjugate_image_eq_commutant (wedgeStandardModularData m hm)
  have h2 : (wedgeStandardModularData m hm).jConjugate =
      antiunitaryConj (wedgeFockConj m hm) := by
    funext a
    ext x
    rfl
  change ((wedgeStandardModularData m hm).M.commutant :
    Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) = _
  rw [← h1, h2]
  exact wedgeFockConj_wedgeVN m hm

theorem rindler_vacuum_kms_2pi (m : ℝ) (hm : 0 < m)
    {a b : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm}
    (ha : a ∈ wedgeVN m hm) (hb : b ∈ wedgeVN m hm) :
    ∃ F : ℂ → ℂ,
      ContinuousOn F {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 2 * Real.pi} ∧
      (∀ z : ℂ, 0 < z.im → z.im < 2 * Real.pi → DifferentiableAt ℂ F z) ∧
      (∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ 2 * Real.pi → ‖F z‖ ≤ C) ∧
      (∀ s : ℝ, F (s : ℂ) =
        inner ℂ (vacuum (OneParticleSpace m hm))
          (a (poincare m hm (0, xBoost s)
            (b (poincare m hm (0, xBoost (-s)) (vacuum (OneParticleSpace m hm))))))) ∧
      (∀ s : ℝ, F ((s : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        inner ℂ (vacuum (OneParticleSpace m hm))
          (poincare m hm (0, xBoost s)
            (b (poincare m hm (0, xBoost (-s)) (a (vacuum (OneParticleSpace m hm))))))) := by
  obtain ⟨F, hcont, hdiff, hbdd, hbot, htop⟩ :=
    borel_kms_strip_of_standardModularData (fockBoostPVM m hm) (wedgeFockConj m hm)
      (wedgeStandardModularData m hm) rfl rfl (wedgeFockConj_comm_fockBoost m hm)
      (fockBoostCalculus_unitary_vacuum m hm) ha hb
  refine ⟨F, hcont, hdiff, hbdd, fun s => ?_, fun s => ?_⟩
  · rw [hbot s]
    have h1 : -2 * Real.pi * (-s / (2 * Real.pi)) = s := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp [hpi]
    have h2 : -2 * Real.pi * (s / (2 * Real.pi)) = -s := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp [hpi]
    change inner ℂ _ (a ((wedgeStandardModularData m hm).D.unitary (-s / (2 * Real.pi))
      (b ((wedgeStandardModularData m hm).D.unitary (s / (2 * Real.pi)) _)))) = _
    rw [bisognano_wichmann_modular_flow, bisognano_wichmann_modular_flow, h1, h2]
    rfl
  · rw [htop s]
    have h1 : -2 * Real.pi * (-s / (2 * Real.pi)) = s := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp [hpi]
    have h2 : -2 * Real.pi * (s / (2 * Real.pi)) = -s := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp [hpi]
    change inner ℂ _ ((wedgeStandardModularData m hm).D.unitary (-s / (2 * Real.pi))
      (b ((wedgeStandardModularData m hm).D.unitary (s / (2 * Real.pi)) (a _)))) = _
    rw [bisognano_wichmann_modular_flow, bisognano_wichmann_modular_flow, h1, h2]
    rfl

theorem rindler_unruh_kms_temperature (m : ℝ) (hm : 0 < m)
    {ħ κ : ℝ} (hħ : 0 < ħ) (hκ : 0 < κ)
    {a b : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm}
    (ha : a ∈ wedgeVN m hm) (hb : b ∈ wedgeVN m hm) :
    ∃ βU : ℝ, 0 < βU ∧
      βU * PhysProof.ClausiusHorizon.unruhTemperature ħ κ = ħ ∧
      βU * κ = 2 * Real.pi ∧
      ∃ G : ℂ → ℂ,
        ContinuousOn G {z : ℂ | 0 ≤ z.im ∧ z.im ≤ βU} ∧
        (∀ z : ℂ, 0 < z.im → z.im < βU → DifferentiableAt ℂ G z) ∧
        (∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ βU → ‖G z‖ ≤ C) ∧
        (∀ τ : ℝ, G (τ : ℂ) =
          inner ℂ (vacuum (OneParticleSpace m hm))
            (a (poincare m hm (0, xBoost (κ * τ))
              (b (poincare m hm (0, xBoost (-(κ * τ))) (vacuum (OneParticleSpace m hm))))))) ∧
        (∀ τ : ℝ, G ((τ : ℂ) + (βU : ℂ) * Complex.I) =
          inner ℂ (vacuum (OneParticleSpace m hm))
            (poincare m hm (0, xBoost (κ * τ))
              (b (poincare m hm (0, xBoost (-(κ * τ)))
                (a (vacuum (OneParticleSpace m hm))))))) := by
  let βU : ℝ := 2 * Real.pi / κ
  have hβpos : 0 < βU := div_pos (by positivity) hκ
  have hβκ : βU * κ = 2 * Real.pi := div_mul_cancel₀ _ hκ.ne'
  have hβT : βU * PhysProof.ClausiusHorizon.unruhTemperature ħ κ = ħ := by
    dsimp only [βU, PhysProof.ClausiusHorizon.unruhTemperature]
    field_simp [hħ.ne', hκ.ne', Real.pi_pos.ne']
  refine ⟨βU, hβpos, hβT, hβκ, ?_⟩
  obtain ⟨F, hcont, hdiff, hbdd, hbot, htop⟩ := rindler_vacuum_kms_2pi m hm ha hb
  let G : ℂ → ℂ := fun z => F ((κ : ℂ) * z)
  have him (z : ℂ) : ((κ : ℂ) * z).im = κ * z.im := by
    simp [Complex.mul_im]
  refine ⟨G, ?_, ?_, ?_, ?_, ?_⟩
  · refine hcont.comp (continuous_const.mul continuous_id).continuousOn ?_
    intro z hz
    change 0 ≤ ((κ : ℂ) * z).im ∧ ((κ : ℂ) * z).im ≤ 2 * Real.pi
    rw [him]
    refine ⟨mul_nonneg hκ.le hz.1, ?_⟩
    have h1 := mul_le_mul_of_nonneg_left hz.2 hκ.le
    linarith [hβκ]
  · intro z hz0 hzβ
    have h1 : 0 < ((κ : ℂ) * z).im := by rw [him]; exact mul_pos hκ hz0
    have h2 : ((κ : ℂ) * z).im < 2 * Real.pi := by
      rw [him]
      have hlt := mul_lt_mul_of_pos_left hzβ hκ
      linarith [hβκ]
    exact (hdiff ((κ : ℂ) * z) h1 h2).comp z ((differentiableAt_id (x := z)).const_mul (κ : ℂ))
  · obtain ⟨C, hC⟩ := hbdd
    refine ⟨C, fun z hz0 hzβ => ?_⟩
    have h1 : 0 ≤ ((κ : ℂ) * z).im := by rw [him]; exact mul_nonneg hκ.le hz0
    have h2 : ((κ : ℂ) * z).im ≤ 2 * Real.pi := by
      rw [him]
      have hle := mul_le_mul_of_nonneg_left hzβ hκ.le
      linarith [hβκ]
    exact hC ((κ : ℂ) * z) h1 h2
  · intro τ
    dsimp only [G]
    rw [← Complex.ofReal_mul, hbot (κ * τ)]
  · intro τ
    dsimp only [G]
    have heq : (κ : ℂ) * ((τ : ℂ) + (βU : ℂ) * Complex.I) =
        ((κ * τ : ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
      have hβκC : (κ : ℂ) * (βU : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
        exact_mod_cast (mul_comm κ βU).trans hβκ
      push_cast at hβκC ⊢
      linear_combination Complex.I * hβκC
    rw [heq, htop (κ * τ)]

end BisognanoWichmannMain

section ConcreteWitnesses

open PauliJordan (Position)

theorem wedge_kms_nonconstant_witness :
    ∃ a b : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos,
      a ∈ wedgeVN 1 one_pos ∧ b ∈ wedgeVN 1 one_pos ∧
      inner ℂ (vacuum (OneParticleSpace 1 one_pos))
        ((a * b) (vacuum (OneParticleSpace 1 one_pos))) ≠
      inner ℂ (vacuum (OneParticleSpace 1 one_pos))
        ((b * a) (vacuum (OneParticleSpace 1 one_pos))) := by
  obtain ⟨f, g, hsf, hsg, -, -, -, him, -⟩ :=
    PhysProof.FreeScalarTimelikeNoncommutation.exists_disjoint_timelike_noncommuting 1 one_pos
  obtain ⟨Rf, hRf⟩ := hsf.isCompact.isBounded.subset_closedBall (0 : Position)
  obtain ⟨Rg, hRg⟩ := hsg.isCompact.isBounded.subset_closedBall (0 : Position)
  let R : ℝ := max (max Rf Rg) 0 + 1
  have hRpos : 0 < R := by dsimp [R]; positivity
  let shift : MinkowskiSpace := ![0, 3 * R, 0, 0]
  let gsh : PoincareCover := (shift, 1)
  let f' : SchwartzSpace4 := poincareActTestFn gsh f
  let g' : SchwartzSpace4 := poincareActTestFn gsh g
  have hsupp_in (h : SchwartzSpace4) (hRh : tsupport (h : Position → ℝ) ⊆ Metric.closedBall 0 R) :
      Function.support (poincareActTestFn gsh h : Position → ℝ) ⊆
        WithLp.ofLp ⁻¹' rightRindlerWedge := by
    intro x hx
    have hpre : (poincarePositionEquiv gsh).symm x ∈ Function.support (h : Position → ℝ) := hx
    have hball := hRh (subset_tsupport _ hpre)
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have hcoord (j : Fin 4) : |((poincarePositionEquiv gsh).symm x) j| ≤ R := by
      have h1 := (PiLp.norm_apply_le (p := (2 : ENNReal))
        ((poincarePositionEquiv gsh).symm x) j).trans hball
      simpa only [Real.norm_eq_abs] using h1
    have hval : WithLp.ofLp ((poincarePositionEquiv gsh).symm x) = WithLp.ofLp x - shift := by
      change ((sl2c_to_lorentz (1 : SL2C))⁻¹).val.mulVec (WithLp.ofLp x - shift) = _
      rw [map_one, inv_one, RestrictedLorentzGroup.one_val, Matrix.one_mulVec]
    have h0 : |WithLp.ofLp x 0| ≤ R := by
      have := hcoord 0
      change |WithLp.ofLp ((poincarePositionEquiv gsh).symm x) 0| ≤ R at this
      rw [hval] at this
      simpa [shift] using this
    have h1 : |WithLp.ofLp x 1 - 3 * R| ≤ R := by
      have := hcoord 1
      change |WithLp.ofLp ((poincarePositionEquiv gsh).symm x) 1| ≤ R at this
      rw [hval] at this
      simpa [shift] using this
    change |WithLp.ofLp x 0| < WithLp.ofLp x 1
    have hle := (abs_le.mp h1).1
    linarith
  have hRf' : tsupport (f : Position → ℝ) ⊆ Metric.closedBall (0 : Position) R :=
    hRf.trans (Metric.closedBall_subset_closedBall (by
      dsimp [R]; linarith [le_max_left Rf Rg, le_max_left (max Rf Rg) 0]))
  have hRg' : tsupport (g : Position → ℝ) ⊆ Metric.closedBall (0 : Position) R :=
    hRg.trans (Metric.closedBall_subset_closedBall (by
      dsimp [R]; linarith [le_max_right Rf Rg, le_max_left (max Rf Rg) 0]))
  let u := massShellRestriction 1 one_pos f'
  let v := massShellRestriction 1 one_pos g'
  have huv_im : 0 < (inner ℂ u v).im := by
    have hu : u = poincareOneParticle 1 one_pos gsh (massShellRestriction 1 one_pos f) :=
      (poincareOneParticle_restriction 1 one_pos gsh f).symm
    have hv : v = poincareOneParticle 1 one_pos gsh (massShellRestriction 1 one_pos g) :=
      (poincareOneParticle_restriction 1 one_pos gsh g).symm
    rw [hu, hv, (poincareOneParticle 1 one_pos gsh).inner_map_map]
    exact him
  let t : ℝ := Real.sqrt (Real.pi / (4 * (inner ℂ u v).im))
  have ht2 : t ^ 2 = Real.pi / (4 * (inner ℂ u v).im) :=
    Real.sq_sqrt (by positivity)
  let a := ((segalUnitaryGroup u).U t).toClm
  let b := ((segalUnitaryGroup v).U t).toClm
  have ha_mem : a ∈ wedgeVN 1 one_pos :=
    le_bicommutantVN _ (FreeScalarLocalAlgebras.generator_mem 1 one_pos
      (WithLp.ofLp ⁻¹' rightRindlerWedge) f' (hsupp_in f hRf') t)
  have hb_mem : b ∈ wedgeVN 1 one_pos :=
    le_bicommutantVN _ (FreeScalarLocalAlgebras.generator_mem 1 one_pos
      (WithLp.ofLp ⁻¹' rightRindlerWedge) g' (hsupp_in g hRg') t)
  refine ⟨a, b, ha_mem, hb_mem, ?_⟩
  have hvev (x y : OneParticleSpace 1 one_pos) :
      inner ℂ (vacuum (OneParticleSpace 1 one_pos))
        ((((segalUnitaryGroup x).U t).toClm * ((segalUnitaryGroup y).U t).toClm)
          (vacuum (OneParticleSpace 1 one_pos))) =
      Complex.exp ((-(t ^ 2 / 2 * ‖y‖ ^ 2) : ℝ) + (-(t ^ 2 / 2 * ‖x‖ ^ 2) : ℝ) -
        ((t ^ 2 : ℝ) : ℂ) * inner ℂ x y) := by
    change inner ℂ (vacuum _) (((segalUnitaryGroup x).U t).toClm
      (((segalUnitaryGroup y).U t).toClm (vacuum _))) = _
    rw [← expVec_zero, segalUnitaryGroup_expVec, map_smul, segalUnitaryGroup_expVec,
      inner_smul_right, inner_smul_right, inner_expVec]
    simp only [inner_zero_right, mul_zero, add_zero, zero_add, inner_zero_left, Complex.exp_zero,
      mul_one, inner_smul_right, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (t : ℂ) ^ 2 * inner ℂ x y * Complex.I_sq
  change inner ℂ (vacuum _) ((a * b) (vacuum _)) ≠ inner ℂ (vacuum _) ((b * a) (vacuum _))
  rw [hvev u v, hvev v u]
  intro heq
  have hratio : Complex.exp ((((t ^ 2 : ℝ) : ℂ) * (inner ℂ v u - inner ℂ u v))) = 1 := by
    have hdiv := congrArg (· * Complex.exp (-((-(t ^ 2 / 2 * ‖u‖ ^ 2) : ℝ) +
      (-(t ^ 2 / 2 * ‖v‖ ^ 2) : ℝ) - ((t ^ 2 : ℝ) : ℂ) * inner ℂ v u))) heq
    rw [← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero] at hdiv
    refine (Eq.trans ?_ hdiv)
    congr 1
    push_cast
    ring
  have hdiff : inner ℂ v u - inner ℂ u v = -((2 * (inner ℂ u v).im : ℝ) : ℂ) * Complex.I := by
    rw [← inner_conj_symm]
    have h1 := Complex.sub_conj (inner ℂ u v)
    push_cast at h1 ⊢
    linear_combination -h1
  rw [hdiff] at hratio
  have harg : ((t ^ 2 : ℝ) : ℂ) * (-((2 * (inner ℂ u v).im : ℝ) : ℂ) * Complex.I) =
      -((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    rw [ht2]
    have himne : ((inner ℂ u v).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr huv_im.ne'
    push_cast
    field_simp [himne]
    ring
  rw [harg, neg_mul, Complex.exp_neg, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I] at hratio
  have hne : (Complex.I)⁻¹ ≠ (1 : ℂ) := by
    intro h
    have h1 := congrArg Complex.im h
    simp at h1
  exact hne hratio

theorem wedge_vacuum_not_tracial_neg_control :
    ¬ ∀ a b : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos,
      a ∈ wedgeVN 1 one_pos → b ∈ wedgeVN 1 one_pos →
      inner ℂ (vacuum (OneParticleSpace 1 one_pos))
        ((a * b) (vacuum (OneParticleSpace 1 one_pos))) =
      inner ℂ (vacuum (OneParticleSpace 1 one_pos))
        ((b * a) (vacuum (OneParticleSpace 1 one_pos))) := by
  intro h
  obtain ⟨a, b, ha, hb, hne⟩ := wedge_kms_nonconstant_witness
  exact hne (h a b ha hb)

assert_pure_kernel wedgeStandardModularData
assert_pure_kernel bisognano_wichmann_modular_conjugation
assert_pure_kernel bisognano_wichmann_modular_flow
assert_pure_kernel bisognano_wichmann_wedge_haag_duality
assert_pure_kernel rindler_vacuum_kms_2pi
assert_pure_kernel rindler_unruh_kms_temperature
assert_pure_kernel wedge_kms_nonconstant_witness
assert_pure_kernel wedge_vacuum_not_tracial_neg_control

assert_statement_coupled bisognano_wichmann_modular_conjugation
  [wedgeStandardModularData, FreeScalarCPT.operator, poincare, xRotPi]
assert_statement_coupled bisognano_wichmann_modular_flow
  [wedgeStandardModularData, poincare, xBoost]
assert_statement_coupled bisognano_wichmann_wedge_haag_duality
  [wedgeVN, leftWedgeVN]
assert_statement_coupled rindler_vacuum_kms_2pi
  [wedgeVN, poincare, xBoost]
assert_statement_coupled rindler_unruh_kms_temperature
  [wedgeVN, poincare, xBoost, PhysProof.ClausiusHorizon.unruhTemperature]
assert_statement_coupled wedge_kms_nonconstant_witness
  [wedgeVN]
assert_statement_coupled wedge_vacuum_not_tracial_neg_control
  [wedgeVN]

end ConcreteWitnesses

end

end PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar
