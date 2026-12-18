import Mathlib.Tactic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.UnitaryGroup
import PhysProof.Physics.GUT.ElectroweakHiggs
import PhysProof.Validation.ParticlePhysics.TopQuarkTest
import PhysProof.Validation.ParticlePhysics.QuarkMassTest
import PhysProof.Validation.ParticleZooTest
import PhysProof.Linter
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Yukawa Fermion Masses — `ElectroweakHiggs.lean` formalizes the complex Higgs doublet $\Phi = (\phi^+, \phi^0)^T$, its $SU(2)_L \times U(1)_Y$ invariant quartic potential. -/

set_option linter.style.longLine false

noncomputable section

namespace PhysProof
namespace YukawaFermionMasses

open Complex Matrix
open PhysProof.ElectroweakHiggs

def su2Action (U : Matrix (Fin 2) (Fin 2) ℂ) (Φ : HiggsDoublet) : HiggsDoublet :=
  U.mulVec Φ

def hyperchargePhase (θ Y : ℝ) (Φ : HiggsDoublet) : HiggsDoublet :=
  fun i => Complex.exp (Complex.I * ((Y * θ : ℝ) : ℂ)) * Φ i

def higgsHypercharge : ℝ := 1 / 2

def conjHiggsHypercharge : ℝ := -1 / 2

theorem conjHiggsHypercharge_eq_neg : conjHiggsHypercharge = -higgsHypercharge := by
  unfold conjHiggsHypercharge higgsHypercharge
  ring

def chargeConjDoublet (Φ : HiggsDoublet) : HiggsDoublet :=
  ![star (Φ 1), -star (Φ 0)]

@[simp]
theorem chargeConjDoublet_apply_zero (Φ : HiggsDoublet) :
    chargeConjDoublet Φ 0 = star (Φ 1) := rfl

@[simp]
theorem chargeConjDoublet_apply_one (Φ : HiggsDoublet) :
    chargeConjDoublet Φ 1 = -star (Φ 0) := rfl

theorem chargeConjDoublet_involutive (Φ : HiggsDoublet) :
    chargeConjDoublet (chargeConjDoublet Φ) = -Φ := by
  ext i
  fin_cases i <;> simp [chargeConjDoublet]

theorem doubletNormSq_chargeConjDoublet (Φ : HiggsDoublet) :
    doubletNormSq (chargeConjDoublet Φ) = doubletNormSq Φ := by
  simp only [doubletNormSq, chargeConjDoublet_apply_zero, chargeConjDoublet_apply_one,
    Complex.star_def, Complex.normSq_neg, Complex.normSq_conj]
  ring

theorem electroweakPotential_chargeConjDoublet (μSq lam : ℝ) (Φ : HiggsDoublet) :
    electroweakPotential μSq lam (chargeConjDoublet Φ) = electroweakPotential μSq lam Φ := by
  simp only [electroweakPotential, doubletNormSq_chargeConjDoublet]

theorem chargeConjDoublet_hyperchargePhase (θ : ℝ) (Φ : HiggsDoublet) :
    chargeConjDoublet (hyperchargePhase θ higgsHypercharge Φ) =
      hyperchargePhase θ conjHiggsHypercharge (chargeConjDoublet Φ) := by
  have hconj : star (Complex.exp (Complex.I * ((higgsHypercharge * θ : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((conjHiggsHypercharge * θ : ℝ) : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, conjHiggsHypercharge_eq_neg]
    push_cast
    ring
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, chargeConjDoublet_apply_zero, hyperchargePhase, star_mul', hconj]
  · simp only [Fin.mk_one, chargeConjDoublet_apply_one, hyperchargePhase, star_mul', hconj]
    ring

def IsSU2Symplectic (U : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  star (U 0 0) = U 1 1 ∧ star (U 0 1) = -U 1 0

theorem chargeConjDoublet_su2Action {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : IsSU2Symplectic U) (Φ : HiggsDoublet) :
    chargeConjDoublet (su2Action U Φ) = su2Action U (chargeConjDoublet Φ) := by
  rcases hU with ⟨h00, h01⟩
  have h11 : star (U 1 1) = U 0 0 := by
    rw [← h00, star_star]
  have h10 : star (U 1 0) = -U 0 1 := by
    have := congrArg star h01
    simp only [star_star, star_neg] at this
    exact neg_eq_iff_eq_neg.mp this.symm
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, chargeConjDoublet_apply_zero, su2Action, mulVec, dotProduct,
      Fin.sum_univ_two, Fin.isValue, star_add, star_mul', chargeConjDoublet_apply_one, h10, h11]
    ring
  · simp only [Fin.mk_one, chargeConjDoublet_apply_one, su2Action, mulVec, dotProduct,
      Fin.sum_univ_two, Fin.isValue, star_add, star_mul', chargeConjDoublet_apply_zero, h00, h01]
    ring

theorem chargeConjDoublet_unitaryGaugeVEV (v : ℝ) :
    chargeConjDoublet (unitaryGaugeVEV v) =
      ![((v / Real.sqrt 2 : ℝ) : ℂ), 0] := by
  ext i
  fin_cases i <;> simp [chargeConjDoublet, unitaryGaugeVEV]

def conjElectricChargeGen : Matrix (Fin 2) (Fin 2) ℂ :=
  weakGen3 - hyperchargeGen

theorem conjElectricChargeGen_annihilates_chargeConjVEV (v : ℝ) :
    conjElectricChargeGen.mulVec (chargeConjDoublet (unitaryGaugeVEV v)) = 0 := by
  ext i
  fin_cases i <;>
    simp [conjElectricChargeGen, weakGen3, hyperchargeGen,
      chargeConjDoublet, unitaryGaugeVEV, mulVec, dotProduct, Fin.sum_univ_two]

abbrev FermionDoublet : Type := Fin 2 → ℂ

abbrev FermionSinglet : Type := ℂ

def doubletInner (Ψ Φ : Fin 2 → ℂ) : ℂ :=
  star (Ψ 0) * Φ 0 + star (Ψ 1) * Φ 1

theorem doubletInner_su2_invariant {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (Ψ Φ : Fin 2 → ℂ) :
    doubletInner (su2Action U Ψ) (su2Action U Φ) = doubletInner Ψ Φ := by
  have hUstar : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  have h00 : star (U 0 0) * U 0 0 + star (U 1 0) * U 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] using
      congrFun (congrFun hUstar 0) 0
  have h11 : star (U 0 1) * U 0 1 + star (U 1 1) * U 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] using
      congrFun (congrFun hUstar 1) 1
  have h01 : star (U 0 0) * U 0 1 + star (U 1 0) * U 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] using
      congrFun (congrFun hUstar 0) 1
  have h10 : star (U 0 1) * U 0 0 + star (U 1 1) * U 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] using
      congrFun (congrFun hUstar 1) 0
  simp only [doubletInner, su2Action, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    star_add, star_mul']
  calc
    (star (U 0 0) * star (Ψ 0) + star (U 0 1) * star (Ψ 1)) * (U 0 0 * Φ 0 + U 0 1 * Φ 1) +
        (star (U 1 0) * star (Ψ 0) + star (U 1 1) * star (Ψ 1)) * (U 1 0 * Φ 0 + U 1 1 * Φ 1)
      = star (Ψ 0) * Φ 0 * (star (U 0 0) * U 0 0 + star (U 1 0) * U 1 0) +
        star (Ψ 1) * Φ 1 * (star (U 0 1) * U 0 1 + star (U 1 1) * U 1 1) +
        star (Ψ 0) * Φ 1 * (star (U 0 0) * U 0 1 + star (U 1 0) * U 1 1) +
        star (Ψ 1) * Φ 0 * (star (U 0 1) * U 0 0 + star (U 1 1) * U 1 0) := by ring
    _ = star (Ψ 0) * Φ 0 * 1 + star (Ψ 1) * Φ 1 * 1 +
        star (Ψ 0) * Φ 1 * 0 + star (Ψ 1) * Φ 0 * 0 := by
      rw [h00, h11, h01, h10]
    _ = star (Ψ 0) * Φ 0 + star (Ψ 1) * Φ 1 := by ring

def downYukawaTerm (yd : ℝ) (QL : FermionDoublet) (Φ : HiggsDoublet)
    (dR : FermionSinglet) : ℂ :=
  (yd : ℂ) * doubletInner QL Φ * dR

def upYukawaTerm (yu : ℝ) (QL : FermionDoublet) (Φ : HiggsDoublet)
    (uR : FermionSinglet) : ℂ :=
  (yu : ℂ) * doubletInner QL (chargeConjDoublet Φ) * uR

theorem downYukawaTerm_su2_invariant {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (yd : ℝ)
    (QL : FermionDoublet) (Φ : HiggsDoublet) (dR : FermionSinglet) :
    downYukawaTerm yd (su2Action U QL) (su2Action U Φ) dR =
      downYukawaTerm yd QL Φ dR := by
  simp only [downYukawaTerm, doubletInner_su2_invariant hU]

theorem upYukawaTerm_su2_invariant {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hSymp : IsSU2Symplectic U) (yu : ℝ)
    (QL : FermionDoublet) (Φ : HiggsDoublet) (uR : FermionSinglet) :
    upYukawaTerm yu (su2Action U QL) (su2Action U Φ) uR =
      upYukawaTerm yu QL Φ uR := by
  simp only [upYukawaTerm, chargeConjDoublet_su2Action hSymp,
    doubletInner_su2_invariant hU]

def singletHyperchargePhase (θ Y : ℝ) (ψR : FermionSinglet) : FermionSinglet :=
  Complex.exp (Complex.I * ((Y * θ : ℝ) : ℂ)) * ψR

theorem downYukawaTerm_hypercharge_invariant (θ YQ Yd : ℝ)
    (hY : YQ - Yd = higgsHypercharge) (yd : ℝ)
    (QL : FermionDoublet) (Φ : HiggsDoublet) (dR : FermionSinglet) :
    downYukawaTerm yd (hyperchargePhase θ YQ QL)
      (hyperchargePhase θ higgsHypercharge Φ)
      (singletHyperchargePhase θ Yd dR) =
      downYukawaTerm yd QL Φ dR := by
  have hphase :
      star (Complex.exp (Complex.I * ((YQ * θ : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((higgsHypercharge * θ : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Yd * θ : ℝ) : ℂ)) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
    have hexp :
        starRingEnd ℂ (Complex.I * ((YQ * θ : ℝ) : ℂ)) +
          Complex.I * ((higgsHypercharge * θ : ℝ) : ℂ) +
          Complex.I * ((Yd * θ : ℝ) : ℂ) = 0 := by
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← hY]
      push_cast
      ring
    rw [hexp, Complex.exp_zero]
  simp only [downYukawaTerm, doubletInner, hyperchargePhase, singletHyperchargePhase,
    star_mul']
  calc
    (yd : ℂ) * ((star (Complex.exp (Complex.I * ((YQ * θ : ℝ) : ℂ))) * star (QL 0)) *
        (Complex.exp (Complex.I * ((higgsHypercharge * θ : ℝ) : ℂ)) * Φ 0) +
        (star (Complex.exp (Complex.I * ((YQ * θ : ℝ) : ℂ))) * star (QL 1)) *
        (Complex.exp (Complex.I * ((higgsHypercharge * θ : ℝ) : ℂ)) * Φ 1)) *
        (Complex.exp (Complex.I * ((Yd * θ : ℝ) : ℂ)) * dR)
      = ((yd : ℂ) * (star (QL 0) * Φ 0 + star (QL 1) * Φ 1) * dR) *
        (star (Complex.exp (Complex.I * ((YQ * θ : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((higgsHypercharge * θ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((Yd * θ : ℝ) : ℂ))) := by ring
    _ = ((yd : ℂ) * (star (QL 0) * Φ 0 + star (QL 1) * Φ 1) * dR) * 1 := by rw [hphase]
    _ = (yd : ℂ) * (star (QL 0) * Φ 0 + star (QL 1) * Φ 1) * dR := by ring

theorem upYukawaTerm_hypercharge_invariant (θ YQ Yu : ℝ)
    (hY : YQ - Yu = conjHiggsHypercharge) (yu : ℝ)
    (QL : FermionDoublet) (Φ : HiggsDoublet) (uR : FermionSinglet) :
    upYukawaTerm yu (hyperchargePhase θ YQ QL)
      (hyperchargePhase θ higgsHypercharge Φ)
      (singletHyperchargePhase θ Yu uR) =
      upYukawaTerm yu QL Φ uR := by
  rw [upYukawaTerm, chargeConjDoublet_hyperchargePhase]
  have hphase :
      star (Complex.exp (Complex.I * ((YQ * θ : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((conjHiggsHypercharge * θ : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Yu * θ : ℝ) : ℂ)) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
    have hexp :
        starRingEnd ℂ (Complex.I * ((YQ * θ : ℝ) : ℂ)) +
          Complex.I * ((conjHiggsHypercharge * θ : ℝ) : ℂ) +
          Complex.I * ((Yu * θ : ℝ) : ℂ) = 0 := by
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← hY]
      push_cast
      ring
    rw [hexp, Complex.exp_zero]
  simp only [upYukawaTerm, doubletInner, hyperchargePhase, singletHyperchargePhase,
    star_mul']
  calc
    (yu : ℂ) * ((star (Complex.exp (Complex.I * ((YQ * θ : ℝ) : ℂ))) * star (QL 0)) *
        (Complex.exp (Complex.I * ((conjHiggsHypercharge * θ : ℝ) : ℂ)) *
          chargeConjDoublet Φ 0) +
        (star (Complex.exp (Complex.I * ((YQ * θ : ℝ) : ℂ))) * star (QL 1)) *
        (Complex.exp (Complex.I * ((conjHiggsHypercharge * θ : ℝ) : ℂ)) *
          chargeConjDoublet Φ 1)) *
        (Complex.exp (Complex.I * ((Yu * θ : ℝ) : ℂ)) * uR)
      = ((yu : ℂ) * (star (QL 0) * chargeConjDoublet Φ 0 +
          star (QL 1) * chargeConjDoublet Φ 1) * uR) *
        (star (Complex.exp (Complex.I * ((YQ * θ : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((conjHiggsHypercharge * θ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((Yu * θ : ℝ) : ℂ))) := by ring
    _ = ((yu : ℂ) * (star (QL 0) * chargeConjDoublet Φ 0 +
          star (QL 1) * chargeConjDoublet Φ 1) * uR) * 1 := by rw [hphase]
    _ = (yu : ℂ) * (star (QL 0) * chargeConjDoublet Φ 0 +
          star (QL 1) * chargeConjDoublet Φ 1) * uR := by ring

def fermionMass (y v : ℝ) : ℝ :=
  y * v / Real.sqrt 2

def yukawaCoupling (m v : ℝ) : ℝ :=
  m * Real.sqrt 2 / v

def higgsFermionCoupling (y : ℝ) : ℝ :=
  y / Real.sqrt 2

theorem fermionMass_yukawaCoupling {v : ℝ} (hv : v ≠ 0) (m : ℝ) :
    fermionMass (yukawaCoupling m v) v = m := by
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  unfold fermionMass yukawaCoupling
  field_simp [hv, hsqrt]

theorem yukawaCoupling_fermionMass {v : ℝ} (hv : v ≠ 0) (y : ℝ) :
    yukawaCoupling (fermionMass y v) v = y := by
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  unfold fermionMass yukawaCoupling
  field_simp [hv, hsqrt]

theorem fermionMass_sq (y v : ℝ) :
    (fermionMass y v) ^ 2 = y ^ 2 * v ^ 2 / 2 := by
  unfold fermionMass
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]

theorem yukawaCoupling_sq (m v : ℝ) :
    (yukawaCoupling m v) ^ 2 = 2 * m ^ 2 / v ^ 2 := by
  unfold yukawaCoupling
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  ring

theorem higgsFermionCoupling_eq_mass_div_vev {v : ℝ} (hv : v ≠ 0) (y : ℝ) :
    higgsFermionCoupling y = fermionMass y v / v := by
  unfold higgsFermionCoupling fermionMass
  field_simp [hv]

theorem yukawaCoupling_lt_yukawaCoupling {v m₁ m₂ : ℝ} (hv : 0 < v) (hm : m₁ < m₂) :
    yukawaCoupling m₁ v < yukawaCoupling m₂ v := by
  unfold yukawaCoupling
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hm hsqrt) hv

theorem yukawaCoupling_pos {v m : ℝ} (hv : 0 < v) (hm : 0 < m) :
    0 < yukawaCoupling m v := by
  unfold yukawaCoupling
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  exact div_pos (mul_pos hm hsqrt) hv

theorem downYukawaTerm_unitaryGaugeVEV (yd v : ℝ)
    (QL : FermionDoublet) (dR : FermionSinglet) :
    downYukawaTerm yd QL (unitaryGaugeVEV v) dR =
      ((fermionMass yd v : ℝ) : ℂ) * star (QL 1) * dR := by
  simp only [downYukawaTerm, doubletInner, unitaryGaugeVEV, fermionMass,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add]
  push_cast
  ring

theorem upYukawaTerm_unitaryGaugeVEV (yu v : ℝ)
    (QL : FermionDoublet) (uR : FermionSinglet) :
    upYukawaTerm yu QL (unitaryGaugeVEV v) uR =
      ((fermionMass yu v : ℝ) : ℂ) * star (QL 0) * uR := by
  simp only [upYukawaTerm, doubletInner, chargeConjDoublet_unitaryGaugeVEV, fermionMass,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
  push_cast
  ring

theorem downYukawaTerm_radialExcitation (yd v h : ℝ)
    (QL : FermionDoublet) (dR : FermionSinglet) :
    downYukawaTerm yd QL (radialExcitation v h) dR =
      ((fermionMass yd v : ℝ) : ℂ) * star (QL 1) * dR +
        ((higgsFermionCoupling yd * h : ℝ) : ℂ) * star (QL 1) * dR := by
  rw [radialExcitation, downYukawaTerm_unitaryGaugeVEV]
  unfold fermionMass higgsFermionCoupling
  push_cast
  ring

theorem upYukawaTerm_radialExcitation (yu v h : ℝ)
    (QL : FermionDoublet) (uR : FermionSinglet) :
    upYukawaTerm yu QL (radialExcitation v h) uR =
      ((fermionMass yu v : ℝ) : ℂ) * star (QL 0) * uR +
        ((higgsFermionCoupling yu * h : ℝ) : ℂ) * star (QL 0) * uR := by
  rw [radialExcitation, upYukawaTerm_unitaryGaugeVEV]
  unfold fermionMass higgsFermionCoupling
  push_cast
  ring

def generalHiggsDoublet (v : ℝ) (Gplus : ℂ) (G0 h : ℝ) : HiggsDoublet :=
  ![Gplus, (((v + h : ℝ) : ℂ) + Complex.I * (G0 : ℂ)) / ((Real.sqrt 2 : ℝ) : ℂ)]

theorem generalHiggsDoublet_unitary_gauge (v h : ℝ) :
    generalHiggsDoublet v 0 0 h = radialExcitation v h := by
  ext i
  fin_cases i <;>
    simp [generalHiggsDoublet, radialExcitation, unitaryGaugeVEV]

theorem goldstone_decoupled_in_unitary_yukawa (yu yd v h : ℝ)
    (QL : FermionDoublet) (uR dR : FermionSinglet) :
    downYukawaTerm yd QL (generalHiggsDoublet v 0 0 h) dR =
      downYukawaTerm yd QL (radialExcitation v h) dR ∧
    upYukawaTerm yu QL (generalHiggsDoublet v 0 0 h) uR =
      upYukawaTerm yu QL (radialExcitation v h) uR := by
  rw [generalHiggsDoublet_unitary_gauge]
  exact ⟨rfl, rfl⟩

def vEWGeV : ℝ := higgs_vev.value

def mTopWorldGeV : ℝ := top_mass_world.value
def mTopCMSGeV : ℝ := top_mass_cms.value
def mBottomGeV : ℝ := bottom_quark_mass.value
def mCharmGeV : ℝ := charm_quark_mass.value
def mStrangeGeV : ℝ := strange_quark_mass.value / 1000
def mDownGeV : ℝ := down_quark_mass.value / 1000
def mUpGeV : ℝ := up_quark_mass.value / 1000
def mTauGeV : ℝ := tau_lepton_mass.value / 1000
def mMuonGeV : ℝ := muon_mass_mev.value / 1000
def mElectronGeV : ℝ := electron_mass_mev.value / 1000

def yTopWorld : ℝ := yukawaCoupling mTopWorldGeV vEWGeV
def yTopCMS : ℝ := yukawaCoupling mTopCMSGeV vEWGeV
def yBottom : ℝ := yukawaCoupling mBottomGeV vEWGeV
def yCharm : ℝ := yukawaCoupling mCharmGeV vEWGeV
def yStrange : ℝ := yukawaCoupling mStrangeGeV vEWGeV
def yDown : ℝ := yukawaCoupling mDownGeV vEWGeV
def yUp : ℝ := yukawaCoupling mUpGeV vEWGeV
def yTau : ℝ := yukawaCoupling mTauGeV vEWGeV
def yMuon : ℝ := yukawaCoupling mMuonGeV vEWGeV
def yElectron : ℝ := yukawaCoupling mElectronGeV vEWGeV

theorem empirical_fermion_mass_recovery :
    fermionMass yTopWorld vEWGeV = mTopWorldGeV ∧
    fermionMass yBottom vEWGeV = mBottomGeV ∧
    fermionMass yCharm vEWGeV = mCharmGeV ∧
    fermionMass yStrange vEWGeV = mStrangeGeV ∧
    fermionMass yDown vEWGeV = mDownGeV ∧
    fermionMass yUp vEWGeV = mUpGeV ∧
    fermionMass yTau vEWGeV = mTauGeV ∧
    fermionMass yMuon vEWGeV = mMuonGeV ∧
    fermionMass yElectron vEWGeV = mElectronGeV := by
  have hv : vEWGeV ≠ 0 := by norm_num [vEWGeV, higgs_vev]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact fermionMass_yukawaCoupling hv _

theorem yTopWorld_sq_band :
    981 / 1000 < yTopWorld ^ 2 ∧ yTopWorld ^ 2 < 983 / 1000 := by
  rw [yTopWorld, yukawaCoupling_sq]
  norm_num [mTopWorldGeV, vEWGeV, top_mass_world, higgs_vev]

theorem yTopWorld_near_unity :
    99 / 100 < yTopWorld ∧ yTopWorld < 1 := by
  have hpos : 0 < yTopWorld :=
    yukawaCoupling_pos (by norm_num [vEWGeV, higgs_vev])
      (by norm_num [mTopWorldGeV, top_mass_world])
  have hsq := yTopWorld_sq_band
  constructor
  · nlinarith [hsq.1]
  · nlinarith [hsq.2]

theorem yTopWorld_cms_sq_agreement :
    |yTopWorld ^ 2 - yTopCMS ^ 2| < 1 / 1000 := by
  rw [yTopWorld, yTopCMS, yukawaCoupling_sq, yukawaCoupling_sq]
  norm_num [mTopWorldGeV, mTopCMSGeV, vEWGeV, top_mass_world, top_mass_cms, higgs_vev]

theorem up_quark_yukawa_hierarchy :
    0 < yUp ∧ yUp < yCharm ∧ yCharm < yTopWorld := by
  have hv : 0 < vEWGeV := by norm_num [vEWGeV, higgs_vev]
  refine ⟨yukawaCoupling_pos hv (by norm_num [mUpGeV, up_quark_mass]),
    yukawaCoupling_lt_yukawaCoupling hv
      (by norm_num [mUpGeV, mCharmGeV, up_quark_mass, charm_quark_mass]),
    yukawaCoupling_lt_yukawaCoupling hv
      (by norm_num [mCharmGeV, mTopWorldGeV, charm_quark_mass, top_mass_world])⟩

theorem down_quark_yukawa_hierarchy :
    0 < yDown ∧ yDown < yStrange ∧ yStrange < yBottom := by
  have hv : 0 < vEWGeV := by norm_num [vEWGeV, higgs_vev]
  refine ⟨yukawaCoupling_pos hv (by norm_num [mDownGeV, down_quark_mass]),
    yukawaCoupling_lt_yukawaCoupling hv
      (by norm_num [mDownGeV, mStrangeGeV, down_quark_mass, strange_quark_mass]),
    yukawaCoupling_lt_yukawaCoupling hv
      (by norm_num [mStrangeGeV, mBottomGeV, strange_quark_mass, bottom_quark_mass])⟩

theorem charged_lepton_yukawa_hierarchy :
    0 < yElectron ∧ yElectron < yMuon ∧ yMuon < yTau := by
  have hv : 0 < vEWGeV := by norm_num [vEWGeV, higgs_vev]
  refine ⟨yukawaCoupling_pos hv (by norm_num [mElectronGeV, electron_mass_mev]),
    yukawaCoupling_lt_yukawaCoupling hv
      (by norm_num [mElectronGeV, mMuonGeV, electron_mass_mev, muon_mass_mev]),
    yukawaCoupling_lt_yukawaCoupling hv
      (by norm_num [mMuonGeV, mTauGeV, muon_mass_mev, tau_lepton_mass])⟩

theorem global_charged_fermion_yukawa_ordering :
    0 < yElectron ∧
    yElectron < yUp ∧
    yUp < yDown ∧
    yDown < yStrange ∧
    yStrange < yMuon ∧
    yMuon < yCharm ∧
    yCharm < yTau ∧
    yTau < yBottom ∧
    yBottom < yTopWorld ∧
    yTopWorld < 1 := by
  have hv : 0 < vEWGeV := by norm_num [vEWGeV, higgs_vev]
  refine ⟨yukawaCoupling_pos hv (by norm_num [mElectronGeV, electron_mass_mev]),
    yukawaCoupling_lt_yukawaCoupling hv
      (by norm_num [mElectronGeV, mUpGeV, electron_mass_mev, up_quark_mass]),
    yukawaCoupling_lt_yukawaCoupling hv
      (by norm_num [mUpGeV, mDownGeV, up_quark_mass, down_quark_mass]),
    yukawaCoupling_lt_yukawaCoupling hv
      (by norm_num [mDownGeV, mStrangeGeV, down_quark_mass, strange_quark_mass]),
    yukawaCoupling_lt_yukawaCoupling hv
      (by norm_num [mStrangeGeV, mMuonGeV, strange_quark_mass, muon_mass_mev]),
    yukawaCoupling_lt_yukawaCoupling hv
      (by norm_num [mMuonGeV, mCharmGeV, muon_mass_mev, charm_quark_mass]),
    yukawaCoupling_lt_yukawaCoupling hv
      (by norm_num [mCharmGeV, mTauGeV, charm_quark_mass, tau_lepton_mass]),
    yukawaCoupling_lt_yukawaCoupling hv
      (by norm_num [mTauGeV, mBottomGeV, tau_lepton_mass, bottom_quark_mass]),
    yukawaCoupling_lt_yukawaCoupling hv
      (by norm_num [mBottomGeV, mTopWorldGeV, bottom_quark_mass, top_mass_world]),
    yTopWorld_near_unity.2⟩

theorem top_electron_yukawa_sq_ratio_gt_ten_pow_eleven :
    10 ^ 11 < yTopWorld ^ 2 / yElectron ^ 2 := by
  rw [yTopWorld, yElectron, yukawaCoupling_sq, yukawaCoupling_sq]
  norm_num [mTopWorldGeV, mElectronGeV, vEWGeV, top_mass_world, electron_mass_mev, higgs_vev]

assert_no_sorry doubletNormSq_chargeConjDoublet
assert_no_sorry chargeConjDoublet_hyperchargePhase
assert_no_sorry chargeConjDoublet_su2Action
assert_no_sorry conjElectricChargeGen_annihilates_chargeConjVEV
assert_no_sorry doubletInner_su2_invariant
assert_no_sorry downYukawaTerm_su2_invariant
assert_no_sorry upYukawaTerm_su2_invariant
assert_no_sorry downYukawaTerm_hypercharge_invariant
assert_no_sorry upYukawaTerm_hypercharge_invariant
assert_no_sorry downYukawaTerm_radialExcitation
assert_no_sorry upYukawaTerm_radialExcitation
assert_no_sorry goldstone_decoupled_in_unitary_yukawa
assert_no_sorry empirical_fermion_mass_recovery
assert_no_sorry yTopWorld_near_unity
assert_no_sorry global_charged_fermion_yukawa_ordering
assert_no_sorry top_electron_yukawa_sq_ratio_gt_ten_pow_eleven

assert_pure_kernel doubletNormSq_chargeConjDoublet
assert_pure_kernel chargeConjDoublet_hyperchargePhase
assert_pure_kernel chargeConjDoublet_su2Action
assert_pure_kernel conjElectricChargeGen_annihilates_chargeConjVEV
assert_pure_kernel doubletInner_su2_invariant
assert_pure_kernel downYukawaTerm_su2_invariant
assert_pure_kernel upYukawaTerm_su2_invariant
assert_pure_kernel downYukawaTerm_hypercharge_invariant
assert_pure_kernel upYukawaTerm_hypercharge_invariant
assert_pure_kernel downYukawaTerm_radialExcitation
assert_pure_kernel upYukawaTerm_radialExcitation
assert_pure_kernel goldstone_decoupled_in_unitary_yukawa
assert_pure_kernel empirical_fermion_mass_recovery
assert_pure_kernel yTopWorld_near_unity
assert_pure_kernel global_charged_fermion_yukawa_ordering
assert_pure_kernel top_electron_yukawa_sq_ratio_gt_ten_pow_eleven

end YukawaFermionMasses
end PhysProof
