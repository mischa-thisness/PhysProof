import PhysProof.Foundations.Units
import PhysProof.Foundations.PhysicalConstantsSI
import PhysProof.Util.AssertPureKernel

/-! Physical Constants — Chart-free `PhysQty` and symbolic quotient `UnitChart` coordinates (`SI`, `Natural`, `Planck`) with non-tautological unit-chart laws. -/

set_option linter.style.longLine false
namespace PhysProof

inductive UnitChart where
  | SI
  | Natural
  | Planck
deriving DecidableEq, Repr

def UnitChart.rank : UnitChart → ℕ
  | .SI => 0
  | .Natural => 3
  | .Planck => 4

def UnitChart.basisRow4 (U : UnitChart) (i : Fin 4) : Fin 4 → ℤ :=
  match U, i with
  | .SI, 0 => ![1, 0, 0, 0]
  | .SI, 1 => ![0, 1, 0, 0]
  | .SI, 2 => ![0, 0, 1, 0]
  | .SI, 3 => ![0, 0, 0, 1]
  | .Natural, 0 => ![1, 0, -1, 0]
  | .Natural, 1 => ![2, 1, -1, 0]
  | .Natural, 2 => ![0, 1, 0, 0]
  | .Natural, 3 => ![2, 1, -2, -1]
  | .Planck, 0 => ![1, 0, -1, 0]
  | .Planck, 1 => ![2, 1, -1, 0]
  | .Planck, 2 => ![3, -1, -2, 0]
  | .Planck, 3 => ![2, 1, -2, -1]

def det3Int (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℤ) : ℤ :=
  a00 * (a11 * a22 - a12 * a21) -
  a01 * (a10 * a22 - a12 * a20) +
  a02 * (a10 * a21 - a11 * a20)

def det4Int (m : Fin 4 → Fin 4 → ℤ) : ℤ :=
  m 0 0 * det3Int (m 1 1) (m 1 2) (m 1 3) (m 2 1) (m 2 2) (m 2 3) (m 3 1) (m 3 2) (m 3 3) -
  m 0 1 * det3Int (m 1 0) (m 1 2) (m 1 3) (m 2 0) (m 2 2) (m 2 3) (m 3 0) (m 3 2) (m 3 3) +
  m 0 2 * det3Int (m 1 0) (m 1 1) (m 1 3) (m 2 0) (m 2 1) (m 2 3) (m 3 0) (m 3 1) (m 3 3) -
  m 0 3 * det3Int (m 1 0) (m 1 1) (m 1 2) (m 2 0) (m 2 1) (m 2 2) (m 3 0) (m 3 1) (m 3 2)

private def lmttIdx? (k : Fin 7) : Option (Fin 4) :=
  match k.val with
  | 0 => some 0
  | 1 => some 1
  | 2 => some 2
  | 4 => some 3
  | _ => none

def UnitChart.basisMatrix (U : UnitChart) : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun i j =>
    match lmttIdx? i, lmttIdx? j with
    | some r, some c => U.basisRow4 r c
    | none, none => if i = j then 1 else 0
    | _, _ => 0

def UnitChart.basisDet (U : UnitChart) : ℤ :=
  det4Int U.basisRow4

theorem UnitChart.basisMatrix_kB_temp_entry (U : UnitChart) :
    (U = .Natural ∨ U = .Planck) →
    U.basisMatrix 4 0 = 2 ∧ U.basisMatrix 4 1 = 1 ∧ U.basisMatrix 4 2 = -2 ∧
    U.basisMatrix 4 3 = 0 ∧ U.basisMatrix 4 4 = -1 := by
  intro h
  rcases h with rfl | rfl <;> refine ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem UnitChart.basisDet_values :
    UnitChart.SI.basisDet = 1 ∧
    UnitChart.Natural.basisDet = 1 ∧
    UnitChart.Planck.basisDet = -2 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem UnitChart.basisDet_ne_zero (U : UnitChart) : U.basisDet ≠ 0 := by
  cases U <;> decide

theorem UnitChart.rank_lt_five (U : UnitChart) : U.rank < 5 := by
  cases U <;> decide

@[ext]
structure PhysQty (d : Dimension) where
  siVal : ℝ

@[ext]
structure Coord (U : UnitChart) (d : Dimension) where
  val : ℝ

namespace PhysConst

open Dimension

def G_dim : Dimension := ⟨3, -1, -2, 0, 0, 0, 0⟩

def kB_dim : Dimension := ⟨2, 1, -2, 0, -1, 0, 0⟩

noncomputable def hSI : PhysQty action :=
  ⟨(PhysConstSI.h_J_s : ℝ)⟩

noncomputable def hbarSI : PhysQty action :=
  ⟨(PhysConstSI.h_J_s : ℝ) / (2 * Real.pi)⟩

noncomputable def cSI : PhysQty velocity :=
  ⟨(PhysConstSI.c_m_per_s : ℝ)⟩

noncomputable def GSI : PhysQty G_dim :=
  ⟨667430 / (10 : ℝ) ^ 16⟩

noncomputable def eChargeSI : PhysQty charge :=
  ⟨(PhysConstSI.e_C : ℝ)⟩

noncomputable def kBSI : PhysQty kB_dim :=
  ⟨(PhysConstSI.kB_J_per_K : ℝ)⟩

noncomputable def gevMassSI : PhysQty mass_ :=
  ⟨(PhysConstSI.gevMass_kg : ℝ)⟩

noncomputable def planckLength : PhysQty length_ :=
  ⟨Real.sqrt (hbarSI.siVal * GSI.siVal / cSI.siVal ^ 3)⟩

noncomputable def oneMeter : PhysQty length_ :=
  ⟨1⟩

noncomputable def alphaFineStructure : PhysQty dimensionless :=
  ⟨1000000000 / (137035999177 : ℝ)⟩

theorem hSI_pos : 0 < hSI.siVal := by
  dsimp only [hSI]
  exact_mod_cast PhysConstSI.si_defining_constants_pos.2.1

theorem hbarSI_pos : 0 < hbarSI.siVal := by
  dsimp only [hbarSI]
  exact div_pos (by exact_mod_cast PhysConstSI.si_defining_constants_pos.2.1) (by positivity)

theorem cSI_pos : 0 < cSI.siVal := by
  dsimp only [cSI]
  exact_mod_cast PhysConstSI.si_defining_constants_pos.1

theorem GSI_pos : 0 < GSI.siVal := by unfold GSI; positivity

theorem eChargeSI_pos : 0 < eChargeSI.siVal := by
  dsimp only [eChargeSI]
  exact_mod_cast PhysConstSI.si_defining_constants_pos.2.2.1

theorem kBSI_pos : 0 < kBSI.siVal := by
  dsimp only [kBSI]
  exact_mod_cast PhysConstSI.si_defining_constants_pos.2.2.2.1

theorem gevMassSI_pos : 0 < gevMassSI.siVal := by
  dsimp only [gevMassSI]
  exact_mod_cast PhysConstSI.gevMass_kg_pos

theorem cSI_eq_physConstSI : cSI.siVal = PhysConstSI.c_SI.val := rfl

theorem hSI_eq_physConstSI : hSI.siVal = PhysConstSI.h_SI.val := rfl

theorem eChargeSI_eq_physConstSI : eChargeSI.siVal = PhysConstSI.e_SI.val := rfl

theorem kBSI_eq_physConstSI : kBSI.siVal = PhysConstSI.kB_SI.val := rfl

theorem gevMassSI_eq_def :
    gevMassSI.siVal = 10 ^ 9 * (PhysConstSI.e_C : ℝ) / (PhysConstSI.c_m_per_s : ℝ) ^ 2 := by
  unfold gevMassSI PhysConstSI.gevMass_kg
  push_cast
  rfl

theorem two_pi_mul_hbarSI : 2 * Real.pi * hbarSI.siVal = (PhysConstSI.h_J_s : ℝ) := by
  unfold hbarSI
  have hden : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  exact mul_div_cancel₀ (PhysConstSI.h_J_s : ℝ) hden

theorem hbarSI_interval_43 :
    (1054571816 : ℝ) / (10 : ℝ) ^ 43 < hbarSI.siVal ∧
    hbarSI.siVal < (1054571818 : ℝ) / (10 : ℝ) ^ 43 := by
  unfold hbarSI PhysConstSI.h_J_s
  have hlo : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hhi : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  have hden : (0 : ℝ) < 2 * Real.pi := by positivity
  constructor
  · rw [lt_div_iff₀ hden]
    push_cast
    nlinarith
  · rw [div_lt_iff₀ hden]
    push_cast
    nlinarith

theorem hbarSI_interval_46 :
    (1054571817645 : ℝ) / (10 : ℝ) ^ 46 < hbarSI.siVal ∧
    hbarSI.siVal < (1054571817647 : ℝ) / (10 : ℝ) ^ 46 := by
  unfold hbarSI PhysConstSI.h_J_s
  have hlo : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hhi : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  have hden : (0 : ℝ) < 2 * Real.pi := by positivity
  constructor
  · rw [lt_div_iff₀ hden]
    push_cast
    nlinarith
  · rw [div_lt_iff₀ hden]
    push_cast
    nlinarith

end PhysConst

noncomputable def UnitChart.baseUnitSI (U : UnitChart) : Fin 7 → ℝ
  | 0 => match U with
         | .SI => 1
         | .Natural => PhysConst.hbarSI.siVal / (PhysConst.gevMassSI.siVal * PhysConst.cSI.siVal)
         | .Planck => Real.sqrt (PhysConst.hbarSI.siVal * PhysConst.GSI.siVal / PhysConst.cSI.siVal ^ 3)
  | 1 => match U with
         | .SI => 1
         | .Natural => PhysConst.gevMassSI.siVal
         | .Planck => Real.sqrt (PhysConst.hbarSI.siVal * PhysConst.cSI.siVal / PhysConst.GSI.siVal)
  | 2 => match U with
         | .SI => 1
         | .Natural => PhysConst.hbarSI.siVal / (PhysConst.gevMassSI.siVal * PhysConst.cSI.siVal ^ 2)
         | .Planck => Real.sqrt (PhysConst.hbarSI.siVal * PhysConst.GSI.siVal / PhysConst.cSI.siVal ^ 5)
  | 3 => 1
  | 4 => match U with
         | .SI => 1
         | .Natural => PhysConst.gevMassSI.siVal * PhysConst.cSI.siVal ^ 2 / PhysConst.kBSI.siVal
         | .Planck => Real.sqrt (PhysConst.hbarSI.siVal * PhysConst.cSI.siVal ^ 5 / PhysConst.GSI.siVal) / PhysConst.kBSI.siVal
  | 5 => 1
  | 6 => 1

theorem UnitChart.baseUnitSI_pos (U : UnitChart) (k : Fin 7) : 0 < U.baseUnitSI k := by
  have hh := PhysConst.hbarSI_pos
  have hc := PhysConst.cSI_pos
  have hG := PhysConst.GSI_pos
  have hk := PhysConst.kBSI_pos
  have hm := PhysConst.gevMassSI_pos
  fin_cases k <;> cases U <;> dsimp [UnitChart.baseUnitSI] <;> positivity

noncomputable def UnitChart.scale (U : UnitChart) (d : Dimension) : ℝ :=
  U.baseUnitSI 0 ^ d.length *
  U.baseUnitSI 1 ^ d.mass *
  U.baseUnitSI 2 ^ d.time *
  U.baseUnitSI 3 ^ d.current *
  U.baseUnitSI 4 ^ d.temperature *
  U.baseUnitSI 5 ^ d.amount *
  U.baseUnitSI 6 ^ d.luminosity

theorem UnitChart.scale_pos (U : UnitChart) (d : Dimension) : 0 < U.scale d := by
  unfold UnitChart.scale
  have h0 : 0 < U.baseUnitSI 0 := U.baseUnitSI_pos 0
  have h1 : 0 < U.baseUnitSI 1 := U.baseUnitSI_pos 1
  have h2 : 0 < U.baseUnitSI 2 := U.baseUnitSI_pos 2
  have h3 : 0 < U.baseUnitSI 3 := U.baseUnitSI_pos 3
  have h4 : 0 < U.baseUnitSI 4 := U.baseUnitSI_pos 4
  have h5 : 0 < U.baseUnitSI 5 := U.baseUnitSI_pos 5
  have h6 : 0 < U.baseUnitSI 6 := U.baseUnitSI_pos 6
  positivity

theorem UnitChart.scale_dimensionless (U : UnitChart) :
    U.scale Dimension.dimensionless = 1 := by
  simp [UnitChart.scale, Dimension.dimensionless]

theorem UnitChart.scale_SI (d : Dimension) :
    UnitChart.SI.scale d = 1 := by
  simp [UnitChart.scale, UnitChart.baseUnitSI]

noncomputable def PhysQty.toCoord {d : Dimension} (U : UnitChart) (q : PhysQty d) : Coord U d :=
  ⟨q.siVal / U.scale d⟩

noncomputable def Coord.toPhysQty {U : UnitChart} {d : Dimension} (c : Coord U d) : PhysQty d :=
  ⟨c.val * U.scale d⟩

theorem PhysQty.toCoord_toPhysQty {d : Dimension} (U : UnitChart) (q : PhysQty d) :
    (q.toCoord U).toPhysQty = q := by
  ext
  simp [PhysQty.toCoord, Coord.toPhysQty, div_mul_cancel₀ _ (ne_of_gt (U.scale_pos d))]

theorem Coord.toPhysQty_toCoord {U : UnitChart} {d : Dimension} (c : Coord U d) :
    c.toPhysQty.toCoord U = c := by
  ext
  simp [PhysQty.toCoord, Coord.toPhysQty, mul_div_cancel_right₀ _ (ne_of_gt (U.scale_pos d))]

theorem PhysQty.toCoord_dimensionless_invariant (U V : UnitChart)
    (q : PhysQty Dimension.dimensionless) :
    (q.toCoord U).val = (q.toCoord V).val := by
  simp [PhysQty.toCoord, UnitChart.scale_dimensionless]

namespace Coord

instance (U : UnitChart) (d : Dimension) : Zero (Coord U d) := ⟨⟨0⟩⟩

instance (U : UnitChart) (d : Dimension) : Add (Coord U d) :=
  ⟨fun a b => ⟨a.val + b.val⟩⟩

instance (U : UnitChart) (d : Dimension) : Neg (Coord U d) := ⟨fun a => ⟨-a.val⟩⟩

instance (U : UnitChart) (d : Dimension) : Sub (Coord U d) :=
  ⟨fun a b => ⟨a.val - b.val⟩⟩

instance (U : UnitChart) (d : Dimension) : SMul ℝ (Coord U d) :=
  ⟨fun r a => ⟨r * a.val⟩⟩

def mul {U : UnitChart} {d e : Dimension} (a : Coord U d) (b : Coord U e) :
    Coord U (d + e) :=
  ⟨a.val * b.val⟩

noncomputable def div {U : UnitChart} {d e : Dimension} (a : Coord U d) (b : Coord U e) :
    Coord U (d + (-e)) :=
  ⟨a.val / b.val⟩

end Coord

namespace PhysConst

open Dimension

noncomputable def hbarChart (U : UnitChart) : Coord U action :=
  hbarSI.toCoord U

noncomputable def cChart (U : UnitChart) : Coord U velocity :=
  cSI.toCoord U

noncomputable def GChart (U : UnitChart) : Coord U G_dim :=
  GSI.toCoord U

noncomputable def kBChart (U : UnitChart) : Coord U kB_dim :=
  kBSI.toCoord U

noncomputable def hbar : Coord .Natural action := hbarChart .Natural

noncomputable def c : Coord .Natural velocity := cChart .Natural

noncomputable def G : Coord .Planck G_dim := GChart .Planck

noncomputable def kB : Coord .Natural kB_dim := kBChart .Natural

theorem hbar_natural_eq_one : (hbarChart .Natural).val = 1 := by
  have hh := ne_of_gt hbarSI_pos
  have hc := ne_of_gt cSI_pos
  have hm := ne_of_gt gevMassSI_pos
  simp only [hbarChart, PhysQty.toCoord, UnitChart.scale, UnitChart.baseUnitSI, action]
  norm_num
  field_simp

theorem c_natural_eq_one : (cChart .Natural).val = 1 := by
  have hh := ne_of_gt hbarSI_pos
  have hc := ne_of_gt cSI_pos
  have hm := ne_of_gt gevMassSI_pos
  simp only [cChart, PhysQty.toCoord, UnitChart.scale, UnitChart.baseUnitSI, velocity]
  norm_num
  field_simp

theorem kB_natural_eq_one : (kBChart .Natural).val = 1 := by
  have hh := ne_of_gt hbarSI_pos
  have hc := ne_of_gt cSI_pos
  have hk := ne_of_gt kBSI_pos
  have hm := ne_of_gt gevMassSI_pos
  simp only [kBChart, PhysQty.toCoord, UnitChart.scale, UnitChart.baseUnitSI, kB_dim]
  norm_num
  field_simp

theorem hbar_planck_eq_one : (hbarChart .Planck).val = 1 := by
  have hh := hbarSI_pos
  have hc := cSI_pos
  have hG := GSI_pos
  simp only [hbarChart, PhysQty.toCoord, UnitChart.scale, UnitChart.baseUnitSI, action]
  norm_num
  have h1 : Real.sqrt (hbarSI.siVal * GSI.siVal / cSI.siVal ^ 3) ^ 2 =
      hbarSI.siVal * GSI.siVal / cSI.siVal ^ 3 := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt (hbarSI.siVal * cSI.siVal / GSI.siVal) *
      (Real.sqrt (hbarSI.siVal * GSI.siVal / cSI.siVal ^ 5))⁻¹ =
      cSI.siVal ^ 3 / GSI.siVal := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    have hEq : (hbarSI.siVal * cSI.siVal / GSI.siVal) *
        (hbarSI.siVal * GSI.siVal / cSI.siVal ^ 5)⁻¹ = (cSI.siVal ^ 3 / GSI.siVal) ^ 2 := by
      field_simp
    rw [hEq, Real.sqrt_sq (by positivity)]
  rw [h1, mul_assoc, h2]
  have hprod : hbarSI.siVal * GSI.siVal / cSI.siVal ^ 3 * (cSI.siVal ^ 3 / GSI.siVal) =
      hbarSI.siVal := by field_simp
  rw [hprod, div_self (ne_of_gt hh)]

theorem c_planck_eq_one : (cChart .Planck).val = 1 := by
  have hh := hbarSI_pos
  have hc := cSI_pos
  have hG := GSI_pos
  simp only [cChart, PhysQty.toCoord, UnitChart.scale, UnitChart.baseUnitSI, velocity]
  norm_num
  rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  have hEq : (hbarSI.siVal * GSI.siVal / cSI.siVal ^ 3) *
      (hbarSI.siVal * GSI.siVal / cSI.siVal ^ 5)⁻¹ = cSI.siVal ^ 2 := by
    field_simp
  rw [hEq, Real.sqrt_sq (le_of_lt hc), div_self (ne_of_gt hc)]

theorem G_planck_eq_one : (GChart .Planck).val = 1 := by
  have hh := hbarSI_pos
  have hc := cSI_pos
  have hG := GSI_pos
  simp only [GChart, PhysQty.toCoord, UnitChart.scale, UnitChart.baseUnitSI, G_dim]
  norm_num
  have hpow3 : Real.sqrt (hbarSI.siVal * GSI.siVal / cSI.siVal ^ 3) ^ (3 : ℕ) =
      (hbarSI.siVal * GSI.siVal / cSI.siVal ^ 3) *
      Real.sqrt (hbarSI.siVal * GSI.siVal / cSI.siVal ^ 3) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Real.sq_sqrt (by positivity)]
  have hpow2 : (Real.sqrt (hbarSI.siVal * GSI.siVal / cSI.siVal ^ 5)) ^ 2 =
      hbarSI.siVal * GSI.siVal / cSI.siVal ^ 5 := Real.sq_sqrt (by positivity)
  have hrat : Real.sqrt (hbarSI.siVal * GSI.siVal / cSI.siVal ^ 3) *
      (Real.sqrt (hbarSI.siVal * cSI.siVal / GSI.siVal))⁻¹ =
      GSI.siVal / cSI.siVal ^ 2 := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    have hEq : (hbarSI.siVal * GSI.siVal / cSI.siVal ^ 3) *
        (hbarSI.siVal * cSI.siVal / GSI.siVal)⁻¹ = (GSI.siVal / cSI.siVal ^ 2) ^ 2 := by
      field_simp
    rw [hEq, Real.sqrt_sq (by positivity)]
  rw [hpow3, hpow2]
  have hrearr :
      hbarSI.siVal * GSI.siVal / cSI.siVal ^ 3 *
        Real.sqrt (hbarSI.siVal * GSI.siVal / cSI.siVal ^ 3) *
        (Real.sqrt (hbarSI.siVal * cSI.siVal / GSI.siVal))⁻¹ *
        (hbarSI.siVal * GSI.siVal / cSI.siVal ^ 5)⁻¹ =
      (hbarSI.siVal * GSI.siVal / cSI.siVal ^ 3) *
        (Real.sqrt (hbarSI.siVal * GSI.siVal / cSI.siVal ^ 3) *
          (Real.sqrt (hbarSI.siVal * cSI.siVal / GSI.siVal))⁻¹) *
        (hbarSI.siVal * GSI.siVal / cSI.siVal ^ 5)⁻¹ := by ring
  rw [hrearr, hrat]
  have hsimp :
      hbarSI.siVal * GSI.siVal / cSI.siVal ^ 3 * (GSI.siVal / cSI.siVal ^ 2) *
        (hbarSI.siVal * GSI.siVal / cSI.siVal ^ 5)⁻¹ = GSI.siVal := by field_simp
  rw [hsimp, div_self (ne_of_gt hG)]

theorem kB_planck_eq_one : (kBChart .Planck).val = 1 := by
  have hh := hbarSI_pos
  have hc := cSI_pos
  have hG := GSI_pos
  have hk := kBSI_pos
  simp only [kBChart, PhysQty.toCoord, UnitChart.scale, UnitChart.baseUnitSI, kB_dim]
  norm_num
  have h1 : Real.sqrt (hbarSI.siVal * GSI.siVal / cSI.siVal ^ 3) ^ 2 =
      hbarSI.siVal * GSI.siVal / cSI.siVal ^ 3 := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt (hbarSI.siVal * GSI.siVal / cSI.siVal ^ 5) ^ 2 =
      hbarSI.siVal * GSI.siVal / cSI.siVal ^ 5 := Real.sq_sqrt (by positivity)
  have h3 : Real.sqrt (hbarSI.siVal * cSI.siVal / GSI.siVal) *
      (Real.sqrt (hbarSI.siVal * cSI.siVal ^ 5 / GSI.siVal))⁻¹ =
      (cSI.siVal ^ 2)⁻¹ := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    have hEq : (hbarSI.siVal * cSI.siVal / GSI.siVal) *
        (hbarSI.siVal * cSI.siVal ^ 5 / GSI.siVal)⁻¹ = ((cSI.siVal ^ 2)⁻¹) ^ 2 := by
      field_simp
    rw [hEq, Real.sqrt_sq (by positivity)]
  rw [h1, h2]
  have hrearr :
      hbarSI.siVal * GSI.siVal / cSI.siVal ^ 3 *
        Real.sqrt (hbarSI.siVal * cSI.siVal / GSI.siVal) *
        (hbarSI.siVal * GSI.siVal / cSI.siVal ^ 5)⁻¹ *
        (kBSI.siVal / Real.sqrt (hbarSI.siVal * cSI.siVal ^ 5 / GSI.siVal)) =
      (hbarSI.siVal * GSI.siVal / cSI.siVal ^ 3) *
        (hbarSI.siVal * GSI.siVal / cSI.siVal ^ 5)⁻¹ *
        (Real.sqrt (hbarSI.siVal * cSI.siVal / GSI.siVal) *
          (Real.sqrt (hbarSI.siVal * cSI.siVal ^ 5 / GSI.siVal))⁻¹) * kBSI.siVal := by
    rw [div_eq_mul_inv kBSI.siVal (Real.sqrt (hbarSI.siVal * cSI.siVal ^ 5 / GSI.siVal))]
    ring
  rw [hrearr, h3]
  have hsimp :
      hbarSI.siVal * GSI.siVal / cSI.siVal ^ 3 *
        (hbarSI.siVal * GSI.siVal / cSI.siVal ^ 5)⁻¹ * (cSI.siVal ^ 2)⁻¹ * kBSI.siVal =
      kBSI.siVal := by field_simp
  rw [hsimp, div_self (ne_of_gt hk)]

theorem two_pi_mul_hbarChart_SI :
    2 * Real.pi * (hbarChart .SI).val = (PhysConstSI.h_J_s : ℝ) := by
  simp only [hbarChart, PhysQty.toCoord, UnitChart.scale_SI, div_one]
  exact two_pi_mul_hbarSI

theorem hbar_si_ne_one : (hbarChart .SI).val ≠ 1 := by
  simp only [hbarChart, PhysQty.toCoord, UnitChart.scale_SI, div_one]
  have hlt := hbarSI_interval_43.2
  linarith [show (1054571818 : ℝ) / (10 : ℝ) ^ 43 < 1 by norm_num]

theorem hbar_pos (U : UnitChart) : (0 : ℝ) < (hbarChart U).val :=
  div_pos hbarSI_pos (U.scale_pos action)

theorem c_pos (U : UnitChart) : (0 : ℝ) < (cChart U).val :=
  div_pos cSI_pos (U.scale_pos velocity)

theorem G_pos (U : UnitChart) : (0 : ℝ) < (GChart U).val :=
  div_pos GSI_pos (U.scale_pos G_dim)

theorem alpha_chart_invariant (U V : UnitChart) :
    (alphaFineStructure.toCoord U).val = (alphaFineStructure.toCoord V).val :=
  PhysQty.toCoord_dimensionless_invariant U V alphaFineStructure

theorem alpha_not_collapsed_to_one (U : UnitChart) :
    (1 : ℝ) / 138 < (alphaFineStructure.toCoord U).val ∧
    (alphaFineStructure.toCoord U).val < 1 / 137 ∧
    (alphaFineStructure.toCoord U).val ≠ 1 := by
  simp only [PhysQty.toCoord, alphaFineStructure, UnitChart.scale_dimensionless, div_one]
  norm_num

theorem meter_ne_planckLength_in_SI :
    (oneMeter.toCoord .SI).val ≠ (planckLength.toCoord .SI).val ∧
    (10 : ℝ) ^ 34 * (planckLength.toCoord .SI).val < (oneMeter.toCoord .SI).val := by
  have hlt : (10 : ℝ) ^ 34 * (planckLength.toCoord .SI).val < (oneMeter.toCoord .SI).val := by
    simp only [PhysQty.toCoord, oneMeter, planckLength, UnitChart.scale_SI, div_one]
    have hsq : hbarSI.siVal * GSI.siVal / cSI.siVal ^ 3 < ((10 : ℝ) ^ 34)⁻¹ ^ 2 := by
      have hhi := hbarSI_interval_43.2
      have hc : cSI.siVal = 299792458 := by unfold cSI PhysConstSI.c_m_per_s; push_cast; rfl
      have hG : GSI.siVal = 667430 / (10 : ℝ) ^ 16 := rfl
      have hGpos : (0 : ℝ) < GSI.siVal := GSI_pos
      have hcpos : (0 : ℝ) < cSI.siVal ^ 3 := by positivity
      calc hbarSI.siVal * GSI.siVal / cSI.siVal ^ 3
          < ((1054571818 : ℝ) / (10 : ℝ) ^ 43) * GSI.siVal / cSI.siVal ^ 3 := by
            gcongr
        _ < ((10 : ℝ) ^ 34)⁻¹ ^ 2 := by
            rw [hc, hG]; norm_num
    have hsqrt : Real.sqrt (hbarSI.siVal * GSI.siVal / cSI.siVal ^ 3) < ((10 : ℝ) ^ 34)⁻¹ := by
      rw [Real.sqrt_lt' (by positivity)]
      exact hsq
    have hpos : (0 : ℝ) < (10 : ℝ) ^ 34 := by positivity
    have hmul := mul_lt_mul_of_pos_left hsqrt hpos
    rwa [mul_inv_cancel₀ (ne_of_gt hpos)] at hmul
  refine ⟨?_, hlt⟩
  have hlp_pos : 0 < (planckLength.toCoord .SI).val := by
    simp only [PhysQty.toCoord, planckLength, UnitChart.scale_SI, div_one]
    have hh := hbarSI_pos
    have hG := GSI_pos
    have hc := cSI_pos
    positivity
  linarith

end PhysConst

class NaturalUnits where
  hbar_eq_one : (PhysConst.hbarChart .Natural).val = 1
  c_eq_one    : (PhysConst.cChart .Natural).val = 1
  kB_eq_one   : (PhysConst.kBChart .Natural).val = 1

class PlanckUnits where
  hbar_eq_one : (PhysConst.hbarChart .Planck).val = 1
  c_eq_one    : (PhysConst.cChart .Planck).val = 1
  G_eq_one    : (PhysConst.GChart .Planck).val = 1
  kB_eq_one   : (PhysConst.kBChart .Planck).val = 1

noncomputable instance : NaturalUnits where
  hbar_eq_one := PhysConst.hbar_natural_eq_one
  c_eq_one := PhysConst.c_natural_eq_one
  kB_eq_one := PhysConst.kB_natural_eq_one

noncomputable instance : PlanckUnits where
  hbar_eq_one := PhysConst.hbar_planck_eq_one
  c_eq_one := PhysConst.c_planck_eq_one
  G_eq_one := PhysConst.G_planck_eq_one
  kB_eq_one := PhysConst.kB_planck_eq_one

assert_pure_kernel UnitChart.basisMatrix_kB_temp_entry
assert_pure_kernel UnitChart.basisDet_values
assert_pure_kernel UnitChart.basisDet_ne_zero
assert_pure_kernel UnitChart.rank_lt_five
assert_pure_kernel UnitChart.baseUnitSI_pos
assert_pure_kernel UnitChart.scale_pos
assert_pure_kernel UnitChart.scale_dimensionless
assert_pure_kernel UnitChart.scale_SI
assert_pure_kernel PhysQty.toCoord_toPhysQty
assert_pure_kernel Coord.toPhysQty_toCoord
assert_pure_kernel PhysQty.toCoord_dimensionless_invariant
assert_pure_kernel PhysConst.hSI_pos
assert_pure_kernel PhysConst.hbarSI_pos
assert_pure_kernel PhysConst.cSI_pos
assert_pure_kernel PhysConst.eChargeSI_pos
assert_pure_kernel PhysConst.kBSI_pos
assert_pure_kernel PhysConst.gevMassSI_pos
assert_pure_kernel PhysConst.cSI_eq_physConstSI
assert_pure_kernel PhysConst.hSI_eq_physConstSI
assert_pure_kernel PhysConst.eChargeSI_eq_physConstSI
assert_pure_kernel PhysConst.kBSI_eq_physConstSI
assert_pure_kernel PhysConst.gevMassSI_eq_def
assert_pure_kernel PhysConst.two_pi_mul_hbarSI
assert_pure_kernel PhysConst.two_pi_mul_hbarChart_SI
assert_pure_kernel PhysConst.hbarSI_interval_43
assert_pure_kernel PhysConst.hbarSI_interval_46
assert_pure_kernel PhysConst.hbar_natural_eq_one
assert_pure_kernel PhysConst.c_natural_eq_one
assert_pure_kernel PhysConst.kB_natural_eq_one
assert_pure_kernel PhysConst.hbar_planck_eq_one
assert_pure_kernel PhysConst.c_planck_eq_one
assert_pure_kernel PhysConst.G_planck_eq_one
assert_pure_kernel PhysConst.kB_planck_eq_one
assert_pure_kernel PhysConst.hbar_si_ne_one
assert_pure_kernel PhysConst.hbar_pos
assert_pure_kernel PhysConst.c_pos
assert_pure_kernel PhysConst.G_pos
assert_pure_kernel PhysConst.alpha_chart_invariant
assert_pure_kernel PhysConst.alpha_not_collapsed_to_one
assert_pure_kernel PhysConst.meter_ne_planckLength_in_SI

end PhysProof
