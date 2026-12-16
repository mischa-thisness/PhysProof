import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Util.AssertNoSorry
import PhysProof.Physics.CondensedMatter.BKTUniversalJump
import PhysProof.Util.AssertPureKernel
import PhysProof.Validation.Falsifiability
import PhysProof.Validation.TestablePrediction

/-! BKT Bishop-Reppy E3 Test — Nelson-Kosterlitz universal jump vs 1978 ⁴He film experiment. -/

set_option linter.style.longLine false

namespace PhysProof

noncomputable section

open PhysProof.Physics.CondensedMatter.BKTUniversalJump

def bktSurfaceDensityPerTempDim : Dimension :=
  Dimension.mass_ - (2 : ℤ) • Dimension.length_ - Dimension.temperature_

def he4AtomMassSI : ℝ :=
  66464791 / 10 ^ 34

def boltzmannSI : ℝ :=
  1380649 / 10 ^ 29

def hbarSI : ℝ :=
  1054571817 / 10 ^ 43

def bishop_reppy_1978_universal_jump_si : Measurement where
  experimentName := "2D ⁴He film BKT universal superfluid density jump ρ_s(T_KT⁻)/T_KT (SI)"
  source := "Bishop & Reppy, J. Phys. Colloques 39, C6-339 (1978); PRL 40, 1727 (1978)"
  doi := "10.1051/jphyscol:19786151"
  year := 1978
  value := 350 / 10 ^ 10
  uncertainty := 455 / 10 ^ 11
  uncertainty_nonneg := by norm_num
  dimension := bktSurfaceDensityPerTempDim

def bishop_reppy_1978_universal_jump_cgs : Measurement where
  experimentName := "2D ⁴He film BKT universal superfluid density jump ρ_s(T_KT⁻)/T_KT (CGS)"
  source := "Bishop & Reppy, J. Phys. Colloques 39, C6-339 (1978); PRL 40, 1727 (1978)"
  doi := "10.1051/jphyscol:19786151"
  year := 1978
  value := 350 / 10 ^ 11
  uncertainty := 455 / 10 ^ 12
  uncertainty_nonneg := by norm_num
  dimension := bktSurfaceDensityPerTempDim

inductive BKTBishopReppyUniversalJumpTest : Type

noncomputable instance : TestablePrediction BKTBishopReppyUniversalJumpTest where
  theoreticalBound := Set.Icc (30 / 10 ^ 9 : ℝ) (40 / 10 ^ 9)
  measurement := bishop_reppy_1978_universal_jump_si

instance : PriorRegimeOf BKTBishopReppyUniversalJumpTest where
  priorRegime := .DirectPriorFree
  priorNote := "Direct torsional-oscillator measurement of 2D 4He film BKT universal superfluid density jump ratio rho_s(T_KT^-)/T_KT = 3.50e-9 g cm^-2 K^-1 +/- 13% (3.50e-8 +/- 0.455e-8 kg m^-2 K^-1), Bishop & Reppy (1978, J. Phys. Colloques 39, C6-339; PRL 40, 1727), confronted directly with zero-parameter Nelson-Kosterlitz prediction."

def stiffnessJumpFromHbar (K hbar m kB : ℝ) : ℝ :=
  K * (m ^ 2 * kB / hbar ^ 2)

theorem stiffnessJumpFromHbar_critical_eq (hbar m kB : ℝ) :
    stiffnessJumpFromHbar ktCriticalStiffness hbar m kB =
      nelsonKosterlitzJumpFromHbar hbar m kB :=
  rfl

theorem bkt_universal_jump_hbar_eq_h_codata :
    nelsonKosterlitzJumpFromHbar hbarSI he4AtomMassSI boltzmannSI =
      nelsonKosterlitzJumpFromPlanck (2 * Real.pi * hbarSI) he4AtomMassSI boltzmannSI :=
  nelsonKosterlitzJump_hbar_eq_planck hbarSI he4AtomMassSI boltzmannSI
    (by unfold hbarSI; norm_num)

theorem bkt_nelson_kosterlitz_jump_si_bounds :
    nelsonKosterlitzJumpFromHbar hbarSI he4AtomMassSI boltzmannSI ∈
      Set.Ioo (3490 / 10 ^ 11 : ℝ) (3492 / 10 ^ 11) := by
  unfold nelsonKosterlitzJumpFromHbar ktCriticalStiffness hbarSI he4AtomMassSI boltzmannSI
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hfac_pos :
      (0 : ℝ) < (66464791 / 10 ^ 34 : ℝ) ^ 2 * (1380649 / 10 ^ 29) / (1054571817 / 10 ^ 43) ^ 2 := by
    positivity
  have hrw :
      2 / Real.pi *
          ((66464791 / 10 ^ 34 : ℝ) ^ 2 * (1380649 / 10 ^ 29) / (1054571817 / 10 ^ 43) ^ 2) =
        (2 * ((66464791 / 10 ^ 34 : ℝ) ^ 2 * (1380649 / 10 ^ 29) / (1054571817 / 10 ^ 43) ^ 2)) /
          Real.pi := by
    ring
  rw [hrw, Set.mem_Ioo]
  constructor
  · rw [lt_div_iff₀ hpi_pos]
    calc
      (3490 / 10 ^ 11 : ℝ) * Real.pi
        < (3490 / 10 ^ 11 : ℝ) * 3.1416 := by nlinarith
      _ < 2 * ((66464791 / 10 ^ 34 : ℝ) ^ 2 * (1380649 / 10 ^ 29) /
            (1054571817 / 10 ^ 43) ^ 2) := by norm_num
  · rw [div_lt_iff₀ hpi_pos]
    calc
      2 * ((66464791 / 10 ^ 34 : ℝ) ^ 2 * (1380649 / 10 ^ 29) / (1054571817 / 10 ^ 43) ^ 2)
        < (3492 / 10 ^ 11 : ℝ) * 3.1415 := by norm_num
      _ < (3492 / 10 ^ 11 : ℝ) * Real.pi := by nlinarith

theorem bkt_nelson_kosterlitz_jump_cgs_bounds :
    (1 / 10 : ℝ) * nelsonKosterlitzJumpFromHbar hbarSI he4AtomMassSI boltzmannSI ∈
      Set.Ioo (3490 / 10 ^ 12 : ℝ) (3492 / 10 ^ 12) := by
  have hsi := bkt_nelson_kosterlitz_jump_si_bounds
  rw [Set.mem_Ioo] at hsi ⊢
  constructor <;> linarith [hsi.1, hsi.2]

theorem bkt_bishop_reppy_universal_jump_consistent :
    TestablePrediction.isConsistent (alpha := BKTBishopReppyUniversalJumpTest) := by
  change bishop_reppy_1978_universal_jump_si.consistentWith
    (Set.Icc (30 / 10 ^ 9 : ℝ) (40 / 10 ^ 9))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [bishop_reppy_1978_universal_jump_si] <;> norm_num

theorem bkt_bishop_reppy_direct_prior_free :
    PriorRegimeOf.priorRegime (α := BKTBishopReppyUniversalJumpTest) =
      PriorRegime.DirectPriorFree ∧
    (PriorRegimeOf.priorRegime (α := BKTBishopReppyUniversalJumpTest)).isRegistryAdmissible =
      true :=
  ⟨rfl, rfl⟩

theorem bkt_nelson_kosterlitz_mem_bishop_reppy_interval :
    nelsonKosterlitzJumpFromHbar hbarSI he4AtomMassSI boltzmannSI ∈
      bishop_reppy_1978_universal_jump_si.interval ∧
    (1 / 10 : ℝ) * nelsonKosterlitzJumpFromHbar hbarSI he4AtomMassSI boltzmannSI ∈
      bishop_reppy_1978_universal_jump_cgs.interval ∧
    |nelsonKosterlitzJumpFromHbar hbarSI he4AtomMassSI boltzmannSI -
        (bishop_reppy_1978_universal_jump_si.value : ℝ)| < 1 / 10 ^ 10 := by
  have hsi := bkt_nelson_kosterlitz_jump_si_bounds
  have hcgs := bkt_nelson_kosterlitz_jump_cgs_bounds
  rw [Set.mem_Ioo] at hsi hcgs
  refine ⟨?_, ?_, ?_⟩
  · unfold Measurement.interval
    rw [Set.mem_Icc]
    simp only [bishop_reppy_1978_universal_jump_si]
    push_cast
    constructor <;> linarith [hsi.1, hsi.2]
  · unfold Measurement.interval
    rw [Set.mem_Icc]
    simp only [bishop_reppy_1978_universal_jump_cgs]
    push_cast
    constructor <;> linarith [hcgs.1, hcgs.2]
  · simp only [bishop_reppy_1978_universal_jump_si]
    push_cast
    rw [abs_lt]
    constructor <;> linarith [hsi.1, hsi.2]

theorem bkt_wrong_stiffness_half_refuted :
    stiffnessJumpFromHbar (1 / Real.pi) hbarSI he4AtomMassSI boltzmannSI <
      (bishop_reppy_1978_universal_jump_si.value : ℝ) -
        bishop_reppy_1978_universal_jump_si.uncertainty ∧
    stiffnessJumpFromHbar (1 / Real.pi) hbarSI he4AtomMassSI boltzmannSI ∉
      bishop_reppy_1978_universal_jump_si.interval ∧
    ¬ bishop_reppy_1978_universal_jump_si.consistentWith (Set.Iic (20 / 10 ^ 9 : ℝ)) ∧
    ∀ (T : Prop),
      (T → bishop_reppy_1978_universal_jump_si.consistentWith (Set.Iic (20 / 10 ^ 9 : ℝ))) →
      ¬ T := by
  have hhalf_eq :
      stiffnessJumpFromHbar (1 / Real.pi) hbarSI he4AtomMassSI boltzmannSI =
        (1 / 2 : ℝ) * nelsonKosterlitzJumpFromHbar hbarSI he4AtomMassSI boltzmannSI := by
    unfold stiffnessJumpFromHbar nelsonKosterlitzJumpFromHbar ktCriticalStiffness
    ring
  have hsi := bkt_nelson_kosterlitz_jump_si_bounds
  rw [Set.mem_Ioo] at hsi
  have hlt :
      stiffnessJumpFromHbar (1 / Real.pi) hbarSI he4AtomMassSI boltzmannSI <
        (bishop_reppy_1978_universal_jump_si.value : ℝ) -
          bishop_reppy_1978_universal_jump_si.uncertainty := by
    rw [hhalf_eq]
    simp only [bishop_reppy_1978_universal_jump_si]
    push_cast
    linarith [hsi.2]
  have hnotmem :
      stiffnessJumpFromHbar (1 / Real.pi) hbarSI he4AtomMassSI boltzmannSI ∉
        bishop_reppy_1978_universal_jump_si.interval := by
    intro hmem
    unfold Measurement.interval at hmem
    rw [Set.mem_Icc] at hmem
    linarith [hmem.1, hlt]
  have hnotcons :
      ¬ bishop_reppy_1978_universal_jump_si.consistentWith (Set.Iic (20 / 10 ^ 9 : ℝ)) := by
    intro hcons
    have hval := hcons bishop_reppy_1978_universal_jump_si.value_mem_interval
    simp only [Set.mem_Iic, bishop_reppy_1978_universal_jump_si] at hval
    push_cast at hval
    norm_num at hval
  exact ⟨hlt, hnotmem, hnotcons, fun _ hT => Measurement.falsifies hT hnotcons⟩

theorem bkt_wrong_stiffness_double_refuted :
    (bishop_reppy_1978_universal_jump_si.value : ℝ) +
        bishop_reppy_1978_universal_jump_si.uncertainty <
      stiffnessJumpFromHbar (4 / Real.pi) hbarSI he4AtomMassSI boltzmannSI ∧
    stiffnessJumpFromHbar (4 / Real.pi) hbarSI he4AtomMassSI boltzmannSI ∉
      bishop_reppy_1978_universal_jump_si.interval ∧
    ¬ bishop_reppy_1978_universal_jump_si.consistentWith (Set.Ici (60 / 10 ^ 9 : ℝ)) ∧
    ∀ (T : Prop),
      (T → bishop_reppy_1978_universal_jump_si.consistentWith (Set.Ici (60 / 10 ^ 9 : ℝ))) →
      ¬ T := by
  have hdouble_eq :
      stiffnessJumpFromHbar (4 / Real.pi) hbarSI he4AtomMassSI boltzmannSI =
        2 * nelsonKosterlitzJumpFromHbar hbarSI he4AtomMassSI boltzmannSI := by
    unfold stiffnessJumpFromHbar nelsonKosterlitzJumpFromHbar ktCriticalStiffness
    ring
  have hsi := bkt_nelson_kosterlitz_jump_si_bounds
  rw [Set.mem_Ioo] at hsi
  have hgt :
      (bishop_reppy_1978_universal_jump_si.value : ℝ) +
          bishop_reppy_1978_universal_jump_si.uncertainty <
        stiffnessJumpFromHbar (4 / Real.pi) hbarSI he4AtomMassSI boltzmannSI := by
    rw [hdouble_eq]
    simp only [bishop_reppy_1978_universal_jump_si]
    push_cast
    linarith [hsi.1]
  have hnotmem :
      stiffnessJumpFromHbar (4 / Real.pi) hbarSI he4AtomMassSI boltzmannSI ∉
        bishop_reppy_1978_universal_jump_si.interval := by
    intro hmem
    unfold Measurement.interval at hmem
    rw [Set.mem_Icc] at hmem
    linarith [hmem.2, hgt]
  have hnotcons :
      ¬ bishop_reppy_1978_universal_jump_si.consistentWith (Set.Ici (60 / 10 ^ 9 : ℝ)) := by
    intro hcons
    have hval := hcons bishop_reppy_1978_universal_jump_si.value_mem_interval
    simp only [Set.mem_Ici, bishop_reppy_1978_universal_jump_si] at hval
    push_cast at hval
    norm_num at hval
  exact ⟨hgt, hnotmem, hnotcons, fun _ hT => Measurement.falsifies hT hnotcons⟩

theorem bkt_bishop_reppy_e3_empirical_bridge :
    (nelsonKosterlitzJumpFromHbar hbarSI he4AtomMassSI boltzmannSI =
      nelsonKosterlitzJumpFromPlanck (2 * Real.pi * hbarSI) he4AtomMassSI boltzmannSI) ∧
    (nelsonKosterlitzJumpFromHbar hbarSI he4AtomMassSI boltzmannSI ∈
      Set.Ioo (3490 / 10 ^ 11 : ℝ) (3492 / 10 ^ 11)) ∧
    ((1 / 10 : ℝ) * nelsonKosterlitzJumpFromHbar hbarSI he4AtomMassSI boltzmannSI ∈
      Set.Ioo (3490 / 10 ^ 12 : ℝ) (3492 / 10 ^ 12)) ∧
    (nelsonKosterlitzJumpFromHbar hbarSI he4AtomMassSI boltzmannSI ∈
      bishop_reppy_1978_universal_jump_si.interval) ∧
    TestablePrediction.isConsistent (alpha := BKTBishopReppyUniversalJumpTest) ∧
    (PriorRegimeOf.priorRegime (α := BKTBishopReppyUniversalJumpTest) =
      PriorRegime.DirectPriorFree) ∧
    (stiffnessJumpFromHbar (1 / Real.pi) hbarSI he4AtomMassSI boltzmannSI ∉
      bishop_reppy_1978_universal_jump_si.interval ∧
      stiffnessJumpFromHbar (4 / Real.pi) hbarSI he4AtomMassSI boltzmannSI ∉
        bishop_reppy_1978_universal_jump_si.interval) ∧
    (∀ x₀ : ℝ, 0 < x₀ →
      Filter.Tendsto (fun ℓ : ℝ => ktStiffness (ktSeparatrix x₀ ℓ))
        Filter.atTop (nhds ktCriticalStiffness)) :=
  ⟨bkt_universal_jump_hbar_eq_h_codata,
    bkt_nelson_kosterlitz_jump_si_bounds,
    bkt_nelson_kosterlitz_jump_cgs_bounds,
    bkt_nelson_kosterlitz_mem_bishop_reppy_interval.1,
    bkt_bishop_reppy_universal_jump_consistent,
    bkt_bishop_reppy_direct_prior_free.1,
    ⟨bkt_wrong_stiffness_half_refuted.2.1, bkt_wrong_stiffness_double_refuted.2.1⟩,
    fun _ hx₀ => (ktSeparatrix_solves_rg_and_approaches_critical_stiffness hx₀).2⟩

end

assert_no_sorry bkt_universal_jump_hbar_eq_h_codata
assert_pure_kernel bkt_universal_jump_hbar_eq_h_codata
assert_no_sorry bkt_nelson_kosterlitz_jump_si_bounds
assert_pure_kernel bkt_nelson_kosterlitz_jump_si_bounds
assert_no_sorry bkt_nelson_kosterlitz_jump_cgs_bounds
assert_pure_kernel bkt_nelson_kosterlitz_jump_cgs_bounds
assert_no_sorry bkt_bishop_reppy_universal_jump_consistent
assert_pure_kernel bkt_bishop_reppy_universal_jump_consistent
assert_no_sorry bkt_nelson_kosterlitz_mem_bishop_reppy_interval
assert_pure_kernel bkt_nelson_kosterlitz_mem_bishop_reppy_interval
assert_no_sorry bkt_wrong_stiffness_half_refuted
assert_pure_kernel bkt_wrong_stiffness_half_refuted
assert_no_sorry bkt_wrong_stiffness_double_refuted
assert_pure_kernel bkt_wrong_stiffness_double_refuted
assert_no_sorry bkt_bishop_reppy_e3_empirical_bridge
assert_pure_kernel bkt_bishop_reppy_e3_empirical_bridge

end PhysProof
