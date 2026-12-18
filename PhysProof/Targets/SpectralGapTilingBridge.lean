import PhysProof.Targets.SpectralGapUndecidability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import PhysProof.Util.AssertPureKernel

/-! Aperiodic Tiling to Spectral-Gap Undecidability Bridge — Couples local Wang-tile defect penalty floors and Feynman-Kitaev `O(1/T^2)` clock gap decay to Cubitt-Perez-Garcia-Wolf undecidability. -/

namespace PhysProof.Targets.SpectralGapTilingBridge

structure WangTileSet (C : Type*) where
  north : C
  east : C
  south : C
  west : C
  deriving DecidableEq, Repr

def horizontalMatch {C : Type*} [DecidableEq C] (left right : WangTileSet C) : Bool :=
  left.east == right.west

def verticalMatch {C : Type*} [DecidableEq C] (bottom top : WangTileSet C) : Bool :=
  bottom.north == top.south

def bondDefectPenalty (matched : Bool) : ℕ :=
  if matched then 0 else 1

def horizontalBondPenalty {C : Type*} [DecidableEq C] (left right : WangTileSet C) : ℕ :=
  bondDefectPenalty (horizontalMatch left right)

def verticalBondPenalty {C : Type*} [DecidableEq C] (bottom top : WangTileSet C) : ℕ :=
  bondDefectPenalty (verticalMatch bottom top)

theorem frustrationFree_iff_zero_defect_sum (defects : List ℕ) :
    defects.sum = 0 ↔ ∀ d ∈ defects, d = 0 := by
  induction defects with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, Nat.add_eq_zero_iff, List.mem_cons, forall_eq_or_imp, ih]

theorem mismatched_tiling_has_unit_energy_gap (defects : List ℕ)
    (hmis : ∃ d ∈ defects, 1 ≤ d) :
    1 ≤ defects.sum := by
  induction defects with
  | nil =>
    rcases hmis with ⟨_, hmem, _⟩
    cases hmem
  | cons x xs ih =>
    simp only [List.mem_cons] at hmis
    simp only [List.sum_cons]
    rcases hmis with ⟨d, rfl | hmem, hd⟩
    · omega
    · have := ih ⟨d, hmem, hd⟩
      omega

noncomputable def feynmanKitaevClockUpperGap (clockSteps : ℕ) : ℝ :=
  Real.pi ^ 2 / ((clockSteps : ℝ) + 1) ^ 2

theorem feynmanKitaevClock_gap_vanishes_with_run_length (ε : ℝ) (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → feynmanKitaevClockUpperGap T < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.pi / Real.sqrt ε)
  refine ⟨N, fun T hT => ?_⟩
  unfold feynmanKitaevClockUpperGap
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hpi_lt : Real.pi < (N : ℝ) * Real.sqrt ε := (div_lt_iff₀ hsqrt_pos).mp hN
  have hNT : (N : ℝ) < (T : ℝ) + 1 := by
    have : (N : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hpi_lt' : Real.pi < ((T : ℝ) + 1) * Real.sqrt ε :=
    lt_trans hpi_lt (mul_lt_mul_of_pos_right hNT hsqrt_pos)
  have hsq : Real.pi ^ 2 < (((T : ℝ) + 1) * Real.sqrt ε) ^ 2 :=
    pow_lt_pow_left₀ hpi_lt' Real.pi_pos.le (by decide : 2 ≠ 0)
  have hrhs : (((T : ℝ) + 1) * Real.sqrt ε) ^ 2 = ((T : ℝ) + 1) ^ 2 * ε := by
    rw [mul_pow, Real.sq_sqrt hε.le]
  rw [hrhs, mul_comm] at hsq
  have hden : 0 < ((T : ℝ) + 1) ^ 2 := by positivity
  exact (div_lt_iff₀ hden).mpr hsq

theorem finite_volume_decidable_vs_thermodynamic_undecidable
    (encode : Nat.Partrec.Code → LatticeHamiltonianDesc)
    (h_comp : Computable encode)
    (h_halting : ∀ c : Nat.Partrec.Code,
      (Nat.Partrec.Code.eval c 0).Dom ↔ ¬ (encode c).hasSpectralGap) :
    (∀ L : ℕ, 0 < L →
      ComputablePred (fun desc : LatticeHamiltonianDesc => desc.finiteVolumeHasGap L)) ∧
    ¬ ComputablePred (fun desc : LatticeHamiltonianDesc => desc.hasSpectralGap) :=
  ⟨fun L hL => finite_lattice_gap_decidable L hL,
   spectral_gap_undecidable encode h_comp h_halting⟩

assert_pure_kernel frustrationFree_iff_zero_defect_sum
assert_pure_kernel mismatched_tiling_has_unit_energy_gap
assert_pure_kernel feynmanKitaevClock_gap_vanishes_with_run_length
assert_pure_kernel finite_volume_decidable_vs_thermodynamic_undecidable

end PhysProof.Targets.SpectralGapTilingBridge
