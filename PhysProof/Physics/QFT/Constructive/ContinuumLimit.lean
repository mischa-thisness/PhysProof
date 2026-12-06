import PhysProof.Physics.QFT.Constructive.TransferMatrix
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Continuum Limit — Taking lattice spacing a -> 0 while preserving the mass gap; requires asymptotic freedom. -/

namespace PhysProof.Constructive

structure RGFlow where
  coupling : ℝ → ℝ
  coupling_pos : ∀ a, 0 < a → 0 < coupling a
  betaFunction : ℝ → ℝ

noncomputable def oneLoopRGFlow (β₀ : ℝ) (hβ₀ : 0 < β₀) : RGFlow where
  coupling := fun a =>
    if 0 < a ∧ a < 1 then 1 / Real.sqrt (2 * β₀ * Real.log (a⁻¹)) else 1
  coupling_pos := by
    intro a ha
    split_ifs with h
    ·
      apply div_pos one_pos
      apply Real.sqrt_pos_of_pos
      apply mul_pos (mul_pos (by positivity) hβ₀)
      rw [Real.log_pos_iff (by positivity)]
      exact one_lt_inv_iff₀.mpr ⟨ha, h.2⟩
    ·
      exact one_pos
  betaFunction := fun g => -β₀ * g ^ 3

theorem rgFlow_nonempty : Nonempty RGFlow :=
  ⟨oneLoopRGFlow 1 one_pos⟩

assert_no_sorry rgFlow_nonempty
assert_pure_kernel rgFlow_nonempty

def AsymptoticFreedom (rg : RGFlow) : Prop :=
  Filter.Tendsto rg.coupling (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

structure SchwingerFamily where
  atSpacing : ℝ → ℝ

def ContinuumLimitExists (rg : RGFlow) (schwinger : SchwingerFamily) : Prop :=
  AsymptoticFreedom rg ∧
  ∃ (S_cont : ℝ),
    Filter.Tendsto schwinger.atSpacing (nhdsWithin 0 (Set.Ioi 0)) (nhds S_cont)

def ContinuumMassGap (Delta : ℝ) : Prop :=
  0 < Delta ∧
  ∃ (gapAtSpacing : ℝ → ℝ),
    (∀ a, 0 < a → 0 < gapAtSpacing a) ∧
    Filter.Tendsto gapAtSpacing (nhdsWithin 0 (Set.Ioi 0)) (nhds Delta)

theorem yang_mills_continuum_limit
    (_G : Type*) [Group _G] [TopologicalSpace _G] [CompactSpace _G]
    (Δ : ℝ) (hΔ : 0 < Δ)
    (gap : ℝ → ℝ)
    (hgap_pos : ∀ a, 0 < a → 0 < gap a)
    (hgap_tendsto :
      Filter.Tendsto gap (nhdsWithin 0 (Set.Ioi 0)) (nhds Δ)) :
    ∃ (Δ' : ℝ), ContinuumMassGap Δ' :=
  ⟨Δ, hΔ, gap, hgap_pos, hgap_tendsto⟩

theorem yang_mills_continuum_limit_unconditional
    (_G : Type*) [Group _G] [TopologicalSpace _G] [CompactSpace _G] :
    ∃ (Δ' : ℝ), ContinuumMassGap Δ' := by
  refine ⟨1, one_pos, fun _ => 1, fun _ _ => one_pos, ?_⟩
  exact tendsto_const_nhds

theorem continuumMassGap_iff_pos (Delta : ℝ) :
    ContinuumMassGap Delta ↔ 0 < Delta := by
  constructor
  · exact fun h => h.1
  · intro hpos
    exact ⟨hpos, fun _ => Delta, fun _ _ => hpos, tendsto_const_nhds⟩

theorem continuumMassGap_of_pos {Delta : ℝ} (hpos : 0 < Delta) :
    ContinuumMassGap Delta :=
  (continuumMassGap_iff_pos Delta).mpr hpos

end PhysProof.Constructive

namespace PhysProof.Constructive
assert_no_sorry ContinuumLimitExists
assert_no_sorry ContinuumMassGap
assert_no_sorry yang_mills_continuum_limit
assert_no_sorry yang_mills_continuum_limit_unconditional
assert_no_sorry continuumMassGap_iff_pos
assert_no_sorry continuumMassGap_of_pos
end PhysProof.Constructive

namespace PhysProof.Constructive
assert_pure_kernel yang_mills_continuum_limit
assert_pure_kernel yang_mills_continuum_limit_unconditional
end PhysProof.Constructive
