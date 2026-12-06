import PhysProof.Foundations.Cognition.AwarenessBridge

/-! The A2 constraint, in CogArch-ADL's own syntax — The constructive answer to the census finding that A2 (thermodynamic grounding) arrives ZERO times across the eleven-paper CMCB. -/

namespace PhysProof

namespace Cognition

structure ADLConstraint (State : Type*) where
  guard : State → Prop
  assert_ : State → Prop

def ADLConstraint.Holds {State : Type*} (c : ADLConstraint State) : Prop :=
  ∀ s : State, c.guard s → c.assert_ s

structure MeteredAgentState where
  power_W : ℝ
  temp_K : ℝ
  eraseRate : ℝ

def a2LandauerConstraint : ADLConstraint MeteredAgentState where
  guard s := s.power_W = 20 ∧ s.temp_K = 310
  assert_ s := s.eraseRate < 68 / 10 * 10 ^ 21

theorem a2Landauer_entailed_by_physics
    (l : ℝ) (hlo : (6931 : ℝ) / 10000 < l) (hhi : l < 6932 / 10000)
    (s : MeteredAgentState)
    (hguard : a2LandauerConstraint.guard s)
    (hrate : 0 ≤ s.eraseRate)
    (hlandauer : s.eraseRate * ((1380649 : ℝ) / 10 ^ 29 * s.temp_K * l)
      ≤ s.power_W) :
    a2LandauerConstraint.assert_ s := by
  obtain ⟨hp, hT⟩ := hguard
  show s.eraseRate < 68 / 10 * 10 ^ 21
  rw [hT] at hlandauer
  rw [hp] at hlandauer
  nlinarith [hlandauer, hrate, hlo, hhi]

def a2FinitudeConstraint (X : Type*) [PseudoMetricSpace X]
    (S : Set X) (hK : IsCompact S) : ADLConstraint ℝ where
  guard ε := 0 < ε
  assert_ ε := ∃ net ⊆ S, net.Finite ∧ S ⊆ ⋃ x ∈ net, Metric.ball x ε

theorem a2Finitude_holds (X : Type*) [PseudoMetricSpace X]
    (S : Set X) (hK : IsCompact S) :
    (a2FinitudeConstraint X S hK).Holds := fun _ε hε =>
  finitePrecision_finite_net S hK hε

noncomputable def landauerCeiling (P T l : ℝ) : ℝ :=
  P / ((1380649 : ℝ) / 10 ^ 29 * T * l)

def a2LandauerConstraintAt (P T l : ℝ) : ADLConstraint MeteredAgentState where
  guard s := s.power_W = P ∧ s.temp_K = T
  assert_ s := s.eraseRate ≤ landauerCeiling P T l

theorem a2LandauerAt_entailed_by_physics (P T l : ℝ) (hT : 0 < T) (hl : 0 < l)
    (s : MeteredAgentState)
    (hguard : (a2LandauerConstraintAt P T l).guard s)
    (hlandauer : s.eraseRate * ((1380649 : ℝ) / 10 ^ 29 * s.temp_K * l)
      ≤ s.power_W) :
    (a2LandauerConstraintAt P T l).assert_ s := by
  obtain ⟨hp, hTeq⟩ := hguard
  show s.eraseRate ≤ landauerCeiling P T l
  rw [hTeq, hp] at hlandauer
  have hden : (0 : ℝ) < (1380649 : ℝ) / 10 ^ 29 * T * l := by positivity
  rw [landauerCeiling, le_div_iff₀ hden]
  exact hlandauer

theorem landauerCeiling_anchor_lt (l : ℝ)
    (hlo : (6931 : ℝ) / 10000 < l) :
    landauerCeiling 20 310 l < 68 / 10 * 10 ^ 21 := by
  have hlpos : (0 : ℝ) < l := by linarith
  have hden : (0 : ℝ) < (1380649 : ℝ) / 10 ^ 29 * 310 * l := by positivity
  rw [landauerCeiling, div_lt_iff₀ hden]
  nlinarith [hlo, hlpos]

theorem a2Finitude_assert_mono (X : Type*) [PseudoMetricSpace X]
    (S : Set X) (hK : IsCompact S) {ε ε' : ℝ} (hεε' : ε ≤ ε')
    (h : (a2FinitudeConstraint X S hK).assert_ ε) :
    (a2FinitudeConstraint X S hK).assert_ ε' := by
  obtain ⟨net, hsub, hfin, hcover⟩ := h
  exact ⟨net, hsub, hfin, coarser_precision_reuses_net S net hεε' hcover⟩

section Probes

example :
    a2LandauerConstraint.guard ⟨20, 310, 10 ^ 15⟩ := by
  constructor <;> rfl

example (l : ℝ) (hlo : (6931 : ℝ) / 10000 < l) (hhi : l < 6932 / 10000)
    (s : MeteredAgentState) (hg : a2LandauerConstraint.guard s)
    (hr : 0 ≤ s.eraseRate)
    (hl : s.eraseRate * ((1380649 : ℝ) / 10 ^ 29 * s.temp_K * l) ≤ s.power_W) :
    s.eraseRate < 68 / 10 * 10 ^ 21 :=
  a2Landauer_entailed_by_physics l hlo hhi s hg hr hl

example : ((a2FinitudeConstraint ℝ (Set.Icc 0 1) isCompact_Icc).Holds) :=
  a2Finitude_holds ℝ (Set.Icc 0 1) isCompact_Icc

end Probes

end Cognition

end PhysProof

assert_no_sorry PhysProof.Cognition.ADLConstraint.Holds
assert_no_sorry PhysProof.Cognition.a2LandauerConstraint
assert_no_sorry PhysProof.Cognition.a2Landauer_entailed_by_physics
assert_no_sorry PhysProof.Cognition.a2FinitudeConstraint
assert_no_sorry PhysProof.Cognition.a2Finitude_holds

assert_no_sorry PhysProof.Cognition.landauerCeiling
assert_no_sorry PhysProof.Cognition.a2LandauerConstraintAt
assert_no_sorry PhysProof.Cognition.a2LandauerAt_entailed_by_physics
assert_no_sorry PhysProof.Cognition.landauerCeiling_anchor_lt
assert_no_sorry PhysProof.Cognition.a2Finitude_assert_mono
