import PhysProof.Physics.Gravity.VacuumCollapseBridge
import OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship.CosmicCensorship

/-! The Heat Rule Allows Cosmic Censorship to Fail — The empty spacetimes of OpenAI's theorem obey heat = T dS + o(ε²), with heat 0, on a light beam per point and null direction. So does their vacuum extension across a Cauchy horizon. -/

noncomputable section

open Set Filter Topology
open scoped ContDiff
open OAI.MathematicalPhysics.VacuumCollapse
open OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
open OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship
open PhysProof.CoordinateCurvature PhysProof.VacuumCollapseBridge

namespace PhysProof.CosmicCensorshipHeatRule

def HeatRuleInEveryChart {N : Mfd 4} (g : Lor N) (U : Set N) : Prop :=
  ∀ (p : N) (ħ Gₙ : ℝ), 0 < ħ → 0 < Gₙ →
    IsMetricOn (g.inChart (N.chart p)).mat (chartRegion N U p) ∧
    (∀ z ∈ chartRegion N U p, EinsteinFromClausius.IsLorentzianAt (g.inChart (N.chart p)).mat z) ∧
    EinsteinFromClausius.ClausiusOnLightBeams (g.inChart (N.chart p)).mat (fun _ => 0)
      (chartRegion N U p) ħ (1 / (4 * Gₙ * ħ))

theorem heatRule_of_ricciFlat {N : Mfd 4} {g : Lor N} {U : Set N} (hg : g.RicciFlat ∞ U) :
    HeatRuleInEveryChart g U := fun p _ _ hħ hGₙ =>
  have h := vacuum_in_every_chart hg p hħ hGₙ
  ⟨h.1, h.2.1, h.2.2.2⟩

theorem cosmicCensorship_fails_under_heat_rule :
    ∀ᶠ j : ℕ in atTop, ∃ u, WideOpen j u ∧ u.Nonempty ∧
      ∀ d ∈ u, HasDev (fun _ g M σ =>
        (g.PastComplete M ∧ (∀ x ∈ M, g.Seen M x) ∧ FiniteArrival g M ∧
          (∀ massive, Singular g M massive)) ∧
        HeatRuleInEveryChart g M ∧
        ∃ S, M ⊂ S ∧ g.Vacuum ∞ S ∧ g.StronglyCausal S ∧ g.PastSet S M ∧
          g.depend S (range σ) = M ∧ g.horizon S (range σ) = S ∩ frontier M ∧
          (S ∩ frontier M).Nonempty ∧ HeatRuleInEveryChart g S) d := by
  filter_upwards [cosmicCensorship] with j hj
  obtain ⟨u, hu, hne, h⟩ := hj
  refine ⟨u, hu, hne, fun d hd => ?_⟩
  obtain ⟨N, g, M, σ, hM, hσ, hp, hs, hf, hc, S, hMS, hV, h1, h2, h3, h4, h5⟩ := h d hd
  exact ⟨N, g, M, σ, hM, hσ, ⟨hp, hs, hf, hc⟩, heatRule_of_ricciFlat hM.toVacuum.toRicciFlat,
    S, hMS, hV, h1, h2, h3, h4, h5, heatRule_of_ricciFlat hV.toRicciFlat⟩

theorem not_singular_of_kretsch_eq_zero {N : Mfd 4} {g : Lor N} {M : Set N}
    (h : ∀ x ∈ M, g.kretsch x = 0) (massive : Bool) : ¬ Singular g M massive := by
  rintro ⟨a, ha, γ, -, hγ, hK⟩
  refine hK 0 ?_
  filter_upwards [Ioo_mem_nhdsLT ha] with t ht
  rw [h _ (hγ t ht).1, abs_zero, mul_zero]
  exact lt_irrefl _

end PhysProof.CosmicCensorshipHeatRule

end
