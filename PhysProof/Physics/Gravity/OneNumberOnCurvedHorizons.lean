import PhysProof.Physics.Gravity.SameFactorEverywhere
import PhysProof.Physics.Gravity.StrengthOfGravityFromEntropy

/-! One Number for All Small Horizons in Curved Space — If heat = T dS holds with an entropy per area that may differ from place to place, it is the same everywhere, and weighing dust at two events gives its value, 1/(4Għ). -/

open Set Filter Topology Asymptotics PhysProof.CoordinateCurvature PhysProof.ClausiusHorizon
  PhysProof.EinsteinFromClausius PhysProof.Gravity.SameFactorEverywhere
  PhysProof.Gravity.StrengthOfGravityFromEntropy
open scoped Matrix ContDiff

noncomputable section

namespace PhysProof.Gravity.OneNumberOnCurvedHorizons

variable {g T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Coordinates}

theorem heatRule_of_constant_density (hU : IsOpen U) {η : Coordinates → ℝ} {c ħ : ℝ}
    (hc : ∀ x ∈ U, η x = c) (h : HeatRuleWithDensity g T η U ħ) :
    ClausiusOnLocalHorizons g T U ħ c := fun x hx k hk => by
  obtain ⟨κ, hκ, H, hH⟩ := h x hx k hk
  refine ⟨κ, hκ, H, hH.congr' ?_ .rfl⟩
  have h0 : (0 : ℝ) ∈ Ioo (-H.δ) H.δ := ⟨neg_lt_zero.mpr H.generator.pos, H.generator.pos⟩
  have h1 : ContinuousAt H.path 0 := (H.path_deriv 0 h0).continuousAt
  have h2 : Tendsto (fun ε : ℝ => H.path (-ε)) (𝓝[>] 0) (𝓝 x) := by
    have h3 : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝 0) := by
      have := (continuous_neg.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [neg_zero] at this
    have h4 : 𝓝 (H.path 0) = 𝓝 x := by rw [H.start]
    exact h4 ▸ h1.tendsto.comp h3
  filter_upwards [h2 (hU.mem_nhds hx)] with ε hε
  rw [hc _ hε, H.start, hc x hx, Generator.entropyChange]
  ring

theorem density_everywhere_from_weighing (hg : IsMetricOn g U) (hconn : IsPreconnected U)
    (hsig : ∀ x ∈ U, IsLorentzianAt g x) (hT : Smooth U T) (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x)
    (hcons : ∀ x ∈ U, ∀ e, divergence g T e x = 0) {η : Coordinates → ℝ}
    (hη : DifferentiableOn ℝ η U) (hpos : ∀ x ∈ U, 0 < η x) {ħ : ℝ} (hħ : 0 < ħ)
    (hheat : HeatRuleWithDensity g T η U ħ) {K : Coordinates → Coordinates}
    {ρ : Coordinates → ℝ} (hd : IsFallingDust g T K ρ U) {G r : ℝ} (hr : 0 < r)
    {x y : Coordinates} (hx : x ∈ U) (hy : y ∈ U) (hρ : ρ x ≠ ρ y)
    (hfall : attraction g K x - attraction g K y =
      newtonAttraction 3 G (ρ x) r - newtonAttraction 3 G (ρ y) r) :
    ∀ z ∈ U, η z = 1 / (4 * G * ħ) := by
  have h1 := density_constant hg hsig hconn hη hħ hheat
  have h2 := heatRule_of_constant_density hg.isOpen (fun z hz => h1 z hz x hx) hheat
  have h3 := (weighing_fixes_entropy_per_area hg hconn hsig hT hTsymm hcons hħ (hpos x hx) h2 hd hr
    hx hy hρ).mp hfall
  exact fun z hz => (h1 z hz x hx).trans h3

assert_no_sorry density_everywhere_from_weighing
assert_pure_kernel density_everywhere_from_weighing

end PhysProof.Gravity.OneNumberOnCurvedHorizons
