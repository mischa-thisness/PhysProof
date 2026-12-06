import PhysProof.Foundations.ProofEconomy.FilterPrecision
import PhysProof.Foundations.ProofEconomy.RedBlueTeam
import PhysProof.Foundations.ProofEconomy.Renewal
import PhysProof.Foundations.ProofEconomy.Frontier
import PhysProof.Foundations.ProofEconomy.LivingNetwork
import PhysProof.Foundations.Metatheory.TaoICM
import PhysProof.Foundations.Interpretability.VerificationAsymmetry
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Tao Math 2.0 (Caltech 2026, compiled) — Terence Tao's Math 2.0 lecture (Caltech, 2026-10-09) and his AI-views summary page compiled into a register of twenty-eight claims. -/

set_option linter.style.longLine false

namespace PhysProof.Metatheory.TaoMath2

open PhysProof.ProofEconomy
open Filter Topology

inductive Math2Claim
  | disruptionOfMathematics
  | scarcityToAbundance
  | proofsAreMechanicallyCheckable
  | threeFeaturesSteeredInvestment
  | capabilityIsJagged
  | difficultyIsUnbounded
  | problemSolvingIsAMisalignedProxy
  | blindOptimizationIsHarmful
  | reportingBias
  | populationSurveys
  | problemsAreLighthouses
  | renewableCycle
  | alignedAppliedNeedsJudgement
  | trialPassingIsNotAlignment
  | strengthenHumanUnderstanding
  | livingNetwork
  | formalLibraries
  | ablationAndNeighbourhood
  | imaginationIsTheBottleneck
  | verificationIsTheFilter
  | selfCorrectionIsRisky
  | redTeamOverBlueTeam
  | simpsonVariant
  | specCertifiedNotIntent
  | easySuccessesAreAWarning
  | promisingProblemsAreScarce
  | priorityToFirstExposition
  | summaryIsAIDrafted
  deriving DecidableEq, Inhabited, Repr, BEq

inductive Math2Verdict
  | provenInHouse
  | modelledInHouse
  | provedEarlier
  | empiricallyAnchored
  | selfApplied
  | permanentGap
  | outOfScope
  deriving DecidableEq, Inhabited, Repr, BEq

def classifyMath2Claim : Math2Claim → Math2Verdict
  | .disruptionOfMathematics           => .outOfScope
  | .scarcityToAbundance               => .modelledInHouse
  | .proofsAreMechanicallyCheckable    => .provedEarlier
  | .threeFeaturesSteeredInvestment    => .outOfScope
  | .capabilityIsJagged                => .modelledInHouse
  | .difficultyIsUnbounded             => .provenInHouse
  | .problemSolvingIsAMisalignedProxy  => .modelledInHouse
  | .blindOptimizationIsHarmful        => .modelledInHouse
  | .reportingBias                     => .provenInHouse
  | .populationSurveys                 => .empiricallyAnchored
  | .problemsAreLighthouses            => .modelledInHouse
  | .renewableCycle                    => .modelledInHouse
  | .alignedAppliedNeedsJudgement      => .permanentGap
  | .trialPassingIsNotAlignment        => .modelledInHouse
  | .strengthenHumanUnderstanding      => .permanentGap
  | .livingNetwork                     => .modelledInHouse
  | .formalLibraries                   => .selfApplied
  | .ablationAndNeighbourhood          => .selfApplied
  | .imaginationIsTheBottleneck        => .outOfScope
  | .verificationIsTheFilter           => .provenInHouse
  | .selfCorrectionIsRisky             => .modelledInHouse
  | .redTeamOverBlueTeam               => .provenInHouse
  | .simpsonVariant                    => .provenInHouse
  | .specCertifiedNotIntent            => .empiricallyAnchored
  | .easySuccessesAreAWarning          => .selfApplied
  | .promisingProblemsAreScarce        => .permanentGap
  | .priorityToFirstExposition         => .permanentGap
  | .summaryIsAIDrafted                => .selfApplied

theorem capability_drops_out {P₀ s s' r : ℝ}
    (h₀ : 0 < s * (1 - r)) (h₂ : s * (1 - r) < 2)
    (h₀' : 0 < s' * (1 - r)) (h₂' : s' * (1 - r) < 2) :
    ∑' t, harvest P₀ s r t = P₀ / (1 - r) ∧
    ∑' t, harvest P₀ s' r t = ∑' t, harvest P₀ s r t :=
  ⟨lifetime_yield_eq h₀ h₂, (lifetime_yield_independent_of_speed h₀ h₂ h₀' h₂').symm⟩

theorem one_filter_two_questions {p p' c : ℝ} (hp : 0 < p) (hp1 : p < 1) (hp' : 0 < p')
    (hc : 0 < c) :
    precision p c 0 = 1 ∧ precision p c 0 = precision p' c 0 ∧
    Function.Injective (fun x => acceptRate x c 0) ∧
    (∀ q, 0 ≤ q → q ≤ 1 → (reportedRate p q = p ↔ q = 1)) :=
  ⟨precision_sound hp hc, sound_filter_erases_base_rate hp hp' hc,
   sound_acceptRate_injective hc.ne',
   fun _ hq0 hq1 => reportedRate_eq_iff_full hp hp1 hq0 hq1⟩

example (g d : ℝ) :
    (g ≤ d → (Net.series (.stage "generation" g) (.stage "downstream" d)).capacity = g) ∧
    (d ≤ g → (Net.series (.stage "generation" g) (.stage "downstream" d)).capacity = d) ∧
    (∀ g' : ℝ, d ≤ g' →
      (Net.series (.stage "generation" g') (.stage "downstream" d)).capacity = d) :=
  bottleneck_migrates g d

example : Computable (fun p : (ℕ × Nat.Partrec.Code) × ℕ =>
    Nat.Partrec.Code.evaln p.1.1 p.1.2 p.2) :=
  PhysProof.Interpretability.certificate_check_computable

example {p c : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    (Tendsto (searchSuccess p) atTop (𝓝 1) ∧ (∀ k, 2 ≤ k → p < searchSuccess p k) ∧
      (∀ a : ℝ, a ≠ 0 → precision p a a = p)) ∧
    Tendsto (searchSuccess (p * c)) atTop (𝓝 1) ∧
    (searchSuccess (1 / 2 * (1 / 4)) 2 = 15 / 64 ∧ searchSuccess (1 / 2 * (1 / 4)) 2 < 1 / 2) :=
  ⟨jagged_capability hp0 hp1, searchSuccess_incomplete_tendsto_one hp0 hp1.le hc0 hc1,
   by constructor <;> norm_num [searchSuccess]⟩

example {α S : Type*} [Finite α] {concl : List α → Option S} :
    ((∀ k, ∃ s, Provable concl s ∧ ¬ ProvableWithin concl k s) ↔
      {s | Provable concl s}.Infinite) ∧
    ({s | Provable concl s}.Infinite → ∀ k, ∃ k' > k, ∃ s,
      ProvableWithin concl k' s ∧ ¬ ProvableWithin concl k s) ∧
    ((∀ k, ∃ k' > k, ∃ s, ProvableWithin concl k' s ∧ ¬ ProvableWithin concl k s) ↔
      {s | Provable concl s}.Infinite) :=
  ⟨difficulty_unbounded_iff_infinite, fun hinf k => reach_extends_without_end hinf k,
   reach_extends_iff_infinite⟩

example {α S : Type*} [Finite α] {concl : List α → Option S}
    (hinf : {s | Provable concl s}.Infinite) (budget : ℕ → ℕ) :
    ((∀ s, Provable concl s → ∃ t, ProvableWithin concl (budget t) s) ↔
      ∀ k, ∃ t, k ≤ budget t) ∧
    (∀ B : ℕ, (∀ t, budget t ≤ B) →
      {s | Provable concl s ∧ ∀ t, ¬ ProvableWithin concl (budget t) s}.Infinite) :=
  ⟨schedule_reaches_all_iff_unbounded hinf budget,
   fun B hB => bounded_schedule_misses_infinitely_many hinf budget B hB⟩

example {α S : Type*} :
    ({n | Provable natConcl n}.Infinite ∧
      ¬ ∀ k, ∃ n, Provable natConcl n ∧ ¬ ProvableWithin natConcl k n) ∧
    (∀ concl : List α → Option S,
      (∀ k, ∃ s, Provable concl s ∧ ¬ ProvableWithin concl k s) →
        {s | Provable concl s}.Infinite) ∧
    ({n | Provable evenConcl n}.Infinite ∧
      (∀ k, ∃ n, Provable evenConcl n ∧ ¬ ProvableWithin evenConcl k n) ∧
      ∀ m, {n | ProvableWithin evenConcl (2 * m + 1) n ∧
        ¬ ProvableWithin evenConcl (2 * m) n} = ∅) ∧
    (∀ concl : List α → Option S,
      {s | Provable concl s}.Infinite ↔ (Set.range concl).Infinite) :=
  ⟨natConcl_infinite_not_unbounded, fun _ h => unbounded_imp_infinite h,
   evenConcl_in_scope_but_stalls, provable_infinite_iff_range_infinite⟩

example :
    (∀ i, IsMaxOn (twoGoals i) naturalRegime 1) ∧
    (∀ p : ℝ → ℝ, FaithfulProxy p twoGoals extendedRegime →
      ¬ ∃ x ∈ extendedRegime, IsMaxOn p extendedRegime x) :=
  tao_divergence

example {P₀ s s' r r' : ℝ} (hP : 0 < P₀) (hr : r' < r) (hr1 : r < 1)
    (h₀ : 0 < s * (1 - r)) (h₂ : s * (1 - r) < 2)
    (h₀' : 0 < s' * (1 - r')) (h₂' : s' * (1 - r') < 2) :
    (s < s' → harvest P₀ s r 0 < harvest P₀ s' r' 0 ∧
      ∑' t, harvest P₀ s' r' t < ∑' t, harvest P₀ s r t) ∧
    ∀ᶠ n in atTop, ∑ t ∈ Finset.range n, harvest P₀ s' r' t <
      ∑ t ∈ Finset.range n, harvest P₀ s r t :=
  ⟨fun hs => fast_low_renewal_crossover hP hs hr hr1 h₀ h₂ h₀' h₂',
   fast_harvester_eventually_trails hP hr hr1 h₀ h₂ h₀' h₂'⟩

example {p p' : ℝ} (hp : 0 < p) (hp1 : p < 1) (hp' : 0 < p') :
    (reportedRate p 0 = 1 ∧ reportedRate p 0 = reportedRate p' 0 ∧
      (∀ q, 0 ≤ q → q ≤ 1 → p ≤ reportedRate p q) ∧
      (∀ q, 0 ≤ q → q ≤ 1 → (reportedRate p q = p ↔ q = 1)) ∧
      (∀ q, 0 < q → Set.InjOn (fun x => reportedRate x q) (Set.Icc 0 1))) ∧
    (∀ x y : ℝ, 0 < x → x ≤ 1 → y < 1 → ∀ k : ℕ, ∃ k', searchSuccess y k < searchSuccess x k') ∧
    (∀ k : ℕ, k ≠ 0 → Set.InjOn (fun x => searchSuccess x k) (Set.Iic 1)) :=
  ⟨⟨success_only_reporting hp, success_only_reporting_uninformative hp hp',
    fun _ hq0 hq1 => le_reportedRate hp hp1 hq0 hq1,
    fun _ hq0 hq1 => reportedRate_eq_iff_full hp hp1 hq0 hq1,
    fun _ hq => reportedRate_injOn hq⟩,
   fun _ _ hx0 hx1 hy k => more_compute_beats_better hx0 hx1 hy k,
   fun _ hk => searchSuccess_injOn hk⟩

example {P₀ s r : ℝ} (hP : 0 < P₀) (hr : r < 0)
    (h₀ : 0 < s * (1 - r)) (h₂ : s * (1 - r) < 2) (hs0 : 0 < s) (hs2 : s < 2) :
    ∑' t, harvest P₀ s r t < P₀ ∧ ∑' t, harvest P₀ s 0 t = P₀ :=
  ⟨contamination_lifetime_yield_lt_stock hP hr h₀ h₂, mining_lifetime_yield_eq_stock hs0 hs2⟩

example {r : ℝ} (hr : r ≠ 1) (P h : ℕ → ℝ)
    (hrec : ∀ t, P (t + 1) = P t - h t + r * h t) :
    (∀ n, (1 - r) * ∑ t ∈ Finset.range n, h t = P 0 - P n) ∧
    (Tendsto P atTop (𝓝 0) →
      Tendsto (fun n => ∑ t ∈ Finset.range n, h t) atTop (𝓝 (P 0 / (1 - r)))) :=
  ⟨conservation P h hrec, lifetime_yield_of_drain hr P h hrec⟩

example {P₀ s s' r : ℝ} (hP : 0 ≤ P₀) (hr : r < 1) (hss : s ≤ s')
    (h1' : s' * (1 - r) ≤ 1) :
    (∀ n, ∑ t ∈ Finset.range n, harvest P₀ s r t ≤ ∑ t ∈ Finset.range n, harvest P₀ s' r t) ∧
    (0 < P₀ → s < s' → ∀ n, 1 ≤ n →
      ∑ t ∈ Finset.range n, harvest P₀ s r t < ∑ t ∈ Finset.range n, harvest P₀ s' r t) ∧
    ∑ t ∈ Finset.range 2, harvest 1 (3 / 2) 0 t < ∑ t ∈ Finset.range 2, harvest 1 1 0 t :=
  ⟨faster_ahead_at_every_step hP hr hss h1',
   fun hP' hs _ hn => faster_strictly_ahead hP' hr hs h1' hn,
   faster_behind_in_alternating_band⟩

example {P₀ s s' r δ : ℝ} (hP : 0 < P₀) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hss : s < s')
    (h₀ : 0 < s * (1 - r)) (h₂ : s * (1 - r) < 2)
    (h₀' : 0 < s' * (1 - r)) (h₂' : s' * (1 - r) < 2) :
    ∑' t, δ ^ t * harvest P₀ s r t < ∑' t, δ ^ t * harvest P₀ s' r t ∧
    ∑' t, harvest P₀ s' r t = ∑' t, harvest P₀ s r t :=
  ⟨discounted_yield_strictMono_speed hP hδ0 hδ1 hss h₀ h₂ h₀' h₂',
   (lifetime_yield_independent_of_speed h₀ h₂ h₀' h₂').symm⟩

example {P₀ s s' r a : ℝ} (hP : 0 < P₀) (ha : 0 < a) (hss : s < s')
    (h₀ : 0 < s * (1 - r) - a) (h₂ : s * (1 - r) - a < 2)
    (h₀' : 0 < s' * (1 - r) - a) (h₂' : s' * (1 - r) - a < 2) :
    ∑' t, harvestA P₀ s' r a t < ∑' t, harvestA P₀ s r a t ∧
    (s ≠ 0 → s * P₀ / (s * (1 - r) - a) = P₀ / (1 - (r + a / s))) ∧
    (∀ u : ℝ, (∀ t, poolA P₀ u r a t ≤ poolA P₀ u r a (t + 1)) ↔ u * (1 - r) ≤ a) :=
  ⟨attempt_lifetime_yield_strictAnti_speed hP ha hss h₀ h₂ h₀' h₂',
   fun hs => attempt_effective_renewal hs, fun _ => attempt_renewable_iff hP⟩

example {P₀ P₀' s s' r : ℝ} (hr : r < 1) (hPP : P₀ < P₀')
    (h₀ : 0 < s * (1 - r)) (h₂ : s * (1 - r) < 2)
    (h₀' : 0 < s' * (1 - r)) (h₂' : s' * (1 - r) < 2) :
    ∑' t, harvest P₀ s r t < ∑' t, harvest P₀' s' r t :=
  lifetime_yield_strictMono_stock hr hPP h₀ h₂ h₀' h₂'

example (c : ℝ) {ε : ℝ} (hε : 0 < ε) : Tendsto (fun p => precision p c ε) (𝓝 0) (𝓝 0) :=
  precision_tendsto_zero_of_rare c hε

example {R : Type*} {deps : R → Set R} {A : Set R} {x r : R} :
    (∀ A' : Set R, A ⊆ A' → Supported deps A r → Supported deps A' r) ∧
    (Supported deps A r →
      (¬ Supported deps (A \ {x}) r ↔ Relation.ReflTransGen (DependsOn deps) r x)) ∧
    (Relation.TransGen (fun d r => DependsOn deps r d) r r → ¬ Supported deps A r) :=
  ⟨fun _ hA hs => Supported.mono hA hs, retraction_iff, no_circular_support⟩

example {P₀ s r : ℝ} (hP : 0 < P₀) (hs : s ≠ 0) :
    (Summable (harvest P₀ s r) ↔ 0 < s * (1 - r) ∧ s * (1 - r) < 2) ∧
    ((∀ t, 0 ≤ pool P₀ s r t) ↔ s * (1 - r) ≤ 1) ∧
    ((Summable (harvest P₀ s r) ∧ ∀ t, 0 ≤ pool P₀ s r t) ↔
      0 < s * (1 - r) ∧ s * (1 - r) ≤ 1) :=
  ⟨harvest_summable_iff (mul_ne_zero hs hP.ne'), pool_nonneg_iff hP, summable_and_nonneg_iff hP hs⟩

example : ¬ Summable (harvest 1 1 1) ∧ ¬ Summable (harvest 1 1 (-1)) ∧
    (¬ (∀ t, 0 ≤ pool 1 1 (-1 / 2) t) ∧ HasSum (harvest 1 1 (-1 / 2)) (1 / (1 - (-1 / 2)))) ∧
    ((∀ t, 0 ≤ pool 1 1 1 t) ∧ ¬ Summable (harvest 1 1 1)) :=
  ⟨not_summable_at_lower_edge, not_summable_at_upper_edge, formula_outlives_physics,
   nonneg_pool_without_summability⟩

example {P₀ s r : ℝ} (hP : 0 < P₀) (hs : s ≠ 0) :
    (1 < s * (1 - r) → s * (1 - r) < 2 →
      ¬ (∀ t, 0 ≤ pool P₀ s r t) ∧ HasSum (harvest P₀ s r) (P₀ / (1 - r))) ∧
    (s * (1 - r) ≤ 0 → (∀ t, 0 ≤ pool P₀ s r t) ∧ ¬ Summable (harvest P₀ s r)) ∧
    HasSum (harvest P₀ 0 r) 0 :=
  ⟨fun h₁ h₂ => summable_with_negative_pool hP h₁ h₂,
   fun h => nonneg_pool_not_summable_of_nonpos hP hs h, zero_speed_hasSum P₀ r⟩

example : ¬ ∀ s s' : ℝ, s' * (1 - 0) ≤ 1 →
    ∑ t ∈ Finset.range 1, harvest 1 s 0 t ≤ ∑ t ∈ Finset.range 1, harvest 1 s' 0 t := by
  intro h
  have h1 := h 1 0 (by norm_num)
  norm_num [harvest, pool] at h1

example {p c : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hc : 0 < c) :
    precision p c 0 = 1 ∧ Tendsto (searchSuccess p) atTop (𝓝 1) :=
  ⟨precision_sound hp0 hc, searchSuccess_tendsto_one hp0 hp1⟩

example {p c ε a : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (hpos : 0 < c + ε) (ha : a ≠ 0) :
    precision p a a = p ∧ (p < precision p c ε ↔ ε < c) ∧ (precision p c ε < p ↔ c < ε) :=
  ⟨precision_uninformative p ha, base_lt_precision_iff hp0 hp1 hc hε,
   precision_lt_base_iff hp0 hp1 hc hε hpos⟩

example {ι F : Type*} (vuln finds : ι → Set F) (B R : Set ι) (x : ι) {K t f f' : ℝ}
    (hK : 0 < K) (ht : 0 < t) (hf : 0 ≤ f) (hf' : 0 < f') :
    (Monotone (fun B' => residual vuln finds B' R) ∧
      Antitone (fun R' => residual vuln finds B R')) ∧
    (residual vuln finds (insert x B) R = residual vuln finds B R ↔
      vuln x \ blueVuln vuln B ⊆ redFound finds R) ∧
    (vuln x ⊆ redFound finds R →
      residual vuln finds (insert x B) R = residual vuln finds B R) ∧
    (triageYield K t (f + f') < triageYield K t f ↔ K < t + (f + f')) :=
  ⟨red_blue_dual vuln finds B R, blue_insert_residual_eq_iff', blue_insert_safe_of_covered,
   dilution_iff_triage_binding hK ht hf hf'⟩

example {ι F : Type*} (vuln finds : ι → Set F) (B R R' : Set ι) :
    (blueVuln vuln B)ᶜ = ⋂ i ∈ B, (vuln i)ᶜ ∧
    redFound finds (R ∪ R') = redFound finds R ∪ redFound finds R' :=
  ⟨blue_strength_eq_biInter vuln B, redFound_union finds R R'⟩

example {ε π : ℝ} (hε : 0 ≤ ε) (hπ : 0 < π) :
    ((90 : ℝ) < 500 ∧ (100 : ℝ) < 5000 ∧
      share 90 100 = 9 / 10 ∧ share 500 5000 = 1 / 10 ∧ share 500 5000 < share 90 100) ∧
    (snr 90 100 = 9 ∧ snr 500 5000 = 1 / 9 ∧ snr 500 5000 = (snr 90 100)⁻¹) ∧
    (π ≤ precision (90 / 100) 1 ε ↔ ε ≤ snr 90 100 * ((1 - π) / π)) ∧
    (π ≤ precision (500 / 5000) 1 ε ↔ ε ≤ snr 90 100 * ((1 - π) / π) / 81) := by
  refine ⟨tao_toy_counts_rise_share_falls, tao_toy_snr_inverts,
    curation_requirement (by norm_num) (by norm_num) hε hπ, ?_⟩
  rw [← tao_toy_curation_81]
  exact curation_requirement (by norm_num) (by norm_num) hε hπ

example (a a' b c : ℝ) :
    max b c ≤ max a' (max b c) ∧
    (a ≤ max b c → a' ≤ max b c → max a' (max b c) = max a (max b c)) :=
  ⟨le_max_right _ _, fun ha ha' => by rw [max_eq_right ha, max_eq_right ha']⟩

theorem disruptionOfMathematics_exhibit :
    classifyMath2Claim .disruptionOfMathematics = .outOfScope := rfl

theorem scarcityToAbundance_exhibit :
    classifyMath2Claim .scarcityToAbundance = .modelledInHouse := rfl

theorem proofsAreMechanicallyCheckable_exhibit :
    classifyMath2Claim .proofsAreMechanicallyCheckable = .provedEarlier := rfl

theorem threeFeaturesSteeredInvestment_exhibit :
    classifyMath2Claim .threeFeaturesSteeredInvestment = .outOfScope := rfl

theorem capabilityIsJagged_exhibit :
    classifyMath2Claim .capabilityIsJagged = .modelledInHouse := rfl

theorem difficultyIsUnbounded_exhibit :
    classifyMath2Claim .difficultyIsUnbounded = .provenInHouse := rfl

theorem problemSolvingIsAMisalignedProxy_exhibit :
    classifyMath2Claim .problemSolvingIsAMisalignedProxy = .modelledInHouse := rfl

theorem blindOptimizationIsHarmful_exhibit :
    classifyMath2Claim .blindOptimizationIsHarmful = .modelledInHouse := rfl

theorem reportingBias_exhibit :
    classifyMath2Claim .reportingBias = .provenInHouse := rfl

theorem populationSurveys_exhibit :
    classifyMath2Claim .populationSurveys = .empiricallyAnchored := rfl

theorem problemsAreLighthouses_exhibit :
    classifyMath2Claim .problemsAreLighthouses = .modelledInHouse := rfl

theorem renewableCycle_exhibit :
    classifyMath2Claim .renewableCycle = .modelledInHouse := rfl

theorem alignedAppliedNeedsJudgement_exhibit :
    classifyMath2Claim .alignedAppliedNeedsJudgement = .permanentGap := rfl

theorem trialPassingIsNotAlignment_exhibit :
    classifyMath2Claim .trialPassingIsNotAlignment = .modelledInHouse := rfl

theorem strengthenHumanUnderstanding_exhibit :
    classifyMath2Claim .strengthenHumanUnderstanding = .permanentGap := rfl

theorem livingNetwork_exhibit :
    classifyMath2Claim .livingNetwork = .modelledInHouse := rfl

theorem formalLibraries_exhibit :
    classifyMath2Claim .formalLibraries = .selfApplied := rfl

theorem ablationAndNeighbourhood_exhibit :
    classifyMath2Claim .ablationAndNeighbourhood = .selfApplied := rfl

theorem imaginationIsTheBottleneck_exhibit :
    classifyMath2Claim .imaginationIsTheBottleneck = .outOfScope := rfl

theorem verificationIsTheFilter_exhibit :
    classifyMath2Claim .verificationIsTheFilter = .provenInHouse := rfl

theorem selfCorrectionIsRisky_exhibit :
    classifyMath2Claim .selfCorrectionIsRisky = .modelledInHouse := rfl

theorem redTeamOverBlueTeam_exhibit :
    classifyMath2Claim .redTeamOverBlueTeam = .provenInHouse := rfl

theorem simpsonVariant_exhibit :
    classifyMath2Claim .simpsonVariant = .provenInHouse := rfl

theorem specCertifiedNotIntent_exhibit :
    classifyMath2Claim .specCertifiedNotIntent = .empiricallyAnchored := rfl

theorem easySuccessesAreAWarning_exhibit :
    classifyMath2Claim .easySuccessesAreAWarning = .selfApplied := rfl

theorem promisingProblemsAreScarce_exhibit :
    classifyMath2Claim .promisingProblemsAreScarce = .permanentGap := rfl

theorem priorityToFirstExposition_exhibit :
    classifyMath2Claim .priorityToFirstExposition = .permanentGap := rfl

theorem summaryIsAIDrafted_exhibit :
    classifyMath2Claim .summaryIsAIDrafted = .selfApplied := rfl

def allMath2Claims : List Math2Claim :=
  [ .disruptionOfMathematics, .scarcityToAbundance, .proofsAreMechanicallyCheckable,
    .threeFeaturesSteeredInvestment, .capabilityIsJagged, .difficultyIsUnbounded,
    .problemSolvingIsAMisalignedProxy, .blindOptimizationIsHarmful, .reportingBias,
    .populationSurveys, .problemsAreLighthouses, .renewableCycle,
    .alignedAppliedNeedsJudgement, .trialPassingIsNotAlignment,
    .strengthenHumanUnderstanding, .livingNetwork, .formalLibraries,
    .ablationAndNeighbourhood, .imaginationIsTheBottleneck, .verificationIsTheFilter,
    .selfCorrectionIsRisky, .redTeamOverBlueTeam, .simpsonVariant,
    .specCertifiedNotIntent, .easySuccessesAreAWarning, .promisingProblemsAreScarce,
    .priorityToFirstExposition, .summaryIsAIDrafted ]

theorem math2_claims_audit :
    (allMath2Claims.filter (fun c => classifyMath2Claim c == .provenInHouse)).length = 5 ∧
    (allMath2Claims.filter (fun c => classifyMath2Claim c == .modelledInHouse)).length = 9 ∧
    (allMath2Claims.filter (fun c => classifyMath2Claim c == .provedEarlier)).length = 1 ∧
    (allMath2Claims.filter (fun c => classifyMath2Claim c == .empiricallyAnchored)).length = 2 ∧
    (allMath2Claims.filter (fun c => classifyMath2Claim c == .selfApplied)).length = 4 ∧
    (allMath2Claims.filter (fun c => classifyMath2Claim c == .permanentGap)).length = 4 ∧
    (allMath2Claims.filter (fun c => classifyMath2Claim c == .outOfScope)).length = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

example : allMath2Claims.length = 28 := rfl
example : allMath2Claims.Nodup := by decide

example : ∀ c : Math2Claim, c ∈ allMath2Claims := by
  intro c; cases c <;> simp [allMath2Claims]

example : classifyMath2Claim .scarcityToAbundance = .modelledInHouse ∧
    classifyMath2Claim .problemSolvingIsAMisalignedProxy = .modelledInHouse ∧
    classifyMath2Claim .livingNetwork = .modelledInHouse ∧
    classifyMath2Claim .specCertifiedNotIntent = .empiricallyAnchored :=
  ⟨rfl, rfl, rfl, rfl⟩

end PhysProof.Metatheory.TaoMath2

namespace PhysProof.Metatheory.TaoMath2
assert_no_sorry classifyMath2Claim
assert_no_sorry math2_claims_audit
assert_no_sorry capability_drops_out
assert_no_sorry one_filter_two_questions
assert_pure_kernel classifyMath2Claim
assert_pure_kernel math2_claims_audit
assert_pure_kernel capability_drops_out
assert_pure_kernel one_filter_two_questions
end PhysProof.Metatheory.TaoMath2
