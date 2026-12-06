import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.Falsifiability
import PhysProof.Util.AssertPureKernel

/-! Empirical Discharge — The dual of `Measurement.falsifies`, with the honesty criterion that makes it not-fraud.md` §4. -/

set_option linter.style.longLine false

namespace PhysProof

def Measurement.withinBandQ (m : Measurement) (k lo hi : ℚ) : Prop :=
  lo ≤ m.value - k * m.uncertainty ∧ m.value + k * m.uncertainty ≤ hi

instance (m : Measurement) (k lo hi : ℚ) : Decidable (m.withinBandQ k lo hi) := by
  unfold Measurement.withinBandQ; infer_instance

theorem Measurement.withinBandQ_one_iff (m : Measurement) (lo hi : ℚ) :
    m.withinBandQ 1 lo hi ↔ m.consistentWith (Set.Icc (lo : ℝ) (hi : ℝ)) := by
  rw [Measurement.consistentWith_Icc_iff, Measurement.withinBandQ]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have : ((lo : ℚ) : ℝ) ≤ ((m.value - 1 * m.uncertainty : ℚ) : ℝ) := by exact_mod_cast h1
      push_cast at this; linarith
    · have : ((m.value + 1 * m.uncertainty : ℚ) : ℝ) ≤ ((hi : ℚ) : ℝ) := by exact_mod_cast h2
      push_cast at this; linarith
  · rintro ⟨h1, h2⟩
    constructor
    · have : ((lo : ℚ) : ℝ) ≤ ((m.value - 1 * m.uncertainty : ℚ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have : ((m.value + 1 * m.uncertainty : ℚ) : ℝ) ≤ ((hi : ℚ) : ℝ) := by push_cast; linarith
      exact_mod_cast this

theorem Measurement.consistentWith_of_withinBandQ_enclosure
    (m : Measurement) (lo hi : ℚ) {L H : ℝ}
    (hL : L ≤ (lo : ℝ)) (hH : (hi : ℝ) ≤ H)
    (h : m.withinBandQ 1 lo hi) : m.consistentWith (Set.Icc L H) :=
  Measurement.consistentWith_mono
    ((m.withinBandQ_one_iff lo hi).mp h) (Set.Icc_subset_Icc hL hH)

structure EmpiricalDischarge (claim : ℚ → Prop) where
  lo : ℚ
  hi : ℚ
  derivation : ∀ q : ℚ, lo ≤ q → q ≤ hi → claim q
  refutable : ∃ q : ℚ, ¬ claim q
  notTheWindow : ∃ q : ℚ, (q < lo ∨ hi < q) ∧ claim q
  datum : Measurement
  cited : datum.doi ≠ ""
  resolved : 0 < datum.uncertainty
  evidence : datum.withinBandQ 1 lo hi
  slackFactor : ℚ
  discriminating : hi - lo ≤ slackFactor * (2 * datum.uncertainty)

namespace EmpiricalDischarge

variable {claim : ℚ → Prop} (c : EmpiricalDischarge claim)

theorem discharge : claim c.datum.value := by
  obtain ⟨h1, h2⟩ := c.evidence
  have hu : (0 : ℚ) ≤ c.datum.uncertainty := c.datum.uncertainty_nonneg
  exact c.derivation c.datum.value (by linarith) (by linarith)

theorem not_vacuous (c : EmpiricalDischarge claim) : ∃ q : ℚ, ¬ claim q := c.refutable

theorem falsifier {T : Prop}
    (hTheory : T → c.datum.consistentWith (Set.Icc (c.lo : ℝ) (c.hi : ℝ)))
    (hViolation : ¬ c.datum.consistentWith (Set.Icc (c.lo : ℝ) (c.hi : ℝ))) : ¬ T :=
  Measurement.falsifies hTheory hViolation

end EmpiricalDischarge

def demoMeasurement : Measurement where
  experimentName := "EmpiricalDischarge worked-instance fixture (not a datum)"
  source := "PhysProof-early archive (AXIOM-LEDGER §4)"
  doi := "10.0000/physproof.empirical-discharge.demo"
  year := 2026
  value := 242 / 100
  uncertainty := 20 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

example : demoMeasurement.withinBandQ 1 2 3 := by
  unfold Measurement.withinBandQ demoMeasurement; norm_num

def demoCertificate : EmpiricalDischarge (fun q : ℚ => 2 ≤ q) where
  lo := 2
  hi := 3
  derivation := fun _ hlo _ => hlo
  refutable := ⟨0, by norm_num⟩
  notTheWindow := ⟨10, Or.inr (by norm_num), by norm_num⟩
  datum := demoMeasurement
  cited := by unfold demoMeasurement; simp
  resolved := by unfold demoMeasurement; norm_num
  evidence := by unfold Measurement.withinBandQ demoMeasurement; norm_num
  slackFactor := 3
  discriminating := by unfold demoMeasurement; norm_num

example : (2 : ℚ) ≤ demoMeasurement.value := demoCertificate.discharge

theorem empirical_discharge_window_consistency_matches_derived
    {claim : ℚ → Prop} (c : EmpiricalDischarge claim) :
    c.datum.consistentWith (Set.Icc (c.lo : ℝ) (c.hi : ℝ)) ∧
    claim c.datum.value ∧
    claim (c.datum.value - c.datum.uncertainty) ∧
    claim (c.datum.value + c.datum.uncertainty) ∧
    2 * c.datum.uncertainty ≤ c.hi - c.lo := by
  have hband := c.evidence
  have hcons : c.datum.consistentWith (Set.Icc (c.lo : ℝ) (c.hi : ℝ)) :=
    (c.datum.withinBandQ_one_iff c.lo c.hi).mp hband
  unfold Measurement.withinBandQ at hband
  have hunc : (0 : ℚ) ≤ c.datum.uncertainty := c.datum.uncertainty_nonneg
  refine ⟨hcons, c.discharge,
    c.derivation _ (by linarith [hband.1]) (by linarith [hband.2]),
    c.derivation _ (by linarith [hband.1]) (by linarith [hband.2]),
    by linarith [hband.1, hband.2]⟩

theorem empirical_discharge_k_sigma_monotonicity_matches_derived
    (m : Measurement) {k₁ k₂ lo hi : ℚ}
    (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ ≤ k₂) (hband : m.withinBandQ k₂ lo hi) :
    m.withinBandQ k₁ lo hi ∧ m.consistentWith (Set.Icc (lo : ℝ) (hi : ℝ)) := by
  have hsub : m.withinBandQ k₁ lo hi := by
    unfold Measurement.withinBandQ at hband ⊢
    have hle : k₁ * m.uncertainty ≤ k₂ * m.uncertainty :=
      mul_le_mul_of_nonneg_right hk₁₂ m.uncertainty_nonneg
    exact ⟨by linarith [hband.1], by linarith [hband.2]⟩
  have hsub1 : m.withinBandQ 1 lo hi := by
    unfold Measurement.withinBandQ at hsub ⊢
    have hle1 : 1 * m.uncertainty ≤ k₁ * m.uncertainty :=
      mul_le_mul_of_nonneg_right hk₁ m.uncertainty_nonneg
    exact ⟨by linarith [hsub.1], by linarith [hsub.2]⟩
  exact ⟨hsub, (m.withinBandQ_one_iff lo hi).mp hsub1⟩

theorem empirical_discharge_demo_certificate_matches_derived :
    demoMeasurement.value - demoMeasurement.uncertainty = 111 / 50 ∧
    demoMeasurement.value + demoMeasurement.uncertainty = 131 / 50 ∧
    (demoCertificate.hi - demoCertificate.lo) / (2 * demoMeasurement.uncertainty) = 5 / 2 ∧
    demoMeasurement.consistentWith (Set.Icc (2 : ℝ) 3) ∧
    (2 : ℚ) ≤ demoMeasurement.value :=
  ⟨by unfold demoMeasurement; norm_num,
   by unfold demoMeasurement; norm_num,
   by unfold demoCertificate demoMeasurement; norm_num,
   (demoMeasurement.withinBandQ_one_iff 2 3).mp demoCertificate.evidence,
   demoCertificate.discharge⟩

theorem empirical_discharge_enclosure_monotonicity_matches_derived
    (m : Measurement) {k lo hi lo' hi' : ℚ} {L H : ℝ}
    (hk : 1 ≤ k) (hlo : lo' ≤ lo) (hhi : hi ≤ hi')
    (hL : L ≤ (lo' : ℝ)) (hH : (hi' : ℝ) ≤ H)
    (hband : m.withinBandQ k lo hi) :
    m.withinBandQ k lo' hi' ∧
    m.withinBandQ 1 lo' hi' ∧
    m.consistentWith (Set.Icc L H) := by
  have hk' : m.withinBandQ k lo' hi' := by
    unfold Measurement.withinBandQ at hband ⊢
    exact ⟨by linarith [hband.1], by linarith [hband.2]⟩
  have h1' : m.withinBandQ 1 lo' hi' :=
    (empirical_discharge_k_sigma_monotonicity_matches_derived m le_rfl hk hk').1
  exact ⟨hk', h1', Measurement.consistentWith_of_withinBandQ_enclosure m lo' hi' hL hH h1'⟩

theorem empirical_discharge_demo_critical_sigma_matches_derived :
    demoMeasurement.value - (21 / 10) * demoMeasurement.uncertainty = 2 ∧
    demoMeasurement.withinBandQ (21 / 10) 2 3 ∧
    ¬ demoMeasurement.withinBandQ 3 2 3 ∧
    demoCertificate.slackFactor * (2 * demoMeasurement.uncertainty) -
      (demoCertificate.hi - demoCertificate.lo) = 1 / 5 := by
  refine ⟨by unfold demoMeasurement; norm_num,
          by unfold Measurement.withinBandQ demoMeasurement; norm_num,
          by unfold Measurement.withinBandQ demoMeasurement; norm_num,
          by unfold demoCertificate demoMeasurement; norm_num⟩

theorem empirical_discharge_slack_lower_bound_and_2sigma_demo_matches_derived :
    (∀ {claim : ℚ → Prop} (c : EmpiricalDischarge claim),
      0 < c.hi - c.lo ∧ 1 ≤ c.slackFactor) ∧
    demoMeasurement.value - 2 * demoMeasurement.uncertainty = 101 / 50 ∧
    demoMeasurement.value + 2 * demoMeasurement.uncertainty = 141 / 50 ∧
    demoMeasurement.withinBandQ 2 2 3 := by
  refine ⟨?_,
          by unfold demoMeasurement; norm_num,
          by unfold demoMeasurement; norm_num,
          by unfold Measurement.withinBandQ demoMeasurement; norm_num⟩
  intro claim c
  have hband := c.evidence
  unfold Measurement.withinBandQ at hband
  have hpos : 0 < 2 * c.datum.uncertainty := by linarith [c.resolved]
  have hle : 1 * (2 * c.datum.uncertainty) ≤ c.slackFactor * (2 * c.datum.uncertainty) := by
    linarith [hband.1, hband.2, c.discriminating]
  exact ⟨by linarith [hband.1, hband.2, c.resolved], le_of_mul_le_mul_right hle hpos⟩

theorem empirical_discharge_convex_claim_and_antidegeneracy_matches_derived :
    (∀ {claim : ℚ → Prop} (c : EmpiricalDischarge claim) (t : ℚ),
      0 ≤ t → t ≤ 1 →
      claim ((1 - t) * (c.datum.value - c.datum.uncertainty) +
             t * (c.datum.value + c.datum.uncertainty))) ∧
    demoMeasurement.value + (29 / 10) * demoMeasurement.uncertainty = 3 ∧
    ¬ demoMeasurement.withinBandQ (29 / 10) 2 3 ∧
    (∃ q : ℚ, ¬ (2 ≤ q)) ∧
    (∃ q : ℚ, (q < demoCertificate.lo ∨ demoCertificate.hi < q) ∧ 2 ≤ q) := by
  refine ⟨?_,
          by unfold demoMeasurement; norm_num,
          by unfold Measurement.withinBandQ demoMeasurement; norm_num,
          demoCertificate.not_vacuous,
          demoCertificate.notTheWindow⟩
  intro claim c t ht0 ht1
  have hband := c.evidence
  unfold Measurement.withinBandQ at hband
  have hu : (0 : ℚ) ≤ c.datum.uncertainty := c.datum.uncertainty_nonneg
  have hlo_t : 0 ≤ t * (2 * c.datum.uncertainty) := mul_nonneg ht0 (by linarith)
  have hhi_t : 0 ≤ (1 - t) * (2 * c.datum.uncertainty) := mul_nonneg (by linarith) (by linarith)
  have hid1 : (1 - t) * (c.datum.value - c.datum.uncertainty) +
      t * (c.datum.value + c.datum.uncertainty) =
      (c.datum.value - c.datum.uncertainty) + t * (2 * c.datum.uncertainty) := by ring
  have hid2 : (1 - t) * (c.datum.value - c.datum.uncertainty) +
      t * (c.datum.value + c.datum.uncertainty) =
      (c.datum.value + c.datum.uncertainty) - (1 - t) * (2 * c.datum.uncertainty) := by ring
  exact c.derivation _ (by linarith [hband.1, hlo_t, hid1]) (by linarith [hband.2, hhi_t, hid2])

theorem empirical_discharge_symmetric_margin_and_demo_slacks_matches_derived :
    (∀ (m : Measurement) (k lo hi : ℚ),
      m.withinBandQ k lo hi ↔
        0 ≤ (m.value - lo) - k * m.uncertainty ∧
        0 ≤ (hi - m.value) - k * m.uncertainty) ∧
    (∀ {claim : ℚ → Prop} (c : EmpiricalDischarge claim),
      c.datum.uncertainty ≤ c.datum.value - c.lo ∧
      c.datum.uncertainty ≤ c.hi - c.datum.value) ∧
    (demoMeasurement.value - demoCertificate.lo) - demoMeasurement.uncertainty = 11 / 50 ∧
    (demoCertificate.hi - demoMeasurement.value) - demoMeasurement.uncertainty = 19 / 50 ∧
    (demoCertificate.hi - demoCertificate.lo) - 2 * demoMeasurement.uncertainty = 3 / 5 := by
  refine ⟨?_, ?_,
          by unfold demoCertificate demoMeasurement; norm_num,
          by unfold demoCertificate demoMeasurement; norm_num,
          by unfold demoCertificate demoMeasurement; norm_num⟩
  · intro m k lo hi
    unfold Measurement.withinBandQ
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  · intro claim c
    have h := c.evidence
    unfold Measurement.withinBandQ at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem empirical_discharge_midpoint_claim_and_falsifier_window_exclusion_matches_derived :
    (∀ {claim : ℚ → Prop} (c : EmpiricalDischarge claim),
      c.lo < (c.lo + c.hi) / 2 ∧
      (c.lo + c.hi) / 2 < c.hi ∧
      claim ((c.lo + c.hi) / 2)) ∧
    (∀ {claim : ℚ → Prop} (c : EmpiricalDischarge claim) (q : ℚ),
      ¬ claim q → q < c.lo ∨ c.hi < q) ∧
    (demoCertificate.lo + demoCertificate.hi) / 2 = 5 / 2 ∧
    demoMeasurement.value - demoMeasurement.uncertainty ≤ 5 / 2 ∧
    5 / 2 ≤ demoMeasurement.value + demoMeasurement.uncertainty := by
  refine ⟨?_, ?_,
          by unfold demoCertificate; norm_num,
          by unfold demoMeasurement; norm_num,
          by unfold demoMeasurement; norm_num⟩
  · intro claim c
    have hband := c.evidence
    unfold Measurement.withinBandQ at hband
    have hpos := c.resolved
    refine ⟨by linarith [hband.1, hband.2, hpos],
            by linarith [hband.1, hband.2, hpos],
            c.derivation _ (by linarith [hband.1, hband.2, hpos])
              (by linarith [hband.1, hband.2, hpos])⟩
  · intro claim c q hnq
    by_contra h
    rcases not_or.mp h with ⟨h1, h2⟩
    exact hnq (c.derivation q (le_of_not_gt h1) (le_of_not_gt h2))

theorem empirical_discharge_s998_three_fourth_convex_claim_and_window_span_matches_derived :
    (∀ (claim : ℚ → Prop) (c : EmpiricalDischarge claim),
      c.lo < (3 * c.lo + c.hi) / 4 ∧
      (c.lo + 3 * c.hi) / 4 < c.hi ∧
      claim ((3 * c.lo + c.hi) / 4) ∧
      claim ((c.lo + 3 * c.hi) / 4)) ∧
    (∀ (claim : ℚ → Prop) (c : EmpiricalDischarge claim),
      2 * c.datum.uncertainty ≤ c.hi - c.lo) ∧
    demoMeasurement.withinBandQ (21 / 10) demoCertificate.lo demoCertificate.hi ∧
    ¬ demoMeasurement.withinBandQ (22 / 10) demoCertificate.lo demoCertificate.hi ∧
    (2 : ℚ) ≤ demoMeasurement.value := by
  refine ⟨?_, ?_,
          by unfold demoMeasurement demoCertificate Measurement.withinBandQ; norm_num,
          by unfold demoMeasurement demoCertificate Measurement.withinBandQ; norm_num,
          demoCertificate.discharge⟩
  · intro claim c
    have hband := c.evidence
    unfold Measurement.withinBandQ at hband
    have hpos := c.resolved
    refine ⟨by linarith [hband.1, hband.2, hpos],
            by linarith [hband.1, hband.2, hpos],
            c.derivation _ (by linarith [hband.1, hband.2, hpos])
              (by linarith [hband.1, hband.2, hpos]),
            c.derivation _ (by linarith [hband.1, hband.2, hpos])
              (by linarith [hband.1, hband.2, hpos])⟩
  · intro claim c
    have hband := c.evidence
    unfold Measurement.withinBandQ at hband
    linarith [hband.1, hband.2]

theorem empirical_discharge_s998_band_shift_invariance_and_demo_slack_margin_matches_derived :
    (∀ (m : Measurement) (k lo hi δ₁ δ₂ : ℚ),
      0 ≤ δ₁ → 0 ≤ δ₂ → m.withinBandQ k lo hi →
      m.withinBandQ k (lo - δ₁) (hi + δ₂)) ∧
    (∀ (claim : ℚ → Prop) (c : EmpiricalDischarge claim),
      (c.hi - c.lo) - 2 * c.datum.uncertainty ≤
        (c.slackFactor - 1) * (2 * c.datum.uncertainty)) ∧
    (demoCertificate.hi - demoCertificate.lo) - 2 * demoMeasurement.uncertainty = 3 / 5 ∧
    (demoCertificate.slackFactor - 1) * (2 * demoMeasurement.uncertainty) = 4 / 5 ∧
    (2 : ℚ) ≤ demoMeasurement.value := by
  refine ⟨?_, ?_,
          by unfold demoCertificate demoMeasurement; norm_num,
          by unfold demoCertificate demoMeasurement; norm_num,
          demoCertificate.discharge⟩
  · intro m k lo hi δ₁ δ₂ hδ₁ hδ₂ h
    unfold Measurement.withinBandQ at h ⊢
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro claim c
    have hdisc := c.discriminating
    linarith

theorem empirical_discharge_s1002_quarter_eighth_convex_claims_and_demo_corner_ratios_matches_derived :
    (∀ (claim : ℚ → Prop) (c : EmpiricalDischarge claim),
      c.lo ≤ c.datum.value - (3 / 4) * c.datum.uncertainty ∧
      c.datum.value + (3 / 4) * c.datum.uncertainty ≤ c.hi ∧
      claim (c.datum.value - (3 / 4) * c.datum.uncertainty) ∧
      claim (c.datum.value + (3 / 4) * c.datum.uncertainty)) ∧
    (demoMeasurement.value - demoMeasurement.uncertainty) / demoCertificate.lo = 111 / 100 ∧
    (demoMeasurement.value + demoMeasurement.uncertainty) / demoCertificate.hi = 131 / 150 ∧
    (2 : ℚ) ≤ demoMeasurement.value := by
  refine ⟨?_,
          by unfold demoCertificate demoMeasurement; norm_num,
          by unfold demoCertificate demoMeasurement; norm_num,
          demoCertificate.discharge⟩
  intro claim c
  have hband := c.evidence
  unfold Measurement.withinBandQ at hband
  have hpos := c.resolved
  refine ⟨by linarith [hband.1, hband.2, hpos],
          by linarith [hband.1, hband.2, hpos],
          c.derivation _ (by linarith [hband.1, hband.2, hpos])
            (by linarith [hband.1, hband.2, hpos]),
          c.derivation _ (by linarith [hband.1, hband.2, hpos])
            (by linarith [hband.1, hband.2, hpos])⟩

theorem empirical_discharge_s1002_band_intersection_and_demo_midpoint_offset_matches_derived :
    (∀ (m : Measurement) (k lo₁ hi₁ lo₂ hi₂ : ℚ),
      m.withinBandQ k lo₁ hi₁ → m.withinBandQ k lo₂ hi₂ →
      m.withinBandQ k ((lo₁ + lo₂) / 2) ((hi₁ + hi₂) / 2)) ∧
    (∀ (claim : ℚ → Prop) (c : EmpiricalDischarge claim),
      2 * c.datum.uncertainty ≤ (c.hi - c.datum.value) + (c.datum.value - c.lo)) ∧
    (demoCertificate.lo + demoCertificate.hi) / 2 - demoMeasurement.value = 2 / 25 ∧
    (demoCertificate.lo + demoCertificate.hi) / 2 - demoMeasurement.value =
      (2 / 5) * demoMeasurement.uncertainty ∧
    (2 : ℚ) ≤ demoMeasurement.value := by
  refine ⟨?_, ?_,
          by unfold demoCertificate demoMeasurement; norm_num,
          by unfold demoCertificate demoMeasurement; norm_num,
          demoCertificate.discharge⟩
  · intro m k lo₁ hi₁ lo₂ hi₂ h₁ h₂
    unfold Measurement.withinBandQ at h₁ h₂ ⊢
    exact ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩
  · intro claim c
    have hband := c.evidence
    unfold Measurement.withinBandQ at hband
    linarith [hband.1, hband.2]

theorem empirical_discharge_s1006_seventh_eighths_convex_claims_and_demo_corner_products_matches_derived :
    (∀ (claim : ℚ → Prop) (c : EmpiricalDischarge claim),
      c.lo ≤ c.datum.value - (7 / 8) * c.datum.uncertainty ∧
      c.datum.value + (7 / 8) * c.datum.uncertainty ≤ c.hi ∧
      claim (c.datum.value - (7 / 8) * c.datum.uncertainty) ∧
      claim (c.datum.value + (7 / 8) * c.datum.uncertainty)) ∧
    (demoMeasurement.value - demoMeasurement.uncertainty) *
      (demoMeasurement.value + demoMeasurement.uncertainty) = 14541 / 2500 ∧
    demoMeasurement.value ^ 2 - demoMeasurement.uncertainty ^ 2 = 14541 / 2500 ∧
    (2 : ℚ) ≤ demoMeasurement.value := by
  refine ⟨?_,
          by unfold demoMeasurement; norm_num,
          by unfold demoMeasurement; norm_num,
          demoCertificate.discharge⟩
  intro claim c
  have hband := c.evidence
  unfold Measurement.withinBandQ at hband
  have hpos := c.resolved
  refine ⟨by linarith [hband.1, hband.2, hpos],
          by linarith [hband.1, hband.2, hpos],
          c.derivation _ (by linarith [hband.1, hband.2, hpos])
            (by linarith [hband.1, hband.2, hpos]),
          c.derivation _ (by linarith [hband.1, hband.2, hpos])
            (by linarith [hband.1, hband.2, hpos])⟩

theorem empirical_discharge_s1006_weighted_band_closure_and_demo_2sigma_slacks_matches_derived :
    (∀ (m : Measurement) (k lo₁ hi₁ lo₂ hi₂ : ℚ),
      m.withinBandQ k lo₁ hi₁ → m.withinBandQ k lo₂ hi₂ →
      m.withinBandQ k ((1 / 4) * lo₁ + (3 / 4) * lo₂) ((1 / 4) * hi₁ + (3 / 4) * hi₂)) ∧
    (∀ (claim : ℚ → Prop) (c : EmpiricalDischarge claim),
      c.datum.uncertainty ≤ c.datum.value - c.lo ∧
      c.datum.uncertainty ≤ c.hi - c.datum.value) ∧
    (demoMeasurement.value - 2 * demoMeasurement.uncertainty) - demoCertificate.lo = 1 / 50 ∧
    demoCertificate.hi - (demoMeasurement.value + 2 * demoMeasurement.uncertainty) = 9 / 50 ∧
    ((demoMeasurement.value - 2 * demoMeasurement.uncertainty) - demoCertificate.lo) +
      (demoCertificate.hi - (demoMeasurement.value + 2 * demoMeasurement.uncertainty)) = 1 / 5 ∧
    (2 : ℚ) ≤ demoMeasurement.value := by
  refine ⟨?_, ?_,
          by unfold demoCertificate demoMeasurement; norm_num,
          by unfold demoCertificate demoMeasurement; norm_num,
          by unfold demoCertificate demoMeasurement; norm_num,
          demoCertificate.discharge⟩
  · intro m k lo₁ hi₁ lo₂ hi₂ h₁ h₂
    unfold Measurement.withinBandQ at h₁ h₂ ⊢
    exact ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩
  · intro claim c
    have hband := c.evidence
    unfold Measurement.withinBandQ at hband
    exact ⟨by linarith [hband.1], by linarith [hband.2]⟩

theorem ed_s1010_sixteenth_claim_matches_derived :
    (∀ (claim : ℚ → Prop) (c : EmpiricalDischarge claim),
      c.lo ≤ (15 / 16) * c.datum.value +
        (1 / 16) * (c.datum.value - c.datum.uncertainty) ∧
      (15 / 16) * c.datum.value +
        (1 / 16) * (c.datum.value + c.datum.uncertainty) ≤ c.hi ∧
      claim ((15 / 16) * c.datum.value +
        (1 / 16) * (c.datum.value - c.datum.uncertainty)) ∧
      claim ((15 / 16) * c.datum.value +
        (1 / 16) * (c.datum.value + c.datum.uncertainty))) ∧
    (demoMeasurement.value + 2 * demoMeasurement.uncertainty) /
      (demoMeasurement.value - 2 * demoMeasurement.uncertainty) = 141 / 101 ∧
    (demoMeasurement.value - 2 * demoMeasurement.uncertainty) *
      (demoMeasurement.value + 2 * demoMeasurement.uncertainty) = 14241 / 2500 ∧
    (2 : ℚ) ≤ demoMeasurement.value := by
  refine ⟨?_,
          by unfold demoMeasurement; norm_num,
          by unfold demoMeasurement; norm_num,
          demoCertificate.discharge⟩
  intro claim c
  have hband := c.evidence
  unfold Measurement.withinBandQ at hband
  have hpos := c.resolved
  refine ⟨by linarith [hband.1, hband.2, hpos],
          by linarith [hband.1, hband.2, hpos],
          c.derivation _ (by linarith [hband.1, hband.2, hpos])
            (by linarith [hband.1, hband.2, hpos]),
          c.derivation _ (by linarith [hband.1, hband.2, hpos])
            (by linarith [hband.1, hband.2, hpos])⟩

theorem ed_s1010_band_dilation_matches_derived :
    (∀ (m : Measurement) (k lo hi δ₁ δ₂ : ℚ),
      0 ≤ δ₁ → 0 ≤ δ₂ → m.withinBandQ k lo hi →
      m.withinBandQ k (lo - δ₁) (hi + δ₂)) ∧
    (∀ (claim : ℚ → Prop) (c : EmpiricalDischarge claim),
      2 * c.datum.uncertainty ≤ (c.datum.value - c.lo) + (c.hi - c.datum.value)) ∧
    (demoCertificate.hi - (demoMeasurement.value + 2 * demoMeasurement.uncertainty)) /
      ((demoMeasurement.value - 2 * demoMeasurement.uncertainty) - demoCertificate.lo) = 9 ∧
    ((demoMeasurement.value - 2 * demoMeasurement.uncertainty) - demoCertificate.lo) *
      (demoCertificate.hi - (demoMeasurement.value + 2 * demoMeasurement.uncertainty)) =
      9 / 2500 ∧
    (2 : ℚ) ≤ demoMeasurement.value := by
  refine ⟨?_, ?_,
          by unfold demoCertificate demoMeasurement; norm_num,
          by unfold demoCertificate demoMeasurement; norm_num,
          demoCertificate.discharge⟩
  · intro m k lo hi δ₁ δ₂ hδ₁ hδ₂ h
    unfold Measurement.withinBandQ at h ⊢
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro claim c
    have hband := c.evidence
    unfold Measurement.withinBandQ at hband
    linarith [hband.1, hband.2]

end PhysProof

namespace PhysProof
assert_no_sorry Measurement.withinBandQ_one_iff
assert_no_sorry Measurement.consistentWith_of_withinBandQ_enclosure
assert_no_sorry EmpiricalDischarge.discharge
assert_no_sorry empirical_discharge_window_consistency_matches_derived
assert_no_sorry empirical_discharge_k_sigma_monotonicity_matches_derived
assert_no_sorry empirical_discharge_demo_certificate_matches_derived
assert_no_sorry empirical_discharge_enclosure_monotonicity_matches_derived
assert_no_sorry empirical_discharge_demo_critical_sigma_matches_derived
assert_no_sorry empirical_discharge_slack_lower_bound_and_2sigma_demo_matches_derived
assert_no_sorry empirical_discharge_convex_claim_and_antidegeneracy_matches_derived
assert_no_sorry empirical_discharge_symmetric_margin_and_demo_slacks_matches_derived
assert_no_sorry empirical_discharge_midpoint_claim_and_falsifier_window_exclusion_matches_derived
assert_no_sorry empirical_discharge_s998_three_fourth_convex_claim_and_window_span_matches_derived
assert_no_sorry empirical_discharge_s998_band_shift_invariance_and_demo_slack_margin_matches_derived
assert_no_sorry empirical_discharge_s1002_quarter_eighth_convex_claims_and_demo_corner_ratios_matches_derived
assert_no_sorry empirical_discharge_s1002_band_intersection_and_demo_midpoint_offset_matches_derived
assert_no_sorry empirical_discharge_s1006_seventh_eighths_convex_claims_and_demo_corner_products_matches_derived
assert_no_sorry empirical_discharge_s1006_weighted_band_closure_and_demo_2sigma_slacks_matches_derived
assert_no_sorry ed_s1010_sixteenth_claim_matches_derived
assert_no_sorry ed_s1010_band_dilation_matches_derived
assert_pure_kernel Measurement.withinBandQ_one_iff
assert_pure_kernel Measurement.consistentWith_of_withinBandQ_enclosure
assert_pure_kernel EmpiricalDischarge.discharge
assert_pure_kernel EmpiricalDischarge.falsifier
assert_pure_kernel empirical_discharge_window_consistency_matches_derived
assert_pure_kernel empirical_discharge_k_sigma_monotonicity_matches_derived
assert_pure_kernel empirical_discharge_demo_certificate_matches_derived
assert_pure_kernel empirical_discharge_enclosure_monotonicity_matches_derived
assert_pure_kernel empirical_discharge_demo_critical_sigma_matches_derived
assert_pure_kernel empirical_discharge_slack_lower_bound_and_2sigma_demo_matches_derived
assert_pure_kernel empirical_discharge_convex_claim_and_antidegeneracy_matches_derived
assert_pure_kernel empirical_discharge_symmetric_margin_and_demo_slacks_matches_derived
assert_pure_kernel empirical_discharge_midpoint_claim_and_falsifier_window_exclusion_matches_derived
assert_pure_kernel empirical_discharge_s998_three_fourth_convex_claim_and_window_span_matches_derived
assert_pure_kernel empirical_discharge_s998_band_shift_invariance_and_demo_slack_margin_matches_derived
assert_pure_kernel empirical_discharge_s1002_quarter_eighth_convex_claims_and_demo_corner_ratios_matches_derived
assert_pure_kernel empirical_discharge_s1002_band_intersection_and_demo_midpoint_offset_matches_derived
assert_pure_kernel empirical_discharge_s1006_seventh_eighths_convex_claims_and_demo_corner_products_matches_derived
assert_pure_kernel empirical_discharge_s1006_weighted_band_closure_and_demo_2sigma_slacks_matches_derived
assert_pure_kernel ed_s1010_sixteenth_claim_matches_derived
assert_pure_kernel ed_s1010_band_dilation_matches_derived
end PhysProof
