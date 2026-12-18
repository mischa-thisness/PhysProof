import PhysProof.Physics.QFT.Constructive.RenormalizationGroup
import PhysProof.Physics.QFT.Constructive.WilsonStrongCouplingDecayRate
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Lattice Gap Rung4 Objects — `latticeGapSurvivesContinuumLimit_unconditional` (`LatticeLimit.lean`) is, as typed, equivalent to `∃ x: ℝ, 0 < x` (`LatticeLimitStatementAudit.targetConclusion_iff_exists_pos`). -/

noncomputable section

namespace PhysProof.LatticeGapRung4Objects

open Filter Topology MeasureTheory ProbabilityTheory
open PhysProof.Constructive
open PhysProof.WilsonConfiguration PhysProof.WilsonGibbs PhysProof.LatticeRectangle
open PhysProof.WilsonPlaquetteGraph PhysProof.WilsonActivatedConnectionBound
open PhysProof.WilsonStrongCouplingDecay PhysProof.WilsonStrongCouplingDecayRate
open scoped ENNReal

def wilsonBetaOneLoop (N : ℕ) (a : ℝ) : ℝ :=
  4 * N * betaCoefficient_SUN N * Real.log a⁻¹

theorem wilsonBetaOneLoop_eq_two_N_div_sq (N : ℕ) (hN : 1 ≤ N) {a : ℝ}
    (ha : 0 < a) (ha1 : a < 1) :
    wilsonBetaOneLoop N a =
      2 * N / ((oneLoopRGFlow (betaCoefficient_SUN N)
        (betaCoefficient_SUN_pos N hN)).coupling a) ^ 2 := by
  have hb := betaCoefficient_SUN_pos N hN
  have hlog : 0 < Real.log a⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨ha, ha1⟩)
  have hpos : 0 ≤ 2 * betaCoefficient_SUN N * Real.log a⁻¹ := by positivity
  have hc : (0 < a ∧ a < 1) = True := eq_true ⟨ha, ha1⟩
  simp only [oneLoopRGFlow, hc, ↓reduceIte, div_pow, one_pow, Real.sq_sqrt hpos,
    wilsonBetaOneLoop]
  field_simp
  ring

theorem tendsto_wilsonBetaOneLoop (N : ℕ) (hN : 1 ≤ N) :
    Tendsto (wilsonBetaOneLoop N) (𝓝[>] 0) atTop := by
  have hb := betaCoefficient_SUN_pos N hN
  have hc : 0 < 4 * (N : ℝ) * betaCoefficient_SUN N := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  have hlog : Tendsto (fun a : ℝ => Real.log a⁻¹) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  exact hlog.const_mul_atTop hc

theorem wilsonBetaOneLoop_exp_neg (N : ℕ) (hN : 1 ≤ N) (β : ℝ) :
    wilsonBetaOneLoop N (Real.exp (-(β / (4 * N * betaCoefficient_SUN N)))) = β := by
  have hb := betaCoefficient_SUN_pos N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hk : (4 * (N : ℝ) * betaCoefficient_SUN N) ≠ 0 := by positivity
  unfold wilsonBetaOneLoop
  rw [Real.log_inv, Real.log_exp, neg_neg]
  field_simp

theorem wilsonBetaOneLoop_pos (N : ℕ) (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    0 < wilsonBetaOneLoop N a := by
  have hb := betaCoefficient_SUN_pos N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : 0 < Real.log a⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨ha, ha1⟩)
  unfold wilsonBetaOneLoop
  positivity

def ValidClusterRateAt (N : ℕ) (β r : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
  ∀ (L : ℕ) [NeZero L] (S T : Finset (Edge 4 L)), Disjoint S T →
    ∀ (m : ℕ), SeparatedAt S T m →
    ∀ (F G : ConfigSpace N (Edge 4 L) → ℝ), Measurable F → Measurable G →
      DependsOn F (S : Set _) → DependsOn G (T : Set _) →
    ∀ (MF MG : ℝ), 0 ≤ MF → 0 ≤ MG → (∀ U, |F U| ≤ MF) → (∀ U, |G U| ≤ MG) →
      |covariance F G (wilsonGibbs (torusPlaquettes 4 L) β)| ≤
        C * MF * MG * (S.card : ℝ) * Real.exp (-r * (m : ℝ))

def clusterRateAt (N : ℕ) (β : ℝ) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : ValidClusterRateAt N β r), ENNReal.ofReal r

theorem validClusterRateAt_antitone {N : ℕ} {β r r' : ℝ} (h : ValidClusterRateAt N β r)
    (hle : r' ≤ r) : ValidClusterRateAt N β r' := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, ?_⟩
  intro L _ S T hST m hsep F G hF hG hFS hGT MF MG hMF hMG hFb hGb
  refine (h L S T hST m hsep F G hF hG hFS hGT MF MG hMF hMG hFb hGb).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hle) (Nat.cast_nonneg m))

theorem validClusterRateAt_of_valid {N : ℕ} {β r : ℝ} (h : ValidDecayRate β r) :
    ValidClusterRateAt N β r := by
  refine ⟨3 / 5, by norm_num, ?_⟩
  intro L _ S T hST m hsep F G hF hG hFS hGT MF MG hMF hMG hFb hGb
  have := h N L S T hST m hsep F G hF hG hFS hGT MF MG hMF hMG hFb hGb
  calc _ ≤ MF * MG * (3 * (S.card : ℝ) / 5) * Real.exp (-r * (m : ℝ)) := this
    _ = 3 / 5 * MF * MG * (S.card : ℝ) * Real.exp (-r * (m : ℝ)) := by ring

theorem ofReal_le_clusterRateAt {N : ℕ} {β r : ℝ} (h : ValidClusterRateAt N β r) :
    ENNReal.ofReal r ≤ clusterRateAt N β :=
  le_iSup₂_of_le r h le_rfl

theorem strongCouplingDecayRate_le_clusterRateAt (N : ℕ) (β : ℝ) :
    strongCouplingDecayRate β ≤ clusterRateAt N β := by
  rw [strongCouplingDecayRate_le_iff]
  intro r hr
  exact ofReal_le_clusterRateAt (validClusterRateAt_of_valid hr)

theorem log_two_le_clusterRateAt (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (hβs : β ≤ 1 / 160) :
    ENNReal.ofReal (Real.log 2) ≤ clusterRateAt N β :=
  ofReal_le_clusterRateAt (validClusterRateAt_of_valid (validDecayRate_four_log_two hβ hβs))

theorem validClusterRateAt_zero_coupling (N : ℕ) (r : ℝ) : ValidClusterRateAt N 0 r :=
  validClusterRateAt_of_valid (validDecayRate_zero r)

theorem clusterRateAt_zero (N : ℕ) : clusterRateAt N 0 = ⊤ := by
  unfold clusterRateAt
  rw [iSup₂_eq_top]
  intro b hb
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (lt_top_iff_ne_top.mp hb)
  exact ⟨(n : ℝ), validClusterRateAt_zero_coupling N _, by simpa using hn⟩

def strongWindowSpacing (N : ℕ) : ℝ :=
  Real.exp (-(1 / (160 * (4 * N * betaCoefficient_SUN N))))

theorem strongWindowSpacing_lt_one (N : ℕ) (hN : 1 ≤ N) : strongWindowSpacing N < 1 := by
  have hb := betaCoefficient_SUN_pos N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  unfold strongWindowSpacing
  have : 0 < 1 / (160 * (4 * (N : ℝ) * betaCoefficient_SUN N)) := by positivity
  calc Real.exp (-(1 / (160 * (4 * (N : ℝ) * betaCoefficient_SUN N))))
      < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

theorem wilsonBetaOneLoop_mem_window (N : ℕ) (hN : 1 ≤ N) {a : ℝ}
    (ha : strongWindowSpacing N ≤ a) (ha1 : a ≤ 1) :
    0 ≤ wilsonBetaOneLoop N a ∧ wilsonBetaOneLoop N a ≤ 1 / 160 := by
  have hb := betaCoefficient_SUN_pos N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hk : 0 < 4 * (N : ℝ) * betaCoefficient_SUN N := by positivity
  have ha0 : 0 < a := lt_of_lt_of_le (Real.exp_pos _) ha
  have hlog_nonneg : 0 ≤ Real.log a⁻¹ := by
    rw [Real.log_inv]; exact neg_nonneg.mpr (Real.log_nonpos ha0.le ha1)
  refine ⟨by unfold wilsonBetaOneLoop; positivity, ?_⟩
  have hla : -(1 / (160 * (4 * N * betaCoefficient_SUN N))) ≤ Real.log a := by
    have := Real.log_le_log (Real.exp_pos _) ha
    rwa [Real.log_exp] at this
  have hli : Real.log a⁻¹ ≤ 1 / (160 * (4 * N * betaCoefficient_SUN N)) := by
    rw [Real.log_inv]; linarith
  unfold wilsonBetaOneLoop
  calc 4 * (N : ℝ) * betaCoefficient_SUN N * Real.log a⁻¹
      ≤ 4 * N * betaCoefficient_SUN N * (1 / (160 * (4 * N * betaCoefficient_SUN N))) :=
        mul_le_mul_of_nonneg_left hli hk.le
    _ = 1 / 160 := by field_simp

theorem rung4_inequality_on_strong_window (N : ℕ) (hN : 1 ≤ N) {a : ℝ}
    (ha : strongWindowSpacing N ≤ a) (ha1 : a < 1) :
    ENNReal.ofReal (Real.log 2 * a) ≤ clusterRateAt N (wilsonBetaOneLoop N a) := by
  obtain ⟨h0, h1⟩ := wilsonBetaOneLoop_mem_window N hN ha ha1.le
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (log_two_le_clusterRateAt N h0 h1)
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have ha0 : 0 < a := lt_of_lt_of_le (Real.exp_pos _) ha
  nlinarith

theorem strongWindowSpacing_two_gt : (97 / 100 : ℝ) < strongWindowSpacing 2 := by
  have hy : (1 : ℝ) / (160 * (4 * ((2 : ℕ) : ℝ) * betaCoefficient_SUN 2)) =
      48 * Real.pi ^ 2 / 28160 := by
    unfold betaCoefficient_SUN
    have : Real.pi ≠ 0 := Real.pi_ne_zero
    push_cast
    field_simp
    ring
  have hp4 : Real.pi ≤ 4 := Real.pi_le_four
  have hp0 : 0 < Real.pi := Real.pi_pos
  have hp2 : Real.pi ^ 2 ≤ 16 := by nlinarith
  have hbound : 48 * Real.pi ^ 2 / 28160 < 3 / 100 := by
    rw [div_lt_iff₀ (by norm_num)]; nlinarith
  unfold strongWindowSpacing
  rw [hy]
  have := Real.add_one_le_exp (-(48 * Real.pi ^ 2 / 28160))
  linarith

def Rung4Shape (m : ℝ → ℝ≥0∞) (β : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
    ENNReal.ofReal (c * a) ≤ m (β a)

def LatticeGapRung4 (N : ℕ) : Prop :=
  Rung4Shape (clusterRateAt N) (wilsonBetaOneLoop N)

theorem rung4Shape_exp_neg_log :
    Rung4Shape (fun b => ENNReal.ofReal (Real.exp (-b))) (fun a => Real.log a⁻¹) := by
  refine ⟨1, one_pos, 1, one_pos, fun a ha _ => ?_⟩
  apply ENNReal.ofReal_le_ofReal
  change 1 * a ≤ Real.exp (-Real.log a⁻¹)
  rw [Real.log_inv, neg_neg, Real.exp_log ha, one_mul]

theorem not_rung4Shape_exp_neg_two_log :
    ¬ Rung4Shape (fun b => ENNReal.ofReal (Real.exp (-(2 * b)))) (fun a => Real.log a⁻¹) := by
  rintro ⟨c, hc, a₀, ha₀, h⟩
  set a : ℝ := min (c / 2) (a₀ / 2) with ha_def
  have ha : 0 < a := lt_min (by linarith) (by linarith)
  have ha1 : a < a₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hac : a ≤ c / 2 := min_le_left _ _
  have h1 := h a ha ha1
  have key : Real.exp (-(2 * Real.log a⁻¹)) = a ^ 2 := by
    rw [Real.log_inv, mul_neg, neg_neg, two_mul, Real.exp_add, Real.exp_log ha]
    ring
  simp only at h1
  rw [key] at h1
  have h2 : c * a ≤ a ^ 2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have h3 : c ≤ a := le_of_mul_le_mul_right (by nlinarith : c * a ≤ a * a) ha
  linarith

theorem not_rung4Shape_zero (β : ℝ → ℝ) : ¬ Rung4Shape (fun _ => 0) β := by
  rintro ⟨c, hc, a₀, ha₀, hall⟩
  have := hall (a₀ / 2) (by positivity) (by linarith)
  have hpos : 0 < c * (a₀ / 2) := by positivity
  exact (ENNReal.ofReal_pos.mpr hpos).ne' (nonpos_iff_eq_zero.mp this)

theorem rung4Shape_constant_strong_coupling (N : ℕ) :
    Rung4Shape (clusterRateAt N) (fun _ => 1 / 160) := by
  refine ⟨Real.log 2, Real.log_pos (by norm_num), 1, one_pos, fun a ha ha1 => ?_⟩
  refine le_trans ?_ (log_two_le_clusterRateAt N (by norm_num) le_rfl)
  apply ENNReal.ofReal_le_ofReal
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  nlinarith

theorem rung4_of_eventually_top (N : ℕ) (hN : 1 ≤ N)
    (htop : ∀ᶠ β in atTop, clusterRateAt N β = ⊤) : LatticeGapRung4 N := by
  have hev := (tendsto_wilsonBetaOneLoop N hN).eventually htop
  obtain ⟨a₀, ha₀, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp hev)
  refine ⟨1, one_pos, a₀, ha₀, fun a ha ha1 => ?_⟩
  have hmem : a ∈ Set.Ioi (0 : ℝ) := ha
  have hd : dist a 0 < a₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ha]; exact ha1
  change ENNReal.ofReal (1 * a) ≤ clusterRateAt N (wilsonBetaOneLoop N a)
  rw [hball hd hmem]
  exact le_top

theorem gaugeGroup_subsingleton_of_le_one {N : ℕ} (hN : N ≤ 1) :
    Subsingleton (GaugeGroup N) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hN with rfl | rfl
  · exact ⟨fun A B => Subtype.ext (Subsingleton.elim _ _)⟩
  · have key : ∀ C : GaugeGroup 1, (C : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
      intro C
      have hd := C.2.2
      ext i j
      fin_cases i; fin_cases j
      simpa [Matrix.det_fin_one] using hd
    exact ⟨fun A B => Subtype.ext ((key A).trans (key B).symm)⟩

theorem not_subsingleton_gaugeGroup_two : ¬ Subsingleton (GaugeGroup 2) := by
  intro h
  have hmem : (-1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff]
      simp
    · rw [Matrix.det_neg]
      simp
  have he := congrArg (fun C : GaugeGroup 2 => (C : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
    (h.elim ⟨-1, hmem⟩ 1)
  simp at he
  norm_num at he

theorem validClusterRateAt_of_le_one {N : ℕ} (hN : N ≤ 1) (β r : ℝ) :
    ValidClusterRateAt N β r := by
  have := gaugeGroup_subsingleton_of_le_one hN
  refine ⟨0, le_rfl, ?_⟩
  intro L _ S T hST m hsep F G hF hG hFS hGT MF MG hMF hMG hFb hGb
  have : IsProbabilityMeasure (wilsonGibbs (N := N) (torusPlaquettes 4 L) β) :=
    wilsonGibbs_isProbability _ _
  have hFc : F = fun _ => F (fun _ => 1) := by
    funext U; exact congrArg F (Subsingleton.elim _ _)
  rw [hFc, covariance_const_left]
  simp

theorem clusterRateAt_of_le_one {N : ℕ} (hN : N ≤ 1) (β : ℝ) : clusterRateAt N β = ⊤ := by
  unfold clusterRateAt
  rw [iSup₂_eq_top]
  intro b hb
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (lt_top_iff_ne_top.mp hb)
  exact ⟨(n : ℝ), validClusterRateAt_of_le_one hN β _, by simpa using hn⟩

theorem validClusterRateAt_one (β r : ℝ) : ValidClusterRateAt 1 β r :=
  validClusterRateAt_of_le_one le_rfl β r

theorem clusterRateAt_one (β : ℝ) : clusterRateAt 1 β = ⊤ :=
  clusterRateAt_of_le_one le_rfl β

theorem latticeGapRung4_zero : LatticeGapRung4 0 := by
  refine ⟨1, one_pos, 1, one_pos, fun a _ _ => ?_⟩
  rw [clusterRateAt_of_le_one (by norm_num)]
  exact le_top

theorem latticeGapRung4_one : LatticeGapRung4 1 :=
  rung4_of_eventually_top 1 le_rfl (Eventually.of_forall clusterRateAt_one)

theorem rung4Shape_wilsonBetaOneLoop_eventually_pos {m : ℝ → ℝ≥0∞} (N : ℕ) (hN : 1 ≤ N)
    (h : Rung4Shape m (wilsonBetaOneLoop N)) :
    ∃ β₁ : ℝ, ∀ β : ℝ, β₁ ≤ β → 0 < m β := by
  obtain ⟨c, hc, a₀, ha₀, hall⟩ := h
  have hb := betaCoefficient_SUN_pos N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hk : 0 < 4 * (N : ℝ) * betaCoefficient_SUN N := by positivity
  refine ⟨4 * (N : ℝ) * betaCoefficient_SUN N * (|Real.log a₀| + 1), fun β hβ => ?_⟩
  have ha : 0 < Real.exp (-(β / (4 * N * betaCoefficient_SUN N))) := Real.exp_pos _
  have hβk : |Real.log a₀| + 1 ≤ β / (4 * N * betaCoefficient_SUN N) := by
    rw [le_div_iff₀ hk]; linarith
  have hlt : Real.exp (-(β / (4 * N * betaCoefficient_SUN N))) < a₀ := by
    rw [← Real.exp_log ha₀]
    apply Real.exp_lt_exp.mpr
    have := neg_abs_le (Real.log a₀)
    linarith
  have key := hall _ ha hlt
  rw [wilsonBetaOneLoop_exp_neg N hN β] at key
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (mul_pos hc ha)) key

theorem latticeGapRung4_eventually_pos (N : ℕ) (hN : 1 ≤ N) (h : LatticeGapRung4 N) :
    ∃ β₁ : ℝ, ∀ β : ℝ, β₁ ≤ β → 0 < clusterRateAt N β :=
  rung4Shape_wilsonBetaOneLoop_eventually_pos N hN h

def PinnedPrefactorBound (N : ℕ) (β : ℝ) : Prop :=
  ∀ (L : ℕ) [NeZero L] (S T : Finset (Edge 4 L)), Disjoint S T →
    ∀ (F G : ConfigSpace N (Edge 4 L) → ℝ), Measurable F → Measurable G →
      DependsOn F (S : Set _) → DependsOn G (T : Set _) →
    ∀ (MF MG : ℝ), 0 ≤ MF → 0 ≤ MG → (∀ U, |F U| ≤ MF) → (∀ U, |G U| ≤ MG) →
      |covariance F G (wilsonGibbs (torusPlaquettes 4 L) β)| ≤
        MF * MG * (3 * (S.card : ℝ) / 5)

theorem separatedAt_zero {d L : ℕ} [NeZero L] (S T : Finset (Edge d L)) :
    SeparatedAt S T 0 := by
  intro p _ r _
  simp

theorem pinnedPrefactorBound_of_validDecayRate {β r : ℝ} (h : ValidDecayRate β r) (N : ℕ) :
    PinnedPrefactorBound N β := by
  intro L _ S T hST F G hF hG hFS hGT MF MG hMF hMG hFb hGb
  have := h N L S T hST 0 (separatedAt_zero S T) F G hF hG hFS hGT MF MG hMF hMG hFb hGb
  simpa using this

theorem pinnedPrefactorBound_strong (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (hβs : β ≤ 1 / 160) :
    PinnedPrefactorBound N β :=
  pinnedPrefactorBound_of_validDecayRate (validDecayRate_four_log_two hβ hβs) N

theorem pinnedPrefactorBound_of_strongCouplingDecayRate_pos {β : ℝ}
    (h : 0 < strongCouplingDecayRate β) (N : ℕ) : PinnedPrefactorBound N β := by
  unfold strongCouplingDecayRate at h
  obtain ⟨r, hr⟩ := lt_iSup_iff.mp h
  obtain ⟨hv, _⟩ := lt_iSup_iff.mp hr
  exact pinnedPrefactorBound_of_validDecayRate hv N

theorem strongCouplingDecayRate_eq_zero_of_not_pinned {N : ℕ} {β : ℝ}
    (h : ¬ PinnedPrefactorBound N β) : strongCouplingDecayRate β = 0 := by
  by_contra h'
  exact h (pinnedPrefactorBound_of_strongCouplingDecayRate_pos (pos_iff_ne_zero.mpr h') N)

theorem rung4Shape_pinned_forces_prefactor_bound (N : ℕ) (hN : 1 ≤ N)
    (h : Rung4Shape strongCouplingDecayRate (wilsonBetaOneLoop N)) :
    ∃ β₁ : ℝ, ∀ β : ℝ, β₁ ≤ β → ∀ N' : ℕ, PinnedPrefactorBound N' β := by
  obtain ⟨β₁, hβ₁⟩ := rung4Shape_wilsonBetaOneLoop_eventually_pos N hN h
  exact ⟨β₁, fun β hβ N' => pinnedPrefactorBound_of_strongCouplingDecayRate_pos (hβ₁ β hβ) N'⟩

example : wilsonBetaOneLoop 3 (Real.exp (-(6 / (4 * (3 : ℕ) * betaCoefficient_SUN 3)))) = 6 :=
  wilsonBetaOneLoop_exp_neg 3 (by norm_num) 6

example : wilsonBetaOneLoop 2 (1 / 2) =
    2 * (2 : ℕ) / ((oneLoopRGFlow (betaCoefficient_SUN 2)
      (betaCoefficient_SUN_pos 2 (by norm_num))).coupling (1 / 2)) ^ 2 :=
  wilsonBetaOneLoop_eq_two_N_div_sq 2 (by norm_num) (by norm_num) (by norm_num)

example : ENNReal.ofReal (Real.log 2 * strongWindowSpacing 2) ≤
    clusterRateAt 2 (wilsonBetaOneLoop 2 (strongWindowSpacing 2)) :=
  rung4_inequality_on_strong_window 2 (by norm_num) le_rfl
    (strongWindowSpacing_lt_one 2 (by norm_num))

example : ENNReal.ofReal (Real.log 2) ≤ clusterRateAt 3 (1 / 200) :=
  log_two_le_clusterRateAt 3 (by norm_num) (by norm_num)

example : PinnedPrefactorBound 2 (1 / 160) :=
  pinnedPrefactorBound_strong 2 (by norm_num) le_rfl

example : clusterRateAt 2 0 = ⊤ := clusterRateAt_zero 2

example : clusterRateAt 1 100 = ⊤ := clusterRateAt_one 100
example : ValidClusterRateAt 0 100 1000 := validClusterRateAt_of_le_one (by norm_num) 100 1000

end PhysProof.LatticeGapRung4Objects

namespace PhysProof.LatticeGapRung4Objects
assert_no_sorry wilsonBetaOneLoop_eq_two_N_div_sq
assert_no_sorry tendsto_wilsonBetaOneLoop
assert_no_sorry wilsonBetaOneLoop_exp_neg
assert_no_sorry wilsonBetaOneLoop_pos
assert_no_sorry validClusterRateAt_antitone
assert_no_sorry validClusterRateAt_of_valid
assert_no_sorry ofReal_le_clusterRateAt
assert_no_sorry strongCouplingDecayRate_le_clusterRateAt
assert_no_sorry log_two_le_clusterRateAt
assert_no_sorry validClusterRateAt_zero_coupling
assert_no_sorry clusterRateAt_zero
assert_no_sorry strongWindowSpacing_lt_one
assert_no_sorry wilsonBetaOneLoop_mem_window
assert_no_sorry rung4_inequality_on_strong_window
assert_no_sorry strongWindowSpacing_two_gt
assert_no_sorry rung4Shape_exp_neg_log
assert_no_sorry not_rung4Shape_exp_neg_two_log
assert_no_sorry not_rung4Shape_zero
assert_no_sorry rung4Shape_constant_strong_coupling
assert_no_sorry rung4_of_eventually_top
assert_no_sorry gaugeGroup_subsingleton_of_le_one
assert_no_sorry not_subsingleton_gaugeGroup_two
assert_no_sorry validClusterRateAt_of_le_one
assert_no_sorry clusterRateAt_of_le_one
assert_no_sorry validClusterRateAt_one
assert_no_sorry clusterRateAt_one
assert_no_sorry latticeGapRung4_zero
assert_no_sorry latticeGapRung4_one
assert_no_sorry rung4Shape_wilsonBetaOneLoop_eventually_pos
assert_no_sorry latticeGapRung4_eventually_pos
assert_no_sorry separatedAt_zero
assert_no_sorry pinnedPrefactorBound_of_validDecayRate
assert_no_sorry pinnedPrefactorBound_strong
assert_no_sorry pinnedPrefactorBound_of_strongCouplingDecayRate_pos
assert_no_sorry strongCouplingDecayRate_eq_zero_of_not_pinned
assert_no_sorry rung4Shape_pinned_forces_prefactor_bound

assert_pure_kernel wilsonBetaOneLoop
assert_pure_kernel wilsonBetaOneLoop_eq_two_N_div_sq
assert_pure_kernel tendsto_wilsonBetaOneLoop
assert_pure_kernel wilsonBetaOneLoop_exp_neg
assert_pure_kernel wilsonBetaOneLoop_pos
assert_pure_kernel ValidClusterRateAt
assert_pure_kernel clusterRateAt
assert_pure_kernel validClusterRateAt_antitone
assert_pure_kernel validClusterRateAt_of_valid
assert_pure_kernel ofReal_le_clusterRateAt
assert_pure_kernel strongCouplingDecayRate_le_clusterRateAt
assert_pure_kernel log_two_le_clusterRateAt
assert_pure_kernel validClusterRateAt_zero_coupling
assert_pure_kernel clusterRateAt_zero
assert_pure_kernel strongWindowSpacing
assert_pure_kernel strongWindowSpacing_lt_one
assert_pure_kernel wilsonBetaOneLoop_mem_window
assert_pure_kernel rung4_inequality_on_strong_window
assert_pure_kernel strongWindowSpacing_two_gt
assert_pure_kernel Rung4Shape
assert_pure_kernel LatticeGapRung4
assert_pure_kernel rung4Shape_exp_neg_log
assert_pure_kernel not_rung4Shape_exp_neg_two_log
assert_pure_kernel not_rung4Shape_zero
assert_pure_kernel rung4Shape_constant_strong_coupling
assert_pure_kernel rung4_of_eventually_top
assert_pure_kernel gaugeGroup_subsingleton_of_le_one
assert_pure_kernel not_subsingleton_gaugeGroup_two
assert_pure_kernel validClusterRateAt_of_le_one
assert_pure_kernel clusterRateAt_of_le_one
assert_pure_kernel validClusterRateAt_one
assert_pure_kernel clusterRateAt_one
assert_pure_kernel latticeGapRung4_zero
assert_pure_kernel latticeGapRung4_one
assert_pure_kernel rung4Shape_wilsonBetaOneLoop_eventually_pos
assert_pure_kernel latticeGapRung4_eventually_pos
assert_pure_kernel PinnedPrefactorBound
assert_pure_kernel separatedAt_zero
assert_pure_kernel pinnedPrefactorBound_of_validDecayRate
assert_pure_kernel pinnedPrefactorBound_strong
assert_pure_kernel pinnedPrefactorBound_of_strongCouplingDecayRate_pos
assert_pure_kernel strongCouplingDecayRate_eq_zero_of_not_pinned
assert_pure_kernel rung4Shape_pinned_forces_prefactor_bound
end PhysProof.LatticeGapRung4Objects
