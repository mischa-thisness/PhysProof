import PhysProof.Physics.QFT.Constructive.LatticeGaugeTheory
import PhysProof.Physics.QFT.Constructive.TransferMatrix
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Lattice Gap Statement Audit — Which formulations of a uniform lattice gap have content. `TargetConclusion`, once an open theorem in `LatticeLimit.lean`, says only that a positive number exists. -/

namespace PhysProof.Constructive

namespace LatticeLimitStatementAudit

open Real

def TargetConclusion : Prop :=
  ∃ (gapBound : ℝ), 0 < gapBound ∧
    ∃ (latticeGap : ℝ → ℝ),
      (∀ (a : ℝ), 0 < a → gapBound ≤ latticeGap a) ∧
      (∀ (a : ℝ), 0 < a → 0 < latticeGap a)

theorem targetConclusion_iff_exists_pos :
    TargetConclusion ↔ ∃ x : ℝ, 0 < x := by
  constructor
  · rintro ⟨gapBound, hpos, _⟩
    exact ⟨gapBound, hpos⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, hx, fun _ => x, fun _ _ => le_rfl, fun _ _ => hx⟩

theorem targetConclusion_holds : TargetConclusion :=
  targetConclusion_iff_exists_pos.mpr ⟨1, one_pos⟩

def PinnedGap (ev₀ ev₁ : ℝ → ℝ) : Prop :=
  ∃ (gapBound : ℝ), 0 < gapBound ∧
    ∀ (a : ℝ), 0 < a → gapBound ≤ LatticeMassGap (ev₀ a) (ev₁ a) a

theorem formulaPinned_existential_is_gameable :
    ∃ (ev₀ ev₁ : ℝ → ℝ),
      PinnedGap ev₀ ev₁ ∧ ∀ a : ℝ, 0 < a → LatticeMassGap (ev₀ a) (ev₁ a) a = 1 := by
  refine ⟨fun a => Real.exp (-a), fun a => Real.exp (-(2 * a)), ?_, ?_⟩
  · refine ⟨1, one_pos, fun a ha => ?_⟩
    have h : LatticeMassGap (Real.exp (-a)) (Real.exp (-(2 * a))) a = 1 := by
      have ha' : a ≠ 0 := ne_of_gt ha
      rw [LatticeMassGap, ← Real.exp_sub, Real.log_exp]
      field_simp
      norm_num
    exact le_of_eq h.symm
  · intro a ha
    have ha' : a ≠ 0 := ne_of_gt ha
    rw [LatticeMassGap, ← Real.exp_sub, Real.log_exp]
    field_simp
    norm_num

theorem definedPair_can_fail :
    ¬ PinnedGap (fun _ => 1) (fun a => Real.exp (-(a ^ 2))) := by
  rintro ⟨c, hc, h⟩
  have key : ∀ a : ℝ, 0 < a →
      LatticeMassGap 1 (Real.exp (-(a ^ 2))) a = a := by
    intro a ha
    have ha' : a ≠ 0 := ne_of_gt ha
    rw [LatticeMassGap, div_one, Real.log_exp, neg_neg]
    field_simp
  have hhalf : (0 : ℝ) < c / 2 := by linarith
  have := h (c / 2) hhalf
  rw [key (c / 2) hhalf] at this
  linarith

theorem definedPair_can_hold (g : ℝ) (N : ℕ) (hg : 0 < g) (hN : 0 < N) :
    PinnedGap (fun a => transferEv0 g a) (fun a => transferEv1 g N a) :=
  latticeGapSurvives_2D_SUN_export g N hg hN

theorem statement_ladder_summary :
    TargetConclusion ∧
    (¬ PinnedGap (fun _ => 1) (fun a => Real.exp (-(a ^ 2)))) ∧
    PinnedGap (fun a => transferEv0 1 a) (fun a => transferEv1 1 2 a) :=
  ⟨targetConclusion_holds, definedPair_can_fail,
    definedPair_can_hold 1 2 one_pos (by norm_num)⟩

example : LatticeMassGap 1 (Real.exp (-((1 : ℝ) / 4) ^ 2)) (1 / 4) = 1 / 4 := by
  rw [LatticeMassGap, div_one, Real.log_exp, neg_neg]
  norm_num

theorem transferEv1_closed_form (g : ℝ) (N : ℕ) (a : ℝ) :
    transferEv1 g N a = Real.exp (-(g ^ 2) * (N : ℝ) * a / 2) := rfl

theorem ratio_2D_family (g : ℝ) (N : ℕ) (a : ℝ) :
    transferEv1 g N a / transferEv0 g a = Real.exp (-(g ^ 2 * (N : ℝ) / 2) * a) := by
  rw [transferEv0_eq_one, div_one, transferEv1_closed_form]
  congr 1
  ring

example (a : ℝ) :
    transferEv1 1 2 a / transferEv0 1 a = Real.exp (-(2 * a)) / Real.exp (-a) := by
  rw [ratio_2D_family, ← Real.exp_sub]
  congr 1
  push_cast
  ring

example (a : ℝ) :
    LatticeMassGap (transferEv0 1 a) (transferEv1 1 2 a) a =
      LatticeMassGap (Real.exp (-a)) (Real.exp (-(2 * a))) a := by
  have h : transferEv1 1 2 a / transferEv0 1 a = Real.exp (-(2 * a)) / Real.exp (-a) := by
    rw [ratio_2D_family, ← Real.exp_sub]
    congr 1
    push_cast
    ring
  unfold LatticeMassGap
  rw [h]

theorem fixed_all_spacings_false (C : ℝ) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ, 0 < a → c ≤ C / a := by
  rintro ⟨c, hc, h⟩
  have hpos : 0 < |C| + 1 := by positivity
  have ha : 0 < (|C| + 1) / c := by positivity
  have h1 := h _ ha
  rw [div_div_eq_mul_div, le_div_iff₀ hpos] at h1
  nlinarith [le_abs_self C]

theorem fixed_bounded_spacings_iff (C a₀ : ℝ) (ha₀ : 0 < a₀) :
    (∃ c : ℝ, 0 < c ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → c ≤ C / a) ↔ 0 < C := by
  constructor
  · rintro ⟨c, hc, h⟩
    have h1 := h a₀ ha₀ le_rfl
    rw [le_div_iff₀ ha₀] at h1
    nlinarith
  · intro hC
    refine ⟨C / a₀, div_pos hC ha₀, fun a ha hle => ?_⟩
    exact div_le_div_of_nonneg_left hC.le ha hle

theorem existential_coupling_iff (m : ℝ → ℝ) :
    (∃ β : ℝ → ℝ, ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ, 0 < a → c ≤ m (β a) / a) ↔
      ¬ BddAbove (Set.range m) := by
  constructor
  · rintro ⟨β, c, hc, h⟩ ⟨M, hM⟩
    have hpos : 0 < |M| + 1 := by positivity
    have ha : 0 < (|M| + 1) / c := by positivity
    have h1 := h _ ha
    rw [le_div_iff₀ ha] at h1
    have h2 : m (β ((|M| + 1) / c)) ≤ M := hM ⟨_, rfl⟩
    have h3 : c * ((|M| + 1) / c) = |M| + 1 := by field_simp
    rw [h3] at h1
    linarith [le_abs_self M]
  · intro hnb
    rw [not_bddAbove_iff] at hnb
    have hex : ∀ a : ℝ, ∃ b : ℝ, a < m b := by
      intro a
      obtain ⟨y, ⟨b, rfl⟩, hy⟩ := hnb a
      exact ⟨b, hy⟩
    choose β hβ using hex
    refine ⟨β, 1, one_pos, fun a ha => ?_⟩
    rw [le_div_iff₀ ha, one_mul]
    exact (hβ a).le

theorem neg_log_unbounded : ¬ BddAbove (Set.range (fun b : ℝ => -Real.log b)) := by
  rw [not_bddAbove_iff]
  intro M
  refine ⟨M + 1, ⟨Real.exp (-(M + 1)), ?_⟩, by linarith⟩
  simp [Real.log_exp]

theorem existential_coupling_gamed :
    ∃ β : ℝ → ℝ, ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ, 0 < a → c ≤ -Real.log (β a) / a :=
  (existential_coupling_iff (fun b : ℝ => -Real.log b)).mpr neg_log_unbounded

theorem existential_coupling_bounded_fails :
    ¬ ∃ β : ℝ → ℝ, ∃ c : ℝ, 0 < c ∧
      ∀ a : ℝ, 0 < a → c ≤ (fun _ : ℝ => (0 : ℝ)) (β a) / a := by
  intro h
  exact ((existential_coupling_iff (fun _ : ℝ => (0 : ℝ))).mp h)
    ⟨0, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩

def HonestShape (m β : ℝ → ℝ) (a₀ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ, 0 < a → a < a₀ → c ≤ m (β a) / a

theorem honest_shape_holds :
    HonestShape (fun b => Real.exp (-b)) (fun a => Real.log a⁻¹) 1 := by
  refine ⟨1, one_pos, fun a ha _ => ?_⟩
  change 1 ≤ Real.exp (-Real.log a⁻¹) / a
  rw [Real.log_inv, neg_neg, Real.exp_log ha, div_self ha.ne']

theorem honest_shape_fails :
    ¬ HonestShape (fun b => Real.exp (-(2 * b))) (fun a => Real.log a⁻¹) 1 := by
  rintro ⟨c, hc, h⟩
  have key : ∀ a : ℝ, 0 < a → Real.exp (-(2 * Real.log a⁻¹)) / a = a := by
    intro a ha
    rw [Real.log_inv, mul_neg, neg_neg, two_mul, Real.exp_add, Real.exp_log ha]
    field_simp
  set a : ℝ := min (c / 2) (1 / 2) with ha_def
  have ha : 0 < a := lt_min (by linarith) (by norm_num)
  have ha1 : a < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hac : a ≤ c / 2 := min_le_left _ _
  have h1 := h a ha ha1
  simp only at h1
  rw [key a ha] at h1
  linarith

theorem gap_renormalised_trap (m β : ℝ → ℝ) (M a₀ : ℝ) (hM : 0 < M)
    (hren : ∀ a : ℝ, 0 < a → m (β a) = M * a) : HonestShape m β a₀ := by
  refine ⟨M, hM, fun a ha _ => ?_⟩
  rw [hren a ha, mul_div_assoc, div_self ha.ne', mul_one]

example : HonestShape id (fun a => 2 * a) 1 :=
  gap_renormalised_trap id (fun a => 2 * a) 2 1 (by norm_num) (fun _ _ => rfl)

end LatticeLimitStatementAudit

end PhysProof.Constructive

namespace PhysProof.Constructive
assert_no_sorry LatticeLimitStatementAudit.targetConclusion_iff_exists_pos
assert_no_sorry LatticeLimitStatementAudit.targetConclusion_holds
assert_no_sorry LatticeLimitStatementAudit.formulaPinned_existential_is_gameable
assert_no_sorry LatticeLimitStatementAudit.definedPair_can_fail
assert_no_sorry LatticeLimitStatementAudit.definedPair_can_hold
assert_no_sorry LatticeLimitStatementAudit.statement_ladder_summary
assert_no_sorry LatticeLimitStatementAudit.transferEv1_closed_form
assert_no_sorry LatticeLimitStatementAudit.ratio_2D_family
assert_no_sorry LatticeLimitStatementAudit.fixed_all_spacings_false
assert_no_sorry LatticeLimitStatementAudit.fixed_bounded_spacings_iff
assert_no_sorry LatticeLimitStatementAudit.existential_coupling_iff
assert_no_sorry LatticeLimitStatementAudit.neg_log_unbounded
assert_no_sorry LatticeLimitStatementAudit.existential_coupling_gamed
assert_no_sorry LatticeLimitStatementAudit.existential_coupling_bounded_fails
assert_no_sorry LatticeLimitStatementAudit.honest_shape_holds
assert_no_sorry LatticeLimitStatementAudit.honest_shape_fails
assert_no_sorry LatticeLimitStatementAudit.gap_renormalised_trap
end PhysProof.Constructive

namespace PhysProof.Constructive.LatticeLimitStatementAudit
assert_pure_kernel targetConclusion_iff_exists_pos
assert_pure_kernel targetConclusion_holds
assert_pure_kernel formulaPinned_existential_is_gameable
assert_pure_kernel definedPair_can_fail
assert_pure_kernel statement_ladder_summary
assert_pure_kernel TargetConclusion
assert_pure_kernel PinnedGap
assert_pure_kernel definedPair_can_hold
assert_pure_kernel transferEv1_closed_form
assert_pure_kernel ratio_2D_family
assert_pure_kernel fixed_all_spacings_false
assert_pure_kernel fixed_bounded_spacings_iff
assert_pure_kernel existential_coupling_iff
assert_pure_kernel neg_log_unbounded
assert_pure_kernel existential_coupling_gamed
assert_pure_kernel existential_coupling_bounded_fails
assert_pure_kernel honest_shape_holds
assert_pure_kernel honest_shape_fails
assert_pure_kernel gap_renormalised_trap
assert_pure_kernel HonestShape
end PhysProof.Constructive.LatticeLimitStatementAudit
