import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Util.AssertNoSorry
import PhysProof.Linter
import PhysProof.Util.AssertPureKernel

/-! Bent Slices of a Region — Bending a region in time, slower than light and with its edge held fixed, changes neither which events are spacelike to it nor which straight slower-than-light paths cross it. Flat spacetime only. -/

open Set

namespace PhysProof.Gravity.BentSlices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def SlowerThanLight (v : ℝ) (τ : E → ℝ) : Prop := ∀ x y, |τ x - τ y| ≤ v * ‖x - y‖

omit [NormedSpace ℝ E] in
theorem SlowerThanLight.continuous {v : ℝ} {τ : E → ℝ} (h : SlowerThanLight v τ) :
    Continuous τ := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal v) fun x y => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  exact (h x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal v) (norm_nonneg _))

theorem exists_edge_point {X : Set E} {x p : E} (hx : x ∈ X) (hp : p ∉ X) :
    ∃ z ∈ frontier X, ‖p - z‖ + ‖z - x‖ = ‖p - x‖ := by
  obtain ⟨z, hz, hzX⟩ : (segment ℝ p x ∩ frontier X).Nonempty := by
    by_contra hne
    have hcov : segment ℝ p x ⊆ interior X ∪ (closure X)ᶜ := fun z hz => by
      by_contra hz'
      rw [mem_union, not_or, mem_compl_iff, not_not] at hz'
      exact hne ⟨z, hz, hz'.2, hz'.1⟩
    obtain ⟨w, -, hw1, hw2⟩ := (convex_segment (𝕜 := ℝ) p x).isPreconnected _ _
      isOpen_interior isClosed_closure.isOpen_compl hcov
      ⟨x, right_mem_segment ℝ p x, (hcov (right_mem_segment ℝ p x)).resolve_right
        fun h => h (subset_closure hx)⟩
      ⟨p, left_mem_segment ℝ p x, (hcov (left_mem_segment ℝ p x)).resolve_left
        fun h => hp (interior_subset h)⟩
    exact hw2 (interior_subset_closure hw1)
  refine ⟨z, hzX, ?_⟩
  simpa [dist_eq_norm] using dist_add_dist_of_mem_segment hz

theorem spacelike_to_bent_iff {X : Set E} {τ : E → ℝ} {v : ℝ} (hv : v < 1)
    (hτ : SlowerThanLight v τ) (hedge : ∀ z ∈ frontier X, τ z = 0) (t : ℝ) (p : E) :
    (∀ x ∈ X, |t - τ x| < ‖p - x‖) ↔ ∀ x ∈ X, |t| < ‖p - x‖ := by
  have hstrict : ∀ z x : E, z ≠ x → |τ z - τ x| < ‖z - x‖ := fun z x hzx =>
    (hτ z x).trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hzx)) hv)
  constructor
  · intro h x hx
    have hp : p ∉ X := fun hp => by simpa using (abs_nonneg _).trans_lt (h p hp)
    obtain ⟨z, hz, hsum⟩ := exists_edge_point hx hp
    have hclosed : IsClosed {q : E | |t - τ q| ≤ ‖p - q‖} :=
      isClosed_le (continuous_const.sub hτ.continuous).abs (continuous_const.sub continuous_id).norm
    have hzt : |t - τ z| ≤ ‖p - z‖ :=
      closure_minimal (fun q hq => (h q hq).le) hclosed (frontier_subset_closure hz)
    rw [hedge z hz, sub_zero] at hzt
    rcases eq_or_ne z x with rfl | hzx
    · simpa [hedge z hz] using h z hx
    · have := norm_pos_iff.mpr (sub_ne_zero.mpr hzx)
      linarith
  · intro h x hx
    have hp : p ∉ X := fun hp => by simpa using (abs_nonneg _).trans_lt (h p hp)
    obtain ⟨z, hz, hsum⟩ := exists_edge_point hx hp
    have hclosed : IsClosed {q : E | |t| ≤ ‖p - q‖} :=
      isClosed_le continuous_const (continuous_const.sub continuous_id).norm
    have hzt : |t| ≤ ‖p - z‖ :=
      closure_minimal (fun q hq => (h q hq).le) hclosed (frontier_subset_closure hz)
    rcases eq_or_ne z x with rfl | hzx
    · simpa [hedge z hz] using h z hx
    · have h1 := hstrict z x hzx
      rw [hedge z hz] at h1
      have h2 : |t - τ x| ≤ |t| + |0 - τ x| := by
        simpa using abs_sub_le t 0 (τ x)
      linarith

theorem SlowerThanLight.indicator {X : Set E} {τ : E → ℝ} {v : ℝ} (hτ : SlowerThanLight v τ)
    (hedge : ∀ z ∈ frontier X, τ z = 0) : SlowerThanLight v (X.indicator τ) := by
  have key : ∀ x ∈ X, ∀ p ∉ X, |τ x| ≤ v * ‖x - p‖ := fun x hx p hp => by
    obtain ⟨z, hz, hsum⟩ := exists_edge_point hx hp
    have h1 := hτ x z
    have hv : 0 ≤ v := by
      refine nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hτ x p)) (norm_pos_iff.mpr ?_)
      exact sub_ne_zero.mpr fun h => hp (h ▸ hx)
    rw [hedge z hz, sub_zero, norm_sub_rev] at h1
    rw [norm_sub_rev x p, ← hsum]
    nlinarith [mul_nonneg hv (norm_nonneg (p - z))]
  intro x y
  by_cases hx : x ∈ X <;> by_cases hy : y ∈ X
  · simpa [hx, hy] using hτ x y
  · simpa [hx, hy] using key x hx y hy
  · simpa [hx, hy, norm_sub_rev] using key y hy x hx
  · simpa [hx, hy] using (abs_nonneg _).trans (hτ x y)

theorem crosses_bent_of_crosses_flat {X : Set E} {τ : E → ℝ} {v : ℝ} (hv : v < 1)
    (hτ : SlowerThanLight v τ) (hedge : ∀ z ∈ frontier X, τ z = 0) {q u : E} (hu : ‖u‖ < 1)
    (h : q ∈ X) : ∃ s, q + s • u ∈ X ∧ τ (q + s • u) = s := by
  set σ := X.indicator τ with hσ
  have hσl := hτ.indicator hedge
  set g : ℝ → ℝ := fun s => s - σ (q + s • u) with hg
  have hgc : Continuous g := continuous_id.sub
    (hσl.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
  have hbound : ∀ s, |σ (q + s • u) - σ q| ≤ |s| * ‖u‖ := fun s => by
    have h1 := hσl (q + s • u) q
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h1
    have h2 : 0 ≤ |s| * ‖u‖ := by positivity
    nlinarith
  set R := |σ q| / (1 - ‖u‖) with hR
  have h1u : 0 < 1 - ‖u‖ := by linarith
  have hR0 : 0 ≤ R := by positivity
  have hRu : R * (1 - ‖u‖) = |σ q| := div_mul_cancel₀ _ h1u.ne'
  have hlo : g (-R) ≤ 0 := by
    have h1 := abs_le.mp (hbound (-R))
    have h2 := abs_le.mp (le_refl |σ q|)
    rw [abs_neg, abs_of_nonneg hR0] at h1
    simp only [hg]
    linarith [h1.1, h2.1]
  have hhi : 0 ≤ g R := by
    have h1 := abs_le.mp (hbound R)
    have h2 := abs_le.mp (le_refl |σ q|)
    rw [abs_of_nonneg hR0] at h1
    simp only [hg]
    linarith [h1.2, h2.2]
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hgc.continuousOn ⟨hlo, hhi⟩
  have hs' : σ (q + s • u) = s := by simp only [hg] at hs; linarith
  by_cases hX : q + s • u ∈ X
  · exact ⟨s, hX, by rwa [hσ, indicator_of_mem hX] at hs'⟩
  · rw [hσ, indicator_of_notMem hX] at hs'
    exact absurd (by simpa [← hs'] using h) hX

theorem crosses_flat_of_crosses_bent {X : Set E} {τ : E → ℝ} {v : ℝ} (hv : v < 1)
    (hτ : SlowerThanLight v τ) (hedge : ∀ z ∈ frontier X, τ z = 0) {q u : E} (hu : ‖u‖ < 1)
    {s : ℝ} (h : q + s • u ∈ X) (hs : τ (q + s • u) = s) : q ∈ X := by
  by_contra hq
  obtain ⟨z, hz, hsum⟩ := exists_edge_point h hq
  have h1 := hτ z (q + s • u)
  rw [hedge z hz, hs, zero_sub, abs_neg] at h1
  have h2 : ‖q - (q + s • u)‖ = |s| * ‖u‖ := by
    rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]
  rw [h2] at hsum
  have h3 := norm_nonneg (q - z)
  have h4 := norm_nonneg (z - (q + s • u))
  rcases eq_or_ne s 0 with rfl | hs0
  · exact hq (by simpa using h)
  · have h5 : 0 < |s| := abs_pos.mpr hs0
    nlinarith [mul_lt_of_lt_one_right h5 hu, mul_le_of_le_one_left h4 hv.le]

assert_no_sorry spacelike_to_bent_iff
assert_pure_kernel spacelike_to_bent_iff
assert_pure_kernel crosses_bent_of_crosses_flat
assert_pure_kernel crosses_flat_of_crosses_bent

end PhysProof.Gravity.BentSlices
