import PhysProof.Physics.QFT.FreeField.FreeScalarTubeApproximationError

/-! Hilbert projection for budget-feasible vacuum images — The vacuum images of tube-local operators in a nonnegative norm budget form a nonempty convex set. -/

noncomputable section
open Set
open scoped Topology

namespace PhysProof.FreeScalarTubeErrorProjection

open BoseFockSpace FreeScalarVacuumAlgebraNet FreeScalarNormControlledApproximation
open FreeScalarFiniteTubeGeometry FreeScalarTubeApproximationError

variable (m : ℝ) (hm : 0 < m)

def feasibleImages (K : ℝ) (n : ℕ) : Set (ScalarFockSpace m hm) :=
  {v | ∃ B : regionAlgebra m hm (tubeSequence n),
    ‖(B : Op m hm)‖ ≤ K ∧ (B : Op m hm) (vacuum (OneParticleSpace m hm)) = v}

theorem zero_mem_feasibleImages (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    0 ∈ feasibleImages m hm K n := by
  refine ⟨0, ?_, rfl⟩
  change ‖(0 : Op m hm)‖ ≤ K
  simpa only [norm_zero] using hK

theorem feasibleImages_nonempty (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    (feasibleImages m hm K n).Nonempty :=
  ⟨0, zero_mem_feasibleImages m hm K hK n⟩

theorem feasibleImages_convex (K : ℝ) (n : ℕ) :
    Convex ℝ (feasibleImages m hm K n) := by
  rintro x ⟨B, hB, rfl⟩ y ⟨C, hC, rfl⟩ a b ha hb hab
  refine ⟨(a : ℂ) • B + (b : ℂ) • C, ?_, ?_⟩
  · change ‖(a : ℂ) • (B : Op m hm) + (b : ℂ) • (C : Op m hm)‖ ≤ K
    calc
      _ ≤ ‖(a : ℂ) • (B : Op m hm)‖ + ‖(b : ℂ) • (C : Op m hm)‖ :=
        norm_add_le _ _
      _ = a * ‖(B : Op m hm)‖ + b * ‖(C : Op m hm)‖ := by
        simp [norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * K + b * K := add_le_add (mul_le_mul_of_nonneg_left hB ha)
        (mul_le_mul_of_nonneg_left hC hb)
      _ = K := by rw [← add_mul, hab, one_mul]
  · change (a : ℂ) • (B : Op m hm) (vacuum (OneParticleSpace m hm)) +
        (b : ℂ) • (C : Op m hm) (vacuum (OneParticleSpace m hm)) = _
    simp

theorem errorSet_eq_dist_image (D : Op m hm) (K : ℝ) (n : ℕ) :
    errorSet m hm D K n =
      (fun v => dist (D (vacuum (OneParticleSpace m hm))) v) ''
        feasibleImages m hm K n := by
  ext e
  constructor
  · rintro ⟨B, hB, rfl⟩
    refine ⟨(B : Op m hm) (vacuum (OneParticleSpace m hm)), ⟨B, hB, rfl⟩, ?_⟩
    change dist (D (vacuum (OneParticleSpace m hm)))
      ((B : Op m hm) (vacuum (OneParticleSpace m hm))) =
      ‖(B : Op m hm) (vacuum (OneParticleSpace m hm)) -
        D (vacuum (OneParticleSpace m hm))‖
    rw [dist_eq_norm, norm_sub_rev]
  · rintro ⟨v, ⟨B, hB, rfl⟩, rfl⟩
    refine ⟨B, hB, ?_⟩
    change dist (D (vacuum (OneParticleSpace m hm)))
      ((B : Op m hm) (vacuum (OneParticleSpace m hm))) =
      ‖(B : Op m hm) (vacuum (OneParticleSpace m hm)) -
        D (vacuum (OneParticleSpace m hm))‖
    rw [dist_eq_norm, norm_sub_rev]

theorem bestError_eq_infDist (D : Op m hm) (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    bestError m hm D K n = Metric.infDist (D (vacuum (OneParticleSpace m hm)))
      (feasibleImages m hm K n) := by
  rw [bestError, errorSet_eq_dist_image]
  exact (Metric.isGLB_infDist (feasibleImages_nonempty m hm K hK n)).csInf_eq
    ((feasibleImages_nonempty m hm K hK n).image _)

private theorem minimizer_unique {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : Set H} (hS : Convex ℝ S) {u v w : H}
    (hv : v ∈ S) (hw : w ∈ S)
    (hvm : ‖u - v‖ = ⨅ z : S, ‖u - z‖)
    (hwm : ‖u - w‖ = ⨅ z : S, ‖u - z‖) : w = v := by
  have h1 := (norm_eq_iInf_iff_real_inner_le_zero hS hv).mp hvm w hw
  have h2 := (norm_eq_iInf_iff_real_inner_le_zero hS hw).mp hwm v hv
  have hdiag : inner ℝ (w - v) (w - v) ≤ 0 := by
    calc
      _ = inner ℝ ((u - v) - (u - w)) (w - v) := by congr 1; abel
      _ = inner ℝ (u - v) (w - v) - inner ℝ (u - w) (w - v) :=
        inner_sub_left _ _ _
      _ = inner ℝ (u - v) (w - v) + inner ℝ (u - w) (v - w) := by
        rw [show v - w = -(w - v) by abel, inner_neg_right, sub_eq_add_neg]
      _ ≤ 0 := add_nonpos h1 h2
  exact sub_eq_zero.mp (real_inner_self_nonpos.mp hdiag)

theorem existsUnique_closest_vacuum_image (D : Op m hm) (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    ∃! v : ScalarFockSpace m hm,
      v ∈ closure (feasibleImages m hm K n) ∧
      ‖v - D (vacuum (OneParticleSpace m hm))‖ = bestError m hm D K n := by
  let : InnerProductSpace ℝ (ScalarFockSpace m hm) :=
    InnerProductSpace.rclikeToReal ℂ (ScalarFockSpace m hm)
  let S := closure (feasibleImages m hm K n)
  let u : ScalarFockSpace m hm := D (vacuum (OneParticleSpace m hm))
  have hS : Convex ℝ S := (feasibleImages_convex m hm K n).closure
  have hne : S.Nonempty := (feasibleImages_nonempty m hm K hK n).closure
  have hdist : (⨅ w : S, ‖u - w‖) = bestError m hm D K n := by
    calc
      _ = Metric.infDist u S := by rw [Metric.infDist_eq_iInf]; simp only [dist_eq_norm]
      _ = Metric.infDist u (feasibleImages m hm K n) := Metric.infDist_closure
      _ = bestError m hm D K n := (bestError_eq_infDist m hm D K hK n).symm
  obtain ⟨v, hv, hvm⟩ := exists_norm_eq_iInf_of_complete_convex hne
    isClosed_closure.isComplete hS u
  refine ⟨v, ⟨hv, ?_⟩, ?_⟩
  · change ‖v - u‖ = _
    rw [norm_sub_rev, hvm, hdist]
  · rintro w ⟨hw, hwm⟩
    apply minimizer_unique hS hv hw hvm
    rw [norm_sub_rev, hdist]
    exact hwm

theorem closest_vacuum_image_pythagorean (D : Op m hm) (K : ℝ) (hK : 0 ≤ K) (n : ℕ)
    {p v : ScalarFockSpace m hm}
    (hp_mem : p ∈ closure (feasibleImages m hm K n))
    (hv : v ∈ closure (feasibleImages m hm K n))
    (hp : ‖p - D (vacuum (OneParticleSpace m hm))‖ = bestError m hm D K n) :
    bestError m hm D K n ^ 2 + ‖v - p‖ ^ 2 ≤
      ‖v - D (vacuum (OneParticleSpace m hm))‖ ^ 2 := by
  let : InnerProductSpace ℝ (ScalarFockSpace m hm) :=
    InnerProductSpace.rclikeToReal ℂ (ScalarFockSpace m hm)
  let S := closure (feasibleImages m hm K n)
  let u : ScalarFockSpace m hm := D (vacuum (OneParticleSpace m hm))
  have hS : Convex ℝ S := (feasibleImages_convex m hm K n).closure
  have hdist : (⨅ w : S, ‖u - w‖) = bestError m hm D K n := by
    calc
      _ = Metric.infDist u S := by rw [Metric.infDist_eq_iInf]; simp only [dist_eq_norm]
      _ = Metric.infDist u (feasibleImages m hm K n) := Metric.infDist_closure
      _ = bestError m hm D K n := (bestError_eq_infDist m hm D K hK n).symm
  have hp' : ‖u - p‖ = bestError m hm D K n := by rw [norm_sub_rev]; exact hp
  have hpi : ‖u - p‖ = ⨅ w : S, ‖u - w‖ := hp'.trans hdist.symm
  have hvar := (norm_eq_iInf_iff_real_inner_le_zero hS hp_mem).mp hpi v hv
  have hsq := norm_sub_sq_real (u - p) (v - p)
  rw [show (u - p) - (v - p) = u - v by abel, hp', norm_sub_rev u v] at hsq
  change bestError m hm D K n ^ 2 + ‖v - p‖ ^ 2 ≤ ‖v - u‖ ^ 2
  linarith

theorem bestError_eq_zero_iff_vacuum_mem_closure
    (D : Op m hm) (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    bestError m hm D K n = 0 ↔
      D (vacuum (OneParticleSpace m hm)) ∈ closure (feasibleImages m hm K n) := by
  rw [bestError_eq_infDist m hm D K hK n]
  exact (Metric.mem_closure_iff_infDist_zero (feasibleImages_nonempty m hm K hK n)).symm

theorem feasibleImages_zero_budget (n : ℕ) :
    feasibleImages m hm 0 n = {0} := by
  ext v
  constructor
  · rintro ⟨B, hB, hBv⟩
    have hz : (B : Op m hm) = 0 := norm_le_zero_iff.mp hB
    rw [hz] at hBv
    change (0 : ScalarFockSpace m hm) = v at hBv
    exact mem_singleton_iff.mpr hBv.symm
  · intro hv
    have hv0 : v = 0 := mem_singleton_iff.mp hv
    rw [hv0]
    exact zero_mem_feasibleImages m hm 0 (le_refl 0) n

theorem zero_budget_closest_iff (D : Op m hm) (n : ℕ) (v : ScalarFockSpace m hm) :
    (v ∈ closure (feasibleImages m hm 0 n) ∧
      ‖v - D (vacuum (OneParticleSpace m hm))‖ = bestError m hm D 0 n) ↔ v = 0 := by
  rw [feasibleImages_zero_budget, closure_singleton, mem_singleton_iff]
  constructor
  · exact And.left
  · intro hv
    refine ⟨hv, ?_⟩
    rw [hv, zero_sub, norm_neg, bestError_zero_budget]

theorem zero_target_closest_iff (K : ℝ) (hK : 0 ≤ K) (n : ℕ)
    (v : ScalarFockSpace m hm) :
    (v ∈ closure (feasibleImages m hm K n) ∧
      ‖v - (0 : Op m hm) (vacuum (OneParticleSpace m hm))‖ =
        bestError m hm 0 K n) ↔ v = 0 := by
  rw [bestError_zero_target m hm K hK n]
  change (v ∈ closure (feasibleImages m hm K n) ∧ ‖v - 0‖ = 0) ↔ v = 0
  simp only [sub_zero, norm_eq_zero]
  exact ⟨And.right, fun hv => ⟨hv ▸ subset_closure
    (zero_mem_feasibleImages m hm K hK n), hv⟩⟩

theorem vacuum_mem_feasibleImages_one (n : ℕ) :
    vacuum (OneParticleSpace m hm) ∈ feasibleImages m hm 1 n := by
  refine ⟨1, ?_, rfl⟩
  change ‖(1 : Op m hm)‖ ≤ 1
  exact le_of_eq (empty_region_identity_control m hm).2

theorem identity_closest_iff (n : ℕ) (v : ScalarFockSpace m hm) :
    (v ∈ closure (feasibleImages m hm 1 n) ∧
      ‖v - (1 : Op m hm) (vacuum (OneParticleSpace m hm))‖ =
        bestError m hm 1 1 n) ↔ v = vacuum (OneParticleSpace m hm) := by
  have he : bestError m hm 1 1 n = 0 := by
    rw [bestError_eq_infDist m hm 1 1 zero_le_one n]
    exact Metric.infDist_zero_of_mem (vacuum_mem_feasibleImages_one m hm n)
  rw [he]
  let Ω : ScalarFockSpace m hm := vacuum (OneParticleSpace m hm)
  change (v ∈ closure (feasibleImages m hm 1 n) ∧ ‖v - Ω‖ = 0) ↔ v = Ω
  simp only [norm_eq_zero, sub_eq_zero]
  exact ⟨And.right, fun hv => ⟨hv ▸ subset_closure
    (vacuum_mem_feasibleImages_one m hm n), hv⟩⟩

example (n : ℕ) : feasibleImages 1 (by norm_num) 0 n = {0} :=
  feasibleImages_zero_budget 1 (by norm_num) n

example (n : ℕ) : 0 ∈ feasibleImages m hm 3 n :=
  zero_mem_feasibleImages m hm 3 (by norm_num) n

example (n : ℕ) : ∃! v : ScalarFockSpace m hm,
    v ∈ closure (feasibleImages m hm 1 n) ∧
      ‖v - (1 : Op m hm) (vacuum (OneParticleSpace m hm))‖ = bestError m hm 1 1 n :=
  existsUnique_closest_vacuum_image m hm 1 1 zero_le_one n

example (D : Op m hm) (K : ℝ) (hK : 0 ≤ K) (n : ℕ)
    (B : regionAlgebra m hm (tubeSequence n)) (hB : ‖(B : Op m hm)‖ ≤ K)
    (p : ScalarFockSpace m hm) (hp_mem : p ∈ closure (feasibleImages m hm K n))
    (hp : ‖p - D (vacuum (OneParticleSpace m hm))‖ = bestError m hm D K n) :
    bestError m hm D K n ^ 2 +
        ‖(B : Op m hm) (vacuum (OneParticleSpace m hm)) - p‖ ^ 2 ≤
      ‖(B : Op m hm) (vacuum (OneParticleSpace m hm)) -
        D (vacuum (OneParticleSpace m hm))‖ ^ 2 :=
  closest_vacuum_image_pythagorean m hm D K hK n hp_mem
    (subset_closure ⟨B, hB, rfl⟩) hp

assert_pure_kernel feasibleImages
assert_pure_kernel zero_mem_feasibleImages
assert_pure_kernel feasibleImages_nonempty
assert_pure_kernel feasibleImages_convex
assert_pure_kernel errorSet_eq_dist_image
assert_pure_kernel bestError_eq_infDist
assert_pure_kernel existsUnique_closest_vacuum_image
assert_pure_kernel closest_vacuum_image_pythagorean
assert_pure_kernel bestError_eq_zero_iff_vacuum_mem_closure
assert_pure_kernel feasibleImages_zero_budget
assert_pure_kernel zero_budget_closest_iff
assert_pure_kernel zero_target_closest_iff
assert_pure_kernel vacuum_mem_feasibleImages_one
assert_pure_kernel identity_closest_iff

end PhysProof.FreeScalarTubeErrorProjection
