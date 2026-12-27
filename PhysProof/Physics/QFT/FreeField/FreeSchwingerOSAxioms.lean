import PhysProof.Physics.QFT.Axioms.SchwingerFamilyOneField
import PhysProof.Physics.QFT.FreeField.FreeSchwingerReflection
import PhysProof.Util.AssertPureKernel

/-! Free Schwinger OS Axioms — The free massive scalar field meets every hypothesis of the reconstruction theorem: the OS axioms with linear growth, exponential clustering with rate its mass, and a nonzero connected two-point function. -/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology

namespace PhysProof.FreeSchwinger
open OSSchwartz WickPairing MassiveGreen

variable {m : ℝ}

theorem hierarchy_osAxioms (hm : 0 < m) : OSAxioms (hierarchy m hm) where
  normalized := hierarchy_normalized hm
  linear_growth := ⟨5, Real.exp (32 * (growthConstant m).toReal), 2,
    fun n f _ => hierarchy_growth hm n f⟩
  translation_invariant := fun _ a f _ => hierarchy_translate hm a f
  rotation_invariant := fun _ R _ _ _ _ hg => hierarchy_rotate hm R hg
  reflection_invariant := fun _ f _ => hierarchy_reflect hm f
  permutation_invariant := fun _ σ f _ => hierarchy_permute hm σ f
  reflection_positive := fun N f h hf hh => hierarchy_reflection_positive hm N f h hf hh
  cluster := fun _ _ f g a h hf hg ha0 ha hh => hierarchy_cluster hm f g a h hf hg ha0 ha hh

section connected

def bumpCenter : Configuration 1 := assemble fun _ => timeSpacetime 1

def bump : ContDiffBump bumpCenter := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

def bumpTest : Test 1 := bump.hasCompactSupport.toSchwartzMap bump.contDiff

theorem bumpTest_nonneg (x : Configuration 1) : 0 ≤ bumpTest x := bump.nonneg

theorem bumpTest_hasCompactSupport : HasCompactSupport bumpTest := bump.hasCompactSupport

theorem time_pos_of_mem_tsupport {x : Configuration 1} (hx : x ∈ tsupport bumpTest) :
    0 < time (point x 0) := by
  have h1 : x ∈ Metric.closedBall bumpCenter (1 / 2) := by
    have h : tsupport (bump : Configuration 1 → ℝ) = Metric.closedBall bumpCenter (1 / 2) :=
      bump.tsupport_eq
    rw [← h]
    exact hx
  have h2 : ‖x - bumpCenter‖ ≤ 1 / 2 := by
    rw [← dist_eq_norm]
    exact h1
  have h3 : point (x - bumpCenter) 0 = point x 0 - point bumpCenter 0 := by
    apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective
    funext μ
    rw [point_coord]
    show WithLp.equiv 2 (Fin (4 * 1) → ℝ) x _ - WithLp.equiv 2 (Fin (4 * 1) → ℝ) bumpCenter _ =
      WithLp.equiv 2 (Fin 4 → ℝ) (point x 0) μ - WithLp.equiv 2 (Fin 4 → ℝ) (point bumpCenter 0) μ
    rw [point_coord, point_coord]
  have h4 : time (point bumpCenter 0) = 1 := by
    rw [bumpCenter, point_assemble]
    exact (timeSpacetime_coord 1 0).trans (if_pos rfl)
  have h5 := ((abs_time_le _).trans (norm_point_le (x - bumpCenter) 0)).trans h2
  rw [h3, time_sub, h4] at h5
  linarith [(abs_le.mp h5).1]

theorem bumpTest_positiveTimeOrdered : PositiveTimeOrdered bumpTest :=
  positiveTimeOrdered_of_tsupport fun _ hx => time_pos_of_mem_tsupport hx

theorem hierarchy_one (hm : 0 < m) (f : Test 1) : hierarchy m hm 1 f = 0 := by
  have h : ∀ x : Configuration 1, density m 1 x = 0 := fun x => by
    rw [density, wick_eq_sum (pointKernel_comm _) (mem_univ (0 : Fin 1)),
      show (univ : Finset (Fin 1)).erase 0 = ∅ from rfl, sum_empty]
  rw [hierarchy_apply]
  simp only [h, zero_mul, integral_zero]

theorem crossAt_one (d : Spacetime) (x y : Configuration 1) :
    crossAt m d 1 x y = joinKernel m d x y 0 0 := by
  rw [crossAt, cross_succ, show (univ : Finset (Fin 1)) = {0} from rfl, sum_singleton,
    sum_singleton, cross_zero, erase_singleton, wick_empty, wick_empty, one_mul, mul_one]

theorem joined_one_pos : 0 < joined m 0 bumpTest bumpTest 1 := by
  have hf := bumpTest_positiveTimeOrdered
  have hnn : ∀ p : Configuration 1 × Configuration 1,
      0 ≤ crossAt m 0 1 p.1 p.2 * testPair bumpTest bumpTest p := fun p => by
    rw [crossAt_one]
    exact mul_nonneg (joinKernel_nonneg _ _ _ _ _)
      (mul_nonneg (bumpTest_nonneg _) (bumpTest_nonneg _))
  have hI := integrable_joined (m := m) (d := 0) (le_of_eq rfl) hf hf 1
  refine (integral_pos_iff_support_of_nonneg hnn hI).mpr ?_
  let U : Set (Configuration 1 × Configuration 1) := {p | testPair bumpTest bumpTest p ≠ 0}
  have hcont : Continuous (testPair bumpTest bumpTest) :=
    (bumpTest.continuous.comp continuous_fst).mul (bumpTest.continuous.comp continuous_snd)
  have hU : IsOpen U := isOpen_ne_fun hcont continuous_const
  have hc : bumpTest bumpCenter ≠ 0 := by
    have h : bumpTest bumpCenter = 1 :=
      bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)
    rw [h]
    exact one_ne_zero
  have hne : U.Nonempty := ⟨(bumpCenter, bumpCenter), mul_ne_zero hc hc⟩
  refine lt_of_lt_of_le (hU.measure_pos volume hne) (measure_mono fun p hp => ?_)
  refine mul_ne_zero (ne_of_gt ?_) hp
  have hx : 0 < time (point p.1 0) := hf.time_pos (left_ne_zero_of_mul hp) 0
  have hy : 0 < time (point p.2 0) := hf.time_pos (right_ne_zero_of_mul hp) 0
  rw [crossAt_one, joinKernel, add_zero, propagator_reflect_eq]
  exact green_pos (by positivity)

theorem hierarchy_hasConnectedTwoPoint (hm : 0 < m) :
    HasConnectedTwoPoint (hierarchy m hm) := by
  have hf := bumpTest_positiveTimeOrdered
  obtain ⟨h, hh⟩ := exists_reflectedProduct bumpTest bumpTest
  refine ⟨bumpTest, h, bumpTest_hasCompactSupport, fun x hx => time_pos_of_mem_tsupport hx,
    hh, ?_⟩
  have h0 := hierarchy_sub_eq hm (d := 0) (le_of_eq rfl) hf hf
    (by rw [blockTranslate_zero]; exact hh)
  rw [sum_range_one] at h0
  have hpos := joined_one_pos (m := m)
  intro heq
  rw [heq, sub_self] at h0
  simp at h0
  exact hpos.ne h0

end connected

theorem freeField_meets_reconstruction_hypotheses (m : ℝ) (hm : 0 < m) :
    OSAxioms (hierarchy m hm) ∧ HasExponentialClustering (hierarchy m hm) m ∧
      HasConnectedTwoPoint (hierarchy m hm) :=
  ⟨hierarchy_osAxioms hm, hierarchy_hasExponentialClustering hm,
    hierarchy_hasConnectedTwoPoint hm⟩

theorem freeField_family_meets_reconstruction_hypotheses (m : ℝ) (hm : 0 < m) :
    FamilyOSAxioms scalarType (hierarchy m hm).toFamily ∧
      FamilyExponentialClustering (hierarchy m hm).toFamily m ∧
        ∃ i, ConnectedTwoPointAt (hierarchy m hm).toFamily i :=
  have h := hierarchy_osAxioms hm
  ⟨familyOSAxioms_toFamily h,
    hasExponentialClustering_toFamily h (hierarchy_hasExponentialClustering hm),
    (), connectedTwoPointAt_toFamily h (hierarchy_hasConnectedTwoPoint hm)⟩

theorem exists_hierarchy_with_reconstruction_hypotheses :
    ∃ (S : Hierarchy) (Δ : ℝ), 0 < Δ ∧ OSAxioms S ∧ HasExponentialClustering S Δ ∧
      HasConnectedTwoPoint S :=
  ⟨hierarchy 1 one_pos, 1, one_pos, freeField_meets_reconstruction_hypotheses 1 one_pos⟩

assert_pure_kernel hierarchy_apply
assert_pure_kernel green_eq_momentum
assert_pure_kernel hierarchy_osAxioms
assert_pure_kernel hierarchy_hasExponentialClustering
assert_pure_kernel hierarchy_hasConnectedTwoPoint
assert_pure_kernel freeField_meets_reconstruction_hypotheses
assert_pure_kernel freeField_family_meets_reconstruction_hypotheses
assert_pure_kernel exists_hierarchy_with_reconstruction_hypotheses

end PhysProof.FreeSchwinger
