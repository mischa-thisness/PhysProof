import PhysProof.Algebra.LieGroup.EuclideanSpinCompact
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Separation.Connected

/-! Paths in actual Euclidean Spin groups — When `2 ≤ n`, the genuine Euclidean unit sphere is path connected. -/

noncomputable section

namespace PhysProof.EuclideanSpin

open CliffordAlgebra SpecialOrthogonalReflections
open WithLp (ofLp toLp)

theorem unitVector_pathConnected {n : ℕ} (hn : 2 ≤ n) :
    PathConnectedSpace (UnitVector n) := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  apply isPathConnected_sphere ?_ (0 : Vec n) (by norm_num)
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast (by omega : 1 < n)

def unitVectorPair {n : ℕ} (u v : UnitVector n) : Spin n :=
  pair (ofLp u.val) (ofLp v.val) (unitVector_quadraticForm u) (unitVector_quadraticForm v)

theorem continuous_unitVectorPair {n : ℕ} (u : UnitVector n) :
    Continuous (unitVectorPair u) := by
  have hi : Continuous (fun v : UnitVector n => ι (quadraticForm n) (ofLp v.val)) :=
    (IsModuleTopology.continuous_of_linearMap (ι (quadraticForm n))).comp
      ((PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).comp continuous_subtype_val)
  exact (continuous_const.mul hi).subtype_mk _

theorem unitVectorPair_self {n : ℕ} (u : UnitVector n) : unitVectorPair u u = 1 := by
  apply Subtype.ext
  change ι (quadraticForm n) (ofLp u.val) * ι (quadraticForm n) (ofLp u.val) = 1
  rw [ι_sq_scalar, unitVector_quadraticForm, map_one]

theorem joined_one_pair {n : ℕ} (hn : 2 ≤ n) (v w : Fin n → ℝ)
    (hv : quadraticForm n v = 1) (hw : quadraticForm n w = 1) :
    Joined (1 : Spin n) (pair v w hv hw) := by
  let u : UnitVector n := ⟨toLp 2 v, by
    simpa only [Metric.mem_sphere, dist_zero_right] using unit_vector_euclidean_norm v hv⟩
  let z : UnitVector n := ⟨toLp 2 w, by
    simpa only [Metric.mem_sphere, dist_zero_right] using unit_vector_euclidean_norm w hw⟩
  letI := unitVector_pathConnected hn
  have hp : Joined (unitVectorPair u u) (unitVectorPair u z) :=
    ⟨(PathConnectedSpace.somePath u z).map (continuous_unitVectorPair u)⟩
  rw [unitVectorPair_self] at hp
  exact hp

theorem joined_one_even_unit_word {n : ℕ} (hn : 2 ≤ n) (l : List (Fin n → ℝ))
    (hl : ∀ v ∈ l, quadraticForm n v = 1) (he : Even l.length) :
    Joined (1 : Spin n) ⟨vectorWord l, vectorWord_mem_spin l hl he⟩ := by
  induction l using List.twoStepInduction with
  | nil => exact Joined.refl 1
  | singleton v =>
    obtain ⟨k, hk⟩ := he
    simp only [List.length_singleton] at hk
    omega
  | cons_cons v w l ih _ =>
    have hv := hl v (by simp)
    have hw := hl w (by simp)
    have ht : ∀ z ∈ l, quadraticForm n z = 1 := fun z hz => hl z (by simp [hz])
    have he' : Even l.length := by
      obtain ⟨k, hk⟩ := he
      refine ⟨k - 1, ?_⟩
      simp only [List.length_cons] at hk
      omega
    let g : Spin n := ⟨vectorWord l, vectorWord_mem_spin l ht he'⟩
    have hg : (⟨vectorWord (v :: w :: l), vectorWord_mem_spin _ hl he⟩ : Spin n) =
        pair v w hv hw * g := by
      apply Subtype.ext
      change ι (quadraticForm n) v * (ι (quadraticForm n) w * vectorWord l) =
        (ι (quadraticForm n) v * ι (quadraticForm n) w) * vectorWord l
      exact (mul_assoc _ _ _).symm
    rw [hg]
    simpa only [one_mul] using (joined_one_pair hn v w hv hw).mul (ih ht he')

theorem spin_joined_one {n : ℕ} (hn : 2 ≤ n) (g : Spin n) : Joined (1 : Spin n) g := by
  obtain ⟨l, hl, he, hg⟩ := spin_even_unit_word g
  have h : g = ⟨vectorWord l, vectorWord_mem_spin l hl he⟩ := Subtype.ext hg
  rw [h]
  exact joined_one_even_unit_word hn l hl he

theorem spin_pathConnected_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    PathConnectedSpace (Spin n) where
  nonempty := ⟨1⟩
  joined g h := (spin_joined_one hn g).symm.trans (spin_joined_one hn h)

theorem spin_connected_of_two_le {n : ℕ} (hn : 2 ≤ n) : ConnectedSpace (Spin n) := by
  letI := spin_pathConnected_of_two_le hn
  infer_instance

instance spinZeroPathConnectedSpace : PathConnectedSpace (Spin 0) where
  nonempty := ⟨1⟩
  joined g h := by
    rw [spin_zero_eq_one g, spin_zero_eq_one h]

theorem spin_one_not_joined_signs : ¬ Joined (1 : Spin 1) (minusOne 0) := by
  intro h
  let p := h.somePath
  have hn : (Set.range p).Nontrivial :=
    ⟨1, p.source_mem_range, minusOne 0, p.target_mem_range, (minusOne_ne_one 0).symm⟩
  have hi : (Set.range p).Infinite :=
    (isPreconnected_range p.continuous).infinite_of_nontrivial hn
  have hf : (Set.range p).Finite :=
    ((Set.finite_singleton (minusOne (0 : Fin 1))).insert 1).subset (by
      intro g _
      rcases spin_one_two_elements.1 g with rfl | rfl <;> simp)
  exact hi hf

theorem spin_one_not_pathConnected : ¬ PathConnectedSpace (Spin 1) := by
  intro h
  exact spin_one_not_joined_signs (h.joined 1 (minusOne 0))

theorem spin_two_sign_path_control :
    Joined (1 : Spin 2) (minusOne 0) ∧ minusOne (0 : Fin 2) ≠ 1 :=
  ⟨spin_joined_one (by decide) _, minusOne_ne_one 0⟩

theorem spin_two_halfTurn_path_control :
    ∃ g : Spin 2, Joined (1 : Spin 2) g ∧ toSpecialOrthogonal 2 g ≠ 1 ∧
      (toSpecialOrthogonal 2 g).val.mulVec (axis 0) = -axis 0 := by
  obtain ⟨g, hg, hm⟩ := halfTurn_specialOrthogonal_control
  exact ⟨g, spin_joined_one (by decide) g, hg, hm⟩

instance spin10PathConnectedSpace : PathConnectedSpace (Spin 10) :=
  spin_pathConnected_of_two_le (by decide)

example : PathConnectedSpace (Spin 0) := inferInstance
example : PathConnectedSpace (Spin 10) := inferInstance
example : ConnectedSpace (Spin 10) := inferInstance
example : CompactSpace (Spin 10) := inferInstance

assert_pure_kernel unitVector_pathConnected
assert_pure_kernel continuous_unitVectorPair
assert_pure_kernel unitVectorPair_self
assert_pure_kernel joined_one_pair
assert_pure_kernel joined_one_even_unit_word
assert_pure_kernel spin_joined_one
assert_pure_kernel spin_pathConnected_of_two_le
assert_pure_kernel spin_connected_of_two_le
assert_pure_kernel spinZeroPathConnectedSpace
assert_pure_kernel spin_one_not_joined_signs
assert_pure_kernel spin_one_not_pathConnected
assert_pure_kernel spin_two_sign_path_control
assert_pure_kernel spin_two_halfTurn_path_control
assert_pure_kernel spin10PathConnectedSpace

end PhysProof.EuclideanSpin
