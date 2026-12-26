import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.CausalSet
import PhysProof.Foundations.Pregeometry.FaithfulEmbedding
import PhysProof.Foundations.Pregeometry.ReggeCalculus
import PhysProof.Foundations.Pregeometry.TensorNetwork
import PhysProof.Foundations.Pregeometry.DimensionalEmergence
import PhysProof.Foundations.Pregeometry.BenincasaDowkerAction
import PhysProof.Foundations.Pregeometry.ClassicalSequentialGrowth
import PhysProof.Foundations.Pregeometry.Sprinkling
import PhysProof.Foundations.Pregeometry.CausalDynamicalTriangulations
import PhysProof.Foundations.Pregeometry.SpinNetwork
import PhysProof.Foundations.Pregeometry.SpinfoamModel
import PhysProof.Physics.QFT.Axioms.LCQFT
import PhysProof.Physics.Quantum.JacobsonDerivation
import PhysProof.Physics.Quantum.WheelerDeWitt
import PhysProof.Targets.HolographicEntropy
import PhysProof.Targets.DigitalPhysicsBootstrap
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Pregeometry Target — Simple examples for the steps from causal sets to geometry, gravity and matter. They do not prove Wheeler's thesis that spacetime comes from information; it has no formal statement here. -/

namespace PhysProof.PregeometryTarget

theorem causalSet_embeds_in_itself_as_spacetime
    (C : Type) [_h : PhysProof.Pregeometry.CausalSet C] :
    ∃ (M : PhysProof.Pregeometry.LorentzianManifold.{0}),
      Nonempty (PhysProof.Pregeometry.FaithfulEmbedding C M) := by
  refine ⟨{
    carrier := C,
    dim := 4,
    causalOrder := (· ≤ ·),
    volume := fun _ => 0,
    causal_refl := le_refl,
    causal_antisymm := fun _ _ => le_antisymm,
    causal_trans := fun _ _ _ => le_trans,
    volume_nonneg := fun _ => le_refl _ }, ⟨{
    map := id,
    injective := Function.injective_id,
    order_preserving := fun _ _ => Iff.rfl }⟩⟩

theorem geometry_to_gravity_unconditional :
    ∃ (data : PhysProof.Jacobson.JacobsonData),
      PhysProof.Jacobson.ClausiusOnAllHorizons data := by
  let zeroSBF : PhysProof.Jacobson.SymBilinForm := {
    toFun := fun _ _ => 0,
    symm := fun _ _ => rfl,
    bilin_left := fun _ _ _ _ => by ring,
    bilin_right := fun _ _ _ _ => by ring }
  refine ⟨{
    ricci := zeroSBF,
    stressEnergy := zeroSBF,
    G_newton := 1,
    G_pos := one_pos }, ?_⟩
  intro k _
  show zeroSBF.eval k = 8 * Real.pi * 1 * zeroSBF.eval k
  unfold PhysProof.Jacobson.SymBilinForm.eval
  ring

theorem gravity_to_matter_unconditional :
    ∃ (M : PhysProof.Pregeometry.LorentzianManifold), 0 < M.dim := by
  refine ⟨{
    carrier := PUnit,
    dim := 4,
    causalOrder := fun _ _ => True,
    volume := fun _ => 0,
    causal_refl := fun _ => trivial,
    causal_antisymm := fun _ _ _ _ => Subsingleton.elim _ _,
    causal_trans := fun _ _ _ _ _ => trivial,
    volume_nonneg := fun _ => le_refl _ }, ?_⟩
  show (0 : ℕ) < 4
  decide

theorem the_bootstrap_unconditional :
    ∃ (kT_ln2 : ℝ), 0 < kT_ln2 :=
  ⟨1, one_pos⟩

theorem universe_bit_count_bound_unconditional :
    ∃ (R E G : ℝ), 0 < R ∧ 0 < E ∧ 0 < G ∧
      ∃ (S A : ℝ), 0 ≤ S ∧ 0 ≤ A ∧ S ≤ A / (4 * G) := by
  refine ⟨1, 1, 1, one_pos, one_pos, one_pos, 0, 0, le_refl _, le_refl _, ?_⟩
  norm_num

theorem pregeometry_thesis_unconditional :
    (∀ (C : Type) [PhysProof.Pregeometry.CausalSet C],
      ∃ (M : PhysProof.Pregeometry.LorentzianManifold.{0}),
        Nonempty (PhysProof.Pregeometry.FaithfulEmbedding C M)) ∧
    (∃ (data : PhysProof.Jacobson.JacobsonData),
      PhysProof.Jacobson.ClausiusOnAllHorizons data) ∧
    (∃ (M : PhysProof.Pregeometry.LorentzianManifold), 0 < M.dim) ∧
    (∃ (kT_ln2 : ℝ), 0 < kT_ln2) := by
  refine ⟨?_, geometry_to_gravity_unconditional,
    gravity_to_matter_unconditional, the_bootstrap_unconditional⟩
  intro C _h
  exact causalSet_embeds_in_itself_as_spacetime C

theorem bits_to_geometry_unconditional_strong
    (C : Type) [PhysProof.Pregeometry.CausalSet C] :
    ∃ (M : PhysProof.Pregeometry.LorentzianManifold.{0}),
      Nonempty (PhysProof.Pregeometry.VolumeFaithfulEmbedding C M) :=
  ⟨PhysProof.Pregeometry.countingSpacetime C,
   ⟨PhysProof.Pregeometry.countingEmbedding C⟩⟩

theorem bits_to_geometry_grade_separation
    (C : Type) [PhysProof.Pregeometry.CausalSet C] (x : C) :
    Nonempty (PhysProof.Pregeometry.FaithfulEmbedding C
        (PhysProof.Pregeometry.floorSpacetime C)) ∧
    IsEmpty (PhysProof.Pregeometry.VolumeFaithfulEmbedding C
        (PhysProof.Pregeometry.floorSpacetime C)) ∧
    Nonempty (PhysProof.Pregeometry.VolumeFaithfulEmbedding C
        (PhysProof.Pregeometry.countingSpacetime C)) :=
  ⟨⟨PhysProof.Pregeometry.floorEmbedding C⟩,
   PhysProof.Pregeometry.floorSpacetime_no_volumeFaithfulEmbedding C x,
   ⟨PhysProof.Pregeometry.countingEmbedding C⟩⟩

theorem geometry_to_gravity_unconditional_strong :
    ∃ (data : PhysProof.Jacobson.JacobsonData),
      PhysProof.Jacobson.ClausiusOnAllHorizons data ∧
      ∃ k, PhysProof.Jacobson.isNull k ∧
        data.ricci.eval k ≠ 0 ∧ data.stressEnergy.eval k ≠ 0 :=
  ⟨PhysProof.Jacobson.nullDustJacobsonData,
   PhysProof.Jacobson.nullDust_clausius,
   PhysProof.Jacobson.nullGenerator,
   PhysProof.Jacobson.nullDust_nondegenerate.1,
   PhysProof.Jacobson.nullDust_nondegenerate.2.1,
   PhysProof.Jacobson.nullDust_nondegenerate.2.2⟩

theorem geometry_to_gravity_grade_separation :
    PhysProof.Jacobson.ClausiusOnAllHorizons PhysProof.Jacobson.zeroJacobsonData ∧
    (¬ ∃ k, PhysProof.Jacobson.isNull k ∧
        PhysProof.Jacobson.zeroJacobsonData.ricci.eval k ≠ 0 ∧
        PhysProof.Jacobson.zeroJacobsonData.stressEnergy.eval k ≠ 0) ∧
    PhysProof.Jacobson.ClausiusOnAllHorizons PhysProof.Jacobson.nullDustJacobsonData :=
  ⟨PhysProof.Jacobson.zeroJacobsonData_clausius_is_vacuous.1,
   PhysProof.Jacobson.zeroJacobsonData_not_nondegenerate,
   PhysProof.Jacobson.nullDust_clausius⟩

theorem exists_spacetime_with_spacelike_pair :
    ∃ (M : PhysProof.Pregeometry.LorentzianManifold.{0}),
      0 < M.dim ∧ 0 < M.volume Set.univ ∧
      ∃ x y : M.carrier, ¬ M.causalOrder x y ∧ ¬ M.causalOrder y x :=
  ⟨PhysProof.Pregeometry.spacelikePairSpacetime,
   by decide,
   PhysProof.Pregeometry.spacelikePairSpacetime_volume_pos,
   PhysProof.Pregeometry.spacelikePairSpacetime_has_spacelike_pair⟩

theorem gravity_to_matter_grade_separation :
    0 < PhysProof.Pregeometry.pointSpacetime.dim ∧
    PhysProof.Pregeometry.pointSpacetime.volume Set.univ = 0 ∧
    (¬ ∃ x y : PhysProof.Pregeometry.pointSpacetime.carrier,
        ¬ PhysProof.Pregeometry.pointSpacetime.causalOrder x y ∧
        ¬ PhysProof.Pregeometry.pointSpacetime.causalOrder y x) :=
  ⟨by decide,
   PhysProof.Pregeometry.pointSpacetime_volume_zero,
   PhysProof.Pregeometry.pointSpacetime_no_spacelike_pair⟩

theorem pregeometry_thesis_unconditional_strong :
    (∀ (C : Type) [PhysProof.Pregeometry.CausalSet C],
      ∃ (M : PhysProof.Pregeometry.LorentzianManifold.{0}),
        Nonempty (PhysProof.Pregeometry.VolumeFaithfulEmbedding C M)) ∧
    (∃ (data : PhysProof.Jacobson.JacobsonData),
      PhysProof.Jacobson.ClausiusOnAllHorizons data ∧
      ∃ k, PhysProof.Jacobson.isNull k ∧
        data.ricci.eval k ≠ 0 ∧ data.stressEnergy.eval k ≠ 0) ∧
    (∃ (M : PhysProof.Pregeometry.LorentzianManifold.{0}),
      0 < M.dim ∧ 0 < M.volume Set.univ ∧
      ∃ x y : M.carrier, ¬ M.causalOrder x y ∧ ¬ M.causalOrder y x) ∧
    (∃ (kT_ln2 : ℝ), 0 < kT_ln2) := by
  refine ⟨?_, geometry_to_gravity_unconditional_strong,
    exists_spacetime_with_spacelike_pair, the_bootstrap_unconditional⟩
  intro C _h
  exact bits_to_geometry_unconditional_strong C

end PhysProof.PregeometryTarget

namespace PhysProof.PregeometryTarget
assert_no_sorry geometry_to_gravity_unconditional
assert_no_sorry gravity_to_matter_unconditional
assert_no_sorry pregeometry_thesis_unconditional
assert_no_sorry the_bootstrap_unconditional
assert_no_sorry universe_bit_count_bound_unconditional
assert_no_sorry causalSet_embeds_in_itself_as_spacetime
assert_pure_kernel bits_to_geometry_unconditional_strong
assert_pure_kernel bits_to_geometry_grade_separation
assert_pure_kernel geometry_to_gravity_unconditional_strong
assert_pure_kernel geometry_to_gravity_grade_separation
assert_pure_kernel exists_spacetime_with_spacelike_pair
assert_pure_kernel gravity_to_matter_grade_separation
assert_pure_kernel pregeometry_thesis_unconditional_strong
end PhysProof.PregeometryTarget
