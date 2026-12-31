import PhysProof.Physics.QFT.FreeField.PoissonMinkowskiInfiniteTotal
import PhysProof.Foundations.Pregeometry.FaithfulEmbedding

/-! Volume Embedding Excludes Atomless Geometry — `VolumeFaithfulEmbedding.interval_volume` measures the finitely many image points, not the spacetime interval between them. This definition is flawed: atomless volumes give 0. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PhysProof.PoissonMinkowskiEmbeddingBoundary

open Pregeometry PoissonMinkowskiLocallyFinite PoissonMinkowskiDistinctCount
open PoissonMinkowskiCausalSet PoissonMinkowskiInfiniteTotal
open PoissonMinkowskiCovariance (unitCube unitCube_volume)

theorem no_volumeFaithfulEmbedding_of_singleton_zero {C : Type*} [CausalSet C]
    (x : C) (M : LorentzianManifold)
    (hzero : ∀ y : M.carrier, M.volume {y} = 0) :
    IsEmpty (VolumeFaithfulEmbedding C M) := by
  constructor
  intro e
  have h := e.interval_volume x x
  rw [Set.Icc_self, Set.image_singleton, hzero, causalVolume_self] at h
  norm_num at h

noncomputable def legacyMinkowski : LorentzianManifold where
  carrier := Spacetime
  dim := 4
  causalOrder := Precedes
  volume := (volume : Measure Spacetime).real
  causal_refl _ := minkowskiPrecedes_refl _
  causal_antisymm _ _ := precedes_antisymm
  causal_trans _ _ _ := minkowskiPrecedes_trans
  volume_nonneg _ := measureReal_nonneg

theorem legacyMinkowski_singleton (x : Spacetime) :
    legacyMinkowski.volume {x} = 0 := by
  change (volume : Measure Spacetime).real {x} = 0
  rw [measureReal_def, measure_singleton]
  rfl

theorem legacyMinkowski_unitCube : legacyMinkowski.volume unitCube = 1 := by
  simp [legacyMinkowski, measureReal_def, unitCube_volume]

theorem legacyMinkowski_not_zeroVolume :
    ¬ ∀ A : Set Spacetime, legacyMinkowski.volume A = 0 := by
  intro h
  have hc := h unitCube
  rw [legacyMinkowski_unitCube] at hc
  norm_num at hc

theorem legacyMinkowski_no_volumeFaithfulEmbedding {C : Type*} [CausalSet C]
    (x : C) : IsEmpty (VolumeFaithfulEmbedding C legacyMinkowski) :=
  no_volumeFaithfulEmbedding_of_singleton_zero x legacyMinkowski
    legacyMinkowski_singleton

theorem minkowski_volume_univ : (volume : Measure Spacetime) Set.univ = ∞ := by
  have hu : volume (⋃ n : ℕ, trialCube n) = ∞ := by
    rw [measure_iUnion trialCube_disjoint trialCube_measurable]
    simp_rw [trialCube_volume]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  exact top_unique (hu ▸ measure_mono (Set.subset_univ (⋃ n : ℕ, trialCube n)))

theorem legacyMinkowski_univ_projection :
    (volume : Measure Spacetime) Set.univ = ∞ ∧ legacyMinkowski.volume Set.univ = 0 := by
  refine ⟨minkowski_volume_univ, ?_⟩
  change ((volume : Measure Spacetime) Set.univ).toReal = 0
  rw [minkowski_volume_univ, ENNReal.toReal_top]

noncomputable def retainedOrderEmbedding (ω : Sample) :
    FaithfulEmbedding (CausalEvent (retainedLocations ω)) legacyMinkowski where
  map := CausalEvent.point
  injective := point_injective _
  order_preserving _ _ := Iff.rfl

theorem samplingLaw_ae_no_volumeFaithfulEmbedding (ρ : ℝ≥0) (hρ : 0 < ρ) :
    ∀ᵐ ω ∂samplingLaw ρ,
      IsEmpty (VolumeFaithfulEmbedding (CausalEvent (retainedLocations ω)) legacyMinkowski) := by
  filter_upwards [samplingLaw_ae_infinite_total ρ hρ] with ω hω
  obtain ⟨x, hx⟩ := hω.2.nonempty
  exact legacyMinkowski_no_volumeFaithfulEmbedding (C := CausalEvent (retainedLocations ω)) ⟨x, hx⟩

def emptyVolumeEmbedding (C : Type*) [CausalSet C] [IsEmpty C]
    (M : LorentzianManifold) : VolumeFaithfulEmbedding C M where
  map x := isEmptyElim x
  injective x := isEmptyElim x
  order_preserving x := isEmptyElim x
  interval_volume x := isEmptyElim x

private instance causalSetFin (n : ℕ) : CausalSet (Fin n) where
  toPartialOrder := inferInstance
  toLocallyFiniteOrder := inferInstance
  countable := inferInstance

noncomputable def oneEventOrderEmbedding : FaithfulEmbedding (Fin 1) legacyMinkowski where
  map _ := (0 : Spacetime)
  injective _ _ _ := Subsingleton.elim _ _
  order_preserving x y := by
    constructor
    · intro _
      exact minkowskiPrecedes_refl _
    · intro _
      exact le_of_eq (Subsingleton.elim x y)

theorem one_event_boundary :
    Nonempty (FaithfulEmbedding (Fin 1) legacyMinkowski) ∧
      IsEmpty (VolumeFaithfulEmbedding (Fin 1) legacyMinkowski) :=
  ⟨⟨oneEventOrderEmbedding⟩, legacyMinkowski_no_volumeFaithfulEmbedding (0 : Fin 1)⟩

noncomputable def emptyEventVolumeEmbedding : VolumeFaithfulEmbedding (Fin 0) legacyMinkowski :=
  emptyVolumeEmbedding (Fin 0) legacyMinkowski

example : Nonempty (VolumeFaithfulEmbedding (Fin 0) legacyMinkowski) :=
  ⟨emptyEventVolumeEmbedding⟩

theorem zero_density_volumeEmbedding :
    ∀ᵐ ω ∂samplingLaw 0,
      Nonempty (VolumeFaithfulEmbedding (CausalEvent (retainedLocations ω)) legacyMinkowski) := by
  filter_upwards [zero_density_retainedLocations] with ω hω
  letI : IsEmpty (CausalEvent (retainedLocations ω)) := ⟨fun x => by
    simpa only [hω, Set.mem_empty_iff_false] using x.mem⟩
  exact ⟨emptyVolumeEmbedding _ legacyMinkowski⟩

assert_pure_kernel no_volumeFaithfulEmbedding_of_singleton_zero
assert_pure_kernel legacyMinkowski
assert_pure_kernel legacyMinkowski_singleton
assert_pure_kernel legacyMinkowski_unitCube
assert_pure_kernel legacyMinkowski_not_zeroVolume
assert_pure_kernel legacyMinkowski_no_volumeFaithfulEmbedding
assert_pure_kernel minkowski_volume_univ
assert_pure_kernel legacyMinkowski_univ_projection
assert_pure_kernel retainedOrderEmbedding
assert_pure_kernel samplingLaw_ae_no_volumeFaithfulEmbedding
assert_pure_kernel emptyVolumeEmbedding
assert_pure_kernel oneEventOrderEmbedding
assert_pure_kernel one_event_boundary
assert_pure_kernel emptyEventVolumeEmbedding
assert_pure_kernel zero_density_volumeEmbedding

end PhysProof.PoissonMinkowskiEmbeddingBoundary
