import PhysProof.Analysis.Matrix.UnitaryGroupCompact
import PhysProof.Mathlib.MatrixMeasurableSpace
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! The Wilson configuration space with product Haar — road-003 U2 — the finite-lattice gauge configuration space as the finite product ∏_{e ∈ E} SU(N). -/

namespace PhysProof
namespace WilsonConfiguration

open Matrix MeasureTheory TopologicalSpace

abbrev GaugeGroup (N : ℕ) := Matrix.specialUnitaryGroup (Fin N) ℂ

instance (N : ℕ) : SecondCountableTopology (GaugeGroup N) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

noncomputable def suHaar (N : ℕ) : Measure (GaugeGroup N) :=
  Measure.haarMeasure (⊤ : PositiveCompacts (GaugeGroup N))

theorem suHaar_univ (N : ℕ) : suHaar N Set.univ = 1 := by
  have h := Measure.haarMeasure_self
    (K₀ := (⊤ : PositiveCompacts (GaugeGroup N)))
  simpa [suHaar] using h

instance suHaar_isProbability (N : ℕ) : IsProbabilityMeasure (suHaar N) :=
  ⟨suHaar_univ N⟩

instance suHaar_isMulLeftInvariant (N : ℕ) :
    (suHaar N).IsMulLeftInvariant :=
  Measure.isMulLeftInvariant_haarMeasure _

abbrev ConfigSpace (N : ℕ) (E : Type*) := E → GaugeGroup N

noncomputable abbrev configMeasure (N : ℕ) (E : Type*) [Fintype E] :
    Measure (ConfigSpace N E) :=
  Measure.pi fun _ => suHaar N

example (N : ℕ) (E : Type*) [Fintype E] :
    IsProbabilityMeasure (configMeasure N E) := inferInstance

theorem configMeasure_univ (N : ℕ) (E : Type*) [Fintype E] :
    configMeasure N E Set.univ = 1 :=
  measure_univ

theorem su2_lattice_anchor :
    configMeasure 2 (Fin 8) Set.univ = 1 :=
  configMeasure_univ 2 (Fin 8)

example (N : ℕ) (E : Type*) : CompactSpace (ConfigSpace N E) := inferInstance

example (N : ℕ) (E : Type*) : IsTopologicalGroup (ConfigSpace N E) :=
  inferInstance

end WilsonConfiguration
end PhysProof

namespace PhysProof.WilsonConfiguration
assert_no_sorry suHaar_univ
assert_no_sorry configMeasure_univ
assert_no_sorry su2_lattice_anchor
end PhysProof.WilsonConfiguration

namespace PhysProof.WilsonConfiguration
assert_pure_kernel suHaar_univ
assert_pure_kernel configMeasure_univ
assert_pure_kernel su2_lattice_anchor
end PhysProof.WilsonConfiguration
