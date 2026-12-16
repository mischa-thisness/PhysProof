module
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import OAI.Dynamics.StandardMap.DyadicArrays
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Metrizable.Urysohn

public import OAI.Dynamics.StandardMap.LimitActions

@[expose] public section

namespace OAI

open MeasureTheory Set
open scoped ENNReal BigOperators

open TopologicalSpace Topology
namespace StandardMapEntropy
instance : SecondCountableTopology DistanceArray :=
  (Topology.IsInducing.mk (f := (Subtype.val : DistanceArray → DyadicTime → DyadicTime → ℝ)) rfl).secondCountableTopology
instance : PseudoMetrizableSpace DistanceArray :=
  PseudoMetrizableSpace.of_regularSpace_secondCountableTopology DistanceArray
instance : SecondCountableTopology NonAffineArray :=
  (Topology.IsInducing.mk (f := (Subtype.val : NonAffineArray → DistanceArray)) rfl).secondCountableTopology
instance : PseudoMetrizableSpace NonAffineArray :=
  PseudoMetrizableSpace.of_regularSpace_secondCountableTopology NonAffineArray
instance : SigmaCompactSpace NonAffineArray := inferInstance
end StandardMapEntropy

end OAI
