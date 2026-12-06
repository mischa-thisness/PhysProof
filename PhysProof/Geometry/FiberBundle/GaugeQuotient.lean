import PhysProof.Geometry.FiberBundle.GaugeTransformation

/-! Gauge Quotient Space — Configuration space A/G as quotient of connections by gauge transformations. -/

namespace PhysProof

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
variable {PB : PrincipalBundle G P M}

noncomputable def gaugeSetoid (PB : PrincipalBundle G P M) :
    Setoid (ConnectionForm G P M PB) :=
  ⟨GaugeEquivalent, gaugeEquivalent_equiv⟩

noncomputable def GaugeQuotientSpace (PB : PrincipalBundle G P M) :=
  @Quotient (ConnectionForm G P M PB) (gaugeSetoid PB)

end PhysProof
