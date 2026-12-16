module

public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

@[expose] public section

namespace OAI

/-! Countable measurable selection of nonsingular maps is nonsingular. -/

namespace KadisonKastler

open MeasureTheory

variable {I X Y : Type*} [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

theorem quasiMeasurePreserving_countable_selection {T : I → X → Y}
    (hT : ∀ i, MeasureTheory.QuasiMeasurePreserving (T i) μ ν)
    {c : X → I} (hc : Measurable c) :
    MeasureTheory.QuasiMeasurePreserving (fun x => T (c x) x) μ ν := by
  let g : I → X → Y := fun i => (MeasureTheory.QuasiMeasurePreserving.aemeasurable (hT i)).mk (T i)
  have hgm : Measurable (fun p : I × X => g p.1 p.2) :=
    measurable_from_prod_countable_right (fun i => (MeasureTheory.QuasiMeasurePreserving.aemeasurable (hT i)).measurable_mk)
  have hgsel : Measurable (fun x => g (c x) x) := hgm.comp (hc.prodMk measurable_id)
  have hae_eq : (fun x => T (c x) x) =ᵐ[μ] (fun x => g (c x) x) := by
    have hall_eq : ∀ᵐ x ∂μ, ∀ i, T i x = g i x :=
      ae_all_iff.mpr (fun i => (MeasureTheory.QuasiMeasurePreserving.aemeasurable (hT i)).ae_eq_mk)
    exact hall_eq.mono (fun x hx => hx (c x))
  have hsel : AEMeasurable (fun x => T (c x) x) μ := hgsel.aemeasurable.congr hae_eq.symm
  refine ⟨hsel, ?_⟩
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hzero
  rw [Measure.map_apply_of_aemeasurable hsel hA]
  have havoid : ∀ᵐ y ∂ν, y ∉ A := by simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hzero
  have hall : ∀ᵐ x ∂μ, ∀ i, T i x ∉ A :=
    ae_all_iff.mpr (fun i => MeasureTheory.QuasiMeasurePreserving.ae (hT i) havoid)
  change μ {x | T (c x) x ∈ A} = 0
  simpa only [not_not] using (ae_iff.mp (hall.mono (fun x hx => hx (c x))))

end KadisonKastler

end OAI
