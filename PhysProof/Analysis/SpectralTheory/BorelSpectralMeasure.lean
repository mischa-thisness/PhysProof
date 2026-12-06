import PhysProof.Analysis.SpectralTheory.SpectralUniqueness
import Mathlib.Util.AssertNoSorry

/-! Borel-grade SpectralMeasureB / HasMassGapB — The Borel-grade successor of the flagship spectral-measure trio. -/

noncomputable section

namespace PhysProof

open MeasureTheory Set Function

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def BorelPVM.HasGap (E : BorelPVM H) (Δ : ℝ) : Prop :=
  0 < Δ ∧
  (∀ (S : Set ℝ) (hS : MeasurableSet S), S ⊆ Set.Ioo 0 Δ →
    E.proj S hS = OrthogonalProjection.zero) ∧
  E.proj (Set.Ici Δ) measurableSet_Ici ≠ OrthogonalProjection.zero

structure SpectralMeasureB (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint) where
  pvm : BorelPVM H
  represents : BoundedTransformLift.RepresentsBW T hsa pvm

def HasMassGapB (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint)
    (E : SpectralMeasureB T hsa) (Δ : ℝ) : Prop :=
  E.pvm.HasGap Δ

noncomputable def canonicalSpectralMeasureB (T : UnboundedOperator H)
    (hsa : T.IsSelfAdjoint) [Nontrivial H] : SpectralMeasureB T hsa :=
  ⟨BoundedTransformLift.spectralBorelPVMUnbounded T hsa,
   BoundedTransformLift.representsBW_lift T hsa⟩

theorem spectralMeasureB_exists (T : UnboundedOperator H)
    (hsa : T.IsSelfAdjoint) [Nontrivial H] :
    Nonempty (SpectralMeasureB T hsa) :=
  ⟨canonicalSpectralMeasureB T hsa⟩

theorem spectralMeasureB_subsingleton {T : UnboundedOperator H}
    {hsa : T.IsSelfAdjoint} [Nontrivial H]
    (E₁ E₂ : SpectralMeasureB T hsa) : E₁ = E₂ := by
  obtain ⟨p₁, r₁⟩ := E₁
  obtain ⟨p₂, r₂⟩ := E₂
  obtain rfl : p₁ = p₂ :=
    (BoundedTransformLift.spectral_theoremB T hsa).unique r₁ r₂
  rfl

theorem hasMassGapB_witness_independent {T : UnboundedOperator H}
    {hsa : T.IsSelfAdjoint} [Nontrivial H]
    {E E' : SpectralMeasureB T hsa} {Δ : ℝ}
    (h : HasMassGapB T hsa E Δ) : HasMassGapB T hsa E' Δ := by
  rw [spectralMeasureB_subsingleton E' E]
  exact h

theorem HasMassGap.toBorelPVM_hasGap {T : UnboundedOperator H}
    {hsa : T.IsSelfAdjoint} {E : SpectralMeasure T hsa} {Δ : ℝ}
    (h : HasMassGap T hsa E Δ) :
    E.pvm.toBorelPVM.HasGap Δ :=
  ⟨h.1, fun S _ hsub => h.2.1 S hsub, h.2.2⟩

structure BorelPVM4 (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  proj : ∀ S : Set (Fin 4 → ℝ), MeasurableSet S → OrthogonalProjection H
  proj_empty : proj ∅ MeasurableSet.empty = OrthogonalProjection.zero
  proj_univ : proj Set.univ MeasurableSet.univ = OrthogonalProjection.id
  proj_inter : ∀ (S T : Set (Fin 4 → ℝ)) (hS : MeasurableSet S)
    (hT : MeasurableSet T),
    (proj (S ∩ T) (hS.inter hT)).toClm = (proj S hS).toClm.comp (proj T hT).toClm
  proj_iUnion_disjoint : ∀ (f : ℕ → Set (Fin 4 → ℝ))
    (hf : ∀ i, MeasurableSet (f i)), Pairwise (Disjoint on f) →
    ∀ (x : H), Filter.Tendsto
      (fun n => Finset.sum (Finset.range n) (fun i => (proj (f i) (hf i)).toClm x))
      Filter.atTop (nhds ((proj (⋃ i, f i) (MeasurableSet.iUnion hf)).toClm x))

namespace BorelPVM4

theorem proj_congr (E : BorelPVM4 H) {S T : Set (Fin 4 → ℝ)} (h : S = T)
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    E.proj S hS = E.proj T hT := by
  subst h; rfl

end BorelPVM4

def ProjectionValuedMeasure4.toBorelPVM4 (E : ProjectionValuedMeasure4 H) :
    BorelPVM4 H where
  proj S _ := E.proj S
  proj_empty := E.proj_empty
  proj_univ := E.proj_univ
  proj_inter S T _ _ := E.proj_inter S T
  proj_iUnion_disjoint f _ hdisj x := E.proj_iUnion_disjoint f hdisj x

@[simp]
theorem ProjectionValuedMeasure4.toBorelPVM4_proj
    (E : ProjectionValuedMeasure4 H) (S : Set (Fin 4 → ℝ))
    (hS : MeasurableSet S) :
    E.toBorelPVM4.proj S hS = E.proj S := rfl

noncomputable def BorelPVM4.marginalPVMB (E4 : BorelPVM4 H) (μ : Fin 4) :
    BorelPVM H where
  proj S hS := E4.proj ((fun p => p μ) ⁻¹' S) (hS.preimage (measurable_pi_apply μ))
  proj_empty :=
    (E4.proj_congr (Set.preimage_empty) _ MeasurableSet.empty).trans E4.proj_empty
  proj_univ :=
    (E4.proj_congr (Set.preimage_univ) _ MeasurableSet.univ).trans E4.proj_univ
  proj_inter S T hS hT := by
    rw [E4.proj_congr (Set.preimage_inter)
      ((hS.inter hT).preimage (measurable_pi_apply μ))
      ((hS.preimage (measurable_pi_apply μ)).inter
        (hT.preimage (measurable_pi_apply μ)))]
    exact E4.proj_inter _ _ _ _
  proj_iUnion_disjoint f hf hdisj x := by
    have hdisjP : Pairwise
        (Disjoint on fun i => (fun p : Fin 4 → ℝ => p μ) ⁻¹' f i) :=
      fun i j hij => (hdisj hij).preimage _
    have h := E4.proj_iUnion_disjoint _
      (fun i => (hf i).preimage (measurable_pi_apply μ)) hdisjP x
    rwa [E4.proj_congr (Set.preimage_iUnion).symm
      (MeasurableSet.iUnion fun i => (hf i).preimage (measurable_pi_apply μ))
      ((MeasurableSet.iUnion hf).preimage (measurable_pi_apply μ))] at h

structure JointSpectralMeasureB (P : Fin 4 → UnboundedOperator H)
    (hsa : ∀ μ, (P μ).IsSelfAdjoint) where
  pvm : BorelPVM4 H
  represents : ∀ μ : Fin 4,
    BoundedTransformLift.RepresentsBW (P μ) (hsa μ) (pvm.marginalPVMB μ)

section Probes

example (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint) [Nontrivial H] :
    BoundedTransformLift.RepresentsBW T hsa (canonicalSpectralMeasureB T hsa).pvm :=
  (canonicalSpectralMeasureB T hsa).represents

example (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint) [Nontrivial H]
    (E : SpectralMeasureB T hsa) : E = canonicalSpectralMeasureB T hsa :=
  spectralMeasureB_subsingleton E _

example (E : ProjectionValuedMeasure4 H) (μ : Fin 4) (S : Set ℝ)
    (hS : MeasurableSet S) :
    (E.toBorelPVM4.marginalPVMB μ).proj S hS
      = ((E.marginalPVM μ).toBorelPVM).proj S hS := rfl

example (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint)
    (E : SpectralMeasure T hsa) (Δ : ℝ) (h : HasMassGap T hsa E Δ) :
    E.pvm.toBorelPVM.HasGap Δ :=
  h.toBorelPVM_hasGap

end Probes

end PhysProof

namespace PhysProof
assert_no_sorry BorelPVM.HasGap
assert_no_sorry canonicalSpectralMeasureB
assert_no_sorry spectralMeasureB_exists
assert_no_sorry spectralMeasureB_subsingleton
assert_no_sorry hasMassGapB_witness_independent
assert_no_sorry HasMassGap.toBorelPVM_hasGap
assert_no_sorry ProjectionValuedMeasure4.toBorelPVM4
assert_no_sorry BorelPVM4.marginalPVMB
end PhysProof
