import PhysProof.Analysis.SpectralTheory.PVMBridge
import PhysProof.Analysis.UnboundedOperator.SpectralTheorem
import PhysProof.Analysis.UnboundedOperator.BorelPVM
import PhysProof.Analysis.SpectralTheory.RMKSpectralConstruction
import PhysProof.Analysis.SpectralTheory.BoundedTransformLift
import PhysProof.Analysis.SpectralTheory.SpectralUniqueness
import PhysProof.Util.AssertNotAxiom
import PhysProof.Analysis.UnboundedOperator.ClampedIntegral

/-! Spectral general-case axiom certificate — Build-gated Stage-0 certificates — PVMBridge pipeline + D5 layer pinned clean of the spectral axiom pair. -/

open PhysProof ProjectionValuedMeasure

assert_pure_kernel PhysProof.domain_secondMoment_characterisation_yields_false
assert_not_axiom_matching PhysProof.domain_secondMoment_characterisation_yields_false uses
  "PhysProof.spectralPVM_exists_axiom"

assert_pure_kernel resolventAtI
assert_not_axiom_matching resolventAtI uses
  "PhysProof.ProjectionValuedMeasure.integralBounded_indicatorBdd_tendsto_axiom"
assert_not_axiom_matching resolventAtI uses
  "PhysProof.spectralPVM_exists_axiom"

assert_pure_kernel gramResolvent
assert_not_axiom_matching gramResolvent uses
  "PhysProof.ProjectionValuedMeasure.integralBounded_indicatorBdd_tendsto_axiom"
assert_not_axiom_matching gramResolvent uses
  "PhysProof.spectralPVM_exists_axiom"

assert_pure_kernel gramSqrt
assert_not_axiom_matching gramSqrt uses
  "PhysProof.ProjectionValuedMeasure.integralBounded_indicatorBdd_tendsto_axiom"
assert_not_axiom_matching gramSqrt uses
  "PhysProof.spectralPVM_exists_axiom"

assert_pure_kernel gramSqrt_maps_to_domain
assert_not_axiom_matching gramSqrt_maps_to_domain uses
  "PhysProof.ProjectionValuedMeasure.integralBounded_indicatorBdd_tendsto_axiom"
assert_not_axiom_matching gramSqrt_maps_to_domain uses
  "PhysProof.spectralPVM_exists_axiom"

assert_pure_kernel energy_identity
assert_not_axiom_matching energy_identity uses
  "PhysProof.ProjectionValuedMeasure.integralBounded_indicatorBdd_tendsto_axiom"
assert_not_axiom_matching energy_identity uses
  "PhysProof.spectralPVM_exists_axiom"

assert_pure_kernel norm_sq_energy_on_domain
assert_not_axiom_matching norm_sq_energy_on_domain uses
  "PhysProof.ProjectionValuedMeasure.integralBounded_indicatorBdd_tendsto_axiom"
assert_not_axiom_matching norm_sq_energy_on_domain uses
  "PhysProof.spectralPVM_exists_axiom"

assert_pure_kernel boundedTransformClm
assert_not_axiom_matching boundedTransformClm uses
  "PhysProof.ProjectionValuedMeasure.integralBounded_indicatorBdd_tendsto_axiom"
assert_not_axiom_matching boundedTransformClm uses
  "PhysProof.spectralPVM_exists_axiom"

assert_pure_kernel boundedTransformClm_isSelfAdjoint
assert_not_axiom_matching boundedTransformClm_isSelfAdjoint uses
  "PhysProof.ProjectionValuedMeasure.integralBounded_indicatorBdd_tendsto_axiom"
assert_not_axiom_matching boundedTransformClm_isSelfAdjoint uses
  "PhysProof.spectralPVM_exists_axiom"

assert_pure_kernel boundedTransform
assert_not_axiom_matching boundedTransform uses
  "PhysProof.ProjectionValuedMeasure.integralBounded_indicatorBdd_tendsto_axiom"
assert_not_axiom_matching boundedTransform uses
  "PhysProof.spectralPVM_exists_axiom"

assert_pure_kernel ProjectionValuedMeasure.scalarPVMMeasure
assert_not_axiom_matching ProjectionValuedMeasure.scalarPVMMeasure uses
  "PhysProof.spectral_theorem_axiom"

assert_pure_kernel ProjectionValuedMeasure.scalarPVMMeasure_polarization
assert_not_axiom_matching ProjectionValuedMeasure.scalarPVMMeasure_polarization
  uses "PhysProof.spectral_theorem_axiom"

assert_pure_kernel ProjectionValuedMeasure.offDiagComplexMeasure
assert_not_axiom_matching ProjectionValuedMeasure.offDiagComplexMeasure uses
  "PhysProof.spectral_theorem_axiom"

assert_pure_kernel ProjectionValuedMeasure.offDiagIntegral
assert_not_axiom_matching ProjectionValuedMeasure.offDiagIntegral uses
  "PhysProof.spectral_theorem_axiom"

assert_pure_kernel ProjectionValuedMeasure.offDiagIntegral_indicator
assert_not_axiom_matching ProjectionValuedMeasure.offDiagIntegral_indicator
  uses "PhysProof.spectral_theorem_axiom"

assert_pure_kernel BorelPVM.scalarPVMMeasureB
assert_not_axiom_matching BorelPVM.scalarPVMMeasureB uses
  "PhysProof.ProjectionValuedMeasure.integralBounded_indicatorBdd_tendsto_axiom"
assert_not_axiom_matching BorelPVM.scalarPVMMeasureB uses
  "PhysProof.spectralPVM_exists_axiom"
assert_not_axiom_matching BorelPVM.scalarPVMMeasureB uses
  "PhysProof.spectral_theorem_axiom"

assert_pure_kernel BorelPVM.scalarPVMMeasureB_polarization
assert_not_axiom_matching BorelPVM.scalarPVMMeasureB_polarization uses
  "PhysProof.ProjectionValuedMeasure.integralBounded_indicatorBdd_tendsto_axiom"
assert_not_axiom_matching BorelPVM.scalarPVMMeasureB_polarization uses
  "PhysProof.spectralPVM_exists_axiom"
assert_not_axiom_matching BorelPVM.scalarPVMMeasureB_polarization uses
  "PhysProof.spectral_theorem_axiom"

assert_pure_kernel BorelPVM.offDiagComplexMeasureB
assert_not_axiom_matching BorelPVM.offDiagComplexMeasureB uses
  "PhysProof.ProjectionValuedMeasure.integralBounded_indicatorBdd_tendsto_axiom"
assert_not_axiom_matching BorelPVM.offDiagComplexMeasureB uses
  "PhysProof.spectralPVM_exists_axiom"
assert_not_axiom_matching BorelPVM.offDiagComplexMeasureB uses
  "PhysProof.spectral_theorem_axiom"

assert_pure_kernel BorelPVM.offDiagIntegralB
assert_not_axiom_matching BorelPVM.offDiagIntegralB uses
  "PhysProof.ProjectionValuedMeasure.integralBounded_indicatorBdd_tendsto_axiom"
assert_not_axiom_matching BorelPVM.offDiagIntegralB uses
  "PhysProof.spectralPVM_exists_axiom"
assert_not_axiom_matching BorelPVM.offDiagIntegralB uses
  "PhysProof.spectral_theorem_axiom"

assert_pure_kernel BorelPVM.offDiagIntegralB_indicator
assert_not_axiom_matching BorelPVM.offDiagIntegralB_indicator uses
  "PhysProof.ProjectionValuedMeasure.integralBounded_indicatorBdd_tendsto_axiom"
assert_not_axiom_matching BorelPVM.offDiagIntegralB_indicator uses
  "PhysProof.spectralPVM_exists_axiom"
assert_not_axiom_matching BorelPVM.offDiagIntegralB_indicator uses
  "PhysProof.spectral_theorem_axiom"

assert_pure_kernel BorelPVM.stepApprox
assert_not_axiom_matching BorelPVM.stepApprox uses
  "PhysProof.ProjectionValuedMeasure.integralBounded_indicatorBdd_tendsto_axiom"
assert_not_axiom_matching BorelPVM.stepApprox uses
  "PhysProof.spectralPVM_exists_axiom"
assert_not_axiom_matching BorelPVM.stepApprox uses
  "PhysProof.spectral_theorem_axiom"

assert_pure_kernel PhysProof.ProjectionValuedMeasure.toBorelPVM
assert_not_axiom_matching PhysProof.ProjectionValuedMeasure.toBorelPVM uses
  "PhysProof.ProjectionValuedMeasure.integralBounded_indicatorBdd_tendsto_axiom"
assert_not_axiom_matching PhysProof.ProjectionValuedMeasure.toBorelPVM uses
  "PhysProof.spectralPVM_exists_axiom"
assert_not_axiom_matching PhysProof.ProjectionValuedMeasure.toBorelPVM uses
  "PhysProof.spectral_theorem_axiom"

assert_not_axiom_matching PhysProof.RMKSpectral.boundedBorelPVM_tie uses
  "PhysProof.spectralPVM_exists_axiom"
assert_not_axiom_matching PhysProof.RMKSpectral.boundedBorelPVM_tie uses
  "PhysProof.spectral_theorem_axiom"
assert_pure_kernel PhysProof.RMKSpectral.boundedBorelPVM_tie
assert_not_axiom_matching PhysProof.RMKSpectral.boundedBorelPVM_tie uses
  "PhysProof.ProjectionValuedMeasure.integralBounded_indicatorBdd_tendsto_axiom"

assert_not_axiom_matching PhysProof.RMKSpectral.stepApprox_tendsto uses
  "PhysProof.spectralPVM_exists_axiom"
assert_not_axiom_matching PhysProof.RMKSpectral.stepApprox_tendsto uses
  "PhysProof.spectral_theorem_axiom"
assert_pure_kernel PhysProof.RMKSpectral.stepApprox_tendsto

assert_not_axiom_matching PhysProof.RMKSpectral.norm_stepApprox_sub_sq uses
  "PhysProof.spectralPVM_exists_axiom"
assert_pure_kernel PhysProof.RMKSpectral.norm_stepApprox_sub_sq

assert_not_axiom_matching PhysProof.RMKSpectral.spectralBorelPVM uses
  "PhysProof.spectralPVM_exists_axiom"
assert_not_axiom_matching PhysProof.RMKSpectral.spectralBorelPVM uses
  "PhysProof.spectral_theorem_axiom"
assert_pure_kernel PhysProof.RMKSpectral.spectralBorelPVM

assert_not_axiom_matching PhysProof.BoundedTransformLift.spectralBorelPVMUnbounded
  uses "PhysProof.spectralPVM_exists_axiom"
assert_not_axiom_matching PhysProof.BoundedTransformLift.spectralBorelPVMUnbounded
  uses "PhysProof.spectral_theorem_axiom"
assert_pure_kernel PhysProof.BoundedTransformLift.spectralBorelPVMUnbounded
assert_not_axiom_matching PhysProof.BoundedTransformLift.spectralBorelPVMUnbounded
  uses "PhysProof.ProjectionValuedMeasure.integralBounded_indicatorBdd_tendsto_axiom"

assert_not_axiom_matching
  PhysProof.BoundedTransformLift.spectralBorelPVMUnbounded_proj_eq_zero uses
  "PhysProof.spectralPVM_exists_axiom"
assert_not_axiom_matching
  PhysProof.BoundedTransformLift.surjective_fwdBoundedTransformFun uses
  "PhysProof.spectralPVM_exists_axiom"

assert_not_axiom_matching PhysProof.BoundedTransformLift.spectral_existsB
  uses "PhysProof.constructSpectralPVM_domain_scalarMeasure_axiom"
assert_not_axiom_matching PhysProof.BoundedTransformLift.spectral_existsB
  uses "PhysProof.spectralPVM_exists_axiom"
assert_not_axiom_matching PhysProof.BoundedTransformLift.spectral_existsB
  uses "PhysProof.spectral_theorem_axiom"
assert_pure_kernel PhysProof.BoundedTransformLift.spectral_existsB
assert_not_axiom_matching PhysProof.BoundedTransformLift.spectral_existsB
  uses "PhysProof.ProjectionValuedMeasure.integralBounded_indicatorBdd_tendsto_axiom"

section DecorativeParameterAudit

open ProjectionValuedMeasure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

def spectralMeasure_transport_costs_tie {T₁ T₂ : UnboundedOperator H}
    (h₁ : T₁.IsSelfAdjoint) (h₂ : T₂.IsSelfAdjoint)
    (E : SpectralMeasure T₁ h₁) (htie : PVMRepresentsC T₂ E.pvm) :
    SpectralMeasure T₂ h₂ :=
  ⟨E.pvm, htie⟩

theorem certified_pvm_domains_eq {T₁ T₂ : UnboundedOperator H}
    {pvm : ProjectionValuedMeasure H}
    (h₁ : PVMRepresentsC T₁ pvm) (h₂ : PVMRepresentsC T₂ pvm) :
    (T₁.domain : Set H) = (T₂.domain : Set H) :=
  h₁.1.trans h₂.1.symm

theorem certified_pvm_pins_operator {T₁ T₂ : UnboundedOperator H}
    {pvm : ProjectionValuedMeasure H}
    (h₁ : PVMRepresentsC T₁ pvm) (h₂ : PVMRepresentsC T₂ pvm)
    (x : H) (hx₁ : x ∈ T₁.domain) (hx₂ : x ∈ T₂.domain) (y : H) :
    @inner ℂ H _ (T₁.toFun ⟨x, hx₁⟩) y
      = @inner ℂ H _ (T₂.toFun ⟨x, hx₂⟩) y := by
  have hxE : x ∈ (clampedIntegralUnbounded pvm).domain := by
    rw [← SetLike.mem_coe, ← h₁.1, SetLike.mem_coe]
    exact hx₁
  exact (h₁.2 x hx₁ hxE y).trans (h₂.2 x hx₂ hxE y).symm

def jointSpectralMeasure_transport_costs_tie
    {P Q : Fin 4 → UnboundedOperator H}
    (hP : ∀ μ, (P μ).IsSelfAdjoint) (hQ : ∀ μ, (Q μ).IsSelfAdjoint)
    (E : JointSpectralMeasure P hP)
    (htie : ∀ μ, PVMRepresentsC (Q μ) (E.pvm.marginalPVM μ)) :
    JointSpectralMeasure Q hQ :=
  ⟨E.pvm, htie⟩

end DecorativeParameterAudit

assert_no_sorry spectralMeasure_transport_costs_tie
assert_no_sorry certified_pvm_domains_eq
assert_no_sorry certified_pvm_pins_operator
assert_no_sorry jointSpectralMeasure_transport_costs_tie

assert_not_axiom_matching PhysProof.BoundedTransformLift.mem_domain_iff_integrable_sq
  uses "constructSpectralPVM_domain_scalarMeasure_axiom"
assert_not_axiom_matching PhysProof.BoundedTransformLift.mem_domain_iff_integrable_sq
  uses "PhysProof.spectral_theorem_axiom"
assert_pure_kernel PhysProof.BoundedTransformLift.mem_domain_iff_integrable_sq
assert_not_axiom_matching PhysProof.BoundedTransformLift.mem_domain_iff_integrable_sq
  uses "PhysProof.ProjectionValuedMeasure.integralBounded_indicatorBdd_tendsto_axiom"

assert_no_sorry PhysProof.BoundedTransformLift.first_moment_identity
assert_no_sorry PhysProof.BoundedTransformLift.inner_toFun_eq_offDiagIntegralB
assert_no_sorry PhysProof.BoundedTransformLift.representsBW_lift
assert_no_sorry PhysProof.BoundedTransformLift.spectral_existsBW

assert_not_axiom_matching PhysProof.BoundedTransformLift.spectral_existsBW
  uses "spectralPVM_exists_axiom"
assert_not_axiom_matching PhysProof.BoundedTransformLift.spectral_existsBW
  uses "PhysProof.spectral_theorem_axiom"
assert_pure_kernel PhysProof.BoundedTransformLift.spectral_existsBW
assert_not_axiom_matching PhysProof.BoundedTransformLift.spectral_existsBW
  uses "PhysProof.ProjectionValuedMeasure.integralBounded_indicatorBdd_tendsto_axiom"

assert_no_sorry PhysProof.BoundedTransformLift.spectral_uniqueBW
assert_no_sorry PhysProof.BoundedTransformLift.spectral_theoremB

assert_not_axiom_matching PhysProof.BoundedTransformLift.spectral_theoremB
  uses "spectralPVM_exists_axiom"
assert_not_axiom_matching PhysProof.BoundedTransformLift.spectral_theoremB
  uses "PhysProof.spectral_theorem_axiom"
assert_not_axiom_matching PhysProof.BoundedTransformLift.spectral_theoremB
  uses "PhysProof.ProjectionValuedMeasure.integralBounded_indicatorBdd_tendsto_axiom"
assert_not_axiom_matching PhysProof.BoundedTransformLift.spectral_uniqueBW
  uses "PhysProof.spectral_theorem_axiom"
assert_not_axiom_matching PhysProof.BoundedTransformLift.spectral_uniqueBW
  uses "spectralPVM_exists_axiom"

assert_no_sorry PhysProof.BoundedTransformLift.representsB_not_unique
assert_no_sorry PhysProof.BoundedTransformLift.representsB_negPushforward
assert_no_sorry PhysProof.BoundedTransformLift.representsBW_dirac_one_idOp
assert_no_sorry PhysProof.BoundedTransformLift.not_representsBW_dirac_neg_idOp
assert_no_sorry PhysProof.BorelPVM.offDiagIntegralB_dirac

assert_not_axiom_matching PhysProof.BoundedTransformLift.representsB_not_unique
  uses "spectralPVM_exists_axiom"
assert_not_axiom_matching PhysProof.BoundedTransformLift.representsB_not_unique
  uses "PhysProof.spectral_theorem_axiom"
assert_pure_kernel PhysProof.BoundedTransformLift.representsB_not_unique
assert_not_axiom_matching PhysProof.BoundedTransformLift.representsB_not_unique
  uses "PhysProof.ProjectionValuedMeasure.integralBounded_indicatorBdd_tendsto_axiom"
assert_not_axiom_matching PhysProof.BoundedTransformLift.not_representsBW_dirac_neg_idOp
  uses "spectralPVM_exists_axiom"
assert_not_axiom_matching PhysProof.BoundedTransformLift.not_representsBW_dirac_neg_idOp
  uses "PhysProof.spectral_theorem_axiom"

namespace PhysProof

section ClampGradeVisibility

open ProjectionValuedMeasure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

noncomputable def dyadicCell (n : ℕ) (m : ℤ) : Set ℝ :=
  Set.Ico ((m : ℝ) / (2 ^ n : ℕ)) ((m : ℝ) / (2 ^ n : ℕ) + 1 / (2 ^ n : ℕ))

theorem dyadicCells_countable :
    (Set.range (fun p : ℕ × ℤ => dyadicCell p.1 p.2)).Countable :=
  Set.countable_range _

def AgreeOnDyadicCells (E F : ProjectionValuedMeasure H) : Prop :=
  ∀ (n : ℕ) (m : ℤ), E.proj (dyadicCell n m) = F.proj (dyadicCell n m)

theorem AgreeOnDyadicCells.symm {E F : ProjectionValuedMeasure H}
    (h : AgreeOnDyadicCells E F) : AgreeOnDyadicCells F E :=
  fun n m => (h n m).symm

theorem stepApprox_congr_pvm {E F : ProjectionValuedMeasure H}
    (h : AgreeOnDyadicCells E F) (f : ℝ → ℂ) (n : ℕ) :
    stepApprox E f n = stepApprox F f n := by
  simp only [stepApprox]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hcell := h n (-(n : ℤ) * (2 ^ n : ℕ) + (k : ℤ))
  simp only [dyadicCell] at hcell
  rw [hcell]

theorem integralBoundedContinuous_congr_pvm {E F : ProjectionValuedMeasure H}
    (h : AgreeOnDyadicCells E F) (f : ℝ → ℂ)
    (hf_bdd : ∃ (C : ℝ), ∀ (t : ℝ), ‖f t‖ ≤ C) (hfc : Continuous f) :
    integralBoundedContinuous E f hf_bdd hfc
      = integralBoundedContinuous F f hf_bdd hfc := by
  refine ContinuousLinearMap.ext (fun x => ?_)
  have hE := integralBoundedContinuous_tendsto_stepApprox E f hf_bdd hfc x
  have hF := integralBoundedContinuous_tendsto_stepApprox F f hf_bdd hfc x
  refine tendsto_nhds_unique hE ?_
  simpa only [stepApprox_congr_pvm h f] using hF

theorem clampIntegral_congr_pvm {E F : ProjectionValuedMeasure H}
    (h : AgreeOnDyadicCells E F) (N : ℕ) :
    clampIntegral E N = clampIntegral F N :=
  integralBoundedContinuous_congr_pvm h _ _ _

theorem clampDomain_congr_pvm {E F : ProjectionValuedMeasure H}
    (h : AgreeOnDyadicCells E F) :
    clampDomain E = clampDomain F := by
  ext x
  simp only [clampDomain, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_setOf_eq]
  simp only [clampIntegral_congr_pvm h]

theorem clampedIntegralUnbounded_domain_congr_pvm
    {E F : ProjectionValuedMeasure H} (h : AgreeOnDyadicCells E F) :
    ((clampedIntegralUnbounded E).domain : Set H)
      = ((clampedIntegralUnbounded F).domain : Set H) := by
  change (clampDomain E : Set H) = (clampDomain F : Set H)
  rw [clampDomain_congr_pvm h]

theorem clampedIntegralUnbounded_apply_congr_pvm
    {E F : ProjectionValuedMeasure H} (h : AgreeOnDyadicCells E F) (x : H)
    (hxE : x ∈ (clampedIntegralUnbounded E).domain)
    (hxF : x ∈ (clampedIntegralUnbounded F).domain) :
    (clampedIntegralUnbounded E).toFun ⟨x, hxE⟩
      = (clampedIntegralUnbounded F).toFun ⟨x, hxF⟩ := by
  change Filter.limUnder Filter.atTop (fun N : ℕ => clampIntegral E N x)
      = Filter.limUnder Filter.atTop (fun N : ℕ => clampIntegral F N x)
  simp only [clampIntegral_congr_pvm h]

theorem pvmRepresentsC_congr_pvm {T : UnboundedOperator H}
    {E F : ProjectionValuedMeasure H} (h : AgreeOnDyadicCells E F)
    (hrep : PVMRepresentsC T E) : PVMRepresentsC T F := by
  obtain ⟨hdom, hact⟩ := hrep
  have hdomEF := clampedIntegralUnbounded_domain_congr_pvm h
  refine ⟨hdom.trans hdomEF, ?_⟩
  intro x hxT hxF y
  have hxE : x ∈ (clampedIntegralUnbounded E).domain := by
    rw [← SetLike.mem_coe, hdomEF, SetLike.mem_coe]; exact hxF
  rw [hact x hxT hxE y, clampedIntegralUnbounded_apply_congr_pvm h x hxE hxF]

theorem pvmRepresentsC_blind_off_dyadicCells (T : UnboundedOperator H)
    {E F : ProjectionValuedMeasure H} (h : AgreeOnDyadicCells E F) :
    PVMRepresentsC T E ↔ PVMRepresentsC T F :=
  ⟨pvmRepresentsC_congr_pvm h, pvmRepresentsC_congr_pvm h.symm⟩

theorem pvmRepresentsC_not_unique_of_dyadic_twin {T : UnboundedOperator H}
    {E F : ProjectionValuedMeasure H} (h : AgreeOnDyadicCells E F)
    (hne : F ≠ E) (hrep : PVMRepresentsC T E) :
    ∃ G : ProjectionValuedMeasure H, PVMRepresentsC T G ∧ G ≠ E :=
  ⟨F, pvmRepresentsC_congr_pvm h hrep, hne⟩

noncomputable def dyadicCellAt (n : ℕ) (t : ℝ) : Set ℝ := dyadicCell n ⌊t * (2 ^ n : ℕ)⌋

theorem mem_dyadicCellAt (n : ℕ) (t : ℝ) : t ∈ dyadicCellAt n t := by
  have hN : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  constructor
  · rw [div_le_iff₀ hN]
    exact Int.floor_le _
  · have h := Int.lt_floor_add_one (t * ((2 ^ n : ℕ) : ℝ))
    have hlt : t < ((⌊t * ((2 ^ n : ℕ) : ℝ)⌋ : ℝ) + 1) / ((2 ^ n : ℕ) : ℝ) := by
      rw [lt_div_iff₀ hN]; linarith
    have heq : ((⌊t * ((2 ^ n : ℕ) : ℝ)⌋ : ℝ) + 1) / ((2 ^ n : ℕ) : ℝ)
        = (⌊t * ((2 ^ n : ℕ) : ℝ)⌋ : ℝ) / ((2 ^ n : ℕ) : ℝ)
          + 1 / ((2 ^ n : ℕ) : ℝ) := by ring
    rw [heq] at hlt
    exact hlt

theorem iInter_dyadicCellAt (t : ℝ) : (⋂ n, dyadicCellAt n t) = {t} := by
  ext s
  simp only [Set.mem_iInter, Set.mem_singleton_iff]
  constructor
  · intro hs
    by_contra hne
    have hpos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (1 / 2 : ℝ) ^ n < |s - t| :=
      exists_pow_lt_of_lt_one hpos (by norm_num)
    have hmem := hs n
    have htmem := mem_dyadicCellAt n t
    have hN : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
    have hwidth : |s - t| < 1 / ((2 ^ n : ℕ) : ℝ) := by
      simp only [dyadicCellAt, dyadicCell, Set.mem_Ico] at hmem htmem
      rw [abs_lt]
      constructor <;> [linarith [hmem.1, hmem.2, htmem.1, htmem.2];
                       linarith [hmem.1, hmem.2, htmem.1, htmem.2]]
    have : ((2 : ℝ) ^ n)⁻¹ = (1 / 2 : ℝ) ^ n := by
      rw [one_div, inv_pow]
    have hcast : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
    rw [hcast, one_div] at hwidth
    rw [this] at hwidth
    linarith
  · rintro rfl
    intro n
    exact mem_dyadicCellAt n _

noncomputable def dyadicChain (t : ℝ) : ℕ → Set ℝ
  | 0 => dyadicCellAt 0 t
  | (n + 1) => dyadicChain t n ∩ dyadicCellAt (n + 1) t

theorem dyadicChain_antitone (t : ℝ) : Antitone (dyadicChain t) :=
  antitone_nat_of_succ_le (fun _ => Set.inter_subset_left)

theorem mem_dyadicChain (t : ℝ) (n : ℕ) : t ∈ dyadicChain t n := by
  induction n with
  | zero => exact mem_dyadicCellAt 0 t
  | succ n ih => exact ⟨ih, mem_dyadicCellAt (n + 1) t⟩

theorem iInter_dyadicChain (t : ℝ) : (⋂ n, dyadicChain t n) = {t} := by
  rw [← iInter_dyadicCellAt t]
  apply Set.Subset.antisymm
  · refine Set.subset_iInter (fun n => ?_)
    refine Set.iInter_subset_of_subset n ?_
    cases n with
    | zero => exact subset_rfl
    | succ n => exact Set.inter_subset_right
  · refine Set.subset_iInter (fun n => ?_)
    intro s hs
    simp only [Set.mem_iInter] at hs
    induction n with
    | zero => exact hs 0
    | succ n ih => exact ⟨ih, hs (n + 1)⟩

theorem proj_dyadicChain_apply_congr {E F : ProjectionValuedMeasure H}
    (h : AgreeOnDyadicCells E F) (t : ℝ) :
    ∀ (n : ℕ) (x : H),
      (E.proj (dyadicChain t n)).toClm x = (F.proj (dyadicChain t n)).toClm x := by
  intro n
  induction n with
  | zero =>
    intro x
    simp only [dyadicChain, dyadicCellAt]
    rw [h 0 _]
  | succ n ih =>
    intro x
    simp only [dyadicChain]
    rw [E.proj_inter, F.proj_inter]
    simp only [ContinuousLinearMap.comp_apply]
    have hcell : E.proj (dyadicCellAt (n + 1) t) = F.proj (dyadicCellAt (n + 1) t) := by
      simp only [dyadicCellAt]; exact h (n + 1) _
    rw [hcell]
    exact ih _

theorem proj_singleton_congr {E F : ProjectionValuedMeasure H}
    (h : AgreeOnDyadicCells E F) (t : ℝ) (x : H) :
    (E.proj {t}).toClm x = (F.proj {t}).toClm x := by
  have hE := ProjectionValuedMeasure.tendsto_proj_iInter_of_antitone E
    (dyadicChain_antitone t) x
  have hF := ProjectionValuedMeasure.tendsto_proj_iInter_of_antitone F
    (dyadicChain_antitone t) x
  rw [iInter_dyadicChain] at hE hF
  have hfun : (fun n => (E.proj (dyadicChain t n)).toClm x)
      = (fun n => (F.proj (dyadicChain t n)).toClm x) := by
    funext n; exact proj_dyadicChain_apply_congr h t n x
  rw [hfun] at hE
  exact tendsto_nhds_unique hE hF

private theorem singleton_family_disjoint {ts : ℕ → ℝ} (hinj : Function.Injective ts) :
    Pairwise (Function.onFun Disjoint fun k => ({ts k} : Set ℝ)) := by
  intro i j hij
  simp only [Function.onFun, Set.disjoint_singleton]
  exact fun hEq => hij (hinj hEq)

private theorem proj_eq_lim_atoms (G : ProjectionValuedMeasure H) {ts : ℕ → ℝ}
    (hinj : Function.Injective ts) (V : Set ℝ) (x : H)
    (hfull : (G.proj (Set.range ts)).toClm x = x) :
    Filter.Tendsto
      (fun n => Finset.sum (Finset.range n)
        (fun k => (G.proj (V ∩ {ts k})).toClm x))
      Filter.atTop (nhds ((G.proj V).toClm x)) := by
  have hdisj : Pairwise (Function.onFun Disjoint fun k => V ∩ ({ts k} : Set ℝ)) := by
    intro i j hij
    exact ((singleton_family_disjoint hinj) hij).mono
      Set.inter_subset_right Set.inter_subset_right
  have htend := G.proj_iUnion_disjoint (fun k => V ∩ ({ts k} : Set ℝ)) hdisj x
  have hunion : (⋃ k, V ∩ ({ts k} : Set ℝ)) = V ∩ Set.range ts := by
    rw [← Set.inter_iUnion]
    congr 1
    ext s
    simp [Set.mem_range, eq_comm]
  rw [hunion] at htend
  have hsplit : (G.proj (V ∩ Set.range ts)).toClm x = (G.proj V).toClm x := by
    rw [G.proj_inter]
    simp only [ContinuousLinearMap.comp_apply]
    rw [hfull]
  rwa [hsplit] at htend

theorem proj_congr_of_atomic {E F : ProjectionValuedMeasure H}
    (h : AgreeOnDyadicCells E F) {ts : ℕ → ℝ} (hinj : Function.Injective ts)
    (hE : (E.proj (Set.range ts)).toClm = ContinuousLinearMap.id ℂ H)
    (V : Set ℝ) (x : H) :
    (E.proj V).toClm x = (F.proj V).toClm x := by
  have hEfull : ∀ y : H, (E.proj (Set.range ts)).toClm y = y := by
    intro y; rw [hE]; rfl
  have hFfull : ∀ y : H, (F.proj (Set.range ts)).toClm y = y := by
    intro y
    have hEt := E.proj_iUnion_disjoint (fun k => ({ts k} : Set ℝ))
      (singleton_family_disjoint hinj) y
    have hFt := F.proj_iUnion_disjoint (fun k => ({ts k} : Set ℝ))
      (singleton_family_disjoint hinj) y
    have hfun : (fun n => Finset.sum (Finset.range n)
          (fun k => (E.proj ({ts k} : Set ℝ)).toClm y))
        = (fun n => Finset.sum (Finset.range n)
          (fun k => (F.proj ({ts k} : Set ℝ)).toClm y)) := by
      funext n
      exact Finset.sum_congr rfl (fun k _ => proj_singleton_congr h (ts k) y)
    have hrange : (⋃ i, ({ts i} : Set ℝ)) = Set.range ts :=
      Set.iUnion_singleton_eq_range ts
    rw [hrange] at hEt hFt
    rw [hfun] at hEt
    have := tendsto_nhds_unique hFt hEt
    rw [this]
    exact hEfull y
  have hEV := proj_eq_lim_atoms E hinj V x (hEfull x)
  have hFV := proj_eq_lim_atoms F hinj V x (hFfull x)
  have hterm : (fun n => Finset.sum (Finset.range n)
        (fun k => (E.proj (V ∩ {ts k})).toClm x))
      = (fun n => Finset.sum (Finset.range n)
        (fun k => (F.proj (V ∩ {ts k})).toClm x)) := by
    funext n
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hk : ts k ∈ V
    · have : V ∩ ({ts k} : Set ℝ) = {ts k} := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨-, rfl⟩; rfl
        · rintro rfl; exact ⟨hk, rfl⟩
      rw [this]
      exact proj_singleton_congr h (ts k) x
    · have : V ∩ ({ts k} : Set ℝ) = ∅ := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, not_and]
        rintro hs rfl; exact hk hs
      rw [this, E.proj_empty, F.proj_empty]
  rw [hterm] at hEV
  exact tendsto_nhds_unique hEV hFV

private theorem proj_congr_of_subset_singleton {E F : ProjectionValuedMeasure H}
    (h : AgreeOnDyadicCells E F) {S : Set ℝ} {t : ℝ} (hS : S ⊆ {t}) (x : H) :
    (E.proj S).toClm x = (F.proj S).toClm x := by
  rcases Set.subset_singleton_iff_eq.mp hS with hEmp | hSing
  · rw [hEmp, E.proj_empty, F.proj_empty]
  · rw [hSing]; exact proj_singleton_congr h t x

theorem proj_congr_of_atomic_of_range {E F : ProjectionValuedMeasure H}
    (h : AgreeOnDyadicCells E F) {ts : ℕ → ℝ}
    (hE : (E.proj (Set.range ts)).toClm = ContinuousLinearMap.id ℂ H)
    (V : Set ℝ) (x : H) :
    (E.proj V).toClm x = (F.proj V).toClm x := by
  classical
  set A : ℕ → Set ℝ := disjointed (fun k => ({ts k} : Set ℝ)) with hA
  have hAsub : ∀ k, A k ⊆ ({ts k} : Set ℝ) := fun k => disjointed_subset _ k
  have hAdisj : Pairwise (Function.onFun Disjoint A) :=
    disjoint_disjointed (fun k => ({ts k} : Set ℝ))
  have hAunion : (⋃ k, A k) = Set.range ts := by
    rw [hA, iUnion_disjointed, Set.iUnion_singleton_eq_range]
  have hpiece : ∀ (W : Set ℝ) (k : ℕ) (y : H),
      (E.proj (W ∩ A k)).toClm y = (F.proj (W ∩ A k)).toClm y := fun W k y =>
    proj_congr_of_subset_singleton h
      (Set.inter_subset_right.trans (hAsub k)) y
  have hEfull : ∀ y : H, (E.proj (Set.range ts)).toClm y = y := by
    intro y; rw [hE]; rfl
  have hFfull : ∀ y : H, (F.proj (Set.range ts)).toClm y = y := by
    intro y
    have hEt := E.proj_iUnion_disjoint A hAdisj y
    have hFt := F.proj_iUnion_disjoint A hAdisj y
    rw [hAunion] at hEt hFt
    have hfun : (fun n => Finset.sum (Finset.range n) (fun k => (E.proj (A k)).toClm y))
        = (fun n => Finset.sum (Finset.range n) (fun k => (F.proj (A k)).toClm y)) := by
      funext n
      refine Finset.sum_congr rfl (fun k _ => ?_)
      exact proj_congr_of_subset_singleton h (hAsub k) y
    rw [hfun] at hEt
    rw [tendsto_nhds_unique hFt hEt]
    exact hEfull y
  have hlim : ∀ (G : ProjectionValuedMeasure H),
      ((G.proj (Set.range ts)).toClm x = x) →
      Filter.Tendsto (fun n => Finset.sum (Finset.range n)
        (fun k => (G.proj (V ∩ A k)).toClm x)) Filter.atTop
        (nhds ((G.proj V).toClm x)) := by
    intro G hfull
    have hdisj' : Pairwise (Function.onFun Disjoint fun k => V ∩ A k) := by
      intro i j hij
      exact (hAdisj hij).mono Set.inter_subset_right Set.inter_subset_right
    have htend := G.proj_iUnion_disjoint (fun k => V ∩ A k) hdisj' x
    rw [← Set.inter_iUnion, hAunion] at htend
    have hsplit : (G.proj (V ∩ Set.range ts)).toClm x = (G.proj V).toClm x := by
      rw [G.proj_inter]
      simp only [ContinuousLinearMap.comp_apply]
      rw [hfull]
    rwa [hsplit] at htend
  have hEV := hlim E (hEfull x)
  have hFV := hlim F (hFfull x)
  have hterm : (fun n => Finset.sum (Finset.range n)
        (fun k => (E.proj (V ∩ A k)).toClm x))
      = (fun n => Finset.sum (Finset.range n)
        (fun k => (F.proj (V ∩ A k)).toClm x)) := by
    funext n
    exact Finset.sum_congr rfl (fun k _ => hpiece V k x)
  rw [hterm] at hEV
  exact tendsto_nhds_unique hEV hFV

end ClampGradeVisibility

end PhysProof

assert_no_sorry PhysProof.dyadicCells_countable
assert_no_sorry PhysProof.stepApprox_congr_pvm
assert_no_sorry PhysProof.integralBoundedContinuous_congr_pvm
assert_no_sorry PhysProof.clampIntegral_congr_pvm
assert_no_sorry PhysProof.clampDomain_congr_pvm
assert_no_sorry PhysProof.clampedIntegralUnbounded_apply_congr_pvm
assert_no_sorry PhysProof.pvmRepresentsC_congr_pvm
assert_no_sorry PhysProof.pvmRepresentsC_blind_off_dyadicCells
assert_no_sorry PhysProof.pvmRepresentsC_not_unique_of_dyadic_twin

assert_no_sorry PhysProof.mem_dyadicCellAt
assert_no_sorry PhysProof.iInter_dyadicCellAt
assert_no_sorry PhysProof.dyadicChain_antitone
assert_no_sorry PhysProof.mem_dyadicChain
assert_no_sorry PhysProof.iInter_dyadicChain
assert_no_sorry PhysProof.proj_dyadicChain_apply_congr
assert_no_sorry PhysProof.proj_singleton_congr

assert_pure_kernel PhysProof.iInter_dyadicChain
assert_pure_kernel PhysProof.proj_singleton_congr

assert_no_sorry PhysProof.proj_congr_of_atomic
assert_pure_kernel PhysProof.proj_congr_of_atomic

assert_no_sorry PhysProof.proj_congr_of_atomic_of_range
assert_pure_kernel PhysProof.proj_congr_of_atomic_of_range

assert_pure_kernel PhysProof.pvmRepresentsC_blind_off_dyadicCells
assert_pure_kernel PhysProof.pvmRepresentsC_not_unique_of_dyadic_twin
assert_pure_kernel PhysProof.clampedIntegralUnbounded_apply_congr_pvm

assert_pure_kernel PhysProof.PVMRepresentsC
assert_pure_kernel PhysProof.ProjectionValuedMeasure.clampedIntegralUnbounded

assert_pure_kernel PhysProof.UnboundedOperator.IsSelfAdjoint
assert_pure_kernel PhysProof.HasMassGap
assert_pure_kernel PhysProof.BoundedTransformLift.RepresentsBW

assert_pure_kernel PhysProof.BoundedTransformLift.measure_ext_of_integral_resolvent_eq
assert_pure_kernel PhysProof.BoundedTransformLift.resolvent_agree
assert_pure_kernel PhysProof.BoundedTransformLift.integral_resolvent_eq_of_representsBW
assert_pure_kernel PhysProof.BoundedTransformLift.scalarPVMMeasureB_agree_of_representsBW
assert_pure_kernel PhysProof.BoundedTransformLift.scalarPVMMeasureB_Ico_agree_of_representsBW
assert_pure_kernel PhysProof.BoundedTransformLift.spectral_uniqueBW
assert_pure_kernel PhysProof.BoundedTransformLift.spectral_theoremB
