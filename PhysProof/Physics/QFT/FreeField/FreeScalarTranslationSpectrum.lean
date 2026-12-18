import PhysProof.Physics.QFT.FreeField.FreeScalarVacuumCyclicity
import PhysProof.Physics.QFT.FreeField.ScalarJointSpectralGap

/-! Free Scalar Translation Spectrum — The actual joint momentum PVM has coordinate exponentials equal to the public Fock translation operators used by the generated algebra net. -/

noncomputable section
open MeasureTheory

namespace PhysProof.FreeScalarTranslationSpectrum

open BoseFockSpace FockAntiunitary

variable (m : ℝ) (hm : 0 < m)

def momentumPVM : BorelPVM4 (ScalarFockSpace m hm) :=
  ScalarJointSpectralConstruction.pvm m

theorem massShellMeasure_eq : massShellMeasure m hm = MassShellLorentz.measure m := rfl

theorem massShellEmbed_eq (p : PauliJordan.Momentum) :
    massShellEmbed m hm p = MassShellLorentz.shell m p := by
  ext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem frequency_eq (i : Fin 4) :
    ScalarJointSpectralConstruction.frequency m i = massShellCoordinateFrequency m hm i := by
  funext p
  rw [ScalarJointSpectralConstruction.frequency, massShellCoordinateFrequency,
    massShellEmbed_eq]

theorem oneParticle_coordinate_eq_phase (i : Fin 4) (t : ℝ) :
    oneParticleTranslation m hm (Pi.single i t) =
      SymmetricL2Realization.phaseIsometry (MassShellLorentz.measure m)
        (ScalarJointSpectralConstruction.frequency m i)
        (ScalarJointSpectralConstruction.measurable_frequency m i) t := by
  apply LinearIsometry.ext
  intro u
  change (oneParticleTranslation m hm (Pi.single i t)).toContinuousLinearMap u = _
  rw [oneParticleTranslation_coordinate]
  change UnboundedOperator.phaseL2 (massShellCoordinateFrequency m hm i)
    (massShellCoordinateFrequency_measurable m hm i) t u =
    UnboundedOperator.phaseL2 (ScalarJointSpectralConstruction.frequency m i)
      (ScalarJointSpectralConstruction.measurable_frequency m i) t u
  simp only [frequency_eq m hm i]

theorem poincareOneParticle_translation (a : MinkowskiSpace) :
    poincareOneParticle m hm (a, (1 : SL2C)) = oneParticleTranslation m hm a := by
  have he : (poincareOneParticle m hm (a, (1 : SL2C))).toContinuousLinearMap =
      (oneParticleTranslation m hm a).toContinuousLinearMap := by
    apply massShellRestriction_ext
    intro f
    exact (poincareOneParticle_restriction m hm (a, (1 : SL2C)) f).trans
      (oneParticleTranslation_restriction m hm a f).symm
  exact LinearIsometry.ext (fun u => DFunLike.congr_fun he u)

theorem poincare_translation (a : MinkowskiSpace) :
    poincare m hm (a, (1 : SL2C)) = translation m hm a := by
  unfold poincare translation
  rw [poincareOneParticle_translation]

theorem coordinate_expOp_eq_translation (i : Fin 4) (t : ℝ) :
    ((momentumPVM m hm).marginalPVMB i).expOp t =
      translation m hm (Pi.single i t) := by
  have he := ScalarJointSpectralConstruction.expOp_eq_secondQuantization m i t
  have hq := congrArg (secondQuantization (OneParticleSpace m hm))
    (oneParticle_coordinate_eq_phase m hm i t)
  exact he.trans hq.symm

theorem coordinate_expOp_eq_poincare (i : Fin 4) (t : ℝ) :
    ((momentumPVM m hm).marginalPVMB i).expOp t =
      poincare m hm ((Pi.single i t : MinkowskiSpace), (1 : SL2C)) := by
  rw [coordinate_expOp_eq_translation, poincare_translation]

theorem coordinate_expOp_eq_net (i : Fin 4) (t : ℝ) (Ψ : ScalarFockSpace m hm) :
    ((momentumPVM m hm).marginalPVMB i).expOp t Ψ =
      FreeScalarLocalAlgebras.poincareFockEquiv m hm
        ((Pi.single i t : MinkowskiSpace), (1 : SL2C)) Ψ := by
  rw [coordinate_expOp_eq_poincare]
  rfl

theorem conjugate_coordinate_expOp (i : Fin 4) (t : ℝ) (Ψ : ScalarFockSpace m hm) :
    (FockAntiunitary.massShell m hm).toFun
      (((momentumPVM m hm).marginalPVMB i).expOp t Ψ) =
      ((momentumPVM m hm).marginalPVMB i).expOp (-t)
        ((FockAntiunitary.massShell m hm).toFun Ψ) := by
  rw [coordinate_expOp_eq_translation, coordinate_expOp_eq_translation]
  have ha : -(Pi.single i t : MinkowskiSpace) = Pi.single i (-t) := by
    ext j
    by_cases hj : j = i <;> simp [Pi.single_apply, hj]
  simpa only [ha] using massShell_translation m hm (Pi.single i t) Ψ

theorem forwardCone_support (S : Set (Fin 4 → ℝ)) (hS : MeasurableSet S)
    (hcone : S ⊆ forwardLightConeᶜ) :
    (momentumPVM m hm).proj S hS = OrthogonalProjection.zero :=
  ScalarJointSpectralConstruction.pvm_support m S hS hcone

theorem energy_hasGap : ((momentumPVM m hm).marginalPVMB 0).HasGap (2 * Real.pi * m) := by
  obtain ⟨f, hf⟩ := massShellRestriction_nonzero m hm
  exact ScalarJointSpectralGap.hasGap_of_oneParticle_ne_zero m hm
    (massShellRestriction m hm f) hf

theorem above_threshold_ne_zero :
    ((momentumPVM m hm).marginalPVMB 0).proj (Set.Ici (2 * Real.pi * m))
      measurableSet_Ici ≠ OrthogonalProjection.zero :=
  (energy_hasGap m hm).2.2

theorem full_projection_ne_zero :
    (momentumPVM m hm).proj Set.univ MeasurableSet.univ ≠ OrthogonalProjection.zero :=
  ScalarJointSpectralConstruction.pvm_univ_ne_zero m

theorem vacuum_control :
    ‖vacuum (OneParticleSpace m hm)‖ = 1 ∧
    (∀ (i : Fin 4) (t : ℝ), ((momentumPVM m hm).marginalPVMB i).expOp t
      (vacuum (OneParticleSpace m hm)) = vacuum (OneParticleSpace m hm)) ∧
    (((momentumPVM m hm).marginalPVMB 0).proj (Set.Ici (2 * Real.pi * m))
      measurableSet_Ici).toClm (vacuum (OneParticleSpace m hm)) = 0 := by
  refine ⟨vacuum_norm _, ?_, ScalarJointSpectralGap.above_threshold_vacuum m hm⟩
  intro i t
  rw [coordinate_expOp_eq_translation]
  exact secondQuantization_vacuum _ _

theorem temporal_oneParticle_control :
    ∃ h : SchwartzMap PauliJordan.Momentum ℂ,
      HasCompactSupport (h : PauliJordan.Momentum → ℂ) ∧ h 0 = 1 ∧
      let u : OneParticleSpace m hm := (h.memLp 2 (by norm_num) (massShellMeasure m hm)).toLp h
      u ≠ 0 ∧ oneParticleTranslation m hm (Pi.single 0 (1 / (2 * m))) u ≠ u := by
  obtain ⟨h, hs, h0, hu, _⟩ := MassShellConjugation.compact_imaginary_control m hm
  let u : OneParticleSpace m hm := (h.memLp 2 (by norm_num) (massShellMeasure m hm)).toLp h
  refine ⟨h, hs, h0, hu, ?_⟩
  intro he
  have he' : MassShellConjugation.coordinateTranslation m hm 0 (1 / (2 * m)) u = u := by
    rw [← oneParticleTranslation_coordinate]
    exact he
  have hu' := (h.memLp 2 (by norm_num) (massShellMeasure m hm)).coeFn_toLp
  let phase : PauliJordan.Momentum → ℂ := fun p =>
    Complex.exp (Complex.I * (((1 / (2 * m)) *
      (2 * Real.pi * massShellEmbed m hm p 0) : ℝ) : ℂ))
  have hae : (fun p => phase p * h p) =ᵐ[massShellMeasure m hm] h := by
    have hp := MassShellConjugation.coordinateTranslation_coeFn m hm 0 (1 / (2 * m)) u
    rw [he'] at hp
    filter_upwards [hp, hu'] with p hp hu
    rw [hu] at hp
    exact hp.symm
  have hc : Continuous (fun p => phase p * h p) := by
    have hf : Continuous (fun p : PauliJordan.Momentum => massShellEmbed m hm p 0) :=
      (onShellEnergy_contDiff m hm).continuous
    have hp : Continuous phase :=
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_const.mul hf))))
    exact hp.mul h.continuous
  have hz := congrFun ((Continuous.ae_eq_iff_eq (massShellMeasure m hm)
    hc h.continuous).mp hae) 0
  have he0 : massShellEmbed m hm (0 : PauliJordan.Momentum) 0 = m :=
    onShellEnergy_zero m hm
  have hπ : (1 / (2 * m)) * (2 * Real.pi * m) = Real.pi := by
    field_simp [ne_of_gt hm]
  have hphase : phase 0 = -1 := by
    dsimp [phase]
    rw [he0, hπ, mul_comm Complex.I, Complex.exp_pi_mul_I]
  rw [hphase, h0] at hz
  norm_num at hz

theorem temporal_motion_control :
    0 < 1 / (2 * m) ∧ ∃ Ψ : ScalarFockSpace m hm,
      Ψ ≠ 0 ∧ Ψ ∈ finiteParticle (OneParticleSpace m hm) ∧
      poincare m hm ((Pi.single 0 (1 / (2 * m)) : MinkowskiSpace), (1 : SL2C)) Ψ ≠ Ψ ∧
      ((momentumPVM m hm).marginalPVMB 0).expOp (1 / (2 * m)) Ψ ≠ Ψ := by
  refine ⟨by positivity, ?_⟩
  obtain ⟨h, _, _, hu, hmove⟩ := temporal_oneParticle_control m hm
  let u : OneParticleSpace m hm := (h.memLp 2 (by norm_num) (massShellMeasure m hm)).toLp h
  let Ψ : ScalarFockSpace m hm := oneParticleEmbedding (OneParticleSpace m hm) u
  have hΨ : Ψ ≠ 0 := by
    intro hz
    exact hu ((oneParticleEmbedding (OneParticleSpace m hm)).injective
      (hz.trans (map_zero _).symm))
  have hpublic : poincare m hm
      ((Pi.single 0 (1 / (2 * m)) : MinkowskiSpace), (1 : SL2C)) Ψ ≠ Ψ := by
    rw [poincare_translation]
    intro he
    change translation m hm _ (oneParticleEmbedding _ u) = oneParticleEmbedding _ u at he
    rw [translation_oneParticle] at he
    exact hmove ((oneParticleEmbedding _).injective he)
  refine ⟨Ψ, hΨ, pureFock_mem_finiteParticle _ _ _, hpublic, ?_⟩
  rwa [coordinate_expOp_eq_poincare]

example : ((momentumPVM 1 one_pos).marginalPVMB 0).HasGap (2 * Real.pi) := by
  simpa using energy_hasGap 1 one_pos

assert_pure_kernel momentumPVM
assert_pure_kernel massShellMeasure_eq
assert_pure_kernel massShellEmbed_eq
assert_pure_kernel frequency_eq
assert_pure_kernel oneParticle_coordinate_eq_phase
assert_pure_kernel poincareOneParticle_translation
assert_pure_kernel poincare_translation
assert_pure_kernel coordinate_expOp_eq_translation
assert_pure_kernel coordinate_expOp_eq_poincare
assert_pure_kernel coordinate_expOp_eq_net
assert_pure_kernel conjugate_coordinate_expOp
assert_pure_kernel forwardCone_support
assert_pure_kernel energy_hasGap
assert_pure_kernel above_threshold_ne_zero
assert_pure_kernel full_projection_ne_zero
assert_pure_kernel vacuum_control
assert_pure_kernel temporal_oneParticle_control
assert_pure_kernel temporal_motion_control

end PhysProof.FreeScalarTranslationSpectrum
