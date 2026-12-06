import PhysProof.Physics.QFT.FreeField.FockAntiunitaryCovariance

/-! Actual spacetime translation reversal — The constructed mass-shell antiunitary reverses arbitrary real spacetime translations. -/

noncomputable section
open scoped ComplexConjugate

namespace PhysProof.FockAntiunitary

open BoseFockSpace

theorem reflect_translation (a : MinkowskiSpace) (f : SchwartzSpace4) :
    PauliJordan.reflect (poincareActTestFn (a, (1 : SL2C)) f) =
      poincareActTestFn (-a, (1 : SL2C)) (PauliJordan.reflect f) := by
  ext x
  simp only [PauliJordan.reflect_apply, poincareActTestFn_translation_apply]
  congr 1
  ext i
  simp
  abel

def translationFrequency (m : ℝ) (hm : 0 < m) (a : MinkowskiSpace)
    (p : PauliJordan.Momentum) : ℝ :=
  2 * Real.pi * inner ℝ (WithLp.toLp 2 a) (massShellEmbed m hm p)

private theorem translationFrequency_measurable (m : ℝ) (hm : 0 < m)
    (a : MinkowskiSpace) : Measurable (translationFrequency m hm a) := by
  unfold translationFrequency
  exact (continuous_const.mul (continuous_const.inner
    (massShellEmbed_continuous m hm))).measurable

def oneParticleTranslation (m : ℝ) (hm : 0 < m) (a : MinkowskiSpace) :
    OneParticleSpace m hm →ₗᵢ[ℂ] OneParticleSpace m hm where
  toLinearMap := (UnboundedOperator.phaseL2 (translationFrequency m hm a)
    (translationFrequency_measurable m hm a) 1).toLinearMap
  norm_map' u := UnboundedOperator.phaseL2_norm _ _ 1 u

theorem oneParticleTranslation_restriction (m : ℝ) (hm : 0 < m) (a : MinkowskiSpace)
    (f : SchwartzSpace4) :
    oneParticleTranslation m hm a (massShellRestriction m hm f) =
      massShellRestriction m hm (poincareActTestFn (a, (1 : SL2C)) f) := by
  let u : MeasureTheory.Lp ℂ 2 (massShellMeasure m hm) := massShellRestriction m hm f
  let v : MeasureTheory.Lp ℂ 2 (massShellMeasure m hm) :=
    massShellRestriction m hm (poincareActTestFn (a, (1 : SL2C)) f)
  change UnboundedOperator.phaseL2 (translationFrequency m hm a)
    (translationFrequency_measurable m hm a) 1 u = v
  symm
  apply UnboundedOperator.eq_phaseL2_of_ae
  filter_upwards [(massShellRestrictionFn_memLp m hm
      (poincareActTestFn (a, (1 : SL2C)) f)).coeFn_toLp,
    (massShellRestrictionFn_memLp m hm f).coeFn_toLp] with p hv hu
  change v p = massShellRestrictionFn m hm (poincareActTestFn (a, (1 : SL2C)) f) p at hv
  change u p = massShellRestrictionFn m hm f p at hu
  rw [hv, hu]
  have hFourier (q : SchwartzSpace4) (z : EuclideanSpace ℝ (Fin 4)) :
      FourierTransform.fourierInv (toComplexSchwartz q) z =
        FourierTransform.fourierInv (fun x => (q x : ℂ)) z :=
    congrFun (SchwartzMap.fourierInv_coe (toComplexSchwartz q)) z
  unfold massShellRestrictionFn
  rw [hFourier, PoincareFourierAction.fourierInv_translation, hFourier]
  congr 1
  simp only [UnboundedOperator.phaseSymbol, translationFrequency, one_mul, mul_comm]

theorem oneParticleTranslation_coordinate (m : ℝ) (hm : 0 < m) (μ : Fin 4) (t : ℝ) :
    (oneParticleTranslation m hm (Pi.single μ t)).toContinuousLinearMap =
      MassShellConjugation.coordinateTranslation m hm μ t := by
  apply massShellRestriction_ext
  intro f
  exact (oneParticleTranslation_restriction m hm (Pi.single μ t) f).trans
    (MassShellConjugation.coordinateTranslation_restriction m hm μ t f).symm

theorem conjugate_oneParticle_translation (m : ℝ) (hm : 0 < m) (a : MinkowskiSpace)
    (u : OneParticleSpace m hm) :
    MassShellConjugation.conjugate m hm (oneParticleTranslation m hm a u) =
      oneParticleTranslation m hm (-a) (MassShellConjugation.conjugate m hm u) := by
  let A := (MassShellConjugation.conjugate m hm).comp
    (oneParticleTranslation m hm a).toContinuousLinearMap
  let B := (oneParticleTranslation m hm (-a)).toContinuousLinearMap.comp
    (MassShellConjugation.conjugate m hm)
  have he : A = B := by
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr (massShellRestriction_dense_span m hm))
    rintro _ ⟨f, rfl⟩
    change MassShellConjugation.conjugate m hm
      (oneParticleTranslation m hm a (massShellRestriction m hm f)) =
        oneParticleTranslation m hm (-a)
          (MassShellConjugation.conjugate m hm (massShellRestriction m hm f))
    rw [oneParticleTranslation_restriction, MassShellConjugation.conjugate_restriction,
      MassShellConjugation.conjugate_restriction, oneParticleTranslation_restriction,
      reflect_translation]
  exact DFunLike.congr_fun he u

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem lift_secondQuantization (Θ : AntiunitaryInvolution H) (U V : H →ₗᵢ[ℂ] H)
    (hUV : ∀ u, Θ.toFun (U u) = V (Θ.toFun u)) (x : BoseFockSpace H) :
    lift H Θ (secondQuantization H U x) = secondQuantization H V (lift H Θ x) := by
  let A := (lift H Θ).comp (secondQuantization H U)
  let B := (secondQuantization H V).comp (lift H Θ)
  have hd := FockIsometricIntertwiner.dense_pureSpan H Set.univ
    (by simpa only [Submodule.span_univ, Submodule.top_coe] using
      (dense_univ : Dense (Set.univ : Set H)))
  have he : A = B := by
    apply DFunLike.ext
    exact congrFun (Continuous.ext_on hd A.continuous B.continuous
      (LinearMap.eqOn_span' (f := A.toLinearMap) (g := B.toLinearMap)
        (by
          rintro y ⟨n, v, _, rfl⟩
          change lift H Θ (secondQuantization H U (pureFock H n v)) =
            secondQuantization H V (lift H Θ (pureFock H n v))
          simp only [secondQuantization_pureFock, lift_pureFock, hUV])))
  exact DFunLike.congr_fun he x

def translation (m : ℝ) (hm : 0 < m) (a : MinkowskiSpace) :
    ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm :=
  secondQuantization (OneParticleSpace m hm) (oneParticleTranslation m hm a)

theorem massShell_translation (m : ℝ) (hm : 0 < m) (a : MinkowskiSpace)
    (x : ScalarFockSpace m hm) :
    (massShell m hm).toFun (translation m hm a x) =
      translation m hm (-a) ((massShell m hm).toFun x) :=
  lift_secondQuantization _ _ _ _ (conjugate_oneParticle_translation m hm a) x

theorem translation_oneParticle (m : ℝ) (hm : 0 < m) (a : MinkowskiSpace)
    (u : OneParticleSpace m hm) :
    translation m hm a (oneParticleEmbedding (OneParticleSpace m hm) u) =
      oneParticleEmbedding (OneParticleSpace m hm) (oneParticleTranslation m hm a u) := by
  change secondQuantization _ _ (pureFock _ 1 (fun _ => u)) =
    pureFock _ 1 (fun _ => oneParticleTranslation m hm a u)
  exact secondQuantization_pureFock _ _ 1 _

theorem spatial_translation_nonidentity_control (m : ℝ) (hm : 0 < m) :
    ∃ f : SchwartzSpace4, ∃ t : ℝ,
      let u := massShellRestriction m hm f
      let x := oneParticleEmbedding (OneParticleSpace m hm) u
      u ≠ 0 ∧ x ≠ 0 ∧ ‖x‖ = ‖u‖ ∧ x ∈ scalarFPDomain m hm ∧
        translation m hm (Pi.single 1 t) x ≠ x := by
  obtain ⟨f, hf⟩ := massShellRestriction_nonzero m hm
  have hmove : ∃ t : ℝ,
      oneParticleTranslation m hm (Pi.single 1 t)
        (massShellRestriction m hm f) ≠ massShellRestriction m hm f := by
    by_contra! hall
    have hlim := massShellRestriction_spatialTranslation_weakMixing m hm 0 f f
    have hconst : (fun t : ℝ => inner ℂ (massShellRestriction m hm f)
        (massShellRestriction m hm (poincareActTestFn ((Pi.single 1 t : MinkowskiSpace), 1) f))) =
        (fun _ : ℝ => inner ℂ (massShellRestriction m hm f) (massShellRestriction m hm f)) := by
      funext t
      rw [← oneParticleTranslation_restriction, hall t]
    change Filter.Tendsto (fun t : ℝ => inner ℂ (massShellRestriction m hm f)
      (massShellRestriction m hm (poincareActTestFn ((Pi.single 1 t : MinkowskiSpace), 1) f)))
      Filter.atTop (nhds 0) at hlim
    rw [hconst] at hlim
    have hz : inner ℂ (massShellRestriction m hm f) (massShellRestriction m hm f) = 0 :=
      tendsto_nhds_unique tendsto_const_nhds hlim
    exact hf (inner_self_eq_zero.mp hz)
  obtain ⟨t, ht⟩ := hmove
  let u := massShellRestriction m hm f
  let x := oneParticleEmbedding (OneParticleSpace m hm) u
  have hx : x ≠ 0 := by
    intro hz
    exact hf ((oneParticleEmbedding (OneParticleSpace m hm)).injective
      (hz.trans (map_zero _).symm))
  refine ⟨f, t, hf, hx, (oneParticleEmbedding _).norm_map u,
    pureFock_mem_finiteParticle _ _ _, ?_⟩
  intro heq
  change translation m hm (Pi.single 1 t) (oneParticleEmbedding _ u) =
    oneParticleEmbedding _ u at heq
  rw [translation_oneParticle] at heq
  exact ht ((oneParticleEmbedding _).injective heq)

example (a : MinkowskiSpace) (x : ScalarFockSpace 1 one_pos) :
    (massShell 1 one_pos).toFun (translation 1 one_pos a x) =
      translation 1 one_pos (-a) ((massShell 1 one_pos).toFun x) :=
  massShell_translation 1 one_pos a x

assert_pure_kernel reflect_translation
assert_pure_kernel translationFrequency
assert_pure_kernel oneParticleTranslation
assert_pure_kernel oneParticleTranslation_restriction
assert_pure_kernel oneParticleTranslation_coordinate
assert_pure_kernel conjugate_oneParticle_translation
assert_pure_kernel lift_secondQuantization
assert_pure_kernel translation
assert_pure_kernel massShell_translation
assert_pure_kernel translation_oneParticle
assert_pure_kernel spatial_translation_nonidentity_control

end PhysProof.FockAntiunitary
