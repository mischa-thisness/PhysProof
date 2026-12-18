import PhysProof.Physics.QFT.FreeField.ScalarMassShell
import PhysProof.Physics.QFT.FreeField.PauliJordanCausalSupport
import PhysProof.Physics.QFT.FreeField.ScalarJointSpectralConstruction
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import PhysProof.Physics.QFT.FreeField.FockSpace
import PhysProof.Physics.QFT.FreeField.FockCyclicity
import PhysProof.Physics.QFT.FreeField.FockImplementerRigidity
import PhysProof.Physics.QFT.FreeField.FockIsometricIntertwiner
import PhysProof.Physics.QFT.FreeField.FockStrongContinuity
import PhysProof.Physics.QFT.FreeField.FockWeakMixing
import PhysProof.Physics.QFT.FreeField.FockSecondQuantization
import PhysProof.Physics.QFT.FreeField.MassShellLorentz
import PhysProof.Physics.QFT.FreeField.PoincareFourierAction
import PhysProof.Analysis.UnboundedOperator.WeightedPhaseWeakMixing
import PhysProof.Analysis.UnboundedOperator.PhaseMultiplicationOnL2
import PhysProof.Physics.QFT.FreeField.PoincareActionLaw
import PhysProof.Analysis.UnboundedOperator.CyclicCovariance
import PhysProof.Physics.QFT.Axioms.WightmanAxioms
import PhysProof.Foundations.PhysicalConstants
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Util.AssertNotAxiom
import PhysProof.Linter
import PhysProof.Analysis.UnboundedOperator.ClampedIntegral
import PhysProof.Analysis.SpectralTheory.BorelSpectralMeasure
import PhysProof.Analysis.Distribution.GraphRestrictionDensity

/-! Free Scalar Field — Free massive scalar field as an inhabitant of the repo's WightmanTheory structure with no project axiom: every field of that structure. -/

namespace PhysProof

private theorem freeScalarField_separable_axiom (m : ℝ) (hm : 0 < m) :
    TopologicalSpace.SeparableSpace (ScalarFockSpace m hm) :=
  inferInstanceAs (TopologicalSpace.SeparableSpace (BoseFockSpace (OneParticleSpace m hm)))

example (m : ℝ) (hm : 0 < m) :
    @TopologicalSpace.SeparableSpace (ScalarFockSpace m hm)
      (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
        (@SeminormedAddCommGroup.toPseudoMetricSpace _
          (@NormedAddCommGroup.toSeminormedAddCommGroup _ inferInstance)))) :=
  freeScalarField_separable_axiom m hm
assert_no_sorry freeScalarField_separable_axiom
assert_pure_kernel freeScalarField_separable_axiom

private theorem massShellEmbed_eq_independentShell (m : ℝ) (hm : 0 < m) :
    massShellEmbed m hm = MassShellLorentz.shell m := by
  funext p
  ext i
  exact Fin.cases rfl (fun _ => rfl) i

private noncomputable def scalarPoincareShellMap (m : ℝ) (g : PoincareCover) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  MassShellLorentz.shellMap m (MassShellLorentz.transposeLorentz (sl2c_to_lorentz g.2))

private theorem scalarPoincareShellMap_measurePreserving (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) :
    MeasureTheory.MeasurePreserving (scalarPoincareShellMap m g)
      (massShellMeasure m hm) (massShellMeasure m hm) :=
  MassShellLorentz.measurePreserving_shellMap m hm
    (MassShellLorentz.transposeLorentz (sl2c_to_lorentz g.2))

private theorem massShellEmbed_scalarPoincareShellMap (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (p : EuclideanSpace ℝ (Fin 3)) :
    massShellEmbed m hm (scalarPoincareShellMap m g p) =
      WithLp.toLp 2 ((sl2c_to_lorentz g.2).val.transpose.mulVec
        (WithLp.ofLp (massShellEmbed m hm p))) := by
  rw [massShellEmbed_eq_independentShell]
  exact MassShellLorentz.shell_shellMap m hm
    (MassShellLorentz.transposeLorentz (sl2c_to_lorentz g.2)) p

private noncomputable def scalarPoincareFrequency (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  2 * Real.pi * inner ℝ (WithLp.toLp 2 g.1) (massShellEmbed m hm p)

private theorem scalarPoincareFrequency_measurable (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) : Measurable (scalarPoincareFrequency m hm g) := by
  unfold scalarPoincareFrequency
  exact (continuous_const.mul (continuous_const.inner
    (massShellEmbed_continuous m hm))).measurable

private noncomputable def scalarOneParticlePoincare (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) : OneParticleSpace m hm →ₗᵢ[ℂ] OneParticleSpace m hm where
  toLinearMap :=
    (UnboundedOperator.phaseL2 (scalarPoincareFrequency m hm g)
      (scalarPoincareFrequency_measurable m hm g) 1).toLinearMap.comp
      (MeasureTheory.Lp.compMeasurePreservingₗ ℂ (scalarPoincareShellMap m g)
        (scalarPoincareShellMap_measurePreserving m hm g))
  norm_map' f := by
    change ‖UnboundedOperator.phaseL2 (scalarPoincareFrequency m hm g)
      (scalarPoincareFrequency_measurable m hm g) 1
        (MeasureTheory.Lp.compMeasurePreserving (scalarPoincareShellMap m g)
          (scalarPoincareShellMap_measurePreserving m hm g) f)‖ = ‖f‖
    rw [UnboundedOperator.phaseL2_norm]
    exact MeasureTheory.Lp.norm_compMeasurePreserving
      (f : MeasureTheory.Lp ℂ 2 (massShellMeasure m hm))
      (scalarPoincareShellMap_measurePreserving m hm g)

private theorem massShellRestrictionFn_poincare (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (f : SchwartzSpace4) (p : EuclideanSpace ℝ (Fin 3)) :
    massShellRestrictionFn m hm (poincareActTestFn g f) p =
      UnboundedOperator.phaseSymbol (scalarPoincareFrequency m hm g) 1 p *
        massShellRestrictionFn m hm f (scalarPoincareShellMap m g p) := by
  have hFourier (q : SchwartzSpace4) (z : EuclideanSpace ℝ (Fin 4)) :
      FourierTransform.fourierInv (toComplexSchwartz q) z =
        FourierTransform.fourierInv (fun x => (q x : ℂ)) z :=
    congrFun (SchwartzMap.fourierInv_coe (toComplexSchwartz q)) z
  unfold massShellRestrictionFn
  rw [hFourier, PoincareFourierAction.fourierInv_poincareActTestFn, hFourier,
    massShellEmbed_scalarPoincareShellMap]
  congr 1
  simp only [UnboundedOperator.phaseSymbol, scalarPoincareFrequency, one_mul, mul_comm]

private theorem scalarOneParticlePoincare_restriction (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (f : SchwartzSpace4) :
    scalarOneParticlePoincare m hm g (massShellRestriction m hm f) =
      massShellRestriction m hm (poincareActTestFn g f) := by
  let φ := scalarPoincareShellMap m g
  have hφ := scalarPoincareShellMap_measurePreserving m hm g
  let u : MeasureTheory.Lp ℂ 2 (massShellMeasure m hm) := massShellRestriction m hm f
  let v : MeasureTheory.Lp ℂ 2 (massShellMeasure m hm) :=
    massShellRestriction m hm (poincareActTestFn g f)
  change UnboundedOperator.phaseL2 (scalarPoincareFrequency m hm g)
    (scalarPoincareFrequency_measurable m hm g) 1
      (MeasureTheory.Lp.compMeasurePreserving φ hφ u) = v
  symm
  apply UnboundedOperator.eq_phaseL2_of_ae
  have hu : u =ᵐ[massShellMeasure m hm] massShellRestrictionFn m hm f :=
    (massShellRestrictionFn_memLp m hm f).coeFn_toLp
  have hv : v =ᵐ[massShellMeasure m hm]
      massShellRestrictionFn m hm (poincareActTestFn g f) :=
    (massShellRestrictionFn_memLp m hm (poincareActTestFn g f)).coeFn_toLp
  have hpull := MeasureTheory.Lp.coeFn_compMeasurePreserving u hφ
  have huφ := hφ.quasiMeasurePreserving.ae_eq_comp hu
  filter_upwards [hv, hpull, huφ] with p hvp hpp hup
  rw [hvp, hpp, hup]
  exact massShellRestrictionFn_poincare m hm g f p

assert_pure_kernel scalarPoincareShellMap_measurePreserving
assert_pure_kernel scalarOneParticlePoincare
assert_pure_kernel massShellRestrictionFn_poincare
assert_pure_kernel scalarOneParticlePoincare_restriction

private noncomputable def freeScalarField_poincareRep_axiom (m : ℝ) (hm : 0 < m) :
    PoincareCover → (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) :=
  fun g => BoseFockSpace.secondQuantization (OneParticleSpace m hm)
    (scalarOneParticlePoincare m hm g)

private theorem freeScalarField_vacuum_invariant_axiom (m : ℝ) (hm : 0 < m) :
    ∀ (g : PoincareCover),
      freeScalarField_poincareRep_axiom m hm g
        (BoseFockSpace.vacuum (OneParticleSpace m hm)) =
      BoseFockSpace.vacuum (OneParticleSpace m hm) := by
  intro g
  exact BoseFockSpace.secondQuantization_vacuum (OneParticleSpace m hm)
    (scalarOneParticlePoincare m hm g)

assert_pure_kernel freeScalarField_poincareRep_axiom
assert_pure_kernel freeScalarField_vacuum_invariant_axiom

theorem segalFieldFn_map_add (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    {x y : ScalarFockSpace m hm}
    (hx : x ∈ scalarFPDomain m hm) (hy : y ∈ scalarFPDomain m hm) :
    segalFieldFn m hm f (x + y) = segalFieldFn m hm f x + segalFieldFn m hm f y := by
  unfold segalFieldFn
  have h1 := BoseFockSpace.annihilation_add_of_finite (OneParticleSpace m hm)
    (massShellRestriction m hm f) hx hy
  have h2 := BoseFockSpace.creation_add_of_finite (OneParticleSpace m hm)
    (massShellRestriction m hm f) hx hy
  exact (congrArg₂ (· + ·) h1 h2).trans (add_add_add_comm _ _ _ _)

private lemma memℓp_two_smul_iff {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℂ (E i)] {g : ∀ i, E i} {c : ℂ} (hc : c ≠ 0) :
    Memℓp (c • g) 2 ↔ Memℓp g 2 := by
  refine ⟨fun h => ?_, fun h => h.const_smul c⟩
  have := h.const_smul c⁻¹
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

private lemma creation_smul_full {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [CompleteSpace h] (g : h) (c : ℂ) (Ψ : BoseFockSpace h) :
    BoseFockSpace.creation h g (c • Ψ) = c • BoseFockSpace.creation h g Ψ := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul, zero_smul, BoseFockSpace.creation_zero]
  · have hcomp : (fun n : ℕ => match n with
        | 0 => (0 : BosonNParticleSpace h 0)
        | k + 1 => BoseFockSpace.creationH h g k ((c • Ψ).1 k)) =
        c • ((fun n : ℕ => match n with
        | 0 => (0 : BosonNParticleSpace h 0)
        | k + 1 => BoseFockSpace.creationH h g k (Ψ.1 k)) :
          (n : ℕ) → BosonNParticleSpace h n) := by
      funext n
      match n with
      | 0 => change (0 : BosonNParticleSpace h 0) = c • (0 : BosonNParticleSpace h 0); rw [smul_zero]
      | k + 1 =>
        change BoseFockSpace.creationH h g k (c • Ψ.1 k) =
          c • BoseFockSpace.creationH h g k (Ψ.1 k)
        exact map_smul _ c _
    have hiff : Memℓp (fun n : ℕ => match n with
        | 0 => (0 : BosonNParticleSpace h 0)
        | k + 1 => BoseFockSpace.creationH h g k ((c • Ψ).1 k)) 2 ↔
        Memℓp (fun n : ℕ => match n with
        | 0 => (0 : BosonNParticleSpace h 0)
        | k + 1 => BoseFockSpace.creationH h g k (Ψ.1 k)) 2 := by
      rw [hcomp]; exact memℓp_two_smul_iff hc
    by_cases h2 : Memℓp (fun n : ℕ => match n with
        | 0 => (0 : BosonNParticleSpace h 0)
        | k + 1 => BoseFockSpace.creationH h g k (Ψ.1 k)) 2
    · have hleft : BoseFockSpace.creation h g (c • Ψ) = ⟨_, hiff.mpr h2⟩ :=
        dif_pos (hiff.mpr h2)
      have hright : BoseFockSpace.creation h g Ψ = ⟨_, h2⟩ := dif_pos h2
      rw [hleft, hright]
      apply lp.ext
      exact hcomp
    · have hleft : BoseFockSpace.creation h g (c • Ψ) = 0 := dif_neg (mt hiff.mp h2)
      have hright : BoseFockSpace.creation h g Ψ = 0 := dif_neg h2
      rw [hleft, hright, smul_zero]

private lemma annihilation_smul_full {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [CompleteSpace h] (g : h) (c : ℂ) (Ψ : BoseFockSpace h) :
    BoseFockSpace.annihilation h g (c • Ψ) = c • BoseFockSpace.annihilation h g Ψ := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul, zero_smul, BoseFockSpace.annihilation_zero]
  · have hcomp : (fun n : ℕ => BoseFockSpace.annihilationH h g n ((c • Ψ).1 (n + 1))) =
        c • (fun n : ℕ => BoseFockSpace.annihilationH h g n (Ψ.1 (n + 1))) := by
      funext n
      change BoseFockSpace.annihilationH h g n (c • Ψ.1 (n + 1)) =
        c • BoseFockSpace.annihilationH h g n (Ψ.1 (n + 1))
      exact map_smul _ c _
    have hiff : Memℓp (fun n : ℕ => BoseFockSpace.annihilationH h g n ((c • Ψ).1 (n + 1))) 2 ↔
        Memℓp (fun n : ℕ => BoseFockSpace.annihilationH h g n (Ψ.1 (n + 1))) 2 := by
      rw [hcomp]; exact memℓp_two_smul_iff hc
    by_cases h2 : Memℓp
        (fun n : ℕ => BoseFockSpace.annihilationH h g n (Ψ.1 (n + 1))) 2
    · have hleft : BoseFockSpace.annihilation h g (c • Ψ) = ⟨_, hiff.mpr h2⟩ :=
        dif_pos (hiff.mpr h2)
      have hright : BoseFockSpace.annihilation h g Ψ = ⟨_, h2⟩ := dif_pos h2
      rw [hleft, hright]
      apply lp.ext
      exact hcomp
    · have hleft : BoseFockSpace.annihilation h g (c • Ψ) = 0 := dif_neg (mt hiff.mp h2)
      have hright : BoseFockSpace.annihilation h g Ψ = 0 := dif_neg h2
      rw [hleft, hright, smul_zero]

private lemma segalFieldFn_smul (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (c : ℂ)
    (Ψ : ScalarFockSpace m hm) :
    segalFieldFn m hm f (c • Ψ) = c • segalFieldFn m hm f Ψ := by
  unfold segalFieldFn
  have h1 := annihilation_smul_full (h := OneParticleSpace m hm) (massShellRestriction m hm f) c Ψ
  have h2 := creation_smul_full (h := OneParticleSpace m hm) (massShellRestriction m hm f) c Ψ
  exact (congrArg₂ (· + ·) h1 h2).trans (smul_add c _ _).symm

private theorem freeScalarField_fieldMap_map_smul_axiom (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) :
    ∀ (c : ℂ) (x : (⊤ : Submodule ℂ (ScalarFockSpace m hm))),
      (⟨segalFieldFn m hm f ((c • x).val), Submodule.mem_top⟩ :
        (⊤ : Submodule ℂ (ScalarFockSpace m hm))) =
      (RingHom.id ℂ) c • ⟨segalFieldFn m hm f x.val, Submodule.mem_top⟩ := by
  intro c x
  apply Subtype.ext
  change segalFieldFn m hm f (c • x.val) = c • segalFieldFn m hm f x.val
  exact segalFieldFn_smul m hm f c x.val

private theorem freeScalarField_covariance_axiom (m : ℝ) (hm : 0 < m) :
    ∀ (g : PoincareCover) (_α : Unit) (f : SchwartzSpace4)
      (x : ScalarFockSpace m hm), x ∈ scalarFPDomain m hm →
      freeScalarField_poincareRep_axiom m hm g (segalFieldFn m hm f x) =
      ∑ _β : Unit, (1 : ℂ) •
        segalFieldFn m hm (poincareActTestFn g f)
          (freeScalarField_poincareRep_axiom m hm g x) := by
  intro g _α f x hx
  have he := BoseFockSpace.secondQuantization_segalField (OneParticleSpace m hm)
    (scalarOneParticlePoincare m hm g) (massShellRestriction m hm f) hx
  have hh := he.trans (congrArg
    (fun z : OneParticleSpace m hm => BoseFockSpace.segalField z
      (BoseFockSpace.secondQuantization (OneParticleSpace m hm)
        (scalarOneParticlePoincare m hm g) x))
    (scalarOneParticlePoincare_restriction m hm g f))
  simp only [Fintype.sum_unique, one_smul]
  exact hh

assert_pure_kernel freeScalarField_covariance_axiom

private theorem scalarWord_eq_segalWord (m : ℝ) (hm : 0 < m) (fs : List SchwartzSpace4) :
    CyclicCovariance.word (segalFieldFn m hm)
      (BoseFockSpace.vacuum (OneParticleSpace m hm)) fs =
      BoseFockSpace.segalWord (OneParticleSpace m hm)
        (fs.map (massShellRestriction m hm)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change segalFieldFn m hm f (CyclicCovariance.word (segalFieldFn m hm)
      (BoseFockSpace.vacuum (OneParticleSpace m hm)) fs) =
      segalFieldFn m hm f (BoseFockSpace.segalWord (OneParticleSpace m hm)
        (fs.map (massShellRestriction m hm)))
    rw [ih]

theorem scalarField_vacuum_cyclic (m : ℝ) (hm : 0 < m) :
    Dense ((Submodule.span ℂ (Set.range (CyclicCovariance.word (segalFieldFn m hm)
      (BoseFockSpace.vacuum (OneParticleSpace m hm))))) : Set (ScalarFockSpace m hm)) := by
  have hd := BoseFockSpace.dense_span_range_segalWord_map (OneParticleSpace m hm)
    (massShellRestriction m hm)
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (massShellRestriction_dense_span m hm))
  have hw : (fun fs : List SchwartzSpace4 => BoseFockSpace.segalWord (OneParticleSpace m hm)
      (fs.map (massShellRestriction m hm))) = CyclicCovariance.word (segalFieldFn m hm)
      (BoseFockSpace.vacuum (OneParticleSpace m hm)) :=
    funext (fun fs => (scalarWord_eq_segalWord m hm fs).symm)
  rw [hw] at hd
  exact hd

private theorem freeScalarField_poincareRep_unitary_axiom (m : ℝ) (hm : 0 < m) :
    ∀ (g : PoincareCover) (x y : ScalarFockSpace m hm),
      @inner ℂ (ScalarFockSpace m hm) _
        (freeScalarField_poincareRep_axiom m hm g x)
        (freeScalarField_poincareRep_axiom m hm g y) =
      @inner ℂ (ScalarFockSpace m hm) _ x y := by
  intro g x y
  let R := massShellRestriction m hm
  let U := freeScalarField_poincareRep_axiom m hm
  have hR : Dense ((Submodule.span ℂ (Set.range R)) : Set (OneParticleSpace m hm)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr (massShellRestriction_dense_span m hm)
  have hcov (a : PoincareCover) (f : SchwartzSpace4)
      (z : BoseFockSpace (OneParticleSpace m hm))
      (hz : z ∈ BoseFockSpace.finiteParticle (OneParticleSpace m hm)) :
      U a (BoseFockSpace.segalField (R f) z) =
        BoseFockSpace.segalField (R (poincareActTestFn a f)) (U a z) := by
    have hcov := freeScalarField_covariance_axiom m hm a () f z hz
    simp only [Fintype.sum_unique, one_smul] at hcov
    exact hcov
  let T := BoseFockSpace.oneParticleIsometryOfCovariance (OneParticleSpace m hm)
    R hR (U g) (U g⁻¹) (poincareActTestFn g) (poincareActTestFn g⁻¹)
    (poincareActTestFn_inv_act g)
    (freeScalarField_vacuum_invariant_axiom m hm g)
    (freeScalarField_vacuum_invariant_axiom m hm g⁻¹) (hcov g) (hcov g⁻¹)
  have hT (f : SchwartzSpace4) : T (R f) = R (poincareActTestFn g f) :=
    BoseFockSpace.oneParticleIsometryOfCovariance_label (OneParticleSpace m hm)
      R hR (U g) (U g⁻¹) (poincareActTestFn g) (poincareActTestFn g⁻¹)
      (poincareActTestFn_inv_act g)
      (freeScalarField_vacuum_invariant_axiom m hm g)
      (freeScalarField_vacuum_invariant_axiom m hm g⁻¹) (hcov g) (hcov g⁻¹) f
  apply FockIsometricIntertwiner.inner_map_map_of_covariance (OneParticleSpace m hm)
    (Set.range R) hR T (U g) (freeScalarField_vacuum_invariant_axiom m hm g) _ x y
  rintro f ⟨q, rfl⟩ z hz
  rw [hT]
  exact hcov g q z hz

assert_no_sorry freeScalarField_poincareRep_unitary_axiom
assert_not_axiom freeScalarField_poincareRep_unitary_axiom
  uses freeScalarField_poincareRep_unitary_axiom
assert_pure_kernel freeScalarField_poincareRep_unitary_axiom

example (g : PoincareCover) (x y : ScalarFockSpace 1 zero_lt_one) :
    inner ℂ (freeScalarField_poincareRep_axiom 1 zero_lt_one g x)
      (freeScalarField_poincareRep_axiom 1 zero_lt_one g y) = inner ℂ x y :=
  freeScalarField_poincareRep_unitary_axiom 1 zero_lt_one g x y

private theorem freeScalarField_poincareRep_mul_axiom (m : ℝ) (hm : 0 < m) :
    ∀ (g₁ g₂ : PoincareCover),
      freeScalarField_poincareRep_axiom m hm (g₁ * g₂) =
      freeScalarField_poincareRep_axiom m hm g₁ *
      freeScalarField_poincareRep_axiom m hm g₂ := by
  apply CyclicCovariance.mul_eq_of_covariance (segalFieldFn m hm)
    (BoseFockSpace.vacuum (OneParticleSpace m hm)) (scalarFPDomain m hm : Set _)
    (BoseFockSpace.vacuum_mem_finiteParticle (OneParticleSpace m hm))
    (fun f _ hx => segalFieldFn_mem_fp m hm f hx) (scalarField_vacuum_cyclic m hm)
    poincareActTestFn poincareActTestFn_mul (freeScalarField_poincareRep_axiom m hm)
    (freeScalarField_vacuum_invariant_axiom m hm)
  intro g f x hx
  simpa using freeScalarField_covariance_axiom m hm g () f x hx

private theorem freeScalarField_poincareRep_domain_axiom (m : ℝ) (hm : 0 < m) :
    ∀ (g : PoincareCover) (x : ScalarFockSpace m hm),
      x ∈ scalarFPDomain m hm →
        freeScalarField_poincareRep_axiom m hm g x ∈ scalarFPDomain m hm := by
  intro g x hx
  apply BoseFockSpace.map_mem_finiteParticle_of_indexed_word_length
    (OneParticleSpace m hm) (massShellRestriction m hm)
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (massShellRestriction_dense_span m hm))
    (freeScalarField_poincareRep_axiom m hm g) (fun ts => ?_) hx
  have hw := CyclicCovariance.map_word_reindex (segalFieldFn m hm)
    (BoseFockSpace.vacuum (OneParticleSpace m hm)) (scalarFPDomain m hm : Set _)
    (BoseFockSpace.vacuum_mem_finiteParticle (OneParticleSpace m hm))
    (fun f _ hy => segalFieldFn_mem_fp m hm f hy) (poincareActTestFn g)
    (freeScalarField_poincareRep_axiom m hm g) (freeScalarField_vacuum_invariant_axiom m hm g)
    (fun f y hy => by simpa using freeScalarField_covariance_axiom m hm g () f y hy) ts
  rw [scalarWord_eq_segalWord, scalarWord_eq_segalWord] at hw
  refine Eq.mpr (congrArg (fun z : ScalarFockSpace m hm =>
    z ∈ BoseFockSpace.segalWordSpanLE (OneParticleSpace m hm)
      (Set.range (massShellRestriction m hm)) ts.length) hw) ?_
  apply Submodule.subset_span
  refine ⟨(ts.map (poincareActTestFn g)).map (massShellRestriction m hm), ?_, by simp, rfl⟩
  intro y hy
  obtain ⟨f, _, rfl⟩ := List.mem_map.mp hy
  exact ⟨f, rfl⟩

assert_pure_kernel scalarField_vacuum_cyclic
assert_no_sorry freeScalarField_poincareRep_mul_axiom
assert_no_sorry freeScalarField_poincareRep_domain_axiom
assert_not_axiom freeScalarField_poincareRep_mul_axiom uses freeScalarField_poincareRep_mul_axiom
assert_not_axiom freeScalarField_poincareRep_domain_axiom
  uses freeScalarField_poincareRep_domain_axiom
assert_not_axiom freeScalarField_poincareRep_mul_axiom
  uses freeScalarField_poincareRep_unitary_axiom
assert_not_axiom freeScalarField_poincareRep_domain_axiom
  uses freeScalarField_poincareRep_unitary_axiom
assert_pure_kernel freeScalarField_poincareRep_mul_axiom
assert_pure_kernel freeScalarField_poincareRep_domain_axiom

example (g₁ g₂ : PoincareCover) :
    freeScalarField_poincareRep_axiom 1 zero_lt_one (g₁ * g₂) =
      freeScalarField_poincareRep_axiom 1 zero_lt_one g₁ *
        freeScalarField_poincareRep_axiom 1 zero_lt_one g₂ :=
  freeScalarField_poincareRep_mul_axiom 1 zero_lt_one g₁ g₂

example (g : PoincareCover) (x : ScalarFockSpace 1 zero_lt_one)
    (hx : x ∈ scalarFPDomain 1 zero_lt_one) :
    freeScalarField_poincareRep_axiom 1 zero_lt_one g x ∈ scalarFPDomain 1 zero_lt_one :=
  freeScalarField_poincareRep_domain_axiom 1 zero_lt_one g x hx

private theorem freeScalarField_poincareRep_one_axiom (m : ℝ) (hm : 0 < m) :
    freeScalarField_poincareRep_axiom m hm 1 = 1 := by
  have hinj : Function.Injective (freeScalarField_poincareRep_axiom m hm 1) := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    have h := freeScalarField_poincareRep_unitary_axiom m hm 1 (x - y) (x - y)
    rw [map_sub, hxy, sub_self] at h
    exact h.symm.trans (inner_zero_left (𝕜 := ℂ) (0 : ScalarFockSpace m hm))
  ext x
  apply hinj
  have h := congrArg (fun T : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm => T x)
    (freeScalarField_poincareRep_mul_axiom m hm 1 1)
  simpa only [one_mul, _root_.mul_apply_eq_comp, _root_.one_apply_eq_self]
    using h.symm

example : freeScalarField_poincareRep_axiom 1 (by norm_num) 1 = 1 :=
  freeScalarField_poincareRep_one_axiom 1 (by norm_num)

example : (0 : ℂ →L[ℂ] ℂ) * 0 = 0 := by simp
example : ¬ (∀ x y : ℂ,
    inner ℂ ((0 : ℂ →L[ℂ] ℂ) x) ((0 : ℂ →L[ℂ] ℂ) y) = inner ℂ x y) := by
  intro h
  have h1 := h 1 1
  norm_num at h1
assert_no_sorry freeScalarField_poincareRep_one_axiom
assert_not_axiom freeScalarField_poincareRep_one_axiom uses freeScalarField_poincareRep_one_axiom

private noncomputable def freeScalarField_poincareUnitaryOp (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) : UnitaryOp (ScalarFockSpace m hm) where
  toClm := freeScalarField_poincareRep_axiom m hm g
  inner_preserving := freeScalarField_poincareRep_unitary_axiom m hm g
  surjective := by
    intro x
    refine ⟨freeScalarField_poincareRep_axiom m hm g⁻¹ x, ?_⟩
    have h := congrArg (fun T : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm => T x)
      (freeScalarField_poincareRep_mul_axiom m hm g g⁻¹)
    simpa only [mul_inv_cancel, freeScalarField_poincareRep_one_axiom,
      _root_.one_apply_eq_self, _root_.mul_apply_eq_comp] using h.symm

private def scalarCoordinateTranslation (μ : Fin 4) (t : ℝ) : PoincareCover :=
  ((Pi.single μ t : MinkowskiSpace), (1 : SL2C))

private theorem scalarCoordinateTranslation_zero (μ : Fin 4) :
    scalarCoordinateTranslation μ 0 = (1 : PoincareCover) := by
  change (_, _) = ((0 : MinkowskiSpace), (1 : SL2C))
  simp

private theorem scalarCoordinateTranslation_add (μ : Fin 4) (s t : ℝ) :
    scalarCoordinateTranslation μ (s + t) =
      scalarCoordinateTranslation μ s * scalarCoordinateTranslation μ t := by
  change (⟨Pi.single μ (s + t), (1 : SL2C)⟩ : PoincareCover) =
    ⟨Pi.single μ s + lorentzAction (sl2c_to_lorentz (1 : SL2C)) (Pi.single μ t),
      (1 : SL2C) * 1⟩
  suffices h : Pi.single μ t = t • Matrix.col (1 : Matrix (Fin 4) (Fin 4) ℝ) μ by
    simpa [lorentzAction, Pi.single_add] using h
  ext i
  by_cases hi : i = μ
  · subst i
    simp [Matrix.col]
  · simp [Matrix.col, hi, Ne.symm hi]

private theorem freeScalarField_vacuum_unique_axiom (m : ℝ) (hm : 0 < m) :
    ∀ (ψ : ScalarFockSpace m hm),
      (∀ g : PoincareCover, freeScalarField_poincareRep_axiom m hm g ψ = ψ) →
      ∃ c : ℂ, ψ = c • (BoseFockSpace.vacuum (OneParticleSpace m hm) : ScalarFockSpace m hm) := by
  intro ψ hψ
  let R := massShellRestriction m hm
  let U := freeScalarField_poincareRep_axiom m hm
  have hR : Dense ((Submodule.span ℂ (Set.range R)) : Set (OneParticleSpace m hm)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr (massShellRestriction_dense_span m hm)
  have hcov (a : PoincareCover) (f : SchwartzSpace4)
      (z : BoseFockSpace (OneParticleSpace m hm))
      (hz : z ∈ BoseFockSpace.finiteParticle (OneParticleSpace m hm)) :
      U a (BoseFockSpace.segalField (R f) z) =
        BoseFockSpace.segalField (R (poincareActTestFn a f)) (U a z) := by
    have hcov := freeScalarField_covariance_axiom m hm a () f z hz
    simp only [Fintype.sum_unique, one_smul] at hcov
    exact hcov
  let T (g : PoincareCover) := BoseFockSpace.oneParticleIsometryOfCovariance
    (OneParticleSpace m hm) R hR (U g) (U g⁻¹)
    (poincareActTestFn g) (poincareActTestFn g⁻¹) (poincareActTestFn_inv_act g)
    (freeScalarField_vacuum_invariant_axiom m hm g)
    (freeScalarField_vacuum_invariant_axiom m hm g⁻¹) (hcov g) (hcov g⁻¹)
  have hT (g : PoincareCover) (f : SchwartzSpace4) : T g (R f) = R (poincareActTestFn g f) :=
    BoseFockSpace.oneParticleIsometryOfCovariance_label (OneParticleSpace m hm)
      R hR (U g) (U g⁻¹) (poincareActTestFn g) (poincareActTestFn g⁻¹)
      (poincareActTestFn_inv_act g)
      (freeScalarField_vacuum_invariant_axiom m hm g)
      (freeScalarField_vacuum_invariant_axiom m hm g⁻¹) (hcov g) (hcov g⁻¹) f
  apply FockWeakMixing.eq_smul_vacuum_of_indexed_weakMixing_covariance
    (OneParticleSpace m hm) Filter.atTop R hR
    (fun t : ℝ => T (scalarCoordinateTranslation 1 t))
    (fun t : ℝ => U (scalarCoordinateTranslation 1 t))
    (fun t => freeScalarField_vacuum_invariant_axiom m hm (scalarCoordinateTranslation 1 t))
    _ _ ψ (fun t => hψ (scalarCoordinateTranslation 1 t))
  · intro t f z hz
    rw [hT]
    exact hcov (scalarCoordinateTranslation 1 t) f z hz
  · intro f g
    have heq : (fun t : ℝ => inner ℂ (R f) (T (scalarCoordinateTranslation 1 t) (R g))) =
        (fun t : ℝ => inner ℂ (R f) (R (poincareActTestFn (scalarCoordinateTranslation 1 t) g))) :=
      funext fun t => congrArg (fun w => inner ℂ (R f) w) (hT (scalarCoordinateTranslation 1 t) g)
    rw [heq]
    exact massShellRestriction_spatialTranslation_weakMixing m hm 0 f g

assert_no_sorry freeScalarField_vacuum_unique_axiom
assert_not_axiom freeScalarField_vacuum_unique_axiom uses freeScalarField_vacuum_unique_axiom

example (ψ : ScalarFockSpace 1 zero_lt_one)
    (hψ : ∀ g : PoincareCover, freeScalarField_poincareRep_axiom 1 zero_lt_one g ψ = ψ) :
    ∃ c : ℂ, ψ = c • (BoseFockSpace.vacuum (OneParticleSpace 1 zero_lt_one) :
      ScalarFockSpace 1 zero_lt_one) :=
  freeScalarField_vacuum_unique_axiom 1 zero_lt_one ψ hψ

private theorem freeScalarField_coordinateTranslation_continuous (m : ℝ) (hm : 0 < m)
    (μ : Fin 4) (x : ScalarFockSpace m hm) :
    Continuous (fun t : ℝ => freeScalarField_poincareRep_axiom m hm
      (scalarCoordinateTranslation μ t) x) := by
  let R := massShellRestriction m hm
  let U := freeScalarField_poincareRep_axiom m hm
  have hR : Dense ((Submodule.span ℂ (Set.range R)) : Set (OneParticleSpace m hm)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr (massShellRestriction_dense_span m hm)
  have hcov (a : PoincareCover) (f : SchwartzSpace4)
      (z : BoseFockSpace (OneParticleSpace m hm))
      (hz : z ∈ BoseFockSpace.finiteParticle (OneParticleSpace m hm)) :
      U a (BoseFockSpace.segalField (R f) z) =
        BoseFockSpace.segalField (R (poincareActTestFn a f)) (U a z) := by
    have hcov := freeScalarField_covariance_axiom m hm a () f z hz
    simp only [Fintype.sum_unique, one_smul] at hcov
    exact hcov
  let T (g : PoincareCover) := BoseFockSpace.oneParticleIsometryOfCovariance
    (OneParticleSpace m hm) R hR (U g) (U g⁻¹)
    (poincareActTestFn g) (poincareActTestFn g⁻¹) (poincareActTestFn_inv_act g)
    (freeScalarField_vacuum_invariant_axiom m hm g)
    (freeScalarField_vacuum_invariant_axiom m hm g⁻¹) (hcov g) (hcov g⁻¹)
  have hT (g : PoincareCover) (f : SchwartzSpace4) : T g (R f) = R (poincareActTestFn g f) :=
    BoseFockSpace.oneParticleIsometryOfCovariance_label (OneParticleSpace m hm)
      R hR (U g) (U g⁻¹) (poincareActTestFn g) (poincareActTestFn g⁻¹)
      (poincareActTestFn_inv_act g)
      (freeScalarField_vacuum_invariant_axiom m hm g)
      (freeScalarField_vacuum_invariant_axiom m hm g⁻¹) (hcov g) (hcov g⁻¹) f
  apply FockStrongContinuity.continuous_orbit_of_indexed_covariance
    (OneParticleSpace m hm) R hR (fun t => T (scalarCoordinateTranslation μ t))
    (fun t => U (scalarCoordinateTranslation μ t))
    (fun t => freeScalarField_vacuum_invariant_axiom m hm (scalarCoordinateTranslation μ t))
  · intro t f z hz
    rw [hT]
    exact hcov (scalarCoordinateTranslation μ t) f z hz
  · intro f
    have heq : (fun t => T (scalarCoordinateTranslation μ t) (R f)) =
        (fun t => R (poincareActTestFn (scalarCoordinateTranslation μ t) f)) :=
      funext (fun t => hT (scalarCoordinateTranslation μ t) f)
    rw [heq]
    exact massShellRestriction_coordinateTranslation_continuous m hm μ f

private noncomputable def freeScalarField_translationGroup (m : ℝ) (hm : 0 < m)
    (μ : Fin 4) : StronglyContUnitaryGroup (ScalarFockSpace m hm) where
  U t := freeScalarField_poincareUnitaryOp m hm (scalarCoordinateTranslation μ t)
  map_zero := by
    apply UnitaryOp.ext'
    change freeScalarField_poincareRep_axiom m hm (scalarCoordinateTranslation μ 0) = _
    rw [scalarCoordinateTranslation_zero, freeScalarField_poincareRep_one_axiom]
    rfl
  map_add s t := by
    change freeScalarField_poincareRep_axiom m hm (scalarCoordinateTranslation μ (s + t)) = _
    rw [scalarCoordinateTranslation_add, freeScalarField_poincareRep_mul_axiom]
    rfl
  strong_continuity := freeScalarField_coordinateTranslation_continuous m hm μ

assert_no_sorry freeScalarField_coordinateTranslation_continuous
assert_no_sorry freeScalarField_translationGroup

assert_no_sorry freeScalarField_poincareUnitaryOp
assert_pure_kernel scalarCoordinateTranslation_zero
assert_pure_kernel scalarCoordinateTranslation_add

private noncomputable def freeScalarField_energyMomentumOp_axiom (m : ℝ) (hm : 0 < m) :
    Fin 4 → UnboundedOperator (ScalarFockSpace m hm) :=
  fun μ => (freeScalarField_translationGroup m hm μ).generator

private theorem freeScalarField_translations_generated_axiom (m : ℝ) (hm : 0 < m) :
    ∀ (μ : Fin 4),
      ∃ (G : StronglyContUnitaryGroup (ScalarFockSpace m hm)),
        (∀ t : ℝ, (G.U t).toClm =
          freeScalarField_poincareRep_axiom m hm
            ((Pi.single μ t : MinkowskiSpace), 1)) ∧
        G.generator.IsExtensionOf
          (freeScalarField_energyMomentumOp_axiom m hm μ) ∧
        (freeScalarField_energyMomentumOp_axiom m hm μ).IsExtensionOf
          G.generator := by
  intro μ
  refine ⟨freeScalarField_translationGroup m hm μ, ?_, ?_, ?_⟩
  · intro t
    rfl
  · exact Set.Subset.rfl
  · exact Set.Subset.rfl

private theorem freeScalarField_momentum_selfAdjoint_axiom (m : ℝ) (hm : 0 < m) :
    ∀ (μ : Fin 4), (freeScalarField_energyMomentumOp_axiom m hm μ).IsSelfAdjoint := by
  intro μ
  obtain ⟨G, _, hGP, hPG⟩ := freeScalarField_translations_generated_axiom m hm μ
  have hEq : freeScalarField_energyMomentumOp_axiom m hm μ = G.generator :=
    UnboundedOperator.ext (Set.Subset.antisymm hGP hPG)
  rw [hEq]
  exact stones_theorem_reverse G

example : (freeScalarField_energyMomentumOp_axiom 1 (by norm_num) 0).IsSelfAdjoint :=
  freeScalarField_momentum_selfAdjoint_axiom 1 (by norm_num) 0
assert_no_sorry freeScalarField_momentum_selfAdjoint_axiom
assert_not_axiom freeScalarField_momentum_selfAdjoint_axiom
  uses freeScalarField_momentum_selfAdjoint_axiom

private theorem scalarFockSpace_nontrivial (m : ℝ) (hm : 0 < m) :
    Nontrivial (ScalarFockSpace m hm) := by
  have h1 : Nontrivial (BoseFockSpace (OneParticleSpace m hm)) := by
    refine ⟨⟨BoseFockSpace.vacuum (OneParticleSpace m hm), 0, fun h => ?_⟩⟩
    have hn := BoseFockSpace.vacuum_norm (OneParticleSpace m hm)
    rw [h, norm_zero] at hn
    exact zero_ne_one hn
  exact h1

private noncomputable def freeScalarField_spectralMeasureH_def (m : ℝ) (hm : 0 < m) :
    SpectralMeasureB (freeScalarField_energyMomentumOp_axiom m hm 0)
      (freeScalarField_momentum_selfAdjoint_axiom m hm 0) :=
  letI := scalarFockSpace_nontrivial m hm
  canonicalSpectralMeasureB _ _

private theorem scalarOneParticle_coordinateTranslation_phase (m : ℝ) (hm : 0 < m)
    (μ : Fin 4) (t : ℝ) :
    (scalarOneParticlePoincare m hm (scalarCoordinateTranslation μ t)).toContinuousLinearMap =
      UnboundedOperator.phaseL2 (massShellCoordinateFrequency m hm μ)
        (massShellCoordinateFrequency_measurable m hm μ) t := by
  apply massShellRestriction_ext m hm
  intro f
  exact (scalarOneParticlePoincare_restriction m hm (scalarCoordinateTranslation μ t) f).trans
    (massShellRestriction_coordinateTranslation_eq_phaseL2 m hm μ t f)

private theorem scalarJoint_frequency_eq (m : ℝ) (hm : 0 < m) (i : Fin 4) :
    ScalarJointSpectralConstruction.frequency m i = massShellCoordinateFrequency m hm i := by
  funext p
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

private theorem scalarOneParticle_coordinateTranslation_isometry (m : ℝ) (hm : 0 < m)
    (i : Fin 4) (t : ℝ) :
    scalarOneParticlePoincare m hm (scalarCoordinateTranslation i t) =
      SymmetricL2Realization.phaseIsometry (MassShellLorentz.measure m)
        (ScalarJointSpectralConstruction.frequency m i)
        (ScalarJointSpectralConstruction.measurable_frequency m i) t := by
  apply LinearIsometry.ext
  intro x
  change scalarOneParticlePoincare m hm (scalarCoordinateTranslation i t) x =
    UnboundedOperator.phaseL2 (ScalarJointSpectralConstruction.frequency m i)
      (ScalarJointSpectralConstruction.measurable_frequency m i) t x
  have hphase := DFunLike.congr_fun (scalarOneParticle_coordinateTranslation_phase m hm i t) x
  simp only [← scalarJoint_frequency_eq m hm i] at hphase
  exact hphase

private theorem freeScalarField_translationGroup_eq_spectral (m : ℝ) (hm : 0 < m)
    (i : Fin 4) :
    freeScalarField_translationGroup m hm i =
      ((ScalarJointSpectralConstruction.pvm m).marginalPVMB i).unitaryGroup := by
  apply StronglyContUnitaryGroup.ext_of_U
  funext t
  apply UnitaryOp.ext'
  change freeScalarField_poincareRep_axiom m hm (scalarCoordinateTranslation i t) =
    ((ScalarJointSpectralConstruction.pvm m).marginalPVMB i).expOp t
  rw [ScalarJointSpectralConstruction.expOp_eq_secondQuantization]
  unfold freeScalarField_poincareRep_axiom
  rw [scalarOneParticle_coordinateTranslation_isometry]
  rfl

private noncomputable def freeScalarField_jointSpectralMeasure_axiom (m : ℝ) (hm : 0 < m) :
    JointSpectralMeasureB (freeScalarField_energyMomentumOp_axiom m hm)
      (freeScalarField_momentum_selfAdjoint_axiom m hm) where
  pvm := ScalarJointSpectralConstruction.pvm m
  represents i := by
    apply BorelPVM.representsBW_of_eq_unbOperatorB
    change (freeScalarField_translationGroup m hm i).generator = _
    rw [freeScalarField_translationGroup_eq_spectral]
    exact BorelPVM.unitaryGroup_generator _

private theorem freeScalarField_spectralCondition_axiom (m : ℝ) (hm : 0 < m) :
    ∀ (S : Set (Fin 4 → ℝ)) (hS : MeasurableSet S), S ⊆ forwardLightConeᶜ →
      (freeScalarField_jointSpectralMeasure_axiom m hm).pvm.proj S hS = OrthogonalProjection.zero := by
  intro S hS hcone
  exact ScalarJointSpectralConstruction.pvm_support m S hS hcone

assert_pure_kernel scalarJoint_frequency_eq
assert_pure_kernel scalarOneParticle_coordinateTranslation_isometry
assert_pure_kernel freeScalarField_translationGroup_eq_spectral
assert_pure_kernel freeScalarField_jointSpectralMeasure_axiom
assert_pure_kernel freeScalarField_spectralCondition_axiom

assert_not_axiom freeScalarField_translationGroup uses freeScalarField_energyMomentumOp_axiom
assert_not_axiom freeScalarField_translationGroup uses freeScalarField_translations_generated_axiom
assert_not_axiom freeScalarField_poincareUnitaryOp uses freeScalarField_energyMomentumOp_axiom
assert_not_axiom freeScalarField_poincareUnitaryOp uses freeScalarField_translations_generated_axiom

assert_no_sorry freeScalarField_energyMomentumOp_axiom
assert_no_sorry freeScalarField_translations_generated_axiom
assert_not_axiom freeScalarField_energyMomentumOp_axiom
  uses freeScalarField_energyMomentumOp_axiom
assert_not_axiom freeScalarField_energyMomentumOp_axiom
  uses freeScalarField_translations_generated_axiom
assert_not_axiom freeScalarField_translations_generated_axiom
  uses freeScalarField_energyMomentumOp_axiom
assert_not_axiom freeScalarField_translations_generated_axiom
  uses freeScalarField_translations_generated_axiom

private theorem scalarVacuum_mem_energyMomentum_domain (m : ℝ) (hm : 0 < m) (μ : Fin 4) :
    BoseFockSpace.vacuum (OneParticleSpace m hm) ∈
      (freeScalarField_energyMomentumOp_axiom m hm μ).domain := by
  let Ω : ScalarFockSpace m hm := BoseFockSpace.vacuum (OneParticleSpace m hm)
  have hΩ (t : ℝ) : freeScalarField_poincareRep_axiom m hm
      (scalarCoordinateTranslation μ t) Ω = Ω :=
    freeScalarField_vacuum_invariant_axiom m hm (scalarCoordinateTranslation μ t)
  refine ⟨0, ?_⟩
  change Filter.Tendsto (fun t : ℝ => ((t : ℂ) * Complex.I)⁻¹ •
    (freeScalarField_poincareRep_axiom m hm (scalarCoordinateTranslation μ t)
      Ω - Ω)) _ _
  simp only [hΩ, sub_self, smul_zero]
  exact tendsto_const_nhds

private theorem scalarVacuum_energyMomentum_eq_zero (m : ℝ) (hm : 0 < m) (μ : Fin 4) :
    (freeScalarField_energyMomentumOp_axiom m hm μ).toFun
      ⟨BoseFockSpace.vacuum (OneParticleSpace m hm),
        scalarVacuum_mem_energyMomentum_domain m hm μ⟩ = 0 := by
  let Ω : ScalarFockSpace m hm := BoseFockSpace.vacuum (OneParticleSpace m hm)
  have hΩ (t : ℝ) : freeScalarField_poincareRep_axiom m hm
      (scalarCoordinateTranslation μ t) Ω = Ω :=
    freeScalarField_vacuum_invariant_axiom m hm (scalarCoordinateTranslation μ t)
  apply tendsto_nhds_unique (scalarVacuum_mem_energyMomentum_domain m hm μ).choose_spec
  change Filter.Tendsto (fun t : ℝ => ((t : ℂ) * Complex.I)⁻¹ •
    (freeScalarField_poincareRep_axiom m hm (scalarCoordinateTranslation μ t)
      Ω - Ω)) _ _
  simp only [hΩ, sub_self, smul_zero]
  exact tendsto_const_nhds

assert_no_sorry scalarVacuum_mem_energyMomentum_domain
assert_no_sorry scalarVacuum_energyMomentum_eq_zero

example : (freeScalarField_energyMomentumOp_axiom 1 zero_lt_one 3).IsSelfAdjoint :=
  freeScalarField_momentum_selfAdjoint_axiom 1 zero_lt_one 3

section SegalFieldAlgebraAndLocality

theorem segalFieldFn_eq_segalField (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : ScalarFockSpace m hm) :
    segalFieldFn m hm f x =
      BoseFockSpace.segalField (massShellRestriction m hm f) x :=
  rfl

theorem segalFieldFn_zero_state (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    segalFieldFn m hm f (0 : ScalarFockSpace m hm) = 0 :=
  BoseFockSpace.segalField_map_zero (massShellRestriction m hm f)

theorem segalFieldFn_map_neg (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    {x : ScalarFockSpace m hm} (hx : x ∈ scalarFPDomain m hm) :
    segalFieldFn m hm f (-x) = -segalFieldFn m hm f x :=
  BoseFockSpace.segalField_map_neg (massShellRestriction m hm f) hx

theorem segalFieldFn_map_sub (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    {x y : ScalarFockSpace m hm}
    (hx : x ∈ scalarFPDomain m hm) (hy : y ∈ scalarFPDomain m hm) :
    segalFieldFn m hm f (x - y) = segalFieldFn m hm f x - segalFieldFn m hm f y :=
  BoseFockSpace.segalField_map_sub (massShellRestriction m hm f) hx hy

theorem segalFieldFn_zero_test (m : ℝ) (hm : 0 < m) (x : ScalarFockSpace m hm) :
    segalFieldFn m hm (0 : SchwartzSpace4) x = 0 := by
  change BoseFockSpace.segalField (massShellRestriction m hm 0) x = 0
  rw [massShellRestriction_zero]
  exact BoseFockSpace.segalField_zero x

theorem segalFieldFn_add_test (m : ℝ) (hm : 0 < m) (f g : SchwartzSpace4)
    {x : ScalarFockSpace m hm} (hx : x ∈ scalarFPDomain m hm) :
    segalFieldFn m hm (f + g) x = segalFieldFn m hm f x + segalFieldFn m hm g x := by
  change BoseFockSpace.segalField (massShellRestriction m hm (f + g)) x =
    BoseFockSpace.segalField (massShellRestriction m hm f) x +
    BoseFockSpace.segalField (massShellRestriction m hm g) x
  rw [massShellRestriction_add]
  exact BoseFockSpace.segalField_add_left
    (massShellRestriction m hm f) (massShellRestriction m hm g) hx

theorem segalFieldFn_neg_test (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    {x : ScalarFockSpace m hm} (hx : x ∈ scalarFPDomain m hm) :
    segalFieldFn m hm (-f) x = -segalFieldFn m hm f x := by
  change BoseFockSpace.segalField (massShellRestriction m hm (-f)) x =
    -BoseFockSpace.segalField (massShellRestriction m hm f) x
  rw [massShellRestriction_neg]
  exact BoseFockSpace.segalField_neg (massShellRestriction m hm f) hx

theorem segalFieldFn_sub_test (m : ℝ) (hm : 0 < m) (f g : SchwartzSpace4)
    {x : ScalarFockSpace m hm} (hx : x ∈ scalarFPDomain m hm) :
    segalFieldFn m hm (f - g) x = segalFieldFn m hm f x - segalFieldFn m hm g x := by
  have h1 := segalFieldFn_add_test m hm f (-g) hx
  have h2 := segalFieldFn_neg_test m hm g hx
  rw [← sub_eq_add_neg] at h1
  exact h1.trans (by rw [h2, ← sub_eq_add_neg])

theorem segalFieldFn_smul_test (m : ℝ) (hm : 0 < m) (r : ℝ) (f : SchwartzSpace4)
    {x : ScalarFockSpace m hm} (hx : x ∈ scalarFPDomain m hm) :
    segalFieldFn m hm (r • f) x = (r : ℂ) • segalFieldFn m hm f x := by
  change BoseFockSpace.segalField (massShellRestriction m hm (r • f)) x =
    (r : ℂ) • BoseFockSpace.segalField (massShellRestriction m hm f) x
  rw [massShellRestriction_smul]
  exact BoseFockSpace.segalField_smul_real r (massShellRestriction m hm f) hx

theorem segalFieldFn_symmetric (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    {x y : ScalarFockSpace m hm}
    (hx : x ∈ scalarFPDomain m hm) (hy : y ∈ scalarFPDomain m hm) :
    @inner ℂ (ScalarFockSpace m hm) _ (segalFieldFn m hm f x) y =
      @inner ℂ (ScalarFockSpace m hm) _ x (segalFieldFn m hm f y) :=
  BoseFockSpace.segalField_symmetric (massShellRestriction m hm f) hx hy

theorem segalFieldFn_vacuum_vev_zero (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    @inner ℂ (ScalarFockSpace m hm) _
      (BoseFockSpace.vacuum (OneParticleSpace m hm))
      (segalFieldFn m hm f (BoseFockSpace.vacuum (OneParticleSpace m hm))) = 0 :=
  BoseFockSpace.segalField_vacuum_vev_zero (massShellRestriction m hm f)

theorem segalFieldFn_vacuum_inner_eq (m : ℝ) (hm : 0 < m) (f g : SchwartzSpace4) :
    @inner ℂ (ScalarFockSpace m hm) _
      (segalFieldFn m hm f (BoseFockSpace.vacuum (OneParticleSpace m hm)))
      (segalFieldFn m hm g (BoseFockSpace.vacuum (OneParticleSpace m hm))) =
    @inner ℂ (OneParticleSpace m hm) _
      (massShellRestriction m hm f) (massShellRestriction m hm g) :=
  BoseFockSpace.segalField_vacuum_inner_eq
    (massShellRestriction m hm f) (massShellRestriction m hm g)

theorem segalFieldFn_vacuum_norm (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    ‖segalFieldFn m hm f (BoseFockSpace.vacuum (OneParticleSpace m hm))‖ =
      ‖massShellRestriction m hm f‖ :=
  BoseFockSpace.segalField_vacuum_norm (massShellRestriction m hm f)

theorem segalFieldFn_commutator (m : ℝ) (hm : 0 < m) (f g : SchwartzSpace4)
    {x : ScalarFockSpace m hm} (hx : x ∈ scalarFPDomain m hm) :
    segalFieldFn m hm f (segalFieldFn m hm g x) -
      segalFieldFn m hm g (segalFieldFn m hm f x) =
    (@inner ℂ (OneParticleSpace m hm) _
        (massShellRestriction m hm f) (massShellRestriction m hm g) -
      @inner ℂ (OneParticleSpace m hm) _
        (massShellRestriction m hm g) (massShellRestriction m hm f)) • x :=
  BoseFockSpace.segalField_commutator
    (massShellRestriction m hm f) (massShellRestriction m hm g) hx

theorem oneParticle_inner_sub_swap_eq_two_I_mul_im (m : ℝ) (hm : 0 < m)
    (u v : OneParticleSpace m hm) :
    @inner ℂ (OneParticleSpace m hm) _ u v - @inner ℂ (OneParticleSpace m hm) _ v u =
      (2 : ℂ) * Complex.I * ↑(@inner ℂ (OneParticleSpace m hm) _ u v).im := by
  have h : ∀ z : ℂ, z - starRingEnd ℂ z = (2 : ℂ) * Complex.I * ↑z.im := by
    intro z
    apply Complex.ext
    · simp [Complex.sub_re, Complex.mul_re, Complex.mul_im]
    · simp [Complex.sub_im, Complex.mul_re, Complex.mul_im]
      ring
  exact (congrArg (fun z : ℂ => @inner ℂ (OneParticleSpace m hm) _ u v - z)
    (inner_conj_symm (𝕜 := ℂ) v u).symm).trans
      (h (@inner ℂ (OneParticleSpace m hm) _ u v))

theorem oneParticle_inner_eq_swap_iff_im_eq_zero (m : ℝ) (hm : 0 < m)
    (u v : OneParticleSpace m hm) :
    @inner ℂ (OneParticleSpace m hm) _ u v = @inner ℂ (OneParticleSpace m hm) _ v u ↔
      (@inner ℂ (OneParticleSpace m hm) _ u v).im = 0 := by
  rw [← sub_eq_zero, oneParticle_inner_sub_swap_eq_two_I_mul_im]
  simp [Complex.I_ne_zero]

theorem segalFieldFn_commutator_eq_two_I_im_smul (m : ℝ) (hm : 0 < m) (f g : SchwartzSpace4)
    {x : ScalarFockSpace m hm} (hx : x ∈ scalarFPDomain m hm) :
    segalFieldFn m hm f (segalFieldFn m hm g x) -
      segalFieldFn m hm g (segalFieldFn m hm f x) =
    ((2 : ℂ) * Complex.I *
      ↑(@inner ℂ (OneParticleSpace m hm) _
        (massShellRestriction m hm f) (massShellRestriction m hm g)).im) • x := by
  rw [← oneParticle_inner_sub_swap_eq_two_I_mul_im]
  exact segalFieldFn_commutator m hm f g hx

theorem segalFieldFn_commutator_vacuum_vev (m : ℝ) (hm : 0 < m) (f g : SchwartzSpace4) :
    @inner ℂ (ScalarFockSpace m hm) _
      (BoseFockSpace.vacuum (OneParticleSpace m hm))
      (segalFieldFn m hm f
          (segalFieldFn m hm g (BoseFockSpace.vacuum (OneParticleSpace m hm))) -
        segalFieldFn m hm g
          (segalFieldFn m hm f (BoseFockSpace.vacuum (OneParticleSpace m hm)))) =
    (2 : ℂ) * Complex.I *
      ↑(@inner ℂ (OneParticleSpace m hm) _
        (massShellRestriction m hm f) (massShellRestriction m hm g)).im := by
  set vac : BoseFockSpace (OneParticleSpace m hm) :=
    BoseFockSpace.vacuum (OneParticleSpace m hm)
  set cc : ℂ := (2 : ℂ) * Complex.I *
    ↑(@inner ℂ (OneParticleSpace m hm) _
      (massShellRestriction m hm f) (massShellRestriction m hm g)).im
  have hcomm : segalFieldFn m hm f (segalFieldFn m hm g vac) -
      segalFieldFn m hm g (segalFieldFn m hm f vac) = cc • vac :=
    segalFieldFn_commutator_eq_two_I_im_smul m hm f g
      (BoseFockSpace.vacuum_mem_finiteParticle (OneParticleSpace m hm))
  rw [hcomm]
  change @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _ vac (cc • vac) = cc
  exact (inner_smul_right (𝕜 := ℂ) vac vac cc).trans
    ((congrArg (cc * ·) (BoseFockSpace.vacuum_inner_self (h := OneParticleSpace m hm))).trans
      (mul_one cc))

theorem segalFieldFn_commute_iff_im_inner_eq_zero (m : ℝ) (hm : 0 < m)
    (f g : SchwartzSpace4) :
    (∀ x ∈ scalarFPDomain m hm,
      segalFieldFn m hm f (segalFieldFn m hm g x) =
        segalFieldFn m hm g (segalFieldFn m hm f x)) ↔
    (@inner ℂ (OneParticleSpace m hm) _
      (massShellRestriction m hm f) (massShellRestriction m hm g)).im = 0 := by
  rw [← oneParticle_inner_eq_swap_iff_im_eq_zero]
  constructor
  · intro hcomm
    by_contra hne
    exact BoseFockSpace.segalField_noncomm_of_inner_ne
      (massShellRestriction m hm f) (massShellRestriction m hm g) hne
      (hcomm (BoseFockSpace.vacuum (OneParticleSpace m hm))
        (BoseFockSpace.vacuum_mem_finiteParticle (OneParticleSpace m hm)))
  · intro heq x hx
    exact BoseFockSpace.segalField_comm_of_inner_eq
      (massShellRestriction m hm f) (massShellRestriction m hm g) heq hx

theorem freeScalarField_locality_iff_im_massShell_inner_eq_zero (m : ℝ) (hm : 0 < m) :
    (∀ (_α _β : Unit) (f g : SchwartzSpace4),
      (∀ (x y : EuclideanSpace ℝ (Fin 4)),
        f.toFun x ≠ 0 → g.toFun y ≠ 0 →
        lorentzInner (WithLp.equiv 2 (Fin 4 → ℝ) x - WithLp.equiv 2 (Fin 4 → ℝ) y)
                     (WithLp.equiv 2 (Fin 4 → ℝ) x - WithLp.equiv 2 (Fin 4 → ℝ) y) > 0) →
      ∀ (x : ScalarFockSpace m hm), x ∈ scalarFPDomain m hm →
        segalFieldFn m hm f (segalFieldFn m hm g x) =
        segalFieldFn m hm g (segalFieldFn m hm f x)) ↔
    (∀ (f g : SchwartzSpace4),
      (∀ (x y : EuclideanSpace ℝ (Fin 4)),
        f.toFun x ≠ 0 → g.toFun y ≠ 0 →
        lorentzInner (WithLp.equiv 2 (Fin 4 → ℝ) x - WithLp.equiv 2 (Fin 4 → ℝ) y)
                     (WithLp.equiv 2 (Fin 4 → ℝ) x - WithLp.equiv 2 (Fin 4 → ℝ) y) > 0) →
      (@inner ℂ (OneParticleSpace m hm) _
        (massShellRestriction m hm f) (massShellRestriction m hm g)).im = 0) := by
  constructor
  · intro hloc f g hsep
    exact (segalFieldFn_commute_iff_im_inner_eq_zero m hm f g).mp (hloc () () f g hsep)
  · intro him _ _ f g hsep
    exact (segalFieldFn_commute_iff_im_inner_eq_zero m hm f g).mpr (him f g hsep)

example (x : ScalarFockSpace 1 one_pos) :
    segalFieldFn 1 one_pos (0 : SchwartzSpace4) x = 0 :=
  segalFieldFn_zero_test 1 one_pos x

example (f : SchwartzSpace4) :
    @inner ℂ (ScalarFockSpace 1 one_pos) _
      (BoseFockSpace.vacuum (OneParticleSpace 1 one_pos))
      (segalFieldFn 1 one_pos f
        (BoseFockSpace.vacuum (OneParticleSpace 1 one_pos))) = 0 :=
  segalFieldFn_vacuum_vev_zero 1 one_pos f

example (f g : SchwartzSpace4) :
    (∀ x ∈ scalarFPDomain 1 one_pos,
      segalFieldFn 1 one_pos f (segalFieldFn 1 one_pos g x) =
        segalFieldFn 1 one_pos g (segalFieldFn 1 one_pos f x)) ↔
    (@inner ℂ (OneParticleSpace 1 one_pos) _
      (massShellRestriction 1 one_pos f)
      (massShellRestriction 1 one_pos g)).im = 0 :=
  segalFieldFn_commute_iff_im_inner_eq_zero 1 one_pos f g

end SegalFieldAlgebraAndLocality

private theorem freeScalarField_locality (m : ℝ) (hm : 0 < m) :
    ∀ (_α _β : Unit) (f g : SchwartzSpace4),
      (∀ (x y : EuclideanSpace ℝ (Fin 4)),
        f.toFun x ≠ 0 → g.toFun y ≠ 0 →
        lorentzInner (WithLp.equiv 2 (Fin 4 → ℝ) x - WithLp.equiv 2 (Fin 4 → ℝ) y)
                     (WithLp.equiv 2 (Fin 4 → ℝ) x - WithLp.equiv 2 (Fin 4 → ℝ) y) > 0) →
      ∀ (x : ScalarFockSpace m hm), x ∈ scalarFPDomain m hm →
        segalFieldFn m hm f (segalFieldFn m hm g x) =
        segalFieldFn m hm g (segalFieldFn m hm f x) :=
  (freeScalarField_locality_iff_im_massShell_inner_eq_zero m hm).mpr
    (fun f g hsep => PauliJordan.im_massShell_inner_eq_zero_of_spacelike m hm f g hsep)

noncomputable def freeScalarField (m : ℝ) (hm : 0 < m) :
    WightmanTheory Unit (ScalarFockSpace m hm) where
  separable := freeScalarField_separable_axiom m hm
  commonDomain := scalarFPDomain m hm
  domain_dense := BoseFockSpace.finiteParticle_dense (OneParticleSpace m hm)
  vacuum := BoseFockSpace.vacuum (OneParticleSpace m hm)
  vacuum_in_domain := BoseFockSpace.vacuum_mem_finiteParticle (OneParticleSpace m hm)
  vacuum_norm := BoseFockSpace.vacuum_norm (OneParticleSpace m hm)
  poincareRep := freeScalarField_poincareRep_axiom m hm
  poincareRep_mul := freeScalarField_poincareRep_mul_axiom m hm
  poincareRep_one := freeScalarField_poincareRep_one_axiom m hm
  poincareRep_unitary := freeScalarField_poincareRep_unitary_axiom m hm
  vacuum_invariant := freeScalarField_vacuum_invariant_axiom m hm
  vacuum_unique := freeScalarField_vacuum_unique_axiom m hm
  energyMomentumOp := freeScalarField_energyMomentumOp_axiom m hm
  momentum_selfAdjoint := freeScalarField_momentum_selfAdjoint_axiom m hm
  translations_generated := freeScalarField_translations_generated_axiom m hm
  spectralMeasureH := freeScalarField_spectralMeasureH_def m hm
  jointSpectralMeasure := freeScalarField_jointSpectralMeasure_axiom m hm
  spectralCondition := freeScalarField_spectralCondition_axiom m hm
  fieldMap := fun _ f =>
    { toFun := fun x => ⟨segalFieldFn m hm f x.val, segalFieldFn_mem_fp m hm f x.2⟩
      map_add' := fun x y => Subtype.ext (segalFieldFn_map_add m hm f x.2 y.2)
      map_smul' := fun c x => Subtype.ext (segalFieldFn_smul m hm f c x.val) }
  spinRep := fun _ _ _ => 1
  poincareRep_domain := fun g x => freeScalarField_poincareRep_domain_axiom m hm g x.val x.2
  covariance := fun g α f x => freeScalarField_covariance_axiom m hm g α f x.val x.2
  locality := fun α β f g hsep x =>
    Subtype.ext (freeScalarField_locality m hm α β f g hsep x.val x.2)

assert_pure_kernel freeScalarField_poincareRep_one_axiom
assert_pure_kernel freeScalarField_poincareUnitaryOp
assert_pure_kernel freeScalarField_vacuum_unique_axiom
assert_pure_kernel freeScalarField_coordinateTranslation_continuous
assert_pure_kernel freeScalarField_translationGroup
assert_pure_kernel freeScalarField_energyMomentumOp_axiom
assert_pure_kernel freeScalarField_translations_generated_axiom
assert_pure_kernel freeScalarField_momentum_selfAdjoint_axiom
assert_pure_kernel freeScalarField_locality
assert_pure_kernel freeScalarField

theorem freeScalarField_fieldMap_map_add_yields_false (m : ℝ) (hm : 0 < m)
    (hax : ∀ (f : SchwartzSpace4) (x y : (⊤ : Submodule ℂ (ScalarFockSpace m hm))),
      (⟨segalFieldFn m hm f ((x + y).val), Submodule.mem_top⟩ :
        (⊤ : Submodule ℂ (ScalarFockSpace m hm))) =
      ⟨segalFieldFn m hm f x.val, Submodule.mem_top⟩ +
      ⟨segalFieldFn m hm f y.val, Submodule.mem_top⟩) :
    False := by
  obtain ⟨f, hf⟩ := massShellRestriction_nonzero m hm
  obtain ⟨Φ, hΦ⟩ := BoseFockSpace.DomainEscaper.exists_creation_domain_escaper
    (massShellRestriction m hm f) hf
  refine BoseFockSpace.DomainEscaper.segalFn_not_additive
    (massShellRestriction m hm f) hf Φ hΦ (fun x y => ?_)
  exact Subtype.ext_iff.mp (hax f ⟨x, Submodule.mem_top⟩ ⟨y, Submodule.mem_top⟩)

theorem freeScalarField_isWightman (m : ℝ) (hm : 0 < m) :
    (freeScalarField m hm).isNontrivial := by
  obtain ⟨f, hf⟩ := massShellRestriction_nonzero m hm
  refine ⟨(), f, ?_⟩
  change ¬ ∃ (c : ℂ), (freeScalarField m hm).fieldMap () f
    ⟨(freeScalarField m hm).vacuum, (freeScalarField m hm).vacuum_in_domain⟩ =
    ⟨c • (freeScalarField m hm).vacuum,
      (freeScalarField m hm).commonDomain.smul_mem c (freeScalarField m hm).vacuum_in_domain⟩
  intro ⟨c, hc⟩
  have heq : segalFieldFn m hm f (BoseFockSpace.vacuum (OneParticleSpace m hm)) =
      c • (BoseFockSpace.vacuum (OneParticleSpace m hm) : ScalarFockSpace m hm) := by
    have h := Subtype.ext_iff.mp hc
    exact h
  rw [segalFieldFn_vacuum] at heq
  set vac := BoseFockSpace.vacuum (OneParticleSpace m hm) with hvac_def
  set g := massShellRestriction m hm f with hg_def
  have hc_zero : c = 0 := by
    by_contra hc_ne
    have h0 : (BoseFockSpace.creation (OneParticleSpace m hm) g vac).1 0 = 0 :=
      BoseFockSpace.creation_vacuum_component _ _ 0
    have heq0 : (BoseFockSpace.creation (OneParticleSpace m hm) g vac).1 0 =
        (c • vac : ScalarFockSpace m hm).1 0 := congr_arg (·.1 0) heq
    rw [h0] at heq0
    have hvac0_ne : vac.1 0 ≠ 0 := by
      intro h_zero
      have hvac_zero : vac = 0 := by
        apply lp.ext; funext n
        show vac.1 n = 0
        match n with
        | 0 => exact h_zero
        | n + 1 =>
          change (BoseFockSpace.vacuum (OneParticleSpace m hm)).1 (n + 1) = 0
          simp only [BoseFockSpace.vacuum]
          exact lp.single_apply_ne 2 0 _ (by omega)
      have : ‖vac‖ = 0 := by rw [hvac_zero, norm_zero]
      linarith [BoseFockSpace.vacuum_norm (OneParticleSpace m hm)]
    exact hvac0_ne (smul_eq_zero.mp heq0.symm |>.resolve_left hc_ne)
  rw [hc_zero, zero_smul] at heq
  have hccr := BoseFockSpace.ccr_vacuum (OneParticleSpace m hm) g g
  rw [heq, BoseFockSpace.vacuum_annihilation, BoseFockSpace.creation_zero,
      BoseFockSpace.annihilation_zero] at hccr
  simp only [sub_zero] at hccr
  have h_inner_zero : (inner (𝕜 := ℂ) g g : ℂ) = 0 := by
    by_contra h_ne
    have hvac_ne : vac ≠ 0 := by
      intro h; have := congr_arg (‖·‖) h
      simp only [norm_zero] at this
      linarith [BoseFockSpace.vacuum_norm (OneParticleSpace m hm)]
    exact hvac_ne (smul_eq_zero.mp hccr.symm |>.resolve_left h_ne)
  exact hf (inner_self_eq_zero.mp h_inner_zero)

theorem freeScalarField_massGap (m : ℝ) (hm : 0 < m)
    (h_vanish_below_gap : ∀ (S : Set ℝ) (hS : MeasurableSet S), S ⊆ Set.Ioo 0 m →
      (freeScalarField m hm).spectralMeasureH.pvm.proj S hS = OrthogonalProjection.zero)
    (h_nonzero_above_gap :
      (freeScalarField m hm).spectralMeasureH.pvm.proj (Set.Ici m) measurableSet_Ici
        ≠ OrthogonalProjection.zero) :
    (freeScalarField m hm).hasMassGap m := by
  unfold WightmanTheory.hasMassGap HasMassGapB BorelPVM.HasGap
  exact ⟨hm, h_vanish_below_gap, h_nonzero_above_gap⟩

set_option maxHeartbeats 800000 in
theorem freeScalarField_twoPoint (m : ℝ) (hm : 0 < m)
    (f g : SchwartzSpace4) :
    smearedWightmanFunction (freeScalarField m hm) [((), f), ((), g)] =
    @inner ℂ (OneParticleSpace m hm) _ (massShellRestriction m hm f)
      (massShellRestriction m hm g) := by
  unfold smearedWightmanFunction WightmanTheory.applyFieldOps
  simp only [List.foldr_cons, List.foldr_nil]
  change @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _
    (BoseFockSpace.vacuum (OneParticleSpace m hm))
    (segalFieldFn m hm f (segalFieldFn m hm g
      (BoseFockSpace.vacuum (OneParticleSpace m hm)))) =
    @inner ℂ (OneParticleSpace m hm) _ (massShellRestriction m hm f)
      (massShellRestriction m hm g)
  rw [segalFieldFn_vacuum m hm g]
  change @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _
    (BoseFockSpace.vacuum (OneParticleSpace m hm))
    (BoseFockSpace.annihilation (OneParticleSpace m hm) (massShellRestriction m hm f)
      (BoseFockSpace.creation (OneParticleSpace m hm) (massShellRestriction m hm g)
        (BoseFockSpace.vacuum (OneParticleSpace m hm))) +
     BoseFockSpace.creation (OneParticleSpace m hm) (massShellRestriction m hm f)
      (BoseFockSpace.creation (OneParticleSpace m hm) (massShellRestriction m hm g)
        (BoseFockSpace.vacuum (OneParticleSpace m hm)))) = _
  have hccr := BoseFockSpace.ccr_vacuum (OneParticleSpace m hm)
    (massShellRestriction m hm f) (massShellRestriction m hm g)
  rw [BoseFockSpace.vacuum_annihilation, BoseFockSpace.creation_zero,
      sub_zero] at hccr
  rw [hccr]
  set cc := (@inner ℂ (OneParticleSpace m hm) _ (massShellRestriction m hm f)
    (massShellRestriction m hm g) : ℂ)
  set Y := BoseFockSpace.creation (OneParticleSpace m hm) (massShellRestriction m hm f)
    (BoseFockSpace.creation (OneParticleSpace m hm) (massShellRestriction m hm g)
      (BoseFockSpace.vacuum (OneParticleSpace m hm)))
  set vac := BoseFockSpace.vacuum (OneParticleSpace m hm)
  set v₀ : BosonNParticleSpace (OneParticleSpace m hm) 0 :=
    (UniformSpace.Completion.toComplL :
      BosonNParticleSpaceAlg (OneParticleSpace m hm) 0 →L[ℂ]
        BosonNParticleSpace (OneParticleSpace m hm) 0)
      (BoseFockSpace.vacuumAlg (OneParticleSpace m hm))
  have hvac_norm : ‖vac‖ = 1 := BoseFockSpace.vacuum_norm _
  have hvac_sq : @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _ vac vac =
      (1 : ℂ) := by
    exact BoseFockSpace.vacuum_inner_self (h := OneParticleSpace m hm)
  have h_add : @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _ vac (cc • vac + Y) =
      @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _ vac (cc • vac) +
      @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _ vac Y :=
    inner_add_right (𝕜 := ℂ) vac (cc • vac) Y
  have h_smul : @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _ vac (cc • vac) =
      cc * @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _ vac vac :=
    inner_smul_right (𝕜 := ℂ) vac vac cc
  have hY_zero : @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _ vac Y = 0 := by
    have h := lp.inner_single_left (𝕜 := ℂ) 0 v₀ Y
    change @inner ℂ (lp _ 2) _ (lp.single 2 0 v₀) Y = 0
    rw [h]
    change @inner ℂ _ _ v₀ (Y.1 0) = 0
    rw [BoseFockSpace.creation_sector0, inner_zero_right]
  rw [h_add, h_smul, hvac_sq, mul_one, hY_zero, add_zero]

end PhysProof

namespace PhysProof
assert_no_sorry OneParticleSpace
assert_no_sorry massShellMeasure
assert_no_sorry massShellEmbed_norm_le
assert_no_sorry massShellEmbed_norm_ge
assert_no_sorry massShellEmbed_polynomialBound
assert_no_sorry onShellEnergy_hasTemperateGrowth
assert_no_sorry massShellEmbed_hasTemperateGrowth
assert_no_sorry massShellRestrictionFn_memLp
assert_no_sorry onShellEnergy_sq
assert_no_sorry onShellEnergy_ge_mass
assert_no_sorry onShellEnergy_zero
assert_no_sorry onShellEnergy_eq_mass_iff
assert_no_sorry multiParticle_energy_bound
assert_no_sorry massShellDensity_pos
assert_no_sorry massShellMeasure_sigmaFinite
assert_no_sorry massShellMeasure_isOpenPosMeasure
assert_no_sorry massShellRestriction_nonzero
assert_no_sorry freeScalarField_massGap
assert_no_sorry freeScalarField_isWightman
assert_no_sorry freeScalarField_twoPoint
assert_no_sorry freeScalarField_fieldMap_map_smul_axiom
assert_no_sorry segalFieldFn_smul
assert_no_sorry creation_smul_full
assert_no_sorry annihilation_smul_full
assert_no_sorry freeScalarField_fieldMap_map_add_yields_false
assert_no_sorry segalFieldFn_map_add
assert_no_sorry segalFieldFn_mem_fp
assert_pure_kernel freeScalarField_fieldMap_map_smul_axiom
assert_pure_kernel segalFieldFn_smul
assert_pure_kernel creation_smul_full
assert_pure_kernel annihilation_smul_full
assert_pure_kernel freeScalarField_fieldMap_map_add_yields_false
assert_pure_kernel segalFieldFn_map_add
assert_pure_kernel segalFieldFn_mem_fp
assert_pure_kernel segalFieldFn_vacuum
assert_no_sorry toComplexSchwartz_zero
assert_no_sorry toComplexSchwartz_add
assert_no_sorry toComplexSchwartz_neg
assert_no_sorry toComplexSchwartz_sub
assert_no_sorry toComplexSchwartz_smul
assert_no_sorry massShellRestrictionFn_zero
assert_no_sorry massShellRestrictionFn_add
assert_no_sorry massShellRestrictionFn_neg
assert_no_sorry massShellRestrictionFn_sub
assert_no_sorry massShellRestrictionFn_smul
assert_no_sorry massShellRestriction_zero
assert_no_sorry massShellRestriction_add
assert_no_sorry massShellRestriction_neg
assert_no_sorry massShellRestriction_sub
assert_no_sorry massShellRestriction_smul
assert_no_sorry segalFieldFn_eq_segalField
assert_no_sorry segalFieldFn_zero_state
assert_no_sorry segalFieldFn_map_neg
assert_no_sorry segalFieldFn_map_sub
assert_no_sorry segalFieldFn_zero_test
assert_no_sorry segalFieldFn_add_test
assert_no_sorry segalFieldFn_neg_test
assert_no_sorry segalFieldFn_sub_test
assert_no_sorry segalFieldFn_smul_test
assert_no_sorry segalFieldFn_symmetric
assert_no_sorry segalFieldFn_vacuum_vev_zero
assert_no_sorry segalFieldFn_vacuum_inner_eq
assert_no_sorry segalFieldFn_vacuum_norm
assert_no_sorry segalFieldFn_commutator
assert_no_sorry oneParticle_inner_sub_swap_eq_two_I_mul_im
assert_no_sorry oneParticle_inner_eq_swap_iff_im_eq_zero
assert_no_sorry segalFieldFn_commutator_eq_two_I_im_smul
assert_no_sorry segalFieldFn_commutator_vacuum_vev
assert_no_sorry segalFieldFn_commute_iff_im_inner_eq_zero
assert_no_sorry freeScalarField_locality_iff_im_massShell_inner_eq_zero
assert_pure_kernel toComplexSchwartz_zero
assert_pure_kernel toComplexSchwartz_add
assert_pure_kernel toComplexSchwartz_neg
assert_pure_kernel toComplexSchwartz_sub
assert_pure_kernel toComplexSchwartz_smul
assert_pure_kernel massShellRestrictionFn_zero
assert_pure_kernel massShellRestrictionFn_add
assert_pure_kernel massShellRestrictionFn_neg
assert_pure_kernel massShellRestrictionFn_sub
assert_pure_kernel massShellRestrictionFn_smul
assert_pure_kernel massShellRestriction_zero
assert_pure_kernel massShellRestriction_add
assert_pure_kernel massShellRestriction_neg
assert_pure_kernel massShellRestriction_sub
assert_pure_kernel massShellRestriction_smul
assert_pure_kernel segalFieldFn_eq_segalField
assert_pure_kernel segalFieldFn_zero_state
assert_pure_kernel segalFieldFn_map_neg
assert_pure_kernel segalFieldFn_map_sub
assert_pure_kernel segalFieldFn_zero_test
assert_pure_kernel segalFieldFn_add_test
assert_pure_kernel segalFieldFn_neg_test
assert_pure_kernel segalFieldFn_sub_test
assert_pure_kernel segalFieldFn_smul_test
assert_pure_kernel segalFieldFn_symmetric
assert_pure_kernel segalFieldFn_vacuum_vev_zero
assert_pure_kernel segalFieldFn_vacuum_inner_eq
assert_pure_kernel segalFieldFn_vacuum_norm
assert_pure_kernel segalFieldFn_commutator
assert_pure_kernel oneParticle_inner_sub_swap_eq_two_I_mul_im
assert_pure_kernel oneParticle_inner_eq_swap_iff_im_eq_zero
assert_pure_kernel segalFieldFn_commutator_eq_two_I_im_smul
assert_pure_kernel segalFieldFn_commutator_vacuum_vev
assert_pure_kernel segalFieldFn_commute_iff_im_inner_eq_zero
assert_pure_kernel freeScalarField_locality_iff_im_massShell_inner_eq_zero
assert_no_sorry freeScalarField
assert_not_axiom freeScalarField uses freeScalarField_poincareRep_one_axiom
assert_not_axiom freeScalarField uses freeScalarField_momentum_selfAdjoint_axiom
assert_not_axiom freeScalarField uses freeScalarField_poincareRep_mul_axiom
assert_not_axiom freeScalarField uses freeScalarField_poincareRep_unitary_axiom
assert_not_axiom freeScalarField uses freeScalarField_energyMomentumOp_axiom
assert_not_axiom freeScalarField uses freeScalarField_translations_generated_axiom
assert_not_axiom freeScalarField uses freeScalarField_poincareRep_domain_axiom
assert_not_axiom freeScalarField uses freeScalarField_vacuum_unique_axiom
assert_not_axiom freeScalarField uses freeScalarField_jointSpectralMeasure_axiom
assert_not_axiom freeScalarField uses freeScalarField_spectralCondition_axiom
assert_not_axiom freeScalarField_vacuum_unique_axiom
  uses freeScalarField_jointSpectralMeasure_axiom
assert_not_axiom freeScalarField_vacuum_unique_axiom
  uses freeScalarField_spectralCondition_axiom
assert_not_axiom freeScalarField_vacuum_unique_axiom
  uses freeScalarField_energyMomentumOp_axiom
assert_not_axiom freeScalarField_vacuum_unique_axiom
  uses freeScalarField_translations_generated_axiom
assert_pure_kernel freeScalarField
assert_pure_kernel freeScalarField_isWightman
assert_pure_kernel freeScalarField_massGap
assert_pure_kernel freeScalarField_twoPoint

private theorem scalarOneParticle_spatial_nonidentity (m : ℝ) (hm : 0 < m) :
    ∃ t : ℝ, scalarOneParticlePoincare m hm (scalarCoordinateTranslation 1 t) ≠
      (LinearIsometry.id : OneParticleSpace m hm →ₗᵢ[ℂ] OneParticleSpace m hm) := by
  by_contra! hall
  obtain ⟨f, hf⟩ := massShellRestriction_nonzero m hm
  have hlim := massShellRestriction_spatialTranslation_weakMixing m hm 0 f f
  have hcoeff : (fun t : ℝ => inner ℂ (massShellRestriction m hm f)
      (massShellRestriction m hm (poincareActTestFn (scalarCoordinateTranslation 1 t) f))) =
      (fun _ : ℝ => inner ℂ (massShellRestriction m hm f) (massShellRestriction m hm f)) := by
    funext t
    have he := scalarOneParticlePoincare_restriction m hm (scalarCoordinateTranslation 1 t) f
    rw [hall t] at he
    change massShellRestriction m hm f =
      massShellRestriction m hm (poincareActTestFn (scalarCoordinateTranslation 1 t) f) at he
    exact congrArg (fun z => inner ℂ (massShellRestriction m hm f) z) he.symm
  change Filter.Tendsto (fun t : ℝ => inner ℂ (massShellRestriction m hm f)
    (massShellRestriction m hm (poincareActTestFn (scalarCoordinateTranslation 1 t) f)))
    Filter.atTop (nhds 0) at hlim
  rw [hcoeff] at hlim
  have hzero : inner ℂ (massShellRestriction m hm f) (massShellRestriction m hm f) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hlim
  exact hf (inner_self_eq_zero.mp hzero)

example : ∃ t : ℝ,
    scalarOneParticlePoincare 1 zero_lt_one (scalarCoordinateTranslation 1 t) ≠
      (LinearIsometry.id : OneParticleSpace 1 zero_lt_one →ₗᵢ[ℂ]
        OneParticleSpace 1 zero_lt_one) :=
  scalarOneParticle_spatial_nonidentity 1 zero_lt_one

assert_pure_kernel scalarOneParticle_coordinateTranslation_phase
assert_pure_kernel scalarOneParticle_spatial_nonidentity

end PhysProof
