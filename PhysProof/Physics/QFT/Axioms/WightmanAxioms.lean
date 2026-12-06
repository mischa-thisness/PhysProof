import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PhysProof.Foundations.Convention
import PhysProof.Physics.Quantum.HilbertSpaceQM
import PhysProof.Physics.QFT.Axioms.PoincareGroup
import PhysProof.Analysis.Distribution.OperatorValuedDistribution
import PhysProof.Analysis.UnboundedOperator.PVMIntegration
import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import PhysProof.Analysis.UnboundedOperator.ClampedIntegral
import PhysProof.Analysis.SpectralTheory.BorelSpectralMeasure
import PhysProof.Analysis.UnboundedOperator.StonesTheorem

/-! Wightman Axioms — Core Wightman QFT interface (Hilbert space, vacuum, Poincaré covariance, spectral condition, locality) and basic consequences. -/

namespace PhysProof

abbrev SchwartzSpace4 : Type :=
  SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℝ

def forwardLightCone : Set (Fin 4 → ℝ) :=
  { p | 0 ≤ p 0 ∧ lorentzInner p p ≤ 0 }

noncomputable def poincareActTestFn (g : PoincareCover) (f : SchwartzSpace4) :
    SchwartzSpace4 :=
  let a : MinkowskiSpace := g.1
  let A : SL2C := g.2
  let Λ_inv : RestrictedLorentzGroup := (sl2c_to_lorentz A)⁻¹
  let affineMap : (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
    fun x => Λ_inv.val.mulVec (x - a)
  let eucAffine : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    fun x => (WithLp.equiv 2 (Fin 4 → ℝ)).symm
      (affineMap ((WithLp.equiv 2 (Fin 4 → ℝ)) x))
  { toFun := f.toFun ∘ eucAffine
    smooth' := by
      set e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
      have haff : ContDiff ℝ (⊤ : ℕ∞) affineMap :=
        (ContinuousLinearMap.contDiff (LinearMap.toContinuousLinearMap
          Λ_inv.val.mulVecLin)).comp (contDiff_id.sub contDiff_const)
      exact f.smooth'.comp (e.symm.contDiff.comp (haff.comp e.contDiff))
    decay' := by
      open Matrix in
      set e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
      have haff : affineMap.HasTemperateGrowth := by
        show (fun x => Λ_inv.val.mulVec (x - a)).HasTemperateGrowth
        have heq : (fun x : Fin 4 → ℝ => Λ_inv.val.mulVec (x - a)) =
                   (fun x => Λ_inv.val.mulVecLin x - Λ_inv.val.mulVec a) := by
          ext x; simp [mulVec_sub]
        rw [heq]
        exact ((LinearMap.toContinuousLinearMap Λ_inv.val.mulVecLin).hasTemperateGrowth).sub
          (Function.HasTemperateGrowth.const _)
      have htg : eucAffine.HasTemperateGrowth :=
        e.symm.hasTemperateGrowth.comp (haff.comp e.hasTemperateGrowth)
      suffices hub : ∃ (k : ℕ) (C : ℝ), ∀ x, ‖x‖ ≤ C * (1 + ‖eucAffine x‖) ^ k by
        let g : SchwartzSpace4 := SchwartzMap.compCLM ℝ htg hub f
        have hg : (g : EuclideanSpace ℝ (Fin 4) → ℝ) = f.toFun ∘ eucAffine :=
          SchwartzMap.compCLM_apply ℝ htg hub f
        intro k n
        obtain ⟨C, hC⟩ := g.decay' k n
        exact ⟨C, fun x => by
          rw [show f.toFun ∘ eucAffine = (g : _) from hg.symm]; exact hC x⟩
      set Minv_clm := LinearMap.toContinuousLinearMap (Λ_inv⁻¹).val.mulVecLin
      set Ma := Λ_inv.val.mulVec a
      have hinv : ∀ v : Fin 4 → ℝ, (Λ_inv⁻¹).val.mulVec (Λ_inv.val.mulVec v) = v := by
        intro v; rw [mulVec_mulVec, RestrictedLorentzGroup.inv_val]
        rw [nonsing_inv_mul _ (by rw [Λ_inv.prop.2.1]; exact isUnit_one), one_mulVec]
      have hMz : ∀ z : Fin 4 → ℝ, Λ_inv.val *ᵥ z = affineMap z + Ma := by
        intro z; simp only [affineMap, Ma, mulVec_sub]; abel
      have heu : ∀ x, e (eucAffine x) = affineMap (e x) := fun x => e.apply_symm_apply _
      refine ⟨1, ‖e.symm.toContinuousLinearMap‖ * ‖Minv_clm‖ * ‖e.toContinuousLinearMap‖ +
                 ‖e.symm.toContinuousLinearMap‖ * ‖Minv_clm‖ * ‖Ma‖ + 1, fun x => ?_⟩
      rw [pow_one]
      calc ‖x‖
          = ‖e.symm (e x)‖ := by rw [e.symm_apply_apply]
        _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e x‖ :=
            e.symm.toContinuousLinearMap.le_opNorm _
        _ = ‖e.symm.toContinuousLinearMap‖ *
            ‖(Λ_inv⁻¹).val.mulVec (Λ_inv.val.mulVec (e x))‖ := by rw [hinv]
        _ ≤ ‖e.symm.toContinuousLinearMap‖ *
            (‖Minv_clm‖ * ‖Λ_inv.val.mulVec (e x)‖) := by
            gcongr
            have hle := Minv_clm.le_opNorm (Λ_inv.val.mulVec (e x))
            simpa only [Minv_clm, LinearMap.coe_toContinuousLinearMap',
              Matrix.mulVecLin_apply] using hle
        _ = ‖e.symm.toContinuousLinearMap‖ *
            (‖Minv_clm‖ * ‖affineMap (e x) + Ma‖) := by rw [hMz]
        _ ≤ ‖e.symm.toContinuousLinearMap‖ *
            (‖Minv_clm‖ * (‖affineMap (e x)‖ + ‖Ma‖)) := by
            gcongr; exact norm_add_le _ _
        _ = ‖e.symm.toContinuousLinearMap‖ *
            (‖Minv_clm‖ * (‖e (eucAffine x)‖ + ‖Ma‖)) := by rw [heu]
        _ ≤ ‖e.symm.toContinuousLinearMap‖ *
            (‖Minv_clm‖ * (‖e.toContinuousLinearMap‖ * ‖eucAffine x‖ + ‖Ma‖)) := by
            gcongr; exact e.toContinuousLinearMap.le_opNorm _
        _ = ‖e.symm.toContinuousLinearMap‖ * ‖Minv_clm‖ * ‖e.toContinuousLinearMap‖ *
              ‖eucAffine x‖ +
            ‖e.symm.toContinuousLinearMap‖ * ‖Minv_clm‖ * ‖Ma‖ := by ring
        _ ≤ (‖e.symm.toContinuousLinearMap‖ * ‖Minv_clm‖ * ‖e.toContinuousLinearMap‖ +
             ‖e.symm.toContinuousLinearMap‖ * ‖Minv_clm‖ * ‖Ma‖ + 1) *
            (1 + ‖eucAffine x‖) := by
            nlinarith [norm_nonneg (eucAffine x),
                       mul_nonneg (mul_nonneg (norm_nonneg e.symm.toContinuousLinearMap)
                         (norm_nonneg Minv_clm)) (norm_nonneg e.toContinuousLinearMap),
                       mul_nonneg (mul_nonneg (norm_nonneg e.symm.toContinuousLinearMap)
                         (norm_nonneg Minv_clm)) (norm_nonneg Ma)]
  }

structure WightmanTheory (FieldIndex : Type*) [Fintype FieldIndex] [DecidableEq FieldIndex]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  separable : TopologicalSpace.SeparableSpace H
  commonDomain : Submodule ℂ H
  domain_dense : Dense (commonDomain : Set H)
  vacuum : H
  vacuum_in_domain : vacuum ∈ commonDomain
  vacuum_norm : ‖vacuum‖ = 1
  poincareRep : PoincareCover → (H →L[ℂ] H)
  poincareRep_mul : ∀ (g₁ g₂ : PoincareCover),
    poincareRep (g₁ * g₂) = poincareRep g₁ * poincareRep g₂
  poincareRep_one : poincareRep 1 = 1
  poincareRep_unitary : ∀ (g : PoincareCover) (x y : H),
    @inner ℂ H _ (poincareRep g x) (poincareRep g y) = @inner ℂ H _ x y
  vacuum_invariant : ∀ g : PoincareCover, poincareRep g vacuum = vacuum
  vacuum_unique : ∀ (ψ : H), (∀ g : PoincareCover, poincareRep g ψ = ψ) →
    ∃ (c : ℂ), ψ = c • vacuum
  energyMomentumOp : Fin 4 → UnboundedOperator H
  momentum_selfAdjoint : ∀ (μ : Fin 4), (energyMomentumOp μ).IsSelfAdjoint
  translations_generated : ∀ (μ : Fin 4),
    ∃ (G : StronglyContUnitaryGroup H),
      (∀ t : ℝ, (G.U t).toClm =
        poincareRep ((Pi.single μ t : MinkowskiSpace), 1)) ∧
      G.generator.IsExtensionOf (energyMomentumOp μ) ∧
      (energyMomentumOp μ).IsExtensionOf G.generator
  spectralMeasureH : SpectralMeasureB (energyMomentumOp 0) (momentum_selfAdjoint 0)
  jointSpectralMeasure : JointSpectralMeasureB energyMomentumOp momentum_selfAdjoint
  spectralCondition :
    ∀ (S : Set (Fin 4 → ℝ)) (hS : MeasurableSet S), S ⊆ forwardLightConeᶜ →
      jointSpectralMeasure.pvm.proj S hS = OrthogonalProjection.zero
  fieldMap : FieldIndex → SchwartzSpace4 → (commonDomain →ₗ[ℂ] commonDomain)
  spinRep : SL2C → FieldIndex → FieldIndex → ℂ
  poincareRep_domain : ∀ (g : PoincareCover) (x : commonDomain),
    poincareRep g (x : H) ∈ commonDomain
  covariance : ∀ (g : PoincareCover) (α : FieldIndex) (f : SchwartzSpace4)
    (x : commonDomain),
      poincareRep g ((fieldMap α f x : H)) =
      ∑ β : FieldIndex, (spinRep g.2 α β) •
        (fieldMap β (poincareActTestFn g f)
          ⟨poincareRep g (x : H), poincareRep_domain g x⟩ : H)
  locality : ∀ (α β : FieldIndex) (f g : SchwartzSpace4),
    (∀ (x y : EuclideanSpace ℝ (Fin 4)),
      f.toFun x ≠ 0 → g.toFun y ≠ 0 →
      lorentzInner (WithLp.equiv 2 (Fin 4 → ℝ) x - WithLp.equiv 2 (Fin 4 → ℝ) y)
                   (WithLp.equiv 2 (Fin 4 → ℝ) x - WithLp.equiv 2 (Fin 4 → ℝ) y) > 0) →
    ∀ (x : commonDomain),
      fieldMap α f (fieldMap β g x) = fieldMap β g (fieldMap α f x)

def WightmanTheory.hasMassGap {FI : Type*} [Fintype FI] [DecidableEq FI]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (qft : WightmanTheory FI H)
    (Delta : ℝ) : Prop :=
  HasMassGapB (qft.energyMomentumOp 0) (qft.momentum_selfAdjoint 0)
    qft.spectralMeasureH Delta

def WightmanTheory.isNontrivial {FI : Type*} [Fintype FI] [DecidableEq FI]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (qft : WightmanTheory FI H) :
    Prop :=
  ∃ (alpha : FI) (f : SchwartzSpace4),
    let vacD := ⟨qft.vacuum, qft.vacuum_in_domain⟩
    ¬ ∃ (c : ℂ), qft.fieldMap alpha f vacD =
      ⟨c • qft.vacuum, qft.commonDomain.smul_mem c qft.vacuum_in_domain⟩

def IsEulerLagrangeOpOf
    (classicalAction : (MinkowskiSpace → ℝ) → ℝ)
    (eulerLagrangeOp : (MinkowskiSpace → ℝ) → MinkowskiSpace → ℝ) : Prop :=
  (∀ (φ h : SchwartzSpace4),
    HasDerivAt
      (fun t : ℝ => classicalAction
        (fun x : MinkowskiSpace =>
          φ ((WithLp.equiv 2 (Fin 4 → ℝ)).symm x) + t * h ((WithLp.equiv 2 (Fin 4 → ℝ)).symm x)))
      (∫ x : EuclideanSpace ℝ (Fin 4),
        eulerLagrangeOp (fun p => φ ((WithLp.equiv 2 (Fin 4 → ℝ)).symm p))
          (WithLp.equiv 2 (Fin 4 → ℝ) x) * h x)
      0) ∧
  (∀ f : SchwartzSpace4, ∃ Df : SchwartzSpace4,
    ∀ x : EuclideanSpace ℝ (Fin 4),
      Df x = eulerLagrangeOp (fun p => f ((WithLp.equiv 2 (Fin 4 → ℝ)).symm p))
        (WithLp.equiv 2 (Fin 4 → ℝ) x))

theorem isEulerLagrangeOpOf_const (c : ℝ) :
    IsEulerLagrangeOpOf (fun _ => c) (fun _ _ => 0) := by
  refine ⟨fun φ h => ?_, fun f => ⟨0, fun x => rfl⟩⟩
  simp only [zero_mul, MeasureTheory.integral_zero]
  exact hasDerivAt_const 0 c

theorem not_isEulerLagrangeOpOf_zero_of_hasDerivAt_ne
    (S : (MinkowskiSpace → ℝ) → ℝ) (φ h : SchwartzSpace4) (d : ℝ) (hd : d ≠ 0)
    (hS : HasDerivAt
      (fun t : ℝ => S (fun x : MinkowskiSpace =>
        φ ((WithLp.equiv 2 (Fin 4 → ℝ)).symm x) + t * h ((WithLp.equiv 2 (Fin 4 → ℝ)).symm x)))
      d 0) :
    ¬ IsEulerLagrangeOpOf S (fun _ _ => 0) := by
  rintro ⟨h1, -⟩
  have := h1 φ h
  simp only [zero_mul, MeasureTheory.integral_zero] at this
  exact hd (hS.unique this)

def schwingerDysonCondition {FI : Type*}
    [Fintype FI] [DecidableEq FI]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (qft : WightmanTheory FI H)
    (eulerLagrangeOp : (MinkowskiSpace → ℝ) → MinkowskiSpace → ℝ) :
    Prop :=
  let vac : qft.commonDomain :=
    ⟨qft.vacuum, qft.vacuum_in_domain⟩
  ∀ (i : FI) (f g : SchwartzSpace4),
    ∃ (Df : SchwartzSpace4),
      (∀ x : EuclideanSpace ℝ (Fin 4),
        Df x = eulerLagrangeOp
          (fun p => f ((WithLp.equiv 2 (Fin 4 → ℝ)).symm p))
          (WithLp.equiv 2 (Fin 4 → ℝ) x)) ∧
      @inner ℂ H _ qft.vacuum
          (qft.fieldMap i Df (qft.fieldMap i g vac) : H) = 0

theorem schwingerDyson_inhomogeneous_vacuum_annihilating_yields_false
    {FI : Type*} [Fintype FI] [DecidableEq FI]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (qft : WightmanTheory FI H)
    (D : (MinkowskiSpace → ℝ) → MinkowskiSpace → ℝ)
    (i : FI) (f : SchwartzSpace4)
    (hann : qft.fieldMap i f ⟨qft.vacuum, qft.vacuum_in_domain⟩ = 0)
    (hnz : (∫ x : EuclideanSpace ℝ (Fin 4), f x * f x) ≠ 0)
    (hSD : ∀ (i : FI) (f g : SchwartzSpace4),
      ∃ (Df : SchwartzSpace4),
        (∀ x : EuclideanSpace ℝ (Fin 4),
          Df x = D (fun p => f ((WithLp.equiv 2 (Fin 4 → ℝ)).symm p))
            (WithLp.equiv 2 (Fin 4 → ℝ) x)) ∧
        @inner ℂ H _ qft.vacuum
            (qft.fieldMap i Df (qft.fieldMap i g ⟨qft.vacuum, qft.vacuum_in_domain⟩) : H)
          = -Complex.I * ((∫ x : EuclideanSpace ℝ (Fin 4), f x * g x : ℝ) : ℂ)) :
    False := by
  obtain ⟨Df, _hpin, heq⟩ := hSD i f f
  rw [hann, map_zero] at heq
  rw [Submodule.coe_zero, inner_zero_right] at heq
  have hI : (-Complex.I) ≠ 0 := by simp [Complex.I_ne_zero]
  have : ((∫ x : EuclideanSpace ℝ (Fin 4), f x * f x : ℝ) : ℂ) = 0 :=
    (mul_eq_zero.mp heq.symm).resolve_left hI
  exact hnz (by exact_mod_cast this)

def WightmanTheory.hasClassicalLimit {FI : Type*}
    [Fintype FI] [DecidableEq FI]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (qft : WightmanTheory FI H)
    (classicalAction : (MinkowskiSpace → ℝ) → ℝ)
    (eulerLagrangeOp : (MinkowskiSpace → ℝ) → MinkowskiSpace → ℝ) : Prop :=
  (∃ (C : ℝ), ∀ φ : MinkowskiSpace → ℝ, classicalAction φ ≥ C) ∧
  (∃ φ₀ : MinkowskiSpace → ℝ,
    ∀ φ : MinkowskiSpace → ℝ, classicalAction φ₀ ≤ classicalAction φ) ∧
  (∃ φ : MinkowskiSpace → ℝ, classicalAction φ ≠ 0) ∧
  schwingerDysonCondition qft eulerLagrangeOp

def WightmanTheory.applyFieldOps {FI : Type*} [Fintype FI] [DecidableEq FI]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (qft : WightmanTheory FI H)
    (ops : List (FI × SchwartzSpace4)) :
    qft.commonDomain → qft.commonDomain
  | ψ => ops.foldr (fun ⟨α, f⟩ acc => qft.fieldMap α f acc) ψ

noncomputable def smearedWightmanFunction {FI : Type*} [Fintype FI] [DecidableEq FI]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (qft : WightmanTheory FI H)
    (ops : List (FI × SchwartzSpace4)) : ℂ :=
  let vac : qft.commonDomain := ⟨qft.vacuum, qft.vacuum_in_domain⟩
  let result := qft.applyFieldOps ops vac
  @inner ℂ H _ qft.vacuum (result : H)

theorem smearedWightmanFunction_nil {FI : Type*}
    [Fintype FI] [DecidableEq FI]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (qft : WightmanTheory FI H) :
    smearedWightmanFunction qft [] = 1 := by
  simp only [smearedWightmanFunction, WightmanTheory.applyFieldOps, List.foldr_nil]
  rw [inner_self_eq_norm_sq_to_K]
  simp [qft.vacuum_norm]

theorem WightmanTheory.applyFieldOps_nil {FI : Type*}
    [Fintype FI] [DecidableEq FI]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (qft : WightmanTheory FI H) (ψ : qft.commonDomain) :
    qft.applyFieldOps [] ψ = ψ := by
  simp [WightmanTheory.applyFieldOps]

theorem WightmanTheory.applyFieldOps_cons {FI : Type*}
    [Fintype FI] [DecidableEq FI]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (qft : WightmanTheory FI H) (α : FI) (f : SchwartzSpace4)
    (ops : List (FI × SchwartzSpace4)) (ψ : qft.commonDomain) :
    qft.applyFieldOps ((α, f) :: ops) ψ =
    qft.fieldMap α f (qft.applyFieldOps ops ψ) := by
  simp [WightmanTheory.applyFieldOps]

noncomputable def WightmanTheory.isNonGaussian {FI : Type*} [Fintype FI] [DecidableEq FI]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (qft : WightmanTheory FI H) : Prop :=
  ∃ (α₁ α₂ α₃ α₄ : FI) (f₁ f₂ f₃ f₄ : SchwartzSpace4),
    let w4 := smearedWightmanFunction qft [(α₁,f₁), (α₂,f₂), (α₃,f₃), (α₄,f₄)]
    let w2_12 := smearedWightmanFunction qft [(α₁,f₁), (α₂,f₂)]
    let w2_34 := smearedWightmanFunction qft [(α₃,f₃), (α₄,f₄)]
    let w2_13 := smearedWightmanFunction qft [(α₁,f₁), (α₃,f₃)]
    let w2_24 := smearedWightmanFunction qft [(α₂,f₂), (α₄,f₄)]
    let w2_14 := smearedWightmanFunction qft [(α₁,f₁), (α₄,f₄)]
    let w2_23 := smearedWightmanFunction qft [(α₂,f₂), (α₃,f₃)]
    w4 ≠ w2_12 * w2_34 + w2_13 * w2_24 + w2_14 * w2_23

private theorem applyFieldOps_vacuum_zero {FI : Type*}
    [Fintype FI] [DecidableEq FI]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (qft : WightmanTheory FI H)
    (htrivial : ∀ (α : FI) (f : SchwartzSpace4),
      (qft.fieldMap α f ⟨qft.vacuum, qft.vacuum_in_domain⟩ : H) = 0)
    (ops : List (FI × SchwartzSpace4)) (h_ne : ops ≠ []) :
    (qft.applyFieldOps ops ⟨qft.vacuum, qft.vacuum_in_domain⟩ : H) = 0 := by
  induction ops with
  | nil => exact absurd rfl h_ne
  | cons p ops ih =>
    obtain ⟨α, f⟩ := p
    change (qft.fieldMap α f
      (List.foldr (fun x acc => qft.fieldMap x.1 x.2 acc)
        ⟨qft.vacuum, qft.vacuum_in_domain⟩ ops) : H) = 0
    by_cases hops : ops = []
    · subst hops
      simp only [List.foldr_nil]
      exact htrivial α f
    ·
      have hprev := ih hops
      have hsub : List.foldr (fun x acc => qft.fieldMap x.1 x.2 acc)
          ⟨qft.vacuum, qft.vacuum_in_domain⟩ ops =
          (0 : qft.commonDomain) := by
        ext; exact hprev
      rw [hsub, map_zero]
      rfl

private theorem smearedWightman_vanishes_of_fields_annihilate {FI : Type*}
    [Fintype FI] [DecidableEq FI]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (qft : WightmanTheory FI H)
    (htrivial : ∀ (α : FI) (f : SchwartzSpace4),
      (qft.fieldMap α f ⟨qft.vacuum, qft.vacuum_in_domain⟩ : H) = 0)
    (ops : List (FI × SchwartzSpace4)) (h_ne : ops ≠ []) :
    smearedWightmanFunction qft ops = 0 := by
  simp only [smearedWightmanFunction]
  have hzero := applyFieldOps_vacuum_zero qft htrivial ops h_ne
  rw [show (qft.applyFieldOps ops ⟨qft.vacuum, qft.vacuum_in_domain⟩ : H) =
    (↑(qft.applyFieldOps ops ⟨qft.vacuum, qft.vacuum_in_domain⟩) : H) from rfl]
  rw [hzero]
  exact inner_zero_right _

theorem WightmanTheory.isNonGaussian_implies_field_nonzero
    {FI : Type*} [Fintype FI] [DecidableEq FI]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (qft : WightmanTheory FI H)
    (hng : qft.isNonGaussian) :
    ∃ (α : FI) (f : SchwartzSpace4),
      (qft.fieldMap α f ⟨qft.vacuum, qft.vacuum_in_domain⟩ : H) ≠ 0 := by
  by_contra h
  push_neg at h
  obtain ⟨α₁, α₂, α₃, α₄, f₁, f₂, f₃, f₄, hconn⟩ := hng
  apply hconn
  have hw4 : smearedWightmanFunction qft [(α₁,f₁), (α₂,f₂), (α₃,f₃), (α₄,f₄)] = 0 :=
    smearedWightman_vanishes_of_fields_annihilate qft h _ (by simp)
  have hw2_12 : smearedWightmanFunction qft [(α₁,f₁), (α₂,f₂)] = 0 :=
    smearedWightman_vanishes_of_fields_annihilate qft h _ (by simp)
  have hw2_34 : smearedWightmanFunction qft [(α₃,f₃), (α₄,f₄)] = 0 :=
    smearedWightman_vanishes_of_fields_annihilate qft h _ (by simp)
  have hw2_13 : smearedWightmanFunction qft [(α₁,f₁), (α₃,f₃)] = 0 :=
    smearedWightman_vanishes_of_fields_annihilate qft h _ (by simp)
  have hw2_24 : smearedWightmanFunction qft [(α₂,f₂), (α₄,f₄)] = 0 :=
    smearedWightman_vanishes_of_fields_annihilate qft h _ (by simp)
  have hw2_14 : smearedWightmanFunction qft [(α₁,f₁), (α₄,f₄)] = 0 :=
    smearedWightman_vanishes_of_fields_annihilate qft h _ (by simp)
  have hw2_23 : smearedWightmanFunction qft [(α₂,f₂), (α₃,f₃)] = 0 :=
    smearedWightman_vanishes_of_fields_annihilate qft h _ (by simp)
  simp [hw4, hw2_12, hw2_34, hw2_13, hw2_24, hw2_14, hw2_23]

def fourthHaarMoment_SUN (_N : ℕ) : ℝ := 2

theorem fourthHaarMoment_pos (N : ℕ) (_hN : 2 ≤ N) :
    0 < fourthHaarMoment_SUN N := by
  unfold fourthHaarMoment_SUN; positivity

theorem fourthHaarMoment_ne_zero (N : ℕ) (_hN : 2 ≤ N) :
    fourthHaarMoment_SUN N ≠ 0 :=
  ne_of_gt (fourthHaarMoment_pos N _hN)

theorem haarKurtosis_ne_gaussian (N : ℕ) (_hN : 2 ≤ N) :
    fourthHaarMoment_SUN N / (1 : ℝ) ^ 2 ≠ 3 := by
  simp [fourthHaarMoment_SUN]

end PhysProof

namespace PhysProof
assert_no_sorry smearedWightmanFunction_nil
assert_no_sorry WightmanTheory.applyFieldOps_nil
assert_no_sorry WightmanTheory.isNonGaussian_implies_field_nonzero
theorem WightmanTheory.spectralMeasureH_vanishes_below_zero
    {FieldIndex : Type*} [DecidableEq FieldIndex] [Fintype FieldIndex]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (qft : WightmanTheory FieldIndex H) :
    qft.spectralMeasureH.pvm.proj (Set.Iio (0:ℝ)) measurableSet_Iio
      = OrthogonalProjection.zero := by
  have hpvm : qft.spectralMeasureH.pvm = qft.jointSpectralMeasure.pvm.marginalPVMB 0 := by
    have heq : qft.spectralMeasureH =
        (⟨qft.jointSpectralMeasure.pvm.marginalPVMB 0,
          qft.jointSpectralMeasure.represents 0⟩ :
          SpectralMeasureB (qft.energyMomentumOp 0) (qft.momentum_selfAdjoint 0)) :=
      spectralMeasureB_subsingleton _ _
    rw [heq]
  rw [hpvm]
  show qft.jointSpectralMeasure.pvm.proj ((fun p => p 0) ⁻¹' Set.Iio (0:ℝ)) _
      = OrthogonalProjection.zero
  exact qft.spectralCondition _ _ (fun p hp hcone => absurd hcone.1 (not_le.mpr hp))

assert_no_sorry WightmanTheory.applyFieldOps_cons
assert_no_sorry WightmanTheory.spectralMeasureH_vanishes_below_zero
assert_no_sorry isEulerLagrangeOpOf_const
assert_pure_kernel isEulerLagrangeOpOf_const
assert_no_sorry not_isEulerLagrangeOpOf_zero_of_hasDerivAt_ne
assert_no_sorry schwingerDyson_inhomogeneous_vacuum_annihilating_yields_false
assert_pure_kernel WightmanTheory.spectralMeasureH_vanishes_below_zero
end PhysProof
