import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Physics.QFT.Axioms.CPTTheorem
import PhysProof.Physics.QFT.Axioms.PCTOperatorCriteria
import PhysProof.Physics.QFT.Axioms.SchwingerFamilyControls
import PhysProof.Physics.QFT.Axioms.SchwingerHierarchyControls
import PhysProof.Physics.QFT.FreeField.FreeSchwingerOSAxioms
import PhysProof.Physics.QFT.FreeField.PCTScalarVectorControl
import PhysProof.Physics.QFT.PCT.Examples
import PhysProof.Physics.QFT.Reconstruction.Theorem

/-! Fermion PCT and Massless OS Reconstruction — Graded-local spinor PCT (entire boosts, Θ²=U(0,-1)) and massless 4D OS reconstruction (spatial clustering, no gap); Phase-1 typed-sorry statements with controls and witnesses. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate ENNReal InnerProductSpace PhysProof.GNS.PosForm SchwartzMap

namespace PhysProof.FermionPCTAndMasslessOS

section GradedPCT

def fermiPhase (isFermi : Bool) : ℂ :=
  if isFermi then Complex.I else 1

def gradedLocalitySign (a b : Bool) : ℂ :=
  if a && b then -1 else 1

def fermiParitySign (isFermi : Bool) : ℂ :=
  if isFermi then -1 else 1

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure GradedWightmanTheory (FieldIndex : Type*) [Fintype FieldIndex] [DecidableEq FieldIndex]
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
  isFermi : FieldIndex → Bool
  fieldMap : FieldIndex → SchwartzSpace4 → (commonDomain →ₗ[ℂ] commonDomain)
  spinRep : SL2C → FieldIndex → FieldIndex → ℂ
  spinRep_grading : ∀ (A : SL2C) (α β : FieldIndex),
    isFermi α ≠ isFermi β → spinRep A α β = 0
  poincareRep_domain : ∀ (g : PoincareCover) (x : commonDomain),
    poincareRep g (x : H) ∈ commonDomain
  covariance : ∀ (g : PoincareCover) (α : FieldIndex) (f : SchwartzSpace4)
    (x : commonDomain),
      poincareRep g ((fieldMap α f x : H)) =
      ∑ β : FieldIndex, (spinRep g.2 α β) •
        (fieldMap β (poincareActTestFn g f)
          ⟨poincareRep g (x : H), poincareRep_domain g x⟩ : H)
  gradedLocality : ∀ (α β : FieldIndex) (f g : SchwartzSpace4),
    (∀ (x y : EuclideanSpace ℝ (Fin 4)),
      f.toFun x ≠ 0 → g.toFun y ≠ 0 →
      lorentzInner (WithLp.equiv 2 (Fin 4 → ℝ) x - WithLp.equiv 2 (Fin 4 → ℝ) y)
                   (WithLp.equiv 2 (Fin 4 → ℝ) x - WithLp.equiv 2 (Fin 4 → ℝ) y) > 0) →
    ∀ (x : commonDomain),
      fieldMap α f (fieldMap β g x) =
        gradedLocalitySign (isFermi α) (isFermi β) • fieldMap β g (fieldMap α f x)

variable {FI : Type*} [Fintype FI] [DecidableEq FI]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace GradedWightmanTheory

def vacuumVector (qft : GradedWightmanTheory FI H) : qft.commonDomain :=
  ⟨qft.vacuum, qft.vacuum_in_domain⟩

def applyFieldOps (qft : GradedWightmanTheory FI H) (ops : List (FI × SchwartzSpace4))
    (ψ : qft.commonDomain) : qft.commonDomain :=
  ops.foldr (fun ⟨α, f⟩ acc => qft.fieldMap α f acc) ψ

def fieldWord (qft : GradedWightmanTheory FI H) (ops : List (FI × SchwartzSpace4)) :
    qft.commonDomain :=
  qft.applyFieldOps ops qft.vacuumVector

def vacuumDomain (qft : GradedWightmanTheory FI H) : Submodule ℂ H :=
  Submodule.span ℂ (Set.range fun ops => (qft.fieldWord ops : H))

def isNontrivial (qft : GradedWightmanTheory FI H) : Prop :=
  ∃ (α : FI) (f : SchwartzSpace4),
    ¬ ∃ (c : ℂ), qft.fieldMap α f qft.vacuumVector =
      ⟨c • qft.vacuum, qft.commonDomain.smul_mem c qft.vacuum_in_domain⟩

theorem fieldWord_nil (qft : GradedWightmanTheory FI H) :
    qft.fieldWord [] = qft.vacuumVector := rfl

theorem fieldWord_cons (qft : GradedWightmanTheory FI H) (α : FI) (f : SchwartzSpace4)
    (ops : List (FI × SchwartzSpace4)) :
    qft.fieldWord ((α, f) :: ops) = qft.fieldMap α f (qft.fieldWord ops) := rfl

theorem fieldWord_mem_vacuumDomain (qft : GradedWightmanTheory FI H)
    (ops : List (FI × SchwartzSpace4)) : (qft.fieldWord ops : H) ∈ qft.vacuumDomain :=
  Submodule.subset_span ⟨ops, rfl⟩

theorem vacuumDomain_le_commonDomain (qft : GradedWightmanTheory FI H) :
    qft.vacuumDomain ≤ qft.commonDomain := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨ops, rfl⟩
  exact (qft.fieldWord ops).property

def smearedWightmanFunction (qft : GradedWightmanTheory FI H)
    (ops : List (FI × SchwartzSpace4)) : ℂ :=
  @inner ℂ H _ qft.vacuum (qft.fieldWord ops : H)

def toWightman (qft : GradedWightmanTheory FI H) (hbose : ∀ α : FI, qft.isFermi α = false) :
    WightmanTheory FI H where
  separable := qft.separable
  commonDomain := qft.commonDomain
  domain_dense := qft.domain_dense
  vacuum := qft.vacuum
  vacuum_in_domain := qft.vacuum_in_domain
  vacuum_norm := qft.vacuum_norm
  poincareRep := qft.poincareRep
  poincareRep_mul := qft.poincareRep_mul
  poincareRep_one := qft.poincareRep_one
  poincareRep_unitary := qft.poincareRep_unitary
  vacuum_invariant := qft.vacuum_invariant
  vacuum_unique := qft.vacuum_unique
  energyMomentumOp := qft.energyMomentumOp
  momentum_selfAdjoint := qft.momentum_selfAdjoint
  translations_generated := qft.translations_generated
  spectralMeasureH := qft.spectralMeasureH
  jointSpectralMeasure := qft.jointSpectralMeasure
  spectralCondition := qft.spectralCondition
  fieldMap := qft.fieldMap
  spinRep := qft.spinRep
  poincareRep_domain := qft.poincareRep_domain
  covariance := qft.covariance
  locality := fun α β f g hsep x => by
    have h := qft.gradedLocality α β f g hsep x
    rw [hbose α, hbose β] at h
    simpa [gradedLocalitySign] using h

theorem toWightman_fieldWord (qft : GradedWightmanTheory FI H)
    (hbose : ∀ α : FI, qft.isFermi α = false) (ops : List (FI × SchwartzSpace4)) :
    ((qft.toWightman hbose).fieldWord ops : H) = (qft.fieldWord ops : H) := by
  induction ops with
  | nil => rfl
  | cons p ops ih =>
    obtain ⟨α, f⟩ := p
    have hx : (qft.toWightman hbose).fieldWord ops = qft.fieldWord ops := Subtype.ext ih
    change (qft.fieldMap α f ((qft.toWightman hbose).fieldWord ops) : H) =
      (qft.fieldMap α f (qft.fieldWord ops) : H)
    rw [hx]

theorem toWightman_vacuumDomain (qft : GradedWightmanTheory FI H)
    (hbose : ∀ α : FI, qft.isFermi α = false) :
    (qft.toWightman hbose).vacuumDomain = qft.vacuumDomain := by
  change Submodule.span ℂ (Set.range fun ops => ((qft.toWightman hbose).fieldWord ops : H)) =
    Submodule.span ℂ (Set.range fun ops => (qft.fieldWord ops : H))
  congr 1

end GradedWightmanTheory

def toGradedTheory (qft : WightmanTheory FI H) : GradedWightmanTheory FI H where
  separable := qft.separable
  commonDomain := qft.commonDomain
  domain_dense := qft.domain_dense
  vacuum := qft.vacuum
  vacuum_in_domain := qft.vacuum_in_domain
  vacuum_norm := qft.vacuum_norm
  poincareRep := qft.poincareRep
  poincareRep_mul := qft.poincareRep_mul
  poincareRep_one := qft.poincareRep_one
  poincareRep_unitary := qft.poincareRep_unitary
  vacuum_invariant := qft.vacuum_invariant
  vacuum_unique := qft.vacuum_unique
  energyMomentumOp := qft.energyMomentumOp
  momentum_selfAdjoint := qft.momentum_selfAdjoint
  translations_generated := qft.translations_generated
  spectralMeasureH := qft.spectralMeasureH
  jointSpectralMeasure := qft.jointSpectralMeasure
  spectralCondition := qft.spectralCondition
  isFermi := fun _ => false
  fieldMap := qft.fieldMap
  spinRep := qft.spinRep
  spinRep_grading := fun _ _ _ h => absurd rfl h
  poincareRep_domain := qft.poincareRep_domain
  covariance := qft.covariance
  gradedLocality := fun α β f g hsep x => by
    simpa [gradedLocalitySign] using qft.locality α β f g hsep x

theorem toGradedTheory_fieldWord (qft : WightmanTheory FI H) (ops : List (FI × SchwartzSpace4)) :
    ((toGradedTheory qft).fieldWord ops : H) = (qft.fieldWord ops : H) := by
  induction ops with
  | nil => rfl
  | cons p ops ih =>
    obtain ⟨α, f⟩ := p
    have hx : (toGradedTheory qft).fieldWord ops = qft.fieldWord ops := Subtype.ext ih
    change (qft.fieldMap α f ((toGradedTheory qft).fieldWord ops) : H) =
      (qft.fieldMap α f (qft.fieldWord ops) : H)
    rw [hx]

theorem toGradedTheory_vacuumDomain (qft : WightmanTheory FI H) :
    (toGradedTheory qft).vacuumDomain = qft.vacuumDomain := by
  change Submodule.span ℂ (Set.range fun ops => ((toGradedTheory qft).fieldWord ops : H)) =
    Submodule.span ℂ (Set.range fun ops => (qft.fieldWord ops : H))
  congr 1

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure GradedHermitianCyclicFields (qft : GradedWightmanTheory FI H) where
  starIndex : FI → FI
  starIndex_involutive : Function.Involutive starIndex
  starIndex_grading : ∀ α : FI, qft.isFermi (starIndex α) = qft.isFermi α
  hermitian : ∀ (α : FI) (f : SchwartzSpace4) (ψ χ : qft.commonDomain),
    @inner ℂ H _ (qft.fieldMap α f ψ : H) (χ : H) =
      @inner ℂ H _ (ψ : H) (qft.fieldMap (starIndex α) f χ : H)
  tempered : ∀ (α : FI) (ψ χ : qft.commonDomain),
    ∃ T : SchwartzSpace4 →L[ℝ] ℂ, ∀ f, T f = @inner ℂ H _ (ψ : H) (qft.fieldMap α f χ : H)
  cyclic : Dense (qft.vacuumDomain : Set H)
  complexBoost : ℂ → Matrix FI FI ℂ
  complexBoost_differentiable : ∀ α β, Differentiable ℂ fun z => complexBoost z α β
  complexBoost_ofReal : ∀ t : ℝ, complexBoost t = Matrix.of (qft.spinRep (zBoost t))

namespace GradedHermitianCyclicFields

def pctMatrix {qft : GradedWightmanTheory FI H}
    (hF : GradedHermitianCyclicFields qft) : Matrix FI FI ℂ :=
  Matrix.of (qft.spinRep (zRotation Real.pi)) * hF.complexBoost (Real.pi * Complex.I)

theorem complexBoost_grading {qft : GradedWightmanTheory FI H}
    (hF : GradedHermitianCyclicFields qft) {α β : FI} (h : qft.isFermi α ≠ qft.isFermi β)
    (z : ℂ) : hF.complexBoost z α β = 0 := by
  have heq : (fun w => hF.complexBoost w α β) = fun _ => 0 :=
    PCT.eq_of_eq_on_real (hF.complexBoost_differentiable α β) (differentiable_const 0) fun t => by
      have ht := congrFun (congrFun (hF.complexBoost_ofReal t) α) β
      exact ht.trans (qft.spinRep_grading (zBoost t) α β h)
  exact congrFun heq z

def toBosonic {qft : GradedWightmanTheory FI H} (hbose : ∀ α : FI, qft.isFermi α = false)
    (hF : GradedHermitianCyclicFields qft) : HermitianCyclicFields (qft.toWightman hbose) where
  starIndex := hF.starIndex
  starIndex_involutive := hF.starIndex_involutive
  hermitian := hF.hermitian
  tempered := hF.tempered
  cyclic := by
    rw [GradedWightmanTheory.toWightman_vacuumDomain]
    exact hF.cyclic
  complexBoost := hF.complexBoost
  complexBoost_differentiable := hF.complexBoost_differentiable
  complexBoost_ofReal := hF.complexBoost_ofReal

end GradedHermitianCyclicFields

def toGradedFields {qft : WightmanTheory FI H} (hF : HermitianCyclicFields qft) :
    GradedHermitianCyclicFields (toGradedTheory qft) where
  starIndex := hF.starIndex
  starIndex_involutive := hF.starIndex_involutive
  starIndex_grading := fun _ => rfl
  hermitian := hF.hermitian
  tempered := hF.tempered
  cyclic := by
    rw [toGradedTheory_vacuumDomain]
    exact hF.cyclic
  complexBoost := hF.complexBoost
  complexBoost_differentiable := hF.complexBoost_differentiable
  complexBoost_ofReal := hF.complexBoost_ofReal

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure AntiunitaryOperator (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  toFun : H → H
  antilinear : ∀ (α β : ℂ) (x y : H),
    toFun (α • x + β • y) = starRingEnd ℂ α • toFun x + starRingEnd ℂ β • toFun y
  antiunitary : ∀ (x y : H), @inner ℂ H _ (toFun x) (toFun y) = @inner ℂ H _ y x
  bijective : Function.Bijective toFun

namespace AntiunitaryOperator

theorem map_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Θ : AntiunitaryOperator H) : Θ.toFun 0 = 0 := by
  have h := Θ.antilinear 0 0 0 0
  simpa using h

theorem map_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Θ : AntiunitaryOperator H) (x y : H) : Θ.toFun (x + y) = Θ.toFun x + Θ.toFun y := by
  have h := Θ.antilinear 1 1 x y
  simpa using h

theorem map_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Θ : AntiunitaryOperator H) (c : ℂ) (x : H) :
    Θ.toFun (c • x) = starRingEnd ℂ c • Θ.toFun x := by
  have h := Θ.antilinear c 0 x 0
  simpa using h

theorem preserves_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Θ : AntiunitaryOperator H) (x : H) : ‖Θ.toFun x‖ = ‖x‖ := by
  have h := Θ.antiunitary x x
  rw [@inner_self_eq_norm_sq_to_K ℂ H, @inner_self_eq_norm_sq_to_K ℂ H] at h
  have h2 : ‖Θ.toFun x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

theorem continuous {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Θ : AntiunitaryOperator H) : Continuous Θ.toFun := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr fun ε hε =>
    ⟨ε, hε, fun y hy => ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have hsub : Θ.toFun y - Θ.toFun x = Θ.toFun (y - x) := by
    have h := Θ.antilinear 1 (-1) y x
    simpa [sub_eq_add_neg] using h.symm
  rw [hsub, Θ.preserves_norm]
  exact hy

end AntiunitaryOperator

def toAntiunitary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Θ : CPTOperator H) : AntiunitaryOperator H where
  toFun := Θ.toFun
  antilinear := Θ.antilinear
  antiunitary := Θ.antiunitary
  bijective := Θ.bijective

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure IsGradedPCTOperator {qft : GradedWightmanTheory FI H}
    (hF : GradedHermitianCyclicFields qft) (Θ : AntiunitaryOperator H) : Prop where
  vacuum_fixed : Θ.toFun qft.vacuum = qft.vacuum
  square_eq_rotation_two_pi : ∀ x : H,
    Θ.toFun (Θ.toFun x) = qft.poincareRep ((0 : MinkowskiSpace), (-1 : SL2C)) x
  poincare_reversal : ∀ (g : PoincareCover) (v : H),
    Θ.toFun (qft.poincareRep g v) =
      qft.poincareRep ((-g.1 : MinkowskiSpace), g.2) (Θ.toFun v)
  domain_stable : ∀ v, v ∈ qft.vacuumDomain → Θ.toFun v ∈ qft.vacuumDomain
  field_reflection : ∀ (α : FI) (f : SchwartzSpace4) (v : H) (hv : v ∈ qft.vacuumDomain),
    Θ.toFun (qft.fieldMap α f ⟨v, qft.vacuumDomain_le_commonDomain hv⟩ : H) =
      fermiPhase (qft.isFermi α) • ∑ β, hF.pctMatrix (hF.starIndex α) β •
        (qft.fieldMap β (totalReflect f)
          ⟨Θ.toFun v, qft.vacuumDomain_le_commonDomain (domain_stable v hv)⟩ : H)

theorem IsGradedPCTOperator.toFun_eq {qft : GradedWightmanTheory FI H}
    {hF : GradedHermitianCyclicFields qft} {Θ Ψ : AntiunitaryOperator H}
    (hΘ : IsGradedPCTOperator hF Θ) (hΨ : IsGradedPCTOperator hF Ψ) :
    Θ.toFun = Ψ.toFun := by
  have hword : ∀ ops, Θ.toFun (qft.fieldWord ops : H) = Ψ.toFun (qft.fieldWord ops : H) := by
    intro ops
    induction ops with
    | nil => exact hΘ.vacuum_fixed.trans hΨ.vacuum_fixed.symm
    | cons p ops ih =>
      obtain ⟨α, f⟩ := p
      have hmem := qft.fieldWord_mem_vacuumDomain ops
      rw [qft.fieldWord_cons]
      refine (hΘ.field_reflection α f _ hmem).trans
        (Eq.trans ?_ (hΨ.field_reflection α f _ hmem).symm)
      have hx : (⟨Θ.toFun (qft.fieldWord ops : H),
          qft.vacuumDomain_le_commonDomain (hΘ.domain_stable _ hmem)⟩ : qft.commonDomain) =
          ⟨Ψ.toFun (qft.fieldWord ops : H),
            qft.vacuumDomain_le_commonDomain (hΨ.domain_stable _ hmem)⟩ := Subtype.ext ih
      refine congrArg (fermiPhase (qft.isFermi α) • ·) (Finset.sum_congr rfl fun β _ => ?_)
      exact congrArg (fun x : qft.commonDomain => hF.pctMatrix (hF.starIndex α) β •
        (qft.fieldMap β (totalReflect f) x : H)) hx
  have hspan : ∀ v ∈ (qft.vacuumDomain : Set H), Θ.toFun v = Ψ.toFun v := by
    intro v hv
    have hv' : v ∈ Submodule.span ℂ (Set.range fun ops => (qft.fieldWord ops : H)) := hv
    clear hv
    induction hv' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ops, rfl⟩ := hx
      exact hword ops
    | zero => exact Θ.map_zero.trans Ψ.map_zero.symm
    | add x y _ _ ihx ihy =>
      exact (Θ.map_add x y).trans ((congrArg₂ (· + ·) ihx ihy).trans (Ψ.map_add x y).symm)
    | smul c x _ ihx =>
      exact (Θ.map_smul c x).trans
        ((congrArg (starRingEnd ℂ c • ·) ihx).trans (Ψ.map_smul c x).symm)
  exact Continuous.ext_on hF.cyclic Θ.continuous Ψ.continuous hspan

theorem bosonic_poincareRep_neg_one_eq_id {qft : WightmanTheory FI H}
    (hF : HermitianCyclicFields qft) (x : H) :
    qft.poincareRep ((0 : MinkowskiSpace), (-1 : SL2C)) x = x := by
  let g : PoincareCover := ((0 : MinkowskiSpace), (-1 : SL2C))
  change qft.poincareRep g x = x
  have hact : ∀ f : SchwartzSpace4, poincareActTestFn g f = f := fun f => by
    ext y
    change f ((WithLp.equiv 2 (Fin 4 → ℝ)).symm
      (((sl2c_to_lorentz (-1 : SL2C))⁻¹).val.mulVec
        ((WithLp.equiv 2 (Fin 4 → ℝ)) y - 0))) = f y
    have hL : sl2c_to_lorentz (-1 : SL2C) = 1 := by
      apply Subtype.ext
      change sl2cToLorentzMatrix (-1 : SL2C) = 1
      ext μ ν
      have hdiag := PCTScalarVectorControl.sl2cToLorentzMatrix_of_diagonal
        (A := (-1 : SL2C)) (a := (-1 : ℂ)) (d := (-1 : ℂ)) (by
          ext i j
          fin_cases i <;> fin_cases j <;> simp)
      rw [hdiag]
      fin_cases μ <;> fin_cases ν <;> norm_num
    rw [hL, inv_one, RestrictedLorentzGroup.one_val, sub_zero, Matrix.one_mulVec,
      Equiv.symm_apply_apply]
  have hword : ∀ ops, qft.poincareRep g (qft.fieldWord ops : H) = qft.fieldWord ops := by
    intro ops
    induction ops with
    | nil => exact qft.vacuum_invariant g
    | cons p ops ih =>
      obtain ⟨α, f⟩ := p
      rw [qft.fieldWord_cons, qft.covariance g α f (qft.fieldWord ops), hact]
      have hx : (⟨qft.poincareRep g (qft.fieldWord ops : H),
          qft.poincareRep_domain g (qft.fieldWord ops)⟩ : qft.commonDomain) =
          qft.fieldWord ops := Subtype.ext ih
      rw [hx]
      have hspin := PCT.spinRep_neg_one hF α f (qft.fieldWord ops)
      simpa [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hspin
  have hspan : ∀ v ∈ (qft.vacuumDomain : Set H), qft.poincareRep g v = v := by
    intro v hv
    have hv' : v ∈ Submodule.span ℂ (Set.range fun ops => (qft.fieldWord ops : H)) := hv
    clear hv
    induction hv' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ops, rfl⟩ := hx
      exact hword ops
    | zero => exact map_zero _
    | add x y _ _ ihx ihy => rw [map_add, ihx, ihy]
    | smul c x _ ihx => rw [map_smul, ihx]
  exact congrFun (Continuous.ext_on hF.cyclic (qft.poincareRep g).continuous continuous_id hspan) x

theorem bosonic_gradedPCT_of_pct {qft : WightmanTheory FI H} {hF : HermitianCyclicFields qft}
    {Θ : CPTOperator H} (hΘ : IsPCTOperator hF Θ) :
    IsGradedPCTOperator (toGradedFields hF) (toAntiunitary Θ) where
  vacuum_fixed := hΘ.vacuum_fixed
  square_eq_rotation_two_pi := fun x =>
    (Θ.involution x).trans (bosonic_poincareRep_neg_one_eq_id hF x).symm
  poincare_reversal := hΘ.poincare_reversal
  domain_stable := fun v hv => by
    rw [toGradedTheory_vacuumDomain] at hv ⊢
    exact hΘ.domain_stable v hv
  field_reflection := fun α f v hv => by
    have hv' : v ∈ qft.vacuumDomain := by rwa [toGradedTheory_vacuumDomain] at hv
    have hr := hΘ.field_reflection α f v hv'
    change Θ.toFun (qft.fieldMap α f ⟨v, qft.vacuumDomain_le_commonDomain hv'⟩ : H) =
      (1 : ℂ) • ∑ β, hF.pctMatrix (hF.starIndex α) β •
        (qft.fieldMap β (totalReflect f)
          ⟨Θ.toFun v, qft.vacuumDomain_le_commonDomain (hΘ.domain_stable v hv')⟩ : H)
    rw [one_smul]
    exact hr

theorem pct_of_bosonic_gradedPCT {qft : WightmanTheory FI H} {hF : HermitianCyclicFields qft}
    {Θ : AntiunitaryOperator H} (hΘ : IsGradedPCTOperator (toGradedFields hF) Θ) :
    ∃ Θ₀ : CPTOperator H, Θ₀.toFun = Θ.toFun ∧ IsPCTOperator hF Θ₀ := by
  refine ⟨⟨Θ.toFun, Θ.antilinear, Θ.antiunitary, fun x =>
    (hΘ.square_eq_rotation_two_pi x).trans (bosonic_poincareRep_neg_one_eq_id hF x)⟩, rfl, ?_⟩
  refine ⟨hΘ.vacuum_fixed, hΘ.poincare_reversal, fun v hv => ?_, fun α f v hv => ?_⟩
  · have hv' : v ∈ (toGradedTheory qft).vacuumDomain := by
      rw [toGradedTheory_vacuumDomain]
      exact hv
    have hs := hΘ.domain_stable v hv'
    rwa [toGradedTheory_vacuumDomain] at hs
  · have hv' : v ∈ (toGradedTheory qft).vacuumDomain := by
      rw [toGradedTheory_vacuumDomain]
      exact hv
    have hr := hΘ.field_reflection α f v hv'
    change Θ.toFun (qft.fieldMap α f ⟨v, qft.vacuumDomain_le_commonDomain hv⟩ : H) =
      (1 : ℂ) • ∑ β, hF.pctMatrix (hF.starIndex α) β •
        (qft.fieldMap β (totalReflect f)
          ⟨Θ.toFun v, qft.vacuumDomain_le_commonDomain
            ((toGradedTheory_vacuumDomain qft) ▸ hΘ.domain_stable v hv')⟩ : H) at hr
    rw [one_smul] at hr
    exact hr

def GradedWightmanForwardTubeProperty (qft : GradedWightmanTheory FI H) : Prop :=
  ∀ (n : ℕ) (α : Fin n → FI), ∃ F : (Fin n → Fin 4 → ℂ) → ℂ,
    DifferentiableOn ℂ F (OSSchwartz.orderedTube n) ∧
      (∀ (z : Fin n → Fin 4 → ℂ) (c : Fin 4 → ℂ), F (fun i μ => z i μ + c μ) = F z) ∧
      ∀ f : Fin n → SchwartzSpace4,
        Tendsto (fun ε : ℝ => ∫ x : Fin n → EuclideanSpace ℝ (Fin 4),
          F (OSSchwartz.tubeApproach ε x) * ∏ i, ((f i (x i) : ℝ) : ℂ)) (𝓝[>] 0)
            (𝓝 (qft.smearedWightmanFunction (List.ofFn fun i => (α i, f i))))

theorem graded_wightman_forward_tube_analyticity (qft : GradedWightmanTheory FI H)
    (hF : GradedHermitianCyclicFields qft) :
    GradedWightmanForwardTubeProperty qft := by
  sorry

theorem graded_spin_statistics (qft : GradedWightmanTheory FI H)
    (hF : GradedHermitianCyclicFields qft) (α : FI) (f : SchwartzSpace4)
    (x : qft.commonDomain) :
    ∑ β, qft.spinRep (-1) α β • qft.fieldMap β f x =
      fermiParitySign (qft.isFermi α) • qft.fieldMap α f x := by
  sorry

theorem graded_pct_theorem (qft : GradedWightmanTheory FI H)
    (hF : GradedHermitianCyclicFields qft) :
    ∃ Θ : AntiunitaryOperator H, IsGradedPCTOperator hF Θ := by
  sorry

theorem exists_nontrivial_fermionic_gradedWightmanTheory :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (qft : GradedWightmanTheory (Bool × Fin 2) H) (_ : GradedHermitianCyclicFields qft),
      (∀ α, qft.isFermi α = true) ∧
      (∀ α β, qft.spinRep (-1) α β = if α = β then (-1 : ℂ) else 0) ∧
      qft.isNontrivial := by
  sorry

end GradedPCT

section GradedPCTWitnessesAndControls

def scalarVectorGradedTheory (m : ℝ) (hm : 0 < m) :
    GradedWightmanTheory PCTScalarVectorControl.Index (ScalarFockSpace m hm) :=
  toGradedTheory (PCTScalarVectorControl.scalarVectorTheory m hm)

def scalarVectorGradedTheoryUnit :
    GradedWightmanTheory PCTScalarVectorControl.Index (ScalarFockSpace 1 one_pos) :=
  scalarVectorGradedTheory 1 one_pos

def scalarVectorGradedFields (m : ℝ) (hm : 0 < m) :
    GradedHermitianCyclicFields (scalarVectorGradedTheory m hm) :=
  toGradedFields (PCTScalarVectorControl.scalarVectorFields m hm)

def scalarVectorGradedFieldsUnit :
    GradedHermitianCyclicFields scalarVectorGradedTheoryUnit :=
  scalarVectorGradedFields 1 one_pos

theorem scalarVectorGradedTheory_nontrivial :
    scalarVectorGradedTheoryUnit.isNontrivial ∧
      Matrix.of (scalarVectorGradedTheoryUnit.spinRep (zRotation Real.pi)) ≠ 1 := by
  refine ⟨?_, PCTExamples.scalarVector_spin_nontrivial 1 one_pos⟩
  obtain ⟨α, f, h⟩ := freeScalarField_isWightman 1 one_pos
  exact ⟨none, f, h⟩

theorem scalarVectorGradedFields_nontrivial :
    scalarVectorGradedFieldsUnit.pctMatrix (some 0) (some 0) = -1 := by
  change (PCTScalarVectorControl.scalarVectorFields 1 one_pos).pctMatrix (some 0) (some 0) = -1
  have h := PCTScalarVectorControl.scalarVector_pctMatrix 1 one_pos
  rw [h]
  simp [PCTScalarVectorControl.blockEntry]

theorem scalarVectorGraded_isGradedPCTOperator :
    IsGradedPCTOperator scalarVectorGradedFieldsUnit
      (toAntiunitary (FreeScalarCPT.operator 1 one_pos)) :=
  bosonic_gradedPCT_of_pct (PCTScalarVectorControl.scalarVector_isPCTOperator 1 one_pos)

theorem scalarVectorGraded_pct_nontrivial :
    (toAntiunitary (FreeScalarCPT.operator 1 one_pos)).toFun ≠ id := by
  intro h
  set Θ := toAntiunitary (FreeScalarCPT.operator 1 one_pos)
  set Ω := scalarVectorGradedTheoryUnit.vacuum
  have h1 : Θ.toFun (Complex.I • Ω) = (-Complex.I) • Ω := by
    rw [Θ.map_smul, Complex.conj_I, scalarVectorGraded_isGradedPCTOperator.vacuum_fixed]
  have h2 : Θ.toFun (Complex.I • Ω) = Complex.I • Ω := congrFun h (Complex.I • Ω)
  have h3 : (2 * Complex.I) • Ω = 0 := by
    have h4 : Complex.I • Ω - (-Complex.I) • Ω = 0 := sub_eq_zero.mpr (h2.symm.trans h1)
    rw [← sub_smul] at h4
    simpa [two_mul] using h4
  have hΩ : Ω ≠ 0 := fun hz => by
    have hn : ‖Ω‖ = 1 := scalarVectorGradedTheoryUnit.vacuum_norm
    rw [hz, norm_zero] at hn
    norm_num at hn
  exact mul_ne_zero two_ne_zero Complex.I_ne_zero ((smul_eq_zero.mp h3).resolve_right hΩ)

def diracSpinRep (A : SL2C) : (Bool × Fin 2) → (Bool × Fin 2) → ℂ
  | (false, i), (false, j) => A.val.transpose i j
  | (true, i), (true, j) => A.val.conjTranspose i j
  | _, _ => 0

def diracStarIndex : (Bool × Fin 2) → (Bool × Fin 2) := fun p => (!p.1, p.2)

def diracComplexBoost (z : ℂ) : Matrix (Bool × Fin 2) (Bool × Fin 2) ℂ :=
  Matrix.of fun α β => if α.1 = β.1 then PCTExamples.spinorBoost z α.2 β.2 else 0

def diracPctMatrix : Matrix (Bool × Fin 2) (Bool × Fin 2) ℂ :=
  Matrix.of (diracSpinRep (zRotation Real.pi)) * diracComplexBoost (Real.pi * Complex.I)

theorem diracSpinRep_one : Matrix.of (diracSpinRep 1) = 1 := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;> fin_cases i <;> fin_cases j <;> simp [diracSpinRep]

theorem diracSpinRep_mul (A B : SL2C) :
    Matrix.of (diracSpinRep (A * B)) = Matrix.of (diracSpinRep B) * Matrix.of (diracSpinRep A) := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  cases b₁ <;> cases b₂ <;>
    simp [diracSpinRep, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      mul_comm]

theorem diracSpinRep_neg_one : Matrix.of (diracSpinRep (-1)) = -1 := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;> fin_cases i <;> fin_cases j <;> simp [diracSpinRep]

theorem diracSpinRep_star_compat (A : SL2C) (α β : Bool × Fin 2) :
    starRingEnd ℂ (diracSpinRep A α β) = diracSpinRep A (diracStarIndex α) (diracStarIndex β) := by
  rcases α with ⟨b₁, i⟩
  rcases β with ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;> simp [diracSpinRep, diracStarIndex]

theorem diracComplexBoost_differentiable (α β : Bool × Fin 2) :
    Differentiable ℂ fun z => diracComplexBoost z α β := by
  rcases α with ⟨b₁, i⟩
  rcases β with ⟨b₂, j⟩
  by_cases h : b₁ = b₂
  · subst h
    fin_cases i <;> fin_cases j <;>
      (dsimp only;
       simp only [diracComplexBoost, Matrix.of_apply, ite_true, PCTExamples.spinorBoost,
         Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue];
       fun_prop)
  · simp [diracComplexBoost, h, differentiable_const]

theorem diracComplexBoost_ofReal (t : ℝ) :
    diracComplexBoost t = Matrix.of (diracSpinRep (zBoost t)) := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂
  · have h := congrFun (congrFun (PCTExamples.spinorBoost_transpose t) i) j
    simpa [diracComplexBoost, diracSpinRep] using h
  · simp [diracComplexBoost, diracSpinRep]
  · simp [diracComplexBoost, diracSpinRep]
  · have h := congrFun (congrFun (PCTExamples.spinorBoost_conjTranspose t) i) j
    simpa [diracComplexBoost, diracSpinRep] using h

theorem diracPctMatrix_eq :
    diracPctMatrix = Matrix.diagonal fun p : Bool × Fin 2 => if p.1 then (-1 : ℂ) else 1 := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  rw [diracPctMatrix, Matrix.mul_apply, Fintype.sum_prod_type]
  cases b₁ <;> cases b₂
  · have h := congrFun (congrFun PCTExamples.undotted_sign i) j
    rw [Matrix.mul_apply] at h
    simpa [diracSpinRep, diracComplexBoost, Matrix.diagonal_apply, Matrix.one_apply] using h
  · simp [diracSpinRep, diracComplexBoost]
  · simp [diracSpinRep, diracComplexBoost]
  · have h := congrFun (congrFun PCTExamples.dotted_sign i) j
    rw [Matrix.mul_apply] at h
    have h' : ∑ x : Fin 2, (zRotation Real.pi).val.conjTranspose i x *
        PCTExamples.spinorBoost (Real.pi * Complex.I) x j =
        if i = j then (-1 : ℂ) else 0 := by
      by_cases hij : i = j <;> simpa [hij] using h
    simpa [diracSpinRep, diracComplexBoost, Matrix.diagonal_apply] using h'

theorem diracPctMatrix_double_apply_eq_neg_one (α γ : Bool × Fin 2) :
    ∑ β : Bool × Fin 2, starRingEnd ℂ (diracPctMatrix (diracStarIndex α) β) *
      diracPctMatrix (diracStarIndex β) γ = -(if α = γ then (1 : ℂ) else 0) := by
  rw [diracPctMatrix_eq]
  rcases α with ⟨b₁, i⟩
  rcases γ with ⟨b₂, j⟩
  rw [Fintype.sum_prod_type]
  cases b₁ <;> cases b₂ <;> fin_cases i <;> fin_cases j <;>
    simp [diracStarIndex, Matrix.diagonal_apply, Fin.sum_univ_two]

def fermionTwoModeTheta (x : EuclideanSpace ℂ (Fin 4)) : EuclideanSpace ℂ (Fin 4) :=
  (WithLp.equiv 2 (Fin 4 → ℂ)).symm
    ![conj (x 0), -(Complex.I * conj (x 2)), Complex.I * conj (x 1), -conj (x 3)]

def fermionTwoModeParity (x : EuclideanSpace ℂ (Fin 4)) : EuclideanSpace ℂ (Fin 4) :=
  (WithLp.equiv 2 (Fin 4 → ℂ)).symm ![x 0, -x 1, -x 2, x 3]

theorem fermionTwoModeTheta_square (x : EuclideanSpace ℂ (Fin 4)) :
    fermionTwoModeTheta (fermionTwoModeTheta x) = fermionTwoModeParity x := by
  apply (WithLp.equiv 2 (Fin 4 → ℂ)).injective
  funext i
  fin_cases i <;>
    simp [fermionTwoModeTheta, fermionTwoModeParity, ← mul_assoc, Complex.I_mul_I]

def fermionTwoModeAntiunitary : AntiunitaryOperator (EuclideanSpace ℂ (Fin 4)) where
  toFun := fermionTwoModeTheta
  antilinear := fun α β x y => by
    apply (WithLp.equiv 2 (Fin 4 → ℂ)).injective
    funext i
    fin_cases i <;>
      simp [fermionTwoModeTheta, map_add, map_mul] <;> ring
  antiunitary := fun x y => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, Fin.sum_univ_four, Fin.sum_univ_four]
    simp [fermionTwoModeTheta, Complex.conj_I]
    ring_nf
    simp [Complex.I_sq]
  bijective := by
    have h4 : ∀ x, fermionTwoModeTheta (fermionTwoModeTheta
        (fermionTwoModeTheta (fermionTwoModeTheta x))) = x := fun x => by
      rw [fermionTwoModeTheta_square, fermionTwoModeTheta_square]
      apply (WithLp.equiv 2 (Fin 4 → ℂ)).injective
      funext i
      fin_cases i <;> simp [fermionTwoModeParity]
    exact Function.bijective_iff_has_inverse.mpr
      ⟨fun x => fermionTwoModeTheta (fermionTwoModeTheta (fermionTwoModeTheta x)), h4, h4⟩

theorem fermionTwoModeAntiunitary_not_involution :
    let e₁ : EuclideanSpace ℂ (Fin 4) := EuclideanSpace.single 1 1
    fermionTwoModeAntiunitary.toFun (fermionTwoModeAntiunitary.toFun e₁) = -e₁ ∧
      fermionTwoModeAntiunitary.toFun (fermionTwoModeAntiunitary.toFun e₁) ≠ e₁ := by
  dsimp only
  set e₁ : EuclideanSpace ℂ (Fin 4) := EuclideanSpace.single 1 1
  have h1 : fermionTwoModeAntiunitary.toFun (fermionTwoModeAntiunitary.toFun e₁) = -e₁ := by
    change fermionTwoModeTheta (fermionTwoModeTheta e₁) = -e₁
    rw [fermionTwoModeTheta_square]
    apply (WithLp.equiv 2 (Fin 4 → ℂ)).injective
    funext i
    fin_cases i <;> simp [fermionTwoModeParity, e₁]
  refine ⟨h1, fun h2 => ?_⟩
  have h3 := congrFun (congrArg (WithLp.equiv 2 (Fin 4 → ℂ)) (h1.symm.trans h2)) 1
  simp [e₁] at h3
  norm_num at h3

def fermionTwoModePsi (x : EuclideanSpace ℂ (Fin 4)) : EuclideanSpace ℂ (Fin 4) :=
  (WithLp.equiv 2 (Fin 4 → ℂ)).symm ![x 1, 0, x 0 + x 3, -x 1]

def fermionTwoModePsiStar (x : EuclideanSpace ℂ (Fin 4)) : EuclideanSpace ℂ (Fin 4) :=
  (WithLp.equiv 2 (Fin 4 → ℂ)).symm ![x 2, x 0 - x 3, 0, x 2]

theorem fermionTwoMode_car_and_pct (x y : EuclideanSpace ℂ (Fin 4)) :
    @inner ℂ _ _ (fermionTwoModePsi x) y = @inner ℂ _ _ x (fermionTwoModePsiStar y) ∧
    fermionTwoModePsi (fermionTwoModePsi x) = 0 ∧
    fermionTwoModePsi (fermionTwoModePsiStar x) +
      fermionTwoModePsiStar (fermionTwoModePsi x) = (2 : ℂ) • x ∧
    fermionTwoModeTheta (fermionTwoModePsi x) =
      (-Complex.I) • fermionTwoModePsiStar (fermionTwoModeTheta x) ∧
    fermionTwoModeTheta (fermionTwoModePsiStar x) =
      Complex.I • fermionTwoModePsi (fermionTwoModeTheta x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, Fin.sum_univ_four, Fin.sum_univ_four]
    simp [fermionTwoModePsi, fermionTwoModePsiStar]
    ring
  · apply (WithLp.equiv 2 (Fin 4 → ℂ)).injective
    funext i
    fin_cases i <;> simp [fermionTwoModePsi]
  · apply (WithLp.equiv 2 (Fin 4 → ℂ)).injective
    funext i
    fin_cases i <;> simp [fermionTwoModePsi, fermionTwoModePsiStar] <;> ring
  · apply (WithLp.equiv 2 (Fin 4 → ℂ)).injective
    funext i
    fin_cases i <;>
      simp [fermionTwoModeTheta, fermionTwoModePsi, fermionTwoModePsiStar,
        ← mul_assoc, Complex.I_mul_I]
  · apply (WithLp.equiv 2 (Fin 4 → ℂ)).injective
    funext i
    fin_cases i <;>
      simp [fermionTwoModeTheta, fermionTwoModePsi, fermionTwoModePsiStar,
        ← mul_assoc, Complex.I_mul_I]
    ring

theorem fermion_involutive_pct_impossible {FI : Type*} [Fintype FI] [DecidableEq FI]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (qft : GradedWightmanTheory FI H) (hF : GradedHermitianCyclicFields qft)
    (α : FI) (hα : qft.isFermi α = true) (f : SchwartzSpace4)
    (hnz : (qft.fieldMap α f qft.vacuumVector : H) ≠ 0)
    (hspinor : ∀ γ : FI,
      ∑ β : FI, starRingEnd ℂ (hF.pctMatrix (hF.starIndex α) β) *
        hF.pctMatrix (hF.starIndex β) γ = -(if α = γ then (1 : ℂ) else 0)) :
    ¬ ∃ Θ : CPTOperator H,
      Θ.toFun qft.vacuum = qft.vacuum ∧
      ∃ hdom : ∀ v, v ∈ qft.vacuumDomain → Θ.toFun v ∈ qft.vacuumDomain,
        ∀ (β : FI) (g : SchwartzSpace4) (v : H) (hv : v ∈ qft.vacuumDomain),
          Θ.toFun (qft.fieldMap β g ⟨v, qft.vacuumDomain_le_commonDomain hv⟩ : H) =
            fermiPhase (qft.isFermi β) • ∑ γ, hF.pctMatrix (hF.starIndex β) γ •
              (qft.fieldMap γ (totalReflect g)
                ⟨Θ.toFun v, qft.vacuumDomain_le_commonDomain (hdom v hv)⟩ : H) := by
  rintro ⟨Θ, hvac, hdom, hrefl⟩
  have hΩ : qft.vacuum ∈ qft.vacuumDomain := qft.fieldWord_mem_vacuumDomain []
  have hΩv : (⟨qft.vacuum, qft.vacuumDomain_le_commonDomain hΩ⟩ : qft.commonDomain) =
      qft.vacuumVector := rfl
  have h1 := hrefl α f qft.vacuum hΩ
  have hΘΩ : (⟨Θ.toFun qft.vacuum, qft.vacuumDomain_le_commonDomain (hdom _ hΩ)⟩ :
      qft.commonDomain) = qft.vacuumVector := Subtype.ext hvac
  rw [hΩv, hΘΩ] at h1
  have h2 := congrArg Θ.toFun h1
  rw [Θ.involution] at h2
  have hsmul : ∀ (c : ℂ) (x : H), Θ.toFun (c • x) = starRingEnd ℂ c • Θ.toFun x := fun c x =>
    (toAntiunitary Θ).map_smul c x
  have hadd : ∀ x y : H, Θ.toFun (x + y) = Θ.toFun x + Θ.toFun y := (toAntiunitary Θ).map_add
  have hsum : ∀ (s : Finset FI) (u : FI → H), Θ.toFun (∑ β ∈ s, u β) = ∑ β ∈ s, Θ.toFun (u β) := by
    intro s u
    induction s using Finset.cons_induction with
    | empty => exact (toAntiunitary Θ).map_zero
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, hadd, ih]
  rw [hsmul, hsum] at h2
  have hterm : ∀ β : FI,
      Θ.toFun (hF.pctMatrix (hF.starIndex α) β •
        (qft.fieldMap β (totalReflect f) qft.vacuumVector : H)) =
      (starRingEnd ℂ (hF.pctMatrix (hF.starIndex α) β) * fermiPhase (qft.isFermi β)) •
        ∑ γ, hF.pctMatrix (hF.starIndex β) γ •
          (qft.fieldMap γ f qft.vacuumVector : H) := fun β => by
    rw [hsmul]
    nth_rewrite 1 [← hΩv]
    rw [hrefl β (totalReflect f) qft.vacuum hΩ, totalReflect_totalReflect, hΘΩ, smul_smul]
  simp_rw [hterm] at h2
  have hphase : ∀ β : FI,
      starRingEnd ℂ (hF.pctMatrix (hF.starIndex α) β) * fermiPhase (qft.isFermi β) =
      starRingEnd ℂ (hF.pctMatrix (hF.starIndex α) β) * Complex.I := fun β => by
    by_cases hβ : qft.isFermi β = true
    · simp [fermiPhase, hβ]
    · have hne : qft.isFermi (hF.starIndex α) ≠ qft.isFermi β := by
        rw [hF.starIndex_grading, hα]
        exact fun heq => hβ heq.symm
      have hzero : hF.pctMatrix (hF.starIndex α) β = 0 := by
        rw [GradedHermitianCyclicFields.pctMatrix, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun δ _ => ?_
        by_cases hδ : qft.isFermi δ = true
        · have hne2 : qft.isFermi δ ≠ qft.isFermi β := fun heq => hβ (heq.symm.trans hδ)
          rw [hF.complexBoost_grading hne2, mul_zero]
        · have hne1 : qft.isFermi (hF.starIndex α) ≠ qft.isFermi δ := by
            rw [hF.starIndex_grading, hα]
            exact fun heq => hδ heq.symm
          rw [Matrix.of_apply, qft.spinRep_grading (zRotation Real.pi) _ _ hne1, zero_mul]
      simp [hzero]
  simp_rw [hphase] at h2
  have h3 : (qft.fieldMap α f qft.vacuumVector : H) =
      ∑ γ : FI, (∑ β : FI, starRingEnd ℂ (hF.pctMatrix (hF.starIndex α) β) *
        hF.pctMatrix (hF.starIndex β) γ) • (qft.fieldMap γ f qft.vacuumVector : H) := by
    rw [h2, hα]
    simp only [fermiPhase, ite_true, Complex.conj_I, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun β _ => ?_
    congr 1
    linear_combination (-(starRingEnd ℂ (hF.pctMatrix (hF.starIndex α) β) *
      hF.pctMatrix (hF.starIndex β) γ)) * Complex.I_mul_I
  simp_rw [hspinor] at h3
  have h4 : (qft.fieldMap α f qft.vacuumVector : H) =
      -(qft.fieldMap α f qft.vacuumVector : H) := by
    simpa [ite_smul, neg_smul, Finset.sum_ite_eq] using h3
  have h5 : (2 : ℂ) • (qft.fieldMap α f qft.vacuumVector : H) = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h4]
    exact add_neg_cancel _
  exact hnz ((smul_eq_zero.mp h5).resolve_left two_ne_zero)

end GradedPCTWitnessesAndControls

section MasslessOSReconstruction

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure IsMasslessReconstruction {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : OSSchwartz.TensorType ι) (S : OSSchwartz.Family ι) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (qft : WightmanTheory ι H) : Prop where
  hermitian : ∃ hF : HermitianCyclicFields qft, hF.starIndex = id
  nontrivial : qft.isNontrivial
  spin : ∃ ρ, Bridge.IsLorentzForm T ρ ∧ ∀ A i j,
    qft.spinRep A i j = ρ (Spin.complexify ((sl2c_to_lorentz A)⁻¹).val) i j
  continuous_rep : ∀ ψ : H, Continuous fun g : PoincareCover => qft.poincareRep g ψ
  vacuum_unique : ∀ ψ : H, (∀ a : MinkowskiSpace, qft.poincareRep (a, 1) ψ = ψ) →
    ∃ c : ℂ, ψ = c • qft.vacuum
  continuation : ∀ (n : ℕ) (α : Fin n → ι), ∃ F, OSSchwartz.IsFamilyContinuation T qft S n α F ∧
    ∀ K : Set (Fin n → Fin 4 → ℝ), IsCompact K →
      (∀ y ∈ K, (fun i μ => (y i μ : ℂ) * Complex.I) ∈ OSSchwartz.orderedTube n) →
        ∃ (C : ℝ) (M : ℕ), ∀ x : Fin n → Fin 4 → ℝ, ∀ y ∈ K,
          ‖F fun i μ => (x i μ : ℂ) + (y i μ : ℂ) * Complex.I‖ ≤ C * (1 + ‖x‖) ^ M

def HasMasslessReconstructedFamily {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : OSSchwartz.TensorType ι) (S : OSSchwartz.Family ι) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (qft : WightmanTheory ι H), Nonempty (HermitianCyclicFields qft) ∧
      qft.isNontrivial ∧ OSSchwartz.FamilySchwingerTie T S qft

def HasMasslessReconstructedTheory (S : OSSchwartz.Hierarchy) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (qft : WightmanTheory Unit H), Nonempty (HermitianCyclicFields qft) ∧
      qft.isNontrivial ∧ OSSchwartz.SchwingerTie S qft

theorem isMasslessReconstruction_of_gapped {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : OSSchwartz.TensorType ι} {S : OSSchwartz.Family ι} {Δ : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {qft : WightmanTheory ι H}
    (h : Bridge.IsReconstruction T S Δ qft) :
    IsMasslessReconstruction T S qft where
  hermitian := h.hermitian
  nontrivial := h.nontrivial
  spin := h.spin
  continuous_rep := h.continuous_rep
  vacuum_unique := h.vacuum_unique
  continuation := h.continuation

theorem IsMasslessReconstruction.hasMasslessReconstructedFamily {ι : Type} [Fintype ι]
    [DecidableEq ι] {T : OSSchwartz.TensorType ι} {S : OSSchwartz.Family ι} {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {qft : WightmanTheory ι H}
    (h : IsMasslessReconstruction T S qft) :
    HasMasslessReconstructedFamily T S :=
  have ⟨hF, _⟩ := h.hermitian
  ⟨H, inferInstance, inferInstance, inferInstance, qft, ⟨hF⟩, h.nontrivial,
    fun n α => have ⟨F, hF, _⟩ := h.continuation n α; ⟨F, hF⟩⟩

theorem HasMasslessReconstructedFamily.toTheory {S : OSSchwartz.Hierarchy}
    (h : HasMasslessReconstructedFamily OSSchwartz.scalarType S.toFamily) :
    HasMasslessReconstructedTheory S := by
  obtain ⟨H, i1, i2, i3, qft, hF, hnt, htie⟩ := h
  refine ⟨H, i1, i2, i3, qft, hF, hnt, fun n => ?_⟩
  obtain ⟨F, hc⟩ := htie n fun _ => ()
  refine ⟨F, hc.holomorphic, hc.boundary_value, fun f hf => ?_⟩
  have he := hc.euclidean_value f hf
  have hw : ∏ _i : Fin n, OSSchwartz.scalarType.wick () = 1 :=
    Finset.prod_eq_one fun _ _ => ite_eq_left rfl
  rw [hw, one_mul] at he
  exact he

theorem IsMasslessReconstruction.expectation_unique {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : OSSchwartz.TensorType ι} {S : OSSchwartz.Family ι} {H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    {qft : WightmanTheory ι H} {qft' : WightmanTheory ι H'}
    (h : IsMasslessReconstruction T S qft) (h' : IsMasslessReconstruction T S qft')
    (n : ℕ) (α : Fin n → ι) (f : Fin n → SchwartzSpace4) :
    smearedWightmanFunction qft (List.ofFn fun i => (α i, f i)) =
      smearedWightmanFunction qft' (List.ofFn fun i => (α i, f i)) :=
  have ⟨_, hF, _⟩ := h.continuation n α
  have ⟨_, hF', _⟩ := h'.continuation n α
  (Bridge.continuation_unique hF hF').2 f

def freeMassiveTubeFamily :
    Bridge.TubeFamily OSSchwartz.scalarType
      (Bridge.cS OSSchwartz.scalarType (FreeSchwinger.hierarchy 1 one_pos).toFamily) :=
  Classical.choice (Bridge.exists_tubeFamily_of
    (Bridge.complexFamily_of
      (FreeSchwinger.freeField_family_meets_reconstruction_hypotheses 1 one_pos).1))

def freeMassiveReconstructedTheory :
    WightmanTheory Unit
      (freeMassiveTubeFamily.data
        (Bridge.complexFamily_of
          (FreeSchwinger.freeField_family_meets_reconstruction_hypotheses 1 one_pos).1)).Space :=
  let h := FreeSchwinger.freeField_family_meets_reconstruction_hypotheses 1 one_pos
  let hC := Bridge.complexFamily_of h.1
  let hS := freeMassiveTubeFamily.data_spectral hC
  let L := freeMassiveTubeFamily.link hC
    (Bridge.complexClustering_of OSSchwartz.scalarType h.2.1)
  let hU := Gap.uniqueVacuum hS one_pos L
  GNS.WightmanData.theory hS hU

theorem freeMassiveReconstructed_isMassless :
    IsMasslessReconstruction OSSchwartz.scalarType
      (FreeSchwinger.hierarchy 1 one_pos).toFamily freeMassiveReconstructedTheory := by
  let h := FreeSchwinger.freeField_family_meets_reconstruction_hypotheses 1 one_pos
  let hC := Bridge.complexFamily_of h.1
  let hS := freeMassiveTubeFamily.data_spectral hC
  let L := freeMassiveTubeFamily.link hC
    (Bridge.complexClustering_of OSSchwartz.scalarType h.2.1)
  let hU := Gap.uniqueVacuum hS one_pos L
  obtain ⟨i, hi⟩ := h.2.2
  have hN := Bridge.isNontrivial_of h.1 freeMassiveTubeFamily hU hi
  exact
    { hermitian := GNS.WightmanData.exists_hermitianCyclicFields hS hU
        (freeMassiveTubeFamily.data_entireBoost hC)
      nontrivial := hN
      spin := ⟨Spin.lorentzRep OSSchwartz.scalarType,
        Bridge.isLorentzForm OSSchwartz.scalarType, fun _ _ _ => rfl⟩
      continuous_rep := (freeMassiveTubeFamily.data hC).continuous_rep_joint
        (Bridge.continuous_spin OSSchwartz.scalarType)
      vacuum_unique := Gap.uniqueVacuum_translation hS one_pos L
      continuation := fun n α => ⟨freeMassiveTubeFamily.kernel n α,
        Bridge.isFamilyContinuation h.1 freeMassiveTubeFamily hU n α,
        fun K hK hKC => freeMassiveTubeFamily.growth n α K hK fun y hy =>
          Bridge.orderedCone_of_tube (hKC y hy)⟩ }

theorem freeMassiveReconstructed_nontrivial : freeMassiveReconstructedTheory.isNontrivial :=
  freeMassiveReconstructed_isMassless.nontrivial

theorem freeMassive_isMasslessReconstruction :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (qft : WightmanTheory Unit H),
      IsMasslessReconstruction OSSchwartz.scalarType
        (FreeSchwinger.hierarchy 1 one_pos).toFamily qft :=
  ⟨_, inferInstance, inferInstance, inferInstance,
    freeMassiveReconstructedTheory, freeMassiveReconstructed_isMassless⟩

private theorem tendsto_inner_of_dense_bounded_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (D : Set H) (hD : Dense D) (u : ℝ → H) (C : ℝ) (hC : 0 ≤ C)
    (hu : ∀ t, ‖u t‖ ≤ C) (hlim : ∀ y ∈ D, Tendsto (fun t => ⟪y, u t⟫_ℂ) atTop (𝓝 0)) (x : H) :
    Tendsto (fun t => ⟪x, u t⟫_ℂ) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (hD x) (ε / (2 * (C + 1))) (by positivity)
  have hsmall : ‖x - y‖ * C < ε / 2 := by
    rw [dist_eq_norm] at hxy
    have hlt : ‖x - y‖ * (C + 1) < ε / 2 := by
      have h1 := (lt_div_iff₀ (show 0 < 2 * (C + 1) by positivity)).mp hxy
      nlinarith
    nlinarith [norm_nonneg (x - y)]
  have hy' : ∀ᶠ t in atTop, ‖⟪y, u t⟫_ℂ‖ < ε / 2 := by
    simpa only [dist_zero_right] using
      (Metric.tendsto_nhds.mp (hlim y hy) (ε / 2) (by positivity))
  filter_upwards [hy'] with t ht
  rw [dist_zero_right]
  have hb : ‖⟪x - y, u t⟫_ℂ‖ ≤ ‖x - y‖ * C :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hu t) (norm_nonneg _))
  have he : ⟪x, u t⟫_ℂ = ⟪x - y, u t⟫_ℂ + ⟪y, u t⟫_ℂ := by
    rw [inner_sub_left, sub_add_cancel]
  rw [he]
  exact (norm_add_le _ _).trans_lt (by linarith)

private def shiftSpatial {n : ℕ} (t : ℝ) (a : Gap.Pt) (g : GNS.NTest n) : GNS.NTest n :=
  SchwartzMap.compSubConstCLM ℂ (fun _ : Fin n => t • a) g

private theorem shiftSpatial_apply {n : ℕ} (t : ℝ) (a : Gap.Pt) (g : GNS.NTest n)
    (y : Fin n → Gap.Pt) :
    shiftSpatial t a g y = g fun i => y i - t • a := rfl

private theorem support_shiftSpatial {n : ℕ} (t : ℝ) {a : Gap.Pt} (ha0 : a 0 = 0)
    {g : GNS.NTest n} (hc : HasCompactSupport g) (hg : tsupport g ⊆ Gap.timeOrdered n) :
    HasCompactSupport (shiftSpatial t a g) ∧
      tsupport (shiftSpatial t a g) ⊆ Gap.timeOrdered n := by
  let S : (Fin n → Gap.Pt) → (Fin n → Gap.Pt) := fun y i => y i + t • a
  have hS : Continuous S := continuous_pi fun i => (continuous_apply i).add continuous_const
  have hK : IsCompact (S '' tsupport g) := hc.isCompact.image hS
  have h1 : Function.support (shiftSpatial t a g) ⊆ S '' tsupport g := fun y hy =>
    ⟨fun i => y i - t • a, subset_tsupport _ hy,
      funext fun i => funext fun μ => sub_add_cancel _ _⟩
  refine ⟨HasCompactSupport.of_support_subset_isCompact hK h1,
    (closure_minimal h1 hK.isClosed).trans ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have h2 := hg hy
  have h3 : ∀ i, S y i 0 = y i 0 := fun i => by
    change y i 0 + t * a 0 = y i 0
    rw [ha0, mul_zero, add_zero]
  exact ⟨fun i => by rw [h3]; exact h2.1 i, fun i j hij => by rw [h3, h3]; exact h2.2 i j hij⟩

private theorem euclid_add_spatial {n : ℕ} {a : Gap.Pt} (ha0 : a 0 = 0) (t : ℝ)
    (y : Fin n → Gap.Pt) :
    Gap.euclid (fun i => y i + t • a) = fun i μ => Gap.euclid y i μ + ((t • a) μ : ℂ) := by
  funext i μ
  by_cases hμ : μ = 0
  · subst hμ
    simp only [Gap.euclid, ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha0, mul_zero,
      add_zero, Complex.ofReal_zero]
  · simp only [Gap.euclid, ite_false, hμ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_add, Complex.ofReal_mul]

private theorem bridge_osConjTensor_vanishes {m n : ℕ}
    (f : SchwartzNPoint 3 m) (g : SchwartzNPoint 3 n)
    (hf : tsupport f ⊆ Gap.timeOrdered m) (hg : tsupport g ⊆ Gap.timeOrdered n) :
    Bridge.VanishesToInfiniteOrderOnCoincidence
      (SchwartzNPoint.osConjTensorProduct (d := 3) f g) := by
  refine Bridge.VanishesToInfiniteOrderOnCoincidence_of_tsupport_disjoint _
    (Set.disjoint_left.mpr fun x hx hc => ?_)
  have hcont1 : Continuous (splitFirst m n : NPointDomain 3 (m + n) → NPointDomain 3 m) := by
    unfold splitFirst; fun_prop
  have hcont2 : Continuous (splitLast m n : NPointDomain 3 (m + n) → NPointDomain 3 n) := by
    unfold splitLast; fun_prop
  have hcontR : Continuous (timeReflectionN 3 (n := m)) :=
    (Bridge.reflectionCLE m).continuous.congr fun x => Bridge.reflectionCLE_apply x
  have hsub1 : tsupport (SchwartzNPoint.osConjTensorProduct (d := 3) f g :
      NPointDomain 3 (m + n) → ℂ) ⊆
      (fun y => timeReflectionN 3 (splitFirst m n y)) ⁻¹' tsupport f := by
    refine closure_minimal (fun y hy => ?_) ((isClosed_tsupport f).preimage (hcontR.comp hcont1))
    have hne : SchwartzNPoint.osConj (d := 3) f (splitFirst m n y) ≠ 0 :=
      left_ne_zero_of_mul hy
    exact subset_tsupport f fun h0 => hne (by
      change conj (f (timeReflectionN 3 (splitFirst m n y))) = 0
      rw [h0, map_zero])
  have hsub2 : tsupport (SchwartzNPoint.osConjTensorProduct (d := 3) f g :
      NPointDomain 3 (m + n) → ℂ) ⊆ splitLast m n ⁻¹' tsupport g := by
    refine closure_minimal (fun y hy => ?_) ((isClosed_tsupport g).preimage hcont2)
    exact subset_tsupport g (right_ne_zero_of_mul hy)
  have hfx := hf (hsub1 hx)
  have hgx := hg (hsub2 hx)
  obtain ⟨a, b, hab, hxeq⟩ := hc
  have hx0 : x a 0 = x b 0 := congrFun hxeq 0
  have hleft_neg : ∀ i : Fin m, x (Fin.castAdd n i) 0 < 0 := fun i => by
    have h := hfx.1 i
    change 0 < -x (Fin.castAdd n i) 0 at h
    linarith
  have hleft_anti : ∀ i j : Fin m, i < j → x (Fin.castAdd n j) 0 < x (Fin.castAdd n i) 0 :=
    fun i j hij => by
      have h := hfx.2 i j hij
      change -x (Fin.castAdd n i) 0 < -x (Fin.castAdd n j) 0 at h
      linarith
  have hright_pos : ∀ j : Fin n, 0 < x (Fin.natAdd m j) 0 := fun j => hgx.1 j
  have hright_mono : ∀ i j : Fin n, i < j → x (Fin.natAdd m i) 0 < x (Fin.natAdd m j) 0 :=
    fun i j hij => hgx.2 i j hij
  induction a using Fin.addCases with
  | left i =>
    induction b using Fin.addCases with
    | left j =>
      have hij : i ≠ j := fun h => hab (congrArg (Fin.castAdd n) h)
      rcases lt_or_gt_of_ne hij with h | h
      · linarith [hleft_anti i j h]
      · linarith [hleft_anti j i h]
    | right j => linarith [hleft_neg i, hright_pos j]
  | right i =>
    induction b using Fin.addCases with
    | left j => linarith [hleft_neg j, hright_pos i]
    | right j =>
      have hij : i ≠ j := fun h => hab (congrArg (Fin.natAdd m) h)
      rcases lt_or_gt_of_ne hij with h | h
      · linarith [hright_mono i j h]
      · linarith [hright_mono j i h]

private theorem spatial_rep_smeared_inner {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : OSSchwartz.TensorType ι} {S : OSSchwartz.Family ι} (hA : OSSchwartz.FamilyOSAxioms T S)
    (F : Bridge.TubeFamily T (Bridge.cS T S)) {m n : ℕ} (α : Fin m → ι) (β : Fin n → ι)
    {f : GNS.NTest m} {g : GNS.NTest n} (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hf' : tsupport f ⊆ Gap.timeOrdered m) (hg' : tsupport g ⊆ Gap.timeOrdered n)
    {a : Gap.Pt} (ha0 : a 0 = 0) (t : ℝ) :
    let hC := Bridge.complexFamily_of hA
    let D := F.data hC
    ⟪Gap.Vectors.smeared D α f, D.rep (GNS.shift (t • a)) (Gap.Vectors.smeared D β g)⟫_ℂ =
      Bridge.cS T S (m + n) (Fin.append α β) (Bridge.ZeroDiagonalSchwartz.ofClassical
        (SchwartzNPoint.osConjTensorProduct (d := 3) f (shiftSpatial t a g))) := by
  intro hC D
  have hS := F.data_spectral hC
  have hF := F.data_continuation hC
  have hta0 : (t • a) 0 = 0 := by
    change t * a 0 = 0
    rw [ha0, mul_zero]
  obtain ⟨hgt_c, hgt_s⟩ := support_shiftSpatial t ha0 hg hg'
  have hinv_rep : ∀ χ : D.Space,
      D.rep (GNS.shift (t • a)) (D.rep (GNS.shift (-(t • a))) χ) = χ := fun χ => by
    change (D.rep (GNS.shift (t • a)) * D.rep (GNS.shift (-(t • a)))) χ = χ
    rw [← D.rep_mul, ← GNS.WightmanData.translation_add, add_neg_cancel,
      show GNS.shift (0 : GNS.Pt) = 1 from rfl, D.rep_one]
    rfl
  have hshift_smeared : ∀ χ : D.Space,
      ⟪χ, D.rep (GNS.shift (t • a)) (Gap.Vectors.smeared D β g)⟫_ℂ =
        ∫ y, g y * ⟪χ, Gap.Vectors.ev D β (Gap.euclid (fun i => y i + t • a))⟫_ℂ := fun χ => by
    have hunit : ∀ u v : D.Space, ⟪D.rep (GNS.shift (t • a)) u, D.rep (GNS.shift (t • a)) v⟫_ℂ =
        ⟪u, v⟫_ℂ := GNS.PosForm.inner_extend (D.actB_isometric (GNS.shift (t • a)))
    have h1 : ⟪χ, D.rep (GNS.shift (t • a)) (Gap.Vectors.smeared D β g)⟫_ℂ =
        ⟪D.rep (GNS.shift (-(t • a))) χ, Gap.Vectors.smeared D β g⟫_ℂ := by
      have h2 := hunit (D.rep (GNS.shift (-(t • a))) χ) (Gap.Vectors.smeared D β g)
      rw [hinv_rep χ] at h2
      exact h2
    rw [h1, Gap.Vectors.inner_smeared β hg hg']
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hy : y ∈ tsupport g
    · have h2 := hunit (D.rep (GNS.shift (-(t • a))) χ) (Gap.Vectors.ev D β (Gap.euclid y))
      rw [hinv_rep χ] at h2
      rw [← h2, Gap.Vectors.rep_ev hS β (t • a) (Gap.euclid_mem (hg' hy)),
        ← euclid_add_spatial ha0 t y]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_mul]
  rw [F.pair_integral hC α β hf hgt_c hf' hgt_s]
  rw [← inner_conj_symm, Gap.Vectors.inner_smeared α hf hf', ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  by_cases hx : x ∈ tsupport f
  · rw [map_mul, inner_conj_symm, hshift_smeared, ← integral_const_mul]
    have hha : (volume : Measure (Fin n → Gap.Pt)).IsAddHaarMeasure :=
      Measure.instIsAddHaarMeasureForallVolumeOfMeasurableAddOfSigmaFinite
    rw [← integral_add_right_eq_self (fun y => conj (f x) * shiftSpatial t a g y *
        F.kernel (m + n) (Fin.append (GNS.revWord α) β)
          (Fin.append (Gap.euclid (Gap.reflectRev x)) (Gap.euclid y))) (fun _ => t • a)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    have hshift_eq : shiftSpatial t a g (y + fun _ => t • a) = g y := by
      rw [shiftSpatial_apply]
      exact congrArg g (funext fun i => funext fun μ => add_sub_cancel_right _ _)
    rw [hshift_eq]
    by_cases hy : y ∈ tsupport g
    · have hmem : (fun i => y i + t • a) ∈ Gap.timeOrdered n := by
        have h2 := hg' hy
        refine ⟨fun i => ?_, fun i j hij => ?_⟩
        · change 0 < y i 0 + (t • a) 0
          rw [hta0, add_zero]
          exact h2.1 i
        · change y i 0 + (t • a) 0 < y j 0 + (t • a) 0
          rw [hta0, add_zero, add_zero]
          exact h2.2 i j hij
      rw [Gap.Vectors.inner_ev hS hF α β (Gap.euclid_mem (hf' hx)) (Gap.euclid_mem hmem),
        Gap.join_euclid, ← mul_assoc]
      rfl
    · simp only [image_eq_zero_of_notMem_tsupport hy, zero_mul, mul_zero]
  · simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul, map_zero, integral_zero]

theorem uniqueVacuum_of_spatialCluster {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : OSSchwartz.TensorType ι} {S : OSSchwartz.Family ι}
    (hA : OSSchwartz.FamilyOSAxioms T S)
    (F : Bridge.TubeFamily T (Bridge.cS T S))
    (ψ : (F.data (Bridge.complexFamily_of hA)).Space)
    (hψ : ∀ a : GNS.Pt, (F.data (Bridge.complexFamily_of hA)).rep (GNS.shift a) ψ = ψ) :
    ∃ c : ℂ, ψ = c • (F.data (Bridge.complexFamily_of hA)).vacuumVec := by
  let hC := Bridge.complexFamily_of hA
  let D := F.data hC
  have hS := F.data_spectral hC
  have hF := F.data_continuation hC
  let e : D.Space := Gap.Vectors.base D
  let a : Gap.Pt := Pi.single 1 1
  have ha0 : a 0 = 0 := by simp [a]
  have ha : a ≠ 0 := fun h => by
    have h1 := congrFun h 1
    simp [a] at h1
  let smSet : Set D.Space :=
    {v | ∃ (n : ℕ) (β : Fin n → ι) (g : GNS.NTest n),
      HasCompactSupport g ∧ tsupport g ⊆ Gap.timeOrdered n ∧ v = Gap.Vectors.smeared D β g}
  let M : Submodule ℂ D.Space := Submodule.span ℂ smSet
  have hM_orth : ∀ χ : D.Space, (∀ v ∈ smSet, ⟪χ, v⟫_ℂ = 0) → χ = 0 := fun χ hχ => by
    refine D.dense_span_vecSingle.eq_zero_of_inner_left (𝕜 := ℂ) fun v hv => ?_
    refine Submodule.span_induction (p := fun v _ => ⟪χ, v⟫_ℂ = 0) ?_ (inner_zero_right _)
      (fun u w _ _ hu hw => by rw [inner_add_right, hu, hw, add_zero])
      (fun c u _ hu => by rw [inner_smul_right, hu, mul_zero]) hv
    rintro _ ⟨_, ⟨⟨n, β⟩, rfl⟩, f, rfl⟩
    exact Gap.Vectors.inner_eq_zero_of_smeared hS β χ (fun g hc hg => hχ _ ⟨n, β, g, hc, hg, rfl⟩) f
  have hM_dense : Dense (M : Set D.Space) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff]
    rw [Submodule.eq_bot_iff]
    intro χ hχ
    refine hM_orth χ fun v hv => ?_
    have hv_cl : v ∈ M.topologicalClosure := M.le_topologicalClosure (Submodule.subset_span hv)
    have h0 : ⟪v, χ⟫_ℂ = 0 := (Submodule.mem_orthogonal M.topologicalClosure χ).mp hχ v hv_cl
    rw [← inner_conj_symm, h0, map_zero]
  have hbase_sm : ∀ (n : ℕ) (β : Fin n → ι) (g : GNS.NTest n),
      HasCompactSupport g → tsupport g ⊆ Gap.timeOrdered n →
        ⟪e, Gap.Vectors.smeared D β g⟫_ℂ =
          Bridge.cS T S n β (Bridge.ZeroDiagonalSchwartz.ofClassical (d := 3) g) := by
    intro n β g hc hg
    rw [Gap.Vectors.inner_smeared β hc hg, F.integral_ordered hC β hc hg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ tsupport g
    · exact congrArg (g y * ·) (Gap.Vectors.inner_base hS hF β (Gap.euclid_mem (hg hy)))
    · simp only [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hpair_lim : ∀ (m n : ℕ) (α : Fin m → ι) (β : Fin n → ι)
      (f : GNS.NTest m) (g : GNS.NTest n),
      HasCompactSupport f → HasCompactSupport g →
      tsupport f ⊆ Gap.timeOrdered m → tsupport g ⊆ Gap.timeOrdered n →
      Tendsto (fun t : ℝ =>
        ⟪Gap.Vectors.smeared D α f, D.rep (GNS.shift (t • a))
          (Gap.Vectors.smeared D β g - ⟪e, Gap.Vectors.smeared D β g⟫_ℂ • e)⟫_ℂ)
        atTop (𝓝 0) := by
    intro m n α β f g hf hg hf' hg'
    let Hfun : ℝ → Bridge.ZeroDiagonalSchwartz 3 (m + n) := fun t =>
      Bridge.ZeroDiagonalSchwartz.ofClassical
        (SchwartzNPoint.osConjTensorProduct (d := 3) f (shiftSpatial t a g))
    have hcl := Bridge.cS_cluster_ray hA α β f g
      (hf'.trans (Bridge.TubeFamily.timeOrdered_subset m))
      (hg'.trans (Bridge.TubeFamily.timeOrdered_subset n)) a ha0 ha Hfun fun t x => by
        obtain ⟨_, hgs⟩ := support_shiftSpatial t ha0 hg hg'
        have hv := bridge_osConjTensor_vanishes f (shiftSpatial t a g) hf' hgs
        rw [Bridge.ZeroDiagonalSchwartz.coe_ofClassical_of_vanishes _ hv]
        rfl
    have hlim_val : Bridge.cS T S m α
          (Bridge.ZeroDiagonalSchwartz.ofClassical (SchwartzNPoint.osConj (d := 3) f)) *
        Bridge.cS T S n β (Bridge.ZeroDiagonalSchwartz.ofClassical (d := 3) g) =
        ⟪Gap.Vectors.smeared D α f, e⟫_ℂ * ⟪e, Gap.Vectors.smeared D β g⟫_ℂ := by
      rw [← hbase_sm n β g hg hg', ← inner_conj_symm (Gap.Vectors.smeared D α f) e,
        hbase_sm m α f hf hf', F.conj_integral_ordered hC α hf hf',
        F.integral_ordered hC α hf hf']
    rw [hlim_val] at hcl
    have hsub := hcl.sub_const (⟪Gap.Vectors.smeared D α f, e⟫_ℂ * ⟪e, Gap.Vectors.smeared D β g⟫_ℂ)
    rw [sub_self] at hsub
    refine hsub.congr fun t => ?_
    rw [map_sub, map_smul, Gap.Vectors.base_invariant hS (t • a), inner_sub_right,
      inner_smul_right, spatial_rep_smeared_inner hA F α β hf hg hf' hg' ha0 t]
    ring
  have horth : ∀ v ∈ smSet, ⟪ψ - ⟪e, ψ⟫_ℂ • e, v⟫_ℂ = 0 := by
    rintro _ ⟨n, β, g, hg, hg', rfl⟩
    let w : D.Space := Gap.Vectors.smeared D β g - ⟪e, Gap.Vectors.smeared D β g⟫_ℂ • e
    have hunit : ∀ t : ℝ, ‖D.rep (GNS.shift (t • a)) w‖ ≤ ‖w‖ := fun t => by
      have hi : ⟪D.rep (GNS.shift (t • a)) w, D.rep (GNS.shift (t • a)) w⟫_ℂ = ⟪w, w⟫_ℂ :=
        GNS.PosForm.inner_extend (D.actB_isometric (GNS.shift (t • a))) w w
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hi
      have hsq : ‖D.rep (GNS.shift (t • a)) w‖ ^ 2 = ‖w‖ ^ 2 := by exact_mod_cast hi
      exact le_of_eq ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq)
    have hlim_M : ∀ y ∈ (M : Set D.Space),
        Tendsto (fun t : ℝ => ⟪y, D.rep (GNS.shift (t • a)) w⟫_ℂ) atTop (𝓝 0) := by
      intro y hy
      refine Submodule.span_induction (p := fun y _ =>
          Tendsto (fun t : ℝ => ⟪y, D.rep (GNS.shift (t • a)) w⟫_ℂ) atTop (𝓝 0))
        ?_ (by simpa only [inner_zero_left] using (tendsto_const_nhds (x := (0 : ℂ))))
        (fun u₁ u₂ _ _ h₁ h₂ => by
          simpa only [inner_add_left, add_zero] using h₁.add h₂)
        (fun c u _ hu => by
          simpa only [inner_smul_left, mul_zero] using hu.const_mul (conj c)) hy
      rintro _ ⟨m, α, f, hf, hf', rfl⟩
      exact hpair_lim m n α β f g hf hg hf' hg'
    have hψ_lim := tendsto_inner_of_dense_bounded_local (M : Set D.Space) hM_dense
      (fun t => D.rep (GNS.shift (t • a)) w) ‖w‖ (norm_nonneg _) hunit hlim_M ψ
    have hconst : (fun t : ℝ => ⟪ψ, D.rep (GNS.shift (t • a)) w⟫_ℂ) = fun _ => ⟪ψ, w⟫_ℂ :=
      funext fun t => by
        have hi : ⟪D.rep (GNS.shift (t • a)) ψ, D.rep (GNS.shift (t • a)) w⟫_ℂ = ⟪ψ, w⟫_ℂ :=
          GNS.PosForm.inner_extend (D.actB_isometric (GNS.shift (t • a))) ψ w
        rw [hψ (t • a)] at hi
        exact hi
    rw [hconst] at hψ_lim
    have h0 : ⟪ψ, w⟫_ℂ = 0 := tendsto_nhds_unique tendsto_const_nhds hψ_lim
    have he1 : ⟪ψ - ⟪e, ψ⟫_ℂ • e, Gap.Vectors.smeared D β g⟫_ℂ = ⟪ψ, w⟫_ℂ := by
      simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_conj_symm]
      ring
    rw [he1, h0]
  have hdiff : ψ - ⟪e, ψ⟫_ℂ • e = 0 := hM_orth _ horth
  have hψe : ψ = ⟪e, ψ⟫_ℂ • e := sub_eq_zero.mp hdiff
  obtain ⟨c, hc⟩ := Gap.Vectors.base_eq (D := D)
  refine ⟨⟪e, ψ⟫_ℂ * c, hψe.trans ?_⟩
  rw [mul_smul]
  exact congrArg _ hc

theorem massless_family_reconstruction {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : OSSchwartz.TensorType ι) (S : OSSchwartz.Family ι)
    (hA : OSSchwartz.FamilyOSAxioms T S)
    (hi : ∃ i, OSSchwartz.ConnectedTwoPointAt S i) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (qft : WightmanTheory ι H), IsMasslessReconstruction T S qft := by
  obtain ⟨i, hi⟩ := hi
  have h := Bridge.complexFamily_of hA
  obtain ⟨F⟩ := Bridge.exists_tubeFamily_of h
  have hS := F.data_spectral h
  have hU : (F.data h).UniqueVacuum := fun ψ hψ =>
    uniqueVacuum_of_spatialCluster hA F ψ fun a => hψ (GNS.shift a)
  have hN := Bridge.isNontrivial_of hA F hU hi
  refine ⟨(F.data h).Space, inferInstance, inferInstance, inferInstance,
    GNS.WightmanData.theory hS hU,
    { hermitian := GNS.WightmanData.exists_hermitianCyclicFields hS hU (F.data_entireBoost h)
      nontrivial := hN
      spin := ⟨Spin.lorentzRep T, Bridge.isLorentzForm T, fun _ _ _ => rfl⟩
      continuous_rep := (F.data h).continuous_rep_joint (Bridge.continuous_spin T)
      vacuum_unique := fun ψ hψ => uniqueVacuum_of_spatialCluster hA F ψ hψ
      continuation := fun n α => ⟨F.kernel n α, Bridge.isFamilyContinuation hA F hU n α,
        fun K hK hKC => F.growth n α K hK fun y hy => Bridge.orderedCone_of_tube (hKC y hy)⟩ }⟩

theorem massless_oneField_reconstruction (S : OSSchwartz.Hierarchy)
    (hS : OSSchwartz.OSAxioms S) (hc : OSSchwartz.HasConnectedTwoPoint S) :
    HasMasslessReconstructedTheory S := by
  obtain ⟨H, _, _, _, qft, hR⟩ := massless_family_reconstruction OSSchwartz.scalarType S.toFamily
    (OSSchwartz.familyOSAxioms_toFamily hS) ⟨(), OSSchwartz.connectedTwoPointAt_toFamily hS hc⟩
  exact hR.hasMasslessReconstructedFamily.toTheory

end MasslessOSReconstruction

section MasslessFreeScalarWitness

def masslessGreen (q : ℝ) : ℝ :=
  if 0 < q then (4 * Real.pi ^ 2 * q)⁻¹ else 0

theorem masslessGreen_eq_green_zero {q : ℝ} (hq : 0 < q) :
    MassiveGreen.green 0 q = masslessGreen q := by
  rw [masslessGreen, ite_eq_left hq, MassiveGreen.green]
  have h1 := MassiveGreen.integral_inv_sq_mul_exp (c := q / 4) (by positivity)
  have h2 : (fun s : ℝ => MassiveGreen.heatWeight 0 q s) =
      fun s => ((4 * Real.pi) ^ 2)⁻¹ * ((s ^ 2)⁻¹ * Real.exp (-((q / 4) / s))) := by
    funext s
    unfold MassiveGreen.heatWeight
    rw [zero_pow two_ne_zero, zero_mul, sub_zero, mul_pow, mul_inv, mul_assoc, div_div,
      mul_comm 4 s]
  rw [h2, integral_const_mul, h1.2]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

theorem green_zero_le_of_gt_one {q : ℝ} (hq : 1 < q) :
    MassiveGreen.green 0 q ≤ (4 * Real.pi ^ 2)⁻¹ := by
  rw [masslessGreen_eq_green_zero (zero_lt_one.trans hq), masslessGreen,
    ite_eq_left (zero_lt_one.trans hq)]
  refine inv_anti₀ (by positivity) ?_
  have hpi : 0 < 4 * Real.pi ^ 2 := by positivity
  nlinarith

theorem green_zero_le_green_one_of_le_one {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    MassiveGreen.green 0 q ≤ 2 * Real.exp 1 * MassiveGreen.green 1 q := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hI0 : IntegrableOn (MassiveGreen.heatWeight 0 q) (Ioi 0) :=
    MassiveGreen.integrableOn_heatWeight (m := 0) hq0
  have hI1 : IntegrableOn (MassiveGreen.heatWeight 1 q) (Ioi 0) :=
    MassiveGreen.integrableOn_heatWeight (m := 1) hq0
  have hsplit : ∫ s in Ioi (0 : ℝ), MassiveGreen.heatWeight 0 q s =
      (∫ s in Ioc (0 : ℝ) 1, MassiveGreen.heatWeight 0 q s) +
      (∫ s in Ioi (1 : ℝ), MassiveGreen.heatWeight 0 q s) := by
    have hu : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hu, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hI0.mono_set Ioc_subset_Ioi_self) (hI0.mono_set (Ioi_subset_Ioi zero_le_one))]
  have htail : ∫ s in Ioi (1 : ℝ), MassiveGreen.heatWeight 0 q s ≤ (16 * Real.pi ^ 2)⁻¹ := by
    have hdom : IntegrableOn (fun s : ℝ => ((4 * Real.pi) ^ 2)⁻¹ * s ^ (-2 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul _
    have hle : ∫ s in Ioi (1 : ℝ), MassiveGreen.heatWeight 0 q s ≤
        ∫ s in Ioi (1 : ℝ), ((4 * Real.pi) ^ 2)⁻¹ * s ^ (-2 : ℝ) := by
      refine setIntegral_mono_on (hI0.mono_set (Ioi_subset_Ioi zero_le_one)) hdom
        measurableSet_Ioi fun s hs => ?_
      have hs0 : 0 < s := zero_lt_one.trans hs
      unfold MassiveGreen.heatWeight
      rw [zero_pow two_ne_zero, zero_mul, sub_zero, mul_pow, mul_inv, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hexp : Real.exp (-(q / (4 * s))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      calc (s ^ 2)⁻¹ * Real.exp (-(q / (4 * s))) ≤ (s ^ 2)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = s ^ (-2 : ℝ) := by
            rw [mul_one, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs0.le,
              Real.rpow_natCast]
    refine hle.trans ?_
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one]
    have hcalc : ((4 * Real.pi) ^ 2)⁻¹ * (-(1 : ℝ) ^ ((-2 : ℝ) + 1) / ((-2 : ℝ) + 1)) =
        (16 * Real.pi ^ 2)⁻¹ := by
      norm_num
      ring
    exact le_of_eq hcalc
  have hlow : (3 / 4 : ℝ) * MassiveGreen.green 0 q ≤
      ∫ s in Ioc (0 : ℝ) 1, MassiveGreen.heatWeight 0 q s := by
    have hq_tail : (16 * Real.pi ^ 2)⁻¹ ≤ (1 / 4 : ℝ) * MassiveGreen.green 0 q := by
      rw [masslessGreen_eq_green_zero hq0, masslessGreen, ite_eq_left hq0]
      have h1 : 4 * (4 * Real.pi ^ 2 * q) ≤ 16 * Real.pi ^ 2 := by nlinarith [sq_pos_of_pos hpi]
      calc (16 * Real.pi ^ 2)⁻¹ ≤ (4 * (4 * Real.pi ^ 2 * q))⁻¹ := inv_anti₀ (by positivity) h1
        _ = (1 / 4 : ℝ) * (4 * Real.pi ^ 2 * q)⁻¹ := by ring
    have hge : MassiveGreen.green 0 q =
        (∫ s in Ioc (0 : ℝ) 1, MassiveGreen.heatWeight 0 q s) +
        (∫ s in Ioi (1 : ℝ), MassiveGreen.heatWeight 0 q s) := by
      rw [MassiveGreen.green]
      exact hsplit
    linarith
  have hcmp : ∫ s in Ioc (0 : ℝ) 1, MassiveGreen.heatWeight 0 q s ≤
      Real.exp 1 * ∫ s in Ioc (0 : ℝ) 1, MassiveGreen.heatWeight 1 q s := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hI0.mono_set Ioc_subset_Ioi_self)
      ((hI1.mono_set Ioc_subset_Ioi_self).const_mul _) measurableSet_Ioc fun s hs => ?_
    unfold MassiveGreen.heatWeight
    rw [one_pow, one_mul, zero_pow two_ne_zero, zero_mul, sub_zero, mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.exp_le_exp]
    linarith [hs.2]
  have hsub : ∫ s in Ioc (0 : ℝ) 1, MassiveGreen.heatWeight 1 q s ≤ MassiveGreen.green 1 q := by
    rw [MassiveGreen.green]
    exact setIntegral_mono_set hI1
      (Eventually.of_forall fun s => MassiveGreen.heatWeight_nonneg 1 q s)
      (Eventually.of_forall (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0))
  have hgnn : 0 ≤ MassiveGreen.green 0 q := MassiveGreen.green_nonneg 0 q
  nlinarith [Real.exp_pos 1]

def masslessGrowthConstant : ℝ≥0∞ :=
  ENNReal.ofReal (2 * Real.exp 1) *
      (∫⁻ u : OSSchwartz.Spacetime, ENNReal.ofReal (MassiveGreen.green 1 (‖u‖ ^ 2))) +
    (∫⁻ u : OSSchwartz.Spacetime, ENNReal.ofReal (FreeSchwinger.tail u))

theorem masslessGrowthConstant_lt_top : masslessGrowthConstant < ∞ :=
  ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (MassiveGreen.lintegral_green_lt_top one_pos), FreeSchwinger.lintegral_tail_lt_top⟩

theorem lintegral_propagator_zero_tail_le (v : OSSchwartz.Spacetime) :
    ∫⁻ u, ENNReal.ofReal (FreeSchwinger.propagator 0 u v) *
        ENNReal.ofReal (FreeSchwinger.tail u) ≤ masslessGrowthConstant := by
  have hpt : ∀ u : OSSchwartz.Spacetime,
      ENNReal.ofReal (FreeSchwinger.propagator 0 u v) * ENNReal.ofReal (FreeSchwinger.tail u) ≤
      ENNReal.ofReal (2 * Real.exp 1) * ENNReal.ofReal (MassiveGreen.green 1 (‖u - v‖ ^ 2)) +
        ENNReal.ofReal (FreeSchwinger.tail u) := fun u => by
    have ht0 : 0 ≤ FreeSchwinger.tail u := (FreeSchwinger.tail_pos u).le
    have ht1 : FreeSchwinger.tail u ≤ 1 := FreeSchwinger.tail_le_one u
    rw [FreeSchwinger.propagator]
    by_cases h0 : ‖u - v‖ ^ 2 = 0
    · have hz : MassiveGreen.green 0 0 = 0 := by
        unfold MassiveGreen.green MassiveGreen.heatWeight
        have h : (fun s : ℝ => ((4 * Real.pi * s) ^ 2)⁻¹ * Real.exp (-(0 / (4 * s)) - 0 ^ 2 * s)) =
            fun s => ((4 * Real.pi * s) ^ 2)⁻¹ := by
          funext s
          simp
        rw [h]
        exact integral_undef (by
          intro hi
          have hi' : IntegrableOn (fun s : ℝ => ((4 * Real.pi * s) ^ 2)⁻¹) (Ioi 0) :=
            ⟨hi.1, hi.2⟩
          set M := ∫ s in Ioi (0 : ℝ), ((4 * Real.pi * s) ^ 2)⁻¹
          have hpi : 0 < Real.pi := Real.pi_pos
          set ε : ℝ := (64 * Real.pi ^ 2 * (|M| + 1))⁻¹
          have hε : 0 < ε := by positivity
          have hsub : Ioc ε (2 * ε) ⊆ Ioi (0 : ℝ) := fun s hs => hε.trans hs.1
          have h1 : ∫ _s in Ioc ε (2 * ε), ((4 * Real.pi * (2 * ε)) ^ 2)⁻¹ ≤
              ∫ s in Ioc ε (2 * ε), ((4 * Real.pi * s) ^ 2)⁻¹ :=
            setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              (hi'.mono_set hsub) measurableSet_Ioc fun s hs => by
                have hs0 : 0 < s := hε.trans hs.1
                exact inv_anti₀ (by positivity)
                  (pow_le_pow_left₀ (by positivity) (by nlinarith [hs.2]) 2)
          have h2 : ∫ s in Ioc ε (2 * ε), ((4 * Real.pi * s) ^ 2)⁻¹ ≤ M :=
            setIntegral_mono_set hi' (Eventually.of_forall fun _ => by positivity)
              (Eventually.of_forall hsub)
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith)] at h1
          have hcalc : (2 * ε - ε) * ((4 * Real.pi * (2 * ε)) ^ 2)⁻¹ = |M| + 1 := by
            have hne : Real.pi ≠ 0 := Real.pi_ne_zero
            have hM : |M| + 1 ≠ 0 := by positivity
            simp only [ε]
            field_simp
            ring
          linarith [le_abs_self M, h1.trans h2])
      rw [h0, hz, ENNReal.ofReal_zero, zero_mul]
      exact bot_le
    · have hpos : 0 < ‖u - v‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
      by_cases h1 : ‖u - v‖ ^ 2 ≤ 1
      · refine le_trans ?_ le_self_add
        have hle := green_zero_le_green_one_of_le_one hpos h1
        rw [← ENNReal.ofReal_mul (MassiveGreen.green_nonneg 0 _),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.exp 1)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc MassiveGreen.green 0 (‖u - v‖ ^ 2) * FreeSchwinger.tail u
            ≤ MassiveGreen.green 0 (‖u - v‖ ^ 2) * 1 :=
              mul_le_mul_of_nonneg_left ht1 (MassiveGreen.green_nonneg 0 _)
          _ = MassiveGreen.green 0 (‖u - v‖ ^ 2) := mul_one _
          _ ≤ 2 * Real.exp 1 * MassiveGreen.green 1 (‖u - v‖ ^ 2) := hle
      · refine le_trans ?_ le_add_self
        have hlt : 1 < ‖u - v‖ ^ 2 := not_le.mp h1
        have hle := green_zero_le_of_gt_one hlt
        have hbound : (4 * Real.pi ^ 2)⁻¹ ≤ 1 := by
          refine inv_le_one_of_one_le₀ ?_
          have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
          nlinarith
        rw [← ENNReal.ofReal_mul (MassiveGreen.green_nonneg 0 _)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc MassiveGreen.green 0 (‖u - v‖ ^ 2) * FreeSchwinger.tail u
            ≤ 1 * FreeSchwinger.tail u := mul_le_mul_of_nonneg_right (hle.trans hbound) ht0
          _ = FreeSchwinger.tail u := one_mul _
  have hm1 : Measurable fun u : OSSchwartz.Spacetime =>
      ENNReal.ofReal (2 * Real.exp 1) * ENNReal.ofReal (MassiveGreen.green 1 (‖u - v‖ ^ 2)) :=
    measurable_const.mul ((MassiveGreen.measurable_green 1).comp (by fun_prop)).ennreal_ofReal
  have hm2 : Measurable fun u : OSSchwartz.Spacetime => ENNReal.ofReal (FreeSchwinger.tail u) :=
    FreeSchwinger.measurable_tail.ennreal_ofReal
  calc ∫⁻ u, ENNReal.ofReal (FreeSchwinger.propagator 0 u v) *
        ENNReal.ofReal (FreeSchwinger.tail u)
      ≤ ∫⁻ u, (ENNReal.ofReal (2 * Real.exp 1) *
          ENNReal.ofReal (MassiveGreen.green 1 (‖u - v‖ ^ 2)) +
          ENNReal.ofReal (FreeSchwinger.tail u)) := lintegral_mono hpt
    _ = ENNReal.ofReal (2 * Real.exp 1) *
          (∫⁻ u, ENNReal.ofReal (MassiveGreen.green 1 (‖u - v‖ ^ 2))) +
          ∫⁻ u, ENNReal.ofReal (FreeSchwinger.tail u) := by
        have hm0 : Measurable fun u : OSSchwartz.Spacetime =>
            ENNReal.ofReal (MassiveGreen.green 1 (‖u - v‖ ^ 2)) :=
          ((MassiveGreen.measurable_green 1).comp (by fun_prop)).ennreal_ofReal
        rw [lintegral_add_left hm1, lintegral_const_mul _ hm0]
    _ = masslessGrowthConstant := by
        rw [lintegral_sub_right_eq_self
          (fun u : OSSchwartz.Spacetime => ENNReal.ofReal (MassiveGreen.green 1 (‖u‖ ^ 2))) v]
        rfl

theorem lmarginal_weighted_zero_le :
    ∀ {n : ℕ} (N : ℕ) (s : Finset (Fin n)), s.card = N → ∀ p : Fin n → OSSchwartz.Spacetime,
      (∫⋯∫⁻_s, FreeSchwinger.weighted 0 s ∂fun _ => (volume : Measure OSSchwartz.Spacetime)) p ≤
        (N.factorial : ℝ≥0∞) * masslessGrowthConstant ^ N := by
  intro n N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro s hs p
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · rw [Finset.card_empty] at hs
      subst hs
      simp [lmarginal_empty, FreeSchwinger.weighted, WickPairing.wick_empty]
    · have hca : (s.erase a).card + 1 = s.card := Finset.card_erase_add_one ha
      set c := masslessGrowthConstant with hc
      have htail_le : ∫⁻ u, ENNReal.ofReal (FreeSchwinger.tail u) ≤ c := le_add_self
      let G : Fin n → (Fin n → OSSchwartz.Spacetime) → ℝ≥0∞ := fun b q =>
        ENNReal.ofReal (FreeSchwinger.tail (q b)) *
          FreeSchwinger.weighted 0 ((s.erase a).erase b) q
      have hG : ∀ b, Measurable (G b) := fun b =>
        ((FreeSchwinger.measurable_tail.comp (measurable_pi_apply b)).ennreal_ofReal).mul
          (FreeSchwinger.measurable_weighted _)
      have hfirst : (fun q : Fin n → OSSchwartz.Spacetime =>
            ∫⁻ z, FreeSchwinger.weighted 0 s (Function.update q a z)) ≤
          fun q => ∑ b ∈ s.erase a, c * G b q := by
        intro q
        have he : ∀ z, FreeSchwinger.weighted 0 s (Function.update q a z) = ∑ b ∈ s.erase a,
            (ENNReal.ofReal (FreeSchwinger.propagator 0 z (q b)) *
              ENNReal.ofReal (FreeSchwinger.tail z)) * G b q := by
          intro z
          rw [FreeSchwinger.weighted_expand ha]
          refine Finset.sum_congr rfl fun b hb => ?_
          rw [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hb),
            FreeSchwinger.weighted_update fun h =>
              Finset.notMem_erase a s (Finset.mem_of_mem_erase h)]
        have hmz : ∀ b, Measurable fun z =>
            ENNReal.ofReal (FreeSchwinger.propagator 0 z (q b)) *
              ENNReal.ofReal (FreeSchwinger.tail z) := fun b =>
          (FreeSchwinger.measurable_propagator_comp measurable_id
            measurable_const).ennreal_ofReal.mul FreeSchwinger.measurable_tail.ennreal_ofReal
        change ∫⁻ z, FreeSchwinger.weighted 0 s (Function.update q a z) ≤ _
        simp only [he]
        rw [lintegral_finsetSum _ fun b _ => (hmz b).mul_const _]
        refine Finset.sum_le_sum fun b _ => ?_
        rw [lintegral_mul_const _ (hmz b)]
        exact mul_le_mul_left (lintegral_propagator_zero_tail_le (q b)) (G b q)
      have hsecond : ∀ b ∈ s.erase a,
          (∫⋯∫⁻_s.erase a, G b ∂fun _ => (volume : Measure OSSchwartz.Spacetime)) p ≤
            c * (((N - 2).factorial : ℝ≥0∞) * c ^ (N - 2)) := by
        intro b hb
        have hcb : ((s.erase a).erase b).card + 1 = (s.erase a).card := Finset.card_erase_add_one hb
        rw [lmarginal_erase' _ (hG b) hb]
        have hin : (fun q : Fin n → OSSchwartz.Spacetime => ∫⁻ z, G b (Function.update q b z)) ≤
            fun q => c * FreeSchwinger.weighted 0 ((s.erase a).erase b) q := by
          intro q
          have he : ∀ z, G b (Function.update q b z) =
              ENNReal.ofReal (FreeSchwinger.tail z) *
                FreeSchwinger.weighted 0 ((s.erase a).erase b) q := fun z => by
            change ENNReal.ofReal (FreeSchwinger.tail (Function.update q b z b)) * _ = _
            rw [Function.update_self, FreeSchwinger.weighted_update (Finset.notMem_erase b _)]
          change ∫⁻ z, G b (Function.update q b z) ≤ _
          simp only [he]
          rw [lintegral_mul_const _ FreeSchwinger.measurable_tail.ennreal_ofReal]
          exact mul_le_mul_left htail_le _
        refine (lmarginal_mono hin p).trans ?_
        rw [FreeSchwinger.lmarginal_const_mul _ _ (FreeSchwinger.measurable_weighted _)]
        exact mul_le_mul_right (ih (N - 2) (by omega) _ (by omega) p) c
      rw [lmarginal_erase' _ (FreeSchwinger.measurable_weighted s) ha]
      refine (lmarginal_mono hfirst p).trans ?_
      rw [FreeSchwinger.lmarginal_finsetSum _ _ fun b => (hG b).const_mul c]
      calc ∑ b ∈ s.erase a, (∫⋯∫⁻_s.erase a, (fun q => c * G b q)
              ∂fun _ => (volume : Measure OSSchwartz.Spacetime)) p
          ≤ ∑ _b ∈ s.erase a, c * (c * (((N - 2).factorial : ℝ≥0∞) * c ^ (N - 2))) := by
            refine Finset.sum_le_sum fun b hb => ?_
            rw [FreeSchwinger.lmarginal_const_mul _ _ (hG b)]
            exact mul_le_mul_right (hsecond b hb) c
        _ = ((s.erase a).card : ℝ≥0∞) * ((N - 2).factorial : ℝ≥0∞) * (c * c * c ^ (N - 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
        _ ≤ (N.factorial : ℝ≥0∞) * c ^ N := by
            rcases Nat.lt_or_ge N 2 with hN | hN
            · rw [show (s.erase a).card = 0 by omega]
              simp
            · have hpow : c * c * c ^ (N - 2) = c ^ N := by
                rw [← pow_two, ← pow_add, show 2 + (N - 2) = N by omega]
              rw [hpow]
              refine mul_le_mul_left ?_ _
              have hfac : (s.erase a).card * (N - 2).factorial ≤ N.factorial := by
                obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
                rw [show (s.erase a).card = M + 1 by omega, Nat.add_sub_cancel,
                  ← Nat.factorial_succ]
                exact Nat.factorial_le (by omega)
              exact_mod_cast hfac

theorem lintegral_density_zero_mul_le {n : ℕ} {f : OSSchwartz.Configuration n → ℝ} {Q : ℝ}
    (hQ : 0 ≤ Q) (hf : ∀ x, (1 + ‖x‖) ^ (n * 5) * |f x| ≤ Q) :
    ∫⁻ x, ENNReal.ofReal (FreeSchwinger.density 0 n x) * ‖f x‖ₑ ≤
      ENNReal.ofReal Q * ((n.factorial : ℝ≥0∞) * masslessGrowthConstant ^ n) := by
  have hdt : ∫⁻ x : OSSchwartz.Configuration n,
      ENNReal.ofReal (FreeSchwinger.density 0 n x) *
        ∏ i, ENNReal.ofReal (FreeSchwinger.tail (OSSchwartz.point x i)) ≤
      (n.factorial : ℝ≥0∞) * masslessGrowthConstant ^ n := by
    have h := lmarginal_weighted_zero_le n (Finset.univ : Finset (Fin n)) (by simp) fun _ => 0
    rw [lmarginal_univ] at h
    exact ((FreeSchwinger.measurePreserving_point n).lintegral_comp
      (FreeSchwinger.measurable_weighted Finset.univ)).trans_le h
  refine le_trans ?_ (mul_le_mul_right hdt (ENNReal.ofReal Q))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  have h1 : |f x| ≤ Q * ∏ i, FreeSchwinger.tail (OSSchwartz.point x i) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (FreeSchwinger.inv_pow_le_prod_tail x) hQ)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact hf x
  have h2 : ‖f x‖ₑ ≤ ENNReal.ofReal Q *
      ∏ i, ENNReal.ofReal (FreeSchwinger.tail (OSSchwartz.point x i)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (FreeSchwinger.tail_pos _).le,
      ← ENNReal.ofReal_mul hQ, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal h1
  calc ENNReal.ofReal (FreeSchwinger.density 0 n x) * ‖f x‖ₑ
      ≤ ENNReal.ofReal (FreeSchwinger.density 0 n x) *
          (ENNReal.ofReal Q * ∏ i, ENNReal.ofReal (FreeSchwinger.tail (OSSchwartz.point x i))) :=
        mul_le_mul_right h2 _
    _ = _ := mul_left_comm _ _ _

theorem hasTemperateGrowth_masslessSchwingerMeasure (n : ℕ) :
    (FreeSchwinger.schwingerMeasure 0 n).HasTemperateGrowth := by
  refine ⟨⟨n * 5, ?_⟩⟩
  have hmeas : Measurable fun x : OSSchwartz.Configuration n =>
      (1 + ‖x‖) ^ (-((n * 5 : ℕ) : ℝ)) := by
    fun_prop
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, FreeSchwinger.lintegral_schwingerMeasure _ hmeas.eNorm]
  refine lt_of_le_of_lt (lintegral_density_zero_mul_le (Q := 1) zero_le_one fun x => ?_) ?_
  · rw [abs_of_nonneg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast,
      mul_inv_cancel₀ (by positivity)]
  · rw [ENNReal.ofReal_one, one_mul]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
      (ENNReal.pow_lt_top masslessGrowthConstant_lt_top)

def masslessHierarchy : OSSchwartz.Hierarchy := fun n =>
  haveI := hasTemperateGrowth_masslessSchwingerMeasure n
  SchwartzMap.integralCLM ℝ (FreeSchwinger.schwingerMeasure 0 n)

theorem masslessHierarchy_apply {n : ℕ} (f : OSSchwartz.Test n) :
    masslessHierarchy n f = ∫ x, FreeSchwinger.density 0 n x * f x := by
  have h1 : masslessHierarchy n f = ∫ x, f x ∂FreeSchwinger.schwingerMeasure 0 n := by
    have := hasTemperateGrowth_masslessSchwingerMeasure n
    exact SchwartzMap.integralCLM_apply ℝ f
  rw [h1, FreeSchwinger.schwingerMeasure, integral_withDensity_eq_integral_toReal_smul
    (FreeSchwinger.measurable_density 0 n).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (ENNReal.ofReal (FreeSchwinger.density 0 n x)).toReal • f x = _
  rw [ENNReal.toReal_ofReal (FreeSchwinger.density_nonneg x), smul_eq_mul]

theorem masslessHierarchy_normalized : OSSchwartz.Normalized masslessHierarchy := by
  intro f
  have : IsEmpty (Fin (4 * 0)) := ⟨fun i => absurd i.isLt (by omega)⟩
  rw [masslessHierarchy_apply, volume_euclideanSpace_eq_dirac, integral_dirac]
  have h : FreeSchwinger.density 0 0 0 = 1 := by
    rw [FreeSchwinger.density, show (Finset.univ : Finset (Fin 0)) = ∅ from rfl,
      WickPairing.wick_empty]
  rw [h, one_mul]

theorem masslessHierarchy_growth (n : ℕ) (f : OSSchwartz.Test n) :
    |masslessHierarchy n f| ≤ Real.exp (32 * masslessGrowthConstant.toReal) *
      (n.factorial : ℝ) ^ 2 * OSSchwartz.schwartzSize (n * 5) f := by
  set c := masslessGrowthConstant.toReal with hc
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hs := OSSchwartz.schwartzSize_nonneg (n * 5) f
  have hQ : ∀ x, (1 + ‖x‖) ^ (n * 5) * |f x| ≤ 2 ^ (n * 5) * OSSchwartz.schwartzSize (n * 5) f := by
    intro x
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n * 5, n * 5))
      (k := n * 5) (n := 0) le_rfl (Nat.zero_le _) f x
    rw [norm_iteratedFDeriv_zero] at h
    exact h
  have hcc : masslessGrowthConstant = ENNReal.ofReal c :=
    (ENNReal.ofReal_toReal masslessGrowthConstant_lt_top.ne).symm
  have hm : masslessHierarchy n f = ∫ x, f x ∂FreeSchwinger.schwingerMeasure 0 n := by
    have := hasTemperateGrowth_masslessSchwingerMeasure n
    exact SchwartzMap.integralCLM_apply ℝ f
  have h1 : ‖masslessHierarchy n f‖ₑ ≤ ENNReal.ofReal (2 ^ (n * 5) *
      OSSchwartz.schwartzSize (n * 5) f * ((n.factorial : ℝ) * c ^ n)) := by
    rw [hm]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [FreeSchwinger.lintegral_schwingerMeasure _ f.continuous.measurable.eNorm]
    refine (lintegral_density_zero_mul_le (by positivity) hQ).trans_eq ?_
    rw [hcc,
      ENNReal.ofReal_mul (by positivity : 0 ≤ 2 ^ (n * 5) * OSSchwartz.schwartzSize (n * 5) f),
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (n.factorial : ℝ)), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow hc0]
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  refine h1.trans ?_
  have h2 : (32 * c) ^ n ≤ Real.exp (32 * c) * (n.factorial : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (32 * c) (by positivity) n
    rwa [div_le_iff₀ (by positivity)] at h
  calc 2 ^ (n * 5) * OSSchwartz.schwartzSize (n * 5) f * ((n.factorial : ℝ) * c ^ n)
      = (32 * c) ^ n * ((n.factorial : ℝ) * OSSchwartz.schwartzSize (n * 5) f) := by
        rw [mul_pow, show n * 5 = 5 * n from mul_comm _ _, pow_mul]
        norm_num
        ring
    _ ≤ Real.exp (32 * c) * (n.factorial : ℝ) *
          ((n.factorial : ℝ) * OSSchwartz.schwartzSize (n * 5) f) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

theorem masslessHierarchy_comp {n : ℕ}
    {Φ : OSSchwartz.Configuration n → OSSchwartz.Configuration n} (hΦ : MeasurePreserving Φ)
    (hd : ∀ x, FreeSchwinger.density 0 n (Φ x) = FreeSchwinger.density 0 n x)
    {f g : OSSchwartz.Test n} (hg : ∀ x, g x = f (Φ x)) :
    masslessHierarchy n g = masslessHierarchy n f := by
  rw [masslessHierarchy_apply, masslessHierarchy_apply]
  have hmeas : AEStronglyMeasurable (fun x => FreeSchwinger.density 0 n x * f x) (volume.map Φ) :=
    ((FreeSchwinger.measurable_density 0 n).mul f.continuous.measurable).aestronglyMeasurable
  have h := integral_map hΦ.measurable.aemeasurable hmeas
  rw [hΦ.map_eq] at h
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change FreeSchwinger.density 0 n x * g x = FreeSchwinger.density 0 n (Φ x) * f (Φ x)
  rw [hd, hg]

theorem masslessHierarchy_translate (n : ℕ) (a : OSSchwartz.Spacetime) (f : OSSchwartz.Test n) :
    masslessHierarchy n (OSSchwartz.blockTranslate a f) = masslessHierarchy n f :=
  masslessHierarchy_comp (measurePreserving_sub_right volume (OSSchwartz.blockDisp n a))
    (fun x => FreeSchwinger.density_congr fun i j => by
      rw [FreeSchwinger.point_sub_blockDisp, FreeSchwinger.point_sub_blockDisp,
        FreeSchwinger.propagator_sub])
    fun x => OSSchwartz.blockTranslate_apply a f x

theorem masslessHierarchy_rotate (n : ℕ) (R : OSSchwartz.Spacetime ≃ₗᵢ[ℝ] OSSchwartz.Spacetime)
    {f g : OSSchwartz.Test n} (hg : ∀ x, g x = f (OSSchwartz.assemble fun i =>
      R (OSSchwartz.point x i))) :
    masslessHierarchy n g = masslessHierarchy n f :=
  masslessHierarchy_comp (FreeSchwinger.measurePreserving_pointwise R.measurePreserving)
    (fun x => FreeSchwinger.density_congr fun i j => by
      rw [OSSchwartz.point_assemble, OSSchwartz.point_assemble,
        FreeSchwinger.propagator_isometry]) hg

theorem masslessHierarchy_reflect (n : ℕ) (f : OSSchwartz.Test n) :
    masslessHierarchy n (OSSchwartz.timeReflect f) = masslessHierarchy n f :=
  masslessHierarchy_comp (FreeSchwinger.measurePreserving_timeReflectConfig n)
    (fun x => FreeSchwinger.density_congr fun i j => by
      rw [FreeSchwinger.point_timeReflectConfig, FreeSchwinger.point_timeReflectConfig,
        FreeSchwinger.propagator_isometry])
    fun x => OSSchwartz.timeReflect_apply f x

theorem masslessHierarchy_permute (n : ℕ) (σ : Equiv.Perm (Fin n)) (f : OSSchwartz.Test n) :
    masslessHierarchy n (OSSchwartz.permute σ f) = masslessHierarchy n f := by
  refine masslessHierarchy_comp (FreeSchwinger.measurePreserving_blockPermConfig σ) (fun x => ?_)
    fun x => OSSchwartz.permute_apply σ f x
  have h : FreeSchwinger.pointKernel 0 (OSSchwartz.point (OSSchwartz.blockPermConfig n σ x)) =
      fun a b => FreeSchwinger.pointKernel 0 (OSSchwartz.point x)
        (σ.symm.toEmbedding a) (σ.symm.toEmbedding b) := by
    funext a b
    simp only [FreeSchwinger.pointKernel, FreeSchwinger.point_blockPermConfig,
      Equiv.coe_toEmbedding]
  rw [FreeSchwinger.density, h, ← WickPairing.wick_map, Finset.map_univ_equiv,
    FreeSchwinger.density]

private theorem green_zero_right_all (m : ℝ) : MassiveGreen.green m 0 = 0 := by
  unfold MassiveGreen.green MassiveGreen.heatWeight
  refine integral_undef fun hi => ?_
  have hi' : IntegrableOn
      (fun s : ℝ => ((4 * Real.pi * s) ^ 2)⁻¹ * Real.exp (-(0 / (4 * s)) - m ^ 2 * s))
      (Ioi 0) := ⟨hi.1, hi.2⟩
  set M := ∫ s in Ioi (0 : ℝ),
    ((4 * Real.pi * s) ^ 2)⁻¹ * Real.exp (-(0 / (4 * s)) - m ^ 2 * s)
  have hpi : 0 < Real.pi := Real.pi_pos
  set E : ℝ := Real.exp (-(m ^ 2))
  have hE : 0 < E := Real.exp_pos _
  set A : ℝ := 64 * Real.pi ^ 2 * (|M| + 1)
  have hA : 0 < A := by positivity
  set ε : ℝ := E / (A + 2 * E)
  have hε : 0 < ε := by positivity
  have h2ε : 2 * ε ≤ 1 := by
    rw [show 2 * ε = (2 * E) / (A + 2 * E) by simp only [ε]; ring, div_le_one (by positivity)]
    linarith
  have hsub : Ioc ε (2 * ε) ⊆ Ioi (0 : ℝ) := fun s hs => hε.trans hs.1
  have h1 : ∫ _s in Ioc ε (2 * ε), ((4 * Real.pi * (2 * ε)) ^ 2)⁻¹ * E ≤
      ∫ s in Ioc ε (2 * ε),
        ((4 * Real.pi * s) ^ 2)⁻¹ * Real.exp (-(0 / (4 * s)) - m ^ 2 * s) :=
    setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hi'.mono_set hsub) measurableSet_Ioc fun s hs => by
        have hs0 : 0 < s := hε.trans hs.1
        have hs1 : s ≤ 1 := hs.2.trans h2ε
        refine mul_le_mul (inv_anti₀ (by positivity)
            (pow_le_pow_left₀ (by positivity) (by nlinarith [hs.2]) 2))
          ?_ hE.le (by positivity)
        rw [zero_div, neg_zero, zero_sub]
        exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg m])
  have h2 : ∫ s in Ioc ε (2 * ε),
      ((4 * Real.pi * s) ^ 2)⁻¹ * Real.exp (-(0 / (4 * s)) - m ^ 2 * s) ≤ M :=
    setIntegral_mono_set hi' (Eventually.of_forall fun _ => by positivity)
      (Eventually.of_forall hsub)
  rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (by linarith)] at h1
  have hcalc : (2 * ε - ε) * (((4 * Real.pi * (2 * ε)) ^ 2)⁻¹ * E) =
      |M| + 1 + 2 * E / (64 * Real.pi ^ 2) := by
    have hne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hEne : E ≠ 0 := hE.ne'
    have hden : A + 2 * E ≠ 0 := by positivity
    simp only [ε, A]
    field_simp
    ring
  have hpos : 0 < 2 * E / (64 * Real.pi ^ 2) := by positivity
  linarith [le_abs_self M, h1.trans h2]

private theorem green_le_green_zero_all (m : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    MassiveGreen.green m q ≤ MassiveGreen.green 0 q := by
  rcases hq.eq_or_lt with rfl | hq0
  · rw [green_zero_right_all m, green_zero_right_all 0]
  · rw [MassiveGreen.green, MassiveGreen.green]
    refine setIntegral_mono_on (MassiveGreen.integrableOn_heatWeight (m := m) hq0)
      (MassiveGreen.integrableOn_heatWeight (m := 0) hq0) measurableSet_Ioi fun s hs => ?_
    unfold MassiveGreen.heatWeight
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hs0 : 0 < s := hs
    rw [zero_pow two_ne_zero, zero_mul, sub_zero]
    nlinarith [sq_nonneg m]

private theorem tendsto_green_mass_zero {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun m : ℝ => MassiveGreen.green m q) (𝓝[>] 0) (𝓝 (MassiveGreen.green 0 q)) := by
  rcases hq.eq_or_lt with rfl | hq0
  · simpa only [green_zero_right_all] using tendsto_const_nhds
  · simp only [MassiveGreen.green]
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun m s => MassiveGreen.heatWeight m q s) (f := MassiveGreen.heatWeight 0 q)
      (l := 𝓝[>] (0 : ℝ)) (MassiveGreen.heatWeight 0 q)
      (Eventually.of_forall fun m =>
        (MassiveGreen.integrableOn_heatWeight (m := m) hq0).aestronglyMeasurable)
      (Eventually.of_forall fun m => (ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun s hs => ?_))
      (MassiveGreen.integrableOn_heatWeight (m := 0) hq0)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s _ => ?_))
    · rw [Real.norm_of_nonneg (MassiveGreen.heatWeight_nonneg m q s)]
      unfold MassiveGreen.heatWeight
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hs0 : 0 < s := hs
      rw [zero_pow two_ne_zero, zero_mul, sub_zero]
      nlinarith [sq_nonneg m]
    · have hcont : Continuous fun m : ℝ => MassiveGreen.heatWeight m q s := by
        unfold MassiveGreen.heatWeight
        fun_prop
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private theorem pairings_mono {ι : Type*} [DecidableEq ι] {C₁ C₂ : ι → ι → ℝ}
    (h0 : ∀ a b, 0 ≤ C₁ a b) (hle : ∀ a b, C₁ a b ≤ C₂ a b) :
    ∀ (k : ℕ) (s : Finset ι), 0 ≤ WickPairing.pairings C₁ k s ∧
      WickPairing.pairings C₁ k s ≤ WickPairing.pairings C₂ k s := by
  intro k
  induction k with
  | zero =>
    intro s
    simp only [WickPairing.pairings]
    split_ifs <;> norm_num
  | succ k ih =>
    intro s
    simp only [WickPairing.pairings]
    have hinv : 0 ≤ (2 * ((k : ℝ) + 1))⁻¹ := by positivity
    refine ⟨mul_nonneg hinv (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (h0 a b) (ih _).1),
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        mul_le_mul (hle a b) (ih _).2 (ih _).1 ((h0 a b).trans (hle a b))) hinv⟩

private theorem tendsto_pairings {ι α : Type*} [DecidableEq ι] {F : Filter α}
    {C : α → ι → ι → ℝ} {C₀ : ι → ι → ℝ}
    (hC : ∀ a b, Tendsto (fun t => C t a b) F (𝓝 (C₀ a b))) :
    ∀ (k : ℕ) (s : Finset ι),
      Tendsto (fun t => WickPairing.pairings (C t) k s) F (𝓝 (WickPairing.pairings C₀ k s)) := by
  intro k
  induction k with
  | zero =>
    intro s
    simp only [WickPairing.pairings]
    exact tendsto_const_nhds
  | succ k ih =>
    intro s
    simp only [WickPairing.pairings]
    refine Tendsto.const_mul _ (tendsto_finsetSum s fun a _ =>
      tendsto_finsetSum (s.erase a) fun b _ => (hC a b).mul (ih _))

private theorem density_le_zero (m : ℝ) (n : ℕ) (x : OSSchwartz.Configuration n) :
    FreeSchwinger.density m n x ≤ FreeSchwinger.density 0 n x :=
  (pairings_mono (fun _ _ => MassiveGreen.green_nonneg m _)
    (fun _ _ => green_le_green_zero_all m (sq_nonneg _)) _ _).2

private theorem tendsto_density_mass_zero (n : ℕ) (x : OSSchwartz.Configuration n) :
    Tendsto (fun m : ℝ => FreeSchwinger.density m n x) (𝓝[>] 0)
      (𝓝 (FreeSchwinger.density 0 n x)) :=
  tendsto_pairings (fun _ _ => tendsto_green_mass_zero (sq_nonneg _)) _ _

private theorem tendsto_hierarchy_mass_zero (n : ℕ) (f : OSSchwartz.Test n) :
    Tendsto (fun m : ℝ => ∫ x, FreeSchwinger.density m n x * f x) (𝓝[>] 0)
      (𝓝 (masslessHierarchy n f)) := by
  rw [masslessHierarchy_apply]
  have hdom : Integrable fun x : OSSchwartz.Configuration n =>
      FreeSchwinger.density 0 n x * |f x| := by
    have hs := OSSchwartz.schwartzSize_nonneg (n * 5) f
    have hQ : ∀ x, (1 + ‖x‖) ^ (n * 5) * |f x| ≤
        2 ^ (n * 5) * OSSchwartz.schwartzSize (n * 5) f := fun x => by
      have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n * 5, n * 5))
        (k := n * 5) (n := 0) le_rfl (Nat.zero_le _) f x
      rwa [norm_iteratedFDeriv_zero] at h
    refine ⟨((FreeSchwinger.measurable_density 0 n).mul
      (continuous_abs.comp f.continuous).measurable).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun x : OSSchwartz.Configuration n => ‖FreeSchwinger.density 0 n x * |f x|‖ₑ) =
        fun x => ENNReal.ofReal (FreeSchwinger.density 0 n x) * ‖f x‖ₑ := funext fun x => by
      rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (FreeSchwinger.density_nonneg x),
        abs_abs, ENNReal.ofReal_mul (FreeSchwinger.density_nonneg x), Real.eNorm_eq_ofReal_abs]
    rw [heq]
    exact lt_of_le_of_lt (lintegral_density_zero_mul_le (by positivity) hQ)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
        (ENNReal.pow_lt_top masslessGrowthConstant_lt_top)))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => FreeSchwinger.density 0 n x * |f x|)
    (Eventually.of_forall fun m =>
      ((FreeSchwinger.measurable_density m n).mul f.continuous.measurable).aestronglyMeasurable)
    (Eventually.of_forall fun m => Eventually.of_forall fun x => ?_) hdom
    (Eventually.of_forall fun x => (tendsto_density_mass_zero n x).mul_const (f x))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (FreeSchwinger.density_nonneg x)]
  exact mul_le_mul_of_nonneg_right (density_le_zero m n x) (abs_nonneg _)

private theorem masslessHierarchy_reflection_positive (N : ℕ)
    (f : (n : ℕ) → OSSchwartz.Test n) (h : (j k : ℕ) → OSSchwartz.Test (j + k))
    (hf : ∀ n, OSSchwartz.PositiveTimeOrdered (f n))
    (hh : ∀ j k, OSSchwartz.IsReflectedProduct (f j) (f k) (h j k)) :
    0 ≤ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, masslessHierarchy (j + k) (h j k) := by
  have hlim : Tendsto (fun m : ℝ => ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      ∫ x, FreeSchwinger.density m (j + k) x * h j k x) (𝓝[>] 0)
      (𝓝 (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, masslessHierarchy (j + k) (h j k))) :=
    tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ =>
      tendsto_hierarchy_mass_zero (j + k) (h j k)
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun m hm => ?_)
  have hpos := FreeSchwinger.hierarchy_reflection_positive hm N f h hf hh
  refine hpos.trans_eq (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_)
  exact FreeSchwinger.hierarchy_apply hm (h j k)

private theorem masslessHierarchy_eq_sum_joined {j k : ℕ} {d : OSSchwartz.Spacetime}
    (hd : 0 ≤ OSSchwartz.time d) {f : OSSchwartz.Test j} {g : OSSchwartz.Test k}
    (hf : OSSchwartz.PositiveTimeOrdered f) (hg : OSSchwartz.PositiveTimeOrdered g)
    {h : OSSchwartz.Test (j + k)}
    (hh : OSSchwartz.IsReflectedProduct f (OSSchwartz.blockTranslate d g) h)
    {L : ℕ} (hL : j ≤ L) :
    masslessHierarchy (j + k) h =
      ∑ l ∈ Finset.range (L + 1), FreeSchwinger.joined 0 d f g l / (l.factorial : ℝ) := by
  let F : OSSchwartz.Configuration j × OSSchwartz.Configuration k → ℝ := fun p =>
    ∑ l ∈ Finset.range (L + 1),
      FreeSchwinger.crossAt 0 d l p.1 p.2 * FreeSchwinger.testPair f g p / (l.factorial : ℝ)
  have hFm : Measurable F := Finset.measurable_sum _ fun l _ =>
    ((FreeSchwinger.measurable_crossAt d l).mul (FreeSchwinger.measurable_testPair f g)).div_const _
  have hpoint : ∀ z, FreeSchwinger.density 0 (j + k) z * h z = F (FreeSchwinger.splitMap d z) := by
    intro z
    rw [FreeSchwinger.density_split d z hL, hh z, OSSchwartz.blockTranslate_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    change _ = FreeSchwinger.crossAt 0 d l (FreeSchwinger.splitMap d z).1
        (FreeSchwinger.splitMap d z).2 *
      (f (OSSchwartz.timeReflectConfig j (OSSchwartz.firstPoints z)) *
        g (OSSchwartz.lastPoints z - OSSchwartz.blockDisp k d)) / _
    ring
  have hmp := FreeSchwinger.measurePreserving_splitMap (j := j) (k := k) d
  have h1 := integral_map (μ := (volume : Measure (OSSchwartz.Configuration (j + k))))
    hmp.measurable.aemeasurable (f := F) hFm.aestronglyMeasurable
  rw [hmp.map_eq] at h1
  rw [masslessHierarchy_apply, integral_congr_ae (Eventually.of_forall hpoint), ← h1]
  change ∫ p, ∑ l ∈ Finset.range (L + 1),
      FreeSchwinger.crossAt 0 d l p.1 p.2 * FreeSchwinger.testPair f g p / (l.factorial : ℝ) = _
  rw [integral_finsetSum _ fun l _ =>
    (FreeSchwinger.integrable_joined (m := 0) hd hf hg l).div_const _]
  exact Finset.sum_congr rfl fun l _ => integral_div _ _

private theorem massless_joined_zero {j k : ℕ} (d : OSSchwartz.Spacetime)
    (f : OSSchwartz.Test j) (g : OSSchwartz.Test k) :
    FreeSchwinger.joined 0 d f g 0 = masslessHierarchy j f * masslessHierarchy k g := by
  rw [masslessHierarchy_apply, masslessHierarchy_apply, FreeSchwinger.joined]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun p => ?_))
    (integral_prod_mul (fun x => FreeSchwinger.density 0 j x * f x)
      fun y => FreeSchwinger.density 0 k y * g y)
  change FreeSchwinger.density 0 j p.1 * FreeSchwinger.density 0 k p.2 * (f p.1 * g p.2) =
    FreeSchwinger.density 0 j p.1 * f p.1 * (FreeSchwinger.density 0 k p.2 * g p.2)
  ring

private theorem masslessHierarchy_sub_eq {j k : ℕ} {d : OSSchwartz.Spacetime}
    (hd : 0 ≤ OSSchwartz.time d) {f : OSSchwartz.Test j} {g : OSSchwartz.Test k}
    (hf : OSSchwartz.PositiveTimeOrdered f) (hg : OSSchwartz.PositiveTimeOrdered g)
    {h : OSSchwartz.Test (j + k)}
    (hh : OSSchwartz.IsReflectedProduct f (OSSchwartz.blockTranslate d g) h) :
    masslessHierarchy (j + k) h - masslessHierarchy j f * masslessHierarchy k g =
      ∑ l ∈ Finset.range j,
        FreeSchwinger.joined 0 d f g (l + 1) / ((l + 1).factorial : ℝ) := by
  rw [masslessHierarchy_eq_sum_joined hd hf hg hh le_rfl, Finset.sum_range_succ',
    massless_joined_zero]
  simp

private theorem masslessHierarchy_cluster {j k : ℕ} (f : OSSchwartz.Test j)
    (g : OSSchwartz.Test k) (a : OSSchwartz.Spacetime) (h : ℝ → OSSchwartz.Test (j + k))
    (hf : OSSchwartz.PositiveTimeOrdered f) (hg : OSSchwartz.PositiveTimeOrdered g)
    (ha0 : OSSchwartz.time a = 0) (ha : a ≠ 0)
    (hh : ∀ t, OSSchwartz.IsReflectedProduct f (OSSchwartz.blockTranslate (t • a) g) (h t)) :
    Tendsto (fun t => masslessHierarchy (j + k) (h t)) atTop
      (𝓝 (masslessHierarchy j f * masslessHierarchy k g)) := by
  have ht : ∀ t : ℝ, OSSchwartz.time (t • a) = 0 := fun t => by
    change t * OSSchwartz.time a = 0
    rw [ha0, mul_zero]
  have h1 : Tendsto (fun t : ℝ => ∑ l ∈ Finset.range j,
      FreeSchwinger.joined 0 (t • a) f g (l + 1) / ((l + 1).factorial : ℝ)) atTop (𝓝 0) := by
    have h2 := tendsto_finsetSum (Finset.range j) fun l _ =>
      (FreeSchwinger.tendsto_joined (m := 0) ha0 ha hf hg l).div_const ((l + 1).factorial : ℝ)
    simpa using h2
  have h3 := h1.add_const (masslessHierarchy j f * masslessHierarchy k g)
  rw [zero_add] at h3
  refine h3.congr fun t => ?_
  rw [← masslessHierarchy_sub_eq (ht t).ge hf hg (hh t), sub_add_cancel]

private theorem masslessHierarchy_osAxioms : OSSchwartz.OSAxioms masslessHierarchy where
  normalized := masslessHierarchy_normalized
  linear_growth := ⟨5, Real.exp (32 * masslessGrowthConstant.toReal), 2,
    fun n f _ => masslessHierarchy_growth n f⟩
  translation_invariant := fun _ a f _ => masslessHierarchy_translate _ a f
  rotation_invariant := fun _ R _ _ _ _ hg => masslessHierarchy_rotate _ R hg
  reflection_invariant := fun _ f _ => masslessHierarchy_reflect _ f
  permutation_invariant := fun _ σ f _ => masslessHierarchy_permute _ σ f
  reflection_positive := fun N f h hf hh => masslessHierarchy_reflection_positive N f h hf hh
  cluster := fun _ _ f g a h hf hg ha0 ha hh =>
    masslessHierarchy_cluster f g a h hf hg ha0 ha hh

private theorem masslessHierarchy_one (f : OSSchwartz.Test 1) : masslessHierarchy 1 f = 0 := by
  have h : ∀ x : OSSchwartz.Configuration 1, FreeSchwinger.density 0 1 x = 0 := fun x => by
    rw [FreeSchwinger.density, WickPairing.wick_eq_sum (FreeSchwinger.pointKernel_comm _)
      (Finset.mem_univ (0 : Fin 1)),
      show (Finset.univ : Finset (Fin 1)).erase 0 = ∅ from rfl, Finset.sum_empty]
  rw [masslessHierarchy_apply]
  simp only [h, zero_mul, integral_zero]

private theorem bumpTest_integral_pos :
    0 < ∫ x : OSSchwartz.Configuration 1, FreeSchwinger.bumpTest x := by
  refine FreeSchwinger.bumpTest.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    FreeSchwinger.bumpTest_hasCompactSupport FreeSchwinger.bumpTest_nonneg
    (x := FreeSchwinger.bumpCenter) ?_
  have h : FreeSchwinger.bumpTest FreeSchwinger.bumpCenter = 1 :=
    FreeSchwinger.bump.one_of_mem_closedBall
      (Metric.mem_closedBall_self FreeSchwinger.bump.rIn_pos.le)
  rw [h]
  exact one_ne_zero

private theorem masslessHierarchy_bump_lower_bound {t : ℝ} (ht : 1 ≤ t)
    {h : OSSchwartz.Test (1 + 1)}
    (hh : OSSchwartz.IsReflectedProduct FreeSchwinger.bumpTest
      (OSSchwartz.blockTranslate (OSSchwartz.timeSpacetime t) FreeSchwinger.bumpTest) h) :
    (64 * Real.pi ^ 2 * t ^ 2)⁻¹ * (∫ x, FreeSchwinger.bumpTest x) ^ 2 ≤
      masslessHierarchy (1 + 1) h := by
  have htime : OSSchwartz.time (OSSchwartz.timeSpacetime t) = t :=
    (OSSchwartz.timeSpacetime_coord t 0).trans (ite_eq_left rfl)
  have hd : 0 ≤ OSSchwartz.time (OSSchwartz.timeSpacetime t) := by linarith
  have hsub := masslessHierarchy_sub_eq hd FreeSchwinger.bumpTest_positiveTimeOrdered
    FreeSchwinger.bumpTest_positiveTimeOrdered hh
  rw [masslessHierarchy_one, zero_mul, sub_zero, Finset.sum_range_one] at hsub
  simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, div_one] at hsub
  rw [hsub, FreeSchwinger.joined]
  have hprod : (64 * Real.pi ^ 2 * t ^ 2)⁻¹ * (∫ x, FreeSchwinger.bumpTest x) ^ 2 =
      ∫ p : OSSchwartz.Configuration 1 × OSSchwartz.Configuration 1,
        (64 * Real.pi ^ 2 * t ^ 2)⁻¹ * FreeSchwinger.testPair FreeSchwinger.bumpTest
          FreeSchwinger.bumpTest p := by
    have hpm : (∫ p : OSSchwartz.Configuration 1 × OSSchwartz.Configuration 1,
        FreeSchwinger.testPair FreeSchwinger.bumpTest FreeSchwinger.bumpTest p) =
        (∫ x, FreeSchwinger.bumpTest x) * (∫ y, FreeSchwinger.bumpTest y) :=
      integral_prod_mul FreeSchwinger.bumpTest FreeSchwinger.bumpTest
    rw [integral_const_mul, pow_two (∫ x, FreeSchwinger.bumpTest x), ← hpm]
  rw [hprod]
  have hint_l : Integrable fun p : OSSchwartz.Configuration 1 × OSSchwartz.Configuration 1 =>
      (64 * Real.pi ^ 2 * t ^ 2)⁻¹ *
        FreeSchwinger.testPair FreeSchwinger.bumpTest FreeSchwinger.bumpTest p :=
    (FreeSchwinger.bumpTest.integrable.mul_prod FreeSchwinger.bumpTest.integrable).const_mul _
  refine integral_mono hint_l (FreeSchwinger.integrable_joined (m := 0) hd
    FreeSchwinger.bumpTest_positiveTimeOrdered FreeSchwinger.bumpTest_positiveTimeOrdered 1) ?_
  intro p
  dsimp only
  rw [FreeSchwinger.crossAt_one]
  by_cases hp : FreeSchwinger.testPair FreeSchwinger.bumpTest FreeSchwinger.bumpTest p = 0
  · simp [hp]
  · have hnn : 0 ≤ FreeSchwinger.testPair FreeSchwinger.bumpTest FreeSchwinger.bumpTest p :=
      mul_nonneg (FreeSchwinger.bumpTest_nonneg _) (FreeSchwinger.bumpTest_nonneg _)
    refine mul_le_mul_of_nonneg_right ?_ hnn
    have hx : FreeSchwinger.bumpTest p.1 ≠ 0 := left_ne_zero_of_mul hp
    have hy : FreeSchwinger.bumpTest p.2 ≠ 0 := right_ne_zero_of_mul hp
    have hnorm_time : ∀ s : ℝ, 0 ≤ s → ‖OSSchwartz.timeSpacetime s‖ = s := fun s hs => by
      have hsq : ‖OSSchwartz.timeSpacetime s‖ ^ 2 = s ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
        have hc0 : (OSSchwartz.timeSpacetime s) 0 = s :=
          (OSSchwartz.timeSpacetime_coord s 0).trans (ite_eq_left rfl)
        have hc1 : (OSSchwartz.timeSpacetime s) 1 = 0 :=
          (OSSchwartz.timeSpacetime_coord s 1).trans (ite_eq_right (by decide))
        have hc2 : (OSSchwartz.timeSpacetime s) 2 = 0 :=
          (OSSchwartz.timeSpacetime_coord s 2).trans (ite_eq_right (by decide))
        have hc3 : (OSSchwartz.timeSpacetime s) 3 = 0 :=
          (OSSchwartz.timeSpacetime_coord s 3).trans (ite_eq_right (by decide))
        rw [hc0, hc1, hc2, hc3]
        ring
      exact (pow_left_inj₀ (norm_nonneg _) hs two_ne_zero).mp hsq
    have hnorm_pt : ∀ z : OSSchwartz.Configuration 1, FreeSchwinger.bumpTest z ≠ 0 →
        ‖OSSchwartz.point z 0‖ ≤ 3 / 2 := fun z hz => by
      have hm : z ∈ Metric.closedBall FreeSchwinger.bumpCenter (1 / 2) := by
        have hts : tsupport (FreeSchwinger.bump : OSSchwartz.Configuration 1 → ℝ) =
            Metric.closedBall FreeSchwinger.bumpCenter (1 / 2) := FreeSchwinger.bump.tsupport_eq
        rw [← hts]
        exact subset_tsupport _ hz
      have hdist : ‖z - FreeSchwinger.bumpCenter‖ ≤ 1 / 2 := by
        rwa [← dist_eq_norm]
      have hbc : ‖OSSchwartz.point FreeSchwinger.bumpCenter 0‖ = 1 := by
        rw [FreeSchwinger.bumpCenter, OSSchwartz.point_assemble]
        exact hnorm_time 1 zero_le_one
      have hsub_pt : OSSchwartz.point (z - FreeSchwinger.bumpCenter) 0 =
          OSSchwartz.point z 0 - OSSchwartz.point FreeSchwinger.bumpCenter 0 := by
        apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective
        funext μ
        rw [OSSchwartz.point_coord]
        change WithLp.equiv 2 (Fin (4 * 1) → ℝ) z _ -
            WithLp.equiv 2 (Fin (4 * 1) → ℝ) FreeSchwinger.bumpCenter _ =
          WithLp.equiv 2 (Fin 4 → ℝ) (OSSchwartz.point z 0) μ -
            WithLp.equiv 2 (Fin 4 → ℝ) (OSSchwartz.point FreeSchwinger.bumpCenter 0) μ
        rw [OSSchwartz.point_coord, OSSchwartz.point_coord]
      have hpt_le : ‖OSSchwartz.point (z - FreeSchwinger.bumpCenter) 0‖ ≤
          ‖z - FreeSchwinger.bumpCenter‖ := by
        have hsq : ‖OSSchwartz.point (z - FreeSchwinger.bumpCenter) 0‖ ^ 2 =
            ‖z - FreeSchwinger.bumpCenter‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
          simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
          have hq : ∀ μ : Fin 4, OSSchwartz.point (z - FreeSchwinger.bumpCenter) 0 μ =
              (z - FreeSchwinger.bumpCenter) ⟨μ.val, by omega⟩ := fun μ => by
            simpa using OSSchwartz.point_coord (z - FreeSchwinger.bumpCenter) 0 μ
          rw [hq 0, hq 1, hq 2, hq 3]
          symm
          exact Fin.sum_univ_four (fun k : Fin 4 => (z - FreeSchwinger.bumpCenter) k ^ 2)
        exact le_of_eq ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq)
      have h1 := hpt_le.trans hdist
      rw [hsub_pt] at h1
      have htri := norm_le_insert' (OSSchwartz.point z 0)
        (OSSchwartz.point FreeSchwinger.bumpCenter 0)
      linarith
    have hnx := hnorm_pt p.1 hx
    have hny := hnorm_pt p.2 hy
    have hnt : ‖OSSchwartz.timeSpacetime t‖ = t := hnorm_time t (by linarith)
    have hdiff_pos : 0 < ‖FreeSchwinger.reflectPoint (OSSchwartz.point p.1 0) -
        (OSSchwartz.point p.2 0 + OSSchwartz.timeSpacetime t)‖ := by
      have htx : 0 < OSSchwartz.time (OSSchwartz.point p.1 0) :=
        FreeSchwinger.bumpTest_positiveTimeOrdered.time_pos hx 0
      have hty : 0 < OSSchwartz.time (OSSchwartz.point p.2 0) :=
        FreeSchwinger.bumpTest_positiveTimeOrdered.time_pos hy 0
      have htr : OSSchwartz.time (FreeSchwinger.reflectPoint (OSSchwartz.point p.1 0)) =
          -OSSchwartz.time (OSSchwartz.point p.1 0) := by
        simp [FreeSchwinger.reflectPoint, OSSchwartz.time, OSSchwartz.timeReflectSpacetime]
      have htdiff : OSSchwartz.time (FreeSchwinger.reflectPoint (OSSchwartz.point p.1 0) -
          (OSSchwartz.point p.2 0 + OSSchwartz.timeSpacetime t)) =
          -(OSSchwartz.time (OSSchwartz.point p.1 0) +
            OSSchwartz.time (OSSchwartz.point p.2 0) + t) := by
        change OSSchwartz.time (FreeSchwinger.reflectPoint (OSSchwartz.point p.1 0)) -
            (OSSchwartz.time (OSSchwartz.point p.2 0) +
              OSSchwartz.time (OSSchwartz.timeSpacetime t)) = _
        rw [htr, htime]
        ring
      have habs : |OSSchwartz.time (FreeSchwinger.reflectPoint (OSSchwartz.point p.1 0) -
          (OSSchwartz.point p.2 0 + OSSchwartz.timeSpacetime t))| ≤
          ‖FreeSchwinger.reflectPoint (OSSchwartz.point p.1 0) -
            (OSSchwartz.point p.2 0 + OSSchwartz.timeSpacetime t)‖ :=
        PiLp.norm_apply_le _ 0
      rw [htdiff, abs_neg, abs_of_pos (by linarith)] at habs
      linarith
    have hdiff_le : ‖FreeSchwinger.reflectPoint (OSSchwartz.point p.1 0) -
        (OSSchwartz.point p.2 0 + OSSchwartz.timeSpacetime t)‖ ≤ 4 * t := by
      have h1 : ‖FreeSchwinger.reflectPoint (OSSchwartz.point p.1 0)‖ =
          ‖OSSchwartz.point p.1 0‖ := LinearIsometryEquiv.norm_map _ _
      calc ‖FreeSchwinger.reflectPoint (OSSchwartz.point p.1 0) -
              (OSSchwartz.point p.2 0 + OSSchwartz.timeSpacetime t)‖
          ≤ ‖FreeSchwinger.reflectPoint (OSSchwartz.point p.1 0)‖ +
              ‖OSSchwartz.point p.2 0 + OSSchwartz.timeSpacetime t‖ := norm_sub_le _ _
        _ ≤ ‖OSSchwartz.point p.1 0‖ + (‖OSSchwartz.point p.2 0‖ +
              ‖OSSchwartz.timeSpacetime t‖) := by
            have h2 := norm_add_le (OSSchwartz.point p.2 0) (OSSchwartz.timeSpacetime t)
            rw [h1]
            linarith
        _ ≤ 4 * t := by rw [hnt]; linarith
    rw [FreeSchwinger.joinKernel, FreeSchwinger.propagator,
      masslessGreen_eq_green_zero (sq_pos_of_pos hdiff_pos), masslessGreen,
      ite_eq_left (sq_pos_of_pos hdiff_pos)]
    have hpi : 0 < Real.pi := Real.pi_pos
    refine inv_anti₀ (by positivity) ?_
    have hsq : ‖FreeSchwinger.reflectPoint (OSSchwartz.point p.1 0) -
        (OSSchwartz.point p.2 0 + OSSchwartz.timeSpacetime t)‖ ^ 2 ≤ (4 * t) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdiff_le 2
    nlinarith [sq_pos_of_pos hpi]

theorem masslessHierarchy_meets_reconstruction_hypotheses :
    OSSchwartz.OSAxioms masslessHierarchy ∧
      OSSchwartz.HasConnectedTwoPoint masslessHierarchy ∧
      ∀ Δ : ℝ, 0 < Δ → ¬ OSSchwartz.HasExponentialClustering masslessHierarchy Δ := by
  refine ⟨masslessHierarchy_osAxioms, ?_, ?_⟩
  · have hf := FreeSchwinger.bumpTest_positiveTimeOrdered
    obtain ⟨h, hh⟩ := OSSchwartz.exists_reflectedProduct
      FreeSchwinger.bumpTest FreeSchwinger.bumpTest
    refine ⟨FreeSchwinger.bumpTest, h, FreeSchwinger.bumpTest_hasCompactSupport,
      fun _ hx => FreeSchwinger.time_pos_of_mem_tsupport hx, hh, ?_⟩
    have h0 := masslessHierarchy_sub_eq (d := 0) (le_of_eq rfl) hf hf
      (by rw [OSSchwartz.blockTranslate_zero]; exact hh)
    rw [Finset.sum_range_one] at h0
    have hpos := FreeSchwinger.joined_one_pos (m := 0)
    intro heq
    rw [heq, sub_self] at h0
    simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, div_one] at h0
    exact hpos.ne h0
  · intro Δ hΔ hC
    obtain ⟨C, hC⟩ := hC 1 1 FreeSchwinger.bumpTest FreeSchwinger.bumpTest
      FreeSchwinger.bumpTest_positiveTimeOrdered FreeSchwinger.bumpTest_positiveTimeOrdered
    have hIpos := bumpTest_integral_pos
    have hpi : 0 < Real.pi := Real.pi_pos
    have hpos : 0 < (64 * Real.pi ^ 2)⁻¹ * (∫ x, FreeSchwinger.bumpTest x) ^ 2 := by positivity
    have hlim : Tendsto (fun t : ℝ => C * (t ^ 2 * Real.exp (-(Δ * t)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => u ^ 2 * Real.exp (-u)) atTop (𝓝 0) :=
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
      have h2 : Tendsto (fun t : ℝ => (Δ * t) ^ 2 * Real.exp (-(Δ * t))) atTop (𝓝 0) :=
        h1.comp (tendsto_id.const_mul_atTop hΔ)
      have h3 : (fun t : ℝ => C * (t ^ 2 * Real.exp (-(Δ * t)))) =
          fun t => (C / Δ ^ 2) * ((Δ * t) ^ 2 * Real.exp (-(Δ * t))) := funext fun t => by
        have hΔne : Δ ≠ 0 := hΔ.ne'
        field_simp
      rw [h3]
      simpa only [mul_zero] using h2.const_mul (C / Δ ^ 2)
    have hle : ∀ᶠ t : ℝ in atTop,
        (64 * Real.pi ^ 2)⁻¹ * (∫ x, FreeSchwinger.bumpTest x) ^ 2 ≤
          C * (t ^ 2 * Real.exp (-(Δ * t))) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      obtain ⟨h, hh⟩ := OSSchwartz.exists_reflectedProduct FreeSchwinger.bumpTest
        (OSSchwartz.blockTranslate (OSSchwartz.timeSpacetime t) FreeSchwinger.bumpTest)
      have hlow := masslessHierarchy_bump_lower_bound ht hh
      have hup := hC t h (by linarith) hh
      rw [masslessHierarchy_one, zero_mul, sub_zero] at hup
      have hbound : (64 * Real.pi ^ 2 * t ^ 2)⁻¹ * (∫ x, FreeSchwinger.bumpTest x) ^ 2 ≤
          C * Real.exp (-(Δ * t)) := hlow.trans ((le_abs_self _).trans hup)
      have ht2 : 0 < t ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hbound ht2.le
      have hlhs : t ^ 2 * ((64 * Real.pi ^ 2 * t ^ 2)⁻¹ *
          (∫ x, FreeSchwinger.bumpTest x) ^ 2) =
          (64 * Real.pi ^ 2)⁻¹ * (∫ x, FreeSchwinger.bumpTest x) ^ 2 := by
        have htne : t ≠ 0 := by linarith
        have hpine : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp
      rw [hlhs] at hmul
      linarith
    have hcontra : (64 * Real.pi ^ 2)⁻¹ * (∫ x, FreeSchwinger.bumpTest x) ^ 2 ≤ 0 :=
      ge_of_tendsto hlim hle
    linarith

private def pushProj {H H₀ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    (V : H ≃ₗᵢ[ℂ] H₀) (P : OrthogonalProjection H) : OrthogonalProjection H₀ where
  toClm := (V : H →L[ℂ] H₀).comp (P.toClm.comp (V.symm : H₀ →L[ℂ] H))
  idempotent := by
    ext x
    change V (P.toClm (V.symm (V (P.toClm (V.symm x))))) = V (P.toClm (V.symm x))
    rw [V.symm_apply_apply, P.apply_apply]
  self_adjoint := fun x y => by
    change ⟪V (P.toClm (V.symm x)), y⟫_ℂ = ⟪x, V (P.toClm (V.symm y))⟫_ℂ
    calc ⟪V (P.toClm (V.symm x)), y⟫_ℂ
        = ⟪P.toClm (V.symm x), V.symm y⟫_ℂ := V.inner_map_eq_flip _ _
      _ = ⟪V.symm x, P.toClm (V.symm y)⟫_ℂ := P.self_adjoint _ _
      _ = ⟪x, V (P.toClm (V.symm y))⟫_ℂ := by
          simpa only [LinearIsometryEquiv.apply_symm_apply] using
            (V.inner_map_map (V.symm x) (P.toClm (V.symm y))).symm

private def pushBorelPVM {H H₀ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    (V : H ≃ₗᵢ[ℂ] H₀) (E : BorelPVM H) : BorelPVM H₀ where
  proj := fun S hS => pushProj V (E.proj S hS)
  proj_empty := by
    rw [E.proj_empty]
    apply OrthogonalProjection.ext
    ext x
    simp [pushProj, OrthogonalProjection.zero]
  proj_univ := by
    rw [E.proj_univ]
    apply OrthogonalProjection.ext
    ext x
    simp [pushProj, OrthogonalProjection.id]
  proj_inter := fun S T hS hT => by
    ext x
    change V ((E.proj (S ∩ T) (hS.inter hT)).toClm (V.symm x)) =
      V ((E.proj S hS).toClm (V.symm (V ((E.proj T hT).toClm (V.symm x)))))
    rw [V.symm_apply_apply, E.proj_inter]
    rfl
  proj_iUnion_disjoint := fun f hf hdisj x => by
    have h := E.proj_iUnion_disjoint f hf hdisj (V.symm x)
    have hc := (V.continuous.tendsto _).comp h
    refine hc.congr fun n => ?_
    change V (∑ i ∈ Finset.range n, (E.proj (f i) (hf i)).toClm (V.symm x)) =
      ∑ i ∈ Finset.range n, V ((E.proj (f i) (hf i)).toClm (V.symm x))
    exact map_sum V _ _

private theorem scalarPVMMeasureB_pushBorelPVM {H H₀ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] (V : H ≃ₗᵢ[ℂ] H₀) (E : BorelPVM H) (x : H₀) :
    BorelPVM.scalarPVMMeasureB (pushBorelPVM V E) x =
      BorelPVM.scalarPVMMeasureB E (V.symm x) := by
  refine Measure.ext fun S hS => ?_
  rw [BorelPVM.scalarPVMMeasureB_apply _ x S hS,
    BorelPVM.scalarPVMMeasureB_apply _ (V.symm x) S hS]
  change ENNReal.ofReal (‖V ((E.proj S hS).toClm (V.symm x))‖ *
      ‖V ((E.proj S hS).toClm (V.symm x))‖) = _
  rw [V.norm_map]

private theorem toFun_eq_of_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S T : UnboundedOperator H} (h : S = T) {x : H} (hxS : x ∈ S.domain)
    (hxT : x ∈ T.domain) : S.toFun ⟨x, hxS⟩ = T.toFun ⟨x, hxT⟩ := by
  subst h
  rfl

private theorem inner_fieldWord_eq_smeared {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (qft : WightmanTheory Unit H)
    (hF : HermitianCyclicFields qft) (hstar : hF.starIndex = id)
    (ops₁ ops₂ : List (Unit × SchwartzSpace4)) :
    ⟪(qft.fieldWord ops₁ : H), (qft.fieldWord ops₂ : H)⟫_ℂ =
      smearedWightmanFunction qft (ops₁.reverse ++ ops₂) := by
  induction ops₁ generalizing ops₂ with
  | nil =>
    rw [List.reverse_nil, List.nil_append, WightmanTheory.fieldWord_nil]
    rfl
  | cons p ops₁ ih =>
    obtain ⟨α, f⟩ := p
    rw [WightmanTheory.fieldWord_cons, hF.hermitian, hstar, id_eq,
      ← WightmanTheory.fieldWord_cons, ih ((α, f) :: ops₂), List.reverse_cons, List.append_assoc,
      List.singleton_append]

private theorem smeared_eq_ofFn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (qft : WightmanTheory Unit H) (ops : List (Unit × SchwartzSpace4)) :
    smearedWightmanFunction qft ops =
      smearedWightmanFunction qft (List.ofFn fun i : Fin ops.length =>
        ((ops.get i).1, (ops.get i).2)) := by
  congr 1
  exact (List.ofFn_get ops).symm

theorem masslessHierarchy_reconstructed_no_massGap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {qft : WightmanTheory Unit H}
    (hR : IsMasslessReconstruction OSSchwartz.scalarType masslessHierarchy.toFamily qft) :
    ∀ Δ : ℝ, ¬ qft.hasMassGap Δ := by
  intro Δ hgap
  have hΔ : 0 < Δ := hgap.1
  have hA := OSSchwartz.familyOSAxioms_toFamily masslessHierarchy_osAxioms
  have hC := Bridge.complexFamily_of hA
  obtain ⟨F⟩ := Bridge.exists_tubeFamily_of hC
  let D := F.data hC
  have hS := F.data_spectral hC
  have hU : D.UniqueVacuum := fun ψ hψ =>
    uniqueVacuum_of_spatialCluster hA F ψ fun a => hψ (GNS.shift a)
  let qft₀ : WightmanTheory Unit D.Space := GNS.WightmanData.theory hS hU
  have hN₀ : qft₀.isNontrivial := Bridge.isNontrivial_of hA F hU
    (OSSchwartz.connectedTwoPointAt_toFamily masslessHierarchy_osAxioms
      masslessHierarchy_meets_reconstruction_hypotheses.2.1)
  have hR₀ : IsMasslessReconstruction OSSchwartz.scalarType masslessHierarchy.toFamily qft₀ :=
    { hermitian := GNS.WightmanData.exists_hermitianCyclicFields hS hU (F.data_entireBoost hC)
      nontrivial := hN₀
      spin := ⟨Spin.lorentzRep OSSchwartz.scalarType,
        Bridge.isLorentzForm OSSchwartz.scalarType, fun _ _ _ => rfl⟩
      continuous_rep := D.continuous_rep_joint (Bridge.continuous_spin OSSchwartz.scalarType)
      vacuum_unique := fun ψ hψ => uniqueVacuum_of_spatialCluster hA F ψ hψ
      continuation := fun n α => ⟨F.kernel n α, Bridge.isFamilyContinuation hA F hU n α,
        fun K hK hKC => F.growth n α K hK fun y hy => Bridge.orderedCone_of_tube (hKC y hy)⟩ }
  obtain ⟨hF, hstar⟩ := hR.hermitian
  obtain ⟨hF₀, hstar₀⟩ := hR₀.hermitian
  have hW_eq : ∀ ops : List (Unit × SchwartzSpace4),
      smearedWightmanFunction qft ops = smearedWightmanFunction qft₀ ops := fun ops => by
    rw [smeared_eq_ofFn qft ops, smeared_eq_ofFn qft₀ ops]
    exact hR.expectation_unique hR₀ ops.length (fun i => (ops.get i).1) (fun i => (ops.get i).2)
  have hinner_word : ∀ ops₁ ops₂ : List (Unit × SchwartzSpace4),
      ⟪(qft.fieldWord ops₁ : H), (qft.fieldWord ops₂ : H)⟫_ℂ =
        ⟪(qft₀.fieldWord ops₁ : D.Space), (qft₀.fieldWord ops₂ : D.Space)⟫_ℂ := fun ops₁ ops₂ => by
    rw [inner_fieldWord_eq_smeared qft hF hstar, inner_fieldWord_eq_smeared qft₀ hF₀ hstar₀, hW_eq]
  let comb : (List (Unit × SchwartzSpace4) →₀ ℂ) →ₗ[ℂ] H :=
    Finsupp.linearCombination ℂ fun ops => (qft.fieldWord ops : H)
  let comb₀ : (List (Unit × SchwartzSpace4) →₀ ℂ) →ₗ[ℂ] D.Space :=
    Finsupp.linearCombination ℂ fun ops => (qft₀.fieldWord ops : D.Space)
  have hrange : (LinearMap.range comb : Set H) = (qft.vacuumDomain : Set H) := by
    change (LinearMap.range (Finsupp.linearCombination ℂ fun ops => (qft.fieldWord ops : H)) :
      Set H) = _
    rw [Finsupp.range_linearCombination]
    rfl
  have hrange₀ : (LinearMap.range comb₀ : Set D.Space) = (qft₀.vacuumDomain : Set D.Space) := by
    change (LinearMap.range (Finsupp.linearCombination ℂ fun ops =>
      (qft₀.fieldWord ops : D.Space)) : Set D.Space) = _
    rw [Finsupp.range_linearCombination]
    rfl
  have hdense : Dense (LinearMap.range comb : Set H) := by rw [hrange]; exact hF.cyclic
  have hdense₀ : Dense (LinearMap.range comb₀ : Set D.Space) := by rw [hrange₀]; exact hF₀.cyclic
  have hnorm_eq : ∀ u, ‖comb₀ u‖ = ‖comb u‖ := fun u => by
    have hi : ⟪comb₀ u, comb₀ u⟫_ℂ = ⟪comb u, comb u⟫_ℂ := by
      simp only [comb, comb₀, Finsupp.linearCombination_apply, Finsupp.sum, inner_sum, sum_inner,
        inner_smul_left, inner_smul_right]
      refine Finset.sum_congr rfl fun ops₁ _ => congrArg (u ops₁ * ·) ?_
      refine Finset.sum_congr rfl fun ops₂ _ => ?_
      rw [hinner_word ops₂ ops₁]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hi
    have hsq : ‖comb₀ u‖ ^ 2 = ‖comb u‖ ^ 2 := by exact_mod_cast hi
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq
  let V₁ : H →ₗᵢ[ℂ] D.Space := comb₀.extendOfIsometry (e := comb) hdense hnorm_eq
  let V₂ : D.Space →ₗᵢ[ℂ] H :=
    comb.extendOfIsometry (e := comb₀) hdense₀ fun u => (hnorm_eq u).symm
  have hV₁_word : ∀ ops, V₁ (qft.fieldWord ops : H) = (qft₀.fieldWord ops : D.Space) := by
    intro ops
    have h1 : comb (Finsupp.single ops 1) = (qft.fieldWord ops : H) := by simp [comb]
    have h2 : comb₀ (Finsupp.single ops 1) = (qft₀.fieldWord ops : D.Space) := by simp [comb₀]
    rw [← h1, ← h2]
    exact LinearMap.extendOfIsometry_eq comb₀ hdense hnorm_eq (Finsupp.single ops 1)
  have hV₂_word : ∀ ops, V₂ (qft₀.fieldWord ops : D.Space) = (qft.fieldWord ops : H) := by
    intro ops
    have h1 : comb₀ (Finsupp.single ops 1) = (qft₀.fieldWord ops : D.Space) := by simp [comb₀]
    have h2 : comb (Finsupp.single ops 1) = (qft.fieldWord ops : H) := by simp [comb]
    rw [← h1, ← h2]
    exact LinearMap.extendOfIsometry_eq comb hdense₀ (fun u => (hnorm_eq u).symm)
      (Finsupp.single ops 1)
  have hleft : Function.LeftInverse V₂ V₁ := fun x => by
    have hspan : ∀ v ∈ (qft.vacuumDomain : Set H), V₂ (V₁ v) = v := fun v hv => by
      have hv' : v ∈ Submodule.span ℂ (Set.range fun ops => (qft.fieldWord ops : H)) := hv
      clear hv
      induction hv' using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨ops, rfl⟩ := hx
        rw [hV₁_word, hV₂_word]
      | zero => simp
      | add u w _ _ ihu ihw => rw [map_add, map_add, ihu, ihw]
      | smul c u _ ihu => rw [map_smul, map_smul, ihu]
    exact congrFun (Continuous.ext_on hF.cyclic (V₂.continuous.comp V₁.continuous) continuous_id
      hspan) x
  have hright : Function.RightInverse V₂ V₁ := fun y => by
    have hspan : ∀ v ∈ (qft₀.vacuumDomain : Set D.Space), V₁ (V₂ v) = v := fun v hv => by
      have hv' : v ∈ Submodule.span ℂ (Set.range fun ops => (qft₀.fieldWord ops : D.Space)) := hv
      clear hv
      induction hv' using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨ops, rfl⟩ := hx
        rw [hV₂_word, hV₁_word]
      | zero => simp
      | add u w _ _ ihu ihw => rw [map_add, map_add, ihu, ihw]
      | smul c u _ ihu => rw [map_smul, map_smul, ihu]
    exact congrFun (Continuous.ext_on hF₀.cyclic (V₁.continuous.comp V₂.continuous) continuous_id
      hspan) y
  let V : H ≃ₗᵢ[ℂ] D.Space :=
    { toLinearEquiv := LinearEquiv.ofLinearMap V₁.toLinearMap V₂.toLinearMap
        (LinearMap.ext hright) (LinearMap.ext hleft)
      norm_map' := V₁.norm_map }
  have hspin1 : ∀ q : WightmanTheory Unit H,
      IsMasslessReconstruction OSSchwartz.scalarType masslessHierarchy.toFamily q →
      q.spinRep 1 () () = 1 := fun q hq => by
    obtain ⟨ρ, hρ, hsp⟩ := hq.spin
    rw [hsp 1 () ()]
    have h1 : sl2c_to_lorentz (1 : SL2C) = 1 := by
      apply Subtype.ext
      change sl2cToLorentzMatrix (1 : SL2C) = 1
      ext μ ν
      have hdiag := PCTScalarVectorControl.sl2cToLorentzMatrix_of_diagonal
        (A := (1 : SL2C)) (a := (1 : ℂ)) (d := (1 : ℂ)) (by
          ext i j
          fin_cases i <;> fin_cases j <;> simp)
      rw [hdiag]
      fin_cases μ <;> fin_cases ν <;> norm_num
    rw [h1, inv_one, RestrictedLorentzGroup.one_val]
    have hc1 : Spin.complexify (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1 := by
      ext μ ν
      by_cases hμν : μ = ν <;> simp [Spin.complexify, Matrix.one_apply, hμν]
    rw [hc1, hρ.map_one]
    simp
  have hq_spin1 : qft.spinRep 1 () () = 1 := hspin1 qft hR
  have hq₀_spin1 : qft₀.spinRep 1 () () = 1 := by
    change Spin.spin OSSchwartz.scalarType 1 () () = 1
    rw [Spin.spin_one]
    simp
  have hV_word : ∀ ops, V (qft.fieldWord ops : H) = (qft₀.fieldWord ops : D.Space) := hV₁_word
  have hV_trans : ∀ (a : MinkowskiSpace) (x : H),
      V (qft.poincareRep (a, 1) x) = qft₀.poincareRep (a, 1) (V x) := fun a x => by
    let ga : PoincareCover := (a, 1)
    have hdom_eq : ∀ u : List (Unit × SchwartzSpace4),
        qft.poincareRep ga (qft.fieldWord u : H) =
          (qft.fieldWord (u.map fun r => (r.1, poincareActTestFn ga r.2)) : H) := by
      intro u
      induction u with
      | nil => exact qft.vacuum_invariant ga
      | cons r u ihu =>
        obtain ⟨β, g⟩ := r
        obtain rfl : β = () := Subsingleton.elim β ()
        rw [List.map_cons, WightmanTheory.fieldWord_cons, WightmanTheory.fieldWord_cons,
          qft.covariance ga () g (qft.fieldWord u), Finset.univ_unique, Finset.sum_singleton]
        change qft.spinRep 1 () () • (qft.fieldMap () (poincareActTestFn ga g)
            ⟨qft.poincareRep ga (qft.fieldWord u : H), _⟩ : H) = _
        rw [hq_spin1, one_smul]
        exact congrArg (fun z : qft.commonDomain =>
          (qft.fieldMap () (poincareActTestFn ga g) z : H)) (Subtype.ext ihu)
    have hdom_eq₀ : ∀ u : List (Unit × SchwartzSpace4),
        qft₀.poincareRep ga (qft₀.fieldWord u : D.Space) =
          (qft₀.fieldWord (u.map fun r => (r.1, poincareActTestFn ga r.2)) : D.Space) := by
      intro u
      induction u with
      | nil => exact qft₀.vacuum_invariant ga
      | cons r u ihu =>
        obtain ⟨β, g⟩ := r
        obtain rfl : β = () := Subsingleton.elim β ()
        rw [List.map_cons, WightmanTheory.fieldWord_cons, WightmanTheory.fieldWord_cons,
          qft₀.covariance ga () g (qft₀.fieldWord u), Finset.univ_unique, Finset.sum_singleton]
        change qft₀.spinRep 1 () () • (qft₀.fieldMap () (poincareActTestFn ga g)
            ⟨qft₀.poincareRep ga (qft₀.fieldWord u : D.Space), _⟩ : D.Space) = _
        rw [hq₀_spin1, one_smul]
        exact congrArg (fun z : qft₀.commonDomain =>
          (qft₀.fieldMap () (poincareActTestFn ga g) z : D.Space)) (Subtype.ext ihu)
    have hword : ∀ ops, V (qft.poincareRep ga (qft.fieldWord ops : H)) =
        qft₀.poincareRep ga (V (qft.fieldWord ops : H)) := fun ops => by
      rw [hdom_eq ops, hV_word, hV_word, hdom_eq₀ ops]
    have hspan : ∀ v ∈ (qft.vacuumDomain : Set H),
        V (qft.poincareRep ga v) = qft₀.poincareRep ga (V v) := fun v hv => by
      have hv' : v ∈ Submodule.span ℂ (Set.range fun ops => (qft.fieldWord ops : H)) := hv
      clear hv
      induction hv' using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨ops, rfl⟩ := hx
        exact hword ops
      | zero => simp
      | add u w _ _ ihu ihw => rw [map_add, map_add, map_add, map_add, ihu, ihw]
      | smul c u _ ihu => rw [map_smul, map_smul, map_smul, map_smul, ihu]
    exact congrFun (Continuous.ext_on hF.cyclic
      (V.continuous.comp (qft.poincareRep ga).continuous)
      ((qft₀.poincareRep ga).continuous.comp V.continuous) hspan) x
  obtain ⟨G, hG, hG1, hG2⟩ := qft.translations_generated 0
  obtain ⟨G₀, hG₀, hG₀1, hG₀2⟩ := qft₀.translations_generated 0
  have hgen_eq : qft.energyMomentumOp 0 = G.generator :=
    UnboundedOperator.ext (Subset.antisymm hG1 hG2)
  have hgen_eq₀ : qft₀.energyMomentumOp 0 = G₀.generator :=
    UnboundedOperator.ext (Subset.antisymm hG₀1 hG₀2)
  have hGU : ∀ (t : ℝ) (x : H), V ((G.U t).toClm x) = (G₀.U t).toClm (V x) := fun t x => by
    rw [hG t, hG₀ t]
    exact hV_trans (Pi.single 0 t) x
  have hG_dom : ∀ x : H, V x ∈ (qft₀.energyMomentumOp 0).domain ↔
      x ∈ (qft.energyMomentumOp 0).domain := fun x => by
    rw [hgen_eq, hgen_eq₀]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨V.symm y, ?_⟩
      have hc := (V.symm.continuous.tendsto y).comp hy
      refine hc.congr fun t => ?_
      change V.symm (((t : ℂ) * Complex.I)⁻¹ • ((G₀.U t).toClm (V x) - V x)) =
        ((t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm x - x)
      rw [← hGU t x, ← map_sub, ← map_smul, V.symm_apply_apply]
    · rintro ⟨y, hy⟩
      refine ⟨V y, ?_⟩
      have hc := (V.continuous.tendsto y).comp hy
      refine hc.congr fun t => ?_
      change V (((t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm x - x)) =
        ((t : ℂ) * Complex.I)⁻¹ • ((G₀.U t).toClm (V x) - V x)
      rw [map_smul, map_sub, hGU t x]
  have hG_toFun : ∀ (x : H) (hx : x ∈ (qft.energyMomentumOp 0).domain)
      (hVx : V x ∈ (qft₀.energyMomentumOp 0).domain),
      (qft₀.energyMomentumOp 0).toFun ⟨V x, hVx⟩ = V ((qft.energyMomentumOp 0).toFun ⟨x, hx⟩) := by
    intro x hx hVx
    have hx' : x ∈ G.generator.domain := hgen_eq ▸ hx
    have hVx' : V x ∈ G₀.generator.domain := hgen_eq₀ ▸ hVx
    rw [toFun_eq_of_eq hgen_eq hx hx', toFun_eq_of_eq hgen_eq₀ hVx hVx']
    have ht1 : Tendsto (fun t : ℝ => ((t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm x - x))
        (𝓝[≠] (0 : ℝ)) (𝓝 (G.generator.toFun ⟨x, hx'⟩)) := hx'.choose_spec
    have ht2 : Tendsto (fun t : ℝ => ((t : ℂ) * Complex.I)⁻¹ • ((G₀.U t).toClm (V x) - V x))
        (𝓝[≠] (0 : ℝ)) (𝓝 (G₀.generator.toFun ⟨V x, hVx'⟩)) := hVx'.choose_spec
    have ht3 : Tendsto (fun t : ℝ => ((t : ℂ) * Complex.I)⁻¹ • ((G₀.U t).toClm (V x) - V x))
        (𝓝[≠] (0 : ℝ)) (𝓝 (V (G.generator.toFun ⟨x, hx'⟩))) := by
      refine ((V.continuous.tendsto _).comp ht1).congr fun t => ?_
      change V (((t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm x - x)) = _
      rw [map_smul, map_sub, hGU t x]
    exact tendsto_nhds_unique ht2 ht3
  have hrep_push : BoundedTransformLift.RepresentsBW (qft₀.energyMomentumOp 0)
      (qft₀.momentum_selfAdjoint 0) (pushBorelPVM V qft.spectralMeasureH.pvm) := by
    obtain ⟨⟨hdom, henergy⟩, htie⟩ := qft.spectralMeasureH.represents
    refine ⟨⟨fun y => ?_, fun y => ?_⟩, fun y z => ?_⟩
    · rw [scalarPVMMeasureB_pushBorelPVM]
      have h1 := hdom (V.symm y)
      simp only [SetLike.mem_coe] at h1 ⊢
      rw [← h1, ← hG_dom (V.symm y), V.apply_symm_apply]
    · have hy : V.symm (y : D.Space) ∈ (qft.energyMomentumOp 0).domain :=
        (hG_dom (V.symm (y : D.Space))).mp (by simpa only [V.apply_symm_apply] using y.property)
      rw [scalarPVMMeasureB_pushBorelPVM, henergy ⟨V.symm (y : D.Space), hy⟩]
      have hact := hG_toFun (V.symm (y : D.Space)) hy
        (by simpa only [V.apply_symm_apply] using y.property)
      have hyeq : (⟨V (V.symm (y : D.Space)),
          by simpa only [V.apply_symm_apply] using y.property⟩ :
          (qft₀.energyMomentumOp 0).domain) = y := Subtype.ext (V.apply_symm_apply _)
      rw [hyeq] at hact
      rw [hact, V.norm_map]
    · have hy : V.symm (y : D.Space) ∈ (qft.energyMomentumOp 0).domain :=
        (hG_dom (V.symm (y : D.Space))).mp (by simpa only [V.apply_symm_apply] using y.property)
      have hz : V.symm (z : D.Space) ∈ (qft.energyMomentumOp 0).domain :=
        (hG_dom (V.symm (z : D.Space))).mp (by simpa only [V.apply_symm_apply] using z.property)
      have hoff : BorelPVM.offDiagIntegralB (pushBorelPVM V qft.spectralMeasureH.pvm)
          (fun r : ℝ => (r : ℂ)) (y : D.Space) (z : D.Space) =
          BorelPVM.offDiagIntegralB qft.spectralMeasureH.pvm (fun r : ℝ => (r : ℂ))
            (V.symm (y : D.Space)) (V.symm (z : D.Space)) := by
        simp only [BorelPVM.offDiagIntegralB, scalarPVMMeasureB_pushBorelPVM, map_add, map_sub,
          map_smul]
      rw [hoff, ← htie ⟨V.symm (y : D.Space), hy⟩ ⟨V.symm (z : D.Space), hz⟩]
      have hact := hG_toFun (V.symm (y : D.Space)) hy
        (by simpa only [V.apply_symm_apply] using y.property)
      have hyeq : (⟨V (V.symm (y : D.Space)),
          by simpa only [V.apply_symm_apply] using y.property⟩ :
          (qft₀.energyMomentumOp 0).domain) = y := Subtype.ext (V.apply_symm_apply _)
      rw [hyeq] at hact
      rw [hact]
      simpa only [V.apply_symm_apply] using
        V.inner_map_map ((qft.energyMomentumOp 0).toFun ⟨V.symm (y : D.Space), hy⟩)
          (V.symm (z : D.Space))
  have hnt : Nontrivial D.Space := ⟨⟨qft₀.vacuum, 0, fun h0 => by
    have hn := qft₀.vacuum_norm
    rw [h0, norm_zero] at hn
    norm_num at hn⟩⟩
  have hpvm_eq : pushBorelPVM V qft.spectralMeasureH.pvm = qft₀.spectralMeasureH.pvm :=
    congrArg SpectralMeasureB.pvm (spectralMeasureB_subsingleton
      ⟨pushBorelPVM V qft.spectralMeasureH.pvm, hrep_push⟩ qft₀.spectralMeasureH)
  have hgap₀ : qft₀.spectralMeasureH.pvm.proj (Ioo 0 Δ) measurableSet_Ioo =
      OrthogonalProjection.zero := by
    rw [← hpvm_eq]
    change pushProj V (qft.spectralMeasureH.pvm.proj (Ioo 0 Δ) measurableSet_Ioo) =
      OrthogonalProjection.zero
    rw [hgap.2.1 (Ioo 0 Δ) measurableSet_Ioo Subset.rfl]
    apply OrthogonalProjection.ext
    ext x
    simp [pushProj, OrthogonalProjection.zero]
  let J := (GNS.WightmanData.exists_joint_cone hS).choose
  have hJ : ∀ (S : Set (Fin 4 → ℝ)) (hSm : MeasurableSet S), S ⊆ forwardLightConeᶜ →
      J.pvm.proj S hSm = OrthogonalProjection.zero :=
    (GNS.WightmanData.exists_joint_cone hS).choose_spec
  obtain ⟨hc_g, hg_s⟩ := Bridge.support_lift FreeSchwinger.bumpTest_hasCompactSupport
    fun _ hx => FreeSchwinger.time_pos_of_mem_tsupport hx
  let g : GNS.NTest 1 := Bridge.lift FreeSchwinger.bumpTest
  let β : Fin 1 → Unit := fun _ => ()
  let χ : D.Space := Gap.Vectors.smeared D β g
  have hχ_base : ⟪Gap.Vectors.base D, χ⟫_ℂ = 0 := by
    rw [Gap.Vectors.inner_smeared β hc_g hg_s]
    have h1 : (∫ y, g y * ⟪Gap.Vectors.base D, Gap.Vectors.ev D β (Gap.euclid y)⟫_ℂ) =
        Bridge.cS OSSchwartz.scalarType masslessHierarchy.toFamily 1 β
          (Bridge.ZeroDiagonalSchwartz.ofClassical (d := 3) g) := by
      rw [F.integral_ordered hC β hc_g hg_s]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ tsupport g
      · exact congrArg (g y * ·)
          (Gap.Vectors.inner_base hS (F.data_continuation hC) β (Gap.euclid_mem (hg_s hy)))
      · change g y * _ = g y * _
        simp only [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    rw [h1]
    have hv := Bridge.TubeFamily.ordered_vanishes hg_s
    have e1 := Bridge.family_eq_wordWick_mul_cS OSSchwartz.scalarType masslessHierarchy.toFamily β
      FreeSchwinger.bumpTest (Bridge.ZeroDiagonalSchwartz.ofClassical (d := 3) g)
      fun x => by
        rw [Bridge.ZeroDiagonalSchwartz.coe_ofClassical_of_vanishes _ hv]
        exact Bridge.lift_toPoints FreeSchwinger.bumpTest x
    have hw : ∏ _i : Fin 1, OSSchwartz.scalarType.wick () = 1 :=
      Finset.prod_eq_one fun _ _ => ite_eq_left rfl
    rw [hw, one_mul] at e1
    rw [← e1]
    change (masslessHierarchy 1 FreeSchwinger.bumpTest : ℂ) = 0
    rw [masslessHierarchy_one, Complex.ofReal_zero]
  have hμ_neg : J.pvm.scalarMeasure χ {p : Fin 4 → ℝ | p 0 < 0} = 0 :=
    Gap.Vectors.measure_neg_energy hJ χ
  have hμ_gap : J.pvm.scalarMeasure χ {p : Fin 4 → ℝ | p 0 ∈ Ioo 0 Δ} = 0 := by
    have hm : MeasurableSet ((fun p : Fin 4 → ℝ => p 0) ⁻¹' Ioo 0 Δ) :=
      measurable_pi_apply 0 measurableSet_Ioo
    change J.pvm.scalarMeasure χ ((fun p : Fin 4 → ℝ => p 0) ⁻¹' Ioo 0 Δ) = 0
    rw [BorelPVM4.scalarMeasure_apply J.pvm χ _ hm]
    have hp : J.pvm.proj ((fun p : Fin 4 → ℝ => p 0) ⁻¹' Ioo 0 Δ) hm =
        OrthogonalProjection.zero := hgap₀
    rw [hp]
    simp [OrthogonalProjection.zero]
  have hμ_zero : J.pvm.scalarMeasure χ {p : Fin 4 → ℝ | p 0 = 0} = 0 := by
    have hm0 : MeasurableSet ({p : Fin 4 → ℝ | p 0 = 0}) :=
      (isClosed_eq (continuous_apply 0) continuous_const).measurableSet
    let P₀ := J.pvm.proj {p : Fin 4 → ℝ | p 0 = 0} hm0
    let w : D.Space := P₀.toClm χ
    have hw_supp : J.pvm.scalarMeasure w ({(0 : Fin 4 → ℝ)}ᶜ) = 0 := by
      have hsub : ({(0 : Fin 4 → ℝ)}ᶜ : Set (Fin 4 → ℝ)) ⊆
          {p : Fin 4 → ℝ | p 0 ≠ 0} ∪ forwardLightConeᶜ := by
        intro p hp
        by_cases h0 : p 0 = 0
        · right
          intro hfc
          refine hp ?_
          have hsp := (Gap.mem_closedCone.mp hfc)
          rw [h0] at hsp
          have hsp0 : Gap.sp p = 0 := le_antisymm hsp (Gap.sp_nonneg p)
          have hsq := Gap.sp_sq p
          rw [hsp0] at hsq
          have hs1 := sq_nonneg (p 1)
          have hs2 := sq_nonneg (p 2)
          have hs3 := sq_nonneg (p 3)
          funext μ
          fin_cases μ
          · exact h0
          · change p 1 = 0
            exact pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith)
          · change p 2 = 0
            exact pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith)
          · change p 3 = 0
            exact pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith)
        · left
          exact h0
      refine measure_mono_null hsub (measure_union_null ?_ ?_)
      · have hmne : MeasurableSet ({p : Fin 4 → ℝ | p 0 ≠ 0}) := hm0.compl
        rw [BorelPVM4.scalarMeasure_apply J.pvm w _ hmne]
        have hinter : J.pvm.proj ({p : Fin 4 → ℝ | p 0 ≠ 0} ∩ {p : Fin 4 → ℝ | p 0 = 0})
            (hmne.inter hm0) = OrthogonalProjection.zero := by
          have hempty : ({p : Fin 4 → ℝ | p 0 ≠ 0} ∩ {p : Fin 4 → ℝ | p 0 = 0}) = ∅ := by
            ext p; simp
          rw [J.pvm.proj_congr hempty (hmne.inter hm0) MeasurableSet.empty, J.pvm.proj_empty]
        have hcomp := J.pvm.proj_inter _ _ hmne hm0
        rw [hinter] at hcomp
        have hact : (J.pvm.proj _ hmne).toClm w = 0 := by
          have h1 := congrArg (fun T : D.Space →L[ℂ] D.Space => T χ) hcomp.symm
          simpa [w, P₀, OrthogonalProjection.zero] using h1
        rw [hact, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
      · rw [BorelPVM4.scalarMeasure_apply J.pvm w _ Gap.isClosed_closedCone.measurableSet.compl,
          hJ _ _ Subset.rfl]
        simp [OrthogonalProjection.zero]
    have hw_inv : ∀ a : GNS.Pt, D.rep (GNS.shift a) w = w := fun a => by
      have htr := CommutingGroups.inner_translate J a w
      rw [GNS.WightmanData.translate_group] at htr
      have hint : ∫ p, Complex.exp (Complex.I * ∑ μ, (a μ : ℂ) * (p μ : ℂ))
          ∂(J.pvm.scalarMeasure w) = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        have hae : (fun p : Fin 4 → ℝ =>
            Complex.exp (Complex.I * ∑ μ, (a μ : ℂ) * (p μ : ℂ))) =ᵐ[J.pvm.scalarMeasure w]
            fun _ => (1 : ℂ) := by
          filter_upwards [compl_mem_ae_iff.mpr hw_supp] with p hp
          have hp0 : p = 0 := by simpa using hp
          subst hp0
          simp
        rw [integral_congr_ae hae, integral_const, Complex.real_smul, mul_one, measureReal_def,
          BorelPVM4.scalarMeasure_apply J.pvm w Set.univ MeasurableSet.univ, J.pvm.proj_univ]
        simp [OrthogonalProjection.id]
      rw [hint] at htr
      have hnorm_tr : ‖D.rep (GNS.shift a) w‖ = ‖w‖ := by
        have hi := GNS.PosForm.inner_extend (D.actB_isometric (GNS.shift a)) w w
        rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hi
        have hsq : ‖D.rep (GNS.shift a) w‖ ^ 2 = ‖w‖ ^ 2 := by exact_mod_cast hi
        exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq
      have hsub_norm : ‖D.rep (GNS.shift a) w - w‖ ^ 2 = 0 := by
        have h1 := norm_sub_sq (𝕜 := ℂ) (D.rep (GNS.shift a) w) w
        have hre : RCLike.re ⟪D.rep (GNS.shift a) w, w⟫_ℂ = ‖w‖ ^ 2 := by
          rw [← inner_conj_symm, htr, RCLike.re_to_complex, Complex.conj_ofReal, Complex.ofReal_re]
        rw [hnorm_tr, hre] at h1
        linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hsub_norm))
    obtain ⟨c, hc⟩ := uniqueVacuum_of_spatialCluster hA F w hw_inv
    obtain ⟨c₀, hc₀⟩ := Gap.Vectors.base_eq (D := D)
    have hbn : ‖Gap.Vectors.base D‖ = 1 := Gap.Vectors.norm_base hS (F.data_continuation hC)
    have hc₀_ne : c₀ ≠ 0 := fun h0 => by
      rw [hc₀, h0, zero_smul, norm_zero] at hbn
      exact zero_ne_one hbn
    have hw_base : w = (c * c₀⁻¹) • Gap.Vectors.base D := by
      rw [hc, hc₀, smul_smul, inv_mul_cancel_right₀ hc₀_ne]
    have hP₀_base : P₀.toClm (Gap.Vectors.base D) = Gap.Vectors.base D := by
      have he0 : J.pvm.scalarMeasure (Gap.Vectors.base D) {p | p 0 ≠ 0} = 0 :=
        Gap.energy_null_of_invariant hJ fun _ => Gap.Vectors.base_invariant hS _
      exact Gap.proj_eq_self_of_null J.pvm hm0 he0
    have hw_zero : w = 0 := by
      have hinner0 : ⟪Gap.Vectors.base D, w⟫_ℂ = 0 := by
        rw [show w = P₀.toClm χ from rfl, ← P₀.self_adjoint, hP₀_base, hχ_base]
      rw [hw_base, inner_smul_right, inner_self_eq_norm_sq_to_K, hbn] at hinner0
      have hcc : c * c₀⁻¹ = 0 := by simpa using hinner0
      rw [hw_base, hcc, zero_smul]
    rw [BorelPVM4.scalarMeasure_apply J.pvm χ _ hm0]
    change ENNReal.ofReal (‖w‖ ^ 2) = 0
    rw [hw_zero, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
  have hμ_low : J.pvm.scalarMeasure χ {p : Fin 4 → ℝ | p 0 < Δ} = 0 := by
    have hsub : {p : Fin 4 → ℝ | p 0 < Δ} ⊆
        {p : Fin 4 → ℝ | p 0 < 0} ∪ ({p : Fin 4 → ℝ | p 0 = 0} ∪
          {p : Fin 4 → ℝ | p 0 ∈ Ioo 0 Δ}) := by
      intro p hp
      rcases lt_trichotomy (p 0) 0 with hlt | heq | hgt
      · exact Or.inl hlt
      · exact Or.inr (Or.inl heq)
      · exact Or.inr (Or.inr ⟨hgt, hp⟩)
    exact measure_mono_null hsub (measure_union_null hμ_neg (measure_union_null hμ_zero hμ_gap))
  have hupper : ∀ (t : ℝ) (ht : 0 < t),
      (⟪χ, Gap.damp J.pvm ht.le χ⟫_ℂ).re ≤ Real.exp (-(Δ * t)) * ‖χ‖ ^ 2 := by
    intro t ht
    rw [Gap.inner_damp_self J.pvm ht.le χ, Complex.ofReal_re]
    have hfin : IsFiniteMeasure (J.pvm.scalarMeasure χ) := by
      constructor
      rw [BorelPVM4.scalarMeasure_apply J.pvm χ Set.univ MeasurableSet.univ, J.pvm.proj_univ]
      exact ENNReal.ofReal_lt_top
    have hae : ∀ᵐ p ∂(J.pvm.scalarMeasure χ),
        Real.exp (-(t * max (p 0) 0)) ≤ Real.exp (-(Δ * t)) := by
      filter_upwards [compl_mem_ae_iff.mpr hμ_low] with p hp
      have hpΔ : Δ ≤ p 0 := not_lt.mp hp
      refine Real.exp_le_exp.mpr ?_
      have hmax : Δ ≤ max (p 0) 0 := hpΔ.trans (le_max_left _ _)
      nlinarith
    have hint : Integrable (fun p : Fin 4 → ℝ => Real.exp (-(t * max (p 0) 0)))
        (J.pvm.scalarMeasure χ) := by
      refine Integrable.of_bound
        (Continuous.aestronglyMeasurable (by fun_prop)) 1
        (Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by nlinarith [le_max_right (p 0) 0])
    refine (integral_mono_ae hint (integrable_const _) hae).trans ?_
    rw [integral_const, smul_eq_mul, measureReal_def,
      BorelPVM4.scalarMeasure_apply J.pvm χ Set.univ MeasurableSet.univ, J.pvm.proj_univ]
    simp only [OrthogonalProjection.id, ContinuousLinearMap.id_apply,
      ENNReal.toReal_ofReal (sq_nonneg ‖χ‖)]
    exact le_of_eq (mul_comm _ _)
  have hlower : ∀ (t : ℝ) (ht : 1 ≤ t),
      (64 * Real.pi ^ 2 * t ^ 2)⁻¹ * (∫ x, FreeSchwinger.bumpTest x) ^ 2 ≤
        (⟪χ, Gap.damp J.pvm (by linarith : 0 ≤ t) χ⟫_ℂ).re := by
    intro t ht
    have ht0 : 0 < t := by linarith
    obtain ⟨h, hh⟩ := OSSchwartz.exists_reflectedProduct FreeSchwinger.bumpTest
      (OSSchwartz.blockTranslate (OSSchwartz.timeSpacetime t) FreeSchwinger.bumpTest)
    have hlow := masslessHierarchy_bump_lower_bound ht hh
    have hdamp_eq : ⟪χ, Gap.damp J.pvm ht0.le χ⟫_ℂ = (masslessHierarchy (1 + 1) h : ℂ) := by
      rw [Gap.Vectors.inner_damp_smeared hS (F.data_continuation hC) hJ β hc_g hg_s ht0]
      obtain ⟨hl_c, hl_s⟩ := Bridge.TubeFamily.support_later ht0.le hc_g hg_s
      have hpair := F.pair_integral hC β β hc_g hl_c hg_s hl_s
      have hint_eq : (∫ x : Fin 1 → Gap.Pt, ∫ y : Fin 1 → Gap.Pt, conj (g x) * g y *
            F.kernel (1 + 1) (Fin.append (GNS.revWord β) β)
              (Fin.append (Gap.euclid (Gap.reflectRev x)) (Gap.euclid (Gap.delay t y)))) =
          Bridge.cS OSSchwartz.scalarType masslessHierarchy.toFamily (1 + 1) (Fin.append β β)
            (Bridge.ZeroDiagonalSchwartz.ofClassical
              (SchwartzNPoint.osConjTensorProduct (d := 3) g
                (Bridge.TubeFamily.later t g))) := by
        rw [hpair]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        exact Bridge.TubeFamily.integral_later t g
          (fun y => F.kernel (1 + 1) (Fin.append (GNS.revWord β) β)
            (Fin.append (Gap.euclid (Gap.reflectRev x)) (Gap.euclid y))) (conj (g x))
      rw [hint_eq]
      have hvv := bridge_osConjTensor_vanishes g (Bridge.TubeFamily.later t g) hg_s hl_s
      have e2 := Bridge.family_eq_wordWick_mul_cS OSSchwartz.scalarType masslessHierarchy.toFamily
        (Fin.append β β) h
        (Bridge.ZeroDiagonalSchwartz.ofClassical
          (SchwartzNPoint.osConjTensorProduct (d := 3) g
            (Bridge.TubeFamily.later t g))) fun x => by
        rw [Bridge.ZeroDiagonalSchwartz.coe_ofClassical_of_vanishes _ hvv, hh x,
          OSSchwartz.blockTranslate_apply]
        change SchwartzNPoint.osConj (d := 3) g
            (splitFirst 1 1 (Bridge.toPoints x)) *
            Bridge.TubeFamily.later t g (splitLast 1 1 (Bridge.toPoints x)) = _
        rw [Bridge.osConj_split, Bridge.TubeFamily.later_apply]
        have hlast : (fun i : Fin 1 =>
            splitLast 1 1 (Bridge.toPoints x) i - Bridge.timeShift 3 t) =
            Bridge.toPoints (OSSchwartz.lastPoints x -
              OSSchwartz.blockDisp 1 (OSSchwartz.timeSpacetime t)) := by
          funext i μ
          have h1 := congrFun (congrFun (Bridge.toPoints_lastPoints (j := 1) (k := 1) x) i) μ
          have h2 : Bridge.timeShift 3 t μ =
              WithLp.equiv 2 (Fin 4 → ℝ) (OSSchwartz.timeSpacetime t) μ := by
            rw [OSSchwartz.timeSpacetime_coord]
            by_cases hμ : μ = 0 <;> simp [Bridge.timeShift, hμ]
          change splitLast 1 1 (Bridge.toPoints x) i μ - Bridge.timeShift 3 t μ = _
          rw [← h1, h2]
          change WithLp.equiv 2 (Fin 4 → ℝ) (OSSchwartz.point (OSSchwartz.lastPoints x) i) μ -
              WithLp.equiv 2 (Fin 4 → ℝ) (OSSchwartz.timeSpacetime t) μ =
            WithLp.equiv 2 (Fin 4 → ℝ) (OSSchwartz.point (OSSchwartz.lastPoints x -
              OSSchwartz.blockDisp 1 (OSSchwartz.timeSpacetime t)) i) μ
          rw [OSSchwartz.point_coord, OSSchwartz.point_coord]
          change WithLp.equiv 2 (Fin (4 * 1) → ℝ) (OSSchwartz.lastPoints x) _ -
              WithLp.equiv 2 (Fin 4 → ℝ) (OSSchwartz.timeSpacetime t) μ =
            WithLp.equiv 2 (Fin (4 * 1) → ℝ) (OSSchwartz.lastPoints x) _ -
              WithLp.equiv 2 (Fin (4 * 1) → ℝ)
                (OSSchwartz.blockDisp 1 (OSSchwartz.timeSpacetime t)) _
          congr 1
          rw [OSSchwartz.blockDisp_coord]
          exact congrArg (WithLp.equiv 2 (Fin 4 → ℝ) (OSSchwartz.timeSpacetime t))
            (Fin.ext (by change μ.val = (4 * i.val + μ.val) % 4; omega))
        rw [hlast, Bridge.lift_toPoints, Bridge.lift_toPoints, Complex.conj_ofReal,
          Complex.ofReal_mul]
      have hw : ∏ i : Fin (1 + 1), OSSchwartz.scalarType.wick (Fin.append β β i) = 1 :=
        Finset.prod_eq_one fun _ _ => ite_eq_left rfl
      rw [hw, one_mul] at e2
      exact e2.symm
    rw [hdamp_eq, Complex.ofReal_re]
    exact hlow
  have hIpos := bumpTest_integral_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos : 0 < (64 * Real.pi ^ 2)⁻¹ * (∫ x, FreeSchwinger.bumpTest x) ^ 2 := by positivity
  have hlim : Tendsto (fun t : ℝ => ‖χ‖ ^ 2 * (t ^ 2 * Real.exp (-(Δ * t)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => u ^ 2 * Real.exp (-u)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have h2 : Tendsto (fun t : ℝ => (Δ * t) ^ 2 * Real.exp (-(Δ * t))) atTop (𝓝 0) :=
      h1.comp (tendsto_id.const_mul_atTop hΔ)
    have h3 : (fun t : ℝ => ‖χ‖ ^ 2 * (t ^ 2 * Real.exp (-(Δ * t)))) =
        fun t => (‖χ‖ ^ 2 / Δ ^ 2) * ((Δ * t) ^ 2 * Real.exp (-(Δ * t))) := funext fun t => by
      have hΔne : Δ ≠ 0 := hΔ.ne'
      field_simp
    rw [h3]
    simpa only [mul_zero] using h2.const_mul (‖χ‖ ^ 2 / Δ ^ 2)
  have hle : ∀ᶠ t : ℝ in atTop,
      (64 * Real.pi ^ 2)⁻¹ * (∫ x, FreeSchwinger.bumpTest x) ^ 2 ≤
        ‖χ‖ ^ 2 * (t ^ 2 * Real.exp (-(Δ * t))) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hbound := (hlower t ht).trans (hupper t (by linarith))
    have ht2 : 0 < t ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbound ht2.le
    have hlhs : t ^ 2 * ((64 * Real.pi ^ 2 * t ^ 2)⁻¹ *
        (∫ x, FreeSchwinger.bumpTest x) ^ 2) =
        (64 * Real.pi ^ 2)⁻¹ * (∫ x, FreeSchwinger.bumpTest x) ^ 2 := by
      have htne : t ≠ 0 := by linarith
      have hpine : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
    rw [hlhs] at hmul
    linarith
  have hcontra : (64 * Real.pi ^ 2)⁻¹ * (∫ x, FreeSchwinger.bumpTest x) ^ 2 ≤ 0 :=
    ge_of_tendsto hlim hle
  linarith

end MasslessFreeScalarWitness

section NonClusteringControl

def evenMixtureHierarchy : OSSchwartz.Hierarchy :=
  fun n => if Even n then OSSchwartz.integral n else 0

theorem evenMixtureHierarchy_apply_even {n : ℕ} (hn : Even n) (f : OSSchwartz.Test n) :
    evenMixtureHierarchy n f = OSSchwartz.integral n f := by
  have h : evenMixtureHierarchy n = OSSchwartz.integral n := ite_eq_left hn
  rw [h]

theorem evenMixtureHierarchy_apply_odd {n : ℕ} (hn : ¬ Even n) (f : OSSchwartz.Test n) :
    evenMixtureHierarchy n f = 0 := by
  have h : evenMixtureHierarchy n = 0 := ite_eq_right hn
  rw [h]
  rfl

theorem evenMixture_reflection_positive (N : ℕ) (f : (n : ℕ) → OSSchwartz.Test n)
    (h : (j k : ℕ) → OSSchwartz.Test (j + k))
    (hh : ∀ j k, OSSchwartz.IsReflectedProduct (f j) (f k) (h j k)) :
    0 ≤ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, evenMixtureHierarchy (j + k) (h j k) := by
  have hprod : ∀ j k, OSSchwartz.integral (j + k) (h j k) =
      OSSchwartz.integral j (f j) * OSSchwartz.integral k (f k) := fun j k => by
    rw [OSSchwartz.integral_apply, OSSchwartz.integral_apply, OSSchwartz.integral_apply]
    let F : OSSchwartz.Configuration j × OSSchwartz.Configuration k → ℝ :=
      fun p => f j p.1 * f k p.2
    have hFm : Measurable F :=
      ((f j).continuous.measurable.comp measurable_fst).mul
        ((f k).continuous.measurable.comp measurable_snd)
    have hmp := FreeSchwinger.measurePreserving_splitMap (j := j) (k := k) 0
    have h1 := integral_map (μ := (volume : Measure (OSSchwartz.Configuration (j + k))))
      hmp.measurable.aemeasurable (f := F) hFm.aestronglyMeasurable
    rw [hmp.map_eq] at h1
    have hpt : ∀ z, h j k z = F (FreeSchwinger.splitMap 0 z) := fun z => by
      rw [hh j k z]
      simp [F, FreeSchwinger.splitMap, OSSchwartz.blockDisp_zero]
    rw [integral_congr_ae (Eventually.of_forall hpt), ← h1]
    exact integral_prod_mul (f j) (f k)
  have hterm : ∀ j k, evenMixtureHierarchy (j + k) (h j k) =
      ((1 / 2 : ℝ) * (OSSchwartz.integral j (f j) * OSSchwartz.integral k (f k)) +
        (1 / 2 : ℝ) * (((-1 : ℝ) ^ j * OSSchwartz.integral j (f j)) *
          ((-1 : ℝ) ^ k * OSSchwartz.integral k (f k)))) := fun j k => by
    by_cases he : Even (j + k)
    · rw [evenMixtureHierarchy_apply_even he, hprod j k]
      have hpow : (-1 : ℝ) ^ j * (-1 : ℝ) ^ k = 1 := by
        rw [← pow_add]
        exact he.neg_one_pow
      linear_combination -(1 / 2 * OSSchwartz.integral j (f j) * OSSchwartz.integral k (f k)) *
        hpow
    · rw [evenMixtureHierarchy_apply_odd he]
      have hodd : Odd (j + k) := Nat.not_even_iff_odd.mp he
      have hpow : (-1 : ℝ) ^ j * (-1 : ℝ) ^ k = -1 := by
        rw [← pow_add]
        exact hodd.neg_one_pow
      linear_combination -(1 / 2 * OSSchwartz.integral j (f j) * OSSchwartz.integral k (f k)) *
        hpow
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  exact add_nonneg (mul_nonneg (by positivity) (mul_self_nonneg _))
    (mul_nonneg (by positivity) (mul_self_nonneg _))

theorem evenMixture_fails_cluster :
    OSSchwartz.Normalized evenMixtureHierarchy ∧
      OSSchwartz.HasConnectedTwoPoint evenMixtureHierarchy ∧
      ¬ OSSchwartz.OSAxioms evenMixtureHierarchy := by
  have hIpos : 0 < OSSchwartz.integral 1 FreeSchwinger.bumpTest := by
    rw [OSSchwartz.integral_apply]
    refine FreeSchwinger.bumpTest.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      FreeSchwinger.bumpTest_hasCompactSupport FreeSchwinger.bumpTest_nonneg
      (x := FreeSchwinger.bumpCenter) ?_
    have h : FreeSchwinger.bumpTest FreeSchwinger.bumpCenter = 1 :=
      FreeSchwinger.bump.one_of_mem_closedBall
        (Metric.mem_closedBall_self FreeSchwinger.bump.rIn_pos.le)
    rw [h]
    exact one_ne_zero
  have hprod_t : ∀ (d : OSSchwartz.Spacetime) (u : OSSchwartz.Test (1 + 1)),
      OSSchwartz.IsReflectedProduct FreeSchwinger.bumpTest
        (OSSchwartz.blockTranslate d FreeSchwinger.bumpTest) u →
      evenMixtureHierarchy (1 + 1) u =
        OSSchwartz.integral 1 FreeSchwinger.bumpTest *
          OSSchwartz.integral 1 FreeSchwinger.bumpTest := fun d u hu => by
    rw [evenMixtureHierarchy_apply_even (by decide), OSSchwartz.integral_apply,
      OSSchwartz.integral_apply]
    let F : OSSchwartz.Configuration 1 × OSSchwartz.Configuration 1 → ℝ :=
      fun p => FreeSchwinger.bumpTest p.1 * FreeSchwinger.bumpTest p.2
    have hFm : Measurable F :=
      (FreeSchwinger.bumpTest.continuous.measurable.comp measurable_fst).mul
        (FreeSchwinger.bumpTest.continuous.measurable.comp measurable_snd)
    have hmp := FreeSchwinger.measurePreserving_splitMap (j := 1) (k := 1) d
    have h1 := integral_map (μ := (volume : Measure (OSSchwartz.Configuration (1 + 1))))
      hmp.measurable.aemeasurable (f := F) hFm.aestronglyMeasurable
    rw [hmp.map_eq] at h1
    have hpt : ∀ z, u z = F (FreeSchwinger.splitMap d z) := fun z => by
      rw [hu z, OSSchwartz.blockTranslate_apply]
      rfl
    rw [integral_congr_ae (Eventually.of_forall hpt), ← h1]
    exact integral_prod_mul FreeSchwinger.bumpTest FreeSchwinger.bumpTest
  refine ⟨fun f => by
      rw [evenMixtureHierarchy_apply_even Even.zero]
      exact SchwingerHierarchyControls.integral_zero_points f,
    ?_, fun hOS => ?_⟩
  · obtain ⟨u, hu⟩ := OSSchwartz.exists_reflectedProduct
      FreeSchwinger.bumpTest FreeSchwinger.bumpTest
    refine ⟨FreeSchwinger.bumpTest, u, FreeSchwinger.bumpTest_hasCompactSupport,
      fun _ hx => FreeSchwinger.time_pos_of_mem_tsupport hx, hu, ?_⟩
    rw [evenMixtureHierarchy_apply_odd (n := 1) (by decide),
      hprod_t 0 u (by rw [OSSchwartz.blockTranslate_zero]; exact hu), zero_mul]
    exact (mul_pos hIpos hIpos).ne'
  · let a : OSSchwartz.Spacetime := EuclideanSpace.single 1 1
    have ha0 : OSSchwartz.time a = 0 := by simp [OSSchwartz.time, a]
    have ha : a ≠ 0 := fun h => by
      have h1 := congrFun (congrArg (WithLp.equiv 2 (Fin 4 → ℝ)) h) 1
      simp [a] at h1
    let h : ℝ → OSSchwartz.Test (1 + 1) := fun t =>
      (OSSchwartz.exists_reflectedProduct FreeSchwinger.bumpTest
        (OSSchwartz.blockTranslate (t • a) FreeSchwinger.bumpTest)).choose
    have hh : ∀ t, OSSchwartz.IsReflectedProduct FreeSchwinger.bumpTest
        (OSSchwartz.blockTranslate (t • a) FreeSchwinger.bumpTest) (h t) := fun t =>
      (OSSchwartz.exists_reflectedProduct FreeSchwinger.bumpTest
        (OSSchwartz.blockTranslate (t • a) FreeSchwinger.bumpTest)).choose_spec
    have hcl := hOS.cluster 1 1 FreeSchwinger.bumpTest FreeSchwinger.bumpTest a h
      FreeSchwinger.bumpTest_positiveTimeOrdered FreeSchwinger.bumpTest_positiveTimeOrdered
      ha0 ha hh
    have hconst : (fun t => evenMixtureHierarchy (1 + 1) (h t)) =
        fun _ => OSSchwartz.integral 1 FreeSchwinger.bumpTest *
          OSSchwartz.integral 1 FreeSchwinger.bumpTest :=
      funext fun t => hprod_t (t • a) (h t) (hh t)
    rw [hconst, evenMixtureHierarchy_apply_odd (n := 1) (by decide), zero_mul] at hcl
    exact (mul_pos hIpos hIpos).ne' (tendsto_nhds_unique tendsto_const_nhds hcl)

end NonClusteringControl

assert_pure_kernel fermiPhase
assert_pure_kernel gradedLocalitySign
assert_pure_kernel fermiParitySign
assert_pure_kernel GradedWightmanTheory.toWightman
assert_pure_kernel GradedWightmanTheory.toWightman_fieldWord
assert_pure_kernel GradedWightmanTheory.toWightman_vacuumDomain
assert_pure_kernel toGradedTheory
assert_pure_kernel toGradedTheory_fieldWord
assert_pure_kernel toGradedTheory_vacuumDomain
assert_pure_kernel GradedHermitianCyclicFields.pctMatrix
assert_pure_kernel GradedHermitianCyclicFields.complexBoost_grading
assert_pure_kernel GradedHermitianCyclicFields.toBosonic
assert_pure_kernel toGradedFields
assert_pure_kernel AntiunitaryOperator.preserves_norm
assert_pure_kernel AntiunitaryOperator.continuous
assert_pure_kernel toAntiunitary
assert_pure_kernel IsGradedPCTOperator.toFun_eq
assert_pure_kernel bosonic_poincareRep_neg_one_eq_id
assert_pure_kernel bosonic_gradedPCT_of_pct
assert_pure_kernel pct_of_bosonic_gradedPCT
assert_pure_kernel scalarVectorGradedTheory
assert_pure_kernel scalarVectorGradedTheoryUnit
assert_pure_kernel scalarVectorGradedFields
assert_pure_kernel scalarVectorGradedFieldsUnit
assert_pure_kernel scalarVectorGradedTheory_nontrivial
assert_pure_kernel scalarVectorGradedFields_nontrivial
assert_pure_kernel scalarVectorGraded_isGradedPCTOperator
assert_pure_kernel scalarVectorGraded_pct_nontrivial
assert_pure_kernel diracSpinRep
assert_pure_kernel diracStarIndex
assert_pure_kernel diracComplexBoost
assert_pure_kernel diracPctMatrix
assert_pure_kernel diracSpinRep_one
assert_pure_kernel diracSpinRep_mul
assert_pure_kernel diracSpinRep_neg_one
assert_pure_kernel diracSpinRep_star_compat
assert_pure_kernel diracComplexBoost_differentiable
assert_pure_kernel diracComplexBoost_ofReal
assert_pure_kernel diracPctMatrix_eq
assert_pure_kernel diracPctMatrix_double_apply_eq_neg_one
assert_pure_kernel fermionTwoModeTheta
assert_pure_kernel fermionTwoModeParity
assert_pure_kernel fermionTwoModeTheta_square
assert_pure_kernel fermionTwoModeAntiunitary
assert_pure_kernel fermionTwoModeAntiunitary_not_involution
assert_pure_kernel fermionTwoModePsi
assert_pure_kernel fermionTwoModePsiStar
assert_pure_kernel fermionTwoMode_car_and_pct
assert_pure_kernel fermion_involutive_pct_impossible
assert_pure_kernel isMasslessReconstruction_of_gapped
assert_pure_kernel IsMasslessReconstruction.hasMasslessReconstructedFamily
assert_pure_kernel HasMasslessReconstructedFamily.toTheory
assert_pure_kernel IsMasslessReconstruction.expectation_unique
assert_pure_kernel freeMassiveTubeFamily
assert_pure_kernel freeMassiveReconstructedTheory
assert_pure_kernel freeMassiveReconstructed_isMassless
assert_pure_kernel freeMassiveReconstructed_nontrivial
assert_pure_kernel freeMassive_isMasslessReconstruction
assert_pure_kernel masslessGreen
assert_pure_kernel masslessGreen_eq_green_zero
assert_pure_kernel green_zero_le_of_gt_one
assert_pure_kernel green_zero_le_green_one_of_le_one
assert_pure_kernel masslessGrowthConstant
assert_pure_kernel masslessGrowthConstant_lt_top
assert_pure_kernel lintegral_propagator_zero_tail_le
assert_pure_kernel lmarginal_weighted_zero_le
assert_pure_kernel lintegral_density_zero_mul_le
assert_pure_kernel hasTemperateGrowth_masslessSchwingerMeasure
assert_pure_kernel masslessHierarchy
assert_pure_kernel masslessHierarchy_apply
assert_pure_kernel masslessHierarchy_normalized
assert_pure_kernel masslessHierarchy_growth
assert_pure_kernel masslessHierarchy_translate
assert_pure_kernel masslessHierarchy_rotate
assert_pure_kernel masslessHierarchy_reflect
assert_pure_kernel masslessHierarchy_permute
assert_pure_kernel evenMixtureHierarchy
assert_pure_kernel evenMixture_reflection_positive
assert_pure_kernel evenMixture_fails_cluster

assert_statement_coupled bosonic_gradedPCT_of_pct
  [WightmanTheory, HermitianCyclicFields, CPTOperator, IsPCTOperator]
assert_statement_coupled pct_of_bosonic_gradedPCT
  [WightmanTheory, HermitianCyclicFields, CPTOperator, IsPCTOperator]
assert_statement_coupled scalarVectorGraded_isGradedPCTOperator
  [FreeScalarCPT.operator, IsGradedPCTOperator]
assert_statement_coupled fermion_involutive_pct_impossible
  [CPTOperator, SchwartzSpace4, totalReflect]
assert_statement_coupled isMasslessReconstruction_of_gapped
  [Bridge.IsReconstruction, WightmanTheory, OSSchwartz.TensorType]
assert_statement_coupled freeMassiveReconstructed_isMassless
  [OSSchwartz.scalarType, FreeSchwinger.hierarchy, IsMasslessReconstruction]
assert_statement_coupled freeMassive_isMasslessReconstruction
  [OSSchwartz.scalarType, FreeSchwinger.hierarchy, WightmanTheory]
assert_statement_coupled masslessGreen_eq_green_zero [MassiveGreen.green]
assert_statement_coupled masslessHierarchy_growth [OSSchwartz.schwartzSize]
assert_statement_coupled evenMixture_fails_cluster
  [OSSchwartz.OSAxioms, OSSchwartz.HasConnectedTwoPoint]

end PhysProof.FermionPCTAndMasslessOS
