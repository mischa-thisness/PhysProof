import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Physics.QFT.Axioms.CPTTheorem
import PhysProof.Physics.QFT.Axioms.PCTOperatorCriteria
import PhysProof.Physics.QFT.Axioms.SchwingerFamilyControls
import PhysProof.Physics.QFT.Axioms.SchwingerHierarchyControls
import PhysProof.Physics.QFT.FreeField.FreeSchwingerOSAxioms
import PhysProof.Physics.QFT.FreeField.PCTScalarVectorControl
import PhysProof.Physics.QFT.PCT.Examples
import PhysProof.Physics.QFT.Reconstruction.Theorem

/-! Fermion PCT and Massless OS Reconstruction — Finite normal graded-local PCT (entire boosts, Θ²=U(0,-1), free Majorana) and bosonic 4D OS reconstruction (spatial clustering, no gap, free scalar); no interacting 4D or fermionic OS. -/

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

private def IsHomog {ι : Type*} (isFermi : ι → Bool) (p : Bool) (v : PCT.Vec ι) : Prop :=
  ∀ i, isFermi i ≠ p → v i = 0

private theorem isHomog_zero {ι : Type*} (isFermi : ι → Bool) (p : Bool) :
    IsHomog isFermi p 0 := fun _ _ => rfl

private theorem isHomog_add {ι : Type*} {isFermi : ι → Bool} {p : Bool} {u v : PCT.Vec ι}
    (hu : IsHomog isFermi p u) (hv : IsHomog isFermi p v) : IsHomog isFermi p (u + v) :=
  fun i hi => by change u i + v i = 0; rw [hu i hi, hv i hi, add_zero]

private theorem isHomog_sub {ι : Type*} {isFermi : ι → Bool} {p : Bool} {u v : PCT.Vec ι}
    (hu : IsHomog isFermi p u) (hv : IsHomog isFermi p v) : IsHomog isFermi p (u - v) :=
  fun i hi => by change u i - v i = 0; rw [hu i hi, hv i hi, sub_zero]

private theorem isHomog_smul {ι : Type*} {isFermi : ι → Bool} {p : Bool} (c : ℂ) {v : PCT.Vec ι}
    (hv : IsHomog isFermi p v) : IsHomog isFermi p (c • v) :=
  fun i hi => by change c * v i = 0; rw [hv i hi, mul_zero]

private theorem isHomog_single {ι : Type*} [DecidableEq ι] (isFermi : ι → Bool) (i : ι) :
    IsHomog isFermi (isFermi i) (Pi.single i 1) := fun _ hj =>
  Pi.single_eq_of_ne (fun h => hj (congrArg isFermi h)) _

private def projGraded {ι : Type*} (isFermi : ι → Bool) (p : Bool) (v : PCT.Vec ι) :
    PCT.Vec ι := fun i => if isFermi i = p then v i else 0

private theorem isHomog_projGraded {ι : Type*} (isFermi : ι → Bool) (p : Bool) (v : PCT.Vec ι) :
    IsHomog isFermi p (projGraded isFermi p v) := fun i hi => by
  simp only [projGraded, ite_eq_right hi]

private theorem projGraded_add {ι : Type*} (isFermi : ι → Bool) (v : PCT.Vec ι) :
    projGraded isFermi false v + projGraded isFermi true v = v := funext fun i => by
  change (if isFermi i = false then v i else 0) + (if isFermi i = true then v i else 0) = v i
  cases isFermi i <;> simp

private def fermiCount : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + fermiCount bs

private theorem fermiCount_append (a b : List Bool) :
    fermiCount (a ++ b) = fermiCount a + fermiCount b := by
  induction a with
  | nil => simp [fermiCount]
  | cons x a ih => simp [fermiCount, ih, Nat.add_assoc]

private theorem fermiCount_reverse (a : List Bool) : fermiCount a.reverse = fermiCount a := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [List.reverse_cons, fermiCount_append, ih]
    simp [fermiCount, Nat.add_comm]

private def revSign : List Bool → ℂ
  | [] => 1
  | b :: bs => (if b then (-1 : ℂ) ^ fermiCount bs else 1) * revSign bs

private theorem revSign_eq_choose (bs : List Bool) :
    revSign bs = (-1 : ℂ) ^ (Nat.choose (fermiCount bs) 2) := by
  induction bs with
  | nil => simp [revSign, fermiCount]
  | cons b bs ih =>
    cases b
    · simp [revSign, fermiCount, ih]
    · simp only [revSign, fermiCount, ite_true, ih, ← pow_add]
      congr 1
      rw [Nat.add_comm 1, Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

private theorem revSign_even {bs : List Bool} {k : ℕ} (hk : fermiCount bs = 2 * k) :
    revSign bs = (-1 : ℂ) ^ k := by
  rw [revSign_eq_choose, hk]
  clear hk
  induction k with
  | zero => simp
  | succ m ih =>
    have hch : Nat.choose (2 * (m + 1)) 2 = Nat.choose (2 * m) 2 + 2 * (2 * m) + 1 := by
      have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      have h2 : (2 * m + 1).choose 2 = (2 * m).choose 1 + (2 * m).choose 2 :=
        Nat.choose_succ_succ (2 * m) 1
      rw [h1, Nat.choose_succ_succ, Nat.choose_one_right]
      change (2 * m + 1) + (2 * m + 1).choose 2 = _
      rw [h2, Nat.choose_one_right]
      omega
    rw [hch, pow_add, pow_add, ih, pow_mul, pow_succ]
    norm_num
    ring

private theorem sl2c_to_lorentz_neg_one : sl2c_to_lorentz (-1 : SL2C) = 1 := by
  apply Subtype.ext
  change sl2cToLorentzMatrix (-1 : SL2C) = 1
  ext μ ν
  have hdiag := PCTScalarVectorControl.sl2cToLorentzMatrix_of_diagonal
    (A := (-1 : SL2C)) (a := (-1 : ℂ)) (d := (-1 : ℂ)) (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp)
  rw [hdiag]
  fin_cases μ <;> fin_cases ν <;> norm_num

private theorem actOne_lz_neg_one (f : 𝓢(Gap.Pt, ℂ)) :
    GNS.actOne (PCT.lz (-1 : SL2C)) f = f := SchwartzMap.ext fun x => by
  rw [GNS.actOne_apply]
  refine congrArg f ?_
  change lorentzAction (sl2c_to_lorentz (-1 : SL2C))⁻¹ (x - 0) = x
  rw [sl2c_to_lorentz_neg_one, inv_one, sub_zero, lorentzAction,
    RestrictedLorentzGroup.one_val, Matrix.one_mulVec]

set_option genInjectivity false in
set_option genSizeOfSpec false in
private structure GradedSys (ι : Type*) [Fintype ι] [DecidableEq ι] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  D : Submodule ℂ H
  Ω : D
  isFermi : ι → Bool
  φ : PCT.Vec ι →ₗ[ℂ] 𝓢(Gap.Pt, ℂ) →ₗ[ℂ] D →ₗ[ℂ] D
  U : PoincareCover → H →L[ℂ] H
  unitary : ∀ g x y, ⟪U g x, U g y⟫_ℂ = ⟪x, y⟫_ℂ
  U_mul : ∀ g h, U (g * h) = U g * U h
  U_one : U 1 = 1
  invariant : ∀ g, U g Ω = Ω
  mem : ∀ g (x : D), U g x ∈ D
  ρ : SL2C →* PCT.Op ι
  ρ_homog : ∀ A p v, IsHomog isFermi p v → IsHomog isFermi p (ρ A v)
  b : ℂ → PCT.Op ι
  b_diff : Differentiable ℂ b
  b_real : ∀ t : ℝ, b t = ρ (zBoost t)
  b_homog : ∀ s p v, IsHomog isFermi p v → IsHomog isFermi p (b s v)
  star : PCT.Vec ι →ₛₗ[starRingEnd ℂ] PCT.Vec ι
  star_homog : ∀ p v, IsHomog isFermi p v → IsHomog isFermi p (star v)
  adj : ∀ v f (ψ χ : D), ⟪(φ v f ψ : H), χ⟫_ℂ = ⟪(ψ : H), φ (star v) f.conj χ⟫_ℂ
  star_star : ∀ v, star (star v) = v
  cont : ∀ v (ψ χ : D), Continuous fun f => ⟪(ψ : H), φ v f χ⟫_ℂ
  cov : ∀ g v f (χ : D), U g (φ v f χ) = φ (ρ g.2 v) (GNS.actOne g f) ⟨U g χ, mem g χ⟩
  gradedLocal : ∀ p q v w f h, IsHomog isFermi p v → IsHomog isFermi q w →
    (∀ x y, f x ≠ 0 → h y ≠ 0 → GNS.Spacelike x y) →
    ∀ χ, φ v f (φ w h χ) = gradedLocalitySign p q • φ w h (φ v f χ)
  spec : ∀ (x y : H) (χ : 𝓢(Gap.Pt, ℂ)), (∀ p ∈ forwardLightCone, χ p = 0) →
    ∫ a, CommutingGroups.hat χ a * ⟪x, U (GNS.shift a) y⟫_ℂ = 0
  inj_homog : ∀ p v, IsHomog isFermi p v → φ v = 0 → v = 0
  cyclic : Dense (Submodule.span ℂ (Set.range fun l : List (PCT.Vec ι × 𝓢(Gap.Pt, ℂ)) =>
    ((l.foldr (fun p y => φ p.1 p.2 y) Ω : D) : H)) : Set H)

namespace GradedSys

private def gpctRun {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (l : List (PCT.Vec ι × 𝓢(Gap.Pt, ℂ))) (x : S.D) : S.D :=
  l.foldr (fun p y => S.φ p.1 p.2 y) x

private theorem run_cons {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H) (p : PCT.Vec ι × 𝓢(Gap.Pt, ℂ))
    (l : List (PCT.Vec ι × 𝓢(Gap.Pt, ℂ))) (x : S.D) :
    S.gpctRun (p :: l) x = S.φ p.1 p.2 (S.gpctRun l x) := rfl

private theorem run_append {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (l r : List (PCT.Vec ι × 𝓢(Gap.Pt, ℂ))) (x : S.D) :
    S.gpctRun (l ++ r) x = S.gpctRun l (S.gpctRun r x) := List.foldr_append

private def gpctWd {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (n : ℕ) (v : Fin n → PCT.Vec ι) (f : Fin n → 𝓢(Gap.Pt, ℂ)) : S.D :=
  S.gpctRun (List.ofFn fun i => (v i, f i)) S.Ω

private theorem wd_succ {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (n : ℕ) (v : Fin (n + 1) → PCT.Vec ι) (f : Fin (n + 1) → 𝓢(Gap.Pt, ℂ)) :
    S.gpctWd (n + 1) v f = S.φ (v 0) (f 0) (S.gpctWd n (fun i => v i.succ) fun i => f i.succ) := by
  rw [gpctWd, List.ofFn_succ]
  rfl

private theorem adj' {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (v : PCT.Vec ι) (f : 𝓢(Gap.Pt, ℂ)) (ψ χ : S.D) :
    ⟪(ψ : H), S.φ v f χ⟫_ℂ = ⟪(S.φ (S.star v) f.conj ψ : H), χ⟫_ℂ := by
  rw [S.adj, S.star_star]
  congr 4
  exact SchwartzMap.ext fun x => (Complex.conj_conj (f x)).symm

private theorem wd_update {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (n : ℕ) (v : Fin n → PCT.Vec ι) (f : Fin n → 𝓢(Gap.Pt, ℂ))
    (i : Fin n) :
    ∃ L : PCT.Vec ι →ₗ[ℂ] 𝓢(Gap.Pt, ℂ) →ₗ[ℂ] S.D,
      (∀ u g, S.gpctWd n (Function.update v i u) (Function.update f i g) = L u g) ∧
        ∀ u (ψ : S.D), Continuous fun g => ⟪(ψ : H), L u g⟫_ℂ := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      refine ⟨S.φ.compr₂ (LinearMap.applyₗ (S.gpctWd n (fun i => v i.succ) fun i => f i.succ)),
        fun u g => ?_, fun u ψ => S.cont u ψ _⟩
      rw [wd_succ, Function.update_self, Function.update_self]
      simp only [Function.update_of_ne (Fin.succ_ne_zero _)]
      rfl
    | succ i =>
      obtain ⟨L, h1, h2⟩ := ih (fun i => v i.succ) (fun i => f i.succ) i
      refine ⟨L.compr₂ (S.φ (v 0) (f 0)), fun u g => ?_, fun u ψ => ?_⟩
      · rw [wd_succ, Function.update_of_ne (Fin.succ_ne_zero _).symm,
          Function.update_of_ne (Fin.succ_ne_zero _).symm]
        have h3 : ∀ {X : Type _} (w : Fin (n + 1) → X) (u : X),
            (fun j : Fin n => Function.update w i.succ u j.succ) =
              Function.update (fun j => w j.succ) i u := fun w u => by
          funext j
          by_cases h : j = i
          · subst h; simp
          · rw [Function.update_of_ne h,
              Function.update_of_ne fun h' => h (Fin.succ_injective _ h')]
        rw [LinearMap.compr₂_apply, ← h1]
        congr 2
        · exact h3 v u
        · exact Function.update_comp_eq_of_injective' f (Fin.succ_injective _) i g
      · simp only [LinearMap.compr₂_apply, S.adj']
        exact h2 u _

private theorem wd_update_right {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (n : ℕ) (v : Fin n → PCT.Vec ι) (f : Fin n → 𝓢(Gap.Pt, ℂ))
    (i : Fin n) :
    ∃ L : 𝓢(Gap.Pt, ℂ) →ₗ[ℂ] S.D, (∀ g, S.gpctWd n v (Function.update f i g) = L g) ∧
      Continuous fun g => ⟪(S.Ω : H), L g⟫_ℂ := by
  obtain ⟨L, h1, h2⟩ := S.wd_update n v f i
  refine ⟨L (v i), fun g => ?_, h2 _ _⟩
  rw [← h1, Function.update_eq_self]

private theorem wd_update_left {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (n : ℕ) (v : Fin n → PCT.Vec ι) (f : Fin n → 𝓢(Gap.Pt, ℂ))
    (i : Fin n) :
    ∃ L : PCT.Vec ι →ₗ[ℂ] S.D, ∀ u, S.gpctWd n (Function.update v i u) f = L u := by
  obtain ⟨L, h1, -⟩ := S.wd_update n v f i
  refine ⟨L.flip (f i), fun u => ?_⟩
  rw [LinearMap.flip_apply, ← h1, Function.update_eq_self]

private theorem exists_W {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H) (n : ℕ) (v : Fin n → PCT.Vec ι) :
    ∃ W : GNS.NTest n →L[ℂ] ℂ,
      ∀ f, W (SchwartzMap.productTensor f) = ⟪(S.Ω : H), S.gpctWd n v f⟫_ℂ := by
  let Φ : MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => 𝓢(Gap.Pt, ℂ)) ℂ :=
    { toFun := fun f => ⟪(S.Ω : H), S.gpctWd n v f⟫_ℂ
      map_update_add' := fun {inst} f i x y => by
        obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
        obtain ⟨L, h1, -⟩ := S.wd_update_right n v f i
        simp only [h1, map_add, Submodule.coe_add, inner_add_right]
      map_update_smul' := fun {inst} f i c x => by
        obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
        obtain ⟨L, h1, -⟩ := S.wd_update_right n v f i
        simp only [h1, map_smul, Submodule.coe_smul, inner_smul_right]
        rfl }
  obtain ⟨Ψ, hΨ⟩ := _root_.exists_continuousMultilinear_ofSeparatelyContinuous (d := 3) Φ
    fun i f => by
      obtain ⟨L, h1, h2⟩ := S.wd_update_right n v f i
      refine h2.congr fun g => ?_
      rw [← h1]
      rfl
  obtain ⟨W, hW, -⟩ := GaussianField.schwartz_nuclear_extension 3 n Ψ
  refine ⟨W, fun f => ?_⟩
  rw [← show GaussianField.complexProductTensor f = SchwartzMap.productTensor f from
    SchwartzMap.ext fun x => by
      rw [GaussianField.complexProductTensor_apply, SchwartzMap.productTensor_apply], hW, hΨ]
  rfl

private def gpctW {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (n : ℕ) (v : Fin n → PCT.Vec ι) : GNS.NTest n →L[ℂ] ℂ := (S.exists_W n v).choose

private theorem W_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (n : ℕ) (v : Fin n → PCT.Vec ι) (f : Fin n → 𝓢(Gap.Pt, ℂ)) :
    S.gpctW n v (SchwartzMap.productTensor f) = ⟪(S.Ω : H), S.gpctWd n v f⟫_ℂ :=
  (S.exists_W n v).choose_spec f

private theorem ext_prod {n : ℕ} {A B : GNS.NTest n →L[ℂ] ℂ}
    (h : ∀ f, A (SchwartzMap.productTensor f) = B (SchwartzMap.productTensor f)) : A = B :=
  sub_eq_zero.mp (GNS.functional_eq_zero n (A - B) fun f => by
    rw [_root_.sub_apply, h, sub_self])

private def gpctVecMulti {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H) (n : ℕ) (f : GNS.NTest n) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => PCT.Vec ι) ℂ where
  toFun v := S.gpctW n v f
  map_update_add' := fun {inst} v i x y => by
    obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    refine congrArg (fun A : GNS.NTest n →L[ℂ] ℂ => A f) (a₂ := S.gpctW n _ + S.gpctW n _) ?_
    refine ext_prod fun f => ?_
    obtain ⟨L, h1⟩ := S.wd_update_left n v f i
    simp only [_root_.add_apply, W_prod, h1, map_add, Submodule.coe_add, inner_add_right]
  map_update_smul' := fun {inst} v i c x => by
    obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    refine congrArg (fun A : GNS.NTest n →L[ℂ] ℂ => A f) (a₂ := c • S.gpctW n _) ?_
    refine ext_prod fun f => ?_
    obtain ⟨L, h1⟩ := S.wd_update_left n v f i
    simp only [_root_.smul_apply, W_prod, h1, map_smul, Submodule.coe_smul, inner_smul_right,
      smul_eq_mul]

private theorem W_expand {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (n : ℕ) (v : Fin n → PCT.Vec ι) (f : GNS.NTest n) :
    S.gpctW n v f = ∑ α : Fin n → ι, (∏ i, v i (α i)) * S.gpctW n (fun i => Pi.single (α i) 1) f :=
      by
  have h : v = fun i => ∑ j, v i j • (Pi.single j 1 : PCT.Vec ι) := funext fun i => by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  refine ((S.gpctVecMulti n f).map_sum fun i j => v i j • (Pi.single j 1 : PCT.Vec ι)).trans ?_
  exact Finset.sum_congr rfl fun α _ => (S.gpctVecMulti n f).map_smul_univ _ _

private theorem U_run {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (g : PoincareCover) (l : List (PCT.Vec ι × 𝓢(Gap.Pt, ℂ))) :
    S.U g (S.gpctRun l S.Ω) = S.gpctRun (l.map fun p => (S.ρ g.2 p.1, GNS.actOne g p.2)) S.Ω := by
  induction l with
  | nil => exact S.invariant g
  | cons p l ih =>
    rw [run_cons, S.cov, List.map_cons, run_cons]
    congr 3

private theorem W_cov {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (n : ℕ) (g : PoincareCover) (v : Fin n → PCT.Vec ι) (f : GNS.NTest n) :
    S.gpctW n v f = S.gpctW n (fun i => S.ρ g.2 (v i)) (GNS.act g n f) := by
  refine congrArg (fun A : GNS.NTest n →L[ℂ] ℂ => A f)
    (a₂ := S.gpctW n (fun i => S.ρ g.2 (v i)) ∘L GNS.act g n) (ext_prod fun f => ?_)
  have h : GNS.act g n (SchwartzMap.productTensor f) =
      SchwartzMap.productTensor fun i => GNS.actOne g (f i) := SchwartzMap.ext fun x => by
    rw [GNS.act_apply, SchwartzMap.productTensor_apply, SchwartzMap.productTensor_apply]
    rfl
  rw [ContinuousLinearMap.comp_apply, h, W_prod, W_prod, ← S.unitary g, S.invariant, gpctWd, U_run,
    List.map_ofFn]
  rfl

private theorem act_one_shift (a : Gap.Pt) (f : 𝓢(Gap.Pt, ℂ)) (x : Gap.Pt) :
    GNS.actOne (GNS.shift a) f x = f (x - a) := by
  rw [GNS.actOne_apply]
  refine congrArg f ?_
  change lorentzAction (sl2c_to_lorentz 1)⁻¹ (x - a) = _
  rw [map_one, inv_one, lorentzAction, RestrictedLorentzGroup.one_val, Matrix.one_mulVec]

private theorem shifted {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (n : ℕ) (v : Fin n → PCT.Vec ι) (f : Fin n → 𝓢(Gap.Pt, ℂ)) (k : Fin n)
    (ψ : S.D) :
    ∃ x y : H, ∀ a : Gap.Pt,
      ⟪(ψ : H), S.gpctWd n v fun i => if k ≤ i then GNS.actOne (GNS.shift a) (f i) else f i⟫_ℂ =
        ⟪x, S.U (GNS.shift a) y⟫_ℂ := by
  induction n generalizing ψ with
  | zero => exact k.elim0
  | succ n ih =>
    induction k using Fin.cases with
    | zero =>
      refine ⟨ψ, S.gpctWd (n + 1) v f, fun a => ?_⟩
      have h1 : S.ρ (GNS.shift a).2 = 1 := map_one S.ρ
      rw [gpctWd, gpctWd, U_run, List.map_ofFn, h1]
      simp only [Fin.zero_le, ite_true]
      rfl
    | succ k =>
      obtain ⟨x, y, h⟩ := ih (fun i => v i.succ) (fun i => f i.succ) k
        (S.φ (S.star (v 0)) (f 0).conj ψ)
      refine ⟨x, y, fun a => ?_⟩
      rw [← h, wd_succ, S.adj']
      simp only [Fin.succ_le_succ_iff]
      rw [ite_eq_right (by simp)]

private def gpctT {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (n : ℕ) (v : Fin n → PCT.Vec ι) : 𝓢(Gap.Fl n, ℂ) →L[ℂ] ℂ :=
  S.gpctW n v ∘L Gap.fourInv n

private theorem T_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (n : ℕ) (v : Fin n → PCT.Vec ι) (φ : 𝓢(Gap.Fl n, ℂ))
    (hφ : ∀ p ∈ (Gap.gaps1 n).region, φ p = 0) : S.gpctT n v φ = 0 := by
  refine (Gap.gaps1 n).eq_zero_of_vanishing _ (fun k => ?_) φ hφ
  refine Gap.vanishing_of_multiplier _ (Gap.tailWeight k) fun χ hχ φ => ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 from fun h => by
    subst h; exact k.elim0)
  have h1 := GNS.functional_eq_zero (m + 1) (S.gpctT (m + 1) v ∘L
    SchwartzMap.smulLeftCLM ℂ (fun p => χ (Gap.dirMom (Gap.tailWeight k) p)) ∘L
      Gap.four (m + 1)) fun f => by
      have h2 := Gap.averaged (S.gpctW (m + 1) v) (Gap.tailWeight k) χ (SchwartzMap.productTensor f)
      obtain ⟨x, y, h⟩ := S.shifted (m + 1) v f k S.Ω
      have h3 : ∀ a, S.gpctW (m + 1) v (Gap.shiftBy (fun i => Gap.tailWeight k i • a)
          (SchwartzMap.productTensor f)) = ⟪x, S.U (GNS.shift a) y⟫_ℂ := fun a => by
        rw [← h, ← W_prod]
        refine congrArg _ (SchwartzMap.ext fun x => ?_)
        rw [Gap.shiftBy_apply, SchwartzMap.productTensor_apply, SchwartzMap.productTensor_apply]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Pi.sub_apply, Gap.tailWeight]
        split_ifs with hi
        · rw [act_one_shift, one_smul]
        · rw [zero_smul, sub_zero]
      simp only [h3] at h2
      rw [S.spec x y χ hχ] at h2
      exact (mul_eq_zero.mp h2).resolve_left
        (Complex.ofReal_ne_zero.mpr (pow_ne_zero 4 Real.two_pi_pos.ne'))
  have h2 := congrArg (fun A : GNS.NTest (m + 1) →L[ℂ] ℂ => A (Gap.fourInv (m + 1) φ)) h1
  change S.gpctT (m + 1) v
    (SchwartzMap.smulLeftCLM ℂ _ (Gap.four (m + 1) (Gap.fourInv (m + 1) φ))) = 0 at h2
  rwa [Gap.four_fourInv] at h2

private theorem T_congr {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    {n : ℕ} (v : Fin n → PCT.Vec ι) {φ ψ : 𝓢(Gap.Fl n, ℂ)}
    (h : ∀ p ∈ (Gap.gaps1 n).region, φ p = ψ p) : S.gpctT n v φ = S.gpctT n v ψ := by
  rw [← sub_eq_zero, ← map_sub]
  exact S.T_eq_zero n v _ fun p hp => by rw [_root_.sub_apply, h p hp, sub_self]

private theorem T_four {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    {n : ℕ} (v : Fin n → PCT.Vec ι) (f : GNS.NTest n) :
    S.gpctT n v (Gap.four n f) = S.gpctW n v f := by
  rw [gpctT, ContinuousLinearMap.comp_apply, Gap.fourInv_four]

private theorem supported {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H) (n : ℕ) (v : Fin n → PCT.Vec ι) :
    HasFourierSupportInDualCone (Gap.gaps1 n).cone (S.gpctT n v) := by
  intro φ hφ
  exact S.T_eq_zero n v φ fun p hp => by
    by_contra h
    exact hφ p h ((Gap.gaps1 n).region_subset_dual hp)

private def gpctF {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (n : ℕ) (v : Fin n → PCT.Vec ι) (z : Fin n → Gap.CPt) : ℂ :=
  S.gpctT n v (Gap.psi (Gap.gaps1 n) (Gap.flC n z))

private theorem F_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (n : ℕ) (v : Fin n → PCT.Vec ι) (z : Fin n → Gap.CPt) :
    S.gpctF n v z = fourierLaplaceExtMultiDim (Gap.gaps1 n).cone (Gap.gaps1 n).isOpen_cone
      (Gap.gaps1 n).convex_cone (Gap.gaps1 n).isCone_cone (Gap.gaps1 n).isSalient_cone
      (S.gpctT n v) (Gap.flC n z) := by
  rw [fourierLaplaceExtMultiDim_eq_ext]
  rfl

private theorem F_holo {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H) (n : ℕ) (v : Fin n → PCT.Vec ι) :
    DifferentiableOn ℂ (S.gpctF n v) (Gap.tube n) := by
  have h : S.gpctF n v = fun z => _ := funext (S.F_eq n v)
  rw [h]
  exact (fourierLaplaceExtMultiDim_holomorphic _ _ _ _ _ _ (S.supported n v)).comp
    (Gap.flC n).differentiableOn fun z hz => hz

private theorem F_boundary {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    {n : ℕ} (v : Fin n → PCT.Vec ι) {η : Fin n → Gap.Pt}
    (hη : Gap.fl n η ∈ (Gap.gaps1 n).cone) (f : GNS.NTest n) :
    Tendsto (fun ε : ℝ => ∫ x, S.gpctF n v (Gap.cplx x (ε • η)) * f x) (𝓝[>] 0)
      (𝓝 (S.gpctW n v f)) := by
  have h1 := fourierLaplaceExtMultiDim_boundaryValue _ (Gap.gaps1 n).isOpen_cone
    (Gap.gaps1 n).convex_cone (Gap.gaps1 n).isCone_cone (Gap.gaps1 n).isSalient_cone
      (Gap.gaps1 n).nonempty_cone _ (S.supported n v) (Gap.fl n η) hη
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (Gap.fl n).symm f)
  have h2 : physicsFourierFlatCLM
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (Gap.fl n).symm f) = Gap.four n f := rfl
  rw [h2, T_four] at h1
  refine h1.congr fun ε => ?_
  rw [integral_flatten_change_of_variables n (3 + 1)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [F_eq]
  have h3 : Gap.flC n (Gap.cplx x (ε • η)) =
      fun i => (Gap.fl n x i : ℂ) + (ε : ℂ) * (Gap.fl n η i : ℂ) * Complex.I := by
    funext k
    obtain ⟨⟨i, μ⟩, rfl⟩ := finProdFinEquiv.surjective k
    change Gap.flC n _ (Gap.ix i μ) =
      (Gap.fl n x (Gap.ix i μ) : ℂ) + (ε : ℂ) * (Gap.fl n η (Gap.ix i μ) : ℂ) * Complex.I
    rw [Gap.flC_ix, Gap.fl_ix, Gap.fl_ix]
    simp [Gap.cplx]
  have h4 : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (Gap.fl n).symm f (Gap.fl n x) = f x := by
    rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
    exact congrArg f ((Gap.fl n).symm_apply_apply x)
  rw [h3]
  exact congrArg (_ * ·) h4

private theorem F_lorentz {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    {n : ℕ} (A : SL2C) (hA : ∀ p ∈ forwardLightCone,
      (fun ν => ∑ μ, PCT.mat A μ ν * p μ) ∈ forwardLightCone)
    (v : Fin n → PCT.Vec ι) {z : Fin n → Gap.CPt} (hz : z ∈ Gap.tube n)
    (hz' : PCT.move (PCT.mat A) z ∈ Gap.tube n) :
    S.gpctF n v z = S.gpctF n (fun i => S.ρ A (v i)) (PCT.move (PCT.mat A) z) := by
  have h1 : S.gpctF n v z = S.gpctW n v (Gap.fourInv n (Gap.psi (Gap.gaps1 n) (Gap.flC n z))) := rfl
  rw [h1, S.W_cov n (PCT.lz A), ← T_four, gpctF]
  refine S.T_congr _ fun p hp => ?_
  have hp' : PCT.pull (PCT.mat A) p ∈ (Gap.gaps1 n).region := fun k => by
    refine (congrArg (· ∈ forwardLightCone) (funext fun ν => ?_)).mp (hA _ (hp k))
    change ∑ μ, PCT.mat A μ ν * Gap.dirMom (Gap.tailWeight k) p μ =
      Gap.dirMom (Gap.tailWeight k) (PCT.pull (PCT.mat A) p) ν
    simp only [Gap.dirMom_apply, PCT.pull, Gap.fl_ix, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun μ _ => by ring
  rw [PCT.four_act, Gap.four_fourInv, Gap.psi_apply _ hz hp', Gap.psi_apply _ hz' hp]
  congr 2
  rw [Gap.sum_ix, Gap.sum_ix]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Gap.flC_ix, PCT.pull, Gap.fl_ix, PCT.move]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun μ _ => by ring

private theorem F_translate {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    {n : ℕ} (a : Gap.Pt) (v : Fin n → PCT.Vec ι) {z : Fin n → Gap.CPt}
    (hz : z ∈ Gap.tube n) : S.gpctF n v z = S.gpctF n v fun i μ => z i μ + a μ := by
  have hz' : (fun i μ => z i μ + (a μ : ℂ)) ∈ Gap.tube n := by
    rw [Gap.mem_tube] at hz ⊢
    simpa using hz
  have h1 : S.gpctF n v z = S.gpctW n v (Gap.fourInv n (Gap.psi (Gap.gaps1 n) (Gap.flC n z))) := rfl
  have h2 : ∀ f : GNS.NTest n, GNS.act (GNS.shift a) n f = Gap.shiftBy (fun _ => a) f := fun f =>
    SchwartzMap.ext fun x => by
      rw [GNS.act_apply, Gap.shiftBy_apply]
      refine congrArg f (funext fun i => ?_)
      change lorentzAction (sl2c_to_lorentz 1)⁻¹ (x i - a) = x i - a
      rw [map_one, inv_one, lorentzAction, RestrictedLorentzGroup.one_val, Matrix.one_mulVec]
  have h3 : S.ρ (GNS.shift a).2 = 1 := map_one S.ρ
  rw [h1, S.W_cov n (GNS.shift a), h2, ← T_four, gpctF, h3]
  refine S.T_congr _ fun p hp => ?_
  rw [Gap.four_shift, Gap.four_fourInv, Gap.psi_apply _ hz hp, Gap.psi_apply _ hz' hp,
    ← Complex.exp_add]
  refine congrArg Complex.exp ?_
  rw [← mul_add]
  refine congrArg _ ?_
  rw [Gap.sum_ix, Gap.sum_ix, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Gap.flC_ix, Gap.flC_ix]
  ring

private theorem F_expand {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (n : ℕ) (v : Fin n → PCT.Vec ι) (z : Fin n → Gap.CPt) :
    S.gpctF n v z = ∑ α : Fin n → ι, (∏ i, v i (α i)) * S.gpctF n (fun i => Pi.single (α i) 1) z :=
  S.W_expand n v _

private theorem F_shift {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    {n : ℕ} (v : Fin n → PCT.Vec ι) (ζ : Gap.CPt) {z : Fin n → Gap.CPt}
    (hz : z ∈ Gap.tube n) (hz' : (fun i μ => z i μ + ζ μ) ∈ Gap.tube n) :
    S.gpctF n v (fun i μ => z i μ + ζ μ) = S.gpctF n v z := by
  let m : ℂ → Fin n → Gap.CPt := fun s i μ => z i μ + s * ((ζ μ).im : ℂ)
  have hm : Differentiable ℂ m := by
    refine differentiable_pi.mpr fun i => differentiable_pi.mpr fun μ => ?_
    exact (differentiable_id.mul_const _).const_add _
  have him : ∀ s, m s ∈ Gap.tube n ↔
      (fun i μ => (z i μ).im + s.im * (ζ μ).im) ∈ Gap.fl n ⁻¹' (Gap.gaps1 n).cone := fun s => by
    rw [Gap.mem_tube]
    refine iff_of_eq (congrArg (fun y => Gap.fl n y ∈ (Gap.gaps1 n).cone) ?_)
    funext i μ
    simp [m]
  have hO : IsOpen (m ⁻¹' Gap.tube n) := (Gap.isOpen_tube n).preimage hm.continuous
  have hcv : Convex ℝ (m ⁻¹' Gap.tube n) := by
    intro s hs t ht a b ha hb hab
    refine (congrArg (· ∈ Gap.tube n) (funext fun i => funext fun μ => ?_)).mp
      (Gap.convex_tube n hs ht ha hb hab)
    change (a : ℝ) • (z i μ + s * _) + (b : ℝ) • (z i μ + t * _) = z i μ + (a • s + b • t) * _
    have : (a : ℂ) + b = 1 := by exact_mod_cast hab
    simp only [Complex.real_smul]
    linear_combination z i μ * this
  have h0 : m 0 = z := by funext i μ; simp [m]
  have h1 : m Complex.I ∈ Gap.tube n := by
    refine (him _).mpr ?_
    convert Gap.mem_tube.mp hz' using 4
    simp
  have key := PCT.const_of_real hO hcv.isPreconnected (show m 0 ∈ Gap.tube n from h0 ▸ hz)
    (h := fun s => S.gpctF n v (m s)) (c := S.gpctF n v z)
    ((S.F_holo n v).comp hm.differentiableOn fun s hs => hs) (fun t _ => by
      rw [S.F_translate (fun μ => t * (ζ μ).im) v hz]
      refine congrArg _ (funext fun i => funext fun μ => ?_)
      simp [m]) Complex.I h1
  rw [← key, S.F_translate (fun μ => (ζ μ).re) v h1]
  refine congrArg _ (funext fun i => funext fun μ => ?_)
  change _ = z i μ + Complex.I * _ + _
  conv_lhs => rw [← Complex.re_add_im (ζ μ)]
  ring

private def gpctG {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (k : ℕ) (v : Fin (k + 1) → PCT.Vec ι) (z : Fin (k + 1) → Gap.CPt) : ℂ :=
  S.gpctF (k + 1) v (PCT.anchor z)

private theorem G_add {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    {k : ℕ} (v : Fin (k + 1) → PCT.Vec ι) (z : Fin (k + 1) → Gap.CPt)
    (c : Gap.CPt) : S.gpctG k v (fun i μ => z i μ + c μ) = S.gpctG k v z := by
  rw [gpctG, PCT.anchor_add, gpctG]

private theorem G_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    {k : ℕ} (v : Fin (k + 1) → PCT.Vec ι) {z : Fin (k + 1) → Gap.CPt}
    (hz : z ∈ Gap.tube (k + 1)) : S.gpctG k v z = S.gpctF (k + 1) v z := by
  have h : PCT.anchor z = fun i μ => z i μ + (PCT.ie μ - z 0 μ) := by
    funext i μ
    simp only [PCT.anchor]
    ring
  rw [gpctG, h]
  exact S.F_shift v _ hz (h ▸ PCT.anchor_mem (PCT.tube_ordered hz))

private theorem G_holo {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    {k : ℕ} (v : Fin (k + 1) → PCT.Vec ι) :
    DifferentiableOn ℂ (S.gpctG k v) (OSSchwartz.orderedTube (k + 1)) := by
  refine (S.F_holo (k + 1) v).comp (Differentiable.differentiableOn ?_)
    fun z hz => PCT.anchor_mem hz
  unfold PCT.anchor
  fun_prop

private theorem G_expand {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    {k : ℕ} (v : Fin (k + 1) → PCT.Vec ι) (z : Fin (k + 1) → Gap.CPt) :
    S.gpctG k v z = ∑ α : Fin (k + 1) → ι,
      (∏ i, v i (α i)) * S.gpctG k (fun i => Pi.single (α i) 1) z :=
  S.F_expand _ v _

private theorem G_lorentz {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    {k : ℕ} (A : SL2C) (hA : PCT.Sys.ConePreserving (PCT.mat A))
    (v : Fin (k + 1) → PCT.Vec ι) {z : Fin (k + 1) → Gap.CPt}
    (hz : z ∈ OSSchwartz.orderedTube (k + 1)) :
    S.gpctG k v z = S.gpctG k (fun i => S.ρ A (v i)) (PCT.move (PCT.mat A) z) := by
  have h1 := PCT.anchor_mem hz
  have h2 := PCT.Sys.move_tube hA h1
  rw [gpctG, S.F_lorentz A hA.2 v h1 h2, ← S.G_eq _ h2]
  have h3 : PCT.move (PCT.mat A) (PCT.anchor z) = fun i μ => PCT.move (PCT.mat A) z i μ +
      ∑ ν, (PCT.mat A μ ν : ℂ) * (PCT.ie ν - z 0 ν) := by
    funext i μ
    simp only [PCT.move, PCT.anchor, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ν _ => by ring
  rw [h3, G_add]

private theorem G_boundary {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    {k : ℕ} (v : Fin (k + 1) → PCT.Vec ι) (f : GNS.NTest (k + 1)) :
    Tendsto (fun ε : ℝ => ∫ x, S.gpctG k v (Gap.cplx x (ε • PCT.Sys.ladder (k + 1))) * f x) (𝓝[>] 0)
      (𝓝 (S.gpctW (k + 1) v f)) := by
  have h : Gap.fl (k + 1) (PCT.Sys.ladder (k + 1)) ∈ (Gap.gaps1 (k + 1)).cone := by
    have h1 := Gap.mem_tube.mp (PCT.Sys.ladder_tube (k := k) 0 one_pos)
    simpa [Gap.cplx] using h1
  refine (S.F_boundary v h f).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [S.G_eq v (PCT.Sys.ladder_tube x hε)]

private theorem G_curve_diff {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    {k : ℕ} (v : Fin (k + 1) → PCT.Vec ι) (w : Fin (k + 1) → Gap.CPt) :
    DifferentiableOn ℂ (fun s => S.gpctG k (fun i => S.b s (v i)) (PCT.bst s w))
      {s | PCT.bst s w ∈ OSSchwartz.orderedTube (k + 1)} := by
  have h : (fun s => S.gpctG k (fun i => S.b s (v i)) (PCT.bst s w)) = fun s =>
      ∑ α : Fin (k + 1) → ι,
        (∏ i, S.b s (v i) (α i)) * S.gpctG k (fun i => Pi.single (α i) 1) (PCT.bst s w) :=
    funext fun s => S.G_expand _ _
  rw [h]
  refine DifferentiableOn.fun_sum fun α _ => DifferentiableOn.mul ?_ ?_
  · refine Differentiable.differentiableOn ?_
    refine Differentiable.fun_finsetProd fun i _ => ?_
    exact differentiable_pi.mp (S.b_diff.clm_apply (differentiable_const (v i))) (α i)
  · exact (S.G_holo _).comp (PCT.bst_diff_left w).differentiableOn fun s hs => hs

private theorem G_boost {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    {k : ℕ} (v : Fin (k + 1) → PCT.Vec ι) (w : Fin (k + 1) → Gap.CPt) (s : ℂ)
    (h : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → PCT.bst ((τ : ℂ) * s) w ∈ OSSchwartz.orderedTube (k + 1)) :
    S.gpctG k (fun i => S.b s (v i)) (PCT.bst s w) = S.gpctG k v w := by
  let O : Set ℂ := {s | PCT.bst s w ∈ OSSchwartz.orderedTube (k + 1)}
  have hO : IsOpen O := (Bridge.isOpen_orderedTube _).preimage (PCT.bst_diff_left w).continuous
  let P : ℝ → ℂ := fun τ => (τ : ℂ) * s
  have hP : IsPreconnected (P '' Icc 0 1) :=
    isPreconnected_Icc.image _ (Continuous.continuousOn (by fun_prop))
  have h0 : (0 : ℂ) ∈ P '' Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [P]⟩
  have hs : s ∈ P '' Icc 0 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [P]⟩
  have hsub : P '' Icc 0 1 ⊆ O := by
    rintro _ ⟨τ, hτ, rfl⟩
    exact h τ hτ.1 hτ.2
  have h00 : (0 : ℂ) ∈ O := hsub h0
  have hw : w ∈ OSSchwartz.orderedTube (k + 1) := by
    have := h00
    rwa [mem_ofPred_eq, PCT.bst_zero] at this
  refine PCT.const_of_real (hO.connectedComponentIn (x := 0)) isPreconnected_connectedComponentIn
    (mem_connectedComponentIn h00)
    ((S.G_curve_diff v w).mono (connectedComponentIn_subset _ _)) (fun t _ => ?_) s
      (hP.subset_connectedComponentIn h0 hsub hs)
  rw [PCT.bst_real, S.b_real, ← S.G_lorentz _ (PCT.cone_boost t) v hw]

private def gpctE {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    {k : ℕ} (σ : ℝ) (v : Fin (k + 1) → PCT.Vec ι) (x : Fin (k + 1) → Gap.Pt) : ℂ :=
  S.gpctG k (fun i => S.b (PCT.quarter σ) (v i)) (PCT.bst (PCT.quarter σ) (Bridge.embed x))

private theorem E_continuousOn {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    {k : ℕ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (v : Fin (k + 1) → PCT.Vec ι) : ContinuousOn (S.gpctE σ v) (PCT.wedge σ (k + 1)) := by
  refine (S.G_holo _).continuousOn.comp (Continuous.continuousOn ?_) fun x hx => ?_
  · refine (PCT.bst_diff_right (PCT.quarter σ)).continuous.comp (?_ : Continuous Bridge.embed)
    unfold Bridge.embed
    fun_prop
  · rw [PCT.Sys.embed_eq]
    exact PCT.Sys.quarter_mem hσ hx 0

private theorem W_wedge {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    {k : ℕ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (v : Fin (k + 1) → PCT.Vec ι)
    (f : GNS.NTest (k + 1)) (hf : HasCompactSupport f) (hs : tsupport f ⊆ PCT.wedge σ (k + 1)) :
    S.gpctW (k + 1) v f = ∫ x, S.gpctE σ v x * f x := by
  let Φ : ℝ → (Fin (k + 1) → Gap.Pt) → ℂ := fun ε x =>
    S.gpctG k (fun i => S.b (PCT.quarter σ) (v i))
      (PCT.bst (PCT.quarter σ) (Gap.cplx x (ε • PCT.Sys.ladder (k + 1)))) * f x
  have hcont : Continuous (Function.uncurry Φ) := by
    let V : Set (ℝ × (Fin (k + 1) → Gap.Pt)) := Prod.snd ⁻¹' PCT.wedge σ (k + 1)
    have hV : IsOpen V := (PCT.isOpen_wedge _ _).preimage continuous_snd
    have h1 : ContinuousOn (Function.uncurry Φ) V := by
      refine ContinuousOn.mul ?_ (f.continuous.comp continuous_snd).continuousOn
      refine (S.G_holo _).continuousOn.comp (Continuous.continuousOn ?_)
        fun p hp => PCT.Sys.quarter_mem hσ hp p.1
      refine (PCT.bst_diff_right (PCT.quarter σ)).continuous.comp (?_ :
        Continuous fun p : ℝ × (Fin (k + 1) → Gap.Pt) =>
          Gap.cplx p.2 (p.1 • PCT.Sys.ladder (k + 1)))
      unfold Gap.cplx
      fun_prop
    refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases hp : p.2 ∈ tsupport f
    · exact h1.continuousAt (hV.mem_nhds (hs hp))
    · have h2 : ∀ᶠ q in 𝓝 p, Function.uncurry Φ q = 0 := by
        have h3 : (Prod.snd ⁻¹' (tsupport f)ᶜ : Set (ℝ × (Fin (k + 1) → Gap.Pt))) ∈ 𝓝 p :=
          ((isClosed_tsupport f).isOpen_compl.preimage continuous_snd).mem_nhds hp
        filter_upwards [h3] with q hq
        exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hq)
      exact (continuousAt_const (y := (0 : ℂ))).congr (h2.mono fun q hq => hq.symm)
  have h1 : Continuous fun ε => ∫ x, Φ ε x := by
    rw [← continuousOn_univ]
    exact continuousOn_integral_of_compact_support hf hcont.continuousOn fun ε x _ hx =>
      mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hx)
  have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h3 : Tendsto (fun ε => ∫ x, Φ ε x) (𝓝[>] 0) (𝓝 (S.gpctW (k + 1) v f)) := by
    refine (S.G_boundary v f).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Φ]
    by_cases hx : x ∈ tsupport f
    · rw [S.G_boost v _ _ fun τ h0 h1 => PCT.bst_mem hσ (hs hx) h0 h1 (Or.inl hε)]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]
  rw [tendsto_nhds_unique h3 h2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Φ, gpctE, PCT.Sys.embed_eq]

private theorem b_add {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (s u : ℂ) (v : PCT.Vec ι) : S.b s (S.b u v) = S.b (s + u) v := by
  rw [PCT.boost_add S.b_diff S.b_real]
  rfl

private theorem b_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (v : PCT.Vec ι) : S.b 0 v = v := by
  rw [PCT.boost_zero S.b_real]
  rfl

private def gpctTurn {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H) (v : PCT.Vec ι) : PCT.Vec ι :=
  S.ρ (zRotation Real.pi) (S.b (-(Real.pi * Complex.I)) v)

private def gpctPct {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (v : PCT.Vec ι) : PCT.Vec ι := PCT.pctOp S.ρ S.b v

private theorem turn_homog {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    {p : Bool} {v : PCT.Vec ι} (hv : IsHomog S.isFermi p v) :
    IsHomog S.isFermi p (S.gpctTurn v) := S.ρ_homog _ p _ (S.b_homog _ p _ hv)

private theorem pct_homog {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    {p : Bool} {v : PCT.Vec ι} (hv : IsHomog S.isFermi p v) :
    IsHomog S.isFermi p (S.gpctPct v) := S.b_homog _ p _ (S.ρ_homog _ p _ hv)

private theorem run_append_single {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (a : Bool × PCT.Vec ι × 𝓢(Gap.Pt, ℂ))
    (r : List (Bool × PCT.Vec ι × 𝓢(Gap.Pt, ℂ))) (ha : IsHomog S.isFermi a.1 a.2.1)
    (hr : ∀ q ∈ r, IsHomog S.isFermi q.1 q.2.1)
    (hs : ∀ q ∈ r, ∀ x y, a.2.2 x ≠ 0 → q.2.2 y ≠ 0 → GNS.Spacelike x y) (x : S.D) :
    S.φ a.2.1 a.2.2 (S.gpctRun (r.map Prod.snd) x) =
      (if a.1 then (-1 : ℂ) ^ fermiCount (r.map Prod.fst) else 1) •
        S.gpctRun ((r ++ [a]).map Prod.snd) x := by
  induction r with
  | nil => simp [gpctRun, fermiCount]
  | cons b r ih =>
    have hb : IsHomog S.isFermi b.1 b.2.1 := hr b (List.mem_cons_self ..)
    have hr' : ∀ q ∈ r, IsHomog S.isFermi q.1 q.2.1 := fun q hq =>
      hr q (List.mem_cons_of_mem b hq)
    have hs_b : ∀ x y, a.2.2 x ≠ 0 → b.2.2 y ≠ 0 → GNS.Spacelike x y :=
      hs b (List.mem_cons_self ..)
    have hs_r : ∀ q ∈ r, ∀ x y, a.2.2 x ≠ 0 → q.2.2 y ≠ 0 → GNS.Spacelike x y := fun q hq =>
      hs q (List.mem_cons_of_mem b hq)
    simp only [List.map_cons, List.cons_append, run_cons]
    rw [S.gradedLocal a.1 b.1 a.2.1 b.2.1 a.2.2 b.2.2 ha hb hs_b, ih hr' hs_r, map_smul, smul_smul]
    congr 1
    simp only [fermiCount]
    cases a.1 <;> cases b.1 <;>
      simp only [gradedLocalitySign, Bool.and_false, Bool.and_true, ite_true,
        Bool.false_eq_true, ite_false, one_mul, mul_one, zero_add]
    rw [add_comm, pow_succ]
    ring

private theorem run_reverse_graded {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (l : List (Bool × PCT.Vec ι × 𝓢(Gap.Pt, ℂ)))
    (hl : ∀ q ∈ l, IsHomog S.isFermi q.1 q.2.1)
    (hs : l.Pairwise fun a b => ∀ x y, a.2.2 x ≠ 0 → b.2.2 y ≠ 0 → GNS.Spacelike x y) (x : S.D) :
    S.gpctRun (l.map Prod.snd) x = revSign (l.map Prod.fst) • S.gpctRun (l.reverse.map Prod.snd) x
      := by
  induction l with
  | nil => simp [revSign, gpctRun]
  | cons a r ih =>
    rw [List.pairwise_cons] at hs
    have ha : IsHomog S.isFermi a.1 a.2.1 := hl a (List.mem_cons_self ..)
    have hr : ∀ q ∈ r, IsHomog S.isFermi q.1 q.2.1 := fun q hq =>
      hl q (List.mem_cons_of_mem a hq)
    rw [List.map_cons, run_cons, ih hr hs.2, map_smul, List.reverse_cons]
    have hrev := S.run_append_single a r.reverse ha
      (fun q hq => hr q (List.mem_reverse.mp hq))
      (fun q hq => hs.1 q (List.mem_reverse.mp hq)) x
    rw [hrev, smul_smul, List.map_reverse, fermiCount_reverse, mul_comm]
    rfl

private theorem wd_rev_graded {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (n : ℕ) (p : Fin n → Bool) (v : Fin n → PCT.Vec ι)
    (hv : ∀ i, IsHomog S.isFermi (p i) (v i)) (f : Fin n → 𝓢(Gap.Pt, ℂ))
    (hs : ∀ i j, i ≠ j → ∀ x y, f i x ≠ 0 → f j y ≠ 0 → GNS.Spacelike x y) :
    S.gpctWd n v f = revSign (List.ofFn p) •
      S.gpctWd n (fun i => v (Fin.rev i)) (fun i => f (Fin.rev i)) := by
  let l : List (Bool × PCT.Vec ι × 𝓢(Gap.Pt, ℂ)) := List.ofFn fun i => (p i, v i, f i)
  have hl : ∀ q ∈ l, IsHomog S.isFermi q.1 q.2.1 := by
    intro q hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    exact hv i
  have hpw : l.Pairwise fun a b => ∀ x y, a.2.2 x ≠ 0 → b.2.2 y ≠ 0 → GNS.Spacelike x y := by
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
    simp only [l, List.getElem_ofFn]
    exact hs ⟨i, by simpa [l] using hi⟩ ⟨j, by simpa [l] using hj⟩ (fun h =>
      Nat.ne_of_lt hij (congrArg Fin.val h))
  have hkey := S.run_reverse_graded l hl hpw S.Ω
  have hm1 : l.map Prod.snd = List.ofFn fun i => (v i, f i) := by
    simp [l, List.map_ofFn, Function.comp_def]
  have hm2 : l.map Prod.fst = List.ofFn p := by
    simp [l, List.map_ofFn, Function.comp_def]
  have hm3 : l.reverse.map Prod.snd = List.ofFn fun i => (v (Fin.rev i), f (Fin.rev i)) := by
    refine List.ext_getElem (by simp [l]) fun i h1 h2 => ?_
    simp [l, Fin.rev, Nat.sub_sub, Nat.add_comm]
  rw [hm1, hm2, hm3] at hkey
  exact hkey

private theorem E_rev_graded {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    {k : ℕ} (p : Fin (k + 1) → Bool) (v : Fin (k + 1) → PCT.Vec ι)
    (hv : ∀ i, IsHomog S.isFermi (p i) (v i)) {x : Fin (k + 1) → Gap.Pt}
    (hx : x ∈ PCT.wedge 1 (k + 1)) :
    S.gpctE 1 v x = revSign (List.ofFn p) *
      S.gpctE (-1) (fun i => v (Fin.rev i)) fun i => x (Fin.rev i) := by
  obtain ⟨δ, hδ, h1, h2⟩ := PCT.exists_radius (Or.inl rfl) hx
  have hrev : Continuous fun (x : Fin (k + 1) → Gap.Pt) i => x (Fin.rev i) := by fun_prop
  refine PCT.eq_of_product_tests (PCT.isOpen_wedge 1 (k + 1)) (S.E_continuousOn (Or.inl rfl) v)
    (h := fun x => revSign (List.ofFn p) *
      S.gpctE (-1) (fun i => v (Fin.rev i)) fun i => x (Fin.rev i))
    (continuousOn_const.mul ((S.E_continuousOn (Or.inr rfl) _).comp hrev.continuousOn
      fun x hx => PCT.wedge_rev hx))
    hx hδ fun f hf => ?_
  obtain ⟨h3, h4⟩ := PCT.product_support hδ hf
  have hf' : ∀ i x', f (Fin.rev i) x' ≠ 0 → x' ∈ Metric.ball (x (Fin.rev i)) δ := fun i => hf _
  obtain ⟨h5, h6⟩ := PCT.product_support (c := fun i => x (Fin.rev i)) hδ hf'
  have h7 : Metric.closedBall (fun i => x (Fin.rev i)) δ ⊆ PCT.wedge (-1) (k + 1) := fun y hy => by
    have h8 : (fun i => y (Fin.rev i)) ∈ Metric.closedBall x δ := by
      rw [closedBall_pi _ hδ.le] at hy ⊢
      intro i _
      have h9 : y (Fin.rev i) ∈ Metric.closedBall (x (Fin.rev (Fin.rev i))) δ :=
        hy (Fin.rev i) (Set.mem_univ _)
      rwa [Fin.rev_rev] at h9
    have h9 := PCT.wedge_rev (h1 h8)
    simpa only [Fin.rev_rev] using h9
  rw [← S.W_wedge (Or.inl rfl) v _ h3 (h4.trans h1), W_prod,
    S.wd_rev_graded (k + 1) p v hv f fun i j hij x' y' hx' hy' =>
      h2 i j hij _ (hf i _ hx') _ (hf j _ hy'), Submodule.coe_smul, inner_smul_right, ← W_prod,
    S.W_wedge (Or.inr rfl) _ _ h5 (h6.trans h7)]
  rw [← (Bridge.permute_measurePreserving (n := k + 1) Fin.revPerm).integral_comp
    (Bridge.permute Fin.revPerm).toHomeomorph.measurableEmbedding, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [mul_assoc]
  refine congrArg (revSign (List.ofFn p) * ·) (congrArg₂ (· * ·) rfl ?_)
  rw [SchwartzMap.productTensor_apply, SchwartzMap.productTensor_apply]
  exact Equiv.prod_comp Fin.revPerm fun i => f i (y i)

private theorem G_real_graded {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    {k : ℕ} (p : Fin (k + 1) → Bool) (v : Fin (k + 1) → PCT.Vec ι)
    (hv : ∀ i, IsHomog S.isFermi (p i) (v i)) {x : Fin (k + 1) → Gap.Pt}
    (hx : x ∈ PCT.wedge 1 (k + 1)) :
    S.gpctG k v (PCT.bst (PCT.quarter 1) (Bridge.embed x)) = revSign (List.ofFn p) *
      S.gpctG k (fun i => S.gpctTurn (v (Fin.rev i)))
        (PCT.Sys.refl (PCT.bst (PCT.quarter 1) (Bridge.embed x))) := by
  have h1 := S.E_rev_graded p (fun i => S.b (PCT.quarter (-1)) (v i))
    (fun i => S.b_homog _ (p i) (v i) (hv i)) hx
  have h2 : (fun i => S.b (PCT.quarter 1) (S.b (PCT.quarter (-1)) (v i))) = v := funext fun i => by
    rw [b_add, show PCT.quarter 1 + PCT.quarter (-1) = 0 by simp [PCT.quarter], b_zero]
  have h3 : ∀ w, S.b (PCT.quarter (-1)) (S.b (PCT.quarter (-1)) w) =
      S.b (-(Real.pi * Complex.I)) w := fun w => by
    rw [b_add]
    congr 2
    simp only [PCT.quarter]
    push_cast
    ring
  rw [gpctE, h2, gpctE] at h1
  simp only [h3] at h1
  rw [h1, PCT.Sys.refl_bst]
  refine congrArg (revSign (List.ofFn p) * ·) (S.G_lorentz _ PCT.cone_rot _ ?_)
  have h4 := PCT.Sys.quarter_mem (Or.inr rfl) (PCT.wedge_rev hx) 0
  rwa [← PCT.Sys.embed_eq] at h4

private theorem G_refl_graded {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    {k : ℕ} (p : Fin (k + 1) → Bool) (v : Fin (k + 1) → PCT.Vec ι)
    (hv : ∀ i, IsHomog S.isFermi (p i) (v i)) {z : Fin (k + 1) → Gap.CPt}
    (hz : z ∈ OSSchwartz.orderedTube (k + 1)) :
    S.gpctG k v z = revSign (List.ofFn p) *
      S.gpctG k (fun i => S.gpctTurn (v (Fin.rev i))) (PCT.Sys.refl z) :=
  PCT.Sys.eqOn_of_wedge
    (B := fun z => revSign (List.ofFn p) * S.gpctG k (fun i => S.gpctTurn (v (Fin.rev i)))
      (PCT.Sys.refl z))
    (S.G_holo v)
    (((S.G_holo _).comp (PCT.Sys.refl_diff _).differentiableOn
      fun _ hw => PCT.Sys.refl_mem hw).const_mul _)
    (fun _ hx => S.G_real_graded p v hv hx) hz

private theorem W_refl_graded {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (n : ℕ) (p : Fin n → Bool) (v : Fin n → PCT.Vec ι)
    (hv : ∀ i, IsHomog S.isFermi (p i) (v i)) (f : GNS.NTest n) :
    S.gpctW n v f = revSign (List.ofFn p) *
      S.gpctW n (fun i => S.gpctTurn (v (Fin.rev i))) (PCT.Sys.reflTest n f) := by
  cases n with
  | zero =>
    have h1 : (fun i => S.gpctTurn (v (Fin.rev i))) = v := Subsingleton.elim _ _
    have h2 : PCT.Sys.reflTest 0 f = f := SchwartzMap.ext fun x => by
      rw [PCT.Sys.reflTest_apply]
      exact congrArg f (Subsingleton.elim _ _)
    rw [h1, h2, List.ofFn_zero, revSign, one_mul]
  | succ k =>
    refine tendsto_nhds_unique (S.G_boundary v f)
      (((S.G_boundary _ _).const_mul (revSign (List.ofFn p))).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [← (PCT.Sys.reflMap_preserving (k + 1)).integral_comp
      (PCT.Sys.reflMap (k + 1)).toHomeomorph.measurableEmbedding, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h1 : PCT.Sys.refl (Gap.cplx x (ε • PCT.Sys.ladder (k + 1))) = fun i μ =>
        Gap.cplx (PCT.Sys.reflMap (k + 1) x) (ε • PCT.Sys.ladder (k + 1)) i μ +
          (-(ε * ((k : ℝ) + 2) * Gap.timeVec μ : ℝ) : ℂ) * Complex.I := by
      funext i μ
      have h2 : (((Fin.rev i : Fin (k + 1)) : ℕ) : ℝ) = k - (i : ℕ) := by
        have := i.isLt
        rw [Fin.val_rev, Nat.cast_sub (by omega)]
        push_cast
        ring
      simp only [PCT.Sys.refl, Gap.cplx, PCT.Sys.reflMap_apply, PCT.Sys.ladder, Pi.smul_apply,
        smul_eq_mul, h2]
      push_cast
      ring
    have h3 : PCT.Sys.reflTest (k + 1) f (PCT.Sys.reflMap (k + 1) x) = f x := by
      rw [PCT.Sys.reflTest_apply]
      refine congrArg f (funext fun i => funext fun μ => ?_)
      rw [PCT.Sys.reflMap_apply, PCT.Sys.reflMap_apply, Fin.rev_rev, neg_neg]
    dsimp only
    rw [← mul_assoc]
    refine congrArg₂ (· * ·) ?_ h3
    rw [S.G_refl_graded p v hv (PCT.tube_ordered (PCT.Sys.ladder_tube x hε)), h1, G_add]

private theorem ext_dom {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    {x y : S.D} (h : ∀ ψ : S.D, ⟪(ψ : H), x⟫_ℂ = ⟪(ψ : H), y⟫_ℂ) : x = y := by
  have h1 := h (x - y)
  rw [← sub_eq_zero, ← inner_sub_right] at h1
  exact sub_eq_zero.mp (Subtype.ext (inner_self_eq_zero.mp h1))

private theorem ext_vec_homog {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    {p : Bool} {v w : PCT.Vec ι} (hv : IsHomog S.isFermi p v)
    (hw : IsHomog S.isFermi p w) (h : ∀ f χ, S.φ v f χ = S.φ w f χ) : v = w := by
  refine sub_eq_zero.mp (S.inj_homog p _ (isHomog_sub hv hw) ?_)
  rw [map_sub, sub_eq_zero]
  exact LinearMap.ext fun f => LinearMap.ext fun χ => h f χ

private theorem star_rho_homog {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (A : SL2C) {p : Bool} {v : PCT.Vec ι}
    (hv : IsHomog S.isFermi p v) : S.star (S.ρ A v) = S.ρ A (S.star v) := by
  let g : PoincareCover := PCT.lz A
  refine S.ext_vec_homog (S.star_homog p _ (S.ρ_homog A p v hv))
    (S.ρ_homog A p _ (S.star_homog p v hv)) fun f χ => S.ext_dom fun ψ => ?_
  have hU : ∀ x : S.D, ∃ y : S.D, (⟨S.U g y, S.mem g y⟩ : S.D) = x := fun x =>
    ⟨⟨S.U g⁻¹ x, S.mem _ x⟩, Subtype.ext (by
      change (S.U g * S.U g⁻¹) (x : H) = x
      rw [← S.U_mul, mul_inv_cancel, S.U_one]
      rfl)⟩
  obtain ⟨χ, rfl⟩ := hU χ
  obtain ⟨ψ, rfl⟩ := hU ψ
  have h1 := S.adj (S.ρ A v) f.conj ⟨S.U g ψ, S.mem g ψ⟩ ⟨S.U g χ, S.mem g χ⟩
  rw [PCT.conj_conj'] at h1
  rw [← h1]
  have h2 := S.cov g v (GNS.actOne g⁻¹ f.conj) ψ
  have h3 := S.cov g (S.star v) (GNS.actOne g⁻¹ f) χ
  rw [PCT.actOne_inv] at h2 h3
  refine (congrArg (⟪·, S.U g χ⟫_ℂ) h2.symm).trans
    (Eq.trans ?_ (congrArg (⟪S.U g ψ, ·⟫_ℂ) h3))
  have h4 : (GNS.actOne g⁻¹ f.conj).conj = GNS.actOne g⁻¹ f :=
    SchwartzMap.ext fun x => Complex.conj_conj (f _)
  rw [S.unitary, S.unitary, S.adj, h4]

private theorem star_rho {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (A : SL2C) (v : PCT.Vec ι) : S.star (S.ρ A v) = S.ρ A (S.star v) := by
  rw [← projGraded_add S.isFermi v, map_add, map_add, map_add, map_add,
    S.star_rho_homog A (isHomog_projGraded S.isFermi false v),
    S.star_rho_homog A (isHomog_projGraded S.isFermi true v)]

private theorem star_expand {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H) (w : PCT.Vec ι) (k : ι) :
    S.star w k = ∑ j, conj (w j) * S.star (Pi.single j 1) k := by
  have h : w = ∑ j, w j • (Pi.single j 1 : PCT.Vec ι) := by
    funext i
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine (congrArg (fun u => S.star u k) h).trans ?_
  change S.star (∑ j, w j • (Pi.single j 1 : PCT.Vec ι)) k = _
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [LinearMap.map_smulₛₗ]; rfl

private theorem b_coord_diff {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (w : PCT.Vec ι) (j : ι) : Differentiable ℂ fun s => S.b s w j :=
  differentiable_pi.mp (S.b_diff.clm_apply (differentiable_const w)) j

private theorem star_b_diff {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H) (v : PCT.Vec ι) (k : ι) :
    Differentiable ℂ fun s => S.star (S.b (conj s) v) k := by
  have h : (fun s => S.star (S.b (conj s) v) k) =
      fun s => ∑ j, conj (S.b (conj s) v j) * S.star (Pi.single j 1) k :=
    funext fun s => S.star_expand _ k
  exact h ▸ PCT.conj_sum_diff (fun j s => S.b s v j) (S.b_coord_diff v) _

private theorem star_b {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (s : ℂ) (v : PCT.Vec ι) : S.star (S.b s v) = S.b (conj s) (S.star v) := by
  funext k
  have h := congrFun (PCT.eq_of_eq_on_real (S.star_b_diff v k) (S.b_coord_diff (S.star v) k)
    fun t => by rw [Complex.conj_ofReal, S.b_real, star_rho]) (conj s)
  rw [Complex.conj_conj] at h
  exact h

private theorem center_b {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (s : ℂ) (v : PCT.Vec ι) : S.ρ (-1) (S.b s v) = S.b s (S.ρ (-1) v) := by
  rw [← PCT.boost_two_pi S.b_diff S.b_real, b_add, b_add, add_comm]

private theorem b_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H) (v : PCT.Vec ι) :
    S.b (Real.pi * Complex.I) v = S.b (-(Real.pi * Complex.I)) (S.ρ (-1) v) := by
  rw [← PCT.boost_two_pi S.b_diff S.b_real, b_add]
  congr 2
  ring

private theorem star_turn {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (v : PCT.Vec ι) : S.star (S.gpctTurn v) = S.gpctTurn (S.ρ (-1) (S.star v)) := by
  have h : conj (-(Real.pi * Complex.I) : ℂ) = Real.pi * Complex.I := by simp
  rw [gpctTurn, star_rho, star_b, h, b_pi, gpctTurn]

private theorem inner_run {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (l : List (PCT.Vec ι × 𝓢(Gap.Pt, ℂ))) (x y : S.D) :
    ⟪(S.gpctRun l y : H), x⟫_ℂ =
      ⟪(y : H), S.gpctRun (l.map fun p => (S.star p.1, p.2.conj)).reverse x⟫_ℂ := by
  induction l generalizing x with
  | nil => rfl
  | cons p l ih =>
    rw [run_cons, S.adj, ih, List.map_cons, List.reverse_cons, run_append]
    rfl

private theorem run_refl_graded {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (l : List (Bool × PCT.Vec ι × 𝓢(Gap.Pt, ℂ)))
    (hl : ∀ q ∈ l, IsHomog S.isFermi q.1 q.2.1) :
    ⟪(S.Ω : H), S.gpctRun (l.map Prod.snd) S.Ω⟫_ℂ = revSign (l.map Prod.fst) *
      ⟪(S.Ω : H), S.gpctRun (l.map fun q => (S.gpctTurn q.2.1, PCT.neg1 q.2.2)).reverse S.Ω⟫_ℂ := by
  have h := S.W_refl_graded l.length (fun i => (l.get i).1) (fun i => (l.get i).2.1)
    (fun i => hl _ (List.get_mem l i))
    (SchwartzMap.productTensor fun i => (l.get i).2.2)
  have h1 : PCT.Sys.reflTest l.length (SchwartzMap.productTensor fun i => (l.get i).2.2) =
      SchwartzMap.productTensor fun i => PCT.neg1 (l.get (Fin.rev i)).2.2 :=
    SchwartzMap.ext fun x => by
      rw [PCT.Sys.reflTest_apply, SchwartzMap.productTensor_apply, SchwartzMap.productTensor_apply,
        ← Equiv.prod_comp Fin.revPerm]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [PCT.neg1_apply]
      refine congrArg _ (funext fun μ => ?_)
      rw [PCT.Sys.reflMap_apply, Fin.revPerm_apply, Fin.rev_rev]
      rfl
  rw [h1, W_prod, W_prod, gpctWd, gpctWd] at h
  have h2 : (List.ofFn fun i => ((l.get i).2.1, (l.get i).2.2)) = l.map Prod.snd :=
    List.ext_getElem (by simp) fun i h4 h5 => by simp
  have h3 : (List.ofFn fun i => (l.get i).1) = l.map Prod.fst :=
    List.ext_getElem (by simp) fun i h4 h5 => by simp
  have h4 : (List.ofFn fun i =>
        (S.gpctTurn (l.get (Fin.rev i)).2.1, PCT.neg1 (l.get (Fin.rev i)).2.2)) =
      (l.map fun q => (S.gpctTurn q.2.1, PCT.neg1 q.2.2)).reverse :=
    List.ext_getElem (by simp) fun i h5 h6 => by
      simp [Fin.rev, Nat.sub_sub, Nat.add_comm]
  rw [h2, h3, h4] at h
  exact h

private theorem wrong_vacuum {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    {p : Bool} {v : PCT.Vec ι} (hv : IsHomog S.isFermi p v)
    (heig : S.ρ (-1) v = (-fermiParitySign p) • v) (f : 𝓢(Gap.Pt, ℂ)) : S.φ v f S.Ω = 0 := by
  have h1 : ∀ w h, ⟪(S.φ w h S.Ω : H), S.φ w h S.Ω⟫_ℂ =
      ⟪(S.Ω : H), S.gpctRun [(S.star w, h.conj), (w, h)] S.Ω⟫_ℂ := fun w h => S.adj w h _ _
  have h2 : S.star (S.gpctTurn (S.star v)) = (-fermiParitySign p) • S.gpctTurn v := by
    rw [star_turn, S.star_star, heig, gpctTurn, gpctTurn, map_smul, map_smul]
  have h3 : PCT.neg1 f.conj = (PCT.neg1 f).conj := rfl
  have hl : ∀ q ∈ ([(p, S.star v, f.conj), (p, v, f)] :
      List (Bool × PCT.Vec ι × 𝓢(Gap.Pt, ℂ))), IsHomog S.isFermi q.1 q.2.1 := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact S.star_homog p v hv
    · exact hv
  have h4 := S.run_refl_graded [(p, S.star v, f.conj), (p, v, f)] hl
  have hrev_sign : revSign [p, p] = fermiParitySign p := by
    cases p <;> simp [revSign, fermiCount, fermiParitySign]
  have hfp_sq : fermiParitySign p * fermiParitySign p = 1 := by
    cases p <;> simp [fermiParitySign]
  have hturn_eq : S.gpctTurn v = (-fermiParitySign p) • S.star (S.gpctTurn (S.star v)) := by
    rw [h2, smul_smul, neg_mul_neg, hfp_sq, one_smul]
  have h5 : S.gpctRun ([(p, S.star v, f.conj), (p, v, f)].map
        fun q => (S.gpctTurn q.2.1, PCT.neg1 q.2.2)).reverse S.Ω =
      (-fermiParitySign p) •
        S.gpctRun [(S.star (S.gpctTurn (S.star v)), (PCT.neg1 f.conj).conj),
          (S.gpctTurn (S.star v), PCT.neg1 f.conj)] S.Ω := by
    change S.φ (S.gpctTurn v) (PCT.neg1 f) (S.φ (S.gpctTurn (S.star v)) (PCT.neg1 f.conj) S.Ω) =
      (-fermiParitySign p) •
        S.φ (S.star (S.gpctTurn (S.star v))) (PCT.neg1 f.conj).conj
          (S.φ (S.gpctTurn (S.star v)) (PCT.neg1 f.conj) S.Ω)
    rw [hturn_eq, h3, PCT.conj_conj', map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
  change ⟪(S.Ω : H), S.gpctRun [(S.star v, f.conj), (v, f)] S.Ω⟫_ℂ =
    revSign [p, p] * ⟪(S.Ω : H), S.gpctRun _ S.Ω⟫_ℂ at h4
  rw [← h1, hrev_sign, h5, Submodule.coe_smul, inner_smul_right, ← h1, ← mul_assoc, mul_neg,
    hfp_sq, neg_one_mul, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h4
  have h6 : ‖(S.φ v f S.Ω : H)‖ ^ 2 =
      -‖(S.φ (S.gpctTurn (S.star v)) (PCT.neg1 f.conj) S.Ω : H)‖ ^ 2 := by
    exact_mod_cast h4
  have h7 : ‖(S.φ v f S.Ω : H)‖ ^ 2 = 0 := by
    have := sq_nonneg ‖(S.φ v f S.Ω : H)‖
    have := sq_nonneg ‖(S.φ (S.gpctTurn (S.star v)) (PCT.neg1 f.conj) S.Ω : H)‖
    linarith
  exact Subtype.ext (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h7))

private theorem run_eq_zero_of_annihilates {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (l : List (Bool × PCT.Vec ι × 𝓢(Gap.Pt, ℂ)))
    (hl : ∀ q ∈ l, IsHomog S.isFermi q.1 q.2.1)
    (hs : l.Pairwise fun a b => ∀ x y, a.2.2 x ≠ 0 → b.2.2 y ≠ 0 → GNS.Spacelike x y)
    {a : Bool × PCT.Vec ι × 𝓢(Gap.Pt, ℂ)} (ha : a ∈ l) (h0 : S.φ a.2.1 a.2.2 S.Ω = 0) :
    S.gpctRun (l.map Prod.snd) S.Ω = 0 := by
  induction l with
  | nil => simp at ha
  | cons hd r ih =>
    rw [List.pairwise_cons] at hs
    have hhd : IsHomog S.isFermi hd.1 hd.2.1 := hl hd (List.mem_cons_self ..)
    have hr : ∀ q ∈ r, IsHomog S.isFermi q.1 q.2.1 := fun q hq =>
      hl q (List.mem_cons_of_mem hd hq)
    rw [List.map_cons, run_cons]
    rcases List.mem_cons.mp ha with rfl | har
    · have hpush := S.run_append_single a r hhd hr hs.1 S.Ω
      rw [hpush, List.map_append, run_append]
      change _ • S.gpctRun _ (S.φ a.2.1 a.2.2 S.Ω) = 0
      rw [h0]
      have hrun0 : ∀ m : List (PCT.Vec ι × 𝓢(Gap.Pt, ℂ)), S.gpctRun m 0 = 0 := fun m => by
        induction m with
        | nil => rfl
        | cons c m ihm => rw [run_cons, ihm, map_zero]
      rw [hrun0, smul_zero]
    · rw [ih hr hs.2 har, map_zero]

private theorem W_wrong {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    {k : ℕ} (p : Fin (k + 1) → Bool) (v : Fin (k + 1) → PCT.Vec ι)
    (hv : ∀ i, IsHomog S.isFermi (p i) (v i)) (j : Fin (k + 1))
    (hj : S.ρ (-1) (v j) = (-fermiParitySign (p j)) • v j) : S.gpctW (k + 1) v = 0 := by
  have hE : ∀ u : Fin (k + 1) → PCT.Vec ι, (∀ i, IsHomog S.isFermi (p i) (u i)) →
      S.ρ (-1) (u j) = (-fermiParitySign (p j)) • u j → ∀ x ∈ PCT.wedge 1 (k + 1),
      S.gpctE 1 u x = 0 := fun u hu hju x hx => by
    obtain ⟨δ, hδ, h1, h2⟩ := PCT.exists_radius (Or.inl rfl) hx
    refine PCT.eq_of_product_tests (PCT.isOpen_wedge 1 (k + 1)) (S.E_continuousOn (Or.inl rfl) u)
      (h := fun _ => 0) continuousOn_const hx hδ fun f hf => ?_
    obtain ⟨h3, h4⟩ := PCT.product_support hδ hf
    rw [← S.W_wedge (Or.inl rfl) u _ h3 (h4.trans h1), W_prod]
    let l : List (Bool × PCT.Vec ι × 𝓢(Gap.Pt, ℂ)) := List.ofFn fun i => (p i, u i, f i)
    have hl : ∀ q ∈ l, IsHomog S.isFermi q.1 q.2.1 := fun q hq => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
      exact hu i
    have hpw : l.Pairwise fun a b => ∀ x' y', a.2.2 x' ≠ 0 → b.2.2 y' ≠ 0 → GNS.Spacelike x' y' :=
      List.pairwise_iff_getElem.mpr fun a b ha hb hab => by
        simp only [l, List.getElem_ofFn]
        exact fun x' y' hx' hy' => h2 ⟨a, by simpa [l] using ha⟩ ⟨b, by simpa [l] using hb⟩
          (fun h => Nat.ne_of_lt hab (congrArg Fin.val h)) _ (hf _ _ hx') _ (hf _ _ hy')
    have hjmem : (p j, u j, f j) ∈ l := List.mem_ofFn.mpr ⟨j, rfl⟩
    have h0 := S.run_eq_zero_of_annihilates l hl hpw hjmem (S.wrong_vacuum (hu j) hju (f j))
    have hm : l.map Prod.snd = List.ofFn fun i => (u i, f i) := by
      simp [l, List.map_ofFn, Function.comp_def]
    rw [gpctWd, ← hm, h0, Submodule.coe_zero, inner_zero_right]
    simp
  have hG : ∀ z ∈ OSSchwartz.orderedTube (k + 1), S.gpctG k v z = 0 := fun z hz => by
    refine PCT.Sys.eqOn_of_wedge (B := fun _ => 0) (S.G_holo v) (differentiableOn_const _)
      (fun x hx => ?_) hz
    have h1 := hE (fun i => S.b (PCT.quarter (-1)) (v i))
      (fun i => S.b_homog _ (p i) (v i) (hv i))
      (by rw [center_b, hj, map_smul]) x hx
    rw [gpctE] at h1
    have h2 : (fun i => S.b (PCT.quarter 1) (S.b (PCT.quarter (-1)) (v i))) = v :=
      funext fun i => by
      rw [b_add, show PCT.quarter 1 + PCT.quarter (-1) = 0 by simp [PCT.quarter], b_zero]
    rwa [h2] at h1
  refine ContinuousLinearMap.ext fun f => tendsto_nhds_unique (S.G_boundary v f) ?_
  refine (tendsto_const_nhds (x := (0 : ℂ))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  symm
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  exact mul_eq_zero_of_left (hG _ (PCT.tube_ordered (PCT.Sys.ladder_tube x hε))) _

private theorem eq_zero_of_words {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    {x : H} (h : ∀ l, ⟪(S.gpctRun l S.Ω : H), x⟫_ℂ = 0) : x = 0 := by
  have h1 : ∀ y ∈ Submodule.span ℂ (Set.range fun l => (S.gpctRun l S.Ω : H)), ⟪y, x⟫_ℂ = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, rfl⟩ := hy
      exact h l
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
  have h2 : (fun y : H => ⟪y, x⟫_ℂ) = fun _ => 0 :=
    Continuous.ext_on S.cyclic (by fun_prop) continuous_const h1
  exact inner_self_eq_zero.mp (congrFun h2 x)

private theorem run_eq_zero_of_wrong_list {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    {p : Bool} {u : PCT.Vec ι} (hu : IsHomog S.isFermi p u)
    (heig : S.ρ (-1) u = (-fermiParitySign p) • u) (f : 𝓢(Gap.Pt, ℂ))
    (M : List (PCT.Vec ι × 𝓢(Gap.Pt, ℂ))) (hM : (u, f) ∈ M) :
    ⟪(S.Ω : H), S.gpctRun M S.Ω⟫_ℂ = 0 := by
  have hhom : ∀ (N : List (Bool × PCT.Vec ι × 𝓢(Gap.Pt, ℂ))),
      (∀ q ∈ N, IsHomog S.isFermi q.1 q.2.1) → (p, u, f) ∈ N →
      ⟪(S.Ω : H), S.gpctRun (N.map Prod.snd) S.Ω⟫_ℂ = 0 := fun N hN hmem => by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_of_mem hmem).ne'
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem
    have h2 := S.W_wrong (k := n) (fun i => (N.get (Fin.cast hn.symm i)).1)
      (fun i => (N.get (Fin.cast hn.symm i)).2.1)
      (fun i => hN _ (List.get_mem N _)) (Fin.cast hn j) (by
        change S.ρ (-1) (N.get j).2.1 = (-fermiParitySign (N.get j).1) • (N.get j).2.1
        rw [hj, heig])
    have h3 := S.W_prod (n + 1) (fun i => (N.get (Fin.cast hn.symm i)).2.1)
      fun i => (N.get (Fin.cast hn.symm i)).2.2
    rw [h2, gpctWd] at h3
    have h4 : (List.ofFn fun i : Fin (n + 1) =>
        ((N.get (Fin.cast hn.symm i)).2.1, (N.get (Fin.cast hn.symm i)).2.2)) = N.map Prod.snd :=
      List.ext_getElem (by rw [List.length_ofFn, List.length_map, hn]) fun i h5 h6 => by
        simp only [List.getElem_ofFn, List.getElem_map, List.get_eq_getElem, Fin.val_cast]
    rw [h4] at h3
    exact h3.symm
  have hdecomp : ∀ (L R : List (PCT.Vec ι × 𝓢(Gap.Pt, ℂ))),
      (∀ q ∈ L, ∃ b, IsHomog S.isFermi b q.1) → (u, f) ∈ L ++ R →
      ⟪(S.Ω : H), S.gpctRun (L ++ R) S.Ω⟫_ℂ = 0 := by
    intro L R
    induction R generalizing L with
    | nil =>
      intro hL hmem
      classical
      rw [List.append_nil] at hmem ⊢
      choose b hb using fun q : {x // x ∈ L} => hL q.val q.property
      let N : List (Bool × PCT.Vec ι × 𝓢(Gap.Pt, ℂ)) :=
        L.attach.map fun q => if q.val = (u, f) then (p, u, f) else (b q, q.val)
      have hN : ∀ q ∈ N, IsHomog S.isFermi q.1 q.2.1 := fun q hq => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hq
        split_ifs with hx
        · exact hu
        · exact hb x
      have hmemN : (p, u, f) ∈ N := by
        refine List.mem_map.mpr ⟨⟨(u, f), hmem⟩, List.mem_attach _ _, ?_⟩
        simp
      have hmap : N.map Prod.snd = L := by
        rw [List.map_map]
        have h1 : (Prod.snd ∘ fun q : {x // x ∈ L} =>
            if q.val = (u, f) then (p, u, f) else (b q, q.val)) = fun q => q.val :=
          funext fun q => by
            change (if q.val = (u, f) then (p, u, f) else (b q, q.val)).2 = q.val
            split_ifs with hx
            · exact hx.symm
            · rfl
        rw [h1]
        exact List.ext_getElem (by simp) fun i h2 h3 => by simp
      rw [← hmap]
      exact hhom N hN hmemN
    | cons c R ih =>
      intro hL hmem
      have hsplit : S.gpctRun (L ++ (c :: R)) S.Ω =
          S.gpctRun (L ++ ((projGraded S.isFermi false c.1, c.2) :: R)) S.Ω +
          S.gpctRun (L ++ ((projGraded S.isFermi true c.1, c.2) :: R)) S.Ω := by
        have hrun_add : ∀ (A : List (PCT.Vec ι × 𝓢(Gap.Pt, ℂ))) (x y : S.D),
            S.gpctRun A (x + y) = S.gpctRun A x + S.gpctRun A y := fun A x y => by
          induction A with
          | nil => rfl
          | cons d A ihA => rw [run_cons, run_cons, run_cons, ihA, map_add]
        rw [run_append, run_append, run_append, ← hrun_add L]
        congr 1
        rw [run_cons, run_cons, run_cons, ← LinearMap.add_apply, ← LinearMap.add_apply,
          ← map_add, projGraded_add]
      rw [hsplit, Submodule.coe_add, inner_add_right]
      have hmem' : ∀ b : Bool, (u, f) ∈ L ++ [(projGraded S.isFermi b c.1, c.2)] ++ R ∨
          (u, f) = c := by
        intro b
        rcases List.mem_append.mp hmem with h1 | h2
        · left; exact List.mem_append_left _ (List.mem_append_left _ h1)
        · rcases List.mem_cons.mp h2 with h2 | h3
          · right; exact h2
          · left; exact List.mem_append_right _ h3
      have hstep : ∀ b : Bool,
          ⟪(S.Ω : H), S.gpctRun (L ++ ((projGraded S.isFermi b c.1, c.2) :: R)) S.Ω⟫_ℂ = 0 := by
        intro b
        by_cases hc : c = (u, f)
        · subst hc
          have hpb : projGraded S.isFermi b u = if b = p then u else 0 := funext fun i => by
            simp only [projGraded]
            by_cases hi : S.isFermi i = b
            · rw [ite_eq_left hi]
              by_cases hbp : b = p
              · rw [ite_eq_left hbp]
              · rw [ite_eq_right hbp]
                exact hu i (hi.symm ▸ hbp)
            · rw [ite_eq_right hi]
              by_cases hbp : b = p
              · rw [ite_eq_left hbp]
                exact (hu i (hbp ▸ hi)).symm
              · rw [ite_eq_right hbp]; rfl
          by_cases hbp : b = p
          · rw [hpb, ite_eq_left hbp]
            have heq : L ++ ((u, f) :: R) = (L ++ [(u, f)]) ++ R := by simp
            rw [heq]
            refine ih (L ++ [(u, f)]) (fun q hq => ?_) (by simp)
            rcases List.mem_append.mp hq with h1 | h2
            · exact hL q h1
            · rw [List.mem_singleton.mp h2]; exact ⟨p, hu⟩
          · rw [hpb, ite_eq_right hbp, run_append, run_cons, map_zero, LinearMap.zero_apply,
              LinearMap.zero_apply]
            have hrun0 : ∀ A : List (PCT.Vec ι × 𝓢(Gap.Pt, ℂ)), S.gpctRun A 0 = 0 := fun A => by
              induction A with
              | nil => rfl
              | cons d A ihA => rw [run_cons, ihA, map_zero]
            rw [hrun0, Submodule.coe_zero, inner_zero_right]
        · have heq : L ++ ((projGraded S.isFermi b c.1, c.2) :: R) =
              (L ++ [(projGraded S.isFermi b c.1, c.2)]) ++ R := by simp
          rw [heq]
          refine ih (L ++ [(projGraded S.isFermi b c.1, c.2)]) (fun q hq => ?_) ?_
          · rcases List.mem_append.mp hq with h1 | h2
            · exact hL q h1
            · rw [List.mem_singleton.mp h2]
              exact ⟨b, isHomog_projGraded S.isFermi b c.1⟩
          · exact (hmem' b).resolve_right (fun h => hc h.symm)
      rw [hstep false, hstep true, add_zero]
  exact hdecomp [] M (by simp) hM

private theorem wrong_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    {p : Bool} {v : PCT.Vec ι} (hv : IsHomog S.isFermi p v)
    (heig : S.ρ (-1) v = (-fermiParitySign p) • v) : v = 0 := by
  have key : ∀ {u : PCT.Vec ι}, IsHomog S.isFermi p u →
      S.ρ (-1) u = (-fermiParitySign p) • u → ∀ f l, S.φ u f (S.gpctRun l S.Ω) = 0 :=
    fun {u} hu hue f l => by
      refine Subtype.ext (S.eq_zero_of_words fun m => ?_)
      rw [inner_run, ← run_cons (p := (u, f)), ← run_append]
      exact S.run_eq_zero_of_wrong_list hu hue f _ (by simp)
  refine S.inj_homog p v hv (LinearMap.ext fun f => LinearMap.ext fun χ => ?_)
  refine Subtype.ext (S.eq_zero_of_words fun l => ?_)
  have hst : S.ρ (-1) (S.star v) = (-fermiParitySign p) • S.star v := by
    rw [← star_rho, heig, map_smulₛₗ]
    congr 1
    cases p <;> simp [fermiParitySign]
  rw [S.adj', key (S.star_homog p v hv) hst]
  exact inner_zero_left _

private theorem rho_neg_one_homog {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    {p : Bool} {v : PCT.Vec ι} (hv : IsHomog S.isFermi p v) :
    S.ρ (-1) v = fermiParitySign p • v := by
  have h1 : S.ρ (-1) (S.ρ (-1) v) = v := by
    have h : S.ρ (-1) * S.ρ (-1) = 1 := by rw [← map_mul, neg_mul_neg, one_mul, map_one]
    exact congrArg (fun B : PCT.Op ι => B v) h
  have hfp_sq : fermiParitySign p * fermiParitySign p = 1 := by
    cases p <;> simp [fermiParitySign]
  refine sub_eq_zero.mp (S.wrong_eq_zero (isHomog_sub (S.ρ_homog (-1) p v hv)
    (isHomog_smul _ hv)) ?_)
  rw [map_sub, map_smul, h1, smul_sub, smul_smul, neg_mul, hfp_sq, neg_smul, neg_smul, one_smul]
  abel

private theorem turn_eq_homog {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    {p : Bool} {v : PCT.Vec ι} (hv : IsHomog S.isFermi p v) :
    S.gpctTurn v = fermiParitySign p • S.gpctPct v := by
  have hcomm : S.ρ (zRotation Real.pi) * S.b (Real.pi * Complex.I) =
      S.b (Real.pi * Complex.I) * S.ρ (zRotation Real.pi) :=
    congrFun (PCT.eq_of_eq_on_real (f := fun s => S.ρ (zRotation Real.pi) * S.b s)
      (g := fun s => S.b s * S.ρ (zRotation Real.pi)) (S.b_diff.const_mul _)
      (S.b_diff.mul_const _) fun t => by rw [S.b_real, ← map_mul, ← map_mul, PCT.zRot_boost]) _
  have hbneg : S.b (-(Real.pi * Complex.I)) v = S.b (Real.pi * Complex.I) (S.ρ (-1) v) := by
    have h1 := S.b_pi (S.ρ (-1) v)
    have h2 : S.ρ (-1) (S.ρ (-1) v) = v := by
      have h : S.ρ (-1) * S.ρ (-1) = 1 := by rw [← map_mul, neg_mul_neg, one_mul, map_one]
      exact congrArg (fun B : PCT.Op ι => B v) h
    rw [h2] at h1
    exact h1.symm
  rw [gpctTurn, hbneg, S.rho_neg_one_homog hv, map_smul, map_smul]
  exact congrArg (fermiParitySign p • ·) (congrArg (fun B : PCT.Op ι => B v) hcomm)

private theorem pct_pct {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (v : PCT.Vec ι) : S.gpctPct (S.gpctPct v) = v :=
  congrArg (fun B : PCT.Op ι => B v) (PCT.pctOp_sq S.b_diff S.b_real)

private theorem pct_rho {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (A : SL2C) (v : PCT.Vec ι) : S.gpctPct (S.ρ A v) = S.ρ A (S.gpctPct v) :=
  congrArg (fun B : PCT.Op ι => B v) (PCT.pctOp_comm S.b_diff S.b_real A)

private theorem star_pct_homog {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    {p : Bool} {v : PCT.Vec ι} (hv : IsHomog S.isFermi p v) :
    S.star (S.gpctPct v) = fermiParitySign p • S.gpctPct (S.star v) := by
  have h1 : S.star (S.gpctPct v) = S.gpctTurn (S.star v) := by
    have hcomm : S.ρ (zRotation Real.pi) * S.b (-(Real.pi * Complex.I)) =
        S.b (-(Real.pi * Complex.I)) * S.ρ (zRotation Real.pi) :=
      congrFun (PCT.eq_of_eq_on_real (f := fun s => S.ρ (zRotation Real.pi) * S.b s)
        (g := fun s => S.b s * S.ρ (zRotation Real.pi)) (S.b_diff.const_mul _)
        (S.b_diff.mul_const _) fun t => by rw [S.b_real, ← map_mul, ← map_mul, PCT.zRot_boost]) _
    have hc : conj (Real.pi * Complex.I) = -(Real.pi * Complex.I) := by simp
    change S.star (S.b (Real.pi * Complex.I) (S.ρ (zRotation Real.pi) v)) = _
    rw [S.star_b, hc, S.star_rho]
    exact (congrArg (fun B : PCT.Op ι => B (S.star v)) hcomm).symm
  rw [h1, S.turn_eq_homog (S.star_homog p v hv)]

private theorem pct_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (c : ℂ) (v : PCT.Vec ι) : S.gpctPct (c • v) = c • S.gpctPct v :=
  map_smul (PCT.pctOp S.ρ S.b) c v

private abbrev gpctHomogPair {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H) : Type _ :=
  {q : Bool × PCT.Vec ι × 𝓢(Gap.Pt, ℂ) // IsHomog S.isFermi q.1 q.2.1}

private def gpctRunH {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (l : List S.gpctHomogPair) (x : S.D) : S.D :=
  S.gpctRun (l.map fun q => q.val.2) x

private def gpctRflH {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (q : S.gpctHomogPair) : S.gpctHomogPair :=
  ⟨(q.val.1, fermiPhase q.val.1 • S.gpctPct (S.star q.val.2.1), PCT.neg1 q.val.2.2.conj),
    isHomog_smul _ (S.pct_homog (S.star_homog q.val.1 q.val.2.1 q.property))⟩

private theorem rflH_rflH {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H) (q : S.gpctHomogPair) :
    (S.gpctRflH (S.gpctRflH q)).val = (q.val.1, S.ρ (-1) q.val.2.1, q.val.2.2) := by
  refine Prod.ext rfl (Prod.ext ?_ (SchwartzMap.ext fun x => by
    change conj (conj (q.val.2.2 (- -x))) = q.val.2.2 x
    rw [Complex.conj_conj, neg_neg]))
  change fermiPhase q.val.1 • S.gpctPct (S.star (fermiPhase q.val.1 • S.gpctPct (S.star q.val.2.1)))
    =
    S.ρ (-1) q.val.2.1
  rw [map_smulₛₗ, S.pct_smul, smul_smul,
    S.star_pct_homog (S.star_homog q.val.1 q.val.2.1 q.property),
    S.pct_smul, S.star_star, S.pct_pct, smul_smul, S.rho_neg_one_homog q.property]
  have h1 : fermiPhase q.val.1 * conj (fermiPhase q.val.1) = 1 := by
    cases q.val.1 <;> simp [fermiPhase]
  rw [h1, one_mul]

private theorem U_neg_one_runH {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H) (l : List S.gpctHomogPair) :
    S.U (PCT.lz (-1)) (S.gpctRunH l S.Ω) =
      ((-1 : ℂ) ^ fermiCount (l.map fun q => q.val.1)) • (S.gpctRunH l S.Ω : H) := by
  induction l with
  | nil =>
    change S.U (PCT.lz (-1)) S.Ω = (1 : ℂ) • (S.Ω : H)
    rw [S.invariant, one_smul]
  | cons q l ih =>
    change S.U (PCT.lz (-1)) (S.φ q.val.2.1 q.val.2.2 (S.gpctRunH l S.Ω)) = _
    have h2 : (PCT.lz (-1)).2 = (-1 : SL2C) := rfl
    rw [S.cov (PCT.lz (-1)), actOne_lz_neg_one, h2, S.rho_neg_one_homog q.property]
    have hsub : (⟨S.U (PCT.lz (-1)) (S.gpctRunH l S.Ω), S.mem _ _⟩ : S.D) =
        ((-1 : ℂ) ^ fermiCount (l.map fun r => r.val.1)) • S.gpctRunH l S.Ω := Subtype.ext ih
    rw [hsub, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      Submodule.coe_smul, Submodule.coe_smul, smul_smul]
    congr 1
    simp only [List.map_cons, fermiCount]
    cases q.val.1 with
    | false =>
      simp only [fermiParitySign, Bool.false_eq_true, ite_false, mul_one, zero_add]
    | true =>
      simp only [fermiParitySign, ite_true]
      rw [add_comm, pow_succ]

private theorem run_smul_list {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (c : Bool → ℂ) (l : List (Bool × PCT.Vec ι × 𝓢(Gap.Pt, ℂ)))
    (x : S.D) :
    S.gpctRun (l.map fun q => (c q.1 • q.2.1, q.2.2)) x =
      ((l.map fun q => c q.1).prod) • S.gpctRun (l.map Prod.snd) x := by
  induction l with
  | nil => simp [gpctRun]
  | cons q l ih =>
    simp only [List.map_cons, List.prod_cons, run_cons, ih, map_smul, LinearMap.smul_apply,
      smul_smul]
    rw [mul_comm]

private theorem prod_conj_fermiPhase (bs : List Bool) :
    (bs.map fun b => conj (fermiPhase b)).prod = (-Complex.I) ^ fermiCount bs := by
  induction bs with
  | nil => simp [fermiCount]
  | cons b bs ih =>
    cases b with
    | false =>
      rw [List.map_cons, List.prod_cons, fermiCount,
        show conj (fermiPhase false) = 1 by simp [fermiPhase], one_mul,
        show (if false = true then 1 else 0) = 0 by decide, zero_add]
      exact ih
    | true =>
      rw [List.map_cons, List.prod_cons, fermiCount,
        show conj (fermiPhase true) = -Complex.I by simp [fermiPhase],
        show (if true = true then 1 else 0) = 1 by decide, ih, add_comm, pow_succ, mul_comm]

private theorem gram_graded {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H) (l m : List S.gpctHomogPair) :
    ⟪(S.gpctRunH (l.map S.gpctRflH) S.Ω : H), S.gpctRunH (m.map S.gpctRflH) S.Ω⟫_ℂ =
      ⟪(S.gpctRunH m S.Ω : H), S.gpctRunH l S.Ω⟫_ℂ := by
  set a := fermiCount (l.map fun q => q.val.1)
  set b := fermiCount (m.map fun q => q.val.1)
  rcases Nat.even_or_odd (a + b) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h2k : b + a = 2 * k := by omega
    rw [gpctRunH, gpctRunH, gpctRunH, gpctRunH, inner_run, inner_run, ← run_append, ← run_append]
    let L : List (Bool × PCT.Vec ι × 𝓢(Gap.Pt, ℂ)) :=
      (m.map fun q => (q.val.1, S.star q.val.2.1, q.val.2.2.conj)).reverse ++
        l.map fun q => (q.val.1, q.val.2.1, q.val.2.2)
    have hL_hom : ∀ q ∈ L, IsHomog S.isFermi q.1 q.2.1 := fun q hq => by
      rcases List.mem_append.mp hq with h1 | h2
      · obtain ⟨r, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h1)
        exact S.star_homog r.val.1 r.val.2.1 r.property
      · obtain ⟨r, _, rfl⟩ := List.mem_map.mp h2
        exact r.property
    have hL_snd : L.map Prod.snd =
        ((m.map fun q => q.val.2).map fun p => (S.star p.1, p.2.conj)).reverse ++
          l.map fun q => q.val.2 := by
      simp [L, List.map_append, List.map_reverse, List.map_map, Function.comp_def]
    have hL_cnt : fermiCount (L.map Prod.fst) = 2 * k := by
      simp only [L, List.map_append, List.map_reverse, List.map_map, fermiCount_append,
        fermiCount_reverse]
      exact h2k
    have hR := S.run_refl_graded L hL_hom
    rw [hL_snd, revSign_even hL_cnt] at hR
    rw [hR]
    let T : List (Bool × PCT.Vec ι × 𝓢(Gap.Pt, ℂ)) :=
      (L.map fun q => (q.1, S.gpctTurn q.2.1, PCT.neg1 q.2.2)).reverse
    have hT_snd : T.map Prod.snd =
        (L.map fun q => (S.gpctTurn q.2.1, PCT.neg1 q.2.2)).reverse := by
      simp [T, List.map_reverse, List.map_map, Function.comp_def]
    have hT_lhs : ((((l.map S.gpctRflH).map fun q => q.val.2).map
            fun p => (S.star p.1, p.2.conj)).reverse) ++
          ((m.map S.gpctRflH).map fun q => q.val.2) =
        T.map fun q => (conj (fermiPhase q.1) • q.2.1, q.2.2) := by
      have h1 : ∀ q : S.gpctHomogPair,
          S.star (fermiPhase q.val.1 • S.gpctPct (S.star q.val.2.1)) =
            conj (fermiPhase q.val.1) • S.gpctTurn q.val.2.1 := fun q => by
        rw [map_smulₛₗ, S.star_pct_homog (S.star_homog q.val.1 q.val.2.1 q.property), S.star_star,
          S.turn_eq_homog q.property, smul_smul]
      have h2 : ∀ q : S.gpctHomogPair,
          fermiPhase q.val.1 • S.gpctPct (S.star q.val.2.1) =
            conj (fermiPhase q.val.1) • S.gpctTurn (S.star q.val.2.1) := fun q => by
        rw [S.turn_eq_homog (S.star_homog q.val.1 q.val.2.1 q.property), smul_smul]
        congr 1
        cases q.val.1 <;> simp [fermiPhase, fermiParitySign]
      simp only [T, L, List.map_append, List.reverse_append, List.map_reverse,
        List.reverse_reverse, List.map_map, Function.comp_def]
      congr 1
      · congr 1
        refine List.map_congr_left fun q _ => Prod.ext (h1 q) (SchwartzMap.ext fun x => ?_)
        exact Complex.conj_conj (q.val.2.2 (-x))
      · refine List.map_congr_left fun q _ => Prod.ext (h2 q) rfl
    rw [hT_lhs, S.run_smul_list (fun b => conj (fermiPhase b)) T S.Ω, Submodule.coe_smul,
      inner_smul_right, hT_snd]
    congr 1
    have hT_fst : T.map Prod.fst = (L.map Prod.fst).reverse := by
      simp [T, List.map_reverse, List.map_map, Function.comp_def]
    have hprod : (T.map fun q => conj (fermiPhase q.1)).prod =
        ((T.map Prod.fst).map fun b => conj (fermiPhase b)).prod := by
      simp [List.map_map, Function.comp_def]
    rw [hprod, prod_conj_fermiPhase, hT_fst, fermiCount_reverse, hL_cnt, pow_mul]
    have hI2 : (-Complex.I) ^ 2 = -1 := by
      rw [neg_sq, Complex.I_sq]
    rw [hI2]
  · have hodd_zero : ∀ u w : List S.gpctHomogPair,
        fermiCount (u.map fun q => q.val.1) + fermiCount (w.map fun q => q.val.1) = 2 * k + 1 →
        ⟪(S.gpctRunH w S.Ω : H), S.gpctRunH u S.Ω⟫_ℂ = 0 := fun u w hsum => by
      have h1 := (S.unitary (PCT.lz (-1)) (S.gpctRunH w S.Ω) (S.gpctRunH u S.Ω)).symm
      rw [S.U_neg_one_runH w, S.U_neg_one_runH u, inner_smul_left, inner_smul_right] at h1
      have hconj : conj ((-1 : ℂ) ^ fermiCount (w.map fun q => q.val.1)) =
          (-1 : ℂ) ^ fermiCount (w.map fun q => q.val.1) := by
        rw [map_pow, map_neg, map_one]
      rw [hconj, ← mul_assoc, ← pow_add, add_comm, hsum, pow_succ, pow_mul] at h1
      have hm1 : ((-1 : ℂ) ^ 2) ^ k * -1 = -1 := by norm_num
      rw [hm1, neg_one_mul] at h1
      have h2 : (2 : ℂ) * ⟪(S.gpctRunH w S.Ω : H), S.gpctRunH u S.Ω⟫_ℂ = 0 := by
        linear_combination h1
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have hrfl_cnt : ∀ u : List S.gpctHomogPair,
        fermiCount ((u.map S.gpctRflH).map fun q => q.val.1) =
          fermiCount (u.map fun q => q.val.1) :=
      fun u => by simp [List.map_map, Function.comp_def, gpctRflH]
    have hcnt : fermiCount ((m.map S.gpctRflH).map fun q => q.val.1) +
        fermiCount ((l.map S.gpctRflH).map fun q => q.val.1) = 2 * k + 1 := by
      rw [hrfl_cnt, hrfl_cnt, add_comm]
      exact hk
    rw [hodd_zero (m.map S.gpctRflH) (l.map S.gpctRflH) hcnt, hodd_zero l m hk]

private def gpctCombH {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    : (List S.gpctHomogPair →₀ ℂ) →ₗ[ℂ] H :=
  Finsupp.linearCombination ℂ fun l => (S.gpctRunH l S.Ω : H)

private def gpctReflWordH {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (l : List S.gpctHomogPair) : H := S.gpctRunH (l.map S.gpctRflH) S.Ω

private def gpctCombReflH {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    : (List S.gpctHomogPair →₀ ℂ) →ₛₗ[starRingEnd ℂ] H where
  toFun x := x.sum fun l c => conj c • S.gpctReflWordH l
  map_add' x y := Finsupp.sum_add_index' (fun _ => by rw [map_zero, zero_smul])
    fun _ _ _ => by rw [map_add, add_smul]
  map_smul' c x := by
    rw [Finsupp.sum_smul_index' fun _ => by rw [map_zero, zero_smul], Finsupp.sum, Finsupp.sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_eq_mul, map_mul, mul_smul]

private theorem cyclic_homog {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H) :
    Dense (Submodule.span ℂ
      (Set.range fun l : List S.gpctHomogPair => (S.gpctRunH l S.Ω : H)) : Set H) := by
  refine S.cyclic.mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨l, rfl⟩
  change (S.gpctRun l S.Ω : H) ∈ Submodule.span ℂ (Set.range fun l : List S.gpctHomogPair =>
    (S.gpctRunH l S.Ω : H))
  induction l with
  | nil => exact Submodule.subset_span ⟨[], rfl⟩
  | cons p l ih =>
    have hsplit : (S.gpctRun (p :: l) S.Ω : H) =
        (S.φ (projGraded S.isFermi false p.1) p.2 (S.gpctRun l S.Ω) : H) +
        (S.φ (projGraded S.isFermi true p.1) p.2 (S.gpctRun l S.Ω) : H) := by
      rw [run_cons, ← Submodule.coe_add, ← LinearMap.add_apply, ← LinearMap.add_apply, ← map_add,
        projGraded_add]
    rw [hsplit]
    have hstep : ∀ b : Bool, (S.φ (projGraded S.isFermi b p.1) p.2 (S.gpctRun l S.Ω) : H) ∈
        Submodule.span ℂ (Set.range fun m : List S.gpctHomogPair => (S.gpctRunH m S.Ω : H)) := fun b
          => by
      have hsub : ∀ x : S.D, (x : H) ∈
          Submodule.span ℂ (Set.range fun m : List S.gpctHomogPair => (S.gpctRunH m S.Ω : H)) →
          (S.φ (projGraded S.isFermi b p.1) p.2 x : H) ∈
          Submodule.span ℂ (Set.range fun m : List S.gpctHomogPair => (S.gpctRunH m S.Ω : H)) := by
        intro x hx
        have hlift : x ∈ Submodule.span ℂ (Set.range fun m : List S.gpctHomogPair =>
          S.gpctRunH m S.Ω) := by
          have hex : ∀ v ∈ Submodule.span ℂ (Set.range fun m : List S.gpctHomogPair =>
              (S.gpctRunH m S.Ω : H)), ∃ y : S.D, (y : H) = v ∧
              y ∈ Submodule.span ℂ (Set.range fun m : List S.gpctHomogPair => S.gpctRunH m S.Ω) :=
                by
            intro v hv
            induction hv using Submodule.span_induction with
            | mem _ h =>
              obtain ⟨m, rfl⟩ := h
              exact ⟨S.gpctRunH m S.Ω, rfl, Submodule.subset_span ⟨m, rfl⟩⟩
            | zero => exact ⟨0, rfl, zero_mem _⟩
            | add _ _ _ _ ha hb =>
              obtain ⟨y, rfl, hy⟩ := ha; obtain ⟨z, rfl, hz⟩ := hb
              exact ⟨y + z, rfl, add_mem hy hz⟩
            | smul c _ _ ha =>
              obtain ⟨y, rfl, hy⟩ := ha
              exact ⟨c • y, rfl, Submodule.smul_mem _ c hy⟩
          obtain ⟨y, hy1, hy2⟩ := hex x hx
          rwa [Subtype.ext hy1] at hy2
        clear hx
        induction hlift using Submodule.span_induction with
        | mem _ hm =>
          obtain ⟨m, rfl⟩ := hm
          exact Submodule.subset_span
            ⟨⟨(b, projGraded S.isFermi b p.1, p.2), isHomog_projGraded S.isFermi b p.1⟩ :: m, rfl⟩
        | zero => rw [map_zero, Submodule.coe_zero]; exact zero_mem _
        | add _ _ _ _ ha hb => rw [map_add, Submodule.coe_add]; exact add_mem ha hb
        | smul c _ _ ha => rw [map_smul, Submodule.coe_smul]; exact Submodule.smul_mem _ c ha
      exact hsub (S.gpctRun l S.Ω) ih
    exact add_mem (hstep false) (hstep true)

private theorem dense_combH {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H) : DenseRange S.gpctCombH := by
  have h := S.cyclic_homog
  rw [← Finsupp.range_linearCombination] at h
  exact h

private theorem norm_combReflH {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (x : List S.gpctHomogPair →₀ ℂ) : ‖S.gpctCombReflH x‖ = ‖S.gpctCombH x‖ := by
  have hg : ∀ l m, ⟪S.gpctReflWordH l, S.gpctReflWordH m⟫_ℂ = ⟪(S.gpctRunH m S.Ω : H),
    S.gpctRunH l S.Ω⟫_ℂ :=
    S.gram_graded
  have h : ⟪S.gpctCombReflH x, S.gpctCombReflH x⟫_ℂ = ⟪S.gpctCombH x, S.gpctCombH x⟫_ℂ := by
    change ⟪x.sum fun l c => conj c • S.gpctReflWordH l, x.sum fun l c =>
      conj c • S.gpctReflWordH l⟫_ℂ =
      ⟪x.sum fun l c => c • (S.gpctRunH l S.Ω : H), x.sum fun l c => c • (S.gpctRunH l S.Ω : H)⟫_ℂ
    simp only [Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hg]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    simp only [Complex.conj_conj]
    ring
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h1 : ‖S.gpctCombReflH x‖ ^ 2 = ‖S.gpctCombH x‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1

private def gpctTheta {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H) : H →ₛₗᵢ[starRingEnd ℂ] H :=
  S.gpctCombReflH.extendOfIsometry (e := S.gpctCombH) S.dense_combH S.norm_combReflH

private theorem Θ_runH {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H) (l : List S.gpctHomogPair) :
    S.gpctTheta (S.gpctRunH l S.Ω) = S.gpctRunH (l.map S.gpctRflH) S.Ω := by
  have h1 : S.gpctCombH (Finsupp.single l 1) = S.gpctRunH l S.Ω := by
    rw [gpctCombH, Finsupp.linearCombination_single, one_smul]
  have h2 : S.gpctCombReflH (Finsupp.single l 1) = S.gpctRunH (l.map S.gpctRflH) S.Ω := by
    change (Finsupp.single l 1).sum (fun l c => conj c • S.gpctReflWordH l) = S.gpctReflWordH l
    rw [Finsupp.sum_single_index (by rw [map_zero, zero_smul]), map_one, one_smul]
  rw [← h1, ← h2]
  exact LinearMap.extendOfIsometry_eq _ S.dense_combH S.norm_combReflH _

private theorem ext_wordsH {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    {A B : H → H} (hA : Continuous A) (hB : Continuous B) {σ : ℂ →+* ℂ}
    (hA1 : ∀ x y, A (x + y) = A x + A y) (hA2 : ∀ (c : ℂ) x, A (c • x) = σ c • A x)
    (hB1 : ∀ x y, B (x + y) = B x + B y) (hB2 : ∀ (c : ℂ) x, B (c • x) = σ c • B x)
    (h : ∀ l, A (S.gpctRunH l S.Ω) = B (S.gpctRunH l S.Ω)) (x : H) : A x = B x := by
  refine congrFun (Continuous.ext_on S.cyclic_homog hA hB fun y hy => ?_) x
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, rfl⟩ := hy
    exact h l
  | zero =>
    have h1 := hA2 0 0
    have h2 := hB2 0 0
    rw [zero_smul, map_zero, zero_smul] at h1 h2
    rw [h1, h2]
  | add a b _ _ ha hb => rw [hA1, hB1, ha, hb]
  | smul c a _ ha => rw [hA2, hB2, ha]

private theorem Θ_Θ {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (x : H) : S.gpctTheta (S.gpctTheta x) = S.U (PCT.lz (-1)) x := by
  refine S.ext_wordsH (A := fun x => S.gpctTheta (S.gpctTheta x)) (B := S.U (PCT.lz (-1))) (σ :=
    RingHom.id ℂ)
    (S.gpctTheta.continuous.comp S.gpctTheta.continuous) (S.U _).continuous (fun x y => by simp only
      [map_add])
    (fun c x => by simp only [LinearIsometry.map_smulₛₗ, Complex.conj_conj, RingHom.id_apply])
    (fun x y => map_add _ x y) (fun c x => map_smul _ c x) (fun l => ?_) x
  rw [Θ_runH, Θ_runH, gpctRunH, gpctRunH, U_run, List.map_map, List.map_map, List.map_map]
  congr 2
  refine List.map_congr_left fun q _ => ?_
  change (S.gpctRflH (S.gpctRflH q)).val.2 = (S.ρ (-1) q.val.2.1, GNS.actOne (PCT.lz
    (-1)) q.val.2.2)
  rw [S.rflH_rflH q, actOne_lz_neg_one]

private theorem inner_Θ {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H)
    (x y : H) : ⟪S.gpctTheta x, S.gpctTheta y⟫_ℂ = ⟪y, x⟫_ℂ := by
  have h1 : ∀ l y, ⟪S.gpctTheta (S.gpctRunH l S.Ω), S.gpctTheta y⟫_ℂ = ⟪y, (S.gpctRunH l S.Ω : H)⟫_ℂ
    := fun l y => by
    have h2 : ∀ y ∈ Submodule.span ℂ (Set.range fun l : List S.gpctHomogPair => (S.gpctRunH l S.Ω
      : H)),
        ⟪S.gpctTheta (S.gpctRunH l S.Ω), S.gpctTheta y⟫_ℂ = ⟪y, (S.gpctRunH l S.Ω : H)⟫_ℂ := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨m, rfl⟩ := hy
        simp only [Θ_runH]
        exact S.gram_graded l m
      | zero => rw [map_zero, inner_zero_left, inner_zero_right]
      | add a b _ _ ha hb => rw [map_add, inner_add_right, inner_add_left, ha, hb]
      | smul c a _ ha =>
        rw [LinearIsometry.map_smulₛₗ, inner_smul_right, inner_smul_left, ha]
    have hc := S.gpctTheta.continuous
    exact congrFun (Continuous.ext_on S.cyclic_homog (by fun_prop) (by fun_prop) h2) y
  have h2 : ∀ x ∈ Submodule.span ℂ (Set.range fun l : List S.gpctHomogPair => (S.gpctRunH l S.Ω
    : H)),
      ⟪S.gpctTheta x, S.gpctTheta y⟫_ℂ = ⟪y, x⟫_ℂ := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      exact h1 l y
    | zero => rw [map_zero, inner_zero_left, inner_zero_right]
    | add a b _ _ ha hb => rw [map_add, inner_add_right, inner_add_left, ha, hb]
    | smul c a _ ha =>
      rw [LinearIsometry.map_smulₛₗ, inner_smul_right, inner_smul_left, ha, Complex.conj_conj]
  have hc := S.gpctTheta.continuous
  exact congrFun (Continuous.ext_on S.cyclic_homog (by fun_prop) (by fun_prop) h2) x

private theorem Θ_U {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H) (g : PoincareCover) (x : H) :
    S.gpctTheta (S.U g x) = S.U (PCT.Sys.negate g) (S.gpctTheta x) := by
  refine S.ext_wordsH (A := fun x => S.gpctTheta (S.U g x)) (B := fun x => S.U (PCT.Sys.negate g)
    (S.gpctTheta x))
    (σ := starRingEnd ℂ) (S.gpctTheta.continuous.comp (S.U g).continuous)
    ((S.U _).continuous.comp S.gpctTheta.continuous) (fun x y => by simp only [map_add])
    (fun c x => by simp only [LinearIsometry.map_smulₛₗ, map_smul])
    (fun x y => by simp only [map_add])
    (fun c x => by simp only [LinearIsometry.map_smulₛₗ, map_smul]) (fun l => ?_) x
  let gl : List S.gpctHomogPair :=
    l.map fun q => ⟨(q.val.1, S.ρ g.2 q.val.2.1, GNS.actOne g q.val.2.2),
      S.ρ_homog g.2 q.val.1 q.val.2.1 q.property⟩
  have hgl : S.U g (S.gpctRunH l S.Ω) = S.gpctRunH gl S.Ω := by
    rw [gpctRunH, gpctRunH, U_run]
    simp [gl, List.map_map, Function.comp_def]
  rw [hgl, Θ_runH, Θ_runH, gpctRunH, gpctRunH, U_run, List.map_map, List.map_map, List.map_map,
    List.map_map]
  congr 2
  refine List.map_congr_left fun q _ => ?_
  refine Prod.ext ?_ (PCT.Sys.neg1_act g q.val.2.2)
  change fermiPhase q.val.1 • S.gpctPct (S.star (S.ρ g.2 q.val.2.1)) =
    S.ρ g.2 (fermiPhase q.val.1 • S.gpctPct (S.star q.val.2.1))
  rw [S.star_rho, S.pct_rho, map_smul]

private theorem Θ_fieldH {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : GradedSys ι H) {x : S.D}
    (hx : x ∈ Submodule.span ℂ (Set.range fun l : List S.gpctHomogPair => S.gpctRunH l S.Ω)) :
    ∃ y ∈ Submodule.span ℂ (Set.range fun l : List S.gpctHomogPair => S.gpctRunH l S.Ω), (y : H) =
      S.gpctTheta x ∧
      ∀ (q : S.gpctHomogPair), S.gpctTheta (S.φ q.val.2.1 q.val.2.2 x) =
        fermiPhase q.val.1 • (S.φ (S.gpctPct (S.star q.val.2.1)) (PCT.neg1 q.val.2.2.conj) y : H) :=
          by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    refine ⟨S.gpctRunH (l.map S.gpctRflH) S.Ω, Submodule.subset_span ⟨l.map S.gpctRflH, rfl⟩,
      (S.Θ_runH l).symm, fun q => ?_⟩
    have h := S.Θ_runH (q :: l)
    change S.gpctTheta (S.φ q.val.2.1 q.val.2.2 (S.gpctRunH l S.Ω)) =
      (S.φ (fermiPhase q.val.1 • S.gpctPct (S.star q.val.2.1)) (PCT.neg1 q.val.2.2.conj)
        (S.gpctRunH (l.map S.gpctRflH) S.Ω) : H) at h
    rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, Submodule.coe_smul] at h
    exact h
  | zero =>
    exact ⟨0, zero_mem _, (map_zero S.gpctTheta).symm, fun q => by
      rw [map_zero, map_zero, Submodule.coe_zero, map_zero, smul_zero]⟩
  | add a b _ _ ha hb =>
    obtain ⟨y, h0, h1, h2⟩ := ha
    obtain ⟨z, h3, h4, h5⟩ := hb
    refine ⟨y + z, add_mem h0 h3, ?_, fun q => ?_⟩
    · rw [Submodule.coe_add, Submodule.coe_add, map_add, h1, h4]
    · rw [map_add, map_add, Submodule.coe_add, Submodule.coe_add, map_add, smul_add, h2, h5]
  | smul c a _ ha =>
    obtain ⟨y, h0, h1, h2⟩ := ha
    refine ⟨conj c • y, Submodule.smul_mem _ _ h0, ?_, fun q => ?_⟩
    · rw [Submodule.coe_smul, Submodule.coe_smul, LinearIsometry.map_smulₛₗ, h1]
    · rw [map_smul, map_smul, Submodule.coe_smul, Submodule.coe_smul,
        LinearIsometry.map_smulₛₗ, h2, smul_comm]

end GradedSys

private theorem graded_spectral_theory (qft : GradedWightmanTheory FI H) (x y : H)
    (χ : 𝓢(Gap.Pt, ℂ)) (hχ : ∀ p ∈ forwardLightCone, χ p = 0) :
    ∫ a, CommutingGroups.hat χ a * ⟪x, qft.poincareRep (GNS.shift a) y⟫_ℂ = 0 := by
  choose G hG h1 h2 using qft.translations_generated
  have hgen : qft.energyMomentumOp = fun μ => (G μ).generator :=
    funext fun μ => UnboundedOperator.ext (Subset.antisymm (h1 μ) (h2 μ))
  obtain ⟨J, hJ⟩ := PCT.joint_congr hgen qft.momentum_selfAdjoint
    (fun μ => stones_theorem_reverse (G μ)) qft.jointSpectralMeasure
  have hadd : ∀ a b : Gap.Pt, qft.poincareRep (GNS.shift (a + b)) =
      qft.poincareRep (GNS.shift a) * qft.poincareRep (GNS.shift b) := fun a b => by
    rw [GNS.WightmanData.translation_add, qft.poincareRep_mul]
  have ht : ∀ a : Gap.Pt, CommutingGroups.translate G a = qft.poincareRep (GNS.shift a) := by
    intro a
    have h : ∀ μ, ((G μ).U (a μ)).toClm = qft.poincareRep (GNS.shift (Pi.single μ (a μ))) :=
      fun μ => hG μ (a μ)
    rw [CommutingGroups.translate, h, h, h, h, ← hadd, ← hadd, ← hadd]
    congr 2
    conv_rhs => rw [← Finset.univ_sum_single a, Fin.sum_univ_four]
  have h := PCT.spectral_offdiag (G := G) χ (PCT.spectral_diag J (fun S hS hSC => by
    rw [hJ]
    exact qft.spectralCondition S hS hSC) Gap.isClosed_closedCone.measurableSet χ hχ) x y
  simpa only [ht] using h

private theorem graded_dom_ext {qft : GradedWightmanTheory FI H} {x y : qft.commonDomain}
    (h : ∀ ψ : qft.commonDomain, ⟪(ψ : H), x⟫_ℂ = ⟪(ψ : H), y⟫_ℂ) : x = y := by
  have h1 := h (x - y)
  rw [← sub_eq_zero, ← inner_sub_right] at h1
  exact sub_eq_zero.mp (Subtype.ext (inner_self_eq_zero.mp h1))

private theorem graded_field_add {qft : GradedWightmanTheory FI H}
    (hF : GradedHermitianCyclicFields qft) (α : FI) (f g : SchwartzSpace4) :
    qft.fieldMap α (f + g) = qft.fieldMap α f + qft.fieldMap α g :=
  LinearMap.ext fun χ => graded_dom_ext fun ψ => by
    obtain ⟨T, hT⟩ := hF.tempered α ψ χ
    change _ = ⟪(ψ : H), (qft.fieldMap α f χ : H) + qft.fieldMap α g χ⟫_ℂ
    rw [inner_add_right, ← hT, ← hT, ← hT, map_add]

private theorem graded_field_smul {qft : GradedWightmanTheory FI H}
    (hF : GradedHermitianCyclicFields qft) (α : FI) (c : ℝ) (f : SchwartzSpace4) :
    qft.fieldMap α (c • f) = (c : ℂ) • qft.fieldMap α f :=
  LinearMap.ext fun χ => graded_dom_ext fun ψ => by
    obtain ⟨T, hT⟩ := hF.tempered α ψ χ
    change _ = ⟪(ψ : H), (c : ℂ) • (qft.fieldMap α f χ : H)⟫_ℂ
    rw [inner_smul_right, ← hT, ← hT, map_smul, Complex.real_smul]

private theorem graded_field_zero {qft : GradedWightmanTheory FI H}
    (hF : GradedHermitianCyclicFields qft) (α : FI) : qft.fieldMap α 0 = 0 := by
  have h := graded_field_smul hF α 0 0
  rwa [zero_smul, Complex.ofReal_zero, zero_smul] at h

private def gFieldC {qft : GradedWightmanTheory FI H} (hF : GradedHermitianCyclicFields qft)
    (α : FI) : 𝓢(Gap.Pt, ℂ) →ₗ[ℂ] qft.commonDomain →ₗ[ℂ] qft.commonDomain where
  toFun f := qft.fieldMap α (PCT.reTest f) + Complex.I • qft.fieldMap α (PCT.imTest f)
  map_add' f g := by
    rw [map_add, map_add, graded_field_add hF, graded_field_add hF]
    module
  map_smul' c f := by
    rw [PCT.reTest_smul, PCT.imTest_smul, sub_eq_add_neg, ← neg_smul, graded_field_add hF,
      graded_field_add hF, graded_field_smul hF, graded_field_smul hF, graded_field_smul hF,
      graded_field_smul hF, RingHom.id_apply]
    have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
    have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
    generalize c.re = a at hc ⊢
    generalize c.im = b at hc ⊢
    subst hc
    push_cast
    match_scalars
    · ring
    · linear_combination (-(b : ℂ)) * hi

private theorem gFieldC_toPt {qft : GradedWightmanTheory FI H}
    (hF : GradedHermitianCyclicFields qft) (α : FI) (f : SchwartzSpace4) :
    gFieldC hF α (GNS.toPt f) = qft.fieldMap α f :=
  LinearMap.ext fun x => by
    change qft.fieldMap α (PCT.reTest (GNS.toPt f)) x +
      Complex.I • qft.fieldMap α (PCT.imTest (GNS.toPt f)) x = _
    rw [PCT.reTest_toPt, PCT.imTest_toPt, graded_field_zero hF, LinearMap.zero_apply, smul_zero,
      add_zero]

private theorem gFieldC_adj {qft : GradedWightmanTheory FI H}
    (hF : GradedHermitianCyclicFields qft) (α : FI) (f : 𝓢(Gap.Pt, ℂ))
    (ψ χ : qft.commonDomain) :
    ⟪(gFieldC hF α f ψ : H), χ⟫_ℂ = ⟪(ψ : H), gFieldC hF (hF.starIndex α) f.conj χ⟫_ℂ := by
  have hn : qft.fieldMap (hF.starIndex α) (PCT.imTest f.conj) =
      -qft.fieldMap (hF.starIndex α) (PCT.imTest f) := by
    rw [PCT.imTest_conj, ← neg_one_smul ℝ, graded_field_smul hF, Complex.ofReal_neg,
      Complex.ofReal_one, neg_one_smul]
  change ⟪(qft.fieldMap α (PCT.reTest f) ψ : H) +
      Complex.I • (qft.fieldMap α (PCT.imTest f) ψ : H), χ⟫_ℂ =
    ⟪(ψ : H), (qft.fieldMap (hF.starIndex α) (PCT.reTest f.conj) χ : H) +
      Complex.I • (qft.fieldMap (hF.starIndex α) (PCT.imTest f.conj) χ : H)⟫_ℂ
  rw [hn, PCT.reTest_conj]
  change ⟪(qft.fieldMap α (PCT.reTest f) ψ : H) +
      Complex.I • (qft.fieldMap α (PCT.imTest f) ψ : H), χ⟫_ℂ =
    ⟪(ψ : H), (qft.fieldMap (hF.starIndex α) (PCT.reTest f) χ : H) +
      Complex.I • (-(qft.fieldMap (hF.starIndex α) (PCT.imTest f) χ : H))⟫_ℂ
  rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_neg_right,
    hF.hermitian, hF.hermitian, Complex.conj_I]
  ring

private theorem gFieldC_cont {qft : GradedWightmanTheory FI H}
    (hF : GradedHermitianCyclicFields qft) (α : FI) (ψ χ : qft.commonDomain) :
    Continuous fun f => ⟪(ψ : H), gFieldC hF α f χ⟫_ℂ := by
  obtain ⟨T, hT⟩ := hF.tempered α ψ χ
  have h : (fun f => ⟪(ψ : H), gFieldC hF α f χ⟫_ℂ) =
      fun f => T (PCT.reTest f) + Complex.I * T (PCT.imTest f) := funext fun f => by
    change ⟪(ψ : H), (qft.fieldMap α (PCT.reTest f) χ : H) +
      Complex.I • (qft.fieldMap α (PCT.imTest f) χ : H)⟫_ℂ = _
    rw [inner_add_right, inner_smul_right, hT, hT]
  rw [h]
  fun_prop

private theorem gFieldC_cov {qft : GradedWightmanTheory FI H}
    (hF : GradedHermitianCyclicFields qft) (g : PoincareCover) (α : FI) (f : 𝓢(Gap.Pt, ℂ))
    (x : qft.commonDomain) :
    qft.poincareRep g (gFieldC hF α f x) = ∑ β, qft.spinRep g.2 α β •
      (gFieldC hF β (GNS.actOne g f) ⟨qft.poincareRep g x, qft.poincareRep_domain g x⟩ : H) := by
  change qft.poincareRep g ((qft.fieldMap α (PCT.reTest f) x : H) +
    Complex.I • (qft.fieldMap α (PCT.imTest f) x : H)) = _
  rw [map_add, map_smul, qft.covariance, qft.covariance, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  change _ = _ • ((qft.fieldMap β (PCT.reTest (GNS.actOne g f)) _ : H) +
    Complex.I • (qft.fieldMap β (PCT.imTest (GNS.actOne g f)) _ : H))
  rw [PCT.reTest_actOne, PCT.imTest_actOne, smul_add, smul_comm Complex.I]

private theorem gFieldC_local {qft : GradedWightmanTheory FI H}
    (hF : GradedHermitianCyclicFields qft) (α β : FI) (f h : 𝓢(Gap.Pt, ℂ))
    (hs : ∀ x y, f x ≠ 0 → h y ≠ 0 → GNS.Spacelike x y) (x : qft.commonDomain) :
    gFieldC hF α f (gFieldC hF β h x) =
      gradedLocalitySign (qft.isFermi α) (qft.isFermi β) • gFieldC hF β h (gFieldC hF α f x) := by
  have key : ∀ u v : SchwartzSpace4, (∀ x, u x ≠ 0 → f x.ofLp ≠ 0) →
      (∀ x, v x ≠ 0 → h x.ofLp ≠ 0) → ∀ x, qft.fieldMap α u (qft.fieldMap β v x) =
        gradedLocalitySign (qft.isFermi α) (qft.isFermi β) •
          qft.fieldMap β v (qft.fieldMap α u x) :=
    fun u v hu hv => qft.gradedLocality α β u v fun x y hx hy => hs _ _ (hu x hx) (hv y hy)
  have hr : ∀ (f : 𝓢(Gap.Pt, ℂ)) x, PCT.reTest f x ≠ 0 → f x.ofLp ≠ 0 := fun f x hx h0 =>
    hx (by rw [PCT.reTest_apply, h0, Complex.zero_re])
  have hi : ∀ (f : 𝓢(Gap.Pt, ℂ)) x, PCT.imTest f x ≠ 0 → f x.ofLp ≠ 0 := fun f x hx h0 =>
    hx (by rw [PCT.imTest_apply, h0, Complex.zero_im])
  simp only [gFieldC, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.smul_apply,
    map_add, map_smul]
  rw [key _ _ (hr f) (hr h), key _ _ (hi f) (hr h), key _ _ (hr f) (hi h), key _ _ (hi f) (hi h)]
  module

private def gFieldV {qft : GradedWightmanTheory FI H} (hF : GradedHermitianCyclicFields qft) :
    PCT.Vec FI →ₗ[ℂ] 𝓢(Gap.Pt, ℂ) →ₗ[ℂ] qft.commonDomain →ₗ[ℂ] qft.commonDomain :=
  Fintype.linearCombination ℂ (gFieldC hF)

private theorem gFieldV_apply {qft : GradedWightmanTheory FI H}
    (hF : GradedHermitianCyclicFields qft) (v : PCT.Vec FI) (f : 𝓢(Gap.Pt, ℂ))
    (x : qft.commonDomain) : gFieldV hF v f x = ∑ α, v α • gFieldC hF α f x := by
  rw [gFieldV, Fintype.linearCombination_apply, LinearMap.sum_apply, LinearMap.sum_apply]
  rfl

private theorem gFieldV_coe {qft : GradedWightmanTheory FI H}
    (hF : GradedHermitianCyclicFields qft) (v : PCT.Vec FI) (f : 𝓢(Gap.Pt, ℂ))
    (x : qft.commonDomain) : (gFieldV hF v f x : H) = ∑ α, v α • (gFieldC hF α f x : H) := by
  rw [gFieldV_apply, Submodule.coe_sum]
  rfl

private theorem gFieldV_single {qft : GradedWightmanTheory FI H}
    (hF : GradedHermitianCyclicFields qft) (α : FI) :
    gFieldV hF (Pi.single α 1) = gFieldC hF α := by
  rw [gFieldV, Fintype.linearCombination_apply_single, one_smul]

private theorem gFieldV_cont {qft : GradedWightmanTheory FI H}
    (hF : GradedHermitianCyclicFields qft) (v : PCT.Vec FI) (ψ χ : qft.commonDomain) :
    Continuous fun f => ⟪(ψ : H), gFieldV hF v f χ⟫_ℂ := by
  simp only [gFieldV_coe, inner_sum, inner_smul_right]
  exact continuous_finsetSum _ fun α _ => (gFieldC_cont hF α ψ χ).const_mul (v α)

private def gCoStar {qft : GradedWightmanTheory FI H} (hF : GradedHermitianCyclicFields qft)
    (v : PCT.Vec FI) : PCT.Vec FI := fun β => conj (v (hF.starIndex β))

private theorem gCoStar_homog {qft : GradedWightmanTheory FI H}
    (hF : GradedHermitianCyclicFields qft) {p : Bool} {v : PCT.Vec FI}
    (hv : IsHomog qft.isFermi p v) : IsHomog qft.isFermi p (gCoStar hF v) := fun β hβ => by
  change conj (v (hF.starIndex β)) = 0
  rw [hv (hF.starIndex β) (by rw [hF.starIndex_grading]; exact hβ), map_zero]

private theorem gFieldV_adj {qft : GradedWightmanTheory FI H}
    (hF : GradedHermitianCyclicFields qft) (v : PCT.Vec FI) (f : 𝓢(Gap.Pt, ℂ))
    (ψ χ : qft.commonDomain) :
    ⟪(gFieldV hF v f ψ : H), χ⟫_ℂ = ⟪(ψ : H), gFieldV hF (gCoStar hF v) f.conj χ⟫_ℂ := by
  rw [gFieldV_coe, gFieldV_coe, sum_inner, inner_sum,
    ← Equiv.sum_comp (hF.starIndex_involutive.toPerm _)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [inner_smul_left, inner_smul_right, gFieldC_adj]
  change conj (v (hF.starIndex α)) *
    ⟪_, (gFieldC hF (hF.starIndex (hF.starIndex α)) _ _ : H)⟫_ℂ = _
  rw [hF.starIndex_involutive α]
  rfl

private theorem gFieldV_cov {qft : GradedWightmanTheory FI H}
    (hF : GradedHermitianCyclicFields qft) (g : PoincareCover) (v : PCT.Vec FI)
    (f : 𝓢(Gap.Pt, ℂ)) (x : qft.commonDomain) :
    qft.poincareRep g (gFieldV hF v f x) =
      gFieldV hF (Matrix.vecMul v (Matrix.of (qft.spinRep g.2))) (GNS.actOne g f)
        ⟨qft.poincareRep g x, qft.poincareRep_domain g x⟩ := by
  rw [gFieldV_coe, gFieldV_coe, map_sum]
  simp only [map_smul, gFieldC_cov, Finset.smul_sum, Matrix.vecMul, dotProduct, Finset.sum_smul,
    smul_smul, Matrix.of_apply]
  exact Finset.sum_comm

private theorem gFieldV_local {qft : GradedWightmanTheory FI H}
    (hF : GradedHermitianCyclicFields qft) {p q : Bool} {v w : PCT.Vec FI}
    (hv : IsHomog qft.isFermi p v) (hw : IsHomog qft.isFermi q w) (f h : 𝓢(Gap.Pt, ℂ))
    (hs : ∀ x y, f x ≠ 0 → h y ≠ 0 → GNS.Spacelike x y) (x : qft.commonDomain) :
    gFieldV hF v f (gFieldV hF w h x) =
      gradedLocalitySign p q • gFieldV hF w h (gFieldV hF v f x) := by
  simp only [gFieldV_apply, map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  by_cases hα : qft.isFermi α = p
  · by_cases hβ : qft.isFermi β = q
    · rw [gFieldC_local hF α β f h hs, hα, hβ]
      module
    · simp [hw β hβ]
  · simp [hv α hα]

private def gRotV (qft : GradedWightmanTheory FI H) (A : SL2C) : PCT.Vec FI →ₗ[ℂ] PCT.Vec FI :=
  Matrix.vecMulLinear (Matrix.of (qft.spinRep A))

private theorem gRotV_homog (qft : GradedWightmanTheory FI H) (A : SL2C) {p : Bool}
    {v : PCT.Vec FI} (hv : IsHomog qft.isFermi p v) :
    IsHomog qft.isFermi p (gRotV qft A v) := fun β hβ => by
  change ∑ α, v α * qft.spinRep A α β = 0
  refine Finset.sum_eq_zero fun α _ => ?_
  by_cases hα : qft.isFermi α = p
  · rw [qft.spinRep_grading A α β (by rw [hα]; exact hβ.symm), mul_zero]
  · rw [hv α hα, zero_mul]

private theorem complexBoost_vecMul_homog {qft : GradedWightmanTheory FI H}
    (hF : GradedHermitianCyclicFields qft) (s : ℂ) {p : Bool} {v : PCT.Vec FI}
    (hv : IsHomog qft.isFermi p v) :
    IsHomog qft.isFermi p (Matrix.vecMul v (hF.complexBoost s)) := fun β hβ => by
  change ∑ α, v α * hF.complexBoost s α β = 0
  refine Finset.sum_eq_zero fun α _ => ?_
  by_cases hα : qft.isFermi α = p
  · rw [hF.complexBoost_grading (by rw [hα]; exact hβ.symm), mul_zero]
  · rw [hv α hα, zero_mul]

private theorem graded_exists_rep (qft : GradedWightmanTheory FI H) (g : PoincareCover)
    (x : qft.commonDomain) :
    ∃ y : qft.commonDomain, (⟨qft.poincareRep g y, qft.poincareRep_domain g y⟩ :
      qft.commonDomain) = x :=
  ⟨⟨qft.poincareRep g⁻¹ x, qft.poincareRep_domain _ x⟩, Subtype.ext (by
    change (qft.poincareRep g * qft.poincareRep g⁻¹) (x : H) = x
    rw [← qft.poincareRep_mul, mul_inv_cancel, qft.poincareRep_one]
    rfl)⟩

private theorem gFieldV_ext {qft : GradedWightmanTheory FI H}
    (hF : GradedHermitianCyclicFields qft) (g : PoincareCover) {u w : PCT.Vec FI}
    (h : ∀ f (x : qft.commonDomain),
      gFieldV hF u (GNS.actOne g f) ⟨qft.poincareRep g x, qft.poincareRep_domain g x⟩ =
        gFieldV hF w (GNS.actOne g f) ⟨qft.poincareRep g x, qft.poincareRep_domain g x⟩) :
    gFieldV hF u = gFieldV hF w := by
  refine LinearMap.ext fun f => LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := graded_exists_rep qft g x
  have := h (GNS.actOne g⁻¹ f) y
  rwa [PCT.actOne_inv] at this

private theorem gRotV_congr {qft : GradedWightmanTheory FI H}
    (hF : GradedHermitianCyclicFields qft) (A : SL2C) {u w : PCT.Vec FI}
    (h : gFieldV hF u = gFieldV hF w) :
    gFieldV hF (gRotV qft A u) = gFieldV hF (gRotV qft A w) := by
  refine gFieldV_ext hF (PCT.lz A) fun f x => Subtype.ext ?_
  have h1 := gFieldV_cov hF (PCT.lz A) u f x
  rw [h, gFieldV_cov] at h1
  exact h1.symm

private theorem gRotV_mul {qft : GradedWightmanTheory FI H}
    (hF : GradedHermitianCyclicFields qft) (A B : SL2C) (v : PCT.Vec FI) :
    gFieldV hF (gRotV qft (A * B) v) = gFieldV hF (gRotV qft A (gRotV qft B v)) := by
  have hl : PCT.lz A * PCT.lz B = PCT.lz (A * B) := by
    refine Prod.ext ?_ rfl
    change (0 : Gap.Pt) + lorentzAction (sl2c_to_lorentz A) 0 = 0
    rw [lorentzAction, Matrix.mulVec_zero, add_zero]
  have hU : ∀ x : H, qft.poincareRep (PCT.lz (A * B)) x =
      qft.poincareRep (PCT.lz A) (qft.poincareRep (PCT.lz B) x) := fun x => by
    rw [← hl, qft.poincareRep_mul]
    rfl
  refine gFieldV_ext hF (PCT.lz (A * B)) fun f x => Subtype.ext ?_
  have h1 := gFieldV_cov hF (PCT.lz (A * B)) v f x
  have h2 := gFieldV_cov hF (PCT.lz A) (gRotV qft B v) (GNS.actOne (PCT.lz B) f)
    ⟨qft.poincareRep (PCT.lz B) x, qft.poincareRep_domain _ x⟩
  have h3 := gFieldV_cov hF (PCT.lz B) v f x
  have h4 : GNS.actOne (PCT.lz A) (GNS.actOne (PCT.lz B) f) =
      GNS.actOne (PCT.lz (A * B)) f := SchwartzMap.ext fun y => by
    rw [GNS.actOne_apply, GNS.actOne_apply, GNS.actOne_apply, ← hl, GNS.actPt_mul]
  have h5 : (⟨qft.poincareRep (PCT.lz (A * B)) x, qft.poincareRep_domain _ x⟩ :
      qft.commonDomain) =
      ⟨qft.poincareRep (PCT.lz A) (qft.poincareRep (PCT.lz B) x), qft.poincareRep_domain _
        ⟨qft.poincareRep (PCT.lz B) x, qft.poincareRep_domain _ x⟩⟩ := Subtype.ext (hU x)
  refine h1.symm.trans ((hU _).trans ?_)
  rw [h3, h5, ← h4]
  exact h2

private theorem gRotV_one {qft : GradedWightmanTheory FI H}
    (hF : GradedHermitianCyclicFields qft) (v : PCT.Vec FI) :
    gFieldV hF (gRotV qft 1 v) = gFieldV hF v := by
  have hl : (PCT.lz 1 : PoincareCover) = 1 := rfl
  refine gFieldV_ext hF (PCT.lz 1) fun f x => Subtype.ext ?_
  have h1 := gFieldV_cov hF (PCT.lz 1) v f x
  have h2 : GNS.actOne (PCT.lz 1) f = f := SchwartzMap.ext fun y => by
    rw [GNS.actOne_apply, hl, GNS.actPt_one]
  have h3 : (⟨qft.poincareRep (PCT.lz 1) x, qft.poincareRep_domain _ x⟩ : qft.commonDomain) = x :=
    Subtype.ext (by
      change qft.poincareRep (PCT.lz 1) (x : H) = x
      rw [hl, qft.poincareRep_one]
      rfl)
  have h4 : qft.poincareRep (PCT.lz 1) (gFieldV hF v f x : H) = gFieldV hF v f x := by
    rw [hl, qft.poincareRep_one]
    rfl
  rw [h4, h2, h3] at h1
  rw [h2, h3]
  exact h1.symm

private theorem gCoStar_congr {qft : GradedWightmanTheory FI H}
    (hF : GradedHermitianCyclicFields qft) {u w : PCT.Vec FI} (h : gFieldV hF u = gFieldV hF w) :
    gFieldV hF (gCoStar hF u) = gFieldV hF (gCoStar hF w) := by
  refine LinearMap.ext fun f => LinearMap.ext fun χ => graded_dom_ext fun ψ => ?_
  have h1 := gFieldV_adj hF u f.conj ψ χ
  rw [h, gFieldV_adj, PCT.conj_conj'] at h1
  exact h1.symm

private theorem gCoStar_gCoStar {qft : GradedWightmanTheory FI H}
    (hF : GradedHermitianCyclicFields qft) (v : PCT.Vec FI) :
    gCoStar hF (gCoStar hF v) = v := funext fun β => by
  change conj (conj (v (hF.starIndex (hF.starIndex β)))) = v β
  rw [Complex.conj_conj, hF.starIndex_involutive]

private def gCStar {qft : GradedWightmanTheory FI H} (hF : GradedHermitianCyclicFields qft) :
    PCT.Vec FI →ₛₗ[starRingEnd ℂ] PCT.Vec FI where
  toFun := gCoStar hF
  map_add' _ _ := funext fun _ => map_add conj _ _
  map_smul' _ _ := funext fun _ => map_mul conj _ _

set_option genInjectivity false in
set_option genSizeOfSpec false in
private structure GradedSplit {qft : GradedWightmanTheory FI H}
    (hF : GradedHermitianCyclicFields qft) (nB nF : ℕ) where
  π : PCT.Vec FI →ₗ[ℂ] PCT.Vec (Fin nB ⊕ Fin nF)
  σ : PCT.Vec (Fin nB ⊕ Fin nF) →ₗ[ℂ] PCT.Vec FI
  πσ : ∀ v, π (σ v) = v
  π_homog : ∀ p v, IsHomog qft.isFermi p v →
    IsHomog (Sum.elim (fun _ => false) (fun _ => true)) p (π v)
  σ_homog : ∀ p v, IsHomog (Sum.elim (fun _ => false) (fun _ => true)) p v →
    IsHomog qft.isFermi p (σ v)
  ker_homog : ∀ p v, IsHomog qft.isFermi p v → (π v = 0 ↔ gFieldV hF v = 0)

private theorem exists_gradedSplit {qft : GradedWightmanTheory FI H}
    (hF : GradedHermitianCyclicFields qft) :
    ∃ (nB nF : ℕ), Nonempty (GradedSplit hF nB nF) := by
  let extB : PCT.Vec {α : FI // qft.isFermi α = false} →ₗ[ℂ] PCT.Vec FI :=
    { toFun := fun v α => if h : qft.isFermi α = false then v ⟨α, h⟩ else 0
      map_add' := fun u v => funext fun α => by
        by_cases h : qft.isFermi α = false <;> simp [h]
      map_smul' := fun c v => funext fun α => by
        by_cases h : qft.isFermi α = false <;> simp [h] }
  let extF : PCT.Vec {α : FI // qft.isFermi α = true} →ₗ[ℂ] PCT.Vec FI :=
    { toFun := fun v α => if h : qft.isFermi α = true then v ⟨α, h⟩ else 0
      map_add' := fun u v => funext fun α => by
        by_cases h : qft.isFermi α = true <;> simp [h]
      map_smul' := fun c v => funext fun α => by
        by_cases h : qft.isFermi α = true <;> simp [h] }
  obtain ⟨nB, πB, σB, hπσB, hkerB⟩ := PCT.exists_split (gFieldV hF ∘ₗ extB)
  obtain ⟨nF, πF, σF, hπσF, hkerF⟩ := PCT.exists_split (gFieldV hF ∘ₗ extF)
  let π : PCT.Vec FI →ₗ[ℂ] PCT.Vec (Fin nB ⊕ Fin nF) :=
    { toFun := fun v => Sum.elim (πB fun a => v a.val) (πF fun a => v a.val)
      map_add' := fun u v => funext fun i => by
        cases i with
        | inl i =>
          change πB ((fun a => u a.val) + fun a => v a.val) i = _
          rw [map_add]; rfl
        | inr j =>
          change πF ((fun a => u a.val) + fun a => v a.val) j = _
          rw [map_add]; rfl
      map_smul' := fun c v => funext fun i => by
        cases i with
        | inl i =>
          change πB (c • fun a => v a.val) i = _
          rw [map_smul]; rfl
        | inr j =>
          change πF (c • fun a => v a.val) j = _
          rw [map_smul]; rfl }
  let σ : PCT.Vec (Fin nB ⊕ Fin nF) →ₗ[ℂ] PCT.Vec FI :=
    { toFun := fun w => extB (σB fun i => w (Sum.inl i)) + extF (σF fun j => w (Sum.inr j))
      map_add' := fun u v => funext fun α => by
        change extB (σB _) α + extF (σF _) α = _
        have h1 : (fun i => (u + v) (Sum.inl i)) =
            (fun i => u (Sum.inl i)) + fun i => v (Sum.inl i) := rfl
        have h2 : (fun j => (u + v) (Sum.inr j)) =
            (fun j => u (Sum.inr j)) + fun j => v (Sum.inr j) := rfl
        rw [h1, h2, map_add, map_add, map_add, map_add]
        simp only [Pi.add_apply]
        ring
      map_smul' := fun c v => funext fun α => by
        have h1 : (fun i => (c • v) (Sum.inl i)) = c • fun i => v (Sum.inl i) := rfl
        have h2 : (fun j => (c • v) (Sum.inr j)) = c • fun j => v (Sum.inr j) := rfl
        rw [h1, h2, map_smul, map_smul, map_smul, map_smul]
        change (c • extB _) α + (c • extF _) α = c * (extB _ α + extF _ α)
        simp only [Pi.smul_apply, smul_eq_mul]
        ring }
  refine ⟨nB, nF, ⟨⟨π, σ, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro w
    funext k
    cases k with
    | inl i =>
      have heq : (fun a : {α : FI // qft.isFermi α = false} => σ w a.val) =
          σB (fun i => w (Sum.inl i)) := funext fun ⟨α, hα⟩ => by
        change extB (σB fun i => w (Sum.inl i)) α + extF (σF fun j => w (Sum.inr j)) α = _
        simp [extB, extF, hα]
      change πB (fun a => σ w a.val) i = w (Sum.inl i)
      rw [heq, hπσB]
    | inr j =>
      have heq : (fun a : {α : FI // qft.isFermi α = true} => σ w a.val) =
          σF (fun j => w (Sum.inr j)) := funext fun ⟨α, hα⟩ => by
        change extB (σB fun i => w (Sum.inl i)) α + extF (σF fun j => w (Sum.inr j)) α = _
        simp [extB, extF, hα]
      change πF (fun a => σ w a.val) j = w (Sum.inr j)
      rw [heq, hπσF]
  · intro p v hv k hk
    cases k with
    | inl i =>
      have hp : p = true := by cases p <;> simp at hk ⊢
      subst hp
      have hz : (fun a : {α : FI // qft.isFermi α = false} => v a.val) = 0 := funext fun a =>
        hv a.val (by rw [a.property]; decide)
      change πB (fun a => v a.val) i = 0
      rw [hz, map_zero]; rfl
    | inr j =>
      have hp : p = false := by cases p <;> simp at hk ⊢
      subst hp
      have hz : (fun a : {α : FI // qft.isFermi α = true} => v a.val) = 0 := funext fun a =>
        hv a.val (by rw [a.property]; decide)
      change πF (fun a => v a.val) j = 0
      rw [hz, map_zero]; rfl
  · intro p w hw α hα
    cases p
    · have hαt : qft.isFermi α = true := Bool.eq_true_of_not_eq_false hα
      have hz : (fun j => w (Sum.inr j)) = 0 := funext fun j => hw (Sum.inr j) (by simp)
      change extB (σB fun i => w (Sum.inl i)) α + extF (σF fun j => w (Sum.inr j)) α = 0
      simp [extB, extF, hαt, hz]
    · have hαf : qft.isFermi α = false := Bool.eq_false_iff.mpr hα
      have hz : (fun i => w (Sum.inl i)) = 0 := funext fun i => hw (Sum.inl i) (by simp)
      change extB (σB fun i => w (Sum.inl i)) α + extF (σF fun j => w (Sum.inr j)) α = 0
      simp [extB, extF, hαf, hz]
  · intro p v hv
    cases p
    · have heq : extB (fun a => v a.val) = v := funext fun α => by
        change (if h : qft.isFermi α = false then v α else 0) = v α
        by_cases h : qft.isFermi α = false
        · simp [h]
        · simp [h, hv α h]
      have hπF0 : πF (fun a => v a.val) = 0 := by
        have hz : (fun a : {α : FI // qft.isFermi α = true} => v a.val) = 0 := funext fun a =>
          hv a.val (by rw [a.property]; decide)
        rw [hz, map_zero]
      have hiff : π v = 0 ↔ πB (fun a => v a.val) = 0 := by
        constructor
        · intro h; funext i; exact congrFun h (Sum.inl i)
        · intro h; funext k; cases k with
          | inl i => exact congrFun h i
          | inr j => exact congrFun hπF0 j
      rw [hiff, hkerB]
      change gFieldV hF (extB fun a => v a.val) = 0 ↔ gFieldV hF v = 0
      rw [heq]
    · have heq : extF (fun a => v a.val) = v := funext fun α => by
        change (if h : qft.isFermi α = true then v α else 0) = v α
        by_cases h : qft.isFermi α = true
        · simp [h]
        · simp [h, hv α h]
      have hπB0 : πB (fun a => v a.val) = 0 := by
        have hz : (fun a : {α : FI // qft.isFermi α = false} => v a.val) = 0 := funext fun a =>
          hv a.val (by rw [a.property]; decide)
        rw [hz, map_zero]
      have hiff : π v = 0 ↔ πF (fun a => v a.val) = 0 := by
        constructor
        · intro h; funext j; exact congrFun h (Sum.inr j)
        · intro h; funext k; cases k with
          | inl i => exact congrFun hπB0 i
          | inr j => exact congrFun h j
      rw [hiff, hkerF]
      change gFieldV hF (extF fun a => v a.val) = 0 ↔ gFieldV hF v = 0
      rw [heq]

namespace GradedSplit

private abbrev gpctIsF (nB nF : ℕ) : Fin nB ⊕ Fin nF → Bool := Sum.elim (fun _ => false) (fun _ =>
    true)

private theorem eq_iff_homog {qft : GradedWightmanTheory FI H} {hF
    : GradedHermitianCyclicFields qft}
    {nB nF : ℕ} (P : GradedSplit hF nB nF) {p : Bool} {u w : PCT.Vec FI}
    (hu : IsHomog qft.isFermi p u) (hw : IsHomog qft.isFermi p w) :
    P.π u = P.π w ↔ gFieldV hF u = gFieldV hF w := by
  rw [← sub_eq_zero, ← map_sub, P.ker_homog p _ (isHomog_sub hu hw), map_sub, sub_eq_zero]

private theorem σπ_homog {qft : GradedWightmanTheory FI H} {hF : GradedHermitianCyclicFields qft}
    {nB nF : ℕ} (P : GradedSplit hF nB nF)
    {p : Bool} {v : PCT.Vec FI} (hv : IsHomog qft.isFermi p v) :
    gFieldV hF (P.σ (P.π v)) = gFieldV hF v := by
  rw [← P.eq_iff_homog (P.σ_homog p _ (P.π_homog p v hv)) hv, P.πσ]

private theorem σπ {qft : GradedWightmanTheory FI H} {hF : GradedHermitianCyclicFields qft}
    {nB nF : ℕ} (P : GradedSplit hF nB nF)
    (v : PCT.Vec FI) : gFieldV hF (P.σ (P.π v)) = gFieldV hF v := by
  rw [← projGraded_add qft.isFermi v, map_add, map_add, map_add, map_add,
    P.σπ_homog (isHomog_projGraded qft.isFermi false v),
    P.σπ_homog (isHomog_projGraded qft.isFermi true v)]

private def gpctB {qft : GradedWightmanTheory FI H} {hF : GradedHermitianCyclicFields qft}
    {nB nF : ℕ} (P : GradedSplit hF nB nF) (s : ℂ) : PCT.Op (Fin nB ⊕ Fin nF) :=
  LinearMap.toContinuousLinearMap (P.π ∘ₗ Matrix.vecMulLinear (hF.complexBoost s) ∘ₗ P.σ)

private theorem b_apply {qft : GradedWightmanTheory FI H} {hF : GradedHermitianCyclicFields qft}
    {nB nF : ℕ} (P : GradedSplit hF nB nF) (s : ℂ) (v : PCT.Vec (Fin nB ⊕ Fin nF)) :
    P.gpctB s v = P.π (Matrix.vecMul (P.σ v) (hF.complexBoost s)) := rfl

private theorem πB_diff {qft : GradedWightmanTheory FI H} {hF : GradedHermitianCyclicFields qft}
    {nB nF : ℕ} (P : GradedSplit hF nB nF) (w : PCT.Vec FI) :
    Differentiable ℂ fun s => P.π (Matrix.vecMul w (hF.complexBoost s)) := by
  have h : Differentiable ℂ fun s => Matrix.vecMul w (hF.complexBoost s) := by
    refine differentiable_pi.mpr fun β => ?_
    exact Differentiable.fun_sum fun α _ => (hF.complexBoost_differentiable α β).const_mul (w α)
  exact (LinearMap.toContinuousLinearMap P.π).differentiable.comp h

private theorem πB_congr_homog {qft : GradedWightmanTheory FI H} {hF
    : GradedHermitianCyclicFields qft}
    {nB nF : ℕ} (P : GradedSplit hF nB nF)
    {p : Bool} {u w : PCT.Vec FI} (hu : IsHomog qft.isFermi p u)
    (hw : IsHomog qft.isFermi p w) (h : gFieldV hF u = gFieldV hF w) (s : ℂ) :
    P.π (Matrix.vecMul u (hF.complexBoost s)) = P.π (Matrix.vecMul w (hF.complexBoost s)) := by
  funext k
  refine congrFun (PCT.eq_of_eq_on_real (differentiable_pi.mp (P.πB_diff u) k)
    (differentiable_pi.mp (P.πB_diff w) k) fun t => ?_) s
  refine congrFun ?_ k
  rw [hF.complexBoost_ofReal]
  change P.π (gRotV qft (zBoost t) u) = P.π (gRotV qft (zBoost t) w)
  rw [P.eq_iff_homog (gRotV_homog qft (zBoost t) hu)
    (gRotV_homog qft (zBoost t) hw)]
  exact gRotV_congr hF (zBoost t) h

private theorem b_diff {qft : GradedWightmanTheory FI H} {hF : GradedHermitianCyclicFields qft}
    {nB nF : ℕ} (P : GradedSplit hF nB nF) : Differentiable ℂ P.gpctB := by
  let L : ((Fin nB ⊕ Fin nF) → PCT.Vec (Fin nB ⊕ Fin nF)) →ₗ[ℂ] PCT.Op (Fin nB ⊕ Fin nF) :=
    (LinearMap.toContinuousLinearMap :
      (PCT.Vec (Fin nB ⊕ Fin nF) →ₗ[ℂ] PCT.Vec (Fin nB ⊕ Fin nF)) ≃ₗ[ℂ] _).toLinearMap ∘ₗ
      ((Pi.basisFun ℂ (Fin nB ⊕ Fin nF)).constr ℂ).toLinearMap
  have h : P.gpctB = fun s => LinearMap.toContinuousLinearMap L fun i => P.gpctB s (Pi.single i 1)
    := by
    funext s
    refine ContinuousLinearMap.coe_injective ((Pi.basisFun ℂ (Fin nB ⊕ Fin nF)).ext fun i => ?_)
    change P.gpctB s (Pi.basisFun ℂ (Fin nB ⊕ Fin nF) i) =
      (Pi.basisFun ℂ (Fin nB ⊕ Fin nF)).constr ℂ (fun i => P.gpctB s (Pi.single i 1))
        (Pi.basisFun ℂ (Fin nB ⊕ Fin nF) i)
    rw [Module.Basis.constr_basis, Pi.basisFun_apply]
  rw [h]
  exact (LinearMap.toContinuousLinearMap L).differentiable.comp
    (differentiable_pi.mpr fun i => P.πB_diff (P.σ (Pi.single i 1)))

private def gpctRho {qft : GradedWightmanTheory FI H} {hF : GradedHermitianCyclicFields qft}
    {nB nF : ℕ} (P : GradedSplit hF nB nF) : SL2C →* PCT.Op (Fin nB ⊕ Fin nF) where
  toFun A := LinearMap.toContinuousLinearMap (P.π ∘ₗ gRotV qft A ∘ₗ P.σ)
  map_one' := ContinuousLinearMap.ext fun v => by
    have hstep : ∀ p (u : PCT.Vec (Fin nB ⊕ Fin nF)), IsHomog (gpctIsF nB nF) p u →
        P.π (gRotV qft 1 (P.σ u)) = u := fun p u hu => by
      rw [(P.eq_iff_homog (gRotV_homog qft 1 (P.σ_homog p u hu)) (P.σ_homog p u hu)).mpr
        (gRotV_one hF _), P.πσ]
    change P.π (gRotV qft 1 (P.σ v)) = v
    rw [← projGraded_add (gpctIsF nB nF) v, map_add, map_add, map_add,
      hstep false _ (isHomog_projGraded _ false v), hstep true _ (isHomog_projGraded _ true v)]
  map_mul' A B := ContinuousLinearMap.ext fun v => by
    have hstep : ∀ p (u : PCT.Vec (Fin nB ⊕ Fin nF)), IsHomog (gpctIsF nB nF) p u →
        P.π (gRotV qft (A * B) (P.σ u)) = P.π (gRotV qft A (P.σ (P.π (gRotV qft B (P.σ u))))) :=
      fun p u hu => by
        have hBu := gRotV_homog qft B (P.σ_homog p u hu)
        rw [P.eq_iff_homog (gRotV_homog qft (A * B) (P.σ_homog p u hu))
          (gRotV_homog qft A (P.σ_homog p _ (P.π_homog p _ hBu))), gRotV_mul]
        exact gRotV_congr hF A (P.σπ _).symm
    change P.π (gRotV qft (A * B) (P.σ v)) = P.π (gRotV qft A (P.σ (P.π (gRotV qft B (P.σ v)))))
    rw [← projGraded_add (gpctIsF nB nF) v, map_add, map_add, map_add, map_add,
      map_add, map_add, map_add, map_add,
      hstep false _ (isHomog_projGraded _ false v), hstep true _ (isHomog_projGraded _ true v)]

private theorem ρ_apply {qft : GradedWightmanTheory FI H} {hF : GradedHermitianCyclicFields qft}
    {nB nF : ℕ} (P : GradedSplit hF nB nF) (A : SL2C) (v : PCT.Vec (Fin nB ⊕ Fin nF)) :
    P.gpctRho A v = P.π (gRotV qft A (P.σ v)) := rfl

private def gpctStar {qft : GradedWightmanTheory FI H} {hF : GradedHermitianCyclicFields qft}
    {nB nF : ℕ} (P : GradedSplit hF nB nF)
    : PCT.Vec (Fin nB ⊕ Fin nF) →ₛₗ[starRingEnd ℂ] PCT.Vec (Fin nB ⊕ Fin nF) :=
  P.π.comp ((gCStar hF).comp P.σ)

private theorem star_apply {qft : GradedWightmanTheory FI H} {hF : GradedHermitianCyclicFields qft}
    {nB nF : ℕ} (P : GradedSplit hF nB nF) (v : PCT.Vec (Fin nB ⊕ Fin nF)) :
    P.gpctStar v = P.π (gCoStar hF (P.σ v)) := rfl

private def gpctPhi {qft : GradedWightmanTheory FI H} {hF : GradedHermitianCyclicFields qft}
    {nB nF : ℕ} (P : GradedSplit hF nB nF) :
    PCT.Vec (Fin nB ⊕ Fin nF) →ₗ[ℂ] 𝓢(Gap.Pt, ℂ) →ₗ[ℂ] qft.commonDomain →ₗ[ℂ] qft.commonDomain :=
  gFieldV hF ∘ₗ P.σ

private theorem φ_π {qft : GradedWightmanTheory FI H} {hF : GradedHermitianCyclicFields qft}
    {nB nF : ℕ} (P : GradedSplit hF nB nF)
    (v : PCT.Vec FI) : P.gpctPhi (P.π v) = gFieldV hF v := P.σπ v

private theorem word {qft : GradedWightmanTheory FI H} {hF : GradedHermitianCyclicFields qft}
    {nB nF : ℕ} (P : GradedSplit hF nB nF) (ops : List (FI × SchwartzSpace4)) :
    (ops.map fun p => (P.π (Pi.single p.1 1), GNS.toPt p.2)).foldr (fun p y => P.gpctPhi p.1 p.2 y)
      qft.vacuumVector = qft.fieldWord ops := by
  induction ops with
  | nil => exact qft.fieldWord_nil.symm
  | cons p ops ih =>
    rw [List.map_cons, List.foldr_cons, ih, P.φ_π, gFieldV_single, gFieldC_toPt]
    exact (qft.fieldWord_cons p.1 p.2 ops).symm

private def gpctSys {qft : GradedWightmanTheory FI H} {hF : GradedHermitianCyclicFields qft}
    {nB nF : ℕ} (P : GradedSplit hF nB nF) : GradedSys (Fin nB ⊕ Fin nF) H where
  D := qft.commonDomain
  Ω := qft.vacuumVector
  isFermi := gpctIsF nB nF
  φ := P.gpctPhi
  U := qft.poincareRep
  unitary := qft.poincareRep_unitary
  U_mul := qft.poincareRep_mul
  U_one := qft.poincareRep_one
  invariant := qft.vacuum_invariant
  mem := qft.poincareRep_domain
  ρ := P.gpctRho
  ρ_homog A p v hv := P.π_homog p _ (gRotV_homog qft A (P.σ_homog p v hv))
  b := P.gpctB
  b_diff := P.b_diff
  b_real t := ContinuousLinearMap.ext fun v => by
    rw [P.b_apply, P.ρ_apply, hF.complexBoost_ofReal]
    rfl
  b_homog s p v hv := P.π_homog p _ (complexBoost_vecMul_homog hF s (P.σ_homog p v hv))
  star := P.gpctStar
  star_homog p v hv := P.π_homog p _ (gCoStar_homog hF (P.σ_homog p v hv))
  adj v f ψ χ := by
    rw [P.star_apply, P.φ_π]
    exact gFieldV_adj hF (P.σ v) f ψ χ
  star_star v := by
    have hstep : ∀ p (u : PCT.Vec (Fin nB ⊕ Fin nF)), IsHomog (gpctIsF nB nF) p u →
        P.gpctStar (P.gpctStar u) = u := fun p u hu => by
      have hsu := gCoStar_homog hF (P.σ_homog p u hu)
      rw [P.star_apply, P.star_apply,
        (P.eq_iff_homog (gCoStar_homog hF (P.σ_homog p _ (P.π_homog p _ hsu)))
          (gCoStar_homog hF hsu)).mpr (gCoStar_congr hF (P.σπ _)),
        gCoStar_gCoStar, P.πσ]
    rw [← projGraded_add (gpctIsF nB nF) v, map_add, map_add,
      hstep false _ (isHomog_projGraded _ false v), hstep true _ (isHomog_projGraded _ true v)]
  cont v ψ χ := gFieldV_cont hF (P.σ v) ψ χ
  cov g v f χ := by
    rw [P.ρ_apply, P.φ_π]
    exact gFieldV_cov hF g (P.σ v) f χ
  gradedLocal p q v w f h hv hw hs χ :=
    gFieldV_local hF (P.σ_homog p v hv) (P.σ_homog q w hw) f h hs χ
  spec x y χ hχ := graded_spectral_theory qft x y χ hχ
  inj_homog p v hv h0 := by
    rw [← P.πσ v, P.ker_homog p (P.σ v) (P.σ_homog p v hv)]
    exact h0
  cyclic := by
    refine hF.cyclic.mono (Submodule.span_mono ?_)
    rintro _ ⟨ops, rfl⟩
    exact ⟨_, congrArg Subtype.val (P.word ops)⟩

private theorem pct_star {qft : GradedWightmanTheory FI H} {hF : GradedHermitianCyclicFields qft}
    {nB nF : ℕ} (P : GradedSplit hF nB nF) (α : FI) :
    P.gpctSys.gpctPct (P.gpctSys.star (P.π (Pi.single α 1))) = P.π (hF.pctMatrix (hF.starIndex α))
      := by
  have h1 : gCoStar hF (Pi.single α 1) = Pi.single (hF.starIndex α) 1 := funext fun β => by
    change conj ((Pi.single α 1 : PCT.Vec FI) (hF.starIndex β)) = _
    by_cases h : hF.starIndex β = α
    · subst h
      rw [Pi.single_eq_same, hF.starIndex_involutive, Pi.single_eq_same, map_one]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h2 => h (by
        rw [h2, hF.starIndex_involutive]), map_zero]
  have hα_hom : IsHomog qft.isFermi (qft.isFermi α) (Pi.single α 1) :=
    isHomog_single qft.isFermi α
  have h2 : P.gpctSys.star (P.π (Pi.single α 1)) = P.π (Pi.single (hF.starIndex α) 1) := by
    change P.π (gCoStar hF (P.σ (P.π _))) = _
    rw [(P.eq_iff_homog (gCoStar_homog hF (P.σ_homog _ _ (P.π_homog _ _ hα_hom)))
      (gCoStar_homog hF hα_hom)).mpr (gCoStar_congr hF (P.σπ _)), h1]
  rw [h2]
  have hst_hom : IsHomog qft.isFermi (qft.isFermi α) (Pi.single (hF.starIndex α) 1) := by
    rw [← hF.starIndex_grading α]
    exact isHomog_single qft.isFermi (hF.starIndex α)
  change P.π (Matrix.vecMul (P.σ (P.π (gRotV qft (zRotation Real.pi) (P.σ (P.π _)))))
    (hF.complexBoost (Real.pi * Complex.I))) = _
  have h3 : gFieldV hF (P.σ (P.π (gRotV qft (zRotation Real.pi)
        (P.σ (P.π (Pi.single (hF.starIndex α) 1)))))) =
      gFieldV hF (gRotV qft (zRotation Real.pi) (Pi.single (hF.starIndex α) 1)) :=
    (P.σπ _).trans (gRotV_congr hF _ (P.σπ _))
  rw [P.πB_congr_homog
    (P.σ_homog _ _ (P.π_homog _ _ (gRotV_homog qft _ (P.σ_homog _ _ (P.π_homog _ _ hst_hom)))))
    (gRotV_homog qft _ hst_hom) h3]
  change P.π (Matrix.vecMul (Matrix.vecMul _ _) _) = _
  rw [Matrix.vecMul_vecMul, Matrix.single_one_vecMul]
  rfl

private theorem inner_word {qft : GradedWightmanTheory FI H} {hF : GradedHermitianCyclicFields qft}
    {nB nF : ℕ} (P : GradedSplit hF nB nF) {k : ℕ} (α : Fin k → FI) (f : Fin k → SchwartzSpace4) :
    P.gpctSys.gpctW k (fun i => P.π (Pi.single (α i) 1))
        (SchwartzMap.productTensor fun i => GNS.toPt (f i)) =
      qft.smearedWightmanFunction (List.ofFn fun i => (α i, f i)) := by
  rw [GradedSys.W_prod, GradedSys.gpctWd]
  have h := P.word (List.ofFn fun i => (α i, f i))
  rw [List.map_ofFn] at h
  exact congrArg (fun y : qft.commonDomain => ⟪qft.vacuum, (y : H)⟫_ℂ) h

end GradedSplit

private theorem graded_mem_vacuumDomain_iff {qft : GradedWightmanTheory FI H}
    (x : qft.commonDomain) :
    (x : H) ∈ qft.vacuumDomain ↔ x ∈ Submodule.span ℂ (Set.range qft.fieldWord) := by
  constructor
  · intro hx
    have hex : ∀ v ∈ qft.vacuumDomain, ∃ y : qft.commonDomain, (y : H) = v ∧
        y ∈ Submodule.span ℂ (Set.range qft.fieldWord) := by
      intro v hv
      have hv' : v ∈ Submodule.span ℂ (Set.range fun ops => (qft.fieldWord ops : H)) := hv
      clear hv
      induction hv' using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨ops, rfl⟩ := h
        exact ⟨qft.fieldWord ops, rfl, Submodule.subset_span ⟨ops, rfl⟩⟩
      | zero => exact ⟨0, rfl, zero_mem _⟩
      | add _ _ _ _ ha hb =>
        obtain ⟨y, rfl, hy⟩ := ha; obtain ⟨z, rfl, hz⟩ := hb
        exact ⟨y + z, rfl, add_mem hy hz⟩
      | smul c _ _ ha =>
        obtain ⟨y, rfl, hy⟩ := ha
        exact ⟨c • y, rfl, Submodule.smul_mem _ c hy⟩
    obtain ⟨y, hy1, hy2⟩ := hex x hx
    rwa [Subtype.ext hy1] at hy2
  · intro hx
    induction hx using Submodule.span_induction with
    | mem _ h => obtain ⟨ops, rfl⟩ := h; exact qft.fieldWord_mem_vacuumDomain ops
    | zero => exact zero_mem _
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | smul c _ _ ha => exact Submodule.smul_mem _ c ha

private theorem graded_fieldMap_mem_vacuumDomain {qft : GradedWightmanTheory FI H}
    (α : FI) (f : SchwartzSpace4) (x : qft.commonDomain) (hx : (x : H) ∈ qft.vacuumDomain) :
    (qft.fieldMap α f x : H) ∈ qft.vacuumDomain := by
  rw [graded_mem_vacuumDomain_iff] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨ops, rfl⟩ := h
    exact Submodule.subset_span ⟨(α, f) :: ops, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

private theorem graded_fieldV_mem {qft : GradedWightmanTheory FI H}
    (hF : GradedHermitianCyclicFields qft) (v : PCT.Vec FI) (f : 𝓢(Gap.Pt, ℂ))
    (x : qft.commonDomain) (hx : (x : H) ∈ qft.vacuumDomain) :
    (gFieldV hF v f x : H) ∈ qft.vacuumDomain := by
  rw [gFieldV_coe]
  refine Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ ?_
  exact Submodule.add_mem _ (graded_fieldMap_mem_vacuumDomain α _ x hx)
    (Submodule.smul_mem _ _ (graded_fieldMap_mem_vacuumDomain α _ x hx))

private theorem graded_span_runH {qft : GradedWightmanTheory FI H}
    {hF : GradedHermitianCyclicFields qft} {nB nF : ℕ} (P : GradedSplit hF nB nF) :
    Submodule.span ℂ (Set.range fun l : List P.gpctSys.gpctHomogPair =>
      P.gpctSys.gpctRunH l P.gpctSys.Ω) =
      Submodule.span ℂ (Set.range qft.fieldWord) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨l, rfl⟩
    refine (graded_mem_vacuumDomain_iff _).mp ?_
    induction l with
    | nil => exact qft.fieldWord_mem_vacuumDomain []
    | cons q l ih => exact graded_fieldV_mem hF (P.σ q.val.2.1) q.val.2.2 _ ih
  · rintro _ ⟨ops, rfl⟩
    let l : List P.gpctSys.gpctHomogPair := ops.map fun (p : FI × SchwartzSpace4) =>
      ⟨(qft.isFermi p.1, P.π (Pi.single p.1 1), GNS.toPt p.2),
        P.π_homog (qft.isFermi p.1) (Pi.single p.1 1) (isHomog_single qft.isFermi p.1)⟩
    have hmap : l.map (fun q => q.val.2) =
        ops.map fun p => (P.π (Pi.single p.1 1), GNS.toPt p.2) := by
      simp [l, List.map_map, Function.comp_def]
    have hword : P.gpctSys.gpctRunH l P.gpctSys.Ω = qft.fieldWord ops := by
      change (l.map fun q => q.val.2).foldr (fun p y => P.gpctPhi p.1 p.2 y) qft.vacuumVector = _
      rw [hmap]
      exact P.word ops
    have hsub : Set.range (fun m : List P.gpctSys.gpctHomogPair =>
        P.gpctSys.gpctRunH m P.gpctSys.Ω) ⊆
        (Submodule.span ℂ (Set.range fun m : List P.gpctSys.gpctHomogPair =>
          P.gpctSys.gpctRunH m P.gpctSys.Ω) : Set P.gpctSys.D) := Submodule.subset_span
    exact hsub ⟨l, hword⟩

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
  intro n α
  cases n with
  | zero =>
    refine ⟨fun _ => 1, differentiableOn_const _, fun _ _ => rfl, fun f => ?_⟩
    have h : (fun ε : ℝ => ∫ x : Fin 0 → EuclideanSpace ℝ (Fin 4),
        (1 : ℂ) * ∏ i, ((f i (x i) : ℝ) : ℂ)) = fun _ => 1 := funext fun ε => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      rw [integral_const, volume_pi, Measure.pi_of_empty]
      simp
    have hvac : qft.smearedWightmanFunction [] = 1 := by
      change ⟪qft.vacuum, qft.vacuum⟫_ℂ = 1
      rw [inner_self_eq_norm_sq_to_K, qft.vacuum_norm]
      simp
    rw [h, List.ofFn_zero, hvac]
    exact tendsto_const_nhds
  | succ k =>
    obtain ⟨nB, nF, ⟨P⟩⟩ := exists_gradedSplit hF
    let v : Fin (k + 1) → PCT.Vec (Fin nB ⊕ Fin nF) := fun i => P.π (Pi.single (α i) 1)
    refine ⟨P.gpctSys.gpctG k v, P.gpctSys.G_holo v, P.gpctSys.G_add v, fun f => ?_⟩
    have h := P.gpctSys.G_boundary v (SchwartzMap.productTensor fun i => GNS.toPt (f i))
    rw [P.inner_word α f] at h
    refine h.congr fun ε => ?_
    have hm : MeasurePreserving (MeasurableEquiv.piCongrRight fun _ : Fin (k + 1) =>
        (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm) :=
      volume_preserving_pi fun _ : Fin (k + 1) => PiLp.volume_preserving_ofLp (Fin 4)
    refine (hm.integral_comp' _).symm.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
    change P.gpctSys.gpctG k v (Gap.cplx (fun i => (x i).ofLp) (ε • PCT.Sys.ladder (k + 1))) *
      SchwartzMap.productTensor (fun i => GNS.toPt (f i)) (fun i => (x i).ofLp) = _
    rw [← PCT.approach_eq, SchwartzMap.productTensor_apply]
    exact congrArg (· * _) (P.gpctSys.G_add v (OSSchwartz.tubeApproach ε x)
      fun μ => (ε : ℂ) * PCT.ie μ)

theorem graded_spin_statistics (qft : GradedWightmanTheory FI H)
    (hF : GradedHermitianCyclicFields qft) (α : FI) (f : SchwartzSpace4)
    (x : qft.commonDomain) :
    ∑ β, qft.spinRep (-1) α β • qft.fieldMap β f x =
      fermiParitySign (qft.isFermi α) • qft.fieldMap α f x := by
  obtain ⟨nB, nF, ⟨P⟩⟩ := exists_gradedSplit hF
  have hα := isHomog_single qft.isFermi α
  have h1 : P.π (gRotV qft (-1) (Pi.single α 1)) =
      P.π (fermiParitySign (qft.isFermi α) • Pi.single α 1) := by
    have hr := P.gpctSys.rho_neg_one_homog (P.π_homog (qft.isFermi α) (Pi.single α 1) hα)
    change P.gpctRho (-1) (P.π (Pi.single α 1)) = _ at hr
    rw [P.ρ_apply] at hr
    rw [← (P.eq_iff_homog (gRotV_homog qft (-1) (P.σ_homog _ _ (P.π_homog _ _ hα)))
      (gRotV_homog qft (-1) hα)).mpr (gRotV_congr hF (-1) (P.σπ (Pi.single α 1))), hr, map_smul]
  rw [P.eq_iff_homog (gRotV_homog qft (-1) hα) (isHomog_smul _ hα), map_smul,
    gFieldV_single] at h1
  have h2 := congrArg (fun L => L (GNS.toPt f) x) h1
  simp only [gFieldV_apply, gFieldC_toPt, LinearMap.smul_apply] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun β _ => ?_
  congr 1
  exact (congrFun (Matrix.single_one_vecMul _ _) β).symm

theorem graded_pct_theorem (qft : GradedWightmanTheory FI H)
    (hF : GradedHermitianCyclicFields qft) :
    ∃ Θ : AntiunitaryOperator H, IsGradedPCTOperator hF Θ := by
  obtain ⟨nB, nF, ⟨P⟩⟩ := exists_gradedSplit hF
  let S := P.gpctSys
  have hU_sq : ∀ x : H, S.U (PCT.lz (-1)) (S.U (PCT.lz (-1)) x) = x := fun x => by
    change (S.U (PCT.lz (-1)) * S.U (PCT.lz (-1))) x = x
    rw [← S.U_mul]
    have hmul : PCT.lz (-1 : SL2C) * PCT.lz (-1 : SL2C) = 1 := by
      change (((0 : Gap.Pt) + lorentzAction (sl2c_to_lorentz (-1 : SL2C)) 0,
        (-1 : SL2C) * (-1 : SL2C)) : PoincareCover) = ((0, 1) : PoincareCover)
      refine Prod.ext ?_ (by simp)
      rw [lorentzAction, Matrix.mulVec_zero, add_zero]
    rw [hmul, S.U_one]
    rfl
  let Θop : AntiunitaryOperator H :=
    { toFun := S.gpctTheta
      antilinear := fun α β x y => by simp only [map_add, LinearIsometry.map_smulₛₗ]
      antiunitary := S.inner_Θ
      bijective :=
        ⟨fun x y hxy => by
          have h1 := congrArg S.gpctTheta hxy
          rw [S.Θ_Θ, S.Θ_Θ] at h1
          have h2 := congrArg (S.U (PCT.lz (-1))) h1
          rwa [hU_sq, hU_sq] at h2,
         fun y => ⟨S.gpctTheta (S.U (PCT.lz (-1)) y), by rw [S.Θ_Θ, hU_sq]⟩⟩ }
  refine ⟨Θop, ?_⟩
  refine ⟨S.Θ_runH [], S.Θ_Θ, S.Θ_U, fun v hv => ?_, fun α f v hv => ?_⟩
  · let x : qft.commonDomain := ⟨v, qft.vacuumDomain_le_commonDomain hv⟩
    have hx : x ∈ Submodule.span ℂ (Set.range fun l : List S.gpctHomogPair => S.gpctRunH l S.Ω) :=
      by
      rw [graded_span_runH P]
      exact (graded_mem_vacuumDomain_iff x).mp hv
    obtain ⟨y, hy, hyEq, _⟩ := S.Θ_fieldH hx
    rw [graded_span_runH P] at hy
    change S.gpctTheta x ∈ qft.vacuumDomain
    rw [← hyEq]
    exact (graded_mem_vacuumDomain_iff y).mpr hy
  · let x : qft.commonDomain := ⟨v, qft.vacuumDomain_le_commonDomain hv⟩
    have hx : x ∈ Submodule.span ℂ (Set.range fun l : List S.gpctHomogPair => S.gpctRunH l S.Ω) :=
      by
      rw [graded_span_runH P]
      exact (graded_mem_vacuumDomain_iff x).mp hv
    obtain ⟨y, hy, hyEq, hact⟩ := S.Θ_fieldH hx
    let q : S.gpctHomogPair :=
      ⟨(qft.isFermi α, P.π (Pi.single α 1), GNS.toPt f),
        (P.π_homog (qft.isFermi α) (Pi.single α 1) (isHomog_single qft.isFermi α) :
          IsHomog P.gpctSys.isFermi _ _)⟩
    have hq : S.φ q.val.2.1 q.val.2.2 x = qft.fieldMap α f x := by
      change P.gpctPhi (P.π (Pi.single α 1)) (GNS.toPt f) x = _
      rw [P.φ_π, gFieldV_single, gFieldC_toPt]
    have hact_q := hact q
    rw [hq, P.pct_star α, PCT.neg1_toPt] at hact_q
    have hySub : y = ⟨Θop.toFun v, qft.vacuumDomain_le_commonDomain (by
        rw [graded_span_runH P] at hy
        change S.gpctTheta x ∈ qft.vacuumDomain
        rw [← hyEq]
        exact (graded_mem_vacuumDomain_iff y).mpr hy)⟩ := Subtype.ext hyEq
    rw [hySub] at hact_q
    refine hact_q.trans (congrArg (fermiPhase (qft.isFermi α) • ·) ?_)
    change (P.gpctPhi (P.π (hF.pctMatrix (hF.starIndex α))) (GNS.toPt (totalReflect f)) _ : H) = _
    rw [P.φ_π]
    refine (gFieldV_coe hF (hF.pctMatrix (hF.starIndex α)) (GNS.toPt (totalReflect f)) _).trans ?_
    simp only [gFieldC_toPt]
    rfl

private def mjSpinRep (A : SL2C) : (Bool × Fin 2) → (Bool × Fin 2) → ℂ
  | (false, i), (false, j) => A.val.transpose i j
  | (true, i), (true, j) => A.val.conjTranspose i j
  | _, _ => 0

private def mjStarIndex : (Bool × Fin 2) → (Bool × Fin 2) := fun p => (!p.1, p.2)

private def mjComplexBoost (z : ℂ) : Matrix (Bool × Fin 2) (Bool × Fin 2) ℂ :=
  Matrix.of fun α β => if α.1 = β.1 then PCTExamples.spinorBoost z α.2 β.2 else 0

private def mjShell (p : MassShellLorentz.Momentum) : MassShellLorentz.FourMomentum :=
  MassShellLorentz.shell 1 p

private theorem mjShell_zero (p : MassShellLorentz.Momentum) :
    mjShell p 0 = MassShellLorentz.energy 1 p := rfl

private theorem mjShell_one (p : MassShellLorentz.Momentum) : mjShell p 1 = p 0 := rfl

private theorem mjShell_two (p : MassShellLorentz.Momentum) : mjShell p 2 = p 1 := rfl

private theorem mjShell_three (p : MassShellLorentz.Momentum) : mjShell p 3 = p 2 := rfl

private def mjFlip (x : MinkowskiSpace) : MinkowskiSpace :=
  fun μ => if μ = 0 then x 0 else -x μ

private def mjP (p : MassShellLorentz.Momentum) : Matrix (Fin 2) (Fin 2) ℂ :=
  toHermitian2 (mjFlip (WithLp.ofLp (mjShell p)))

private def mjPInv (p : MassShellLorentz.Momentum) : Matrix (Fin 2) (Fin 2) ℂ :=
  toHermitian2 (WithLp.ofLp (mjShell p))

private theorem mjP_entries (p : MassShellLorentz.Momentum) :
    mjP p 0 0 = (MassShellLorentz.energy 1 p : ℂ) - (p 2 : ℂ) ∧
    mjP p 0 1 = -(p 0 : ℂ) + (p 1 : ℂ) * Complex.I ∧
    mjP p 1 0 = -(p 0 : ℂ) - (p 1 : ℂ) * Complex.I ∧
    mjP p 1 1 = (MassShellLorentz.energy 1 p : ℂ) + (p 2 : ℂ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [mjP, mjFlip, toHermitian2, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue];
     simp only [mjShell_zero, mjShell_one, mjShell_two, mjShell_three];
     push_cast; ring)

private theorem mjPInv_entries (p : MassShellLorentz.Momentum) :
    mjPInv p 0 0 = (MassShellLorentz.energy 1 p : ℂ) + (p 2 : ℂ) ∧
    mjPInv p 0 1 = (p 0 : ℂ) - (p 1 : ℂ) * Complex.I ∧
    mjPInv p 1 0 = (p 0 : ℂ) + (p 1 : ℂ) * Complex.I ∧
    mjPInv p 1 1 = (MassShellLorentz.energy 1 p : ℂ) - (p 2 : ℂ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [mjPInv, toHermitian2, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue];
     simp only [mjShell_zero, mjShell_one, mjShell_two, mjShell_three])

private def mjScale (p : MassShellLorentz.Momentum) : ℝ :=
  (Real.sqrt (2 * (MassShellLorentz.energy 1 p + 1)))⁻¹

private def mjR (p : MassShellLorentz.Momentum) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((mjScale p : ℝ) : ℂ) • (mjP p + 1)

private def mjRInv (p : MassShellLorentz.Momentum) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((mjScale p : ℝ) : ℂ) • (mjPInv p + 1)

private def mjEps : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 1; -1, 0]

private def mjShellAct (A : SL2C) (p : MassShellLorentz.Momentum) : MassShellLorentz.Momentum :=
  MassShellLorentz.shellMap 1 (MassShellLorentz.transposeLorentz (sl2c_to_lorentz A)) p

private def mjW (A : SL2C) (p : MassShellLorentz.Momentum) : Matrix (Fin 2) (Fin 2) ℂ :=
  mjRInv p * A.val * mjR (mjShellAct A p)

private theorem mjEnergy_ge_one (p : MassShellLorentz.Momentum) :
    1 ≤ MassShellLorentz.energy 1 p := by
  have h1 : (1 : ℝ) ≤ MassShellLorentz.energy 1 p ^ 2 := by
    rw [MassShellLorentz.energy_sq one_pos]
    nlinarith [sq_nonneg ‖p‖]
  nlinarith [MassShellLorentz.energy_pos one_pos p]

private theorem mjEnergy_sq_coords (p : MassShellLorentz.Momentum) :
    MassShellLorentz.energy 1 p ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + 1 := by
  rw [MassShellLorentz.energy_sq one_pos, PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
  ring

private theorem mjP_herm (p : MassShellLorentz.Momentum) : (mjP p).conjTranspose = mjP p := by
  obtain ⟨h00, h01, h10, h11⟩ := mjP_entries p
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, h00, h01, h10, h11, Complex.conj_I, sub_eq_add_neg]

private theorem mjPInv_herm (p : MassShellLorentz.Momentum) :
    (mjPInv p).conjTranspose = mjPInv p := by
  obtain ⟨h00, h01, h10, h11⟩ := mjPInv_entries p
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, h00, h01, h10, h11, Complex.conj_I, sub_eq_add_neg]

private theorem mjP_mul_mjPInv (p : MassShellLorentz.Momentum) : mjP p * mjPInv p = 1 := by
  have hsq : ((MassShellLorentz.energy 1 p : ℂ) ^ 2) =
      (p 0 : ℂ) ^ 2 + (p 1 : ℂ) ^ 2 + (p 2 : ℂ) ^ 2 + 1 := by
    exact_mod_cast mjEnergy_sq_coords p
  obtain ⟨a00, a01, a10, a11⟩ := mjP_entries p
  obtain ⟨b00, b01, b10, b11⟩ := mjPInv_entries p
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, a00, a01, b00, b10]
    linear_combination hsq + (p 1 : ℂ) ^ 2 * Complex.I_sq
  · simp [Matrix.mul_apply, Fin.sum_univ_two, a00, a01, b01, b11]; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, a10, a11, b00, b10]; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, a10, a11, b01, b11]
    linear_combination hsq + (p 1 : ℂ) ^ 2 * Complex.I_sq

private theorem mjPInv_mul_mjP (p : MassShellLorentz.Momentum) : mjPInv p * mjP p = 1 :=
  mul_eq_one_comm.mp (mjP_mul_mjPInv p)

private theorem mjP_add_mjPInv (p : MassShellLorentz.Momentum) :
    mjP p + mjPInv p = (2 * (MassShellLorentz.energy 1 p : ℂ)) • 1 := by
  obtain ⟨a00, a01, a10, a11⟩ := mjP_entries p
  obtain ⟨b00, b01, b10, b11⟩ := mjPInv_entries p
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [a00, a01, a10, a11, b00, b01, b10, b11] <;> ring

private theorem mjR_herm (p : MassShellLorentz.Momentum) : (mjR p).conjTranspose = mjR p := by
  rw [mjR, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_add, mjP_herm, Matrix.conjTranspose_one]

private theorem mjRInv_herm (p : MassShellLorentz.Momentum) :
    (mjRInv p).conjTranspose = mjRInv p := by
  rw [mjRInv, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_add, mjPInv_herm, Matrix.conjTranspose_one]

private theorem mjScale_sq (p : MassShellLorentz.Momentum) :
    ((mjScale p : ℝ) : ℂ) * ((mjScale p : ℝ) : ℂ) *
      (2 * ((MassShellLorentz.energy 1 p : ℂ) + 1)) = 1 := by
  have hpos : 0 < 2 * (MassShellLorentz.energy 1 p + 1) := by
    linarith [MassShellLorentz.energy_pos one_pos p]
  have hr : mjScale p * mjScale p * (2 * (MassShellLorentz.energy 1 p + 1)) = 1 := by
    rw [mjScale, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  exact_mod_cast hr

private theorem mjR_mul_mjR (p : MassShellLorentz.Momentum) : mjR p * mjR p = mjP p := by
  have hch : mjP p * mjP p = (2 * (MassShellLorentz.energy 1 p : ℂ)) • mjP p - 1 := by
    have h1 := congrArg (fun M => M * mjP p) (mjP_add_mjPInv p)
    rw [Matrix.add_mul, mjPInv_mul_mjP, Matrix.smul_mul, Matrix.one_mul] at h1
    exact eq_sub_of_add_eq h1
  have hsq : (mjP p + 1) * (mjP p + 1) = (2 * ((MassShellLorentz.energy 1 p : ℂ) + 1)) • mjP p := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hch]
    ext i j
    simp [Matrix.one_apply]
    split_ifs <;> ring
  rw [mjR, Matrix.smul_mul, Matrix.mul_smul, hsq, smul_smul, smul_smul, mjScale_sq p, one_smul]

private theorem mjR_mul_mjRInv (p : MassShellLorentz.Momentum) : mjR p * mjRInv p = 1 := by
  have hprod : (mjP p + 1) * (mjPInv p + 1) =
      (2 * ((MassShellLorentz.energy 1 p : ℂ) + 1)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, mjP_mul_mjPInv, Matrix.one_mul,
      Matrix.mul_one, add_assoc, ← add_assoc (mjP p), mjP_add_mjPInv]
    ext i j
    simp [Matrix.one_apply]
    split_ifs <;> ring
  rw [mjR, mjRInv, Matrix.smul_mul, Matrix.mul_smul, hprod, smul_smul, smul_smul,
    mjScale_sq p, one_smul]

private theorem mjRInv_mul_mjR (p : MassShellLorentz.Momentum) : mjRInv p * mjR p = 1 :=
  mul_eq_one_comm.mp (mjR_mul_mjRInv p)

private theorem mjRInv_mul_mjRInv (p : MassShellLorentz.Momentum) :
    mjRInv p * mjRInv p = mjPInv p := by
  have h7 : mjP p * mjRInv p * mjRInv p = 1 := by
    rw [← mjR_mul_mjR, Matrix.mul_assoc (mjR p), mjR_mul_mjRInv, Matrix.mul_one, mjR_mul_mjRInv]
  calc mjRInv p * mjRInv p = (mjPInv p * mjP p) * (mjRInv p * mjRInv p) := by
        rw [mjPInv_mul_mjP, Matrix.one_mul]
    _ = mjPInv p * (mjP p * mjRInv p * mjRInv p) := by simp only [Matrix.mul_assoc]
    _ = mjPInv p := by rw [h7, Matrix.mul_one]

private theorem mjToHerm_fromHerm (X : Matrix (Fin 2) (Fin 2) ℂ) (hH : X.conjTranspose = X) :
    toHermitian2 (fromHermitian2 X) = X := by
  have h00 : (X 0 0).im = 0 := by
    have h := congrFun (congrFun hH 0) 0
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.ext_iff,
      Complex.conj_im] at h
    linarith
  have h11 : (X 1 1).im = 0 := by
    have h := congrFun (congrFun hH 1) 1
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.ext_iff,
      Complex.conj_im] at h
    linarith
  have h01r : (X 0 1).re = (X 1 0).re := by
    have h := congrFun (congrFun hH 0) 1
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.ext_iff,
      Complex.conj_re] at h
    exact h.1.symm
  have h01i : (X 0 1).im = -(X 1 0).im := by
    have h := congrFun (congrFun hH 0) 1
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.ext_iff,
      Complex.conj_im] at h
    exact h.2.symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [toHermitian2, fromHermitian2, Matrix.of_apply, Fin.isValue];
     apply Complex.ext <;> simp [h00, h11, h01r, h01i])

private theorem mjSl2c_mulVec (A : SL2C) (x : MinkowskiSpace) :
    (sl2cToLorentzMatrix A).mulVec x = fromHermitian2 (sl2cAct A (toHermitian2 x)) := by
  have hadd_t : ∀ u v : MinkowskiSpace, toHermitian2 (u + v) = toHermitian2 u + toHermitian2 v :=
    fun u v => by
      ext i j; fin_cases i <;> fin_cases j <;> simp [toHermitian2] <;> ring
  have hsmul_t : ∀ (c : ℝ) (u : MinkowskiSpace),
      toHermitian2 (c • u) = (c : ℂ) • toHermitian2 u := fun c u => by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [toHermitian2] <;> ring
  have hadd_f : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      fromHermitian2 (X + Y) = fromHermitian2 X + fromHermitian2 Y := fun X Y => by
    ext μ; fin_cases μ <;> simp [fromHermitian2] <;> ring
  have hsmul_f : ∀ (c : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ),
      fromHermitian2 ((c : ℂ) • X) = c • fromHermitian2 X := fun c X => by
    ext μ; fin_cases μ <;> simp [fromHermitian2] <;> ring
  have hx : x = ∑ ν : Fin 4, x ν • (fun j => if j = ν then (1 : ℝ) else 0) := by
    ext j; fin_cases j <;> simp
  conv_rhs => rw [hx]
  simp only [Fin.sum_univ_four, hadd_t, hsmul_t, sl2cAct, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, hadd_f, hsmul_f]
  ext μ
  simp only [Matrix.mulVec, dotProduct, sl2cToLorentzMatrix, sl2cAct, Matrix.of_apply,
    Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem mjShellAct_one (p : MassShellLorentz.Momentum) : mjShellAct 1 p = p := by
  have h : MassShellLorentz.transposeLorentz (sl2c_to_lorentz (1 : SL2C)) = 1 :=
    Subtype.ext (by change (sl2c_to_lorentz (1 : SL2C)).val.transpose = 1; rw [map_one]; simp)
  rw [mjShellAct, h, MassShellLorentz.shellMap_one]

private theorem mjShellAct_neg_one (p : MassShellLorentz.Momentum) : mjShellAct (-1) p = p := by
  rw [mjShellAct, sl2c_to_lorentz_neg_one]
  have h : MassShellLorentz.transposeLorentz (1 : RestrictedLorentzGroup) = 1 :=
    Subtype.ext (by simp)
  rw [h, MassShellLorentz.shellMap_one]

private theorem mjShellAct_mul (A B : SL2C) (p : MassShellLorentz.Momentum) :
    mjShellAct (A * B) p = mjShellAct B (mjShellAct A p) := by
  have h : MassShellLorentz.transposeLorentz (sl2c_to_lorentz (A * B)) =
      MassShellLorentz.transposeLorentz (sl2c_to_lorentz B) *
        MassShellLorentz.transposeLorentz (sl2c_to_lorentz A) := by
    apply Subtype.ext
    change (sl2c_to_lorentz (A * B)).val.transpose =
      (sl2c_to_lorentz B).val.transpose * (sl2c_to_lorentz A).val.transpose
    rw [map_mul, RestrictedLorentzGroup.mul_val, Matrix.transpose_mul]
  rw [mjShellAct, h, MassShellLorentz.shellMap_mul 1 one_pos]
  rfl

private theorem mjP_shellAct (A : SL2C) (p : MassShellLorentz.Momentum) :
    mjP (mjShellAct A p) = A⁻¹.val * mjP p * A⁻¹.val.conjTranspose := by
  have hflip : ∀ u : MinkowskiSpace, mjFlip u = (-minkowskiMetric).mulVec u := fun u => by
    ext μ; fin_cases μ <;>
      simp [mjFlip, minkowskiMetric, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hsh : WithLp.ofLp (mjShell (mjShellAct A p)) =
      (sl2c_to_lorentz A).val.transpose.mulVec (WithLp.ofLp (mjShell p)) :=
    congrArg WithLp.ofLp (MassShellLorentz.shell_shellMap 1 one_pos
      (MassShellLorentz.transposeLorentz (sl2c_to_lorentz A)) p)
  have hvec : mjFlip (WithLp.ofLp (mjShell (mjShellAct A p))) =
      (sl2cToLorentzMatrix A⁻¹).mulVec (mjFlip (WithLp.ofLp (mjShell p))) := by
    rw [hflip, hflip, hsh, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    have hinv : sl2cToLorentzMatrix A⁻¹ =
        minkowskiMetric * (sl2c_to_lorentz A).val.transpose * minkowskiMetric := by
      have h1 : sl2cToLorentzMatrix A⁻¹ * (sl2c_to_lorentz A).val = 1 := by
        have hm := congrArg Subtype.val (map_mul sl2c_to_lorentz A⁻¹ A)
        rw [inv_mul_cancel, map_one] at hm
        exact hm.symm
      calc sl2cToLorentzMatrix A⁻¹
          = sl2cToLorentzMatrix A⁻¹ * ((sl2c_to_lorentz A).val *
              (minkowskiMetric * (sl2c_to_lorentz A).val.transpose * minkowskiMetric)) := by
            have hlt := MassShellLorentz.lorentz_transpose_metric (sl2c_to_lorentz A)
            have hr : (sl2c_to_lorentz A).val *
                (minkowskiMetric * (sl2c_to_lorentz A).val.transpose * minkowskiMetric) = 1 := by
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hlt, minkowskiMetric_sq_eq_one]
            rw [hr, Matrix.mul_one]
        _ = (sl2cToLorentzMatrix A⁻¹ * (sl2c_to_lorentz A).val) *
              (minkowskiMetric * (sl2c_to_lorentz A).val.transpose * minkowskiMetric) := by
            simp only [Matrix.mul_assoc]
        _ = minkowskiMetric * (sl2c_to_lorentz A).val.transpose * minkowskiMetric := by
            rw [h1, Matrix.one_mul]
    rw [hinv]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, minkowskiMetric_sq_eq_one,
      Matrix.mul_one]
  rw [mjP, hvec, mjSl2c_mulVec]
  exact mjToHerm_fromHerm _ (by
    rw [sl2cAct, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    change A⁻¹.val * ((mjP p).conjTranspose * A⁻¹.val.conjTranspose) =
      A⁻¹.val * (mjP p * A⁻¹.val.conjTranspose)
    rw [mjP_herm])

private theorem mjW_one (p : MassShellLorentz.Momentum) : mjW 1 p = 1 := by
  rw [mjW, mjShellAct_one, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one, mjRInv_mul_mjR]

private theorem mjW_neg_one (p : MassShellLorentz.Momentum) : mjW (-1) p = -1 := by
  rw [mjW, mjShellAct_neg_one, Matrix.SpecialLinearGroup.coe_neg,
    Matrix.SpecialLinearGroup.coe_one, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul,
    mjRInv_mul_mjR]

private theorem mjW_mul (A B : SL2C) (p : MassShellLorentz.Momentum) :
    mjW (A * B) p = mjW A p * mjW B (mjShellAct A p) := by
  simp only [mjW, mjShellAct_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (mjR (mjShellAct A p)), mjR_mul_mjRInv, Matrix.one_mul]

private theorem mjW_mul_conjTranspose (A : SL2C) (p : MassShellLorentz.Momentum) :
    mjW A p * (mjW A p).conjTranspose = 1 := by
  have h1 : A.val * mjP (mjShellAct A p) * A.val.conjTranspose = mjP p := by
    rw [mjP_shellAct A p]
    have hmul : A.val * A⁻¹.val = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hmulH : A⁻¹.val.conjTranspose * A.val.conjTranspose = 1 := by
      rw [← Matrix.conjTranspose_mul, hmul, Matrix.conjTranspose_one]
    calc A.val * (A⁻¹.val * mjP p * A⁻¹.val.conjTranspose) * A.val.conjTranspose
        = (A.val * A⁻¹.val) * mjP p * (A⁻¹.val.conjTranspose * A.val.conjTranspose) := by
          simp only [Matrix.mul_assoc]
      _ = mjP p := by rw [hmul, hmulH, Matrix.one_mul, Matrix.mul_one]
  calc mjW A p * (mjW A p).conjTranspose
      = mjRInv p * (A.val * (mjR (mjShellAct A p) * mjR (mjShellAct A p)) *
          A.val.conjTranspose) * mjRInv p := by
        simp only [mjW, Matrix.conjTranspose_mul, mjR_herm, mjRInv_herm, Matrix.mul_assoc]
    _ = mjRInv p * mjP p * mjRInv p := by rw [mjR_mul_mjR, h1]
    _ = mjRInv p * (mjR p * mjR p) * mjRInv p := by rw [mjR_mul_mjR]
    _ = (mjRInv p * mjR p) * (mjR p * mjRInv p) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [mjRInv_mul_mjR, mjR_mul_mjRInv, Matrix.mul_one]

private theorem mjW_conjTranspose_mul (A : SL2C) (p : MassShellLorentz.Momentum) :
    (mjW A p).conjTranspose * mjW A p = 1 := mul_eq_one_comm.mp (mjW_mul_conjTranspose A p)

private theorem mjSl2c_inv_conjTranspose_eps (A : SL2C) :
    A⁻¹.val.conjTranspose * mjEps = mjEps * A.val.map conj := by
  have hinv : A⁻¹.val = !![A.val 1 1, -A.val 0 1; -A.val 1 0, A.val 0 0] := by
    have hdet : A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0 = 1 := by
      have h := A.prop; rw [Matrix.det_fin_two] at h; exact h
    have hprod : A.val * !![A.val 1 1, -A.val 0 1; -A.val 1 0, A.val 0 0] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]; linear_combination hdet
      · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two]; linear_combination hdet
    have hmul : A⁻¹.val * A.val = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    calc A⁻¹.val = A⁻¹.val * (A.val * !![A.val 1 1, -A.val 0 1; -A.val 1 0, A.val 0 0]) := by
          rw [hprod, Matrix.mul_one]
      _ = !![A.val 1 1, -A.val 0 1; -A.val 1 0, A.val 0 0] := by
          rw [← Matrix.mul_assoc, hmul, Matrix.one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hinv, mjEps, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

private theorem mjW_mul_mjR_mjEps (A : SL2C) (p : MassShellLorentz.Momentum) :
    mjW A p * (mjR (mjShellAct A p) * mjEps) = (mjR p * mjEps) * A.val.map conj := by
  have hmul : A.val * A⁻¹.val = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  calc mjW A p * (mjR (mjShellAct A p) * mjEps)
      = mjRInv p * A.val * (mjR (mjShellAct A p) * mjR (mjShellAct A p)) * mjEps := by
        simp only [mjW, Matrix.mul_assoc]
    _ = mjRInv p * (A.val * mjP (mjShellAct A p)) * mjEps := by
        rw [mjR_mul_mjR]; simp only [Matrix.mul_assoc]
    _ = mjRInv p * ((A.val * A⁻¹.val) * mjP p * A⁻¹.val.conjTranspose) * mjEps := by
        rw [mjP_shellAct]; simp only [Matrix.mul_assoc]
    _ = (mjRInv p * (mjR p * mjR p)) * (A⁻¹.val.conjTranspose * mjEps) := by
        rw [hmul, Matrix.one_mul, ← mjR_mul_mjR]; simp only [Matrix.mul_assoc]
    _ = (mjR p * mjEps) * A.val.map conj := by
        rw [← Matrix.mul_assoc (mjRInv p), mjRInv_mul_mjR, Matrix.one_mul,
          mjSl2c_inv_conjTranspose_eps, Matrix.mul_assoc]

private theorem mjEpsH_mjP_mjEps (p : MassShellLorentz.Momentum) :
    mjEps.conjTranspose * mjP p * mjEps = (mjPInv p).transpose := by
  obtain ⟨a00, a01, a10, a11⟩ := mjP_entries p
  obtain ⟨b00, b01, b10, b11⟩ := mjPInv_entries p
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mjEps, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      a00, a01, a10, a11, b00, b01, b10, b11] <;> ring

private theorem mjRInv_entry_norm_le (p : MassShellLorentz.Momentum) (r c : Fin 2) :
    ‖mjRInv p r c‖ ≤ 2 * MassShellLorentz.energy 1 p := by
  have hω : 1 ≤ MassShellLorentz.energy 1 p := mjEnergy_ge_one p
  have hsc : mjScale p ≤ 1 / 2 := by
    rw [mjScale, one_div]
    refine inv_anti₀ (by norm_num) ?_
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    conv_lhs => rw [h4]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsc_nn : 0 ≤ mjScale p := by unfold mjScale; positivity
  have hp_le : ∀ k : Fin 3, |p k| ≤ MassShellLorentz.energy 1 p := fun k => by
    have h1 := PiLp.norm_apply_le p k
    have h2 : ‖p‖ ≤ MassShellLorentz.energy 1 p := by
      have hsq := MassShellLorentz.energy_sq one_pos p
      nlinarith [norm_nonneg p, MassShellLorentz.energy_pos one_pos p]
    simpa [Real.norm_eq_abs] using h1.trans h2
  have hnorm_p12 : ‖(p 0 : ℂ) - (p 1 : ℂ) * Complex.I‖ ≤ MassShellLorentz.energy 1 p ∧
      ‖(p 0 : ℂ) + (p 1 : ℂ) * Complex.I‖ ≤ MassShellLorentz.energy 1 p := by
    have hsq := mjEnergy_sq_coords p
    have hsub : ‖(p 0 : ℂ) - (p 1 : ℂ) * Complex.I‖ ^ 2 ≤ MassShellLorentz.energy 1 p ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.sub_im, Complex.mul_im]
      nlinarith [sq_nonneg (p 2)]
    have hadd : ‖(p 0 : ℂ) + (p 1 : ℂ) * Complex.I‖ ^ 2 ≤ MassShellLorentz.energy 1 p ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.add_im, Complex.mul_im]
      nlinarith [sq_nonneg (p 2)]
    exact ⟨by nlinarith [norm_nonneg ((p 0 : ℂ) - (p 1 : ℂ) * Complex.I),
        MassShellLorentz.energy_pos one_pos p],
      by nlinarith [norm_nonneg ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I),
        MassShellLorentz.energy_pos one_pos p]⟩
  obtain ⟨b00, b01, b10, b11⟩ := mjPInv_entries p
  have hle_ent : ‖(mjPInv p + 1) r c‖ ≤ 3 * MassShellLorentz.energy 1 p := by
    fin_cases r <;> fin_cases c
    · change ‖mjPInv p 0 0 + 1‖ ≤ _
      rw [b00]
      have hcast : (MassShellLorentz.energy 1 p : ℂ) + (p 2 : ℂ) + 1 =
          ((MassShellLorentz.energy 1 p + p 2 + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [(abs_le.mp (hp_le 2)).1])]
      linarith [(abs_le.mp (hp_le 2)).2]
    · change ‖mjPInv p 0 1 + 0‖ ≤ _
      rw [b01, add_zero]; linarith [hnorm_p12.1]
    · change ‖mjPInv p 1 0 + 0‖ ≤ _
      rw [b10, add_zero]; linarith [hnorm_p12.2]
    · change ‖mjPInv p 1 1 + 1‖ ≤ _
      rw [b11]
      have hcast : (MassShellLorentz.energy 1 p : ℂ) - (p 2 : ℂ) + 1 =
          ((MassShellLorentz.energy 1 p - p 2 + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [(abs_le.mp (hp_le 2)).2])]
      linarith [(abs_le.mp (hp_le 2)).1]
  rw [mjRInv, Matrix.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hsc_nn]
  nlinarith

private theorem mjREps_entry_norm_le (p : MassShellLorentz.Momentum) (r c : Fin 2) :
    ‖(mjR p * mjEps) r c‖ ≤ 2 * MassShellLorentz.energy 1 p := by
  have hE : MassShellLorentz.energy 1 (-p) = MassShellLorentz.energy 1 p := by
    simp [MassShellLorentz.energy]
  have hneg : mjR p = mjRInv (-p) := by
    have hS : mjScale (-p) = mjScale p := by simp [mjScale, hE]
    obtain ⟨a00, a01, a10, a11⟩ := mjP_entries p
    obtain ⟨b00, b01, b10, b11⟩ := mjPInv_entries (-p)
    have hP : mjP p = mjPInv (-p) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [a00, a01, a10, a11, b00, b01, b10, b11, hE] <;> ring
    rw [mjR, mjRInv, hS, hP]
  rw [hneg]
  fin_cases r <;> fin_cases c
  · simpa [mjEps, Matrix.mul_apply, Fin.sum_univ_two, hE] using mjRInv_entry_norm_le (-p) 0 1
  · simpa [mjEps, Matrix.mul_apply, Fin.sum_univ_two, hE] using mjRInv_entry_norm_le (-p) 0 0
  · simpa [mjEps, Matrix.mul_apply, Fin.sum_univ_two, hE] using mjRInv_entry_norm_le (-p) 1 1
  · simpa [mjEps, Matrix.mul_apply, Fin.sum_univ_two, hE] using mjRInv_entry_norm_le (-p) 1 0

private theorem mjP_continuous (r c : Fin 2) : Continuous fun p => mjP p r c := by
  have hcE : Continuous (MassShellLorentz.energy 1) :=
    (MassShellLorentz.energy_contDiff one_pos).continuous
  have hcp : ∀ k : Fin 3, Continuous fun p : MassShellLorentz.Momentum => p k := fun k =>
    PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k
  fin_cases r <;> fin_cases c
  · change Continuous fun p => mjP p 0 0
    have heq : (fun p => mjP p 0 0) = fun p => (MassShellLorentz.energy 1 p : ℂ) - (p 2 : ℂ) :=
      funext fun p => (mjP_entries p).1
    rw [heq]; fun_prop
  · change Continuous fun p => mjP p 0 1
    have heq : (fun p => mjP p 0 1) = fun p => -(p 0 : ℂ) + (p 1 : ℂ) * Complex.I :=
      funext fun p => (mjP_entries p).2.1
    rw [heq]; fun_prop
  · change Continuous fun p => mjP p 1 0
    have heq : (fun p => mjP p 1 0) = fun p => -(p 0 : ℂ) - (p 1 : ℂ) * Complex.I :=
      funext fun p => (mjP_entries p).2.2.1
    rw [heq]; fun_prop
  · change Continuous fun p => mjP p 1 1
    have heq : (fun p => mjP p 1 1) = fun p => (MassShellLorentz.energy 1 p : ℂ) + (p 2 : ℂ) :=
      funext fun p => (mjP_entries p).2.2.2
    rw [heq]; fun_prop

private theorem mjPInv_continuous (r c : Fin 2) : Continuous fun p => mjPInv p r c := by
  have hcE : Continuous (MassShellLorentz.energy 1) :=
    (MassShellLorentz.energy_contDiff one_pos).continuous
  have hcp : ∀ k : Fin 3, Continuous fun p : MassShellLorentz.Momentum => p k := fun k =>
    PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k
  fin_cases r <;> fin_cases c
  · change Continuous fun p => mjPInv p 0 0
    have heq : (fun p => mjPInv p 0 0) = fun p => (MassShellLorentz.energy 1 p : ℂ) + (p 2 : ℂ) :=
      funext fun p => (mjPInv_entries p).1
    rw [heq]; fun_prop
  · change Continuous fun p => mjPInv p 0 1
    have heq : (fun p => mjPInv p 0 1) = fun p => (p 0 : ℂ) - (p 1 : ℂ) * Complex.I :=
      funext fun p => (mjPInv_entries p).2.1
    rw [heq]; fun_prop
  · change Continuous fun p => mjPInv p 1 0
    have heq : (fun p => mjPInv p 1 0) = fun p => (p 0 : ℂ) + (p 1 : ℂ) * Complex.I :=
      funext fun p => (mjPInv_entries p).2.2.1
    rw [heq]; fun_prop
  · change Continuous fun p => mjPInv p 1 1
    have heq : (fun p => mjPInv p 1 1) = fun p => (MassShellLorentz.energy 1 p : ℂ) - (p 2 : ℂ) :=
      funext fun p => (mjPInv_entries p).2.2.2
    rw [heq]; fun_prop

private theorem mjScale_continuous : Continuous mjScale := by
  have hcE : Continuous (MassShellLorentz.energy 1) :=
    (MassShellLorentz.energy_contDiff one_pos).continuous
  refine Continuous.inv₀
    (Real.continuous_sqrt.comp (continuous_const.mul (hcE.add continuous_const)))
    fun p => ne_of_gt (Real.sqrt_pos.mpr (by linarith [MassShellLorentz.energy_pos one_pos p]))

private theorem mjR_continuous (r c : Fin 2) : Continuous fun p => mjR p r c := by
  have h1 := mjP_continuous r c
  have h2 := mjScale_continuous
  change Continuous fun p =>
    ((mjScale p : ℝ) : ℂ) * (mjP p r c + (1 : Matrix (Fin 2) (Fin 2) ℂ) r c)
  fun_prop

private theorem mjRInv_continuous (r c : Fin 2) : Continuous fun p => mjRInv p r c := by
  have h1 := mjPInv_continuous r c
  have h2 := mjScale_continuous
  change Continuous fun p =>
    ((mjScale p : ℝ) : ℂ) * (mjPInv p r c + (1 : Matrix (Fin 2) (Fin 2) ℂ) r c)
  fun_prop

private theorem mjW_continuous (A : SL2C) (r c : Fin 2) : Continuous fun p => mjW A p r c := by
  have hact : Continuous (mjShellAct A) :=
    (MassShellLorentz.shellHomeomorph 1 one_pos
      (MassShellLorentz.transposeLorentz (sl2c_to_lorentz A))).continuous
  have hR : ∀ i j, Continuous fun p => mjR (mjShellAct A p) i j := fun i j =>
    (mjR_continuous i j).comp hact
  have hRI : ∀ i j, Continuous fun p => mjRInv p i j := mjRInv_continuous
  simp only [mjW, Matrix.mul_apply, Fin.sum_univ_two]
  fun_prop

private abbrev mjX : Type := MassShellLorentz.Momentum × Fin 2

private abbrev mjNu : Measure mjX := (massShellMeasure 1 one_pos).prod Measure.count

private abbrev mjH1 : Type := Lp ℂ 2 mjNu

private theorem mjMeasure_sigmaFinite : SigmaFinite (massShellMeasure 1 one_pos) :=
  massShellMeasure_sigmaFinite 1 one_pos

private theorem mjNu_sigmaFinite : SigmaFinite mjNu := by
  have : SigmaFinite (massShellMeasure 1 one_pos) := mjMeasure_sigmaFinite
  exact Measure.prod.instSigmaFinite

private theorem mjShell_eq_embed : mjShell = massShellEmbed 1 one_pos :=
  funext fun p => by ext i; exact Fin.cases rfl (fun _ => rfl) i

private theorem mjNu_apply_eq_sum {A : Set mjX} (hA : MeasurableSet A) :
    mjNu A = ∑ s : Fin 2, massShellMeasure 1 one_pos ((fun p => (p, s)) ⁻¹' A) := by
  have : SigmaFinite (massShellMeasure 1 one_pos) := mjMeasure_sigmaFinite
  rw [Measure.prod_apply hA]
  have hpt : ∀ p, Measure.count (Prod.mk p ⁻¹' A) =
      ∑ s : Fin 2, ((fun q => (q, s)) ⁻¹' A).indicator (1 : MassShellLorentz.Momentum → ℝ≥0∞) p :=
    fun p => by
      rw [← lintegral_indicator_one (measurable_prodMk_left hA), lintegral_count, tsum_fintype]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : (p, s) ∈ A <;> simp [hs]
  simp_rw [hpt, Fin.sum_univ_two]
  have hm0 : Measurable (fun p : MassShellLorentz.Momentum => (p, (0 : Fin 2))) :=
    measurable_id.prodMk measurable_const
  have hm1 : Measurable (fun p : MassShellLorentz.Momentum => (p, (1 : Fin 2))) :=
    measurable_id.prodMk measurable_const
  rw [lintegral_add_left (measurable_one.indicator (hA.preimage hm0)),
    lintegral_indicator_one (hA.preimage hm0), lintegral_indicator_one (hA.preimage hm1)]

private theorem mjQmp_slice (s : Fin 2) :
    QuasiMeasurePreserving (fun p : MassShellLorentz.Momentum => (p, s))
      (massShellMeasure 1 one_pos) mjNu := by
  have hm : Measurable (fun p : MassShellLorentz.Momentum => (p, s)) :=
    measurable_id.prodMk measurable_const
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_⟩
  rw [mjNu_apply_eq_sum hA, Finset.sum_eq_zero_iff] at h0
  rw [Measure.map_apply hm hA]
  exact h0 s (Finset.mem_univ s)

private def mjPhase (a : MinkowskiSpace) (p : MassShellLorentz.Momentum) : ℂ :=
  Complex.exp ((2 * Real.pi * inner ℝ (WithLp.toLp 2 a) (mjShell p) : ℝ) * Complex.I)

private theorem mjPhase_norm (a : MinkowskiSpace) (p : MassShellLorentz.Momentum) :
    ‖mjPhase a p‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem mjPhase_continuous (a : MinkowskiSpace) : Continuous (mjPhase a) := by
  have hsh : Continuous mjShell := mjShell_eq_embed.symm ▸ massShellEmbed_continuous 1 one_pos
  unfold mjPhase
  fun_prop

private def mjU1Fn (g : PoincareCover) (ξ : mjH1) (x : mjX) : ℂ :=
  mjPhase g.1 x.1 * ∑ r : Fin 2, mjW g.2 x.1 x.2 r * ξ (mjShellAct g.2 x.1, r)

private theorem mjMeasurePreserving_shellAct (A : SL2C) :
    MeasurePreserving (mjShellAct A)
      (massShellMeasure 1 one_pos) (massShellMeasure 1 one_pos) :=
  MassShellLorentz.measurePreserving_shellMap 1 one_pos
    (MassShellLorentz.transposeLorentz (sl2c_to_lorentz A))

private theorem mjMeasurePreserving_act (A : SL2C) :
    MeasurePreserving (fun x : mjX => (mjShellAct A x.1, x.2)) mjNu mjNu := by
  have : SigmaFinite (massShellMeasure 1 one_pos) := mjMeasure_sigmaFinite
  exact (mjMeasurePreserving_shellAct A).prod (MeasurePreserving.id _)

private theorem mjQmp_spin (A : SL2C) (r : Fin 2) :
    QuasiMeasurePreserving (fun x : mjX => (mjShellAct A x.1, r)) mjNu mjNu := by
  have hmp := mjMeasurePreserving_shellAct A
  have hcomp : Measurable (fun x : mjX => (mjShellAct A x.1, r)) :=
    (hmp.measurable.comp measurable_fst).prodMk measurable_const
  have hmr : Measurable (fun p : MassShellLorentz.Momentum => (p, r)) :=
    measurable_id.prodMk measurable_const
  refine ⟨hcomp.aemeasurable, Measure.AbsolutelyContinuous.mk fun A' hA' h0 => ?_⟩
  rw [Measure.map_apply hcomp hA', mjNu_apply_eq_sum (hcomp hA')]
  rw [mjNu_apply_eq_sum hA', Finset.sum_eq_zero_iff] at h0
  refine Finset.sum_eq_zero fun s _ => ?_
  have hpre : (fun p => (p, s)) ⁻¹' ((fun x : mjX => (mjShellAct A x.1, r)) ⁻¹' A') =
      mjShellAct A ⁻¹' ((fun p => (p, r)) ⁻¹' A') := rfl
  rw [hpre, ← Measure.map_apply hmp.measurable (hA'.preimage hmr), hmp.map_eq]
  exact h0 r (Finset.mem_univ r)

private theorem mjU1Fn_norm_sum (g : PoincareCover) (ξ : mjH1) (p : MassShellLorentz.Momentum) :
    ∑ s : Fin 2, ‖mjU1Fn g ξ (p, s)‖ ^ 2 = ∑ r : Fin 2, ‖ξ (mjShellAct g.2 p, r)‖ ^ 2 := by
  have hc : (∑ s : Fin 2, (‖∑ r : Fin 2, mjW g.2 p s r * ξ (mjShellAct g.2 p, r)‖ ^ 2 : ℂ)) =
      ∑ r : Fin 2, (‖ξ (mjShellAct g.2 p, r)‖ ^ 2 : ℂ) := by
    have h1 : ∀ z : ℂ, (‖z‖ ^ 2 : ℂ) = conj z * z := fun z => by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp_rw [h1, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h2 : ∀ r₁ : Fin 2, ∑ s : Fin 2, ∑ r₂ : Fin 2,
        conj (mjW g.2 p s r₁) * conj (ξ (mjShellAct g.2 p, r₁)) *
          (mjW g.2 p s r₂ * ξ (mjShellAct g.2 p, r₂)) =
        ∑ r₂ : Fin 2, ((mjW g.2 p).conjTranspose * mjW g.2 p) r₁ r₂ *
          (conj (ξ (mjShellAct g.2 p, r₁)) * ξ (mjShellAct g.2 p, r₂)) := fun r₁ => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Matrix.conjTranspose_apply, Complex.star_def]
      ring
    simp_rw [h2, mjW_conjTranspose_mul, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [mjU1Fn, norm_mul, mjPhase_norm, one_mul]
  exact_mod_cast hc

private theorem mjU1Fn_memLp (g : PoincareCover) (ξ : mjH1) :
    MemLp (mjU1Fn g ξ) 2 mjNu := by
  have : SigmaFinite (massShellMeasure 1 one_pos) := mjMeasure_sigmaFinite
  have hmp := mjMeasurePreserving_act g.2
  have hmeas : AEStronglyMeasurable (mjU1Fn g ξ) mjNu := by
    unfold mjU1Fn
    refine ((mjPhase_continuous g.1).comp continuous_fst).aestronglyMeasurable.mul ?_
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun r _ => ?_
    have hcW : Continuous fun x : mjX => mjW g.2 x.1 x.2 r := by
      refine continuous_iff_continuousAt.mpr fun ⟨p, s⟩ => ?_
      have hopen : {q : mjX | q.2 = s} ∈ 𝓝 (p, s) :=
        ((isOpen_discrete ({s} : Set (Fin 2))).preimage continuous_snd).mem_nhds rfl
      refine ((mjW_continuous g.2 s r).comp continuous_fst).continuousAt.congr ?_
      filter_upwards [hopen] with q hq
      change mjW g.2 q.1 s r = mjW g.2 q.1 q.2 r
      rw [hq]
    exact hcW.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable ξ).comp_quasiMeasurePreserving (mjQmp_spin g.2 r))
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hint_pull : Integrable (fun x : mjX => ‖ξ (mjShellAct g.2 x.1, x.2)‖ ^ 2) mjNu :=
    ((Lp.memLp ξ).comp_measurePreserving hmp).norm.integrable_sq
  have hmeas_sq : AEStronglyMeasurable (fun x : mjX => ‖mjU1Fn g ξ x‖ ^ 2) mjNu :=
    hmeas.norm.pow 2
  have hlint : ∫⁻ x : mjX, ENNReal.ofReal (‖mjU1Fn g ξ x‖ ^ 2) ∂mjNu < ⊤ := by
    rw [lintegral_prod _ hmeas_sq.aemeasurable.ennreal_ofReal]
    have hpt : ∀ p, (∫⁻ s : Fin 2, ENNReal.ofReal (‖mjU1Fn g ξ (p, s)‖ ^ 2) ∂Measure.count) =
        ∫⁻ r : Fin 2, ENNReal.ofReal (‖ξ (mjShellAct g.2 p, r)‖ ^ 2) ∂Measure.count := fun p => by
      simp only [lintegral_count, tsum_fintype,
        ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), mjU1Fn_norm_sum g ξ p]
    simp_rw [hpt]
    rw [← lintegral_prod _ hint_pull.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    refine lt_of_eq_of_lt ?_ hint_pull.hasFiniteIntegral
    refine lintegral_congr fun x => ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
  exact ⟨hmeas_sq, by
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hlint⟩

private theorem mjU1Fn_norm_sq (g : PoincareCover) (ξ : mjH1) :
    ∫ x : mjX, ‖mjU1Fn g ξ x‖ ^ 2 ∂mjNu = ∫ x : mjX, ‖ξ x‖ ^ 2 ∂mjNu := by
  have : SigmaFinite (massShellMeasure 1 one_pos) := mjMeasure_sigmaFinite
  have hmem := mjU1Fn_memLp g ξ
  have hmp := mjMeasurePreserving_act g.2
  have hint_lhs : Integrable (fun x : mjX => ‖mjU1Fn g ξ x‖ ^ 2) mjNu :=
    hmem.norm.integrable_sq
  have hint_pull : Integrable (fun x : mjX => ‖ξ (mjShellAct g.2 x.1, x.2)‖ ^ 2) mjNu :=
    ((Lp.memLp ξ).comp_measurePreserving hmp).norm.integrable_sq
  rw [integral_prod _ hint_lhs]
  have hpt : ∀ p, (∫ s : Fin 2, ‖mjU1Fn g ξ (p, s)‖ ^ 2 ∂Measure.count) =
      ∫ r : Fin 2, ‖ξ (mjShellAct g.2 p, r)‖ ^ 2 ∂Measure.count := fun p => by
    simp only [integral_fintype Integrable.of_finite, Measure.real, Measure.count_singleton,
      ENNReal.toReal_one, one_smul]
    exact mjU1Fn_norm_sum g ξ p
  simp_rw [hpt]
  rw [← integral_prod _ hint_pull]
  have hm_ξ : AEStronglyMeasurable (fun x : mjX => ‖ξ x‖ ^ 2) (Measure.map
      (fun x : mjX => (mjShellAct g.2 x.1, x.2)) mjNu) := by
    rw [hmp.map_eq]
    exact (Lp.memLp ξ).norm.integrable_sq.aestronglyMeasurable
  rw [← integral_map hmp.measurable.aemeasurable hm_ξ, hmp.map_eq]

private theorem mjInner_self_eq (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : E) : ⟪x, x⟫_ℂ = (‖x‖ : ℂ) ^ 2 :=
  @inner_self_eq_norm_sq_to_K ℂ E _ _ _ x

private theorem mjH1_norm_sq (ξ : mjH1) : ‖ξ‖ ^ 2 = ∫ x : mjX, ‖ξ x‖ ^ 2 ∂mjNu := by
  have h1 : (‖ξ‖ : ℂ) ^ 2 = ⟪ξ, ξ⟫_ℂ := (mjInner_self_eq mjH1 ξ).symm
  rw [L2.inner_def] at h1
  have h2 : (∫ x : mjX, ⟪ξ x, ξ x⟫_ℂ ∂mjNu) = ((∫ x : mjX, ‖ξ x‖ ^ 2 ∂mjNu : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [mjInner_self_eq ℂ (ξ x), Complex.ofReal_pow]
  rw [h2, ← Complex.ofReal_pow] at h1
  exact_mod_cast h1

private def mjU1 (g : PoincareCover) : mjH1 →ₗᵢ[ℂ] mjH1 where
  toFun ξ := (mjU1Fn_memLp g ξ).toLp (mjU1Fn g ξ)
  map_add' ξ η := by
    apply Lp.ext
    have h0 := (mjQmp_spin g.2 0).ae (Lp.coeFn_add ξ η)
    have h1 := (mjQmp_spin g.2 1).ae (Lp.coeFn_add ξ η)
    filter_upwards [(mjU1Fn_memLp g (ξ + η)).coeFn_toLp,
      Lp.coeFn_add ((mjU1Fn_memLp g ξ).toLp _) ((mjU1Fn_memLp g η).toLp _),
      (mjU1Fn_memLp g ξ).coeFn_toLp, (mjU1Fn_memLp g η).coeFn_toLp, h0, h1]
      with x hxy hadd hx hy hq0 hq1
    rw [hxy, hadd, Pi.add_apply, hx, hy]
    simp only [mjU1Fn, Fin.sum_univ_two, Pi.add_apply] at hq0 hq1 ⊢
    rw [hq0, hq1]
    ring
  map_smul' c ξ := by
    apply Lp.ext
    have h0 := (mjQmp_spin g.2 0).ae (Lp.coeFn_smul c ξ)
    have h1 := (mjQmp_spin g.2 1).ae (Lp.coeFn_smul c ξ)
    filter_upwards [(mjU1Fn_memLp g (c • ξ)).coeFn_toLp,
      Lp.coeFn_smul c ((mjU1Fn_memLp g ξ).toLp _), (mjU1Fn_memLp g ξ).coeFn_toLp, h0, h1]
      with x hcx hsm hx hq0 hq1
    change (mjU1Fn_memLp g (c • ξ)).toLp _ x = (c • (mjU1Fn_memLp g ξ).toLp _) x
    rw [hcx, hsm, Pi.smul_apply, smul_eq_mul, hx]
    simp only [mjU1Fn, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hq0 hq1 ⊢
    rw [hq0, hq1]
    ring
  norm_map' ξ := by
    have hsq : ‖(mjU1Fn_memLp g ξ).toLp (mjU1Fn g ξ)‖ ^ 2 = ‖ξ‖ ^ 2 := by
      rw [mjH1_norm_sq, mjH1_norm_sq, ← mjU1Fn_norm_sq g ξ]
      refine integral_congr_ae ?_
      filter_upwards [(mjU1Fn_memLp g ξ).coeFn_toLp] with x hx
      rw [hx]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

private theorem mjU1_coeFn (g : PoincareCover) (ξ : mjH1) :
    (mjU1 g ξ : mjX → ℂ) =ᵐ[mjNu] mjU1Fn g ξ := (mjU1Fn_memLp g ξ).coeFn_toLp

private theorem mjU1_one : mjU1 1 = LinearIsometry.id := by
  apply LinearIsometry.ext; intro ξ
  apply Lp.ext
  filter_upwards [mjU1_coeFn 1 ξ] with x hx
  rw [hx]
  change mjPhase 0 x.1 * ∑ r : Fin 2, mjW 1 x.1 x.2 r * ξ (mjShellAct 1 x.1, r) = ξ x
  have hp0 : mjPhase 0 x.1 = 1 := by simp [mjPhase]
  rw [hp0, one_mul, mjW_one, mjShellAct_one]
  simp [Matrix.one_apply]

private theorem mjU1_mul (g h : PoincareCover) : mjU1 (g * h) = (mjU1 g).comp (mjU1 h) := by
  apply LinearIsometry.ext; intro ξ
  apply Lp.ext
  have h0 := (mjQmp_spin g.2 0).ae (mjU1_coeFn h ξ)
  have h1 := (mjQmp_spin g.2 1).ae (mjU1_coeFn h ξ)
  filter_upwards [mjU1_coeFn (g * h) ξ, mjU1_coeFn g (mjU1 h ξ), h0, h1] with x hgh hg hq0 hq1
  change (mjU1 (g * h) ξ) x = (mjU1 g (mjU1 h ξ)) x
  rw [hgh, hg]
  simp only [mjU1Fn, Fin.sum_univ_two] at hq0 hq1 ⊢
  rw [hq0, hq1]
  have hphase : mjPhase (g * h).1 x.1 = mjPhase g.1 x.1 * mjPhase h.1 (mjShellAct g.2 x.1) := by
    rw [mjPhase, mjPhase, mjPhase, ← Complex.exp_add]
    congr 1
    have hmul1 : (g * h).1 = g.1 + lorentzAction (sl2c_to_lorentz g.2) h.1 := rfl
    have hip : inner ℝ (WithLp.toLp 2 (lorentzAction (sl2c_to_lorentz g.2) h.1)) (mjShell x.1) =
        inner ℝ (WithLp.toLp 2 h.1) (mjShell (mjShellAct g.2 x.1)) := by
      have hsh : mjShell (mjShellAct g.2 x.1) =
          Matrix.toEuclideanLin (sl2c_to_lorentz g.2).val.transpose (mjShell x.1) :=
        MassShellLorentz.shell_shellMap 1 one_pos
          (MassShellLorentz.transposeLorentz (sl2c_to_lorentz g.2)) x.1
      rw [hsh]
      change ∑ μ : Fin 4, mjShell x.1 μ * ((sl2c_to_lorentz g.2).val.mulVec h.1) μ =
        ∑ ν : Fin 4, ((sl2c_to_lorentz g.2).val.transpose.mulVec (WithLp.ofLp (mjShell x.1))) ν *
          h.1 ν
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    rw [hmul1]
    have hadd : (WithLp.toLp 2 (g.1 + lorentzAction (sl2c_to_lorentz g.2) h.1) :
        EuclideanSpace ℝ (Fin 4)) =
        WithLp.toLp 2 g.1 + WithLp.toLp 2 (lorentzAction (sl2c_to_lorentz g.2) h.1) := rfl
    rw [hadd, inner_add_left, hip]
    push_cast
    ring
  have hm1 : (g * h).2 = g.2 * h.2 := rfl
  rw [hphase, hm1, mjW_mul, mjShellAct_mul]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  ring

private def mjFreq (i : Fin 4) (x : mjX) : ℝ := 2 * Real.pi * mjShell x.1 i

private theorem mjFreq_measurable (i : Fin 4) : Measurable (mjFreq i) :=
  (ScalarJointSpectralConstruction.measurable_frequency 1 i).comp measurable_fst

private theorem mjU1_shift_axis (i : Fin 4) (t : ℝ) :
    mjU1 ((Pi.single i t : MinkowskiSpace), (1 : SL2C)) =
      SymmetricL2Realization.phaseIsometry mjNu (mjFreq i) (mjFreq_measurable i) t := by
  apply LinearIsometry.ext; intro ξ
  apply Lp.ext
  filter_upwards [mjU1_coeFn ((Pi.single i t : MinkowskiSpace), (1 : SL2C)) ξ,
    UnboundedOperator.phaseL2_coeFn (mjFreq i) (mjFreq_measurable i) t ξ] with x hx hp
  change (mjU1 ((Pi.single i t : MinkowskiSpace), (1 : SL2C)) ξ) x =
    (UnboundedOperator.phaseL2 (mjFreq i) (mjFreq_measurable i) t ξ) x
  rw [hx, hp]
  change mjPhase (Pi.single i t) x.1 *
      ∑ r : Fin 2, mjW 1 x.1 x.2 r * ξ (mjShellAct 1 x.1, r) =
    UnboundedOperator.phaseSymbol (mjFreq i) t x * ξ x
  rw [mjW_one, mjShellAct_one]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  congr 1
  rw [mjPhase, UnboundedOperator.phaseSymbol, mjFreq]
  congr 1
  have hip : inner ℝ (WithLp.toLp 2 (Pi.single i t : MinkowskiSpace)) (mjShell x.1) =
      t * mjShell x.1 i := by
    change ∑ μ : Fin 4, mjShell x.1 μ * (Pi.single i t : MinkowskiSpace) μ = t * mjShell x.1 i
    simp only [Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  rw [hip]
  push_cast
  ring

private theorem mjSlice_memLp (s : Fin 2) (f : mjH1) :
    MemLp (fun p : MassShellLorentz.Momentum => f (p, s)) 2 (massShellMeasure 1 one_pos) := by
  have : SigmaFinite (massShellMeasure 1 one_pos) := mjMeasure_sigmaFinite
  have : SigmaFinite mjNu := mjNu_sigmaFinite
  have hm : AEStronglyMeasurable (fun p : MassShellLorentz.Momentum => f (p, s))
      (massShellMeasure 1 one_pos) :=
    (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving (mjQmp_slice s)
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
  have hi : Integrable (fun p : MassShellLorentz.Momentum =>
      ∫ r : Fin 2, ‖f (p, r)‖ ^ 2 ∂Measure.count) (massShellMeasure 1 one_pos) :=
    ((Lp.memLp f).norm.integrable_sq).integral_prod_left
  refine hi.mono' (hm.norm.pow 2) (Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), integral_fintype Integrable.of_finite]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  exact Finset.single_le_sum (fun r _ => sq_nonneg ‖f (p, r)‖) (Finset.mem_univ s)

private def mjSlice (s : Fin 2) (f : mjH1) : Lp ℂ 2 (massShellMeasure 1 one_pos) :=
  (mjSlice_memLp s f).toLp _

private theorem mjSlice_coeFn (s : Fin 2) (f : mjH1) :
    (mjSlice s f : MassShellLorentz.Momentum → ℂ) =ᵐ[massShellMeasure 1 one_pos]
      fun p => f (p, s) := (mjSlice_memLp s f).coeFn_toLp

private theorem mjH1_inner_eq_sum_slice (ξ φ : mjH1) :
    ⟪ξ, φ⟫_ℂ = ∑ s : Fin 2, ⟪mjSlice s ξ, mjSlice s φ⟫_ℂ := by
  have : SigmaFinite (massShellMeasure 1 one_pos) := mjMeasure_sigmaFinite
  have : SigmaFinite mjNu := mjNu_sigmaFinite
  rw [L2.inner_def, integral_prod _ (L2.integrable_inner ξ φ)]
  have hpt : ∀ p, (∫ s : Fin 2, ⟪ξ (p, s), φ (p, s)⟫_ℂ ∂Measure.count) =
      ∑ s : Fin 2, ⟪ξ (p, s), φ (p, s)⟫_ℂ := fun p => by
    rw [integral_fintype Integrable.of_finite]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  simp_rw [hpt]
  have hint_s : ∀ s : Fin 2, Integrable (fun p => ⟪ξ (p, s), φ (p, s)⟫_ℂ)
      (massShellMeasure 1 one_pos) := fun s =>
    (L2.integrable_inner (mjSlice s ξ) (mjSlice s φ)).congr (by
      filter_upwards [mjSlice_coeFn s ξ, mjSlice_coeFn s φ] with p h1 h2
      rw [h1, h2])
  have hsum : ∀ s : Fin 2, (∫ p, ⟪ξ (p, s), φ (p, s)⟫_ℂ ∂massShellMeasure 1 one_pos) =
      ⟪mjSlice s ξ, mjSlice s φ⟫_ℂ := fun s => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [mjSlice_coeFn s ξ, mjSlice_coeFn s φ] with p h1 h2
    rw [h1, h2]
  simp only [Fin.sum_univ_two]
  rw [integral_add (hint_s 0) (hint_s 1), hsum 0, hsum 1]

private theorem mjU1_weakMixing (ξ η : mjH1) :
    Tendsto (fun t : ℝ => ⟪ξ, mjU1 ((Pi.single 1 t : MinkowskiSpace), (1 : SL2C)) η⟫_ℂ)
      atTop (𝓝 0) := by
  let ω1 : MassShellLorentz.Momentum → ℝ := fun p =>
    2 * Real.pi * inner ℝ p (EuclideanSpace.single 0 1)
  have hω1 : Measurable ω1 := by unfold ω1; fun_prop
  have hslice : ∀ (t : ℝ) (s : Fin 2),
      mjSlice s (mjU1 ((Pi.single 1 t : MinkowskiSpace), (1 : SL2C)) η) =
        UnboundedOperator.phaseL2 ω1 hω1 t (mjSlice s η) := fun t s => by
    rw [mjU1_shift_axis 1 t]
    apply Lp.ext
    filter_upwards [mjSlice_coeFn s
        (SymmetricL2Realization.phaseIsometry mjNu (mjFreq 1) (mjFreq_measurable 1) t η),
      (mjQmp_slice s).ae
        (UnboundedOperator.phaseL2_coeFn (mjFreq 1) (mjFreq_measurable 1) t η),
      mjSlice_coeFn s η,
      UnboundedOperator.phaseL2_coeFn ω1 hω1 t (mjSlice s η)] with p hp0 hp1 hp2 hp3
    rw [hp0]
    change (UnboundedOperator.phaseL2 (mjFreq 1) (mjFreq_measurable 1) t η) (p, s) =
      (UnboundedOperator.phaseL2 ω1 hω1 t (mjSlice s η)) p
    rw [hp1, hp3, hp2]
    have hinner : inner ℝ p (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = p 0 := by
      rw [EuclideanSpace.inner_single_right]; simp
    simp only [UnboundedOperator.phaseSymbol, mjFreq, ω1, hinner, mjShell_one]
  have heq : ∀ t : ℝ, ⟪ξ, mjU1 ((Pi.single 1 t : MinkowskiSpace), (1 : SL2C)) η⟫_ℂ =
      ∑ s : Fin 2, ⟪mjSlice s ξ, UnboundedOperator.phaseL2 ω1 hω1 t (mjSlice s η)⟫_ℂ := fun t => by
    rw [mjH1_inner_eq_sum_slice]
    exact Finset.sum_congr rfl fun s _ => by rw [hslice t s]
  simp_rw [heq]
  have hterm : ∀ s : Fin 2, Tendsto
      (fun t : ℝ => ⟪mjSlice s ξ, UnboundedOperator.phaseL2 ω1 hω1 t (mjSlice s η)⟫_ℂ)
      atTop (𝓝 0) := fun s =>
    UnboundedOperator.tendsto_inner_phaseL2_atTop
      (fun p : MassShellLorentz.Momentum => ENNReal.ofReal (1 / (2 * MassShellLorentz.energy 1 p)))
      (Measurable.ennreal_ofReal (measurable_const.div (measurable_const.mul
        (MassShellLorentz.energy_contDiff one_pos).continuous.measurable)))
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
      (EuclideanSpace.single 0 1) (by simp) (mjSlice s ξ) (mjSlice s η)
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun s _ => hterm s

private def mjVFn (i : Fin 2) (f : SchwartzSpace4) (x : mjX) : ℂ :=
  mjRInv x.1 x.2 i * massShellRestrictionFn 1 one_pos f x.1

private def mjUFn (i : Fin 2) (f : SchwartzSpace4) (x : mjX) : ℂ :=
  (mjR x.1 * mjEps) x.2 i * massShellRestrictionFn 1 one_pos f x.1

private theorem mjDeriv0_norm (f : SchwartzSpace4) (p : MassShellLorentz.Momentum) :
    2 * MassShellLorentz.energy 1 p * ‖massShellRestrictionFn 1 one_pos f p‖ ≤
      (1 / Real.pi) * ‖massShellRestrictionFn 1 one_pos (PauliJordan.coordinateDeriv 0 f) p‖ := by
  have h := PauliJordan.restriction_coordinateDeriv 1 one_pos 0 f p
  have hnorm := congrArg norm h
  have hE : massShellEmbed 1 one_pos p 0 = MassShellLorentz.energy 1 p := rfl
  rw [hE] at hnorm
  simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
    Real.norm_of_nonneg (MassShellLorentz.energy_pos one_pos p).le] at hnorm
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [hnorm]
  have hEq : (1 / Real.pi) * (2 * Real.pi * MassShellLorentz.energy 1 p *
      ‖massShellRestrictionFn 1 one_pos f p‖) =
      2 * MassShellLorentz.energy 1 p * ‖massShellRestrictionFn 1 one_pos f p‖ := by
    field_simp
  linarith

private theorem mjVFn_memLp (i : Fin 2) (f : SchwartzSpace4) : MemLp (mjVFn i f) 2 mjNu := by
  have : SigmaFinite (massShellMeasure 1 one_pos) := mjMeasure_sigmaFinite
  have hmeas : AEStronglyMeasurable (mjVFn i f) mjNu := by
    have hcR : Continuous fun x : mjX => mjRInv x.1 x.2 i := by
      refine continuous_iff_continuousAt.mpr fun ⟨p, s⟩ => ?_
      have hopen : {q : mjX | q.2 = s} ∈ 𝓝 (p, s) :=
        ((isOpen_discrete ({s} : Set (Fin 2))).preimage continuous_snd).mem_nhds rfl
      refine ((mjRInv_continuous s i).comp continuous_fst).continuousAt.congr ?_
      filter_upwards [hopen] with q hq
      change mjRInv q.1 s i = mjRInv q.1 q.2 i
      rw [hq]
    exact (hcR.mul ((massShellRestrictionFn_continuous 1 one_pos f).comp
      continuous_fst)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hd0 :=
    (massShellRestrictionFn_memLp 1 one_pos (PauliJordan.coordinateDeriv 0 f)).norm.integrable_sq
  have hdom : Integrable (fun x : mjX =>
      ‖massShellRestrictionFn 1 one_pos (PauliJordan.coordinateDeriv 0 f) x.1‖ ^ 2) mjNu :=
    (integrable_prod_iff (by
      exact ((massShellRestrictionFn_continuous 1 one_pos _).comp
        continuous_fst).norm.pow 2 |>.aestronglyMeasurable)).mpr ⟨Eventually.of_forall fun _ =>
        Integrable.of_finite, (hd0.const_mul 2).congr (Eventually.of_forall fun p => by
          dsimp only
          rw [integral_fintype Integrable.of_finite]
          have hnn : 0 ≤ ‖massShellRestrictionFn 1 one_pos
              (PauliJordan.coordinateDeriv 0 f) p‖ ^ 2 := sq_nonneg _
          simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Real.norm_of_nonneg hnn, Nat.cast_ofNat])⟩
  refine hdom.mono' (hmeas.norm.pow 2) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), mjVFn, norm_mul]
  have h1 : ‖mjRInv x.1 x.2 i‖ * ‖massShellRestrictionFn 1 one_pos f x.1‖ ≤
      ‖massShellRestrictionFn 1 one_pos (PauliJordan.coordinateDeriv 0 f) x.1‖ := by
    have ha := mul_le_mul_of_nonneg_right (mjRInv_entry_norm_le x.1 x.2 i)
      (norm_nonneg (massShellRestrictionFn 1 one_pos f x.1))
    have hb := mjDeriv0_norm f x.1
    have hpi : 1 / Real.pi ≤ 1 := by
      rw [div_le_one Real.pi_pos]; linarith [Real.two_le_pi]
    nlinarith [norm_nonneg (massShellRestrictionFn 1 one_pos (PauliJordan.coordinateDeriv 0 f) x.1)]
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr h1

private theorem mjUFn_memLp (i : Fin 2) (f : SchwartzSpace4) : MemLp (mjUFn i f) 2 mjNu := by
  have : SigmaFinite (massShellMeasure 1 one_pos) := mjMeasure_sigmaFinite
  have hmeas : AEStronglyMeasurable (mjUFn i f) mjNu := by
    have hcR : Continuous fun x : mjX => (mjR x.1 * mjEps) x.2 i := by
      refine continuous_iff_continuousAt.mpr fun ⟨p, s⟩ => ?_
      have hopen : {q : mjX | q.2 = s} ∈ 𝓝 (p, s) :=
        ((isOpen_discrete ({s} : Set (Fin 2))).preimage continuous_snd).mem_nhds rfl
      have hc : Continuous fun q : MassShellLorentz.Momentum => (mjR q * mjEps) s i := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        exact ((mjR_continuous s 0).mul continuous_const).add
          ((mjR_continuous s 1).mul continuous_const)
      refine (hc.comp continuous_fst).continuousAt.congr ?_
      filter_upwards [hopen] with q hq
      change (mjR q.1 * mjEps) s i = (mjR q.1 * mjEps) q.2 i
      rw [hq]
    exact (hcR.mul ((massShellRestrictionFn_continuous 1 one_pos f).comp
      continuous_fst)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hd0 :=
    (massShellRestrictionFn_memLp 1 one_pos (PauliJordan.coordinateDeriv 0 f)).norm.integrable_sq
  have hdom : Integrable (fun x : mjX =>
      ‖massShellRestrictionFn 1 one_pos (PauliJordan.coordinateDeriv 0 f) x.1‖ ^ 2) mjNu :=
    (integrable_prod_iff (by
      exact ((massShellRestrictionFn_continuous 1 one_pos _).comp
        continuous_fst).norm.pow 2 |>.aestronglyMeasurable)).mpr ⟨Eventually.of_forall fun _ =>
        Integrable.of_finite, (hd0.const_mul 2).congr (Eventually.of_forall fun p => by
          dsimp only
          rw [integral_fintype Integrable.of_finite]
          have hnn : 0 ≤ ‖massShellRestrictionFn 1 one_pos
              (PauliJordan.coordinateDeriv 0 f) p‖ ^ 2 := sq_nonneg _
          simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Real.norm_of_nonneg hnn, Nat.cast_ofNat])⟩
  refine hdom.mono' (hmeas.norm.pow 2) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), mjUFn, norm_mul]
  have h1 : ‖(mjR x.1 * mjEps) x.2 i‖ * ‖massShellRestrictionFn 1 one_pos f x.1‖ ≤
      ‖massShellRestrictionFn 1 one_pos (PauliJordan.coordinateDeriv 0 f) x.1‖ := by
    have ha := mul_le_mul_of_nonneg_right (mjREps_entry_norm_le x.1 x.2 i)
      (norm_nonneg (massShellRestrictionFn 1 one_pos f x.1))
    have hb := mjDeriv0_norm f x.1
    have hpi : 1 / Real.pi ≤ 1 := by
      rw [div_le_one Real.pi_pos]; linarith [Real.two_le_pi]
    nlinarith [norm_nonneg (massShellRestrictionFn 1 one_pos (PauliJordan.coordinateDeriv 0 f) x.1)]
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr h1

private def mjV (i : Fin 2) (f : SchwartzSpace4) : mjH1 :=
  (mjVFn_memLp i f).toLp (mjVFn i f)

private def mjU (i : Fin 2) (f : SchwartzSpace4) : mjH1 :=
  (mjUFn_memLp i f).toLp (mjUFn i f)

private theorem mjV_coeFn (i : Fin 2) (f : SchwartzSpace4) :
    (mjV i f : mjX → ℂ) =ᵐ[mjNu] mjVFn i f := (mjVFn_memLp i f).coeFn_toLp

private theorem mjU_coeFn (i : Fin 2) (f : SchwartzSpace4) :
    (mjU i f : mjX → ℂ) =ᵐ[mjNu] mjUFn i f := (mjUFn_memLp i f).coeFn_toLp

private theorem mjV_add (i : Fin 2) (f g : SchwartzSpace4) :
    mjV i (f + g) = mjV i f + mjV i g := by
  apply Lp.ext
  filter_upwards [mjV_coeFn i (f + g), Lp.coeFn_add (mjV i f) (mjV i g),
    mjV_coeFn i f, mjV_coeFn i g] with x hfg hadd hf hg
  rw [hfg, hadd, Pi.add_apply, hf, hg]
  simp only [mjVFn, congrFun (massShellRestrictionFn_add 1 one_pos f g) x.1, Pi.add_apply, mul_add]

private theorem mjV_smul (i : Fin 2) (r : ℝ) (f : SchwartzSpace4) :
    mjV i (r • f) = (r : ℂ) • mjV i f := by
  apply Lp.ext
  filter_upwards [mjV_coeFn i (r • f), Lp.coeFn_smul (r : ℂ) (mjV i f),
    mjV_coeFn i f] with x hrf hsm hf
  rw [hrf, hsm, Pi.smul_apply, smul_eq_mul, hf]
  simp only [mjVFn, congrFun (massShellRestrictionFn_smul 1 one_pos r f) x.1, Pi.smul_apply,
    smul_eq_mul]
  ring

private theorem mjU_add (i : Fin 2) (f g : SchwartzSpace4) :
    mjU i (f + g) = mjU i f + mjU i g := by
  apply Lp.ext
  filter_upwards [mjU_coeFn i (f + g), Lp.coeFn_add (mjU i f) (mjU i g),
    mjU_coeFn i f, mjU_coeFn i g] with x hfg hadd hf hg
  rw [hfg, hadd, Pi.add_apply, hf, hg]
  simp only [mjUFn, congrFun (massShellRestrictionFn_add 1 one_pos f g) x.1, Pi.add_apply, mul_add]

private theorem mjU_smul (i : Fin 2) (r : ℝ) (f : SchwartzSpace4) :
    mjU i (r • f) = (r : ℂ) • mjU i f := by
  apply Lp.ext
  filter_upwards [mjU_coeFn i (r • f), Lp.coeFn_smul (r : ℂ) (mjU i f),
    mjU_coeFn i f] with x hrf hsm hf
  rw [hrf, hsm, Pi.smul_apply, smul_eq_mul, hf]
  simp only [mjUFn, congrFun (massShellRestrictionFn_smul 1 one_pos r f) x.1, Pi.smul_apply,
    smul_eq_mul]
  ring

private theorem mjMassShellRestriction_norm_sq (f : SchwartzSpace4) :
    ‖massShellRestriction 1 one_pos f‖ ^ 2 =
      ∫ p : MassShellLorentz.Momentum, ‖massShellRestrictionFn 1 one_pos f p‖ ^ 2
        ∂massShellMeasure 1 one_pos := by
  let u : Lp ℂ 2 (massShellMeasure 1 one_pos) := massShellRestriction 1 one_pos f
  have h1 : (‖u‖ : ℂ) ^ 2 = ⟪u, u⟫_ℂ := (inner_self_eq_norm_sq_to_K u).symm
  rw [L2.inner_def] at h1
  have h2 : (∫ p, ⟪u p, u p⟫_ℂ ∂massShellMeasure 1 one_pos) =
      ((∫ p, ‖massShellRestrictionFn 1 one_pos f p‖ ^ 2 ∂massShellMeasure 1 one_pos : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [(massShellRestrictionFn_memLp 1 one_pos f).coeFn_toLp] with p hp
    change ⟪(massShellRestrictionFn_memLp 1 one_pos f).toLp _ p,
      (massShellRestrictionFn_memLp 1 one_pos f).toLp _ p⟫_ℂ = _
    rw [hp, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  rw [h2, ← Complex.ofReal_pow] at h1
  exact_mod_cast h1

private theorem mjV_norm_le (i : Fin 2) (f : SchwartzSpace4) :
    ‖mjV i f‖ ≤ ‖massShellRestriction 1 one_pos (PauliJordan.coordinateDeriv 0 f)‖ := by
  have : SigmaFinite (massShellMeasure 1 one_pos) := mjMeasure_sigmaFinite
  have : SigmaFinite mjNu := mjNu_sigmaFinite
  suffices hsq : ‖mjV i f‖ ^ 2 ≤
      ‖massShellRestriction 1 one_pos (PauliJordan.coordinateDeriv 0 f)‖ ^ 2 by
    nlinarith [norm_nonneg (mjV i f),
      norm_nonneg (massShellRestriction 1 one_pos (PauliJordan.coordinateDeriv 0 f))]
  rw [mjH1_norm_sq, mjMassShellRestriction_norm_sq]
  have hint_lhs : Integrable (fun x : mjX => ‖mjVFn i f x‖ ^ 2) mjNu :=
    (mjVFn_memLp i f).norm.integrable_sq
  have hcongr : ∫ x : mjX, ‖mjV i f x‖ ^ 2 ∂mjNu = ∫ x : mjX, ‖mjVFn i f x‖ ^ 2 ∂mjNu := by
    refine integral_congr_ae ?_
    filter_upwards [mjV_coeFn i f] with x hx
    rw [hx]
  rw [hcongr, mjNu, integral_prod _ hint_lhs]
  refine integral_mono hint_lhs.integral_prod_left
    (massShellRestrictionFn_memLp 1 one_pos _).norm.integrable_sq fun p => ?_
  rw [integral_fintype Integrable.of_finite]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  have hterm : ∀ s : Fin 2, ‖mjVFn i f (p, s)‖ ^ 2 ≤
      (1 / 2) * ‖massShellRestrictionFn 1 one_pos (PauliJordan.coordinateDeriv 0 f) p‖ ^ 2 := by
    intro s
    have h1 : ‖mjVFn i f (p, s)‖ ≤
        (1 / Real.pi) * ‖massShellRestrictionFn 1 one_pos (PauliJordan.coordinateDeriv 0 f) p‖ := by
      rw [mjVFn, norm_mul]
      exact (mul_le_mul_of_nonneg_right (mjRInv_entry_norm_le p s i) (norm_nonneg _)).trans
        (mjDeriv0_norm f p)
    have hsq1 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h1
    have hpi : (1 / Real.pi) ^ 2 ≤ 1 / 2 := by
      have h2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have h4 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
      rw [one_div, inv_pow, inv_le_comm₀ (by positivity) (by positivity)]
      linarith
    nlinarith [sq_nonneg ‖massShellRestrictionFn 1 one_pos (PauliJordan.coordinateDeriv 0 f) p‖]
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hterm s
  simpa [Fin.sum_univ_two] using hsum

private theorem mjU_norm_le (i : Fin 2) (f : SchwartzSpace4) :
    ‖mjU i f‖ ≤ ‖massShellRestriction 1 one_pos (PauliJordan.coordinateDeriv 0 f)‖ := by
  have : SigmaFinite (massShellMeasure 1 one_pos) := mjMeasure_sigmaFinite
  have : SigmaFinite mjNu := mjNu_sigmaFinite
  suffices hsq : ‖mjU i f‖ ^ 2 ≤
      ‖massShellRestriction 1 one_pos (PauliJordan.coordinateDeriv 0 f)‖ ^ 2 by
    nlinarith [norm_nonneg (mjU i f),
      norm_nonneg (massShellRestriction 1 one_pos (PauliJordan.coordinateDeriv 0 f))]
  rw [mjH1_norm_sq, mjMassShellRestriction_norm_sq]
  have hint_lhs : Integrable (fun x : mjX => ‖mjUFn i f x‖ ^ 2) mjNu :=
    (mjUFn_memLp i f).norm.integrable_sq
  have hcongr : ∫ x : mjX, ‖mjU i f x‖ ^ 2 ∂mjNu = ∫ x : mjX, ‖mjUFn i f x‖ ^ 2 ∂mjNu := by
    refine integral_congr_ae ?_
    filter_upwards [mjU_coeFn i f] with x hx
    rw [hx]
  rw [hcongr, mjNu, integral_prod _ hint_lhs]
  refine integral_mono hint_lhs.integral_prod_left
    (massShellRestrictionFn_memLp 1 one_pos _).norm.integrable_sq fun p => ?_
  rw [integral_fintype Integrable.of_finite]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  have hterm : ∀ s : Fin 2, ‖mjUFn i f (p, s)‖ ^ 2 ≤
      (1 / 2) * ‖massShellRestrictionFn 1 one_pos (PauliJordan.coordinateDeriv 0 f) p‖ ^ 2 := by
    intro s
    have h1 : ‖mjUFn i f (p, s)‖ ≤
        (1 / Real.pi) * ‖massShellRestrictionFn 1 one_pos (PauliJordan.coordinateDeriv 0 f) p‖ := by
      rw [mjUFn, norm_mul]
      exact (mul_le_mul_of_nonneg_right (mjREps_entry_norm_le p s i) (norm_nonneg _)).trans
        (mjDeriv0_norm f p)
    have hsq1 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h1
    have hpi : (1 / Real.pi) ^ 2 ≤ 1 / 2 := by
      have h2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have h4 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
      rw [one_div, inv_pow, inv_le_comm₀ (by positivity) (by positivity)]
      linarith
    nlinarith [sq_nonneg ‖massShellRestrictionFn 1 one_pos (PauliJordan.coordinateDeriv 0 f) p‖]
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hterm s
  simpa [Fin.sum_univ_two] using hsum

private theorem mjV_continuous (i : Fin 2) : Continuous (mjV i) := by
  have hc0 : Continuous fun f : SchwartzSpace4 =>
      massShellRestriction 1 one_pos (PauliJordan.coordinateDeriv 0 f) :=
    (FreeScalarCompactSmearingApproximation.continuous_massShellRestriction 1 one_pos).comp
      (PauliJordan.coordinateDeriv 0).continuous
  refine continuous_iff_continuousAt.mpr fun f₀ => Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h0 : ContinuousAt (fun f : SchwartzSpace4 =>
      ‖massShellRestriction 1 one_pos (PauliJordan.coordinateDeriv 0 (f - f₀))‖) f₀ :=
    (continuous_norm.comp (hc0.comp (continuous_id.sub continuous_const))).continuousAt
  have hval : ‖massShellRestriction 1 one_pos (PauliJordan.coordinateDeriv 0 (f₀ - f₀))‖ = 0 := by
    rw [sub_self, map_zero, massShellRestriction_zero, norm_zero]
  have hev := Metric.tendsto_nhds.mp h0.tendsto ε hε
  filter_upwards [hev] with f hf
  rw [hval, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hf
  have hsub : mjV i f - mjV i f₀ = mjV i (f - f₀) := by
    have h1 := mjV_add i (f - f₀) f₀
    rw [sub_add_cancel] at h1
    exact (eq_sub_of_add_eq h1.symm).symm
  rw [dist_eq_norm, hsub]
  exact (mjV_norm_le i (f - f₀)).trans_lt hf

private theorem mjU_continuous (i : Fin 2) : Continuous (mjU i) := by
  have hc0 : Continuous fun f : SchwartzSpace4 =>
      massShellRestriction 1 one_pos (PauliJordan.coordinateDeriv 0 f) :=
    (FreeScalarCompactSmearingApproximation.continuous_massShellRestriction 1 one_pos).comp
      (PauliJordan.coordinateDeriv 0).continuous
  refine continuous_iff_continuousAt.mpr fun f₀ => Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h0 : ContinuousAt (fun f : SchwartzSpace4 =>
      ‖massShellRestriction 1 one_pos (PauliJordan.coordinateDeriv 0 (f - f₀))‖) f₀ :=
    (continuous_norm.comp (hc0.comp (continuous_id.sub continuous_const))).continuousAt
  have hval : ‖massShellRestriction 1 one_pos (PauliJordan.coordinateDeriv 0 (f₀ - f₀))‖ = 0 := by
    rw [sub_self, map_zero, massShellRestriction_zero, norm_zero]
  have hev := Metric.tendsto_nhds.mp h0.tendsto ε hε
  filter_upwards [hev] with f hf
  rw [hval, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hf
  have hsub : mjU i f - mjU i f₀ = mjU i (f - f₀) := by
    have h1 := mjU_add i (f - f₀) f₀
    rw [sub_add_cancel] at h1
    exact (eq_sub_of_add_eq h1.symm).symm
  rw [dist_eq_norm, hsub]
  exact (mjU_norm_le i (f - f₀)).trans_lt hf

private theorem mjRestrictionFn_poincare (g : PoincareCover) (f : SchwartzSpace4)
    (p : MassShellLorentz.Momentum) :
    massShellRestrictionFn 1 one_pos (poincareActTestFn g f) p =
      mjPhase g.1 p * massShellRestrictionFn 1 one_pos f (mjShellAct g.2 p) := by
  have h := PoincareFourierAction.fourierInv_poincareActTestFn g f (mjShell p)
  have hsh : WithLp.toLp 2 ((sl2c_to_lorentz g.2).val.transpose.mulVec (WithLp.ofLp (mjShell p))) =
      mjShell (mjShellAct g.2 p) :=
    (MassShellLorentz.shell_shellMap 1 one_pos
      (MassShellLorentz.transposeLorentz (sl2c_to_lorentz g.2)) p).symm
  have hF : ∀ (q : SchwartzSpace4) (z : EuclideanSpace ℝ (Fin 4)),
      FourierTransform.fourierInv (toComplexSchwartz q) z =
        FourierTransform.fourierInv (fun x => (q x : ℂ)) z := fun q z =>
    congrFun (SchwartzMap.fourierInv_coe (toComplexSchwartz q)) z
  unfold massShellRestrictionFn
  have hemb : massShellEmbed 1 one_pos p = mjShell p := (congrFun mjShell_eq_embed p).symm
  have hemb' : massShellEmbed 1 one_pos (mjShellAct g.2 p) = mjShell (mjShellAct g.2 p) :=
    (congrFun mjShell_eq_embed (mjShellAct g.2 p)).symm
  rw [hemb, hemb', hF, h, ← hF, hsh]
  rfl

private theorem mjU1_mjV (g : PoincareCover) (i : Fin 2) (f : SchwartzSpace4) :
    mjU1 g (mjV i f) = ∑ j : Fin 2, g.2.val j i • mjV j (poincareActTestFn g f) := by
  apply Lp.ext
  have h0 := (mjQmp_spin g.2 0).ae (mjV_coeFn i f)
  have h1 := (mjQmp_spin g.2 1).ae (mjV_coeFn i f)
  filter_upwards [mjU1_coeFn g (mjV i f),
    Lp.coeFn_add (g.2.val 0 i • mjV 0 (poincareActTestFn g f))
      (g.2.val 1 i • mjV 1 (poincareActTestFn g f)),
    Lp.coeFn_smul (g.2.val 0 i) (mjV 0 (poincareActTestFn g f)),
    Lp.coeFn_smul (g.2.val 1 i) (mjV 1 (poincareActTestFn g f)),
    mjV_coeFn 0 (poincareActTestFn g f), mjV_coeFn 1 (poincareActTestFn g f), h0, h1]
    with x hu hadd hs0 hs1 hv0 hv1 hq0 hq1
  rw [hu, Fin.sum_univ_two, hadd, Pi.add_apply, hs0, hs1, Pi.smul_apply, Pi.smul_apply, hv0, hv1]
  simp only [mjU1Fn, mjVFn, Fin.sum_univ_two, smul_eq_mul, mjRestrictionFn_poincare] at hq0 hq1 ⊢
  rw [hq0, hq1]
  have hmat : mjW g.2 x.1 * mjRInv (mjShellAct g.2 x.1) = mjRInv x.1 * g.2.val := by
    rw [mjW, Matrix.mul_assoc, Matrix.mul_assoc, mjR_mul_mjRInv, Matrix.mul_one]
  have hent := congrFun (congrFun hmat x.2) i
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at hent
  linear_combination (mjPhase g.1 x.1 * massShellRestrictionFn 1 one_pos f (mjShellAct g.2 x.1)) *
    hent

private theorem mjU1_mjU (g : PoincareCover) (i : Fin 2) (f : SchwartzSpace4) :
    mjU1 g (mjU i f) = ∑ j : Fin 2, conj (g.2.val j i) • mjU j (poincareActTestFn g f) := by
  apply Lp.ext
  have h0 := (mjQmp_spin g.2 0).ae (mjU_coeFn i f)
  have h1 := (mjQmp_spin g.2 1).ae (mjU_coeFn i f)
  filter_upwards [mjU1_coeFn g (mjU i f),
    Lp.coeFn_add (conj (g.2.val 0 i) • mjU 0 (poincareActTestFn g f))
      (conj (g.2.val 1 i) • mjU 1 (poincareActTestFn g f)),
    Lp.coeFn_smul (conj (g.2.val 0 i)) (mjU 0 (poincareActTestFn g f)),
    Lp.coeFn_smul (conj (g.2.val 1 i)) (mjU 1 (poincareActTestFn g f)),
    mjU_coeFn 0 (poincareActTestFn g f), mjU_coeFn 1 (poincareActTestFn g f), h0, h1]
    with x hu hadd hs0 hs1 hu0 hu1 hq0 hq1
  rw [hu, Fin.sum_univ_two, hadd, Pi.add_apply, hs0, hs1, Pi.smul_apply, Pi.smul_apply, hu0, hu1]
  simp only [mjU1Fn, mjUFn, Fin.sum_univ_two, smul_eq_mul, mjRestrictionFn_poincare] at hq0 hq1 ⊢
  rw [hq0, hq1]
  have hent := congrFun (congrFun (mjW_mul_mjR_mjEps g.2 x.1) x.2) i
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at hent
  simp only [Matrix.map_apply] at hent
  linear_combination (mjPhase g.1 x.1 * massShellRestrictionFn 1 one_pos f (mjShellAct g.2 x.1)) *
    hent

private theorem mjV_nonzero : ∃ f : SchwartzSpace4, mjV 0 f ≠ 0 := by
  obtain ⟨f, hf⟩ := massShellRestriction_nonzero 1 one_pos
  refine ⟨f, fun h0 => hf ?_⟩
  apply Lp.ext
  have hae : mjVFn 0 f =ᵐ[mjNu] 0 := by
    filter_upwards [mjV_coeFn 0 f, Lp.coeFn_zero ℂ 2 mjNu] with x hx hz
    rw [← hx, h0, hz]
  have h1 : ∀ s : Fin 2, ∀ᵐ p ∂massShellMeasure 1 one_pos, mjVFn 0 f (p, s) = 0 := fun s =>
    (mjQmp_slice s).ae hae
  filter_upwards [(massShellRestrictionFn_memLp 1 one_pos f).coeFn_toLp,
    Lp.coeFn_zero ℂ 2 (massShellMeasure 1 one_pos), h1 0, h1 1] with p hp hz hv0 hv1
  change (massShellRestrictionFn_memLp 1 one_pos f).toLp _ p =
    (0 : Lp ℂ 2 (massShellMeasure 1 one_pos)) p
  rw [hp, hz]
  have hcomb : mjR p 0 0 * mjVFn 0 f (p, 0) + mjR p 0 1 * mjVFn 0 f (p, 1) =
      massShellRestrictionFn 1 one_pos f p := by
    have h1 := congrFun (congrFun (mjR_mul_mjRInv p) 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h1
    simp only [mjVFn]
    linear_combination massShellRestrictionFn 1 one_pos f p * h1
  rw [hv0, hv1, mul_zero, mul_zero, add_zero] at hcomb
  exact hcomb.symm

private theorem mj_anticomm_uv_zero (i j : Fin 2) (f g : SchwartzSpace4)
    (hsep : ∀ x y : EuclideanSpace ℝ (Fin 4), f x ≠ 0 → g y ≠ 0 →
      lorentzInner (WithLp.equiv 2 (Fin 4 → ℝ) x - WithLp.equiv 2 (Fin 4 → ℝ) y)
        (WithLp.equiv 2 (Fin 4 → ℝ) x - WithLp.equiv 2 (Fin 4 → ℝ) y) > 0) :
    ⟪mjU i f, mjV j g⟫_ℂ + ⟪mjU j g, mjV i f⟫_ℂ = 0 := by
  have : SigmaFinite (massShellMeasure 1 one_pos) := mjMeasure_sigmaFinite
  have : SigmaFinite mjNu := mjNu_sigmaFinite
  have hinner : ∀ a b : Fin 2, ∀ u v : SchwartzSpace4,
      ⟪mjU a u, mjV b v⟫_ℂ = mjEps.conjTranspose a b *
        ⟪massShellRestriction 1 one_pos u, massShellRestriction 1 one_pos v⟫_ℂ := fun a b u v => by
    let ru : Lp ℂ 2 (massShellMeasure 1 one_pos) := massShellRestriction 1 one_pos u
    let rv : Lp ℂ 2 (massShellMeasure 1 one_pos) := massShellRestriction 1 one_pos v
    change ⟪mjU a u, mjV b v⟫_ℂ = mjEps.conjTranspose a b * ⟪ru, rv⟫_ℂ
    rw [L2.inner_def, L2.inner_def, ← integral_const_mul]
    have hcongr : ∫ x : mjX, ⟪mjU a u x, mjV b v x⟫_ℂ ∂mjNu =
        ∫ x : mjX, ⟪mjUFn a u x, mjVFn b v x⟫_ℂ ∂mjNu := by
      refine integral_congr_ae ?_
      filter_upwards [mjU_coeFn a u, mjV_coeFn b v] with x hx hy
      rw [hx, hy]
    have hint : Integrable (fun x : mjX => ⟪mjUFn a u x, mjVFn b v x⟫_ℂ) mjNu :=
      (L2.integrable_inner (mjU a u) (mjV b v)).congr (by
        filter_upwards [mjU_coeFn a u, mjV_coeFn b v] with x hx hy; rw [hx, hy])
    rw [hcongr, mjNu, integral_prod _ hint]
    refine integral_congr_ae ?_
    filter_upwards [(massShellRestrictionFn_memLp 1 one_pos u).coeFn_toLp,
      (massShellRestrictionFn_memLp 1 one_pos v).coeFn_toLp] with p hpu hpv
    rw [integral_fintype Integrable.of_finite]
    change ∑ s : Fin 2, Measure.real Measure.count {s} • ⟪mjUFn a u (p, s), mjVFn b v (p, s)⟫_ℂ =
      mjEps.conjTranspose a b * ⟪(massShellRestrictionFn_memLp 1 one_pos u).toLp _ p,
        (massShellRestrictionFn_memLp 1 one_pos v).toLp _ p⟫_ℂ
    rw [hpu, hpv]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul, mjUFn, mjVFn,
      RCLike.inner_apply, map_mul]
    have hmat : (mjR p * mjEps).conjTranspose * mjRInv p = mjEps.conjTranspose := by
      rw [Matrix.conjTranspose_mul, mjR_herm, Matrix.mul_assoc, mjR_mul_mjRInv, Matrix.mul_one]
    have hent := congrFun (congrFun hmat a) b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
      Fin.sum_univ_two] at hent ⊢
    linear_combination (conj (massShellRestrictionFn 1 one_pos u p) *
      massShellRestrictionFn 1 one_pos v p) * hent
  have hgf : ⟪massShellRestriction 1 one_pos g, massShellRestriction 1 one_pos f⟫_ℂ =
      conj ⟪massShellRestriction 1 one_pos f, massShellRestriction 1 one_pos g⟫_ℂ :=
    (inner_conj_symm _ _).symm
  rw [hinner i j f g, hinner j i g f, hgf]
  have hskew : mjEps.conjTranspose j i = -mjEps.conjTranspose i j := by
    fin_cases i <;> fin_cases j <;> simp [mjEps, Matrix.conjTranspose_apply]
  have him := PauliJordan.im_massShell_inner_eq_zero_of_spacelike 1 one_pos f g hsep
  have hreal : conj ⟪massShellRestriction 1 one_pos f, massShellRestriction 1 one_pos g⟫_ℂ =
      ⟪massShellRestriction 1 one_pos f, massShellRestriction 1 one_pos g⟫_ℂ :=
    Complex.conj_eq_iff_im.mpr him
  rw [hskew, hreal]
  ring

private theorem mj_re_coord_integral_zero (μ : Fin 4) (f g : SchwartzSpace4)
    (hsep : ∀ x y : EuclideanSpace ℝ (Fin 4), f x ≠ 0 → g y ≠ 0 →
      lorentzInner (WithLp.equiv 2 (Fin 4 → ℝ) x - WithLp.equiv 2 (Fin 4 → ℝ) y)
        (WithLp.equiv 2 (Fin 4 → ℝ) x - WithLp.equiv 2 (Fin 4 → ℝ) y) > 0) :
    ∫ p : MassShellLorentz.Momentum,
      (mjShell p μ : ℝ) *
        (conj (massShellRestrictionFn 1 one_pos f p) * massShellRestrictionFn 1 one_pos g p).re
      ∂massShellMeasure 1 one_pos = 0 := by
  have hsep' : ∀ x y : EuclideanSpace ℝ (Fin 4),
      PauliJordan.coordinateDeriv μ f x ≠ 0 → g y ≠ 0 →
      lorentzInner (WithLp.equiv 2 (Fin 4 → ℝ) x - WithLp.equiv 2 (Fin 4 → ℝ) y)
        (WithLp.equiv 2 (Fin 4 → ℝ) x - WithLp.equiv 2 (Fin 4 → ℝ) y) > 0 := fun x y hx hy =>
    PCTScalarVectorControl.interval_pos_of_tsupport
      (SchwartzMap.tsupport_lineDerivOp_subset (EuclideanSpace.single μ (1 : ℝ)) f)
      Subset.rfl hsep hx hy
  let rf : Lp ℂ 2 (massShellMeasure 1 one_pos) :=
    massShellRestriction 1 one_pos (PauliJordan.coordinateDeriv μ f)
  let rg : Lp ℂ 2 (massShellMeasure 1 one_pos) := massShellRestriction 1 one_pos g
  have him : Complex.imCLM ⟪rf, rg⟫_ℂ = 0 :=
    PauliJordan.im_massShell_inner_eq_zero_of_spacelike 1 one_pos
      (PauliJordan.coordinateDeriv μ f) g hsep'
  rw [L2.inner_def, ← ContinuousLinearMap.integral_comp_comm
    Complex.imCLM (L2.integrable_inner rf rg)] at him
  have hcongr : (∫ p, Complex.imCLM ⟪rf p, rg p⟫_ℂ ∂massShellMeasure 1 one_pos) =
      (2 * Real.pi) * ∫ p : MassShellLorentz.Momentum,
        (mjShell p μ : ℝ) *
          (conj (massShellRestrictionFn 1 one_pos f p) * massShellRestrictionFn 1 one_pos g p).re
        ∂massShellMeasure 1 one_pos := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [(massShellRestrictionFn_memLp 1 one_pos _).coeFn_toLp,
      (massShellRestrictionFn_memLp 1 one_pos g).coeFn_toLp] with p hp1 hp2
    have hrf : rf p = massShellRestrictionFn 1 one_pos (PauliJordan.coordinateDeriv μ f) p := hp1
    have hrg : rg p = massShellRestrictionFn 1 one_pos g p := hp2
    rw [hrf, hrg]
    simp only [Complex.imCLM_apply, RCLike.inner_apply]
    rw [mul_comm, PauliJordan.restriction_coordinateDeriv 1 one_pos μ f p]
    have hE : massShellEmbed 1 one_pos p μ = mjShell p μ := by fin_cases μ <;> rfl
    rw [hE]
    simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]
    have hrew : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (mjShell p μ : ℂ) *
        conj (massShellRestrictionFn 1 one_pos f p) * massShellRestrictionFn 1 one_pos g p =
        Complex.I * (((2 * Real.pi * mjShell p μ : ℝ) : ℂ) *
          (conj (massShellRestrictionFn 1 one_pos f p) *
            massShellRestrictionFn 1 one_pos g p)) := by
      push_cast; ring
    rw [hrew]
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
      Complex.re_ofReal_mul]
    ring
  rw [hcongr] at him
  exact (mul_eq_zero.mp him).resolve_left (by positivity)

private theorem mj_re_coord_integrable (μ : Fin 4) (f g : SchwartzSpace4) :
    Integrable (fun p : MassShellLorentz.Momentum =>
      ((mjShell p μ : ℝ) *
        (conj (massShellRestrictionFn 1 one_pos f p) *
          massShellRestrictionFn 1 one_pos g p).re : ℝ)) (massShellMeasure 1 one_pos) := by
  let rf : Lp ℂ 2 (massShellMeasure 1 one_pos) :=
    massShellRestriction 1 one_pos (PauliJordan.coordinateDeriv μ f)
  let rg : Lp ℂ 2 (massShellMeasure 1 one_pos) := massShellRestriction 1 one_pos g
  have himi := (Complex.imCLM.integrable_comp (L2.integrable_inner rf rg)).const_mul
    (2 * Real.pi)⁻¹
  refine himi.congr ?_
  filter_upwards [(massShellRestrictionFn_memLp 1 one_pos _).coeFn_toLp,
    (massShellRestrictionFn_memLp 1 one_pos g).coeFn_toLp] with p hp1 hp2
  have hrf : rf p = massShellRestrictionFn 1 one_pos (PauliJordan.coordinateDeriv μ f) p := hp1
  have hrg : rg p = massShellRestrictionFn 1 one_pos g p := hp2
  rw [hrf, hrg]
  simp only [Complex.imCLM_apply, RCLike.inner_apply]
  rw [PauliJordan.restriction_coordinateDeriv 1 one_pos μ f p]
  have hE : massShellEmbed 1 one_pos p μ = mjShell p μ := by fin_cases μ <;> rfl
  rw [hE]
  simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]
  have hrew : massShellRestrictionFn 1 one_pos g p *
      ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (mjShell p μ : ℂ) *
        conj (massShellRestrictionFn 1 one_pos f p)) =
      Complex.I * (((2 * Real.pi * mjShell p μ : ℝ) : ℂ) *
        (conj (massShellRestrictionFn 1 one_pos f p) *
          massShellRestrictionFn 1 one_pos g p)) := by
    push_cast; ring
  rw [hrew]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    Complex.re_ofReal_mul]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  field_simp

private theorem mj_uu_integral (i j : Fin 2) (f g : SchwartzSpace4) :
    ⟪mjU i f, mjU j g⟫_ℂ = ∫ p : MassShellLorentz.Momentum,
      mjPInv p j i * (conj (massShellRestrictionFn 1 one_pos f p) *
        massShellRestrictionFn 1 one_pos g p) ∂massShellMeasure 1 one_pos ∧
    Integrable (fun p : MassShellLorentz.Momentum =>
      mjPInv p j i * (conj (massShellRestrictionFn 1 one_pos f p) *
        massShellRestrictionFn 1 one_pos g p)) (massShellMeasure 1 one_pos) := by
  have : SigmaFinite (massShellMeasure 1 one_pos) := mjMeasure_sigmaFinite
  have hmatU : ∀ p, (mjR p * mjEps).conjTranspose * (mjR p * mjEps) = (mjPInv p).transpose :=
    fun p => by
      rw [Matrix.conjTranspose_mul, mjR_herm, ← Matrix.mul_assoc, Matrix.mul_assoc
        mjEps.conjTranspose, mjR_mul_mjR, mjEpsH_mjP_mjEps]
  have hptU : ∀ p, (∫ s : Fin 2, ⟪mjUFn i f (p, s), mjUFn j g (p, s)⟫_ℂ ∂Measure.count) =
      mjPInv p j i * (conj (massShellRestrictionFn 1 one_pos f p) *
        massShellRestrictionFn 1 one_pos g p) := fun p => by
    rw [integral_fintype Integrable.of_finite]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul, mjUFn,
      RCLike.inner_apply, map_mul]
    have hent := congrFun (congrFun (hmatU p) i) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      Complex.star_def, Fin.sum_univ_two] at hent ⊢
    linear_combination (conj (massShellRestrictionFn 1 one_pos f p) *
      massShellRestrictionFn 1 one_pos g p) * hent
  have hintU : Integrable (fun x : mjX => ⟪mjUFn i f x, mjUFn j g x⟫_ℂ) mjNu :=
    (L2.integrable_inner (mjU i f) (mjU j g)).congr (by
      filter_upwards [mjU_coeFn i f, mjU_coeFn j g] with x hx hy; rw [hx, hy])
  refine ⟨?_, hintU.integral_prod_left.congr (Eventually.of_forall hptU)⟩
  rw [L2.inner_def]
  have hc : ∫ x : mjX, ⟪mjU i f x, mjU j g x⟫_ℂ ∂mjNu =
      ∫ x : mjX, ⟪mjUFn i f x, mjUFn j g x⟫_ℂ ∂mjNu := by
    refine integral_congr_ae ?_
    filter_upwards [mjU_coeFn i f, mjU_coeFn j g] with x hx hy; rw [hx, hy]
  rw [hc]
  change ∫ x : mjX, ⟪mjUFn i f x, mjUFn j g x⟫_ℂ
    ∂((massShellMeasure 1 one_pos).prod Measure.count) = _
  rw [integral_prod _ hintU]
  exact integral_congr_ae (Eventually.of_forall hptU)

private theorem mj_vv_integral (i j : Fin 2) (f g : SchwartzSpace4) :
    ⟪mjV j g, mjV i f⟫_ℂ = ∫ p : MassShellLorentz.Momentum,
      mjPInv p j i * (conj (massShellRestrictionFn 1 one_pos g p) *
        massShellRestrictionFn 1 one_pos f p) ∂massShellMeasure 1 one_pos ∧
    Integrable (fun p : MassShellLorentz.Momentum =>
      mjPInv p j i * (conj (massShellRestrictionFn 1 one_pos g p) *
        massShellRestrictionFn 1 one_pos f p)) (massShellMeasure 1 one_pos) := by
  have : SigmaFinite (massShellMeasure 1 one_pos) := mjMeasure_sigmaFinite
  have hmatV : ∀ p, (mjRInv p).conjTranspose * mjRInv p = mjPInv p := fun p => by
    rw [mjRInv_herm, mjRInv_mul_mjRInv]
  have hptV : ∀ p, (∫ s : Fin 2, ⟪mjVFn j g (p, s), mjVFn i f (p, s)⟫_ℂ ∂Measure.count) =
      mjPInv p j i * (conj (massShellRestrictionFn 1 one_pos g p) *
        massShellRestrictionFn 1 one_pos f p) := fun p => by
    rw [integral_fintype Integrable.of_finite]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul, mjVFn,
      RCLike.inner_apply, map_mul]
    have hent := congrFun (congrFun (hmatV p) j) i
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
      Fin.sum_univ_two] at hent ⊢
    linear_combination (conj (massShellRestrictionFn 1 one_pos g p) *
      massShellRestrictionFn 1 one_pos f p) * hent
  have hintV : Integrable (fun x : mjX => ⟪mjVFn j g x, mjVFn i f x⟫_ℂ) mjNu :=
    (L2.integrable_inner (mjV j g) (mjV i f)).congr (by
      filter_upwards [mjV_coeFn j g, mjV_coeFn i f] with x hx hy; rw [hx, hy])
  refine ⟨?_, hintV.integral_prod_left.congr (Eventually.of_forall hptV)⟩
  rw [L2.inner_def]
  have hc : ∫ x : mjX, ⟪mjV j g x, mjV i f x⟫_ℂ ∂mjNu =
      ∫ x : mjX, ⟪mjVFn j g x, mjVFn i f x⟫_ℂ ∂mjNu := by
    refine integral_congr_ae ?_
    filter_upwards [mjV_coeFn j g, mjV_coeFn i f] with x hx hy; rw [hx, hy]
  rw [hc]
  change ∫ x : mjX, ⟪mjVFn j g x, mjVFn i f x⟫_ℂ
    ∂((massShellMeasure 1 one_pos).prod Measure.count) = _
  rw [integral_prod _ hintV]
  exact integral_congr_ae (Eventually.of_forall hptV)

private theorem mj_anticomm_uu_vv_zero (i j : Fin 2) (f g : SchwartzSpace4)
    (hsep : ∀ x y : EuclideanSpace ℝ (Fin 4), f x ≠ 0 → g y ≠ 0 →
      lorentzInner (WithLp.equiv 2 (Fin 4 → ℝ) x - WithLp.equiv 2 (Fin 4 → ℝ) y)
        (WithLp.equiv 2 (Fin 4 → ℝ) x - WithLp.equiv 2 (Fin 4 → ℝ) y) > 0) :
    ⟪mjU i f, mjU j g⟫_ℂ + ⟪mjV j g, mjV i f⟫_ℂ = 0 := by
  obtain ⟨h1, hint1⟩ := mj_uu_integral i j f g
  obtain ⟨h2, hint2⟩ := mj_vv_integral i j f g
  rw [h1, h2, ← integral_add hint1 hint2]
  have hzero_c : ∀ μ : Fin 4, ∫ p : MassShellLorentz.Momentum,
      (((mjShell p μ : ℝ) * (conj (massShellRestrictionFn 1 one_pos f p) *
        massShellRestrictionFn 1 one_pos g p).re : ℝ) : ℂ) ∂massShellMeasure 1 one_pos = 0 :=
    fun μ => by
      rw [integral_complex_ofReal, mj_re_coord_integral_zero μ f g hsep, Complex.ofReal_zero]
  have hadd_re : ∀ z : ℂ, z + conj z = (2 * z.re : ℂ) := fun z => by
    apply Complex.ext
    · simp; ring
    · simp
  have hpair : ∀ p, conj (massShellRestrictionFn 1 one_pos f p) *
        massShellRestrictionFn 1 one_pos g p +
      conj (massShellRestrictionFn 1 one_pos g p) * massShellRestrictionFn 1 one_pos f p =
      (2 : ℂ) * (((conj (massShellRestrictionFn 1 one_pos f p) *
        massShellRestrictionFn 1 one_pos g p).re : ℝ) : ℂ) := fun p => by
    have hc : conj (massShellRestrictionFn 1 one_pos g p) *
        massShellRestrictionFn 1 one_pos f p =
        conj (conj (massShellRestrictionFn 1 one_pos f p) *
          massShellRestrictionFn 1 one_pos g p) := by
      rw [map_mul, Complex.conj_conj, mul_comm]
    rw [hc, hadd_re]
  have hstep : ∀ (a b : ℂ) (μ ν : Fin 4),
      ∫ p : MassShellLorentz.Momentum,
        (a * (mjShell p μ : ℂ) + b * (mjShell p ν : ℂ)) *
          (2 * (((conj (massShellRestrictionFn 1 one_pos f p) *
            massShellRestrictionFn 1 one_pos g p).re : ℝ) : ℂ))
        ∂massShellMeasure 1 one_pos = 0 := fun a b μ ν => by
    have hsplit : ∀ p : MassShellLorentz.Momentum,
        (a * (mjShell p μ : ℂ) + b * (mjShell p ν : ℂ)) *
          (2 * (((conj (massShellRestrictionFn 1 one_pos f p) *
            massShellRestrictionFn 1 one_pos g p).re : ℝ) : ℂ)) =
        (2 * a) * (((mjShell p μ : ℝ) * (conj (massShellRestrictionFn 1 one_pos f p) *
            massShellRestrictionFn 1 one_pos g p).re : ℝ) : ℂ) +
          (2 * b) * (((mjShell p ν : ℝ) * (conj (massShellRestrictionFn 1 one_pos f p) *
            massShellRestrictionFn 1 one_pos g p).re : ℝ) : ℂ) := fun p => by
      push_cast; ring
    have hiμ : Integrable (fun p : MassShellLorentz.Momentum =>
        (2 * a) * (((mjShell p μ : ℝ) * (conj (massShellRestrictionFn 1 one_pos f p) *
          massShellRestrictionFn 1 one_pos g p).re : ℝ) : ℂ)) (massShellMeasure 1 one_pos) :=
      (Complex.ofRealCLM.integrable_comp (mj_re_coord_integrable μ f g)).const_mul (2 * a)
    have hiν : Integrable (fun p : MassShellLorentz.Momentum =>
        (2 * b) * (((mjShell p ν : ℝ) * (conj (massShellRestrictionFn 1 one_pos f p) *
          massShellRestrictionFn 1 one_pos g p).re : ℝ) : ℂ)) (massShellMeasure 1 one_pos) :=
      (Complex.ofRealCLM.integrable_comp (mj_re_coord_integrable ν f g)).const_mul (2 * b)
    simp_rw [hsplit]
    rw [integral_add hiμ hiν, integral_const_mul, integral_const_mul, hzero_c μ, hzero_c ν]
    ring
  have hpt_eq : ∀ p, mjPInv p j i * (conj (massShellRestrictionFn 1 one_pos f p) *
        massShellRestrictionFn 1 one_pos g p) +
      mjPInv p j i * (conj (massShellRestrictionFn 1 one_pos g p) *
        massShellRestrictionFn 1 one_pos f p) =
      mjPInv p j i * (2 * (((conj (massShellRestrictionFn 1 one_pos f p) *
        massShellRestrictionFn 1 one_pos g p).re : ℝ) : ℂ)) := fun p => by
    rw [← mul_add, hpair p]
  simp_rw [hpt_eq]
  fin_cases j <;> fin_cases i
  · have h00 : ∀ p, mjPInv p 0 0 = 1 * (mjShell p 0 : ℂ) + 1 * (mjShell p 3 : ℂ) := fun p => by
      rw [(mjPInv_entries p).1, mjShell_zero, mjShell_three]; ring
    change ∫ p, mjPInv p 0 0 * _ ∂_ = 0
    simp_rw [h00]; exact hstep 1 1 0 3
  · have h01 : ∀ p, mjPInv p 0 1 = 1 * (mjShell p 1 : ℂ) + (-Complex.I) * (mjShell p 2 : ℂ) :=
      fun p => by rw [(mjPInv_entries p).2.1, mjShell_one, mjShell_two]; ring
    change ∫ p, mjPInv p 0 1 * _ ∂_ = 0
    simp_rw [h01]; exact hstep 1 (-Complex.I) 1 2
  · have h10 : ∀ p, mjPInv p 1 0 = 1 * (mjShell p 1 : ℂ) + Complex.I * (mjShell p 2 : ℂ) :=
      fun p => by rw [(mjPInv_entries p).2.2.1, mjShell_one, mjShell_two]; ring
    change ∫ p, mjPInv p 1 0 * _ ∂_ = 0
    simp_rw [h10]; exact hstep 1 Complex.I 1 2
  · have h11 : ∀ p, mjPInv p 1 1 = 1 * (mjShell p 0 : ℂ) + (-1) * (mjShell p 3 : ℂ) := fun p => by
      rw [(mjPInv_entries p).2.2.2, mjShell_zero, mjShell_three]; ring
    change ∫ p, mjPInv p 1 1 * _ ∂_ = 0
    simp_rw [h11]; exact hstep 1 (-1) 0 3

private abbrev mjProd (n : ℕ) : Type := SymmetricL2Realization.ProductL2 mjNu n

private def mjAntiSum (n : ℕ) (v : Fin n → mjH1) : mjProd n :=
  have : SigmaFinite mjNu := mjNu_sigmaFinite
  ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) •
    SymmetricL2Realization.product mjNu n (v ∘ σ)

private def mjAntiProd (n : ℕ) (v : Fin n → mjH1) : mjProd n :=
  SymmetricL2Realization.normalization n • mjAntiSum n v

private theorem mjAntiProd_comp_perm (n : ℕ) (v : Fin n → mjH1) (τ : Equiv.Perm (Fin n)) :
    mjAntiProd n (v ∘ τ) = ((Equiv.Perm.sign τ : ℤ) : ℂ) • mjAntiProd n v := by
  have : SigmaFinite mjNu := mjNu_sigmaFinite
  rw [mjAntiProd, mjAntiProd]
  conv_rhs => rw [smul_comm]
  congr 1
  unfold mjAntiSum
  rw [Finset.smul_sum]
  have hre : (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) •
      SymmetricL2Realization.product mjNu n ((v ∘ τ) ∘ σ)) =
      ∑ ρ : Equiv.Perm (Fin n), ((Equiv.Perm.sign (τ⁻¹ * ρ) : ℤ) : ℂ) •
        SymmetricL2Realization.product mjNu n (v ∘ ρ) := by
    refine (Equiv.sum_comp (Equiv.mulLeft τ⁻¹) (fun σ => ((Equiv.Perm.sign σ : ℤ) : ℂ) •
      SymmetricL2Realization.product mjNu n ((v ∘ τ) ∘ σ))).symm.trans ?_
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have hcomp : (v ∘ τ) ∘ ⇑((Equiv.mulLeft τ⁻¹) ρ) = v ∘ ⇑ρ := by
      funext i
      change v (τ ((τ⁻¹ * ρ) i)) = v (ρ i)
      simp
    rw [hcomp]
    rfl
  rw [hre]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [smul_smul, map_mul, map_inv]
  have hinv : ((Equiv.Perm.sign τ)⁻¹ : ℤˣ) = Equiv.Perm.sign τ := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> rw [h] <;> decide
  rw [hinv, Units.val_mul, Int.cast_mul]

private theorem inner_mjAntiSum (n : ℕ) (v w : Fin n → mjH1) :
    ⟪mjAntiSum n v, mjAntiSum n w⟫_ℂ =
      (n.factorial : ℂ) * Matrix.det (Matrix.of fun i j : Fin n => ⟪v i, w j⟫_ℂ) := by
  have : SigmaFinite mjNu := mjNu_sigmaFinite
  unfold mjAntiSum
  rw [sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right,
    SymmetricL2Realization.inner_product mjNu n, Function.comp_apply]
  have hσ : ∀ σ : Equiv.Perm (Fin n),
      (∑ τ : Equiv.Perm (Fin n),
        conj ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          (((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ i, ⟪v (σ i), w (τ i)⟫_ℂ)) =
        ∑ ρ : Equiv.Perm (Fin n), ((Equiv.Perm.sign ρ : ℤ) : ℂ) * ∏ j, ⟪v j, w (ρ j)⟫_ℂ := by
    intro σ
    have hp : ∀ τ : Equiv.Perm (Fin n),
        (∏ i, ⟪v (σ i), w (τ i)⟫_ℂ) = ∏ j, ⟪v j, w ((τ * σ⁻¹) j)⟫_ℂ := fun τ =>
      Fintype.prod_equiv σ _ _ fun i => by simp
    simp_rw [hp]
    refine (Equiv.sum_comp (Equiv.mulRight σ) (fun τ =>
      conj ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ j, ⟪v j, w ((τ * σ⁻¹) j)⟫_ℂ))).symm.trans ?_
    refine Finset.sum_congr rfl fun ρ _ => ?_
    change conj ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (((Equiv.Perm.sign (ρ * σ) : ℤ) : ℂ) * ∏ j, ⟪v j, w ((ρ * σ * σ⁻¹) j)⟫_ℂ) = _
    simp only [mul_inv_cancel_right, map_mul, Units.val_mul, Int.cast_mul, map_intCast]
    have hsq : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> norm_num
    linear_combination (((Equiv.Perm.sign ρ : ℤ) : ℂ) * ∏ j, ⟪v j, w (ρ j)⟫_ℂ) * hsq
  simp_rw [hσ]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  rw [Matrix.det_apply]
  refine (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))) (fun ρ =>
    ((Equiv.Perm.sign ρ : ℤ) : ℂ) * ∏ j, ⟪v j, w (ρ j)⟫_ℂ)).symm.trans ?_
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have hinv : ((Equiv.Perm.sign ρ⁻¹ : ℤ) : ℂ) = ((Equiv.Perm.sign ρ : ℤ) : ℂ) := by
    rw [map_inv]
    rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h | h <;> rw [h] <;> norm_num
  have hprod : (∏ j : Fin n, ⟪v j, w (ρ⁻¹ j)⟫_ℂ) = ∏ i : Fin n, ⟪v (ρ i), w i⟫_ℂ :=
    (Fintype.prod_equiv ρ _ _ fun i => congrArg (⟪v (ρ i), w ·⟫_ℂ)
      (ρ.symm_apply_apply i).symm).symm
  change ((Equiv.Perm.sign ρ⁻¹ : ℤ) : ℂ) * ∏ j, ⟪v j, w (ρ⁻¹ j)⟫_ℂ = _
  rw [hinv, hprod, Units.smul_def, zsmul_eq_mul]
  rfl

private theorem inner_mjAntiProd (n : ℕ) (v w : Fin n → mjH1) :
    ⟪mjAntiProd n v, mjAntiProd n w⟫_ℂ =
      Matrix.det (Matrix.of fun i j : Fin n => ⟪v i, w j⟫_ℂ) := by
  simp only [mjAntiProd, inner_smul_left, inner_smul_right, inner_mjAntiSum]
  have hc : SymmetricL2Realization.normalization n *
      conj (SymmetricL2Realization.normalization n) * (n.factorial : ℂ) = 1 := by
    change SymmetricL2Realization.normalization n * star (SymmetricL2Realization.normalization n) *
      (n.factorial : ℂ) = 1
    rw [mul_comm (SymmetricL2Realization.normalization n)]
    exact SymmetricL2Realization.normalization_sq_mul_factorial n
  rw [← mul_assoc, ← mul_assoc, hc, one_mul]

private def mjSpan (n : ℕ) : Submodule ℂ (mjProd n) :=
  Submodule.span ℂ (Set.range (mjAntiProd n))

private def mjSector (n : ℕ) : Submodule ℂ (mjProd n) :=
  (mjSpan n).topologicalClosure

private theorem mjSector_complete (n : ℕ) : CompleteSpace ↥(mjSector n) :=
  (mjSpan n).isClosed_topologicalClosure.completeSpace_coe

private def mjPure (n : ℕ) (v : Fin n → mjH1) : ↥(mjSector n) :=
  ⟨mjAntiProd n v, Submodule.le_topologicalClosure (s := mjSpan n) (Submodule.subset_span ⟨v, rfl⟩)⟩

private theorem inner_mjPure (n : ℕ) (v w : Fin n → mjH1) :
    ⟪mjPure n v, mjPure n w⟫_ℂ =
      Matrix.det (Matrix.of fun i j : Fin n => ⟪v i, w j⟫_ℂ) :=
  inner_mjAntiProd n v w

private def mjSrc (n : ℕ) : ((Fin n → mjH1) →₀ ℂ) →ₗ[ℂ] ↥(mjSector n) :=
  Finsupp.linearCombination ℂ (mjPure n)

private theorem mjSrc_denseRange (n : ℕ) : DenseRange (mjSrc n) := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hx : (x : mjProd n) ∈ closure (mjSpan n : Set (mjProd n)) := x.property
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hx ε hε
  have hmem : y ∈ LinearMap.range (Finsupp.linearCombination ℂ (mjAntiProd n)) := by
    rwa [Finsupp.range_linearCombination]
  obtain ⟨a, rfl⟩ := hmem
  refine ⟨mjSrc n a, ⟨a, rfl⟩, ?_⟩
  have hval : (mjSrc n a : mjProd n) = Finsupp.linearCombination ℂ (mjAntiProd n) a := by
    simp only [mjSrc, Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum,
      SetLike.val_smul, mjPure]
  simpa only [Subtype.dist_eq, hval] using hdist

private def mjCreateAlg (n : ℕ) (ξ : mjH1) :
    ((Fin n → mjH1) →₀ ℂ) →ₗ[ℂ] ((Fin (n + 1) → mjH1) →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun v => Finsupp.single (Fin.cons ξ v) (1 : ℂ)

private def mjAnnihAlg (n : ℕ) (ξ : mjH1) :
    ((Fin (n + 1) → mjH1) →₀ ℂ) →ₗ[ℂ] ((Fin n → mjH1) →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun v =>
    ∑ k : Fin (n + 1), ((-1 : ℂ) ^ (k : ℕ) * ⟪ξ, v k⟫_ℂ) • Finsupp.single (v ∘ k.succAbove) 1

private theorem inner_mjCreateAlg_eq_mjAnnihAlg (n : ℕ) (ξ : mjH1)
    (a : (Fin n → mjH1) →₀ ℂ) (b : (Fin (n + 1) → mjH1) →₀ ℂ) :
    ⟪mjSrc (n + 1) (mjCreateAlg n ξ a), mjSrc (n + 1) b⟫_ℂ =
      ⟪mjSrc n a, mjSrc n (mjAnnihAlg n ξ b)⟫_ℂ := by
  classical
  refine Finsupp.induction_linear a (by simp) (fun a₁ a₂ h₁ h₂ => by
    simp only [map_add, inner_add_left, h₁, h₂]) fun v c => ?_
  refine Finsupp.induction_linear b (by simp) (fun b₁ b₂ h₁ h₂ => by
    simp only [map_add, inner_add_right, h₁, h₂]) fun w d => ?_
  simp only [mjCreateAlg, mjAnnihAlg, mjSrc, Finsupp.linearCombination_single, map_smul, map_sum,
    inner_smul_left, inner_smul_right, one_smul, inner_sum]
  rw [inner_mjPure, Matrix.det_succ_row_zero]
  have hrow : ∀ j : Fin (n + 1),
      (Matrix.of fun (i k : Fin (n + 1)) =>
        ⟪(Fin.cons ξ v : Fin (n + 1) → mjH1) i, w k⟫_ℂ) 0 j = ⟪ξ, w j⟫_ℂ := fun _ => rfl
  have hsub : ∀ j : Fin (n + 1),
      Matrix.det ((Matrix.of fun (i k : Fin (n + 1)) =>
        ⟪(Fin.cons ξ v : Fin (n + 1) → mjH1) i, w k⟫_ℂ).submatrix
        Fin.succ j.succAbove) = ⟪mjPure n v, mjPure n (w ∘ j.succAbove)⟫_ℂ := fun j => by
    rw [inner_mjPure]
    rfl
  simp_rw [hrow, hsub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private theorem mjAnnihAlg_mjCreateAlg_zero (η ξ : mjH1) (a : (Fin 0 → mjH1) →₀ ℂ) :
    mjAnnihAlg 0 η (mjCreateAlg 0 ξ a) = ⟪η, ξ⟫_ℂ • a := by
  classical
  refine Finsupp.induction_linear a (by simp) (fun a₁ a₂ h₁ h₂ => by
    simp only [map_add, smul_add, h₁, h₂]) fun v c => ?_
  simp only [mjCreateAlg, mjAnnihAlg, Finsupp.linearCombination_single, map_smul, one_smul]
  rw [Fin.sum_univ_one]
  have hval : ((0 : Fin 1) : ℕ) = 0 := rfl
  have hcons : (Fin.cons ξ v : Fin 1 → mjH1) (0 : Fin 1) = ξ := rfl
  have heq : (Fin.cons ξ v : Fin 1 → mjH1) ∘ (0 : Fin 1).succAbove = v := funext fun i => i.elim0
  rw [hval, pow_zero, one_mul, hcons, heq, smul_smul, mul_comm, ← smul_smul,
    Finsupp.smul_single, smul_eq_mul, mul_one]

private theorem mjAnnihAlg_mjCreateAlg_succ (m : ℕ) (η ξ : mjH1)
    (a : (Fin (m + 1) → mjH1) →₀ ℂ) :
    mjAnnihAlg (m + 1) η (mjCreateAlg (m + 1) ξ a) + mjCreateAlg m ξ (mjAnnihAlg m η a) =
      ⟪η, ξ⟫_ℂ • a := by
  classical
  refine Finsupp.induction_linear a (by simp) (fun a₁ a₂ h₁ h₂ => by
    simp only [map_add, smul_add]; rw [← h₁, ← h₂]; abel) fun v c => ?_
  have h0 : (Fin.cons ξ v : Fin (m + 2) → mjH1) ∘ (0 : Fin (m + 2)).succAbove = v := funext fun i =>
    by simp
  have hs : ∀ k : Fin (m + 1),
      (Fin.cons ξ v : Fin (m + 2) → mjH1) ∘ k.succ.succAbove =
        (Fin.cons ξ (v ∘ k.succAbove) : Fin (m + 1) → mjH1) := fun k => funext fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Fin.succAbove]
    · change (Fin.cons ξ v : Fin (m + 2) → mjH1) (k.succ.succAbove j.succ) = v (k.succAbove j)
      by_cases h : j.castSucc < k
      · have h' : j.succ.castSucc < k.succ := by
          rw [Fin.castSucc_succ]; exact Fin.succ_lt_succ_iff.mpr h
        rw [Fin.succAbove_of_castSucc_lt _ _ h', Fin.succAbove_of_castSucc_lt _ _ h,
          Fin.castSucc_succ]
        rfl
      · have hle : k ≤ j.castSucc := not_lt.mp h
        have hle' : k.succ ≤ j.succ.castSucc := by
          rw [Fin.castSucc_succ]; exact Fin.succ_le_succ_iff.mpr hle
        rw [Fin.succAbove_of_le_castSucc _ _ hle', Fin.succAbove_of_le_castSucc _ _ hle]
        rfl
  have hcz : (Fin.cons ξ v : Fin (m + 2) → mjH1) (0 : Fin (m + 2)) = ξ := rfl
  have hcs : ∀ k : Fin (m + 1), (Fin.cons ξ v : Fin (m + 2) → mjH1) k.succ = v k := fun _ => rfl
  have hpow : ∀ k : ℕ, (-1 : ℂ) ^ (k + 1) = -((-1 : ℂ) ^ k) := fun k => by rw [pow_succ]; ring
  simp only [mjCreateAlg, mjAnnihAlg, Finsupp.linearCombination_single, map_smul, map_sum,
    one_smul]
  conv_lhs => arg 1; rw [Fin.sum_univ_succ]
  simp only [h0, hs, hcz, hcs, Fin.val_zero, pow_zero, one_mul, Fin.val_succ, hpow, neg_mul,
    neg_smul, Finset.sum_neg_distrib, smul_add, smul_neg, add_assoc, neg_add_cancel, add_zero]
  rw [smul_smul, mul_comm, ← smul_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

private theorem mjCreate_annih_norm_sq_zero (ξ : mjH1) (a : (Fin 0 → mjH1) →₀ ℂ) :
    ‖mjSrc 1 (mjCreateAlg 0 ξ a)‖ ^ 2 = ‖ξ‖ ^ 2 * ‖mjSrc 0 a‖ ^ 2 := by
  have hc : (‖mjSrc 1 (mjCreateAlg 0 ξ a)‖ : ℂ) ^ 2 =
      (‖ξ‖ : ℂ) ^ 2 * (‖mjSrc 0 a‖ : ℂ) ^ 2 := by
    rw [← mjInner_self_eq, inner_mjCreateAlg_eq_mjAnnihAlg,
      mjAnnihAlg_mjCreateAlg_zero, map_smul, inner_smul_right,
      mjInner_self_eq, mjInner_self_eq]
  exact_mod_cast hc

private theorem mjCreate_annih_norm_sq_succ (m : ℕ) (ξ : mjH1) (a : (Fin (m + 1) → mjH1) →₀ ℂ) :
    ‖mjSrc (m + 2) (mjCreateAlg (m + 1) ξ a)‖ ^ 2 + ‖mjSrc m (mjAnnihAlg m ξ a)‖ ^ 2 =
      ‖ξ‖ ^ 2 * ‖mjSrc (m + 1) a‖ ^ 2 := by
  have hc : (‖mjSrc (m + 2) (mjCreateAlg (m + 1) ξ a)‖ : ℂ) ^ 2 +
      (‖mjSrc m (mjAnnihAlg m ξ a)‖ : ℂ) ^ 2 =
      (‖ξ‖ : ℂ) ^ 2 * (‖mjSrc (m + 1) a‖ : ℂ) ^ 2 := by
    have h1 : ⟪mjSrc (m + 2) (mjCreateAlg (m + 1) ξ a),
        mjSrc (m + 2) (mjCreateAlg (m + 1) ξ a)⟫_ℂ =
        ⟪mjSrc (m + 1) a, mjSrc (m + 1) (mjAnnihAlg (m + 1) ξ (mjCreateAlg (m + 1) ξ a))⟫_ℂ :=
      inner_mjCreateAlg_eq_mjAnnihAlg (m + 1) ξ a _
    have h2 : ⟪mjSrc m (mjAnnihAlg m ξ a), mjSrc m (mjAnnihAlg m ξ a)⟫_ℂ =
        ⟪mjSrc (m + 1) a, mjSrc (m + 1) (mjCreateAlg m ξ (mjAnnihAlg m ξ a))⟫_ℂ := by
      rw [← inner_conj_symm (mjSrc m (mjAnnihAlg m ξ a)),
        ← inner_mjCreateAlg_eq_mjAnnihAlg m ξ (mjAnnihAlg m ξ a) a, inner_conj_symm]
    rw [← mjInner_self_eq _ (mjSrc (m + 2) _), ← mjInner_self_eq _ (mjSrc m _), h1, h2,
      ← inner_add_right, ← map_add, mjAnnihAlg_mjCreateAlg_succ, map_smul, inner_smul_right,
      mjInner_self_eq, mjInner_self_eq]
  exact_mod_cast hc

private theorem mjCreatePre_norm_le (n : ℕ) (ξ : mjH1) (a : (Fin n → mjH1) →₀ ℂ) :
    ‖(mjSrc (n + 1)).comp (mjCreateAlg n ξ) a‖ ≤ ‖ξ‖ * ‖mjSrc n a‖ := by
  have hsq : ‖mjSrc (n + 1) (mjCreateAlg n ξ a)‖ ^ 2 ≤ (‖ξ‖ * ‖mjSrc n a‖) ^ 2 := by
    rw [mul_pow]
    cases n with
    | zero => exact (mjCreate_annih_norm_sq_zero ξ a).le
    | succ m =>
      have h := mjCreate_annih_norm_sq_succ m ξ a
      nlinarith [sq_nonneg ‖mjSrc m (mjAnnihAlg m ξ a)‖]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private theorem mjAnnihPre_norm_le (n : ℕ) (ξ : mjH1) (a : (Fin (n + 1) → mjH1) →₀ ℂ) :
    ‖(mjSrc n).comp (mjAnnihAlg n ξ) a‖ ≤ ‖ξ‖ * ‖mjSrc (n + 1) a‖ := by
  have hsq : ‖mjSrc n (mjAnnihAlg n ξ a)‖ ^ 2 ≤ (‖ξ‖ * ‖mjSrc (n + 1) a‖) ^ 2 := by
    rw [mul_pow]
    have h := mjCreate_annih_norm_sq_succ n ξ a
    nlinarith [sq_nonneg ‖mjSrc (n + 2) (mjCreateAlg (n + 1) ξ a)‖]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private def mjCreateSec (n : ℕ) (ξ : mjH1) : ↥(mjSector n) →L[ℂ] ↥(mjSector (n + 1)) :=
  have : CompleteSpace ↥(mjSector (n + 1)) := mjSector_complete (n + 1)
  ((mjSrc (n + 1)).comp (mjCreateAlg n ξ)).extendOfNorm (mjSrc n)

private def mjAnnihSec (n : ℕ) (ξ : mjH1) : ↥(mjSector (n + 1)) →L[ℂ] ↥(mjSector n) :=
  have : CompleteSpace ↥(mjSector n) := mjSector_complete n
  ((mjSrc n).comp (mjAnnihAlg n ξ)).extendOfNorm (mjSrc (n + 1))

private theorem mjCreateSec_src (n : ℕ) (ξ : mjH1) (a : (Fin n → mjH1) →₀ ℂ) :
    mjCreateSec n ξ (mjSrc n a) = mjSrc (n + 1) (mjCreateAlg n ξ a) := by
  have : CompleteSpace ↥(mjSector (n + 1)) := mjSector_complete (n + 1)
  exact LinearMap.extendOfNorm_eq (mjSrc_denseRange n) ⟨‖ξ‖, mjCreatePre_norm_le n ξ⟩ a

private theorem mjCreateSec_pure (n : ℕ) (ξ : mjH1) (v : Fin n → mjH1) :
    mjCreateSec n ξ (mjPure n v) = mjPure (n + 1) (Fin.cons ξ v) := by
  simpa only [mjSrc, mjCreateAlg, Finsupp.linearCombination_single, one_smul] using
    mjCreateSec_src n ξ (Finsupp.single v 1)

private theorem mjCreateSec_norm_le (n : ℕ) (ξ : mjH1) (x : ↥(mjSector n)) :
    ‖mjCreateSec n ξ x‖ ≤ ‖ξ‖ * ‖x‖ := by
  have : CompleteSpace ↥(mjSector (n + 1)) := mjSector_complete (n + 1)
  exact LinearMap.norm_extendOfNorm_apply_le (mjSrc_denseRange n) ‖ξ‖
    (mjCreatePre_norm_le n ξ) x

private theorem mjAnnihSec_src (n : ℕ) (ξ : mjH1) (a : (Fin (n + 1) → mjH1) →₀ ℂ) :
    mjAnnihSec n ξ (mjSrc (n + 1) a) = mjSrc n (mjAnnihAlg n ξ a) := by
  have : CompleteSpace ↥(mjSector n) := mjSector_complete n
  exact LinearMap.extendOfNorm_eq (mjSrc_denseRange (n + 1)) ⟨‖ξ‖, mjAnnihPre_norm_le n ξ⟩ a

private theorem mjAnnihSec_pure (n : ℕ) (ξ : mjH1) (v : Fin (n + 1) → mjH1) :
    mjAnnihSec n ξ (mjPure (n + 1) v) =
      ∑ k : Fin (n + 1), ((-1 : ℂ) ^ (k : ℕ) * ⟪ξ, v k⟫_ℂ) • mjPure n (v ∘ k.succAbove) := by
  simpa only [mjSrc, mjAnnihAlg, Finsupp.linearCombination_single, one_smul, map_sum,
    map_smul] using mjAnnihSec_src n ξ (Finsupp.single v 1)

private theorem mjAnnihSec_norm_le (n : ℕ) (ξ : mjH1) (x : ↥(mjSector (n + 1))) :
    ‖mjAnnihSec n ξ x‖ ≤ ‖ξ‖ * ‖x‖ := by
  have : CompleteSpace ↥(mjSector n) := mjSector_complete n
  exact LinearMap.norm_extendOfNorm_apply_le (mjSrc_denseRange (n + 1)) ‖ξ‖
    (mjAnnihPre_norm_le n ξ) x

private theorem mjCreateSec_adjoint_mjAnnihSec (n : ℕ) (ξ : mjH1)
    (x : ↥(mjSector n)) (y : ↥(mjSector (n + 1))) :
    ⟪mjCreateSec n ξ x, y⟫_ℂ = ⟪x, mjAnnihSec n ξ y⟫_ℂ := by
  refine (mjSrc_denseRange n).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_
  refine (mjSrc_denseRange (n + 1)).induction_on y
    (isClosed_eq (by fun_prop) (by fun_prop)) fun b => ?_
  rw [mjCreateSec_src, mjAnnihSec_src]
  exact inner_mjCreateAlg_eq_mjAnnihAlg n ξ a b

private theorem mjCarSec_zero (η ξ : mjH1) (x : ↥(mjSector 0)) :
    mjAnnihSec 0 η (mjCreateSec 0 ξ x) = ⟪η, ξ⟫_ℂ • x := by
  refine (mjSrc_denseRange 0).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_
  rw [mjCreateSec_src, mjAnnihSec_src, mjAnnihAlg_mjCreateAlg_zero, map_smul]

private theorem mjCarSec_succ (m : ℕ) (η ξ : mjH1) (x : ↥(mjSector (m + 1))) :
    mjAnnihSec (m + 1) η (mjCreateSec (m + 1) ξ x) + mjCreateSec m ξ (mjAnnihSec m η x) =
      ⟪η, ξ⟫_ℂ • x := by
  refine (mjSrc_denseRange (m + 1)).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_
  rw [mjCreateSec_src, mjAnnihSec_src, mjAnnihSec_src, mjCreateSec_src, ← map_add,
    mjAnnihAlg_mjCreateAlg_succ, map_smul]

private theorem mjCreateSec_anticomm (n : ℕ) (ξ η : mjH1) (x : ↥(mjSector n)) :
    mjCreateSec (n + 1) ξ (mjCreateSec n η x) + mjCreateSec (n + 1) η (mjCreateSec n ξ x) = 0 := by
  refine (mjSrc_denseRange n).induction_on x
    (isClosed_eq (by fun_prop) continuous_const) fun a => ?_
  classical
  refine Finsupp.induction_linear a (by simp) (fun a₁ a₂ h₁ h₂ => by
    simp only [map_add]; rw [add_add_add_comm, h₁, h₂, add_zero]) fun v c => ?_
  simp only [mjSrc, Finsupp.linearCombination_single, map_smul, mjCreateSec_pure]
  rw [← smul_add]
  suffices h : mjPure (n + 2) (Fin.cons ξ (Fin.cons η v)) +
      mjPure (n + 2) (Fin.cons η (Fin.cons ξ v)) = 0 by rw [h, smul_zero]
  apply Subtype.ext
  rw [Submodule.coe_add, Submodule.coe_zero]
  change mjAntiProd (n + 2) (Fin.cons ξ (Fin.cons η v)) +
    mjAntiProd (n + 2) (Fin.cons η (Fin.cons ξ v)) = 0
  have hcomp : Fin.cons η (Fin.cons ξ v) =
      Fin.cons ξ (Fin.cons η v) ∘ Equiv.swap (0 : Fin (n + 2)) 1 := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · simp
    · simp
    · have h0 : k.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
      have h1 : k.succ.succ ≠ (1 : Fin (n + 2)) := by
        intro h; exact Fin.succ_ne_zero k (Fin.succ_injective _ h)
      simp [Equiv.swap_apply_of_ne_of_ne h0 h1]
  rw [hcomp, mjAntiProd_comp_perm, Equiv.Perm.sign_swap (Fin.zero_ne_one)]
  simp

private theorem mjAnnihSec_anticomm (n : ℕ) (ξ η : mjH1) (x : ↥(mjSector (n + 2))) :
    mjAnnihSec n ξ (mjAnnihSec (n + 1) η x) + mjAnnihSec n η (mjAnnihSec (n + 1) ξ x) = 0 := by
  refine ext_inner_left ℂ fun y => ?_
  rw [inner_add_right, ← mjCreateSec_adjoint_mjAnnihSec, ← mjCreateSec_adjoint_mjAnnihSec,
    ← mjCreateSec_adjoint_mjAnnihSec, ← mjCreateSec_adjoint_mjAnnihSec, ← inner_add_left,
    mjCreateSec_anticomm n η ξ y, inner_zero_left, inner_zero_right]

private theorem mjCLM_add_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (A B : E →L[ℂ] F) (x : E) :
    (A + B) x = A x + B x := rfl

private theorem mjCLM_smul_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (c : ℂ) (A : E →L[ℂ] F) (x : E) :
    (c • A) x = c • A x := rfl

private theorem mjAnnihSec_add (n : ℕ) (ξ η : mjH1) :
    mjAnnihSec n (ξ + η) = mjAnnihSec n ξ + mjAnnihSec n η := by
  apply ContinuousLinearMap.ext; intro x
  refine (mjSrc_denseRange (n + 1)).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_
  classical
  refine Finsupp.induction_linear a (by simp) (fun a₁ a₂ h₁ h₂ => by
    simp only [map_add, mjCLM_add_apply] at h₁ h₂ ⊢
    rw [h₁, h₂]) fun v c => ?_
  simp only [mjSrc, Finsupp.linearCombination_single, map_smul, mjCLM_add_apply,
    mjAnnihSec_pure, inner_add_left, mul_add, add_smul, Finset.sum_add_distrib, smul_add]

private theorem mjAnnihSec_smul (n : ℕ) (c : ℂ) (ξ : mjH1) :
    mjAnnihSec n (c • ξ) = conj c • mjAnnihSec n ξ := by
  apply ContinuousLinearMap.ext; intro x
  refine (mjSrc_denseRange (n + 1)).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_
  classical
  refine Finsupp.induction_linear a (by simp) (fun a₁ a₂ h₁ h₂ => by
    simp only [map_add, mjCLM_smul_apply] at h₁ h₂ ⊢
    rw [h₁, h₂]) fun v d => ?_
  simp only [mjSrc, Finsupp.linearCombination_single, map_smul, mjCLM_smul_apply,
    mjAnnihSec_pure, inner_smul_left, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, smul_smul, smul_smul]
  congr 1
  ring

private theorem mjCreateSec_add (n : ℕ) (ξ η : mjH1) :
    mjCreateSec n (ξ + η) = mjCreateSec n ξ + mjCreateSec n η := by
  apply ContinuousLinearMap.ext; intro x
  refine ext_inner_right ℂ fun y => ?_
  rw [mjCLM_add_apply, inner_add_left, mjCreateSec_adjoint_mjAnnihSec,
    mjCreateSec_adjoint_mjAnnihSec, mjCreateSec_adjoint_mjAnnihSec, mjAnnihSec_add,
    mjCLM_add_apply, inner_add_right]

private theorem mjCreateSec_smul (n : ℕ) (c : ℂ) (ξ : mjH1) :
    mjCreateSec n (c • ξ) = c • mjCreateSec n ξ := by
  apply ContinuousLinearMap.ext; intro x
  refine ext_inner_right ℂ fun y => ?_
  rw [mjCLM_smul_apply, inner_smul_left, mjCreateSec_adjoint_mjAnnihSec,
    mjCreateSec_adjoint_mjAnnihSec, mjAnnihSec_smul, mjCLM_smul_apply,
    inner_smul_right]

private def mjGammaPre (U : mjH1 →ₗᵢ[ℂ] mjH1) (n : ℕ) :
    ((Fin n → mjH1) →₀ ℂ) →ₗ[ℂ] ↥(mjSector n) :=
  Finsupp.linearCombination ℂ fun v => mjPure n (U ∘ v)

private theorem inner_mjGammaPre (U : mjH1 →ₗᵢ[ℂ] mjH1) (n : ℕ)
    (a b : (Fin n → mjH1) →₀ ℂ) :
    ⟪mjGammaPre U n a, mjGammaPre U n b⟫_ℂ = ⟪mjSrc n a, mjSrc n b⟫_ℂ := by
  classical
  simp only [mjGammaPre, mjSrc, Finsupp.linearCombination_apply, Finsupp.sum, inner_sum, sum_inner,
    inner_smul_left, inner_smul_right, inner_mjPure, Function.comp_apply, U.inner_map_map]

private def mjGammaSecCLM (U : mjH1 →ₗᵢ[ℂ] mjH1) (n : ℕ) :
    ↥(mjSector n) →L[ℂ] ↥(mjSector n) :=
  have : CompleteSpace ↥(mjSector n) := mjSector_complete n
  (mjGammaPre U n).extendOfNorm (mjSrc n)

private theorem mjGammaSecCLM_src (U : mjH1 →ₗᵢ[ℂ] mjH1) (n : ℕ) (a : (Fin n → mjH1) →₀ ℂ) :
    mjGammaSecCLM U n (mjSrc n a) = mjGammaPre U n a := by
  have : CompleteSpace ↥(mjSector n) := mjSector_complete n
  refine LinearMap.extendOfNorm_eq (mjSrc_denseRange n) ⟨1, fun x => ?_⟩ a
  rw [one_mul, @norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, inner_mjGammaPre]

private theorem mjGammaSecCLM_pure (U : mjH1 →ₗᵢ[ℂ] mjH1) (n : ℕ) (v : Fin n → mjH1) :
    mjGammaSecCLM U n (mjPure n v) = mjPure n (U ∘ v) := by
  simpa only [mjSrc, mjGammaPre, Finsupp.linearCombination_single, one_smul] using
    mjGammaSecCLM_src U n (Finsupp.single v 1)

private theorem mjGammaSecCLM_inner (U : mjH1 →ₗᵢ[ℂ] mjH1) (n : ℕ)
    (x y : ↥(mjSector n)) :
    ⟪mjGammaSecCLM U n x, mjGammaSecCLM U n y⟫_ℂ = ⟪x, y⟫_ℂ := by
  refine (mjSrc_denseRange n).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_
  refine (mjSrc_denseRange n).induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) fun b => ?_
  rw [mjGammaSecCLM_src, mjGammaSecCLM_src, inner_mjGammaPre]

private theorem mjGammaSecCLM_norm (U : mjH1 →ₗᵢ[ℂ] mjH1) (n : ℕ) (x : ↥(mjSector n)) :
    ‖mjGammaSecCLM U n x‖ = ‖x‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, mjGammaSecCLM_inner]

private theorem mjGammaSecCLM_id (n : ℕ) :
    mjGammaSecCLM LinearIsometry.id n = ContinuousLinearMap.id ℂ _ := by
  apply ContinuousLinearMap.ext; intro x
  refine (mjSrc_denseRange n).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_
  rw [mjGammaSecCLM_src]
  rfl

private theorem mjGammaSecCLM_comp (U V : mjH1 →ₗᵢ[ℂ] mjH1) (n : ℕ) :
    mjGammaSecCLM (U.comp V) n = (mjGammaSecCLM U n).comp (mjGammaSecCLM V n) := by
  apply ContinuousLinearMap.ext; intro x
  refine (mjSrc_denseRange n).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_
  classical
  refine Finsupp.induction_linear a (by simp) (fun a₁ a₂ h₁ h₂ => by
    simp only [map_add, ContinuousLinearMap.comp_apply] at h₁ h₂ ⊢; rw [h₁, h₂]) fun v c => ?_
  simp only [mjSrc, Finsupp.linearCombination_single, map_smul, ContinuousLinearMap.comp_apply,
    mjGammaSecCLM_pure]
  rfl

private theorem mjGammaSecCLM_create (U : mjH1 →ₗᵢ[ℂ] mjH1) (n : ℕ) (ξ : mjH1)
    (x : ↥(mjSector n)) :
    mjGammaSecCLM U (n + 1) (mjCreateSec n ξ x) = mjCreateSec n (U ξ) (mjGammaSecCLM U n x) := by
  refine (mjSrc_denseRange n).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_
  classical
  refine Finsupp.induction_linear a (by simp) (fun a₁ a₂ h₁ h₂ => by
    simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]) fun v c => ?_
  simp only [mjSrc, Finsupp.linearCombination_single, map_smul, mjCreateSec_pure,
    mjGammaSecCLM_pure]
  congr 2
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

private theorem mjGammaSecCLM_annih (U : mjH1 →ₗᵢ[ℂ] mjH1) (n : ℕ) (ξ : mjH1)
    (x : ↥(mjSector (n + 1))) :
    mjGammaSecCLM U n (mjAnnihSec n ξ x) = mjAnnihSec n (U ξ) (mjGammaSecCLM U (n + 1) x) := by
  refine (mjSrc_denseRange (n + 1)).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_
  classical
  refine Finsupp.induction_linear a (by simp) (fun a₁ a₂ h₁ h₂ => by
    simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]) fun v c => ?_
  simp only [mjSrc, Finsupp.linearCombination_single, map_smul, mjAnnihSec_pure, mjGammaSecCLM_pure,
    map_sum, Function.comp_apply, U.inner_map_map]
  rfl

private abbrev mjFock : Type := lp (fun n : ℕ => ↥(mjSector n)) 2

private theorem mjFock_complete : CompleteSpace mjFock := by
  have : ∀ n, CompleteSpace ↥(mjSector n) := mjSector_complete
  exact inferInstance

private def mjVac0 : ↥(mjSector 0) := mjPure 0 Fin.elim0

private theorem mjVac0_norm : ‖mjVac0‖ = 1 := by
  have h1 : (‖mjVac0‖ : ℂ) ^ 2 = 1 := by
    rw [← mjInner_self_eq, mjVac0, inner_mjPure, Matrix.det_isEmpty]
  have h2 : ‖mjVac0‖ ^ 2 = 1 := by exact_mod_cast h1
  nlinarith [norm_nonneg mjVac0]

private theorem mjSector0_span (x : ↥(mjSector 0)) : ∃ c : ℂ, x = c • mjVac0 := by
  have hmem : x ∈ Submodule.span ℂ ({mjVac0} : Set ↥(mjSector 0)) := by
    have hcl : IsClosed (Submodule.span ℂ ({mjVac0} : Set ↥(mjSector 0)) : Set ↥(mjSector 0)) :=
      Submodule.isClosed_of_finiteDimensional _
    refine (mjSrc_denseRange 0).induction_on x hcl fun a => ?_
    classical
    refine Finsupp.induction_linear a (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ h₁ h₂ => by rw [map_add]; exact Submodule.add_mem _ h₁ h₂) fun v c => ?_
    have hv : v = Fin.elim0 := funext fun i => i.elim0
    subst hv
    simp only [mjSrc, Finsupp.linearCombination_single]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  exact ⟨c, hc.symm⟩

private def mjVac : mjFock := lp.single 2 0 mjVac0

private theorem mjVac_norm : ‖mjVac‖ = 1 := by
  rw [mjVac, lp.norm_single (by norm_num), mjVac0_norm]

private def mjCreateLin (ξ : mjH1) : mjFock →ₗ[ℂ] mjFock where
  toFun x :=
    ⟨fun n => match n with
      | 0 => 0
      | k + 1 => mjCreateSec k ξ (x k), by
      refine memℓp_gen ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      have hx0 : Summable (fun k : ℕ => ‖x k‖ ^ 2) := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      rw [← summable_nat_add_iff 1]
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_) (hx0.mul_left (‖ξ‖ ^ 2))
      have h1 := mjCreateSec_norm_le k ξ (x k)
      simpa only [mul_pow] using (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h1⟩
  map_add' x y := by
    apply lp.ext; funext n
    cases n with
    | zero => simp
    | succ k => exact map_add (mjCreateSec k ξ) _ _
  map_smul' c x := by
    apply lp.ext; funext n
    cases n with
    | zero => simp
    | succ k => exact map_smul (mjCreateSec k ξ) c _

private def mjCreate (ξ : mjH1) : mjFock →L[ℂ] mjFock :=
  (mjCreateLin ξ).mkContinuous ‖ξ‖ fun x => by
    have hsq : ‖mjCreateLin ξ x‖ ^ 2 ≤ (‖ξ‖ * ‖x‖) ^ 2 := by
      rw [DirectSumBorelPVM.norm_sq_eq_tsum, mul_pow, DirectSumBorelPVM.norm_sq_eq_tsum,
        ← tsum_mul_left]
      have hsumL : Summable (fun n : ℕ => ‖mjCreateLin ξ x n‖ ^ 2) := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (lp.memℓp (mjCreateLin ξ x)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      have hsumR : Summable (fun k : ℕ => ‖ξ‖ ^ 2 * ‖x k‖ ^ 2) := by
        have hx0 : Summable (fun k : ℕ => ‖x k‖ ^ 2) := by
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
            (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        exact hx0.mul_left (‖ξ‖ ^ 2)
      rw [← hsumL.sum_add_tsum_nat_add 1, Finset.sum_range_one]
      have h0 : ‖mjCreateLin ξ x 0‖ ^ 2 = 0 := by
        change ‖(0 : ↥(mjSector 0))‖ ^ 2 = 0; simp
      rw [h0, zero_add]
      refine Summable.tsum_le_tsum (fun k => ?_) ((summable_nat_add_iff 1).mpr hsumL) hsumR
      change ‖mjCreateSec k ξ (x k)‖ ^ 2 ≤ _
      have h1 := mjCreateSec_norm_le k ξ (x k)
      simpa only [mul_pow] using (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h1
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private def mjAnnihLin (ξ : mjH1) : mjFock →ₗ[ℂ] mjFock where
  toFun x :=
    ⟨fun n => mjAnnihSec n ξ (x (n + 1)), by
      refine memℓp_gen ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      have hx0 : Summable (fun k : ℕ => ‖x k‖ ^ 2) := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      have hx : Summable (fun k : ℕ => ‖ξ‖ ^ 2 * ‖x (k + 1)‖ ^ 2) :=
        ((summable_nat_add_iff 1).mpr hx0).mul_left (‖ξ‖ ^ 2)
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_) hx
      have h1 := mjAnnihSec_norm_le k ξ (x (k + 1))
      simpa only [mul_pow] using (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h1⟩
  map_add' x y := by apply lp.ext; funext n; exact map_add (mjAnnihSec n ξ) _ _
  map_smul' c x := by apply lp.ext; funext n; exact map_smul (mjAnnihSec n ξ) c _

private def mjAnnih (ξ : mjH1) : mjFock →L[ℂ] mjFock :=
  (mjAnnihLin ξ).mkContinuous ‖ξ‖ fun x => by
    have hsq : ‖mjAnnihLin ξ x‖ ^ 2 ≤ (‖ξ‖ * ‖x‖) ^ 2 := by
      rw [DirectSumBorelPVM.norm_sq_eq_tsum, mul_pow, DirectSumBorelPVM.norm_sq_eq_tsum,
        ← tsum_mul_left]
      have hsumL : Summable (fun n : ℕ => ‖mjAnnihLin ξ x n‖ ^ 2) := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (lp.memℓp (mjAnnihLin ξ x)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      have hsumR : Summable (fun n : ℕ => ‖ξ‖ ^ 2 * ‖x n‖ ^ 2) := by
        have hx0 : Summable (fun k : ℕ => ‖x k‖ ^ 2) := by
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
            (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        exact hx0.mul_left (‖ξ‖ ^ 2)
      rw [← hsumR.sum_add_tsum_nat_add 1]
      have hle : (∑' k : ℕ, ‖mjAnnihLin ξ x k‖ ^ 2) ≤
          ∑' k : ℕ, ‖ξ‖ ^ 2 * ‖x (k + 1)‖ ^ 2 := by
        refine Summable.tsum_le_tsum (fun k => ?_) hsumL ((summable_nat_add_iff 1).mpr hsumR)
        change ‖mjAnnihSec k ξ (x (k + 1))‖ ^ 2 ≤ _
        have h1 := mjAnnihSec_norm_le k ξ (x (k + 1))
        simpa only [mul_pow] using (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h1
      have h0 : 0 ≤ ∑ i ∈ Finset.range 1, ‖ξ‖ ^ 2 * ‖x i‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private theorem mjCreate_norm_le (ξ : mjH1) (x : mjFock) : ‖mjCreate ξ x‖ ≤ ‖ξ‖ * ‖x‖ :=
  (mjCreateLin ξ).mkContinuous_norm_le (norm_nonneg ξ) _ |> fun h =>
    (ContinuousLinearMap.le_opNorm _ x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg x))

private theorem mjAnnih_norm_le (ξ : mjH1) (x : mjFock) : ‖mjAnnih ξ x‖ ≤ ‖ξ‖ * ‖x‖ :=
  (mjAnnihLin ξ).mkContinuous_norm_le (norm_nonneg ξ) _ |> fun h =>
    (ContinuousLinearMap.le_opNorm _ x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg x))

private theorem mjCreate_adjoint_mjAnnih (ξ : mjH1) (x y : mjFock) :
    ⟪mjCreate ξ x, y⟫_ℂ = ⟪x, mjAnnih ξ y⟫_ℂ := by
  have hsumL : Summable (fun n : ℕ => ⟪(mjCreate ξ x) n, y n⟫_ℂ) :=
    lp.summable_inner (mjCreate ξ x) y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← hsumL.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one]
  have h0 : ⟪(mjCreate ξ x) 0, y 0⟫_ℂ = 0 := by
    change ⟪(0 : ↥(mjSector 0)), y 0⟫_ℂ = 0; exact inner_zero_left _
  rw [h0, zero_add]
  refine tsum_congr fun k => ?_
  exact mjCreateSec_adjoint_mjAnnihSec k ξ (x k) (y (k + 1))

private theorem mjCar_ca (η ξ : mjH1) (x : mjFock) :
    mjAnnih η (mjCreate ξ x) + mjCreate ξ (mjAnnih η x) = ⟪η, ξ⟫_ℂ • x := by
  apply lp.ext; funext n
  cases n with
  | zero =>
    change mjAnnihSec 0 η (mjCreateSec 0 ξ (x 0)) + 0 = ⟪η, ξ⟫_ℂ • x 0
    rw [add_zero, mjCarSec_zero]
  | succ m =>
    exact mjCarSec_succ m η ξ (x (m + 1))

private theorem mjCar_cc (ξ η : mjH1) (x : mjFock) :
    mjCreate ξ (mjCreate η x) + mjCreate η (mjCreate ξ x) = 0 := by
  apply lp.ext; funext n
  cases n with
  | zero => simp [mjCreate, mjCreateLin]
  | succ m =>
    cases m with
    | zero => simp [mjCreate, mjCreateLin]
    | succ k => exact mjCreateSec_anticomm k ξ η (x k)

private theorem mjCar_aa (ξ η : mjH1) (x : mjFock) :
    mjAnnih ξ (mjAnnih η x) + mjAnnih η (mjAnnih ξ x) = 0 := by
  apply lp.ext; funext n
  exact mjAnnihSec_anticomm n ξ η (x (n + 2))

private theorem mjCreate_add (ξ η : mjH1) : mjCreate (ξ + η) = mjCreate ξ + mjCreate η := by
  apply ContinuousLinearMap.ext; intro x; apply lp.ext; funext n
  cases n with
  | zero => simp [mjCreate, mjCreateLin]
  | succ k => exact congrArg (fun T : _ →L[ℂ] _ => T (x k)) (mjCreateSec_add k ξ η)

private theorem mjCreate_smul (c : ℂ) (ξ : mjH1) : mjCreate (c • ξ) = c • mjCreate ξ := by
  apply ContinuousLinearMap.ext; intro x; apply lp.ext; funext n
  cases n with
  | zero => simp [mjCreate, mjCreateLin]
  | succ k => exact congrArg (fun T : _ →L[ℂ] _ => T (x k)) (mjCreateSec_smul k c ξ)

private theorem mjAnnih_add (ξ η : mjH1) : mjAnnih (ξ + η) = mjAnnih ξ + mjAnnih η := by
  apply ContinuousLinearMap.ext; intro x; apply lp.ext; funext n
  exact congrArg (fun T : _ →L[ℂ] _ => T (x (n + 1))) (mjAnnihSec_add n ξ η)

private theorem mjAnnih_smul (c : ℂ) (ξ : mjH1) : mjAnnih (c • ξ) = conj c • mjAnnih ξ := by
  apply ContinuousLinearMap.ext; intro x; apply lp.ext; funext n
  exact congrArg (fun T : _ →L[ℂ] _ => T (x (n + 1))) (mjAnnihSec_smul n c ξ)

private def mjGamma (U : mjH1 →ₗᵢ[ℂ] mjH1) : mjFock →L[ℂ] mjFock :=
  have : ∀ n, CompleteSpace ↥(mjSector n) := mjSector_complete
  DirectSumBorelCalculus.familyOp (fun n => mjGammaSecCLM U n) 1 zero_le_one
    fun n x => by rw [one_mul, mjGammaSecCLM_norm]

private theorem mjGamma_apply (U : mjH1 →ₗᵢ[ℂ] mjH1) (x : mjFock) (n : ℕ) :
    mjGamma U x n = mjGammaSecCLM U n (x n) := rfl

private theorem mjGamma_id : mjGamma LinearIsometry.id = 1 := by
  apply ContinuousLinearMap.ext; intro x; apply lp.ext; funext n
  rw [mjGamma_apply, mjGammaSecCLM_id]
  rfl

private theorem mjGamma_comp (U V : mjH1 →ₗᵢ[ℂ] mjH1) :
    mjGamma (U.comp V) = mjGamma U * mjGamma V := by
  apply ContinuousLinearMap.ext; intro x; apply lp.ext; funext n
  rw [mjGamma_apply, mjGammaSecCLM_comp]
  rfl

private theorem mjGamma_inner (U : mjH1 →ₗᵢ[ℂ] mjH1) (x y : mjFock) :
    ⟪mjGamma U x, mjGamma U y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact tsum_congr fun n => mjGammaSecCLM_inner U n (x n) (y n)

private theorem mjGamma_vac (U : mjH1 →ₗᵢ[ℂ] mjH1) : mjGamma U mjVac = mjVac := by
  apply lp.ext; funext n
  rw [mjGamma_apply]
  cases n with
  | zero =>
    change mjGammaSecCLM U 0 (mjPure 0 Fin.elim0) = mjPure 0 Fin.elim0
    rw [mjGammaSecCLM_pure]
    congr 1
    funext i; exact i.elim0
  | succ k =>
    change mjGammaSecCLM U (k + 1) 0 = 0
    exact map_zero _

private theorem mjGamma_create (U : mjH1 →ₗᵢ[ℂ] mjH1) (ξ : mjH1) (x : mjFock) :
    mjGamma U (mjCreate ξ x) = mjCreate (U ξ) (mjGamma U x) := by
  apply lp.ext; funext n
  cases n with
  | zero =>
    change mjGammaSecCLM U 0 0 = 0
    exact map_zero _
  | succ k =>
    exact mjGammaSecCLM_create U k ξ (x k)

private theorem mjGamma_annih (U : mjH1 →ₗᵢ[ℂ] mjH1) (ξ : mjH1) (x : mjFock) :
    mjGamma U (mjAnnih ξ x) = mjAnnih (U ξ) (mjGamma U x) := by
  apply lp.ext; funext n
  exact mjGammaSecCLM_annih U n ξ (x (n + 1))

private theorem mjSector_weakMixing (m : ℕ) (x y : ↥(mjSector (m + 1))) :
    Tendsto (fun t : ℝ =>
      ⟪x, mjGammaSecCLM (mjU1 ((Pi.single 1 t : MinkowskiSpace), (1 : SL2C))) (m + 1) y⟫_ℂ)
      atTop (𝓝 0) := by
  have hgen : ∀ v w : Fin (m + 1) → mjH1, Tendsto (fun t : ℝ =>
      ⟪mjPure (m + 1) v,
        mjGammaSecCLM (mjU1 ((Pi.single 1 t : MinkowskiSpace), (1 : SL2C))) (m + 1)
          (mjPure (m + 1) w)⟫_ℂ) atTop (𝓝 0) := fun v w => by
    have heq : ∀ t : ℝ, ⟪mjPure (m + 1) v,
        mjGammaSecCLM (mjU1 ((Pi.single 1 t : MinkowskiSpace), (1 : SL2C))) (m + 1)
          (mjPure (m + 1) w)⟫_ℂ =
        Matrix.det (Matrix.of fun i j : Fin (m + 1) =>
          ⟪v i, mjU1 ((Pi.single 1 t : MinkowskiSpace), (1 : SL2C)) (w j)⟫_ℂ) := fun t => by
      rw [mjGammaSecCLM_pure, inner_mjPure]
      rfl
    simp_rw [heq]
    have hmat : Tendsto (fun t : ℝ => Matrix.of fun i j : Fin (m + 1) =>
        ⟪v i, mjU1 ((Pi.single 1 t : MinkowskiSpace), (1 : SL2C)) (w j)⟫_ℂ)
        atTop (𝓝 (0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => mjU1_weakMixing (v i) (w j)
    have hdet0 : Matrix.det (0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) = 0 := Matrix.det_zero
    simpa only [Function.comp_def, id_eq, hdet0] using
      (continuous_id.matrix_det.continuousAt.tendsto).comp hmat
  have hsrc : ∀ a b : (Fin (m + 1) → mjH1) →₀ ℂ, Tendsto (fun t : ℝ =>
      ⟪mjSrc (m + 1) a,
        mjGammaSecCLM (mjU1 ((Pi.single 1 t : MinkowskiSpace), (1 : SL2C))) (m + 1)
          (mjSrc (m + 1) b)⟫_ℂ) atTop (𝓝 0) := fun a b => by
    classical
    refine Finsupp.induction_linear a (by simp) (fun a₁ a₂ h₁ h₂ => by
      simp_rw [map_add, inner_add_left]; simpa only [add_zero] using h₁.add h₂) fun v c => ?_
    refine Finsupp.induction_linear b (by simp) (fun b₁ b₂ h₁ h₂ => by
      simp_rw [map_add, inner_add_right]; simpa only [add_zero] using h₁.add h₂) fun w d => ?_
    simp_rw [mjSrc, Finsupp.linearCombination_single, map_smul, inner_smul_left, inner_smul_right]
    simpa only [mul_zero] using ((hgen v w).const_mul d).const_mul (conj c)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ : ℝ := min (ε / (3 * (‖x‖ + ‖y‖ + 1))) 1
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hδ_le : δ ≤ ε / (3 * (‖x‖ + ‖y‖ + 1)) := min_le_left _ _
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp (mjSrc_denseRange (m + 1) x) _ hδ
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := Metric.mem_closure_iff.mp (mjSrc_denseRange (m + 1) y) _ hδ
  have hsmall := Metric.tendsto_nhds.mp (hsrc a b) (ε / 3) (by positivity)
  filter_upwards [hsmall] with t ht
  rw [dist_zero_right] at ht ⊢
  rw [dist_eq_norm] at ha hb
  set Ut := mjGammaSecCLM (mjU1 ((Pi.single 1 t : MinkowskiSpace), (1 : SL2C))) (m + 1)
  have hsplit : ⟪x, Ut y⟫_ℂ =
      ⟪x - mjSrc (m + 1) a, Ut y⟫_ℂ + ⟪mjSrc (m + 1) a, Ut (y - mjSrc (m + 1) b)⟫_ℂ +
      ⟪mjSrc (m + 1) a, Ut (mjSrc (m + 1) b)⟫_ℂ := by
    rw [inner_sub_left, map_sub, inner_sub_right]; ring
  have hnorm_a : ‖mjSrc (m + 1) a‖ ≤ ‖x‖ + 1 := by
    have h1 := norm_sub_norm_le (mjSrc (m + 1) a) x
    rw [norm_sub_rev] at h1
    linarith
  have h1 : ‖⟪x - mjSrc (m + 1) a, Ut y⟫_ℂ‖ ≤ ‖x - mjSrc (m + 1) a‖ * ‖y‖ := by
    simpa only [Ut, mjGammaSecCLM_norm] using
      @norm_inner_le_norm ℂ _ _ _ _ (x - mjSrc (m + 1) a) (Ut y)
  have h2 : ‖⟪mjSrc (m + 1) a, Ut (y - mjSrc (m + 1) b)⟫_ℂ‖ ≤
      ‖mjSrc (m + 1) a‖ * ‖y - mjSrc (m + 1) b‖ := by
    simpa only [Ut, mjGammaSecCLM_norm] using
      @norm_inner_le_norm ℂ _ _ _ _ (mjSrc (m + 1) a) (Ut (y - mjSrc (m + 1) b))
  have hb1 : ‖x - mjSrc (m + 1) a‖ * ‖y‖ ≤ ε / 3 := by
    have hdiv : ε / (3 * (‖x‖ + ‖y‖ + 1)) * ‖y‖ ≤ ε / 3 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [norm_nonneg x, norm_nonneg y]
    exact (mul_le_mul_of_nonneg_right (ha.le.trans hδ_le) (norm_nonneg y)).trans hdiv
  have hb2 : ‖mjSrc (m + 1) a‖ * ‖y - mjSrc (m + 1) b‖ < ε / 3 := by
    have hm2 : (‖x‖ + 1) * (ε / (3 * (‖x‖ + ‖y‖ + 1))) ≤ ε / 3 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [norm_nonneg x, norm_nonneg y]
    have hmul : ‖mjSrc (m + 1) a‖ * ‖y - mjSrc (m + 1) b‖ < (‖x‖ + 1) * δ :=
      (mul_le_mul_of_nonneg_right hnorm_a (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left hb (by positivity))
    exact hmul.trans_le ((mul_le_mul_of_nonneg_left hδ_le (by positivity)).trans hm2)
  have htri : ‖⟪x, Ut y⟫_ℂ‖ ≤ ‖⟪x - mjSrc (m + 1) a, Ut y⟫_ℂ‖ +
      ‖⟪mjSrc (m + 1) a, Ut (y - mjSrc (m + 1) b)⟫_ℂ‖ +
      ‖⟪mjSrc (m + 1) a, Ut (mjSrc (m + 1) b)⟫_ℂ‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

private theorem mjFock_vac_unique (ψ : mjFock)
    (hinv : ∀ g : PoincareCover, mjGamma (mjU1 g) ψ = ψ) :
    ∃ c : ℂ, ψ = c • mjVac := by
  obtain ⟨c, hc⟩ := mjSector0_span (ψ 0)
  refine ⟨c, ?_⟩
  apply lp.ext; funext n
  cases n with
  | zero =>
    simpa only [mjVac, FunLike.coe_smul, Pi.smul_apply, lp.single_apply_self] using hc
  | succ m =>
    simp only [mjVac, FunLike.coe_smul, Pi.smul_apply,
      lp.single_apply_ne _ _ _ (Nat.succ_ne_zero m), smul_zero]
    have hfix : ∀ t : ℝ,
        mjGammaSecCLM (mjU1 ((Pi.single 1 t : MinkowskiSpace), (1 : SL2C))) (m + 1) (ψ (m + 1)) =
          ψ (m + 1) := fun t => congrArg (fun z : mjFock => z (m + 1))
      (hinv ((Pi.single 1 t : MinkowskiSpace), (1 : SL2C)))
    have hconst : Tendsto (fun _ : ℝ => ⟪ψ (m + 1), ψ (m + 1)⟫_ℂ) atTop (𝓝 (0 : ℂ)) := by
      simpa only [hfix] using mjSector_weakMixing m (ψ (m + 1)) (ψ (m + 1))
    have hz : ⟪ψ (m + 1), ψ (m + 1)⟫_ℂ = 0 :=
      tendsto_nhds_unique tendsto_const_nhds hconst
    exact inner_self_eq_zero.mp hz

private def mjTotalP (n : ℕ) (x : Fin n → mjX) : Fin 4 → ℝ :=
  fun μ => SymmetricL2Realization.totalFrequency n (mjFreq μ) x

private theorem mjTotalP_measurable (n : ℕ) : Measurable (mjTotalP n) :=
  measurable_pi_iff.mpr fun μ =>
    SymmetricL2Realization.measurable_totalFrequency n (mjFreq μ) (mjFreq_measurable μ)

private theorem mjTotalP_mem_cone (n : ℕ) (x : Fin n → mjX) : mjTotalP n x ∈ forwardLightCone :=
  MassShellSpectrum.totalMomentum_mem_forwardLightCone 1 n fun k => (x k).1

private def mjProdPVM (n : ℕ) : BorelPVM4 (mjProd n) :=
  MeasurableMapPVMOnL2.borelPVM4 (mjTotalP n) (mjTotalP_measurable n)

private theorem mjSector_phase_invariant (n : ℕ) (μ : Fin 4) (t : ℝ)
    (x : mjProd n) (hx : x ∈ mjSector n) :
    (((mjProdPVM n).marginalPVMB μ).expOp t) x ∈ mjSector n := by
  have : SigmaFinite mjNu := mjNu_sigmaFinite
  have hexp : ((mjProdPVM n).marginalPVMB μ).expOp t =
      UnboundedOperator.phaseL2 (SymmetricL2Realization.totalFrequency n (mjFreq μ))
        (SymmetricL2Realization.measurable_totalFrequency n (mjFreq μ) (mjFreq_measurable μ)) t :=
    MeasurableMapPVMOnL2.expOp_eq_phaseL2 _ _ t
  rw [hexp]
  have hcl : IsClosed ((mjSector n : Set (mjProd n))) := (mjSpan n).isClosed_topologicalClosure
  let f : mjProd n →L[ℂ] mjProd n :=
    UnboundedOperator.phaseL2 (SymmetricL2Realization.totalFrequency n (mjFreq μ))
      (SymmetricL2Realization.measurable_totalFrequency n (mjFreq μ) (mjFreq_measurable μ)) t
  have hf_span : (mjSpan n : Set (mjProd n)) ⊆ f ⁻¹' (mjSector n : Set (mjProd n)) := fun y hy => by
    change f y ∈ mjSector n
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ h₁ h₂ => by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun c _ _ h₁ => by rw [map_smul]; exact Submodule.smul_mem _ c h₁) hy
    rintro _ ⟨v, rfl⟩
    have hact : f (mjAntiProd n v) =
        mjAntiProd n (fun k => mjU1 ((Pi.single μ t : MinkowskiSpace), (1 : SL2C)) (v k)) := by
      simp only [mjAntiProd, mjAntiSum, map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      congr 1
      rw [mjU1_shift_axis μ t]
      exact (SymmetricL2Realization.product_phase mjNu n (mjFreq μ) (mjFreq_measurable μ) t
        (v ∘ σ)).symm
    rw [hact]
    exact Submodule.le_topologicalClosure (s := mjSpan n) (Submodule.subset_span ⟨_, rfl⟩)
  exact (hcl.preimage f.continuous).closure_subset_iff.mpr hf_span hx

private theorem mjSector_pvm_invariant (n : ℕ) (S : Set (Fin 4 → ℝ)) (hS : MeasurableSet S)
    (x : ↥(mjSector n)) :
    ((mjProdPVM n).proj S hS).toClm ((mjSector n).subtypeₗᵢ x) ∈
      Set.range (mjSector n).subtypeₗᵢ := by
  have hmem : ((mjProdPVM n).proj S hS).toClm (x : mjProd n) ∈ mjSector n :=
    BorelPVM4SubspaceInvariance.proj_mem_of_marginals (mjProdPVM n) (mjSector n)
      (mjSpan n).isClosed_topologicalClosure
      (fun μ T hT y hy => BorelPVMInvariantSubspace.projection_mem_of_expOp_invariant
        ((mjProdPVM n).marginalPVMB μ) (mjSector n) (mjSpan n).isClosed_topologicalClosure
        (mjSector_phase_invariant n μ) T hT y hy)
      S hS (x : mjProd n) x.property
  exact ⟨⟨_, hmem⟩, rfl⟩

private def mjSectorPVM (n : ℕ) : @BorelPVM4 ↥(mjSector n) _ _ (mjSector_complete n) :=
  have : CompleteSpace ↥(mjSector n) := mjSector_complete n
  BorelPVMIsometricCompression.compress (mjProdPVM n) (mjSector n).subtypeₗᵢ
    (mjSector_pvm_invariant n)

private theorem mjSectorPVM_expOp (n : ℕ) (μ : Fin 4) (t : ℝ) :
    @BorelPVM.expOp ↥(mjSector n) _ _ (mjSector_complete n)
      (@BorelPVM4.marginalPVMB ↥(mjSector n) _ _ (mjSector_complete n) (mjSectorPVM n) μ) t =
      mjGammaSecCLM (mjU1 ((Pi.single μ t : MinkowskiSpace), (1 : SL2C))) n := by
  have : CompleteSpace ↥(mjSector n) := mjSector_complete n
  have : SigmaFinite mjNu := mjNu_sigmaFinite
  apply ContinuousLinearMap.ext; intro x
  refine (mjSrc_denseRange n).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_
  classical
  refine Finsupp.induction_linear a (by simp) (fun a₁ a₂ h₁ h₂ => by
    simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]) fun v c => ?_
  simp only [mjSrc, Finsupp.linearCombination_single, map_smul, mjGammaSecCLM_pure]
  congr 1
  apply Subtype.ext
  have hmap := BorelPVMIsometricCompression.map_expOp_marginal (mjProdPVM n)
    (mjSector n).subtypeₗᵢ (mjSector_pvm_invariant n) μ t (mjPure n v)
  have hexp : ((mjProdPVM n).marginalPVMB μ).expOp t =
      UnboundedOperator.phaseL2 (SymmetricL2Realization.totalFrequency n (mjFreq μ))
        (SymmetricL2Realization.measurable_totalFrequency n (mjFreq μ) (mjFreq_measurable μ)) t :=
    MeasurableMapPVMOnL2.expOp_eq_phaseL2 _ _ t
  change (mjSector n).subtypeₗᵢ
    (((BorelPVMIsometricCompression.compress (mjProdPVM n) (mjSector n).subtypeₗᵢ
      (mjSector_pvm_invariant n)).marginalPVMB μ).expOp t (mjPure n v)) = _
  rw [hmap, hexp]
  change UnboundedOperator.phaseL2 _ _ t (mjAntiProd n v) = mjAntiProd n _
  simp only [mjAntiProd, mjAntiSum, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [mjU1_shift_axis μ t]
  exact (SymmetricL2Realization.product_phase mjNu n (mjFreq μ) (mjFreq_measurable μ) t
    (v ∘ σ)).symm

private def mjFockPVM : @BorelPVM4 mjFock _ _ mjFock_complete :=
  have : ∀ n, CompleteSpace ↥(mjSector n) := mjSector_complete
  DirectSumBorelPVM.directSum mjSectorPVM

private theorem mjFockPVM_expOp (μ : Fin 4) (t : ℝ) :
    @BorelPVM.expOp mjFock _ _ mjFock_complete
      (@BorelPVM4.marginalPVMB mjFock _ _ mjFock_complete mjFockPVM μ) t =
      mjGamma (mjU1 ((Pi.single μ t : MinkowskiSpace), 1)) := by
  have : ∀ n, CompleteSpace ↥(mjSector n) := mjSector_complete
  have : CompleteSpace mjFock := mjFock_complete
  apply ContinuousLinearMap.ext; intro x; apply lp.ext; funext n
  have h := DirectSumBorelCalculus.expOp_apply mjSectorPVM μ t x n
  exact h.trans (congrArg (fun T : ↥(mjSector n) →L[ℂ] ↥(mjSector n) => T (x n))
    (mjSectorPVM_expOp n μ t))

private theorem mjFockPVM_support (S : Set (Fin 4 → ℝ)) (hS : MeasurableSet S)
    (hcone : S ⊆ forwardLightConeᶜ) :
    @BorelPVM4.proj mjFock _ _ mjFock_complete mjFockPVM S hS =
      @OrthogonalProjection.zero mjFock _ _ mjFock_complete := by
  have : ∀ n, CompleteSpace ↥(mjSector n) := mjSector_complete
  have : CompleteSpace mjFock := mjFock_complete
  refine DirectSumBorelPVM.directSum_proj_eq_zero mjSectorPVM S hS fun n => ?_
  refine BorelPVMIsometricCompression.compress_proj_eq_zero (mjProdPVM n) (mjSector n).subtypeₗᵢ
    (mjSector_pvm_invariant n) S hS ?_
  refine MeasurableMapPVMOnL2.borelPVM4_proj_eq_zero_of_preimage_empty (mjTotalP n)
    (mjTotalP_measurable n) S hS ?_
  ext x
  simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
  exact fun hx => hcone hx (mjTotalP_mem_cone n x)

private theorem mjFock_secondCountable : SecondCountableTopology mjFock := by
  have hsec : ∀ n : ℕ, TopologicalSpace.SeparableSpace ↥(mjSector n) := fun n => by
    have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
    have : SigmaFinite mjNu := mjNu_sigmaFinite
    have : SecondCountableTopology (mjProd n) := MeasureTheory.Lp.SecondCountableTopology
    exact TopologicalSpace.SecondCountableTopology.to_separableSpace
  exact lp.secondCountableTopology_of_countable (by norm_num)

private def mjField (α : Bool × Fin 2) (f : SchwartzSpace4) : mjFock →L[ℂ] mjFock :=
  match α with
  | (false, i) => mjAnnih (mjU i f) + mjCreate (mjV i f)
  | (true, i) => mjAnnih (mjV i f) + mjCreate (mjU i f)

private theorem mjField_add (α : Bool × Fin 2) (f g : SchwartzSpace4) :
    mjField α (f + g) = mjField α f + mjField α g := by
  rcases α with ⟨b, i⟩
  cases b
  · simp only [mjField, mjU_add, mjV_add, mjAnnih_add, mjCreate_add]; abel
  · simp only [mjField, mjU_add, mjV_add, mjAnnih_add, mjCreate_add]; abel

private theorem mjField_smul (α : Bool × Fin 2) (r : ℝ) (f : SchwartzSpace4) :
    mjField α (r • f) = (r : ℂ) • mjField α f := by
  rcases α with ⟨b, i⟩
  cases b
  · simp only [mjField, mjU_smul, mjV_smul, mjAnnih_smul, mjCreate_smul, Complex.conj_ofReal,
      smul_add]
  · simp only [mjField, mjU_smul, mjV_smul, mjAnnih_smul, mjCreate_smul, Complex.conj_ofReal,
      smul_add]

private theorem mjField_norm_le (α : Bool × Fin 2) (f : SchwartzSpace4) (x : mjFock) :
    ‖mjField α f x‖ ≤ (‖mjU α.2 f‖ + ‖mjV α.2 f‖) * ‖x‖ := by
  rcases α with ⟨b, i⟩
  cases b
  · calc ‖mjAnnih (mjU i f) x + mjCreate (mjV i f) x‖
        ≤ ‖mjAnnih (mjU i f) x‖ + ‖mjCreate (mjV i f) x‖ := norm_add_le _ _
      _ ≤ ‖mjU i f‖ * ‖x‖ + ‖mjV i f‖ * ‖x‖ :=
        add_le_add (mjAnnih_norm_le _ _) (mjCreate_norm_le _ _)
      _ = (‖mjU i f‖ + ‖mjV i f‖) * ‖x‖ := by ring
  · calc ‖mjAnnih (mjV i f) x + mjCreate (mjU i f) x‖
        ≤ ‖mjAnnih (mjV i f) x‖ + ‖mjCreate (mjU i f) x‖ := norm_add_le _ _
      _ ≤ ‖mjV i f‖ * ‖x‖ + ‖mjU i f‖ * ‖x‖ :=
        add_le_add (mjAnnih_norm_le _ _) (mjCreate_norm_le _ _)
      _ = (‖mjU i f‖ + ‖mjV i f‖) * ‖x‖ := by ring

private theorem mjField_herm (α : Bool × Fin 2) (f : SchwartzSpace4) (x y : mjFock) :
    ⟪mjField α f x, y⟫_ℂ = ⟪x, mjField (mjStarIndex α) f y⟫_ℂ := by
  have hadj : ∀ (ξ : mjH1) (u v : mjFock), ⟪mjAnnih ξ u, v⟫_ℂ = ⟪u, mjCreate ξ v⟫_ℂ :=
    fun ξ u v => by rw [← inner_conj_symm, ← mjCreate_adjoint_mjAnnih, inner_conj_symm]
  rcases α with ⟨b, i⟩
  cases b
  · rw [mjField, mjStarIndex, Bool.not_false, mjField, mjCLM_add_apply, mjCLM_add_apply,
      inner_add_left, inner_add_right, hadj, mjCreate_adjoint_mjAnnih, add_comm]
  · rw [mjField, mjStarIndex, Bool.not_true, mjField, mjCLM_add_apply, mjCLM_add_apply,
      inner_add_left, inner_add_right, hadj, mjCreate_adjoint_mjAnnih, add_comm]

private theorem mjField_cov (g : PoincareCover) (α : Bool × Fin 2) (f : SchwartzSpace4)
    (x : mjFock) :
    mjGamma (mjU1 g) (mjField α f x) =
      ∑ β : Bool × Fin 2, mjSpinRep g.2 α β •
        mjField β (poincareActTestFn g f) (mjGamma (mjU1 g) x) := by
  have hsum : ∀ F : Bool × Fin 2 → mjFock,
      (∑ β : Bool × Fin 2, F β) = F (false, 0) + F (false, 1) + F (true, 0) + F (true, 1) := by
    intro F
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two, Fin.sum_univ_two]
    abel
  rcases α with ⟨b, i⟩
  cases b
  · rw [hsum]
    simp only [mjField, mjSpinRep, Matrix.transpose_apply, mjCLM_add_apply,
      map_add, mjGamma_annih, mjGamma_create, mjU1_mjU, mjU1_mjV, Fin.sum_univ_two,
      mjAnnih_add, mjAnnih_smul, mjCreate_add, mjCreate_smul, Complex.conj_conj,
      mjCLM_smul_apply, zero_smul, add_zero, smul_add]
    abel
  · rw [hsum]
    simp only [mjField, mjSpinRep, Matrix.conjTranspose_apply, Complex.star_def,
      mjCLM_add_apply, map_add, mjGamma_annih, mjGamma_create, mjU1_mjU, mjU1_mjV,
      Fin.sum_univ_two, mjAnnih_add, mjAnnih_smul, mjCreate_add, mjCreate_smul,
      mjCLM_smul_apply, zero_smul, zero_add, smul_add]
    abel

private theorem mjField_anticomm (α β : Bool × Fin 2) (f g : SchwartzSpace4)
    (hsep : ∀ x y : EuclideanSpace ℝ (Fin 4), f x ≠ 0 → g y ≠ 0 →
      lorentzInner (WithLp.equiv 2 (Fin 4 → ℝ) x - WithLp.equiv 2 (Fin 4 → ℝ) y)
        (WithLp.equiv 2 (Fin 4 → ℝ) x - WithLp.equiv 2 (Fin 4 → ℝ) y) > 0)
    (x : mjFock) :
    mjField α f (mjField β g x) = (-1 : ℂ) • mjField β g (mjField α f x) := by
  have hgen : ∀ u₁ v₁ u₂ v₂ : mjH1,
      (mjAnnih u₁ + mjCreate v₁) ((mjAnnih u₂ + mjCreate v₂) x) +
      (mjAnnih u₂ + mjCreate v₂) ((mjAnnih u₁ + mjCreate v₁) x) =
      (⟪u₁, v₂⟫_ℂ + ⟪u₂, v₁⟫_ℂ) • x := fun u₁ v₁ u₂ v₂ => by
    simp only [mjCLM_add_apply, map_add]
    have h1 : mjAnnih u₁ (mjAnnih u₂ x) + mjAnnih u₂ (mjAnnih u₁ x) = 0 := mjCar_aa u₁ u₂ x
    have h2 : mjCreate v₁ (mjCreate v₂ x) + mjCreate v₂ (mjCreate v₁ x) = 0 := mjCar_cc v₁ v₂ x
    have h3 : mjAnnih u₁ (mjCreate v₂ x) + mjCreate v₂ (mjAnnih u₁ x) = ⟪u₁, v₂⟫_ℂ • x :=
      mjCar_ca u₁ v₂ x
    have h4 : mjAnnih u₂ (mjCreate v₁ x) + mjCreate v₁ (mjAnnih u₂ x) = ⟪u₂, v₁⟫_ℂ • x :=
      mjCar_ca u₂ v₁ x
    rw [add_smul, ← h3, ← h4]
    have hrearr :
        (mjAnnih u₁ (mjAnnih u₂ x) + mjCreate v₁ (mjAnnih u₂ x) +
          (mjAnnih u₁ (mjCreate v₂ x) + mjCreate v₁ (mjCreate v₂ x))) +
        (mjAnnih u₂ (mjAnnih u₁ x) + mjCreate v₂ (mjAnnih u₁ x) +
          (mjAnnih u₂ (mjCreate v₁ x) + mjCreate v₂ (mjCreate v₁ x))) =
        (mjAnnih u₁ (mjAnnih u₂ x) + mjAnnih u₂ (mjAnnih u₁ x)) +
        (mjCreate v₁ (mjCreate v₂ x) + mjCreate v₂ (mjCreate v₁ x)) +
        ((mjAnnih u₁ (mjCreate v₂ x) + mjCreate v₂ (mjAnnih u₁ x)) +
          (mjAnnih u₂ (mjCreate v₁ x) + mjCreate v₁ (mjAnnih u₂ x))) := by abel
    rw [hrearr, h1, h2, zero_add, zero_add]
  have hsep_symm : ∀ x y : EuclideanSpace ℝ (Fin 4), g x ≠ 0 → f y ≠ 0 →
      lorentzInner (WithLp.equiv 2 (Fin 4 → ℝ) x - WithLp.equiv 2 (Fin 4 → ℝ) y)
        (WithLp.equiv 2 (Fin 4 → ℝ) x - WithLp.equiv 2 (Fin 4 → ℝ) y) > 0 := fun x y hx hy => by
    have hneg : WithLp.equiv 2 (Fin 4 → ℝ) x - WithLp.equiv 2 (Fin 4 → ℝ) y =
        -(WithLp.equiv 2 (Fin 4 → ℝ) y - WithLp.equiv 2 (Fin 4 → ℝ) x) := by abel
    have hsymm : lorentzInner (-(WithLp.equiv 2 (Fin 4 → ℝ) y - WithLp.equiv 2 (Fin 4 → ℝ) x))
        (-(WithLp.equiv 2 (Fin 4 → ℝ) y - WithLp.equiv 2 (Fin 4 → ℝ) x)) =
        lorentzInner (WithLp.equiv 2 (Fin 4 → ℝ) y - WithLp.equiv 2 (Fin 4 → ℝ) x)
          (WithLp.equiv 2 (Fin 4 → ℝ) y - WithLp.equiv 2 (Fin 4 → ℝ) x) := by
      simp only [lorentzInner, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
    rw [hneg, hsymm]
    exact hsep y x hy hx
  suffices hsum : mjField α f (mjField β g x) + mjField β g (mjField α f x) = 0 by
    rw [neg_one_smul]
    exact eq_neg_of_add_eq_zero_left hsum
  rcases α with ⟨a, i⟩
  rcases β with ⟨b, j⟩
  cases a <;> cases b
  · rw [mjField, mjField, hgen, mj_anticomm_uv_zero i j f g hsep, zero_smul]
  · rw [mjField, mjField, hgen, mj_anticomm_uu_vv_zero i j f g hsep, zero_smul]
  · rw [mjField, mjField, hgen, add_comm, mj_anticomm_uu_vv_zero j i g f hsep_symm, zero_smul]
  · rw [mjField, mjField, hgen]
    have hconj : ⟪mjV i f, mjU j g⟫_ℂ + ⟪mjV j g, mjU i f⟫_ℂ = 0 := by
      have h0 := congrArg conj (mj_anticomm_uv_zero i j f g hsep)
      simp only [map_add, inner_conj_symm, map_zero] at h0
      rw [add_comm]
      exact h0
    rw [hconj, zero_smul]

private def mjApplyOps (ops : List ((Bool × Fin 2) × SchwartzSpace4)) (x : mjFock) : mjFock :=
  ops.foldr (fun ⟨α, f⟩ acc => mjField α f acc) x

private def mjVacDom : Submodule ℂ mjFock :=
  Submodule.span ℂ (Set.range fun ops => mjApplyOps ops mjVac)

private def mjK : Submodule ℂ mjFock := mjVacDom.topologicalClosure

private theorem mjK_complete : CompleteSpace ↥mjK := by
  have : CompleteSpace mjFock := mjFock_complete
  exact mjVacDom.isClosed_topologicalClosure.completeSpace_coe

private theorem mjK_separable : TopologicalSpace.SeparableSpace ↥mjK := by
  have : SecondCountableTopology mjFock := mjFock_secondCountable
  exact TopologicalSpace.SecondCountableTopology.to_separableSpace

private theorem mjVac_mem_mjK : mjVac ∈ mjK :=
  Submodule.le_topologicalClosure (s := mjVacDom) (Submodule.subset_span ⟨[], rfl⟩)

private theorem mjField_mem_mjVacDom (α : Bool × Fin 2) (f : SchwartzSpace4)
    {x : mjFock} (hx : x ∈ mjVacDom) : mjField α f x ∈ mjVacDom := by
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ h₁ h₂ => by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
    (fun c _ _ h₁ => by rw [map_smul]; exact Submodule.smul_mem _ c h₁) hx
  rintro _ ⟨ops, rfl⟩
  exact Submodule.subset_span ⟨(α, f) :: ops, rfl⟩

private theorem mjField_mem_mjK (α : Bool × Fin 2) (f : SchwartzSpace4)
    {x : mjFock} (hx : x ∈ mjK) : mjField α f x ∈ mjK :=
  ((mjVacDom.isClosed_topologicalClosure.preimage (mjField α f).continuous).closure_subset_iff.mpr
    fun _ hy => Submodule.le_topologicalClosure (s := mjVacDom) (mjField_mem_mjVacDom α f hy)) hx

private theorem mjGamma_mem_mjVacDom (g : PoincareCover) {x : mjFock} (hx : x ∈ mjVacDom) :
    mjGamma (mjU1 g) x ∈ mjVacDom := by
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ h₁ h₂ => by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
    (fun c _ _ h₁ => by rw [map_smul]; exact Submodule.smul_mem _ c h₁) hx
  rintro _ ⟨ops, rfl⟩
  induction ops with
  | nil =>
    change mjGamma (mjU1 g) mjVac ∈ mjVacDom
    rw [mjGamma_vac]
    exact Submodule.subset_span ⟨[], rfl⟩
  | cons p rest ih =>
    obtain ⟨α, f⟩ := p
    change mjGamma (mjU1 g) (mjField α f (mjApplyOps rest mjVac)) ∈ mjVacDom
    rw [mjField_cov]
    exact Submodule.sum_mem _ fun β _ =>
      Submodule.smul_mem _ _ (mjField_mem_mjVacDom β (poincareActTestFn g f) ih)

private theorem mjGamma_mem_mjK (g : PoincareCover) {x : mjFock} (hx : x ∈ mjK) :
    mjGamma (mjU1 g) x ∈ mjK :=
  ((mjVacDom.isClosed_topologicalClosure.preimage
    (mjGamma (mjU1 g)).continuous).closure_subset_iff.mpr
    fun _ hy => Submodule.le_topologicalClosure (s := mjVacDom) (mjGamma_mem_mjVacDom g hy)) hx

private def mjKPoincare (g : PoincareCover) : ↥mjK →L[ℂ] ↥mjK :=
  { toLinearMap :=
      { toFun := fun x => ⟨mjGamma (mjU1 g) x.val, mjGamma_mem_mjK g x.property⟩
        map_add' := fun x y => Subtype.ext (map_add _ x.val y.val)
        map_smul' := fun c x => Subtype.ext (map_smul _ c x.val) }
    cont := Continuous.subtype_mk ((mjGamma (mjU1 g)).continuous.comp continuous_subtypeVal) _ }

private def mjKField (α : Bool × Fin 2) (f : SchwartzSpace4) : ↥mjK →ₗ[ℂ] ↥mjK where
  toFun x := ⟨mjField α f x.val, mjField_mem_mjK α f x.property⟩
  map_add' x y := Subtype.ext (map_add _ x.val y.val)
  map_smul' c x := Subtype.ext (map_smul _ c x.val)

private theorem mjK_pvm_invariant (S : Set (Fin 4 → ℝ)) (hS : MeasurableSet S) (x : ↥mjK) :
    (@OrthogonalProjection.toClm mjFock _ _ mjFock_complete
      (@BorelPVM4.proj mjFock _ _ mjFock_complete mjFockPVM S hS)) (mjK.subtypeₗᵢ x) ∈
      Set.range mjK.subtypeₗᵢ := by
  have : CompleteSpace mjFock := mjFock_complete
  have hmem : (mjFockPVM.proj S hS).toClm (x : mjFock) ∈ mjK :=
    BorelPVM4SubspaceInvariance.proj_mem_of_marginals mjFockPVM mjK
      mjVacDom.isClosed_topologicalClosure
      (fun μ T hT y hy => BorelPVMInvariantSubspace.projection_mem_of_expOp_invariant
        (mjFockPVM.marginalPVMB μ) mjK mjVacDom.isClosed_topologicalClosure
        (fun t z hz => by
          rw [mjFockPVM_expOp μ t]
          exact mjGamma_mem_mjK ((Pi.single μ t : MinkowskiSpace), 1) hz) T hT y hy)
      S hS (x : mjFock) x.property
  exact ⟨⟨_, hmem⟩, rfl⟩

private def mjKPVM : @BorelPVM4 ↥mjK _ _ mjK_complete := by
  have : CompleteSpace mjFock := mjFock_complete
  have : CompleteSpace ↥mjK := mjK_complete
  exact BorelPVMIsometricCompression.compress mjFockPVM mjK.subtypeₗᵢ mjK_pvm_invariant

private theorem mjKPVM_expOp (μ : Fin 4) (t : ℝ) :
    @BorelPVM.expOp ↥mjK _ _ mjK_complete
      (@BorelPVM4.marginalPVMB ↥mjK _ _ mjK_complete mjKPVM μ) t =
      mjKPoincare ((Pi.single μ t : MinkowskiSpace), 1) := by
  have : CompleteSpace mjFock := mjFock_complete
  have : CompleteSpace ↥mjK := mjK_complete
  apply ContinuousLinearMap.ext; intro x; apply Subtype.ext
  have hmap := BorelPVMIsometricCompression.map_expOp_marginal mjFockPVM mjK.subtypeₗᵢ
    mjK_pvm_invariant μ t x
  change mjK.subtypeₗᵢ
    (((BorelPVMIsometricCompression.compress mjFockPVM mjK.subtypeₗᵢ
      mjK_pvm_invariant).marginalPVMB μ).expOp t x) = _
  rw [hmap, mjFockPVM_expOp μ t]
  rfl

private def mjKTheory :
    @GradedWightmanTheory (Bool × Fin 2) _ _ ↥mjK _ _ mjK_complete :=
  have : CompleteSpace ↥mjK := mjK_complete
  have : CompleteSpace mjFock := mjFock_complete
  let pOp : Fin 4 → UnboundedOperator ↥mjK :=
    fun μ => (mjKPVM.marginalPVMB μ).unitaryGroup.generator
  let hSA : ∀ μ : Fin 4, (pOp μ).IsSelfAdjoint := fun μ =>
    stones_theorem_reverse (mjKPVM.marginalPVMB μ).unitaryGroup
  { separable := mjK_separable
    commonDomain := ⊤
    domain_dense := dense_univ
    vacuum := ⟨mjVac, mjVac_mem_mjK⟩
    vacuum_in_domain := trivial
    vacuum_norm := mjVac_norm
    poincareRep := mjKPoincare
    poincareRep_mul := fun g₁ g₂ => by
      apply ContinuousLinearMap.ext; intro x; apply Subtype.ext
      change mjGamma (mjU1 (g₁ * g₂)) x.val = mjGamma (mjU1 g₁) (mjGamma (mjU1 g₂) x.val)
      rw [mjU1_mul, mjGamma_comp]
      rfl
    poincareRep_one := by
      apply ContinuousLinearMap.ext; intro x; apply Subtype.ext
      change mjGamma (mjU1 1) x.val = x.val
      rw [mjU1_one, mjGamma_id]
      rfl
    poincareRep_unitary := fun g x y => mjGamma_inner (mjU1 g) x.val y.val
    vacuum_invariant := fun g => Subtype.ext (mjGamma_vac (mjU1 g))
    vacuum_unique := fun ψ hinv => by
      obtain ⟨c, hc⟩ := mjFock_vac_unique ψ.val fun g => congrArg Subtype.val (hinv g)
      exact ⟨c, Subtype.ext hc⟩
    energyMomentumOp := pOp
    momentum_selfAdjoint := hSA
    translations_generated := fun μ =>
      ⟨(mjKPVM.marginalPVMB μ).unitaryGroup, fun t => mjKPVM_expOp μ t, Subset.rfl, Subset.rfl⟩
    spectralMeasureH :=
      ⟨mjKPVM.marginalPVMB 0, BorelPVM.representsBW_of_eq_unbOperatorB _ _ _
        (BorelPVM.unitaryGroup_generator _)⟩
    jointSpectralMeasure :=
      ⟨mjKPVM, fun μ => BorelPVM.representsBW_of_eq_unbOperatorB _ _ _
        (BorelPVM.unitaryGroup_generator _)⟩
    spectralCondition := fun S hS hcone =>
      BorelPVMIsometricCompression.compress_proj_eq_zero mjFockPVM mjK.subtypeₗᵢ
        mjK_pvm_invariant S hS (mjFockPVM_support S hS hcone)
    isFermi := fun _ => true
    fieldMap := fun α f =>
      { toFun := fun x => ⟨mjKField α f x.val, trivial⟩
        map_add' := fun x y => Subtype.ext (map_add (mjKField α f) x.val y.val)
        map_smul' := fun c x => Subtype.ext (map_smul (mjKField α f) c x.val) }
    spinRep := mjSpinRep
    spinRep_grading := fun _ _ _ h => absurd rfl h
    poincareRep_domain := fun _ _ => trivial
    covariance := fun g α f x => by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      exact mjField_cov g α f x.val.val
    gradedLocality := fun α β f g hsep x => by
      apply Subtype.ext
      apply Subtype.ext
      change mjField α f (mjField β g x.val.val) =
        gradedLocalitySign true true • mjField β g (mjField α f x.val.val)
      simp only [gradedLocalitySign, Bool.and_self, ite_true]
      exact mjField_anticomm α β f g hsep x.val.val }

private def mjKFields :
    @GradedHermitianCyclicFields (Bool × Fin 2) _ _ ↥mjK _ _ mjK_complete mjKTheory :=
  have : CompleteSpace ↥mjK := mjK_complete
  { starIndex := mjStarIndex
    starIndex_involutive := fun ⟨b, i⟩ => by cases b <;> rfl
    starIndex_grading := fun _ => rfl
    hermitian := fun α f ψ χ => mjField_herm α f ψ.val.val χ.val.val
    tempered := fun α ψ χ => by
      let L : SchwartzSpace4 →ₗ[ℝ] ℂ :=
        { toFun := fun f => ⟪ψ.val.val, mjField α f χ.val.val⟫_ℂ
          map_add' := fun f g => by
            rw [mjField_add, mjCLM_add_apply, inner_add_right]
          map_smul' := fun r f => by
            rw [mjField_smul, mjCLM_smul_apply, inner_smul_right,
              RingHom.id_apply, Complex.real_smul] }
      have hcont : Continuous L := by
        refine continuous_iff_continuousAt.mpr fun f₀ => Metric.tendsto_nhds.mpr fun ε hε => ?_
        have hsub_c : Continuous fun f : SchwartzSpace4 => f - f₀ :=
          continuous_id.sub continuous_const
        have hsum_c : Continuous fun f : SchwartzSpace4 =>
            (‖mjU α.2 (f - f₀)‖ + ‖mjV α.2 (f - f₀)‖) * ‖ψ.val.val‖ * ‖χ.val.val‖ := by
          have hcU : Continuous fun f : SchwartzSpace4 => mjU α.2 (f - f₀) :=
            (mjU_continuous α.2).comp hsub_c
          have hcV : Continuous fun f : SchwartzSpace4 => mjV α.2 (f - f₀) :=
            (mjV_continuous α.2).comp hsub_c
          fun_prop
        have hval :
            (‖mjU α.2 (f₀ - f₀)‖ + ‖mjV α.2 (f₀ - f₀)‖) * ‖ψ.val.val‖ * ‖χ.val.val‖ = 0 := by
          have hu0 : mjU α.2 0 = 0 := by
            have h := mjU_smul α.2 0 0; simpa only [zero_smul, Complex.ofReal_zero] using h
          have hv0 : mjV α.2 0 = 0 := by
            have h := mjV_smul α.2 0 0; simpa only [zero_smul, Complex.ofReal_zero] using h
          rw [sub_self, hu0, hv0, norm_zero, add_zero, zero_mul, zero_mul]
        have hev := Metric.tendsto_nhds.mp (hsum_c.continuousAt (x := f₀)).tendsto ε hε
        filter_upwards [hev] with f hf
        rw [hval, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hf
        rw [dist_eq_norm, ← map_sub]
        have hb : ‖L (f - f₀)‖ ≤
            (‖mjU α.2 (f - f₀)‖ + ‖mjV α.2 (f - f₀)‖) * ‖ψ.val.val‖ * ‖χ.val.val‖ := by
          calc ‖⟪ψ.val.val, mjField α (f - f₀) χ.val.val⟫_ℂ‖
              ≤ ‖ψ.val.val‖ * ‖mjField α (f - f₀) χ.val.val‖ := norm_inner_le_norm _ _
            _ ≤ ‖ψ.val.val‖ * ((‖mjU α.2 (f - f₀)‖ + ‖mjV α.2 (f - f₀)‖) * ‖χ.val.val‖) :=
                mul_le_mul_of_nonneg_left (mjField_norm_le α (f - f₀) χ.val.val) (norm_nonneg _)
            _ = (‖mjU α.2 (f - f₀)‖ + ‖mjV α.2 (f - f₀)‖) * ‖ψ.val.val‖ * ‖χ.val.val‖ := by ring
        exact hb.trans_lt hf
      exact ⟨{ toLinearMap := L, cont := hcont }, fun _ => rfl⟩
    cyclic := by
      have hword : ∀ ops : List ((Bool × Fin 2) × SchwartzSpace4),
          ((mjKTheory.fieldWord ops : ↥mjK) : mjFock) = mjApplyOps ops mjVac := fun ops => by
        induction ops with
        | nil => rfl
        | cons p rest ih =>
          obtain ⟨α, f⟩ := p
          change mjField α f ((mjKTheory.fieldWord rest : ↥mjK) : mjFock) =
            mjField α f (mjApplyOps rest mjVac)
          rw [ih]
      intro x
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp x.property ε hε
      have hyK : y ∈ mjK := Submodule.le_topologicalClosure (s := mjVacDom) hy
      have hyV : (⟨y, hyK⟩ : ↥mjK) ∈ mjKTheory.vacuumDomain := by
        have hsub : ∀ z ∈ mjVacDom, ∀ hz : z ∈ mjK, (⟨z, hz⟩ : ↥mjK) ∈ mjKTheory.vacuumDomain := by
          intro z hz
          refine Submodule.span_induction ?_ (fun _ => Submodule.zero_mem _)
            (fun u v hu hv ihu ihv _ => by
              have huK := Submodule.le_topologicalClosure (s := mjVacDom) hu
              have hvK := Submodule.le_topologicalClosure (s := mjVacDom) hv
              exact Submodule.add_mem _ (ihu huK) (ihv hvK))
            (fun c u hu ihu _ => by
              have huK := Submodule.le_topologicalClosure (s := mjVacDom) hu
              exact Submodule.smul_mem _ c (ihu huK)) hz
          rintro _ ⟨ops, rfl⟩ hmem
          have heq : (⟨mjApplyOps ops mjVac, hmem⟩ : ↥mjK) = (mjKTheory.fieldWord ops : ↥mjK) :=
            Subtype.ext (hword ops).symm
          rw [heq]
          exact mjKTheory.fieldWord_mem_vacuumDomain ops
        exact hsub y hy hyK
      exact ⟨⟨y, hyK⟩, hyV, by simpa only [Subtype.dist_eq] using hdist⟩
    complexBoost := mjComplexBoost
    complexBoost_differentiable := fun α β => by
      have hsb : ∀ i j : Fin 2, Differentiable ℂ fun z : ℂ => PCTExamples.spinorBoost z i j := by
        intro i j
        fin_cases i <;> fin_cases j
        · change Differentiable ℂ fun z : ℂ => Complex.exp (z / 2); fun_prop
        · change Differentiable ℂ fun _ : ℂ => (0 : ℂ); fun_prop
        · change Differentiable ℂ fun _ : ℂ => (0 : ℂ); fun_prop
        · change Differentiable ℂ fun z : ℂ => Complex.exp (-(z / 2)); fun_prop
      rcases α with ⟨a, i⟩
      rcases β with ⟨b, j⟩
      cases a <;> cases b
      · simpa only [mjComplexBoost, Matrix.of_apply, ite_true] using hsb i j
      · simp only [mjComplexBoost, Matrix.of_apply, Bool.false_eq_true, ite_false]
        exact differentiable_const 0
      · simp only [mjComplexBoost, Matrix.of_apply, Bool.true_eq_false, ite_false]
        exact differentiable_const 0
      · simpa only [mjComplexBoost, Matrix.of_apply, ite_true] using hsb i j
    complexBoost_ofReal := fun t => by
      ext α β
      rcases α with ⟨a, i⟩
      rcases β with ⟨b, j⟩
      cases a <;> cases b
      · change PCTExamples.spinorBoost (t : ℂ) i j = mjSpinRep (zBoost t) (false, i) (false, j)
        exact congrFun (congrFun (PCTExamples.spinorBoost_transpose t) i) j
      · rfl
      · rfl
      · change PCTExamples.spinorBoost (t : ℂ) i j = mjSpinRep (zBoost t) (true, i) (true, j)
        exact congrFun (congrFun (PCTExamples.spinorBoost_conjTranspose t) i) j }

theorem exists_nontrivial_fermionic_gradedWightmanTheory :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (qft : GradedWightmanTheory (Bool × Fin 2) H) (_ : GradedHermitianCyclicFields qft),
      (∀ α, qft.isFermi α = true) ∧
      (∀ α β, qft.spinRep (-1) α β = if α = β then (-1 : ℂ) else 0) ∧
      qft.isNontrivial := by
  have : CompleteSpace ↥mjK := mjK_complete
  refine ⟨↥mjK, inferInstance, inferInstance, mjK_complete, mjKTheory, mjKFields,
    fun _ => rfl, ?_, ?_⟩
  · intro α β
    change mjSpinRep (-1) α β = if α = β then (-1 : ℂ) else 0
    rcases α with ⟨a, i⟩
    rcases β with ⟨b, j⟩
    cases a <;> cases b <;> fin_cases i <;> fin_cases j <;>
      simp [mjSpinRep, Matrix.transpose_apply, Matrix.conjTranspose_apply]
  · obtain ⟨f, hf⟩ := mjV_nonzero
    refine ⟨(false, 0), f, ?_⟩
    rintro ⟨c, hc⟩
    have h1 := congrArg (fun z : mjKTheory.commonDomain => ((z.val : ↥mjK) : mjFock) 1) hc
    have hvac1 : ((c • mjVac : mjFock) 1 : ↥(mjSector 1)) = 0 := by
      simp [mjVac]
    have hlhs : ((mjField (false, 0) f mjVac : mjFock) 1 : ↥(mjSector 1)) =
        mjPure 1 (fun _ => mjV 0 f) := by
      have ha : (mjAnnih (mjU 0 f) mjVac 1 : ↥(mjSector 1)) = 0 := by
        change mjAnnihSec 1 (mjU 0 f) (mjVac 2) = 0
        have hv2 : mjVac 2 = 0 := by simp [mjVac]
        rw [hv2, map_zero]
      have hc1 : (mjCreate (mjV 0 f) mjVac 1 : ↥(mjSector 1)) = mjPure 1 (fun _ => mjV 0 f) := by
        change mjCreateSec 0 (mjV 0 f) mjVac0 = mjPure 1 (fun _ => mjV 0 f)
        rw [mjVac0, mjCreateSec_pure]
        congr 1
        funext k; fin_cases k; rfl
      change mjAnnih (mjU 0 f) mjVac 1 + mjCreate (mjV 0 f) mjVac 1 = _
      rw [ha, zero_add, hc1]
    change mjField (false, 0) f mjVac 1 = (c • mjVac) 1 at h1
    rw [hlhs, hvac1] at h1
    have hnorm : ‖mjPure 1 (fun _ => mjV 0 f)‖ ^ 2 = ‖mjV 0 f‖ ^ 2 := by
      have hc2 : (‖mjPure 1 (fun _ => mjV 0 f)‖ : ℂ) ^ 2 = (‖mjV 0 f‖ : ℂ) ^ 2 := by
        rw [← mjInner_self_eq, inner_mjPure, Matrix.det_unique,
          Matrix.of_apply, mjInner_self_eq]
      exact_mod_cast hc2
    rw [h1, norm_zero, zero_pow two_ne_zero] at hnorm
    exact hf (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm.symm))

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

theorem freeMassiveReconstructed_isMasslessReconstruction :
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
  freeMassiveReconstructed_isMasslessReconstruction.nontrivial

theorem freeMassive_isMasslessReconstruction :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (qft : WightmanTheory Unit H),
      IsMasslessReconstruction OSSchwartz.scalarType
        (FreeSchwinger.hierarchy 1 one_pos).toFamily qft :=
  ⟨_, inferInstance, inferInstance, inferInstance,
    freeMassiveReconstructedTheory, freeMassiveReconstructed_isMasslessReconstruction⟩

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

private theorem massless_scalar_spinRep_one {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {q : WightmanTheory Unit K}
    (hq : IsMasslessReconstruction OSSchwartz.scalarType masslessHierarchy.toFamily q) :
    q.spinRep 1 () () = 1 := by
  obtain ⟨ρ, hρ, hsp⟩ := hq.spin
  rw [hsp 1 () ()]
  have h1 : sl2c_to_lorentz (1 : SL2C) = 1 := by
    apply Subtype.ext
    change sl2cToLorentzMatrix (1 : SL2C) = 1
    ext μ ν
    have hdiag := PCTScalarVectorControl.sl2cToLorentzMatrix_of_diagonal
      (A := (1 : SL2C)) (a := (1 : ℂ)) (d := (1 : ℂ)) (by
        ext i j; fin_cases i <;> fin_cases j <;> simp)
    rw [hdiag]; fin_cases μ <;> fin_cases ν <;> norm_num
  rw [h1, inv_one, RestrictedLorentzGroup.one_val]
  have hc1 : Spin.complexify (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1 := by
    ext μ ν; by_cases hμν : μ = ν <;> simp [Spin.complexify, Matrix.one_apply, hμν]
  rw [hc1, hρ.map_one]; simp

private theorem massless_poincareRep_fieldWord {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (q : WightmanTheory Unit K)
    (hq1 : q.spinRep 1 () () = 1) (a : MinkowskiSpace) (u : List (Unit × SchwartzSpace4)) :
    q.poincareRep (a, 1) (q.fieldWord u : K) =
      (q.fieldWord (u.map fun r => (r.1, poincareActTestFn (a, 1) r.2)) : K) := by
  let ga : PoincareCover := (a, 1)
  induction u with
  | nil => exact q.vacuum_invariant ga
  | cons r u ihu =>
    obtain ⟨β, g⟩ := r
    obtain rfl : β = () := Subsingleton.elim β ()
    rw [List.map_cons, WightmanTheory.fieldWord_cons, WightmanTheory.fieldWord_cons,
      q.covariance ga () g (q.fieldWord u), Finset.univ_unique, Finset.sum_singleton]
    change q.spinRep 1 () () • (q.fieldMap () (poincareActTestFn ga g)
        ⟨q.poincareRep ga (q.fieldWord u : K), _⟩ : K) = _
    rw [hq1, one_smul]
    exact congrArg (fun z : q.commonDomain =>
      (q.fieldMap () (poincareActTestFn ga g) z : K)) (Subtype.ext ihu)

private theorem massless_intertwine_translations {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [CompleteSpace H₂] {qft₁ : WightmanTheory Unit H₁}
    {qft₂ : WightmanTheory Unit H₂}
    (hR₁ : IsMasslessReconstruction OSSchwartz.scalarType masslessHierarchy.toFamily qft₁)
    (hR₂ : IsMasslessReconstruction OSSchwartz.scalarType masslessHierarchy.toFamily qft₂) :
    ∃ V : H₁ ≃ₗᵢ[ℂ] H₂, ∀ (a : MinkowskiSpace) (x : H₁),
      V (qft₁.poincareRep (a, 1) x) = qft₂.poincareRep (a, 1) (V x) := by
  obtain ⟨hF₁, hstar₁⟩ := hR₁.hermitian
  obtain ⟨hF₂, hstar₂⟩ := hR₂.hermitian
  have hW_eq : ∀ ops : List (Unit × SchwartzSpace4),
      smearedWightmanFunction qft₁ ops = smearedWightmanFunction qft₂ ops := fun ops => by
    rw [smeared_eq_ofFn qft₁ ops, smeared_eq_ofFn qft₂ ops]
    exact hR₁.expectation_unique hR₂ ops.length (fun i => (ops.get i).1) (fun i => (ops.get i).2)
  have hinner_word : ∀ ops₁ ops₂ : List (Unit × SchwartzSpace4),
      ⟪(qft₁.fieldWord ops₁ : H₁), (qft₁.fieldWord ops₂ : H₁)⟫_ℂ =
        ⟪(qft₂.fieldWord ops₁ : H₂), (qft₂.fieldWord ops₂ : H₂)⟫_ℂ := fun ops₁ ops₂ => by
    rw [inner_fieldWord_eq_smeared qft₁ hF₁ hstar₁, inner_fieldWord_eq_smeared qft₂ hF₂ hstar₂,
      hW_eq]
  let comb₁ : (List (Unit × SchwartzSpace4) →₀ ℂ) →ₗ[ℂ] H₁ :=
    Finsupp.linearCombination ℂ fun ops => (qft₁.fieldWord ops : H₁)
  let comb₂ : (List (Unit × SchwartzSpace4) →₀ ℂ) →ₗ[ℂ] H₂ :=
    Finsupp.linearCombination ℂ fun ops => (qft₂.fieldWord ops : H₂)
  have hdense₁ : Dense (LinearMap.range comb₁ : Set H₁) := by
    have hr : (LinearMap.range comb₁ : Set H₁) = (qft₁.vacuumDomain : Set H₁) := by
      change (LinearMap.range (Finsupp.linearCombination ℂ fun ops =>
        (qft₁.fieldWord ops : H₁)) : Set H₁) = _
      rw [Finsupp.range_linearCombination]; rfl
    rw [hr]; exact hF₁.cyclic
  have hdense₂ : Dense (LinearMap.range comb₂ : Set H₂) := by
    have hr : (LinearMap.range comb₂ : Set H₂) = (qft₂.vacuumDomain : Set H₂) := by
      change (LinearMap.range (Finsupp.linearCombination ℂ fun ops =>
        (qft₂.fieldWord ops : H₂)) : Set H₂) = _
      rw [Finsupp.range_linearCombination]; rfl
    rw [hr]; exact hF₂.cyclic
  have hnorm_eq : ∀ u, ‖comb₂ u‖ = ‖comb₁ u‖ := fun u => by
    have hi : ⟪comb₂ u, comb₂ u⟫_ℂ = ⟪comb₁ u, comb₁ u⟫_ℂ := by
      simp only [comb₁, comb₂, Finsupp.linearCombination_apply, Finsupp.sum, inner_sum, sum_inner,
        inner_smul_left, inner_smul_right]
      refine Finset.sum_congr rfl fun ops₁ _ => congrArg (u ops₁ * ·) ?_
      refine Finset.sum_congr rfl fun ops₂ _ => ?_
      rw [hinner_word ops₂ ops₁]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hi
    have hsq : ‖comb₂ u‖ ^ 2 = ‖comb₁ u‖ ^ 2 := by exact_mod_cast hi
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq
  let V₁ : H₁ →ₗᵢ[ℂ] H₂ := comb₂.extendOfIsometry (e := comb₁) hdense₁ hnorm_eq
  let V₂ : H₂ →ₗᵢ[ℂ] H₁ :=
    comb₁.extendOfIsometry (e := comb₂) hdense₂ fun u => (hnorm_eq u).symm
  have hV₁_word : ∀ ops, V₁ (qft₁.fieldWord ops : H₁) = (qft₂.fieldWord ops : H₂) := fun ops => by
    have h1 : comb₁ (Finsupp.single ops 1) = (qft₁.fieldWord ops : H₁) := by simp [comb₁]
    have h2 : comb₂ (Finsupp.single ops 1) = (qft₂.fieldWord ops : H₂) := by simp [comb₂]
    rw [← h1, ← h2]
    exact LinearMap.extendOfIsometry_eq comb₂ hdense₁ hnorm_eq (Finsupp.single ops 1)
  have hV₂_word : ∀ ops, V₂ (qft₂.fieldWord ops : H₂) = (qft₁.fieldWord ops : H₁) := fun ops => by
    have h1 : comb₂ (Finsupp.single ops 1) = (qft₂.fieldWord ops : H₂) := by simp [comb₂]
    have h2 : comb₁ (Finsupp.single ops 1) = (qft₁.fieldWord ops : H₁) := by simp [comb₁]
    rw [← h1, ← h2]
    exact LinearMap.extendOfIsometry_eq comb₁ hdense₂ (fun u => (hnorm_eq u).symm)
      (Finsupp.single ops 1)
  have hleft : Function.LeftInverse V₂ V₁ := fun x => by
    have hspan : ∀ v ∈ (qft₁.vacuumDomain : Set H₁), V₂ (V₁ v) = v := fun v hv => by
      have hv' : v ∈ Submodule.span ℂ (Set.range fun ops => (qft₁.fieldWord ops : H₁)) := hv
      clear hv
      induction hv' using Submodule.span_induction with
      | mem _ hx => obtain ⟨ops, rfl⟩ := hx; rw [hV₁_word, hV₂_word]
      | zero => simp
      | add u w _ _ ihu ihw => rw [map_add, map_add, ihu, ihw]
      | smul c u _ ihu => rw [map_smul, map_smul, ihu]
    exact congrFun (Continuous.ext_on hF₁.cyclic (V₂.continuous.comp V₁.continuous)
      continuous_id hspan) x
  have hright : Function.RightInverse V₂ V₁ := fun y => by
    have hspan : ∀ v ∈ (qft₂.vacuumDomain : Set H₂), V₁ (V₂ v) = v := fun v hv => by
      have hv' : v ∈ Submodule.span ℂ (Set.range fun ops => (qft₂.fieldWord ops : H₂)) := hv
      clear hv
      induction hv' using Submodule.span_induction with
      | mem _ hx => obtain ⟨ops, rfl⟩ := hx; rw [hV₂_word, hV₁_word]
      | zero => simp
      | add u w _ _ ihu ihw => rw [map_add, map_add, ihu, ihw]
      | smul c u _ ihu => rw [map_smul, map_smul, ihu]
    exact congrFun (Continuous.ext_on hF₂.cyclic (V₁.continuous.comp V₂.continuous)
      continuous_id hspan) y
  let V : H₁ ≃ₗᵢ[ℂ] H₂ :=
    { toLinearEquiv := LinearEquiv.ofLinearMap V₁.toLinearMap V₂.toLinearMap
        (LinearMap.ext hright) (LinearMap.ext hleft)
      norm_map' := V₁.norm_map }
  refine ⟨V, fun a x => ?_⟩
  have hspan : ∀ v ∈ (qft₁.vacuumDomain : Set H₁),
      V (qft₁.poincareRep (a, 1) v) = qft₂.poincareRep (a, 1) (V v) := fun v hv => by
    have hv' : v ∈ Submodule.span ℂ (Set.range fun ops => (qft₁.fieldWord ops : H₁)) := hv
    clear hv
    induction hv' using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨ops, rfl⟩ := hx
      change V₁ (qft₁.poincareRep (a, 1) (qft₁.fieldWord ops : H₁)) =
        qft₂.poincareRep (a, 1) (V₁ (qft₁.fieldWord ops : H₁))
      rw [massless_poincareRep_fieldWord qft₁ (massless_scalar_spinRep_one hR₁) a ops, hV₁_word,
        hV₁_word, massless_poincareRep_fieldWord qft₂ (massless_scalar_spinRep_one hR₂) a ops]
    | zero => simp
    | add u w _ _ ihu ihw => rw [map_add, map_add, map_add, map_add, ihu, ihw]
    | smul c u _ ihu => rw [map_smul, map_smul, map_smul, map_smul, ihu]
  exact congrFun (Continuous.ext_on hF₁.cyclic
    (V.continuous.comp (qft₁.poincareRep (a, 1)).continuous)
    ((qft₂.poincareRep (a, 1)).continuous.comp V.continuous) hspan) x

private theorem spectralMeasureH_eq_of_intertwine_translations {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (qft₁ : WightmanTheory Unit H₁) (qft₂ : WightmanTheory Unit H₂) (V : H₁ ≃ₗᵢ[ℂ] H₂)
    (hV : ∀ (a : MinkowskiSpace) (x : H₁),
      V (qft₁.poincareRep (a, 1) x) = qft₂.poincareRep (a, 1) (V x)) :
    pushBorelPVM V qft₁.spectralMeasureH.pvm = qft₂.spectralMeasureH.pvm := by
  obtain ⟨G, hG, hG1, hG2⟩ := qft₁.translations_generated 0
  obtain ⟨G₀, hG₀, hG₀1, hG₀2⟩ := qft₂.translations_generated 0
  have hgen_eq : qft₁.energyMomentumOp 0 = G.generator :=
    UnboundedOperator.ext (Subset.antisymm hG1 hG2)
  have hgen_eq₀ : qft₂.energyMomentumOp 0 = G₀.generator :=
    UnboundedOperator.ext (Subset.antisymm hG₀1 hG₀2)
  have hGU : ∀ (t : ℝ) (x : H₁), V ((G.U t).toClm x) = (G₀.U t).toClm (V x) := fun t x => by
    rw [hG t, hG₀ t]; exact hV (Pi.single 0 t) x
  have hG_dom : ∀ x : H₁, V x ∈ (qft₂.energyMomentumOp 0).domain ↔
      x ∈ (qft₁.energyMomentumOp 0).domain := fun x => by
    rw [hgen_eq, hgen_eq₀]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨V.symm y, ((V.symm.continuous.tendsto y).comp hy).congr fun t => ?_⟩
      change V.symm (((t : ℂ) * Complex.I)⁻¹ • ((G₀.U t).toClm (V x) - V x)) =
        ((t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm x - x)
      rw [← hGU t x, ← map_sub, ← map_smul, V.symm_apply_apply]
    · rintro ⟨y, hy⟩
      refine ⟨V y, ((V.continuous.tendsto y).comp hy).congr fun t => ?_⟩
      change V (((t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm x - x)) =
        ((t : ℂ) * Complex.I)⁻¹ • ((G₀.U t).toClm (V x) - V x)
      rw [map_smul, map_sub, hGU t x]
  have hG_toFun : ∀ (x : H₁) (hx : x ∈ (qft₁.energyMomentumOp 0).domain)
      (hVx : V x ∈ (qft₂.energyMomentumOp 0).domain),
      (qft₂.energyMomentumOp 0).toFun ⟨V x, hVx⟩ = V ((qft₁.energyMomentumOp 0).toFun ⟨x, hx⟩) := by
    intro x hx hVx
    have hx' : x ∈ G.generator.domain := hgen_eq ▸ hx
    have hVx' : V x ∈ G₀.generator.domain := hgen_eq₀ ▸ hVx
    rw [toFun_eq_of_eq hgen_eq hx hx', toFun_eq_of_eq hgen_eq₀ hVx hVx']
    have ht3 : Tendsto (fun t : ℝ => ((t : ℂ) * Complex.I)⁻¹ • ((G₀.U t).toClm (V x) - V x))
        (𝓝[≠] (0 : ℝ)) (𝓝 (V (G.generator.toFun ⟨x, hx'⟩))) := by
      refine ((V.continuous.tendsto _).comp hx'.choose_spec).congr fun t => ?_
      change V (((t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm x - x)) = _
      rw [map_smul, map_sub, hGU t x]
    exact tendsto_nhds_unique hVx'.choose_spec ht3
  have hrep_push : BoundedTransformLift.RepresentsBW (qft₂.energyMomentumOp 0)
      (qft₂.momentum_selfAdjoint 0) (pushBorelPVM V qft₁.spectralMeasureH.pvm) := by
    obtain ⟨⟨hdom, henergy⟩, htie⟩ := qft₁.spectralMeasureH.represents
    refine ⟨⟨fun y => ?_, fun y => ?_⟩, fun y z => ?_⟩
    · rw [scalarPVMMeasureB_pushBorelPVM]
      have h1 := hdom (V.symm y)
      simp only [SetLike.mem_coe] at h1 ⊢
      rw [← h1, ← hG_dom (V.symm y), V.apply_symm_apply]
    · have hy : V.symm (y : H₂) ∈ (qft₁.energyMomentumOp 0).domain :=
        (hG_dom (V.symm (y : H₂))).mp (by simpa only [V.apply_symm_apply] using y.property)
      rw [scalarPVMMeasureB_pushBorelPVM, henergy ⟨V.symm (y : H₂), hy⟩]
      have hact := hG_toFun (V.symm (y : H₂)) hy
        (by simpa only [V.apply_symm_apply] using y.property)
      have hyeq : (⟨V (V.symm (y : H₂)),
          by simpa only [V.apply_symm_apply] using y.property⟩ :
          (qft₂.energyMomentumOp 0).domain) = y := Subtype.ext (V.apply_symm_apply _)
      rw [hyeq] at hact
      rw [hact, V.norm_map]
    · have hy : V.symm (y : H₂) ∈ (qft₁.energyMomentumOp 0).domain :=
        (hG_dom (V.symm (y : H₂))).mp (by simpa only [V.apply_symm_apply] using y.property)
      have hz : V.symm (z : H₂) ∈ (qft₁.energyMomentumOp 0).domain :=
        (hG_dom (V.symm (z : H₂))).mp (by simpa only [V.apply_symm_apply] using z.property)
      have hoff : BorelPVM.offDiagIntegralB (pushBorelPVM V qft₁.spectralMeasureH.pvm)
          (fun r : ℝ => (r : ℂ)) (y : H₂) (z : H₂) =
          BorelPVM.offDiagIntegralB qft₁.spectralMeasureH.pvm (fun r : ℝ => (r : ℂ))
            (V.symm (y : H₂)) (V.symm (z : H₂)) := by
        simp only [BorelPVM.offDiagIntegralB, scalarPVMMeasureB_pushBorelPVM, map_add, map_sub,
          map_smul]
      rw [hoff, ← htie ⟨V.symm (y : H₂), hy⟩ ⟨V.symm (z : H₂), hz⟩]
      have hact := hG_toFun (V.symm (y : H₂)) hy
        (by simpa only [V.apply_symm_apply] using y.property)
      have hyeq : (⟨V (V.symm (y : H₂)),
          by simpa only [V.apply_symm_apply] using y.property⟩ :
          (qft₂.energyMomentumOp 0).domain) = y := Subtype.ext (V.apply_symm_apply _)
      rw [hyeq] at hact
      rw [hact]
      simpa only [V.apply_symm_apply] using
        V.inner_map_map ((qft₁.energyMomentumOp 0).toFun ⟨V.symm (y : H₂), hy⟩) (V.symm (z : H₂))
  have hnt : Nontrivial H₂ := ⟨⟨qft₂.vacuum, 0, fun h0 => by
    have hn := qft₂.vacuum_norm
    rw [h0, norm_zero] at hn
    norm_num at hn⟩⟩
  exact congrArg SpectralMeasureB.pvm (spectralMeasureB_subsingleton
    ⟨pushBorelPVM V qft₁.spectralMeasureH.pvm, hrep_push⟩ qft₂.spectralMeasureH)

private theorem massless_zero_energy_null
    (hA : OSSchwartz.FamilyOSAxioms OSSchwartz.scalarType masslessHierarchy.toFamily)
    (F : Bridge.TubeFamily OSSchwartz.scalarType
      (Bridge.cS OSSchwartz.scalarType masslessHierarchy.toFamily))
    (hS : (F.data (Bridge.complexFamily_of hA)).Spectral)
    (J : CommutingGroups.Joint (F.data (Bridge.complexFamily_of hA)).group)
    (hJ : ∀ (S : Set (Fin 4 → ℝ)) (hSm : MeasurableSet S), S ⊆ forwardLightConeᶜ →
      J.pvm.proj S hSm = OrthogonalProjection.zero)
    (χ : (F.data (Bridge.complexFamily_of hA)).Space)
    (hχ_base : ⟪Gap.Vectors.base (F.data (Bridge.complexFamily_of hA)), χ⟫_ℂ = 0) :
    J.pvm.scalarMeasure χ {p : Fin 4 → ℝ | p 0 = 0} = 0 := by
  let D := F.data (Bridge.complexFamily_of hA)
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
        have hsp := Gap.mem_closedCone.mp hfc
        rw [h0] at hsp
        have hsq := Gap.sp_sq p
        rw [le_antisymm hsp (Gap.sp_nonneg p)] at hsq
        have hs1 := sq_nonneg (p 1)
        have hs2 := sq_nonneg (p 2)
        have hs3 := sq_nonneg (p 3)
        funext μ
        fin_cases μ
        · exact h0
        · change p 1 = 0; exact pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith)
        · change p 2 = 0; exact pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith)
        · change p 3 = 0; exact pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith)
      · exact Or.inl h0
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
        subst hp0; simp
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
      rw [hnorm_tr, hre] at h1; linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hsub_norm))
  obtain ⟨c, hc⟩ := uniqueVacuum_of_spatialCluster hA F w hw_inv
  obtain ⟨c₀, hc₀⟩ := Gap.Vectors.base_eq (D := D)
  have hbn : ‖Gap.Vectors.base D‖ = 1 :=
    Gap.Vectors.norm_base hS (F.data_continuation (Bridge.complexFamily_of hA))
  have hc₀_ne : c₀ ≠ 0 := fun h0 => by
    rw [hc₀, h0, zero_smul, norm_zero] at hbn; exact zero_ne_one hbn
  have hw_base : w = (c * c₀⁻¹) • Gap.Vectors.base D := by
    rw [hc, hc₀, smul_smul, inv_mul_cancel_right₀ hc₀_ne]
  have hP₀_base : P₀.toClm (Gap.Vectors.base D) = Gap.Vectors.base D :=
    Gap.proj_eq_self_of_null J.pvm hm0
      (Gap.energy_null_of_invariant hJ fun _ => Gap.Vectors.base_invariant hS _)
  have hw_zero : w = 0 := by
    have hinner0 : ⟪Gap.Vectors.base D, w⟫_ℂ = 0 := by
      rw [show w = P₀.toClm χ from rfl, ← P₀.self_adjoint, hP₀_base, hχ_base]
    rw [hw_base, inner_smul_right, inner_self_eq_norm_sq_to_K, hbn] at hinner0
    have hcc : c * c₀⁻¹ = 0 := by simpa using hinner0
    rw [hw_base, hcc, zero_smul]
  rw [BorelPVM4.scalarMeasure_apply J.pvm χ _ hm0]
  change ENNReal.ofReal (‖w‖ ^ 2) = 0
  rw [hw_zero, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]

private theorem massless_bump_damp_eq
    (hA : OSSchwartz.FamilyOSAxioms OSSchwartz.scalarType masslessHierarchy.toFamily)
    (F : Bridge.TubeFamily OSSchwartz.scalarType
      (Bridge.cS OSSchwartz.scalarType masslessHierarchy.toFamily))
    (hS : (F.data (Bridge.complexFamily_of hA)).Spectral)
    (J : CommutingGroups.Joint (F.data (Bridge.complexFamily_of hA)).group)
    (hJ : ∀ (S : Set (Fin 4 → ℝ)) (hSm : MeasurableSet S), S ⊆ forwardLightConeᶜ →
      J.pvm.proj S hSm = OrthogonalProjection.zero)
    (hc_g : HasCompactSupport (Bridge.lift FreeSchwinger.bumpTest))
    (hg_s : tsupport (Bridge.lift FreeSchwinger.bumpTest) ⊆ Gap.timeOrdered 1)
    {t : ℝ} (ht0 : 0 < t) {h : OSSchwartz.Test (1 + 1)}
    (hh : OSSchwartz.IsReflectedProduct FreeSchwinger.bumpTest
      (OSSchwartz.blockTranslate (OSSchwartz.timeSpacetime t) FreeSchwinger.bumpTest) h) :
    ⟪Gap.Vectors.smeared (F.data (Bridge.complexFamily_of hA)) (fun _ : Fin 1 => ())
        (Bridge.lift FreeSchwinger.bumpTest),
      Gap.damp J.pvm ht0.le (Gap.Vectors.smeared (F.data (Bridge.complexFamily_of hA))
        (fun _ : Fin 1 => ()) (Bridge.lift FreeSchwinger.bumpTest))⟫_ℂ =
      (masslessHierarchy (1 + 1) h : ℂ) := by
  let hC := Bridge.complexFamily_of hA
  let g : GNS.NTest 1 := Bridge.lift FreeSchwinger.bumpTest
  let β : Fin 1 → Unit := fun _ => ()
  rw [Gap.Vectors.inner_damp_smeared hS (F.data_continuation hC) hJ β hc_g hg_s ht0]
  obtain ⟨hl_c, hl_s⟩ := Bridge.TubeFamily.support_later ht0.le hc_g hg_s
  have hpair := F.pair_integral hC β β hc_g hl_c hg_s hl_s
  have hint_eq : (∫ x : Fin 1 → Gap.Pt, ∫ y : Fin 1 → Gap.Pt, conj (g x) * g y *
        F.kernel (1 + 1) (Fin.append (GNS.revWord β) β)
          (Fin.append (Gap.euclid (Gap.reflectRev x)) (Gap.euclid (Gap.delay t y)))) =
      Bridge.cS OSSchwartz.scalarType masslessHierarchy.toFamily (1 + 1) (Fin.append β β)
        (Bridge.ZeroDiagonalSchwartz.ofClassical
          (SchwartzNPoint.osConjTensorProduct (d := 3) g (Bridge.TubeFamily.later t g))) := by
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
      (SchwartzNPoint.osConjTensorProduct (d := 3) g (Bridge.TubeFamily.later t g))) fun x => by
    rw [Bridge.ZeroDiagonalSchwartz.coe_ofClassical_of_vanishes _ hvv, hh x,
      OSSchwartz.blockTranslate_apply]
    change SchwartzNPoint.osConj (d := 3) g (splitFirst 1 1 (Bridge.toPoints x)) *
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
    rw [hlast, Bridge.lift_toPoints, Bridge.lift_toPoints, Complex.conj_ofReal, Complex.ofReal_mul]
  have hw : ∏ i : Fin (1 + 1), OSSchwartz.scalarType.wick (Fin.append β β i) = 1 :=
    Finset.prod_eq_one fun _ _ => ite_eq_left rfl
  rw [hw, one_mul] at e2
  exact e2.symm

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
  have hR₀ : IsMasslessReconstruction OSSchwartz.scalarType masslessHierarchy.toFamily qft₀ :=
    { hermitian := GNS.WightmanData.exists_hermitianCyclicFields hS hU (F.data_entireBoost hC)
      nontrivial := Bridge.isNontrivial_of hA F hU
        (OSSchwartz.connectedTwoPointAt_toFamily masslessHierarchy_osAxioms
          masslessHierarchy_meets_reconstruction_hypotheses.2.1)
      spin := ⟨Spin.lorentzRep OSSchwartz.scalarType,
        Bridge.isLorentzForm OSSchwartz.scalarType, fun _ _ _ => rfl⟩
      continuous_rep := D.continuous_rep_joint (Bridge.continuous_spin OSSchwartz.scalarType)
      vacuum_unique := fun ψ hψ => uniqueVacuum_of_spatialCluster hA F ψ hψ
      continuation := fun n α => ⟨F.kernel n α, Bridge.isFamilyContinuation hA F hU n α,
        fun K hK hKC => F.growth n α K hK fun y hy => Bridge.orderedCone_of_tube (hKC y hy)⟩ }
  obtain ⟨V, hV_trans⟩ := massless_intertwine_translations hR hR₀
  have hpvm_eq := spectralMeasureH_eq_of_intertwine_translations qft qft₀ V hV_trans
  have hgap₀ : qft₀.spectralMeasureH.pvm.proj (Ioo 0 Δ) measurableSet_Ioo =
      OrthogonalProjection.zero := by
    rw [← hpvm_eq]
    change pushProj V (qft.spectralMeasureH.pvm.proj (Ioo 0 Δ) measurableSet_Ioo) =
      OrthogonalProjection.zero
    rw [hgap.2.1 (Ioo 0 Δ) measurableSet_Ioo Subset.rfl]
    apply OrthogonalProjection.ext; ext x; simp [pushProj, OrthogonalProjection.zero]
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
      · change g y * _ = g y * _; simp only [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    rw [h1]
    have hv := Bridge.TubeFamily.ordered_vanishes hg_s
    have e1 := Bridge.family_eq_wordWick_mul_cS OSSchwartz.scalarType masslessHierarchy.toFamily β
      FreeSchwinger.bumpTest (Bridge.ZeroDiagonalSchwartz.ofClassical (d := 3) g) fun x => by
        rw [Bridge.ZeroDiagonalSchwartz.coe_ofClassical_of_vanishes _ hv]
        exact Bridge.lift_toPoints FreeSchwinger.bumpTest x
    have hw : ∏ _i : Fin 1, OSSchwartz.scalarType.wick () = 1 :=
      Finset.prod_eq_one fun _ _ => ite_eq_left rfl
    rw [hw, one_mul] at e1; rw [← e1]
    change (masslessHierarchy 1 FreeSchwinger.bumpTest : ℂ) = 0
    rw [masslessHierarchy_one, Complex.ofReal_zero]
  have hμ_low : J.pvm.scalarMeasure χ {p : Fin 4 → ℝ | p 0 < Δ} = 0 := by
    have hμ_gap : J.pvm.scalarMeasure χ {p : Fin 4 → ℝ | p 0 ∈ Ioo 0 Δ} = 0 := by
      have hm : MeasurableSet ((fun p : Fin 4 → ℝ => p 0) ⁻¹' Ioo 0 Δ) :=
        measurable_pi_apply 0 measurableSet_Ioo
      change J.pvm.scalarMeasure χ ((fun p : Fin 4 → ℝ => p 0) ⁻¹' Ioo 0 Δ) = 0
      rw [BorelPVM4.scalarMeasure_apply J.pvm χ _ hm]
      have hp : J.pvm.proj ((fun p : Fin 4 → ℝ => p 0) ⁻¹' Ioo 0 Δ) hm =
          OrthogonalProjection.zero := hgap₀
      rw [hp]; simp [OrthogonalProjection.zero]
    have hsub : {p : Fin 4 → ℝ | p 0 < Δ} ⊆
        {p : Fin 4 → ℝ | p 0 < 0} ∪ ({p : Fin 4 → ℝ | p 0 = 0} ∪
          {p : Fin 4 → ℝ | p 0 ∈ Ioo 0 Δ}) := fun p hp => by
      rcases lt_trichotomy (p 0) 0 with hlt | heq | hgt
      · exact Or.inl hlt
      · exact Or.inr (Or.inl heq)
      · exact Or.inr (Or.inr ⟨hgt, hp⟩)
    exact measure_mono_null hsub (measure_union_null (Gap.Vectors.measure_neg_energy hJ χ)
      (measure_union_null (massless_zero_energy_null hA F hS J hJ χ hχ_base) hμ_gap))
  have hupper : ∀ (t : ℝ) (ht : 0 < t),
      (⟪χ, Gap.damp J.pvm ht.le χ⟫_ℂ).re ≤ Real.exp (-(Δ * t)) * ‖χ‖ ^ 2 := fun t ht => by
    rw [Gap.inner_damp_self J.pvm ht.le χ, Complex.ofReal_re]
    have hfin : IsFiniteMeasure (J.pvm.scalarMeasure χ) := ⟨by
      rw [BorelPVM4.scalarMeasure_apply J.pvm χ Set.univ MeasurableSet.univ, J.pvm.proj_univ]
      exact ENNReal.ofReal_lt_top⟩
    have hae : ∀ᵐ p ∂(J.pvm.scalarMeasure χ),
        Real.exp (-(t * max (p 0) 0)) ≤ Real.exp (-(Δ * t)) := by
      filter_upwards [compl_mem_ae_iff.mpr hμ_low] with p hp
      have hpΔ : Δ ≤ p 0 := not_lt.mp hp
      exact Real.exp_le_exp.mpr (by nlinarith [hpΔ, le_max_left (p 0) 0])
    have hint : Integrable (fun p : Fin 4 → ℝ => Real.exp (-(t * max (p 0) 0)))
        (J.pvm.scalarMeasure χ) :=
      Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
        (Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_one_iff.mpr (by nlinarith [le_max_right (p 0) 0]))
    refine (integral_mono_ae hint (integrable_const _) hae).trans ?_
    rw [integral_const, smul_eq_mul, measureReal_def,
      BorelPVM4.scalarMeasure_apply J.pvm χ Set.univ MeasurableSet.univ, J.pvm.proj_univ]
    simp only [OrthogonalProjection.id, ContinuousLinearMap.id_apply,
      ENNReal.toReal_ofReal (sq_nonneg ‖χ‖)]
    exact le_of_eq (mul_comm _ _)
  have hIpos := bumpTest_integral_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos : 0 < (64 * Real.pi ^ 2)⁻¹ * (∫ x, FreeSchwinger.bumpTest x) ^ 2 := by positivity
  have hlim : Tendsto (fun t : ℝ => ‖χ‖ ^ 2 * (t ^ 2 * Real.exp (-(Δ * t)))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ => (Δ * t) ^ 2 * Real.exp (-(Δ * t))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp (tendsto_id.const_mul_atTop hΔ)
    have h3 : (fun t : ℝ => ‖χ‖ ^ 2 * (t ^ 2 * Real.exp (-(Δ * t)))) =
        fun t => (‖χ‖ ^ 2 / Δ ^ 2) * ((Δ * t) ^ 2 * Real.exp (-(Δ * t))) := funext fun t => by
      have hΔne : Δ ≠ 0 := hΔ.ne'; field_simp
    rw [h3]; simpa only [mul_zero] using h2.const_mul (‖χ‖ ^ 2 / Δ ^ 2)
  have hle : ∀ᶠ t : ℝ in atTop,
      (64 * Real.pi ^ 2)⁻¹ * (∫ x, FreeSchwinger.bumpTest x) ^ 2 ≤
        ‖χ‖ ^ 2 * (t ^ 2 * Real.exp (-(Δ * t))) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    obtain ⟨h, hh⟩ := OSSchwartz.exists_reflectedProduct FreeSchwinger.bumpTest
      (OSSchwartz.blockTranslate (OSSchwartz.timeSpacetime t) FreeSchwinger.bumpTest)
    have hlow : (64 * Real.pi ^ 2 * t ^ 2)⁻¹ * (∫ x, FreeSchwinger.bumpTest x) ^ 2 ≤
        (⟪χ, Gap.damp J.pvm (by linarith : 0 ≤ t) χ⟫_ℂ).re := by
      rw [massless_bump_damp_eq hA F hS J hJ hc_g hg_s (by linarith : 0 < t) hh, Complex.ofReal_re]
      exact masslessHierarchy_bump_lower_bound ht hh
    have hbound := hlow.trans (hupper t (by linarith))
    have ht2 : 0 < t ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbound ht2.le
    have hlhs : t ^ 2 * ((64 * Real.pi ^ 2 * t ^ 2)⁻¹ *
        (∫ x, FreeSchwinger.bumpTest x) ^ 2) =
        (64 * Real.pi ^ 2)⁻¹ * (∫ x, FreeSchwinger.bumpTest x) ^ 2 := by
      have htne : t ≠ 0 := by linarith
      have hpine : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
    rw [hlhs] at hmul; linarith
  linarith [ge_of_tendsto hlim hle]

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
assert_pure_kernel GradedWightmanTheory.vacuumVector
assert_pure_kernel GradedWightmanTheory.applyFieldOps
assert_pure_kernel GradedWightmanTheory.fieldWord
assert_pure_kernel GradedWightmanTheory.vacuumDomain
assert_pure_kernel GradedWightmanTheory.isNontrivial
assert_pure_kernel GradedWightmanTheory.fieldWord_nil
assert_pure_kernel GradedWightmanTheory.fieldWord_cons
assert_pure_kernel GradedWightmanTheory.fieldWord_mem_vacuumDomain
assert_pure_kernel GradedWightmanTheory.vacuumDomain_le_commonDomain
assert_pure_kernel GradedWightmanTheory.smearedWightmanFunction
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
assert_pure_kernel AntiunitaryOperator.map_zero
assert_pure_kernel AntiunitaryOperator.map_add
assert_pure_kernel AntiunitaryOperator.map_smul
assert_pure_kernel AntiunitaryOperator.preserves_norm
assert_pure_kernel AntiunitaryOperator.continuous
assert_pure_kernel toAntiunitary
assert_pure_kernel IsGradedPCTOperator.toFun_eq
assert_pure_kernel GradedWightmanForwardTubeProperty
assert_pure_kernel graded_wightman_forward_tube_analyticity
assert_pure_kernel graded_spin_statistics
assert_pure_kernel graded_pct_theorem
assert_pure_kernel exists_nontrivial_fermionic_gradedWightmanTheory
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
assert_pure_kernel HasMasslessReconstructedFamily
assert_pure_kernel HasMasslessReconstructedTheory
assert_pure_kernel IsMasslessReconstruction.hasMasslessReconstructedFamily
assert_pure_kernel HasMasslessReconstructedFamily.toTheory
assert_pure_kernel IsMasslessReconstruction.expectation_unique
assert_pure_kernel uniqueVacuum_of_spatialCluster
assert_pure_kernel massless_family_reconstruction
assert_pure_kernel massless_oneField_reconstruction
assert_pure_kernel freeMassiveTubeFamily
assert_pure_kernel freeMassiveReconstructedTheory
assert_pure_kernel freeMassiveReconstructed_isMasslessReconstruction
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
assert_pure_kernel masslessHierarchy_comp
assert_pure_kernel masslessHierarchy_normalized
assert_pure_kernel masslessHierarchy_growth
assert_pure_kernel masslessHierarchy_translate
assert_pure_kernel masslessHierarchy_rotate
assert_pure_kernel masslessHierarchy_reflect
assert_pure_kernel masslessHierarchy_permute
assert_pure_kernel masslessHierarchy_meets_reconstruction_hypotheses
assert_pure_kernel masslessHierarchy_reconstructed_no_massGap
assert_pure_kernel evenMixtureHierarchy
assert_pure_kernel evenMixtureHierarchy_apply_even
assert_pure_kernel evenMixtureHierarchy_apply_odd
assert_pure_kernel evenMixture_reflection_positive
assert_pure_kernel evenMixture_fails_cluster

assert_statement_coupled graded_wightman_forward_tube_analyticity
  [GradedWightmanTheory, GradedHermitianCyclicFields, GradedWightmanForwardTubeProperty]
assert_statement_coupled graded_spin_statistics
  [GradedWightmanTheory, GradedHermitianCyclicFields, fermiParitySign]
assert_statement_coupled graded_pct_theorem
  [GradedWightmanTheory, GradedHermitianCyclicFields, AntiunitaryOperator, IsGradedPCTOperator]
assert_statement_coupled exists_nontrivial_fermionic_gradedWightmanTheory
  [GradedWightmanTheory, GradedHermitianCyclicFields]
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
assert_statement_coupled uniqueVacuum_of_spatialCluster
  [OSSchwartz.FamilyOSAxioms, Bridge.TubeFamily, GNS.shift]
assert_statement_coupled massless_family_reconstruction
  [OSSchwartz.TensorType, OSSchwartz.Family, OSSchwartz.FamilyOSAxioms,
   OSSchwartz.ConnectedTwoPointAt, WightmanTheory, IsMasslessReconstruction]
assert_statement_coupled massless_oneField_reconstruction
  [OSSchwartz.Hierarchy, OSSchwartz.OSAxioms, OSSchwartz.HasConnectedTwoPoint,
   HasMasslessReconstructedTheory]
assert_statement_coupled freeMassiveReconstructed_isMasslessReconstruction
  [OSSchwartz.scalarType, FreeSchwinger.hierarchy, IsMasslessReconstruction]
assert_statement_coupled freeMassive_isMasslessReconstruction
  [OSSchwartz.scalarType, FreeSchwinger.hierarchy, WightmanTheory]
assert_statement_coupled masslessGreen_eq_green_zero [MassiveGreen.green]
assert_statement_coupled masslessHierarchy_growth [OSSchwartz.schwartzSize]
assert_statement_coupled masslessHierarchy_meets_reconstruction_hypotheses
  [OSSchwartz.OSAxioms, OSSchwartz.HasConnectedTwoPoint,
   OSSchwartz.HasExponentialClustering, masslessHierarchy]
assert_statement_coupled masslessHierarchy_reconstructed_no_massGap
  [IsMasslessReconstruction, OSSchwartz.scalarType, masslessHierarchy,
   WightmanTheory.hasMassGap]
assert_statement_coupled evenMixture_fails_cluster
  [OSSchwartz.OSAxioms, OSSchwartz.HasConnectedTwoPoint]

end PhysProof.FermionPCTAndMasslessOS
