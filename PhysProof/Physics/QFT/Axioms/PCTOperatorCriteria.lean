import PhysProof.Physics.QFT.Axioms.CPTTheorem
import PhysProof.Util.AssertPureKernel

/-! PCT Operator Criteria — A PCT operator is unique, can be checked on the common domain, and transfers to theories that keep the Hilbert space and change only the fields. -/

noncomputable section

namespace PhysProof

variable {FI FJ : Type*} [Fintype FI] [DecidableEq FI] [Fintype FJ] [DecidableEq FJ]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem IsPCTOperator.of_commonDomain {qft : WightmanTheory FI H}
    (hF : HermitianCyclicFields qft) (Θ : CPTOperator H)
    (hvac : Θ.toFun qft.vacuum = qft.vacuum)
    (hrep : ∀ (g : PoincareCover) (v : H), Θ.toFun (qft.poincareRep g v) =
      qft.poincareRep ((-g.1 : MinkowskiSpace), g.2) (Θ.toFun v))
    (hdom : ∀ v, v ∈ qft.commonDomain → Θ.toFun v ∈ qft.commonDomain)
    (hfield : ∀ (α : FI) (f : SchwartzSpace4) (x : qft.commonDomain),
      Θ.toFun (qft.fieldMap α f x : H) =
        ∑ β, hF.pctMatrix (hF.starIndex α) β •
          (qft.fieldMap β (totalReflect f) ⟨Θ.toFun (x : H), hdom x x.2⟩ : H)) :
    IsPCTOperator hF Θ := by
  have hword : ∀ ops, Θ.toFun (qft.fieldWord ops : H) ∈ qft.vacuumDomain := by
    intro ops
    induction ops with
    | nil =>
      have h : Θ.toFun (qft.fieldWord [] : H) = qft.vacuum := hvac
      rw [h]
      exact qft.vacuum_mem_vacuumDomain
    | cons p ops ih =>
      obtain ⟨α, f⟩ := p
      rw [qft.fieldWord_cons, hfield α f (qft.fieldWord ops)]
      exact Submodule.sum_mem _ fun β _ =>
        Submodule.smul_mem _ _ (qft.fieldMap_mem_vacuumDomain β _ _ ih)
  have hstable : ∀ v, v ∈ qft.vacuumDomain → Θ.toFun v ∈ qft.vacuumDomain := by
    intro v hv
    have hv' : v ∈ Submodule.span ℂ (Set.range fun ops => (qft.fieldWord ops : H)) := hv
    induction hv' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ops, rfl⟩ := hx
      exact hword ops
    | zero =>
      have h : Θ.toFun 0 = 0 := Θ.toAntiunitaryInvolution.map_zero
      rw [h]
      exact Submodule.zero_mem _
    | add x y hx hy ihx ihy =>
      have h : Θ.toFun (x + y) = Θ.toFun x + Θ.toFun y :=
        Θ.toAntiunitaryInvolution.map_add x y
      rw [h]
      exact Submodule.add_mem _ (ihx hx) (ihy hy)
    | smul c x hx ihx =>
      have h : Θ.toFun (c • x) = starRingEnd ℂ c • Θ.toFun x :=
        Θ.toAntiunitaryInvolution.map_smulc c x
      rw [h]
      exact Submodule.smul_mem _ _ (ihx hx)
  exact ⟨hvac, hrep, hstable,
    fun α f v hv => hfield α f ⟨v, qft.vacuumDomain_le_commonDomain hv⟩⟩

theorem IsPCTOperator.toFun_eq {qft : WightmanTheory FI H} {hF : HermitianCyclicFields qft}
    {Θ Ψ : CPTOperator H} (hΘ : IsPCTOperator hF Θ) (hΨ : IsPCTOperator hF Ψ) :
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
      exact Finset.sum_congr rfl fun β _ =>
        congrArg (fun x : qft.commonDomain => hF.pctMatrix (hF.starIndex α) β •
          (qft.fieldMap β (totalReflect f) x : H)) hx
  have hspan : ∀ v ∈ (qft.vacuumDomain : Set H), Θ.toFun v = Ψ.toFun v := by
    intro v hv
    have hv' : v ∈ Submodule.span ℂ (Set.range fun ops => (qft.fieldWord ops : H)) := hv
    clear hv
    induction hv' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ops, rfl⟩ := hx
      exact hword ops
    | zero =>
      exact Θ.toAntiunitaryInvolution.map_zero.trans Ψ.toAntiunitaryInvolution.map_zero.symm
    | add x y _ _ ihx ihy =>
      exact (Θ.toAntiunitaryInvolution.map_add x y).trans
        ((congrArg₂ (· + ·) ihx ihy).trans (Ψ.toAntiunitaryInvolution.map_add x y).symm)
    | smul c x _ ihx =>
      exact (Θ.toAntiunitaryInvolution.map_smulc c x).trans
        ((congrArg (starRingEnd ℂ c • ·) ihx).trans
          (Ψ.toAntiunitaryInvolution.map_smulc c x).symm)
  exact Continuous.ext_on hF.cyclic Θ.toAntiunitaryInvolution.continuous
    Ψ.toAntiunitaryInvolution.continuous hspan

def WightmanTheory.replaceFields (qft : WightmanTheory FI H)
    (φ : FJ → SchwartzSpace4 → (qft.commonDomain →ₗ[ℂ] qft.commonDomain))
    (S : SL2C → FJ → FJ → ℂ)
    (hcov : ∀ (g : PoincareCover) (α : FJ) (f : SchwartzSpace4) (x : qft.commonDomain),
      qft.poincareRep g (φ α f x : H) = ∑ β, S g.2 α β •
        (φ β (poincareActTestFn g f)
          ⟨qft.poincareRep g (x : H), qft.poincareRep_domain g x⟩ : H))
    (hloc : ∀ (α β : FJ) (f g : SchwartzSpace4),
      (∀ x y : EuclideanSpace ℝ (Fin 4), f.toFun x ≠ 0 → g.toFun y ≠ 0 →
        lorentzInner (WithLp.equiv 2 (Fin 4 → ℝ) x - WithLp.equiv 2 (Fin 4 → ℝ) y)
          (WithLp.equiv 2 (Fin 4 → ℝ) x - WithLp.equiv 2 (Fin 4 → ℝ) y) > 0) →
      ∀ x : qft.commonDomain, φ α f (φ β g x) = φ β g (φ α f x)) :
    WightmanTheory FJ H where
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
  fieldMap := φ
  spinRep := S
  poincareRep_domain := qft.poincareRep_domain
  covariance := hcov
  locality := hloc

assert_pure_kernel IsPCTOperator.of_commonDomain
assert_pure_kernel IsPCTOperator.toFun_eq
assert_pure_kernel WightmanTheory.replaceFields

end PhysProof
