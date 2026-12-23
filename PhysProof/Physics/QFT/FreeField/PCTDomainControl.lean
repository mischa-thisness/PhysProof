import PhysProof.Physics.QFT.FreeField.FockIsometricIntertwiner
import PhysProof.Physics.QFT.FreeField.PCTStatementControls

/-! PCT Domain Control — On an invariant domain of logarithmic one-particle waves the free scalar field obeys the repaired PCT law, yet no PCT operator preserves that domain. -/

noncomputable section

namespace PhysProof.PCTDomainControl
open BoseFockSpace FockAntiunitary FockIsometricIntertwiner FreeScalarCPTDomainRefuted
open PCTStatementControls (matrixElement freeScalar_cyclic freeScalar_isPCTOperator)

variable (m : ℝ) (hm : 0 < m)

theorem massShellRestriction_mem_logPhaseWaves (f : SchwartzSpace4) :
    massShellRestriction m hm f ∈ logPhaseWaves m hm :=
  mem_logPhaseWaves_of_continuous m hm (massShellRestrictionFn_continuous m hm f)
    (massShellRestrictionFn_memLp m hm f).coeFn_toLp

theorem oneParticlePart_pureFock_of_ne {n : ℕ} (hn : n ≠ 1) (v : Fin n → OneParticleSpace m hm) :
    oneParticlePart m hm (pureFock (OneParticleSpace m hm) n v) = 0 := by
  refine ext_inner_left ℂ fun f => ?_
  have h1 : inner ℂ f (oneParticlePart m hm (pureFock (OneParticleSpace m hm) n v)) =
      inner ℂ (oneParticleEmbedding (OneParticleSpace m hm) f)
        (pureFock (OneParticleSpace m hm) n v) :=
    ContinuousLinearMap.adjoint_inner_right _ _ _
  rw [h1, inner_zero_right, embedding_eq_pureFock]
  exact inner_pureFock_of_ne m hm (Ne.symm hn) _ v

section domain

def waveDomain : Submodule ℂ (ScalarFockSpace m hm) :=
  pureSpan (OneParticleSpace m hm) (logPhaseWaves m hm : Set (OneParticleSpace m hm))

theorem pureFock_mem_waveDomain (n : ℕ) (v : Fin n → OneParticleSpace m hm)
    (hv : ∀ i, v i ∈ logPhaseWaves m hm) :
    pureFock (OneParticleSpace m hm) n v ∈ waveDomain m hm := by
  have h : pureFock (OneParticleSpace m hm) n v ∈
      pureSpan (OneParticleSpace m hm) (logPhaseWaves m hm : Set (OneParticleSpace m hm)) :=
    Submodule.subset_span ⟨n, v, hv, rfl⟩
  exact h

theorem waveDomain_le_finiteParticle : waveDomain m hm ≤ scalarFPDomain m hm :=
  pureSpan_le_finiteParticle (OneParticleSpace m hm) _

theorem waveDomain_dense : Dense (waveDomain m hm : Set (ScalarFockSpace m hm)) :=
  dense_pureSpan (OneParticleSpace m hm)
    (logPhaseWaves m hm : Set (OneParticleSpace m hm)) (by
      rw [Submodule.span_eq]
      exact logPhaseWaves_dense m hm)

theorem vacuum_mem_waveDomain : vacuum (OneParticleSpace m hm) ∈ waveDomain m hm :=
  vacuum_mem_pureSpan (OneParticleSpace m hm) _

theorem segalFieldFn_mem_waveDomain (f : SchwartzSpace4) {x : ScalarFockSpace m hm}
    (hx : x ∈ waveDomain m hm) : segalFieldFn m hm f x ∈ waveDomain m hm :=
  segalField_mem_pureSpan (OneParticleSpace m hm)
    (logPhaseWaves m hm : Set (OneParticleSpace m hm))
    (massShellRestriction_mem_logPhaseWaves m hm f) hx

theorem poincareRep_mem_waveDomain (g : PoincareCover) {x : ScalarFockSpace m hm}
    (hx : x ∈ waveDomain m hm) : (freeScalarField m hm).poincareRep g x ∈ waveDomain m hm := by
  have hle : waveDomain m hm ≤
      (waveDomain m hm).comap ((freeScalarField m hm).poincareRep g).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨n, v, hv, rfl⟩
    have h : (freeScalarField m hm).poincareRep g (pureFock (OneParticleSpace m hm) n v) =
        pureFock (OneParticleSpace m hm) n fun i => poincareOneParticle m hm g (v i) :=
      (FreeScalarCPTWightman.poincareRep_apply m hm g _).trans
        (secondQuantization_pureFock (OneParticleSpace m hm) (poincareOneParticle m hm g) n v)
    show (freeScalarField m hm).poincareRep g (pureFock (OneParticleSpace m hm) n v) ∈
      waveDomain m hm
    rw [h]
    exact pureFock_mem_waveDomain m hm n _ fun i => logPhaseWaves_poincare m hm g (hv i)
  exact hle hx

theorem oneParticlePart_mem_logPhaseWaves {x : ScalarFockSpace m hm}
    (hx : x ∈ waveDomain m hm) : oneParticlePart m hm x ∈ logPhaseWaves m hm := by
  have hle : waveDomain m hm ≤ logPhaseDomain m hm := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨n, v, hv, rfl⟩
    show oneParticlePart m hm (pureFock (OneParticleSpace m hm) n v) ∈ logPhaseWaves m hm
    by_cases hn : n = 1
    · subst hn
      have h : v = fun _ => v 0 := funext fun i => by rw [Subsingleton.elim i 0]
      rw [h, ← embedding_eq_pureFock, oneParticlePart_embedding]
      exact hv 0
    · rw [oneParticlePart_pureFock_of_ne m hm hn]
      exact (logPhaseWaves m hm).zero_mem
  exact hle hx

end domain

section fields

theorem segalFieldFn_covariance (g : PoincareCover) (f : SchwartzSpace4)
    {x : ScalarFockSpace m hm} (hx : x ∈ scalarFPDomain m hm) :
    (freeScalarField m hm).poincareRep g (segalFieldFn m hm f x) = ∑ _ : Unit, (1 : ℂ) •
      segalFieldFn m hm (poincareActTestFn g f) ((freeScalarField m hm).poincareRep g x) :=
  (freeScalarField m hm).covariance g () f ⟨x, hx⟩

def waveTheory : WightmanTheory Unit (ScalarFockSpace m hm) :=
  { freeScalarField m hm with
    commonDomain := waveDomain m hm
    domain_dense := waveDomain_dense m hm
    vacuum_in_domain := vacuum_mem_waveDomain m hm
    fieldMap := fun _ f =>
      { toFun := fun x => ⟨segalFieldFn m hm f x.val, segalFieldFn_mem_waveDomain m hm f x.2⟩
        map_add' := fun x y => Subtype.ext (segalFieldFn_map_add m hm f
          (waveDomain_le_finiteParticle m hm x.2) (waveDomain_le_finiteParticle m hm y.2))
        map_smul' := fun c x => Subtype.ext (segalField_map_smul (massShellRestriction m hm f) c
          (waveDomain_le_finiteParticle m hm x.2)) }
    poincareRep_domain := fun g x => poincareRep_mem_waveDomain m hm g x.2
    covariance := fun g _ f x => segalFieldFn_covariance m hm g f
      (waveDomain_le_finiteParticle m hm x.2)
    locality := fun _ _ f g hsep x => Subtype.ext
      ((segalFieldFn_commute_iff_im_inner_eq_zero m hm f g).mpr
        (PauliJordan.im_massShell_inner_eq_zero_of_spacelike m hm f g hsep) x.val
          (waveDomain_le_finiteParticle m hm x.2)) }

theorem waveTheory_no_domain_preserving_cpt :
    ¬ ∃ Θ : CPTOperator (ScalarFockSpace m hm),
      Θ.toFun (waveTheory m hm).vacuum = (waveTheory m hm).vacuum ∧
      (∀ v, v ∈ (waveTheory m hm).commonDomain → Θ.toFun v ∈ (waveTheory m hm).commonDomain) ∧
      (∀ (a : MinkowskiSpace) v, v ∈ (waveTheory m hm).commonDomain →
        Θ.toFun ((waveTheory m hm).poincareRep (a, 1) v) =
          (waveTheory m hm).poincareRep ((-a : MinkowskiSpace), 1) (Θ.toFun v)) := by
  rintro ⟨Θ, -, hdom, hint⟩
  refine preserving_logPhaseWaves_yields_false m hm Θ
    (translation_reversal_of_dense m hm (waveDomain_dense m hm) Θ hint) fun u hu => ?_
  refine oneParticlePart_mem_logPhaseWaves m hm (hdom _ ?_)
  rw [embedding_eq_pureFock]
  exact pureFock_mem_waveDomain m hm 1 _ fun _ => hu

theorem freeScalar_vacuumDomain_le :
    (freeScalarField m hm).vacuumDomain ≤ (waveTheory m hm).vacuumDomain :=
  (freeScalarField m hm).vacuumDomain_le _ (waveTheory m hm).vacuum_mem_vacuumDomain
    fun _ f x hx => by
      show segalFieldFn m hm f (x : ScalarFockSpace m hm) ∈ (waveTheory m hm).vacuumDomain
      exact (waveTheory m hm).fieldMap_mem_vacuumDomain () f
        ⟨x, (waveTheory m hm).vacuumDomain_le_commonDomain hx⟩ hx

theorem waveTheory_vacuumDomain_le :
    (waveTheory m hm).vacuumDomain ≤ (freeScalarField m hm).vacuumDomain :=
  (waveTheory m hm).vacuumDomain_le _ (freeScalarField m hm).vacuum_mem_vacuumDomain
    fun _ f x hx => by
      show segalFieldFn m hm f (x : ScalarFockSpace m hm) ∈ (freeScalarField m hm).vacuumDomain
      exact (freeScalarField m hm).fieldMap_mem_vacuumDomain () f
        ⟨x, (freeScalarField m hm).vacuumDomain_le_commonDomain hx⟩ hx

def waveFields : HermitianCyclicFields (waveTheory m hm) where
  starIndex := id
  starIndex_involutive := fun _ => rfl
  hermitian := fun _ f ψ χ => segalFieldFn_symmetric m hm f
    (waveDomain_le_finiteParticle m hm ψ.2) (waveDomain_le_finiteParticle m hm χ.2)
  tempered := fun _ ψ χ => ⟨matrixElement m hm (ψ : ScalarFockSpace m hm)
    (waveDomain_le_finiteParticle m hm χ.2), fun _ => rfl⟩
  cyclic := (freeScalar_cyclic m hm).mono fun _ hx => freeScalar_vacuumDomain_le m hm hx
  complexBoost := fun _ => Matrix.of fun _ _ => 1
  complexBoost_differentiable := fun _ _ => differentiable_const _
  complexBoost_ofReal := fun _ => rfl

theorem waveFields_pctMatrix (a b : Unit) : (waveFields m hm).pctMatrix a b = 1 := by
  show ∑ _ : Unit, (1 : ℂ) * 1 = 1
  simp

theorem waveTheory_isPCTOperator :
    IsPCTOperator (waveFields m hm) (FreeScalarCPT.operator m hm) where
  vacuum_fixed := FreeScalarCPTWightman.cpt_vacuum m hm
  poincare_reversal := FreeScalarCPTWightman.cpt_poincare m hm
  domain_stable := fun v hv => freeScalar_vacuumDomain_le m hm
    ((freeScalar_isPCTOperator m hm).domain_stable v (waveTheory_vacuumDomain_le m hm hv))
  field_reflection := fun α f v hv => by
    rw [Fintype.sum_unique, waveFields_pctMatrix, one_smul]
    show (FreeScalarCPT.operator m hm).toFun (segalFieldFn m hm f v) =
      segalFieldFn m hm (PauliJordan.reflect f) ((FreeScalarCPT.operator m hm).toFun v)
    exact FreeScalarCPT.field_reflection m hm f (waveDomain_le_finiteParticle m hm
      ((waveTheory m hm).vacuumDomain_le_commonDomain hv))

end fields

theorem not_forall_hermitianCyclic_domain_preserving_cpt :
    ¬ ∀ {FieldIndex : Type} [Fintype FieldIndex] [DecidableEq FieldIndex]
        {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (qft : WightmanTheory FieldIndex H), HermitianCyclicFields qft →
      ∃ Θ : CPTOperator H,
        Θ.toFun qft.vacuum = qft.vacuum ∧
        (∀ v : H, v ∈ qft.commonDomain → Θ.toFun v ∈ qft.commonDomain) ∧
        (∀ (a : MinkowskiSpace) (v : H), v ∈ qft.commonDomain →
          Θ.toFun (qft.poincareRep (a, 1) v) =
            qft.poincareRep ((-a : MinkowskiSpace), 1) (Θ.toFun v)) :=
  fun h => waveTheory_no_domain_preserving_cpt 1 one_pos
    (h (waveTheory 1 one_pos) (waveFields 1 one_pos))

assert_pure_kernel massShellRestriction_mem_logPhaseWaves
assert_pure_kernel oneParticlePart_pureFock_of_ne
assert_pure_kernel pureFock_mem_waveDomain
assert_pure_kernel waveDomain_le_finiteParticle
assert_pure_kernel waveDomain_dense
assert_pure_kernel segalFieldFn_mem_waveDomain
assert_pure_kernel poincareRep_mem_waveDomain
assert_pure_kernel oneParticlePart_mem_logPhaseWaves
assert_pure_kernel segalFieldFn_covariance
assert_pure_kernel waveTheory
assert_pure_kernel waveTheory_no_domain_preserving_cpt
assert_pure_kernel freeScalar_vacuumDomain_le
assert_pure_kernel waveTheory_vacuumDomain_le
assert_pure_kernel waveFields
assert_pure_kernel waveFields_pctMatrix
assert_pure_kernel waveTheory_isPCTOperator
assert_pure_kernel not_forall_hermitianCyclic_domain_preserving_cpt

end PhysProof.PCTDomainControl
