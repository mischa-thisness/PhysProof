import PhysProof.Physics.QFT.Axioms.PCTOperatorCriteria
import PhysProof.Physics.QFT.FreeField.FreeScalarCPTDomainRefuted
import PhysProof.Physics.QFT.FreeField.FreeScalarCompactSmearingApproximation
import PhysProof.Physics.QFT.FreeField.SegalFieldBounds

/-! PCT Statement Controls — The repaired PCT hypotheses exclude the zero-field theories, hold for the free scalar field, and need the star index for complex combinations. -/

noncomputable section

namespace PhysProof.PCTStatementControls
open BoseFockSpace

theorem totalReflect_eq_reflect : totalReflect = PauliJordan.reflect := rfl

section adjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {c d : ℂ} {A B C D ψ χ : H}

theorem inner_smul_adjoint (hcd : starRingEnd ℂ c = d) (h : (inner ℂ A χ : ℂ) = inner ℂ ψ B) :
    (inner ℂ (c • A) χ : ℂ) = inner ℂ ψ (d • B) := by
  rw [inner_smul_left, inner_smul_right, hcd, h]

theorem inner_add_adjoint (h : (inner ℂ A χ : ℂ) = inner ℂ ψ B)
    (k : (inner ℂ C χ : ℂ) = inner ℂ ψ D) :
    (inner ℂ (A + C) χ : ℂ) = inner ℂ ψ (B + D) := by
  rw [inner_add_left, inner_add_right, h, k]

theorem inner_combination (c : ℂ) (A B ψ : H) :
    (inner ℂ ψ A : ℂ) + c * inner ℂ ψ B = inner ℂ ψ (A + c • B) := by
  rw [inner_add_right, inner_smul_right]

end adjoint

theorem continuous_inner_segalField {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [CompleteSpace h] (ψ : BoseFockSpace h) {χ : BoseFockSpace h} (hχ : χ ∈ finiteParticle h) :
    Continuous fun u : h => (inner ℂ ψ (segalField u χ) : ℂ) := by
  have hadd : ∀ u v : h, (inner ℂ ψ (segalField (u + v) χ) : ℂ) =
      inner ℂ ψ (segalField u χ) + inner ℂ ψ (segalField v χ) := fun u v =>
    (congrArg (fun z : BoseFockSpace h => (inner ℂ ψ z : ℂ)) (segalField_add_left u v hχ)).trans
      (inner_add_right (𝕜 := ℂ) (E := BoseFockSpace h) ψ _ _)
  obtain ⟨N, hN⟩ := hχ
  refine AddMonoidHomClass.continuous_of_bound
    (AddMonoidHom.mk' (fun u : h => (inner ℂ ψ (segalField u χ) : ℂ)) hadd)
    (‖ψ‖ * (2 * Real.sqrt N * ‖χ‖)) fun u => ?_
  calc ‖(inner ℂ ψ (segalField u χ) : ℂ)‖ ≤ ‖ψ‖ * ‖segalField u χ‖ := norm_inner_le_norm _ _
    _ ≤ ‖ψ‖ * (2 * Real.sqrt N * ‖u‖ * ‖χ‖) :=
        mul_le_mul_of_nonneg_left (segalField_norm_le_cutoff u N hN) (norm_nonneg _)
    _ = ‖ψ‖ * (2 * Real.sqrt N * ‖χ‖) * ‖u‖ := by ring

variable (m : ℝ) (hm : 0 < m)

def matrixElement (ψ : ScalarFockSpace m hm) {χ : ScalarFockSpace m hm}
    (hχ : χ ∈ scalarFPDomain m hm) : SchwartzSpace4 →L[ℝ] ℂ where
  toFun f := inner ℂ ψ (segalFieldFn m hm f χ)
  map_add' f g :=
    (congrArg (fun z : ScalarFockSpace m hm => (inner ℂ ψ z : ℂ))
      (segalFieldFn_add_test m hm f g hχ)).trans
        (inner_add_right (𝕜 := ℂ) (E := ScalarFockSpace m hm) ψ _ _)
  map_smul' r f :=
    ((congrArg (fun z : ScalarFockSpace m hm => (inner ℂ ψ z : ℂ))
      (segalFieldFn_smul_test m hm r f hχ)).trans
        (inner_smul_right (𝕜 := ℂ) (E := ScalarFockSpace m hm) ψ _ _)).trans
          Complex.real_smul.symm
  cont := (continuous_inner_segalField ψ hχ).comp
    (FreeScalarCompactSmearingApproximation.continuous_massShellRestriction m hm)

theorem freeScalar_fieldWord (fs : List SchwartzSpace4) :
    ((freeScalarField m hm).fieldWord (fs.map (Prod.mk ())) : ScalarFockSpace m hm) =
      CyclicCovariance.word (segalFieldFn m hm) (vacuum (OneParticleSpace m hm)) fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.map_cons, WightmanTheory.fieldWord_cons]
    exact congrArg (segalFieldFn m hm f) ih

theorem freeScalar_cyclic :
    Dense ((freeScalarField m hm).vacuumDomain : Set (ScalarFockSpace m hm)) := by
  have hle : Submodule.span ℂ (Set.range (CyclicCovariance.word (segalFieldFn m hm)
      (vacuum (OneParticleSpace m hm)))) ≤ (freeScalarField m hm).vacuumDomain := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨fs, rfl⟩
    rw [← freeScalar_fieldWord]
    exact (freeScalarField m hm).fieldWord_mem_vacuumDomain _
  exact (scalarField_vacuum_cyclic m hm).mono fun x hx => hle hx

def freeScalarFields : HermitianCyclicFields (freeScalarField m hm) where
  starIndex := id
  starIndex_involutive := fun _ => rfl
  hermitian := fun _ f ψ χ => segalFieldFn_symmetric m hm f ψ.2 χ.2
  tempered := fun _ ψ χ => ⟨matrixElement m hm (ψ : ScalarFockSpace m hm) χ.2, fun _ => rfl⟩
  cyclic := freeScalar_cyclic m hm
  complexBoost := fun _ => Matrix.of fun _ _ => 1
  complexBoost_differentiable := fun _ _ => differentiable_const _
  complexBoost_ofReal := fun _ => rfl

theorem freeScalar_pctMatrix (a b : Unit) : (freeScalarFields m hm).pctMatrix a b = 1 := by
  show ∑ _ : Unit, (1 : ℂ) * 1 = 1
  simp

theorem freeScalar_isPCTOperator :
    IsPCTOperator (freeScalarFields m hm) (FreeScalarCPT.operator m hm) :=
  IsPCTOperator.of_commonDomain _ _ (FreeScalarCPTWightman.cpt_vacuum m hm)
    (FreeScalarCPTWightman.cpt_poincare m hm) (FreeScalarCPTWightman.cpt_domain m hm)
    fun α f x => by
      rw [Fintype.sum_unique, freeScalar_pctMatrix, one_smul]
      exact FreeScalarCPTWightman.cpt_field m hm f x

theorem exists_ne_smul_vacuum :
    ∃ v : ScalarFockSpace m hm, ∀ c : ℂ, v ≠ c • (freeScalarField m hm).vacuum := by
  obtain ⟨α, f, h⟩ := freeScalarField_isWightman m hm
  exact ⟨((freeScalarField m hm).fieldMap α f (freeScalarField m hm).vacuumVector :
    ScalarFockSpace m hm), fun c hc => h ⟨c, Subtype.ext hc⟩⟩

theorem logPhaseTheory_not_hermitianCyclic :
    ¬ Nonempty (HermitianCyclicFields (FreeScalarCPTDomainRefuted.logPhaseTheory m hm)) :=
  HermitianCyclicFields.not_nonempty_of_field_eq_zero (fun _ _ _ => rfl)
    (exists_ne_smul_vacuum m hm)

theorem zeroFieldTheory_not_hermitianCyclic :
    ¬ Nonempty (HermitianCyclicFields (WightmanTie.zeroFieldTheory (freeScalarField m hm))) :=
  HermitianCyclicFields.not_nonempty_of_field_eq_zero (fun _ _ _ => rfl)
    (exists_ne_smul_vacuum m hm)

theorem scalar_covariance (g : PoincareCover) (f : SchwartzSpace4)
    (x : (freeScalarField m hm).commonDomain) :
    (freeScalarField m hm).poincareRep g
        ((freeScalarField m hm).fieldMap () f x : ScalarFockSpace m hm) =
      ((freeScalarField m hm).fieldMap () (poincareActTestFn g f)
        ⟨(freeScalarField m hm).poincareRep g (x : ScalarFockSpace m hm),
          (freeScalarField m hm).poincareRep_domain g x⟩ : ScalarFockSpace m hm) := by
  have h := (freeScalarField m hm).covariance g () f x
  rw [Fintype.sum_unique] at h
  exact h.trans (one_smul ℂ _)

section doublet

def phaseCoeff (b : Bool) : ℂ := if b then 1 + Complex.I else 1 - Complex.I

theorem conj_phaseCoeff (b : Bool) : starRingEnd ℂ (phaseCoeff b) = phaseCoeff (!b) := by
  cases b <;> simp [phaseCoeff, sub_eq_add_neg]

theorem phaseCoeff_true_ne_zero : phaseCoeff true ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [phaseCoeff] at this

def phaseDoublet : WightmanTheory Bool (ScalarFockSpace m hm) :=
  (freeScalarField m hm).replaceFields
    (fun b f => phaseCoeff b • (freeScalarField m hm).fieldMap () f)
    (fun _ a b => if a = b then 1 else 0)
    (fun g b f x => by
      simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      show (freeScalarField m hm).poincareRep g (phaseCoeff b •
          ((freeScalarField m hm).fieldMap () f x : ScalarFockSpace m hm)) =
        phaseCoeff b • ((freeScalarField m hm).fieldMap () (poincareActTestFn g f)
          ⟨(freeScalarField m hm).poincareRep g (x : ScalarFockSpace m hm),
            (freeScalarField m hm).poincareRep_domain g x⟩ : ScalarFockSpace m hm)
      rw [map_smul, scalar_covariance])
    (fun a b f g hsep x => by
      show phaseCoeff a • (freeScalarField m hm).fieldMap () f
          (phaseCoeff b • (freeScalarField m hm).fieldMap () g x) =
        phaseCoeff b • (freeScalarField m hm).fieldMap () g
          (phaseCoeff a • (freeScalarField m hm).fieldMap () f x)
      rw [map_smul, map_smul, (freeScalarField m hm).locality () () f g hsep x, smul_comm])

theorem phaseDoublet_field (b : Bool) (f : SchwartzSpace4)
    (x : (freeScalarField m hm).commonDomain) :
    ((phaseDoublet m hm).fieldMap b f x : ScalarFockSpace m hm) =
      phaseCoeff b • ((freeScalarField m hm).fieldMap () f x : ScalarFockSpace m hm) := rfl

theorem phaseDoublet_cyclic :
    Dense ((phaseDoublet m hm).vacuumDomain : Set (ScalarFockSpace m hm)) := by
  have hle : (freeScalarField m hm).vacuumDomain ≤ (phaseDoublet m hm).vacuumDomain := by
    refine (freeScalarField m hm).vacuumDomain_le _
      (phaseDoublet m hm).vacuum_mem_vacuumDomain fun _ f x hx => ?_
    have h := Submodule.smul_mem _ (phaseCoeff true)⁻¹
      ((phaseDoublet m hm).fieldMap_mem_vacuumDomain true f x hx)
    rw [phaseDoublet_field, smul_smul, inv_mul_cancel₀ phaseCoeff_true_ne_zero, one_smul] at h
    exact h
  exact (freeScalar_cyclic m hm).mono fun x hx => hle hx

def phaseDoubletFields : HermitianCyclicFields (phaseDoublet m hm) where
  starIndex := not
  starIndex_involutive := Bool.not_not
  hermitian := fun b f ψ χ => by
    show inner ℂ (phaseCoeff b • segalFieldFn m hm f (ψ : ScalarFockSpace m hm))
        (χ : ScalarFockSpace m hm) =
      inner ℂ (ψ : ScalarFockSpace m hm)
        (phaseCoeff (!b) • segalFieldFn m hm f (χ : ScalarFockSpace m hm))
    exact inner_smul_adjoint (conj_phaseCoeff b) (segalFieldFn_symmetric m hm f ψ.2 χ.2)
  tempered := fun b ψ χ =>
    ⟨phaseCoeff b • matrixElement m hm (ψ : ScalarFockSpace m hm) χ.2, fun f =>
      (inner_smul_right (𝕜 := ℂ) (ψ : ScalarFockSpace m hm)
        (segalFieldFn m hm f (χ : ScalarFockSpace m hm)) (phaseCoeff b)).symm⟩
  cyclic := phaseDoublet_cyclic m hm
  complexBoost := fun _ => 1
  complexBoost_differentiable := fun _ _ => differentiable_const _
  complexBoost_ofReal := fun _ => by
    ext a b
    exact Matrix.one_apply

theorem phaseDoublet_pctMatrix : (phaseDoubletFields m hm).pctMatrix = 1 := by
  have h : Matrix.of ((phaseDoublet m hm).spinRep (zRotation Real.pi)) = 1 := by
    ext a b
    exact Matrix.one_apply.symm
  unfold HermitianCyclicFields.pctMatrix
  rw [h, one_mul]
  rfl

theorem phaseDoublet_isPCTOperator :
    IsPCTOperator (phaseDoubletFields m hm) (FreeScalarCPT.operator m hm) :=
  IsPCTOperator.of_commonDomain _ _ (FreeScalarCPTWightman.cpt_vacuum m hm)
    (FreeScalarCPTWightman.cpt_poincare m hm) (FreeScalarCPTWightman.cpt_domain m hm)
    fun b f x => by
      simp only [phaseDoublet_pctMatrix, Matrix.one_apply, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      show (FreeScalarCPT.operator m hm).toFun (phaseCoeff b •
          ((freeScalarField m hm).fieldMap () f x : ScalarFockSpace m hm)) =
        phaseCoeff (!b) • ((freeScalarField m hm).fieldMap () (PauliJordan.reflect f)
          ⟨(FreeScalarCPT.operator m hm).toFun (x : ScalarFockSpace m hm),
            FreeScalarCPTWightman.cpt_domain m hm x x.2⟩ : ScalarFockSpace m hm)
      refine ((FreeScalarCPT.operator m hm).toAntiunitaryInvolution.map_smulc _ _).trans ?_
      rw [conj_phaseCoeff]
      exact congrArg (phaseCoeff (!b) • ·) (FreeScalarCPTWightman.cpt_field m hm f x)

theorem eq_zero_of_two_phase_laws {V : Type*} [AddCommGroup V] [Module ℂ V] {w u : V}
    (h1 : (1 - Complex.I) • w = (1 + Complex.I) • u)
    (h2 : (1 + Complex.I) • w = (1 - Complex.I) • u) : u = 0 := by
  have e1 : (1 + Complex.I) / 2 * (1 - Complex.I) = 1 := by
    linear_combination (-1 / 2) * Complex.I_sq
  have e2 : (1 + Complex.I) / 2 * (1 + Complex.I) = Complex.I := by
    linear_combination (1 / 2) * Complex.I_sq
  have e3 : (1 - Complex.I) / 2 * (1 + Complex.I) = 1 := by
    linear_combination (-1 / 2) * Complex.I_sq
  have e4 : (1 - Complex.I) / 2 * (1 - Complex.I) = -Complex.I := by
    linear_combination (1 / 2) * Complex.I_sq
  have w1 : w = Complex.I • u := by
    have h := congrArg (((1 + Complex.I) / 2) • ·) h1
    simpa only [smul_smul, e1, e2, one_smul] using h
  have w2 : w = (-Complex.I) • u := by
    have h := congrArg (((1 - Complex.I) / 2) • ·) h2
    simpa only [smul_smul, e3, e4, one_smul] using h
  have h : (2 * Complex.I) • u = 0 := by
    rw [two_mul, add_smul]
    nth_rewrite 1 [← w1]
    rw [w2, neg_smul, neg_add_cancel]
  exact (smul_eq_zero.mp h).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)

theorem phaseDoublet_no_starless_reflection :
    ¬ ∃ Θ : CPTOperator (ScalarFockSpace m hm), ∀ (b : Bool) (f : SchwartzSpace4),
      Θ.toFun ((phaseDoublet m hm).fieldMap b f (phaseDoublet m hm).vacuumVector :
          ScalarFockSpace m hm) =
        ((phaseDoublet m hm).fieldMap b (totalReflect f) (phaseDoublet m hm).vacuumVector :
          ScalarFockSpace m hm) := by
  rintro ⟨Θ, hΘ⟩
  obtain ⟨_, f, hf⟩ := freeScalarField_isWightman m hm
  let φΩ : SchwartzSpace4 → ScalarFockSpace m hm := fun g =>
    ((freeScalarField m hm).fieldMap () g (freeScalarField m hm).vacuumVector :
      ScalarFockSpace m hm)
  have hlaw : ∀ b, phaseCoeff (!b) • Θ.toFun (φΩ (totalReflect f)) =
      phaseCoeff b • φΩ f := by
    intro b
    have h := hΘ b (totalReflect f)
    rw [totalReflect_totalReflect] at h
    have h' : Θ.toFun (phaseCoeff b • φΩ (totalReflect f)) = phaseCoeff b • φΩ f := h
    rw [← conj_phaseCoeff]
    exact (Θ.toAntiunitaryInvolution.map_smulc _ _).symm.trans h'
  have hz : φΩ f = 0 := eq_zero_of_two_phase_laws (hlaw true) (hlaw false)
  exact hf ⟨0, Subtype.ext (hz.trans (zero_smul ℂ _).symm)⟩

end doublet

assert_pure_kernel totalReflect_eq_reflect
assert_pure_kernel inner_smul_adjoint
assert_pure_kernel inner_add_adjoint
assert_pure_kernel inner_combination
assert_pure_kernel continuous_inner_segalField
assert_pure_kernel freeScalar_fieldWord
assert_pure_kernel freeScalar_cyclic
assert_pure_kernel freeScalarFields
assert_pure_kernel freeScalar_pctMatrix
assert_pure_kernel freeScalar_isPCTOperator
assert_pure_kernel exists_ne_smul_vacuum
assert_pure_kernel logPhaseTheory_not_hermitianCyclic
assert_pure_kernel zeroFieldTheory_not_hermitianCyclic
assert_pure_kernel scalar_covariance
assert_pure_kernel conj_phaseCoeff
assert_pure_kernel phaseCoeff_true_ne_zero
assert_pure_kernel phaseDoublet_field
assert_pure_kernel phaseDoublet_cyclic
assert_pure_kernel phaseDoubletFields
assert_pure_kernel phaseDoublet_pctMatrix
assert_pure_kernel phaseDoublet_isPCTOperator
assert_pure_kernel eq_zero_of_two_phase_laws
assert_pure_kernel phaseDoublet_no_starless_reflection

end PhysProof.PCTStatementControls
