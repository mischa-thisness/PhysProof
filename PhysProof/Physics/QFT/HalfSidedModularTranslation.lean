import PhysProof.Analysis.ModularTheory.StoneBridge
import PhysProof.Analysis.ModularTheory.KMSModularFlowUniqueness
import PhysProof.Analysis.UnboundedOperator.BorelPVMBridge
import PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
import PhysProof.Physics.QFT.FreeField.RelativeEntropyMonotonicity
import PhysProof.Physics.QFT.FreeField.FreeScalarWedgeNoDensityMatrix
import PhysProof.Physics.QFT.FreeField.FockJointSpectralMeasure
import PhysProof.Physics.QFT.FreeField.FockPoincareStrongContinuity
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel

/-! Half-Sided Modular Translation — Half-sided modular inclusions for a common cyclic-separating vector, null-shifted 4D m>0 free-scalar wedges, finite-dim/tracial no-go, and Araki-Zsido translation; weights not covered. -/

namespace PhysProof.Physics.QFT.HalfSidedModularTranslation

open Filter MeasureTheory Set Topology
open PhysProof.BoseFockSpace PhysProof.FockAntiunitary PhysProof.FreeScalarLocalAlgebras
open PhysProof.FreeScalarVacuumAlgebraNet
open PhysProof.ModularTheory.BoundedRecovery
open PhysProof.Analysis.ModularTheory.FiniteGNSBridge
open PhysProof.Analysis.ModularTheory.BorelSpectralBridge
open PhysProof.Analysis.ModularTheory.KMSModularFlowUniqueness
open PhysProof.Physics.QFT.Axioms.ModularRelativeEntropy
open PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar
open PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
open PhysProof.Physics.QFT.FreeField.RelativeEntropyMonotonicity
open PhysProof.Physics.QFT.FreeField.FreeScalarWedgeNoDensityMatrix
open scoped BigOperators Matrix ComplexConjugate NNReal

noncomputable section

universe u v

section CoreDefinitions

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure HalfSidedModularInclusion (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  M : VonNeumannAlgebra H
  N : VonNeumannAlgebra H
  subalgebra : N ≤ M
  xi : H
  norm_xi : ‖xi‖ = 1
  cyclic_N : Dense {h : H | ∃ a : H →L[ℂ] H, a ∈ N ∧ a xi = h}
  separating_M : ∀ a : H →L[ℂ] H, a ∈ M → a xi = 0 → a = 0
  half_sided_neg : ∀ t : ℝ, t ≤ 0 → ∀ a : H →L[ℂ] H, a ∈ N →
    ({ M := M
       xi := xi
       norm_xi := norm_xi
       cyclic := cyclic_N.mono (by rintro _ ⟨b, hb, rfl⟩; exact ⟨b, subalgebra hb, rfl⟩)
       separating := separating_M } :
      CyclicSeparatingData H).toStandardModularData.sigma t a ∈ N

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def HalfSidedModularInclusion.dataM (I : HalfSidedModularInclusion H) :
    CyclicSeparatingData H where
  M := I.M
  xi := I.xi
  norm_xi := I.norm_xi
  cyclic := I.cyclic_N.mono (by rintro _ ⟨b, hb, rfl⟩; exact ⟨b, I.subalgebra hb, rfl⟩)
  separating := I.separating_M

def HalfSidedModularInclusion.dataN (I : HalfSidedModularInclusion H) :
    CyclicSeparatingData H where
  M := I.N
  xi := I.xi
  norm_xi := I.norm_xi
  cyclic := I.cyclic_N
  separating a ha h0 := I.separating_M a (I.subalgebra ha) h0

def HalfSidedModularInclusion.modM (I : HalfSidedModularInclusion H) :
    StandardModularData H :=
  I.dataM.toStandardModularData

def HalfSidedModularInclusion.modN (I : HalfSidedModularInclusion H) :
    StandardModularData H :=
  I.dataN.toStandardModularData

def HalfSidedModularInclusion.IsProper (I : HalfSidedModularInclusion H) : Prop :=
  I.N ≠ I.M

def HasPositiveGenerator (G : StronglyContUnitaryGroup H) : Prop :=
  ∃ E : BorelPVM H, BorelPVM.SupportedOnNonneg E ∧ BorelPVM.stoneGroupB E = G

def IsBorchersTranslation (I : HalfSidedModularInclusion H)
    (U : StronglyContUnitaryGroup H) : Prop :=
  HasPositiveGenerator U ∧
  (∀ s : ℝ, (U.U s).toClm I.xi = I.xi) ∧
  (∀ t s : ℝ,
    I.modM.D.unitary t * (U.U s).toClm * I.modM.D.unitary (-t) =
      (U.U (Real.exp (-2 * Real.pi * t) * s)).toClm) ∧
  (∀ t s : ℝ,
    I.modN.D.unitary t * (U.U s).toClm * I.modN.D.unitary (-t) =
      (U.U (Real.exp (-2 * Real.pi * t) * s)).toClm) ∧
  (∀ (s : ℝ) (x : H), I.modM.J ((U.U s).toClm (I.modM.J x)) = (U.U (-s)).toClm x) ∧
  (∀ (s : ℝ) (x : H), I.modN.J ((U.U s).toClm (I.modN.J x)) = (U.U (-s)).toClm x) ∧
  (∀ t : ℝ,
    (U.U (1 - Real.exp (2 * Real.pi * t))).toClm =
      I.modN.D.unitary (-t) * I.modM.D.unitary t) ∧
  (∀ t : ℝ,
    I.modN.D.unitary t = (U.U 1).toClm * I.modM.D.unitary t * (U.U (-1)).toClm) ∧
  (∀ x : H, (U.U 2).toClm x = I.modN.J (I.modM.J x)) ∧
  (∀ a : H →L[ℂ] H, a ∈ I.N ↔ (U.U (-1)).toClm * a * (U.U 1).toClm ∈ I.M) ∧
  (∀ s : ℝ, 0 ≤ s → ∀ a : H →L[ℂ] H, a ∈ I.M →
    (U.U s).toClm * a * (U.U (-s)).toClm ∈ I.M)

def unitaryOpEquiv (u : UnitaryOp H) : H ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := u.toClm.toLinearMap
      norm_map' := u.norm_apply }
    u.surjective

end CoreDefinitions

section ModularUniquenessAndCollapse

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem standardModularData_J_eq (S₁ S₂ : StandardModularData H)
    (hM : S₁.M = S₂.M) (hxi : S₁.xi = S₂.xi) (x : H) :
    S₁.J x = S₂.J x := by
  sorry

theorem eq_of_modular_invariant_of_cyclic (S : StandardModularData H)
    (N : VonNeumannAlgebra H) (hNM : N ≤ S.M)
    (hcyc : Dense {h : H | ∃ a : H →L[ℂ] H, a ∈ N ∧ a S.xi = h})
    (hinv : ∀ t : ℝ, ∀ a : H →L[ℂ] H, a ∈ N → S.sigma t a ∈ N) :
    N = S.M := by
  sorry

theorem HalfSidedModularInclusion.not_pos_half_sided_of_isProper
    (I : HalfSidedModularInclusion H) (hprop : I.IsProper) :
    ¬ ∀ t : ℝ, 0 ≤ t → ∀ a : H →L[ℂ] H, a ∈ I.N → I.modM.sigma t a ∈ I.N := by
  sorry

theorem HalfSidedModularInclusion.eq_of_tracial (I : HalfSidedModularInclusion H)
    (htr : ∀ a b : H →L[ℂ] H, a ∈ I.M → b ∈ I.M →
      I.modM.state (a * b) = I.modM.state (b * a)) :
    I.N = I.M := by
  sorry

end ModularUniquenessAndCollapse

section PositiveGeneratorAndConverse

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem generator_inner_nonneg_of_hasPositiveGenerator
    {G : StronglyContUnitaryGroup H} (hpos : HasPositiveGenerator G)
    (x : G.generator.domain) :
    0 ≤ (inner ℂ (x : H) (G.generator.toFun x)).re := by
  sorry

theorem borchersTranslation_unique (I : HalfSidedModularInclusion H)
    {U₁ U₂ : StronglyContUnitaryGroup H}
    (h₁ : IsBorchersTranslation I U₁) (h₂ : IsBorchersTranslation I U₂) :
    U₁ = U₂ := by
  sorry

theorem borchersTranslation_nontrivial_of_isProper (I : HalfSidedModularInclusion H)
    (hprop : I.IsProper) {U : StronglyContUnitaryGroup H}
    (hU : IsBorchersTranslation I U) {s : ℝ} (hs : s ≠ 0) :
    (U.U s).toClm ≠ 1 := by
  sorry

theorem halfSidedModularInclusion_of_borchersTranslation
    (S : CyclicSeparatingData H) (U : StronglyContUnitaryGroup H)
    (hfix : ∀ s : ℝ, (U.U s).toClm S.xi = S.xi)
    (hdil : ∀ t s : ℝ,
      S.toStandardModularData.D.unitary t * (U.U s).toClm *
          S.toStandardModularData.D.unitary (-t) =
        (U.U (Real.exp (-2 * Real.pi * t) * s)).toClm)
    (hcomp : ∀ s : ℝ, 0 ≤ s → ∀ a : H →L[ℂ] H, a ∈ S.M →
      (U.U s).toClm * a * (U.U (-s)).toClm ∈ S.M) :
    ∃ I : HalfSidedModularInclusion H,
      I.M = S.M ∧
      I.N = conjVonNeumannAlgebra (unitaryOpEquiv (U.U 1)) S.M ∧
      I.xi = S.xi := by
  sorry

end PositiveGeneratorAndConverse

section FiniteDimAndDilationNoGo

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem HalfSidedModularInclusion.eq_of_finiteDimensional_hilbert
    [FiniteDimensional ℂ H] (I : HalfSidedModularInclusion H) :
    I.N = I.M := by
  sorry

theorem HalfSidedModularInclusion.eq_of_finiteDimensional_algebra
    (I : HalfSidedModularInclusion H) [FiniteDimensional ℂ I.M.toStarSubalgebra] :
    FiniteDimensional ℂ H ∧ I.N = I.M := by
  sorry

theorem no_proper_halfSidedModularInclusion_of_matrix_starAlgEquiv
    {n : Type v} [Fintype n]
    (I : HalfSidedModularInclusion H)
    (π : I.M.toStarSubalgebra ≃⋆ₐ[ℂ] Matrix n n ℂ) :
    I.N = I.M := by
  sorry

theorem no_proper_halfSidedModularInclusion_leftMulVN
    {n : Type u} [Fintype n] [DecidableEq n]
    (I : HalfSidedModularInclusion (HS n)) (hM : I.M = leftMulVN n) :
    I.N = I.M := by
  sorry

theorem modular_subalgebra_invariant_of_finiteDimensional
    (S : StandardModularData H) [FiniteDimensional ℂ S.M.toStarSubalgebra]
    (N : VonNeumannAlgebra H) (hNM : N ≤ S.M)
    (hneg : ∀ t : ℝ, t ≤ 0 → ∀ a : H →L[ℂ] H, a ∈ N → S.sigma t a ∈ N) :
    ∀ (t : ℝ) (a : H →L[ℂ] H), a ∈ N ↔ S.sigma t a ∈ N := by
  sorry

theorem borchers_dilation_fixes_eigenvector
    (V U : StronglyContUnitaryGroup H)
    (hdil : ∀ t s : ℝ,
      (V.U t).toClm * (U.U s).toClm * (V.U (-t)).toClm =
        (U.U (Real.exp (-2 * Real.pi * t) * s)).toClm)
    {v : H} {α : ℝ}
    (heig : ∀ t : ℝ, (V.U t).toClm v = Complex.exp (Complex.I * (t : ℂ) * (α : ℂ)) • v) :
    ∀ s : ℝ, (U.U s).toClm v = v := by
  sorry

theorem borchers_dilation_trivial_of_dense_eigenvectors
    (V U : StronglyContUnitaryGroup H)
    (hdil : ∀ t s : ℝ,
      (V.U t).toClm * (U.U s).toClm * (V.U (-t)).toClm =
        (U.U (Real.exp (-2 * Real.pi * t) * s)).toClm)
    (hdense : Dense ((Submodule.span ℂ
      {v : H | ∃ α : ℝ, ∀ t : ℝ,
        (V.U t).toClm v = Complex.exp (Complex.I * (t : ℂ) * (α : ℂ)) • v} :
      Submodule ℂ H) : Set H)) :
    ∀ s : ℝ, U.U s = UnitaryOp.one := by
  sorry

theorem borchers_dilation_trivial_of_normContinuous
    (V U : StronglyContUnitaryGroup H)
    (hdil : ∀ t s : ℝ,
      (V.U t).toClm * (U.U s).toClm * (V.U (-t)).toClm =
        (U.U (Real.exp (-2 * Real.pi * t) * s)).toClm)
    (hnorm : Continuous (fun s : ℝ => (U.U s).toClm)) :
    ∀ s : ℝ, U.U s = UnitaryOp.one := by
  sorry

theorem borchers_dilation_trivial_of_finiteDimensional
    [FiniteDimensional ℂ H]
    (V U : StronglyContUnitaryGroup H)
    (hdil : ∀ t s : ℝ,
      (V.U t).toClm * (U.U s).toClm * (V.U (-t)).toClm =
        (U.U (Real.exp (-2 * Real.pi * t) * s)).toClm) :
    ∀ s : ℝ, U.U s = UnitaryOp.one := by
  sorry

theorem borchers_dilation_trivial_of_tracial
    (S : StandardModularData H)
    (htr : ∀ a b : H →L[ℂ] H, a ∈ S.M → b ∈ S.M → S.state (a * b) = S.state (b * a))
    (U : StronglyContUnitaryGroup H)
    (hdil : ∀ t s : ℝ,
      S.D.unitary t * (U.U s).toClm * S.D.unitary (-t) =
        (U.U (Real.exp (-2 * Real.pi * t) * s)).toClm) :
    ∀ s : ℝ, U.U s = UnitaryOp.one := by
  sorry

private theorem leftMulOp_mul_eq' (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    leftMulOp (A * B) = leftMulOp A * leftMulOp B := by
  ext v ⟨i, j⟩
  change ((A * B) * toMat v) i j = (A * (B * toMat v)) i j
  rw [Matrix.mul_assoc]

private theorem leftMulOp_add_eq' (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    leftMulOp (A + B) = leftMulOp A + leftMulOp B := by
  ext v ⟨i, j⟩
  change ((A + B) * toMat v) i j = (A * toMat v) i j + (B * toMat v) i j
  rw [Matrix.add_mul, Matrix.add_apply]

def diagLeftMulVN : VonNeumannAlgebra (HS (Fin 2)) where
  carrier := {T | ∃ d : Fin 2 → ℂ, T = leftMulOp (Matrix.diagonal d)}
  mul_mem' := by
    rintro _ _ ⟨d₁, rfl⟩ ⟨d₂, rfl⟩
    refine ⟨fun i => d₁ i * d₂ i, ?_⟩
    rw [← leftMulOp_mul_eq', Matrix.diagonal_mul_diagonal]
  one_mem' := by
    refine ⟨fun _ => 1, ?_⟩
    ext v ⟨i, j⟩
    change v (i, j) = (Matrix.diagonal (fun _ : Fin 2 => (1 : ℂ)) * toMat v) i j
    rw [Matrix.diagonal_one, Matrix.one_mul]
    rfl
  add_mem' := by
    rintro _ _ ⟨d₁, rfl⟩ ⟨d₂, rfl⟩
    refine ⟨fun i => d₁ i + d₂ i, ?_⟩
    rw [← leftMulOp_add_eq', Matrix.diagonal_add]
  zero_mem' := by
    refine ⟨fun _ => 0, ?_⟩
    ext v ⟨i, j⟩
    change (0 : ℂ) = (Matrix.diagonal (fun _ : Fin 2 => (0 : ℂ)) * toMat v) i j
    rw [Matrix.diagonal_zero, Matrix.zero_mul]
    rfl
  algebraMap_mem' c := by
    refine ⟨fun _ => c, ?_⟩
    ext v ⟨i, j⟩
    change c * v (i, j) = (Matrix.diagonal (fun _ : Fin 2 => c) * toMat v) i j
    rw [Matrix.diagonal_mul]
    rfl
  star_mem' := by
    rintro _ ⟨d, rfl⟩
    refine ⟨fun i => star (d i), ?_⟩
    rw [leftMulOp_star, Matrix.diagonal_conjTranspose]
    rfl
  centralizer_centralizer' := by
    apply Set.Subset.antisymm
    · intro T hT
      have hcommR : ∀ B : Matrix (Fin 2) (Fin 2) ℂ, rightMulOp B * T = T * rightMulOp B := by
        intro B
        have hB : rightMulOp B ∈
            Set.centralizer {S : HS (Fin 2) →L[ℂ] HS (Fin 2) |
              ∃ d : Fin 2 → ℂ, S = leftMulOp (Matrix.diagonal d)} := by
          rintro _ ⟨d, rfl⟩
          exact leftMulOp_comm_rightMulOp (Matrix.diagonal d) B
        exact hT (rightMulOp B) hB
      have hmemL : T ∈ leftMulVN (Fin 2) := by
        rintro _ ⟨B, rfl⟩
        exact hcommR B
      obtain ⟨A, rfl⟩ := (mem_leftMulVN_iff T).mp hmemL
      let E0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
      have hE0 : leftMulOp E0 ∈
          Set.centralizer {S : HS (Fin 2) →L[ℂ] HS (Fin 2) |
            ∃ d : Fin 2 → ℂ, S = leftMulOp (Matrix.diagonal d)} := by
        rintro _ ⟨d, rfl⟩
        rw [← leftMulOp_mul_eq', ← leftMulOp_mul_eq',
          Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 2
        funext i
        exact mul_comm _ _
      have hcommE0 : leftMulOp A * leftMulOp E0 = leftMulOp E0 * leftMulOp A :=
        (hT (leftMulOp E0) hE0).symm
      have hAE0 : A * E0 = E0 * A := by
        have h1 := congrArg (fun L : HS (Fin 2) →L[ℂ] HS (Fin 2) => toMat (L (ofMat 1))) hcommE0
        rw [← leftMulOp_mul_eq', ← leftMulOp_mul_eq', leftMulOp_apply, leftMulOp_apply,
          toMat_ofMat, toMat_ofMat, toMat_ofMat, Matrix.mul_one, Matrix.mul_one] at h1
        exact h1
      refine ⟨fun i => A i i, ?_⟩
      congr 1
      ext i j
      have h01 : A 0 1 = 0 := by
        have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hAE0
        simpa [E0, Matrix.mul_diagonal, Matrix.diagonal_mul] using h.symm
      have h10 : A 1 0 = 0 := by
        have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hAE0
        simpa [E0, Matrix.mul_diagonal, Matrix.diagonal_mul] using h
      fin_cases i <;> fin_cases j <;> simp [h01, h10]
    · exact Set.subset_centralizer_centralizer

theorem twoLevel_proper_subalgebra_modular_invariant_witness :
    diagLeftMulVN ≤ twoLevelModularData.M ∧
    diagLeftMulVN ≠ twoLevelModularData.M ∧
    (∀ (t : ℝ) (a : HS (Fin 2) →L[ℂ] HS (Fin 2)),
      a ∈ diagLeftMulVN ↔ twoLevelModularData.sigma t a ∈ diagLeftMulVN) ∧
    ¬ Dense {h : HS (Fin 2) |
      ∃ a : HS (Fin 2) →L[ℂ] HS (Fin 2), a ∈ diagLeftMulVN ∧ a twoLevelModularData.xi = h} := by
  sorry

end FiniteDimAndDilationNoGo

section FreeScalarWedgeExample

def nullRightShift (a : ℝ) : MinkowskiSpace := ![a, a, 0, 0]

def wedgeNullShiftVN (m : ℝ) (hm : 0 < m) (a : ℝ) :
    VonNeumannAlgebra (ScalarFockSpace m hm) :=
  shiftedWedgeVN m hm (nullRightShift a)

private def poincTrans (v : MinkowskiSpace) : PoincareCover := (v, 1)

private def poincBoost (s : ℝ) : PoincareCover := (0, xBoost s)

private theorem poincare_nullShift_mul (a s t : ℝ) :
    poincTrans (nullRightShift (a * s)) * poincTrans (nullRightShift (a * t)) =
      poincTrans (nullRightShift (a * (s + t))) := by
  apply Prod.ext
  · change nullRightShift (a * s) +
      lorentzAction (sl2c_to_lorentz (1 : SL2C)) (nullRightShift (a * t)) =
      nullRightShift (a * (s + t))
    rw [map_one]
    change nullRightShift (a * s) + (1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec
      (nullRightShift (a * t)) = nullRightShift (a * (s + t))
    rw [Matrix.one_mulVec]
    ext i
    fin_cases i <;> simp [nullRightShift] <;> ring
  · exact mul_one (1 : SL2C)

private theorem poincare_nullShift_zero (a : ℝ) :
    poincTrans (nullRightShift (a * 0)) = 1 := by
  apply Prod.ext
  · change nullRightShift (a * 0) = 0
    ext i
    fin_cases i <;> simp [nullRightShift]
  · rfl

private def poincare_nullShift_unitaryOp (m : ℝ) (hm : 0 < m) (a s : ℝ) :
    UnitaryOp (ScalarFockSpace m hm) where
  toClm := poincare m hm (poincTrans (nullRightShift (a * s)))
  inner_preserving x y :=
    (poincareFockEquiv m hm (poincTrans (nullRightShift (a * s)))).inner_map_map x y
  surjective :=
    (poincareFockEquiv m hm (poincTrans (nullRightShift (a * s)))).surjective

def wedgeNullTranslationGroup (m : ℝ) (hm : 0 < m) (a : ℝ) :
    StronglyContUnitaryGroup (ScalarFockSpace m hm) where
  U s := poincare_nullShift_unitaryOp m hm a s
  map_zero := by
    apply UnitaryOp.ext'
    change poincare m hm (poincTrans (nullRightShift (a * 0))) =
      ContinuousLinearMap.id ℂ (ScalarFockSpace m hm)
    rw [poincare_nullShift_zero, poincare_one]
  map_add s t := by
    change poincare m hm (poincTrans (nullRightShift (a * (s + t)))) =
      (poincare m hm (poincTrans (nullRightShift (a * s)))).comp
        (poincare m hm (poincTrans (nullRightShift (a * t))))
    rw [← poincare_nullShift_mul, poincare_mul]
  strong_continuity x := by
    change Continuous (fun s : ℝ => poincare m hm (poincTrans (nullRightShift (a * s))) x)
    have hvec : Continuous (fun s : ℝ => nullRightShift (a * s)) := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_const.mul continuous_id
      · exact continuous_const.mul continuous_id
      · exact continuous_const
      · exact continuous_const
    exact (continuous_poincare m hm x).comp (hvec.prodMk continuous_const)

private theorem boostX_nullRightShift (s a : ℝ) :
    boostX s (nullRightShift a) = nullRightShift (Real.exp s * a) := by
  ext i
  fin_cases i <;> simp [boostX, nullRightShift, Real.cosh_eq, Real.sinh_eq] <;> ring

private theorem poincare_xBoost_conj_nullShift (s a : ℝ) :
    poincBoost s * poincTrans (nullRightShift a) =
      poincTrans (nullRightShift (Real.exp s * a)) * poincBoost s := by
  apply Prod.ext
  · change (0 : MinkowskiSpace) +
        lorentzAction (sl2c_to_lorentz (xBoost s)) (nullRightShift a) =
      nullRightShift (Real.exp s * a) +
        lorentzAction (sl2c_to_lorentz (1 : SL2C)) 0
    rw [zero_add, lorentzAction_xBoost, boostX_nullRightShift]
    change nullRightShift (Real.exp s * a) =
      nullRightShift (Real.exp s * a) + (sl2c_to_lorentz (1 : SL2C)).val.mulVec 0
    rw [Matrix.mulVec_zero, add_zero]
  · change xBoost s * 1 = 1 * xBoost s
    simp

private theorem shiftedWedgeVN_vacuum_cyclic' (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) :
    Dense {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ shiftedWedgeVN m hm v ∧ a (vacuum (OneParticleSpace m hm)) = h} := by
  let V := poincareFockEquiv m hm (poincTrans v)
  let vac : ScalarFockSpace m hm := vacuum (OneParticleSpace m hm)
  have hvac : V vac = vac := secondQuantization_vacuum _ _
  have hvac_symm : V.symm vac = vac := by
    apply V.injective
    rw [V.apply_symm_apply, hvac]
  have hset : {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ shiftedWedgeVN m hm v ∧ a vac = h} =
      V '' {h : ScalarFockSpace m hm |
        ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
          a ∈ wedgeVN m hm ∧ a vac = h} := by
    ext h
    rw [shiftedWedgeVN_eq_conj]
    constructor
    · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
      refine ⟨b vac, ⟨b, hb, rfl⟩, ?_⟩
      change V (b vac) = V (b (V.symm vac))
      rw [hvac_symm]
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      refine ⟨V.conjStarAlgEquiv b, ⟨b, hb, rfl⟩, ?_⟩
      change V (b (V.symm vac)) = V (b vac)
      rw [hvac_symm]
  rw [hset]
  exact V.surjective.denseRange.dense_image V.continuous (wedge_vacuum_cyclic m hm)

private theorem wedgeNullShift_subalgebra (m : ℝ) (hm : 0 < m) {a : ℝ} (ha : 0 ≤ a) :
    wedgeNullShiftVN m hm a ≤ wedgeVN m hm := by
  have h0 : wedgeVN m hm = shiftedWedgeVN m hm 0 := by
    rw [shiftedWedgeVN, shiftedRindlerWedge_zero, wedgeVN]
  rw [wedgeNullShiftVN, h0]
  refine shiftedWedgeVN_le_of_subset m hm ?_
  change |a - 0| ≤ a - 0
  rw [sub_zero, abs_of_nonneg ha]

def wedgeNullShiftInclusion (m : ℝ) (hm : 0 < m) (a : ℝ) (ha : 0 ≤ a) :
    HalfSidedModularInclusion (ScalarFockSpace m hm) where
  M := wedgeVN m hm
  N := wedgeNullShiftVN m hm a
  subalgebra := wedgeNullShift_subalgebra m hm ha
  xi := vacuum (OneParticleSpace m hm)
  norm_xi := vacuum_norm _
  cyclic_N := shiftedWedgeVN_vacuum_cyclic' m hm (nullRightShift a)
  separating_M := wedge_vacuum_separating m hm
  half_sided_neg := by
    intro t ht x hx
    let S_can : StandardModularData (ScalarFockSpace m hm) :=
      ({ M := wedgeVN m hm
         xi := vacuum (OneParticleSpace m hm)
         norm_xi := vacuum_norm _
         cyclic := (shiftedWedgeVN_vacuum_cyclic' m hm (nullRightShift a)).mono
           (by rintro _ ⟨b, hb, rfl⟩; exact ⟨b, wedgeNullShift_subalgebra m hm ha hb, rfl⟩)
         separating := wedge_vacuum_separating m hm } :
        CyclicSeparatingData (ScalarFockSpace m hm)).toStandardModularData
    have hUeq : ∀ r : ℝ, S_can.D.unitary r = (wedgeStandardModularData m hm).D.unitary r :=
      standardModularData_unitary_eq S_can (wedgeStandardModularData m hm) rfl rfl
    have hsig : S_can.sigma t x = (wedgeStandardModularData m hm).sigma t x := by
      change S_can.D.unitary t * x * S_can.D.unitary (-t) =
        (wedgeStandardModularData m hm).D.unitary t * x *
          (wedgeStandardModularData m hm).D.unitary (-t)
      rw [hUeq t, hUeq (-t)]
    change S_can.sigma t x ∈ wedgeNullShiftVN m hm a
    rw [hsig]
    have hx' : x ∈ conjVonNeumannAlgebra (poincareFockEquiv m hm (poincTrans (nullRightShift a)))
        (wedgeVN m hm) := by
      rwa [wedgeNullShiftVN, shiftedWedgeVN_eq_conj] at hx
    rcases hx' with ⟨b, hb, rfl⟩
    let s : ℝ := -2 * Real.pi * t
    have hneg_s : -2 * Real.pi * (-t) = -s := by dsimp only [s]; ring
    have hbw_pos : (wedgeStandardModularData m hm).D.unitary t =
        poincare m hm (poincBoost s) :=
      ContinuousLinearMap.ext (bisognano_wichmann_modular_flow m hm t)
    have hbw_neg : (wedgeStandardModularData m hm).D.unitary (-t) =
        poincare m hm (poincBoost (-s)) := by
      ext ψ
      rw [bisognano_wichmann_modular_flow m hm (-t), hneg_s]
      rfl
    have hconj_eq : (wedgeStandardModularData m hm).sigma t
        ((poincareFockEquiv m hm (poincTrans (nullRightShift a))).conjStarAlgEquiv b) =
        (poincareFockEquiv m hm (poincTrans (nullRightShift (Real.exp s * a)))).conjStarAlgEquiv
          ((wedgeStandardModularData m hm).sigma t b) := by
      ext ψ
      change (wedgeStandardModularData m hm).D.unitary t
          (poincare m hm (poincTrans (nullRightShift a))
            (b (poincare m hm (poincTrans (nullRightShift a))⁻¹
              ((wedgeStandardModularData m hm).D.unitary (-t) ψ)))) =
        poincare m hm (poincTrans (nullRightShift (Real.exp s * a)))
          ((wedgeStandardModularData m hm).D.unitary t
            (b ((wedgeStandardModularData m hm).D.unitary (-t)
              (poincare m hm (poincTrans (nullRightShift (Real.exp s * a)))⁻¹ ψ))))
      rw [hbw_pos, hbw_neg]
      have hL : poincare m hm (poincBoost s) (poincare m hm (poincTrans (nullRightShift a))
            (b (poincare m hm (poincTrans (nullRightShift a))⁻¹
              (poincare m hm (poincBoost (-s)) ψ)))) =
          poincare m hm (poincBoost s * poincTrans (nullRightShift a))
            (b (poincare m hm ((poincTrans (nullRightShift a))⁻¹ * poincBoost (-s)) ψ)) := by
        rw [poincare_mul, poincare_mul]
        rfl
      have hR : poincare m hm (poincTrans (nullRightShift (Real.exp s * a)))
            (poincare m hm (poincBoost s)
              (b (poincare m hm (poincBoost (-s))
                (poincare m hm (poincTrans (nullRightShift (Real.exp s * a)))⁻¹ ψ)))) =
          poincare m hm (poincTrans (nullRightShift (Real.exp s * a)) * poincBoost s)
            (b (poincare m hm (poincBoost (-s) *
              (poincTrans (nullRightShift (Real.exp s * a)))⁻¹) ψ)) := by
        rw [poincare_mul, poincare_mul]
        rfl
      rw [hL, hR, poincare_xBoost_conj_nullShift s a]
      have hinv_b : (poincBoost s)⁻¹ = poincBoost (-s) := by
        apply inv_eq_of_mul_eq_one_right
        apply Prod.ext
        · change (0 : MinkowskiSpace) + lorentzAction (sl2c_to_lorentz (xBoost s)) 0 = 0
          simp [lorentzAction]
        · change xBoost s * xBoost (-s) = 1
          rw [← xBoost_add, add_neg_cancel, xBoost_zero]
      have hinv_eq : (poincTrans (nullRightShift a))⁻¹ * poincBoost (-s) =
          poincBoost (-s) * (poincTrans (nullRightShift (Real.exp s * a)))⁻¹ := by
        rw [← hinv_b, ← mul_inv_rev, ← mul_inv_rev, poincare_xBoost_conj_nullShift s a]
      rw [hinv_eq]
    rw [hconj_eq]
    have hmem_exp :
        (poincareFockEquiv m hm (poincTrans (nullRightShift (Real.exp s * a)))).conjStarAlgEquiv
          ((wedgeStandardModularData m hm).sigma t b) ∈
        shiftedWedgeVN m hm (nullRightShift (Real.exp s * a)) := by
      rw [shiftedWedgeVN_eq_conj]
      exact ⟨(wedgeStandardModularData m hm).sigma t b,
        (wedgeStandardModularData m hm).modular_covariance t b hb, rfl⟩
    have hs_nn : 0 ≤ s := by
      dsimp only [s]
      nlinarith [Real.pi_pos]
    have hexp_ge : 1 ≤ Real.exp s := Real.one_le_exp hs_nn
    have hle : shiftedWedgeVN m hm (nullRightShift (Real.exp s * a)) ≤
        shiftedWedgeVN m hm (nullRightShift a) := by
      refine shiftedWedgeVN_le_of_subset m hm ?_
      change |Real.exp s * a - a| ≤ Real.exp s * a - a
      rw [abs_of_nonneg (by nlinarith)]
    exact hle hmem_exp

def unitNullWedgeInclusion :
    HalfSidedModularInclusion (ScalarFockSpace 1 one_pos) :=
  wedgeNullShiftInclusion 1 one_pos 1 zero_le_one

theorem wedgeNullShiftInclusion_isProper (m : ℝ) (hm : 0 < m) (a : ℝ) (ha : 0 < a) :
    (wedgeNullShiftInclusion m hm a ha.le).IsProper := by
  sorry

theorem unitNullWedgeInclusion_nontrivial :
    unitNullWedgeInclusion.IsProper := by
  sorry

theorem wedgeNullTranslationGroup_hasPositiveGenerator
    (m : ℝ) (hm : 0 < m) (a : ℝ) (ha : 0 ≤ a) :
    HasPositiveGenerator (wedgeNullTranslationGroup m hm a) := by
  sorry

theorem wedgeNullTranslationGroup_isBorchersTranslation
    (m : ℝ) (hm : 0 < m) (a : ℝ) (ha : 0 ≤ a) :
    IsBorchersTranslation (wedgeNullShiftInclusion m hm a ha)
      (wedgeNullTranslationGroup m hm a) := by
  sorry

theorem spatialShift_not_halfSided_neg (m : ℝ) (hm : 0 < m) (a : ℝ) (ha : 0 < a) :
    let v : MinkowskiSpace := ![0, a, 0, 0]
    shiftedWedgeVN m hm v ≤ wedgeVN m hm ∧
    shiftedWedgeVN m hm v ≠ wedgeVN m hm ∧
    ¬ ∀ t : ℝ, t ≤ 0 → ∀ x : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      x ∈ shiftedWedgeVN m hm v →
      (wedgeStandardModularData m hm).sigma t x ∈ shiftedWedgeVN m hm v := by
  sorry

end FreeScalarWedgeExample

section BorchersArakiZsidoMain

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem araki_zsido_half_sided_modular_translation
    (I : HalfSidedModularInclusion H) :
    ∃! U : StronglyContUnitaryGroup H, IsBorchersTranslation I U := by
  sorry

end BorchersArakiZsidoMain

assert_pure_kernel HalfSidedModularInclusion.dataM
assert_pure_kernel HalfSidedModularInclusion.dataN
assert_pure_kernel HalfSidedModularInclusion.modM
assert_pure_kernel HalfSidedModularInclusion.modN
assert_pure_kernel HalfSidedModularInclusion.IsProper
assert_pure_kernel HasPositiveGenerator
assert_pure_kernel IsBorchersTranslation
assert_pure_kernel unitaryOpEquiv
assert_pure_kernel diagLeftMulVN
assert_pure_kernel nullRightShift
assert_pure_kernel wedgeNullShiftVN
assert_pure_kernel wedgeNullTranslationGroup
assert_pure_kernel wedgeNullShiftInclusion
assert_pure_kernel unitNullWedgeInclusion

end

end PhysProof.Physics.QFT.HalfSidedModularTranslation
