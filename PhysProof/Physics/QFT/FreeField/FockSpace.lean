import Mathlib.Tactic
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Pairing
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.TensorPower.Symmetric
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Util.AssertNoSorry
import PhysProof.Mathlib.PermanentPosSemidef
import PhysProof.Mathlib.IteratedTensor
import PhysProof.Mathlib.HilbertTensorProduct
import PhysProof.Mathlib.SymMapDescent
import PhysProof.Mathlib.LpSeparable
import PhysProof.Axioms.MathLibDebt
import PhysProof.Util.AssertPureKernel

/-! Fock Space — Bosonic/fermionic Fock space, creation/annihilation operators, CCR/CAR. -/

open TensorProduct

universe u

namespace PhysProof

structure HilbertBundle where
  carrier : Type
  instNACG : NormedAddCommGroup carrier
  instIPS : @InnerProductSpace ℂ carrier _ instNACG.toSeminormedAddCommGroup

noncomputable def HilbertBundle.scalarField : HilbertBundle where
  carrier := ℂ
  instNACG := inferInstance
  instIPS := inferInstance

noncomputable def HilbertBundle.tensorLeft (h : Type) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] (B : HilbertBundle) : HilbertBundle where
  carrier := by
    letI := B.instNACG; letI := B.instIPS
    exact h ⊗[ℂ] B.carrier
  instNACG := by
    letI := B.instNACG; letI := B.instIPS; exact inferInstance
  instIPS := by
    letI := B.instNACG; letI := B.instIPS; exact inferInstance

noncomputable def tensorPowerBundle (h : Type) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] : ℕ → HilbertBundle
  | 0 => HilbertBundle.scalarField
  | n + 1 => (tensorPowerBundle h n).tensorLeft h

noncomputable def TensorPowerHilbert (h : Type) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] (n : ℕ) : Type :=
  (tensorPowerBundle h n).carrier

noncomputable instance TensorPowerHilbert.instNormedAddCommGroup
    (h : Type) [NormedAddCommGroup h] [InnerProductSpace ℂ h] (n : ℕ) :
    NormedAddCommGroup (TensorPowerHilbert h n) :=
  (tensorPowerBundle h n).instNACG

noncomputable instance TensorPowerHilbert.instInnerProductSpace
    (h : Type) [NormedAddCommGroup h] [InnerProductSpace ℂ h] (n : ℕ) :
    InnerProductSpace ℂ (TensorPowerHilbert h n) :=
  (tensorPowerBundle h n).instIPS

noncomputable section tph_verify
variable (h : Type) [NormedAddCommGroup h] [InnerProductSpace ℂ h]

example : NormedAddCommGroup (lp (fun n : ℕ => TensorPowerHilbert h n) 2) := inferInstance

example : InnerProductSpace ℂ (lp (fun n : ℕ => TensorPowerHilbert h n) 2) :=
  lp.instInnerProductSpace

end tph_verify

def BosonNParticleSpaceAlg (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    (n : ℕ) : Type u :=
  Sym[ℂ]^n h

private noncomputable def bosonZeroPiTensorToℂ (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] : (⨂[ℂ] (_ : Fin 0), h) →+ ℂ :=
  (PiTensorProduct.isEmptyEquiv (Fin 0) (R := ℂ) (s := fun _ => h)).toAddMonoidHom

private lemma bosonZeroPiTensorToℂ_respects (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] :
    addConGen (SymmetricPower.Rel ℂ (Fin 0) h) ≤ AddCon.ker (bosonZeroPiTensorToℂ h) := by
  apply AddCon.addConGen_le.mpr; intro a b hab
  cases hab with | perm σ g =>
    change bosonZeroPiTensorToℂ h (⨂ₜ[ℂ] i, g i) = bosonZeroPiTensorToℂ h (⨂ₜ[ℂ] i, g (σ i))
    simp [bosonZeroPiTensorToℂ, PiTensorProduct.isEmptyEquiv_apply_tprod]

private noncomputable def symZeroToℂ (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] : BosonNParticleSpaceAlg h 0 → ℂ :=
  AddCon.lift _ (bosonZeroPiTensorToℂ h) (bosonZeroPiTensorToℂ_respects h)

private lemma symZeroToℂ_smul (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    (c : ℂ) (x : Sym[ℂ]^0 h) :
    symZeroToℂ h (c • x) = c * symZeroToℂ h x := by
  induction x using AddCon.induction_on with
  | H a =>
    change symZeroToℂ h ((addConGen (SymmetricPower.Rel ℂ (Fin 0) h)).mk' (c • a)) =
         c * symZeroToℂ h ((addConGen (SymmetricPower.Rel ℂ (Fin 0) h)).mk' a)
    unfold symZeroToℂ; simp only [AddCon.lift_mk']
    change (PiTensorProduct.isEmptyEquiv _) (c • a) = c * (PiTensorProduct.isEmptyEquiv _) a
    rw [map_smul, smul_eq_mul]

private lemma symZeroToℂ_injective (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] :
    Function.Injective (symZeroToℂ h) := by
  intro x y hxy
  induction x using AddCon.induction_on with
  | H a =>
    induction y using AddCon.induction_on with
    | H b =>
      unfold symZeroToℂ at hxy
      change (addConGen (SymmetricPower.Rel ℂ (Fin 0) h)).mk' a =
             (addConGen (SymmetricPower.Rel ℂ (Fin 0) h)).mk' b
      congr 1
      change bosonZeroPiTensorToℂ h a = bosonZeroPiTensorToℂ h b at hxy
      exact (PiTensorProduct.isEmptyEquiv (Fin 0) (R := ℂ) (s := fun _ => h)).injective hxy

private lemma symZeroToℂ_tprod (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] :
    symZeroToℂ h (SymmetricPower.tprod ℂ (ι := Fin 0) (M := h) Fin.elim0) = 1 := by
  unfold symZeroToℂ
  change (addConGen (SymmetricPower.Rel ℂ (Fin 0) h)).lift (bosonZeroPiTensorToℂ h)
    (bosonZeroPiTensorToℂ_respects h)
    ((addConGen (SymmetricPower.Rel ℂ (Fin 0) h)).mk' (PiTensorProduct.tprod ℂ Fin.elim0)) = 1
  rw [AddCon.lift_mk']
  simp [bosonZeroPiTensorToℂ, PiTensorProduct.isEmptyEquiv_apply_tprod]

private noncomputable def bosonZeroInner (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] (x y : Sym[ℂ]^0 h) : ℂ :=
  starRingEnd ℂ (symZeroToℂ h x) * symZeroToℂ h y

private noncomputable def bosonGramPerm (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (f g : Fin n → h) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i, @inner ℂ h _ (f i) (g (σ i))

private lemma bosonGramPerm_perm_left (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (τ : Equiv.Perm (Fin n)) (f g : Fin n → h) :
    bosonGramPerm h (f ∘ τ) g = bosonGramPerm h f g := by
  simp only [bosonGramPerm, Function.comp_apply]
  have key : ∀ σ : Equiv.Perm (Fin n),
      (∏ i : Fin n, @inner ℂ h _ (f (τ i)) (g (σ i))) =
      ∏ j : Fin n, @inner ℂ h _ (f j) (g (σ (τ⁻¹ j))) := by
    intro σ; apply Fintype.prod_equiv τ; intro i; simp
  simp_rw [key]
  conv_lhs => arg 2; ext σ; arg 2; ext j
              rw [show σ (τ⁻¹ j) = (σ * τ⁻¹) j from (Equiv.Perm.mul_apply σ τ⁻¹ j).symm]
  exact Equiv.sum_comp (Equiv.mulRight τ⁻¹)
    (fun σ' => ∏ j : Fin n, @inner ℂ h _ (f j) (g (σ' j)))

private lemma bosonGramPerm_perm_right (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (τ : Equiv.Perm (Fin n)) (f g : Fin n → h) :
    bosonGramPerm h f (g ∘ τ) = bosonGramPerm h f g := by
  simp only [bosonGramPerm, Function.comp_apply]
  conv_lhs => arg 2; ext σ; arg 2; ext i
              rw [show τ (σ i) = (τ * σ) i from (Equiv.Perm.mul_apply τ σ i).symm]
  exact Equiv.sum_comp (Equiv.mulLeft τ)
    (fun σ' => ∏ i : Fin n, @inner ℂ h _ (f i) (g (σ' i)))

private lemma bosonGramPerm_abs_le (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (f g : Fin n → h) :
    ‖bosonGramPerm h f g‖ ≤ (n.factorial : ℝ) * (∏ i, ‖f i‖) * (∏ i, ‖g i‖) := by
  have hSummand : ∀ σ : Equiv.Perm (Fin n),
      ‖∏ i, @inner ℂ h _ (f i) (g (σ i))‖ ≤ (∏ i, ‖f i‖) * (∏ i, ‖g i‖) := by
    intro σ
    calc ‖∏ i, @inner ℂ h _ (f i) (g (σ i))‖
        = ∏ i, ‖@inner ℂ h _ (f i) (g (σ i))‖ := norm_prod _ _
      _ ≤ ∏ i, ‖f i‖ * ‖g (σ i)‖ :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            (fun _ _ => norm_inner_le_norm _ _)
      _ = (∏ i, ‖f i‖) * (∏ i, ‖g (σ i)‖) := Finset.prod_mul_distrib
      _ = (∏ i, ‖f i‖) * (∏ i, ‖g i‖) := by
          congr 1
          exact Fintype.prod_equiv σ (fun i => ‖g (σ i)‖) (fun i => ‖g i‖)
            (fun _ => rfl)
  calc ‖bosonGramPerm h f g‖
      = ‖∑ σ : Equiv.Perm (Fin n), ∏ i, @inner ℂ h _ (f i) (g (σ i))‖ := rfl
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ‖∏ i, @inner ℂ h _ (f i) (g (σ i))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (∏ i, ‖f i‖) * (∏ i, ‖g i‖) :=
        Finset.sum_le_sum (fun σ _ => hSummand σ)
    _ = (n.factorial : ℝ) * (∏ i, ‖f i‖) * (∏ i, ‖g i‖) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
        ring

private noncomputable def bosonGramMultilinear_right (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (f : Fin n → h) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => h) ℂ where
  toFun g := bosonGramPerm h f g
  map_update_add' g k x y := by
    simp only [bosonGramPerm]
    simp_rw [Finset.sum_add_distrib.symm]
    congr 1; ext σ
    have key : ∀ v, (∏ i, @inner ℂ h _ (f i) (Function.update g k v (σ i))) =
        @inner ℂ h _ (f (σ⁻¹ k)) v *
        ∏ i ∈ Finset.univ.erase (σ⁻¹ k),
          @inner ℂ h _ (f i) (g (σ i)) := by
      intro v
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (σ⁻¹ k))]
      congr 1
      · simp [Function.update_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      · apply Finset.prod_congr rfl; intro i hi
        simp only [Finset.mem_erase] at hi
        have : σ i ≠ k := by
          intro heq; exact hi.1 (σ.injective (by
            rw [heq]; simp [Equiv.Perm.inv_def]))
        simp [Function.update_apply, this]
    rw [key (x + y), key x, key y]
    rw [inner_add_right, add_mul]
  map_update_smul' g k c x := by
    simp only [bosonGramPerm, RingHom.id_apply]
    simp_rw [Finset.smul_sum]
    congr 1; ext σ
    have key : ∀ v, (∏ i, @inner ℂ h _ (f i) (Function.update g k v (σ i))) =
        @inner ℂ h _ (f (σ⁻¹ k)) v *
        ∏ i ∈ Finset.univ.erase (σ⁻¹ k),
          @inner ℂ h _ (f i) (g (σ i)) := by
      intro v
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (σ⁻¹ k))]
      congr 1
      · simp [Function.update_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      · apply Finset.prod_congr rfl; intro i hi
        simp only [Finset.mem_erase] at hi
        have : σ i ≠ k := by
          intro heq; exact hi.1 (σ.injective (by
            rw [heq]; simp [Equiv.Perm.inv_def]))
        simp [Function.update_apply, this]
    rw [key (c • x), key x]
    rw [inner_smul_right, smul_eq_mul, mul_assoc]

private noncomputable def bosonGramOnPiTensor_right (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (f : Fin n → h) :
    (⨂[ℂ] (_ : Fin n), h) →ₗ[ℂ] ℂ :=
  PiTensorProduct.lift (bosonGramMultilinear_right h f)

private lemma bosonGramOnPiTensor_right_respects_sym (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (f : Fin n → h) :
    addConGen (SymmetricPower.Rel ℂ (Fin n) h) ≤
    AddCon.ker (bosonGramOnPiTensor_right h f).toAddMonoidHom := by
  apply AddCon.addConGen_le.mpr
  intro a b hab
  cases hab with
  | perm σ g =>
    show (bosonGramOnPiTensor_right h f) (⨂ₜ[ℂ] i, g i) =
         (bosonGramOnPiTensor_right h f) (⨂ₜ[ℂ] i, g (σ i))
    simp only [bosonGramOnPiTensor_right, PiTensorProduct.lift.tprod,
               bosonGramMultilinear_right, MultilinearMap.coe_mk]
    exact (bosonGramPerm_perm_right h σ f g).symm

private noncomputable def bosonGramSym_right_of_tprod (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (f : Fin n → h) :
    Sym[ℂ]^n h →+ ℂ :=
  AddCon.lift _ (bosonGramOnPiTensor_right h f).toAddMonoidHom
    (bosonGramOnPiTensor_right_respects_sym h f)

private lemma bosonGramSym_right_of_tprod_apply (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (f g : Fin n → h) :
    bosonGramSym_right_of_tprod h f (SymmetricPower.tprod ℂ g) = bosonGramPerm h f g := by
  change (AddCon.lift _ (bosonGramOnPiTensor_right h f).toAddMonoidHom
    (bosonGramOnPiTensor_right_respects_sym h f))
    ((addConGen (SymmetricPower.Rel ℂ (Fin n) h)).mk' (PiTensorProduct.tprod ℂ g)) =
    bosonGramPerm h f g
  rw [AddCon.lift_mk']
  simp only [LinearMap.toAddMonoidHom_coe, bosonGramOnPiTensor_right,
             PiTensorProduct.lift.tprod, bosonGramMultilinear_right, MultilinearMap.coe_mk]

private lemma bosonGramPerm_conj (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (f g : Fin n → h) :
    starRingEnd ℂ (bosonGramPerm h f g) = bosonGramPerm h g f := by
  simp only [bosonGramPerm, map_sum, map_prod]
  simp_rw [inner_conj_symm]
  conv_lhs => arg 2; ext σ; rw [Fintype.prod_equiv σ (fun i => @inner ℂ h _ (g (σ i)) (f i))
    (fun j => @inner ℂ h _ (g j) (f (σ⁻¹ j))) (fun i => by simp)]
  exact Fintype.sum_bijective Inv.inv inv_bijective _ _ (fun σ => by simp)

private lemma gramPerm_first_arg_factor (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (f : Fin n → h) (g : Fin n → h) (i : Fin n) (v : h)
    (σ : Equiv.Perm (Fin n)) :
    (∏ j, @inner ℂ h _ (Function.update f i v j) (g (σ j))) =
    @inner ℂ h _ v (g (σ i)) *
    ∏ j ∈ Finset.univ.erase i, @inner ℂ h _ (f j) (g (σ j)) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp [Function.update_apply]
  · apply Finset.prod_congr rfl; intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [Function.update_apply, hji]

private lemma bosonGramPerm_first_arg_add (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (f g : Fin n → h) (i : Fin n) (m₁ m₂ : h) :
    bosonGramPerm h (Function.update f i (m₁ + m₂)) g =
    bosonGramPerm h (Function.update f i m₁) g +
    bosonGramPerm h (Function.update f i m₂) g := by
  simp only [bosonGramPerm, ← Finset.sum_add_distrib]
  congr 1; ext σ
  rw [gramPerm_first_arg_factor h f g i (m₁ + m₂) σ,
      gramPerm_first_arg_factor h f g i m₁ σ,
      gramPerm_first_arg_factor h f g i m₂ σ,
      inner_add_left, add_mul]

private lemma bosonGramPerm_first_arg_smul (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (f g : Fin n → h) (i : Fin n) (r : ℂ) (v : h) :
    bosonGramPerm h (Function.update f i (r • v)) g =
    starRingEnd ℂ r * bosonGramPerm h (Function.update f i v) g := by
  simp only [bosonGramPerm, Finset.mul_sum]
  congr 1; ext σ
  rw [gramPerm_first_arg_factor h f g i (r • v) σ,
      gramPerm_first_arg_factor h f g i v σ,
      inner_smul_left, mul_assoc]

private lemma bosonGramMultilinear_right_first_arg_add (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (f : Fin n → h) (i : Fin n) (m₁ m₂ : h) :
    bosonGramMultilinear_right h (Function.update f i (m₁ + m₂)) =
    bosonGramMultilinear_right h (Function.update f i m₁) +
    bosonGramMultilinear_right h (Function.update f i m₂) := by
  ext g
  simp only [bosonGramMultilinear_right, MultilinearMap.coe_mk, MultilinearMap.add_apply]
  exact bosonGramPerm_first_arg_add h f g i m₁ m₂

private lemma bosonGramMultilinear_right_first_arg_smul (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (f : Fin n → h) (i : Fin n) (r : ℂ) (v : h) :
    bosonGramMultilinear_right h (Function.update f i (r • v)) =
    starRingEnd ℂ r • bosonGramMultilinear_right h (Function.update f i v) := by
  ext g
  simp only [bosonGramMultilinear_right, MultilinearMap.coe_mk, MultilinearMap.smul_apply,
             smul_eq_mul]
  exact bosonGramPerm_first_arg_smul h f g i r v

private lemma bosonGramMultilinear_right_first_arg_zero (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (f : Fin n → h) (i : Fin n) :
    bosonGramMultilinear_right h (Function.update f i 0) = 0 := by
  ext g
  simp only [bosonGramMultilinear_right, MultilinearMap.coe_mk, MultilinearMap.zero_apply,
             bosonGramPerm]
  apply Finset.sum_eq_zero; intro σ _
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [Function.update_apply, inner_zero_left]

theorem permSum_cons_laplace {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Fin (n + 1) → Fin (n + 1) → R) :
    ∑ σ : Equiv.Perm (Fin (n + 1)), ∏ i, A i (σ i) =
      ∑ j : Fin (n + 1), A 0 j *
        ∑ τ : Equiv.Perm (Fin n), ∏ i : Fin n, A i.succ (j.succAbove (τ i)) := by
  rw [Finset.univ_perm_fin_succ, Finset.sum_map, ← Finset.univ_product_univ,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.toEmbedding_apply, Fin.prod_univ_succ,
    Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
    Finset.mul_sum]
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · simp
  · simp only [← Fin.succAbove_cycleRange]
    exact Equiv.sum_comp (Equiv.mulLeft (Fin.cycleRange j'))
      (fun τ : Equiv.Perm (Fin n) =>
        A 0 j'.succ * ∏ i : Fin n, A i.succ (j'.succ.succAbove (τ i)))

private theorem bosonGramPerm_cons_laplace (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (f : h) (g : Fin n → h) (k : Fin (n + 1) → h) :
    bosonGramPerm h (Fin.cons f g) k =
      ∑ j : Fin (n + 1), @inner ℂ h _ f (k j) *
        bosonGramPerm h g (fun i => k (j.succAbove i)) := by
  unfold bosonGramPerm
  rw [permSum_cons_laplace
    (fun i j => @inner ℂ h _ ((Fin.cons f g : Fin (n + 1) → h) i) (k j))]
  simp only [Fin.cons_zero, Fin.cons_succ]

private noncomputable def conjGramOnPiTensor_left (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (y : Sym[ℂ]^n h) :
    (⨂[ℂ] (_ : Fin n), h) →+ ℂ :=
  PiTensorProduct.liftAddHom
    (fun p => starRingEnd ℂ p.1 * bosonGramSym_right_of_tprod h p.2 y)
    (fun r f i hi => by
      simp only
      have hupd : f = Function.update f i 0 := by
        rw [Function.update_eq_self_iff.mpr hi.symm]
      rw [hupd]
      suffices hzero : bosonGramSym_right_of_tprod h (Function.update f i 0) y = 0 by
        rw [hzero, mul_zero]
      refine AddCon.induction_on y (fun a => ?_)
      change (bosonGramOnPiTensor_right h (Function.update f i 0)) a = 0
      rw [bosonGramOnPiTensor_right, bosonGramMultilinear_right_first_arg_zero,
          map_zero, LinearMap.zero_apply])
    (fun f => by simp [map_zero])
    (fun r f i m₁ m₂ => by
      simp only
      rw [← mul_add]
      congr 1
      symm
      refine AddCon.induction_on y (fun a => ?_)
      change (bosonGramOnPiTensor_right h (Function.update f i (m₁ + m₂))) a =
          (bosonGramOnPiTensor_right h (Function.update f i m₁)) a +
          (bosonGramOnPiTensor_right h (Function.update f i m₂)) a
      refine a.induction_on (fun c g => ?_) (fun x₁ x₂ ih₁ ih₂ => ?_)
      ·
        simp only [bosonGramOnPiTensor_right, PiTensorProduct.lift.tprod,
                    bosonGramMultilinear_right, MultilinearMap.coe_mk,
                    map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_add]
        congr 1
        simp only [bosonGramPerm, ← Finset.sum_add_distrib]
        congr 1; ext σ
        conv_lhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        conv_rhs =>
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          arg 2; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        simp only [Function.update_self]
        have hprod : ∀ v, ∏ j ∈ Finset.univ.erase i,
            @inner ℂ h _ (Function.update f i v j) (g (σ j)) =
            ∏ j ∈ Finset.univ.erase i, @inner ℂ h _ (f j) (g (σ j)) := by
          intro v; apply Finset.prod_congr rfl; intro j hj
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hprod, hprod, hprod, inner_add_left, add_mul]
      ·
        simp only [map_add, LinearMap.add_apply] at ih₁ ih₂ ⊢
        rw [ih₁, ih₂]; ring)
    (fun r r' f => by simp [map_add, add_mul])
    (fun r f i r' => by
      simp only
      suffices hsmul : bosonGramSym_right_of_tprod h (Function.update f i (r' • f i)) y =
          starRingEnd ℂ r' * bosonGramSym_right_of_tprod h f y by
        rw [hsmul, map_mul]; ring
      refine AddCon.induction_on y (fun a => ?_)
      change (bosonGramOnPiTensor_right h (Function.update f i (r' • f i))) a =
          starRingEnd ℂ r' * (bosonGramOnPiTensor_right h f) a
      refine a.induction_on (fun c g => ?_) (fun x₁ x₂ ih₁ ih₂ => ?_)
      · simp only [bosonGramOnPiTensor_right, PiTensorProduct.lift.tprod,
                    bosonGramMultilinear_right, MultilinearMap.coe_mk,
                    map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [← mul_assoc, mul_comm (starRingEnd ℂ r') c, mul_assoc]
        congr 1
        simp only [bosonGramPerm, Finset.mul_sum]
        congr 1; ext σ
        conv_lhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        simp only [Function.update_self]
        have hprod : ∀ v, ∏ j ∈ Finset.univ.erase i,
            @inner ℂ h _ (Function.update f i v j) (g (σ j)) =
            ∏ j ∈ Finset.univ.erase i, @inner ℂ h _ (f j) (g (σ j)) := by
          intro v; apply Finset.prod_congr rfl; intro j hj
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        simp only [hprod]
        rw [inner_smul_left, mul_assoc]
      · simp only [map_add, LinearMap.smul_apply, smul_eq_mul, LinearMap.add_apply] at ih₁ ih₂ ⊢
        rw [mul_add]; congr 1 <;> assumption)

private lemma conjGramOnPiTensor_left_tprod (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (y : Sym[ℂ]^n h) (f : Fin n → h) :
    conjGramOnPiTensor_left h y (PiTensorProduct.tprod ℂ f) =
    bosonGramSym_right_of_tprod h f y := by
  change starRingEnd ℂ 1 * bosonGramSym_right_of_tprod h f y =
    bosonGramSym_right_of_tprod h f y
  simp [map_one]

private lemma conjGramOnPiTensor_left_respects_sym (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (y : Sym[ℂ]^n h) :
    addConGen (SymmetricPower.Rel ℂ (Fin n) h) ≤
    AddCon.ker (conjGramOnPiTensor_left h y) := by
  apply AddCon.addConGen_le.mpr
  intro a b hab
  cases hab with
  | perm σ g =>
    show conjGramOnPiTensor_left h y (⨂ₜ[ℂ] j, g j) =
         conjGramOnPiTensor_left h y (⨂ₜ[ℂ] j, g (σ j))
    rw [conjGramOnPiTensor_left_tprod, conjGramOnPiTensor_left_tprod]
    refine AddCon.induction_on y (fun a => ?_)
    simp only [bosonGramSym_right_of_tprod, AddCon.lift_mk', LinearMap.toAddMonoidHom_coe,
               Function.comp_def]
    have hmulti : bosonGramMultilinear_right h (fun j => g (σ j)) =
        bosonGramMultilinear_right h g := by
      ext p
      simp only [bosonGramMultilinear_right, MultilinearMap.coe_mk]
      exact bosonGramPerm_perm_left h σ g p
    simp only [bosonGramOnPiTensor_right, hmulti]

private noncomputable def conjGramOnSym_left (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (y : Sym[ℂ]^n h) :
    Sym[ℂ]^n h →+ ℂ :=
  AddCon.lift _ (conjGramOnPiTensor_left h y)
    (conjGramOnPiTensor_left_respects_sym h y)

private lemma bosonGramSym_right_of_tprod_mk_smul_tprod (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (f g : Fin n → h) (c : ℂ) :
    bosonGramSym_right_of_tprod h f
      ((addConGen (SymmetricPower.Rel ℂ (Fin n) h)).mk' (c • PiTensorProduct.tprod ℂ g)) =
    c * bosonGramPerm h f g := by
  change (AddCon.lift _ (bosonGramOnPiTensor_right h f).toAddMonoidHom
    (bosonGramOnPiTensor_right_respects_sym h f))
    ((addConGen (SymmetricPower.Rel ℂ (Fin n) h)).mk' (c • PiTensorProduct.tprod ℂ g)) =
    c * bosonGramPerm h f g
  rw [AddCon.lift_mk']
  simp only [LinearMap.toAddMonoidHom_coe, map_smul, LinearMap.smul_apply, smul_eq_mul,
             bosonGramOnPiTensor_right, PiTensorProduct.lift.tprod,
             bosonGramMultilinear_right, MultilinearMap.coe_mk]

private lemma conjGramOnPiTensor_left_smul (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (y : Sym[ℂ]^n h) (r : ℂ)
    (a : ⨂[ℂ] (_ : Fin n), h) :
    conjGramOnPiTensor_left h y (r • a) =
    starRingEnd ℂ r * conjGramOnPiTensor_left h y a := by
  refine a.induction_on' (fun {c f} => ?_) (fun {x₁ x₂} ih₁ ih₂ => ?_)
  ·
    change starRingEnd ℂ (r * c) * bosonGramSym_right_of_tprod h f y =
      starRingEnd ℂ r * (starRingEnd ℂ c * bosonGramSym_right_of_tprod h f y)
    rw [map_mul, mul_assoc]
  ·
    simp only [smul_add, map_add, ih₁, ih₂, mul_add]

private lemma conjGramOnSym_left_smul (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (y : Sym[ℂ]^n h) (r : ℂ)
    (x : Sym[ℂ]^n h) :
    conjGramOnSym_left h y (r • x) =
    starRingEnd ℂ r * conjGramOnSym_left h y x := by
  induction x using AddCon.induction_on with
  | H a =>
    change conjGramOnPiTensor_left h y (r • a) =
      starRingEnd ℂ r * conjGramOnPiTensor_left h y a
    exact conjGramOnPiTensor_left_smul h y r a

private lemma conjGramOnPiTensor_left_add_right (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (y₁ y₂ : Sym[ℂ]^n h) (a : ⨂[ℂ] (_ : Fin n), h) :
    conjGramOnPiTensor_left h (y₁ + y₂) a =
    conjGramOnPiTensor_left h y₁ a + conjGramOnPiTensor_left h y₂ a := by
  refine a.induction_on' (fun {c f} => ?_) (fun {x₁ x₂} ih₁ ih₂ => ?_)
  ·
    change starRingEnd ℂ c * bosonGramSym_right_of_tprod h f (y₁ + y₂) =
      starRingEnd ℂ c * bosonGramSym_right_of_tprod h f y₁ +
      starRingEnd ℂ c * bosonGramSym_right_of_tprod h f y₂
    rw [map_add (bosonGramSym_right_of_tprod h f), mul_add]
  ·
    rw [map_add, map_add, map_add, ih₁, ih₂, add_add_add_comm]

set_option backward.isDefEq.respectTransparency false in
private lemma conjGramOnSym_left_conj_symm (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (x y : Sym[ℂ]^n h) :
    starRingEnd ℂ (conjGramOnSym_left h x y) = conjGramOnSym_left h y x := by
  induction x using AddCon.induction_on with
  | H a =>
    induction y using AddCon.induction_on with
    | H b =>
      change starRingEnd ℂ (conjGramOnPiTensor_left h ((addConGen _).mk' a) b) =
        conjGramOnPiTensor_left h ((addConGen _).mk' b) a
      refine b.induction_on' (fun {d g} => ?_) (fun {b₁ b₂} ihb₁ ihb₂ => ?_)
      ·
        refine a.induction_on' (fun {c f} => ?_) (fun {a₁ a₂} iha₁ iha₂ => ?_)
        ·
          rw [PiTensorProduct.tprodCoeff_eq_smul_tprod,
              PiTensorProduct.tprodCoeff_eq_smul_tprod]
          rw [conjGramOnPiTensor_left_smul, conjGramOnPiTensor_left_tprod]
          rw [conjGramOnPiTensor_left_smul, conjGramOnPiTensor_left_tprod]
          rw [bosonGramSym_right_of_tprod_mk_smul_tprod h g f c]
          rw [bosonGramSym_right_of_tprod_mk_smul_tprod h f g d]
          rw [map_mul, map_mul, RCLike.conj_conj, bosonGramPerm_conj h g f]
          ring
        ·
          have lhs_eq : conjGramOnPiTensor_left h
              (((addConGen (SymmetricPower.Rel ℂ (Fin n) h)).mk' : _ →+ _) (a₁ + a₂))
              (PiTensorProduct.tprodCoeff ℂ d g) =
              conjGramOnPiTensor_left h ((addConGen _).mk' a₁) (PiTensorProduct.tprodCoeff ℂ d g) +
              conjGramOnPiTensor_left h ((addConGen _).mk' a₂) (PiTensorProduct.tprodCoeff ℂ d g) := by
            rw [map_add ((addConGen _).mk' : _ →+ _)]
            exact conjGramOnPiTensor_left_add_right h _ _ _
          rw [lhs_eq, map_add (starRingEnd ℂ), iha₁, iha₂]
          exact (map_add (conjGramOnPiTensor_left h _) a₁ a₂).symm
      ·
        have rhs_eq : conjGramOnPiTensor_left h
            (((addConGen (SymmetricPower.Rel ℂ (Fin n) h)).mk' : _ →+ _) (b₁ + b₂)) a =
            conjGramOnPiTensor_left h ((addConGen _).mk' b₁) a +
            conjGramOnPiTensor_left h ((addConGen _).mk' b₂) a := by
          rw [map_add ((addConGen _).mk' : _ →+ _)]
          exact conjGramOnPiTensor_left_add_right h _ _ _
        rw [map_add (conjGramOnPiTensor_left h ((addConGen _).mk' a)),
            map_add (starRingEnd ℂ), ihb₁, ihb₂, rhs_eq]

private noncomputable def bosonSymInner (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} : Sym[ℂ]^n h → Sym[ℂ]^n h → ℂ :=
  fun x y => conjGramOnSym_left h y x

private noncomputable def bosonSectorInner (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] (n : ℕ) :
    BosonNParticleSpaceAlg h n → BosonNParticleSpaceAlg h n → ℂ :=
  Nat.rec (motive := fun k => BosonNParticleSpaceAlg h k → BosonNParticleSpaceAlg h k → ℂ)
    (bosonZeroInner h)
    (fun k _ => bosonSymInner h)
    n

private noncomputable def bosonZeroCore (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] :
    @InnerProductSpace.Core ℂ (BosonNParticleSpaceAlg h 0) _
      (AddCon.addCommGroup (addConGen (SymmetricPower.Rel ℂ (Fin 0) h)))
      (@SymmetricPower.module ℂ (Fin 0) _ h _ _) := by
  letI : AddCommGroup (BosonNParticleSpaceAlg h 0) :=
    AddCon.addCommGroup (addConGen (SymmetricPower.Rel ℂ (Fin 0) h))
  letI : Module ℂ (BosonNParticleSpaceAlg h 0) :=
    @SymmetricPower.module ℂ (Fin 0) _ h _ _
  exact {
    inner := bosonZeroInner h
    conj_inner_symm := fun x y => by
      change starRingEnd ℂ (bosonZeroInner h y x) = bosonZeroInner h x y
      unfold bosonZeroInner; simp [map_mul, mul_comm]
    re_inner_nonneg := fun x => by
      change 0 ≤ RCLike.re (bosonZeroInner h x x)
      unfold bosonZeroInner; rw [mul_comm, RCLike.mul_conj]
      exact_mod_cast sq_nonneg ‖symZeroToℂ h x‖
    definite := fun x hx => by
      change bosonZeroInner h x x = 0 at hx
      unfold bosonZeroInner at hx
      rw [mul_comm] at hx; rw [RCLike.mul_conj] at hx
      have h_norm : ‖symZeroToℂ h x‖ = 0 := by
        have h_cast : (‖symZeroToℂ h x‖ : ℂ) ^ 2 = 0 := hx
        rw [← Complex.ofReal_pow] at h_cast
        have h_real := Complex.ofReal_eq_zero.mp h_cast
        exact pow_eq_zero_iff (n := 2) (by omega) |>.mp h_real
      have h_zero : symZeroToℂ h x = 0 := norm_eq_zero.mp h_norm
      exact symZeroToℂ_injective h (by rw [h_zero]; exact (map_zero _).symm)
    add_left := fun x y z => by
      change bosonZeroInner h (x + y) z = bosonZeroInner h x z + bosonZeroInner h y z
      unfold bosonZeroInner
      have : symZeroToℂ h (x + y) = symZeroToℂ h x + symZeroToℂ h y := map_add _ x y
      rw [this, map_add, add_mul]
    smul_left := fun x y r => by
      change bosonZeroInner h (r • x) y = starRingEnd ℂ r * bosonZeroInner h x y
      unfold bosonZeroInner
      conv_lhs => rw [show symZeroToℂ h (r • x) = r * symZeroToℂ h x from symZeroToℂ_smul h r x]
      rw [map_mul, mul_assoc]
  }

open scoped ComplexOrder in
private lemma bosonGramPerm_self_re_nonneg (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (f : Fin n → h) :
    0 ≤ Complex.re (bosonGramPerm h f f) := by
  have hgram : bosonGramPerm h f f = Matrix.permanent (Matrix.gram ℂ f) := by
    rw [← Matrix.permanent_transpose]
    simp only [bosonGramPerm, Matrix.permanent, Matrix.transpose_apply,
      Matrix.gram_apply]
  rw [hgram]
  have hPSD : (Matrix.gram ℂ f).PosSemidef := Matrix.posSemidef_gram ℂ f
  have hperm : 0 ≤ Matrix.permanent (Matrix.gram ℂ f) :=
    Matrix.permanent_nonneg_of_posSemidef hPSD
  exact (Complex.le_def.mp hperm).1

private example (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    (n : ℕ) (a : ⨂[ℂ] (_ : Fin n), h) :
    0 ≤ RCLike.re (inner ℂ (PhysProof.symMap ℂ h n a) (PhysProof.symMap ℂ h n a)) :=
  inner_self_nonneg

set_option backward.isDefEq.respectTransparency false in
private theorem conjGramOnPiTensor_left_eq_inv_card_inner_symMap
    (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] {n : ℕ}
    (a b : ⨂[ℂ] (_ : Fin n), h) :
    conjGramOnPiTensor_left h ((addConGen (SymmetricPower.Rel ℂ (Fin n) h)).mk' a) b
    = (Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ *
      inner ℂ (PhysProof.symMap ℂ h n b) (PhysProof.symMap ℂ h n a) := by
  refine a.induction_on' (fun {c f} => ?_) (fun {a1 a2} iha1 iha2 => ?_)
  ·
    refine b.induction_on' (fun {d g} => ?_) (fun {b1 b2} ihb1 ihb2 => ?_)
    ·
      rw [show (PiTensorProduct.tprodCoeff ℂ c f : ⨂[ℂ] (_ : Fin n), h) =
            c • PiTensorProduct.tprod ℂ f from
            PiTensorProduct.tprodCoeff_eq_smul_tprod c f,
          show (PiTensorProduct.tprodCoeff ℂ d g : ⨂[ℂ] (_ : Fin n), h) =
            d • PiTensorProduct.tprod ℂ g from
            PiTensorProduct.tprodCoeff_eq_smul_tprod d g]
      rw [conjGramOnPiTensor_left_smul, conjGramOnPiTensor_left_tprod,
          bosonGramSym_right_of_tprod_mk_smul_tprod]
      rw [map_smul, map_smul, PhysProof.symMap_tprod, PhysProof.symMap_tprod]
      rw [inner_smul_left, inner_smul_right, PhysProof.inner_symTensor_symTensor]
      simp only [starRingEnd_apply, bosonGramPerm]
      have hN : (Fintype.card (Equiv.Perm (Fin n)) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.pos_iff_ne_zero.mp Fintype.card_pos
      field_simp
    ·
      rw [map_add, ihb1, ihb2, ← mul_add, ← inner_add_left, ← map_add]
  ·
    have hmk : ((addConGen (SymmetricPower.Rel ℂ (Fin n) h)).mk' (a1 + a2) : Sym[ℂ]^n h) =
         ((addConGen (SymmetricPower.Rel ℂ (Fin n) h)).mk' a1) +
         ((addConGen (SymmetricPower.Rel ℂ (Fin n) h)).mk' a2) :=
         (addConGen (SymmetricPower.Rel ℂ (Fin n) h)).mk'.map_add a1 a2
    have hsplit : conjGramOnPiTensor_left h
          ((addConGen (SymmetricPower.Rel ℂ (Fin n) h)).mk' a1 +
           (addConGen (SymmetricPower.Rel ℂ (Fin n) h)).mk' a2) b =
        conjGramOnPiTensor_left h ((addConGen (SymmetricPower.Rel ℂ (Fin n) h)).mk' a1) b +
        conjGramOnPiTensor_left h ((addConGen (SymmetricPower.Rel ℂ (Fin n) h)).mk' a2) b :=
      conjGramOnPiTensor_left_add_right h _ _ b
    calc conjGramOnPiTensor_left h
           ((addConGen (SymmetricPower.Rel ℂ (Fin n) h)).mk' (a1 + a2)) b
        = conjGramOnPiTensor_left h
             ((addConGen (SymmetricPower.Rel ℂ (Fin n) h)).mk' a1 +
              (addConGen (SymmetricPower.Rel ℂ (Fin n) h)).mk' a2) b := by rw [hmk]
      _ = conjGramOnPiTensor_left h ((addConGen (SymmetricPower.Rel ℂ (Fin n) h)).mk' a1) b +
          conjGramOnPiTensor_left h ((addConGen (SymmetricPower.Rel ℂ (Fin n) h)).mk' a2) b :=
            hsplit
      _ = (Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ *
            inner ℂ (PhysProof.symMap ℂ h n b) (PhysProof.symMap ℂ h n a1) +
          (Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ *
            inner ℂ (PhysProof.symMap ℂ h n b) (PhysProof.symMap ℂ h n a2) := by
            rw [iha1, iha2]
      _ = (Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ *
            inner ℂ (PhysProof.symMap ℂ h n b)
              (PhysProof.symMap ℂ h n a1 + PhysProof.symMap ℂ h n a2) := by
            rw [← mul_add, ← inner_add_right]
      _ = (Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ *
            inner ℂ (PhysProof.symMap ℂ h n b) (PhysProof.symMap ℂ h n (a1 + a2)) := by
            rw [← map_add]

private lemma bosonSym_re_inner_nonneg (h : Type u)
    [NormedAddCommGroup h] [InnerProductSpace ℂ h] {k : ℕ}
    (x : Sym[ℂ]^(k + 1) h) :
    0 ≤ RCLike.re (conjGramOnSym_left h x x) := by
  refine AddCon.induction_on x (fun a => ?_)
  change 0 ≤ RCLike.re (conjGramOnPiTensor_left h
    ((addConGen (SymmetricPower.Rel ℂ (Fin (k + 1)) h)).mk' a) a)
  rw [conjGramOnPiTensor_left_eq_inv_card_inner_symMap]
  set N : ℕ := Fintype.card (Equiv.Perm (Fin (k + 1)))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Fintype.card_pos
  set Z : ℂ := inner ℂ (PhysProof.symMap ℂ h (k + 1) a) (PhysProof.symMap ℂ h (k + 1) a)
  have hZ_nonneg : 0 ≤ RCLike.re Z := inner_self_nonneg
  have hN_re : RCLike.re (((N : ℂ))⁻¹ * Z) = (N : ℝ)⁻¹ * RCLike.re Z := by
    have hinvN_im : (((N : ℂ))⁻¹).im = 0 := by
      rw [show ((N : ℂ))⁻¹ = ((N : ℝ) : ℂ)⁻¹ from by push_cast; rfl]
      rw [show (((N : ℝ) : ℂ))⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) from by push_cast; ring]
      exact Complex.ofReal_im _
    have hinvN_re : (((N : ℂ))⁻¹).re = (N : ℝ)⁻¹ := by
      rw [show ((N : ℂ))⁻¹ = ((N : ℝ) : ℂ)⁻¹ from by push_cast; rfl]
      rw [show (((N : ℝ) : ℂ))⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) from by push_cast; ring]
      exact Complex.ofReal_re _
    simp [Complex.mul_re, hinvN_re, hinvN_im]
  rw [hN_re]
  exact mul_nonneg (inv_nonneg.mpr hN_pos.le) hZ_nonneg

private lemma bosonSym_definite (h : Type u)
    [NormedAddCommGroup h] [InnerProductSpace ℂ h] {k : ℕ}
    (x : Sym[ℂ]^(k + 1) h) :
    conjGramOnSym_left h x x = 0 → x = 0 := by
  refine AddCon.induction_on x (fun a => ?_)
  intro hx
  change conjGramOnPiTensor_left h
    ((addConGen (SymmetricPower.Rel ℂ (Fin (k + 1)) h)).mk' a) a = 0 at hx
  rw [conjGramOnPiTensor_left_eq_inv_card_inner_symMap] at hx
  have hN_ne : (Fintype.card (Equiv.Perm (Fin (k + 1))) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.pos_iff_ne_zero.mp Fintype.card_pos
  have h_inv_ne : ((Fintype.card (Equiv.Perm (Fin (k + 1))) : ℂ))⁻¹ ≠ 0 :=
    inv_ne_zero hN_ne
  have h_inner : inner ℂ
      (PhysProof.symMap ℂ h (k + 1) a)
      (PhysProof.symMap ℂ h (k + 1) a) = 0 := by
    rcases mul_eq_zero.mp hx with h | h
    · exact absurd h h_inv_ne
    · exact h
  have h_symMap : PhysProof.symMap ℂ h (k + 1) a = 0 :=
    inner_self_eq_zero.mp h_inner
  exact PhysProof.symMap_descent_injective_addCon h (k + 1) a h_symMap

private noncomputable def bosonSectorCore (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] (n : ℕ) :
    @InnerProductSpace.Core ℂ (BosonNParticleSpaceAlg h n) _
      (AddCon.addCommGroup (addConGen (SymmetricPower.Rel ℂ (Fin n) h)))
      (@SymmetricPower.module ℂ (Fin n) _ h _ _) :=
  Nat.rec
    (motive := fun k =>
      @InnerProductSpace.Core ℂ (BosonNParticleSpaceAlg h k) _
        (AddCon.addCommGroup (addConGen (SymmetricPower.Rel ℂ (Fin k) h)))
        (@SymmetricPower.module ℂ (Fin k) _ h _ _))
    (bosonZeroCore h)
    (fun k _ =>
      letI : AddCommGroup (BosonNParticleSpaceAlg h (k + 1)) :=
        AddCon.addCommGroup (addConGen (SymmetricPower.Rel ℂ (Fin (k + 1)) h))
      letI : Module ℂ (BosonNParticleSpaceAlg h (k + 1)) :=
        @SymmetricPower.module ℂ (Fin (k + 1)) _ h _ _
      {
        inner := bosonSectorInner h (k + 1)
        conj_inner_symm := fun x y =>
          conjGramOnSym_left_conj_symm h x y
        re_inner_nonneg := fun x => bosonSym_re_inner_nonneg h x
        definite := fun x => bosonSym_definite h x
        add_left := fun x y z =>
          (conjGramOnSym_left h z).map_add x y
        smul_left := fun x y r =>
          conjGramOnSym_left_smul h y r x
      })
    n

noncomputable instance BosonNParticleSpaceAlg.instNormedAddCommGroup
    (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] (n : ℕ) :
    NormedAddCommGroup (BosonNParticleSpaceAlg h n) :=
  let _acg : AddCommGroup (BosonNParticleSpaceAlg h n) :=
    AddCon.addCommGroup (addConGen (SymmetricPower.Rel ℂ (Fin n) h))
  let _mod : @Module ℂ (BosonNParticleSpaceAlg h n) Complex.instSemiring _acg.toAddCommMonoid :=
    @SymmetricPower.module ℂ (Fin n) _ h _ _
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ (BosonNParticleSpaceAlg h n) _ _acg _mod
    (bosonSectorCore h n)

noncomputable instance BosonNParticleSpaceAlg.instInnerProductSpace
    (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] (n : ℕ) :
    InnerProductSpace ℂ (BosonNParticleSpaceAlg h n) :=
  let _acg : AddCommGroup (BosonNParticleSpaceAlg h n) :=
    AddCon.addCommGroup (addConGen (SymmetricPower.Rel ℂ (Fin n) h))
  let _mod : @Module ℂ (BosonNParticleSpaceAlg h n) Complex.instSemiring _acg.toAddCommMonoid :=
    @SymmetricPower.module ℂ (Fin n) _ h _ _
  @InnerProductSpace.ofCore ℂ (BosonNParticleSpaceAlg h n) _ _acg _mod
    (bosonSectorCore h n).toCore

private lemma BosonNParticleSpaceAlg.inner_succ_eq
    (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] (n : ℕ)
    (x y : BosonNParticleSpaceAlg h (n + 1)) :
    @inner ℂ _ (BosonNParticleSpaceAlg.instInnerProductSpace h (n + 1)).toInner x y =
    bosonSectorInner h (n + 1) x y := rfl

private lemma BosonNParticleSpaceAlg.inner_zero_eq
    (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    (x y : BosonNParticleSpaceAlg h 0) :
    @inner ℂ _ (BosonNParticleSpaceAlg.instInnerProductSpace h 0).toInner x y =
    bosonSectorInner h 0 x y := rfl

private lemma BosonNParticleSpaceAlg.inner_eq
    (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] (n : ℕ)
    (x y : BosonNParticleSpaceAlg h n) :
    @inner ℂ _ (BosonNParticleSpaceAlg.instInnerProductSpace h n).toInner x y =
    bosonSectorInner h n x y := by
  cases n with
  | zero => exact BosonNParticleSpaceAlg.inner_zero_eq h x y
  | succ k => exact BosonNParticleSpaceAlg.inner_succ_eq h k x y

def BosonNParticleSpace (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    (n : ℕ) : Type u :=
  PhysProof.Mathlib.HilbertSymmetricPower (BosonNParticleSpaceAlg h n)

noncomputable instance BosonNParticleSpace.instUniformSpace
    (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] (n : ℕ) :
    UniformSpace (BosonNParticleSpace h n) :=
  inferInstanceAs (UniformSpace (PhysProof.Mathlib.HilbertSymmetricPower _))

noncomputable instance BosonNParticleSpace.instNormedAddCommGroup
    (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] (n : ℕ) :
    NormedAddCommGroup (BosonNParticleSpace h n) :=
  inferInstanceAs (NormedAddCommGroup (PhysProof.Mathlib.HilbertSymmetricPower _))

noncomputable instance BosonNParticleSpace.instInnerProductSpace
    (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] (n : ℕ) :
    InnerProductSpace ℂ (BosonNParticleSpace h n) :=
  inferInstanceAs (InnerProductSpace ℂ (PhysProof.Mathlib.HilbertSymmetricPower _))

noncomputable instance BosonNParticleSpace.instCompleteSpace
    (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] (n : ℕ) :
    CompleteSpace (BosonNParticleSpace h n) :=
  inferInstanceAs (CompleteSpace (PhysProof.Mathlib.HilbertSymmetricPower _))

def FermionNParticleSpaceAlg (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    (n : ℕ) : Type u :=
  ↥(⋀[ℂ]^n h)

private noncomputable def fermionGramDet (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (f g : Fin n → h) : ℂ :=
  Matrix.det (Matrix.of (fun i j => @inner ℂ h _ (f i) (g j)))

private noncomputable def fermionGramAlt (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (f : Fin n → h) :
    h [⋀^Fin n]→ₗ[ℂ] ℂ :=
  (Matrix.detRowAlternating).compLinearMap
    (LinearMap.pi (fun i => innerₛₗ ℂ (f i)))

private lemma fermionGramAlt_apply (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (f g : Fin n → h) :
    fermionGramAlt h f g = fermionGramDet h f g := by
  simp only [fermionGramAlt, fermionGramDet, AlternatingMap.compLinearMap_apply,
             innerₛₗ_apply_apply]
  rw [← Matrix.det_transpose]
  rfl

private noncomputable def fermionGramLin (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (f : Fin n → h) :
    ⋀[ℂ]^n h →ₗ[ℂ] ℂ :=
  exteriorPower.alternatingMapLinearEquiv (fermionGramAlt h f)

private lemma fermionGramLin_ιMulti (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (f g : Fin n → h) :
    fermionGramLin h f (exteriorPower.ιMulti ℂ n g) = fermionGramDet h f g := by
  simp only [fermionGramLin, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  exact fermionGramAlt_apply h f g

private lemma fermionGramDet_conj (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (f g : Fin n → h) :
    starRingEnd ℂ (fermionGramDet h f g) = fermionGramDet h g f := by
  simp only [fermionGramDet]
  change star (Matrix.det _) = Matrix.det _
  rw [← Matrix.det_conjTranspose]
  congr 1
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.of_apply, inner_conj_symm]

private def FermionConjTarget (W : Type*) : Type _ := W

private instance (W : Type*) [AddCommGroup W] : AddCommGroup (FermionConjTarget W) :=
  inferInstanceAs (AddCommGroup W)

private noncomputable instance (W : Type*) [AddCommGroup W] [Module ℂ W] :
    Module ℂ (FermionConjTarget W) :=
  (Module.compHom W (starRingEnd ℂ) : Module ℂ W)

private noncomputable def fermionDualMapAlt (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] (n : ℕ) :
    h [⋀^Fin n]→ₗ[ℂ] FermionConjTarget (⋀[ℂ]^n (Module.Dual ℂ h)) where
  toFun g := (exteriorPower.ιMulti ℂ n (fun i => innerₛₗ ℂ (g i)) : ⋀[ℂ]^n (Module.Dual ℂ h))
  map_update_add' g i x y := by
    have e : ∀ v : h, (fun k => innerₛₗ ℂ (Function.update g i v k)) =
        Function.update (fun k => innerₛₗ ℂ (g k)) i (innerₛₗ ℂ v) :=
      fun v => funext fun k => Function.apply_update (fun _ => innerₛₗ ℂ) g i v k
    simp only [e, map_add]
    exact (exteriorPower.ιMulti ℂ n).map_update_add _ i _ _
  map_update_smul' g i c x := by
    have e : ∀ v : h, (fun k => innerₛₗ ℂ (Function.update g i v k)) =
        Function.update (fun k => innerₛₗ ℂ (g k)) i (innerₛₗ ℂ v) :=
      fun v => funext fun k => Function.apply_update (fun _ => innerₛₗ ℂ) g i v k
    simp only [e, LinearMap.map_smulₛₗ]
    exact (exteriorPower.ιMulti ℂ n).map_update_smul _ i _ _
  map_eq_zero_of_eq' g i j hij hne :=
    (exteriorPower.ιMulti ℂ n).map_eq_zero_of_eq _ (by simp only [hij]) hne

private noncomputable def fermionDualMapExt (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} :
    ⋀[ℂ]^n h → ⋀[ℂ]^n (Module.Dual ℂ h) :=
  fun x => (exteriorPower.alternatingMapLinearEquiv (fermionDualMapAlt h n) x :
    FermionConjTarget (⋀[ℂ]^n (Module.Dual ℂ h)))

private theorem fermionDualMapExt_ιMulti (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (g : Fin n → h) :
    fermionDualMapExt h (exteriorPower.ιMulti ℂ n g) =
    exteriorPower.ιMulti ℂ n (fun i => innerₛₗ ℂ (g i)) := by
  simp only [fermionDualMapExt, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private theorem fermionDualMapExt_add (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (x y : ⋀[ℂ]^n h) :
    fermionDualMapExt h (x + y) = fermionDualMapExt h x + fermionDualMapExt h y := by
  simp only [fermionDualMapExt, map_add]
  rfl

private theorem fermionDualMapExt_smul (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (c : ℂ) (x : ⋀[ℂ]^n h) :
    fermionDualMapExt h (c • x) = (starRingEnd ℂ c) • fermionDualMapExt h x := by
  simp only [fermionDualMapExt, map_smul]
  rfl

private noncomputable def fermionExteriorInner (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} :
    ⋀[ℂ]^n h → ⋀[ℂ]^n h → ℂ :=
  fun x y => starRingEnd ℂ (exteriorPower.pairingDual ℂ h n (fermionDualMapExt h y) x)

private lemma fermionGramDet_transpose_eq (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (f g : Fin n → h) :
    Matrix.det (n := Fin n) (Matrix.of (fun i j => @inner ℂ h _ (f j) (g i))) =
    fermionGramDet h f g := by
  simp only [fermionGramDet]
  rw [← Matrix.det_transpose]
  rfl

private lemma fermionExteriorInner_ιMulti (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (f g : Fin n → h) :
    fermionExteriorInner h (exteriorPower.ιMulti ℂ n f) (exteriorPower.ιMulti ℂ n g) =
    fermionGramDet h f g := by
  simp only [fermionExteriorInner, fermionDualMapExt_ιMulti,
             exteriorPower.pairingDual_ιMulti_ιMulti, innerₛₗ_apply_apply]
  rw [fermionGramDet_transpose_eq, fermionGramDet_conj]

open scoped ComplexOrder in
private lemma fermion_re_inner_nonneg_ιMulti (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (f : Fin n → h) :
    0 ≤ Complex.re (fermionExteriorInner h (exteriorPower.ιMulti ℂ n f)
        (exteriorPower.ιMulti ℂ n f)) := by
  rw [fermionExteriorInner_ιMulti]
  have hgram : fermionGramDet h f f = Matrix.det (Matrix.gram ℂ f) := by
    simp only [fermionGramDet, Matrix.gram]
  rw [hgram]
  have hPSD : (Matrix.gram ℂ f).PosSemidef := Matrix.posSemidef_gram ℂ f
  have hdet : 0 ≤ (Matrix.gram ℂ f).det := hPSD.det_nonneg
  exact (Complex.le_def.mp hdet).1

private lemma fermionDualMapExt_zero (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} :
    fermionDualMapExt h (0 : ⋀[ℂ]^n h) = 0 := by
  have hadd := fermionDualMapExt_add h (0 : ⋀[ℂ]^n h) 0
  rw [zero_add] at hadd
  have h1 : fermionDualMapExt h (0 : ⋀[ℂ]^n h) +
            (- fermionDualMapExt h (0 : ⋀[ℂ]^n h)) =
            (fermionDualMapExt h (0 : ⋀[ℂ]^n h) +
             fermionDualMapExt h (0 : ⋀[ℂ]^n h)) +
            (- fermionDualMapExt h (0 : ⋀[ℂ]^n h)) := by
    rw [← hadd]
  rw [add_neg_cancel, add_assoc, add_neg_cancel, add_zero] at h1
  exact h1.symm

private lemma fermion_pairingDual_conj (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (x y : ⋀[ℂ]^n h) :
    starRingEnd ℂ
        (exteriorPower.pairingDual ℂ h n (fermionDualMapExt h x) y) =
    exteriorPower.pairingDual ℂ h n (fermionDualMapExt h y) x := by
  have hx_mem : x ∈ Submodule.span ℂ (Set.range (exteriorPower.ιMulti ℂ n (M := h))) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  have hy_mem : y ∈ Submodule.span ℂ (Set.range (exteriorPower.ιMulti ℂ n (M := h))) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  refine Submodule.span_induction₂
    (p := fun x y _ _ =>
      starRingEnd ℂ
          (exteriorPower.pairingDual ℂ h n (fermionDualMapExt h x) y) =
      exteriorPower.pairingDual ℂ h n (fermionDualMapExt h y) x)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx_mem hy_mem
  ·
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    rw [fermionDualMapExt_ιMulti, fermionDualMapExt_ιMulti]
    rw [exteriorPower.pairingDual_ιMulti_ιMulti,
        exteriorPower.pairingDual_ιMulti_ιMulti]
    simp only [innerₛₗ_apply_apply]
    rw [fermionGramDet_transpose_eq, fermionGramDet_transpose_eq, fermionGramDet_conj]
  ·
    intro y _
    simp [fermionDualMapExt_zero]
  ·
    intro x _
    simp [fermionDualMapExt_zero]
  ·
    intro x₁ x₂ y _ _ _ ih₁ ih₂
    rw [fermionDualMapExt_add]
    rw [show exteriorPower.pairingDual ℂ h n (fermionDualMapExt h x₁ + fermionDualMapExt h x₂)
          = exteriorPower.pairingDual ℂ h n (fermionDualMapExt h x₁) +
            exteriorPower.pairingDual ℂ h n (fermionDualMapExt h x₂)
        from map_add _ _ _]
    rw [LinearMap.add_apply]
    rw [map_add (exteriorPower.pairingDual ℂ h n (fermionDualMapExt h y)) x₁ x₂]
    rw [map_add (starRingEnd ℂ), ih₁, ih₂]
  ·
    intro x y₁ y₂ _ _ _ ih₁ ih₂
    rw [map_add (exteriorPower.pairingDual ℂ h n (fermionDualMapExt h x)) y₁ y₂]
    rw [map_add (starRingEnd ℂ), ih₁, ih₂]
    rw [fermionDualMapExt_add]
    rw [show exteriorPower.pairingDual ℂ h n (fermionDualMapExt h y₁ + fermionDualMapExt h y₂)
          = exteriorPower.pairingDual ℂ h n (fermionDualMapExt h y₁) +
            exteriorPower.pairingDual ℂ h n (fermionDualMapExt h y₂)
        from map_add _ _ _]
    rw [LinearMap.add_apply]
  ·
    intro r x y _ _ ih
    rw [fermionDualMapExt_smul]
    rw [show exteriorPower.pairingDual ℂ h n (starRingEnd ℂ r • fermionDualMapExt h x)
          = starRingEnd ℂ r • exteriorPower.pairingDual ℂ h n (fermionDualMapExt h x)
        from map_smul _ _ _]
    rw [LinearMap.smul_apply, smul_eq_mul, map_mul, RCLike.conj_conj]
    rw [map_smul (exteriorPower.pairingDual ℂ h n (fermionDualMapExt h y)) r x, smul_eq_mul, ih]
  ·
    intro r x y _ _ ih
    rw [map_smul (exteriorPower.pairingDual ℂ h n (fermionDualMapExt h x)) r y, smul_eq_mul, map_mul]
    rw [fermionDualMapExt_smul]
    rw [show exteriorPower.pairingDual ℂ h n (starRingEnd ℂ r • fermionDualMapExt h y)
          = starRingEnd ℂ r • exteriorPower.pairingDual ℂ h n (fermionDualMapExt h y)
        from map_smul _ _ _]
    rw [LinearMap.smul_apply, smul_eq_mul, ih]

private lemma fermionExteriorInner_add_left
    (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] {n : ℕ}
    (x y z : ⋀[ℂ]^n h) :
    fermionExteriorInner h (x + y) z =
      fermionExteriorInner h x z + fermionExteriorInner h y z := by
  simp only [fermionExteriorInner]
  rw [map_add (exteriorPower.pairingDual ℂ h n (fermionDualMapExt h z)) x y,
      map_add (starRingEnd ℂ)]

private lemma fermionExteriorInner_smul_left
    (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] {n : ℕ}
    (c : ℂ) (x y : ⋀[ℂ]^n h) :
    fermionExteriorInner h (c • x) y =
      starRingEnd ℂ c * fermionExteriorInner h x y := by
  simp only [fermionExteriorInner]
  rw [(exteriorPower.pairingDual ℂ h n (fermionDualMapExt h y)).map_smul c x,
      smul_eq_mul, map_mul]

private lemma fermionExteriorInner_add_right
    (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] {n : ℕ}
    (x y z : ⋀[ℂ]^n h) :
    fermionExteriorInner h x (y + z) =
      fermionExteriorInner h x y + fermionExteriorInner h x z := by
  simp only [fermionExteriorInner]
  rw [fermionDualMapExt_add,
      show exteriorPower.pairingDual ℂ h n (fermionDualMapExt h y + fermionDualMapExt h z)
          = exteriorPower.pairingDual ℂ h n (fermionDualMapExt h y) +
            exteriorPower.pairingDual ℂ h n (fermionDualMapExt h z)
        from map_add _ _ _,
      LinearMap.add_apply, map_add (starRingEnd ℂ)]

private lemma fermionExteriorInner_smul_right
    (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] {n : ℕ}
    (c : ℂ) (x y : ⋀[ℂ]^n h) :
    fermionExteriorInner h x (c • y) = c * fermionExteriorInner h x y := by
  simp only [fermionExteriorInner]
  rw [fermionDualMapExt_smul,
      show exteriorPower.pairingDual ℂ h n (starRingEnd ℂ c • fermionDualMapExt h y)
          = starRingEnd ℂ c • exteriorPower.pairingDual ℂ h n (fermionDualMapExt h y)
        from map_smul _ _ _,
      LinearMap.smul_apply, smul_eq_mul, map_mul, RCLike.conj_conj]

private lemma fermionExteriorInner_sum_left
    (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] {n : ℕ}
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ⋀[ℂ]^n h) (z : ⋀[ℂ]^n h) :
    fermionExteriorInner h (∑ i ∈ s, f i) z =
      ∑ i ∈ s, fermionExteriorInner h (f i) z := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    show fermionExteriorInner h (0 : ⋀[ℂ]^n h) z = 0
    simp only [fermionExteriorInner, fermionDualMapExt_zero, map_zero,
               LinearMap.zero_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, fermionExteriorInner_add_left, ih, Finset.sum_insert ha]

private lemma fermionExteriorInner_sum_right
    (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] {n : ℕ}
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ⋀[ℂ]^n h) (f : ι → ⋀[ℂ]^n h) :
    fermionExteriorInner h x (∑ i ∈ s, f i) =
      ∑ i ∈ s, fermionExteriorInner h x (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    show fermionExteriorInner h x (0 : ⋀[ℂ]^n h) = 0
    simp only [fermionExteriorInner, fermionDualMapExt_zero, map_zero,
               LinearMap.zero_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, fermionExteriorInner_add_right, ih, Finset.sum_insert ha]

private lemma fermionGramDet_eq_sum_sign_prod
    (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    {n : ℕ} (f g : Fin n → h) :
    fermionGramDet h f g = ∑ ρ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign ρ : ℤ) : ℂ) * ∏ k : Fin n, @inner ℂ h _ (f k) (g (ρ k)) := by
  simp only [fermionGramDet, Matrix.det_apply', Matrix.of_apply]
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv]
  congr 1
  rw [← Equiv.prod_comp σ]
  refine Finset.prod_congr rfl fun k _ => ?_
  congr 1
  exact congr_arg f (Equiv.symm_apply_apply σ k)

private lemma fermionGramDet_abs_le (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] {n : ℕ} (f g : Fin n → h) :
    ‖fermionGramDet h f g‖ ≤ (n.factorial : ℝ) * (∏ i, ‖f i‖) * (∏ i, ‖g i‖) := by
  have hSummand : ∀ ρ : Equiv.Perm (Fin n),
      ‖((Equiv.Perm.sign ρ : ℤ) : ℂ) * ∏ i, @inner ℂ h _ (f i) (g (ρ i))‖ ≤
        (∏ i, ‖f i‖) * (∏ i, ‖g i‖) := by
    intro ρ
    rw [norm_mul]
    have hsign : ‖((Equiv.Perm.sign ρ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with hs | hs
      · simp [hs]
      · simp [hs]
    rw [hsign, one_mul]
    calc ‖∏ i, @inner ℂ h _ (f i) (g (ρ i))‖
        = ∏ i, ‖@inner ℂ h _ (f i) (g (ρ i))‖ := norm_prod _ _
      _ ≤ ∏ i, ‖f i‖ * ‖g (ρ i)‖ :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            (fun _ _ => norm_inner_le_norm _ _)
      _ = (∏ i, ‖f i‖) * (∏ i, ‖g (ρ i)‖) := Finset.prod_mul_distrib
      _ = (∏ i, ‖f i‖) * (∏ i, ‖g i‖) := by
          congr 1
          exact Fintype.prod_equiv ρ (fun i => ‖g (ρ i)‖) (fun i => ‖g i‖)
            (fun _ => rfl)
  calc ‖fermionGramDet h f g‖
      = ‖∑ ρ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign ρ : ℤ) : ℂ) * ∏ i, @inner ℂ h _ (f i) (g (ρ i))‖ := by
            rw [fermionGramDet_eq_sum_sign_prod]
    _ ≤ ∑ ρ : Equiv.Perm (Fin n),
          ‖((Equiv.Perm.sign ρ : ℤ) : ℂ) * ∏ i, @inner ℂ h _ (f i) (g (ρ i))‖ :=
          norm_sum_le _ _
    _ ≤ ∑ _ρ : Equiv.Perm (Fin n), (∏ i, ‖f i‖) * (∏ i, ‖g i‖) :=
          Finset.sum_le_sum (fun ρ _ => hSummand ρ)
    _ = (n.factorial : ℝ) * (∏ i, ‖f i‖) * (∏ i, ‖g i‖) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul]
          ring

private lemma fermionExteriorInner_self_expand
    (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] {n : ℕ}
    (c : (Fin n → h) →₀ ℂ) :
    fermionExteriorInner h (c.sum (fun f a => a • exteriorPower.ιMulti ℂ n f))
        (c.sum (fun f a => a • exteriorPower.ιMulti ℂ n f)) =
      ∑ i ∈ c.support, ∑ j ∈ c.support,
        starRingEnd ℂ (c i) * c j * fermionGramDet h i j := by
  classical
  set S := c.support
  rw [Finsupp.sum]
  rw [fermionExteriorInner_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fermionExteriorInner_sum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fermionExteriorInner_smul_left, fermionExteriorInner_smul_right,
      fermionExteriorInner_ιMulti]
  ring

private lemma fermionExteriorInner_self_re_nonneg
    (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] {n : ℕ}
    (x : ⋀[ℂ]^n h) :
    0 ≤ Complex.re (fermionExteriorInner h x x) := by
  classical
  have hmem : x ∈ Submodule.span ℂ (Set.range (exteriorPower.ιMulti ℂ n (M := h))) := by
    rw [exteriorPower.ιMulti_span]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  rw [← hc, fermionExteriorInner_self_expand]
  set S := c.support
  rw [show ∑ i ∈ S, ∑ j ∈ S,
        starRingEnd ℂ (c i) * c j * fermionGramDet h i j =
      ∑ i : S, ∑ j : S,
        starRingEnd ℂ (c i.val) * c j.val * fermionGramDet h i.val j.val from by
    rw [← Finset.sum_attach S (fun i =>
          ∑ j ∈ S, starRingEnd ℂ (c i) * c j * fermionGramDet h i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Finset.sum_attach S (fun j =>
      starRingEnd ℂ (c i.val) * c j * fermionGramDet h i.val j)).symm]
  simp_rw [fermionGramDet_eq_sum_sign_prod]
  set N : ℕ := Fintype.card (Equiv.Perm (Fin n))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Fintype.card_pos
  have h_fintype := PhysProof.fermionGramDet_quadForm_fintype_re_nonneg ℂ h
    (α := S) (n := n)
    (f := fun i => (i.val : Fin n → h))
    (c := fun i => c i.val)
  have h_Q_eq :
      ∑ i : S, ∑ j : S, starRingEnd ℂ (c i.val) * c j.val *
          ∑ ρ : Equiv.Perm (Fin n), ((Equiv.Perm.sign ρ : ℤ) : ℂ) *
            ∏ k : Fin n, @inner ℂ h _ (i.val k) (j.val (ρ k)) =
      ∑ i : S, ∑ j : S, (star (c i.val) * c j.val) *
          ∑ ρ : Equiv.Perm (Fin n), ((Equiv.Perm.sign ρ : ℤ) : ℂ) *
            ∏ k : Fin n, @inner ℂ h _ (i.val k) (j.val (ρ k)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [starRingEnd_apply, mul_assoc]
  rw [h_Q_eq]
  set Y : ℂ := ∑ i : S, ∑ j : S, (star (c i.val) * c j.val) *
      ∑ ρ : Equiv.Perm (Fin n), ((Equiv.Perm.sign ρ : ℤ) : ℂ) *
        ∏ k : Fin n, @inner ℂ h _ (i.val k) (j.val (ρ k))
  have h_mulRe : RCLike.re ((N : ℂ) * Y) = (N : ℝ) * Complex.re Y := by
    show Complex.re ((N : ℂ) * Y) = _
    rw [Complex.mul_re]; simp
  rw [h_mulRe] at h_fintype
  exact nonneg_of_mul_nonneg_right h_fintype hN_pos

private lemma fermion_definite (h : Type u)
    [NormedAddCommGroup h] [InnerProductSpace ℂ h] {n : ℕ}
    (x : ⋀[ℂ]^n h) :
    fermionExteriorInner h x x = 0 → x = 0 := by
  classical
  intro hx
  have hmem : x ∈ Submodule.span ℂ
      (Set.range (exteriorPower.ιMulti ℂ n (M := h))) := by
    rw [exteriorPower.ιMulti_span]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  rw [← hc]
  rw [← hc] at hx
  rw [fermionExteriorInner_self_expand] at hx
  set S := c.support with hS
  have h_fg_unfold :
      ∀ f g : Fin n → h, fermionGramDet h f g =
        Matrix.det (Matrix.of (fun p q : Fin n => @inner ℂ h _ (f p) (g q))) :=
    fun _ _ => rfl
  simp_rw [h_fg_unfold] at hx
  rw [Finsupp.sum]
  rw [show (∑ f ∈ S, c f • exteriorPower.ιMulti ℂ n f) =
      ∑ i : S, c i.val • exteriorPower.ιMulti ℂ n i.val from
    (Finset.sum_attach S
      (fun f => c f • exteriorPower.ιMulti ℂ n f)).symm]
  have h_refactor :
      (∑ i ∈ S, ∑ j ∈ S, starRingEnd ℂ (c i) * c j *
          Matrix.det (Matrix.of
            (fun p q : Fin n => @inner ℂ h _ (i p) (j q)))) =
      (∑ i : S, ∑ j : S, starRingEnd ℂ (c i.val) * c j.val *
          Matrix.det (Matrix.of
            (fun p q : Fin n => @inner ℂ h _ (i.val p) (j.val q)))) := by
    rw [← Finset.sum_attach S
      (fun i => ∑ j ∈ S, starRingEnd ℂ (c i) * c j *
        Matrix.det (Matrix.of
          (fun p q : Fin n => @inner ℂ h _ (i p) (j q))))]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Finset.sum_attach S
      (fun j => starRingEnd ℂ (c i.val) * c j *
        Matrix.det (Matrix.of
          (fun p q : Fin n => @inner ℂ h _ (i.val p) (j q))))).symm
  rw [h_refactor] at hx
  exact PhysProof.Axioms.exterior_gramDet_quadForm_definite h
    (f := fun i : S => (i.val : Fin n → h))
    (c := fun i : S => c i.val) hx

private noncomputable def fermionSectorCore (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] (n : ℕ) :
    let _acg : AddCommGroup (FermionNParticleSpaceAlg h n) :=
      show AddCommGroup ↥(⋀[ℂ]^n h) from inferInstance
    let _mod : @Module ℂ (FermionNParticleSpaceAlg h n) Complex.instSemiring _acg.toAddCommMonoid :=
      show @Module ℂ ↥(⋀[ℂ]^n h) Complex.instSemiring _acg.toAddCommMonoid from Submodule.module _
    @InnerProductSpace.Core ℂ (FermionNParticleSpaceAlg h n) _ _acg _mod :=
  let _acg : AddCommGroup (FermionNParticleSpaceAlg h n) :=
    show AddCommGroup ↥(⋀[ℂ]^n h) from inferInstance
  let _mod : @Module ℂ (FermionNParticleSpaceAlg h n) Complex.instSemiring _acg.toAddCommMonoid :=
    show @Module ℂ ↥(⋀[ℂ]^n h) Complex.instSemiring _acg.toAddCommMonoid from Submodule.module _
  {
  inner := fermionExteriorInner h
  conj_inner_symm := fun x y => by
    show starRingEnd ℂ (fermionExteriorInner h y x) = fermionExteriorInner h x y
    simp only [fermionExteriorInner]
    rw [RCLike.conj_conj]
    exact (fermion_pairingDual_conj h y x).symm
  re_inner_nonneg := fermionExteriorInner_self_re_nonneg h
  definite := fun x => fermion_definite h x
  add_left := fun x y z =>
    map_add (starRingEnd ℂ) _ _ ▸
      congr_arg (starRingEnd ℂ)
        ((exteriorPower.pairingDual ℂ h n (fermionDualMapExt h z)).map_add x y)
  smul_left := fun x y r =>
    map_mul (starRingEnd ℂ) _ _ ▸
      congr_arg (starRingEnd ℂ)
        (((exteriorPower.pairingDual ℂ h n (fermionDualMapExt h y)).map_smul r x).trans
          (smul_eq_mul r _))
  }

noncomputable instance FermionNParticleSpaceAlg.instNormedAddCommGroup
    (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] (n : ℕ) :
    NormedAddCommGroup (FermionNParticleSpaceAlg h n) :=
  let _acg : AddCommGroup (FermionNParticleSpaceAlg h n) :=
    show AddCommGroup ↥(⋀[ℂ]^n h) from inferInstance
  let _mod : @Module ℂ (FermionNParticleSpaceAlg h n) Complex.instSemiring _acg.toAddCommMonoid :=
    show @Module ℂ ↥(⋀[ℂ]^n h) Complex.instSemiring _acg.toAddCommMonoid from Submodule.module _
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ (FermionNParticleSpaceAlg h n) _ _acg _mod
    (fermionSectorCore h n)

noncomputable instance FermionNParticleSpaceAlg.instInnerProductSpace
    (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] (n : ℕ) :
    InnerProductSpace ℂ (FermionNParticleSpaceAlg h n) :=
  let _acg : AddCommGroup (FermionNParticleSpaceAlg h n) :=
    show AddCommGroup ↥(⋀[ℂ]^n h) from inferInstance
  let _mod : @Module ℂ (FermionNParticleSpaceAlg h n) Complex.instSemiring _acg.toAddCommMonoid :=
    show @Module ℂ ↥(⋀[ℂ]^n h) Complex.instSemiring _acg.toAddCommMonoid from Submodule.module _
  @InnerProductSpace.ofCore ℂ (FermionNParticleSpaceAlg h n) _ _acg _mod
    (fermionSectorCore h n).toCore

def FermionNParticleSpace (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    (n : ℕ) : Type u :=
  PhysProof.Mathlib.HilbertExteriorPower (FermionNParticleSpaceAlg h n)

noncomputable instance FermionNParticleSpace.instUniformSpace
    (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] (n : ℕ) :
    UniformSpace (FermionNParticleSpace h n) :=
  inferInstanceAs (UniformSpace (PhysProof.Mathlib.HilbertExteriorPower _))

noncomputable instance FermionNParticleSpace.instNormedAddCommGroup
    (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] (n : ℕ) :
    NormedAddCommGroup (FermionNParticleSpace h n) :=
  inferInstanceAs (NormedAddCommGroup (PhysProof.Mathlib.HilbertExteriorPower _))

noncomputable instance FermionNParticleSpace.instInnerProductSpace
    (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] (n : ℕ) :
    InnerProductSpace ℂ (FermionNParticleSpace h n) :=
  inferInstanceAs (InnerProductSpace ℂ (PhysProof.Mathlib.HilbertExteriorPower _))

noncomputable instance FermionNParticleSpace.instCompleteSpace
    (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] (n : ℕ) :
    CompleteSpace (FermionNParticleSpace h n) :=
  inferInstanceAs (CompleteSpace (PhysProof.Mathlib.HilbertExteriorPower _))

noncomputable def BoseFockSpace (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [CompleteSpace h] : Type u :=
  (lp (fun n : ℕ => BosonNParticleSpace h n) 2)

namespace BoseFockSpace

variable (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]

noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (BoseFockSpace h) := by
  delta BoseFockSpace; infer_instance

noncomputable instance instInnerProductSpace :
    InnerProductSpace ℂ (BoseFockSpace h) := by
  delta BoseFockSpace; exact lp.instInnerProductSpace

noncomputable instance instCompleteSpace :
    CompleteSpace (BoseFockSpace h) := by
  delta BoseFockSpace; exact lp.completeSpace

noncomputable def vacuumAlg : BosonNParticleSpaceAlg h 0 :=
  SymmetricPower.tprod ℂ (ι := Fin 0) (M := h) Fin.elim0

noncomputable def vacuum : BoseFockSpace h :=
  lp.single 2 0
    ((UniformSpace.Completion.toComplL :
        BosonNParticleSpaceAlg h 0 →L[ℂ] BosonNParticleSpace h 0) (vacuumAlg h))

private theorem vacuumAlg_norm : ‖vacuumAlg h‖ = 1 := by
  simp only [vacuumAlg]
  change Real.sqrt (RCLike.re (bosonSectorInner h 0
    (SymmetricPower.tprod ℂ (ι := Fin 0) (M := h) Fin.elim0)
    (SymmetricPower.tprod ℂ (ι := Fin 0) (M := h) Fin.elim0))) = 1
  change Real.sqrt (RCLike.re (bosonZeroInner h
    (SymmetricPower.tprod ℂ (ι := Fin 0) (M := h) Fin.elim0)
    (SymmetricPower.tprod ℂ (ι := Fin 0) (M := h) Fin.elim0))) = 1
  unfold bosonZeroInner
  rw [symZeroToℂ_tprod]
  simp [map_one, one_mul, RCLike.one_re, Real.sqrt_one]

theorem vacuum_norm : ‖BoseFockSpace.vacuum h‖ = 1 := by
  simp only [BoseFockSpace.vacuum]
  erw [lp.norm_single (show (0 : ENNReal) < 2 from by positivity)]
  rw [show ((UniformSpace.Completion.toComplL : BosonNParticleSpaceAlg h 0 →L[ℂ]
          BosonNParticleSpace h 0) (vacuumAlg h)) =
      ((vacuumAlg h : BosonNParticleSpaceAlg h 0) :
        UniformSpace.Completion (BosonNParticleSpaceAlg h 0)) from rfl]
  exact (UniformSpace.Completion.norm_coe (vacuumAlg h)).trans (vacuumAlg_norm h)

private lemma fin_cons_comp_perm {h : Type u} (f : h) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (g : Fin n → h) :
    Fin.cons f (g ∘ ⇑σ) = (Fin.cons f g) ∘ ⇑(Equiv.Perm.decomposeFin.symm (0, σ)) := by
  ext j; refine Fin.cases ?_ ?_ j
  · simp [Fin.cons_zero, Equiv.Perm.decomposeFin_symm_apply_zero]
  · intro i; simp [Fin.cons_succ, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self]

private noncomputable def creationMultilinear (f : h) (n : ℕ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => h) (Sym[ℂ]^(n+1) h) :=
  (SymmetricPower.tprod ℂ (ι := Fin (n + 1)) (M := h)).curryLeft f

private noncomputable def creationOnPiTensor (f : h) (n : ℕ) :
    (⨂[ℂ] (_ : Fin n), h) →ₗ[ℂ] Sym[ℂ]^(n+1) h :=
  PiTensorProduct.lift (creationMultilinear h f n)

private lemma creationOnPiTensor_respects (f : h) (n : ℕ) :
    addConGen (SymmetricPower.Rel ℂ (Fin n) h) ≤
    AddCon.ker (creationOnPiTensor h f n).toAddMonoidHom := by
  apply AddCon.addConGen_le.mpr
  intro a b hab
  cases hab with
  | perm σ g =>
    show (creationOnPiTensor h f n) (⨂ₜ[ℂ] i, g i) =
         (creationOnPiTensor h f n) (⨂ₜ[ℂ] i, g (σ i))
    have lhs : (creationOnPiTensor h f n) (⨂ₜ[ℂ] i, g i) =
        (creationMultilinear h f n) g := by
      simp [creationOnPiTensor, PiTensorProduct.lift.tprod]
    have rhs : (creationOnPiTensor h f n) (⨂ₜ[ℂ] i, g (σ i)) =
        (creationMultilinear h f n) (fun i => g (σ i)) := by
      simp [creationOnPiTensor, PiTensorProduct.lift.tprod]
    rw [lhs, rhs]
    simp only [creationMultilinear, MultilinearMap.curryLeft_apply]
    conv_rhs => rw [show (fun i => g (σ i)) = g ∘ ⇑σ from rfl,
                     fin_cons_comp_perm f σ g]
    exact (SymmetricPower.tprod_equiv _ _).symm

private noncomputable def creationFun (f : h) (n : ℕ) : Sym[ℂ]^n h → Sym[ℂ]^(n+1) h :=
  AddCon.lift (addConGen (SymmetricPower.Rel ℂ (Fin n) h))
    (creationOnPiTensor h f n).toAddMonoidHom
    (creationOnPiTensor_respects h f n)

noncomputable def creationComponent (f : h) (n : ℕ) :
    BosonNParticleSpaceAlg h n →ₗ[ℂ] BosonNParticleSpaceAlg h (n + 1) where
  toFun := creationFun h f n
  map_add' x y := by
    exact map_add _ x y
  map_smul' r x := by
    induction x using AddCon.induction_on with
    | H a =>
      simp only [RingHom.id_apply]
      show creationFun h f n ((addConGen (SymmetricPower.Rel ℂ (Fin n) h)).mk' (r • a)) =
           r • creationFun h f n ((addConGen (SymmetricPower.Rel ℂ (Fin n) h)).mk' a)
      simp only [creationFun, AddCon.lift_mk']
      exact (creationOnPiTensor h f n).map_smul r a

private noncomputable def contractionAtJ (f : h) (n : ℕ) (j : Fin (n + 1)) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin (n + 1) => h) (Sym[ℂ]^n h) where
  toFun g := @inner ℂ h _ f (g j) •
    SymmetricPower.tprod ℂ (ι := Fin n) (M := h) (fun i => g (j.succAbove i))
  map_update_add' g k x y := by
    by_cases hjk : j = k
    ·
      subst hjk
      simp only [Function.update_self]
      have htprod : ∀ v, (fun i => Function.update g j v (j.succAbove i)) =
          fun i => g (j.succAbove i) := by
        intro v; ext i
        have : j.succAbove i ≠ j := Fin.succAbove_ne j i
        simp [this]
      rw [htprod, htprod, htprod, inner_add_right, add_smul]
    ·
      have hj : ∀ v, Function.update g k v j = g j := by
        intro v; simp [hjk]
      rw [hj, hj, hj]
      have hk_range : k ∈ Set.range (j.succAbove) := by
        rwa [Fin.range_succAbove, Set.mem_compl_iff, Set.mem_singleton_iff, eq_comm, ← ne_eq]
      obtain ⟨i₀, hi₀⟩ := hk_range
      have h_eq : ∀ v, (fun i => Function.update g k v (j.succAbove i)) =
          Function.update (fun i => g (j.succAbove i)) i₀ v := by
        intro v; ext i
        simp only [Function.update_apply]
        by_cases hi : i = i₀
        · simp [hi, ← hi₀]
        · have : j.succAbove i ≠ k := by
            rw [← hi₀]; exact fun heq => hi (Fin.succAbove_right_injective heq)
          simp [hi, this]
      rw [h_eq, h_eq, h_eq, ← smul_add,
          (SymmetricPower.tprod ℂ (ι := Fin n) (M := h)).map_update_add]
  map_update_smul' g k c x := by
    simp only [RingHom.id_apply]
    by_cases hjk : j = k
    ·
      subst hjk
      simp only [Function.update_self]
      have htprod : ∀ v, (fun i => Function.update g j v (j.succAbove i)) =
          fun i => g (j.succAbove i) := by
        intro v; ext i
        have : j.succAbove i ≠ j := Fin.succAbove_ne j i
        simp [this]
      rw [htprod, htprod, inner_smul_right, mul_comm, mul_smul, smul_comm]
    ·
      have hj : ∀ v, Function.update g k v j = g j := by
        intro v; simp [hjk]
      rw [hj, hj]
      have hk_range : k ∈ Set.range (j.succAbove) := by
        rwa [Fin.range_succAbove, Set.mem_compl_iff, Set.mem_singleton_iff, eq_comm, ← ne_eq]
      obtain ⟨i₀, hi₀⟩ := hk_range
      have h_eq : ∀ v, (fun i => Function.update g k v (j.succAbove i)) =
          Function.update (fun i => g (j.succAbove i)) i₀ v := by
        intro v; ext i
        simp only [Function.update_apply]
        by_cases hi : i = i₀
        · simp [hi, ← hi₀]
        · have : j.succAbove i ≠ k := by
            rw [← hi₀]; exact fun heq => hi (Fin.succAbove_right_injective heq)
          simp [hi, this]
      rw [h_eq, h_eq, smul_comm,
          (SymmetricPower.tprod ℂ (ι := Fin n) (M := h)).map_update_smul]
      simp only [RingHom.id_apply]

private noncomputable def annihilationMultilinear (f : h) (n : ℕ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin (n + 1) => h) (Sym[ℂ]^n h) :=
  ∑ j : Fin (n + 1), contractionAtJ h f n j

private noncomputable def annihilationOnPiTensor (f : h) (n : ℕ) :
    (⨂[ℂ] (_ : Fin (n + 1)), h) →ₗ[ℂ] Sym[ℂ]^n h :=
  PiTensorProduct.lift (annihilationMultilinear h f n)

private lemma annihilationOnPiTensor_respects (f : h) (n : ℕ) :
    addConGen (SymmetricPower.Rel ℂ (Fin (n + 1)) h) ≤
    AddCon.ker (annihilationOnPiTensor h f n).toAddMonoidHom := by
  apply AddCon.addConGen_le.mpr
  intro a b hab
  cases hab with
  | perm σ g =>
    show (annihilationOnPiTensor h f n) (⨂ₜ[ℂ] i, g i) =
         (annihilationOnPiTensor h f n) (⨂ₜ[ℂ] i, g (σ i))
    simp only [annihilationOnPiTensor, PiTensorProduct.lift.tprod,
               annihilationMultilinear, MultilinearMap.sum_apply]
    rw [← Equiv.sum_comp σ]
    congr 1; ext j
    simp only [contractionAtJ, MultilinearMap.coe_mk]
    congr 1
    have hφ_ne : ∀ i, σ (j.succAbove i) ≠ σ j := by
      intro i hc
      exact Fin.succAbove_ne j i (σ.injective hc)
    have hφ_inj : Function.Injective (fun i => σ (j.succAbove i)) := by
      intro a b hab
      exact Fin.succAbove_right_injective (σ.injective hab)
    choose τ_fun hτ_spec using fun i => Fin.exists_succAbove_eq (hφ_ne i)
    have hτ_inj : Function.Injective τ_fun := by
      intro a b hab
      have : (σ j).succAbove (τ_fun a) = (σ j).succAbove (τ_fun b) := by rw [hab]
      rw [hτ_spec, hτ_spec] at this
      exact hφ_inj this
    set τ : Equiv.Perm (Fin n) := Equiv.ofBijective τ_fun
      (Finite.injective_iff_bijective.mp hτ_inj)
    have hτ_apply : ∀ i, τ i = τ_fun i := by
      intro i; rfl
    conv_rhs => rw [show (fun i => g (σ (j.succAbove i))) =
      (fun i => g ((σ j).succAbove (τ i))) from by
        ext i; rw [hτ_apply, ← hτ_spec i]]
    exact (SymmetricPower.tprod_equiv τ (fun i => g ((σ j).succAbove i))).symm

private noncomputable def annihilationFun (f : h) (n : ℕ) :
    Sym[ℂ]^(n + 1) h → Sym[ℂ]^n h :=
  AddCon.lift (addConGen (SymmetricPower.Rel ℂ (Fin (n + 1)) h))
    (annihilationOnPiTensor h f n).toAddMonoidHom
    (annihilationOnPiTensor_respects h f n)

noncomputable def annihilationComponent (f : h) (n : ℕ) :
    BosonNParticleSpaceAlg h (n + 1) →ₗ[ℂ] BosonNParticleSpaceAlg h n where
  toFun := annihilationFun h f n
  map_add' x y := by
    exact map_add _ x y
  map_smul' r x := by
    induction x using AddCon.induction_on with
    | H a =>
      simp only [RingHom.id_apply]
      show annihilationFun h f n ((addConGen (SymmetricPower.Rel ℂ (Fin (n + 1)) h)).mk' (r • a)) =
           r • annihilationFun h f n ((addConGen (SymmetricPower.Rel ℂ (Fin (n + 1)) h)).mk' a)
      simp only [annihilationFun, AddCon.lift_mk']
      exact (annihilationOnPiTensor h f n).map_smul r a

private lemma creationFun_tprod (f : h) (n : ℕ) (g : Fin n → h) :
    creationFun h f n (SymmetricPower.tprod ℂ g) =
    SymmetricPower.tprod ℂ (Fin.cons f g) := by
  change AddCon.lift _
      (creationOnPiTensor h f n).toAddMonoidHom
      (creationOnPiTensor_respects h f n)
      ((addConGen (SymmetricPower.Rel ℂ (Fin n) h)).mk'
        (PiTensorProduct.tprod ℂ g)) =
      (addConGen (SymmetricPower.Rel ℂ (Fin (n + 1)) h)).mk'
        (PiTensorProduct.tprod ℂ (Fin.cons f g))
  rw [AddCon.lift_mk']
  change (creationOnPiTensor h f n) (PiTensorProduct.tprod ℂ g) =
      (addConGen (SymmetricPower.Rel ℂ (Fin (n + 1)) h)).mk'
        (PiTensorProduct.tprod ℂ (Fin.cons f g))
  simp only [creationOnPiTensor, PiTensorProduct.lift.tprod,
      creationMultilinear, MultilinearMap.curryLeft_apply]
  rfl

private lemma annihilationFun_tprod (f : h) (n : ℕ) (k : Fin (n + 1) → h) :
    annihilationFun h f n (SymmetricPower.tprod ℂ k) =
    ∑ j : Fin (n + 1), @inner ℂ h _ f (k j) •
      SymmetricPower.tprod ℂ (fun i => k (j.succAbove i)) := by
  change AddCon.lift _
      (annihilationOnPiTensor h f n).toAddMonoidHom
      (annihilationOnPiTensor_respects h f n)
      ((addConGen (SymmetricPower.Rel ℂ (Fin (n + 1)) h)).mk'
        (PiTensorProduct.tprod ℂ k)) = _
  rw [AddCon.lift_mk']
  change (annihilationOnPiTensor h f n) (PiTensorProduct.tprod ℂ k) = _
  simp only [annihilationOnPiTensor, PiTensorProduct.lift.tprod,
      annihilationMultilinear, MultilinearMap.sum_apply,
      contractionAtJ, MultilinearMap.coe_mk]

private lemma bosonSectorInner_tprod_tprod_zero (g k : Fin 0 → h) :
    bosonSectorInner h 0 (SymmetricPower.tprod ℂ g) (SymmetricPower.tprod ℂ k) =
    bosonGramPerm h g k := by
  change bosonZeroInner h _ _ = _
  have hg : g = Fin.elim0 := by funext i; exact i.elim0
  have hk : k = Fin.elim0 := by funext i; exact i.elim0
  rw [hg, hk]
  unfold bosonZeroInner
  rw [symZeroToℂ_tprod, map_one, one_mul]
  symm
  simp only [bosonGramPerm]
  have hprod_one : ∀ σ : Equiv.Perm (Fin 0),
      (∏ i : Fin 0, @inner ℂ h _ (Fin.elim0 i) (Fin.elim0 (σ i))) = 1 := by
    intro σ
    exact Fin.prod_univ_zero _
  simp_rw [hprod_one]
  rw [Finset.sum_const]
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin 0))).card = 1 := by
    change Fintype.card (Equiv.Perm (Fin 0)) = 1
    rw [Fintype.card_perm, Fintype.card_fin, Nat.factorial_zero]
  rw [hcard, one_smul]

private lemma bosonSectorInner_tprod_tprod_succ (m : ℕ) (g k : Fin (m + 1) → h) :
    bosonSectorInner h (m + 1) (SymmetricPower.tprod ℂ g) (SymmetricPower.tprod ℂ k) =
    bosonGramPerm h g k := by
  change bosonSymInner h _ _ = _
  change conjGramOnSym_left h (SymmetricPower.tprod ℂ k) (SymmetricPower.tprod ℂ g) = _
  change AddCon.lift _ (conjGramOnPiTensor_left h (SymmetricPower.tprod ℂ k))
      (conjGramOnPiTensor_left_respects_sym h _)
      ((addConGen (SymmetricPower.Rel ℂ (Fin (m + 1)) h)).mk'
        (PiTensorProduct.tprod ℂ g)) = _
  rw [AddCon.lift_mk']
  rw [conjGramOnPiTensor_left_tprod]
  exact bosonGramSym_right_of_tprod_apply h g k

private lemma bosonSectorInner_tprod_tprod (n : ℕ) (g k : Fin n → h) :
    bosonSectorInner h n (SymmetricPower.tprod ℂ g) (SymmetricPower.tprod ℂ k) =
    bosonGramPerm h g k := by
  cases n with
  | zero => exact bosonSectorInner_tprod_tprod_zero h g k
  | succ m => exact bosonSectorInner_tprod_tprod_succ h m g k

private noncomputable def tprodAlg (n : ℕ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => h) (BosonNParticleSpaceAlg h n) :=
  SymmetricPower.tprod ℂ

example (n : ℕ) : (BosonNParticleSpaceAlg.instNormedAddCommGroup h n).toAddCommGroup =
    AddCon.addCommGroup (addConGen (SymmetricPower.Rel ℂ (Fin n) h)) := rfl
example (n : ℕ) : (BosonNParticleSpaceAlg.instInnerProductSpace h n).toNormedSpace.toModule =
    SymmetricPower.module ℂ (Fin n) h := rfl
example (n : ℕ) (g : Fin n → h) :
    tprodAlg h n g = (SymmetricPower.tprod ℂ g : Sym[ℂ]^n h) := rfl

private lemma norm_tprodAlg_le (n : ℕ) (g : Fin n → h) :
    ‖tprodAlg h n g‖ ≤ (n.factorial : ℝ) * ∏ i, ‖g i‖ := by
  have hP : 0 ≤ ∏ i, ‖g i‖ := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  have hfac : (1 : ℝ) ≤ n.factorial := Nat.one_le_cast.2 (Nat.factorial_pos n)
  have hre : RCLike.re (@inner ℂ (BosonNParticleSpaceAlg h n) _ (tprodAlg h n g) (tprodAlg h n g))
      ≤ (n.factorial : ℝ) * (∏ i, ‖g i‖) * (∏ i, ‖g i‖) := by
    rw [BosonNParticleSpaceAlg.inner_eq h n]
    change RCLike.re (bosonSectorInner h n (SymmetricPower.tprod ℂ g)
      (SymmetricPower.tprod ℂ g)) ≤ _
    rw [bosonSectorInner_tprod_tprod h n g g]
    exact (RCLike.re_le_norm _).trans (bosonGramPerm_abs_le h g g)
  have h1 : ‖tprodAlg h n g‖ ^ 2 ≤ ((n.factorial : ℝ) * ∏ i, ‖g i‖) ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    calc _ ≤ (n.factorial : ℝ) * (∏ i, ‖g i‖) * (∏ i, ‖g i‖) := hre
      _ ≤ ((n.factorial : ℝ) * ∏ i, ‖g i‖) ^ 2 := by nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1

private lemma continuous_tprodAlg (n : ℕ) : Continuous (tprodAlg h n) :=
  MultilinearMap.continuous_of_bound (tprodAlg h n) (n.factorial : ℝ) (norm_tprodAlg_le h n)

theorem _root_.PhysProof.BosonNParticleSpaceAlg.separableSpace
    [TopologicalSpace.SeparableSpace h] (n : ℕ) :
    TopologicalSpace.SeparableSpace (BosonNParticleSpaceAlg h n) := by
  have hr : TopologicalSpace.IsSeparable (Set.range (tprodAlg h n)) :=
    TopologicalSpace.isSeparable_range (continuous_tprodAlg h n)
  have hs : TopologicalSpace.IsSeparable ((Submodule.span ℂ (Set.range (tprodAlg h n)) :
        Submodule ℂ (BosonNParticleSpaceAlg h n)) : Set (BosonNParticleSpaceAlg h n)) :=
    hr.span
  have htop : (Submodule.span ℂ (Set.range (tprodAlg h n)) :
        Submodule ℂ (BosonNParticleSpaceAlg h n)) = ⊤ :=
    SymmetricPower.span_tprod_eq_top ℂ (Fin n) h
  rw [htop, Submodule.top_coe] at hs
  exact TopologicalSpace.isSeparable_univ_iff.1 hs

instance _root_.PhysProof.BosonNParticleSpace.instSeparableSpace
    [TopologicalSpace.SeparableSpace h] (n : ℕ) :
    TopologicalSpace.SeparableSpace (BosonNParticleSpace h n) :=
  haveI := BosonNParticleSpaceAlg.separableSpace h n
  inferInstanceAs (TopologicalSpace.SeparableSpace
    (UniformSpace.Completion (BosonNParticleSpaceAlg h n)))

theorem _root_.PhysProof.BosonNParticleSpace.separableSpace
    [TopologicalSpace.SeparableSpace h] (n : ℕ) :
    TopologicalSpace.SeparableSpace (BosonNParticleSpace h n) :=
  BosonNParticleSpace.instSeparableSpace h n

instance instSeparableSpace [TopologicalSpace.SeparableSpace h] :
    TopologicalSpace.SeparableSpace (BoseFockSpace h) := by
  delta BoseFockSpace
  exact PhysProof.lp.separableSpace_of_countable ENNReal.ofNat_ne_top

theorem separableSpace [TopologicalSpace.SeparableSpace h] :
    TopologicalSpace.SeparableSpace (BoseFockSpace h) :=
  instSeparableSpace h

example [TopologicalSpace.SeparableSpace h] (n : ℕ) :
    TopologicalSpace.SeparableSpace (BosonNParticleSpaceAlg h n) :=
  BosonNParticleSpaceAlg.separableSpace h n
example [TopologicalSpace.SeparableSpace h] (n : ℕ) :
    TopologicalSpace.SeparableSpace (BosonNParticleSpace h n) := inferInstance
example [TopologicalSpace.SeparableSpace h] (n : ℕ) :
    @TopologicalSpace.SeparableSpace (BosonNParticleSpace h n)
      (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
        (@SeminormedAddCommGroup.toPseudoMetricSpace _
          (@NormedAddCommGroup.toSeminormedAddCommGroup _
            (BosonNParticleSpace.instNormedAddCommGroup h n))))) :=
  inferInstance
example [TopologicalSpace.SeparableSpace h] (n : ℕ) :
    @TopologicalSpace.SeparableSpace (BosonNParticleSpace h n)
      (BosonNParticleSpace.instUniformSpace h n).toTopologicalSpace :=
  inferInstance
example [TopologicalSpace.SeparableSpace h] :
    TopologicalSpace.SeparableSpace (BoseFockSpace h) := inferInstance
example [TopologicalSpace.SeparableSpace h] :
    SecondCountableTopology (BoseFockSpace h) := inferInstance

assert_no_sorry PhysProof.BosonNParticleSpaceAlg.separableSpace
assert_no_sorry PhysProof.BosonNParticleSpace.separableSpace
assert_no_sorry PhysProof.BoseFockSpace.separableSpace
assert_pure_kernel PhysProof.BosonNParticleSpaceAlg.separableSpace
assert_pure_kernel PhysProof.BosonNParticleSpace.separableSpace
assert_pure_kernel PhysProof.BoseFockSpace.separableSpace

private lemma bosonSectorInner_add_left (n : ℕ)
    (x y z : BosonNParticleSpaceAlg h n) :
    bosonSectorInner h n (x + y) z =
    bosonSectorInner h n x z + bosonSectorInner h n y z := by
  cases n with
  | zero =>
    change bosonZeroInner h (x + y) z = bosonZeroInner h x z + bosonZeroInner h y z
    unfold bosonZeroInner
    have hadd : symZeroToℂ h (x + y) = symZeroToℂ h x + symZeroToℂ h y := map_add _ x y
    rw [hadd, map_add, add_mul]
  | succ k =>
    change bosonSymInner h (x + y) z = bosonSymInner h x z + bosonSymInner h y z
    change conjGramOnSym_left h z (x + y) = conjGramOnSym_left h z x + conjGramOnSym_left h z y
    exact (conjGramOnSym_left h z).map_add x y

private lemma bosonSectorInner_smul_left (n : ℕ) (r : ℂ)
    (x y : BosonNParticleSpaceAlg h n) :
    bosonSectorInner h n (r • x) y =
    starRingEnd ℂ r * bosonSectorInner h n x y := by
  cases n with
  | zero =>
    change bosonZeroInner h (r • x) y = starRingEnd ℂ r * bosonZeroInner h x y
    unfold bosonZeroInner
    conv_lhs => rw [show symZeroToℂ h (r • x) = r * symZeroToℂ h x from symZeroToℂ_smul h r x]
    rw [map_mul, mul_assoc]
  | succ k =>
    change bosonSymInner h (r • x) y = starRingEnd ℂ r * bosonSymInner h x y
    change conjGramOnSym_left h y (r • x) = starRingEnd ℂ r * conjGramOnSym_left h y x
    exact conjGramOnSym_left_smul h y r x

private lemma bosonSectorInner_conj_symm (n : ℕ)
    (x y : BosonNParticleSpaceAlg h n) :
    starRingEnd ℂ (bosonSectorInner h n y x) = bosonSectorInner h n x y := by
  cases n with
  | zero =>
    change starRingEnd ℂ (bosonZeroInner h y x) = bosonZeroInner h x y
    unfold bosonZeroInner
    simp [map_mul, mul_comm]
  | succ k =>
    change starRingEnd ℂ (bosonSymInner h y x) = bosonSymInner h x y
    change starRingEnd ℂ (conjGramOnSym_left h x y) = conjGramOnSym_left h y x
    exact conjGramOnSym_left_conj_symm h x y

private lemma bosonSectorInner_add_right (n : ℕ)
    (x y z : BosonNParticleSpaceAlg h n) :
    bosonSectorInner h n x (y + z) =
    bosonSectorInner h n x y + bosonSectorInner h n x z := by
  have h1 := bosonSectorInner_conj_symm h n x (y + z)
  have h2 := bosonSectorInner_add_left h n y z x
  have h3 := bosonSectorInner_conj_symm h n x y
  have h4 := bosonSectorInner_conj_symm h n x z
  rw [← h1, h2, map_add, h3, h4]

private lemma bosonSectorInner_smul_right (n : ℕ) (r : ℂ)
    (x y : BosonNParticleSpaceAlg h n) :
    bosonSectorInner h n x (r • y) =
    r * bosonSectorInner h n x y := by
  have h1 := bosonSectorInner_conj_symm h n x (r • y)
  have h2 := bosonSectorInner_smul_left h n r y x
  have h3 := bosonSectorInner_conj_symm h n x y
  rw [← h1, h2, map_mul, Complex.conj_conj, h3]

set_option backward.isDefEq.respectTransparency false in
theorem annihilationComponent_adjoint (f : h) (n : ℕ)
    (ψ : BosonNParticleSpaceAlg h n) (φ : BosonNParticleSpaceAlg h (n + 1)) :
    @inner ℂ _ (BosonNParticleSpaceAlg.instInnerProductSpace h (n + 1)).toInner
      (creationComponent h f n ψ) φ =
    @inner ℂ _ (BosonNParticleSpaceAlg.instInnerProductSpace h n).toInner
      ψ (annihilationComponent h f n φ) := by
  rw [BosonNParticleSpaceAlg.inner_eq, BosonNParticleSpaceAlg.inner_eq]
  suffices H : ∀ (a : ⨂[ℂ] (_ : Fin n), h) (b : ⨂[ℂ] (_ : Fin (n + 1)), h),
      bosonSectorInner h (n + 1)
        (creationComponent h f n
          ((addConGen (SymmetricPower.Rel ℂ (Fin n) h)).mk' a))
        ((addConGen (SymmetricPower.Rel ℂ (Fin (n + 1)) h)).mk' b) =
      bosonSectorInner h n
        ((addConGen (SymmetricPower.Rel ℂ (Fin n) h)).mk' a)
        (annihilationComponent h f n
          ((addConGen (SymmetricPower.Rel ℂ (Fin (n + 1)) h)).mk' b)) by
    induction ψ using AddCon.induction_on with
    | H a =>
      induction φ using AddCon.induction_on with
      | H b => exact H a b
  intro a
  refine a.induction_on' (fun {c g} => ?_) (fun {a₁ a₂} iha₁ iha₂ => ?_)
  ·
    intro b
    refine b.induction_on' (fun {d k} => ?_) (fun {b₁ b₂} ihb₁ ihb₂ => ?_)
    ·
      have h_mk_tprodCoeff_g :
          ((addConGen (SymmetricPower.Rel ℂ (Fin n) h)).mk'
              (PiTensorProduct.tprodCoeff ℂ c g) :
            BosonNParticleSpaceAlg h n) = c • SymmetricPower.tprod ℂ g := by
        rw [PiTensorProduct.tprodCoeff_eq_smul_tprod]
        rfl
      have h_mk_tprodCoeff_k :
          ((addConGen (SymmetricPower.Rel ℂ (Fin (n + 1)) h)).mk'
              (PiTensorProduct.tprodCoeff ℂ d k) :
            BosonNParticleSpaceAlg h (n + 1)) = d • SymmetricPower.tprod ℂ k := by
        rw [PiTensorProduct.tprodCoeff_eq_smul_tprod]
        rfl
      rw [h_mk_tprodCoeff_g, h_mk_tprodCoeff_k]
      have h_cre_smul : (creationComponent h f n) (c • SymmetricPower.tprod ℂ g) =
          c • (creationComponent h f n) (SymmetricPower.tprod ℂ g) :=
        LinearMap.map_smul (creationComponent h f n) c (SymmetricPower.tprod ℂ g)
      have h_ann_smul : (annihilationComponent h f n) (d • SymmetricPower.tprod ℂ k) =
          d • (annihilationComponent h f n) (SymmetricPower.tprod ℂ k) :=
        LinearMap.map_smul (annihilationComponent h f n) d (SymmetricPower.tprod ℂ k)
      rw [h_cre_smul, h_ann_smul]
      have hcre : (creationComponent h f n) (SymmetricPower.tprod ℂ g) =
          SymmetricPower.tprod ℂ (Fin.cons f g) := creationFun_tprod h f n g
      have hann : (annihilationComponent h f n) (SymmetricPower.tprod ℂ k) =
          ∑ j : Fin (n + 1), @inner ℂ h _ f (k j) •
            SymmetricPower.tprod ℂ (fun i => k (j.succAbove i)) :=
        annihilationFun_tprod h f n k
      rw [hcre, hann]
      have h_lhs_sesqui :
          bosonSectorInner h (n + 1) (c • SymmetricPower.tprod ℂ (Fin.cons f g))
            (d • SymmetricPower.tprod ℂ k) =
          starRingEnd ℂ c * (d *
            bosonSectorInner h (n + 1) (SymmetricPower.tprod ℂ (Fin.cons f g))
              (SymmetricPower.tprod ℂ k)) := by
        calc bosonSectorInner h (n + 1) (c • SymmetricPower.tprod ℂ (Fin.cons f g))
              (d • SymmetricPower.tprod ℂ k)
            = starRingEnd ℂ c * bosonSectorInner h (n + 1)
                (SymmetricPower.tprod ℂ (Fin.cons f g))
                (d • SymmetricPower.tprod ℂ k) := by
              exact bosonSectorInner_smul_left h (n + 1) c
                (SymmetricPower.tprod ℂ (Fin.cons f g)) (d • SymmetricPower.tprod ℂ k)
          _ = starRingEnd ℂ c * (d * bosonSectorInner h (n + 1)
                (SymmetricPower.tprod ℂ (Fin.cons f g))
                (SymmetricPower.tprod ℂ k)) := by
              congr 1
              exact bosonSectorInner_smul_right h (n + 1) d
                (SymmetricPower.tprod ℂ (Fin.cons f g)) (SymmetricPower.tprod ℂ k)
      have h_rhs_sesqui :
          bosonSectorInner h n (c • SymmetricPower.tprod ℂ g)
            (d • (∑ j : Fin (n + 1), @inner ℂ h _ f (k j) •
              SymmetricPower.tprod ℂ (fun i => k (j.succAbove i)))) =
          starRingEnd ℂ c * (d *
            bosonSectorInner h n (SymmetricPower.tprod ℂ g)
              (∑ j : Fin (n + 1), @inner ℂ h _ f (k j) •
                SymmetricPower.tprod ℂ (fun i => k (j.succAbove i)))) := by
        calc bosonSectorInner h n (c • SymmetricPower.tprod ℂ g)
              (d • (∑ j : Fin (n + 1), @inner ℂ h _ f (k j) •
                SymmetricPower.tprod ℂ (fun i => k (j.succAbove i))))
            = starRingEnd ℂ c * bosonSectorInner h n (SymmetricPower.tprod ℂ g)
                (d • (∑ j : Fin (n + 1), @inner ℂ h _ f (k j) •
                  SymmetricPower.tprod ℂ (fun i => k (j.succAbove i)))) := by
              exact bosonSectorInner_smul_left h n c (SymmetricPower.tprod ℂ g)
                (d • (∑ j : Fin (n + 1), @inner ℂ h _ f (k j) •
                  SymmetricPower.tprod ℂ (fun i => k (j.succAbove i))))
          _ = starRingEnd ℂ c * (d * bosonSectorInner h n (SymmetricPower.tprod ℂ g)
                (∑ j : Fin (n + 1), @inner ℂ h _ f (k j) •
                  SymmetricPower.tprod ℂ (fun i => k (j.succAbove i)))) := by
              congr 1
              exact bosonSectorInner_smul_right h n d (SymmetricPower.tprod ℂ g)
                (∑ j : Fin (n + 1), @inner ℂ h _ f (k j) •
                  SymmetricPower.tprod ℂ (fun i => k (j.succAbove i)))
      have hsum : bosonSectorInner h n (SymmetricPower.tprod ℂ g)
            (∑ j : Fin (n + 1), @inner ℂ h _ f (k j) •
              SymmetricPower.tprod ℂ (fun i => k (j.succAbove i))) =
          ∑ j : Fin (n + 1), @inner ℂ h _ f (k j) *
            bosonGramPerm h g (fun i => k (j.succAbove i)) := by
        induction (Finset.univ : Finset (Fin (n + 1))) using Finset.induction with
        | empty =>
          simp only [Finset.sum_empty]
          have h_add_self :
              bosonSectorInner h n (SymmetricPower.tprod ℂ g) (0 + 0) =
              bosonSectorInner h n (SymmetricPower.tprod ℂ g) 0 +
              bosonSectorInner h n (SymmetricPower.tprod ℂ g) 0 :=
            bosonSectorInner_add_right h n (SymmetricPower.tprod ℂ g) 0 0
          rw [add_zero] at h_add_self
          have : bosonSectorInner h n (SymmetricPower.tprod ℂ g) 0 = 0 := by
            have := sub_eq_zero.mpr h_add_self
            linear_combination - this
          exact this
        | @insert j s hjs ih =>
          rw [Finset.sum_insert hjs]
          rw [bosonSectorInner_add_right]
          rw [Finset.sum_insert hjs]
          have h1 : bosonSectorInner h n (SymmetricPower.tprod ℂ g)
                (@inner ℂ h _ f (k j) • SymmetricPower.tprod ℂ (fun i => k (j.succAbove i))) =
              @inner ℂ h _ f (k j) * bosonGramPerm h g (fun i => k (j.succAbove i)) := by
            calc bosonSectorInner h n (SymmetricPower.tprod ℂ g)
                  (@inner ℂ h _ f (k j) • SymmetricPower.tprod ℂ (fun i => k (j.succAbove i)))
                = @inner ℂ h _ f (k j) * bosonSectorInner h n (SymmetricPower.tprod ℂ g)
                    (SymmetricPower.tprod ℂ (fun i => k (j.succAbove i))) :=
                  bosonSectorInner_smul_right h n (@inner ℂ h _ f (k j))
                    (SymmetricPower.tprod ℂ g)
                    (SymmetricPower.tprod ℂ (fun i => k (j.succAbove i)))
              _ = @inner ℂ h _ f (k j) * bosonGramPerm h g (fun i => k (j.succAbove i)) := by
                  rw [bosonSectorInner_tprod_tprod]
          exact congr_arg₂ (· + ·) h1 ih
      calc bosonSectorInner h (n + 1)
            (c • SymmetricPower.tprod ℂ (Fin.cons f g))
            (d • SymmetricPower.tprod ℂ k)
          = starRingEnd ℂ c * (d *
              bosonSectorInner h (n + 1) (SymmetricPower.tprod ℂ (Fin.cons f g))
                (SymmetricPower.tprod ℂ k)) := h_lhs_sesqui
        _ = starRingEnd ℂ c * (d * bosonGramPerm h (Fin.cons f g) k) := by
            rw [bosonSectorInner_tprod_tprod]
        _ = starRingEnd ℂ c * (d * ∑ j : Fin (n + 1), @inner ℂ h _ f (k j) *
              bosonGramPerm h g (fun i => k (j.succAbove i))) := by
            rw [bosonGramPerm_cons_laplace]
        _ = starRingEnd ℂ c * (d * bosonSectorInner h n (SymmetricPower.tprod ℂ g)
              (∑ j : Fin (n + 1), @inner ℂ h _ f (k j) •
                SymmetricPower.tprod ℂ (fun i => k (j.succAbove i)))) := by
            rw [hsum]
        _ = bosonSectorInner h n (c • SymmetricPower.tprod ℂ g)
              (d • (∑ j : Fin (n + 1), @inner ℂ h _ f (k j) •
                SymmetricPower.tprod ℂ (fun i => k (j.succAbove i)))) :=
          h_rhs_sesqui.symm
    ·
      set mkb₁ : BosonNParticleSpaceAlg h (n + 1) :=
        (addConGen (SymmetricPower.Rel ℂ (Fin (n + 1)) h)).mk' b₁ with hmkb₁_def
      set mkb₂ : BosonNParticleSpaceAlg h (n + 1) :=
        (addConGen (SymmetricPower.Rel ℂ (Fin (n + 1)) h)).mk' b₂ with hmkb₂_def
      set mka : BosonNParticleSpaceAlg h n :=
        (addConGen (SymmetricPower.Rel ℂ (Fin n) h)).mk'
          (PiTensorProduct.tprodCoeff ℂ c g) with hmka_def
      have h_mk_add :
          ((addConGen (SymmetricPower.Rel ℂ (Fin (n + 1)) h)).mk' (b₁ + b₂) :
              BosonNParticleSpaceAlg h (n + 1)) = mkb₁ + mkb₂ :=
        (AddCon.mk' _).map_add b₁ b₂
      have h_ann_add :
          (annihilationComponent h f n) (mkb₁ + mkb₂) =
          (annihilationComponent h f n) mkb₁ +
          (annihilationComponent h f n) mkb₂ :=
        LinearMap.map_add (annihilationComponent h f n) _ _
      rw [h_mk_add, h_ann_add,
          bosonSectorInner_add_right h (n + 1) _ mkb₁ mkb₂,
          bosonSectorInner_add_right h n mka _ _]
      exact congr_arg₂ (· + ·) ihb₁ ihb₂
  ·
    intro b
    set mka₁ : BosonNParticleSpaceAlg h n :=
      (addConGen (SymmetricPower.Rel ℂ (Fin n) h)).mk' a₁ with hmka₁_def
    set mka₂ : BosonNParticleSpaceAlg h n :=
      (addConGen (SymmetricPower.Rel ℂ (Fin n) h)).mk' a₂ with hmka₂_def
    set mkb : BosonNParticleSpaceAlg h (n + 1) :=
      (addConGen (SymmetricPower.Rel ℂ (Fin (n + 1)) h)).mk' b with hmkb_def
    have h_mk_add :
        ((addConGen (SymmetricPower.Rel ℂ (Fin n) h)).mk' (a₁ + a₂) :
            BosonNParticleSpaceAlg h n) = mka₁ + mka₂ :=
      (AddCon.mk' _).map_add a₁ a₂
    have h_cre_add :
        (creationComponent h f n) (mka₁ + mka₂) =
        (creationComponent h f n) mka₁ +
        (creationComponent h f n) mka₂ :=
      LinearMap.map_add (creationComponent h f n) _ _
    rw [h_mk_add, h_cre_add,
        bosonSectorInner_add_left h (n + 1) _ _ mkb,
        bosonSectorInner_add_left h n mka₁ mka₂ _]
    exact congr_arg₂ (· + ·) (iha₁ b) (iha₂ b)

private lemma cons_comp_succAbove_succ {α : Type*} (f : α) {n : ℕ}
    (g : Fin (n + 1) → α) (j : Fin (n + 1)) :
    (Fin.cons f g) ∘ Fin.succAbove (Fin.succ j) = Fin.cons f (g ∘ Fin.succAbove j) := by
  funext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  ·
    simp [Fin.succ_succAbove_zero]
  ·
    simp [Fin.succ_succAbove_succ]

private def prependCons {α : Type*} {n : ℕ} (f : α) (g : Fin n → α) :
    Fin (n + 1) → α :=
  Fin.cons f g

private lemma prependCons_eq_cons {α : Type*} {n : ℕ} (f : α) (g : Fin n → α) :
    prependCons f g = Fin.cons f g := rfl

@[simp] private lemma prependCons_zero {α : Type*} {n : ℕ} (f : α) (g : Fin n → α) :
    prependCons f g 0 = f := rfl

@[simp] private lemma prependCons_succ {α : Type*} {n : ℕ} (f : α) (g : Fin n → α)
    (i : Fin n) : prependCons f g i.succ = g i := rfl

private lemma prependCons_comp_succAbove_succ {α : Type*} (f : α) {n : ℕ}
    (g : Fin (n + 1) → α) (j : Fin (n + 1)) :
    prependCons f g ∘ Fin.succAbove (Fin.succ j) =
      prependCons f (g ∘ Fin.succAbove j) :=
  cons_comp_succAbove_succ f g j

private lemma bosonGramPerm_g_cons {n : ℕ}
    (g : Fin (n + 1) → h) (f : h) (h' : Fin n → h) :
    bosonGramPerm h g (Fin.cons f h')
      = ∑ k : Fin (n + 1), starRingEnd ℂ (@inner ℂ h _ f (g k))
          * bosonGramPerm h (g ∘ Fin.succAbove k) h' := by
  rw [← bosonGramPerm_conj h (Fin.cons f h') g,
      bosonGramPerm_cons_laplace h f h' g, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul]
  congr 1
  exact bosonGramPerm_conj h h' (fun i => g (Fin.succAbove k i))

private lemma bosonSectorInner_zero_left (n : ℕ) (y : BosonNParticleSpaceAlg h n) :
    bosonSectorInner h n (0 : BosonNParticleSpaceAlg h n) y = 0 := by
  have hadd : bosonSectorInner h n (0 : BosonNParticleSpaceAlg h n) y =
              bosonSectorInner h n 0 y + bosonSectorInner h n 0 y := by
    nth_rw 1 [show (0 : BosonNParticleSpaceAlg h n) = 0 + 0 from (zero_add _).symm]
    exact bosonSectorInner_add_left h n 0 0 y
  have : bosonSectorInner h n 0 y + 0 = bosonSectorInner h n 0 y + bosonSectorInner h n 0 y := by
    rw [add_zero]; exact hadd
  exact (add_left_cancel this).symm

private lemma bosonSectorInner_zero_right (n : ℕ) (x : BosonNParticleSpaceAlg h n) :
    bosonSectorInner h n x (0 : BosonNParticleSpaceAlg h n) = 0 := by
  have hcs := bosonSectorInner_conj_symm h n x 0
  rw [bosonSectorInner_zero_left h n x, map_zero] at hcs
  exact hcs.symm

private lemma bosonSectorInner_sum_left {ι : Type*} (n : ℕ) (s : Finset ι)
    (φ : ι → BosonNParticleSpaceAlg h n) (ψ : BosonNParticleSpaceAlg h n) :
    bosonSectorInner h n (∑ i ∈ s, φ i) ψ =
      ∑ i ∈ s, bosonSectorInner h n (φ i) ψ := by
  classical
  induction s using Finset.induction with
  | empty => simp [bosonSectorInner_zero_left h n ψ]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
        bosonSectorInner_add_left, ih]

private lemma bosonSectorInner_sum_right {ι : Type*} (n : ℕ) (s : Finset ι)
    (ψ : BosonNParticleSpaceAlg h n) (φ : ι → BosonNParticleSpaceAlg h n) :
    bosonSectorInner h n ψ (∑ i ∈ s, φ i) =
      ∑ i ∈ s, bosonSectorInner h n ψ (φ i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [bosonSectorInner_zero_right h n ψ]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
        bosonSectorInner_add_right, ih]

set_option backward.isDefEq.respectTransparency false in
private lemma bosonSectorInner_annihilation_self_pure_tensor
    {n : ℕ} (f : h) (g : Fin (n + 1) → h) :
    bosonSectorInner h n
        (annihilationComponent h f n (SymmetricPower.tprod ℂ g))
        (annihilationComponent h f n (SymmetricPower.tprod ℂ g))
      = ∑ k1 : Fin (n + 1), ∑ k2 : Fin (n + 1),
          starRingEnd ℂ (@inner ℂ h _ f (g k1)) * @inner ℂ h _ f (g k2)
            * bosonGramPerm h (g ∘ Fin.succAbove k1) (g ∘ Fin.succAbove k2) := by
  have ha : annihilationComponent h f n (SymmetricPower.tprod ℂ g)
      = ∑ j : Fin (n + 1),
          @inner ℂ h _ f (g j) • SymmetricPower.tprod ℂ (fun i => g (j.succAbove i)) := by
    change annihilationFun h f n (SymmetricPower.tprod ℂ g) = _
    exact annihilationFun_tprod h f n g
  rw [ha]
  have hexpand_right : ∀ k1 : Fin (n + 1),
      bosonSectorInner h n
          (@inner ℂ h _ f (g k1) •
            SymmetricPower.tprod ℂ (fun i => g (k1.succAbove i)))
          (∑ k2 : Fin (n + 1), @inner ℂ h _ f (g k2) •
            SymmetricPower.tprod ℂ (fun i => g (k2.succAbove i)))
        = ∑ k2 : Fin (n + 1),
            starRingEnd ℂ (@inner ℂ h _ f (g k1)) * @inner ℂ h _ f (g k2)
              * bosonGramPerm h (g ∘ Fin.succAbove k1) (g ∘ Fin.succAbove k2) := by
    intro k1
    induction (Finset.univ : Finset (Fin (n + 1))) using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      rw [bosonSectorInner_zero_right]
    | @insert kk s hks ih =>
      rw [Finset.sum_insert hks, bosonSectorInner_add_right, ih,
          Finset.sum_insert hks]
      have hsingle : bosonSectorInner h n
            (@inner ℂ h _ f (g k1) •
              SymmetricPower.tprod ℂ (fun i => g (k1.succAbove i)))
            (@inner ℂ h _ f (g kk) •
              SymmetricPower.tprod ℂ (fun i => g (kk.succAbove i)))
          = starRingEnd ℂ (@inner ℂ h _ f (g k1)) * @inner ℂ h _ f (g kk)
              * bosonGramPerm h (g ∘ Fin.succAbove k1) (g ∘ Fin.succAbove kk) := by
        calc bosonSectorInner h n
              (@inner ℂ h _ f (g k1) •
                SymmetricPower.tprod ℂ (fun i => g (k1.succAbove i)))
              (@inner ℂ h _ f (g kk) •
                SymmetricPower.tprod ℂ (fun i => g (kk.succAbove i)))
            = starRingEnd ℂ (@inner ℂ h _ f (g k1)) *
                bosonSectorInner h n
                  (SymmetricPower.tprod ℂ (fun i => g (k1.succAbove i)))
                  (@inner ℂ h _ f (g kk) •
                    SymmetricPower.tprod ℂ (fun i => g (kk.succAbove i))) :=
              bosonSectorInner_smul_left h n _ _ _
          _ = starRingEnd ℂ (@inner ℂ h _ f (g k1)) *
              (@inner ℂ h _ f (g kk) *
                bosonSectorInner h n
                  (SymmetricPower.tprod ℂ (fun i => g (k1.succAbove i)))
                  (SymmetricPower.tprod ℂ (fun i => g (kk.succAbove i)))) := by
              congr 1
              exact bosonSectorInner_smul_right h n _ _ _
          _ = starRingEnd ℂ (@inner ℂ h _ f (g k1)) *
              (@inner ℂ h _ f (g kk) *
                bosonGramPerm h (g ∘ Fin.succAbove k1) (g ∘ Fin.succAbove kk)) := by
              congr 2
              exact bosonSectorInner_tprod_tprod h n _ _
          _ = starRingEnd ℂ (@inner ℂ h _ f (g k1)) * @inner ℂ h _ f (g kk)
                * bosonGramPerm h (g ∘ Fin.succAbove k1) (g ∘ Fin.succAbove kk) := by
              ring
      rw [hsingle]
  suffices H : ∀ t : Finset (Fin (n + 1)),
      bosonSectorInner h n
          (∑ k1 ∈ t, @inner ℂ h _ f (g k1) •
            SymmetricPower.tprod ℂ (fun i => g (k1.succAbove i)))
          (∑ k2 : Fin (n + 1), @inner ℂ h _ f (g k2) •
            SymmetricPower.tprod ℂ (fun i => g (k2.succAbove i)))
        = ∑ k1 ∈ t, ∑ k2 : Fin (n + 1),
            starRingEnd ℂ (@inner ℂ h _ f (g k1)) * @inner ℂ h _ f (g k2)
              * bosonGramPerm h (g ∘ Fin.succAbove k1) (g ∘ Fin.succAbove k2) from
    H Finset.univ
  intro t
  induction t using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    rw [bosonSectorInner_zero_left]
  | @insert kk s hks ih =>
    rw [Finset.sum_insert hks, bosonSectorInner_add_left, ih,
        Finset.sum_insert hks]
    congr 1
    exact hexpand_right kk

set_option backward.isDefEq.respectTransparency false in
private lemma bosonSectorInner_annihilation_pure_tensor_off_diag
    {n : ℕ} (f : h) (g k : Fin (n + 1) → h) :
    bosonSectorInner h n
        (annihilationComponent h f n (SymmetricPower.tprod ℂ g))
        (annihilationComponent h f n (SymmetricPower.tprod ℂ k))
      = ∑ k1 : Fin (n + 1), ∑ k2 : Fin (n + 1),
          starRingEnd ℂ (@inner ℂ h _ f (g k1)) * @inner ℂ h _ f (k k2)
            * bosonGramPerm h (g ∘ Fin.succAbove k1) (k ∘ Fin.succAbove k2) := by
  have ha_left : annihilationComponent h f n (SymmetricPower.tprod ℂ g)
      = ∑ j : Fin (n + 1),
          @inner ℂ h _ f (g j) • SymmetricPower.tprod ℂ (fun i => g (j.succAbove i)) := by
    change annihilationFun h f n (SymmetricPower.tprod ℂ g) = _
    exact annihilationFun_tprod h f n g
  have ha_right : annihilationComponent h f n (SymmetricPower.tprod ℂ k)
      = ∑ j : Fin (n + 1),
          @inner ℂ h _ f (k j) • SymmetricPower.tprod ℂ (fun i => k (j.succAbove i)) := by
    change annihilationFun h f n (SymmetricPower.tprod ℂ k) = _
    exact annihilationFun_tprod h f n k
  rw [ha_left, ha_right]
  have hexpand_right : ∀ k1 : Fin (n + 1),
      bosonSectorInner h n
          (@inner ℂ h _ f (g k1) •
            SymmetricPower.tprod ℂ (fun i => g (k1.succAbove i)))
          (∑ k2 : Fin (n + 1), @inner ℂ h _ f (k k2) •
            SymmetricPower.tprod ℂ (fun i => k (k2.succAbove i)))
        = ∑ k2 : Fin (n + 1),
            starRingEnd ℂ (@inner ℂ h _ f (g k1)) * @inner ℂ h _ f (k k2)
              * bosonGramPerm h (g ∘ Fin.succAbove k1) (k ∘ Fin.succAbove k2) := by
    intro k1
    induction (Finset.univ : Finset (Fin (n + 1))) using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      rw [bosonSectorInner_zero_right]
    | @insert kk s hks ih =>
      rw [Finset.sum_insert hks, bosonSectorInner_add_right, ih,
          Finset.sum_insert hks]
      have hsingle : bosonSectorInner h n
            (@inner ℂ h _ f (g k1) •
              SymmetricPower.tprod ℂ (fun i => g (k1.succAbove i)))
            (@inner ℂ h _ f (k kk) •
              SymmetricPower.tprod ℂ (fun i => k (kk.succAbove i)))
          = starRingEnd ℂ (@inner ℂ h _ f (g k1)) * @inner ℂ h _ f (k kk)
              * bosonGramPerm h (g ∘ Fin.succAbove k1) (k ∘ Fin.succAbove kk) := by
        calc bosonSectorInner h n
              (@inner ℂ h _ f (g k1) •
                SymmetricPower.tprod ℂ (fun i => g (k1.succAbove i)))
              (@inner ℂ h _ f (k kk) •
                SymmetricPower.tprod ℂ (fun i => k (kk.succAbove i)))
            = starRingEnd ℂ (@inner ℂ h _ f (g k1)) *
                bosonSectorInner h n
                  (SymmetricPower.tprod ℂ (fun i => g (k1.succAbove i)))
                  (@inner ℂ h _ f (k kk) •
                    SymmetricPower.tprod ℂ (fun i => k (kk.succAbove i))) :=
              bosonSectorInner_smul_left h n _ _ _
          _ = starRingEnd ℂ (@inner ℂ h _ f (g k1)) *
              (@inner ℂ h _ f (k kk) *
                bosonSectorInner h n
                  (SymmetricPower.tprod ℂ (fun i => g (k1.succAbove i)))
                  (SymmetricPower.tprod ℂ (fun i => k (kk.succAbove i)))) := by
              congr 1
              exact bosonSectorInner_smul_right h n _ _ _
          _ = starRingEnd ℂ (@inner ℂ h _ f (g k1)) *
              (@inner ℂ h _ f (k kk) *
                bosonGramPerm h (g ∘ Fin.succAbove k1) (k ∘ Fin.succAbove kk)) := by
              congr 2
              exact bosonSectorInner_tprod_tprod h n _ _
          _ = starRingEnd ℂ (@inner ℂ h _ f (g k1)) * @inner ℂ h _ f (k kk)
                * bosonGramPerm h (g ∘ Fin.succAbove k1) (k ∘ Fin.succAbove kk) := by
              ring
      rw [hsingle]
  suffices H : ∀ t : Finset (Fin (n + 1)),
      bosonSectorInner h n
          (∑ k1 ∈ t, @inner ℂ h _ f (g k1) •
            SymmetricPower.tprod ℂ (fun i => g (k1.succAbove i)))
          (∑ k2 : Fin (n + 1), @inner ℂ h _ f (k k2) •
            SymmetricPower.tprod ℂ (fun i => k (k2.succAbove i)))
        = ∑ k1 ∈ t, ∑ k2 : Fin (n + 1),
            starRingEnd ℂ (@inner ℂ h _ f (g k1)) * @inner ℂ h _ f (k k2)
              * bosonGramPerm h (g ∘ Fin.succAbove k1) (k ∘ Fin.succAbove k2) from
    H Finset.univ
  intro t
  induction t using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    rw [bosonSectorInner_zero_left]
  | @insert kk s hks ih =>
    rw [Finset.sum_insert hks, bosonSectorInner_add_left, ih,
        Finset.sum_insert hks]
    congr 1
    exact hexpand_right kk

private lemma bosonGramPerm_cons_self_decomp {n : ℕ}
    (f : h) (g : Fin (n + 1) → h) :
    bosonGramPerm h (Fin.cons f g) (Fin.cons f g)
      = @inner ℂ h _ f f * bosonGramPerm h g g
        + bosonSectorInner h n
            (annihilationComponent h f n (SymmetricPower.tprod ℂ g))
            (annihilationComponent h f n (SymmetricPower.tprod ℂ g)) := by
  rw [bosonGramPerm_cons_laplace h f g (Fin.cons f g)]
  rw [Fin.sum_univ_succ]
  rw [bosonSectorInner_annihilation_self_pure_tensor h f g]
  have h_j0 :
      @inner ℂ h _ f ((Fin.cons f g : Fin (n + 2) → h) 0) *
        bosonGramPerm h g (fun i =>
          (Fin.cons f g : Fin (n + 2) → h) ((0 : Fin (n + 2)).succAbove i))
      = @inner ℂ h _ f f * bosonGramPerm h g g := by
    have hg : (fun i : Fin (n + 1) =>
          (Fin.cons f g : Fin (n + 2) → h) ((0 : Fin (n + 2)).succAbove i)) = g := by
      funext i
      rw [Fin.zero_succAbove, Fin.cons_succ]
    rw [hg, Fin.cons_zero]
  rw [h_j0]
  rw [add_right_inj]
  have hsimp : ∀ j' : Fin (n + 1),
      @inner ℂ h _ f ((Fin.cons f g : Fin (n + 2) → h) j'.succ) *
        bosonGramPerm h g
          (fun i => (Fin.cons f g : Fin (n + 2) → h) (j'.succ.succAbove i))
      = ∑ k : Fin (n + 1),
          @inner ℂ h _ f (g j') *
            (starRingEnd ℂ (@inner ℂ h _ f (g k))
              * bosonGramPerm h (g ∘ Fin.succAbove k) (g ∘ Fin.succAbove j')) := by
    intro j'
    rw [Fin.cons_succ]
    have h_eta : (fun i : Fin (n + 1) =>
          (Fin.cons f g : Fin (n + 2) → h) (j'.succ.succAbove i))
        = Fin.cons f (g ∘ Fin.succAbove j') := cons_comp_succAbove_succ f g j'
    rw [h_eta, bosonGramPerm_g_cons h g f (g ∘ Fin.succAbove j'), Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun j' _ => hsimp j')]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k1 _
  apply Finset.sum_congr rfl
  intro k2 _
  ring

private lemma bosonGramPerm_cons_decomp_off_diag {n : ℕ}
    (f : h) (g k : Fin (n + 1) → h) :
    bosonGramPerm h (Fin.cons f g) (Fin.cons f k)
      = @inner ℂ h _ f f * bosonGramPerm h g k
        + bosonSectorInner h n
            (annihilationComponent h f n (SymmetricPower.tprod ℂ g))
            (annihilationComponent h f n (SymmetricPower.tprod ℂ k)) := by
  rw [bosonGramPerm_cons_laplace h f g (Fin.cons f k)]
  rw [Fin.sum_univ_succ]
  rw [bosonSectorInner_annihilation_pure_tensor_off_diag h f g k]
  have h_j0 :
      @inner ℂ h _ f ((Fin.cons f k : Fin (n + 2) → h) 0) *
        bosonGramPerm h g (fun i =>
          (Fin.cons f k : Fin (n + 2) → h) ((0 : Fin (n + 2)).succAbove i))
      = @inner ℂ h _ f f * bosonGramPerm h g k := by
    have hk : (fun i : Fin (n + 1) =>
          (Fin.cons f k : Fin (n + 2) → h) ((0 : Fin (n + 2)).succAbove i)) = k := by
      funext i
      rw [Fin.zero_succAbove, Fin.cons_succ]
    rw [hk, Fin.cons_zero]
  rw [h_j0]
  rw [add_right_inj]
  have hsimp : ∀ j' : Fin (n + 1),
      @inner ℂ h _ f ((Fin.cons f k : Fin (n + 2) → h) j'.succ) *
        bosonGramPerm h g
          (fun i => (Fin.cons f k : Fin (n + 2) → h) (j'.succ.succAbove i))
      = ∑ k1 : Fin (n + 1),
          @inner ℂ h _ f (k j') *
            (starRingEnd ℂ (@inner ℂ h _ f (g k1))
              * bosonGramPerm h (g ∘ Fin.succAbove k1) (k ∘ Fin.succAbove j')) := by
    intro j'
    rw [Fin.cons_succ]
    have h_eta : (fun i : Fin (n + 1) =>
          (Fin.cons f k : Fin (n + 2) → h) (j'.succ.succAbove i))
        = Fin.cons f (k ∘ Fin.succAbove j') := cons_comp_succAbove_succ f k j'
    rw [h_eta, bosonGramPerm_g_cons h g f (k ∘ Fin.succAbove j'), Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun j' _ => hsimp j')]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k1 _
  apply Finset.sum_congr rfl
  intro k2 _
  ring

private lemma creationComponent_tprod_sq_eq_gramPerm
    {n : ℕ} (f : h) (g : Fin n → h) :
    bosonSectorInner h (n + 1)
        (creationComponent h f n (SymmetricPower.tprod ℂ g))
        (creationComponent h f n (SymmetricPower.tprod ℂ g))
      = bosonGramPerm h (Fin.cons f g) (Fin.cons f g) := by
  show bosonSectorInner h (n + 1)
      (creationFun h f n (SymmetricPower.tprod ℂ g))
      (creationFun h f n (SymmetricPower.tprod ℂ g))
    = bosonGramPerm h (Fin.cons f g) (Fin.cons f g)
  rw [creationFun_tprod h f n g]
  exact bosonSectorInner_tprod_tprod h (n + 1) (Fin.cons f g) (Fin.cons f g)

private lemma creationComponent_tprod_inner_eq_gramPerm
    {n : ℕ} (f : h) (g k : Fin n → h) :
    bosonSectorInner h (n + 1)
        (creationComponent h f n (SymmetricPower.tprod ℂ g))
        (creationComponent h f n (SymmetricPower.tprod ℂ k))
      = bosonGramPerm h (Fin.cons f g) (Fin.cons f k) := by
  show bosonSectorInner h (n + 1)
      (creationFun h f n (SymmetricPower.tprod ℂ g))
      (creationFun h f n (SymmetricPower.tprod ℂ k))
    = bosonGramPerm h (Fin.cons f g) (Fin.cons f k)
  rw [creationFun_tprod h f n g, creationFun_tprod h f n k]
  exact bosonSectorInner_tprod_tprod h (n + 1) (Fin.cons f g) (Fin.cons f k)

private lemma creationComponent_tprod_sq_decomp
    {n : ℕ} (f : h) (g : Fin (n + 1) → h) :
    bosonSectorInner h (n + 2)
        (creationComponent h f (n + 1) (SymmetricPower.tprod ℂ g))
        (creationComponent h f (n + 1) (SymmetricPower.tprod ℂ g))
      = @inner ℂ h _ f f
          * bosonSectorInner h (n + 1)
              (SymmetricPower.tprod ℂ g) (SymmetricPower.tprod ℂ g)
        + bosonSectorInner h n
            (annihilationComponent h f n (SymmetricPower.tprod ℂ g))
            (annihilationComponent h f n (SymmetricPower.tprod ℂ g)) := by
  rw [creationComponent_tprod_sq_eq_gramPerm h f g,
      bosonGramPerm_cons_self_decomp h f g,
      ← bosonSectorInner_tprod_tprod h (n + 1) g g]

private lemma creationComponent_tprod_inner_decomp_off_diag
    {n : ℕ} (f : h) (g k : Fin (n + 1) → h) :
    bosonSectorInner h (n + 2)
        (creationComponent h f (n + 1) (SymmetricPower.tprod ℂ g))
        (creationComponent h f (n + 1) (SymmetricPower.tprod ℂ k))
      = @inner ℂ h _ f f
          * bosonSectorInner h (n + 1)
              (SymmetricPower.tprod ℂ g) (SymmetricPower.tprod ℂ k)
        + bosonSectorInner h n
            (annihilationComponent h f n (SymmetricPower.tprod ℂ g))
            (annihilationComponent h f n (SymmetricPower.tprod ℂ k)) := by
  rw [creationComponent_tprod_inner_eq_gramPerm h f g k,
      bosonGramPerm_cons_decomp_off_diag h f g k,
      ← bosonSectorInner_tprod_tprod h (n + 1) g k]

private lemma creationComponent_tprod_norm_sq_le
    {n : ℕ} (f : h) (g : Fin n → h) :
    ‖creationComponent h f n (SymmetricPower.tprod ℂ g)‖ ^ 2
      ≤ ((n + 1).factorial : ℝ) * ‖f‖ ^ 2 * (∏ i, ‖g i‖ ^ 2) := by
  rw [@norm_sq_eq_re_inner ℂ _ _ _
      (BosonNParticleSpaceAlg.instInnerProductSpace h (n + 1))
      (creationComponent h f n (SymmetricPower.tprod ℂ g))]
  have hsq : @inner ℂ _ (BosonNParticleSpaceAlg.instInnerProductSpace h (n + 1)).toInner
      (creationComponent h f n (SymmetricPower.tprod ℂ g))
      (creationComponent h f n (SymmetricPower.tprod ℂ g))
      = bosonGramPerm h (Fin.cons f g) (Fin.cons f g) :=
    creationComponent_tprod_sq_eq_gramPerm h f g
  rw [hsq]
  refine le_trans (RCLike.re_le_norm _) ?_
  refine le_trans (bosonGramPerm_abs_le h (Fin.cons f g) (Fin.cons f g)) ?_
  have hprod : (∏ i, ‖(Fin.cons f g : Fin (n + 1) → h) i‖) = ‖f‖ * ∏ i, ‖g i‖ := by
    rw [show (fun i : Fin (n + 1) => ‖(Fin.cons f g : Fin (n + 1) → h) i‖)
        = Fin.cons (‖f‖) (fun i => ‖g i‖) by
          funext i; refine Fin.cases ?_ ?_ i <;> simp]
    exact Fin.prod_cons ‖f‖ _
  rw [hprod]
  have hsq_g : (∏ i, ‖g i‖) ^ 2 = ∏ i, ‖g i‖ ^ 2 := by
    rw [← Finset.prod_pow]
  have heq : ((n + 1).factorial : ℝ) * (‖f‖ * ∏ i, ‖g i‖) * (‖f‖ * ∏ i, ‖g i‖)
      = ((n + 1).factorial : ℝ) * ‖f‖ ^ 2 * ∏ i, ‖g i‖ ^ 2 := by
    rw [← hsq_g]; ring
  exact heq.le

private lemma creationComponent_inner_decomp_general {n : ℕ}
    (f : h) (ψ η : BosonNParticleSpaceAlg h (n + 1)) :
    bosonSectorInner h (n + 2)
        (creationComponent h f (n + 1) ψ)
        (creationComponent h f (n + 1) η)
      = @inner ℂ h _ f f
          * bosonSectorInner h (n + 1) ψ η
        + bosonSectorInner h n
            (annihilationComponent h f n ψ)
            (annihilationComponent h f n η) := by
  suffices H : ∀ (a b : ⨂[ℂ] (_ : Fin (n + 1)), h),
      bosonSectorInner h (n + 2)
          (creationComponent h f (n + 1)
            ((addConGen (SymmetricPower.Rel ℂ (Fin (n + 1)) h)).mk' a))
          (creationComponent h f (n + 1)
            ((addConGen (SymmetricPower.Rel ℂ (Fin (n + 1)) h)).mk' b))
        = @inner ℂ h _ f f
            * bosonSectorInner h (n + 1)
                ((addConGen (SymmetricPower.Rel ℂ (Fin (n + 1)) h)).mk' a)
                ((addConGen (SymmetricPower.Rel ℂ (Fin (n + 1)) h)).mk' b)
          + bosonSectorInner h n
              (annihilationComponent h f n
                ((addConGen (SymmetricPower.Rel ℂ (Fin (n + 1)) h)).mk' a))
              (annihilationComponent h f n
                ((addConGen (SymmetricPower.Rel ℂ (Fin (n + 1)) h)).mk' b)) by
    induction ψ using AddCon.induction_on with
    | H a =>
      induction η using AddCon.induction_on with
      | H b => exact H a b
  intro a
  refine a.induction_on' (fun {c g} => ?_) (fun {a₁ a₂} iha₁ iha₂ => ?_)
  ·
    intro b
    refine b.induction_on' (fun {d k} => ?_) (fun {b₁ b₂} ihb₁ ihb₂ => ?_)
    ·
      have h_mk_a : ((addConGen (SymmetricPower.Rel ℂ (Fin (n + 1)) h)).mk'
            (PiTensorProduct.tprodCoeff ℂ c g) :
              BosonNParticleSpaceAlg h (n + 1)) = c • SymmetricPower.tprod ℂ g := by
        rw [PiTensorProduct.tprodCoeff_eq_smul_tprod]; rfl
      have h_mk_b : ((addConGen (SymmetricPower.Rel ℂ (Fin (n + 1)) h)).mk'
            (PiTensorProduct.tprodCoeff ℂ d k) :
              BosonNParticleSpaceAlg h (n + 1)) = d • SymmetricPower.tprod ℂ k := by
        rw [PiTensorProduct.tprodCoeff_eq_smul_tprod]; rfl
      rw [h_mk_a, h_mk_b]
      have h_cre_c : (creationComponent h f (n + 1)) (c • SymmetricPower.tprod ℂ g) =
          c • (creationComponent h f (n + 1)) (SymmetricPower.tprod ℂ g) :=
        LinearMap.map_smul (creationComponent h f (n + 1)) c (SymmetricPower.tprod ℂ g)
      have h_cre_d : (creationComponent h f (n + 1)) (d • SymmetricPower.tprod ℂ k) =
          d • (creationComponent h f (n + 1)) (SymmetricPower.tprod ℂ k) :=
        LinearMap.map_smul (creationComponent h f (n + 1)) d (SymmetricPower.tprod ℂ k)
      have h_ann_c : (annihilationComponent h f n) (c • SymmetricPower.tprod ℂ g) =
          c • (annihilationComponent h f n) (SymmetricPower.tprod ℂ g) :=
        LinearMap.map_smul (annihilationComponent h f n) c (SymmetricPower.tprod ℂ g)
      have h_ann_d : (annihilationComponent h f n) (d • SymmetricPower.tprod ℂ k) =
          d • (annihilationComponent h f n) (SymmetricPower.tprod ℂ k) :=
        LinearMap.map_smul (annihilationComponent h f n) d (SymmetricPower.tprod ℂ k)
      rw [h_cre_c, h_cre_d, h_ann_c, h_ann_d]
      have h_lhs_smul :
          bosonSectorInner h (n + 2)
              (c • creationComponent h f (n + 1) (SymmetricPower.tprod ℂ g))
              (d • creationComponent h f (n + 1) (SymmetricPower.tprod ℂ k))
            = starRingEnd ℂ c * d *
                bosonSectorInner h (n + 2)
                  (creationComponent h f (n + 1) (SymmetricPower.tprod ℂ g))
                  (creationComponent h f (n + 1) (SymmetricPower.tprod ℂ k)) := by
        have h1 := bosonSectorInner_smul_left h (n + 2) c
              (creationComponent h f (n + 1) (SymmetricPower.tprod ℂ g))
              (d • creationComponent h f (n + 1) (SymmetricPower.tprod ℂ k))
        have h2 := bosonSectorInner_smul_right h (n + 2) d
              (creationComponent h f (n + 1) (SymmetricPower.tprod ℂ g))
              (creationComponent h f (n + 1) (SymmetricPower.tprod ℂ k))
        linear_combination h1 + (starRingEnd ℂ c) * h2
      have h_rhs1_smul :
          bosonSectorInner h (n + 1) (c • SymmetricPower.tprod ℂ g)
              (d • SymmetricPower.tprod ℂ k)
            = starRingEnd ℂ c * d *
                bosonSectorInner h (n + 1) (SymmetricPower.tprod ℂ g)
                  (SymmetricPower.tprod ℂ k) := by
        have h1 := bosonSectorInner_smul_left h (n + 1) c
              (SymmetricPower.tprod ℂ g) (d • SymmetricPower.tprod ℂ k)
        have h2 := bosonSectorInner_smul_right h (n + 1) d
              (SymmetricPower.tprod ℂ g) (SymmetricPower.tprod ℂ k)
        linear_combination h1 + (starRingEnd ℂ c) * h2
      have h_rhs2_smul :
          bosonSectorInner h n
              (c • annihilationComponent h f n (SymmetricPower.tprod ℂ g))
              (d • annihilationComponent h f n (SymmetricPower.tprod ℂ k))
            = starRingEnd ℂ c * d *
                bosonSectorInner h n
                  (annihilationComponent h f n (SymmetricPower.tprod ℂ g))
                  (annihilationComponent h f n (SymmetricPower.tprod ℂ k)) := by
        have h1 := bosonSectorInner_smul_left h n c
              (annihilationComponent h f n (SymmetricPower.tprod ℂ g))
              (d • annihilationComponent h f n (SymmetricPower.tprod ℂ k))
        have h2 := bosonSectorInner_smul_right h n d
              (annihilationComponent h f n (SymmetricPower.tprod ℂ g))
              (annihilationComponent h f n (SymmetricPower.tprod ℂ k))
        linear_combination h1 + (starRingEnd ℂ c) * h2
      have h_pt := creationComponent_tprod_inner_decomp_off_diag h f g k
      linear_combination h_lhs_smul + (starRingEnd ℂ c * d) * h_pt
        - (@inner ℂ h _ f f) * h_rhs1_smul - h_rhs2_smul
    ·
      set mka : BosonNParticleSpaceAlg h (n + 1) :=
        (addConGen (SymmetricPower.Rel ℂ (Fin (n + 1)) h)).mk'
          (PiTensorProduct.tprodCoeff ℂ c g) with hmka_def
      set mkb₁ : BosonNParticleSpaceAlg h (n + 1) :=
        (addConGen (SymmetricPower.Rel ℂ (Fin (n + 1)) h)).mk' b₁ with hmkb₁_def
      set mkb₂ : BosonNParticleSpaceAlg h (n + 1) :=
        (addConGen (SymmetricPower.Rel ℂ (Fin (n + 1)) h)).mk' b₂ with hmkb₂_def
      have h_mk_add :
          ((addConGen (SymmetricPower.Rel ℂ (Fin (n + 1)) h)).mk' (b₁ + b₂) :
            BosonNParticleSpaceAlg h (n + 1)) = mkb₁ + mkb₂ :=
        (AddCon.mk' _).map_add b₁ b₂
      have h_cre_add : (creationComponent h f (n + 1)) (mkb₁ + mkb₂) =
          (creationComponent h f (n + 1)) mkb₁ +
          (creationComponent h f (n + 1)) mkb₂ :=
        LinearMap.map_add (creationComponent h f (n + 1)) _ _
      have h_ann_add : (annihilationComponent h f n) (mkb₁ + mkb₂) =
          (annihilationComponent h f n) mkb₁ + (annihilationComponent h f n) mkb₂ :=
        LinearMap.map_add (annihilationComponent h f n) _ _
      rw [h_mk_add, h_cre_add, h_ann_add,
          bosonSectorInner_add_right h (n + 2) (creationComponent h f (n + 1) mka) _ _,
          bosonSectorInner_add_right h (n + 1) mka mkb₁ mkb₂,
          bosonSectorInner_add_right h n (annihilationComponent h f n mka) _ _,
          mul_add]
      linear_combination ihb₁ + ihb₂
  ·
    intro b
    set mka₁ : BosonNParticleSpaceAlg h (n + 1) :=
      (addConGen (SymmetricPower.Rel ℂ (Fin (n + 1)) h)).mk' a₁ with hmka₁_def
    set mka₂ : BosonNParticleSpaceAlg h (n + 1) :=
      (addConGen (SymmetricPower.Rel ℂ (Fin (n + 1)) h)).mk' a₂ with hmka₂_def
    set mkb : BosonNParticleSpaceAlg h (n + 1) :=
      (addConGen (SymmetricPower.Rel ℂ (Fin (n + 1)) h)).mk' b with hmkb_def
    have h_mk_add :
        ((addConGen (SymmetricPower.Rel ℂ (Fin (n + 1)) h)).mk' (a₁ + a₂) :
          BosonNParticleSpaceAlg h (n + 1)) = mka₁ + mka₂ :=
      (AddCon.mk' _).map_add a₁ a₂
    have h_cre_add : (creationComponent h f (n + 1)) (mka₁ + mka₂) =
        (creationComponent h f (n + 1)) mka₁ + (creationComponent h f (n + 1)) mka₂ :=
      LinearMap.map_add (creationComponent h f (n + 1)) _ _
    have h_ann_add : (annihilationComponent h f n) (mka₁ + mka₂) =
        (annihilationComponent h f n) mka₁ + (annihilationComponent h f n) mka₂ :=
      LinearMap.map_add (annihilationComponent h f n) _ _
    rw [h_mk_add, h_cre_add, h_ann_add,
        bosonSectorInner_add_left h (n + 2) _ _ (creationComponent h f (n + 1) mkb),
        bosonSectorInner_add_left h (n + 1) mka₁ mka₂ mkb,
        bosonSectorInner_add_left h n _ _ (annihilationComponent h f n mkb),
        mul_add]
    linear_combination iha₁ b + iha₂ b

lemma creationComponent_norm_sq_decomp {n : ℕ}
    (f : h) (ψ : BosonNParticleSpaceAlg h (n + 1)) :
    ‖creationComponent h f (n + 1) ψ‖ ^ 2
      = ‖f‖ ^ 2 * ‖ψ‖ ^ 2 + ‖annihilationComponent h f n ψ‖ ^ 2 := by
  have h_norm_aux : ∀ {k : ℕ} (x : BosonNParticleSpaceAlg h k),
      ‖x‖ ^ 2 = RCLike.re (bosonSectorInner h k x x) := fun {k} x => by
    have h1 := @norm_sq_eq_re_inner ℂ _ _ _
      (BosonNParticleSpaceAlg.instInnerProductSpace h k) x
    rw [BosonNParticleSpaceAlg.inner_eq h k] at h1
    exact h1
  have h_f_sq : ‖f‖ ^ 2 = RCLike.re (@inner ℂ h _ f f) :=
    @norm_sq_eq_re_inner ℂ h _ _ _ f
  rw [h_norm_aux (creationComponent h f (n + 1) ψ),
      h_norm_aux ψ,
      h_norm_aux (annihilationComponent h f n ψ),
      h_f_sq,
      creationComponent_inner_decomp_general h f ψ ψ]
  show ((@inner ℂ h _ f f * bosonSectorInner h (n + 1) ψ ψ
          + bosonSectorInner h n
              (annihilationComponent h f n ψ) (annihilationComponent h f n ψ)) : ℂ).re
        = (@inner ℂ h _ f f).re * (bosonSectorInner h (n + 1) ψ ψ).re
          + (bosonSectorInner h n
              (annihilationComponent h f n ψ) (annihilationComponent h f n ψ)).re
  rw [Complex.add_re, Complex.mul_re]
  have h_im_zero : (@inner ℂ h _ f f).im = 0 := @inner_self_im ℂ _ _ _ _ f
  rw [h_im_zero]
  ring

set_option backward.isDefEq.respectTransparency false in
lemma sym_zero_pure_form (ψ : BosonNParticleSpaceAlg h 0) :
    ∃ c : ℂ, ψ = c • SymmetricPower.tprod ℂ (Fin.elim0 : Fin 0 → h) := by
  induction ψ using AddCon.induction_on with
  | H a =>
    refine a.induction_on'
      (fun {c g} => ⟨c, ?_⟩)
      (fun {a₁ a₂} ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨c₁ + c₂, ?_⟩)
    ·
      have hg : g = Fin.elim0 := funext (fun i => i.elim0)
      subst hg
      show ((addConGen (SymmetricPower.Rel ℂ (Fin 0) h)).mk'
              (PiTensorProduct.tprodCoeff ℂ c (Fin.elim0 : Fin 0 → h)) :
            BosonNParticleSpaceAlg h 0)
          = c • SymmetricPower.tprod ℂ (Fin.elim0 : Fin 0 → h)
      rw [PiTensorProduct.tprodCoeff_eq_smul_tprod]
      rfl
    ·
      have h_add : ((addConGen (SymmetricPower.Rel ℂ (Fin 0) h)).mk' (a₁ + a₂) :
                      BosonNParticleSpaceAlg h 0)
                  = ((addConGen (SymmetricPower.Rel ℂ (Fin 0) h)).mk' a₁ :
                      BosonNParticleSpaceAlg h 0)
                    + ((addConGen (SymmetricPower.Rel ℂ (Fin 0) h)).mk' a₂ :
                        BosonNParticleSpaceAlg h 0) :=
        ((addConGen (SymmetricPower.Rel ℂ (Fin 0) h)).mk').map_add a₁ a₂
      calc ((addConGen (SymmetricPower.Rel ℂ (Fin 0) h)).mk' (a₁ + a₂) :
              BosonNParticleSpaceAlg h 0)
          = ((addConGen (SymmetricPower.Rel ℂ (Fin 0) h)).mk' a₁ :
              BosonNParticleSpaceAlg h 0)
            + ((addConGen (SymmetricPower.Rel ℂ (Fin 0) h)).mk' a₂ :
                BosonNParticleSpaceAlg h 0) := h_add
        _ = c₁ • SymmetricPower.tprod ℂ (Fin.elim0 : Fin 0 → h)
            + c₂ • SymmetricPower.tprod ℂ (Fin.elim0 : Fin 0 → h) := by
              exact congr_arg₂ (· + ·) h₁ h₂
        _ = (c₁ + c₂) • SymmetricPower.tprod ℂ (Fin.elim0 : Fin 0 → h) := by
              rw [← add_smul]

lemma sym_zero_tprod_norm (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h] :
    @norm (BosonNParticleSpaceAlg h 0)
        (BosonNParticleSpaceAlg.instNormedAddCommGroup h 0).toNorm
        (SymmetricPower.tprod ℂ (Fin.elim0 : Fin 0 → h)) = 1 := by
  rw [@norm_eq_sqrt_re_inner ℂ _ _ _
      (BosonNParticleSpaceAlg.instInnerProductSpace h 0)
      (SymmetricPower.tprod ℂ (Fin.elim0 : Fin 0 → h))]
  change Real.sqrt (RCLike.re (bosonSectorInner h 0
    (SymmetricPower.tprod ℂ (Fin.elim0 : Fin 0 → h))
    (SymmetricPower.tprod ℂ (Fin.elim0 : Fin 0 → h)))) = 1
  change Real.sqrt (RCLike.re (bosonZeroInner h
    (SymmetricPower.tprod ℂ (Fin.elim0 : Fin 0 → h))
    (SymmetricPower.tprod ℂ (Fin.elim0 : Fin 0 → h)))) = 1
  unfold bosonZeroInner
  rw [symZeroToℂ_tprod]
  simp [map_one, one_mul, RCLike.one_re, Real.sqrt_one]

lemma sym_zero_smul_tprod_norm (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h] (c : ℂ) :
    @norm (BosonNParticleSpaceAlg h 0)
        (BosonNParticleSpaceAlg.instNormedAddCommGroup h 0).toNorm
        (c • SymmetricPower.tprod ℂ (Fin.elim0 : Fin 0 → h)) = ‖c‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ _ _ _
      (BosonNParticleSpaceAlg.instInnerProductSpace h 0)
      (c • SymmetricPower.tprod ℂ (Fin.elim0 : Fin 0 → h))]
  change Real.sqrt (RCLike.re (bosonSectorInner h 0
    (c • SymmetricPower.tprod ℂ (Fin.elim0 : Fin 0 → h))
    (c • SymmetricPower.tprod ℂ (Fin.elim0 : Fin 0 → h)))) = ‖c‖
  change Real.sqrt (RCLike.re (bosonZeroInner h
    (c • SymmetricPower.tprod ℂ (Fin.elim0 : Fin 0 → h))
    (c • SymmetricPower.tprod ℂ (Fin.elim0 : Fin 0 → h)))) = ‖c‖
  unfold bosonZeroInner
  rw [symZeroToℂ_smul, symZeroToℂ_tprod]
  simp only [mul_one]
  have h_cm : (starRingEnd ℂ) c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm]; exact_mod_cast RCLike.mul_conj c
  rw [h_cm]
  rw [show RCLike.re (((‖c‖ ^ 2 : ℝ) : ℂ)) = ‖c‖ ^ 2 from RCLike.ofReal_re _]
  exact Real.sqrt_sq (norm_nonneg _)

lemma creationComponent_bounded_zero (h : Type u) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h] (f : h) :
    ∃ C : ℝ, ∀ ψ : BosonNParticleSpaceAlg h 0,
      ‖creationComponent h f 0 ψ‖ ≤ C * ‖ψ‖ := by
  refine ⟨‖creationComponent h f 0
      (SymmetricPower.tprod ℂ (Fin.elim0 : Fin 0 → h))‖, fun ψ => ?_⟩
  obtain ⟨c, hψ⟩ := sym_zero_pure_form h ψ
  have h_cre : creationComponent h f 0 ψ
        = c • creationComponent h f 0 (SymmetricPower.tprod ℂ (Fin.elim0 : Fin 0 → h)) := by
    rw [hψ]; exact LinearMap.map_smul _ _ _
  have h_cre_norm : ‖creationComponent h f 0 ψ‖ = ‖c‖ *
      ‖creationComponent h f 0 (SymmetricPower.tprod ℂ (Fin.elim0 : Fin 0 → h))‖ := by
    rw [h_cre]; exact norm_smul _ _
  have h_psi_norm : ‖ψ‖ = ‖c‖ := by
    rw [hψ]; exact sym_zero_smul_tprod_norm h c
  rw [h_cre_norm, h_psi_norm, mul_comm ‖c‖ _]

private lemma creationComponent_norm_sq_eq_inner_with_annihilation
    (f : h) (n : ℕ) (ψ : BosonNParticleSpaceAlg h n) :
    ‖creationComponent h f n ψ‖ ^ 2 =
      RCLike.re (@inner ℂ _ (BosonNParticleSpaceAlg.instInnerProductSpace h n).toInner
        ψ (annihilationComponent h f n (creationComponent h f n ψ))) := by
  rw [@norm_sq_eq_re_inner ℂ _ _ _ (BosonNParticleSpaceAlg.instInnerProductSpace h (n + 1))
        (creationComponent h f n ψ)]
  congr 1
  exact annihilationComponent_adjoint h f n ψ (creationComponent h f n ψ)

theorem creation_bounded_of_annihilation_bounded
    (f : h) (n : ℕ)
    (hann : ∃ K : ℝ, ∀ φ : BosonNParticleSpaceAlg h (n + 1),
      ‖annihilationComponent h f n φ‖ ≤ K * ‖φ‖) :
    ∃ C : ℝ, ∀ ψ : BosonNParticleSpaceAlg h n,
      ‖creationComponent h f n ψ‖ ≤ C * ‖ψ‖ := by
  obtain ⟨K, hK⟩ := hann
  refine ⟨max K 0, ?_⟩
  intro ψ
  set Cψ : ℝ := ‖creationComponent h f n ψ‖ with hCψ_def
  have hsq : Cψ ^ 2 =
      RCLike.re (@inner ℂ _ (BosonNParticleSpaceAlg.instInnerProductSpace h n).toInner
        ψ (annihilationComponent h f n (creationComponent h f n ψ))) := by
    rw [hCψ_def]
    exact creationComponent_norm_sq_eq_inner_with_annihilation h f n ψ
  have hCS :
      RCLike.re (@inner ℂ _ (BosonNParticleSpaceAlg.instInnerProductSpace h n).toInner
        ψ (annihilationComponent h f n (creationComponent h f n ψ))) ≤
        ‖ψ‖ * ‖annihilationComponent h f n (creationComponent h f n ψ)‖ := by
    refine le_trans ?_ (@norm_inner_le_norm ℂ _ _ _
      (BosonNParticleSpaceAlg.instInnerProductSpace h n) ψ
      (annihilationComponent h f n (creationComponent h f n ψ)))
    have := @RCLike.re_le_norm ℂ _
      (@inner ℂ _ (BosonNParticleSpaceAlg.instInnerProductSpace h n).toInner
        ψ (annihilationComponent h f n (creationComponent h f n ψ)))
    simpa using this
  have hannK : ‖annihilationComponent h f n (creationComponent h f n ψ)‖ ≤ K * Cψ := by
    rw [hCψ_def]
    exact hK (creationComponent h f n ψ)
  have hCψ_nonneg : 0 ≤ Cψ := norm_nonneg _
  have hψ_nonneg : 0 ≤ ‖ψ‖ := norm_nonneg _
  have hCψ_sq_le : Cψ ^ 2 ≤ ‖ψ‖ * (K * Cψ) := by
    rw [hsq]
    refine le_trans hCS ?_
    exact mul_le_mul_of_nonneg_left hannK hψ_nonneg
  rcases lt_or_eq_of_le hCψ_nonneg with hCψ_pos | hCψ_zero
  · have hCψ_ne : Cψ ≠ 0 := ne_of_gt hCψ_pos
    have h₁ : Cψ ^ 2 = Cψ * Cψ := sq Cψ
    have h₂ : Cψ * Cψ ≤ K * ‖ψ‖ * Cψ := by
      rw [← h₁]
      calc Cψ ^ 2 ≤ ‖ψ‖ * (K * Cψ) := hCψ_sq_le
        _ = K * ‖ψ‖ * Cψ := by ring
    have : Cψ ≤ K * ‖ψ‖ := by
      have := (mul_le_mul_iff_of_pos_right hCψ_pos).mp h₂
      exact this
    have hK_le_max : K ≤ max K 0 := le_max_left _ _
    calc Cψ ≤ K * ‖ψ‖ := this
      _ ≤ max K 0 * ‖ψ‖ := mul_le_mul_of_nonneg_right hK_le_max hψ_nonneg
  · rw [← hCψ_zero]
    have hmax_nn : 0 ≤ max K 0 := le_max_right _ _
    exact mul_nonneg hmax_nn hψ_nonneg

private lemma annihilationComponent_norm_sq_eq_inner_with_creation
    (f : h) (n : ℕ) (φ : BosonNParticleSpaceAlg h (n + 1)) :
    ‖annihilationComponent h f n φ‖ ^ 2 =
      RCLike.re (@inner ℂ _ (BosonNParticleSpaceAlg.instInnerProductSpace h (n + 1)).toInner
        (creationComponent h f n (annihilationComponent h f n φ)) φ) := by
  rw [@norm_sq_eq_re_inner ℂ _ _ _ (BosonNParticleSpaceAlg.instInnerProductSpace h n)
        (annihilationComponent h f n φ)]
  congr 1
  exact (annihilationComponent_adjoint h f n
    (annihilationComponent h f n φ) φ).symm

theorem annihilation_bounded_of_creation_bounded
    (f : h) (n : ℕ)
    (hcre : ∃ K : ℝ, ∀ ψ : BosonNParticleSpaceAlg h n,
      ‖creationComponent h f n ψ‖ ≤ K * ‖ψ‖) :
    ∃ C : ℝ, ∀ φ : BosonNParticleSpaceAlg h (n + 1),
      ‖annihilationComponent h f n φ‖ ≤ C * ‖φ‖ := by
  obtain ⟨K, hK⟩ := hcre
  refine ⟨max K 0, ?_⟩
  intro φ
  set Cφ : ℝ := ‖annihilationComponent h f n φ‖ with hCφ_def
  have hsq : Cφ ^ 2 =
      RCLike.re (@inner ℂ _ (BosonNParticleSpaceAlg.instInnerProductSpace h (n + 1)).toInner
        (creationComponent h f n (annihilationComponent h f n φ)) φ) := by
    rw [hCφ_def]
    exact annihilationComponent_norm_sq_eq_inner_with_creation h f n φ
  have hCS :
      RCLike.re (@inner ℂ _ (BosonNParticleSpaceAlg.instInnerProductSpace h (n + 1)).toInner
        (creationComponent h f n (annihilationComponent h f n φ)) φ) ≤
        ‖creationComponent h f n (annihilationComponent h f n φ)‖ * ‖φ‖ := by
    refine le_trans ?_ (@norm_inner_le_norm ℂ _ _ _
      (BosonNParticleSpaceAlg.instInnerProductSpace h (n + 1))
      (creationComponent h f n (annihilationComponent h f n φ)) φ)
    have := @RCLike.re_le_norm ℂ _
      (@inner ℂ _ (BosonNParticleSpaceAlg.instInnerProductSpace h (n + 1)).toInner
        (creationComponent h f n (annihilationComponent h f n φ)) φ)
    simpa using this
  have hcreK : ‖creationComponent h f n (annihilationComponent h f n φ)‖ ≤ K * Cφ := by
    rw [hCφ_def]
    exact hK (annihilationComponent h f n φ)
  have hCφ_nonneg : 0 ≤ Cφ := norm_nonneg _
  have hφ_nonneg : 0 ≤ ‖φ‖ := norm_nonneg _
  have hCφ_sq_le : Cφ ^ 2 ≤ K * Cφ * ‖φ‖ :=
    hsq ▸ le_trans hCS (mul_le_mul_of_nonneg_right hcreK hφ_nonneg)
  rcases lt_or_eq_of_le hCφ_nonneg with hCφ_pos | hCφ_zero
  · have h₁ : Cφ ^ 2 = Cφ * Cφ := sq Cφ
    have h₂ : Cφ * Cφ ≤ K * ‖φ‖ * Cφ := by
      rw [← h₁]
      calc Cφ ^ 2 ≤ K * Cφ * ‖φ‖ := hCφ_sq_le
        _ = K * ‖φ‖ * Cφ := by ring
    have hbound : Cφ ≤ K * ‖φ‖ :=
      (mul_le_mul_iff_of_pos_right hCφ_pos).mp h₂
    have hK_le_max : K ≤ max K 0 := le_max_left _ _
    calc Cφ ≤ K * ‖φ‖ := hbound
      _ ≤ max K 0 * ‖φ‖ := mul_le_mul_of_nonneg_right hK_le_max hφ_nonneg
  · rw [← hCφ_zero]
    have hmax_nn : 0 ≤ max K 0 := le_max_right _ _
    exact mul_nonneg hmax_nn hφ_nonneg

theorem creationComponent_bounded
    (f : h) (n : ℕ) :
    ∃ C : ℝ, ∀ ψ : BosonNParticleSpaceAlg h n,
      ‖creationComponent h f n ψ‖ ≤ C * ‖ψ‖ := by
  induction n with
  | zero => exact creationComponent_bounded_zero h f
  | succ k ih =>
    obtain ⟨L_raw, hL_raw⟩ := annihilation_bounded_of_creation_bounded h f k ih
    set L : ℝ := max L_raw 0 with hL_def
    have hL_nn : (0 : ℝ) ≤ L := by rw [hL_def]; exact le_max_right _ _
    have hL : ∀ φ : BosonNParticleSpaceAlg h (k + 1),
        ‖annihilationComponent h f k φ‖ ≤ L * ‖φ‖ := fun φ =>
      le_trans (hL_raw φ)
        (mul_le_mul_of_nonneg_right (by rw [hL_def]; exact le_max_left _ _)
          (norm_nonneg _))
    refine ⟨Real.sqrt (‖f‖ ^ 2 + L ^ 2), fun φ => ?_⟩
    have h_le_sq :
        ‖creationComponent h f (k + 1) φ‖ ^ 2 ≤ (‖f‖ ^ 2 + L ^ 2) * ‖φ‖ ^ 2 := by
      rw [creationComponent_norm_sq_decomp]
      have h_ann_sq :
          ‖annihilationComponent h f k φ‖ ^ 2 ≤ L ^ 2 * ‖φ‖ ^ 2 := by
        have h1 := hL φ
        have h3 :
            ‖annihilationComponent h f k φ‖ ^ 2 ≤ (L * ‖φ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        rw [mul_pow] at h3
        exact h3
      nlinarith [sq_nonneg (‖f‖ * ‖φ‖)]
    have h_norm_nn : (0 : ℝ) ≤ ‖creationComponent h f (k + 1) φ‖ := norm_nonneg _
    have h_sum_nn : (0 : ℝ) ≤ ‖f‖ ^ 2 + L ^ 2 := by positivity
    have h_norm_sq_eq :
        Real.sqrt (‖creationComponent h f (k + 1) φ‖ ^ 2)
          = ‖creationComponent h f (k + 1) φ‖ := Real.sqrt_sq h_norm_nn
    have h_rhs_eq :
        Real.sqrt ((‖f‖ ^ 2 + L ^ 2) * ‖φ‖ ^ 2)
          = Real.sqrt (‖f‖ ^ 2 + L ^ 2) * ‖φ‖ := by
      rw [Real.sqrt_mul h_sum_nn, Real.sqrt_sq (norm_nonneg _)]
    have h_sqrt_step :
        Real.sqrt (‖creationComponent h f (k + 1) φ‖ ^ 2)
          ≤ Real.sqrt ((‖f‖ ^ 2 + L ^ 2) * ‖φ‖ ^ 2) :=
      Real.sqrt_le_sqrt h_le_sq
    linarith [h_sqrt_step, h_norm_sq_eq, h_rhs_eq]

theorem annihilationComponent_bounded
    (f : h) (n : ℕ) :
    ∃ C : ℝ, ∀ ψ : BosonNParticleSpaceAlg h (n + 1),
      ‖annihilationComponent h f n ψ‖ ≤ C * ‖ψ‖ :=
  annihilation_bounded_of_creation_bounded h f n (creationComponent_bounded h f n)

noncomputable def creationComponentL
    (f : h) (n : ℕ) :
    BosonNParticleSpaceAlg h n →L[ℂ] BosonNParticleSpaceAlg h (n + 1) :=
  LinearMap.mkContinuousOfExistsBound (creationComponent h f n)
    (creationComponent_bounded h f n)

noncomputable def annihilationComponentL
    (f : h) (n : ℕ) :
    BosonNParticleSpaceAlg h (n + 1) →L[ℂ] BosonNParticleSpaceAlg h n :=
  LinearMap.mkContinuousOfExistsBound (annihilationComponent h f n)
    (annihilationComponent_bounded h f n)

noncomputable def creationH (f : h) (n : ℕ) :
    BosonNParticleSpace h n →L[ℂ] BosonNParticleSpace h (n + 1) :=
  (creationComponentL h f n).completion

noncomputable def annihilationH (f : h) (n : ℕ) :
    BosonNParticleSpace h (n + 1) →L[ℂ] BosonNParticleSpace h n :=
  (annihilationComponentL h f n).completion

open Classical in
noncomputable def creation (f : h) : BoseFockSpace h → BoseFockSpace h :=
  fun Ψ =>
    let component : (n : ℕ) → BosonNParticleSpace h n := fun n =>
      match n with
      | 0     => 0
      | n + 1 => creationH h f n (Ψ.1 n)
    if hmem : Memℓp component 2 then ⟨component, hmem⟩ else 0

open Classical in
noncomputable def annihilation (f : h) : BoseFockSpace h → BoseFockSpace h :=
  fun Ψ =>
    let component : (n : ℕ) → BosonNParticleSpace h n := fun n =>
      annihilationH h f n (Ψ.1 (n + 1))
    if hmem : Memℓp component 2 then ⟨component, hmem⟩ else 0

set_option backward.isDefEq.respectTransparency false in
theorem vacuum_annihilation (f : h) :
    annihilation h f (vacuum h) = 0 := by
  have hvac : ∀ n, (vacuum h).1 (n + 1) = 0 := fun n => by
    simp only [vacuum]
    exact lp.single_apply_ne 2 0 _ (by omega : n + 1 ≠ 0)
  suffices h_comp : ∀ n, (annihilation h f (vacuum h)).1 n = 0 by
    apply lp.ext; funext n
    exact h_comp n
  intro n
  show (annihilation h f (vacuum h)).1 n = 0
  simp only [annihilation]
  split
  · simp only [hvac n, map_zero]
  · rfl

set_option backward.isDefEq.respectTransparency false in
theorem creation_sector0 (f : h) (Ψ : BoseFockSpace h) :
    (creation h f Ψ).1 0 = 0 := by
  simp only [creation]
  split <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem annihilation_zero (f : h) :
    annihilation h f (0 : BoseFockSpace h) = 0 := by
  suffices h_comp : ∀ n, (annihilation h f (0 : BoseFockSpace h)).1 n = 0 by
    apply lp.ext; funext n; exact h_comp n
  intro n
  have h0 : ∀ m, (0 : BoseFockSpace h).1 m = (0 : BosonNParticleSpace h m) := fun _ => rfl
  show (annihilation h f (0 : BoseFockSpace h)).1 n = 0
  simp only [annihilation]
  split
  · simp only [h0, map_zero]
  · rfl

set_option backward.isDefEq.respectTransparency false in
theorem creation_zero (f : h) :
    creation h f (0 : BoseFockSpace h) = 0 := by
  suffices h_comp : ∀ n, (creation h f (0 : BoseFockSpace h)).1 n = 0 by
    apply lp.ext; funext n; exact h_comp n
  intro n
  have h0 : ∀ m, (0 : BoseFockSpace h).1 m = (0 : BosonNParticleSpace h m) := fun _ => rfl
  show (creation h f (0 : BoseFockSpace h)).1 n = 0
  simp only [creation]
  split
  · match n with
    | 0 => rfl
    | n + 1 => simp only [h0, map_zero]
  · rfl

set_option backward.isDefEq.respectTransparency false in
theorem creation_vacuum_component (g : h) (n : ℕ) :
    (creation h g (vacuum h)).1 n =
    match n with
    | 0 => 0
    | 1 => creationH h g 0 ((vacuum h).1 0)
    | _ + 2 => 0 := by
  have hvac_succ : ∀ m, (vacuum h).1 (m + 1) = 0 := fun m => by
    simp only [vacuum]
    exact lp.single_apply_ne 2 0 _ (by omega : m + 1 ≠ 0)
  set component : (k : ℕ) → BosonNParticleSpace h k := fun k =>
    match k with
    | 0 => 0
    | k + 1 => creationH h g k ((vacuum h).1 k) with hcomp
  have hcomp_eq : ∀ k, k ≠ 1 → component k = 0 := by
    intro k hk
    match k with
    | 0 => rfl
    | 1 => omega
    | k + 2 =>
      change creationH h g (k + 1) ((vacuum h).1 (k + 1)) = 0
      rw [hvac_succ]; exact map_zero _
  have hmem : Memℓp component 2 := by
    apply (memℓp_zero ?_).of_exponent_ge zero_le
    apply (Set.finite_singleton 1).subset
    intro k hk
    simp only [Set.mem_setOf_eq, Ne] at hk
    exact Set.mem_singleton_iff.mpr (by
      by_contra h_ne
      exact hk (hcomp_eq k h_ne))
  simp only [creation]
  rw [dif_pos hmem]
  match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 =>
    change creationH h g (n + 1) ((vacuum h).1 (n + 1)) = 0
    rw [hvac_succ]; exact map_zero _

set_option backward.isDefEq.respectTransparency false in
theorem creation_component_eq (f : h) (Ψ : BoseFockSpace h) (n : ℕ) :
    (creation h f Ψ).1 (n + 1) = 0 ∨
    (creation h f Ψ).1 (n + 1) = creationH h f n (Ψ.1 n) := by
  simp only [creation]
  split
  · right; rfl
  · left; rfl

set_option backward.isDefEq.respectTransparency false in
theorem annihilation_component_eq (f : h) (Ψ : BoseFockSpace h) (n : ℕ) :
    (annihilation h f Ψ).1 n = 0 ∨
    (annihilation h f Ψ).1 n = annihilationH h f n (Ψ.1 (n + 1)) := by
  simp only [annihilation]
  split
  · right; rfl
  · left; rfl

theorem creationH_adjoint (f : h) (n : ℕ)
    (x : BosonNParticleSpace h n) (y : BosonNParticleSpace h (n + 1)) :
    @inner ℂ _ _ (creationH h f n x) y =
    @inner ℂ _ _ x (annihilationH h f n y) := by
  refine UniformSpace.Completion.induction_on₂ x y ?_ (fun a b => ?_)
  · exact isClosed_eq
      (((creationH h f n).continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner ((annihilationH h f n).continuous.comp continuous_snd))
  · rw [show creationH h f n
            ((a : BosonNParticleSpaceAlg h n) :
              UniformSpace.Completion (BosonNParticleSpaceAlg h n))
          = ((creationComponentL h f n a : BosonNParticleSpaceAlg h (n + 1)) :
              UniformSpace.Completion (BosonNParticleSpaceAlg h (n + 1))) from
        (creationComponentL h f n).completion_apply_coe a,
        show annihilationH h f n
            ((b : BosonNParticleSpaceAlg h (n + 1)) :
              UniformSpace.Completion (BosonNParticleSpaceAlg h (n + 1)))
          = ((annihilationComponentL h f n b : BosonNParticleSpaceAlg h n) :
              UniformSpace.Completion (BosonNParticleSpaceAlg h n)) from
        (annihilationComponentL h f n).completion_apply_coe b]
    erw [UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe]
    exact annihilationComponent_adjoint h f n a b

private theorem fock_inner_eq_tsum (F G : BoseFockSpace h) :
    @inner ℂ _ (instInnerProductSpace h).toInner F G
      = ∑' n, @inner ℂ _ _ (F.1 n) (G.1 n) :=
  lp.inner_eq_tsum F G

set_option backward.isDefEq.respectTransparency false in
theorem creation_adjoint (f : h) (Φ Ψ : BoseFockSpace h)
    (hΦ : Memℓp (fun n => match n with
        | 0 => (0 : BosonNParticleSpace h 0)
        | k + 1 => creationH h f k (Φ.1 k)) 2)
    (hΨ : Memℓp (fun n => annihilationH h f n (Ψ.1 (n + 1))) 2) :
    @inner ℂ _ (instInnerProductSpace h).toInner (creation h f Φ) Ψ =
    @inner ℂ _ (instInnerProductSpace h).toInner Φ (annihilation h f Ψ) := by
  have hcre : creation h f Φ
      = (⟨fun n => match n with
          | 0 => (0 : BosonNParticleSpace h 0)
          | k + 1 => creationH h f k (Φ.1 k), hΦ⟩ : BoseFockSpace h) := by
    simp only [creation]; rw [dif_pos hΦ]
  have hann : annihilation h f Ψ
      = (⟨fun n => annihilationH h f n (Ψ.1 (n + 1)), hΨ⟩ : BoseFockSpace h) := by
    simp only [annihilation]; rw [dif_pos hΨ]
  rw [hcre, hann, fock_inner_eq_tsum, fock_inner_eq_tsum]
  have hsumm : Summable (fun n => @inner ℂ _ _
      ((⟨fun n => match n with
          | 0 => (0 : BosonNParticleSpace h 0)
          | k + 1 => creationH h f k (Φ.1 k), hΦ⟩ : BoseFockSpace h).1 n) (Ψ.1 n)) :=
    lp.summable_inner _ Ψ
  rw [hsumm.tsum_eq_zero_add]
  have h0 : @inner ℂ _ _
      ((⟨fun n => match n with
          | 0 => (0 : BosonNParticleSpace h 0)
          | k + 1 => creationH h f k (Φ.1 k), hΦ⟩ : BoseFockSpace h).1 0)
      (Ψ.1 0) = 0 := inner_zero_left _
  rw [h0, zero_add]
  refine tsum_congr (fun n => ?_)
  exact creationH_adjoint h f n (Φ.1 n) (Ψ.1 (n + 1))

set_option backward.isDefEq.respectTransparency false in
theorem ccr_vacuum (f g : h) :
    annihilation h f (creation h g (vacuum h)) -
    creation h g (annihilation h f (vacuum h)) =
    (inner (𝕜 := ℂ) f g : ℂ) • (vacuum h) := by
  rw [vacuum_annihilation, creation_zero]
  simp only [sub_zero]
  apply lp.ext; funext n
  have hcv := creation_vacuum_component h g
  set Ψ := creation h g (vacuum h) with hΨ_def
  set ann_comp : (k : ℕ) → BosonNParticleSpace h k := fun k =>
    annihilationH h f k (Ψ.1 (k + 1)) with hann_def
  have hann_zero : ∀ k, k ≥ 1 → ann_comp k = 0 := by
    intro k hk
    change annihilationH h f k (Ψ.1 (k + 1)) = 0
    have : Ψ.1 (k + 1) = 0 := by
      have h2 : k + 1 ≥ 2 := by omega
      obtain ⟨m, hm⟩ : ∃ m, k + 1 = m + 2 := ⟨k - 1, by omega⟩
      rw [hm]; exact hcv (m + 2) ▸ rfl
    rw [this, map_zero]
  have hmem : Memℓp ann_comp 2 := by
    apply (memℓp_zero ?_).of_exponent_ge zero_le
    apply (Set.finite_singleton 0).subset
    intro k hk
    simp only [Set.mem_setOf_eq, Ne] at hk
    exact Set.mem_singleton_iff.mpr (by
      by_contra h_ne
      have : k ≥ 1 := Nat.one_le_iff_ne_zero.mpr h_ne
      exact hk (hann_zero k this))
  match n with
  | 0 =>
    change (annihilation h f Ψ).1 0 = _
    simp only [annihilation]
    rw [dif_pos hmem]
    show annihilationH h f 0 (Ψ.1 1) = _
    rw [show Ψ.1 1 = creationH h g 0 ((vacuum h).1 0) from hcv 1]
    have hvac0 : (vacuum h).1 0 =
        ((vacuumAlg h : BosonNParticleSpaceAlg h 0) :
          UniformSpace.Completion (BosonNParticleSpaceAlg h 0)) := by
      simp only [vacuum, lp.single_apply_self]
      rfl
    rw [hvac0]
    rw [show creationH h g 0
          ((vacuumAlg h : BosonNParticleSpaceAlg h 0) :
            UniformSpace.Completion (BosonNParticleSpaceAlg h 0))
        = ((creationComponentL h g 0 (vacuumAlg h) : BosonNParticleSpaceAlg h 1) :
            UniformSpace.Completion (BosonNParticleSpaceAlg h 1)) from
      (creationComponentL h g 0).completion_apply_coe (vacuumAlg h)]
    rw [show annihilationH h f 0
          ((creationComponentL h g 0 (vacuumAlg h) : BosonNParticleSpaceAlg h 1) :
            UniformSpace.Completion (BosonNParticleSpaceAlg h 1))
        = ((annihilationComponentL h f 0
            (creationComponentL h g 0 (vacuumAlg h)) : BosonNParticleSpaceAlg h 0) :
            UniformSpace.Completion (BosonNParticleSpaceAlg h 0)) from
      (annihilationComponentL h f 0).completion_apply_coe
        (creationComponentL h g 0 (vacuumAlg h))]
    have h_alg : annihilationComponentL h f 0
          (creationComponentL h g 0 (vacuumAlg h)) =
        (inner (𝕜 := ℂ) f g) • vacuumAlg h := by
      change annihilationComponent h f 0
          (creationComponent h g 0 (vacuumAlg h)) =
        (inner (𝕜 := ℂ) f g) • vacuumAlg h
      simp only [vacuumAlg]
      have h_create :
          creationComponent h g 0
            (SymmetricPower.tprod ℂ (ι := Fin 0) (M := h) Fin.elim0) =
          SymmetricPower.tprod ℂ (ι := Fin 1) (M := h) (Fin.cons g Fin.elim0) := by
        change creationFun h g 0 (SymmetricPower.tprod ℂ Fin.elim0) =
               SymmetricPower.tprod ℂ (Fin.cons g Fin.elim0)
        change AddCon.lift _
          (creationOnPiTensor h g 0).toAddMonoidHom
          (creationOnPiTensor_respects h g 0)
          ((addConGen (SymmetricPower.Rel ℂ (Fin 0) h)).mk'
            (PiTensorProduct.tprod ℂ Fin.elim0)) =
          (addConGen (SymmetricPower.Rel ℂ (Fin 1) h)).mk'
            (PiTensorProduct.tprod ℂ (Fin.cons g Fin.elim0))
        rw [AddCon.lift_mk']
        change (creationOnPiTensor h g 0)
          (PiTensorProduct.tprod ℂ Fin.elim0) =
          (addConGen (SymmetricPower.Rel ℂ (Fin 1) h)).mk'
            (PiTensorProduct.tprod ℂ (Fin.cons g Fin.elim0))
        simp only [creationOnPiTensor, PiTensorProduct.lift.tprod,
          creationMultilinear, MultilinearMap.curryLeft_apply]
        rfl
      rw [h_create]
      have h_annihilate : annihilationComponent h f 0
          (SymmetricPower.tprod ℂ (ι := Fin 1) (M := h) (Fin.cons g Fin.elim0)) =
          (inner (𝕜 := ℂ) f g) • SymmetricPower.tprod ℂ (ι := Fin 0) (M := h) Fin.elim0 := by
        change annihilationFun h f 0
          (SymmetricPower.tprod ℂ (Fin.cons g Fin.elim0)) =
          (inner (𝕜 := ℂ) f g) • SymmetricPower.tprod ℂ Fin.elim0
        change AddCon.lift _
          (annihilationOnPiTensor h f 0).toAddMonoidHom
          (annihilationOnPiTensor_respects h f 0)
          ((addConGen (SymmetricPower.Rel ℂ (Fin 1) h)).mk'
            (PiTensorProduct.tprod ℂ
              (Fin.cons g Fin.elim0))) =
          (inner (𝕜 := ℂ) f g) •
            SymmetricPower.tprod ℂ Fin.elim0
        rw [AddCon.lift_mk']
        change (annihilationOnPiTensor h f 0)
          (PiTensorProduct.tprod ℂ (Fin.cons g Fin.elim0)) =
          (inner (𝕜 := ℂ) f g) •
            SymmetricPower.tprod ℂ Fin.elim0
        simp only [annihilationOnPiTensor, PiTensorProduct.lift.tprod,
                    annihilationMultilinear, MultilinearMap.sum_apply]
        rw [Fin.sum_univ_one]
        simp only [contractionAtJ, MultilinearMap.coe_mk, Fin.cons_zero]
        rfl
      exact h_annihilate
    rw [h_alg]
    rw [show ((((inner (𝕜 := ℂ) f g) • vacuumAlg h : BosonNParticleSpaceAlg h 0) :
              UniformSpace.Completion (BosonNParticleSpaceAlg h 0)))
        = (inner (𝕜 := ℂ) f g) •
              ((vacuumAlg h : BosonNParticleSpaceAlg h 0) :
                UniformSpace.Completion (BosonNParticleSpaceAlg h 0)) from
      UniformSpace.Completion.coe_smul (inner (𝕜 := ℂ) f g) (vacuumAlg h)]
    rw [← hvac0]
    rfl
  | n + 1 =>
    change (annihilation h f Ψ).1 (n + 1) = _
    simp only [annihilation]
    rw [dif_pos hmem]
    show annihilationH h f (n + 1) (Ψ.1 (n + 2)) = _
    have : Ψ.1 (n + 2) = 0 := by
      rw [show n + 2 = (n) + 2 from rfl]; exact hcv (n + 2) ▸ rfl
    rw [this, map_zero]
    symm; change (inner (𝕜 := ℂ) f g) • (vacuum h).1 (n + 1) = 0
    rw [show (vacuum h).1 (n + 1) = (0 : BosonNParticleSpace h (n + 1)) from by
      simp [vacuum]]
    exact smul_zero _

private lemma creationComponent_tprod (f : h) (n : ℕ) (v : Fin n → h) :
    creationComponent h f n (SymmetricPower.tprod ℂ v) =
    SymmetricPower.tprod ℂ (Fin.cons f v) :=
  creationFun_tprod h f n v

private lemma annihilationComponent_tprod (f : h) (n : ℕ) (k : Fin (n + 1) → h) :
    annihilationComponent h f n (SymmetricPower.tprod ℂ k) =
    ∑ j : Fin (n + 1), @inner ℂ h _ f (k j) •
      SymmetricPower.tprod ℂ (fun i => k (j.succAbove i)) :=
  annihilationFun_tprod h f n k

private lemma ann_cre_tprod (f g : h) (m : ℕ) (v : Fin (m + 1) → h) :
    annihilationComponent h f (m + 1) (creationComponent h g (m + 1)
        (SymmetricPower.tprod ℂ v)) =
    (inner (𝕜 := ℂ) f g : ℂ) • SymmetricPower.tprod ℂ v +
      ∑ i : Fin (m + 1), @inner ℂ h _ f (v i) •
        SymmetricPower.tprod ℂ (Fin.cons g (fun j => v (i.succAbove j))) := by
  have e0 : (fun i : Fin (m + 1) =>
      (Fin.cons g v : Fin (m + 2) → h) ((0 : Fin (m + 2)).succAbove i)) = v := by
    funext i; simp only [Fin.succAbove_zero, Fin.cons_succ]
  have es : ∀ i : Fin (m + 1),
      (fun j : Fin (m + 1) =>
        (Fin.cons g v : Fin (m + 2) → h) ((i.succ).succAbove j))
        = Fin.cons g (fun j => v (i.succAbove j)) := by
    intro i; funext j
    refine Fin.cases ?_ (fun q => ?_) j
    · rw [Fin.succ_succAbove_zero, Fin.cons_zero, Fin.cons_zero]
    · rw [Fin.succ_succAbove_succ, Fin.cons_succ, Fin.cons_succ]
  rw [creationComponent_tprod, annihilationComponent_tprod, Fin.sum_univ_succ,
      Fin.cons_zero, e0]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Fin.cons_succ, es i]

private lemma cre_ann_tprod (f g : h) (m : ℕ) (v : Fin (m + 1) → h) :
    creationComponent h g m (annihilationComponent h f m
        (SymmetricPower.tprod ℂ v)) =
    ∑ i : Fin (m + 1), @inner ℂ h _ f (v i) •
      SymmetricPower.tprod ℂ (Fin.cons g (fun j => v (i.succAbove j))) := by
  rw [annihilationComponent_tprod]
  refine (map_sum (creationComponent h g m) _ Finset.univ).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [LinearMap.map_smul, creationComponent_tprod]
  rfl

private lemma ccr_sector_alg_zero (f g : h) (x : BosonNParticleSpaceAlg h 0) :
    annihilationComponent h f 0 (creationComponent h g 0 x) =
    (inner (𝕜 := ℂ) f g : ℂ) • x := by
  suffices key : (annihilationComponent h f 0).comp (creationComponent h g 0)
      = (inner (𝕜 := ℂ) f g : ℂ) • LinearMap.id from LinearMap.congr_fun key x
  refine LinearMap.ext_on
    (SymmetricPower.span_tprod_eq_top (R := ℂ) (ι := Fin 0) (M := h)) ?_
  rintro _ ⟨v, rfl⟩
  show annihilationComponent h f 0 (creationComponent h g 0 (SymmetricPower.tprod ℂ v))
      = (inner (𝕜 := ℂ) f g : ℂ) • SymmetricPower.tprod ℂ v
  rw [creationComponent_tprod, annihilationComponent_tprod, Fin.sum_univ_one]
  have hfun0 : (fun i : Fin 0 =>
      (Fin.cons g v : Fin 1 → h) ((0 : Fin 1).succAbove i)) = v := by
    funext i; exact i.elim0
  rw [Fin.cons_zero, hfun0]

private lemma ccr_sector_alg_succ (f g : h) (m : ℕ) (x : BosonNParticleSpaceAlg h (m + 1)) :
    annihilationComponent h f (m + 1) (creationComponent h g (m + 1) x)
    - creationComponent h g m (annihilationComponent h f m x)
    = (inner (𝕜 := ℂ) f g : ℂ) • x := by
  suffices key : (annihilationComponent h f (m + 1)).comp (creationComponent h g (m + 1))
      - (creationComponent h g m).comp (annihilationComponent h f m)
      = (inner (𝕜 := ℂ) f g : ℂ) • LinearMap.id from LinearMap.congr_fun key x
  refine LinearMap.ext_on
    (SymmetricPower.span_tprod_eq_top (R := ℂ) (ι := Fin (m + 1)) (M := h)) ?_
  rintro _ ⟨v, rfl⟩
  show annihilationComponent h f (m + 1) (creationComponent h g (m + 1)
        (SymmetricPower.tprod ℂ v))
      - creationComponent h g m (annihilationComponent h f m (SymmetricPower.tprod ℂ v))
      = (inner (𝕜 := ℂ) f g : ℂ) • SymmetricPower.tprod ℂ v
  rw [ann_cre_tprod, cre_ann_tprod]; abel

private lemma ccr_sectorH_zero (f g : h) (y : BosonNParticleSpace h 0) :
    annihilationH h f 0 (creationH h g 0 y) = (inner (𝕜 := ℂ) f g : ℂ) • y := by
  refine UniformSpace.Completion.induction_on y ?_ (fun a => ?_)
  · exact isClosed_eq
      ((annihilationH h f 0).continuous.comp (creationH h g 0).continuous)
      (continuous_id.const_smul (inner ℂ f g))
  · rw [show creationH h g 0 ((a : BosonNParticleSpaceAlg h 0) :
            UniformSpace.Completion (BosonNParticleSpaceAlg h 0))
          = ((creationComponentL h g 0 a : BosonNParticleSpaceAlg h 1) :
              UniformSpace.Completion (BosonNParticleSpaceAlg h 1))
        from (creationComponentL h g 0).completion_apply_coe a,
        show annihilationH h f 0
            ((creationComponentL h g 0 a : BosonNParticleSpaceAlg h 1) :
              UniformSpace.Completion (BosonNParticleSpaceAlg h 1))
          = ((annihilationComponentL h f 0 (creationComponentL h g 0 a) :
              BosonNParticleSpaceAlg h 0) :
              UniformSpace.Completion (BosonNParticleSpaceAlg h 0))
        from (annihilationComponentL h f 0).completion_apply_coe (creationComponentL h g 0 a),
        show annihilationComponentL h f 0 (creationComponentL h g 0 a)
          = (inner (𝕜 := ℂ) f g : ℂ) • a from ccr_sector_alg_zero h f g a]
    exact UniformSpace.Completion.coe_smul (inner (𝕜 := ℂ) f g) a

private lemma ccr_sectorH_succ (f g : h) (m : ℕ) (y : BosonNParticleSpace h (m + 1)) :
    annihilationH h f (m + 1) (creationH h g (m + 1) y)
    - creationH h g m (annihilationH h f m y)
    = (inner (𝕜 := ℂ) f g : ℂ) • y := by
  refine UniformSpace.Completion.induction_on y ?_ (fun a => ?_)
  · exact isClosed_eq
      (((annihilationH h f (m + 1)).continuous.comp (creationH h g (m + 1)).continuous).sub
        ((creationH h g m).continuous.comp (annihilationH h f m).continuous))
      (continuous_id.const_smul (inner ℂ f g))
  · rw [show creationH h g (m + 1) ((a : BosonNParticleSpaceAlg h (m + 1)) :
            UniformSpace.Completion (BosonNParticleSpaceAlg h (m + 1)))
          = ((creationComponentL h g (m + 1) a : BosonNParticleSpaceAlg h (m + 2)) :
              UniformSpace.Completion (BosonNParticleSpaceAlg h (m + 2)))
        from (creationComponentL h g (m + 1)).completion_apply_coe a,
        show annihilationH h f (m + 1)
            ((creationComponentL h g (m + 1) a : BosonNParticleSpaceAlg h (m + 2)) :
              UniformSpace.Completion (BosonNParticleSpaceAlg h (m + 2)))
          = ((annihilationComponentL h f (m + 1) (creationComponentL h g (m + 1) a) :
              BosonNParticleSpaceAlg h (m + 1)) :
              UniformSpace.Completion (BosonNParticleSpaceAlg h (m + 1)))
        from (annihilationComponentL h f (m + 1)).completion_apply_coe
          (creationComponentL h g (m + 1) a),
        show annihilationH h f m ((a : BosonNParticleSpaceAlg h (m + 1)) :
              UniformSpace.Completion (BosonNParticleSpaceAlg h (m + 1)))
          = ((annihilationComponentL h f m a : BosonNParticleSpaceAlg h m) :
              UniformSpace.Completion (BosonNParticleSpaceAlg h m))
        from (annihilationComponentL h f m).completion_apply_coe a,
        show creationH h g m ((annihilationComponentL h f m a : BosonNParticleSpaceAlg h m) :
              UniformSpace.Completion (BosonNParticleSpaceAlg h m))
          = ((creationComponentL h g m (annihilationComponentL h f m a) :
              BosonNParticleSpaceAlg h (m + 1)) :
              UniformSpace.Completion (BosonNParticleSpaceAlg h (m + 1)))
        from (creationComponentL h g m).completion_apply_coe (annihilationComponentL h f m a)]
    erw [← UniformSpace.Completion.coe_sub
          (annihilationComponentL h f (m + 1) (creationComponentL h g (m + 1) a))
          (creationComponentL h g m (annihilationComponentL h f m a))]
    rw [show annihilationComponentL h f (m + 1) (creationComponentL h g (m + 1) a)
          - creationComponentL h g m (annihilationComponentL h f m a)
          = (inner (𝕜 := ℂ) f g : ℂ) • a from ccr_sector_alg_succ h f g m a]
    exact UniformSpace.Completion.coe_smul (inner (𝕜 := ℂ) f g) a

lemma creation_memℓp_of_finite (g : h) (Ψ : BoseFockSpace h) (N : ℕ)
    (hΨ : ∀ n, N ≤ n → Ψ.1 n = 0) :
    Memℓp (fun n => match n with
      | 0 => (0 : BosonNParticleSpace h 0)
      | k + 1 => creationH h g k (Ψ.1 k)) 2 := by
  apply (memℓp_zero ?_).of_exponent_ge zero_le
  apply Set.Finite.subset (Set.finite_Iic N)
  intro n hn
  simp only [Set.mem_setOf_eq, ne_eq] at hn
  rw [Set.mem_Iic]
  match n with
  | 0 => exact Nat.zero_le N
  | k + 1 =>
    by_contra hgt
    rw [not_le] at hgt
    apply hn
    show creationH h g k (Ψ.1 k) = 0
    rw [hΨ k (by omega), map_zero]

lemma annihilation_memℓp_of_finite (f : h) (Ψ : BoseFockSpace h) (N : ℕ)
    (hΨ : ∀ n, N ≤ n → Ψ.1 n = 0) :
    Memℓp (fun n => annihilationH h f n (Ψ.1 (n + 1))) 2 := by
  apply (memℓp_zero ?_).of_exponent_ge zero_le
  apply Set.Finite.subset (Set.finite_Iic N)
  intro n hn
  simp only [Set.mem_setOf_eq, ne_eq] at hn
  rw [Set.mem_Iic]
  by_contra hgt
  rw [not_le] at hgt
  exact hn (by rw [hΨ (n + 1) (by omega), map_zero])

set_option backward.isDefEq.respectTransparency false in
theorem ccr (f g : h) (Ψ : BoseFockSpace h)
    (hΨ : ∃ N, ∀ n, N ≤ n → Ψ.1 n = 0) :
    annihilation h f (creation h g Ψ) -
    creation h g (annihilation h f Ψ) =
    (inner (𝕜 := ℂ) f g : ℂ) • Ψ := by
  obtain ⟨N, hΨN⟩ := hΨ
  have hcre_mem := creation_memℓp_of_finite h g Ψ N hΨN
  have hcre_eq : creation h g Ψ = ⟨fun n => match n with
      | 0 => (0 : BosonNParticleSpace h 0)
      | k + 1 => creationH h g k (Ψ.1 k), hcre_mem⟩ := by
    simp only [creation]; rw [dif_pos hcre_mem]
  have hcre_valS : ∀ k, (creation h g Ψ).1 (k + 1) = creationH h g k (Ψ.1 k) :=
    fun k => by rw [hcre_eq]
  have hcre_fin : ∀ n, N + 1 ≤ n → (creation h g Ψ).1 n = 0 := by
    intro n hn
    match n with
    | 0 => omega
    | k + 1 => rw [hcre_valS k, hΨN k (by omega), map_zero]
  have hann_mem := annihilation_memℓp_of_finite h f Ψ N hΨN
  have hann_eq : annihilation h f Ψ
      = ⟨fun n => annihilationH h f n (Ψ.1 (n + 1)), hann_mem⟩ := by
    simp only [annihilation]; rw [dif_pos hann_mem]
  have hann_valS : ∀ n, (annihilation h f Ψ).1 n = annihilationH h f n (Ψ.1 (n + 1)) :=
    fun n => by rw [hann_eq]
  have hann_fin : ∀ n, N ≤ n → (annihilation h f Ψ).1 n = 0 := by
    intro n hn; rw [hann_valS n, hΨN (n + 1) (by omega), map_zero]
  have houter_a_mem := annihilation_memℓp_of_finite h f (creation h g Ψ) (N + 1) hcre_fin
  have houter_a_eq : annihilation h f (creation h g Ψ)
      = ⟨fun n => annihilationH h f n ((creation h g Ψ).1 (n + 1)), houter_a_mem⟩ := by
    simp only [annihilation]; rw [dif_pos houter_a_mem]
  have houter_c_mem := creation_memℓp_of_finite h g (annihilation h f Ψ) N hann_fin
  have houter_c_eq : creation h g (annihilation h f Ψ) = ⟨fun n => match n with
      | 0 => (0 : BosonNParticleSpace h 0)
      | k + 1 => creationH h g k ((annihilation h f Ψ).1 k), houter_c_mem⟩ := by
    simp only [creation]; rw [dif_pos houter_c_mem]
  apply lp.ext
  funext n
  show (annihilation h f (creation h g Ψ)).1 n - (creation h g (annihilation h f Ψ)).1 n
      = (inner (𝕜 := ℂ) f g : ℂ) • Ψ.1 n
  rw [houter_a_eq, houter_c_eq]
  match n with
  | 0 =>
    show annihilationH h f 0 ((creation h g Ψ).1 (0 + 1)) - (0 : BosonNParticleSpace h 0)
        = (inner (𝕜 := ℂ) f g : ℂ) • Ψ.1 0
    rw [sub_zero, hcre_valS 0]
    exact ccr_sectorH_zero h f g (Ψ.1 0)
  | k + 1 =>
    show annihilationH h f (k + 1) ((creation h g Ψ).1 (k + 1 + 1))
        - creationH h g k ((annihilation h f Ψ).1 k)
        = (inner (𝕜 := ℂ) f g : ℂ) • Ψ.1 (k + 1)
    rw [hcre_valS (k + 1), hann_valS k]
    exact ccr_sectorH_succ h f g k (Ψ.1 (k + 1))

def finiteParticle : Submodule ℂ (BoseFockSpace h) where
  carrier := { Ψ | ∃ N, ∀ n, N ≤ n → Ψ.1 n = 0 }
  add_mem' := fun {a b} ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ =>
    ⟨max N₁ N₂, fun n hn => by
      show a.1 n + b.1 n = 0
      rw [h₁ n ((le_max_left _ _).trans hn), h₂ n ((le_max_right _ _).trans hn), add_zero]⟩
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  smul_mem' := fun c Ψ ⟨N, hN⟩ =>
    ⟨N, fun n hn => by show c • Ψ.1 n = 0; rw [hN n hn, smul_zero]⟩

theorem mem_finiteParticle_iff {Ψ : BoseFockSpace h} :
    Ψ ∈ finiteParticle h ↔ ∃ N, ∀ n, N ≤ n → Ψ.1 n = 0 := Iff.rfl

theorem vacuum_mem_finiteParticle : vacuum h ∈ finiteParticle h :=
  ⟨1, fun n hn => by
    simp only [vacuum]
    exact lp.single_apply_ne 2 0 _ (by omega)⟩

theorem single_mem_finiteParticle (i : ℕ) (v : BosonNParticleSpace h i) :
    lp.single 2 i v ∈ finiteParticle h :=
  ⟨i + 1, fun n hn => lp.single_apply_ne 2 i v (by omega)⟩

theorem finiteParticle_dense :
    Dense ((finiteParticle h : Submodule ℂ (BoseFockSpace h)) : Set (BoseFockSpace h)) := by
  intro Ψ
  have hsum : HasSum (fun i : ℕ => lp.single 2 i (Ψ.1 i)) Ψ :=
    lp.hasSum_single (by norm_num) Ψ
  refine mem_closure_of_tendsto hsum (Filter.Eventually.of_forall fun s => ?_)
  exact Submodule.sum_mem _ fun i _ => single_mem_finiteParticle h i (Ψ.1 i)

set_option backward.isDefEq.respectTransparency false in
theorem creation_eq_of_finite (g : h) {Ψ : BoseFockSpace h} (N : ℕ)
    (hΨ : ∀ n, N ≤ n → Ψ.1 n = 0) :
    creation h g Ψ = ⟨fun n => match n with
      | 0 => (0 : BosonNParticleSpace h 0)
      | k + 1 => creationH h g k (Ψ.1 k), creation_memℓp_of_finite h g Ψ N hΨ⟩ := by
  simp only [creation]
  split
  · rfl
  · rename_i hneg; exact absurd (creation_memℓp_of_finite h g Ψ N hΨ) hneg

set_option backward.isDefEq.respectTransparency false in
theorem annihilation_eq_of_finite (f : h) {Ψ : BoseFockSpace h} (N : ℕ)
    (hΨ : ∀ n, N ≤ n → Ψ.1 n = 0) :
    annihilation h f Ψ
      = ⟨fun n => annihilationH h f n (Ψ.1 (n + 1)), annihilation_memℓp_of_finite h f Ψ N hΨ⟩ := by
  simp only [annihilation]
  split
  · rfl
  · rename_i hneg; exact absurd (annihilation_memℓp_of_finite h f Ψ N hΨ) hneg

theorem creation_mem_finiteParticle (g : h) {Ψ : BoseFockSpace h}
    (hΨ : Ψ ∈ finiteParticle h) : creation h g Ψ ∈ finiteParticle h := by
  obtain ⟨N, hN⟩ := hΨ
  refine ⟨N + 1, fun n hn => ?_⟩
  rw [creation_eq_of_finite h g N hN]
  match n with
  | 0 => rfl
  | k + 1 =>
    show creationH h g k (Ψ.1 k) = 0
    rw [hN k (by omega), map_zero]

theorem annihilation_mem_finiteParticle (f : h) {Ψ : BoseFockSpace h}
    (hΨ : Ψ ∈ finiteParticle h) : annihilation h f Ψ ∈ finiteParticle h := by
  obtain ⟨N, hN⟩ := hΨ
  refine ⟨N, fun n hn => ?_⟩
  rw [annihilation_eq_of_finite h f N hN]
  show annihilationH h f n (Ψ.1 (n + 1)) = 0
  rw [hN (n + 1) (by omega), map_zero]

theorem creation_add_of_finite (g : h) {x y : BoseFockSpace h}
    (hx : x ∈ finiteParticle h) (hy : y ∈ finiteParticle h) :
    creation h g (x + y) = creation h g x + creation h g y := by
  obtain ⟨Nx, hNx⟩ := hx
  obtain ⟨Ny, hNy⟩ := hy
  have hxy : ∀ n, max Nx Ny ≤ n → (x + y).1 n = 0 := fun n hn => by
    show x.1 n + y.1 n = 0
    rw [hNx n ((le_max_left _ _).trans hn), hNy n ((le_max_right _ _).trans hn), add_zero]
  rw [creation_eq_of_finite h g Nx hNx, creation_eq_of_finite h g Ny hNy,
      creation_eq_of_finite h g (max Nx Ny) hxy]
  apply lp.ext
  funext n
  match n with
  | 0 => show (0 : BosonNParticleSpace h 0) = 0 + 0; rw [add_zero]
  | k + 1 =>
    show creationH h g k ((x + y).1 k) = creationH h g k (x.1 k) + creationH h g k (y.1 k)
    have hc : (x + y).1 k = x.1 k + y.1 k := rfl
    rw [hc, map_add]

theorem annihilation_add_of_finite (f : h) {x y : BoseFockSpace h}
    (hx : x ∈ finiteParticle h) (hy : y ∈ finiteParticle h) :
    annihilation h f (x + y) = annihilation h f x + annihilation h f y := by
  obtain ⟨Nx, hNx⟩ := hx
  obtain ⟨Ny, hNy⟩ := hy
  have hxy : ∀ n, max Nx Ny ≤ n → (x + y).1 n = 0 := fun n hn => by
    show x.1 n + y.1 n = 0
    rw [hNx n ((le_max_left _ _).trans hn), hNy n ((le_max_right _ _).trans hn), add_zero]
  rw [annihilation_eq_of_finite h f Nx hNx, annihilation_eq_of_finite h f Ny hNy,
      annihilation_eq_of_finite h f (max Nx Ny) hxy]
  apply lp.ext
  funext n
  show annihilationH h f n ((x + y).1 (n + 1))
      = annihilationH h f n (x.1 (n + 1)) + annihilationH h f n (y.1 (n + 1))
  have hc : (x + y).1 (n + 1) = x.1 (n + 1) + y.1 (n + 1) := rfl
  rw [hc, map_add]

namespace DomainEscaper

variable {h}

set_option backward.isDefEq.respectTransparency false in
theorem creation_eq_zero_of_not_memℓp (f : h) (Ψ : BoseFockSpace h)
    (hnm : ¬ Memℓp (fun n => match n with
        | 0 => (0 : BosonNParticleSpace h 0)
        | k + 1 => creationH h f k (Ψ.1 k)) 2) : creation h f Ψ = 0 := by
  simp only [creation]
  split
  · rename_i hmem; exact absurd hmem hnm
  · rfl

theorem annihilation_add_vacuum (f : h) (Φ : BoseFockSpace h) :
    annihilation h f (Φ + vacuum h) = annihilation h f Φ := by
  have hvac : ∀ n : ℕ, (vacuum h).1 (n + 1) = 0 := fun n => by
    simp only [vacuum]
    exact lp.single_apply_ne 2 0 _ (by omega : n + 1 ≠ 0)
  have hfun : (fun n => annihilationH h f n ((Φ + vacuum h).1 (n + 1)))
            = (fun n => annihilationH h f n (Φ.1 (n + 1))) := by
    funext n
    have hc : (Φ + vacuum h).1 (n + 1) = Φ.1 (n + 1) + (vacuum h).1 (n + 1) := rfl
    rw [hc, hvac n, add_zero]
  simp only [annihilation]
  rw [hfun]

theorem creComp_add_vacuum_memℓp_iff (f : h) (Φ : BoseFockSpace h) :
    Memℓp (fun n => match n with
        | 0 => (0 : BosonNParticleSpace h 0)
        | k + 1 => creationH h f k ((Φ + vacuum h).1 k)) 2
    ↔ Memℓp (fun n => match n with
        | 0 => (0 : BosonNParticleSpace h 0)
        | k + 1 => creationH h f k (Φ.1 k)) 2 := by
  classical
  set A : (n : ℕ) → BosonNParticleSpace h n := fun n => match n with
      | 0 => (0 : BosonNParticleSpace h 0)
      | k + 1 => creationH h f k ((Φ + vacuum h).1 k) with hA
  set B : (n : ℕ) → BosonNParticleSpace h n := fun n => match n with
      | 0 => (0 : BosonNParticleSpace h 0)
      | k + 1 => creationH h f k (Φ.1 k) with hB
  set C : (n : ℕ) → BosonNParticleSpace h n := fun n => match n with
      | 0 => (0 : BosonNParticleSpace h 0)
      | k + 1 => creationH h f k ((vacuum h).1 k) with hC
  have hvac : ∀ n : ℕ, (vacuum h).1 (n + 1) = 0 := fun n => by
    simp only [vacuum]
    exact lp.single_apply_ne 2 0 _ (by omega : n + 1 ≠ 0)
  have hCmem : Memℓp C 2 := by
    apply (memℓp_zero ?_).of_exponent_ge zero_le
    apply Set.Finite.subset (Set.finite_Iic 1)
    intro n hn
    simp only [Set.mem_setOf_eq, ne_eq] at hn
    rw [Set.mem_Iic]
    by_contra hgt
    rw [not_le] at hgt
    apply hn
    match n with
    | 0 => rfl
    | 1 => omega
    | k + 2 =>
      show creationH h f (k + 1) ((vacuum h).1 (k + 1)) = 0
      rw [hvac k, map_zero]
  have hAeq : A = fun n => B n + C n := by
    funext n
    match n with
    | 0 => simp [hA, hB, hC]
    | k + 1 =>
      show creationH h f k ((Φ + vacuum h).1 k) = creationH h f k (Φ.1 k)
              + creationH h f k ((vacuum h).1 k)
      have hc : (Φ + vacuum h).1 k = Φ.1 k + (vacuum h).1 k := rfl
      rw [hc, map_add]
  constructor
  · intro hAm
    have : B = fun n => A n - C n := by
      funext n; rw [hAeq]; ring_nf; simp
    rw [this]
    exact hAm.sub hCmem
  · intro hBm
    rw [hAeq]
    exact hBm.add hCmem

theorem creation_vacuum_ne_zero (f : h) (hf : f ≠ 0) :
    creation h f (vacuum h) ≠ 0 := by
  intro hzero
  have hccr := ccr_vacuum h f f
  rw [vacuum_annihilation, creation_zero, sub_zero, hzero, annihilation_zero] at hccr
  have hin : (inner (𝕜 := ℂ) f f : ℂ) ≠ 0 := by simpa using hf
  have hvne : (vacuum h) ≠ 0 := by
    intro hv
    have hn := vacuum_norm h
    rw [hv, norm_zero] at hn
    exact zero_ne_one hn
  exact hvne ((smul_eq_zero.mp hccr.symm).resolve_left hin)

theorem segalFn_not_additive
    (f : h) (hf : f ≠ 0) (Φ : BoseFockSpace h)
    (hesc : ¬ Memℓp (fun n => match n with
        | 0 => (0 : BosonNParticleSpace h 0)
        | k + 1 => creationH h f k (Φ.1 k)) 2) :
    ¬ (∀ x y : BoseFockSpace h,
        annihilation h f (x + y) + creation h f (x + y)
          = (annihilation h f x + creation h f x)
            + (annihilation h f y + creation h f y)) := by
  intro hadd
  have hesc' : ¬ Memℓp (fun n => match n with
      | 0 => (0 : BosonNParticleSpace h 0)
      | k + 1 => creationH h f k ((Φ + vacuum h).1 k)) 2 :=
    fun hm => hesc ((creComp_add_vacuum_memℓp_iff f Φ).mp hm)
  have H := hadd Φ (vacuum h)
  rw [creation_eq_zero_of_not_memℓp f _ hesc',
      creation_eq_zero_of_not_memℓp f _ hesc,
      annihilation_add_vacuum, vacuum_annihilation] at H
  simp only [add_zero, zero_add] at H
  apply creation_vacuum_ne_zero f hf
  have hd := congrArg (fun z => z - annihilation h f Φ) H
  simpa using hd.symm

def FP (Ψ : BoseFockSpace h) : Prop := ∃ N, ∀ n, N ≤ n → Ψ.1 n = 0

lemma creMem (f : h) (Ψ : BoseFockSpace h) (hΨ : FP Ψ) :
    Memℓp (fun n => match n with
      | 0 => (0 : BosonNParticleSpace h 0)
      | k + 1 => creationH h f k (Ψ.1 k)) 2 := by
  obtain ⟨N, hN⟩ := hΨ
  apply (memℓp_zero ?_).of_exponent_ge zero_le
  apply Set.Finite.subset (Set.finite_Iic N)
  intro n hn
  simp only [Set.mem_setOf_eq, ne_eq] at hn
  rw [Set.mem_Iic]
  match n with
  | 0 => exact Nat.zero_le N
  | k + 1 =>
    by_contra hgt
    rw [not_le] at hgt
    apply hn
    show creationH h f k (Ψ.1 k) = 0
    rw [hN k (by omega), map_zero]

lemma annMem (f : h) (Ψ : BoseFockSpace h) (hΨ : FP Ψ) :
    Memℓp (fun n => annihilationH h f n (Ψ.1 (n + 1))) 2 := by
  obtain ⟨N, hN⟩ := hΨ
  apply (memℓp_zero ?_).of_exponent_ge zero_le
  apply Set.Finite.subset (Set.finite_Iic N)
  intro n hn
  simp only [Set.mem_setOf_eq, ne_eq] at hn
  rw [Set.mem_Iic]
  by_contra hgt
  rw [not_le] at hgt
  exact hn (by rw [hN (n + 1) (by omega), map_zero])

set_option backward.isDefEq.respectTransparency false in
lemma creation_coe_succ (f : h) (Ψ : BoseFockSpace h) (hΨ : FP Ψ) (n : ℕ) :
    (creation h f Ψ).1 (n + 1) = creationH h f n (Ψ.1 n) := by
  simp only [creation]
  split
  · rfl
  · rename_i hmem; exact absurd (creMem f Ψ hΨ) hmem

set_option backward.isDefEq.respectTransparency false in
lemma annihilation_coe (f : h) (Ψ : BoseFockSpace h) (hΨ : FP Ψ) (n : ℕ) :
    (annihilation h f Ψ).1 n = annihilationH h f n (Ψ.1 (n + 1)) := by
  simp only [annihilation]
  split
  · rfl
  · rename_i hmem; exact absurd (annMem f Ψ hΨ) hmem

lemma FP_creation (f : h) (Ψ : BoseFockSpace h) (hΨ : FP Ψ) : FP (creation h f Ψ) := by
  obtain ⟨N, hN⟩ := hΨ
  refine ⟨N + 1, ?_⟩
  intro n hn
  match n with
  | 0 => exact creation_sector0 h f Ψ
  | k + 1 =>
    rw [creation_coe_succ f Ψ ⟨N, hN⟩ k, hN k (by omega), map_zero]

lemma FP_smul (c : ℂ) (Ψ : BoseFockSpace h) (hΨ : FP Ψ) : FP (c • Ψ) := by
  obtain ⟨N, hN⟩ := hΨ
  refine ⟨N, fun n hn => ?_⟩
  show c • Ψ.1 n = 0
  rw [hN n hn, smul_zero]

lemma creation_smul_of_finite (f : h) (c : ℂ) (Ψ : BoseFockSpace h) (hΨ : FP Ψ) :
    creation h f (c • Ψ) = c • creation h f Ψ := by
  apply lp.ext; funext n
  match n with
  | 0 =>
    show (creation h f (c • Ψ)).1 0 = (c • creation h f Ψ).1 0
    rw [creation_sector0 h f (c • Ψ)]
    show (0 : BosonNParticleSpace h 0) = c • (creation h f Ψ).1 0
    rw [creation_sector0 h f Ψ, smul_zero]
  | k + 1 =>
    show (creation h f (c • Ψ)).1 (k + 1) = (c • creation h f Ψ).1 (k + 1)
    rw [creation_coe_succ f (c • Ψ) (FP_smul c Ψ hΨ) k]
    show creationH h f k (c • Ψ.1 k) = c • (creation h f Ψ).1 (k + 1)
    rw [creation_coe_succ f Ψ hΨ k, map_smul]

noncomputable def y (f : h) : ℕ → BoseFockSpace h
  | 0 => vacuum h
  | n + 1 => creation h f (y f n)

lemma FP_y (f : h) : ∀ n, FP (y f n)
  | 0 => ⟨1, fun n hn => by
      show (vacuum h).1 n = 0
      simp only [vacuum]
      exact lp.single_apply_ne 2 0 _ (by omega)⟩
  | n + 1 => FP_creation f _ (FP_y f n)

lemma ann_y (f : h) : ∀ n : ℕ,
    annihilation h f (y f (n + 1)) = (((n : ℂ) + 1) * (inner (𝕜 := ℂ) f f)) • y f n
  | 0 => by
      have hccr := ccr_vacuum h f f
      rw [vacuum_annihilation, creation_zero, sub_zero] at hccr
      show annihilation h f (creation h f (vacuum h)) = _
      rw [hccr]
      norm_num
      rfl
  | n + 1 => by
      have hFP := FP_y f (n + 1)
      have hccr := ccr h f f (y f (n + 1)) hFP
      have hstep : annihilation h f (creation h f (y f (n + 1)))
          = (inner (𝕜 := ℂ) f f) • y f (n + 1)
            + creation h f (annihilation h f (y f (n + 1))) := by
        rw [← hccr]; abel
      show annihilation h f (creation h f (y f (n + 1))) = _
      rw [hstep, ann_y f n,
          creation_smul_of_finite f _ (y f n) (FP_y f n)]
      show (inner (𝕜 := ℂ) f f) • y f (n + 1)
            + (((n : ℂ) + 1) * (inner (𝕜 := ℂ) f f)) • creation h f (y f n) = _
      show (inner (𝕜 := ℂ) f f) • y f (n + 1)
            + (((n : ℂ) + 1) * (inner (𝕜 := ℂ) f f)) • y f (n + 1) = _
      rw [← add_smul]
      congr 1
      push_cast
      ring

lemma y_support (f : h) : ∀ n k, k ≠ n → (y f n).1 k = 0
  | 0, k, hk => by
      show (vacuum h).1 k = 0
      simp only [vacuum]
      exact lp.single_apply_ne 2 0 _ hk
  | n + 1, 0, _ => creation_sector0 h f (y f n)
  | n + 1, k + 1, hk => by
      show (creation h f (y f n)).1 (k + 1) = 0
      rw [creation_coe_succ f (y f n) (FP_y f n) k,
          y_support f n k (by omega), map_zero]

lemma y_eq_single (f : h) (n : ℕ) : y f n = lp.single 2 n ((y f n).1 n) := by
  apply lp.ext; funext k
  by_cases hk : k = n
  · subst hk; exact (lp.single_apply_self 2 k _).symm
  · show (y f n).1 k = (lp.single 2 n ((y f n).1 n)).1 k
    rw [y_support f n k hk]
    exact (lp.single_apply_ne 2 n _ hk).symm

lemma norm_y_eq (f : h) (n : ℕ) : ‖y f n‖ = ‖(y f n).1 n‖ := by
  conv_lhs => rw [y_eq_single f n]
  exact lp.norm_single (by norm_num) n _

lemma norm_y_rec (f : h) (n : ℕ) :
    ‖y f (n + 1)‖ ^ 2 = ((n : ℝ) + 1) * ‖f‖ ^ 2 * ‖y f n‖ ^ 2 := by
  have hadj := creation_adjoint h f (y f n) (y f (n + 1))
      (creMem f (y f n) (FP_y f n)) (annMem f (y f (n + 1)) (FP_y f (n + 1)))
  rw [show creation h f (y f n) = y f (n + 1) from rfl, ann_y f n,
      inner_smul_right] at hadj
  simp only [inner_self_eq_norm_sq_to_K] at hadj
  have hc : ((‖y f (n+1)‖ ^ 2 : ℝ) : ℂ)
      = ((((n : ℝ) + 1) * ‖f‖ ^ 2 * ‖y f n‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact hadj
  exact_mod_cast hc

lemma norm_y_pos (f : h) (hf : f ≠ 0) : ∀ n, 0 < ‖y f n‖
  | 0 => by
      show 0 < ‖vacuum h‖
      rw [vacuum_norm]; norm_num
  | n + 1 => by
      have hrec := norm_y_rec f n
      have hprev := norm_y_pos f hf n
      have hfpos : (0:ℝ) < ‖f‖ := norm_pos_iff.mpr hf
      have hsq : 0 < ‖y f (n+1)‖ ^ 2 := by rw [hrec]; positivity
      nlinarith [norm_nonneg (y f (n+1))]

noncomputable def escCoef (f : h) (n : ℕ) : ℂ :=
  ((1 / ((n + 1 : ℝ) * ‖y f n‖) : ℝ) : ℂ)

noncomputable def esc (f : h) (n : ℕ) : BosonNParticleSpace h n :=
  escCoef f n • (y f n).1 n

lemma norm_esc (f : h) (hf : f ≠ 0) (n : ℕ) :
    ‖esc f n‖ = 1 / ((n : ℝ) + 1) := by
  have hy : (0:ℝ) < ‖y f n‖ := norm_y_pos f hf n
  have hn : (0:ℝ) < (n : ℝ) + 1 := by positivity
  have hsec : ‖(y f n).1 n‖ = ‖y f n‖ := (norm_y_eq f n).symm
  show ‖escCoef f n • (y f n).1 n‖ = _
  rw [norm_smul, hsec]
  have : ‖escCoef f n‖ = 1 / (((n : ℝ) + 1) * ‖y f n‖) := by
    show ‖((1 / (((n : ℝ) + 1) * ‖y f n‖) : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [this]
  field_simp

lemma cre_esc_eq (f : h) (n : ℕ) :
    creationH h f n (esc f n) = escCoef f n • (y f (n + 1)).1 (n + 1) := by
  show creationH h f n (escCoef f n • (y f n).1 n) = _
  rw [map_smul, ← creation_coe_succ f (y f n) (FP_y f n) n]
  rfl

lemma norm_cre_esc (f : h) (hf : f ≠ 0) (n : ℕ) :
    ‖creationH h f n (esc f n)‖ = ‖f‖ / Real.sqrt ((n : ℝ) + 1) := by
  have hy : (0:ℝ) < ‖y f n‖ := norm_y_pos f hf n
  have hn : (0:ℝ) < (n : ℝ) + 1 := by positivity
  have hy1 : ‖(y f (n+1)).1 (n+1)‖ = ‖y f (n+1)‖ := (norm_y_eq f (n+1)).symm
  have hrec := norm_y_rec f n
  have hnext : ‖y f (n+1)‖ = Real.sqrt ((n : ℝ) + 1) * ‖f‖ * ‖y f n‖ := by
    have hnn : (0:ℝ) ≤ Real.sqrt ((n : ℝ) + 1) * ‖f‖ * ‖y f n‖ := by positivity
    have : (Real.sqrt ((n : ℝ) + 1) * ‖f‖ * ‖y f n‖) ^ 2
        = ((n : ℝ) + 1) * ‖f‖ ^ 2 * ‖y f n‖ ^ 2 := by
      have hs : Real.sqrt ((n:ℝ) + 1) ^ 2 = (n : ℝ) + 1 :=
        Real.sq_sqrt (le_of_lt hn)
      nlinarith [hs]
    nlinarith [norm_nonneg (y f (n+1)), hrec, this]
  rw [cre_esc_eq, norm_smul, hy1, hnext]
  have hc : ‖escCoef f n‖ = 1 / (((n : ℝ) + 1) * ‖y f n‖) := by
    show ‖((1 / (((n : ℝ) + 1) * ‖y f n‖) : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hc]
  have hsq : Real.sqrt ((n:ℝ) + 1) > 0 := Real.sqrt_pos.mpr hn
  have hs2 : Real.sqrt ((n:ℝ)+1) * Real.sqrt ((n:ℝ)+1) = (n:ℝ)+1 :=
    Real.mul_self_sqrt (le_of_lt hn)
  field_simp
  nlinarith [hs2, hy.le, norm_nonneg f]

lemma esc_memℓp (f : h) (hf : f ≠ 0) : Memℓp (esc f) 2 := by
  apply memℓp_gen
  have hfun : (fun n : ℕ => ‖esc f n‖ ^ (2 : ENNReal).toReal)
      = fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ (2 : ℕ) := by
    funext n
    rw [norm_esc f hf n]
    rw [show (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hfun]
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (2 : ℕ)) := by
    have := (summable_nat_add_iff (f := fun n : ℕ => 1 / ((n : ℝ)) ^ (2 : ℕ)) 1).mpr
      (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa using this
  refine hs.congr (fun n => ?_)
  rw [div_pow, one_pow]

lemma esc_creComp_not_memℓp (f : h) (hf : f ≠ 0) :
    ¬ Memℓp (fun n => match n with
      | 0 => (0 : BosonNParticleSpace h 0)
      | k + 1 => creationH h f k
          ((⟨esc f, esc_memℓp f hf⟩ : BoseFockSpace h).1 k)) 2 := by
  intro hm
  rw [memℓp_gen_iff (by norm_num : (0:ℝ) < (2 : ENNReal).toReal)] at hm
  have hshift := (summable_nat_add_iff (k := 1)).mpr hm
  have hfun : (fun n : ℕ => ‖(match n + 1 with
      | 0 => (0 : BosonNParticleSpace h 0)
      | k + 1 => creationH h f k
          ((⟨esc f, esc_memℓp f hf⟩ : BoseFockSpace h).1 k) : BosonNParticleSpace h (n+1))‖
        ^ (2 : ENNReal).toReal)
      = fun n : ℕ => ‖f‖ ^ 2 / ((n : ℝ) + 1) := by
    funext n
    show ‖creationH h f n (esc f n)‖ ^ (2 : ENNReal).toReal = _
    rw [norm_cre_esc f hf n,
        show (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hn : (0:ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_pow, Real.sq_sqrt (le_of_lt hn)]
  rw [hfun] at hshift
  have hff : (0:ℝ) < ‖f‖ ^ 2 := by positivity
  have hharm : ¬ Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
    intro hc
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) 1).mp (by simpa using hc))
  apply hharm
  have := hshift.mul_left (‖f‖ ^ 2)⁻¹
  refine this.congr (fun n => ?_)
  field_simp

theorem exists_creation_domain_escaper (f : h) (hf : f ≠ 0) :
    ∃ Φ : BoseFockSpace h, ¬ Memℓp (fun n => match n with
      | 0 => (0 : BosonNParticleSpace h 0)
      | k + 1 => creationH h f k (Φ.1 k)) 2 :=
  ⟨⟨esc f, esc_memℓp f hf⟩, esc_creComp_not_memℓp f hf⟩

end DomainEscaper

section SegalFieldAlgebra

variable {h}

abbrev hasFiniteParticles (Ψ : BoseFockSpace h) : Prop :=
  Ψ ∈ finiteParticle h

theorem hasFiniteParticles_iff {Ψ : BoseFockSpace h} :
    hasFiniteParticles Ψ ↔ ∃ N, ∀ n, N ≤ n → Ψ.1 n = 0 := Iff.rfl

theorem vacuum_hasFiniteParticles : hasFiniteParticles (vacuum h) :=
  vacuum_mem_finiteParticle h

theorem zero_hasFiniteParticles : hasFiniteParticles (0 : BoseFockSpace h) :=
  Submodule.zero_mem (finiteParticle h)

theorem hasFiniteParticles_add {Ψ₁ Ψ₂ : BoseFockSpace h}
    (h₁ : hasFiniteParticles Ψ₁) (h₂ : hasFiniteParticles Ψ₂) :
    hasFiniteParticles (Ψ₁ + Ψ₂) :=
  Submodule.add_mem (finiteParticle h) h₁ h₂

theorem hasFiniteParticles_neg {Ψ : BoseFockSpace h}
    (hΨ : hasFiniteParticles Ψ) : hasFiniteParticles (-Ψ) :=
  Submodule.neg_mem (finiteParticle h) hΨ

theorem hasFiniteParticles_sub {Ψ₁ Ψ₂ : BoseFockSpace h}
    (h₁ : hasFiniteParticles Ψ₁) (h₂ : hasFiniteParticles Ψ₂) :
    hasFiniteParticles (Ψ₁ - Ψ₂) :=
  Submodule.sub_mem (finiteParticle h) h₁ h₂

theorem hasFiniteParticles_smul (c : ℂ) {Ψ : BoseFockSpace h}
    (hΨ : hasFiniteParticles Ψ) : hasFiniteParticles (c • Ψ) :=
  Submodule.smul_mem (finiteParticle h) c hΨ

theorem creation_preserve_finiteParticles (f : h) {Ψ : BoseFockSpace h}
    (hΨ : hasFiniteParticles Ψ) : hasFiniteParticles (creation h f Ψ) :=
  creation_mem_finiteParticle h f hΨ

theorem annihilation_preserve_finiteParticles (f : h) {Ψ : BoseFockSpace h}
    (hΨ : hasFiniteParticles Ψ) : hasFiniteParticles (annihilation h f Ψ) :=
  annihilation_mem_finiteParticle h f hΨ

private lemma fin_cons_update_zero {α : Type*} {n : ℕ} (f g : α) (v : Fin n → α) :
    Function.update (Fin.cons f v : Fin (n + 1) → α) 0 g = (Fin.cons g v : Fin (n + 1) → α) := by
  ext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp

set_option backward.isDefEq.respectTransparency false in
private lemma creationComponent_add_left (f g : h) (n : ℕ) (x : BosonNParticleSpaceAlg h n) :
    creationComponent h (f + g) n x =
    creationComponent h f n x + creationComponent h g n x := by
  suffices key : creationComponent h (f + g) n =
      creationComponent h f n + creationComponent h g n from
    LinearMap.congr_fun key x
  refine LinearMap.ext_on
    (SymmetricPower.span_tprod_eq_top (R := ℂ) (ι := Fin n) (M := h)) ?_
  rintro _ ⟨v, rfl⟩
  change creationComponent h (f + g) n (SymmetricPower.tprod ℂ v) =
    creationComponent h f n (SymmetricPower.tprod ℂ v) +
    creationComponent h g n (SymmetricPower.tprod ℂ v)
  rw [creationComponent_tprod, creationComponent_tprod, creationComponent_tprod]
  have h1 := (SymmetricPower.tprod ℂ (ι := Fin (n + 1)) (M := h)).map_update_add
    (Fin.cons f v) 0 f g
  simpa [fin_cons_update_zero] using h1

set_option backward.isDefEq.respectTransparency false in
private lemma creationComponent_smul_left (c : ℂ) (f : h) (n : ℕ)
    (x : BosonNParticleSpaceAlg h n) :
    creationComponent h (c • f) n x = c • creationComponent h f n x := by
  suffices key : creationComponent h (c • f) n = c • creationComponent h f n from
    LinearMap.congr_fun key x
  refine LinearMap.ext_on
    (SymmetricPower.span_tprod_eq_top (R := ℂ) (ι := Fin n) (M := h)) ?_
  rintro _ ⟨v, rfl⟩
  change creationComponent h (c • f) n (SymmetricPower.tprod ℂ v) =
    c • creationComponent h f n (SymmetricPower.tprod ℂ v)
  rw [creationComponent_tprod, creationComponent_tprod]
  have h1 := (SymmetricPower.tprod ℂ (ι := Fin (n + 1)) (M := h)).map_update_smul
    (Fin.cons f v) 0 c f
  simpa [fin_cons_update_zero] using h1

private lemma creationComponent_comm (f g : h) (n : ℕ) (x : BosonNParticleSpaceAlg h n) :
    creationComponent h f (n + 1) (creationComponent h g n x) =
    creationComponent h g (n + 1) (creationComponent h f n x) := by
  suffices key : (creationComponent h f (n + 1)).comp (creationComponent h g n) =
      (creationComponent h g (n + 1)).comp (creationComponent h f n) from
    LinearMap.congr_fun key x
  refine LinearMap.ext_on
    (SymmetricPower.span_tprod_eq_top (R := ℂ) (ι := Fin n) (M := h)) ?_
  rintro _ ⟨v, rfl⟩
  change creationComponent h f (n + 1) (creationComponent h g n (SymmetricPower.tprod ℂ v)) =
    creationComponent h g (n + 1) (creationComponent h f n (SymmetricPower.tprod ℂ v))
  rw [creationComponent_tprod, creationComponent_tprod,
      creationComponent_tprod, creationComponent_tprod]
  let σ : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 (Fin.succ 0)
  have hswap : (Fin.cons f (Fin.cons g v) : Fin (n + 2) → h) =
      (Fin.cons g (Fin.cons f v)) ∘ σ := by
    funext j
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp [σ]
    · refine Fin.cases ?_ (fun k => ?_) j'
      · simp [σ]
      · have h1 : (Fin.succ (Fin.succ k) : Fin (n + 2)) ≠ 0 := Fin.succ_ne_zero _
        have h2 : (Fin.succ (Fin.succ k) : Fin (n + 2)) ≠ Fin.succ 0 :=
          fun heq => Fin.succ_ne_zero k (Fin.succ_injective _ heq)
        have hσ : σ (Fin.succ (Fin.succ k)) = Fin.succ (Fin.succ k) :=
          Equiv.swap_apply_of_ne_of_ne h1 h2
        simp [Function.comp_apply, hσ]
  rw [hswap]
  exact SymmetricPower.tprod_equiv σ (Fin.cons g (Fin.cons f v))

private lemma creationH_add_left (f g : h) (n : ℕ) (y : BosonNParticleSpace h n) :
    creationH h (f + g) n y = creationH h f n y + creationH h g n y := by
  refine UniformSpace.Completion.induction_on y ?_ (fun a => ?_)
  · exact isClosed_eq (creationH h (f + g) n).continuous
      ((creationH h f n).continuous.add (creationH h g n).continuous)
  · rw [show creationH h (f + g) n ((a : BosonNParticleSpaceAlg h n) :
            UniformSpace.Completion (BosonNParticleSpaceAlg h n))
          = ((creationComponentL h (f + g) n a : BosonNParticleSpaceAlg h (n + 1)) :
              UniformSpace.Completion (BosonNParticleSpaceAlg h (n + 1)))
        from (creationComponentL h (f + g) n).completion_apply_coe a,
        show creationH h f n ((a : BosonNParticleSpaceAlg h n) :
            UniformSpace.Completion (BosonNParticleSpaceAlg h n))
          = ((creationComponentL h f n a : BosonNParticleSpaceAlg h (n + 1)) :
              UniformSpace.Completion (BosonNParticleSpaceAlg h (n + 1)))
        from (creationComponentL h f n).completion_apply_coe a,
        show creationH h g n ((a : BosonNParticleSpaceAlg h n) :
            UniformSpace.Completion (BosonNParticleSpaceAlg h n))
          = ((creationComponentL h g n a : BosonNParticleSpaceAlg h (n + 1)) :
              UniformSpace.Completion (BosonNParticleSpaceAlg h (n + 1)))
        from (creationComponentL h g n).completion_apply_coe a]
    erw [← UniformSpace.Completion.coe_add (creationComponentL h f n a)
          (creationComponentL h g n a)]
    congr 1
    exact creationComponent_add_left f g n a

private lemma creationH_smul_left (c : ℂ) (f : h) (n : ℕ) (y : BosonNParticleSpace h n) :
    creationH h (c • f) n y = c • creationH h f n y := by
  refine UniformSpace.Completion.induction_on y ?_ (fun a => ?_)
  · exact isClosed_eq (creationH h (c • f) n).continuous
      ((creationH h f n).continuous.const_smul c)
  · rw [show creationH h (c • f) n ((a : BosonNParticleSpaceAlg h n) :
            UniformSpace.Completion (BosonNParticleSpaceAlg h n))
          = ((creationComponentL h (c • f) n a : BosonNParticleSpaceAlg h (n + 1)) :
              UniformSpace.Completion (BosonNParticleSpaceAlg h (n + 1)))
        from (creationComponentL h (c • f) n).completion_apply_coe a,
        show creationH h f n ((a : BosonNParticleSpaceAlg h n) :
            UniformSpace.Completion (BosonNParticleSpaceAlg h n))
          = ((creationComponentL h f n a : BosonNParticleSpaceAlg h (n + 1)) :
              UniformSpace.Completion (BosonNParticleSpaceAlg h (n + 1)))
        from (creationComponentL h f n).completion_apply_coe a,
        show creationComponentL h (c • f) n a = c • creationComponentL h f n a
        from creationComponent_smul_left c f n a]
    exact UniformSpace.Completion.coe_smul c (creationComponentL h f n a)

private lemma creationH_zero_left (n : ℕ) (y : BosonNParticleSpace h n) :
    creationH h (0 : h) n y = 0 := by
  rw [← zero_smul ℂ (0 : h), creationH_smul_left, zero_smul]

private lemma creationH_neg_left (f : h) (n : ℕ) (y : BosonNParticleSpace h n) :
    creationH h (-f) n y = - creationH h f n y := by
  rw [← neg_one_smul ℂ f, creationH_smul_left, neg_one_smul]

private lemma creationH_comm (f g : h) (n : ℕ) (y : BosonNParticleSpace h n) :
    creationH h f (n + 1) (creationH h g n y) =
    creationH h g (n + 1) (creationH h f n y) := by
  refine UniformSpace.Completion.induction_on y ?_ (fun a => ?_)
  · exact isClosed_eq
      ((creationH h f (n + 1)).continuous.comp (creationH h g n).continuous)
      ((creationH h g (n + 1)).continuous.comp (creationH h f n).continuous)
  · rw [show creationH h g n ((a : BosonNParticleSpaceAlg h n) :
            UniformSpace.Completion (BosonNParticleSpaceAlg h n))
          = ((creationComponentL h g n a : BosonNParticleSpaceAlg h (n + 1)) :
              UniformSpace.Completion (BosonNParticleSpaceAlg h (n + 1)))
        from (creationComponentL h g n).completion_apply_coe a,
        show creationH h f (n + 1)
            ((creationComponentL h g n a : BosonNParticleSpaceAlg h (n + 1)) :
              UniformSpace.Completion (BosonNParticleSpaceAlg h (n + 1)))
          = ((creationComponentL h f (n + 1) (creationComponentL h g n a) :
              BosonNParticleSpaceAlg h (n + 2)) :
              UniformSpace.Completion (BosonNParticleSpaceAlg h (n + 2)))
        from (creationComponentL h f (n + 1)).completion_apply_coe (creationComponentL h g n a),
        show creationH h f n ((a : BosonNParticleSpaceAlg h n) :
            UniformSpace.Completion (BosonNParticleSpaceAlg h n))
          = ((creationComponentL h f n a : BosonNParticleSpaceAlg h (n + 1)) :
              UniformSpace.Completion (BosonNParticleSpaceAlg h (n + 1)))
        from (creationComponentL h f n).completion_apply_coe a,
        show creationH h g (n + 1)
            ((creationComponentL h f n a : BosonNParticleSpaceAlg h (n + 1)) :
              UniformSpace.Completion (BosonNParticleSpaceAlg h (n + 1)))
          = ((creationComponentL h g (n + 1) (creationComponentL h f n a) :
              BosonNParticleSpaceAlg h (n + 2)) :
              UniformSpace.Completion (BosonNParticleSpaceAlg h (n + 2)))
        from (creationComponentL h g (n + 1)).completion_apply_coe (creationComponentL h f n a)]
    congr 1
    exact creationComponent_comm f g n a

private lemma annihilationH_add_left (f g : h) (n : ℕ) (y : BosonNParticleSpace h (n + 1)) :
    annihilationH h (f + g) n y = annihilationH h f n y + annihilationH h g n y := by
  apply ext_inner_left ℂ; intro x
  rw [← creationH_adjoint, creationH_add_left, inner_add_left,
      creationH_adjoint, creationH_adjoint, ← inner_add_right]

private lemma annihilationH_smul_left (c : ℂ) (f : h) (n : ℕ)
    (y : BosonNParticleSpace h (n + 1)) :
    annihilationH h (c • f) n y = starRingEnd ℂ c • annihilationH h f n y := by
  apply ext_inner_left ℂ; intro x
  rw [← creationH_adjoint, creationH_smul_left, inner_smul_left,
      creationH_adjoint, ← inner_smul_right]

private lemma annihilationH_zero_left (n : ℕ) (y : BosonNParticleSpace h (n + 1)) :
    annihilationH h (0 : h) n y = 0 := by
  rw [← zero_smul ℂ (0 : h), annihilationH_smul_left, map_zero, zero_smul]

private lemma annihilationH_neg_left (f : h) (n : ℕ) (y : BosonNParticleSpace h (n + 1)) :
    annihilationH h (-f) n y = - annihilationH h f n y := by
  rw [← neg_one_smul ℂ f, annihilationH_smul_left, map_neg, map_one, neg_one_smul]

private lemma annihilationH_comm (f g : h) (n : ℕ) (y : BosonNParticleSpace h (n + 2)) :
    annihilationH h f n (annihilationH h g (n + 1) y) =
    annihilationH h g n (annihilationH h f (n + 1) y) := by
  apply ext_inner_left ℂ; intro x
  rw [← creationH_adjoint, ← creationH_adjoint, creationH_comm,
      creationH_adjoint, creationH_adjoint]

theorem annihilation_vacuum (f : h) : annihilation h f (vacuum h) = 0 :=
  vacuum_annihilation h f

set_option backward.isDefEq.respectTransparency false in
theorem creation_zero_left (Ψ : BoseFockSpace h) : creation h (0 : h) Ψ = 0 := by
  apply lp.ext; funext n
  change (creation h (0 : h) Ψ).1 n = 0
  simp only [creation]
  split
  · match n with
    | 0 => rfl
    | k + 1 => exact creationH_zero_left k (Ψ.1 k)
  · rfl

set_option backward.isDefEq.respectTransparency false in
theorem annihilation_zero_left (Ψ : BoseFockSpace h) : annihilation h (0 : h) Ψ = 0 := by
  apply lp.ext; funext n
  change (annihilation h (0 : h) Ψ).1 n = 0
  simp only [annihilation]
  split
  · exact annihilationH_zero_left n (Ψ.1 (n + 1))
  · rfl

theorem creation_smul_left (c : ℂ) (f : h) {Ψ : BoseFockSpace h}
    (hΨ : hasFiniteParticles Ψ) :
    creation h (c • f) Ψ = c • creation h f Ψ := by
  obtain ⟨N, hN⟩ := hΨ
  rw [creation_eq_of_finite h (c • f) N hN, creation_eq_of_finite h f N hN]
  apply lp.ext; funext n
  match n with
  | 0 => change (0 : BosonNParticleSpace h 0) = c • 0; rw [smul_zero]
  | k + 1 => exact creationH_smul_left c f k (Ψ.1 k)

theorem annihilation_smul_left (c : ℂ) (f : h) {Ψ : BoseFockSpace h}
    (hΨ : hasFiniteParticles Ψ) :
    annihilation h (c • f) Ψ = starRingEnd ℂ c • annihilation h f Ψ := by
  obtain ⟨N, hN⟩ := hΨ
  rw [annihilation_eq_of_finite h (c • f) N hN, annihilation_eq_of_finite h f N hN]
  apply lp.ext; funext n
  exact annihilationH_smul_left c f n (Ψ.1 (n + 1))

theorem creation_neg_left (f : h) {Ψ : BoseFockSpace h}
    (hΨ : hasFiniteParticles Ψ) :
    creation h (-f) Ψ = - creation h f Ψ := by
  rw [← neg_one_smul ℂ f, creation_smul_left (-1) f hΨ, neg_one_smul]

theorem annihilation_neg_left (f : h) {Ψ : BoseFockSpace h}
    (hΨ : hasFiniteParticles Ψ) :
    annihilation h (-f) Ψ = - annihilation h f Ψ := by
  rw [← neg_one_smul ℂ f, annihilation_smul_left (-1) f hΨ, map_neg, map_one, neg_one_smul]

theorem creation_add_left (f g : h) {Ψ : BoseFockSpace h}
    (hΨ : hasFiniteParticles Ψ) :
    creation h (f + g) Ψ = creation h f Ψ + creation h g Ψ := by
  obtain ⟨N, hN⟩ := hΨ
  rw [creation_eq_of_finite h (f + g) N hN,
      creation_eq_of_finite h f N hN,
      creation_eq_of_finite h g N hN]
  apply lp.ext; funext n
  match n with
  | 0 => change (0 : BosonNParticleSpace h 0) = 0 + 0; rw [add_zero]
  | k + 1 => exact creationH_add_left f g k (Ψ.1 k)

theorem annihilation_add_left (f g : h) {Ψ : BoseFockSpace h}
    (hΨ : hasFiniteParticles Ψ) :
    annihilation h (f + g) Ψ = annihilation h f Ψ + annihilation h g Ψ := by
  obtain ⟨N, hN⟩ := hΨ
  rw [annihilation_eq_of_finite h (f + g) N hN,
      annihilation_eq_of_finite h f N hN,
      annihilation_eq_of_finite h g N hN]
  apply lp.ext; funext n
  exact annihilationH_add_left f g n (Ψ.1 (n + 1))

theorem creation_smul_of_finite (f : h) (c : ℂ) {Ψ : BoseFockSpace h}
    (hΨ : hasFiniteParticles Ψ) :
    creation h f (c • Ψ) = c • creation h f Ψ :=
  DomainEscaper.creation_smul_of_finite f c Ψ hΨ

theorem annihilation_smul_of_finite (f : h) (c : ℂ) {Ψ : BoseFockSpace h}
    (hΨ : hasFiniteParticles Ψ) :
    annihilation h f (c • Ψ) = c • annihilation h f Ψ := by
  obtain ⟨N, hN⟩ := hΨ
  obtain ⟨Nc, hNc⟩ := hasFiniteParticles_smul c ⟨N, hN⟩
  rw [annihilation_eq_of_finite h f Nc hNc, annihilation_eq_of_finite h f N hN]
  apply lp.ext; funext n
  change annihilationH h f n (c • Ψ.1 (n + 1)) = c • annihilationH h f n (Ψ.1 (n + 1))
  exact map_smul _ c _

theorem creation_neg_of_finite (f : h) {Ψ : BoseFockSpace h}
    (hΨ : hasFiniteParticles Ψ) :
    creation h f (-Ψ) = - creation h f Ψ := by
  rw [← neg_one_smul ℂ Ψ, creation_smul_of_finite f (-1) hΨ, neg_one_smul]

theorem annihilation_neg_of_finite (f : h) {Ψ : BoseFockSpace h}
    (hΨ : hasFiniteParticles Ψ) :
    annihilation h f (-Ψ) = - annihilation h f Ψ := by
  rw [← neg_one_smul ℂ Ψ, annihilation_smul_of_finite f (-1) hΨ, neg_one_smul]

theorem creation_sub_of_finite (f : h) {Ψ₁ Ψ₂ : BoseFockSpace h}
    (h₁ : hasFiniteParticles Ψ₁) (h₂ : hasFiniteParticles Ψ₂) :
    creation h f (Ψ₁ - Ψ₂) = creation h f Ψ₁ - creation h f Ψ₂ := by
  rw [sub_eq_add_neg, creation_add_of_finite h f h₁ (hasFiniteParticles_neg h₂),
      creation_neg_of_finite f h₂, ← sub_eq_add_neg]

theorem annihilation_sub_of_finite (f : h) {Ψ₁ Ψ₂ : BoseFockSpace h}
    (h₁ : hasFiniteParticles Ψ₁) (h₂ : hasFiniteParticles Ψ₂) :
    annihilation h f (Ψ₁ - Ψ₂) = annihilation h f Ψ₁ - annihilation h f Ψ₂ := by
  rw [sub_eq_add_neg, annihilation_add_of_finite h f h₁ (hasFiniteParticles_neg h₂),
      annihilation_neg_of_finite f h₂, ← sub_eq_add_neg]

theorem creation_adjoint_of_finite (f : h) {Φ Ψ : BoseFockSpace h}
    (hΦ : hasFiniteParticles Φ) (hΨ : hasFiniteParticles Ψ) :
    @inner ℂ (BoseFockSpace h) _ (creation h f Φ) Ψ =
    @inner ℂ (BoseFockSpace h) _ Φ (annihilation h f Ψ) := by
  obtain ⟨NΦ, hNΦ⟩ := hΦ
  obtain ⟨NΨ, hNΨ⟩ := hΨ
  exact creation_adjoint h f Φ Ψ
    (creation_memℓp_of_finite h f Φ NΦ hNΦ)
    (annihilation_memℓp_of_finite h f Ψ NΨ hNΨ)

set_option backward.isDefEq.respectTransparency false in
theorem annihilation_adjoint_of_finite (f : h) {Φ Ψ : BoseFockSpace h}
    (hΦ : hasFiniteParticles Φ) (hΨ : hasFiniteParticles Ψ) :
    @inner ℂ (BoseFockSpace h) _ (annihilation h f Φ) Ψ =
    @inner ℂ (BoseFockSpace h) _ Φ (creation h f Ψ) := by
  rw [← inner_conj_symm (annihilation h f Φ) Ψ,
      ← creation_adjoint_of_finite f hΨ hΦ,
      inner_conj_symm]

theorem creation_comm (f g : h) {Ψ : BoseFockSpace h}
    (hΨ : hasFiniteParticles Ψ) :
    creation h f (creation h g Ψ) = creation h g (creation h f Ψ) := by
  obtain ⟨N, hN⟩ := hΨ
  obtain ⟨Ng, hNg⟩ := creation_preserve_finiteParticles g ⟨N, hN⟩
  obtain ⟨Nf, hNf⟩ := creation_preserve_finiteParticles f ⟨N, hN⟩
  rw [creation_eq_of_finite h f Ng hNg, creation_eq_of_finite h g Nf hNf]
  apply lp.ext; funext n
  match n with
  | 0 => rfl
  | 1 =>
    change creationH h f 0 ((creation h g Ψ).1 0) = creationH h g 0 ((creation h f Ψ).1 0)
    rw [creation_sector0, creation_sector0, map_zero, map_zero]
  | k + 2 =>
    change creationH h f (k + 1) ((creation h g Ψ).1 (k + 1)) =
      creationH h g (k + 1) ((creation h f Ψ).1 (k + 1))
    rw [creation_eq_of_finite h g N hN, creation_eq_of_finite h f N hN]
    exact creationH_comm f g k (Ψ.1 k)

theorem annihilation_comm (f g : h) {Ψ : BoseFockSpace h}
    (hΨ : hasFiniteParticles Ψ) :
    annihilation h f (annihilation h g Ψ) = annihilation h g (annihilation h f Ψ) := by
  obtain ⟨N, hN⟩ := hΨ
  obtain ⟨Ng, hNg⟩ := annihilation_preserve_finiteParticles g ⟨N, hN⟩
  obtain ⟨Nf, hNf⟩ := annihilation_preserve_finiteParticles f ⟨N, hN⟩
  rw [annihilation_eq_of_finite h f Ng hNg, annihilation_eq_of_finite h g Nf hNf]
  apply lp.ext; funext n
  change annihilationH h f n ((annihilation h g Ψ).1 (n + 1)) =
    annihilationH h g n ((annihilation h f Ψ).1 (n + 1))
  rw [annihilation_eq_of_finite h g N hN, annihilation_eq_of_finite h f N hN]
  exact annihilationH_comm f g n (Ψ.1 (n + 2))

noncomputable def segalField (f : h) (Ψ : BoseFockSpace h) : BoseFockSpace h :=
  annihilation h f Ψ + creation h f Ψ

theorem segalField_preserve_finiteParticles (f : h) {Ψ : BoseFockSpace h}
    (hΨ : hasFiniteParticles Ψ) : hasFiniteParticles (segalField f Ψ) :=
  hasFiniteParticles_add
    (annihilation_preserve_finiteParticles f hΨ)
    (creation_preserve_finiteParticles f hΨ)

theorem segalField_zero (Ψ : BoseFockSpace h) : segalField (0 : h) Ψ = 0 := by
  unfold segalField
  rw [annihilation_zero_left, creation_zero_left, add_zero]

theorem segalField_neg (f : h) {Ψ : BoseFockSpace h}
    (hΨ : hasFiniteParticles Ψ) : segalField (-f) Ψ = - segalField f Ψ := by
  unfold segalField
  rw [annihilation_neg_left f hΨ, creation_neg_left f hΨ, neg_add]

theorem segalField_add_left (f g : h) {Ψ : BoseFockSpace h}
    (hΨ : hasFiniteParticles Ψ) :
    segalField (f + g) Ψ = segalField f Ψ + segalField g Ψ := by
  unfold segalField
  rw [annihilation_add_left f g hΨ, creation_add_left f g hΨ]
  abel

theorem segalField_smul_real (r : ℝ) (f : h) {Ψ : BoseFockSpace h}
    (hΨ : hasFiniteParticles Ψ) :
    segalField ((r : ℂ) • f) Ψ = (r : ℂ) • segalField f Ψ := by
  unfold segalField
  rw [annihilation_smul_left (r : ℂ) f hΨ, creation_smul_left (r : ℂ) f hΨ,
      Complex.conj_ofReal, smul_add]

theorem segalField_map_zero (f : h) : segalField f (0 : BoseFockSpace h) = 0 := by
  unfold segalField
  rw [annihilation_zero, creation_zero, add_zero]

theorem segalField_map_add (f : h) {Ψ₁ Ψ₂ : BoseFockSpace h}
    (h₁ : hasFiniteParticles Ψ₁) (h₂ : hasFiniteParticles Ψ₂) :
    segalField f (Ψ₁ + Ψ₂) = segalField f Ψ₁ + segalField f Ψ₂ := by
  unfold segalField
  rw [annihilation_add_of_finite h f h₁ h₂, creation_add_of_finite h f h₁ h₂]
  abel

theorem segalField_map_smul (f : h) (c : ℂ) {Ψ : BoseFockSpace h}
    (hΨ : hasFiniteParticles Ψ) :
    segalField f (c • Ψ) = c • segalField f Ψ := by
  unfold segalField
  rw [annihilation_smul_of_finite f c hΨ, creation_smul_of_finite f c hΨ, smul_add]

theorem segalField_map_neg (f : h) {Ψ : BoseFockSpace h}
    (hΨ : hasFiniteParticles Ψ) :
    segalField f (-Ψ) = - segalField f Ψ := by
  rw [← neg_one_smul ℂ Ψ, segalField_map_smul f (-1) hΨ, neg_one_smul]

theorem segalField_map_sub (f : h) {Ψ₁ Ψ₂ : BoseFockSpace h}
    (h₁ : hasFiniteParticles Ψ₁) (h₂ : hasFiniteParticles Ψ₂) :
    segalField f (Ψ₁ - Ψ₂) = segalField f Ψ₁ - segalField f Ψ₂ := by
  rw [sub_eq_add_neg, segalField_map_add f h₁ (hasFiniteParticles_neg h₂),
      segalField_map_neg f h₂, ← sub_eq_add_neg]

set_option backward.isDefEq.respectTransparency false in
theorem segalField_symmetric (f : h) {Ψ₁ Ψ₂ : BoseFockSpace h}
    (h₁ : hasFiniteParticles Ψ₁) (h₂ : hasFiniteParticles Ψ₂) :
    @inner ℂ (BoseFockSpace h) _ (segalField f Ψ₁) Ψ₂ =
    @inner ℂ (BoseFockSpace h) _ Ψ₁ (segalField f Ψ₂) := by
  unfold segalField
  rw [inner_add_left, inner_add_right,
      annihilation_adjoint_of_finite f h₁ h₂,
      creation_adjoint_of_finite f h₁ h₂,
      add_comm]

theorem segalField_vacuum (f : h) :
    segalField f (vacuum h) = creation h f (vacuum h) := by
  unfold segalField
  rw [annihilation_vacuum, zero_add]

set_option backward.isDefEq.respectTransparency false in
theorem vacuum_inner_self :
    @inner ℂ (BoseFockSpace h) _ (vacuum h) (vacuum h) = 1 := by
  rw [inner_self_eq_norm_sq_to_K, vacuum_norm]
  simp

set_option backward.isDefEq.respectTransparency false in
theorem vacuum_inner_creation (f : h) {Ψ : BoseFockSpace h}
    (hΨ : hasFiniteParticles Ψ) :
    @inner ℂ (BoseFockSpace h) _ (vacuum h) (creation h f Ψ) = 0 := by
  rw [← annihilation_adjoint_of_finite f vacuum_hasFiniteParticles hΨ,
      annihilation_vacuum, inner_zero_left]

theorem segalField_vacuum_vev_zero (f : h) :
    @inner ℂ (BoseFockSpace h) _ (vacuum h) (segalField f (vacuum h)) = 0 := by
  rw [segalField_vacuum]
  exact vacuum_inner_creation f vacuum_hasFiniteParticles

theorem annihilation_creation_vacuum (f g : h) :
    annihilation h f (creation h g (vacuum h)) =
    (@inner ℂ h _ f g) • (vacuum h) := by
  have hccr := ccr_vacuum h f g
  rw [vacuum_annihilation, creation_zero, sub_zero] at hccr
  exact hccr

set_option backward.isDefEq.respectTransparency false in
theorem segalField_twoPoint_vacuum (f g : h) :
    @inner ℂ (BoseFockSpace h) _ (vacuum h) (segalField f (segalField g (vacuum h))) =
    @inner ℂ h _ f g := by
  rw [segalField_vacuum g]
  unfold segalField
  rw [inner_add_right,
      annihilation_creation_vacuum f g,
      vacuum_inner_creation f (creation_preserve_finiteParticles g vacuum_hasFiniteParticles),
      add_zero, inner_smul_right, vacuum_inner_self, mul_one]

theorem segalField_vacuum_inner_eq (f g : h) :
    @inner ℂ (BoseFockSpace h) _ (segalField f (vacuum h)) (segalField g (vacuum h)) =
    @inner ℂ h _ f g := by
  rw [segalField_symmetric f vacuum_hasFiniteParticles
        (segalField_preserve_finiteParticles g vacuum_hasFiniteParticles)]
  exact segalField_twoPoint_vacuum f g

set_option backward.isDefEq.respectTransparency false in
theorem segalField_vacuum_norm_sq (f : h) :
    ‖segalField f (vacuum h)‖ ^ 2 = ‖f‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      segalField_vacuum_inner_eq f f]

theorem segalField_vacuum_norm (f : h) :
    ‖segalField f (vacuum h)‖ = ‖f‖ := by
  have hsq := segalField_vacuum_norm_sq f
  nlinarith [norm_nonneg (segalField f (vacuum h)), norm_nonneg f]

theorem segalField_commutator (f g : h) {Ψ : BoseFockSpace h}
    (hΨ : hasFiniteParticles Ψ) :
    segalField f (segalField g Ψ) - segalField g (segalField f Ψ) =
    (@inner ℂ h _ f g - @inner ℂ h _ g f) • Ψ := by
  have ha_g := annihilation_preserve_finiteParticles g hΨ
  have hc_g := creation_preserve_finiteParticles g hΨ
  have ha_f := annihilation_preserve_finiteParticles f hΨ
  have hc_f := creation_preserve_finiteParticles f hΨ
  have h1 : segalField f (segalField g Ψ) =
      (annihilation h f (annihilation h g Ψ) + annihilation h f (creation h g Ψ)) +
      (creation h f (annihilation h g Ψ) + creation h f (creation h g Ψ)) := by
    change annihilation h f (annihilation h g Ψ + creation h g Ψ) +
        creation h f (annihilation h g Ψ + creation h g Ψ) = _
    rw [annihilation_add_of_finite h f ha_g hc_g, creation_add_of_finite h f ha_g hc_g]
  have h2 : segalField g (segalField f Ψ) =
      (annihilation h g (annihilation h f Ψ) + annihilation h g (creation h f Ψ)) +
      (creation h g (annihilation h f Ψ) + creation h g (creation h f Ψ)) := by
    change annihilation h g (annihilation h f Ψ + creation h f Ψ) +
        creation h g (annihilation h f Ψ + creation h f Ψ) = _
    rw [annihilation_add_of_finite h g ha_f hc_f, creation_add_of_finite h g ha_f hc_f]
  have hcomm_a := annihilation_comm f g hΨ
  have hcomm_c := creation_comm f g hΨ
  have hccr_fg := ccr h f g Ψ hΨ
  have hccr_gf := ccr h g f Ψ hΨ
  have hrearrange :
      segalField f (segalField g Ψ) - segalField g (segalField f Ψ) =
      (annihilation h f (creation h g Ψ) - creation h g (annihilation h f Ψ)) -
      (annihilation h g (creation h f Ψ) - creation h f (annihilation h g Ψ)) := by
    rw [h1, h2, hcomm_a, hcomm_c]
    abel
  rw [hrearrange, hccr_fg, hccr_gf, ← sub_smul]

theorem segalField_comm_of_inner_eq (f g : h)
    (hfg : @inner ℂ h _ f g = @inner ℂ h _ g f)
    {Ψ : BoseFockSpace h} (hΨ : hasFiniteParticles Ψ) :
    segalField f (segalField g Ψ) = segalField g (segalField f Ψ) := by
  have hcomm := segalField_commutator f g hΨ
  rw [hfg, sub_self, zero_smul] at hcomm
  exact sub_eq_zero.mp hcomm

theorem segalField_noncomm_of_inner_ne (f g : h)
    (hfg : @inner ℂ h _ f g ≠ @inner ℂ h _ g f) :
    segalField f (segalField g (vacuum h)) ≠
    segalField g (segalField f (vacuum h)) := by
  intro heq
  have hcomm := segalField_commutator f g vacuum_hasFiniteParticles
  rw [heq, sub_self] at hcomm
  have hvne : vacuum h ≠ 0 := by
    intro hv
    have hn := vacuum_norm h
    rw [hv, norm_zero] at hn
    exact zero_ne_one hn
  exact sub_ne_zero.mpr hfg ((smul_eq_zero.mp hcomm.symm).resolve_right hvne)

theorem segalField_noncomm_I_smul (f : h) (hf : f ≠ 0) :
    segalField f (segalField (Complex.I • f) (vacuum h)) ≠
    segalField (Complex.I • f) (segalField f (vacuum h)) := by
  apply segalField_noncomm_of_inner_ne f (Complex.I • f)
  rw [inner_smul_right, inner_smul_left, Complex.conj_I]
  intro heq
  have h2 : (2 * Complex.I) * @inner ℂ h _ f f = 0 := by
    linear_combination heq
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hff : @inner ℂ h _ f f ≠ 0 := inner_self_ne_zero.mpr hf
  exact mul_ne_zero h2I hff h2

noncomputable def conjugateMomentum (f : h) (Ψ : BoseFockSpace h) : BoseFockSpace h :=
  (-Complex.I) • (annihilation h f Ψ - creation h f Ψ)

theorem conjugateMomentum_eq_segalField_I_smul (f : h) {Ψ : BoseFockSpace h}
    (hΨ : hasFiniteParticles Ψ) :
    conjugateMomentum f Ψ = segalField (Complex.I • f) Ψ := by
  unfold conjugateMomentum segalField
  rw [annihilation_smul_left Complex.I f hΨ, creation_smul_left Complex.I f hΨ,
      Complex.conj_I, smul_sub, neg_smul, neg_smul, sub_eq_add_neg, neg_neg]

theorem conjugateMomentum_preserve_finiteParticles (f : h) {Ψ : BoseFockSpace h}
    (hΨ : hasFiniteParticles Ψ) : hasFiniteParticles (conjugateMomentum f Ψ) :=
  hasFiniteParticles_smul (-Complex.I)
    (hasFiniteParticles_sub
      (annihilation_preserve_finiteParticles f hΨ)
      (creation_preserve_finiteParticles f hΨ))

theorem conjugateMomentum_symmetric (f : h) {Ψ₁ Ψ₂ : BoseFockSpace h}
    (h₁ : hasFiniteParticles Ψ₁) (h₂ : hasFiniteParticles Ψ₂) :
    @inner ℂ (BoseFockSpace h) _ (conjugateMomentum f Ψ₁) Ψ₂ =
    @inner ℂ (BoseFockSpace h) _ Ψ₁ (conjugateMomentum f Ψ₂) := by
  rw [conjugateMomentum_eq_segalField_I_smul f h₁,
      conjugateMomentum_eq_segalField_I_smul f h₂]
  exact segalField_symmetric (Complex.I • f) h₁ h₂

theorem segalField_conjugateMomentum_commutator (f g : h) {Ψ : BoseFockSpace h}
    (hΨ : hasFiniteParticles Ψ) :
    segalField f (conjugateMomentum g Ψ) - conjugateMomentum g (segalField f Ψ) =
    (Complex.I * (@inner ℂ h _ f g + @inner ℂ h _ g f)) • Ψ := by
  rw [conjugateMomentum_eq_segalField_I_smul g hΨ,
      conjugateMomentum_eq_segalField_I_smul g (segalField_preserve_finiteParticles f hΨ),
      segalField_commutator f (Complex.I • g) hΨ,
      inner_smul_right, inner_smul_left, Complex.conj_I]
  congr 1
  ring

example : @inner ℂ (BoseFockSpace ℂ) _ (vacuum ℂ) (segalField (1 : ℂ) (vacuum ℂ)) = 0 :=
  segalField_vacuum_vev_zero (1 : ℂ)

example : ‖segalField (1 : ℂ) (vacuum ℂ)‖ = 1 := by
  rw [segalField_vacuum_norm (1 : ℂ), norm_one]

example : segalField (1 : ℂ) (segalField (Complex.I • (1 : ℂ)) (vacuum ℂ)) ≠
    segalField (Complex.I • (1 : ℂ)) (segalField (1 : ℂ) (vacuum ℂ)) :=
  segalField_noncomm_I_smul (1 : ℂ) one_ne_zero

end SegalFieldAlgebra

noncomputable def pureTensor (n : ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => h) (BosonNParticleSpace h n) :=
  (UniformSpace.Completion.toComplL :
      BosonNParticleSpaceAlg h n →L[ℂ] BosonNParticleSpace h n).compContinuousMultilinearMap
    { toMultilinearMap := tprodAlg h n, cont := continuous_tprodAlg h n }

@[simp] theorem pureTensor_apply (n : ℕ) (v : Fin n → h) :
    pureTensor h n v = (UniformSpace.Completion.toComplL :
      BosonNParticleSpaceAlg h n →L[ℂ] BosonNParticleSpace h n)
        (SymmetricPower.tprod ℂ v) := rfl

theorem creationH_pureTensor (f : h) (n : ℕ) (v : Fin n → h) :
    creationH h f n (pureTensor h n v) = pureTensor h (n + 1) (Fin.cons f v) := by
  have hc := (creationComponentL h f n).completion_apply_coe
    (SymmetricPower.tprod ℂ v : BosonNParticleSpaceAlg h n)
  change creationH h f n (pureTensor h n v) =
    (UniformSpace.Completion.toComplL : BosonNParticleSpaceAlg h (n + 1) →L[ℂ]
      BosonNParticleSpace h (n + 1))
        (creationFun h f n (SymmetricPower.tprod ℂ v)) at hc
  rw [creationFun_tprod] at hc
  exact hc

theorem annihilationH_pureTensor (f : h) (n : ℕ) (v : Fin (n + 1) → h) :
    annihilationH h f n (pureTensor h (n + 1) v) =
      ∑ j : Fin (n + 1), inner ℂ f (v j) •
        pureTensor h n (fun i => v (j.succAbove i)) := by
  have hc := (annihilationComponentL h f n).completion_apply_coe
    (SymmetricPower.tprod ℂ v : BosonNParticleSpaceAlg h (n + 1))
  change annihilationH h f n (pureTensor h (n + 1) v) =
    (UniformSpace.Completion.toComplL : BosonNParticleSpaceAlg h n →L[ℂ]
      BosonNParticleSpace h n)
        (annihilationFun h f n (SymmetricPower.tprod ℂ v)) at hc
  rw [annihilationFun_tprod] at hc
  refine hc.trans ?_
  let L : BosonNParticleSpaceAlg h n →L[ℂ] BosonNParticleSpace h n :=
    UniformSpace.Completion.toComplL
  change L (∑ j : Fin (n + 1), inner ℂ f (v j) •
    (SymmetricPower.tprod ℂ (fun i => v (j.succAbove i)) : BosonNParticleSpaceAlg h n)) = _
  exact (map_sum L _ _).trans (Finset.sum_congr rfl (fun j _ => L.map_smul _ _))

assert_pure_kernel pureTensor
assert_pure_kernel creationH_pureTensor
assert_pure_kernel annihilationH_pureTensor

end BoseFockSpace

noncomputable def FermiFockSpace (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [CompleteSpace h] : Type u :=
  (lp (fun n : ℕ => FermionNParticleSpace h n) 2)

namespace FermiFockSpace

variable (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]

noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (FermiFockSpace h) := by
  delta FermiFockSpace; infer_instance

noncomputable instance instInnerProductSpace :
    InnerProductSpace ℂ (FermiFockSpace h) := by
  delta FermiFockSpace; exact lp.instInnerProductSpace

noncomputable instance instCompleteSpace :
    CompleteSpace (FermiFockSpace h) := by
  delta FermiFockSpace; exact lp.completeSpace

private lemma ι_mul_mem_exteriorPower (f : h) (n : ℕ) (x : ⋀[ℂ]^n h) :
    (ExteriorAlgebra.ι ℂ (M := h)) f * (x : ExteriorAlgebra ℂ h) ∈
    (⋀[ℂ]^(n + 1) h : Submodule ℂ (ExteriorAlgebra ℂ h)) := by
  have hι : (ExteriorAlgebra.ι ℂ (M := h)) f ∈
      (⋀[ℂ]^1 h : Submodule ℂ (ExteriorAlgebra ℂ h)) :=
    (set_option backward.isDefEq.respectTransparency false in
      by simpa only [pow_one] using LinearMap.mem_range_self (ExteriorAlgebra.ι ℂ (M := h)) f)
  have hmul := SetLike.GradedMul.mul_mem (A := fun i : ℕ => ⋀[ℂ]^i h) (i := 1) (j := n) hι x.prop
  rwa [show 1 + n = n + 1 from by omega] at hmul

noncomputable def fermionicCreationComponent (f : h) (n : ℕ) :
    FermionNParticleSpaceAlg h n →ₗ[ℂ] FermionNParticleSpaceAlg h (n + 1) where
  toFun x :=
    let x' : ↥(⋀[ℂ]^n h) := x
    ⟨(ExteriorAlgebra.ι ℂ (M := h)) f * (x'.val : ExteriorAlgebra ℂ h),
     ι_mul_mem_exteriorPower h f n x'⟩
  map_add' x y := by
    refine Subtype.ext ?_
    exact mul_add ((ExteriorAlgebra.ι ℂ (M := h)) f) x.val y.val
  map_smul' r x := by
    refine Subtype.ext ?_
    simp only [RingHom.id_apply]
    exact Algebra.mul_smul_comm r ((ExteriorAlgebra.ι ℂ (M := h)) f) x.val

set_option backward.isDefEq.respectTransparency false in
private lemma contractLeft_mem_exteriorPower (d : Module.Dual ℂ h) (n : ℕ)
    (x : FermionNParticleSpaceAlg h (n + 1)) :
    CliffordAlgebra.contractLeft d ((x : ↥(⋀[ℂ]^(n + 1) h)).val : ExteriorAlgebra ℂ h) ∈
    (⋀[ℂ]^n h : Submodule ℂ (ExteriorAlgebra ℂ h)) := by
  set ιR := LinearMap.range (ExteriorAlgebra.ι ℂ : h →ₗ[ℂ] ExteriorAlgebra ℂ h)
  suffices aux : ∀ (k : ℕ) (y : ExteriorAlgebra ℂ h),
      y ∈ (⋀[ℂ]^(k + 1) h : Submodule ℂ (ExteriorAlgebra ℂ h)) →
      CliffordAlgebra.contractLeft d y ∈
        (⋀[ℂ]^k h : Submodule ℂ (ExteriorAlgebra ℂ h)) by
    exact aux n x.val x.prop
  intro k
  induction k with
  | zero =>
    intro y hy
    have : (⋀[ℂ]^(0 + 1) h : Submodule ℂ _) = ιR := by
      show ιR ^ (0 + 1) = ιR; simp [pow_one]
    rw [this] at hy
    obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hy
    rw [show (ExteriorAlgebra.ι ℂ) c = (ExteriorAlgebra.ι ℂ) c * 1 from (mul_one _).symm]
    rw [CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_one, mul_zero, sub_zero]
    show d c • (1 : ExteriorAlgebra ℂ h) ∈ (ιR ^ 0 : Submodule ℂ _)
    rw [pow_zero, Submodule.one_eq_span]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  | succ k ih =>
    intro y hy
    have hpow : (⋀[ℂ]^(k + 1 + 1) h : Submodule ℂ _) =
        ιR * (⋀[ℂ]^(k + 1) h : Submodule ℂ _) := by
      show ιR ^ (k + 2) = ιR * ιR ^ (k + 1); rw [pow_succ']
    rw [hpow] at hy
    refine Submodule.mul_induction_on hy ?_ ?_
    ·
      intro a ha b hb
      obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp ha
      rw [CliffordAlgebra.contractLeft_ι_mul]
      have hgoal : (⋀[ℂ]^(k + 1) h : Submodule ℂ _) =
          ιR * (⋀[ℂ]^k h : Submodule ℂ _) := by
        show ιR ^ (k + 1) = ιR * ιR ^ k; rw [pow_succ']
      rw [hgoal]
      apply sub_mem
      ·
        rw [← hgoal]
        exact Submodule.smul_mem _ _ hb
      ·
        exact Submodule.mul_mem_mul (LinearMap.mem_range.mpr ⟨c, rfl⟩) (ih b hb)
    · intro x₁ x₂ h₁ h₂
      rw [map_add]
      exact add_mem h₁ h₂

noncomputable def fermionicAnnihilationComponent (f : h) (n : ℕ) :
    FermionNParticleSpaceAlg h (n + 1) →ₗ[ℂ] FermionNParticleSpaceAlg h n where
  toFun x :=
    let x' : ↥(⋀[ℂ]^(n + 1) h) := x
    ⟨CliffordAlgebra.contractLeft ((innerSL ℂ f).toLinearMap) (x'.val : ExteriorAlgebra ℂ h),
     contractLeft_mem_exteriorPower h ((innerSL ℂ f).toLinearMap) n x⟩
  map_add' x y := by
    apply Subtype.ext
    exact map_add _ _ _
  map_smul' r x := by
    apply Subtype.ext
    show CliffordAlgebra.contractLeft _ (r • (x : ↥(⋀[ℂ]^(n + 1) h)).val) =
         r • CliffordAlgebra.contractLeft _ (x : ↥(⋀[ℂ]^(n + 1) h)).val
    exact map_smul _ _ _

private lemma fermionicCreationComponent_ιMulti
    (f : h) {n : ℕ} (g : Fin n → h) :
    fermionicCreationComponent h f n (exteriorPower.ιMulti ℂ n g) =
      exteriorPower.ιMulti ℂ (n + 1) (Fin.cons f g) := by
  refine Subtype.ext ?_
  show (ExteriorAlgebra.ι ℂ (M := h)) f *
      ((exteriorPower.ιMulti ℂ n g : ↥(⋀[ℂ]^n h)).val : ExteriorAlgebra ℂ h) =
      ((exteriorPower.ιMulti ℂ (n + 1) (Fin.cons f g) : ↥(⋀[ℂ]^(n + 1) h)).val :
        ExteriorAlgebra ℂ h)
  rw [exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe]
  rw [ExteriorAlgebra.ιMulti_succ_apply]
  simp only [Fin.cons_zero, show Matrix.vecTail (Fin.cons f g) = g from by
    funext i; simp [Matrix.vecTail, Fin.cons_succ]]

private lemma fermionicCreationComponent_ιMulti_norm_sq_le
    {n : ℕ} (f : h) (g : Fin n → h) :
    ‖fermionicCreationComponent h f n (exteriorPower.ιMulti ℂ n g)‖ ^ 2
      ≤ ((n + 1).factorial : ℝ) * ‖f‖ ^ 2 * (∏ i, ‖g i‖ ^ 2) := by
  rw [@norm_sq_eq_re_inner ℂ _ _ _
      (FermionNParticleSpaceAlg.instInnerProductSpace h (n + 1))
      (fermionicCreationComponent h f n (exteriorPower.ιMulti ℂ n g))]
  rw [fermionicCreationComponent_ιMulti h f g]
  have hbridge : @inner ℂ _
        (FermionNParticleSpaceAlg.instInnerProductSpace h (n + 1)).toInner
        (exteriorPower.ιMulti ℂ (n + 1) (Fin.cons f g))
        (exteriorPower.ιMulti ℂ (n + 1) (Fin.cons f g))
      = fermionGramDet h (Fin.cons f g) (Fin.cons f g) := by
    change fermionExteriorInner h _ _ = _
    exact fermionExteriorInner_ιMulti h (Fin.cons f g) (Fin.cons f g)
  rw [hbridge]
  refine le_trans (RCLike.re_le_norm _) ?_
  refine le_trans (fermionGramDet_abs_le h (Fin.cons f g) (Fin.cons f g)) ?_
  have hprod : (∏ i, ‖(Fin.cons f g : Fin (n + 1) → h) i‖) = ‖f‖ * ∏ i, ‖g i‖ := by
    rw [show (fun i : Fin (n + 1) => ‖(Fin.cons f g : Fin (n + 1) → h) i‖)
        = Fin.cons (‖f‖) (fun i => ‖g i‖) by
          funext i; refine Fin.cases ?_ ?_ i <;> simp]
    exact Fin.prod_cons ‖f‖ _
  rw [hprod]
  have hsq_g : (∏ i, ‖g i‖) ^ 2 = ∏ i, ‖g i‖ ^ 2 := by
    rw [← Finset.prod_pow]
  have heq : ((n + 1).factorial : ℝ) * (‖f‖ * ∏ i, ‖g i‖) * (‖f‖ * ∏ i, ‖g i‖)
      = ((n + 1).factorial : ℝ) * ‖f‖ ^ 2 * ∏ i, ‖g i‖ ^ 2 := by
    rw [← hsq_g]; ring
  exact heq.le

private lemma fermionicCreationComponent_ιMulti_elim0_norm_sq_le (f : h) :
    ‖fermionicCreationComponent h f 0 (exteriorPower.ιMulti ℂ 0 (Fin.elim0))‖ ^ 2
      ≤ ‖f‖ ^ 2 := by
  have h_le := fermionicCreationComponent_ιMulti_norm_sq_le h (n := 0) f Fin.elim0
  simpa using h_le

private lemma contractLeft_ιMulti_eq_alt_sum
    (d : Module.Dual ℂ h) :
    ∀ {n : ℕ} (j : Fin (n + 1) → h),
    CliffordAlgebra.contractLeft d (ExteriorAlgebra.ιMulti ℂ (n + 1) j) =
      ∑ i : Fin (n + 1), (-1 : ℂ) ^ (i : ℕ) • d (j i) •
        ExteriorAlgebra.ιMulti ℂ n (j ∘ Fin.succAbove i) := by
  intro n
  induction n with
  | zero =>
    intro j
    rw [show ExteriorAlgebra.ιMulti ℂ 1 j = ExteriorAlgebra.ι ℂ (j 0) from by
      rw [ExteriorAlgebra.ιMulti_succ_apply]
      simp [ExteriorAlgebra.ιMulti_zero_apply]]
    rw [CliffordAlgebra.contractLeft_ι]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, Finset.sum_empty, Finset.univ_eq_empty, add_zero,
               Fin.sum_univ_zero]
    rw [ExteriorAlgebra.ιMulti_zero_apply]
    rw [Algebra.algebraMap_eq_smul_one]
  | succ k ih =>
    intro j
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    rw [CliffordAlgebra.contractLeft_ι_mul]
    rw [ih (Matrix.vecTail j)]
    have hsuccAbove0 : (j : Fin (k + 2) → h) ∘ (Fin.succAbove (0 : Fin (k + 2)))
        = Matrix.vecTail j := by
      funext i
      simp [Matrix.vecTail, Fin.succAbove_zero]
    conv_rhs => rw [Fin.sum_univ_succ]
    rw [show ((-1 : ℂ) ^ ((0 : Fin (k + 2)) : ℕ)) • (d (j 0)) •
        ExteriorAlgebra.ιMulti ℂ (k + 1) (j ∘ Fin.succAbove (0 : Fin (k + 2))) =
        d (j 0) • ExteriorAlgebra.ιMulti ℂ (k + 1) (Matrix.vecTail j) from by
      rw [hsuccAbove0]; simp]
    rw [sub_eq_add_neg]
    rw [add_right_inj]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hvt : (Matrix.vecTail j) i = j (Fin.succ i) := by simp [Matrix.vecTail]
    rw [hvt]
    have hcons :
        (ExteriorAlgebra.ι ℂ : h →ₗ[ℂ] ExteriorAlgebra ℂ h) (j 0) *
          ExteriorAlgebra.ιMulti ℂ k ((Matrix.vecTail j) ∘ Fin.succAbove i) =
        ExteriorAlgebra.ιMulti ℂ (k + 1)
          (Fin.cons (j 0) ((Matrix.vecTail j) ∘ Fin.succAbove i)) := by
      rw [ExteriorAlgebra.ιMulti_succ_apply]
      have : Matrix.vecTail (Fin.cons (j 0) ((Matrix.vecTail j) ∘ Fin.succAbove i)) =
          (Matrix.vecTail j) ∘ Fin.succAbove i := by
        funext m
        simp [Matrix.vecTail, Fin.cons_succ]
      rw [this, Fin.cons_zero]
    have hcomp : Fin.cons (j 0) ((Matrix.vecTail j) ∘ Fin.succAbove i) =
        j ∘ Fin.succAbove (Fin.succ i) := by
      funext m
      refine Fin.cases ?_ ?_ m
      · simp [Fin.cons_zero, Fin.succ_succAbove_zero]
      · intro k0
        simp [Fin.cons_succ, Matrix.vecTail, Fin.succ_succAbove_succ]
    have h_mul_smul : ∀ (a b : ℂ) (x : ExteriorAlgebra ℂ h),
        (ExteriorAlgebra.ι ℂ : h →ₗ[ℂ] ExteriorAlgebra ℂ h) (j 0) * (a • b • x) =
        a • b • ((ExteriorAlgebra.ι ℂ : h →ₗ[ℂ] ExteriorAlgebra ℂ h) (j 0) * x) := by
      intro a b x
      rw [Algebra.mul_smul_comm, Algebra.mul_smul_comm]
    rw [h_mul_smul, hcons, hcomp]
    rw [Fin.val_succ, pow_succ]
    rw [show ((-1 : ℂ) ^ ((i : ℕ)) * (-1)) = - ((-1 : ℂ) ^ (i : ℕ)) from by ring]
    rw [neg_smul]

private lemma fermionicAnnihilationComponent_ιMulti
    (f : h) {n : ℕ} (j : Fin (n + 1) → h) :
    fermionicAnnihilationComponent h f n (exteriorPower.ιMulti ℂ (n + 1) j) =
      ∑ i : Fin (n + 1), (-1 : ℂ) ^ (i : ℕ) • (@inner ℂ h _ f (j i)) •
        exteriorPower.ιMulti ℂ n (j ∘ Fin.succAbove i) := by
  refine Subtype.ext ?_
  show CliffordAlgebra.contractLeft ((innerSL ℂ f).toLinearMap)
      ((exteriorPower.ιMulti ℂ (n + 1) j : ↥(⋀[ℂ]^(n + 1) h)).val :
        ExteriorAlgebra ℂ h) =
      ((∑ i : Fin (n + 1), (-1 : ℂ) ^ (i : ℕ) • (@inner ℂ h _ f (j i)) •
        exteriorPower.ιMulti ℂ n (j ∘ Fin.succAbove i) :
          ↥(⋀[ℂ]^n h)).val : ExteriorAlgebra ℂ h)
  rw [exteriorPower.ιMulti_apply_coe]
  rw [@contractLeft_ιMulti_eq_alt_sum h _ _ _ ((innerSL ℂ f).toLinearMap) n j]
  simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply]
  rw [Submodule.coe_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [SetLike.val_smul, SetLike.val_smul]
  rw [exteriorPower.ιMulti_apply_coe]

private lemma fermionGramDet_cons_laplace
    {n : ℕ} (g : h) (k : Fin n → h) (j : Fin (n + 1) → h) :
    fermionGramDet h (Fin.cons g k) j =
      ∑ i : Fin (n + 1), (-1 : ℂ) ^ (i : ℕ) * (@inner ℂ h _ g (j i)) *
        fermionGramDet h k (j ∘ Fin.succAbove i) := by
  simp only [fermionGramDet]
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rfl

private lemma fermionicCreationComponent_adjoint_ιMulti
    {n : ℕ} (f : h) (k : Fin n → h) (j : Fin (n + 1) → h) :
    @inner ℂ _ (FermionNParticleSpaceAlg.instInnerProductSpace h (n + 1)).toInner
      (fermionicCreationComponent h f n (exteriorPower.ιMulti ℂ n k))
      (exteriorPower.ιMulti ℂ (n + 1) j) =
    @inner ℂ _ (FermionNParticleSpaceAlg.instInnerProductSpace h n).toInner
      (exteriorPower.ιMulti ℂ n k)
      (fermionicAnnihilationComponent h f n (exteriorPower.ιMulti ℂ (n + 1) j)) := by
  rw [fermionicCreationComponent_ιMulti h f k]
  show fermionExteriorInner h (exteriorPower.ιMulti ℂ (n + 1) (Fin.cons f k))
      (exteriorPower.ιMulti ℂ (n + 1) j) = _
  rw [fermionExteriorInner_ιMulti]
  rw [fermionicAnnihilationComponent_ιMulti h f j]
  show _ = fermionExteriorInner h (exteriorPower.ιMulti ℂ n k)
      (∑ i : Fin (n + 1), (-1 : ℂ) ^ (i : ℕ) • (@inner ℂ h _ f (j i)) •
        exteriorPower.ιMulti ℂ n (j ∘ Fin.succAbove i))
  rw [fermionExteriorInner_sum_right]
  simp_rw [fermionExteriorInner_smul_right]
  simp_rw [fermionExteriorInner_ιMulti]
  rw [fermionGramDet_cons_laplace]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

private lemma fermionicCreationComponent_adjoint_ιMulti_general_right
    {n : ℕ} (f : h) (k : Fin n → h)
    (φ : FermionNParticleSpaceAlg h (n + 1)) :
    @inner ℂ _ (FermionNParticleSpaceAlg.instInnerProductSpace h (n + 1)).toInner
      (fermionicCreationComponent h f n (exteriorPower.ιMulti ℂ n k))
      φ =
    @inner ℂ _ (FermionNParticleSpaceAlg.instInnerProductSpace h n).toInner
      (exteriorPower.ιMulti ℂ n k)
      (fermionicAnnihilationComponent h f n φ) := by
  let lhs_map : (⋀[ℂ]^(n + 1) h) →ₗ[ℂ] ℂ := {
    toFun := fun ϕ => @inner ℂ _ (FermionNParticleSpaceAlg.instInnerProductSpace h (n + 1)).toInner
      (fermionicCreationComponent h f n (exteriorPower.ιMulti ℂ n k))
      ϕ
    map_add' := by
      intros
      exact @inner_add_right ℂ _ _ _ (FermionNParticleSpaceAlg.instInnerProductSpace h (n + 1)) _ _ _
    map_smul' := by
      intros
      exact @inner_smul_right ℂ _ _ _ (FermionNParticleSpaceAlg.instInnerProductSpace h (n + 1)) _ _ _
  }
  let rhs_map : (⋀[ℂ]^(n + 1) h) →ₗ[ℂ] ℂ := {
    toFun := fun ϕ => @inner ℂ _ (FermionNParticleSpaceAlg.instInnerProductSpace h n).toInner
      (exteriorPower.ιMulti ℂ n k)
      (fermionicAnnihilationComponent h f n ϕ)
    map_add' := by
      intros x y
      have h1 : fermionicAnnihilationComponent h f n (x + y) =
          fermionicAnnihilationComponent h f n x + fermionicAnnihilationComponent h f n y :=
        map_add (fermionicAnnihilationComponent h f n) x y
      rw [h1]
      exact @inner_add_right ℂ _ _ _ (FermionNParticleSpaceAlg.instInnerProductSpace h n) _ _ _
    map_smul' := by
      intros c x
      have h1 : fermionicAnnihilationComponent h f n (c • x) =
          c • fermionicAnnihilationComponent h f n x :=
        map_smul (fermionicAnnihilationComponent h f n) c x
      rw [h1]
      exact @inner_smul_right ℂ _ _ _ (FermionNParticleSpaceAlg.instInnerProductSpace h n) _ _ _
  }
  show lhs_map φ = rhs_map φ
  have h_eq : lhs_map = rhs_map := by
    apply exteriorPower.linearMap_ext
    ext j
    show @inner ℂ _ (FermionNParticleSpaceAlg.instInnerProductSpace h (n + 1)).toInner
        (fermionicCreationComponent h f n (exteriorPower.ιMulti ℂ n k))
        (exteriorPower.ιMulti ℂ (n + 1) j) =
      @inner ℂ _ (FermionNParticleSpaceAlg.instInnerProductSpace h n).toInner
        (exteriorPower.ιMulti ℂ n k)
        (fermionicAnnihilationComponent h f n (exteriorPower.ιMulti ℂ (n + 1) j))
    exact fermionicCreationComponent_adjoint_ιMulti h f k j
  rw [h_eq]

set_option backward.isDefEq.respectTransparency false in
private lemma fermionicCreationComponent_adjoint_general
    {n : ℕ} (f : h) (ψ : FermionNParticleSpaceAlg h n) (φ : FermionNParticleSpaceAlg h (n + 1)) :
    @inner ℂ _ (FermionNParticleSpaceAlg.instInnerProductSpace h (n + 1)).toInner
      (fermionicCreationComponent h f n ψ) φ =
    @inner ℂ _ (FermionNParticleSpaceAlg.instInnerProductSpace h n).toInner
      ψ (fermionicAnnihilationComponent h f n φ) := by
  let lhs_map_conj : (⋀[ℂ]^n h) →ₗ[ℂ] ℂ := {
    toFun := fun ξ => @inner ℂ _ (FermionNParticleSpaceAlg.instInnerProductSpace h (n + 1)).toInner
      φ (fermionicCreationComponent h f n ξ)
    map_add' := by
      intros x y
      have h1 : fermionicCreationComponent h f n (x + y) =
          fermionicCreationComponent h f n x + fermionicCreationComponent h f n y :=
        map_add (fermionicCreationComponent h f n) x y
      rw [h1]
      exact @inner_add_right ℂ _ _ _ (FermionNParticleSpaceAlg.instInnerProductSpace h (n + 1)) _ _ _
    map_smul' := by
      intros c x
      have h1 : fermionicCreationComponent h f n (c • x) =
          c • fermionicCreationComponent h f n x :=
        map_smul (fermionicCreationComponent h f n) c x
      rw [h1]
      exact @inner_smul_right ℂ _ _ _ (FermionNParticleSpaceAlg.instInnerProductSpace h (n + 1)) _ _ _
  }
  let rhs_map_conj : (⋀[ℂ]^n h) →ₗ[ℂ] ℂ := {
    toFun := fun ξ => @inner ℂ _ (FermionNParticleSpaceAlg.instInnerProductSpace h n).toInner
      (fermionicAnnihilationComponent h f n φ) ξ
    map_add' := by
      intros x y
      exact @inner_add_right ℂ _ _ _ (FermionNParticleSpaceAlg.instInnerProductSpace h n) _ _ _
    map_smul' := by
      intros c x
      exact @inner_smul_right ℂ _ _ _ (FermionNParticleSpaceAlg.instInnerProductSpace h n) _ _ _
  }
  have h_eq : lhs_map_conj = rhs_map_conj := by
    apply exteriorPower.linearMap_ext
    ext k
    show @inner ℂ _ (FermionNParticleSpaceAlg.instInnerProductSpace h (n + 1)).toInner
        φ (fermionicCreationComponent h f n (exteriorPower.ιMulti ℂ n k)) =
      @inner ℂ _ (FermionNParticleSpaceAlg.instInnerProductSpace h n).toInner
        (fermionicAnnihilationComponent h f n φ) (exteriorPower.ιMulti ℂ n k)
    have h_adj := fermionicCreationComponent_adjoint_ιMulti_general_right h f k φ
    have h_conj : starRingEnd ℂ
        (@inner ℂ _ (FermionNParticleSpaceAlg.instInnerProductSpace h (n + 1)).toInner
          (fermionicCreationComponent h f n (exteriorPower.ιMulti ℂ n k)) φ) =
      starRingEnd ℂ
        (@inner ℂ _ (FermionNParticleSpaceAlg.instInnerProductSpace h n).toInner
          (exteriorPower.ιMulti ℂ n k) (fermionicAnnihilationComponent h f n φ)) := by
      rw [h_adj]
    rw [@inner_conj_symm ℂ _ _ _ (FermionNParticleSpaceAlg.instInnerProductSpace h (n + 1)) _ _,
        @inner_conj_symm ℂ _ _ _ (FermionNParticleSpaceAlg.instInnerProductSpace h n) _ _] at h_conj
    exact h_conj
  have h_conj_at_ψ : @inner ℂ _ (FermionNParticleSpaceAlg.instInnerProductSpace h (n + 1)).toInner
        φ (fermionicCreationComponent h f n ψ) =
      @inner ℂ _ (FermionNParticleSpaceAlg.instInnerProductSpace h n).toInner
        (fermionicAnnihilationComponent h f n φ) ψ := by
    have := DFunLike.congr_fun h_eq ψ
    exact this
  have h_orig : starRingEnd ℂ
      (@inner ℂ _ (FermionNParticleSpaceAlg.instInnerProductSpace h (n + 1)).toInner
        φ (fermionicCreationComponent h f n ψ)) =
    starRingEnd ℂ
      (@inner ℂ _ (FermionNParticleSpaceAlg.instInnerProductSpace h n).toInner
        (fermionicAnnihilationComponent h f n φ) ψ) := by
    rw [h_conj_at_ψ]
  rw [@inner_conj_symm ℂ _ _ _ (FermionNParticleSpaceAlg.instInnerProductSpace h (n + 1)) _ _,
      @inner_conj_symm ℂ _ _ _ (FermionNParticleSpaceAlg.instInnerProductSpace h n) _ _] at h_orig
  exact h_orig

omit [CompleteSpace h] in
theorem car_sector_level (f g : h) (x : ExteriorAlgebra ℂ h) :
    CliffordAlgebra.contractLeft ((innerSL ℂ f).toLinearMap)
      ((ExteriorAlgebra.ι ℂ (M := h)) g * x) +
    (ExteriorAlgebra.ι ℂ (M := h)) g *
      (CliffordAlgebra.contractLeft ((innerSL ℂ f).toLinearMap) x) =
    ((inner (𝕜 := ℂ) f g : ℂ) • x : ExteriorAlgebra ℂ h) := by
  have h1 := CliffordAlgebra.contractLeft_ι_mul ((innerSL ℂ f).toLinearMap) g x
  rw [h1, sub_add_cancel]
  simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply]

theorem car_sector_graded (f g : h) (n : ℕ) (x : FermionNParticleSpaceAlg h n) :
    (fermionicAnnihilationComponent h f n
      (fermionicCreationComponent h g n x) : ↥(⋀[ℂ]^n h)).val +
    (ExteriorAlgebra.ι ℂ (M := h)) g *
      (CliffordAlgebra.contractLeft ((innerSL ℂ f).toLinearMap)
        ((x : ↥(⋀[ℂ]^n h)).val : ExteriorAlgebra ℂ h)) =
    (inner (𝕜 := ℂ) f g : ℂ) • ((x : ↥(⋀[ℂ]^n h)).val : ExteriorAlgebra ℂ h) := by
  have h_create : (fermionicCreationComponent h g n x : ↥(⋀[ℂ]^(n + 1) h)).val =
      (ExteriorAlgebra.ι ℂ (M := h)) g * (x : ↥(⋀[ℂ]^n h)).val := rfl
  have h_ann : (fermionicAnnihilationComponent h f n
      (fermionicCreationComponent h g n x) : ↥(⋀[ℂ]^n h)).val =
      CliffordAlgebra.contractLeft ((innerSL ℂ f).toLinearMap)
        ((fermionicCreationComponent h g n x : ↥(⋀[ℂ]^(n + 1) h)).val) := rfl
  rw [h_ann, h_create]
  exact car_sector_level h f g (x : ↥(⋀[ℂ]^n h)).val

private lemma fermion_car_sector_zero (f : h) (ψ : FermionNParticleSpaceAlg h 0) :
    fermionicAnnihilationComponent h f 0 (fermionicCreationComponent h f 0 ψ) =
      (((‖f‖ ^ 2 : ℝ) : ℂ)) • ψ := by
  refine Subtype.ext ?_
  have h_car := car_sector_graded h f f 0 ψ
  have h_zero : CliffordAlgebra.contractLeft ((innerSL ℂ f).toLinearMap)
      ((ψ : ↥(⋀[ℂ]^0 h)).val : ExteriorAlgebra ℂ h) = 0 := by
    have h_top : (⋀[ℂ]^0 h : Submodule ℂ (ExteriorAlgebra ℂ h)) = 1 := pow_zero _
    have h_mem : ψ.val ∈ (1 : Submodule ℂ (ExteriorAlgebra ℂ h)) := by
      rw [← h_top]; exact ψ.prop
    rw [Submodule.one_eq_span] at h_mem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h_mem
    rw [← hc, LinearMap.map_smul, CliffordAlgebra.contractLeft_one]
    simp
  rw [h_zero, mul_zero, add_zero] at h_car
  rw [h_car]
  congr 1
  rw [@inner_self_eq_norm_sq_to_K ℂ _ _ _ _ f]
  norm_cast

private lemma fermion_car_sector_succ (f : h) (n : ℕ) (ψ : FermionNParticleSpaceAlg h (n + 1)) :
    fermionicAnnihilationComponent h f (n + 1) (fermionicCreationComponent h f (n + 1) ψ) +
    fermionicCreationComponent h f n (fermionicAnnihilationComponent h f n ψ) =
      (((‖f‖ ^ 2 : ℝ) : ℂ)) • ψ := by
  refine Subtype.ext ?_
  have h_car := car_sector_graded h f f (n + 1) ψ
  have h_second : (ExteriorAlgebra.ι ℂ : h →ₗ[ℂ] ExteriorAlgebra ℂ h) f *
        CliffordAlgebra.contractLeft ((innerSL ℂ f).toLinearMap)
          ((ψ : ↥(⋀[ℂ]^(n + 1) h)).val : ExteriorAlgebra ℂ h) =
      ((fermionicCreationComponent h f n (fermionicAnnihilationComponent h f n ψ) :
        ↥(⋀[ℂ]^(n + 1) h)).val : ExteriorAlgebra ℂ h) := rfl
  rw [h_second] at h_car
  show ((fermionicAnnihilationComponent h f (n + 1)
        (fermionicCreationComponent h f (n + 1) ψ) : ↥(⋀[ℂ]^(n + 1) h)).val :
        ExteriorAlgebra ℂ h) +
      ((fermionicCreationComponent h f n (fermionicAnnihilationComponent h f n ψ) :
        ↥(⋀[ℂ]^(n + 1) h)).val : ExteriorAlgebra ℂ h) = _
  rw [h_car]
  congr 1
  rw [@inner_self_eq_norm_sq_to_K ℂ _ _ _ _ f]
  norm_cast

private lemma fermionicCreationComponent_bounded_sector_zero_proven (f : h) :
    ∀ ψ : FermionNParticleSpaceAlg h 0,
      ‖fermionicCreationComponent h f 0 ψ‖ ≤ ‖f‖ * ‖ψ‖ := by
  intro ψ
  have h_norm_sq :
      ‖fermionicCreationComponent h f 0 ψ‖ ^ 2 =
      RCLike.re (@inner ℂ _ (FermionNParticleSpaceAlg.instInnerProductSpace h 0).toInner
        ψ (fermionicAnnihilationComponent h f 0 (fermionicCreationComponent h f 0 ψ))) := by
    rw [@norm_sq_eq_re_inner ℂ _ _ _ (FermionNParticleSpaceAlg.instInnerProductSpace h 1)
          (fermionicCreationComponent h f 0 ψ)]
    congr 1
    exact fermionicCreationComponent_adjoint_general h f ψ (fermionicCreationComponent h f 0 ψ)
  rw [fermion_car_sector_zero h f ψ] at h_norm_sq
  rw [@inner_smul_right ℂ _ _ _ (FermionNParticleSpaceAlg.instInnerProductSpace h 0)
        ψ ψ ((‖f‖ ^ 2 : ℝ) : ℂ)] at h_norm_sq
  have h_re_real : RCLike.re ((((‖f‖ ^ 2 : ℝ) : ℂ)) *
        @inner ℂ _ (FermionNParticleSpaceAlg.instInnerProductSpace h 0).toInner ψ ψ) =
      (‖f‖ ^ 2 : ℝ) * RCLike.re (@inner ℂ _
        (FermionNParticleSpaceAlg.instInnerProductSpace h 0).toInner ψ ψ) :=
    RCLike.re_ofReal_mul (K := ℂ) _ _
  rw [h_re_real] at h_norm_sq
  have h_psi_sq : RCLike.re (@inner ℂ _
        (FermionNParticleSpaceAlg.instInnerProductSpace h 0).toInner ψ ψ) = ‖ψ‖ ^ 2 := by
    rw [← @norm_sq_eq_re_inner ℂ _ _ _ (FermionNParticleSpaceAlg.instInnerProductSpace h 0) ψ]
  rw [h_psi_sq] at h_norm_sq
  have h_norm_nn : (0 : ℝ) ≤ ‖fermionicCreationComponent h f 0 ψ‖ := norm_nonneg _
  have h_rhs_eq : (‖f‖ ^ 2 : ℝ) * ‖ψ‖ ^ 2 = (‖f‖ * ‖ψ‖) ^ 2 := by ring
  rw [h_rhs_eq] at h_norm_sq
  have h_rhs_nn : (0 : ℝ) ≤ ‖f‖ * ‖ψ‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h_sqrt_eq : Real.sqrt (‖fermionicCreationComponent h f 0 ψ‖ ^ 2) = ‖f‖ * ‖ψ‖ := by
    rw [h_norm_sq, Real.sqrt_sq h_rhs_nn]
  rw [Real.sqrt_sq h_norm_nn] at h_sqrt_eq
  linarith

private lemma fermionicCreationComponent_bounded_sector_succ_proven (f : h) (n : ℕ) :
    ∀ ψ : FermionNParticleSpaceAlg h (n + 1),
      ‖fermionicCreationComponent h f (n + 1) ψ‖ ≤ ‖f‖ * ‖ψ‖ := by
  intro ψ
  have h_norm_sq :
      ‖fermionicCreationComponent h f (n + 1) ψ‖ ^ 2 =
      RCLike.re (@inner ℂ _ (FermionNParticleSpaceAlg.instInnerProductSpace h (n + 1)).toInner
        ψ (fermionicAnnihilationComponent h f (n + 1)
            (fermionicCreationComponent h f (n + 1) ψ))) := by
    rw [@norm_sq_eq_re_inner ℂ _ _ _ (FermionNParticleSpaceAlg.instInnerProductSpace h (n + 2))
          (fermionicCreationComponent h f (n + 1) ψ)]
    congr 1
    exact fermionicCreationComponent_adjoint_general h f ψ
      (fermionicCreationComponent h f (n + 1) ψ)
  have h_car := fermion_car_sector_succ h f n ψ
  have h_split : fermionicAnnihilationComponent h f (n + 1)
      (fermionicCreationComponent h f (n + 1) ψ) =
    (((‖f‖ ^ 2 : ℝ) : ℂ)) • ψ -
      fermionicCreationComponent h f n (fermionicAnnihilationComponent h f n ψ) :=
    eq_sub_of_add_eq h_car
  rw [h_split] at h_norm_sq
  rw [@inner_sub_right ℂ _ _ _ (FermionNParticleSpaceAlg.instInnerProductSpace h (n + 1))
        ψ _ _] at h_norm_sq
  rw [@inner_smul_right ℂ _ _ _ (FermionNParticleSpaceAlg.instInnerProductSpace h (n + 1))
        ψ ψ ((‖f‖ ^ 2 : ℝ) : ℂ)] at h_norm_sq
  have h_4b := fermionicCreationComponent_adjoint_general h f
    (fermionicAnnihilationComponent h f n ψ) ψ
  have h_conj_eq : @inner ℂ _ (FermionNParticleSpaceAlg.instInnerProductSpace h (n + 1)).toInner
      ψ (fermionicCreationComponent h f n (fermionicAnnihilationComponent h f n ψ)) =
    starRingEnd ℂ
      (@inner ℂ _ (FermionNParticleSpaceAlg.instInnerProductSpace h n).toInner
        (fermionicAnnihilationComponent h f n ψ) (fermionicAnnihilationComponent h f n ψ)) := by
    rw [← h_4b]
    rw [@inner_conj_symm ℂ _ _ _ (FermionNParticleSpaceAlg.instInnerProductSpace h (n + 1)) _ _]
  rw [h_conj_eq] at h_norm_sq
  rw [@inner_self_conj ℂ _ _ _ (FermionNParticleSpaceAlg.instInnerProductSpace h n) _]
    at h_norm_sq
  rw [show RCLike.re ((((‖f‖ ^ 2 : ℝ) : ℂ)) *
        @inner ℂ _ (FermionNParticleSpaceAlg.instInnerProductSpace h (n + 1)).toInner ψ ψ -
        @inner ℂ _ (FermionNParticleSpaceAlg.instInnerProductSpace h n).toInner
          (fermionicAnnihilationComponent h f n ψ) (fermionicAnnihilationComponent h f n ψ)) =
      RCLike.re ((((‖f‖ ^ 2 : ℝ) : ℂ)) *
        @inner ℂ _ (FermionNParticleSpaceAlg.instInnerProductSpace h (n + 1)).toInner ψ ψ) -
      RCLike.re (@inner ℂ _ (FermionNParticleSpaceAlg.instInnerProductSpace h n).toInner
        (fermionicAnnihilationComponent h f n ψ) (fermionicAnnihilationComponent h f n ψ))
      from by rw [map_sub]] at h_norm_sq
  have h_re_real : RCLike.re ((((‖f‖ ^ 2 : ℝ) : ℂ)) *
        @inner ℂ _ (FermionNParticleSpaceAlg.instInnerProductSpace h (n + 1)).toInner ψ ψ) =
      (‖f‖ ^ 2 : ℝ) * RCLike.re (@inner ℂ _
        (FermionNParticleSpaceAlg.instInnerProductSpace h (n + 1)).toInner ψ ψ) :=
    RCLike.re_ofReal_mul (K := ℂ) _ _
  rw [h_re_real] at h_norm_sq
  have h_psi_sq : RCLike.re (@inner ℂ _
        (FermionNParticleSpaceAlg.instInnerProductSpace h (n + 1)).toInner ψ ψ) = ‖ψ‖ ^ 2 := by
    rw [← @norm_sq_eq_re_inner ℂ _ _ _ (FermionNParticleSpaceAlg.instInnerProductSpace h (n + 1)) ψ]
  have h_ann_sq : RCLike.re (@inner ℂ _
        (FermionNParticleSpaceAlg.instInnerProductSpace h n).toInner
        (fermionicAnnihilationComponent h f n ψ)
        (fermionicAnnihilationComponent h f n ψ)) =
      ‖fermionicAnnihilationComponent h f n ψ‖ ^ 2 := by
    rw [← @norm_sq_eq_re_inner ℂ _ _ _ (FermionNParticleSpaceAlg.instInnerProductSpace h n)
          (fermionicAnnihilationComponent h f n ψ)]
  rw [h_psi_sq, h_ann_sq] at h_norm_sq
  have h_ann_nn : (0 : ℝ) ≤ ‖fermionicAnnihilationComponent h f n ψ‖ ^ 2 := sq_nonneg _
  have h_le_sq : ‖fermionicCreationComponent h f (n + 1) ψ‖ ^ 2 ≤ (‖f‖ ^ 2 : ℝ) * ‖ψ‖ ^ 2 := by
    rw [h_norm_sq]; linarith
  have h_lhs_nn : (0 : ℝ) ≤ ‖fermionicCreationComponent h f (n + 1) ψ‖ := norm_nonneg _
  have h_rhs_eq : (‖f‖ ^ 2 : ℝ) * ‖ψ‖ ^ 2 = (‖f‖ * ‖ψ‖) ^ 2 := by ring
  rw [h_rhs_eq] at h_le_sq
  have h_prod_nn : (0 : ℝ) ≤ ‖f‖ * ‖ψ‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h_sqrt :
      Real.sqrt (‖fermionicCreationComponent h f (n + 1) ψ‖ ^ 2) ≤
      Real.sqrt ((‖f‖ * ‖ψ‖) ^ 2) := Real.sqrt_le_sqrt h_le_sq
  rw [Real.sqrt_sq h_lhs_nn, Real.sqrt_sq h_prod_nn] at h_sqrt
  exact h_sqrt

theorem fermionicCreationComponent_bounded
    (f : h) (n : ℕ) :
    ∃ C : ℝ, ∀ ψ : FermionNParticleSpaceAlg h n,
      ‖fermionicCreationComponent h f n ψ‖ ≤ C * ‖ψ‖ := by
  refine ⟨‖f‖, ?_⟩
  match n with
  | 0 => exact fermionicCreationComponent_bounded_sector_zero_proven h f
  | n + 1 => exact fermionicCreationComponent_bounded_sector_succ_proven h f n

private lemma fermionicCreationComponent_norm_le
    (f : h) (n : ℕ) (ψ : FermionNParticleSpaceAlg h n) :
    ‖fermionicCreationComponent h f n ψ‖ ≤ ‖f‖ * ‖ψ‖ := by
  match n with
  | 0 => exact fermionicCreationComponent_bounded_sector_zero_proven h f ψ
  | k + 1 => exact fermionicCreationComponent_bounded_sector_succ_proven h f k ψ

private lemma fermionicAnnihilationComponent_norm_le
    (f : h) (n : ℕ) (ψ : FermionNParticleSpaceAlg h (n + 1)) :
    ‖fermionicAnnihilationComponent h f n ψ‖ ≤ ‖f‖ * ‖ψ‖ := by
  have h_adj := fermionicCreationComponent_adjoint_general h f
    (fermionicAnnihilationComponent h f n ψ) ψ
  have h_re_adj : RCLike.re (@inner ℂ _
        (FermionNParticleSpaceAlg.instInnerProductSpace h (n + 1)).toInner
        (fermionicCreationComponent h f n (fermionicAnnihilationComponent h f n ψ)) ψ) =
      RCLike.re (@inner ℂ _ (FermionNParticleSpaceAlg.instInnerProductSpace h n).toInner
        (fermionicAnnihilationComponent h f n ψ) (fermionicAnnihilationComponent h f n ψ)) := by
    rw [h_adj]
  have h_norm_sq :
      ‖fermionicAnnihilationComponent h f n ψ‖ ^ 2 =
      RCLike.re (@inner ℂ _ (FermionNParticleSpaceAlg.instInnerProductSpace h n).toInner
        (fermionicAnnihilationComponent h f n ψ) (fermionicAnnihilationComponent h f n ψ)) :=
    @norm_sq_eq_re_inner ℂ _ _ _ (FermionNParticleSpaceAlg.instInnerProductSpace h n)
      (fermionicAnnihilationComponent h f n ψ)
  rw [← h_re_adj] at h_norm_sq
  have h_cs : RCLike.re (@inner ℂ _
        (FermionNParticleSpaceAlg.instInnerProductSpace h (n + 1)).toInner
        (fermionicCreationComponent h f n (fermionicAnnihilationComponent h f n ψ)) ψ) ≤
      ‖fermionicCreationComponent h f n (fermionicAnnihilationComponent h f n ψ)‖ * ‖ψ‖ := by
    refine le_trans ?_ (@norm_inner_le_norm ℂ _ _ _
      (FermionNParticleSpaceAlg.instInnerProductSpace h (n + 1))
      (fermionicCreationComponent h f n (fermionicAnnihilationComponent h f n ψ)) ψ)
    exact (@RCLike.re_le_norm ℂ _ _)
  have h_create_bound :
      ‖fermionicCreationComponent h f n (fermionicAnnihilationComponent h f n ψ)‖ ≤
      ‖f‖ * ‖fermionicAnnihilationComponent h f n ψ‖ := by
    match n with
    | 0 =>
      exact fermionicCreationComponent_bounded_sector_zero_proven h f
        (fermionicAnnihilationComponent h f 0 ψ)
    | k + 1 =>
      exact fermionicCreationComponent_bounded_sector_succ_proven h f k
        (fermionicAnnihilationComponent h f (k + 1) ψ)
  have h_sq_le : ‖fermionicAnnihilationComponent h f n ψ‖ ^ 2 ≤
      ‖f‖ * ‖fermionicAnnihilationComponent h f n ψ‖ * ‖ψ‖ := by
    rw [h_norm_sq]
    refine le_trans h_cs ?_
    exact mul_le_mul_of_nonneg_right h_create_bound (norm_nonneg _)
  by_cases h_zero : ‖fermionicAnnihilationComponent h f n ψ‖ = 0
  · rw [h_zero]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · have h_pos : (0 : ℝ) < ‖fermionicAnnihilationComponent h f n ψ‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm h_zero)
    have h_eq : ‖fermionicAnnihilationComponent h f n ψ‖ ^ 2 =
        ‖fermionicAnnihilationComponent h f n ψ‖ * ‖fermionicAnnihilationComponent h f n ψ‖ := sq _
    rw [h_eq] at h_sq_le
    have : ‖fermionicAnnihilationComponent h f n ψ‖ ≤ ‖f‖ * ‖ψ‖ := by
      have h_lhs_eq : ‖fermionicAnnihilationComponent h f n ψ‖ *
          ‖fermionicAnnihilationComponent h f n ψ‖ ≤
          ‖fermionicAnnihilationComponent h f n ψ‖ * (‖f‖ * ‖ψ‖) := by
        rw [show ‖f‖ * ‖fermionicAnnihilationComponent h f n ψ‖ * ‖ψ‖ =
            ‖fermionicAnnihilationComponent h f n ψ‖ * (‖f‖ * ‖ψ‖) from by ring] at h_sq_le
        exact h_sq_le
      exact (mul_le_mul_iff_of_pos_left h_pos).mp h_lhs_eq
    exact this

theorem fermionicAnnihilationComponent_bounded
    (f : h) (n : ℕ) :
    ∃ C : ℝ, ∀ ψ : FermionNParticleSpaceAlg h (n + 1),
      ‖fermionicAnnihilationComponent h f n ψ‖ ≤ C * ‖ψ‖ :=
  ⟨‖f‖, fun ψ => fermionicAnnihilationComponent_norm_le h f n ψ⟩

noncomputable def fermionicCreationComponentL (f : h) (n : ℕ) :
    FermionNParticleSpaceAlg h n →L[ℂ] FermionNParticleSpaceAlg h (n + 1) :=
  LinearMap.mkContinuousOfExistsBound (fermionicCreationComponent h f n)
    (fermionicCreationComponent_bounded (h := h) f n)

noncomputable def fermionicAnnihilationComponentL (f : h) (n : ℕ) :
    FermionNParticleSpaceAlg h (n + 1) →L[ℂ] FermionNParticleSpaceAlg h n :=
  LinearMap.mkContinuousOfExistsBound (fermionicAnnihilationComponent h f n)
    (fermionicAnnihilationComponent_bounded (h := h) f n)

noncomputable def fermionicCreationH (f : h) (n : ℕ) :
    FermionNParticleSpace h n →L[ℂ] FermionNParticleSpace h (n + 1) :=
  (fermionicCreationComponentL h f n).completion

noncomputable def fermionicAnnihilationH (f : h) (n : ℕ) :
    FermionNParticleSpace h (n + 1) →L[ℂ] FermionNParticleSpace h n :=
  (fermionicAnnihilationComponentL h f n).completion

open Classical in
noncomputable def creation (f : h) :
    FermiFockSpace h → FermiFockSpace h :=
  fun Ψ =>
    let component : (n : ℕ) → FermionNParticleSpace h n := fun n =>
      match n with
      | 0     => 0
      | n + 1 => fermionicCreationH h f n (Ψ.1 n)
    if hmem : Memℓp component 2 then ⟨component, hmem⟩ else 0

open Classical in
noncomputable def annihilation (f : h) :
    FermiFockSpace h → FermiFockSpace h :=
  fun Ψ =>
    let component : (n : ℕ) → FermionNParticleSpace h n := fun n =>
      fermionicAnnihilationH h f n (Ψ.1 (n + 1))
    if hmem : Memℓp component 2 then ⟨component, hmem⟩ else 0

set_option backward.isDefEq.respectTransparency false in
theorem creation_sector0 (f : h) (Ψ : FermiFockSpace h) :
    (creation h f Ψ).1 0 = 0 := by
  simp only [creation]
  split <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem annihilation_zero (f : h) :
    annihilation h f (0 : FermiFockSpace h) = 0 := by
  suffices h_comp : ∀ n, (annihilation h f (0 : FermiFockSpace h)).1 n = 0 by
    apply lp.ext; funext n; exact h_comp n
  intro n
  have h0 : ∀ m, (0 : FermiFockSpace h).1 m = (0 : FermionNParticleSpace h m) := fun _ => rfl
  show (annihilation h f (0 : FermiFockSpace h)).1 n = 0
  simp only [annihilation]
  split
  · simp only [h0, map_zero]
  · rfl

set_option backward.isDefEq.respectTransparency false in
theorem creation_zero (f : h) :
    creation h f (0 : FermiFockSpace h) = 0 := by
  suffices h_comp : ∀ n, (creation h f (0 : FermiFockSpace h)).1 n = 0 by
    apply lp.ext; funext n; exact h_comp n
  intro n
  have h0 : ∀ m, (0 : FermiFockSpace h).1 m = (0 : FermionNParticleSpace h m) := fun _ => rfl
  show (creation h f (0 : FermiFockSpace h)).1 n = 0
  simp only [creation]
  split
  · match n with
    | 0 => rfl
    | n + 1 => simp only [h0, map_zero]
  · rfl

set_option backward.isDefEq.respectTransparency false in
theorem annihilation_component_eq (f : h) (Ψ : FermiFockSpace h) (n : ℕ) :
    (annihilation h f Ψ).1 n = 0 ∨
    (annihilation h f Ψ).1 n = fermionicAnnihilationH h f n (Ψ.1 (n + 1)) := by
  simp only [annihilation]
  split
  · right; rfl
  · left; rfl

noncomputable def vacuumAlg : FermionNParticleSpaceAlg h 0 :=
  ⟨1,
    set_option backward.isDefEq.respectTransparency false in by
      simpa only [pow_zero, Submodule.one_eq_span, SetLike.mem_coe] using
        Submodule.mem_span_singleton_self (1 : ExteriorAlgebra ℂ h)⟩

noncomputable def vacuum : FermiFockSpace h :=
  lp.single 2 0
    ((UniformSpace.Completion.toComplL :
        FermionNParticleSpaceAlg h 0 →L[ℂ] FermionNParticleSpace h 0) (vacuumAlg h))

set_option backward.isDefEq.respectTransparency false in
theorem vacuum_annihilation (f : h) :
    annihilation h f (vacuum h) = 0 := by
  suffices h_comp : ∀ n, (annihilation h f (vacuum h)).1 n = 0 by
    apply lp.ext; funext n; exact h_comp n
  intro n
  have hvac : ∀ m, (vacuum h).1 (m + 1) = 0 := fun m => by
    simp only [vacuum]
    exact lp.single_apply_ne 2 0 _ (by omega : m + 1 ≠ 0)
  change (annihilation h f (vacuum h)).1 n = 0
  simp only [annihilation]
  split
  ·
    simp only [hvac n, map_zero]
  · rfl

set_option backward.isDefEq.respectTransparency false in
theorem creation_vacuum_component (g : h) (n : ℕ) :
    (creation h g (vacuum h)).1 n =
    match n with
    | 0 => 0
    | 1 => fermionicCreationH h g 0 ((vacuum h).1 0)
    | _ + 2 => 0 := by
  have hvac_succ : ∀ m, (vacuum h).1 (m + 1) = 0 := fun m => by
    simp only [vacuum]
    exact lp.single_apply_ne 2 0 _ (by omega : m + 1 ≠ 0)
  set component : (k : ℕ) → FermionNParticleSpace h k := fun k =>
    match k with
    | 0 => 0
    | k + 1 => fermionicCreationH h g k ((vacuum h).1 k) with hcomp
  have hcomp_eq : ∀ k, k ≠ 1 → component k = 0 := by
    intro k hk
    match k with
    | 0 => rfl
    | 1 => omega
    | k + 2 =>
      change fermionicCreationH h g (k + 1) ((vacuum h).1 (k + 1)) = 0
      rw [hvac_succ]; exact map_zero _
  have hmem : Memℓp component 2 := by
    apply (memℓp_zero ?_).of_exponent_ge zero_le
    apply (Set.finite_singleton 1).subset
    intro k hk
    simp only [Set.mem_setOf_eq, Ne] at hk
    exact Set.mem_singleton_iff.mpr (by
      by_contra h_ne
      exact hk (hcomp_eq k h_ne))
  simp only [creation]
  rw [dif_pos hmem]
  match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 =>
    change fermionicCreationH h g (n + 1) ((vacuum h).1 (n + 1)) = 0
    rw [hvac_succ]; exact map_zero _

set_option backward.isDefEq.respectTransparency false in
theorem car_vacuum (f g : h) :
    annihilation h f (creation h g (vacuum h)) +
    creation h g (annihilation h f (vacuum h)) =
    (inner (𝕜 := ℂ) f g : ℂ) • (vacuum h) := by
  rw [vacuum_annihilation, creation_zero]
  simp only [add_zero]
  apply lp.ext; funext n
  have hcv := creation_vacuum_component h g
  set Ψ := creation h g (vacuum h) with hΨ_def
  set ann_comp : (k : ℕ) → FermionNParticleSpace h k := fun k =>
    fermionicAnnihilationH h f k (Ψ.1 (k + 1)) with hann_def
  have hann_zero : ∀ k, k ≥ 1 → ann_comp k = 0 := by
    intro k hk
    change fermionicAnnihilationH h f k (Ψ.1 (k + 1)) = 0
    have : Ψ.1 (k + 1) = 0 := by
      have h2 : k + 1 ≥ 2 := by omega
      obtain ⟨m, hm⟩ : ∃ m, k + 1 = m + 2 := ⟨k - 1, by omega⟩
      rw [hm]; exact hcv (m + 2) ▸ rfl
    rw [this, map_zero]
  have hmem : Memℓp ann_comp 2 := by
    apply (memℓp_zero ?_).of_exponent_ge zero_le
    apply (Set.finite_singleton 0).subset
    intro k hk
    simp only [Set.mem_setOf_eq, Ne] at hk
    exact Set.mem_singleton_iff.mpr (by
      by_contra h_ne
      have : k ≥ 1 := Nat.one_le_iff_ne_zero.mpr h_ne
      exact hk (hann_zero k this))
  match n with
  | 0 =>
    change (annihilation h f Ψ).1 0 = _
    simp only [annihilation]
    rw [dif_pos hmem]
    show fermionicAnnihilationH h f 0 (Ψ.1 1) = _
    rw [show Ψ.1 1 = fermionicCreationH h g 0 ((vacuum h).1 0) from hcv 1]
    have hvac0 : (vacuum h).1 0 =
        ((vacuumAlg h : FermionNParticleSpaceAlg h 0) :
          UniformSpace.Completion (FermionNParticleSpaceAlg h 0)) := by
      simp only [vacuum, lp.single_apply_self]
      rfl
    rw [hvac0]
    rw [show fermionicCreationH h g 0
          ((vacuumAlg h : FermionNParticleSpaceAlg h 0) :
            UniformSpace.Completion (FermionNParticleSpaceAlg h 0))
        = ((fermionicCreationComponentL h g 0 (vacuumAlg h) : FermionNParticleSpaceAlg h 1) :
            UniformSpace.Completion (FermionNParticleSpaceAlg h 1)) from
      (fermionicCreationComponentL h g 0).completion_apply_coe (vacuumAlg h)]
    rw [show fermionicAnnihilationH h f 0
          ((fermionicCreationComponentL h g 0 (vacuumAlg h) : FermionNParticleSpaceAlg h 1) :
            UniformSpace.Completion (FermionNParticleSpaceAlg h 1))
        = ((fermionicAnnihilationComponentL h f 0
            (fermionicCreationComponentL h g 0 (vacuumAlg h)) : FermionNParticleSpaceAlg h 0) :
            UniformSpace.Completion (FermionNParticleSpaceAlg h 0)) from
      (fermionicAnnihilationComponentL h f 0).completion_apply_coe
        (fermionicCreationComponentL h g 0 (vacuumAlg h))]
    have h_alg : fermionicAnnihilationComponentL h f 0
          (fermionicCreationComponentL h g 0 (vacuumAlg h)) =
        (inner (𝕜 := ℂ) f g) • vacuumAlg h := by
      change fermionicAnnihilationComponent h f 0
          (fermionicCreationComponent h g 0 (vacuumAlg h)) =
        (inner (𝕜 := ℂ) f g) • vacuumAlg h
      have hvac₀_val : (vacuumAlg h : ↥(⋀[ℂ]^0 h)).val = (1 : ExteriorAlgebra ℂ h) := rfl
      have h_create_val :
          (fermionicCreationComponent h g 0 (vacuumAlg h) : ↥(⋀[ℂ]^1 h)).val =
          (ExteriorAlgebra.ι ℂ (M := h)) g * (1 : ExteriorAlgebra ℂ h) := by
        change (ExteriorAlgebra.ι ℂ (M := h)) g * (vacuumAlg h : ↥(⋀[ℂ]^0 h)).val = _
        rw [hvac₀_val]
      apply Subtype.ext
      change CliffordAlgebra.contractLeft ((innerSL ℂ f).toLinearMap)
          ((fermionicCreationComponent h g 0 (vacuumAlg h) : ↥(⋀[ℂ]^1 h)).val) = _
      rw [h_create_val]
      have h_car := car_sector_level h f g (1 : ExteriorAlgebra ℂ h)
      rw [CliffordAlgebra.contractLeft_one, mul_zero, add_zero] at h_car
      rw [h_car]
      rfl
    rw [h_alg]
    rw [show ((((inner (𝕜 := ℂ) f g) • vacuumAlg h : FermionNParticleSpaceAlg h 0) :
              UniformSpace.Completion (FermionNParticleSpaceAlg h 0)))
        = (inner (𝕜 := ℂ) f g) •
              ((vacuumAlg h : FermionNParticleSpaceAlg h 0) :
                UniformSpace.Completion (FermionNParticleSpaceAlg h 0)) from
      UniformSpace.Completion.coe_smul (inner (𝕜 := ℂ) f g) (vacuumAlg h)]
    rw [← hvac0]
    rfl
  | n + 1 =>
    change (annihilation h f Ψ).1 (n + 1) = _
    simp only [annihilation]
    rw [dif_pos hmem]
    show fermionicAnnihilationH h f (n + 1) (Ψ.1 (n + 2)) = _
    have : Ψ.1 (n + 2) = 0 := by
      rw [show n + 2 = (n) + 2 from rfl]; exact hcv (n + 2) ▸ rfl
    rw [this, map_zero]
    symm; change (inner (𝕜 := ℂ) f g) • (vacuum h).1 (n + 1) = 0
    rw [show (vacuum h).1 (n + 1) = (0 : FermionNParticleSpace h (n + 1)) from by
      simp [vacuum]]
    exact smul_zero _

private lemma fermionicCreationH_norm_le (f : h) (n : ℕ) (y : FermionNParticleSpace h n) :
    ‖fermionicCreationH h f n y‖ ≤ ‖f‖ * ‖y‖ := by
  refine UniformSpace.Completion.induction_on y
    (isClosed_le (fermionicCreationH h f n).continuous.norm
      (continuous_const.mul continuous_norm)) (fun a => ?_)
  rw [show fermionicCreationH h f n ((a : FermionNParticleSpaceAlg h n) :
        UniformSpace.Completion (FermionNParticleSpaceAlg h n))
      = ((fermionicCreationComponentL h f n a : FermionNParticleSpaceAlg h (n + 1)) :
          UniformSpace.Completion (FermionNParticleSpaceAlg h (n + 1)))
    from (fermionicCreationComponentL h f n).completion_apply_coe a]
  change ‖((fermionicCreationComponentL h f n a : FermionNParticleSpaceAlg h (n + 1)) :
        UniformSpace.Completion (FermionNParticleSpaceAlg h (n + 1)))‖
      ≤ ‖f‖ * ‖((a : FermionNParticleSpaceAlg h n) :
        UniformSpace.Completion (FermionNParticleSpaceAlg h n))‖
  rw [UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
  exact fermionicCreationComponent_norm_le h f n a

private lemma fermionicAnnihilationH_norm_le (f : h) (n : ℕ)
    (y : FermionNParticleSpace h (n + 1)) :
    ‖fermionicAnnihilationH h f n y‖ ≤ ‖f‖ * ‖y‖ := by
  refine UniformSpace.Completion.induction_on y
    (isClosed_le (fermionicAnnihilationH h f n).continuous.norm
      (continuous_const.mul continuous_norm)) (fun a => ?_)
  rw [show fermionicAnnihilationH h f n ((a : FermionNParticleSpaceAlg h (n + 1)) :
        UniformSpace.Completion (FermionNParticleSpaceAlg h (n + 1)))
      = ((fermionicAnnihilationComponentL h f n a : FermionNParticleSpaceAlg h n) :
          UniformSpace.Completion (FermionNParticleSpaceAlg h n))
    from (fermionicAnnihilationComponentL h f n).completion_apply_coe a]
  change ‖((fermionicAnnihilationComponentL h f n a : FermionNParticleSpaceAlg h n) :
        UniformSpace.Completion (FermionNParticleSpaceAlg h n))‖
      ≤ ‖f‖ * ‖((a : FermionNParticleSpaceAlg h (n + 1)) :
        UniformSpace.Completion (FermionNParticleSpaceAlg h (n + 1)))‖
  rw [UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
  exact fermionicAnnihilationComponent_norm_le h f n a

private lemma fermi_creation_memℓp (g : h) (Ψ : FermiFockSpace h) :
    Memℓp (fun n => match n with
      | 0 => (0 : FermionNParticleSpace h 0)
      | k + 1 => fermionicCreationH h g k (Ψ.1 k)) 2 := by
  apply memℓp_gen
  have hq : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hΨsum : Summable (fun n => ‖Ψ.1 n‖ ^ (2 : ENNReal).toReal) :=
    (lp.memℓp Ψ).summable hq
  have hmaj : Summable (fun n => match n with
      | 0 => (0 : ℝ)
      | k + 1 => ‖g‖ ^ (2 : ENNReal).toReal * ‖Ψ.1 k‖ ^ (2 : ENNReal).toReal) := by
    refine (summable_nat_add_iff 1).mp ?_
    exact hΨsum.mul_left _
  refine Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (norm_nonneg _) _)
    (fun n => ?_) hmaj
  match n with
  | 0 =>
    show ‖(0 : FermionNParticleSpace h 0)‖ ^ (2 : ENNReal).toReal ≤ (0 : ℝ)
    rw [norm_zero, Real.zero_rpow hq.ne']
  | k + 1 =>
    show ‖fermionicCreationH h g k (Ψ.1 k)‖ ^ (2 : ENNReal).toReal
        ≤ ‖g‖ ^ (2 : ENNReal).toReal * ‖Ψ.1 k‖ ^ (2 : ENNReal).toReal
    calc ‖fermionicCreationH h g k (Ψ.1 k)‖ ^ (2 : ENNReal).toReal
        ≤ (‖g‖ * ‖Ψ.1 k‖) ^ (2 : ENNReal).toReal :=
          Real.rpow_le_rpow (norm_nonneg _) (fermionicCreationH_norm_le h g k (Ψ.1 k)) hq.le
      _ = ‖g‖ ^ (2 : ENNReal).toReal * ‖Ψ.1 k‖ ^ (2 : ENNReal).toReal :=
          Real.mul_rpow (norm_nonneg _) (norm_nonneg _)

private lemma fermi_annihilation_memℓp (f : h) (Ψ : FermiFockSpace h) :
    Memℓp (fun n => fermionicAnnihilationH h f n (Ψ.1 (n + 1))) 2 := by
  apply memℓp_gen
  have hq : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hΨsum : Summable (fun n => ‖Ψ.1 n‖ ^ (2 : ENNReal).toReal) :=
    (lp.memℓp Ψ).summable hq
  have htail : Summable (fun n => ‖Ψ.1 (n + 1)‖ ^ (2 : ENNReal).toReal) :=
    hΨsum.comp_injective (add_left_injective 1)
  have hmaj : Summable (fun n =>
      ‖f‖ ^ (2 : ENNReal).toReal * ‖Ψ.1 (n + 1)‖ ^ (2 : ENNReal).toReal) := htail.mul_left _
  refine Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (norm_nonneg _) _)
    (fun n => ?_) hmaj
  calc ‖fermionicAnnihilationH h f n (Ψ.1 (n + 1))‖ ^ (2 : ENNReal).toReal
      ≤ (‖f‖ * ‖Ψ.1 (n + 1)‖) ^ (2 : ENNReal).toReal :=
        Real.rpow_le_rpow (norm_nonneg _)
          (fermionicAnnihilationH_norm_le h f n (Ψ.1 (n + 1))) hq.le
    _ = ‖f‖ ^ (2 : ENNReal).toReal * ‖Ψ.1 (n + 1)‖ ^ (2 : ENNReal).toReal :=
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _)

private lemma car_sectorAlg_zero (f g : h) (x : FermionNParticleSpaceAlg h 0) :
    fermionicAnnihilationComponent h f 0 (fermionicCreationComponent h g 0 x)
      = (inner (𝕜 := ℂ) f g : ℂ) • x := by
  refine Subtype.ext ?_
  have h_car := car_sector_graded h f g 0 x
  have h_zero : CliffordAlgebra.contractLeft ((innerSL ℂ f).toLinearMap)
      ((x : ↥(⋀[ℂ]^0 h)).val : ExteriorAlgebra ℂ h) = 0 := by
    have h_top : (⋀[ℂ]^0 h : Submodule ℂ (ExteriorAlgebra ℂ h)) = 1 := pow_zero _
    have h_mem : (x : ↥(⋀[ℂ]^0 h)).val ∈ (1 : Submodule ℂ (ExteriorAlgebra ℂ h)) := by
      rw [← h_top]; exact x.prop
    rw [Submodule.one_eq_span] at h_mem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h_mem
    rw [← hc, LinearMap.map_smul, CliffordAlgebra.contractLeft_one]
    simp
  rw [h_zero, mul_zero, add_zero] at h_car
  rw [h_car]
  congr 1

private lemma car_sectorAlg_succ (f g : h) (m : ℕ) (x : FermionNParticleSpaceAlg h (m + 1)) :
    fermionicAnnihilationComponent h f (m + 1) (fermionicCreationComponent h g (m + 1) x)
    + fermionicCreationComponent h g m (fermionicAnnihilationComponent h f m x)
      = (inner (𝕜 := ℂ) f g : ℂ) • x := by
  refine Subtype.ext ?_
  have h_car := car_sector_graded h f g (m + 1) x
  have h_second : (ExteriorAlgebra.ι ℂ : h →ₗ[ℂ] ExteriorAlgebra ℂ h) g *
        CliffordAlgebra.contractLeft ((innerSL ℂ f).toLinearMap)
          ((x : ↥(⋀[ℂ]^(m + 1) h)).val : ExteriorAlgebra ℂ h) =
      ((fermionicCreationComponent h g m (fermionicAnnihilationComponent h f m x) :
        ↥(⋀[ℂ]^(m + 1) h)).val : ExteriorAlgebra ℂ h) := rfl
  rw [h_second] at h_car
  show ((fermionicAnnihilationComponent h f (m + 1)
        (fermionicCreationComponent h g (m + 1) x) : ↥(⋀[ℂ]^(m + 1) h)).val :
        ExteriorAlgebra ℂ h) +
      ((fermionicCreationComponent h g m (fermionicAnnihilationComponent h f m x) :
        ↥(⋀[ℂ]^(m + 1) h)).val : ExteriorAlgebra ℂ h) = _
  rw [h_car]
  congr 1

private lemma car_sectorH_zero (f g : h) (y : FermionNParticleSpace h 0) :
    fermionicAnnihilationH h f 0 (fermionicCreationH h g 0 y)
      = (inner (𝕜 := ℂ) f g : ℂ) • y := by
  refine UniformSpace.Completion.induction_on y ?_ (fun a => ?_)
  · exact isClosed_eq
      ((fermionicAnnihilationH h f 0).continuous.comp (fermionicCreationH h g 0).continuous)
      (continuous_id.const_smul (inner ℂ f g))
  · rw [show fermionicCreationH h g 0 ((a : FermionNParticleSpaceAlg h 0) :
            UniformSpace.Completion (FermionNParticleSpaceAlg h 0))
          = ((fermionicCreationComponentL h g 0 a : FermionNParticleSpaceAlg h 1) :
              UniformSpace.Completion (FermionNParticleSpaceAlg h 1))
        from (fermionicCreationComponentL h g 0).completion_apply_coe a,
        show fermionicAnnihilationH h f 0
            ((fermionicCreationComponentL h g 0 a : FermionNParticleSpaceAlg h 1) :
              UniformSpace.Completion (FermionNParticleSpaceAlg h 1))
          = ((fermionicAnnihilationComponentL h f 0 (fermionicCreationComponentL h g 0 a) :
              FermionNParticleSpaceAlg h 0) :
              UniformSpace.Completion (FermionNParticleSpaceAlg h 0))
        from (fermionicAnnihilationComponentL h f 0).completion_apply_coe
          (fermionicCreationComponentL h g 0 a),
        show fermionicAnnihilationComponentL h f 0 (fermionicCreationComponentL h g 0 a)
          = (inner (𝕜 := ℂ) f g : ℂ) • a from car_sectorAlg_zero h f g a]
    exact UniformSpace.Completion.coe_smul (inner (𝕜 := ℂ) f g) a

private lemma car_sectorH_succ (f g : h) (m : ℕ) (y : FermionNParticleSpace h (m + 1)) :
    fermionicAnnihilationH h f (m + 1) (fermionicCreationH h g (m + 1) y)
    + fermionicCreationH h g m (fermionicAnnihilationH h f m y)
    = (inner (𝕜 := ℂ) f g : ℂ) • y := by
  refine UniformSpace.Completion.induction_on y ?_ (fun a => ?_)
  · exact isClosed_eq
      (((fermionicAnnihilationH h f (m + 1)).continuous.comp
          (fermionicCreationH h g (m + 1)).continuous).add
        ((fermionicCreationH h g m).continuous.comp (fermionicAnnihilationH h f m).continuous))
      (continuous_id.const_smul (inner ℂ f g))
  · rw [show fermionicCreationH h g (m + 1) ((a : FermionNParticleSpaceAlg h (m + 1)) :
            UniformSpace.Completion (FermionNParticleSpaceAlg h (m + 1)))
          = ((fermionicCreationComponentL h g (m + 1) a : FermionNParticleSpaceAlg h (m + 2)) :
              UniformSpace.Completion (FermionNParticleSpaceAlg h (m + 2)))
        from (fermionicCreationComponentL h g (m + 1)).completion_apply_coe a,
        show fermionicAnnihilationH h f (m + 1)
            ((fermionicCreationComponentL h g (m + 1) a : FermionNParticleSpaceAlg h (m + 2)) :
              UniformSpace.Completion (FermionNParticleSpaceAlg h (m + 2)))
          = ((fermionicAnnihilationComponentL h f (m + 1)
              (fermionicCreationComponentL h g (m + 1) a) :
              FermionNParticleSpaceAlg h (m + 1)) :
              UniformSpace.Completion (FermionNParticleSpaceAlg h (m + 1)))
        from (fermionicAnnihilationComponentL h f (m + 1)).completion_apply_coe
          (fermionicCreationComponentL h g (m + 1) a),
        show fermionicAnnihilationH h f m ((a : FermionNParticleSpaceAlg h (m + 1)) :
              UniformSpace.Completion (FermionNParticleSpaceAlg h (m + 1)))
          = ((fermionicAnnihilationComponentL h f m a : FermionNParticleSpaceAlg h m) :
              UniformSpace.Completion (FermionNParticleSpaceAlg h m))
        from (fermionicAnnihilationComponentL h f m).completion_apply_coe a,
        show fermionicCreationH h g m
            ((fermionicAnnihilationComponentL h f m a : FermionNParticleSpaceAlg h m) :
              UniformSpace.Completion (FermionNParticleSpaceAlg h m))
          = ((fermionicCreationComponentL h g m (fermionicAnnihilationComponentL h f m a) :
              FermionNParticleSpaceAlg h (m + 1)) :
              UniformSpace.Completion (FermionNParticleSpaceAlg h (m + 1)))
        from (fermionicCreationComponentL h g m).completion_apply_coe
          (fermionicAnnihilationComponentL h f m a)]
    erw [← UniformSpace.Completion.coe_add
          (fermionicAnnihilationComponentL h f (m + 1) (fermionicCreationComponentL h g (m + 1) a))
          (fermionicCreationComponentL h g m (fermionicAnnihilationComponentL h f m a))]
    rw [show fermionicAnnihilationComponentL h f (m + 1) (fermionicCreationComponentL h g (m + 1) a)
          + fermionicCreationComponentL h g m (fermionicAnnihilationComponentL h f m a)
          = (inner (𝕜 := ℂ) f g : ℂ) • a from car_sectorAlg_succ h f g m a]
    exact UniformSpace.Completion.coe_smul (inner (𝕜 := ℂ) f g) a

set_option backward.isDefEq.respectTransparency false in
theorem car (f g : h) (Ψ : FermiFockSpace h) :
    annihilation h f (creation h g Ψ) +
    creation h g (annihilation h f Ψ) =
    (inner (𝕜 := ℂ) f g : ℂ) • Ψ := by
  have hcre_mem := fermi_creation_memℓp h g Ψ
  have hcre_eq : creation h g Ψ = ⟨fun n => match n with
      | 0 => (0 : FermionNParticleSpace h 0)
      | k + 1 => fermionicCreationH h g k (Ψ.1 k), hcre_mem⟩ := by
    simp only [creation]; rw [dif_pos hcre_mem]
  have hcre_valS : ∀ k, (creation h g Ψ).1 (k + 1) = fermionicCreationH h g k (Ψ.1 k) :=
    fun k => by rw [hcre_eq]
  have hann_mem := fermi_annihilation_memℓp h f Ψ
  have hann_eq : annihilation h f Ψ
      = ⟨fun n => fermionicAnnihilationH h f n (Ψ.1 (n + 1)), hann_mem⟩ := by
    simp only [annihilation]; rw [dif_pos hann_mem]
  have hann_valS : ∀ n, (annihilation h f Ψ).1 n = fermionicAnnihilationH h f n (Ψ.1 (n + 1)) :=
    fun n => by rw [hann_eq]
  have houter_a_mem := fermi_annihilation_memℓp h f (creation h g Ψ)
  have houter_a_eq : annihilation h f (creation h g Ψ)
      = ⟨fun n => fermionicAnnihilationH h f n ((creation h g Ψ).1 (n + 1)), houter_a_mem⟩ := by
    simp only [annihilation]; rw [dif_pos houter_a_mem]
  have houter_c_mem := fermi_creation_memℓp h g (annihilation h f Ψ)
  have houter_c_eq : creation h g (annihilation h f Ψ) = ⟨fun n => match n with
      | 0 => (0 : FermionNParticleSpace h 0)
      | k + 1 => fermionicCreationH h g k ((annihilation h f Ψ).1 k), houter_c_mem⟩ := by
    simp only [creation]; rw [dif_pos houter_c_mem]
  apply lp.ext
  funext n
  show (annihilation h f (creation h g Ψ)).1 n + (creation h g (annihilation h f Ψ)).1 n
      = (inner (𝕜 := ℂ) f g : ℂ) • Ψ.1 n
  rw [houter_a_eq, houter_c_eq]
  match n with
  | 0 =>
    show fermionicAnnihilationH h f 0 ((creation h g Ψ).1 (0 + 1))
        + (0 : FermionNParticleSpace h 0)
        = (inner (𝕜 := ℂ) f g : ℂ) • Ψ.1 0
    rw [add_zero, hcre_valS 0]
    exact car_sectorH_zero h f g (Ψ.1 0)
  | k + 1 =>
    show fermionicAnnihilationH h f (k + 1) ((creation h g Ψ).1 (k + 1 + 1))
        + fermionicCreationH h g k ((annihilation h f Ψ).1 k)
        = (inner (𝕜 := ℂ) f g : ℂ) • Ψ.1 (k + 1)
    rw [hcre_valS (k + 1), hann_valS k]
    exact car_sectorH_succ h f g k (Ψ.1 (k + 1))

open Classical in
set_option backward.isDefEq.respectTransparency false in
private lemma creation_component_eq (f : h) (Φ : FermiFockSpace h) (n : ℕ) :
    (creation h f Φ).1 n =
    if _h_mem : Memℓp (fun n => match n with
      | 0 => (0 : FermionNParticleSpace h 0)
      | n + 1 => fermionicCreationH h f n (Φ.1 n)) 2 then
      (match n with
      | 0 => (0 : FermionNParticleSpace h 0)
      | n + 1 => fermionicCreationH h f n (Φ.1 n))
    else (0 : (lp (fun n => FermionNParticleSpace h n) 2)).1 n := by
  simp only [creation]
  split <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem pauli_exclusion (f : h) (Ψ : FermiFockSpace h) :
    creation h f (creation h f Ψ) = 0 := by
  suffices h_comp : ∀ n, (creation h f (creation h f Ψ)).1 n = 0 by
    apply lp.ext; funext m
    change (creation h f (creation h f Ψ)).1 m = (0 : FermiFockSpace h).1 m
    rw [h_comp m]
    rfl
  intro n
  have key : ∀ (Φ : FermiFockSpace h) (n : ℕ),
      (creation h f Φ).1 (n + 1) = 0 ∨
      (creation h f Φ).1 (n + 1) = fermionicCreationH h f n (Φ.1 n) := by
    intro Φ m
    simp only [creation]
    split
    · right; rfl
    · left; rfl
  have h_zero : ∀ (Φ : FermiFockSpace h), (creation h f Φ).1 0 = 0 := by
    intro Φ; simp only [creation]; split <;> rfl
  have alg_pauli_comp : ∀ (n : ℕ) (x : FermionNParticleSpaceAlg h n),
      fermionicCreationComponent h f (n + 1)
        (fermionicCreationComponent h f n x) = 0 := by
    intro k x
    apply Subtype.ext
    simp only [fermionicCreationComponent, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
    rfl
  have H_pauli : ∀ (n : ℕ) (y : FermionNParticleSpace h n),
      fermionicCreationH h f (n + 1)
        (fermionicCreationH h f n y) = 0 := by
    intro k y
    have h_continuous : Continuous (fun y : FermionNParticleSpace h k =>
        fermionicCreationH h f (k + 1) (fermionicCreationH h f k y)) :=
      (fermionicCreationH h f (k + 1)).continuous.comp
        (fermionicCreationH h f k).continuous
    refine UniformSpace.Completion.induction_on (p := fun y =>
        fermionicCreationH h f (k + 1) (fermionicCreationH h f k y) = 0) y ?_ ?_
    ·
      exact isClosed_eq h_continuous continuous_const
    ·
      intro x
      rw [show fermionicCreationH h f k
              ((x : FermionNParticleSpaceAlg h k) :
                UniformSpace.Completion (FermionNParticleSpaceAlg h k))
          = ((fermionicCreationComponentL h f k x : FermionNParticleSpaceAlg h (k + 1)) :
              UniformSpace.Completion (FermionNParticleSpaceAlg h (k + 1))) from
        (fermionicCreationComponentL h f k).completion_apply_coe x]
      rw [show fermionicCreationH h f (k + 1)
              ((fermionicCreationComponentL h f k x : FermionNParticleSpaceAlg h (k + 1)) :
                UniformSpace.Completion (FermionNParticleSpaceAlg h (k + 1)))
          = ((fermionicCreationComponentL h f (k + 1)
              (fermionicCreationComponentL h f k x) : FermionNParticleSpaceAlg h (k + 2)) :
              UniformSpace.Completion (FermionNParticleSpaceAlg h (k + 2))) from
        (fermionicCreationComponentL h f (k + 1)).completion_apply_coe
          (fermionicCreationComponentL h f k x)]
      have h_alg : fermionicCreationComponentL h f (k + 1)
            (fermionicCreationComponentL h f k x) = 0 := by
        change fermionicCreationComponent h f (k + 1)
          (fermionicCreationComponent h f k x) = 0
        exact alg_pauli_comp k x
      rw [h_alg]
      exact UniformSpace.Completion.coe_zero
  match n with
  | 0 => exact h_zero _
  | 1 =>
    rcases key (creation h f Ψ) 0 with h1 | h1
    · exact h1
    · rw [h1, h_zero]; exact map_zero _
  | n + 2 =>
    rcases key (creation h f Ψ) (n + 1) with h1 | h1
    · exact h1
    · rw [h1]
      rcases key Ψ n with h2 | h2
      · rw [h2]; exact map_zero _
      · rw [h2]; exact H_pauli n (Ψ.1 n)

set_option backward.isDefEq.respectTransparency false in
theorem annihilation_sq (f : h) (Ψ : FermiFockSpace h) :
    annihilation h f (annihilation h f Ψ) = 0 := by
  suffices h_comp : ∀ n, (annihilation h f (annihilation h f Ψ)).1 n = 0 by
    apply lp.ext; funext m
    change (annihilation h f (annihilation h f Ψ)).1 m = (0 : FermiFockSpace h).1 m
    rw [h_comp m]; rfl
  intro n
  have key : ∀ (Φ : FermiFockSpace h) (k : ℕ),
      (annihilation h f Φ).1 k = 0 ∨
      (annihilation h f Φ).1 k = fermionicAnnihilationH h f k (Φ.1 (k + 1)) := by
    intro Φ k
    simp only [annihilation]
    split
    · right; rfl
    · left; rfl
  have alg_ann_sq_comp : ∀ (n : ℕ) (x : FermionNParticleSpaceAlg h (n + 2)),
      fermionicAnnihilationComponent h f n
        (fermionicAnnihilationComponent h f (n + 1) x) = 0 := by
    intro k x
    apply Subtype.ext
    simp only [fermionicAnnihilationComponent, LinearMap.coe_mk, AddHom.coe_mk]
    change CliffordAlgebra.contractLeft ((innerSL ℂ f).toLinearMap)
      (CliffordAlgebra.contractLeft ((innerSL ℂ f).toLinearMap) _) = _
    rw [CliffordAlgebra.contractLeft_contractLeft]
    rfl
  have H_ann_sq : ∀ (n : ℕ) (y : FermionNParticleSpace h (n + 2)),
      fermionicAnnihilationH h f n
        (fermionicAnnihilationH h f (n + 1) y) = 0 := by
    intro k y
    have h_continuous : Continuous (fun y : FermionNParticleSpace h (k + 2) =>
        fermionicAnnihilationH h f k (fermionicAnnihilationH h f (k + 1) y)) :=
      (fermionicAnnihilationH h f k).continuous.comp
        (fermionicAnnihilationH h f (k + 1)).continuous
    refine UniformSpace.Completion.induction_on (p := fun y =>
        fermionicAnnihilationH h f k (fermionicAnnihilationH h f (k + 1) y) = 0) y ?_ ?_
    · exact isClosed_eq h_continuous continuous_const
    · intro x
      rw [show fermionicAnnihilationH h f (k + 1)
              ((x : FermionNParticleSpaceAlg h (k + 2)) :
                UniformSpace.Completion (FermionNParticleSpaceAlg h (k + 2)))
          = ((fermionicAnnihilationComponentL h f (k + 1) x :
                FermionNParticleSpaceAlg h (k + 1)) :
              UniformSpace.Completion (FermionNParticleSpaceAlg h (k + 1))) from
        (fermionicAnnihilationComponentL h f (k + 1)).completion_apply_coe x]
      rw [show fermionicAnnihilationH h f k
              ((fermionicAnnihilationComponentL h f (k + 1) x :
                  FermionNParticleSpaceAlg h (k + 1)) :
                UniformSpace.Completion (FermionNParticleSpaceAlg h (k + 1)))
          = ((fermionicAnnihilationComponentL h f k
              (fermionicAnnihilationComponentL h f (k + 1) x) :
                FermionNParticleSpaceAlg h k) :
              UniformSpace.Completion (FermionNParticleSpaceAlg h k)) from
        (fermionicAnnihilationComponentL h f k).completion_apply_coe
          (fermionicAnnihilationComponentL h f (k + 1) x)]
      have h_alg : fermionicAnnihilationComponentL h f k
            (fermionicAnnihilationComponentL h f (k + 1) x) = 0 := by
        change fermionicAnnihilationComponent h f k
          (fermionicAnnihilationComponent h f (k + 1) x) = 0
        exact alg_ann_sq_comp k x
      rw [h_alg]
      exact UniformSpace.Completion.coe_zero
  rcases key (annihilation h f Ψ) n with h1 | h1
  · exact h1
  · rw [h1]
    rcases key Ψ (n + 1) with h2 | h2
    · rw [h2]; exact map_zero _
    · rw [h2]; exact H_ann_sq n (Ψ.1 (n + 2))

end FermiFockSpace

end PhysProof

namespace PhysProof
assert_no_sorry FermiFockSpace.ι_mul_mem_exteriorPower
assert_no_sorry FermiFockSpace.pauli_exclusion
assert_no_sorry FermiFockSpace.contractLeft_mem_exteriorPower
assert_no_sorry BoseFockSpace.annihilationOnPiTensor_respects
assert_no_sorry FermiFockSpace.car_sector_level
assert_no_sorry FermiFockSpace.car_sector_graded
assert_no_sorry BoseFockSpace.vacuum_norm
assert_no_sorry bosonSym_re_inner_nonneg
assert_no_sorry BoseFockSpace.annihilationComponent_adjoint
assert_no_sorry BoseFockSpace.creation_adjoint
assert_no_sorry FermiFockSpace.car
assert_no_sorry BoseFockSpace.ccr
assert_no_sorry permSum_cons_laplace
assert_pure_kernel permSum_cons_laplace
assert_no_sorry bosonGramPerm_cons_laplace
assert_pure_kernel bosonGramPerm_cons_laplace
assert_no_sorry fermionDualMapExt
assert_pure_kernel fermionDualMapExt
assert_no_sorry fermionDualMapExt_ιMulti
assert_pure_kernel fermionDualMapExt_ιMulti
assert_no_sorry fermionDualMapExt_add
assert_pure_kernel fermionDualMapExt_add
assert_no_sorry fermionDualMapExt_smul
assert_pure_kernel fermionDualMapExt_smul
assert_pure_kernel BoseFockSpace.creation_adjoint
assert_pure_kernel BoseFockSpace.ccr
assert_pure_kernel FermiFockSpace.car
assert_pure_kernel FermiFockSpace.pauli_exclusion
assert_no_sorry BoseFockSpace.vacuum_hasFiniteParticles
assert_pure_kernel BoseFockSpace.vacuum_hasFiniteParticles
assert_no_sorry BoseFockSpace.creation_preserve_finiteParticles
assert_pure_kernel BoseFockSpace.creation_preserve_finiteParticles
assert_no_sorry BoseFockSpace.annihilation_preserve_finiteParticles
assert_pure_kernel BoseFockSpace.annihilation_preserve_finiteParticles
assert_no_sorry BoseFockSpace.segalField_preserve_finiteParticles
assert_pure_kernel BoseFockSpace.segalField_preserve_finiteParticles
assert_no_sorry BoseFockSpace.creation_zero_left
assert_pure_kernel BoseFockSpace.creation_zero_left
assert_no_sorry BoseFockSpace.creation_add_left
assert_pure_kernel BoseFockSpace.creation_add_left
assert_no_sorry BoseFockSpace.creation_smul_left
assert_pure_kernel BoseFockSpace.creation_smul_left
assert_no_sorry BoseFockSpace.creation_neg_left
assert_pure_kernel BoseFockSpace.creation_neg_left
assert_no_sorry BoseFockSpace.annihilation_zero_left
assert_pure_kernel BoseFockSpace.annihilation_zero_left
assert_no_sorry BoseFockSpace.annihilation_add_left
assert_pure_kernel BoseFockSpace.annihilation_add_left
assert_no_sorry BoseFockSpace.annihilation_smul_left
assert_pure_kernel BoseFockSpace.annihilation_smul_left
assert_no_sorry BoseFockSpace.annihilation_neg_left
assert_pure_kernel BoseFockSpace.annihilation_neg_left
assert_no_sorry BoseFockSpace.segalField_zero
assert_pure_kernel BoseFockSpace.segalField_zero
assert_no_sorry BoseFockSpace.segalField_neg
assert_pure_kernel BoseFockSpace.segalField_neg
assert_no_sorry BoseFockSpace.segalField_add_left
assert_pure_kernel BoseFockSpace.segalField_add_left
assert_no_sorry BoseFockSpace.segalField_smul_real
assert_pure_kernel BoseFockSpace.segalField_smul_real
assert_no_sorry BoseFockSpace.segalField_map_zero
assert_pure_kernel BoseFockSpace.segalField_map_zero
assert_no_sorry BoseFockSpace.segalField_map_add
assert_pure_kernel BoseFockSpace.segalField_map_add
assert_no_sorry BoseFockSpace.segalField_map_smul
assert_pure_kernel BoseFockSpace.segalField_map_smul
assert_no_sorry BoseFockSpace.segalField_map_neg
assert_pure_kernel BoseFockSpace.segalField_map_neg
assert_no_sorry BoseFockSpace.segalField_map_sub
assert_pure_kernel BoseFockSpace.segalField_map_sub
assert_no_sorry BoseFockSpace.segalField_symmetric
assert_pure_kernel BoseFockSpace.segalField_symmetric
assert_no_sorry BoseFockSpace.annihilation_vacuum
assert_pure_kernel BoseFockSpace.annihilation_vacuum
assert_no_sorry BoseFockSpace.segalField_vacuum_vev_zero
assert_pure_kernel BoseFockSpace.segalField_vacuum_vev_zero
assert_no_sorry BoseFockSpace.segalField_twoPoint_vacuum
assert_pure_kernel BoseFockSpace.segalField_twoPoint_vacuum
assert_no_sorry BoseFockSpace.segalField_vacuum_inner_eq
assert_pure_kernel BoseFockSpace.segalField_vacuum_inner_eq
assert_no_sorry BoseFockSpace.segalField_vacuum_norm_sq
assert_pure_kernel BoseFockSpace.segalField_vacuum_norm_sq
assert_no_sorry BoseFockSpace.segalField_vacuum_norm
assert_pure_kernel BoseFockSpace.segalField_vacuum_norm
assert_no_sorry BoseFockSpace.creation_comm
assert_pure_kernel BoseFockSpace.creation_comm
assert_no_sorry BoseFockSpace.annihilation_comm
assert_pure_kernel BoseFockSpace.annihilation_comm
assert_no_sorry BoseFockSpace.segalField_commutator
assert_pure_kernel BoseFockSpace.segalField_commutator
assert_no_sorry BoseFockSpace.segalField_comm_of_inner_eq
assert_pure_kernel BoseFockSpace.segalField_comm_of_inner_eq
assert_no_sorry BoseFockSpace.segalField_noncomm_of_inner_ne
assert_pure_kernel BoseFockSpace.segalField_noncomm_of_inner_ne
assert_no_sorry BoseFockSpace.segalField_noncomm_I_smul
assert_pure_kernel BoseFockSpace.segalField_noncomm_I_smul
assert_no_sorry BoseFockSpace.conjugateMomentum_eq_segalField_I_smul
assert_pure_kernel BoseFockSpace.conjugateMomentum_eq_segalField_I_smul
assert_no_sorry BoseFockSpace.conjugateMomentum_preserve_finiteParticles
assert_pure_kernel BoseFockSpace.conjugateMomentum_preserve_finiteParticles
assert_no_sorry BoseFockSpace.conjugateMomentum_symmetric
assert_pure_kernel BoseFockSpace.conjugateMomentum_symmetric
assert_no_sorry BoseFockSpace.segalField_conjugateMomentum_commutator
assert_pure_kernel BoseFockSpace.segalField_conjugateMomentum_commutator
end PhysProof

namespace PhysProof.BoseFockSpace

theorem inner_pureTensor (h : Type*) [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h] (n : ℕ) (v w : Fin n → h) :
    inner ℂ (pureTensor h n v) (pureTensor h n w) =
      ∑ σ : Equiv.Perm (Fin n), ∏ i, inner ℂ (v i) (w (σ i)) := by
  change inner ℂ
    (UniformSpace.Completion.coe' (α := BosonNParticleSpaceAlg h n)
      (SymmetricPower.tprod ℂ v))
    (UniformSpace.Completion.coe' (α := BosonNParticleSpaceAlg h n)
      (SymmetricPower.tprod ℂ w)) = _
  exact (UniformSpace.Completion.inner_coe (𝕜 := ℂ) (E := BosonNParticleSpaceAlg h n)
    (SymmetricPower.tprod ℂ v) (SymmetricPower.tprod ℂ w)).trans
      ((BosonNParticleSpaceAlg.inner_eq h n _ _).trans
        (bosonSectorInner_tprod_tprod h n v w))

assert_pure_kernel inner_pureTensor
end PhysProof.BoseFockSpace
