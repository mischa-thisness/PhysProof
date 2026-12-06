import PhysProof.Analysis.UnboundedOperator.DiagonalMassGap
import PhysProof.Analysis.UnboundedOperator.AntiunitaryFunctionalCalculus
import PhysProof.Analysis.UnboundedOperator.DiagonalEigenstatesOnHilbertBasis
import Mathlib.Util.AssertNoSorry

/-! CPT Ladder Worked in the Diagonal Model (DiagonalCPTInstance) — Proves, in the diagonal model, the missing rung of the CPT mass-gap ladder: an antiunitary involution Θ commuting. -/

open scoped ENNReal
open Filter Function

namespace PhysProof

namespace UnboundedOperator

variable {ι : Type*} [Nonempty ι] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable def coordCLM (b : HilbertBasis ι ℂ H) (i : ι) : H →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x => (b.repr x : ∀ _ : ι, ℂ) i
      map_add' := fun x y => by
        rw [map_add]
        rfl
      map_smul' := fun a x => by
        rw [map_smul]
        rfl }
    1 (fun x => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      calc ‖(b.repr x : ∀ _ : ι, ℂ) i‖
          ≤ ‖b.repr x‖ := lp.norm_apply_le_norm (by norm_num) (b.repr x) i
        _ = ‖x‖ := b.repr.norm_map x)

@[simp] lemma coordCLM_apply (b : HilbertBasis ι ℂ H) (i : ι) (x : H) :
    coordCLM b i x = (b.repr x : ∀ _ : ι, ℂ) i := rfl

section Theta

variable (Θ : AntiunitaryInvolution H) (b : HilbertBasis ι ℂ H)
  (lam : ι → ℝ) (M : ℝ) (hM : ∀ i, ‖((lam i : ℝ) : ℂ)‖ ≤ M)

lemma repr_theta_matrix_eigen
    (hcomm : ∀ x, Θ.toFun (diagOnBasis b (fun i => (lam i : ℂ)) M hM x)
      = diagOnBasis b (fun i => (lam i : ℂ)) M hM (Θ.toFun x))
    {i j : ι} (hne : lam i ≠ lam j) :
    (b.repr (Θ.toFun (b j)) : ∀ _ : ι, ℂ) i = 0 := by
  have h := hcomm (b j)
  rw [diagOnBasis_apply_basis, Θ.map_smulc] at h
  have hstar : starRingEnd ℂ ((lam j : ℝ) : ℂ) = ((lam j : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  rw [hstar] at h
  have hcoord := congrArg (fun y => (b.repr y : ∀ _ : ι, ℂ) i) h
  simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    diagOnBasis_repr_apply] at hcoord
  have hfactor : (((lam j : ℝ) : ℂ) - ((lam i : ℝ) : ℂ))
      * (b.repr (Θ.toFun (b j)) : ∀ _ : ι, ℂ) i = 0 := by
    rw [sub_mul, hcoord, sub_self]
  rcases mul_eq_zero.mp hfactor with hz | hz
  · exfalso
    apply hne
    have := sub_eq_zero.mp hz
    exact_mod_cast this.symm
  · exact hz

lemma repr_theta_apply (x : H) (i : ι) :
    (b.repr (Θ.toFun x) : ∀ _ : ι, ℂ) i
      = ∑' j, starRingEnd ℂ ((b.repr x : ∀ _ : ι, ℂ) j)
          * (b.repr (Θ.toFun (b j)) : ∀ _ : ι, ℂ) i := by
  have hx := b.hasSum_repr x
  have hθ : HasSum
      (fun j => starRingEnd ℂ ((b.repr x : ∀ _ : ι, ℂ) j) • Θ.toFun (b j))
      (Θ.toFun x) := by
    have hmap := hx.map Θ.addHom Θ.continuous
    have heq : (Θ.addHom ∘ fun j => (b.repr x : ∀ _ : ι, ℂ) j • b j)
        = fun j => starRingEnd ℂ ((b.repr x : ∀ _ : ι, ℂ) j) • Θ.toFun (b j) := by
      funext j
      simp only [Function.comp_apply, AntiunitaryInvolution.addHom_apply]
      exact Θ.map_smulc _ _
    rwa [heq] at hmap
  have hcoord := hθ.map (coordCLM b i) (coordCLM b i).continuous
  have heq2 : ((coordCLM b i) ∘ fun j =>
      starRingEnd ℂ ((b.repr x : ∀ _ : ι, ℂ) j) • Θ.toFun (b j))
      = fun j => starRingEnd ℂ ((b.repr x : ∀ _ : ι, ℂ) j)
          * (b.repr (Θ.toFun (b j)) : ∀ _ : ι, ℂ) i := by
    funext j
    simp [map_smul, smul_eq_mul]
  rw [heq2] at hcoord
  exact (hcoord.tsum_eq).symm

def SuppIn (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (S : Set ℝ) (x : H) : Prop :=
  ∀ i, lam i ∉ S → (b.repr x : ∀ _ : ι, ℂ) i = 0

lemma diagProj_apply_eq_self_iff (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (S : Set ℝ) (x : H) :
    (diagProj b lam S).toClm x = x ↔ SuppIn b lam S x := by
  constructor
  · intro h i hi
    have := congrArg (fun y => (b.repr y : ∀ _ : ι, ℂ) i) h
    simp only [diagProj_repr_apply, indSymbol_apply_notMem hi, zero_mul] at this
    exact this.symm
  · intro h
    refine eq_of_repr_eq b (fun i => ?_)
    rw [diagProj_repr_apply]
    by_cases hi : lam i ∈ S
    · rw [indSymbol_apply_mem hi, one_mul]
    · rw [indSymbol_apply_notMem hi, zero_mul, h i hi]

lemma diagProj_apply_eq_zero_of_suppIn_compl (b : HilbertBasis ι ℂ H)
    (lam : ι → ℝ) (S : Set ℝ) (x : H) (h : SuppIn b lam Sᶜ x) :
    (diagProj b lam S).toClm x = 0 := by
  refine eq_of_repr_eq b (fun i => ?_)
  rw [diagProj_repr_apply, map_zero]
  by_cases hi : lam i ∈ S
  · rw [h i (by simpa using hi), mul_zero]
    rfl
  · rw [indSymbol_apply_notMem hi, zero_mul]
    rfl

lemma suppIn_diagProj_apply (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (S : Set ℝ) (x : H) : SuppIn b lam S ((diagProj b lam S).toClm x) := by
  intro i hi
  rw [diagProj_repr_apply, indSymbol_apply_notMem hi, zero_mul]

lemma suppIn_compl_sub_diagProj (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (S : Set ℝ) (x : H) :
    SuppIn b lam Sᶜ (x - (diagProj b lam S).toClm x) := by
  intro i hi
  have hiS : lam i ∈ S := by simpa using hi
  rw [map_sub]
  simp only [lp.coeFn_sub, Pi.sub_apply, diagProj_repr_apply,
    indSymbol_apply_mem hiS, one_mul, sub_self]

lemma suppIn_theta
    (hcomm : ∀ x, Θ.toFun (diagOnBasis b (fun i => (lam i : ℂ)) M hM x)
      = diagOnBasis b (fun i => (lam i : ℂ)) M hM (Θ.toFun x))
    (S : Set ℝ) (x : H) (hx : SuppIn b lam S x) :
    SuppIn b lam S (Θ.toFun x) := by
  intro i hi
  rw [repr_theta_apply Θ b]
  refine (tsum_congr (fun j => ?_)).trans tsum_zero
  by_cases hji : lam j = lam i
  ·
    rw [hx j (hji ▸ hi), map_zero, zero_mul]
  ·
    rw [repr_theta_matrix_eigen Θ b lam M hM hcomm (fun h => hji h.symm),
      mul_zero]

theorem diagProj_comm_of_operator_comm
    (hcomm : ∀ x, Θ.toFun (diagOnBasis b (fun i => (lam i : ℂ)) M hM x)
      = diagOnBasis b (fun i => (lam i : ℂ)) M hM (Θ.toFun x))
    (S : Set ℝ) (x : H) :
    Θ.toFun ((diagProj b lam S).toClm x)
      = (diagProj b lam S).toClm (Θ.toFun x) := by
  set u := (diagProj b lam S).toClm x with hu
  set v := x - u with hv
  have hxdecomp : x = u + v := by rw [hv]; abel
  have hu_supp : SuppIn b lam S u := suppIn_diagProj_apply b lam S x
  have hv_supp : SuppIn b lam Sᶜ v := suppIn_compl_sub_diagProj b lam S x
  have hΘu : SuppIn b lam S (Θ.toFun u) :=
    suppIn_theta Θ b lam M hM hcomm S u hu_supp
  have hΘv : SuppIn b lam Sᶜ (Θ.toFun v) :=
    suppIn_theta Θ b lam M hM hcomm Sᶜ v hv_supp
  calc Θ.toFun u
      = (diagProj b lam S).toClm (Θ.toFun u) :=
        ((diagProj_apply_eq_self_iff b lam S _).mpr hΘu).symm
    _ = (diagProj b lam S).toClm (Θ.toFun u)
          + (diagProj b lam S).toClm (Θ.toFun v) := by
        rw [diagProj_apply_eq_zero_of_suppIn_compl b lam S _ hΘv, add_zero]
    _ = (diagProj b lam S).toClm (Θ.toFun u + Θ.toFun v) := by
        rw [map_add]
    _ = (diagProj b lam S).toClm (Θ.toFun x) := by
        rw [← Θ.map_add, ← hxdecomp]

theorem diagPVM_conj_fixed_of_operator_comm
    (hcomm : ∀ x, Θ.toFun (diagOnBasis b (fun i => (lam i : ℂ)) M hM x)
      = diagOnBasis b (fun i => (lam i : ℂ)) M hM (Θ.toFun x))
    (S : Set ℝ) :
    Θ.conjProj ((diagPVM b lam).proj S) = (diagPVM b lam).proj S := by
  have := (Θ.conjPVM_fixed_iff_commutes (diagPVM b lam)).mpr
    (fun S x => diagProj_comm_of_operator_comm Θ b lam M hM hcomm S x)
  exact this S

theorem diag_window_stability
    (hcomm : ∀ x, Θ.toFun (diagOnBasis b (fun i => (lam i : ℂ)) M hM x)
      = diagOnBasis b (fun i => (lam i : ℂ)) M hM (Θ.toFun x))
    (Δ ε : ℝ) (v : H)
    (hv : (diagProj b lam (Set.Icc Δ (Δ + ε))).toClm v = v) :
    ‖Θ.toFun v‖ = ‖v‖ ∧
    (diagProj b lam (Set.Icc Δ (Δ + ε))).toClm (Θ.toFun v) = Θ.toFun v :=
  ⟨Θ.norm_map v, by
    rw [← diagProj_comm_of_operator_comm Θ b lam M hM hcomm _ v, hv]⟩

end Theta

end UnboundedOperator

end PhysProof

namespace PhysProof
assert_no_sorry UnboundedOperator.repr_theta_matrix_eigen
assert_no_sorry UnboundedOperator.repr_theta_apply
assert_no_sorry UnboundedOperator.suppIn_theta
assert_no_sorry UnboundedOperator.diagProj_comm_of_operator_comm
assert_no_sorry UnboundedOperator.diagPVM_conj_fixed_of_operator_comm
assert_no_sorry UnboundedOperator.diag_window_stability
end PhysProof
