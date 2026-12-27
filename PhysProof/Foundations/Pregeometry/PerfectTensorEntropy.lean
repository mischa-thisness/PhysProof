import PhysProof.Foundations.Pregeometry.TensorNetwork
import PhysProof.Util.AssertPureKernel

/-! Perfect Tensor Entropy — Every leg cut from a perfect tensor adds exactly the log of its dimension, up to half of the legs. For a whole network with equal bonds this is only an upper bound. -/

namespace PhysProof.Pregeometry

open PhysProof.ThirdParty.DeepMind.HaPPYPerfectTensor
open scoped Matrix

noncomputable def tensorKet {n : ℕ} {d : Fin n → ℕ}
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) (hI : ‖I‖ = 1) :
    Ket (∀ i : Fin n, Fin (d i + 1)) :=
  ⟨I.ofLp, by rw [← EuclideanSpace.norm_sq_eq, hI, one_pow]⟩

theorem _root_.PhysProof.ThirdParty.DeepMind.HaPPYPerfectTensor.IsPerfectTensor.smul {n : ℕ}
    {d : Fin n → ℕ} {I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))} (hP : IsPerfectTensor I)
    (c : ℂ) : IsPerfectTensor (c • I) := by
  intro A hA
  obtain ⟨l, hl⟩ := hP A hA
  refine ⟨‖c‖ ^ 2 * l, (bipartitionOp_adjoint_comp_eq_smul_iff A _ _).2 ?_⟩
  have h : bipartitionMatrix A (c • I) = c • bipartitionMatrix A I := by
    ext b a
    simp
  rw [h, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    (bipartitionOp_adjoint_comp_eq_smul_iff A I _).1 hl, smul_smul, smul_smul,
    Complex.star_def, Complex.conj_mul']
  push_cast
  rfl

theorem perfectTensor_subsystemMState {n : ℕ} {d : Fin n → ℕ}
    {I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))} (hP : IsPerfectTensor I)
    (hI : ‖I‖ = 1) {A : Finset (Fin n)} (hA : 2 * A.card ≤ n) :
    subsystemMState (tensorKet I hI) A = MState.uniform := by
  obtain ⟨l, hl⟩ := hP A hA
  have hmat := (bipartitionOp_adjoint_comp_eq_smul_iff A I (l : ℂ)).mp hl
  have hnorm := norm_sq_eq_scale_mul_dim_of_bipartitionOp A hl
  have hcard : (Fintype.card (∀ i : A, Fin (d i.1 + 1)) : ℝ) = ∏ i ∈ A, ((d i : ℝ) + 1) := by
    rw [Fintype.card_pi, ← A.prod_coe_sort]
    simp
  rw [hI, one_pow, ← hcard] at hnorm
  have hl' : l = (Fintype.card (∀ i : A, Fin (d i.1 + 1)) : ℝ)⁻¹ :=
    eq_inv_of_mul_eq_one_left hnorm.symm
  apply MState.ext_m
  ext x y
  have h := congrFun (congrFun hmat y) x
  rw [Matrix.mul_apply] at h
  change (∑ z : (∀ i : { i : Fin n // i ∉ A }, Fin (d i.1 + 1)),
      I.ofLp (siteSplitEquiv (fun i => Fin (d i + 1)) A (x, z)) *
        star (I.ofLp (siteSplitEquiv (fun i => Fin (d i + 1)) A (y, z)))) = _
  have h2 : (∑ z : (∀ i : { i : Fin n // i ∉ A }, Fin (d i.1 + 1)),
      I.ofLp (siteSplitEquiv (fun i => Fin (d i + 1)) A (x, z)) *
        star (I.ofLp (siteSplitEquiv (fun i => Fin (d i + 1)) A (y, z)))) =
      ((l : ℂ) • (1 : Matrix (∀ i : A, Fin (d i.1 + 1)) _ ℂ)) y x := by
    rw [← h]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.conjTranspose_apply, mul_comm]
    rfl
  rw [h2, hl']
  by_cases hxy : x = y
  · subst hxy
    simp [MState.uniform, MState.coe_ofClassical, MState.m, HermitianMat.diagonal_mat,
      ProbDistribution.uniform, ProbDistribution.mk'_coe]
  · simp [MState.uniform, MState.coe_ofClassical, MState.m, HermitianMat.diagonal_mat,
      hxy, Ne.symm hxy]

theorem perfectTensor_subsystemEntropy {n : ℕ} {d : Fin n → ℕ}
    {I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))} (hP : IsPerfectTensor I)
    (hI : ‖I‖ = 1) {A : Finset (Fin n)} (hA : 2 * A.card ≤ n) :
    subsystemEntropy (tensorKet I hI) A = ∑ i ∈ A, Real.log ((d i : ℝ) + 1) := by
  unfold subsystemEntropy
  rw [perfectTensor_subsystemMState hP hI hA, (Sᵥₙ_uniform_eq_log_card _).2,
    Fintype.card_pi, ← Real.log_prod (fun i _ => by positivity), ← A.prod_coe_sort]
  simp

theorem subsystemEntropy_compl {I : Type*} [Fintype I] [DecidableEq I]
    {d : I → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (ψ : Ket (∀ i, d i)) (A : Finset I) :
    subsystemEntropy ψ Aᶜ = subsystemEntropy ψ A := by
  let eIn : (∀ i : A, d i.1) ≃ (∀ i : { i : I // i ∉ Aᶜ }, d i.1) :=
    { toFun := fun f i => f ⟨i.1, by simpa using i.2⟩
      invFun := fun f i => f ⟨i.1, by simp [i.2]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eOut : (∀ i : { i : I // i ∉ A }, d i.1) ≃ (∀ i : (Aᶜ : Finset I), d i.1) :=
    { toFun := fun f i => f ⟨i.1, Finset.mem_compl.1 i.2⟩
      invFun := fun f i => f ⟨i.1, Finset.mem_compl.2 i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hglue : ∀ (x : ∀ i : A, d i.1) (y : ∀ i : { i : I // i ∉ A }, d i.1),
      siteSplitEquiv d Aᶜ (eOut y, eIn x) = siteSplitEquiv d A (x, y) := by
    intro x y
    funext i
    by_cases hi : i ∈ A <;> simp [siteSplitEquiv, eIn, eOut, hi]
  have hrel : (subsystemMState ψ Aᶜ).relabel eOut =
      (MState.pure (relabelKet (siteSplitEquiv d A) ψ)).traceLeft := by
    apply MState.ext_m
    ext y₁ y₂
    change (∑ x : (∀ i : { i : I // i ∉ Aᶜ }, d i.1),
        ψ (siteSplitEquiv d Aᶜ (eOut y₁, x)) * star (ψ (siteSplitEquiv d Aᶜ (eOut y₂, x)))) =
      ∑ x : (∀ i : A, d i.1),
        ψ (siteSplitEquiv d A (x, y₁)) * star (ψ (siteSplitEquiv d A (x, y₂)))
    rw [← eIn.sum_comp]
    simp only [hglue]
  unfold subsystemEntropy
  rw [← Sᵥₙ_relabel (subsystemMState ψ Aᶜ) eOut, hrel, ← Sᵥₙ_traceRight_eq_traceLeft]
  rfl

theorem perfectTensor_entropy_eq_min_cut {n χ : ℕ}
    {I : EuclideanSpace ℂ (Fin n → Fin (χ + 1))} (hP : IsPerfectTensor (d := fun _ => χ) I)
    (hI : ‖I‖ = 1) (A : Finset (Fin n)) :
    subsystemEntropy (tensorKet (d := fun _ => χ) I hI) A =
      (min A.card Aᶜ.card : ℕ) * Real.log ((χ : ℝ) + 1) := by
  have hcard : A.card + Aᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
  rcases le_total A.card Aᶜ.card with h | h
  · rw [perfectTensor_subsystemEntropy hP hI (by omega), min_eq_left h]
    simp
  · rw [← subsystemEntropy_compl, perfectTensor_subsystemEntropy hP hI (by omega), min_eq_right h]
    simp

theorem HaPPYCode.exists_tensor_entropy (code : HaPPYCode) :
    ∃ ψ : Ket (Fin 6 → Fin code.bondDim), ∀ A : Finset (Fin 6),
      subsystemEntropy ψ A = code.holographicEntropy (min A.card Aᶜ.card) := by
  obtain ⟨-, -, b, hb, hp⟩ := code
  obtain ⟨χ, rfl⟩ : ∃ χ, b = χ + 1 := ⟨b - 1, by omega⟩
  obtain ⟨-, -, I, hI0, hI⟩ := hp
  have hP : IsPerfectTensor (n := 6) (d := fun _ => χ) I := hI
  have hnorm : ‖((‖I‖⁻¹ : ℝ) : ℂ) • I‖ = 1 := by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hI0)]
  refine ⟨tensorKet (d := fun _ => χ) _ hnorm, fun A => ?_⟩
  rw [perfectTensor_entropy_eq_min_cut (hP.smul _) hnorm, HaPPYCode.holographicEntropy]
  push_cast
  rfl

theorem tensorNetwork_entropy_le_card_cut_mul_log {V : Type*} [Fintype V] [DecidableEq V]
    (tn : TensorNetwork V) [DecidableRel tn.graph.Adj]
    {phys : V → Type*} [∀ v, Fintype (phys v)] [∀ v, DecidableEq (phys v)]
    (data : TensorNetworkData tn phys)
    (hnorm : ∑ p : (∀ v : V, phys v), ‖contractAmplitude tn data p‖ ^ 2 = 1)
    {χ : ℕ} (hpos : 0 < χ) (hχ : ∀ v w, tn.graph.Adj v w → tn.bondDim v w = χ)
    (A S : Finset V) (hS : ∀ v, (v ∈ A ↔ v ∈ S) ∨ Fintype.card (phys v) = 1) :
    (0 : ℝ) < χ ∧ subsystemEntropy (contractKet tn data hnorm) A ≤
      (graphEdgeCut tn S).card * Real.log χ := by
  have hprod : ∏ e ∈ graphEdgeCut tn S, (edgeBondDim tn e : ℝ) =
      (χ : ℝ) ^ (graphEdgeCut tn S).card := by
    refine Finset.prod_eq_pow_card fun e he => ?_
    have he' : e ∈ tn.graph.edgeSet := by simpa using (Finset.mem_filter.1 he).1
    induction e with
    | _ v w => exact congrArg Nat.cast (hχ v w he')
  have h := (tensorNetwork_contraction_cut_bound tn data hnorm A S hS).2
  rw [hprod, Real.log_pow] at h
  exact ⟨Nat.cast_pos.2 hpos, h⟩

end PhysProof.Pregeometry

assert_pure_kernel PhysProof.Pregeometry.perfectTensor_subsystemEntropy
assert_pure_kernel PhysProof.Pregeometry.subsystemEntropy_compl
assert_pure_kernel PhysProof.Pregeometry.perfectTensor_entropy_eq_min_cut
assert_pure_kernel PhysProof.Pregeometry.HaPPYCode.exists_tensor_entropy
assert_pure_kernel PhysProof.Pregeometry.tensorNetwork_entropy_le_card_cut_mul_log
