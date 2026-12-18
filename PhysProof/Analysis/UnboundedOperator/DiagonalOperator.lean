import PhysProof.Analysis.UnboundedOperator.AnalyticVector
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Diagonal Operator on ℓ² (DiagonalOperator) — Builds the unbounded diagonal operator D with real eigenvalues λ: ℕ → ℝ on ℓ²(ℕ, ℂ). -/

open scoped ENNReal

namespace PhysProof

namespace UnboundedOperator

abbrev DiagH : Type := lp (fun _ : ℕ => ℂ) 2

def finiteSupp : Submodule ℂ DiagH where
  carrier := { x : DiagH | { i : ℕ | x i ≠ 0 }.Finite }
  zero_mem' := by
    simp only [Set.mem_setOf_eq, lp.coeFn_zero, Pi.zero_apply, ne_eq, not_true_eq_false,
      Set.setOf_false, Set.finite_empty]
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    refine (hx.union hy).subset ?_
    intro k hk
    simp only [lp.coeFn_add, Pi.add_apply, Set.mem_setOf_eq, ne_eq] at hk
    simp only [Set.mem_union, Set.mem_setOf_eq, ne_eq]
    by_contra hcon
    push_neg at hcon
    exact hk (by rw [hcon.1, hcon.2, add_zero])
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    refine hx.subset ?_
    intro k hk
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Set.mem_setOf_eq, ne_eq] at hk
    simp only [Set.mem_setOf_eq, ne_eq]
    intro hxk
    exact hk (by rw [hxk, mul_zero])

@[simp] lemma mem_finiteSupp {x : DiagH} :
    x ∈ finiteSupp ↔ { i : ℕ | x i ≠ 0 }.Finite := Iff.rfl

lemma single_mem_finiteSupp (i : ℕ) (a : ℂ) : lp.single 2 i a ∈ finiteSupp := by
  rw [mem_finiteSupp]
  refine (Set.finite_singleton i).subset ?_
  intro k hk
  simp only [Set.mem_setOf_eq, ne_eq, lp.single_apply, Set.mem_singleton_iff] at hk ⊢
  by_contra hki
  apply hk
  rw [Pi.single_eq_of_ne hki]

lemma finiteSupp_dense : Dense (finiteSupp : Set DiagH) := by
  intro x
  have hsum : HasSum (fun i => lp.single 2 i (x i)) x := lp.hasSum_single (by norm_num) x
  refine mem_closure_of_tendsto hsum ?_
  filter_upwards with s
  simp only [SetLike.mem_coe]
  exact Submodule.sum_mem _ (fun i _ => single_mem_finiteSupp i (x i))

lemma mulMemℓp (coef : ℕ → ℂ) {x : DiagH} (hx : { i : ℕ | x i ≠ 0 }.Finite) :
    Memℓp (fun k => coef k * x k) 2 := by
  refine (memℓp_zero ?_).of_exponent_ge zero_le
  refine hx.subset ?_
  intro k hk
  simp only [ne_eq, Set.mem_setOf_eq] at hk ⊢
  intro hxk
  exact hk (by rw [hxk, mul_zero])

noncomputable def diagScale (coef : ℕ → ℂ) (x : DiagH) (hx : { i : ℕ | x i ≠ 0 }.Finite) : DiagH :=
  ⟨fun k => coef k * x k, mulMemℓp coef hx⟩

@[simp] lemma diagScale_apply (coef : ℕ → ℂ) (x : DiagH)
    (hx : { i : ℕ | x i ≠ 0 }.Finite) (k : ℕ) :
    diagScale coef x hx k = coef k * x k := rfl

noncomputable def diagToFun (lam : ℕ → ℝ) : finiteSupp →ₗ[ℂ] DiagH where
  toFun x := diagScale (fun k => (lam k : ℂ)) x.1 (mem_finiteSupp.mp x.2)
  map_add' x y := by
    apply lp.ext; funext k
    simp only [diagScale_apply, Submodule.coe_add, lp.coeFn_add, Pi.add_apply]
    ring
  map_smul' c x := by
    apply lp.ext; funext k
    simp only [diagScale_apply, SetLike.val_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

noncomputable def diagOp (lam : ℕ → ℝ) : UnboundedOperator DiagH where
  domain := finiteSupp
  domain_dense := finiteSupp_dense
  toFun := diagToFun lam

@[simp] lemma diagOp_toFun_apply (lam : ℕ → ℝ) (x : (diagOp lam).domain) (k : ℕ) :
    ((diagOp lam).toFun x) k = (lam k : ℂ) * (x : DiagH) k := rfl

lemma diagOp_isSymmetric (lam : ℕ → ℝ) : (diagOp lam).IsSymmetric := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr (fun k => ?_)
  simp only [diagOp_toFun_apply, RCLike.inner_apply', map_mul, Complex.conj_ofReal]
  ring

noncomputable def orbitBound (lam : ℕ → ℝ) {x : DiagH}
    (hx : { i : ℕ | x i ≠ 0 }.Finite) : ℝ :=
  1 + ∑ k ∈ hx.toFinset, |lam k|

lemma one_le_orbitBound (lam : ℕ → ℝ) {x : DiagH} (hx : { i : ℕ | x i ≠ 0 }.Finite) :
    1 ≤ orbitBound lam hx := by
  unfold orbitBound
  have : 0 ≤ ∑ k ∈ hx.toFinset, |lam k| := Finset.sum_nonneg (fun k _ => abs_nonneg _)
  linarith

lemma abs_lam_le_orbitBound (lam : ℕ → ℝ) {x : DiagH}
    (hx : { i : ℕ | x i ≠ 0 }.Finite) {k : ℕ} (hk : x k ≠ 0) :
    |lam k| ≤ orbitBound lam hx := by
  unfold orbitBound
  have hmem : k ∈ hx.toFinset := by
    rw [Set.Finite.mem_toFinset]; exact hk
  have hsingle : |lam k| ≤ ∑ j ∈ hx.toFinset, |lam j| :=
    Finset.single_le_sum (f := fun j => |lam j|) (fun j _ => abs_nonneg _) hmem
  linarith

noncomputable def diagOrbit (lam : ℕ → ℝ) (x : DiagH)
    (hx : { i : ℕ | x i ≠ 0 }.Finite) (R : ℝ) (hR : 0 < R) :
    AnalyticOrbit (diagOp lam) x where
  seq n := diagScale (fun k => (lam k : ℂ) ^ n) x hx
  seq_zero := by
    apply lp.ext; funext k
    simp only [diagScale_apply, pow_zero, one_mul]
  seq_in_domain n := by
    rw [diagOp]
    rw [mem_finiteSupp]
    refine hx.subset ?_
    intro k hk
    simp only [diagScale_apply, ne_eq, Set.mem_setOf_eq] at hk
    simp only [Set.mem_setOf_eq, ne_eq]
    intro hxk
    exact hk (by rw [hxk, mul_zero])
  seq_step n := by
    apply lp.ext; funext k
    simp only [diagOp_toFun_apply, diagScale_apply]
    ring
  radius := R
  radius_pos := hR
  series_summable := by
    set M : ℝ := orbitBound lam hx with hMdef
    have hM0 : 0 ≤ M := le_trans zero_le_one (one_le_orbitBound lam hx)
    have hnorm : ∀ n,
        ‖diagScale (fun k => (lam k : ℂ) ^ n) x hx‖ ≤ M ^ n * ‖x‖ := by
      intro n
      calc ‖diagScale (fun k => (lam k : ℂ) ^ n) x hx‖
          ≤ ‖(M ^ n : ℝ) • x‖ := by
            apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
            intro k
            by_cases hxk : x k = 0
            · simp [diagScale_apply, hxk, lp.coeFn_smul, Pi.smul_apply]
            · rw [diagScale_apply, lp.coeFn_smul, Pi.smul_apply, norm_mul, norm_smul]
              apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
              have h1 : ‖(lam k : ℂ) ^ n‖ = |lam k| ^ n := by
                rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
              have h2 : ‖(M ^ n : ℝ)‖ = M ^ n := by
                rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hM0 n)]
              rw [h1, h2]
              exact pow_le_pow_left₀ (abs_nonneg _)
                (abs_lam_le_orbitBound lam hx hxk) n
        _ = M ^ n * ‖x‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hM0 n)]
    have hdom : Summable (fun n => ‖x‖ * ((M * R) ^ n / (Nat.factorial n : ℝ))) :=
      (Real.summable_pow_div_factorial (M * R)).mul_left ‖x‖
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hdom
    have hbound := hnorm n
    have key : ‖diagScale (fun k => (lam k : ℂ) ^ n) x hx‖ * R ^ n
        ≤ ‖x‖ * (M * R) ^ n := by
      rw [mul_pow]
      calc ‖diagScale (fun k => (lam k : ℂ) ^ n) x hx‖ * R ^ n
          ≤ (M ^ n * ‖x‖) * R ^ n := mul_le_mul_of_nonneg_right hbound (by positivity)
        _ = ‖x‖ * (M ^ n * R ^ n) := by ring
    calc ‖diagScale (fun k => (lam k : ℂ) ^ n) x hx‖ * R ^ n / (Nat.factorial n : ℝ)
        ≤ ‖x‖ * (M * R) ^ n / (Nat.factorial n : ℝ) := by gcongr
      _ = ‖x‖ * ((M * R) ^ n / (Nat.factorial n : ℝ)) := mul_div_assoc _ _ _

lemma diagOp_hasDenseUniformAnalyticVectorsAbove (lam : ℕ → ℝ) (c : ℝ) :
    HasDenseUniformAnalyticVectorsAbove (diagOp lam) c := by
  change Dense (⋃ R ∈ Set.Ioi c, uniformAnalyticVectorSet (diagOp lam) R)
  have hsub : (finiteSupp : Set DiagH)
      ⊆ ⋃ R ∈ Set.Ioi c, uniformAnalyticVectorSet (diagOp lam) R := by
    intro x hx
    rw [SetLike.mem_coe, mem_finiteSupp] at hx
    have hcR : c < max c 0 + 1 := lt_of_le_of_lt (le_max_left c 0) (by linarith)
    have hR : 0 < max c 0 + 1 := lt_of_le_of_lt (le_max_right c 0) (by linarith)
    exact Set.mem_iUnion₂.mpr
      ⟨max c 0 + 1, Set.mem_Ioi.mpr hcR,
        ⟨diagOrbit lam x hx (max c 0 + 1) hR, le_refl _⟩⟩
  exact finiteSupp_dense.mono hsub

theorem diagOp_exists_global_isometry (lam : ℕ → ℝ) (s : ℝ) :
    ∃ Φ : DiagH →ₗᵢ[ℂ] DiagH,
      ∀ v : (candidateU_global (diagOp lam) (Complex.I * (s : ℂ))).domain,
        Φ (v : DiagH)
          = candidateU_global (diagOp lam) (Complex.I * (s : ℂ)) v :=
  exists_global_isometry_of_dense_uniform_analytic _ (diagOp_isSymmetric lam) s
    (diagOp_hasDenseUniformAnalyticVectorsAbove lam |s|)

noncomputable def numberOperator : UnboundedOperator DiagH := diagOp (fun n => (n : ℝ))

theorem numberOperator_exists_global_isometry (s : ℝ) :
    ∃ Φ : DiagH →ₗᵢ[ℂ] DiagH,
      ∀ v : (candidateU_global numberOperator (Complex.I * (s : ℂ))).domain,
        Φ (v : DiagH)
          = candidateU_global numberOperator (Complex.I * (s : ℂ)) v :=
  diagOp_exists_global_isometry (fun n => (n : ℝ)) s

lemma diagOp_hasDenseAnalyticVectors (lam : ℕ → ℝ) :
    HasDenseAnalyticVectors (diagOp lam) := by
  apply finiteSupp_dense.mono
  intro x hx
  rw [SetLike.mem_coe, mem_finiteSupp] at hx
  exact ⟨diagOrbit lam x hx 1 one_pos⟩

theorem diagOp_isEssSelfAdjoint (lam : ℕ → ℝ) : (diagOp lam).IsEssSelfAdjoint :=
  nelson_analytic_vector_ess_self_adjoint_axiom (diagOp lam)
    (diagOp_isSymmetric lam) (diagOp_hasDenseAnalyticVectors lam)

theorem numberOperator_isEssSelfAdjoint : numberOperator.IsEssSelfAdjoint :=
  diagOp_isEssSelfAdjoint (fun n => (n : ℝ))

end UnboundedOperator

end PhysProof

namespace PhysProof
assert_no_sorry UnboundedOperator.single_mem_finiteSupp
assert_no_sorry UnboundedOperator.finiteSupp_dense
assert_no_sorry UnboundedOperator.mulMemℓp
assert_no_sorry UnboundedOperator.diagToFun
assert_no_sorry UnboundedOperator.diagOp
assert_no_sorry UnboundedOperator.diagOp_isSymmetric
assert_no_sorry UnboundedOperator.abs_lam_le_orbitBound
assert_no_sorry UnboundedOperator.diagOrbit
assert_no_sorry UnboundedOperator.diagOp_hasDenseUniformAnalyticVectorsAbove
assert_no_sorry UnboundedOperator.diagOp_exists_global_isometry
assert_no_sorry UnboundedOperator.numberOperator
assert_no_sorry UnboundedOperator.numberOperator_exists_global_isometry
assert_no_sorry UnboundedOperator.diagOp_hasDenseAnalyticVectors
assert_no_sorry UnboundedOperator.diagOp_isEssSelfAdjoint
assert_no_sorry UnboundedOperator.numberOperator_isEssSelfAdjoint
end PhysProof
