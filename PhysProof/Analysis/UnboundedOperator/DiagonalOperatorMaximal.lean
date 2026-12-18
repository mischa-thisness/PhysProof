import PhysProof.Analysis.UnboundedOperator.DiagonalOperator
import PhysProof.Analysis.UnboundedOperator.Closure
import Mathlib.Topology.Sequences
import Mathlib.Analysis.PSeries

/-! Maximal Multiplication Operator (DiagonalOperatorMaximal) — Defines diagOpMax λ, the multiplication operator (D_max x)ₖ = λₖ xₖ on the maximal domain {x ∈ ℓ²: Σ λₖ²|xₖ|² < ∞}. -/

open scoped ENNReal

namespace PhysProof

namespace UnboundedOperator

def maxDomain (lam : ℕ → ℝ) : Submodule ℂ DiagH where
  carrier := { x : DiagH | Memℓp (fun k => (lam k : ℂ) * x k) 2 }
  zero_mem' := by
    simp only [Set.mem_setOf_eq, lp.coeFn_zero, Pi.zero_apply, mul_zero]
    exact zero_memℓp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    have h : (fun k => (lam k : ℂ) * (x + y) k)
        = (fun k => (lam k : ℂ) * x k) + (fun k => (lam k : ℂ) * y k) := by
      funext k; simp only [lp.coeFn_add, Pi.add_apply]; ring
    rw [h]; exact hx.add hy
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    have h : (fun k => (lam k : ℂ) * (c • x) k) = c • (fun k => (lam k : ℂ) * x k) := by
      funext k; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring
    rw [h]; exact hx.const_smul c

@[simp] lemma mem_maxDomain (lam : ℕ → ℝ) {x : DiagH} :
    x ∈ maxDomain lam ↔ Memℓp (fun k => (lam k : ℂ) * x k) 2 := Iff.rfl

lemma finiteSupp_le_maxDomain (lam : ℕ → ℝ) : finiteSupp ≤ maxDomain lam := by
  intro x hx
  rw [mem_finiteSupp] at hx
  rw [mem_maxDomain]
  exact mulMemℓp (fun k => (lam k : ℂ)) hx

noncomputable def maxMulToFun (lam : ℕ → ℝ) : maxDomain lam →ₗ[ℂ] DiagH where
  toFun x := ⟨fun k => (lam k : ℂ) * (x : DiagH) k, (mem_maxDomain lam).mp x.2⟩
  map_add' x y := by
    apply lp.ext; funext k
    show (lam k : ℂ) * (x + y : DiagH) k = (lam k : ℂ) * (x : DiagH) k + (lam k : ℂ) * (y : DiagH) k
    simp only [lp.coeFn_add, Pi.add_apply]
    ring
  map_smul' c x := by
    apply lp.ext; funext k
    show (lam k : ℂ) * (c • (x : DiagH)) k = c * ((lam k : ℂ) * (x : DiagH) k)
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    ring

@[simp] lemma maxMulToFun_apply (lam : ℕ → ℝ) (x : maxDomain lam) (k : ℕ) :
    ((maxMulToFun lam x) : DiagH) k = (lam k : ℂ) * (x : DiagH) k := rfl

noncomputable def diagOpMax (lam : ℕ → ℝ) : UnboundedOperator DiagH where
  domain := maxDomain lam
  domain_dense := finiteSupp_dense.mono (by
    intro x hx
    rw [SetLike.mem_coe] at hx ⊢
    exact finiteSupp_le_maxDomain lam hx)
  toFun := maxMulToFun lam

@[simp] lemma diagOpMax_toFun_apply (lam : ℕ → ℝ) (x : (diagOpMax lam).domain) (k : ℕ) :
    ((diagOpMax lam).toFun x) k = (lam k : ℂ) * (x : DiagH) k := rfl

lemma diagOpMax_isSymmetric (lam : ℕ → ℝ) : (diagOpMax lam).IsSymmetric := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr (fun k => ?_)
  simp only [diagOpMax_toFun_apply, RCLike.inner_apply', map_mul, Complex.conj_ofReal]
  ring

lemma diagOpMax_isExtension (lam : ℕ → ℝ) : (diagOpMax lam).IsExtensionOf (diagOp lam) := by
  rintro p ⟨x, rfl⟩
  refine ⟨⟨(x : DiagH), finiteSupp_le_maxDomain lam x.2⟩, ?_⟩
  apply Prod.ext
  · rfl
  · apply lp.ext; funext k
    simp only [diagOpMax_toFun_apply, diagOp_toFun_apply]

open Filter Topology in
lemma diagOpMax_isClosed (lam : ℕ → ℝ) : (diagOpMax lam).IsClosed := by
  rw [UnboundedOperator.IsClosed]
  apply isClosed_of_closure_subset
  intro q hq
  rw [mem_closure_iff_seq_limit] at hq
  obtain ⟨p, hp_mem, hp_tend⟩ := hq
  have h1 : Tendsto (fun n => (p n).1) atTop (𝓝 q.1) := (continuous_fst.tendsto _).comp hp_tend
  have h2 : Tendsto (fun n => (p n).2) atTop (𝓝 q.2) := (continuous_snd.tendsto _).comp hp_tend
  have coord : ∀ (f : ℕ → DiagH) (g : DiagH), Tendsto f atTop (𝓝 g) →
      ∀ j, Tendsto (fun n => (f n) j) atTop (𝓝 (g j)) := by
    intro f g hfg j
    rw [tendsto_iff_norm_sub_tendsto_zero] at hfg ⊢
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hfg
    calc ‖(f n) j - g j‖ = ‖((f n) - g) j‖ := by rw [lp.coeFn_sub, Pi.sub_apply]
      _ ≤ ‖(f n) - g‖ := lp.norm_apply_le_norm (by norm_num) _ j
  have hrel : ∀ k, q.2 k = (lam k : ℂ) * q.1 k := by
    intro k
    have hc1 : Tendsto (fun n => (p n).1 k) atTop (𝓝 (q.1 k)) := coord _ _ h1 k
    have hc2 : Tendsto (fun n => (p n).2 k) atTop (𝓝 (q.2 k)) := coord _ _ h2 k
    have hpr : ∀ n, (p n).2 k = (lam k : ℂ) * (p n).1 k := by
      intro n
      obtain ⟨z, hz⟩ := SetLike.mem_coe.mp (hp_mem n)
      have e1 : (↑z : DiagH) = (p n).1 := congrArg Prod.fst hz
      have e2 : (diagOpMax lam).toFun z = (p n).2 := congrArg Prod.snd hz
      rw [← e2, ← e1]
      exact diagOpMax_toFun_apply lam z k
    have hlim : Tendsto (fun n => (p n).2 k) atTop (𝓝 ((lam k : ℂ) * q.1 k)) := by
      simp only [hpr]; exact tendsto_const_nhds.mul hc1
    exact tendsto_nhds_unique hc2 hlim
  have hmem : q.1 ∈ maxDomain lam := by
    rw [mem_maxDomain]
    have : (fun k => (lam k : ℂ) * q.1 k) = (q.2 : DiagH) := by funext k; rw [← hrel k]
    rw [this]; exact lp.memℓp q.2
  refine ⟨⟨q.1, hmem⟩, ?_⟩
  apply Prod.ext
  · rfl
  · apply lp.ext; funext k
    rw [diagOpMax_toFun_apply, ← hrel k]

theorem closure_diagOp_le_diagOpMax (lam : ℕ → ℝ) :
    (diagOpMax lam).IsExtensionOf (closure (diagOp lam)) :=
  closure_isMinimal (diagOpMax_isClosed lam) (diagOpMax_isExtension lam)

noncomputable def domWitness : ℕ → ℂ := fun k => (((k + 1 : ℕ) : ℂ))⁻¹

lemma norm_domWitness (k : ℕ) : ‖domWitness k‖ = (((k : ℝ) + 1))⁻¹ := by
  unfold domWitness
  rw [norm_inv, Complex.norm_natCast]
  push_cast; ring_nf

lemma domWitness_memℓp : Memℓp domWitness 2 := by
  rw [Memℓp]
  norm_num
  simp only [norm_domWitness]
  have h : Summable (fun n : ℕ => (1:ℝ) / (n:ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have hs := (summable_nat_add_iff 1).mpr h
  refine hs.congr (fun k => ?_)
  push_cast
  field_simp

lemma norm_natMul_domWitness (k : ℕ) :
    ‖((k : ℝ) : ℂ) * domWitness k‖ = (k : ℝ) / ((k : ℝ) + 1) := by
  unfold domWitness
  rw [norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg k)]
  push_cast
  field_simp

lemma natMul_domWitness_not_memℓp :
    ¬ Memℓp (fun k : ℕ => ((k : ℝ) : ℂ) * domWitness k) 2 := by
  rw [Memℓp]
  norm_num
  intro hsum
  have hz : Filter.Tendsto
      (fun k : ℕ => ‖((k : ℝ) : ℂ) * domWitness k‖ ^ 2) Filter.atTop (nhds 0) := by
    simpa using hsum.tendsto_atTop_zero
  have hone : Filter.Tendsto
      (fun k : ℕ => ‖((k : ℝ) : ℂ) * domWitness k‖ ^ 2) Filter.atTop (nhds 1) := by
    simp only [norm_natMul_domWitness]
    have h1 := tendsto_natCast_div_add_atTop (1 : ℝ)
    simpa using h1.pow 2
  have := tendsto_nhds_unique hz hone
  norm_num at this

lemma diagOpMax_apply_of_eq_single (lam : ℕ → ℝ) (k : ℕ) (x : (diagOpMax lam).domain)
    (hx : (x : DiagH) = lp.single 2 k (1 : ℂ)) :
    ((diagOpMax lam).toFun x : DiagH) = lp.single 2 k ((lam k : ℂ)) := by
  apply lp.ext
  funext j
  rw [diagOpMax_toFun_apply, hx]
  by_cases h : j = k
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

lemma diagOpMax_adjointDomain_le (lam : ℕ → ℝ) :
    ((diagOpMax lam).adjointDomain : Set DiagH) ⊆ ((diagOpMax lam).domain : Set DiagH) := by
  intro y hy
  rw [SetLike.mem_coe] at hy ⊢
  obtain ⟨z, hz⟩ := hy
  have hpt : ∀ k, (lam k : ℂ) * y k = z k := by
    intro k
    have hmem : (lp.single 2 k (1 : ℂ)) ∈ maxDomain lam :=
      finiteSupp_le_maxDomain lam (single_mem_finiteSupp k 1)
    have h := hz ⟨lp.single 2 k (1 : ℂ), hmem⟩
    rw [diagOpMax_apply_of_eq_single lam k ⟨lp.single 2 k (1 : ℂ), hmem⟩ rfl] at h
    rw [lp.inner_single_right, lp.inner_single_right] at h
    simp only [RCLike.inner_apply', mul_one] at h
    have h3 := congrArg (starRingEnd ℂ) h
    simpa [map_mul, Complex.conj_ofReal, mul_comm] using h3
  show y ∈ maxDomain lam
  rw [mem_maxDomain]
  have hfun : (fun k => (lam k : ℂ) * y k) = ⇑z := funext hpt
  rw [hfun]
  exact lp.memℓp z

theorem diagOpMax_isSelfAdjoint_direct (lam : ℕ → ℝ) : (diagOpMax lam).IsSelfAdjoint :=
  isSelfAdjoint_of_isSymmetric_of_adjointDomain_le
    (diagOpMax_isSymmetric lam) (diagOpMax_adjointDomain_le lam)

theorem maxDomain_natCast_ne_top : maxDomain (fun k : ℕ => (k : ℝ)) ≠ ⊤ := by
  intro h
  have hmem : (⟨domWitness, domWitness_memℓp⟩ : DiagH)
      ∈ maxDomain (fun k : ℕ => (k : ℝ)) := by
    rw [h]; trivial
  rw [mem_maxDomain] at hmem
  exact natMul_domWitness_not_memℓp hmem

theorem diagOpMax_natCast_domain_ne_top :
    (diagOpMax (fun k : ℕ => (k : ℝ))).domain ≠ ⊤ :=
  maxDomain_natCast_ne_top

end UnboundedOperator

end PhysProof

namespace PhysProof
assert_no_sorry UnboundedOperator.maxDomain
assert_no_sorry UnboundedOperator.finiteSupp_le_maxDomain
assert_no_sorry UnboundedOperator.maxMulToFun
assert_no_sorry UnboundedOperator.diagOpMax
assert_no_sorry UnboundedOperator.diagOpMax_isSymmetric
assert_no_sorry UnboundedOperator.diagOpMax_isExtension
assert_no_sorry UnboundedOperator.diagOpMax_isClosed
assert_no_sorry UnboundedOperator.closure_diagOp_le_diagOpMax
assert_no_sorry UnboundedOperator.domWitness_memℓp
assert_no_sorry UnboundedOperator.natMul_domWitness_not_memℓp
assert_no_sorry UnboundedOperator.maxDomain_natCast_ne_top
assert_no_sorry UnboundedOperator.diagOpMax_natCast_domain_ne_top
assert_no_sorry UnboundedOperator.diagOpMax_apply_of_eq_single
assert_no_sorry UnboundedOperator.diagOpMax_adjointDomain_le
assert_no_sorry UnboundedOperator.diagOpMax_isSelfAdjoint_direct
end PhysProof
