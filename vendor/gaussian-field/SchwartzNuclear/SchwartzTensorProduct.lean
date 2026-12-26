/- Modified for PhysProof, 2026-12-26, from https://github.com/mrdouglasny/gaussian-field commit e28a381288f0:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/-
Copyright (c) 2026 Michael R. Douglas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Schwartz Tensor Product Isomorphism via Dimension Peeling

Proves `S(ℝ^{m+1}) ⊗̂ S(ℝ^{n+1}) ≃L S(ℝ^{m+n+2})` by peeling off one dimension
at a time. The key isomorphism `schwartzPeelOff` identifies
`S(ℝ^{d+2}) ≃L NuclearTensorProduct S(ℝ^{d+1}) S(ℝ)`,
and the general result follows by induction on `n`.

## Main definitions

- `RapidDecaySeq.reindex` — reindexing automorphism for polynomially-bounded permutations
- `NuclearTensorProduct.assoc` — associativity of the nuclear tensor product
- `schwartzPointwiseProduct` — product function `h(x,t) = f(x)·g(t)` as Schwartz map
- `schwartzPeelOff` — isomorphism `S(ℝ^{d+2}) ≃L S(ℝ^{d+1}) ⊗̂ S(ℝ)`
- `schwartzTensorEquiv` — isomorphism `S(ℝ^{m+1}) ⊗̂ S(ℝ^{n+1}) ≃L S(ℝ^{m+n+2})`

## References

- Gel'fand-Vilenkin, "Generalized Functions" Vol. 4, Ch. 3-4
- Trèves, "Topological Vector Spaces, Distributions and Kernels", Ch. 51
-/

module

public import SchwartzNuclear.HermiteNuclear
public import Nuclear.NuclearTensorProduct

@[expose] public section

noncomputable section

namespace GaussianField

open scoped NNReal
open MeasureTheory

/-! ## Step 1: Reindexing Automorphism for RapidDecaySeq -/

namespace RapidDecaySeq

/-- A permutation `σ : ℕ ≃ ℕ` is polynomially bounded if there exist `C > 0` and `k`
such that `1 + σ(n) ≤ C * (1 + n)^k` for all `n`. -/
def IsPolyBounded (σ : ℕ ≃ ℕ) : Prop :=
  ∃ C > (0 : ℝ), ∃ k : ℕ, ∀ n : ℕ, (1 + (σ n : ℝ)) ≤ C * (1 + (n : ℝ)) ^ k

/-- Reindexing `a.val ∘ σ` is rapidly decreasing when `σ⁻¹` is polynomially bounded.
Change of variables `n = σ m`: `∑_m |a(σ m)| (1+m)^k = ∑_n |a(n)| (1+σ⁻¹(n))^k`,
then bound `(1+σ⁻¹(n))^k ≤ (C(1+n)^p)^k` using the poly bound on `σ⁻¹`. -/
lemma reindex_rapid_decay (σ : ℕ ≃ ℕ) (hσ_inv : IsPolyBounded σ.symm)
    (a : RapidDecaySeq) (k : ℕ) :
    Summable (fun m => |a.val (σ m)| * (1 + (m : ℝ)) ^ k) := by
  obtain ⟨C, hC, p, hbound⟩ := hσ_inv
  -- Change of variables n = σ m: ∑_m f(σ m) = ∑_n f(n) with m = σ⁻¹(n)
  -- So |a(σ m)| (1+m)^k becomes |a(n)| (1+σ⁻¹(n))^k
  -- Bound: (1+σ⁻¹(n))^k ≤ (C(1+n)^p)^k = C^k (1+n)^{pk}
  set k' := p * k
  suffices h : Summable (fun n => |a.val n| * (1 + (σ.symm n : ℝ)) ^ k) by
    have : (fun m => |a.val (σ m)| * (1 + (m : ℝ)) ^ k) =
        (fun n => |a.val n| * (1 + (σ.symm n : ℝ)) ^ k) ∘ σ := by
      ext m; simp [Function.comp, Equiv.symm_apply_apply]
    rw [this]; exact σ.summable_iff.mpr h
  apply Summable.of_nonneg_of_le (fun _ => by positivity)
  · intro n
    calc |a.val n| * (1 + (σ.symm n : ℝ)) ^ k
        ≤ |a.val n| * (C * (1 + (n : ℝ)) ^ p) ^ k := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact pow_le_pow_left₀ (by positivity) (hbound n) k
      _ = C ^ k * (|a.val n| * (1 + (n : ℝ)) ^ k') := by
          rw [mul_pow, ← pow_mul]; ring
  · exact (a.rapid_decay k').mul_left _

/-- Reindexing a rapidly decreasing sequence by a permutation with poly-bounded inverse. -/
def reindexVal (σ : ℕ ≃ ℕ) (hσ_inv : IsPolyBounded σ.symm) (a : RapidDecaySeq) :
    RapidDecaySeq where
  val := a.val ∘ σ
  rapid_decay k := reindex_rapid_decay σ hσ_inv a k

/-- The reindexing map is linear. -/
def reindexLM (σ : ℕ ≃ ℕ) (hσ_inv : IsPolyBounded σ.symm) :
    RapidDecaySeq →ₗ[ℝ] RapidDecaySeq where
  toFun := reindexVal σ hσ_inv
  map_add' a b := ext fun m => by simp [reindexVal, add_val]
  map_smul' r a := ext fun m => by simp [reindexVal, smul_val]

/-- Seminorm bound for the reindexing map. For each target seminorm `k`,
the reindexed sequence is bounded by a source seminorm (at a potentially higher index). -/
lemma reindexLM_isBounded (σ : ℕ ≃ ℕ)
    (hσ_inv : IsPolyBounded σ.symm) :
    Seminorm.IsBounded rapidDecaySeminorm rapidDecaySeminorm (reindexLM σ hσ_inv) := by
  intro k
  obtain ⟨C, hC, p, hbound⟩ := hσ_inv
  -- We need: ∑ |a(σ m)| (1+m)^k ≤ D * ∑ |a n| (1+n)^{k'}
  -- Change of variables: m = σ.symm n, so ∑_m = ∑_n
  -- and (1+m)^k = (1 + σ.symm n)^k ≤ (C(1+n)^p)^k = C^k (1+n)^{pk}
  set k' := p * k
  refine ⟨{k'}, ⟨C ^ k, by positivity⟩, fun a => ?_⟩
  simp only [Seminorm.comp_apply, Finset.sup_singleton]
  show ∑' m, |a.val (σ m)| * (1 + (m : ℝ)) ^ k ≤
    C ^ k * (∑' n, |a.val n| * (1 + (n : ℝ)) ^ k')
  -- Change of variables n = σ m (so m = σ⁻¹ n):
  -- ∑_m |a(σ m)| (1+m)^k = ∑_n |a(n)| (1+σ⁻¹(n))^k
  -- Then bound (1+σ⁻¹(n))^k ≤ (C(1+n)^p)^k = C^k (1+n)^{pk}
  -- Step 1: Change of variables via σ bijection
  set f : ℕ → ℝ := fun n => |a.val n| * (1 + (σ.symm n : ℝ)) ^ k
  have h_cov : ∑' m, |a.val (σ m)| * (1 + (m : ℝ)) ^ k = ∑' n, f n := by
    have : ∀ m, |a.val (σ m)| * (1 + (m : ℝ)) ^ k = f (σ m) :=
      fun m => by simp [f, Equiv.symm_apply_apply]
    simp_rw [this]; exact Equiv.tsum_eq σ f
  rw [h_cov]
  -- Step 2: Pointwise bound
  have h_pw : ∀ n, |a.val n| * (1 + (σ.symm n : ℝ)) ^ k ≤
      C ^ k * (|a.val n| * (1 + (n : ℝ)) ^ k') := fun n =>
    calc |a.val n| * (1 + (σ.symm n : ℝ)) ^ k
        ≤ |a.val n| * (C * (1 + (n : ℝ)) ^ p) ^ k := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact pow_le_pow_left₀ (by positivity) (hbound n) k
      _ = C ^ k * (|a.val n| * (1 + (n : ℝ)) ^ k') := by
          rw [mul_pow, ← pow_mul]; ring
  have h_summ_f : Summable f := Summable.of_nonneg_of_le
    (fun _ => by positivity [f]) h_pw ((a.rapid_decay k').mul_left _)
  calc ∑' n, f n
      ≤ ∑' n, C ^ k * (|a.val n| * (1 + (n : ℝ)) ^ k') :=
        h_summ_f.tsum_le_tsum h_pw ((a.rapid_decay k').mul_left _)
    _ = C ^ k * ∑' n, |a.val n| * (1 + (n : ℝ)) ^ k' := tsum_mul_left

/-- The reindexing continuous linear map. -/
def reindexCLM (σ : ℕ ≃ ℕ) (hσ_inv : IsPolyBounded σ.symm) :
    RapidDecaySeq →L[ℝ] RapidDecaySeq where
  toLinearMap := reindexLM σ hσ_inv
  cont := WithSeminorms.continuous_of_isBounded
    rapidDecay_withSeminorms rapidDecay_withSeminorms
    _ (reindexLM_isBounded σ hσ_inv)

/-- The reindexing continuous linear equivalence.
Given a polynomially bounded permutation `σ` (with polynomially bounded inverse),
produces an automorphism of `RapidDecaySeq`. -/
def reindex (σ : ℕ ≃ ℕ) (hσ : IsPolyBounded σ) (hσ_inv : IsPolyBounded σ.symm) :
    RapidDecaySeq ≃L[ℝ] RapidDecaySeq :=
  ContinuousLinearEquiv.equivOfInverse
    (reindexCLM σ hσ_inv)
    (reindexCLM σ.symm (by rwa [Equiv.symm_symm]))
    (fun a => ext fun m => by simp [reindexCLM, reindexLM, reindexVal])
    (fun a => ext fun m => by simp [reindexCLM, reindexLM, reindexVal])

@[simp] lemma reindex_val (σ : ℕ ≃ ℕ) (hσ : IsPolyBounded σ)
    (hσ_inv : IsPolyBounded σ.symm) (a : RapidDecaySeq) (m : ℕ) :
    (reindex σ hσ hσ_inv a).val m = a.val (σ m) := rfl

end RapidDecaySeq

/-! ## Step 2: Tensor Product Associativity -/

namespace NuclearTensorProduct

end NuclearTensorProduct

/-! ## Step 3: Dimension Peeling Isomorphism -/

/-! ## Step 4: Schwartz Pointwise Product -/

/-! ## Step 6: General Tensor Equivalence by Induction -/

end GaussianField
