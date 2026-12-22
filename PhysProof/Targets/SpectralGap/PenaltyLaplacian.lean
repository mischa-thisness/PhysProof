import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Field
import PhysProof.Util.AssertPureKernel

/-! Penalty Laplacian — Lower bound for sums of penalties and involution Laplacians. -/

namespace PhysProof.SpectralGap

open Finset
open scoped ComplexConjugate

variable {Ω : Type*}

noncomputable def bondForm [Fintype Ω] (pen : Ω → ℝ) (φ : Ω → Ω) (v : Ω → ℂ) : ℝ :=
  ∑ s, (pen s * ‖v s‖ ^ 2 + ‖v s - v (φ s)‖ ^ 2 / 4)

theorem bondForm_nonneg [Fintype Ω] {pen : Ω → ℝ} (hpen : ∀ s, 0 ≤ pen s) (φ : Ω → Ω) (v : Ω → ℂ) :
    0 ≤ bondForm pen φ v :=
  sum_nonneg fun s _ => by have := hpen s; positivity

theorem bondForm_le [Fintype Ω] {pen : Ω → ℝ} {c : ℝ} (hpen : ∀ s, pen s ≤ c) {φ : Ω → Ω}
    (hφ : Function.Involutive φ) (v : Ω → ℂ) :
    bondForm pen φ v ≤ (c + 1) * ∑ s, ‖v s‖ ^ 2 := by
  have h : ∑ s, ‖v (φ s)‖ ^ 2 / 2 = ∑ s, ‖v s‖ ^ 2 / 2 :=
    Equiv.sum_comp hφ.toPerm (fun s => ‖v s‖ ^ 2 / 2)
  calc bondForm pen φ v
      ≤ ∑ s, (c * ‖v s‖ ^ 2 + (‖v s‖ ^ 2 / 2 + ‖v (φ s)‖ ^ 2 / 2)) := by
        refine sum_le_sum fun s _ =>
          add_le_add (mul_le_mul_of_nonneg_right (hpen s) (by positivity)) ?_
        have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (v s) (v (φ s))) 2
        nlinarith [sq_nonneg (‖v s‖ - ‖v (φ s)‖)]
    _ = (c + 1) * ∑ s, ‖v s‖ ^ 2 := by
        rw [sum_add_distrib, sum_add_distrib, h, ← mul_sum, ← sum_div]
        ring

theorem re_star_mul_bond (p : ℝ) (a b : ℂ) :
    (conj a * ((p : ℂ) * a + (a - b) / 2)).re =
      p * ‖a‖ ^ 2 + ‖a - b‖ ^ 2 / 4 + (‖a‖ ^ 2 / 4 - ‖b‖ ^ 2 / 4) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im]
  ring

theorem re_sum_bond_eq_bondForm [Fintype Ω] (pen : Ω → ℝ) {φ : Ω → Ω} (hφ : Function.Involutive φ)
    (v : Ω → ℂ) :
    (∑ s, conj (v s) * ((pen s : ℂ) * v s + (v s - v (φ s)) / 2)).re = bondForm pen φ v := by
  have h : ∑ s, ‖v (φ s)‖ ^ 2 / 4 = ∑ s, ‖v s‖ ^ 2 / 4 :=
    Equiv.sum_comp hφ.toPerm (fun s => ‖v s‖ ^ 2 / 4)
  rw [Complex.re_sum, bondForm]
  simp only [re_star_mul_bond]
  rw [sum_add_distrib, sum_sub_distrib, h, sub_self, add_zero]

theorem pair_bound (S : Finset Ω) {σ : Ω → Ω} (hS : ∀ s ∈ S, σ s ∈ S)
    (hσ : ∀ s ∈ S, σ (σ s) = s) {t : Ω → ℝ} (ht : ∀ s, 0 ≤ t s)
    (h1 : ∀ s ∈ S, 1 ≤ t s ∨ 1 ≤ t (σ s)) (v : Ω → ℂ) :
    ∑ s ∈ S, ‖v s‖ ^ 2 / 4 ≤ ∑ s ∈ S, (t s * ‖v s‖ ^ 2 + ‖v s - v (σ s)‖ ^ 2 / 4) := by
  set g : Ω → ℝ := fun s => t s * ‖v s‖ ^ 2 + ‖v s - v (σ s)‖ ^ 2 / 4 - ‖v s‖ ^ 2 / 4 with hg
  have hflip : ∑ s ∈ S, g (σ s) = ∑ s ∈ S, g s :=
    sum_nbij' σ σ hS hS hσ hσ (fun _ _ => rfl)
  have hpos : 0 ≤ ∑ s ∈ S, (g s + g (σ s)) := by
    refine sum_nonneg fun s hs => ?_
    simp only [hg, hσ s hs]
    have e1 : ‖v (σ s) - v s‖ = ‖v s - v (σ s)‖ := norm_sub_rev _ _
    have n1 : ‖v (σ s)‖ ≤ ‖v s - v (σ s)‖ + ‖v s‖ := by
      have := norm_sub_norm_le (v (σ s)) (v s); rw [e1] at this; linarith
    have n2 : ‖v s‖ ≤ ‖v s - v (σ s)‖ + ‖v (σ s)‖ := by
      have := norm_sub_norm_le (v s) (v (σ s)); linarith
    rw [e1]
    have a0 := norm_nonneg (v s)
    have b0 := norm_nonneg (v (σ s))
    have c0 := norm_nonneg (v s - v (σ s))
    have t1 := ht s
    have t2 := ht (σ s)
    have m1 : 0 ≤ t s * ‖v s‖ ^ 2 := by positivity
    have m2 : 0 ≤ t (σ s) * ‖v (σ s)‖ ^ 2 := by positivity
    rcases h1 s hs with h | h
    · have k : ‖v s‖ ^ 2 ≤ t s * ‖v s‖ ^ 2 := le_mul_of_one_le_left (by positivity) h
      nlinarith [sq_nonneg (‖v s - v (σ s)‖ - ‖v s‖)]
    · have k : ‖v (σ s)‖ ^ 2 ≤ t (σ s) * ‖v (σ s)‖ ^ 2 :=
        le_mul_of_one_le_left (by positivity) h
      nlinarith [sq_nonneg (‖v s - v (σ s)‖ - ‖v (σ s)‖)]
  rw [sum_add_distrib, hflip] at hpos
  have hge : 0 ≤ ∑ s ∈ S, g s := by linarith
  simp only [hg, sum_sub_distrib] at hge
  linarith

structure Frustration {B : Type*} (pen : B → Ω → ℝ) (φ : B → Ω → Ω) (S : Finset Ω)
    (e e' : Ω → B) : Prop where
  mem : ∀ s ∈ S, φ (e s) s ∈ S
  fst : ∀ s ∈ S, e (φ (e s) s) = e s
  snd : ∀ s ∈ S, e' (φ (e s) s) = e' s
  toggle : ∀ s ∈ S, 1 ≤ pen (e' s) s ∨ 1 ≤ pen (e' s) (φ (e s) s)

theorem Frustration.bound {B : Type*} {pen : B → Ω → ℝ} {φ : B → Ω → Ω} {S : Finset Ω}
    {e e' : Ω → B} (h : Frustration pen φ S e e') (hφ : ∀ b, Function.Involutive (φ b))
    (hpen : ∀ b s, 0 ≤ pen b s) (v : Ω → ℂ) :
    ∑ s ∈ S, ‖v s‖ ^ 2 / 4 ≤
      ∑ s ∈ S, (pen (e' s) s * ‖v s‖ ^ 2 + ‖v s - v (φ (e s) s)‖ ^ 2 / 4) := by
  refine pair_bound S (σ := fun s => φ (e s) s) (t := fun s => pen (e' s) s) h.mem
    (fun s hs => ?_) (fun s => hpen _ _) (fun s hs => ?_) v
  · simp only [h.fst s hs]
    exact hφ _ _
  · simp only [h.snd s hs]
    exact h.toggle s hs

theorem sum_bondForm_ge [Fintype Ω] [DecidableEq Ω] {B : Type*} [Fintype B]
    {pen : B → Ω → ℝ} {φ : B → Ω → Ω} (hφ : ∀ b, Function.Involutive (φ b))
    (hpen : ∀ b s, 0 ≤ pen b s) (S₁ S₂ : Finset Ω) (hd : Disjoint S₁ S₂)
    (h₁ : ∀ s ∈ S₁, ∃ b, 1 ≤ pen b s) (e e' : Ω → B) (hne : ∀ s ∈ S₂, e s ≠ e' s)
    (hf : Frustration pen φ S₂ e e') (hf' : Frustration pen φ S₂ e' e) (v : Ω → ℂ) :
    (∑ s ∈ S₁ ∪ S₂, ‖v s‖ ^ 2) / 2 ≤ ∑ b, bondForm (pen b) (φ b) v := by
  classical
  set f : B → Ω → ℝ := fun b s => pen b s * ‖v s‖ ^ 2 + ‖v s - v (φ b s)‖ ^ 2 / 4 with hfdef
  have f0 : ∀ b s, 0 ≤ f b s := fun b s => by have := hpen b s; simp only [hfdef]; positivity
  have hswap : ∑ b, bondForm (pen b) (φ b) v = ∑ s, ∑ b, f b s := by
    simp only [bondForm, hfdef]
    exact sum_comm
  have hsub : ∑ s ∈ S₁ ∪ S₂, ∑ b, f b s ≤ ∑ s, ∑ b, f b s :=
    sum_le_univ_sum_of_nonneg fun s => sum_nonneg fun b _ => f0 b s
  have hone : ∑ s ∈ S₁, ‖v s‖ ^ 2 / 2 ≤ ∑ s ∈ S₁, ∑ b, f b s := by
    refine sum_le_sum fun s hs => ?_
    obtain ⟨b, hb⟩ := h₁ s hs
    have k : ‖v s‖ ^ 2 ≤ pen b s * ‖v s‖ ^ 2 := le_mul_of_one_le_left (by positivity) hb
    have k' : 0 ≤ ‖v s - v (φ b s)‖ ^ 2 / 4 := by positivity
    have k'' : 0 ≤ ‖v s‖ ^ 2 := by positivity
    calc ‖v s‖ ^ 2 / 2 ≤ f b s := by simp only [hfdef]; linarith
      _ ≤ ∑ b, f b s := single_le_sum (fun b _ => f0 b s) (mem_univ b)
  have htwo : ∑ s ∈ S₂, ‖v s‖ ^ 2 / 2 ≤ ∑ s ∈ S₂, ∑ b, f b s := by
    have a := hf.bound hφ hpen v
    have b := hf'.bound hφ hpen v
    have hpair : ∀ s ∈ S₂, f (e s) s + f (e' s) s ≤ ∑ b, f b s := by
      intro s hs
      rw [← sum_pair (f := fun b => f b s) (hne s hs)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => f0 b s
    refine le_trans ?_ (sum_le_sum hpair)
    have hsplit : ∑ s ∈ S₂, ‖v s‖ ^ 2 / 2 =
        ∑ s ∈ S₂, ‖v s‖ ^ 2 / 4 + ∑ s ∈ S₂, ‖v s‖ ^ 2 / 4 := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun s _ => by ring
    rw [hsplit]
    refine (add_le_add a b).trans (le_of_eq ?_)
    rw [← sum_add_distrib]
    exact sum_congr rfl fun s _ => by simp only [hfdef]; ring
  rw [hswap]
  refine le_trans ?_ hsub
  rw [sum_union hd, sum_union hd, add_div, sum_div, sum_div]
  exact add_le_add hone htwo

end PhysProof.SpectralGap

assert_pure_kernel PhysProof.SpectralGap.re_sum_bond_eq_bondForm
assert_pure_kernel PhysProof.SpectralGap.sum_bondForm_ge
