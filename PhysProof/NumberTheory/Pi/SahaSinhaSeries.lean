import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Validation.TheoPhysEvalClaude.PiSeries

/-! Saha–Sinha Series for π — Analytic proof for λ > 0 and its λ → ∞ Madhava–Leibniz limit. -/

namespace PhysProof.NumberTheory.Pi

open Finset Filter Polynomial Topology

def risingR (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => risingR x k * (x + (k : ℝ))

theorem risingR_eq_ascPochhammer (x : ℝ) :
    ∀ k : ℕ, risingR x k = (ascPochhammer ℝ k).eval x
  | 0 => by simp [risingR]
  | k + 1 => by rw [risingR, risingR_eq_ascPochhammer x k, ascPochhammer_succ_eval]

theorem risingR_eq_prod (x : ℝ) :
    ∀ k : ℕ, risingR x k = ∏ i ∈ Finset.range k, (x + (i : ℝ))
  | 0 => by simp [risingR]
  | k + 1 => by rw [risingR, risingR_eq_prod x k, Finset.prod_range_succ]

theorem risingR_of_rat (x : ℚ) :
    ∀ k : ℕ, (PhysProof.Validation.TheoPhysEvalClaude.PiSeries.rising x k : ℝ) =
      risingR (x : ℝ) k
  | 0 => by simp [PhysProof.Validation.TheoPhysEvalClaude.PiSeries.rising, risingR]
  | k + 1 => by
    simp only [PhysProof.Validation.TheoPhysEvalClaude.PiSeries.rising, risingR, Rat.cast_mul,
      Rat.cast_add, Rat.cast_natCast, risingR_of_rat x k]

noncomputable def origTerm (lam : ℝ) (n : ℕ) : ℝ :=
  (1 / (n.factorial : ℝ)) * (1 / ((n : ℝ) + lam) - 4 / (2 * (n : ℝ) + 1)) *
    risingR ((2 * (n : ℝ) + 1) ^ 2 / (4 * ((n : ℝ) + lam)) - (n : ℝ)) (n - 1)

theorem origTerm_eq_ascPochhammer (lam : ℝ) (n : ℕ) :
    origTerm lam n =
      (1 / (n.factorial : ℝ)) * (1 / ((n : ℝ) + lam) - 4 / (2 * (n : ℝ) + 1)) *
        (ascPochhammer ℝ (n - 1)).eval
          ((2 * (n : ℝ) + 1) ^ 2 / (4 * ((n : ℝ) + lam)) - (n : ℝ)) := by
  rw [origTerm, risingR_eq_ascPochhammer]

theorem origTerm_of_rat (lam : ℚ) (n : ℕ) :
    (PhysProof.Validation.TheoPhysEvalClaude.PiSeries.origTerm lam n : ℝ) =
      origTerm (lam : ℝ) n := by
  unfold PhysProof.Validation.TheoPhysEvalClaude.PiSeries.origTerm origTerm
  simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_sub, Rat.cast_add,
    Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_pow, risingR_of_rat]

noncomputable def sahaSinhaPartial (lam : ℝ) (N : ℕ) : ℝ :=
  4 + ∑ n ∈ Finset.range N, origTerm lam (n + 1)

private noncomputable def sahaZ2 (lam : ℝ) (n : ℕ) : ℝ :=
  (1 - 4 * lam * ((n : ℝ) + 1)) / (4 * ((n : ℝ) + lam))

private lemma one_add_sahaZ2 (lam : ℝ) (n : ℕ) (hden : (n : ℝ) + lam ≠ 0) :
    1 + sahaZ2 lam n = (2 * (n : ℝ) + 1) ^ 2 / (4 * ((n : ℝ) + lam)) - (n : ℝ) := by
  unfold sahaZ2
  field_simp [hden]
  ring

private lemma sahaZ2_eq_hyperbola (lam : ℝ) (n : ℕ) (hden : (n : ℝ) + lam ≠ 0) :
    sahaZ2 lam n = (lam - 1 / 2) ^ 2 / ((n : ℝ) + lam) - lam := by
  unfold sahaZ2
  field_simp [hden]
  ring

private lemma sahaZ2_lt_quarter (lam : ℝ) (hlam : 0 < lam) (n : ℕ) (hn : 1 ≤ n) :
    sahaZ2 lam n < 1 / 4 := by
  unfold sahaZ2
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < 4 * ((n : ℝ) + lam) := by positivity
  rw [div_lt_iff₀ hden]
  nlinarith

private lemma sahaZ2_ge_neg (lam : ℝ) (hlam : 0 < lam) (n : ℕ) :
    -lam ≤ sahaZ2 lam n := by
  have hden : (n : ℝ) + lam ≠ 0 := by positivity
  rw [sahaZ2_eq_hyperbola lam n hden]
  have hsq : 0 ≤ (lam - 1 / 2) ^ 2 / ((n : ℝ) + lam) := by positivity
  linarith

private lemma sahaZ2_neg_of_half_lt (lam : ℝ) (hlam : 1 / 2 < lam) (n : ℕ) :
    sahaZ2 lam n < 0 := by
  unfold sahaZ2
  have hden : 0 < 4 * ((n : ℝ) + lam) := by positivity
  apply div_neg_of_neg_of_pos _ hden
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

private noncomputable def cutoffFactor (lam : ℝ) (N n : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc (N - n + 1) N, (j : ℝ) / ((j : ℝ) - sahaZ2 lam n)

private noncomputable def wallisRatio (N : ℕ) : ℝ :=
  ((N.factorial : ℝ) * ∏ k ∈ Finset.Icc 1 N, ((k : ℝ) + 1)) /
    ∏ k ∈ Finset.range (N + 1), ((k : ℝ) + 1 / 2) ^ 2

private lemma wallisRatio_eq_wallis (N : ℕ) :
    wallisRatio N = (4 * ((N : ℝ) + 1) / (2 * (N : ℝ) + 1)) * Real.Wallis.W N := by
  induction N with
  | zero =>
    unfold wallisRatio Real.Wallis.W
    norm_num
  | succ N ih =>
    unfold wallisRatio at ih ⊢
    rw [Real.Wallis.W_succ]
    have hfac : ((N + 1).factorial : ℝ) = ((N : ℝ) + 1) * (N.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hnum : ∏ k ∈ Finset.Icc 1 (N + 1), ((k : ℝ) + 1) =
        (∏ k ∈ Finset.Icc 1 N, ((k : ℝ) + 1)) * ((N : ℝ) + 2) := by
      rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 N)]
      push_cast; ring
    have hden : ∏ k ∈ Finset.range (N + 2), ((k : ℝ) + 1 / 2) ^ 2 =
        (∏ k ∈ Finset.range (N + 1), ((k : ℝ) + 1 / 2) ^ 2) * (((N : ℝ) + 1) + 1 / 2) ^ 2 := by
      rw [Finset.prod_range_succ]
      push_cast; ring
    rw [hfac, hnum, hden]
    have hstep :
        (((N : ℝ) + 1) * (N.factorial : ℝ) *
          ((∏ k ∈ Finset.Icc 1 N, ((k : ℝ) + 1)) * ((N : ℝ) + 2))) /
          ((∏ k ∈ Finset.range (N + 1), ((k : ℝ) + 1 / 2) ^ 2) *
            (((N : ℝ) + 1) + 1 / 2) ^ 2) =
        (((N.factorial : ℝ) * ∏ k ∈ Finset.Icc 1 N, ((k : ℝ) + 1)) /
          ∏ k ∈ Finset.range (N + 1), ((k : ℝ) + 1 / 2) ^ 2) *
          ((((N : ℝ) + 1) * ((N : ℝ) + 2)) / (((N : ℝ) + 1) + 1 / 2) ^ 2) := by
      rw [div_mul_div_comm]
      congr 1
      ring
    rw [hstep, ih]
    have h1 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 * (N : ℝ) + 3) ≠ 0 := by positivity
    have h3 : (2 * ((N + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have h4 : (((N : ℝ) + 1) + 1 / 2) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

private lemma tendsto_wallisRatio_pi :
    Tendsto wallisRatio atTop (nhds Real.pi) := by
  have hcoeff : Tendsto (fun N : ℕ => 4 * ((N : ℝ) + 1) / (2 * (N : ℝ) + 1)) atTop (nhds 2) := by
    have hrew : ∀ N : ℕ, 4 * ((N : ℝ) + 1) / (2 * (N : ℝ) + 1) =
        2 + 2 / (2 * (N : ℝ) + 1) := by
      intro N
      have hpos : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hpos]
      ring
    simp_rw [hrew]
    have hzero : Tendsto (fun N : ℕ => 2 / (2 * (N : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds)
    simpa only [add_zero] using tendsto_const_nhds.add hzero
  have hmul := hcoeff.mul Real.Wallis.tendsto_W_nhds_pi_div_two
  have hpi : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
  rw [hpi] at hmul
  exact hmul.congr fun N => (wallisRatio_eq_wallis N).symm

private lemma sum_eval_div_prod_sub_eq_zero {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → ℝ) (hvs : Set.InjOn v s) (P : ℝ[X])
    (hdeg : P.degree < ((s.card - 1 : ℕ) : WithBot ℕ)) :
    ∑ i ∈ s, P.eval (v i) / ∏ j ∈ s.erase i, (v i - v j) = 0 := by
  have hlt : P.degree < (s.card : WithBot ℕ) :=
    lt_of_lt_of_le hdeg (by exact_mod_cast Nat.sub_le s.card 1)
  have heq := congrArg (fun p : ℝ[X] => p.coeff (s.card - 1)) (Lagrange.eq_interpolate hvs hlt)
  have hP0 : P.coeff (s.card - 1) = 0 := Polynomial.coeff_eq_zero_of_degree_lt hdeg
  rw [hP0, Lagrange.interpolate_apply] at heq
  have hcoeff_sum :
      (∑ i ∈ s, C (P.eval (v i)) * Lagrange.basis s v i).coeff (s.card - 1) =
        ∑ i ∈ s, (C (P.eval (v i)) * Lagrange.basis s v i).coeff (s.card - 1) :=
    map_sum (Polynomial.lcoeff ℝ (s.card - 1)) _ s
  rw [hcoeff_sum] at heq
  rw [heq]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Polynomial.coeff_C_mul, ← Lagrange.natDegree_basis hvs hi, ← Polynomial.leadingCoeff,
    Lagrange.leadingCoeff_basis hvs hi, div_eq_mul_inv]

private abbrev NodeIdx (N : ℕ) := Unit ⊕ (Fin (N + 1) ⊕ Fin (N + 1))

private noncomputable def nodeVal (lam : ℝ) (N : ℕ) : NodeIdx N → ℝ
  | Sum.inl () => lam - 1 / 2
  | Sum.inr (Sum.inl k) => (k.1 : ℝ) + lam
  | Sum.inr (Sum.inr k) => (lam - 1 / 2) ^ 2 / ((k.1 : ℝ) + lam)

private lemma nodeVal_injective (lam : ℝ) (hlam : 1 / 2 < lam) (N : ℕ) :
    Function.Injective (nodeVal lam N) := by
  set a : ℝ := lam - 1 / 2 with ha_def
  have ha : 0 < a := by rw [ha_def]; linarith
  have hq_lt_a : ∀ k : Fin (N + 1), a ^ 2 / ((k.1 : ℝ) + lam) < a := by
    intro k
    have hk : 0 < (k.1 : ℝ) + lam := by positivity
    rw [div_lt_iff₀ hk]
    have hka : a < (k.1 : ℝ) + lam := by
      have : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
      rw [ha_def]; linarith
    nlinarith
  have ha_lt_p : ∀ k : Fin (N + 1), a < (k.1 : ℝ) + lam := by
    intro k
    have : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
    rw [ha_def]; linarith
  intro x y hxy
  rcases x with ⟨⟩ | (kx | kx) <;> rcases y with ⟨⟩ | (ky | ky)
  · rfl
  · exfalso; exact ne_of_lt (ha_lt_p ky) hxy
  · exfalso; exact ne_of_gt (hq_lt_a ky) hxy
  · exfalso; exact ne_of_gt (ha_lt_p kx) hxy
  · congr 2
    ext
    have hcast : (kx.1 : ℝ) = (ky.1 : ℝ) := by
      simp only [nodeVal] at hxy
      linarith
    exact Nat.cast_injective hcast
  · exfalso
    exact ne_of_gt (lt_trans (hq_lt_a ky) (ha_lt_p kx)) hxy
  · exfalso; exact ne_of_lt (hq_lt_a kx) hxy
  · exfalso
    exact ne_of_lt (lt_trans (hq_lt_a kx) (ha_lt_p ky)) hxy
  · congr 2
    ext
    simp only [nodeVal] at hxy
    have hkx : (kx.1 : ℝ) + lam ≠ 0 := by positivity
    have hky : (ky.1 : ℝ) + lam ≠ 0 := by positivity
    have ha2 : a ^ 2 ≠ 0 := by positivity
    have hmul : (ky.1 : ℝ) + lam = (kx.1 : ℝ) + lam := by
      have h1 : a ^ 2 * ((ky.1 : ℝ) + lam) = a ^ 2 * ((kx.1 : ℝ) + lam) := by
        rw [ha_def]
        exact ((div_eq_div_iff hkx hky).mp hxy)
      exact mul_left_cancel₀ ha2 h1
    exact Nat.cast_injective (by linarith : (kx.1 : ℝ) = (ky.1 : ℝ))

private noncomputable def rosengrenPoly (lam : ℝ) (N : ℕ) : ℝ[X] :=
  C (N.factorial : ℝ) * (X + C (lam - 1 / 2)) *
    ∏ k ∈ Finset.Icc 1 N,
      (-(X ^ 2) + C ((k : ℝ) + 2 * lam) * X - C ((lam - 1 / 2) ^ 2))

private lemma rosengrenPoly_degree_lt (lam : ℝ) (N : ℕ) :
    (rosengrenPoly lam N).degree < ((2 * N + 2 : ℕ) : WithBot ℕ) := by
  unfold rosengrenPoly
  have h1 : (C (N.factorial : ℝ) * (X + C (lam - 1 / 2))).degree ≤ ((1 : ℕ) : WithBot ℕ) := by
    calc (C (N.factorial : ℝ) * (X + C (lam - 1 / 2))).degree
        ≤ (C (N.factorial : ℝ)).degree + (X + C (lam - 1 / 2)).degree := degree_mul_le _ _
      _ ≤ ((0 : ℕ) : WithBot ℕ) + ((1 : ℕ) : WithBot ℕ) := by
        gcongr
        · exact degree_C_le
        · exact (degree_add_le _ _).trans (max_le degree_X_le (degree_C_le.trans (by decide)))
      _ = ((1 : ℕ) : WithBot ℕ) := by norm_cast
  have h2 : (∏ k ∈ Finset.Icc 1 N,
      (-(X ^ 2) + C ((k : ℝ) + 2 * lam) * X - C ((lam - 1 / 2) ^ 2))).degree ≤
      ((2 * N : ℕ) : WithBot ℕ) := by
    calc (∏ k ∈ Finset.Icc 1 N,
            (-(X ^ 2) + C ((k : ℝ) + 2 * lam) * X - C ((lam - 1 / 2) ^ 2))).degree
        ≤ ∑ k ∈ Finset.Icc 1 N,
            (-(X ^ 2) + C ((k : ℝ) + 2 * lam) * X - C ((lam - 1 / 2) ^ 2)).degree :=
          degree_prod_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 N, ((2 : ℕ) : WithBot ℕ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hX2 : (-(X ^ 2 : ℝ[X])).degree ≤ ((2 : ℕ) : WithBot ℕ) := by
          rw [degree_neg]
          exact (degree_pow_le _ _).trans (by simp [degree_X])
        have hCX : (C ((k : ℝ) + 2 * lam) * X).degree ≤ ((2 : ℕ) : WithBot ℕ) := by
          calc (C ((k : ℝ) + 2 * lam) * X).degree
              ≤ (C ((k : ℝ) + 2 * lam)).degree + X.degree := degree_mul_le _ _
            _ ≤ ((0 : ℕ) : WithBot ℕ) + ((1 : ℕ) : WithBot ℕ) := by
              gcongr
              · exact degree_C_le
              · exact degree_X_le
            _ ≤ ((2 : ℕ) : WithBot ℕ) := by norm_cast
        have hC : (C ((lam - 1 / 2) ^ 2)).degree ≤ ((2 : ℕ) : WithBot ℕ) :=
          degree_C_le.trans (by decide)
        exact (degree_sub_le _ _).trans (max_le ((degree_add_le _ _).trans (max_le hX2 hCX)) hC)
      _ = ((2 * N : ℕ) : WithBot ℕ) := by
        rw [Finset.sum_const, Nat.card_Icc]
        simp only [Nat.add_sub_cancel, nsmul_eq_mul]
        norm_cast
        ring
  calc (C (N.factorial : ℝ) * (X + C (lam - 1 / 2)) *
        ∏ k ∈ Finset.Icc 1 N,
          (-(X ^ 2) + C ((k : ℝ) + 2 * lam) * X - C ((lam - 1 / 2) ^ 2))).degree
      ≤ (C (N.factorial : ℝ) * (X + C (lam - 1 / 2))).degree +
        (∏ k ∈ Finset.Icc 1 N,
          (-(X ^ 2) + C ((k : ℝ) + 2 * lam) * X - C ((lam - 1 / 2) ^ 2))).degree :=
        degree_mul_le _ _
    _ ≤ ((1 : ℕ) : WithBot ℕ) + ((2 * N : ℕ) : WithBot ℕ) := by gcongr
    _ < ((2 * N + 2 : ℕ) : WithBot ℕ) := by
        norm_cast
        omega

private lemma eval_rosengrenPoly (lam : ℝ) (N : ℕ) (u : ℝ) :
    (rosengrenPoly lam N).eval u =
      (N.factorial : ℝ) * (u + (lam - 1 / 2)) *
        ∏ k ∈ Finset.Icc 1 N, (-u ^ 2 + ((k : ℝ) + 2 * lam) * u - (lam - 1 / 2) ^ 2) := by
  unfold rosengrenPoly
  simp only [eval_mul, eval_C, eval_add, eval_X, eval_prod, eval_sub, eval_neg, eval_pow]

private lemma nodeDenom_a (lam : ℝ) (N : ℕ) :
    ∏ j ∈ (Finset.univ : Finset (NodeIdx N)).erase (Sum.inl ()),
        (nodeVal lam N (Sum.inl ()) - nodeVal lam N j) =
      (∏ k : Fin (N + 1), (lam - 1 / 2 - ((k.1 : ℝ) + lam))) *
        ∏ k : Fin (N + 1), (lam - 1 / 2 - (lam - 1 / 2) ^ 2 / ((k.1 : ℝ) + lam)) := by
  have herase : (Finset.univ : Finset (NodeIdx N)).erase (Sum.inl ()) =
      Finset.map ⟨Sum.inr, Sum.inr_injective⟩
        (Finset.univ : Finset (Fin (N + 1) ⊕ Fin (N + 1))) := by
    ext x
    rcases x with ⟨⟩ | y <;> simp
  rw [herase, Finset.prod_map, Fintype.prod_sum_type]
  rfl

private lemma nodeDenom_p (lam : ℝ) (N : ℕ) (n : Fin (N + 1)) :
    ∏ j ∈ (Finset.univ : Finset (NodeIdx N)).erase (Sum.inr (Sum.inl n)),
        (nodeVal lam N (Sum.inr (Sum.inl n)) - nodeVal lam N j) =
      (((n.1 : ℝ) + lam) - (lam - 1 / 2)) *
        (∏ k ∈ (Finset.univ : Finset (Fin (N + 1))).erase n,
          (((n.1 : ℝ) + lam) - ((k.1 : ℝ) + lam))) *
        ∏ k : Fin (N + 1),
          (((n.1 : ℝ) + lam) - (lam - 1 / 2) ^ 2 / ((k.1 : ℝ) + lam)) := by
  let f : NodeIdx N → ℝ := fun j => nodeVal lam N (Sum.inr (Sum.inl n)) - nodeVal lam N j
  let embP : Fin (N + 1) ↪ NodeIdx N :=
    ⟨fun k => Sum.inr (Sum.inl k), fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩
  let embQ : Fin (N + 1) ↪ NodeIdx N :=
    ⟨fun k => Sum.inr (Sum.inr k), fun _ _ h => Sum.inr.inj (Sum.inr.inj h)⟩
  have hsplit : ∏ j ∈ (Finset.univ : Finset (NodeIdx N)).erase (Sum.inr (Sum.inl n)), f j =
      f (Sum.inl ()) *
        ((∏ k ∈ (Finset.univ : Finset (Fin (N + 1))).erase n, f (Sum.inr (Sum.inl k))) *
          ∏ k : Fin (N + 1), f (Sum.inr (Sum.inr k))) := by
    have hdisj : Disjoint ({Sum.inl ()} : Finset (NodeIdx N))
        (Finset.map embP ((Finset.univ : Finset (Fin (N + 1))).erase n) ∪
          Finset.map embQ (Finset.univ : Finset (Fin (N + 1)))) := by
      rw [Finset.disjoint_singleton_left]
      simp [embP, embQ]
    have hdisj2 : Disjoint
        (Finset.map embP ((Finset.univ : Finset (Fin (N + 1))).erase n))
        (Finset.map embQ (Finset.univ : Finset (Fin (N + 1)))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_map, embP, embQ] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, h⟩
      cases h
    have heq : (Finset.univ : Finset (NodeIdx N)).erase (Sum.inr (Sum.inl n)) =
        {Sum.inl ()} ∪
          (Finset.map embP ((Finset.univ : Finset (Fin (N + 1))).erase n) ∪
            Finset.map embQ (Finset.univ : Finset (Fin (N + 1)))) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_map, and_true, true_and]
      rcases x with ⟨⟩ | (k | k)
      · simp [embP, embQ]
      · constructor
        · intro hne
          exact Or.inr (Or.inl ⟨k, fun hk => hne (by rw [hk]), rfl⟩)
        · rintro (h | ⟨a, ha, h⟩ | ⟨a, h⟩)
          · cases h
          · cases h; exact fun heq => ha (by cases heq; rfl)
          · cases h
      · constructor
        · intro _
          exact Or.inr (Or.inr ⟨k, rfl⟩)
        · intro _ h; cases h
    rw [heq, Finset.prod_union hdisj, Finset.prod_singleton, Finset.prod_union hdisj2,
      Finset.prod_map, Finset.prod_map]
    rfl
  rw [hsplit]
  simp only [f, nodeVal]
  ring

private lemma nodeDenom_q (lam : ℝ) (N : ℕ) (n : Fin (N + 1)) :
    ∏ j ∈ (Finset.univ : Finset (NodeIdx N)).erase (Sum.inr (Sum.inr n)),
        (nodeVal lam N (Sum.inr (Sum.inr n)) - nodeVal lam N j) =
      ((lam - 1 / 2) ^ 2 / ((n.1 : ℝ) + lam) - (lam - 1 / 2)) *
        (∏ k : Fin (N + 1),
          ((lam - 1 / 2) ^ 2 / ((n.1 : ℝ) + lam) - ((k.1 : ℝ) + lam))) *
        ∏ k ∈ (Finset.univ : Finset (Fin (N + 1))).erase n,
          ((lam - 1 / 2) ^ 2 / ((n.1 : ℝ) + lam) - (lam - 1 / 2) ^ 2 / ((k.1 : ℝ) + lam)) := by
  let f : NodeIdx N → ℝ := fun j => nodeVal lam N (Sum.inr (Sum.inr n)) - nodeVal lam N j
  let embP : Fin (N + 1) ↪ NodeIdx N :=
    ⟨fun k => Sum.inr (Sum.inl k), fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩
  let embQ : Fin (N + 1) ↪ NodeIdx N :=
    ⟨fun k => Sum.inr (Sum.inr k), fun _ _ h => Sum.inr.inj (Sum.inr.inj h)⟩
  have hsplit : ∏ j ∈ (Finset.univ : Finset (NodeIdx N)).erase (Sum.inr (Sum.inr n)), f j =
      f (Sum.inl ()) *
        ((∏ k : Fin (N + 1), f (Sum.inr (Sum.inl k))) *
          ∏ k ∈ (Finset.univ : Finset (Fin (N + 1))).erase n, f (Sum.inr (Sum.inr k))) := by
    have hdisj : Disjoint ({Sum.inl ()} : Finset (NodeIdx N))
        (Finset.map embP (Finset.univ : Finset (Fin (N + 1))) ∪
          Finset.map embQ ((Finset.univ : Finset (Fin (N + 1))).erase n)) := by
      rw [Finset.disjoint_singleton_left]
      simp [embP, embQ]
    have hdisj2 : Disjoint
        (Finset.map embP (Finset.univ : Finset (Fin (N + 1))))
        (Finset.map embQ ((Finset.univ : Finset (Fin (N + 1))).erase n)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_map, embP, embQ] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, h⟩
      cases h
    have heq : (Finset.univ : Finset (NodeIdx N)).erase (Sum.inr (Sum.inr n)) =
        {Sum.inl ()} ∪
          (Finset.map embP (Finset.univ : Finset (Fin (N + 1))) ∪
            Finset.map embQ ((Finset.univ : Finset (Fin (N + 1))).erase n)) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_map, and_true, true_and]
      rcases x with ⟨⟩ | (k | k)
      · simp [embP, embQ]
      · constructor
        · intro _
          exact Or.inr (Or.inl ⟨k, rfl⟩)
        · intro _ h; cases h
      · constructor
        · intro hne
          exact Or.inr (Or.inr ⟨k, fun hk => hne (by rw [hk]), rfl⟩)
        · rintro (h | ⟨a, h⟩ | ⟨a, ha, h⟩)
          · cases h
          · cases h
          · cases h; exact fun heq => ha (by cases heq; rfl)
    rw [heq, Finset.prod_union hdisj, Finset.prod_singleton, Finset.prod_union hdisj2,
      Finset.prod_map, Finset.prod_map]
    rfl
  rw [hsplit]
  simp only [f, nodeVal]
  ring

private lemma q_term_eq_p_term (lam : ℝ) (hlam : 1 / 2 < lam) (N : ℕ) (n : Fin (N + 1)) :
    (rosengrenPoly lam N).eval (nodeVal lam N (Sum.inr (Sum.inr n))) /
        (∏ j ∈ (Finset.univ : Finset (NodeIdx N)).erase (Sum.inr (Sum.inr n)),
          (nodeVal lam N (Sum.inr (Sum.inr n)) - nodeVal lam N j)) =
      (rosengrenPoly lam N).eval (nodeVal lam N (Sum.inr (Sum.inl n))) /
        (∏ j ∈ (Finset.univ : Finset (NodeIdx N)).erase (Sum.inr (Sum.inl n)),
          (nodeVal lam N (Sum.inr (Sum.inl n)) - nodeVal lam N j)) := by
  set a : ℝ := lam - 1 / 2 with ha_def
  set pn : ℝ := (n.1 : ℝ) + lam
  have ha : a ≠ 0 := by rw [ha_def]; linarith
  have hpn : pn ≠ 0 := by positivity
  have hpk : ∀ k : Fin (N + 1), ((k.1 : ℝ) + lam) ≠ 0 := fun _ => by positivity
  have hnum : (rosengrenPoly lam N).eval (a ^ 2 / pn) =
      (a / pn) ^ (2 * N + 1) * (rosengrenPoly lam N).eval pn := by
    rw [eval_rosengrenPoly, eval_rosengrenPoly]
    have hlin : a ^ 2 / pn + a = (a / pn) * (pn + a) := by field_simp [hpn]; ring
    have hquad : ∏ k ∈ Finset.Icc 1 N,
        (-(a ^ 2 / pn) ^ 2 + ((k : ℝ) + 2 * lam) * (a ^ 2 / pn) - a ^ 2) =
        (a / pn) ^ (2 * N) *
          ∏ k ∈ Finset.Icc 1 N, (-pn ^ 2 + ((k : ℝ) + 2 * lam) * pn - a ^ 2) := by
      have hterm : ∀ k ∈ Finset.Icc 1 N,
          -(a ^ 2 / pn) ^ 2 + ((k : ℝ) + 2 * lam) * (a ^ 2 / pn) - a ^ 2 =
            (a / pn) ^ 2 * (-pn ^ 2 + ((k : ℝ) + 2 * lam) * pn - a ^ 2) := by
        intro k _
        field_simp [hpn]
        ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
      simp only [Nat.add_sub_cancel, ← pow_mul]
    rw [hlin, hquad]
    ring
  have hden :
      ∏ j ∈ (Finset.univ : Finset (NodeIdx N)).erase (Sum.inr (Sum.inr n)),
          (nodeVal lam N (Sum.inr (Sum.inr n)) - nodeVal lam N j) =
        (a / pn) ^ (2 * N + 1) *
          ∏ j ∈ (Finset.univ : Finset (NodeIdx N)).erase (Sum.inr (Sum.inl n)),
            (nodeVal lam N (Sum.inr (Sum.inl n)) - nodeVal lam N j) := by
    rw [nodeDenom_q, nodeDenom_p]
    change (a ^ 2 / pn - a) * (∏ k : Fin (N + 1), (a ^ 2 / pn - ((k.1 : ℝ) + lam))) *
        (∏ k ∈ Finset.univ.erase n, (a ^ 2 / pn - a ^ 2 / ((k.1 : ℝ) + lam))) =
      (a / pn) ^ (2 * N + 1) * ((pn - a) *
        (∏ k ∈ Finset.univ.erase n, (pn - ((k.1 : ℝ) + lam))) *
        (∏ k : Fin (N + 1), (pn - a ^ 2 / ((k.1 : ℝ) + lam))))
    have hf1 : a ^ 2 / pn - a = -(a / pn) * (pn - a) := by field_simp [hpn]; ring
    have hf2 : ∏ k : Fin (N + 1), (a ^ 2 / pn - ((k.1 : ℝ) + lam)) =
        ((-1 : ℝ) ^ (N + 1) * (∏ k : Fin (N + 1), ((k.1 : ℝ) + lam)) / pn ^ (N + 1)) *
          ∏ k : Fin (N + 1), (pn - a ^ 2 / ((k.1 : ℝ) + lam)) := by
      have ht : ∀ k : Fin (N + 1), a ^ 2 / pn - ((k.1 : ℝ) + lam) =
          (-(((k.1 : ℝ) + lam) / pn)) * (pn - a ^ 2 / ((k.1 : ℝ) + lam)) := by
        intro k
        have hk := hpk k
        field_simp [hpn, hk]
        ring
      simp_rw [ht, Finset.prod_mul_distrib, Finset.prod_neg, Finset.prod_div_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    have hf3 : ∏ k ∈ Finset.univ.erase n, (a ^ 2 / pn - a ^ 2 / ((k.1 : ℝ) + lam)) =
        ((-1 : ℝ) ^ N * a ^ (2 * N) /
          (pn ^ N * ∏ k ∈ Finset.univ.erase n, ((k.1 : ℝ) + lam))) *
          ∏ k ∈ Finset.univ.erase n, (pn - ((k.1 : ℝ) + lam)) := by
      have ht : ∀ k ∈ (Finset.univ : Finset (Fin (N + 1))).erase n,
          a ^ 2 / pn - a ^ 2 / ((k.1 : ℝ) + lam) =
            (-(a ^ 2 / (pn * ((k.1 : ℝ) + lam)))) * (pn - ((k.1 : ℝ) + lam)) := by
        intro k _
        have hk := hpk k
        field_simp [hpn, hk]
        ring
      rw [Finset.prod_congr rfl ht, Finset.prod_mul_distrib, Finset.prod_neg,
        Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ n), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel, ← pow_mul]
      ring
    have hsplit_p : ∏ k : Fin (N + 1), ((k.1 : ℝ) + lam) =
        pn * ∏ k ∈ Finset.univ.erase n, ((k.1 : ℝ) + lam) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun k : Fin (N + 1) => (k.1 : ℝ) + lam)
        (Finset.mem_univ n)]
    have hprod_ne : (∏ k ∈ (Finset.univ : Finset (Fin (N + 1))).erase n,
        ((k.1 : ℝ) + lam)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => hpk k
    rw [hf1, hf2, hf3, hsplit_p]
    have hsign : (-1 : ℝ) ^ (N + 1) * (-1 : ℝ) ^ N = -1 := by
      rw [← pow_add, show N + 1 + N = 2 * N + 1 by omega, pow_succ, pow_mul]
      norm_num
    set P_e : ℝ := ∏ k ∈ (Finset.univ : Finset (Fin (N + 1))).erase n, ((k.1 : ℝ) + lam)
    set Q1 : ℝ := ∏ k : Fin (N + 1), (pn - a ^ 2 / ((k.1 : ℝ) + lam))
    set Q2 : ℝ := ∏ k ∈ (Finset.univ : Finset (Fin (N + 1))).erase n, (pn - ((k.1 : ℝ) + lam))
    have hcoeff :
        -(a / pn) * ((-1 : ℝ) ^ (N + 1) * (pn * P_e) / pn ^ (N + 1)) *
          ((-1 : ℝ) ^ N * a ^ (2 * N) / (pn ^ N * P_e)) =
        (a / pn) ^ (2 * N + 1) := by
      have hre :
          -(a / pn) * ((-1 : ℝ) ^ (N + 1) * (pn * P_e) / pn ^ (N + 1)) *
            ((-1 : ℝ) ^ N * a ^ (2 * N) / (pn ^ N * P_e)) =
          -((-1 : ℝ) ^ (N + 1) * (-1 : ℝ) ^ N) * (a * a ^ (2 * N)) * (pn * P_e) /
            (pn * (pn ^ (N + 1) * pn ^ N) * P_e) := by
        rw [mul_div_mul_comm, mul_div_mul_comm]
        ring_nf
      rw [hre, hsign]
      have hpow_a : a * a ^ (2 * N) = a ^ (2 * N + 1) := by rw [pow_succ']
      have hpow_p : pn ^ (N + 1) * pn ^ N = pn ^ (2 * N + 1) := by
        rw [← pow_add, show N + 1 + N = 2 * N + 1 by omega]
      rw [hpow_a, hpow_p, div_pow]
      have hpn_pow : pn ^ (2 * N + 1) ≠ 0 := pow_ne_zero _ hpn
      field_simp [hpn, hprod_ne, hpn_pow]
    calc -(a / pn) * (pn - a) * (((-1 : ℝ) ^ (N + 1) * (pn * P_e) / pn ^ (N + 1)) * Q1) *
          (((-1 : ℝ) ^ N * a ^ (2 * N) / (pn ^ N * P_e)) * Q2)
        = (-(a / pn) * ((-1 : ℝ) ^ (N + 1) * (pn * P_e) / pn ^ (N + 1)) *
            ((-1 : ℝ) ^ N * a ^ (2 * N) / (pn ^ N * P_e))) * ((pn - a) * Q2 * Q1) := by ring
      _ = (a / pn) ^ (2 * N + 1) * ((pn - a) * Q2 * Q1) := by rw [hcoeff]
  change (rosengrenPoly lam N).eval (a ^ 2 / pn) / _ = (rosengrenPoly lam N).eval pn / _
  rw [hnum, hden]
  have hc : (a / pn) ^ (2 * N + 1) ≠ 0 := pow_ne_zero _ (div_ne_zero ha hpn)
  exact mul_div_mul_left _ _ hc

private lemma prod_fin_erase_sub (N : ℕ) (n : Fin (N + 1)) :
    ∏ k ∈ (Finset.univ : Finset (Fin (N + 1))).erase n, ((n.1 : ℝ) - (k.1 : ℝ)) =
      (-1 : ℝ) ^ (N - n.1) * (n.1.factorial : ℝ) * ((N - n.1).factorial : ℝ) := by
  have h1 : ∏ k ∈ (Finset.univ : Finset (Fin (N + 1))).erase n, ((n.1 : ℝ) - (k.1 : ℝ)) =
      ∏ k ∈ (Finset.range (N + 1)).erase n.1, ((n.1 : ℝ) - (k : ℝ)) := by
    refine Finset.prod_bij (fun k _ => k.1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_erase] at hk ⊢
      exact ⟨fun h => hk.1 (Fin.ext h), Finset.mem_range.mpr k.2⟩
    · intro k₁ _ k₂ _ h; exact Fin.ext h
    · intro m hm
      rw [Finset.mem_erase, Finset.mem_range] at hm
      exact ⟨⟨m, hm.2⟩,
        Finset.mem_erase.mpr ⟨fun h => hm.1 (congrArg Fin.val h), Finset.mem_univ _⟩, rfl⟩
    · intro _ _; rfl
  rw [h1]
  have hsplit : (Finset.range (N + 1)).erase n.1 =
      Finset.range n.1 ∪ Finset.Icc (n.1 + 1) N := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.range n.1) (Finset.Icc (n.1 + 1) N) := by
    simp only [Finset.disjoint_left, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.prod_union hdisj]
  have hleft : ∏ k ∈ Finset.range n.1, ((n.1 : ℝ) - (k : ℝ)) = (n.1.factorial : ℝ) := by
    have hbij : ∏ k ∈ Finset.range n.1, ((n.1 : ℝ) - (k : ℝ)) =
        ∏ j ∈ Finset.range n.1, ((j : ℝ) + 1) := by
      refine Finset.prod_bij (fun k _ => n.1 - 1 - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_range] at hk₁ hk₂; omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨n.1 - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk
        rw [Finset.mem_range] at hk
        have hnat : n.1 - 1 - k + 1 + k = n.1 := by omega
        have hcast : ((n.1 - 1 - k : ℕ) : ℝ) + 1 + (k : ℝ) = (n.1 : ℝ) := by exact_mod_cast hnat
        linarith
    rw [hbij]
    clear hbij
    induction n.1 with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
      push_cast; ring
  have hright : ∏ k ∈ Finset.Icc (n.1 + 1) N, ((n.1 : ℝ) - (k : ℝ)) =
      (-1 : ℝ) ^ (N - n.1) * ((N - n.1).factorial : ℝ) := by
    have hbij : ∏ k ∈ Finset.Icc (n.1 + 1) N, ((n.1 : ℝ) - (k : ℝ)) =
        ∏ j ∈ Finset.range (N - n.1), -((j : ℝ) + 1) := by
      refine Finset.prod_bij (fun k _ => k - (n.1 + 1)) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨n.1 + 1 + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hnat : k = n.1 + (k - (n.1 + 1) + 1) := by omega
        have hcast : (k : ℝ) = (n.1 : ℝ) + (((k - (n.1 + 1) : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
        linarith
    rw [hbij, Finset.prod_neg, Finset.card_range]
    congr 1
    clear hbij
    induction (N - n.1) with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
      push_cast; ring
  rw [hleft, hright]
  ring

private lemma factorial_eq_mul_prod_Icc (m N : ℕ) (hm : m ≤ N) :
    N.factorial = m.factorial * ∏ j ∈ Finset.Icc (m + 1) N, j := by
  induction N, hm using Nat.le_induction with
  | base =>
    rw [Finset.Icc_eq_empty (by omega)]
    simp
  | succ k hmk ih =>
    rw [Nat.factorial_succ, Finset.prod_Icc_succ_top (by omega), ih]
    ring

private lemma finite_rosengren_identity_gt_half (lam : ℝ) (hlam : 1 / 2 < lam) (N : ℕ) :
    wallisRatio N = 4 + ∑ n ∈ Finset.Icc 1 N, origTerm lam n * cutoffFactor lam N n := by
  set a : ℝ := lam - 1 / 2 with ha_def
  have ha : 0 < a := by rw [ha_def]; linarith
  have hpk : ∀ k : Fin (N + 1), 0 < (k.1 : ℝ) + lam := fun _ => by positivity
  have hcard : (Finset.univ : Finset (NodeIdx N)).card = 2 * N + 3 := by
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    omega
  have hdeg : (rosengrenPoly lam N).degree <
      (((Finset.univ : Finset (NodeIdx N)).card - 1 : ℕ) : WithBot ℕ) := by
    rw [hcard]
    exact rosengrenPoly_degree_lt lam N
  have hsum0 := sum_eval_div_prod_sub_eq_zero (Finset.univ : Finset (NodeIdx N))
    (nodeVal lam N) (nodeVal_injective lam hlam N).injOn (rosengrenPoly lam N) hdeg
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type] at hsum0
  have hsymm :
      ∑ k : Fin (N + 1),
        (rosengrenPoly lam N).eval (nodeVal lam N (Sum.inr (Sum.inr k))) /
          ∏ j ∈ Finset.univ.erase (Sum.inr (Sum.inr k)),
            (nodeVal lam N (Sum.inr (Sum.inr k)) - nodeVal lam N j) =
      ∑ k : Fin (N + 1),
        (rosengrenPoly lam N).eval (nodeVal lam N (Sum.inr (Sum.inl k))) /
          ∏ j ∈ Finset.univ.erase (Sum.inr (Sum.inl k)),
            (nodeVal lam N (Sum.inr (Sum.inl k)) - nodeVal lam N j) :=
    Finset.sum_congr rfl fun k _ => q_term_eq_p_term lam hlam N k
  rw [hsymm] at hsum0
  set Cscale : ℝ := (-1 : ℝ) ^ (N + 1) * ∏ k : Fin (N + 1), ((k.1 : ℝ) + lam)
  have hCne : Cscale ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Finset.prod_ne_zero_iff.mpr fun k _ => ne_of_gt (hpk k))
  have hsum_scaled :
      (rosengrenPoly lam N).eval (nodeVal lam N (Sum.inl ())) /
        (Cscale * ∏ j ∈ Finset.univ.erase (Sum.inl ()),
          (nodeVal lam N (Sum.inl ()) - nodeVal lam N j)) +
      2 * ∑ k : Fin (N + 1),
        (rosengrenPoly lam N).eval (nodeVal lam N (Sum.inr (Sum.inl k))) /
          (Cscale * ∏ j ∈ Finset.univ.erase (Sum.inr (Sum.inl k)),
            (nodeVal lam N (Sum.inr (Sum.inl k)) - nodeVal lam N j)) = 0 := by
    have hrew : ∀ (x y : ℝ), x / (Cscale * y) = (1 / Cscale) * (x / y) := fun x y => by ring
    simp_rw [hrew, ← Finset.mul_sum]
    have : (1 / Cscale) *
        ((rosengrenPoly lam N).eval (nodeVal lam N (Sum.inl ())) /
          ∏ j ∈ Finset.univ.erase (Sum.inl ()),
            (nodeVal lam N (Sum.inl ()) - nodeVal lam N j) +
        (∑ k : Fin (N + 1),
          (rosengrenPoly lam N).eval (nodeVal lam N (Sum.inr (Sum.inl k))) /
            ∏ j ∈ Finset.univ.erase (Sum.inr (Sum.inl k)),
              (nodeVal lam N (Sum.inr (Sum.inl k)) - nodeVal lam N j) +
        ∑ k : Fin (N + 1),
          (rosengrenPoly lam N).eval (nodeVal lam N (Sum.inr (Sum.inl k))) /
            ∏ j ∈ Finset.univ.erase (Sum.inr (Sum.inl k)),
              (nodeVal lam N (Sum.inr (Sum.inl k)) - nodeVal lam N j))) = 0 := by
      rw [hsum0, mul_zero]
    linarith
  have ha_eval :
      (rosengrenPoly lam N).eval (nodeVal lam N (Sum.inl ())) /
        (Cscale * ∏ j ∈ Finset.univ.erase (Sum.inl ()),
          (nodeVal lam N (Sum.inl ()) - nodeVal lam N j)) =
        2 * wallisRatio N := by
    rw [nodeDenom_a]
    change (rosengrenPoly lam N).eval a /
        (Cscale * ((∏ k : Fin (N + 1), (a - ((k.1 : ℝ) + lam))) *
          ∏ k : Fin (N + 1), (a - a ^ 2 / ((k.1 : ℝ) + lam)))) = 2 * wallisRatio N
    rw [eval_rosengrenPoly]
    have hnum_a :
        (N.factorial : ℝ) * (a + a) *
          ∏ k ∈ Finset.Icc 1 N, (-a ^ 2 + ((k : ℝ) + 2 * lam) * a - a ^ 2) =
        2 * a ^ (N + 1) * ((N.factorial : ℝ) * ∏ k ∈ Finset.Icc 1 N, ((k : ℝ) + 1)) := by
      have ht : ∀ k ∈ Finset.Icc 1 N,
          -a ^ 2 + ((k : ℝ) + 2 * lam) * a - a ^ 2 = a * ((k : ℝ) + 1) := by
        intro k _; dsimp only [a]; ring
      rw [Finset.prod_congr rfl ht, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
      simp only [Nat.add_sub_cancel]
      ring
    have hden_a :
        Cscale * ((∏ k : Fin (N + 1), (a - ((k.1 : ℝ) + lam))) *
          ∏ k : Fin (N + 1), (a - a ^ 2 / ((k.1 : ℝ) + lam))) =
        a ^ (N + 1) * ∏ k ∈ Finset.range (N + 1), ((k : ℝ) + 1 / 2) ^ 2 := by
      have hpair :
          (∏ k : Fin (N + 1), ((k.1 : ℝ) + lam)) *
            (∏ k : Fin (N + 1), (a - a ^ 2 / ((k.1 : ℝ) + lam))) =
          ∏ k : Fin (N + 1), (a * ((k.1 : ℝ) + 1 / 2)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        have hk := ne_of_gt (hpk k)
        dsimp only [a]
        field_simp [hk]
        ring
      have hneg : (-1 : ℝ) ^ (N + 1) * ∏ k : Fin (N + 1), (a - ((k.1 : ℝ) + lam)) =
          ∏ k : Fin (N + 1), ((k.1 : ℝ) + 1 / 2) := by
        have ht : ∀ k : Fin (N + 1), a - ((k.1 : ℝ) + lam) = -((k.1 : ℝ) + 1 / 2) := by
          intro k; dsimp only [a]; ring
        simp_rw [ht, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
        rw [← mul_assoc, ← pow_add, show N + 1 + (N + 1) = 2 * (N + 1) by omega, pow_mul]
        norm_num
      have hcalc :
          Cscale * ((∏ k : Fin (N + 1), (a - ((k.1 : ℝ) + lam))) *
            ∏ k : Fin (N + 1), (a - a ^ 2 / ((k.1 : ℝ) + lam))) =
          ((-1 : ℝ) ^ (N + 1) * ∏ k : Fin (N + 1), (a - ((k.1 : ℝ) + lam))) *
            ((∏ k : Fin (N + 1), ((k.1 : ℝ) + lam)) *
              ∏ k : Fin (N + 1), (a - a ^ 2 / ((k.1 : ℝ) + lam))) := by
        dsimp only [Cscale]; ring
      rw [hcalc, hneg, hpair, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      have hfin : (∏ k : Fin (N + 1), ((k.1 : ℝ) + 1 / 2)) *
            (∏ k : Fin (N + 1), ((k.1 : ℝ) + 1 / 2)) =
          ∏ k ∈ Finset.range (N + 1), ((k : ℝ) + 1 / 2) ^ 2 := by
        rw [← Finset.prod_mul_distrib]
        simp_rw [← sq]
        exact Fin.prod_univ_eq_prod_range (fun k => ((k : ℝ) + 1 / 2) ^ 2) (N + 1)
      calc (∏ k : Fin (N + 1), ((k.1 : ℝ) + 1 / 2)) *
            (a ^ (N + 1) * ∏ k : Fin (N + 1), ((k.1 : ℝ) + 1 / 2))
          = a ^ (N + 1) * ((∏ k : Fin (N + 1), ((k.1 : ℝ) + 1 / 2)) *
              (∏ k : Fin (N + 1), ((k.1 : ℝ) + 1 / 2))) := by ring
        _ = a ^ (N + 1) * ∏ k ∈ Finset.range (N + 1), ((k : ℝ) + 1 / 2) ^ 2 := by rw [hfin]
    rw [hnum_a, hden_a]
    unfold wallisRatio
    have ha_pow : a ^ (N + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt ha)
    have hden_ne : (∏ k ∈ Finset.range (N + 1), ((k : ℝ) + 1 / 2) ^ 2) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => by positivity
    field_simp [ha_pow, hden_ne]
  have hp_eval : ∀ n : Fin (N + 1),
      (rosengrenPoly lam N).eval (nodeVal lam N (Sum.inr (Sum.inl n))) /
        (Cscale * ∏ j ∈ Finset.univ.erase (Sum.inr (Sum.inl n)),
          (nodeVal lam N (Sum.inr (Sum.inl n)) - nodeVal lam N j)) =
      if n.1 = 0 then -4 else -(origTerm lam n.1 * cutoffFactor lam N n.1) := by
    intro n
    set pn : ℝ := (n.1 : ℝ) + lam
    set z2 : ℝ := sahaZ2 lam n.1
    have hpn : 0 < pn := hpk n
    have hpn_ne : pn ≠ 0 := ne_of_gt hpn
    have hz2_eq : z2 = a ^ 2 / pn - lam := sahaZ2_eq_hyperbola lam n.1 hpn_ne
    have hz2_neg : z2 < 0 := sahaZ2_neg_of_half_lt lam hlam n.1
    have hjz2_pos : ∀ j : ℕ, 0 < (j : ℝ) - z2 := fun j => by
      have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    rw [nodeDenom_p]
    change (rosengrenPoly lam N).eval pn /
        (Cscale * ((pn - a) *
          (∏ k ∈ Finset.univ.erase n, (pn - ((k.1 : ℝ) + lam))) *
          ∏ k : Fin (N + 1), (pn - a ^ 2 / ((k.1 : ℝ) + lam)))) = _
    rw [eval_rosengrenPoly]
    have hnum_p :
        (N.factorial : ℝ) * (pn + a) *
          ∏ k ∈ Finset.Icc 1 N, (-pn ^ 2 + ((k : ℝ) + 2 * lam) * pn - a ^ 2) =
        (N.factorial : ℝ) * (pn + a) * pn ^ N *
          ∏ k ∈ Finset.Icc 1 N, ((k : ℝ) - (n.1 : ℝ) - z2) := by
      have ht : ∀ k ∈ Finset.Icc 1 N,
          -pn ^ 2 + ((k : ℝ) + 2 * lam) * pn - a ^ 2 = pn * ((k : ℝ) - (n.1 : ℝ) - z2) := by
        intro k _
        rw [hz2_eq]
        dsimp only [pn]
        field_simp [hpn_ne]
        ring
      rw [Finset.prod_congr rfl ht, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
      simp only [Nat.add_sub_cancel]
      ring
    have hden_p :
        Cscale * ((pn - a) *
          (∏ k ∈ Finset.univ.erase n, (pn - ((k.1 : ℝ) + lam))) *
          ∏ k : Fin (N + 1), (pn - a ^ 2 / ((k.1 : ℝ) + lam))) =
        (-1 : ℝ) ^ (n.1 + 1) * (n.1.factorial : ℝ) * ((N - n.1).factorial : ℝ) *
          (pn - a) * pn ^ (N + 1) * ∏ j ∈ Finset.range (N + 1), ((j : ℝ) - z2) := by
      have hpair :
          (∏ k : Fin (N + 1), ((k.1 : ℝ) + lam)) *
            ∏ k : Fin (N + 1), (pn - a ^ 2 / ((k.1 : ℝ) + lam)) =
          pn ^ (N + 1) * ∏ j ∈ Finset.range (N + 1), ((j : ℝ) - z2) := by
        rw [← Finset.prod_mul_distrib]
        have ht : ∀ k : Fin (N + 1),
            ((k.1 : ℝ) + lam) * (pn - a ^ 2 / ((k.1 : ℝ) + lam)) = pn * ((k.1 : ℝ) - z2) := by
          intro k
          have hk := ne_of_gt (hpk k)
          rw [hz2_eq]
          field_simp [hk, hpn_ne]
          ring
        simp_rw [ht, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1
        exact Fin.prod_univ_eq_prod_range (fun j => (j : ℝ) - z2) (N + 1)
      have hsub : ∏ k ∈ (Finset.univ : Finset (Fin (N + 1))).erase n,
          (pn - ((k.1 : ℝ) + lam)) =
          (-1 : ℝ) ^ (N - n.1) * (n.1.factorial : ℝ) * ((N - n.1).factorial : ℝ) := by
        have ht : ∀ k ∈ (Finset.univ : Finset (Fin (N + 1))).erase n,
            pn - ((k.1 : ℝ) + lam) = (n.1 : ℝ) - (k.1 : ℝ) := fun k _ => by dsimp only [pn]; ring
        rw [Finset.prod_congr rfl ht, prod_fin_erase_sub]
      have hsign : (-1 : ℝ) ^ (N + 1) * (-1 : ℝ) ^ (N - n.1) = (-1 : ℝ) ^ (n.1 + 1) := by
        have hle : n.1 ≤ N := Nat.lt_succ_iff.mp n.2
        have h2 : (-1 : ℝ) ^ (N + 1) * (-1 : ℝ) ^ (N - n.1) =
            (-1 : ℝ) ^ (2 * (N - n.1) + (n.1 + 1)) := by
          rw [← pow_add]
          congr 1
          omega
        rw [h2, pow_add, pow_mul]
        norm_num
      have hcalc :
          Cscale * ((pn - a) *
            (∏ k ∈ Finset.univ.erase n, (pn - ((k.1 : ℝ) + lam))) *
            ∏ k : Fin (N + 1), (pn - a ^ 2 / ((k.1 : ℝ) + lam))) =
          ((-1 : ℝ) ^ (N + 1) * ∏ k ∈ Finset.univ.erase n, (pn - ((k.1 : ℝ) + lam))) *
            (pn - a) * ((∏ k : Fin (N + 1), ((k.1 : ℝ) + lam)) *
              ∏ k : Fin (N + 1), (pn - a ^ 2 / ((k.1 : ℝ) + lam))) := by
        dsimp only [Cscale]; ring
      rw [hcalc, hsub, hpair]
      calc (-1 : ℝ) ^ (N + 1) *
              ((-1) ^ (N - n.1) * (n.1.factorial : ℝ) * ((N - n.1).factorial : ℝ)) *
            (pn - a) * (pn ^ (N + 1) * ∏ j ∈ Finset.range (N + 1), ((j : ℝ) - z2))
          = ((-1 : ℝ) ^ (N + 1) * (-1) ^ (N - n.1)) * (n.1.factorial : ℝ) *
            ((N - n.1).factorial : ℝ) * (pn - a) * pn ^ (N + 1) *
            ∏ j ∈ Finset.range (N + 1), ((j : ℝ) - z2) := by ring
        _ = _ := by rw [hsign]
    rw [hnum_p, hden_p]
    have hpre : (pn + a) / (pn * (pn - a)) = 4 / (2 * (n.1 : ℝ) + 1) - 1 / pn := by
      have h2n1 : (2 * (n.1 : ℝ) + 1) ≠ 0 := by positivity
      have hpna : pn - a = (n.1 : ℝ) + 1 / 2 := by dsimp only [pn, a]; ring
      have hpna_ne : pn - a ≠ 0 := by rw [hpna]; positivity
      have h2pna : 2 * (pn - a) = 2 * (n.1 : ℝ) + 1 := by rw [hpna]; ring
      have hp_add : pn + a = 2 * pn - (pn - a) := by ring
      rw [hp_add, ← h2pna]
      field_simp [hpn_ne, hpna_ne]
      ring
    split_ifs with hn0
    · have hz2_0 : z2 = (1 - 4 * lam) / (4 * lam) := by
        dsimp only [z2, sahaZ2]; rw [hn0]; simp
      have hpn_0 : pn = lam := by dsimp only [pn]; rw [hn0]; simp
      have hprod_eq : ∏ j ∈ Finset.range (N + 1), ((j : ℝ) - z2) =
          (-z2) * ∏ k ∈ Finset.Icc 1 N, ((k : ℝ) - (n.1 : ℝ) - z2) := by
        rw [Finset.prod_range_eq_mul_Ico _ (Nat.succ_pos N)]
        have hIco : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := rfl
        rw [hIco]
        simp only [Nat.cast_zero, zero_sub, hn0, sub_zero]
      rw [hprod_eq, hn0]
      simp only [Nat.factorial_zero, Nat.sub_zero, zero_add, pow_one, Nat.cast_one,
        Nat.cast_zero, sub_zero]
      have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
      have hprod_ne : (∏ k ∈ Finset.Icc 1 N, ((k : ℝ) - z2)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ => ne_of_gt (hjz2_pos k)
      have hpna : pn - a ≠ 0 := by dsimp only [pn, a]; linarith [Nat.cast_nonneg (α := ℝ) n.1]
      have hz2_ne : z2 ≠ 0 := ne_of_lt hz2_neg
      have hlam_ne : lam ≠ 0 := by linarith
      have hstep :
          ((N.factorial : ℝ) * (pn + a) * pn ^ N * ∏ k ∈ Finset.Icc 1 N, ((k : ℝ) - z2)) /
            (-1 * 1 * (N.factorial : ℝ) * (pn - a) * pn ^ (N + 1) *
              (-z2 * ∏ k ∈ Finset.Icc 1 N, ((k : ℝ) - z2))) =
          ((pn + a) / (pn * (pn - a))) / z2 := by
        have hpow : pn ^ (N + 1) = pn ^ N * pn := pow_succ pn N
        rw [hpow]
        field_simp [hfac_ne, hprod_ne, hpn_ne, hpna, hz2_ne]
      rw [hstep, hpre, hn0, hpn_0, hz2_0]
      have h4lam : 1 - 4 * lam ≠ 0 := by linarith
      field_simp [hlam_ne, h4lam]
      ring
    · have hn1 : 1 ≤ n.1 := Nat.one_le_iff_ne_zero.mpr hn0
      have hnN : n.1 ≤ N := Nat.lt_succ_iff.mp n.2
      have hnum_split :
          ∏ k ∈ Finset.Icc 1 N, ((k : ℝ) - (n.1 : ℝ) - z2) =
            ((-1 : ℝ) ^ (n.1 - 1) * risingR (1 + z2) (n.1 - 1)) *
              ∏ j ∈ Finset.range (N - n.1 + 1), ((j : ℝ) - z2) := by
        have hIcc : Finset.Icc 1 N = Finset.Ico 1 n.1 ∪ Finset.Icc n.1 N := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
          omega
        have hdisj : Disjoint (Finset.Ico 1 n.1) (Finset.Icc n.1 N) := by
          simp only [Finset.disjoint_left, Finset.mem_Ico, Finset.mem_Icc]
          omega
        rw [hIcc, Finset.prod_union hdisj]
        congr 1
        · rw [risingR_eq_prod]
          have hbij : ∏ k ∈ Finset.Ico 1 n.1, ((k : ℝ) - (n.1 : ℝ) - z2) =
              ∏ m ∈ Finset.range (n.1 - 1), -(1 + z2 + (m : ℝ)) := by
            refine Finset.prod_bij (fun k _ => n.1 - 1 - k) ?_ ?_ ?_ ?_
            · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
            · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Ico] at hk₁ hk₂; omega
            · intro m hm
              rw [Finset.mem_range] at hm
              exact ⟨n.1 - 1 - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro k hk
              rw [Finset.mem_Ico] at hk
              have hnat : n.1 - 1 - k + 1 + k = n.1 := by omega
              have hcast : ((n.1 - 1 - k : ℕ) : ℝ) + 1 + (k : ℝ) = (n.1 : ℝ) := by
                exact_mod_cast hnat
              linarith
          rw [hbij, Finset.prod_neg, Finset.card_range]
        · refine Finset.prod_bij (fun k _ => k - n.1) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
          · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
          · intro j hj
            rw [Finset.mem_range] at hj
            exact ⟨j + n.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk
            rw [Finset.mem_Icc] at hk
            have hnat : k = k - n.1 + n.1 := by omega
            have hcast : (k : ℝ) = ((k - n.1 : ℕ) : ℝ) + (n.1 : ℝ) := by exact_mod_cast hnat
            linarith
      have hden_split :
          ∏ j ∈ Finset.range (N + 1), ((j : ℝ) - z2) =
            (∏ j ∈ Finset.range (N - n.1 + 1), ((j : ℝ) - z2)) *
              ∏ j ∈ Finset.Icc (N - n.1 + 1) N, ((j : ℝ) - z2) := by
        have hR : Finset.range (N + 1) =
            Finset.range (N - n.1 + 1) ∪ Finset.Icc (N - n.1 + 1) N := by
          ext j
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
          omega
        have hdisj : Disjoint (Finset.range (N - n.1 + 1)) (Finset.Icc (N - n.1 + 1) N) := by
          simp only [Finset.disjoint_left, Finset.mem_range, Finset.mem_Icc]
          omega
        rw [hR, Finset.prod_union hdisj]
      have hfac_split :
          (N.factorial : ℝ) = ((N - n.1).factorial : ℝ) *
            ∏ j ∈ Finset.Icc (N - n.1 + 1) N, (j : ℝ) := by
        have hnat := factorial_eq_mul_prod_Icc (N - n.1) N (Nat.sub_le N n.1)
        have hcast : (N.factorial : ℝ) =
            (((N - n.1).factorial * ∏ j ∈ Finset.Icc (N - n.1 + 1) N, j : ℕ) : ℝ) := by
          exact_mod_cast hnat
        simpa only [Nat.cast_mul, Nat.cast_prod] using hcast
      have hsign2 : (-1 : ℝ) ^ (n.1 - 1) = (-1 : ℝ) ^ (n.1 + 1) := by
        have : n.1 + 1 = (n.1 - 1) + 2 := by omega
        rw [this, pow_add]
        norm_num
      have htail_ne : (∏ j ∈ Finset.range (N - n.1 + 1), ((j : ℝ) - z2)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => ne_of_gt (hjz2_pos j)
      have hcut_ne : (∏ j ∈ Finset.Icc (N - n.1 + 1) N, ((j : ℝ) - z2)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => ne_of_gt (hjz2_pos j)
      have hfacn_ne : (n.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n.1)
      have hfacN_ne : ((N - n.1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - n.1))
      have hpna : pn - a ≠ 0 := by dsimp only [pn, a]; linarith [Nat.cast_nonneg (α := ℝ) n.1]
      have hsign_ne : (-1 : ℝ) ^ (n.1 + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [hnum_split, hden_split, hfac_split, hsign2]
      unfold origTerm cutoffFactor
      rw [← one_add_sahaZ2 lam n.1 hpn_ne, Finset.prod_div_distrib]
      have hpow : pn ^ (N + 1) = pn ^ N * pn := pow_succ pn N
      rw [hpow]
      have hmain :
          ((N - n.1).factorial : ℝ) * (∏ j ∈ Finset.Icc (N - n.1 + 1) N, (j : ℝ)) * (pn + a) *
              pn ^ N * ((-1 : ℝ) ^ (n.1 + 1) * risingR (1 + z2) (n.1 - 1) *
                ∏ j ∈ Finset.range (N - n.1 + 1), ((j : ℝ) - z2)) /
            ((-1 : ℝ) ^ (n.1 + 1) * (n.1.factorial : ℝ) * ((N - n.1).factorial : ℝ) *
              (pn - a) * (pn ^ N * pn) *
              ((∏ j ∈ Finset.range (N - n.1 + 1), ((j : ℝ) - z2)) *
                ∏ j ∈ Finset.Icc (N - n.1 + 1) N, ((j : ℝ) - z2))) =
          ((pn + a) / (pn * (pn - a))) * (1 / (n.1.factorial : ℝ)) * risingR (1 + z2) (n.1 - 1) *
            ((∏ j ∈ Finset.Icc (N - n.1 + 1) N, (j : ℝ)) /
              ∏ j ∈ Finset.Icc (N - n.1 + 1) N, ((j : ℝ) - z2)) := by
        field_simp [hfacN_ne, hfacn_ne, hsign_ne, hpn_ne, hpna, htail_ne, hcut_ne]
      rw [hmain, hpre]
      dsimp only [z2, pn]
      ring
  rw [ha_eval] at hsum_scaled
  simp_rw [hp_eval] at hsum_scaled
  have hfin_sum :
      ∑ k : Fin (N + 1),
        (if k.1 = 0 then (-4 : ℝ) else -(origTerm lam k.1 * cutoffFactor lam N k.1)) =
      -4 - ∑ n ∈ Finset.Icc 1 N, origTerm lam n * cutoffFactor lam N n := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    have hshift :
        ∑ x : Fin N, -(origTerm lam (x.1 + 1) * cutoffFactor lam N (x.1 + 1)) =
          -∑ n ∈ Finset.Icc 1 N, origTerm lam n * cutoffFactor lam N n := by
      rw [Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_bij (fun x _ => x.1 + 1) ?_ ?_ ?_ ?_
      · intro x _; rw [Finset.mem_Icc]; omega
      · intro x₁ _ x₂ _ h; exact Fin.ext (by omega)
      · intro m hm
        rw [Finset.mem_Icc] at hm
        exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro _ _; rfl
    rw [hshift]
    ring
  rw [hfin_sum] at hsum_scaled
  linarith

private noncomputable def termCutoffNumPoly (N n : ℕ) : ℝ[X] :=
  C (4 * (n.factorial : ℝ)) * (C (2 * (n : ℝ) + 1) - C 4 * (C (n : ℝ) + X)) *
    (∏ k ∈ Finset.range (n - 1),
      (C ((2 * (n : ℝ) + 1) ^ 2) - C (4 * (n : ℝ)) * (C (n : ℝ) + X) +
        C (4 * (k : ℝ)) * (C (n : ℝ) + X))) *
    (∏ j ∈ Finset.Icc (N - n + 1) N, C (4 * (j : ℝ)) * (C (n : ℝ) + X))

private noncomputable def termCutoffDenPoly (N n : ℕ) : ℝ[X] :=
  C (4 * (n.factorial : ℝ) ^ 2 * (2 * (n : ℝ) + 1)) * (C (n : ℝ) + X) *
    (C 4 * (C (n : ℝ) + X)) ^ (n - 1) *
    ∏ j ∈ Finset.Icc (N - n + 1) N,
      (C (4 * (j : ℝ)) * (C (n : ℝ) + X) + C (4 * ((n : ℝ) + 1)) * X - C 1)

private lemma termCutoffDenPoly_eval_pos (N n : ℕ) (hn : 1 ≤ n)
    (lam : ℝ) (hlam : 0 < lam) :
    0 < (termCutoffDenPoly N n).eval lam := by
  unfold termCutoffDenPoly
  simp only [eval_mul, eval_C, eval_add, eval_X, eval_pow, eval_prod, eval_sub]
  have h1 : 0 < 4 * (n.factorial : ℝ) ^ 2 * (2 * (n : ℝ) + 1) := by
    have : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    positivity
  have h2 : 0 < (n : ℝ) + lam := by positivity
  have h3 : 0 < (4 * ((n : ℝ) + lam)) ^ (n - 1) := by positivity
  have h4 : 0 < ∏ j ∈ Finset.Icc (N - n + 1) N,
      (4 * (j : ℝ) * ((n : ℝ) + lam) + 4 * ((n : ℝ) + 1) * lam - 1) := by
    refine Finset.prod_pos fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  positivity

private lemma origTerm_mul_cutoffFactor_eq_poly_div (N n : ℕ) (hn : 1 ≤ n)
    (lam : ℝ) (hlam : 0 < lam) :
    origTerm lam n * cutoffFactor lam N n =
      (termCutoffNumPoly N n).eval lam / (termCutoffDenPoly N n).eval lam := by
  have hnl : (n : ℝ) + lam ≠ 0 := by positivity
  have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h4nl : 4 * ((n : ℝ) + lam) ≠ 0 := by positivity
  unfold origTerm cutoffFactor termCutoffNumPoly termCutoffDenPoly
  rw [risingR_eq_prod]
  simp only [eval_mul, eval_C, eval_add, eval_X, eval_pow, eval_prod, eval_sub]
  have hris :
      ∏ k ∈ Finset.range (n - 1),
        ((2 * (n : ℝ) + 1) ^ 2 / (4 * ((n : ℝ) + lam)) - (n : ℝ) + (k : ℝ)) =
      (∏ k ∈ Finset.range (n - 1),
        ((2 * (n : ℝ) + 1) ^ 2 - 4 * (n : ℝ) * ((n : ℝ) + lam) +
          4 * (k : ℝ) * ((n : ℝ) + lam))) /
        (4 * ((n : ℝ) + lam)) ^ (n - 1) := by
    have ht : ∀ k ∈ Finset.range (n - 1),
        (2 * (n : ℝ) + 1) ^ 2 / (4 * ((n : ℝ) + lam)) - (n : ℝ) + (k : ℝ) =
        ((2 * (n : ℝ) + 1) ^ 2 - 4 * (n : ℝ) * ((n : ℝ) + lam) +
          4 * (k : ℝ) * ((n : ℝ) + lam)) / (4 * ((n : ℝ) + lam)) := by
      intro k _
      field_simp [h4nl]
    rw [Finset.prod_congr rfl ht, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  have hcut :
      ∏ j ∈ Finset.Icc (N - n + 1) N, (j : ℝ) / ((j : ℝ) - sahaZ2 lam n) =
      (∏ j ∈ Finset.Icc (N - n + 1) N, (4 * (j : ℝ) * ((n : ℝ) + lam))) /
        ∏ j ∈ Finset.Icc (N - n + 1) N,
          (4 * (j : ℝ) * ((n : ℝ) + lam) + 4 * ((n : ℝ) + 1) * lam - 1) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hq_pos : 0 < 4 * (j : ℝ) * ((n : ℝ) + lam) + 4 * ((n : ℝ) + 1) * lam - 1 := by nlinarith
    have hq_ne : 4 * (j : ℝ) * ((n : ℝ) + lam) + 4 * ((n : ℝ) + 1) * lam - 1 ≠ 0 := ne_of_gt hq_pos
    have hjz_ne : (j : ℝ) - sahaZ2 lam n ≠ 0 := by
      have hz := sahaZ2_lt_quarter lam hlam n hn
      linarith
    unfold sahaZ2 at hjz_ne ⊢
    field_simp [h4nl, hq_ne, hjz_ne]
    ring
  rw [hris, hcut]
  have hqprod_ne : (∏ j ∈ Finset.Icc (N - n + 1) N,
      (4 * (j : ℝ) * ((n : ℝ) + lam) + 4 * ((n : ℝ) + 1) * lam - 1)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  field_simp [hfac, hnl, h2n1, h4nl, hqprod_ne]

private lemma finite_rosengren_identity (lam : ℝ) (hlam : 0 < lam) (N : ℕ) :
    wallisRatio N = 4 + ∑ n ∈ Finset.Icc 1 N, origTerm lam n * cutoffFactor lam N n := by
  let D : ℝ[X] := ∏ n ∈ Finset.Icc 1 N, termCutoffDenPoly N n
  let E : ℝ[X] := C (wallisRatio N - 4) * D -
    ∑ n ∈ Finset.Icc 1 N,
      termCutoffNumPoly N n * ∏ m ∈ (Finset.Icc 1 N).erase n, termCutoffDenPoly N m
  have hEval : ∀ x : ℝ, 0 < x →
      E.eval x = D.eval x *
        (wallisRatio N - (4 + ∑ n ∈ Finset.Icc 1 N, origTerm x n * cutoffFactor x N n)) := by
    intro x hx
    have hDpos : ∀ n ∈ Finset.Icc 1 N, (termCutoffDenPoly N n).eval x ≠ 0 := fun n hn => by
      rw [Finset.mem_Icc] at hn
      exact ne_of_gt (termCutoffDenPoly_eval_pos N n hn.1 x hx)
    have hDne : D.eval x ≠ 0 := by
      dsimp only [D]
      rw [eval_prod]
      exact Finset.prod_ne_zero_iff.mpr hDpos
    have hsum :
        (∑ n ∈ Finset.Icc 1 N,
          (termCutoffNumPoly N n).eval x *
            ∏ m ∈ (Finset.Icc 1 N).erase n, (termCutoffDenPoly N m).eval x) =
        D.eval x * ∑ n ∈ Finset.Icc 1 N, origTerm x n * cutoffFactor x N n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      rw [origTerm_mul_cutoffFactor_eq_poly_div N n hn.1 x hx]
      have hsplit : D.eval x = (termCutoffDenPoly N n).eval x *
          ∏ m ∈ (Finset.Icc 1 N).erase n, (termCutoffDenPoly N m).eval x := by
        dsimp only [D]
        rw [eval_prod, ← Finset.mul_prod_erase (Finset.Icc 1 N)
          (fun m => (termCutoffDenPoly N m).eval x) (Finset.mem_Icc.mpr hn)]
      have hne := hDpos n (Finset.mem_Icc.mpr hn)
      rw [hsplit]
      field_simp [hne]
    dsimp only [E]
    simp only [eval_sub, eval_mul, eval_C, eval_finsetSum, eval_prod]
    rw [hsum]
    ring
  have hE0 : E = 0 := by
    by_contra hEne
    have hfin := Polynomial.finite_setOfPred_isRoot hEne
    have hsub : Set.Ioi (1 / 2 : ℝ) ⊆ { x : ℝ | E.IsRoot x } := by
      intro x hx
      rw [Set.mem_Ioi] at hx
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hEval x (by linarith),
        finite_rosengren_identity_gt_half x hx N, sub_self, mul_zero]
    exact (Set.Ioi_infinite (1 / 2 : ℝ)) (hfin.subset hsub)
  have h0 : E.eval lam = 0 := by rw [hE0, eval_zero]
  rw [hEval lam hlam] at h0
  have hDne : D.eval lam ≠ 0 := by
    dsimp only [D]
    rw [eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    exact ne_of_gt (termCutoffDenPoly_eval_pos N n hn.1 lam hlam)
  have hsub0 := (mul_eq_zero.mp h0).resolve_left hDne
  linarith

private lemma abs_origTerm_le_const_div_sq (lam : ℝ) (hlam : 0 < lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → |origTerm lam n| ≤ C / (n : ℝ) ^ 2 := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / (4 * lam))
  obtain ⟨K, hK⟩ := exists_nat_gt lam
  set B : ℝ := ∏ k ∈ Finset.range K, (lam + (k : ℝ) + 1) / ((k : ℝ) + 1)
  have hB_nonneg : 0 ≤ B := Finset.prod_nonneg fun k _ => by positivity
  have htail : ∀ n : ℕ, max (max N₀ (K + 2)) 1 ≤ n →
      |origTerm lam n| ≤ (3 * B) / (n : ℝ) ^ 2 := by
    intro n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnN₀ : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hnK2 : K + 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hnl : (n : ℝ) + lam ≠ 0 := by positivity
    unfold origTerm
    rw [← one_add_sahaZ2 lam n hnl, risingR_eq_prod]
    have hz_nonpos : sahaZ2 lam n ≤ 0 := by
      unfold sahaZ2
      have hden : 0 < 4 * ((n : ℝ) + lam) := by positivity
      apply div_nonpos_of_nonpos_of_nonneg _ hden.le
      have h1 : 1 / (4 * lam) < (n : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hnN₀)
      have h2 : 1 < 4 * lam * (n : ℝ) := by
        have h4lam : 0 < 4 * lam := by positivity
        have := (div_lt_iff₀ h4lam).mp h1
        linarith
      nlinarith
    have hz_ge : -lam ≤ sahaZ2 lam n := sahaZ2_ge_neg lam hlam n
    have hpref : |1 / ((n : ℝ) + lam) - 4 / (2 * (n : ℝ) + 1)| ≤ 3 / (n : ℝ) := by
      have h1 : 1 / ((n : ℝ) + lam) ≤ 1 / (n : ℝ) :=
        one_div_le_one_div_of_le hn_pos (by linarith)
      have h2 : 4 / (2 * (n : ℝ) + 1) ≤ 2 / (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hn_pos]
        linarith
      have h1_nn : 0 ≤ 1 / ((n : ℝ) + lam) := by positivity
      have h2_nn : 0 ≤ 4 / (2 * (n : ℝ) + 1) := by positivity
      have h3_eq : 1 / (n : ℝ) + 2 / (n : ℝ) = 3 / (n : ℝ) := by ring
      rw [abs_le]
      constructor <;> linarith
    have hfac_eq : (n.factorial : ℝ) = (n : ℝ) * ∏ k ∈ Finset.range (n - 1), ((k : ℝ) + 1) := by
      have hnat : n.factorial = n * (n - 1).factorial := by
        cases n with
        | zero => omega
        | succ m => simp [Nat.factorial_succ]
      have hprod : ((n - 1).factorial : ℝ) = ∏ k ∈ Finset.range (n - 1), ((k : ℝ) + 1) := by
        induction (n - 1) with
        | zero => simp
        | succ m ih =>
          rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ]
          push_cast; ring
      rw [← hprod]
      exact_mod_cast hnat
    have hpoch : |∏ k ∈ Finset.range (n - 1), (1 + sahaZ2 lam n + (k : ℝ))| / (n.factorial : ℝ) ≤
        B / (n : ℝ) := by
      rw [hfac_eq, Finset.abs_prod]
      have hprod_pos : 0 < ∏ k ∈ Finset.range (n - 1), ((k : ℝ) + 1) :=
        Finset.prod_pos fun k _ => by positivity
      have hdiv_eq :
          (∏ k ∈ Finset.range (n - 1), |1 + sahaZ2 lam n + (k : ℝ)|) /
            ((n : ℝ) * ∏ k ∈ Finset.range (n - 1), ((k : ℝ) + 1)) =
          (1 / (n : ℝ)) *
            ∏ k ∈ Finset.range (n - 1), (|1 + sahaZ2 lam n + (k : ℝ)| / ((k : ℝ) + 1)) := by
        rw [Finset.prod_div_distrib]
        field_simp [ne_of_gt hn_pos, ne_of_gt hprod_pos]
      rw [hdiv_eq]
      have hK_le : K ≤ n - 1 := by omega
      have hsplit : Finset.range (n - 1) = Finset.range K ∪ Finset.Ico K (n - 1) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range K) (Finset.Ico K (n - 1)) := by
        simp only [Finset.disjoint_left, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [hsplit, Finset.prod_union hdisj]
      have hhead :
          ∏ k ∈ Finset.range K, (|1 + sahaZ2 lam n + (k : ℝ)| / ((k : ℝ) + 1)) ≤ B := by
        refine Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ => ?_
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [abs_le]
        constructor <;> linarith
      have htail_le :
          ∏ k ∈ Finset.Ico K (n - 1), (|1 + sahaZ2 lam n + (k : ℝ)| / ((k : ℝ) + 1)) ≤ 1 := by
        refine Finset.prod_le_one₀ (fun k _ => by positivity) fun k hk => ?_
        rw [Finset.mem_Ico] at hk
        rw [div_le_one (by positivity)]
        have hkK : lam < (k : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast hk.1)
        rw [abs_of_nonneg (by linarith)]
        linarith
      calc (1 / (n : ℝ)) *
            ((∏ k ∈ Finset.range K, (|1 + sahaZ2 lam n + (k : ℝ)| / ((k : ℝ) + 1))) *
              ∏ k ∈ Finset.Ico K (n - 1), (|1 + sahaZ2 lam n + (k : ℝ)| / ((k : ℝ) + 1)))
          ≤ (1 / (n : ℝ)) * (B * 1) := by
            gcongr
        _ = B / (n : ℝ) := by ring
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n.factorial : ℝ))]
    have hrearr :
        (1 / (n.factorial : ℝ)) * |1 / ((n : ℝ) + lam) - 4 / (2 * (n : ℝ) + 1)| *
          |∏ k ∈ Finset.range (n - 1), (1 + sahaZ2 lam n + (k : ℝ))| =
        |1 / ((n : ℝ) + lam) - 4 / (2 * (n : ℝ) + 1)| *
          (|∏ k ∈ Finset.range (n - 1), (1 + sahaZ2 lam n + (k : ℝ))| / (n.factorial : ℝ)) := by
      ring
    rw [hrearr]
    calc |1 / ((n : ℝ) + lam) - 4 / (2 * (n : ℝ) + 1)| *
            (|∏ k ∈ Finset.range (n - 1), (1 + sahaZ2 lam n + (k : ℝ))| / (n.factorial : ℝ))
        ≤ (3 / (n : ℝ)) * (B / (n : ℝ)) :=
          mul_le_mul hpref hpoch (by positivity) (by positivity)
      _ = (3 * B) / (n : ℝ) ^ 2 := by ring
  set M : ℕ := max (max N₀ (K + 2)) 1
  set C : ℝ := max (3 * B) (∑ k ∈ Finset.range M, |origTerm lam k| * (k : ℝ) ^ 2)
  refine ⟨C, le_trans (by positivity : (0 : ℝ) ≤ 3 * B) (le_max_left _ _), fun n hn => ?_⟩
  by_cases hM : M ≤ n
  · exact (htail n hM).trans (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · push Not at hM
    have hle : |origTerm lam n| * (n : ℝ) ^ 2 ≤ C := by
      calc |origTerm lam n| * (n : ℝ) ^ 2
          ≤ ∑ k ∈ Finset.range M, |origTerm lam k| * (k : ℝ) ^ 2 :=
            Finset.single_le_sum (f := fun k : ℕ => |origTerm lam k| * (k : ℝ) ^ 2)
              (fun k _ => by positivity) (Finset.mem_range.mpr hM)
        _ ≤ C := le_max_right _ _
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      positivity
    exact (le_div_iff₀ hn_pos).mpr hle

theorem sahaSinha_summable_abs (lam : ℝ) (hlam : 0 < lam) :
    Summable (fun n : ℕ => |origTerm lam (n + 1)|) := by
  obtain ⟨C, _, hC⟩ := abs_origTerm_le_const_div_sq lam hlam
  have hbase : Summable (fun n : ℕ => C / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    have h2 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have hshift : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
      h2.comp_injective Nat.succ_injective
    simpa only [mul_one_div] using hshift.mul_left C
  exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun n => hC (n + 1) (Nat.succ_pos n)) hbase

theorem sahaSinha_summable (lam : ℝ) (hlam : 0 < lam) :
    Summable (fun n : ℕ => origTerm lam (n + 1)) :=
  (sahaSinha_summable_abs lam hlam).of_abs

private lemma tendsto_cutoffFactor (lam : ℝ) (hlam : 0 < lam) (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (fun N : ℕ => cutoffFactor lam N n) atTop (nhds 1) := by
  have hrew : ∀ᶠ N : ℕ in atTop,
      cutoffFactor lam N n =
        ∏ m ∈ Finset.range n,
          (((N - m : ℕ) : ℝ) / (((N - m : ℕ) : ℝ) - sahaZ2 lam n)) := by
    filter_upwards [Filter.eventually_ge_atTop n] with N hN
    unfold cutoffFactor
    refine Finset.prod_bij (fun j _ => N - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro m hm
      rw [Finset.mem_range] at hm
      exact ⟨N - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hjeq : N - (N - j) = j := by omega
      rw [hjeq]
  refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
  have h1 : (1 : ℝ) = ∏ _m ∈ Finset.range n, (1 : ℝ) := by simp
  rw [h1]
  refine tendsto_finsetProd (Finset.range n) fun m _ => ?_
  have hsub : Tendsto (fun N : ℕ => ((N - m : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat m)
  have hquot : Tendsto (fun N : ℕ => sahaZ2 lam n / ((N - m : ℕ) : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsub
  have hinv : Tendsto (fun N : ℕ => (1 - sahaZ2 lam n / ((N - m : ℕ) : ℝ))⁻¹) atTop (nhds 1) := by
    have := (tendsto_const_nhds.sub hquot).inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
    simpa only [sub_zero, inv_one] using this
  refine hinv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (m + 1)] with N hN
  have hNm : (0 : ℝ) < ((N - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - m)
  have hNm_ne : ((N - m : ℕ) : ℝ) ≠ 0 := ne_of_gt hNm
  have hz_ne : ((N - m : ℕ) : ℝ) - sahaZ2 lam n ≠ 0 := by
    have hz := sahaZ2_lt_quarter lam hlam n hn
    have hge : (1 : ℝ) ≤ ((N - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N - m)
    linarith
  field_simp [hNm_ne, hz_ne]

private lemma cutoffFactor_bound_of_z2_nonpos (lam : ℝ) (N n : ℕ)
    (hz : sahaZ2 lam n ≤ 0) :
    0 ≤ cutoffFactor lam N n ∧ cutoffFactor lam N n ≤ 1 := by
  unfold cutoffFactor
  constructor
  · refine Finset.prod_nonneg fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hden : 0 < (j : ℝ) - sahaZ2 lam n := by linarith
    exact div_nonneg hj_pos.le hden.le
  · refine Finset.prod_le_one₀ (fun j hj => ?_) fun j hj => ?_
    · rw [Finset.mem_Icc] at hj
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      exact div_nonneg hj_pos.le (by linarith)
    · rw [Finset.mem_Icc] at hj
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      exact (div_le_one (by linarith)).mpr (by linarith)

private lemma tendsto_sahaSinha_cutoff_sum (lam : ℝ) (hlam : 0 < lam) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, origTerm lam n * cutoffFactor lam N n)
      atTop (nhds (∑' n : ℕ, origTerm lam (n + 1))) := by
  have hsum_abs := sahaSinha_summable_abs lam hlam
  have hsum := sahaSinha_summable lam hlam
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / (4 * lam))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_lim : Tendsto (fun M : ℕ => ∑' k : ℕ, |origTerm lam (k + M + 1)|) atTop (nhds 0) := by
    have h := hsum_abs.hasSum.tendsto_sum_nat
    have hsub : Tendsto (fun M : ℕ => (∑' n : ℕ, |origTerm lam (n + 1)|) -
        ∑ n ∈ Finset.range M, |origTerm lam (n + 1)|) atTop (nhds 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := ∑' n : ℕ, |origTerm lam (n + 1)|)).sub h
    refine hsub.congr fun M => ?_
    have heq := hsum_abs.sum_add_tsum_nat_add M
    linarith
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / 4) (by linarith)
  set M : ℕ := max M₁ N₀
  have htail_M : ∑' k : ℕ, |origTerm lam (k + M + 1)| < ε / 4 := by
    have h := hM₁ M (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => abs_nonneg _)] at h
    exact h
  have hhead_lim :
      Tendsto (fun N : ℕ => ∑ k ∈ Finset.range M,
          origTerm lam (k + 1) * cutoffFactor lam N (k + 1))
        atTop (nhds (∑ k ∈ Finset.range M, origTerm lam (k + 1))) := by
    refine tendsto_finsetSum (Finset.range M) fun k _ => ?_
    simpa only [mul_one] using
      tendsto_const_nhds.mul (tendsto_cutoffFactor lam hlam (k + 1) (Nat.succ_pos k))
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hhead_lim) (ε / 2) (by linarith)
  refine ⟨max N₁ M, fun N hN => ?_⟩
  have hNM : M ≤ N := le_trans (le_max_right _ _) hN
  have hNN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hIcc_eq : ∑ n ∈ Finset.Icc 1 N, origTerm lam n * cutoffFactor lam N n =
      ∑ k ∈ Finset.range N, origTerm lam (k + 1) * cutoffFactor lam N (k + 1) := by
    refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
    · intro n₁ hn₁ n₂ hn₂ h; rw [Finset.mem_Icc] at hn₁ hn₂; omega
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn
      rw [Finset.mem_Icc] at hn
      have : n - 1 + 1 = n := by omega
      rw [this]
  rw [hIcc_eq]
  have hsplit_fin :
      ∑ k ∈ Finset.range N, origTerm lam (k + 1) * cutoffFactor lam N (k + 1) =
        (∑ k ∈ Finset.range M, origTerm lam (k + 1) * cutoffFactor lam N (k + 1)) +
        ∑ k ∈ Finset.Ico M N, origTerm lam (k + 1) * cutoffFactor lam N (k + 1) := by
    rw [← Finset.sum_range_add_sum_Ico _ hNM]
  have hsplit_tsum :
      ∑' n : ℕ, origTerm lam (n + 1) =
        (∑ k ∈ Finset.range M, origTerm lam (k + 1)) +
        ∑' k : ℕ, origTerm lam (k + M + 1) :=
    (hsum.sum_add_tsum_nat_add M).symm
  rw [Real.dist_eq, hsplit_fin, hsplit_tsum]
  have hhead_err :
      |(∑ k ∈ Finset.range M, origTerm lam (k + 1) * cutoffFactor lam N (k + 1)) -
        ∑ k ∈ Finset.range M, origTerm lam (k + 1)| < ε / 2 := by
    simpa only [Real.dist_eq] using hN₁ N hNN₁
  have htail_fin_err :
      |∑ k ∈ Finset.Ico M N, origTerm lam (k + 1) * cutoffFactor lam N (k + 1)| ≤
        ∑' k : ℕ, |origTerm lam (k + M + 1)| := by
    calc |∑ k ∈ Finset.Ico M N, origTerm lam (k + 1) * cutoffFactor lam N (k + 1)|
        ≤ ∑ k ∈ Finset.Ico M N, |origTerm lam (k + 1) * cutoffFactor lam N (k + 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico M N, |origTerm lam (k + 1)| := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_Ico] at hk
        have hz_nonpos : sahaZ2 lam (k + 1) ≤ 0 := by
          unfold sahaZ2
          have hden : 0 < 4 * (((k + 1 : ℕ) : ℝ) + lam) := by positivity
          apply div_nonpos_of_nonpos_of_nonneg _ hden.le
          have hkN₀ : N₀ ≤ k + 1 := by omega
          have h1 : 1 / (4 * lam) < ((k + 1 : ℕ) : ℝ) :=
            lt_of_lt_of_le hN₀ (by exact_mod_cast hkN₀)
          have h2 : 1 < 4 * lam * ((k + 1 : ℕ) : ℝ) := by
            have h4lam : 0 < 4 * lam := by positivity
            have := (div_lt_iff₀ h4lam).mp h1
            linarith
          nlinarith
        have ⟨hc0, hc1⟩ := cutoffFactor_bound_of_z2_nonpos lam N (k + 1) hz_nonpos
        rw [abs_mul, abs_of_nonneg hc0]
        exact mul_le_of_le_one_right (abs_nonneg _) hc1
      _ = ∑ j ∈ Finset.range (N - M), |origTerm lam (j + M + 1)| := by
        refine Finset.sum_bij (fun k _ => k - M) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
        · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Ico] at hk₁ hk₂; omega
        · intro j hj
          rw [Finset.mem_range] at hj
          exact ⟨j + M, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          rw [Finset.mem_Ico] at hk
          have : k - M + M + 1 = k + 1 := by omega
          rw [this]
      _ ≤ ∑' k : ℕ, |origTerm lam (k + M + 1)| := by
        have hsum_shift : Summable (fun k : ℕ => |origTerm lam (k + M + 1)|) :=
          hsum_abs.comp_injective (fun a b h => by omega)
        exact hsum_shift.sum_le_tsum (Finset.range (N - M)) (fun _ _ => abs_nonneg _)
  have htail_tsum_err :
      |∑' k : ℕ, origTerm lam (k + M + 1)| ≤ ∑' k : ℕ, |origTerm lam (k + M + 1)| := by
    have hsum_abs_shift : Summable (fun k : ℕ => |origTerm lam (k + M + 1)|) :=
      hsum_abs.comp_injective (fun a b h => by omega)
    have hsum_shift : Summable (fun k : ℕ => ‖origTerm lam (k + M + 1)‖) := by
      simpa only [Real.norm_eq_abs] using hsum_abs_shift
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_shift
  have htri_gen : ∀ (x₁ x₂ y₁ y₂ : ℝ), |(x₁ + y₁) - (x₂ + y₂)| ≤ |x₁ - x₂| + |y₁| + |y₂| := by
    intro x₁ x₂ y₁ y₂
    have hrw : (x₁ + y₁) - (x₂ + y₂) = ((x₁ - x₂) + y₁) - y₂ := by ring
    rw [hrw]
    calc |((x₁ - x₂) + y₁) - y₂| ≤ |(x₁ - x₂) + y₁| + |y₂| := abs_sub _ _
      _ ≤ (|x₁ - x₂| + |y₁|) + |y₂| := by gcongr; exact abs_add_le _ _
      _ = |x₁ - x₂| + |y₁| + |y₂| := by ring
  have h1 := htri_gen
    (∑ k ∈ Finset.range M, origTerm lam (k + 1) * cutoffFactor lam N (k + 1))
    (∑ k ∈ Finset.range M, origTerm lam (k + 1))
    (∑ k ∈ Finset.Ico M N, origTerm lam (k + 1) * cutoffFactor lam N (k + 1))
    (∑' k : ℕ, origTerm lam (k + M + 1))
  have h2 : |∑ k ∈ Finset.Ico M N, origTerm lam (k + 1) * cutoffFactor lam N (k + 1)| < ε / 4 :=
    lt_of_le_of_lt htail_fin_err htail_M
  have h3 : |∑' k : ℕ, origTerm lam (k + M + 1)| < ε / 4 :=
    lt_of_le_of_lt htail_tsum_err htail_M
  have hsum_lt :
      |(∑ k ∈ Finset.range M, origTerm lam (k + 1) * cutoffFactor lam N (k + 1)) -
          ∑ k ∈ Finset.range M, origTerm lam (k + 1)| +
        |∑ k ∈ Finset.Ico M N, origTerm lam (k + 1) * cutoffFactor lam N (k + 1)| +
        |∑' k : ℕ, origTerm lam (k + M + 1)| < ε := by
    calc _ < ε / 2 + ε / 4 + ε / 4 := add_lt_add (add_lt_add hhead_err h2) h3
      _ = ε := by ring
  exact lt_of_le_of_lt h1 hsum_lt

theorem sahaSinha_tsum_eq_pi (lam : ℝ) (hlam : 0 < lam) :
    4 + ∑' n : ℕ, origTerm lam (n + 1) = Real.pi := by
  have h1 : Tendsto (fun N : ℕ => 4 + ∑ n ∈ Finset.Icc 1 N, origTerm lam n * cutoffFactor lam N n)
      atTop (nhds (4 + ∑' n : ℕ, origTerm lam (n + 1))) :=
    tendsto_const_nhds.add (tendsto_sahaSinha_cutoff_sum lam hlam)
  have h2 : Tendsto (fun N : ℕ => 4 + ∑ n ∈ Finset.Icc 1 N, origTerm lam n * cutoffFactor lam N n)
      atTop (nhds Real.pi) :=
    tendsto_wallisRatio_pi.congr fun N => finite_rosengren_identity lam hlam N
  exact tendsto_nhds_unique h1 h2

theorem sahaSinha_hasSum (lam : ℝ) (hlam : 0 < lam) :
    HasSum (fun n : ℕ => origTerm lam (n + 1)) (Real.pi - 4) := by
  have h := (sahaSinha_summable lam hlam).hasSum
  have heq := sahaSinha_tsum_eq_pi lam hlam
  have hts : ∑' n : ℕ, origTerm lam (n + 1) = Real.pi - 4 := by linarith
  rwa [hts] at h

theorem sahaSinha_partial_tendsto_pi (lam : ℝ) (hlam : 0 < lam) :
    Tendsto (fun N : ℕ => sahaSinhaPartial lam N) atTop (nhds Real.pi) := by
  unfold sahaSinhaPartial
  have h := (sahaSinha_hasSum lam hlam).tendsto_sum_nat
  simpa only [add_sub_cancel] using (tendsto_const_nhds (x := (4 : ℝ))).add h

theorem sahaSinha_rat_origTerm_tsum_eq_pi (lam : ℚ) (hlam : 0 < lam) :
    4 + ∑' n : ℕ, (PhysProof.Validation.TheoPhysEvalClaude.PiSeries.origTerm lam (n + 1) : ℝ) =
      Real.pi := by
  simp_rw [origTerm_of_rat]
  exact sahaSinha_tsum_eq_pi (lam : ℝ) (by exact_mod_cast hlam)

private lemma risingR_neg_nat (n : ℕ) (hn : 1 ≤ n) :
    risingR (-(n : ℝ)) (n - 1) = (-1 : ℝ) ^ (n - 1) * (n.factorial : ℝ) := by
  rw [risingR_eq_prod]
  have hbij : ∏ i ∈ Finset.range (n - 1), (-(n : ℝ) + (i : ℝ)) =
      ∏ j ∈ Finset.range (n - 1), -((j : ℝ) + 2) := by
    refine Finset.prod_bij (fun i _ => n - 2 - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_range] at hi₁ hi₂; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨n - 2 - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi
      rw [Finset.mem_range] at hi
      have hnat : n - 2 - i + 2 + i = n := by omega
      have hcast : ((n - 2 - i : ℕ) : ℝ) + 2 + (i : ℝ) = (n : ℝ) := by exact_mod_cast hnat
      linarith
  rw [hbij, Finset.prod_neg, Finset.card_range]
  congr 1
  cases n with
  | zero => omega
  | succ m =>
    clear hbij hn
    simp only [Nat.add_sub_cancel]
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ (k + 1)]
      push_cast; ring

theorem origTerm_tendsto_madhavaLeibniz (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (fun lam : ℝ => origTerm lam n) atTop
      (nhds (4 * (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1))) := by
  unfold origTerm
  have hadd_top : Tendsto (fun lam : ℝ => (n : ℝ) + lam) atTop atTop :=
    Filter.tendsto_atTop_add_const_left Filter.atTop (n : ℝ) Filter.tendsto_id
  have hinv : Tendsto (fun lam : ℝ => 1 / ((n : ℝ) + lam)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hadd_top
  have hpref : Tendsto (fun lam : ℝ => 1 / ((n : ℝ) + lam) - 4 / (2 * (n : ℝ) + 1)) atTop
      (nhds (-(4 / (2 * (n : ℝ) + 1)))) := by
    simpa only [zero_sub] using hinv.sub tendsto_const_nhds
  have harg : Tendsto (fun lam : ℝ => (2 * (n : ℝ) + 1) ^ 2 / (4 * ((n : ℝ) + lam)) - (n : ℝ))
      atTop (nhds (-(n : ℝ))) := by
    have hq : Tendsto (fun lam : ℝ => (2 * (n : ℝ) + 1) ^ 2 / (4 * ((n : ℝ) + lam))) atTop
        (nhds 0) :=
      tendsto_const_nhds.div_atTop (hadd_top.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
    simpa only [zero_sub] using hq.sub tendsto_const_nhds
  have hris : Tendsto (fun lam : ℝ =>
      risingR ((2 * (n : ℝ) + 1) ^ 2 / (4 * ((n : ℝ) + lam)) - (n : ℝ)) (n - 1))
      atTop (nhds (risingR (-(n : ℝ)) (n - 1))) := by
    simp_rw [risingR_eq_prod]
    exact tendsto_finsetProd (Finset.range (n - 1)) fun k _ => harg.add tendsto_const_nhds
  have hmul := (hpref.const_mul (1 / (n.factorial : ℝ))).mul hris
  have hlim :
      (1 / (n.factorial : ℝ)) * (-(4 / (2 * (n : ℝ) + 1))) * risingR (-(n : ℝ)) (n - 1) =
        4 * (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) := by
    rw [risingR_neg_nat n hn]
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hsign : -((-1 : ℝ) ^ (n - 1)) = (-1 : ℝ) ^ n := by
      have : n = (n - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]
      ring
    calc (1 / (n.factorial : ℝ)) * (-(4 / (2 * (n : ℝ) + 1))) *
            ((-1 : ℝ) ^ (n - 1) * (n.factorial : ℝ))
        = (4 * (-((-1 : ℝ) ^ (n - 1))) / (2 * (n : ℝ) + 1)) *
            ((n.factorial : ℝ) / (n.factorial : ℝ)) := by ring
      _ = 4 * (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) := by rw [div_self hfac, mul_one, hsign]
  rwa [hlim] at hmul

theorem sahaSinhaPartial_tendsto_madhavaLeibniz (N : ℕ) :
    Tendsto (fun lam : ℝ => sahaSinhaPartial lam N) atTop
      (nhds (4 * ∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1))) := by
  unfold sahaSinhaPartial
  have hsum : Tendsto (fun lam : ℝ => ∑ n ∈ Finset.range N, origTerm lam (n + 1)) atTop
      (nhds (∑ n ∈ Finset.range N, 4 * (-1 : ℝ) ^ (n + 1) / (2 * ((n + 1 : ℕ) : ℝ) + 1))) :=
    tendsto_finsetSum (Finset.range N) fun n _ =>
      origTerm_tendsto_madhavaLeibniz (n + 1) (Nat.succ_pos n)
  have hadd := hsum.const_add (4 : ℝ)
  have hlim :
      4 + ∑ n ∈ Finset.range N, 4 * (-1 : ℝ) ^ (n + 1) / (2 * ((n + 1 : ℕ) : ℝ) + 1) =
        4 * ∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) := by
    rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
    simp only [pow_zero, Nat.cast_zero, mul_zero, zero_add, div_one, mul_one]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rwa [hlim] at hadd

theorem madhavaLeibniz_partial_tendsto_pi_div_four :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1))
      atTop (nhds (Real.pi / 4)) :=
  Real.tendsto_sum_pi_div_four

theorem madhavaLeibniz_paired_tsum_eq_pi_div_four :
    ∑' k : ℕ, (1 / (4 * (k : ℝ) + 1) - 1 / (4 * (k : ℝ) + 3)) = Real.pi / 4 := by
  have hterm : ∀ k : ℕ,
      1 / (4 * (k : ℝ) + 1) - 1 / (4 * (k : ℝ) + 3) =
        2 / ((4 * (k : ℝ) + 1) * (4 * (k : ℝ) + 3)) := by
    intro k
    have h1 : (4 * (k : ℝ) + 1) ≠ 0 := by positivity
    have h3 : (4 * (k : ℝ) + 3) ≠ 0 := by positivity
    field_simp [h1, h3]
    ring
  have hsum : Summable (fun k : ℕ => 1 / (4 * (k : ℝ) + 1) - 1 / (4 * (k : ℝ) + 3)) := by
    simp_rw [hterm]
    have hbase : Summable (fun k : ℕ => 2 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
      have h2 : Summable (fun k : ℕ => 1 / (k : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr (by norm_num)
      have hshift : Summable (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
        h2.comp_injective Nat.succ_injective
      simpa only [mul_one_div] using hshift.mul_left 2
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hbase
    apply div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by positivity)
    push_cast
    nlinarith
  have hpart : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (1 / (4 * (k : ℝ) + 1) - 1 / (4 * (k : ℝ) + 3)) =
        ∑ n ∈ Finset.range (2 * N), (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      have heven : (-1 : ℝ) ^ (2 * N) = 1 := by rw [pow_mul]; norm_num
      have hodd : (-1 : ℝ) ^ (2 * N + 1) = -1 := by rw [pow_succ, heven]; norm_num
      rw [heven, hodd]
      push_cast
      ring
  have h1 := hsum.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (2 * N), (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1))
      atTop (nhds (Real.pi / 4)) :=
    Real.tendsto_sum_pi_div_four.comp
      (tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
  exact tendsto_nhds_unique h1 (h2.congr fun N => (hpart N).symm)

theorem sahaSinha_madhavaLeibniz_limit_bridge :
    (∀ lam : ℝ, 0 < lam →
      Tendsto (fun N : ℕ => sahaSinhaPartial lam N) atTop (nhds Real.pi)) ∧
    (∀ N : ℕ,
      Tendsto (fun lam : ℝ => sahaSinhaPartial lam N) atTop
        (nhds (4 * ∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1)))) ∧
    Tendsto (fun N : ℕ => 4 * ∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1))
      atTop (nhds Real.pi) := by
  refine ⟨sahaSinha_partial_tendsto_pi, sahaSinhaPartial_tendsto_madhavaLeibniz, ?_⟩
  have hshift := Real.tendsto_sum_pi_div_four.comp (tendsto_add_atTop_nat 1)
  have hmul := hshift.const_mul 4
  have hpi : (4 : ℝ) * (Real.pi / 4) = Real.pi := by ring
  rwa [hpi] at hmul

assert_no_sorry risingR_eq_ascPochhammer
assert_no_sorry origTerm_eq_ascPochhammer
assert_no_sorry origTerm_of_rat
assert_no_sorry sahaSinha_summable_abs
assert_no_sorry sahaSinha_summable
assert_no_sorry sahaSinha_hasSum
assert_no_sorry sahaSinha_tsum_eq_pi
assert_no_sorry sahaSinha_partial_tendsto_pi
assert_no_sorry sahaSinha_rat_origTerm_tsum_eq_pi
assert_no_sorry origTerm_tendsto_madhavaLeibniz
assert_no_sorry sahaSinhaPartial_tendsto_madhavaLeibniz
assert_no_sorry madhavaLeibniz_partial_tendsto_pi_div_four
assert_no_sorry madhavaLeibniz_paired_tsum_eq_pi_div_four
assert_no_sorry sahaSinha_madhavaLeibniz_limit_bridge

assert_pure_kernel risingR_eq_ascPochhammer
assert_pure_kernel origTerm_eq_ascPochhammer
assert_pure_kernel origTerm_of_rat
assert_pure_kernel sahaSinha_summable_abs
assert_pure_kernel sahaSinha_summable
assert_pure_kernel sahaSinha_hasSum
assert_pure_kernel sahaSinha_tsum_eq_pi
assert_pure_kernel sahaSinha_partial_tendsto_pi
assert_pure_kernel sahaSinha_rat_origTerm_tsum_eq_pi
assert_pure_kernel origTerm_tendsto_madhavaLeibniz
assert_pure_kernel sahaSinhaPartial_tendsto_madhavaLeibniz
assert_pure_kernel madhavaLeibniz_partial_tendsto_pi_div_four
assert_pure_kernel madhavaLeibniz_paired_tsum_eq_pi_div_four
assert_pure_kernel sahaSinha_madhavaLeibniz_limit_bridge

end PhysProof.NumberTheory.Pi
