/-
Copyright (c) 2026 Michael R. Douglas. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/Apache-2.0.txt.

Ported from mrdouglasny/bochner (commit 58405ecd328cf8383a1c0b53d37605fe61a0b3f6,
Minlos/MinlosConcentration.lean). Original Apache-2.0 attribution is preserved;
adaptations retain theorem statements under PhysProof nuclear-space definitions.
-/

import PhysProof.Analysis.Measure.MinlosSupport
import PhysProof.Util.AssertPureKernel
import Mathlib.Data.Finsupp.Encodable

/-! Minlos Concentration Bound — Formalizes `ae_eq_zero_of_charfun_eq_one`, `cf_norm_le_one`, `nuclear_cylindrical_concentration`, `minlos_concentration`. -/

namespace PhysProof

open BigOperators MeasureTheory Complex TopologicalSpace Classical Finsupp

noncomputable section

lemma ae_eq_zero_of_charfun_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν]
    {X : Ω → ℝ} (hX : Measurable X)
    (hcf : ∀ t : ℝ, ∫ ω, exp (I * ↑(t * X ω)) ∂ν = 1) :
    ∀ᵐ ω ∂ν, X ω = 0 := by
  have h_eq : ν.map X = Measure.dirac (0 : ℝ) := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_dirac]
    simp only [inner_zero_left]
    rw [charFun_apply, integral_map hX.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun x => cexp (@inner ℝ ℝ _ x t * I)) _)]
    have h_inner : ∀ ω, cexp (@inner ℝ ℝ _ (X ω) t * I) = exp (I * ↑(t * X ω)) := by
      intro ω
      have : @inner ℝ ℝ _ (X ω) t = t * X ω := by
        change t * starRingEnd ℝ (X ω) = t * X ω; simp
      rw [this]; push_cast; ring_nf
    simp_rw [h_inner]
    rw [hcf t]
    simp [Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  have h_ae : ∀ᵐ y ∂(ν.map X), y = 0 := by
    rw [h_eq]; exact ae_dirac_iff (measurableSet_singleton 0) |>.mpr rfl
  rw [show (∀ᵐ ω ∂ν, X ω = 0) ↔ ∀ᵐ y ∂(ν.map X), y = 0 from
    (ae_map_iff hX.aemeasurable (measurableSet_singleton 0)).symm]
  exact h_ae

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
lemma cf_norm_le_one
    (Φ : E → ℂ) (ν : Measure (E → ℝ)) [IsProbabilityMeasure ν]
    (h_cf_joint : ∀ (n : ℕ) (s : Fin n → ℝ) (x : Fin n → E),
      ∫ ω : E → ℝ, exp (I * ↑(∑ i, s i * ω (x i))) ∂ν =
        Φ (∑ i, s i • x i))
    (x : E) : ‖Φ x‖ ≤ 1 := by
  have h := h_cf_joint 1 (fun _ => 1) (fun _ => x)
  simp only [Fin.sum_univ_one, one_smul, one_mul] at h
  rw [← h]
  calc ‖∫ ω, exp (I * ↑(ω x)) ∂ν‖
      ≤ ∫ ω, ‖exp (I * ↑(ω x))‖ ∂ν := norm_integral_le_integral_norm _
    _ = ∫ ω, 1 ∂ν := by
        congr 1; ext ω; rw [Complex.norm_exp]
        simp [Complex.mul_re, Complex.I_re, Complex.I_im,
              Complex.ofReal_re, Complex.ofReal_im]
    _ = 1 := by simp

lemma one_sub_re_le_two_of_norm_le (z : ℂ) (hz : ‖z‖ ≤ 1) : 1 - z.re ≤ 2 := by
  have h1 : |z.re| ≤ ‖z‖ := abs_re_le_norm z
  have h2 : -1 ≤ z.re := by linarith [abs_le.mp (h1.trans hz)]
  linarith

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
lemma quadratic_bound_outside
    (Φ : E → ℂ) (h_norm_le : ∀ x : E, ‖Φ x‖ ≤ 1)
    (q : Seminorm ℝ E) (δ : ℝ) (hδ : 0 < δ)
    (x : E) (hx : δ ≤ q x) :
    1 - (Φ x).re ≤ (2 / δ ^ 2) * q x ^ 2 := by
  have h_re : 1 - (Φ x).re ≤ 2 := one_sub_re_le_two_of_norm_le _ (h_norm_le x)
  calc 1 - (Φ x).re ≤ 2 := h_re
    _ = (2 / δ ^ 2) * δ ^ 2 := by field_simp
    _ ≤ (2 / δ ^ 2) * q x ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sq_le_sq' (by linarith) hx

omit [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
lemma one_sub_re_nonneg
    (Φ : E → ℂ) (h_norm_le : ∀ x : E, ‖Φ x‖ ≤ 1) (x : E) :
    0 ≤ 1 - (Φ x).re := by
  have h1 : |Complex.re (Φ x)| ≤ ‖Φ x‖ := abs_re_le_norm _
  have h2 : (Φ x).re ≤ 1 := by linarith [abs_le.mp (h1.trans (h_norm_le x))]
  linarith

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
lemma cf_nhds_ball
    (Φ : E → ℂ) (h_cf_cont : Continuous Φ) (h_normalized : Φ 0 = 1)
    (p : ℕ → Seminorm ℝ E) (hp_top : WithSeminorms (fun n => p n))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : Finset ℕ) (r : ℝ), 0 < r ∧
      ∀ x, (s.sup p) x < r → ‖1 - Φ x‖ < ε := by
  have h_cont_at : ContinuousAt Φ 0 := h_cf_cont.continuousAt
  rw [ContinuousAt, h_normalized] at h_cont_at
  have h_nhds : {x | ‖1 - Φ x‖ < ε} ∈ nhds (0 : E) := by
    have hsub : Φ ⁻¹' Metric.ball 1 ε ⊆ {x : E | ‖1 - Φ x‖ < ε} := by
      intro x hx; simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hx
      simp only [Set.mem_setOf_eq]; rwa [norm_sub_rev]
    exact Filter.mem_of_superset
      (h_cont_at (Metric.isOpen_ball.mem_nhds (by simp [Metric.mem_ball, dist_self, hε]))) hsub
  rw [hp_top.hasBasis_zero_ball.mem_iff] at h_nhds
  obtain ⟨⟨s, r⟩, hr, h_sub⟩ := h_nhds
  refine ⟨s, r, hr, fun x hx => h_sub ?_⟩
  rw [Seminorm.ball_zero_eq]; exact hx

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
lemma seminorm_mono_of_le (p : ℕ → Seminorm ℝ E)
    (hp_hs : ∀ n, (p (n + 1)).IsHilbertSchmidtEmbedding (p n))
    {n m : ℕ} (h : n ≤ m) : p n ≤ p m := by
  induction m with
  | zero => simp [Nat.le_zero.mp h]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_refl _
    · exact le_trans (ih (Nat.lt_succ_iff.mp hlt)) (hp_hs k).1

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
lemma finset_sup_le_of_mono (p : ℕ → Seminorm ℝ E)
    (hp_hs : ∀ n, (p (n + 1)).IsHilbertSchmidtEmbedding (p n))
    (s : Finset ℕ) (m : ℕ) (hm : ∀ n ∈ s, n ≤ m) :
    s.sup p ≤ p m := by
  apply Finset.sup_le
  intro n hn
  exact seminorm_mono_of_le p hp_hs (hm n hn)

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
lemma combined_quadratic_bound
    (Φ : E → ℂ) (ν : Measure (E → ℝ)) [IsProbabilityMeasure ν]
    (h_cf_cont : Continuous Φ) (h_normalized : Φ 0 = 1)
    (h_cf_joint : ∀ (n : ℕ) (s : Fin n → ℝ) (x : Fin n → E),
      ∫ ω : E → ℝ, exp (I * ↑(∑ i, s i * ω (x i))) ∂ν =
        Φ (∑ i, s i • x i))
    (p : ℕ → Seminorm ℝ E) (hp_top : WithSeminorms (fun n => p n))
    (hp_hs : ∀ n, (p (n + 1)).IsHilbertSchmidtEmbedding (p n))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (m₀ : ℕ) (K : ℝ), 0 ≤ K ∧
      ∀ x : E, 1 - (Φ x).re ≤ ε + K * (p m₀) x ^ 2 := by
  obtain ⟨s, r, hr, h_ball⟩ := cf_nhds_ball Φ h_cf_cont h_normalized p hp_top ε hε
  have h_norm_le : ∀ x : E, ‖Φ x‖ ≤ 1 := cf_norm_le_one Φ ν h_cf_joint
  set m₀ := s.sup id
  have hm₀ : ∀ n ∈ s, n ≤ m₀ := fun n hn => Finset.le_sup (f := id) hn
  have h_mono : s.sup p ≤ p m₀ := finset_sup_le_of_mono p hp_hs s m₀ hm₀
  refine ⟨m₀, 2 / r ^ 2, by positivity, fun x => ?_⟩
  by_cases hx : (s.sup p) x < r
  ·
    have h1 : 1 - (Φ x).re ≤ ‖1 - Φ x‖ := by
      have := abs_re_le_norm (1 - Φ x)
      simp only [Complex.sub_re, Complex.one_re] at this
      linarith [abs_le.mp this]
    have h3 : (0 : ℝ) ≤ 2 / r ^ 2 * (p m₀) x ^ 2 := by positivity
    linarith [h_ball x hx]
  ·
    push Not at hx
    have hx' : r ≤ (p m₀) x := le_trans hx (h_mono x)
    have := quadratic_bound_outside Φ h_norm_le (p m₀) r hr x hx'
    linarith

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
lemma cf_kernel_of_ball_bound
    (Φ : E → ℂ)
    (q : Seminorm ℝ E) (z : E) (hz : q z = 0)
    (h_dom : ∀ ε > 0, ∃ r > 0, ∀ x, q x < r → ‖1 - Φ x‖ < ε) (t : ℝ) :
    Φ (t • z) = 1 := by
  by_contra h_ne
  have h_pos : 0 < ‖1 - Φ (t • z)‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h_ne))
  obtain ⟨r, hr, h_bound⟩ := h_dom _ h_pos
  have h_qtz : q (t • z) < r := by
    calc q (t • z) = ‖t‖ * q z := map_smul_eq_mul q t z
      _ = ‖t‖ * 0 := by rw [hz]
      _ = 0 := mul_zero _
      _ < r := hr
  linarith [h_bound (t • z) h_qtz]

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
lemma linear_combination_ae
    (Φ : E → ℂ) (ν : Measure (E → ℝ)) [IsProbabilityMeasure ν]
    (h_cf_joint : ∀ (n : ℕ) (s : Fin n → ℝ) (x : Fin n → E),
      ∫ ω : E → ℝ, exp (I * ↑(∑ i, s i * ω (x i))) ∂ν =
        Φ (∑ i, s i • x i))
    (h_normalized : Φ 0 = 1)
    {k : ℕ} (e : Fin k → E) (β : Fin k → ℝ) :
    ∀ᵐ ω ∂ν, ω (∑ j, β j • e j) = ∑ j, β j * ω (e j) := by
  set x := ∑ j, β j • e j with x_def
  set X : (E → ℝ) → ℝ := fun ω => ω x - ∑ j, β j * ω (e j)
  have hX_meas : Measurable X := by
    apply Measurable.sub (measurable_pi_apply x)
    refine Finset.measurable_sum (Finset.univ : Finset (Fin k)) fun j _ => ?_
    exact measurable_const.mul (measurable_pi_apply (e j))
  have hX_cf : ∀ t : ℝ, ∫ ω, exp (I * ↑(t * X ω)) ∂ν = 1 := by
    intro t
    let s' : Fin (k + 1) → ℝ := Fin.cons t (fun j => -t * β j)
    let x' : Fin (k + 1) → E := Fin.cons x e
    have h := h_cf_joint (k + 1) s' x'
    have h_sum_x : ∑ i : Fin (k + 1), s' i • x' i = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, s', x']
      rw [show ∑ j : Fin k, (-t * β j) • e j = -(t • ∑ j, β j • e j) from by
        rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
        congr 1; ext j; simp [neg_smul, neg_mul, smul_smul]]
      simp [x_def]
    have h_sum_ω : ∀ ω', (∑ i : Fin (k + 1), s' i * ω' (x' i)) = t * X ω' := by
      intro ω'
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, s', x', X, mul_sub]
      congr 1
      rw [show ∑ j : Fin k, -t * β j * ω' (e j) =
          -(t * ∑ j, β j * ω' (e j)) from by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; congr 1; ext j; ring]
    rw [h_sum_x, h_normalized] at h
    rw [show (fun ω' => exp (I * ↑(t * X ω'))) =
      (fun ω' => exp (I * ↑(∑ i : Fin (k + 1), s' i * ω' (x' i)))) from by
      funext ω'; congr 2; exact_mod_cast (h_sum_ω ω').symm]
    exact h
  have := ae_eq_zero_of_charfun_eq_one hX_meas hX_cf
  filter_upwards [this] with ω hω
  linarith [show X ω = 0 from hω]

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
lemma pushforward_charfun_eq
    (Φ : E → ℂ) (ν : Measure (E → ℝ)) [IsProbabilityMeasure ν]
    (h_cf_joint : ∀ (n : ℕ) (s : Fin n → ℝ) (x : Fin n → E),
      ∫ ω : E → ℝ, exp (I * ↑(∑ i, s i * ω (x i))) ∂ν =
        Φ (∑ i, s i • x i))
    {k : ℕ} (e : Fin k → E) (v : Fin k → ℝ) :
    ∫ y : Fin k → ℝ, exp (I * ↑(∑ j, v j * y j))
      ∂(ν.map (fun ω j => ω (e j))) = Φ (∑ j, v j • e j) := by
  have hg : Measurable (fun ω : E → ℝ => (fun j => ω (e j) : Fin k → ℝ)) :=
    measurable_pi_iff.mpr (fun j => measurable_pi_apply (e j))
  rw [integral_map hg.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  exact h_cf_joint k v e

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
lemma bound_on_good_set
    (p : Seminorm ℝ E) (hp : p.IsHilbertian)
    {k : ℕ} (e : Fin k → E) (he : p.IsOrthonormalSeq e)
    (R : ℝ) (hR : 0 < R)
    (ω : E → ℝ)
    (h_linear : ∀ (β : Fin k → ℝ), ω (∑ j, β j • e j) = ∑ j, β j * ω (e j))
    (h_norm : ∑ j : Fin k, (ω (e j)) ^ 2 ≤ R ^ 2)
    (β : Fin k → ℝ) :
    |ω (∑ j, β j • e j)| ≤ R * p (∑ j, β j • e j) := by
  rw [h_linear]
  have h_parseval := Seminorm.sq_sum_orthonormal p hp e he β
  have h_cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ β (fun j => ω (e j))
  have h_sq : (∑ j : Fin k, β j * ω (e j)) ^ 2 ≤ (R * p (∑ j, β j • e j)) ^ 2 := by
    calc (∑ j : Fin k, β j * ω (e j)) ^ 2
        ≤ (∑ j, β j ^ 2) * (∑ j, (ω (e j)) ^ 2) := h_cs
      _ = p (∑ j, β j • e j) ^ 2 * (∑ j, (ω (e j)) ^ 2) := by rw [h_parseval]
      _ ≤ p (∑ j, β j • e j) ^ 2 * R ^ 2 :=
          mul_le_mul_of_nonneg_left h_norm (sq_nonneg _)
      _ = (R * p (∑ j, β j • e j)) ^ 2 := by ring
  exact abs_le_of_sq_le_sq h_sq (by positivity)

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
lemma kernel_eval_ae_zero
    (Φ : E → ℂ) (ν : Measure (E → ℝ)) [IsProbabilityMeasure ν]
    (h_cf_joint : ∀ (n : ℕ) (s : Fin n → ℝ) (x : Fin n → E),
      ∫ ω : E → ℝ, exp (I * ↑(∑ i, s i * ω (x i))) ∂ν =
        Φ (∑ i, s i • x i))
    (_h_normalized : Φ 0 = 1)
    (p : Seminorm ℝ E) (z : E) (_hz : p z = 0)
    (h_cf_kernel : ∀ t : ℝ, Φ (t • z) = 1) :
    ∀ᵐ ω ∂ν, ω z = 0 := by
  apply ae_eq_zero_of_charfun_eq_one (measurable_pi_apply z)
  intro t
  have h := h_cf_joint 1 (fun _ => t) (fun _ => z)
  simp only [Fin.sum_univ_one] at h
  rw [h_cf_kernel t] at h; exact h

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
lemma q_linear_ae_all
    (Φ : E → ℂ) (ν : Measure (E → ℝ)) [IsProbabilityMeasure ν]
    (h_cf_joint : ∀ (n : ℕ) (s : Fin n → ℝ) (x : Fin n → E),
      ∫ ω : E → ℝ, exp (I * ↑(∑ i, s i * ω (x i))) ∂ν =
        Φ (∑ i, s i • x i))
    (h_normalized : Φ 0 = 1)
    (d : ℕ → E) :
    ∀ᵐ ω ∂ν, ∀ c : ℕ →₀ ℚ,
      ω (c.sum fun i a => (a : ℝ) • d i) = c.sum fun i a => (a : ℝ) * ω (d i) := by
  rw [eventually_countable_forall]
  intro c
  let e : Fin c.support.card → E := fun j => d (c.support.equivFin.symm j)
  let β : Fin c.support.card → ℝ := fun j => (c (c.support.equivFin.symm j) : ℝ)
  have := linear_combination_ae Φ ν h_cf_joint h_normalized e β
  filter_upwards [this] with ω hω
  show ω (∑ a ∈ c.support, (↑(c a) : ℝ) • d a) =
    ∑ a ∈ c.support, (↑(c a) : ℝ) * ω (d a)
  have h1 : (∑ a ∈ c.support, (↑(c a) : ℝ) • d a : E) = ∑ j, β j • e j := by
    rw [← c.support.sum_coe_sort]; exact (Equiv.sum_comp c.support.equivFin.symm _).symm
  have h2 : (∑ a ∈ c.support, (↑(c a) : ℝ) * ω (d a) : ℝ) = ∑ j, β j * ω (e j) := by
    rw [← c.support.sum_coe_sort]; exact (Equiv.sum_comp c.support.equivFin.symm _).symm
  rw [h1, h2]; exact hω

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
def concentrationBadSet (d : ℕ → E) (p : Seminorm ℝ E) (C : ℝ) :
    Set (E → ℝ) :=
  {ω | ∃ c : ℕ →₀ ℚ,
    ¬ (|ω (c.sum fun i a => (a : ℝ) • d i)| ≤
      C * p (c.sum fun i a => (a : ℝ) • d i))}

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
def concentrationBadSetN (d : ℕ → E) (p : Seminorm ℝ E) (C : ℝ) (N : ℕ) :
    Set (E → ℝ) :=
  {ω | ∃ c : ℕ →₀ ℚ, c.support ⊆ Finset.range N ∧
    ¬ (|ω (c.sum fun i a => (a : ℝ) • d i)| ≤
      C * p (c.sum fun i a => (a : ℝ) • d i))}

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
lemma concentrationBadSetN_mono (d : ℕ → E) (p : Seminorm ℝ E) (C : ℝ)
    {N M : ℕ} (h : N ≤ M) :
    concentrationBadSetN d p C N ⊆ concentrationBadSetN d p C M := by
  intro ω hω
  obtain ⟨c, hc_supp, hc_bad⟩ := hω
  exact ⟨c, hc_supp.trans (Finset.range_mono h), hc_bad⟩

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
lemma concentrationBadSet_eq_iUnion (d : ℕ → E) (p : Seminorm ℝ E) (C : ℝ) :
    concentrationBadSet d p C = ⋃ N, concentrationBadSetN d p C N := by
  ext ω
  simp only [concentrationBadSet, concentrationBadSetN, Set.mem_setOf_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c.support.sup id + 1, c, ?_, hc⟩
    intro i hi
    exact Finset.mem_range.mpr (by
      have : i ≤ c.support.sup id := Finset.le_sup (f := id) hi
      omega)
  · rintro ⟨_, c, _, hc⟩
    exact ⟨c, hc⟩

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
lemma concentrationBadSet_measure_le (d : ℕ → E) (p : Seminorm ℝ E) (C : ℝ)
    (ν : Measure (E → ℝ)) (δ : ENNReal)
    (h_bound : ∀ N, ν (concentrationBadSetN d p C N) ≤ δ) :
    ν (concentrationBadSet d p C) ≤ δ := by
  rw [concentrationBadSet_eq_iUnion]
  exact le_of_tendsto' (tendsto_measure_iUnion_atTop
    (fun _ _ h => concentrationBadSetN_mono d p C h)) h_bound

section GramSchmidt

variable {F : Type*} [AddCommGroup F] [Module ℝ F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]

omit [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] in
private lemma gs_seminorm_add_kernel (p : Seminorm ℝ F) (x z : F) (hz : p z = 0) :
    p (x + z) = p x := by
  apply le_antisymm
  · calc p (x + z) ≤ p x + p z := map_add_le_add p x z
    _ = p x := by rw [hz, add_zero]
  · calc p x = p (x + z + (-z)) := by congr 1; abel
    _ ≤ p (x + z) + p (-z) := map_add_le_add p _ _
    _ = p (x + z) := by rw [map_neg_eq_map, hz, add_zero]

omit [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] in
private lemma gs_seminorm_sub_kernel (p : Seminorm ℝ F) (x z : F) (hz : p z = 0) :
    p (x - z) = p x := by
  rw [sub_eq_add_neg]
  exact gs_seminorm_add_kernel p x (-z) (by rwa [map_neg_eq_map])

omit [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] in
private lemma gs_innerProd_sub_left (p : Seminorm ℝ F) (hp : p.IsHilbertian)
    (x₁ x₂ y : F) :
    p.innerProd (x₁ - x₂) y = p.innerProd x₁ y - p.innerProd x₂ y := by
  rw [sub_eq_add_neg, p.innerProd_add_left hp x₁ (-x₂) y, p.innerProd_neg_left]
  ring

omit [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] in
private lemma gs_innerProd_smul_right (p : Seminorm ℝ F) (hp : p.IsHilbertian)
    (a : ℝ) (x y : F) :
    p.innerProd x (a • y) = a * p.innerProd x y := by
  rw [p.innerProd_comm, p.innerProd_smul_left hp, p.innerProd_comm]

omit [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] in
private lemma gs_innerProd_sum_right (p : Seminorm ℝ F) (hp : p.IsHilbertian)
    {ι : Type*} (s : Finset ι) (x : F) (f : ι → F) :
    p.innerProd x (∑ j ∈ s, f j) = ∑ j ∈ s, p.innerProd x (f j) := by
  rw [p.innerProd_comm, p.innerProd_sum_left hp]
  congr 1; ext j; rw [p.innerProd_comm]

omit [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] in
private lemma gs_pythagoras (p : Seminorm ℝ F)
    (hp : p.IsHilbertian) (x y : F) (hxy : p.innerProd x y = 0) :
    p (x + y) ^ 2 = p x ^ 2 + p y ^ 2 := by
  have h1 : p (x + y) ^ 2 = p (x - y) ^ 2 := by
    simp only [Seminorm.innerProd] at hxy; linarith
  linarith [hp x y]

omit [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] in
lemma gram_schmidt_seminorm_aux (p : Seminorm ℝ F) (hp : p.IsHilbertian)
    (N : ℕ) (d : Fin N → F) :
    ∃ (k : ℕ) (e : Fin k → F),
      p.IsOrthonormalSeq e ∧
      (∀ (β : Fin N → ℝ), ∃ (α : Fin k → ℝ),
        p (∑ i, β i • d i - ∑ j, α j • e j) = 0 ∧
        p (∑ i, β i • d i) ^ 2 = ∑ j, α j ^ 2) := by
  induction N with
  | zero =>
    exact ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun β => ⟨Fin.elim0, by simp, by simp⟩⟩
  | succ n ih =>
    obtain ⟨k, e, he_orth, he_decomp⟩ := ih (fun i => d (Fin.castSucc i))
    set v := d (Fin.last n) with hv_def
    set c : Fin k → ℝ := fun j => p.innerProd v (e j) with hc_def
    set u := v - ∑ j : Fin k, c j • e j with hu_def
    have hu_orth : ∀ j : Fin k, p.innerProd u (e j) = 0 := by
      intro j; show p.innerProd (v - ∑ i : Fin k, c i • e i) (e j) = 0
      rw [gs_innerProd_sub_left p hp, p.innerProd_sum_left hp]
      simp_rw [p.innerProd_smul_left hp]
      suffices h : ∑ i : Fin k, c i * p.innerProd (e i) (e j) = c j by linarith
      conv_lhs => arg 2; ext i; rw [he_orth i j]
      simp [Finset.sum_ite_eq', Finset.mem_univ]
    have hu_proj_orth : p.innerProd u (∑ j : Fin k, c j • e j) = 0 := by
      rw [gs_innerProd_sum_right p hp]
      simp_rw [gs_innerProd_smul_right p hp]; simp [hu_orth]
    have hv_eq : u + ∑ j : Fin k, c j • e j = v := sub_add_cancel v _
    have h_pyth := gs_pythagoras p hp u (∑ j : Fin k, c j • e j) hu_proj_orth
    have h_proj_sq : p (∑ j : Fin k, c j • e j) ^ 2 = ∑ j : Fin k, c j ^ 2 :=
      p.sq_sum_orthonormal hp e he_orth c
    have h_split : ∀ β : Fin (n + 1) → ℝ,
        ∑ i : Fin (n + 1), β i • d i =
        (∑ i : Fin n, β (Fin.castSucc i) • d (Fin.castSucc i)) +
        β (Fin.last n) • v := by
      intro β; rw [Fin.sum_univ_castSucc]
    have h_onb_decomp : ∀ (α' : Fin k → ℝ) (b : ℝ),
        ∑ j : Fin k, (α' j + b * c j) • e j =
        (∑ j, α' j • e j) + b • ∑ j : Fin k, c j • e j := by
      intro α' b
      simp_rw [add_smul, Finset.sum_add_distrib, mul_smul, Finset.smul_sum]
    have hv_decomp : ∀ b' : ℝ,
        b' • v = b' • (∑ j : Fin k, c j • e j) + b' • u := by
      intro b'; show b' • v = b' • (∑ j : Fin k, c j • e j) +
        b' • (v - ∑ j : Fin k, c j • e j)
      rw [← smul_add]; congr 1; abel
    by_cases hu0 : p u = 0
    ·
      refine ⟨k, e, he_orth, ?_⟩
      intro β
      obtain ⟨α', hα'_ker, hα'_parseval⟩ := he_decomp (fun i => β (Fin.castSucc i))
      let b := β (Fin.last n)
      have hbu : p (b • u) = 0 := by rw [map_smul_eq_mul, hu0, mul_zero]
      refine ⟨fun j => α' j + b * c j, ?_, ?_⟩
      ·
        have h_eq : ∑ i : Fin (n + 1), β i • d i -
            ∑ j : Fin k, (α' j + b * c j) • e j =
            (∑ i : Fin n, β (Fin.castSucc i) • d (Fin.castSucc i) -
              ∑ j, α' j • e j) + b • u := by
          rw [h_split β, h_onb_decomp α' b, hu_def, smul_sub]; abel
        rw [h_eq, gs_seminorm_add_kernel p _ _ hbu, hα'_ker]
      ·
        rw [h_split β]
        conv_lhs =>
          rw [show β (Fin.last n) = b from rfl,
              show v = (∑ j : Fin k, c j • e j) +
                (v - ∑ j : Fin k, c j • e j) from (add_sub_cancel _ _).symm]
        rw [show (∑ i : Fin n, β (Fin.castSucc i) • d (Fin.castSucc i)) +
            b • ((∑ j : Fin k, c j • e j) + (v - ∑ j : Fin k, c j • e j)) =
            (∑ j : Fin k, (α' j + b * c j) • e j) +
            ((∑ i : Fin n, β (Fin.castSucc i) • d (Fin.castSucc i) -
              ∑ j, α' j • e j) +
            b • (v - ∑ j : Fin k, c j • e j)) from by
          rw [h_onb_decomp, smul_add]; abel]
        have h_ker :
            p ((∑ i : Fin n, β (Fin.castSucc i) • d (Fin.castSucc i) -
              ∑ j, α' j • e j) +
            b • (v - ∑ j : Fin k, c j • e j)) = 0 :=
          (gs_seminorm_add_kernel p _ _ hbu).trans hα'_ker
        rw [gs_seminorm_add_kernel p _ _ h_ker, p.sq_sum_orthonormal hp e he_orth]
    ·
      have hpu_pos : 0 < p u := lt_of_le_of_ne (apply_nonneg p u) (Ne.symm hu0)
      let e_new := (p u)⁻¹ • u
      have he_new_norm : p e_new = 1 := by
        show p ((p u)⁻¹ • u) = 1
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpu_pos),
            inv_mul_cancel₀ (ne_of_gt hpu_pos)]
      have he_new_orth_e : ∀ j : Fin k, p.innerProd e_new (e j) = 0 := by
        intro j; show p.innerProd ((p u)⁻¹ • u) (e j) = 0
        rw [p.innerProd_smul_left hp]; simp [hu_orth j]
      have hu_eq_smul : u = p u • e_new := by
        show u = p u • ((p u)⁻¹ • u)
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hpu_pos), one_smul]
      let e' : Fin (k + 1) → F := Fin.cons e_new e
      have he'_orth : p.IsOrthonormalSeq e' := by
        intro i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        ·
          show p.innerProd e_new e_new = if (0 : Fin (k + 1)) = 0 then 1 else 0
          rw [if_pos rfl, p.innerProd_self, he_new_norm, one_pow]
        ·
          show p.innerProd e_new (e j') = if (0 : Fin (k + 1)) = j'.succ then 1 else 0
          rw [if_neg (Fin.succ_ne_zero j').symm, he_new_orth_e j']
        ·
          show p.innerProd (e i') e_new = if i'.succ = (0 : Fin (k + 1)) then 1 else 0
          rw [if_neg (Fin.succ_ne_zero i'), p.innerProd_comm, he_new_orth_e i']
        ·
          show p.innerProd (e i') (e j') = if i'.succ = j'.succ then 1 else 0
          rw [show (if i'.succ = j'.succ then (1:ℝ) else 0) =
            if i' = j' then 1 else 0 from by simp [Fin.ext_iff]]
          exact he_orth i' j'
      refine ⟨k + 1, e', he'_orth, ?_⟩
      intro β
      obtain ⟨α', hα'_ker, hα'_parseval⟩ := he_decomp (fun i => β (Fin.castSucc i))
      let b := β (Fin.last n)
      let α_new : Fin (k + 1) → ℝ := Fin.cons (b * p u) (fun j => α' j + b * c j)
      have h_ext_sum : ∑ j : Fin (k + 1), α_new j • e' j =
          (∑ j, α' j • e j) + b • v := by
        show ∑ j : Fin (k + 1),
            (Fin.cons (b * p u) (fun j => α' j + b * c j) : Fin (k + 1) → ℝ) j •
            (Fin.cons e_new e : Fin (k + 1) → F) j =
          (∑ j, α' j • e j) + b • v
        rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
        rw [h_onb_decomp α' b]
        conv_rhs => rw [show b • v = b • (∑ j : Fin k, c j • e j) + b • u from hv_decomp b]
        show (β (Fin.last n) * p u) • ((p u)⁻¹ • u) +
            (∑ j, α' j • e j + β (Fin.last n) • ∑ j : Fin k, c j • e j) =
          ∑ j, α' j • e j +
            (β (Fin.last n) • ∑ j : Fin k, c j • e j +
              β (Fin.last n) • (v - ∑ j : Fin k, c j • e j))
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ (ne_of_gt hpu_pos), mul_one]
        abel
      refine ⟨α_new, ?_, ?_⟩
      ·
        rw [show ∑ i : Fin (n + 1), β i • d i - ∑ j : Fin (k + 1), α_new j • e' j =
            ∑ i : Fin n, β (Fin.castSucc i) • d (Fin.castSucc i) -
              ∑ j, α' j • e j from by rw [h_ext_sum, h_split]; abel]
        exact hα'_ker
      ·
        rw [h_split]
        have h_rearr :
            (∑ i : Fin n, β (Fin.castSucc i) • d (Fin.castSucc i)) +
              β (Fin.last n) • v =
            (∑ j : Fin (k + 1), α_new j • e' j) +
            (∑ i : Fin n, β (Fin.castSucc i) • d (Fin.castSucc i) -
              ∑ j, α' j • e j) := by
          rw [h_ext_sum]; abel
        rw [h_rearr, gs_seminorm_add_kernel p _ _ hα'_ker,
            p.sq_sum_orthonormal hp e' he'_orth]

end GramSchmidt

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
lemma gram_schmidt_seminorm (p : Seminorm ℝ E) (hp : p.IsHilbertian)
    (N : ℕ) (d : Fin N → E) :
    ∃ (k : ℕ) (e : Fin k → E),
      p.IsOrthonormalSeq e ∧
      (∀ (β : Fin N → ℝ), ∃ (α : Fin k → ℝ),
        p (∑ i, β i • d i - ∑ j, α j • e j) = 0 ∧
        p (∑ i, β i • d i) ^ 2 = ∑ j, α j ^ 2) :=
  gram_schmidt_seminorm_aux p hp N d

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
lemma concentrationBadSetN_measure_bound
    (Φ : E → ℂ) (ν : Measure (E → ℝ)) [IsProbabilityMeasure ν]
    (h_cf_joint : ∀ (n : ℕ) (s : Fin n → ℝ) (x : Fin n → E),
      ∫ ω : E → ℝ, exp (I * ↑(∑ i, s i * ω (x i))) ∂ν =
        Φ (∑ i, s i • x i))
    (h_normalized : Φ 0 = 1)
    (d : ℕ → E) (p : Seminorm ℝ E) (_hp : p.IsHilbertian)
    (h_cf_kernel : ∀ z, p z = 0 → ∀ t : ℝ, Φ (t • z) = 1)
    {k : ℕ} (e : Fin k → E) (_he : p.IsOrthonormalSeq e)
    (h_decomp : ∀ c : ℕ →₀ ℚ, ∃ (α : Fin k → ℝ),
      p (c.sum (fun i a => (a : ℝ) • d i) - ∑ j, α j • e j) = 0 ∧
      p (c.sum (fun i a => (a : ℝ) • d i)) ^ 2 = ∑ j, α j ^ 2)
    (R : ℝ) (hR : 0 < R) (N : ℕ) :
    ν (concentrationBadSetN d p R N) ≤
      ν {ω : E → ℝ | R ^ 2 < ∑ j : Fin k, (ω (e j)) ^ 2} := by
  choose α hα_ker hα_parseval using h_decomp
  have h_ae_decomp : ∀ᵐ ω ∂ν, ∀ c : ℕ →₀ ℚ,
      ω (c.sum (fun i a => (a : ℝ) • d i)) = ∑ j, (α c) j * ω (e j) := by
    rw [eventually_countable_forall]; intro c
    set z_c := c.sum (fun i a => (a : ℝ) • d i) - ∑ j, (α c) j • e j
    have h_z_zero := kernel_eval_ae_zero Φ ν h_cf_joint h_normalized p z_c
      (hα_ker c) (h_cf_kernel z_c (hα_ker c))
    let e' : Fin (k + 1) → E := Fin.cons z_c e
    let β' : Fin (k + 1) → ℝ := Fin.cons 1 (α c)
    have h_sum_eq : (∑ j, β' j • e' j) = c.sum (fun i a => (a : ℝ) • d i) := by
      rw [Fin.sum_univ_succ]
      simp only [e', β', Fin.cons_zero, Fin.cons_succ, one_smul]
      exact sub_add_cancel _ _
    have h_lin := linear_combination_ae Φ ν h_cf_joint h_normalized e' β'
    filter_upwards [h_z_zero, h_lin] with ω h_z h_xc
    rw [h_sum_eq] at h_xc; rw [h_xc, Fin.sum_univ_succ]
    simp only [e', β', Fin.cons_zero, Fin.cons_succ, one_mul, h_z, zero_add]
  set tail := {ω : E → ℝ | R ^ 2 < ∑ j : Fin k, (ω (e j)) ^ 2}
  set null_set := {ω : E → ℝ | ¬∀ c : ℕ →₀ ℚ,
    ω (c.sum (fun i a => (a : ℝ) • d i)) = ∑ j, (α c) j * ω (e j)}
  have h_null : ν null_set = 0 := ae_iff.mp h_ae_decomp
  have h_sub : concentrationBadSetN d p R N ⊆ tail ∪ null_set := by
    intro ω hω
    by_contra h_not
    simp only [Set.mem_union, not_or] at h_not
    obtain ⟨h_not_tail, h_not_null⟩ := h_not
    simp only [tail, null_set, Set.mem_setOf_eq, not_lt, not_not] at h_not_tail h_not_null
    obtain ⟨c, _, hc_bad⟩ := hω
    apply hc_bad
    rw [h_not_null c]
    have h_cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (α c) (fun j => ω (e j))
    have h_sq : (∑ j, (α c) j * ω (e j)) ^ 2 ≤
        (R * p (c.sum fun i a => (a : ℝ) • d i)) ^ 2 := by
      calc (∑ j, (α c) j * ω (e j)) ^ 2
          ≤ (∑ j, (α c) j ^ 2) * (∑ j, ω (e j) ^ 2) := h_cs
        _ = p (c.sum fun i a => (a : ℝ) • d i) ^ 2 * (∑ j, ω (e j) ^ 2) := by
            rw [hα_parseval c]
        _ ≤ p (c.sum fun i a => (a : ℝ) • d i) ^ 2 * R ^ 2 :=
            mul_le_mul_of_nonneg_left h_not_tail (sq_nonneg _)
        _ = (R * p (c.sum fun i a => (a : ℝ) • d i)) ^ 2 := by ring
    exact abs_le_of_sq_le_sq h_sq (by positivity)
  calc ν (concentrationBadSetN d p R N)
      ≤ ν (tail ∪ null_set) := measure_mono h_sub
    _ ≤ ν tail + ν null_set := measure_union_le _ _
    _ = ν tail := by rw [h_null, add_zero]

private lemma joint_kernel_bound_finite
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (Φ : E → ℂ) (ν : Measure (E → ℝ)) [IsProbabilityMeasure ν]
    (h_cf_joint : ∀ (n : ℕ) (s : Fin n → ℝ) (x : Fin n → E),
      ∫ ω : E → ℝ, exp (I * ↑(∑ i, s i * ω (x i))) ∂ν =
        Φ (∑ i, s i • x i))
    (_h_normalized : Φ 0 = 1)
    (ε_q : ℝ) (hε_q : 0 < ε_q)
    (n : ℕ) (z : Fin n → E)
    (h_cf_bound : ∀ t : Fin n → ℝ,
      1 - (Φ (∑ i, t i • z i)).re ≤ ε_q) :
    ν {ω : E → ℝ | ∃ i : Fin n, ω (z i) ≠ 0} ≤ ENNReal.ofReal ε_q := by
  rcases n with _ | n
  · simp
  set V := EuclideanSpace ℝ (Fin (n + 1)) with hV_def
  let toLp := MeasurableEquiv.toLp (p := 2) (X := Fin (n + 1) → ℝ)
  let eval_z : (E → ℝ) → V := fun ω => toLp (fun j => ω (z j))
  have h_meas_z : Measurable eval_z :=
    toLp.measurable.comp (measurable_pi_iff.mpr (fun j => measurable_pi_apply (z j)))
  let μ := ν.map eval_z
  haveI h_prob : IsProbabilityMeasure μ :=
    inferInstance
  let μ' : ProbabilityMeasure V := ⟨μ, h_prob⟩
  have h_coord : ∀ (ω : E → ℝ) (i : Fin (n + 1)), (eval_z ω) i = ω (z i) := by
    intro ω i; rfl
  have h_inner : ∀ (ω : E → ℝ) (v : V),
      @inner ℝ V _ (eval_z ω) v = ∑ j, v j * ω (z j) := by
    intro ω v; erw [PiLp.inner_apply]
    simp only [show ∀ (a b : ℝ), @inner ℝ ℝ _ a b = b * a from
      fun a b => RCLike.inner_apply a b, h_coord]
  have h_cf : ∀ v : V, charFun μ'.toMeasure v = Φ (∑ i, v i • z i) := by
    intro v; rw [charFun_apply]
    show ∫ y : V, cexp (@inner ℝ V _ y v * I) ∂(ν.map eval_z) = Φ (∑ i, v i • z i)
    rw [integral_map h_meas_z.aemeasurable (by fun_prop)]
    simp_rw [h_inner]
    have h_eq : ∀ ω : E → ℝ,
        cexp (↑(∑ j : Fin (n + 1), v j * ω (z j)) * I) =
        cexp (I * ↑(∑ j, v j * ω (z j))) := by
      intro ω; congr 1; ring
    simp_rw [h_eq]
    exact h_cf_joint (n + 1) (fun j => v j) z
  have h_cf_re_bound : ∀ v : V, 1 - (charFun μ'.toMeasure v).re ≤ ε_q := by
    intro v; rw [h_cf]; exact h_cf_bound (fun j => v j)
  have h_gauss : ∀ σ : ℝ, 0 < σ →
      ∫ y, (1 - Real.exp (-(σ ^ 2 * ‖y‖ ^ 2 / 2))) ∂μ'.toMeasure ≤ ε_q := by
    intro σ hσ
    rw [fubini_gaussian_charFun μ' (charFun μ'.toMeasure) (fun _ => rfl) σ hσ]
    set C := ∫ x : V, gaussDensity σ x with hC_def
    have hC_pos : 0 < C := gaussDensity_integral_pos' (V := V) σ hσ
    have hCinv_nn : 0 ≤ C⁻¹ := inv_nonneg.mpr hC_pos.le
    calc C⁻¹ * ∫ x : V, gaussDensity σ x * (1 - (charFun μ'.toMeasure x).re)
        ≤ C⁻¹ * ∫ x : V, gaussDensity σ x * ε_q := by
          apply mul_le_mul_of_nonneg_left _ hCinv_nn
          apply integral_mono
          · have h1 := gaussDensity_mul_charFun_re_integrable' μ' _ (fun _ => rfl) σ hσ
            have h2 := gaussDensity_integrable' (V := V) σ hσ
            exact h2.sub h1 |>.congr
              (Filter.Eventually.of_forall fun x => by simp [Pi.sub_apply]; ring)
          · exact (gaussDensity_integrable' (V := V) σ hσ).mul_const ε_q
          · intro x
            apply mul_le_mul_of_nonneg_left (h_cf_re_bound x) (gaussDensity_nonneg' σ x)
      _ = ε_q := by
          rw [integral_mul_const ε_q (fun x => gaussDensity σ x)]
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hC_pos), one_mul]
  have h_norm_sq : ∀ ω : E → ℝ, ‖eval_z ω‖ ^ 2 = ∑ i, ω (z i) ^ 2 := by
    intro ω
    rw [EuclideanSpace.norm_eq]
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
    congr 1; ext i; simp [h_coord]
  have h_gauss_orig : ∀ σ : ℝ, 0 < σ →
      ∫ ω, (1 - Real.exp (-(σ ^ 2 * (∑ i, ω (z i) ^ 2) / 2))) ∂ν ≤ ε_q := by
    intro σ hσ
    have := h_gauss σ hσ
    rw [show μ'.toMeasure = ν.map eval_z from rfl] at this
    rw [integral_map h_meas_z.aemeasurable] at this
    · convert this using 1; congr 1; ext ω; congr 2; rw [h_norm_sq]
    · exact (continuous_const.sub (by fun_prop :
        Continuous (fun y : V => Real.exp (-(σ ^ 2 * ‖y‖ ^ 2 / 2))))).aestronglyMeasurable
  set S : (E → ℝ) → ℝ := fun ω => ∑ i, ω (z i) ^ 2
  have h_bad_eq : {ω : E → ℝ | ∃ i, ω (z i) ≠ 0} = {ω | 0 < S ω} := by
    ext ω; simp only [S, Set.mem_setOf_eq]
    constructor
    · rintro ⟨i, hi⟩
      exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by positivity⟩
    · intro hS; by_contra h_all; push Not at h_all
      exact absurd (Finset.sum_eq_zero (fun i _ => by rw [h_all i, sq, mul_zero])) (ne_of_gt hS)
  have h_union : {ω : E → ℝ | 0 < S ω} =
      ⋃ m : ℕ, {ω | (1 : ℝ) / (↑m + 1) ≤ S ω} := by
    ext ω; simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro hS
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / S ω)
      refine ⟨m, ?_⟩
      rw [div_le_iff₀ (show (0 : ℝ) < ↑m + 1 from by positivity)]
      have := (div_lt_iff₀ hS).mp hm
      linarith
    · rintro ⟨m, hm⟩; exact lt_of_lt_of_le (by positivity) hm
  have h_mono : Monotone (fun m : ℕ => {ω : E → ℝ | (1 : ℝ) / (↑m + 1) ≤ S ω}) := by
    intro m₁ m₂ h ω hω; simp only [Set.mem_setOf_eq] at hω ⊢
    exact le_trans (div_le_div_of_nonneg_left zero_le_one (by positivity : (0 : ℝ) < ↑m₁ + 1)
      (by exact_mod_cast Nat.add_le_add_right h 1)) hω
  have h_level : ∀ m : ℕ,
      ν {ω : E → ℝ | (1 : ℝ) / (↑m + 1) ≤ S ω} ≤ ENNReal.ofReal ε_q := by
    intro m
    set δ := (1 : ℝ) / (↑m + 1)
    have hδ_pos : 0 < δ := by positivity
    have hA_ne_top : ν {ω | δ ≤ S ω} ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_ne_top ν Set.univ) (measure_mono (Set.subset_univ _))
    rw [← ENNReal.ofReal_toReal hA_ne_top]; apply ENNReal.ofReal_le_ofReal
    have h_cheb : ∀ σ : ℝ, 0 < σ →
        (1 - Real.exp (-(σ ^ 2 * δ / 2))) * (ν {ω | δ ≤ S ω}).toReal ≤ ε_q := by
      intro σ hσ
      have h_int_σ := h_gauss_orig σ hσ
      set c_σ := 1 - Real.exp (-(σ ^ 2 * δ / 2))
      have hc_σ_nn : 0 ≤ c_σ := by
        simp only [c_σ]; linarith [Real.exp_le_one_iff.mpr (by nlinarith : -(σ ^ 2 * δ / 2) ≤ 0)]
      have h_nn : ∀ ω, 0 ≤ 1 - Real.exp (-(σ ^ 2 * (S ω) / 2)) := by
        intro ω
        have : S ω = ∑ i : Fin (n + 1), ω (z i) ^ 2 := rfl
        linarith [Real.exp_le_one_iff.mpr (show -(σ ^ 2 * (S ω) / 2) ≤ 0 by
          nlinarith [sq_nonneg σ, Finset.sum_nonneg
            (fun i (_ : i ∈ Finset.univ) => sq_nonneg (ω (z i)))])]
      have h_S_meas : Measurable S :=
        Finset.measurable_sum _ (fun i _ => (measurable_pi_apply (z i)).pow_const 2)
      have h_exp_int : Integrable (fun ω : E → ℝ => Real.exp (-(σ ^ 2 * (S ω) / 2))) ν := by
        apply (integrable_const (1 : ℝ)).mono'
        · exact ((measurable_const.mul h_S_meas |>.div_const 2 |>.neg).exp.aestronglyMeasurable)
        · filter_upwards with ω
          simp only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr (by
            nlinarith [sq_nonneg σ,
              Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (ω (z i)))])
      have h_f_int : Integrable (fun ω : E → ℝ => 1 - Real.exp (-(σ ^ 2 * (S ω) / 2))) ν :=
        (integrable_const 1).sub h_exp_int
      calc c_σ * (ν {ω | δ ≤ S ω}).toReal
          = ∫ _ in {ω | δ ≤ S ω}, c_σ ∂ν := by
            rw [setIntegral_const, measureReal_def, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω in {ω | δ ≤ S ω}, (1 - Real.exp (-(σ ^ 2 * (S ω) / 2))) ∂ν := by
            apply setIntegral_mono_on (integrable_const _) h_f_int.integrableOn
              (measurableSet_le measurable_const h_S_meas)
              fun ω hω => by
                simp only [Set.mem_setOf_eq] at hω
                have : Real.exp (-(σ ^ 2 * (S ω) / 2)) ≤ Real.exp (-(σ ^ 2 * δ / 2)) :=
                  Real.exp_le_exp_of_le (by nlinarith [sq_nonneg σ])
                linarith
        _ ≤ ∫ ω, (1 - Real.exp (-(σ ^ 2 * (S ω) / 2))) ∂ν :=
            setIntegral_le_integral h_f_int (Filter.Eventually.of_forall h_nn)
        _ ≤ ε_q := h_int_σ
    apply le_of_forall_pos_lt_add
    intro η hη
    set target := Real.log ((ε_q + η) / η) with h_target
    have h_target_pos : 0 < target := by
      rw [h_target]; exact Real.log_pos (by rw [lt_div_iff₀ hη]; linarith)
    set σ₀ := Real.sqrt (2 * target / δ + 1)
    have hσ₀_pos : 0 < σ₀ := Real.sqrt_pos_of_pos (by positivity)
    have hσ₀_sq : σ₀ ^ 2 = 2 * target / δ + 1 := by
      simp only [σ₀, sq]
      exact Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 * target / δ + 1)
    have h_exp_small : Real.exp (-(σ₀ ^ 2 * δ / 2)) < η / (ε_q + η) := by
      rw [hσ₀_sq]
      have h_neg_eq : -((2 * target / δ + 1) * δ / 2) = -(target + δ / 2) := by
        field_simp
      rw [h_neg_eq]
      have h_ratio_pos : (0 : ℝ) < η / (ε_q + η) := by positivity
      rw [← Real.lt_log_iff_exp_lt h_ratio_pos]
      have h_log_ratio : Real.log (η / (ε_q + η)) = -target := by
        rw [Real.log_div (by linarith) (by linarith : ε_q + η ≠ 0)]
        have : Real.log (ε_q + η) - Real.log η = target := by
          rw [← Real.log_div (by linarith) (by linarith : η ≠ 0), h_target]
        linarith
      linarith [h_log_ratio]
    have h_bound := h_cheb σ₀ hσ₀_pos
    have h_sum_one : ε_q / (ε_q + η) + η / (ε_q + η) = 1 := by field_simp
    have h_c_lb : ε_q / (ε_q + η) < 1 - Real.exp (-(σ₀ ^ 2 * δ / 2)) := by linarith
    have h_c_pos : 0 < 1 - Real.exp (-(σ₀ ^ 2 * δ / 2)) :=
      lt_trans (by positivity : (0 : ℝ) < ε_q / (ε_q + η)) h_c_lb
    calc (ν {ω | δ ≤ S ω}).toReal
        ≤ ε_q / (1 - Real.exp (-(σ₀ ^ 2 * δ / 2))) := by
          rw [le_div_iff₀ h_c_pos, mul_comm]
          exact h_bound
      _ < ε_q / (ε_q / (ε_q + η)) := by
          apply div_lt_div_of_pos_left hε_q (by positivity) h_c_lb
      _ = ε_q + η := by field_simp
  rw [h_bad_eq, h_union]
  exact le_of_tendsto' (tendsto_measure_iUnion_atTop h_mono) h_level

private lemma kernel_concentration_bound
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (Φ : E → ℂ) (ν : Measure (E → ℝ)) [IsProbabilityMeasure ν]
    (h_cf_joint : ∀ (n : ℕ) (s : Fin n → ℝ) (x : Fin n → E),
      ∫ ω : E → ℝ, exp (I * ↑(∑ i, s i * ω (x i))) ∂ν =
        Φ (∑ i, s i • x i))
    (h_normalized : Φ 0 = 1)
    (p_m : Seminorm ℝ E)
    (ε_q : ℝ) (hε_q : 0 < ε_q)
    (h_kernel_bound : ∀ x : E, p_m x = 0 → ∀ t : ℝ, 1 - (Φ (t • x)).re ≤ ε_q)
    (d : ℕ → E) (N : ℕ)
    {k : ℕ} (e : Fin k → E)
    (α_map : (ℕ →₀ ℚ) → Fin k → ℝ)
    (h_ker_decomp : ∀ c : ℕ →₀ ℚ, c.support ⊆ Finset.range N →
      p_m (c.sum (fun i a => (a : ℝ) • d i) - ∑ j, α_map c j • e j) = 0) :
    ν {ω : E → ℝ | ∃ c : ℕ →₀ ℚ, c.support ⊆ Finset.range N ∧
      ω (c.sum (fun i a => (a : ℝ) • d i)) ≠
        ∑ j : Fin k, α_map c j * ω (e j)} ≤
      ENNReal.ofReal ε_q := by
  let z (c : ℕ →₀ ℚ) : E := c.sum (fun i a => (a : ℝ) • d i) - ∑ j, α_map c j • e j
  have h_kernel_sum : ∀ (n : ℕ) (c_list : Fin n → ℕ →₀ ℚ)
      (h_supp : ∀ i, (c_list i).support ⊆ Finset.range N)
      (t : Fin n → ℝ),
      p_m (∑ i, t i • z (c_list i)) = 0 := by
    intro n c_list h_supp t
    apply le_antisymm _ (apply_nonneg _ _)
    have h_each : ∀ i, p_m (z (c_list i)) = 0 := fun i => h_ker_decomp _ (h_supp i)
    suffices h : ∀ (S : Finset (Fin n)),
        p_m (∑ i ∈ S, t i • z (c_list i)) = 0 by
      linarith [h Finset.univ, apply_nonneg p_m (∑ i, t i • z (c_list i))]
    intro S
    induction S using Finset.induction with
    | empty => simp [map_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hv : p_m (t a • z (c_list a)) = 0 := by
        rw [map_smul_eq_mul, h_each, mul_zero]
      linarith [map_add_le_add p_m (t a • z (c_list a))
        (∑ x ∈ s, t x • z (c_list x)), apply_nonneg p_m
        (t a • z (c_list a) + ∑ x ∈ s, t x • z (c_list x))]
  have h_joint_cf : ∀ (n : ℕ) (c_list : Fin n → ℕ →₀ ℚ)
      (h_supp : ∀ i, (c_list i).support ⊆ Finset.range N)
      (t : Fin n → ℝ),
      1 - (Φ (∑ i, t i • z (c_list i))).re ≤ ε_q := by
    intro n c_list h_supp t
    have h_ker := h_kernel_sum n c_list h_supp t
    have h_bound := h_kernel_bound _ h_ker 1
    rwa [one_smul] at h_bound
  let x_c (c : ℕ →₀ ℚ) : E := c.sum (fun i a => (a : ℝ) • d i)
  have h_lin_ae : ∀ c : ℕ →₀ ℚ, c.support ⊆ Finset.range N →
      ∀ᵐ ω ∂ν, ω (x_c c) = ω (z c) + ∑ j, α_map c j * ω (e j) := by
    intro c hc
    let e' : Fin (k + 1) → E := Fin.cons (z c) e
    let β' : Fin (k + 1) → ℝ := Fin.cons 1 (α_map c)
    have h_sum_eq : ∑ j : Fin (k + 1), β' j • e' j = x_c c := by
      rw [Fin.sum_univ_succ]
      simp only [e', β', Fin.cons_zero, Fin.cons_succ, one_smul]
      exact sub_add_cancel _ _
    have h_lin := linear_combination_ae Φ ν h_cf_joint h_normalized e' β'
    filter_upwards [h_lin] with ω hω
    rw [h_sum_eq] at hω
    rw [hω, Fin.sum_univ_succ]
    simp [e', β', Fin.cons_zero, Fin.cons_succ, one_mul]
  set bad_set := {ω : E → ℝ | ∃ c : ℕ →₀ ℚ, c.support ⊆ Finset.range N ∧
    ω (x_c c) ≠ ∑ j : Fin k, α_map c j * ω (e j)}
  set z_bad := {ω : E → ℝ | ∃ c : ℕ →₀ ℚ, c.support ⊆ Finset.range N ∧ ω (z c) ≠ 0}
  have h_lin_all : ∀ᵐ ω ∂ν, ∀ c : ℕ →₀ ℚ, c.support ⊆ Finset.range N →
      ω (x_c c) = ω (z c) + ∑ j, α_map c j * ω (e j) := by
    rw [eventually_countable_forall]
    intro c
    by_cases hc : c.support ⊆ Finset.range N
    · filter_upwards [h_lin_ae c hc] with ω hω _
      exact hω
    · filter_upwards with ω hc'
      exact absurd hc' hc
  have h_sub : bad_set ⊆ z_bad ∪ {ω | ¬∀ c : ℕ →₀ ℚ, c.support ⊆ Finset.range N →
      ω (x_c c) = ω (z c) + ∑ j, α_map c j * ω (e j)} := by
    intro ω hω
    by_cases h_all : ∀ c : ℕ →₀ ℚ, c.support ⊆ Finset.range N →
        ω (x_c c) = ω (z c) + ∑ j, α_map c j * ω (e j)
    · left
      obtain ⟨c, hc_supp, hc_bad⟩ := hω
      refine ⟨c, hc_supp, ?_⟩
      rw [h_all c hc_supp] at hc_bad
      intro hz; apply hc_bad; linarith
    · right; exact h_all
  have h_null : ν {ω | ¬∀ c : ℕ →₀ ℚ, c.support ⊆ Finset.range N →
      ω (x_c c) = ω (z c) + ∑ j, α_map c j * ω (e j)} = 0 :=
    ae_iff.mp h_lin_all
  have h_z_bad_bound : ν z_bad ≤ ENNReal.ofReal ε_q := by
    haveI : Countable (ℕ →₀ ℚ) := inferInstance
    have h_finite_bound : ∀ (n : ℕ) (c_list : Fin n → ℕ →₀ ℚ),
        (∀ i, (c_list i).support ⊆ Finset.range N) →
        ν {ω | ∃ i : Fin n, ω (z (c_list i)) ≠ 0} ≤ ENNReal.ofReal ε_q := by
      intro n c_list h_supp
      exact joint_kernel_bound_finite Φ ν h_cf_joint h_normalized ε_q hε_q n
        (fun i => z (c_list i))
        (fun t => h_joint_cf n c_list h_supp t)
    haveI : Nonempty (ℕ →₀ ℚ) := ⟨0⟩
    obtain ⟨f, hf_surj⟩ := exists_surjective_nat (ℕ →₀ ℚ)
    let S (M : ℕ) : Set (E → ℝ) := {ω | ∃ i : Fin M,
      (f i).support ⊆ Finset.range N ∧ ω (z (f i)) ≠ 0}
    have h_mono : Monotone S := by
      intro M₁ M₂ hle ω ⟨⟨i, hi⟩, hsupp, hne⟩
      exact ⟨⟨i, Nat.lt_of_lt_of_le hi hle⟩, hsupp, hne⟩
    have h_union : z_bad = ⋃ M, S M := by
      ext ω
      simp only [z_bad, S, Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨c, hsupp, hne⟩
        obtain ⟨i, rfl⟩ := hf_surj c
        exact ⟨i + 1, ⟨i, Nat.lt_succ_iff.mpr le_rfl⟩, hsupp, hne⟩
      · rintro ⟨M, ⟨i, _⟩, hsupp, hne⟩
        exact ⟨f i, hsupp, hne⟩
    have h_S_bound : ∀ M, ν (S M) ≤ ENNReal.ofReal ε_q := by
      intro M
      let good : Finset (Fin M) :=
        Finset.univ.filter (fun i => (f i).support ⊆ Finset.range N)
      have h_S_eq : S M = {ω | ∃ i ∈ good, ω (z (f i)) ≠ 0} := by
        ext ω
        simp only [S, good, Set.mem_setOf_eq, Finset.mem_filter, Finset.mem_univ,
          true_and]
      rw [h_S_eq]
      let n := good.card
      let c_list : Fin n → ℕ →₀ ℚ := fun j => f (good.equivFin.symm j)
      have h_c_supp : ∀ j, (c_list j).support ⊆ Finset.range N := by
        intro j
        have := (good.equivFin.symm j).2
        simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this
      have h_set_eq : {ω : E → ℝ | ∃ i ∈ good, ω (z (f i)) ≠ 0} =
          {ω | ∃ j : Fin n, ω (z (c_list j)) ≠ 0} := by
        ext ω
        simp only [Set.mem_setOf_eq, c_list]
        constructor
        · rintro ⟨i, hi, hne⟩
          exact ⟨good.equivFin ⟨i, hi⟩, by rwa [Equiv.symm_apply_apply]⟩
        · rintro ⟨j, hne⟩
          exact ⟨good.equivFin.symm j, (good.equivFin.symm j).2,
            by rwa [show f (good.equivFin.symm j) = c_list j from rfl]⟩
      rw [h_set_eq]
      exact h_finite_bound n c_list h_c_supp
    rw [h_union]
    exact le_of_tendsto' (tendsto_measure_iUnion_atTop h_mono) h_S_bound
  calc ν bad_set
      ≤ ν (z_bad ∪ {ω | ¬∀ c, c.support ⊆ Finset.range N →
          ω (x_c c) = ω (z c) + ∑ j, α_map c j * ω (e j)}) := measure_mono h_sub
    _ ≤ ν z_bad + ν {ω | ¬∀ c, c.support ⊆ Finset.range N →
          ω (x_c c) = ω (z c) + ∑ j, α_map c j * ω (e j)} := measure_union_le _ _
    _ = ν z_bad + 0 := by rw [h_null]
    _ = ν z_bad := add_zero _
    _ ≤ ENNReal.ofReal ε_q := h_z_bad_bound

private lemma tail_bound_uniform
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (Φ : E → ℂ) (ν : Measure (E → ℝ)) [IsProbabilityMeasure ν]
    (h_cf_joint : ∀ (n : ℕ) (s : Fin n → ℝ) (x : Fin n → E),
      ∫ ω : E → ℝ, exp (I * ↑(∑ i, s i * ω (x i))) ∂ν =
        Φ (∑ i, s i • x i))
    (_h_norm_le : ∀ x : E, ‖Φ x‖ ≤ 1)
    (p_inner : Seminorm ℝ E) (hp_inner : p_inner.IsHilbertian)
    (ε_q K : ℝ) (hε_q : 0 < ε_q) (hK : 0 ≤ K)
    (h_quad : ∀ x : E, 1 - (Φ x).re ≤ ε_q + K * p_inner x ^ 2)
    (C_HS : ℝ) (hC_HS : 0 ≤ C_HS)
    (δ : ℝ) (hδ : 0 < δ) (hε_q_lt_δ : ε_q < δ)
    (p_outer : Seminorm ℝ E)
    (h_HS : ∀ (n : ℕ) (e : Fin n → E),
      p_outer.IsOrthonormalSeq e → ∑ i, p_inner (e i) ^ 2 ≤ C_HS) :
    ∃ (R : ℝ), 0 < R ∧ ∀ (k : ℕ) (e : Fin k → E),
      p_outer.IsOrthonormalSeq e →
      ν {ω : E → ℝ | R ^ 2 < ∑ j : Fin k, (ω (e j)) ^ 2} ≤ ENNReal.ofReal δ := by
  have h_gauss_ν : ∀ (σ : ℝ) (hσ : 0 < σ) (k : ℕ) (e : Fin k → E)
      (_ : p_outer.IsOrthonormalSeq e),
      ∫ ω, (1 - Real.exp (-(σ ^ 2 * (∑ i, ω (e i) ^ 2) / 2))) ∂ν ≤
        ε_q + K * σ ^ 2 * C_HS := by
    intro σ hσ k e he
    rcases k with _ | k
    · simp [Finset.sum_empty, Real.exp_zero]
      linarith [mul_nonneg (mul_nonneg hK (sq_nonneg σ)) hC_HS]
    set V := EuclideanSpace ℝ (Fin (k + 1)) with hV_def
    let toLp := MeasurableEquiv.toLp (p := 2) (X := Fin (k + 1) → ℝ)
    let eval_e : (E → ℝ) → V := fun ω => toLp (fun j => ω (e j))
    have h_meas_e : Measurable eval_e :=
      toLp.measurable.comp (measurable_pi_iff.mpr (fun j => measurable_pi_apply (e j)))
    let μ := ν.map eval_e
    haveI h_prob : IsProbabilityMeasure μ :=
      inferInstance
    let μ' : ProbabilityMeasure V := ⟨μ, h_prob⟩
    have h_coord : ∀ (ω : E → ℝ) (i : Fin (k + 1)), (eval_e ω) i = ω (e i) := fun _ _ => rfl
    have h_inner_V : ∀ (ω : E → ℝ) (v : V),
        @inner ℝ V _ (eval_e ω) v = ∑ j, v j * ω (e j) := by
      intro ω v; erw [PiLp.inner_apply]
      simp only [show ∀ (a b : ℝ), @inner ℝ ℝ _ a b = b * a from
        fun a b => RCLike.inner_apply a b, h_coord]
    have h_cf : ∀ v : V, charFun μ'.toMeasure v = Φ (∑ i, v i • e i) := by
      intro v; rw [charFun_apply]
      show ∫ y : V, cexp (@inner ℝ V _ y v * I) ∂(ν.map eval_e) = Φ (∑ i, v i • e i)
      rw [integral_map h_meas_e.aemeasurable (by fun_prop)]
      simp_rw [h_inner_V, show ∀ ω : E → ℝ,
        cexp (↑(∑ j, v j * ω (e j)) * I) = cexp (I * ↑(∑ j, v j * ω (e j)))
        from fun _ => by congr 1; ring]
      exact h_cf_joint (k + 1) (fun j => v j) e
    have h_cf_re_bound : ∀ v : V,
        1 - (charFun μ'.toMeasure v).re ≤ ε_q + K * p_inner (∑ i, v i • e i) ^ 2 := by
      intro v; rw [h_cf]; exact h_quad _
    let Mij : Fin (k + 1) → Fin (k + 1) → ℝ := fun j l => p_inner.innerProd (e j) (e l)
    let S_fun : V → V := fun v => toLp (fun j => ∑ l, Mij j l * v l)
    have hS_coord : ∀ (v : V) (j : Fin (k + 1)),
        (S_fun v) j = ∑ l, Mij j l * v l := fun _ _ => rfl
    have hS_coord' : ∀ (v : V) (j : Fin (k + 1)),
        (S_fun v).ofLp j = ∑ l, Mij j l * v.ofLp l := fun u j => hS_coord u j
    have hS_add : ∀ v w : V, S_fun (v + w) = S_fun v + S_fun w := by
      intro v w; apply PiLp.ext; intro j
      change ∑ l, Mij j l * ((v + w : V) : Fin _ → ℝ) l =
        ((∑ l, Mij j l * (v : Fin _ → ℝ) l) + (∑ l, Mij j l * (w : Fin _ → ℝ) l))
      rw [show ((v + w : V) : Fin _ → ℝ) = (v : Fin _ → ℝ) + (w : Fin _ → ℝ) from rfl]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by simp [Pi.add_apply]; ring
    have hS_smul : ∀ (c : ℝ) (v : V), S_fun (c • v) = c • S_fun v := by
      intro c v; apply PiLp.ext; intro j
      change ∑ l, Mij j l * ((c • v : V) : Fin _ → ℝ) l =
        c * (∑ l, Mij j l * (v : Fin _ → ℝ) l)
      rw [show ((c • v : V) : Fin _ → ℝ) = c • (v : Fin _ → ℝ) from rfl]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by simp [Pi.smul_apply, smul_eq_mul]; ring
    let S_lm : V →ₗ[ℝ] V := {
      toFun := S_fun
      map_add' := hS_add
      map_smul' := hS_smul }
    let S : V →L[ℝ] V := LinearMap.toContinuousLinearMap S_lm
    have h_qf : ∀ v : V, quadForm S v = p_inner (∑ i, v i • e i) ^ 2 := by
      intro v
      show @inner ℝ V _ v (S_fun v) = _
      erw [PiLp.inner_apply]
      simp_rw [show ∀ (a b : ℝ), @inner ℝ ℝ _ a b = b * a from
        fun a b => RCLike.inner_apply a b, hS_coord', Finset.sum_mul]
      rw [← Seminorm.innerProd_self p_inner, p_inner.innerProd_sum_left hp_inner]
      simp_rw [gs_innerProd_sum_right p_inner hp_inner,
        p_inner.innerProd_smul_left hp_inner, gs_innerProd_smul_right p_inner hp_inner]
      congr 1; ext j; congr 1; ext l; ring
    have hS_pos : S.IsPositive := by
      refine ⟨fun v w => ?_, fun v => ?_⟩
      ·
        show @inner ℝ V _ (S_fun v) w = @inner ℝ V _ v (S_fun w)
        have h_expand_inner : ∀ (a b : V),
            @inner ℝ V _ (S_fun a) b = ∑ j, ∑ l, Mij j l * a l * b j := by
          intro a b; erw [PiLp.inner_apply]
          simp_rw [show ∀ (a b : ℝ), @inner ℝ ℝ _ a b = b * a from
            fun a b => RCLike.inner_apply a b, hS_coord', Finset.mul_sum]
          congr 1; ext j; congr 1; ext l; ring
        rw [h_expand_inner]
        rw [show @inner ℝ V _ v (S_fun w) = @inner ℝ V _ (S_fun w) v from
          (real_inner_comm v (S_fun w)).symm]
        rw [h_expand_inner]
        rw [Finset.sum_comm (f := fun j l => Mij j l * w l * v j)]
        congr 1; ext j; congr 1; ext l
        have : Mij l j = Mij j l := (Seminorm.innerProd_comm p_inner _ _).symm
        rw [this]; ring
      ·
        have : 0 ≤ quadForm S v := by rw [h_qf]; positivity
        simp only [quadForm] at this ⊢
        rwa [real_inner_comm] at this
    have h_trace : ∀ (ι : Type) [Fintype ι] (b : OrthonormalBasis ι ℝ V),
        ∑ i, @inner ℝ V _ (b i) (S (b i)) ≤ C_HS := by
      intro ι _ b
      have hqf_b : ∀ i, @inner ℝ V _ (b i) (S (b i)) =
          p_inner (∑ j, (b i) j • e j) ^ 2 := by
        intro i; exact h_qf (b i)
      simp_rw [hqf_b]
      have h_expand : ∀ i, p_inner (∑ j, (b i) j • e j) ^ 2 =
          ∑ j, ∑ l, (b i) j * (b i) l * Mij j l := by
        intro i
        rw [← Seminorm.innerProd_self p_inner, p_inner.innerProd_sum_left hp_inner]
        simp_rw [gs_innerProd_sum_right p_inner hp_inner,
          p_inner.innerProd_smul_left hp_inner, gs_innerProd_smul_right p_inner hp_inner]
        congr 1; ext j; congr 1; ext l; ring
      simp_rw [h_expand]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      simp_rw [show ∀ (j l : Fin (k+1)) (i : ι),
        (b i) j * (b i) l * Mij j l = Mij j l * ((b i) j * (b i) l) from
        fun _ _ _ => by ring]
      simp_rw [← Finset.mul_sum]
      have h_parseval : ∀ (j l : Fin (k + 1)),
          ∑ i, (b i) j * (b i) l = if j = l then 1 else 0 := by
        intro j l
        have key := b.sum_inner_mul_inner
          (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single l 1)
        have h_single_left : ∀ (v : V),
            @inner ℝ V _ (EuclideanSpace.single j 1) v = v j := by
          intro v; erw [PiLp.inner_apply]
          simp only [show ∀ (a b : ℝ), @inner ℝ ℝ _ a b = b * a from
            fun a b => RCLike.inner_apply a b]
          simp [PiLp.single_apply]
        have h_single_right : ∀ (v : V),
            @inner ℝ V _ v (EuclideanSpace.single l 1) = v l := by
          intro v; erw [PiLp.inner_apply]
          simp only [show ∀ (a b : ℝ), @inner ℝ ℝ _ a b = b * a from
            fun a b => RCLike.inner_apply a b]
          simp [PiLp.single_apply]
        simp only [h_single_left, h_single_right, PiLp.single_apply] at key
        exact key.symm.symm
      suffices h_suff : ∑ j, Mij j j ≤ C_HS by
        apply le_trans _ h_suff
        apply le_of_eq
        apply Finset.sum_congr rfl; intro j _
        have h_collapse_j : ∀ l, Mij j l * (∑ i, (b i) j * (b i) l) =
            if j = l then Mij j l else 0 := by
          intro l; rw [h_parseval j l]; split_ifs <;> simp [*]
        simp only [h_collapse_j]
        simp
      simp_rw [show ∀ j : Fin (k + 1), Mij j j = p_inner (e j) ^ 2 from
        fun j => Seminorm.innerProd_self p_inner (e j)]
      exact h_HS (k + 1) e he
    have h_norm_sq : ∀ ω : E → ℝ, ‖eval_e ω‖ ^ 2 = ∑ i, ω (e i) ^ 2 := by
      intro ω
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
      congr 1; ext i; simp [h_coord]
    have h_gauss_V : ∫ y, (1 - Real.exp (-(σ ^ 2 * ‖y‖ ^ 2 / 2))) ∂μ'.toMeasure ≤
        ε_q + K * σ ^ 2 * C_HS := by
      rw [fubini_gaussian_charFun μ' (charFun μ'.toMeasure) (fun _ => rfl) σ hσ]
      set C := ∫ x : V, gaussDensity σ x
      have hC_pos : 0 < C := gaussDensity_integral_pos' (V := V) σ hσ
      have hCinv_nn : 0 ≤ C⁻¹ := inv_nonneg.mpr hC_pos.le
      have hpw : ∀ x : V, 1 - (charFun μ'.toMeasure x).re ≤
          ε_q + K * quadForm S x := by
        intro x; rw [h_cf, h_qf]; exact h_quad _
      have hgqf_int : Integrable (fun x => gaussDensity σ x * quadForm S x) volume :=
        gaussDensity_mul_quadForm_integrable' (V := V) σ hσ S
      have hg_int := gaussDensity_integrable' (V := V) σ hσ
      have hprod_int : Integrable (fun x => gaussDensity σ x *
          (1 - (charFun μ'.toMeasure x).re)) volume := by
        have h1 := gaussDensity_mul_charFun_re_integrable' μ' _ (fun _ => rfl) σ hσ
        exact hg_int.sub h1 |>.congr
          (Filter.Eventually.of_forall fun x => by simp [Pi.sub_apply]; ring)
      have hprod2_int : Integrable (fun x => gaussDensity σ x *
          (ε_q + K * quadForm S x)) volume := by
        have : (fun x => gaussDensity σ x * (ε_q + K * quadForm S x)) =
            (fun x => ε_q * gaussDensity σ x + K * (gaussDensity σ x * quadForm S x)) := by
          ext x; ring
        rw [this]; exact (hg_int.const_mul ε_q).add (hgqf_int.const_mul K)
      calc C⁻¹ * ∫ x : V, gaussDensity σ x * (1 - (charFun μ'.toMeasure x).re)
          ≤ C⁻¹ * ∫ x : V, gaussDensity σ x * (ε_q + K * quadForm S x) := by
            apply mul_le_mul_of_nonneg_left _ hCinv_nn
            exact integral_mono hprod_int hprod2_int fun x =>
              mul_le_mul_of_nonneg_left (hpw x) (gaussDensity_nonneg' σ x)
        _ = ε_q + K * (C⁻¹ * ∫ x : V, gaussDensity σ x * quadForm S x) := by
            rw [show (fun x => gaussDensity σ x * (ε_q + K * quadForm S x)) =
              (fun x => ε_q * gaussDensity σ x + K * (gaussDensity σ x * quadForm S x))
              from by ext x; ring]
            rw [integral_add (hg_int.const_mul ε_q) (hgqf_int.const_mul K),
              integral_const_mul, integral_const_mul, mul_add]
            congr 1
            · rw [mul_comm C⁻¹ (ε_q * C), mul_assoc, mul_inv_cancel₀ (ne_of_gt hC_pos),
                mul_one]
            · ring
        _ ≤ ε_q + K * (σ ^ 2 * C_HS) := by
            have h_gq := gaussian_quadForm_integral_le (V := V) σ hσ S hS_pos C_HS hC_HS
              (fun ι _ b => h_trace ι b)
            have : K * (C⁻¹ * ∫ x : V, gaussDensity σ x * quadForm S x) ≤
                K * (σ ^ 2 * C_HS) :=
              mul_le_mul_of_nonneg_left h_gq hK
            linarith
        _ = ε_q + K * σ ^ 2 * C_HS := by ring
    rw [show μ'.toMeasure = ν.map eval_e from rfl] at h_gauss_V
    rw [integral_map h_meas_e.aemeasurable] at h_gauss_V
    · convert h_gauss_V using 1; congr 1; ext ω; congr 2; rw [h_norm_sq]
    · exact (continuous_const.sub (by fun_prop :
        Continuous (fun y : V => Real.exp (-(σ ^ 2 * ‖y‖ ^ 2 / 2))))).aestronglyMeasurable
  set gap := δ - ε_q
  have h_gap_pos : 0 < gap := by linarith
  set σ₀ : ℝ := if K * C_HS = 0 then 1 else Real.sqrt (gap / (2 * (K * C_HS)))
  have hσ₀_pos : 0 < σ₀ := by
    simp only [σ₀]; split_ifs with h
    · exact one_pos
    · apply Real.sqrt_pos_of_pos; positivity
  have h_bound_σ : ε_q + K * σ₀ ^ 2 * C_HS < δ := by
    simp only [σ₀]; split_ifs with h
    · have : K * 1 ^ 2 * C_HS = K * C_HS := by ring
      rw [this, h, add_zero]; exact hε_q_lt_δ
    · have hKC_pos : 0 < K * C_HS :=
        lt_of_le_of_ne (mul_nonneg hK hC_HS) (Ne.symm h)
      have hσ_sq : Real.sqrt (gap / (2 * (K * C_HS))) ^ 2 = gap / (2 * (K * C_HS)) :=
        Real.sq_sqrt (by positivity)
      calc ε_q + K * Real.sqrt (gap / (2 * (K * C_HS))) ^ 2 * C_HS
          = ε_q + K * C_HS * (gap / (2 * (K * C_HS))) := by rw [hσ_sq]; ring
        _ = ε_q + gap / 2 := by
            congr 1
            rw [show K * C_HS * (gap / (2 * (K * C_HS))) =
              gap * (K * C_HS) / (2 * (K * C_HS)) from by ring]
            rw [mul_div_mul_right gap 2 (ne_of_gt hKC_pos)]
        _ < δ := by simp only [gap]; linarith
  set bound_σ := ε_q + K * σ₀ ^ 2 * C_HS
  have h_bound_σ_pos : 0 < bound_σ := by positivity
  set denom_target := 1 - bound_σ / δ
  have h_dt_pos : 0 < denom_target := by
    simp only [denom_target]; rw [sub_pos, div_lt_one hδ]; exact h_bound_σ
  have h_dt_le_one : denom_target ≤ 1 := by
    simp only [denom_target]; linarith [div_nonneg h_bound_σ_pos.le hδ.le]
  have hlog_nn : 0 ≤ -Real.log denom_target := by
    rw [neg_nonneg]; exact Real.log_nonpos h_dt_pos.le h_dt_le_one
  set R := Real.sqrt (2 * (-Real.log denom_target) / σ₀ ^ 2 + 1)
  have hR_pos : 0 < R := by
    apply Real.sqrt_pos_of_pos
    have : 0 ≤ 2 * (-Real.log denom_target) / σ₀ ^ 2 := by positivity
    linarith
  refine ⟨R, hR_pos, fun k e he => ?_⟩
  rcases k with _ | k
  · have : {ω : E → ℝ | R ^ 2 < ∑ j : Fin 0, (ω (e j)) ^ 2} = ∅ := by
      ext ω; simp [Finset.sum_empty, not_lt.mpr (sq_nonneg R)]
    rw [this, measure_empty]; exact bot_le
  set T : (E → ℝ) → ℝ := fun ω => ∑ i : Fin (k + 1), ω (e i) ^ 2
  have hA_ne_top : ν {ω | R ^ 2 < T ω} ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top ν Set.univ) (measure_mono (Set.subset_univ _))
  rw [← ENNReal.ofReal_toReal hA_ne_top]
  apply ENNReal.ofReal_le_ofReal
  have h_T_meas : Measurable T :=
    Finset.measurable_sum _ (fun i _ => (measurable_pi_apply (e i)).pow_const 2)
  have h_cheb_σ₀ :
      (1 - Real.exp (-(σ₀ ^ 2 * R ^ 2 / 2))) * (ν {ω | R ^ 2 < T ω}).toReal ≤ bound_σ := by
    have h_int := h_gauss_ν σ₀ hσ₀_pos (k + 1) e he
    set c := 1 - Real.exp (-(σ₀ ^ 2 * R ^ 2 / 2))
    have hc_nn : 0 ≤ c := by
      simp only [c]; linarith [Real.exp_le_one_iff.mpr (by nlinarith : -(σ₀ ^ 2 * R ^ 2 / 2) ≤ 0)]
    have h_nn : ∀ ω : E → ℝ, 0 ≤ 1 - Real.exp (-(σ₀ ^ 2 * (T ω) / 2)) := by
      intro ω
      linarith [Real.exp_le_one_iff.mpr (show -(σ₀ ^ 2 * (T ω) / 2) ≤ 0 by
        nlinarith [sq_nonneg σ₀, Finset.sum_nonneg
          (fun i (_ : i ∈ Finset.univ) => sq_nonneg (ω (e i)))])]
    have h_exp_int : Integrable (fun ω : E → ℝ => Real.exp (-(σ₀ ^ 2 * (T ω) / 2))) ν := by
      apply (integrable_const (1 : ℝ)).mono'
      · exact ((measurable_const.mul h_T_meas |>.div_const 2 |>.neg).exp.aestronglyMeasurable)
      · filter_upwards with ω
        simp only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (by
          nlinarith [sq_nonneg σ₀,
            Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (ω (e i)))])
    have h_f_int : Integrable (fun ω : E → ℝ => 1 - Real.exp (-(σ₀ ^ 2 * (T ω) / 2))) ν :=
      (integrable_const 1).sub h_exp_int
    calc c * (ν {ω | R ^ 2 < T ω}).toReal
        ≤ c * (ν {ω | R ^ 2 ≤ T ω}).toReal := by
          apply mul_le_mul_of_nonneg_left _ hc_nn
          exact ENNReal.toReal_mono (measure_ne_top ν _)
            (measure_mono (fun ω (hω : R ^ 2 < T ω) => le_of_lt hω))
      _ = ∫ _ in {ω | R ^ 2 ≤ T ω}, c ∂ν := by
          rw [setIntegral_const, measureReal_def, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in {ω | R ^ 2 ≤ T ω}, (1 - Real.exp (-(σ₀ ^ 2 * (T ω) / 2))) ∂ν := by
          apply setIntegral_mono_on (integrable_const _) h_f_int.integrableOn
            (measurableSet_le measurable_const h_T_meas)
            fun ω hω => by
              simp only [Set.mem_setOf_eq] at hω
              have : Real.exp (-(σ₀ ^ 2 * (T ω) / 2)) ≤ Real.exp (-(σ₀ ^ 2 * R ^ 2 / 2)) :=
                Real.exp_le_exp_of_le (by nlinarith [sq_nonneg σ₀])
              linarith
      _ ≤ ∫ ω, (1 - Real.exp (-(σ₀ ^ 2 * (T ω) / 2))) ∂ν :=
          setIntegral_le_integral h_f_int (Filter.Eventually.of_forall h_nn)
      _ ≤ bound_σ := h_int
  have hR_sq : R ^ 2 = 2 * (-Real.log denom_target) / σ₀ ^ 2 + 1 := by
    simp only [R, sq]; exact Real.mul_self_sqrt (by positivity)
  have hσR_bound : σ₀ ^ 2 * R ^ 2 / 2 ≥ -Real.log denom_target := by
    rw [hR_sq]; have hσ₀_sq_pos : 0 < σ₀ ^ 2 := by positivity
    have h1 : σ₀ ^ 2 * (2 * (-Real.log denom_target) / σ₀ ^ 2 + 1) / 2 =
        -Real.log denom_target + σ₀ ^ 2 / 2 := by
      field_simp
    linarith [hσ₀_sq_pos]
  have h_exp_bound : Real.exp (-(σ₀ ^ 2 * R ^ 2 / 2)) ≤ denom_target := by
    rw [← Real.le_log_iff_exp_le h_dt_pos]; linarith [hσR_bound]
  have h_dt_lt_one : denom_target < 1 := by
    simp only [denom_target]; linarith [div_pos h_bound_σ_pos hδ]
  have h_denom_pos : 0 < 1 - Real.exp (-(σ₀ ^ 2 * R ^ 2 / 2)) := by
    linarith [h_exp_bound, h_dt_lt_one]
  have h_denom_bound : bound_σ / δ ≤ 1 - Real.exp (-(σ₀ ^ 2 * R ^ 2 / 2)) := by
    have : 1 - denom_target = bound_σ / δ := by simp only [denom_target]; ring
    linarith [h_exp_bound]
  calc (ν {ω | R ^ 2 < T ω}).toReal
      ≤ bound_σ / (1 - Real.exp (-(σ₀ ^ 2 * R ^ 2 / 2))) := by
        rw [le_div_iff₀ h_denom_pos, mul_comm]; exact h_cheb_σ₀
    _ ≤ bound_σ / (bound_σ / δ) := by
        apply div_le_div_of_nonneg_left h_bound_σ_pos.le (div_pos h_bound_σ_pos hδ) h_denom_bound
    _ = δ := by field_simp

private lemma badSetN_bound_with_kernel
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (_Φ : E → ℂ) (ν : Measure (E → ℝ)) [IsProbabilityMeasure ν]
    (d : ℕ → E) (p_m : Seminorm ℝ E)
    {k : ℕ} (e : Fin k → E)
    (α_map : (ℕ →₀ ℚ) → Fin k → ℝ)
    (R : ℝ) (hR : 0 < R) (N : ℕ)
    (h_parseval : ∀ c : ℕ →₀ ℚ, c.support ⊆ Finset.range N →
      p_m (c.sum (fun i a => (a : ℝ) • d i)) ^ 2 = ∑ j, α_map c j ^ 2)
    (ε_ker : ENNReal)
    (h_ker : ν {ω : E → ℝ | ∃ c : ℕ →₀ ℚ, c.support ⊆ Finset.range N ∧
      ω (c.sum (fun i a => (a : ℝ) • d i)) ≠
        ∑ j, α_map c j * ω (e j)} ≤ ε_ker) :
    ν (concentrationBadSetN d p_m R N) ≤
      ν {ω : E → ℝ | R ^ 2 < ∑ j : Fin k, (ω (e j)) ^ 2} + ε_ker := by
  set tail := {ω : E → ℝ | R ^ 2 < ∑ j : Fin k, (ω (e j)) ^ 2}
  set kernel_bad := {ω : E → ℝ | ∃ c : ℕ →₀ ℚ, c.support ⊆ Finset.range N ∧
    ω (c.sum (fun i a => (a : ℝ) • d i)) ≠
      ∑ j, α_map c j * ω (e j)}
  have h_sub : concentrationBadSetN d p_m R N ⊆ tail ∪ kernel_bad := by
    intro ω hω
    by_contra h_not
    simp only [Set.mem_union, not_or] at h_not
    obtain ⟨h_not_tail, h_not_ker⟩ := h_not
    simp only [tail, kernel_bad, Set.mem_setOf_eq, not_lt, not_exists, not_and,
      ne_eq, not_not] at h_not_tail h_not_ker
    obtain ⟨c, hc_supp, hc_bad⟩ := hω
    apply hc_bad
    rw [h_not_ker c hc_supp]
    have h_pars := h_parseval c hc_supp
    have h_cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (α_map c) (fun j => ω (e j))
    have h_sq : (∑ j, α_map c j * ω (e j)) ^ 2 ≤
        (R * p_m (c.sum fun i a => (a : ℝ) • d i)) ^ 2 := by
      calc (∑ j, α_map c j * ω (e j)) ^ 2
          ≤ (∑ j, α_map c j ^ 2) * (∑ j, ω (e j) ^ 2) := h_cs
        _ = p_m (c.sum fun i a => (a : ℝ) • d i) ^ 2 * (∑ j, ω (e j) ^ 2) := by
            rw [h_pars]
        _ ≤ p_m (c.sum fun i a => (a : ℝ) • d i) ^ 2 * R ^ 2 :=
            mul_le_mul_of_nonneg_left h_not_tail (sq_nonneg _)
        _ = (R * p_m (c.sum fun i a => (a : ℝ) • d i)) ^ 2 := by ring
    exact abs_le_of_sq_le_sq h_sq (by positivity)
  calc ν (concentrationBadSetN d p_m R N)
      ≤ ν (tail ∪ kernel_bad) := measure_mono h_sub
    _ ≤ ν tail + ν kernel_bad := measure_union_le _ _
    _ ≤ ν tail + ε_ker := by gcongr

theorem nuclear_cylindrical_concentration
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [SeparableSpace E] [Nonempty E]
    (Φ : E → ℂ) (ν : Measure (E → ℝ)) [IsProbabilityMeasure ν]
    (h_cf_cont : Continuous Φ)
    (h_cf_joint : ∀ (n : ℕ) (s : Fin n → ℝ) (x : Fin n → E),
      ∫ ω : E → ℝ, exp (I * ↑(∑ i, s i * ω (x i))) ∂ν =
        Φ (∑ i, s i • x i))
    (h_normalized : Φ 0 = 1)
    (d : ℕ → E) (p : ℕ → Seminorm ℝ E) (hp_top : WithSeminorms (fun n => p n))
    (hp_hilb : ∀ n, (p n).IsHilbertian)
    (hp_hs : ∀ n, (p (n + 1)).IsHilbertSchmidtEmbedding (p n))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (m C : ℕ),
      ν {ω | ∃ c : ℕ →₀ ℚ,
        ¬ (|ω (c.sum fun i a => (a : ℝ) • d i)| ≤
          (C : ℝ) * (p m) (c.sum fun i a => (a : ℝ) • d i))} < ENNReal.ofReal ε := by
  have h_norm_le : ∀ x : E, ‖Φ x‖ ≤ 1 := cf_norm_le_one Φ ν h_cf_joint
  obtain ⟨m₀, K, hK, h_quad⟩ := combined_quadratic_bound Φ ν h_cf_cont h_normalized
    h_cf_joint p hp_top hp_hs (ε / 8) (by linarith)
  set m := m₀ + 1
  obtain ⟨h_le_m, C_HS, h_HS_bound⟩ := hp_hs m₀
  have hC_HS : 0 ≤ C_HS := by
    have := h_HS_bound 0 Fin.elim0 (fun i => Fin.elim0 i)
    simp at this; exact this
  have h_kernel_quad : ∀ x : E, (p m) x = 0 → ∀ t : ℝ,
      1 - (Φ (t • x)).re ≤ ε / 8 := by
    intro x hx t
    have h_pm₀_zero : (p m₀) x = 0 := by
      have h_mono : (p m₀) x ≤ (p m) x := h_le_m x
      linarith [apply_nonneg (p m₀) x]
    calc 1 - (Φ (t • x)).re
        ≤ ε / 8 + K * (p m₀) (t • x) ^ 2 := h_quad (t • x)
      _ = ε / 8 + K * (‖t‖ * (p m₀) x) ^ 2 := by rw [map_smul_eq_mul]
      _ = ε / 8 := by rw [h_pm₀_zero, mul_zero, sq, mul_zero, mul_zero, add_zero]
  have h_gs : ∀ N : ℕ, ∃ (k : ℕ) (e : Fin k → E)
      (α_map : (ℕ →₀ ℚ) → Fin k → ℝ),
      (p m).IsOrthonormalSeq e ∧
      (∀ c : ℕ →₀ ℚ, c.support ⊆ Finset.range N →
        (p m) (c.sum (fun i a => (a : ℝ) • d i) - ∑ j, α_map c j • e j) = 0) ∧
      (∀ c : ℕ →₀ ℚ, c.support ⊆ Finset.range N →
        (p m) (c.sum (fun i a => (a : ℝ) • d i)) ^ 2 = ∑ j, α_map c j ^ 2) := by
    intro N
    obtain ⟨k, e, he, h_decomp_fin⟩ := gram_schmidt_seminorm (p m) (hp_hilb m) N
      (fun i => d (i : ℕ))
    let β_of_c (c : ℕ →₀ ℚ) : Fin N → ℝ := fun i => (c (i : ℕ) : ℝ)
    let α_map (c : ℕ →₀ ℚ) : Fin k → ℝ := (h_decomp_fin (β_of_c c)).choose
    refine ⟨k, e, α_map, he, fun c hc => ?_, fun c hc => ?_⟩
    all_goals {
      have h_sum_eq : c.sum (fun i a => (a : ℝ) • d i) =
          ∑ i : Fin N, β_of_c c i • d (i : ℕ) := by
        have h_fin_range : ∑ i : Fin N, β_of_c c i • d (i : ℕ) =
            ∑ i ∈ Finset.range N, (c i : ℝ) • d i := by
          rw [Finset.sum_range]
        rw [Finsupp.sum, h_fin_range]
        apply Finset.sum_subset hc
        intro i _ hi
        simp only [Finsupp.mem_support_iff, not_not] at hi
        simp [hi]
      first
      | (rw [h_sum_eq]; exact (h_decomp_fin (β_of_c c)).choose_spec.1)
      | (rw [h_sum_eq]; exact (h_decomp_fin (β_of_c c)).choose_spec.2)
    }
  suffices h_exists_C : ∃ C_real : ℝ, 0 < C_real ∧
      ∀ N, ν (concentrationBadSetN d (p m) C_real N) ≤
        ENNReal.ofReal (ε / 2) by
    obtain ⟨C_real, hC_pos, h_bound⟩ := h_exists_C
    refine ⟨m, Nat.ceil C_real + 1, ?_⟩
    have hC_ge : C_real ≤ ↑(Nat.ceil C_real + 1) := by
      calc C_real ≤ ↑(Nat.ceil C_real) := Nat.le_ceil C_real
        _ ≤ ↑(Nat.ceil C_real + 1) := by exact_mod_cast Nat.le_succ _
    apply lt_of_le_of_lt
    · apply concentrationBadSet_measure_le
      intro N
      calc ν (concentrationBadSetN d (p m) (↑(Nat.ceil C_real + 1)) N)
          ≤ ν (concentrationBadSetN d (p m) C_real N) := by
            apply measure_mono
            intro ω hω
            obtain ⟨c, hc_supp, hc_bad⟩ := hω
            refine ⟨c, hc_supp, fun h_le => hc_bad ?_⟩
            exact le_trans h_le (mul_le_mul_of_nonneg_right hC_ge (apply_nonneg _ _))
        _ ≤ ENNReal.ofReal (ε / 2) := h_bound N
    · exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith) |>.mpr (by linarith)
  obtain ⟨R, hR_pos, h_tail_unif⟩ := tail_bound_uniform Φ ν h_cf_joint h_norm_le
    (p m₀) (hp_hilb m₀) (ε / 8) K (by linarith) hK h_quad C_HS hC_HS (ε / 4) (by linarith)
    (by linarith) (p m) h_HS_bound
  refine ⟨R, hR_pos, fun N => ?_⟩
  obtain ⟨k, e, α_map, he_orth, h_ker_decomp, h_pars⟩ := h_gs N
  have h_ker_bound := kernel_concentration_bound Φ ν h_cf_joint h_normalized
    (p m) (ε / 8) (by linarith) h_kernel_quad d N e α_map h_ker_decomp
  have h_bn := badSetN_bound_with_kernel Φ ν d (p m) e α_map R hR_pos N h_pars
    (ENNReal.ofReal (ε / 8)) h_ker_bound
  have h_tail := h_tail_unif k e he_orth
  calc ν (concentrationBadSetN d (p m) R N)
      ≤ ν {ω | R ^ 2 < ∑ j : Fin k, (ω (e j)) ^ 2} + ENNReal.ofReal (ε / 8) := h_bn
    _ ≤ ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 8) := by gcongr
    _ ≤ ENNReal.ofReal (ε / 4 + ε / 8) := ENNReal.ofReal_add (by linarith) (by linarith) |>.symm.le
    _ ≤ ENNReal.ofReal (ε / 2) := by
        apply ENNReal.ofReal_le_ofReal; linarith

theorem minlos_concentration [SeparableSpace E] [Nonempty E]
    (Φ : E → ℂ) (ν : Measure (E → ℝ)) [IsProbabilityMeasure ν]
    (h_cf_cont : Continuous Φ)
    (h_cf_joint : ∀ (n : ℕ) (s : Fin n → ℝ) (x : Fin n → E),
      ∫ ω : E → ℝ, exp (I * ↑(∑ i, s i * ω (x i))) ∂ν =
        Φ (∑ i, s i • x i))
    (h_normalized : Φ 0 = 1)
    (d : ℕ → E) (p : ℕ → Seminorm ℝ E) (hp_top : WithSeminorms (fun n => p n))
    (hp_hilb : ∀ n, (p n).IsHilbertian)
    (hp_hs : ∀ n, (p (n + 1)).IsHilbertSchmidtEmbedding (p n))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (m C : ℕ),
      ν {ω | ∃ c : ℕ →₀ ℚ,
        ¬ (|ω (c.sum fun i a => (a : ℝ) • d i)| ≤
          (C : ℝ) * (p m) (c.sum fun i a => (a : ℝ) • d i))} < ENNReal.ofReal ε :=
  nuclear_cylindrical_concentration (E := E) Φ ν h_cf_cont h_cf_joint h_normalized d p hp_top
    hp_hilb hp_hs ε hε

end

assert_no_sorry nuclear_cylindrical_concentration
assert_no_sorry minlos_concentration
assert_pure_kernel nuclear_cylindrical_concentration
assert_pure_kernel minlos_concentration

end PhysProof
