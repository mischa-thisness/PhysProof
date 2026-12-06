import PhysProof.Analysis.UnboundedOperator.DiagonalPVMOnHilbertBasis
import PhysProof.Analysis.UnboundedOperator.PVMIntegration
import Mathlib.Util.AssertNoSorry

/-! Diagonal functional calculus (DiagonalFunctionalCalculus) — Proves the functional-calculus tie for the diagonal PVM — integrating f against diagPVM b lam IS the diagonal operator. -/

open scoped ENNReal
open Filter Function

namespace PhysProof

namespace UnboundedOperator

open ProjectionValuedMeasure

noncomputable def stepScalar (f : ℝ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  let N := 2^n
  ∑ k ∈ Finset.range (2 * n * N),
    let ik := (-(n : ℤ) * N + k : ℤ)
    let val := (ik : ℝ) / N
    f val * Set.indicator (Set.Ico val (val + 1/N)) (fun _ => (1 : ℂ)) t

lemma stepScalar_def' (f : ℝ → ℂ) (n : ℕ) (t : ℝ) :
    stepScalar f n t
      = ∑ k ∈ Finset.range (2 * n * 2^n),
          f (((-(n : ℤ) * 2^n + k : ℤ) : ℝ) / (2:ℝ)^n)
            * Set.indicator
                (Set.Ico (((-(n : ℤ) * 2^n + k : ℤ) : ℝ) / (2:ℝ)^n)
                  ((((-(n : ℤ) * 2^n + k : ℤ) : ℝ) / (2:ℝ)^n) + 1/(2:ℝ)^n))
                (fun _ => (1 : ℂ)) t := by
  simp only [stepScalar]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  norm_cast

lemma mem_dyadic_Ico_iff_floor (n : ℕ) (j : ℤ) (t : ℝ) :
    t ∈ Set.Ico ((j : ℝ) / (2:ℝ)^n) ((j : ℝ) / (2:ℝ)^n + 1/(2:ℝ)^n)
      ↔ ⌊t * (2:ℝ)^n⌋ = j := by
  have h2n : (0:ℝ) < (2:ℝ)^n := pow_pos two_pos n
  rw [Set.mem_Ico, ← add_div, div_le_iff₀ h2n, lt_div_iff₀ h2n,
    Int.floor_eq_iff]

lemma stepScalar_eq (f : ℝ → ℂ) (n : ℕ) (t : ℝ) :
    stepScalar f n t
      = if t ∈ Set.Ico (-(n:ℝ)) (n:ℝ)
        then f ((⌊t * (2:ℝ)^n⌋ : ℝ) / (2:ℝ)^n) else 0 := by
  classical
  have h2n : (0:ℝ) < (2:ℝ)^n := pow_pos two_pos n
  rw [stepScalar_def']
  by_cases hmem : t ∈ Set.Ico (-(n:ℝ)) (n:ℝ)
  · rw [if_pos hmem]
    obtain ⟨hlo, hhi⟩ := hmem
    set j : ℤ := ⌊t * (2:ℝ)^n⌋ with hj
    have hj_lo : -(n:ℤ) * 2^n ≤ j := by
      rw [hj]
      apply Int.le_floor.mpr
      push_cast
      nlinarith
    have hj_hi : j < (n:ℤ) * 2^n := by
      rw [hj]
      apply Int.floor_lt.mpr
      push_cast
      nlinarith
    set k₀ : ℕ := (j + (n:ℤ) * 2^n).toNat with hk₀
    have hk₀_int : (k₀ : ℤ) = j + (n:ℤ) * 2^n :=
      Int.toNat_of_nonneg (by linarith)
    have hk₀_mem : k₀ ∈ Finset.range (2 * n * 2^n) := by
      rw [Finset.mem_range]
      have h1 : (k₀ : ℤ) < ((2 * n * 2^n : ℕ) : ℤ) := by
        rw [hk₀_int]; push_cast; linarith
      exact_mod_cast h1
    have hik₀ : (-(n : ℤ) * 2^n + k₀ : ℤ) = j := by
      rw [hk₀_int]; ring
    rw [Finset.sum_eq_single_of_mem k₀ hk₀_mem ?_]
    ·
      rw [hik₀, Set.indicator_of_mem ((mem_dyadic_Ico_iff_floor n j t).mpr hj.symm),
        mul_one]
    ·
      intro k hk hkne
      have hnot : t ∉ Set.Ico (((-(n : ℤ) * 2^n + k : ℤ) : ℝ) / (2:ℝ)^n)
          ((((-(n : ℤ) * 2^n + k : ℤ) : ℝ) / (2:ℝ)^n) + 1/(2:ℝ)^n) := by
        intro hmem'
        apply hkne
        have hfl : ⌊t * (2:ℝ)^n⌋ = -(n : ℤ) * 2^n + k :=
          (mem_dyadic_Ico_iff_floor n _ t).mp hmem'
        have hkk₀ : (k : ℤ) = (k₀ : ℤ) := by
          rw [hk₀_int]
          have : j = -(n : ℤ) * 2^n + k := by rw [hj, hfl]
          linarith
        exact_mod_cast hkk₀
      rw [Set.indicator_of_notMem hnot, mul_zero]
  · rw [if_neg hmem]
    apply Finset.sum_eq_zero
    intro k hk
    have hklt : k < 2 * n * 2^n := Finset.mem_range.mp hk
    have hnot : t ∉ Set.Ico (((-(n : ℤ) * 2^n + k : ℤ) : ℝ) / (2:ℝ)^n)
        ((((-(n : ℤ) * 2^n + k : ℤ) : ℝ) / (2:ℝ)^n) + 1/(2:ℝ)^n) := by
      intro hmem'
      apply hmem
      obtain ⟨h1, h2⟩ := hmem'
      constructor
      ·
        have hlow : -(n:ℝ) ≤ ((-(n : ℤ) * 2^n + k : ℤ) : ℝ) / (2:ℝ)^n := by
          rw [le_div_iff₀ h2n]
          push_cast
          have : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
          nlinarith
        exact le_trans hlow h1
      ·
        have hup : ((-(n : ℤ) * 2^n + k : ℤ) : ℝ) / (2:ℝ)^n + 1/(2:ℝ)^n ≤ (n:ℝ) := by
          rw [← add_div, div_le_iff₀ h2n]
          have hk1 : (k:ℝ) + 1 ≤ 2 * (n:ℝ) * (2:ℝ)^n := by
            have h1' : ((k + 1 : ℕ) : ℝ) ≤ ((2 * n * 2^n : ℕ) : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt hklt
            push_cast at h1'
            linarith
          push_cast
          nlinarith
        exact lt_of_lt_of_le h2 hup
    rw [Set.indicator_of_notMem hnot, mul_zero]

lemma norm_stepScalar_le (f : ℝ → ℂ) {C : ℝ} (hf : ∀ t, ‖f t‖ ≤ C)
    (n : ℕ) (t : ℝ) : ‖stepScalar f n t‖ ≤ C := by
  have hC : 0 ≤ C := le_trans (norm_nonneg _) (hf 0)
  rw [stepScalar_eq]
  split_ifs
  · exact hf _
  · simpa using hC

lemma tendsto_floor_div_pow (t : ℝ) :
    Tendsto (fun n : ℕ => ((⌊t * (2:ℝ)^n⌋ : ℤ) : ℝ) / (2:ℝ)^n)
      atTop (nhds t) := by
  have h2 : ∀ n : ℕ, (0:ℝ) < (2:ℝ)^n := fun n => pow_pos two_pos n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun n : ℕ => t - (1/2:ℝ)^n) (h := fun _ : ℕ => t) ?_ ?_ ?_ ?_
  · have hhalf : Tendsto (fun n : ℕ => ((1:ℝ)/2)^n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using tendsto_const_nhds.sub hhalf
  · exact tendsto_const_nhds
  · intro n
    have hfl : t * (2:ℝ)^n - 1 < (⌊t * (2:ℝ)^n⌋ : ℝ) := Int.sub_one_lt_floor _
    have hpow : ((1:ℝ)/2)^n * (2:ℝ)^n = 1 := by
      rw [← mul_pow]; norm_num
    rw [le_div_iff₀ (h2 n)]
    have hexp : (t - (1/2:ℝ)^n) * (2:ℝ)^n = t * (2:ℝ)^n - 1 := by
      rw [sub_mul, hpow]
    rw [hexp]
    exact le_of_lt hfl
  · intro n
    rw [div_le_iff₀ (h2 n)]
    exact Int.floor_le _

lemma tendsto_stepScalar (f : ℝ → ℂ) {t : ℝ} (hct : ContinuousAt f t) :
    Tendsto (fun n => stepScalar f n t) atTop (nhds (f t)) := by
  have hcomp : Tendsto (fun n : ℕ => f (((⌊t * (2:ℝ)^n⌋ : ℤ) : ℝ) / (2:ℝ)^n))
      atTop (nhds (f t)) := hct.tendsto.comp (tendsto_floor_div_pow t)
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop ⌈|t|⌉₊] with n hn
  have habs : |t| < (n:ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hn)
  have hmem : t ∈ Set.Ico (-(n:ℝ)) (n:ℝ) := by
    rw [Set.mem_Ico]
    constructor
    · linarith [neg_abs_le t]
    · linarith [le_abs_self t]
  rw [stepScalar_eq, if_pos hmem]

lemma tendsto_stepScalar_intCast (f : ℝ → ℂ) (j : ℤ) :
    Tendsto (fun n => stepScalar f n ((j : ℝ))) atTop (nhds (f (j : ℝ))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop ⌈|(j : ℝ)|⌉₊] with n hn
  have habs : |(j : ℝ)| < (n : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hn)
  have hmem : (j : ℝ) ∈ Set.Ico (-(n : ℝ)) (n : ℝ) := by
    rw [Set.mem_Ico]
    exact ⟨by linarith [neg_abs_le (j : ℝ)], by linarith [le_abs_self (j : ℝ)]⟩
  have h2n : (0 : ℝ) < (2 : ℝ)^n := pow_pos two_pos n
  have hfloor : ⌊(j : ℝ) * (2 : ℝ)^n⌋ = j * 2^n := by
    rw [show ((j : ℝ) * (2 : ℝ)^n) = ((j * 2^n : ℤ) : ℝ) by push_cast; ring]
    exact Int.floor_intCast _
  rw [stepScalar_eq, if_pos hmem, hfloor]
  congr 1
  push_cast
  field_simp

variable {ι : Type*} [Nonempty ι] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

lemma tendsto_mulLp_norm_zero_of_pointwise (f₀ : lp (fun _ : ι => ℂ) 2)
    (χ : ℕ → ι → ℂ) (B : ℝ) (hbdd : ∀ n i, ‖χ n i‖ ≤ B)
    (hvanish : ∀ i, Tendsto (fun n => χ n i) atTop (nhds 0)) :
    Tendsto (fun n => ‖mulLp (E := fun _ : ι => ℂ) (χ n) B (hbdd n) f₀‖)
      atTop (nhds 0) := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hB : 0 ≤ B := le_trans (norm_nonneg _) (hbdd 0 (Classical.arbitrary ι))
  have hBp : 0 ≤ B ^ (2 : ℝ≥0∞).toReal := Real.rpow_nonneg hB _
  set g : ι → ℝ := fun i => ‖(f₀ : ∀ _ : ι, ℂ) i‖ ^ (2 : ℝ≥0∞).toReal with hg_def
  have hg_nonneg : ∀ i, 0 ≤ g i := fun i => by
    simp only [hg_def]; positivity
  have hsummable : Summable g := (lp.hasSum_norm h2 f₀).summable
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : (0 : ℝ) < ε ^ (2 : ℝ≥0∞).toReal := Real.rpow_pos_of_pos hε _
  set δ : ℝ := ε ^ (2 : ℝ≥0∞).toReal / (2 * (B ^ (2 : ℝ≥0∞).toReal + 1)) with hδ_def
  have hδpos : 0 < δ := by
    apply div_pos hε2
    linarith
  have htail := tendsto_tsum_compl_atTop_zero (G := ℝ) g
  obtain ⟨F, hF⟩ := (htail.eventually (gt_mem_nhds hδpos)).exists
  have hhead : Tendsto
      (fun n => ∑ i ∈ F, ‖χ n i * (f₀ : ∀ _ : ι, ℂ) i‖ ^ (2 : ℝ≥0∞).toReal)
      atTop (nhds 0) := by
    have hterm : ∀ i ∈ F, Tendsto
        (fun n => ‖χ n i * (f₀ : ∀ _ : ι, ℂ) i‖ ^ (2 : ℝ≥0∞).toReal)
        atTop (nhds 0) := by
      intro i _
      have h1 : Tendsto (fun n => χ n i * (f₀ : ∀ _ : ι, ℂ) i) atTop (nhds 0) := by
        simpa using (hvanish i).mul_const ((f₀ : ∀ _ : ι, ℂ) i)
      have h1' : Tendsto (fun n => ‖χ n i * (f₀ : ∀ _ : ι, ℂ) i‖) atTop (nhds 0) := by
        simpa using h1.norm
      have h3 := ((Real.continuousAt_rpow_const 0 ((2 : ℝ≥0∞).toReal)
        (Or.inr h2.le)).tendsto.comp h1')
      simp only [Function.comp_def] at h3
      rwa [Real.zero_rpow (ne_of_gt h2)] at h3
    have := tendsto_finsetSum F hterm
    simpa using this
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hhead.eventually (gt_mem_nhds (half_pos hε2)))
  refine ⟨N, fun n hn => ?_⟩
  set hcur : ι → ℝ :=
    fun i => ‖χ n i * (f₀ : ∀ _ : ι, ℂ) i‖ ^ (2 : ℝ≥0∞).toReal with hcur_def
  have hcur_nonneg : ∀ i, 0 ≤ hcur i := fun i => by
    simp only [hcur_def]; positivity
  have hcur_le : ∀ i, hcur i ≤ B ^ (2 : ℝ≥0∞).toReal * g i := by
    intro i
    simp only [hcur_def, hg_def]
    rw [← Real.mul_rpow hB (norm_nonneg _)]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ h2.le
    calc ‖χ n i * (f₀ : ∀ _ : ι, ℂ) i‖
        = ‖χ n i‖ * ‖(f₀ : ∀ _ : ι, ℂ) i‖ := norm_mul _ _
      _ ≤ B * ‖(f₀ : ∀ _ : ι, ℂ) i‖ :=
          mul_le_mul_of_nonneg_right (hbdd n i) (norm_nonneg _)
  have hcur_summable : Summable hcur :=
    Summable.of_nonneg_of_le hcur_nonneg hcur_le (hsummable.mul_left _)
  have hsplit := hcur_summable.sum_add_tsum_compl (s := F)
  have htail_le : (∑' i : ↑((F : Set ι))ᶜ, hcur i)
      ≤ B ^ (2 : ℝ≥0∞).toReal * ∑' i : ↑((F : Set ι))ᶜ, g i := by
    rw [← tsum_mul_left]
    exact (hcur_summable.subtype _).tsum_le_tsum (fun i => hcur_le i)
      ((hsummable.mul_left _).subtype _)
  have hF' : (∑' i : ↑((F : Set ι))ᶜ, g i) < δ := hF
  have hval : B ^ (2 : ℝ≥0∞).toReal * δ ≤ ε ^ (2 : ℝ≥0∞).toReal / 2 := by
    rw [hδ_def, ← mul_div_assoc,
      div_le_div_iff₀ (by linarith) (by norm_num : (0:ℝ) < 2)]
    nlinarith
  have hhead_n : (∑ i ∈ F, hcur i) < ε ^ (2 : ℝ≥0∞).toReal / 2 := by
    simp only [hcur_def]
    exact hN n hn
  have hsum_bound : ∑' i, hcur i < ε ^ (2 : ℝ≥0∞).toReal := by
    rw [← hsplit]
    have htail_n : (∑' i : ↑((F : Set ι))ᶜ, hcur i) ≤ ε ^ (2 : ℝ≥0∞).toReal / 2 :=
      le_trans htail_le
        (le_trans (mul_le_mul_of_nonneg_left hF'.le hBp) hval)
    linarith
  have hnorm_sq : ‖mulLp (E := fun _ : ι => ℂ) (χ n) B (hbdd n) f₀‖
      ^ (2 : ℝ≥0∞).toReal = ∑' i, hcur i := by
    rw [lp.norm_rpow_eq_tsum h2]
    refine tsum_congr (fun i => ?_)
    simp only [hcur_def, mulLp_apply, smul_eq_mul]
  have hlt : ‖mulLp (E := fun _ : ι => ℂ) (χ n) B (hbdd n) f₀‖ < ε := by
    by_contra hge
    rw [not_lt] at hge
    have := Real.rpow_le_rpow hε.le hge h2.le
    rw [hnorm_sq] at this
    exact absurd (lt_of_le_of_lt this hsum_bound) (lt_irrefl _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact hlt

omit [Nonempty ι] in
lemma repr_finsetSum_apply (b : HilbertBasis ι ℂ H) {α : Type*} (s : Finset α)
    (v : α → H) (i : ι) :
    (b.repr (∑ k ∈ s, v k) : ∀ _ : ι, ℂ) i
      = ∑ k ∈ s, (b.repr (v k) : ∀ _ : ι, ℂ) i := by
  classical
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, map_zero]; rfl
  | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, map_add]
      simp only [lp.coeFn_add, Pi.add_apply, ih]

variable [CompleteSpace H]

lemma stepApprox_diagPVM_repr (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (f : ℝ → ℂ) (n : ℕ) (x : H) (i : ι) :
    (b.repr ((stepApprox (diagPVM b lam) f n) x) : ∀ _ : ι, ℂ) i
      = stepScalar f n (lam i) * (b.repr x : ∀ _ : ι, ℂ) i := by
  simp only [stepApprox, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, diagPVM_proj]
  rw [repr_finsetSum_apply]
  simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, diagProj_repr_apply,
    smul_eq_mul]
  simp only [stepScalar, indSymbol]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun k _ => by ring)

lemma stepApprox_diagPVM_tendsto_diagOnBasis_of_pointwise (b : HilbertBasis ι ℂ H)
    (lam : ι → ℝ) (f : ℝ → ℂ) (C : ℝ) (hf : ∀ t, ‖f t‖ ≤ C)
    (hpt : ∀ i, Tendsto (fun n => stepScalar f n (lam i)) atTop (nhds (f (lam i))))
    (x : H) :
    Tendsto (fun n => (stepApprox (diagPVM b lam) f n) x) atTop
      (nhds (diagOnBasis b (fun i => f (lam i)) C (fun i => hf (lam i)) x)) := by
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  have hχbdd : ∀ n i, ‖stepScalar f n (lam i) - f (lam i)‖ ≤ C + C := fun n i =>
    (norm_sub_le _ _).trans
      (add_le_add (norm_stepScalar_le f hf n (lam i)) (hf (lam i)))
  have hkey : ∀ n, b.repr ((stepApprox (diagPVM b lam) f n) x
        - diagOnBasis b (fun i => f (lam i)) C (fun i => hf (lam i)) x)
      = mulLp (E := fun _ : ι => ℂ)
          (fun i => stepScalar f n (lam i) - f (lam i)) (C + C) (hχbdd n)
          (b.repr x) := by
    intro n
    apply lp.ext
    funext i
    rw [map_sub]
    simp only [lp.coeFn_sub, Pi.sub_apply, mulLp_apply, smul_eq_mul,
      diagOnBasis_repr_apply]
    rw [stepApprox_diagPVM_repr]
    ring
  have hnorm : ∀ n, ‖(stepApprox (diagPVM b lam) f n) x
        - diagOnBasis b (fun i => f (lam i)) C (fun i => hf (lam i)) x‖
      = ‖mulLp (E := fun _ : ι => ℂ)
          (fun i => stepScalar f n (lam i) - f (lam i)) (C + C) (hχbdd n)
          (b.repr x)‖ := fun n => by
    rw [← LinearIsometryEquiv.norm_map b.repr, hkey n]
  simp only [hnorm]
  exact tendsto_mulLp_norm_zero_of_pointwise (b.repr x) _ (C + C) hχbdd
    (fun i => by simpa using (hpt i).sub_const (f (lam i)))

lemma stepApprox_diagPVM_tendsto_diagOnBasis (b : HilbertBasis ι ℂ H)
    (lam : ι → ℝ) (f : ℝ → ℂ) (C : ℝ) (hf : ∀ t, ‖f t‖ ≤ C)
    (hct : ∀ i, ContinuousAt f (lam i)) (x : H) :
    Tendsto (fun n => (stepApprox (diagPVM b lam) f n) x) atTop
      (nhds (diagOnBasis b (fun i => f (lam i)) C (fun i => hf (lam i)) x)) :=
  stepApprox_diagPVM_tendsto_diagOnBasis_of_pointwise b lam f C hf
    (fun i => tendsto_stepScalar f (hct i)) x

theorem integralBoundedContinuous_diagPVM (b : HilbertBasis ι ℂ H)
    (lam : ι → ℝ) (f : ℝ → ℂ) (C : ℝ) (hf : ∀ t, ‖f t‖ ≤ C)
    (hfc : Continuous f) :
    integralBoundedContinuous (diagPVM b lam) f ⟨C, hf⟩ hfc
      = diagOnBasis b (fun i => f (lam i)) C (fun i => hf (lam i)) := by
  ext x
  exact tendsto_nhds_unique
    (integralBoundedContinuous_tendsto_stepApprox (diagPVM b lam) f ⟨C, hf⟩ hfc x)
    (stepApprox_diagPVM_tendsto_diagOnBasis b lam f C hf
      (fun i => hfc.continuousAt) x)

private lemma projExt {P Q : OrthogonalProjection H} (h : P.toClm = Q.toClm) :
    P = Q := by
  cases P; cases Q
  simpa using h

theorem diagProj_gap_window_zero (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    {Δ : ℝ} (hgap : ∀ i, lam i ∉ Set.Ioo 0 Δ)
    {S : Set ℝ} (hS : S ⊆ Set.Ioo 0 Δ) :
    (diagPVM b lam).proj S = OrthogonalProjection.zero := by
  refine projExt ?_
  ext x
  refine eq_of_repr_eq b (fun i => ?_)
  rw [diagPVM_proj, diagProj_repr_apply,
    indSymbol_apply_notMem (fun hmem => hgap i (hS hmem)), zero_mul]
  have hz : (OrthogonalProjection.zero (H := H)).toClm x = 0 := rfl
  rw [hz, map_zero]
  rfl

theorem diagProj_mass_present (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    {Δ : ℝ} (hocc : ∃ i, lam i ∈ Set.Ici Δ) :
    (diagPVM b lam).proj (Set.Ici Δ) ≠ OrthogonalProjection.zero := by
  classical
  obtain ⟨i₀, hi₀⟩ := hocc
  intro hzero
  have hfix : ((diagPVM b lam).proj (Set.Ici Δ)).toClm (b i₀) = b i₀ := by
    refine eq_of_repr_eq b (fun i => ?_)
    rw [diagPVM_proj, diagProj_repr_apply]
    by_cases hii : i = i₀
    · subst hii
      rw [indSymbol_apply_mem hi₀, one_mul]
    · have hcoord : (b.repr (b i₀) : ∀ _ : ι, ℂ) i = 0 := by
        rw [HilbertBasis.repr_self]
        exact lp.single_apply_ne 2 i₀ 1 hii
      rw [hcoord, mul_zero]
  have hzero' : ((diagPVM b lam).proj (Set.Ici Δ)).toClm (b i₀) = 0 := by
    rw [hzero]; rfl
  have hb0 : (b i₀ : H) = 0 := by rw [← hfix]; exact hzero'
  have hnorm := b.orthonormal.1 i₀
  rw [hb0, norm_zero] at hnorm
  exact one_ne_zero hnorm.symm

example (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) :
    integralBoundedContinuous (diagPVM b lam) (fun _ => (1 : ℂ))
        ⟨1, fun _ => by norm_num⟩ continuous_const
      = diagOnBasis b (fun _ => (1 : ℂ)) 1 (fun _ => by norm_num) :=
  integralBoundedContinuous_diagPVM b lam (fun _ => (1 : ℂ)) 1
    (fun _ => by norm_num) continuous_const

end UnboundedOperator

end PhysProof

namespace PhysProof
assert_no_sorry UnboundedOperator.stepScalar
assert_no_sorry UnboundedOperator.stepScalar_eq
assert_no_sorry UnboundedOperator.norm_stepScalar_le
assert_no_sorry UnboundedOperator.tendsto_floor_div_pow
assert_no_sorry UnboundedOperator.tendsto_stepScalar
assert_no_sorry UnboundedOperator.tendsto_mulLp_norm_zero_of_pointwise
assert_no_sorry UnboundedOperator.repr_finsetSum_apply
assert_no_sorry UnboundedOperator.stepApprox_diagPVM_repr
assert_no_sorry UnboundedOperator.stepApprox_diagPVM_tendsto_diagOnBasis
assert_no_sorry UnboundedOperator.integralBoundedContinuous_diagPVM
assert_no_sorry UnboundedOperator.diagProj_gap_window_zero
assert_no_sorry UnboundedOperator.diagProj_mass_present
end PhysProof
