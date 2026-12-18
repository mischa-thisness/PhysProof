import PhysProof.Analysis.UnboundedOperator.SpectralMeasure
import PhysProof.Util.AssertPureKernel
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Util.AssertNoSorry

/-! Dyadic Averaged Sampling — Kernel-checked kill theorems for the candidate replacements of the refuted left-endpoint step approximation (road-001 U3a). -/

open Filter MeasureTheory Set

noncomputable section
namespace PhysProof
namespace ProjectionValuedMeasure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open Classical in
def pointPVM (θ : ℝ) : ProjectionValuedMeasure ℂ where
  proj S := if θ ∈ S then OrthogonalProjection.id else OrthogonalProjection.zero
  proj_empty := if_neg (Set.notMem_empty θ)
  proj_univ := if_pos (Set.mem_univ θ)
  proj_inter S T := by
    by_cases hS : θ ∈ S <;> by_cases hT : θ ∈ T <;>
      simp [Set.mem_inter_iff, hS, hT, OrthogonalProjection.id,
        OrthogonalProjection.zero, ContinuousLinearMap.comp_zero]
  proj_iUnion_disjoint f hdisj x := by
    by_cases hU : θ ∈ ⋃ i, f i
    · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hU
      rw [if_pos hU]
      have hterm : ∀ i : ℕ,
          ((if θ ∈ f i then OrthogonalProjection.id
            else OrthogonalProjection.zero (H := ℂ)).toClm x)
            = if i = i₀ then x else 0 := by
        intro i
        by_cases hii : i = i₀
        · subst hii
          rw [if_pos hi₀, if_pos rfl]
          rfl
        · have hnot : θ ∉ f i := by
            intro hmem
            exact Set.disjoint_left.mp (hdisj hii) hmem hi₀
          rw [if_neg hnot, if_neg hii]
          rfl
      apply tendsto_atTop_of_eventually_const (i₀ := i₀ + 1)
      intro n hn
      calc (Finset.range n).sum (fun i =>
              (if θ ∈ f i then OrthogonalProjection.id
               else OrthogonalProjection.zero (H := ℂ)).toClm x)
          = (Finset.range n).sum (fun i => if i = i₀ then x else 0) :=
            Finset.sum_congr rfl (fun i _ => hterm i)
        _ = x := by
            rw [Finset.sum_ite_eq' (Finset.range n) i₀ (fun _ => x)]
            rw [if_pos (Finset.mem_range.mpr (by omega))]
    · rw [if_neg hU]
      have hall : ∀ i : ℕ, θ ∉ f i := fun i hmem =>
        hU (Set.mem_iUnion.mpr ⟨i, hmem⟩)
      have : ∀ n, (Finset.range n).sum (fun i =>
          (if θ ∈ f i then OrthogonalProjection.id
           else OrthogonalProjection.zero (H := ℂ)).toClm x) = 0 := by
        intro n
        apply Finset.sum_eq_zero
        intro i _
        rw [if_neg (hall i)]
        rfl
      simp only [this]
      have hz : (OrthogonalProjection.zero (H := ℂ)).toClm x = 0 := rfl
      rw [hz]
      exact tendsto_const_nhds

lemma pointPVM_proj_mem {θ : ℝ} {S : Set ℝ} (h : θ ∈ S) (x : ℂ) :
    ((pointPVM θ).proj S).toClm x = x := by
  unfold pointPVM
  simp only [if_pos h]
  rfl

lemma pointPVM_proj_not_mem {θ : ℝ} {S : Set ℝ} (h : θ ∉ S) (x : ℂ) :
    ((pointPVM θ).proj S).toClm x = 0 := by
  unfold pointPVM
  simp only [if_neg h]
  rfl

example : ((pointPVM 0).proj (Ico 0 1)).toClm 1 = 1 :=
  pointPVM_proj_mem (show (0 : ℝ) ∈ Ico 0 1 from ⟨le_rfl, zero_lt_one⟩) 1

example : ((pointPVM 0).proj (Ico 1 2)).toClm 1 = 0 :=
  pointPVM_proj_not_mem
    (show (0 : ℝ) ∉ Ico 1 2 from fun h => absurd h.1 (by norm_num)) 1

theorem pointPVM_zero_proj_singleton :
    ((pointPVM 0).proj ({0} : Set ℝ)).toClm 1 = 1 :=
  pointPVM_proj_mem (Set.mem_singleton 0) 1

theorem pointPVM_zero_cell_sum (c : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n) :
    (Finset.range (2 * n * 2 ^ n)).sum (fun k =>
      c k • ((pointPVM 0).proj (Ico
        (((-(n : ℤ) * (2 : ℤ) ^ n + (k : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ n)
        (((-(n : ℤ) * (2 : ℤ) ^ n + (k : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ n
          + 1 / (2 : ℝ) ^ n))).toClm 1)
    = c (n * 2 ^ n) := by
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hk₀_range : n * 2 ^ n ∈ Finset.range (2 * n * 2 ^ n) := by
    rw [Finset.mem_range]
    have hpos : 0 < n * 2 ^ n := Nat.mul_pos (by omega) (by positivity)
    have : 2 * n * 2 ^ n = n * 2 ^ n + n * 2 ^ n := by ring
    omega
  have hgp : (((-(n : ℤ) * (2 : ℤ) ^ n + ((n * 2 ^ n : ℕ) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ n) = 0 := by
    have hik : (-(n : ℤ) * (2 : ℤ) ^ n + ((n * 2 ^ n : ℕ) : ℤ) : ℤ) = 0 := by
      push_cast; ring
    rw [hik]; simp
  have hoff : ∀ j : ℕ, j ≠ n * 2 ^ n →
      (0 : ℝ) ∉ Ico
        (((-(n : ℤ) * (2 : ℤ) ^ n + (j : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ n)
        (((-(n : ℤ) * (2 : ℤ) ^ n + (j : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n) := by
    intro j hjne hmem
    set ij : ℤ := (-(n : ℤ) * (2 : ℤ) ^ n + (j : ℤ) : ℤ) with hij
    have hup : (ij : ℝ) ≤ 0 := by
      have h1 := hmem.1
      rw [div_le_iff₀ h2n] at h1
      linarith
    have hdown : (-1 : ℝ) < (ij : ℝ) := by
      have h2 := hmem.2
      have hsum : (ij : ℝ) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n = ((ij : ℝ) + 1) / (2 : ℝ) ^ n := by
        field_simp
      rw [hsum, lt_div_iff₀ h2n] at h2
      linarith
    have hij0 : ij = 0 := by
      have h1 : ij ≤ 0 := by exact_mod_cast hup
      have h2 : -1 < ij := by exact_mod_cast hdown
      omega
    apply hjne
    have hjz : (j : ℤ) = ((n * 2 ^ n : ℕ) : ℤ) := by
      have hthis : (-(n : ℤ) * (2 : ℤ) ^ n + (j : ℤ)) = 0 := by rw [← hij]; exact hij0
      push_cast
      linarith
    exact_mod_cast hjz
  rw [Finset.sum_eq_single (n * 2 ^ n)]
  · rw [hgp, pointPVM_proj_mem (show (0 : ℝ) ∈ Ico 0 (0 + 1 / (2 : ℝ) ^ n) from
      ⟨le_rfl, by positivity⟩) 1, smul_eq_mul, mul_one]
  · intro j _ hjne
    rw [pointPVM_proj_not_mem (hoff j hjne) 1, smul_zero]
  · intro habs; exact absurd hk₀_range habs

def offsetApprox (E : ProjectionValuedMeasure H) (f : ℝ → ℂ) (α : ℝ) (n : ℕ) : H →L[ℂ] H :=
  let N := 2 ^ n
  Finset.sum (Finset.range (2 * n * N)) (fun k =>
    let ik := (-(n : ℤ) * N + k : ℤ)
    let val := (ik : ℝ) / N
    (f (val + α / N)) • (E.proj (Ico val (val + 1 / N))).toClm)

theorem offsetApprox_zero (E : ProjectionValuedMeasure H) (f : ℝ → ℂ) (n : ℕ) :
    offsetApprox E f 0 n = stepApprox E f n := by
  simp [offsetApprox, stepApprox]

theorem offsetApprox_pointPVM_zero (f : ℝ → ℂ) (α : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (offsetApprox (pointPVM 0) f α n) 1 = f (α / (2 : ℝ) ^ n) := by
  have hZ : (((2 : ℕ) ^ n : ℕ) : ℤ) = (2 : ℤ) ^ n := by push_cast; ring
  have hN : (((2 : ℕ) ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
  simp only [offsetApprox, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, hZ, hN]
  rw [pointPVM_zero_cell_sum (fun k => f ((((-(n : ℤ) * (2 : ℤ) ^ n + (k : ℤ) : ℤ) : ℝ)
    / (2 : ℝ) ^ n) + α / (2 : ℝ) ^ n)) n hn]
  congr 1
  push_cast
  ring

example (f : ℝ → ℂ) : (offsetApprox (pointPVM 0) f (1 / 2) 1) 1 = f (1 / 4) := by
  rw [offsetApprox_pointPVM_zero _ _ _ le_rfl]
  congr 1
  norm_num

def offsetSymbol (α : ℝ) : ℝ → ℂ :=
  (Set.range (fun i : ℕ => α / (2 : ℝ) ^ (2 * i))).indicator (fun _ => (1 : ℂ))

theorem offsetSymbol_even (α : ℝ) (i : ℕ) :
    offsetSymbol α (α / (2 : ℝ) ^ (2 * i)) = 1 :=
  Set.indicator_of_mem (Set.mem_range_self i) _

theorem offsetSymbol_odd {α : ℝ} (hα : 0 < α) (i : ℕ) :
    offsetSymbol α (α / (2 : ℝ) ^ (2 * i + 1)) = 0 := by
  apply Set.indicator_of_notMem
  rintro ⟨j, hj⟩
  have hj' : (2 : ℝ) ^ (2 * i + 1) = (2 : ℝ) ^ (2 * j) := by
    rw [div_eq_div_iff (by positivity) (by positivity)] at hj
    exact mul_left_cancel₀ hα.ne' hj
  have := pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hj'
  omega

example : offsetSymbol 1 1 = 1 := by
  simpa using offsetSymbol_even 1 0

example : offsetSymbol 1 (1 / 2) = 0 := by
  simpa using offsetSymbol_odd (by norm_num : (0 : ℝ) < 1) 0

theorem offsetSymbol_norm_le (α : ℝ) (t : ℝ) : ‖offsetSymbol α t‖ ≤ 1 := by
  unfold offsetSymbol
  by_cases ht : t ∈ Set.range (fun i : ℕ => α / (2 : ℝ) ^ (2 * i))
  · rw [Set.indicator_of_mem ht]; simp
  · rw [Set.indicator_of_notMem ht]; simp

theorem offsetSymbol_measurable (α : ℝ) : Measurable (offsetSymbol α) :=
  measurable_const.indicator ((Set.countable_range _).measurableSet)

theorem offsetApprox_convergence_refuted (α : ℝ) (hα0 : 0 < α)
    (h : ∀ (E : ProjectionValuedMeasure ℂ) (f : ℝ → ℂ),
      (∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) → Measurable f →
      ∀ x : ℂ, ∃ l : ℂ, Filter.Tendsto
        (fun n => (offsetApprox E f α n) x) Filter.atTop (nhds l)) :
    False := by
  obtain ⟨l, hl⟩ := h (pointPVM 0) (offsetSymbol α) ⟨1, offsetSymbol_norm_le α⟩
    (offsetSymbol_measurable α) 1
  have hEven : ∀ i : ℕ,
      (offsetApprox (pointPVM 0) (offsetSymbol α) α (2 * (i + 1))) 1 = 1 := by
    intro i
    rw [offsetApprox_pointPVM_zero _ _ _ (by omega), offsetSymbol_even]
  have hOdd : ∀ i : ℕ,
      (offsetApprox (pointPVM 0) (offsetSymbol α) α (2 * (i + 1) + 1)) 1 = 0 := by
    intro i
    rw [offsetApprox_pointPVM_zero _ _ _ (by omega), offsetSymbol_odd hα0]
  have hto₁ : Filter.Tendsto (fun i : ℕ => 2 * (i + 1)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr (fun c => ⟨c, fun a ha => by omega⟩)
  have hto₂ : Filter.Tendsto (fun i : ℕ => 2 * (i + 1) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr (fun c => ⟨c, fun a ha => by omega⟩)
  have h1 := hl.comp hto₁
  have h0 := hl.comp hto₂
  rw [show ((fun n => (offsetApprox (pointPVM 0) (offsetSymbol α) α n) 1) ∘
      fun i : ℕ => 2 * (i + 1)) = fun _ : ℕ => (1 : ℂ) from funext hEven] at h1
  rw [show ((fun n => (offsetApprox (pointPVM 0) (offsetSymbol α) α n) 1) ∘
      fun i : ℕ => 2 * (i + 1) + 1) = fun _ : ℕ => (0 : ℂ) from funext hOdd] at h0
  have hl1 : l = 1 := tendsto_nhds_unique h1 tendsto_const_nhds
  have hl0 : l = 0 := tendsto_nhds_unique h0 tendsto_const_nhds
  rw [hl0] at hl1
  exact zero_ne_one hl1

theorem midpointApprox_convergence_refuted
    (h : ∀ (E : ProjectionValuedMeasure ℂ) (f : ℝ → ℂ),
      (∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) → Measurable f →
      ∀ x : ℂ, ∃ l : ℂ, Filter.Tendsto
        (fun n => (offsetApprox E f (1 / 2) n) x) Filter.atTop (nhds l)) :
    False :=
  offsetApprox_convergence_refuted (1 / 2) (by norm_num) h

def onePointApprox (E : ProjectionValuedMeasure H) (f : ℝ → ℂ) (samp : ℕ → ℤ → ℝ) (n : ℕ) :
    H →L[ℂ] H :=
  let N := 2 ^ n
  Finset.sum (Finset.range (2 * n * N)) (fun k =>
    let ik := (-(n : ℤ) * N + k : ℤ)
    let val := (ik : ℝ) / N
    (f (samp n ik)) • (E.proj (Ico val (val + 1 / N))).toClm)

theorem offsetApprox_eq_onePointApprox (E : ProjectionValuedMeasure H) (f : ℝ → ℂ) (α : ℝ)
    (n : ℕ) :
    offsetApprox E f α n
      = onePointApprox E f (fun m ik => (ik : ℝ) / (2 : ℝ) ^ m + α / (2 : ℝ) ^ m) n := by
  unfold offsetApprox onePointApprox
  push_cast
  rfl

theorem onePointApprox_pointPVM_zero (f : ℝ → ℂ) (samp : ℕ → ℤ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (onePointApprox (pointPVM 0) f samp n) 1 = f (samp n 0) := by
  have hZ : (((2 : ℕ) ^ n : ℕ) : ℤ) = (2 : ℤ) ^ n := by push_cast; ring
  have hN : (((2 : ℕ) ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
  simp only [onePointApprox, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, hZ, hN]
  rw [pointPVM_zero_cell_sum (fun k => f (samp n (-(n : ℤ) * (2 : ℤ) ^ n + (k : ℤ)))) n hn]
  congr 2
  push_cast
  ring

def evenSampleSymbol (samp : ℕ → ℤ → ℝ) : ℝ → ℂ :=
  (Set.range (fun i : ℕ => samp (2 * i) 0)).indicator (fun _ => (1 : ℂ))

theorem evenSampleSymbol_even (samp : ℕ → ℤ → ℝ) (i : ℕ) :
    evenSampleSymbol samp (samp (2 * i) 0) = 1 :=
  Set.indicator_of_mem (Set.mem_range_self i) _

theorem evenSampleSymbol_odd (samp : ℕ → ℤ → ℝ)
    (hinj : Function.Injective (fun n => samp n 0)) (i : ℕ) :
    evenSampleSymbol samp (samp (2 * i + 1) 0) = 0 := by
  apply Set.indicator_of_notMem
  rintro ⟨j, hj⟩
  have := @hinj (2 * j) (2 * i + 1) hj
  omega

theorem evenSampleSymbol_norm_le (samp : ℕ → ℤ → ℝ) (t : ℝ) :
    ‖evenSampleSymbol samp t‖ ≤ 1 := by
  unfold evenSampleSymbol
  by_cases ht : t ∈ Set.range (fun i : ℕ => samp (2 * i) 0)
  · rw [Set.indicator_of_mem ht]; simp
  · rw [Set.indicator_of_notMem ht]; simp

theorem evenSampleSymbol_measurable (samp : ℕ → ℤ → ℝ) :
    Measurable (evenSampleSymbol samp) :=
  measurable_const.indicator ((Set.countable_range _).measurableSet)

theorem onePointApprox_convergence_refuted (samp : ℕ → ℤ → ℝ)
    (hinj : Function.Injective (fun n => samp n 0))
    (h : ∀ (E : ProjectionValuedMeasure ℂ) (f : ℝ → ℂ),
      (∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) → Measurable f →
      ∀ x : ℂ, ∃ l : ℂ, Filter.Tendsto
        (fun n => (onePointApprox E f samp n) x) Filter.atTop (nhds l)) :
    False := by
  obtain ⟨l, hl⟩ := h (pointPVM 0) (evenSampleSymbol samp) ⟨1, evenSampleSymbol_norm_le samp⟩
    (evenSampleSymbol_measurable samp) 1
  have hEven : ∀ i : ℕ,
      (onePointApprox (pointPVM 0) (evenSampleSymbol samp) samp (2 * (i + 1))) 1 = 1 := by
    intro i
    rw [onePointApprox_pointPVM_zero _ _ _ (by omega), evenSampleSymbol_even]
  have hOdd : ∀ i : ℕ,
      (onePointApprox (pointPVM 0) (evenSampleSymbol samp) samp (2 * (i + 1) + 1)) 1 = 0 := by
    intro i
    rw [onePointApprox_pointPVM_zero _ _ _ (by omega), evenSampleSymbol_odd samp hinj]
  have hto₁ : Filter.Tendsto (fun i : ℕ => 2 * (i + 1)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr (fun c => ⟨c, fun a ha => by omega⟩)
  have hto₂ : Filter.Tendsto (fun i : ℕ => 2 * (i + 1) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr (fun c => ⟨c, fun a ha => by omega⟩)
  have h1 := hl.comp hto₁
  have h0 := hl.comp hto₂
  rw [show ((fun n => (onePointApprox (pointPVM 0) (evenSampleSymbol samp) samp n) 1) ∘
      fun i : ℕ => 2 * (i + 1)) = fun _ : ℕ => (1 : ℂ) from funext hEven] at h1
  rw [show ((fun n => (onePointApprox (pointPVM 0) (evenSampleSymbol samp) samp n) 1) ∘
      fun i : ℕ => 2 * (i + 1) + 1) = fun _ : ℕ => (0 : ℂ) from funext hOdd] at h0
  have hl1 : l = 1 := tendsto_nhds_unique h1 tendsto_const_nhds
  have hl0 : l = 0 := tendsto_nhds_unique h0 tendsto_const_nhds
  rw [hl0] at hl1
  exact zero_ne_one hl1

theorem offset_sample_injective {α : ℝ} (hα : 0 < α) :
    Function.Injective (fun n : ℕ => ((0 : ℤ) : ℝ) / (2 : ℝ) ^ n + α / (2 : ℝ) ^ n) := by
  intro a b hab
  simp only [Int.cast_zero, zero_div, zero_add] at hab
  rw [div_eq_div_iff (by positivity) (by positivity)] at hab
  have := mul_left_cancel₀ hα.ne' hab
  exact (pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) this).symm

def lebesgueAvgApprox (E : ProjectionValuedMeasure H) (f : ℝ → ℂ) (n : ℕ) : H →L[ℂ] H :=
  let N := 2 ^ n
  Finset.sum (Finset.range (2 * n * N)) (fun k =>
    let ik := (-(n : ℤ) * N + k : ℤ)
    let val := (ik : ℝ) / N
    ((N : ℂ) * ∫ s in Ico val (val + 1 / N), f s) • (E.proj (Ico val (val + 1 / N))).toClm)

theorem lebesgueAvgApprox_indicator_singleton (E : ProjectionValuedMeasure H) (θ : ℝ) (n : ℕ) :
    lebesgueAvgApprox E (({θ} : Set ℝ).indicator (fun _ => (1 : ℂ))) n = 0 := by
  have hae : ∀ a b : ℝ,
      ∫ s in Ico a b, ({θ} : Set ℝ).indicator (fun _ => (1 : ℂ)) s = 0 := by
    intro a b
    apply MeasureTheory.integral_eq_zero_of_ae
    apply MeasureTheory.ae_restrict_of_ae
    have h0 : ({θ} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) :=
      compl_mem_ae_iff.mpr Real.volume_singleton
    filter_upwards [h0] with s hs
    simp [Set.indicator_of_notMem hs]
  simp only [lebesgueAvgApprox]
  apply Finset.sum_eq_zero
  intro k _
  rw [hae, mul_zero, zero_smul]

theorem lebesgueAvgApprox_pointPVM_zero_indicator (n : ℕ) :
    (lebesgueAvgApprox (pointPVM 0) (({0} : Set ℝ).indicator (fun _ => (1 : ℂ))) n) 1 = 0 := by
  rw [lebesgueAvgApprox_indicator_singleton]
  rfl

example : (lebesgueAvgApprox (pointPVM 0) (({0} : Set ℝ).indicator (fun _ => (1 : ℂ))) 3) 1 = 0 :=
  lebesgueAvgApprox_pointPVM_zero_indicator 3

theorem lebesgueAvgApprox_pointPVM_zero_indicator_tendsto :
    Filter.Tendsto
      (fun n => (lebesgueAvgApprox (pointPVM 0)
        (({0} : Set ℝ).indicator (fun _ => (1 : ℂ))) n) 1)
      Filter.atTop (nhds 0) := by
  have hconst : (fun n => (lebesgueAvgApprox (pointPVM 0)
      (({0} : Set ℝ).indicator (fun _ => (1 : ℂ))) n) 1) = fun _ : ℕ => (0 : ℂ) :=
    funext lebesgueAvgApprox_pointPVM_zero_indicator
  rw [hconst]
  exact tendsto_const_nhds

theorem lebesgueAvgApprox_ne_proj_singleton (n : ℕ) :
    (lebesgueAvgApprox (pointPVM 0) (({0} : Set ℝ).indicator (fun _ => (1 : ℂ))) n) 1
      ≠ ((pointPVM 0).proj ({0} : Set ℝ)).toClm 1 := by
  rw [lebesgueAvgApprox_pointPVM_zero_indicator, pointPVM_zero_proj_singleton]
  exact zero_ne_one

theorem lebesgueAvgApprox_pointPVM_zero (f : ℝ → ℂ) (n : ℕ) (hn : 1 ≤ n) :
    (lebesgueAvgApprox (pointPVM 0) f n) 1
      = (2 : ℂ) ^ n * ∫ s in Ico 0 (1 / (2 : ℝ) ^ n), f s := by
  have hZ : (((2 : ℕ) ^ n : ℕ) : ℤ) = (2 : ℤ) ^ n := by push_cast; ring
  have hN : (((2 : ℕ) ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
  have hC : (((2 : ℕ) ^ n : ℕ) : ℂ) = (2 : ℂ) ^ n := by push_cast; ring
  simp only [lebesgueAvgApprox, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, hZ, hN, hC]
  rw [pointPVM_zero_cell_sum (fun k => (2 : ℂ) ^ n *
    ∫ s in Ico ((((-(n : ℤ) * (2 : ℤ) ^ n + (k : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ n))
      ((((-(n : ℤ) * (2 : ℤ) ^ n + (k : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ n)
        + 1 / (2 : ℝ) ^ n), f s) n hn]
  have hgp : (((-(n : ℤ) * (2 : ℤ) ^ n + ((n * 2 ^ n : ℕ) : ℤ) : ℤ) : ℝ)
      / (2 : ℝ) ^ n) = 0 := by
    have hik : (-(n : ℤ) * (2 : ℤ) ^ n + ((n * 2 ^ n : ℕ) : ℤ) : ℤ) = 0 := by
      push_cast; ring
    rw [hik]; simp
  rw [hgp, zero_add]

def blockSet : Set ℝ := ⋃ i : ℕ, Ico (1 / (2 : ℝ) ^ (2 * i + 1)) (1 / (2 : ℝ) ^ (2 * i))

def blockCell (m i : ℕ) : Set ℝ :=
  Ico (1 / (2 : ℝ) ^ (2 * (i + m) + 1)) (1 / (2 : ℝ) ^ (2 * (i + m)))

def blockTail (m : ℕ) : Set ℝ := ⋃ i : ℕ, blockCell m i

def blockSymbol : ℝ → ℂ := blockSet.indicator (fun _ => (1 : ℂ))

theorem blockSet_measurableSet : MeasurableSet blockSet :=
  MeasurableSet.iUnion (fun _ => measurableSet_Ico)

theorem blockSymbol_norm_le (t : ℝ) : ‖blockSymbol t‖ ≤ 1 := by
  unfold blockSymbol
  by_cases ht : t ∈ blockSet
  · rw [Set.indicator_of_mem ht]; simp
  · rw [Set.indicator_of_notMem ht]; simp

theorem blockSymbol_measurable : Measurable blockSymbol :=
  measurable_const.indicator blockSet_measurableSet

theorem blockCell_disjoint_of_lt (m i j : ℕ) (hij : i < j) :
    Disjoint (blockCell m i) (blockCell m j) := by
  rw [blockCell, blockCell, Set.disjoint_left]
  rintro t ⟨h1, _⟩ ⟨_, h4⟩
  have hle : (1 : ℝ) / (2 : ℝ) ^ (2 * (j + m)) ≤ 1 / (2 : ℝ) ^ (2 * (i + m) + 1) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  linarith

theorem blockCell_pairwise_disjoint (m : ℕ) :
    Pairwise (Function.onFun Disjoint (blockCell m)) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact blockCell_disjoint_of_lt m i j h
  · exact (blockCell_disjoint_of_lt m j i h).symm

theorem blockCell_measurableSet (m i : ℕ) : MeasurableSet (blockCell m i) :=
  measurableSet_Ico

theorem volume_blockTail (m : ℕ) :
    volume (blockTail m) = ENNReal.ofReal (2 / 3 / (2 : ℝ) ^ (2 * m)) := by
  unfold blockTail
  rw [measure_iUnion (blockCell_pairwise_disjoint m) (blockCell_measurableSet m)]
  simp_rw [blockCell, Real.volume_Ico]
  have hterm : ∀ i : ℕ,
      (1 / (2 : ℝ) ^ (2 * (i + m)) - 1 / (2 : ℝ) ^ (2 * (i + m) + 1))
        = (1 / (2 : ℝ) ^ (2 * m + 1)) * (1 / 4) ^ i := by
    intro i
    have h2 : (2 : ℝ) ^ (2 * (i + m)) = 2 ^ (2 * m) * 4 ^ i := by
      rw [show 2 * (i + m) = 2 * m + 2 * i by ring, pow_add, pow_mul (2 : ℝ) 2 i]
      norm_num
    have h4 : (2 : ℝ) ^ (2 * (i + m) + 1) = 2 ^ (2 * m + 1) * 4 ^ i := by
      rw [show 2 * (i + m) + 1 = (2 * m + 1) + 2 * i by ring, pow_add, pow_mul (2 : ℝ) 2 i]
      norm_num
    rw [h2, h4, one_div_pow]
    field_simp
    ring
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)]
  congr 1
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  field_simp
  ring

theorem blockSet_inter_even (m : ℕ) :
    blockSet ∩ Ico 0 (1 / (2 : ℝ) ^ (2 * m)) = blockTail m := by
  ext t
  simp only [blockSet, blockTail, blockCell, mem_inter_iff, mem_iUnion, mem_Ico]
  constructor
  · rintro ⟨⟨i, h1, h2⟩, h0, h3⟩
    rcases lt_or_ge i m with him | him
    · exfalso
      have hle : (1 : ℝ) / (2 : ℝ) ^ (2 * m) ≤ 1 / (2 : ℝ) ^ (2 * i + 1) :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
      linarith
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le him
      refine ⟨j, ?_, ?_⟩
      · rwa [show 2 * (j + m) + 1 = 2 * (m + j) + 1 by ring]
      · rwa [show 2 * (j + m) = 2 * (m + j) by ring]
  · rintro ⟨j, h1, h2⟩
    refine ⟨⟨j + m, h1, h2⟩, le_trans (by positivity) h1, lt_of_lt_of_le h2 ?_⟩
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))

theorem blockSet_inter_odd (m : ℕ) :
    blockSet ∩ Ico 0 (1 / (2 : ℝ) ^ (2 * m + 1)) = blockTail (m + 1) := by
  ext t
  simp only [blockSet, blockTail, blockCell, mem_inter_iff, mem_iUnion, mem_Ico]
  constructor
  · rintro ⟨⟨i, h1, h2⟩, h0, h3⟩
    rcases lt_or_ge i (m + 1) with him | him
    · exfalso
      have hle : (1 : ℝ) / (2 : ℝ) ^ (2 * m + 1) ≤ 1 / (2 : ℝ) ^ (2 * i + 1) :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
      linarith
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le him
      refine ⟨j, ?_, ?_⟩
      · rwa [show 2 * (j + (m + 1)) + 1 = 2 * (m + 1 + j) + 1 by ring]
      · rwa [show 2 * (j + (m + 1)) = 2 * (m + 1 + j) by ring]
  · rintro ⟨j, h1, h2⟩
    refine ⟨⟨j + (m + 1), h1, h2⟩, le_trans (by positivity) h1, lt_of_lt_of_le h2 ?_⟩
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))

theorem integral_blockSymbol_Ico (a b : ℝ) :
    ∫ s in Ico a b, blockSymbol s = ((volume (blockSet ∩ Ico a b)).toReal : ℂ) := by
  unfold blockSymbol
  rw [MeasureTheory.integral_indicator_const _ blockSet_measurableSet,
    measureReal_restrict_apply blockSet_measurableSet, measureReal_def]
  generalize (volume (blockSet ∩ Ico a b)).toReal = r
  exact (Complex.real_smul (x := r) (z := 1)).trans (mul_one _)

theorem lebesgueAvgApprox_blockSymbol_even (m : ℕ) (hm : 1 ≤ m) :
    (lebesgueAvgApprox (pointPVM 0) blockSymbol (2 * m)) 1 = 2 / 3 := by
  rw [lebesgueAvgApprox_pointPVM_zero _ _ (by omega), integral_blockSymbol_Ico,
    blockSet_inter_even, volume_blockTail, ENNReal.toReal_ofReal (by positivity)]
  push_cast
  field_simp

theorem lebesgueAvgApprox_blockSymbol_odd (m : ℕ) :
    (lebesgueAvgApprox (pointPVM 0) blockSymbol (2 * m + 1)) 1 = 1 / 3 := by
  rw [lebesgueAvgApprox_pointPVM_zero _ _ (by omega), integral_blockSymbol_Ico,
    blockSet_inter_odd, volume_blockTail, ENNReal.toReal_ofReal (by positivity)]
  push_cast
  field_simp
  ring

example : (lebesgueAvgApprox (pointPVM 0) blockSymbol 2) 1 = 2 / 3 :=
  lebesgueAvgApprox_blockSymbol_even 1 le_rfl

example : (lebesgueAvgApprox (pointPVM 0) blockSymbol 1) 1 = 1 / 3 :=
  lebesgueAvgApprox_blockSymbol_odd 0

theorem lebesgueAvgApprox_convergence_refuted
    (h : ∀ (E : ProjectionValuedMeasure ℂ) (f : ℝ → ℂ),
      (∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) → Measurable f →
      ∀ x : ℂ, ∃ l : ℂ, Filter.Tendsto
        (fun n => (lebesgueAvgApprox E f n) x) Filter.atTop (nhds l)) :
    False := by
  obtain ⟨l, hl⟩ := h (pointPVM 0) blockSymbol ⟨1, blockSymbol_norm_le⟩
    blockSymbol_measurable 1
  have hEven : ∀ i : ℕ,
      (lebesgueAvgApprox (pointPVM 0) blockSymbol (2 * (i + 1))) 1 = 2 / 3 :=
    fun i => lebesgueAvgApprox_blockSymbol_even (i + 1) (by omega)
  have hOdd : ∀ i : ℕ,
      (lebesgueAvgApprox (pointPVM 0) blockSymbol (2 * (i + 1) + 1)) 1 = 1 / 3 :=
    fun i => lebesgueAvgApprox_blockSymbol_odd (i + 1)
  have hto₁ : Filter.Tendsto (fun i : ℕ => 2 * (i + 1)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr (fun c => ⟨c, fun a ha => by omega⟩)
  have hto₂ : Filter.Tendsto (fun i : ℕ => 2 * (i + 1) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr (fun c => ⟨c, fun a ha => by omega⟩)
  have h1 := hl.comp hto₁
  have h0 := hl.comp hto₂
  rw [show ((fun n => (lebesgueAvgApprox (pointPVM 0) blockSymbol n) 1) ∘
      fun i : ℕ => 2 * (i + 1)) = fun _ : ℕ => (2 / 3 : ℂ) from funext hEven] at h1
  rw [show ((fun n => (lebesgueAvgApprox (pointPVM 0) blockSymbol n) 1) ∘
      fun i : ℕ => 2 * (i + 1) + 1) = fun _ : ℕ => (1 / 3 : ℂ) from funext hOdd] at h0
  have hl1 : l = 2 / 3 := tendsto_nhds_unique h1 tendsto_const_nhds
  have hl0 : l = 1 / 3 := tendsto_nhds_unique h0 tendsto_const_nhds
  rw [hl0] at hl1
  norm_num at hl1

end ProjectionValuedMeasure
end PhysProof

assert_no_sorry PhysProof.ProjectionValuedMeasure.pointPVM_proj_mem
assert_no_sorry PhysProof.ProjectionValuedMeasure.pointPVM_proj_not_mem
assert_no_sorry PhysProof.ProjectionValuedMeasure.pointPVM_zero_proj_singleton
assert_no_sorry PhysProof.ProjectionValuedMeasure.pointPVM_zero_cell_sum
assert_no_sorry PhysProof.ProjectionValuedMeasure.offsetApprox_zero
assert_no_sorry PhysProof.ProjectionValuedMeasure.offsetApprox_pointPVM_zero
assert_no_sorry PhysProof.ProjectionValuedMeasure.offsetSymbol_even
assert_no_sorry PhysProof.ProjectionValuedMeasure.offsetSymbol_odd
assert_no_sorry PhysProof.ProjectionValuedMeasure.offsetSymbol_norm_le
assert_no_sorry PhysProof.ProjectionValuedMeasure.offsetSymbol_measurable
assert_no_sorry PhysProof.ProjectionValuedMeasure.offsetApprox_convergence_refuted
assert_no_sorry PhysProof.ProjectionValuedMeasure.midpointApprox_convergence_refuted
assert_no_sorry PhysProof.ProjectionValuedMeasure.offsetApprox_eq_onePointApprox
assert_no_sorry PhysProof.ProjectionValuedMeasure.onePointApprox_pointPVM_zero
assert_no_sorry PhysProof.ProjectionValuedMeasure.evenSampleSymbol_even
assert_no_sorry PhysProof.ProjectionValuedMeasure.evenSampleSymbol_odd
assert_no_sorry PhysProof.ProjectionValuedMeasure.evenSampleSymbol_norm_le
assert_no_sorry PhysProof.ProjectionValuedMeasure.evenSampleSymbol_measurable
assert_no_sorry PhysProof.ProjectionValuedMeasure.onePointApprox_convergence_refuted
assert_no_sorry PhysProof.ProjectionValuedMeasure.offset_sample_injective
assert_no_sorry PhysProof.ProjectionValuedMeasure.lebesgueAvgApprox_indicator_singleton
assert_no_sorry PhysProof.ProjectionValuedMeasure.lebesgueAvgApprox_pointPVM_zero_indicator
assert_no_sorry PhysProof.ProjectionValuedMeasure.lebesgueAvgApprox_pointPVM_zero_indicator_tendsto
assert_no_sorry PhysProof.ProjectionValuedMeasure.lebesgueAvgApprox_ne_proj_singleton
assert_no_sorry PhysProof.ProjectionValuedMeasure.lebesgueAvgApprox_pointPVM_zero
assert_no_sorry PhysProof.ProjectionValuedMeasure.blockSet_measurableSet
assert_no_sorry PhysProof.ProjectionValuedMeasure.blockSymbol_norm_le
assert_no_sorry PhysProof.ProjectionValuedMeasure.blockSymbol_measurable
assert_no_sorry PhysProof.ProjectionValuedMeasure.blockCell_disjoint_of_lt
assert_no_sorry PhysProof.ProjectionValuedMeasure.blockCell_pairwise_disjoint
assert_no_sorry PhysProof.ProjectionValuedMeasure.blockCell_measurableSet
assert_no_sorry PhysProof.ProjectionValuedMeasure.volume_blockTail
assert_no_sorry PhysProof.ProjectionValuedMeasure.blockSet_inter_even
assert_no_sorry PhysProof.ProjectionValuedMeasure.blockSet_inter_odd
assert_no_sorry PhysProof.ProjectionValuedMeasure.integral_blockSymbol_Ico
assert_no_sorry PhysProof.ProjectionValuedMeasure.lebesgueAvgApprox_blockSymbol_even
assert_no_sorry PhysProof.ProjectionValuedMeasure.lebesgueAvgApprox_blockSymbol_odd
assert_no_sorry PhysProof.ProjectionValuedMeasure.lebesgueAvgApprox_convergence_refuted

assert_pure_kernel PhysProof.ProjectionValuedMeasure.pointPVM
assert_pure_kernel PhysProof.ProjectionValuedMeasure.pointPVM_proj_mem
assert_pure_kernel PhysProof.ProjectionValuedMeasure.pointPVM_proj_not_mem
assert_pure_kernel PhysProof.ProjectionValuedMeasure.pointPVM_zero_proj_singleton
assert_pure_kernel PhysProof.ProjectionValuedMeasure.pointPVM_zero_cell_sum
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offsetApprox
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offsetApprox_zero
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offsetApprox_pointPVM_zero
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offsetSymbol
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offsetSymbol_even
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offsetSymbol_odd
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offsetSymbol_norm_le
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offsetSymbol_measurable
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offsetApprox_convergence_refuted
assert_pure_kernel PhysProof.ProjectionValuedMeasure.midpointApprox_convergence_refuted
assert_pure_kernel PhysProof.ProjectionValuedMeasure.onePointApprox
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offsetApprox_eq_onePointApprox
assert_pure_kernel PhysProof.ProjectionValuedMeasure.onePointApprox_pointPVM_zero
assert_pure_kernel PhysProof.ProjectionValuedMeasure.evenSampleSymbol
assert_pure_kernel PhysProof.ProjectionValuedMeasure.evenSampleSymbol_even
assert_pure_kernel PhysProof.ProjectionValuedMeasure.evenSampleSymbol_odd
assert_pure_kernel PhysProof.ProjectionValuedMeasure.evenSampleSymbol_norm_le
assert_pure_kernel PhysProof.ProjectionValuedMeasure.evenSampleSymbol_measurable
assert_pure_kernel PhysProof.ProjectionValuedMeasure.onePointApprox_convergence_refuted
assert_pure_kernel PhysProof.ProjectionValuedMeasure.offset_sample_injective
assert_pure_kernel PhysProof.ProjectionValuedMeasure.lebesgueAvgApprox
assert_pure_kernel PhysProof.ProjectionValuedMeasure.lebesgueAvgApprox_indicator_singleton
assert_pure_kernel PhysProof.ProjectionValuedMeasure.lebesgueAvgApprox_pointPVM_zero_indicator
assert_pure_kernel PhysProof.ProjectionValuedMeasure.lebesgueAvgApprox_pointPVM_zero_indicator_tendsto
assert_pure_kernel PhysProof.ProjectionValuedMeasure.lebesgueAvgApprox_ne_proj_singleton
assert_pure_kernel PhysProof.ProjectionValuedMeasure.blockSet
assert_pure_kernel PhysProof.ProjectionValuedMeasure.blockCell
assert_pure_kernel PhysProof.ProjectionValuedMeasure.blockTail
assert_pure_kernel PhysProof.ProjectionValuedMeasure.blockSymbol
assert_pure_kernel PhysProof.ProjectionValuedMeasure.lebesgueAvgApprox_pointPVM_zero
assert_pure_kernel PhysProof.ProjectionValuedMeasure.blockSet_measurableSet
assert_pure_kernel PhysProof.ProjectionValuedMeasure.blockSymbol_norm_le
assert_pure_kernel PhysProof.ProjectionValuedMeasure.blockSymbol_measurable
assert_pure_kernel PhysProof.ProjectionValuedMeasure.blockCell_disjoint_of_lt
assert_pure_kernel PhysProof.ProjectionValuedMeasure.blockCell_pairwise_disjoint
assert_pure_kernel PhysProof.ProjectionValuedMeasure.blockCell_measurableSet
assert_pure_kernel PhysProof.ProjectionValuedMeasure.volume_blockTail
assert_pure_kernel PhysProof.ProjectionValuedMeasure.blockSet_inter_even
assert_pure_kernel PhysProof.ProjectionValuedMeasure.blockSet_inter_odd
assert_pure_kernel PhysProof.ProjectionValuedMeasure.integral_blockSymbol_Ico
assert_pure_kernel PhysProof.ProjectionValuedMeasure.lebesgueAvgApprox_blockSymbol_even
assert_pure_kernel PhysProof.ProjectionValuedMeasure.lebesgueAvgApprox_blockSymbol_odd
assert_pure_kernel PhysProof.ProjectionValuedMeasure.lebesgueAvgApprox_convergence_refuted
