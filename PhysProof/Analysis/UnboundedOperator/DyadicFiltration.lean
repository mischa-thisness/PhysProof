import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Dyadic filtration and the cell-averaged rule (DyadicFiltration) — The scalar half of road-001 U3a. Builds the dyadic filtration on the real line. -/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace PhysProof
namespace Dyadic

def dyadicLevel (n : ℕ) (t : ℝ) : ℤ := ⌊t * (2 : ℝ) ^ n⌋

example : dyadicLevel 0 (3 / 2 : ℝ) = 1 := by
  unfold dyadicLevel; norm_num [Int.floor_eq_iff]

example : dyadicLevel 1 (3 / 2 : ℝ) = 3 := by
  unfold dyadicLevel; norm_num [Int.floor_eq_iff]

lemma measurable_dyadicLevel (n : ℕ) : Measurable (dyadicLevel n) :=
  Int.measurable_floor.comp (measurable_id.mul_const _)

@[reducible] def dyadicSigma (n : ℕ) : MeasurableSpace ℝ :=
  MeasurableSpace.comap (dyadicLevel n) ⊤

lemma dyadicLevel_eq_div (n : ℕ) (t : ℝ) : dyadicLevel n t = dyadicLevel (n + 1) t / 2 := by
  unfold dyadicLevel
  have : t * (2 : ℝ) ^ n = (t * (2 : ℝ) ^ (n + 1)) / ((2 : ℕ) : ℝ) := by
    push_cast; rw [pow_succ]; field_simp
  rw [this, Int.floor_div_natCast]
  rfl

lemma dyadicSigma_mono : Monotone dyadicSigma := by
  refine monotone_nat_of_le_succ fun n => ?_
  unfold dyadicSigma
  have hfun : dyadicLevel n = (fun z : ℤ => z / 2) ∘ dyadicLevel (n + 1) :=
    funext (dyadicLevel_eq_div n)
  rw [hfun, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono le_top

lemma dyadicSigma_le (n : ℕ) : dyadicSigma n ≤ (inferInstance : MeasurableSpace ℝ) :=
  (measurable_dyadicLevel n).comap_le

def dyadicFiltration : Filtration ℕ (inferInstance : MeasurableSpace ℝ) :=
  ⟨dyadicSigma, dyadicSigma_mono, dyadicSigma_le⟩

example (n : ℕ) : (dyadicFiltration n : MeasurableSpace ℝ) = dyadicSigma n := rfl

lemma measurableSet_dyadicLevel_lt (n : ℕ) (c : ℤ) :
    MeasurableSet[dyadicSigma n] {t | dyadicLevel n t < c} :=
  ⟨Set.Iio c, trivial, rfl⟩

lemma Iio_eq_iUnion_dyadicLevel_lt (a : ℝ) :
    Set.Iio a = ⋃ n, {t | dyadicLevel n t < dyadicLevel n a} := by
  ext t
  simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_setOf_eq]
  constructor
  · intro ht
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr ht) (by norm_num : (1/2 : ℝ) < 1)
    refine ⟨n, ?_⟩
    unfold dyadicLevel
    rw [Int.floor_lt]
    have hpos : (0 : ℝ) < 2 ^ n := by positivity
    have h1 : (1 / 2 : ℝ) ^ n = 1 / 2 ^ n := by rw [one_div_pow]
    rw [h1, div_lt_iff₀ hpos] at hn
    have h2 := Int.lt_floor_add_one (a * 2 ^ n)
    nlinarith
  · rintro ⟨n, hn⟩
    unfold dyadicLevel at hn
    have hpos : (0 : ℝ) < 2 ^ n := by positivity
    have h1 := Int.lt_floor_add_one (t * 2 ^ n)
    have h2 : (⌊t * 2 ^ n⌋ : ℝ) + 1 ≤ ⌊a * 2 ^ n⌋ := by exact_mod_cast hn
    have h3 := Int.floor_le (a * 2 ^ n)
    have : t * 2 ^ n < a * 2 ^ n := by linarith
    exact lt_of_mul_lt_mul_right this hpos.le

theorem iSup_dyadicSigma : (⨆ n, dyadicSigma n) = (inferInstance : MeasurableSpace ℝ) := by
  refine le_antisymm (iSup_le dyadicSigma_le) ?_
  have hb : (inferInstance : MeasurableSpace ℝ) = borel ℝ := BorelSpace.measurable_eq
  rw [hb, borel_eq_generateFrom_Iio ℝ]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨a, rfl⟩
  rw [Iio_eq_iUnion_dyadicLevel_lt a]
  exact MeasurableSet.iUnion fun n =>
    (le_iSup dyadicSigma n) _ (measurableSet_dyadicLevel_lt n (dyadicLevel n a))

lemma abs_condExp_dyadic_le (μ : Measure ℝ) (g : ℝ → ℝ) (C : ℝ) (hC : ∀ t, |g t| ≤ C) (n : ℕ) :
    ∀ᵐ t ∂μ, |μ[g | dyadicFiltration n] t| ≤ C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  exact ae_bdd_condExp_of_ae_bdd (R := ⟨C, hC0⟩) (Eventually.of_forall fun t => hC t)

lemma aestronglyMeasurable_condExp_dyadic_sub_sq (μ : Measure ℝ) (g : ℝ → ℝ) (hg : Measurable g)
    (n : ℕ) :
    AEStronglyMeasurable (fun t => (μ[g | dyadicFiltration n] t - g t) ^ 2) μ :=
  (((stronglyMeasurable_condExp.mono (dyadicFiltration.le n)).measurable.sub hg).pow_const
    2).aestronglyMeasurable

lemma integrable_condExp_dyadic_sub_sq (μ : Measure ℝ) [IsFiniteMeasure μ]
    (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ t, |g t| ≤ C) (n : ℕ) :
    Integrable (fun t => (μ[g | dyadicFiltration n] t - g t) ^ 2) μ := by
  refine Integrable.of_bound (aestronglyMeasurable_condExp_dyadic_sub_sq μ g hg n)
    ((2 * C) ^ 2) ?_
  filter_upwards [abs_condExp_dyadic_le μ g C hC n] with t ht
  rw [Real.norm_eq_abs, abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  linarith [abs_sub (μ[g | dyadicFiltration n] t) (g t), hC t]

lemma condExp_dyadic_tendsto_ae (μ : Measure ℝ) [IsFiniteMeasure μ]
    (g : ℝ → ℝ) (hg : Measurable g) (hgi : Integrable g μ) :
    ∀ᵐ t ∂μ, Tendsto (fun n => μ[g | dyadicFiltration n] t) atTop (𝓝 (g t)) := by
  have hgm : StronglyMeasurable[⨆ n, dyadicFiltration n] g := by
    have h : (⨆ n, (dyadicFiltration n : MeasurableSpace ℝ)) =
        (inferInstance : MeasurableSpace ℝ) := iSup_dyadicSigma
    rw [h]; exact hg.stronglyMeasurable
  exact hgi.tendsto_ae_condExp hgm

theorem condExp_dyadic_tendsto_sq (μ : Measure ℝ) [IsFiniteMeasure μ]
    (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ t, |g t| ≤ C) :
    Tendsto (fun n => ∫ t, (μ[g | dyadicFiltration n] t - g t) ^ 2 ∂μ) atTop (𝓝 0) := by
  have hgi : Integrable g μ :=
    Integrable.of_bound hg.aestronglyMeasurable C
      (Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using hC t)
  have hae := condExp_dyadic_tendsto_ae μ g hg hgi
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n t => (μ[g | dyadicFiltration n] t - g t) ^ 2) (f := fun _ => (0 : ℝ))
    (fun _ => (2 * C) ^ 2) (fun n => aestronglyMeasurable_condExp_dyadic_sub_sq μ g hg n)
    (integrable_const _) ?_ ?_
  · simpa using h
  · intro n
    filter_upwards [abs_condExp_dyadic_le μ g C hC n] with t ht
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    linarith [abs_sub (μ[g | dyadicFiltration n] t) (g t), hC t]
  · filter_upwards [hae] with t ht
    have := (ht.sub (tendsto_const_nhds (x := g t))).pow 2
    simpa using this

example (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ t, |g t| ≤ C) :
    Tendsto (fun n => ∫ t, ((Measure.dirac (0 : ℝ))[g | dyadicFiltration n] t - g t) ^ 2
      ∂(Measure.dirac (0 : ℝ))) atTop (𝓝 0) :=
  condExp_dyadic_tendsto_sq (Measure.dirac 0) g hg C hC

def dyadicOffsetPoint (α : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ((dyadicLevel n t : ℝ) + α) / (2 : ℝ) ^ n

def offsetSample (α : ℝ) (g : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ := g (dyadicOffsetPoint α n t)

lemma dyadicLevel_zero (n : ℕ) : dyadicLevel n 0 = 0 := by
  simp [dyadicLevel]

lemma dyadicOffsetPoint_zero (α : ℝ) (n : ℕ) : dyadicOffsetPoint α n 0 = α / (2 : ℝ) ^ n := by
  simp [dyadicOffsetPoint, dyadicLevel_zero]

lemma dyadicOffsetPoint_half (n : ℕ) (t : ℝ) :
    dyadicOffsetPoint (1 / 2) n t = ((2 * dyadicLevel n t + 1 : ℤ) : ℝ) / (2 : ℝ) ^ (n + 1) := by
  unfold dyadicOffsetPoint
  push_cast
  rw [pow_succ]
  field_simp

theorem offsetSample_dirac_zero_not_tendsto_sq (α : ℝ) (hα : α ≠ 0) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ t, |g t| ≤ 1) ∧
      ¬ Tendsto (fun n => ∫ t, (offsetSample α g n t - g t) ^ 2 ∂(Measure.dirac (0 : ℝ)))
        atTop (𝓝 0) := by
  refine ⟨Set.indicator {0} fun _ => (1 : ℝ),
    measurable_const.indicator (measurableSet_singleton 0), ?_, ?_⟩
  · intro t
    by_cases h : t = 0 <;> simp [h]
  · have hval : ∀ n, (∫ t, (offsetSample α (Set.indicator {0} fun _ => (1 : ℝ)) n t
        - Set.indicator {0} (fun _ => (1 : ℝ)) t) ^ 2 ∂(Measure.dirac (0 : ℝ))) = 1 := by
      intro n
      rw [integral_dirac]
      have hne : dyadicOffsetPoint α n 0 ≠ 0 := by
        rw [dyadicOffsetPoint_zero]
        exact div_ne_zero hα (pow_ne_zero _ two_ne_zero)
      simp [offsetSample, hne]
    intro h
    have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := h.congr hval
    rw [tendsto_const_nhds_iff] at h1
    exact one_ne_zero h1

theorem midpointSample_dirac_zero_not_tendsto_sq :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ t, |g t| ≤ 1) ∧
      ¬ Tendsto (fun n => ∫ t, (offsetSample (1 / 2) g n t - g t) ^ 2 ∂(Measure.dirac (0 : ℝ)))
        atTop (𝓝 0) :=
  offsetSample_dirac_zero_not_tendsto_sq (1 / 2) (by norm_num)

example (g : ℝ → ℝ) (n : ℕ) :
    ∫ t, (offsetSample 0 g n t - g t) ^ 2 ∂(Measure.dirac (0 : ℝ)) = 0 := by
  rw [integral_dirac]
  simp [offsetSample, dyadicOffsetPoint_zero]

def dyadicCellOf (n : ℕ) (j : ℤ) : Set ℝ :=
  Set.Ico ((j : ℝ) / (2 : ℝ) ^ n) ((j + 1 : ℝ) / (2 : ℝ) ^ n)

def dyadicCell (n : ℕ) (t : ℝ) : Set ℝ := dyadicCellOf n (dyadicLevel n t)

example (n : ℕ) (t : ℝ) : dyadicCell n t =
    Set.Ico ((dyadicLevel n t : ℝ) / (2 : ℝ) ^ n) ((dyadicLevel n t + 1 : ℝ) / (2 : ℝ) ^ n) := rfl

lemma mem_dyadicCellOf_iff (n : ℕ) (j : ℤ) (t : ℝ) :
    t ∈ dyadicCellOf n j ↔ dyadicLevel n t = j := by
  unfold dyadicCellOf dyadicLevel
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  rw [Set.mem_Ico, Int.floor_eq_iff, div_le_iff₀ hpos, lt_div_iff₀ hpos]

lemma mem_dyadicCell_iff (n : ℕ) (s t : ℝ) :
    t ∈ dyadicCell n s ↔ dyadicLevel n t = dyadicLevel n s :=
  mem_dyadicCellOf_iff n _ t

lemma dyadicCell_eq_of_level_eq {n : ℕ} {s t : ℝ} (h : dyadicLevel n s = dyadicLevel n t) :
    dyadicCell n s = dyadicCell n t := by
  unfold dyadicCell; rw [h]

lemma measurableSet_dyadicCellOf (n : ℕ) (j : ℤ) : MeasurableSet (dyadicCellOf n j) :=
  measurableSet_Ico

lemma measurableSet_dyadicCell (n : ℕ) (t : ℝ) : MeasurableSet (dyadicCell n t) :=
  measurableSet_Ico

lemma preimage_singleton_eq_dyadicCellOf (n : ℕ) (j : ℤ) :
    dyadicLevel n ⁻¹' {j} = dyadicCellOf n j := by
  ext t; simp [mem_dyadicCellOf_iff]

lemma dyadicCellOf_pairwise_disjoint (n : ℕ) :
    Pairwise (Function.onFun Disjoint (dyadicCellOf n)) := by
  intro i j hij
  change Disjoint (dyadicCellOf n i) (dyadicCellOf n j)
  rw [Set.disjoint_left]
  intro t hi hj
  rw [mem_dyadicCellOf_iff] at hi hj
  exact hij (hi.symm.trans hj)

def cellAvgOf (μ : Measure ℝ) (g : ℝ → ℝ) (n : ℕ) (j : ℤ) : ℝ :=
  if μ (dyadicCellOf n j) = 0 then 0
  else (∫ s in dyadicCellOf n j, g s ∂μ) / (μ (dyadicCellOf n j)).toReal

def cellAvg (μ : Measure ℝ) (g : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  cellAvgOf μ g n (dyadicLevel n t)

example (μ : Measure ℝ) (g : ℝ → ℝ) (n : ℕ) (t : ℝ) : cellAvg μ g n t =
    if μ (dyadicCell n t) = 0 then 0
    else (∫ s in dyadicCell n t, g s ∂μ) / (μ (dyadicCell n t)).toReal := rfl

lemma cellAvg_const_on_cell (μ : Measure ℝ) (g : ℝ → ℝ) (n : ℕ) (j : ℤ) {t : ℝ}
    (ht : t ∈ dyadicCellOf n j) : cellAvg μ g n t = cellAvgOf μ g n j := by
  unfold cellAvg; rw [(mem_dyadicCellOf_iff n j t).mp ht]

lemma abs_cellAvgOf_le (μ : Measure ℝ) [IsFiniteMeasure μ] (g : ℝ → ℝ) (C : ℝ)
    (hC : ∀ t, |g t| ≤ C) (n : ℕ) (j : ℤ) : |cellAvgOf μ g n j| ≤ C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  unfold cellAvgOf
  split_ifs with h
  · simpa using hC0
  · have hpos : 0 < (μ (dyadicCellOf n j)).toReal := ENNReal.toReal_pos h (measure_ne_top _ _)
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := dyadicCellOf n j) (f := g)
      (C := C) (measure_lt_top _ _) (fun x _ => by simpa [Real.norm_eq_abs] using hC x)
    rwa [Real.norm_eq_abs, measureReal_def] at this

lemma abs_cellAvg_le (μ : Measure ℝ) [IsFiniteMeasure μ] (g : ℝ → ℝ) (C : ℝ)
    (hC : ∀ t, |g t| ≤ C) (n : ℕ) (t : ℝ) : |cellAvg μ g n t| ≤ C :=
  abs_cellAvgOf_le μ g C hC n _

lemma measurable_cellAvg (μ : Measure ℝ) (g : ℝ → ℝ) (n : ℕ) :
    Measurable[dyadicSigma n] (cellAvg μ g n) :=
  (measurable_from_top (f := cellAvgOf μ g n)).comp (comap_measurable (dyadicLevel n))

lemma aestronglyMeasurable_cellAvg (μ : Measure ℝ) (g : ℝ → ℝ) (n : ℕ) :
    AEStronglyMeasurable[dyadicSigma n] (cellAvg μ g n) μ :=
  (measurable_cellAvg μ g n).stronglyMeasurable.aestronglyMeasurable

lemma integrable_cellAvg (μ : Measure ℝ) [IsFiniteMeasure μ] (g : ℝ → ℝ) (C : ℝ)
    (hC : ∀ t, |g t| ≤ C) (n : ℕ) : Integrable (cellAvg μ g n) μ :=
  Integrable.of_bound
    ((measurable_cellAvg μ g n).mono (dyadicSigma_le n) le_rfl).aestronglyMeasurable C
    (Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using abs_cellAvg_le μ g C hC n t)

lemma setIntegral_cellAvg_dyadicCellOf (μ : Measure ℝ) [IsFiniteMeasure μ] (g : ℝ → ℝ)
    (n : ℕ) (j : ℤ) :
    ∫ t in dyadicCellOf n j, cellAvg μ g n t ∂μ = ∫ t in dyadicCellOf n j, g t ∂μ := by
  rw [setIntegral_congr_fun (measurableSet_dyadicCellOf n j)
    (fun t ht => cellAvg_const_on_cell μ g n j ht), setIntegral_const]
  unfold cellAvgOf
  split_ifs with h
  · rw [setIntegral_measure_zero _ h]; simp
  · have hne : (μ (dyadicCellOf n j)).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨h, measure_ne_top _ _⟩
    rw [measureReal_def, smul_eq_mul]
    field_simp

lemma setIntegral_cellAvg_eq (μ : Measure ℝ) [IsFiniteMeasure μ] (g : ℝ → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : ∀ t, |g t| ≤ C) (n : ℕ) (s : Set ℝ)
    (hs : MeasurableSet[dyadicSigma n] s) :
    ∫ t in s, cellAvg μ g n t ∂μ = ∫ t in s, g t ∂μ := by
  obtain ⟨J, -, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  have hJ : dyadicLevel n ⁻¹' J = ⋃ j : J, dyadicCellOf n j := by
    ext t
    simp only [Set.mem_preimage, Set.mem_iUnion, mem_dyadicCellOf_iff]
    constructor
    · intro h; exact ⟨⟨_, h⟩, rfl⟩
    · rintro ⟨⟨j, hj⟩, h⟩; rw [h]; exact hj
  have hgi : Integrable g μ :=
    Integrable.of_bound hg.aestronglyMeasurable C
      (Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using hC t)
  have hdisj : Pairwise (Function.onFun Disjoint (fun j : J => dyadicCellOf n j)) :=
    fun i j hij => dyadicCellOf_pairwise_disjoint n (fun h => hij (Subtype.ext h))
  rw [hJ, integral_iUnion (s := fun j : J => dyadicCellOf n j)
        (fun j => measurableSet_dyadicCellOf n j) hdisj
        (integrable_cellAvg μ g C hC n).integrableOn,
      integral_iUnion (s := fun j : J => dyadicCellOf n j)
        (fun j => measurableSet_dyadicCellOf n j) hdisj hgi.integrableOn]
  exact tsum_congr fun j => setIntegral_cellAvg_dyadicCellOf μ g n j

theorem cellAvg_ae_eq_condExp (μ : Measure ℝ) [IsFiniteMeasure μ]
    (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ t, |g t| ≤ C) (n : ℕ) :
    cellAvg μ g n =ᵐ[μ] μ[g | dyadicFiltration n] := by
  have hgi : Integrable g μ :=
    Integrable.of_bound hg.aestronglyMeasurable C
      (Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using hC t)
  exact ae_eq_condExp_of_forall_setIntegral_eq (dyadicFiltration.le n) hgi
    (fun s _ _ => (integrable_cellAvg μ g C hC n).integrableOn)
    (fun s hs _ => setIntegral_cellAvg_eq μ g hg C hC n s hs)
    (aestronglyMeasurable_cellAvg μ g n)

def dyadicCondExpC (μ : Measure ℝ) (g : ℝ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  ((μ[fun s => (g s).re | dyadicFiltration n]) t : ℂ)
    + Complex.I * ((μ[fun s => (g s).im | dyadicFiltration n]) t : ℂ)

def cellAvgC (μ : Measure ℝ) (g : ℝ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  (cellAvg μ (fun s => (g s).re) n t : ℂ) + Complex.I * (cellAvg μ (fun s => (g s).im) n t : ℂ)

lemma norm_sq_re_add_I_im_sub (a b : ℝ) (z : ℂ) :
    ‖(a : ℂ) + Complex.I * (b : ℂ) - z‖ ^ 2 = (a - z.re) ^ 2 + (b - z.im) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

theorem dyadicCondExpC_tendsto_sq (μ : Measure ℝ) [IsFiniteMeasure μ]
    (g : ℝ → ℂ) (hg : Measurable g) (C : ℝ) (hC : ∀ t, ‖g t‖ ≤ C) :
    Tendsto (fun n => ∫ t, ‖dyadicCondExpC μ g n t - g t‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hre : Measurable fun s => (g s).re := Complex.measurable_re.comp hg
  have him : Measurable fun s => (g s).im := Complex.measurable_im.comp hg
  have hCre : ∀ t, |(g t).re| ≤ C := fun t => (Complex.abs_re_le_norm _).trans (hC t)
  have hCim : ∀ t, |(g t).im| ≤ C := fun t => (Complex.abs_im_le_norm _).trans (hC t)
  have h1 := condExp_dyadic_tendsto_sq μ _ hre C hCre
  have h2 := condExp_dyadic_tendsto_sq μ _ him C hCim
  have key : ∀ n, (∫ t, ‖dyadicCondExpC μ g n t - g t‖ ^ 2 ∂μ) =
      (∫ t, (μ[fun s => (g s).re | dyadicFiltration n] t - (g t).re) ^ 2 ∂μ)
        + ∫ t, (μ[fun s => (g s).im | dyadicFiltration n] t - (g t).im) ^ 2 ∂μ := by
    intro n
    rw [← integral_add (integrable_condExp_dyadic_sub_sq μ _ hre C hCre n)
      (integrable_condExp_dyadic_sub_sq μ _ him C hCim n)]
    exact integral_congr_ae (Eventually.of_forall fun t => norm_sq_re_add_I_im_sub _ _ _)
  have h := h1.add h2
  rw [add_zero] at h
  exact h.congr fun n => (key n).symm

theorem cellAvgC_tendsto_sq (μ : Measure ℝ) [IsFiniteMeasure μ]
    (g : ℝ → ℂ) (hg : Measurable g) (C : ℝ) (hC : ∀ t, ‖g t‖ ≤ C) :
    Tendsto (fun n => ∫ t, ‖cellAvgC μ g n t - g t‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hre : Measurable fun s => (g s).re := Complex.measurable_re.comp hg
  have him : Measurable fun s => (g s).im := Complex.measurable_im.comp hg
  have hCre : ∀ t, |(g t).re| ≤ C := fun t => (Complex.abs_re_le_norm _).trans (hC t)
  have hCim : ∀ t, |(g t).im| ≤ C := fun t => (Complex.abs_im_le_norm _).trans (hC t)
  refine (dyadicCondExpC_tendsto_sq μ g hg C hC).congr fun n => ?_
  refine integral_congr_ae ?_
  filter_upwards [cellAvg_ae_eq_condExp μ _ hre C hCre n, cellAvg_ae_eq_condExp μ _ him C hCim n]
    with t h1 h2
  simp only [dyadicCondExpC, cellAvgC, h1, h2]

end Dyadic
end PhysProof

assert_pure_kernel PhysProof.Dyadic.dyadicLevel
assert_pure_kernel PhysProof.Dyadic.measurable_dyadicLevel
assert_pure_kernel PhysProof.Dyadic.dyadicSigma
assert_pure_kernel PhysProof.Dyadic.dyadicLevel_eq_div
assert_pure_kernel PhysProof.Dyadic.dyadicSigma_mono
assert_pure_kernel PhysProof.Dyadic.dyadicSigma_le
assert_pure_kernel PhysProof.Dyadic.dyadicFiltration
assert_pure_kernel PhysProof.Dyadic.measurableSet_dyadicLevel_lt
assert_pure_kernel PhysProof.Dyadic.Iio_eq_iUnion_dyadicLevel_lt
assert_pure_kernel PhysProof.Dyadic.iSup_dyadicSigma
assert_pure_kernel PhysProof.Dyadic.abs_condExp_dyadic_le
assert_pure_kernel PhysProof.Dyadic.aestronglyMeasurable_condExp_dyadic_sub_sq
assert_pure_kernel PhysProof.Dyadic.integrable_condExp_dyadic_sub_sq
assert_pure_kernel PhysProof.Dyadic.condExp_dyadic_tendsto_ae
assert_pure_kernel PhysProof.Dyadic.condExp_dyadic_tendsto_sq
assert_pure_kernel PhysProof.Dyadic.dyadicOffsetPoint
assert_pure_kernel PhysProof.Dyadic.offsetSample
assert_pure_kernel PhysProof.Dyadic.dyadicLevel_zero
assert_pure_kernel PhysProof.Dyadic.dyadicOffsetPoint_zero
assert_pure_kernel PhysProof.Dyadic.dyadicOffsetPoint_half
assert_pure_kernel PhysProof.Dyadic.offsetSample_dirac_zero_not_tendsto_sq
assert_pure_kernel PhysProof.Dyadic.midpointSample_dirac_zero_not_tendsto_sq
assert_pure_kernel PhysProof.Dyadic.dyadicCellOf
assert_pure_kernel PhysProof.Dyadic.dyadicCell
assert_pure_kernel PhysProof.Dyadic.mem_dyadicCellOf_iff
assert_pure_kernel PhysProof.Dyadic.mem_dyadicCell_iff
assert_pure_kernel PhysProof.Dyadic.dyadicCell_eq_of_level_eq
assert_pure_kernel PhysProof.Dyadic.measurableSet_dyadicCellOf
assert_pure_kernel PhysProof.Dyadic.measurableSet_dyadicCell
assert_pure_kernel PhysProof.Dyadic.preimage_singleton_eq_dyadicCellOf
assert_pure_kernel PhysProof.Dyadic.dyadicCellOf_pairwise_disjoint
assert_pure_kernel PhysProof.Dyadic.cellAvgOf
assert_pure_kernel PhysProof.Dyadic.cellAvg
assert_pure_kernel PhysProof.Dyadic.cellAvg_const_on_cell
assert_pure_kernel PhysProof.Dyadic.abs_cellAvgOf_le
assert_pure_kernel PhysProof.Dyadic.abs_cellAvg_le
assert_pure_kernel PhysProof.Dyadic.measurable_cellAvg
assert_pure_kernel PhysProof.Dyadic.aestronglyMeasurable_cellAvg
assert_pure_kernel PhysProof.Dyadic.integrable_cellAvg
assert_pure_kernel PhysProof.Dyadic.setIntegral_cellAvg_dyadicCellOf
assert_pure_kernel PhysProof.Dyadic.setIntegral_cellAvg_eq
assert_pure_kernel PhysProof.Dyadic.cellAvg_ae_eq_condExp
assert_pure_kernel PhysProof.Dyadic.dyadicCondExpC
assert_pure_kernel PhysProof.Dyadic.cellAvgC
assert_pure_kernel PhysProof.Dyadic.norm_sq_re_add_I_im_sub
assert_pure_kernel PhysProof.Dyadic.dyadicCondExpC_tendsto_sq
assert_pure_kernel PhysProof.Dyadic.cellAvgC_tendsto_sq

assert_no_sorry PhysProof.Dyadic.iSup_dyadicSigma
assert_no_sorry PhysProof.Dyadic.condExp_dyadic_tendsto_ae
assert_no_sorry PhysProof.Dyadic.condExp_dyadic_tendsto_sq
assert_no_sorry PhysProof.Dyadic.offsetSample_dirac_zero_not_tendsto_sq
assert_no_sorry PhysProof.Dyadic.midpointSample_dirac_zero_not_tendsto_sq
assert_no_sorry PhysProof.Dyadic.cellAvg_ae_eq_condExp
assert_no_sorry PhysProof.Dyadic.dyadicCondExpC_tendsto_sq
assert_no_sorry PhysProof.Dyadic.cellAvgC_tendsto_sq
assert_no_sorry PhysProof.Dyadic.Iio_eq_iUnion_dyadicLevel_lt
assert_no_sorry PhysProof.Dyadic.setIntegral_cellAvg_eq
assert_no_sorry PhysProof.Dyadic.setIntegral_cellAvg_dyadicCellOf
assert_no_sorry PhysProof.Dyadic.dyadicSigma_mono
assert_no_sorry PhysProof.Dyadic.dyadicSigma_le
