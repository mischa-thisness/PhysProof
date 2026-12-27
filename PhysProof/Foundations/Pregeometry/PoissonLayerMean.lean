import PhysProof.Foundations.Pregeometry.PoissonSpatial
import PhysProof.Foundations.Pregeometry.BenincasaDowkerTwoDimensionalIntegrals
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Exact mean of layer sums over a Poisson sample of any finite measure: `E Σ φ(y)·1{k points in I(y)} = ∫ φ (μI)ᵏ/k! e^{-μI} dμ`, used in Minkowski space of any dimension with any density. A finite-density mean formula, no continuum limit. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PhysProof.Pregeometry.PoissonLayerMean

open BenincasaDowkerTwoDimensionalIntegrals

variable {X : Type*}

def intervalCount (I : X → Set X) {n : ℕ} (x : Fin n → X) (i : Fin n) : ℕ :=
  ∑ j : Fin n, if j = i then 0 else (I (x i)).indicator (fun _ => (1 : ℕ)) (x j)

def layerTerm (I : X → Set X) (φ : X → ℝ) (k : ℕ) {n : ℕ} (i : Fin n) (x : Fin n → X) : ℝ :=
  if intervalCount I x i = k then φ (x i) else 0

def fixedLayerSum (I : X → Set X) (φ : X → ℝ) (k n : ℕ) (x : Fin n → X) : ℝ :=
  ∑ i : Fin n, layerTerm I φ k i x

def layerSum (I : X → Set X) (φ : X → ℝ) (k : ℕ) (ω : ℕ × (ℕ → X)) : ℝ :=
  fixedLayerSum I φ k ω.1 (fun i => ω.2 i)

theorem intervalCount_eq_card (I : X → Set X) {n : ℕ} (x : Fin n → X) (i : Fin n)
    [DecidablePred fun j : Fin n => j ≠ i ∧ x j ∈ I (x i)] :
    intervalCount I x i =
      (Finset.univ.filter (fun j : Fin n => j ≠ i ∧ x j ∈ I (x i))).card := by
  classical
  rw [Finset.card_filter, intervalCount]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · simp [hj]
  · by_cases hm : x j ∈ I (x i) <;> simp [hj, hm]

theorem norm_layerTerm_le (I : X → Set X) (φ : X → ℝ) (k : ℕ) {n : ℕ} (i : Fin n)
    (x : Fin n → X) : ‖layerTerm I φ k i x‖ ≤ ‖φ (x i)‖ := by
  unfold layerTerm
  split_ifs
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

variable [MeasurableSpace X]

theorem measurable_intervalCount {I : X → Set X}
    (hI : MeasurableSet {p : X × X | p.2 ∈ I p.1}) {n : ℕ} (i : Fin n) :
    Measurable (fun x : Fin n → X => intervalCount I x i) := by
  classical
  unfold intervalCount
  refine Finset.measurable_sum _ fun j _ => ?_
  by_cases hj : j = i
  · simp only [hj, ↓reduceIte]
    exact measurable_const
  · simp only [hj, ↓reduceIte]
    have hset : MeasurableSet {x : Fin n → X | x j ∈ I (x i)} :=
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j) :
        Measurable fun x : Fin n → X => (x i, x j)) hI
    have heq : (fun x : Fin n → X => (I (x i)).indicator (fun _ => (1 : ℕ)) (x j)) =
        {x : Fin n → X | x j ∈ I (x i)}.indicator (fun _ => (1 : ℕ)) := by
      funext x
      by_cases hx : x j ∈ I (x i)
      · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ {x : Fin n → X | x j ∈ I (x i)} from hx)]
      · rw [indicator_of_notMem hx,
          indicator_of_notMem (show x ∉ {x : Fin n → X | x j ∈ I (x i)} from hx)]
    rw [heq]
    exact measurable_const.indicator hset

theorem measurable_layerTerm {I : X → Set X}
    (hI : MeasurableSet {p : X × X | p.2 ∈ I p.1}) {φ : X → ℝ} (hφ : Measurable φ) (k : ℕ)
    {n : ℕ} (i : Fin n) : Measurable (layerTerm I φ k i) :=
  Measurable.ite (measurable_intervalCount hI i (measurableSet_singleton k))
    (hφ.comp (measurable_pi_apply i)) measurable_const

theorem measurable_fixedLayerSum {I : X → Set X}
    (hI : MeasurableSet {p : X × X | p.2 ∈ I p.1}) {φ : X → ℝ} (hφ : Measurable φ) (k n : ℕ) :
    Measurable (fixedLayerSum I φ k n) :=
  Finset.measurable_sum _ fun i _ => measurable_layerTerm hI hφ k i

theorem measurable_layerSum {I : X → Set X}
    (hI : MeasurableSet {p : X × X | p.2 ∈ I p.1}) {φ : X → ℝ} (hφ : Measurable φ) (k : ℕ) :
    Measurable (layerSum I φ k) := by
  refine measurable_from_prod_countable_right fun n => ?_
  exact (measurable_fixedLayerSum hI hφ k n).comp
    (Measurable.of_eval fun i => measurable_pi_apply i.val)

theorem prefix_preserving (P : Measure X) [IsProbabilityMeasure P] (n : ℕ) :
    MeasurePreserving (fun (x : ℕ → X) (i : Fin n) => x i) (PoissonSpatial.placementLaw P)
      (Measure.pi fun _ : Fin n => P) where
  measurable := Measurable.of_eval fun i => measurable_pi_apply i.val
  map_eq := by
    have hi := iIndepFun.precomp (g := (Fin.val : Fin n → ℕ)) Fin.val_injective
      (PoissonSpatial.positions_independent P)
    have he := (iIndepFun_iff_map_fun_eq_pi_map
      (fun i : Fin n => (measurable_pi_apply i.val).aemeasurable)).mp hi
    simpa only [PoissonSpatial.placementLaw, Measure.infinitePi_map_eval] using! he

theorem binomial_count_real (P : Measure X) [IsProbabilityMeasure P] (m k : ℕ) {B : Set X}
    (hB : MeasurableSet B) :
    (Measure.pi fun _ : Fin m => P).real
      {z : Fin m → X | ∑ l : Fin m, B.indicator (fun _ => (1 : ℕ)) (z l) = k} =
    binomWeight m k (P.real B) := by
  classical
  let E : Finset (Fin m) → Set (Fin m → X) := fun T =>
    Set.univ.pi (fun l => if l ∈ T then B else Bᶜ)
  have hE_meas : ∀ T : Finset (Fin m), MeasurableSet (E T) := fun T =>
    MeasurableSet.univ_pi fun l => by
      by_cases hl : l ∈ T
      · simp [hl, hB]
      · simp [hl, hB.compl]
  have hsum : ∀ z : Fin m → X, ∑ l : Fin m, B.indicator (fun _ => (1 : ℕ)) (z l) =
      (Finset.univ.filter (fun l : Fin m => z l ∈ B)).card := by
    intro z
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun l _ => by
      by_cases hl : z l ∈ B <;> simp [hl]
  have hE_eq :
      {z : Fin m → X | ∑ l : Fin m, B.indicator (fun _ => (1 : ℕ)) (z l) = k} =
      ⋃ T ∈ (Finset.univ : Finset (Fin m)).powersetCard k, E T := by
    ext z
    simp only [hsum, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, E, Set.mem_univ_pi]
    constructor
    · intro hcard
      refine ⟨Finset.univ.filter (fun l : Fin m => z l ∈ B), hcard, fun l => ?_⟩
      by_cases hl : z l ∈ B <;> simp [hl]
    · rintro ⟨T, hTcard, hzT⟩
      have hf : Finset.univ.filter (fun l : Fin m => z l ∈ B) = T := by
        ext l
        have hl := hzT l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hmem : l ∈ T
        · rw [ite_eq_left hmem] at hl
          exact ⟨fun _ => hmem, fun _ => hl⟩
        · rw [ite_eq_right hmem] at hl
          exact ⟨fun h => (hl h).elim, fun h => (hmem h).elim⟩
      rw [hf, hTcard]
  have hdisj : Set.PairwiseDisjoint
      (((Finset.univ : Finset (Fin m)).powersetCard k : Finset (Finset (Fin m))) :
        Set (Finset (Fin m))) E := by
    intro T₁ _ T₂ _ hne
    change Disjoint (E T₁) (E T₂)
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    apply hne
    ext l
    have h1 := hz₁ l (Set.mem_univ l)
    have h2 := hz₂ l (Set.mem_univ l)
    dsimp only at h1 h2
    by_cases hl₁ : l ∈ T₁
    · rw [ite_eq_left hl₁] at h1
      by_cases hl₂ : l ∈ T₂
      · exact ⟨fun _ => hl₂, fun _ => hl₁⟩
      · rw [ite_eq_right hl₂] at h2
        exact (h2 h1).elim
    · rw [ite_eq_right hl₁] at h1
      by_cases hl₂ : l ∈ T₂
      · rw [ite_eq_left hl₂] at h2
        exact (h1 h2).elim
      · exact ⟨fun h => (hl₁ h).elim, fun h => (hl₂ h).elim⟩
  have hE_prob : ∀ T ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
      (Measure.pi fun _ : Fin m => P).real (E T) =
        (P.real B) ^ k * (1 - P.real B) ^ (m - k) := by
    intro T hT
    have hTcard : T.card = k := (Finset.mem_powersetCard.mp hT).2
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    have hfactor : ∀ l : Fin m,
        (P (if l ∈ T then B else Bᶜ)).toReal =
          if l ∈ T then P.real B else 1 - P.real B := by
      intro l
      by_cases hl : l ∈ T
      · simp [hl, measureReal_def]
      · simp only [hl, ↓reduceIte]
        rw [← measureReal_def, measureReal_compl hB, probReal_univ]
    simp_rw [hfactor]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h1 : (Finset.univ.filter (fun l : Fin m => l ∈ T)).card = k := by simpa using hTcard
    have h2 : (Finset.univ.filter (fun l : Fin m => l ∉ T)).card = m - k := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun l => l ∈ T)
      rw [h1, Finset.card_univ, Fintype.card_fin] at htot
      omega
    rw [h1, h2]
  rw [hE_eq, measureReal_biUnion_finset hdisj (fun T _ => hE_meas T)]
  rw [Finset.sum_congr rfl hE_prob, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold binomWeight
  by_cases hkm : k ≤ m
  · rw [ite_eq_left hkm]; ring
  · rw [ite_eq_right hkm, Nat.choose_eq_zero_of_lt (not_le.mp hkm)]; simp

theorem integrable_layerTerm {I : X → Set X}
    (hI : MeasurableSet {p : X × X | p.2 ∈ I p.1}) {φ : X → ℝ} (hφ : Measurable φ)
    (P : Measure X) [IsProbabilityMeasure P] (hint : Integrable φ P) (k : ℕ) {n : ℕ}
    (i : Fin n) : Integrable (layerTerm I φ k i) (Measure.pi fun _ : Fin n => P) := by
  have hdom : Integrable (fun x : Fin n → X => ‖φ (x i)‖) (Measure.pi fun _ : Fin n => P) :=
    ((measurePreserving_eval (fun _ : Fin n => P) i).integrable_comp_of_integrable hint).norm
  exact hdom.mono' (measurable_layerTerm hI hφ k i).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => norm_layerTerm_le I φ k i x)

theorem expected_layerTerm {I : X → Set X}
    (hI : MeasurableSet {p : X × X | p.2 ∈ I p.1}) {φ : X → ℝ} (hφ : Measurable φ)
    (P : Measure X) [IsProbabilityMeasure P] (hint : Integrable φ P) (k m : ℕ)
    (i : Fin (m + 1)) :
    (∫ x, layerTerm I φ k i x ∂Measure.pi fun _ : Fin (m + 1) => P) =
      ∫ y, φ y * binomWeight m k (P.real (I y)) ∂P := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => X) i
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (m + 1) => P)
      (P.prod (Measure.pi fun _ : Fin m => P)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => P) i
  let g : X × (Fin m → X) → ℝ := fun pz =>
    if ∑ l : Fin m, (I pz.1).indicator (fun _ => (1 : ℕ)) (pz.2 l) = k then φ pz.1 else 0
  have hcomp : ∀ x : Fin (m + 1) → X, layerTerm I φ k i x = g (e x) := by
    intro x
    have h1 : (e x).1 = x i := rfl
    have h2 : ∀ l, (e x).2 l = x (i.succAbove l) := fun l => rfl
    have hcount : intervalCount I x i =
        ∑ l : Fin m, (I (x i)).indicator (fun _ => (1 : ℕ)) (x (i.succAbove l)) := by
      unfold intervalCount
      rw [Fin.sum_univ_succAbove _ i]
      simp only [↓reduceIte, zero_add, Fin.succAbove_ne]
    simp only [g, layerTerm, h1, h2, hcount]
  have hg_int : Integrable g (P.prod (Measure.pi fun _ : Fin m => P)) := by
    have h := integrable_layerTerm hI hφ P hint k i
    rw [show layerTerm I φ k i = g ∘ e from funext hcomp] at h
    exact (hmp.integrable_comp_emb e.measurableEmbedding).1 h
  simp_rw [hcomp]
  rw [hmp.integral_comp' g, integral_prod _ hg_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have hB : MeasurableSet (I y) :=
    (measurable_const.prodMk measurable_id : Measurable fun z : X => (y, z)) hI
  have hset : MeasurableSet
      {z : Fin m → X | ∑ l : Fin m, (I y).indicator (fun _ => (1 : ℕ)) (z l) = k} :=
    (Finset.measurable_sum _ fun l _ =>
      (measurable_const.indicator hB).comp (measurable_pi_apply l)) (measurableSet_singleton k)
  have hval : ∀ z : Fin m → X, g (y, z) =
      {z : Fin m → X | ∑ l : Fin m, (I y).indicator (fun _ => (1 : ℕ)) (z l) = k}.indicator
        (fun _ => φ y) z := by
    intro z
    simp only [g, Set.indicator_apply, Set.mem_ofPred_eq]
  simp_rw [hval]
  rw [integral_indicator_const _ hset, smul_eq_mul, binomial_count_real P m k hB, mul_comm]

theorem expected_fixedLayerSum_succ {I : X → Set X}
    (hI : MeasurableSet {p : X × X | p.2 ∈ I p.1}) {φ : X → ℝ} (hφ : Measurable φ)
    (P : Measure X) [IsProbabilityMeasure P] (hint : Integrable φ P) (k m : ℕ) :
    (∫ x, fixedLayerSum I φ k (m + 1) x ∂Measure.pi fun _ : Fin (m + 1) => P) =
      ((m + 1 : ℕ) : ℝ) * ∫ y, φ y * binomWeight m k (P.real (I y)) ∂P := by
  unfold fixedLayerSum
  rw [integral_finsetSum _ (fun i _ => integrable_layerTerm hI hφ P hint k i)]
  simp_rw [expected_layerTerm hI hφ P hint k m]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem integrable_fixedLayerSum {I : X → Set X}
    (hI : MeasurableSet {p : X × X | p.2 ∈ I p.1}) {φ : X → ℝ} (hφ : Measurable φ)
    (P : Measure X) [IsProbabilityMeasure P] (hint : Integrable φ P) (k n : ℕ) :
    Integrable (fixedLayerSum I φ k n) (Measure.pi fun _ : Fin n => P) :=
  integrable_finsetSum _ fun i _ => integrable_layerTerm hI hφ P hint k i

theorem integral_norm_fixedLayerSum_le {I : X → Set X}
    (hI : MeasurableSet {p : X × X | p.2 ∈ I p.1}) {φ : X → ℝ} (hφ : Measurable φ)
    (P : Measure X) [IsProbabilityMeasure P] (hint : Integrable φ P) (k n : ℕ) :
    (∫ x, ‖fixedLayerSum I φ k n x‖ ∂Measure.pi fun _ : Fin n => P) ≤
      (n : ℝ) * ∫ y, ‖φ y‖ ∂P := by
  have hterm : ∀ i : Fin n, Integrable (fun x : Fin n → X => ‖φ (x i)‖)
      (Measure.pi fun _ : Fin n => P) := fun i =>
    ((measurePreserving_eval (fun _ : Fin n => P) i).integrable_comp_of_integrable hint).norm
  have hval : ∀ i : Fin n, (∫ x : Fin n → X, ‖φ (x i)‖ ∂Measure.pi fun _ : Fin n => P) =
      ∫ y, ‖φ y‖ ∂P := by
    intro i
    have hmp := measurePreserving_eval (fun _ : Fin n => P) i
    have h := integral_map (μ := Measure.pi fun _ : Fin n => P) hmp.measurable.aemeasurable
      (f := fun y => ‖φ y‖) hφ.norm.aestronglyMeasurable
    rw [hmp.map_eq] at h
    exact h.symm
  calc
    (∫ x, ‖fixedLayerSum I φ k n x‖ ∂Measure.pi fun _ : Fin n => P)
        ≤ ∫ x, ∑ i : Fin n, ‖φ (x i)‖ ∂Measure.pi fun _ : Fin n => P := by
          refine integral_mono (integrable_fixedLayerSum hI hφ P hint k n).norm
            (integrable_finsetSum _ fun i _ => hterm i) fun x => ?_
          exact (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun i _ => norm_layerTerm_le I φ k i x)
    _ = (n : ℝ) * ∫ y, ‖φ y‖ ∂P := by
          rw [integral_finsetSum _ fun i _ => hterm i]
          simp_rw [hval]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem integrable_layerSum {I : X → Set X}
    (hI : MeasurableSet {p : X × X | p.2 ∈ I p.1}) {φ : X → ℝ} (hφ : Measurable φ)
    (r : ℝ≥0) (P : Measure X) [IsProbabilityMeasure P] (hint : Integrable φ P) (k : ℕ) :
    Integrable (layerSum I φ k) (PoissonSpatial.spatialLaw r P) := by
  have hmeas := measurable_layerSum hI hφ k
  rw [PoissonSpatial.spatialLaw, integrable_prod_iff hmeas.aestronglyMeasurable]
  constructor
  · refine Filter.Eventually.of_forall fun n => ?_
    exact (prefix_preserving P n).integrable_comp_of_integrable
      (integrable_fixedLayerSum hI hφ P hint k n)
  · refine ((PoissonCount.integrable_count r).mul_const (∫ y, ‖φ y‖ ∂P)).mono'
      (measurable_of_countable _).aestronglyMeasurable (Filter.Eventually.of_forall fun n => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hmp := prefix_preserving P n
    have h := integral_map (μ := PoissonSpatial.placementLaw P) hmp.measurable.aemeasurable
      (f := fun x => ‖fixedLayerSum I φ k n x‖)
      (measurable_fixedLayerSum hI hφ k n).norm.aestronglyMeasurable
    rw [hmp.map_eq] at h
    exact h.symm.le.trans (integral_norm_fixedLayerSum_le hI hφ P hint k n)

theorem expected_layerSum_slice {I : X → Set X}
    (hI : MeasurableSet {p : X × X | p.2 ∈ I p.1}) {φ : X → ℝ} (hφ : Measurable φ)
    (P : Measure X) [IsProbabilityMeasure P] (k n : ℕ) :
    (∫ x, layerSum I φ k (n, x) ∂PoissonSpatial.placementLaw P) =
      ∫ x, fixedLayerSum I φ k n x ∂Measure.pi fun _ : Fin n => P := by
  have hmp := prefix_preserving P n
  have h := integral_map (μ := PoissonSpatial.placementLaw P) hmp.measurable.aemeasurable
    (measurable_fixedLayerSum hI hφ k n).aestronglyMeasurable
  rw [hmp.map_eq] at h
  exact h.symm

theorem hasSum_poisson_succ_binomWeight (r : ℝ≥0) (k : ℕ) (a : ℝ) :
    HasSum (fun m : ℕ =>
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        (((m + 1 : ℕ) : ℝ) * binomWeight m k a))
      ((r : ℝ) * (((r : ℝ) * a) ^ k / (k.factorial : ℝ) * Real.exp (-((r : ℝ) * a)))) := by
  let f : ℕ → ℝ := fun m =>
    (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
      (((m + 1 : ℕ) : ℝ) * binomWeight m k a)
  change HasSum f _
  rw [← hasSum_nat_add_iff' k]
  have hzero : ∑ i ∈ Finset.range k, f i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hlt : ¬ k ≤ i := not_le.mpr (Finset.mem_range.mp hi)
    simp [f, binomWeight, hlt]
  rw [hzero, sub_zero]
  have hexp : HasSum (fun j : ℕ => ((r : ℝ) * (1 - a)) ^ j / (j.factorial : ℝ))
      (Real.exp ((r : ℝ) * (1 - a))) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * (1 - a))
  have hscaled := hexp.mul_left
    ((r : ℝ) * Real.exp (-(r : ℝ)) * (((r : ℝ) * a) ^ k / (k.factorial : ℝ)))
  have htarget : (r : ℝ) * Real.exp (-(r : ℝ)) * (((r : ℝ) * a) ^ k / (k.factorial : ℝ)) *
      Real.exp ((r : ℝ) * (1 - a)) =
      (r : ℝ) * (((r : ℝ) * a) ^ k / (k.factorial : ℝ) * Real.exp (-((r : ℝ) * a))) := by
    have hexp_mul : Real.exp (-(r : ℝ)) * Real.exp ((r : ℝ) * (1 - a)) =
        Real.exp (-((r : ℝ) * a)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      (r : ℝ) * Real.exp (-(r : ℝ)) * (((r : ℝ) * a) ^ k / (k.factorial : ℝ)) *
          Real.exp ((r : ℝ) * (1 - a))
          = (r : ℝ) * (((r : ℝ) * a) ^ k / (k.factorial : ℝ) *
              (Real.exp (-(r : ℝ)) * Real.exp ((r : ℝ) * (1 - a)))) := by ring
      _ = (r : ℝ) * (((r : ℝ) * a) ^ k / (k.factorial : ℝ) * Real.exp (-((r : ℝ) * a))) := by
            rw [hexp_mul]
  rw [htarget] at hscaled
  refine hscaled.congr_fun fun j => ?_
  dsimp [f, binomWeight]
  have hle : k ≤ j + k := Nat.le_add_left k j
  rw [ite_eq_left hle, Nat.add_sub_cancel]
  have hfact : ((j + k + 1).factorial : ℝ) =
      ((j + k + 1 : ℕ) : ℝ) * ((j + k).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hchoose : (Nat.choose (j + k) k : ℝ) * (k.factorial : ℝ) * (j.factorial : ℝ) =
      ((j + k).factorial : ℝ) := by
    have hnat : Nat.choose (j + k) k * k.factorial * j.factorial = (j + k).factorial := by
      simpa [Nat.add_sub_cancel] using Nat.choose_mul_factorial_mul_factorial hle
    exact_mod_cast hnat
  have hne1 : ((j + k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hnek : (k.factorial : ℝ) ≠ 0 := by positivity
  have hnej : (j.factorial : ℝ) ≠ 0 := by positivity
  have hnejk : ((j + k).factorial : ℝ) ≠ 0 := by positivity
  have hchoose_eq : (Nat.choose (j + k) k : ℝ) =
      ((j + k).factorial : ℝ) / ((k.factorial : ℝ) * (j.factorial : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero hnek hnej)]; linarith [hchoose]
  rw [hfact, hchoose_eq]
  have hpow : (r : ℝ) ^ (j + k + 1) = (r : ℝ) * (r : ℝ) ^ k * (r : ℝ) ^ j := by
    calc
      (r : ℝ) ^ (j + k + 1) = (r : ℝ) ^ (1 + k + j) := by congr 1; omega
      _ = (r : ℝ) * (r : ℝ) ^ k * (r : ℝ) ^ j := by rw [pow_add, pow_add, pow_one]
  rw [hpow, mul_pow, mul_pow]
  field_simp [hne1, hnek, hnej, hnejk]

theorem poisson_succ_coefficient (r : ℝ≥0) (m : ℕ) :
    (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) * ((m + 1 : ℕ) : ℝ) =
      (r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ)) :=
  PoissonCount.weighted_mass_succ r m

theorem measurable_interval_real {I : X → Set X}
    (hI : MeasurableSet {p : X × X | p.2 ∈ I p.1}) (P : Measure X) [SFinite P] :
    Measurable (fun y => P.real (I y)) :=
  (measurable_measure_prodMk_left (ν := P) hI).ennreal_toReal

theorem expected_layerSum {I : X → Set X}
    (hI : MeasurableSet {p : X × X | p.2 ∈ I p.1}) {φ : X → ℝ} (hφ : Measurable φ)
    (r : ℝ≥0) (P : Measure X) [IsProbabilityMeasure P] (hint : Integrable φ P) (k : ℕ) :
    (∫ ω, layerSum I φ k ω ∂PoissonSpatial.spatialLaw r P) =
      (r : ℝ) * ∫ y, φ y * (((r : ℝ) * P.real (I y)) ^ k / (k.factorial : ℝ) *
        Real.exp (-((r : ℝ) * P.real (I y)))) ∂P := by
  have hL := integrable_layerSum hI hφ r P hint k
  rw [PoissonSpatial.spatialLaw] at hL ⊢
  rw [integral_prod _ hL]
  have houter := hL.integral_prod_left
  simp_rw [expected_layerSum_slice hI hφ P k] at houter ⊢
  rw [integral_poissonMeasure]
  let c : ℕ → ℝ := fun n => Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)
  have hc0 : ∀ n, 0 ≤ c n := fun n => by
    have hr0 : (0 : ℝ) ≤ r := r.coe_nonneg
    simp only [c]
    positivity
  let g : ℕ → ℝ := fun n =>
    c n * ∫ x, fixedLayerSum I φ k n x ∂Measure.pi fun _ : Fin n => P
  have hg_sum : Summable g := by
    rw [integrable_poissonMeasure_iff] at houter
    refine Summable.of_norm (houter.congr fun n => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hc0 n)]
  have hg0 : g 0 = 0 := by simp [g, fixedLayerSum]
  change (∑' n : ℕ, g n) = _
  rw [hg_sum.tsum_eq_zero_add, hg0, zero_add]
  have hbmeas : ∀ m, Measurable (fun y => binomWeight m k (P.real (I y))) := fun m =>
    (continuous_binomWeight m k).measurable.comp (measurable_interval_real hI P)
  let term : ℕ → X → ℝ := fun m y =>
    φ y * (c (m + 1) * (((m + 1 : ℕ) : ℝ) * binomWeight m k (P.real (I y))))
  have hterm_le : ∀ m y, ‖term m y‖ ≤ ((r : ℝ) * c m) * ‖φ y‖ := by
    intro m y
    have ha0 : 0 ≤ P.real (I y) := measureReal_nonneg
    have ha1 : P.real (I y) ≤ 1 := measureReal_le_one
    have hb0 : 0 ≤ binomWeight m k (P.real (I y)) := binomWeight_nonneg ha0 ha1
    have hb1 : binomWeight m k (P.real (I y)) ≤ 1 := binomWeight_le_one ha0 ha1
    have hcoef : c (m + 1) * ((m + 1 : ℕ) : ℝ) = (r : ℝ) * c m := poisson_succ_coefficient r m
    have hrc : 0 ≤ (r : ℝ) * c m := mul_nonneg r.coe_nonneg (hc0 m)
    have hrw : term m y = φ y * (((r : ℝ) * c m) * binomWeight m k (P.real (I y))) := by
      simp only [term]
      rw [← mul_assoc (c (m + 1)), hcoef]
    rw [hrw, norm_mul, Real.norm_of_nonneg (mul_nonneg hrc hb0), mul_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hrc hb1) (norm_nonneg _)
  have hterm_int : ∀ m, Integrable (term m) P := fun m =>
    (hint.norm.const_mul ((r : ℝ) * c m)).mono'
      (hφ.mul (((hbmeas m).const_mul _).const_mul _)).aestronglyMeasurable
      (Filter.Eventually.of_forall (hterm_le m))
  have hterm_eq : ∀ m, (∫ y, term m y ∂P) = g (m + 1) := by
    intro m
    simp only [g]
    rw [expected_fixedLayerSum_succ hI hφ P hint k m, ← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [term]
    ring
  have hsum_norm : Summable (fun m : ℕ => ∫ y, ‖term m y‖ ∂P) := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _)
      (fun m => ?_) (((hasSum_one_poissonMeasure r).summable.mul_left (r : ℝ)).mul_right
        (∫ y, ‖φ y‖ ∂P))
    rw [← integral_const_mul]
    exact integral_mono (hterm_int m).norm (hint.norm.const_mul _) (hterm_le m)
  have hswap := (hasSum_integral_of_summable_integral_norm hterm_int hsum_norm).tsum_eq
  simp_rw [← hterm_eq]
  rw [hswap, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have hhs := (hasSum_poisson_succ_binomWeight r k (P.real (I y))).mul_left (φ y)
  change (∑' m, term m y) = _
  rw [hhs.tsum_eq]
  ring

theorem integrable_inv_smul {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ] {φ : X → ℝ}
    (hint : Integrable φ μ) : Integrable φ ((μ Set.univ)⁻¹ • μ) :=
  hint.smul_measure (ENNReal.inv_ne_top.2 (NeZero.ne (μ Set.univ)))

theorem integrable_layerSum_finiteVolume {I : X → Set X}
    (hI : MeasurableSet {p : X × X | p.2 ∈ I p.1}) {φ : X → ℝ} (hφ : Measurable φ)
    (density : ℝ≥0) (μ : Measure X) [IsFiniteMeasure μ] [NeZero μ] (hint : Integrable φ μ)
    (k : ℕ) : Integrable (layerSum I φ k) (PoissonSpatial.finiteVolumeLaw density μ) :=
  integrable_layerSum hI hφ _ _ (integrable_inv_smul hint) k

theorem expected_layerSum_finiteVolume {I : X → Set X}
    (hI : MeasurableSet {p : X × X | p.2 ∈ I p.1}) {φ : X → ℝ} (hφ : Measurable φ)
    (density : ℝ≥0) (μ : Measure X) [IsFiniteMeasure μ] [NeZero μ] (hint : Integrable φ μ)
    (k : ℕ) :
    (∫ ω, layerSum I φ k ω ∂PoissonSpatial.finiteVolumeLaw density μ) =
      (density : ℝ) * ∫ y, φ y * (((density : ℝ) * μ.real (I y)) ^ k / (k.factorial : ℝ) *
        Real.exp (-((density : ℝ) * μ.real (I y)))) ∂μ := by
  have hv : μ.real Set.univ ≠ 0 := measureReal_univ_ne_zero
  have hvol : ∀ y, ((density * (μ Set.univ).toNNReal : ℝ≥0) : ℝ) *
      ((μ Set.univ)⁻¹ • μ).real (I y) = (density : ℝ) * μ.real (I y) := by
    intro y
    simp only [NNReal.coe_mul, measureReal_ennreal_smul_apply, ENNReal.toReal_inv]
    change (density : ℝ) * μ.real Set.univ * ((μ.real Set.univ)⁻¹ * μ.real (I y)) = _
    field_simp
  rw [PoissonSpatial.finiteVolumeLaw, expected_layerSum hI hφ _ _ (integrable_inv_smul hint) k]
  simp_rw [hvol]
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, NNReal.coe_mul, ← mul_assoc]
  congr 1
  change (density : ℝ) * μ.real Set.univ * (μ.real Set.univ)⁻¹ = density
  field_simp

theorem expected_layerSum_measure {I : X → Set X}
    (hI : MeasurableSet {p : X × X | p.2 ∈ I p.1}) {φ : X → ℝ} (hφ : Measurable φ)
    (μ : Measure X) [IsFiniteMeasure μ] [NeZero μ] (hint : Integrable φ μ) (k : ℕ) :
    (∫ ω, layerSum I φ k ω ∂PoissonSpatial.finiteVolumeLaw 1 μ) =
      ∫ y, φ y * ((μ.real (I y)) ^ k / (k.factorial : ℝ) * Real.exp (-(μ.real (I y)))) ∂μ := by
  rw [expected_layerSum_finiteVolume hI hφ 1 μ hint k]
  simp only [NNReal.coe_one, one_mul]

theorem expected_layerCombination {I : X → Set X}
    (hI : MeasurableSet {p : X × X | p.2 ∈ I p.1}) {φ : X → ℝ} (hφ : Measurable φ)
    (density : ℝ≥0) (μ : Measure X) [IsFiniteMeasure μ] [NeZero μ] (hint : Integrable φ μ)
    (N : ℕ) (coeff : ℕ → ℝ) :
    (∫ ω, ∑ k ∈ Finset.range N, coeff k * layerSum I φ k ω
        ∂PoissonSpatial.finiteVolumeLaw density μ) =
      (density : ℝ) * ∫ y, φ y * ((∑ k ∈ Finset.range N,
        coeff k * (((density : ℝ) * μ.real (I y)) ^ k / (k.factorial : ℝ))) *
          Real.exp (-((density : ℝ) * μ.real (I y)))) ∂μ := by
  have hterm : ∀ k, Integrable (fun y => φ y *
      (((density : ℝ) * μ.real (I y)) ^ k / (k.factorial : ℝ) *
        Real.exp (-((density : ℝ) * μ.real (I y))))) μ := by
    intro k
    have hvm := measurable_interval_real hI μ
    refine hint.norm.mono' (hφ.mul ((((hvm.const_mul _).pow_const k).div_const _).mul
      (hvm.const_mul _).neg.exp)).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    have hx : 0 ≤ (density : ℝ) * μ.real (I y) :=
      mul_nonneg density.coe_nonneg measureReal_nonneg
    have hle : ((density : ℝ) * μ.real (I y)) ^ k / (k.factorial : ℝ) *
        Real.exp (-((density : ℝ) * μ.real (I y))) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact Real.pow_div_factorial_le_exp _ hx k
    have h0 : 0 ≤ ((density : ℝ) * μ.real (I y)) ^ k / (k.factorial : ℝ) *
        Real.exp (-((density : ℝ) * μ.real (I y))) :=
      mul_nonneg (div_nonneg (pow_nonneg hx k) (Nat.cast_nonneg _)) (Real.exp_pos _).le
    refine (norm_mul_le _ _).trans ?_
    rw [Real.norm_of_nonneg h0]
    exact mul_le_of_le_one_right (norm_nonneg _) hle
  rw [integral_finsetSum _ fun k _ =>
    (integrable_layerSum_finiteVolume hI hφ density μ hint k).const_mul (coeff k)]
  simp_rw [integral_const_mul, expected_layerSum_finiteVolume hI hφ density μ hint]
  have hsum : ∀ y, φ y * ((∑ k ∈ Finset.range N,
      coeff k * (((density : ℝ) * μ.real (I y)) ^ k / (k.factorial : ℝ))) *
        Real.exp (-((density : ℝ) * μ.real (I y)))) =
      ∑ k ∈ Finset.range N, coeff k * (φ y *
        (((density : ℝ) * μ.real (I y)) ^ k / (k.factorial : ℝ) *
          Real.exp (-((density : ℝ) * μ.real (I y))))) := by
    intro y
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hsum]
  rw [integral_finsetSum _ fun k _ => (hterm k).const_mul (coeff k), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]
  ring

section Minkowski

variable {d : ℕ}

abbrev MinkowskiEvent (d : ℕ) := ℝ × EuclideanSpace ℝ (Fin d)

def CausalLE (y z : MinkowskiEvent d) : Prop := ‖z.2 - y.2‖ ≤ z.1 - y.1

def causalPast (tip : MinkowskiEvent d) : Set (MinkowskiEvent d) :=
  {y | y ≠ tip ∧ CausalLE y tip}

def betweenTip (tip y : MinkowskiEvent d) : Set (MinkowskiEvent d) :=
  {z | (z ≠ y ∧ CausalLE y z) ∧ (z ≠ tip ∧ CausalLE z tip)}

theorem measurableSet_causalLE :
    MeasurableSet {p : MinkowskiEvent d × MinkowskiEvent d | CausalLE p.1 p.2} :=
  measurableSet_le (by fun_prop) (by fun_prop)

theorem measurableSet_causalPast (tip : MinkowskiEvent d) : MeasurableSet (causalPast tip) := by
  have h1 : MeasurableSet {y : MinkowskiEvent d | y ≠ tip} :=
    (measurableSet_singleton tip).compl
  exact h1.inter ((measurable_id.prodMk measurable_const :
    Measurable fun y : MinkowskiEvent d => (y, tip)) measurableSet_causalLE)

theorem measurableSet_betweenTip (tip : MinkowskiEvent d) :
    MeasurableSet {p : MinkowskiEvent d × MinkowskiEvent d | p.2 ∈ betweenTip tip p.1} := by
  have h1 : MeasurableSet {p : MinkowskiEvent d × MinkowskiEvent d | p.2 ≠ p.1} :=
    (measurableSet_eq_fun measurable_snd measurable_fst).compl
  exact (h1.inter measurableSet_causalLE).inter
    ((measurable_snd : Measurable
      (Prod.snd : MinkowskiEvent d × MinkowskiEvent d → MinkowskiEvent d))
        (measurableSet_causalPast tip))

theorem notMem_betweenTip_self (tip y : MinkowskiEvent d) : y ∉ betweenTip tip y :=
  fun h => h.1.1 rfl

def pastLayerSum (tip : MinkowskiEvent d) (φ : MinkowskiEvent d → ℝ) (k : ℕ)
    (ω : ℕ × (ℕ → MinkowskiEvent d)) : ℝ :=
  layerSum (betweenTip tip) ((causalPast tip).indicator φ) k ω

theorem expected_minkowski_pastLayerSum (tip : MinkowskiEvent d) {φ : MinkowskiEvent d → ℝ}
    (hφ : Measurable φ) (density : ℝ≥0) (μ : Measure (MinkowskiEvent d)) [IsFiniteMeasure μ]
    [NeZero μ] (hint : Integrable φ μ) (k : ℕ) :
    (∫ ω, pastLayerSum tip φ k ω ∂PoissonSpatial.finiteVolumeLaw density μ) =
      (density : ℝ) * ∫ y in causalPast tip,
        φ y * (((density : ℝ) * μ.real (betweenTip tip y)) ^ k / (k.factorial : ℝ) *
          Real.exp (-((density : ℝ) * μ.real (betweenTip tip y)))) ∂μ := by
  have hP := measurableSet_causalPast tip
  unfold pastLayerSum
  rw [expected_layerSum_finiteVolume (measurableSet_betweenTip tip) (hφ.indicator hP) density μ
    (hint.indicator hP) k, ← integral_indicator hP]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ causalPast tip
  · simp only [indicator_of_mem hy]
  · simp only [indicator_of_notMem hy, zero_mul]

theorem expected_minkowski_layerCombination (tip : MinkowskiEvent d)
    {φ : MinkowskiEvent d → ℝ} (hφ : Measurable φ) (density : ℝ≥0)
    (μ : Measure (MinkowskiEvent d)) [IsFiniteMeasure μ] [NeZero μ] (hint : Integrable φ μ)
    (N : ℕ) (coeff : ℕ → ℝ) :
    (∫ ω, ∑ k ∈ Finset.range N, coeff k * pastLayerSum tip φ k ω
        ∂PoissonSpatial.finiteVolumeLaw density μ) =
      (density : ℝ) * ∫ y in causalPast tip, φ y * ((∑ k ∈ Finset.range N,
        coeff k * (((density : ℝ) * μ.real (betweenTip tip y)) ^ k / (k.factorial : ℝ))) *
          Real.exp (-((density : ℝ) * μ.real (betweenTip tip y)))) ∂μ := by
  have hP := measurableSet_causalPast tip
  unfold pastLayerSum
  rw [expected_layerCombination (measurableSet_betweenTip tip) (hφ.indicator hP) density μ
    (hint.indicator hP) N coeff, ← integral_indicator hP]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ causalPast tip
  · simp only [indicator_of_mem hy]
  · simp only [indicator_of_notMem hy, zero_mul]

theorem expected_minkowski_pastLayerSum_withDensity (tip : MinkowskiEvent d)
    {φ w : MinkowskiEvent d → ℝ} (hφ : Measurable φ) (hw : Measurable w) (hw0 : ∀ y, 0 ≤ w y)
    (density : ℝ≥0) (R : Set (MinkowskiEvent d))
    [IsFiniteMeasure ((volume.restrict R).withDensity fun y => ENNReal.ofReal (w y))]
    [NeZero ((volume.restrict R).withDensity fun y => ENNReal.ofReal (w y))]
    (hint : Integrable φ ((volume.restrict R).withDensity fun y => ENNReal.ofReal (w y)))
    (k : ℕ) :
    (∫ ω, pastLayerSum tip φ k ω ∂PoissonSpatial.finiteVolumeLaw density
        ((volume.restrict R).withDensity fun y => ENNReal.ofReal (w y))) =
      (density : ℝ) * ∫ y in causalPast tip, w y *
        (φ y * (((density : ℝ) * ((volume.restrict R).withDensity
            fun y => ENNReal.ofReal (w y)).real (betweenTip tip y)) ^ k / (k.factorial : ℝ) *
          Real.exp (-((density : ℝ) * ((volume.restrict R).withDensity
            fun y => ENNReal.ofReal (w y)).real (betweenTip tip y))))) ∂volume.restrict R := by
  rw [expected_minkowski_pastLayerSum tip hφ density _ hint k,
    restrict_withDensity (measurableSet_causalPast tip),
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hw0 _), smul_eq_mul]

end Minkowski

assert_no_sorry expected_layerSum
assert_no_sorry expected_minkowski_pastLayerSum_withDensity
assert_pure_kernel measurable_layerSum
assert_pure_kernel integrable_layerSum
assert_pure_kernel expected_layerSum
assert_pure_kernel expected_layerSum_finiteVolume
assert_pure_kernel expected_layerSum_measure
assert_pure_kernel expected_layerCombination
assert_pure_kernel expected_minkowski_pastLayerSum
assert_pure_kernel expected_minkowski_layerCombination
assert_pure_kernel expected_minkowski_pastLayerSum_withDensity

end PhysProof.Pregeometry.PoissonLayerMean
