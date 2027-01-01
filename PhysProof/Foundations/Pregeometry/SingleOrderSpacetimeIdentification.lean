import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.PoissonSprinklingGeometryRecovery

/-! Single-Order Spacetime Identification — One unlabelled Poisson order at known ρ → ∞ tells apart finitely many non-isometric finite-volume conformally flat 4D spacetimes; finite Ω·η families only, Hauptvermutung open. -/

noncomputable section

namespace PhysProof.Pregeometry.SingleOrderSpacetimeIdentification

open Set Filter Topology MeasureTheory ProbabilityTheory Function
open PhysProof.Pregeometry.PoissonSprinklingGeometryRecovery
open scoped ContDiff ENNReal NNReal ProbabilityTheory

def ConformallyFlatIsometric (Ω₁ Ω₂ : MinkowskiSpace → ℝ) : Prop :=
  ∃ f : MinkowskiSpace → MinkowskiSpace,
    Function.Bijective f ∧ ContDiff ℝ ∞ f ∧ IsHomeomorph f ∧
    (∀ x, 0 < fderiv ℝ f x (Pi.single 0 1) 0) ∧
    ∀ x u v,
      Ω₂ (f x) * AlexandrovZeeman.minkowskiInner (fderiv ℝ f x u) (fderiv ℝ f x v) =
        Ω₁ x * AlexandrovZeeman.minkowskiInner u v

private theorem measurableSet_sigma_discrete {β : ℕ → Type*}
    [∀ k, MeasurableSpace (β k)] [∀ k, DiscreteMeasurableSpace (β k)]
    (s : Set (Σ k : ℕ, β k)) : MeasurableSet s :=
  MeasurableSpace.measurableSet_iInf.2 fun k =>
    (show MeasurableSet (Sigma.mk k ⁻¹' s) from MeasurableSet.of_discrete)

private theorem measurable_from_sigma_unlabelled {α : Type*} [MeasurableSpace α]
    (f : (Σ k : ℕ, UnlabelledOrderTable k) → α) : Measurable f :=
  fun _ _ => measurableSet_sigma_discrete _

private theorem measurable_forgetLabels (k : ℕ) : Measurable (forgetLabels k) :=
  measurable_quotient_mk''

private theorem measurable_forgetSigmaLabels : Measurable forgetSigmaLabels :=
  fun _ _ => measurableSet_sigma_discrete _

private theorem measurable_sigma_mk {β : ℕ → Type*} [∀ k, MeasurableSpace (β k)] (k : ℕ) :
    Measurable (Sigma.mk k : β k → Σ m, β m) :=
  fun _ hs => MeasurableSpace.measurableSet_iInf.1 hs k

private theorem measurable_sigma_fst {β : ℕ → Type*}
    [∀ k, MeasurableSpace (β k)] [∀ k, DiscreteMeasurableSpace (β k)] :
    Measurable (Sigma.fst : (Σ k : ℕ, β k) → ℕ) :=
  fun _ _ => measurableSet_sigma_discrete _

private theorem measure_ext_of_singleton_sigma_unlabelled
    {P Q : Measure (Σ k : ℕ, UnlabelledOrderTable k)}
    (h : ∀ x : Σ k : ℕ, UnlabelledOrderTable k, P {x} = Q {x}) : P = Q := by
  ext s _
  have hs : s = ⋃ x ∈ s, ({x} : Set (Σ k : ℕ, UnlabelledOrderTable k)) :=
    (Set.biUnion_of_singleton s).symm
  have hdisj : s.PairwiseDisjoint
      fun x : Σ k : ℕ, UnlabelledOrderTable k => ({x} : Set (Σ k : ℕ, UnlabelledOrderTable k)) :=
    fun _ _ _ _ hxy => Set.disjoint_singleton.2 hxy
  rw [hs, measure_biUnion (Set.to_countable s) hdisj (fun _ _ => measurableSet_sigma_discrete _),
    measure_biUnion (Set.to_countable s) hdisj (fun _ _ => measurableSet_sigma_discrete _)]
  exact tsum_congr fun x => h x.val

private theorem volDensity_conformal4 {Ω : MinkowskiSpace → ℝ} {x : MinkowskiSpace}
    (hΩ : 0 < Ω x) :
    CurvedVolumeMetricRecovery.volDensity
      (fun z => Ω z • CurvedNullToTensor.minkowskiMat) x = (Ω x) ^ 2 := by
  unfold CurvedVolumeMetricRecovery.volDensity
  rw [Matrix.det_smul, Fintype.card_fin, CurvedVolumeMetricRecovery.minkowskiMat_det,
    mul_neg, mul_one, abs_neg, abs_of_pos (pow_pos hΩ 4)]
  have hpow : (Ω x) ^ 4 = ((Ω x) ^ 2) ^ 2 := by ring
  rw [hpow, Real.sqrt_sq (sq_nonneg _)]

private theorem lorentzianVolume_univ_pos {Ω : MinkowskiSpace → ℝ}
    (hΩ_cont : Continuous Ω) (hΩ : ∀ x, 0 < Ω x) :
    0 < CurvedVolumeMetricRecovery.lorentzianVolume
      (fun z => Ω z • CurvedNullToTensor.minkowskiMat) Set.univ := by
  have hdens : (fun x => ENNReal.ofReal
      (CurvedVolumeMetricRecovery.volDensity
        (fun z => Ω z • CurvedNullToTensor.minkowskiMat) x)) =
      fun x => ENNReal.ofReal ((Ω x) ^ 2) :=
    funext fun x => by rw [volDensity_conformal4 (hΩ x)]
  have hmeas : Measurable (fun x => ENNReal.ofReal ((Ω x) ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hΩ_cont.pow 2).measurable
  unfold CurvedVolumeMetricRecovery.lorentzianVolume
  rw [hdens, pos_iff_ne_zero]
  intro h0
  rw [lintegral_eq_zero_iff hmeas] at h0
  have hae : ∀ᵐ x ∂(volume.restrict (Set.univ : Set MinkowskiSpace)), False :=
    h0.mono fun x hx => (ENNReal.ofReal_pos.2 (sq_pos_of_pos (hΩ x))).ne' hx
  simp [ae_iff] at hae

private theorem normalizedLorentzianMeasure_isProbability {Ω : MinkowskiSpace → ℝ}
    (hΩ_cont : Continuous Ω) (hΩ : ∀ x, 0 < Ω x)
    (hfin : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun z => Ω z • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤) :
    IsProbabilityMeasure (RandomOrderGeometryRecovery.normalizedLorentzianMeasure Ω) := by
  constructor
  unfold RandomOrderGeometryRecovery.normalizedLorentzianMeasure
    RandomOrderGeometryRecovery.lorentzianVolumeMeasure
  rw [smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ]
  exact ENNReal.inv_mul_cancel (lorentzianVolume_univ_pos hΩ_cont hΩ).ne' hfin.ne

private theorem measurable_decide_of_measurableSet {α : Type*} [MeasurableSpace α]
    {p : α → Prop} [DecidablePred p] (hp : MeasurableSet {a | p a}) :
    Measurable fun a => decide (p a) := by
  classical
  intro s _
  have hsplit : (fun a => decide (p a)) ⁻¹' s =
      (if true ∈ s then {a | p a} else ∅) ∪ (if false ∈ s then {a | ¬ p a} else ∅) := by
    ext a
    by_cases ha : p a <;> simp [ha]
  rw [hsplit]
  refine MeasurableSet.union ?_ ?_
  · split_ifs
    · exact hp
    · exact MeasurableSet.empty
  · split_ifs
    · exact hp.compl
    · exact MeasurableSet.empty

private theorem measurable_curvedChronologicalOrderTable {Ω : MinkowskiSpace → ℝ}
    (hΩ : ∀ x, 0 < Ω x) {k : ℕ} :
    Measurable (RandomOrderGeometryRecovery.curvedChronologicalOrderTable Ω (k := k)) := by
  classical
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  refine measurable_decide_of_measurableSet ?_
  have heq : {x : Fin k → MinkowskiSpace |
      AlexandrovZeeman.CurvedChronological
        (fun z u v => Ω z * AlexandrovZeeman.minkowskiInner u v) (x i) (x j)} =
      {x : Fin k → MinkowskiSpace | AlexandrovZeeman.Chronological (x i) (x j)} := by
    ext x
    exact AlexandrovZeeman.curvedChronological_conformallyFlat_iff hΩ (x i) (x j)
  rw [heq]
  have h1 : IsOpen {x : Fin k → MinkowskiSpace | (x i) 0 < (x j) 0} :=
    isOpen_lt ((continuous_apply 0).comp (continuous_apply i))
      ((continuous_apply 0).comp (continuous_apply j))
  have h2 : IsOpen {x : Fin k → MinkowskiSpace |
      AlexandrovZeeman.minkowskiQuad (x j - x i) < 0} := by
    have hcont : Continuous fun x : Fin k → MinkowskiSpace =>
        AlexandrovZeeman.minkowskiQuad (x j - x i) := by
      unfold AlexandrovZeeman.minkowskiQuad AlexandrovZeeman.minkowskiInner
      fun_prop
    exact isOpen_lt hcont continuous_const
  exact (h1.inter h2).measurableSet

private theorem conformallyFlatOrderTableLaw_isProbability {Ω : MinkowskiSpace → ℝ}
    (hΩ_cont : Continuous Ω) (hΩ_pos : ∀ x, 0 < Ω x)
    (hΩ_fin : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤) (k : ℕ) :
    IsProbabilityMeasure (RandomOrderGeometryRecovery.conformallyFlatOrderTableLaw Ω k) := by
  have : IsProbabilityMeasure (RandomOrderGeometryRecovery.normalizedLorentzianMeasure Ω) :=
    normalizedLorentzianMeasure_isProbability hΩ_cont hΩ_pos hΩ_fin
  exact ⟨by
    unfold RandomOrderGeometryRecovery.conformallyFlatOrderTableLaw
    rw [Measure.map_apply (measurable_curvedChronologicalOrderTable hΩ_pos) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

private theorem unlabelledConformallyFlatOrderTableLaw_isProbability {Ω : MinkowskiSpace → ℝ}
    (hΩ_cont : Continuous Ω) (hΩ_pos : ∀ x, 0 < Ω x)
    (hΩ_fin : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤) (k : ℕ) :
    IsProbabilityMeasure (unlabelledConformallyFlatOrderTableLaw Ω k) := by
  have : IsProbabilityMeasure (RandomOrderGeometryRecovery.conformallyFlatOrderTableLaw Ω k) :=
    conformallyFlatOrderTableLaw_isProbability hΩ_cont hΩ_pos hΩ_fin k
  exact ⟨by
    unfold unlabelledConformallyFlatOrderTableLaw unlabelledOrderTableLaw
    rw [Measure.map_apply (measurable_forgetLabels k) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

private theorem unlabelledConformallyFlatPoissonLaw_isProbability
    {ρ : ℝ} (hρ : 0 ≤ ρ) {Ω : MinkowskiSpace → ℝ}
    (hΩ_cont : Continuous Ω) (hΩ_pos : ∀ x, 0 < Ω x)
    (hΩ_fin : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤) :
    IsProbabilityMeasure (unlabelledConformallyFlatPoissonLaw ρ Ω) :=
  unlabelledPoissonOrderTableLaw_isProbabilityMeasure hρ ENNReal.toReal_nonneg
    (conformallyFlatOrderTableLaw_isProbability hΩ_cont hΩ_pos hΩ_fin)

private theorem unlabelledPoissonOrderTableLaw_apply (ρ V : ℝ)
    (L : (k : ℕ) → Measure (Fin k → Fin k → Bool))
    (S : Set (Σ k : ℕ, UnlabelledOrderTable k)) :
    unlabelledPoissonOrderTableLaw ρ V L S =
      ∑' k : ℕ, ENNReal.ofReal (poissonWeight ρ V k) *
        unlabelledOrderTableLaw (L k) {q : UnlabelledOrderTable k | ⟨k, q⟩ ∈ S} := by
  unfold unlabelledPoissonOrderTableLaw poissonOrderTableLaw
  rw [Measure.map_apply measurable_forgetSigmaLabels (measurableSet_sigma_discrete S),
    Measure.sum_apply _ (measurableSet_sigma_discrete _)]
  refine tsum_congr fun k => ?_
  rw [smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_sigma_mk k) (measurableSet_sigma_discrete _)]
  unfold unlabelledOrderTableLaw
  rw [Measure.map_apply (measurable_forgetLabels k) MeasurableSet.of_discrete]
  rfl

private theorem measure_nat_eq_tsum_singleton (ν : Measure ℕ) (A : Set ℕ)
    [DecidablePred (· ∈ A)] :
    ν A = ∑' n : ℕ, if n ∈ A then ν {n} else 0 := by
  have hA : A = ⋃ n : ℕ, if n ∈ A then ({n} : Set ℕ) else ∅ := by
    ext n
    by_cases hn : n ∈ A <;> simp [hn]
  have hdisj : Pairwise (Disjoint on fun n : ℕ => if n ∈ A then ({n} : Set ℕ) else ∅) := by
    intro a b hab
    dsimp only [Function.onFun]
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp [ha, hb, hab]
  have hmeas : ∀ n : ℕ, MeasurableSet (if n ∈ A then ({n} : Set ℕ) else ∅) := fun n => by
    by_cases hn : n ∈ A
    · simp only [hn, ↓reduceIte]; exact measurableSet_singleton n
    · simp only [hn, ↓reduceIte]; exact MeasurableSet.empty
  conv_lhs => rw [hA]
  rw [measure_iUnion hdisj hmeas]
  refine tsum_congr fun n => ?_
  by_cases hn : n ∈ A
  · simp [hn]
  · simp [hn]

private theorem poissonMeasure_chebyshev (r : ℝ≥0) {t : ℝ} (ht : 0 < t) :
    t ^ 2 * (ProbabilityTheory.poissonMeasure r
      {n : ℕ | t ≤ |(n : ℝ) - (r : ℝ)|}).toReal ≤ (r : ℝ) := by
  have hsub : {n : ℕ | t ≤ |(n : ℝ) - (r : ℝ)|} ⊆
      {n : ℕ | t ^ 2 ≤ ((n : ℝ) - (r : ℝ)) ^ 2} := by
    intro n hn
    have hn' : t ≤ |(n : ℝ) - (r : ℝ)| := hn
    have h1 : t ^ 2 ≤ |(n : ℝ) - (r : ℝ)| ^ 2 := by
      nlinarith [abs_nonneg ((n : ℝ) - (r : ℝ))]
    rwa [sq_abs] at h1
  have hle : (ProbabilityTheory.poissonMeasure r {n : ℕ | t ≤ |(n : ℝ) - (r : ℝ)|}).toReal ≤
      (ProbabilityTheory.poissonMeasure r
        {n : ℕ | t ^ 2 ≤ ((n : ℝ) - (r : ℝ)) ^ 2}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (μ := ProbabilityTheory.poissonMeasure r)
    (ae_of_all _ fun n : ℕ => sq_nonneg ((n : ℝ) - (r : ℝ)))
    (PoissonCount.integrable_centeredSquare r) (t ^ 2)
  rw [PoissonCount.integral_centeredSquare r] at hmarkov
  exact (mul_le_mul_of_nonneg_left hle (sq_nonneg t)).trans (by simpa [Measure.real] using hmarkov)

private theorem pi_map_comp_embedding {X α : Type} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    [Fintype α] {n : ℕ} (ι : α ↪ Fin n) :
    (Measure.pi fun _ : Fin n => μ).map (fun (x : Fin n → X) (a : α) => x (ι a)) =
      Measure.pi fun _ : α => μ := by
  classical
  let f : (Fin n → X) → (α → X) := fun x a => x (ι a)
  have hf : Measurable f := Measurable.of_eval fun a => measurable_pi_apply (ι a)
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hs)]
  let t : Fin n → Set X := fun j =>
    if h : ∃ a : α, ι a = j then s (Classical.choose h) else Set.univ
  have hpre : f ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, f, t]
    constructor
    · intro hx j
      split_ifs with h
      · simpa only [Classical.choose_spec h] using hx (Classical.choose h)
      · trivial
    · intro hx a
      have h := hx (ι a)
      have hex : ∃ a' : α, ι a' = ι a := ⟨a, rfl⟩
      simp only [hex, ↓reduceDIte] at h
      rwa [ι.injective (Classical.choose_spec hex)] at h
  rw [hpre, Measure.pi_pi]
  have hout : ∀ j : Fin n, j ∈ (Finset.univ : Finset (Fin n)) →
      j ∉ Finset.univ.image ι → μ (t j) = 1 := by
    intro j _ hj
    have hnot : ¬ ∃ a : α, ι a = j := by
      rintro ⟨a, rfl⟩
      exact hj (Finset.mem_image.2 ⟨a, Finset.mem_univ a, rfl⟩)
    simp only [t, hnot, ↓reduceDIte]
    exact measure_univ
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image ι)) hout,
    Finset.prod_image fun a _ b _ h => ι.injective h]
  refine Finset.prod_congr rfl fun a _ => ?_
  have hex : ∃ a' : α, ι a' = ι a := ⟨a, rfl⟩
  simp only [t, hex, ↓reduceDIte]
  rw [ι.injective (Classical.choose_spec hex)]

private theorem pi_map_disjoint_embeddings {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {k n : ℕ} (ι₁ ι₂ : Fin k ↪ Fin n)
    (hdisj : ∀ a b : Fin k, ι₁ a ≠ ι₂ b) :
    (Measure.pi fun _ : Fin n => μ).map
        (fun x : Fin n → X => (fun a : Fin k => x (ι₁ a), fun b : Fin k => x (ι₂ b))) =
      (Measure.pi fun _ : Fin k => μ).prod (Measure.pi fun _ : Fin k => μ) := by
  let ι₁₂ : Fin k ⊕ Fin k ↪ Fin n :=
    ⟨Sum.elim ι₁ ι₂, by
      rintro (a | a) (b | b) h
      · exact congrArg Sum.inl (ι₁.injective h)
      · exact (hdisj a b h).elim
      · exact (hdisj b a h.symm).elim
      · exact congrArg Sum.inr (ι₂.injective h)⟩
  let e : (Fin k ⊕ Fin k → X) → (Fin k → X) × (Fin k → X) :=
    fun y => (fun a => y (Sum.inl a), fun b => y (Sum.inr b))
  let eInv : (Fin k → X) × (Fin k → X) → (Fin k ⊕ Fin k → X) :=
    fun p => Sum.elim p.1 p.2
  have he_meas : Measurable e :=
    (Measurable.of_eval fun a => measurable_pi_apply (Sum.inl a)).prodMk
      (Measurable.of_eval fun b => measurable_pi_apply (Sum.inr b))
  have heInv_meas : Measurable eInv := by
    refine Measurable.of_eval fun i => ?_
    cases i with
    | inl a => exact (measurable_pi_apply a).comp measurable_fst
    | inr b => exact (measurable_pi_apply b).comp measurable_snd
  have hprod_map :
      ((Measure.pi fun _ : Fin k => μ).prod (Measure.pi fun _ : Fin k => μ)).map eInv =
        Measure.pi fun _ : Fin k ⊕ Fin k => μ := by
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply heInv_meas (MeasurableSet.univ_pi hs)]
    have hpre : eInv ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun a : Fin k => s (Sum.inl a)) ×ˢ
          Set.univ.pi (fun b : Fin k => s (Sum.inr b)) := by
      ext ⟨y₁, y₂⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, eInv]
      constructor
      · intro h
        exact ⟨fun a => h (Sum.inl a), fun b => h (Sum.inr b)⟩
      · rintro ⟨h₁, h₂⟩ (a | b)
        · exact h₁ a
        · exact h₂ b
    rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Fintype.prod_sum_type]
  have hcomp :
      (fun x : Fin n → X => (fun a : Fin k => x (ι₁ a), fun b : Fin k => x (ι₂ b))) =
        e ∘ (fun (x : Fin n → X) (i : Fin k ⊕ Fin k) => x (ι₁₂ i)) := by
    funext x; rfl
  have hι₁₂_meas : Measurable (fun (x : Fin n → X) (i : Fin k ⊕ Fin k) => x (ι₁₂ i)) :=
    Measurable.of_eval fun i => measurable_pi_apply (ι₁₂ i)
  rw [hcomp, ← Measure.map_map he_meas hι₁₂_meas, pi_map_comp_embedding ι₁₂,
    ← hprod_map, Measure.map_map he_meas heInv_meas]
  have hid : e ∘ eInv = id := by
    funext ⟨y₁, y₂⟩; rfl
  rw [hid, Measure.map_id]

private theorem card_overlapping_embeddings_mul_le (k n : ℕ) (ι₁ : Fin k ↪ Fin n) :
    n * (Finset.univ.filter fun ι₂ : Fin k ↪ Fin n => ∃ a b : Fin k, ι₁ a = ι₂ b).card ≤
      k * k * Fintype.card (Fin k ↪ Fin n) := by
  classical
  have hconst : ∀ (b : Fin k) (v w : Fin n),
      (Finset.univ.filter fun ι : Fin k ↪ Fin n => ι b = v).card =
      (Finset.univ.filter fun ι : Fin k ↪ Fin n => ι b = w).card := by
    intro b v w
    refine Finset.card_bij
      (fun ι _ => ι.trans (Equiv.swap v w).toEmbedding) ?_ ?_ ?_
    · intro ι hι
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
        Equiv.toEmbedding_apply] at hι ⊢
      rw [hι, Equiv.swap_apply_left]
    · intro ι₁' _ ι₂' _ h
      apply Function.Embedding.ext
      intro a
      have ha := congrArg (fun f : Fin k ↪ Fin n => f a) h
      exact (Equiv.swap v w).injective ha
    · intro ι hι
      refine ⟨ι.trans (Equiv.swap v w).toEmbedding, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
          Equiv.toEmbedding_apply] at hι ⊢
        rw [hι, Equiv.swap_apply_right]
      · ext a
        simp [Function.Embedding.trans_apply]
  have hfib : ∀ (b : Fin k) (v : Fin n),
      n * (Finset.univ.filter fun ι : Fin k ↪ Fin n => ι b = v).card =
        Fintype.card (Fin k ↪ Fin n) := by
    intro b v
    have hpart : (Finset.univ : Finset (Fin k ↪ Fin n)) =
        Finset.univ.biUnion
          (fun w : Fin n => Finset.univ.filter fun ι : Fin k ↪ Fin n => ι b = w) := by
      ext ι
      simp
    have hdisj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
        (fun w : Fin n => Finset.univ.filter fun ι : Fin k ↪ Fin n => ι b = w) := by
      intro w₁ _ w₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ι h₁ h₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact hne (h₁.symm.trans h₂)
    have hcard : Fintype.card (Fin k ↪ Fin n) =
        ∑ w : Fin n, (Finset.univ.filter fun ι : Fin k ↪ Fin n => ι b = w).card := by
      calc
        Fintype.card (Fin k ↪ Fin n) = (Finset.univ : Finset (Fin k ↪ Fin n)).card := rfl
        _ = (Finset.univ.biUnion fun w : Fin n =>
              Finset.univ.filter fun ι : Fin k ↪ Fin n => ι b = w).card := by rw [← hpart]
        _ = ∑ w : Fin n, (Finset.univ.filter fun ι : Fin k ↪ Fin n => ι b = w).card :=
              Finset.card_biUnion hdisj
    rw [hcard]
    have hsum : ∑ w : Fin n, (Finset.univ.filter fun ι : Fin k ↪ Fin n => ι b = w).card =
        ∑ _ : Fin n, (Finset.univ.filter fun ι : Fin k ↪ Fin n => ι b = v).card :=
      Finset.sum_congr rfl fun w _ => (hconst b v w).symm
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsub : (Finset.univ.filter fun ι₂ : Fin k ↪ Fin n => ∃ a b : Fin k, ι₁ a = ι₂ b) ⊆
      Finset.univ.biUnion (fun p : Fin k × Fin k =>
        Finset.univ.filter fun ι₂ : Fin k ↪ Fin n => ι₂ p.2 = ι₁ p.1) := by
    intro ι₂ hι₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Prod.exists] at hι₂ ⊢
    obtain ⟨a, b, hab⟩ := hι₂
    exact ⟨a, b, hab.symm⟩
  have hle : (Finset.univ.filter fun ι₂ : Fin k ↪ Fin n => ∃ a b : Fin k, ι₁ a = ι₂ b).card ≤
      ∑ p : Fin k × Fin k,
        (Finset.univ.filter fun ι₂ : Fin k ↪ Fin n => ι₂ p.2 = ι₁ p.1).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc
    n * (Finset.univ.filter fun ι₂ : Fin k ↪ Fin n => ∃ a b : Fin k, ι₁ a = ι₂ b).card
        ≤ n * ∑ p : Fin k × Fin k,
            (Finset.univ.filter fun ι₂ : Fin k ↪ Fin n => ι₂ p.2 = ι₁ p.1).card :=
          Nat.mul_le_mul_left n hle
    _ = ∑ p : Fin k × Fin k,
          n * (Finset.univ.filter fun ι₂ : Fin k ↪ Fin n => ι₂ p.2 = ι₁ p.1).card :=
          Finset.mul_sum _ _ _
    _ = ∑ _ : Fin k × Fin k, Fintype.card (Fin k ↪ Fin n) :=
          Finset.sum_congr rfl fun p _ => hfib p.2 (ι₁ p.1)
    _ = k * k * Fintype.card (Fin k ↪ Fin n) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]

private theorem pattern_indicator_props
    {k : ℕ} (P₀ : UnlabelledOrderTable k) [DecidableEq (UnlabelledOrderTable k)]
    {Ω : MinkowskiSpace → ℝ}
    (hΩ_cont : Continuous Ω) (hΩ_pos : ∀ x, 0 < Ω x)
    (hΩ_fin : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤) :
    let μ := RandomOrderGeometryRecovery.normalizedLorentzianMeasure Ω
    let p : ℝ := (unlabelledConformallyFlatOrderTableLaw Ω k {P₀}).toReal
    let h : (Fin k → MinkowskiSpace) → ℝ := fun y =>
      (if forgetLabels k (RandomOrderGeometryRecovery.curvedChronologicalOrderTable Ω y) = P₀
        then (1 : ℝ) else 0) - p
    Measurable h ∧ (∀ y, |h y| ≤ 1) ∧
      ∫ y, h y ∂(Measure.pi fun _ : Fin k => μ) = 0 := by
  intro μ p h
  have : IsProbabilityMeasure μ :=
    normalizedLorentzianMeasure_isProbability hΩ_cont hΩ_pos hΩ_fin
  have : IsProbabilityMeasure (unlabelledConformallyFlatOrderTableLaw Ω k) :=
    unlabelledConformallyFlatOrderTableLaw_isProbability hΩ_cont hΩ_pos hΩ_fin k
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hp1 : p ≤ 1 := by
    simpa [p] using ENNReal.toReal_mono ENNReal.one_ne_top
      (prob_le_one (μ := unlabelledConformallyFlatOrderTableLaw Ω k) (s := {P₀}))
  let T_k : (Fin k → MinkowskiSpace) → (Fin k → Fin k → Bool) :=
    RandomOrderGeometryRecovery.curvedChronologicalOrderTable Ω
  let g : (Fin k → MinkowskiSpace) → ℝ :=
    fun y => if forgetLabels k (T_k y) = P₀ then 1 else 0
  have hTk_meas : Measurable T_k := measurable_curvedChronologicalOrderTable hΩ_pos
  have hg_ind : g = fun y =>
      ({P₀} : Set (UnlabelledOrderTable k)).indicator
        (fun _ => (1 : ℝ)) (forgetLabels k (T_k y)) := by
    funext y
    by_cases hc : forgetLabels k (T_k y) = P₀ <;> simp [g, Set.indicator, hc]
  have hg_meas : Measurable g := by
    rw [hg_ind]
    exact (measurable_const.indicator MeasurableSet.of_discrete).comp
      ((measurable_forgetLabels k).comp hTk_meas)
  have hh_meas : Measurable h := hg_meas.sub measurable_const
  have hh_bound : ∀ y, |h y| ≤ 1 := by
    intro y
    by_cases hc : forgetLabels k (T_k y) = P₀
    · simp only [h, T_k, hc, ↓reduceIte, abs_le]
      constructor <;> linarith
    · simp only [h, T_k, hc, ↓reduceIte, zero_sub, abs_neg, abs_le]
      constructor <;> linarith
  let P_k : Measure (Fin k → MinkowskiSpace) := Measure.pi fun _ : Fin k => μ
  have hg_int : Integrable g P_k :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ fun y => by
      by_cases hc : forgetLabels k (T_k y) = P₀ <;> simp [g, hc])
  have hg_exp : ∫ y, g y ∂P_k = p := by
    have hmap : P_k.map (forgetLabels k ∘ T_k) = unlabelledConformallyFlatOrderTableLaw Ω k := by
      unfold unlabelledConformallyFlatOrderTableLaw unlabelledOrderTableLaw
        RandomOrderGeometryRecovery.conformallyFlatOrderTableLaw
      exact (Measure.map_map (measurable_forgetLabels k) hTk_meas).symm
    have h1m : Measurable
        (({P₀} : Set (UnlabelledOrderTable k)).indicator (1 : UnlabelledOrderTable k → ℝ)) :=
      measurable_const.indicator MeasurableSet.of_discrete
    have h1 : ∫ y, g y ∂P_k =
        ∫ q, ({P₀} : Set (UnlabelledOrderTable k)).indicator (1 : UnlabelledOrderTable k → ℝ) q
          ∂(P_k.map (forgetLabels k ∘ T_k)) := by
      rw [integral_map ((measurable_forgetLabels k).comp hTk_meas).aemeasurable
        h1m.aestronglyMeasurable]
      simp [hg_ind]
    rw [h1, hmap, integral_indicator_one MeasurableSet.of_discrete]
    rfl
  refine ⟨hh_meas, hh_bound, ?_⟩
  dsimp only [h]
  change ∫ y, (g y - p) ∂P_k = 0
  rw [integral_sub hg_int (integrable_const p), hg_exp, integral_const,
    probReal_univ, one_smul, sub_self]

private theorem ustat_fixed_n_chebyshev
    {k n : ℕ} (hkn : k ≤ n) (P₀ : UnlabelledOrderTable k)
    [DecidableEq (UnlabelledOrderTable k)]
    {Ω : MinkowskiSpace → ℝ}
    (hΩ_cont : Continuous Ω) (hΩ_pos : ∀ x, 0 < Ω x)
    (hΩ_fin : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤)
    (U : UnlabelledOrderTable n → ℝ)
    (hU : ∀ T : Fin n → Fin n → Bool,
      (Fintype.card (Fin k ↪ Fin n) : ℝ) * U (forgetLabels n T) =
        ∑ ι : Fin k ↪ Fin n,
          if forgetLabels k (fun a b => T (ι a) (ι b)) = P₀ then (1 : ℝ) else 0)
    {δ : ℝ} (hδ : 0 < δ) :
    δ ^ 2 * (n : ℝ) *
      (unlabelledConformallyFlatOrderTableLaw Ω n
        {q | δ ≤ |U q - (unlabelledConformallyFlatOrderTableLaw Ω k {P₀}).toReal|}).toReal ≤
      (k : ℝ) ^ 2 := by
  classical
  let μ := RandomOrderGeometryRecovery.normalizedLorentzianMeasure Ω
  have : IsProbabilityMeasure μ :=
    normalizedLorentzianMeasure_isProbability hΩ_cont hΩ_pos hΩ_fin
  have : IsProbabilityMeasure (unlabelledConformallyFlatOrderTableLaw Ω n) :=
    unlabelledConformallyFlatOrderTableLaw_isProbability hΩ_cont hΩ_pos hΩ_fin n
  let p : ℝ := (unlabelledConformallyFlatOrderTableLaw Ω k {P₀}).toReal
  let T_k : (Fin k → MinkowskiSpace) → (Fin k → Fin k → Bool) :=
    RandomOrderGeometryRecovery.curvedChronologicalOrderTable Ω
  let g : (Fin k → MinkowskiSpace) → ℝ :=
    fun y => if forgetLabels k (T_k y) = P₀ then 1 else 0
  let h : (Fin k → MinkowskiSpace) → ℝ := fun y => g y - p
  let P_k : Measure (Fin k → MinkowskiSpace) := Measure.pi fun _ : Fin k => μ
  obtain ⟨hh_meas, hh_bound, hh_exp⟩ := pattern_indicator_props P₀ hΩ_cont hΩ_pos hΩ_fin
  let P_n : Measure (Fin n → MinkowskiSpace) := Measure.pi fun _ : Fin n => μ
  let T_n : (Fin n → MinkowskiSpace) → (Fin n → Fin n → Bool) :=
    RandomOrderGeometryRecovery.curvedChronologicalOrderTable Ω
  have hTn_meas : Measurable T_n := measurable_curvedChronologicalOrderTable hΩ_pos
  have hC_pos_nat : 0 < Fintype.card (Fin k ↪ Fin n) :=
    Fintype.card_pos_iff.2 ⟨⟨Fin.castLE hkn, Fin.castLE_injective hkn⟩⟩
  let C : ℝ := (Fintype.card (Fin k ↪ Fin n) : ℝ)
  have hC_pos : 0 < C := Nat.cast_pos.2 hC_pos_nat
  have hU_eq : ∀ x : Fin n → MinkowskiSpace,
      U (forgetLabels n (T_n x)) - p = (∑ ι : Fin k ↪ Fin n, h (x ∘ ι)) / C := by
    intro x
    have hUx := hU (T_n x)
    have hterm : (∑ ι : Fin k ↪ Fin n,
        if forgetLabels k (fun a b => T_n x (ι a) (ι b)) = P₀ then (1 : ℝ) else 0) =
        ∑ ι : Fin k ↪ Fin n, g (x ∘ ι) := rfl
    rw [hterm] at hUx
    have hsum : ∑ ι : Fin k ↪ Fin n, h (x ∘ ι) =
        (∑ ι : Fin k ↪ Fin n, g (x ∘ ι)) - C * p := by
      simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C]
    rw [hsum, ← hUx]
    field_simp [hC_pos.ne']
    dsimp only [C]
    ring
  have hsq_eq : ∀ x : Fin n → MinkowskiSpace,
      (U (forgetLabels n (T_n x)) - p) ^ 2 =
        (∑ ι₁ : Fin k ↪ Fin n, ∑ ι₂ : Fin k ↪ Fin n, h (x ∘ ι₁) * h (x ∘ ι₂)) / C ^ 2 := by
    intro x
    rw [hU_eq x, div_pow, sq, Finset.sum_mul_sum]
  have hpair_meas : ∀ ι₁ ι₂ : Fin k ↪ Fin n,
      Measurable fun x : Fin n → MinkowskiSpace => h (x ∘ ι₁) * h (x ∘ ι₂) := fun ι₁ ι₂ =>
    (hh_meas.comp (Measurable.of_eval fun a => measurable_pi_apply (ι₁ a))).mul
      (hh_meas.comp (Measurable.of_eval fun b => measurable_pi_apply (ι₂ b)))
  have hpair_int : ∀ ι₁ ι₂ : Fin k ↪ Fin n,
      Integrable (fun x : Fin n → MinkowskiSpace => h (x ∘ ι₁) * h (x ∘ ι₂)) P_n :=
    fun ι₁ ι₂ => Integrable.of_bound (hpair_meas ι₁ ι₂).aestronglyMeasurable 1
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        calc
          |h (x ∘ ι₁)| * |h (x ∘ ι₂)| ≤ 1 * 1 :=
            mul_le_mul (hh_bound _) (hh_bound _) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1)
  have hpair_zero : ∀ ι₁ ι₂ : Fin k ↪ Fin n, (∀ a b : Fin k, ι₁ a ≠ ι₂ b) →
      ∫ x, h (x ∘ ι₁) * h (x ∘ ι₂) ∂P_n = 0 := by
    intro ι₁ ι₂ hdisj
    have hfm : Measurable (fun x : Fin n → MinkowskiSpace => (x ∘ ι₁, x ∘ ι₂)) :=
      (Measurable.of_eval fun a => measurable_pi_apply (ι₁ a)).prodMk
        (Measurable.of_eval fun b => measurable_pi_apply (ι₂ b))
    have hprod_meas : Measurable (fun z : (Fin k → MinkowskiSpace) × (Fin k → MinkowskiSpace) =>
        h z.1 * h z.2) :=
      (hh_meas.comp measurable_fst).mul (hh_meas.comp measurable_snd)
    have h1 : ∫ x, h (x ∘ ι₁) * h (x ∘ ι₂) ∂P_n =
        ∫ z, h z.1 * h z.2 ∂(P_n.map fun x => (x ∘ ι₁, x ∘ ι₂)) :=
      (integral_map hfm.aemeasurable hprod_meas.aestronglyMeasurable).symm
    have hmap_eq : P_n.map (fun x => (x ∘ ι₁, x ∘ ι₂)) = P_k.prod P_k :=
      pi_map_disjoint_embeddings ι₁ ι₂ hdisj
    rw [h1, hmap_eq, MeasureTheory.integral_prod_mul, hh_exp, mul_zero]
  have hpair_le : ∀ ι₁ ι₂ : Fin k ↪ Fin n,
      ∫ x, h (x ∘ ι₁) * h (x ∘ ι₂) ∂P_n ≤
        if ∃ a b : Fin k, ι₁ a = ι₂ b then 1 else 0 := by
    intro ι₁ ι₂
    by_cases hov : ∃ a b : Fin k, ι₁ a = ι₂ b
    · simp only [hov, ↓reduceIte]
      calc
        ∫ x, h (x ∘ ι₁) * h (x ∘ ι₂) ∂P_n ≤ ∫ _ : Fin n → MinkowskiSpace, (1 : ℝ) ∂P_n := by
          refine integral_mono (hpair_int ι₁ ι₂) (integrable_const 1) fun x => ?_
          exact (le_abs_self _).trans (by
            rw [abs_mul]
            calc
              |h (x ∘ ι₁)| * |h (x ∘ ι₂)| ≤ 1 * 1 :=
                mul_le_mul (hh_bound _) (hh_bound _) (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1)
        _ = 1 := by rw [integral_const, probReal_univ, one_smul]
    · simp only [hov, ↓reduceIte]
      push Not at hov
      exact (hpair_zero ι₁ ι₂ hov).le
  have hsum_int : Integrable
      (fun x : Fin n → MinkowskiSpace => (U (forgetLabels n (T_n x)) - p) ^ 2) P_n := by
    simp_rw [hsq_eq]
    exact (integrable_finsetSum _ fun ι₁ _ =>
      integrable_finsetSum _ fun ι₂ _ => hpair_int ι₁ ι₂).div_const (C ^ 2)
  have hvar_le : (n : ℝ) * ∫ x, (U (forgetLabels n (T_n x)) - p) ^ 2 ∂P_n ≤ (k : ℝ) ^ 2 := by
    simp_rw [hsq_eq]
    rw [integral_div,
      MeasureTheory.integral_finsetSum _ fun ι₁ _ =>
        integrable_finsetSum _ fun ι₂ _ => hpair_int ι₁ ι₂]
    have hinner : ∀ ι₁ : Fin k ↪ Fin n,
        ∫ x, (∑ ι₂ : Fin k ↪ Fin n, h (x ∘ ι₁) * h (x ∘ ι₂)) ∂P_n ≤
          ((Finset.univ.filter fun ι₂ : Fin k ↪ Fin n =>
            ∃ a b : Fin k, ι₁ a = ι₂ b).card : ℝ) := by
      intro ι₁
      rw [MeasureTheory.integral_finsetSum _ fun ι₂ _ => hpair_int ι₁ ι₂]
      calc
        ∑ ι₂ : Fin k ↪ Fin n, ∫ x, h (x ∘ ι₁) * h (x ∘ ι₂) ∂P_n
            ≤ ∑ ι₂ : Fin k ↪ Fin n, if ∃ a b : Fin k, ι₁ a = ι₂ b then (1 : ℝ) else 0 :=
              Finset.sum_le_sum fun ι₂ _ => hpair_le ι₁ ι₂
        _ = ((Finset.univ.filter fun ι₂ : Fin k ↪ Fin n =>
              ∃ a b : Fin k, ι₁ a = ι₂ b).card : ℝ) := by
              simp [Finset.sum_boole]
    have hnum : (n : ℝ) *
        (∑ ι₁ : Fin k ↪ Fin n,
          ∫ x, (∑ ι₂ : Fin k ↪ Fin n, h (x ∘ ι₁) * h (x ∘ ι₂)) ∂P_n) ≤
        (k : ℝ) ^ 2 * C ^ 2 := by
      calc
        (n : ℝ) * (∑ ι₁ : Fin k ↪ Fin n,
            ∫ x, (∑ ι₂ : Fin k ↪ Fin n, h (x ∘ ι₁) * h (x ∘ ι₂)) ∂P_n)
            ≤ (n : ℝ) * ∑ ι₁ : Fin k ↪ Fin n,
                ((Finset.univ.filter fun ι₂ : Fin k ↪ Fin n =>
                  ∃ a b : Fin k, ι₁ a = ι₂ b).card : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ι₁ _ => hinner ι₁)
                (Nat.cast_nonneg n)
        _ = ∑ ι₁ : Fin k ↪ Fin n,
              ((n * (Finset.univ.filter fun ι₂ : Fin k ↪ Fin n =>
                ∃ a b : Fin k, ι₁ a = ι₂ b).card : ℕ) : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ι₁ _ => by rw [Nat.cast_mul]
        _ ≤ ∑ _ : Fin k ↪ Fin n, ((k * k * Fintype.card (Fin k ↪ Fin n) : ℕ) : ℝ) :=
              Finset.sum_le_sum fun ι₁ _ =>
                Nat.cast_le.2 (card_overlapping_embeddings_mul_le k n ι₁)
        _ = (k : ℝ) ^ 2 * C ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              push_cast [C]
              ring
    rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hC_pos)]
    exact hnum
  have hmap_n : P_n.map (forgetLabels n ∘ T_n) = unlabelledConformallyFlatOrderTableLaw Ω n := by
    unfold unlabelledConformallyFlatOrderTableLaw unlabelledOrderTableLaw
      RandomOrderGeometryRecovery.conformallyFlatOrderTableLaw
    exact (Measure.map_map (measurable_forgetLabels n) hTn_meas).symm
  have hprob_eq : unlabelledConformallyFlatOrderTableLaw Ω n {q | δ ≤ |U q - p|} =
      P_n {x | δ ≤ |U (forgetLabels n (T_n x)) - p|} := by
    rw [← hmap_n,
      Measure.map_apply ((measurable_forgetLabels n).comp hTn_meas) MeasurableSet.of_discrete]
    rfl
  have hsub : {x : Fin n → MinkowskiSpace | δ ≤ |U (forgetLabels n (T_n x)) - p|} ⊆
      {x : Fin n → MinkowskiSpace | δ ^ 2 ≤ (U (forgetLabels n (T_n x)) - p) ^ 2} := by
    intro x hx
    have hx' : δ ≤ |U (forgetLabels n (T_n x)) - p| := hx
    have h1 : δ ^ 2 ≤ |U (forgetLabels n (T_n x)) - p| ^ 2 := by
      nlinarith [abs_nonneg (U (forgetLabels n (T_n x)) - p)]
    rwa [sq_abs] at h1
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (μ := P_n) (ae_of_all _ fun x => sq_nonneg (U (forgetLabels n (T_n x)) - p))
    hsum_int (δ ^ 2)
  have hm1 : δ ^ 2 * (P_n {x | δ ≤ |U (forgetLabels n (T_n x)) - p|}).toReal ≤
      ∫ x, (U (forgetLabels n (T_n x)) - p) ^ 2 ∂P_n := by
    have hle := ENNReal.toReal_mono (measure_ne_top P_n _) (measure_mono hsub)
    exact (mul_le_mul_of_nonneg_left hle (sq_nonneg δ)).trans
      (by simpa [Measure.real] using hmarkov)
  rw [hprob_eq]
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  calc
    δ ^ 2 * (n : ℝ) * (P_n {x | δ ≤ |U (forgetLabels n (T_n x)) - p|}).toReal
        = (n : ℝ) * (δ ^ 2 * (P_n {x | δ ≤ |U (forgetLabels n (T_n x)) - p|}).toReal) := by ring
    _ ≤ (n : ℝ) * ∫ x, (U (forgetLabels n (T_n x)) - p) ^ 2 ∂P_n :=
          mul_le_mul_of_nonneg_left hm1 hn_nn
    _ ≤ (k : ℝ) ^ 2 := hvar_le

private theorem exists_ustat_concentrating_on_pattern
    (k : ℕ) (P₀ : UnlabelledOrderTable k) :
    ∃ U : (n : ℕ) → UnlabelledOrderTable n → ℝ,
      ∀ (Ω : MinkowskiSpace → ℝ),
        Continuous Ω → (∀ x, 0 < Ω x) →
        CurvedVolumeMetricRecovery.lorentzianVolume
          (fun x => Ω x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤ →
        ∀ (δ : ℝ), 0 < δ →
          Tendsto
            (fun ρ : ℝ =>
              unlabelledConformallyFlatPoissonLaw ρ Ω
                {q : Σ n, UnlabelledOrderTable n |
                  δ ≤ |U q.1 q.2 -
                    (unlabelledConformallyFlatOrderTableLaw Ω k {P₀}).toReal|})
            atTop (𝓝 0) := by
  classical
  let ind : (n : ℕ) → (Fin n → Fin n → Bool) → (Fin k ↪ Fin n) → ℝ :=
    fun _ T ι => if forgetLabels k (fun a b => T (ι a) (ι b)) = P₀ then 1 else 0
  let Ulab : (n : ℕ) → (Fin n → Fin n → Bool) → ℝ :=
    fun n T => (∑ ι : Fin k ↪ Fin n, ind n T ι) / (Fintype.card (Fin k ↪ Fin n) : ℝ)
  have hUlab_inv : ∀ (n : ℕ) (T₁ T₂ : Fin n → Fin n → Bool),
      OrderTableIso T₁ T₂ → Ulab n T₁ = Ulab n T₂ := by
    rintro n T₁ T₂ ⟨σ, rfl⟩
    dsimp only [Ulab]
    congr 1
    let e : (Fin k ↪ Fin n) ≃ (Fin k ↪ Fin n) :=
      { toFun := fun ι => ι.trans σ.toEmbedding
        invFun := fun ι => ι.trans σ⁻¹.toEmbedding
        left_inv := fun ι => by ext a; simp
        right_inv := fun ι => by ext a; simp }
    refine Fintype.sum_equiv e _ _ fun ι => ?_
    have htab : (fun a b : Fin k => T₁ (ι a) (ι b)) =
        fun a b : Fin k => relabelOrderTable σ T₁ (e ι a) (e ι b) := by
      funext a b
      simp [relabelOrderTable, e]
    dsimp only [ind]
    rw [htab]
  let U : (n : ℕ) → UnlabelledOrderTable n → ℝ :=
    fun n => Quotient.lift (Ulab n) (hUlab_inv n)
  refine ⟨U, fun Ω hΩ_cont hΩ_pos hΩ_fin δ hδ => ?_⟩
  let V : ℝ := (CurvedVolumeMetricRecovery.lorentzianVolume
    (fun x => Ω x • CurvedNullToTensor.minkowskiMat) Set.univ).toReal
  have hV_pos : 0 < V :=
    ENNReal.toReal_pos (lorentzianVolume_univ_pos hΩ_cont hΩ_pos).ne' hΩ_fin.ne
  let p : ℝ := (unlabelledConformallyFlatOrderTableLaw Ω k {P₀}).toReal
  have hfixed : ∀ n : ℕ, k ≤ n → 0 < n →
      unlabelledConformallyFlatOrderTableLaw Ω n {q | δ ≤ |U n q - p|} ≤
        ENNReal.ofReal ((k : ℝ) ^ 2 / ((n : ℝ) * δ ^ 2)) := by
    intro n hkn hn
    have : IsProbabilityMeasure (unlabelledConformallyFlatOrderTableLaw Ω n) :=
      unlabelledConformallyFlatOrderTableLaw_isProbability hΩ_cont hΩ_pos hΩ_fin n
    have hC_pos : (0 : ℝ) < (Fintype.card (Fin k ↪ Fin n) : ℝ) :=
      Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨⟨Fin.castLE hkn, Fin.castLE_injective hkn⟩⟩)
    have hUn : ∀ T : Fin n → Fin n → Bool,
        (Fintype.card (Fin k ↪ Fin n) : ℝ) * U n (forgetLabels n T) =
          ∑ ι : Fin k ↪ Fin n,
            if forgetLabels k (fun a b => T (ι a) (ι b)) = P₀ then (1 : ℝ) else 0 := by
      intro T
      change (Fintype.card (Fin k ↪ Fin n) : ℝ) * Ulab n T = _
      dsimp only [Ulab, ind]
      exact mul_div_cancel₀ _ hC_pos.ne'
    have hcheb := ustat_fixed_n_chebyshev hkn P₀ hΩ_cont hΩ_pos hΩ_fin (U n) hUn hδ
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    have hreal : (unlabelledConformallyFlatOrderTableLaw Ω n {q | δ ≤ |U n q - p|}).toReal ≤
        (k : ℝ) ^ 2 / ((n : ℝ) * δ ^ 2) := by
      rw [le_div_iff₀ (mul_pos hn_pos (sq_pos_of_pos hδ))]
      linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top (unlabelledConformallyFlatOrderTableLaw Ω n) _)]
    exact ENNReal.ofReal_le_ofReal hreal
  let Ctot : ℝ := 4 / V + 2 * (k : ℝ) ^ 2 / (V * δ ^ 2)
  have hCtot_tend : Tendsto (fun ρ : ℝ => ENNReal.ofReal (Ctot * ρ⁻¹)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun ρ : ℝ => Ctot * ρ⁻¹) atTop (𝓝 (Ctot * 0)) :=
      tendsto_const_nhds.mul tendsto_inv_atTop_zero
    simpa [mul_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCtot_tend
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop (max 1 (2 * max (k : ℝ) 1 / V))] with ρ hρ_big
  have hρ_pos : 0 < ρ := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hρ_big)
  have hhalf_ge : max (k : ℝ) 1 ≤ ρ * V / 2 := by
    have h1 : 2 * max (k : ℝ) 1 / V ≤ ρ := (le_max_right _ _).trans hρ_big
    have h2 : 2 * max (k : ℝ) 1 ≤ ρ * V := (div_le_iff₀ hV_pos).1 h1
    linarith
  have hρV_pos : 0 < ρ * V := mul_pos hρ_pos hV_pos
  unfold unlabelledConformallyFlatPoissonLaw
  rw [unlabelledPoissonOrderTableLaw_apply]
  let B : ℝ≥0∞ := ENNReal.ofReal (2 * (k : ℝ) ^ 2 / (ρ * V * δ ^ 2))
  have hterm_le : ∀ n : ℕ,
      ENNReal.ofReal (poissonWeight ρ V n) *
          unlabelledConformallyFlatOrderTableLaw Ω n {q | δ ≤ |U n q - p|} ≤
        (if (n : ℝ) < ρ * V / 2 then ENNReal.ofReal (poissonWeight ρ V n) else 0) +
          ENNReal.ofReal (poissonWeight ρ V n) * B := by
    intro n
    have : IsProbabilityMeasure (unlabelledConformallyFlatOrderTableLaw Ω n) :=
      unlabelledConformallyFlatOrderTableLaw_isProbability hΩ_cont hΩ_pos hΩ_fin n
    by_cases hlt : (n : ℝ) < ρ * V / 2
    · simp only [hlt, ↓reduceIte]
      have hm1 : unlabelledConformallyFlatOrderTableLaw Ω n {q | δ ≤ |U n q - p|} ≤ 1 :=
        prob_le_one
      calc
        ENNReal.ofReal (poissonWeight ρ V n) *
            unlabelledConformallyFlatOrderTableLaw Ω n {q | δ ≤ |U n q - p|}
            ≤ ENNReal.ofReal (poissonWeight ρ V n) * 1 := by gcongr
        _ = ENNReal.ofReal (poissonWeight ρ V n) := mul_one _
        _ ≤ ENNReal.ofReal (poissonWeight ρ V n) +
              ENNReal.ofReal (poissonWeight ρ V n) * B := le_self_add
    · simp only [hlt, ↓reduceIte, zero_add]
      push Not at hlt
      have hkn_real : (k : ℝ) ≤ (n : ℝ) := (le_max_left _ _).trans (hhalf_ge.trans hlt)
      have hkn : k ≤ n := Nat.cast_le.1 hkn_real
      have hn1_real : (1 : ℝ) ≤ (n : ℝ) := (le_max_right _ _).trans (hhalf_ge.trans hlt)
      have hn_pos : 0 < n := Nat.cast_pos.1 (lt_of_lt_of_le one_pos hn1_real)
      have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos
      have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
      have hbound : (k : ℝ) ^ 2 / ((n : ℝ) * δ ^ 2) ≤ 2 * (k : ℝ) ^ 2 / (ρ * V * δ ^ 2) := by
        rw [div_le_div_iff₀ (mul_pos hn_real_pos hδ2) (mul_pos hρV_pos hδ2)]
        have hk2 : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
        calc
          (k : ℝ) ^ 2 * (ρ * V * δ ^ 2) = ((k : ℝ) ^ 2 * δ ^ 2) * (ρ * V) := by ring
          _ ≤ ((k : ℝ) ^ 2 * δ ^ 2) * (2 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hk2 hδ2.le)
          _ = 2 * (k : ℝ) ^ 2 * ((n : ℝ) * δ ^ 2) := by ring
      have hle_b : unlabelledConformallyFlatOrderTableLaw Ω n {q | δ ≤ |U n q - p|} ≤ B :=
        (hfixed n hkn hn_pos).trans (ENNReal.ofReal_le_ofReal hbound)
      gcongr
  have hsum_le := (tsum_le_tsum hterm_le).trans_eq tsum_add
  rw [ENNReal.tsum_mul_right] at hsum_le
  have hsum_w : (∑' n : ℕ, ENNReal.ofReal (poissonWeight ρ V n)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (poissonWeight_nonneg hρ_pos.le hV_pos.le)
      (hasSum_poissonWeight ρ V).summable, tsum_poissonWeight, ENNReal.ofReal_one]
  rw [hsum_w, one_mul] at hsum_le
  let r : ℝ≥0 := Real.toNNReal (ρ * V)
  have hr_coe : (r : ℝ) = ρ * V := Real.coe_toNNReal _ hρV_pos.le
  have htail : (∑' n : ℕ, if (n : ℝ) < ρ * V / 2 then ENNReal.ofReal (poissonWeight ρ V n) else 0) ≤
      ENNReal.ofReal (4 / (ρ * V)) := by
    have hsing : ∀ n : ℕ,
        ENNReal.ofReal (poissonWeight ρ V n) = ProbabilityTheory.poissonMeasure r {n} := by
      intro n
      rw [ProbabilityTheory.poissonMeasure_singleton, hr_coe]
      rfl
    simp_rw [hsing]
    have hsum_eq : (∑' n : ℕ, if (n : ℝ) < ρ * V / 2 then
        ProbabilityTheory.poissonMeasure r {n} else 0) =
        ProbabilityTheory.poissonMeasure r {n : ℕ | (n : ℝ) < ρ * V / 2} := by
      rw [measure_nat_eq_tsum_singleton]
      refine tsum_congr fun n => ?_
      by_cases hn : (n : ℝ) < ρ * V / 2 <;> simp [hn]
    rw [hsum_eq]
    have hsub_t : {n : ℕ | (n : ℝ) < ρ * V / 2} ⊆
        {n : ℕ | ρ * V / 2 ≤ |(n : ℝ) - ρ * V|} := by
      intro n hn
      have hn' : (n : ℝ) < ρ * V / 2 := hn
      have hneg : (n : ℝ) - ρ * V ≤ -(ρ * V / 2) := by linarith
      have habs : ρ * V / 2 ≤ -((n : ℝ) - ρ * V) := by linarith
      exact habs.trans (neg_le_abs _)
    have hcheb := poissonMeasure_chebyshev r (half_pos hρV_pos)
    rw [hr_coe] at hcheb
    have hreal : (ProbabilityTheory.poissonMeasure r {n : ℕ | (n : ℝ) < ρ * V / 2}).toReal ≤
        4 / (ρ * V) := by
      have hm := ENNReal.toReal_mono (measure_ne_top (ProbabilityTheory.poissonMeasure r) _)
        (measure_mono hsub_t)
      have ht2 : 0 < (ρ * V / 2) ^ 2 := sq_pos_of_pos (half_pos hρV_pos)
      have h1 : (ρ * V / 2) ^ 2 *
          (ProbabilityTheory.poissonMeasure r {n : ℕ | (n : ℝ) < ρ * V / 2}).toReal ≤ ρ * V :=
        (mul_le_mul_of_nonneg_left hm ht2.le).trans hcheb
      rw [le_div_iff₀ hρV_pos]
      nlinarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top (ProbabilityTheory.poissonMeasure r) _)]
    exact ENNReal.ofReal_le_ofReal hreal
  refine hsum_le.trans ?_
  calc
    (∑' n : ℕ, if (n : ℝ) < ρ * V / 2 then ENNReal.ofReal (poissonWeight ρ V n) else 0) + B
        ≤ ENNReal.ofReal (4 / (ρ * V)) + ENNReal.ofReal (2 * (k : ℝ) ^ 2 / (ρ * V * δ ^ 2)) :=
          add_le_add htail le_rfl
    _ = ENNReal.ofReal (4 / (ρ * V) + 2 * (k : ℝ) ^ 2 / (ρ * V * δ ^ 2)) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ = ENNReal.ofReal (Ctot * ρ⁻¹) := by
          congr 1
          dsimp only [Ctot]
          field_simp [hρ_pos.ne', hV_pos.ne', hδ.ne']

private theorem exists_pairwise_discriminator
    {Ω₁ Ω₂ : MinkowskiSpace → ℝ}
    (hΩ₁_cont : Continuous Ω₁) (hΩ₂_cont : Continuous Ω₂)
    (hΩ₁_pos : ∀ x, 0 < Ω₁ x) (hΩ₂_pos : ∀ x, 0 < Ω₂ x)
    (hΩ₁_fin : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤)
    (hΩ₂_fin : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₂ x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤)
    (hnoniso : ¬ ConformallyFlatIsometric Ω₁ Ω₂) :
    ∃ test : ℝ → (Σ k : ℕ, UnlabelledOrderTable k) → Bool,
      Tendsto
        (fun ρ : ℝ => unlabelledConformallyFlatPoissonLaw ρ Ω₁ {p | test ρ p = false})
        atTop (𝓝 0) ∧
      Tendsto
        (fun ρ : ℝ => unlabelledConformallyFlatPoissonLaw ρ Ω₂ {p | test ρ p = true})
        atTop (𝓝 0) := by
  classical
  let V₁ : ℝ := (CurvedVolumeMetricRecovery.lorentzianVolume
    (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ).toReal
  let V₂ : ℝ := (CurvedVolumeMetricRecovery.lorentzianVolume
    (fun x => Ω₂ x • CurvedNullToTensor.minkowskiMat) Set.univ).toReal
  have hV₁_pos : 0 < V₁ :=
    ENNReal.toReal_pos (lorentzianVolume_univ_pos hΩ₁_cont hΩ₁_pos).ne' hΩ₁_fin.ne
  have hV₂_pos : 0 < V₂ :=
    ENNReal.toReal_pos (lorentzianVolume_univ_pos hΩ₂_cont hΩ₂_pos).ne' hΩ₂_fin.ne
  by_cases hVeq : V₁ = V₂
  · have hlaw_ne :
        unlabelledConformallyFlatPoissonLaw 1 Ω₁ ≠
          unlabelledConformallyFlatPoissonLaw 1 Ω₂ := by
      intro heq
      exact hnoniso ((conformallyFlat_unlabelled_poissonSprinkling_iff_isometry
        one_pos hΩ₁_cont hΩ₂_cont hΩ₁_pos hΩ₂_pos hΩ₁_fin hΩ₂_fin).1 heq)
    have hex : ∃ x : Σ k : ℕ, UnlabelledOrderTable k,
        unlabelledConformallyFlatPoissonLaw 1 Ω₁ {x} ≠
          unlabelledConformallyFlatPoissonLaw 1 Ω₂ {x} := by
      by_contra hall
      push Not at hall
      exact hlaw_ne (measure_ext_of_singleton_sigma_unlabelled hall)
    obtain ⟨⟨k, P₀⟩, hne_sing⟩ := hex
    unfold unlabelledConformallyFlatPoissonLaw at hne_sing
    rw [unlabelledPoissonOrderTableLaw_singleton,
      unlabelledPoissonOrderTableLaw_singleton] at hne_sing
    change ENNReal.ofReal (poissonWeight 1 V₁ k) *
        unlabelledConformallyFlatOrderTableLaw Ω₁ k {P₀} ≠
      ENNReal.ofReal (poissonWeight 1 V₂ k) *
        unlabelledConformallyFlatOrderTableLaw Ω₂ k {P₀} at hne_sing
    rw [hVeq] at hne_sing
    have hpat_ne : unlabelledConformallyFlatOrderTableLaw Ω₁ k {P₀} ≠
        unlabelledConformallyFlatOrderTableLaw Ω₂ k {P₀} := fun h =>
      hne_sing (by rw [h])
    have : IsProbabilityMeasure (unlabelledConformallyFlatOrderTableLaw Ω₁ k) :=
      unlabelledConformallyFlatOrderTableLaw_isProbability hΩ₁_cont hΩ₁_pos hΩ₁_fin k
    have : IsProbabilityMeasure (unlabelledConformallyFlatOrderTableLaw Ω₂ k) :=
      unlabelledConformallyFlatOrderTableLaw_isProbability hΩ₂_cont hΩ₂_pos hΩ₂_fin k
    let p₁ : ℝ := (unlabelledConformallyFlatOrderTableLaw Ω₁ k {P₀}).toReal
    let p₂ : ℝ := (unlabelledConformallyFlatOrderTableLaw Ω₂ k {P₀}).toReal
    have hp_ne : p₁ ≠ p₂ := fun h =>
      hpat_ne ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h)
    let δ : ℝ := |p₁ - p₂| / 3
    have hδ : 0 < δ := div_pos (abs_pos.2 (sub_ne_zero.2 hp_ne)) (by norm_num)
    obtain ⟨U, hU⟩ := exists_ustat_concentrating_on_pattern k P₀
    refine ⟨fun _ q => decide (|U q.1 q.2 - p₁| ≤ δ), ?_, ?_⟩
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (hU Ω₁ hΩ₁_cont hΩ₁_pos hΩ₁_fin δ hδ) (Eventually.of_forall fun _ => bot_le) ?_
      refine Eventually.of_forall fun ρ => measure_mono fun q hq => ?_
      simp only [Set.mem_ofPred_eq, decide_eq_false_iff_not, not_le] at hq ⊢
      exact hq.le
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (hU Ω₂ hΩ₂_cont hΩ₂_pos hΩ₂_fin δ hδ) (Eventually.of_forall fun _ => bot_le) ?_
      refine Eventually.of_forall fun ρ => measure_mono fun q hq => ?_
      simp only [Set.mem_ofPred_eq, decide_eq_true_eq] at hq ⊢
      change δ ≤ |U q.1 q.2 - p₂|
      have htri : |p₁ - p₂| ≤ |U q.1 q.2 - p₁| + |U q.1 q.2 - p₂| := by
        have heq : p₁ - p₂ = -(U q.1 q.2 - p₁) + (U q.1 q.2 - p₂) := by ring
        calc
          |p₁ - p₂| = |-(U q.1 q.2 - p₁) + (U q.1 q.2 - p₂)| := by rw [heq]
          _ ≤ |-(U q.1 q.2 - p₁)| + |U q.1 q.2 - p₂| := abs_add_le _ _
          _ = |U q.1 q.2 - p₁| + |U q.1 q.2 - p₂| := by rw [abs_neg]
      have hδ3 : |p₁ - p₂| = 3 * δ := by dsimp only [δ]; ring
      linarith
  · let δ : ℝ := |V₁ - V₂| / 3
    have hδ : 0 < δ := div_pos (abs_pos.2 (sub_ne_zero.2 hVeq)) (by norm_num)
    let test : ℝ → (Σ k : ℕ, UnlabelledOrderTable k) → Bool :=
      fun ρ p => decide (|(p.1 : ℝ) - ρ * V₁| ≤ ρ * δ)
    have hbound : ∀ (Ω : MinkowskiSpace → ℝ),
        Continuous Ω → (∀ x, 0 < Ω x) →
        CurvedVolumeMetricRecovery.lorentzianVolume
          (fun x => Ω x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤ →
        Tendsto
          (fun ρ : ℝ =>
            unlabelledConformallyFlatPoissonLaw ρ Ω
              {p | ρ * δ ≤ |(p.1 : ℝ) - ρ *
                (CurvedVolumeMetricRecovery.lorentzianVolume
                  (fun x => Ω x • CurvedNullToTensor.minkowskiMat) Set.univ).toReal|})
          atTop (𝓝 0) := by
      intro Ω hΩc hΩp hΩf
      let V : ℝ := (CurvedVolumeMetricRecovery.lorentzianVolume
        (fun x => Ω x • CurvedNullToTensor.minkowskiMat) Set.univ).toReal
      have hV_pos : 0 < V := ENNReal.toReal_pos (lorentzianVolume_univ_pos hΩc hΩp).ne' hΩf.ne
      have htend : Tendsto (fun ρ : ℝ => ENNReal.ofReal ((V / δ ^ 2) * ρ⁻¹)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun ρ : ℝ => (V / δ ^ 2) * ρ⁻¹) atTop (𝓝 ((V / δ ^ 2) * 0)) :=
          tendsto_const_nhds.mul tendsto_inv_atTop_zero
        simpa [mul_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
        (Eventually.of_forall fun _ => bot_le) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
      have hmap_fst :
          (unlabelledConformallyFlatPoissonLaw ρ Ω).map Sigma.fst =
            ProbabilityTheory.poissonMeasure (Real.toNNReal (ρ * V)) :=
        unlabelledPoissonOrderTableLaw_map_fst hρ.le hV_pos.le
          (conformallyFlatOrderTableLaw_isProbability hΩc hΩp hΩf)
      have heq_set : unlabelledConformallyFlatPoissonLaw ρ Ω
            {p | ρ * δ ≤ |(p.1 : ℝ) - ρ * V|} =
          ProbabilityTheory.poissonMeasure (Real.toNNReal (ρ * V))
            {n : ℕ | ρ * δ ≤ |(n : ℝ) - ρ * V|} := by
        rw [← hmap_fst, Measure.map_apply measurable_sigma_fst MeasurableSet.of_discrete]
        rfl
      rw [heq_set]
      have hcheb := poissonMeasure_chebyshev (Real.toNNReal (ρ * V)) (mul_pos hρ hδ)
      rw [Real.coe_toNNReal _ (mul_nonneg hρ.le hV_pos.le)] at hcheb
      have hreal : (ProbabilityTheory.poissonMeasure (Real.toNNReal (ρ * V))
            {n : ℕ | ρ * δ ≤ |(n : ℝ) - ρ * V|}).toReal ≤ (V / δ ^ 2) * ρ⁻¹ := by
        have hpos : 0 < (ρ * δ) ^ 2 := sq_pos_of_pos (mul_pos hρ hδ)
        have h1 : (ProbabilityTheory.poissonMeasure (Real.toNNReal (ρ * V))
            {n : ℕ | ρ * δ ≤ |(n : ℝ) - ρ * V|}).toReal ≤ (ρ * V) / (ρ * δ) ^ 2 :=
          (le_div_iff₀' hpos).2 hcheb
        refine h1.trans_eq ?_
        field_simp [hρ.ne', hδ.ne']
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal hreal
    refine ⟨test, ?_, ?_⟩
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (hbound Ω₁ hΩ₁_cont hΩ₁_pos hΩ₁_fin) (Eventually.of_forall fun _ => bot_le) ?_
      refine Eventually.of_forall fun ρ => measure_mono fun p hp => ?_
      simp only [Set.mem_ofPred_eq, test, decide_eq_false_iff_not, not_le] at hp ⊢
      exact hp.le
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (hbound Ω₂ hΩ₂_cont hΩ₂_pos hΩ₂_fin) (Eventually.of_forall fun _ => bot_le) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
      refine measure_mono fun p hp => ?_
      simp only [Set.mem_ofPred_eq, test, decide_eq_true_eq] at hp ⊢
      change ρ * δ ≤ |(p.1 : ℝ) - ρ * V₂|
      have htri : |ρ * V₁ - ρ * V₂| ≤ |(p.1 : ℝ) - ρ * V₁| + |(p.1 : ℝ) - ρ * V₂| := by
        have heq : ρ * V₁ - ρ * V₂ = -((p.1 : ℝ) - ρ * V₁) + ((p.1 : ℝ) - ρ * V₂) := by ring
        calc
          |ρ * V₁ - ρ * V₂| = |-((p.1 : ℝ) - ρ * V₁) + ((p.1 : ℝ) - ρ * V₂)| := by rw [heq]
          _ ≤ |-((p.1 : ℝ) - ρ * V₁)| + |(p.1 : ℝ) - ρ * V₂| := abs_add_le _ _
          _ = |(p.1 : ℝ) - ρ * V₁| + |(p.1 : ℝ) - ρ * V₂| := by rw [abs_neg]
      have hgap : |ρ * V₁ - ρ * V₂| = 3 * (ρ * δ) := by
        rw [← mul_sub, abs_mul, abs_of_pos hρ]
        dsimp only [δ]
        ring
      linarith [mul_pos hρ hδ]

private theorem prob_fin2_error_sum_eq_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (c : α → Fin 2)
    (hm : MeasurableSet {x : α | c x ≠ 0}) :
    μ {x | c x ≠ 0} + μ {x | c x ≠ 1} = 1 ∧
      ∃ i : Fin 2, ENNReal.ofReal (1 / 2) ≤ μ {x | c x ≠ i} := by
  have hcompl : {x : α | c x ≠ 1} = {x : α | c x ≠ 0}ᶜ := by
    ext x
    generalize h : c x = b
    fin_cases b <;> simp [h]
  have hsum : μ {x | c x ≠ 0} + μ {x | c x ≠ 1} = 1 := by
    rw [hcompl, measure_add_measure_compl hm, measure_univ]
  refine ⟨hsum, ?_⟩
  by_contra hlt
  push Not at hlt
  have h0 := hlt 0
  have h1 := hlt 1
  have hadd : μ {x | c x ≠ 0} + μ {x | c x ≠ 1} <
      ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) :=
    ENNReal.add_lt_add h0 h1
  rw [hsum, ← ENNReal.ofReal_add (by norm_num) (by norm_num)] at hadd
  norm_num at hadd

private theorem lorentzianVolume_gaussian_diag (c : Fin 4 → ℝ)
    (hc : ∀ a, 0 < c a) (hprod : ∏ a : Fin 4, c a = 1) :
    CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x : MinkowskiSpace =>
        Real.exp (-(∑ a : Fin 4, c a * (x a) ^ 2)) • CurvedNullToTensor.minkowskiMat) Set.univ =
    ENNReal.ofReal (Real.pi ^ 2 / 4) := by
  unfold CurvedVolumeMetricRecovery.lorentzianVolume
  rw [Measure.restrict_univ]
  let f : Fin 4 → ℝ → ℝ := fun a t => Real.exp (-(2 * c a) * t ^ 2)
  have hpt : ∀ x : MinkowskiSpace,
      ENNReal.ofReal (CurvedVolumeMetricRecovery.volDensity
        (fun z : MinkowskiSpace =>
          Real.exp (-(∑ a : Fin 4, c a * (z a) ^ 2)) • CurvedNullToTensor.minkowskiMat) x) =
        ENNReal.ofReal (∏ a : Fin 4, f a (x a)) := by
    intro x
    rw [volDensity_conformal4 (Real.exp_pos _)]
    congr 1
    dsimp only [f]
    rw [← Real.exp_natCast_mul, ← Real.exp_sum]
    congr 1
    simp only [Nat.cast_ofNat, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  simp_rw [hpt]
  have hint : Integrable (fun x : MinkowskiSpace => ∏ a : Fin 4, f a (x a)) volume :=
    MeasureTheory.Integrable.fin_nat_prod (n := 4) (μ := fun _ => (volume : Measure ℝ))
      (f := f) fun a => integrable_exp_neg_mul_sq (by linarith [hc a])
  have hnn : 0 ≤ᵐ[volume] fun x : MinkowskiSpace => ∏ a : Fin 4, f a (x a) :=
    ae_of_all _ fun x => Finset.prod_nonneg fun a _ => (Real.exp_pos _).le
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  change ∫ x : Fin 4 → ℝ, ∏ a : Fin 4, f a (x a) ∂(Measure.pi fun _ : Fin 4 => volume) = _
  rw [MeasureTheory.integral_fintype_prod_eq_prod f]
  have hgauss : ∏ a : Fin 4, ∫ t : ℝ, f a t = ∏ a : Fin 4, Real.sqrt (Real.pi / (2 * c a)) :=
    Finset.prod_congr rfl fun a _ => integral_gaussian (2 * c a)
  rw [hgauss, Fin.prod_univ_four]
  rw [Fin.prod_univ_four] at hprod
  have hnn0 : 0 ≤ Real.pi / (2 * c 0) := div_nonneg Real.pi_pos.le (by linarith [hc 0])
  have hnn1 : 0 ≤ Real.pi / (2 * c 1) := div_nonneg Real.pi_pos.le (by linarith [hc 1])
  have hnn2 : 0 ≤ Real.pi / (2 * c 2) := div_nonneg Real.pi_pos.le (by linarith [hc 2])
  rw [← Real.sqrt_mul hnn0, ← Real.sqrt_mul (mul_nonneg hnn0 hnn1),
    ← Real.sqrt_mul (mul_nonneg (mul_nonneg hnn0 hnn1) hnn2)]
  have harg : Real.pi / (2 * c 0) * (Real.pi / (2 * c 1)) * (Real.pi / (2 * c 2)) *
      (Real.pi / (2 * c 3)) = (Real.pi ^ 2 / 4) ^ 2 := by
    have hden : (2 * c 0) * (2 * c 1) * (2 * c 2) * (2 * c 3) = 16 := by
      calc
        (2 * c 0) * (2 * c 1) * (2 * c 2) * (2 * c 3)
            = 16 * (c 0 * c 1 * c 2 * c 3) := by ring
        _ = 16 * 1 := by rw [hprod]
        _ = 16 := mul_one 16
    calc
      Real.pi / (2 * c 0) * (Real.pi / (2 * c 1)) * (Real.pi / (2 * c 2)) *
          (Real.pi / (2 * c 3))
          = Real.pi ^ 4 / ((2 * c 0) * (2 * c 1) * (2 * c 2) * (2 * c 3)) := by ring
      _ = Real.pi ^ 4 / 16 := by rw [hden]
      _ = (Real.pi ^ 2 / 4) ^ 2 := by ring
  rw [harg, Real.sqrt_sq (by positivity)]

theorem singleOrder_identifies_finite_conformallyFlat_family
    {m : ℕ} (hm : 0 < m)
    (Ω : Fin m → MinkowskiSpace → ℝ)
    (hΩ_cont : ∀ i, Continuous (Ω i))
    (hΩ_pos : ∀ i x, 0 < Ω i x)
    (hΩ_fin : ∀ i,
      CurvedVolumeMetricRecovery.lorentzianVolume
        (fun x => Ω i x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤)
    (hΩ_noniso : ∀ i j, i ≠ j → ¬ ConformallyFlatIsometric (Ω i) (Ω j)) :
    (∀ ρ : ℝ, 0 ≤ ρ → ∀ i : Fin m,
      IsProbabilityMeasure (unlabelledConformallyFlatPoissonLaw ρ (Ω i))) ∧
    ∃ classify : ℝ → (Σ k : ℕ, UnlabelledOrderTable k) → Fin m,
      (∀ ρ : ℝ, Measurable (classify ρ)) ∧
      ∀ i : Fin m,
        Tendsto
          (fun ρ : ℝ =>
            unlabelledConformallyFlatPoissonLaw ρ (Ω i) {p | classify ρ p ≠ i})
          atTop (𝓝 0) ∧
        Tendsto
          (fun ρ : ℝ =>
            unlabelledConformallyFlatPoissonLaw ρ (Ω i) {p | classify ρ p = i})
          atTop (𝓝 1) := by
  classical
  have hprob : ∀ ρ : ℝ, 0 ≤ ρ → ∀ i : Fin m,
      IsProbabilityMeasure (unlabelledConformallyFlatPoissonLaw ρ (Ω i)) :=
    fun ρ hρ i =>
      unlabelledConformallyFlatPoissonLaw_isProbability hρ (hΩ_cont i) (hΩ_pos i) (hΩ_fin i)
  refine ⟨hprob, ?_⟩
  have hpair : ∀ (i j : Fin m),
      ∃ test : ℝ → (Σ k : ℕ, UnlabelledOrderTable k) → Bool,
        i ≠ j →
          Tendsto
            (fun ρ : ℝ => unlabelledConformallyFlatPoissonLaw ρ (Ω i) {p | test ρ p = false})
            atTop (𝓝 0) ∧
          Tendsto
            (fun ρ : ℝ => unlabelledConformallyFlatPoissonLaw ρ (Ω j) {p | test ρ p = true})
            atTop (𝓝 0) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨fun _ _ => true, fun h => (h hij).elim⟩
    · obtain ⟨test, h1, h2⟩ := exists_pairwise_discriminator
        (hΩ_cont i) (hΩ_cont j) (hΩ_pos i) (hΩ_pos j) (hΩ_fin i) (hΩ_fin j) (hΩ_noniso i j hij)
      exact ⟨test, fun _ => ⟨h1, h2⟩⟩
  choose test htest using hpair
  let wins : ℝ → (Σ k : ℕ, UnlabelledOrderTable k) → Fin m → Prop :=
    fun ρ p i => ∀ j : Fin m, j ≠ i → test i j ρ p = true ∧ test j i ρ p = false
  let classify : ℝ → (Σ k : ℕ, UnlabelledOrderTable k) → Fin m :=
    fun ρ p => if h : ∃ i : Fin m, wins ρ p i then Classical.choose h else ⟨0, hm⟩
  refine ⟨classify, fun ρ => measurable_from_sigma_unlabelled (classify ρ), fun i => ?_⟩
  have herr_sub : ∀ ρ : ℝ,
      {p | classify ρ p ≠ i} ⊆
        ⋃ j ∈ Finset.univ.erase i,
          ({p | test i j ρ p = false} ∪ {p | test j i ρ p = true}) := by
    intro ρ p hp
    by_contra hnot
    simp only [Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, Set.mem_union,
      Set.mem_ofPred_eq, not_exists, not_or] at hnot
    have hwin_i : wins ρ p i := by
      intro j hji
      obtain ⟨h1, h2⟩ := hnot j hji
      exact ⟨Bool.eq_true_of_not_eq_false h1, Bool.eq_false_of_not_eq_true h2⟩
    have hex : ∃ i' : Fin m, wins ρ p i' := ⟨i, hwin_i⟩
    have hwin_c : wins ρ p (Classical.choose hex) := Classical.choose_spec hex
    have heq : Classical.choose hex = i := by
      by_contra hne
      have h1 := (hwin_i (Classical.choose hex) hne).2
      have h2 := (hwin_c i (Ne.symm hne)).1
      rw [h1] at h2
      exact Bool.false_ne_true h2
    have hc : classify ρ p = i := by
      dsimp only [classify]
      simp only [hex, ↓reduceDIte, heq]
    exact hp hc
  have herr_tend : Tendsto
      (fun ρ : ℝ => unlabelledConformallyFlatPoissonLaw ρ (Ω i) {p | classify ρ p ≠ i})
      atTop (𝓝 0) := by
    have hsum_tend_all : ∀ S : Finset (Fin m), (∀ j ∈ S, j ≠ i) →
        Tendsto
          (fun ρ : ℝ => ∑ j ∈ S,
            (unlabelledConformallyFlatPoissonLaw ρ (Ω i) {p | test i j ρ p = false} +
              unlabelledConformallyFlatPoissonLaw ρ (Ω i) {p | test j i ρ p = true}))
          atTop (𝓝 0) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        simp
      | @insert a s has ih =>
        intro hne
        have hai : a ≠ i := hne a (Finset.mem_insert_self a s)
        have hs : ∀ j ∈ s, j ≠ i := fun j hj => hne j (Finset.mem_insert_of_mem hj)
        have ha_t := (htest i a (Ne.symm hai)).1.add (htest a i hai).2
        simpa [Finset.sum_insert has] using ha_t.add (ih hs)
    have hsum_tend := hsum_tend_all (Finset.univ.erase i) fun j hj => (Finset.mem_erase.1 hj).1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
      (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun ρ => ?_)
    calc
      unlabelledConformallyFlatPoissonLaw ρ (Ω i) {p | classify ρ p ≠ i}
          ≤ unlabelledConformallyFlatPoissonLaw ρ (Ω i)
              (⋃ j ∈ Finset.univ.erase i,
                ({p | test i j ρ p = false} ∪ {p | test j i ρ p = true})) :=
            measure_mono (herr_sub ρ)
      _ ≤ ∑ j ∈ Finset.univ.erase i,
            unlabelledConformallyFlatPoissonLaw ρ (Ω i)
              ({p | test i j ρ p = false} ∪ {p | test j i ρ p = true}) :=
            MeasureTheory.measure_biUnion_finset_le _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i,
            (unlabelledConformallyFlatPoissonLaw ρ (Ω i) {p | test i j ρ p = false} +
              unlabelledConformallyFlatPoissonLaw ρ (Ω i) {p | test j i ρ p = true}) :=
            Finset.sum_le_sum fun j _ => measure_union_le _ _
  refine ⟨herr_tend, ?_⟩
  have h1_tend : Tendsto
      (fun ρ : ℝ => (1 : ℝ≥0∞) -
        unlabelledConformallyFlatPoissonLaw ρ (Ω i) {p | classify ρ p ≠ i})
      atTop (𝓝 (1 - 0)) :=
    (ENNReal.tendsto_sub (a := (1 : ℝ≥0∞)) (b := 0) (Or.inr ENNReal.zero_ne_top)).comp
      (tendsto_const_nhds.prodMk_nhds herr_tend)
  rw [tsub_zero] at h1_tend
  refine h1_tend.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with ρ hρ
  have : IsProbabilityMeasure (unlabelledConformallyFlatPoissonLaw ρ (Ω i)) := hprob ρ hρ i
  have hcompl : {p | classify ρ p = i} = {p | classify ρ p ≠ i}ᶜ := by
    ext p; simp
  rw [hcompl, MeasureTheory.prob_compl_eq_one_sub (measurableSet_sigma_discrete _)]

private theorem gaussian_iso_aniso_volumes :
    let Ω₀ : MinkowskiSpace → ℝ := fun x => Real.exp (-(∑ a : Fin 4, (x a) ^ 2))
    let Ω_aniso : MinkowskiSpace → ℝ :=
      fun x => Real.exp (-((x 0) ^ 2 + 4 * (x 1) ^ 2 + (1 / 4 : ℝ) * (x 2) ^ 2 + (x 3) ^ 2))
    CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₀ x • CurvedNullToTensor.minkowskiMat) Set.univ =
      ENNReal.ofReal (Real.pi ^ 2 / 4) ∧
    CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω_aniso x • CurvedNullToTensor.minkowskiMat) Set.univ =
      ENNReal.ofReal (Real.pi ^ 2 / 4) := by
  intro Ω₀ Ω_aniso
  constructor
  · have hdiag := lorentzianVolume_gaussian_diag (fun _ : Fin 4 => (1 : ℝ))
      (fun _ => (by positivity : (0 : ℝ) < 1)) (by simp)
    have hfun : (fun x : MinkowskiSpace =>
        Real.exp (-(∑ a : Fin 4, (1 : ℝ) * (x a) ^ 2)) •
          (CurvedNullToTensor.minkowskiMat : Matrix (Fin 4) (Fin 4) ℝ)) =
        fun x => Ω₀ x • (CurvedNullToTensor.minkowskiMat : Matrix (Fin 4) (Fin 4) ℝ) := by
      funext x; simp [Ω₀]
    rwa [hfun] at hdiag
  · let c : Fin 4 → ℝ := ![1, 4, 1 / 4, 1]
    have hc : ∀ a : Fin 4, 0 < c a := fun a => by fin_cases a <;> norm_num [c]
    have hprod : ∏ a : Fin 4, c a = 1 := by
      rw [Fin.prod_univ_four]
      norm_num [c]
    have hdiag := lorentzianVolume_gaussian_diag c hc hprod
    have hfun : (fun x : MinkowskiSpace =>
        Real.exp (-(∑ a : Fin 4, c a * (x a) ^ 2)) •
          (CurvedNullToTensor.minkowskiMat : Matrix (Fin 4) (Fin 4) ℝ)) =
        fun x => Ω_aniso x • (CurvedNullToTensor.minkowskiMat : Matrix (Fin 4) (Fin 4) ℝ) := by
      funext x
      congr 1
      dsimp only [Ω_aniso, c]
      rw [Fin.sum_univ_four]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    rwa [hfun] at hdiag

private theorem gaussian_iso_aniso_not_isometric :
    let Ω₀ : MinkowskiSpace → ℝ := fun x => Real.exp (-(∑ a : Fin 4, (x a) ^ 2))
    let Ω_aniso : MinkowskiSpace → ℝ :=
      fun x => Real.exp (-((x 0) ^ 2 + 4 * (x 1) ^ 2 + (1 / 4 : ℝ) * (x 2) ^ 2 + (x 3) ^ 2))
    ¬ ConformallyFlatIsometric Ω₀ Ω_aniso := by
  intro Ω₀ Ω_aniso hiso
  have hΩ₀_cont : Continuous Ω₀ := by dsimp only [Ω₀]; fun_prop
  have hΩa_cont : Continuous Ω_aniso := by dsimp only [Ω_aniso]; fun_prop
  have hΩ₀_pos : ∀ x, 0 < Ω₀ x := fun _ => Real.exp_pos _
  have hΩa_pos : ∀ x, 0 < Ω_aniso x := fun _ => Real.exp_pos _
  obtain ⟨hV₀_eq, hVa_eq⟩ := gaussian_iso_aniso_volumes
  have hΩ₀_fin : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₀ x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤ := by
    rw [hV₀_eq]; exact ENNReal.ofReal_lt_top
  have hΩa_fin : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω_aniso x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤ := by
    rw [hVa_eq]; exact ENNReal.ofReal_lt_top
  have hlaw : unlabelledConformallyFlatPoissonLaw 1 Ω₀ =
      unlabelledConformallyFlatPoissonLaw 1 Ω_aniso :=
    (conformallyFlat_unlabelled_poissonSprinkling_iff_isometry
      one_pos hΩ₀_cont hΩa_cont hΩ₀_pos hΩa_pos hΩ₀_fin hΩa_fin).2 hiso
  obtain ⟨c, hc, L, hL, a, hΩeq⟩ :=
    (conformallyFlat_unlabelled_poissonSprinkling_iff_lorentz_dilation_isometry
      one_pos hΩ₀_cont hΩa_cont hΩ₀_pos hΩa_pos hΩ₀_fin hΩa_fin).1 hlaw
  let e := hL.toLinearEquiv
  let x0 : MinkowskiSpace := e.symm (c⁻¹ • (-a))
  have hx0_map : c • L x0 + a = 0 := by
    change c • e (e.symm (c⁻¹ • (-a))) + a = 0
    rw [e.apply_symm_apply, smul_inv_smul₀ hc.ne', neg_add_cancel]
  have h0_eq := hΩeq x0
  rw [hx0_map] at h0_eq
  have hΩa0 : Ω_aniso 0 = 1 := by simp [Ω_aniso]
  have hΩ₀_le : Ω₀ x0 ≤ 1 := by
    dsimp only [Ω₀]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hc2_le : c ^ 2 ≤ 1 := by rw [hΩa0, mul_one] at h0_eq; linarith
  have hat0 := hΩeq 0
  have hL0 : c • L 0 + a = a := by simp
  rw [hL0] at hat0
  have hΩ₀0 : Ω₀ 0 = 1 := by simp [Ω₀]
  have hΩa_le : Ω_aniso a ≤ 1 := by
    dsimp only [Ω_aniso]
    exact Real.exp_le_one_iff.2 (by
      have hnn : 0 ≤ (a 0) ^ 2 + 4 * (a 1) ^ 2 + (1 / 4 : ℝ) * (a 2) ^ 2 + (a 3) ^ 2 := by
        positivity
      linarith)
  have hc2_ge : 1 ≤ c ^ 2 := by
    rw [hΩ₀0] at hat0
    nlinarith [sq_nonneg c]
  have hc2_eq : c ^ 2 = 1 := le_antisymm hc2_le hc2_ge
  have hc1 : c = 1 := (pow_eq_one_iff_of_nonneg hc.le two_ne_zero).1 hc2_eq
  have ha_one : Ω_aniso a = 1 := by rw [hc2_eq, one_mul, hΩ₀0] at hat0; exact hat0
  have ha_zero_sum : (a 0) ^ 2 + 4 * (a 1) ^ 2 + (1 / 4 : ℝ) * (a 2) ^ 2 + (a 3) ^ 2 = 0 := by
    have h1 : Real.exp (-((a 0) ^ 2 + 4 * (a 1) ^ 2 + (1 / 4 : ℝ) * (a 2) ^ 2 + (a 3) ^ 2)) =
        Real.exp 0 := by simpa [Ω_aniso] using ha_one
    linarith [Real.exp_injective h1]
  have ha0 : a = 0 := by
    have h0 : a 0 = 0 := by
      nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2), sq_nonneg (a 3)]
    have h1 : a 1 = 0 := by
      nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2), sq_nonneg (a 3)]
    have h2 : a 2 = 0 := by
      nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2), sq_nonneg (a 3)]
    have h3 : a 3 = 0 := by
      nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2), sq_nonneg (a 3)]
    funext k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  let x2 : MinkowskiSpace := e.symm (Pi.single 2 1)
  have hLx2 : L x2 = Pi.single 2 1 := e.apply_symm_apply (Pi.single 2 1)
  have hx2_eq := hΩeq x2
  rw [hc2_eq, one_mul, hc1, one_smul, ha0, add_zero, hLx2] at hx2_eq
  have hquad_eq :
      ((Pi.single 2 (1 : ℝ) : MinkowskiSpace) 0) ^ 2 +
        4 * ((Pi.single 2 (1 : ℝ) : MinkowskiSpace) 1) ^ 2 +
        (1 / 4 : ℝ) * ((Pi.single 2 (1 : ℝ) : MinkowskiSpace) 2) ^ 2 +
        ((Pi.single 2 (1 : ℝ) : MinkowskiSpace) 3) ^ 2 =
      ∑ k : Fin 4, (x2 k) ^ 2 := by
    have hexp := Real.exp_injective hx2_eq
    linarith
  have hsum_x2 : (x2 0) ^ 2 + (x2 1) ^ 2 + (x2 2) ^ 2 + (x2 3) ^ 2 = 1 / 4 := by
    rw [Fin.sum_univ_four] at hquad_eq
    have hp0 : (Pi.single 2 (1 : ℝ) : MinkowskiSpace) 0 = 0 := by simp
    have hp1 : (Pi.single 2 (1 : ℝ) : MinkowskiSpace) 1 = 0 := by simp
    have hp2 : (Pi.single 2 (1 : ℝ) : MinkowskiSpace) 2 = 1 := by simp
    have hp3 : (Pi.single 2 (1 : ℝ) : MinkowskiSpace) 3 = 0 := by simp
    rw [hp0, hp1, hp2, hp3] at hquad_eq
    linarith
  have hmink : AlexandrovZeeman.minkowskiInner x2 x2 = 1 := by
    rw [← hL.1 x2 x2, hLx2]
    unfold AlexandrovZeeman.minkowskiInner
    simp [Fin.sum_univ_four]
  unfold AlexandrovZeeman.minkowskiInner at hmink
  have herase : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
  rw [herase] at hmink
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true] at hmink
  nlinarith [sq_nonneg (x2 0)]

private theorem homothety_gaussian_controls :
    let Ω₀ : MinkowskiSpace → ℝ := fun x => Real.exp (-(∑ a : Fin 4, (x a) ^ 2))
    let Ω_hom : Fin 2 → MinkowskiSpace → ℝ := ![Ω₀, fun x => 2 * Ω₀ x]
    (∀ i, Continuous (Ω_hom i)) ∧
    (∀ i x, 0 < Ω_hom i x) ∧
    (∀ i, CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω_hom i x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤) ∧
    (∀ i j, i ≠ j → ¬ ConformallyFlatIsometric (Ω_hom i) (Ω_hom j)) ∧
    (∀ c : (Σ k : ℕ, UnlabelledOrderTable k) → Fin 2,
      (∀ ρ : ℝ, 0 < ρ →
        unlabelledConformallyFlatPoissonLaw (4 * ρ) (Ω_hom 0) {p | c p ≠ 0} +
          unlabelledConformallyFlatPoissonLaw ρ (Ω_hom 1) {p | c p ≠ 1} = 1) ∧
      ¬ ∀ i : Fin 2,
        Tendsto
          (fun ρ : ℝ =>
            unlabelledConformallyFlatPoissonLaw ρ (Ω_hom i) {p | c p ≠ i})
          atTop (𝓝 0)) := by
  intro Ω₀ Ω_hom
  obtain ⟨hh1_p, hh2_p, hh1_c, hh2_c, hh1_f, hh2_f, hh_unlab, hh_V2, -, -, hh_no_iso⟩ :=
    fixed_k_unlabelled_not_enough_for_isometry
  have hΩ_hom_noniso : ∀ i j : Fin 2, i ≠ j → ¬ ConformallyFlatIsometric (Ω_hom i) (Ω_hom j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hh_no_iso
    · intro hiso
      have hlaw := (conformallyFlat_unlabelled_poissonSprinkling_iff_isometry
        one_pos hh2_c hh1_c hh2_p hh1_p hh2_f hh1_f).2 hiso
      exact hh_no_iso ((conformallyFlat_unlabelled_poissonSprinkling_iff_isometry
        one_pos hh1_c hh2_c hh1_p hh2_p hh1_f hh2_f).1 hlaw.symm)
    · exact (hij rfl).elim
  have hhom_law : ∀ ρ : ℝ, 0 < ρ →
      unlabelledConformallyFlatPoissonLaw (4 * ρ) (Ω_hom 0) =
        unlabelledConformallyFlatPoissonLaw ρ (Ω_hom 1) := by
    intro ρ _
    refine measure_ext_of_singleton_sigma_unlabelled ?_
    rintro ⟨k, q⟩
    change unlabelledConformallyFlatPoissonLaw (4 * ρ) Ω₀ {⟨k, q⟩} =
      unlabelledConformallyFlatPoissonLaw ρ (fun x => 2 * Ω₀ x) {⟨k, q⟩}
    unfold unlabelledConformallyFlatPoissonLaw
    rw [unlabelledPoissonOrderTableLaw_singleton, unlabelledPoissonOrderTableLaw_singleton]
    have hV2_real :
        (CurvedVolumeMetricRecovery.lorentzianVolume
          (fun x => (2 * Ω₀ x) • CurvedNullToTensor.minkowskiMat) Set.univ).toReal =
        4 * (CurvedVolumeMetricRecovery.lorentzianVolume
          (fun x => Ω₀ x • CurvedNullToTensor.minkowskiMat) Set.univ).toReal := by
      rw [hh_V2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
    have hrate : (4 * ρ) * (CurvedVolumeMetricRecovery.lorentzianVolume
          (fun x => Ω₀ x • CurvedNullToTensor.minkowskiMat) Set.univ).toReal =
        ρ * (CurvedVolumeMetricRecovery.lorentzianVolume
          (fun x => (2 * Ω₀ x) • CurvedNullToTensor.minkowskiMat) Set.univ).toReal := by
      rw [hV2_real]; ring
    have hw : poissonWeight (4 * ρ)
        (CurvedVolumeMetricRecovery.lorentzianVolume
          (fun x => Ω₀ x • CurvedNullToTensor.minkowskiMat) Set.univ).toReal k =
        poissonWeight ρ
        (CurvedVolumeMetricRecovery.lorentzianVolume
          (fun x => (2 * Ω₀ x) • CurvedNullToTensor.minkowskiMat) Set.univ).toReal k := by
      unfold poissonWeight
      rw [hrate]
    rw [hw]
    change ENNReal.ofReal _ * unlabelledConformallyFlatOrderTableLaw Ω₀ k {q} =
      ENNReal.ofReal _ * unlabelledConformallyFlatOrderTableLaw (fun x => 2 * Ω₀ x) k {q}
    rw [hh_unlab k]
  have hhom_ctrl : ∀ c : (Σ k : ℕ, UnlabelledOrderTable k) → Fin 2,
      (∀ ρ : ℝ, 0 < ρ →
        unlabelledConformallyFlatPoissonLaw (4 * ρ) (Ω_hom 0) {p | c p ≠ 0} +
          unlabelledConformallyFlatPoissonLaw ρ (Ω_hom 1) {p | c p ≠ 1} = 1) ∧
      ¬ ∀ i : Fin 2,
        Tendsto
          (fun ρ : ℝ =>
            unlabelledConformallyFlatPoissonLaw ρ (Ω_hom i) {p | c p ≠ i})
          atTop (𝓝 0) := by
    intro c
    have hsum1 : ∀ ρ : ℝ, 0 < ρ →
        unlabelledConformallyFlatPoissonLaw (4 * ρ) (Ω_hom 0) {p | c p ≠ 0} +
          unlabelledConformallyFlatPoissonLaw ρ (Ω_hom 1) {p | c p ≠ 1} = 1 := by
      intro ρ hρ
      have : IsProbabilityMeasure (unlabelledConformallyFlatPoissonLaw ρ (Ω_hom 1)) :=
        unlabelledConformallyFlatPoissonLaw_isProbability hρ.le hh2_c hh2_p hh2_f
      rw [hhom_law ρ hρ]
      exact (prob_fin2_error_sum_eq_one (unlabelledConformallyFlatPoissonLaw ρ (Ω_hom 1)) c
        (measurableSet_sigma_discrete _)).1
    refine ⟨hsum1, fun hcl => ?_⟩
    have h4 : Tendsto
        (fun ρ : ℝ => unlabelledConformallyFlatPoissonLaw (4 * ρ) (Ω_hom 0) {p | c p ≠ 0})
        atTop (𝓝 0) :=
      (hcl 0).comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
    have hsum0 : Tendsto
        (fun ρ : ℝ =>
          unlabelledConformallyFlatPoissonLaw (4 * ρ) (Ω_hom 0) {p | c p ≠ 0} +
            unlabelledConformallyFlatPoissonLaw ρ (Ω_hom 1) {p | c p ≠ 1})
        atTop (𝓝 (0 + 0)) := h4.add (hcl 1)
    rw [add_zero] at hsum0
    have hsum1_tend : Tendsto
        (fun ρ : ℝ =>
          unlabelledConformallyFlatPoissonLaw (4 * ρ) (Ω_hom 0) {p | c p ≠ 0} +
            unlabelledConformallyFlatPoissonLaw ρ (Ω_hom 1) {p | c p ≠ 1})
        atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
      exact (hsum1 ρ hρ).symm
    exact zero_ne_one (tendsto_nhds_unique hsum0 hsum1_tend)
  refine ⟨?_, ?_, ?_, hΩ_hom_noniso, hhom_ctrl⟩
  · intro i; fin_cases i
    · exact hh1_c
    · exact hh2_c
  · intro i x; fin_cases i
    · exact hh1_p x
    · exact hh2_p x
  · intro i; fin_cases i
    · exact hh1_f
    · exact hh2_f

private theorem iso_gaussian_controls :
    let Ω₀ : MinkowskiSpace → ℝ := fun x => Real.exp (-(∑ a : Fin 4, (x a) ^ 2))
    let Λ := (AlexandrovZeeman.boost01_isOrthochronousLorentz 1).toLinearEquiv
    let fInv : MinkowskiSpace → MinkowskiSpace :=
      fun y => Λ.symm ((2 : ℝ)⁻¹ • (y - ![1, 2, 3, 4]))
    let Ω_iso : Fin 2 → MinkowskiSpace → ℝ := ![Ω₀, fun y => (1 / 4 : ℝ) * Ω₀ (fInv y)]
    (Ω_iso 0 ≠ Ω_iso 1) ∧
    (∀ i, Continuous (Ω_iso i)) ∧
    (∀ i x, 0 < Ω_iso i x) ∧
    (∀ i, CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω_iso i x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤) ∧
    ConformallyFlatIsometric (Ω_iso 0) (Ω_iso 1) ∧
    (∀ ρ : ℝ, 0 < ρ → ∀ c : (Σ k : ℕ, UnlabelledOrderTable k) → Fin 2,
      unlabelledConformallyFlatPoissonLaw ρ (Ω_iso 0) {p | c p ≠ 0} +
        unlabelledConformallyFlatPoissonLaw ρ (Ω_iso 1) {p | c p ≠ 1} = 1 ∧
      ∃ i : Fin 2,
        ENNReal.ofReal (1 / 2) ≤
          unlabelledConformallyFlatPoissonLaw ρ (Ω_iso i) {p | c p ≠ i}) ∧
    (¬ ∃ classify : ℝ → (Σ k : ℕ, UnlabelledOrderTable k) → Fin 2,
      ∀ i : Fin 2,
        Tendsto
          (fun ρ : ℝ =>
            unlabelledConformallyFlatPoissonLaw ρ (Ω_iso i) {p | classify ρ p ≠ i})
          atTop (𝓝 0)) := by
  intro Ω₀ Λ fInv Ω_iso
  obtain ⟨hΩ1_p, hΩ2_p, hΩ1_c, hΩ2_c, -, hΩ_iso_ne, hfin1, hfin2, -, -, -, -, -,
    hbij, hsmooth, hhomeo, hfut, hiso_eq, -, -⟩ :=
    conformallyFlat_poissonSprinkling_recovery_witness (ρ := 1) one_pos
  have hiso_law : ∀ ρ : ℝ, 0 < ρ →
      unlabelledConformallyFlatPoissonLaw ρ (Ω_iso 0) =
        unlabelledConformallyFlatPoissonLaw ρ (Ω_iso 1) := fun ρ hρ =>
    (conformallyFlat_poissonSprinkling_recovery_witness hρ).2.2.2.2.2.2.2.2.2.2.2.1
  have hiso_err : ∀ ρ : ℝ, 0 < ρ → ∀ c : (Σ k : ℕ, UnlabelledOrderTable k) → Fin 2,
      unlabelledConformallyFlatPoissonLaw ρ (Ω_iso 0) {p | c p ≠ 0} +
        unlabelledConformallyFlatPoissonLaw ρ (Ω_iso 1) {p | c p ≠ 1} = 1 ∧
      ∃ i : Fin 2,
        ENNReal.ofReal (1 / 2) ≤
          unlabelledConformallyFlatPoissonLaw ρ (Ω_iso i) {p | c p ≠ i} := by
    intro ρ hρ c
    have : IsProbabilityMeasure (unlabelledConformallyFlatPoissonLaw ρ (Ω_iso 0)) :=
      unlabelledConformallyFlatPoissonLaw_isProbability hρ.le hΩ1_c hΩ1_p hfin1
    have heq := hiso_law ρ hρ
    obtain ⟨hsum, i, hi⟩ :=
      prob_fin2_error_sum_eq_one (unlabelledConformallyFlatPoissonLaw ρ (Ω_iso 0)) c
        (measurableSet_sigma_discrete _)
    refine ⟨by rw [← heq]; exact hsum, i, ?_⟩
    fin_cases i
    · exact hi
    · simpa [heq] using hi
  have hiso_no_id : ¬ ∃ classify : ℝ → (Σ k : ℕ, UnlabelledOrderTable k) → Fin 2,
      ∀ i : Fin 2,
        Tendsto
          (fun ρ : ℝ =>
            unlabelledConformallyFlatPoissonLaw ρ (Ω_iso i) {p | classify ρ p ≠ i})
          atTop (𝓝 0) := by
    rintro ⟨classify, hcl⟩
    have hsum0 : Tendsto
        (fun ρ : ℝ =>
          unlabelledConformallyFlatPoissonLaw ρ (Ω_iso 0) {p | classify ρ p ≠ 0} +
            unlabelledConformallyFlatPoissonLaw ρ (Ω_iso 1) {p | classify ρ p ≠ 1})
        atTop (𝓝 (0 + 0)) := (hcl 0).add (hcl 1)
    rw [add_zero] at hsum0
    have hsum1 : Tendsto
        (fun ρ : ℝ =>
          unlabelledConformallyFlatPoissonLaw ρ (Ω_iso 0) {p | classify ρ p ≠ 0} +
            unlabelledConformallyFlatPoissonLaw ρ (Ω_iso 1) {p | classify ρ p ≠ 1})
        atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
      exact (hiso_err ρ hρ (classify ρ)).1.symm
    exact zero_ne_one (tendsto_nhds_unique hsum0 hsum1)
  refine ⟨hΩ_iso_ne, ?_, ?_, ?_,
    ⟨fun x => (2 : ℝ) • Λ x + ![1, 2, 3, 4], hbij, hsmooth, hhomeo, hfut, hiso_eq⟩,
    hiso_err, hiso_no_id⟩
  · intro i; fin_cases i
    · exact hΩ1_c
    · exact hΩ2_c
  · intro i x; fin_cases i
    · exact hΩ1_p x
    · exact hΩ2_p x
  · intro i; fin_cases i
    · exact hfin1
    · exact hfin2

theorem singleOrder_identification_nonvacuity_and_controls :
    let Ω₀ : MinkowskiSpace → ℝ := fun x => Real.exp (-(∑ a : Fin 4, (x a) ^ 2))
    let Ω_aniso : MinkowskiSpace → ℝ :=
      fun x => Real.exp (-((x 0) ^ 2 + 4 * (x 1) ^ 2 + (1 / 4 : ℝ) * (x 2) ^ 2 + (x 3) ^ 2))
    let Ω_eq : Fin 2 → MinkowskiSpace → ℝ := ![Ω₀, Ω_aniso]
    let Λ := (AlexandrovZeeman.boost01_isOrthochronousLorentz 1).toLinearEquiv
    let fInv : MinkowskiSpace → MinkowskiSpace :=
      fun y => Λ.symm ((2 : ℝ)⁻¹ • (y - ![1, 2, 3, 4]))
    let Ω_iso : Fin 2 → MinkowskiSpace → ℝ := ![Ω₀, fun y => (1 / 4 : ℝ) * Ω₀ (fInv y)]
    let Ω_hom : Fin 2 → MinkowskiSpace → ℝ := ![Ω₀, fun x => 2 * Ω₀ x]
    (∀ i, Continuous (Ω_eq i)) ∧
    (∀ i x, 0 < Ω_eq i x) ∧
    (∀ i, CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω_eq i x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤) ∧
    (∀ i j, i ≠ j → ¬ ConformallyFlatIsometric (Ω_eq i) (Ω_eq j)) ∧
    (CurvedVolumeMetricRecovery.lorentzianVolume
        (fun x => Ω_eq 0 x • CurvedNullToTensor.minkowskiMat) Set.univ =
      CurvedVolumeMetricRecovery.lorentzianVolume
        (fun x => Ω_eq 1 x • CurvedNullToTensor.minkowskiMat) Set.univ) ∧
    (∀ ρ : ℝ, 0 < ρ → ∀ f : ℕ → Fin 2,
      unlabelledConformallyFlatPoissonLaw ρ (Ω_eq 0) {p | f p.1 ≠ 0} +
        unlabelledConformallyFlatPoissonLaw ρ (Ω_eq 1) {p | f p.1 ≠ 1} = 1 ∧
      ∃ i : Fin 2,
        ENNReal.ofReal (1 / 2) ≤
          unlabelledConformallyFlatPoissonLaw ρ (Ω_eq i) {p | f p.1 ≠ i}) ∧
    (∀ ρ : ℝ, 0 < ρ → ∀ c : (Σ k : ℕ, UnlabelledOrderTable k) → Fin 2,
      0 < unlabelledConformallyFlatPoissonLaw ρ (Ω_eq 0) {p | c p ≠ 0} +
        unlabelledConformallyFlatPoissonLaw ρ (Ω_eq 1) {p | c p ≠ 1}) ∧
    (Ω_iso 0 ≠ Ω_iso 1) ∧
    (∀ i, Continuous (Ω_iso i)) ∧
    (∀ i x, 0 < Ω_iso i x) ∧
    (∀ i, CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω_iso i x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤) ∧
    ConformallyFlatIsometric (Ω_iso 0) (Ω_iso 1) ∧
    (∀ ρ : ℝ, 0 < ρ → ∀ c : (Σ k : ℕ, UnlabelledOrderTable k) → Fin 2,
      unlabelledConformallyFlatPoissonLaw ρ (Ω_iso 0) {p | c p ≠ 0} +
        unlabelledConformallyFlatPoissonLaw ρ (Ω_iso 1) {p | c p ≠ 1} = 1 ∧
      ∃ i : Fin 2,
        ENNReal.ofReal (1 / 2) ≤
          unlabelledConformallyFlatPoissonLaw ρ (Ω_iso i) {p | c p ≠ i}) ∧
    (¬ ∃ classify : ℝ → (Σ k : ℕ, UnlabelledOrderTable k) → Fin 2,
      ∀ i : Fin 2,
        Tendsto
          (fun ρ : ℝ =>
            unlabelledConformallyFlatPoissonLaw ρ (Ω_iso i) {p | classify ρ p ≠ i})
          atTop (𝓝 0)) ∧
    (∀ ρ : ℝ, 0 < ρ → ∀ c : (Σ k : ℕ, UnlabelledOrderTable k) → Fin 2,
      ∃ i : Fin 2,
        ENNReal.ofReal (1 / 2) ≤
          unlabelledConformallyFlatPoissonLaw ρ Ω₀ {p | c p ≠ i}) ∧
    (∀ i, Continuous (Ω_hom i)) ∧
    (∀ i x, 0 < Ω_hom i x) ∧
    (∀ i, CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω_hom i x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤) ∧
    (∀ i j, i ≠ j → ¬ ConformallyFlatIsometric (Ω_hom i) (Ω_hom j)) ∧
    (∀ c : (Σ k : ℕ, UnlabelledOrderTable k) → Fin 2,
      (∀ ρ : ℝ, 0 < ρ →
        unlabelledConformallyFlatPoissonLaw (4 * ρ) (Ω_hom 0) {p | c p ≠ 0} +
          unlabelledConformallyFlatPoissonLaw ρ (Ω_hom 1) {p | c p ≠ 1} = 1) ∧
      ¬ ∀ i : Fin 2,
        Tendsto
          (fun ρ : ℝ =>
            unlabelledConformallyFlatPoissonLaw ρ (Ω_hom i) {p | c p ≠ i})
          atTop (𝓝 0)) := by
  intro Ω₀ Ω_aniso Ω_eq Λ fInv Ω_iso Ω_hom
  have hΩ₀_cont : Continuous Ω₀ := by dsimp only [Ω₀]; fun_prop
  have hΩa_cont : Continuous Ω_aniso := by dsimp only [Ω_aniso]; fun_prop
  have hΩ₀_pos : ∀ x, 0 < Ω₀ x := fun _ => Real.exp_pos _
  have hΩa_pos : ∀ x, 0 < Ω_aniso x := fun _ => Real.exp_pos _
  obtain ⟨hV₀_eq, hVa_eq⟩ := gaussian_iso_aniso_volumes
  have hΩ₀_fin : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₀ x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤ := by
    rw [hV₀_eq]; exact ENNReal.ofReal_lt_top
  have hΩa_fin : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω_aniso x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤ := by
    rw [hVa_eq]; exact ENNReal.ofReal_lt_top
  have hVeq : CurvedVolumeMetricRecovery.lorentzianVolume
        (fun x => Ω_eq 0 x • CurvedNullToTensor.minkowskiMat) Set.univ =
      CurvedVolumeMetricRecovery.lorentzianVolume
        (fun x => Ω_eq 1 x • CurvedNullToTensor.minkowskiMat) Set.univ := by
    change CurvedVolumeMetricRecovery.lorentzianVolume
        (fun x => Ω₀ x • CurvedNullToTensor.minkowskiMat) Set.univ =
      CurvedVolumeMetricRecovery.lorentzianVolume
        (fun x => Ω_aniso x • CurvedNullToTensor.minkowskiMat) Set.univ
    rw [hV₀_eq, hVa_eq]
  have hno_iso_01 : ¬ ConformallyFlatIsometric Ω₀ Ω_aniso := gaussian_iso_aniso_not_isometric
  have hΩ_eq_noniso : ∀ i j : Fin 2, i ≠ j → ¬ ConformallyFlatIsometric (Ω_eq i) (Ω_eq j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hno_iso_01
    · intro hiso
      have hlaw := (conformallyFlat_unlabelled_poissonSprinkling_iff_isometry
        one_pos hΩa_cont hΩ₀_cont hΩa_pos hΩ₀_pos hΩa_fin hΩ₀_fin).2 hiso
      exact hno_iso_01 ((conformallyFlat_unlabelled_poissonSprinkling_iff_isometry
        one_pos hΩ₀_cont hΩa_cont hΩ₀_pos hΩa_pos hΩ₀_fin hΩa_fin).1 hlaw.symm)
    · exact (hij rfl).elim
  have hcount_only : ∀ ρ : ℝ, 0 < ρ → ∀ f : ℕ → Fin 2,
      unlabelledConformallyFlatPoissonLaw ρ (Ω_eq 0) {p | f p.1 ≠ 0} +
        unlabelledConformallyFlatPoissonLaw ρ (Ω_eq 1) {p | f p.1 ≠ 1} = 1 ∧
      ∃ i : Fin 2,
        ENNReal.ofReal (1 / 2) ≤
          unlabelledConformallyFlatPoissonLaw ρ (Ω_eq i) {p | f p.1 ≠ i} := by
    intro ρ hρ f
    let V₀ : ℝ := (CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₀ x • CurvedNullToTensor.minkowskiMat) Set.univ).toReal
    let Va : ℝ := (CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω_aniso x • CurvedNullToTensor.minkowskiMat) Set.univ).toReal
    let r : ℝ≥0 := Real.toNNReal (ρ * V₀)
    have hf0 : unlabelledConformallyFlatPoissonLaw ρ (Ω_eq 0) {p | f p.1 ≠ 0} =
        ProbabilityTheory.poissonMeasure r {k | f k ≠ 0} := by
      have hm := unlabelledPoissonOrderTableLaw_map_fst (V := V₀) hρ.le ENNReal.toReal_nonneg
        (conformallyFlatOrderTableLaw_isProbability hΩ₀_cont hΩ₀_pos hΩ₀_fin)
      change (unlabelledConformallyFlatPoissonLaw ρ Ω₀) (Sigma.fst ⁻¹' {k | f k ≠ 0}) = _
      rw [← Measure.map_apply measurable_sigma_fst MeasurableSet.of_discrete]
      exact congrArg (fun m : Measure ℕ => m {k | f k ≠ 0}) hm
    have hf1 : unlabelledConformallyFlatPoissonLaw ρ (Ω_eq 1) {p | f p.1 ≠ 1} =
        ProbabilityTheory.poissonMeasure r {k | f k ≠ 1} := by
      have hm := unlabelledPoissonOrderTableLaw_map_fst (V := Va) hρ.le ENNReal.toReal_nonneg
        (conformallyFlatOrderTableLaw_isProbability hΩa_cont hΩa_pos hΩa_fin)
      change (unlabelledConformallyFlatPoissonLaw ρ Ω_aniso) (Sigma.fst ⁻¹' {k | f k ≠ 1}) = _
      rw [← Measure.map_apply measurable_sigma_fst MeasurableSet.of_discrete]
      have hre : Real.toNNReal (ρ * Va) = r := by
        dsimp only [r, Va, V₀]
        rw [hVa_eq, hV₀_eq]
      rw [← hre]
      exact congrArg (fun m : Measure ℕ => m {k | f k ≠ 1}) hm
    obtain ⟨hsum, i, hi⟩ :=
      prob_fin2_error_sum_eq_one (ProbabilityTheory.poissonMeasure r) f MeasurableSet.of_discrete
    refine ⟨by rw [hf0, hf1]; exact hsum, i, ?_⟩
    fin_cases i
    · simpa [hf0] using hi
    · simpa [hf1] using hi
  have hfin_pos : ∀ ρ : ℝ, 0 < ρ → ∀ c : (Σ k : ℕ, UnlabelledOrderTable k) → Fin 2,
      0 < unlabelledConformallyFlatPoissonLaw ρ (Ω_eq 0) {p | c p ≠ 0} +
        unlabelledConformallyFlatPoissonLaw ρ (Ω_eq 1) {p | c p ≠ 1} := by
    intro ρ hρ c
    let q0 : UnlabelledOrderTable 0 := forgetLabels 0 (fun i => Fin.elim0 i)
    let p0 : Σ k : ℕ, UnlabelledOrderTable k := ⟨0, q0⟩
    have hsub0 : Subsingleton (UnlabelledOrderTable 0) :=
      ⟨fun a b => Quotient.inductionOn₂ a b fun x y => by rw [Subsingleton.elim x y]⟩
    have hsing_pos : ∀ (Ω : MinkowskiSpace → ℝ),
        Continuous Ω → (∀ x, 0 < Ω x) →
        CurvedVolumeMetricRecovery.lorentzianVolume
          (fun x => Ω x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤ →
        0 < unlabelledConformallyFlatPoissonLaw ρ Ω {p0} := by
      intro Ω hΩc hΩp hΩf
      have : IsProbabilityMeasure (unlabelledConformallyFlatOrderTableLaw Ω 0) :=
        unlabelledConformallyFlatOrderTableLaw_isProbability hΩc hΩp hΩf 0
      unfold unlabelledConformallyFlatPoissonLaw
      rw [unlabelledPoissonOrderTableLaw_singleton]
      have huniv : ({q0} : Set (UnlabelledOrderTable 0)) = Set.univ := by
        ext q; simp [Subsingleton.elim q q0]
      change 0 < ENNReal.ofReal (poissonWeight ρ _ 0) *
        unlabelledConformallyFlatOrderTableLaw Ω 0 {q0}
      rw [huniv, measure_univ, mul_one, poissonWeight_zero]
      exact ENNReal.ofReal_pos.2 (Real.exp_pos _)
    generalize h : c p0 = b
    fin_cases b
    · have hmem : p0 ∈ {p | c p ≠ 1} := by simp [h]
      have hpos := hsing_pos Ω_aniso hΩa_cont hΩa_pos hΩa_fin
      exact lt_of_lt_of_le hpos ((measure_mono (Set.singleton_subset_iff.2 hmem)).trans le_add_self)
    · have hmem : p0 ∈ {p | c p ≠ 0} := by simp [h]
      have hpos := hsing_pos Ω₀ hΩ₀_cont hΩ₀_pos hΩ₀_fin
      exact lt_of_lt_of_le hpos ((measure_mono (Set.singleton_subset_iff.2 hmem)).trans le_self_add)
  have hsingle_half : ∀ ρ : ℝ, 0 < ρ → ∀ c : (Σ k : ℕ, UnlabelledOrderTable k) → Fin 2,
      ∃ i : Fin 2,
        ENNReal.ofReal (1 / 2) ≤
          unlabelledConformallyFlatPoissonLaw ρ Ω₀ {p | c p ≠ i} := by
    intro ρ hρ c
    have : IsProbabilityMeasure (unlabelledConformallyFlatPoissonLaw ρ Ω₀) :=
      unlabelledConformallyFlatPoissonLaw_isProbability hρ.le hΩ₀_cont hΩ₀_pos hΩ₀_fin
    exact (prob_fin2_error_sum_eq_one (unlabelledConformallyFlatPoissonLaw ρ Ω₀) c
      (measurableSet_sigma_discrete _)).2
  obtain ⟨hΩ_iso_ne, hi_c, hi_p, hi_f, hi_iso, hiso_err, hiso_no_id⟩ := iso_gaussian_controls
  obtain ⟨hh_c, hh_p, hh_f, hΩ_hom_noniso, hhom_ctrl⟩ := homothety_gaussian_controls
  refine ⟨?_, ?_, ?_, hΩ_eq_noniso, hVeq, hcount_only, hfin_pos, hΩ_iso_ne, hi_c, hi_p, hi_f,
    hi_iso, hiso_err, hiso_no_id, hsingle_half, hh_c, hh_p, hh_f, hΩ_hom_noniso, hhom_ctrl⟩
  · intro i; fin_cases i
    · exact hΩ₀_cont
    · exact hΩa_cont
  · intro i x; fin_cases i
    · exact hΩ₀_pos x
    · exact hΩa_pos x
  · intro i; fin_cases i
    · exact hΩ₀_fin
    · exact hΩa_fin

assert_no_sorry singleOrder_identifies_finite_conformallyFlat_family
assert_no_sorry singleOrder_identification_nonvacuity_and_controls

assert_pure_kernel ConformallyFlatIsometric
assert_pure_kernel singleOrder_identifies_finite_conformallyFlat_family
assert_pure_kernel singleOrder_identification_nonvacuity_and_controls

assert_statement_coupled singleOrder_identifies_finite_conformallyFlat_family
  [MinkowskiSpace, CurvedVolumeMetricRecovery.lorentzianVolume,
    CurvedNullToTensor.minkowskiMat, ConformallyFlatIsometric,
    unlabelledConformallyFlatPoissonLaw, UnlabelledOrderTable]
assert_statement_coupled singleOrder_identification_nonvacuity_and_controls
  [MinkowskiSpace, CurvedVolumeMetricRecovery.lorentzianVolume,
    CurvedNullToTensor.minkowskiMat, AlexandrovZeeman.boost01_isOrthochronousLorentz,
    ConformallyFlatIsometric, unlabelledConformallyFlatPoissonLaw, UnlabelledOrderTable]

end PhysProof.Pregeometry.SingleOrderSpacetimeIdentification
