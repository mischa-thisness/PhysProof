import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.HauptvermutungMinkowskiDenseLimit
import PhysProof.Foundations.Pregeometry.HauptvermutungMinkowskiPlane
import PhysProof.Foundations.Pregeometry.CurvedVolumeMetricRecovery
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Nat.Nth
import Mathlib.Util.AssertNoSorry

/-! Random Order Geometry Recovery — Equal k-point order-table laws fix full-support 4D Minkowski laws up to Lorentz-dilation, and with equal finite volume fix Ω·η metrics up to isometry; flat/Ω·η only, fails 1+1D, Hauptvermutung open. -/

noncomputable section

namespace PhysProof.Pregeometry.RandomOrderGeometryRecovery

open Set Filter Topology MeasureTheory ProbabilityTheory Matrix Function
open scoped ContDiff ENNReal ProbabilityTheory

section Definitions

open Classical in
def causalOrderTable {k : ℕ} (x : Fin k → MinkowskiSpace) : Fin k → Fin k → Bool :=
  fun i j => decide (MinkowskiPrecedes (x i) (x j))

def causalOrderTableLaw (μ : Measure MinkowskiSpace) (k : ℕ) :
    Measure (Fin k → Fin k → Bool) :=
  (Measure.pi fun _ : Fin k => μ).map causalOrderTable

def lorentzianVolumeMeasure (Ω : MinkowskiSpace → ℝ) : Measure MinkowskiSpace :=
  volume.withDensity fun x =>
    ENNReal.ofReal
      (CurvedVolumeMetricRecovery.volDensity (fun z => Ω z • CurvedNullToTensor.minkowskiMat) x)

def normalizedLorentzianMeasure (Ω : MinkowskiSpace → ℝ) : Measure MinkowskiSpace :=
  (CurvedVolumeMetricRecovery.lorentzianVolume
    (fun z => Ω z • CurvedNullToTensor.minkowskiMat) Set.univ)⁻¹ •
    lorentzianVolumeMeasure Ω

open Classical in
def curvedChronologicalOrderTable (Ω : MinkowskiSpace → ℝ) {k : ℕ}
    (x : Fin k → MinkowskiSpace) : Fin k → Fin k → Bool :=
  fun i j => decide (AlexandrovZeeman.CurvedChronological
    (fun z u v => Ω z * AlexandrovZeeman.minkowskiInner u v) (x i) (x j))

def conformallyFlatOrderTableLaw (Ω : MinkowskiSpace → ℝ) (k : ℕ) :
    Measure (Fin k → Fin k → Bool) :=
  (Measure.pi fun _ : Fin k => normalizedLorentzianMeasure Ω).map
    (curvedChronologicalOrderTable Ω)

open Classical in
def planeOrderTable {k : ℕ} (x : Fin k → ℝ × ℝ) : Fin k → Fin k → Bool :=
  fun i j => decide (LCQFT.PlanePrecedes (x i) (x j))

def planeOrderTableLaw (μ : Measure (ℝ × ℝ)) (k : ℕ) :
    Measure (Fin k → Fin k → Bool) :=
  (Measure.pi fun _ : Fin k => μ).map planeOrderTable

end Definitions

section Helpers

private theorem prob_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private theorem measurable_pi_map_const {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {k : ℕ} {f : α → β} (hf : Measurable f) :
    Measurable (fun (x : Fin k → α) (i : Fin k) => f (x i)) :=
  Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)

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

private theorem measurable_causalOrderTable {k : ℕ} :
    Measurable (causalOrderTable (k := k)) := by
  classical
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  refine measurable_decide_of_measurableSet ?_
  have hcont : Continuous fun x : Fin k → MinkowskiSpace => (x i, x j) :=
    (continuous_apply i).prodMk (continuous_apply j)
  have hclosed : IsClosed ((fun x : Fin k → MinkowskiSpace => (x i, x j)) ⁻¹'
      {p : MinkowskiSpace × MinkowskiSpace | MinkowskiPrecedes p.1 p.2}) :=
    LCQFT.isClosed_minkowskiPrecedes.preimage hcont
  exact hclosed.measurableSet

private theorem isClosed_planePrecedes :
    IsClosed {p : (ℝ × ℝ) × (ℝ × ℝ) | LCQFT.PlanePrecedes p.1 p.2} := by
  have heq : {p : (ℝ × ℝ) × (ℝ × ℝ) | LCQFT.PlanePrecedes p.1 p.2} =
      {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 + p.1.2 ≤ p.2.1 + p.2.2} ∩
      {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 - p.1.2 ≤ p.2.1 - p.2.2} := by
    ext p
    exact LCQFT.planePrecedes_iff p.1 p.2
  rw [heq]
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))

private theorem measurable_planeOrderTable {k : ℕ} :
    Measurable (planeOrderTable (k := k)) := by
  classical
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  refine measurable_decide_of_measurableSet ?_
  have hcont : Continuous fun x : Fin k → ℝ × ℝ => (x i, x j) :=
    (continuous_apply i).prodMk (continuous_apply j)
  have hclosed : IsClosed ((fun x : Fin k → ℝ × ℝ => (x i, x j)) ⁻¹'
      {p : (ℝ × ℝ) × (ℝ × ℝ) | LCQFT.PlanePrecedes p.1 p.2}) :=
    isClosed_planePrecedes.preimage hcont
  exact hclosed.measurableSet

open Classical in
private def infiniteCausalOrderTable (x : ℕ → MinkowskiSpace) : ℕ × ℕ → Bool :=
  fun p => decide (MinkowskiPrecedes (x p.1) (x p.2))

private theorem measurable_infiniteCausalOrderTable :
    Measurable infiniteCausalOrderTable := by
  classical
  refine Measurable.of_eval fun p => ?_
  refine measurable_decide_of_measurableSet ?_
  have hcont : Continuous fun x : ℕ → MinkowskiSpace => (x p.1, x p.2) :=
    (continuous_apply p.1).prodMk (continuous_apply p.2)
  have hclosed : IsClosed ((fun x : ℕ → MinkowskiSpace => (x p.1, x p.2)) ⁻¹'
      {q : MinkowskiSpace × MinkowskiSpace | MinkowskiPrecedes q.1 q.2}) :=
    LCQFT.isClosed_minkowskiPrecedes.preimage hcont
  exact hclosed.measurableSet

private theorem isOrthochronousLorentz_injective {L : MinkowskiSpace →ₗ[ℝ] MinkowskiSpace}
    (hL : LCQFT.IsOrthochronousLorentz L) : Function.Injective L := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h1 : ∀ w, lorentzInner v w = 0 := fun w => by
    rw [← hL.1, hv]
    simp [lorentzInner_apply]
  funext k
  have h2 := h1 (Pi.single k 1)
  rw [lorentzInner_apply] at h2
  fin_cases k <;> simpa using h2

private def lorentzDilationHomeomorph {c : ℝ} (hc : 0 < c)
    {L : MinkowskiSpace →ₗ[ℝ] MinkowskiSpace} (hL : LCQFT.IsOrthochronousLorentz L)
    (a : MinkowskiSpace) : MinkowskiSpace ≃ₜ MinkowskiSpace := by
  have hinj : Function.Injective L := isOrthochronousLorentz_injective hL
  have hbijL : Function.Bijective L := ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  let Le : MinkowskiSpace ≃ₗ[ℝ] MinkowskiSpace := LinearEquiv.ofBijective L hbijL
  let e : MinkowskiSpace ≃ MinkowskiSpace :=
    { toFun := fun v => c • Le v + a
      invFun := fun w => Le.symm (c⁻¹ • (w - a))
      left_inv := fun v => by simp [hc.ne']
      right_inv := fun w => by simp [hc.ne'] }
  refine Homeomorph.mk e ?_ ?_
  · exact (LinearMap.continuous_of_finiteDimensional (c • L)).add continuous_const
  · exact (LinearMap.continuous_of_finiteDimensional Le.symm.toLinearMap).comp (by fun_prop)

private theorem lorentzDilationHomeomorph_apply {c : ℝ} (hc : 0 < c)
    {L : MinkowskiSpace →ₗ[ℝ] MinkowskiSpace} (hL : LCQFT.IsOrthochronousLorentz L)
    (a v : MinkowskiSpace) :
    lorentzDilationHomeomorph hc hL a v = c • L v + a := rfl

private theorem lorentzDilationHomeomorph_isCausalIso {c : ℝ} (hc : 0 < c)
    {L : MinkowskiSpace →ₗ[ℝ] MinkowskiSpace} (hL : LCQFT.IsOrthochronousLorentz L)
    (a : MinkowskiSpace) :
    LCQFT.IsCausalIso (lorentzDilationHomeomorph hc hL a).toEquiv :=
  LCQFT.isCausalIso_of_lorentz hc hL (a := a) fun _ => rfl

private theorem lorentzInner_eq_minkowskiInner (u v : MinkowskiSpace) :
    lorentzInner u v = AlexandrovZeeman.minkowskiInner u v := by
  rw [lorentzInner_apply, AlexandrovZeeman.minkowskiInner]
  have hset : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
  rw [hset]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  ring

private theorem boost01_lcqft_isOrthochronousLorentz (β : ℝ) :
    LCQFT.IsOrthochronousLorentz (AlexandrovZeeman.boost01 β) := by
  have h := AlexandrovZeeman.boost01_isOrthochronousLorentz β
  refine ⟨fun v w => ?_, h.2⟩
  rw [lorentzInner_eq_minkowskiInner, lorentzInner_eq_minkowskiInner]
  exact h.1 v w

private theorem isOpenPosMeasure_withDensity {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [Measure.IsOpenPosMeasure μ]
    {f : X → ℝ≥0∞} (hf_meas : Measurable f) (hf_pos : ∀ x, 0 < f x) :
    Measure.IsOpenPosMeasure (μ.withDensity f) where
  open_pos U hU hne := by
    intro h0
    rw [withDensity_apply f hU.measurableSet, lintegral_eq_zero_iff hf_meas] at h0
    have hzero : μ U = 0 := by
      have hae : ∀ᵐ x ∂(μ.restrict U), False :=
        h0.mono fun x hx => (hf_pos x).ne' hx
      simpa [ae_iff] using hae
    exact (hU.measure_pos μ hne).ne' hzero

private theorem isOpenPosMeasure_gaussianReal_std :
    Measure.IsOpenPosMeasure (ProbabilityTheory.gaussianReal 0 1) := by
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 (one_ne_zero : (1 : NNReal) ≠ 0)]
  refine isOpenPosMeasure_withDensity ?_ (ProbabilityTheory.gaussianPDF_pos 0 one_ne_zero)
  exact ENNReal.measurable_ofReal.comp
    (ProbabilityTheory.measurable_gaussianPDFReal 0 1)

private theorem isOpenPosMeasure_pi_real {n : ℕ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ] :
    Measure.IsOpenPosMeasure (Measure.pi fun _ : Fin n => μ) where
  open_pos U hU hne := by
    obtain ⟨x, hxU⟩ := hne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hxU
    have hsub : Set.univ.pi (fun i : Fin n => Metric.ball (x i) r) ⊆ U := by
      intro y hy
      apply hball
      rw [Metric.mem_ball, dist_pi_lt_iff hr]
      intro i
      exact Metric.mem_ball.1 (hy i (mem_univ i))
    have hpos : 0 < Measure.pi (fun _ : Fin n => μ)
        (Set.univ.pi fun i : Fin n => Metric.ball (x i) r) := by
      rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
      intro i _
      exact (Metric.measure_ball_pos μ (x i) hr).ne'
    exact (hpos.trans_le (measure_mono hsub)).ne'

private theorem isOpenPosMeasure_prod_real {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [Measure.IsOpenPosMeasure μ] [Measure.IsOpenPosMeasure ν] :
    Measure.IsOpenPosMeasure (μ.prod ν) where
  open_pos U hU hne := by
    obtain ⟨⟨a, b⟩, hab⟩ := hne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU (a, b) hab
    have hsub : Metric.ball a r ×ˢ Metric.ball b r ⊆ U := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.mem_ball.1 hx) (Metric.mem_ball.1 hy)
    have hpos : 0 < (μ.prod ν) (Metric.ball a r ×ˢ Metric.ball b r) := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_pos (Metric.measure_ball_pos μ a hr).ne'
        (Metric.measure_ball_pos ν b hr).ne'
    exact (hpos.trans_le (measure_mono hsub)).ne'

private theorem infinitePi_map_finRestrict (μ : Measure MinkowskiSpace) [IsProbabilityMeasure μ]
    (k : ℕ) :
    (Measure.infinitePi fun _ : ℕ => μ).map (fun (x : ℕ → MinkowskiSpace) (i : Fin k) => x i.val) =
      Measure.pi fun _ : Fin k => μ := by
  have hmeas : Measurable (fun (x : ℕ → MinkowskiSpace) (i : Fin k) => x i.val) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun (x : ℕ → MinkowskiSpace) (i : Fin k) => x i.val) ⁻¹' Set.univ.pi s =
      Set.pi (Finset.range k : Set ℕ)
        (fun n => if h : n < k then s ⟨n, h⟩ else Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe,
      Finset.mem_range]
    constructor
    · intro hx n hn
      simp only [hn, ↓reduceDIte]
      exact hx ⟨n, hn⟩
    · intro hx i
      have hi := hx i.val i.isLt
      simp only [i.isLt, ↓reduceDIte] at hi
      exact hi
  rw [hpre, Measure.infinitePi_pi]
  · calc
      ∏ n ∈ Finset.range k, μ (if h : n < k then s ⟨n, h⟩ else Set.univ)
          = ∏ n ∈ (Finset.range k).attach,
              μ (if h : n.val < k then s ⟨n.val, h⟩ else Set.univ) :=
            (Finset.prod_attach (Finset.range k) _).symm
      _ = ∏ i : Fin k, μ (s i) := by
            refine Finset.prod_bij (fun n _ => ⟨n.val, Finset.mem_range.1 n.property⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a _ b _ hab
              exact Subtype.ext (congrArg Fin.val hab)
            · intro i _
              exact ⟨⟨i.val, Finset.mem_range.2 i.isLt⟩, Finset.mem_attach _ _, rfl⟩
            · intro n _
              have hn : n.val < k := Finset.mem_range.1 n.property
              simp [hn]
  · intro n hn
    have hlt : n < k := Finset.mem_range.1 hn
    simp only [hlt, ↓reduceDIte]
    exact hs ⟨n, hlt⟩

private theorem infiniteCausalOrderTable_law_eq
    {μ ν : Measure MinkowskiSpace} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hlaw : ∀ k : ℕ, causalOrderTableLaw μ k = causalOrderTableLaw ν k) :
    (Measure.infinitePi fun _ : ℕ => μ).map infiniteCausalOrderTable =
      (Measure.infinitePi fun _ : ℕ => ν).map infiniteCausalOrderTable := by
  have hgen : (inferInstance : MeasurableSpace (ℕ × ℕ → Bool)) =
      MeasurableSpace.generateFrom (measurableCylinders fun _ : ℕ × ℕ => Bool) :=
    generateFrom_measurableCylinders.symm
  have huniv_mem : (Set.univ : Set (ℕ × ℕ → Bool)) ∈
      measurableCylinders (fun _ : ℕ × ℕ => Bool) := by
    rw [mem_measurableCylinders]
    exact ⟨∅, Set.univ, MeasurableSet.univ, by ext; simp [cylinder]⟩
  refine Measure.ext_of_generateFrom_of_iUnion
    (measurableCylinders fun _ : ℕ × ℕ => Bool) (fun _ => Set.univ) hgen
    isPiSystem_measurableCylinders (iUnion_const Set.univ) (fun _ => huniv_mem)
    (fun _ => measure_ne_top _ _) fun t ht => ?_
  obtain ⟨s, S, hSm, rfl⟩ := (mem_measurableCylinders t).1 ht
  let k : ℕ := s.sup (fun p => max p.1 p.2) + 1
  have hk1 : ∀ p ∈ s, p.1 < k := fun p hp =>
    Nat.lt_succ_of_le
      ((le_max_left p.1 p.2).trans (Finset.le_sup (f := fun q : ℕ × ℕ => max q.1 q.2) hp))
  have hk2 : ∀ p ∈ s, p.2 < k := fun p hp =>
    Nat.lt_succ_of_le
      ((le_max_right p.1 p.2).trans (Finset.le_sup (f := fun q : ℕ × ℕ => max q.1 q.2) hp))
  let proj : (Fin k → Fin k → Bool) → (∀ _ : s, Bool) :=
    fun T p => T ⟨p.val.1, hk1 p.val p.property⟩ ⟨p.val.2, hk2 p.val p.property⟩
  let res : (ℕ → MinkowskiSpace) → (Fin k → MinkowskiSpace) := fun x i => x i.val
  have hres : Measurable res := Measurable.of_eval fun i => measurable_pi_apply i.val
  have hproj : Measurable proj := measurable_of_finite proj
  have hpre : infiniteCausalOrderTable ⁻¹' cylinder s S =
      res ⁻¹' (causalOrderTable ⁻¹' (proj ⁻¹' S)) := by
    ext x
    simp only [Set.mem_preimage, cylinder, Finset.restrict_def]
    rfl
  have hcyl : MeasurableSet (cylinder s S : Set (ℕ × ℕ → Bool)) := by
    unfold cylinder
    exact hSm.preimage (Finset.measurable_restrict s)
  have hTmeas : MeasurableSet (proj ⁻¹' S) := hproj hSm
  have hside : ∀ (ρ : Measure MinkowskiSpace) [IsProbabilityMeasure ρ],
      ((Measure.infinitePi fun _ : ℕ => ρ).map infiniteCausalOrderTable) (cylinder s S) =
        causalOrderTableLaw ρ k (proj ⁻¹' S) := by
    intro ρ _
    rw [Measure.map_apply measurable_infiniteCausalOrderTable hcyl, hpre,
      ← Measure.map_apply hres (measurable_causalOrderTable hTmeas),
      infinitePi_map_finRestrict ρ k,
      ← Measure.map_apply measurable_causalOrderTable hTmeas]
    rfl
  rw [hside μ, hside ν, hlaw k]

private theorem infinitePi_ae_hits_open {μ : Measure MinkowskiSpace}
    [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    {U : Set MinkowskiSpace} (hU : IsOpen U) (hne : U.Nonempty) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => μ), ∃ n : ℕ, x n ∈ U := by
  let Pμ := Measure.infinitePi fun _ : ℕ => μ
  have hnull : Pμ {x : ℕ → MinkowskiSpace | ∀ n : ℕ, x n ∉ U} = 0 := by
    have hlt1 : μ Uᶜ < 1 := by
      have hpos : 0 < μ U := hU.measure_pos μ hne
      have hadd : μ U + μ Uᶜ = 1 := by
        rw [measure_add_measure_compl hU.measurableSet, measure_univ]
      have hne1 : μ Uᶜ ≠ 1 := by
        intro h1
        rw [h1] at hadd
        have h0 : μ U = 0 :=
          (ENNReal.add_right_inj (a := (1 : ℝ≥0∞)) ENNReal.one_ne_top).1
            (by simpa [zero_add] using hadd)
        exact hpos.ne' h0
      exact lt_of_le_of_ne prob_le_one hne1
    have hle : ∀ N : ℕ, Pμ {x : ℕ → MinkowskiSpace | ∀ n : ℕ, x n ∉ U} ≤ (μ Uᶜ) ^ N := by
      intro N
      have hsub : {x : ℕ → MinkowskiSpace | ∀ n : ℕ, x n ∉ U} ⊆
          Set.pi (Finset.range N : Set ℕ) (fun _ => Uᶜ) := by
        intro x hx n _
        exact hx n
      calc
        Pμ {x : ℕ → MinkowskiSpace | ∀ n : ℕ, x n ∉ U}
            ≤ Pμ (Set.pi (Finset.range N : Set ℕ) (fun _ => Uᶜ)) := measure_mono hsub
        _ = ∏ _ ∈ Finset.range N, μ Uᶜ :=
              Measure.infinitePi_pi _ fun _ _ => hU.measurableSet.compl
        _ = (μ Uᶜ) ^ N := by simp
    exact le_antisymm
      (le_of_tendsto_of_tendsto' tendsto_const_nhds
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1) hle)
      bot_le
  rw [ae_iff]
  convert hnull using 2
  ext x
  simp

private theorem ae_denseRange_infinitePi {μ : Measure MinkowskiSpace}
    [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ] :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => μ), DenseRange x := by
  obtain ⟨B, hB_count, hB_nempty, hB_basis⟩ :=
    TopologicalSpace.exists_countable_basis MinkowskiSpace
  have hall : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => μ), ∀ U ∈ B, ∃ n : ℕ, x n ∈ U := by
    rw [ae_ball_iff hB_count]
    intro U hU
    have hne : U.Nonempty := Set.ne_empty_iff_nonempty.1 fun h0 => hB_nempty (h0 ▸ hU)
    exact infinitePi_ae_hits_open (hB_basis.isOpen hU) hne
  filter_upwards [hall] with x hx
  rw [denseRange_iff_closure_range, eq_univ_iff_forall]
  intro z
  rw [mem_closure_iff]
  intro V hV hzV
  obtain ⟨U, hUB, hzU, hUV⟩ := hB_basis.isOpen_iff.1 hV z hzV
  obtain ⟨n, hn⟩ := hx U hUB
  exact ⟨x n, hUV hn, n, rfl⟩

private theorem ae_empirical_open {μ : Measure MinkowskiSpace} [IsProbabilityMeasure μ]
    {W : Set MinkowskiSpace} (hW : IsOpen W) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => μ),
      Tendsto (fun N : ℕ =>
          (∑ n ∈ Finset.range (N + 1), W.indicator (fun _ => (1 : ℝ)) (x n)) / ((N + 1 : ℕ) : ℝ))
        atTop (𝓝 (μ W).toReal) := by
  let Pμ := Measure.infinitePi fun _ : ℕ => μ
  let g : MinkowskiSpace → ℝ := W.indicator (fun _ => (1 : ℝ))
  have hg_meas : Measurable g := measurable_const.indicator hW.measurableSet
  have hg_int : Integrable g μ :=
    (integrable_const (1 : ℝ)).indicator hW.measurableSet
  have hX0_int : Integrable (fun x : ℕ → MinkowskiSpace => g (x 0)) Pμ :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) 0).integrable_comp_of_integrable hg_int
  have hindep : Pairwise ((· ⟂ᵢ[Pμ] ·) on fun (n : ℕ) (x : ℕ → MinkowskiSpace) => g (x n)) :=
    fun _ _ hij => (iIndepFun_infinitePi (fun _ : ℕ => hg_meas)).indepFun hij
  have hident : ∀ n : ℕ,
      IdentDistrib (fun x : ℕ → MinkowskiSpace => g (x n))
        (fun x : ℕ → MinkowskiSpace => g (x 0)) Pμ Pμ := by
    intro n
    refine ⟨(hg_meas.comp (measurable_pi_apply n)).aemeasurable,
      (hg_meas.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    change Pμ.map (g ∘ fun x : ℕ → MinkowskiSpace => x n) =
      Pμ.map (g ∘ fun x : ℕ → MinkowskiSpace => x 0)
    rw [← Measure.map_map hg_meas (measurable_pi_apply n),
      ← Measure.map_map hg_meas (measurable_pi_apply 0),
      Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hsl := ProbabilityTheory.strong_law_ae_real
    (fun (n : ℕ) (x : ℕ → MinkowskiSpace) => g (x n)) hX0_int hindep hident
  have hexp : ∫ x : ℕ → MinkowskiSpace, g (x 0) ∂Pμ = (μ W).toReal := by
    have h1 := integral_map (μ := Pμ) (measurable_pi_apply 0).aemeasurable
      hg_meas.aestronglyMeasurable
    rw [Measure.infinitePi_map_eval] at h1
    rw [← h1]
    have h2 : ∫ y : MinkowskiSpace, W.indicator (1 : MinkowskiSpace → ℝ) y ∂μ = (μ W).toReal := by
      simpa [Measure.real] using integral_indicator_one (μ := μ) hW.measurableSet
    exact h2
  rw [hexp] at hsl
  exact hsl.mono fun _ hx => hx.comp (tendsto_add_atTop_nat 1)

private theorem exists_basis_enum :
    ∃ e : ℕ → Set MinkowskiSpace,
      (∀ i, IsOpen (e i)) ∧
      (∀ U : Set MinkowskiSpace, IsOpen U → ∀ z ∈ U, ∃ i, z ∈ e i ∧ e i ⊆ U) := by
  obtain ⟨B, hB_count, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis MinkowskiSpace
  have hBne : B.Nonempty := by
    obtain ⟨U, hUB, -, -⟩ := hB_basis.isOpen_iff.1 isOpen_univ (0 : MinkowskiSpace) (mem_univ 0)
    exact ⟨U, hUB⟩
  obtain ⟨e, he⟩ := hB_count.exists_eq_range hBne
  refine ⟨e, fun i => hB_basis.isOpen (he ▸ mem_range_self i), fun U hU z hz => ?_⟩
  obtain ⟨V, hVB, hzV, hVU⟩ := hB_basis.isOpen_iff.1 hU z hz
  rw [he] at hVB
  obtain ⟨i, rfl⟩ := hVB
  exact ⟨i, hzV, hVU⟩

private def basisUnion (e : ℕ → Set MinkowskiSpace) (F : Finset ℕ) : Set MinkowskiSpace :=
  ⋃ i ∈ F, e i

private theorem exists_coupling_of_map_eq {Ω Θ : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [MeasurableEq Θ]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {Φ : Ω → Θ} (hΦ : Measurable Φ) (heq : P.map Φ = Q.map Φ) :
    ∃ M : Measure (Θ × (Ω × Ω)),
      IsProbabilityMeasure M ∧
      M.map (fun p => p.2.1) = P ∧
      M.map (fun p => p.2.2) = Q ∧
      ∀ᵐ p ∂M, Φ p.2.1 = Φ p.2.2 := by
  let ρ₁ : Measure (Θ × Ω) := P.map fun x => (Φ x, x)
  let ρ₂ : Measure (Θ × Ω) := Q.map fun y => (Φ y, y)
  have hprod : Measurable (fun x : Ω => (Φ x, x)) := hΦ.prodMk measurable_id
  have : IsProbabilityMeasure ρ₁ := prob_map hprod
  have : IsProbabilityMeasure ρ₂ := prob_map hprod
  have hfst₁ : ρ₁.fst = P.map Φ := by
    rw [Measure.fst, Measure.map_map measurable_fst hprod]
    rfl
  have hfst₂ : ρ₂.fst = Q.map Φ := by
    rw [Measure.fst, Measure.map_map measurable_fst hprod]
    rfl
  have hfst_eq : ρ₂.fst = ρ₁.fst := by rw [hfst₁, hfst₂, heq]
  have hsnd₁ : ρ₁.snd = P := by
    rw [Measure.snd, Measure.map_map measurable_snd hprod]
    exact Measure.map_id
  have hsnd₂ : ρ₂.snd = Q := by
    rw [Measure.snd, Measure.map_map measurable_snd hprod]
    exact Measure.map_id
  let lam : Measure Θ := ρ₁.fst
  have : IsProbabilityMeasure lam := by
    dsimp only [lam]
    rw [hfst₁]
    exact prob_map hΦ
  let κ : Kernel Θ (Ω × Ω) := ρ₁.condKernel ×ₖ ρ₂.condKernel
  let M : Measure (Θ × (Ω × Ω)) := lam ⊗ₘ κ
  have hM_prob : IsProbabilityMeasure M := inferInstance
  have hM₁ : M.map (Prod.map id Prod.fst) = ρ₁ := by
    have h1 := (Measure.compProd_map (μ := lam) (κ := κ) measurable_fst).symm
    have h2 : κ.map Prod.fst = ρ₁.condKernel :=
      (Kernel.fst_eq κ).symm.trans (Kernel.fst_prod _ _)
    rw [h2] at h1
    exact h1.trans (ρ₁.disintegrate ρ₁.condKernel)
  have hM₂ : M.map (Prod.map id Prod.snd) = ρ₂ := by
    have h1 := (Measure.compProd_map (μ := lam) (κ := κ) measurable_snd).symm
    have h2 : κ.map Prod.snd = ρ₂.condKernel :=
      (Kernel.snd_eq κ).symm.trans (Kernel.snd_prod _ _)
    rw [h2] at h1
    refine h1.trans ?_
    dsimp only [lam]
    rw [← hfst_eq]
    exact ρ₂.disintegrate ρ₂.condKernel
  have hMx : M.map (fun p : Θ × (Ω × Ω) => p.2.1) = P := by
    have hcomp : (fun p : Θ × (Ω × Ω) => p.2.1) = Prod.snd ∘ Prod.map id Prod.fst := rfl
    rw [hcomp, ← Measure.map_map measurable_snd (measurable_id.prodMap measurable_fst), hM₁]
    exact hsnd₁
  have hMy : M.map (fun p : Θ × (Ω × Ω) => p.2.2) = Q := by
    have hcomp : (fun p : Θ × (Ω × Ω) => p.2.2) = Prod.snd ∘ Prod.map id Prod.snd := rfl
    rw [hcomp, ← Measure.map_map measurable_snd (measurable_id.prodMap measurable_snd), hM₂]
    exact hsnd₂
  have hdiag : MeasurableSet {q : Θ × Ω | Φ q.2 = q.1} :=
    measurableSet_eq_fun (hΦ.comp measurable_snd) measurable_fst
  have hρ₁_eq : ∀ᵐ q ∂ρ₁, Φ q.2 = q.1 := by
    rw [ae_iff]
    change (P.map fun x => (Φ x, x)) {q : Θ × Ω | Φ q.2 = q.1}ᶜ = 0
    rw [Measure.map_apply hprod hdiag.compl]
    have hemp : (fun x : Ω => (Φ x, x)) ⁻¹' {q : Θ × Ω | Φ q.2 = q.1}ᶜ = ∅ := by
      ext x; simp
    rw [hemp, measure_empty]
  have hρ₂_eq : ∀ᵐ q ∂ρ₂, Φ q.2 = q.1 := by
    rw [ae_iff]
    change (Q.map fun y => (Φ y, y)) {q : Θ × Ω | Φ q.2 = q.1}ᶜ = 0
    rw [Measure.map_apply hprod hdiag.compl]
    have hemp : (fun y : Ω => (Φ y, y)) ⁻¹' {q : Θ × Ω | Φ q.2 = q.1}ᶜ = ∅ := by
      ext y; simp
    rw [hemp, measure_empty]
  have hM_eq₁ : ∀ᵐ p ∂M, Φ p.2.1 = p.1 :=
    ae_of_ae_map (measurable_id.prodMap measurable_fst).aemeasurable (hM₁.symm ▸ hρ₁_eq)
  have hM_eq₂ : ∀ᵐ p ∂M, Φ p.2.2 = p.1 :=
    ae_of_ae_map (measurable_id.prodMap measurable_snd).aemeasurable (hM₂.symm ▸ hρ₂_eq)
  refine ⟨M, hM_prob, hMx, hMy, ?_⟩
  filter_upwards [hM_eq₁, hM_eq₂] with p h1 h2
  exact h1.trans h2.symm

private theorem exists_coupled_dense_empirical_sequences
    {μ ν : Measure MinkowskiSpace}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [Measure.IsOpenPosMeasure μ] [Measure.IsOpenPosMeasure ν]
    (hlaw : ∀ k : ℕ, causalOrderTableLaw μ k = causalOrderTableLaw ν k)
    (e : ℕ → Set MinkowskiSpace) (he : ∀ i, IsOpen (e i)) :
    ∃ x y : ℕ → MinkowskiSpace,
      DenseRange x ∧ DenseRange y ∧
      (∀ i j, MinkowskiPrecedes (x i) (x j) ↔ MinkowskiPrecedes (y i) (y j)) ∧
      (∀ F : Finset ℕ, Tendsto
        (fun N : ℕ =>
          (∑ n ∈ Finset.range (N + 1),
            (basisUnion e F).indicator (fun _ => (1 : ℝ)) (x n)) / ((N + 1 : ℕ) : ℝ))
        atTop (𝓝 (μ (basisUnion e F)).toReal)) ∧
      (∀ F : Finset ℕ, Tendsto
        (fun N : ℕ =>
          (∑ n ∈ Finset.range (N + 1),
            (basisUnion e F).indicator (fun _ => (1 : ℝ)) (y n)) / ((N + 1 : ℕ) : ℝ))
        atTop (𝓝 (ν (basisUnion e F)).toReal)) := by
  let Pμ : Measure (ℕ → MinkowskiSpace) := Measure.infinitePi fun _ : ℕ => μ
  let Pν : Measure (ℕ → MinkowskiSpace) := Measure.infinitePi fun _ : ℕ => ν
  have hΦlaw : Pμ.map infiniteCausalOrderTable = Pν.map infiniteCausalOrderTable :=
    infiniteCausalOrderTable_law_eq hlaw
  obtain ⟨M, hM_prob, hMx, hMy, hM_eq⟩ :=
    exists_coupling_of_map_eq measurable_infiniteCausalOrderTable hΦlaw
  have : IsProbabilityMeasure M := hM_prob
  have hPμ_good : ∀ᵐ x ∂Pμ, DenseRange x ∧
      ∀ F : Finset ℕ, Tendsto
        (fun N : ℕ =>
          (∑ n ∈ Finset.range (N + 1),
            (basisUnion e F).indicator (fun _ => (1 : ℝ)) (x n)) / ((N + 1 : ℕ) : ℝ))
        atTop (𝓝 (μ (basisUnion e F)).toReal) := by
    refine (ae_denseRange_infinitePi (μ := μ)).and ?_
    rw [ae_all_iff]
    intro F
    exact ae_empirical_open (isOpen_biUnion fun i _ => he i)
  have hPν_good : ∀ᵐ y ∂Pν, DenseRange y ∧
      ∀ F : Finset ℕ, Tendsto
        (fun N : ℕ =>
          (∑ n ∈ Finset.range (N + 1),
            (basisUnion e F).indicator (fun _ => (1 : ℝ)) (y n)) / ((N + 1 : ℕ) : ℝ))
        atTop (𝓝 (ν (basisUnion e F)).toReal) := by
    refine (ae_denseRange_infinitePi (μ := ν)).and ?_
    rw [ae_all_iff]
    intro F
    exact ae_empirical_open (isOpen_biUnion fun i _ => he i)
  have hM_x : ∀ᵐ p ∂M, DenseRange p.2.1 ∧
      ∀ F : Finset ℕ, Tendsto
        (fun N : ℕ =>
          (∑ n ∈ Finset.range (N + 1),
            (basisUnion e F).indicator (fun _ => (1 : ℝ)) (p.2.1 n)) / ((N + 1 : ℕ) : ℝ))
        atTop (𝓝 (μ (basisUnion e F)).toReal) :=
    ae_of_ae_map (measurable_fst.comp measurable_snd).aemeasurable (hMx.symm ▸ hPμ_good)
  have hM_y : ∀ᵐ p ∂M, DenseRange p.2.2 ∧
      ∀ F : Finset ℕ, Tendsto
        (fun N : ℕ =>
          (∑ n ∈ Finset.range (N + 1),
            (basisUnion e F).indicator (fun _ => (1 : ℝ)) (p.2.2 n)) / ((N + 1 : ℕ) : ℝ))
        atTop (𝓝 (ν (basisUnion e F)).toReal) :=
    ae_of_ae_map (measurable_snd.comp measurable_snd).aemeasurable (hMy.symm ▸ hPν_good)
  have hall : ∀ᵐ p ∂M,
      infiniteCausalOrderTable p.2.1 = infiniteCausalOrderTable p.2.2 ∧
      (DenseRange p.2.1 ∧
        ∀ F : Finset ℕ, Tendsto
          (fun N : ℕ =>
            (∑ n ∈ Finset.range (N + 1),
              (basisUnion e F).indicator (fun _ => (1 : ℝ)) (p.2.1 n)) / ((N + 1 : ℕ) : ℝ))
          atTop (𝓝 (μ (basisUnion e F)).toReal)) ∧
      (DenseRange p.2.2 ∧
        ∀ F : Finset ℕ, Tendsto
          (fun N : ℕ =>
            (∑ n ∈ Finset.range (N + 1),
              (basisUnion e F).indicator (fun _ => (1 : ℝ)) (p.2.2 n)) / ((N + 1 : ℕ) : ℝ))
          atTop (𝓝 (ν (basisUnion e F)).toReal)) :=
    hM_eq.and (hM_x.and hM_y)
  obtain ⟨⟨t, x, y⟩, hΦxy, ⟨hx_d, hx_e⟩, ⟨hy_d, hy_e⟩⟩ := hall.exists
  refine ⟨x, y, hx_d, hy_d, fun i j => ?_, hx_e, hy_e⟩
  have hij := congrFun hΦxy (i, j)
  classical
  simpa [infiniteCausalOrderTable] using congrArg (· = true) hij

private theorem measure_preimage_le_of_empirical
    {μ ν : Measure MinkowskiSpace} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {e : ℕ → Set MinkowskiSpace} (he : ∀ i, IsOpen (e i))
    (he_cover : ∀ U : Set MinkowskiSpace, IsOpen U → ∀ z ∈ U, ∃ i, z ∈ e i ∧ e i ⊆ U)
    {x y : ℕ → MinkowskiSpace} {F : MinkowskiSpace ≃ₜ MinkowskiSpace}
    (hFy : ∀ n, y n = F (x n))
    (hx_e : ∀ S : Finset ℕ, Tendsto
      (fun N : ℕ =>
        (∑ n ∈ Finset.range (N + 1),
          (basisUnion e S).indicator (fun _ => (1 : ℝ)) (x n)) / ((N + 1 : ℕ) : ℝ))
      atTop (𝓝 (μ (basisUnion e S)).toReal))
    (hy_e : ∀ S : Finset ℕ, Tendsto
      (fun N : ℕ =>
        (∑ n ∈ Finset.range (N + 1),
          (basisUnion e S).indicator (fun _ => (1 : ℝ)) (y n)) / ((N + 1 : ℕ) : ℝ))
      atTop (𝓝 (ν (basisUnion e S)).toReal))
    {O : Set MinkowskiSpace} (hO : IsOpen O) :
    μ (F ⁻¹' O) ≤ ν O := by
  have happrox : ∀ U : Set MinkowskiSpace, IsOpen U →
      ∃ G : ℕ → Finset ℕ, Monotone G ∧ (∀ m, basisUnion e (G m) ⊆ U) ∧
        (⋃ m, basisUnion e (G m)) = U := by
    intro U hU
    classical
    refine ⟨fun m => (Finset.range m).filter fun i => e i ⊆ U, ?_, ?_, ?_⟩
    · intro m₁ m₂ hm i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      exact ⟨lt_of_lt_of_le hi.1 hm, hi.2⟩
    · intro m z hz
      simp only [basisUnion, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range] at hz
      obtain ⟨i, ⟨-, hiU⟩, hzi⟩ := hz
      exact hiU hzi
    · ext z
      simp only [Set.mem_iUnion, basisUnion, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨m, i, ⟨-, hiU⟩, hzi⟩
        exact hiU hzi
      · intro hzU
        obtain ⟨i, hzi, hiU⟩ := he_cover U hU z hzU
        exact ⟨i + 1, i, ⟨Nat.lt_succ_self i, hiU⟩, hzi⟩
  have hbasis : ∀ S : Finset ℕ, μ (F ⁻¹' basisUnion e S) ≤ ν (basisUnion e S) := by
    intro S
    have hSopen : IsOpen (basisUnion e S) := isOpen_biUnion fun i _ => he i
    obtain ⟨G, hGmono, hGsub, hGunion⟩ :=
      happrox (F ⁻¹' basisUnion e S) (hSopen.preimage F.continuous)
    have hstep : ∀ m : ℕ, μ (basisUnion e (G m)) ≤ ν (basisUnion e S) := by
      intro m
      have hreal : (μ (basisUnion e (G m))).toReal ≤ (ν (basisUnion e S)).toReal := by
        refine le_of_tendsto_of_tendsto (hx_e (G m)) (hy_e S) ?_
        filter_upwards [eventually_ge_atTop 0] with N _
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (N + 1))
        refine Finset.sum_le_sum fun n _ => ?_
        by_cases hmem : x n ∈ basisUnion e (G m)
        · have hy_mem : y n ∈ basisUnion e S := by
            rw [hFy n]
            exact hGsub m hmem
          simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hy_mem]
        · rw [Set.indicator_of_notMem hmem]
          exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
      exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top ν _)).1 hreal
    have hmonoSet : Monotone (fun m => basisUnion e (G m)) := fun m₁ m₂ hm z hz => by
      simp only [basisUnion, Set.mem_iUnion] at hz ⊢
      obtain ⟨i, hi, hzi⟩ := hz
      exact ⟨i, hGmono hm hi, hzi⟩
    rw [← hGunion, hmonoSet.measure_iUnion]
    exact iSup_le hstep
  obtain ⟨G, hGmono, -, hGunion⟩ := happrox O hO
  have hmonoO : Monotone (fun m => basisUnion e (G m)) := fun m₁ m₂ hm z hz => by
    simp only [basisUnion, Set.mem_iUnion] at hz ⊢
    obtain ⟨i, hi, hzi⟩ := hz
    exact ⟨i, hGmono hm hi, hzi⟩
  have hmonoPre : Monotone (fun m => F ⁻¹' basisUnion e (G m)) :=
    fun m₁ m₂ hm => preimage_mono (hmonoO hm)
  have hpreU : (⋃ m, F ⁻¹' basisUnion e (G m)) = F ⁻¹' O := by
    rw [← preimage_iUnion, hGunion]
  rw [← hpreU, hmonoPre.measure_iUnion, ← hGunion, hmonoO.measure_iUnion]
  exact iSup_mono fun m => hbasis (G m)

end Helpers

section FlatMinkowskiRecovery

theorem causalOrderTableLaw_eq_of_lorentz_dilation
    {μ ν : Measure MinkowskiSpace} [IsProbabilityMeasure μ]
    {c : ℝ} (hc : 0 < c) {L : MinkowskiSpace →ₗ[ℝ] MinkowskiSpace}
    (hL : LCQFT.IsOrthochronousLorentz L) {a : MinkowskiSpace}
    (hmap : ν = μ.map (fun x => c • L x + a)) (k : ℕ) :
    causalOrderTableLaw μ k = causalOrderTableLaw ν k := by
  let F := lorentzDilationHomeomorph hc hL a
  have hF_meas : Measurable (fun x : MinkowskiSpace => c • L x + a) := F.continuous.measurable
  have : IsProbabilityMeasure (μ.map (fun x => c • L x + a)) := prob_map hF_meas
  have hF_iso : LCQFT.IsCausalIso F.toEquiv := lorentzDilationHomeomorph_isCausalIso hc hL a
  unfold causalOrderTableLaw
  rw [hmap, ← Measure.pi_map_pi (fun _ : Fin k => hF_meas.aemeasurable),
    Measure.map_map measurable_causalOrderTable (measurable_pi_map_const hF_meas)]
  congr 1
  funext x i j
  classical
  have hiff : MinkowskiPrecedes (c • L (x i) + a) (c • L (x j) + a) ↔
      MinkowskiPrecedes (x i) (x j) := hF_iso (x i) (x j)
  simp [causalOrderTable, hiff]

theorem lorentz_dilation_of_causalOrderTableLaw_eq
    {μ ν : Measure MinkowskiSpace}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [Measure.IsOpenPosMeasure μ] [Measure.IsOpenPosMeasure ν]
    (hlaw : ∀ k : ℕ, causalOrderTableLaw μ k = causalOrderTableLaw ν k) :
    ∃ c : ℝ, 0 < c ∧ ∃ L : MinkowskiSpace →ₗ[ℝ] MinkowskiSpace,
      LCQFT.IsOrthochronousLorentz L ∧ ∃ a : MinkowskiSpace,
        ν = μ.map (fun x => c • L x + a) := by
  obtain ⟨e, he, he_cover⟩ := exists_basis_enum
  obtain ⟨x, y, hx_d, hy_d, hxy, hx_e, hy_e⟩ :=
    exists_coupled_dense_empirical_sequences hlaw e he
  obtain ⟨c, hc, L, hL, a, hmap_seq⟩ :=
    (LCQFT.dense_same_order_iff_lorentz_dilation_minkowski hx_d hy_d).1 hxy
  refine ⟨c, hc, L, hL, a, ?_⟩
  let F := lorentzDilationHomeomorph hc hL a
  have hFy : ∀ n, y n = F (x n) := hmap_seq
  have hFx : ∀ n, x n = F.symm (y n) := fun n => by rw [hFy n, F.symm_apply_apply]
  have hle1 : ∀ O : Set MinkowskiSpace, IsOpen O → μ (F ⁻¹' O) ≤ ν O := fun O hO =>
    measure_preimage_le_of_empirical he he_cover hFy hx_e hy_e hO
  have hle2 : ∀ O : Set MinkowskiSpace, IsOpen O → ν O ≤ μ (F ⁻¹' O) := by
    intro O hO
    have h := measure_preimage_le_of_empirical (F := F.symm) he he_cover hFx hy_e hx_e
      (hO.preimage F.continuous)
    have hpre : F.symm ⁻¹' (F ⁻¹' O) = O := by
      ext z; simp
    rwa [hpre] at h
  have hgen : (inferInstance : MeasurableSpace MinkowskiSpace) =
      MeasurableSpace.generateFrom {O : Set MinkowskiSpace | IsOpen O} :=
    BorelSpace.measurable_eq
  have hpi : IsPiSystem {O : Set MinkowskiSpace | IsOpen O} := by
    intro s hs t ht _
    exact IsOpen.inter (show IsOpen s from hs) (show IsOpen t from ht)
  refine Measure.ext_of_generateFrom_of_iUnion {O : Set MinkowskiSpace | IsOpen O}
    (fun _ => Set.univ) hgen hpi (iUnion_const Set.univ)
    (fun _ => show IsOpen (Set.univ : Set MinkowskiSpace) from isOpen_univ)
    (fun _ => measure_ne_top ν _) fun O hO => ?_
  change ν O = (μ.map F) O
  rw [Measure.map_apply F.continuous.measurable hO.measurableSet]
  exact le_antisymm (hle2 O hO) (hle1 O hO)

theorem random_order_table_law_eq_iff_lorentz_dilation_minkowski
    {μ ν : Measure MinkowskiSpace}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [Measure.IsOpenPosMeasure μ] [Measure.IsOpenPosMeasure ν] :
    (∀ k : ℕ, causalOrderTableLaw μ k = causalOrderTableLaw ν k) ↔
      ∃ c : ℝ, 0 < c ∧ ∃ L : MinkowskiSpace →ₗ[ℝ] MinkowskiSpace,
        LCQFT.IsOrthochronousLorentz L ∧ ∃ a : MinkowskiSpace,
          ν = μ.map (fun x => c • L x + a) :=
  ⟨lorentz_dilation_of_causalOrderTableLaw_eq, fun ⟨_, hc, _, hL, _, hmap⟩ k =>
    causalOrderTableLaw_eq_of_lorentz_dilation hc hL hmap k⟩

theorem flat_4d_random_order_recovery_witness :
    let μ : Measure MinkowskiSpace :=
      Measure.pi fun _ : Fin 4 => ProbabilityTheory.gaussianReal 0 1
    let f : MinkowskiSpace → MinkowskiSpace :=
      fun x => (2 : ℝ) • AlexandrovZeeman.boost01 1 x + ![1, 2, 3, 4]
    let ν : Measure MinkowskiSpace := μ.map f
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Measure.IsOpenPosMeasure μ ∧ Measure.IsOpenPosMeasure ν ∧
      μ ≠ ν ∧
      (∀ k : ℕ, causalOrderTableLaw μ k = causalOrderTableLaw ν k) ∧
      (∃ c : ℝ, 0 < c ∧ ∃ L : MinkowskiSpace →ₗ[ℝ] MinkowskiSpace,
        LCQFT.IsOrthochronousLorentz L ∧ ∃ a : MinkowskiSpace,
          ν = μ.map (fun x => c • L x + a)) := by
  intro μ f ν
  have : Measure.IsOpenPosMeasure (ProbabilityTheory.gaussianReal 0 1) :=
    isOpenPosMeasure_gaussianReal_std
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hμ_open : Measure.IsOpenPosMeasure μ := isOpenPosMeasure_pi_real
  have hL : LCQFT.IsOrthochronousLorentz (AlexandrovZeeman.boost01 1) :=
    boost01_lcqft_isOrthochronousLorentz 1
  let F := lorentzDilationHomeomorph (by norm_num : (0 : ℝ) < 2) hL ![1, 2, 3, 4]
  have hf_eq : f = F := rfl
  have hν_prob : IsProbabilityMeasure ν := prob_map F.continuous.measurable
  have hν_open : Measure.IsOpenPosMeasure ν :=
    F.continuous.isOpenPosMeasure_map F.surjective
  have hlaw : ∀ k : ℕ, causalOrderTableLaw μ k = causalOrderTableLaw ν k := fun k =>
    causalOrderTableLaw_eq_of_lorentz_dilation (by norm_num) hL rfl k
  have hne : μ ≠ ν := by
    intro heq
    have hint_coord : ∀ i : Fin 4, Integrable (fun x : MinkowskiSpace => x i) μ ∧
        ∫ x : MinkowskiSpace, x i ∂μ = 0 := by
      intro i
      have hmp := measurePreserving_eval (fun _ : Fin 4 => ProbabilityTheory.gaussianReal 0 1) i
      have hid_int : Integrable (fun t : ℝ => t) (ProbabilityTheory.gaussianReal 0 1) :=
        (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
      refine ⟨hmp.integrable_comp_of_integrable hid_int, ?_⟩
      have hmap_i : μ.map (fun x : MinkowskiSpace => x i) = ProbabilityTheory.gaussianReal 0 1 :=
        hmp.map_eq
      have h1 : ∫ y : ℝ, y ∂(μ.map (fun x : MinkowskiSpace => x i)) =
          ∫ x : MinkowskiSpace, x i ∂μ :=
        integral_map (measurable_pi_apply i).aemeasurable aestronglyMeasurable_id
      rw [hmap_i, ProbabilityTheory.integral_id_gaussianReal] at h1
      exact h1.symm
    have h0_μ : ∫ x : MinkowskiSpace, x 0 ∂μ = 0 := (hint_coord 0).2
    have h0_ν : ∫ x : MinkowskiSpace, x 0 ∂ν = 1 := by
      dsimp only [ν]
      rw [hf_eq, integral_map F.continuous.measurable.aemeasurable
        (continuous_apply (0 : Fin 4)).aestronglyMeasurable]
      have hfx0 : ∀ x : MinkowskiSpace, (F x) 0 =
          (2 * Real.cosh 1) * x 0 + (2 * Real.sinh 1) * x 1 + 1 := by
        intro x
        simp only [F, lorentzDilationHomeomorph_apply, AlexandrovZeeman.boost01, LinearMap.coe_mk,
          AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
        ring
      simp_rw [hfx0]
      have h1 : Integrable (fun x : MinkowskiSpace => 2 * Real.cosh 1 * x 0) μ :=
        (hint_coord 0).1.const_mul (2 * Real.cosh 1)
      have h2 : Integrable (fun x : MinkowskiSpace => 2 * Real.sinh 1 * x 1) μ :=
        (hint_coord 1).1.const_mul (2 * Real.sinh 1)
      have h12 : Integrable (fun x : MinkowskiSpace =>
          2 * Real.cosh 1 * x 0 + 2 * Real.sinh 1 * x 1) μ := h1.add h2
      rw [integral_add h12 (integrable_const (1 : ℝ)), integral_add h1 h2,
        integral_const_mul, integral_const_mul, (hint_coord 0).2, (hint_coord 1).2]
      simp
    rw [heq] at h0_μ
    linarith
  exact ⟨hμ_prob, hν_prob, hμ_open, hν_open, hne, hlaw,
    ⟨2, by norm_num, AlexandrovZeeman.boost01 1, hL, ![1, 2, 3, 4], rfl⟩⟩

end FlatMinkowskiRecovery

section ConformallyFlatHelpers

private theorem volDensity_conformal4 {Ω : MinkowskiSpace → ℝ} {x : MinkowskiSpace}
    (hΩ : 0 < Ω x) :
    CurvedVolumeMetricRecovery.volDensity
      (fun z => Ω z • CurvedNullToTensor.minkowskiMat) x = (Ω x) ^ 2 := by
  unfold CurvedVolumeMetricRecovery.volDensity
  rw [Matrix.det_smul, Fintype.card_fin, CurvedVolumeMetricRecovery.minkowskiMat_det,
    mul_neg, mul_one, abs_neg, abs_of_pos (pow_pos hΩ 4)]
  have hpow : (Ω x) ^ 4 = ((Ω x) ^ 2) ^ 2 := by ring
  rw [hpow, Real.sqrt_sq (sq_nonneg _)]

private theorem lorentzianVolumeMeasure_apply {Ω : MinkowskiSpace → ℝ}
    {S : Set MinkowskiSpace} (hS : MeasurableSet S) :
    lorentzianVolumeMeasure Ω S =
      CurvedVolumeMetricRecovery.lorentzianVolume
        (fun z => Ω z • CurvedNullToTensor.minkowskiMat) S :=
  withDensity_apply _ hS

private theorem lorentzianVolumeMeasure_isOpenPos {Ω : MinkowskiSpace → ℝ}
    (hΩ_cont : Continuous Ω) (hΩ : ∀ x, 0 < Ω x) :
    Measure.IsOpenPosMeasure (lorentzianVolumeMeasure Ω) := by
  have hdens : (fun x => ENNReal.ofReal
      (CurvedVolumeMetricRecovery.volDensity (fun z => Ω z • CurvedNullToTensor.minkowskiMat) x)) =
      fun x => ENNReal.ofReal ((Ω x) ^ 2) := funext fun x => by rw [volDensity_conformal4 (hΩ x)]
  unfold lorentzianVolumeMeasure
  rw [hdens]
  refine isOpenPosMeasure_withDensity ?_ fun x => ENNReal.ofReal_pos.2 (sq_pos_of_pos (hΩ x))
  exact ENNReal.measurable_ofReal.comp ((hΩ_cont.pow 2).measurable)

private theorem lorentzianVolume_univ_pos {Ω : MinkowskiSpace → ℝ}
    (hΩ_cont : Continuous Ω) (hΩ : ∀ x, 0 < Ω x) :
    0 < CurvedVolumeMetricRecovery.lorentzianVolume
      (fun z => Ω z • CurvedNullToTensor.minkowskiMat) Set.univ := by
  have : Measure.IsOpenPosMeasure (lorentzianVolumeMeasure Ω) :=
    lorentzianVolumeMeasure_isOpenPos hΩ_cont hΩ
  rw [← lorentzianVolumeMeasure_apply MeasurableSet.univ]
  exact isOpen_univ.measure_pos _ ⟨0, mem_univ 0⟩

private theorem normalizedLorentzianMeasure_isProbability {Ω : MinkowskiSpace → ℝ}
    (hΩ_cont : Continuous Ω) (hΩ : ∀ x, 0 < Ω x)
    (hfin : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun z => Ω z • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤) :
    IsProbabilityMeasure (normalizedLorentzianMeasure Ω) := by
  constructor
  unfold normalizedLorentzianMeasure
  rw [smul_apply, smul_eq_mul, lorentzianVolumeMeasure_apply MeasurableSet.univ]
  exact ENNReal.inv_mul_cancel (lorentzianVolume_univ_pos hΩ_cont hΩ).ne' hfin.ne

private theorem normalizedLorentzianMeasure_isOpenPos {Ω : MinkowskiSpace → ℝ}
    (hΩ_cont : Continuous Ω) (hΩ : ∀ x, 0 < Ω x)
    (hfin : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun z => Ω z • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤) :
    Measure.IsOpenPosMeasure (normalizedLorentzianMeasure Ω) := by
  have : Measure.IsOpenPosMeasure (lorentzianVolumeMeasure Ω) :=
    lorentzianVolumeMeasure_isOpenPos hΩ_cont hΩ
  unfold normalizedLorentzianMeasure
  exact Measure.isOpenPosMeasure_smul (lorentzianVolumeMeasure Ω) (ENNReal.inv_ne_zero.2 hfin.ne)

private theorem normalizedLorentzianMeasure_ac_volume (Ω : MinkowskiSpace → ℝ) :
    normalizedLorentzianMeasure Ω ≪ volume := by
  unfold normalizedLorentzianMeasure lorentzianVolumeMeasure
  intro s hs
  rw [smul_apply, smul_eq_mul,
    withDensity_absolutelyContinuous volume _ hs, mul_zero]

private theorem volume_lightCone_eq_zero (p : MinkowskiSpace) :
    volume {q : MinkowskiSpace | lorentzInner (q - p) (q - p) = 0} = 0 := by
  let e : MinkowskiSpace ≃ᵐ ℝ × (Fin 3 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  let C : Set MinkowskiSpace := {q | lorentzInner (q - p) (q - p) = 0}
  have hC_meas : MeasurableSet C := by
    have hclosed : IsClosed C := by
      have hcont : Continuous fun q : MinkowskiSpace => lorentzInner (q - p) (q - p) := by
        simp only [lorentzInner_apply, Pi.sub_apply]
        fun_prop
      exact isClosed_eq hcont continuous_const
    exact hclosed.measurableSet
  have heC : MeasurableSet (e.symm ⁻¹' C) := e.symm.measurable hC_meas
  have hvol : volume C = (volume.prod volume) (e.symm ⁻¹' C) := by
    rw [← hmp.map_eq, Measure.map_apply e.measurable heC]
    rfl
  rw [hvol, Measure.prod_apply_symm heC]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right heC)).2 ?_
  refine ae_of_all volume fun v => ?_
  let r : ℝ := Real.sqrt (∑ i : Fin 3, (v i - p i.succ) ^ 2)
  have hsub : (fun t => (t, v)) ⁻¹' (e.symm ⁻¹' C) ⊆ ({p 0 + r, p 0 - r} : Set ℝ) := by
    intro t ht
    have h0 : lorentzInner (e.symm (t, v) - p) (e.symm (t, v) - p) = 0 := ht
    rw [lorentzInner_apply] at h0
    have hcoords0 : e.symm (t, v) 0 = t :=
      Fin.insertNth_apply_same (α := fun _ : Fin 4 => ℝ) 0 t v
    have hcoords1 : e.symm (t, v) 1 = v 0 :=
      Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => ℝ) 0 t v 0
    have hcoords2 : e.symm (t, v) 2 = v 1 :=
      Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => ℝ) 0 t v 1
    have hcoords3 : e.symm (t, v) 3 = v 2 :=
      Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => ℝ) 0 t v 2
    simp only [Pi.sub_apply, hcoords0, hcoords1, hcoords2, hcoords3] at h0
    have hr2 : r ^ 2 = (v 0 - p 1) ^ 2 + (v 1 - p 2) ^ 2 + (v 2 - p 3) ^ 2 := by
      dsimp only [r]
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_three]
      rfl
    have hsq : (t - p 0) ^ 2 = r ^ 2 := by nlinarith
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hpos | hneg
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  exact measure_mono_null hsub ((Set.toFinite _).measure_zero volume)

private theorem measurable_curvedChronologicalOrderTable {Ω : MinkowskiSpace → ℝ}
    (hΩ : ∀ x, 0 < Ω x) {k : ℕ} :
    Measurable (curvedChronologicalOrderTable Ω (k := k)) := by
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
  have hopen : IsOpen
      {x : Fin k → MinkowskiSpace | AlexandrovZeeman.Chronological (x i) (x j)} := by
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
    exact h1.inter h2
  exact hopen.measurableSet

private def closeDiag {k : ℕ} (T : Fin k → Fin k → Bool) : Fin k → Fin k → Bool :=
  fun i j => if i = j then true else T i j

private theorem causalOrderTableLaw_eq_map_closeDiag {Ω : MinkowskiSpace → ℝ}
    (hΩ_cont : Continuous Ω) (hΩ : ∀ x, 0 < Ω x)
    (hfin : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun z => Ω z • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤) (k : ℕ) :
    causalOrderTableLaw (normalizedLorentzianMeasure Ω) k =
      (conformallyFlatOrderTableLaw Ω k).map closeDiag := by
  let μ := normalizedLorentzianMeasure Ω
  have : IsProbabilityMeasure μ := normalizedLorentzianMeasure_isProbability hΩ_cont hΩ hfin
  have hac : μ ≪ volume := normalizedLorentzianMeasure_ac_volume Ω
  have hclose : Measurable (closeDiag (k := k)) := measurable_of_finite _
  unfold causalOrderTableLaw conformallyFlatOrderTableLaw
  rw [Measure.map_map hclose (measurable_curvedChronologicalOrderTable hΩ)]
  refine Measure.map_congr ?_
  have hpair_ae : ∀ i j : Fin k, i ≠ j →
      ∀ᵐ x ∂(Measure.pi fun _ : Fin k => μ),
        lorentzInner (x j - x i) (x j - x i) ≠ 0 := by
    intro i j hij
    have hnull : (Measure.pi fun _ : Fin k => μ)
        {x : Fin k → MinkowskiSpace | lorentzInner (x j - x i) (x j - x i) = 0} = 0 := by
      let S : Set (MinkowskiSpace × MinkowskiSpace) :=
        {p | lorentzInner (p.2 - p.1) (p.2 - p.1) = 0}
      have hS_meas : MeasurableSet S := by
        have hcont : Continuous fun p : MinkowskiSpace × MinkowskiSpace =>
            lorentzInner (p.2 - p.1) (p.2 - p.1) := by
          simp only [lorentzInner_apply, Pi.sub_apply]
          fun_prop
        exact (isClosed_eq hcont continuous_const).measurableSet
      have hproj : (Measure.pi fun _ : Fin k => μ).map (fun x => (x i, x j)) = μ.prod μ := by
        have hind := iIndepFun_pi (μ := fun _ : Fin k => μ)
          (X := fun _ => id) (fun _ => aemeasurable_id)
        have hpair := hind.indepFun hij
        have hlaw := (indepFun_iff_map_prod_eq_prod_map_map
          (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).1 hpair
        rw [hlaw, (measurePreserving_eval _ i).map_eq, (measurePreserving_eval _ j).map_eq]
      have hpre : (Measure.pi fun _ : Fin k => μ)
          {x : Fin k → MinkowskiSpace | lorentzInner (x j - x i) (x j - x i) = 0} =
          (μ.prod μ) S := by
        rw [← hproj,
          Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hS_meas]
        rfl
      rw [hpre, Measure.prod_apply hS_meas]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hS_meas)).2 ?_
      refine ae_of_all μ fun p => hac (volume_lightCone_eq_zero p)
    rw [ae_iff]
    simpa [not_not] using hnull
  have hall : ∀ᵐ x ∂(Measure.pi fun _ : Fin k => μ),
      ∀ i j : Fin k, i ≠ j → lorentzInner (x j - x i) (x j - x i) ≠ 0 := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · exact ae_of_all _ fun _ h => (h hij).elim
    · exact (hpair_ae i j hij).mono fun _ h _ => h
  filter_upwards [hall] with x hx
  funext i j
  classical
  by_cases hij : i = j
  · subst hij
    simp [causalOrderTable, closeDiag, minkowskiPrecedes_refl]
  · simp only [Function.comp_apply, closeDiag, hij, ↓reduceIte, causalOrderTable,
      curvedChronologicalOrderTable]
    have hiff : MinkowskiPrecedes (x i) (x j) ↔
        AlexandrovZeeman.CurvedChronological
          (fun z u v => Ω z * AlexandrovZeeman.minkowskiInner u v) (x i) (x j) := by
      rw [AlexandrovZeeman.curvedChronological_conformallyFlat_iff hΩ]
      have hne := hx i j hij
      unfold MinkowskiPrecedes AlexandrovZeeman.Chronological AlexandrovZeeman.minkowskiQuad
      rw [lorentzInner_eq_minkowskiInner] at hne ⊢
      constructor
      · rintro ⟨h0, hq⟩
        have hqlt : AlexandrovZeeman.minkowskiInner (x j - x i) (x j - x i) < 0 :=
          lt_of_le_of_ne hq hne
        have h0lt : (x i) 0 < (x j) 0 := by
          refine lt_of_le_of_ne h0 fun h0eq => ?_
          have hqeq : AlexandrovZeeman.minkowskiInner (x j - x i) (x j - x i) =
              -((x j - x i) 0) ^ 2 +
                ∑ m ∈ Finset.univ.erase (0 : Fin 4), ((x j - x i) m) ^ 2 :=
            AlexandrovZeeman.minkowskiQuad_eq (x j - x i)
          have hss := AlexandrovZeeman.spatialSq_nonneg (x j - x i)
          have hzero : (x j - x i) 0 = 0 := by simp [h0eq]
          rw [hzero] at hqeq
          linarith
        exact ⟨h0lt, hqlt⟩
      · rintro ⟨h0, hq⟩
        exact ⟨h0.le, hq.le⟩
    simp [hiff]

private theorem isOrthochronousLorentz_inv_az
    {L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)}
    (hL : AlexandrovZeeman.IsOrthochronousLorentz L) :
    AlexandrovZeeman.IsOrthochronousLorentz hL.toLinearEquiv.symm.toLinearMap := by
  let e := hL.toLinearEquiv
  refine ⟨fun u v => ?_, ?_⟩
  · have h1 := hL.1 (e.symm u) (e.symm v)
    change AlexandrovZeeman.minkowskiInner (e (e.symm u)) (e (e.symm v)) =
      AlexandrovZeeman.minkowskiInner (e.symm u) (e.symm v) at h1
    rw [e.apply_symm_apply, e.apply_symm_apply] at h1
    exact h1.symm
  · have h1 := hL.1 (e.symm (Pi.single 0 1)) (Pi.single 0 1)
    change AlexandrovZeeman.minkowskiInner (e (e.symm (Pi.single 0 1))) (L (Pi.single 0 1)) =
      AlexandrovZeeman.minkowskiInner (e.symm (Pi.single 0 1)) (Pi.single 0 1) at h1
    rw [e.apply_symm_apply, AlexandrovZeeman.minkowskiInner_single_zero,
      AlexandrovZeeman.minkowskiInner_symm, AlexandrovZeeman.minkowskiInner_single_zero] at h1
    change 0 < e.symm (Pi.single 0 1) 0
    linarith [hL.2]

private theorem isOrthochronousLorentz_time_pos_of_timelike
    {L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)}
    (hL : AlexandrovZeeman.IsOrthochronousLorentz L)
    {v : Fin 4 → ℝ} (hv0 : 0 < v 0) (hvq : AlexandrovZeeman.minkowskiInner v v < 0) :
    0 < L v 0 := by
  have hnn : 0 ≤ L v 0 := hL.time_nonneg hv0.le hvq.le
  refine lt_of_le_of_ne hnn fun h0 => ?_
  have hq : AlexandrovZeeman.minkowskiQuad (L v) < 0 := by
    unfold AlexandrovZeeman.minkowskiQuad
    rw [hL.1]
    exact hvq
  rw [AlexandrovZeeman.minkowskiQuad_eq, ← h0] at hq
  have hss := AlexandrovZeeman.spatialSq_nonneg (L v)
  linarith

private theorem curvedChronological_preserved_of_homothety
    {Ω₁ Ω₂ : MinkowskiSpace → ℝ}
    (hΩ₁ : ∀ x, 0 < Ω₁ x) (hΩ₂ : ∀ y, 0 < Ω₂ y)
    {f : MinkowskiSpace → MinkowskiSpace}
    (hf_smooth : ContDiff ℝ ∞ f) (hf_homeo : IsHomeomorph f)
    (hfut : ∀ x, 0 < fderiv ℝ f x (Pi.single 0 1) 0)
    {s : ℝ} (hs : 0 < s)
    (hconf : ∀ x u v,
      Ω₂ (f x) * AlexandrovZeeman.minkowskiInner (fderiv ℝ f x u) (fderiv ℝ f x v) =
        s * (Ω₁ x * AlexandrovZeeman.minkowskiInner u v)) :
    ∀ x y,
      AlexandrovZeeman.CurvedChronological
        (fun z u v => Ω₁ z * AlexandrovZeeman.minkowskiInner u v) x y ↔
      AlexandrovZeeman.CurvedChronological
        (fun z u v => Ω₂ z * AlexandrovZeeman.minkowskiInner u v) (f x) (f y) := by
  have hL_at : ∀ x : MinkowskiSpace,
      let r := Real.sqrt (Ω₂ (f x) / (s * Ω₁ x))
      0 < r ∧ AlexandrovZeeman.IsOrthochronousLorentz (r • (fderiv ℝ f x).toLinearMap) := by
    intro x
    set r := Real.sqrt (Ω₂ (f x) / (s * Ω₁ x)) with hr_def
    have hfrac : 0 < Ω₂ (f x) / (s * Ω₁ x) := div_pos (hΩ₂ (f x)) (mul_pos hs (hΩ₁ x))
    have hrpos : 0 < r := Real.sqrt_pos.2 hfrac
    have hrsq : r * r = Ω₂ (f x) / (s * Ω₁ x) := Real.mul_self_sqrt hfrac.le
    refine ⟨hrpos, fun u v => ?_, ?_⟩
    · change AlexandrovZeeman.minkowskiInner (r • fderiv ℝ f x u) (r • fderiv ℝ f x v) =
        AlexandrovZeeman.minkowskiInner u v
      rw [AlexandrovZeeman.minkowskiInner_smul_left, AlexandrovZeeman.minkowskiInner_smul_right]
      have h1 := hconf x u v
      have hden2 : s * Ω₁ x ≠ 0 := (mul_pos hs (hΩ₁ x)).ne'
      calc
        r * (r * AlexandrovZeeman.minkowskiInner (fderiv ℝ f x u) (fderiv ℝ f x v))
            = (r * r) * AlexandrovZeeman.minkowskiInner (fderiv ℝ f x u) (fderiv ℝ f x v) := by
              ring
        _ = (Ω₂ (f x) / (s * Ω₁ x)) *
              AlexandrovZeeman.minkowskiInner (fderiv ℝ f x u) (fderiv ℝ f x v) := by
              rw [hrsq]
        _ = (Ω₂ (f x) * AlexandrovZeeman.minkowskiInner (fderiv ℝ f x u) (fderiv ℝ f x v)) /
              (s * Ω₁ x) := by
              ring
        _ = (s * (Ω₁ x * AlexandrovZeeman.minkowskiInner u v)) / (s * Ω₁ x) := by
              rw [h1]
        _ = AlexandrovZeeman.minkowskiInner u v := by
              rw [← mul_assoc, mul_div_cancel_left₀ _ hden2]
    · simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, Pi.smul_apply, smul_eq_mul]
      exact mul_pos hrpos (hfut x)
  have hfwd_seg : ∀ a b,
      AlexandrovZeeman.TimelikeCurveSegment
        (fun z u v => Ω₁ z * AlexandrovZeeman.minkowskiInner u v) a b →
      AlexandrovZeeman.TimelikeCurveSegment
        (fun z u v => Ω₂ z * AlexandrovZeeman.minkowskiInner u v) (f a) (f b) := by
    rintro a b ⟨γ, γ', hγ0, hγ1, hcont, hstep⟩
    refine ⟨fun t => f (γ t), fun t => fderiv ℝ f (γ t) (γ' t),
      by dsimp only; rw [hγ0], by dsimp only; rw [hγ1],
      hf_smooth.continuous.comp_continuousOn hcont, fun t ht => ?_⟩
    obtain ⟨hd, h0, hq⟩ := hstep t ht
    have hfd : HasFDerivAt f (fderiv ℝ f (γ t)) (γ t) :=
      (hf_smooth.differentiable (by simp) (γ t)).hasFDerivAt
    refine ⟨hfd.comp_hasDerivWithinAt t hd, ?_, ?_⟩
    · obtain ⟨hrpos, hL⟩ := hL_at (γ t)
      have hq_mink : AlexandrovZeeman.minkowskiInner (γ' t) (γ' t) < 0 :=
        neg_of_mul_neg_right hq (hΩ₁ (γ t)).le
      have hpos := isOrthochronousLorentz_time_pos_of_timelike hL h0 hq_mink
      simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, Pi.smul_apply,
        smul_eq_mul] at hpos
      exact pos_of_mul_pos_right hpos hrpos.le
    · dsimp only
      rw [hconf (γ t) (γ' t) (γ' t)]
      exact mul_neg_of_pos_of_neg hs hq
  let hhomeo := hf_homeo.homeomorph
  have hsymm_eq : ∀ x, hhomeo.symm (f x) = x := fun x => hhomeo.symm_apply_apply x
  have hfsymm_eq : ∀ y, f (hhomeo.symm y) = y := fun y => hhomeo.apply_symm_apply y
  have hbwd_seg : ∀ a b,
      AlexandrovZeeman.TimelikeCurveSegment
        (fun z u v => Ω₂ z * AlexandrovZeeman.minkowskiInner u v) a b →
      AlexandrovZeeman.TimelikeCurveSegment
        (fun z u v => Ω₁ z * AlexandrovZeeman.minkowskiInner u v)
        (hhomeo.symm a) (hhomeo.symm b) := by
    rintro a b ⟨γ, γ', hγ0, hγ1, hcont, hstep⟩
    have hinv_fderiv : ∀ y : MinkowskiSpace,
        ∃ Ainv : MinkowskiSpace →L[ℝ] MinkowskiSpace,
          HasFDerivAt hhomeo.symm Ainv y ∧
          ∀ w, 0 < w 0 → Ω₂ y * AlexandrovZeeman.minkowskiInner w w < 0 →
            0 < Ainv w 0 ∧
              Ω₁ (hhomeo.symm y) * AlexandrovZeeman.minkowskiInner (Ainv w) (Ainv w) < 0 := by
      intro y
      set x := hhomeo.symm y
      have hfx : f x = y := hfsymm_eq y
      obtain ⟨hrpos, hL⟩ := hL_at x
      set r := Real.sqrt (Ω₂ (f x) / (s * Ω₁ x))
      let Le := hL.toLinearEquiv
      let Aeq_lin : MinkowskiSpace ≃ₗ[ℝ] MinkowskiSpace :=
        { toLinearMap := (fderiv ℝ f x).toLinearMap
          invFun := fun v => r • Le.symm v
          left_inv := fun u => by
            change r • Le.symm (fderiv ℝ f x u) = u
            have h1 : Le u = r • (fderiv ℝ f x u) := rfl
            have h2 : Le.symm (fderiv ℝ f x u) = r⁻¹ • u := by
              apply Le.injective
              rw [Le.apply_symm_apply, map_smul, h1, smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul]
            rw [h2, smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
          right_inv := fun v => by
            change fderiv ℝ f x (r • Le.symm v) = v
            have h1 : Le (Le.symm v) = v := Le.apply_symm_apply v
            change r • (fderiv ℝ f x (Le.symm v)) = v at h1
            rw [map_smul]
            exact h1 }
      let Aeq : MinkowskiSpace ≃L[ℝ] MinkowskiSpace := Aeq_lin.toContinuousLinearEquiv
      have hfd : HasFDerivAt f (Aeq : MinkowskiSpace →L[ℝ] MinkowskiSpace) (hhomeo.symm y) :=
        (hf_smooth.differentiable (by simp) x).hasFDerivAt
      have hginv : HasFDerivAt hhomeo.symm (Aeq.symm : MinkowskiSpace →L[ℝ] MinkowskiSpace) y :=
        hfd.of_local_left_inverse hhomeo.symm.continuous.continuousAt
          (Eventually.of_forall hfsymm_eq)
      refine ⟨Aeq.symm, hginv, fun w hw0 hwq => ?_⟩
      have hLinv := isOrthochronousLorentz_inv_az hL
      have hwq_m : AlexandrovZeeman.minkowskiInner w w < 0 :=
        neg_of_mul_neg_right hwq (hΩ₂ y).le
      have hpos := isOrthochronousLorentz_time_pos_of_timelike hLinv hw0 hwq_m
      have hsymm_apply : (Aeq.symm : MinkowskiSpace →L[ℝ] MinkowskiSpace) w = r • Le.symm w := rfl
      rw [hsymm_apply]
      refine ⟨?_, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_pos hrpos hpos
      · rw [AlexandrovZeeman.minkowskiInner_smul_left, AlexandrovZeeman.minkowskiInner_smul_right]
        have hLinv_q : AlexandrovZeeman.minkowskiInner (Le.symm w) (Le.symm w) =
            AlexandrovZeeman.minkowskiInner w w := hLinv.1 w w
        rw [hLinv_q]
        exact mul_neg_of_pos_of_neg (hΩ₁ x)
          (mul_neg_of_pos_of_neg hrpos (mul_neg_of_pos_of_neg hrpos hwq_m))
    choose Ainv hAinv_fd hAinv_prop using hinv_fderiv
    refine ⟨fun t => hhomeo.symm (γ t), fun t => Ainv (γ t) (γ' t),
      by dsimp only; rw [hγ0], by dsimp only; rw [hγ1],
      hhomeo.symm.continuous.comp_continuousOn hcont, fun t ht => ?_⟩
    obtain ⟨hd, h0, hq⟩ := hstep t ht
    obtain ⟨h0', hq'⟩ := hAinv_prop (γ t) (γ' t) h0 hq
    exact ⟨(hAinv_fd (γ t)).comp_hasDerivWithinAt t hd, h0', hq'⟩
  intro x y
  constructor
  · intro h
    induction h with
    | single hseg => exact Relation.TransGen.single (hfwd_seg _ _ hseg)
    | tail _ hseg ih => exact ih.tail (hfwd_seg _ _ hseg)
  · intro h
    have hbwd : ∀ a b,
        AlexandrovZeeman.CurvedChronological
          (fun z u v => Ω₂ z * AlexandrovZeeman.minkowskiInner u v) a b →
        AlexandrovZeeman.CurvedChronological
          (fun z u v => Ω₁ z * AlexandrovZeeman.minkowskiInner u v)
          (hhomeo.symm a) (hhomeo.symm b) := by
      intro a b hab
      induction hab with
      | single hseg => exact Relation.TransGen.single (hbwd_seg _ _ hseg)
      | tail _ hseg ih => exact ih.tail (hbwd_seg _ _ hseg)
    have h' := hbwd (f x) (f y) h
    rwa [hsymm_eq x, hsymm_eq y] at h'

private theorem lorentzianVolume_homothety_scaling
    {Ω₁ Ω₂ : MinkowskiSpace → ℝ}
    (hΩ₁_cont : Continuous Ω₁) (hΩ₂_cont : Continuous Ω₂)
    (hΩ₁ : ∀ x, 0 < Ω₁ x)
    {f : MinkowskiSpace → MinkowskiSpace}
    (hb : Function.Bijective f) (hf_smooth : ContDiff ℝ ∞ f)
    {s : ℝ} (hs : 0 < s)
    (hconf : ∀ x u v,
      Ω₂ (f x) * AlexandrovZeeman.minkowskiInner (fderiv ℝ f x u) (fderiv ℝ f x v) =
        s * (Ω₁ x * AlexandrovZeeman.minkowskiInner u v)) :
    ∀ S : Set MinkowskiSpace, MeasurableSet S →
      CurvedVolumeMetricRecovery.lorentzianVolume
        (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) (f '' S) =
      ENNReal.ofReal (s ^ 2) *
        CurvedVolumeMetricRecovery.lorentzianVolume
          (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) S := by
  let g₁ : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ :=
    fun x => (s * Ω₁ x) • CurvedNullToTensor.minkowskiMat
  let g₂ : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ :=
    fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat
  have hden : ∀ x ∈ (Set.univ : Set MinkowskiSpace),
      |LinearMap.det (fderiv ℝ f x).toLinearMap| * CurvedVolumeMetricRecovery.volDensity g₂ (f x) =
        CurvedVolumeMetricRecovery.volDensity g₁ x := by
    intro x _
    have hmat : CurvedVolumeMetricRecovery.pullbackMatrix (fderiv ℝ f x).toLinearMap (g₂ (f x)) =
        g₁ x := by
      ext i j
      have hij := hconf x (Pi.single i 1) (Pi.single j 1)
      have hsm : ∀ (c : ℝ) (a b : Fin 4 → ℝ),
          a ⬝ᵥ ((c • CurvedNullToTensor.minkowskiMat) *ᵥ b) =
            c * AlexandrovZeeman.minkowskiInner a b := fun c a b => by
        rw [CurvedVolumeMetricRecovery.minkowskiInner_eq_matrixBilin,
          CurvedNullToTensor.matrixBilin_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hpb := CurvedVolumeMetricRecovery.pullbackMatrix_apply
        (fderiv ℝ f x).toLinearMap (g₂ (f x)) (Pi.single i 1) (Pi.single j 1)
      dsimp only [g₂] at hpb
      simp only [ContinuousLinearMap.coe_coe] at hpb
      rw [hsm (Ω₂ (f x)), hij] at hpb
      dsimp only [g₁]
      rw [← mul_assoc, ← hsm (s * Ω₁ x)] at hpb
      simpa only [CurvedNullToTensor.single_dot_mulVec_single] using hpb
    unfold CurvedVolumeMetricRecovery.volDensity
    rw [← CurvedVolumeMetricRecovery.sqrt_abs_pullbackMatrix_det, hmat]
  have hg₁_cont : ContinuousOn g₁ Set.univ :=
    ((continuous_const.mul hΩ₁_cont).smul continuous_const).continuousOn
  have hg₂_cont : ContinuousOn g₂ Set.univ :=
    (hΩ₂_cont.smul continuous_const).continuousOn
  have hiff := CurvedVolumeMetricRecovery.lorentzianVolume_preserved_iff_volDensity
    isOpen_univ (mapsTo_univ f Set.univ) hb.1.injOn
    ((hf_smooth.of_le (by simp)).contDiffOn) hg₁_cont hg₂_cont
  have hvol_eq := hiff.2 hden
  intro S hSm
  rw [hvol_eq S (subset_univ S) hSm]
  unfold CurvedVolumeMetricRecovery.lorentzianVolume
  have hmul : ∀ x : MinkowskiSpace,
      ENNReal.ofReal (CurvedVolumeMetricRecovery.volDensity g₁ x) =
        ENNReal.ofReal (s ^ 2) *
          ENNReal.ofReal
            (CurvedVolumeMetricRecovery.volDensity
              (fun z => Ω₁ z • CurvedNullToTensor.minkowskiMat) x) := by
    intro x
    have h1 := volDensity_conformal4 (Ω := fun z => s * Ω₁ z) (x := x) (mul_pos hs (hΩ₁ x))
    have h2 := volDensity_conformal4 (Ω := Ω₁) (x := x) (hΩ₁ x)
    dsimp only [g₁]
    rw [h1, h2, mul_pow, ENNReal.ofReal_mul (sq_nonneg s)]
  simp_rw [hmul]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private theorem gaussian_conformal4_finite_volume :
    let Ω₁ : MinkowskiSpace → ℝ := fun x => Real.exp (-(∑ i : Fin 4, (x i) ^ 2))
    CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤ := by
  intro Ω₁
  unfold CurvedVolumeMetricRecovery.lorentzianVolume
  rw [Measure.restrict_univ]
  have heq : ∀ x : MinkowskiSpace,
      ENNReal.ofReal
        (CurvedVolumeMetricRecovery.volDensity
          (fun z => Ω₁ z • CurvedNullToTensor.minkowskiMat) x) =
      ENNReal.ofReal (∏ i : Fin 4, Real.exp (-2 * (x i) ^ 2)) := by
    intro x
    rw [volDensity_conformal4 (Real.exp_pos _)]
    congr 1
    dsimp only [Ω₁]
    rw [← Real.exp_natCast_mul, ← Real.exp_sum]
    congr 1
    simp only [Nat.cast_ofNat, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [heq]
  have hint : Integrable
      (fun x : MinkowskiSpace => ∏ i : Fin 4, Real.exp (-2 * (x i) ^ 2)) volume :=
    Integrable.fin_nat_prod (n := 4) (μ := fun _ => (volume : Measure ℝ))
      (f := fun _ t => Real.exp (-2 * t ^ 2)) fun _ =>
        integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
  have hfin := hint.hasFiniteIntegral
  unfold HasFiniteIntegral at hfin
  refine lt_of_le_of_lt ?_ hfin
  refine lintegral_mono fun x => ?_
  have hnn : 0 ≤ ∏ i : Fin 4, Real.exp (-2 * (x i) ^ 2) :=
    Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  rw [Real.eNorm_eq_ofReal hnn]

end ConformallyFlatHelpers

section ConformallyFlatRecovery

theorem conformallyFlat_orderTableLaw_eq_iff_homothety
    {Ω₁ Ω₂ : MinkowskiSpace → ℝ}
    (hΩ₁_cont : Continuous Ω₁) (hΩ₂_cont : Continuous Ω₂)
    (hΩ₁ : ∀ x, 0 < Ω₁ x) (hΩ₂ : ∀ y, 0 < Ω₂ y)
    (hfin₁ : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤)
    (hfin₂ : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤) :
    (∀ k : ℕ, conformallyFlatOrderTableLaw Ω₁ k = conformallyFlatOrderTableLaw Ω₂ k) ↔
      ∃ f : MinkowskiSpace → MinkowskiSpace,
        Function.Bijective f ∧ ContDiff ℝ ∞ f ∧ IsHomeomorph f ∧
        (∀ x, 0 < fderiv ℝ f x (Pi.single 0 1) 0) ∧
        ∃ s : ℝ, 0 < s ∧ ∀ x u v,
          Ω₂ (f x) * AlexandrovZeeman.minkowskiInner (fderiv ℝ f x u) (fderiv ℝ f x v) =
            s * (Ω₁ x * AlexandrovZeeman.minkowskiInner u v) := by
  let V₁ := CurvedVolumeMetricRecovery.lorentzianVolume
    (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ
  let V₂ := CurvedVolumeMetricRecovery.lorentzianVolume
    (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) Set.univ
  have hV₁_pos : 0 < V₁ := lorentzianVolume_univ_pos hΩ₁_cont hΩ₁
  have hV₂_pos : 0 < V₂ := lorentzianVolume_univ_pos hΩ₂_cont hΩ₂
  have : IsProbabilityMeasure (normalizedLorentzianMeasure Ω₁) :=
    normalizedLorentzianMeasure_isProbability hΩ₁_cont hΩ₁ hfin₁
  have : IsProbabilityMeasure (normalizedLorentzianMeasure Ω₂) :=
    normalizedLorentzianMeasure_isProbability hΩ₂_cont hΩ₂ hfin₂
  have : Measure.IsOpenPosMeasure (normalizedLorentzianMeasure Ω₁) :=
    normalizedLorentzianMeasure_isOpenPos hΩ₁_cont hΩ₁ hfin₁
  have : Measure.IsOpenPosMeasure (normalizedLorentzianMeasure Ω₂) :=
    normalizedLorentzianMeasure_isOpenPos hΩ₂_cont hΩ₂ hfin₂
  constructor
  · intro hlaw
    have hcausal : ∀ k : ℕ,
        causalOrderTableLaw (normalizedLorentzianMeasure Ω₁) k =
          causalOrderTableLaw (normalizedLorentzianMeasure Ω₂) k := by
      intro k
      rw [causalOrderTableLaw_eq_map_closeDiag hΩ₁_cont hΩ₁ hfin₁ k,
        causalOrderTableLaw_eq_map_closeDiag hΩ₂_cont hΩ₂ hfin₂ k, hlaw k]
    obtain ⟨c, hc, L, hL, a, hmap⟩ := lorentz_dilation_of_causalOrderTableLaw_eq hcausal
    let F := lorentzDilationHomeomorph hc hL a
    let f : MinkowskiSpace → MinkowskiSpace := F
    have hF_iso : LCQFT.IsCausalIso F.toEquiv := lorentzDilationHomeomorph_isCausalIso hc hL a
    have hratio_pos : 0 < (V₂ / V₁).toReal :=
      ENNReal.toReal_pos (ENNReal.div_pos hV₂_pos.ne' hfin₁.ne).ne'
        (ENNReal.div_ne_top hfin₂.ne hV₁_pos.ne')
    set s : ℝ := Real.sqrt (V₂ / V₁).toReal with hs_def
    have hs_pos : 0 < s := Real.sqrt_pos.2 hratio_pos
    have hs_sq : ENNReal.ofReal (s ^ 2) = V₂ / V₁ := by
      rw [hs_def, Real.sq_sqrt hratio_pos.le,
        ENNReal.ofReal_toReal (ENNReal.div_ne_top hfin₂.ne hV₁_pos.ne')]
    let Ω₁' : MinkowskiSpace → ℝ := fun x => s * Ω₁ x
    have hΩ₁'_cont : Continuous Ω₁' := continuous_const.mul hΩ₁_cont
    have hΩ₁'_pos : ∀ x, 0 < Ω₁' x := fun x => mul_pos hs_pos (hΩ₁ x)
    have hchr : ∀ x y,
        AlexandrovZeeman.CurvedChronological
          (fun z u v => Ω₁' z * AlexandrovZeeman.minkowskiInner u v) x y ↔
        AlexandrovZeeman.CurvedChronological
          (fun z u v => Ω₂ z * AlexandrovZeeman.minkowskiInner u v) (f x) (f y) := by
      intro x y
      rw [AlexandrovZeeman.curvedChronological_conformallyFlat_iff hΩ₁'_pos,
        AlexandrovZeeman.curvedChronological_conformallyFlat_iff hΩ₂]
      have hmink : ∀ u v : MinkowskiSpace,
          AlexandrovZeeman.Chronological u v ↔ LCQFT.MinkowskiChronological u v := fun u v => by
        unfold AlexandrovZeeman.Chronological AlexandrovZeeman.minkowskiQuad
          LCQFT.MinkowskiChronological
        rw [lorentzInner_eq_minkowskiInner]
      rw [hmink, hmink]
      exact (hF_iso.chronological_iff).symm
    have hvol : ∀ S : Set MinkowskiSpace, MeasurableSet S →
        CurvedVolumeMetricRecovery.lorentzianVolume
          (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) (f '' S) =
        CurvedVolumeMetricRecovery.lorentzianVolume
          (fun x => Ω₁' x • CurvedNullToTensor.minkowskiMat) S := by
      intro S hSm
      have hmeas_im : MeasurableSet (f '' S) :=
        F.measurableEmbedding.measurableSet_image.2 hSm
      have h1 := congrArg (fun m : Measure MinkowskiSpace => m (f '' S)) hmap
      change (normalizedLorentzianMeasure Ω₂) (f '' S) =
        ((normalizedLorentzianMeasure Ω₁).map F) (f '' S) at h1
      rw [Measure.map_apply F.continuous.measurable hmeas_im,
        Set.preimage_image_eq S F.injective] at h1
      dsimp only [normalizedLorentzianMeasure] at h1
      rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        lorentzianVolumeMeasure_apply hmeas_im, lorentzianVolumeMeasure_apply hSm] at h1
      have h2 : CurvedVolumeMetricRecovery.lorentzianVolume
            (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) (f '' S) =
          (V₂ / V₁) * CurvedVolumeMetricRecovery.lorentzianVolume
            (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) S := by
        have hmul := congrArg (fun r => V₂ * r) h1
        change V₂ * (V₂⁻¹ * CurvedVolumeMetricRecovery.lorentzianVolume
            (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) (f '' S)) =
          V₂ * (V₁⁻¹ * CurvedVolumeMetricRecovery.lorentzianVolume
            (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) S) at hmul
        rw [← mul_assoc, ENNReal.mul_inv_cancel hV₂_pos.ne' hfin₂.ne, one_mul,
          ← mul_assoc, mul_comm V₂ V₁⁻¹, ← ENNReal.div_eq_inv_mul] at hmul
        exact hmul
      rw [h2, ← hs_sq]
      unfold CurvedVolumeMetricRecovery.lorentzianVolume
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun hSm fun x _ => ?_
      rw [volDensity_conformal4 (hΩ₁'_pos x), volDensity_conformal4 (hΩ₁ x),
        mul_pow, ENNReal.ofReal_mul (sq_nonneg s)]
    obtain ⟨hsmooth, hhomeo, hfut, hiso, -⟩ :=
      CurvedVolumeMetricRecovery.conformally_flat_order_and_volume_isometry_no_smoothness
        (d := 4) (by omega) hΩ₁'_cont hΩ₂_cont hΩ₁'_pos hΩ₂ F.bijective hchr hvol
    refine ⟨f, F.bijective, hsmooth, hhomeo, hfut, s, hs_pos, fun x u v => ?_⟩
    have h := hiso x u v
    dsimp only [Ω₁'] at h
    rw [h, mul_assoc]
  · rintro ⟨f, hb, hsmooth, hhomeo, hfut, s, hs, hconf⟩ k
    have hchr := curvedChronological_preserved_of_homothety hΩ₁ hΩ₂ hsmooth hhomeo hfut hs hconf
    have hvol := lorentzianVolume_homothety_scaling hΩ₁_cont hΩ₂_cont hΩ₁ hb hsmooth hs hconf
    have hV2 : V₂ = ENNReal.ofReal (s ^ 2) * V₁ := by
      have h := hvol Set.univ MeasurableSet.univ
      rwa [Set.image_univ, hb.2.range_eq] at h
    have hmap : normalizedLorentzianMeasure Ω₂ = (normalizedLorentzianMeasure Ω₁).map f := by
      ext T hTm
      rw [Measure.map_apply hsmooth.continuous.measurable hTm]
      have hpre_m : MeasurableSet (f ⁻¹' T) := hsmooth.continuous.measurable hTm
      have him_pre : f '' (f ⁻¹' T) = T := Set.image_preimage_eq T hb.2
      have hTvol := hvol (f ⁻¹' T) hpre_m
      rw [him_pre] at hTvol
      dsimp only [normalizedLorentzianMeasure]
      rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        lorentzianVolumeMeasure_apply hTm, lorentzianVolumeMeasure_apply hpre_m]
      change V₂⁻¹ * CurvedVolumeMetricRecovery.lorentzianVolume
          (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) T =
        V₁⁻¹ * CurvedVolumeMetricRecovery.lorentzianVolume
          (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) (f ⁻¹' T)
      rw [hV2, hTvol, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 (sq_pos_of_pos hs)).ne')
        (Or.inl ENNReal.ofReal_ne_top)]
      rw [mul_comm (ENNReal.ofReal (s ^ 2))⁻¹ V₁⁻¹, mul_assoc V₁⁻¹,
        ← mul_assoc (ENNReal.ofReal (s ^ 2))⁻¹,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (sq_pos_of_pos hs)).ne' ENNReal.ofReal_ne_top,
        one_mul]
    unfold conformallyFlatOrderTableLaw
    rw [hmap, ← Measure.pi_map_pi (fun _ : Fin k => hsmooth.continuous.measurable.aemeasurable),
      Measure.map_map (measurable_curvedChronologicalOrderTable hΩ₂)
        (measurable_pi_map_const hsmooth.continuous.measurable)]
    congr 1
    funext x i j
    classical
    simp [curvedChronologicalOrderTable, hchr (x i) (x j)]

theorem conformallyFlat_volume_orderTableLaw_eq_iff_isometry
    {Ω₁ Ω₂ : MinkowskiSpace → ℝ}
    (hΩ₁_cont : Continuous Ω₁) (hΩ₂_cont : Continuous Ω₂)
    (hΩ₁ : ∀ x, 0 < Ω₁ x) (hΩ₂ : ∀ y, 0 < Ω₂ y)
    (hfin₁ : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤) :
    (CurvedVolumeMetricRecovery.lorentzianVolume
        (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ =
      CurvedVolumeMetricRecovery.lorentzianVolume
        (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) Set.univ ∧
      ∀ k : ℕ, conformallyFlatOrderTableLaw Ω₁ k = conformallyFlatOrderTableLaw Ω₂ k) ↔
      ∃ f : MinkowskiSpace → MinkowskiSpace,
        Function.Bijective f ∧ ContDiff ℝ ∞ f ∧ IsHomeomorph f ∧
        (∀ x, 0 < fderiv ℝ f x (Pi.single 0 1) 0) ∧
        ∀ x u v,
          Ω₂ (f x) * AlexandrovZeeman.minkowskiInner (fderiv ℝ f x u) (fderiv ℝ f x v) =
            Ω₁ x * AlexandrovZeeman.minkowskiInner u v := by
  let V₁ := CurvedVolumeMetricRecovery.lorentzianVolume
    (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ
  let V₂ := CurvedVolumeMetricRecovery.lorentzianVolume
    (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) Set.univ
  have hV₁_pos : 0 < V₁ := lorentzianVolume_univ_pos hΩ₁_cont hΩ₁
  constructor
  · rintro ⟨hveq, hlaw⟩
    have hfin₂ : V₂ < ⊤ := by dsimp only [V₂]; rw [← hveq]; exact hfin₁
    obtain ⟨f, hb, hsmooth, hhomeo, hfut, s, hs, hconf⟩ :=
      (conformallyFlat_orderTableLaw_eq_iff_homothety hΩ₁_cont hΩ₂_cont hΩ₁ hΩ₂ hfin₁ hfin₂).1 hlaw
    have hvol := lorentzianVolume_homothety_scaling hΩ₁_cont hΩ₂_cont hΩ₁ hb hsmooth hs hconf
      Set.univ MeasurableSet.univ
    rw [Set.image_univ, hb.2.range_eq] at hvol
    have hs2_eq : ENNReal.ofReal (s ^ 2) * V₁ = 1 * V₁ := by
      rw [one_mul, ← hvol]
      exact hveq.symm
    have hof1 : ENNReal.ofReal (s ^ 2) = ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_one]
      exact (ENNReal.mul_left_inj hV₁_pos.ne' hfin₁.ne).1 hs2_eq
    have hs2 : s ^ 2 = 1 :=
      (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg s) zero_le_one).1 hof1
    have hs1 : s = 1 := (pow_eq_one_iff_of_nonneg hs.le two_ne_zero).1 hs2
    refine ⟨f, hb, hsmooth, hhomeo, hfut, fun x u v => ?_⟩
    rw [hconf x u v, hs1, one_mul]
  · rintro ⟨f, hb, hsmooth, hhomeo, hfut, hiso⟩
    have hconf1 : ∀ x u v,
        Ω₂ (f x) * AlexandrovZeeman.minkowskiInner (fderiv ℝ f x u) (fderiv ℝ f x v) =
          1 * (Ω₁ x * AlexandrovZeeman.minkowskiInner u v) := fun x u v => by
      rw [one_mul]
      exact hiso x u v
    have hvol := lorentzianVolume_homothety_scaling hΩ₁_cont hΩ₂_cont hΩ₁ hb hsmooth one_pos
      hconf1 Set.univ MeasurableSet.univ
    rw [Set.image_univ, hb.2.range_eq, one_pow, ENNReal.ofReal_one, one_mul] at hvol
    have hveq : V₁ = V₂ := hvol.symm
    have hfin₂ : V₂ < ⊤ := hveq ▸ hfin₁
    refine ⟨hveq, (conformallyFlat_orderTableLaw_eq_iff_homothety hΩ₁_cont hΩ₂_cont hΩ₁ hΩ₂ hfin₁
      hfin₂).2 ⟨f, hb, hsmooth, hhomeo, hfut, 1, one_pos, hconf1⟩⟩

theorem conformallyFlat_4d_random_order_isometry_witness :
    let Ω₁ : MinkowskiSpace → ℝ := fun x => Real.exp (-(∑ i : Fin 4, (x i) ^ 2))
    let Λ := (AlexandrovZeeman.boost01_isOrthochronousLorentz 1).toLinearEquiv
    let f : MinkowskiSpace → MinkowskiSpace := fun x => (2 : ℝ) • Λ x + ![1, 2, 3, 4]
    let fInv : MinkowskiSpace → MinkowskiSpace := fun y => Λ.symm ((2 : ℝ)⁻¹ • (y - ![1, 2, 3, 4]))
    let Ω₂ : MinkowskiSpace → ℝ := fun y => (1 / 4 : ℝ) * Ω₁ (fInv y)
    (∀ x, 0 < Ω₁ x) ∧ (∀ y, 0 < Ω₂ y) ∧
    Continuous Ω₁ ∧ Continuous Ω₂ ∧
    Ω₁ 0 ≠ Ω₁ (Pi.single 0 1) ∧ Ω₁ ≠ Ω₂ ∧
    CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤ ∧
    CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ =
      CurvedVolumeMetricRecovery.lorentzianVolume
        (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) Set.univ ∧
    (∀ k : ℕ, conformallyFlatOrderTableLaw Ω₁ k = conformallyFlatOrderTableLaw Ω₂ k) ∧
    Function.Bijective f ∧ ContDiff ℝ ∞ f ∧ IsHomeomorph f ∧
    (∀ x, 0 < fderiv ℝ f x (Pi.single 0 1) 0) ∧
    (∀ x u v,
      Ω₂ (f x) * AlexandrovZeeman.minkowskiInner (fderiv ℝ f x u) (fderiv ℝ f x v) =
        Ω₁ x * AlexandrovZeeman.minkowskiInner u v) := by
  intro Ω₁ Λ f fInv Ω₂
  have hL := AlexandrovZeeman.boost01_isOrthochronousLorentz 1
  have hL_lcqft := boost01_lcqft_isOrthochronousLorentz 1
  have hΩ₁ : ∀ x, 0 < Ω₁ x := fun x => Real.exp_pos _
  have hΩ₂ : ∀ y, 0 < Ω₂ y := fun y => mul_pos (by norm_num) (Real.exp_pos _)
  have hleft : ∀ x, fInv (f x) = x := fun x => by
    simp only [fInv, f, add_sub_cancel_right, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0),
      LinearEquiv.symm_apply_apply]
  have hright : ∀ y, f (fInv y) = y := fun y => by
    simp only [fInv, f, LinearEquiv.apply_symm_apply, smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0),
      sub_add_cancel]
  have hbij : Function.Bijective f :=
    Function.bijective_iff_has_inverse.2 ⟨fInv, hleft, hright⟩
  have hΩ₁_cont : Continuous Ω₁ := by
    unfold Ω₁
    fun_prop
  have hfInv_cont : Continuous fInv :=
    (LinearMap.continuous_of_finiteDimensional Λ.symm.toLinearMap).comp (by fun_prop)
  have hΩ₂_cont : Continuous Ω₂ := continuous_const.mul (hΩ₁_cont.comp hfInv_cont)
  have hΩ₁_nc : Ω₁ 0 ≠ Ω₁ (Pi.single 0 1) := by
    intro h
    have heq := Real.exp_injective h
    simp [Fin.sum_univ_four] at heq
  have hΩ_ne : Ω₁ ≠ Ω₂ := by
    intro heq
    have h0 := congrFun heq 0
    have hle : Ω₁ (fInv 0) ≤ 1 := by
      dsimp only [Ω₁]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have h1 : Ω₁ 0 = 1 := by simp [Ω₁]
    dsimp only [Ω₂] at h0
    linarith
  have hfin₁ : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤ :=
    gaussian_conformal4_finite_volume
  let A : MinkowskiSpace →L[ℝ] MinkowskiSpace := ((2 : ℝ) • Λ.toLinearMap).toContinuousLinearMap
  have hf_eq : f = fun x => A x + ![1, 2, 3, 4] := rfl
  have hfderiv : ∀ x, fderiv ℝ f x = A := fun x => by
    rw [hf_eq]
    exact (A.hasFDerivAt.add_const _).fderiv
  have hsmooth : ContDiff ℝ ∞ f := by
    rw [hf_eq]
    exact A.contDiff.add contDiff_const
  have hhomeo : IsHomeomorph f :=
    (lorentzDilationHomeomorph (by norm_num : (0 : ℝ) < 2) hL_lcqft ![1, 2, 3, 4]).isHomeomorph
  have hfut : ∀ x, 0 < fderiv ℝ f x (Pi.single 0 1) 0 := fun x => by
    rw [hfderiv x]
    change 0 < (2 : ℝ) * (AlexandrovZeeman.boost01 1 (Pi.single 0 1) 0)
    exact mul_pos (by norm_num) hL.2
  have hiso : ∀ x u v,
      Ω₂ (f x) * AlexandrovZeeman.minkowskiInner (fderiv ℝ f x u) (fderiv ℝ f x v) =
        Ω₁ x * AlexandrovZeeman.minkowskiInner u v := by
    intro x u v
    rw [hfderiv x]
    change (1 / 4 : ℝ) * Ω₁ (fInv (f x)) *
      AlexandrovZeeman.minkowskiInner
        ((2 : ℝ) • AlexandrovZeeman.boost01 1 u)
        ((2 : ℝ) • AlexandrovZeeman.boost01 1 v) =
      Ω₁ x * AlexandrovZeeman.minkowskiInner u v
    rw [hleft x, AlexandrovZeeman.minkowskiInner_smul_left,
      AlexandrovZeeman.minkowskiInner_smul_right, hL.1 u v]
    ring
  obtain ⟨hveq, hlaw⟩ :=
    (conformallyFlat_volume_orderTableLaw_eq_iff_isometry hΩ₁_cont hΩ₂_cont hΩ₁ hΩ₂ hfin₁).2
      ⟨f, hbij, hsmooth, hhomeo, hfut, hiso⟩
  exact ⟨hΩ₁, hΩ₂, hΩ₁_cont, hΩ₂_cont, hΩ₁_nc, hΩ_ne, hfin₁, hveq, hlaw, hbij, hsmooth, hhomeo,
    hfut, hiso⟩

theorem conformallyFlat_4d_homothety_not_isometry_control :
    let Ω₁ : MinkowskiSpace → ℝ := fun x => Real.exp (-(∑ i : Fin 4, (x i) ^ 2))
    let Ω₂ : MinkowskiSpace → ℝ := fun x => 2 * Ω₁ x
    (∀ x, 0 < Ω₁ x) ∧ (∀ y, 0 < Ω₂ y) ∧
    Continuous Ω₁ ∧ Continuous Ω₂ ∧
    CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤ ∧
    CurvedVolumeMetricRecovery.lorentzianVolume
      (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤ ∧
    (∀ k : ℕ, conformallyFlatOrderTableLaw Ω₁ k = conformallyFlatOrderTableLaw Ω₂ k) ∧
    CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ ≠
      CurvedVolumeMetricRecovery.lorentzianVolume
        (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) Set.univ ∧
    ¬ ∃ f : MinkowskiSpace → MinkowskiSpace,
        Function.Bijective f ∧ ContDiff ℝ ∞ f ∧ IsHomeomorph f ∧
        (∀ x, 0 < fderiv ℝ f x (Pi.single 0 1) 0) ∧
        ∀ x u v,
          Ω₂ (f x) * AlexandrovZeeman.minkowskiInner (fderiv ℝ f x u) (fderiv ℝ f x v) =
            Ω₁ x * AlexandrovZeeman.minkowskiInner u v := by
  intro Ω₁ Ω₂
  have hΩ₁ : ∀ x, 0 < Ω₁ x := fun x => Real.exp_pos _
  have hΩ₂ : ∀ y, 0 < Ω₂ y := fun y => mul_pos (by norm_num) (Real.exp_pos _)
  have hΩ₁_cont : Continuous Ω₁ := by unfold Ω₁; fun_prop
  have hΩ₂_cont : Continuous Ω₂ := continuous_const.mul hΩ₁_cont
  have hfin₁ : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤ :=
    gaussian_conformal4_finite_volume
  have hV₂_eq : CurvedVolumeMetricRecovery.lorentzianVolume
        (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) Set.univ =
      ENNReal.ofReal 4 * CurvedVolumeMetricRecovery.lorentzianVolume
        (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ := by
    unfold CurvedVolumeMetricRecovery.lorentzianVolume
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun MeasurableSet.univ fun x _ => ?_
    rw [volDensity_conformal4 (hΩ₂ x), volDensity_conformal4 (hΩ₁ x)]
    dsimp only [Ω₂]
    rw [mul_pow, ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hfin₂ : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤ := by
    rw [hV₂_eq]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin₁
  have hV₁_pos : 0 < CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ :=
    lorentzianVolume_univ_pos hΩ₁_cont hΩ₁
  have hV_ne : CurvedVolumeMetricRecovery.lorentzianVolume
        (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ ≠
      CurvedVolumeMetricRecovery.lorentzianVolume
        (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) Set.univ := by
    intro heq
    rw [hV₂_eq] at heq
    have h1 : ENNReal.ofReal 1 = ENNReal.ofReal 4 := by
      rw [ENNReal.ofReal_one]
      exact (ENNReal.mul_left_inj hV₁_pos.ne' hfin₁.ne).1 (by simpa using heq)
    have h2 : (1 : ℝ) = 4 := (ENNReal.ofReal_eq_ofReal_iff zero_le_one (by norm_num)).1 h1
    norm_num at h2
  have hlaw : ∀ k : ℕ, conformallyFlatOrderTableLaw Ω₁ k = conformallyFlatOrderTableLaw Ω₂ k := by
    refine (conformallyFlat_orderTableLaw_eq_iff_homothety hΩ₁_cont hΩ₂_cont hΩ₁ hΩ₂ hfin₁ hfin₂).2
      ⟨id, Function.bijective_id, contDiff_id, IsHomeomorph.id, fun x => ?_, 2, by norm_num,
        fun x u v => ?_⟩
    · simp [fderiv_id]
    · simp [fderiv_id, Ω₂, mul_assoc]
  have hno_iso : ¬ ∃ f : MinkowskiSpace → MinkowskiSpace,
      Function.Bijective f ∧ ContDiff ℝ ∞ f ∧ IsHomeomorph f ∧
      (∀ x, 0 < fderiv ℝ f x (Pi.single 0 1) 0) ∧
      ∀ x u v,
        Ω₂ (f x) * AlexandrovZeeman.minkowskiInner (fderiv ℝ f x u) (fderiv ℝ f x v) =
          Ω₁ x * AlexandrovZeeman.minkowskiInner u v := by
    intro hiso
    have hveq := ((conformallyFlat_volume_orderTableLaw_eq_iff_isometry
      hΩ₁_cont hΩ₂_cont hΩ₁ hΩ₂ hfin₁).2 hiso).1
    exact hV_ne hveq
  exact ⟨hΩ₁, hΩ₂, hΩ₁_cont, hΩ₂_cont, hfin₁, hfin₂, hlaw, hV_ne, hno_iso⟩

end ConformallyFlatRecovery

section ControlsHelpers

private theorem planePrecedes_antisymm {a b : ℝ × ℝ}
    (hab : LCQFT.PlanePrecedes a b) (hba : LCQFT.PlanePrecedes b a) : a = b := by
  rw [LCQFT.planePrecedes_iff] at hab hba
  ext <;> linarith

private theorem tsum_two_thirds_pow_third :
    ∑' n : ℕ, ENNReal.ofReal ((2 / 3 : ℝ) * (1 / 3 : ℝ) ^ n) = 1 := by
  have hsum : HasSum (fun n : ℕ => (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ n) 1 := by
    have hgeom := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by norm_num : (1 / 3 : ℝ) < 1)
    have hmul := hgeom.mul_left (2 / 3 : ℝ)
    convert hmul using 1
    norm_num
  have hnn : ∀ n : ℕ, 0 ≤ (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ n := fun n => by positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one]

private theorem gaussian_exp_linear_lintegral_lt_top (C : ℝ) :
    ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (C * |u|)) ∂(ProbabilityTheory.gaussianReal 0 1) < ⊤ := by
  have hmpdf : Measurable (ProbabilityTheory.gaussianPDF 0 1) :=
    ProbabilityTheory.measurable_gaussianPDF 0 1
  have hmg : Measurable (fun u : ℝ => ENNReal.ofReal (Real.exp (C * |u|))) :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_const.mul continuous_abs.measurable))
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 (one_ne_zero : (1 : NNReal) ≠ 0),
    lintegral_withDensity_eq_lintegral_mul volume hmpdf hmg]
  simp only [Pi.mul_apply]
  have hint : Integrable (fun u : ℝ => Real.exp (C ^ 2) * Real.exp (-(1 / 4 : ℝ) * u ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  have hfin : ∫⁻ u : ℝ,
      ENNReal.ofReal (Real.exp (C ^ 2) * Real.exp (-(1 / 4 : ℝ) * u ^ 2)) < ⊤ := by
    have h := hint.hasFiniteIntegral
    unfold HasFiniteIntegral at h
    refine lt_of_le_of_lt ?_ h
    refine lintegral_mono fun u => ?_
    rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
  have hbound : ∀ u : ℝ,
      ProbabilityTheory.gaussianPDF 0 1 u * ENNReal.ofReal (Real.exp (C * |u|)) ≤
        ENNReal.ofReal (Real.exp (C ^ 2) * Real.exp (-(1 / 4 : ℝ) * u ^ 2)) := by
    intro u
    rw [ProbabilityTheory.gaussianPDF_def,
      ← ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 u)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [ProbabilityTheory.gaussianPDFReal_def]
    dsimp only
    have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (1 : NNReal)) := by
      have hpi : (1 : ℝ) ≤ 2 * Real.pi * (1 : NNReal) := by
        have := Real.two_le_pi
        simp only [NNReal.coe_one, mul_one]
        linarith
      exact Real.one_le_sqrt.2 hpi
    have hcoeff : (Real.sqrt (2 * Real.pi * (1 : NNReal)))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ hsqrt
    have hquad : -(u - 0) ^ 2 / (2 * (1 : NNReal)) + C * |u| ≤ C ^ 2 + -(1 / 4 : ℝ) * u ^ 2 := by
      have habs : |u| ^ 2 = u ^ 2 := sq_abs u
      have hsq : 0 ≤ (|u| / 2 - C) ^ 2 := sq_nonneg _
      have hexp : (|u| / 2 - C) ^ 2 = |u| ^ 2 / 4 - C * |u| + C ^ 2 := by ring
      simp only [sub_zero, NNReal.coe_one, mul_one]
      linarith
    calc
      (Real.sqrt (2 * Real.pi * (1 : NNReal)))⁻¹ * Real.exp (-(u - 0) ^ 2 / (2 * (1 : NNReal))) *
          Real.exp (C * |u|)
          ≤ 1 * (Real.exp (-(u - 0) ^ 2 / (2 * (1 : NNReal))) * Real.exp (C * |u|)) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right hcoeff
              (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = Real.exp (-(u - 0) ^ 2 / (2 * (1 : NNReal)) + C * |u|) := by
            rw [one_mul, ← Real.exp_add]
      _ ≤ Real.exp (C ^ 2 + -(1 / 4 : ℝ) * u ^ 2) := Real.exp_le_exp.2 hquad
      _ = Real.exp (C ^ 2) * Real.exp (-(1 / 4 : ℝ) * u ^ 2) := Real.exp_add _ _
  exact lt_of_le_of_lt (lintegral_mono hbound) hfin

private theorem gaussian_exp_abs_sinh_lintegral_eq_top :
    ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp |Real.sinh u|)
      ∂(ProbabilityTheory.gaussianReal 0 1) = ⊤ := by
  have hmpdf : Measurable (ProbabilityTheory.gaussianPDF 0 1) :=
    ProbabilityTheory.measurable_gaussianPDF 0 1
  have hmg : Measurable (fun u : ℝ => ENNReal.ofReal (Real.exp |Real.sinh u|)) :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (continuous_abs.measurable.comp Real.continuous_sinh.measurable))
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 (one_ne_zero : (1 : NNReal) ≠ 0),
    lintegral_withDensity_eq_lintegral_mul volume hmpdf hmg]
  simp only [Pi.mul_apply]
  let c : ℝ := (Real.sqrt (2 * Real.pi * (1 : NNReal)))⁻¹
  have hc_pos : 0 < c := by
    dsimp only [c]
    exact inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hge : ENNReal.ofReal c * volume (Set.Ioi (24 : ℝ)) ≤
      ∫⁻ u : ℝ, ProbabilityTheory.gaussianPDF 0 1 u * ENNReal.ofReal (Real.exp |Real.sinh u|) := by
    calc
      ENNReal.ofReal c * volume (Set.Ioi (24 : ℝ))
          = ∫⁻ _ in Set.Ioi (24 : ℝ), ENNReal.ofReal c := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ u in Set.Ioi (24 : ℝ),
            ProbabilityTheory.gaussianPDF 0 1 u * ENNReal.ofReal (Real.exp |Real.sinh u|) := by
            refine setLIntegral_mono' measurableSet_Ioi fun u hu => ?_
            have hu24 : 24 < u := hu
            unfold ProbabilityTheory.gaussianPDF ProbabilityTheory.gaussianPDFReal
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hexp_ge : u ^ 3 / 6 ≤ Real.exp u := by
              have hsum := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ u) 4
              simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
              norm_num at hsum
              have h1 : 0 ≤ 1 + u + u ^ 2 / 2 := by positivity
              linarith
            have hneg_le : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
            have hsinh_ge : u ^ 2 ≤ Real.sinh u := by
              rw [Real.sinh_eq]
              have hcubic : 4 * u ^ 2 ≤ u ^ 3 / 6 := by nlinarith
              nlinarith
            have hsinh_pos : 0 ≤ Real.sinh u := by nlinarith
            have harg : 0 ≤ -(u - 0) ^ 2 / (2 * (1 : NNReal)) + |Real.sinh u| := by
              rw [abs_of_nonneg hsinh_pos]
              simp only [sub_zero, NNReal.coe_one, mul_one]
              nlinarith
            have hexp1 : 1 ≤ Real.exp (-(u - 0) ^ 2 / (2 * (1 : NNReal))) *
                Real.exp |Real.sinh u| := by
              rw [← Real.exp_add]
              exact Real.one_le_exp harg
            rw [mul_assoc]
            exact le_mul_of_one_le_right hc_pos.le hexp1
      _ ≤ ∫⁻ u : ℝ,
            ProbabilityTheory.gaussianPDF 0 1 u * ENNReal.ofReal (Real.exp |Real.sinh u|) :=
            setLIntegral_le_lintegral _ _
  have htop : ENNReal.ofReal c * volume (Set.Ioi (24 : ℝ)) = ⊤ := by
    rw [Real.volume_Ioi, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc_pos).ne']
  rw [htop] at hge
  exact top_unique hge

private theorem gaussian_map_sinh_ac_volume :
    (ProbabilityTheory.gaussianReal 0 1).map Real.sinh ≪ volume := by
  intro s hs
  by_cases hsm : MeasurableSet s
  · rw [Measure.map_apply Real.continuous_sinh.measurable hsm,
      ProbabilityTheory.gaussianReal_of_var_ne_zero 0 (one_ne_zero : (1 : NNReal) ≠ 0)]
    refine withDensity_absolutelyContinuous volume _ ?_
    have hpre_m : MeasurableSet (Real.sinh ⁻¹' s) := Real.continuous_sinh.measurable hsm
    have him : Real.sinh '' (Real.sinh ⁻¹' s) = s :=
      Set.image_preimage_eq s Real.sinhOrderIso.surjective
    have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul hpre_m
      (fun x _ => (Real.hasDerivAt_sinh x).hasDerivWithinAt)
      Real.sinhOrderIso.injective.injOn (fun _ => (1 : ℝ≥0∞))
    rw [him, setLIntegral_one, hs] at hcov
    have hle : volume (Real.sinh ⁻¹' s) ≤
        ∫⁻ x in Real.sinh ⁻¹' s, ENNReal.ofReal |Real.cosh x| * 1 := by
      rw [← setLIntegral_one]
      refine setLIntegral_mono' hpre_m fun x _ => ?_
      rw [mul_one, abs_of_pos (Real.cosh_pos x)]
      exact ENNReal.one_le_ofReal.2 (Real.one_le_cosh x)
    exact le_antisymm (hle.trans hcov.symm.le) bot_le
  · obtain ⟨t, hst, htm, ht0⟩ := exists_measurable_superset_of_null hs
    refine measure_mono_null hst ?_
    rw [Measure.map_apply Real.continuous_sinh.measurable htm,
      ProbabilityTheory.gaussianReal_of_var_ne_zero 0 (one_ne_zero : (1 : NNReal) ≠ 0)]
    refine withDensity_absolutelyContinuous volume _ ?_
    have hpre_m : MeasurableSet (Real.sinh ⁻¹' t) := Real.continuous_sinh.measurable htm
    have him : Real.sinh '' (Real.sinh ⁻¹' t) = t :=
      Set.image_preimage_eq t Real.sinhOrderIso.surjective
    have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul hpre_m
      (fun x _ => (Real.hasDerivAt_sinh x).hasDerivWithinAt)
      Real.sinhOrderIso.injective.injOn (fun _ => (1 : ℝ≥0∞))
    rw [him, setLIntegral_one, ht0] at hcov
    have hle : volume (Real.sinh ⁻¹' t) ≤
        ∫⁻ x in Real.sinh ⁻¹' t, ENNReal.ofReal |Real.cosh x| * 1 := by
      rw [← setLIntegral_one]
      refine setLIntegral_mono' hpre_m fun x _ => ?_
      rw [mul_one, abs_of_pos (Real.cosh_pos x)]
      exact ENNReal.one_le_ofReal.2 (Real.one_le_cosh x)
    exact le_antisymm (hle.trans hcov.symm.le) bot_le

end ControlsHelpers

section Controls

theorem plane_random_order_not_affine_of_dense
    {x y : ℕ → ℝ × ℝ} (hx : DenseRange x) (hy : DenseRange y)
    (hxy : ∀ i j, LCQFT.PlanePrecedes (x i) (x j) ↔ LCQFT.PlanePrecedes (y i) (y j))
    (hna : ¬ ∃ (F : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (a : ℝ × ℝ), ∀ i, y i = F (x i) + a) :
    ∃ μ ν : Measure (ℝ × ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Measure.IsOpenPosMeasure μ ∧ Measure.IsOpenPosMeasure ν ∧
      (∀ k : ℕ, planeOrderTableLaw μ k = planeOrderTableLaw ν k) ∧
      ¬ ∃ (F : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (a : ℝ × ℝ),
        ν = μ.map (fun z => F z + a) := by
  have heq_iff : ∀ i j : ℕ, x i = x j ↔ y i = y j := fun i j =>
    ⟨fun h => planePrecedes_antisymm
        ((hxy i j).1 (by rw [h, LCQFT.planePrecedes_iff]; exact ⟨le_rfl, le_rfl⟩))
        ((hxy j i).1 (by rw [h, LCQFT.planePrecedes_iff]; exact ⟨le_rfl, le_rfl⟩)),
      fun h => planePrecedes_antisymm
        ((hxy i j).2 (by rw [h, LCQFT.planePrecedes_iff]; exact ⟨le_rfl, le_rfl⟩))
        ((hxy j i).2 (by rw [h, LCQFT.planePrecedes_iff]; exact ⟨le_rfl, le_rfl⟩))⟩
  have hrange_inf : (Set.range x).Infinite := fun hfin =>
    Set.infinite_univ
      ((by rw [← hfin.isClosed.closure_eq, hx.closure_eq] : Set.range x = Set.univ) ▸ hfin)
  let firstOcc : ℕ → Prop := fun n => ∀ k < n, x k ≠ x n
  have hfirst_inf : {n : ℕ | firstOcc n}.Infinite := by
    intro hfin
    have hbdd : BddAbove {n : ℕ | firstOcc n} := hfin.bddAbove
    obtain ⟨M, hM⟩ := hbdd
    have hsub : Set.range x ⊆ x '' (Finset.range (M + 1) : Set ℕ) := by
      rintro _ ⟨i, rfl⟩
      classical
      let k := Nat.find (⟨i, rfl⟩ : ∃ m, x m = x i)
      have hxk : x k = x i := Nat.find_spec (⟨i, rfl⟩ : ∃ m, x m = x i)
      have hfk : firstOcc k := fun j hjk hxj =>
        Nat.find_min (⟨i, rfl⟩ : ∃ m, x m = x i) hjk (hxj.trans hxk)
      have hkM : k ≤ M := hM hfk
      exact ⟨k, Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le hkM)), hxk⟩
    exact hrange_inf ((Finset.finite_toSet _).image x |>.subset hsub)
  let idx : ℕ → ℕ := Nat.nth firstOcc
  have hidx_strict : StrictMono idx := Nat.nth_strictMono hfirst_inf
  have hidx_mem : ∀ n : ℕ, firstOcc (idx n) := fun n => Nat.nth_mem_of_infinite hfirst_inf n
  let x' : ℕ → ℝ × ℝ := fun n => x (idx n)
  let y' : ℕ → ℝ × ℝ := fun n => y (idx n)
  have hx'_inj : Function.Injective x' := by
    intro a b hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact (hidx_mem b (idx a) (hidx_strict hlt) hab).elim
    · rfl
    · exact (hidx_mem a (idx b) (hidx_strict hgt) hab.symm).elim
  have hy'_inj : Function.Injective y' := fun a b hab =>
    hx'_inj ((heq_iff (idx a) (idx b)).2 hab)
  have hx'_cover : ∀ i : ℕ, ∃ n : ℕ, x i = x' n ∧ y i = y' n := by
    intro i
    classical
    let k := Nat.find (⟨i, rfl⟩ : ∃ m, x m = x i)
    have hxk : x k = x i := Nat.find_spec (⟨i, rfl⟩ : ∃ m, x m = x i)
    have hfk : firstOcc k := fun j hjk hxj =>
      Nat.find_min (⟨i, rfl⟩ : ∃ m, x m = x i) hjk (hxj.trans hxk)
    have hmem : k ∈ Set.range (Nat.nth firstOcc) := Nat.subset_range_nth (p := firstOcc) hfk
    obtain ⟨n, hn⟩ := hmem
    refine ⟨n, ?_, ?_⟩
    · dsimp only [x', idx]; rw [hn, hxk]
    · dsimp only [y', idx]; rw [hn]; exact ((heq_iff k i).1 hxk).symm
  have hx'_dense : DenseRange x' := by
    have hreq : Set.range x' = Set.range x := by
      ext z
      constructor
      · rintro ⟨n, rfl⟩; exact ⟨idx n, rfl⟩
      · rintro ⟨i, rfl⟩; obtain ⟨n, hn, -⟩ := hx'_cover i; exact ⟨n, hn.symm⟩
    simpa [DenseRange, hreq] using hx
  have hy'_dense : DenseRange y' := by
    have hreq : Set.range y' = Set.range y := by
      ext z
      constructor
      · rintro ⟨n, rfl⟩; exact ⟨idx n, rfl⟩
      · rintro ⟨i, rfl⟩; obtain ⟨n, -, hn⟩ := hx'_cover i; exact ⟨n, hn.symm⟩
    simpa [DenseRange, hreq] using hy
  let p : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ((2 / 3 : ℝ) * (1 / 3 : ℝ) ^ n)
  have hp_pos : ∀ n, 0 < p n := fun n => ENNReal.ofReal_pos.2 (by positivity)
  have hp_strict : StrictAnti p := by
    intro a b hab
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    have hpow : (1 / 3 : ℝ) ^ b < (1 / 3 : ℝ) ^ a :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hab
    linarith
  let Pnat : Measure ℕ := Measure.sum fun n : ℕ => p n • Measure.dirac n
  have : IsProbabilityMeasure Pnat := by
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    exact tsum_two_thirds_pow_third
  let μ : Measure (ℝ × ℝ) := Pnat.map x'
  let ν : Measure (ℝ × ℝ) := Pnat.map y'
  have hx'_meas : Measurable x' := measurable_of_countable x'
  have hy'_meas : Measurable y' := measurable_of_countable y'
  have hμ_prob : IsProbabilityMeasure μ := prob_map hx'_meas
  have hν_prob : IsProbabilityMeasure ν := prob_map hy'_meas
  have hPnat_sing : ∀ n : ℕ, Pnat {n} = p n := by
    intro n
    rw [Measure.sum_apply _ (measurableSet_singleton n), tsum_eq_single n]
    · simp [Measure.dirac_apply' _ (measurableSet_singleton n)]
    · intro m hm
      simp [Measure.dirac_apply' _ (measurableSet_singleton n), hm.symm]
  have hμ_sing : ∀ n : ℕ, μ {x' n} = p n := by
    intro n
    rw [Measure.map_apply hx'_meas (measurableSet_singleton (x' n))]
    have hpre : x' ⁻¹' {x' n} = {n} := by
      ext m; exact hx'_inj.eq_iff
    rw [hpre, hPnat_sing n]
  have hν_sing : ∀ n : ℕ, ν {y' n} = p n := by
    intro n
    rw [Measure.map_apply hy'_meas (measurableSet_singleton (y' n))]
    have hpre : y' ⁻¹' {y' n} = {n} := by
      ext m; exact hy'_inj.eq_iff
    rw [hpre, hPnat_sing n]
  have hν_outside : ∀ w : ℝ × ℝ, w ∉ Set.range y' → ν {w} = 0 := by
    intro w hw
    rw [Measure.map_apply hy'_meas (measurableSet_singleton w)]
    have hemp : y' ⁻¹' {w} = ∅ := by
      ext n
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro h; exact hw ⟨n, h⟩
    rw [hemp, measure_empty]
  have hμ_open : Measure.IsOpenPosMeasure μ := ⟨fun U hU hne => by
    obtain ⟨n, hn⟩ := hx'_dense.exists_mem_open hU hne
    have hge : p n ≤ μ U := by
      rw [← hμ_sing n]
      exact measure_mono (Set.singleton_subset_iff.2 hn)
    exact (lt_of_lt_of_le (hp_pos n) hge).ne'⟩
  have hν_open : Measure.IsOpenPosMeasure ν := ⟨fun U hU hne => by
    obtain ⟨n, hn⟩ := hy'_dense.exists_mem_open hU hne
    have hge : p n ≤ ν U := by
      rw [← hν_sing n]
      exact measure_mono (Set.singleton_subset_iff.2 hn)
    exact (lt_of_lt_of_le (hp_pos n) hge).ne'⟩
  have hlaw : ∀ k : ℕ, planeOrderTableLaw μ k = planeOrderTableLaw ν k := by
    intro k
    unfold planeOrderTableLaw
    dsimp only [μ, ν]
    rw [← Measure.pi_map_pi (fun _ : Fin k => hx'_meas.aemeasurable),
      ← Measure.pi_map_pi (fun _ : Fin k => hy'_meas.aemeasurable),
      Measure.map_map measurable_planeOrderTable (measurable_pi_map_const hx'_meas),
      Measure.map_map measurable_planeOrderTable (measurable_pi_map_const hy'_meas)]
    congr 1
    funext f i j
    classical
    simp [planeOrderTable, x', y', hxy (idx (f i)) (idx (f j))]
  have hno_aff : ¬ ∃ (F : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (a : ℝ × ℝ), ν = μ.map (fun z => F z + a) := by
    rintro ⟨F, a, hmap⟩
    let A : ℝ × ℝ → ℝ × ℝ := fun z => F z + a
    have hA_meas : Measurable A :=
      ((LinearMap.continuous_of_finiteDimensional F).add continuous_const).measurable
    have hmatch : ∀ n : ℕ, A (x' n) = y' n := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        have hge_n : p n ≤ ν {A (x' n)} := by
          rw [hmap, Measure.map_apply hA_meas (measurableSet_singleton _), ← hμ_sing n]
          exact measure_mono (Set.singleton_subset_iff.2 rfl)
        have hmem_range : A (x' n) ∈ Set.range y' := by
          by_contra hnot
          have h0 := hν_outside _ hnot
          rw [h0] at hge_n
          exact (hp_pos n).not_ge hge_n
        obtain ⟨m, hm⟩ := hmem_range
        rcases lt_trichotomy m n with hlt | rfl | hgt
        · have hprev : A (x' m) = y' m := ih m hlt
          have hpair : ({x' m, x' n} : Set (ℝ × ℝ)) ⊆ A ⁻¹' {y' m} := by
            rintro z (rfl | rfl)
            · exact hprev
            · exact hm.symm
          have hdisj : Disjoint ({x' m} : Set (ℝ × ℝ)) {x' n} :=
            Set.disjoint_singleton.2 (fun h => hlt.ne (hx'_inj h))
          have hsum_le : p m + p n ≤ p m := by
            calc
              p m + p n = μ {x' m} + μ {x' n} := by rw [hμ_sing m, hμ_sing n]
              _ = μ ({x' m} ∪ {x' n}) :=
                    (measure_union hdisj (measurableSet_singleton _)).symm
              _ ≤ μ (A ⁻¹' {y' m}) := measure_mono hpair
              _ = ν {y' m} := by rw [hmap, Measure.map_apply hA_meas (measurableSet_singleton _)]
              _ = p m := hν_sing m
          have hlt_add : p m < p m + p n :=
            ENNReal.lt_add_right ENNReal.ofReal_ne_top (hp_pos n).ne'
          exact (hlt_add.not_ge hsum_le).elim
        · exact hm.symm
        · rw [← hm, hν_sing m] at hge_n
          exact ((hp_strict hgt).not_ge hge_n).elim
    apply hna
    refine ⟨F, a, fun i => ?_⟩
    obtain ⟨n, hxn, hyn⟩ := hx'_cover i
    rw [hxn, hyn]
    exact (hmatch n).symm
  exact ⟨μ, ν, hμ_prob, hν_prob, hμ_open, hν_open, hlaw, hno_aff⟩

theorem plane_random_order_not_affine :
    ∃ μ ν : Measure (ℝ × ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Measure.IsOpenPosMeasure μ ∧ Measure.IsOpenPosMeasure ν ∧
      (∀ k : ℕ, planeOrderTableLaw μ k = planeOrderTableLaw ν k) ∧
      ¬ ∃ (F : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (a : ℝ × ℝ),
        ν = μ.map (fun z => F z + a) := by
  obtain ⟨x, y, hx, hy, hxy, hna⟩ := LCQFT.dense_same_order_not_affine_minkowski_plane
  exact plane_random_order_not_affine_of_dense hx hy hxy hna

theorem plane_random_order_not_affine_absolutely_continuous :
    ∃ μ ν : Measure (ℝ × ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Measure.IsOpenPosMeasure μ ∧ Measure.IsOpenPosMeasure ν ∧
      μ ≪ volume ∧ ν ≪ volume ∧
      (∀ k : ℕ, planeOrderTableLaw μ k = planeOrderTableLaw ν k) ∧
      ¬ ∃ (F : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (a : ℝ × ℝ),
        ν = μ.map (fun z => F z + a) := by
  let g₁ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  have : Measure.IsOpenPosMeasure g₁ := isOpenPosMeasure_gaussianReal_std
  let Tlin : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
      invFun := fun q => (q.1 + q.2, q.1 - q.2)
      map_add' := fun p q => by ext <;> simp <;> ring
      map_smul' := fun c p => by ext <;> simp <;> ring
      left_inv := fun p => by ext <;> simp <;> ring
      right_inv := fun q => by ext <;> simp }
  let T : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := Tlin.toContinuousLinearEquiv.toHomeomorph
  have hT_ac : ∀ ρ : Measure (ℝ × ℝ), ρ ≪ volume → ρ.map T ≪ volume := by
    intro ρ hρ s hs
    by_cases hsm : MeasurableSet s
    · rw [Measure.map_apply T.continuous.measurable hsm]
      apply hρ
      change volume (Tlin ⁻¹' s) = 0
      rw [Measure.addHaar_preimage_linearEquiv volume Tlin s, hs, mul_zero]
    · obtain ⟨t, hst, htm, ht0⟩ := exists_measurable_superset_of_null hs
      refine measure_mono_null hst ?_
      rw [Measure.map_apply T.continuous.measurable htm]
      apply hρ
      change volume (Tlin ⁻¹' t) = 0
      rw [Measure.addHaar_preimage_linearEquiv volume Tlin t, ht0, mul_zero]
  let μ₀ : Measure (ℝ × ℝ) := g₁.prod g₁
  let μ : Measure (ℝ × ℝ) := μ₀.map T
  let f := LCQFT.lightConeEquiv Real.sinhOrderIso
  let ν : Measure (ℝ × ℝ) := μ.map f
  have hf_cont : Continuous f := LCQFT.continuous_lightConeEquiv Real.sinhOrderIso
  have hμ₀_open : Measure.IsOpenPosMeasure μ₀ := isOpenPosMeasure_prod_real
  have hμ_prob : IsProbabilityMeasure μ := prob_map T.continuous.measurable
  have hν_prob : IsProbabilityMeasure ν := prob_map hf_cont.measurable
  have hμ_open : Measure.IsOpenPosMeasure μ := T.continuous.isOpenPosMeasure_map T.surjective
  have hν_open : Measure.IsOpenPosMeasure ν := hf_cont.isOpenPosMeasure_map f.surjective
  have hg₁_ac : g₁ ≪ volume := by
    dsimp only [g₁]
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 (one_ne_zero : (1 : NNReal) ≠ 0)]
    exact withDensity_absolutelyContinuous volume _
  have hμ_ac : μ ≪ volume := hT_ac μ₀ (hg₁_ac.prod hg₁_ac)
  have hν_eq_map : ν = ((g₁.map Real.sinh).prod g₁).map T := by
    have hcomp : f ∘ T = T ∘ Prod.map Real.sinh id := by
      funext ⟨u, v⟩
      ext <;> simp [f, LCQFT.lightConeEquiv, T, Tlin] <;> ring
    dsimp only [ν, μ, μ₀]
    rw [Measure.map_map hf_cont.measurable T.continuous.measurable, hcomp,
      ← Measure.map_map T.continuous.measurable
        (Real.continuous_sinh.measurable.prodMap measurable_id),
      ← Measure.map_prod_map _ _ Real.continuous_sinh.measurable measurable_id, Measure.map_id]
  have hν_ac : ν ≪ volume := by
    rw [hν_eq_map]
    exact hT_ac _ (gaussian_map_sinh_ac_volume.prod hg₁_ac)
  have hlaw : ∀ k : ℕ, planeOrderTableLaw μ k = planeOrderTableLaw ν k := by
    intro k
    unfold planeOrderTableLaw
    dsimp only [ν]
    rw [← Measure.pi_map_pi (fun _ : Fin k => hf_cont.measurable.aemeasurable),
      Measure.map_map measurable_planeOrderTable (measurable_pi_map_const hf_cont.measurable)]
    congr 1
    funext x i j
    classical
    simp [planeOrderTable, f, LCQFT.lightConeEquiv_precedes]
  have hno_aff : ¬ ∃ (F : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (a : ℝ × ℝ), ν = μ.map (fun z => F z + a) := by
    rintro ⟨F, a, hmap⟩
    let φ : ℝ × ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp |y.1 + y.2|)
    have hφ_meas : Measurable φ :=
      ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp
          (continuous_abs.measurable.comp (measurable_fst.add measurable_snd)))
    have hν_top : ∫⁻ y, φ y ∂ν = ⊤ := by
      rw [hν_eq_map, lintegral_map hφ_meas T.continuous.measurable]
      have hφT : ∀ p : ℝ × ℝ, φ (T p) = ENNReal.ofReal (Real.exp |p.1|) := by
        intro ⟨u, v⟩
        have hsum : (u + v) / 2 + (u - v) / 2 = u := by ring
        change ENNReal.ofReal (Real.exp |((u + v) / 2 + (u - v) / 2)|) =
          ENNReal.ofReal (Real.exp |u|)
        rw [hsum]
      simp_rw [hφT]
      have hm1 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp |p.1|)) :=
        ENNReal.measurable_ofReal.comp
          (Real.measurable_exp.comp (continuous_abs.measurable.comp measurable_fst))
      rw [lintegral_prod _ hm1.aemeasurable]
      simp only [lintegral_const, measure_univ, mul_one]
      have hm2 : Measurable (fun u : ℝ => ENNReal.ofReal (Real.exp |u|)) :=
        ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp continuous_abs.measurable)
      rw [lintegral_map hm2 Real.continuous_sinh.measurable]
      exact gaussian_exp_abs_sinh_lintegral_eq_top
    have haff_lt : ∫⁻ y, φ y ∂(μ.map (fun z => F z + a)) < ⊤ := by
      have hA_meas : Measurable (fun z : ℝ × ℝ => F z + a) :=
        ((LinearMap.continuous_of_finiteDimensional F).add continuous_const).measurable
      rw [lintegral_map hφ_meas hA_meas]
      dsimp only [μ]
      have hφA : Measurable (fun z : ℝ × ℝ => φ (F z + a)) := hφ_meas.comp hA_meas
      rw [lintegral_map hφA T.continuous.measurable]
      let c₁ : ℝ := |(F (T (1, 0))).1 + (F (T (1, 0))).2|
      let c₂ : ℝ := |(F (T (0, 1))).1 + (F (T (0, 1))).2|
      let c₀ : ℝ := |a.1 + a.2|
      have hbound : ∀ p : ℝ × ℝ,
          φ (F (T p) + a) ≤
            ENNReal.ofReal (Real.exp c₀) *
              (ENNReal.ofReal (Real.exp (c₁ * |p.1|)) *
                ENNReal.ofReal (Real.exp (c₂ * |p.2|))) := by
        intro ⟨u, v⟩
        have hdecomp : (u, v) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        have hlin : (F (T (u, v)) + a).1 + (F (T (u, v)) + a).2 =
            u * ((F (T (1, 0))).1 + (F (T (1, 0))).2) +
            v * ((F (T (0, 1))).1 + (F (T (0, 1))).2) + (a.1 + a.2) := by
          have hFT : F (T (u, v)) = u • F (T (1, 0)) + v • F (T (0, 1)) := by
            change F (Tlin (u, v)) = u • F (Tlin (1, 0)) + v • F (Tlin (0, 1))
            conv_lhs => rw [hdecomp, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
          rw [hFT]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        have habs_le : |(F (T (u, v)) + a).1 + (F (T (u, v)) + a).2| ≤
            c₀ + (c₁ * |u| + c₂ * |v|) := by
          rw [hlin]
          have h1 := abs_add_le
            (u * ((F (T (1, 0))).1 + (F (T (1, 0))).2) + v * ((F (T (0, 1))).1 + (F (T (0, 1))).2))
            (a.1 + a.2)
          have h2 := abs_add_le
            (u * ((F (T (1, 0))).1 + (F (T (1, 0))).2))
            (v * ((F (T (0, 1))).1 + (F (T (0, 1))).2))
          rw [abs_mul, abs_mul] at h2
          dsimp only [c₀, c₁, c₂]
          linarith
        dsimp only [φ]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← Real.exp_add, ← Real.exp_add]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 habs_le)
      have hprod_fin :
          ∫⁻ p : ℝ × ℝ,
            ENNReal.ofReal (Real.exp c₀) *
              (ENNReal.ofReal (Real.exp (c₁ * |p.1|)) * ENNReal.ofReal (Real.exp (c₂ * |p.2|)))
            ∂μ₀ < ⊤ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
        have hmc1 : Measurable (fun u : ℝ => ENNReal.ofReal (Real.exp (c₁ * |u|))) :=
          ENNReal.measurable_ofReal.comp
            (Real.measurable_exp.comp (measurable_const.mul continuous_abs.measurable))
        have hmc2 : Measurable (fun v : ℝ => ENNReal.ofReal (Real.exp (c₂ * |v|))) :=
          ENNReal.measurable_ofReal.comp
            (Real.measurable_exp.comp (measurable_const.mul continuous_abs.measurable))
        rw [lintegral_prod_mul hmc1.aemeasurable hmc2.aemeasurable]
        exact ENNReal.mul_lt_top
          (gaussian_exp_linear_lintegral_lt_top c₁)
          (gaussian_exp_linear_lintegral_lt_top c₂)
      exact lt_of_le_of_lt (lintegral_mono hbound) hprod_fin
    rw [hmap] at hν_top
    exact haff_lt.ne hν_top
  exact ⟨μ, ν, hμ_prob, hν_prob, hμ_open, hν_open, hμ_ac, hν_ac, hlaw, hno_aff⟩

theorem full_support_necessary_for_random_order_recovery :
    ∃ μ ν : Measure MinkowskiSpace,
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ k : ℕ, causalOrderTableLaw μ k = causalOrderTableLaw ν k) ∧
      ¬ ∃ (F : MinkowskiSpace →ₗ[ℝ] MinkowskiSpace) (a : MinkowskiSpace),
        ν = μ.map (fun x => F x + a) := by
  let p₀ : MinkowskiSpace := 0
  let p₁ : MinkowskiSpace := Pi.single 0 1
  let p₂ : MinkowskiSpace := (2 : ℝ) • Pi.single 0 1
  let q₂ : MinkowskiSpace := (5 : ℝ) • Pi.single 0 1
  let φ : Fin 3 → MinkowskiSpace := ![p₀, p₁, p₂]
  let ψ : Fin 3 → MinkowskiSpace := ![p₀, p₁, q₂]
  let w : ℝ≥0∞ := (3 : ℝ≥0∞)⁻¹
  have hw_pos : 0 < w := ENNReal.inv_pos.2 (by norm_num)
  have hw_ne_top : w ≠ ⊤ := ENNReal.inv_ne_top.2 (by norm_num)
  let P₃ : Measure (Fin 3) := Measure.sum fun i : Fin 3 => w • Measure.dirac i
  have : IsProbabilityMeasure P₃ := by
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one, Fin.sum_univ_three]
    have h3 : w + w + w = (3 : ℝ≥0∞) * w := by ring
    rw [h3]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  let μ : Measure MinkowskiSpace := P₃.map φ
  let ν : Measure MinkowskiSpace := P₃.map ψ
  have hφ_meas : Measurable φ := measurable_of_finite φ
  have hψ_meas : Measurable ψ := measurable_of_finite ψ
  have hμ_prob : IsProbabilityMeasure μ := prob_map hφ_meas
  have hν_prob : IsProbabilityMeasure ν := prob_map hψ_meas
  have hφ_ord : ∀ i j : Fin 3, MinkowskiPrecedes (φ i) (φ j) ↔ i ≤ j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [φ, p₀, p₁, p₂, MinkowskiPrecedes, lorentzInner_apply]
  have hψ_ord : ∀ i j : Fin 3, MinkowskiPrecedes (ψ i) (ψ j) ↔ i ≤ j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [ψ, p₀, p₁, q₂, MinkowskiPrecedes, lorentzInner_apply]
  have hlaw : ∀ k : ℕ, causalOrderTableLaw μ k = causalOrderTableLaw ν k := by
    intro k
    unfold causalOrderTableLaw
    dsimp only [μ, ν]
    rw [← Measure.pi_map_pi (fun _ : Fin k => hφ_meas.aemeasurable),
      ← Measure.pi_map_pi (fun _ : Fin k => hψ_meas.aemeasurable),
      Measure.map_map measurable_causalOrderTable (measurable_pi_map_const hφ_meas),
      Measure.map_map measurable_causalOrderTable (measurable_pi_map_const hψ_meas)]
    congr 1
    funext f i j
    classical
    simp [causalOrderTable, hφ_ord, hψ_ord]
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    have h0 := congrFun hij 0
    fin_cases i <;> fin_cases j <;> simp [φ, p₀, p₁, p₂] at h0 ⊢
  have hψ_inj : Function.Injective ψ := by
    intro i j hij
    have h0 := congrFun hij 0
    fin_cases i <;> fin_cases j <;> simp [ψ, p₀, p₁, q₂] at h0 ⊢
  have hP₃_sing : ∀ i : Fin 3, P₃ {i} = w := by
    intro i
    rw [Measure.sum_apply _ (measurableSet_singleton i), tsum_eq_single i]
    · simp [Measure.dirac_apply' _ (measurableSet_singleton i)]
    · intro j hj
      simp [Measure.dirac_apply' _ (measurableSet_singleton i), hj.symm]
  have hμ_sing : ∀ i : Fin 3, μ {φ i} = w := by
    intro i
    rw [Measure.map_apply hφ_meas (measurableSet_singleton _)]
    have hpre : φ ⁻¹' {φ i} = {i} := by ext j; exact hφ_inj.eq_iff
    rw [hpre, hP₃_sing i]
  have hν_sing : ∀ i : Fin 3, ν {ψ i} = w := by
    intro i
    rw [Measure.map_apply hψ_meas (measurableSet_singleton _)]
    have hpre : ψ ⁻¹' {ψ i} = {i} := by ext j; exact hψ_inj.eq_iff
    rw [hpre, hP₃_sing i]
  have hν_outside : ∀ z : MinkowskiSpace, z ∉ Set.range ψ → ν {z} = 0 := by
    intro z hz
    rw [Measure.map_apply hψ_meas (measurableSet_singleton z)]
    have hemp : ψ ⁻¹' {z} = ∅ := by
      ext i
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro h; exact hz ⟨i, h⟩
    rw [hemp, measure_empty]
  have hno_aff : ¬ ∃ (F : MinkowskiSpace →ₗ[ℝ] MinkowskiSpace) (a : MinkowskiSpace),
      ν = μ.map (fun x => F x + a) := by
    rintro ⟨F, a, hmap⟩
    let A : MinkowskiSpace → MinkowskiSpace := fun x => F x + a
    have hA_meas : Measurable A :=
      ((LinearMap.continuous_of_finiteDimensional F).add continuous_const).measurable
    have hmem : ∀ i : Fin 3, ∃ j : Fin 3, A (φ i) = ψ j := by
      intro i
      by_contra hnot
      have h0 : ν {A (φ i)} = 0 := hν_outside _ fun ⟨j, hj⟩ => hnot ⟨j, hj.symm⟩
      have hge : w ≤ ν {A (φ i)} := by
        rw [hmap, Measure.map_apply hA_meas (measurableSet_singleton _), ← hμ_sing i]
        exact measure_mono (Set.singleton_subset_iff.2 rfl)
      rw [h0] at hge
      exact hw_pos.not_ge hge
    have hinjA : ∀ i j : Fin 3, A (φ i) = A (φ j) → i = j := by
      intro i j hij
      by_contra hne
      obtain ⟨k, hk⟩ := hmem i
      have hdisj : Disjoint ({φ i} : Set MinkowskiSpace) {φ j} :=
        Set.disjoint_singleton.2 fun h => hne (hφ_inj h)
      have hpair : ({φ i, φ j} : Set MinkowskiSpace) ⊆ A ⁻¹' {ψ k} := by
        rintro z (rfl | rfl)
        · exact hk
        · exact hij.symm.trans hk
      have hle : w + w ≤ w := by
        calc
          w + w = μ {φ i} + μ {φ j} := by rw [hμ_sing i, hμ_sing j]
          _ = μ ({φ i} ∪ {φ j}) := (measure_union hdisj (measurableSet_singleton _)).symm
          _ ≤ μ (A ⁻¹' {ψ k}) := measure_mono hpair
          _ = ν {ψ k} := by rw [hmap, Measure.map_apply hA_meas (measurableSet_singleton _)]
          _ = w := hν_sing k
      have hlt : w < w + w := ENNReal.lt_add_right hw_ne_top hw_pos.ne'
      exact hlt.not_ge hle
    have hmid : 2 * (A (φ 1) 0) = A (φ 0) 0 + A (φ 2) 0 := by
      have h1 : A (φ 0) = a := by simp [A, φ, p₀]
      have h2 : A (φ 1) = F p₁ + a := rfl
      have h3 : A (φ 2) = (2 : ℝ) • F p₁ + a := by
        change F ((2 : ℝ) • p₁) + a = (2 : ℝ) • F p₁ + a
        rw [map_smul]
      rw [h1, h2, h3]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    obtain ⟨j₀, hj₀⟩ := hmem 0
    obtain ⟨j₁, hj₁⟩ := hmem 1
    obtain ⟨j₂, hj₂⟩ := hmem 2
    have h01 : j₀ ≠ j₁ := fun h => by
      have := hinjA 0 1 (hj₀.trans (h ▸ hj₁.symm))
      exact absurd this (by decide)
    have h02 : j₀ ≠ j₂ := fun h => by
      have := hinjA 0 2 (hj₀.trans (h ▸ hj₂.symm))
      exact absurd this (by decide)
    have h12 : j₁ ≠ j₂ := fun h => by
      have := hinjA 1 2 (hj₁.trans (h ▸ hj₂.symm))
      exact absurd this (by decide)
    have hψ_val : ∀ j : Fin 3, ψ j 0 = if j = 0 then 0 else if j = 1 then 1 else 5 := by
      intro j
      fin_cases j <;> simp [ψ, p₀, p₁, q₂]
    rw [hj₀, hj₁, hj₂, hψ_val j₀, hψ_val j₁, hψ_val j₂] at hmid
    fin_cases j₀ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      first
      | exact absurd rfl h01
      | exact absurd rfl h02
      | exact absurd rfl h12
      | norm_num at hmid
  exact ⟨μ, ν, hμ_prob, hν_prob, hlaw, hno_aff⟩

end Controls

end PhysProof.Pregeometry.RandomOrderGeometryRecovery

namespace PhysProof.Pregeometry.RandomOrderGeometryRecovery
assert_no_sorry causalOrderTableLaw_eq_of_lorentz_dilation
assert_no_sorry lorentz_dilation_of_causalOrderTableLaw_eq
assert_no_sorry random_order_table_law_eq_iff_lorentz_dilation_minkowski
assert_no_sorry flat_4d_random_order_recovery_witness
assert_no_sorry conformallyFlat_orderTableLaw_eq_iff_homothety
assert_no_sorry conformallyFlat_volume_orderTableLaw_eq_iff_isometry
assert_no_sorry conformallyFlat_4d_random_order_isometry_witness
assert_no_sorry conformallyFlat_4d_homothety_not_isometry_control
assert_no_sorry plane_random_order_not_affine_of_dense
assert_no_sorry plane_random_order_not_affine
assert_no_sorry plane_random_order_not_affine_absolutely_continuous
assert_no_sorry full_support_necessary_for_random_order_recovery
assert_pure_kernel causalOrderTableLaw_eq_of_lorentz_dilation
assert_pure_kernel lorentz_dilation_of_causalOrderTableLaw_eq
assert_pure_kernel random_order_table_law_eq_iff_lorentz_dilation_minkowski
assert_pure_kernel flat_4d_random_order_recovery_witness
assert_pure_kernel conformallyFlat_orderTableLaw_eq_iff_homothety
assert_pure_kernel conformallyFlat_volume_orderTableLaw_eq_iff_isometry
assert_pure_kernel conformallyFlat_4d_random_order_isometry_witness
assert_pure_kernel conformallyFlat_4d_homothety_not_isometry_control
assert_pure_kernel plane_random_order_not_affine_of_dense
assert_pure_kernel plane_random_order_not_affine
assert_pure_kernel plane_random_order_not_affine_absolutely_continuous
assert_pure_kernel full_support_necessary_for_random_order_recovery
assert_statement_coupled causalOrderTableLaw_eq_of_lorentz_dilation
  [MinkowskiSpace, PhysProof.LCQFT.IsOrthochronousLorentz]
assert_statement_coupled lorentz_dilation_of_causalOrderTableLaw_eq
  [MinkowskiSpace, PhysProof.LCQFT.IsOrthochronousLorentz]
assert_statement_coupled random_order_table_law_eq_iff_lorentz_dilation_minkowski
  [MinkowskiSpace, PhysProof.LCQFT.IsOrthochronousLorentz]
assert_statement_coupled flat_4d_random_order_recovery_witness
  [MinkowskiSpace, PhysProof.LCQFT.IsOrthochronousLorentz,
    PhysProof.Pregeometry.AlexandrovZeeman.boost01]
assert_statement_coupled conformallyFlat_orderTableLaw_eq_iff_homothety
  [MinkowskiSpace, PhysProof.Pregeometry.CurvedVolumeMetricRecovery.lorentzianVolume,
    PhysProof.CurvedNullToTensor.minkowskiMat,
    PhysProof.Pregeometry.AlexandrovZeeman.minkowskiInner]
assert_statement_coupled conformallyFlat_volume_orderTableLaw_eq_iff_isometry
  [MinkowskiSpace, PhysProof.Pregeometry.CurvedVolumeMetricRecovery.lorentzianVolume,
    PhysProof.CurvedNullToTensor.minkowskiMat,
    PhysProof.Pregeometry.AlexandrovZeeman.minkowskiInner]
assert_statement_coupled conformallyFlat_4d_random_order_isometry_witness
  [MinkowskiSpace, PhysProof.Pregeometry.CurvedVolumeMetricRecovery.lorentzianVolume,
    PhysProof.CurvedNullToTensor.minkowskiMat,
    PhysProof.Pregeometry.AlexandrovZeeman.minkowskiInner,
    PhysProof.Pregeometry.AlexandrovZeeman.boost01]
assert_statement_coupled conformallyFlat_4d_homothety_not_isometry_control
  [MinkowskiSpace, PhysProof.Pregeometry.CurvedVolumeMetricRecovery.lorentzianVolume,
    PhysProof.CurvedNullToTensor.minkowskiMat,
    PhysProof.Pregeometry.AlexandrovZeeman.minkowskiInner]
assert_statement_coupled plane_random_order_not_affine_of_dense
  [PhysProof.LCQFT.PlanePrecedes]
assert_statement_coupled plane_random_order_not_affine
  [planeOrderTableLaw]
assert_statement_coupled plane_random_order_not_affine_absolutely_continuous
  [planeOrderTableLaw]
assert_statement_coupled full_support_necessary_for_random_order_recovery
  [MinkowskiSpace, causalOrderTableLaw]
end PhysProof.Pregeometry.RandomOrderGeometryRecovery
