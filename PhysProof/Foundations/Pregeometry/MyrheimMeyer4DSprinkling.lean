import PhysProof.Foundations.Pregeometry.BenincasaDowkerFourDimensionalVolume
import PhysProof.Foundations.Pregeometry.MyrheimMeyerDimensionConsistency

/-! 4D Myrheim-Meyer Sprinkling — Exact volume, 1/20 law for ordered pairs, 2D-vs-4D discrimination, and almost-sure law for independent uniform points (placementLaw, fixed n), not Poisson sprinklings. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace

namespace PhysProof.MyrheimMeyer4DSprinkling

open PhysProof.Pregeometry.BenincasaDowkerFourDimensional

def Precedes4 (p q : Event4) : Prop := ‖q.2 - p.2‖ ≤ q.1 - p.1

def Chronological4 (p q : Event4) : Prop := ‖q.2 - p.2‖ < q.1 - p.1

theorem precedes4_refl (p : Event4) : Precedes4 p p := by
  simp [Precedes4]

theorem precedes4_trans {p q r : Event4} (hpq : Precedes4 p q) (hqr : Precedes4 q r) :
    Precedes4 p r := by
  unfold Precedes4 at *
  calc
    ‖r.2 - p.2‖ = ‖(r.2 - q.2) + (q.2 - p.2)‖ := by abel_nf
    _ ≤ ‖r.2 - q.2‖ + ‖q.2 - p.2‖ := norm_add_le _ _
    _ ≤ (r.1 - q.1) + (q.1 - p.1) := add_le_add hqr hpq
    _ = r.1 - p.1 := by ring

theorem precedes4_antisymm {p q : Event4} (hpq : Precedes4 p q) (hqp : Precedes4 q p) :
    p = q := by
  unfold Precedes4 at hpq hqp
  have hnorm : ‖p.2 - q.2‖ = ‖q.2 - p.2‖ := norm_sub_rev p.2 q.2
  have h0 : 0 ≤ ‖q.2 - p.2‖ := norm_nonneg _
  have ht : q.1 = p.1 := by linarith
  have hx : ‖q.2 - p.2‖ = 0 := by linarith
  exact Prod.ext ht.symm (sub_eq_zero.mp (norm_eq_zero.mp hx)).symm

theorem chronological4_irrefl (p : Event4) : ¬ Chronological4 p p := by
  simp [Chronological4]

theorem chronological4_asymm {p q : Event4} (hpq : Chronological4 p q) :
    ¬ Chronological4 q p := by
  intro hqp
  unfold Chronological4 at hpq hqp
  have h0 : 0 ≤ ‖q.2 - p.2‖ := norm_nonneg _
  have h1 : 0 ≤ ‖p.2 - q.2‖ := norm_nonneg _
  linarith

theorem chronological4_to_precedes4 {p q : Event4} (h : Chronological4 p q) :
    Precedes4 p q := le_of_lt h

theorem chronological4_trans {p q r : Event4} (hpq : Chronological4 p q)
    (hqr : Chronological4 q r) : Chronological4 p r := by
  unfold Chronological4 at *
  calc
    ‖r.2 - p.2‖ = ‖(r.2 - q.2) + (q.2 - p.2)‖ := by abel_nf
    _ ≤ ‖r.2 - q.2‖ + ‖q.2 - p.2‖ := norm_add_le _ _
    _ < (r.1 - q.1) + (q.1 - p.1) := add_lt_add hqr hpq
    _ = r.1 - p.1 := by ring

def closedFutureCone : Set Event4 := {z | ‖z.2‖ ≤ z.1}

theorem isClosed_closedFutureCone : IsClosed closedFutureCone :=
  isClosed_le (by fun_prop) (by fun_prop)

private theorem measure_eq_of_subset_diff_null {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s t : Set α} (hst : s ⊆ t) (hdiff : μ (t \ s) = 0) :
    μ t = μ s := by
  refine le_antisymm ?_ (measure_mono hst)
  have hcov : t ⊆ s ∪ (t \ s) := fun x hx => by
    by_cases hs : x ∈ s
    · exact Or.inl hs
    · exact Or.inr ⟨hx, hs⟩
  calc
    μ t ≤ μ (s ∪ (t \ s)) := measure_mono hcov
    _ ≤ μ s + μ (t \ s) := measure_union_le s (t \ s)
    _ = μ s := by rw [hdiff, add_zero]

theorem closure_futureCone : closure futureCone = closedFutureCone := by
  apply subset_antisymm
  · exact closure_minimal (fun z (hz : ‖z.2‖ < z.1) => le_of_lt hz) isClosed_closedFutureCone
  · intro z hz
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨(z.1 + ε / 2, z.2), ?_, ?_⟩
    · change ‖z.2‖ < z.1 + ε / 2
      have h1 : ‖z.2‖ ≤ z.1 := hz
      linarith
    · rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
      have hsub : z.1 - (z.1 + ε / 2) = -(ε / 2) := by ring
      rw [hsub, abs_neg, abs_of_pos (half_pos hε)]
      linarith

def nullCone4 (p : Event4) : Set Event4 := {z | ‖z.2 - p.2‖ = z.1 - p.1}

def pastNullCone4 (p : Event4) : Set Event4 := {z | ‖p.2 - z.2‖ = p.1 - z.1}

theorem measurableSet_nullCone4 (p : Event4) : MeasurableSet (nullCone4 p) :=
  measurableSet_eq_fun (by fun_prop) (by fun_prop)

theorem measurableSet_pastNullCone4 (p : Event4) : MeasurableSet (pastNullCone4 p) :=
  measurableSet_eq_fun (by fun_prop) (by fun_prop)

theorem volume_nullCone4 (p : Event4) : (volume : Measure Event4) (nullCone4 p) = 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm (measurableSet_nullCone4 p)]
  have hs : ∀ y : Space3, (volume : Measure ℝ) ((fun t : ℝ => (t, y)) ⁻¹' nullCone4 p) = 0 := by
    intro y
    have hset : (fun t : ℝ => (t, y)) ⁻¹' nullCone4 p = {p.1 + ‖y - p.2‖} := by
      ext t
      simp only [nullCone4, mem_preimage, mem_ofPred_eq, mem_singleton_iff]
      constructor <;> intro h <;> linarith
    rw [hset, Real.volume_singleton]
  simp [hs]

theorem volume_pastNullCone4 (p : Event4) : (volume : Measure Event4) (pastNullCone4 p) = 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm (measurableSet_pastNullCone4 p)]
  have hs : ∀ y : Space3,
      (volume : Measure ℝ) ((fun t : ℝ => (t, y)) ⁻¹' pastNullCone4 p) = 0 := by
    intro y
    have hset : (fun t : ℝ => (t, y)) ⁻¹' pastNullCone4 p = {p.1 - ‖p.2 - y‖} := by
      ext t
      simp only [pastNullCone4, mem_preimage, mem_ofPred_eq, mem_singleton_iff]
      constructor <;> intro h <;> linarith
    rw [hset, Real.volume_singleton]
  simp [hs]

def diamond4D (T : ℝ) : Set Event4 := {z | |z.1| + ‖z.2‖ ≤ T / 2}

def openDiamond4D (T : ℝ) : Set Event4 := {z | |z.1| + ‖z.2‖ < T / 2}

theorem mem_diamond4D_iff (T : ℝ) (z : Event4) :
    z ∈ diamond4D T ↔ Precedes4 (-T / 2, 0) z ∧ Precedes4 z (T / 2, 0) := by
  simp only [diamond4D, Precedes4, mem_ofPred_eq, sub_zero, zero_sub, norm_neg]
  rw [show |z.1| + ‖z.2‖ ≤ T / 2 ↔ |z.1| ≤ T / 2 - ‖z.2‖ by constructor <;> intro h <;> linarith,
    abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem mem_openDiamond4D_iff (T : ℝ) (z : Event4) :
    z ∈ openDiamond4D T ↔ Chronological4 (-T / 2, 0) z ∧ Chronological4 z (T / 2, 0) := by
  simp only [openDiamond4D, Chronological4, mem_ofPred_eq, sub_zero, zero_sub, norm_neg]
  rw [show |z.1| + ‖z.2‖ < T / 2 ↔ |z.1| < T / 2 - ‖z.2‖ by constructor <;> intro h <;> linarith,
    abs_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem measurableSet_diamond4D (T : ℝ) : MeasurableSet (diamond4D T) :=
  measurableSet_le (by fun_prop) measurable_const

theorem isOpen_openDiamond4D (T : ℝ) : IsOpen (openDiamond4D T) :=
  isOpen_lt (by fun_prop) continuous_const

theorem volume_openDiamond4D {T : ℝ} (hT : 0 < T) :
    (volume : Measure Event4) (openDiamond4D T) = ENNReal.ofReal (Real.pi * T ^ 4 / 24) := by
  have hh := volume_event_isAddHaar
  have hpre : (fun z : Event4 => (-T / 2, (0 : Space3)) + z) ⁻¹' openDiamond4D T =
      tipDiamond (T, 0) := by
    ext z
    rw [mem_preimage, mem_openDiamond4D_iff]
    simp only [Chronological4, tipDiamond, futureCone, mem_ofPred_eq, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub, zero_add, sub_zero, zero_sub, norm_neg]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [← measure_preimage_add volume (-T / 2, (0 : Space3)), hpre, volume_static_diamond hT]
  congr 1
  ring

theorem volume_diamond4D_diff (T : ℝ) :
    (volume : Measure Event4) (diamond4D T \ openDiamond4D T) = 0 := by
  have hsub : diamond4D T \ openDiamond4D T ⊆
      nullCone4 (-T / 2, 0) ∪ pastNullCone4 (T / 2, 0) := by
    intro z ⟨h1, h2⟩
    rw [mem_diamond4D_iff] at h1
    rw [mem_openDiamond4D_iff, not_and_or] at h2
    rcases h2 with h2 | h2
    · exact Or.inl (le_antisymm h1.1 (not_lt.mp h2))
    · exact Or.inr (le_antisymm h1.2 (not_lt.mp h2))
  exact measure_mono_null hsub (measure_union_null (volume_nullCone4 _) (volume_pastNullCone4 _))

theorem volume_diamond4D {T : ℝ} (hT : 0 < T) :
    (volume : Measure Event4) (diamond4D T) = ENNReal.ofReal (Real.pi * T ^ 4 / 24) := by
  have hsub : openDiamond4D T ⊆ diamond4D T :=
    fun z (hz : |z.1| + ‖z.2‖ < T / 2) => le_of_lt hz
  rw [measure_eq_of_subset_diff_null hsub (volume_diamond4D_diff T), volume_openDiamond4D hT]

theorem volume_real_diamond4D {T : ℝ} (hT : 0 < T) :
    (volume : Measure Event4).real (diamond4D T) = Real.pi * T ^ 4 / 24 := by
  rw [measureReal_def, volume_diamond4D hT, ENNReal.toReal_ofReal (by positivity)]

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Diamond4 where
  past : Event4
  future : Event4
  timelike : Chronological4 past future

namespace Diamond4
variable (D : Diamond4)

def deltaT : ℝ := D.future.1 - D.past.1

def deltaX : Space3 := D.future.2 - D.past.2

def properTime : ℝ := Real.sqrt (D.deltaT ^ 2 - ‖D.deltaX‖ ^ 2)

theorem deltaT_pos : 0 < D.deltaT := by
  have h := D.timelike
  have h0 : 0 ≤ ‖D.deltaX‖ := norm_nonneg _
  exact lt_of_le_of_lt h0 h

theorem properTime_sq_pos : 0 < D.deltaT ^ 2 - ‖D.deltaX‖ ^ 2 := by
  have h : ‖D.deltaX‖ < D.deltaT := D.timelike
  have h0 : 0 ≤ ‖D.deltaX‖ := norm_nonneg _
  nlinarith

theorem properTime_pos : 0 < D.properTime :=
  Real.sqrt_pos.mpr D.properTime_sq_pos

theorem properTime_sq : D.properTime ^ 2 = D.deltaT ^ 2 - ‖D.deltaX‖ ^ 2 :=
  Real.sq_sqrt D.properTime_sq_pos.le

theorem norm_deltaX_sq : ‖D.deltaX‖ ^ 2 = D.deltaT ^ 2 - D.properTime ^ 2 := by
  linarith [D.properTime_sq]

def openRegion : Set Event4 := openInterval D.past D.future

def region : Set Event4 := {z | Precedes4 D.past z ∧ Precedes4 z D.future}

theorem isOpen_openRegion : IsOpen D.openRegion := by
  change IsOpen ({z : Event4 | ‖z.2 - D.past.2‖ < z.1 - D.past.1} ∩
    {z : Event4 | ‖D.future.2 - z.2‖ < D.future.1 - z.1})
  exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))

theorem measurableSet_region : MeasurableSet D.region := by
  change MeasurableSet ({z : Event4 | ‖z.2 - D.past.2‖ ≤ z.1 - D.past.1} ∩
    {z : Event4 | ‖D.future.2 - z.2‖ ≤ D.future.1 - z.1})
  exact (measurableSet_le (by fun_prop) (by fun_prop)).inter
    (measurableSet_le (by fun_prop) (by fun_prop))

theorem volume_openRegion :
    (volume : Measure Event4) D.openRegion =
      ENNReal.ofReal (Real.pi * D.properTime ^ 4 / 24) := by
  rw [openRegion, volume_openInterval D.timelike]
  congr 1
  have hsq : D.properTime ^ 4 =
      ((D.future.1 - D.past.1) ^ 2 - ‖D.future.2 - D.past.2‖ ^ 2) ^ 2 := by
    calc
      D.properTime ^ 4 = (D.properTime ^ 2) ^ 2 := by ring
      _ = (D.deltaT ^ 2 - ‖D.deltaX‖ ^ 2) ^ 2 := by rw [D.properTime_sq]
      _ = _ := rfl
  rw [hsq]
  ring

theorem volume_region_diff : (volume : Measure Event4) (D.region \ D.openRegion) = 0 := by
  have hsub : D.region \ D.openRegion ⊆ nullCone4 D.past ∪ pastNullCone4 D.future := by
    intro z ⟨h1, h2⟩
    simp only [openRegion, openInterval, mem_ofPred_eq, not_and_or] at h2
    rcases h2 with h2 | h2
    · exact Or.inl (le_antisymm h1.1 (not_lt.mp h2))
    · exact Or.inr (le_antisymm h1.2 (not_lt.mp h2))
  exact measure_mono_null hsub (measure_union_null (volume_nullCone4 _) (volume_pastNullCone4 _))

theorem volume_region :
    (volume : Measure Event4) D.region =
      ENNReal.ofReal (Real.pi * D.properTime ^ 4 / 24) := by
  have hsub : D.openRegion ⊆ D.region := fun z hz => ⟨le_of_lt hz.1, le_of_lt hz.2⟩
  rw [measure_eq_of_subset_diff_null hsub D.volume_region_diff, D.volume_openRegion]

theorem volume_real_region :
    (volume : Measure Event4).real D.region = Real.pi * D.properTime ^ 4 / 24 := by
  have hτ := D.properTime_pos
  rw [measureReal_def, D.volume_region, ENNReal.toReal_ofReal (by positivity)]

theorem volume_region_ne_zero : (volume : Measure Event4) D.region ≠ 0 := by
  rw [D.volume_region]
  have hτ := D.properTime_pos
  have hpi := Real.pi_pos
  exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

theorem volume_region_ne_top : (volume : Measure Event4) D.region ≠ ∞ := by
  rw [D.volume_region]
  exact ENNReal.ofReal_ne_top

def law : Measure Event4 :=
  ((volume : Measure Event4) D.region)⁻¹ • (volume : Measure Event4).restrict D.region

theorem law_eq_open :
    D.law = ((volume : Measure Event4) D.openRegion)⁻¹ •
      (volume : Measure Event4).restrict D.openRegion := by
  have hae : D.region =ᵐ[volume] D.openRegion := by
    have hsub : D.openRegion ⊆ D.region := fun z hz => ⟨le_of_lt hz.1, le_of_lt hz.2⟩
    rw [ae_eq_set]
    exact ⟨D.volume_region_diff, by rw [sdiff_eq_empty.mpr hsub, measure_empty]⟩
  rw [law, D.volume_region, D.volume_openRegion, Measure.restrict_congr_set hae]

def linearPart : Event4 ≃ₗ[ℝ] Event4 where
  toFun z := boost D.deltaT D.properTime D.deltaX (D.properTime • z)
  invFun z := D.properTime⁻¹ • boost D.deltaT D.properTime (-D.deltaX) z
  left_inv z := by
    dsimp only
    have hcomp := LinearMap.congr_fun
      (boost_neg_comp D.deltaT_pos D.properTime_pos D.norm_deltaX_sq) (D.properTime • z)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hcomp
    rw [hcomp, inv_smul_smul₀ D.properTime_pos.ne']
  right_inv z := by
    dsimp only
    rw [smul_inv_smul₀ D.properTime_pos.ne']
    have hneg : ‖-D.deltaX‖ ^ 2 = D.deltaT ^ 2 - D.properTime ^ 2 := by
      rw [norm_neg]; exact D.norm_deltaX_sq
    have hcomp := LinearMap.congr_fun (boost_neg_comp D.deltaT_pos D.properTime_pos hneg) z
    simp only [LinearMap.comp_apply, LinearMap.id_apply, neg_neg] at hcomp
    exact hcomp
  map_add' x y := by rw [smul_add, map_add]
  map_smul' c x := by rw [smul_comm, map_smul]; rfl

def fromUnit (z : Event4) : Event4 := D.past + D.linearPart z

@[fun_prop] theorem measurable_fromUnit : Measurable D.fromUnit :=
  measurable_const.add D.linearPart.toContinuousLinearEquiv.continuous.measurable

theorem linearPart_mem_futureCone_iff (z : Event4) :
    D.linearPart z ∈ futureCone ↔ z ∈ futureCone := by
  have hboost : ∀ w, boost D.deltaT D.properTime D.deltaX w ∈ futureCone ↔ w ∈ futureCone := by
    intro w
    refine ⟨fun hw => ?_, boost_mem_futureCone D.deltaT_pos D.properTime_pos D.norm_deltaX_sq⟩
    have h1 := boost_mem_futureCone (a := -D.deltaX) D.deltaT_pos D.properTime_pos
      (by rw [norm_neg]; exact D.norm_deltaX_sq) hw
    have h2 := LinearMap.congr_fun
      (boost_neg_comp D.deltaT_pos D.properTime_pos D.norm_deltaX_sq) w
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h2
    rwa [h2] at h1
  change boost D.deltaT D.properTime D.deltaX (D.properTime • z) ∈ futureCone ↔ z ∈ futureCone
  rw [hboost]
  simp only [futureCone, mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
    abs_of_pos D.properTime_pos, smul_eq_mul, mul_lt_mul_iff_right₀ D.properTime_pos]

theorem linearPart_mem_closedFutureCone_iff (z : Event4) :
    D.linearPart z ∈ closedFutureCone ↔ z ∈ closedFutureCone := by
  let e : Event4 ≃ₜ Event4 := D.linearPart.toContinuousLinearEquiv.toHomeomorph
  have hpre : e ⁻¹' futureCone = futureCone := by
    ext w
    exact D.linearPart_mem_futureCone_iff w
  have hcl : e ⁻¹' closedFutureCone = closedFutureCone := by
    rw [← closure_futureCone, e.preimage_closure, hpre]
  exact Set.ext_iff.mp hcl z

theorem fromUnit_chronological_iff (p q : Event4) :
    Chronological4 (D.fromUnit p) (D.fromUnit q) ↔ Chronological4 p q := by
  have hsub : D.fromUnit q - D.fromUnit p = D.linearPart (q - p) := by
    simp only [fromUnit, add_sub_add_left_eq_sub, map_sub]
  change D.fromUnit q - D.fromUnit p ∈ futureCone ↔ q - p ∈ futureCone
  rw [hsub, D.linearPart_mem_futureCone_iff]

theorem fromUnit_precedes_iff (p q : Event4) :
    Precedes4 (D.fromUnit p) (D.fromUnit q) ↔ Precedes4 p q := by
  have hsub : D.fromUnit q - D.fromUnit p = D.linearPart (q - p) := by
    simp only [fromUnit, add_sub_add_left_eq_sub, map_sub]
  change D.fromUnit q - D.fromUnit p ∈ closedFutureCone ↔ q - p ∈ closedFutureCone
  rw [hsub, D.linearPart_mem_closedFutureCone_iff]

theorem fromUnit_zero : D.fromUnit (0, 0) = D.past := by
  have h0 : ((0 : ℝ), (0 : Space3)) = (0 : Event4) := rfl
  rw [fromUnit, h0, map_zero, add_zero]

theorem fromUnit_one : D.fromUnit (1, 0) = D.future := by
  have hτ := D.properTime_pos.ne'
  have hlin : D.linearPart (1, 0) = (D.deltaT, D.deltaX) := by
    change boost D.deltaT D.properTime D.deltaX (D.properTime • (1, (0 : Space3))) = _
    rw [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero, boost_apply]
    refine Prod.ext ?_ ?_
    · simp only [inner_zero_right, add_zero]
      field_simp
    · simp only [inner_zero_right, zero_div, add_zero, zero_add, div_self hτ, one_smul]
  rw [fromUnit, hlin]
  refine Prod.ext ?_ ?_
  · simp [deltaT]
  · simp [deltaX]

end Diamond4

scoped instance diamond4_law_isProbabilityMeasure (D : Diamond4) : IsProbabilityMeasure D.law := by
  refine ⟨?_⟩
  rw [Diamond4.law, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel D.volume_region_ne_zero D.volume_region_ne_top]

def unitDiamond4 : Diamond4 := ⟨(0, 0), (1, 0), by simp [Chronological4]⟩

theorem unitDiamond4_openRegion : unitDiamond4.openRegion = tipDiamond ((1 : ℝ), (0 : Space3)) := by
  ext z
  simp [unitDiamond4, Diamond4.openRegion, openInterval, tipDiamond, futureCone]

theorem unitDiamond4_properTime : unitDiamond4.properTime = 1 := by
  simp [unitDiamond4, Diamond4.properTime, Diamond4.deltaT, Diamond4.deltaX]

def centeredDiamond4 (T : ℝ) (hT : 0 < T) : Diamond4 :=
  ⟨(-T / 2, 0), (T / 2, 0), by simp [Chronological4]; linarith⟩

theorem centeredDiamond4_region {T : ℝ} (hT : 0 < T) :
    (centeredDiamond4 T hT).region = diamond4D T := by
  ext z
  exact (mem_diamond4D_iff T z).symm

theorem centeredDiamond4_openRegion {T : ℝ} (hT : 0 < T) :
    (centeredDiamond4 T hT).openRegion = openDiamond4D T := by
  ext z
  exact (mem_openDiamond4D_iff T z).symm

theorem centeredDiamond4_properTime {T : ℝ} (hT : 0 < T) :
    (centeredDiamond4 T hT).properTime = T := by
  simp only [centeredDiamond4, Diamond4.properTime, Diamond4.deltaT, Diamond4.deltaX, sub_zero,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  rw [show T / 2 - -T / 2 = T by ring, Real.sqrt_sq hT.le]

def diamond4DLaw (T : ℝ) : Measure Event4 :=
  ((volume : Measure Event4) (diamond4D T))⁻¹ • (volume : Measure Event4).restrict (diamond4D T)

theorem centeredDiamond4_law {T : ℝ} (hT : 0 < T) :
    (centeredDiamond4 T hT).law = diamond4DLaw T := by
  rw [Diamond4.law, diamond4DLaw, centeredDiamond4_region hT]

theorem diamond4DLaw_isProbabilityMeasure {T : ℝ} (hT : 0 < T) :
    IsProbabilityMeasure (diamond4DLaw T) := by
  rw [← centeredDiamond4_law hT]
  infer_instance

theorem Diamond4.fromUnit_preimage_region (D : Diamond4) :
    D.fromUnit ⁻¹' D.region = unitDiamond4.region := by
  ext z
  change (Precedes4 D.past (D.fromUnit z) ∧ Precedes4 (D.fromUnit z) D.future) ↔
    (Precedes4 (0, 0) z ∧ Precedes4 z (1, 0))
  rw [← D.fromUnit_zero, ← D.fromUnit_one, D.fromUnit_precedes_iff, D.fromUnit_precedes_iff]

theorem Diamond4.fromUnit_measurePreserving (D : Diamond4) :
    MeasurePreserving D.fromUnit unitDiamond4.law D.law := by
  refine ⟨D.measurable_fromUnit, ?_⟩
  let k : ℝ≥0∞ := ENNReal.ofReal |(LinearMap.det D.linearPart.toLinearMap)⁻¹|
  let _ : Measure.IsAddHaarMeasure (volume : Measure Event4) := volume_event_isAddHaar
  have hlin : Measurable D.linearPart :=
    D.linearPart.toContinuousLinearEquiv.continuous.measurable
  have hl : Measure.map D.linearPart (volume : Measure Event4) = k • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume D.linearPart.isUnit_det'.ne_zero
  have hm : Measure.map D.fromUnit (volume : Measure Event4) = k • volume := by
    change Measure.map ((fun p : Event4 => D.past + p) ∘ D.linearPart) volume = _
    rw [← Measure.map_map (show Measurable (fun p : Event4 => D.past + p) by fun_prop) hlin,
      hl, Measure.map_smul, Measure.IsAddLeftInvariant.map_add_left_eq_self]
    fun_prop
  have hlaw : Measure.map D.fromUnit unitDiamond4.law =
      (((volume : Measure Event4) unitDiamond4.region)⁻¹ * k) •
        (volume : Measure Event4).restrict D.region := by
    rw [Diamond4.law, Measure.map_smul, ← D.fromUnit_preimage_region,
      ← Measure.restrict_map D.measurable_fromUnit D.measurableSet_region, hm,
      Measure.restrict_smul, smul_smul]
    exact D.measurable_fromUnit.aemeasurable
  have hc : (((volume : Measure Event4) unitDiamond4.region)⁻¹ * k) *
      (volume : Measure Event4) D.region = 1 := by
    have h := congrArg (fun μ : Measure Event4 => μ univ) hlaw
    rw [Measure.map_apply D.measurable_fromUnit MeasurableSet.univ, preimage_univ, measure_univ,
      smul_apply, Measure.restrict_apply_univ, smul_eq_mul] at h
    exact h.symm
  rw [hlaw, Diamond4.law, ENNReal.eq_inv_of_mul_eq_one_left hc]

private def slicePoly (r : ℝ) : ℝ :=
  1 / 5 - r + 4 / 3 * r ^ 2 - 16 / 15 * r ^ 5

private theorem time_slice_integral (r : ℝ) :
    ∫ t in r..(1 - r), ((1 - t) ^ 2 - r ^ 2) ^ 2 = slicePoly r := by
  have hexp : ∀ t : ℝ, ((1 - t) ^ 2 - r ^ 2) ^ 2 =
      ((((t ^ 4 + (-4) * t ^ 3) + (6 - 2 * r ^ 2) * t ^ 2) +
        (4 * r ^ 2 - 4) * t) + (1 - 2 * r ^ 2 + r ^ 4)) := fun t => by ring
  simp_rw [hexp]
  have hi : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume r (1 - r) :=
    fun f hf => hf.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    integral_pow, integral_pow, integral_pow, integral_id, smul_eq_mul]
  unfold slicePoly
  ring

private theorem radial_pair_integral :
    ∫ r in Ioi (0 : ℝ),
      r ^ 2 * (Iic (1 / 2 : ℝ)).indicator (fun s => Real.pi / 24 * slicePoly s) r =
      Real.pi / 46080 := by
  have hc : ∀ r ∈ Ioi (0 : ℝ),
      r ^ 2 * (Iic (1 / 2 : ℝ)).indicator (fun s => Real.pi / 24 * slicePoly s) r =
      (Iic (1 / 2 : ℝ)).indicator
        (fun r => Real.pi / 24 *
          (((1 / 5 * r ^ 2 + (-1) * r ^ 3) + 4 / 3 * r ^ 4) + (-16 / 15) * r ^ 7)) r := by
    intro r _
    by_cases h : r ≤ 1 / 2
    · rw [indicator_of_mem (show r ∈ Iic (1 / 2 : ℝ) from h),
        indicator_of_mem (show r ∈ Iic (1 / 2 : ℝ) from h)]
      unfold slicePoly
      ring
    · rw [indicator_of_notMem (show r ∉ Iic (1 / 2 : ℝ) from h),
        indicator_of_notMem (show r ∉ Iic (1 / 2 : ℝ) from h), mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hc, setIntegral_indicator measurableSet_Iic,
    Ioi_inter_Iic, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
    intervalIntegral.integral_const_mul]
  have hi : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume (0 : ℝ) (1 / 2) :=
    fun f hf => hf.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow, integral_pow, integral_pow]
  norm_num
  ring

private theorem unit_pair_slice {x : Event4} (hx : x ∈ tipDiamond ((1 : ℝ), (0 : Space3))) :
    Prod.mk x ⁻¹'
      {p : Event4 × Event4 | p.1 ∈ tipDiamond ((1 : ℝ), (0 : Space3)) ∧
        p.2 ∈ tipDiamond ((1 : ℝ), (0 : Space3)) ∧ Chronological4 p.1 p.2} =
      openInterval x (1, 0) := by
  have hx1 : ‖x.2‖ < x.1 := hx.1
  have hx2 : ‖x.2‖ < 1 - x.1 := by simpa [tipDiamond, futureCone] using hx.2
  ext y
  simp only [tipDiamond, futureCone, openInterval, Chronological4, mem_preimage, mem_ofPred_eq,
    Prod.fst_sub, Prod.snd_sub, zero_sub, norm_neg]
  constructor
  · rintro ⟨_, ⟨_, hy2⟩, hxy⟩
    exact ⟨hxy, hy2⟩
  · rintro ⟨hxy, hy2⟩
    have hy1 : ‖y.2‖ < y.1 := by
      calc
        ‖y.2‖ = ‖(y.2 - x.2) + x.2‖ := by abel_nf
        _ ≤ ‖y.2 - x.2‖ + ‖x.2‖ := norm_add_le _ _
        _ < (y.1 - x.1) + x.1 := add_lt_add hxy hx1
        _ = y.1 := by ring
    exact ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hxy⟩

private theorem unit_pair_volume :
    (volume : Measure (Event4 × Event4))
      {p | p.1 ∈ tipDiamond ((1 : ℝ), (0 : Space3)) ∧
        p.2 ∈ tipDiamond ((1 : ℝ), (0 : Space3)) ∧ Chronological4 p.1 p.2} =
      ENNReal.ofReal (Real.pi ^ 2 / 11520) := by
  let U : Set Event4 := tipDiamond ((1 : ℝ), (0 : Space3))
  let P : Set (Event4 × Event4) := {p | p.1 ∈ U ∧ p.2 ∈ U ∧ Chronological4 p.1 p.2}
  have hU : MeasurableSet U := (isOpen_tipDiamond _).measurableSet
  have hP : MeasurableSet P := by
    have h1 : MeasurableSet {p : Event4 × Event4 | p.1 ∈ U} := hU.preimage measurable_fst
    have h2 : MeasurableSet {p : Event4 × Event4 | p.2 ∈ U} := hU.preimage measurable_snd
    have h3 : MeasurableSet {p : Event4 × Event4 | Chronological4 p.1 p.2} :=
      measurableSet_lt (by fun_prop) (by fun_prop)
    exact h1.inter (h2.inter h3)
  let F : Event4 → ℝ := fun x => Real.pi / 24 * ((1 - x.1) ^ 2 - ‖x.2‖ ^ 2) ^ 2
  have hslice : ∀ x : Event4,
      (volume : Measure Event4) (Prod.mk x ⁻¹' P) = ENNReal.ofReal (U.indicator F x) := by
    intro x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      have hset : Prod.mk x ⁻¹' P = openInterval x ((1 : ℝ), (0 : Space3)) := unit_pair_slice hx
      have hx_tip : ‖((1 : ℝ), (0 : Space3)).2 - x.2‖ < ((1 : ℝ), (0 : Space3)).1 - x.1 := by
        simpa [U, tipDiamond, futureCone] using hx.2
      rw [hset, volume_openInterval hx_tip]
      simp only [F, zero_sub, norm_neg]
    · rw [indicator_of_notMem hx, ENNReal.ofReal_zero]
      have hset : Prod.mk x ⁻¹' P = ∅ := by
        ext y
        simp [P, hx]
      rw [hset, measure_empty]
  have hF_int : Integrable (U.indicator F) (volume : Measure Event4) := by
    have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Space3) 1) :=
      isCompact_Icc.prod (isCompact_closedBall _ _)
    have hsub : U ⊆ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Space3) 1 := by
      intro z hz
      have h1 : ‖z.2‖ < z.1 := hz.1
      have h2 : ‖z.2‖ < 1 - z.1 := by simpa [U, tipDiamond, futureCone] using hz.2
      have h0 : 0 ≤ ‖z.2‖ := norm_nonneg _
      exact ⟨⟨by linarith, by linarith⟩, mem_closedBall_zero_iff.mpr (by linarith)⟩
    have hcont : Continuous F := by unfold F; fun_prop
    exact ((hcont.continuousOn.integrableOn_compact hK).mono_set hsub).integrable_indicator hU
  have hF_nn : 0 ≤ᵐ[(volume : Measure Event4)] U.indicator F := by
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      dsimp only [F]
      positivity
    · rw [indicator_of_notMem hx]
      exact le_rfl
  change (volume : Measure (Event4 × Event4)) P = ENNReal.ofReal (Real.pi ^ 2 / 11520)
  rw [Measure.volume_eq_prod, Measure.prod_apply hP]
  simp_rw [hslice]
  rw [← ofReal_integral_eq_lintegral_ofReal hF_int hF_nn]
  congr 1
  have hprod : ∫ x : Event4, U.indicator F x =
      ∫ y : Space3, ∫ t : ℝ, U.indicator F (t, y) := by
    rw [Measure.volume_eq_prod]
    exact integral_prod_symm (U.indicator F) (by rw [← Measure.volume_eq_prod]; exact hF_int)
  rw [hprod]
  let g : Space3 → ℝ :=
    fun y => (Iic (1 / 2 : ℝ)).indicator (fun s => Real.pi / 24 * slicePoly s) ‖y‖
  have hinner : ∀ y : Space3, (∫ t : ℝ, U.indicator F (t, y)) = g y := by
    intro y
    have hset : (fun t : ℝ => (t, y)) ⁻¹' U = Ioo ‖y‖ (1 - ‖y‖) := by
      ext t
      simp only [U, tipDiamond, futureCone, mem_preimage, mem_ofPred_eq, Prod.fst_sub, Prod.snd_sub,
        zero_sub, norm_neg, mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hind : (fun t : ℝ => U.indicator F (t, y)) =
        (Ioo ‖y‖ (1 - ‖y‖)).indicator (fun t => F (t, y)) := by
      funext t
      by_cases ht : t ∈ Ioo ‖y‖ (1 - ‖y‖)
      · have hmem : (t, y) ∈ U := by rwa [← hset] at ht
        rw [indicator_of_mem hmem, indicator_of_mem ht]
      · have hmem : (t, y) ∉ U := by rwa [← hset] at ht
        rw [indicator_of_notMem hmem, indicator_of_notMem ht]
    rw [hind, integral_indicator measurableSet_Ioo]
    by_cases hy : ‖y‖ ≤ 1 / 2
    · rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith : ‖y‖ ≤ 1 - ‖y‖)]
      dsimp only [F, g]
      rw [intervalIntegral.integral_const_mul, time_slice_integral,
        indicator_of_mem (show ‖y‖ ∈ Iic (1 / 2 : ℝ) from hy)]
    · have hempty : Ioo ‖y‖ (1 - ‖y‖) = ∅ := Ioo_eq_empty (by linarith [not_le.mp hy])
      rw [hempty, setIntegral_empty]
      dsimp only [g]
      rw [indicator_of_notMem (show ‖y‖ ∉ Iic (1 / 2 : ℝ) from hy)]
  simp_rw [hinner]
  have hg_int : Integrable g (volume : Measure Space3) := by
    have hcont : Continuous (fun y : Space3 => Real.pi / 24 * slicePoly ‖y‖) := by
      unfold slicePoly; fun_prop
    have heq : g = (closedBall (0 : Space3) (1 / 2)).indicator
        (fun y => Real.pi / 24 * slicePoly ‖y‖) := by
      funext y
      by_cases hy : ‖y‖ ≤ 1 / 2
      · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hy)]
        dsimp only [g]
        rw [indicator_of_mem (show ‖y‖ ∈ Iic (1 / 2 : ℝ) from hy)]
      · rw [indicator_of_notMem (fun h => hy (mem_closedBall_zero_iff.mp h))]
        dsimp only [g]
        rw [indicator_of_notMem (show ‖y‖ ∉ Iic (1 / 2 : ℝ) from hy)]
    rw [heq]
    exact (hcont.continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).integrable_indicator measurableSet_closedBall
  rw [integral_polar hg_int]
  have hrad : ∀ ω : Sphere2,
      ∫ r in Ioi (0 : ℝ), r ^ 2 * g (r • (ω : Space3)) = Real.pi / 46080 := by
    intro ω
    rw [← radial_pair_integral]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    simp only [g, norm_smul_sphere, abs_of_pos (show 0 < r from hr)]
  simp_rw [hrad]
  rw [integral_const, sphereMeasure_real_univ, smul_eq_mul]
  ring

theorem unitDiamond4_law_chronological :
    (unitDiamond4.law.prod unitDiamond4.law) {p | Chronological4 p.1 p.2} = 1 / 20 := by
  let U : Set Event4 := tipDiamond ((1 : ℝ), (0 : Space3))
  have hU : MeasurableSet U := (isOpen_tipDiamond _).measurableSet
  have hC : MeasurableSet {p : Event4 × Event4 | Chronological4 p.1 p.2} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have hvolU : (volume : Measure Event4) U = ENNReal.ofReal (Real.pi / 24) := by
    simpa [U] using volume_static_diamond (one_pos : (0 : ℝ) < 1)
  rw [unitDiamond4.law_eq_open, unitDiamond4_openRegion]
  change ((((volume : Measure Event4) U)⁻¹ • (volume : Measure Event4).restrict U).prod
    (((volume : Measure Event4) U)⁻¹ • (volume : Measure Event4).restrict U))
      {p | Chronological4 p.1 p.2} = 1 / 20
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, Measure.prod_restrict,
    smul_apply, Measure.restrict_apply hC, smul_eq_mul, ← Measure.volume_eq_prod]
  have hset : {p : Event4 × Event4 | Chronological4 p.1 p.2} ∩ U ×ˢ U =
      {p | p.1 ∈ U ∧ p.2 ∈ U ∧ Chronological4 p.1 p.2} := by
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq, mem_prod]
    tauto
  rw [hset, unit_pair_volume, hvolU]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi24 : 0 < Real.pi / 24 := by positivity
  rw [← ENNReal.ofReal_inv_of_pos hpi24, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  have hcalc : (Real.pi / 24)⁻¹ * (Real.pi / 24)⁻¹ * (Real.pi ^ 2 / 11520) = 1 / 20 := by
    field_simp
    ring
  rw [hcalc, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 20), ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat]

namespace Diamond4
variable (D : Diamond4)

theorem law_nullBoundary_zero :
    (D.law.prod D.law) {p | ‖p.2.2 - p.1.2‖ = p.2.1 - p.1.1} = 0 := by
  have hm : MeasurableSet {p : Event4 × Event4 | ‖p.2.2 - p.1.2‖ = p.2.1 - p.1.1} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  apply Measure.measure_prod_null_of_ae_null hm
  refine Filter.Eventually.of_forall fun x => ?_
  change D.law (Prod.mk x ⁻¹' {p : Event4 × Event4 | ‖p.2.2 - p.1.2‖ = p.2.1 - p.1.1}) = 0
  have hset : Prod.mk x ⁻¹' {p : Event4 × Event4 | ‖p.2.2 - p.1.2‖ = p.2.1 - p.1.1} =
      nullCone4 x := rfl
  rw [hset, Diamond4.law, smul_apply, Measure.restrict_apply (measurableSet_nullCone4 x),
    measure_mono_null inter_subset_left (volume_nullCone4 x), smul_zero]

theorem law_chronological :
    (D.law.prod D.law) {p | Chronological4 p.1 p.2} = 1 / 20 := by
  have hm : MeasurableSet {p : Event4 × Event4 | Chronological4 p.1 p.2} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  rw [← D.fromUnit_measurePreserving.map_eq,
    Measure.map_prod_map _ _ D.measurable_fromUnit D.measurable_fromUnit,
    Measure.map_apply (D.measurable_fromUnit.prodMap D.measurable_fromUnit) hm]
  have hpre : Prod.map D.fromUnit D.fromUnit ⁻¹' {p : Event4 × Event4 | Chronological4 p.1 p.2} =
      {p : Event4 × Event4 | Chronological4 p.1 p.2} := by
    ext p
    exact D.fromUnit_chronological_iff p.1 p.2
  rw [hpre]
  exact unitDiamond4_law_chronological

theorem law_precedes :
    (D.law.prod D.law) {p | Precedes4 p.1 p.2} = 1 / 20 := by
  have hsub : {p : Event4 × Event4 | Chronological4 p.1 p.2} ⊆
      {p : Event4 × Event4 | Precedes4 p.1 p.2} :=
    fun p (hp : Chronological4 p.1 p.2) => le_of_lt hp
  have hdiff : {p : Event4 × Event4 | Precedes4 p.1 p.2} \
      {p : Event4 × Event4 | Chronological4 p.1 p.2} =
      {p : Event4 × Event4 | ‖p.2.2 - p.1.2‖ = p.2.1 - p.1.1} := by
    ext p
    simp only [Set.mem_sdiff, mem_ofPred_eq, Precedes4, Chronological4, not_lt]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨le_of_eq h, ge_of_eq h⟩⟩
  rw [measure_eq_of_subset_diff_null hsub (by rw [hdiff]; exact D.law_nullBoundary_zero),
    D.law_chronological]

theorem law_chronological_comparable :
    (D.law.prod D.law) {p | Chronological4 p.1 p.2 ∨ Chronological4 p.2 p.1} = 1 / 10 := by
  let F : Set (Event4 × Event4) := {p | Chronological4 p.1 p.2}
  have hF : MeasurableSet F := measurableSet_lt (by fun_prop) (by fun_prop)
  have hdisj : Disjoint F (Prod.swap ⁻¹' F) := by
    rw [Set.disjoint_left]
    intro p hp hq
    exact chronological4_asymm hp hq
  have hu : {p : Event4 × Event4 | Chronological4 p.1 p.2 ∨ Chronological4 p.2 p.1} =
      F ∪ Prod.swap ⁻¹' F := rfl
  have hswap : (D.law.prod D.law) (Prod.swap ⁻¹' F) = (D.law.prod D.law) F :=
    (Measure.measurePreserving_swap (μ := D.law) (ν := D.law)).measure_preimage hF.nullMeasurableSet
  rw [hu, measure_union hdisj (measurable_swap hF), hswap, D.law_chronological]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

theorem law_comparable :
    (D.law.prod D.law) {p | Precedes4 p.1 p.2 ∨ Precedes4 p.2 p.1} = 1 / 10 := by
  let B : Set (Event4 × Event4) := {p | ‖p.2.2 - p.1.2‖ = p.2.1 - p.1.1}
  have hB : MeasurableSet B := measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have hBswap : (D.law.prod D.law) (Prod.swap ⁻¹' B) = 0 := by
    rw [(Measure.measurePreserving_swap (μ := D.law) (ν := D.law)).measure_preimage
      hB.nullMeasurableSet]
    exact D.law_nullBoundary_zero
  have hsub : {p : Event4 × Event4 | Chronological4 p.1 p.2 ∨ Chronological4 p.2 p.1} ⊆
      {p : Event4 × Event4 | Precedes4 p.1 p.2 ∨ Precedes4 p.2 p.1} :=
    fun p hp => hp.imp le_of_lt le_of_lt
  have hdiff : {p : Event4 × Event4 | Precedes4 p.1 p.2 ∨ Precedes4 p.2 p.1} \
      {p : Event4 × Event4 | Chronological4 p.1 p.2 ∨ Chronological4 p.2 p.1} ⊆
      B ∪ Prod.swap ⁻¹' B := by
    intro p ⟨h1, h2⟩
    simp only [mem_ofPred_eq, not_or, Chronological4, not_lt] at h2
    rcases h1 with h1 | h1
    · exact Or.inl (le_antisymm h1 h2.1)
    · exact Or.inr (le_antisymm h1 h2.2)
  have hzero : (D.law.prod D.law)
      ({p : Event4 × Event4 | Precedes4 p.1 p.2 ∨ Precedes4 p.2 p.1} \
        {p : Event4 × Event4 | Chronological4 p.1 p.2 ∨ Chronological4 p.2 p.1}) = 0 :=
    measure_mono_null hdiff (measure_union_null D.law_nullBoundary_zero hBswap)
  rw [measure_eq_of_subset_diff_null hsub hzero, D.law_chronological_comparable]

def iidLaw (n : ℕ) : Measure (Fin n → Event4) := Measure.pi (fun _ => D.law)

theorem pair_preserving {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    MeasurePreserving (fun ω : Fin n → Event4 => (ω i, ω j)) (D.iidLaw n) (D.law.prod D.law) := by
  have hi := ProbabilityTheory.iIndepFun_pi
    (μ := fun _ : Fin n => D.law) (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have hp := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).mp
      (hi.indepFun hij)
  refine ⟨by fun_prop, ?_⟩
  change (Measure.pi (fun _ : Fin n => D.law)).map (fun ω => (ω i, ω j)) = D.law.prod D.law
  simpa only [(measurePreserving_eval (fun _ : Fin n => D.law) i).map_eq,
    (measurePreserving_eval (fun _ : Fin n => D.law) j).map_eq] using! hp

end Diamond4

scoped instance diamond4_iidLaw_isProbabilityMeasure (D : Diamond4) (n : ℕ) :
    IsProbabilityMeasure (D.iidLaw n) := by
  unfold Diamond4.iidLaw; infer_instance

theorem diamond4D_chronological_probability {T : ℝ} (hT : 0 < T) :
    (diamond4DLaw T |>.prod (diamond4DLaw T)) {p | Chronological4 p.1 p.2} = 1 / 20 := by
  rw [← centeredDiamond4_law hT]
  exact (centeredDiamond4 T hT).law_chronological

theorem diamond4D_precedes_probability {T : ℝ} (hT : 0 < T) :
    (diamond4DLaw T |>.prod (diamond4DLaw T)) {p | Precedes4 p.1 p.2} = 1 / 20 := by
  rw [← centeredDiamond4_law hT]
  exact (centeredDiamond4 T hT).law_precedes

theorem diamond4D_chronological_comparable_probability {T : ℝ} (hT : 0 < T) :
    (diamond4DLaw T |>.prod (diamond4DLaw T))
      {p | Chronological4 p.1 p.2 ∨ Chronological4 p.2 p.1} = 1 / 10 := by
  rw [← centeredDiamond4_law hT]
  exact (centeredDiamond4 T hT).law_chronological_comparable

theorem diamond4D_comparable_probability {T : ℝ} (hT : 0 < T) :
    (diamond4DLaw T |>.prod (diamond4DLaw T))
      {p | Precedes4 p.1 p.2 ∨ Precedes4 p.2 p.1} = 1 / 10 := by
  rw [← centeredDiamond4_law hT]
  exact (centeredDiamond4 T hT).law_comparable

theorem diamond4D_chronological_probability_eq_gamma_ratio {T : ℝ} (hT : 0 < T) :
    ((diamond4DLaw T).prod (diamond4DLaw T)).real {p | Chronological4 p.1 p.2} =
      MyrheimMeyerGammaRatio.ratio 4 := by
  rw [measureReal_def, diamond4D_chronological_probability hT, MyrheimMeyerGammaRatio.ratio_four]
  norm_num

def pairScore4 {n : ℕ} (ij : Fin n × Fin n) (ω : Fin n → Event4) : ℝ :=
  {x : Fin n → Event4 | Precedes4 (x ij.1) (x ij.2)}.indicator (fun _ => 1) ω

@[fun_prop] theorem measurable_pairScore4 {n : ℕ} (ij : Fin n × Fin n) :
    Measurable (pairScore4 ij) := by
  apply measurable_const.indicator
  exact measurableSet_le (by fun_prop) (by fun_prop)

theorem pairScore4_bounds {n : ℕ} (ij : Fin n × Fin n) (ω : Fin n → Event4) :
    0 ≤ pairScore4 ij ω ∧ pairScore4 ij ω ≤ 1 := by
  classical
  simp only [pairScore4, Set.indicator_apply]
  split_ifs <;> norm_num

theorem pairScore4_memLp (D : Diamond4) {n : ℕ} (ij : Fin n × Fin n) :
    MemLp (pairScore4 ij) 2 (D.iidLaw n) := by
  apply MemLp.of_bound (measurable_pairScore4 ij).aestronglyMeasurable 1
  exact ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (pairScore4_bounds ij ω).1]
    exact (pairScore4_bounds ij ω).2

theorem pairScore4_integrable (D : Diamond4) {n : ℕ} (ij : Fin n × Fin n) :
    Integrable (pairScore4 ij) (D.iidLaw n) :=
  (pairScore4_memLp D ij).integrable one_le_two

theorem expected_pairScore4 (D : Diamond4) {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (∫ ω, pairScore4 (i, j) ω ∂D.iidLaw n) = 1 / 20 := by
  have hP : MeasurableSet {p : Event4 × Event4 | Precedes4 p.1 p.2} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have heq : pairScore4 (i, j) =
      ((fun ω : Fin n → Event4 => (ω i, ω j)) ⁻¹' {p | Precedes4 p.1 p.2}).indicator
        (fun _ => (1 : ℝ)) := rfl
  rw [heq, integral_indicator_const _ ((by fun_prop : Measurable
    (fun ω : Fin n → Event4 => (ω i, ω j))) hP)]
  have hp := (D.pair_preserving i j hij).measure_preimage hP.nullMeasurableSet
  rw [measureReal_def, hp, D.law_precedes]
  norm_num

def causalCount4 {n : ℕ} (ω : Fin n → Event4) : ℝ :=
  ∑ ij ∈ (Finset.univ : Finset (Fin n)).offDiag, pairScore4 ij ω

def directedFraction4 {n : ℕ} (ω : Fin n → Event4) : ℝ :=
  (1 / ((n : ℝ) * ((n : ℝ) - 1))) * causalCount4 ω

def causalFraction4 {n : ℕ} (ω : Fin n → Event4) : ℝ :=
  (2 / ((n : ℝ) * ((n : ℝ) - 1))) * causalCount4 ω

def normalizedCount4 {n : ℕ} (ω : Fin n → Event4) : ℝ :=
  causalCount4 ω / (n : ℝ) ^ 2

theorem causalFraction4_eq_two_mul_directedFraction4 {n : ℕ} (ω : Fin n → Event4) :
    causalFraction4 ω = 2 * directedFraction4 ω := by
  unfold causalFraction4 directedFraction4
  ring

@[fun_prop] theorem measurable_causalCount4 (n : ℕ) : Measurable (@causalCount4 n) :=
  Finset.measurable_sum _ fun ij _ => measurable_pairScore4 ij

@[fun_prop] theorem measurable_directedFraction4 (n : ℕ) : Measurable (@directedFraction4 n) :=
  measurable_const.mul (measurable_causalCount4 n)

@[fun_prop] theorem measurable_causalFraction4 (n : ℕ) : Measurable (@causalFraction4 n) :=
  measurable_const.mul (measurable_causalCount4 n)

theorem causalCount4_nonneg {n : ℕ} (ω : Fin n → Event4) : 0 ≤ causalCount4 ω :=
  Finset.sum_nonneg fun ij _ => (pairScore4_bounds ij ω).1

theorem causalCount4_memLp (D : Diamond4) (n : ℕ) :
    MemLp (@causalCount4 n) 2 (D.iidLaw n) :=
  memLp_finsetSum _ fun ij _ => pairScore4_memLp D ij

theorem directedFraction4_memLp (D : Diamond4) (n : ℕ) :
    MemLp (@directedFraction4 n) 2 (D.iidLaw n) :=
  (causalCount4_memLp D n).const_mul _

theorem causalFraction4_memLp (D : Diamond4) (n : ℕ) :
    MemLp (@causalFraction4 n) 2 (D.iidLaw n) :=
  (causalCount4_memLp D n).const_mul _

theorem expected_causalCount4 (D : Diamond4) (n : ℕ) :
    (∫ ω, causalCount4 ω ∂D.iidLaw n) = (n : ℝ) * ((n : ℝ) - 1) / 20 := by
  unfold causalCount4
  rw [integral_finsetSum _ fun ij _ => pairScore4_integrable D ij]
  have hh : ∀ ij ∈ (Finset.univ : Finset (Fin n)).offDiag,
      (∫ ω, pairScore4 ij ω ∂D.iidLaw n) = (1 : ℝ) / 20 := fun ij hij =>
    expected_pairScore4 D (Finset.mem_offDiag.mp hij).2.2
  rw [Finset.sum_congr rfl hh, Finset.sum_const, Finset.offDiag_card]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : n ≤ n * n := by nlinarith
  rw [Nat.cast_sub hn, Nat.cast_mul]
  ring

theorem expected_directedFraction4 (D : Diamond4) (n : ℕ) (hn : 2 ≤ n) :
    (∫ ω, directedFraction4 ω ∂D.iidLaw n) = 1 / 20 := by
  unfold directedFraction4
  rw [integral_const_mul, expected_causalCount4]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp [h0, h1]

theorem expected_causalFraction4 (D : Diamond4) (n : ℕ) (hn : 2 ≤ n) :
    (∫ ω, causalFraction4 ω ∂D.iidLaw n) = 1 / 10 := by
  unfold causalFraction4
  rw [integral_const_mul, expected_causalCount4]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp [h0, h1]
  ring

theorem expected_normalizedCount4 (D : Diamond4) (n : ℕ) (hn : 2 ≤ n) :
    (∫ ω, normalizedCount4 ω ∂D.iidLaw n) = ((n : ℝ) - 1) / (20 * (n : ℝ)) := by
  unfold normalizedCount4
  rw [integral_div, expected_causalCount4]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by linarith
  field_simp [h0]

theorem pairScore4_independent (D : Diamond4) {n : ℕ} (ij kl : Fin n × Fin n)
    (h11 : ij.1 ≠ kl.1) (h12 : ij.1 ≠ kl.2)
    (h21 : ij.2 ≠ kl.1) (h22 : ij.2 ≠ kl.2) :
    IndepFun (pairScore4 ij) (pairScore4 kl) (D.iidLaw n) := by
  have h : iIndepFun (fun i : Fin n => fun ω : Fin n → Event4 => ω i) (D.iidLaw n) :=
    iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have hp := h.indepFun_prodMk_prodMk (fun i => measurable_pi_apply i)
    ij.1 ij.2 kl.1 kl.2 h11 h12 h21 h22
  let f : Event4 × Event4 → ℝ := {p | Precedes4 p.1 p.2}.indicator (fun _ => 1)
  have hf : Measurable f :=
    measurable_const.indicator (measurableSet_le (by fun_prop) (by fun_prop))
  exact hp.comp hf hf

theorem pairScore4_covariance_eq_zero (D : Diamond4) {n : ℕ} (ij kl : Fin n × Fin n)
    (h11 : ij.1 ≠ kl.1) (h12 : ij.1 ≠ kl.2)
    (h21 : ij.2 ≠ kl.1) (h22 : ij.2 ≠ kl.2) :
    cov[pairScore4 ij, pairScore4 kl; D.iidLaw n] = 0 :=
  (pairScore4_independent D ij kl h11 h12 h21 h22).covariance_eq_zero
    (pairScore4_memLp D ij) (pairScore4_memLp D kl)

theorem pairScore4_covariance_le_twentieth (D : Diamond4) {n : ℕ}
    (ij kl : Fin n × Fin n) (hij : ij.1 ≠ ij.2) :
    cov[pairScore4 ij, pairScore4 kl; D.iidLaw n] ≤ 1 / 20 := by
  rw [covariance_eq_sub (pairScore4_memLp D ij) (pairScore4_memLp D kl)]
  have hi : 0 ≤ ∫ ω, pairScore4 ij ω ∂D.iidLaw n :=
    integral_nonneg fun ω => (pairScore4_bounds ij ω).1
  have hj : 0 ≤ ∫ ω, pairScore4 kl ω ∂D.iidLaw n :=
    integral_nonneg fun ω => (pairScore4_bounds kl ω).1
  have hm : (∫ ω, pairScore4 ij ω * pairScore4 kl ω ∂D.iidLaw n) ≤ 1 / 20 := by
    calc
      _ ≤ ∫ ω, pairScore4 ij ω ∂D.iidLaw n := by
        apply integral_mono ((pairScore4_memLp D ij).integrable_mul (pairScore4_memLp D kl))
          (pairScore4_integrable D ij)
        intro ω
        have ha := pairScore4_bounds ij ω
        have hb := pairScore4_bounds kl ω
        calc
          pairScore4 ij ω * pairScore4 kl ω ≤ pairScore4 ij ω * 1 :=
            mul_le_mul_of_nonneg_left hb.2 ha.1
          _ = pairScore4 ij ω := mul_one _
      _ = 1 / 20 := expected_pairScore4 D hij
  change (∫ ω, pairScore4 ij ω * pairScore4 kl ω ∂D.iidLaw n) - _ ≤ _
  nlinarith [mul_nonneg hi hj]

private def overlapBound4 {n : ℕ} (ij kl : Fin n × Fin n) : ℝ :=
  (1 / 20) * ((if ij.1 = kl.1 then 1 else 0) + (if ij.1 = kl.2 then 1 else 0) +
    (if ij.2 = kl.1 then 1 else 0) + (if ij.2 = kl.2 then 1 else 0))

private theorem overlapBound4_nonneg {n : ℕ} (ij kl : Fin n × Fin n) :
    0 ≤ overlapBound4 ij kl := by
  unfold overlapBound4
  positivity

private theorem pairScore4_covariance_le_overlap (D : Diamond4) {n : ℕ}
    (ij kl : Fin n × Fin n) (hij : ij.1 ≠ ij.2) :
    cov[pairScore4 ij, pairScore4 kl; D.iidLaw n] ≤ overlapBound4 ij kl := by
  by_cases h11 : ij.1 = kl.1
  · exact (pairScore4_covariance_le_twentieth D ij kl hij).trans (by
      unfold overlapBound4; split_ifs <;> norm_num at *)
  by_cases h12 : ij.1 = kl.2
  · exact (pairScore4_covariance_le_twentieth D ij kl hij).trans (by
      unfold overlapBound4; split_ifs <;> norm_num at *)
  by_cases h21 : ij.2 = kl.1
  · exact (pairScore4_covariance_le_twentieth D ij kl hij).trans (by
      unfold overlapBound4; split_ifs <;> norm_num at *)
  by_cases h22 : ij.2 = kl.2
  · exact (pairScore4_covariance_le_twentieth D ij kl hij).trans (by
      unfold overlapBound4; split_ifs; norm_num at *)
  rw [pairScore4_covariance_eq_zero D ij kl h11 h12 h21 h22]
  exact overlapBound4_nonneg ij kl

private theorem sum_overlapBound4 {n : ℕ} (ij : Fin n × Fin n) :
    (∑ kl : Fin n × Fin n, overlapBound4 ij kl) = (n : ℝ) / 5 := by
  rw [Fintype.sum_prod_type]
  simp only [overlapBound4, ← Finset.mul_sum, Finset.sum_add_distrib]
  simp [apply_ite]
  ring

theorem causalCount4_variance_bound (D : Diamond4) (n : ℕ) :
    Var[@causalCount4 n; D.iidLaw n] ≤ (n : ℝ) ^ 2 * ((n : ℝ) - 1) / 5 := by
  change Var[fun ω => ∑ ij ∈ (Finset.univ : Finset (Fin n)).offDiag,
    pairScore4 ij ω; D.iidLaw n] ≤ _
  rw [variance_fun_sum' fun ij _ => pairScore4_memLp D ij]
  calc
    _ ≤ ∑ _ij ∈ (Finset.univ : Finset (Fin n)).offDiag, (n : ℝ) / 5 := by
      apply Finset.sum_le_sum
      intro ij hij
      calc
        _ ≤ ∑ kl ∈ (Finset.univ : Finset (Fin n)).offDiag, overlapBound4 ij kl :=
          Finset.sum_le_sum fun kl _ =>
            pairScore4_covariance_le_overlap D ij kl (Finset.mem_offDiag.mp hij).2.2
        _ ≤ ∑ kl : Fin n × Fin n, overlapBound4 ij kl :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun kl _ _ => overlapBound4_nonneg ij kl
        _ = (n : ℝ) / 5 := sum_overlapBound4 ij
    _ = (n : ℝ) ^ 2 * ((n : ℝ) - 1) / 5 := by
      rw [Finset.sum_const, Finset.offDiag_card]
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn : n ≤ n * n := by nlinarith
      rw [Nat.cast_sub hn, Nat.cast_mul]
      ring

theorem directedFraction4_variance_bound (D : Diamond4) (n : ℕ) (hn : 2 ≤ n) :
    Var[@directedFraction4 n; D.iidLaw n] ≤ 2 / (5 * (n : ℝ)) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  change Var[fun ω => (1 / ((n : ℝ) * ((n : ℝ) - 1))) * causalCount4 ω; D.iidLaw n] ≤ _
  rw [variance_const_mul]
  calc
    _ ≤ (1 / ((n : ℝ) * ((n : ℝ) - 1))) ^ 2 * ((n : ℝ) ^ 2 * ((n : ℝ) - 1) / 5) :=
      mul_le_mul_of_nonneg_left (causalCount4_variance_bound D n) (sq_nonneg _)
    _ ≤ 2 / (5 * (n : ℝ)) := by
      field_simp
      nlinarith

theorem causalFraction4_variance_bound (D : Diamond4) (n : ℕ) (hn : 2 ≤ n) :
    Var[@causalFraction4 n; D.iidLaw n] ≤ 8 / (5 * (n : ℝ)) := by
  have hfn : (@causalFraction4 n) = fun ω => (2 : ℝ) * directedFraction4 ω := by
    funext ω
    exact causalFraction4_eq_two_mul_directedFraction4 ω
  rw [hfn, variance_const_mul]
  have h := directedFraction4_variance_bound D n hn
  calc
    (2 : ℝ) ^ 2 * Var[@directedFraction4 n; D.iidLaw n] ≤ 4 * (2 / (5 * (n : ℝ))) := by
      nlinarith
    _ = 8 / (5 * (n : ℝ)) := by ring

theorem directedFraction4_deviation_bound (D : Diamond4) (n : ℕ) (hn : 2 ≤ n)
    (ε : ℝ) (hε : 0 < ε) :
    (D.iidLaw n).real {ω | ε ≤ |directedFraction4 ω - 1 / 20|} ≤
      (2 / (5 * (n : ℝ))) / ε ^ 2 := by
  have hc := meas_ge_le_variance_div_sq (directedFraction4_memLp D n) hε
  rw [expected_directedFraction4 D n hn] at hc
  calc
    _ ≤ (ENNReal.ofReal (Var[@directedFraction4 n; D.iidLaw n] / ε ^ 2)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hc
    _ = Var[@directedFraction4 n; D.iidLaw n] / ε ^ 2 :=
      ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
    _ ≤ _ := div_le_div_of_nonneg_right (directedFraction4_variance_bound D n hn) (sq_nonneg _)

theorem causalFraction4_deviation_bound (D : Diamond4) (n : ℕ) (hn : 2 ≤ n)
    (ε : ℝ) (hε : 0 < ε) :
    (D.iidLaw n).real {ω | ε ≤ |causalFraction4 ω - 1 / 10|} ≤
      (8 / (5 * (n : ℝ))) / ε ^ 2 := by
  have hc := meas_ge_le_variance_div_sq (causalFraction4_memLp D n) hε
  rw [expected_causalFraction4 D n hn] at hc
  calc
    _ ≤ (ENNReal.ofReal (Var[@causalFraction4 n; D.iidLaw n] / ε ^ 2)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hc
    _ = Var[@causalFraction4 n; D.iidLaw n] / ε ^ 2 :=
      ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
    _ ≤ _ := div_le_div_of_nonneg_right (causalFraction4_variance_bound D n hn) (sq_nonneg _)

theorem causalFraction4_deviation_tendsto_zero (D : Diamond4) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (D.iidLaw n).real
      {ω | ε ≤ |causalFraction4 ω - 1 / 10|}) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => (8 / (5 * (n : ℝ))) / ε ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 5 * (n : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num)
    simpa only [zero_div] using (tendsto_const_nhds.div_atTop h1).div_const (ε ^ 2)
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => measureReal_nonneg)
    (eventually_atTop.2 ⟨2, fun n hn => causalFraction4_deviation_bound D n hn ε hε⟩) hlim

def samplePrefix4 (n : ℕ) (x : ℕ → Event4) : Fin n → Event4 := fun i => x i

@[fun_prop] theorem measurable_samplePrefix4 (n : ℕ) : Measurable (samplePrefix4 n) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

theorem samplePrefix4_preserving (D : Diamond4) (n : ℕ) :
    MeasurePreserving (samplePrefix4 n)
      (Pregeometry.PoissonSpatial.placementLaw D.law) (D.iidLaw n) where
  measurable := measurable_samplePrefix4 n
  map_eq := by
    have hi := iIndepFun.precomp (g := (Fin.val : Fin n → ℕ)) Fin.val_injective
      (Pregeometry.PoissonSpatial.positions_independent D.law)
    have he := (iIndepFun_iff_map_fun_eq_pi_map
      (fun i : Fin n => (measurable_pi_apply i.val).aemeasurable)).mp hi
    simpa only [samplePrefix4, Pregeometry.PoissonSpatial.placementLaw, Measure.infinitePi_map_eval,
      Diamond4.iidLaw] using! he

def prefixCount4 (n : ℕ) (ω : ℕ → Event4) : ℝ :=
  causalCount4 (samplePrefix4 n ω)

def prefixDirectedFraction4 (n : ℕ) (ω : ℕ → Event4) : ℝ :=
  directedFraction4 (samplePrefix4 n ω)

def prefixFraction4 (n : ℕ) (ω : ℕ → Event4) : ℝ :=
  causalFraction4 (samplePrefix4 n ω)

def prefixNormalizedCount4 (n : ℕ) (ω : ℕ → Event4) : ℝ :=
  normalizedCount4 (samplePrefix4 n ω)

theorem prefixCount4_nonneg (n : ℕ) (ω : ℕ → Event4) : 0 ≤ prefixCount4 n ω :=
  causalCount4_nonneg (samplePrefix4 n ω)

theorem prefixCount4_monotone (ω : ℕ → Event4) : Monotone (fun n => prefixCount4 n ω) := by
  intro m n hmn
  let e : (Fin m × Fin m) ↪ (Fin n × Fin n) :=
    ⟨fun ij => (ij.1.castLE hmn, ij.2.castLE hmn), by
      intro a b h
      apply Prod.ext <;> apply Fin.ext
      · exact congrArg (fun p => p.1.val) h
      · exact congrArg (fun p => p.2.val) h⟩
  have hs : (Finset.univ : Finset (Fin m)).offDiag.map e ⊆
      (Finset.univ : Finset (Fin n)).offDiag := by
    intro ij hij
    rcases Finset.mem_map.mp hij with ⟨kl, hkl, rfl⟩
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hkl ⊢
    intro heq
    exact hkl (Fin.ext (congrArg (fun i : Fin n => i.val) heq))
  calc
    prefixCount4 m ω = ∑ ij ∈ (Finset.univ : Finset (Fin m)).offDiag.map e,
        pairScore4 ij (samplePrefix4 n ω) := by
      rw [Finset.sum_map]
      change (∑ ij ∈ (Finset.univ : Finset (Fin m)).offDiag,
        pairScore4 ij (samplePrefix4 m ω)) = _
      apply Finset.sum_congr rfl
      intro ij _
      rfl
    _ ≤ prefixCount4 n ω :=
      Finset.sum_le_sum_of_subset_of_nonneg hs fun ij _ _ => (pairScore4_bounds ij _).1

theorem prefixFraction4_deviation_law (D : Diamond4) (n : ℕ) (ε : ℝ) :
    (Pregeometry.PoissonSpatial.placementLaw D.law).real
      {ω | ε ≤ |prefixFraction4 n ω - 1 / 10|} =
        (D.iidLaw n).real {ω | ε ≤ |causalFraction4 ω - 1 / 10|} := by
  have hm : MeasurableSet {ω : Fin n → Event4 | ε ≤ |causalFraction4 ω - 1 / 10|} := by
    apply measurableSet_le measurable_const
    simpa only [Real.norm_eq_abs] using ((measurable_causalFraction4 n).sub_const (1 / 10)).norm
  rw [← (samplePrefix4_preserving D n).map_eq, measureReal_def, measureReal_def,
    Measure.map_apply (measurable_samplePrefix4 n) hm]
  rfl

theorem prefixFraction4_tendstoInMeasure (D : Diamond4) :
    TendstoInMeasure (Pregeometry.PoissonSpatial.placementLaw D.law)
      prefixFraction4 atTop (fun _ => (1 : ℝ) / 10) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  simpa only [Real.norm_eq_abs, prefixFraction4_deviation_law] using
    causalFraction4_deviation_tendsto_zero D ε hε

private theorem subsequence4_deviation_bound (D : Diamond4) (k : ℕ) :
    (Pregeometry.PoissonSpatial.placementLaw D.law)
      {ω | 1 / ((k : ℝ) + 2) ≤ |prefixFraction4 (MyrheimMeyerStrongLaw.subsequence k) ω - 1 / 10|} ≤
        ENNReal.ofReal (8 / (5 * ((k : ℝ) + 2) ^ 2)) := by
  have hp : 0 < (k : ℝ) + 2 := by positivity
  have hb := causalFraction4_deviation_bound D (MyrheimMeyerStrongLaw.subsequence k)
    (MyrheimMeyerStrongLaw.subsequence_ge_two k) (1 / ((k : ℝ) + 2)) (by positivity)
  rw [← prefixFraction4_deviation_law D] at hb
  have he : (8 / (5 * (MyrheimMeyerStrongLaw.subsequence k : ℝ))) / (1 / ((k : ℝ) + 2)) ^ 2 =
      8 / (5 * ((k : ℝ) + 2) ^ 2) := by
    simp only [MyrheimMeyerStrongLaw.subsequence, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
    field_simp
  rw [he] at hb
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hb

private theorem ae_subsequence4_tendsto (D : Diamond4) :
    ∀ᵐ ω ∂Pregeometry.PoissonSpatial.placementLaw D.law,
      Tendsto (fun k => prefixFraction4 (MyrheimMeyerStrongLaw.subsequence k) ω)
        atTop (𝓝 (1 / 10 : ℝ)) := by
  have hsum : Summable (fun k : ℕ => 8 / (5 * ((k : ℝ) + 2) ^ 2)) := by
    have h := (summable_nat_add_iff 2).2 (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    convert h.mul_left (8 / 5 : ℝ) using 1
    ext k
    push_cast
    field_simp
  have hs : (∑' k : ℕ, (Pregeometry.PoissonSpatial.placementLaw D.law)
      {ω | 1 / ((k : ℝ) + 2) ≤
        |prefixFraction4 (MyrheimMeyerStrongLaw.subsequence k) ω - 1 / 10|}) ≠ ∞ := by
    apply ne_of_lt
    calc
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (8 / (5 * ((k : ℝ) + 2) ^ 2)) :=
        tsum_le_tsum (subsequence4_deviation_bound D)
      _ < ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum]
        exact ENNReal.ofReal_lt_top
  filter_upwards [ae_eventually_notMem hs] with ω hω
  have he : ∀ᶠ k in atTop,
      |prefixFraction4 (MyrheimMeyerStrongLaw.subsequence k) ω - 1 / 10| ≤ 1 / ((k : ℝ) + 2) := by
    filter_upwards [hω] with k hk
    exact (lt_of_not_ge hk).le
  have hzero : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2))
  have hz := squeeze_zero' (Filter.Eventually.of_forall fun k => abs_nonneg _) he hzero
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs] using hz

private theorem full_fraction4_of_subsequence (ω : ℕ → Event4)
    (hf : Tendsto (fun k => prefixFraction4 (MyrheimMeyerStrongLaw.subsequence k) ω)
      atTop (𝓝 (1 / 10 : ℝ))) :
    Tendsto (fun n => prefixFraction4 n ω) atTop (𝓝 (1 / 10 : ℝ)) := by
  have hnorm : ∀ n : ℕ, 2 ≤ n →
      prefixCount4 n ω / (n : ℝ) ^ 2 = (prefixFraction4 n ω / 2) * (1 - 1 / (n : ℝ)) := by
    intro n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
    unfold prefixFraction4 causalFraction4 prefixCount4
    field_simp
  have hsub_sqrt : Tendsto (fun k =>
      Real.sqrt (prefixCount4 (MyrheimMeyerStrongLaw.subsequence k) ω) /
        (MyrheimMeyerStrongLaw.subsequence k : ℝ))
      atTop (𝓝 (Real.sqrt (1 / 20 : ℝ))) := by
    have hz : Tendsto (fun k => 1 / (MyrheimMeyerStrongLaw.subsequence k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
        MyrheimMeyerStrongLaw.subsequence_tendsto)
    have hc : Tendsto (fun k =>
        prefixCount4 (MyrheimMeyerStrongLaw.subsequence k) ω /
          (MyrheimMeyerStrongLaw.subsequence k : ℝ) ^ 2)
        atTop (𝓝 (1 / 20 : ℝ)) := by
      have h := (hf.div_const 2).mul (hz.const_sub 1)
      norm_num only [div_div, one_mul, mul_one, sub_zero] at h
      convert h using 1
      ext k
      exact hnorm _ (MyrheimMeyerStrongLaw.subsequence_ge_two k)
    have h := hc.sqrt
    simp only [Real.sqrt_div (prefixCount4_nonneg _ ω), Real.sqrt_sq (Nat.cast_nonneg _)] at h
    exact h
  have hu : Monotone (fun n => Real.sqrt (prefixCount4 n ω)) :=
    fun m n hmn => Real.sqrt_le_sqrt (prefixCount4_monotone ω hmn)
  have hs : Tendsto (fun n : ℕ => Real.sqrt (prefixCount4 n ω) / (n : ℝ))
      atTop (𝓝 (Real.sqrt (1 / 20 : ℝ))) := by
    apply tendsto_div_of_monotone_of_exists_subseq_tendsto_div _ _ hu
    intro a ha
    refine ⟨MyrheimMeyerStrongLaw.subsequence, ?_, MyrheimMeyerStrongLaw.subsequence_tendsto,
      hsub_sqrt⟩
    filter_upwards [MyrheimMeyerStrongLaw.subsequence_ratio_tendsto (gt_mem_nhds ha)] with k hk
    have hp : 0 < (MyrheimMeyerStrongLaw.subsequence k : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2)
        (MyrheimMeyerStrongLaw.subsequence_ge_two k))
    exact (div_le_iff₀ hp).mp hk.le
  have hz : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := ((hs.pow 2).const_mul 2).div (hz.const_sub 1) (by norm_num : (1 : ℝ) - 0 ≠ 0)
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 20)] at h
  norm_num only [sub_zero, div_one] at h
  have hlim : Tendsto (fun n : ℕ => (2 * (Real.sqrt (prefixCount4 n ω) / (n : ℝ)) ^ 2) /
      (1 - 1 / (n : ℝ))) atTop (𝓝 (1 / 10 : ℝ)) := by
    simpa only [Pi.div_def] using h
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [div_pow, Real.sq_sqrt (prefixCount4_nonneg n ω)]
  unfold prefixFraction4 causalFraction4 prefixCount4
  field_simp

theorem ae_prefixFraction4_tendsto (D : Diamond4) :
    ∀ᵐ ω ∂Pregeometry.PoissonSpatial.placementLaw D.law,
      Tendsto (fun n => prefixFraction4 n ω) atTop (𝓝 (1 / 10 : ℝ)) := by
  filter_upwards [ae_subsequence4_tendsto D] with ω hω
  exact full_fraction4_of_subsequence ω hω

theorem ae_prefixDirectedFraction4_tendsto (D : Diamond4) :
    ∀ᵐ ω ∂Pregeometry.PoissonSpatial.placementLaw D.law,
      Tendsto (fun n => prefixDirectedFraction4 n ω) atTop (𝓝 (1 / 20 : ℝ)) := by
  filter_upwards [ae_prefixFraction4_tendsto D] with ω hω
  have h := hω.div_const 2
  norm_num only [div_div] at h
  apply h.congr
  intro n
  unfold prefixFraction4 prefixDirectedFraction4
  rw [causalFraction4_eq_two_mul_directedFraction4]
  ring

theorem ae_prefixNormalizedCount4_tendsto (D : Diamond4) :
    ∀ᵐ ω ∂Pregeometry.PoissonSpatial.placementLaw D.law,
      Tendsto (fun n => prefixNormalizedCount4 n ω) atTop (𝓝 (1 / 20 : ℝ)) := by
  filter_upwards [ae_prefixFraction4_tendsto D] with ω hf
  have hz : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (hf.div_const 2).mul (hz.const_sub 1)
  norm_num only [div_div, one_mul, mul_one, sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  unfold prefixFraction4 causalFraction4 prefixNormalizedCount4 normalizedCount4
  field_simp

theorem ae_dimension_consistency_4D (D : Diamond4) :
    ∀ᵐ ω ∂Pregeometry.PoissonSpatial.placementLaw D.law,
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ d : ℝ,
        MyrheimMeyerDimensionConsistency.estimate (prefixNormalizedCount4 n ω) = some d ∧
          |d - 4| < ε := by
  filter_upwards [ae_prefixNormalizedCount4_tendsto D] with ω hω
  rw [← MyrheimMeyerGammaRatio.ratio_four] at hω
  exact MyrheimMeyerDimensionConsistency.estimate_consistent _ (by norm_num) hω

private theorem placementLaw_congr {μ ν : Measure Event4} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : μ = ν) :
    Pregeometry.PoissonSpatial.placementLaw μ = Pregeometry.PoissonSpatial.placementLaw ν := by
  subst h; rfl

theorem ae_diamond4D_sprinkling_slln {T : ℝ} (hT : 0 < T) :
    ∀ᵐ ω ∂@Pregeometry.PoissonSpatial.placementLaw Event4 _ (diamond4DLaw T)
        (diamond4DLaw_isProbabilityMeasure hT),
      Tendsto (fun n => prefixFraction4 n ω) atTop (𝓝 (1 / 10 : ℝ)) ∧
      Tendsto (fun n => prefixDirectedFraction4 n ω) atTop (𝓝 (1 / 20 : ℝ)) ∧
      Tendsto (fun n => prefixNormalizedCount4 n ω) atTop (𝓝 (MyrheimMeyerGammaRatio.ratio 4)) := by
  have hlaw : @Pregeometry.PoissonSpatial.placementLaw Event4 _ (diamond4DLaw T)
      (diamond4DLaw_isProbabilityMeasure hT) =
      Pregeometry.PoissonSpatial.placementLaw (centeredDiamond4 T hT).law :=
    @placementLaw_congr (diamond4DLaw T) (centeredDiamond4 T hT).law
      (diamond4DLaw_isProbabilityMeasure hT) _ (centeredDiamond4_law hT).symm
  rw [hlaw]
  filter_upwards [ae_prefixFraction4_tendsto (centeredDiamond4 T hT),
    ae_prefixDirectedFraction4_tendsto (centeredDiamond4 T hT),
    ae_prefixNormalizedCount4_tendsto (centeredDiamond4 T hT)] with ω h1 h2 h3
  rw [MyrheimMeyerGammaRatio.ratio_four]
  exact ⟨h1, h2, h3⟩

theorem misclassify_4D_as_2D_bound (D4 : Diamond4) (n : ℕ) (hn : 2 ≤ n) :
    (D4.iidLaw n).real {ω | (3 : ℝ) / 10 ≤ causalFraction4 ω} ≤ 40 / (n : ℝ) := by
  have hsub : {ω : Fin n → Event4 | (3 : ℝ) / 10 ≤ causalFraction4 ω} ⊆
      {ω : Fin n → Event4 | (1 : ℝ) / 5 ≤ |causalFraction4 ω - 1 / 10|} := by
    intro ω hω
    change (3 : ℝ) / 10 ≤ causalFraction4 ω at hω
    change (1 : ℝ) / 5 ≤ |causalFraction4 ω - 1 / 10|
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hm : (D4.iidLaw n).real {ω | (3 : ℝ) / 10 ≤ causalFraction4 ω} ≤
      (D4.iidLaw n).real {ω | (1 : ℝ) / 5 ≤ |causalFraction4 ω - 1 / 10|} :=
    measureReal_mono hsub
  have hb := causalFraction4_deviation_bound D4 n hn (1 / 5) (by norm_num)
  have hcalc : (8 / (5 * (n : ℝ))) / ((1 : ℝ) / 5) ^ 2 = 40 / (n : ℝ) := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h0 : (n : ℝ) ≠ 0 := by linarith
    field_simp [h0]
    ring
  rw [hcalc] at hb
  exact hm.trans hb

theorem misclassify_2D_as_4D_bound (D2 : MyrheimMeyerDiamondTransport.Diamond) (n : ℕ)
    (hn : 2 ≤ n) :
    (D2.iidLaw n).real {ω | MyrheimMeyerDiamondTransport.Diamond.causalFraction ω ≤ (3 : ℝ) / 10} ≤
      1600 / (n : ℝ) := by
  have hsub : {ω : Fin n → MyrheimMeyerTwoDimensional.Event |
        MyrheimMeyerDiamondTransport.Diamond.causalFraction ω ≤ (3 : ℝ) / 10} ⊆
      {ω : Fin n → MyrheimMeyerTwoDimensional.Event |
        (1 : ℝ) / 5 ≤ |MyrheimMeyerDiamondTransport.Diamond.causalFraction ω - 1 / 2|} := by
    intro ω hω
    change MyrheimMeyerDiamondTransport.Diamond.causalFraction ω ≤ (3 : ℝ) / 10 at hω
    change (1 : ℝ) / 5 ≤ |MyrheimMeyerDiamondTransport.Diamond.causalFraction ω - 1 / 2|
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hm : (D2.iidLaw n).real
      {ω | MyrheimMeyerDiamondTransport.Diamond.causalFraction ω ≤ (3 : ℝ) / 10} ≤
      (D2.iidLaw n).real
      {ω | (1 : ℝ) / 5 ≤ |MyrheimMeyerDiamondTransport.Diamond.causalFraction ω - 1 / 2|} :=
    measureReal_mono hsub
  have hb := MyrheimMeyerConcentration.deviation_probability_bound D2 n hn (1 / 5) (by norm_num)
  have hcalc : (64 / (n : ℝ)) / ((1 : ℝ) / 5) ^ 2 = 1600 / (n : ℝ) := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h0 : (n : ℝ) ≠ 0 := by linarith
    field_simp [h0]
    ring
  rw [hcalc] at hb
  exact hm.trans hb

theorem dimension_discrimination_2d_vs_4d (D2 : MyrheimMeyerDiamondTransport.Diamond)
    (D4 : Diamond4) (n : ℕ) (hn : 2 ≤ n) :
    (D4.iidLaw n).real {ω | (3 : ℝ) / 10 ≤ causalFraction4 ω} ≤ 40 / (n : ℝ) ∧
    (D2.iidLaw n).real {ω | MyrheimMeyerDiamondTransport.Diamond.causalFraction ω ≤ (3 : ℝ) / 10} ≤
      1600 / (n : ℝ) ∧
    (D4.iidLaw n).real {ω | (3 : ℝ) / 10 ≤ causalFraction4 ω} +
      (D2.iidLaw n).real
        {ω | MyrheimMeyerDiamondTransport.Diamond.causalFraction ω ≤ (3 : ℝ) / 10} ≤
      1640 / (n : ℝ) := by
  have h4 := misclassify_4D_as_2D_bound D4 n hn
  have h2 := misclassify_2D_as_4D_bound D2 n hn
  refine ⟨h4, h2, ?_⟩
  have hsum : 40 / (n : ℝ) + 1600 / (n : ℝ) = 1640 / (n : ℝ) := by ring
  linarith

theorem misclassify_4D_as_2D_directed_bound (D4 : Diamond4) (n : ℕ) (hn : 2 ≤ n) :
    (D4.iidLaw n).real {ω | (3 : ℝ) / 20 ≤ directedFraction4 ω} ≤ 40 / (n : ℝ) := by
  have heq : {ω : Fin n → Event4 | (3 : ℝ) / 20 ≤ directedFraction4 ω} =
      {ω : Fin n → Event4 | (3 : ℝ) / 10 ≤ causalFraction4 ω} := by
    ext ω
    simp only [mem_ofPred_eq, causalFraction4_eq_two_mul_directedFraction4]
    constructor <;> intro h <;> linarith
  rw [heq]
  exact misclassify_4D_as_2D_bound D4 n hn

theorem dimension_discrimination_2d_vs_4d_directed
    (D2 : MyrheimMeyerDiamondTransport.Diamond) (D4 : Diamond4) (n : ℕ) (hn : 2 ≤ n) :
    (D4.iidLaw n).real {ω | (3 : ℝ) / 20 ≤ directedFraction4 ω} ≤ 40 / (n : ℝ) ∧
    (D2.iidLaw n).real
      {ω | MyrheimMeyerDiamondTransport.Diamond.causalFraction ω / 2 ≤ (3 : ℝ) / 20} ≤
      1600 / (n : ℝ) := by
  refine ⟨misclassify_4D_as_2D_directed_bound D4 n hn, ?_⟩
  have heq : {ω : Fin n → MyrheimMeyerTwoDimensional.Event |
        MyrheimMeyerDiamondTransport.Diamond.causalFraction ω / 2 ≤ (3 : ℝ) / 20} =
      {ω : Fin n → MyrheimMeyerTwoDimensional.Event |
        MyrheimMeyerDiamondTransport.Diamond.causalFraction ω ≤ (3 : ℝ) / 10} := by
    ext ω
    simp only [mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [heq]
  exact misclassify_2D_as_4D_bound D2 n hn

def unitAxis0 : Space3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

theorem norm_unitAxis0 : ‖unitAxis0‖ = 1 := by
  simp [unitAxis0]

def boostedDiamond4 : Diamond4 :=
  ⟨(-1, 0), (4, (3 : ℝ) • unitAxis0), by
    simp only [Chronological4, sub_zero, norm_smul, norm_unitAxis0, Real.norm_eq_abs, mul_one]
    norm_num⟩

theorem boostedDiamond4_properTime : boostedDiamond4.properTime = 4 := by
  simp only [boostedDiamond4, Diamond4.properTime, Diamond4.deltaT, Diamond4.deltaX, sub_zero,
    norm_smul, norm_unitAxis0, Real.norm_eq_abs, mul_one]
  norm_num

def timelikeSample4 (T : ℝ) : Fin 2 → Event4 := ![(-T / 4, 0), (T / 4, 0)]

def spacelikeSample4 (T : ℝ) : Fin 2 → Event4 :=
  ![(0, (T / 4) • unitAxis0), (0, (-T / 4) • unitAxis0)]

theorem timelikeSample4_mem {T : ℝ} (hT : 0 < T) (i : Fin 2) :
    timelikeSample4 T i ∈ openDiamond4D T := by
  fin_cases i
  · change |-T / 4| + ‖(0 : Space3)‖ < T / 2
    rw [norm_zero, add_zero, show -T / 4 = -(T / 4) by ring, abs_neg, abs_of_pos (by positivity)]
    linarith
  · change |T / 4| + ‖(0 : Space3)‖ < T / 2
    rw [norm_zero, add_zero, abs_of_pos (by positivity)]
    linarith

theorem spacelikeSample4_mem {T : ℝ} (hT : 0 < T) (i : Fin 2) :
    spacelikeSample4 T i ∈ openDiamond4D T := by
  fin_cases i
  · change |(0 : ℝ)| + ‖(T / 4) • unitAxis0‖ < T / 2
    rw [abs_zero, zero_add, norm_smul, norm_unitAxis0, mul_one, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith
  · change |(0 : ℝ)| + ‖(-T / 4) • unitAxis0‖ < T / 2
    rw [abs_zero, zero_add, norm_smul, norm_unitAxis0, mul_one, Real.norm_eq_abs,
      show -T / 4 = -(T / 4) by ring, abs_neg, abs_of_pos (by positivity)]
    linarith

theorem realized_4D_controls {T : ℝ} (hT : 0 < T) :
    causalFraction4 (timelikeSample4 T) = 1 ∧
    directedFraction4 (timelikeSample4 T) = 1 / 2 ∧
    causalFraction4 (spacelikeSample4 T) = 0 ∧
    directedFraction4 (spacelikeSample4 T) = 0 := by
  have hoff : (Finset.univ : Finset (Fin 2)).offDiag = {(0, 1), (1, 0)} := by decide
  have ht1 : Precedes4 (timelikeSample4 T 0) (timelikeSample4 T 1) := by
    change ‖(0 : Space3) - 0‖ ≤ T / 4 - -T / 4
    rw [sub_self, norm_zero]
    linarith
  have ht2 : ¬ Precedes4 (timelikeSample4 T 1) (timelikeSample4 T 0) := by
    change ¬ (‖(0 : Space3) - 0‖ ≤ -T / 4 - T / 4)
    rw [sub_self, norm_zero, not_le]
    linarith
  have hct : causalCount4 (timelikeSample4 T) = 1 := by
    rw [causalCount4, hoff, Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only [pairScore4]
    rw [Set.indicator_of_mem ht1, Set.indicator_of_notMem ht2, add_zero]
  have hs1 : ¬ Precedes4 (spacelikeSample4 T 0) (spacelikeSample4 T 1) := by
    change ¬ (‖(-T / 4) • unitAxis0 - (T / 4) • unitAxis0‖ ≤ (0 : ℝ) - 0)
    rw [sub_self, ← sub_smul, norm_smul, norm_unitAxis0, mul_one, Real.norm_eq_abs,
      show -T / 4 - T / 4 = -(T / 2) by ring, abs_neg, abs_of_pos (by positivity), not_le]
    positivity
  have hs2 : ¬ Precedes4 (spacelikeSample4 T 1) (spacelikeSample4 T 0) := by
    change ¬ (‖(T / 4) • unitAxis0 - (-T / 4) • unitAxis0‖ ≤ (0 : ℝ) - 0)
    rw [sub_self, ← sub_smul, norm_smul, norm_unitAxis0, mul_one, Real.norm_eq_abs,
      show T / 4 - -T / 4 = T / 2 by ring, abs_of_pos (by positivity), not_le]
    positivity
  have hcs : causalCount4 (spacelikeSample4 T) = 0 := by
    rw [causalCount4, hoff, Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only [pairScore4]
    rw [Set.indicator_of_notMem hs1, Set.indicator_of_notMem hs2, add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [causalFraction4, directedFraction4, hct, hcs]

theorem two_point_fraction4_ne_tenth (ω : Fin 2 → Event4) : causalFraction4 ω ≠ 1 / 10 := by
  classical
  have hnat : ∃ k : ℕ, causalCount4 ω = (k : ℝ) := by
    refine ⟨((Finset.univ : Finset (Fin 2)).offDiag.filter
      (fun ij : Fin 2 × Fin 2 => Precedes4 (ω ij.1) (ω ij.2))).card, ?_⟩
    simp only [causalCount4, pairScore4, Set.indicator_apply, mem_ofPred_eq]
    rw [← Finset.sum_filter]
    simp
  obtain ⟨k, hk⟩ := hnat
  have he : causalFraction4 ω = (k : ℝ) := by
    norm_num [causalFraction4, hk]
  rw [he]
  intro h
  have h10 : (k : ℝ) * 10 = 1 := by linarith
  have hnat10 : k * 10 = 1 := by exact_mod_cast h10
  omega

assert_no_sorry volume_diamond4D
assert_pure_kernel volume_diamond4D
assert_no_sorry volume_real_diamond4D
assert_pure_kernel volume_real_diamond4D
assert_no_sorry Diamond4.volume_region
assert_pure_kernel Diamond4.volume_region
assert_no_sorry Diamond4.law_chronological
assert_pure_kernel Diamond4.law_chronological
assert_no_sorry Diamond4.law_precedes
assert_pure_kernel Diamond4.law_precedes
assert_no_sorry Diamond4.law_chronological_comparable
assert_pure_kernel Diamond4.law_chronological_comparable
assert_no_sorry Diamond4.law_comparable
assert_pure_kernel Diamond4.law_comparable
assert_no_sorry diamond4D_chronological_probability
assert_pure_kernel diamond4D_chronological_probability
assert_no_sorry diamond4D_precedes_probability
assert_pure_kernel diamond4D_precedes_probability
assert_no_sorry diamond4D_chronological_comparable_probability
assert_pure_kernel diamond4D_chronological_comparable_probability
assert_no_sorry diamond4D_comparable_probability
assert_pure_kernel diamond4D_comparable_probability
assert_no_sorry diamond4D_chronological_probability_eq_gamma_ratio
assert_pure_kernel diamond4D_chronological_probability_eq_gamma_ratio
assert_no_sorry expected_directedFraction4
assert_pure_kernel expected_directedFraction4
assert_no_sorry expected_causalFraction4
assert_pure_kernel expected_causalFraction4
assert_no_sorry directedFraction4_variance_bound
assert_pure_kernel directedFraction4_variance_bound
assert_no_sorry causalFraction4_variance_bound
assert_pure_kernel causalFraction4_variance_bound
assert_no_sorry directedFraction4_deviation_bound
assert_pure_kernel directedFraction4_deviation_bound
assert_no_sorry causalFraction4_deviation_bound
assert_pure_kernel causalFraction4_deviation_bound
assert_no_sorry ae_prefixFraction4_tendsto
assert_pure_kernel ae_prefixFraction4_tendsto
assert_no_sorry ae_prefixDirectedFraction4_tendsto
assert_pure_kernel ae_prefixDirectedFraction4_tendsto
assert_no_sorry ae_prefixNormalizedCount4_tendsto
assert_pure_kernel ae_prefixNormalizedCount4_tendsto
assert_no_sorry ae_dimension_consistency_4D
assert_pure_kernel ae_dimension_consistency_4D
assert_no_sorry ae_diamond4D_sprinkling_slln
assert_pure_kernel ae_diamond4D_sprinkling_slln
assert_no_sorry dimension_discrimination_2d_vs_4d
assert_pure_kernel dimension_discrimination_2d_vs_4d
assert_no_sorry misclassify_4D_as_2D_directed_bound
assert_pure_kernel misclassify_4D_as_2D_directed_bound
assert_no_sorry dimension_discrimination_2d_vs_4d_directed
assert_pure_kernel dimension_discrimination_2d_vs_4d_directed
assert_no_sorry realized_4D_controls
assert_pure_kernel realized_4D_controls
assert_no_sorry two_point_fraction4_ne_tenth
assert_pure_kernel two_point_fraction4_ne_tenth

end PhysProof.MyrheimMeyer4DSprinkling
