import Mathlib
import PhysProof.Physics.QFT.FreeField.FreeSchwingerFlatness

/-! Free Schwinger Splitting — A Schwinger function of a reflected product is a finite sum over the number of joining pairs, which gives clustering and the exponential rate. -/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology

namespace PhysProof.FreeSchwinger
open OSSchwartz WickPairing MassiveGreen

variable {m : ℝ} {j k : ℕ}

def crossAt (m : ℝ) (d : Spacetime) (l : ℕ) (x : Configuration j) (y : Configuration k) : ℝ :=
  cross (pointKernel m (point x)) (pointKernel m (point y)) (joinKernel m d x y) l univ univ

def firstEmb (j k : ℕ) : Fin j ↪ Fin (j + k) :=
  ⟨Fin.castAdd k, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩

def lastEmb (j k : ℕ) : Fin k ↪ Fin (j + k) :=
  ⟨Fin.natAdd j, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩

theorem univ_eq_union (j k : ℕ) : (univ : Finset (Fin (j + k))) =
    univ.map (firstEmb j k) ∪ univ.map (lastEmb j k) := by
  symm
  rw [eq_univ_iff_forall]
  intro i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · exact mem_union_left _ (mem_map_of_mem (firstEmb j k) (mem_univ a))
  · exact mem_union_right _ (mem_map_of_mem (lastEmb j k) (mem_univ b))

theorem disjoint_first_last (j k : ℕ) :
    Disjoint (univ.map (firstEmb j k)) (univ.map (lastEmb j k)) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  obtain ⟨a, _, rfl⟩ := mem_map.mp h1
  obtain ⟨b, _, hb⟩ := mem_map.mp h2
  have h : j + (b : ℕ) = (a : ℕ) := congrArg Fin.val hb
  omega

theorem reflectPoint_reflectPoint (u : Spacetime) : reflectPoint (reflectPoint u) = u :=
  timeReflectSpacetime_involutive u

def splitMap (d : Spacetime) (z : Configuration (j + k)) : Configuration j × Configuration k :=
  (timeReflectConfig j (firstPoints z), lastPoints z - blockDisp k d)

theorem measurePreserving_splitMap (d : Spacetime) :
    MeasurePreserving (splitMap d : Configuration (j + k) → Configuration j × Configuration k) :=
  ((measurePreserving_timeReflectConfig j).prod
    (measurePreserving_sub_right volume (blockDisp k d))).comp (measurePreserving_groups j k)

theorem density_split (d : Spacetime) (z : Configuration (j + k)) {L : ℕ} (hL : j ≤ L) :
    density m (j + k) z = ∑ l ∈ range (L + 1),
      crossAt m d l (splitMap d z).1 (splitMap d z).2 / (l.factorial : ℝ) := by
  rw [density, univ_eq_union, wick_union (pointKernel_comm _) _ _ _ L rfl
    (disjoint_first_last j k) (by rw [card_map, card_univ, Fintype.card_fin]; exact hL)]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  rw [cross_map]
  refine cross_congr l _ _ (fun a _ b _ _ => ?_) (fun a _ b _ _ => ?_) fun a _ b _ => ?_
  · show propagator m (point z (Fin.castAdd k a)) (point z (Fin.castAdd k b)) =
      propagator m (point (timeReflectConfig j (firstPoints z)) a)
        (point (timeReflectConfig j (firstPoints z)) b)
    rw [point_timeReflectConfig, point_timeReflectConfig, propagator_isometry,
      point_firstPoints, point_firstPoints]
  · show propagator m (point z (Fin.natAdd j a)) (point z (Fin.natAdd j b)) =
      propagator m (point (lastPoints z - blockDisp k d) a)
        (point (lastPoints z - blockDisp k d) b)
    rw [point_sub_blockDisp, point_sub_blockDisp, propagator_sub, point_lastPoints,
      point_lastPoints]
  · show propagator m (point z (Fin.castAdd k a)) (point z (Fin.natAdd j b)) =
      propagator m (reflectPoint (point (timeReflectConfig j (firstPoints z)) a))
        (point (lastPoints z - blockDisp k d) b + d)
    rw [point_timeReflectConfig, reflectPoint_reflectPoint, point_sub_blockDisp, sub_add_cancel,
      point_firstPoints, point_lastPoints]

theorem measurable_joinKernel (d : Spacetime) (a : Fin j) (b : Fin k) :
    Measurable fun p : Configuration j × Configuration k => joinKernel m d p.1 p.2 a b :=
  measurable_propagator_comp (reflectPoint.continuous.measurable.comp
    ((measurable_point a).comp measurable_fst))
      (((measurable_point b).comp measurable_snd).add_const d)

theorem measurable_crossAt (d : Spacetime) (l : ℕ) :
    Measurable fun p : Configuration j × Configuration k => crossAt m d l p.1 p.2 :=
  measurable_cross
    (fun a b => measurable_propagator_comp ((measurable_point a).comp measurable_fst)
      ((measurable_point b).comp measurable_fst))
    (fun a b => measurable_propagator_comp ((measurable_point a).comp measurable_snd)
      ((measurable_point b).comp measurable_snd))
    (fun a b => measurable_joinKernel d a b) l _ _

def testPair (f : Test j) (g : Test k) (p : Configuration j × Configuration k) : ℝ :=
  f p.1 * g p.2

theorem measurable_testPair (f : Test j) (g : Test k) : Measurable (testPair f g) :=
  (f.continuous.measurable.comp measurable_fst).mul (g.continuous.measurable.comp measurable_snd)

def majorant (f : Test j) (g : Test k) (p : Configuration j × Configuration k) : ℝ :=
  ((j + k + 1 : ℕ) : ℝ) ^ (j + k) *
    ((|f p.1| * singular p.1 ^ (j + k)) * (|g p.2| * singular p.2 ^ (j + k)))

theorem singular_nonneg {n : ℕ} (x : Configuration n) : 0 ≤ singular x :=
  zero_le_one.trans (one_le_singular x)

theorem majorant_nonneg (f : Test j) (g : Test k) (p : Configuration j × Configuration k) :
    0 ≤ majorant f g p := by
  have h1 := singular_nonneg p.1
  have h2 := singular_nonneg p.2
  unfold majorant
  positivity

theorem integrable_majorant {f : Test j} {g : Test k} (hf : PositiveTimeOrdered f)
    (hg : PositiveTimeOrdered g) : Integrable (majorant f g) :=
  (Integrable.mul_prod (integrable_mul_singular hf (j + k))
    (integrable_mul_singular hg (j + k))).const_mul _

theorem cross_le_majorant (hm : 0 ≤ m) {f : Test j} {g : Test k} (hf : PositiveTimeOrdered f)
    (hg : PositiveTimeOrdered g) {p : Configuration j × Configuration k} (hx : f p.1 ≠ 0)
    (hy : g p.2 ≠ 0) {D : Fin j → Fin k → ℝ} (hD0 : ∀ a b, 0 ≤ D a b)
    (hD : ∀ a b, D a b ≤ singular p.1) (l : ℕ) :
    cross (pointKernel m (point p.1)) (pointKernel m (point p.2)) D l univ univ *
      |testPair f g p| ≤ majorant f g p := by
  have h1 := one_le_singular p.1
  have h2 := one_le_singular p.2
  have h10 := singular_nonneg p.1
  have h20 := singular_nonneg p.2
  have hl : singular p.1 ≤ singular p.1 * singular p.2 := le_mul_of_one_le_right h10 h2
  have hr : singular p.2 ≤ singular p.1 * singular p.2 := le_mul_of_one_le_left h20 h1
  have h := cross_le_pow (C₁ := pointKernel m (point p.1)) (C₂ := pointKernel m (point p.2))
    (D := D) (pointKernel_comm _) (pointKernel_comm _) (pointKernel_nonneg _)
    (pointKernel_nonneg _) hD0 (K := ((j + k + 1 : ℕ) : ℝ))
    (M := singular p.1 * singular p.2) (by exact_mod_cast (by omega : 1 ≤ j + k + 1))
    (one_le_mul_of_one_le_of_one_le h1 h2) l univ univ
    (by rw [card_univ, Fintype.card_fin]; exact_mod_cast (by omega : j ≤ j + k + 1))
    (by rw [card_univ, Fintype.card_fin]; exact_mod_cast (by omega : k ≤ j + k + 1))
    (fun a _ b _ hab => (pointKernel_le_singular hm hf hx hab).trans hl)
    (fun a _ b _ hab => (pointKernel_le_singular hm hg hy hab).trans hr)
    (fun a _ b _ => (hD a b).trans hl)
  rw [card_univ, card_univ, Fintype.card_fin, Fintype.card_fin] at h
  refine (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans_eq ?_
  rw [testPair, abs_mul, majorant, mul_pow, mul_pow]
  ring

theorem abs_crossAt_mul_le (hm : 0 ≤ m) {d : Spacetime} (hd : 0 ≤ time d) {f : Test j}
    {g : Test k} (hf : PositiveTimeOrdered f) (hg : PositiveTimeOrdered g) (l : ℕ)
    (p : Configuration j × Configuration k) :
    |crossAt m d l p.1 p.2 * testPair f g p| ≤
      Real.exp (-(m * time d)) ^ l * majorant f g p := by
  have he := Real.exp_pos (-(m * time d))
  by_cases h0 : testPair f g p = 0
  · rw [h0, mul_zero, abs_zero]
    exact mul_nonneg (by positivity) (majorant_nonneg f g p)
  · have hx : f p.1 ≠ 0 := left_ne_zero_of_mul h0
    have hy : g p.2 ≠ 0 := right_ne_zero_of_mul h0
    have hc0 : 0 ≤ crossAt m d l p.1 p.2 :=
      cross_nonneg (pointKernel_nonneg _) (pointKernel_nonneg _) (joinKernel_nonneg d _ _) l _ _
    have hscale : crossAt m d l p.1 p.2 = Real.exp (-(m * time d)) ^ l *
        cross (pointKernel m (point p.1)) (pointKernel m (point p.2))
          (fun a b => (Real.exp (-(m * time d)))⁻¹ * joinKernel m d p.1 p.2 a b) l univ univ := by
      rw [← cross_mul_left, crossAt]
      refine cross_congr l _ _ (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) fun a _ b _ => ?_
      rw [mul_inv_cancel_left₀ he.ne']
    rw [abs_mul, abs_of_nonneg hc0, hscale, mul_assoc]
    refine mul_le_mul_of_nonneg_left (cross_le_majorant hm hf hg hx hy
      (fun a b => mul_nonneg (inv_nonneg.mpr he.le) (joinKernel_nonneg d _ _ a b))
      (fun a b => ?_) l) (by positivity)
    rw [inv_mul_le_iff₀ he]
    exact joinKernel_le hm hd (hf.time_pos hx a) (hg.time_pos hy b)

def joined (m : ℝ) (d : Spacetime) (f : Test j) (g : Test k) (l : ℕ) : ℝ :=
  ∫ p : Configuration j × Configuration k, crossAt m d l p.1 p.2 * testPair f g p

theorem integrable_joined (hm : 0 ≤ m) {d : Spacetime} (hd : 0 ≤ time d) {f : Test j}
    {g : Test k} (hf : PositiveTimeOrdered f) (hg : PositiveTimeOrdered g) (l : ℕ) :
    Integrable fun p : Configuration j × Configuration k =>
      crossAt m d l p.1 p.2 * testPair f g p :=
  ((integrable_majorant hf hg).const_mul _).mono'
    ((measurable_crossAt d l).mul (measurable_testPair f g)).aestronglyMeasurable
    (Eventually.of_forall fun p => abs_crossAt_mul_le hm hd hf hg l p)

theorem abs_joined_le (hm : 0 ≤ m) {d : Spacetime} (hd : 0 ≤ time d) {f : Test j} {g : Test k}
    (hf : PositiveTimeOrdered f) (hg : PositiveTimeOrdered g) (l : ℕ) :
    |joined m d f g l| ≤ Real.exp (-(m * time d)) ^ l * ∫ p, majorant f g p := by
  have h := norm_integral_le_of_norm_le
    (f := fun p : Configuration j × Configuration k => crossAt m d l p.1 p.2 * testPair f g p)
    ((integrable_majorant hf hg).const_mul (Real.exp (-(m * time d)) ^ l))
    (Eventually.of_forall fun p =>
      (Real.norm_eq_abs _).trans_le (abs_crossAt_mul_le hm hd hf hg l p))
  rw [integral_const_mul, Real.norm_eq_abs] at h
  exact h

theorem hierarchy_eq_sum_joined (hm : 0 < m) {d : Spacetime} (hd : 0 ≤ time d) {f : Test j}
    {g : Test k} (hf : PositiveTimeOrdered f) (hg : PositiveTimeOrdered g) {h : Test (j + k)}
    (hh : IsReflectedProduct f (blockTranslate d g) h) {L : ℕ} (hL : j ≤ L) :
    hierarchy m hm (j + k) h =
      ∑ l ∈ range (L + 1), joined m d f g l / (l.factorial : ℝ) := by
  let F : Configuration j × Configuration k → ℝ := fun p =>
    ∑ l ∈ range (L + 1), crossAt m d l p.1 p.2 * testPair f g p / (l.factorial : ℝ)
  have hFm : Measurable F := Finset.measurable_sum _ fun l _ =>
    ((measurable_crossAt d l).mul (measurable_testPair f g)).div_const _
  have hpoint : ∀ z, density m (j + k) z * h z = F (splitMap d z) := by
    intro z
    rw [density_split d z hL, hh z, blockTranslate_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    show _ = crossAt m d l (splitMap d z).1 (splitMap d z).2 *
      (f (timeReflectConfig j (firstPoints z)) * g (lastPoints z - blockDisp k d)) / _
    ring
  have hmp := measurePreserving_splitMap (j := j) (k := k) d
  have h1 := integral_map (μ := (volume : Measure (Configuration (j + k))))
    hmp.measurable.aemeasurable
    (f := F) hFm.aestronglyMeasurable
  rw [hmp.map_eq] at h1
  rw [hierarchy_apply, integral_congr_ae (Eventually.of_forall hpoint), ← h1]
  show ∫ p, ∑ l ∈ range (L + 1), crossAt m d l p.1 p.2 * testPair f g p / (l.factorial : ℝ) = _
  rw [integral_finsetSum _ fun l _ => (integrable_joined hm.le hd hf hg l).div_const _]
  exact Finset.sum_congr rfl fun l _ => integral_div _ _

theorem joined_zero (hm : 0 < m) (d : Spacetime) (f : Test j) (g : Test k) :
    joined m d f g 0 = hierarchy m hm j f * hierarchy m hm k g := by
  rw [hierarchy_apply, hierarchy_apply, joined]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun p => ?_))
    (integral_prod_mul (fun x => density m j x * f x) fun y => density m k y * g y)
  show density m j p.1 * density m k p.2 * (f p.1 * g p.2) =
    density m j p.1 * f p.1 * (density m k p.2 * g p.2)
  ring

theorem hierarchy_sub_eq (hm : 0 < m) {d : Spacetime} (hd : 0 ≤ time d) {f : Test j}
    {g : Test k} (hf : PositiveTimeOrdered f) (hg : PositiveTimeOrdered g) {h : Test (j + k)}
    (hh : IsReflectedProduct f (blockTranslate d g) h) :
    hierarchy m hm (j + k) h - hierarchy m hm j f * hierarchy m hm k g =
      ∑ l ∈ range j, joined m d f g (l + 1) / ((l + 1).factorial : ℝ) := by
  rw [hierarchy_eq_sum_joined hm hd hf hg hh le_rfl, sum_range_succ', joined_zero hm]
  simp

theorem hierarchy_hasExponentialClustering (hm : 0 < m) :
    HasExponentialClustering (hierarchy m hm) m := by
  intro j k f g hf hg
  refine ⟨(j : ℝ) * ∫ p, majorant f g p, fun t h ht hh => ?_⟩
  have hI : 0 ≤ ∫ p, majorant f g p := integral_nonneg (majorant_nonneg f g)
  have htime : time (timeSpacetime t) = t := (timeSpacetime_coord t 0).trans (if_pos rfl)
  have hd : 0 ≤ time (timeSpacetime t) := ht.trans_eq htime.symm
  have he0 := (Real.exp_pos (-(m * t))).le
  have he1 : Real.exp (-(m * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [hierarchy_sub_eq hm hd hf hg hh]
  calc |∑ l ∈ range j, joined m (timeSpacetime t) f g (l + 1) / ((l + 1).factorial : ℝ)|
      ≤ ∑ l ∈ range j, |joined m (timeSpacetime t) f g (l + 1) / ((l + 1).factorial : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ range j, Real.exp (-(m * t)) * ∫ p, majorant f g p := by
        refine Finset.sum_le_sum fun l _ => ?_
        have h1 := abs_joined_le hm.le hd hf hg (l + 1)
        rw [htime] at h1
        have hfac : (1 : ℝ) ≤ ((l + 1).factorial : ℝ) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [abs_div, abs_of_nonneg (zero_le_one.trans hfac)]
        refine (div_le_self (abs_nonneg _) hfac).trans (h1.trans ?_)
        refine mul_le_mul_of_nonneg_right ?_ hI
        rw [pow_succ]
        exact mul_le_of_le_one_left he0 (pow_le_one₀ he0 he1)
    _ = (j : ℝ) * (∫ p, majorant f g p) * Real.exp (-(m * t)) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        ring

theorem tendsto_joinKernel (hm : 0 ≤ m) {a : Spacetime} (ha : a ≠ 0) (x : Configuration j)
    (y : Configuration k) (i : Fin j) (b : Fin k) :
    Tendsto (fun t : ℝ => joinKernel m (t • a) x y i b) atTop (𝓝 0) := by
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  set u := reflectPoint (point x i) - point y b with hu
  have h1 : Tendsto (fun t : ℝ => t * ‖a‖ - ‖u‖) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_const hna)
  have h2 : Tendsto (fun t : ℝ => ‖reflectPoint (point x i) - (point y b + t • a)‖)
      atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [eventually_ge_atTop 0] with t ht
    have h3 : reflectPoint (point x i) - (point y b + t • a) = u - t • a := by
      rw [hu]
      abel
    have h4 : ‖t • a‖ = t * ‖a‖ := by rw [norm_smul, Real.norm_of_nonneg ht]
    rw [h3, ← h4]
    exact (norm_sub_norm_le (t • a) u).trans_eq (norm_sub_rev _ _)
  exact (tendsto_green_atTop hm).comp ((tendsto_pow_atTop two_ne_zero).comp h2)

theorem tendsto_joined (hm : 0 ≤ m) {a : Spacetime} (ha0 : time a = 0) (ha : a ≠ 0) {f : Test j}
    {g : Test k} (hf : PositiveTimeOrdered f) (hg : PositiveTimeOrdered g) (l : ℕ) :
    Tendsto (fun t : ℝ => joined m (t • a) f g (l + 1)) atTop (𝓝 0) := by
  have ht : ∀ t : ℝ, time (t • a) = 0 := fun t => by
    have h : time (t • a) = t * time a := rfl
    rw [h, ha0, mul_zero]
  have hlim : ∀ p : Configuration j × Configuration k,
      Tendsto (fun t : ℝ => crossAt m (t • a) (l + 1) p.1 p.2 * testPair f g p) atTop
        (𝓝 0) := by
    intro p
    have h1 := tendsto_cross (C₁ := pointKernel m (point p.1)) (C₂ := pointKernel m (point p.2))
      (fun i b => tendsto_joinKernel hm ha p.1 p.2 i b) (l + 1) univ univ
    rw [cross_zero_kernel] at h1
    have h2 := h1.mul_const (testPair f g p)
    rw [zero_mul] at h2
    exact h2
  have h := tendsto_integral_filter_of_dominated_convergence (majorant f g)
    (Eventually.of_forall fun t : ℝ =>
      ((measurable_crossAt (m := m) (t • a) (l + 1)).mul
        (measurable_testPair f g)).aestronglyMeasurable)
    (Eventually.of_forall fun t : ℝ => Eventually.of_forall fun p => by
      have h1 := abs_crossAt_mul_le hm (ht t).ge hf hg (l + 1) p
      rw [ht, mul_zero, neg_zero, Real.exp_zero, one_pow, one_mul] at h1
      exact h1)
    (integrable_majorant hf hg) (Eventually.of_forall hlim)
  rw [integral_zero] at h
  exact h

theorem hierarchy_cluster (hm : 0 < m) (f : Test j) (g : Test k) (a : Spacetime)
    (h : ℝ → Test (j + k)) (hf : PositiveTimeOrdered f) (hg : PositiveTimeOrdered g)
    (ha0 : time a = 0) (ha : a ≠ 0)
    (hh : ∀ t, IsReflectedProduct f (blockTranslate (t • a) g) (h t)) :
    Tendsto (fun t => hierarchy m hm (j + k) (h t)) atTop
      (𝓝 (hierarchy m hm j f * hierarchy m hm k g)) := by
  have ht : ∀ t : ℝ, time (t • a) = 0 := fun t => by
    have h : time (t • a) = t * time a := rfl
    rw [h, ha0, mul_zero]
  have h1 : Tendsto (fun t : ℝ => ∑ l ∈ range j,
      joined m (t • a) f g (l + 1) / ((l + 1).factorial : ℝ)) atTop (𝓝 0) := by
    have h2 := tendsto_finsetSum (range j) fun l _ =>
      (tendsto_joined hm.le ha0 ha hf hg l).div_const ((l + 1).factorial : ℝ)
    simpa using h2
  have h3 := h1.add_const (hierarchy m hm j f * hierarchy m hm k g)
  rw [zero_add] at h3
  refine h3.congr fun t => ?_
  rw [← hierarchy_sub_eq hm (ht t).ge hf hg (hh t), sub_add_cancel]

end PhysProof.FreeSchwinger
