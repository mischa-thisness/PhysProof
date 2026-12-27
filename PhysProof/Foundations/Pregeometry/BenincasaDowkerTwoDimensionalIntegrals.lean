import PhysProof.Foundations.Pregeometry.MyrheimMeyerTwoDimensional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Util.AssertNoSorry

/-! Two-dimensional BD null-square integrals — Exact evaluation of interval-count integrals. -/

noncomputable section
open MeasureTheory Set
open scoped unitInterval ENNReal NNReal Nat

namespace PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalIntegrals

open MyrheimMeyerTwoDimensional

def binomWeight (m k : ℕ) (a : ℝ) : ℝ :=
  if k ≤ m then (Nat.choose m k : ℝ) * a ^ k * (1 - a) ^ (m - k) else 0

def bdKernel2d (m : ℕ) (a : ℝ) : ℝ :=
  -2 * binomWeight m 0 a + 4 * binomWeight m 1 a - 2 * binomWeight m 2 a

def bdAntideriv2d (m : ℕ) (x y : ℝ) : ℝ :=
  match m with
  | 0 => 2 * x - x ^ 2
  | m' + 1 =>
    (1 - x) * (2 * x * (1 - x * y) ^ (m' + 1) -
      ((m' + 1 : ℕ) : ℝ) * x ^ 2 * y * (1 - x * y) ^ m') +
    x ^ 2 * (1 - x * y) ^ (m' + 1)

def bdsExpKernel (ξ : ℝ) : ℝ :=
  (1 - 2 * ξ + ξ ^ 2 / 2) * Real.exp (-ξ)

def bdsExpAntiderivX (r x y : ℝ) : ℝ :=
  ((1 - x) * (2 * x - r * x ^ 2 * y) + x ^ 2) * Real.exp (-(r * x * y))

def bdsExpAntiderivY (r y : ℝ) : ℝ :=
  (1 - r * (1 - y)) * Real.exp (-(r * y))

theorem continuous_binomWeight (m k : ℕ) : Continuous (binomWeight m k) := by
  unfold binomWeight
  split_ifs
  · fun_prop
  · exact continuous_const

theorem continuous_bdKernel2d (m : ℕ) : Continuous (bdKernel2d m) := by
  unfold bdKernel2d
  exact ((continuous_const.mul (continuous_binomWeight m 0)).add
    (continuous_const.mul (continuous_binomWeight m 1))).sub
    (continuous_const.mul (continuous_binomWeight m 2))

theorem continuous_bdsExpKernel : Continuous bdsExpKernel := by
  unfold bdsExpKernel
  fun_prop

theorem binomWeight_nonneg {m k : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    0 ≤ binomWeight m k a := by
  unfold binomWeight
  split_ifs
  · have h1 : 0 ≤ 1 - a := by linarith
    positivity
  · exact le_rfl

theorem binomWeight_le_one {m k : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    binomWeight m k a ≤ 1 := by
  unfold binomWeight
  split_ifs with hkm
  · have h1 : 0 ≤ 1 - a := by linarith
    have hsum : ∑ j ∈ Finset.range (m + 1),
        (Nat.choose m j : ℝ) * a ^ j * (1 - a) ^ (m - j) = 1 := by
      have hbin := add_pow a (1 - a) m
      rw [add_sub_cancel, one_pow] at hbin
      trans (∑ j ∈ Finset.range (m + 1), a ^ j * (1 - a) ^ (m - j) * (Nat.choose m j : ℝ))
      · apply Finset.sum_congr rfl
        intro j _
        ring
      · exact hbin.symm
    have hmem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkm)
    have hle := Finset.single_le_sum
      (f := fun j => (Nat.choose m j : ℝ) * a ^ j * (1 - a) ^ (m - j))
      (fun j _ => by positivity) hmem
    linarith
  · norm_num

theorem bdAntideriv2d_zero (m : ℕ) (y : ℝ) : bdAntideriv2d m 0 y = 0 := by
  cases m <;> simp [bdAntideriv2d]

theorem bdAntideriv2d_one (m : ℕ) (y : ℝ) : bdAntideriv2d m 1 y = (1 - y) ^ m := by
  cases m <;> norm_num [bdAntideriv2d]

theorem hasDerivAt_bdAntideriv2d (m : ℕ) (x y : ℝ) :
    HasDerivAt (fun t => bdAntideriv2d m t y) ((1 - x) * (-bdKernel2d m (x * y))) x := by
  rcases m with _ | _ | m'
  · have hd := ((hasDerivAt_id' x).const_mul 2).fun_sub (hasDerivAt_pow 2 x)
    refine hd.congr_deriv ?_
    simp [bdKernel2d, binomWeight]
    ring
  · have hp : (fun t : ℝ => bdAntideriv2d 1 t y) =
        fun t : ℝ => 2 * t - t ^ 2 - 3 * y * t ^ 2 + 2 * y * t ^ 3 := by
      ext t
      simp only [bdAntideriv2d]
      push_cast
      ring
    rw [hp]
    have hd := ((((hasDerivAt_id' x).const_mul 2).fun_sub (hasDerivAt_pow 2 x)).fun_sub
      ((hasDerivAt_pow 2 x).const_mul (3 * y))).fun_add
      ((hasDerivAt_pow 3 x).const_mul (2 * y))
    refine hd.congr_deriv ?_
    simp [bdKernel2d, binomWeight]
    ring
  · have hu : HasDerivAt (fun t : ℝ => 1 - t * y) (0 - 1 * y) x :=
      (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).mul_const y)
    have hp1 := hu.fun_pow (m' + 2)
    have hp2 := hu.fun_pow (m' + 1)
    have hA := ((hasDerivAt_id' x).const_mul 2).fun_mul hp1
    have hcoeff := ((hasDerivAt_pow 2 x).const_mul ((m' + 2 : ℕ) : ℝ)).mul_const y
    have hB := hcoeff.fun_mul hp2
    have hAB := hA.fun_sub hB
    have h1mx := (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
    have hLeft := h1mx.fun_mul hAB
    have hRight := (hasDerivAt_pow 2 x).fun_mul hp1
    have hTot := hLeft.fun_add hRight
    refine hTot.congr_deriv ?_
    have hchoose2 : (Nat.choose (m' + 2) 2 : ℝ) * 2 =
        ((m' + 2 : ℕ) : ℝ) * ((m' + 1 : ℕ) : ℝ) := by
      have hnat : Nat.choose (m' + 2) 2 * 2 = (m' + 2) * (m' + 1) := by
        rw [Nat.choose_two_right, show m' + 2 - 1 = m' + 1 by omega]
        have heven : 2 ∣ (m' + 2) * (m' + 1) := by
          rcases Nat.even_or_odd m' with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
          · exact ⟨(2 * k + 3) * (k + 1), by ring⟩
        exact Nat.div_mul_cancel heven
      exact_mod_cast hnat
    have hker : bdKernel2d (m' + 2) (x * y) =
        -2 * (1 - x * y) ^ (m' + 2) +
        4 * (((m' + 2 : ℕ) : ℝ) * (x * y) * (1 - x * y) ^ (m' + 1)) -
        ((m' + 2 : ℕ) : ℝ) * ((m' + 1 : ℕ) : ℝ) * (x * y) ^ 2 * (1 - x * y) ^ m' := by
      simp only [bdKernel2d, binomWeight, Nat.zero_le, ↓reduceIte, Nat.choose_zero_right,
        Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
        show 1 ≤ m' + 2 by omega, Nat.choose_one_right, pow_one,
        show 2 ≤ m' + 2 by omega, Nat.add_sub_cancel,
        show m' + 2 - 1 = m' + 1 by omega]
      have h2c : 2 * ((Nat.choose (m' + 2) 2 : ℝ) * (x * y) ^ 2 * (1 - x * y) ^ m') =
          ((m' + 2 : ℕ) : ℝ) * ((m' + 1 : ℕ) : ℝ) * (x * y) ^ 2 * (1 - x * y) ^ m' := by
        calc
          2 * ((Nat.choose (m' + 2) 2 : ℝ) * (x * y) ^ 2 * (1 - x * y) ^ m')
              = ((Nat.choose (m' + 2) 2 : ℝ) * 2) * (x * y) ^ 2 * (1 - x * y) ^ m' := by ring
          _ = ((m' + 2 : ℕ) : ℝ) * ((m' + 1 : ℕ) : ℝ) * (x * y) ^ 2 * (1 - x * y) ^ m' := by
              rw [hchoose2]
      linarith
    rw [hker]
    have hm1 : m' + 2 - 1 = m' + 1 := by omega
    have hm0 : m' + 1 - 1 = m' := by omega
    simp only [hm1, hm0, Nat.reduceSub, pow_one]
    ring

theorem integral_bdKernel2d_inner (m : ℕ) (y : ℝ) :
    (∫ x in (0 : ℝ)..1, (1 - x) * bdKernel2d m (x * y)) = -((1 - y) ^ m) := by
  have hcont : Continuous (fun x : ℝ => (1 - x) * (-bdKernel2d m (x * y))) := by
    have h1 : Continuous (fun x : ℝ => bdKernel2d m (x * y)) :=
      (continuous_bdKernel2d m).comp (continuous_id.mul continuous_const)
    exact (continuous_const.sub continuous_id).mul h1.neg
  have hftc : (∫ x in (0 : ℝ)..1, (1 - x) * (-bdKernel2d m (x * y))) =
      bdAntideriv2d m 1 y - bdAntideriv2d m 0 y :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_bdAntideriv2d m x y)
      (hcont.intervalIntegrable 0 1)
  rw [bdAntideriv2d_one, bdAntideriv2d_zero, sub_zero] at hftc
  have hneg : (∫ x in (0 : ℝ)..1, (1 - x) * (-bdKernel2d m (x * y))) =
      -(∫ x in (0 : ℝ)..1, (1 - x) * bdKernel2d m (x * y)) := by
    simp_rw [mul_neg, intervalIntegral.integral_neg]
  linarith

theorem integral_one_sub_pow (m : ℕ) :
    (∫ y in (0 : ℝ)..1, (1 - y) ^ (m + 1)) = (1 : ℝ) / ((m : ℝ) + 2) := by
  have hpos : ((m : ℝ) + 2) ≠ 0 := by positivity
  have hd : ∀ y : ℝ, HasDerivAt (fun t : ℝ => -((1 - t) ^ (m + 2) / ((m : ℝ) + 2)))
      ((1 - y) ^ (m + 1)) y := by
    intro y
    have h1 := (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id' y)
    have h2 := ((h1.fun_pow (m + 2)).div_const ((m : ℝ) + 2)).fun_neg
    refine h2.congr_deriv ?_
    have hcast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
    have hsub : m + 2 - 1 = m + 1 := by omega
    rw [hcast, hsub]
    field_simp [hpos]
    ring
  have hcont : Continuous (fun y : ℝ => (1 - y) ^ (m + 1)) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => hd y) (hcont.intervalIntegrable 0 1)
  rw [hftc]
  simp only [sub_self, zero_pow (by omega : m + 2 ≠ 0), zero_div, neg_zero, sub_zero, one_pow,
    sub_neg_eq_add, zero_add]

theorem integral_bdKernel2d_double (m : ℕ) :
    (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
      (1 - x) * (1 - y) * bdKernel2d m (x * y)) = -((1 : ℝ) / ((m : ℝ) + 2)) := by
  have hinner : ∀ y : ℝ,
      (∫ x in (0 : ℝ)..1, (1 - x) * (1 - y) * bdKernel2d m (x * y)) =
        -((1 - y) ^ (m + 1)) := by
    intro y
    have heq : (fun x : ℝ => (1 - x) * (1 - y) * bdKernel2d m (x * y)) =
        fun x : ℝ => (1 - y) * ((1 - x) * bdKernel2d m (x * y)) := by
      ext x; ring
    rw [heq, intervalIntegral.integral_const_mul, integral_bdKernel2d_inner]
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_neg, integral_one_sub_pow]

theorem hasDerivAt_bdsExpAntiderivX (r x y : ℝ) :
    HasDerivAt (fun t => bdsExpAntiderivX r t y)
      (2 * (1 - x) * bdsExpKernel (r * x * y)) x := by
  unfold bdsExpAntiderivX
  have h1 := (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
  have h2 := ((hasDerivAt_id' x).const_mul 2).fun_sub
    (((hasDerivAt_pow 2 x).const_mul r).mul_const y)
  have hpoly := (h1.fun_mul h2).fun_add (hasDerivAt_pow 2 x)
  have hexp := ((((hasDerivAt_id' x).const_mul r).mul_const y).fun_neg).exp
  refine (hpoly.fun_mul hexp).congr_deriv ?_
  unfold bdsExpKernel
  simp only [Nat.reduceSub, pow_one]
  ring

theorem integral_bdsExpKernel_inner (r y : ℝ) :
    (∫ x in (0 : ℝ)..1, 2 * (1 - x) * bdsExpKernel (r * x * y)) = Real.exp (-(r * y)) := by
  have hcont : Continuous (fun x : ℝ => 2 * (1 - x) * bdsExpKernel (r * x * y)) := by
    have h1 : Continuous (fun x : ℝ => bdsExpKernel (r * x * y)) :=
      continuous_bdsExpKernel.comp ((continuous_const.mul continuous_id).mul continuous_const)
    exact (continuous_const.mul (continuous_const.sub continuous_id)).mul h1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_bdsExpAntiderivX r x y) (hcont.intervalIntegrable 0 1)
  rw [hftc]
  simp [bdsExpAntiderivX]

theorem hasDerivAt_bdsExpAntiderivY (r y : ℝ) :
    HasDerivAt (fun t => bdsExpAntiderivY r t) (r ^ 2 * (1 - y) * Real.exp (-(r * y))) y := by
  unfold bdsExpAntiderivY
  have ha := (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id' y)
  have h1 := (hasDerivAt_const y (1 : ℝ)).fun_sub (ha.const_mul r)
  have h2 := (((hasDerivAt_id' y).const_mul r).fun_neg).exp
  refine (h1.fun_mul h2).congr_deriv ?_
  ring

theorem integral_bds2011_kernel (r : ℝ) :
    r - 2 * r ^ 2 * (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
      (1 - x) * (1 - y) * bdsExpKernel (r * x * y)) = 1 - Real.exp (-r) := by
  have hinner : ∀ y : ℝ,
      2 * (∫ x in (0 : ℝ)..1, (1 - x) * (1 - y) * bdsExpKernel (r * x * y)) =
        (1 - y) * Real.exp (-(r * y)) := by
    intro y
    have heq : (fun x : ℝ => (1 - x) * (1 - y) * bdsExpKernel (r * x * y)) =
        fun x : ℝ => (1 - y) / 2 * (2 * (1 - x) * bdsExpKernel (r * x * y)) := by
      ext x; ring
    rw [heq, intervalIntegral.integral_const_mul, integral_bdsExpKernel_inner]
    ring
  have houter : 2 * r ^ 2 * (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
      (1 - x) * (1 - y) * bdsExpKernel (r * x * y)) =
      ∫ y in (0 : ℝ)..1, r ^ 2 * (1 - y) * Real.exp (-(r * y)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    calc
      2 * r ^ 2 * (∫ x in (0 : ℝ)..1, (1 - x) * (1 - y) * bdsExpKernel (r * x * y))
          = r ^ 2 * (2 * (∫ x in (0 : ℝ)..1, (1 - x) * (1 - y) * bdsExpKernel (r * x * y))) := by
            ring
      _ = r ^ 2 * ((1 - y) * Real.exp (-(r * y))) := by rw [hinner y]
      _ = r ^ 2 * (1 - y) * Real.exp (-(r * y)) := by ring
  rw [houter]
  have hcont : Continuous (fun y : ℝ => r ^ 2 * (1 - y) * Real.exp (-(r * y))) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => hasDerivAt_bdsExpAntiderivY r y) (hcont.intervalIntegrable 0 1)
  rw [hftc]
  simp [bdsExpAntiderivY]
  ring

theorem integral_unitInterval_eq (f : ℝ → ℝ) :
    (∫ u : I, f (u : ℝ)) = ∫ u in (0 : ℝ)..1, f u := by
  have h1 : (∫ u : I, f (u : ℝ)) = ∫ x in Set.Icc (0 : ℝ) 1, f x :=
    unitInterval.measurePreserving_subtypeVal.integral_comp
      (MeasurableEmbedding.subtypeVal measurableSet_Icc) f
  rw [h1, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]

theorem integral_triangle_sub_eq {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ p : I × I, if p.1 < p.2 then g ((p.2 : ℝ) - p.1) else 0) =
      ∫ x in (0 : ℝ)..1, (1 - x) * g x := by
  have hbound : ∃ C : ℝ, ∀ p : I × I,
      ‖if p.1 < p.2 then g ((p.2 : ℝ) - p.1) else 0‖ ≤ C := by
    have hcomp : IsCompact (Set.Icc (-1 : ℝ) 1) := isCompact_Icc
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hg.continuousOn
    refine ⟨max C 0, fun p => ?_⟩
    split_ifs
    · have hmem : (p.2 : ℝ) - p.1 ∈ Set.Icc (-1 : ℝ) 1 := by
        have h1 := p.1.property
        have h2 := p.2.property
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      exact (hC _ hmem).trans (le_max_left _ _)
    · simp
  obtain ⟨C, hC⟩ := hbound
  have hmeas : Measurable (fun p : I × I => if p.1 < p.2 then g ((p.2 : ℝ) - p.1) else 0) := by
    have hlt : MeasurableSet {p : I × I | p.1 < p.2} :=
      measurableSet_lt measurable_fst measurable_snd
    have hgcomp : Measurable (fun p : I × I => g ((p.2 : ℝ) - p.1)) :=
      hg.measurable.comp ((continuous_subtypeVal.comp continuous_snd).sub
        (continuous_subtypeVal.comp continuous_fst)).measurable
    exact Measurable.ite hlt hgcomp measurable_const
  have hint : Integrable (fun p : I × I => if p.1 < p.2 then g ((p.2 : ℝ) - p.1) else 0)
      ((volume : Measure I).prod (volume : Measure I)) :=
    (integrable_const C).mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall hC)
  rw [Measure.volume_eq_prod, integral_prod _ hint]
  have hinner : ∀ u : I,
      (∫ v : I, if u < v then g ((v : ℝ) - u) else 0) =
        ∫ x in (0 : ℝ)..(1 - (u : ℝ)), g x := by
    intro u
    have hrew : (fun v : I => if u < v then g ((v : ℝ) - u) else 0) =
        fun v : I => (Set.Ioi (u : ℝ)).indicator (fun t => g (t - u)) (v : ℝ) := by
      ext v
      simp [Set.indicator]
    rw [hrew, integral_unitInterval_eq,
      intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
    have hinter : Set.Ioi (u : ℝ) ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc (u : ℝ) 1 := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
      have hu0 := u.property.1
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, lt_of_le_of_lt hu0 h1, h2⟩
    rw [hinter, ← intervalIntegral.integral_of_le u.property.2]
    have hcomp := intervalIntegral.integral_comp_sub_right (f := g) (a := (u : ℝ)) (b := 1) (u : ℝ)
    simpa only [sub_self] using hcomp
  simp_rw [hinner]
  rw [integral_unitInterval_eq (fun u : ℝ => ∫ x in (0 : ℝ)..(1 - u), g x)]
  set G : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, g x
  set K : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, x * g x
  have hG : ∀ t : ℝ, HasDerivAt G (g t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hK : ∀ t : ℝ, HasDerivAt K (t * g t) t := fun t => by
    have hxg : Continuous (fun x : ℝ => x * g x) := continuous_id.mul hg
    exact intervalIntegral.integral_hasDerivAt_right (hxg.intervalIntegrable 0 t)
      (hxg.stronglyMeasurableAtFilter _ _) hxg.continuousAt
  have hF : ∀ u : ℝ, HasDerivAt (fun t => (t - 1) * G (1 - t) + K (1 - t)) (G (1 - u)) u := by
    intro u
    have h1mu : HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) u :=
      (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)
    have hGu := (hG (1 - u)).comp u h1mu
    have hKu := (hK (1 - u)).comp u h1mu
    have hum1 := (hasDerivAt_id' u).fun_sub (hasDerivAt_const u (1 : ℝ))
    refine ((hum1.fun_mul hGu).fun_add hKu).congr_deriv ?_
    dsimp
    ring
  have hGcont : Continuous (fun u : ℝ => G (1 - u)) :=
    (continuous_iff_continuousAt.mpr fun t => (hG t).continuousAt).comp
      (continuous_const.sub continuous_id)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hF u) (hGcont.intervalIntegrable 0 1)
  change (∫ u in (0 : ℝ)..1, G (1 - u)) = _
  rw [hftc]
  simp only [sub_self, zero_mul, zero_add, zero_sub, neg_one_mul, neg_add_rev, neg_neg, sub_zero,
    G, K, intervalIntegral.integral_same]
  have hxg : Continuous (fun x : ℝ => x * g x) := continuous_id.mul hg
  have hsub : (∫ x in (0 : ℝ)..1, g x) - (∫ x in (0 : ℝ)..1, x * g x) =
      ∫ x in (0 : ℝ)..1, (1 - x) * g x := by
    rw [← intervalIntegral.integral_sub (hg.intervalIntegrable 0 1) (hxg.intervalIntegrable 0 1)]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  linarith

theorem integral_nullPair_eq_double {H : ℝ × ℝ → ℝ} (hH : Continuous H) :
    (∫ pq : NullPoint × NullPoint,
      if pq.1.1 < pq.2.1 ∧ pq.1.2 < pq.2.2 then
        H ((pq.2.1 : ℝ) - pq.1.1, (pq.2.2 : ℝ) - pq.1.2)
      else 0) =
    ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (1 - x) * (1 - y) * H (x, y) := by
  let F : NullPoint × NullPoint → ℝ := fun pq =>
    if pq.1.1 < pq.1.2 ∧ pq.2.1 < pq.2.2 then
      H ((pq.1.2 : ℝ) - pq.1.1, (pq.2.2 : ℝ) - pq.2.1)
    else 0
  have hmeasF : Measurable F := by
    have hset : MeasurableSet {pq : NullPoint × NullPoint | pq.1.1 < pq.1.2 ∧ pq.2.1 < pq.2.2} :=
      (measurableSet_lt (by fun_prop) (by fun_prop)).inter
        (measurableSet_lt (by fun_prop) (by fun_prop))
    have hHc : Measurable (fun pq : NullPoint × NullPoint =>
        H ((pq.1.2 : ℝ) - pq.1.1, (pq.2.2 : ℝ) - pq.2.1)) :=
      hH.measurable.comp
        (((continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)).sub
          (continuous_subtypeVal.comp (continuous_fst.comp continuous_fst))).prodMk
        ((continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)).sub
          (continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)))).measurable
    exact Measurable.ite hset hHc measurable_const
  have hshuf : (∫ pq : NullPoint × NullPoint,
      if pq.1.1 < pq.2.1 ∧ pq.1.2 < pq.2.2 then
        H ((pq.2.1 : ℝ) - pq.1.1, (pq.2.2 : ℝ) - pq.1.2)
      else 0) = ∫ pq : NullPoint × NullPoint, F pq := by
    have hmap := integral_map_of_stronglyMeasurable
      (μ := (volume : Measure (NullPoint × NullPoint)))
      shuffle_preserving.measurable hmeasF.stronglyMeasurable
    rw [shuffle_preserving.map_eq] at hmap
    exact hmap.symm
  rw [hshuf]
  have hbound : ∃ C : ℝ, ∀ pq : NullPoint × NullPoint, ‖F pq‖ ≤ C := by
    have hcomp : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hH.continuousOn
    refine ⟨max C 0, fun pq => ?_⟩
    dsimp [F]
    split_ifs
    · have hmem : ((pq.1.2 : ℝ) - pq.1.1, (pq.2.2 : ℝ) - pq.2.1) ∈
          Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
        constructor <;> constructor <;>
          linarith [pq.1.1.property.1, pq.1.1.property.2, pq.1.2.property.1, pq.1.2.property.2,
            pq.2.1.property.1, pq.2.1.property.2, pq.2.2.property.1, pq.2.2.property.2]
      exact (hC _ hmem).trans (le_max_left _ _)
    · simp
  obtain ⟨C, hC⟩ := hbound
  have hintF : Integrable F ((volume : Measure NullPoint).prod (volume : Measure NullPoint)) :=
    (integrable_const C).mono' hmeasF.aestronglyMeasurable (Filter.Eventually.of_forall hC)
  rw [Measure.volume_eq_prod, integral_prod_symm _ hintF]
  have hinner : ∀ q : NullPoint,
      (∫ p : NullPoint, F (p, q)) =
        if q.1 < q.2 then
          ∫ x in (0 : ℝ)..1, (1 - x) * H (x, (q.2 : ℝ) - q.1)
        else 0 := by
    intro q
    by_cases hq : q.1 < q.2
    · simp only [F, hq, and_true, ↓reduceIte]
      have hcontx : Continuous (fun x : ℝ => H (x, (q.2 : ℝ) - q.1)) :=
        hH.comp (continuous_id.prodMk continuous_const)
      exact integral_triangle_sub_eq hcontx
    · simp [F, hq]
  simp_rw [hinner]
  let gY : ℝ → ℝ := fun y => ∫ x in (0 : ℝ)..1, (1 - x) * H (x, y)
  have hgY : Continuous gY := by
    have hcont2 : Continuous (fun p : ℝ × ℝ => (1 - p.2) * H (p.2, p.1)) :=
      (continuous_const.sub continuous_snd).mul
        (hH.comp (continuous_snd.prodMk continuous_fst))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont2 0 1
  rw [integral_triangle_sub_eq hgY]
  apply intervalIntegral.integral_congr
  intro y _
  dsimp [gY]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  ring

theorem integral_nullPair_bdKernel2d (m : ℕ) :
    (∫ pq : NullPoint × NullPoint,
      if pq.1.1 < pq.2.1 ∧ pq.1.2 < pq.2.2 then
        bdKernel2d m (((pq.2.1 : ℝ) - pq.1.1) * ((pq.2.2 : ℝ) - pq.1.2))
      else 0) = -((1 : ℝ) / ((m : ℝ) + 2)) := by
  have hH : Continuous (fun p : ℝ × ℝ => bdKernel2d m (p.1 * p.2)) :=
    (continuous_bdKernel2d m).comp (continuous_fst.mul continuous_snd)
  rw [integral_nullPair_eq_double hH]
  exact integral_bdKernel2d_double m

theorem integral_nullPair_binomWeight (m k : ℕ) :
    (∫ pq : NullPoint × NullPoint,
      if pq.1.1 < pq.2.1 ∧ pq.1.2 < pq.2.2 then
        binomWeight m k (((pq.2.1 : ℝ) - pq.1.1) * ((pq.2.2 : ℝ) - pq.1.2))
      else 0) =
    ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
      (1 - x) * (1 - y) * binomWeight m k (x * y) := by
  have hH : Continuous (fun p : ℝ × ℝ => binomWeight m k (p.1 * p.2)) :=
    (continuous_binomWeight m k).comp (continuous_fst.mul continuous_snd)
  exact integral_nullPair_eq_double hH

theorem integral_unitSquare_eq_double {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    (∫ p : I × I, F ((p.1 : ℝ), (p.2 : ℝ))) =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, F (x, y) := by
  have hcont : Continuous (fun p : I × I => F ((p.1 : ℝ), (p.2 : ℝ))) :=
    hF.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))
  have hint : Integrable (fun p : I × I => F ((p.1 : ℝ), (p.2 : ℝ)))
      ((volume : Measure I).prod (volume : Measure I)) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [Measure.volume_eq_prod, integral_prod_symm _ hint]
  have hinner : ∀ y : I,
      (∫ x : I, F ((x : ℝ), (y : ℝ))) = ∫ x in (0 : ℝ)..1, F (x, (y : ℝ)) := fun y =>
    integral_unitInterval_eq (fun x : ℝ => F (x, (y : ℝ)))
  simp_rw [hinner]
  exact integral_unitInterval_eq (fun y : ℝ => ∫ x in (0 : ℝ)..1, F (x, y))

theorem hasSum_poisson_binomWeight (r : ℝ≥0) (k : ℕ) (a : ℝ) :
    HasSum (fun m : ℕ =>
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 2) / ((m + 2).factorial : ℝ)) *
        (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * binomWeight m k a))
      ((r : ℝ) ^ 2 * (((r : ℝ) * a) ^ k / (k.factorial : ℝ) * Real.exp (-((r : ℝ) * a)))) := by
  let f : ℕ → ℝ := fun m =>
    (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 2) / ((m + 2).factorial : ℝ)) *
      (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * binomWeight m k a)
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
    ((r : ℝ) ^ 2 * Real.exp (-(r : ℝ)) * (((r : ℝ) * a) ^ k / (k.factorial : ℝ)))
  have htarget : (r : ℝ) ^ 2 * Real.exp (-(r : ℝ)) * (((r : ℝ) * a) ^ k / (k.factorial : ℝ)) *
      Real.exp ((r : ℝ) * (1 - a)) =
      (r : ℝ) ^ 2 * (((r : ℝ) * a) ^ k / (k.factorial : ℝ) * Real.exp (-((r : ℝ) * a))) := by
    have hexp_mul : Real.exp (-(r : ℝ)) * Real.exp ((r : ℝ) * (1 - a)) =
        Real.exp (-((r : ℝ) * a)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      (r : ℝ) ^ 2 * Real.exp (-(r : ℝ)) * (((r : ℝ) * a) ^ k / (k.factorial : ℝ)) *
          Real.exp ((r : ℝ) * (1 - a))
          = (r : ℝ) ^ 2 * (((r : ℝ) * a) ^ k / (k.factorial : ℝ) *
              (Real.exp (-(r : ℝ)) * Real.exp ((r : ℝ) * (1 - a)))) := by ring
      _ = (r : ℝ) ^ 2 * (((r : ℝ) * a) ^ k / (k.factorial : ℝ) *
            Real.exp (-((r : ℝ) * a))) := by rw [hexp_mul]
  rw [htarget] at hscaled
  refine hscaled.congr_fun fun j => ?_
  dsimp [f, binomWeight]
  have hle : k ≤ j + k := Nat.le_add_left k j
  rw [ite_eq_left hle, Nat.add_sub_cancel]
  have hfact : ((j + k + 2).factorial : ℝ) =
      ((j + k + 2 : ℕ) : ℝ) * ((j + k + 1 : ℕ) : ℝ) * ((j + k).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hchoose : (Nat.choose (j + k) k : ℝ) * (k.factorial : ℝ) * (j.factorial : ℝ) =
      ((j + k).factorial : ℝ) := by
    have hnat : Nat.choose (j + k) k * k.factorial * j.factorial = (j + k).factorial := by
      simpa [Nat.add_sub_cancel] using Nat.choose_mul_factorial_mul_factorial hle
    exact_mod_cast hnat
  have hne1 : ((j + k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne2 : ((j + k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hnek : (k.factorial : ℝ) ≠ 0 := by positivity
  have hnej : (j.factorial : ℝ) ≠ 0 := by positivity
  have hnejk : ((j + k).factorial : ℝ) ≠ 0 := by positivity
  have hchoose_eq : (Nat.choose (j + k) k : ℝ) =
      ((j + k).factorial : ℝ) / ((k.factorial : ℝ) * (j.factorial : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero hnek hnej)]
    linarith [hchoose]
  rw [hfact, hchoose_eq]
  have hpow : (r : ℝ) ^ (j + k + 2) = (r : ℝ) ^ 2 * (r : ℝ) ^ k * (r : ℝ) ^ j := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [hpow, mul_pow, mul_pow]
  field_simp [hne1, hne2, hnek, hnej, hnejk]

theorem tsum_integral_poisson_binomWeight (r : ℝ≥0) (k : ℕ) :
    (∑' m : ℕ,
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 2) / ((m + 2).factorial : ℝ)) *
        (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
          ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
            (1 - x) * (1 - y) * binomWeight m k (x * y))) =
    (r : ℝ) ^ 2 * ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
      (1 - x) * (1 - y) * (((r : ℝ) * (x * y)) ^ k / (k.factorial : ℝ) *
        Real.exp (-((r : ℝ) * (x * y)))) := by
  let term : ℕ → I × I → ℝ := fun m p =>
    (1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ)) *
      ((Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 2) / ((m + 2).factorial : ℝ)) *
        (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * binomWeight m k ((p.1 : ℝ) * (p.2 : ℝ))))
  have hcont_term : ∀ m : ℕ, Continuous (term m) := by
    intro m
    have h1 : Continuous (fun p : I × I => (1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ))) := by fun_prop
    have h2 : Continuous (fun p : I × I => binomWeight m k ((p.1 : ℝ) * (p.2 : ℝ))) :=
      (continuous_binomWeight m k).comp
        ((continuous_subtypeVal.comp continuous_fst).mul
          (continuous_subtypeVal.comp continuous_snd))
    exact h1.mul (continuous_const.mul (continuous_const.mul h2))
  have hint_term : ∀ m : ℕ, Integrable (term m) (volume : Measure (I × I)) := fun m =>
    (hcont_term m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hterm_eq : ∀ m : ℕ,
      (∫ p : I × I, term m p) =
        (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 2) / ((m + 2).factorial : ℝ)) *
          (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
            ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
              (1 - x) * (1 - y) * binomWeight m k (x * y)) := by
    intro m
    let F : ℝ × ℝ → ℝ := fun p =>
      (1 - p.1) * (1 - p.2) *
        ((Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 2) / ((m + 2).factorial : ℝ)) *
          (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * binomWeight m k (p.1 * p.2)))
    have hF : Continuous F := by
      have h1 : Continuous (fun p : ℝ × ℝ => (1 - p.1) * (1 - p.2)) := by fun_prop
      have h2 : Continuous (fun p : ℝ × ℝ => binomWeight m k (p.1 * p.2)) :=
        (continuous_binomWeight m k).comp (continuous_fst.mul continuous_snd)
      exact h1.mul (continuous_const.mul (continuous_const.mul h2))
    change (∫ p : I × I, F ((p.1 : ℝ), (p.2 : ℝ))) = _
    rw [integral_unitSquare_eq_double hF]
    have hinner : ∀ y : ℝ,
        (∫ x in (0 : ℝ)..1, F (x, y)) =
          (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 2) / ((m + 2).factorial : ℝ)) *
            (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
              ∫ x in (0 : ℝ)..1, (1 - x) * (1 - y) * binomWeight m k (x * y)) := by
      intro y
      have heq : (fun x : ℝ => F (x, y)) = fun x : ℝ =>
          ((Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 2) / ((m + 2).factorial : ℝ)) *
            (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))) *
          ((1 - x) * (1 - y) * binomWeight m k (x * y)) := by
        ext x; dsimp [F]; ring
      rw [heq, intervalIntegral.integral_const_mul, mul_assoc]
    simp_rw [hinner]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hbound : ∀ m : ℕ, (∫ p : I × I, ‖term m p‖) ≤
      (r : ℝ) ^ 2 * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ)) := by
    intro m
    have hle : ∀ p : I × I, ‖term m p‖ ≤
        (r : ℝ) ^ 2 * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ)) := by
      intro p
      have h10 : 0 ≤ (p.1 : ℝ) := p.1.property.1
      have h11 : (p.1 : ℝ) ≤ 1 := p.1.property.2
      have h20 : 0 ≤ (p.2 : ℝ) := p.2.property.1
      have h21 : (p.2 : ℝ) ≤ 1 := p.2.property.2
      have ha0 : 0 ≤ (p.1 : ℝ) * (p.2 : ℝ) := mul_nonneg h10 h20
      have ha1 : (p.1 : ℝ) * (p.2 : ℝ) ≤ 1 := by nlinarith
      have hbw0 : 0 ≤ binomWeight m k ((p.1 : ℝ) * (p.2 : ℝ)) := binomWeight_nonneg ha0 ha1
      have hbw1 : binomWeight m k ((p.1 : ℝ) * (p.2 : ℝ)) ≤ 1 := binomWeight_le_one ha0 ha1
      have hw0 : 0 ≤ (1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ)) := by nlinarith
      have hw1 : (1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ)) ≤ 1 := by nlinarith
      have hcoef : (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 2) / ((m + 2).factorial : ℝ)) *
          (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) =
          (r : ℝ) ^ 2 * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ)) := by
        have hfact : ((m + 2).factorial : ℝ) =
            ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.factorial_succ]
          push_cast
          ring
        have hne1 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have hne2 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hnem : (m.factorial : ℝ) ≠ 0 := by positivity
        rw [hfact, pow_add]
        field_simp [hne1, hne2, hnem]
      have hnonneg : 0 ≤ term m p := by
        dsimp [term]
        have hr0 : (0 : ℝ) ≤ r := r.coe_nonneg
        positivity
      rw [Real.norm_of_nonneg hnonneg]
      have hrew : term m p =
          ((1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ)) * binomWeight m k ((p.1 : ℝ) * (p.2 : ℝ))) *
          ((r : ℝ) ^ 2 * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ))) := by
        dsimp [term]
        rw [← hcoef]
        ring
      rw [hrew]
      have hprod_le : (1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ)) *
          binomWeight m k ((p.1 : ℝ) * (p.2 : ℝ)) ≤ 1 := by
        nlinarith
      have hr0 : (0 : ℝ) ≤ r := r.coe_nonneg
      have hc0 : 0 ≤ (r : ℝ) ^ 2 * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ)) := by
        positivity
      nlinarith
    calc
      (∫ p : I × I, ‖term m p‖) ≤
          ∫ _ : I × I, (r : ℝ) ^ 2 * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ)) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall hle)
      _ = (r : ℝ) ^ 2 * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ)) := by
        simp [integral_const]
  have hsumb : Summable (fun m : ℕ =>
      (r : ℝ) ^ 2 * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ))) := by
    have hexp : Summable (fun m : ℕ => (r : ℝ) ^ m / (m.factorial : ℝ)) :=
      (NormedSpace.expSeries_div_hasSum_exp (r : ℝ)).summable
    have hmul := hexp.mul_left ((r : ℝ) ^ 2 * Real.exp (-(r : ℝ)))
    refine hmul.congr fun m => ?_
    ring
  have hsum_norm : Summable (fun m : ℕ => ∫ p : I × I, ‖term m p‖) :=
    Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _) hbound hsumb
  have hswap := (hasSum_integral_of_summable_integral_norm hint_term hsum_norm).tsum_eq
  simp_rw [← hterm_eq]
  rw [hswap]
  have htsum_pt : ∀ p : I × I,
      (∑' m : ℕ, term m p) =
        (r : ℝ) ^ 2 * ((1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ)) *
          (((r : ℝ) * ((p.1 : ℝ) * (p.2 : ℝ))) ^ k / (k.factorial : ℝ) *
            Real.exp (-((r : ℝ) * ((p.1 : ℝ) * (p.2 : ℝ)))))) := by
    intro p
    have hhs := (hasSum_poisson_binomWeight r k ((p.1 : ℝ) * (p.2 : ℝ))).mul_left
      ((1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ)))
    rw [hhs.tsum_eq]
    ring
  simp_rw [htsum_pt]
  let G : ℝ × ℝ → ℝ := fun p =>
    (1 - p.1) * (1 - p.2) *
      (((r : ℝ) * (p.1 * p.2)) ^ k / (k.factorial : ℝ) * Real.exp (-((r : ℝ) * (p.1 * p.2))))
  have hG : Continuous G := by
    dsimp [G]
    fun_prop
  rw [integral_const_mul]
  exact congrArg ((r : ℝ) ^ 2 * ·) (integral_unitSquare_eq_double hG)

assert_no_sorry integral_bdKernel2d_inner
assert_no_sorry integral_bdKernel2d_double
assert_no_sorry integral_bds2011_kernel
assert_no_sorry integral_triangle_sub_eq
assert_no_sorry integral_nullPair_eq_double
assert_no_sorry integral_nullPair_bdKernel2d
assert_no_sorry integral_nullPair_binomWeight
assert_no_sorry hasSum_poisson_binomWeight
assert_no_sorry tsum_integral_poisson_binomWeight

assert_pure_kernel binomWeight
assert_pure_kernel bdKernel2d
assert_pure_kernel bdAntideriv2d
assert_pure_kernel bdsExpKernel
assert_pure_kernel bdsExpAntiderivX
assert_pure_kernel bdsExpAntiderivY
assert_pure_kernel continuous_binomWeight
assert_pure_kernel continuous_bdKernel2d
assert_pure_kernel continuous_bdsExpKernel
assert_pure_kernel binomWeight_nonneg
assert_pure_kernel binomWeight_le_one
assert_pure_kernel hasDerivAt_bdAntideriv2d
assert_pure_kernel integral_bdKernel2d_inner
assert_pure_kernel integral_one_sub_pow
assert_pure_kernel integral_bdKernel2d_double
assert_pure_kernel hasDerivAt_bdsExpAntiderivX
assert_pure_kernel integral_bdsExpKernel_inner
assert_pure_kernel hasDerivAt_bdsExpAntiderivY
assert_pure_kernel integral_bds2011_kernel
assert_pure_kernel integral_unitInterval_eq
assert_pure_kernel integral_triangle_sub_eq
assert_pure_kernel integral_nullPair_eq_double
assert_pure_kernel integral_nullPair_bdKernel2d
assert_pure_kernel integral_nullPair_binomWeight
assert_pure_kernel integral_unitSquare_eq_double
assert_pure_kernel hasSum_poisson_binomWeight
assert_pure_kernel tsum_integral_poisson_binomWeight

end PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalIntegrals
