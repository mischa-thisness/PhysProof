import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import PhysProof.Physics.QFT.Constructive.LatticeContinuumSymmetry
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Util.AssertNoSorry

/-! Lattice Riemann sums of Schwartz functions — They converge to the integral as the spacing goes to zero, with a Schwartz seminorm bound uniform in the spacing for spacings at most 1. -/

open Filter Topology SchwartzMap MeasureTheory

namespace PhysProof.Constructive.LatticeContinuum

variable {d : ℕ}

noncomputable def latticeCell (a : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ :=
  fun i => ⌊x i / a⌋

theorem measurable_latticeCell (a : ℝ) : Measurable (latticeCell (d := d) a) := by
  refine measurable_pi_iff.2 fun i => ?_
  have h : Continuous fun x : EuclideanSpace ℝ (Fin d) => x i / a := by fun_prop
  exact Int.measurable_floor.comp h.measurable

theorem volume_latticeCell {a : ℝ} (ha : 0 < a) (z : Fin d → ℤ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (latticeCell a ⁻¹' {z}) =
      ENNReal.ofReal a ^ d := by
  have h1 : latticeCell a ⁻¹' {z} = (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) ⁻¹'
      (Set.univ.pi fun i => Set.Ico (a * z i) (a * z i + a)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, latticeCell, Int.floor_eq_iff,
      Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico]
    refine forall_congr' fun i => ?_
    rw [le_div_iff₀ ha, div_lt_iff₀ ha]
    constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
  rw [h1, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  simp

theorem hasSum_latticeCell {a : ℝ} (ha : 0 < a) (g : (Fin d → ℤ) → ℂ)
    (hg : Integrable fun x : EuclideanSpace ℝ (Fin d) => g (latticeCell a x)) :
    HasSum (fun z => (a : ℂ) ^ d * g z)
      (∫ x : EuclideanSpace ℝ (Fin d), g (latticeCell a x)) := by
  set μ : Measure (Fin d → ℤ) :=
    (volume : Measure (EuclideanSpace ℝ (Fin d))).map (latticeCell a) with hμ
  have hm : AEMeasurable (latticeCell (d := d) a) volume := (measurable_latticeCell a).aemeasurable
  have hgm : AEStronglyMeasurable g μ := (measurable_of_countable g).aestronglyMeasurable
  have hint : Integrable g μ := (integrable_map_measure hgm hm).2 hg
  have hsum := hint
  rw [← Measure.sum_smul_dirac μ] at hsum
  have h := hasSum_integral_measure hsum
  rw [Measure.sum_smul_dirac, hμ, integral_map hm hgm] at h
  refine h.congr_fun fun z => ?_
  rw [integral_smul_measure, integral_dirac,
    Measure.map_apply (measurable_latticeCell a) (measurableSet_singleton z),
    volume_latticeCell ha, ENNReal.toReal_pow, ENNReal.toReal_ofReal ha.le, Complex.real_smul]
  push_cast
  rfl

theorem latticeCell_dist {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (x : EuclideanSpace ℝ (Fin d)) :
    ‖x - latticeVector a (latticeCell a x)‖ ≤ d + 1 := by
  have h1 : ∀ i, ‖(x - latticeVector a (latticeCell a x)) i‖ ^ 2 ≤ 1 := by
    intro i
    have h2 : (x - latticeVector a (latticeCell a x)) i = a * Int.fract (x i / a) := by
      rw [PiLp.sub_apply, latticeVector_apply, latticeCell, ← Int.self_sub_floor]
      field_simp
    have h3 : 0 ≤ a * Int.fract (x i / a) := mul_nonneg ha.le (Int.fract_nonneg _)
    have h4 : a * Int.fract (x i / a) ≤ 1 :=
      mul_le_one₀ ha1 (Int.fract_nonneg _) (Int.fract_lt_one _).le
    rw [h2, Real.norm_eq_abs, abs_of_nonneg h3]
    exact pow_le_one₀ h3 h4
  have h5 : ‖x - latticeVector a (latticeCell a x)‖ ^ 2 ≤ d := by
    rw [EuclideanSpace.norm_sq_eq]
    exact (Finset.sum_le_sum fun i _ => h1 i).trans (by simp)
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  exact abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2

noncomputable def riemannSeminorm (d : ℕ) : Seminorm ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  (Finset.Iic (d + 1, 0)).sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ)

theorem schwartz_latticeCell_bound {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (h : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖h (latticeVector a (latticeCell a x))‖ ≤
      ((d + 2 : ℝ) ^ (d + 1) * (2 ^ (d + 1) * riemannSeminorm d h)) *
        (1 + ‖x‖) ^ (-((d : ℝ) + 1)) := by
  set y := latticeVector a (latticeCell a x) with hy
  have h1 : (1 + ‖y‖) ^ (d + 1) * ‖h y‖ ≤ 2 ^ (d + 1) * riemannSeminorm d h := by
    have h2 := one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (d + 1, 0)) (k := d + 1) (n := 0)
      le_rfl le_rfl h y
    rwa [norm_iteratedFDeriv_zero] at h2
  have h3 : 1 + ‖x‖ ≤ (d + 2) * (1 + ‖y‖) := by
    have h4 := latticeCell_dist ha ha1 x
    rw [← hy] at h4
    have h5 : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa using norm_add_le (x - y) y
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith [norm_nonneg y, mul_nonneg hd (norm_nonneg y)]
  have hpos : (0 : ℝ) < 1 + ‖x‖ := by positivity
  have hr : (1 + ‖x‖) ^ (-((d : ℝ) + 1)) = ((1 + ‖x‖) ^ (d + 1))⁻¹ := by
    rw [Real.rpow_neg hpos.le]
    congr 1
    exact_mod_cast Real.rpow_natCast (1 + ‖x‖) (d + 1)
  rw [hr, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc ‖h y‖ * (1 + ‖x‖) ^ (d + 1) ≤ ‖h y‖ * ((d + 2) * (1 + ‖y‖)) ^ (d + 1) := by gcongr
    _ = (d + 2) ^ (d + 1) * ((1 + ‖y‖) ^ (d + 1) * ‖h y‖) := by rw [mul_pow]; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left h1 (by positivity)

theorem integrable_riemannWeight (d : ℕ) :
    Integrable fun x : EuclideanSpace ℝ (Fin d) => (1 + ‖x‖) ^ (-((d : ℝ) + 1)) :=
  integrable_one_add_norm (by simp)

theorem measurable_schwartz_latticeCell (a : ℝ) (h : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    AEStronglyMeasurable (fun x => h (latticeVector a (latticeCell a x)))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  ((measurable_of_countable fun z : Fin d → ℤ => h (latticeVector a z)).comp
    (measurable_latticeCell a)).aestronglyMeasurable

theorem integrable_schwartz_latticeCell {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (h : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Integrable fun x => h (latticeVector a (latticeCell a x)) :=
  ((integrable_riemannWeight d).const_mul _).mono' (measurable_schwartz_latticeCell a h)
    (Eventually.of_forall (schwartz_latticeCell_bound ha ha1 h))

theorem hasSum_schwartz_lattice {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (h : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    HasSum (fun z : Fin d → ℤ => (a : ℂ) ^ d * h (latticeVector a z))
      (∫ x, h (latticeVector a (latticeCell a x))) :=
  hasSum_latticeCell ha (fun z => h (latticeVector a z)) (integrable_schwartz_latticeCell ha ha1 h)

noncomputable def riemannConstant (d : ℕ) : ℝ :=
  (d + 2 : ℝ) ^ (d + 1) * 2 ^ (d + 1) *
    ∫ x : EuclideanSpace ℝ (Fin d), (1 + ‖x‖) ^ (-((d : ℝ) + 1))

theorem schwartz_lattice_sum_uniform_bound {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (h : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ‖∑' z : Fin d → ℤ, (a : ℂ) ^ d * h (latticeVector a z)‖ ≤
      riemannConstant d * riemannSeminorm d h := by
  rw [(hasSum_schwartz_lattice ha ha1 h).tsum_eq]
  refine (norm_integral_le_of_norm_le ((integrable_riemannWeight d).const_mul _)
    (Eventually.of_forall (schwartz_latticeCell_bound ha ha1 h))).trans_eq ?_
  rw [integral_const_mul, riemannConstant]
  ring

theorem schwartz_lattice_sum_tendsto_integral {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {a : ι → ℝ} (ha : Tendsto a l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < a i)
    (h : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Tendsto (fun i => ∑' z : Fin d → ℤ, (a i : ℂ) ^ d * h (latticeVector (a i) z)) l
      (𝓝 (∫ x, h x)) := by
  have hle : ∀ᶠ i in l, a i ≤ 1 := ha.eventually_le_const one_pos
  have key : Tendsto (fun i => ∫ x, h (latticeVector (a i) (latticeCell (a i) x))) l
      (𝓝 (∫ x, h x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ((d + 2 : ℝ) ^ (d + 1) * (2 ^ (d + 1) * riemannSeminorm d h)) *
        (1 + ‖x‖) ^ (-((d : ℝ) + 1)))
      (Eventually.of_forall fun i => measurable_schwartz_latticeCell (a i) h) ?_
      ((integrable_riemannWeight d).const_mul _) (Eventually.of_forall fun x => ?_)
    · filter_upwards [hpos, hle] with i h1 h2
      exact Eventually.of_forall (schwartz_latticeCell_bound h1 h2 h)
    · exact (h.continuous.tendsto x).comp
        (tendsto_latticeVector_floor ha (hpos.mono fun _ h0 => h0.ne') x)
  refine key.congr' ?_
  filter_upwards [hpos, hle] with i h1 h2
  exact (hasSum_schwartz_lattice h1 h2 h).tsum_eq.symm

assert_no_sorry schwartz_lattice_sum_tendsto_integral
assert_no_sorry schwartz_lattice_sum_uniform_bound
assert_pure_kernel schwartz_lattice_sum_tendsto_integral
assert_pure_kernel schwartz_lattice_sum_uniform_bound

end PhysProof.Constructive.LatticeContinuum
