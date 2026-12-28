import PhysProof.Analysis.ComplexAnalysis.RealAxisGluing
import PhysProof.Physics.QFT.HKClustering.Fredenhagen

/-! Silent Detectors — If the energy has a lower bound, an amplitude that vanishes during some time interval vanishes at all times. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace PhysProof.Antiparticles
open RealAxisGluing Fredenhagen BorelPVM

theorem eq_zero_of_zero_near {f : ℂ → ℂ} {τ : ℝ} (hτ : 0 < τ)
    (hc : ContinuousOn f {z | 0 ≤ z.im}) (ha : AnalyticOnNhd ℂ f {z | 0 < z.im})
    (h : ∀ t : ℝ, |t| < τ → f t = 0) (t : ℝ) : f t = 0 := by
  have hF : AnalyticOnNhd ℂ (glue f fun _ => 0) (collarDomain τ) :=
    analyticOnNhd_glue τ hc continuousOn_const ha (fun _ _ => analyticAt_const) h
  have hball : Metric.ball (0 : ℂ) τ ⊆ collarDomain τ := fun z hz =>
    Or.inr ((Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz))
  have hn : ∀ s : ℝ, ‖(s : ℂ) * Complex.I‖ = |s| := fun s => by simp
  have hi : ∀ s : ℝ, ((s : ℂ) * Complex.I).im = s := fun s => by simp
  have hmem : ∀ s : ℝ, |s| < τ → (s : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) τ := fun s hs => by
    rw [mem_ball_zero_iff, hn]
    exact hs
  have h1 : |-(τ / 2)| < τ := by rw [abs_neg, abs_of_pos (half_pos hτ)]; linarith
  have h2 : |τ / 2| < τ := by rw [abs_of_pos (half_pos hτ)]; linarith
  have hlow : EqOn (glue f fun _ => 0) 0 (Metric.ball (0 : ℂ) τ) := by
    refine (hF.mono hball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected (hmem _ h1) ?_
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds
      (show (((-(τ / 2) : ℝ) : ℂ) * Complex.I).im < 0 by rw [hi]; linarith)] with z hz
    exact glue_lower _ _ z hz
  have hpos : ((τ / 2 : ℝ) : ℂ) * Complex.I ∈ {z : ℂ | 0 < z.im} := by
    change 0 < (((τ / 2 : ℝ) : ℂ) * Complex.I).im
    rw [hi]
    exact half_pos hτ
  have hup : EqOn f 0 {z | 0 < z.im} := by
    refine ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_halfSpace_im_gt 0).isPreconnected hpos ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (hmem _ h2),
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hpos] with z hz hz'
    have hz0 : 0 < z.im := hz'
    exact (glue_upper _ _ z hz0.le).symm.trans (hlow hz)
  have hcl : (t : ℂ) ∈ closure {z : ℂ | 0 < z.im} := by
    rw [Complex.closure_setOfPred_lt_im]
    exact (Complex.ofReal_im t).ge
  have hc' : ContinuousWithinAt f {z | 0 < z.im} (t : ℂ) :=
    (hc _ (Complex.ofReal_im t).ge).mono fun z hz => show 0 ≤ z.im from le_of_lt hz
  have := mem_closure_iff_nhdsWithin_neBot.mp hcl
  exact tendsto_nhds_unique hc'
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz => (hup hz).symm))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def EnergyAbove (E : BorelPVM H) (E₀ : ℝ) : Prop :=
  E.proj (Iio E₀) measurableSet_Iio = OrthogonalProjection.zero

theorem measurable_shift (E₀ : ℝ) : Measurable fun x : ℝ => x - E₀ :=
  measurable_id.sub_const E₀

theorem inner_expOp_shift (E : BorelPVM H) (E₀ t : ℝ) (u v : H) :
    inner ℂ u ((E.pushforward (fun x => x - E₀) (measurable_shift E₀)).expOp t v) =
      Complex.exp (-(Complex.I * t * E₀)) * inner ℂ u (E.expOp t v) := by
  have hi : ∀ w : H, ∫ x, expFun t x ∂(scalarPVMMeasureB
      (E.pushforward (fun x => x - E₀) (measurable_shift E₀)) w) =
        Complex.exp (-(Complex.I * t * E₀)) * ∫ x, expFun t x ∂(scalarPVMMeasureB E w) := by
    intro w
    rw [scalarPVMMeasureB_pushforward, integral_map (measurable_shift E₀).aemeasurable
      (expFun_measurable t).aestronglyMeasurable, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change Complex.exp (Complex.I * t * ((x - E₀ : ℝ) : ℂ)) =
      Complex.exp (-(Complex.I * t * E₀)) * Complex.exp (Complex.I * t * x)
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [expOp, expOp, offDiagOpB_inner, offDiagOpB_inner, offDiagIntegralB, offDiagIntegralB,
    hi, hi, hi, hi]
  ring

theorem inner_expOp_eq_zero {E : BorelPVM H} {E₀ : ℝ} (hE : EnergyAbove E E₀) {a b : ℝ}
    (hab : a < b) (u v : H) (h : ∀ t ∈ Ioo a b, inner ℂ u (E.expOp t v) = 0) (t : ℝ) :
    inner ℂ u (E.expOp t v) = 0 := by
  set c := (a + b) / 2 with hc
  set F := E.pushforward (fun x => x - E₀) (measurable_shift E₀) with hF
  have hadd : ∀ s : ℝ, E.expOp s (E.expOp c v) = E.expOp (s + c) v := fun s =>
    congrArg (fun T : H →L[ℂ] H => T v) (E.expOp_comp s c)
  have hzero : F.proj (Iio 0) measurableSet_Iio = OrthogonalProjection.zero := by
    have hp : (fun x : ℝ => x - E₀) ⁻¹' Iio 0 = Iio E₀ := by
      ext x
      exact sub_neg (a := x) (b := E₀)
    exact (E.proj_congr hp _ measurableSet_Iio).trans hE
  have hfix : ∀ w : H, (F.proj (Ici 0) measurableSet_Ici).toClm w = w := fun w => by
    have h1 := F.proj_compl (measurableSet_Iio (a := (0 : ℝ))) w
    rw [hzero, F.proj_congr (compl_Iio (a := (0 : ℝ))) _ measurableSet_Ici] at h1
    exact h1.trans (sub_zero w)
  have hs := eq_zero_of_zero_near (f := cont F 0 u (E.expOp c v)) (τ := (b - a) / 2) (by linarith)
    (continuousOn_cont F le_rfl _ _) (analyticOnNhd_cont F le_rfl _ _) (fun s hs => by
      rw [cont_real F le_rfl u (hfix _), hF, inner_expOp_shift, hadd, h, mul_zero]
      have := abs_lt.mp hs
      constructor <;> linarith [this.1, this.2]) (t - c)
  rw [cont_real F le_rfl u (hfix _), hF, inner_expOp_shift, hadd, sub_add_cancel] at hs
  exact (mul_eq_zero.mp hs).resolve_left (Complex.exp_ne_zero _)

theorem expOp_eq_zero {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {E : BorelPVM H} {E₀ : ℝ} (hE : EnergyAbove E E₀) (A : H →L[ℂ] K) (v : H)
    {a b : ℝ} (hab : a < b) (h : ∀ t ∈ Ioo a b, A (E.expOp t v) = 0) (t : ℝ) :
    A (E.expOp t v) = 0 := by
  refine ext_inner_left ℂ fun w => ?_
  rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left]
  exact inner_expOp_eq_zero hE hab _ v (fun s hs => by
    rw [ContinuousLinearMap.adjoint_inner_left, h s hs, inner_zero_right]) t

assert_pure_kernel eq_zero_of_zero_near
assert_pure_kernel inner_expOp_shift
assert_pure_kernel inner_expOp_eq_zero
assert_pure_kernel expOp_eq_zero

end PhysProof.Antiparticles
