import PhysProof.Physics.QFT.LCQFTFreeScalar.ConformalRegion
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Conformal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Conformal rescaling of smooth globally hyperbolic spacetimes: same causal order, hence again globally hyperbolic. Applied to the flat plane it gives the 1+1D metrics `w (-dt² + dx²)` for smooth positive `w` on the whole plane. -/

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

namespace PhysProof.LCQFT

universe u

section Rescale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := X)}

def rescaleTimeOrientation (τ : TauCeti.Manifold.TimeOrientation g) (f : X → ℝ)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hpos : ∀ x, 0 < f x) :
    TauCeti.Manifold.TimeOrientation (g.rescale f hf fun x => (hpos x).ne') where
  timeField := τ.timeField
  timelike x := by
    rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.rescale_apply]
    exact mul_neg_of_pos_of_neg (hpos x) (τ.timelike x)

theorem isFutureCausalVector_rescale_iff (τ : TauCeti.Manifold.TimeOrientation g) (f : X → ℝ)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hpos : ∀ x, 0 < f x) (x : X) (v : TangentSpace I x) :
    TauCeti.Manifold.IsFutureCausalVector (rescaleTimeOrientation τ f hf hpos) x v ↔
      TauCeti.Manifold.IsFutureCausalVector τ x v := by
  rw [TauCeti.Manifold.isFutureCausalVector_iff, TauCeti.Manifold.isFutureCausalVector_iff,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.rescale_apply,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.rescale_apply]
  refine and_congr ?_ ?_
  · rw [← not_lt, ← not_lt, mul_pos_iff_of_pos_left (hpos x)]
  · exact ⟨fun h => lt_of_not_ge fun h0 => absurd (mul_nonneg (hpos x).le h0) (not_le.2 h),
      fun h => mul_neg_of_pos_of_neg (hpos x) h⟩

theorem isFutureCausalCurveOn_rescale_iff (τ : TauCeti.Manifold.TimeOrientation g) (f : X → ℝ)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hpos : ∀ x, 0 < f x) (γ : ℝ → X) (a b : ℝ) :
    TauCeti.Manifold.IsFutureCausalCurveOn (rescaleTimeOrientation τ f hf hpos) γ a b ↔
      TauCeti.Manifold.IsFutureCausalCurveOn τ γ a b := by
  unfold TauCeti.Manifold.IsFutureCausalCurveOn
  simp only [isFutureCausalVector_rescale_iff]

theorem causalLe_rescale_iff (τ : TauCeti.Manifold.TimeOrientation g) (f : X → ℝ)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hpos : ∀ x, 0 < f x) (x y : X) :
    TauCeti.Manifold.CausalLe (rescaleTimeOrientation τ f hf hpos) x y ↔
      TauCeti.Manifold.CausalLe τ x y := by
  rw [TauCeti.Manifold.causalLe_iff, TauCeti.Manifold.causalLe_iff]
  simp only [isFutureCausalCurveOn_rescale_iff]

theorem isGloballyHyperbolic_rescale {n : ℕ} {τ : TauCeti.Manifold.TimeOrientation g}
    (h : TauCeti.Manifold.IsGloballyHyperbolic n g τ) (f : X → ℝ)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hpos : ∀ x, 0 < f x) :
    TauCeti.Manifold.IsGloballyHyperbolic n (g.rescale f hf fun x => (hpos x).ne')
      (rescaleTimeOrientation τ f hf hpos) := by
  refine ⟨fun x => ?_, fun x y hxy hyx => ?_, fun x y => ?_⟩
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_rescale_of_pos g hf hpos]
    exact h.1 x
  · exact h.2.1 x y ((causalLe_rescale_iff τ f hf hpos x y).1 hxy)
      ((causalLe_rescale_iff τ f hf hpos y x).1 hyx)
  · have heq : TauCeti.Manifold.causalSegment (rescaleTimeOrientation τ f hf hpos) x y =
        TauCeti.Manifold.causalSegment τ x y := by
      ext z
      rw [TauCeti.Manifold.mem_causalSegment_iff, TauCeti.Manifold.mem_causalSegment_iff,
        causalLe_rescale_iff, causalLe_rescale_iff]
    rw [heq]
    exact h.2.2 x y

end Rescale

def SmoothGlobHypSpacetime.conformalRescale {n : ℕ} (S : SmoothGlobHypSpacetime.{u} n)
    (f : S.carrier → ℝ) (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ) ∞ f) (hpos : ∀ x, 0 < f x) :
    SmoothGlobHypSpacetime.{u} n where
  carrier := S.carrier
  metric := S.metric.rescale f hf fun x => (hpos x).ne'
  timeOrientation := rescaleTimeOrientation S.timeOrientation f hf hpos
  isGloballyHyperbolic := isGloballyHyperbolic_rescale S.isGloballyHyperbolic f hf hpos

theorem SmoothGlobHypSpacetime.conformalRescale_metric_apply {n : ℕ}
    (S : SmoothGlobHypSpacetime.{u} n) (f : S.carrier → ℝ)
    (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ) ∞ f) (hpos : ∀ x, 0 < f x) (x : S.carrier)
    (v w : TangentSpace (𝓡 (n + 1)) x) :
    (S.conformalRescale f hf hpos).metric x v w = f x * S.metric x v w :=
  TauCeti.Manifold.ContMDiffNondegenerateMetric.rescale_apply S.metric f hf
    (fun x => (hpos x).ne') x v w

theorem SmoothGlobHypSpacetime.conformalRescale_causalLe_iff {n : ℕ}
    (S : SmoothGlobHypSpacetime.{u} n) (f : S.carrier → ℝ)
    (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ) ∞ f) (hpos : ∀ x, 0 < f x) (x y : S.carrier) :
    TauCeti.Manifold.CausalLe (S.conformalRescale f hf hpos).timeOrientation x y ↔
      TauCeti.Manifold.CausalLe S.timeOrientation x y :=
  causalLe_rescale_iff S.timeOrientation f hf hpos x y

namespace FreeScalar.Minkowski2

theorem contMDiff_planeFactor {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ ∞ w) :
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun x : EuclideanSpace ℝ (Fin 2) => w (x 0, x 1)) := by
  have h0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) => x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact (hw.comp (h0.prodMk h1)).contMDiff

def conformalPlaneSpacetime (w : ℝ × ℝ → ℝ) (hw : ContDiff ℝ ∞ w) (hpos : ∀ p, 0 < w p) :
    SmoothGlobHypSpacetime.{0} 1 :=
  minkowski2SmoothSpacetime.conformalRescale
    (fun x : EuclideanSpace ℝ (Fin 2) => w (x 0, x 1)) (contMDiff_planeFactor hw)
    (fun x : EuclideanSpace ℝ (Fin 2) => hpos (x 0, x 1))

theorem conformalPlaneSpacetime_metric_apply (w : ℝ × ℝ → ℝ) (hw : ContDiff ℝ ∞ w)
    (hpos : ∀ p, 0 < w p) (x : EuclideanSpace ℝ (Fin 2)) (v v' : TangentSpace (𝓡 2) x) :
    (conformalPlaneSpacetime w hw hpos).metric x v v' =
      w (x 0, x 1) *
        mink2Inner ((NormedSpace.fromTangentSpace x v) 0, (NormedSpace.fromTangentSpace x v) 1)
          ((NormedSpace.fromTangentSpace x v') 0, (NormedSpace.fromTangentSpace x v') 1) :=
  (SmoothGlobHypSpacetime.conformalRescale_metric_apply minkowski2SmoothSpacetime
    (fun x : EuclideanSpace ℝ (Fin 2) => w (x 0, x 1)) (contMDiff_planeFactor hw)
    (fun x : EuclideanSpace ℝ (Fin 2) => hpos (x 0, x 1)) x v v').trans
    (congrArg (w (x 0, x 1) * ·) (minkowski2SmoothSpacetime_metric_apply x v v'))

theorem conformalPlaneSpacetime_causalLe_iff (w : ℝ × ℝ → ℝ) (hw : ContDiff ℝ ∞ w)
    (hpos : ∀ p, 0 < w p) (x y : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.Manifold.CausalLe (conformalPlaneSpacetime w hw hpos).timeOrientation x y ↔
      PlanePrecedes (x 0, x 1) (y 0, y 1) :=
  (SmoothGlobHypSpacetime.conformalRescale_causalLe_iff minkowski2SmoothSpacetime
    (fun x : EuclideanSpace ℝ (Fin 2) => w (x 0, x 1)) (contMDiff_planeFactor hw)
    (fun x : EuclideanSpace ℝ (Fin 2) => hpos (x 0, x 1)) x y).trans
    (minkowski2SmoothSpacetime_causalLe_iff x y)

def conformalPlaneRegion (w : ℝ × ℝ → ℝ) (hw : ContDiff ℝ ∞ w) (hpos : ∀ p, 0 < w p) :
    ConformalRegion where
  region := fullPlane
  factor := w
  factor_smooth := hw.contDiffOn
  factor_pos p _ := hpos p

theorem conformalPlaneSpacetime_metric_eq_region (w : ℝ × ℝ → ℝ) (hw : ContDiff ℝ ∞ w)
    (hpos : ∀ p, 0 < w p) (x : EuclideanSpace ℝ (Fin 2)) (v v' : TangentSpace (𝓡 2) x) :
    (conformalPlaneSpacetime w hw hpos).metric x v v' =
      (conformalPlaneRegion w hw hpos).metric (x 0, x 1)
        ((NormedSpace.fromTangentSpace x v) 0, (NormedSpace.fromTangentSpace x v) 1)
        ((NormedSpace.fromTangentSpace x v') 0, (NormedSpace.fromTangentSpace x v') 1) :=
  conformalPlaneSpacetime_metric_apply w hw hpos x v v'

def expSqFactor (p : ℝ × ℝ) : ℝ := Real.exp (p.1 ^ 2)

theorem contDiff_expSqFactor : ContDiff ℝ ∞ expSqFactor :=
  Real.contDiff_exp.comp (contDiff_fst.pow 2)

theorem expSqFactor_pos (p : ℝ × ℝ) : 0 < expSqFactor p := Real.exp_pos _

def expSqSpacetime : SmoothGlobHypSpacetime.{0} 1 :=
  conformalPlaneSpacetime expSqFactor contDiff_expSqFactor expSqFactor_pos

theorem expSqSpacetime_metric_apply (x : EuclideanSpace ℝ (Fin 2))
    (v v' : TangentSpace (𝓡 2) x) :
    expSqSpacetime.metric x v v' =
      Real.exp ((x 0) ^ 2) *
        mink2Inner ((NormedSpace.fromTangentSpace x v) 0, (NormedSpace.fromTangentSpace x v) 1)
          ((NormedSpace.fromTangentSpace x v') 0, (NormedSpace.fromTangentSpace x v') 1) :=
  conformalPlaneSpacetime_metric_apply expSqFactor contDiff_expSqFactor expSqFactor_pos x v v'

theorem expSqSpacetime_causalLe_iff (x y : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.Manifold.CausalLe expSqSpacetime.timeOrientation x y ↔
      PlanePrecedes (x 0, x 1) (y 0, y 1) :=
  conformalPlaneSpacetime_causalLe_iff expSqFactor contDiff_expSqFactor expSqFactor_pos x y

end FreeScalar.Minkowski2

end PhysProof.LCQFT

assert_no_sorry PhysProof.LCQFT.SmoothGlobHypSpacetime.conformalRescale
assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.conformalPlaneSpacetime
assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.expSqSpacetime
assert_pure_kernel PhysProof.LCQFT.causalLe_rescale_iff
assert_pure_kernel PhysProof.LCQFT.isGloballyHyperbolic_rescale
assert_pure_kernel PhysProof.LCQFT.SmoothGlobHypSpacetime.conformalRescale
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.conformalPlaneSpacetime_metric_apply
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.conformalPlaneSpacetime_causalLe_iff
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.expSqSpacetime
