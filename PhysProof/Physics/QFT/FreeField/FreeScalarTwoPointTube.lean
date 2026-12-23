import PhysProof.Physics.QFT.Axioms.SchwingerHierarchy
import PhysProof.Physics.QFT.FreeField.FreeScalarFutureTubeCorrelation
import PhysProof.Physics.QFT.FreeField.FreeScalarSchwartzTie
import PhysProof.Util.AssertPureKernel

/-! Free Scalar Two-Point Tube — The smeared two-point function of the free scalar field is holomorphic on the ordered tube of the Schwinger tie, has the Wightman functions as boundary values, and decays in imaginary time. -/

noncomputable section
open Filter
open scoped Topology

namespace PhysProof.FreeScalarTwoPointTube

open BoseFockSpace FockAntiunitary FreeScalarEuclideanDecay FreeScalarMassiveJointSupport
open FreeScalarFutureTubeCorrelation
open FreeScalarSchwartzTie (oneParticleVector inner_oneParticleVector
  inner_vacuum_oneParticleVector)

def coordinates (x : EuclideanSpace ℝ (Fin 4)) : MinkowskiSpace :=
  WithLp.equiv 2 (Fin 4 → ℝ) x

theorem sub_mem_futureTube {z : Fin 2 → Fin 4 → ℂ} (hz : z ∈ OSSchwartz.orderedTube 2) :
    z 1 - z 0 ∈ futureTube := by
  have h := hz 0 1 (by decide)
  let y : MinkowskiSpace := imagPart (z 1 - z 0)
  have hy : 0 < y 0 := h.1
  have hq : 0 < -lorentzInner y y := neg_pos.mpr h.2
  rw [lorentz_eq_time_spatial] at hq
  have hlt : ‖spatialPart y‖ < y 0 := lt_of_pow_lt_pow_left₀ 2 hy.le (sub_pos.mp hq)
  show 0 < y 0 - ‖spatialPart y‖
  exact sub_pos.mpr hlt

theorem tubeApproach_sub (ε : ℝ) (x : Fin 2 → EuclideanSpace ℝ (Fin 4)) :
    OSSchwartz.tubeApproach ε x 1 - OSSchwartz.tubeApproach ε x 0 =
      ofRealSpace (coordinates (x 1) - coordinates (x 0)) +
        temporal ((ε : ℂ) * Complex.I) := by
  funext μ
  show ((coordinates (x 1) μ : ℂ) +
        if μ = 0 then ((((1 : ℕ) : ℝ) * ε : ℝ) : ℂ) * Complex.I else 0) -
      ((coordinates (x 0) μ : ℂ) +
        if μ = 0 then ((((0 : ℕ) : ℝ) * ε : ℝ) : ℂ) * Complex.I else 0) =
    ((coordinates (x 1) μ - coordinates (x 0) μ : ℝ) : ℂ) +
      (Pi.single 0 ((ε : ℂ) * Complex.I) : Fin 4 → ℂ) μ
  rcases eq_or_ne μ 0 with rfl | hμ
  · rw [ite_eq_left rfl, ite_eq_left rfl, Pi.single_eq_same, Nat.cast_one, Nat.cast_zero, one_mul,
      zero_mul, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_sub]
    ring
  · rw [ite_eq_right hμ, ite_eq_right hμ, Pi.single_eq_of_ne hμ, add_zero, add_zero, add_zero,
      Complex.ofReal_sub]

theorem imaginaryTime_sub {x : OSSchwartz.Configuration 2}
    (hx : ∀ μ : Fin 4, μ ≠ 0 →
      coordinates (OSSchwartz.point x 1) μ = coordinates (OSSchwartz.point x 0) μ) :
    OSSchwartz.imaginaryTime x 1 - OSSchwartz.imaginaryTime x 0 =
      temporal (((OSSchwartz.time (OSSchwartz.point x 1) -
        OSSchwartz.time (OSSchwartz.point x 0) : ℝ) : ℂ) * Complex.I) := by
  funext μ
  show (if μ = 0 then (OSSchwartz.time (OSSchwartz.point x 1) : ℂ) * Complex.I
        else (coordinates (OSSchwartz.point x 1) μ : ℂ)) -
      (if μ = 0 then (OSSchwartz.time (OSSchwartz.point x 0) : ℂ) * Complex.I
        else (coordinates (OSSchwartz.point x 0) μ : ℂ)) =
    (Pi.single 0 (((OSSchwartz.time (OSSchwartz.point x 1) -
      OSSchwartz.time (OSSchwartz.point x 0) : ℝ) : ℂ) * Complex.I) : Fin 4 → ℂ) μ
  rcases eq_or_ne μ 0 with rfl | hμ
  · rw [ite_eq_left rfl, ite_eq_left rfl, Pi.single_eq_same, Complex.ofReal_sub, sub_mul]
  · rw [ite_eq_right hμ, ite_eq_right hμ, Pi.single_eq_of_ne hμ, hx μ hμ, sub_self]

variable (m : ℝ) (hm : 0 < m)

def twoPoint (u v : ScalarFockSpace m hm) (z : Fin 2 → Fin 4 → ℂ) : ℂ :=
  correlation m hm u v (z 1 - z 0)

theorem differentiableOn_twoPoint (u v : ScalarFockSpace m hm) :
    DifferentiableOn ℂ (twoPoint m hm u v) (OSSchwartz.orderedTube 2) := fun z hz =>
  ((hasFDerivAt_correlation m hm u v (sub_mem_futureTube hz)).differentiableAt.comp z
    (by fun_prop : DifferentiableAt ℂ
      (fun w : Fin 2 → Fin 4 → ℂ => w 1 - w 0) z)).differentiableWithinAt

theorem tendsto_correlation_add_temporal (u v : ScalarFockSpace m hm) (a : MinkowskiSpace) :
    Tendsto (fun ε : ℝ => correlation m hm u v
        (ofRealSpace a + temporal ((ε : ℂ) * Complex.I))) (𝓝[>] 0)
      (𝓝 (correlation m hm u v (ofRealSpace a))) := by
  let path (ε : ℝ) : closedFutureTube :=
    ⟨ofRealSpace a + temporal (((|ε| : ℝ) : ℂ) * Complex.I),
      closedFutureTube_add (ofRealSpace_mem a) (temporal_mem (by simp))⟩
  have hp : Continuous path := by
    apply Continuous.subtype_mk
    exact continuous_const.add ((continuous_single 0).comp (by fun_prop))
  have h0 : path 0 = ⟨ofRealSpace a, ofRealSpace_mem a⟩ := by
    apply Subtype.ext
    show ofRealSpace a + temporal (((|(0 : ℝ)| : ℝ) : ℂ) * Complex.I) = ofRealSpace a
    rw [abs_zero, Complex.ofReal_zero, zero_mul, temporal, Pi.single_zero, add_zero]
  have h : Tendsto (fun ε : ℝ => correlation m hm u v (path ε)) (𝓝[>] 0)
      (𝓝 (correlation m hm u v (path 0))) :=
    (((continuous_correlation m hm u v).comp hp).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [h0] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  show correlation m hm u v (ofRealSpace a + temporal (((|ε| : ℝ) : ℂ) * Complex.I)) =
    correlation m hm u v (ofRealSpace a + temporal ((ε : ℂ) * Complex.I))
  rw [abs_of_pos hε']

def fieldState (f : SchwartzSpace4) : ScalarFockSpace m hm :=
  oneParticleVector m hm (massShellRestriction m hm f)

theorem fieldState_eq (f : SchwartzSpace4) :
    fieldState m hm f = segalFieldFn m hm f (vacuum (OneParticleSpace m hm)) :=
  oneParticleEmbeddingCLM_eq_field (OneParticleSpace m hm) (massShellRestriction m hm f)

theorem translation_fieldState (a : MinkowskiSpace) (f : SchwartzSpace4) :
    translation m hm a (fieldState m hm f) =
      fieldState m hm (poincareActTestFn (a, (1 : SL2C)) f) :=
  (translation_oneParticle m hm a (massShellRestriction m hm f)).trans
    (congrArg (oneParticleVector m hm) (oneParticleTranslation_restriction m hm a f))

theorem inner_translated_fieldState (a b : MinkowskiSpace) (f g : SchwartzSpace4) :
    (inner ℂ (fieldState m hm (poincareActTestFn (a, (1 : SL2C)) f))
      (fieldState m hm (poincareActTestFn (b, (1 : SL2C)) g)) : ℂ) =
        inner ℂ (fieldState m hm f) (translation m hm (b - a) (fieldState m hm g)) := by
  have hab : translation m hm b (fieldState m hm g) =
      translation m hm a (translation m hm (b - a) (fieldState m hm g)) := by
    have h := DFunLike.congr_fun (translation_add m hm a (b - a)) (fieldState m hm g)
    rw [add_sub_cancel] at h
    exact h
  rw [← translation_fieldState, ← translation_fieldState, hab]
  exact secondQuantization_inner (OneParticleSpace m hm) (oneParticleTranslation m hm a) _ _

theorem correlation_fieldState (a b : MinkowskiSpace) (f g : SchwartzSpace4) :
    correlation m hm (fieldState m hm f) (fieldState m hm g) (ofRealSpace (b - a)) =
      smearedWightmanFunction (freeScalarField m hm)
        [((), poincareActTestFn (a, (1 : SL2C)) f),
          ((), poincareActTestFn (b, (1 : SL2C)) g)] := by
  have hΩ : (inner ℂ (vacuum (OneParticleSpace m hm)) (fieldState m hm g) : ℂ) = 0 :=
    inner_vacuum_oneParticleVector m hm (massShellRestriction m hm g)
  calc correlation m hm (fieldState m hm f) (fieldState m hm g) (ofRealSpace (b - a))
      = inner ℂ (fieldState m hm f) (translation m hm (b - a) (fieldState m hm g)) -
          inner ℂ (fieldState m hm f) (vacuum (OneParticleSpace m hm)) *
            inner ℂ (vacuum (OneParticleSpace m hm)) (fieldState m hm g) :=
        correlation_real m hm _ _ _
    _ = inner ℂ (fieldState m hm f) (translation m hm (b - a) (fieldState m hm g)) := by
        rw [hΩ, mul_zero, sub_zero]
    _ = inner ℂ (massShellRestriction m hm (poincareActTestFn (a, (1 : SL2C)) f))
          (massShellRestriction m hm (poincareActTestFn (b, (1 : SL2C)) g)) :=
        (inner_translated_fieldState m hm a b f g).symm.trans (inner_oneParticleVector m hm _ _)
    _ = _ := (freeScalarField_twoPoint m hm _ _).symm

theorem tendsto_twoPoint (f g : SchwartzSpace4) (x : Fin 2 → EuclideanSpace ℝ (Fin 4)) :
    Tendsto (fun ε : ℝ => twoPoint m hm (fieldState m hm f) (fieldState m hm g)
        (OSSchwartz.tubeApproach ε x)) (𝓝[>] 0)
      (𝓝 (smearedWightmanFunction (freeScalarField m hm)
        [((), poincareActTestFn (coordinates (x 0), (1 : SL2C)) f),
          ((), poincareActTestFn (coordinates (x 1), (1 : SL2C)) g)])) := by
  rw [← correlation_fieldState]
  exact (tendsto_correlation_add_temporal m hm _ _ _).congr fun ε =>
    (congrArg (correlation m hm (fieldState m hm f) (fieldState m hm g))
      (tubeApproach_sub ε x)).symm

theorem twoPoint_imaginaryTime (u v : ScalarFockSpace m hm) {x : OSSchwartz.Configuration 2}
    (hx : ∀ μ : Fin 4, μ ≠ 0 →
      coordinates (OSSchwartz.point x 1) μ = coordinates (OSSchwartz.point x 0) μ)
    (ht : OSSchwartz.time (OSSchwartz.point x 0) ≤ OSSchwartz.time (OSSchwartz.point x 1)) :
    twoPoint m hm u v (OSSchwartz.imaginaryTime x) =
      connected m hm u v (OSSchwartz.time (OSSchwartz.point x 1) -
        OSSchwartz.time (OSSchwartz.point x 0)) (sub_nonneg.mpr ht) :=
  (congrArg (correlation m hm u v) (imaginaryTime_sub hx)).trans
    (correlation_imaginary m hm u v _ (sub_nonneg.mpr ht))

theorem twoPoint_control : ∃ f : SchwartzSpace4,
    DifferentiableOn ℂ (twoPoint m hm (fieldState m hm f) (fieldState m hm f))
        (OSSchwartz.orderedTube 2) ∧
      (∀ x : Fin 2 → EuclideanSpace ℝ (Fin 4),
        Tendsto (fun ε : ℝ => twoPoint m hm (fieldState m hm f) (fieldState m hm f)
            (OSSchwartz.tubeApproach ε x)) (𝓝[>] 0)
          (𝓝 (smearedWightmanFunction (freeScalarField m hm)
            [((), poincareActTestFn (coordinates (x 0), (1 : SL2C)) f),
              ((), poincareActTestFn (coordinates (x 1), (1 : SL2C)) f)]))) ∧
      ∀ x : OSSchwartz.Configuration 2,
        (∀ μ : Fin 4, μ ≠ 0 →
          coordinates (OSSchwartz.point x 1) μ = coordinates (OSSchwartz.point x 0) μ) →
        OSSchwartz.time (OSSchwartz.point x 0) < OSSchwartz.time (OSSchwartz.point x 1) →
          ‖twoPoint m hm (fieldState m hm f) (fieldState m hm f)
              (OSSchwartz.imaginaryTime x)‖ <
            ‖twoPoint m hm (fieldState m hm f) (fieldState m hm f) 0‖ := by
  obtain ⟨f, _, _, _, _, _, hdecay⟩ :=
    FreeScalarFutureTubeCorrelation.oneParticle_control m hm
  refine ⟨f, differentiableOn_twoPoint m hm _ _, tendsto_twoPoint m hm f f,
    fun x hx ht => ?_⟩
  have h0 : twoPoint m hm (fieldState m hm f) (fieldState m hm f) 0 =
      correlation m hm (fieldState m hm f) (fieldState m hm f) 0 :=
    congrArg (correlation m hm (fieldState m hm f) (fieldState m hm f))
      (sub_self (0 : Fin 4 → ℂ))
  have h1 : twoPoint m hm (fieldState m hm f) (fieldState m hm f)
      (OSSchwartz.imaginaryTime x) =
        correlation m hm (fieldState m hm f) (fieldState m hm f)
          (temporal (((OSSchwartz.time (OSSchwartz.point x 1) -
            OSSchwartz.time (OSSchwartz.point x 0) : ℝ) : ℂ) * Complex.I)) :=
    congrArg (correlation m hm (fieldState m hm f) (fieldState m hm f)) (imaginaryTime_sub hx)
  rw [h0, h1]
  exact hdecay _ (sub_pos.mpr ht)

assert_pure_kernel sub_mem_futureTube
assert_pure_kernel tubeApproach_sub
assert_pure_kernel imaginaryTime_sub
assert_pure_kernel differentiableOn_twoPoint
assert_pure_kernel tendsto_correlation_add_temporal
assert_pure_kernel fieldState_eq
assert_pure_kernel translation_fieldState
assert_pure_kernel inner_translated_fieldState
assert_pure_kernel correlation_fieldState
assert_pure_kernel tendsto_twoPoint
assert_pure_kernel twoPoint_imaginaryTime
assert_pure_kernel twoPoint_control

end PhysProof.FreeScalarTwoPointTube
