import PhysProof.Geometry.FiberBundle.PlanarPathLift
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Star

/-! Smooth unitary connection forms in planar frames — The form `ω_(x,g)(v,w) = g* (A_x(v) g + w)` uses actual vectors in the ambient normed spaces. -/

noncomputable section
open Set
open scoped NNReal

namespace PhysProof.UnitaryBundleLift

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [StarRing 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸]

structure SmoothPlanarConnection (𝔸 : Type*) [NormedRing 𝔸] [StarRing 𝔸]
    [NormedAlgebra ℝ 𝔸] extends ContinuousPlanarConnection 𝔸 where
  smooth₁ : ContDiff ℝ ⊤ (Function.uncurry A₁)
  smooth₂ : ContDiff ℝ ⊤ (Function.uncurry A₂)

namespace SmoothPlanarConnection

def baseForm (P : SmoothPlanarConnection 𝔸) (x : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] 𝔸 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (P.A₁ x.1 x.2) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (P.A₂ x.1 x.2)

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
@[simp] theorem baseForm_apply (P : SmoothPlanarConnection 𝔸) (x v : ℝ × ℝ) :
    P.baseForm x v = v.1 • P.A₁ x.1 x.2 + v.2 • P.A₂ x.1 x.2 := rfl

omit [ContinuousStar 𝔸] in
theorem baseForm_anti (P : SmoothPlanarConnection 𝔸) (x v : ℝ × ℝ) :
    star (P.baseForm x v) = -P.baseForm x v := by
  simp [baseForm_apply, P.anti₁, P.anti₂, add_comm]

def form (P : SmoothPlanarConnection 𝔸) (x : ℝ × ℝ) (g : 𝔸) :
    ((ℝ × ℝ) × 𝔸) →L[ℝ] 𝔸 :=
  (ContinuousLinearMap.mul ℝ 𝔸 (star g)).comp
    (((ContinuousLinearMap.mul ℝ 𝔸).flip g).comp
      ((P.baseForm x).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) 𝔸)) +
        ContinuousLinearMap.snd ℝ (ℝ × ℝ) 𝔸)

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
@[simp] theorem form_apply (P : SmoothPlanarConnection 𝔸) (x v : ℝ × ℝ) (g w : 𝔸) :
    P.form x g (v, w) = star g * (P.baseForm x v * g + w) := rfl

theorem form_smooth (P : SmoothPlanarConnection 𝔸) :
    ContDiff ℝ ⊤ (fun z : ((ℝ × ℝ) × 𝔸) × ((ℝ × ℝ) × 𝔸) =>
      P.form z.1.1 z.1.2 z.2) := by
  change ContDiff ℝ ⊤ (fun z : ((ℝ × ℝ) × 𝔸) × ((ℝ × ℝ) × 𝔸) => star z.1.2 *
    ((z.2.1.1 • P.A₁ z.1.1.1 z.1.1.2 + z.2.1.2 • P.A₂ z.1.1.1 z.1.1.2) *
      z.1.2 + z.2.2))
  have h₁ := P.smooth₁.comp (contDiff_fst.fst :
    ContDiff ℝ ⊤ (fun z : ((ℝ × ℝ) × 𝔸) × ((ℝ × ℝ) × 𝔸) => z.1.1))
  have h₂ := P.smooth₂.comp (contDiff_fst.fst :
    ContDiff ℝ ⊤ (fun z : ((ℝ × ℝ) × 𝔸) × ((ℝ × ℝ) × 𝔸) => z.1.1))
  exact ((starL' ℝ : 𝔸 ≃L[ℝ] 𝔸).contDiff.comp contDiff_fst.snd).mul
    (((contDiff_snd.fst.fst.smul h₁).add (contDiff_snd.fst.snd.smul h₂)).mul
      contDiff_fst.snd |>.add contDiff_snd.snd)

def IsUnitaryTangent (g w : 𝔸) : Prop := star w * g + star g * w = 0

omit [ContinuousStar 𝔸] in
theorem form_anti (P : SmoothPlanarConnection 𝔸) (x v : ℝ × ℝ) (g w : 𝔸)
    (hw : IsUnitaryTangent g w) :
    star (P.form x g (v, w)) = -P.form x g (v, w) := by
  have hw' : star w * g = -(star g * w) := eq_neg_of_add_eq_zero_left hw
  simp only [form_apply, star_mul, star_add, star_star, P.baseForm_anti]
  noncomm_ring [hw']

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem form_vertical (P : SmoothPlanarConnection 𝔸) (x : ℝ × ℝ)
    (g : unitary 𝔸) (ξ : 𝔸) : P.form x g (0, (g : 𝔸) * ξ) = ξ := by
  simp [form_apply, ← mul_assoc, Unitary.star_mul_self_of_mem g.2]

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem form_right_equivariant (P : SmoothPlanarConnection 𝔸) (x v : ℝ × ℝ)
    (g : 𝔸) (k : unitary 𝔸) (w : 𝔸) :
    P.form x (g * k) (v, w * k) = star (k : 𝔸) * P.form x g (v, w) * k := by
  simp only [form_apply, star_mul]
  noncomm_ring

omit [StarRing 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem rightAction_hasFDerivAt (g k : 𝔸) :
    HasFDerivAt (fun a : 𝔸 => a * k) ((ContinuousLinearMap.mul ℝ 𝔸).flip k) g :=
  ((ContinuousLinearMap.mul ℝ 𝔸).flip k).hasFDerivAt

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem verticalCurve_hasDerivAt [CompleteSpace 𝔸] (g : unitary 𝔸) (ξ : 𝔸) :
    HasDerivAt (fun t : ℝ => (g : 𝔸) * NormedSpace.exp (t • ξ)) ((g : 𝔸) * ξ) 0 := by
  simpa using (hasDerivAt_exp_smul_const' (𝕂 := ℝ) ξ (0 : ℝ)).const_mul (g : 𝔸)

theorem verticalCurve_unitary [CompleteSpace 𝔸] (g : unitary 𝔸) (ξ : 𝔸) (hξ : star ξ = -ξ) (t : ℝ) :
    (g : 𝔸) * NormedSpace.exp (t • ξ) ∈ unitary 𝔸 := by
  apply (unitary 𝔸).mul_mem g.2
  apply restTransport_mem_unitary
  apply isRestTransport_of_isTransport
  apply isTransport_exp
  simp [hξ]

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem form_eq_zero_iff (P : SmoothPlanarConnection 𝔸) (x v : ℝ × ℝ)
    (g : unitary 𝔸) (w : 𝔸) :
    P.form x g (v, w) = 0 ↔ w = -(P.baseForm x v * g) := by
  constructor
  · intro h
    have h' := congrArg (fun a : 𝔸 => (g : 𝔸) * a) h
    simp only [form_apply, ← mul_assoc, Unitary.mul_star_self_of_mem g.2,
      one_mul, mul_zero] at h'
    exact eq_neg_of_add_eq_zero_right h'
  · intro h
    simp [form_apply, h]

omit [ContinuousStar 𝔸] in
theorem horizontal_isUnitaryTangent (P : SmoothPlanarConnection 𝔸)
    (x v : ℝ × ℝ) (g : 𝔸) :
    IsUnitaryTangent g (-(P.baseForm x v * g)) := by
  simp only [IsUnitaryTangent, star_neg, star_mul, P.baseForm_anti]
  noncomm_ring

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem form_along (P : SmoothPlanarConnection 𝔸) {T : ℝ} (γ : C1PathOn T)
    (t : ℝ) (g w : 𝔸) :
    P.form (γ.x t, γ.y t) g ((γ.vx t, γ.vy t), w) =
      star g * (P.toContinuousPlanarConnection.along γ t * g + w) := rfl

theorem exists_horizontalLift [CompleteSpace 𝔸] (P : SmoothPlanarConnection 𝔸) {T : ℝ}
    (γ : C1PathOn T) (hT : 0 ≤ T) (a : unitary 𝔸) :
    ∃ g : ℝ → 𝔸, g 0 = (a : 𝔸) ∧
      P.toContinuousPlanarConnection.HorizontalAlong γ g ∧
      ∀ t ∈ Icc (0 : ℝ) T, g t ∈ unitary 𝔸 ∧
        P.form (γ.x t, γ.y t) (g t)
          ((γ.vx t, γ.vy t), -(P.toContinuousPlanarConnection.along γ t * g t)) = 0 := by
  obtain ⟨g, h0, hg, hu⟩ := P.toContinuousPlanarConnection.exists_horizontalAlong_from γ hT a
  refine ⟨g, h0, hg, fun t ht => ⟨hu t ht, ?_⟩⟩
  rw [form_along]
  simp

def linear : SmoothPlanarConnection (Quaternion ℝ) where
  toContinuousPlanarConnection := linearConnection
  smooth₁ := linearConnection_smooth.1
  smooth₂ := linearConnection_smooth.2

example : ∃ g : ℝ → Quaternion ℝ, g 0 = (1 : Quaternion ℝ) ∧
    linear.toContinuousPlanarConnection.HorizontalAlong (C1PathOn.parabola 1) g := by
  obtain ⟨g, h0, hg, _⟩ := linear.exists_horizontalLift (C1PathOn.parabola 1) (by norm_num) 1
  exact ⟨g, h0, hg⟩

assert_pure_kernel form_smooth
assert_pure_kernel form_anti
assert_pure_kernel form_vertical
assert_pure_kernel form_right_equivariant
assert_pure_kernel rightAction_hasFDerivAt
assert_pure_kernel verticalCurve_hasDerivAt
assert_pure_kernel verticalCurve_unitary
assert_pure_kernel form_eq_zero_iff
assert_pure_kernel horizontal_isUnitaryTangent
assert_pure_kernel exists_horizontalLift

end SmoothPlanarConnection

structure SmoothUnitaryFrame (𝔸 : Type*) [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [StarRing 𝔸] where
  val : (ℝ × ℝ) → 𝔸
  mem_unitary : ∀ x, val x ∈ unitary 𝔸
  smooth : ContDiff ℝ ⊤ val

namespace SmoothUnitaryFrame

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem hasFDerivAt (u : SmoothUnitaryFrame 𝔸) (x : ℝ × ℝ) :
    HasFDerivAt u.val (fderiv ℝ u.val x) x :=
  (u.smooth.differentiable (by simp) x).hasFDerivAt

theorem derivative_unitary (u : SmoothUnitaryFrame 𝔸) (x v : ℝ × ℝ) :
    fderiv ℝ u.val x v * star (u.val x) + u.val x * star (fderiv ℝ u.val x v) = 0 := by
  have h := (u.hasFDerivAt x).mul' (u.hasFDerivAt x).star
  have heq : u.val * (fun y => star (u.val y)) = (fun _ => (1 : 𝔸)) :=
    funext fun y => Unitary.mul_star_self_of_mem (u.mem_unitary y)
  rw [heq] at h
  have hv := congrArg (fun L : (ℝ × ℝ) →L[ℝ] 𝔸 => L v)
    (h.unique (hasFDerivAt_const (1 : 𝔸) x))
  simpa [add_comm] using hv

def gaugeForm (u : SmoothUnitaryFrame 𝔸) (P : SmoothPlanarConnection 𝔸)
    (x : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] 𝔸 :=
  ((ContinuousLinearMap.mul ℝ 𝔸).flip (star (u.val x))).comp
    ((ContinuousLinearMap.mul ℝ 𝔸 (u.val x)).comp (P.baseForm x) - fderiv ℝ u.val x)

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
@[simp] theorem gaugeForm_apply (u : SmoothUnitaryFrame 𝔸) (P : SmoothPlanarConnection 𝔸)
    (x v : ℝ × ℝ) :
    u.gaugeForm P x v = (u.val x * P.baseForm x v - fderiv ℝ u.val x v) * star (u.val x) := rfl

theorem gaugeForm_anti (u : SmoothUnitaryFrame 𝔸) (P : SmoothPlanarConnection 𝔸)
    (x v : ℝ × ℝ) : star (u.gaugeForm P x v) = -u.gaugeForm P x v := by
  have hd := eq_neg_of_add_eq_zero_right (u.derivative_unitary x v)
  simp only [gaugeForm_apply, star_mul, star_sub, star_star, P.baseForm_anti]
  noncomm_ring [hd]

theorem gaugeForm_smooth (u : SmoothUnitaryFrame 𝔸) (P : SmoothPlanarConnection 𝔸)
    (v : ℝ × ℝ) : ContDiff ℝ ⊤ (fun x => u.gaugeForm P x v) := by
  have hA : ContDiff ℝ ⊤ (fun x : ℝ × ℝ => P.baseForm x v) :=
    (contDiff_const.smul P.smooth₁).add (contDiff_const.smul P.smooth₂)
  have hd : ContDiff ℝ ⊤ (fun x => fderiv ℝ u.val x v) :=
    (u.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  exact ((u.smooth.mul hA).sub hd).mul ((starL' ℝ : 𝔸 ≃L[ℝ] 𝔸).contDiff.comp u.smooth)

def gauge (u : SmoothUnitaryFrame 𝔸) (P : SmoothPlanarConnection 𝔸) :
    SmoothPlanarConnection 𝔸 where
  A₁ := fun x y => u.gaugeForm P (x, y) (1, 0)
  A₂ := fun x y => u.gaugeForm P (x, y) (0, 1)
  cont₁ := (u.gaugeForm_smooth P (1, 0)).continuous
  cont₂ := (u.gaugeForm_smooth P (0, 1)).continuous
  anti₁ := fun x y => u.gaugeForm_anti P (x, y) (1, 0)
  anti₂ := fun x y => u.gaugeForm_anti P (x, y) (0, 1)
  smooth₁ := u.gaugeForm_smooth P (1, 0)
  smooth₂ := u.gaugeForm_smooth P (0, 1)

theorem gauge_baseForm (u : SmoothUnitaryFrame 𝔸) (P : SmoothPlanarConnection 𝔸)
    (x v : ℝ × ℝ) : (u.gauge P).baseForm x v = u.gaugeForm P x v := by
  have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
  change v.1 • u.gaugeForm P x (1, 0) + v.2 • u.gaugeForm P x (0, 1) = _
  conv_rhs => rw [hv, map_add, map_smul, map_smul]

theorem form_gauge (u : SmoothUnitaryFrame 𝔸) (P : SmoothPlanarConnection 𝔸)
    (x v : ℝ × ℝ) (g w : 𝔸) :
    (u.gauge P).form x (u.val x * g)
      (v, fderiv ℝ u.val x v * g + u.val x * w) = P.form x g (v, w) := by
  have hu : star (u.val x) * u.val x = 1 := Unitary.star_mul_self_of_mem (u.mem_unitary x)
  have cancel (a : 𝔸) : star (u.val x) * (u.val x * a) = a := by
    rw [← mul_assoc, hu, one_mul]
  rw [SmoothPlanarConnection.form_apply, gauge_baseForm, gaugeForm_apply]
  simp only [sub_mul, mul_add, mul_assoc, cancel, star_mul]
  noncomm_ring [hu]
  simp [cancel, SmoothPlanarConnection.form_apply, mul_add]

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem hasDerivWithinAt_along (u : SmoothUnitaryFrame 𝔸) {T : ℝ}
    (γ : C1PathOn T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun s => u.val (γ.x s, γ.y s))
      (fderiv ℝ u.val (γ.x t, γ.y t) (γ.vx t, γ.vy t)) (Icc (0 : ℝ) T) t :=
  (u.hasFDerivAt (γ.x t, γ.y t)).comp_hasDerivWithinAt t (γ.hasDerivWithinAt ht)

theorem horizontalAlong_gauge (u : SmoothUnitaryFrame 𝔸) (P : SmoothPlanarConnection 𝔸)
    {T : ℝ} (γ : C1PathOn T) {g : ℝ → 𝔸}
    (hg : P.toContinuousPlanarConnection.HorizontalAlong γ g) :
    (u.gauge P).toContinuousPlanarConnection.HorizontalAlong γ
      (fun t => u.val (γ.x t, γ.y t) * g t) := by
  intro t ht
  have hd := (u.hasDerivWithinAt_along γ ht).mul (hg t ht)
  have hA : (u.gauge P).toContinuousPlanarConnection.along γ t =
      u.gaugeForm P (γ.x t, γ.y t) (γ.vx t, γ.vy t) :=
    by simpa only [SmoothPlanarConnection.baseForm_apply,
      ContinuousPlanarConnection.along] using u.gauge_baseForm P (γ.x t, γ.y t) (γ.vx t, γ.vy t)
  have cancel (a : 𝔸) : star (u.val (γ.x t, γ.y t)) *
      (u.val (γ.x t, γ.y t) * a) = a := by
    rw [← mul_assoc, Unitary.star_mul_self_of_mem (u.mem_unitary _), one_mul]
  convert hd using 1
  rw [hA, gaugeForm_apply]
  change -((u.val (γ.x t, γ.y t) * P.toContinuousPlanarConnection.along γ t -
    fderiv ℝ u.val (γ.x t, γ.y t) (γ.vx t, γ.vy t)) *
      star (u.val (γ.x t, γ.y t)) * (u.val (γ.x t, γ.y t) * g t)) = _
  simp only [sub_mul, mul_assoc, cancel]
  noncomm_ring

theorem horizontalLift_change_frame [CompleteSpace 𝔸] (u : SmoothUnitaryFrame 𝔸)
    (P : SmoothPlanarConnection 𝔸) {T : ℝ} (γ : C1PathOn T) {g h : ℝ → 𝔸}
    (hg : P.toContinuousPlanarConnection.HorizontalAlong γ g)
    (hh : (u.gauge P).toContinuousPlanarConnection.HorizontalAlong γ h)
    (h0 : h 0 = u.val (γ.x 0, γ.y 0) * g 0) :
    EqOn h (fun t => u.val (γ.x t, γ.y t) * g t) (Icc (0 : ℝ) T) :=
  (u.gauge P).toContinuousPlanarConnection.horizontalAlong_unique γ hh
    (u.horizontalAlong_gauge P γ hg) h0

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem change_frame_unitary (u : SmoothUnitaryFrame 𝔸) (x : ℝ × ℝ) {g : 𝔸}
    (hg : g ∈ unitary 𝔸) : u.val x * g ∈ unitary 𝔸 :=
  (unitary 𝔸).mul_mem (u.mem_unitary x) hg

theorem exists_compatible_lifts [CompleteSpace 𝔸] (u : SmoothUnitaryFrame 𝔸)
    (P : SmoothPlanarConnection 𝔸)
    {T : ℝ} (γ : C1PathOn T) (hT : 0 ≤ T) (a : unitary 𝔸) :
    ∃ g h : ℝ → 𝔸, g 0 = (a : 𝔸) ∧
      h 0 = u.val (γ.x 0, γ.y 0) * a ∧
      P.toContinuousPlanarConnection.HorizontalAlong γ g ∧
      (u.gauge P).toContinuousPlanarConnection.HorizontalAlong γ h ∧
      EqOn h (fun t => u.val (γ.x t, γ.y t) * g t) (Icc (0 : ℝ) T) ∧
      ∀ t ∈ Icc (0 : ℝ) T, g t ∈ unitary 𝔸 ∧ h t ∈ unitary 𝔸 := by
  obtain ⟨g, hg0, hg, hgu⟩ := P.toContinuousPlanarConnection.exists_horizontalAlong_from γ hT a
  let b : unitary 𝔸 := ⟨u.val (γ.x 0, γ.y 0) * a, u.change_frame_unitary _ a.2⟩
  obtain ⟨h, hh0, hh, hhu⟩ :=
    (u.gauge P).toContinuousPlanarConnection.exists_horizontalAlong_from γ hT b
  refine ⟨g, h, hg0, hh0, hg, hh, u.horizontalLift_change_frame P γ hg hh ?_,
    fun t ht => ⟨hgu t ht, hhu t ht⟩⟩
  simpa [hg0] using hh0

def comp (v u : SmoothUnitaryFrame 𝔸) : SmoothUnitaryFrame 𝔸 where
  val := fun x => v.val x * u.val x
  mem_unitary := fun x => (unitary 𝔸).mul_mem (v.mem_unitary x) (u.mem_unitary x)
  smooth := v.smooth.mul u.smooth

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem comp_fderiv (v u : SmoothUnitaryFrame 𝔸) (x a : ℝ × ℝ) :
    fderiv ℝ (v.comp u).val x a =
      fderiv ℝ v.val x a * u.val x + v.val x * fderiv ℝ u.val x a := by
  have h := congrArg (fun L : (ℝ × ℝ) →L[ℝ] 𝔸 => L a)
    ((v.hasFDerivAt x).mul' (u.hasFDerivAt x)).fderiv
  convert h using 1 <;> try rfl
  change fderiv ℝ v.val x a * u.val x + v.val x * fderiv ℝ u.val x a =
    v.val x * fderiv ℝ u.val x a + fderiv ℝ v.val x a * u.val x
  exact add_comm _ _

theorem gauge_comp_baseForm (v u : SmoothUnitaryFrame 𝔸) (P : SmoothPlanarConnection 𝔸)
    (x a : ℝ × ℝ) :
    ((v.comp u).gauge P).baseForm x a = (v.gauge (u.gauge P)).baseForm x a := by
  rw [gauge_baseForm, gauge_baseForm, gaugeForm_apply, gaugeForm_apply,
    gauge_baseForm, gaugeForm_apply, comp_fderiv]
  change ((v.val x * u.val x) * P.baseForm x a -
    (fderiv ℝ v.val x a * u.val x + v.val x * fderiv ℝ u.val x a)) *
      star (v.val x * u.val x) = _
  have cancel (b : 𝔸) : u.val x * (star (u.val x) * b) = b := by
    rw [← mul_assoc, Unitary.mul_star_self_of_mem (u.mem_unitary x), one_mul]
  simp only [star_mul, sub_mul, add_mul, mul_sub, mul_assoc, cancel]
  noncomm_ring

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem comp_coordinates (v u : SmoothUnitaryFrame 𝔸) (x : ℝ × ℝ) (g : 𝔸) :
    (v.comp u).val x * g = v.val x * (u.val x * g) := mul_assoc _ _ _

def inv (u : SmoothUnitaryFrame 𝔸) : SmoothUnitaryFrame 𝔸 where
  val := fun x => star (u.val x)
  mem_unitary := fun x => Unitary.star_mem (u.mem_unitary x)
  smooth := (starL' ℝ : 𝔸 ≃L[ℝ] 𝔸).contDiff.comp u.smooth

theorem gauge_inv_baseForm (u : SmoothUnitaryFrame 𝔸) (P : SmoothPlanarConnection 𝔸)
    (x a : ℝ × ℝ) :
    (u.inv.gauge (u.gauge P)).baseForm x a = P.baseForm x a := by
  rw [← gauge_comp_baseForm, gauge_baseForm, gaugeForm_apply]
  have hconst : (u.inv.comp u).val = fun _ => (1 : 𝔸) :=
    funext fun y => Unitary.star_mul_self_of_mem (u.mem_unitary y)
  rw [hconst]
  simp

theorem horizontalAlong_gauge_iff (u : SmoothUnitaryFrame 𝔸) (P : SmoothPlanarConnection 𝔸)
    {T : ℝ} (γ : C1PathOn T) (g : ℝ → 𝔸) :
    (u.gauge P).toContinuousPlanarConnection.HorizontalAlong γ
        (fun t => u.val (γ.x t, γ.y t) * g t) ↔
      P.toContinuousPlanarConnection.HorizontalAlong γ g := by
  constructor
  · intro h
    have hb := u.inv.horizontalAlong_gauge (u.gauge P) γ h
    have hfun : (fun t => u.inv.val (γ.x t, γ.y t) *
        (u.val (γ.x t, γ.y t) * g t)) = g := by
      funext t
      change star (u.val (γ.x t, γ.y t)) * (u.val (γ.x t, γ.y t) * g t) = g t
      rw [← mul_assoc, Unitary.star_mul_self_of_mem (u.mem_unitary _), one_mul]
    rw [hfun] at hb
    intro t ht
    have hA : (u.inv.gauge (u.gauge P)).toContinuousPlanarConnection.along γ t =
        P.toContinuousPlanarConnection.along γ t := by
      simpa only [SmoothPlanarConnection.baseForm_apply, ContinuousPlanarConnection.along]
        using u.gauge_inv_baseForm P (γ.x t, γ.y t) (γ.vx t, γ.vy t)
    simpa only [hA] using hb t ht
  · exact u.horizontalAlong_gauge P γ

def rotating : SmoothUnitaryFrame (Quaternion ℝ) where
  val := fun x => Real.cos x.1 • (1 : Quaternion ℝ) + Real.sin x.1 • quatI
  mem_unitary := by
    intro x
    rw [Unitary.mem_iff]
    constructor <;> ext <;>
      simp [quatI, Quaternion.re_one, Quaternion.imI_one,
        Quaternion.imJ_one, Quaternion.imK_one] <;> nlinarith [Real.sin_sq_add_cos_sq x.1]
  smooth := (Real.contDiff_cos.comp contDiff_fst |>.smul contDiff_const).add
    (Real.contDiff_sin.comp contDiff_fst |>.smul contDiff_const)

theorem rotating_fderiv_origin :
    fderiv ℝ rotating.val (0, 0) (1, 0) = quatI := by
  have hpath : HasDerivAt (fun t : ℝ => (t, (0 : ℝ))) (1, 0) 0 :=
    (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 0)
  have h := (rotating.hasFDerivAt (0, 0)).comp_hasDerivAt (f := fun t : ℝ => (t, 0)) 0 hpath
  have h' : HasDerivAt (fun t : ℝ => rotating.val (t, 0)) quatI 0 := by
    convert ((Real.hasDerivAt_cos 0).smul_const (1 : Quaternion ℝ)).add
      ((Real.hasDerivAt_sin 0).smul_const quatI) using 1 <;> try rfl
    simp
  exact h.unique h'

theorem rotating_gauge_linear_first_origin :
    (rotating.gauge SmoothPlanarConnection.linear).A₁ 0 0 = -quatI := by
  change (rotating.val (0, 0) * SmoothPlanarConnection.linear.baseForm (0, 0) (1, 0) -
    fderiv ℝ rotating.val (0, 0) (1, 0)) * star (rotating.val (0, 0)) = -quatI
  rw [rotating_fderiv_origin]
  simp [rotating, SmoothPlanarConnection.baseForm_apply, SmoothPlanarConnection.linear,
    linearConnection]

theorem derivative_term_essential :
    (rotating.gauge SmoothPlanarConnection.linear).A₁ 0 0 ≠
      rotating.val (0, 0) * SmoothPlanarConnection.linear.A₁ 0 0 *
        star (rotating.val (0, 0)) := by
  rw [rotating_gauge_linear_first_origin]
  simp only [SmoothPlanarConnection.linear, linearConnection, zero_smul, mul_zero, zero_mul]
  intro h
  have hi := congrArg (fun q : Quaternion ℝ => q.imI) h
  norm_num [quatI, Quaternion.imI_zero] at hi

example : ∃ g h : ℝ → Quaternion ℝ, g 0 = quatJ ∧
    h 0 = rotating.val (0, 0) * quatJ ∧
    SmoothPlanarConnection.linear.toContinuousPlanarConnection.HorizontalAlong
      (C1PathOn.parabola 1) g ∧
    (rotating.gauge SmoothPlanarConnection.linear).toContinuousPlanarConnection.HorizontalAlong
      (C1PathOn.parabola 1) h ∧
    EqOn h (fun t => rotating.val (t ^ 2, t) * g t) (Icc (0 : ℝ) 1) := by
  obtain ⟨g, h, hg0, hh0, hg, hh, heq, _⟩ :=
    rotating.exists_compatible_lifts SmoothPlanarConnection.linear (C1PathOn.parabola 1)
      (by norm_num) ⟨quatJ, quatJ_mem_unitary⟩
  exact ⟨g, h, hg0, by simpa [C1PathOn.parabola] using hh0, hg, hh, heq⟩

assert_pure_kernel derivative_unitary
assert_pure_kernel gaugeForm_anti
assert_pure_kernel gaugeForm_smooth
assert_pure_kernel gauge_baseForm
assert_pure_kernel form_gauge
assert_pure_kernel hasDerivWithinAt_along
assert_pure_kernel horizontalAlong_gauge
assert_pure_kernel horizontalLift_change_frame
assert_pure_kernel exists_compatible_lifts
assert_pure_kernel comp_fderiv
assert_pure_kernel gauge_comp_baseForm
assert_pure_kernel comp_coordinates
assert_pure_kernel gauge_inv_baseForm
assert_pure_kernel horizontalAlong_gauge_iff
assert_pure_kernel rotating_fderiv_origin
assert_pure_kernel rotating_gauge_linear_first_origin
assert_pure_kernel derivative_term_essential

end SmoothUnitaryFrame
end PhysProof.UnitaryBundleLift
