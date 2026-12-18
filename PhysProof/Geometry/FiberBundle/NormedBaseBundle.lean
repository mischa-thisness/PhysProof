import PhysProof.Geometry.FiberBundle.NormedBaseAtlas
import PhysProof.Geometry.FiberBundle.NormedBaseGeometry

/-! Normed Base Bundle — This module completes the normed-base principal-bundle and parallel-transport stack in two directions. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric
open scoped Manifold ContDiff

namespace PhysProof.UnitaryBundleLift

namespace QuaternionBase
open QuaternionSphere (unitaryEquiv mem_unitary_iff sphereExtend coe_sphereExtend
  sphereExtend_derivative)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsHorizontal.congr {a b : ℝ} {P : OpenBaseConnection E (Quaternion ℝ)}
    {γ : BaseIntervalPath E a b} {g k : ℝ → QuaternionSphere}
    (hg : IsHorizontal P γ g) (hab : a < b) (heq : EqOn k g (Icc a b)) :
    IsHorizontal P γ k := by
  intro t ht
  have hd := (hg.ode hab t ht).congr
    (fun r hr => congrArg Subtype.val (heq hr)) (congrArg Subtype.val (heq ht))
  have hk : HasDerivWithinAt (fun r => (k r : Quaternion ℝ))
      (-(P.form (γ.pos t) (γ.vel t) * (k t : Quaternion ℝ))) (Icc a b) t := by
    simpa only [heq ht] using hd
  exact ⟨totalCurve_mdifferentiableWithinAt γ k ht hk.differentiableWithinAt,
    totalCurve_horizontal P γ k hab ht hk⟩

theorem IsHorizontal.restrict {a b c d : ℝ} {P : OpenBaseConnection E (Quaternion ℝ)}
    {γ : BaseIntervalPath E a b} {g : ℝ → QuaternionSphere}
    (hg : IsHorizontal P γ g) (hab : a < b) (hcd : c < d) (hsub : Icc c d ⊆ Icc a b) :
    IsHorizontal P (γ.restrict hsub) g := by
  rw [horizontal_iff_ode _ _ _ hcd]
  exact fun t ht => (hg.ode hab t (hsub ht)).mono hsub

theorem IsHorizontal.onDomain {a b : ℝ} {P : OpenBaseConnection E (Quaternion ℝ)}
    {γ : BaseIntervalPath E a b} {g : ℝ → QuaternionSphere}
    (hg : IsHorizontal P γ g) (U : Set E) (hU : IsOpen U) (hsub : U ⊆ P.domain) :
    IsHorizontal (P.onDomain U hU hsub) γ g :=
  hg

variable {ι : Type*}
  (P : OpenBaseConnection E (Quaternion ℝ)) (hP : P.domain = univ)
  (u : ι → BaseUnitaryFrame E (Quaternion ℝ)) (U : ι → Set E) (hU : ∀ i, IsOpen (U i))
  {a b : ℝ} (γ : BaseIntervalPath E a b)

theorem IsHorizontal.in_atlas {g : ℝ → QuaternionSphere}
    (hg : IsHorizontal P γ g) (hab : a < b) :
    (NormedTransportAtlas.ofFrames P hP u U hU).IsHorizontal γ
      (fun t => unitaryEquiv.symm (g t)) := by
  intro c d p
  have ho : P.Horizontal γ (fun t => (g t : Quaternion ℝ)) := hg.ode hab
  have hgauged := (u p.chart).horizontal_gauge P (γ.restrict p.subset) (ho.restrict p.subset)
  refine ⟨fun t => (u p.chart).val (γ.pos t) * (g t : Quaternion ℝ), hgauged, ?_⟩
  intro t ht
  rfl

def atlasCurve (q : (NormedTransportAtlas.ofFrames P hP u U hU).Itinerary γ a b)
    (z : unitary (Quaternion ℝ)) (t : ℝ) : QuaternionSphere := by
  classical
  exact if ht : t ∈ Icc a b then
    unitaryEquiv ((NormedTransportAtlas.ofFrames P hP u U hU).gluedLift γ q z ⟨t, ht⟩)
  else ⟨1, by simp⟩

@[simp]
theorem atlasCurve_eq (q : (NormedTransportAtlas.ofFrames P hP u U hU).Itinerary γ a b)
    (z : unitary (Quaternion ℝ)) {t : ℝ} (ht : t ∈ Icc a b) :
    atlasCurve P hP u U hU γ q z t =
      unitaryEquiv ((NormedTransportAtlas.ofFrames P hP u U hU).gluedLift γ q z ⟨t, ht⟩) := by
  simp [atlasCurve, ht]

@[simp]
theorem atlasCurve_initial (hab : a ≤ b)
    (q : (NormedTransportAtlas.ofFrames P hP u U hU).Itinerary γ a b)
    (z : unitary (Quaternion ℝ)) :
    atlasCurve P hP u U hU γ q z a = unitaryEquiv z := by
  rw [atlasCurve_eq P hP u U hU γ q z ⟨le_rfl, hab⟩,
    (NormedTransportAtlas.ofFrames P hP u U hU).gluedLift_initial γ q z]

theorem atlasCurve_final (hab : a ≤ b)
    (q : (NormedTransportAtlas.ofFrames P hP u U hU).Itinerary γ a b)
    (z : unitary (Quaternion ℝ)) :
    atlasCurve P hP u U hU γ q z b = unitaryEquiv (q.eval z) := by
  rw [atlasCurve_eq P hP u U hU γ q z ⟨hab, le_rfl⟩,
    (NormedTransportAtlas.ofFrames P hP u U hU).gluedLift_final γ q z]

theorem atlasCurve_horizontal (hab : a < b)
    (q : (NormedTransportAtlas.ofFrames P hP u U hU).Itinerary γ a b)
    (z : unitary (Quaternion ℝ)) :
    IsHorizontal P γ (atlasCurve P hP u U hU γ q z) := by
  have hcontains : P.Contains γ := by
    intro t _
    rw [hP]
    exact mem_univ _
  obtain ⟨g, h0, hg⟩ := exists_horizontal P γ hab hcontains (unitaryEquiv z)
  have ha : (NormedTransportAtlas.ofFrames P hP u U hU).IsHorizontal γ
      (fun t => unitaryEquiv.symm (g t)) :=
    hg.in_atlas P hP u U hU γ hab
  have heq := (NormedTransportAtlas.ofFrames P hP u U hU).horizontal_unique γ q z
    (f := fun t => unitaryEquiv.symm (g t)) ha (by
      change unitaryEquiv.symm (g a) = z
      rw [h0]
      exact unitaryEquiv.symm_apply_apply z)
  apply hg.congr hab
  intro t ht
  rw [atlasCurve_eq P hP u U hU γ q z ht, ← congrFun heq ⟨t, ht⟩]
  exact unitaryEquiv.apply_symm_apply (g t)

theorem atlasCurve_chart_horizontal (hab : a < b)
    (q : (NormedTransportAtlas.ofFrames P hP u U hU).Itinerary γ a b)
    (z : unitary (Quaternion ℝ)) {c d : ℝ} (hcd : c < d)
    (p : (NormedTransportAtlas.ofFrames P hP u U hU).Piece γ c d) :
    IsHorizontal ((NormedTransportAtlas.ofFrames P hP u U hU).connection p.chart)
      (γ.restrict p.subset)
      (fun t => frameFiber (u p.chart) (γ.pos t, atlasCurve P hP u U hU γ q z t)) := by
  have hbase := (atlasCurve_horizontal P hP u U hU γ hab q z).restrict hab hcd p.subset
  have hframed := (horizontal_frame_iff (u p.chart) P (γ.restrict p.subset)
    (atlasCurve P hP u U hU γ q z) hcd).mpr hbase
  exact hframed.onDomain (U p.chart) (hU p.chart)
    (by rw [BaseUnitaryFrame.gauge, hP]; exact subset_univ _)

end QuaternionBase

universe u v

structure NormedBundleCocycle (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (𝔸 : Type v) [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [StarRing 𝔸] (ι : Type*) where
  domain : ι → Set E
  isOpen_domain : ∀ i, IsOpen (domain i)
  trans : ι → ι → E → 𝔸
  smooth : ∀ i j, ContDiffOn ℝ ⊤ (trans i j) (domain i ∩ domain j)
  mem_unitary : ∀ i j x, x ∈ domain i ∩ domain j → trans i j x ∈ unitary 𝔸
  self_eq_one : ∀ i x, x ∈ domain i → trans i i x = 1
  symm_eq_star : ∀ i j x, x ∈ domain i ∩ domain j → trans j i x = star (trans i j x)
  cocycle_law : ∀ i j k x, x ∈ domain i ∩ (domain j ∩ domain k) →
    trans j k x * trans i j x = trans i k x

namespace NormedBundleCocycle
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝔸 : Type v} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [StarRing 𝔸]
  {ι : Type*}

@[ext]
theorem ext {C₁ C₂ : NormedBundleCocycle E 𝔸 ι}
    (hdom : C₁.domain = C₂.domain)
    (htrans : C₁.trans = C₂.trans) : C₁ = C₂ := by
  rcases C₁ with ⟨d₁, _, t₁, _, _, _, _, _⟩
  rcases C₂ with ⟨d₂, _, t₂, _, _, _, _, _⟩
  subst hdom htrans
  rfl

theorem symm_mul_self (C : NormedBundleCocycle E 𝔸 ι) (i j : ι) {x : E}
    (hx : x ∈ C.domain i ∩ C.domain j) :
    C.trans j i x * C.trans i j x = 1 := by
  rw [C.symm_eq_star i j x hx]
  exact Unitary.star_mul_self_of_mem (C.mem_unitary i j x hx)

theorem mul_symm_self (C : NormedBundleCocycle E 𝔸 ι) (i j : ι) {x : E}
    (hx : x ∈ C.domain i ∩ C.domain j) :
    C.trans i j x * C.trans j i x = 1 := by
  rw [C.symm_eq_star i j x hx]
  exact Unitary.mul_star_self_of_mem (C.mem_unitary i j x hx)

def unitaryTrans (C : NormedBundleCocycle E 𝔸 ι) (i j : ι) {x : E}
    (hx : x ∈ C.domain i ∩ C.domain j) : unitary 𝔸 :=
  ⟨C.trans i j x, C.mem_unitary i j x hx⟩

@[simp]
theorem coe_unitaryTrans (C : NormedBundleCocycle E 𝔸 ι) (i j : ι) {x : E}
    (hx : x ∈ C.domain i ∩ C.domain j) :
    (C.unitaryTrans i j hx : 𝔸) = C.trans i j x := rfl

@[simp]
theorem unitaryTrans_self (C : NormedBundleCocycle E 𝔸 ι) (i : ι) {x : E}
    (hx : x ∈ C.domain i) :
    C.unitaryTrans i i ⟨hx, hx⟩ = 1 := by
  apply Subtype.ext
  exact C.self_eq_one i x hx

theorem unitaryTrans_symm (C : NormedBundleCocycle E 𝔸 ι) (i j : ι) {x : E}
    (hx : x ∈ C.domain i ∩ C.domain j) :
    C.unitaryTrans j i ⟨hx.2, hx.1⟩ = (C.unitaryTrans i j hx)⁻¹ := by
  apply Subtype.ext
  exact C.symm_eq_star i j x hx

theorem unitaryTrans_cocycle (C : NormedBundleCocycle E 𝔸 ι) (i j k : ι) {x : E}
    (hx : x ∈ C.domain i ∩ (C.domain j ∩ C.domain k)) :
    C.unitaryTrans j k ⟨hx.2.1, hx.2.2⟩ * C.unitaryTrans i j ⟨hx.1, hx.2.1⟩ =
      C.unitaryTrans i k ⟨hx.1, hx.2.2⟩ := by
  apply Subtype.ext
  exact C.cocycle_law i j k x hx

def trivial (U : ι → Set E) (hU : ∀ i, IsOpen (U i)) : NormedBundleCocycle E 𝔸 ι where
  domain := U
  isOpen_domain := hU
  trans := fun _ _ _ => 1
  smooth := fun _ _ => contDiffOn_const
  mem_unitary := fun _ _ _ _ => (unitary 𝔸).one_mem
  self_eq_one := fun _ _ _ => rfl
  symm_eq_star := fun _ _ _ _ => by simp
  cocycle_law := fun _ _ _ _ _ => mul_one 1

section GaugeAction
variable [StarModule ℝ 𝔸] [ContinuousStar 𝔸]

def gaugeTransform (C : NormedBundleCocycle E 𝔸 ι)
    (h : ι → BaseUnitaryFrame E 𝔸) : NormedBundleCocycle E 𝔸 ι where
  domain := C.domain
  isOpen_domain := C.isOpen_domain
  trans := fun i j x => (h j).val x * C.trans i j x * star ((h i).val x)
  smooth := fun i j =>
    (((h j).smooth.contDiffOn.mul (C.smooth i j)).mul
      (h i).inv.smooth.contDiffOn)
  mem_unitary := fun i j x hx =>
    (unitary 𝔸).mul_mem
      ((unitary 𝔸).mul_mem ((h j).mem_unitary x) (C.mem_unitary i j x hx))
      ((h i).inv.mem_unitary x)
  self_eq_one := fun i x hx => by
    rw [C.self_eq_one i x hx, mul_one]
    exact Unitary.mul_star_self_of_mem ((h i).mem_unitary x)
  symm_eq_star := fun i j x hx => by
    rw [C.symm_eq_star i j x hx]
    simp only [star_mul, star_star, mul_assoc]
  cocycle_law := fun i j k x hx => by
    have cancel (w : 𝔸) : star ((h j).val x) * ((h j).val x * w) = w := by
      rw [← mul_assoc, Unitary.star_mul_self_of_mem ((h j).mem_unitary x), one_mul]
    calc
      ((h k).val x * C.trans j k x * star ((h j).val x)) *
          ((h j).val x * C.trans i j x * star ((h i).val x))
        = (h k).val x * C.trans j k x *
            (star ((h j).val x) * ((h j).val x * (C.trans i j x * star ((h i).val x)))) := by
          simp only [mul_assoc]
      _ = (h k).val x * (C.trans j k x * C.trans i j x) * star ((h i).val x) := by
          rw [cancel]; simp only [mul_assoc]
      _ = (h k).val x * C.trans i k x * star ((h i).val x) := by
          rw [C.cocycle_law i j k x hx]

@[simp]
theorem gaugeTransform_identity (C : NormedBundleCocycle E 𝔸 ι) :
    C.gaugeTransform (fun _ => BaseUnitaryFrame.identity) = C := by
  refine ext rfl ?_
  funext i j x
  simp [gaugeTransform, BaseUnitaryFrame.identity]

theorem gaugeTransform_comp (C : NormedBundleCocycle E 𝔸 ι)
    (h₁ h₂ : ι → BaseUnitaryFrame E 𝔸) :
    (C.gaugeTransform h₁).gaugeTransform h₂ =
      C.gaugeTransform (fun i => (h₂ i).comp (h₁ i)) := by
  refine ext rfl ?_
  funext i j x
  simp only [gaugeTransform, BaseUnitaryFrame.comp, star_mul, mul_assoc]

@[simp]
theorem gaugeTransform_inv (C : NormedBundleCocycle E 𝔸 ι)
    (h : ι → BaseUnitaryFrame E 𝔸) :
    (C.gaugeTransform h).gaugeTransform (fun i => (h i).inv) = C := by
  rw [gaugeTransform_comp]
  refine ext rfl ?_
  funext i j x
  simp only [gaugeTransform, BaseUnitaryFrame.comp, BaseUnitaryFrame.inv]
  have hleft : star ((h j).val x) * (h j).val x = 1 :=
    Unitary.star_mul_self_of_mem ((h j).mem_unitary x)
  have hright : star (star ((h i).val x) * (h i).val x) = 1 := by
    rw [Unitary.star_mul_self_of_mem ((h i).mem_unitary x), star_one]
  rw [hleft, hright, one_mul, mul_one]

def ofFrames (u : ι → BaseUnitaryFrame E 𝔸) (U : ι → Set E) (hU : ∀ i, IsOpen (U i)) :
    NormedBundleCocycle E 𝔸 ι :=
  (trivial U hU).gaugeTransform u

@[simp]
theorem ofFrames_domain (u : ι → BaseUnitaryFrame E 𝔸) (U : ι → Set E)
    (hU : ∀ i, IsOpen (U i)) :
    (ofFrames u U hU).domain = U := rfl

@[simp]
theorem ofFrames_trans (u : ι → BaseUnitaryFrame E 𝔸) (U : ι → Set E)
    (hU : ∀ i, IsOpen (U i)) (i j : ι) (x : E) :
    (ofFrames u U hU).trans i j x = (u j).val x * star ((u i).val x) := by
  simp [ofFrames, gaugeTransform, trivial]

theorem ofFrames_trans_eq_atlas_change (P : OpenBaseConnection E 𝔸) (hP : P.domain = univ)
    (u : ι → BaseUnitaryFrame E 𝔸) (U : ι → Set E) (hU : ∀ i, IsOpen (U i))
    (i j : ι) (x : E) :
    (ofFrames u U hU).trans i j x =
      ((NormedTransportAtlas.ofFrames P hP u U hU).change i j).val x := by
  simp [ofFrames_trans, NormedTransportAtlas.ofFrames, BaseUnitaryFrame.comp, BaseUnitaryFrame.inv]

theorem ofFrames_gaugeTransform_inv (u : ι → BaseUnitaryFrame E 𝔸) (U : ι → Set E)
    (hU : ∀ i, IsOpen (U i)) :
    (ofFrames u U hU).gaugeTransform (fun i => (u i).inv) = trivial U hU :=
  gaugeTransform_inv (trivial U hU) u

end GaugeAction
end NormedBundleCocycle

namespace FourDimAtlasExample
open QuaternionBase

def lowerHalfPiece : atlas.Piece NormedBaseExample.path 0 (1 / 2) where
  lower := le_rfl
  upper := by norm_num
  ordered := by norm_num
  chart := false
  contains := by
    intro t ht
    change t ^ 1 < 3 / 4
    linarith [ht.2]

def seamCrossingPiece : atlas.Piece NormedBaseExample.path (1 / 3) (2 / 3) where
  lower := by norm_num
  upper := by norm_num
  ordered := by norm_num
  chart := true
  contains := by
    intro t ht
    change 1 / 4 < t ^ 1
    linarith [ht.1]

theorem atlasCurve_horizontal (z : unitary (Quaternion ℝ)) :
    QuaternionBase.IsHorizontal NormedBaseExample.connection NormedBaseExample.path
      (QuaternionBase.atlasCurve NormedBaseExample.connection rfl frames domain domain_open
        NormedBaseExample.path (itinerary (1 / 2) (by norm_num) (by norm_num)) z) :=
  QuaternionBase.atlasCurve_horizontal NormedBaseExample.connection rfl frames domain domain_open
    NormedBaseExample.path zero_lt_one (itinerary (1 / 2) (by norm_num) (by norm_num)) z

theorem atlasCurve_horizontal_across_seam (z : unitary (Quaternion ℝ)) :
    QuaternionBase.IsHorizontal (atlas.connection true)
      (NormedBaseExample.path.restrict seamCrossingPiece.subset)
      (fun t => frameFiber (frames true)
        (NormedBaseExample.path.pos t,
          QuaternionBase.atlasCurve NormedBaseExample.connection rfl frames domain domain_open
            NormedBaseExample.path (itinerary (1 / 2) (by norm_num) (by norm_num)) z t)) :=
  QuaternionBase.atlasCurve_chart_horizontal NormedBaseExample.connection rfl frames domain
    domain_open NormedBaseExample.path zero_lt_one
    (itinerary (1 / 2) (by norm_num) (by norm_num)) z (by norm_num) seamCrossingPiece

def cocycle : NormedBundleCocycle Base (Quaternion ℝ) Bool :=
  NormedBundleCocycle.ofFrames frames domain domain_open

theorem cocycle_trans_false_true (x : Base) :
    cocycle.trans false true x = QuaternionBase.movingFourFrame.val x := by
  simp [cocycle, NormedBundleCocycle.ofFrames_trans, frames, BaseUnitaryFrame.identity]

theorem cocycle_nonconstant_on_overlap :
    ∃ x y : Base,
      x ∈ cocycle.domain false ∩ cocycle.domain true ∧
      y ∈ cocycle.domain false ∩ cocycle.domain true ∧
      cocycle.trans false true x ≠ cocycle.trans false true y := by
  refine ⟨fun _ => 1 / 3, fun _ => 1 / 2, ?_, ?_, ?_⟩
  · simp only [cocycle, NormedBundleCocycle.ofFrames_domain, domain, mem_inter_iff, mem_setOf_eq]
    norm_num
  · simp only [cocycle, NormedBundleCocycle.ofFrames_domain, domain, mem_inter_iff, mem_setOf_eq]
    norm_num
  · rw [cocycle_trans_false_true, cocycle_trans_false_true]
    intro h
    have hre := congrArg (fun q : Quaternion ℝ => q.re) h
    simp [QuaternionBase.movingFourFrame, SmoothUnitaryFrame.rotating, quatI] at hre
    have hstrict : Real.cos (1 / 2) < Real.cos (1 / 3) :=
      Real.strictAntiOn_cos
        ⟨by positivity, by linarith [Real.two_le_pi]⟩
        ⟨by positivity, by linarith [Real.two_le_pi]⟩
        (by norm_num)
    linarith

example (z : unitary (Quaternion ℝ)) :
    QuaternionBase.IsHorizontal NormedBaseExample.connection NormedBaseExample.path
      (QuaternionBase.atlasCurve NormedBaseExample.connection rfl frames domain domain_open
        NormedBaseExample.path (itinerary (1 / 2) (by norm_num) (by norm_num)) z) :=
  atlasCurve_horizontal z

end FourDimAtlasExample

assert_no_sorry QuaternionBase.IsHorizontal.congr
assert_no_sorry QuaternionBase.IsHorizontal.restrict
assert_no_sorry QuaternionBase.IsHorizontal.in_atlas
assert_no_sorry QuaternionBase.atlasCurve
assert_no_sorry QuaternionBase.atlasCurve_initial
assert_no_sorry QuaternionBase.atlasCurve_final
assert_no_sorry QuaternionBase.atlasCurve_horizontal
assert_no_sorry QuaternionBase.atlasCurve_chart_horizontal
assert_no_sorry NormedBundleCocycle.symm_mul_self
assert_no_sorry NormedBundleCocycle.mul_symm_self
assert_no_sorry NormedBundleCocycle.unitaryTrans_self
assert_no_sorry NormedBundleCocycle.unitaryTrans_symm
assert_no_sorry NormedBundleCocycle.unitaryTrans_cocycle
assert_no_sorry NormedBundleCocycle.gaugeTransform
assert_no_sorry NormedBundleCocycle.gaugeTransform_identity
assert_no_sorry NormedBundleCocycle.gaugeTransform_comp
assert_no_sorry NormedBundleCocycle.gaugeTransform_inv
assert_no_sorry NormedBundleCocycle.ofFrames
assert_no_sorry NormedBundleCocycle.ofFrames_trans_eq_atlas_change
assert_no_sorry NormedBundleCocycle.ofFrames_gaugeTransform_inv
assert_no_sorry FourDimAtlasExample.atlasCurve_horizontal
assert_no_sorry FourDimAtlasExample.atlasCurve_horizontal_across_seam
assert_no_sorry FourDimAtlasExample.cocycle
assert_no_sorry FourDimAtlasExample.cocycle_nonconstant_on_overlap

assert_pure_kernel QuaternionBase.IsHorizontal.congr
assert_pure_kernel QuaternionBase.IsHorizontal.restrict
assert_pure_kernel QuaternionBase.IsHorizontal.in_atlas
assert_pure_kernel QuaternionBase.atlasCurve
assert_pure_kernel QuaternionBase.atlasCurve_initial
assert_pure_kernel QuaternionBase.atlasCurve_final
assert_pure_kernel QuaternionBase.atlasCurve_horizontal
assert_pure_kernel QuaternionBase.atlasCurve_chart_horizontal
assert_pure_kernel NormedBundleCocycle.symm_mul_self
assert_pure_kernel NormedBundleCocycle.mul_symm_self
assert_pure_kernel NormedBundleCocycle.unitaryTrans_self
assert_pure_kernel NormedBundleCocycle.unitaryTrans_symm
assert_pure_kernel NormedBundleCocycle.unitaryTrans_cocycle
assert_pure_kernel NormedBundleCocycle.gaugeTransform
assert_pure_kernel NormedBundleCocycle.gaugeTransform_identity
assert_pure_kernel NormedBundleCocycle.gaugeTransform_comp
assert_pure_kernel NormedBundleCocycle.gaugeTransform_inv
assert_pure_kernel NormedBundleCocycle.ofFrames
assert_pure_kernel NormedBundleCocycle.ofFrames_trans_eq_atlas_change
assert_pure_kernel NormedBundleCocycle.ofFrames_gaugeTransform_inv
assert_pure_kernel FourDimAtlasExample.atlasCurve_horizontal
assert_pure_kernel FourDimAtlasExample.atlasCurve_horizontal_across_seam
assert_pure_kernel FourDimAtlasExample.cocycle
assert_pure_kernel FourDimAtlasExample.cocycle_nonconstant_on_overlap

end PhysProof.UnitaryBundleLift
