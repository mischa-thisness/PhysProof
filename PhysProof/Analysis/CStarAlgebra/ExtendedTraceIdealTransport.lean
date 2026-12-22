import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import PhysProof.Util.AssertPureKernel

/-! Extended Trace-Cone Ideal Transport — Closed ideals and idempotents. -/

set_option linter.style.longLine false

noncomputable section

open Filter Topology Unitization CStarAlgebra
open scoped NNReal ENNReal ComplexOrder

namespace PhysProof.Analysis.CStarAlgebra.ExtendedTraceIdealTransport

universe u

abbrev PosElem (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :=
  {a : A // 0 ≤ a}

namespace PosElem

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

def zero : PosElem A := ⟨0, le_rfl⟩

def add (a b : PosElem A) : PosElem A := ⟨a.val + b.val, add_nonneg a.property b.property⟩

def scale (r : ℝ≥0) (a : PosElem A) : PosElem A :=
  ⟨(r : ℝ) • a.val, smul_nonneg r.val_nonneg a.property⟩

def starMul (x : A) : PosElem A := ⟨star x * x, star_mul_self_nonneg x⟩

def mulStar (x : A) : PosElem A := ⟨x * star x, mul_star_self_nonneg x⟩

def epsCut (a : PosElem A) (ε : ℝ≥0) : PosElem A :=
  ⟨cfcₙ (fun t : ℝ => max (t - (ε : ℝ)) 0) a.val,
    cfcₙ_nonneg (fun _ _ => le_max_right _ _)⟩

theorem epsCut_le (a : PosElem A) (ε : ℝ≥0) : epsCut a ε ≤ a := by
  change cfcₙ (fun t : ℝ => max (t - (ε : ℝ)) 0) a.val ≤ a.val
  calc
    cfcₙ (fun t : ℝ => max (t - (ε : ℝ)) 0) a.val
      ≤ cfcₙ (id : ℝ → ℝ) a.val := by
        refine cfcₙ_mono fun t ht => ?_
        have h0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg a.val a.property t ht
        exact max_le (sub_le_self t ε.val_nonneg) h0
    _ = a.val := cfcₙ_id ℝ a.val

end PosElem

structure ExtendedTrace (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] where
  toFun : PosElem A → ℝ≥0∞
  map_zero : toFun PosElem.zero = 0
  map_add : ∀ a b, toFun (PosElem.add a b) = toFun a + toFun b
  map_scale : ∀ (r : ℝ≥0), 0 < r → ∀ a, toFun (PosElem.scale r a) = (r : ℝ≥0∞) * toFun a
  tracial : ∀ x : A, toFun (PosElem.starMul x) = toFun (PosElem.mulStar x)
  lowerSemicontinuous : LowerSemicontinuous toFun

scoped instance {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    CoeFun (ExtendedTrace A) (fun _ => PosElem A → ℝ≥0∞) :=
  ⟨ExtendedTrace.toFun⟩

structure ClosedTwoSidedIdeal (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] where
  carrier : NonUnitalStarSubalgebra ℂ A
  isClosed' : IsClosed (carrier : Set A)
  mul_mem_left' : ∀ (x y : A), y ∈ carrier → x * y ∈ carrier
  mul_mem_right' : ∀ (x y : A), x ∈ carrier → x * y ∈ carrier

scoped instance {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    SetLike (ClosedTwoSidedIdeal A) A where
  coe I := (I.carrier : Set A)
  coe_injective I J h := by
    cases I
    cases J
    congr
    exact SetLike.coe_injective h

@[ext] theorem ClosedTwoSidedIdeal.ext {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {I J : ClosedTwoSidedIdeal A} (h : ∀ x, x ∈ I ↔ x ∈ J) : I = J :=
  SetLike.ext h

scoped instance {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    PartialOrder (ClosedTwoSidedIdeal A) :=
  PartialOrder.lift (fun I : ClosedTwoSidedIdeal A => (I : Set A)) SetLike.coe_injective

section Core

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

namespace ExtendedTrace

@[ext] theorem ext {τ σ : ExtendedTrace A} (h : ∀ a, τ a = σ a) : τ = σ := by
  cases τ
  cases σ
  congr
  exact funext h

def add (τ σ : ExtendedTrace A) : ExtendedTrace A where
  toFun a := τ a + σ a
  map_zero := by rw [τ.map_zero, σ.map_zero, add_zero]
  map_add a b := by rw [τ.map_add, σ.map_add]; ac_rfl
  map_scale r hr a := by rw [τ.map_scale r hr, σ.map_scale r hr, mul_add]
  tracial x := by rw [τ.tracial x, σ.tracial x]
  lowerSemicontinuous := τ.lowerSemicontinuous.add σ.lowerSemicontinuous

theorem add_apply (τ σ : ExtendedTrace A) (a : PosElem A) :
    (τ.add σ) a = τ a + σ a := rfl

def zero : ExtendedTrace A where
  toFun _ := 0
  map_zero := rfl
  map_add _ _ := (add_zero _).symm
  map_scale _ _ _ := (mul_zero _).symm
  tracial _ := rfl
  lowerSemicontinuous := lowerSemicontinuous_const

theorem monotone (τ : ExtendedTrace A) : Monotone τ := by
  intro a b hab
  have hsub : 0 ≤ b.val - a.val := sub_nonneg.mpr hab
  have hadd : b = PosElem.add a ⟨b.val - a.val, hsub⟩ := by
    apply Subtype.ext
    simp [PosElem.add]
  rw [hadd, τ.map_add]
  exact le_self_add

theorem map_scale_all (τ : ExtendedTrace A) (r : ℝ≥0) (a : PosElem A) :
    τ (PosElem.scale r a) = (r : ℝ≥0∞) * τ a := by
  by_cases hr : r = 0
  · subst hr
    have h0 : PosElem.scale 0 a = PosElem.zero := by
      apply Subtype.ext
      simp [PosElem.scale, PosElem.zero]
    rw [h0, τ.map_zero]
    simp
  · exact τ.map_scale r (pos_iff_ne_zero.mpr hr) a

theorem idempotent_eq_zero_or_top {τ : ExtendedTrace A} (hτ : τ.add τ = τ) (a : PosElem A) :
    τ a = 0 ∨ τ a = ∞ := by
  have heq : τ a + τ a = τ a := congrArg (fun σ : ExtendedTrace A => σ a) hτ
  by_cases htop : τ a = ∞
  · exact Or.inr htop
  · left
    have h2 : (τ a).toReal + (τ a).toReal = (τ a).toReal := by
      rw [← ENNReal.toReal_add htop htop, heq]
    have h0 : (τ a).toReal = 0 := by linarith
    exact (ENNReal.toReal_eq_zero_iff (τ a)).mp h0 |>.resolve_right htop

end ExtendedTrace

theorem residual_norm_sq_le {x b e : A}
    (hxb : star x * x ≤ b) (he : IsSelfAdjoint e) (he1 : ‖e‖ ≤ 1) :
    ‖x - x * e‖ ^ 2 ≤ 2 * ‖b - e * b‖ := by
  have heS : star e = e := he.star_eq
  have hle : star (x - x * e) * (x - x * e) ≤ b - e * b - b * e + e * b * e := by
    rw [← Unitization.inr_le_inr_iff ℂ]
    have hh := star_left_conjugate_le_conjugate
      ((Unitization.inr_le_inr_iff ℂ).mpr hxb) (1 - (e : Unitization ℂ A))
    convert hh using 1 <;>
      simp only [inr_add, inr_sub, inr_mul, star_sub, star_one, ← inr_star, star_mul, heS] <;>
      noncomm_ring
  calc
    ‖x - x * e‖ ^ 2 = ‖star (x - x * e) * (x - x * e)‖ := by
      rw [CStarRing.norm_star_mul_self, pow_two]
    _ ≤ ‖b - e * b - b * e + e * b * e‖ :=
        CStarAlgebra.norm_le_norm_of_le_of_nonneg hle (star_mul_self_nonneg _)
    _ = ‖(b - e * b) - (b - e * b) * e‖ := by congr 1; noncomm_ring
    _ ≤ ‖b - e * b‖ + ‖(b - e * b) * e‖ := norm_sub_le _ _
    _ ≤ ‖b - e * b‖ + ‖b - e * b‖ * ‖e‖ := add_le_add_right (norm_mul_le _ _) _
    _ ≤ 2 * ‖b - e * b‖ := by nlinarith [norm_nonneg (b - e * b)]

theorem closedIdeal_mem_of_star_mul_le (I : ClosedTwoSidedIdeal A) {x b : A}
    (hb0 : 0 ≤ b) (hbI : b ∈ I) (hxb : star x * x ≤ b) : x ∈ I := by
  have hlim : ∀ ε > (0 : ℝ), ∃ y ∈ (I : Set A), ‖x - y‖ < ε := by
    intro ε hε
    let δ : ℝ := ε ^ 2 / 4
    have hδ : 0 < δ := by positivity
    let f : ℝ → ℝ := fun t => t / (t + δ)
    have hf_cont : ContinuousOn f (quasispectrum ℝ b) := by
      refine continuousOn_id.div (continuousOn_id.add continuousOn_const) fun t ht => ?_
      have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg b hb0 t ht
      exact ne_of_gt (add_pos_of_nonneg_of_pos ht0 hδ)
    have hf0 : f 0 = 0 := by simp [f]
    let e : A := cfcₙ f b
    have heI : e ∈ I.carrier := by
      have : IsClosed (I.carrier : Set A) := I.isClosed'
      exact cfcₙ_mem f hbI
    have he0 : 0 ≤ e := cfcₙ_nonneg fun t ht => by
      have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg b hb0 t ht
      exact div_nonneg ht0 (le_of_lt (add_pos_of_nonneg_of_pos ht0 hδ))
    have he1 : ‖e‖ ≤ 1 := by
      refine norm_cfcₙ_le fun t ht => ?_
      have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg b hb0 t ht
      have hpos : 0 < t + δ := add_pos_of_nonneg_of_pos ht0 hδ
      have hnn : 0 ≤ t / (t + δ) := div_nonneg ht0 (le_of_lt hpos)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact (div_le_one hpos).mpr (by linarith)
    have hdiff : b - e * b = cfcₙ (fun t : ℝ => t - f t * t) b := by
      have hmul : e * b = cfcₙ (fun t : ℝ => f t * t) b := by
        have h1 : e * b = cfcₙ f b * cfcₙ (id : ℝ → ℝ) b := by rw [cfcₙ_id ℝ b]
        rw [h1, ← cfcₙ_mul f id b]
        rfl
      rw [hmul]
      nth_rw 1 [← cfcₙ_id ℝ b]
      rw [← cfcₙ_sub id (fun t : ℝ => f t * t) b]
      rfl
    have hdiff_le : ‖b - e * b‖ ≤ δ := by
      rw [hdiff]
      refine norm_cfcₙ_le fun t ht => ?_
      have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg b hb0 t ht
      have hpos : 0 < t + δ := add_pos_of_nonneg_of_pos ht0 hδ
      have heq : t - f t * t = t * δ / (t + δ) := by
        simp only [f]
        field_simp [ne_of_gt hpos]
        ring
      rw [heq, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg ht0 (le_of_lt hδ)) (le_of_lt hpos))]
      rw [div_le_iff₀ hpos]
      nlinarith
    have hbound : ‖x - x * e‖ ^ 2 ≤ 2 * ‖b - e * b‖ :=
      residual_norm_sq_le hxb he0.isSelfAdjoint he1
    have hlt : ‖x - x * e‖ ^ 2 < ε ^ 2 := by
      have h2δ : 2 * δ < ε ^ 2 := by
        simp only [δ]
        nlinarith [sq_pos_of_pos hε]
      nlinarith
    refine ⟨x * e, I.mul_mem_left' x e heI, ?_⟩
    nlinarith [norm_nonneg (x - x * e)]
  have hmem : x ∈ closure (I.carrier : Set A) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨y, hyI, hlt⟩ := hlim ε hε
    exact ⟨y, hyI, by simpa [dist_eq_norm] using hlt⟩
  change x ∈ (I.carrier : Set A)
  rwa [I.isClosed'.closure_eq] at hmem

theorem closedIdeal_hereditary (I : ClosedTwoSidedIdeal A) {a b : A}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hbI : b ∈ I) : a ∈ I := by
  have hb0 : 0 ≤ b := le_trans ha0 hab
  let s : A := cfcₙ Real.sqrt a
  have hs0 : 0 ≤ s := cfcₙ_nonneg fun _ _ => Real.sqrt_nonneg _
  have hsq : star s * s = a := by
    rw [hs0.isSelfAdjoint.star_eq]
    have hmul : cfcₙ Real.sqrt a * cfcₙ Real.sqrt a =
        cfcₙ (fun t : ℝ => Real.sqrt t * Real.sqrt t) a :=
      (cfcₙ_mul Real.sqrt Real.sqrt a).symm
    rw [hmul]
    calc
      cfcₙ (fun t : ℝ => Real.sqrt t * Real.sqrt t) a
        = cfcₙ (id : ℝ → ℝ) a := by
          refine cfcₙ_congr fun t ht => ?_
          exact Real.mul_self_sqrt (quasispectrum_nonneg_of_nonneg a ha0 t ht)
      _ = a := cfcₙ_id ℝ a
  have hsI : s ∈ I :=
    closedIdeal_mem_of_star_mul_le I hb0 hbI (hsq.symm ▸ hab)
  have : star s * s ∈ I := I.mul_mem_left' (star s) s hsI
  rwa [hsq] at this

theorem closedIdeal_star_mul_mem_iff (I : ClosedTwoSidedIdeal A) (x : A) :
    star x * x ∈ I ↔ x ∈ I := by
  constructor
  · intro hx
    exact closedIdeal_mem_of_star_mul_le I (star_mul_self_nonneg x) hx le_rfl
  · intro hx
    exact I.mul_mem_left' (star x) x hx

open Classical in
def ClosedTwoSidedIdeal.indicatorTrace (I : ClosedTwoSidedIdeal A) : ExtendedTrace A where
  toFun a := if a.val ∈ I then 0 else ∞
  map_zero := by
    have h0 : (0 : A) ∈ I := I.carrier.zero_mem
    simp [PosElem.zero, h0]
  map_add a b := by
    by_cases ha : a.val ∈ I <;> by_cases hb : b.val ∈ I
    · have hab : a.val + b.val ∈ I := I.carrier.add_mem ha hb
      simp [PosElem.add, ha, hb, hab]
    · have hnot : a.val + b.val ∉ I := fun h =>
        hb (closedIdeal_hereditary I b.property (le_add_of_nonneg_left a.property) h)
      simp [PosElem.add, ha, hb, hnot]
    · have hnot : a.val + b.val ∉ I := fun h =>
        ha (closedIdeal_hereditary I a.property (le_add_of_nonneg_right b.property) h)
      simp [PosElem.add, ha, hb, hnot]
    · have hnot : a.val + b.val ∉ I := fun h =>
        ha (closedIdeal_hereditary I a.property (le_add_of_nonneg_right b.property) h)
      simp [PosElem.add, ha, hb, hnot]
  map_scale r hr a := by
    have hiff : (r : ℝ) • a.val ∈ I ↔ a.val ∈ I := by
      constructor
      · intro h
        have hr0 : (r : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (ne_of_gt hr)
        have h' : (((r : ℝ)⁻¹ : ℝ) : ℂ) • ((r : ℝ) • a.val) ∈ I :=
          I.carrier.smul_mem (((r : ℝ)⁻¹ : ℝ) : ℂ) h
        have heq : (((r : ℝ)⁻¹ : ℝ) : ℂ) • ((r : ℝ) • a.val) = a.val := by
          rw [Complex.coe_smul, smul_smul, inv_mul_cancel₀ hr0, one_smul]
        rwa [heq] at h'
      · intro h
        have h' : ((r : ℝ) : ℂ) • a.val ∈ I := I.carrier.smul_mem ((r : ℝ) : ℂ) h
        rwa [Complex.coe_smul] at h'
    by_cases ha : a.val ∈ I
    · simp [PosElem.scale, ha, hiff.mpr ha]
    · have hne : (r : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (ne_of_gt hr)
      simp [PosElem.scale, ha, show (r : ℝ) • a.val ∉ I from mt hiff.mp ha, ENNReal.mul_top hne]
  tracial x := by
    have hiff : star x * x ∈ I ↔ x * star x ∈ I := by
      rw [closedIdeal_star_mul_mem_iff]
      have h2 := closedIdeal_star_mul_mem_iff I (star x)
      rw [star_star] at h2
      rw [h2]
      exact ⟨fun h => I.carrier.star_mem' h, fun h => by
        have h' : star (star x) ∈ I := I.carrier.star_mem' h
        simpa using h'⟩
    by_cases hx : star x * x ∈ I
    · simp [PosElem.starMul, PosElem.mulStar, hx, hiff.mp hx]
    · simp [PosElem.starMul, PosElem.mulStar, hx, mt hiff.mpr hx]
  lowerSemicontinuous := by
    intro a y hy
    have hopen : IsOpen {b : PosElem A | y < if b.val ∈ I then (0 : ℝ≥0∞) else ∞} := by
      by_cases hy0 : y < ∞
      · have hset : {b : PosElem A | y < if b.val ∈ I then (0 : ℝ≥0∞) else ∞} =
            ((↑) : PosElem A → A) ⁻¹' (I.carrier : Set A)ᶜ := by
          ext b
          change (y < if b.val ∈ I then (0 : ℝ≥0∞) else ∞) ↔ b.val ∉ I.carrier
          by_cases hb : b.val ∈ I
          · have hbc : b.val ∈ I.carrier := hb
            simp [hb, hbc]
          · have hbc : b.val ∉ I.carrier := hb
            simp [hb, hbc, hy0]
        rw [hset]
        exact I.isClosed'.isOpen_compl.preimage continuous_subtypeVal
      · have htop : y = ∞ := top_le_iff.mp (le_of_not_gt hy0)
        subst htop
        simp
    exact hopen.mem_nhds hy

theorem ClosedTwoSidedIdeal.indicatorTrace_idempotent (I : ClosedTwoSidedIdeal A) :
    I.indicatorTrace.add I.indicatorTrace = I.indicatorTrace := by
  ext a
  by_cases ha : a.val ∈ I <;> simp [ExtendedTrace.add_apply, ClosedTwoSidedIdeal.indicatorTrace, ha]

theorem ClosedTwoSidedIdeal.indicatorTrace_injective :
    Function.Injective (ClosedTwoSidedIdeal.indicatorTrace (A := A)) := by
  intro I J hIJ
  have hpos : ∀ a : PosElem A, a.val ∈ I ↔ a.val ∈ J := by
    intro a
    have h := congrArg (fun τ : ExtendedTrace A => τ a) hIJ
    by_cases haI : a.val ∈ I <;> by_cases haJ : a.val ∈ J <;>
      simp [ClosedTwoSidedIdeal.indicatorTrace, haI, haJ] at h ⊢
  ext x
  rw [← closedIdeal_star_mul_mem_iff I, ← closedIdeal_star_mul_mem_iff J]
  exact hpos (PosElem.starMul x)

namespace ExtendedTrace

def finiteSquareSet (τ : ExtendedTrace A) : Set A :=
  {x : A | τ (PosElem.starMul x) < ∞}

theorem zero_mem_finiteSquareSet (τ : ExtendedTrace A) : (0 : A) ∈ τ.finiteSquareSet := by
  change τ (PosElem.starMul 0) < ∞
  have h0 : PosElem.starMul (0 : A) = PosElem.zero := by
    apply Subtype.ext
    simp [PosElem.starMul, PosElem.zero]
  rw [h0, τ.map_zero]
  exact ENNReal.zero_lt_top

theorem star_mem_finiteSquareSet (τ : ExtendedTrace A) {x : A}
    (hx : x ∈ τ.finiteSquareSet) : star x ∈ τ.finiteSquareSet := by
  change τ (PosElem.starMul (star x)) < ∞
  have heq : PosElem.starMul (star x) = PosElem.mulStar x := by
    apply Subtype.ext
    simp [PosElem.starMul, PosElem.mulStar]
  rw [heq, ← τ.tracial x]
  exact hx

theorem smul_mem_finiteSquareSet (τ : ExtendedTrace A) (c : ℂ) {x : A}
    (hx : x ∈ τ.finiteSquareSet) : c • x ∈ τ.finiteSquareSet := by
  change τ (PosElem.starMul (c • x)) < ∞
  have heq : PosElem.starMul (c • x) = PosElem.scale (‖c‖₊ ^ 2) (PosElem.starMul x) := by
    apply Subtype.ext
    simp only [PosElem.starMul, PosElem.scale, star_smul, smul_mul_smul_comm]
    have hmul : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmul, Complex.coe_smul]
    simp [NNReal.coe_pow]
  rw [heq, τ.map_scale_all]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hx

theorem add_mem_finiteSquareSet (τ : ExtendedTrace A) {x y : A}
    (hx : x ∈ τ.finiteSquareSet) (hy : y ∈ τ.finiteSquareSet) :
    x + y ∈ τ.finiteSquareSet := by
  change τ (PosElem.starMul (x + y)) < ∞
  have hle : star (x + y) * (x + y) ≤ (2 : ℝ) • (star x * x + star y * y) := by
    have hnn : 0 ≤ star (x - y) * (x - y) := star_mul_self_nonneg (x - y)
    have hid : star (x + y) * (x + y) + star (x - y) * (x - y) =
        (2 : ℝ) • (star x * x + star y * y) := by
      simp only [star_add, star_sub, add_mul, sub_mul, mul_add, mul_sub, two_smul]
      abel
    rw [← hid]
    exact le_add_of_nonneg_right hnn
  have hmono := τ.monotone (a := PosElem.starMul (x + y))
    (b := PosElem.scale 2 (PosElem.add (PosElem.starMul x) (PosElem.starMul y))) hle
  rw [τ.map_scale_all, τ.map_add] at hmono
  exact lt_of_le_of_lt hmono
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.mpr ⟨hx, hy⟩))

theorem mul_mem_finiteSquareSet_left (τ : ExtendedTrace A) (x : A) {y : A}
    (hy : y ∈ τ.finiteSquareSet) : x * y ∈ τ.finiteSquareSet := by
  change τ (PosElem.starMul (x * y)) < ∞
  have hle : star (x * y) * (x * y) ≤ (‖x‖ ^ 2 : ℝ) • (star y * y) := by
    have h1 := CStarAlgebra.star_left_conjugate_le_norm_smul y (star x * x)
      (star_mul_self_nonneg x).isSelfAdjoint
    have hnorm : ‖star x * x‖ = ‖x‖ ^ 2 := by rw [CStarRing.norm_star_mul_self, pow_two]
    rw [hnorm] at h1
    simpa [star_mul, mul_assoc] using h1
  have hlePos : PosElem.starMul (x * y) ≤ PosElem.scale (‖x‖₊ ^ 2) (PosElem.starMul y) := by
    change star (x * y) * (x * y) ≤ ((‖x‖₊ ^ 2 : ℝ≥0) : ℝ) • (star y * y)
    simpa [NNReal.coe_pow] using hle
  have hmono := τ.monotone hlePos
  rw [τ.map_scale_all] at hmono
  exact lt_of_le_of_lt hmono (ENNReal.mul_lt_top ENNReal.coe_lt_top hy)

theorem mul_mem_finiteSquareSet_right (τ : ExtendedTrace A) {x : A}
    (hx : x ∈ τ.finiteSquareSet) (y : A) : x * y ∈ τ.finiteSquareSet := by
  have h1 : star y * star x ∈ τ.finiteSquareSet :=
    τ.mul_mem_finiteSquareSet_left (star y) (τ.star_mem_finiteSquareSet hx)
  have h2 := τ.star_mem_finiteSquareSet h1
  simpa [star_mul, star_star] using h2

def finiteSquareSubalgebra (τ : ExtendedTrace A) : NonUnitalStarSubalgebra ℂ A where
  carrier := τ.finiteSquareSet
  zero_mem' := τ.zero_mem_finiteSquareSet
  add_mem' hx hy := τ.add_mem_finiteSquareSet hx hy
  smul_mem' c _ hx := τ.smul_mem_finiteSquareSet c hx
  mul_mem' hx _ := τ.mul_mem_finiteSquareSet_right hx _
  star_mem' hx := τ.star_mem_finiteSquareSet hx

def finiteIdeal (τ : ExtendedTrace A) : ClosedTwoSidedIdeal A where
  carrier := τ.finiteSquareSubalgebra.topologicalClosure
  isClosed' := isClosed_closure
  mul_mem_left' x y hy := by
    have hcont : Continuous (fun z : A => x * z) := continuous_const.mul continuous_id
    have hmem : x * y ∈ closure (τ.finiteSquareSet) := by
      refine hcont.closure_preimage_subset _ ?_
      have hsub : τ.finiteSquareSet ⊆ (fun z : A => x * z) ⁻¹' τ.finiteSquareSet :=
        fun z hz => τ.mul_mem_finiteSquareSet_left x hz
      exact closure_mono hsub hy
    exact hmem
  mul_mem_right' x y hx := by
    have hcont : Continuous (fun z : A => z * y) := continuous_id.mul continuous_const
    have hmem : x * y ∈ closure (τ.finiteSquareSet) := by
      refine hcont.closure_preimage_subset _ ?_
      have hsub : τ.finiteSquareSet ⊆ (fun z : A => z * y) ⁻¹' τ.finiteSquareSet :=
        fun z hz => τ.mul_mem_finiteSquareSet_right hz y
      exact closure_mono hsub hx
    exact hmem

theorem idempotent_zero_on_finiteIdeal {τ : ExtendedTrace A} (hτ : τ.add τ = τ)
    (a : PosElem A) (ha : a.val ∈ τ.finiteIdeal) : τ a = 0 := by
  let s : A := cfcₙ Real.sqrt a.val
  have hs0 : 0 ≤ s := cfcₙ_nonneg fun _ _ => Real.sqrt_nonneg _
  have hsq : star s * s = a.val := by
    rw [hs0.isSelfAdjoint.star_eq]
    have hmul : cfcₙ Real.sqrt a.val * cfcₙ Real.sqrt a.val =
        cfcₙ (fun t : ℝ => Real.sqrt t * Real.sqrt t) a.val :=
      (cfcₙ_mul Real.sqrt Real.sqrt a.val).symm
    rw [hmul]
    calc
      cfcₙ (fun t : ℝ => Real.sqrt t * Real.sqrt t) a.val
        = cfcₙ (id : ℝ → ℝ) a.val := by
          refine cfcₙ_congr fun t ht => ?_
          exact Real.mul_self_sqrt (quasispectrum_nonneg_of_nonneg a.val a.property t ht)
      _ = a.val := cfcₙ_id ℝ a.val
  have hsI : s ∈ τ.finiteIdeal :=
    closedIdeal_mem_of_star_mul_le τ.finiteIdeal a.property ha (hsq.symm ▸ le_rfl)
  by_contra hne
  have hpos : (0 : ℝ≥0∞) < τ a := pos_iff_ne_zero.mpr hne
  have hnhds : {b : PosElem A | (0 : ℝ≥0∞) < τ b} ∈ 𝓝 a :=
    τ.lowerSemicontinuous a 0 hpos
  have hcont : Continuous (fun y : A => PosElem.starMul y) :=
    Continuous.subtype_mk (continuous_star.mul continuous_id) _
  have hs_nhds : (fun y : A => PosElem.starMul y) ⁻¹' {b : PosElem A | (0 : ℝ≥0∞) < τ b} ∈ 𝓝 s := by
    have heq : PosElem.starMul s = a := Subtype.ext hsq
    rw [← heq] at hnhds
    exact hcont.continuousAt.preimage_mem_nhds hnhds
  obtain ⟨y, hyPos, hyFin⟩ := mem_closure_iff_nhds.mp hsI _ hs_nhds
  have hy0 : τ (PosElem.starMul y) = 0 := by
    rcases τ.idempotent_eq_zero_or_top hτ (PosElem.starMul y) with h0 | htop
    · exact h0
    · exact absurd htop (ne_of_lt hyFin)
  exact (ne_of_gt hyPos) hy0

theorem idempotent_eq_indicatorTrace {τ : ExtendedTrace A} (hτ : τ.add τ = τ) :
    τ = τ.finiteIdeal.indicatorTrace := by
  ext a
  by_cases ha : a.val ∈ τ.finiteIdeal
  · simp [ClosedTwoSidedIdeal.indicatorTrace, ha, idempotent_zero_on_finiteIdeal hτ a ha]
  · simp only [ClosedTwoSidedIdeal.indicatorTrace, ha, ↓reduceIte]
    rcases τ.idempotent_eq_zero_or_top hτ a with h0 | htop
    · exfalso
      let s : A := cfcₙ Real.sqrt a.val
      have hs0 : 0 ≤ s := cfcₙ_nonneg fun _ _ => Real.sqrt_nonneg _
      have hsq : star s * s = a.val := by
        rw [hs0.isSelfAdjoint.star_eq]
        have hmul : cfcₙ Real.sqrt a.val * cfcₙ Real.sqrt a.val =
            cfcₙ (fun t : ℝ => Real.sqrt t * Real.sqrt t) a.val :=
          (cfcₙ_mul Real.sqrt Real.sqrt a.val).symm
        rw [hmul]
        calc
          cfcₙ (fun t : ℝ => Real.sqrt t * Real.sqrt t) a.val
            = cfcₙ (id : ℝ → ℝ) a.val := by
              refine cfcₙ_congr fun t ht => ?_
              exact Real.mul_self_sqrt (quasispectrum_nonneg_of_nonneg a.val a.property t ht)
          _ = a.val := cfcₙ_id ℝ a.val
      have hsFin : s ∈ τ.finiteSquareSet := by
        change τ (PosElem.starMul s) < ∞
        have heq : PosElem.starMul s = a := Subtype.ext hsq
        rw [heq, h0]
        exact ENNReal.zero_lt_top
      have hsCl : s ∈ τ.finiteIdeal := subset_closure hsFin
      have haCl : a.val ∈ τ.finiteIdeal := by
        rw [← hsq]
        exact τ.finiteIdeal.mul_mem_left' (star s) s hsCl
      exact ha haCl
    · exact htop

theorem finiteIdeal_indicatorTrace (I : ClosedTwoSidedIdeal A) :
    I.indicatorTrace.finiteIdeal = I := by
  apply ClosedTwoSidedIdeal.indicatorTrace_injective
  exact (idempotent_eq_indicatorTrace I.indicatorTrace_idempotent).symm

end ExtendedTrace

theorem indicatorTrace_le_iff (I J : ClosedTwoSidedIdeal A) :
    I ≤ J ↔ J.indicatorTrace.add I.indicatorTrace = I.indicatorTrace := by
  constructor
  · intro hIJ
    ext a
    by_cases haI : a.val ∈ I
    · have haJ : a.val ∈ J := hIJ haI
      simp [ExtendedTrace.add_apply, ClosedTwoSidedIdeal.indicatorTrace, haI, haJ]
    · by_cases haJ : a.val ∈ J <;>
        simp [ExtendedTrace.add_apply, ClosedTwoSidedIdeal.indicatorTrace, haI, haJ]
  · intro hadd
    have hpos : ∀ a : PosElem A, a.val ∈ I → a.val ∈ J := by
      intro a haI
      have h := congrArg (fun τ : ExtendedTrace A => τ a) hadd
      by_contra haJ
      simp [ExtendedTrace.add_apply, ClosedTwoSidedIdeal.indicatorTrace, haI, haJ] at h
    change (I : Set A) ⊆ (J : Set A)
    intro x hxI
    change x ∈ J
    rw [← closedIdeal_star_mul_mem_iff J]
    exact hpos (PosElem.starMul x) ((closedIdeal_star_mul_mem_iff I x).mpr hxI)

end Core

section Transport

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {B : Type u} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

def closedIdealOrderIsoOfTraceConeEquiv
    (e : ExtendedTrace A ≃ ExtendedTrace B)
    (hadd : ∀ τ σ, e (τ.add σ) = (e τ).add (e σ)) :
    ClosedTwoSidedIdeal A ≃o ClosedTwoSidedIdeal B where
  toFun I := (e I.indicatorTrace).finiteIdeal
  invFun J := (e.symm J.indicatorTrace).finiteIdeal
  left_inv I := by
    dsimp only
    have hidem : (e I.indicatorTrace).add (e I.indicatorTrace) = e I.indicatorTrace := by
      rw [← hadd, I.indicatorTrace_idempotent]
    have hback : (e I.indicatorTrace).finiteIdeal.indicatorTrace = e I.indicatorTrace :=
      (ExtendedTrace.idempotent_eq_indicatorTrace hidem).symm
    rw [hback, e.symm_apply_apply, ExtendedTrace.finiteIdeal_indicatorTrace]
  right_inv J := by
    dsimp only
    have hadd_symm : ∀ τ σ, e.symm (τ.add σ) = (e.symm τ).add (e.symm σ) := by
      intro τ σ
      apply e.injective
      rw [e.apply_symm_apply, hadd, e.apply_symm_apply, e.apply_symm_apply]
    have hidem : (e.symm J.indicatorTrace).add (e.symm J.indicatorTrace) = e.symm J.indicatorTrace := by
      rw [← hadd_symm, J.indicatorTrace_idempotent]
    have hback : (e.symm J.indicatorTrace).finiteIdeal.indicatorTrace = e.symm J.indicatorTrace :=
      (ExtendedTrace.idempotent_eq_indicatorTrace hidem).symm
    rw [hback, e.apply_symm_apply, ExtendedTrace.finiteIdeal_indicatorTrace]
  map_rel_iff' {I₁ I₂} := by
    change (e I₁.indicatorTrace).finiteIdeal ≤ (e I₂.indicatorTrace).finiteIdeal ↔ I₁ ≤ I₂
    have hid1 : (e I₁.indicatorTrace).add (e I₁.indicatorTrace) = e I₁.indicatorTrace := by
      rw [← hadd, I₁.indicatorTrace_idempotent]
    have hid2 : (e I₂.indicatorTrace).add (e I₂.indicatorTrace) = e I₂.indicatorTrace := by
      rw [← hadd, I₂.indicatorTrace_idempotent]
    have heq1 : (e I₁.indicatorTrace).finiteIdeal.indicatorTrace = e I₁.indicatorTrace :=
      (ExtendedTrace.idempotent_eq_indicatorTrace hid1).symm
    have heq2 : (e I₂.indicatorTrace).finiteIdeal.indicatorTrace = e I₂.indicatorTrace :=
      (ExtendedTrace.idempotent_eq_indicatorTrace hid2).symm
    rw [indicatorTrace_le_iff, indicatorTrace_le_iff, heq1, heq2, ← hadd]
    exact e.injective.eq_iff

theorem traceConeEquiv_induces_closedIdeal_orderIso
    (e : ExtendedTrace A ≃ ExtendedTrace B)
    (hadd : ∀ τ σ, e (τ.add σ) = (e τ).add (e σ)) :
    ∃ Φ : ClosedTwoSidedIdeal A ≃o ClosedTwoSidedIdeal B,
      ∀ I : ClosedTwoSidedIdeal A, (Φ I).indicatorTrace = e I.indicatorTrace := by
  refine ⟨closedIdealOrderIsoOfTraceConeEquiv e hadd, fun I => ?_⟩
  have hidem : (e I.indicatorTrace).add (e I.indicatorTrace) = e I.indicatorTrace := by
    rw [← hadd, I.indicatorTrace_idempotent]
  exact (ExtendedTrace.idempotent_eq_indicatorTrace hidem).symm

def ClosedTwoSidedIdeal.bot : ClosedTwoSidedIdeal A where
  carrier :=
    { carrier := {0}
      add_mem' := by
        intro x y hx hy
        rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy, add_zero]
        rfl
      zero_mem' := rfl
      smul_mem' := by
        intro c x hx
        rw [Set.mem_singleton_iff.mp hx, smul_zero]
        rfl
      mul_mem' := by
        intro x y hx hy
        rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy, mul_zero]
        rfl
      star_mem' := by
        intro x hx
        rw [Set.mem_singleton_iff.mp hx, star_zero]
        rfl }
  isClosed' := isClosed_singleton
  mul_mem_left' := by
    intro x y hy
    change x * y = 0
    have hy0 : y = 0 := hy
    rw [hy0, mul_zero]
  mul_mem_right' := by
    intro x y hx
    change x * y = 0
    have hx0 : x = 0 := hx
    rw [hx0, zero_mul]

end Transport

assert_pure_kernel PosElem.epsCut_le
assert_pure_kernel ExtendedTrace.monotone
assert_pure_kernel ExtendedTrace.idempotent_eq_zero_or_top
assert_pure_kernel residual_norm_sq_le
assert_pure_kernel closedIdeal_mem_of_star_mul_le
assert_pure_kernel closedIdeal_hereditary
assert_pure_kernel ClosedTwoSidedIdeal.indicatorTrace_idempotent
assert_pure_kernel ClosedTwoSidedIdeal.indicatorTrace_injective
assert_pure_kernel ExtendedTrace.idempotent_zero_on_finiteIdeal
assert_pure_kernel ExtendedTrace.idempotent_eq_indicatorTrace
assert_pure_kernel ExtendedTrace.finiteIdeal_indicatorTrace
assert_pure_kernel indicatorTrace_le_iff
assert_pure_kernel closedIdealOrderIsoOfTraceConeEquiv
assert_pure_kernel traceConeEquiv_induces_closedIdeal_orderIso
assert_pure_kernel ClosedTwoSidedIdeal.bot

end PhysProof.Analysis.CStarAlgebra.ExtendedTraceIdealTransport
