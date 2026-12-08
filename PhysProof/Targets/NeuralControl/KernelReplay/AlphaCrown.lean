import PhysProof.Targets.NeuralControl.KernelReplay.Dyadic
import PhysProof.Util.AssertPureKernel

/-! Asymmetric Alpha-CROWN Bounds — Zero-Mathlib `Aff2Bounds` with sound `α ∈ [0,1]` slopes. -/

namespace PhysProof.NeuralControl.KernelReplay

structure Aff2Bounds where
  lo : Aff2
  hi : Aff2
  deriving DecidableEq, Repr

def Aff2Bounds.ofAff2 (a : Aff2) : Aff2Bounds :=
  ⟨a, a⟩

def Aff2Bounds.const (c : Int) : Aff2Bounds :=
  ⟨affConst c, affConst c⟩

def Aff2Bounds.lower (rx rv : Int) (b : Aff2Bounds) : Int :=
  affLower rx rv b.lo

def Aff2Bounds.upper (rx rv : Int) (b : Aff2Bounds) : Int :=
  affUpper rx rv b.hi

def isValidAlphaSlope (α : Int) : Bool :=
  decide (0 ≤ α ∧ α ≤ qScale)

def affReLUUpperSecant (rx rv : Int) (a : Aff2) (lo hi : Int) : Aff2 :=
  let denom := hi - lo
  let lam := edivFloor (hi * qScale) denom
  let scaled := affScale rx rv lam a
  let secIntercept := edivCeil (-lo * hi) denom
  let lamSlack := edivCeil hi qScale
  ⟨scaled.c0 + secIntercept, scaled.cx, scaled.cv, scaled.err + lamSlack⟩

def affReLUWithAlpha (rx rv : Int) (b : Aff2Bounds) (α : Int) : Option Aff2Bounds :=
  if !isValidAlphaSlope α then
    none
  else
    let l := b.lower rx rv
    let u := b.upper rx rv
    if 0 ≤ l then
      some b
    else if u ≤ 0 then
      some (Aff2Bounds.const 0)
    else
      let loAff := affScale rx rv α b.lo
      let hiAff := affReLUUpperSecant rx rv b.hi l u
      some ⟨loAff, hiAff⟩

def affBoundsAdd (a b : Aff2Bounds) : Aff2Bounds :=
  ⟨affAdd a.lo b.lo, affAdd a.hi b.hi⟩

def affBoundsAddConst (a : Aff2Bounds) (k : Int) : Aff2Bounds :=
  ⟨affAddConst a.lo k, affAddConst a.hi k⟩

def affBoundsScale (rx rv : Int) (k : Int) (b : Aff2Bounds) : Aff2Bounds :=
  if 0 ≤ k then
    ⟨affScale rx rv k b.lo, affScale rx rv k b.hi⟩
  else
    ⟨affScale rx rv k b.hi, affScale rx rv k b.lo⟩

def checkAlphaReLUWitness (rx rv : Int) (b : Aff2Bounds) (α : Int) (minLo maxHi : Int) : Bool :=
  match affReLUWithAlpha rx rv b α with
  | none => false
  | some out => decide (minLo ≤ out.lower rx rv ∧ out.upper rx rv ≤ maxHi)

def sampleCrossingUnit : Aff2Bounds :=
  Aff2Bounds.ofAff2 ⟨0, qScale, 0, 0⟩

theorem alpha_outside_unit_rejected_neg :
    affReLUWithAlpha qScale 0 sampleCrossingUnit (-1) = none := by
  decide

theorem alpha_outside_unit_rejected_gt1 :
    affReLUWithAlpha qScale 0 sampleCrossingUnit (qScale + 1) = none := by
  decide

theorem alpha_zero_slope_beats_symmetric_chord_lower :
    ∃ out : Aff2Bounds,
      affReLUWithAlpha qScale 0 sampleCrossingUnit 0 = some out ∧
      affLower qScale 0 (affReLU qScale 0 sampleCrossingUnit.lo) < out.lower qScale 0 := by
  refine ⟨⟨affScale qScale 0 0 sampleCrossingUnit.lo,
      affReLUUpperSecant qScale 0 sampleCrossingUnit.hi (-qScale) qScale⟩, by decide, by decide⟩

def sampleWideCrossing : Aff2Bounds :=
  Aff2Bounds.ofAff2 ⟨4718592, 5767168, 0, 0⟩

theorem alpha_wide_interval_upper_sound_regression :
    ∃ out : Aff2Bounds,
      affReLUWithAlpha qScale 0 sampleWideCrossing 0 = some out ∧
      10 * qScale ≤ out.upper qScale 0 := by
  refine ⟨⟨affScale qScale 0 0 sampleWideCrossing.lo,
      affReLUUpperSecant qScale 0 sampleWideCrossing.hi (-qScale) (10 * qScale)⟩,
    by decide, by decide⟩

assert_pure_kernel alpha_outside_unit_rejected_neg
assert_pure_kernel alpha_outside_unit_rejected_gt1
assert_pure_kernel alpha_zero_slope_beats_symmetric_chord_lower
assert_pure_kernel alpha_wide_interval_upper_sound_regression

end PhysProof.NeuralControl.KernelReplay
