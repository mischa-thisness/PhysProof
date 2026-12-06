import PhysProof.Physics.QFT.Constructive.WilsonGibbsMeasure
import Mathlib.Data.ZMod.Basic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Rectangular Wilson loops on a finite periodic lattice — road-003 U4b sub-unit (i) — the rectangular I×J loop geometry that U4b was priced as needing and that no module supplied. -/

namespace PhysProof
namespace LatticeRectangle

open WilsonConfiguration WilsonGibbs

abbrev Site (d L : ℕ) : Type := Fin d → ZMod L

abbrev Edge (d L : ℕ) : Type := Site d L × Fin d

instance (d L : ℕ) [NeZero L] : Fintype (Site d L) := inferInstance
instance (d L : ℕ) [NeZero L] : Fintype (Edge d L) := inferInstance

def shiftBy {d L : ℕ} (x : Site d L) (μ : Fin d) (k : ℕ) : Site d L :=
  Function.update x μ (x μ + (k : ZMod L))

@[simp] theorem shiftBy_zero {d L : ℕ} (x : Site d L) (μ : Fin d) :
    shiftBy x μ 0 = x := by
  funext ν
  by_cases h : ν = μ
  · subst h; simp [shiftBy]
  · simp [shiftBy, Function.update_of_ne h]

abbrev shift {d L : ℕ} (x : Site d L) (μ : Fin d) : Site d L := shiftBy x μ 1

theorem shiftBy_comm {d L : ℕ} (x : Site d L) (μ ν : Fin d) (a b : ℕ) :
    shiftBy (shiftBy x μ a) ν b = shiftBy (shiftBy x ν b) μ a := by
  by_cases h : μ = ν
  · subst h
    simp only [shiftBy, Function.update_self, Function.update_idem]
    rw [add_right_comm]
  · funext ρ
    by_cases hρμ : ρ = μ
    · subst hρμ
      simp [shiftBy, Function.update_of_ne h, Function.update_of_ne (Ne.symm h)]
    · by_cases hρν : ρ = ν
      · subst hρν
        simp [shiftBy, Function.update_of_ne hρμ]
      · simp [shiftBy, Function.update_of_ne hρμ, Function.update_of_ne hρν]

theorem shiftBy_add {d L : ℕ} (x : Site d L) (μ : Fin d) (a b : ℕ) :
    shiftBy (shiftBy x μ a) μ b = shiftBy x μ (a + b) := by
  simp only [shiftBy, Function.update_self, Function.update_idem]
  push_cast
  ring_nf

def edgeSrc {d L : ℕ} (eb : Edge d L × Bool) : Site d L :=
  if eb.2 then eb.1.1 else shift eb.1.1 eb.1.2

def edgeTgt {d L : ℕ} (eb : Edge d L × Bool) : Site d L :=
  if eb.2 then shift eb.1.1 eb.1.2 else eb.1.1

@[simp] theorem edgeSrc_flip {d L : ℕ} (eb : Edge d L × Bool) :
    edgeSrc (eb.1, !eb.2) = edgeTgt eb := by
  cases eb with | mk e b => cases b <;> simp [edgeSrc, edgeTgt]

@[simp] theorem edgeTgt_flip {d L : ℕ} (eb : Edge d L × Bool) :
    edgeTgt (eb.1, !eb.2) = edgeSrc eb := by
  cases eb with | mk e b => cases b <;> simp [edgeSrc, edgeTgt]

def IsWalk {d L : ℕ} : List (Edge d L × Bool) → Site d L → Site d L → Prop
  | [], a, b => a = b
  | e :: t, a, b => edgeSrc e = a ∧ IsWalk t (edgeTgt e) b

theorem isWalk_append {d L : ℕ} {l₁ l₂ : List (Edge d L × Bool)}
    {a b c : Site d L} (h₁ : IsWalk l₁ a b) (h₂ : IsWalk l₂ b c) :
    IsWalk (l₁ ++ l₂) a c := by
  induction l₁ generalizing a with
  | nil => cases h₁; exact h₂
  | cons e t ih => exact ⟨h₁.1, ih h₁.2⟩

def reverseWalk {d L : ℕ} (l : List (Edge d L × Bool)) :
    List (Edge d L × Bool) :=
  (l.map fun eb => (eb.1, !eb.2)).reverse

theorem isWalk_reverseWalk {d L : ℕ} {l : List (Edge d L × Bool)}
    {a b : Site d L} (h : IsWalk l a b) : IsWalk (reverseWalk l) b a := by
  induction l generalizing a with
  | nil => cases h; exact rfl
  | cons e t ih =>
      have ht : IsWalk (reverseWalk t) b (edgeTgt e) := ih h.2
      have hlast : IsWalk [((e.1, !e.2) : Edge d L × Bool)] (edgeTgt e) a :=
        ⟨by simp, by simpa only [IsWalk, edgeTgt_flip] using h.1⟩
      simpa [reverseWalk, List.reverse_append] using isWalk_append ht hlast

def forwardLeg {d L : ℕ} (x : Site d L) (μ : Fin d) (n : ℕ) :
    List (Edge d L × Bool) :=
  (List.range n).map fun k => ((shiftBy x μ k, μ), true)

@[simp] theorem forwardLeg_length {d L : ℕ} (x : Site d L) (μ : Fin d)
    (n : ℕ) : (forwardLeg x μ n).length = n := by simp [forwardLeg]

theorem isWalk_forwardLeg {d L : ℕ} (x : Site d L) (μ : Fin d) (n : ℕ) :
    IsWalk (forwardLeg x μ n) x (shiftBy x μ n) := by
  induction n with
  | zero => simp [forwardLeg, IsWalk]
  | succ n ih =>
      have hlast : IsWalk [((shiftBy x μ n, μ), true)]
          (shiftBy x μ n) (shiftBy x μ (n + 1)) :=
        ⟨rfl, shiftBy_add x μ n 1⟩
      simpa [forwardLeg, List.range_succ] using isWalk_append ih hlast

def rectangleLoop {d L : ℕ} (x : Site d L) (μ ν : Fin d) (I J : ℕ) :
    List (Edge d L × Bool) :=
  forwardLeg x μ I ++
  forwardLeg (shiftBy x μ I) ν J ++
  reverseWalk (forwardLeg (shiftBy x ν J) μ I) ++
  reverseWalk (forwardLeg x ν J)

@[simp] theorem rectangleLoop_length {d L : ℕ} (x : Site d L) (μ ν : Fin d)
    (I J : ℕ) : (rectangleLoop x μ ν I J).length = 2 * (I + J) := by
  simp [rectangleLoop, reverseWalk]
  ring

theorem rectangleLoop_isClosed {d L : ℕ} (x : Site d L) (μ ν : Fin d)
    (I J : ℕ) : IsWalk (rectangleLoop x μ ν I J) x x := by
  have w1 : IsWalk (forwardLeg x μ I) x (shiftBy x μ I) :=
    isWalk_forwardLeg x μ I
  have w2 : IsWalk (forwardLeg (shiftBy x μ I) ν J) (shiftBy x μ I)
      (shiftBy (shiftBy x μ I) ν J) := isWalk_forwardLeg _ ν J
  have w3 : IsWalk (reverseWalk (forwardLeg (shiftBy x ν J) μ I))
      (shiftBy (shiftBy x ν J) μ I) (shiftBy x ν J) :=
    isWalk_reverseWalk (isWalk_forwardLeg _ μ I)
  have w4 : IsWalk (reverseWalk (forwardLeg x ν J)) (shiftBy x ν J) x :=
    isWalk_reverseWalk (isWalk_forwardLeg x ν J)
  rw [shiftBy_comm x μ ν I J] at w2
  exact isWalk_append (isWalk_append (isWalk_append w1 w2) w3) w4

def unreversedRectangle : List (Edge 2 3 × Bool) :=
  [(((fun _ => 0 : Site 2 3), 0), true),
   ((shiftBy (fun _ => 0 : Site 2 3) 0 1, 0), true),
   ((shiftBy (fun _ => 0 : Site 2 3) 0 2, 1), true),
   ((shiftBy (fun _ => 0 : Site 2 3) 1 1, 0), false),
   ((shiftBy (shiftBy (fun _ => 0 : Site 2 3) 1 1) 0 1, 0), false),
   (((fun _ => 0 : Site 2 3), 1), false)]

theorem not_isWalk_unreversedRectangle (b : Site 2 3) :
    ¬ IsWalk unreversedRectangle (fun _ => 0) b := by
  rintro ⟨-, -, -, h, -⟩
  have h0 := congrFun h 0
  simp [edgeSrc, edgeTgt, shift, shiftBy,
    Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)] at h0
  exact absurd h0 (by decide)

theorem isWalk_rectangle_two_one :
    IsWalk (rectangleLoop ((fun _ => 0) : Site 2 3) 0 1 2 1)
      (fun _ => 0) (fun _ => 0) :=
  rectangleLoop_isClosed _ 0 1 2 1

def loopHolonomy {N : ℕ} {E : Type*} (U : ConfigSpace N E)
    (l : List (E × Bool)) : GaugeGroup N :=
  (l.map (edgeFactor U)).prod

@[simp] theorem loopHolonomy_nil {N : ℕ} {E : Type*} (U : ConfigSpace N E) :
    loopHolonomy U ([] : List (E × Bool)) = 1 := rfl

@[simp] theorem loopHolonomy_cons {N : ℕ} {E : Type*} (U : ConfigSpace N E)
    (eb : E × Bool) (l : List (E × Bool)) :
    loopHolonomy U (eb :: l) = edgeFactor U eb * loopHolonomy U l := rfl

theorem loopHolonomy_append {N : ℕ} {E : Type*} (U : ConfigSpace N E)
    (l₁ l₂ : List (E × Bool)) :
    loopHolonomy U (l₁ ++ l₂) = loopHolonomy U l₁ * loopHolonomy U l₂ := by
  simp [loopHolonomy]

theorem continuous_loopHolonomy {N : ℕ} {E : Type*} (l : List (E × Bool)) :
    Continuous fun U : ConfigSpace N E => loopHolonomy U l := by
  induction l with
  | nil => simpa using (continuous_const : Continuous fun _ : ConfigSpace N E => (1 : GaugeGroup N))
  | cons eb t ih =>
      simp only [loopHolonomy_cons]
      exact (continuous_edgeFactor eb).mul ih

theorem rectangleLoop_one_one {d L : ℕ} (x : Site d L) (μ ν : Fin d) :
    rectangleLoop x μ ν 1 1 =
      [((x, μ), true), ((shift x μ, ν), true),
       ((shift x ν, μ), false), ((x, ν), false)] := by
  simp [rectangleLoop, forwardLeg, reverseWalk, shift]

theorem loopHolonomy_rectangle_one_one {N d L : ℕ} [NeZero L]
    (U : ConfigSpace N (Edge d L)) (x : Site d L) (μ ν : Fin d) :
    loopHolonomy U (rectangleLoop x μ ν 1 1) =
      U (x, μ) * U (shift x μ, ν) * (U (shift x ν, μ))⁻¹ * (U (x, ν))⁻¹ := by
  rw [rectangleLoop_one_one]
  simp [loopHolonomy, edgeFactor, mul_assoc]

theorem loopHolonomy_eq_plaqHolonomy {N d L : ℕ} [NeZero L]
    (U : ConfigSpace N (Edge d L)) (x : Site d L) (μ ν : Fin d) :
    loopHolonomy U (rectangleLoop x μ ν 1 1) =
      plaqHolonomy U ![((x, μ), true), ((shift x μ, ν), true),
                       ((shift x ν, μ), false), ((x, ν), false)] := by
  rw [rectangleLoop_one_one]
  simp [loopHolonomy, plaqHolonomy, mul_assoc]

def anchorRectangle : List (Edge 2 2 × Bool) :=
  rectangleLoop (fun _ => 0) 0 1 1 1

theorem anchorRectangle_length : anchorRectangle.length = 4 := by
  simp [anchorRectangle]

theorem rectangle_two_one_length :
    (rectangleLoop (d := 2) (L := 2) (fun _ => 0) 0 1 2 1).length = 6 := by
  simp

example : (rectangleLoop (d := 2) (L := 3) (fun _ => 0) 0 1 3 2).length = 10 := by simp

end LatticeRectangle
end PhysProof

namespace PhysProof.LatticeRectangle
assert_no_sorry rectangleLoop_length
assert_no_sorry rectangleLoop_isClosed
assert_no_sorry not_isWalk_unreversedRectangle
assert_no_sorry continuous_loopHolonomy
assert_no_sorry loopHolonomy_rectangle_one_one
assert_no_sorry loopHolonomy_eq_plaqHolonomy
assert_no_sorry rectangle_two_one_length
end PhysProof.LatticeRectangle

namespace PhysProof.LatticeRectangle
assert_pure_kernel shiftBy_comm
assert_pure_kernel rectangleLoop_length
assert_pure_kernel rectangleLoop_isClosed
assert_pure_kernel not_isWalk_unreversedRectangle
assert_pure_kernel loopHolonomy_eq_plaqHolonomy
end PhysProof.LatticeRectangle
