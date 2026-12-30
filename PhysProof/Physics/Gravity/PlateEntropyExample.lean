import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PhysProof.Physics.Gravity.PlateEntropy

/-! Counting Walls Between Plates — Counting, line by line, how often a line across the plates crosses a wall meets every assumption of the plate law and gives two per area, so the assumptions fit together. -/

open Set Filter Topology MeasureTheory PhysProof.Gravity.BentSlices
  PhysProof.Gravity.ExactEntropyOneDimension PhysProof.Gravity.PlateEntropy

noncomputable section

namespace PhysProof.Gravity.PlateEntropyExample

variable {E : Type*} [NormedAddCommGroup E]

def fiber (A : Set (ℝ × Stack E)) (h : ℝ) : Set (ℝ × E) := {q | (q.1, stack q.2 h) ∈ A}

def pileUp (S : Set (ℝ × E) → ℝ) (A : Set (ℝ × Stack E)) : ℝ := ∫ h, S (fiber A h)

def layer (Z : Set (Stack E)) (h : ℝ) : Set E := {x | stack x h ∈ Z}

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure IsFlatEntropy (P : Set (Set E)) (B : ℝ → ℝ × E → ℝ × E) (S : Set (ℝ × E) → ℝ) :
    Prop extends IsExactEntropyIn P B S where
  empty_mem : ∅ ∈ P
  empty : S ∅ = 0
  flat : ∀ τ : E → ℝ, Continuous τ → ∀ X ∈ P, S (sliceIn τ X) = S (sliceIn 0 X)

omit [NormedAddCommGroup E] in
theorem fiber_sliceIn (T : Stack E → ℝ) (X : Set E) (I : Set ℝ) {h : ℝ} (hh : h ∈ I) :
    fiber (sliceIn T (block X I)) h = sliceIn (fun x => T (stack x h)) X := by
  ext ⟨t, x⟩
  constructor
  · rintro ⟨q, ⟨hx, hI⟩, e⟩
    have h1 : T q = t := congrArg Prod.fst e
    have h2 : q = stack x h := congrArg Prod.snd e
    subst h2
    exact ⟨x, hx, Prod.ext h1 rfl⟩
  · rintro ⟨y, hy, e⟩
    have h1 : T (stack y h) = t := congrArg Prod.fst e
    have h2 : y = x := congrArg Prod.snd e
    subst h2
    exact ⟨stack y h, ⟨hy, hh⟩, Prod.ext h1 rfl⟩

omit [NormedAddCommGroup E] in
theorem fiber_sliceIn_of_notMem (T : Stack E → ℝ) (X : Set E) (I : Set ℝ) {h : ℝ} (hh : h ∉ I) :
    fiber (sliceIn T (block X I)) h = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro ⟨t, x⟩ ⟨q, ⟨hx, hI⟩, e⟩
  have h2 : q = stack x h := congrArg Prod.snd e
  subst h2
  exact hh hI

section

variable {P : Set (Set E)} {B : ℝ → ℝ × E → ℝ × E} {S : Set (ℝ × E) → ℝ}
  (hS : IsFlatEntropy P B S)

include hS

theorem entropy_fiber {T : Stack E → ℝ} (hT : Continuous T) {X : Set E} (hX : X ∈ P) (a b : ℝ) :
    (fun h => S (fiber (sliceIn T (block X (Ioo a b))) h)) =
      (Ioo a b).indicator fun _ => S (sliceIn 0 X) := by
  funext h
  by_cases hh : h ∈ Ioo a b
  · rw [fiber_sliceIn T X _ hh, indicator_of_mem hh]
    refine hS.flat _ (hT.comp ?_) X hX
    unfold stack
    fun_prop
  · rw [fiber_sliceIn_of_notMem T X _ hh, indicator_of_notMem hh, hS.empty]

theorem pileUp_block {T : Stack E → ℝ} (hT : Continuous T) {X : Set E} (hX : X ∈ P) {a b : ℝ}
    (hab : a ≤ b) : pileUp S (sliceIn T (block X (Ioo a b))) = (b - a) * S (sliceIn 0 X) := by
  rw [pileUp, entropy_fiber hS hT hX, integral_indicator measurableSet_Ioo, setIntegral_const,
    smul_eq_mul, Real.volume_real_Ioo_of_le hab]

theorem isFlatEntropy_pileUp : IsFlatEntropy (stacked P) (raised B) (pileUp S) where
  nonneg A := integral_nonneg fun h => hS.nonneg _
  strongSubadditive T v hv hT := by
    have hflat : SlowerThanLight 0 (0 : E → ℝ) := fun x y => by simp
    have hint : ∀ Z ∈ stacked P, Integrable fun h => S (fiber (sliceIn T Z) h) := by
      rintro _ ⟨X, hX, a, b, rfl⟩
      rw [entropy_fiber hS hT.continuous hX]
      exact (integrable_indicator_iff measurableSet_Ioo).mpr
        (integrableOn_const (by simp) (by simp))
    have hval : ∀ Z ∈ stacked P, ∀ h, layer Z h ∈ P ∧
        S (fiber (sliceIn T Z) h) = S (sliceIn 0 (layer Z h)) := by
      rintro _ ⟨X, hX, a, b, rfl⟩ h
      rw [congrFun (entropy_fiber hS hT.continuous hX a b) h]
      by_cases hh : h ∈ Ioo a b
      · have e : layer (block X (Ioo a b)) h = X := by
          ext x
          exact ⟨fun hx => hx.1, fun hx => ⟨hx, hh⟩⟩
        rw [e, indicator_of_mem hh]
        exact ⟨hX, rfl⟩
      · have e : layer (block X (Ioo a b)) h = ∅ :=
          eq_empty_of_forall_notMem fun x hx => hh hx.2
        rw [e, indicator_of_notMem hh]
        exact ⟨hS.empty_mem, by simp [sliceIn, hS.empty]⟩
    intro Z hZ W hW hU hI
    rw [pileUp, pileUp, pileUp, pileUp, ← integral_add (hint _ hU) (hint _ hI),
      ← integral_add (hint _ hZ) (hint _ hW)]
    refine integral_mono ((hint _ hU).add (hint _ hI)) ((hint _ hZ).add (hint _ hW)) fun h => ?_
    obtain ⟨hU1, hU2⟩ := hval _ hU h
    obtain ⟨hI1, hI2⟩ := hval _ hI h
    obtain ⟨hZ1, hZ2⟩ := hval _ hZ h
    obtain ⟨hW1, hW2⟩ := hval _ hW h
    simp only [hU2, hI2, hZ2, hW2]
    exact hS.strongSubadditive 0 0 zero_lt_one hflat _ hZ1 _ hW1 hU1 hI1
  bending τ σ v hv hτ hσ := by
    rintro _ ⟨X, hX, a, b, rfl⟩ -
    rw [pileUp, pileUp, entropy_fiber hS hτ.continuous hX, entropy_fiber hS hσ.continuous hX]
  shift a A := by
    have h : ∀ h, fiber ((· + a) '' A) h =
        (· + (a.1, base a.2)) '' fiber A (h - height a.2) := fun h => by
      ext ⟨t, x⟩
      constructor
      · rintro ⟨q, hq, e⟩
        have h1 : q.1 + a.1 = t := congrArg Prod.fst e
        have h2 : q.2 + a.2 = stack x h := congrArg Prod.snd e
        have h3 : height q.2 = h - height a.2 := eq_sub_of_add_eq (congrArg height h2)
        refine ⟨(q.1, base q.2), ?_, Prod.ext h1 (congrArg base h2)⟩
        change (q.1, stack (base q.2) (h - height a.2)) ∈ A
        rw [← h3]
        exact hq
      · rintro ⟨q, hq, e⟩
        have h1 : q.1 + a.1 = t := congrArg Prod.fst e
        have h2 : q.2 + base a.2 = x := congrArg Prod.snd e
        exact ⟨_, hq, Prod.ext h1
          (WithLp.ofLp_injective 2 (Prod.ext h2 (sub_add_cancel h (height a.2))))⟩
    simp only [pileUp, h, hS.shift]
    exact integral_sub_right_eq_self (fun h => S (fiber A h)) (height a.2)
  boost η A := by
    have h : ∀ h, fiber (raised B η '' A) h = B η '' fiber A h := fun h => by
      ext ⟨t, x⟩
      constructor
      · rintro ⟨q, hq, e⟩
        have h1 : (B η (q.1, base q.2)).1 = t := congrArg Prod.fst e
        have h2 : stack (B η (q.1, base q.2)).2 (height q.2) = stack x h := congrArg Prod.snd e
        have h3 : height q.2 = h := congrArg height h2
        refine ⟨(q.1, base q.2), ?_, Prod.ext h1 (congrArg base h2)⟩
        change (q.1, stack (base q.2) h) ∈ A
        rw [← h3]
        exact hq
      · rintro ⟨q, hq, e⟩
        have h1 : (B η q).1 = t := congrArg Prod.fst e
        have h2 : (B η q).2 = x := congrArg Prod.snd e
        exact ⟨_, hq, Prod.ext h1 (WithLp.ofLp_injective 2 (Prod.ext h2 rfl))⟩
    simp only [pileUp, h, hS.boost]
  empty_mem := ⟨∅, hS.empty_mem, 0, 0, by ext p; simp [block]⟩
  empty := by
    have h : ∀ h, fiber (∅ : Set (ℝ × Stack E)) h = ∅ := fun h => rfl
    simp [pileUp, h, hS.empty]
  flat T hT := by
    rintro _ ⟨X, hX, a, b, rfl⟩
    rw [pileUp, pileUp, entropy_fiber hS hT hX, entropy_fiber hS continuous_zero hX]

end

theorem isFlatEntropy_edgeCount : IsFlatEntropy {X | IsRegion X} boosted edgeCount where
  nonneg := isExactEntropy_edgeCount.nonneg
  strongSubadditive τ v hv hτ X hX Y hY _ _ :=
    isExactEntropy_edgeCount.strongSubadditive τ v hv hτ X Y hX hY
  bending := isExactEntropy_edgeCount.bending
  shift := isExactEntropy_edgeCount.shift
  boost := isExactEntropy_edgeCount.boost
  empty_mem := by simpa using isRegion_Ioo 0 0
  empty := by simp [edgeCount]
  flat τ hτ X hX := by
    change edgeCount (slice τ X) = edgeCount (slice 0 X)
    rw [edgeCount_slice hτ hX.isOpen, edgeCount_slice continuous_zero hX.isOpen]

def wallsCrossed : Set (ℝ × Volume) → ℝ := pileUp (pileUp edgeCount)

theorem isExactEntropyIn_wallsCrossed : IsExactEntropyIn plates movingFrame wallsCrossed :=
  (isFlatEntropy_pileUp (isFlatEntropy_pileUp isFlatEntropy_edgeCount)).toIsExactEntropyIn

theorem wallsCrossed_plate {X : Set ℝ} (hX : IsRegion X) {l m : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m) :
    wallsCrossed (sliceIn 0 (plate X l m)) = (frontier X).ncard * (l * m) := by
  have h1 := isFlatEntropy_pileUp isFlatEntropy_edgeCount
  have h2 := pileUp_block h1 (T := 0) continuous_zero (X := block X (Ioo 0 l)) ⟨X, hX, 0, l, rfl⟩ hm
  have h3 := pileUp_block isFlatEntropy_edgeCount (T := 0) continuous_zero (X := X) hX hl
  have h4 : edgeCount (sliceIn 0 X) = (frontier X).ncard :=
    edgeCount_slice continuous_zero hX.isOpen
  rw [h3, h4] at h2
  rw [wallsCrossed, plate, h2]
  ring

theorem isAreaDensity_wallsCrossed {X : Set ℝ} (hX : IsRegion X) :
    IsAreaDensity wallsCrossed X (frontier X).ncard := by
  have hlim : ∀ c : ℝ, Tendsto (fun n : ℕ => c * (n + 1) / (n + 1)) atTop (𝓝 c) := fun c =>
    tendsto_const_nhds.congr fun n => by
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
  refine ⟨fun l => (frontier X).ncard * (l + 1), fun l => ?_, hlim _⟩
  refine (hlim ((frontier X).ncard * (l + 1))).congr fun m => ?_
  rw [wallsCrossed_plate hX (by positivity) (by positivity), mul_assoc]

theorem isAreaDensity_wallsCrossed_Ioo {a b : ℝ} (hab : a < b) :
    IsAreaDensity wallsCrossed (Ioo a b) 2 := by
  have h := isAreaDensity_wallsCrossed (isRegion_Ioo a b)
  rw [frontier_Ioo hab, ncard_pair hab.ne] at h
  exact_mod_cast h

assert_pure_kernel isExactEntropyIn_wallsCrossed
assert_pure_kernel wallsCrossed_plate
assert_pure_kernel isAreaDensity_wallsCrossed_Ioo

end PhysProof.Gravity.PlateEntropyExample
