import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PhysProof.Linter
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Horizontal Lift (smooth, Picard-Lindelöf) — Smooth chart-local horizontal-lift existence over a Banach model, via Mathlib Picard-Lindelöf. -/

namespace PhysProof

open scoped NNReal Topology
open Metric Set

variable {B E : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

structure TrivConnectionData (B E : Type*)
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  basePath : ℝ → B
  baseVel : ℝ → B
  gaugePotential : B → (B →L[ℝ] (E →L[ℝ] E))

namespace TrivConnectionData

noncomputable def liftField (D : TrivConnectionData B E) : ℝ → E → E :=
  fun t g => -(D.gaugePotential (D.basePath t) (D.baseVel t) g)

noncomputable def connFormApply (D : TrivConnectionData B E)
    (b : B) (g : E) (vb : B) (vg : E) : E :=
  vg + D.gaugePotential b vb g

@[simp]
theorem connFormApply_liftField (D : TrivConnectionData B E) (t : ℝ) (g : E) :
    D.connFormApply (D.basePath t) g (D.baseVel t) (D.liftField t g) = 0 := by
  simp only [connFormApply, liftField, neg_add_cancel]

theorem connFormApply_eq_zero_iff (D : TrivConnectionData B E) (t : ℝ) (g v : E) :
    D.connFormApply (D.basePath t) g (D.baseVel t) v = 0 ↔ v = D.liftField t g := by
  rw [connFormApply, liftField, add_eq_zero_iff_eq_neg]

end TrivConnectionData

theorem horizontalLift_chartLocal_of_picardLindelof [CompleteSpace E]
    (D : TrivConnectionData B E) (g₀ : E) (a L K : ℝ≥0)
    (hPL : IsPicardLindelof D.liftField (⟨(0 : ℝ), by norm_num⟩ : Set.Icc (0 : ℝ) 1)
      g₀ a 0 L K) :
    ∃ g : ℝ → E,
      g 0 = g₀ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt g (D.liftField t (g t)) (Set.Icc (0 : ℝ) 1) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : E,
        HasDerivWithinAt g v (Set.Icc (0 : ℝ) 1) t →
          D.connFormApply (D.basePath t) (g t) (D.baseVel t) v = 0) := by
  obtain ⟨g, hg0, hgderiv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨g, ?_, hgderiv, ?_⟩
  ·
    simpa using hg0
  ·
    intro t ht v hv
    have huniq : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) t :=
      uniqueDiffOn_Icc_zero_one t ht
    have hode := hgderiv t ht
    have hv_eq : v = D.liftField t (g t) :=
      (hv.derivWithin huniq).symm.trans (hode.derivWithin huniq)
    rw [hv_eq]
    exact D.connFormApply_liftField t (g t)

theorem flatHorizontalLift_constDrift_exists [CompleteSpace E]
    (g₀ v : E) (hv : ‖v‖ ≤ 1) :
    ∃ g : ℝ → E,
      g 0 = g₀ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g v (Set.Icc (0 : ℝ) 1) t := by
  have hPL : IsPicardLindelof (fun (_ : ℝ) (_ : E) => v)
      (⟨(0 : ℝ), by norm_num⟩ : Set.Icc (0 : ℝ) 1) g₀ 1 0 1 0 := by
    apply IsPicardLindelof.of_time_independent (f := fun _ : E => v)
    · intro x _; simpa using hv
    · exact (LipschitzWith.const v).lipschitzOnWith
    · simp
  obtain ⟨g, hg0, hgderiv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨g, by simpa using hg0, fun t ht => by simpa using hgderiv t ht⟩

structure AbelianTrivConnectionData (B E : Type*)
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  basePath : ℝ → B
  baseVel : ℝ → B
  gaugePotential : B → (B →L[ℝ] E)

namespace AbelianTrivConnectionData

noncomputable def drift (D : AbelianTrivConnectionData B E) : ℝ → E :=
  fun t => D.gaugePotential (D.basePath t) (D.baseVel t)

noncomputable def liftField (D : AbelianTrivConnectionData B E) : ℝ → E :=
  fun t => -(D.drift t)

noncomputable def connFormApply (D : AbelianTrivConnectionData B E)
    (b : B) (vb : B) (vg : E) : E :=
  vg + D.gaugePotential b vb

@[simp]
theorem connFormApply_liftField (D : AbelianTrivConnectionData B E) (t : ℝ) :
    D.connFormApply (D.basePath t) (D.baseVel t) (D.liftField t) = 0 := by
  simp only [connFormApply, liftField, drift, neg_add_cancel]

theorem connFormApply_eq_zero_iff (D : AbelianTrivConnectionData B E) (t : ℝ) (v : E) :
    D.connFormApply (D.basePath t) (D.baseVel t) v = 0 ↔ v = D.liftField t := by
  rw [connFormApply, liftField, drift, add_eq_zero_iff_eq_neg]

end AbelianTrivConnectionData

noncomputable def trivialAbelianTrivConnectionData (B E : Type*)
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] : AbelianTrivConnectionData B E where
  basePath := fun _ => 0
  baseVel := fun _ => 0
  gaugePotential := fun _ => 0

theorem abelianTrivConnectionData_nonempty (B E : Type*)
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Nonempty (AbelianTrivConnectionData B E) :=
  ⟨trivialAbelianTrivConnectionData B E⟩

assert_no_sorry abelianTrivConnectionData_nonempty
assert_pure_kernel abelianTrivConnectionData_nonempty

noncomputable def linearDriftAbelianTrivConnectionData : AbelianTrivConnectionData ℝ ℝ where
  basePath := fun t => t ^ 2 / 2
  baseVel := fun t => t
  gaugePotential := fun _ => (1 : ℝ →L[ℝ] ℝ)

theorem linearDrift_drift :
    linearDriftAbelianTrivConnectionData.drift = fun t => t := rfl

assert_no_sorry linearDrift_drift
assert_pure_kernel linearDrift_drift

theorem abelianHorizontalLift_exists [CompleteSpace E]
    (D : AbelianTrivConnectionData B E) (hcont : Continuous D.drift) (g₀ : E) :
    ∃ g : ℝ → E,
      g 0 = g₀ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt g (D.liftField t) (Set.Icc (0 : ℝ) 1) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : E,
        HasDerivWithinAt g v (Set.Icc (0 : ℝ) 1) t →
          D.connFormApply (D.basePath t) (D.baseVel t) v = 0) := by
  have hlf : Continuous D.liftField := hcont.neg
  have hderiv : ∀ t : ℝ, HasDerivWithinAt (fun u => g₀ + ∫ x in (0 : ℝ)..u, D.liftField x)
      (D.liftField t) (Set.Icc (0 : ℝ) 1) t := by
    intro t
    have h : HasDerivAt (fun u => ∫ x in (0 : ℝ)..u, D.liftField x) (D.liftField t) t :=
      intervalIntegral.integral_hasDerivAt_right
        (hlf.intervalIntegrable 0 t) (hlf.stronglyMeasurableAtFilter _ _) hlf.continuousAt
    exact (h.const_add g₀).hasDerivWithinAt
  refine ⟨fun u => g₀ + ∫ x in (0 : ℝ)..u, D.liftField x, ?_, fun t _ => hderiv t, ?_⟩
  ·
    simp only [intervalIntegral.integral_same, add_zero]
  ·
    intro t ht v hv
    have huniq : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) t :=
      uniqueDiffOn_Icc_zero_one t ht
    have hv_eq : v = D.liftField t :=
      (hv.derivWithin huniq).symm.trans ((hderiv t).derivWithin huniq)
    rw [hv_eq]
    exact D.connFormApply_liftField t

theorem abelianHorizontalLift_unique
    (D : AbelianTrivConnectionData B E) (f g : ℝ → E)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (D.liftField t) (Set.Icc (0 : ℝ) 1) t)
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g (D.liftField t) (Set.Icc (0 : ℝ) 1) t)
    (h0 : f 0 = g 0) :
    Set.EqOn f g (Set.Icc (0 : ℝ) 1) := by
  have hconst : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (fun t => f t - g t) x = (fun t => f t - g t) 0 := by
    apply constant_of_derivWithin_zero
    ·
      intro t ht
      exact ((hf t ht).sub (hg t ht)).differentiableWithinAt
    ·
      intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
      have hd : HasDerivWithinAt (fun t => f t - g t) 0 (Set.Icc (0 : ℝ) 1) t := by
        convert (hf t ht').sub (hg t ht') using 1 <;> simp
      exact hd.derivWithin (uniqueDiffOn_Icc_zero_one t ht')
  intro x hx
  have hx0 := hconst x hx
  simp only at hx0
  rw [h0, sub_self] at hx0
  exact sub_eq_zero.mp hx0

namespace AbelianTrivConnectionData

theorem liftField_continuous (D : AbelianTrivConnectionData B E)
    (hcont : Continuous D.drift) : Continuous D.liftField :=
  hcont.neg

noncomputable def holonomy (D : AbelianTrivConnectionData B E) (s t : ℝ) : E :=
  ∫ x in s..t, D.liftField x

@[simp]
theorem holonomy_self (D : AbelianTrivConnectionData B E) (t : ℝ) :
    D.holonomy t t = 0 := by
  simp only [holonomy, intervalIntegral.integral_same]

theorem holonomy_add_adjacent (D : AbelianTrivConnectionData B E)
    (hcont : Continuous D.drift) (a b c : ℝ) :
    D.holonomy a b + D.holonomy b c = D.holonomy a c := by
  have hlf : Continuous D.liftField := D.liftField_continuous hcont
  simp only [holonomy]
  exact intervalIntegral.integral_add_adjacent_intervals
    (hlf.intervalIntegrable a b) (hlf.intervalIntegrable b c)

theorem abelianHorizontalLift_eq_holonomy [CompleteSpace E]
    (D : AbelianTrivConnectionData B E) (hcont : Continuous D.drift) (g : ℝ → E)
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt g (D.liftField t) (Set.Icc (0 : ℝ) 1) t) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, g t = g 0 + D.holonomy 0 t := by
  have hlf : Continuous D.liftField := D.liftField_continuous hcont
  have hGderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun u => g 0 + ∫ x in (0 : ℝ)..u, D.liftField x)
        (D.liftField t) (Set.Icc (0 : ℝ) 1) t := by
    intro t _
    have h : HasDerivAt (fun u => ∫ x in (0 : ℝ)..u, D.liftField x) (D.liftField t) t :=
      intervalIntegral.integral_hasDerivAt_right
        (hlf.intervalIntegrable 0 t) (hlf.stronglyMeasurableAtFilter _ _) hlf.continuousAt
    exact (h.const_add (g 0)).hasDerivWithinAt
  have hG0 : (fun u => g 0 + ∫ x in (0 : ℝ)..u, D.liftField x) 0 = g 0 := by
    simp only [intervalIntegral.integral_same, add_zero]
  have heqon : Set.EqOn g (fun u => g 0 + ∫ x in (0 : ℝ)..u, D.liftField x)
      (Set.Icc (0 : ℝ) 1) :=
    abelianHorizontalLift_unique D g _ hg hGderiv hG0.symm
  intro t ht
  simpa [holonomy] using heqon ht

noncomputable def transitionHolonomy
    (D₁ D₂ : AbelianTrivConnectionData B E) (s t : ℝ) : E :=
  D₂.holonomy s t - D₁.holonomy s t

theorem transitionHolonomy_cocycle
    (D₁ D₂ D₃ : AbelianTrivConnectionData B E) (s t : ℝ) :
    transitionHolonomy D₁ D₂ s t + transitionHolonomy D₂ D₃ s t
      = transitionHolonomy D₁ D₃ s t := by
  simp only [transitionHolonomy]; abel

theorem abelianLift_transition_law [CompleteSpace E]
    (D₁ D₂ : AbelianTrivConnectionData B E)
    (hcont₁ : Continuous D₁.drift) (hcont₂ : Continuous D₂.drift)
    (g₁ g₂ : ℝ → E)
    (hg₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt g₁ (D₁.liftField t) (Set.Icc (0 : ℝ) 1) t)
    (hg₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt g₂ (D₂.liftField t) (Set.Icc (0 : ℝ) 1) t) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      g₂ t - g₁ t = (g₂ 0 - g₁ 0) + transitionHolonomy D₁ D₂ 0 t := by
  intro t ht
  have h1 := D₁.abelianHorizontalLift_eq_holonomy hcont₁ g₁ hg₁ t ht
  have h2 := D₂.abelianHorizontalLift_eq_holonomy hcont₂ g₂ hg₂ t ht
  rw [h1, h2]
  simp only [transitionHolonomy]
  abel

assert_no_sorry holonomy_add_adjacent
assert_no_sorry abelianHorizontalLift_eq_holonomy
assert_no_sorry transitionHolonomy_cocycle
assert_no_sorry abelianLift_transition_law

end AbelianTrivConnectionData

theorem hasDerivWithinAt_Icc_vacuous_of_gt {f : ℝ → E} {v : E} {a b t : ℝ} (h : b < t) :
    HasDerivWithinAt f v (Set.Icc a b) t := by
  apply HasFDerivWithinAt.of_notMem_closure
  rw [isClosed_Icc.closure_eq]
  exact fun hc => absurd hc.2 (not_le.mpr h)

theorem hasDerivWithinAt_Icc_vacuous_of_lt {f : ℝ → E} {v : E} {a b t : ℝ} (h : t < a) :
    HasDerivWithinAt f v (Set.Icc a b) t := by
  apply HasFDerivWithinAt.of_notMem_closure
  rw [isClosed_Icc.closure_eq]
  exact fun hc => absurd hc.1 (not_le.mpr h)

theorem hasDerivWithinAt_Icc_glue_gen {f : ℝ → E → E} {g₁ g₂ : ℝ → E} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (h₁ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt g₁ (f t (g₁ t)) (Set.Icc a b) t)
    (h₂ : ∀ t ∈ Set.Icc b c, HasDerivWithinAt g₂ (f t (g₂ t)) (Set.Icc b c) t)
    (hseam : g₁ b = g₂ b) :
    ∀ t ∈ Set.Icc a c,
      HasDerivWithinAt (fun u => if u ≤ b then g₁ u else g₂ u)
        (f t ((fun u => if u ≤ b then g₁ u else g₂ u) t)) (Set.Icc a c) t := by
  intro t ht
  set g : ℝ → E := fun u => if u ≤ b then g₁ u else g₂ u with hgdef
  have hEq₁ : Set.EqOn g g₁ (Set.Icc a b) := by
    intro s hs
    simp only [hgdef, if_pos hs.2]
  have hEq₂ : Set.EqOn g g₂ (Set.Icc b c) := by
    intro s hs
    simp only [hgdef]
    by_cases hle : s ≤ b
    · rw [if_pos hle]
      have hs' : s = b := le_antisymm hle hs.1
      rw [hs', hseam]
    · rw [if_neg hle]
  have hL : HasDerivWithinAt g (f t (g t)) (Set.Icc a b) t := by
    by_cases hle : t ≤ b
    · have htm : t ∈ Set.Icc a b := ⟨ht.1, hle⟩
      rw [hEq₁ htm]
      exact (h₁ t htm).congr (fun s hs => hEq₁ hs) (hEq₁ htm)
    · exact hasDerivWithinAt_Icc_vacuous_of_gt (not_le.mp hle)
  have hR : HasDerivWithinAt g (f t (g t)) (Set.Icc b c) t := by
    by_cases hge : b ≤ t
    · have htm : t ∈ Set.Icc b c := ⟨hge, ht.2⟩
      rw [hEq₂ htm]
      exact (h₂ t htm).congr (fun s hs => hEq₂ hs) (hEq₂ htm)
    · exact hasDerivWithinAt_Icc_vacuous_of_lt (not_le.mp hge)
  have hset : Set.Icc a b ∪ Set.Icc b c = Set.Icc a c :=
    Set.Icc_union_Icc_eq_Icc hab hbc
  rw [← hset]
  exact hL.union hR

theorem hasDerivWithinAt_Icc_glue {f : ℝ → E → E} {g₁ g₂ : ℝ → E} {tStar : ℝ}
    (ht0 : 0 ≤ tStar) (ht1 : tStar ≤ 1)
    (h₁ : ∀ t ∈ Set.Icc (0 : ℝ) tStar,
      HasDerivWithinAt g₁ (f t (g₁ t)) (Set.Icc (0 : ℝ) tStar) t)
    (h₂ : ∀ t ∈ Set.Icc tStar (1 : ℝ),
      HasDerivWithinAt g₂ (f t (g₂ t)) (Set.Icc tStar (1 : ℝ)) t)
    (hseam : g₁ tStar = g₂ tStar) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun u => if u ≤ tStar then g₁ u else g₂ u)
        (f t ((fun u => if u ≤ tStar then g₁ u else g₂ u) t)) (Set.Icc (0 : ℝ) 1) t :=
  hasDerivWithinAt_Icc_glue_gen ht0 ht1 h₁ h₂ hseam

theorem no_hasDerivWithinAt_of_seam_velocity_mismatch
    {g₁ g₂ : ℝ → E} {v₁ v₂ : E} {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (h₁ : HasDerivWithinAt g₁ v₁ (Set.Icc a b) b)
    (h₂ : HasDerivWithinAt g₂ v₂ (Set.Icc b c) b)
    (hseam : g₁ b = g₂ b) (hne : v₁ ≠ v₂) :
    ¬ ∃ v : E, HasDerivWithinAt (fun u => if u ≤ b then g₁ u else g₂ u) v
        (Set.Icc a c) b := by
  rintro ⟨v, hv⟩
  set g : ℝ → E := fun u => if u ≤ b then g₁ u else g₂ u with hgdef
  have hEq₁ : Set.EqOn g g₁ (Set.Icc a b) := by
    intro s hs
    simp only [hgdef, if_pos hs.2]
  have hEq₂ : Set.EqOn g g₂ (Set.Icc b c) := by
    intro s hs
    simp only [hgdef]
    by_cases hle : s ≤ b
    · rw [if_pos hle]
      have hs' : s = b := le_antisymm hle hs.1
      rw [hs', hseam]
    · rw [if_neg hle]
  have hbL : b ∈ Set.Icc a b := ⟨le_of_lt hab, le_rfl⟩
  have hbR : b ∈ Set.Icc b c := ⟨le_rfl, le_of_lt hbc⟩
  have hvL : HasDerivWithinAt g v (Set.Icc a b) b :=
    hv.mono (Set.Icc_subset_Icc le_rfl (le_of_lt hbc))
  have hvR : HasDerivWithinAt g v (Set.Icc b c) b :=
    hv.mono (Set.Icc_subset_Icc (le_of_lt hab) le_rfl)
  have hgL : HasDerivWithinAt g v₁ (Set.Icc a b) b :=
    h₁.congr (fun s hs => hEq₁ hs) (hEq₁ hbL)
  have hgR : HasDerivWithinAt g v₂ (Set.Icc b c) b :=
    h₂.congr (fun s hs => hEq₂ hs) (hEq₂ hbR)
  have hudL : UniqueDiffWithinAt ℝ (Set.Icc a b) b := uniqueDiffOn_Icc hab b hbL
  have hudR : UniqueDiffWithinAt ℝ (Set.Icc b c) b := uniqueDiffOn_Icc hbc b hbR
  exact hne (((hudL.eq_deriv _ hvL hgL).symm.trans (hudR.eq_deriv _ hvR hgR)))

example : ¬ ∃ v : ℝ, HasDerivWithinAt
    (fun u : ℝ => if u ≤ (1/2 : ℝ) then (0 : ℝ) else u - 1/2) v
    (Set.Icc (0 : ℝ) 1) (1/2 : ℝ) := by
  refine no_hasDerivWithinAt_of_seam_velocity_mismatch (a := 0) (b := 1/2) (c := 1)
    (g₁ := fun _ => (0 : ℝ)) (g₂ := fun u => u - 1/2) (v₁ := 0) (v₂ := 1)
    (by norm_num) (by norm_num)
    (hasDerivWithinAt_const _ _ _) ?_ (by norm_num) (by norm_num)
  simpa using (hasDerivWithinAt_id ((1 : ℝ)/2) (Set.Icc ((1:ℝ)/2) 1)).sub_const (1/2 : ℝ)

example : HasDerivWithinAt
    (fun u : ℝ => if u ≤ (1/2 : ℝ) then u else u) (1 : ℝ)
    (Set.Icc (0 : ℝ) 1) (1/2 : ℝ) := by
  convert hasDerivWithinAt_id ((1 : ℝ)/2) (Set.Icc (0:ℝ) 1) using 1
  funext u
  simp

theorem abelianLift_shiftedFTC_hasDerivWithinAt [CompleteSpace E]
    (D : AbelianTrivConnectionData B E) (hcont : Continuous D.drift)
    (c : E) (s t : ℝ) (S : Set ℝ) :
    HasDerivWithinAt (fun u => c + ∫ x in s..u, D.liftField x) (D.liftField t) S t := by
  have hlf : Continuous D.liftField := D.liftField_continuous hcont
  have h : HasDerivAt (fun u => ∫ x in s..u, D.liftField x) (D.liftField t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hlf.intervalIntegrable s t) (hlf.stronglyMeasurableAtFilter _ _) hlf.continuousAt
  exact (h.const_add c).hasDerivWithinAt

theorem abelianHorizontalLift_concat
    (D₁ D₂ : AbelianTrivConnectionData B E) {tStar : ℝ}
    (ht0 : 0 ≤ tStar) (ht1 : tStar ≤ 1)
    (hfield : D₁.liftField tStar = D₂.liftField tStar)
    (g₁ g₂ : ℝ → E)
    (hg₁ : ∀ t ∈ Set.Icc (0 : ℝ) tStar,
      HasDerivWithinAt g₁ (D₁.liftField t) (Set.Icc (0 : ℝ) tStar) t)
    (hg₂ : ∀ t ∈ Set.Icc tStar (1 : ℝ),
      HasDerivWithinAt g₂ (D₂.liftField t) (Set.Icc tStar (1 : ℝ)) t)
    (hstate : g₁ tStar = g₂ tStar) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun u => if u ≤ tStar then g₁ u else g₂ u)
        (if t ≤ tStar then D₁.liftField t else D₂.liftField t) (Set.Icc (0 : ℝ) 1) t := by
  have h₁ : ∀ t ∈ Set.Icc (0 : ℝ) tStar,
      HasDerivWithinAt g₁ (if t ≤ tStar then D₁.liftField t else D₂.liftField t)
        (Set.Icc (0 : ℝ) tStar) t := by
    intro t ht
    rw [if_pos ht.2]
    exact hg₁ t ht
  have h₂ : ∀ t ∈ Set.Icc tStar (1 : ℝ),
      HasDerivWithinAt g₂ (if t ≤ tStar then D₁.liftField t else D₂.liftField t)
        (Set.Icc tStar (1 : ℝ)) t := by
    intro t ht
    by_cases hle : t ≤ tStar
    · rw [if_pos hle]
      have hts : t = tStar := le_antisymm hle ht.1
      subst hts
      rw [hfield]
      exact hg₂ t ht
    · rw [if_neg hle]
      exact hg₂ t ht
  intro t ht
  exact hasDerivWithinAt_Icc_glue
    (f := fun s (_ : E) => if s ≤ tStar then D₁.liftField s else D₂.liftField s)
    ht0 ht1 h₁ h₂ hstate t ht

theorem abelianHorizontalLift_concat_exists [CompleteSpace E]
    (D₁ D₂ : AbelianTrivConnectionData B E)
    (hcont₁ : Continuous D₁.drift) (hcont₂ : Continuous D₂.drift)
    {tStar : ℝ} (ht0 : 0 ≤ tStar) (ht1 : tStar ≤ 1)
    (hfield : D₁.liftField tStar = D₂.liftField tStar) (g₀ : E) :
    ∃ g : ℝ → E,
      g 0 = g₀ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt g (if t ≤ tStar then D₁.liftField t else D₂.liftField t)
          (Set.Icc (0 : ℝ) 1) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : E,
        HasDerivWithinAt g v (Set.Icc (0 : ℝ) 1) t →
          (if t ≤ tStar then D₁.connFormApply (D₁.basePath t) (D₁.baseVel t) v
            else D₂.connFormApply (D₂.basePath t) (D₂.baseVel t) v) = 0) ∧
      g 1 = g₀ + D₁.holonomy 0 tStar + D₂.holonomy tStar 1 := by
  have hG₁ : ∀ (t : ℝ) (S : Set ℝ),
      HasDerivWithinAt (fun u => g₀ + ∫ x in (0 : ℝ)..u, D₁.liftField x)
        (D₁.liftField t) S t :=
    fun t S => abelianLift_shiftedFTC_hasDerivWithinAt D₁ hcont₁ g₀ 0 t S
  have hG₂ : ∀ (t : ℝ) (S : Set ℝ),
      HasDerivWithinAt (fun u =>
          (g₀ + ∫ x in (0 : ℝ)..tStar, D₁.liftField x) + ∫ x in tStar..u, D₂.liftField x)
        (D₂.liftField t) S t :=
    fun t S => abelianLift_shiftedFTC_hasDerivWithinAt D₂ hcont₂
      (g₀ + ∫ x in (0 : ℝ)..tStar, D₁.liftField x) tStar t S
  have hstate : g₀ + ∫ x in (0 : ℝ)..tStar, D₁.liftField x
      = (g₀ + ∫ x in (0 : ℝ)..tStar, D₁.liftField x)
        + ∫ x in tStar..tStar, D₂.liftField x := by
    simp
  have hglue := abelianHorizontalLift_concat D₁ D₂ ht0 ht1 hfield _ _
    (fun t _ => hG₁ t _) (fun t _ => hG₂ t _) hstate
  refine ⟨_, ?_, hglue, ?_, ?_⟩
  ·
    simp [ht0]
  ·
    intro t ht v hv
    have huniq : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) t :=
      uniqueDiffOn_Icc_zero_one t ht
    have hv_eq : v = (if t ≤ tStar then D₁.liftField t else D₂.liftField t) :=
      (hv.derivWithin huniq).symm.trans ((hglue t ht).derivWithin huniq)
    by_cases hle : t ≤ tStar
    · rw [if_pos hle] at hv_eq ⊢
      rw [hv_eq]
      exact D₁.connFormApply_liftField t
    · rw [if_neg hle] at hv_eq ⊢
      rw [hv_eq]
      exact D₂.connFormApply_liftField t
  ·
    by_cases h1 : (1 : ℝ) ≤ tStar
    · have hts : tStar = 1 := le_antisymm ht1 h1
      subst hts
      simp [AbelianTrivConnectionData.holonomy]
    · simp only [if_neg h1, AbelianTrivConnectionData.holonomy]

theorem hasDerivWithinAt_singleton_any (g : ℝ → E) (v : E) (x : ℝ) :
    HasDerivWithinAt g v {x} x := by
  apply HasFDerivWithinAt.of_not_accPt
  rw [accPt_iff_clusterPt, Filter.inf_principal]
  simp [ClusterPt]

theorem exists_hasDerivWithinAt_Icc_of_windows_gen
    {f : ℝ → E → E} {T : ℕ → ℝ} {a : ℝ} (hTmono : Monotone T) (hT0 : T 0 = a) (g₀ : E)
    (hstep : ∀ (n : ℕ) (x : E), ∃ g : ℝ → E, g (T n) = x ∧
      ∀ t ∈ Set.Icc (T n) (T (n + 1)),
        HasDerivWithinAt g (f t (g t)) (Set.Icc (T n) (T (n + 1))) t) :
    ∀ N : ℕ, ∃ g : ℝ → E, g a = g₀ ∧
      ∀ t ∈ Set.Icc a (T N),
        HasDerivWithinAt g (f t (g t)) (Set.Icc a (T N)) t := by
  intro N
  induction N with
  | zero =>
      refine ⟨fun _ => g₀, rfl, ?_⟩
      intro t ht
      rw [hT0, Set.Icc_self, Set.mem_singleton_iff] at ht
      subst ht
      rw [hT0, Set.Icc_self]
      exact hasDerivWithinAt_singleton_any _ _ _
  | succ n ih =>
      obtain ⟨g, hg0, hgd⟩ := ih
      obtain ⟨h, hh0, hhd⟩ := hstep n (g (T n))
      have h0Tn : a ≤ T n := by rw [← hT0]; exact hTmono (Nat.zero_le n)
      have hTnn : T n ≤ T (n + 1) := hTmono (Nat.le_succ n)
      refine ⟨fun u => if u ≤ T n then g u else h u, ?_, ?_⟩
      · simpa [if_pos h0Tn] using hg0
      · exact hasDerivWithinAt_Icc_glue_gen h0Tn hTnn hgd hhd hh0.symm

theorem exists_hasDerivWithinAt_Icc_of_windows
    {f : ℝ → E → E} {T : ℕ → ℝ} (hTmono : Monotone T) (hT0 : T 0 = 0) (g₀ : E)
    (hstep : ∀ (n : ℕ) (x : E), ∃ g : ℝ → E, g (T n) = x ∧
      ∀ t ∈ Set.Icc (T n) (T (n + 1)),
        HasDerivWithinAt g (f t (g t)) (Set.Icc (T n) (T (n + 1))) t) :
    ∀ N : ℕ, ∃ g : ℝ → E, g 0 = g₀ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) (T N),
        HasDerivWithinAt g (f t (g t)) (Set.Icc (0 : ℝ) (T N)) t :=
  exists_hasDerivWithinAt_Icc_of_windows_gen hTmono hT0 g₀ hstep

theorem exists_hasDerivWithinAt_Icc_zero_one_of_windows
    {f : ℝ → E → E} {T : ℕ → ℝ} {N : ℕ}
    (hTmono : Monotone T) (hT0 : T 0 = 0) (hTN : T N = 1) (g₀ : E)
    (hstep : ∀ (n : ℕ) (x : E), ∃ g : ℝ → E, g (T n) = x ∧
      ∀ t ∈ Set.Icc (T n) (T (n + 1)),
        HasDerivWithinAt g (f t (g t)) (Set.Icc (T n) (T (n + 1))) t) :
    ∃ g : ℝ → E, g 0 = g₀ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt g (f t (g t)) (Set.Icc (0 : ℝ) 1) t := by
  have h := exists_hasDerivWithinAt_Icc_of_windows hTmono hT0 g₀ hstep N
  rwa [hTN] at h

theorem exists_isPicardLindelof_of_linear
    {A : ℝ → (E →L[ℝ] E)} {tmin tmax : ℝ} (t₀ : Set.Icc tmin tmax) (x₀ : E) (M : ℝ≥0)
    (hA : ∀ t ∈ Set.Icc tmin tmax, ‖A t‖ ≤ (M : ℝ))
    (hcont : ∀ x : E, ContinuousOn (fun t => -(A t x)) (Set.Icc tmin tmax))
    (hsmall : (M : ℝ) * (tmax - tmin) ≤ 1 / 2) :
    ∃ a L : ℝ≥0, IsPicardLindelof (fun t x => -(A t x)) t₀ x₀ a 0 L M := by
  obtain ⟨htmin, htmax⟩ := t₀.2
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := M.coe_nonneg
  have hw0 : (0 : ℝ) ≤ tmax - tmin := by linarith
  have hc0 : (0 : ℝ) ≤ ‖x₀‖ := norm_nonneg _
  set av : ℝ := 2 * (M : ℝ) * ‖x₀‖ * (tmax - tmin) + 1 with hav
  have hav0 : (0 : ℝ) ≤ av := by positivity
  set Lv : ℝ := (M : ℝ) * (‖x₀‖ + av) with hLv
  have hLv0 : (0 : ℝ) ≤ Lv := by positivity
  refine ⟨⟨av, hav0⟩, ⟨Lv, hLv0⟩, ?_, ?_, ?_, ?_⟩
  ·
    intro t ht
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
    have hlin : ‖(A t) x - (A t) y‖ ≤ ‖A t‖ * ‖x - y‖ := by
      rw [← map_sub]; exact (A t).le_opNorm _
    have hd : dist (-(A t x)) (-(A t y)) = ‖(A t) x - (A t) y‖ := by
      rw [dist_neg_neg, dist_eq_norm]
    rw [hd, dist_eq_norm]
    exact le_trans hlin (mul_le_mul_of_nonneg_right (hA t ht) (norm_nonneg _))
  ·
    intro x _
    exact hcont x
  ·
    intro t ht x hx
    have hxb : ‖x‖ ≤ ‖x₀‖ + av := by
      have hd : dist x x₀ ≤ av := hx
      have h1 : ‖x - x₀‖ ≤ av := by rwa [dist_eq_norm] at hd
      have h2 : ‖x‖ - ‖x₀‖ ≤ ‖x - x₀‖ := norm_sub_norm_le x x₀
      linarith
    calc ‖-(A t) x‖ = ‖(A t) x‖ := norm_neg _
      _ ≤ ‖A t‖ * ‖x‖ := (A t).le_opNorm _
      _ ≤ (M : ℝ) * (‖x₀‖ + av) := by
          apply mul_le_mul (hA t ht) hxb (norm_nonneg _) hM0
  ·
    have hmax : max (tmax - (t₀ : ℝ)) ((t₀ : ℝ) - tmin) ≤ tmax - tmin := by
      apply max_le <;> linarith
    have hmax0 : (0 : ℝ) ≤ max (tmax - (t₀ : ℝ)) ((t₀ : ℝ) - tmin) :=
      le_trans (by linarith) (le_max_left _ _)
    have key : Lv * (tmax - tmin) ≤ av := by
      have hMa : (M : ℝ) * (tmax - tmin) * av ≤ av / 2 := by nlinarith
      have hMc : (M : ℝ) * ‖x₀‖ * (tmax - tmin) = (av - 1) / 2 := by rw [hav]; ring
      rw [hLv]; nlinarith
    show (⟨Lv, hLv0⟩ : ℝ≥0) * max (tmax - (t₀ : ℝ)) ((t₀ : ℝ) - tmin)
        ≤ ((⟨av, hav0⟩ : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ)
    simp only [NNReal.coe_mk, NNReal.coe_zero, sub_zero]
    calc Lv * max (tmax - (t₀ : ℝ)) ((t₀ : ℝ) - tmin)
        ≤ Lv * (tmax - tmin) := mul_le_mul_of_nonneg_left hmax hLv0
      _ ≤ av := key

theorem exists_horizontalLift_Icc_zero_one_of_linear [CompleteSpace E]
    {A : ℝ → (E →L[ℝ] E)} (M : ℝ≥0)
    (hA : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖A t‖ ≤ (M : ℝ))
    (hcont : ∀ x : E, ContinuousOn (fun t => -(A t x)) (Set.Icc (0 : ℝ) 1))
    (g₀ : E) :
    ∃ g : ℝ → E, g 0 = g₀ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt g (-(A t (g t))) (Set.Icc (0 : ℝ) 1) t := by
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := M.coe_nonneg
  set N : ℕ := ⌈2 * (M : ℝ)⌉₊ + 1 with hNdef
  have hN0 : 0 < N := Nat.succ_pos _
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
  have h2M : 2 * (M : ℝ) ≤ (N : ℝ) := by
    have hceil := Nat.le_ceil (2 * (M : ℝ))
    have : ((⌈2 * (M : ℝ)⌉₊ : ℕ) : ℝ) + 1 = (N : ℝ) := by rw [hNdef]; push_cast; ring
    linarith
  set T : ℕ → ℝ := fun n => min ((n : ℝ) / (N : ℝ)) 1 with hTdef
  have hT0 : T 0 = 0 := by simp [hTdef]
  have hTN : T N = 1 := by
    simp only [hTdef]
    rw [div_self (ne_of_gt hNR), min_self]
  have hTmono : Monotone T := by
    intro p q hpq
    have hpq' : (p : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hpq
    simp only [hTdef]
    exact min_le_min (by gcongr) le_rfl
  have hTnonneg : ∀ n, (0 : ℝ) ≤ T n := fun n => le_min (by positivity) (by norm_num)
  have hTle1 : ∀ n, T n ≤ 1 := fun n => min_le_right _ _
  have hwidth : ∀ n : ℕ, T (n + 1) - T n ≤ 1 / (N : ℝ) := by
    intro n
    have hpos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
    have hsucc : (((n + 1 : ℕ) : ℝ)) / (N : ℝ) = (n : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
      push_cast; ring
    simp only [hTdef, hsucc, min_def]
    split_ifs <;> linarith
  refine exists_hasDerivWithinAt_Icc_zero_one_of_windows (f := fun t x => -(A t x))
    hTmono hT0 hTN g₀ ?_
  intro n x
  have hsub : Set.Icc (T n) (T (n + 1)) ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc (hTnonneg n) (hTle1 (n + 1))
  have hsmall : (M : ℝ) * (T (n + 1) - T n) ≤ 1 / 2 := by
    have h1 : (M : ℝ) * (T (n + 1) - T n) ≤ (M : ℝ) * (1 / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left (hwidth n) hM0
    have h2 : (M : ℝ) * (1 / (N : ℝ)) ≤ 1 / 2 := by
      have hu : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
      have hNu : (N : ℝ) * (1 / (N : ℝ)) = 1 := by field_simp
      have hmul := mul_le_mul_of_nonneg_right h2M hu
      rw [hNu] at hmul
      linarith
    linarith
  obtain ⟨a, L, hPL⟩ := exists_isPicardLindelof_of_linear
    (A := A) (⟨T n, ⟨le_rfl, hTmono (Nat.le_succ n)⟩⟩) x M
    (fun t ht => hA t (hsub ht))
    (fun y => (hcont y).mono hsub)
    hsmall
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

theorem exists_hasDerivWithinAt_Icc_ab_of_windows
    {f : ℝ → E → E} {T : ℕ → ℝ} {N : ℕ} {a b : ℝ}
    (hTmono : Monotone T) (hT0 : T 0 = a) (hTN : T N = b) (g₀ : E)
    (hstep : ∀ (n : ℕ) (x : E), ∃ g : ℝ → E, g (T n) = x ∧
      ∀ t ∈ Set.Icc (T n) (T (n + 1)),
        HasDerivWithinAt g (f t (g t)) (Set.Icc (T n) (T (n + 1))) t) :
    ∃ g : ℝ → E, g a = g₀ ∧
      ∀ t ∈ Set.Icc a b, HasDerivWithinAt g (f t (g t)) (Set.Icc a b) t := by
  have h := exists_hasDerivWithinAt_Icc_of_windows_gen hTmono hT0 g₀ hstep N
  rwa [hTN] at h

theorem exists_horizontalLift_Icc_of_linear [CompleteSpace E]
    {A : ℝ → (E →L[ℝ] E)} {a b : ℝ} (hab : a ≤ b) (M : ℝ≥0)
    (hA : ∀ t ∈ Set.Icc a b, ‖A t‖ ≤ (M : ℝ))
    (hcont : ∀ x : E, ContinuousOn (fun t => -(A t x)) (Set.Icc a b))
    (g₀ : E) :
    ∃ g : ℝ → E, g a = g₀ ∧
      ∀ t ∈ Set.Icc a b, HasDerivWithinAt g (-(A t (g t))) (Set.Icc a b) t := by
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := M.coe_nonneg
  have hba0 : (0 : ℝ) ≤ b - a := by linarith
  set N : ℕ := ⌈2 * (M : ℝ) * (b - a)⌉₊ + 1 with hNdef
  have hN0 : 0 < N := Nat.succ_pos _
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
  have h2M : 2 * (M : ℝ) * (b - a) ≤ (N : ℝ) := by
    have hceil := Nat.le_ceil (2 * (M : ℝ) * (b - a))
    have hc : ((⌈2 * (M : ℝ) * (b - a)⌉₊ : ℕ) : ℝ) + 1 = (N : ℝ) := by
      rw [hNdef]; push_cast; ring
    linarith
  set T : ℕ → ℝ := fun n => min (a + (n : ℝ) * (b - a) / (N : ℝ)) b with hTdef
  have hT0 : T 0 = a := by simp [hTdef, hab]
  have hTN : T N = b := by
    have hc : ((N : ℕ) : ℝ) * (b - a) / (N : ℝ) = b - a := by field_simp
    simp only [hTdef]
    rw [hc]
    exact min_eq_right (by linarith)
  have hTmono : Monotone T := by
    intro p q hpq
    have hpq' : (p : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hpq
    simp only [hTdef]
    refine min_le_min ?_ le_rfl
    have hstep : (p : ℝ) * (b - a) / (N : ℝ) ≤ (q : ℝ) * (b - a) / (N : ℝ) := by gcongr
    linarith
  have hTge : ∀ n, a ≤ T n := fun n => by rw [← hT0]; exact hTmono (Nat.zero_le n)
  have hTle : ∀ n, T n ≤ b := fun n => min_le_right _ _
  have hwidth : ∀ n : ℕ, T (n + 1) - T n ≤ (b - a) / (N : ℝ) := by
    intro n
    have hpos : (0 : ℝ) ≤ (b - a) / (N : ℝ) := by positivity
    have hsucc : a + (((n + 1 : ℕ) : ℝ)) * (b - a) / (N : ℝ)
        = (a + (n : ℝ) * (b - a) / (N : ℝ)) + (b - a) / (N : ℝ) := by push_cast; ring
    simp only [hTdef, hsucc, min_def]
    split_ifs <;> linarith
  refine exists_hasDerivWithinAt_Icc_ab_of_windows (f := fun t x => -(A t x))
    (N := N) hTmono hT0 hTN g₀ ?_
  intro n x
  have hsub : Set.Icc (T n) (T (n + 1)) ⊆ Set.Icc a b :=
    Set.Icc_subset_Icc (hTge n) (hTle (n + 1))
  have hsmall : (M : ℝ) * (T (n + 1) - T n) ≤ 1 / 2 := by
    have h1 : (M : ℝ) * (T (n + 1) - T n) ≤ (M : ℝ) * ((b - a) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left (hwidth n) hM0
    have h2 : (M : ℝ) * ((b - a) / (N : ℝ)) ≤ 1 / 2 := by
      rw [mul_div_assoc'] at *
      rw [div_le_iff₀ hNR]
      linarith
    linarith
  obtain ⟨aa, L, hPL⟩ := exists_isPicardLindelof_of_linear
    (A := A) (⟨T n, ⟨le_rfl, hTmono (Nat.le_succ n)⟩⟩) x M
    (fun t ht => hA t (hsub ht))
    (fun y => (hcont y).mono hsub)
    hsmall
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

theorem horizontalLift_Icc_unique_of_linear
    {A : ℝ → (E →L[ℝ] E)} {a b : ℝ} (M : ℝ≥0)
    (hA : ∀ t ∈ Set.Ico a b, ‖A t‖ ≤ (M : ℝ))
    {g₁ g₂ : ℝ → E}
    (hg₁ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt g₁ (-(A t (g₁ t))) (Set.Icc a b) t)
    (hg₂ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt g₂ (-(A t (g₂ t))) (Set.Icc a b) t)
    (h0 : g₁ a = g₂ a) :
    Set.EqOn g₁ g₂ (Set.Icc a b) := by
  have hcont₁ : ContinuousOn g₁ (Set.Icc a b) := HasDerivWithinAt.continuousOn hg₁
  have hcont₂ : ContinuousOn g₂ (Set.Icc a b) := HasDerivWithinAt.continuousOn hg₂
  have hright : ∀ (g : ℝ → E),
      (∀ t ∈ Set.Icc a b, HasDerivWithinAt g (-(A t (g t))) (Set.Icc a b) t) →
      ∀ t ∈ Set.Ico a b, HasDerivWithinAt g (-(A t (g t))) (Set.Ici t) t := by
    intro g hg t ht
    exact (hg t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)
  refine ODE_solution_unique_of_mem_Icc_right
    (v := fun t x => -(A t x)) (s := fun _ => Set.univ) (K := M)
    (fun t ht => ?_) hcont₁ (hright g₁ hg₁) (fun t _ => Set.mem_univ _)
    hcont₂ (hright g₂ hg₂) (fun t _ => Set.mem_univ _) h0
  have hlip : LipschitzWith ‖A t‖₊ (fun x : E => -(A t x)) := by
    exact (A t).lipschitzWith.neg
  exact (hlip.weaken (by exact_mod_cast hA t ht)).lipschitzOnWith

theorem horizontalLift_Icc_existsUnique_of_linear [CompleteSpace E]
    {A : ℝ → (E →L[ℝ] E)} {a b : ℝ} (hab : a ≤ b) (M : ℝ≥0)
    (hA : ∀ t ∈ Set.Icc a b, ‖A t‖ ≤ (M : ℝ))
    (hcont : ∀ x : E, ContinuousOn (fun t => -(A t x)) (Set.Icc a b))
    (g₀ : E) :
    ∃ g : ℝ → E, g a = g₀ ∧
      (∀ t ∈ Set.Icc a b, HasDerivWithinAt g (-(A t (g t))) (Set.Icc a b) t) ∧
      ∀ g' : ℝ → E, g' a = g₀ →
        (∀ t ∈ Set.Icc a b, HasDerivWithinAt g' (-(A t (g' t))) (Set.Icc a b) t) →
        Set.EqOn g' g (Set.Icc a b) := by
  obtain ⟨g, hg0, hgd⟩ := exists_horizontalLift_Icc_of_linear hab M hA hcont g₀
  refine ⟨g, hg0, hgd, fun g' hg'0 hg'd => ?_⟩
  exact horizontalLift_Icc_unique_of_linear M
    (fun t ht => hA t (Set.Ico_subset_Icc_self ht)) hg'd hgd (by rw [hg'0, hg0])

assert_no_sorry horizontalLift_chartLocal_of_picardLindelof
assert_no_sorry flatHorizontalLift_constDrift_exists
assert_no_sorry abelianHorizontalLift_exists
assert_no_sorry abelianHorizontalLift_unique
assert_no_sorry hasDerivWithinAt_Icc_vacuous_of_gt
assert_no_sorry hasDerivWithinAt_Icc_vacuous_of_lt
assert_no_sorry hasDerivWithinAt_Icc_glue
assert_no_sorry no_hasDerivWithinAt_of_seam_velocity_mismatch
assert_no_sorry abelianLift_shiftedFTC_hasDerivWithinAt
assert_no_sorry abelianHorizontalLift_concat
assert_no_sorry abelianHorizontalLift_concat_exists
assert_no_sorry hasDerivWithinAt_singleton_any
assert_no_sorry hasDerivWithinAt_Icc_glue_gen
assert_no_sorry exists_hasDerivWithinAt_Icc_of_windows
assert_no_sorry exists_hasDerivWithinAt_Icc_zero_one_of_windows
assert_no_sorry exists_isPicardLindelof_of_linear
assert_no_sorry exists_horizontalLift_Icc_zero_one_of_linear
assert_no_sorry exists_horizontalLift_Icc_of_linear
assert_no_sorry horizontalLift_Icc_unique_of_linear
assert_no_sorry horizontalLift_Icc_existsUnique_of_linear

example [CompleteSpace E] (D : AbelianTrivConnectionData B E) (hcont : Continuous D.drift)
    (g₀ : E) :
    ∃ g : ℝ → E, g 0 = g₀ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g (D.liftField t) (Set.Icc (0 : ℝ) 1) t) ∧
      ∀ g' : ℝ → E, g' 0 = g₀ →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g' (D.liftField t) (Set.Icc (0 : ℝ) 1) t) →
        Set.EqOn g' g (Set.Icc (0 : ℝ) 1) := by
  obtain ⟨g, hg0, hgd, _⟩ := abelianHorizontalLift_exists D hcont g₀
  exact ⟨g, hg0, hgd, fun g' hg'0 hg'd =>
    abelianHorizontalLift_unique D g' g hg'd hgd (by rw [hg'0, hg0])⟩

example (g₀ : ℝ) :
    ∃ g : ℝ → ℝ, g 0 = g₀ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g (-t) (Set.Icc (0 : ℝ) 1) t := by
  obtain ⟨g, hg0, hgderiv, _⟩ := abelianHorizontalLift_exists
    (⟨id, fun t => t, fun _ => (1 : ℝ →L[ℝ] ℝ)⟩ : AbelianTrivConnectionData ℝ ℝ)
    (1 : ℝ →L[ℝ] ℝ).continuous g₀
  refine ⟨g, hg0, fun t ht => ?_⟩
  simpa [AbelianTrivConnectionData.liftField, AbelianTrivConnectionData.drift] using hgderiv t ht

example : ∃ g : ℝ → ℝ, g 0 = (0 : ℝ) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g (1 : ℝ) (Set.Icc (0 : ℝ) 1) t :=
  flatHorizontalLift_constDrift_exists (0 : ℝ) (1 : ℝ) (by norm_num)

example (g₀ : ℝ) :
    IsPicardLindelof (TrivConnectionData.liftField
        (⟨fun _ => (0 : ℝ), fun _ => (0 : ℝ), fun _ => 0⟩ : TrivConnectionData ℝ ℝ))
      (⟨(0 : ℝ), by norm_num⟩ : Set.Icc (0 : ℝ) 1) g₀ 1 0 1 0 := by
  have hzero : (TrivConnectionData.liftField
      (⟨fun _ => (0 : ℝ), fun _ => (0 : ℝ), fun _ => 0⟩ : TrivConnectionData ℝ ℝ))
      = fun _ _ => (0 : ℝ) := by
    funext t g; simp [TrivConnectionData.liftField]
  rw [hzero]
  apply IsPicardLindelof.of_time_independent (f := fun _ : ℝ => (0 : ℝ))
  · intro x _; simp
  · exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith
  · simp

example (D : AbelianTrivConnectionData B E) {tStar : ℝ}
    (ht0 : 0 ≤ tStar) (ht1 : tStar ≤ 1) (g₁ g₂ : ℝ → E)
    (hg₁ : ∀ t ∈ Set.Icc (0 : ℝ) tStar,
      HasDerivWithinAt g₁ (D.liftField t) (Set.Icc (0 : ℝ) tStar) t)
    (hg₂ : ∀ t ∈ Set.Icc tStar (1 : ℝ),
      HasDerivWithinAt g₂ (D.liftField t) (Set.Icc tStar (1 : ℝ)) t)
    (hstate : g₁ tStar = g₂ tStar) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun u => if u ≤ tStar then g₁ u else g₂ u) (D.liftField t)
        (Set.Icc (0 : ℝ) 1) t := by
  intro t ht
  have h := abelianHorizontalLift_concat D D ht0 ht1 rfl g₁ g₂ hg₁ hg₂ hstate t ht
  by_cases hle : t ≤ tStar
  · rwa [if_pos hle] at h
  · rwa [if_neg hle] at h

example : ∃ g : ℝ → ℝ, g 0 = 0 ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt g (if t ≤ (1 : ℝ) / 2 then -t else t - 1) (Set.Icc (0 : ℝ) 1) t := by
  obtain ⟨g, hg0, hgd, -, -⟩ := abelianHorizontalLift_concat_exists (tStar := 1 / 2)
    (⟨id, fun t => t, fun _ => (1 : ℝ →L[ℝ] ℝ)⟩ : AbelianTrivConnectionData ℝ ℝ)
    (⟨id, fun t => 1 - t, fun _ => (1 : ℝ →L[ℝ] ℝ)⟩ : AbelianTrivConnectionData ℝ ℝ)
    (1 : ℝ →L[ℝ] ℝ).continuous
    ((1 : ℝ →L[ℝ] ℝ).continuous.comp (continuous_const.sub continuous_id))
    (by norm_num) (by norm_num)
    (by norm_num [AbelianTrivConnectionData.liftField, AbelianTrivConnectionData.drift])
    (0 : ℝ)
  refine ⟨g, hg0, fun t ht => ?_⟩
  simpa [AbelianTrivConnectionData.liftField, AbelianTrivConnectionData.drift, neg_sub]
    using hgd t ht

example : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) (2 : ℝ) (Set.Icc (0 : ℝ) 1) 2 :=
  hasDerivWithinAt_Icc_vacuous_of_gt (by norm_num)

example (g₀ : ℝ) (g : ℝ → ℝ) (hg0 : g 0 = g₀)
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt g (-(((10 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (g t)))
        (Set.Icc (0 : ℝ) 1) t) :
    Set.EqOn g (fun t => g₀ * Real.exp (-(10 * t))) (Set.Icc (0 : ℝ) 1) := by
  refine horizontalLift_Icc_unique_of_linear
    (A := fun _ => (10 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 10 (fun t _ => ?_) hg
    (fun t _ => ?_) (by simp [hg0])
  · rw [norm_smul]
    have hid : ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have h10 : ‖(10 : ℝ)‖ = 10 := by norm_num
    have hc : ((10 : ℝ≥0) : ℝ) = 10 := by norm_num
    rw [h10, hc]
    linarith
  · have h1 : HasDerivAt (fun u : ℝ => -(10 * u)) (-10) t := by
      convert ((hasDerivAt_id t).const_mul (10 : ℝ)).neg using 1 <;>
        first | rfl | norm_num
    have h2 := (h1.exp.const_mul g₀).hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
    convert h2 using 1
    simp; ring

example (g₀ : ℝ) :
    ∃ g : ℝ → ℝ, g 0 = g₀ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt g (-(((10 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (g t)))
          (Set.Icc (0 : ℝ) 1) t := by
  refine exists_horizontalLift_Icc_zero_one_of_linear
    (A := fun _ => (10 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 10 (fun t _ => ?_)
    (fun x => continuousOn_const) g₀
  rw [norm_smul]
  have hid : ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h10 : ‖(10 : ℝ)‖ = 10 := by norm_num
  have hc : ((10 : ℝ≥0) : ℝ) = 10 := by norm_num
  rw [h10, hc]
  linarith

example : ∃ g : ℝ → ℝ, g 0 = 1 ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g (g t) (Set.Icc (0 : ℝ) 1) t := by
  apply exists_hasDerivWithinAt_Icc_zero_one_of_windows
    (f := fun _ (g : ℝ) => g) (T := fun n : ℕ => (n : ℝ) / 2) (N := 2)
  · exact fun p q hpq => by
      have : (p : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hpq
      linarith
  · norm_num
  · norm_num
  · intro n x
    refine ⟨fun u => x * Real.exp (u - (n : ℝ) / 2), by simp, ?_⟩
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => u - (n : ℝ) / 2) 1 t := (hasDerivAt_id t).sub_const _
    simpa using (h1.exp.const_mul x).hasDerivWithinAt

end PhysProof

namespace PhysProof
assert_pure_kernel exists_horizontalLift_Icc_of_linear
assert_pure_kernel horizontalLift_Icc_unique_of_linear
assert_pure_kernel horizontalLift_Icc_existsUnique_of_linear
assert_pure_kernel no_hasDerivWithinAt_of_seam_velocity_mismatch
end PhysProof
