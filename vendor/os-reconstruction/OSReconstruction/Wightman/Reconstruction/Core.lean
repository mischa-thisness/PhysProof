/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
/-
Copyright (c) 2025 ModularPhysics Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: ModularPhysics Contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.UniformSpace.Completion
public import OSReconstruction.SCV.DistributionalUniqueness
public import OSReconstruction.Specification.Wightman
public import OSReconstruction.Wightman.SchwartzTensorProduct

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped SchwartzMap
open Topology

variable (d : ℕ) [NeZero d]

-- Many inner product theorems only use d : ℕ, not [NeZero d].
-- Suppress the auto-inclusion warning for these infrastructure lemmas.
set_option linter.unusedSectionVars false

namespace BorchersSequence

variable {d : ℕ}

instance : Zero (BorchersSequence d) where
  zero := ⟨fun _ => 0, 0, fun _ _ => rfl⟩

instance : Add (BorchersSequence d) where
  add F G := ⟨fun n => F.funcs n + G.funcs n, max F.bound G.bound,
    fun n hn => by simp [F.bound_spec n (by omega), G.bound_spec n (by omega)]⟩

instance : Neg (BorchersSequence d) where
  neg F := ⟨fun n => -(F.funcs n), F.bound, fun n hn => by simp [F.bound_spec n hn]⟩

instance : SMul ℂ (BorchersSequence d) where
  smul c F := ⟨fun n => c • (F.funcs n), F.bound, fun n hn => by simp [F.bound_spec n hn]⟩

instance : Sub (BorchersSequence d) where
  sub F G := ⟨fun n => F.funcs n - G.funcs n, max F.bound G.bound,
    fun n hn => by simp [F.bound_spec n (by omega), G.bound_spec n (by omega)]⟩

@[simp] theorem zero_funcs (n : ℕ) : (0 : BorchersSequence d).funcs n = 0 := rfl
@[simp] theorem add_funcs (F G : BorchersSequence d) (n : ℕ) :
    (F + G).funcs n = F.funcs n + G.funcs n := rfl
@[simp] theorem neg_funcs (F : BorchersSequence d) (n : ℕ) :
    (-F).funcs n = -(F.funcs n) := rfl
@[simp] theorem smul_funcs (c : ℂ) (F : BorchersSequence d) (n : ℕ) :
    (c • F).funcs n = c • (F.funcs n) := rfl
@[simp] theorem sub_funcs (F G : BorchersSequence d) (n : ℕ) :
    (F - G).funcs n = F.funcs n - G.funcs n := rfl
@[simp] theorem smul_bound (c : ℂ) (F : BorchersSequence d) : (c • F).bound = F.bound := rfl
@[simp] theorem neg_bound (F : BorchersSequence d) : (-F).bound = F.bound := rfl
@[simp] theorem sub_bound (F G : BorchersSequence d) :
    (F - G).bound = max F.bound G.bound := rfl
@[simp] theorem add_bound (F G : BorchersSequence d) :
    (F + G).bound = max F.bound G.bound := rfl

/-- Linear combination of Borchers sequences over a Finset.
    Defined componentwise via `Finset.sum` on `SchwartzNPoint` (which has `AddCommMonoid`).
    Avoids the need for a full `AddCommMonoid` instance on `BorchersSequence`. -/
noncomputable def linearCombo {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (c : ι → ℂ) (G : ι → BorchersSequence d) : BorchersSequence d where
  funcs n := ∑ i ∈ s, c i • (G i).funcs n
  bound := s.sup (fun i => (G i).bound)
  bound_spec n hn := by
    apply Finset.sum_eq_zero
    intro i hi
    have hbi : (G i).bound < n := by
      calc (G i).bound ≤ s.sup (fun i => (G i).bound) :=
            Finset.le_sup (f := fun i => (G i).bound) hi
        _ < n := hn
    simp [(G i).bound_spec n hbi]

@[simp] theorem linearCombo_funcs {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (c : ι → ℂ) (G : ι → BorchersSequence d) (n : ℕ) :
    (linearCombo s c G).funcs n = ∑ i ∈ s, c i • (G i).funcs n := rfl

/-- The Borchers sequence concentrated in degree `n` with component `f`. -/
def single (n : ℕ) (f : SchwartzNPoint d n) : BorchersSequence d where
  funcs m := by
    by_cases h : m = n
    · subst h
      exact f
    · exact 0
  bound := n
  bound_spec m hm := by
    by_cases h : m = n
    · omega
    · simp [h]

@[simp] theorem single_bound (n : ℕ) (f : SchwartzNPoint d n) :
    (single n f).bound = n := rfl

@[simp] theorem single_funcs_eq (n : ℕ) (f : SchwartzNPoint d n) :
    (single n f).funcs n = f := by
  simp [single]

@[simp] theorem single_funcs_ne {n m : ℕ} (h : m ≠ n) (f : SchwartzNPoint d n) :
    (single n f).funcs m = 0 := by
  simp [single, h]

end BorchersSequence

-- Note: renamed from `IsPositiveDefinite` to avoid collision with
-- `Bochner.PositiveDefinite.IsPositiveDefinite` from the HilleYosida dependency.

namespace WightmanFunctionsCore

variable {d : ℕ} [NeZero d]

end WightmanFunctionsCore

/-- If at² + bt ≥ 0 for all real t, with a ≥ 0, then b = 0.
    This is the key algebraic lemma for the Cauchy-Schwarz argument. -/
theorem quadratic_nonneg_linear_zero
    (a b : ℝ) (ha : 0 ≤ a) (h : ∀ t : ℝ, 0 ≤ a * t ^ 2 + b * t) :
    b = 0 := by
  by_cases ha0 : a = 0
  · have h1 := h 1; have h2 := h (-1); simp [ha0] at h1 h2; linarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h4a_pos : (0 : ℝ) < 4 * a := by linarith
    have key := h (-b / (2 * a))
    have calc_eq : a * (-b / (2 * a)) ^ 2 + b * (-b / (2 * a)) = -(b ^ 2) / (4 * a) := by
      field_simp; ring
    rw [calc_eq] at key
    have hbsq_nonpos : b ^ 2 ≤ 0 := by
      rwa [le_div_iff₀ h4a_pos, zero_mul, neg_nonneg] at key
    exact sq_eq_zero_iff.mp (le_antisymm hbsq_nonpos (sq_nonneg b))

namespace Reconstruction

variable {d : ℕ} [NeZero d] (Wfn : WightmanFunctions d)

/-- The field operator action on Borchers sequences.
    For a test function f ∈ S(ℝ^{d+1}), this creates the sequence (φ(f)F) where:
    - (φ(f)F)₀ = 0
    - (φ(f)F)ₙ₊₁ = f ⊗ Fₙ for n ≥ 0 (prepend f as the first argument)

    The (n+1)-th component is the tensor product of f (as a 1-point function) with
    the n-th component of F, giving an (n+1)-point test function:
      (φ(f)F)_{n+1}(x₁,...,x_{n+1}) = f(x₁) · Fₙ(x₂,...,x_{n+1}) -/
def fieldOperatorFuncs (f : SchwartzSpacetime d)
    (g : (n : ℕ) → SchwartzNPoint d n) : (n : ℕ) → SchwartzNPoint d n
  | 0 => 0
  | k + 1 => SchwartzMap.prependField f (g k)

def fieldOperatorAction (f : SchwartzSpacetime d) (F : BorchersSequence d) :
    BorchersSequence d where
  funcs := fieldOperatorFuncs f F.funcs
  bound := F.bound + 1
  bound_spec := fun n hn => by
    cases n with
    | zero => omega
    | succ k =>
      -- Goal reduces to: prependField f (F.funcs k) = 0
      -- Since F.bound + 1 < k + 1, we have F.bound < k, so F.funcs k = 0
      simp only [fieldOperatorFuncs, F.bound_spec k (by omega),
        SchwartzMap.prependField_zero_right]

@[simp]
theorem fieldOperatorAction_funcs_zero (f : SchwartzSpacetime d) (F : BorchersSequence d) :
    (fieldOperatorAction f F).funcs 0 = 0 := rfl

@[simp]
theorem fieldOperatorAction_funcs_succ (f : SchwartzSpacetime d) (F : BorchersSequence d) (k : ℕ) :
    (fieldOperatorAction f F).funcs (k + 1) = SchwartzMap.prependField f (F.funcs k) := rfl

@[simp]
theorem fieldOperatorAction_bound (f : SchwartzSpacetime d) (F : BorchersSequence d) :
    (fieldOperatorAction f F).bound = F.bound + 1 := rfl

end Reconstruction

-- `wightman_reconstruction` and `wightman_uniqueness` moved to Reconstruction/Main.lean
-- (proved via GNS construction in GNSHilbertSpace.lean)

/-- The OS-I ordered positive-time region: `0 < x₁⁰ < ... < xₙ⁰`.

    This is the support surface used in the positivity axiom `E2`, matching the
    test-function space `S^<_{+}` in OS I. -/
def OrderedPositiveTimeRegion (d n : ℕ) : Set (NPointDomain d n) :=
  { x | ∀ i : Fin n, 0 < x i 0 ∧ ∀ j : Fin n, i < j → x i 0 < x j 0 }

/-- The time-reflected ordered region: all times are negative and strictly decrease. -/
def OrderedNegativeTimeRegion (d n : ℕ) : Set (NPointDomain d n) :=
  { x | ∀ i : Fin n, x i 0 < 0 ∧ ∀ j : Fin n, i < j → x j 0 < x i 0 }

/-- The equal-time locus, where at least two arguments have the same Euclidean
time. It contains the coincidence locus of the original proof. -/
def EqualTimeLocus (d n : ℕ) : Set (NPointDomain d n) :=
  { x | ∃ i j : Fin n, i ≠ j ∧ x i 0 = x j 0 }

/-- The one-point coincidence locus is empty. -/
theorem coincidenceLocus_one_eq_empty {d : ℕ} :
    EqualTimeLocus d 1 = ∅ := by
  ext x
  simp [EqualTimeLocus]

theorem not_mem_EqualTimeLocus_of_mem_OrderedPositiveTimeRegion
    {d n : ℕ} {x : NPointDomain d n}
    (hx : x ∈ OrderedPositiveTimeRegion d n) :
    x ∉ EqualTimeLocus d n := by
  intro hcoin
  rcases hcoin with ⟨i, j, hij, hijEq⟩
  rcases lt_or_gt_of_ne hij with hij_lt | hij_gt
  · have htime : x i 0 < x j 0 := (hx i).2 j hij_lt
    have hEq0 : x i 0 = x j 0 := by
      simpa using hijEq
    exact (lt_irrefl (x i 0)) (hEq0 ▸ htime)
  · have htime : x j 0 < x i 0 := (hx j).2 i hij_gt
    have hEq0 : x j 0 = x i 0 := by
      simpa using hijEq.symm
    exact (lt_irrefl (x j 0)) (hEq0 ▸ htime)

theorem not_mem_EqualTimeLocus_of_mem_OrderedNegativeTimeRegion
    {d n : ℕ} {x : NPointDomain d n}
    (hx : x ∈ OrderedNegativeTimeRegion d n) :
    x ∉ EqualTimeLocus d n := by
  intro hcoin
  rcases hcoin with ⟨i, j, hij, hijEq⟩
  rcases lt_or_gt_of_ne hij with hij_lt | hij_gt
  · have htime : x j 0 < x i 0 := (hx i).2 j hij_lt
    have hEq0 : x i 0 = x j 0 := by
      simpa using hijEq
    exact (lt_irrefl (x j 0)) (hEq0 ▸ htime)
  · have htime : x i 0 < x j 0 := (hx j).2 i hij_gt
    have hEq0 : x j 0 = x i 0 := by
      simpa using hijEq.symm
    exact (lt_irrefl (x i 0)) (hEq0 ▸ htime)

/-- A Schwartz test function vanishes to infinite order on the coincidence locus
    if every iterated Fréchet derivative vanishes at every coincident configuration.

    This is the current formal stand-in for the OS-I test space `°S`: in finite
    dimensions, vanishing of all iterated Fréchet derivatives is the coordinate-free
    formulation of “vanishes with all partial derivatives on every diagonal.” -/
def VanishesToInfiniteOrderOnCoincidence {d n : ℕ} (f : SchwartzNPoint d n) : Prop :=
  ∀ k : ℕ, ∀ x : NPointDomain d n, x ∈ EqualTimeLocus d n →
    iteratedFDeriv ℝ k (f : NPointDomain d n → ℂ) x = 0

/-- Every one-point Schwartz test function is automatically zero-diagonal,
since there are no coincidence configurations. -/
theorem VanishesToInfiniteOrderOnCoincidence.one {d : ℕ}
    (f : SchwartzNPoint d 1) :
    VanishesToInfiniteOrderOnCoincidence f := by
  intro k x hx
  simp [coincidenceLocus_one_eq_empty (d := d)] at hx

theorem VanishesToInfiniteOrderOnCoincidence_of_tsupport_disjoint
    {d n : ℕ} (f : SchwartzNPoint d n)
    (hdisj : Disjoint (tsupport (f : NPointDomain d n → ℂ)) (EqualTimeLocus d n)) :
    VanishesToInfiniteOrderOnCoincidence f := by
  intro k x hxcoin
  have hx_not_tsupport : x ∉ tsupport (f : NPointDomain d n → ℂ) := by
    intro hxt
    exact Set.disjoint_left.mp hdisj hxt hxcoin
  have hx_not_support :
      x ∉ Function.support (iteratedFDeriv ℝ k (f : NPointDomain d n → ℂ)) := by
    intro hx
    exact hx_not_tsupport
      ((support_iteratedFDeriv_subset (𝕜 := ℝ) (n := k) (f := ⇑f)) hx)
  by_contra hx_nonzero
  exact hx_not_support (by simpa [Function.mem_support, hx_nonzero])

/-- The `ℂ`-submodule of Schwartz n-point functions vanishing to infinite order
    on the coincidence locus. -/
def zeroDiagonalSubmodule (d n : ℕ) : Submodule ℂ (SchwartzNPoint d n) where
  carrier := { f | VanishesToInfiniteOrderOnCoincidence f }
  zero_mem' := by
    intro k x hx
    by_cases hk : k = 0
    · subst hk
      ext m
      simp
    · change iteratedFDeriv ℝ k (fun _ : NPointDomain d n => (0 : ℂ)) x = 0
      exact congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) hk (0 : ℂ)) x
  add_mem' := by
    intro f g hf hg k x hx
    change iteratedFDeriv ℝ k
      ((f : NPointDomain d n → ℂ) + (g : NPointDomain d n → ℂ)) x = 0
    exact
      (iteratedFDeriv_add_apply
        ((f : SchwartzNPoint d n).smooth _).contDiffAt
        ((g : SchwartzNPoint d n).smooth _).contDiffAt).trans
        (by rw [hf k x hx, hg k x hx, zero_add])
  smul_mem' := by
    intro c f hf k x hx
    change iteratedFDeriv ℝ k (c • (f : NPointDomain d n → ℂ)) x = 0
    exact
      (iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (a := c)
        (((f : SchwartzNPoint d n).smooth _).contDiffAt)).trans
        (by rw [hf k x hx, smul_zero])

/-- The OS-I zero-diagonal Schwartz test space. -/
def ZeroDiagonalSchwartz (d n : ℕ) :=
  ↥(zeroDiagonalSubmodule d n)

instance instAddCommMonoidZeroDiagonalSchwartz (d n : ℕ) :
    AddCommMonoid (ZeroDiagonalSchwartz d n) := by
  delta ZeroDiagonalSchwartz
  infer_instance

instance instModuleZeroDiagonalSchwartz (d n : ℕ) :
    Module ℂ (ZeroDiagonalSchwartz d n) := by
  delta ZeroDiagonalSchwartz
  infer_instance

instance instTopologicalSpaceZeroDiagonalSchwartz (d n : ℕ) :
    TopologicalSpace (ZeroDiagonalSchwartz d n) := by
  delta ZeroDiagonalSchwartz
  infer_instance

instance instContinuousAddZeroDiagonalSchwartz (d n : ℕ) :
    ContinuousAdd (ZeroDiagonalSchwartz d n) := by
  delta ZeroDiagonalSchwartz
  infer_instance

instance instContinuousConstSMulZeroDiagonalSchwartz (d n : ℕ) :
    ContinuousConstSMul ℂ (ZeroDiagonalSchwartz d n) := by
  delta ZeroDiagonalSchwartz
  infer_instance

/-- A classical promotion from a Schwartz test function to the zero-diagonal
    subspace, with a junk zero fallback when the function is not in `°S`.

    This keeps definitions such as `OSInnerProduct` total while ensuring that,
    whenever a genuine zero-diagonal witness exists, the promoted term reduces
    to the intended branch. -/
noncomputable def ZeroDiagonalSchwartz.ofClassical {d n : ℕ}
    (f : SchwartzNPoint d n) : ZeroDiagonalSchwartz d n := by
  classical
  by_cases h : VanishesToInfiniteOrderOnCoincidence f
  · exact ⟨f, h⟩
  · exact 0

@[simp]
theorem ZeroDiagonalSchwartz.ofClassical_of_vanishes {d n : ℕ}
    (f : SchwartzNPoint d n) (h : VanishesToInfiniteOrderOnCoincidence f) :
    ZeroDiagonalSchwartz.ofClassical f = ⟨f, h⟩ := by
  classical
  simp [ZeroDiagonalSchwartz.ofClassical, h]

@[simp]
theorem ZeroDiagonalSchwartz.coe_ofClassical_of_vanishes {d n : ℕ}
    (f : SchwartzNPoint d n) (h : VanishesToInfiniteOrderOnCoincidence f) :
    (ZeroDiagonalSchwartz.ofClassical f).1 = f := by
  rw [ZeroDiagonalSchwartz.ofClassical_of_vanishes (f := f) h]

@[simp]
theorem ZeroDiagonalSchwartz.ofClassical_of_not_vanishes {d n : ℕ}
    (f : SchwartzNPoint d n) (h : ¬ VanishesToInfiniteOrderOnCoincidence f) :
    ZeroDiagonalSchwartz.ofClassical f = 0 := by
  classical
  simp [ZeroDiagonalSchwartz.ofClassical, h]

@[simp]
theorem VanishesToInfiniteOrderOnCoincidence.zero {d n : ℕ} :
    VanishesToInfiniteOrderOnCoincidence (0 : SchwartzNPoint d n) := by
  intro k x hx
  exact congrFun
    (iteratedFDeriv_zero (𝕜 := ℝ) (n := k)
      (E := NPointDomain d n) (F := ℂ)) x

theorem VanishesToInfiniteOrderOnCoincidence.add {d n : ℕ}
    {f g : SchwartzNPoint d n}
    (hf : VanishesToInfiniteOrderOnCoincidence f)
    (hg : VanishesToInfiniteOrderOnCoincidence g) :
    VanishesToInfiniteOrderOnCoincidence (f + g) := by
  change f + g ∈ zeroDiagonalSubmodule d n
  exact (zeroDiagonalSubmodule d n).add_mem hf hg

theorem VanishesToInfiniteOrderOnCoincidence.smul {d n : ℕ}
    (c : ℂ) {f : SchwartzNPoint d n}
    (hf : VanishesToInfiniteOrderOnCoincidence f) :
    VanishesToInfiniteOrderOnCoincidence (c • f) := by
  change c • f ∈ zeroDiagonalSubmodule d n
  exact (zeroDiagonalSubmodule d n).smul_mem c hf

theorem mem_EqualTimeLocus_precomp_equiv {d k l : ℕ}
    (σ : Fin k ≃ Fin l) {x : NPointDomain d l}
    (hx : x ∈ EqualTimeLocus d l) :
    (fun i => x (σ i)) ∈ EqualTimeLocus d k := by
  rcases hx with ⟨i, j, hij, hEq⟩
  refine ⟨σ.symm i, σ.symm j, ?_, ?_⟩
  · intro h
    apply hij
    simpa using congrArg σ h
  · simpa using hEq

/-- Vanishing to infinite order on the coincidence locus is preserved by
    reindexing the point variables by any finite equivalence. -/
theorem VanishesToInfiniteOrderOnCoincidence.compCLMOfContinuousLinearEquiv
    {d k l : ℕ} {f : SchwartzNPoint d k}
    (hf : VanishesToInfiniteOrderOnCoincidence f) (σ : Fin k ≃ Fin l) :
    VanishesToInfiniteOrderOnCoincidence
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        ((LinearEquiv.funCongrLeft ℝ (SpacetimeDim d) σ).toContinuousLinearEquiv) f) := by
  intro r x hx
  let e : NPointDomain d l ≃L[ℝ] NPointDomain d k :=
    (LinearEquiv.funCongrLeft ℝ (SpacetimeDim d) σ).toContinuousLinearEquiv
  have hcomp :
      iteratedFDeriv ℝ r
          ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e f : SchwartzNPoint d l) :
            NPointDomain d l → ℂ) x =
        (iteratedFDeriv ℝ r (f : NPointDomain d k → ℂ) (e x)).compContinuousLinearMap
          (fun _ : Fin r => e.toContinuousLinearMap) := by
    simpa [e] using
      e.toContinuousLinearMap.iteratedFDeriv_comp_right
        (f := (f : NPointDomain d k → ℂ))
        ((f : SchwartzNPoint d k).smooth r) (x := x) (i := r) le_rfl
  have hzero :
      iteratedFDeriv ℝ r (f : NPointDomain d k → ℂ) (e x) = 0 := by
    apply hf r (e x)
    change (fun i => x (σ i)) ∈ EqualTimeLocus d k
    exact mem_EqualTimeLocus_precomp_equiv (d := d) (σ := σ) hx
  rw [hcomp, hzero]
  ext u
  simp

omit [NeZero d] in
abbrev reindexSchwartz {k l : ℕ} (σ : Fin k ≃ Fin l) (f : SchwartzNPoint d k) :
    SchwartzNPoint d l :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    ((LinearEquiv.funCongrLeft ℝ (SpacetimeDim d) σ).toContinuousLinearEquiv) f

omit [NeZero d] in
@[simp] theorem reindexSchwartz_apply {k l : ℕ} (σ : Fin k ≃ Fin l)
    (f : SchwartzNPoint d k) (x : NPointDomain d l) :
    reindexSchwartz (d := d) σ f x = f (fun i => x (σ i)) := by
  rfl

@[simp]
theorem ZeroDiagonalSchwartz.ofClassical_zero {d n : ℕ} :
    ZeroDiagonalSchwartz.ofClassical (0 : SchwartzNPoint d n) = 0 := by
  rw [ZeroDiagonalSchwartz.ofClassical_of_vanishes
    (f := (0 : SchwartzNPoint d n))
    (VanishesToInfiniteOrderOnCoincidence.zero (d := d) (n := n))]
  rfl

theorem ZeroDiagonalSchwartz.ofClassical_add_of_vanishes {d n : ℕ}
    (f g : SchwartzNPoint d n)
    (hf : VanishesToInfiniteOrderOnCoincidence f)
    (hg : VanishesToInfiniteOrderOnCoincidence g) :
    ZeroDiagonalSchwartz.ofClassical (f + g) =
      ZeroDiagonalSchwartz.ofClassical f + ZeroDiagonalSchwartz.ofClassical g := by
  have hfg : VanishesToInfiniteOrderOnCoincidence (f + g) := hf.add hg
  rw [ZeroDiagonalSchwartz.ofClassical_of_vanishes (f := f + g) hfg,
    ZeroDiagonalSchwartz.ofClassical_of_vanishes (f := f) hf,
    ZeroDiagonalSchwartz.ofClassical_of_vanishes (f := g) hg]
  rfl

@[simp]
theorem ZeroDiagonalSchwartz.ofClassical_smul {d n : ℕ}
    (c : ℂ) (f : SchwartzNPoint d n) :
    ZeroDiagonalSchwartz.ofClassical (c • f) =
      c • ZeroDiagonalSchwartz.ofClassical f := by
  classical
  by_cases hc : c = 0
  · subst hc
    rw [show (0 : ℂ) • f = (0 : SchwartzNPoint d n) by simp,
      ZeroDiagonalSchwartz.ofClassical_zero]
    simp
  · by_cases hf : VanishesToInfiniteOrderOnCoincidence f
    · have hcf : VanishesToInfiniteOrderOnCoincidence (c • f) := hf.smul c
      rw [ZeroDiagonalSchwartz.ofClassical_of_vanishes (f := c • f) hcf,
        ZeroDiagonalSchwartz.ofClassical_of_vanishes (f := f) hf]
      rfl
    · have hcf : ¬ VanishesToInfiniteOrderOnCoincidence (c • f) := by
        intro hcf
        apply hf
        simpa [smul_smul, hc] using hcf.smul c⁻¹
      rw [ZeroDiagonalSchwartz.ofClassical_of_not_vanishes (f := c • f) hcf,
        ZeroDiagonalSchwartz.ofClassical_of_not_vanishes (f := f) hf]
      simp

/-- If varying one factor of a product tensor always stays in the OS zero-diagonal
subspace, then that slot defines a continuous linear map into
`ZeroDiagonalSchwartz`. -/
def ZeroDiagonalSchwartz.productTensorUpdateCLM {d n : ℕ} [NeZero d]
    (i : Fin n) (fs : Fin n → SchwartzSpacetime d)
    (hvanish : ∀ f : SchwartzSpacetime d,
      VanishesToInfiniteOrderOnCoincidence
        (SchwartzMap.productTensor (Function.update fs i f))) :
    SchwartzSpacetime d →L[ℂ] ZeroDiagonalSchwartz d n where
  toLinearMap :=
    { toFun := fun f =>
        ⟨SchwartzMap.productTensor (Function.update fs i f), hvanish f⟩
      map_add' := by
        intro f g
        apply Subtype.ext
        change
          SchwartzMap.productTensor (Function.update fs i (f + g)) =
            SchwartzMap.productTensor (Function.update fs i f) +
              SchwartzMap.productTensor (Function.update fs i g)
        simp [SchwartzMap.productTensor_update_add]
      map_smul' := by
        intro c f
        apply Subtype.ext
        change
          SchwartzMap.productTensor (Function.update fs i (c • f)) =
            c • SchwartzMap.productTensor (Function.update fs i f)
        simp [SchwartzMap.productTensor_update_smul] }
  cont := by
    let hbase : Continuous (fun f : SchwartzSpacetime d =>
      SchwartzMap.productTensor (Function.update fs i f)) :=
      SchwartzMap.productTensor_continuous_arg i fs
    exact hbase.subtype_mk (fun f => hvanish f)

@[simp]
theorem ZeroDiagonalSchwartz.productTensorUpdateCLM_apply {d n : ℕ} [NeZero d]
    (i : Fin n) (fs : Fin n → SchwartzSpacetime d)
    (hvanish : ∀ f : SchwartzSpacetime d,
      VanishesToInfiniteOrderOnCoincidence
        (SchwartzMap.productTensor (Function.update fs i f)))
    (f : SchwartzSpacetime d) :
    ZeroDiagonalSchwartz.productTensorUpdateCLM (d := d) i fs hvanish f =
      ⟨SchwartzMap.productTensor (Function.update fs i f), hvanish f⟩ := rfl

/-- Zero-diagonal Schwinger families, i.e. Euclidean correlation functionals
    defined only on the OS-I test space `°S`. This is the honest Wightman -> OS-I
    codomain before any separate extension to the full Schwartz space. -/
def ZeroDiagonalSchwingerFunctions (d : ℕ) := (n : ℕ) → ZeroDiagonalSchwartz d n → ℂ

/-- Honest Schwinger functions (Euclidean correlators) on the corrected OS-I
    test space `°S = ZeroDiagonalSchwartz`.

    This is the notion that should be used for Schwinger data in the project. -/
abbrev SchwingerFunctions (d : ℕ) := ZeroDiagonalSchwingerFunctions d

/-- If a Schwartz test function is supported in the strict ordered positive-time
    region, then it vanishes to infinite order on the coincidence locus.

    This is the precise bridge from the OS-I positivity sector `S^<_{+}` to the
    zero-diagonal space `°S`: coincidence points lie outside the ordered-time
    region, and every iterated derivative is supported inside the support of the
    original Schwartz function. -/
theorem VanishesToInfiniteOrderOnCoincidence_of_support_subset_orderedPositiveTimeRegion
    {d n : ℕ} (f : SchwartzNPoint d n)
    (hsupp : tsupport (f : NPointDomain d n → ℂ) ⊆ OrderedPositiveTimeRegion d n) :
    VanishesToInfiniteOrderOnCoincidence f := by
  intro k x hxcoin
  have hx_not_ord : x ∉ OrderedPositiveTimeRegion d n := by
    intro hxord
    exact (not_mem_EqualTimeLocus_of_mem_OrderedPositiveTimeRegion hxord) hxcoin
  have hx_not_support :
      x ∉ Function.support (iteratedFDeriv ℝ k (f : NPointDomain d n → ℂ)) := by
    intro hx
    have hx' := support_iteratedFDeriv_subset (𝕜 := ℝ) (n := k) (f := ⇑f) hx
    exact hx_not_ord (hsupp hx')
  by_contra hx_nonzero
  exact hx_not_support (by simpa [Function.mem_support, hx_nonzero])

/-- Time reflection operator on Euclidean points: θ(τ, x⃗) = (-τ, x⃗) -/
def timeReflection (x : SpacetimeDim d) : SpacetimeDim d :=
  fun i => if i = 0 then -x 0 else x i

/-- Time reflection on n-point configurations -/
def timeReflectionN (x : NPointDomain d n) : NPointDomain d n :=
  fun i => timeReflection d (x i)

/-- Time reflection preserves Lebesgue measure on spacetime. -/
theorem timeReflection_measurePreserving :
    MeasureTheory.MeasurePreserving (timeReflection d) MeasureTheory.volume MeasureTheory.volume := by
  classical
  rw [show timeReflection (d := d) =
      (fun (x : SpacetimeDim d) (i : Fin (d + 1)) =>
        (if i = 0 then Neg.neg else id) (x i)) by
      funext x i
      by_cases hi : i = 0
      · subst hi
        simp [timeReflection]
      · simp [timeReflection, hi]]
  exact MeasureTheory.volume_preserving_pi (fun i : Fin (d + 1) => by
    by_cases hi : i = 0
    · simpa [hi] using
        (MeasureTheory.Measure.measurePreserving_neg
          (MeasureTheory.volume : MeasureTheory.Measure ℝ))
    · simpa [hi] using
        (MeasureTheory.MeasurePreserving.id (MeasureTheory.volume : MeasureTheory.Measure ℝ)))

/-- Time reflection preserves Lebesgue measure on n-point configuration space. -/
theorem timeReflectionN_measurePreserving {n : ℕ} :
    MeasureTheory.MeasurePreserving
      (timeReflectionN (d := d) (n := n)) MeasureTheory.volume MeasureTheory.volume := by
  classical
  rw [show timeReflectionN (d := d) (n := n) =
      (fun (x : NPointDomain d n) (i : Fin n) => timeReflection (d := d) (x i)) by
      funext x i
      rfl]
  exact MeasureTheory.volume_preserving_pi
    (fun _ : Fin n => timeReflection_measurePreserving (d := d))

/-- Reversing the order of points preserves Lebesgue measure on n-point configuration space. -/
theorem reverseNPoint_measurePreserving {n : ℕ} :
    MeasureTheory.MeasurePreserving
      (fun x : NPointDomain d n => fun i : Fin n => x (Fin.rev i))
      MeasureTheory.volume MeasureTheory.volume := by
  classical
  let e : Fin n ≃ Fin n :=
    { toFun := Fin.rev
      invFun := Fin.rev
      left_inv := by intro i; simp
      right_inv := by intro i; simp }
  have heq : (MeasurableEquiv.piCongrLeft (fun _ : Fin n => SpacetimeDim d) e : _ → _)
      = (fun x : NPointDomain d n => fun i : Fin n => x (Fin.rev i)) := by
    funext x
    let x' : (a : Fin n) → (fun _ : Fin n => SpacetimeDim d) (e a) := x
    funext i
    simpa [e] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => SpacetimeDim d)
        e x' (Fin.rev i))
  exact heq ▸
    (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin n => SpacetimeDim d) e)

/-- The real OS reflection map (reverse the point order and reflect Euclidean time) preserves
    Lebesgue measure on configuration space. -/
theorem osReflectionN_measurePreserving {n : ℕ} :
    MeasureTheory.MeasurePreserving
      (fun x : NPointDomain d n => fun i : Fin n => timeReflection d (x (Fin.rev i)))
      MeasureTheory.volume MeasureTheory.volume := by
  let revMap : NPointDomain d n → NPointDomain d n := fun x i => x (Fin.rev i)
  let thetaMap : NPointDomain d n → NPointDomain d n := timeReflectionN (d := d) (n := n)
  have hcomp :
      (fun x : NPointDomain d n => fun i : Fin n => timeReflection d (x (Fin.rev i))) =
        thetaMap ∘ revMap := by
    rfl
  rw [hcomp]
  exact (timeReflectionN_measurePreserving (d := d) (n := n)).comp
    (reverseNPoint_measurePreserving (d := d) (n := n))

/-- Time reflection is an involution: θ(θx) = x. -/
theorem timeReflection_timeReflection (x : SpacetimeDim d) :
    timeReflection d (timeReflection d x) = x := by
  funext j; simp only [timeReflection]; by_cases hj : j = 0 <;> simp [hj]

/-- Time reflection preserves the NNNorm of spacetime vectors. -/
theorem timeReflection_nnnorm_eq (y : SpacetimeDim d) :
    ‖timeReflection d y‖₊ = ‖y‖₊ := by
  simp only [Pi.nnnorm_def, timeReflection]
  apply Finset.sup_congr rfl; intro j _
  by_cases hj : j = 0
  · subst hj; simp [nnnorm_neg]
  · simp [if_neg hj]

/-- Time reflection preserves the norm of n-point configurations. -/
theorem timeReflectionN_norm_eq (x : NPointDomain d n) :
    ‖timeReflectionN d x‖ = ‖x‖ := by
  simp only [Pi.norm_def, timeReflectionN]
  congr 1
  apply Finset.sup_congr rfl; intro i _
  exact_mod_cast timeReflection_nnnorm_eq d (x i)

/-- Time reflection on n-point domains is smooth (it is linear). -/
theorem contDiff_timeReflectionN {m : WithTop ℕ∞} :
    ContDiff ℝ m (timeReflectionN (n := n) d) := by
  apply contDiff_pi.mpr; intro i
  apply contDiff_pi.mpr; intro j
  show ContDiff ℝ m fun x => timeReflectionN d x i j
  simp only [timeReflectionN, timeReflection]
  by_cases hj : j = 0
  · subst hj; simp only [ite_true]
    exact (contDiff_apply_apply ℝ i (0 : Fin (d + 1))).neg
  · simp only [if_neg hj]
    exact contDiff_apply_apply ℝ i j

section TimeReflectSchwartz
variable {d}

/-- Time reflection on n-point Schwartz functions.
    (θf)(x₁,...,xₙ) = f(θx₁,...,θxₙ) where θ(τ,x⃗) = (-τ,x⃗).

    This is the correct involution for the Osterwalder-Schrader inner product.
    The OS reflection positivity uses ⟨F, G⟩_OS = Σ S_{n+m}((θf̄)_n ⊗ g_m),
    NOT the Borchers involution (which includes argument reversal).

    Reference: Osterwalder-Schrader, Commun. Math. Phys. 31 (1973), Axiom E2 -/
def SchwartzNPoint.timeReflect {n : ℕ} (f : SchwartzNPoint d n) : SchwartzNPoint d n where
  toFun := fun x => f (timeReflectionN d x)
  smooth' := by exact f.smooth'.comp (contDiff_timeReflectionN d)
  decay' := by
    intro k l
    obtain ⟨C, hC⟩ := f.decay' k l
    refine ⟨C, fun x => ?_⟩
    let θLE : NPointDomain d n ≃ₗ[ℝ] NPointDomain d n :=
      { toFun := timeReflectionN d
        invFun := timeReflectionN d
        left_inv := fun x => funext fun i => timeReflection_timeReflection d (x i)
        right_inv := fun x => funext fun i => timeReflection_timeReflection d (x i)
        map_add' := fun x y => by
          funext i j; simp only [timeReflectionN, timeReflection, Pi.add_apply]
          split_ifs <;> ring
        map_smul' := fun c x => by
          funext i j
          simp only [timeReflectionN, timeReflection, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply]
          split_ifs <;> ring }
    let θLIE : NPointDomain d n ≃ₗᵢ[ℝ] NPointDomain d n :=
      { θLE with
        norm_map' := fun x => timeReflectionN_norm_eq d x }
    have hcomp : (fun x => f (timeReflectionN d x)) = f ∘ θLIE := rfl
    rw [hcomp, θLIE.norm_iteratedFDeriv_comp_right (𝕜 := ℝ) f x l,
      show ‖x‖ = ‖θLIE x‖ from (θLIE.norm_map x).symm]
    exact hC _

@[simp]
theorem SchwartzNPoint.timeReflect_apply {n : ℕ} (f : SchwartzNPoint d n)
    (x : NPointDomain d n) :
    f.timeReflect x = f (timeReflectionN d x) := rfl

/-- Time reflection does not increase Schwartz seminorms. -/
theorem SchwartzNPoint.seminorm_timeReflect_le {n : ℕ} (k l : ℕ)
    (f : SchwartzNPoint d n) :
    SchwartzMap.seminorm ℝ k l f.timeReflect ≤ SchwartzMap.seminorm ℝ k l f := by
  refine SchwartzMap.seminorm_le_bound ℝ k l f.timeReflect
    (by positivity) ?_
  intro x
  let θLE : NPointDomain d n ≃ₗ[ℝ] NPointDomain d n :=
    { toFun := timeReflectionN d
      invFun := timeReflectionN d
      left_inv := fun y => funext fun i => timeReflection_timeReflection d (y i)
      right_inv := fun y => funext fun i => timeReflection_timeReflection d (y i)
      map_add' := fun y z => by
        funext i μ
        simp only [timeReflectionN, timeReflection, Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun c y => by
        funext i μ
        simp only [timeReflectionN, timeReflection, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        split_ifs <;> ring }
  let θLIE : NPointDomain d n ≃ₗᵢ[ℝ] NPointDomain d n :=
    { θLE with
      norm_map' := fun y => timeReflectionN_norm_eq d y }
  have hcomp : (fun y => f (timeReflectionN d y)) = f ∘ θLIE := rfl
  rw [show ‖x‖ ^ k * ‖iteratedFDeriv ℝ l (⇑f.timeReflect) x‖ =
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ l (fun y => f (timeReflectionN d y)) x‖ by rfl]
  rw [hcomp, θLIE.norm_iteratedFDeriv_comp_right (𝕜 := ℝ) f x l,
    show ‖x‖ = ‖θLIE x‖ from (θLIE.norm_map x).symm]
  exact SchwartzMap.le_seminorm ℝ k l f (θLIE x)

/-- The Osterwalder-Schrader conjugation: time reflection + complex conjugation.
    (θf̄)(x₁,...,xₙ) = conj(f(θx₁,...,θxₙ))

    This is the correct involution for the OS inner product. Compare with
    `borchersConj` (argument reversal + conjugation) for Wightman functions.

    Reference: Osterwalder-Schrader, Commun. Math. Phys. 31 (1973), §2 -/
def SchwartzNPoint.osConj {n : ℕ} (f : SchwartzNPoint d n) : SchwartzNPoint d n :=
  f.timeReflect.conj

@[simp]
theorem SchwartzNPoint.osConj_apply {n : ℕ} (f : SchwartzNPoint d n)
    (x : NPointDomain d n) :
    f.osConj x = starRingEnd ℂ (f (timeReflectionN d x)) := rfl

/-- The OS conjugation does not increase Schwartz seminorms. -/
theorem SchwartzNPoint.seminorm_osConj_le {n : ℕ} (k l : ℕ)
    (f : SchwartzNPoint d n) :
    SchwartzMap.seminorm ℝ k l f.osConj ≤ SchwartzMap.seminorm ℝ k l f := by
  exact (SchwartzMap.seminorm_conj_le k l f.timeReflect).trans
    (SchwartzNPoint.seminorm_timeReflect_le (d := d) k l f)

/-- The OS conjugated tensor product: (θf̄) ⊗ g.
    This is the pairing used in the OS inner product for Schwinger functions:
    ⟨F, G⟩_OS = Σ S_{n+m}((θf̄)_n ⊗ g_m)

    Compare with `conjTensorProduct` (Borchers involution) used in
    `WightmanInnerProduct`. -/
def SchwartzNPoint.osConjTensorProduct {m k : ℕ} (f : SchwartzNPoint d m)
    (g : SchwartzNPoint d k) : SchwartzNPoint d (m + k) :=
  f.osConj.tensorProduct g

omit [NeZero d] in
theorem tsupport_precomp_subset_Core {X Y α : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [Zero α]
    {f : Y → α} {h : X → Y} (hh : Continuous h) :
    tsupport (fun x => f (h x)) ⊆ h ⁻¹' tsupport f := by
  refine closure_minimal ?_ ((isClosed_tsupport _).preimage hh)
  intro x hx
  exact subset_closure (by simpa [Function.mem_support] using hx)

omit [NeZero d] in
theorem continuous_timeReflectionN {n : ℕ} :
    Continuous (timeReflectionN d (n := n)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro μ
  by_cases hμ : μ = 0
  · subst hμ
    simp only [timeReflectionN, timeReflection, if_pos rfl]
    exact
      ((continuous_apply 0 : Continuous fun y : SpacetimeDim d => y 0).comp
        (continuous_apply i : Continuous fun x : NPointDomain d n => x i)).neg
  · simp only [timeReflectionN, timeReflection, if_neg hμ]
    exact
      (continuous_apply μ : Continuous fun y : SpacetimeDim d => y μ).comp
        (continuous_apply i : Continuous fun x : NPointDomain d n => x i)

omit [NeZero d] in
theorem continuous_splitFirst {n m : ℕ} :
    Continuous (splitFirst n m : NPointDomain d (n + m) → NPointDomain d n) := by
  apply continuous_pi
  intro i
  simpa [splitFirst] using
    (continuous_apply (Fin.castAdd m i) :
      Continuous fun x : NPointDomain d (n + m) => x (Fin.castAdd m i))

omit [NeZero d] in
theorem continuous_splitLast {n m : ℕ} :
    Continuous (splitLast n m : NPointDomain d (n + m) → NPointDomain d m) := by
  apply continuous_pi
  intro i
  simpa [splitLast] using
    (continuous_apply (Fin.natAdd n i) :
      Continuous fun x : NPointDomain d (n + m) => x (Fin.natAdd n i))

/-- If a head test is supported in a positive-time barrier `0 < τ_head < τ` and the
tail test is supported strictly after that barrier with increasing times, then
`prependField` lands in the ordered positive-time region. This is the basic
support geometry behind interleaved OS insertions. -/
theorem SchwartzMap.prependField_tsupport_subset_orderedPositiveTimeRegion_of_barrier
    {n : ℕ} (τ : ℝ) (f : SchwartzSpacetime d) (g : SchwartzNPoint d n)
    (hf : tsupport (f : SpacetimeDim d → ℂ) ⊆ {x | 0 < x 0 ∧ x 0 < τ})
    (hg : tsupport (g : NPointDomain d n → ℂ) ⊆
      {x | ∀ i : Fin n, τ < x i 0 ∧ ∀ j : Fin n, i < j → x i 0 < x j 0}) :
    tsupport (((SchwartzMap.prependField f g : SchwartzNPoint d (n + 1)) :
      NPointDomain d (n + 1) → ℂ)) ⊆ OrderedPositiveTimeRegion d (n + 1) := by
  let A : Set (NPointDomain d (n + 1)) := {x | 0 < x 0 0 ∧ x 0 0 < τ}
  let B : Set (NPointDomain d (n + 1)) :=
    {x | ∀ i : Fin n, τ < x i.succ 0 ∧ ∀ j : Fin n, i < j → x i.succ 0 < x j.succ 0}
  have hA :
      tsupport (fun x : NPointDomain d (n + 1) => f (x 0)) ⊆ A := by
    intro x hx
    exact hf <|
      tsupport_precomp_subset_Core
        (f := (f : SpacetimeDim d → ℂ))
        (h := fun y : NPointDomain d (n + 1) => y 0)
        (by simpa using (continuous_apply (0 : Fin (n + 1)))) hx
  have hB :
      tsupport (fun x : NPointDomain d (n + 1) => g (fun i : Fin n => x i.succ)) ⊆ B := by
    intro x hx
    exact hg <|
      tsupport_precomp_subset_Core
        (f := (g : NPointDomain d n → ℂ))
        (h := fun y : NPointDomain d (n + 1) => fun i : Fin n => y i.succ)
        (by
          apply continuous_pi
          intro i
          simpa using (continuous_apply i.succ :
            Continuous (fun y : NPointDomain d (n + 1) => y i.succ))) hx
  have hsupport :
      tsupport (((SchwartzMap.prependField f g : SchwartzNPoint d (n + 1)) :
          NPointDomain d (n + 1) → ℂ)) ⊆ A ∩ B := by
    intro x hx
    have hxprod :
        x ∈ tsupport (fun y : NPointDomain d (n + 1) =>
          f (y 0) * g (fun i : Fin n => y i.succ)) := by
      change x ∈ tsupport (fun y : NPointDomain d (n + 1) =>
        f (y 0) * g (fun i : Fin n => y i.succ)) at hx
      exact hx
    refine ⟨hA ((tsupport_mul_subset_left
      (f := fun y : NPointDomain d (n + 1) => f (y 0))
      (g := fun y : NPointDomain d (n + 1) => g (fun i : Fin n => y i.succ))) hxprod), ?_⟩
    exact hB ((tsupport_mul_subset_right
      (f := fun y : NPointDomain d (n + 1) => f (y 0))
      (g := fun y : NPointDomain d (n + 1) => g (fun i : Fin n => y i.succ))) hxprod)
  intro x hx
  rcases hsupport hx with ⟨hxA, hxB⟩
  have hτ_pos : 0 < τ := lt_trans hxA.1 hxA.2
  intro i
  constructor
  · by_cases hi0 : i.val = 0
    · have hi : i = 0 := Fin.ext hi0
      simpa [A, hi] using hxA.1
    · let i' : Fin n := ⟨i.val - 1, by omega⟩
      have hi : i'.succ = i := by
        ext
        simp [i']
        omega
      have hτlt : τ < x i 0 := by
        simpa [B, i', hi] using (hxB i').1
      linarith
  · intro j hij
    by_cases hi0 : i.val = 0
    · have hi : i = 0 := Fin.ext hi0
      have hj0 : j.val ≠ 0 := by omega
      let j' : Fin n := ⟨j.val - 1, by omega⟩
      have hj' : j'.succ = j := by
        ext
        simp [j']
        omega
      have hτlt : τ < x j 0 := by
        simpa [B, j', hj'] using (hxB j').1
      have hx0lt : x i 0 < τ := by simpa [A, hi] using hxA.2
      linarith
    · have hj0 : j.val ≠ 0 := by omega
      let i' : Fin n := ⟨i.val - 1, by omega⟩
      let j' : Fin n := ⟨j.val - 1, by omega⟩
      have hi' : i'.succ = i := by
        ext
        simp [i']
        omega
      have hj' : j'.succ = j := by
        ext
        simp [j']
        omega
      have hij' : i' < j' := by
        simp [i', j']
        omega
      simpa [B, i', j', hi', hj'] using (hxB i').2 j' hij'

/-- OS-conjugated tensor products of ordered positive-time test functions are
    automatically zero-diagonal.

    Geometrically, `f.osConj` is supported where all first-block times are
    strictly negative and decreasing, while `g` stays on the ordered positive-time
    region. Hence every configuration in the topological support of
    `(θf̄) ⊗ g` has all time coordinates distinct, so the coincidence locus is
    avoided before taking any derivatives. -/
theorem VanishesToInfiniteOrderOnCoincidence_osConjTensorProduct_of_tsupport_subset_orderedPositiveTimeRegion
    {n m : ℕ} (f : SchwartzNPoint d n) (g : SchwartzNPoint d m)
    (hf : tsupport (f : NPointDomain d n → ℂ) ⊆ OrderedPositiveTimeRegion d n)
    (hg : tsupport (g : NPointDomain d m → ℂ) ⊆ OrderedPositiveTimeRegion d m) :
    VanishesToInfiniteOrderOnCoincidence (f.osConjTensorProduct g) := by
  let A : Set (NPointDomain d (n + m)) :=
    { x | splitFirst n m x ∈ OrderedNegativeTimeRegion d n }
  let B : Set (NPointDomain d (n + m)) :=
    { x | splitLast n m x ∈ OrderedPositiveTimeRegion d m }
  have hosConj :
      tsupport ((f.osConj : SchwartzNPoint d n) : NPointDomain d n → ℂ) ⊆
        OrderedNegativeTimeRegion d n := by
    intro x hx i
    have hxpre :
        timeReflectionN d x ∈ tsupport (f : NPointDomain d n → ℂ) := by
      exact tsupport_precomp_subset_Core (f := (f : NPointDomain d n → ℂ))
        (h := timeReflectionN d) (continuous_timeReflectionN (d := d))
        ((tsupport_comp_subset (g := starRingEnd ℂ) (map_zero _) (fun y : NPointDomain d n =>
          f (timeReflectionN d y))) hx)
    have hpos := hf hxpre
    constructor
    · have : 0 < timeReflectionN d x i 0 := (hpos i).1
      simpa [timeReflectionN, timeReflection] using this
    · intro j hij
      have : timeReflectionN d x i 0 < timeReflectionN d x j 0 := (hpos i).2 j hij
      simpa [timeReflectionN, timeReflection] using this
  have hA :
      tsupport (fun x : NPointDomain d (n + m) => f.osConj (splitFirst n m x)) ⊆ A := by
    intro x hx
    exact hosConj <|
      tsupport_precomp_subset_Core (f := ((f.osConj : SchwartzNPoint d n) : NPointDomain d n → ℂ))
        (h := splitFirst n m) (continuous_splitFirst (d := d)) hx
  have hB :
      tsupport (fun x : NPointDomain d (n + m) => g (splitLast n m x)) ⊆ B := by
    intro x hx
    exact hg <|
      tsupport_precomp_subset_Core (f := (g : NPointDomain d m → ℂ))
        (h := splitLast n m) (continuous_splitLast (d := d)) hx
  have hsupport :
      tsupport (((f.osConjTensorProduct g : SchwartzNPoint d (n + m)) :
          NPointDomain d (n + m) → ℂ)) ⊆ A ∩ B := by
    intro x hx
    have hxprod :
        x ∈ tsupport (fun y : NPointDomain d (n + m) =>
          f.osConj (splitFirst n m y) * g (splitLast n m y)) := by
      change x ∈ tsupport (fun y : NPointDomain d (n + m) =>
        f.osConj (splitFirst n m y) * g (splitLast n m y)) at hx
      exact hx
    refine ⟨hA ((tsupport_mul_subset_left (f := fun y : NPointDomain d (n + m) =>
      f.osConj (splitFirst n m y)) (g := fun y : NPointDomain d (n + m) =>
      g (splitLast n m y))) hxprod), ?_⟩
    exact hB ((tsupport_mul_subset_right (f := fun y : NPointDomain d (n + m) =>
      f.osConj (splitFirst n m y)) (g := fun y : NPointDomain d (n + m) =>
      g (splitLast n m y))) hxprod)
  have hdisj : Disjoint (A ∩ B) (EqualTimeLocus d (n + m)) := by
    refine Set.disjoint_left.mpr ?_
    intro x hxAB hxcoin
    rcases hxAB with ⟨hxA, hxB⟩
    rcases hxcoin with ⟨i, j, hij, hijEq⟩
    by_cases hi : i.1 < n
    · by_cases hj : j.1 < n
      · let i' : Fin n := ⟨i.1, hi⟩
        let j' : Fin n := ⟨j.1, hj⟩
        have hi_cast : Fin.castAdd m i' = i := by
          ext
          simp [i']
        have hj_cast : Fin.castAdd m j' = j := by
          ext
          simp [j']
        have hEq0 : splitFirst n m x i' 0 = splitFirst n m x j' 0 := by
          simpa [splitFirst, hi_cast, hj_cast] using hijEq
        have hij' : i' ≠ j' := by
          intro hij'
          apply hij
          simpa [hi_cast, hj_cast] using congrArg (fun t : Fin n => Fin.castAdd m t) hij'
        rcases lt_or_gt_of_ne hij' with hij'_lt | hij'_gt
        · have hlt : splitFirst n m x j' 0 < splitFirst n m x i' 0 := (hxA i').2 j' hij'_lt
          exact (lt_irrefl (splitFirst n m x j' 0)) (hEq0 ▸ hlt)
        · have hlt : splitFirst n m x i' 0 < splitFirst n m x j' 0 := (hxA j').2 i' hij'_gt
          exact (lt_irrefl (splitFirst n m x i' 0)) (hEq0.symm ▸ hlt)
      · let i' : Fin n := ⟨i.1, hi⟩
        let j' : Fin m := ⟨j.1 - n, by omega⟩
        have hi_cast : Fin.castAdd m i' = i := by
          ext
          simp [i']
        have hj_cast : Fin.natAdd n j' = j := by
          ext
          simp [j']
          omega
        have hneg : splitFirst n m x i' 0 < 0 := (hxA i').1
        have hpos : 0 < splitLast n m x j' 0 := (hxB j').1
        have hEq0 : splitFirst n m x i' 0 = splitLast n m x j' 0 := by
          simpa [splitFirst, splitLast, hi_cast, hj_cast] using
            hijEq
        linarith
    · by_cases hj : j.1 < n
      · let i' : Fin m := ⟨i.1 - n, by omega⟩
        let j' : Fin n := ⟨j.1, hj⟩
        have hi_cast : Fin.natAdd n i' = i := by
          ext
          simp [i']
          omega
        have hj_cast : Fin.castAdd m j' = j := by
          ext
          simp [j']
        have hpos : 0 < splitLast n m x i' 0 := (hxB i').1
        have hneg : splitFirst n m x j' 0 < 0 := (hxA j').1
        have hEq0 : splitLast n m x i' 0 = splitFirst n m x j' 0 := by
          simpa [splitFirst, splitLast, hi_cast, hj_cast] using
            hijEq
        linarith
      · let i' : Fin m := ⟨i.1 - n, by omega⟩
        let j' : Fin m := ⟨j.1 - n, by omega⟩
        have hi_cast : Fin.natAdd n i' = i := by
          ext
          simp [i']
          omega
        have hj_cast : Fin.natAdd n j' = j := by
          ext
          simp [j']
          omega
        have hEq0 : splitLast n m x i' 0 = splitLast n m x j' 0 := by
          simpa [splitLast, hi_cast, hj_cast] using
            hijEq
        have hij' : i' ≠ j' := by
          intro hij'
          apply hij
          simpa [hi_cast, hj_cast] using congrArg (fun t : Fin m => Fin.natAdd n t) hij'
        rcases lt_or_gt_of_ne hij' with hij'_lt | hij'_gt
        · have hlt : splitLast n m x i' 0 < splitLast n m x j' 0 := (hxB i').2 j' hij'_lt
          exact (lt_irrefl (splitLast n m x i' 0)) (hEq0 ▸ hlt)
        · have hlt : splitLast n m x j' 0 < splitLast n m x i' 0 := (hxB j').2 i' hij'_gt
          exact (lt_irrefl (splitLast n m x j' 0)) (hEq0.symm ▸ hlt)
  exact VanishesToInfiniteOrderOnCoincidence_of_tsupport_disjoint
    (f := f.osConjTensorProduct g) (hdisj.mono_left hsupport)

end TimeReflectSchwartz

end
