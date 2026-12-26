/- Modified for PhysProof, 2026-12-26, from https://github.com/mrdouglasny/gaussian-field commit e28a381288f0:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/-
Copyright (c) 2026 Michael R. Douglas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Smooth Periodic Functions on the Circle

Defines `SmoothMap_Circle L ℝ`, the space of L-periodic smooth functions `ℝ → ℝ`,
equipped with Sobolev sup-seminorms and a real Fourier basis.

## Main definitions

- `SmoothMap_Circle L ℝ` — L-periodic smooth functions
- `SmoothMap_Circle.sobolevSeminorm k` — the k-th Sobolev sup-norm: `sup_{x ∈ [0,L]} |f^(k)(x)|`
- `SmoothMap_Circle.fourierBasis n` — orthonormal real Fourier basis indexed by ℕ
- `SmoothMap_Circle.fourierCoeffReal n` — real Fourier coefficient functionals

## Mathematical background

The space C∞(S¹) of smooth L-periodic functions is a nuclear Fréchet space
with topology given by the family of Sobolev sup-norms
`p_k(f) = sup_{x ∈ [0,L]} |f^(k)(x)|`. The real Fourier basis
`{1/√L, √(2/L)·cos(2πnx/L), √(2/L)·sin(2πnx/L)}` provides a Schauder
basis with polynomial growth and rapid coefficient decay.
-/

module

public import Nuclear.NuclearTensorProduct
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

noncomputable section

namespace GaussianField

/-! ## SmoothMap_Circle type definition -/

/-- An L-periodic smooth function `ℝ → ℝ`. Elements represent smooth functions
on the circle `ℝ/Lℤ`, stored as periodic functions on `ℝ` for calculus convenience. -/
structure SmoothMap_Circle (L : ℝ) (F : Type*) [Fact (0 < L)] where
  toFun : ℝ → ℝ
  periodic' : Function.Periodic toFun L
  smooth' : ContDiff ℝ (⊤ : ℕ∞) toFun

variable {L : ℝ} [hL : Fact (0 < L)]

namespace SmoothMap_Circle

/-! ### Function-like structure -/

instance instFunLike : FunLike (SmoothMap_Circle L ℝ) ℝ ℝ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : SmoothMap_Circle L ℝ} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp] theorem coe_mk (f : ℝ → ℝ) (hp : Function.Periodic f L)
    (hs : ContDiff ℝ (⊤ : ℕ∞) f) :
    ((⟨f, hp, hs⟩ : SmoothMap_Circle L ℝ) : ℝ → ℝ) = f := rfl

theorem periodic (f : SmoothMap_Circle L ℝ) : Function.Periodic f L := f.periodic'

theorem smooth (f : SmoothMap_Circle L ℝ) : ContDiff ℝ (⊤ : ℕ∞) f := f.smooth'

theorem continuous (f : SmoothMap_Circle L ℝ) : Continuous f := f.smooth.continuous

theorem contDiffAt_of_smooth (f : SmoothMap_Circle L ℝ) (k : ℕ) (x : ℝ) :
    ContDiffAt ℝ (↑k) f x :=
  (f.smooth.of_le (by exact_mod_cast le_top)).contDiffAt

/-! ### Algebraic structure -/

instance instZero : Zero (SmoothMap_Circle L ℝ) :=
  ⟨⟨0, fun _ => rfl, contDiff_const⟩⟩

@[simp] theorem coe_zero : (↑(0 : SmoothMap_Circle L ℝ) : ℝ → ℝ) = 0 := rfl
@[simp] theorem zero_apply (x : ℝ) : (0 : SmoothMap_Circle L ℝ) x = 0 := rfl

theorem periodic_add (f g : SmoothMap_Circle L ℝ) :
    Function.Periodic (f + g : ℝ → ℝ) L :=
  fun x => show f (x + L) + g (x + L) = f x + g x by
    rw [f.periodic x, g.periodic x]

instance instAdd : Add (SmoothMap_Circle L ℝ) :=
  ⟨fun f g => ⟨f + g, periodic_add f g, f.smooth.add g.smooth⟩⟩

@[simp] theorem add_apply (f g : SmoothMap_Circle L ℝ) (x : ℝ) : (f + g) x = f x + g x := rfl

theorem periodic_neg (f : SmoothMap_Circle L ℝ) :
    Function.Periodic (fun x => -f x) L :=
  fun x => show -f (x + L) = -f x by rw [f.periodic x]

instance instNeg : Neg (SmoothMap_Circle L ℝ) :=
  ⟨fun f => ⟨fun x => -f x, periodic_neg f, f.smooth.neg⟩⟩

@[simp] theorem neg_apply (f : SmoothMap_Circle L ℝ) (x : ℝ) : (-f) x = -f x := rfl

theorem periodic_sub (f g : SmoothMap_Circle L ℝ) :
    Function.Periodic (fun x => f x - g x) L :=
  fun x => show f (x + L) - g (x + L) = f x - g x by
    rw [f.periodic x, g.periodic x]

instance instSub : Sub (SmoothMap_Circle L ℝ) :=
  ⟨fun f g => ⟨fun x => f x - g x, periodic_sub f g, f.smooth.sub g.smooth⟩⟩

theorem periodic_smul (r : ℝ) (f : SmoothMap_Circle L ℝ) :
    Function.Periodic (fun x => r * f x) L :=
  fun x => show r * f (x + L) = r * f x by rw [f.periodic x]

instance instSMul : SMul ℝ (SmoothMap_Circle L ℝ) :=
  ⟨fun r f => ⟨fun x => r * f x, periodic_smul r f, f.smooth.const_smul r⟩⟩

@[simp] theorem smul_apply (r : ℝ) (f : SmoothMap_Circle L ℝ) (x : ℝ) :
    (r • f) x = r * f x := rfl

instance instAddCommGroup : AddCommGroup (SmoothMap_Circle L ℝ) where
  add_assoc f g h := ext fun x => add_assoc _ _ _
  zero_add f := ext fun x => zero_add _
  add_zero f := ext fun x => add_zero _
  neg_add_cancel f := ext fun x => neg_add_cancel _
  add_comm f g := ext fun x => add_comm _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModule : Module ℝ (SmoothMap_Circle L ℝ) where
  one_smul _ := ext fun _ => one_mul _
  mul_smul _ _ _ := ext fun _ => mul_assoc _ _ _
  smul_zero _ := ext fun _ => mul_zero _
  smul_add _ _ _ := ext fun _ => mul_add _ _ _
  add_smul _ _ _ := ext fun _ => add_mul _ _ _
  zero_smul _ := ext fun _ => zero_mul _

/-! ### Iterated derivatives of smooth periodic functions -/

/-- The k-th derivative of a smooth periodic function is continuous. -/
theorem continuous_iteratedDeriv (f : SmoothMap_Circle L ℝ) (k : ℕ) :
    Continuous (iteratedDeriv k f) :=
  f.smooth.continuous_iteratedDeriv k (by exact_mod_cast le_top)

/-- The norm of the k-th derivative is bounded on [0, L] (compact + continuous). -/
theorem bddAbove_norm_iteratedDeriv_image (f : SmoothMap_Circle L ℝ) (k : ℕ) :
    BddAbove ((fun x => ‖iteratedDeriv k f x‖) '' Set.Icc 0 L) :=
  (isCompact_Icc.image (f.continuous_iteratedDeriv k).norm).bddAbove

/-- [0, L] is nonempty when L > 0. -/
theorem Icc_nonempty : (Set.Icc (0 : ℝ) L).Nonempty :=
  Set.nonempty_Icc.mpr (le_of_lt hL.out)

/-! ### Sobolev sup-seminorms -/

/-- The Sobolev sup-seminorm: `p_k(f) = sup_{x ∈ [0,L]} ‖f^(k)(x)‖`. -/
def sobolevSeminorm (k : ℕ) : Seminorm ℝ (SmoothMap_Circle L ℝ) where
  toFun f := sSup ((fun x => ‖iteratedDeriv k f x‖) '' Set.Icc 0 L)
  map_zero' := by
    apply le_antisymm
    · apply csSup_le (Set.Nonempty.image _ Icc_nonempty)
      rintro _ ⟨x, _, rfl⟩
      simp
    · exact le_csSup_of_le
        ((0 : SmoothMap_Circle L ℝ).bddAbove_norm_iteratedDeriv_image k)
        ⟨0, Set.left_mem_Icc.mpr (le_of_lt hL.out), rfl⟩
        (by simp)
  add_le' f g := by
    apply csSup_le (Set.Nonempty.image _ Icc_nonempty)
    rintro _ ⟨x, hx, rfl⟩
    have hf_le := le_csSup (f.bddAbove_norm_iteratedDeriv_image k)
      ⟨x, hx, rfl⟩
    have hg_le := le_csSup (g.bddAbove_norm_iteratedDeriv_image k)
      ⟨x, hx, rfl⟩
    calc ‖iteratedDeriv k (↑(f + g)) x‖
        = ‖iteratedDeriv k f x + iteratedDeriv k g x‖ := by
          congr 1
          exact iteratedDeriv_add (f.contDiffAt_of_smooth k x) (g.contDiffAt_of_smooth k x)
      _ ≤ ‖iteratedDeriv k f x‖ + ‖iteratedDeriv k g x‖ := norm_add_le _ _
      _ ≤ sSup ((fun x => ‖iteratedDeriv k f x‖) '' Set.Icc 0 L) +
          sSup ((fun x => ‖iteratedDeriv k g x‖) '' Set.Icc 0 L) :=
          add_le_add hf_le hg_le
  neg' f := by
    -- (-f : SmoothMap_Circle L ℝ) coerces to -(↑f : ℝ → ℝ) definitionally.
    -- iteratedDeriv_neg then gives iteratedDeriv k (-↑f) x = -(iteratedDeriv k ↑f x),
    -- and norm_neg gives ‖-(iteratedDeriv k ↑f x)‖ = ‖iteratedDeriv k ↑f x‖.
    have hcoe : ((-f : SmoothMap_Circle L ℝ) : ℝ → ℝ) = -(↑f : ℝ → ℝ) := rfl
    simp_rw [hcoe, iteratedDeriv_neg, norm_neg]
  smul' r f := by
    -- (r • f : SmoothMap_Circle L ℝ) coerces to r • (↑f : ℝ → ℝ) (pointwise scalar multiplication).
    -- iteratedDeriv_const_smul_field gives iteratedDeriv k (r • ↑f) x = r • iteratedDeriv k ↑f x,
    -- and norm_smul gives ‖r • iteratedDeriv k ↑f x‖ = ‖r‖ * ‖iteratedDeriv k ↑f x‖.
    -- Finally, sSup of {‖r‖ * y | y ∈ S} = ‖r‖ * sSup S by Real.sSup_smul_of_nonneg.
    have hcoe : ((r • f : SmoothMap_Circle L ℝ) : ℝ → ℝ) = r • (↑f : ℝ → ℝ) := by
      ext x; simp [smul_apply]
    simp_rw [hcoe, iteratedDeriv_const_smul_field, norm_smul]
    open Pointwise in
    rw [show (fun x => ‖r‖ * ‖iteratedDeriv k (↑f : ℝ → ℝ) x‖) '' Set.Icc 0 L =
         ‖r‖ • ((fun x => ‖iteratedDeriv k (↑f : ℝ → ℝ) x‖) '' Set.Icc 0 L) from ?_]
    · rw [Real.sSup_smul_of_nonneg (norm_nonneg r), smul_eq_mul]
    · ext x; simp [Set.mem_image, Set.mem_smul_set, smul_eq_mul]

/-! ### Topology from seminorms -/

instance instTopologicalSpace : TopologicalSpace (SmoothMap_Circle L ℝ) :=
  (SeminormFamily.moduleFilterBasis
    (𝕜 := ℝ) (sobolevSeminorm (L := L))).topology

theorem smoothCircle_withSeminorms :
    WithSeminorms (sobolevSeminorm : ℕ → Seminorm ℝ (SmoothMap_Circle L ℝ)) :=
  ⟨rfl⟩

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (SmoothMap_Circle L ℝ) :=
  smoothCircle_withSeminorms.topologicalAddGroup

instance instContinuousSMul : ContinuousSMul ℝ (SmoothMap_Circle L ℝ) :=
  smoothCircle_withSeminorms.continuousSMul

/-! ### Real Fourier basis -/

/-- The real Fourier basis functions as bare functions `ℝ → ℝ`.
- Index 0: `1/√L` (constant)
- Index 2k-1: `√(2/L) · cos(2πkx/L)` (cosine)
- Index 2k: `√(2/L) · sin(2πkx/L)` (sine) -/
def fourierBasisFun : ℕ → ℝ → ℝ
  | 0 => fun _ => 1 / Real.sqrt L
  | n + 1 =>
    let k := (n / 2 + 1 : ℕ)
    if n % 2 = 0 then
      fun x => Real.sqrt (2 / L) * Real.cos (2 * Real.pi * k * x / L)
    else
      fun x => Real.sqrt (2 / L) * Real.sin (2 * Real.pi * k * x / L)

/-- Each Fourier basis function is smooth. -/
theorem fourierBasisFun_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (fourierBasisFun (L := L) n) := by
  cases n with
  | zero => exact contDiff_const
  | succ m =>
    simp only [fourierBasisFun]
    split
    · -- cos case: x ↦ C * cos(a*x/L) is smooth (composition of smooth functions)
      exact contDiff_const.mul (Real.contDiff_cos.comp
        ((contDiff_const.mul contDiff_id).div contDiff_const (fun _ => ne_of_gt hL.out)))
    · -- sin case
      exact contDiff_const.mul (Real.contDiff_sin.comp
        ((contDiff_const.mul contDiff_id).div contDiff_const (fun _ => ne_of_gt hL.out)))

/-- Each Fourier basis function is L-periodic. -/
theorem fourierBasisFun_periodic (n : ℕ) :
    Function.Periodic (fourierBasisFun (L := L) n) L := by
  intro x
  cases n with
  | zero => simp [fourierBasisFun]
  | succ m =>
    simp only [fourierBasisFun]
    set k := (m / 2 + 1 : ℕ)
    have hL_ne : (L : ℝ) ≠ 0 := ne_of_gt hL.out
    have h_arg : 2 * Real.pi * ↑k * (x + L) / L =
        2 * Real.pi * ↑k * x / L + ↑k * (2 * Real.pi) := by
      field_simp
    split
    · -- cosine: cos(2πk(x+L)/L) = cos(2πkx/L + 2πk) = cos(2πkx/L)
      show Real.sqrt (2 / L) * Real.cos (2 * Real.pi * ↑k * (x + L) / L) =
        Real.sqrt (2 / L) * Real.cos (2 * Real.pi * ↑k * x / L)
      rw [h_arg, Real.cos_add_nat_mul_two_pi]
    · -- sine: sin(2πk(x+L)/L) = sin(2πkx/L + 2πk) = sin(2πkx/L)
      show Real.sqrt (2 / L) * Real.sin (2 * Real.pi * ↑k * (x + L) / L) =
        Real.sqrt (2 / L) * Real.sin (2 * Real.pi * ↑k * x / L)
      rw [h_arg, Real.sin_add_nat_mul_two_pi]

/-- The real Fourier basis as elements of `SmoothMap_Circle L ℝ`. -/
def fourierBasis (n : ℕ) : SmoothMap_Circle L ℝ :=
  ⟨fourierBasisFun n, fourierBasisFun_periodic n, fourierBasisFun_smooth n⟩

@[simp] theorem fourierBasis_apply (n : ℕ) (x : ℝ) :
    (fourierBasis (L := L) n : ℝ → ℝ) x = fourierBasisFun (L := L) n x := rfl

/-! ### Fourier coefficients -/

/-! ### Integral bound for Fourier coefficients -/

/-! ### Orthogonality -/

-- Convert set integral on Icc to interval integral

-- Integral of cos(2πkx/L) over [0, L] is 0 for k ≥ 1

-- Integral of sin(2πkx/L) over [0, L] is 0 for k ≥ 1

-- Helper: integral of cos/sin over [0, L] with integer frequency is 0
-- For general integer n ≠ 0, ∫₀ᴸ cos(2πnx/L) = 0 and ∫₀ᴸ sin(2πnx/L) = 0

-- Integral of cos(2πkx/L)·cos(2πℓx/L) over [0, L]

-- Integral of sin(2πkx/L)·sin(2πℓx/L) over [0, L]

-- Integral of cos(2πkx/L)·sin(2πℓx/L) over [0, L] is 0

/-! ### Sobolev seminorm of Fourier basis: polynomial growth -/

end SmoothMap_Circle

/-! ## Sobolev seminorm bound for affine precomposition

The key analysis fact: precomposition by an affine isometry `x ↦ ax + b`
with `|a| = 1` preserves each Sobolev sup-seminorm `p_k(f) = sup |f^(k)(x)|`.

Proof sketch: by the chain rule, `(f(a·+b))^(k)(x) = aᵏ · f^(k)(ax+b)`.
For `|a| = 1`, `|aᵏ| = 1`, so `|(f(a·+b))^(k)(x)| = |f^(k)(ax+b)|`.
The sup over one period of `|f^(k)(ax+b)|` equals the sup of `|f^(k)|`
over one period, since the affine map permutes the period.

This covers both reflection (`a = -1, b = 0`) and
translation (`a = 1, b = -v`), as well as any future circle isometry.

Proof: by the chain rule (`iteratedDeriv_comp_const_mul`, `iteratedDeriv_comp_add_const`),
`(f(a·+b))^(k)(x) = aᵏ f^(k)(a·x+b)`. Since `|a| = 1`, `|aᵏ| = 1`,
and `norm_iteratedDeriv_le_sobolevSeminorm'` gives the bound by periodicity. -/

end GaussianField
