/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (see LICENSES/Apache-2.0.txt).
Ported from google-deepmind/formal-papers at commit 642cfe616ff9cac7357068d0bb3f4043ef4a7be6
(PaperLib/LinearAlgebra/Matrix/PartialTranspose/Basic.lean).
Modifications: rewrote `PaperLib.*` imports to `PhysProof.ThirdParty.DeepMind.PaperLib.*`.
-/

module

public import PhysProof.ThirdParty.DeepMind.PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.Composition
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

/-! Basic — Partial Transposes, Positive Partial Transpose Matrices, and Choi's Partial-Trace Inequalities. -/

public section

namespace PaperLib.Matrix

open _root_.Matrix
open scoped ComplexOrder Kronecker

section PartialTransposeBasic

variable {R m n : Type*}

def partialTransposeLeft (A : Matrix (m × n) (m × n) R) : Matrix (m × n) (m × n) R :=
  of fun p q ↦ A (q.1, p.2) (p.1, q.2)

def partialTransposeRight (A : Matrix (m × n) (m × n) R) : Matrix (m × n) (m × n) R :=
  of fun p q ↦ A (p.1, q.2) (q.1, p.2)

theorem partialTransposeLeft_def (A : Matrix (m × n) (m × n) R) :
    partialTransposeLeft A = of fun p q ↦ A (q.1, p.2) (p.1, q.2) := by rfl

theorem partialTransposeRight_def (A : Matrix (m × n) (m × n) R) :
    partialTransposeRight A = of fun p q ↦ A (p.1, q.2) (q.1, p.2) := by rfl

@[simp, grind =] theorem partialTransposeLeft_apply (A : Matrix (m × n) (m × n) R) (p q : m × n) :
    partialTransposeLeft A p q = A (q.1, p.2) (p.1, q.2) := by rfl

@[simp, grind =] theorem partialTransposeRight_apply (A : Matrix (m × n) (m × n) R) (p q : m × n) :
    partialTransposeRight A p q = A (p.1, q.2) (q.1, p.2) := by rfl

@[simp, grind =] theorem partialTransposeLeft_partialTransposeLeft (A : Matrix (m × n) (m × n) R) :
    partialTransposeLeft (partialTransposeLeft A) = A := by ext ⟨i, k⟩ ⟨j, l⟩; rfl

@[simp, grind =]
theorem partialTransposeRight_partialTransposeRight (A : Matrix (m × n) (m × n) R) :
    partialTransposeRight (partialTransposeRight A) = A := by ext ⟨i, k⟩ ⟨j, l⟩; rfl

@[simp, grind =] theorem partialTransposeLeft_zero [Zero R] :
    partialTransposeLeft (0 : Matrix (m × n) (m × n) R) = 0 := by rfl

@[simp, grind =] theorem partialTransposeRight_zero [Zero R] :
    partialTransposeRight (0 : Matrix (m × n) (m × n) R) = 0 := by rfl

@[simp, grind =] theorem partialTransposeLeft_add [Add R] (A B : Matrix (m × n) (m × n) R) :
    partialTransposeLeft (A + B) = partialTransposeLeft A + partialTransposeLeft B := by rfl

@[simp, grind =] theorem partialTransposeRight_add [Add R] (A B : Matrix (m × n) (m × n) R) :
    partialTransposeRight (A + B) = partialTransposeRight A + partialTransposeRight B := by rfl

@[simp, grind =] theorem partialTransposeLeft_neg [Neg R] (A : Matrix (m × n) (m × n) R) :
    partialTransposeLeft (-A) = -partialTransposeLeft A := by rfl

@[simp, grind =] theorem partialTransposeRight_neg [Neg R] (A : Matrix (m × n) (m × n) R) :
    partialTransposeRight (-A) = -partialTransposeRight A := by rfl

@[simp, grind =] theorem partialTransposeLeft_sub [Sub R] (A B : Matrix (m × n) (m × n) R) :
    partialTransposeLeft (A - B) = partialTransposeLeft A - partialTransposeLeft B := by rfl

@[simp, grind =] theorem partialTransposeRight_sub [Sub R] (A B : Matrix (m × n) (m × n) R) :
    partialTransposeRight (A - B) = partialTransposeRight A - partialTransposeRight B := by rfl

@[simp, grind =] theorem partialTransposeLeft_smul {α : Type*} [SMul α R] (c : α)
    (A : Matrix (m × n) (m × n) R) :
    partialTransposeLeft (c • A) = c • partialTransposeLeft A := by rfl

@[simp, grind =] theorem partialTransposeRight_smul {α : Type*} [SMul α R] (c : α)
    (A : Matrix (m × n) (m × n) R) :
    partialTransposeRight (c • A) = c • partialTransposeRight A := by rfl

@[simp, grind =] theorem partialTransposeLeft_one [Zero R] [One R] [DecidableEq m] [DecidableEq n] :
    partialTransposeLeft (1 : Matrix (m × n) (m × n) R) = 1 := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [_root_.Matrix.one_apply, eq_comm]

@[simp, grind =]
theorem partialTransposeRight_one [Zero R] [One R] [DecidableEq m] [DecidableEq n] :
    partialTransposeRight (1 : Matrix (m × n) (m × n) R) = 1 := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [_root_.Matrix.one_apply, eq_comm]

@[simp, grind =]
theorem partialTransposeLeft_conjTranspose [Star R] (A : Matrix (m × n) (m × n) R) :
    partialTransposeLeft Aᴴ = (partialTransposeLeft A)ᴴ := by rfl

@[simp, grind =]
theorem partialTransposeRight_conjTranspose [Star R] (A : Matrix (m × n) (m × n) R) :
    partialTransposeRight Aᴴ = (partialTransposeRight A)ᴴ := by rfl

@[simp, grind =] theorem isHermitian_partialTransposeLeft_iff [Star R]
    {A : Matrix (m × n) (m × n) R} : (partialTransposeLeft A).IsHermitian ↔ A.IsHermitian := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [IsHermitian, ← partialTransposeLeft_partialTransposeLeft A,
      ← partialTransposeLeft_conjTranspose, h.eq]
  · rw [IsHermitian, ← partialTransposeLeft_conjTranspose, h.eq]

@[simp, grind =] theorem isHermitian_partialTransposeRight_iff [Star R]
    {A : Matrix (m × n) (m × n) R} : (partialTransposeRight A).IsHermitian ↔ A.IsHermitian := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [IsHermitian, ← partialTransposeRight_partialTransposeRight A,
      ← partialTransposeRight_conjTranspose, h.eq]
  · rw [IsHermitian, ← partialTransposeRight_conjTranspose, h.eq]

@[simp, grind =] theorem trace_partialTransposeLeft [Fintype m] [Fintype n] [AddCommMonoid R]
    (A : Matrix (m × n) (m × n) R) : (partialTransposeLeft A).trace = A.trace := by rfl

@[simp, grind =] theorem trace_partialTransposeRight [Fintype m] [Fintype n] [AddCommMonoid R]
    (A : Matrix (m × n) (m × n) R) : (partialTransposeRight A).trace = A.trace := by rfl

theorem partialTransposeLeft_comp (M : Matrix m m (Matrix n n R)) :
    partialTransposeLeft (comp m m n n R M) = comp m m n n R Mᵀ := by rfl

theorem partialTransposeRight_comp (M : Matrix m m (Matrix n n R)) :
    partialTransposeRight (comp m m n n R M) = comp m m n n R (M.map transpose) := by rfl

@[simp, grind =] theorem partialTransposeRight_partialTransposeLeft (A : Matrix (m × n) (m × n) R) :
    partialTransposeRight (partialTransposeLeft A) = Aᵀ := by rfl

@[simp, grind =] theorem partialTransposeLeft_partialTransposeRight (A : Matrix (m × n) (m × n) R) :
    partialTransposeLeft (partialTransposeRight A) = Aᵀ := by rfl

@[simp, grind =] theorem partialTransposeLeft_transpose (A : Matrix (m × n) (m × n) R) :
    partialTransposeLeft Aᵀ = partialTransposeRight A := by rfl

@[simp, grind =] theorem partialTransposeRight_transpose (A : Matrix (m × n) (m × n) R) :
    partialTransposeRight Aᵀ = partialTransposeLeft A := by rfl

theorem transpose_partialTransposeLeft (A : Matrix (m × n) (m × n) R) :
    (partialTransposeLeft A)ᵀ = partialTransposeRight A := by rfl

theorem transpose_partialTransposeRight (A : Matrix (m × n) (m × n) R) :
    (partialTransposeRight A)ᵀ = partialTransposeLeft A := by rfl

theorem posSemidef_partialTransposeRight_iff [CommRing R] [PartialOrder R] [StarRing R]
    {A : Matrix (m × n) (m × n) R} :
    (partialTransposeRight A).PosSemidef ↔ (partialTransposeLeft A).PosSemidef := by
  rw [← transpose_partialTransposeLeft, posSemidef_transpose_iff]

@[simp, grind =] theorem partialTransposeLeft_kronecker [Mul R] (X : Matrix m m R)
    (Y : Matrix n n R) : partialTransposeLeft (X ⊗ₖ Y) = Xᵀ ⊗ₖ Y := by rfl

@[simp, grind =] theorem partialTransposeRight_kronecker [Mul R] (X : Matrix m m R)
    (Y : Matrix n n R) : partialTransposeRight (X ⊗ₖ Y) = X ⊗ₖ Yᵀ := by rfl

@[simp, grind =] theorem partialTraceLeft_partialTransposeLeft [Fintype m] [AddCommMonoid R]
    (A : Matrix (m × n) (m × n) R) :
    (partialTransposeLeft A).partialTraceLeft = A.partialTraceLeft := by
  ext k l; simp [partialTraceLeft_apply]

@[simp, grind =] theorem partialTraceRight_partialTransposeLeft [Fintype n] [AddCommMonoid R]
    (A : Matrix (m × n) (m × n) R) :
    (partialTransposeLeft A).partialTraceRight = (A.partialTraceRight)ᵀ := by
  ext i j; simp [partialTraceRight_apply]

@[simp, grind =] theorem partialTraceLeft_partialTransposeRight [Fintype m] [AddCommMonoid R]
    (A : Matrix (m × n) (m × n) R) :
    (partialTransposeRight A).partialTraceLeft = (A.partialTraceLeft)ᵀ := by
  ext k l; simp [partialTraceLeft_apply]

@[simp, grind =] theorem partialTraceRight_partialTransposeRight [Fintype n] [AddCommMonoid R]
    (A : Matrix (m × n) (m × n) R) :
    (partialTransposeRight A).partialTraceRight = A.partialTraceRight := by
  ext i j; simp [partialTraceRight_apply]

end PartialTransposeBasic

section PartialTransposeLinearEquiv
variable (m n R α : Type*) [Semiring R] [AddCommMonoid α] [Module R α]

def partialTransposeLeftLinearEquiv :
    Matrix (m × n) (m × n) α ≃ₗ[R] Matrix (m × n) (m × n) α where
  toFun := partialTransposeLeft
  invFun := partialTransposeLeft
  left_inv := partialTransposeLeft_partialTransposeLeft
  right_inv := partialTransposeLeft_partialTransposeLeft
  map_add' := partialTransposeLeft_add
  map_smul' := partialTransposeLeft_smul

def partialTransposeRightLinearEquiv :
    Matrix (m × n) (m × n) α ≃ₗ[R] Matrix (m × n) (m × n) α where
  toFun := partialTransposeRight
  invFun := partialTransposeRight
  left_inv := partialTransposeRight_partialTransposeRight
  right_inv := partialTransposeRight_partialTransposeRight
  map_add' := partialTransposeRight_add
  map_smul' := partialTransposeRight_smul

variable {m n R α}

theorem partialTransposeLeftLinearEquiv_def :
    partialTransposeLeftLinearEquiv m n R α =
      { toFun := partialTransposeLeft, invFun := partialTransposeLeft,
        left_inv := partialTransposeLeft_partialTransposeLeft,
        right_inv := partialTransposeLeft_partialTransposeLeft,
        map_add' := partialTransposeLeft_add, map_smul' := partialTransposeLeft_smul } := by rfl

theorem partialTransposeRightLinearEquiv_def :
    partialTransposeRightLinearEquiv m n R α =
      { toFun := partialTransposeRight, invFun := partialTransposeRight,
        left_inv := partialTransposeRight_partialTransposeRight,
        right_inv := partialTransposeRight_partialTransposeRight,
        map_add' := partialTransposeRight_add, map_smul' := partialTransposeRight_smul } := by rfl

@[simp, grind =] theorem partialTransposeLeftLinearEquiv_apply (A : Matrix (m × n) (m × n) α) :
    partialTransposeLeftLinearEquiv m n R α A = partialTransposeLeft A := by rfl

@[simp, grind =] theorem partialTransposeLeftLinearEquiv_symm_apply (A : Matrix (m × n) (m × n) α) :
    (partialTransposeLeftLinearEquiv m n R α).symm A = partialTransposeLeft A := by rfl

@[simp, grind =] theorem partialTransposeRightLinearEquiv_apply (A : Matrix (m × n) (m × n) α) :
    partialTransposeRightLinearEquiv m n R α A = partialTransposeRight A := by rfl

@[simp, grind =]
theorem partialTransposeRightLinearEquiv_symm_apply (A : Matrix (m × n) (m × n) α) :
    (partialTransposeRightLinearEquiv m n R α).symm A = partialTransposeRight A := by rfl

end PartialTransposeLinearEquiv

section IsPPT

section Ring

variable {R m n : Type*} [Ring R] [PartialOrder R] [StarRing R]

def IsPPT (A : Matrix (m × n) (m × n) R) : Prop :=
  A.PosSemidef ∧ (partialTransposeLeft A).PosSemidef

theorem isPPT_def (A : Matrix (m × n) (m × n) R) :
    IsPPT A ↔ A.PosSemidef ∧ (partialTransposeLeft A).PosSemidef := by rfl

@[grind =] theorem isPPT_iff {A : Matrix (m × n) (m × n) R} :
    IsPPT A ↔ A.PosSemidef ∧ (partialTransposeLeft A).PosSemidef := by rfl

theorem IsPPT.posSemidef {A : Matrix (m × n) (m × n) R} (hA : IsPPT A) : A.PosSemidef := hA.1

theorem IsPPT.posSemidef_partialTransposeLeft {A : Matrix (m × n) (m × n) R} (hA : IsPPT A) :
    (partialTransposeLeft A).PosSemidef := hA.2

theorem IsPPT.partialTransposeLeft {A : Matrix (m × n) (m × n) R} (hA : IsPPT A) :
    IsPPT (partialTransposeLeft A) :=
  ⟨hA.2, by simpa only [partialTransposeLeft_partialTransposeLeft] using hA.1⟩

@[simp] theorem isPPT_partialTransposeLeft_iff {A : Matrix (m × n) (m × n) R} :
    IsPPT (partialTransposeLeft A) ↔ IsPPT A :=
  ⟨fun h ↦ by simpa only [partialTransposeLeft_partialTransposeLeft] using h.partialTransposeLeft,
    IsPPT.partialTransposeLeft⟩

theorem IsPPT.conjTranspose {A : Matrix (m × n) (m × n) R} (hA : IsPPT A) : IsPPT Aᴴ :=
  ⟨hA.1.conjTranspose, by simpa only [partialTransposeLeft_conjTranspose] using hA.2.conjTranspose⟩

protected theorem IsPPT.zero : IsPPT (0 : Matrix (m × n) (m × n) R) :=
  ⟨.zero, by simpa only [partialTransposeLeft_zero] using _root_.Matrix.PosSemidef.zero⟩

protected theorem IsPPT.one [StarOrderedRing R] [DecidableEq m] [DecidableEq n] :
    IsPPT (1 : Matrix (m × n) (m × n) R) :=
  ⟨.one, by simpa only [partialTransposeLeft_one] using _root_.Matrix.PosSemidef.one⟩

protected theorem IsPPT.add [AddLeftMono R] {A B : Matrix (m × n) (m × n) R}
    (hA : IsPPT A) (hB : IsPPT B) : IsPPT (A + B) :=
  ⟨hA.1.add hB.1, by simpa only [partialTransposeLeft_add] using hA.2.add hB.2⟩

protected theorem IsPPT.smul {α : Type*} [CommSemiring α] [PartialOrder α] [StarRing α]
    [StarOrderedRing α] [Algebra α R] [StarModule α R] [PosSMulMono α R]
    {A : Matrix (m × n) (m × n) R} (hA : IsPPT A) {c : α} (hc : 0 ≤ c) : IsPPT (c • A) :=
  ⟨hA.1.smul hc, by simpa only [partialTransposeLeft_smul] using hA.2.smul hc⟩

end Ring

section CommRing
variable {R m n : Type*} [CommRing R] [PartialOrder R] [StarRing R]

theorem IsPPT.posSemidef_partialTransposeRight {A : Matrix (m × n) (m × n) R} (hA : IsPPT A) :
    (partialTransposeRight A).PosSemidef :=
  posSemidef_partialTransposeRight_iff.mpr hA.2

theorem IsPPT.transpose {A : Matrix (m × n) (m × n) R} (hA : IsPPT A) : IsPPT Aᵀ :=
  ⟨hA.1.transpose,
    by rw [partialTransposeLeft_transpose]; exact hA.posSemidef_partialTransposeRight⟩

theorem IsPPT.partialTransposeRight {A : Matrix (m × n) (m × n) R} (hA : IsPPT A) :
    IsPPT (partialTransposeRight A) :=
  ⟨hA.posSemidef_partialTransposeRight,
    by rw [partialTransposeLeft_partialTransposeRight]; exact hA.1.transpose⟩

end CommRing

theorem IsPPT.kronecker {𝕜 m n : Type*} [RCLike 𝕜]
    {X : Matrix m m 𝕜} {Y : Matrix n n 𝕜} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    IsPPT (X ⊗ₖ Y) :=
  ⟨hX.kronecker hY, by rw [partialTransposeLeft_kronecker]; exact hX.transpose.kronecker hY⟩

end IsPPT

section BlockSwap

variable {R m n : Type*}

def blockSwap (A : Matrix (m × n) (m × n) R) : Matrix (n × m) (n × m) R :=
  A.submatrix Prod.swap Prod.swap

theorem blockSwap_def (A : Matrix (m × n) (m × n) R) :
    blockSwap A = A.submatrix Prod.swap Prod.swap := by rfl

@[simp, grind =] theorem blockSwap_apply (A : Matrix (m × n) (m × n) R) (p q : n × m) :
    blockSwap A p q = A p.swap q.swap := by rfl

@[simp, grind =] theorem blockSwap_blockSwap (A : Matrix (m × n) (m × n) R) :
    blockSwap (blockSwap A) = A := by ext ⟨i, k⟩ ⟨j, l⟩; rfl

@[simp, grind =] theorem blockSwap_zero [Zero R] :
    blockSwap (0 : Matrix (m × n) (m × n) R) = 0 := by rfl

@[simp, grind =] theorem blockSwap_one [Zero R] [One R] [DecidableEq m] [DecidableEq n] :
    blockSwap (1 : Matrix (m × n) (m × n) R) = 1 := by
  ext ⟨k, i⟩ ⟨l, j⟩; simp [_root_.Matrix.one_apply, and_comm]

@[simp, grind =] theorem blockSwap_add [Add R] (A B : Matrix (m × n) (m × n) R) :
    blockSwap (A + B) = blockSwap A + blockSwap B := by rfl

@[simp, grind =] theorem blockSwap_neg [Neg R] (A : Matrix (m × n) (m × n) R) :
    blockSwap (-A) = -blockSwap A := by rfl

@[simp, grind =] theorem blockSwap_sub [Sub R] (A B : Matrix (m × n) (m × n) R) :
    blockSwap (A - B) = blockSwap A - blockSwap B := by rfl

@[simp, grind =]
theorem blockSwap_smul {α : Type*} [SMul α R] (c : α) (A : Matrix (m × n) (m × n) R) :
    blockSwap (c • A) = c • blockSwap A := by rfl

theorem blockSwap_mul [Fintype m] [Fintype n] [Mul R] [AddCommMonoid R]
    (A B : Matrix (m × n) (m × n) R) :
    blockSwap (A * B) = blockSwap A * blockSwap B :=
  (submatrix_mul_equiv A B (Equiv.prodComm n m) (Equiv.prodComm n m) (Equiv.prodComm n m)).symm

@[simp, grind =] theorem blockSwap_conjTranspose [Star R] (A : Matrix (m × n) (m × n) R) :
    blockSwap Aᴴ = (blockSwap A)ᴴ := by rfl

@[simp, grind =] theorem blockSwap_transpose (A : Matrix (m × n) (m × n) R) :
    blockSwap Aᵀ = (blockSwap A)ᵀ := by rfl

theorem blockSwap_eq_kroneckerComm_mul [Semiring R] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix (m × n) (m × n) R) :
    blockSwap A = kroneckerComm R n m * A * kroneckerComm R m n :=
  (kroneckerComm_mul_mul_kroneckerComm A).symm

@[simp, grind =]
theorem trace_blockSwap [Fintype m] [Fintype n] [AddCommMonoid R]
    (A : Matrix (m × n) (m × n) R) :
    (blockSwap A).trace = A.trace := by
  simp [trace, Fintype.sum_prod_type, Finset.sum_comm (γ := n)]

@[simp, grind =]
theorem isHermitian_blockSwap_iff [Star R] {A : Matrix (m × n) (m × n) R} :
    (blockSwap A).IsHermitian ↔ A.IsHermitian :=
  ⟨fun h ↦ by rw [IsHermitian, ← blockSwap_blockSwap A, ← blockSwap_conjTranspose, h.eq],
    fun h ↦ by rw [IsHermitian, ← blockSwap_conjTranspose, h.eq]⟩

@[simp, grind =] theorem posSemidef_blockSwap_iff [Ring R] [PartialOrder R] [StarRing R]
    {A : Matrix (m × n) (m × n) R} : (blockSwap A).PosSemidef ↔ A.PosSemidef :=
  posSemidef_submatrix_equiv (Equiv.prodComm n m)

theorem PosSemidef.blockSwap [Ring R] [PartialOrder R] [StarRing R]
    {A : Matrix (m × n) (m × n) R} (hA : A.PosSemidef) : (blockSwap A).PosSemidef :=
  posSemidef_blockSwap_iff.mpr hA

@[simp, grind =] theorem posDef_blockSwap_iff [Ring R] [PartialOrder R] [StarRing R]
    {A : Matrix (m × n) (m × n) R} : (blockSwap A).PosDef ↔ A.PosDef := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix Prod.swap_injective⟩
  have h' := h.submatrix Prod.swap_injective
  rwa [← blockSwap_def, blockSwap_blockSwap] at h'

theorem PosDef.blockSwap [Ring R] [PartialOrder R] [StarRing R]
    {A : Matrix (m × n) (m × n) R} (hA : A.PosDef) : (blockSwap A).PosDef :=
  posDef_blockSwap_iff.mpr hA

@[simp, grind =] theorem blockSwap_kronecker [CommMagma R] (X : Matrix m m R) (Y : Matrix n n R) :
    blockSwap (X ⊗ₖ Y) = Y ⊗ₖ X := submatrix_swap_kronecker X Y

@[simp, grind =] theorem partialTraceLeft_blockSwap [Fintype n] [AddCommMonoid R]
    (A : Matrix (m × n) (m × n) R) : (blockSwap A).partialTraceLeft = A.partialTraceRight := by
  ext i j; simp [partialTraceLeft_apply, partialTraceRight_apply]

@[simp, grind =] theorem partialTraceRight_blockSwap [Fintype m] [AddCommMonoid R]
    (A : Matrix (m × n) (m × n) R) : (blockSwap A).partialTraceRight = A.partialTraceLeft := by
  ext k l; simp [partialTraceLeft_apply, partialTraceRight_apply]

theorem blockSwap_partialTransposeLeft (A : Matrix (m × n) (m × n) R) :
    blockSwap (partialTransposeLeft A) = partialTransposeRight (blockSwap A) := by rfl

theorem blockSwap_partialTransposeRight (A : Matrix (m × n) (m × n) R) :
    blockSwap (partialTransposeRight A) = partialTransposeLeft (blockSwap A) := by rfl

@[simp] theorem isPPT_blockSwap_iff [CommRing R] [PartialOrder R] [StarRing R]
    {A : Matrix (m × n) (m × n) R} : IsPPT (blockSwap A) ↔ IsPPT A := by
  rw [isPPT_def, isPPT_def, posSemidef_blockSwap_iff, ← blockSwap_partialTransposeRight,
    posSemidef_blockSwap_iff, posSemidef_partialTransposeRight_iff]

theorem IsPPT.blockSwap [CommRing R] [PartialOrder R] [StarRing R]
    {A : Matrix (m × n) (m × n) R} (hA : IsPPT A) : IsPPT (blockSwap A) :=
  isPPT_blockSwap_iff.mpr hA

end BlockSwap

section BlockSwapStarAlgEquiv
variable (m n R α : Type*) [Fintype m] [Fintype n] [AddCommMonoid α] [Mul α] [Star α] [SMul R α]

def blockSwapStarAlgEquiv :
    Matrix (m × n) (m × n) α ≃⋆ₐ[R] Matrix (n × m) (n × m) α where
  toFun := blockSwap
  invFun := blockSwap
  left_inv := blockSwap_blockSwap
  right_inv := blockSwap_blockSwap
  map_mul' := blockSwap_mul
  map_add' := blockSwap_add
  map_smul' := blockSwap_smul
  map_star' := blockSwap_conjTranspose

variable {m n R α}

theorem blockSwapStarAlgEquiv_def :
    blockSwapStarAlgEquiv m n R α =
      { toFun := blockSwap, invFun := blockSwap, left_inv := blockSwap_blockSwap,
        right_inv := blockSwap_blockSwap, map_mul' := blockSwap_mul, map_add' := blockSwap_add,
        map_smul' := blockSwap_smul, map_star' := blockSwap_conjTranspose } := by rfl

@[simp, grind =] theorem blockSwapStarAlgEquiv_apply (A : Matrix (m × n) (m × n) α) :
    blockSwapStarAlgEquiv m n R α A = blockSwap A := by rfl

@[simp, grind =] theorem blockSwapStarAlgEquiv_symm_apply (B : Matrix (n × m) (n × m) α) :
    (blockSwapStarAlgEquiv m n R α).symm B = blockSwap B := by rfl

end BlockSwapStarAlgEquiv

section TraceDominance

open scoped MatrixOrder

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

theorem PosSemidef.trace_smul_one_sub [DecidableEq n] {B : Matrix n n 𝕜} (hB : B.PosSemidef) :
    (B.trace • (1 : Matrix n n 𝕜) - B).PosSemidef := by
  let ev := hB.1.eigenvalues
  let U : Matrix n n 𝕜 := hB.1.eigenvectorUnitary
  have htr : B.trace = ∑ j : n, (ev j : 𝕜) := by
    conv_lhs =>
      rw [hB.1.spectral_theorem, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
        Unitary.coe_star_mul_self, _root_.Matrix.one_mul, trace_diagonal]
    rfl
  have hu : U * Uᴴ = 1 := Unitary.coe_mul_star_self hB.1.eigenvectorUnitary
  have hconst : diagonal (fun _ : n ↦ ∑ j : n, (ev j : 𝕜)) =
      (∑ j : n, (ev j : 𝕜)) • (1 : Matrix n n 𝕜) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hsmul : (∑ j : n, (ev j : 𝕜)) • (1 : Matrix n n 𝕜) =
      U * diagonal (fun _ : n ↦ ∑ j : n, (ev j : 𝕜)) * Uᴴ := by
    rw [hconst, _root_.Matrix.mul_smul, _root_.Matrix.smul_mul, _root_.Matrix.mul_one, hu]
  have hsub_diag : (diagonal fun _ : n ↦ ∑ j : n, (ev j : 𝕜)) - diagonal (RCLike.ofReal ∘ ev) =
      diagonal fun i : n ↦ ((∑ j : n, ev j - ev i : ℝ) : 𝕜) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hdiag : (diagonal fun i : n ↦ ((∑ j : n, ev j - ev i : ℝ) : 𝕜)).PosSemidef := by
    refine _root_.Matrix.PosSemidef.diagonal fun i ↦ RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr ?_)
    exact Finset.single_le_sum (fun j _ ↦ hB.eigenvalues_nonneg j) (Finset.mem_univ i)
  have heq : B.trace • (1 : Matrix n n 𝕜) - B =
      U * diagonal (fun i : n ↦ ((∑ j : n, ev j - ev i : ℝ) : 𝕜)) * Uᴴ := by
    calc
      B.trace • (1 : Matrix n n 𝕜) - B
        = (∑ j : n, (ev j : 𝕜)) • (1 : Matrix n n 𝕜) -
            U * diagonal (RCLike.ofReal ∘ ev) * Uᴴ := by
          rw [htr]; congr 1
          rw [hB.1.spectral_theorem, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
      _ = U * diagonal (fun i : n ↦ ((∑ j : n, ev j - ev i : ℝ) : 𝕜)) * Uᴴ := by
          rw [hsmul, ← _root_.Matrix.sub_mul, ← _root_.Matrix.mul_sub, hsub_diag]
  rw [heq]
  exact hdiag.mul_mul_conjTranspose_same U

theorem PosSemidef.trace_smul_one_sub_partialTraceLeft [DecidableEq n]
    {A : Matrix (m × n) (m × n) 𝕜} (hA : A.PosSemidef) :
    (A.trace • (1 : Matrix n n 𝕜) - A.partialTraceLeft).PosSemidef := by
  simpa only [trace_partialTraceLeft] using PosSemidef.trace_smul_one_sub hA.partialTraceLeft

theorem PosSemidef.trace_smul_one_sub_partialTraceRight [DecidableEq m]
    {A : Matrix (m × n) (m × n) 𝕜} (hA : A.PosSemidef) :
    (A.trace • (1 : Matrix m m 𝕜) - A.partialTraceRight).PosSemidef := by
  simpa only [trace_partialTraceRight] using PosSemidef.trace_smul_one_sub hA.partialTraceRight

theorem PosSemidef.trace_smul_one_sub_one_kronecker_partialTraceLeft
    [DecidableEq m] [DecidableEq n] {A : Matrix (m × n) (m × n) 𝕜} (hA : A.PosSemidef) :
    (A.trace • (1 : Matrix (m × n) (m × n) 𝕜) -
      (1 : Matrix m m 𝕜) ⊗ₖ A.partialTraceLeft).PosSemidef := by
  have h := (_root_.Matrix.PosSemidef.one (n := m) (R := 𝕜)).kronecker
    (PosSemidef.trace_smul_one_sub_partialTraceLeft hA)
  have heq : (1 : Matrix m m 𝕜) ⊗ₖ (A.trace • (1 : Matrix n n 𝕜) - A.partialTraceLeft) =
      A.trace • (1 : Matrix (m × n) (m × n) 𝕜) - (1 : Matrix m m 𝕜) ⊗ₖ A.partialTraceLeft := by
    ext ⟨i, k⟩ ⟨j, l⟩
    by_cases hi : i = j <;> by_cases hk : k = l <;> simp [hi, hk]
  rwa [heq] at h

theorem PosSemidef.trace_smul_one_sub_partialTraceRight_kronecker_one
    [DecidableEq m] [DecidableEq n] {A : Matrix (m × n) (m × n) 𝕜} (hA : A.PosSemidef) :
    (A.trace • (1 : Matrix (m × n) (m × n) 𝕜) -
      A.partialTraceRight ⊗ₖ (1 : Matrix n n 𝕜)).PosSemidef := by
  have h := (PosSemidef.trace_smul_one_sub_partialTraceRight hA).kronecker
    (_root_.Matrix.PosSemidef.one (n := n) (R := 𝕜))
  have heq : (A.trace • (1 : Matrix m m 𝕜) - A.partialTraceRight) ⊗ₖ (1 : Matrix n n 𝕜) =
      A.trace • (1 : Matrix (m × n) (m × n) 𝕜) - A.partialTraceRight ⊗ₖ (1 : Matrix n n 𝕜) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    by_cases hi : i = j <;> by_cases hk : k = l <;> simp [hi, hk]
  rwa [heq] at h

end TraceDominance

section ChoiRightBounds

open scoped MatrixOrder

variable {𝕜 m n : Type*} [RCLike 𝕜] [Finite m] [Fintype n]

omit [Finite m] in
private lemma posSemidef_choi_rankOne_sign [DecidableEq n] (s : 𝕜) (hs_star : star s = s)
    (hs_sq : s * s = 1) (v : m × n → 𝕜) :
    ((partialTransposeLeft (vecMulVec v (star v))).partialTraceRight ⊗ₖ (1 : Matrix n n 𝕜) +
      s • partialTransposeLeft (vecMulVec v (star v))).PosSemidef := by
  let w : n → n → m × n → 𝕜 := fun a b p ↦
    (if p.2 = a then star (v (p.1, b)) else 0) + s * (if p.2 = b then star (v (p.1, a)) else 0)
  have hsum : (∑ a : n, ∑ b : n, vecMulVec (w a b) (star (w a b))).PosSemidef :=
    posSemidef_sum _ fun a _ ↦ posSemidef_sum _ fun b _ ↦ posSemidef_vecMulVec_self_star (w a b)
  have heq : ∑ a : n, ∑ b : n, vecMulVec (w a b) (star (w a b)) =
      (2 : ℝ) • ((partialTransposeLeft (vecMulVec v (star v))).partialTraceRight ⊗ₖ
        (1 : Matrix n n 𝕜) + s • partialTransposeLeft (vecMulVec v (star v))) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [_root_.Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, w, star_add, star_mul',
      hs_star, apply_ite star, star_star, star_zero]
    have h1 : (∑ a : n, ∑ b : n,
        (if k = a then star (v (i, b)) else 0) * (if l = a then v (j, b) else 0)) =
        if k = l then ∑ b : n, v (j, b) * star (v (i, b)) else 0 := by
      simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      by_cases hkl : k = l
      · subst hkl; simp only [↓reduceIte]; exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
      · simp [hkl]
    have h2 : (∑ a : n, ∑ b : n,
        (if k = a then star (v (i, b)) else 0) * (s * if l = b then v (j, a) else 0)) =
        s * (v (j, k) * star (v (i, l))) := by
      simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      ring
    have h3 : (∑ a : n, ∑ b : n,
        (s * if k = b then star (v (i, a)) else 0) * (if l = a then v (j, b) else 0)) =
        s * (v (j, k) * star (v (i, l))) := by
      rw [Finset.sum_comm]
      simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      ring
    have h4 : (∑ a : n, ∑ b : n,
        (s * if k = b then star (v (i, a)) else 0) * (s * if l = b then v (j, a) else 0)) =
        if k = l then ∑ b : n, v (j, b) * star (v (i, b)) else 0 := by
      rw [Finset.sum_comm]
      have hss : ∀ x y : 𝕜, (s * x) * (s * y) = x * y := fun x y ↦ by
        calc (s * x) * (s * y) = (s * s) * (x * y) := by ring
          _ = x * y := by rw [hs_sq, one_mul]
      simp only [hss]
      exact h1
    have hexp : (∑ a : n, ∑ b : n,
        ((if k = a then star (v (i, b)) else 0) + s * if k = b then star (v (i, a)) else 0) *
          ((if l = a then v (j, b) else 0) + s * if l = b then v (j, a) else 0)) =
        2 * ((if k = l then ∑ b : n, v (j, b) * star (v (i, b)) else 0) +
          s * (v (j, k) * star (v (i, l)))) := by
      simp only [add_mul, mul_add, Finset.sum_add_distrib, h1, h2, h3, h4]
      ring
    rw [hexp]
    simp only [_root_.Matrix.smul_apply, _root_.Matrix.add_apply, kronecker_apply,
      partialTraceRight_apply, partialTransposeLeft_apply, vecMulVec_apply, Pi.star_apply,
      _root_.Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul, two_mul]
  rw [heq] at hsum
  simpa [smul_smul] using hsum.smul (a := (2⁻¹ : ℝ)) (by positivity)

private lemma posSemidef_choi_sign [DecidableEq n] (s : 𝕜) (hs_star : star s = s)
    (hs_sq : s * s = 1) {A : Matrix (m × n) (m × n) 𝕜} (hA : A.PosSemidef) :
    ((partialTransposeLeft A).partialTraceRight ⊗ₖ (1 : Matrix n n 𝕜) +
      s • partialTransposeLeft A).PosSemidef := by
  have := Fintype.ofFinite m
  obtain ⟨C, hC⟩ : ∃ C : Matrix (m × n) (m × n) 𝕜, A = star C * C := by
    classical
    exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  let D : Matrix (m × n) (m × n) 𝕜 := Cᴴ
  have hAD : A = ∑ r : m × n, vecMulVec (fun p ↦ D p r) (star fun p ↦ D p r) := by
    rw [hC, star_eq_conjTranspose]
    ext p q
    simp [D, _root_.Matrix.mul_apply, _root_.Matrix.sum_apply, vecMulVec_apply]
  have hlin : ((partialTransposeLeft A).partialTraceRight ⊗ₖ (1 : Matrix n n 𝕜) +
      s • partialTransposeLeft A) =
      ∑ r : m × n,
        ((partialTransposeLeft (vecMulVec (fun p ↦ D p r) (star fun p ↦ D p r))).partialTraceRight
          ⊗ₖ (1 : Matrix n n 𝕜) +
          s • partialTransposeLeft (vecMulVec (fun p ↦ D p r) (star fun p ↦ D p r))) := by
    rw [hAD]
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [_root_.Matrix.sum_apply, _root_.Matrix.add_apply, _root_.Matrix.smul_apply,
      kronecker_apply, partialTraceRight_apply, partialTransposeLeft_apply, Finset.sum_add_distrib,
      Finset.smul_sum, Finset.sum_mul]
    rw [add_left_inj, Finset.sum_comm]
  rw [hlin]
  exact posSemidef_sum _ fun r _ ↦
    posSemidef_choi_rankOne_sign s hs_star hs_sq (fun p ↦ D p r)

theorem PosSemidef.partialTraceRight_partialTransposeLeft_kronecker_one_sub [DecidableEq n]
    {A : Matrix (m × n) (m × n) 𝕜} (hA : A.PosSemidef) :
    ((partialTransposeLeft A).partialTraceRight ⊗ₖ (1 : Matrix n n 𝕜) -
      partialTransposeLeft A).PosSemidef := by
  simpa [sub_eq_add_neg] using
    posSemidef_choi_sign (-1 : 𝕜) (by simp) (by norm_num) hA

theorem PosSemidef.partialTraceRight_partialTransposeLeft_kronecker_one_add [DecidableEq n]
    {A : Matrix (m × n) (m × n) 𝕜} (hA : A.PosSemidef) :
    ((partialTransposeLeft A).partialTraceRight ⊗ₖ (1 : Matrix n n 𝕜) +
      partialTransposeLeft A).PosSemidef := by
  simpa using posSemidef_choi_sign (1 : 𝕜) (by simp) (by norm_num) hA

theorem IsPPT.partialTraceRight_kronecker_one_sub [DecidableEq n]
    {A : Matrix (m × n) (m × n) 𝕜} (hA : IsPPT A) :
    (A.partialTraceRight ⊗ₖ (1 : Matrix n n 𝕜) - A).PosSemidef := by
  simpa only [partialTransposeLeft_partialTransposeLeft] using
    PosSemidef.partialTraceRight_partialTransposeLeft_kronecker_one_sub
      hA.posSemidef_partialTransposeLeft

theorem IsPPT.partialTraceRight_kronecker_one_add [DecidableEq n]
    {A : Matrix (m × n) (m × n) 𝕜} (hA : IsPPT A) :
    (A.partialTraceRight ⊗ₖ (1 : Matrix n n 𝕜) + A).PosSemidef := by
  simpa only [partialTransposeLeft_partialTransposeLeft] using
    PosSemidef.partialTraceRight_partialTransposeLeft_kronecker_one_add
      hA.posSemidef_partialTransposeLeft

end ChoiRightBounds

section ChoiLeftBounds

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Finite n]

theorem PosSemidef.one_kronecker_partialTraceLeft_partialTransposeLeft_sub [DecidableEq m]
    {A : Matrix (m × n) (m × n) 𝕜} (hA : A.PosSemidef) :
    ((1 : Matrix m m 𝕜) ⊗ₖ (partialTransposeLeft A).partialTraceLeft -
      partialTransposeLeft A).PosSemidef := by
  have := Fintype.ofFinite n
  have h := (PosSemidef.blockSwap
    (PosSemidef.partialTraceRight_partialTransposeLeft_kronecker_one_sub
      (PosSemidef.blockSwap hA))).transpose
  rwa [← blockSwap_partialTransposeRight, partialTraceRight_blockSwap,
    partialTraceLeft_partialTransposeRight, blockSwap_sub, blockSwap_kronecker,
    blockSwap_blockSwap, transpose_sub, transpose_kronecker, transpose_one, transpose_transpose,
    transpose_partialTransposeRight, ← partialTraceLeft_partialTransposeLeft] at h

theorem PosSemidef.one_kronecker_partialTraceLeft_partialTransposeLeft_add [DecidableEq m]
    {A : Matrix (m × n) (m × n) 𝕜} (hA : A.PosSemidef) :
    ((1 : Matrix m m 𝕜) ⊗ₖ (partialTransposeLeft A).partialTraceLeft +
      partialTransposeLeft A).PosSemidef := by
  have := Fintype.ofFinite n
  have h := (PosSemidef.blockSwap
    (PosSemidef.partialTraceRight_partialTransposeLeft_kronecker_one_add
      (PosSemidef.blockSwap hA))).transpose
  rwa [← blockSwap_partialTransposeRight, partialTraceRight_blockSwap,
    partialTraceLeft_partialTransposeRight, blockSwap_add, blockSwap_kronecker,
    blockSwap_blockSwap, transpose_add, transpose_kronecker, transpose_one, transpose_transpose,
    transpose_partialTransposeRight, ← partialTraceLeft_partialTransposeLeft] at h

theorem IsPPT.one_kronecker_partialTraceLeft_sub [DecidableEq m]
    {A : Matrix (m × n) (m × n) 𝕜} (hA : IsPPT A) :
    ((1 : Matrix m m 𝕜) ⊗ₖ A.partialTraceLeft - A).PosSemidef := by
  simpa only [partialTransposeLeft_partialTransposeLeft] using
    PosSemidef.one_kronecker_partialTraceLeft_partialTransposeLeft_sub
      hA.posSemidef_partialTransposeLeft

theorem IsPPT.one_kronecker_partialTraceLeft_add [DecidableEq m]
    {A : Matrix (m × n) (m × n) 𝕜} (hA : IsPPT A) :
    ((1 : Matrix m m 𝕜) ⊗ₖ A.partialTraceLeft + A).PosSemidef := by
  simpa only [partialTransposeLeft_partialTransposeLeft] using
    PosSemidef.one_kronecker_partialTraceLeft_partialTransposeLeft_add
      hA.posSemidef_partialTransposeLeft

end ChoiLeftBounds

section Witnesses

def maxEntangledFinTwo (R : Type*) [Semiring R] : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
  vecMulVec (fun p : Fin 2 × Fin 2 ↦ if p.1 = p.2 then 1 else 0)
    (fun p : Fin 2 × Fin 2 ↦ if p.1 = p.2 then 1 else 0)

theorem maxEntangledFinTwo_def (R : Type*) [Semiring R] :
    maxEntangledFinTwo R =
      vecMulVec (fun p : Fin 2 × Fin 2 ↦ if p.1 = p.2 then 1 else 0)
        (fun p : Fin 2 × Fin 2 ↦ if p.1 = p.2 then 1 else 0) := by rfl

@[simp, grind =] theorem maxEntangledFinTwo_apply {R : Type*} [Semiring R] (p q : Fin 2 × Fin 2) :
    maxEntangledFinTwo R p q =
      (if p.1 = p.2 then 1 else 0) * (if q.1 = q.2 then 1 else 0) := by rfl

@[simp, grind =] theorem partialTraceLeft_maxEntangledFinTwo (R : Type*) [Semiring R] :
    (maxEntangledFinTwo R).partialTraceLeft = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [partialTraceLeft_apply]

@[simp, grind =] theorem partialTraceRight_maxEntangledFinTwo (R : Type*) [Semiring R] :
    (maxEntangledFinTwo R).partialTraceRight = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [partialTraceRight_apply]

section RCLike
variable {𝕜 : Type*} [RCLike 𝕜]

theorem posSemidef_maxEntangledFinTwo : (maxEntangledFinTwo 𝕜).PosSemidef := by
  let v : Fin 2 × Fin 2 → 𝕜 := fun p ↦ if p.1 = p.2 then 1 else 0
  have hv : star v = v := by ext p; simp [v, apply_ite star]
  have heq : maxEntangledFinTwo 𝕜 = vecMulVec v (star v) := by rw [hv]; rfl
  rw [heq]; exact posSemidef_vecMulVec_self_star v

theorem not_posSemidef_partialTransposeLeft_maxEntangledFinTwo :
    ¬ (partialTransposeLeft (maxEntangledFinTwo 𝕜)).PosSemidef := by
  intro h
  let x : Fin 2 × Fin 2 → 𝕜 := fun p ↦
    if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
  have hx := h.dotProduct_mulVec_nonneg x
  have hval : star x ⬝ᵥ (partialTransposeLeft (maxEntangledFinTwo 𝕜) *ᵥ x) = (-2 : 𝕜) := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      partialTransposeLeft_apply, maxEntangledFinTwo_apply, Pi.star_apply, x]
    norm_num [Prod.ext_iff]
  rw [hval, RCLike.nonneg_iff] at hx
  have hre : RCLike.re (-2 : 𝕜) = -2 := by simp
  linarith [hx.1]

theorem not_isPPT_maxEntangledFinTwo : ¬ IsPPT (maxEntangledFinTwo 𝕜) :=
  fun h ↦ not_posSemidef_partialTransposeLeft_maxEntangledFinTwo h.posSemidef_partialTransposeLeft

theorem not_posSemidef_one_kronecker_partialTraceLeft_sub_maxEntangledFinTwo :
    ¬ ((1 : Matrix (Fin 2) (Fin 2) 𝕜) ⊗ₖ (maxEntangledFinTwo 𝕜).partialTraceLeft -
      maxEntangledFinTwo 𝕜).PosSemidef := by
  intro h
  let x : Fin 2 × Fin 2 → 𝕜 := fun p ↦ if p.1 = p.2 then 1 else 0
  have hx := h.dotProduct_mulVec_nonneg x
  rw [partialTraceLeft_maxEntangledFinTwo, one_kronecker_one] at hx
  have hval : star x ⬝ᵥ (((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) -
      maxEntangledFinTwo 𝕜) *ᵥ x) = (-2 : 𝕜) := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply, x]
    norm_num
  rw [hval, RCLike.nonneg_iff] at hx
  have hre : RCLike.re (-2 : 𝕜) = -2 := by simp
  linarith [hx.1]

end RCLike

end Witnesses

end PaperLib.Matrix
