/-
Copyright (c) 2026 TJHeeringa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: TJHeeringa (Mathlib PR #37297); PhysProof compatibility update
-/

import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Schur product theorem compatibility import — Mathlib 4.36 supplies the Schur product theorem from PR #37297. -/

namespace PhysProof.SchurHadamard

open Matrix
open scoped Kronecker

variable {R m n : Type*}

theorem dotProduct_hadamard_mulVec_eq_kronecker
    [NonUnitalNonAssocSemiring R] [DecidableEq m] [DecidableEq n] [Fintype m] [Fintype n]
    (x : m → R) (A B : Matrix m n R) (x' : n → R) :
    x ⬝ᵥ (A ⊙ B) *ᵥ x' =
      vec (diagonal x) ⬝ᵥ (A ⊗ₖ B) *ᵥ vec (diagonal x') := by
  simp [diagonal, mulVec, dotProduct, Fintype.sum_prod_type]

theorem star_dotProduct_hadamard_mulVec_eq_kronecker
    [NonUnitalNonAssocSemiring R] [StarRing R]
    [DecidableEq m] [DecidableEq n] [Fintype m] [Fintype n]
    (x : m → R) (A B : Matrix m n R) (x' : n → R) :
    star x ⬝ᵥ (A ⊙ B) *ᵥ x' =
      star (vec (diagonal x)) ⬝ᵥ (A ⊗ₖ B) *ᵥ vec (diagonal x') := by
  rw [dotProduct_hadamard_mulVec_eq_kronecker, ← map_diagonal_star, star_vec]

end PhysProof.SchurHadamard
