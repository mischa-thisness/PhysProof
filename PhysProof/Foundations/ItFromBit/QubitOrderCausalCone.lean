import PhysProof.Foundations.ItFromBit.BlochBallQuantumEquiv
import PhysProof.Foundations.Pregeometry.AlexandrovZeeman
import PhysProof.Physics.QFT.Axioms.MinkowskiCausal
import PhysProof.Foundations.Metatheory.StatementCoupling

/-! Qubit Weight Order and Causal Cone — 2x2 Hermitian order equals 4D CausalPrecedes; k-ball weights give (k+1)D cones (Lorentz-affine, k ≥ 2). Why this cone is physical spacetime stays open; no 3D space claim; L07 unchanged. -/

noncomputable section

namespace PhysProof.ItFromBit

open Finset Matrix PhysProof.Pregeometry.AlexandrovZeeman PhysProof.Quantum.Pauli
open scoped BigOperators ComplexOrder MatrixOrder

section PauliHermitianCone

def pauliMatrix (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (x 0 : ℂ) • 1 + (x 1 : ℂ) • σX + (x 2 : ℂ) • σY + (x 3 : ℂ) • σZ

def pauliCoords (H : HermitianMat (Fin 2) ℂ) : Fin 4 → ℝ :=
  ![H.mat.trace.re / 2, (σX * H.mat).trace.re / 2,
    (σY * H.mat).trace.re / 2, (σZ * H.mat).trace.re / 2]

def pauliHermitian : (Fin 4 → ℝ) ≃ₗ[ℝ] HermitianMat (Fin 2) ℂ where
  toFun x := ⟨pauliMatrix x, by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [pauliMatrix, σX, σY, σZ, Matrix.conjTranspose_apply]⟩
  invFun := pauliCoords
  map_add' x y := by
    apply HermitianMat.ext
    change pauliMatrix (x + y) = pauliMatrix x + pauliMatrix y
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [pauliMatrix, σX, σY, σZ] <;> ring
  map_smul' c x := by
    apply HermitianMat.ext
    change pauliMatrix (c • x) = (c : ℂ) • pauliMatrix x
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [pauliMatrix, σX, σY, σZ] <;> ring
  left_inv x := by
    ext i
    fin_cases i <;>
      simp [pauliCoords, pauliMatrix, Matrix.trace_fin_two, σX, σY, σZ, Matrix.vecMul,
        dotProduct]
    ring
  right_inv H := by
    have h01 : H.mat 0 1 = star (H.mat 1 0) := (H.H.apply 0 1).symm
    have hi0 : (H.mat 0 0).im = 0 := by
      have := congrArg Complex.im (H.H.apply 0 0)
      simp at this
      linarith
    have hi1 : (H.mat 1 1).im = 0 := by
      have := congrArg Complex.im (H.H.apply 1 1)
      simp at this
      linarith
    apply HermitianMat.ext
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [pauliMatrix, pauliCoords, Matrix.trace_fin_two, σX, σY, σZ, Matrix.vecMul,
        dotProduct, h01, hi0, hi1] <;> linarith

theorem pauliMatrix_eq_effectMatrix (x : Fin 4 → ℝ) :
    pauliMatrix x = effectMatrix (x 0) (fun i : Fin 3 => x i.succ) := by
  sorry

theorem pauliMatrix_trace (x : Fin 4 → ℝ) :
    (pauliMatrix x).trace = ((2 * x 0 : ℝ) : ℂ) := by
  sorry

theorem pauliMatrix_det (x : Fin 4 → ℝ) :
    (pauliMatrix x).det = ((-minkowskiQuad x : ℝ) : ℂ) := by
  sorry

theorem pauliMatrix_posSemidef_iff_causal (x : Fin 4 → ℝ) :
    (pauliMatrix x).PosSemidef ↔ CausalPrecedes (0 : Fin 4 → ℝ) x := by
  sorry

theorem pauliMatrix_sub_posSemidef_iff_causalPrecedes (x y : Fin 4 → ℝ) :
    (pauliMatrix y - pauliMatrix x).PosSemidef ↔ CausalPrecedes x y := by
  sorry

theorem pauliHermitian_le_iff_causalPrecedes (x y : Fin 4 → ℝ) :
    pauliHermitian x ≤ pauliHermitian y ↔ CausalPrecedes x y := by
  sorry

theorem hermitianMat_le_iff_causalPrecedes (X Y : HermitianMat (Fin 2) ℂ) :
    X ≤ Y ↔ CausalPrecedes (pauliHermitian.symm X) (pauliHermitian.symm Y) := by
  sorry

theorem causalPrecedes_4d_iff_minkowskiPrecedes (x y : Fin 4 → ℝ) :
    CausalPrecedes x y ↔ PhysProof.MinkowskiPrecedes x y := by
  sorry

theorem pauliMatrix_sub_posSemidef_iff_minkowskiPrecedes (x y : Fin 4 → ℝ) :
    (pauliMatrix y - pauliMatrix x).PosSemidef ↔ PhysProof.MinkowskiPrecedes x y := by
  sorry

theorem pauliMatrix_sub_posDef_iff_chronological (x y : Fin 4 → ℝ) :
    (pauliMatrix y - pauliMatrix x).PosDef ↔ Chronological x y := by
  sorry

theorem pauliMatrix_sub_futureNull_iff (x y : Fin 4 → ℝ) :
    IsFutureNull (y - x) ↔
      (pauliMatrix y - pauliMatrix x).PosSemidef ∧
        pauliMatrix y ≠ pauliMatrix x ∧
        (pauliMatrix y - pauliMatrix x).det = 0 := by
  sorry

theorem pauliMatrix_sub_posSemidef_iff_state_expectation_le (x y : Fin 4 → ℝ) :
    (pauliMatrix y - pauliMatrix x).PosSemidef ↔
      ∀ ρ : (quantum (Fin 2)).states,
        (pauliMatrix x * (ρ : Matrix (Fin 2) (Fin 2) ℂ)).trace.re ≤
          (pauliMatrix y * (ρ : Matrix (Fin 2) (Fin 2) ℂ)).trace.re := by
  sorry

end PauliHermitianCone

section HermitianOrderRigidity

theorem pauliMatrix_posSemidef_bijection_iff_lorentz_affine
    (f : (Fin 4 → ℝ) → (Fin 4 → ℝ)) :
    (Function.Bijective f ∧
        ∀ x y, (pauliMatrix y - pauliMatrix x).PosSemidef ↔
          (pauliMatrix (f y) - pauliMatrix (f x)).PosSemidef) ↔
      ∃ lam : ℝ, 0 < lam ∧
        ∃ Λ : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ),
          IsOrthochronousLorentz Λ.toLinearMap ∧
          ∃ a : Fin 4 → ℝ, ∀ x, f x = lam • Λ x + a := by
  sorry

theorem hermitian_order_bijection_iff_lorentz_affine
    (Φ : HermitianMat (Fin 2) ℂ → HermitianMat (Fin 2) ℂ) :
    (Function.Bijective Φ ∧ ∀ X Y, X ≤ Y ↔ Φ X ≤ Φ Y) ↔
      ∃ lam : ℝ, 0 < lam ∧
        ∃ Λ : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ),
          IsOrthochronousLorentz Λ.toLinearMap ∧
          ∃ A : HermitianMat (Fin 2) ℂ,
            ∀ X, Φ X = lam • pauliHermitian (Λ (pauliHermitian.symm X)) + A := by
  sorry

theorem hermitian_order_bijection_iff_det_preserving_affine
    (Φ : HermitianMat (Fin 2) ℂ → HermitianMat (Fin 2) ℂ) :
    (Function.Bijective Φ ∧ ∀ X Y, X ≤ Y ↔ Φ X ≤ Φ Y) ↔
      ∃ lam : ℝ, 0 < lam ∧
        ∃ T : HermitianMat (Fin 2) ℂ ≃ₗ[ℝ] HermitianMat (Fin 2) ℂ,
          (∀ X, (T X).mat.det = X.mat.det) ∧
          0 < (T 1).mat.trace.re ∧
          ∃ A : HermitianMat (Fin 2) ℂ,
            ∀ X, Φ X = lam • T X + A := by
  sorry

theorem hermitian_posDef_bijection_iff_lorentz_affine
    (Φ : HermitianMat (Fin 2) ℂ → HermitianMat (Fin 2) ℂ) :
    (Function.Bijective Φ ∧
        ∀ X Y, (Y.mat - X.mat).PosDef ↔ ((Φ Y).mat - (Φ X).mat).PosDef) ↔
      ∃ lam : ℝ, 0 < lam ∧
        ∃ Λ : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ),
          IsOrthochronousLorentz Λ.toLinearMap ∧
          ∃ A : HermitianMat (Fin 2) ℂ,
            ∀ X, Φ X = lam • pauliHermitian (Λ (pauliHermitian.symm X)) + A := by
  sorry

end HermitianOrderRigidity

section GeneralBallCausalCone

def ballCoordEquiv (k : ℕ) : (ℝ × E k) ≃ₗ[ℝ] (Fin (k + 1) → ℝ) where
  toFun p := Fin.cons p.1 (fun i : Fin k => p.2 i)
  invFun x := (x 0, WithLp.toLp 2 (fun i : Fin k => x i.succ))
  map_add' p q := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  map_smul' c p := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  left_inv p := by
    apply Prod.ext
    · simp
    · ext i
      simp
  right_inv x := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp

def ballWeight (k : ℕ) : (Fin (k + 1) → ℝ) →ₗ[ℝ] ((ball k).states → ℝ) :=
  (ballReading k).comp
    ((LinearEquiv.prodComm ℝ ℝ (E k)).toLinearMap.comp (ballCoordEquiv k).symm.toLinearMap)

def ballWeightEquiv (k : ℕ) : (Fin (k + 1) → ℝ) ≃ₗ[ℝ] (ball k).readings :=
  (((ballCoordEquiv k).symm.trans (LinearEquiv.prodComm ℝ ℝ (E k))).trans
    (LinearEquiv.ofInjective (ballReading k) (ballReading_injective k))).trans
    (LinearEquiv.ofEq _ _ (ballReading_range k))

theorem ballReading_le_iff_norm_le (k : ℕ) (p q : ℝ × E k) :
    (∀ ω : (ball k).states, ballReading k (p.2, p.1) ω ≤ ballReading k (q.2, q.1) ω) ↔
      ‖q.2 - p.2‖ ≤ q.1 - p.1 := by
  sorry

theorem norm_le_iff_causalPrecedes (k : ℕ) (p q : ℝ × E k) :
    ‖q.2 - p.2‖ ≤ q.1 - p.1 ↔ CausalPrecedes (ballCoordEquiv k p) (ballCoordEquiv k q) := by
  sorry

theorem ballWeight_le_iff_causalPrecedes (k : ℕ) (x y : Fin (k + 1) → ℝ) :
    (∀ ω : (ball k).states, ballWeight k x ω ≤ ballWeight k y ω) ↔ CausalPrecedes x y := by
  sorry

theorem ballWeight_lt_iff_chronological (k : ℕ) (x y : Fin (k + 1) → ℝ) :
    (∀ ω : (ball k).states, ballWeight k x ω < ballWeight k y ω) ↔ Chronological x y := by
  sorry

theorem ballWeight_three_eq_pauli_trace (x : Fin 4 → ℝ) (ω : (ball 3).states) :
    ballWeight 3 x ω =
      (pauliMatrix x * (ballIsQubit.toEquiv ω : Matrix (Fin 2) (Fin 2) ℂ)).trace.re := by
  sorry

theorem ballWeight_three_le_iff_posSemidef (x y : Fin 4 → ℝ) :
    (∀ ω : (ball 3).states, ballWeight 3 x ω ≤ ballWeight 3 y ω) ↔
      (pauliMatrix y - pauliMatrix x).PosSemidef := by
  sorry

theorem ballWeight_order_bijection_iff_lorentz_affine {k : ℕ} (hk : 2 ≤ k)
    (f : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)) :
    (Function.Bijective f ∧
        ∀ x y, (∀ ω : (ball k).states, ballWeight k x ω ≤ ballWeight k y ω) ↔
          (∀ ω : (ball k).states, ballWeight k (f x) ω ≤ ballWeight k (f y) ω)) ↔
      ∃ lam : ℝ, 0 < lam ∧
        ∃ Λ : (Fin (k + 1) → ℝ) ≃ₗ[ℝ] (Fin (k + 1) → ℝ),
          IsOrthochronousLorentz Λ.toLinearMap ∧
          ∃ a : Fin (k + 1) → ℝ, ∀ x, f x = lam • Λ x + a := by
  sorry

theorem ballReadings_order_bijection_iff_lorentz_affine {k : ℕ} (hk : 2 ≤ k)
    (Φ : (ball k).readings → (ball k).readings) :
    (Function.Bijective Φ ∧
        ∀ f g : (ball k).readings,
          (∀ ω : (ball k).states,
            (f : (ball k).states → ℝ) ω ≤ (g : (ball k).states → ℝ) ω) ↔
          (∀ ω : (ball k).states,
            (Φ f : (ball k).states → ℝ) ω ≤ (Φ g : (ball k).states → ℝ) ω)) ↔
      ∃ lam : ℝ, 0 < lam ∧
        ∃ Λ : (Fin (k + 1) → ℝ) ≃ₗ[ℝ] (Fin (k + 1) → ℝ),
          IsOrthochronousLorentz Λ.toLinearMap ∧
          ∃ c : (ball k).readings,
            ∀ f, Φ f = lam • ballWeightEquiv k (Λ ((ballWeightEquiv k).symm f)) + c := by
  sorry

theorem ballWeight_one_exists_non_affine_order_bijection :
    ∃ Φ : (ball 1).readings → (ball 1).readings,
      Function.Bijective Φ ∧
      (∀ f g : (ball 1).readings,
        (∀ ω : (ball 1).states,
          (f : (ball 1).states → ℝ) ω ≤ (g : (ball 1).states → ℝ) ω) ↔
        (∀ ω : (ball 1).states,
          (Φ f : (ball 1).states → ℝ) ω ≤ (Φ g : (ball 1).states → ℝ) ω)) ∧
      (∀ f g : (ball 1).readings,
        (∀ ω : (ball 1).states,
          (f : (ball 1).states → ℝ) ω < (g : (ball 1).states → ℝ) ω) ↔
        (∀ ω : (ball 1).states,
          (Φ f : (ball 1).states → ℝ) ω < (Φ g : (ball 1).states → ℝ) ω)) ∧
      ¬ ∃ (L : (ball 1).readings →ₗ[ℝ] (ball 1).readings) (c : (ball 1).readings),
        ∀ f, Φ f = L f + c := by
  sorry

end GeneralBallCausalCone

section WitnessesAndControls

def sl2BoostMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(2 : ℂ), 0; 0, ((1 / 2 : ℝ) : ℂ)]

def sl2BoostAffine (X : HermitianMat (Fin 2) ℂ) : HermitianMat (Fin 2) ℂ :=
  (3 : ℝ) • ⟨sl2BoostMatrix * X.mat * sl2BoostMatrixᴴ, by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, X.H.eq, Matrix.mul_assoc]⟩ +
  pauliHermitian ![1, 2, 0, 0]

def timeReversalHermitian (X : HermitianMat (Fin 2) ℂ) : HermitianMat (Fin 2) ℂ :=
  X - (X.mat.trace.re : ℝ) • (1 : HermitianMat (Fin 2) ℂ)

def boost2DLinear : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x := ![(5 / 3 : ℝ) * x 0 + (4 / 3 : ℝ) * x 1,
    (4 / 3 : ℝ) * x 0 + (5 / 3 : ℝ) * x 1, x 2]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

def boost2DBallAffine (f : (ball 2).readings) : (ball 2).readings :=
  (2 : ℝ) • ballWeightEquiv 2 (boost2DLinear ((ballWeightEquiv 2).symm f)) +
    ballWeightEquiv 2 ![1, 0, 1]

theorem timelike_and_null_qubit_cone_witness :
    let x₁ : Fin 4 → ℝ := ![1, 1, 0, 0]
    let y₁ : Fin 4 → ℝ := ![4, 2, 1, 1]
    let x₂ : Fin 4 → ℝ := ![1, 0, 0, 0]
    let y₂ : Fin 4 → ℝ := ![6, 3, 4, 0]
    CausalPrecedes x₁ y₁ ∧ Chronological x₁ y₁ ∧
      (pauliMatrix y₁ - pauliMatrix x₁).PosDef ∧
      (pauliMatrix y₁ - pauliMatrix x₁).PosSemidef ∧
      CausalPrecedes x₂ y₂ ∧ IsFutureNull (y₂ - x₂) ∧
      (pauliMatrix y₂ - pauliMatrix x₂).PosSemidef ∧
      (pauliMatrix y₂ - pauliMatrix x₂).det = 0 ∧
      ¬ (pauliMatrix y₂ - pauliMatrix x₂).PosDef := by
  sorry

theorem spacelike_pair_fails_posSemidef_control :
    let x : Fin 4 → ℝ := ![1, 0, 0, 0]
    let y : Fin 4 → ℝ := ![2, 2, 0, 0]
    x 0 < y 0 ∧ ¬ CausalPrecedes x y ∧
      ¬ (pauliMatrix y - pauliMatrix x).PosSemidef ∧
      ¬ (pauliMatrix x - pauliMatrix y).PosSemidef ∧
      PhysProof.SpacelikeSeparated x y := by
  sorry

theorem sl2BoostAffine_order_iso_witness :
    Function.Bijective sl2BoostAffine ∧
      (∀ X Y, X ≤ Y ↔ sl2BoostAffine X ≤ sl2BoostAffine Y) ∧
      (∀ X Y, (Y.mat - X.mat).PosDef ↔
        ((sl2BoostAffine Y).mat - (sl2BoostAffine X).mat).PosDef) ∧
      sl2BoostAffine 0 ≠ 0 ∧
      sl2BoostAffine 1 - sl2BoostAffine 0 ≠ (3 : ℝ) • (1 : HermitianMat (Fin 2) ℂ) := by
  sorry

theorem timeReversalHermitian_flips_order_control :
    Function.Bijective timeReversalHermitian ∧
      (∀ X, (timeReversalHermitian X).mat.det = X.mat.det) ∧
      (timeReversalHermitian 1).mat.trace.re = -2 ∧
      (∀ X Y, X ≤ Y ↔ timeReversalHermitian Y ≤ timeReversalHermitian X) ∧
      (0 : HermitianMat (Fin 2) ℂ) ≤ 1 ∧
      ¬ (timeReversalHermitian 0 ≤ timeReversalHermitian 1) := by
  sorry

theorem boost2DBallAffine_order_iso_witness :
    Function.Bijective boost2DBallAffine ∧
      (∀ f g : (ball 2).readings,
        (∀ ω : (ball 2).states,
          (f : (ball 2).states → ℝ) ω ≤ (g : (ball 2).states → ℝ) ω) ↔
        (∀ ω : (ball 2).states,
          (boost2DBallAffine f : (ball 2).states → ℝ) ω ≤
            (boost2DBallAffine g : (ball 2).states → ℝ) ω)) ∧
      boost2DBallAffine 0 ≠ 0 ∧
      boost2DBallAffine (ballWeightEquiv 2 ![1, 0, 0]) - boost2DBallAffine 0 ≠
        (2 : ℝ) • ballWeightEquiv 2 ![1, 0, 0] := by
  sorry

end WitnessesAndControls

end PhysProof.ItFromBit

assert_pure_kernel PhysProof.ItFromBit.pauliMatrix
assert_pure_kernel PhysProof.ItFromBit.pauliCoords
assert_pure_kernel PhysProof.ItFromBit.pauliHermitian
assert_pure_kernel PhysProof.ItFromBit.ballCoordEquiv
assert_pure_kernel PhysProof.ItFromBit.ballWeight
assert_pure_kernel PhysProof.ItFromBit.ballWeightEquiv
assert_pure_kernel PhysProof.ItFromBit.sl2BoostAffine
assert_pure_kernel PhysProof.ItFromBit.timeReversalHermitian
assert_pure_kernel PhysProof.ItFromBit.boost2DBallAffine
