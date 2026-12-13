import PhysProof.QuantumInfo.HermitianMat

/-! Pure Quantum States (Kets) — Unit vectors, computational basis, products, and MES. -/

set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

noncomputable section

open scoped BigOperators ComplexOrder Matrix

structure Ket (d : Type*) [Fintype d] where
  vec : d → ℂ
  normalized' : ∑ x, ‖vec x‖ ^ 2 = 1

namespace Ket

variable {d a b : Type*} [Fintype d] [Fintype a] [Fintype b]

instance : FunLike (Ket d) d ℂ where
  coe := Ket.vec
  coe_injective ψ φ h := by
    cases ψ
    cases φ
    congr

theorem apply (ψ : Ket d) (x : d) : ψ x = ψ.vec x := rfl

@[ext]
theorem ext {ψ φ : Ket d} (h : ∀ x, ψ x = φ x) : ψ = φ :=
  DFunLike.ext ψ φ h

theorem normalized (ψ : Ket d) : ∑ x, ‖ψ x‖ ^ 2 = 1 := ψ.normalized'

def basis [DecidableEq d] (i : d) : Ket d where
  vec x := if i = x then 1 else 0
  normalized' := by
    simp [apply_ite]

def prod (ψ : Ket a) (φ : Ket b) : Ket (a × b) where
  vec p := ψ p.1 * φ p.2
  normalized' := by
    rw [Fintype.sum_prod_type]
    simp only [norm_mul, mul_pow, ← Finset.mul_sum, φ.normalized, mul_one, ψ.normalized]

infixl:70 " ⊗ᵠ " => Ket.prod

def MES (d : Type*) [Fintype d] [DecidableEq d] [Nonempty d] : Ket (d × d) where
  vec p := if p.1 = p.2 then ((Real.sqrt (Fintype.card d) : ℝ) : ℂ)⁻¹ else 0
  normalized' := by
    rw [Fintype.sum_prod_type]
    have hcard : (0 : ℝ) < Fintype.card d := Nat.cast_pos.mpr Fintype.card_pos
    have hsq : ‖(((Real.sqrt (Fintype.card d) : ℝ) : ℂ)⁻¹)‖ ^ 2 = (Fintype.card d : ℝ)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt hcard.le]
    have hterm : ∀ x y : d,
        ‖(if x = y then (((Real.sqrt (Fintype.card d) : ℝ) : ℂ)⁻¹) else 0)‖ ^ 2 =
        if x = y then (Fintype.card d : ℝ)⁻¹ else 0 := fun x y => by
      split_ifs <;> simp [hsq]
    simp_rw [hterm]
    simp [Finset.sum_ite_eq, mul_inv_cancel₀ hcard.ne']

def IsProd (ψ : Ket (a × b)) : Prop :=
  ∃ (ξ : Ket a) (η : Ket b), ψ = ξ.prod η

def IsEntangled (ψ : Ket (a × b)) : Prop :=
  ¬ ψ.IsProd

theorem MES_isEntangled [DecidableEq d] [Nontrivial d] : (MES d).IsEntangled := by
  rintro ⟨ξ, η, h⟩
  obtain ⟨i, j, hij⟩ := exists_pair_ne d
  have hii := congrFun (congrArg Ket.vec h) (i, i)
  have hjj := congrFun (congrArg Ket.vec h) (j, j)
  have hij' := congrFun (congrArg Ket.vec h) (i, j)
  simp only [MES, prod, apply, ite_true, hij, ite_false] at hii hjj hij'
  have hne : (((Real.sqrt (Fintype.card d) : ℝ) : ℂ)⁻¹) ≠ 0 := by
    apply inv_ne_zero
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Fintype.card_pos))
  rcases mul_eq_zero.mp hij'.symm with hξ | hη
  · rw [hξ, zero_mul] at hii
    exact hne hii
  · rw [hη, mul_zero] at hjj
    exact hne hjj

end Ket

namespace Braket
end Braket
