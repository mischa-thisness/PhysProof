import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import PhysProof.Util.AssertPureKernel

/-! Two-mode Hong-Ou-Mandel interference — The ordered-particle coordinates `(Fin 2 × Fin 2) → ℂ` represent the tensor product of two one-particle mode spaces. -/

set_option linter.style.longLine false

namespace PhysProof.Quantum.HongOuMandel

open Matrix
open scoped BigOperators Kronecker

abbrev Mode := Fin 2

abbrev State := (Mode × Mode) → ℂ

def beamSplitter (t r : ℝ) : Matrix Mode Mode ℂ := !![t, r; r, -t]

def twoPhotonUnitary (t r : ℝ) : Matrix (Mode × Mode) (Mode × Mode) ℂ :=
  beamSplitter t r ⊗ₖ beamSplitter t r

noncomputable def evolve (t r : ℝ) (ψ : State) : State := twoPhotonUnitary t r *ᵥ ψ

noncomputable def totalProbability (ψ : State) : ℝ := ∑ ij, Complex.normSq (ψ ij)

noncomputable def coincidence (ψ : State) : ℝ :=
  Complex.normSq (ψ (0, 1)) + Complex.normSq (ψ (1, 0))

def Symmetric (ψ : State) : Prop := ∀ i j, ψ (i, j) = ψ (j, i)

def bosonInput (s : ℝ) : State := fun ij => if ij.1 = ij.2 then 0 else s

def distinguishableInput : State := fun ij => if ij = (0, 1) then 1 else 0

theorem beamSplitter_adjoint (t r : ℝ) : (beamSplitter t r)ᴴ = beamSplitter t r := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [beamSplitter, conjTranspose_apply]

theorem beamSplitter_unitary (t r : ℝ) (h : t ^ 2 + r ^ 2 = 1) :
    (beamSplitter t r)ᴴ * beamSplitter t r = 1 := by
  rw [beamSplitter_adjoint]
  have hc : (t : ℂ) ^ 2 + (r : ℂ) ^ 2 = 1 := by exact_mod_cast h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [beamSplitter, Matrix.mul_apply, Fin.sum_univ_two] <;>
    (solve | ring | linear_combination hc)

theorem twoPhotonUnitary_unitary (t r : ℝ) (h : t ^ 2 + r ^ 2 = 1) :
    (twoPhotonUnitary t r)ᴴ * twoPhotonUnitary t r = 1 := by
  simp only [twoPhotonUnitary, conjTranspose_kronecker, ← mul_kronecker_mul,
    beamSplitter_unitary t r h, one_kronecker_one]

theorem evolve_apply (t r : ℝ) (ψ : State) (i j : Mode) :
    evolve t r ψ (i, j) =
      ∑ a, ∑ b, beamSplitter t r i a * beamSplitter t r j b * ψ (a, b) := by
  simp [evolve, twoPhotonUnitary, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

theorem totalProbability_eq_dot (ψ : State) :
    (totalProbability ψ : ℂ) = star ψ ⬝ᵥ ψ := by
  simp [totalProbability, dotProduct, Complex.normSq_eq_conj_mul_self]

theorem evolve_totalProbability (t r : ℝ) (h : t ^ 2 + r ^ 2 = 1) (ψ : State) :
    totalProbability (evolve t r ψ) = totalProbability ψ := by
  apply Complex.ofReal_injective
  rw [totalProbability_eq_dot, totalProbability_eq_dot]
  simp only [evolve, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    twoPhotonUnitary_unitary t r h, one_mulVec]

theorem evolve_symmetric (t r : ℝ) (ψ : State) (hψ : Symmetric ψ) :
    Symmetric (evolve t r ψ) := by
  intro i j
  simp only [evolve_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [hψ b a]
  ring

theorem coincidence_bounds (ψ : State) (hψ : totalProbability ψ = 1) :
    0 ≤ coincidence ψ ∧ coincidence ψ ≤ 1 := by
  have h00 := Complex.normSq_nonneg (ψ (0, 0))
  have h01 := Complex.normSq_nonneg (ψ (0, 1))
  have h10 := Complex.normSq_nonneg (ψ (1, 0))
  have h11 := Complex.normSq_nonneg (ψ (1, 1))
  simp only [totalProbability, Fintype.sum_prod_type, Fin.sum_univ_two] at hψ
  dsimp [coincidence]
  constructor <;> linarith

theorem bosonInput_symmetric (s : ℝ) : Symmetric (bosonInput s) := by
  intro i j
  simp [bosonInput, eq_comm]

theorem bosonInput_normalized (s : ℝ) (hs : 2 * s ^ 2 = 1) :
    totalProbability (bosonInput s) = 1 := by
  simp [totalProbability, Fintype.sum_prod_type, Fin.sum_univ_two,
    bosonInput, Complex.normSq_ofReal]
  nlinarith [hs]

theorem distinguishableInput_normalized : totalProbability distinguishableInput = 1 := by
  norm_num [totalProbability, Fintype.sum_prod_type, Fin.sum_univ_two,
    distinguishableInput]

theorem evolve_bosonInput (t r s : ℝ) :
    evolve t r (bosonInput s) = fun ij : Mode × Mode =>
      (((!![(2 * t * r * s : ℝ), (r ^ 2 - t ^ 2) * s;
        (r ^ 2 - t ^ 2) * s, -2 * t * r * s] : Matrix Mode Mode ℝ) ij.1 ij.2) : ℂ) := by
  funext ij
  rcases ij with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [evolve_apply, Fin.sum_univ_two, beamSplitter, bosonInput] <;> ring

theorem boson_coincidence (t r s : ℝ) (hs : 2 * s ^ 2 = 1) :
    coincidence (evolve t r (bosonInput s)) = (r ^ 2 - t ^ 2) ^ 2 := by
  rw [evolve_bosonInput]
  change Complex.normSq (((r ^ 2 - t ^ 2) * s : ℝ) : ℂ) + Complex.normSq (((r ^ 2 - t ^ 2) * s : ℝ) : ℂ) = _
  simp only [Complex.normSq_ofReal]
  linear_combination (r ^ 2 - t ^ 2) ^ 2 * hs

theorem boson_output_normalized (t r s : ℝ)
    (h : t ^ 2 + r ^ 2 = 1) (hs : 2 * s ^ 2 = 1) :
    totalProbability (evolve t r (bosonInput s)) = 1 := by
  rw [evolve_totalProbability t r h, bosonInput_normalized s hs]

theorem distinguishable_coincidence (t r : ℝ) :
    coincidence (evolve t r distinguishableInput) = t ^ 4 + r ^ 4 := by
  simp [coincidence, evolve_apply, beamSplitter, distinguishableInput,
    Fin.sum_univ_two, Complex.normSq_mul, Complex.normSq_ofReal]
  ring

theorem balanced_coincidence (t r s : ℝ)
    (ht : t ^ 2 = 1 / 2) (hr : r ^ 2 = 1 / 2) (hs : 2 * s ^ 2 = 1) :
    coincidence (evolve t r (bosonInput s)) = 0 ∧
    coincidence (evolve t r distinguishableInput) = 1 / 2 := by
  rw [boson_coincidence t r s hs, distinguishable_coincidence]
  constructor
  · rw [hr, ht]; norm_num
  · nlinarith [sq_nonneg (t ^ 2 - r ^ 2)]

abbrev PolarizedState := (Mode × Mode) → State

def polarizedInput (s : ℝ) (a b : ℂ) : PolarizedState := fun pq ij =>
  (s : ℂ) * ((if ij = (0, 1) ∧ pq.1 = 0 then ![a, b] pq.2 else 0) + (if ij = (1, 0) ∧ pq.2 = 0 then ![a, b] pq.1 else 0))

noncomputable def evolvePolarized (t r : ℝ) (ψ : PolarizedState) : PolarizedState :=
  fun pq => evolve t r (ψ pq)

noncomputable def polarizedCoincidence (ψ : PolarizedState) : ℝ :=
  ∑ pq, coincidence (ψ pq)

noncomputable def polarizedTotalProbability (ψ : PolarizedState) : ℝ :=
  ∑ pq, totalProbability (ψ pq)

theorem polarizedInput_symmetric (s : ℝ) (a b : ℂ) (p q i j : Mode) :
    polarizedInput s a b (p, q) (i, j) = polarizedInput s a b (q, p) (j, i) := by
  fin_cases p <;> fin_cases q <;> fin_cases i <;> fin_cases j <;>
    simp [polarizedInput]

theorem polarizedInput_normalized (s : ℝ) (a b : ℂ)
    (hs : 2 * s ^ 2 = 1) (hab : Complex.normSq a + Complex.normSq b = 1) :
    polarizedTotalProbability (polarizedInput s a b) = 1 := by
  simp [polarizedTotalProbability, totalProbability, polarizedInput,
    Fintype.sum_prod_type, Fin.sum_univ_two, Complex.normSq_mul, Complex.normSq_ofReal]
  calc
    _ = (2 * s ^ 2) * (Complex.normSq a + Complex.normSq b) := by ring
    _ = 1 := by rw [hs, hab]; norm_num

theorem evolvePolarized_totalProbability (t r : ℝ) (h : t ^ 2 + r ^ 2 = 1)
    (ψ : PolarizedState) :
    polarizedTotalProbability (evolvePolarized t r ψ) = polarizedTotalProbability ψ := by
  simp only [polarizedTotalProbability, evolvePolarized, evolve_totalProbability t r h]

theorem evolvePolarized_symmetric (t r : ℝ) (ψ : PolarizedState)
    (hψ : ∀ p q i j, ψ (p, q) (i, j) = ψ (q, p) (j, i))
    (p q i j : Mode) :
    evolvePolarized t r ψ (p, q) (i, j) = evolvePolarized t r ψ (q, p) (j, i) := by
  simp only [evolvePolarized, evolve_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [hψ p q b a]
  ring

theorem polarized_coincidence (t r s : ℝ) (a b : ℂ) (hs : 2 * s ^ 2 = 1) :
    polarizedCoincidence (evolvePolarized t r (polarizedInput s a b)) =
      Complex.normSq a * (r ^ 2 - t ^ 2) ^ 2 + Complex.normSq b * (t ^ 4 + r ^ 4) := by
  simp [polarizedCoincidence, evolvePolarized, coincidence, evolve_apply, polarizedInput,
    beamSplitter, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.normSq_apply, pow_two]
  linear_combination (a.re * a.re + a.im * a.im) * (r ^ 2 - t ^ 2) ^ 2 * hs + (b.re * b.re + b.im * b.im) * (t ^ 4 + r ^ 4) * hs

theorem polarized_balanced_coincidence (t r s : ℝ) (a b : ℂ)
    (ht : t ^ 2 = 1 / 2) (hr : r ^ 2 = 1 / 2) (hs : 2 * s ^ 2 = 1)
    (hab : Complex.normSq a + Complex.normSq b = 1) :
    polarizedCoincidence (evolvePolarized t r (polarizedInput s a b)) =
      (1 - Complex.normSq a) / 2 := by
  rw [polarized_coincidence t r s a b hs]
  have ht4 : t ^ 4 = (1 / 2:ℝ) ^ 2 := by nlinarith
  have hr4 : r ^ 4 = (1 / 2:ℝ) ^ 2 := by nlinarith
  rw [ht4, hr4, ht, hr]
  nlinarith

theorem polarized_visibility (t r s : ℝ) (a b : ℂ)
    (ht : t ^ 2 = 1 / 2) (hr : r ^ 2 = 1 / 2) (hs : 2 * s ^ 2 = 1)
    (hab : Complex.normSq a + Complex.normSq b = 1) :
    1 - polarizedCoincidence (evolvePolarized t r (polarizedInput s a b)) /
      coincidence (evolve t r distinguishableInput) = Complex.normSq a := by
  rw [polarized_balanced_coincidence t r s a b ht hr hs hab,
    (balanced_coincidence t r s ht hr hs).2]
  ring

noncomputable def balancedAmplitude : ℝ := Real.sqrt (1 / 2)

theorem balancedAmplitude_sq : balancedAmplitude ^ 2 = 1 / 2 :=
  Real.sq_sqrt (by norm_num)

theorem balanced_witness :
    (twoPhotonUnitary balancedAmplitude balancedAmplitude)ᴴ * twoPhotonUnitary balancedAmplitude balancedAmplitude = 1 ∧
    Symmetric (bosonInput balancedAmplitude) ∧
    totalProbability (bosonInput balancedAmplitude) = 1 ∧
    totalProbability (evolve balancedAmplitude balancedAmplitude
      (bosonInput balancedAmplitude)) = 1 ∧
    coincidence (evolve balancedAmplitude balancedAmplitude
      (bosonInput balancedAmplitude)) = 0 ∧
    coincidence (evolve balancedAmplitude balancedAmplitude distinguishableInput) = 1 / 2 := by
  have h := balancedAmplitude_sq
  have hs : 2 * balancedAmplitude ^ 2 = 1 := by rw [h]; norm_num
  have hu : balancedAmplitude ^ 2 + balancedAmplitude ^ 2 = 1 := by rw [h]; norm_num
  exact ⟨twoPhotonUnitary_unitary _ _ hu, bosonInput_symmetric _,
    bosonInput_normalized _ hs, boson_output_normalized _ _ _ hu hs,
    balanced_coincidence _ _ _ h h hs⟩

theorem fully_transmitting_control :
    coincidence (evolve 1 0 (bosonInput balancedAmplitude)) = 1 := by
  rw [boson_coincidence]
  · norm_num
  · rw [balancedAmplitude_sq]; norm_num

def antisymmetricInput (s : ℝ) : State := fun ij =>
  if ij = (0, 1) then s else if ij = (1, 0) then -s else 0

theorem antisymmetric_control (t r s : ℝ) (h : t ^ 2 + r ^ 2 = 1)
    (hs : 2 * s ^ 2 = 1) :
    totalProbability (antisymmetricInput s) = 1 ∧
    coincidence (evolve t r (antisymmetricInput s)) = 1 := by
  constructor
  · simp [totalProbability, antisymmetricInput, Fintype.sum_prod_type,
      Fin.sum_univ_two, Complex.normSq_ofReal]
    nlinarith
  · simp [coincidence, evolve_apply, beamSplitter, antisymmetricInput,
      Fin.sum_univ_two, Complex.normSq_apply, pow_two]
    calc
      _ = (2 * s ^ 2) * (t ^ 2 + r ^ 2) ^ 2 := by ring
      _ = 1 := by rw [h, hs]; norm_num

theorem every_visibility_attainable (v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ∃ a b : ℂ,
      Complex.normSq a + Complex.normSq b = 1 ∧
      polarizedTotalProbability (polarizedInput balancedAmplitude a b) = 1 ∧
      polarizedCoincidence (evolvePolarized balancedAmplitude balancedAmplitude
        (polarizedInput balancedAmplitude a b)) = (1 - v) / 2 ∧
      1 - polarizedCoincidence (evolvePolarized balancedAmplitude balancedAmplitude
        (polarizedInput balancedAmplitude a b)) /
        coincidence (evolve balancedAmplitude balancedAmplitude distinguishableInput) = v := by
  have ha : Complex.normSq (Real.sqrt v : ℂ) = v := by
    rw [Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt hv0]
  have hb : Complex.normSq (Real.sqrt (1 - v) : ℂ) = 1 - v := by
    rw [Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt (by linarith)]
  have hab : Complex.normSq (Real.sqrt v : ℂ) + Complex.normSq (Real.sqrt (1 - v) : ℂ) = 1 := by
    rw [ha, hb]; ring
  have hs : 2 * balancedAmplitude ^ 2 = 1 := by rw [balancedAmplitude_sq]; norm_num
  refine ⟨Real.sqrt v, Real.sqrt (1 - v), hab, polarizedInput_normalized _ _ _ hs hab, ?_, ?_⟩
  · rw [polarized_balanced_coincidence _ _ _ _ _ balancedAmplitude_sq balancedAmplitude_sq hs hab, ha]
  · rw [polarized_visibility _ _ _ _ _ balancedAmplitude_sq balancedAmplitude_sq hs hab, ha]

example : ∃ a b : ℂ, Complex.normSq a + Complex.normSq b = 1 ∧
    polarizedTotalProbability (polarizedInput balancedAmplitude a b) = 1 ∧
    polarizedCoincidence (evolvePolarized balancedAmplitude balancedAmplitude
      (polarizedInput balancedAmplitude a b)) = (1 - (3 / 4:ℝ)) / 2 ∧
    1 - polarizedCoincidence (evolvePolarized balancedAmplitude balancedAmplitude
      (polarizedInput balancedAmplitude a b)) /
      coincidence (evolve balancedAmplitude balancedAmplitude distinguishableInput) = (3 / 4:ℝ) :=
  every_visibility_attainable _ (by norm_num) (by norm_num)

end PhysProof.Quantum.HongOuMandel

assert_pure_kernel PhysProof.Quantum.HongOuMandel.beamSplitter_unitary
assert_pure_kernel PhysProof.Quantum.HongOuMandel.twoPhotonUnitary_unitary
assert_pure_kernel PhysProof.Quantum.HongOuMandel.evolve_totalProbability
assert_pure_kernel PhysProof.Quantum.HongOuMandel.coincidence_bounds
assert_pure_kernel PhysProof.Quantum.HongOuMandel.evolve_symmetric
assert_pure_kernel PhysProof.Quantum.HongOuMandel.boson_coincidence
assert_pure_kernel PhysProof.Quantum.HongOuMandel.distinguishable_coincidence
assert_pure_kernel PhysProof.Quantum.HongOuMandel.polarizedInput_symmetric
assert_pure_kernel PhysProof.Quantum.HongOuMandel.polarizedInput_normalized
assert_pure_kernel PhysProof.Quantum.HongOuMandel.evolvePolarized_totalProbability
assert_pure_kernel PhysProof.Quantum.HongOuMandel.evolvePolarized_symmetric
assert_pure_kernel PhysProof.Quantum.HongOuMandel.polarized_coincidence
assert_pure_kernel PhysProof.Quantum.HongOuMandel.polarized_balanced_coincidence
assert_pure_kernel PhysProof.Quantum.HongOuMandel.polarized_visibility
assert_pure_kernel PhysProof.Quantum.HongOuMandel.balanced_witness
assert_pure_kernel PhysProof.Quantum.HongOuMandel.fully_transmitting_control
assert_pure_kernel PhysProof.Quantum.HongOuMandel.antisymmetric_control
assert_pure_kernel PhysProof.Quantum.HongOuMandel.every_visibility_attainable
