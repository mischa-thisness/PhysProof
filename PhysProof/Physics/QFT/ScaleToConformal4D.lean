import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! 4D Scale to Conformal Symmetry — Stress-tensor dilatation/special-conformal conservation, Polchinski virial current, and 15D so(4,2) Lie algebra. -/

set_option linter.style.longLine false

namespace PhysProof.Physics.QFT.ScaleToConformal4D

noncomputable section

open scoped Matrix

def minkowskiEta (μ : Fin 4) : ℝ :=
  if μ = 0 then -1 else 1

theorem minkowskiEta_eq_vec :
    minkowskiEta = ![(-1 : ℝ), 1, 1, 1] := by
  ext μ
  fin_cases μ <;> rfl

theorem minkowskiEta_sq (μ : Fin 4) :
    minkowskiEta μ * minkowskiEta μ = 1 := by
  unfold minkowskiEta
  split_ifs <;> norm_num

theorem minkowskiEta_ne_zero (μ : Fin 4) :
    minkowskiEta μ ≠ 0 := by
  unfold minkowskiEta
  split_ifs <;> norm_num

def minkDot (x y : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, minkowskiEta μ * x μ * y μ

theorem minkDot_symm (x y : Fin 4 → ℝ) :
    minkDot x y = minkDot y x := by
  unfold minkDot
  refine Finset.sum_congr rfl fun μ _ => ?_
  ring

def coordShift (x : Fin 4 → ℝ) (μ : Fin 4) (s : ℝ) : Fin 4 → ℝ :=
  fun ν => x ν + if μ = ν then s else 0

theorem coordShift_zero (x : Fin 4 → ℝ) (μ : Fin 4) :
    coordShift x μ 0 = x := by
  ext ν
  simp [coordShift]

def dilatationCurrent (T : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  ∑ ν : Fin 4, x ν * T x μ ν

def specialConformalCurrent (T : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (μ α : Fin 4) : ℝ :=
  2 * (minkowskiEta α * x α) * (∑ ρ : Fin 4, x ρ * T x μ ρ) - minkDot x x * T x μ α

def specialConformalDivTerm (T : Fin 4 → Fin 4 → ℝ) (dT : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (μ α : Fin 4) : ℝ :=
  2 * (minkowskiEta α * (if μ = α then (1 : ℝ) else 0)) * (∑ ρ : Fin 4, x ρ * T μ ρ) +
  2 * (minkowskiEta α * x α) *
    ((∑ ρ : Fin 4, (if μ = ρ then (1 : ℝ) else 0) * T μ ρ) +
      (∑ ρ : Fin 4, x ρ * dT μ μ ρ)) -
  (2 * minkowskiEta μ * x μ * T μ α + minkDot x x * dT μ μ α)

theorem hasDerivAt_coordShift (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    HasDerivAt (fun s : ℝ => coordShift x μ s ν) (if μ = ν then (1 : ℝ) else 0) 0 := by
  unfold coordShift
  by_cases h : μ = ν
  · simp only [h, ↓reduceIte]
    simpa using (hasDerivAt_const (0 : ℝ) (x ν)).fun_add (hasDerivAt_id (0 : ℝ))
  · simp only [h, ↓reduceIte, add_zero]
    exact hasDerivAt_const (0 : ℝ) (x ν)

theorem hasDerivAt_minkDot_self_coordShift (x : Fin 4 → ℝ) (μ : Fin 4) :
    HasDerivAt (fun s : ℝ => minkDot (coordShift x μ s) (coordShift x μ s))
      (2 * minkowskiEta μ * x μ) 0 := by
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4))) fun ν _ =>
    ((hasDerivAt_coordShift x μ ν).const_mul (minkowskiEta ν)).fun_mul
      (hasDerivAt_coordShift x μ ν)
  unfold minkDot
  convert hsum using 1
  rw [Finset.sum_eq_single μ]
  · simp only [↓reduceIte, coordShift_zero]
    ring
  · intro ν _ hν
    simp [Ne.symm hν]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ μ))

theorem hasDerivAt_dilatationCurrent_coordShift
    (T : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (dT : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (μ : Fin 4)
    (hT : ∀ ν : Fin 4, HasDerivAt (fun s : ℝ => T (coordShift x μ s) μ ν) (dT μ μ ν) 0) :
    HasDerivAt (fun s : ℝ => dilatationCurrent T (coordShift x μ s) μ)
      ((∑ ν : Fin 4, (if μ = ν then (1 : ℝ) else 0) * T x μ ν) +
        (∑ ν : Fin 4, x ν * dT μ μ ν)) 0 := by
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4))) fun ν _ =>
    (hasDerivAt_coordShift x μ ν).fun_mul (hT ν)
  unfold dilatationCurrent
  convert hsum using 1
  simp only [coordShift_zero, Finset.sum_add_distrib]

theorem hasDerivAt_specialConformalCurrent_coordShift
    (T : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (dT : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (μ α : Fin 4)
    (hT : ∀ ρ : Fin 4, HasDerivAt (fun s : ℝ => T (coordShift x μ s) μ ρ) (dT μ μ ρ) 0) :
    HasDerivAt (fun s : ℝ => specialConformalCurrent T (coordShift x μ s) μ α)
      (specialConformalDivTerm (T x) dT x μ α) 0 := by
  have hfac1 : HasDerivAt (fun s : ℝ => 2 * (minkowskiEta α * coordShift x μ s α))
      (2 * (minkowskiEta α * (if μ = α then (1 : ℝ) else 0))) 0 :=
    ((hasDerivAt_coordShift x μ α).const_mul (minkowskiEta α)).const_mul 2
  have hfac2 := hasDerivAt_dilatationCurrent_coordShift T dT x μ hT
  have hterm1 := hfac1.fun_mul hfac2
  have hterm2 := (hasDerivAt_minkDot_self_coordShift x μ).fun_mul (hT α)
  have hsub := hterm1.fun_sub hterm2
  convert hsub using 1
  · funext s
    unfold specialConformalCurrent dilatationCurrent
    ring
  · unfold specialConformalDivTerm dilatationCurrent
    simp only [coordShift_zero]

structure StressTensor4D where
  T : Fin 4 → Fin 4 → ℝ
  dT : Fin 4 → Fin 4 → Fin 4 → ℝ
  symm : ∀ μ ν : Fin 4, T μ ν = T ν μ
  conserved : ∀ ν : Fin 4, ∑ μ : Fin 4, minkowskiEta μ * dT μ μ ν = 0

def StressTensor4D.trace (S : StressTensor4D) : ℝ :=
  ∑ μ : Fin 4, minkowskiEta μ * S.T μ μ

def StressTensor4D.dilatationDiv (S : StressTensor4D) (x : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, minkowskiEta μ *
    ((∑ ν : Fin 4, (if μ = ν then (1 : ℝ) else 0) * S.T μ ν) +
      (∑ ν : Fin 4, x ν * S.dT μ μ ν))

def StressTensor4D.improvedDilatationDiv (S : StressTensor4D)
    (dV : Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  S.dilatationDiv x - ∑ μ : Fin 4, minkowskiEta μ * dV μ μ

def StressTensor4D.specialConformalDiv (S : StressTensor4D)
    (x : Fin 4 → ℝ) (α : Fin 4) : ℝ :=
  ∑ μ : Fin 4, minkowskiEta μ * specialConformalDivTerm S.T S.dT x μ α

theorem StressTensor4D.dilatationDiv_eq_trace (S : StressTensor4D) (x : Fin 4 → ℝ) :
    S.dilatationDiv x = S.trace := by
  unfold StressTensor4D.dilatationDiv StressTensor4D.trace
  have hkronecker : ∀ μ : Fin 4,
      (∑ ν : Fin 4, (if μ = ν then (1 : ℝ) else 0) * S.T μ ν) = S.T μ μ := by
    intro μ
    rw [Finset.sum_eq_single μ]
    · simp
    · intro ν _ hν
      simp [Ne.symm hν]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ μ))
  simp_rw [hkronecker, mul_add, Finset.sum_add_distrib]
  have hcons : ∑ μ : Fin 4, minkowskiEta μ * ∑ ν : Fin 4, x ν * S.dT μ μ ν = 0 := by
    calc
      ∑ μ : Fin 4, minkowskiEta μ * ∑ ν : Fin 4, x ν * S.dT μ μ ν
        = ∑ μ : Fin 4, ∑ ν : Fin 4, x ν * (minkowskiEta μ * S.dT μ μ ν) := by
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ν _ => ?_
            ring
      _ = ∑ ν : Fin 4, ∑ μ : Fin 4, x ν * (minkowskiEta μ * S.dT μ μ ν) := Finset.sum_comm
      _ = ∑ ν : Fin 4, x ν * ∑ μ : Fin 4, minkowskiEta μ * S.dT μ μ ν := by
            refine Finset.sum_congr rfl fun ν _ => ?_
            rw [← Finset.mul_sum]
      _ = 0 := by
            refine Finset.sum_eq_zero fun ν _ => ?_
            rw [S.conserved ν, mul_zero]
  rw [hcons, add_zero]

theorem StressTensor4D.dilatationDiv_eq_zero_iff (S : StressTensor4D) (x : Fin 4 → ℝ) :
    S.dilatationDiv x = 0 ↔ S.trace = 0 := by
  rw [S.dilatationDiv_eq_trace x]

theorem StressTensor4D.polchinski_virial_current_iff
    (S : StressTensor4D) (dV : Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) :
    S.improvedDilatationDiv dV x = 0 ↔ S.trace = ∑ μ : Fin 4, minkowskiEta μ * dV μ μ := by
  unfold StressTensor4D.improvedDilatationDiv
  rw [S.dilatationDiv_eq_trace x, sub_eq_zero]

theorem StressTensor4D.specialConformalDiv_eq
    (S : StressTensor4D) (x : Fin 4 → ℝ) (α : Fin 4) :
    S.specialConformalDiv x α = 2 * (minkowskiEta α * x α) * S.trace := by
  unfold StressTensor4D.specialConformalDiv
  have hsplit : ∀ μ : Fin 4,
      minkowskiEta μ * specialConformalDivTerm S.T S.dT x μ α =
        minkowskiEta μ * (2 * (minkowskiEta α * (if μ = α then (1 : ℝ) else 0)) *
          (∑ ρ : Fin 4, x ρ * S.T μ ρ)) +
        minkowskiEta μ * (2 * (minkowskiEta α * x α) *
          (∑ ρ : Fin 4, (if μ = ρ then (1 : ℝ) else 0) * S.T μ ρ)) +
        minkowskiEta μ * (2 * (minkowskiEta α * x α) *
          (∑ ρ : Fin 4, x ρ * S.dT μ μ ρ)) -
        minkowskiEta μ * (2 * minkowskiEta μ * x μ * S.T μ α) -
        minkowskiEta μ * (minkDot x x * S.dT μ μ α) := by
    intro μ
    unfold specialConformalDivTerm
    ring
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ μ : Fin 4,
      minkowskiEta μ * (2 * (minkowskiEta α * (if μ = α then (1 : ℝ) else 0)) *
        (∑ ρ : Fin 4, x ρ * S.T μ ρ)) =
      2 * ∑ ρ : Fin 4, x ρ * S.T α ρ := by
    rw [Finset.sum_eq_single α]
    · simp only [↓reduceIte, mul_one]
      have hsq := minkowskiEta_sq α
      calc
        minkowskiEta α * (2 * minkowskiEta α * ∑ ρ : Fin 4, x ρ * S.T α ρ)
          = 2 * (minkowskiEta α * minkowskiEta α) * ∑ ρ : Fin 4, x ρ * S.T α ρ := by ring
        _ = 2 * ∑ ρ : Fin 4, x ρ * S.T α ρ := by rw [hsq]; ring
    · intro μ _ hne
      simp [hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ α))
  have h2 : ∑ μ : Fin 4,
      minkowskiEta μ * (2 * (minkowskiEta α * x α) *
        (∑ ρ : Fin 4, (if μ = ρ then (1 : ℝ) else 0) * S.T μ ρ)) =
      2 * (minkowskiEta α * x α) * S.trace := by
    have hkr : ∀ μ : Fin 4,
        (∑ ρ : Fin 4, (if μ = ρ then (1 : ℝ) else 0) * S.T μ ρ) = S.T μ μ := by
      intro μ
      rw [Finset.sum_eq_single μ]
      · simp
      · intro ρ _ hρ
        simp [Ne.symm hρ]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ μ))
    simp_rw [hkr]
    unfold StressTensor4D.trace
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    ring
  have h3 : ∑ μ : Fin 4,
      minkowskiEta μ * (2 * (minkowskiEta α * x α) *
        (∑ ρ : Fin 4, x ρ * S.dT μ μ ρ)) = 0 := by
    calc
      ∑ μ : Fin 4, minkowskiEta μ * (2 * (minkowskiEta α * x α) *
          (∑ ρ : Fin 4, x ρ * S.dT μ μ ρ))
        = ∑ μ : Fin 4, ∑ ρ : Fin 4,
            (2 * (minkowskiEta α * x α) * x ρ) * (minkowskiEta μ * S.dT μ μ ρ) := by
              refine Finset.sum_congr rfl fun μ _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun ρ _ => ?_
              ring
      _ = ∑ ρ : Fin 4, ∑ μ : Fin 4,
            (2 * (minkowskiEta α * x α) * x ρ) * (minkowskiEta μ * S.dT μ μ ρ) :=
              Finset.sum_comm
      _ = ∑ ρ : Fin 4, (2 * (minkowskiEta α * x α) * x ρ) *
            ∑ μ : Fin 4, minkowskiEta μ * S.dT μ μ ρ := by
              refine Finset.sum_congr rfl fun ρ _ => ?_
              rw [← Finset.mul_sum]
      _ = 0 := by
              refine Finset.sum_eq_zero fun ρ _ => ?_
              rw [S.conserved ρ, mul_zero]
  have h4 : ∑ μ : Fin 4, minkowskiEta μ * (2 * minkowskiEta μ * x μ * S.T μ α) =
      2 * ∑ ρ : Fin 4, x ρ * S.T α ρ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hsq := minkowskiEta_sq μ
    have hsym := S.symm μ α
    rw [hsym]
    calc
      minkowskiEta μ * (2 * minkowskiEta μ * x μ * S.T α μ)
        = 2 * (minkowskiEta μ * minkowskiEta μ) * (x μ * S.T α μ) := by ring
      _ = 2 * (x μ * S.T α μ) := by rw [hsq]; ring
  have h5 : ∑ μ : Fin 4, minkowskiEta μ * (minkDot x x * S.dT μ μ α) = 0 := by
    calc
      ∑ μ : Fin 4, minkowskiEta μ * (minkDot x x * S.dT μ μ α)
        = minkDot x x * ∑ μ : Fin 4, minkowskiEta μ * S.dT μ μ α := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun μ _ => ?_
            ring
      _ = 0 := by rw [S.conserved α, mul_zero]
  rw [h1, h2, h3, h4, h5]
  ring

theorem StressTensor4D.traceless_implies_conformal_currents_conserved
    (S : StressTensor4D) (htr : S.trace = 0) (x : Fin 4 → ℝ) :
    S.dilatationDiv x = 0 ∧ ∀ α : Fin 4, S.specialConformalDiv x α = 0 := by
  refine ⟨?_, fun α => ?_⟩
  · rw [S.dilatationDiv_eq_trace x, htr]
  · rw [S.specialConformalDiv_eq x α, htr, mul_zero]

def emRadiationTensor : StressTensor4D where
  T := fun μ ν => if μ = ν then (if μ = 0 then (3 : ℝ) else 1) else 0
  dT := fun _ _ _ => 0
  symm := fun μ ν => by
    by_cases h : μ = ν
    · subst h; rfl
    · have h' : ν ≠ μ := Ne.symm h
      simp [h, h']
  conserved := fun _ => by simp

theorem emRadiationTensor_nontrivial_ne_zero : emRadiationTensor.T 0 0 ≠ 0 := by
  simp [emRadiationTensor]

theorem emRadiationTensor_nontrivial_conformal_witness (x : Fin 4 → ℝ) :
    emRadiationTensor.T 0 0 = 3 ∧
    emRadiationTensor.trace = 0 ∧
    emRadiationTensor.dilatationDiv x = 0 ∧
    ∀ α : Fin 4, emRadiationTensor.specialConformalDiv x α = 0 := by
  have htr : emRadiationTensor.trace = 0 := by
    unfold StressTensor4D.trace emRadiationTensor
    simp [Fin.sum_univ_four, minkowskiEta]
    norm_num
  have hconf := emRadiationTensor.traceless_implies_conformal_currents_conserved htr x
  exact ⟨by simp [emRadiationTensor], htr, hconf.1, hconf.2⟩

def cosmologicalConstantTensor : StressTensor4D where
  T := fun μ ν => if μ = ν then minkowskiEta μ else 0
  dT := fun _ _ _ => 0
  symm := fun μ ν => by
    by_cases h : μ = ν
    · subst h; rfl
    · have h' : ν ≠ μ := Ne.symm h
      simp [h, h']
  conserved := fun _ => by simp

theorem cosmologicalConstantTensor_negative_control :
    cosmologicalConstantTensor.trace = 4 ∧
    (∀ x : Fin 4 → ℝ, cosmologicalConstantTensor.dilatationDiv x = 4 ∧
      cosmologicalConstantTensor.dilatationDiv x ≠ 0) ∧
    cosmologicalConstantTensor.specialConformalDiv ![1, 0, 0, 0] 0 = -8 ∧
    cosmologicalConstantTensor.specialConformalDiv ![1, 0, 0, 0] 0 ≠ 0 := by
  have htr : cosmologicalConstantTensor.trace = 4 := by
    unfold StressTensor4D.trace cosmologicalConstantTensor
    simp [Fin.sum_univ_four, minkowskiEta]
    norm_num
  have hdiv : ∀ x : Fin 4 → ℝ, cosmologicalConstantTensor.dilatationDiv x = 4 := fun x => by
    rw [cosmologicalConstantTensor.dilatationDiv_eq_trace x, htr]
  have hsc : cosmologicalConstantTensor.specialConformalDiv ![1, 0, 0, 0] 0 = -8 := by
    rw [cosmologicalConstantTensor.specialConformalDiv_eq ![1, 0, 0, 0] 0, htr]
    simp [minkowskiEta]
    norm_num
  exact ⟨htr, fun x => ⟨hdiv x, by rw [hdiv x]; norm_num⟩, hsc, by rw [hsc]; norm_num⟩

def eta42Vec (i : Fin 6) : ℝ :=
  if i = 0 ∨ i = 5 then -1 else 1

theorem eta42Vec_eq_vec :
    eta42Vec = ![(-1 : ℝ), 1, 1, 1, 1, -1] := by
  ext i
  fin_cases i <;> rfl

def eta42 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal eta42Vec

theorem eta42Vec_sq (i : Fin 6) :
    eta42Vec i * eta42Vec i = 1 := by
  unfold eta42Vec
  split_ifs <;> norm_num

theorem eta42Vec_ne_zero (i : Fin 6) :
    eta42Vec i ≠ 0 := by
  unfold eta42Vec
  split_ifs <;> norm_num

def IsSO42 (X : Matrix (Fin 6) (Fin 6) ℝ) : Prop :=
  Xᵀ * eta42 + eta42 * X = 0

def matComm (X Y : Matrix (Fin 6) (Fin 6) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  X * Y - Y * X

theorem isSO42_iff_entries (X : Matrix (Fin 6) (Fin 6) ℝ) :
    IsSO42 X ↔ ∀ r c : Fin 6, X c r * eta42Vec c + eta42Vec r * X r c = 0 := by
  unfold IsSO42 eta42
  constructor
  · intro h r c
    have hrc := congrFun (congrFun h r) c
    simpa [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply] using hrc
  · intro h
    ext r c
    simpa [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply] using h r c

theorem isSO42_add {X Y : Matrix (Fin 6) (Fin 6) ℝ} (hX : IsSO42 X) (hY : IsSO42 Y) :
    IsSO42 (X + Y) := by
  rw [isSO42_iff_entries] at hX hY ⊢
  intro r c
  have hx := hX r c
  have hy := hY r c
  simp only [Matrix.add_apply]
  linarith

theorem isSO42_sub {X Y : Matrix (Fin 6) (Fin 6) ℝ} (hX : IsSO42 X) (hY : IsSO42 Y) :
    IsSO42 (X - Y) := by
  rw [isSO42_iff_entries] at hX hY ⊢
  intro r c
  have hx := hX r c
  have hy := hY r c
  simp only [Matrix.sub_apply]
  linarith

theorem so42_comm_closed {X Y : Matrix (Fin 6) (Fin 6) ℝ}
    (hX : IsSO42 X) (hY : IsSO42 Y) :
    IsSO42 (matComm X Y) := by
  unfold IsSO42 at hX hY ⊢
  unfold matComm
  have hX' : Xᵀ * eta42 = -(eta42 * X) := eq_neg_of_add_eq_zero_left hX
  have hY' : Yᵀ * eta42 = -(eta42 * Y) := eq_neg_of_add_eq_zero_left hY
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    sub_mul, mul_sub, mul_assoc Yᵀ Xᵀ eta42, mul_assoc Xᵀ Yᵀ eta42,
    hX', hY', mul_neg, mul_neg, ← mul_assoc Yᵀ eta42 X, ← mul_assoc Xᵀ eta42 Y,
    hY', hX', neg_mul, neg_mul, neg_neg, neg_neg,
    mul_assoc eta42 Y X, mul_assoc eta42 X Y]
  abel

abbrev SO42Pair : Type :=
  { p : Fin 6 × Fin 6 // p.1 < p.2 }

theorem so42Pair_card :
    Fintype.card SO42Pair = 15 := by
  decide

def so42Gen (i j : Fin 6) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.single i j (1 : ℝ) - Matrix.single j i (eta42Vec i * eta42Vec j)

def so42Basis (p : SO42Pair) : Matrix (Fin 6) (Fin 6) ℝ :=
  so42Gen p.1.1 p.1.2

theorem so42Gen_isSO42 (i j : Fin 6) :
    IsSO42 (so42Gen i j) := by
  rw [isSO42_iff_entries]
  intro r c
  unfold so42Gen
  simp only [Matrix.sub_apply, Matrix.single_apply]
  by_cases h1 : i = r ∧ j = c <;> by_cases h2 : j = r ∧ i = c
  · rcases h1 with ⟨rfl, rfl⟩
    rcases h2 with ⟨hji, _⟩
    rw [hji]
    simp only [and_self, ↓reduceIte]
    have hsq := eta42Vec_sq i
    calc
      (1 - eta42Vec i * eta42Vec i) * eta42Vec i +
          eta42Vec i * (1 - eta42Vec i * eta42Vec i)
        = 2 * eta42Vec i * (1 - eta42Vec i * eta42Vec i) := by ring
      _ = 0 := by rw [hsq]; ring
  · rcases h1 with ⟨rfl, rfl⟩
    have h2' : ¬ (i = j ∧ j = i) := fun ⟨h, _⟩ => h2 ⟨h.symm, h⟩
    simp only [and_self, ↓reduceIte, h2', h2]
    have hsq := eta42Vec_sq j
    calc
      (0 - eta42Vec i * eta42Vec j) * eta42Vec j + eta42Vec i * (1 - 0)
        = eta42Vec i * (1 - eta42Vec j * eta42Vec j) := by ring
      _ = 0 := by rw [hsq]; ring
  · rcases h2 with ⟨rfl, rfl⟩
    have h1' : ¬ (j = i ∧ i = j) := fun ⟨h, _⟩ => h1 ⟨h.symm, h⟩
    simp only [and_self, ↓reduceIte, h1', h1]
    have hsq := eta42Vec_sq j
    calc
      (1 - 0) * eta42Vec i + eta42Vec j * (0 - eta42Vec i * eta42Vec j)
        = eta42Vec i * (1 - eta42Vec j * eta42Vec j) := by ring
      _ = 0 := by rw [hsq]; ring
  · have h1' : ¬ (j = c ∧ i = r) := fun ⟨hc, hr⟩ => h1 ⟨hr, hc⟩
    have h2' : ¬ (i = c ∧ j = r) := fun ⟨hc, hr⟩ => h2 ⟨hr, hc⟩
    simp [h1, h2, h1', h2']

theorem so42Basis_linearIndependent :
    LinearIndependent ℝ so42Basis := by
  rw [Fintype.linearIndependent_iff]
  intro g hsum q
  have hq := congrFun (congrFun hsum q.1.1) q.1.2
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hq
  rw [Finset.sum_eq_single q] at hq
  · have hval : so42Basis q q.1.1 q.1.2 = 1 := by
      unfold so42Basis so42Gen
      have hne : q.1.2 ≠ q.1.1 := ne_of_gt q.2
      simp [Matrix.single_apply, hne]
    rw [hval, mul_one] at hq
    exact hq
  · intro p _ hpq
    have hval : so42Basis p q.1.1 q.1.2 = 0 := by
      unfold so42Basis so42Gen
      have h1 : ¬ (p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) := by
        rintro ⟨ha, hb⟩
        exact hpq (Subtype.ext (Prod.ext ha hb))
      have h2 : ¬ (p.1.2 = q.1.1 ∧ p.1.1 = q.1.2) := by
        rintro ⟨ha, hb⟩
        have hlt1 := p.2
        have hlt2 := q.2
        rw [ha, hb] at hlt1
        exact lt_asymm hlt1 hlt2
      simp [Matrix.single_apply, h1, h2]
    rw [hval, mul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ q))

theorem so42_span_expansion {X : Matrix (Fin 6) (Fin 6) ℝ} (hX : IsSO42 X) :
    X = ∑ p : SO42Pair, X p.1.1 p.1.2 • so42Basis p := by
  rw [isSO42_iff_entries] at hX
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rcases lt_trichotomy r c with hlt | rfl | hgt
  · let q : SO42Pair := ⟨(r, c), hlt⟩
    rw [Finset.sum_eq_single q]
    · have hne : c ≠ r := ne_of_gt hlt
      simp [q, so42Basis, so42Gen, Matrix.single_apply, hne]
    · intro p _ hpq
      have h1 : ¬ (p.1.1 = r ∧ p.1.2 = c) := by
        rintro ⟨ha, hb⟩
        exact hpq (Subtype.ext (Prod.ext ha hb))
      have h2 : ¬ (p.1.2 = r ∧ p.1.1 = c) := by
        rintro ⟨ha, hb⟩
        have hltp := p.2
        rw [ha, hb] at hltp
        exact lt_asymm hltp hlt
      simp [so42Basis, so42Gen, Matrix.single_apply, h1, h2]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ q))
  · have hdiag : X r r = 0 := by
      have hrr := hX r r
      have h2 : (2 * eta42Vec r) * X r r = 0 := by linarith
      have hne : 2 * eta42Vec r ≠ 0 := mul_ne_zero two_ne_zero (eta42Vec_ne_zero r)
      exact (mul_eq_zero.mp h2).resolve_left hne
    rw [hdiag]
    symm
    refine Finset.sum_eq_zero fun p _ => ?_
    have h1 : ¬ (p.1.1 = r ∧ p.1.2 = r) := by
      rintro ⟨ha, hb⟩
      have hltp := p.2
      rw [ha, hb] at hltp
      exact lt_irrefl r hltp
    have h2 : ¬ (p.1.2 = r ∧ p.1.1 = r) := by
      rintro ⟨ha, hb⟩
      have hltp := p.2
      rw [ha, hb] at hltp
      exact lt_irrefl r hltp
    simp [so42Basis, so42Gen, Matrix.single_apply, h1, h2]
  · let q : SO42Pair := ⟨(c, r), hgt⟩
    rw [Finset.sum_eq_single q]
    · have hne : c ≠ r := ne_of_lt hgt
      have hval : so42Basis q r c = -(eta42Vec c * eta42Vec r) := by
        simp [q, so42Basis, so42Gen, Matrix.single_apply, hne]
      rw [hval]
      have hcr := hX c r
      have hsq := eta42Vec_sq r
      calc
        X r c = X r c * (eta42Vec r * eta42Vec r) := by rw [hsq, mul_one]
        _ = (X r c * eta42Vec r) * eta42Vec r := by ring
        _ = (-(eta42Vec c * X c r)) * eta42Vec r := by
              have heq : X r c * eta42Vec r = -(eta42Vec c * X c r) := by linarith
              rw [heq]
        _ = X c r * -(eta42Vec c * eta42Vec r) := by ring
    · intro p _ hpq
      have h1 : ¬ (p.1.1 = r ∧ p.1.2 = c) := by
        rintro ⟨ha, hb⟩
        have hltp := p.2
        rw [ha, hb] at hltp
        exact lt_asymm hltp hgt
      have h2 : ¬ (p.1.2 = r ∧ p.1.1 = c) := by
        rintro ⟨ha, hb⟩
        exact hpq (Subtype.ext (Prod.ext hb ha))
      simp [so42Basis, so42Gen, Matrix.single_apply, h1, h2]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ q))

def embed4To6 (μ : Fin 4) : Fin 6 :=
  ⟨μ.val, by omega⟩

theorem eta42Vec_embed4To6 (μ : Fin 4) :
    eta42Vec (embed4To6 μ) = minkowskiEta μ := by
  fin_cases μ <;> simp [embed4To6, eta42Vec, minkowskiEta]

theorem embed4To6_ne_four (μ : Fin 4) :
    embed4To6 μ ≠ 4 := by
  intro h
  have hval := congrArg Fin.val h
  dsimp [embed4To6] at hval
  omega

theorem embed4To6_ne_five (μ : Fin 4) :
    embed4To6 μ ≠ 5 := by
  intro h
  have hval := congrArg Fin.val h
  dsimp [embed4To6] at hval
  omega

def conformalD : Matrix (Fin 6) (Fin 6) ℝ :=
  so42Gen 4 5

def conformalP (μ : Fin 4) : Matrix (Fin 6) (Fin 6) ℝ :=
  so42Gen (embed4To6 μ) 4 - so42Gen (embed4To6 μ) 5

def conformalK (μ : Fin 4) : Matrix (Fin 6) (Fin 6) ℝ :=
  so42Gen (embed4To6 μ) 4 + so42Gen (embed4To6 μ) 5

theorem conformalD_isSO42 :
    IsSO42 conformalD :=
  so42Gen_isSO42 4 5

theorem conformalP_isSO42 (μ : Fin 4) :
    IsSO42 (conformalP μ) :=
  isSO42_sub (so42Gen_isSO42 (embed4To6 μ) 4) (so42Gen_isSO42 (embed4To6 μ) 5)

theorem conformalK_isSO42 (μ : Fin 4) :
    IsSO42 (conformalK μ) :=
  isSO42_add (so42Gen_isSO42 (embed4To6 μ) 4) (so42Gen_isSO42 (embed4To6 μ) 5)

private theorem conformalD_eq_singles :
    conformalD = Matrix.single 4 5 (1 : ℝ) + Matrix.single 5 4 (1 : ℝ) := by
  unfold conformalD so42Gen
  have h4 : eta42Vec 4 = 1 := by simp [eta42Vec]
  have h5 : eta42Vec 5 = -1 := by simp [eta42Vec]
  rw [h4, h5]
  ext r c
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply]
  split_ifs <;> ring

private theorem so42Gen_four_eq_singles (μ : Fin 4) :
    so42Gen (embed4To6 μ) 4 =
      Matrix.single (embed4To6 μ) 4 (1 : ℝ) -
        Matrix.single 4 (embed4To6 μ) (minkowskiEta μ) := by
  unfold so42Gen
  have h4 : eta42Vec 4 = 1 := by simp [eta42Vec]
  rw [eta42Vec_embed4To6 μ, h4, mul_one]

private theorem so42Gen_five_eq_singles (μ : Fin 4) :
    so42Gen (embed4To6 μ) 5 =
      Matrix.single (embed4To6 μ) 5 (1 : ℝ) +
        Matrix.single 5 (embed4To6 μ) (minkowskiEta μ) := by
  unfold so42Gen
  have h5 : eta42Vec 5 = -1 := by simp [eta42Vec]
  rw [eta42Vec_embed4To6 μ, h5]
  ext r c
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply]
  split_ifs <;> ring

private theorem single_mul_single_zero {a b c d : Fin 6} {x y : ℝ} (h : b ≠ c) :
    Matrix.single a b x * Matrix.single c d y = 0 :=
  Matrix.single_mul_single_of_ne x a b c h y

private theorem smul_so42Gen_eq (μ ν : Fin 4) :
    (2 * minkowskiEta ν) • so42Gen (embed4To6 μ) (embed4To6 ν) =
      Matrix.single (embed4To6 μ) (embed4To6 ν) (2 * minkowskiEta ν) -
        Matrix.single (embed4To6 ν) (embed4To6 μ) (2 * minkowskiEta μ) := by
  unfold so42Gen
  rw [eta42Vec_embed4To6 μ, eta42Vec_embed4To6 ν, smul_sub,
    Matrix.smul_single, Matrix.smul_single]
  simp only [smul_eq_mul, mul_one]
  congr 2
  calc
    2 * minkowskiEta ν * (minkowskiEta μ * minkowskiEta ν)
      = 2 * minkowskiEta μ * (minkowskiEta ν * minkowskiEta ν) := by ring
    _ = 2 * minkowskiEta μ := by rw [minkowskiEta_sq ν, mul_one]

private theorem matComm_conformalD_so42Gen_four (μ : Fin 4) :
    matComm conformalD (so42Gen (embed4To6 μ) 4) = -so42Gen (embed4To6 μ) 5 := by
  have hi4 := embed4To6_ne_four μ
  have hi5 := embed4To6_ne_five μ
  have h45 : (4 : Fin 6) ≠ 5 := by decide
  unfold matComm
  rw [conformalD_eq_singles, so42Gen_four_eq_singles μ, so42Gen_five_eq_singles μ]
  simp only [mul_add, add_mul, mul_sub, sub_mul,
    Matrix.single_mul_single_same,
    single_mul_single_zero hi4, single_mul_single_zero hi4.symm,
    single_mul_single_zero hi5, single_mul_single_zero hi5.symm,
    single_mul_single_zero h45, single_mul_single_zero h45.symm,
    one_mul, mul_one, zero_sub, sub_zero, add_zero, zero_add]
  ext r c
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.single_apply]
  split_ifs <;> ring

private theorem matComm_conformalD_so42Gen_five (μ : Fin 4) :
    matComm conformalD (so42Gen (embed4To6 μ) 5) = -so42Gen (embed4To6 μ) 4 := by
  have hi4 := embed4To6_ne_four μ
  have hi5 := embed4To6_ne_five μ
  have h45 : (4 : Fin 6) ≠ 5 := by decide
  unfold matComm
  rw [conformalD_eq_singles, so42Gen_four_eq_singles μ, so42Gen_five_eq_singles μ]
  simp only [mul_add, add_mul, mul_sub, sub_mul,
    Matrix.single_mul_single_same,
    single_mul_single_zero hi4, single_mul_single_zero hi4.symm,
    single_mul_single_zero hi5, single_mul_single_zero hi5.symm,
    single_mul_single_zero h45, single_mul_single_zero h45.symm,
    one_mul, mul_one, zero_sub, sub_zero, add_zero, zero_add]
  ext r c
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.single_apply]
  split_ifs <;> ring

theorem conformal_bracket_D_P (μ : Fin 4) :
    matComm conformalD (conformalP μ) = conformalP μ := by
  unfold conformalP
  have hlin : matComm conformalD (so42Gen (embed4To6 μ) 4 - so42Gen (embed4To6 μ) 5) =
      matComm conformalD (so42Gen (embed4To6 μ) 4) -
        matComm conformalD (so42Gen (embed4To6 μ) 5) := by
    unfold matComm
    rw [mul_sub, sub_mul]
    abel
  rw [hlin, matComm_conformalD_so42Gen_four μ, matComm_conformalD_so42Gen_five μ]
  abel

theorem conformal_bracket_D_K (μ : Fin 4) :
    matComm conformalD (conformalK μ) = -conformalK μ := by
  unfold conformalK
  have hlin : matComm conformalD (so42Gen (embed4To6 μ) 4 + so42Gen (embed4To6 μ) 5) =
      matComm conformalD (so42Gen (embed4To6 μ) 4) +
        matComm conformalD (so42Gen (embed4To6 μ) 5) := by
    unfold matComm
    rw [mul_add, add_mul]
    abel
  rw [hlin, matComm_conformalD_so42Gen_four μ, matComm_conformalD_so42Gen_five μ]
  abel

theorem conformal_bracket_P_P (μ ν : Fin 4) :
    matComm (conformalP μ) (conformalP ν) = 0 := by
  have hi4 := embed4To6_ne_four μ
  have hi5 := embed4To6_ne_five μ
  have hj4 := embed4To6_ne_four ν
  have hj5 := embed4To6_ne_five ν
  have h45 : (4 : Fin 6) ≠ 5 := by decide
  unfold matComm conformalP
  rw [so42Gen_four_eq_singles μ, so42Gen_five_eq_singles μ,
    so42Gen_four_eq_singles ν, so42Gen_five_eq_singles ν]
  by_cases hμν : μ = ν
  · subst hμν
    simp
  · have hij : embed4To6 μ ≠ embed4To6 ν := by
      intro h
      have hval : (embed4To6 μ).val = (embed4To6 ν).val := congrArg Fin.val h
      exact hμν (Fin.ext hval)
    simp only [mul_add, add_mul, mul_sub, sub_mul,
      Matrix.single_mul_single_same,
      single_mul_single_zero hi4, single_mul_single_zero hi4.symm,
      single_mul_single_zero hi5, single_mul_single_zero hi5.symm,
      single_mul_single_zero hj4, single_mul_single_zero hj4.symm,
      single_mul_single_zero hj5, single_mul_single_zero hj5.symm,
      single_mul_single_zero h45, single_mul_single_zero h45.symm,
      single_mul_single_zero hij, single_mul_single_zero hij.symm,
      one_mul, mul_one, zero_sub, sub_zero, add_zero, zero_add]
    ext r c
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
      Matrix.zero_apply, Matrix.single_apply]
    split_ifs <;> ring

theorem conformal_bracket_K_K (μ ν : Fin 4) :
    matComm (conformalK μ) (conformalK ν) = 0 := by
  have hi4 := embed4To6_ne_four μ
  have hi5 := embed4To6_ne_five μ
  have hj4 := embed4To6_ne_four ν
  have hj5 := embed4To6_ne_five ν
  have h45 : (4 : Fin 6) ≠ 5 := by decide
  unfold matComm conformalK
  rw [so42Gen_four_eq_singles μ, so42Gen_five_eq_singles μ,
    so42Gen_four_eq_singles ν, so42Gen_five_eq_singles ν]
  by_cases hμν : μ = ν
  · subst hμν
    simp
  · have hij : embed4To6 μ ≠ embed4To6 ν := by
      intro h
      have hval : (embed4To6 μ).val = (embed4To6 ν).val := congrArg Fin.val h
      exact hμν (Fin.ext hval)
    simp only [mul_add, add_mul, mul_sub, sub_mul,
      Matrix.single_mul_single_same,
      single_mul_single_zero hi4, single_mul_single_zero hi4.symm,
      single_mul_single_zero hi5, single_mul_single_zero hi5.symm,
      single_mul_single_zero hj4, single_mul_single_zero hj4.symm,
      single_mul_single_zero hj5, single_mul_single_zero hj5.symm,
      single_mul_single_zero h45, single_mul_single_zero h45.symm,
      single_mul_single_zero hij, single_mul_single_zero hij.symm,
      one_mul, mul_one, zero_sub, sub_zero, add_zero, zero_add]
    ext r c
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
      Matrix.zero_apply, Matrix.single_apply]
    split_ifs <;> ring

theorem conformal_bracket_K_P (μ ν : Fin 4) :
    matComm (conformalK μ) (conformalP ν) =
      (if μ = ν then (2 * minkowskiEta μ) • conformalD else 0) -
        (2 * minkowskiEta ν) • so42Gen (embed4To6 μ) (embed4To6 ν) := by
  have hi4 := embed4To6_ne_four μ
  have hi5 := embed4To6_ne_five μ
  have hj4 := embed4To6_ne_four ν
  have hj5 := embed4To6_ne_five ν
  have h45 : (4 : Fin 6) ≠ 5 := by decide
  unfold matComm conformalK conformalP
  rw [so42Gen_four_eq_singles μ, so42Gen_five_eq_singles μ,
    so42Gen_four_eq_singles ν, so42Gen_five_eq_singles ν,
    conformalD_eq_singles, smul_so42Gen_eq μ ν]
  by_cases hμν : μ = ν
  · subst hμν
    simp only [↓reduceIte, mul_add, add_mul, mul_sub, sub_mul,
      Matrix.single_mul_single_same,
      single_mul_single_zero hi4, single_mul_single_zero hi4.symm,
      single_mul_single_zero hi5, single_mul_single_zero hi5.symm,
      single_mul_single_zero h45, single_mul_single_zero h45.symm,
      one_mul, mul_one, zero_sub, sub_zero, add_zero, zero_add]
    ext r c
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    split_ifs <;> ring
  · have hij : embed4To6 μ ≠ embed4To6 ν := by
      intro h
      have hval : (embed4To6 μ).val = (embed4To6 ν).val := congrArg Fin.val h
      exact hμν (Fin.ext hval)
    simp only [hμν, ↓reduceIte, zero_sub, mul_add, add_mul, mul_sub, sub_mul,
      Matrix.single_mul_single_same,
      single_mul_single_zero hi4, single_mul_single_zero hi4.symm,
      single_mul_single_zero hi5, single_mul_single_zero hi5.symm,
      single_mul_single_zero hj4, single_mul_single_zero hj4.symm,
      single_mul_single_zero hj5, single_mul_single_zero hj5.symm,
      single_mul_single_zero h45, single_mul_single_zero h45.symm,
      single_mul_single_zero hij, single_mul_single_zero hij.symm,
      one_mul, mul_one, zero_sub, sub_zero, add_zero, zero_add]
    ext r c
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
      Matrix.zero_apply, Matrix.single_apply]
    split_ifs <;> ring

theorem scale_to_conformal_4d_and_so42_lie_algebra :
    (∀ (T : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (dT : Fin 4 → Fin 4 → Fin 4 → ℝ)
        (x : Fin 4 → ℝ) (μ : Fin 4),
      (∀ ν : Fin 4, HasDerivAt (fun s : ℝ => T (coordShift x μ s) μ ν) (dT μ μ ν) 0) →
      HasDerivAt (fun s : ℝ => dilatationCurrent T (coordShift x μ s) μ)
        ((∑ ν : Fin 4, (if μ = ν then (1 : ℝ) else 0) * T x μ ν) +
          (∑ ν : Fin 4, x ν * dT μ μ ν)) 0 ∧
      ∀ α : Fin 4,
        HasDerivAt (fun s : ℝ => specialConformalCurrent T (coordShift x μ s) μ α)
          (specialConformalDivTerm (T x) dT x μ α) 0) ∧
    (∀ S : StressTensor4D, ∀ x : Fin 4 → ℝ,
      S.dilatationDiv x = S.trace ∧
      ∀ α : Fin 4, S.specialConformalDiv x α = 2 * (minkowskiEta α * x α) * S.trace) ∧
    (∀ x : Fin 4 → ℝ, emRadiationTensor.T 0 0 = 3 ∧ emRadiationTensor.trace = 0 ∧
      emRadiationTensor.dilatationDiv x = 0 ∧
      ∀ α : Fin 4, emRadiationTensor.specialConformalDiv x α = 0) ∧
    (cosmologicalConstantTensor.trace = 4 ∧
      cosmologicalConstantTensor.specialConformalDiv ![1, 0, 0, 0] 0 = -8) ∧
    (∀ X Y : Matrix (Fin 6) (Fin 6) ℝ, IsSO42 X → IsSO42 Y → IsSO42 (matComm X Y)) ∧
    (Fintype.card SO42Pair = 15 ∧ (∀ p : SO42Pair, IsSO42 (so42Basis p)) ∧
      LinearIndependent ℝ so42Basis ∧
      ∀ X : Matrix (Fin 6) (Fin 6) ℝ, IsSO42 X →
        X = ∑ p : SO42Pair, X p.1.1 p.1.2 • so42Basis p) ∧
    (IsSO42 conformalD ∧ (∀ μ : Fin 4, IsSO42 (conformalP μ) ∧ IsSO42 (conformalK μ)) ∧
      (∀ μ : Fin 4, matComm conformalD (conformalP μ) = conformalP μ ∧
        matComm conformalD (conformalK μ) = -conformalK μ) ∧
      (∀ μ ν : Fin 4, matComm (conformalP μ) (conformalP ν) = 0 ∧
        matComm (conformalK μ) (conformalK ν) = 0 ∧
        matComm (conformalK μ) (conformalP ν) =
          (if μ = ν then (2 * minkowskiEta μ) • conformalD else 0) -
            (2 * minkowskiEta ν) • so42Gen (embed4To6 μ) (embed4To6 ν))) :=
  ⟨fun T dT x μ hT =>
      ⟨hasDerivAt_dilatationCurrent_coordShift T dT x μ hT,
        fun α => hasDerivAt_specialConformalCurrent_coordShift T dT x μ α hT⟩,
    fun S x => ⟨S.dilatationDiv_eq_trace x, fun α => S.specialConformalDiv_eq x α⟩,
    emRadiationTensor_nontrivial_conformal_witness,
    ⟨cosmologicalConstantTensor_negative_control.1,
      cosmologicalConstantTensor_negative_control.2.2.1⟩,
    fun _ _ hX hY => so42_comm_closed hX hY,
    ⟨so42Pair_card, fun p => so42Gen_isSO42 p.1.1 p.1.2, so42Basis_linearIndependent,
      fun _ hX => so42_span_expansion hX⟩,
    ⟨conformalD_isSO42, fun μ => ⟨conformalP_isSO42 μ, conformalK_isSO42 μ⟩,
      fun μ => ⟨conformal_bracket_D_P μ, conformal_bracket_D_K μ⟩,
      fun μ ν => ⟨conformal_bracket_P_P μ ν, conformal_bracket_K_K μ ν,
        conformal_bracket_K_P μ ν⟩⟩⟩

end

end PhysProof.Physics.QFT.ScaleToConformal4D

assert_no_sorry PhysProof.Physics.QFT.ScaleToConformal4D.StressTensor4D.dilatationDiv_eq_trace
assert_pure_kernel PhysProof.Physics.QFT.ScaleToConformal4D.StressTensor4D.dilatationDiv_eq_trace
assert_no_sorry PhysProof.Physics.QFT.ScaleToConformal4D.StressTensor4D.specialConformalDiv_eq
assert_pure_kernel PhysProof.Physics.QFT.ScaleToConformal4D.StressTensor4D.specialConformalDiv_eq
assert_no_sorry PhysProof.Physics.QFT.ScaleToConformal4D.StressTensor4D.polchinski_virial_current_iff
assert_pure_kernel PhysProof.Physics.QFT.ScaleToConformal4D.StressTensor4D.polchinski_virial_current_iff
assert_no_sorry PhysProof.Physics.QFT.ScaleToConformal4D.so42_comm_closed
assert_pure_kernel PhysProof.Physics.QFT.ScaleToConformal4D.so42_comm_closed
assert_no_sorry PhysProof.Physics.QFT.ScaleToConformal4D.so42Basis_linearIndependent
assert_pure_kernel PhysProof.Physics.QFT.ScaleToConformal4D.so42Basis_linearIndependent
assert_no_sorry PhysProof.Physics.QFT.ScaleToConformal4D.so42_span_expansion
assert_pure_kernel PhysProof.Physics.QFT.ScaleToConformal4D.so42_span_expansion
assert_no_sorry PhysProof.Physics.QFT.ScaleToConformal4D.conformal_bracket_D_P
assert_pure_kernel PhysProof.Physics.QFT.ScaleToConformal4D.conformal_bracket_D_P
assert_no_sorry PhysProof.Physics.QFT.ScaleToConformal4D.conformal_bracket_D_K
assert_pure_kernel PhysProof.Physics.QFT.ScaleToConformal4D.conformal_bracket_D_K
assert_no_sorry PhysProof.Physics.QFT.ScaleToConformal4D.conformal_bracket_K_P
assert_pure_kernel PhysProof.Physics.QFT.ScaleToConformal4D.conformal_bracket_K_P
assert_no_sorry PhysProof.Physics.QFT.ScaleToConformal4D.scale_to_conformal_4d_and_so42_lie_algebra
assert_pure_kernel PhysProof.Physics.QFT.ScaleToConformal4D.scale_to_conformal_4d_and_so42_lie_algebra
