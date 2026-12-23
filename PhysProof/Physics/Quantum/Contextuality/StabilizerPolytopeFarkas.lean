import PhysProof.Physics.Quantum.Pauli
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Util.AssertNoSorry

/-! Stabilizer Polytopes — Farkas magic witnesses, robustness of magic, and Wigner monotonicity. -/

set_option linter.style.longLine false

open scoped BigOperators ComplexOrder Kronecker Matrix
open PhysProof.Quantum.Pauli

namespace PhysProof.Quantum.Contextuality.StabilizerPolytope

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
abbrev Op2 := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ

noncomputable def blochDensity (r : Fin 3 → ℝ) : Mat2 :=
  (1 / 2 : ℂ) • (σI + (r 0 : ℂ) • σX + (r 1 : ℂ) • σY + (r 2 : ℂ) • σZ)

theorem blochDensity_isHermitian (r : Fin 3 → ℝ) : (blochDensity r).IsHermitian := by
  change (blochDensity r)ᴴ = blochDensity r
  unfold blochDensity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, σI, σX, σY, σZ, Complex.conj_ofReal]

theorem blochDensity_trace (r : Fin 3 → ℝ) : Matrix.trace (blochDensity r) = 1 := by
  unfold blochDensity
  simp only [Matrix.trace_smul, Matrix.trace_add, trace_σI, trace_σX, trace_σY, trace_σZ,
    smul_eq_mul, mul_zero, add_zero]
  norm_num

theorem blochDensity_trace_σX (r : Fin 3 → ℝ) : Matrix.trace (blochDensity r * σX) = (r 0 : ℂ) := by
  unfold blochDensity
  simp [Matrix.trace_fin_two, σI, σX, σY, σZ]
  ring

theorem blochDensity_trace_σY (r : Fin 3 → ℝ) : Matrix.trace (blochDensity r * σY) = (r 1 : ℂ) := by
  unfold blochDensity
  simp [Matrix.trace_fin_two, σI, σX, σY, σZ]
  ring_nf
  simp [Complex.I_sq]

theorem blochDensity_trace_σZ (r : Fin 3 → ℝ) : Matrix.trace (blochDensity r * σZ) = (r 2 : ℂ) := by
  unfold blochDensity
  simp [Matrix.trace_fin_two, σI, σX, σY, σZ]
  ring

theorem blochDensity_posSemidef (r : Fin 3 → ℝ)
    (hball : r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 ≤ 1) : (blochDensity r).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨blochDensity_isHermitian r, fun v => ?_⟩
  set a : ℝ := (v 0).re
  set b : ℝ := (v 0).im
  set c : ℝ := (v 1).re
  set d : ℝ := (v 1).im
  have hv0 : v 0 = ⟨a, b⟩ := (Complex.eta (v 0)).symm
  have hv1 : v 1 = ⟨c, d⟩ := (Complex.eta (v 1)).symm
  have hre :
      (star v ⬝ᵥ (blochDensity r *ᵥ v)).re =
        ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) +
          (r 0 * (2 * (a * c + b * d)) +
           r 1 * (2 * (a * d - b * c)) +
           r 2 * ((a ^ 2 + b ^ 2) - (c ^ 2 + d ^ 2)))) / 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
      blochDensity, Matrix.smul_apply, Matrix.add_apply, σI, σX, σY, σZ,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, hv0, hv1]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him : (star v ⬝ᵥ (blochDensity r *ᵥ v)).im = 0 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
      blochDensity, Matrix.smul_apply, Matrix.add_apply, σI, σX, σY, σZ,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, hv0, hv1]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [Complex.le_def]
  refine ⟨?_, by rw [Complex.zero_im, him]⟩
  simp only [Complex.zero_re, hre]
  set N : ℝ := a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2
  set X : ℝ := 2 * (a * c + b * d)
  set Y : ℝ := 2 * (a * d - b * c)
  set Z : ℝ := (a ^ 2 + b ^ 2) - (c ^ 2 + d ^ 2)
  have hN : 0 ≤ N := by positivity
  have hhopf : X ^ 2 + Y ^ 2 + Z ^ 2 = N ^ 2 := by
    simp only [N, X, Y, Z]; ring
  have hcs :
      (r 0 * X + r 1 * Y + r 2 * Z) ^ 2 ≤
        (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2) * (X ^ 2 + Y ^ 2 + Z ^ 2) := by
    have hdiff :
        (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2) * (X ^ 2 + Y ^ 2 + Z ^ 2) -
          (r 0 * X + r 1 * Y + r 2 * Z) ^ 2 =
        (r 0 * Y - r 1 * X) ^ 2 + (r 0 * Z - r 2 * X) ^ 2 + (r 1 * Z - r 2 * Y) ^ 2 := by ring
    nlinarith [sq_nonneg (r 0 * Y - r 1 * X), sq_nonneg (r 0 * Z - r 2 * X),
      sq_nonneg (r 1 * Z - r 2 * Y)]
  have hsq : (r 0 * X + r 1 * Y + r 2 * Z) ^ 2 ≤ N ^ 2 := by
    have hX2 : 0 ≤ X ^ 2 + Y ^ 2 + Z ^ 2 := by positivity
    calc (r 0 * X + r 1 * Y + r 2 * Z) ^ 2
        ≤ (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2) * (X ^ 2 + Y ^ 2 + Z ^ 2) := hcs
      _ ≤ 1 * (X ^ 2 + Y ^ 2 + Z ^ 2) := mul_le_mul_of_nonneg_right hball hX2
      _ = N ^ 2 := by rw [one_mul, hhopf]
  have habs : |r 0 * X + r 1 * Y + r 2 * Z| ≤ N := by
    nlinarith [abs_nonneg (r 0 * X + r 1 * Y + r 2 * Z), sq_abs (r 0 * X + r 1 * Y + r 2 * Z)]
  have hlin : -(r 0 * X + r 1 * Y + r 2 * Z) ≤ N :=
    le_trans (neg_le_abs _) habs
  linarith

noncomputable def hadamardMat : Mat2 :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • !![1, 1; 1, -1]

noncomputable def phaseMat : Mat2 :=
  !![1, 0; 0, Complex.I]

private theorem inv_sqrt_two_sq_c :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem inv_sqrt_two_pow2_c :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (1 / 2 : ℂ) := by
  rw [sq, inv_sqrt_two_sq_c]

theorem hadamardMat_unitary :
    hadamardMat * hadamardMatᴴ = 1 ∧ hadamardMatᴴ * hadamardMat = 1 := by
  have hr2 := inv_sqrt_two_pow2_c
  constructor <;> (
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hadamardMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Complex.conj_ofReal] <;>
      ring_nf <;> simp [hr2])

theorem phaseMat_unitary :
    phaseMat * phaseMatᴴ = 1 ∧ phaseMatᴴ * phaseMat = 1 := by
  constructor <;> (
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [phaseMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Complex.conj_I])

def hadamardBloch (r : Fin 3 → ℝ) : Fin 3 → ℝ := ![r 2, -r 1, r 0]

def phaseBloch (r : Fin 3 → ℝ) : Fin 3 → ℝ := ![-r 1, r 0, r 2]

theorem hadamard_conj_blochDensity (r : Fin 3 → ℝ) :
    hadamardMat * blochDensity r * hadamardMatᴴ = blochDensity (hadamardBloch r) := by
  have hr2 := inv_sqrt_two_pow2_c
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardMat, blochDensity, hadamardBloch, σI, σX, σY, σZ,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.conj_ofReal] <;>
    ring_nf <;> simp [hr2] <;> ring

theorem phase_conj_blochDensity (r : Fin 3 → ℝ) :
    phaseMat * blochDensity r * phaseMatᴴ = blochDensity (phaseBloch r) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseMat, blochDensity, phaseBloch, σI, σX, σY, σZ,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.conj_I] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

def InConvexHull {m d : ℕ} (V : Fin m → Fin d → ℝ) (x : Fin d → ℝ) : Prop :=
  ∃ w : Fin m → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ k, x k = ∑ i, w i * V i k)

theorem farkas_separating_hyperplane {m d : ℕ}
    (V : Fin m → Fin d → ℝ) (x y : Fin d → ℝ) (B : ℝ)
    (hV : ∀ i, ∑ k, y k * V i k ≤ B)
    (hsep : B < ∑ k, y k * x k) :
    ¬ InConvexHull V x := by
  intro ⟨w, hw_nonneg, hw_sum, hcomb⟩
  have h1 : ∑ k, y k * x k = ∑ i, w i * (∑ k, y k * V i k) := by
    calc ∑ k, y k * x k
        = ∑ k, y k * (∑ i, w i * V i k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hcomb k]
      _ = ∑ k, ∑ i, w i * (y k * V i k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, ∑ k, w i * (y k * V i k) := Finset.sum_comm
      _ = ∑ i, w i * (∑ k, y k * V i k) := by
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have h2 : ∑ i, w i * (∑ k, y k * V i k) ≤ B := by
    calc ∑ i, w i * (∑ k, y k * V i k)
        ≤ ∑ i, w i * B := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hV i) (hw_nonneg i)
      _ = (∑ i, w i) * B := (Finset.sum_mul _ _ _).symm
      _ = B := by rw [hw_sum, one_mul]
  linarith

theorem robustness_of_magic_dual_lower_bound {m d : ℕ}
    (V : Fin m → Fin d → ℝ) (x y : Fin d → ℝ) (B : ℝ)
    (hB : 0 < B)
    (hV : ∀ i, |∑ k, y k * V i k| ≤ B)
    (c : Fin m → ℝ) (hc : ∀ k, x k = ∑ i, c i * V i k) :
    |∑ k, y k * x k| / B ≤ ∑ i, |c i| := by
  have h1 : ∑ k, y k * x k = ∑ i, c i * (∑ k, y k * V i k) := by
    calc ∑ k, y k * x k
        = ∑ k, y k * (∑ i, c i * V i k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hc k]
      _ = ∑ k, ∑ i, c i * (y k * V i k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, ∑ k, c i * (y k * V i k) := Finset.sum_comm
      _ = ∑ i, c i * (∑ k, y k * V i k) := by
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have h2 : |∑ k, y k * x k| ≤ (∑ i, |c i|) * B := by
    rw [h1]
    calc |∑ i, c i * (∑ k, y k * V i k)|
        ≤ ∑ i, |c i * (∑ k, y k * V i k)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |c i| * |∑ k, y k * V i k| := by
            refine Finset.sum_congr rfl fun i _ => abs_mul _ _
      _ ≤ ∑ i, |c i| * B := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hV i) (abs_nonneg _)
      _ = (∑ i, |c i|) * B := (Finset.sum_mul _ _ _).symm
  exact (div_le_iff₀ hB).mpr h2

def stabVertex1 (i : Fin 6) (k : Fin 3) : ℝ :=
  (![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]] :
    Fin 6 → Fin 3 → ℝ) i k

def InStabPolytope1 (r : Fin 3 → ℝ) : Prop := InConvexHull stabVertex1 r

def blochL1 (r : Fin 3 → ℝ) : ℝ := |r 0| + |r 1| + |r 2|

noncomputable def qubitFacetNegativity (r : Fin 3 → ℝ) : ℝ := max 0 ((blochL1 r - 1) / 2)

theorem inStabPolytope1_iff_l1_le_one (r : Fin 3 → ℝ) :
    InStabPolytope1 r ↔ blochL1 r ≤ 1 := by
  constructor
  · intro ⟨w, hw_nonneg, hw_sum, hcomb⟩
    have hr0 : r 0 = w 0 - w 1 := by
      have h := hcomb 0
      simp only [Fin.sum_univ_six, stabVertex1, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at h
      linarith
    have hr1 : r 1 = w 2 - w 3 := by
      have h := hcomb 1
      simp only [Fin.sum_univ_six, stabVertex1, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at h
      linarith
    have hr2 : r 2 = w 4 - w 5 := by
      have h := hcomb 2
      simp only [Fin.sum_univ_six, stabVertex1, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at h
      linarith
    have hsum6 : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 = 1 := by
      simpa [Fin.sum_univ_six] using hw_sum
    have ha0 : |w 0 - w 1| ≤ w 0 + w 1 := by
      rw [abs_le]; constructor <;> linarith [hw_nonneg 0, hw_nonneg 1]
    have ha1 : |w 2 - w 3| ≤ w 2 + w 3 := by
      rw [abs_le]; constructor <;> linarith [hw_nonneg 2, hw_nonneg 3]
    have ha2 : |w 4 - w 5| ≤ w 4 + w 5 := by
      rw [abs_le]; constructor <;> linarith [hw_nonneg 4, hw_nonneg 5]
    unfold blochL1
    rw [hr0, hr1, hr2]
    linarith
  · intro hl1
    set s : ℝ := (1 - blochL1 r) / 6
    have hs : 0 ≤ s := by unfold s; linarith
    let w : Fin 6 → ℝ :=
      ![max (r 0) 0 + s, max (-r 0) 0 + s,
        max (r 1) 0 + s, max (-r 1) 0 + s,
        max (r 2) 0 + s, max (-r 2) 0 + s]
    have hpos_neg : ∀ t : ℝ, max t 0 + max (-t) 0 = |t| := fun t => by
      by_cases ht : 0 ≤ t
      · rw [max_eq_left ht, max_eq_right (by linarith), abs_of_nonneg ht, add_zero]
      · rw [max_eq_right (le_of_not_ge ht), max_eq_left (by linarith), abs_of_neg (lt_of_not_ge ht), zero_add]
    have hpos_sub : ∀ t : ℝ, max t 0 - max (-t) 0 = t := fun t => by
      by_cases ht : 0 ≤ t
      · rw [max_eq_left ht, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right (le_of_not_ge ht), max_eq_left (by linarith)]; ring
    refine ⟨w, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · change 0 ≤ max (r 0) 0 + s; linarith [le_max_right (r 0) 0]
      · change 0 ≤ max (-r 0) 0 + s; linarith [le_max_right (-r 0) 0]
      · change 0 ≤ max (r 1) 0 + s; linarith [le_max_right (r 1) 0]
      · change 0 ≤ max (-r 1) 0 + s; linarith [le_max_right (-r 1) 0]
      · change 0 ≤ max (r 2) 0 + s; linarith [le_max_right (r 2) 0]
      · change 0 ≤ max (-r 2) 0 + s; linarith [le_max_right (-r 2) 0]
    · simp only [Fin.sum_univ_six, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h0 := hpos_neg (r 0)
      have h1 := hpos_neg (r 1)
      have h2 := hpos_neg (r 2)
      unfold s blochL1 at *
      linarith
    · intro k
      fin_cases k
      · change r 0 = ∑ i : Fin 6, w i * stabVertex1 i 0
        simp only [Fin.sum_univ_six, stabVertex1, w, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        linarith [hpos_sub (r 0)]
      · change r 1 = ∑ i : Fin 6, w i * stabVertex1 i 1
        simp only [Fin.sum_univ_six, stabVertex1, w, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        linarith [hpos_sub (r 1)]
      · change r 2 = ∑ i : Fin 6, w i * stabVertex1 i 2
        simp only [Fin.sum_univ_six, stabVertex1, w, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        linarith [hpos_sub (r 2)]

theorem blochL1_le_one_iff_eight_facets (r : Fin 3 → ℝ) :
    blochL1 r ≤ 1 ↔
      ∀ s : Fin 3 → Bool,
        ∑ k : Fin 3, (if s k then (1 : ℝ) else -1) * r k ≤ 1 := by
  constructor
  · intro hl1 s
    rw [Fin.sum_univ_three]
    have h0 : (if s 0 then (1 : ℝ) else -1) * r 0 ≤ |r 0| := by
      cases s 0 <;> simp [neg_le_abs, le_abs_self]
    have h1 : (if s 1 then (1 : ℝ) else -1) * r 1 ≤ |r 1| := by
      cases s 1 <;> simp [neg_le_abs, le_abs_self]
    have h2 : (if s 2 then (1 : ℝ) else -1) * r 2 ≤ |r 2| := by
      cases s 2 <;> simp [neg_le_abs, le_abs_self]
    unfold blochL1 at hl1
    linarith
  · intro hfac
    let s : Fin 3 → Bool := fun k => decide (0 ≤ r k)
    have hs := hfac s
    rw [Fin.sum_univ_three] at hs
    have hk : ∀ k : Fin 3, (if s k then (1 : ℝ) else -1) * r k = |r k| := fun k => by
      simp only [s]
      by_cases h : 0 ≤ r k
      · simp [h, abs_of_nonneg h]
      · simp [h, abs_of_neg (lt_of_not_ge h)]
    unfold blochL1
    rw [← hk 0, ← hk 1, ← hk 2]
    exact hs

theorem blochL1_hadamard (r : Fin 3 → ℝ) : blochL1 (hadamardBloch r) = blochL1 r := by
  unfold blochL1 hadamardBloch
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_neg]
  ring

theorem blochL1_phase (r : Fin 3 → ℝ) : blochL1 (phaseBloch r) = blochL1 r := by
  unfold blochL1 phaseBloch
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_neg]
  ring

theorem inStabPolytope1_hadamard_iff (r : Fin 3 → ℝ) :
    InStabPolytope1 (hadamardBloch r) ↔ InStabPolytope1 r := by
  rw [inStabPolytope1_iff_l1_le_one, inStabPolytope1_iff_l1_le_one, blochL1_hadamard]

theorem inStabPolytope1_phase_iff (r : Fin 3 → ℝ) :
    InStabPolytope1 (phaseBloch r) ↔ InStabPolytope1 r := by
  rw [inStabPolytope1_iff_l1_le_one, inStabPolytope1_iff_l1_le_one, blochL1_phase]

theorem qubitFacetNegativity_eq_zero_iff (r : Fin 3 → ℝ) :
    qubitFacetNegativity r = 0 ↔ InStabPolytope1 r := by
  rw [inStabPolytope1_iff_l1_le_one]
  unfold qubitFacetNegativity
  constructor
  · intro h
    have hle : (blochL1 r - 1) / 2 ≤ 0 := by
      have := le_max_right (0 : ℝ) ((blochL1 r - 1) / 2)
      linarith
    linarith
  · intro hl1
    exact max_eq_left (by linarith)

theorem blochL1_convex_le {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (hp_nonneg : ∀ j, 0 ≤ p j) (hp_sum : ∑ j, p j = 1)
    (T : ι → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hT : ∀ j r, blochL1 (T j r) = blochL1 r)
    (r : Fin 3 → ℝ) :
    blochL1 (fun k => ∑ j, p j * T j r k) ≤ blochL1 r := by
  have hk : ∀ k : Fin 3, |∑ j, p j * T j r k| ≤ ∑ j, p j * |T j r k| := fun k => by
    calc |∑ j, p j * T j r k|
        ≤ ∑ j, |p j * T j r k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, p j * |T j r k| := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (hp_nonneg j)]
  unfold blochL1
  calc |∑ j, p j * T j r 0| + |∑ j, p j * T j r 1| + |∑ j, p j * T j r 2|
      ≤ (∑ j, p j * |T j r 0|) + (∑ j, p j * |T j r 1|) + (∑ j, p j * |T j r 2|) := by
          linarith [hk 0, hk 1, hk 2]
    _ = ∑ j, p j * blochL1 (T j r) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by unfold blochL1; ring
    _ = ∑ j, p j * blochL1 r := by
          refine Finset.sum_congr rfl fun j _ => by rw [hT j r]
    _ = (∑ j, p j) * blochL1 r := (Finset.sum_mul _ _ _).symm
    _ = blochL1 r := by rw [hp_sum, one_mul]

theorem qubitFacetNegativity_clifford_mixture_monotone {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (hp_nonneg : ∀ j, 0 ≤ p j) (hp_sum : ∑ j, p j = 1)
    (T : ι → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hT : ∀ j r, blochL1 (T j r) = blochL1 r)
    (r : Fin 3 → ℝ) :
    qubitFacetNegativity (fun k => ∑ j, p j * T j r k) ≤ qubitFacetNegativity r := by
  have hle := blochL1_convex_le p hp_nonneg hp_sum T hT r
  unfold qubitFacetNegativity
  exact max_le_max_left 0 (by linarith)

noncomputable def blochT : Fin 3 → ℝ :=
  ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]

noncomputable def blochH : Fin 3 → ℝ :=
  ![1 / Real.sqrt 2, 0, 1 / Real.sqrt 2]

theorem blochT_unit_sphere : blochT 0 ^ 2 + blochT 1 ^ 2 + blochT 2 ^ 2 = 1 := by
  simp only [blochT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

theorem blochH_unit_sphere : blochH 0 ^ 2 + blochH 1 ^ 2 + blochH 2 ^ 2 = 1 := by
  simp only [blochH, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem blochT_valid_state : (blochDensity blochT).PosSemidef :=
  blochDensity_posSemidef blochT (le_of_eq blochT_unit_sphere)

theorem blochH_valid_state : (blochDensity blochH).PosSemidef :=
  blochDensity_posSemidef blochH (le_of_eq blochH_unit_sphere)

theorem blochT_not_in_stab1 : ¬ InStabPolytope1 blochT := by
  refine farkas_separating_hyperplane stabVertex1 blochT ![1, 1, 1] 1 ?_ ?_
  · intro i
    fin_cases i <;>
      simp [Fin.sum_univ_three, stabVertex1]
  · simp only [Fin.sum_univ_three, blochT, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, one_mul]
    have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt3_gt1 : (1 : ℝ) < Real.sqrt 3 := by
      rw [show (1 : ℝ) = Real.sqrt 1 from by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hval : 1 / Real.sqrt 3 + 1 / Real.sqrt 3 + 1 / Real.sqrt 3 = Real.sqrt 3 := by
      field_simp
      linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    linarith

theorem blochH_not_in_stab1 : ¬ InStabPolytope1 blochH := by
  refine farkas_separating_hyperplane stabVertex1 blochH ![1, 0, 1] 1 ?_ ?_
  · intro i
    fin_cases i <;>
      simp [Fin.sum_univ_three, stabVertex1]
  · simp only [Fin.sum_univ_three, blochH, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, one_mul, zero_mul, add_zero]
    have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 from by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hval : 1 / Real.sqrt 2 + 1 / Real.sqrt 2 = Real.sqrt 2 := by
      field_simp
      linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith

theorem blochT_rom_ge_sqrt3 (c : Fin 6 → ℝ)
    (hc : ∀ k, blochT k = ∑ i, c i * stabVertex1 i k) :
    Real.sqrt 3 ≤ ∑ i, |c i| := by
  have h := robustness_of_magic_dual_lower_bound stabVertex1 blochT ![1, 1, 1] 1
    (by norm_num) ?_ c hc
  · simp only [div_one, Fin.sum_univ_three, blochT, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, one_mul] at h
    have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hval : 1 / Real.sqrt 3 + 1 / Real.sqrt 3 + 1 / Real.sqrt 3 = Real.sqrt 3 := by
      field_simp
      linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [hval, abs_of_pos hsqrt3_pos] at h
    exact h
  · intro i
    fin_cases i <;>
      simp [Fin.sum_univ_three, stabVertex1]

theorem blochT_rom_attained :
    ∃ c : Fin 6 → ℝ,
      (∑ i, c i = 1) ∧
      (∀ k, blochT k = ∑ i, c i * stabVertex1 i k) ∧
      (∑ i, |c i| = Real.sqrt 3) := by
  set a : ℝ := (Real.sqrt 3 + 1) / 6
  set b : ℝ := (Real.sqrt 3 - 1) / 6
  have hsqrt3_gt1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have ha : 0 ≤ a := by unfold a; linarith
  have hb : 0 ≤ b := by unfold b; linarith
  refine ⟨![a, -b, a, -b, a, -b], ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    unfold a b; ring
  · intro k
    have hinv : 1 / Real.sqrt 3 = Real.sqrt 3 / 3 := by
      have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      field_simp
      linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    fin_cases k
    · change blochT 0 = ∑ i : Fin 6, ![a, -b, a, -b, a, -b] i * stabVertex1 i 0
      simp only [Fin.sum_univ_six, blochT, stabVertex1, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      rw [hinv]; unfold a b; ring
    · change blochT 1 = ∑ i : Fin 6, ![a, -b, a, -b, a, -b] i * stabVertex1 i 1
      simp only [Fin.sum_univ_six, blochT, stabVertex1, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      rw [hinv]; unfold a b; ring
    · change blochT 2 = ∑ i : Fin 6, ![a, -b, a, -b, a, -b] i * stabVertex1 i 2
      simp only [Fin.sum_univ_six, blochT, stabVertex1, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      rw [hinv]; unfold a b; ring
  · simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      abs_neg, abs_of_nonneg ha, abs_of_nonneg hb]
    unfold a b; ring

theorem blochH_rom_ge_sqrt2 (c : Fin 6 → ℝ)
    (hc : ∀ k, blochH k = ∑ i, c i * stabVertex1 i k) :
    Real.sqrt 2 ≤ ∑ i, |c i| := by
  have h := robustness_of_magic_dual_lower_bound stabVertex1 blochH ![1, 0, 1] 1
    (by norm_num) ?_ c hc
  · simp only [div_one, Fin.sum_univ_three, blochH, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, one_mul, zero_mul, add_zero] at h
    have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hval : 1 / Real.sqrt 2 + 1 / Real.sqrt 2 = Real.sqrt 2 := by
      field_simp
      linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hval, abs_of_pos hsqrt2_pos] at h
    exact h
  · intro i
    fin_cases i <;>
      simp [Fin.sum_univ_three, stabVertex1]

theorem blochH_rom_attained :
    ∃ c : Fin 6 → ℝ,
      (∑ i, c i = 1) ∧
      (∀ k, blochH k = ∑ i, c i * stabVertex1 i k) ∧
      (∑ i, |c i| = Real.sqrt 2) := by
  set a : ℝ := (Real.sqrt 2 + 1) / 4
  set b : ℝ := (Real.sqrt 2 - 1) / 4
  have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have ha : 0 ≤ a := by unfold a; linarith
  have hb : 0 ≤ b := by unfold b; linarith
  refine ⟨![a, -b, 0, 0, a, -b], ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    unfold a b; ring
  · intro k
    have hinv : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
      have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      field_simp
      linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    fin_cases k
    · change blochH 0 = ∑ i : Fin 6, ![a, -b, 0, 0, a, -b] i * stabVertex1 i 0
      simp only [Fin.sum_univ_six, blochH, stabVertex1, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      rw [hinv]; unfold a b; ring
    · change blochH 1 = ∑ i : Fin 6, ![a, -b, 0, 0, a, -b] i * stabVertex1 i 1
      simp only [Fin.sum_univ_six, blochH, stabVertex1, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    · change blochH 2 = ∑ i : Fin 6, ![a, -b, 0, 0, a, -b] i * stabVertex1 i 2
      simp only [Fin.sum_univ_six, blochH, stabVertex1, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      rw [hinv]; unfold a b; ring
  · simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      abs_neg, abs_zero, abs_of_nonneg ha, abs_of_nonneg hb]
    unfold a b; ring

theorem stabVertex1_mem_stab1 (i : Fin 6) : InStabPolytope1 (stabVertex1 i) := by
  rw [inStabPolytope1_iff_l1_le_one]
  fin_cases i <;> simp [blochL1, stabVertex1]

theorem maximallyMixed1_mem_stab1 : InStabPolytope1 ![0, 0, 0] := by
  rw [inStabPolytope1_iff_l1_le_one]
  simp [blochL1]

noncomputable def pauli1 (a : Fin 4) : Mat2 :=
  (![σI, σX, σY, σZ] : Fin 4 → Mat2) a

noncomputable def pauli2 (k : Fin 15) : Op2 :=
  let idx := k.val + 1
  pauli1 ⟨idx / 4, by omega⟩ ⊗ₖ pauli1 ⟨idx % 4, by omega⟩

noncomputable def ketCS : Fin 2 × Fin 2 → ℂ := fun p =>
  match p with
  | (1, 1) => Complex.I / 2
  | _ => 1 / 2

noncomputable def rhoCS : Op2 := Matrix.vecMulVec ketCS (star ketCS)

private theorem outer_posSemidef {ι : Type*} [Finite ι] (u : ι → ℂ) :
    (Matrix.vecMulVec u (star u)).PosSemidef := by
  have := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · change (Matrix.vecMulVec u (star u))ᴴ = Matrix.vecMulVec u (star u)
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · have hquad :
        star v ⬝ᵥ (Matrix.vecMulVec u (star u) *ᵥ v) =
          star (star u ⬝ᵥ v) * (star u ⬝ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
        star_sum, star_mul', star_star]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hquad, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.le_def]
    refine ⟨?_, ?_⟩
    · rw [Complex.zero_re, Complex.ofReal_re]
      exact sq_nonneg _
    · rw [Complex.zero_im, Complex.ofReal_im]

private theorem trace_vecMulVec_mul {ι : Type*} [Fintype ι]
    (u : ι → ℂ) (A : Matrix ι ι ℂ) :
    Matrix.trace (Matrix.vecMulVec u (star u) * A) = star u ⬝ᵥ (A *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem ketCS_norm : star ketCS ⬝ᵥ ketCS = 1 := by
  simp [ketCS, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.conj_I, map_ofNat]
  ring_nf
  simp [Complex.I_sq]
  norm_num

theorem rhoCS_posSemidef : rhoCS.PosSemidef := outer_posSemidef ketCS

theorem rhoCS_trace : Matrix.trace rhoCS = 1 := by
  unfold rhoCS
  simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, ketCS, Fintype.sum_prod_type,
    Fin.sum_univ_two, Complex.conj_I, map_ofNat]
  ring_nf
  simp [Complex.I_sq]
  norm_num

def csDualInt (k : Fin 15) : ℤ :=
  match k.val with
  | 0 => 1
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => -1
  | 11 => 0
  | 12 => 1
  | 13 => -1
  | _ => 0

noncomputable def pauli2Expectation (ρ : Op2) (k : Fin 15) : ℝ :=
  (Matrix.trace (ρ * pauli2 k)).re

theorem rhoCS_pauli2Expectation (k : Fin 15) :
    pauli2Expectation rhoCS k = (csDualInt k : ℝ) / 2 := by
  unfold pauli2Expectation rhoCS
  rw [trace_vecMulVec_mul]
  fin_cases k <;>
    (dsimp only [pauli2, pauli1, csDualInt];
     simp [ketCS, dotProduct, Matrix.mulVec, σI, σX, σY, σZ,
       Fintype.sum_prod_type, Fin.sum_univ_two, Complex.conj_I, map_ofNat];
     norm_num)

def IsStabilizer2PauliVec (s : Fin 15 → ℝ) : Prop :=
  (∀ k, |s k| ≤ 1) ∧ (∑ k : Fin 15, |s k| ≤ 3)

def ket00OpVec : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 0) then 1 else 0

noncomputable def rho00 : Op2 := Matrix.vecMulVec ket00OpVec (star ket00OpVec)

theorem rho00_posSemidef : rho00.PosSemidef := outer_posSemidef ket00OpVec

private theorem trace_vecMulVec {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    Matrix.trace (Matrix.vecMulVec u (star u)) = star u ⬝ᵥ u := by
  classical
  rw [← Matrix.mul_one (Matrix.vecMulVec u (star u)), trace_vecMulVec_mul, Matrix.one_mulVec]

theorem rho00_trace : Matrix.trace rho00 = 1 := by
  unfold rho00
  rw [trace_vecMulVec]
  simp [ket00OpVec, dotProduct]

theorem rho00_pauli2Expectation (k : Fin 15) :
    pauli2Expectation rho00 k = if k.val = 2 ∨ k.val = 11 ∨ k.val = 14 then 1 else 0 := by
  unfold pauli2Expectation rho00
  rw [trace_vecMulVec_mul]
  fin_cases k <;>
    simp [pauli2, pauli1, ket00OpVec, dotProduct, Matrix.mulVec, σI, σX, σY, σZ]

theorem pauli2Expectation_rho00_isStabilizer2 :
    IsStabilizer2PauliVec (pauli2Expectation rho00) := by
  constructor
  · intro k; rw [rho00_pauli2Expectation k]; fin_cases k <;> simp
  · simp_rw [rho00_pauli2Expectation]
    simp [Fin.sum_univ_succ]
    norm_num

noncomputable def ketPPOpVec : Fin 2 × Fin 2 → ℂ := fun _ => (1 / 2 : ℂ)

noncomputable def rhoPP : Op2 := Matrix.vecMulVec ketPPOpVec (star ketPPOpVec)

theorem rhoPP_posSemidef : rhoPP.PosSemidef := outer_posSemidef ketPPOpVec

theorem rhoPP_trace : Matrix.trace rhoPP = 1 := by
  unfold rhoPP
  rw [trace_vecMulVec]
  simp [ketPPOpVec, dotProduct]
  norm_num

theorem rhoPP_pauli2Expectation (k : Fin 15) :
    pauli2Expectation rhoPP k = if k.val = 0 ∨ k.val = 3 ∨ k.val = 4 then 1 else 0 := by
  unfold pauli2Expectation rhoPP
  rw [trace_vecMulVec_mul]
  fin_cases k <;>
    (dsimp only [pauli2, pauli1];
     simp [ketPPOpVec, dotProduct, Matrix.mulVec, σI, σX, σY, σZ,
       Fintype.sum_prod_type, Fin.sum_univ_two] <;>
     norm_num)

theorem pauli2Expectation_rhoPP_isStabilizer2 :
    IsStabilizer2PauliVec (pauli2Expectation rhoPP) := by
  constructor
  · intro k; rw [rhoPP_pauli2Expectation k]; fin_cases k <;> simp
  · simp_rw [rhoPP_pauli2Expectation]
    simp [Fin.sum_univ_succ]
    norm_num

theorem csDual_on_rhoPP_eq_three :
    ∑ k : Fin 15, (csDualInt k : ℝ) * pauli2Expectation rhoPP k = 3 := by
  simp_rw [rhoPP_pauli2Expectation]
  simp [Fin.sum_univ_succ, csDualInt]
  norm_num

theorem ket00_isStabilizer2PauliVec :
    IsStabilizer2PauliVec (fun k : Fin 15 => if k.val = 2 ∨ k.val = 11 ∨ k.val = 14 then 1 else 0) := by
  convert pauli2Expectation_rho00_isStabilizer2 using 1
  ext k
  exact (rho00_pauli2Expectation k).symm

theorem csDualInt_abs_le_one (k : Fin 15) : |(csDualInt k : ℝ)| ≤ 1 := by
  fin_cases k <;> simp [csDualInt]

theorem csDual_bound_on_stab2 (s : Fin 15 → ℝ) (hs : IsStabilizer2PauliVec s) :
    |∑ k : Fin 15, (csDualInt k : ℝ) * s k| ≤ 3 := by
  calc |∑ k : Fin 15, (csDualInt k : ℝ) * s k|
      ≤ ∑ k : Fin 15, |(csDualInt k : ℝ) * s k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin 15, |(csDualInt k : ℝ)| * |s k| := by
          refine Finset.sum_congr rfl fun k _ => abs_mul _ _
    _ ≤ ∑ k : Fin 15, 1 * |s k| := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right (csDualInt_abs_le_one k) (abs_nonneg _)
    _ = ∑ k : Fin 15, |s k| := by simp
    _ ≤ 3 := hs.2

theorem csDual_on_rhoCS :
    ∑ k : Fin 15, (csDualInt k : ℝ) * pauli2Expectation rhoCS k = 6 := by
  have h : ∀ k : Fin 15,
      (csDualInt k : ℝ) * pauli2Expectation rhoCS k = (csDualInt k : ℝ) ^ 2 / 2 := fun k => by
    rw [rhoCS_pauli2Expectation k]; ring
  simp_rw [h]
  simp [Fin.sum_univ_succ, csDualInt]
  norm_num

theorem rhoCS_not_in_stab2_hull {m : ℕ} (V : Fin m → Fin 15 → ℝ)
    (hV : ∀ i, IsStabilizer2PauliVec (V i)) :
    ¬ InConvexHull V (pauli2Expectation rhoCS) := by
  refine farkas_separating_hyperplane V (pauli2Expectation rhoCS)
    (fun k => (csDualInt k : ℝ)) 3 ?_ ?_
  · intro i
    exact le_trans (le_abs_self _) (csDual_bound_on_stab2 (V i) (hV i))
  · rw [csDual_on_rhoCS]
    norm_num

theorem rhoCS_rom_ge_two {m : ℕ} (V : Fin m → Fin 15 → ℝ)
    (hV : ∀ i, IsStabilizer2PauliVec (V i))
    (c : Fin m → ℝ) (hc : ∀ k, pauli2Expectation rhoCS k = ∑ i, c i * V i k) :
    (2 : ℝ) ≤ ∑ i, |c i| := by
  have h := robustness_of_magic_dual_lower_bound V (pauli2Expectation rhoCS)
    (fun k => (csDualInt k : ℝ)) 3 (by norm_num)
    (fun i => csDual_bound_on_stab2 (V i) (hV i)) c hc
  rw [csDual_on_rhoCS] at h
  norm_num at h
  exact h

abbrev Phase3 := ZMod 3 × ZMod 3

def IsQuasiprob3 (w : Phase3 → ℝ) : Prop := ∑ u : Phase3, w u = 1

def wignerNegativity (w : Phase3 → ℝ) : ℝ := ∑ u : Phase3, max 0 (-w u)

def wignerL1 (w : Phase3 → ℝ) : ℝ := ∑ u : Phase3, |w u|

theorem wignerL1_eq_one_add_two_neg (w : Phase3 → ℝ) (hw : IsQuasiprob3 w) :
    wignerL1 w = 1 + 2 * wignerNegativity w := by
  have hpt : ∀ u : Phase3, |w u| = w u + 2 * max 0 (-w u) := fun u => by
    by_cases h : 0 ≤ w u
    · rw [abs_of_nonneg h, max_eq_left (by linarith)]; ring
    · rw [abs_of_neg (lt_of_not_ge h), max_eq_right (by linarith)]; ring
  unfold wignerL1 wignerNegativity
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw]

theorem wignerNegativity_nonneg (w : Phase3 → ℝ) : 0 ≤ wignerNegativity w :=
  Finset.sum_nonneg fun _ _ => le_max_left 0 _

theorem wignerNegativity_eq_zero_iff (w : Phase3 → ℝ) :
    wignerNegativity w = 0 ↔ ∀ u, 0 ≤ w u := by
  unfold wignerNegativity
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => le_max_left 0 _)]
  constructor
  · intro h u
    have hu := h u (Finset.mem_univ u)
    have hle : -w u ≤ 0 := by linarith [le_max_right (0 : ℝ) (-w u)]
    linarith
  · intro h u _
    exact max_eq_left (by linarith [h u])

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure SymplecticAffine3 where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
  d : ZMod 3
  det_one : a * d - b * c = 1
  sq : ZMod 3
  sp : ZMod 3

def SymplecticAffine3.apply (g : SymplecticAffine3) (u : Phase3) : Phase3 :=
  (g.a * u.1 + g.b * u.2 + g.sq, g.c * u.1 + g.d * u.2 + g.sp)

def SymplecticAffine3.invApply (g : SymplecticAffine3) (v : Phase3) : Phase3 :=
  let q' := v.1 - g.sq
  let p' := v.2 - g.sp
  (g.d * q' - g.b * p', -g.c * q' + g.a * p')

def SymplecticAffine3.toEquiv (g : SymplecticAffine3) : Phase3 ≃ Phase3 where
  toFun := g.apply
  invFun := g.invApply
  left_inv u := by
    ext
    · simp only [SymplecticAffine3.apply, SymplecticAffine3.invApply]
      calc g.d * (g.a * u.1 + g.b * u.2 + g.sq - g.sq) -
              g.b * (g.c * u.1 + g.d * u.2 + g.sp - g.sp)
          = (g.a * g.d - g.b * g.c) * u.1 := by ring
        _ = u.1 := by rw [g.det_one, one_mul]
    · simp only [SymplecticAffine3.apply, SymplecticAffine3.invApply]
      calc -g.c * (g.a * u.1 + g.b * u.2 + g.sq - g.sq) +
              g.a * (g.c * u.1 + g.d * u.2 + g.sp - g.sp)
          = (g.a * g.d - g.b * g.c) * u.2 := by ring
        _ = u.2 := by rw [g.det_one, one_mul]
  right_inv v := by
    ext
    · simp only [SymplecticAffine3.apply, SymplecticAffine3.invApply]
      calc g.a * (g.d * (v.1 - g.sq) - g.b * (v.2 - g.sp)) +
              g.b * (-g.c * (v.1 - g.sq) + g.a * (v.2 - g.sp)) + g.sq
          = (g.a * g.d - g.b * g.c) * (v.1 - g.sq) + g.sq := by ring
        _ = v.1 := by rw [g.det_one, one_mul, sub_add_cancel]
    · simp only [SymplecticAffine3.apply, SymplecticAffine3.invApply]
      calc g.c * (g.d * (v.1 - g.sq) - g.b * (v.2 - g.sp)) +
              g.d * (-g.c * (v.1 - g.sq) + g.a * (v.2 - g.sp)) + g.sp
          = (g.a * g.d - g.b * g.c) * (v.2 - g.sp) + g.sp := by ring
        _ = v.2 := by rw [g.det_one, one_mul, sub_add_cancel]

def SymplecticAffine3.push (g : SymplecticAffine3) (w : Phase3 → ℝ) : Phase3 → ℝ :=
  fun v => w (g.toEquiv.symm v)

theorem wignerNegativity_symplectic_invariant (g : SymplecticAffine3) (w : Phase3 → ℝ) :
    wignerNegativity (g.push w) = wignerNegativity w := by
  unfold wignerNegativity SymplecticAffine3.push
  exact Equiv.sum_comp g.toEquiv.symm (fun u => max 0 (-w u))

theorem isQuasiprob3_symplectic_invariant (g : SymplecticAffine3) (w : Phase3 → ℝ)
    (hw : IsQuasiprob3 w) : IsQuasiprob3 (g.push w) := by
  unfold IsQuasiprob3 SymplecticAffine3.push
  rw [Equiv.sum_comp g.toEquiv.symm w]
  exact hw

def IsStochasticChannel3 (T : Phase3 → Phase3 → ℝ) : Prop :=
  (∀ u v, 0 ≤ T u v) ∧ (∀ v, ∑ u : Phase3, T u v = 1)

theorem wignerNegativity_stochastic_monotone
    (T : Phase3 → Phase3 → ℝ) (hT : IsStochasticChannel3 T) (w : Phase3 → ℝ) :
    wignerNegativity (fun u => ∑ v : Phase3, T u v * w v) ≤ wignerNegativity w := by
  have hpt : ∀ u : Phase3,
      max 0 (-(∑ v : Phase3, T u v * w v)) ≤ ∑ v : Phase3, T u v * max 0 (-w v) := fun u => by
    apply max_le
    · exact Finset.sum_nonneg fun v _ => mul_nonneg (hT.1 u v) (le_max_left 0 _)
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (le_max_right 0 (-w v)) (hT.1 u v)
  unfold wignerNegativity
  calc ∑ u : Phase3, max 0 (-(∑ v : Phase3, T u v * w v))
      ≤ ∑ u : Phase3, ∑ v : Phase3, T u v * max 0 (-w v) :=
        Finset.sum_le_sum fun u _ => hpt u
    _ = ∑ v : Phase3, ∑ u : Phase3, T u v * max 0 (-w v) := Finset.sum_comm
    _ = ∑ v : Phase3, (∑ u : Phase3, T u v) * max 0 (-w v) := by
        refine Finset.sum_congr rfl fun v _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ v : Phase3, max 0 (-w v) := by
        refine Finset.sum_congr rfl fun v _ => by rw [hT.2 v, one_mul]

theorem wigner_nonneg_preserved_by_stochastic
    (T : Phase3 → Phase3 → ℝ) (hT : IsStochasticChannel3 T) (w : Phase3 → ℝ)
    (hw : ∀ v, 0 ≤ w v) : ∀ u, 0 ≤ ∑ v : Phase3, T u v * w v := by
  intro u
  exact Finset.sum_nonneg fun v _ => mul_nonneg (hT.1 u v) (hw v)

noncomputable def omega3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

private theorem omega3_cube : omega3 ^ 3 = 1 := by
  unfold omega3
  rw [← Complex.exp_natCast_mul]
  have h : ((3 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 3) = 2 * ↑Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private theorem omega3_conj : star omega3 = omega3 ^ 2 := by
  have hnorm : omega3 * star omega3 = 1 := by
    unfold omega3
    rw [RCLike.star_def, ← Complex.exp_conj]
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    rw [← Complex.exp_add]
    have h0 : 2 * ↑Real.pi * Complex.I / 3 + 2 * ↑Real.pi * -Complex.I / 3 = 0 := by ring
    rw [h0, Complex.exp_zero]
  have hcube : omega3 * omega3 ^ 2 = 1 := by
    rw [← pow_succ', omega3_cube]
  have hne : omega3 ≠ 0 := Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (hnorm.trans hcube.symm)

private theorem omega3_sum : 1 + omega3 + omega3 ^ 2 = 0 := by
  have hne : omega3 - 1 ≠ 0 := by
    intro h0
    have h1 : omega3 = 1 := sub_eq_zero.mp h0
    have him : omega3.im = 0 := by rw [h1]; simp
    have him2 : omega3.im = Real.sin (2 * Real.pi / 3) := by
      unfold omega3
      have harg : 2 * (Real.pi : ℂ) * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_im]
    have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
    rw [him2, hsin] at him
    have hpos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
    linarith
  have hfac : (omega3 - 1) * (1 + omega3 + omega3 ^ 2) = 0 := by
    have : (omega3 - 1) * (1 + omega3 + omega3 ^ 2) = omega3 ^ 3 - 1 := by ring
    rw [this, omega3_cube, sub_self]
  exact (mul_eq_zero.mp hfac).resolve_left hne

noncomputable def grossPhasePoint (u : Phase3) : Mat3 :=
  Matrix.of fun j k : Fin 3 =>
    if (j.val + k.val) % 3 = (2 * u.1.val) % 3 then
      omega3 ^ ((u.2.val * (j.val + 3 - k.val)) % 3)
    else 0

noncomputable def ketStrange3 : Fin 3 → ℂ :=
  ![0, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹, -((Real.sqrt 2 : ℝ) : ℂ)⁻¹]

noncomputable def rhoStrange3 : Mat3 := Matrix.vecMulVec ketStrange3 (star ketStrange3)

noncomputable def ketZero3 : Fin 3 → ℂ := ![1, 0, 0]

noncomputable def rhoZero3 : Mat3 := Matrix.vecMulVec ketZero3 (star ketZero3)

noncomputable def grossWigner (ρ : Mat3) (u : Phase3) : ℝ :=
  (Matrix.trace (ρ * grossPhasePoint u)).re / 3

private theorem strange_quad (A : Mat3) :
    star ketStrange3 ⬝ᵥ (A *ᵥ ketStrange3) =
      (1 / 2 : ℂ) * (A 1 1 - A 1 2 - A 2 1 + A 2 2) := by
  have hr2 := inv_sqrt_two_pow2_c
  simp only [ketStrange3, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.star_apply,
    RCLike.star_def, map_zero, map_neg, map_inv₀, Complex.conj_ofReal]
  ring_nf
  rw [hr2]
  ring

private theorem zero3_quad (A : Mat3) :
    star ketZero3 ⬝ᵥ (A *ᵥ ketZero3) = A 0 0 := by
  simp [ketZero3, dotProduct, Matrix.mulVec, Fin.sum_univ_three]

theorem grossWigner_strange_at_origin : grossWigner rhoStrange3 (0, 0) = -(1 / 3 : ℝ) := by
  unfold grossWigner rhoStrange3
  rw [trace_vecMulVec_mul, strange_quad]
  have hv0 : ZMod.val (0 : ZMod 3) = 0 := rfl
  simp [grossPhasePoint, hv0]
  norm_num

theorem grossWigner_strange_off_origin (u : Phase3) (hu : u ≠ (0, 0)) :
    grossWigner rhoStrange3 u = 1 / 6 := by
  have h1 : omega3.re = -(1 / 2 : ℝ) := by
    have h0 := congrArg Complex.re omega3_sum
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at h0
    have h2 : (omega3 ^ 2).re = omega3.re := by
      rw [← omega3_conj, RCLike.star_def, Complex.conj_re]
    linarith
  have h2 : (omega3 ^ 2).re = -(1 / 2 : ℝ) := by
    rw [← omega3_conj, RCLike.star_def, Complex.conj_re, h1]
  have hv0 : ZMod.val (0 : ZMod 3) = 0 := rfl
  have hv1 : ZMod.val (1 : ZMod 3) = 1 := rfl
  have hv2 : ZMod.val (2 : ZMod 3) = 2 := rfl
  unfold grossWigner rhoStrange3
  rw [trace_vecMulVec_mul, strange_quad]
  rcases u with ⟨q, p⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 := by decide +revert
  have hp : p = 0 ∨ p = 1 ∨ p = 2 := by decide +revert
  rcases hq with rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl
  · exact False.elim (hu rfl)
  all_goals
    simp [grossPhasePoint, hv0, hv1, hv2, h1, h2]
    norm_num

private theorem sum_zmod3 (f : ZMod 3 → ℝ) : ∑ x : ZMod 3, f x = f 0 + f 1 + f 2 := by
  have hu : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

theorem grossWigner_strange_isQuasiprob : IsQuasiprob3 (grossWigner rhoStrange3) := by
  unfold IsQuasiprob3
  rw [Fintype.sum_prod_type]
  simp only [sum_zmod3]
  have h00 := grossWigner_strange_at_origin
  have h01 := grossWigner_strange_off_origin (0, 1) (by decide)
  have h02 := grossWigner_strange_off_origin (0, 2) (by decide)
  have h10 := grossWigner_strange_off_origin (1, 0) (by decide)
  have h11 := grossWigner_strange_off_origin (1, 1) (by decide)
  have h12 := grossWigner_strange_off_origin (1, 2) (by decide)
  have h20 := grossWigner_strange_off_origin (2, 0) (by decide)
  have h21 := grossWigner_strange_off_origin (2, 1) (by decide)
  have h22 := grossWigner_strange_off_origin (2, 2) (by decide)
  linarith

theorem grossWigner_strange_negativity :
    wignerNegativity (grossWigner rhoStrange3) = 1 / 3 := by
  unfold wignerNegativity
  rw [Fintype.sum_prod_type]
  simp only [sum_zmod3]
  have h00 := grossWigner_strange_at_origin
  have h01 := grossWigner_strange_off_origin (0, 1) (by decide)
  have h02 := grossWigner_strange_off_origin (0, 2) (by decide)
  have h10 := grossWigner_strange_off_origin (1, 0) (by decide)
  have h11 := grossWigner_strange_off_origin (1, 1) (by decide)
  have h12 := grossWigner_strange_off_origin (1, 2) (by decide)
  have h20 := grossWigner_strange_off_origin (2, 0) (by decide)
  have h21 := grossWigner_strange_off_origin (2, 1) (by decide)
  have h22 := grossWigner_strange_off_origin (2, 2) (by decide)
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  norm_num

theorem grossWigner_zero_nonneg (u : Phase3) : 0 ≤ grossWigner rhoZero3 u := by
  have hv0 : ZMod.val (0 : ZMod 3) = 0 := rfl
  have hv1 : ZMod.val (1 : ZMod 3) = 1 := rfl
  have hv2 : ZMod.val (2 : ZMod 3) = 2 := rfl
  unfold grossWigner rhoZero3
  rw [trace_vecMulVec_mul, zero3_quad]
  rcases u with ⟨q, p⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 := by decide +revert
  have hp : p = 0 ∨ p = 1 ∨ p = 2 := by decide +revert
  rcases hq with rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl <;>
    simp [grossPhasePoint, hv0, hv1, hv2]

theorem grossWigner_zero_negativity :
    wignerNegativity (grossWigner rhoZero3) = 0 :=
  (wignerNegativity_eq_zero_iff (grossWigner rhoZero3)).mpr grossWigner_zero_nonneg

private theorem inv_sqrt_three_sq_c :
    ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ = (1 / 3 : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private theorem inv_sqrt_three_pow2_c :
    ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ ^ 2 = (1 / 3 : ℂ) := by
  rw [sq, inv_sqrt_three_sq_c]

private theorem omega3_pow3 : omega3 ^ 3 = 1 := omega3_cube

private theorem omega3_pow4 : omega3 ^ 4 = omega3 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, pow_add, omega3_cube, one_mul, pow_one]

private theorem omega3_pow2_sq : (omega3 ^ 2) ^ 2 = omega3 := by
  rw [← pow_mul]
  exact omega3_pow4

private theorem omega3_pow2_conj : star (omega3 ^ 2) = omega3 := by
  rw [star_pow, omega3_conj, omega3_pow2_sq]

private theorem omega3_conj_ring : (starRingEnd ℂ) omega3 = omega3 ^ 2 := omega3_conj

private theorem omega3_pow2_conj_ring : (starRingEnd ℂ) (omega3 ^ 2) = omega3 := omega3_pow2_conj

theorem rhoStrange3_posSemidef : rhoStrange3.PosSemidef := outer_posSemidef ketStrange3

theorem rhoStrange3_trace : Matrix.trace rhoStrange3 = 1 := by
  unfold rhoStrange3
  rw [trace_vecMulVec]
  have hr2 := inv_sqrt_two_pow2_c
  simp only [ketStrange3, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.star_apply, RCLike.star_def,
    map_zero, map_neg, map_inv₀, Complex.conj_ofReal]
  ring_nf
  rw [hr2]
  norm_num

theorem rhoZero3_posSemidef : rhoZero3.PosSemidef := outer_posSemidef ketZero3

theorem rhoZero3_trace : Matrix.trace rhoZero3 = 1 := by
  unfold rhoZero3
  rw [trace_vecMulVec]
  simp [ketZero3, dotProduct, Fin.sum_univ_three]

theorem grossPhasePoint_isHermitian (u : Phase3) : (grossPhasePoint u).IsHermitian := by
  change (grossPhasePoint u)ᴴ = grossPhasePoint u
  have hv0 : ZMod.val (0 : ZMod 3) = 0 := rfl
  have hv1 : ZMod.val (1 : ZMod 3) = 1 := rfl
  have hv2 : ZMod.val (2 : ZMod 3) = 2 := rfl
  rcases u with ⟨q, p⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 := by decide +revert
  have hp : p = 0 ∨ p = 1 ∨ p = 2 := by decide +revert
  rcases hq with rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl <;> (
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [grossPhasePoint, Matrix.conjTranspose_apply, hv0, hv1, hv2,
        omega3_conj_ring, omega3_pow2_conj_ring, omega3_pow2_sq])

theorem grossPhasePoint_trace (u : Phase3) : Matrix.trace (grossPhasePoint u) = 1 := by
  have hv0 : ZMod.val (0 : ZMod 3) = 0 := rfl
  have hv1 : ZMod.val (1 : ZMod 3) = 1 := rfl
  have hv2 : ZMod.val (2 : ZMod 3) = 2 := rfl
  rcases u with ⟨q, p⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 := by decide +revert
  have hp : p = 0 ∨ p = 1 ∨ p = 2 := by decide +revert
  rcases hq with rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl <;>
    (simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, grossPhasePoint, Matrix.of_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, hv0, hv1, hv2]; norm_num)

private theorem sum_zmod3_mat (f : ZMod 3 → Mat3) :
    ∑ x : ZMod 3, f x = f 0 + f 1 + f 2 := by
  have hu : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

theorem grossPhasePoint_sum : ∑ u : Phase3, grossPhasePoint u = (3 : ℂ) • (1 : Mat3) := by
  rw [Fintype.sum_prod_type]
  simp only [sum_zmod3_mat]
  have hv0 : ZMod.val (0 : ZMod 3) = 0 := rfl
  have hv1 : ZMod.val (1 : ZMod 3) = 1 := rfl
  have hv2 : ZMod.val (2 : ZMod 3) = 2 := rfl
  have hsum := omega3_sum
  ext i j
  fin_cases i <;> fin_cases j <;> (
    simp [grossPhasePoint, hv0, hv1, hv2];
    try (linear_combination hsum);
    try norm_num)

theorem grossWigner_isQuasiprob (ρ : Mat3) (htr : Matrix.trace ρ = 1) :
    IsQuasiprob3 (grossWigner ρ) := by
  unfold IsQuasiprob3 grossWigner
  rw [← Finset.sum_div]
  have hre : (∑ u : Phase3, (Matrix.trace (ρ * grossPhasePoint u)).re) =
      (Matrix.trace (ρ * ∑ u : Phase3, grossPhasePoint u)).re := by
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  rw [hre, grossPhasePoint_sum, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, htr]
  simp

theorem grossWigner_zero_isQuasiprob : IsQuasiprob3 (grossWigner rhoZero3) :=
  grossWigner_isQuasiprob rhoZero3 rhoZero3_trace

def SymplecticAffine3.id : SymplecticAffine3 where
  a := 1
  b := 0
  c := 0
  d := 1
  det_one := by decide
  sq := 0
  sp := 0

def SymplecticAffine3.comp (g h : SymplecticAffine3) : SymplecticAffine3 where
  a := g.a * h.a + g.b * h.c
  b := g.a * h.b + g.b * h.d
  c := g.c * h.a + g.d * h.c
  d := g.c * h.b + g.d * h.d
  det_one := by
    calc (g.a * h.a + g.b * h.c) * (g.c * h.b + g.d * h.d) -
            (g.a * h.b + g.b * h.d) * (g.c * h.a + g.d * h.c)
        = (g.a * g.d - g.b * g.c) * (h.a * h.d - h.b * h.c) := by ring
      _ = 1 * 1 := by rw [g.det_one, h.det_one]
      _ = 1 := one_mul 1
  sq := g.a * h.sq + g.b * h.sp + g.sq
  sp := g.c * h.sq + g.d * h.sp + g.sp

theorem SymplecticAffine3.comp_apply (g h : SymplecticAffine3) (u : Phase3) :
    (g.comp h).apply u = g.apply (h.apply u) := by
  ext <;> simp only [SymplecticAffine3.comp, SymplecticAffine3.apply] <;> ring

def qutritShift3 : Mat3 :=
  Matrix.of fun i j : Fin 3 => if i.val = (j.val + 1) % 3 then 1 else 0

noncomputable def qutritClock3 : Mat3 :=
  Matrix.of fun i j : Fin 3 => if i = j then omega3 ^ i.val else 0

noncomputable def qutritPhase3 : Mat3 :=
  Matrix.of fun i j : Fin 3 => if i = j then omega3 ^ ((2 * i.val * i.val) % 3) else 0

noncomputable def qutritFourier3 : Mat3 :=
  Matrix.of fun i j : Fin 3 => ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * omega3 ^ ((i.val * j.val) % 3)

def sympShift3 : SymplecticAffine3 where
  a := 1
  b := 0
  c := 0
  d := 1
  det_one := by decide
  sq := 1
  sp := 0

def sympClock3 : SymplecticAffine3 where
  a := 1
  b := 0
  c := 0
  d := 1
  det_one := by decide
  sq := 0
  sp := 1

def sympPhase3 : SymplecticAffine3 where
  a := 1
  b := 0
  c := 1
  d := 1
  det_one := by decide
  sq := 0
  sp := 0

def sympFourier3 : SymplecticAffine3 where
  a := 0
  b := 2
  c := 1
  d := 0
  det_one := by decide
  sq := 0
  sp := 0

theorem qutritShift3_unitary :
    qutritShift3 * qutritShift3ᴴ = 1 ∧ qutritShift3ᴴ * qutritShift3 = 1 := by
  constructor <;> (
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [qutritShift3, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three])

private theorem omega3_pow5 : omega3 ^ 5 = omega3 ^ 2 := by
  rw [show (5 : ℕ) = 3 + 2 from rfl, pow_add, omega3_cube, one_mul]

private theorem omega3_pow6 : omega3 ^ 6 = 1 := by
  rw [show (6 : ℕ) = 3 + 3 from rfl, pow_add, omega3_cube, one_mul]

private theorem omega3_pow7 : omega3 ^ 7 = omega3 := by
  rw [show (7 : ℕ) = 6 + 1 from rfl, pow_add, omega3_pow6, one_mul, pow_one]

private theorem omega3_pow8 : omega3 ^ 8 = omega3 ^ 2 := by
  rw [show (8 : ℕ) = 6 + 2 from rfl, pow_add, omega3_pow6, one_mul]

private theorem zmod3_arith :
    (ZMod.val (0 : ZMod 3) = 0) ∧ (ZMod.val (1 : ZMod 3) = 1) ∧ (ZMod.val (2 : ZMod 3) = 2) ∧
    ((1 + 1 : ZMod 3) = 2) ∧ ((2 + 1 : ZMod 3) = 0) ∧ ((1 + 2 : ZMod 3) = 0) ∧ ((2 + 2 : ZMod 3) = 1) ∧
    ((2 * 1 : ZMod 3) = 2) ∧ ((2 * 2 : ZMod 3) = 1) := by
  decide

theorem qutritClock3_unitary :
    qutritClock3 * qutritClock3ᴴ = 1 ∧ qutritClock3ᴴ * qutritClock3 = 1 := by
  have h3 := omega3_cube
  have h4 := omega3_pow4
  have h5 := omega3_pow5
  have h6 := omega3_pow6
  constructor <;> (
    ext i j
    fin_cases i <;> fin_cases j <;> (
      simp [qutritClock3, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        omega3_conj_ring, omega3_pow2_conj_ring];
      try (ring_nf; simp [h3, h4, h5, h6])))

theorem qutritPhase3_unitary :
    qutritPhase3 * qutritPhase3ᴴ = 1 ∧ qutritPhase3ᴴ * qutritPhase3 = 1 := by
  have h3 := omega3_cube
  have h4 := omega3_pow4
  have h5 := omega3_pow5
  have h6 := omega3_pow6
  constructor <;> (
    ext i j
    fin_cases i <;> fin_cases j <;> (
      simp [qutritPhase3, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        omega3_conj_ring, omega3_pow2_conj_ring];
      try (ring_nf; simp [h3, h4, h5, h6])))

theorem qutritFourier3_unitary :
    qutritFourier3 * qutritFourier3ᴴ = 1 ∧ qutritFourier3ᴴ * qutritFourier3 = 1 := by
  have h3 := omega3_cube
  have h4 := omega3_pow4
  have h5 := omega3_pow5
  have h6 := omega3_pow6
  have hsum := omega3_sum
  have hr3 := inv_sqrt_three_pow2_c
  constructor <;> (
    ext i j
    fin_cases i <;> fin_cases j <;> (
      simp [qutritFourier3, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        Complex.conj_ofReal, omega3_conj_ring];
      ring_nf;
      try simp only [hr3, h3, h4, h5, h6];
      try norm_num;
      try linear_combination (1 / 3 : ℂ) * hsum))

theorem qutritShift3_grossPhasePoint_cov (u : Phase3) :
    qutritShift3 * grossPhasePoint u * qutritShift3ᴴ = grossPhasePoint (sympShift3.apply u) := by
  obtain ⟨hv0, hv1, hv2, ha1, ha2, ha3, ha4, hm1, hm2⟩ := zmod3_arith
  rcases u with ⟨q, p⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 := by decide +revert
  have hp : p = 0 ∨ p = 1 ∨ p = 2 := by decide +revert
  rcases hq with rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl <;> (
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [qutritShift3, sympShift3, SymplecticAffine3.apply, grossPhasePoint,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        hv0, hv1, hv2, ha1, ha2, ha3, ha4, hm1, hm2])

theorem qutritClock3_grossPhasePoint_cov (u : Phase3) :
    qutritClock3 * grossPhasePoint u * qutritClock3ᴴ = grossPhasePoint (sympClock3.apply u) := by
  obtain ⟨hv0, hv1, hv2, ha1, ha2, ha3, ha4, hm1, hm2⟩ := zmod3_arith
  have h3 := omega3_cube
  have h4 := omega3_pow4
  have h5 := omega3_pow5
  have h6 := omega3_pow6
  have h7 := omega3_pow7
  have h8 := omega3_pow8
  rcases u with ⟨q, p⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 := by decide +revert
  have hp : p = 0 ∨ p = 1 ∨ p = 2 := by decide +revert
  rcases hq with rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl <;> (
    ext i j
    fin_cases i <;> fin_cases j <;> (
      simp [qutritClock3, sympClock3, SymplecticAffine3.apply, grossPhasePoint,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        hv0, hv1, hv2, ha1, ha2, omega3_conj_ring];
      try (ring_nf; try simp [h3, h4, h5, h6, h7, h8]; try ring)))

theorem qutritPhase3_grossPhasePoint_cov (u : Phase3) :
    qutritPhase3 * grossPhasePoint u * qutritPhase3ᴴ = grossPhasePoint (sympPhase3.apply u) := by
  obtain ⟨hv0, hv1, hv2, ha1, ha2, ha3, ha4, hm1, hm2⟩ := zmod3_arith
  have h3 := omega3_cube
  have h4 := omega3_pow4
  have h5 := omega3_pow5
  have h6 := omega3_pow6
  have h7 := omega3_pow7
  have h8 := omega3_pow8
  rcases u with ⟨q, p⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 := by decide +revert
  have hp : p = 0 ∨ p = 1 ∨ p = 2 := by decide +revert
  rcases hq with rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl <;> (
    ext i j
    fin_cases i <;> fin_cases j <;> (
      simp [qutritPhase3, sympPhase3, SymplecticAffine3.apply, grossPhasePoint,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        hv0, hv1, hv2, ha1, ha2, ha3, ha4, hm1, hm2, omega3_conj_ring];
      try (ring_nf; simp [h3, h4, h5, h6, h7, h8])))

private theorem qutritFourier3_cov_at (q p : ZMod 3)
    (hq : q = 0 ∨ q = 1 ∨ q = 2) (hp : p = 0 ∨ p = 1 ∨ p = 2) :
    qutritFourier3 * grossPhasePoint (q, p) * qutritFourier3ᴴ =
      grossPhasePoint (sympFourier3.apply (q, p)) := by
  obtain ⟨hv0, hv1, hv2, _, _, _, _, hm1, hm2⟩ := zmod3_arith
  have h3 := omega3_cube
  have h4 := omega3_pow4
  have h5 := omega3_pow5
  have h6 := omega3_pow6
  have h7 := omega3_pow7
  have h8 := omega3_pow8
  have hsum := omega3_sum
  have hr3p := inv_sqrt_three_pow2_c
  rcases hq with rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl <;> (
    ext i j
    fin_cases i <;> fin_cases j <;> (
      simp [qutritFourier3, sympFourier3, SymplecticAffine3.apply, grossPhasePoint,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        hv0, hv1, hv2, hm1, hm2, Complex.conj_ofReal, omega3_conj_ring];
      ring_nf;
      try simp only [hr3p, h3, h4, h5, h6, h7, h8];
      try norm_num;
      try ring;
      try linear_combination (1 / 3 : ℂ) * hsum;
      try linear_combination (1 / 3 : ℂ) * omega3 * hsum;
      try linear_combination (1 / 3 : ℂ) * omega3 ^ 2 * hsum))

theorem qutritFourier3_grossPhasePoint_cov (u : Phase3) :
    qutritFourier3 * grossPhasePoint u * qutritFourier3ᴴ = grossPhasePoint (sympFourier3.apply u) := by
  rcases u with ⟨q, p⟩
  exact qutritFourier3_cov_at q p (by decide +revert) (by decide +revert)

set_option genInjectivity false in
set_option genSizeOfSpec false in
inductive QutritCliffordGen
  | shift
  | clock
  | phase
  | fourier

noncomputable def QutritCliffordGen.mat : QutritCliffordGen → Mat3
  | .shift => qutritShift3
  | .clock => qutritClock3
  | .phase => qutritPhase3
  | .fourier => qutritFourier3

def QutritCliffordGen.symp : QutritCliffordGen → SymplecticAffine3
  | .shift => sympShift3
  | .clock => sympClock3
  | .phase => sympPhase3
  | .fourier => sympFourier3

theorem QutritCliffordGen.unitary (g : QutritCliffordGen) :
    g.mat * g.matᴴ = 1 ∧ g.matᴴ * g.mat = 1 := by
  cases g
  · exact qutritShift3_unitary
  · exact qutritClock3_unitary
  · exact qutritPhase3_unitary
  · exact qutritFourier3_unitary

theorem QutritCliffordGen.grossPhasePoint_cov (g : QutritCliffordGen) (u : Phase3) :
    g.mat * grossPhasePoint u * g.matᴴ = grossPhasePoint (g.symp.apply u) := by
  cases g
  · exact qutritShift3_grossPhasePoint_cov u
  · exact qutritClock3_grossPhasePoint_cov u
  · exact qutritPhase3_grossPhasePoint_cov u
  · exact qutritFourier3_grossPhasePoint_cov u

noncomputable def cliffordWordMat : List QutritCliffordGen → Mat3
  | [] => 1
  | g :: gs => g.mat * cliffordWordMat gs

def cliffordWordSymp : List QutritCliffordGen → SymplecticAffine3
  | [] => SymplecticAffine3.id
  | g :: gs => g.symp.comp (cliffordWordSymp gs)

theorem cliffordWord_unitary (w : List QutritCliffordGen) :
    cliffordWordMat w * (cliffordWordMat w)ᴴ = 1 ∧ (cliffordWordMat w)ᴴ * cliffordWordMat w = 1 := by
  induction w with
  | nil => simp [cliffordWordMat]
  | cons g gs ih =>
      simp only [cliffordWordMat, Matrix.conjTranspose_mul]
      have hg := g.unitary
      constructor
      · calc g.mat * cliffordWordMat gs * ((cliffordWordMat gs)ᴴ * g.matᴴ)
            = g.mat * (cliffordWordMat gs * (cliffordWordMat gs)ᴴ) * g.matᴴ := by simp [Matrix.mul_assoc]
          _ = g.mat * 1 * g.matᴴ := by rw [ih.1]
          _ = 1 := by rw [Matrix.mul_one, hg.1]
      · calc (cliffordWordMat gs)ᴴ * g.matᴴ * (g.mat * cliffordWordMat gs)
            = (cliffordWordMat gs)ᴴ * (g.matᴴ * g.mat) * cliffordWordMat gs := by simp [Matrix.mul_assoc]
          _ = (cliffordWordMat gs)ᴴ * 1 * cliffordWordMat gs := by rw [hg.2]
          _ = 1 := by rw [Matrix.mul_one, ih.2]

theorem cliffordWord_grossPhasePoint_cov (w : List QutritCliffordGen) (u : Phase3) :
    cliffordWordMat w * grossPhasePoint u * (cliffordWordMat w)ᴴ =
      grossPhasePoint ((cliffordWordSymp w).apply u) := by
  induction w generalizing u with
  | nil =>
      simp [cliffordWordMat, cliffordWordSymp, SymplecticAffine3.id, SymplecticAffine3.apply]
  | cons g gs ih =>
      simp only [cliffordWordMat, cliffordWordSymp, Matrix.conjTranspose_mul, SymplecticAffine3.comp_apply]
      calc g.mat * cliffordWordMat gs * grossPhasePoint u * ((cliffordWordMat gs)ᴴ * g.matᴴ)
          = g.mat * (cliffordWordMat gs * grossPhasePoint u * (cliffordWordMat gs)ᴴ) * g.matᴴ := by
              simp [Matrix.mul_assoc]
        _ = g.mat * grossPhasePoint ((cliffordWordSymp gs).apply u) * g.matᴴ := by rw [ih u]
        _ = grossPhasePoint (g.symp.apply ((cliffordWordSymp gs).apply u)) :=
              g.grossPhasePoint_cov _

theorem grossWigner_cliffordWord_cov (w : List QutritCliffordGen) (ρ : Mat3) (u : Phase3) :
    grossWigner (cliffordWordMat w * ρ * (cliffordWordMat w)ᴴ) u =
      (cliffordWordSymp w).push (grossWigner ρ) u := by
  set U := cliffordWordMat w
  set g := cliffordWordSymp w
  have hU := cliffordWord_unitary w
  have hinv : Uᴴ * grossPhasePoint u * U = grossPhasePoint (g.toEquiv.symm u) := by
    have hcov := cliffordWord_grossPhasePoint_cov w (g.toEquiv.symm u)
    have happ : g.apply (g.toEquiv.symm u) = u := g.toEquiv.apply_symm_apply u
    rw [happ] at hcov
    calc Uᴴ * grossPhasePoint u * U
        = Uᴴ * (U * grossPhasePoint (g.toEquiv.symm u) * Uᴴ) * U := by rw [hcov]
      _ = (Uᴴ * U) * grossPhasePoint (g.toEquiv.symm u) * (Uᴴ * U) := by simp [Matrix.mul_assoc]
      _ = grossPhasePoint (g.toEquiv.symm u) := by rw [hU.2, Matrix.one_mul, Matrix.mul_one]
  unfold grossWigner SymplecticAffine3.push
  have htr : Matrix.trace (U * ρ * Uᴴ * grossPhasePoint u) =
      Matrix.trace (ρ * grossPhasePoint (g.toEquiv.symm u)) := by
    calc Matrix.trace (U * ρ * Uᴴ * grossPhasePoint u)
        = Matrix.trace (U * (ρ * (Uᴴ * grossPhasePoint u))) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace (ρ * (Uᴴ * grossPhasePoint u) * U) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (ρ * (Uᴴ * grossPhasePoint u * U)) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace (ρ * grossPhasePoint (g.toEquiv.symm u)) := by rw [hinv]
  rw [htr]

theorem wignerNegativity_gross_cliffordWord_invariant (w : List QutritCliffordGen) (ρ : Mat3) :
    wignerNegativity (grossWigner (cliffordWordMat w * ρ * (cliffordWordMat w)ᴴ)) =
      wignerNegativity (grossWigner ρ) := by
  have hfun : grossWigner (cliffordWordMat w * ρ * (cliffordWordMat w)ᴴ) =
      (cliffordWordSymp w).push (grossWigner ρ) := by
    funext u
    exact grossWigner_cliffordWord_cov w ρ u
  rw [hfun]
  exact wignerNegativity_symplectic_invariant (cliffordWordSymp w) (grossWigner ρ)

noncomputable def cliffordMixture3 {k : ℕ} (p : Fin k → ℝ) (cs : Fin k → List QutritCliffordGen)
    (ρ : Mat3) : Mat3 :=
  ∑ i : Fin k, (p i : ℂ) • (cliffordWordMat (cs i) * ρ * (cliffordWordMat (cs i))ᴴ)

theorem grossWigner_cliffordMixture3_eq {k : ℕ} (p : Fin k → ℝ) (cs : Fin k → List QutritCliffordGen)
    (ρ : Mat3) (u : Phase3) :
    grossWigner (cliffordMixture3 p cs ρ) u =
      ∑ i : Fin k, p i * (cliffordWordSymp (cs i)).push (grossWigner ρ) u := by
  unfold grossWigner cliffordMixture3
  rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, mul_div_assoc]
  exact congrArg (p i * ·) (grossWigner_cliffordWord_cov (cs i) ρ u)

theorem grossWigner_cliffordMixture3_negativity_le {k : ℕ} (p : Fin k → ℝ)
    (cs : Fin k → List QutritCliffordGen) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (ρ : Mat3) :
    wignerNegativity (grossWigner (cliffordMixture3 p cs ρ)) ≤ wignerNegativity (grossWigner ρ) := by
  have hpt : ∀ u : Phase3,
      max 0 (-grossWigner (cliffordMixture3 p cs ρ) u) ≤
        ∑ i : Fin k, p i * max 0 (-(cliffordWordSymp (cs i)).push (grossWigner ρ) u) := fun u => by
    rw [grossWigner_cliffordMixture3_eq]
    apply max_le
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (hp_nn i) (le_max_left 0 _)
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (le_max_right 0 _) (hp_nn i)
  unfold wignerNegativity
  calc ∑ u : Phase3, max 0 (-grossWigner (cliffordMixture3 p cs ρ) u)
      ≤ ∑ u : Phase3, ∑ i : Fin k, p i * max 0 (-(cliffordWordSymp (cs i)).push (grossWigner ρ) u) :=
        Finset.sum_le_sum fun u _ => hpt u
    _ = ∑ i : Fin k, p i * ∑ u : Phase3, max 0 (-(cliffordWordSymp (cs i)).push (grossWigner ρ) u) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ i : Fin k, p i * wignerNegativity (grossWigner ρ) := by
        refine Finset.sum_congr rfl fun i _ =>
          congrArg (p i * ·) (wignerNegativity_symplectic_invariant (cliffordWordSymp (cs i)) (grossWigner ρ))
    _ = (∑ i : Fin k, p i) * wignerNegativity (grossWigner ρ) := (Finset.sum_mul _ _ _).symm
    _ = wignerNegativity (grossWigner ρ) := by rw [hp_sum, one_mul]

theorem grossWigner_cliffordMixture3_nonneg {k : ℕ} (p : Fin k → ℝ)
    (cs : Fin k → List QutritCliffordGen) (hp_nn : ∀ i, 0 ≤ p i)
    (ρ : Mat3) (hρ : ∀ u, 0 ≤ grossWigner ρ u) :
    ∀ u, 0 ≤ grossWigner (cliffordMixture3 p cs ρ) u := by
  intro u
  rw [grossWigner_cliffordMixture3_eq]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp_nn i) (hρ _)

end PhysProof.Quantum.Contextuality.StabilizerPolytope

assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.blochDensity_posSemidef
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.hadamard_conj_blochDensity
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.phase_conj_blochDensity
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.farkas_separating_hyperplane
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.robustness_of_magic_dual_lower_bound
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.inStabPolytope1_iff_l1_le_one
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.blochT_not_in_stab1
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.blochH_not_in_stab1
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.blochT_rom_ge_sqrt3
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.blochT_rom_attained
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.blochH_rom_ge_sqrt2
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.blochH_rom_attained
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoCS_not_in_stab2_hull
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoCS_rom_ge_two
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.wignerNegativity_symplectic_invariant
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.wignerNegativity_stochastic_monotone
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.grossWigner_strange_negativity
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.grossWigner_zero_negativity
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.blochDensity_isHermitian
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.blochDensity_trace
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.blochDensity_posSemidef
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.hadamardMat_unitary
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.phaseMat_unitary
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.hadamard_conj_blochDensity
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.phase_conj_blochDensity
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.farkas_separating_hyperplane
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.robustness_of_magic_dual_lower_bound
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.inStabPolytope1_iff_l1_le_one
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.blochL1_le_one_iff_eight_facets
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.inStabPolytope1_hadamard_iff
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.inStabPolytope1_phase_iff
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.qubitFacetNegativity_eq_zero_iff
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.qubitFacetNegativity_clifford_mixture_monotone
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.blochT_valid_state
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.blochH_valid_state
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.blochT_not_in_stab1
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.blochH_not_in_stab1
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.blochT_rom_ge_sqrt3
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.blochT_rom_attained
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.blochH_rom_ge_sqrt2
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.blochH_rom_attained
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.stabVertex1_mem_stab1
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.maximallyMixed1_mem_stab1
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoCS_posSemidef
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoCS_trace
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoCS_pauli2Expectation
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoCS_not_in_stab2_hull
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoCS_rom_ge_two
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.ket00_isStabilizer2PauliVec
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.wignerL1_eq_one_add_two_neg
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.wignerNegativity_eq_zero_iff
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.wignerNegativity_symplectic_invariant
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.wignerNegativity_stochastic_monotone
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.wigner_nonneg_preserved_by_stochastic
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.grossWigner_strange_at_origin
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.grossWigner_strange_off_origin
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.grossWigner_strange_isQuasiprob
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.grossWigner_strange_negativity
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.grossWigner_zero_nonneg
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.grossWigner_zero_negativity
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rho00_posSemidef
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rho00_trace
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.pauli2Expectation_rho00_isStabilizer2
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoPP_posSemidef
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoPP_trace
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.pauli2Expectation_rhoPP_isStabilizer2
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.csDual_on_rhoPP_eq_three
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoStrange3_posSemidef
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoStrange3_trace
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoZero3_posSemidef
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoZero3_trace
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.grossPhasePoint_isHermitian
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.grossPhasePoint_trace
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.grossPhasePoint_sum
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.grossWigner_isQuasiprob
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.grossWigner_zero_isQuasiprob
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.qutritShift3_unitary
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.qutritClock3_unitary
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.qutritPhase3_unitary
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.qutritFourier3_unitary
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.cliffordWord_unitary
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.cliffordWord_grossPhasePoint_cov
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.grossWigner_cliffordWord_cov
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.wignerNegativity_gross_cliffordWord_invariant
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.grossWigner_cliffordMixture3_negativity_le
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.grossWigner_cliffordMixture3_nonneg
