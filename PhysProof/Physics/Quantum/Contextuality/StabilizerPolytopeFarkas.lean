import PhysProof.Physics.Quantum.Pauli
import PhysProof.Physics.Quantum.Contextuality.FarkasMagicCert
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Util.AssertNoSorry

/-! Stabilizer Polytopes — Farkas witnesses of magic, robustness of magic, Wigner monotonicity, exact CIC_0 bridge, and the sample count of the Pashayan-Wallman-Bartlett sampling step. -/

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

private theorem pauli1_isHermitian (a : Fin 4) : (pauli1 a).IsHermitian := by
  fin_cases a
  · change σIᴴ = σI
    ext i j; fin_cases i <;> fin_cases j <;> simp [σI, Matrix.conjTranspose_apply]
  · exact σX_isHermitian
  · exact σY_isHermitian
  · exact σZ_isHermitian

private theorem pauli1_sq (a : Fin 4) : pauli1 a * pauli1 a = 1 := by
  fin_cases a
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauli1, σI, Matrix.mul_apply, Fin.sum_univ_two]
  · exact σX_mul_σX
  · exact σY_mul_σY
  · exact σZ_mul_σZ

private theorem trace_pauli1 (a : Fin 4) : Matrix.trace (pauli1 a) = if a = 0 then 2 else 0 := by
  fin_cases a
  · simp [pauli1, trace_σI]
  · simp [pauli1, trace_σX]
  · simp [pauli1, trace_σY]
  · simp [pauli1, trace_σZ]

private theorem trace_pauli1_mul (a b : Fin 4) :
    Matrix.trace (pauli1 a * pauli1 b) = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    (simp [pauli1, Matrix.trace_fin_two, σI, σX, σY, σZ]; try norm_num)

private def pauli1Mul (a b : Fin 4) : Fin 4 :=
  ⟨a.val ^^^ b.val, by
    have ha := a.isLt
    have hb := b.isLt
    have : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 := by omega
    have : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 := by omega
    rcases ‹a.val = 0 ∨ _› with h | h | h | h <;>
      rcases ‹b.val = 0 ∨ _› with k | k | k | k <;>
      simp [h, k]⟩

private def pauli1Phase (a b : Fin 4) : Fin 4 :=
  match a.val, b.val with
  | 1, 2 | 2, 3 | 3, 1 => 1
  | 2, 1 | 3, 2 | 1, 3 => 3
  | _, _ => 0

private theorem pauli1_mul_eq (a b : Fin 4) :
    pauli1 a * pauli1 b = (Complex.I ^ (pauli1Phase a b).val) • pauli1 (pauli1Mul a b) := by
  fin_cases a <;> fin_cases b <;>
    (dsimp only [pauli1Mul, pauli1Phase, pauli1];
     ext i j; fin_cases i <;> fin_cases j <;>
       simp [σI, σX, σY, σZ, Matrix.mul_apply, Fin.sum_univ_two, pow_succ, Complex.I_sq])

noncomputable def pauli2Full (idx : Fin 16) : Op2 :=
  pauli1 ⟨idx.val / 4, by omega⟩ ⊗ₖ pauli1 ⟨idx.val % 4, by omega⟩

private def pauli2Mul (a b : Fin 16) : Fin 16 :=
  ⟨(pauli1Mul ⟨a.val / 4, by omega⟩ ⟨b.val / 4, by omega⟩).val * 4 +
    (pauli1Mul ⟨a.val % 4, by omega⟩ ⟨b.val % 4, by omega⟩).val, by
    have h1 := (pauli1Mul ⟨a.val / 4, by omega⟩ ⟨b.val / 4, by omega⟩).isLt
    have h2 := (pauli1Mul ⟨a.val % 4, by omega⟩ ⟨b.val % 4, by omega⟩).isLt
    omega⟩

private def pauli2Phase (a b : Fin 16) : Fin 4 :=
  ⟨((pauli1Phase ⟨a.val / 4, by omega⟩ ⟨b.val / 4, by omega⟩).val +
    (pauli1Phase ⟨a.val % 4, by omega⟩ ⟨b.val % 4, by omega⟩).val) % 4, by omega⟩

private def pauli2Comm (a b : Fin 16) : Bool :=
  (pauli2Phase a b).val % 2 == 0

private theorem pauli2Full_zero : pauli2Full 0 = 1 := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
    simp [pauli2Full, pauli1, σI]

private theorem pauli2Full_succ (k : Fin 15) :
    pauli2Full ⟨k.val + 1, by omega⟩ = pauli2 k := rfl

private theorem complex_I_pow_mod4 (n : ℕ) : Complex.I ^ n = Complex.I ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

private theorem pauli2Full_mul (a b : Fin 16) :
    pauli2Full a * pauli2Full b =
      (Complex.I ^ (pauli2Phase a b).val) • pauli2Full (pauli2Mul a b) := by
  unfold pauli2Full
  rw [← Matrix.mul_kronecker_mul, pauli1_mul_eq, pauli1_mul_eq,
      Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, ← pow_add, complex_I_pow_mod4]
  have h1 := (pauli1Mul ⟨a.val / 4, by omega⟩ ⟨b.val / 4, by omega⟩).isLt
  have h2 := (pauli1Mul ⟨a.val % 4, by omega⟩ ⟨b.val % 4, by omega⟩).isLt
  have hdiv : (pauli2Mul a b).val / 4 = (pauli1Mul ⟨a.val / 4, by omega⟩ ⟨b.val / 4, by omega⟩).val := by
    dsimp only [pauli2Mul]; omega
  have hmod : (pauli2Mul a b).val % 4 = (pauli1Mul ⟨a.val % 4, by omega⟩ ⟨b.val % 4, by omega⟩).val := by
    dsimp only [pauli2Mul]; omega
  have hq : (⟨(pauli2Mul a b).val / 4, by omega⟩ : Fin 4) =
      pauli1Mul ⟨a.val / 4, by omega⟩ ⟨b.val / 4, by omega⟩ := Fin.ext hdiv
  have hr : (⟨(pauli2Mul a b).val % 4, by omega⟩ : Fin 4) =
      pauli1Mul ⟨a.val % 4, by omega⟩ ⟨b.val % 4, by omega⟩ := Fin.ext hmod
  rw [hq, hr]
  rfl

theorem pauli2_isHermitian (k : Fin 15) : (pauli2 k).IsHermitian := by
  change (pauli2 k)ᴴ = pauli2 k
  unfold pauli2
  rw [Matrix.conjTranspose_kronecker]
  have h1 : (pauli1 ⟨(k.val + 1) / 4, by omega⟩)ᴴ = pauli1 ⟨(k.val + 1) / 4, by omega⟩ :=
    pauli1_isHermitian _
  have h2 : (pauli1 ⟨(k.val + 1) % 4, by omega⟩)ᴴ = pauli1 ⟨(k.val + 1) % 4, by omega⟩ :=
    pauli1_isHermitian _
  rw [h1, h2]

theorem pauli2_sq (k : Fin 15) : pauli2 k * pauli2 k = 1 := by
  unfold pauli2
  rw [← Matrix.mul_kronecker_mul, pauli1_sq, pauli1_sq, Matrix.one_kronecker_one]

theorem trace_pauli2 (k : Fin 15) : Matrix.trace (pauli2 k) = 0 := by
  unfold pauli2
  rw [Matrix.trace_kronecker, trace_pauli1, trace_pauli1]
  have hne : ¬ (⟨(k.val + 1) / 4, by omega⟩ = (0 : Fin 4) ∧
      ⟨(k.val + 1) % 4, by omega⟩ = (0 : Fin 4)) := by
    intro ⟨h1, h2⟩
    have h1' : (k.val + 1) / 4 = 0 := congrArg Fin.val h1
    have h2' : (k.val + 1) % 4 = 0 := congrArg Fin.val h2
    omega
  split_ifs with h1 h2
  · exact False.elim (hne ⟨h1, h2⟩)
  · simp
  · simp
  · simp

theorem trace_pauli2_mul (j k : Fin 15) :
    Matrix.trace (pauli2 j * pauli2 k) = if j = k then 4 else 0 := by
  unfold pauli2
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, trace_pauli1_mul, trace_pauli1_mul]
  by_cases hjk : j = k
  · subst hjk
    simp
    norm_num
  · have hne : ¬ (⟨(j.val + 1) / 4, by omega⟩ = (⟨(k.val + 1) / 4, by omega⟩ : Fin 4) ∧
        ⟨(j.val + 1) % 4, by omega⟩ = (⟨(k.val + 1) % 4, by omega⟩ : Fin 4)) := by
      intro ⟨h1, h2⟩
      have h1' : (j.val + 1) / 4 = (k.val + 1) / 4 := congrArg Fin.val h1
      have h2' : (j.val + 1) % 4 = (k.val + 1) % 4 := congrArg Fin.val h2
      exact hjk (Fin.ext (by omega))
    rw [if_neg hjk]
    split_ifs with h1 h2
    · exact False.elim (hne ⟨h1, h2⟩)
    · simp
    · simp
    · simp

private theorem trace_mul_isReal_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Matrix.trace (A * B)).im = 0 := by
  have hconj : star (Matrix.trace (A * B)) = Matrix.trace (A * B) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        show Bᴴ = B from hB, show Aᴴ = A from hA, Matrix.trace_mul_comm]
  have him := congrArg Complex.im hconj
  simp only [RCLike.star_def, Complex.conj_im] at him
  linarith

private theorem trace_mul_eq_ofReal_re_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Matrix.trace (A * B) = ((Matrix.trace (A * B)).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [trace_mul_isReal_of_isHermitian hA hB]

private theorem pauli1_completeness (s r i j : Fin 2) :
    ∑ a : Fin 4, pauli1 a s r * pauli1 a i j = if s = j ∧ r = i then 2 else 0 := by
  fin_cases s <;> fin_cases r <;> fin_cases i <;> fin_cases j <;>
    (simp [Fin.sum_univ_four, pauli1, σI, σX, σY, σZ]; try norm_num)

private theorem sum_pauli2Full_eq (f : Op2 → Op2) :
    f 1 + ∑ k : Fin 15, f (pauli2 k) = ∑ a : Fin 4, ∑ b : Fin 4, f (pauli1 a ⊗ₖ pauli1 b) := by
  have h0 : (pauli1 0 ⊗ₖ pauli1 0 : Op2) = 1 := pauli2Full_zero
  have h16 : ∑ idx : Fin 16, f (pauli2Full idx) = f 1 + ∑ k : Fin 15, f (pauli2 k) := by
    rw [Fin.sum_univ_succ, pauli2Full_zero]
    rfl
  rw [← h16]
  have hbij : ∑ idx : Fin 16, f (pauli2Full idx) =
      ∑ p : Fin 4 × Fin 4, f (pauli1 p.1 ⊗ₖ pauli1 p.2) := by
    let e : Fin 16 ≃ Fin 4 × Fin 4 :=
      { toFun := fun idx => (⟨idx.val / 4, by omega⟩, ⟨idx.val % 4, by omega⟩)
        invFun := fun p => ⟨p.1.val * 4 + p.2.val, by omega⟩
        left_inv := fun idx => Fin.ext (by dsimp only; omega)
        right_inv := fun ⟨a, b⟩ => Prod.ext (Fin.ext (by dsimp only; omega))
          (Fin.ext (by dsimp only; omega)) }
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hbij, Fintype.sum_prod_type]

theorem op2_pauli_expansion (M : Op2) :
    M = (1 / 4 : ℂ) • (Matrix.trace M • (1 : Op2) +
      ∑ k : Fin 15, Matrix.trace (M * pauli2 k) • pauli2 k) := by
  have hsum := sum_pauli2Full_eq (fun P => Matrix.trace (M * P) • P)
  rw [Matrix.mul_one] at hsum
  rw [hsum]
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    Matrix.mul_apply]
  have hswap :
      (∑ a : Fin 4, ∑ b : Fin 4,
        (∑ r : Fin 2 × Fin 2, ∑ s : Fin 2 × Fin 2,
          M r s * (pauli1 a ⊗ₖ pauli1 b) s r) * (pauli1 a ⊗ₖ pauli1 b) (i1, i2) (j1, j2)) =
      ∑ r : Fin 2 × Fin 2, ∑ s : Fin 2 × Fin 2,
        M r s * ((∑ a : Fin 4, pauli1 a s.1 r.1 * pauli1 a i1 j1) *
          (∑ b : Fin 4, pauli1 b s.2 r.2 * pauli1 b i2 j2)) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.kronecker_apply]
    rw [Finset.sum_comm]
    calc ∑ b : Fin 4, ∑ a : Fin 4, ∑ r : Fin 2 × Fin 2, ∑ s : Fin 2 × Fin 2,
            M r s * (pauli1 a s.1 r.1 * pauli1 b s.2 r.2) * (pauli1 a i1 j1 * pauli1 b i2 j2)
        = ∑ b : Fin 4, ∑ r : Fin 2 × Fin 2, ∑ a : Fin 4, ∑ s : Fin 2 × Fin 2,
            M r s * (pauli1 a s.1 r.1 * pauli1 b s.2 r.2) * (pauli1 a i1 j1 * pauli1 b i2 j2) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r : Fin 2 × Fin 2, ∑ b : Fin 4, ∑ a : Fin 4, ∑ s : Fin 2 × Fin 2,
            M r s * (pauli1 a s.1 r.1 * pauli1 b s.2 r.2) * (pauli1 a i1 j1 * pauli1 b i2 j2) :=
          Finset.sum_comm
      _ = ∑ r : Fin 2 × Fin 2, ∑ b : Fin 4, ∑ s : Fin 2 × Fin 2, ∑ a : Fin 4,
            M r s * (pauli1 a s.1 r.1 * pauli1 b s.2 r.2) * (pauli1 a i1 j1 * pauli1 b i2 j2) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r : Fin 2 × Fin 2, ∑ s : Fin 2 × Fin 2, ∑ b : Fin 4, ∑ a : Fin 4,
            M r s * (pauli1 a s.1 r.1 * pauli1 b s.2 r.2) * (pauli1 a i1 j1 * pauli1 b i2 j2) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r : Fin 2 × Fin 2, ∑ s : Fin 2 × Fin 2, ∑ a : Fin 4, ∑ b : Fin 4,
            M r s * (pauli1 a s.1 r.1 * pauli1 b s.2 r.2) * (pauli1 a i1 j1 * pauli1 b i2 j2) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hswap]
  simp_rw [pauli1_completeness]
  simp only [Fintype.sum_prod_type]
  have heval :
      (∑ r1 : Fin 2, ∑ r2 : Fin 2, ∑ s1 : Fin 2, ∑ s2 : Fin 2,
        M (r1, r2) (s1, s2) *
          ((if s1 = j1 ∧ r1 = i1 then (2 : ℂ) else 0) *
           (if s2 = j2 ∧ r2 = i2 then (2 : ℂ) else 0))) =
      4 * M (i1, i2) (j1, j2) := by
    fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
      (simp [Fin.sum_univ_two]; ring)
  rw [heval]
  ring

theorem op2_eq_of_trace_pauli2 {A B : Op2} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (htr : Matrix.trace A = Matrix.trace B)
    (hp : ∀ k : Fin 15, pauli2Expectation A k = pauli2Expectation B k) :
    A = B := by
  rw [op2_pauli_expansion A, op2_pauli_expansion B, htr]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [trace_mul_eq_ofReal_re_of_isHermitian hA (pauli2_isHermitian k),
      trace_mul_eq_ofReal_re_of_isHermitian hB (pauli2_isHermitian k)]
  have hk := hp k
  unfold pauli2Expectation at hk
  rw [hk]

private theorem hermitian_idempotent_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hH : P.IsHermitian) (hId : P * P = P) : P.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun v => ?_⟩
  have h1 : P = Pᴴ * P := by rw [show Pᴴ = P from hH, hId]
  have hquad : star v ⬝ᵥ (P *ᵥ v) = star (P *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
    conv_lhs => rw [h1, ← Matrix.mulVec_mulVec]
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
      star_sum, star_mul']
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hquad, Complex.le_def]
  have hsum : star (P *ᵥ v) ⬝ᵥ (P *ᵥ v) =
      ∑ i : ι, ((Complex.normSq ((P *ᵥ v) i) : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def]
    refine Finset.sum_congr rfl fun i _ => by
      rw [Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hsum, Complex.zero_re, Complex.zero_im, Complex.re_sum, Complex.im_sum]
  refine ⟨Finset.sum_nonneg fun i _ => ?_, ?_⟩
  · simp only [Complex.ofReal_re]; exact Complex.normSq_nonneg _
  · simp only [Complex.ofReal_im, Finset.sum_const_zero]

private theorem pauli2Full_commute_iff (a b : Fin 16) :
    Commute (pauli2Full a) (pauli2Full b) ↔ pauli2Comm a b = true := by
  have hmul_comm : pauli2Mul a b = pauli2Mul b a := by
    revert a b; decide
  have hph_cases : ∀ x y : Fin 16,
      (pauli2Comm x y = true → pauli2Phase x y = pauli2Phase y x) ∧
      (pauli2Comm x y = false →
        (pauli2Phase x y).val = ((pauli2Phase y x).val + 2) % 4) := by
    decide
  change pauli2Full a * pauli2Full b = pauli2Full b * pauli2Full a ↔ pauli2Comm a b = true
  rw [pauli2Full_mul a b, pauli2Full_mul b a, hmul_comm]
  constructor
  · intro heq
    by_contra hfalse
    have hcf : pauli2Comm a b = false := by
      cases h : pauli2Comm a b
      · rfl
      · exact False.elim (hfalse h)
    have hshift := (hph_cases a b).2 hcf
    have hcoeff : Complex.I ^ (pauli2Phase a b).val = -(Complex.I ^ (pauli2Phase b a).val) := by
      rw [hshift, ← complex_I_pow_mod4, pow_add, Complex.I_sq]
      ring
    rw [hcoeff, neg_smul] at heq
    have h2 : (2 : ℂ) • (Complex.I ^ (pauli2Phase b a).val • pauli2Full (pauli2Mul b a)) = 0 := by
      have hsub : (Complex.I ^ (pauli2Phase b a).val • pauli2Full (pauli2Mul b a)) +
          (Complex.I ^ (pauli2Phase b a).val • pauli2Full (pauli2Mul b a)) = 0 := by
        calc _ = -(Complex.I ^ (pauli2Phase b a).val • pauli2Full (pauli2Mul b a)) +
              (Complex.I ^ (pauli2Phase b a).val • pauli2Full (pauli2Mul b a)) := by rw [heq]
          _ = 0 := neg_add_cancel _
      rw [two_smul]
      exact hsub
    have hsq : pauli2Full (pauli2Mul b a) * pauli2Full (pauli2Mul b a) = 1 := by
      unfold pauli2Full
      rw [← Matrix.mul_kronecker_mul, pauli1_sq, pauli1_sq, Matrix.one_kronecker_one]
    have htr := congrArg (fun M : Op2 => Matrix.trace (M * pauli2Full (pauli2Mul b a))) h2
    simp only [Matrix.zero_mul, Matrix.trace_zero, Matrix.smul_mul, Matrix.trace_smul,
      hsq, Matrix.trace_one, Fintype.card_prod, Fintype.card_fin, smul_eq_mul] at htr
    have hIpow : Complex.I ^ (pauli2Phase b a).val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    have h2ne : (2 : ℂ) ≠ 0 := by norm_num
    have h4ne : ((2 * 2 : ℕ) : ℂ) ≠ 0 := by norm_num
    have hprod_ne : (2 : ℂ) * (Complex.I ^ (pauli2Phase b a).val * ((2 * 2 : ℕ) : ℂ)) ≠ 0 :=
      mul_ne_zero h2ne (mul_ne_zero hIpow h4ne)
    exact hprod_ne htr
  · intro htrue
    rw [(hph_cases a b).1 htrue]

private def stab2TripleBase (t : Fin 15) : Fin 15 × Fin 15 :=
  match t.val with
  | 0 => (0, 3)
  | 1 => (0, 7)
  | 2 => (0, 11)
  | 3 => (1, 3)
  | 4 => (1, 7)
  | 5 => (1, 11)
  | 6 => (2, 3)
  | 7 => (2, 7)
  | 8 => (2, 11)
  | 9 => (4, 9)
  | 10 => (4, 10)
  | 11 => (5, 8)
  | 12 => (5, 10)
  | 13 => (6, 8)
  | _ => (6, 9)

private def signBool (b : Bool) : ℤ := if b then 1 else -1

def stab2Gen (i : Fin 60) : (Fin 15 × Bool) × (Fin 15 × Bool) :=
  let base := stab2TripleBase ⟨i.val / 4, by omega⟩
  let sa : Bool := (i.val % 4) / 2 == 0
  let sb : Bool := i.val % 2 == 0
  ((base.1, sa), (base.2, sb))

private def pauli2ProdIdx (a b : Fin 15) : Fin 16 :=
  pauli2Mul ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩

private def pauli2ProdSign (a b : Fin 15) : ℤ :=
  if (pauli2Phase ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩).val == 0 then 1 else -1

private def stab2PairVertex (a b : Fin 15) (sa sb : Bool) (k : Fin 15) : ℤ :=
  let s1 := signBool sa
  let s2 := signBool sb
  let s3 := s1 * s2 * pauli2ProdSign a b
  let c := pauli2ProdIdx a b
  if k = a then s1
  else if k = b then s2
  else if k.val + 1 = c.val then s3
  else 0

def stab2Vertex (i : Fin 60) (k : Fin 15) : ℤ :=
  let g := stab2Gen i
  stab2PairVertex g.1.1 g.2.1 g.1.2 g.2.2 k

noncomputable def stab2PairRho (a b : Fin 15) (sa sb : Bool) : Op2 :=
  (1 / 4 : ℂ) • ((1 + (signBool sa : ℂ) • pauli2 a) * (1 + (signBool sb : ℂ) • pauli2 b))

noncomputable def rhoStab2 (i : Fin 60) : Op2 :=
  let g := stab2Gen i
  stab2PairRho g.1.1 g.2.1 g.1.2 g.2.2

private theorem signBool_sq_c (b : Bool) : (signBool b : ℂ) * (signBool b : ℂ) = 1 := by
  cases b <;> simp [signBool]

private theorem signBool_conj_c (b : Bool) : star (signBool b : ℂ) = (signBool b : ℂ) := by
  cases b <;> simp [signBool]

private theorem stab2PairRho_isHermitian (a b : Fin 15) (sa sb : Bool)
    (hcomm : Commute (pauli2 a) (pauli2 b)) :
    (stab2PairRho a b sa sb).IsHermitian := by
  change (stab2PairRho a b sa sb)ᴴ = stab2PairRho a b sa sb
  unfold stab2PairRho
  have hA : ((1 : Op2) + (signBool sa : ℂ) • pauli2 a)ᴴ = 1 + (signBool sa : ℂ) • pauli2 a := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
        signBool_conj_c, show (pauli2 a)ᴴ = pauli2 a from pauli2_isHermitian a]
  have hB : ((1 : Op2) + (signBool sb : ℂ) • pauli2 b)ᴴ = 1 + (signBool sb : ℂ) • pauli2 b := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
        signBool_conj_c, show (pauli2 b)ᴴ = pauli2 b from pauli2_isHermitian b]
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hA, hB]
  have h14 : star (1 / 4 : ℂ) = (1 / 4 : ℂ) := by norm_num
  rw [h14]
  congr 1
  simp only [mul_add, add_mul, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have hba : pauli2 b * pauli2 a = pauli2 a * pauli2 b := hcomm.symm
  rw [hba, mul_comm (signBool sb : ℂ) (signBool sa : ℂ)]
  abel

private theorem stab2PairRho_idempotent (a b : Fin 15) (sa sb : Bool)
    (hcomm : Commute (pauli2 a) (pauli2 b)) :
    stab2PairRho a b sa sb * stab2PairRho a b sa sb = stab2PairRho a b sa sb := by
  unfold stab2PairRho
  set A : Op2 := (signBool sa : ℂ) • pauli2 a
  set B : Op2 := (signBool sb : ℂ) • pauli2 b
  have hA2 : A * A = 1 := by
    simp only [A, Matrix.smul_mul, Matrix.mul_smul, smul_smul, signBool_sq_c, pauli2_sq, one_smul]
  have hB2 : B * B = 1 := by
    simp only [B, Matrix.smul_mul, Matrix.mul_smul, smul_smul, signBool_sq_c, pauli2_sq, one_smul]
  have hAB : A * B = B * A := by
    simp only [A, B, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm (signBool sa : ℂ) (signBool sb : ℂ), hcomm]
  have h1A : (1 + A) * (1 + A) = (2 : ℂ) • (1 + A) := by
    simp only [mul_add, add_mul, one_mul, mul_one, hA2, two_smul]
    abel
  have h1B : (1 + B) * (1 + B) = (2 : ℂ) • (1 + B) := by
    simp only [mul_add, add_mul, one_mul, mul_one, hB2, two_smul]
    abel
  have hcomm1 : (1 + B) * (1 + A) = (1 + A) * (1 + B) := by
    simp only [mul_add, add_mul, one_mul, mul_one, hAB]
    abel
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hmid : ((1 + A) * (1 + B)) * ((1 + A) * (1 + B)) =
      ((1 + A) * (1 + A)) * ((1 + B) * (1 + B)) := by
    calc ((1 + A) * (1 + B)) * ((1 + A) * (1 + B))
        = (1 + A) * ((1 + B) * (1 + A)) * (1 + B) := by simp [Matrix.mul_assoc]
      _ = (1 + A) * ((1 + A) * (1 + B)) * (1 + B) := by rw [hcomm1]
      _ = ((1 + A) * (1 + A)) * ((1 + B) * (1 + B)) := by simp [Matrix.mul_assoc]
  rw [hmid, h1A, h1B, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
  have hc : (1 / 4 : ℂ) * (1 / 4 : ℂ) * 2 * 2 = (1 / 4 : ℂ) := by norm_num
  rw [hc]

private theorem stab2PairRho_posSemidef (a b : Fin 15) (sa sb : Bool)
    (hcomm : Commute (pauli2 a) (pauli2 b)) :
    (stab2PairRho a b sa sb).PosSemidef :=
  hermitian_idempotent_posSemidef (stab2PairRho_isHermitian a b sa sb hcomm)
    (stab2PairRho_idempotent a b sa sb hcomm)

private theorem pauli2_mul_of_comm (a b : Fin 15) (hne : a ≠ b)
    (hcomm : pauli2Comm ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩ = true) :
    ∃ c : Fin 15, c.val + 1 = (pauli2ProdIdx a b).val ∧
      c ≠ a ∧ c ≠ b ∧
      pauli2 a * pauli2 b = (pauli2ProdSign a b : ℂ) • pauli2 c := by
  have hprop : ∀ x y : Fin 15, x ≠ y →
      pauli2Comm ⟨x.val + 1, by omega⟩ ⟨y.val + 1, by omega⟩ = true →
      0 < (pauli2ProdIdx x y).val ∧
      (pauli2ProdIdx x y).val ≠ x.val + 1 ∧
      (pauli2ProdIdx x y).val ≠ y.val + 1 ∧
      ((pauli2Phase ⟨x.val + 1, by omega⟩ ⟨y.val + 1, by omega⟩).val = 0 ∨
       (pauli2Phase ⟨x.val + 1, by omega⟩ ⟨y.val + 1, by omega⟩).val = 2) := by
    decide
  obtain ⟨hpos, hca, hcb, hph⟩ := hprop a b hne hcomm
  let c : Fin 15 := ⟨(pauli2ProdIdx a b).val - 1, by
    have := (pauli2ProdIdx a b).isLt; omega⟩
  have hcval : c.val + 1 = (pauli2ProdIdx a b).val := by dsimp only [c]; omega
  refine ⟨c, hcval, ?_, ?_, ?_⟩
  · intro heq; exact hca (by rw [← hcval, heq])
  · intro heq; exact hcb (by rw [← hcval, heq])
  · rw [← pauli2Full_succ a, ← pauli2Full_succ b, pauli2Full_mul, ← pauli2Full_succ c]
    have hidx : (⟨c.val + 1, by omega⟩ : Fin 16) = pauli2ProdIdx a b := Fin.ext hcval
    rw [hidx]
    rcases hph with h0 | h2
    · simp only [pauli2ProdSign, h0, beq_self_eq_true, ↓reduceIte, pow_zero, Int.cast_one]
      rfl
    · simp only [pauli2ProdSign, h2]
      simp [Complex.I_sq]
      rfl

private theorem stab2PairRho_trace (a b : Fin 15) (sa sb : Bool) (hne : a ≠ b)
    (hcomm : Commute (pauli2 a) (pauli2 b)) :
    Matrix.trace (stab2PairRho a b sa sb) = 1 := by
  have hcb : pauli2Comm ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩ = true := by
    rw [← pauli2Full_commute_iff, pauli2Full_succ, pauli2Full_succ]
    exact hcomm
  obtain ⟨c, _, _, _, hmul⟩ := pauli2_mul_of_comm a b hne hcb
  unfold stab2PairRho
  simp only [mul_add, add_mul, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hmul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Fintype.card_prod,
    Fintype.card_fin, trace_pauli2, smul_eq_mul, mul_zero, add_zero]
  norm_num

private theorem stab2PairRho_pauli2Expectation (a b : Fin 15) (sa sb : Bool) (hne : a ≠ b)
    (hcomm : Commute (pauli2 a) (pauli2 b)) (k : Fin 15) :
    pauli2Expectation (stab2PairRho a b sa sb) k = (stab2PairVertex a b sa sb k : ℝ) := by
  have hcb : pauli2Comm ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩ = true := by
    rw [← pauli2Full_commute_iff, pauli2Full_succ, pauli2Full_succ]
    exact hcomm
  obtain ⟨c, hcval, hca, hcb_ne, hmul⟩ := pauli2_mul_of_comm a b hne hcb
  unfold pauli2Expectation stab2PairRho stab2PairVertex
  simp only [mul_add, add_mul, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hmul, Matrix.trace_smul, Matrix.trace_add, trace_pauli2, trace_pauli2_mul, smul_eq_mul,
    zero_add]
  by_cases hka : k = a
  · subst hka
    have hbk : b ≠ k := hne.symm
    have hck : c ≠ k := hca
    simp only [if_neg hbk, if_neg hck, mul_zero, add_zero, ↓reduceIte]
    cases sa <;> norm_num [signBool]
  · have hak : a ≠ k := fun h => hka h.symm
    by_cases hkb : k = b
    · subst hkb
      have hck : c ≠ k := hcb_ne
      simp only [if_neg hak, if_neg hka, if_neg hck,
        mul_zero, zero_add, add_zero, ↓reduceIte]
      cases sb <;> norm_num [signBool]
    · have hbk : b ≠ k := fun h => hkb h.symm
      by_cases hkc : k = c
      · subst hkc
        simp only [if_neg hak, if_neg hbk, if_neg hka,
          if_neg hkb, if_pos hcval, mul_zero, zero_add, ↓reduceIte]
        have hps : pauli2ProdSign a b = 1 ∨ pauli2ProdSign a b = -1 := by
          unfold pauli2ProdSign; split_ifs <;> simp
        cases sa <;> cases sb <;> rcases hps with hp | hp <;> simp [signBool, hp]
      · have hck : c ≠ k := fun h => hkc h.symm
        have hck_val : k.val + 1 ≠ (pauli2ProdIdx a b).val := by
          rw [← hcval]; intro h; exact hkc (Fin.ext (by omega))
        simp [hak, hbk, hck, hka, hkb, hck_val]

private theorem stab2Gen_valid :
    ∀ i : Fin 60,
      (stab2Gen i).1.1 ≠ (stab2Gen i).2.1 ∧
      pauli2Comm ⟨(stab2Gen i).1.1.val + 1, by omega⟩ ⟨(stab2Gen i).2.1.val + 1, by omega⟩ = true := by
  decide

private theorem stab2Gen_commute (i : Fin 60) :
    Commute (pauli2 (stab2Gen i).1.1) (pauli2 (stab2Gen i).2.1) := by
  rw [← pauli2Full_succ, ← pauli2Full_succ, pauli2Full_commute_iff]
  exact (stab2Gen_valid i).2

theorem rhoStab2_isHermitian (i : Fin 60) : (rhoStab2 i).IsHermitian :=
  stab2PairRho_isHermitian _ _ _ _ (stab2Gen_commute i)

theorem rhoStab2_idempotent (i : Fin 60) : rhoStab2 i * rhoStab2 i = rhoStab2 i :=
  stab2PairRho_idempotent _ _ _ _ (stab2Gen_commute i)

theorem rhoStab2_posSemidef (i : Fin 60) : (rhoStab2 i).PosSemidef :=
  stab2PairRho_posSemidef _ _ _ _ (stab2Gen_commute i)

theorem rhoStab2_trace (i : Fin 60) : Matrix.trace (rhoStab2 i) = 1 :=
  stab2PairRho_trace _ _ _ _ (stab2Gen_valid i).1 (stab2Gen_commute i)

theorem rhoStab2_pauli2Expectation (i : Fin 60) (k : Fin 15) :
    pauli2Expectation (rhoStab2 i) k = (stab2Vertex i k : ℝ) :=
  stab2PairRho_pauli2Expectation _ _ _ _ (stab2Gen_valid i).1 (stab2Gen_commute i) k

theorem stab2Vertex_injective : Function.Injective stab2Vertex := by
  have hdec : ∀ i j : Fin 60, (∀ k : Fin 15, stab2Vertex i k = stab2Vertex j k) → i = j := by
    decide
  intro i j hij
  exact hdec i j (fun k => congrFun hij k)

theorem rhoStab2_injective : Function.Injective rhoStab2 := by
  intro i j hij
  apply stab2Vertex_injective
  funext k
  have hk : pauli2Expectation (rhoStab2 i) k = pauli2Expectation (rhoStab2 j) k := by
    rw [hij]
  rw [rhoStab2_pauli2Expectation, rhoStab2_pauli2Expectation] at hk
  exact_mod_cast hk

theorem stab2_complete (a b : Fin 15) (sa sb : Bool) (hne : a ≠ b)
    (hcomm : Commute (pauli2 a) (pauli2 b)) :
    ∃ i : Fin 60, stab2PairRho a b sa sb = rhoStab2 i := by
  have hcb : pauli2Comm ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩ = true := by
    rw [← pauli2Full_commute_iff, pauli2Full_succ, pauli2Full_succ]
    exact hcomm
  have hdec : ∀ x y : Fin 15, ∀ sx sy : Bool, x ≠ y →
      pauli2Comm ⟨x.val + 1, by omega⟩ ⟨y.val + 1, by omega⟩ = true →
      ∃ i : Fin 60, ∀ k : Fin 15, stab2PairVertex x y sx sy k = stab2Vertex i k := by
    decide
  obtain ⟨i, hi⟩ := hdec a b sa sb hne hcb
  refine ⟨i, op2_eq_of_trace_pauli2
    (stab2PairRho_isHermitian a b sa sb hcomm) (rhoStab2_isHermitian i) ?_ ?_⟩
  · rw [stab2PairRho_trace a b sa sb hne hcomm, rhoStab2_trace i]
  · intro k
    rw [stab2PairRho_pauli2Expectation a b sa sb hne hcomm k,
        rhoStab2_pauli2Expectation i k, hi k]

theorem robustness_of_magic_affine_dual_lower_bound {m d : ℕ}
    (V : Fin m → Fin d → ℝ) (x y : Fin d → ℝ) (y₀ B : ℝ)
    (hB : 0 < B)
    (hV : ∀ i, |y₀ + ∑ k, y k * V i k| ≤ B)
    (c : Fin m → ℝ) (hsum : ∑ i, c i = 1) (hc : ∀ k, x k = ∑ i, c i * V i k) :
    |y₀ + ∑ k, y k * x k| / B ≤ ∑ i, |c i| := by
  have h1 : y₀ + ∑ k, y k * x k = ∑ i, c i * (y₀ + ∑ k, y k * V i k) := by
    have hdot : ∑ k, y k * x k = ∑ i, c i * (∑ k, y k * V i k) := by
      calc ∑ k, y k * x k
          = ∑ k, y k * (∑ i, c i * V i k) :=
              Finset.sum_congr rfl fun k _ => by rw [hc k]
        _ = ∑ k, ∑ i, c i * (y k * V i k) :=
              Finset.sum_congr rfl fun k _ => by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i, ∑ k, c i * (y k * V i k) := Finset.sum_comm
        _ = ∑ i, c i * (∑ k, y k * V i k) :=
              Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    calc y₀ + ∑ k, y k * x k
        = (∑ i, c i) * y₀ + ∑ i, c i * (∑ k, y k * V i k) := by rw [hsum, one_mul, hdot]
      _ = ∑ i, c i * y₀ + ∑ i, c i * (∑ k, y k * V i k) := by rw [Finset.sum_mul]
      _ = ∑ i, c i * (y₀ + ∑ k, y k * V i k) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : |y₀ + ∑ k, y k * x k| ≤ (∑ i, |c i|) * B := by
    rw [h1]
    calc |∑ i, c i * (y₀ + ∑ k, y k * V i k)|
        ≤ ∑ i, |c i * (y₀ + ∑ k, y k * V i k)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |c i| * |y₀ + ∑ k, y k * V i k| :=
            Finset.sum_congr rfl fun i _ => abs_mul _ _
      _ ≤ ∑ i, |c i| * B := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hV i) (abs_nonneg _)
      _ = (∑ i, |c i|) * B := (Finset.sum_mul _ _ _).symm
  exact (div_le_iff₀ hB).mpr h2

def csOptDualY (k : Fin 15) : ℤ :=
  match k.val with
  | 0 => 3
  | 1 => 2
  | 2 => 0
  | 3 => 2
  | 4 => 1
  | 5 => 2
  | 6 => 2
  | 7 => 1
  | 8 => 2
  | 9 => 3
  | 10 => -3
  | 11 => 0
  | 12 => 1
  | 13 => -2
  | _ => 0

private theorem csOptDual_int_bound (i : Fin 60) :
    (-5 : ℤ) ≤ -1 + ∑ k : Fin 15, csOptDualY k * stab2Vertex i k ∧
      -1 + ∑ k : Fin 15, csOptDualY k * stab2Vertex i k ≤ 5 := by
  revert i; decide

theorem csOptDual_bound_on_stab2 (i : Fin 60) :
    |(-1 : ℝ) + ∑ k : Fin 15, (csOptDualY k : ℝ) * pauli2Expectation (rhoStab2 i) k| ≤ 5 := by
  simp_rw [rhoStab2_pauli2Expectation]
  have ⟨hlo, hhi⟩ := csOptDual_int_bound i
  rw [abs_le]
  constructor
  · have hlo' : ((-5 : ℤ) : ℝ) ≤ ((-1 + ∑ k : Fin 15, csOptDualY k * stab2Vertex i k : ℤ) : ℝ) := by
      exact_mod_cast hlo
    push_cast at hlo'
    linarith
  · have hhi' : ((-1 + ∑ k : Fin 15, csOptDualY k * stab2Vertex i k : ℤ) : ℝ) ≤ ((5 : ℤ) : ℝ) := by
      exact_mod_cast hhi
    push_cast at hhi'
    linarith

theorem csOptDual_on_rhoCS :
    (-1 : ℝ) + ∑ k : Fin 15, (csOptDualY k : ℝ) * pauli2Expectation rhoCS k = 11 := by
  simp_rw [rhoCS_pauli2Expectation]
  simp [Fin.sum_univ_succ, csOptDualY, csDualInt]
  norm_num

def InStab2Polytope (ρ : Op2) : Prop :=
  ∃ w : Fin 60 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ρ = ∑ i : Fin 60, (w i : ℂ) • rhoStab2 i

theorem rhoStab2_mem_stab2_polytope (i : Fin 60) : InStab2Polytope (rhoStab2 i) := by
  refine ⟨fun j => if j = i then 1 else 0, ?_, ?_, ?_⟩
  · intro j; dsimp only; split_ifs <;> norm_num
  · simp
  · simp

theorem rhoCS_rom_ge_eleven_fifths_pauli (c : Fin 60 → ℝ)
    (hsum : ∑ i : Fin 60, c i = 1)
    (hc : ∀ k : Fin 15, pauli2Expectation rhoCS k = ∑ i : Fin 60, c i * pauli2Expectation (rhoStab2 i) k) :
    (11 / 5 : ℝ) ≤ ∑ i : Fin 60, |c i| := by
  have h := robustness_of_magic_affine_dual_lower_bound
    (fun i k => pauli2Expectation (rhoStab2 i) k)
    (pauli2Expectation rhoCS) (fun k => (csOptDualY k : ℝ)) (-1) 5
    (by norm_num) csOptDual_bound_on_stab2 c hsum hc
  rw [csOptDual_on_rhoCS] at h
  norm_num at h
  exact h

theorem rhoCS_rom_ge_eleven_fifths (c : Fin 60 → ℝ)
    (hdecomp : rhoCS = ∑ i : Fin 60, (c i : ℂ) • rhoStab2 i) :
    (11 / 5 : ℝ) ≤ ∑ i : Fin 60, |c i| := by
  have hsum_c : (∑ i : Fin 60, (c i : ℂ)) = 1 := by
    have htr := congrArg Matrix.trace hdecomp
    rw [rhoCS_trace, Matrix.trace_sum] at htr
    simp_rw [Matrix.trace_smul, rhoStab2_trace, smul_eq_mul, mul_one] at htr
    exact htr.symm
  have hsum : ∑ i : Fin 60, c i = 1 := by
    have hre := congrArg Complex.re hsum_c
    simp only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] at hre
    exact hre
  have hc : ∀ k : Fin 15,
      pauli2Expectation rhoCS k = ∑ i : Fin 60, c i * pauli2Expectation (rhoStab2 i) k := by
    intro k
    unfold pauli2Expectation
    rw [hdecomp, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  exact rhoCS_rom_ge_eleven_fifths_pauli c hsum hc

theorem rhoCS_not_in_stab2_polytope : ¬ InStab2Polytope rhoCS := by
  intro ⟨w, hw_nn, hw_sum, hdecomp⟩
  have hrom := rhoCS_rom_ge_eleven_fifths w hdecomp
  have habs : ∑ i : Fin 60, |w i| = 1 := by
    calc ∑ i : Fin 60, |w i| = ∑ i : Fin 60, w i :=
          Finset.sum_congr rfl fun i _ => abs_of_nonneg (hw_nn i)
      _ = 1 := hw_sum
  linarith

private def csPrimalWeight10 (i : Fin 60) : ℤ :=
  match i.val with
  | 4 | 12 | 41 | 56 => 4
  | 10 | 23 | 25 | 31 | 39 | 47 => -1
  | _ => 0

private theorem csPrimalWeight10_sum : ∑ i : Fin 60, csPrimalWeight10 i = 10 := by
  decide

private theorem csPrimalWeight10_l1 : ∑ i : Fin 60, |csPrimalWeight10 i| = 22 := by
  decide

private theorem csPrimalWeight10_pauli :
    ∀ k : Fin 15, ∑ i : Fin 60, csPrimalWeight10 i * stab2Vertex i k = 5 * csDualInt k := by
  decide

theorem rhoCS_rom_eleven_fifths_attained :
    ∃ c : Fin 60 → ℝ,
      (∑ i : Fin 60, c i = 1) ∧
      rhoCS = ∑ i : Fin 60, (c i : ℂ) • rhoStab2 i ∧
      (∑ i : Fin 60, |c i| = 11 / 5) := by
  let c : Fin 60 → ℝ := fun i => (csPrimalWeight10 i : ℝ) / 10
  have hc_sum : ∑ i : Fin 60, c i = 1 := by
    simp only [c, ← Finset.sum_div]
    have h10 : (∑ i : Fin 60, (csPrimalWeight10 i : ℝ)) = 10 := by
      exact_mod_cast csPrimalWeight10_sum
    rw [h10]; norm_num
  have hc_l1 : ∑ i : Fin 60, |c i| = 11 / 5 := by
    have hpt : ∀ i : Fin 60, |c i| = (|csPrimalWeight10 i| : ℝ) / 10 := fun i => by
      simp only [c, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    simp_rw [hpt, ← Finset.sum_div]
    have h22 : (∑ i : Fin 60, (|csPrimalWeight10 i| : ℝ)) = 22 := by
      exact_mod_cast csPrimalWeight10_l1
    rw [h22]; norm_num
  have hrhs_herm : (∑ i : Fin 60, (c i : ℂ) • rhoStab2 i).IsHermitian := by
    change (∑ i : Fin 60, (c i : ℂ) • rhoStab2 i)ᴴ = ∑ i : Fin 60, (c i : ℂ) • rhoStab2 i
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        show (rhoStab2 i)ᴴ = rhoStab2 i from rhoStab2_isHermitian i]
  have hdecomp : rhoCS = ∑ i : Fin 60, (c i : ℂ) • rhoStab2 i := by
    apply op2_eq_of_trace_pauli2 rhoCS_posSemidef.isHermitian hrhs_herm
    · rw [rhoCS_trace, Matrix.trace_sum]
      simp_rw [Matrix.trace_smul, rhoStab2_trace, smul_eq_mul, mul_one]
      rw [← Complex.ofReal_sum, hc_sum, Complex.ofReal_one]
    · intro k
      rw [rhoCS_pauli2Expectation k]
      unfold pauli2Expectation
      rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      have hterm : ∀ i : Fin 60,
          (Matrix.trace (((c i : ℂ) • rhoStab2 i) * pauli2 k)).re =
            ((csPrimalWeight10 i * stab2Vertex i k : ℤ) : ℝ) / 10 := fun i => by
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
        have he := rhoStab2_pauli2Expectation i k
        unfold pauli2Expectation at he
        rw [he]
        simp only [c, Int.cast_mul]
        ring
      simp_rw [hterm, ← Finset.sum_div]
      have h5 : (∑ i : Fin 60, ((csPrimalWeight10 i * stab2Vertex i k : ℤ) : ℝ)) =
          ((5 * csDualInt k : ℤ) : ℝ) := by
        exact_mod_cast csPrimalWeight10_pauli k
      rw [h5]
      push_cast
      ring
  exact ⟨c, hc_sum, hdecomp, hc_l1⟩

theorem grossPhasePoint_mul_trace (u v : Phase3) :
    Matrix.trace (grossPhasePoint u * grossPhasePoint v) = if u = v then 3 else 0 := by
  obtain ⟨hv0, hv1, hv2, _, _, _, _, _, _⟩ := zmod3_arith
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  have h02 : (0 : ZMod 3) ≠ 2 := by decide
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  have h3 := omega3_cube
  have h4 := omega3_pow4
  have hsum := omega3_sum
  rcases u with ⟨q1, p1⟩
  rcases v with ⟨q2, p2⟩
  have hq1 : q1 = 0 ∨ q1 = 1 ∨ q1 = 2 := by decide +revert
  have hp1 : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := by decide +revert
  have hq2 : q2 = 0 ∨ q2 = 1 ∨ q2 = 2 := by decide +revert
  have hp2 : p2 = 0 ∨ p2 = 1 ∨ p2 = 2 := by decide +revert
  rcases hq1 with rfl | rfl | rfl <;> rcases hp1 with rfl | rfl | rfl <;>
    rcases hq2 with rfl | rfl | rfl <;> rcases hp2 with rfl | rfl | rfl <;> (
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three,
        grossPhasePoint, hv0, hv1, hv2, h01, h02, h10, h12, h20, h21];
      try ring_nf;
      try simp only [h3, h4];
      try norm_num;
      try linear_combination hsum)

private theorem sum_zmod3_c (f : ZMod 3 → ℂ) : ∑ x : ZMod 3, f x = f 0 + f 1 + f 2 := by
  have hu : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private theorem grossPhasePoint_completeness (s r i j : Fin 3) :
    ∑ u : Phase3, grossPhasePoint u s r * grossPhasePoint u i j =
      if s = j ∧ r = i then 3 else 0 := by
  obtain ⟨hv0, hv1, hv2, _, _, _, _, _, _⟩ := zmod3_arith
  have h3 := omega3_cube
  have h4 := omega3_pow4
  have hsum := omega3_sum
  rw [Fintype.sum_prod_type]
  simp only [sum_zmod3_c]
  fin_cases s <;> fin_cases r <;> fin_cases i <;> fin_cases j <;> (
    simp [grossPhasePoint, hv0, hv1, hv2];
    try ring_nf;
    try simp only [h3, h4];
    try norm_num;
    try linear_combination hsum)

theorem grossPhasePoint_tomography (ρ : Mat3) :
    ρ = ∑ u : Phase3, ((1 / 3 : ℂ) * Matrix.trace (ρ * grossPhasePoint u)) • grossPhasePoint u := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    Matrix.mul_apply]
  have hswap :
      (∑ u : Phase3,
        (1 / 3 : ℂ) * (∑ r : Fin 3, ∑ s : Fin 3, ρ r s * grossPhasePoint u s r) *
          grossPhasePoint u i j) =
      (1 / 3 : ℂ) * ∑ r : Fin 3, ∑ s : Fin 3,
        ρ r s * (∑ u : Phase3, grossPhasePoint u s r * grossPhasePoint u i j) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    refine Finset.sum_congr rfl fun u _ => by ring
  rw [hswap]
  simp_rw [grossPhasePoint_completeness]
  fin_cases i <;> fin_cases j <;> (simp [Fin.sum_univ_three]; ring)

theorem grossWigner_injective_hermitian {ρ₁ ρ₂ : Mat3}
    (h1 : ρ₁.IsHermitian) (h2 : ρ₂.IsHermitian)
    (hw : ∀ u : Phase3, grossWigner ρ₁ u = grossWigner ρ₂ u) :
    ρ₁ = ρ₂ := by
  rw [grossPhasePoint_tomography ρ₁, grossPhasePoint_tomography ρ₂]
  refine Finset.sum_congr rfl fun u _ => ?_
  have htr1 := trace_mul_eq_ofReal_re_of_isHermitian h1 (grossPhasePoint_isHermitian u)
  have htr2 := trace_mul_eq_ofReal_re_of_isHermitian h2 (grossPhasePoint_isHermitian u)
  have hu := hw u
  unfold grossWigner at hu
  have hre : (Matrix.trace (ρ₁ * grossPhasePoint u)).re =
      (Matrix.trace (ρ₂ * grossPhasePoint u)).re := by linarith
  rw [htr1, htr2, hre]

theorem grossWigner_zero_eq (u : Phase3) :
    grossWigner rhoZero3 u = if u.1 = 0 then (1 / 3 : ℝ) else 0 := by
  obtain ⟨hv0, hv1, hv2, _, _, _, _, _, _⟩ := zmod3_arith
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  unfold grossWigner rhoZero3
  rw [trace_vecMulVec_mul, zero3_quad]
  rcases u with ⟨q, p⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 := by decide +revert
  have hp : p = 0 ∨ p = 1 ∨ p = 2 := by decide +revert
  rcases hq with rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl <;>
    simp [grossPhasePoint, hv0, hv1, hv2, h10, h20]

def qutritStabWord (i : Fin 12) : List QutritCliffordGen :=
  match i.val with
  | 0 => []
  | 1 => [.shift]
  | 2 => [.shift, .shift]
  | 3 => [.fourier]
  | 4 => [.clock, .fourier]
  | 5 => [.clock, .clock, .fourier]
  | 6 => [.phase, .fourier]
  | 7 => [.clock, .phase, .fourier]
  | 8 => [.clock, .clock, .phase, .fourier]
  | 9 => [.phase, .phase, .fourier]
  | 10 => [.clock, .phase, .phase, .fourier]
  | _ => [.clock, .clock, .phase, .phase, .fourier]

noncomputable def rhoQutritStab (i : Fin 12) : Mat3 :=
  cliffordWordMat (qutritStabWord i) * rhoZero3 * (cliffordWordMat (qutritStabWord i))ᴴ

private theorem rhoZero3_idempotent : rhoZero3 * rhoZero3 = rhoZero3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, rhoZero3, Matrix.vecMulVec_apply, ketZero3, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.star_apply,
      RCLike.star_def, map_one, map_zero, mul_zero, zero_mul, mul_one, one_mul, add_zero]

private theorem cliffordConj_isHermitian (w : List QutritCliffordGen) {ρ : Mat3}
    (hρ : ρ.IsHermitian) : (cliffordWordMat w * ρ * (cliffordWordMat w)ᴴ).IsHermitian := by
  change (cliffordWordMat w * ρ * (cliffordWordMat w)ᴴ)ᴴ =
    cliffordWordMat w * ρ * (cliffordWordMat w)ᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      show ρᴴ = ρ from hρ, Matrix.mul_assoc]

private theorem cliffordConj_idempotent (w : List QutritCliffordGen) {ρ : Mat3}
    (hρ : ρ * ρ = ρ) :
    (cliffordWordMat w * ρ * (cliffordWordMat w)ᴴ) *
      (cliffordWordMat w * ρ * (cliffordWordMat w)ᴴ) =
    cliffordWordMat w * ρ * (cliffordWordMat w)ᴴ := by
  have hU := cliffordWord_unitary w
  calc cliffordWordMat w * ρ * (cliffordWordMat w)ᴴ *
          (cliffordWordMat w * ρ * (cliffordWordMat w)ᴴ)
      = cliffordWordMat w * ρ * ((cliffordWordMat w)ᴴ * cliffordWordMat w) *
          ρ * (cliffordWordMat w)ᴴ := by simp [Matrix.mul_assoc]
    _ = cliffordWordMat w * (ρ * ρ) * (cliffordWordMat w)ᴴ := by
          rw [hU.2, Matrix.mul_one]; simp [Matrix.mul_assoc]
    _ = cliffordWordMat w * ρ * (cliffordWordMat w)ᴴ := by rw [hρ]

theorem rhoQutritStab_isHermitian (i : Fin 12) : (rhoQutritStab i).IsHermitian :=
  cliffordConj_isHermitian (qutritStabWord i) rhoZero3_posSemidef.isHermitian

theorem rhoQutritStab_idempotent (i : Fin 12) :
    rhoQutritStab i * rhoQutritStab i = rhoQutritStab i :=
  cliffordConj_idempotent (qutritStabWord i) rhoZero3_idempotent

theorem rhoQutritStab_posSemidef (i : Fin 12) : (rhoQutritStab i).PosSemidef :=
  hermitian_idempotent_posSemidef (rhoQutritStab_isHermitian i) (rhoQutritStab_idempotent i)

theorem rhoQutritStab_trace (i : Fin 12) : Matrix.trace (rhoQutritStab i) = 1 := by
  unfold rhoQutritStab
  have hU := cliffordWord_unitary (qutritStabWord i)
  calc Matrix.trace (cliffordWordMat (qutritStabWord i) * rhoZero3 *
          (cliffordWordMat (qutritStabWord i))ᴴ)
      = Matrix.trace ((cliffordWordMat (qutritStabWord i))ᴴ *
          (cliffordWordMat (qutritStabWord i) * rhoZero3)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (((cliffordWordMat (qutritStabWord i))ᴴ *
          cliffordWordMat (qutritStabWord i)) * rhoZero3) := by simp [Matrix.mul_assoc]
    _ = Matrix.trace rhoZero3 := by rw [hU.2, Matrix.one_mul]
    _ = 1 := rhoZero3_trace

theorem grossWigner_clifford_zero_eq (w : List QutritCliffordGen) (u : Phase3) :
    grossWigner (cliffordWordMat w * rhoZero3 * (cliffordWordMat w)ᴴ) u =
      if ((cliffordWordSymp w).invApply u).1 = 0 then (1 / 3 : ℝ) else 0 := by
  rw [grossWigner_cliffordWord_cov]
  unfold SymplecticAffine3.push
  exact grossWigner_zero_eq _

theorem grossWigner_any_clifford_stabilizer_nonneg (w : List QutritCliffordGen) (u : Phase3) :
    0 ≤ grossWigner (cliffordWordMat w * rhoZero3 * (cliffordWordMat w)ᴴ) u := by
  rw [grossWigner_clifford_zero_eq]
  split_ifs <;> norm_num

theorem grossWigner_qutritStab_nonneg (i : Fin 12) (u : Phase3) :
    0 ≤ grossWigner (rhoQutritStab i) u :=
  grossWigner_any_clifford_stabilizer_nonneg (qutritStabWord i) u

theorem wignerNegativity_qutritStab_eq_zero (i : Fin 12) :
    wignerNegativity (grossWigner (rhoQutritStab i)) = 0 :=
  (wignerNegativity_eq_zero_iff (grossWigner (rhoQutritStab i))).mpr (grossWigner_qutritStab_nonneg i)

private def qutritStabLineHit (i : Fin 12) (u : Phase3) : Bool :=
  ((cliffordWordSymp (qutritStabWord i)).invApply u).1 == 0

theorem rhoQutritStab_injective : Function.Injective rhoQutritStab := by
  have hdec : ∀ i j : Fin 12,
      (∀ u : Phase3, qutritStabLineHit i u = qutritStabLineHit j u) → i = j := by
    decide
  intro i j hij
  apply hdec i j
  intro u
  have hu : grossWigner (rhoQutritStab i) u = grossWigner (rhoQutritStab j) u := by rw [hij]
  unfold rhoQutritStab at hu
  rw [grossWigner_clifford_zero_eq, grossWigner_clifford_zero_eq] at hu
  unfold qutritStabLineHit
  by_cases hi : ((cliffordWordSymp (qutritStabWord i)).invApply u).1 = 0 <;>
    by_cases hj : ((cliffordWordSymp (qutritStabWord j)).invApply u).1 = 0
  · simp [hi, hj]
  · simp [hi, hj] at hu
  · simp [hi, hj] at hu
  · simp [hi, hj]

private theorem qutritStab_gen_line_closed :
    ∀ (g : QutritCliffordGen) (i : Fin 12), ∃ j : Fin 12,
      ∀ u : Phase3,
        (((g.symp.comp (cliffordWordSymp (qutritStabWord i))).invApply u).1 == 0) =
          qutritStabLineHit j u := by
  intro g
  cases g <;> decide

theorem qutritStab_clifford_orbit_complete (w : List QutritCliffordGen) :
    ∃ i : Fin 12, cliffordWordMat w * rhoZero3 * (cliffordWordMat w)ᴴ = rhoQutritStab i := by
  induction w with
  | nil =>
      refine ⟨0, ?_⟩
      simp [rhoQutritStab, qutritStabWord]
  | cons g gs ih =>
      obtain ⟨i, hi⟩ := ih
      obtain ⟨j, hj⟩ := qutritStab_gen_line_closed g i
      refine ⟨j, ?_⟩
      have hstep :
          cliffordWordMat (g :: gs) * rhoZero3 * (cliffordWordMat (g :: gs))ᴴ =
            g.mat * rhoQutritStab i * g.matᴴ := by
        simp only [cliffordWordMat, Matrix.conjTranspose_mul]
        calc g.mat * cliffordWordMat gs * rhoZero3 * ((cliffordWordMat gs)ᴴ * g.matᴴ)
            = g.mat * (cliffordWordMat gs * rhoZero3 * (cliffordWordMat gs)ᴴ) * g.matᴴ := by
                simp [Matrix.mul_assoc]
          _ = g.mat * rhoQutritStab i * g.matᴴ := by rw [hi]
      rw [hstep]
      have hEqWord : g.mat * rhoQutritStab i * g.matᴴ =
          cliffordWordMat (g :: qutritStabWord i) * rhoZero3 *
            (cliffordWordMat (g :: qutritStabWord i))ᴴ := by
        unfold rhoQutritStab
        simp only [cliffordWordMat, Matrix.conjTranspose_mul]
        simp [Matrix.mul_assoc]
      rw [hEqWord]
      apply grossWigner_injective_hermitian
        (cliffordConj_isHermitian (g :: qutritStabWord i) rhoZero3_posSemidef.isHermitian)
        (rhoQutritStab_isHermitian j)
      intro u
      unfold rhoQutritStab
      rw [grossWigner_clifford_zero_eq, grossWigner_clifford_zero_eq]
      have hju := hj u
      unfold qutritStabLineHit at hju
      simp only [cliffordWordSymp]
      by_cases h1 : ((g.symp.comp (cliffordWordSymp (qutritStabWord i))).invApply u).1 = 0 <;>
        by_cases h2 : ((cliffordWordSymp (qutritStabWord j)).invApply u).1 = 0
      · simp [h1, h2]
      · simp [h1, h2] at hju
      · simp [h1, h2] at hju
      · simp [h1, h2]

def InQutritStabPolytope (ρ : Mat3) : Prop :=
  ∃ w : Fin 12 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ρ = ∑ i : Fin 12, (w i : ℂ) • rhoQutritStab i

theorem rhoQutritStab_mem_polytope (i : Fin 12) : InQutritStabPolytope (rhoQutritStab i) := by
  refine ⟨fun j => if j = i then 1 else 0, ?_, ?_, ?_⟩
  · intro j; dsimp only; split_ifs <;> norm_num
  · simp
  · simp

theorem grossWigner_qutritStab_linear (c : Fin 12 → ℝ) (u : Phase3) :
    grossWigner (∑ i : Fin 12, (c i : ℂ) • rhoQutritStab i) u =
      ∑ i : Fin 12, c i * grossWigner (rhoQutritStab i) u := by
  unfold grossWigner
  rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, mul_div_assoc]

theorem inQutritStabPolytope_grossWigner_nonneg {ρ : Mat3} (hρ : InQutritStabPolytope ρ)
    (u : Phase3) : 0 ≤ grossWigner ρ u := by
  obtain ⟨w, hw_nn, _, rfl⟩ := hρ
  rw [grossWigner_qutritStab_linear]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw_nn i) (grossWigner_qutritStab_nonneg i u)

theorem inQutritStabPolytope_wignerNegativity_zero {ρ : Mat3} (hρ : InQutritStabPolytope ρ) :
    wignerNegativity (grossWigner ρ) = 0 :=
  (wignerNegativity_eq_zero_iff (grossWigner ρ)).mpr (inQutritStabPolytope_grossWigner_nonneg hρ)

theorem rhoStrange3_not_in_qutritStabPolytope : ¬ InQutritStabPolytope rhoStrange3 := by
  intro hmem
  have hnn := inQutritStabPolytope_grossWigner_nonneg hmem (0, 0)
  rw [grossWigner_strange_at_origin] at hnn
  norm_num at hnn

private theorem qutritStab_origin_hit (i : Fin 12) :
    qutritStabLineHit i (0, 0) = (i.val % 3 == 0) := by
  revert i; decide

private theorem grossWigner_qutritStab_origin (i : Fin 12) :
    grossWigner (rhoQutritStab i) (0, 0) = if i.val % 3 = 0 then (1 / 3 : ℝ) else 0 := by
  unfold rhoQutritStab
  rw [grossWigner_clifford_zero_eq]
  have h := qutritStab_origin_hit i
  unfold qutritStabLineHit at h
  by_cases h0 : ((cliffordWordSymp (qutritStabWord i)).invApply (0, 0)).1 = 0 <;>
    by_cases hm : i.val % 3 = 0
  · simp [h0, hm]
  · simp [h0, hm] at h
  · simp [h0, hm] at h
  · simp [h0, hm]

theorem rhoStrange3_rom_ge_three (c : Fin 12 → ℝ)
    (hdecomp : rhoStrange3 = ∑ i : Fin 12, (c i : ℂ) • rhoQutritStab i) :
    (3 : ℝ) ≤ ∑ i : Fin 12, |c i| := by
  have hsum_c : (∑ i : Fin 12, (c i : ℂ)) = 1 := by
    have htr := congrArg Matrix.trace hdecomp
    rw [rhoStrange3_trace, Matrix.trace_sum] at htr
    simp_rw [Matrix.trace_smul, rhoQutritStab_trace, smul_eq_mul, mul_one] at htr
    exact htr.symm
  have hsum : ∑ i : Fin 12, c i = 1 := by
    have hre := congrArg Complex.re hsum_c
    simp only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] at hre
    exact hre
  have h00 : grossWigner rhoStrange3 (0, 0) =
      ∑ i : Fin 12, c i * (if i.val % 3 = 0 then (1 / 3 : ℝ) else 0) := by
    rw [hdecomp, grossWigner_qutritStab_linear]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [grossWigner_qutritStab_origin i]
  rw [grossWigner_strange_at_origin] at h00
  have horig : ∑ i : Fin 12, (if i.val % 3 = 0 then c i else 0) = -1 := by
    have h3 : ∑ i : Fin 12, c i * (if i.val % 3 = 0 then (1 / 3 : ℝ) else 0) =
        (∑ i : Fin 12, (if i.val % 3 = 0 then c i else 0)) / 3 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [h3] at h00
    linarith
  have hnonorig : ∑ i : Fin 12, (if i.val % 3 = 0 then (0 : ℝ) else c i) = 2 := by
    have hsplit :
        (∑ i : Fin 12, (if i.val % 3 = 0 then c i else 0)) +
          (∑ i : Fin 12, (if i.val % 3 = 0 then (0 : ℝ) else c i)) =
        ∑ i : Fin 12, c i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    linarith
  have hle1 : (1 : ℝ) ≤ ∑ i : Fin 12, (if i.val % 3 = 0 then |c i| else 0) := by
    have ha : |∑ i : Fin 12, (if i.val % 3 = 0 then c i else 0)| ≤
        ∑ i : Fin 12, |if i.val % 3 = 0 then c i else 0| := Finset.abs_sum_le_sum_abs _ _
    rw [horig] at ha
    have heq : ∑ i : Fin 12, |if i.val % 3 = 0 then c i else 0| =
        ∑ i : Fin 12, (if i.val % 3 = 0 then |c i| else 0) :=
      Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [heq] at ha
    norm_num at ha
    exact ha
  have hle2 : (2 : ℝ) ≤ ∑ i : Fin 12, (if i.val % 3 = 0 then (0 : ℝ) else |c i|) := by
    have ha : |∑ i : Fin 12, (if i.val % 3 = 0 then (0 : ℝ) else c i)| ≤
        ∑ i : Fin 12, |if i.val % 3 = 0 then (0 : ℝ) else c i| := Finset.abs_sum_le_sum_abs _ _
    rw [hnonorig] at ha
    have heq : ∑ i : Fin 12, |if i.val % 3 = 0 then (0 : ℝ) else c i| =
        ∑ i : Fin 12, (if i.val % 3 = 0 then (0 : ℝ) else |c i|) :=
      Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [heq] at ha
    norm_num at ha
    exact ha
  have hsplit_abs :
      (∑ i : Fin 12, (if i.val % 3 = 0 then |c i| else 0)) +
        (∑ i : Fin 12, (if i.val % 3 = 0 then (0 : ℝ) else |c i|)) =
      ∑ i : Fin 12, |c i| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  linarith

private theorem qutritStrange_primal_int (u : Phase3) :
    ∑ i : Fin 12,
        (if i.val % 3 = 0 then (-1 : ℤ) else 1) * (if qutritStabLineHit i u then 1 else 0) =
      if u = (0, 0) then -4 else 2 := by
  revert u; decide

theorem rhoStrange3_rom_three_attained :
    ∃ c : Fin 12 → ℝ,
      (∑ i : Fin 12, c i = 1) ∧
      rhoStrange3 = ∑ i : Fin 12, (c i : ℂ) • rhoQutritStab i ∧
      (∑ i : Fin 12, |c i| = 3) := by
  let c : Fin 12 → ℝ := fun i => if i.val % 3 = 0 then -(1 / 4 : ℝ) else (1 / 4 : ℝ)
  have hc_sum : ∑ i : Fin 12, c i = 1 := by
    simp only [c, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
  have hc_l1 : ∑ i : Fin 12, |c i| = 3 := by
    have hpt : ∀ i : Fin 12, |c i| = (1 / 4 : ℝ) := fun i => by
      simp only [c]
      split_ifs <;> norm_num
    simp_rw [hpt]
    norm_num
  have hrhs_herm : (∑ i : Fin 12, (c i : ℂ) • rhoQutritStab i).IsHermitian := by
    change (∑ i : Fin 12, (c i : ℂ) • rhoQutritStab i)ᴴ =
      ∑ i : Fin 12, (c i : ℂ) • rhoQutritStab i
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        show (rhoQutritStab i)ᴴ = rhoQutritStab i from rhoQutritStab_isHermitian i]
  have hdecomp : rhoStrange3 = ∑ i : Fin 12, (c i : ℂ) • rhoQutritStab i := by
    apply grossWigner_injective_hermitian rhoStrange3_posSemidef.isHermitian hrhs_herm
    intro u
    rw [grossWigner_qutritStab_linear]
    have hterm : ∀ i : Fin 12,
        c i * grossWigner (rhoQutritStab i) u =
          (((if i.val % 3 = 0 then (-1 : ℤ) else 1) *
            (if qutritStabLineHit i u then (1 : ℤ) else 0) : ℤ) : ℝ) / 12 := fun i => by
      unfold rhoQutritStab
      rw [grossWigner_clifford_zero_eq]
      unfold qutritStabLineHit
      simp only [c]
      by_cases hhit : ((cliffordWordSymp (qutritStabWord i)).invApply u).1 = 0 <;>
        by_cases hm : i.val % 3 = 0 <;>
        simp [hhit, hm] <;> norm_num
    simp_rw [hterm, ← Finset.sum_div]
    have hint : (∑ i : Fin 12,
        (((if i.val % 3 = 0 then (-1 : ℤ) else 1) *
          (if qutritStabLineHit i u then (1 : ℤ) else 0) : ℤ) : ℝ)) =
        ((if u = (0, 0) then (-4 : ℤ) else 2 : ℤ) : ℝ) := by
      exact_mod_cast qutritStrange_primal_int u
    rw [hint]
    by_cases hu : u = (0, 0)
    · subst hu
      rw [grossWigner_strange_at_origin]
      norm_num
    · rw [grossWigner_strange_off_origin u hu]
      simp [hu]
      norm_num
  exact ⟨c, hc_sum, hdecomp, hc_l1⟩

theorem rhoCS_rom_exact_eleven_fifths :
    (∀ c : Fin 60 → ℝ,
      rhoCS = ∑ i : Fin 60, (c i : ℂ) • rhoStab2 i →
      (11 / 5 : ℝ) ≤ ∑ i : Fin 60, |c i|) ∧
    (∃ c : Fin 60 → ℝ,
      (∑ i : Fin 60, c i = 1) ∧
      rhoCS = ∑ i : Fin 60, (c i : ℂ) • rhoStab2 i ∧
      (∑ i : Fin 60, |c i| = 11 / 5)) :=
  ⟨rhoCS_rom_ge_eleven_fifths, rhoCS_rom_eleven_fifths_attained⟩

private theorem star_mul_self_re (z : ℂ) : (star z * z).re = Complex.normSq z := by
  simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply]
  ring

private theorem star_mul_self_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  apply Complex.ext
  · simpa using star_mul_self_re z
  · simp only [RCLike.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_im]
    ring

private theorem omega3_re_two : 2 * omega3.re = -1 := by
  have h0 := congrArg Complex.re omega3_sum
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at h0
  have h2 : (omega3 ^ 2).re = omega3.re := by
    rw [← omega3_conj, RCLike.star_def, Complex.conj_re]
  linarith

private theorem omega3_normSq_eq_one : Complex.normSq omega3 = 1 := by
  have h1 : star omega3 * omega3 = 1 := by
    rw [omega3_conj, ← pow_succ, omega3_cube]
  have hre := congrArg Complex.re h1
  rw [star_mul_self_re, Complex.one_re] at hre
  exact hre

private theorem omega3_im_sq_four : 4 * omega3.im ^ 2 = 3 := by
  have h1 := omega3_normSq_eq_one
  rw [Complex.normSq_apply] at h1
  have hr := omega3_re_two
  nlinarith

private theorem omega3_pow_mod3 (n : ℕ) : omega3 ^ n = omega3 ^ (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, omega3_cube, one_pow, one_mul]

private theorem omega3_pow_eq_one_mod3 {n : ℕ} (h : omega3 ^ n = 1) : n % 3 = 0 := by
  rw [omega3_pow_mod3] at h
  have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
  have hr := omega3_re_two
  have h2re : (omega3 ^ 2).re = omega3.re := by
    rw [← omega3_conj, RCLike.star_def, Complex.conj_re]
  interval_cases hm : n % 3
  · rfl
  · rw [pow_one] at h
    have hre := congrArg Complex.re h
    simp only [Complex.one_re] at hre
    linarith
  · have hre := congrArg Complex.re h
    simp only [Complex.one_re] at hre
    linarith

private theorem qutrit_col_identity (r2 : ℝ) (z : ℂ) :
    (r2 + 2 * z.re) * (r2 + 2 * (z * omega3).re) +
    (r2 + 2 * (z * omega3).re) * (r2 + 2 * (z * omega3 ^ 2).re) +
    (r2 + 2 * (z * omega3 ^ 2).re) * (r2 + 2 * z.re) =
      3 * (r2 ^ 2 - Complex.normSq z) := by
  have hconj : (z * omega3 ^ 2).re = z.re * omega3.re + z.im * omega3.im := by
    rw [← omega3_conj, RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hmul : (z * omega3).re = z.re * omega3.re - z.im * omega3.im := Complex.mul_re z omega3
  rw [hconj, hmul, Complex.normSq_apply]
  have hr : omega3.re = -(1 / 2 : ℝ) := by linarith [omega3_re_two]
  have hi := omega3_im_sq_four
  rw [hr]
  linear_combination -z.im ^ 2 * hi

private theorem qutrit_col_sum (r2 : ℝ) (z : ℂ) :
    (r2 + 2 * z.re) + (r2 + 2 * (z * omega3).re) + (r2 + 2 * (z * omega3 ^ 2).re) = 3 * r2 := by
  have hconj : (z * omega3 ^ 2).re = z.re * omega3.re + z.im * omega3.im := by
    rw [← omega3_conj, RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hmul : (z * omega3).re = z.re * omega3.re - z.im * omega3.im := Complex.mul_re z omega3
  rw [hconj, hmul]
  have hr := omega3_re_two
  linear_combination 2 * z.re * hr

private theorem qutrit_col_normSq_le (r2 : ℝ) (z : ℂ)
    (h0 : 0 ≤ r2 + 2 * z.re)
    (h1 : 0 ≤ r2 + 2 * (z * omega3).re)
    (h2 : 0 ≤ r2 + 2 * (z * omega3 ^ 2).re) :
    Complex.normSq z ≤ r2 ^ 2 := by
  have hid := qutrit_col_identity r2 z
  nlinarith [mul_nonneg h0 h1, mul_nonneg h1 h2, mul_nonneg h2 h0]

private theorem complex_eq_ofReal_of_re_and_normSq {w : ℂ} {r : ℝ}
    (hre : w.re = r) (hns : Complex.normSq w = r ^ 2) : w = (r : ℂ) := by
  rw [Complex.normSq_apply, hre] at hns
  have him : w.im = 0 := by nlinarith [sq_nonneg w.im]
  exact Complex.ext (by simp [hre]) (by simp [him])

private theorem qutrit_col_eq_case (r2 : ℝ) (z : ℂ) (hr2 : 0 < r2)
    (h0 : 0 ≤ r2 + 2 * z.re)
    (h1 : 0 ≤ r2 + 2 * (z * omega3).re)
    (h2 : 0 ≤ r2 + 2 * (z * omega3 ^ 2).re)
    (heq : Complex.normSq z = r2 ^ 2) :
    ∃ p : ZMod 3,
      z * omega3 ^ p.val = (r2 : ℂ) ∧
      ∀ k : ZMod 3, r2 + 2 * (z * omega3 ^ k.val).re = if k = p then 3 * r2 else 0 := by
  set w0 : ℝ := r2 + 2 * z.re
  set w1 : ℝ := r2 + 2 * (z * omega3).re
  set w2 : ℝ := r2 + 2 * (z * omega3 ^ 2).re
  have hid : w0 * w1 + w1 * w2 + w2 * w0 = 0 := by
    have := qutrit_col_identity r2 z
    dsimp only [w0, w1, w2]
    linarith
  have hsum : w0 + w1 + w2 = 3 * r2 := qutrit_col_sum r2 z
  have hp01 : w0 * w1 = 0 := by nlinarith [mul_nonneg h0 h1, mul_nonneg h1 h2, mul_nonneg h2 h0]
  have hp12 : w1 * w2 = 0 := by nlinarith [mul_nonneg h0 h1, mul_nonneg h1 h2, mul_nonneg h2 h0]
  have hp20 : w2 * w0 = 0 := by nlinarith [mul_nonneg h0 h1, mul_nonneg h1 h2, mul_nonneg h2 h0]
  obtain ⟨hv0, hv1, hv2, _, _, _, _, _, _⟩ := zmod3_arith
  have hpos : 0 < w0 ∨ 0 < w1 ∨ 0 < w2 := by
    by_contra hnot
    push Not at hnot
    linarith
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  have h02 : (0 : ZMod 3) ≠ 2 := by decide
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  rcases hpos with hw0 | hw1 | hw2
  · have h1z : w1 = 0 := (mul_eq_zero.mp hp01).resolve_left (ne_of_gt hw0)
    have h2z : w2 = 0 := (mul_eq_zero.mp hp20).resolve_right (ne_of_gt hw0)
    have h0eq : w0 = 3 * r2 := by linarith
    have hz : z = (r2 : ℂ) := complex_eq_ofReal_of_re_and_normSq (by dsimp only [w0] at h0eq; linarith) heq
    refine ⟨0, ?_, ?_⟩
    · simp only [hv0, pow_zero, mul_one, hz]
    · intro k
      have hk : k = 0 ∨ k = 1 ∨ k = 2 := (by decide : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2) k
      rcases hk with rfl | rfl | rfl
      · simp only [hv0, pow_zero, mul_one, ↓reduceIte]; exact h0eq
      · simp only [hv1, pow_one, h10, ↓reduceIte]; exact h1z
      · simp only [hv2, h20, ↓reduceIte]; exact h2z
  · have h0z : w0 = 0 := (mul_eq_zero.mp hp01).resolve_right (ne_of_gt hw1)
    have h2z : w2 = 0 := (mul_eq_zero.mp hp12).resolve_left (ne_of_gt hw1)
    have h1eq : w1 = 3 * r2 := by linarith
    have hns1 : Complex.normSq (z * omega3) = r2 ^ 2 := by
      rw [map_mul, heq, omega3_normSq_eq_one, mul_one]
    have hz : z * omega3 = (r2 : ℂ) :=
      complex_eq_ofReal_of_re_and_normSq (by dsimp only [w1] at h1eq; linarith) hns1
    refine ⟨1, ?_, ?_⟩
    · simp only [hv1, pow_one, hz]
    · intro k
      have hk : k = 0 ∨ k = 1 ∨ k = 2 := (by decide : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2) k
      rcases hk with rfl | rfl | rfl
      · simp only [hv0, pow_zero, mul_one, h01, ↓reduceIte]; exact h0z
      · simp only [hv1, pow_one, ↓reduceIte]; exact h1eq
      · simp only [hv2, h21, ↓reduceIte]; exact h2z
  · have h1z : w1 = 0 := (mul_eq_zero.mp hp12).resolve_right (ne_of_gt hw2)
    have h0z : w0 = 0 := (mul_eq_zero.mp hp20).resolve_left (ne_of_gt hw2)
    have h2eq : w2 = 3 * r2 := by linarith
    have hns2 : Complex.normSq (z * omega3 ^ 2) = r2 ^ 2 := by
      rw [map_mul, map_pow, heq, omega3_normSq_eq_one, one_pow, mul_one]
    have hz : z * omega3 ^ 2 = (r2 : ℂ) :=
      complex_eq_ofReal_of_re_and_normSq (by dsimp only [w2] at h2eq; linarith) hns2
    refine ⟨2, ?_, ?_⟩
    · simp only [hv2, hz]
    · intro k
      have hk : k = 0 ∨ k = 1 ∨ k = 2 := (by decide : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2) k
      rcases hk with rfl | rfl | rfl
      · simp only [hv0, pow_zero, mul_one, h02, ↓reduceIte]; exact h0z
      · simp only [hv1, pow_one, h12, ↓reduceIte]; exact h1z
      · simp only [hv2, ↓reduceIte]; exact h2eq

private theorem re_add_conj_pair (a : ℂ) : (a + star a).re = 2 * a.re := by
  rw [Complex.add_re, RCLike.star_def, Complex.conj_re]
  ring

private theorem grossWigner_pure3_q0 (ψ : Fin 3 → ℂ) (p : ZMod 3) :
    3 * grossWigner (Matrix.vecMulVec ψ (star ψ)) (0, p) =
      Complex.normSq (ψ 0) + 2 * (star (ψ 2) * ψ 1 * omega3 ^ p.val).re := by
  unfold grossWigner
  rw [trace_vecMulVec_mul]
  have h3 : 3 * ((star ψ ⬝ᵥ (grossPhasePoint (0, p) *ᵥ ψ)).re / 3) =
      (star ψ ⬝ᵥ (grossPhasePoint (0, p) *ᵥ ψ)).re := by ring
  rw [h3]
  obtain ⟨hv0, hv1, hv2, _, _, _, _, _, _⟩ := zmod3_arith
  have hp : p = 0 ∨ p = 1 ∨ p = 2 := (by decide : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2) p
  rcases hp with rfl | rfl | rfl
  · have hexp : star ψ ⬝ᵥ (grossPhasePoint (0, 0) *ᵥ ψ) =
        star (ψ 0) * ψ 0 + (star (ψ 2) * ψ 1 + star (star (ψ 2) * ψ 1)) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, grossPhasePoint, hv0]
      ring
    rw [hexp, Complex.add_re, star_mul_self_re, re_add_conj_pair]
    simp [hv0]
  · have hexp : star ψ ⬝ᵥ (grossPhasePoint (0, 1) *ᵥ ψ) =
        star (ψ 0) * ψ 0 + (star (ψ 2) * ψ 1 * omega3 + star (star (ψ 2) * ψ 1 * omega3)) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, grossPhasePoint, hv0, hv1,
        omega3_conj_ring]
      ring
    rw [hexp, Complex.add_re, star_mul_self_re, re_add_conj_pair]
    simp [hv1]
  · have hexp : star ψ ⬝ᵥ (grossPhasePoint (0, 2) *ᵥ ψ) =
        star (ψ 0) * ψ 0 + (star (ψ 2) * ψ 1 * omega3 ^ 2 + star (star (ψ 2) * ψ 1 * omega3 ^ 2)) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, grossPhasePoint, hv0, hv2,
        omega3_conj_ring, omega3_pow2_sq]
      ring
    rw [hexp, Complex.add_re, star_mul_self_re, re_add_conj_pair]
    simp [hv2]

private theorem grossWigner_pure3_q1 (ψ : Fin 3 → ℂ) (p : ZMod 3) :
    3 * grossWigner (Matrix.vecMulVec ψ (star ψ)) (1, p) =
      Complex.normSq (ψ 1) + 2 * (star (ψ 0) * ψ 2 * omega3 ^ p.val).re := by
  unfold grossWigner
  rw [trace_vecMulVec_mul]
  have h3 : 3 * ((star ψ ⬝ᵥ (grossPhasePoint (1, p) *ᵥ ψ)).re / 3) =
      (star ψ ⬝ᵥ (grossPhasePoint (1, p) *ᵥ ψ)).re := by ring
  rw [h3]
  obtain ⟨hv0, hv1, hv2, _, _, _, _, _, _⟩ := zmod3_arith
  have hp : p = 0 ∨ p = 1 ∨ p = 2 := (by decide : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2) p
  rcases hp with rfl | rfl | rfl
  · have hexp : star ψ ⬝ᵥ (grossPhasePoint (1, 0) *ᵥ ψ) =
        star (ψ 1) * ψ 1 + (star (ψ 0) * ψ 2 + star (star (ψ 0) * ψ 2)) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, grossPhasePoint, hv0, hv1]
      ring
    rw [hexp, Complex.add_re, star_mul_self_re, re_add_conj_pair]
    simp [hv0]
  · have hexp : star ψ ⬝ᵥ (grossPhasePoint (1, 1) *ᵥ ψ) =
        star (ψ 1) * ψ 1 + (star (ψ 0) * ψ 2 * omega3 + star (star (ψ 0) * ψ 2 * omega3)) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, grossPhasePoint, hv1,
        omega3_conj_ring]
      ring
    rw [hexp, Complex.add_re, star_mul_self_re, re_add_conj_pair]
    simp [hv1]
  · have hexp : star ψ ⬝ᵥ (grossPhasePoint (1, 2) *ᵥ ψ) =
        star (ψ 1) * ψ 1 + (star (ψ 0) * ψ 2 * omega3 ^ 2 + star (star (ψ 0) * ψ 2 * omega3 ^ 2)) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, grossPhasePoint, hv1, hv2,
        omega3_conj_ring, omega3_pow2_sq]
      ring
    rw [hexp, Complex.add_re, star_mul_self_re, re_add_conj_pair]
    simp [hv2]

private theorem grossWigner_pure3_q2 (ψ : Fin 3 → ℂ) (p : ZMod 3) :
    3 * grossWigner (Matrix.vecMulVec ψ (star ψ)) (2, p) =
      Complex.normSq (ψ 2) + 2 * (star (ψ 1) * ψ 0 * omega3 ^ p.val).re := by
  unfold grossWigner
  rw [trace_vecMulVec_mul]
  have h3 : 3 * ((star ψ ⬝ᵥ (grossPhasePoint (2, p) *ᵥ ψ)).re / 3) =
      (star ψ ⬝ᵥ (grossPhasePoint (2, p) *ᵥ ψ)).re := by ring
  rw [h3]
  obtain ⟨hv0, hv1, hv2, _, _, _, _, _, _⟩ := zmod3_arith
  have hp : p = 0 ∨ p = 1 ∨ p = 2 := (by decide : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2) p
  rcases hp with rfl | rfl | rfl
  · have hexp : star ψ ⬝ᵥ (grossPhasePoint (2, 0) *ᵥ ψ) =
        star (ψ 2) * ψ 2 + (star (ψ 1) * ψ 0 + star (star (ψ 1) * ψ 0)) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, grossPhasePoint, hv0, hv2]
      ring
    rw [hexp, Complex.add_re, star_mul_self_re, re_add_conj_pair]
    simp [hv0]
  · have hexp : star ψ ⬝ᵥ (grossPhasePoint (2, 1) *ᵥ ψ) =
        star (ψ 2) * ψ 2 + (star (ψ 1) * ψ 0 * omega3 + star (star (ψ 1) * ψ 0 * omega3)) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, grossPhasePoint, hv1, hv2,
        omega3_conj_ring]
      ring
    rw [hexp, Complex.add_re, star_mul_self_re, re_add_conj_pair]
    simp [hv1]
  · have hexp : star ψ ⬝ᵥ (grossPhasePoint (2, 2) *ᵥ ψ) =
        star (ψ 2) * ψ 2 + (star (ψ 1) * ψ 0 * omega3 ^ 2 + star (star (ψ 1) * ψ 0 * omega3 ^ 2)) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, grossPhasePoint, hv2,
        omega3_conj_ring, omega3_pow2_sq]
      ring
    rw [hexp, Complex.add_re, star_mul_self_re, re_add_conj_pair]
    simp [hv2]

private theorem grossWigner_rhoQutritStab_mul3 (i : Fin 12) (u : Phase3) :
    3 * grossWigner (rhoQutritStab i) u = if qutritStabLineHit i u then 1 else 0 := by
  unfold rhoQutritStab
  rw [grossWigner_clifford_zero_eq]
  unfold qutritStabLineHit
  by_cases h : ((cliffordWordSymp (qutritStabWord i)).invApply u).1 = 0
  · simp [h]
  · simp [h]

private theorem qutrit_vert_line (a : ZMod 3) :
    ∃ i : Fin 12, ∀ q p : ZMod 3, qutritStabLineHit i (q, p) = (q == a) := by
  revert a; decide

private theorem qutrit_line_of_sum_zero (p0 p1 p2 : ZMod 3) (hsum : p0 + p1 + p2 = 0) :
    ∃ i : Fin 12, ∀ q p : ZMod 3,
      qutritStabLineHit i (q, p) =
        (if q = 0 then p == p0 else if q = 1 then p == p1 else p == p2) := by
  revert p0 p1 p2; decide

theorem gross_discrete_hudson_qutrit_converse (ψ : Fin 3 → ℂ)
    (hnorm : star ψ ⬝ᵥ ψ = 1)
    (hnonneg : ∀ u : Phase3, 0 ≤ grossWigner (Matrix.vecMulVec ψ (star ψ)) u) :
    ∃ i : Fin 12, Matrix.vecMulVec ψ (star ψ) = rhoQutritStab i := by
  set a : ℝ := Complex.normSq (ψ 0)
  set b : ℝ := Complex.normSq (ψ 1)
  set c : ℝ := Complex.normSq (ψ 2)
  have ha_nn : 0 ≤ a := Complex.normSq_nonneg _
  have hb_nn : 0 ≤ b := Complex.normSq_nonneg _
  have hc_nn : 0 ≤ c := Complex.normSq_nonneg _
  have habc : a + b + c = 1 := by
    have hre := congrArg Complex.re hnorm
    simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, Complex.add_re, Complex.one_re,
      star_mul_self_re] at hre
    exact hre
  obtain ⟨hv0, hv1, hv2, _, _, _, _, _, _⟩ := zmod3_arith
  have hw_nn : ∀ q p : ZMod 3, 0 ≤ 3 * grossWigner (Matrix.vecMulVec ψ (star ψ)) (q, p) :=
    fun q p => by linarith [hnonneg (q, p)]
  set z0 : ℂ := star (ψ 2) * ψ 1
  set z1 : ℂ := star (ψ 0) * ψ 2
  set z2 : ℂ := star (ψ 1) * ψ 0
  have hz0_ns : Complex.normSq z0 = b * c := by
    simp only [z0, map_mul, RCLike.star_def, Complex.normSq_conj, b, c]; ring
  have hz1_ns : Complex.normSq z1 = a * c := by
    simp only [z1, map_mul, RCLike.star_def, Complex.normSq_conj, a, c]
  have hz2_ns : Complex.normSq z2 = a * b := by
    simp only [z2, map_mul, RCLike.star_def, Complex.normSq_conj, a, b]; ring
  have h0_0 : 0 ≤ a + 2 * z0.re := by
    have h := hw_nn 0 0; rw [grossWigner_pure3_q0, hv0, pow_zero, mul_one] at h; exact h
  have h0_1 : 0 ≤ a + 2 * (z0 * omega3).re := by
    have h := hw_nn 0 1; rw [grossWigner_pure3_q0, hv1, pow_one] at h; exact h
  have h0_2 : 0 ≤ a + 2 * (z0 * omega3 ^ 2).re := by
    have h := hw_nn 0 2; rw [grossWigner_pure3_q0, hv2] at h; exact h
  have h1_0 : 0 ≤ b + 2 * z1.re := by
    have h := hw_nn 1 0; rw [grossWigner_pure3_q1, hv0, pow_zero, mul_one] at h; exact h
  have h1_1 : 0 ≤ b + 2 * (z1 * omega3).re := by
    have h := hw_nn 1 1; rw [grossWigner_pure3_q1, hv1, pow_one] at h; exact h
  have h1_2 : 0 ≤ b + 2 * (z1 * omega3 ^ 2).re := by
    have h := hw_nn 1 2; rw [grossWigner_pure3_q1, hv2] at h; exact h
  have h2_0 : 0 ≤ c + 2 * z2.re := by
    have h := hw_nn 2 0; rw [grossWigner_pure3_q2, hv0, pow_zero, mul_one] at h; exact h
  have h2_1 : 0 ≤ c + 2 * (z2 * omega3).re := by
    have h := hw_nn 2 1; rw [grossWigner_pure3_q2, hv1, pow_one] at h; exact h
  have h2_2 : 0 ≤ c + 2 * (z2 * omega3 ^ 2).re := by
    have h := hw_nn 2 2; rw [grossWigner_pure3_q2, hv2] at h; exact h
  have hbc_le : b * c ≤ a ^ 2 := by
    rw [← hz0_ns]; exact qutrit_col_normSq_le a z0 h0_0 h0_1 h0_2
  have hac_le : a * c ≤ b ^ 2 := by
    rw [← hz1_ns]; exact qutrit_col_normSq_le b z1 h1_0 h1_1 h1_2
  have hab_le : a * b ≤ c ^ 2 := by
    rw [← hz2_ns]; exact qutrit_col_normSq_le c z2 h2_0 h2_1 h2_2
  by_cases hall_pos : 0 < a ∧ 0 < b ∧ 0 < c
  · obtain ⟨ha_pos, hb_pos, hc_pos⟩ := hall_pos
    have hbal :
        (a ^ 2 - b * c) * (b ^ 2 * c ^ 2) +
        (b ^ 2 - a * c) * (b * c ^ 3) +
        (c ^ 2 - a * b) * (a * b * c ^ 2) = 0 := by ring
    have hbc_eq : b * c = a ^ 2 := by
      have hm1 : 0 < b ^ 2 * c ^ 2 := by positivity
      have hm2 : 0 ≤ (b ^ 2 - a * c) * (b * c ^ 3) := mul_nonneg (by linarith) (by positivity)
      have hm3 : 0 ≤ (c ^ 2 - a * b) * (a * b * c ^ 2) := mul_nonneg (by linarith) (by positivity)
      nlinarith
    have hac_eq : a * c = b ^ 2 := by
      have hm1 : 0 ≤ (a ^ 2 - b * c) * (b ^ 2 * c ^ 2) := mul_nonneg (by linarith) (by positivity)
      have hm2 : 0 < b * c ^ 3 := by positivity
      have hm3 : 0 ≤ (c ^ 2 - a * b) * (a * b * c ^ 2) := mul_nonneg (by linarith) (by positivity)
      nlinarith
    have hab_eq : a * b = c ^ 2 := by
      have hm1 : 0 ≤ (a ^ 2 - b * c) * (b ^ 2 * c ^ 2) := mul_nonneg (by linarith) (by positivity)
      have hm2 : 0 ≤ (b ^ 2 - a * c) * (b * c ^ 3) := mul_nonneg (by linarith) (by positivity)
      have hm3 : 0 < a * b * c ^ 2 := by positivity
      nlinarith
    have hab_same : a = b := by nlinarith
    have hbc_same : b = c := by nlinarith
    have ha3 : 3 * a = 1 := by linarith
    have hb3 : 3 * b = 1 := by linarith
    have hc3 : 3 * c = 1 := by linarith
    obtain ⟨p0, hp0_eq, hp0_w⟩ := qutrit_col_eq_case a z0 ha_pos h0_0 h0_1 h0_2 (by rw [hz0_ns, hbc_eq])
    obtain ⟨p1, hp1_eq, hp1_w⟩ := qutrit_col_eq_case b z1 hb_pos h1_0 h1_1 h1_2 (by rw [hz1_ns, hac_eq])
    obtain ⟨p2, hp2_eq, hp2_w⟩ := qutrit_col_eq_case c z2 hc_pos h2_0 h2_1 h2_2 (by rw [hz2_ns, hab_eq])
    have hprod_z : z0 * z1 * z2 = (a : ℂ) * (b : ℂ) * (c : ℂ) := by
      have hreorder : z0 * z1 * z2 = (star (ψ 0) * ψ 0) * (star (ψ 1) * ψ 1) * (star (ψ 2) * ψ 2) := by
        dsimp only [z0, z1, z2]; ring
      rw [hreorder, star_mul_self_eq_normSq, star_mul_self_eq_normSq, star_mul_self_eq_normSq]
    have hprod_eq : (a : ℂ) * (b : ℂ) * (c : ℂ) * omega3 ^ (p0.val + p1.val + p2.val) =
        (a : ℂ) * (b : ℂ) * (c : ℂ) := by
      calc (a : ℂ) * (b : ℂ) * (c : ℂ) * omega3 ^ (p0.val + p1.val + p2.val)
          = (z0 * z1 * z2) * (omega3 ^ p0.val * omega3 ^ p1.val * omega3 ^ p2.val) := by
              rw [hprod_z, pow_add, pow_add]
        _ = (z0 * omega3 ^ p0.val) * (z1 * omega3 ^ p1.val) * (z2 * omega3 ^ p2.val) := by ring
        _ = (a : ℂ) * (b : ℂ) * (c : ℂ) := by rw [hp0_eq, hp1_eq, hp2_eq]
    have habc_ne : (a : ℂ) * (b : ℂ) * (c : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> exact Complex.ofReal_ne_zero.mpr (ne_of_gt ‹_›)
    have hom_one : omega3 ^ (p0.val + p1.val + p2.val) = 1 :=
      mul_left_cancel₀ habc_ne (by rw [hprod_eq, mul_one])
    have hmod0 : (p0.val + p1.val + p2.val) % 3 = 0 := omega3_pow_eq_one_mod3 hom_one
    have hsum0 : p0 + p1 + p2 = 0 := by
      have hcast : ((p0.val + p1.val + p2.val : ℕ) : ZMod 3) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact Nat.dvd_of_mod_eq_zero hmod0
      simpa [Nat.cast_add, ZMod.natCast_zmod_val] using hcast
    obtain ⟨i, hi⟩ := qutrit_line_of_sum_zero p0 p1 p2 hsum0
    refine ⟨i, grossWigner_injective_hermitian (outer_posSemidef ψ).isHermitian (rhoQutritStab_isHermitian i) ?_⟩
    intro ⟨q, p⟩
    suffices h3eq : 3 * grossWigner (Matrix.vecMulVec ψ (star ψ)) (q, p) = 3 * grossWigner (rhoQutritStab i) (q, p) by
      linarith
    rw [grossWigner_rhoQutritStab_mul3, hi q p]
    have hq : q = 0 ∨ q = 1 ∨ q = 2 := by revert q; decide
    rcases hq with rfl | rfl | rfl
    · rw [grossWigner_pure3_q0, hp0_w p, ha3]
      by_cases hpp : p = p0 <;> simp [hpp]
    · have h10 : (1 : ZMod 3) ≠ 0 := by decide
      rw [grossWigner_pure3_q1, hp1_w p, hb3]
      by_cases hpp : p = p1 <;> simp [h10, hpp]
    · have h20 : (2 : ZMod 3) ≠ 0 := by decide
      have h21 : (2 : ZMod 3) ≠ 1 := by decide
      rw [grossWigner_pure3_q2, hp2_w p, hc3]
      by_cases hpp : p = p2 <;> simp [h20, h21, hpp]
  · have hzero : a = 0 ∨ b = 0 ∨ c = 0 := by
      by_contra hnz
      push Not at hnz
      exact hall_pos ⟨lt_of_le_of_ne ha_nn (Ne.symm hnz.1),
        lt_of_le_of_ne hb_nn (Ne.symm hnz.2.1), lt_of_le_of_ne hc_nn (Ne.symm hnz.2.2)⟩
    have hbasis : (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 1) := by
      rcases hzero with ha0 | hb0 | hc0
      · have hbc0 : b * c = 0 := by nlinarith
        rcases mul_eq_zero.mp hbc0 with hb0 | hc0
        · right; right; exact ⟨ha0, hb0, by linarith⟩
        · right; left; exact ⟨ha0, by linarith, hc0⟩
      · have hac0 : a * c = 0 := by nlinarith
        rcases mul_eq_zero.mp hac0 with ha0 | hc0
        · right; right; exact ⟨ha0, hb0, by linarith⟩
        · left; exact ⟨by linarith, hb0, hc0⟩
      · have hab0 : a * b = 0 := by nlinarith
        rcases mul_eq_zero.mp hab0 with ha0 | hb0
        · right; left; exact ⟨ha0, by linarith, hc0⟩
        · left; exact ⟨by linarith, hb0, hc0⟩
    have hz_zero : z0 = 0 ∧ z1 = 0 ∧ z2 = 0 := by
      have h0z : Complex.normSq z0 = 0 := by
        rw [hz0_ns]; rcases hbasis with ⟨ha0, hb0, hc0⟩ | ⟨ha0, hb0, hc0⟩ | ⟨ha0, hb0, hc0⟩ <;> simp [hb0, hc0]
      have h1z : Complex.normSq z1 = 0 := by
        rw [hz1_ns]; rcases hbasis with ⟨ha0, hb0, hc0⟩ | ⟨ha0, hb0, hc0⟩ | ⟨ha0, hb0, hc0⟩ <;> simp [ha0, hc0]
      have h2z : Complex.normSq z2 = 0 := by
        rw [hz2_ns]; rcases hbasis with ⟨ha0, hb0, hc0⟩ | ⟨ha0, hb0, hc0⟩ | ⟨ha0, hb0, hc0⟩ <;> simp [ha0, hb0]
      exact ⟨Complex.normSq_eq_zero.mp h0z, Complex.normSq_eq_zero.mp h1z, Complex.normSq_eq_zero.mp h2z⟩
    obtain ⟨hz0_0, hz1_0, hz2_0⟩ := hz_zero
    have h01 : (0 : ZMod 3) ≠ 1 := by decide
    have h02 : (0 : ZMod 3) ≠ 2 := by decide
    have h10 : (1 : ZMod 3) ≠ 0 := by decide
    have h12 : (1 : ZMod 3) ≠ 2 := by decide
    have h20 : (2 : ZMod 3) ≠ 0 := by decide
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    have hmatch : ∀ k : ZMod 3,
        (a = (if k = 0 then 1 else 0) ∧ b = (if k = 1 then 1 else 0) ∧ c = (if k = 2 then 1 else 0)) →
        ∃ i : Fin 12, Matrix.vecMulVec ψ (star ψ) = rhoQutritStab i := fun k ⟨ha_k, hb_k, hc_k⟩ => by
      obtain ⟨i, hi⟩ := qutrit_vert_line k
      refine ⟨i, grossWigner_injective_hermitian (outer_posSemidef ψ).isHermitian (rhoQutritStab_isHermitian i) ?_⟩
      intro ⟨q, p⟩
      suffices h3eq : 3 * grossWigner (Matrix.vecMulVec ψ (star ψ)) (q, p) = 3 * grossWigner (rhoQutritStab i) (q, p) by
        linarith
      rw [grossWigner_rhoQutritStab_mul3, hi q p]
      have hq : q = 0 ∨ q = 1 ∨ q = 2 := (by decide : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2) q
      have hk : k = 0 ∨ k = 1 ∨ k = 2 := (by decide : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2) k
      rcases hq with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl
      · rw [grossWigner_pure3_q0, show star (ψ 2) * ψ 1 = z0 from rfl, hz0_0, zero_mul,
            Complex.zero_re, mul_zero, add_zero, show Complex.normSq (ψ 0) = a from rfl, ha_k]
        simp
      · rw [grossWigner_pure3_q0, show star (ψ 2) * ψ 1 = z0 from rfl, hz0_0, zero_mul,
            Complex.zero_re, mul_zero, add_zero, show Complex.normSq (ψ 0) = a from rfl, ha_k]
        simp [h01, h10]
      · rw [grossWigner_pure3_q0, show star (ψ 2) * ψ 1 = z0 from rfl, hz0_0, zero_mul,
            Complex.zero_re, mul_zero, add_zero, show Complex.normSq (ψ 0) = a from rfl, ha_k]
        simp [h02, h20]
      · rw [grossWigner_pure3_q1, show star (ψ 0) * ψ 2 = z1 from rfl, hz1_0, zero_mul,
            Complex.zero_re, mul_zero, add_zero, show Complex.normSq (ψ 1) = b from rfl, hb_k]
        simp [h01, h10]
      · rw [grossWigner_pure3_q1, show star (ψ 0) * ψ 2 = z1 from rfl, hz1_0, zero_mul,
            Complex.zero_re, mul_zero, add_zero, show Complex.normSq (ψ 1) = b from rfl, hb_k]
        simp
      · rw [grossWigner_pure3_q1, show star (ψ 0) * ψ 2 = z1 from rfl, hz1_0, zero_mul,
            Complex.zero_re, mul_zero, add_zero, show Complex.normSq (ψ 1) = b from rfl, hb_k]
        simp [h12, h21]
      · rw [grossWigner_pure3_q2, show star (ψ 1) * ψ 0 = z2 from rfl, hz2_0, zero_mul,
            Complex.zero_re, mul_zero, add_zero, show Complex.normSq (ψ 2) = c from rfl, hc_k]
        simp [h02, h20]
      · rw [grossWigner_pure3_q2, show star (ψ 1) * ψ 0 = z2 from rfl, hz2_0, zero_mul,
            Complex.zero_re, mul_zero, add_zero, show Complex.normSq (ψ 2) = c from rfl, hc_k]
        simp [h12, h21]
      · rw [grossWigner_pure3_q2, show star (ψ 1) * ψ 0 = z2 from rfl, hz2_0, zero_mul,
            Complex.zero_re, mul_zero, add_zero, show Complex.normSq (ψ 2) = c from rfl, hc_k]
        simp
    rcases hbasis with ⟨ha1, hb0, hc0⟩ | ⟨ha0, hb1, hc0⟩ | ⟨ha0, hb0, hc1⟩
    · exact hmatch 0 ⟨by simp [ha1], by simp [hb0, h01], by simp [hc0, h02]⟩
    · exact hmatch 1 ⟨by simp [ha0, h10], by simp [hb1], by simp [hc0, h12]⟩
    · exact hmatch 2 ⟨by simp [ha0, h20], by simp [hb0, h21], by simp [hc1]⟩

theorem gross_discrete_hudson_qutrit_iff (ψ : Fin 3 → ℂ)
    (hnorm : star ψ ⬝ᵥ ψ = 1) :
    (∀ u : Phase3, 0 ≤ grossWigner (Matrix.vecMulVec ψ (star ψ)) u) ↔
      ∃ i : Fin 12, Matrix.vecMulVec ψ (star ψ) = rhoQutritStab i := by
  constructor
  · exact gross_discrete_hudson_qutrit_converse ψ hnorm
  · rintro ⟨i, hi⟩ u
    rw [hi]
    exact grossWigner_qutritStab_nonneg i u

theorem gross_discrete_hudson_qutrit_negativity_iff (ψ : Fin 3 → ℂ)
    (hnorm : star ψ ⬝ᵥ ψ = 1) :
    wignerNegativity (grossWigner (Matrix.vecMulVec ψ (star ψ))) = 0 ↔
      ∃ i : Fin 12, Matrix.vecMulVec ψ (star ψ) = rhoQutritStab i := by
  rw [wignerNegativity_eq_zero_iff]
  exact gross_discrete_hudson_qutrit_iff ψ hnorm

private theorem pure_density3_eq_vecMulVec (ρ : Mat3)
    (hH : ρ.IsHermitian) (hId : ρ * ρ = ρ) (hTr : Matrix.trace ρ = 1) :
    ∃ ψ : Fin 3 → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ ρ = Matrix.vecMulVec ψ (star ψ) := by
  have hdiag : ∀ a : Fin 3, ρ a a = ∑ k : Fin 3, (Complex.normSq (ρ k a) : ℂ) := fun a => by
    have hmul : (ρ * ρ) a a = ρ a a := congrFun (congrFun hId a) a
    rw [← hmul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hba : ρ a k = star (ρ k a) := by
      have := congrFun (congrFun (show ρᴴ = ρ from hH) a) k
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [hba, star_mul_self_eq_normSq]
  have hdiag_im : ∀ a : Fin 3, (ρ a a).im = 0 := fun a => by
    rw [hdiag a, Complex.im_sum]
    simp
  have hdiag_eq : ∀ a : Fin 3, ρ a a = ((ρ a a).re : ℂ) := fun a =>
    Complex.ext (by simp) (by simp [hdiag_im a])
  have htr_re : (ρ 0 0).re + (ρ 1 1).re + (ρ 2 2).re = 1 := by
    have h := congrArg Complex.re hTr
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three] using h
  have hex_pos : ∃ a : Fin 3, 0 < (ρ a a).re := by
    by_contra hall
    push Not at hall
    linarith [hall 0, hall 1, hall 2]
  obtain ⟨a, ha_pos⟩ := hex_pos
  set s : ℝ := Real.sqrt (ρ a a).re
  have hs_pos : 0 < s := Real.sqrt_pos.mpr ha_pos
  have hs_sq : (s : ℂ) * (s : ℂ) = ρ a a := by
    rw [← Complex.ofReal_mul, show s * s = (ρ a a).re from Real.mul_self_sqrt (le_of_lt ha_pos),
        ← hdiag_eq a]
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
  let ψ : Fin 3 → ℂ := fun j => ρ j a / (s : ℂ)
  have hψ_norm : star ψ ⬝ᵥ ψ = 1 := by
    have hsum : star ψ ⬝ᵥ ψ = (∑ k : Fin 3, (Complex.normSq (ρ k a) : ℂ)) / ((s : ℂ) * (s : ℂ)) := by
      simp only [dotProduct, Pi.star_apply, ψ, RCLike.star_def, map_div₀, Complex.conj_ofReal]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [div_mul_div_comm, ← RCLike.star_def, star_mul_self_eq_normSq]
    rw [hsum, ← hdiag a, hs_sq, div_self (by rw [← hs_sq]; exact mul_ne_zero hs_ne hs_ne)]
  set P : Mat3 := Matrix.vecMulVec ψ (star ψ)
  have hP_herm : P.IsHermitian := (outer_posSemidef ψ).isHermitian
  have hP_tr : Matrix.trace P = 1 := by
    dsimp only [P]; rw [trace_vecMulVec, hψ_norm]
  have hρψ : ρ *ᵥ ψ = ψ := by
    ext i
    simp only [Matrix.mulVec, dotProduct, ψ]
    have hmul : ∑ k : Fin 3, ρ i k * (ρ k a / (s : ℂ)) = (∑ k : Fin 3, ρ i k * ρ k a) / (s : ℂ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hmul]
    have hij : ∑ k : Fin 3, ρ i k * ρ k a = ρ i a := congrFun (congrFun hId i) a
    rw [hij]
  have hρP : ρ * P = P := by
    ext i j
    simp only [Matrix.mul_apply, P, Matrix.vecMulVec_apply]
    have hmul : ∑ k : Fin 3, ρ i k * (ψ k * star ψ j) = (∑ k : Fin 3, ρ i k * ψ k) * star ψ j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hmul]
    have hi : ∑ k : Fin 3, ρ i k * ψ k = ψ i := congrFun hρψ i
    rw [hi]
  have hPρ : P * ρ = P := by
    have h := congrArg Matrix.conjTranspose hρP
    rw [Matrix.conjTranspose_mul, show Pᴴ = P from hP_herm, show ρᴴ = ρ from hH] at h
    exact h
  have hPP : P * P = P := by
    ext i j
    simp only [Matrix.mul_apply, P, Matrix.vecMulVec_apply]
    have hmul : ∑ k : Fin 3, ψ i * star ψ k * (ψ k * star ψ j) =
        ψ i * (star ψ ⬝ᵥ ψ) * star ψ j := by
      simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hmul, hψ_norm, mul_one]
  set Q : Mat3 := ρ - P
  have hQ_herm : Q.IsHermitian := by
    change (ρ - P)ᴴ = ρ - P
    rw [Matrix.conjTranspose_sub, show ρᴴ = ρ from hH, show Pᴴ = P from hP_herm]
  have hQ_id : Q * Q = Q := by
    dsimp only [Q]
    rw [sub_mul, mul_sub, mul_sub, hId, hρP, hPρ, hPP]
    abel
  have hQ_tr : Matrix.trace Q = 0 := by
    dsimp only [Q]
    rw [Matrix.trace_sub, hTr, hP_tr, sub_self]
  have hQ_sum : ∑ i : Fin 3, ∑ j : Fin 3, Complex.normSq (Q i j) = 0 := by
    have htr2 : Matrix.trace (Qᴴ * Q) = ∑ i : Fin 3, ∑ j : Fin 3, (Complex.normSq (Q j i) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => star_mul_self_eq_normSq (Q j i)
    rw [show Qᴴ = Q from hQ_herm, hQ_id, hQ_tr] at htr2
    have hre := congrArg Complex.re htr2.symm
    simp only [Complex.re_sum, Complex.ofReal_re, Complex.zero_re] at hre
    rw [Finset.sum_comm]
    exact hre
  have hQ_zero : Q = 0 := by
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ =>
      Finset.sum_nonneg fun c _ => Complex.normSq_nonneg (Q r c))).mp hQ_sum i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ =>
      Complex.normSq_nonneg (Q i c))).mp hi j (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hij
  exact ⟨ψ, hψ_norm, sub_eq_zero.mp hQ_zero⟩

theorem gross_discrete_hudson_qutrit_pure_density_iff (ρ : Mat3)
    (hH : ρ.IsHermitian) (hId : ρ * ρ = ρ) (hTr : Matrix.trace ρ = 1) :
    (∀ u : Phase3, 0 ≤ grossWigner ρ u) ↔ ∃ i : Fin 12, ρ = rhoQutritStab i := by
  obtain ⟨ψ, hnorm, rfl⟩ := pure_density3_eq_vecMulVec ρ hH hId hTr
  exact gross_discrete_hudson_qutrit_iff ψ hnorm

theorem ketZero3_norm : star ketZero3 ⬝ᵥ ketZero3 = 1 := by
  rw [← trace_vecMulVec]
  exact rhoZero3_trace

theorem ketStrange3_norm : star ketStrange3 ⬝ᵥ ketStrange3 = 1 := by
  rw [← trace_vecMulVec]
  exact rhoStrange3_trace

theorem rhoStrange3_not_qutritStab : ¬ ∃ i : Fin 12, rhoStrange3 = rhoQutritStab i := by
  rintro ⟨i, hi⟩
  exact rhoStrange3_not_in_qutritStabPolytope (hi ▸ rhoQutritStab_mem_polytope i)

private def cic0ToStab2Arr (i : Fin 60) : Fin 60 :=
  match i.val with
  | 0 => 3 | 1 => 7 | 2 => 11 | 3 => 10 | 4 => 6 | 5 => 2 | 6 => 15 | 7 => 19 | 8 => 23 | 9 => 22
  | 10 => 18 | 11 => 14 | 12 => 27 | 13 => 31 | 14 => 35 | 15 => 34 | 16 => 30 | 17 => 26 | 18 => 39 | 19 => 43
  | 20 => 42 | 21 => 38 | 22 => 47 | 23 => 51 | 24 => 50 | 25 => 46 | 26 => 55 | 27 => 59 | 28 => 58 | 29 => 54
  | 30 => 53 | 31 => 57 | 32 => 56 | 33 => 52 | 34 => 45 | 35 => 49 | 36 => 48 | 37 => 44 | 38 => 37 | 39 => 41
  | 40 => 40 | 41 => 36 | 42 => 25 | 43 => 29 | 44 => 33 | 45 => 32 | 46 => 28 | 47 => 24 | 48 => 13 | 49 => 17
  | 50 => 21 | 51 => 20 | 52 => 16 | 53 => 12 | 54 => 1 | 55 => 5 | 56 => 9 | 57 => 8 | 58 => 4 | _ => 0

private def stab2ToCic0Arr (i : Fin 60) : Fin 60 :=
  match i.val with
  | 0 => 59 | 1 => 54 | 2 => 5 | 3 => 0 | 4 => 58 | 5 => 55 | 6 => 4 | 7 => 1 | 8 => 57 | 9 => 56
  | 10 => 3 | 11 => 2 | 12 => 53 | 13 => 48 | 14 => 11 | 15 => 6 | 16 => 52 | 17 => 49 | 18 => 10 | 19 => 7
  | 20 => 51 | 21 => 50 | 22 => 9 | 23 => 8 | 24 => 47 | 25 => 42 | 26 => 17 | 27 => 12 | 28 => 46 | 29 => 43
  | 30 => 16 | 31 => 13 | 32 => 45 | 33 => 44 | 34 => 15 | 35 => 14 | 36 => 41 | 37 => 38 | 38 => 21 | 39 => 18
  | 40 => 40 | 41 => 39 | 42 => 20 | 43 => 19 | 44 => 37 | 45 => 34 | 46 => 25 | 47 => 22 | 48 => 36 | 49 => 35
  | 50 => 24 | 51 => 23 | 52 => 33 | 53 => 30 | 54 => 29 | 55 => 26 | 56 => 32 | 57 => 31 | 58 => 28 | _ => 27

def cic0ToStab2Equiv : Fin 60 ≃ Fin 60 where
  toFun := cic0ToStab2Arr
  invFun := stab2ToCic0Arr
  left_inv := fun i => by fin_cases i <;> rfl
  right_inv := fun i => by fin_cases i <;> rfl

theorem cic0_stab2_vertices_exact_bridge (i : Fin 60) (k : Fin 15) :
    pauli2Expectation (rhoStab2 (cic0ToStab2Equiv i)) k =
      (FarkasMagicCert.stab2VertexCIC0 i k : ℝ) := by
  rw [rhoStab2_pauli2Expectation]
  have h : ∀ a : Fin 60, ∀ b : Fin 15,
      stab2Vertex (cic0ToStab2Equiv a) b = FarkasMagicCert.stab2VertexCIC0 a b := by
    decide
  exact_mod_cast h i k

theorem cic0_cs_target_exact_bridge (k : Fin 15) :
    pauli2Expectation rhoCS k = (FarkasMagicCert.csPauliScaled k : ℝ) / 2 := by
  rw [rhoCS_pauli2Expectation]
  have h : ∀ b : Fin 15, csDualInt b = FarkasMagicCert.csPauliScaled b := by decide
  rw [h k]

theorem cic0_exact_quad_bloch_bridge :
    (∀ k : Fin 3,
      blochH k =
        ((FarkasMagicCert.ketHExact k).a + (FarkasMagicCert.ketHExact k).b * Real.sqrt 2) / 2) ∧
    (∀ k : Fin 3,
      blochT k =
        ((FarkasMagicCert.ketTExact k).a + (FarkasMagicCert.ketTExact k).b * Real.sqrt 3) / 3) ∧
    (∀ i : Fin 6, ∀ k : Fin 3,
      stabVertex1 i k = (FarkasMagicCert.stab1Vertices i k : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have hinv2 : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
      have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      field_simp
      linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h0 : FarkasMagicCert.ketHExact 0 = ⟨0, 1⟩ := rfl
    have h1 : FarkasMagicCert.ketHExact 1 = ⟨0, 0⟩ := rfl
    have h2 : FarkasMagicCert.ketHExact 2 = ⟨0, 1⟩ := rfl
    fin_cases k
    · change blochH 0 = ((FarkasMagicCert.ketHExact 0).a + (FarkasMagicCert.ketHExact 0).b * Real.sqrt 2) / 2
      rw [h0]; simp [blochH, hinv2]
    · change blochH 1 = ((FarkasMagicCert.ketHExact 1).a + (FarkasMagicCert.ketHExact 1).b * Real.sqrt 2) / 2
      rw [h1]; simp [blochH]
    · change blochH 2 = ((FarkasMagicCert.ketHExact 2).a + (FarkasMagicCert.ketHExact 2).b * Real.sqrt 2) / 2
      rw [h2]; simp [blochH, hinv2]
  · intro k
    have hinv3 : 1 / Real.sqrt 3 = Real.sqrt 3 / 3 := by
      have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      field_simp
      linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have h0 : FarkasMagicCert.ketTExact 0 = ⟨0, 1⟩ := rfl
    have h1 : FarkasMagicCert.ketTExact 1 = ⟨0, 1⟩ := rfl
    have h2 : FarkasMagicCert.ketTExact 2 = ⟨0, 1⟩ := rfl
    fin_cases k
    · change blochT 0 = ((FarkasMagicCert.ketTExact 0).a + (FarkasMagicCert.ketTExact 0).b * Real.sqrt 3) / 3
      rw [h0]; simp [blochT, hinv3]
    · change blochT 1 = ((FarkasMagicCert.ketTExact 1).a + (FarkasMagicCert.ketTExact 1).b * Real.sqrt 3) / 3
      rw [h1]; simp [blochT, hinv3]
    · change blochT 2 = ((FarkasMagicCert.ketTExact 2).a + (FarkasMagicCert.ketTExact 2).b * Real.sqrt 3) / 3
      rw [h2]; simp [blochT, hinv3]
  · intro i k
    fin_cases i <;> fin_cases k <;>
      first
      | (change (1 : ℝ) = ((1 : Int) : ℝ); norm_num)
      | (change (-1 : ℝ) = ((-1 : Int) : ℝ); norm_num)
      | (change (0 : ℝ) = ((0 : Int) : ℝ); norm_num)

private theorem real_exp_convex_two {u v t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (t * u + (1 - t) * v) ≤ t * Real.exp u + (1 - t) * Real.exp v := by
  set m : ℝ := t * u + (1 - t) * v
  have h1 : 1 + (u - m) ≤ Real.exp (u - m) := by linarith [Real.add_one_le_exp (u - m)]
  have h2 : 1 + (v - m) ≤ Real.exp (v - m) := by linarith [Real.add_one_le_exp (v - m)]
  have hcomb : 1 ≤ t * Real.exp (u - m) + (1 - t) * Real.exp (v - m) := by
    have ha := mul_le_mul_of_nonneg_left h1 ht0
    have hb := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - t)
    have hlin : t * (1 + (u - m)) + (1 - t) * (1 + (v - m)) = 1 := by
      simp only [m]; ring
    linarith
  have hm_pos : 0 < Real.exp m := Real.exp_pos m
  have hmul := mul_le_mul_of_nonneg_right hcomb (le_of_lt hm_pos)
  rw [one_mul, add_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add,
      sub_add_cancel, sub_add_cancel] at hmul
  exact hmul

private theorem hoeffding_cgf_bernoulli {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : ℝ) :
    p * Real.exp ((1 - p) * h) + (1 - p) * Real.exp (-p * h) ≤ Real.exp (h ^ 2 / 8) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp [Real.one_le_exp (by positivity : (0 : ℝ) ≤ h ^ 2 / 8)]
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt1
  · simp [Real.one_le_exp (by positivity : (0 : ℝ) ≤ h ^ 2 / 8)]
  have hden_pos : ∀ x : ℝ, 0 < 1 - p + p * Real.exp x := fun x => by
    have h1 : 0 < 1 - p := by linarith
    have h2 : 0 < p * Real.exp x := mul_pos hp_pos (Real.exp_pos x)
    linarith
  let g : ℝ → ℝ := fun x => x ^ 2 / 8 - Real.log (1 - p + p * Real.exp x) + p * x
  let g' : ℝ → ℝ := fun x => x / 4 - (p * Real.exp x) / (1 - p + p * Real.exp x) + p
  let g'' : ℝ → ℝ := fun x =>
    1 / 4 - (1 - p) * (p * Real.exp x) / (1 - p + p * Real.exp x) ^ 2
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 8) (x / 4) x := by
      have := (hasDerivAt_pow 2 x).div_const 8
      convert this using 1
      ring
    have h2 : HasDerivAt (fun t : ℝ => 1 - p + p * Real.exp t) (p * Real.exp x) x := by
      have := (hasDerivAt_const x (1 - p)).add ((Real.hasDerivAt_exp x).const_mul p)
      convert this using 1
      ring
    have h3 : HasDerivAt (fun t : ℝ => Real.log (1 - p + p * Real.exp t))
        ((p * Real.exp x) / (1 - p + p * Real.exp x)) x :=
      h2.log (ne_of_gt (hden_pos x))
    have h4 : HasDerivAt (fun t : ℝ => p * t) p x := by
      simpa using (hasDerivAt_id' x).const_mul p
    exact (h1.sub h3).add h4
  have hg'_deriv : ∀ x : ℝ, HasDerivAt g' (g'' x) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => t / 4) (1 / 4) x := by
      simpa using (hasDerivAt_id' x).div_const 4
    have hnum : HasDerivAt (fun t : ℝ => p * Real.exp t) (p * Real.exp x) x :=
      (Real.hasDerivAt_exp x).const_mul p
    have hden : HasDerivAt (fun t : ℝ => 1 - p + p * Real.exp t) (p * Real.exp x) x := by
      have := (hasDerivAt_const x (1 - p)).add ((Real.hasDerivAt_exp x).const_mul p)
      convert this using 1
      ring
    have hq : HasDerivAt (fun t : ℝ => (p * Real.exp t) / (1 - p + p * Real.exp t))
        ((1 - p) * (p * Real.exp x) / (1 - p + p * Real.exp x) ^ 2) x := by
      have hdiv := hnum.div hden (ne_of_gt (hden_pos x))
      convert hdiv using 1
      ring
    have htot := (h1.sub hq).add (hasDerivAt_const x p)
    convert htot using 1
    ring
  have hg''_nn : ∀ x : ℝ, 0 ≤ g'' x := fun x => by
    dsimp only [g'']
    set q : ℝ := (p * Real.exp x) / (1 - p + p * Real.exp x)
    have hd_ne : 1 - p + p * Real.exp x ≠ 0 := ne_of_gt (hden_pos x)
    have hsq : 1 / 4 - (1 - p) * (p * Real.exp x) / (1 - p + p * Real.exp x) ^ 2 =
        (q - 1 / 2) ^ 2 := by
      dsimp only [q]
      field_simp [hd_ne]
      ring
    rw [hsq]
    exact sq_nonneg _
  have hg'_mono : Monotone g' :=
    monotone_of_deriv_nonneg (fun x => (hg'_deriv x).differentiableAt)
      (fun x => by rw [(hg'_deriv x).deriv]; exact hg''_nn x)
  have hg'_zero : g' 0 = 0 := by
    dsimp only [g']
    simp
  have hg_zero : g 0 = 0 := by
    dsimp only [g]
    simp
  have hg_diff : Differentiable ℝ g := fun x => (hg_deriv x).differentiableAt
  have hg_nn : 0 ≤ g h := by
    rcases le_total 0 h with h0 | h0
    · have hmono : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) hg_diff.continuous.continuousOn
          hg_diff.differentiableOn fun x hx => by
            rw [(hg_deriv x).deriv]
            have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
            rw [← hg'_zero]
            exact hg'_mono hx0
      rw [← hg_zero]
      exact hmono (Set.mem_Ici.mpr le_rfl) h0 h0
    · have hanti : AntitoneOn g (Set.Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic 0) hg_diff.continuous.continuousOn
          hg_diff.differentiableOn fun x hx => by
            rw [(hg_deriv x).deriv]
            have hx0 : x ≤ 0 := le_of_lt (by simpa [interior_Iic] using hx)
            rw [← hg'_zero]
            exact hg'_mono hx0
      rw [← hg_zero]
      exact hanti h0 (Set.mem_Iic.mpr le_rfl) h0
  have hlog_le : Real.log (1 - p + p * Real.exp h) ≤ p * h + h ^ 2 / 8 := by
    dsimp only [g] at hg_nn; linarith
  have hexp_le := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log (hden_pos h)] at hexp_le
  have hmul := mul_le_mul_of_nonneg_right hexp_le (le_of_lt (Real.exp_pos (-p * h)))
  rw [add_mul, mul_assoc p, ← Real.exp_add, ← Real.exp_add] at hmul
  have he1 : h + -p * h = (1 - p) * h := by ring
  have he2 : p * h + h ^ 2 / 8 + -p * h = h ^ 2 / 8 := by ring
  rw [he1, he2, add_comm] at hmul
  exact hmul

theorem finite_hoeffding_mgf {Ω : Type*} [Fintype Ω]
    (prob : Ω → ℝ) (hprob_nn : ∀ ω, 0 ≤ prob ω) (hprob_sum : ∑ ω, prob ω = 1)
    (Y : Ω → ℝ) (M : ℝ) (hM : 0 < M) (hY : ∀ ω, |Y ω| ≤ M) (s : ℝ) :
    ∑ ω, prob ω * Real.exp (s * (Y ω - ∑ x, prob x * Y x)) ≤ Real.exp (s ^ 2 * M ^ 2 / 2) := by
  set μ : ℝ := ∑ x, prob x * Y x
  have h2M_pos : 0 < 2 * M := by linarith
  have hpt : ∀ ω : Ω, Real.exp (s * Y ω) ≤
      ((M + Y ω) / (2 * M)) * Real.exp (s * M) + ((M - Y ω) / (2 * M)) * Real.exp (-s * M) := fun ω => by
    have ⟨hlo, hhi⟩ := abs_le.mp (hY ω)
    set t : ℝ := (M + Y ω) / (2 * M)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt h2M_pos)
    have ht1 : t ≤ 1 := (div_le_one h2M_pos).mpr (by linarith)
    have h1mt : 1 - t = (M - Y ω) / (2 * M) := by
      dsimp only [t]; field_simp [ne_of_gt h2M_pos]; ring
    have hlin : t * (s * M) + (1 - t) * (-s * M) = s * Y ω := by
      rw [h1mt]; dsimp only [t]; field_simp [ne_of_gt h2M_pos]; ring
    have hconv := real_exp_convex_two (u := s * M) (v := -s * M) ht0 ht1
    rw [hlin, h1mt] at hconv
    exact hconv
  have hsum_le : ∑ ω, prob ω * Real.exp (s * Y ω) ≤
      ((M + μ) / (2 * M)) * Real.exp (s * M) + ((M - μ) / (2 * M)) * Real.exp (-s * M) := by
    calc ∑ ω, prob ω * Real.exp (s * Y ω)
        ≤ ∑ ω, prob ω * (((M + Y ω) / (2 * M)) * Real.exp (s * M) +
            ((M - Y ω) / (2 * M)) * Real.exp (-s * M)) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (hprob_nn ω)
      _ = (∑ ω, prob ω * ((M + Y ω) / (2 * M))) * Real.exp (s * M) +
          (∑ ω, prob ω * ((M - Y ω) / (2 * M))) * Real.exp (-s * M) := by
          simp_rw [mul_add, ← mul_assoc]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      _ = ((M + μ) / (2 * M)) * Real.exp (s * M) + ((M - μ) / (2 * M)) * Real.exp (-s * M) := by
          have ha : ∑ ω, prob ω * ((M + Y ω) / (2 * M)) = (M + μ) / (2 * M) := by
            have : ∀ ω, prob ω * ((M + Y ω) / (2 * M)) = (prob ω * M + prob ω * Y ω) / (2 * M) :=
              fun ω => by ring
            simp_rw [this, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, hprob_sum, one_mul]
            rfl
          have hb : ∑ ω, prob ω * ((M - Y ω) / (2 * M)) = (M - μ) / (2 * M) := by
            have : ∀ ω, prob ω * ((M - Y ω) / (2 * M)) = (prob ω * M - prob ω * Y ω) / (2 * M) :=
              fun ω => by ring
            simp_rw [this, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, hprob_sum, one_mul]
            rfl
          rw [ha, hb]
  have hμ_abs : |μ| ≤ M := by
    calc |∑ x, prob x * Y x|
        ≤ ∑ x, |prob x * Y x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x, prob x * |Y x| := Finset.sum_congr rfl fun x _ => by
            rw [abs_mul, abs_of_nonneg (hprob_nn x)]
      _ ≤ ∑ x, prob x * M := Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (hY x) (hprob_nn x)
      _ = M := by rw [← Finset.sum_mul, hprob_sum, one_mul]
  have ⟨hμ_lo, hμ_hi⟩ := abs_le.mp hμ_abs
  set p : ℝ := (M + μ) / (2 * M)
  have hp0 : 0 ≤ p := div_nonneg (by linarith) (le_of_lt h2M_pos)
  have hp1 : p ≤ 1 := (div_le_one h2M_pos).mpr (by linarith)
  have h1mp : 1 - p = (M - μ) / (2 * M) := by
    dsimp only [p]; field_simp [ne_of_gt h2M_pos]; ring
  have hber := hoeffding_cgf_bernoulli hp0 hp1 (2 * s * M)
  have hshift : ∑ ω, prob ω * Real.exp (s * (Y ω - μ)) =
      (∑ ω, prob ω * Real.exp (s * Y ω)) * Real.exp (-s * μ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [hshift]
  calc (∑ ω, prob ω * Real.exp (s * Y ω)) * Real.exp (-s * μ)
      ≤ (((M + μ) / (2 * M)) * Real.exp (s * M) +
          ((M - μ) / (2 * M)) * Real.exp (-s * M)) * Real.exp (-s * μ) :=
        mul_le_mul_of_nonneg_right hsum_le (le_of_lt (Real.exp_pos _))
    _ = p * Real.exp ((1 - p) * (2 * s * M)) + (1 - p) * Real.exp (-p * (2 * s * M)) := by
        rw [add_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, ← h1mp]
        have he1 : s * M + -s * μ = (1 - p) * (2 * s * M) := by
          rw [h1mp]; field_simp [ne_of_gt h2M_pos]; ring
        have he2 : -s * M + -s * μ = -p * (2 * s * M) := by
          dsimp only [p]; field_simp [ne_of_gt h2M_pos]; ring
        rw [he1, he2]
    _ ≤ Real.exp ((2 * s * M) ^ 2 / 8) := hber
    _ = Real.exp (s ^ 2 * M ^ 2 / 2) := by congr 1; ring

def prodProb {Ω : Type*} {N : ℕ} (prob : Ω → ℝ) (ωs : Fin N → Ω) : ℝ :=
  ∏ k : Fin N, prob (ωs k)

private theorem prodProb_nonneg {Ω : Type*} {N : ℕ} (prob : Ω → ℝ)
    (hnn : ∀ x, 0 ≤ prob x) (ωs : Fin N → Ω) : 0 ≤ prodProb prob ωs :=
  Finset.prod_nonneg fun k _ => hnn (ωs k)

private theorem sum_prod_pi {Ω : Type*} [Fintype Ω] (N : ℕ) (f : Ω → ℝ) :
    (∑ ωs : Fin N → Ω, ∏ k : Fin N, f (ωs k)) = (∑ x : Ω, f x) ^ N := by
  have h := (Fintype.prod_sum (fun (_ : Fin N) (x : Ω) => f x)).symm
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

theorem finite_hoeffding_upper_tail {Ω : Type*} [Fintype Ω]
    (prob : Ω → ℝ) (hprob_nn : ∀ ω, 0 ≤ prob ω) (hprob_sum : ∑ ω, prob ω = 1)
    (Y : Ω → ℝ) (M ε : ℝ) (hM : 0 < M) (hε : 0 < ε) (hY : ∀ ω, |Y ω| ≤ M)
    (N : ℕ) (hN : 0 < N) :
    (∑ ωs : Fin N → Ω,
      if (∑ k : Fin N, Y (ωs k)) / (N : ℝ) - (∑ x, prob x * Y x) ≥ ε then prodProb prob ωs else 0) ≤
    Real.exp (-(N : ℝ) * ε ^ 2 / (2 * M ^ 2)) := by
  set μ : ℝ := ∑ x, prob x * Y x
  set s : ℝ := ε / M ^ 2
  have hs_pos : 0 < s := div_pos hε (sq_pos_of_pos hM)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmarkov :
      (∑ ωs : Fin N → Ω, if (∑ k : Fin N, Y (ωs k)) / (N : ℝ) - μ ≥ ε then prodProb prob ωs else 0) ≤
      Real.exp (-s * (N : ℝ) * ε) *
        ∑ ωs : Fin N → Ω, prodProb prob ωs * Real.exp (s * ∑ k : Fin N, (Y (ωs k) - μ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ωs _ => ?_
    have hp_nn : 0 ≤ prodProb prob ωs := prodProb_nonneg prob hprob_nn ωs
    split_ifs with hge
    · have hsum_ge : (N : ℝ) * ε ≤ ∑ k : Fin N, (Y (ωs k) - μ) := by
        have h1 : ε + μ ≤ (∑ k : Fin N, Y (ωs k)) / (N : ℝ) := by linarith
        have h2 := (le_div_iff₀ hN_pos).mp h1
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith
      have hexp_ge : 1 ≤ Real.exp (-s * (N : ℝ) * ε) * Real.exp (s * ∑ k : Fin N, (Y (ωs k) - μ)) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        have := mul_le_mul_of_nonneg_left hsum_ge (le_of_lt hs_pos)
        linarith
      have hmul := mul_le_mul_of_nonneg_left hexp_ge hp_nn
      linarith
    · positivity
  have hmgf_prod :
      (∑ ωs : Fin N → Ω, prodProb prob ωs * Real.exp (s * ∑ k : Fin N, (Y (ωs k) - μ))) =
      (∑ x : Ω, prob x * Real.exp (s * (Y x - μ))) ^ N := by
    rw [← sum_prod_pi N]
    refine Finset.sum_congr rfl fun ωs _ => ?_
    unfold prodProb
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  have hmgf1 : ∑ x : Ω, prob x * Real.exp (s * (Y x - μ)) ≤ Real.exp (s ^ 2 * M ^ 2 / 2) :=
    finite_hoeffding_mgf prob hprob_nn hprob_sum Y M hM hY s
  have hmgf1_nn : 0 ≤ ∑ x : Ω, prob x * Real.exp (s * (Y x - μ)) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hprob_nn x) (le_of_lt (Real.exp_pos _))
  have hpow_le : (∑ x : Ω, prob x * Real.exp (s * (Y x - μ))) ^ N ≤
      Real.exp ((N : ℝ) * (s ^ 2 * M ^ 2 / 2)) := by
    have hexp_pow : ∀ n : ℕ, (Real.exp (s ^ 2 * M ^ 2 / 2)) ^ n =
        Real.exp ((n : ℝ) * (s ^ 2 * M ^ 2 / 2)) := fun n => by
      induction n with
      | zero => simp
      | succ k ih =>
          rw [pow_succ, ih, ← Real.exp_add]
          congr 1; push_cast; ring
    rw [← hexp_pow N]
    exact pow_le_pow_left₀ hmgf1_nn hmgf1 N
  calc (∑ ωs : Fin N → Ω, if (∑ k : Fin N, Y (ωs k)) / (N : ℝ) - μ ≥ ε then prodProb prob ωs else 0)
      ≤ Real.exp (-s * (N : ℝ) * ε) * Real.exp ((N : ℝ) * (s ^ 2 * M ^ 2 / 2)) :=
        le_trans hmarkov (by
          rw [hmgf_prod]
          exact mul_le_mul_of_nonneg_left hpow_le (le_of_lt (Real.exp_pos _)))
    _ = Real.exp (-s * (N : ℝ) * ε + (N : ℝ) * (s ^ 2 * M ^ 2 / 2)) := (Real.exp_add _ _).symm
    _ = Real.exp (-(N : ℝ) * ε ^ 2 / (2 * M ^ 2)) := by
        congr 1
        dsimp only [s]
        field_simp [ne_of_gt hM]
        ring

theorem finite_hoeffding_two_sided {Ω : Type*} [Fintype Ω]
    (prob : Ω → ℝ) (hprob_nn : ∀ ω, 0 ≤ prob ω) (hprob_sum : ∑ ω, prob ω = 1)
    (Y : Ω → ℝ) (M ε : ℝ) (hM : 0 < M) (hε : 0 < ε) (hY : ∀ ω, |Y ω| ≤ M)
    (N : ℕ) (hN : 0 < N) :
    (∑ ωs : Fin N → Ω,
      if |(∑ k : Fin N, Y (ωs k)) / (N : ℝ) - (∑ x, prob x * Y x)| ≥ ε then prodProb prob ωs else 0) ≤
    2 * Real.exp (-(N : ℝ) * ε ^ 2 / (2 * M ^ 2)) := by
  set μ : ℝ := ∑ x, prob x * Y x
  have hup := finite_hoeffding_upper_tail prob hprob_nn hprob_sum Y M ε hM hε hY N hN
  have hlo := finite_hoeffding_upper_tail prob hprob_nn hprob_sum (fun x => -Y x) M ε hM hε
    (fun x => by rw [abs_neg]; exact hY x) N hN
  have hneg_mean : (∑ x, prob x * (-Y x)) = -μ := by
    simp_rw [mul_neg, Finset.sum_neg_distrib]
    rfl
  have hsplit : ∀ ωs : Fin N → Ω,
      (if |(∑ k : Fin N, Y (ωs k)) / (N : ℝ) - μ| ≥ ε then prodProb prob ωs else 0) ≤
      (if (∑ k : Fin N, Y (ωs k)) / (N : ℝ) - μ ≥ ε then prodProb prob ωs else 0) +
      (if (∑ k : Fin N, -Y (ωs k)) / (N : ℝ) - (-μ) ≥ ε then prodProb prob ωs else 0) := fun ωs => by
    have hp_nn : 0 ≤ prodProb prob ωs := prodProb_nonneg prob hprob_nn ωs
    have hneg_avg : (∑ k : Fin N, -Y (ωs k)) / (N : ℝ) - (-μ) = -((∑ k : Fin N, Y (ωs k)) / (N : ℝ) - μ) := by
      rw [Finset.sum_neg_distrib]; ring
    rw [hneg_avg]
    by_cases h1 : (∑ k : Fin N, Y (ωs k)) / (N : ℝ) - μ ≥ ε
    · have habs : |(∑ k : Fin N, Y (ωs k)) / (N : ℝ) - μ| ≥ ε := le_trans h1 (le_abs_self _)
      simp only [habs, h1, ↓reduceIte]
      split_ifs <;> linarith
    · by_cases h2 : -((∑ k : Fin N, Y (ωs k)) / (N : ℝ) - μ) ≥ ε
      · have habs : |(∑ k : Fin N, Y (ωs k)) / (N : ℝ) - μ| ≥ ε := le_trans h2 (neg_le_abs _)
        simp only [habs, h1, h2, ↓reduceIte, zero_add, le_refl]
      · have hnot : ¬ |(∑ k : Fin N, Y (ωs k)) / (N : ℝ) - μ| ≥ ε := by
          intro habs
          rcases le_or_gt 0 ((∑ k : Fin N, Y (ωs k)) / (N : ℝ) - μ) with hpos | hneg
          · rw [abs_of_nonneg hpos] at habs; exact h1 habs
          · rw [abs_of_neg hneg] at habs; exact h2 habs
        simp only [hnot, h1, h2, ↓reduceIte, add_zero, le_refl]
  calc (∑ ωs : Fin N → Ω, if |(∑ k : Fin N, Y (ωs k)) / (N : ℝ) - μ| ≥ ε then prodProb prob ωs else 0)
      ≤ ∑ ωs : Fin N → Ω,
          ((if (∑ k : Fin N, Y (ωs k)) / (N : ℝ) - μ ≥ ε then prodProb prob ωs else 0) +
           (if (∑ k : Fin N, -Y (ωs k)) / (N : ℝ) - (-μ) ≥ ε then prodProb prob ωs else 0)) :=
        Finset.sum_le_sum fun ωs _ => hsplit ωs
    _ = (∑ ωs : Fin N → Ω, if (∑ k : Fin N, Y (ωs k)) / (N : ℝ) - μ ≥ ε then prodProb prob ωs else 0) +
        (∑ ωs : Fin N → Ω, if (∑ k : Fin N, -Y (ωs k)) / (N : ℝ) - (-μ) ≥ ε then prodProb prob ωs else 0) :=
        Finset.sum_add_distrib
    _ ≤ Real.exp (-(N : ℝ) * ε ^ 2 / (2 * M ^ 2)) + Real.exp (-(N : ℝ) * ε ^ 2 / (2 * M ^ 2)) := by
        rw [← hneg_mean]
        exact add_le_add hup hlo
    _ = 2 * Real.exp (-(N : ℝ) * ε ^ 2 / (2 * M ^ 2)) := by ring

noncomputable def pwbSamplingProb {Ω : Type*} [Fintype Ω] (q : Ω → ℝ) (ω : Ω) : ℝ :=
  |q ω| / ∑ x, |q x|

noncomputable def pwbEstimator {Ω : Type*} [Fintype Ω] (q f : Ω → ℝ) (ω : Ω) : ℝ :=
  (if 0 ≤ q ω then (∑ x, |q x|) else -(∑ x, |q x|)) * f ω

theorem pwbSamplingProb_nonneg {Ω : Type*} [Fintype Ω] (q : Ω → ℝ) (ω : Ω) :
    0 ≤ pwbSamplingProb q ω :=
  div_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem pwbSamplingProb_sum {Ω : Type*} [Fintype Ω] (q : Ω → ℝ) (hM : 0 < ∑ x, |q x|) :
    ∑ ω, pwbSamplingProb q ω = 1 := by
  unfold pwbSamplingProb
  rw [← Finset.sum_div, div_self (ne_of_gt hM)]

theorem pwbEstimator_unbiased {Ω : Type*} [Fintype Ω] (q f : Ω → ℝ) (hM : 0 < ∑ x, |q x|) :
    ∑ ω, pwbSamplingProb q ω * pwbEstimator q f ω = ∑ ω, q ω * f ω := by
  refine Finset.sum_congr rfl fun ω _ => ?_
  unfold pwbSamplingProb pwbEstimator
  have hM_ne : ∑ x, |q x| ≠ 0 := ne_of_gt hM
  split_ifs with hq
  · rw [abs_of_nonneg hq]; field_simp [hM_ne]
  · rw [abs_of_neg (lt_of_not_ge hq)]; field_simp [hM_ne]

theorem pwbEstimator_bound {Ω : Type*} [Fintype Ω] (q f : Ω → ℝ)
    (hf : ∀ ω, |f ω| ≤ 1) (ω : Ω) :
    |pwbEstimator q f ω| ≤ ∑ x, |q x| := by
  unfold pwbEstimator
  have hM_nn : 0 ≤ ∑ x, |q x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [abs_mul]
  have hsgn : |if 0 ≤ q ω then ∑ x, |q x| else -(∑ x, |q x|)| = ∑ x, |q x| := by
    split_ifs <;> simp [abs_of_nonneg hM_nn]
  rw [hsgn]
  calc (∑ x, |q x|) * |f ω| ≤ (∑ x, |q x|) * 1 := mul_le_mul_of_nonneg_left (hf ω) hM_nn
    _ = ∑ x, |q x| := mul_one _

theorem pwb_quasiprobability_sample_complexity {Ω : Type*} [Fintype Ω]
    (q f : Ω → ℝ) (hM : 0 < ∑ x, |q x|) (hf : ∀ ω, |f ω| ≤ 1)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (N : ℕ) (hN_pos : 0 < N)
    (hN_bound : (2 / ε ^ 2) * (∑ x, |q x|) ^ 2 * Real.log (2 / δ) ≤ (N : ℝ)) :
    (∑ ωs : Fin N → Ω,
      if |(∑ k : Fin N, pwbEstimator q f (ωs k)) / (N : ℝ) - (∑ x, q x * f x)| ≥ ε
      then prodProb (pwbSamplingProb q) ωs else 0) ≤ δ := by
  set M : ℝ := ∑ x, |q x|
  have htail := finite_hoeffding_two_sided (pwbSamplingProb q)
    (pwbSamplingProb_nonneg q) (pwbSamplingProb_sum q hM)
    (pwbEstimator q f) M ε hM hε (pwbEstimator_bound q f hf) N hN_pos
  rw [pwbEstimator_unbiased q f hM] at htail
  have hden_pos : 0 < 2 * M ^ 2 := by positivity
  have hexp_arg : -(N : ℝ) * ε ^ 2 / (2 * M ^ 2) ≤ Real.log (δ / 2) := by
    have hmul := mul_le_mul_of_nonneg_right hN_bound (le_of_lt (div_pos (sq_pos_of_pos hε) hden_pos))
    have hlhs : (2 / ε ^ 2) * M ^ 2 * Real.log (2 / δ) * (ε ^ 2 / (2 * M ^ 2)) = Real.log (2 / δ) := by
      field_simp [ne_of_gt hε, ne_of_gt hM]
    have hrhs : (N : ℝ) * (ε ^ 2 / (2 * M ^ 2)) = (N : ℝ) * ε ^ 2 / (2 * M ^ 2) := by ring
    rw [hlhs, hrhs] at hmul
    have hlog_inv : Real.log (δ / 2) = -Real.log (2 / δ) := by
      rw [Real.log_div (ne_of_gt hδ) (by norm_num), Real.log_div (by norm_num) (ne_of_gt hδ)]
      ring
    have hneg_eq : -(N : ℝ) * ε ^ 2 / (2 * M ^ 2) = -((N : ℝ) * ε ^ 2 / (2 * M ^ 2)) := by ring
    rw [hneg_eq, hlog_inv]
    linarith
  have hexp_le : 2 * Real.exp (-(N : ℝ) * ε ^ 2 / (2 * M ^ 2)) ≤ δ := by
    have h1 := Real.exp_le_exp.mpr hexp_arg
    rw [Real.exp_log (div_pos hδ (by norm_num))] at h1
    linarith
  exact le_trans htail hexp_le

theorem pwb_gross_wigner_sample_complexity (ρ : Mat3) (htr : Matrix.trace ρ = 1)
    (f : Phase3 → ℝ) (hf : ∀ u, |f u| ≤ 1)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (N : ℕ) (hN_pos : 0 < N)
    (hN_bound : (2 / ε ^ 2) * (1 + 2 * wignerNegativity (grossWigner ρ)) ^ 2 * Real.log (2 / δ) ≤ (N : ℝ)) :
    (∑ ωs : Fin N → Phase3,
      if |(∑ k : Fin N, pwbEstimator (grossWigner ρ) f (ωs k)) / (N : ℝ) -
          (∑ u : Phase3, grossWigner ρ u * f u)| ≥ ε
      then prodProb (pwbSamplingProb (grossWigner ρ)) ωs else 0) ≤ δ := by
  have hqp : IsQuasiprob3 (grossWigner ρ) := grossWigner_isQuasiprob ρ htr
  have hL1 : ∑ u : Phase3, |grossWigner ρ u| = 1 + 2 * wignerNegativity (grossWigner ρ) :=
    wignerL1_eq_one_add_two_neg (grossWigner ρ) hqp
  have hM_pos : 0 < ∑ u : Phase3, |grossWigner ρ u| := by
    rw [hL1]; linarith [wignerNegativity_nonneg (grossWigner ρ)]
  rw [← hL1] at hN_bound
  exact pwb_quasiprobability_sample_complexity (grossWigner ρ) f hM_pos hf ε δ hε hδ N hN_pos hN_bound

noncomputable def depolWigner3 (p : ℝ) (w : Phase3 → ℝ) (u : Phase3) : ℝ :=
  (1 - p) * w u + p / 9

theorem wignerNegativity_depol_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (w : Phase3 → ℝ) :
    wignerNegativity (depolWigner3 p w) ≤ (1 - p) * wignerNegativity w := by
  unfold wignerNegativity depolWigner3
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  apply max_le
  · exact mul_nonneg (by linarith) (le_max_left 0 _)
  · have h1 : -((1 - p) * w u + p / 9) ≤ (1 - p) * (-w u) := by linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_left (le_max_right 0 (-w u)) (by linarith))

noncomputable def qutritDepolarize (p : ℝ) (ρ : Mat3) : Mat3 :=
  ((1 - p : ℝ) : ℂ) • ρ + ((p / 3 : ℝ) : ℂ) • (1 : Mat3)

theorem qutritDepolarize_posSemidef_trace (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : Mat3) (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    (qutritDepolarize p ρ).PosSemidef ∧ Matrix.trace (qutritDepolarize p ρ) = 1 := by
  constructor
  · exact (hρ.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hp1))).add
      (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (div_nonneg hp0 (by norm_num))))
  · unfold qutritDepolarize
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr, Matrix.trace_one]
    simp only [Fintype.card_fin, smul_eq_mul]
    push_cast
    ring

theorem grossWigner_qutritDepolarize (p : ℝ) (ρ : Mat3) :
    grossWigner (qutritDepolarize p ρ) = depolWigner3 p (grossWigner ρ) := by
  funext u
  unfold grossWigner qutritDepolarize depolWigner3
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, grossPhasePoint_trace, smul_eq_mul, smul_eq_mul,
    Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.one_re]
  ring

theorem wignerNegativity_qutritDepolarize_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : Mat3) :
    wignerNegativity (grossWigner (qutritDepolarize p ρ)) ≤
        (1 - p) * wignerNegativity (grossWigner ρ) ∧
      wignerNegativity (grossWigner (qutritDepolarize p ρ)) ≤
        wignerNegativity (grossWigner ρ) := by
  rw [grossWigner_qutritDepolarize]
  have h := wignerNegativity_depol_le p hp0 hp1 (grossWigner ρ)
  refine ⟨h, h.trans ?_⟩
  nlinarith [mul_nonneg hp0 (wignerNegativity_nonneg (grossWigner ρ))]

theorem signed_mixture_sample_complexity {m : ℕ} (c : Fin m → ℝ) (hsum : ∑ i, c i = 1)
    (f : Fin m → ℝ) (hf : ∀ i, |f i| ≤ 1)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (N : ℕ) (hN_pos : 0 < N)
    (hN_bound : (2 / ε ^ 2) * (∑ i, |c i|) ^ 2 * Real.log (2 / δ) ≤ (N : ℝ)) :
    (∑ ωs : Fin N → Fin m,
      if |(∑ k : Fin N, pwbEstimator c f (ωs k)) / (N : ℝ) - (∑ i, c i * f i)| ≥ ε
      then prodProb (pwbSamplingProb c) ωs else 0) ≤ δ := by
  have hM_ge : (1 : ℝ) ≤ ∑ i, |c i| := by
    calc (1 : ℝ) = |∑ i, c i| := by rw [hsum, abs_one]
      _ ≤ ∑ i, |c i| := Finset.abs_sum_le_sum_abs _ _
  exact pwb_quasiprobability_sample_complexity c f (by linarith) hf ε δ hε hδ N hN_pos hN_bound

theorem pwb_overhead_exact_benchmarks :
    (1 + 2 * wignerNegativity (grossWigner rhoStrange3)) ^ 2 = (25 / 9 : ℝ) ∧
    (∀ i : Fin 12, (1 + 2 * wignerNegativity (grossWigner (rhoQutritStab i))) ^ 2 = 1) ∧
    (∀ c : Fin 60 → ℝ, rhoCS = ∑ i : Fin 60, (c i : ℂ) • rhoStab2 i →
      (121 / 25 : ℝ) ≤ (∑ i : Fin 60, |c i|) ^ 2) ∧
    (∀ c : Fin 12 → ℝ, rhoStrange3 = ∑ i : Fin 12, (c i : ℂ) • rhoQutritStab i →
      (9 : ℝ) ≤ (∑ i : Fin 12, |c i|) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [grossWigner_strange_negativity]; norm_num
  · intro i; rw [wignerNegativity_qutritStab_eq_zero i]; norm_num
  · intro c hc
    have h := rhoCS_rom_ge_eleven_fifths c hc
    nlinarith
  · intro c hc
    have h := rhoStrange3_rom_ge_three c hc
    nlinarith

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
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.op2_pauli_expansion
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.op2_eq_of_trace_pauli2
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoStab2_posSemidef
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoStab2_trace
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoStab2_pauli2Expectation
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoStab2_injective
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.stab2_complete
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.robustness_of_magic_affine_dual_lower_bound
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoCS_not_in_stab2_polytope
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoCS_rom_ge_eleven_fifths
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoCS_rom_eleven_fifths_attained
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.grossPhasePoint_tomography
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.grossWigner_injective_hermitian
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoQutritStab_posSemidef
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoQutritStab_trace
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.grossWigner_qutritStab_nonneg
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.wignerNegativity_qutritStab_eq_zero
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoQutritStab_injective
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.qutritStab_clifford_orbit_complete
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.inQutritStabPolytope_grossWigner_nonneg
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoStrange3_not_in_qutritStabPolytope
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoStrange3_rom_ge_three
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoStrange3_rom_three_attained
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.pauli2_isHermitian
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.pauli2_sq
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.trace_pauli2
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.trace_pauli2_mul
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.op2_pauli_expansion
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.op2_eq_of_trace_pauli2
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoStab2_isHermitian
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoStab2_idempotent
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoStab2_posSemidef
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoStab2_trace
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoStab2_pauli2Expectation
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.stab2Vertex_injective
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoStab2_injective
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.stab2_complete
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.robustness_of_magic_affine_dual_lower_bound
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.csOptDual_bound_on_stab2
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.csOptDual_on_rhoCS
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoStab2_mem_stab2_polytope
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoCS_rom_ge_eleven_fifths_pauli
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoCS_rom_ge_eleven_fifths
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoCS_not_in_stab2_polytope
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoCS_rom_eleven_fifths_attained
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.grossPhasePoint_mul_trace
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.grossPhasePoint_tomography
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.grossWigner_injective_hermitian
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.grossWigner_zero_eq
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoQutritStab_isHermitian
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoQutritStab_idempotent
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoQutritStab_posSemidef
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoQutritStab_trace
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.grossWigner_clifford_zero_eq
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.grossWigner_any_clifford_stabilizer_nonneg
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.grossWigner_qutritStab_nonneg
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.wignerNegativity_qutritStab_eq_zero
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoQutritStab_injective
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.qutritStab_clifford_orbit_complete
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoQutritStab_mem_polytope
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.grossWigner_qutritStab_linear
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.inQutritStabPolytope_grossWigner_nonneg
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.inQutritStabPolytope_wignerNegativity_zero
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoStrange3_not_in_qutritStabPolytope
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoStrange3_rom_ge_three
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoStrange3_rom_three_attained
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoCS_rom_exact_eleven_fifths
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.gross_discrete_hudson_qutrit_converse
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.gross_discrete_hudson_qutrit_iff
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.gross_discrete_hudson_qutrit_negativity_iff
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.gross_discrete_hudson_qutrit_pure_density_iff
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoCS_rom_exact_eleven_fifths
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.gross_discrete_hudson_qutrit_converse
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.gross_discrete_hudson_qutrit_iff
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.gross_discrete_hudson_qutrit_negativity_iff
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.gross_discrete_hudson_qutrit_pure_density_iff
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.ketZero3_norm
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.ketStrange3_norm
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.rhoStrange3_not_qutritStab
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.cic0_stab2_vertices_exact_bridge
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.cic0_cs_target_exact_bridge
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.cic0_exact_quad_bloch_bridge
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.finite_hoeffding_two_sided
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.pwb_quasiprobability_sample_complexity
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.pwb_gross_wigner_sample_complexity
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.signed_mixture_sample_complexity
assert_no_sorry PhysProof.Quantum.Contextuality.StabilizerPolytope.pwb_overhead_exact_benchmarks
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.cic0_stab2_vertices_exact_bridge
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.cic0_cs_target_exact_bridge
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.cic0_exact_quad_bloch_bridge
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.finite_hoeffding_mgf
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.finite_hoeffding_upper_tail
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.finite_hoeffding_two_sided
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.pwbEstimator_unbiased
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.pwbEstimator_bound
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.pwb_quasiprobability_sample_complexity
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.pwb_gross_wigner_sample_complexity
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.wignerNegativity_depol_le
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.qutritDepolarize_posSemidef_trace
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.grossWigner_qutritDepolarize
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.wignerNegativity_qutritDepolarize_le
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.signed_mixture_sample_complexity
assert_pure_kernel PhysProof.Quantum.Contextuality.StabilizerPolytope.pwb_overhead_exact_benchmarks
