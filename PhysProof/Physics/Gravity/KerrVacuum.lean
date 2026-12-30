import PhysProof.Linter
import PhysProof.Physics.Gravity.ContractedBianchi
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Util.AssertNoSorry

/-! Kerr Vacuum — Exact 4D rotating Kerr solution of the vacuum Einstein equations. -/

noncomputable section

open Set Filter Topology Matrix
open PhysProof.CoordinateCurvature
open scoped ContDiff

namespace PhysProof.Physics.Gravity.KerrVacuum

abbrev Coord4 := Fin 4 → ℝ

def einsteinMatrix (g : Coord4 → Matrix (Fin 4) (Fin 4) ℝ) (x : Coord4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  ricciMatrix g x - (scalarCurvature g x / 2) • g x

def kerrSigma (a r θ : ℝ) : ℝ := r ^ 2 + a ^ 2 * Real.cos θ ^ 2

def kerrDelta (M a r : ℝ) : ℝ := r ^ 2 - 2 * M * r + a ^ 2

def kerrDomain (M a : ℝ) : Set Coord4 :=
  {x | 0 < kerrSigma a (x 1) (x 2) ∧ kerrDelta M a (x 1) ≠ 0 ∧ Real.sin (x 2) ≠ 0}

def kerrMetric (M a : ℝ) (x : Coord4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let θ := x 2
  let Sg := kerrSigma a r θ
  let Δ := kerrDelta M a r
  let s2 := Real.sin θ ^ 2
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => -(1 - 2 * M * r / Sg)
    | 0, 3 => -(2 * M * a * r * s2 / Sg)
    | 3, 0 => -(2 * M * a * r * s2 / Sg)
    | 1, 1 => Sg / Δ
    | 2, 2 => Sg
    | 3, 3 => (r ^ 2 + a ^ 2 + 2 * M * a ^ 2 * r * s2 / Sg) * s2
    | _, _ => 0

def kerrMetricInv (M a : ℝ) (x : Coord4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let θ := x 2
  let Sg := kerrSigma a r θ
  let Δ := kerrDelta M a r
  let s2 := Real.sin θ ^ 2
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => -((r ^ 2 + a ^ 2 + 2 * M * a ^ 2 * r * s2 / Sg) / Δ)
    | 0, 3 => -(2 * M * a * r / (Δ * Sg))
    | 3, 0 => -(2 * M * a * r / (Δ * Sg))
    | 1, 1 => Δ / Sg
    | 2, 2 => Sg⁻¹
    | 3, 3 => (Sg - 2 * M * r) / (Δ * Sg * s2)
    | _, _ => 0

def schwarzschildMetric4D (M : ℝ) (x : Coord4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-(1 - 2 * M / x 1), (1 - 2 * M / x 1)⁻¹, x 1 ^ 2, x 1 ^ 2 * Real.sin (x 2) ^ 2]

def minkowskiDiag : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1, 1, 1, 1]

def IsLorentzianMetricAt (g : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∃ P : Matrix (Fin 4) (Fin 4) ℝ, P.det ≠ 0 ∧ Pᵀ * g * P = minkowskiDiag

def kIdx : Fin 2 → Fin 4 := ![0, 3]

def kerrH (M a : ℝ) (i j : Fin 2) (x : Coord4) : ℝ :=
  kerrMetric M a x (kIdx i) (kIdx j)

def kerrHInv (M a : ℝ) (i j : Fin 2) (x : Coord4) : ℝ :=
  kerrMetricInv M a x (kIdx i) (kIdx j)

private theorem fin4_val_three : ((3 : Fin 4) : ℕ) = 3 := rfl
private theorem fin2_eq_zero (h : 0 < 2) : (⟨0, h⟩ : Fin 2) = 0 := rfl
private theorem fin2_eq_one (h : 1 < 2) : (⟨1, h⟩ : Fin 2) = 1 := rfl
private theorem fin4_eq_zero (h : 0 < 4) : (⟨0, h⟩ : Fin 4) = 0 := rfl
private theorem fin4_eq_one (h : 1 < 4) : (⟨1, h⟩ : Fin 4) = 1 := rfl
private theorem fin4_eq_two (h : 2 < 4) : (⟨2, h⟩ : Fin 4) = 2 := rfl
private theorem fin4_eq_three (h : 3 < 4) : (⟨3, h⟩ : Fin 4) = 3 := rfl

private theorem det_fin4_block03 (A : Matrix (Fin 4) (Fin 4) ℝ)
    (h01 : A 0 1 = 0) (h02 : A 0 2 = 0) (h10 : A 1 0 = 0) (h12 : A 1 2 = 0)
    (h13 : A 1 3 = 0) (h20 : A 2 0 = 0) (h21 : A 2 1 = 0) (h23 : A 2 3 = 0)
    (h31 : A 3 1 = 0) (h32 : A 3 2 = 0) :
    A.det = (A 0 0 * A 3 3 - A 0 3 * A 3 0) * A 1 1 * A 2 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove, h01, h02, h10, h12, h13, h20, h21, h23, h31, h32]
  ring

private theorem det_fin4_perm01 (A : Matrix (Fin 4) (Fin 4) ℝ)
    (h00 : A 0 0 = 0) (h02 : A 0 2 = 0) (h03 : A 0 3 = 0)
    (h11 : A 1 1 = 0) (h12 : A 1 2 = 0) (h13 : A 1 3 = 0)
    (h20 : A 2 0 = 0) (h21 : A 2 1 = 0) (h23 : A 2 3 = 0)
    (h30 : A 3 0 = 0) (h32 : A 3 2 = 0) :
    A.det = -(A 1 0 * A 0 1 * A 2 2 * A 3 3) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove, h00, h02, h03, h11, h12, h13, h20, h21, h23, h30, h32]
  ring

private theorem sin_pow_elim (θ : ℝ) :
    Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 ∧
    Real.sin θ ^ 3 = Real.sin θ * (1 - Real.cos θ ^ 2) ∧
    Real.sin θ ^ 4 = (1 - Real.cos θ ^ 2) ^ 2 ∧
    Real.sin θ ^ 5 = Real.sin θ * (1 - Real.cos θ ^ 2) ^ 2 ∧
    Real.sin θ ^ 6 = (1 - Real.cos θ ^ 2) ^ 3 ∧
    Real.sin θ ^ 8 = (1 - Real.cos θ ^ 2) ^ 4 := by
  have h2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  refine ⟨h2, ?_, ?_, ?_, ?_, ?_⟩
  · calc Real.sin θ ^ 3 = Real.sin θ * Real.sin θ ^ 2 := by ring
      _ = Real.sin θ * (1 - Real.cos θ ^ 2) := by rw [h2]
  · calc Real.sin θ ^ 4 = (Real.sin θ ^ 2) ^ 2 := by ring
      _ = (1 - Real.cos θ ^ 2) ^ 2 := by rw [h2]
  · calc Real.sin θ ^ 5 = Real.sin θ * (Real.sin θ ^ 2) ^ 2 := by ring
      _ = Real.sin θ * (1 - Real.cos θ ^ 2) ^ 2 := by rw [h2]
  · calc Real.sin θ ^ 6 = (Real.sin θ ^ 2) ^ 3 := by ring
      _ = (1 - Real.cos θ ^ 2) ^ 3 := by rw [h2]
  · calc Real.sin θ ^ 8 = (Real.sin θ ^ 2) ^ 4 := by ring
      _ = (1 - Real.cos θ ^ 2) ^ 4 := by rw [h2]

section MetricAlgebra

theorem kerrDomain_isOpen (M a : ℝ) : IsOpen (kerrDomain M a) := by
  have h1 : IsOpen {x : Coord4 | 0 < kerrSigma a (x 1) (x 2)} :=
    isOpen_lt continuous_const
      (((continuous_apply (1 : Fin 4)).pow 2).add
        (continuous_const.mul ((Real.continuous_cos.comp (continuous_apply (2 : Fin 4))).pow 2)))
  have h2 : IsOpen {x : Coord4 | kerrDelta M a (x 1) ≠ 0} :=
    isOpen_ne.preimage
      ((((continuous_apply (1 : Fin 4)).pow 2).sub
        (continuous_const.mul (continuous_apply (1 : Fin 4)))).add continuous_const)
  have h3 : IsOpen {x : Coord4 | Real.sin (x 2) ≠ 0} :=
    isOpen_ne.preimage (Real.continuous_sin.comp (continuous_apply (2 : Fin 4)))
  have heq : kerrDomain M a =
      ({x | 0 < kerrSigma a (x 1) (x 2)} ∩ {x | kerrDelta M a (x 1) ≠ 0}) ∩
        {x | Real.sin (x 2) ≠ 0} := by
    ext x; simp [kerrDomain, and_assoc]
  rw [heq]
  exact (h1.inter h2).inter h3

theorem kerrMetric_symm (M a : ℝ) (x : Coord4) :
    (kerrMetric M a x)ᵀ = kerrMetric M a x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kerrMetric]

theorem kerrH_det (M a : ℝ) {x : Coord4} (hSg : kerrSigma a (x 1) (x 2) ≠ 0) :
    kerrMetric M a x 0 0 * kerrMetric M a x 3 3 - kerrMetric M a x 0 3 ^ 2 =
      -(kerrDelta M a (x 1) * Real.sin (x 2) ^ 2) := by
  obtain ⟨hs2, -, hs4, -, -, -⟩ := sin_pow_elim (x 2)
  simp only [kerrMetric, Matrix.of_apply, Fin.val_zero, fin4_val_three]
  field_simp [hSg]
  unfold kerrSigma kerrDelta
  ring_nf
  simp only [hs2, hs4]
  ring

theorem kerrMetric_det (M a : ℝ) {x : Coord4} (hx : x ∈ kerrDomain M a) :
    (kerrMetric M a x).det = -(kerrSigma a (x 1) (x 2) ^ 2 * Real.sin (x 2) ^ 2) ∧
    (kerrMetric M a x).det ≠ 0 := by
  have hSgpos : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hSg : kerrSigma a (x 1) (x 2) ≠ 0 := hSgpos.ne'
  have hΔ : kerrDelta M a (x 1) ≠ 0 := hx.2.1
  have hs : Real.sin (x 2) ≠ 0 := hx.2.2
  have hdetH := kerrH_det M a hSg
  have hdet : (kerrMetric M a x).det =
      -(kerrSigma a (x 1) (x 2) ^ 2 * Real.sin (x 2) ^ 2) := by
    rw [det_fin4_block03 (kerrMetric M a x) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
    have h30 : kerrMetric M a x 3 0 = kerrMetric M a x 0 3 := rfl
    have h11 : kerrMetric M a x 1 1 = kerrSigma a (x 1) (x 2) / kerrDelta M a (x 1) := rfl
    have h22 : kerrMetric M a x 2 2 = kerrSigma a (x 1) (x 2) := rfl
    rw [h30, h11, h22]
    have hsq : kerrMetric M a x 0 3 * kerrMetric M a x 0 3 = kerrMetric M a x 0 3 ^ 2 := by ring
    rw [hsq, hdetH]
    field_simp [hΔ]
  refine ⟨hdet, ?_⟩
  rw [hdet]
  exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 hSg) (pow_ne_zero 2 hs))

theorem kerrMetric_mul_inv (M a : ℝ) {x : Coord4} (hx : x ∈ kerrDomain M a) :
    kerrMetric M a x * kerrMetricInv M a x = 1 := by
  have hSg : kerrSigma a (x 1) (x 2) ≠ 0 := hx.1.ne'
  have hΔ : kerrDelta M a (x 1) ≠ 0 := hx.2.1
  have hs : Real.sin (x 2) ≠ 0 := hx.2.2
  obtain ⟨hs2, -, hs4, -, -, -⟩ := sin_pow_elim (x 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [fin4_eq_zero, fin4_eq_one, fin4_eq_two, fin4_eq_three, Matrix.mul_apply,
      Matrix.one_apply, Fin.sum_univ_four, kerrMetric, kerrMetricInv, Matrix.of_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, Fin.reduceEq, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add]
  · field_simp [hSg, hΔ]
    unfold kerrSigma kerrDelta
    ring_nf; simp only [hs2]; ring
  · field_simp [hSg, hΔ, hs]; ring
  · field_simp [hSg, hΔ]
  · field_simp [hSg]
  · field_simp [hSg, hΔ]; ring
  · field_simp [hSg, hΔ, hs]
    unfold kerrSigma kerrDelta
    ring_nf; simp only [hs2]; ring

theorem kerrMetric_inv_eq (M a : ℝ) {x : Coord4} (hx : x ∈ kerrDomain M a) :
    (kerrMetric M a x)⁻¹ = kerrMetricInv M a x :=
  Matrix.inv_eq_right_inv (kerrMetric_mul_inv M a hx)

theorem kerrH_mul_inv (M a : ℝ) {x : Coord4} (hx : x ∈ kerrDomain M a) (i j : Fin 2) :
    ∑ k : Fin 2, kerrH M a i k x * kerrHInv M a k j x = if i = j then 1 else 0 := by
  have hmul := congrFun (congrFun (kerrMetric_mul_inv M a hx) (kIdx i)) (kIdx j)
  fin_cases i <;> fin_cases j <;>
    simp only [fin2_eq_zero, fin2_eq_one, Fin.reduceEq, ↓reduceIte, kerrH, kerrHInv, kIdx,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two] at hmul ⊢
  all_goals
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four, kerrMetric, kerrMetricInv,
      kIdx, Fin.reduceEq] using hmul

theorem kerrMetric_zero_spin_eq_schwarzschild (M : ℝ) {x : Coord4} (hr : x 1 ≠ 0) :
    kerrMetric M 0 x = schwarzschildMetric4D M x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [fin4_eq_zero, fin4_eq_one, fin4_eq_two, fin4_eq_three, kerrMetric,
      schwarzschildMetric4D, kerrSigma, kerrDelta, Matrix.of_apply, Matrix.diagonal_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_pow (by norm_num : 2 ≠ 0), zero_mul, mul_zero, add_zero, zero_div, neg_zero]
  · field_simp [hr]
  · by_cases hf : 1 - 2 * M / x 1 = 0
    · have hΔ0 : x 1 ^ 2 - 2 * M * x 1 = 0 := by
        have := congrArg (fun t => x 1 ^ 2 * t) hf
        field_simp [hr] at this
        linear_combination x 1 * this
      rw [hf, hΔ0, div_zero, _root_.inv_zero]
    · have hΔ : x 1 ^ 2 - 2 * M * x 1 ≠ 0 := by
        intro h0
        apply hf
        field_simp [hr]
        apply mul_left_cancel₀ hr
        linarith
      field_simp [hr, hf, hΔ]

private theorem exists_lorentzian_2x2 {α β γ : ℝ} (hdet : α * γ - β ^ 2 < 0) :
    ∃ p00 p01 p10 p11 : ℝ,
      p00 * p11 - p01 * p10 ≠ 0 ∧
      p00 ^ 2 * α + 2 * p00 * p10 * β + p10 ^ 2 * γ = -1 ∧
      p00 * p01 * α + (p00 * p11 + p01 * p10) * β + p10 * p11 * γ = 0 ∧
      p01 ^ 2 * α + 2 * p01 * p11 * β + p11 ^ 2 * γ = 1 := by
  set d : ℝ := -(α * γ - β ^ 2)
  have hd : 0 < d := by linarith
  have hrd : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
  have hsqd : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd.le
  by_cases hγ : 0 < γ
  · have hrγ : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
    have hsqγ : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
    refine ⟨Real.sqrt γ / Real.sqrt d, 0, -(β / (Real.sqrt γ * Real.sqrt d)),
      1 / Real.sqrt γ, ?_, ?_, ?_, ?_⟩
    · have heq : Real.sqrt γ / Real.sqrt d * (1 / Real.sqrt γ) -
          0 * -(β / (Real.sqrt γ * Real.sqrt d)) = 1 / Real.sqrt d := by
        field_simp [hrd.ne', hrγ.ne']; ring
      rw [heq]; exact one_div_ne_zero hrd.ne'
    · have h4γ : Real.sqrt γ ^ 4 = γ ^ 2 := by
        rw [show Real.sqrt γ ^ 4 = (Real.sqrt γ ^ 2) ^ 2 by ring, hsqγ]
      field_simp [hrd.ne', hrγ.ne']
      ring_nf; rw [h4γ, hsqγ, hsqd]; simp only [d]; ring
    · field_simp [hrd.ne', hrγ.ne']
      ring_nf; rw [hsqγ]; ring
    · field_simp [hrγ.ne']
      ring_nf; rw [hsqγ]
  · by_cases hα : α < 0
    · have hna : 0 < -α := by linarith
      have hra : 0 < Real.sqrt (-α) := Real.sqrt_pos.2 hna
      have hsqa : Real.sqrt (-α) ^ 2 = -α := Real.sq_sqrt hna.le
      refine ⟨1 / Real.sqrt (-α), β / (Real.sqrt (-α) * Real.sqrt d), 0,
        Real.sqrt (-α) / Real.sqrt d, ?_, ?_, ?_, ?_⟩
      · have heq : 1 / Real.sqrt (-α) * (Real.sqrt (-α) / Real.sqrt d) -
            β / (Real.sqrt (-α) * Real.sqrt d) * 0 = 1 / Real.sqrt d := by
          field_simp [hrd.ne', hra.ne']; ring
        rw [heq]; exact one_div_ne_zero hrd.ne'
      · field_simp [hra.ne']
        ring_nf; rw [hsqa]; ring
      · field_simp [hrd.ne', hra.ne']
        ring_nf; rw [hsqa]; ring
      · have h4a : Real.sqrt (-α) ^ 4 = (-α) ^ 2 := by
          rw [show Real.sqrt (-α) ^ 4 = (Real.sqrt (-α) ^ 2) ^ 2 by ring, hsqa]
        field_simp [hrd.ne', hra.ne']
        ring_nf; rw [h4a, hsqa, hsqd]; simp only [d]; ring
    · push Not at hγ hα
      by_cases hαp : 0 < α
      · have hra : 0 < Real.sqrt α := Real.sqrt_pos.2 hαp
        have hsqa : Real.sqrt α ^ 2 = α := Real.sq_sqrt hαp.le
        refine ⟨-(β / (Real.sqrt α * Real.sqrt d)), 1 / Real.sqrt α,
          Real.sqrt α / Real.sqrt d, 0, ?_, ?_, ?_, ?_⟩
        · have heq : -(β / (Real.sqrt α * Real.sqrt d)) * 0 -
              1 / Real.sqrt α * (Real.sqrt α / Real.sqrt d) = -(1 / Real.sqrt d) := by
            field_simp [hrd.ne', hra.ne']; ring
          rw [heq]; exact neg_ne_zero.2 (one_div_ne_zero hrd.ne')
        · have h4a : Real.sqrt α ^ 4 = α ^ 2 := by
            rw [show Real.sqrt α ^ 4 = (Real.sqrt α ^ 2) ^ 2 by ring, hsqa]
          field_simp [hrd.ne', hra.ne']
          ring_nf; rw [h4a, hsqa, hsqd]; simp only [d]; ring
        · field_simp [hrd.ne', hra.ne']
          ring_nf; rw [hsqa]; ring
        · field_simp [hra.ne']
          ring_nf; rw [hsqa]
      · have hα0 : α = 0 := le_antisymm (not_lt.1 hαp) hα
        by_cases hγn : γ < 0
        · have hng : 0 < -γ := by linarith
          have hrg : 0 < Real.sqrt (-γ) := Real.sqrt_pos.2 hng
          have hsqg : Real.sqrt (-γ) ^ 2 = -γ := Real.sq_sqrt hng.le
          refine ⟨0, Real.sqrt (-γ) / Real.sqrt d, 1 / Real.sqrt (-γ),
            β / (Real.sqrt (-γ) * Real.sqrt d), ?_, ?_, ?_, ?_⟩
          · have heq : 0 * (β / (Real.sqrt (-γ) * Real.sqrt d)) -
                Real.sqrt (-γ) / Real.sqrt d * (1 / Real.sqrt (-γ)) = -(1 / Real.sqrt d) := by
              field_simp [hrd.ne', hrg.ne']; ring
            rw [heq]; exact neg_ne_zero.2 (one_div_ne_zero hrd.ne')
          · field_simp [hrg.ne']
            ring_nf; rw [hsqg]; ring
          · field_simp [hrd.ne', hrg.ne']
            ring_nf; rw [hsqg]; ring
          · field_simp [hrd.ne', hrg.ne']
            rw [hα0]; ring_nf; rw [hsqg, hsqd]; simp only [d, hα0]; ring
        · have hγ0 : γ = 0 := le_antisymm hγ (not_lt.1 hγn)
          have hβne : β ≠ 0 := by intro h0; rw [hα0, hγ0, h0] at hdet; norm_num at hdet
          by_cases hβp : 0 < β
          · have hr : 0 < Real.sqrt (2 * β) := Real.sqrt_pos.2 (by linarith)
            have hsq : Real.sqrt (2 * β) ^ 2 = 2 * β := Real.sq_sqrt (by linarith)
            refine ⟨1 / Real.sqrt (2 * β), 1 / Real.sqrt (2 * β),
              -(1 / Real.sqrt (2 * β)), 1 / Real.sqrt (2 * β), ?_, ?_, ?_, ?_⟩
            · have heq : 1 / Real.sqrt (2 * β) * (1 / Real.sqrt (2 * β)) -
                  1 / Real.sqrt (2 * β) * -(1 / Real.sqrt (2 * β)) = 1 / β := by
                field_simp [hr.ne', hβp.ne']; rw [hsq]; ring
              rw [heq]; exact one_div_ne_zero hβp.ne'
            · rw [hα0, hγ0]; field_simp [hr.ne']; rw [hsq]; ring
            · rw [hα0, hγ0]; field_simp [hr.ne']; ring
            · rw [hα0, hγ0]; field_simp [hr.ne']; rw [hsq]; ring
          · have hβn : 0 < -β := by
              rcases lt_or_gt_of_ne hβne with h | h
              · linarith
              · exact absurd h hβp
            set nb : ℝ := -β
            have h2nb : 0 < 2 * nb := by linarith
            have hr : 0 < Real.sqrt (2 * nb) := Real.sqrt_pos.2 h2nb
            have hsq : Real.sqrt (2 * nb) ^ 2 = 2 * nb := Real.sq_sqrt h2nb.le
            refine ⟨1 / Real.sqrt (2 * nb), 1 / Real.sqrt (2 * nb),
              1 / Real.sqrt (2 * nb), -(1 / Real.sqrt (2 * nb)), ?_, ?_, ?_, ?_⟩
            · have heq : 1 / Real.sqrt (2 * nb) * -(1 / Real.sqrt (2 * nb)) -
                  1 / Real.sqrt (2 * nb) * (1 / Real.sqrt (2 * nb)) = -(1 / nb) := by
                field_simp [hr.ne', hβn.ne']; rw [hsq]; ring
              rw [heq]; exact neg_ne_zero.2 (one_div_ne_zero hβn.ne')
            · rw [hα0, hγ0]; field_simp [hr.ne']; rw [hsq]; simp only [nb]; ring
            · rw [hα0, hγ0]; field_simp [hr.ne']; ring
            · rw [hα0, hγ0]; field_simp [hr.ne']; rw [hsq]; simp only [nb]; ring

theorem kerrMetric_isLorentzian (M a : ℝ) {x : Coord4} (hx : x ∈ kerrDomain M a) :
    IsLorentzianMetricAt (kerrMetric M a x) := by
  have hSgpos : 0 < kerrSigma a (x 1) (x 2) := hx.1
  have hΔne : kerrDelta M a (x 1) ≠ 0 := hx.2.1
  have hsne : Real.sin (x 2) ≠ 0 := hx.2.2
  have hs2pos : 0 < Real.sin (x 2) ^ 2 := sq_pos_of_ne_zero hsne
  have hdetH := kerrH_det M a hSgpos.ne'
  rcases lt_or_gt_of_ne hΔne with hΔneg | hΔpos
  · have hnΔ : 0 < -kerrDelta M a (x 1) := by linarith
    have hdet2 : 0 < kerrMetric M a x 0 0 * kerrMetric M a x 3 3 - kerrMetric M a x 0 3 ^ 2 := by
      rw [hdetH]; nlinarith
    have hg33 : 0 < kerrMetric M a x 3 3 := by
      have hR : 0 < x 1 ^ 2 + a ^ 2 := by
        have hcos : Real.cos (x 2) ^ 2 ≤ 1 := Real.cos_sq_le_one (x 2)
        have hle : kerrSigma a (x 1) (x 2) ≤ x 1 ^ 2 + a ^ 2 := by
          unfold kerrSigma; nlinarith [sq_nonneg a]
        linarith
      have hEq : kerrMetric M a x 3 3 =
          ((x 1 ^ 2 + a ^ 2) ^ 2 - kerrDelta M a (x 1) * a ^ 2 * Real.sin (x 2) ^ 2) *
            Real.sin (x 2) ^ 2 / kerrSigma a (x 1) (x 2) := by
        obtain ⟨hs2, -, -, -, -, -⟩ := sin_pow_elim (x 2)
        simp only [kerrMetric, Matrix.of_apply, fin4_val_three]
        field_simp [hSgpos.ne']
        unfold kerrSigma kerrDelta
        ring_nf
        simp only [hs2]
        ring
      rw [hEq]
      have hnum : 0 < (x 1 ^ 2 + a ^ 2) ^ 2 - kerrDelta M a (x 1) * a ^ 2 * Real.sin (x 2) ^ 2 := by
        have h1 : 0 < (x 1 ^ 2 + a ^ 2) ^ 2 := pow_pos hR 2
        have h2 : 0 ≤ (-kerrDelta M a (x 1)) * a ^ 2 * Real.sin (x 2) ^ 2 := by positivity
        linarith
      exact div_pos (mul_pos hnum hs2pos) hSgpos
    set d2 := kerrMetric M a x 0 0 * kerrMetric M a x 3 3 - kerrMetric M a x 0 3 ^ 2
    set γ := kerrMetric M a x 3 3
    set β := kerrMetric M a x 0 3
    set α := kerrMetric M a x 0 0
    have hrd2 : 0 < Real.sqrt d2 := Real.sqrt_pos.2 hdet2
    have hrγ : 0 < Real.sqrt γ := Real.sqrt_pos.2 hg33
    have hr1 : 0 < Real.sqrt (-kerrDelta M a (x 1) / kerrSigma a (x 1) (x 2)) :=
      Real.sqrt_pos.2 (div_pos hnΔ hSgpos)
    have hr2 : 0 < Real.sqrt (kerrSigma a (x 1) (x 2)) := Real.sqrt_pos.2 hSgpos
    let P : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j =>
      match i.val, j.val with
      | 1, 0 => Real.sqrt (-kerrDelta M a (x 1) / kerrSigma a (x 1) (x 2))
      | 0, 1 => Real.sqrt γ / Real.sqrt d2
      | 3, 1 => -(β / (Real.sqrt γ * Real.sqrt d2))
      | 2, 2 => 1 / Real.sqrt (kerrSigma a (x 1) (x 2))
      | 3, 3 => 1 / Real.sqrt γ
      | _, _ => 0
    refine ⟨P, ?_, ?_⟩
    · have hdetP : P.det = -(Real.sqrt (-kerrDelta M a (x 1) / kerrSigma a (x 1) (x 2)) *
          (Real.sqrt γ / Real.sqrt d2) * (1 / Real.sqrt (kerrSigma a (x 1) (x 2))) *
          (1 / Real.sqrt γ)) :=
        det_fin4_perm01 P rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rw [hdetP]
      refine neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero hr1.ne' ?_) ?_) ?_)
      · exact div_ne_zero hrγ.ne' hrd2.ne'
      · exact one_div_ne_zero hr2.ne'
      · exact one_div_ne_zero hrγ.ne'
    · have hsq1 : Real.sqrt (-kerrDelta M a (x 1) / kerrSigma a (x 1) (x 2)) ^ 2 =
          -kerrDelta M a (x 1) / kerrSigma a (x 1) (x 2) :=
        Real.sq_sqrt (div_nonneg hnΔ.le hSgpos.le)
      have hsq2 : Real.sqrt (kerrSigma a (x 1) (x 2)) ^ 2 = kerrSigma a (x 1) (x 2) :=
        Real.sq_sqrt hSgpos.le
      have hsqγ : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hg33.le
      have hsqd : Real.sqrt d2 ^ 2 = d2 := Real.sq_sqrt hdet2.le
      have h00 : kerrMetric M a x 0 0 = α := rfl
      have h03 : kerrMetric M a x 0 3 = β := rfl
      have h30 : kerrMetric M a x 3 0 = β := rfl
      have h33 : kerrMetric M a x 3 3 = γ := rfl
      have h11 : kerrMetric M a x 1 1 = kerrSigma a (x 1) (x 2) / kerrDelta M a (x 1) := rfl
      have h22 : kerrMetric M a x 2 2 = kerrSigma a (x 1) (x 2) := rfl
      have hm1 : Real.sqrt (-kerrDelta M a (x 1) / kerrSigma a (x 1) (x 2)) *
          (kerrSigma a (x 1) (x 2) / kerrDelta M a (x 1)) *
          Real.sqrt (-kerrDelta M a (x 1) / kerrSigma a (x 1) (x 2)) = -1 := by
        calc Real.sqrt (-kerrDelta M a (x 1) / kerrSigma a (x 1) (x 2)) *
              (kerrSigma a (x 1) (x 2) / kerrDelta M a (x 1)) *
              Real.sqrt (-kerrDelta M a (x 1) / kerrSigma a (x 1) (x 2))
            = Real.sqrt (-kerrDelta M a (x 1) / kerrSigma a (x 1) (x 2)) ^ 2 *
                (kerrSigma a (x 1) (x 2) / kerrDelta M a (x 1)) := by ring
          _ = -1 := by rw [hsq1]; field_simp [hSgpos.ne', hΔne]
      have hm2 : (1 / Real.sqrt (kerrSigma a (x 1) (x 2))) * kerrSigma a (x 1) (x 2) *
          (1 / Real.sqrt (kerrSigma a (x 1) (x 2))) = 1 := by
        calc (1 / Real.sqrt (kerrSigma a (x 1) (x 2))) * kerrSigma a (x 1) (x 2) *
              (1 / Real.sqrt (kerrSigma a (x 1) (x 2)))
            = kerrSigma a (x 1) (x 2) / Real.sqrt (kerrSigma a (x 1) (x 2)) ^ 2 := by ring
          _ = 1 := by rw [hsq2]; field_simp [hSgpos.ne']
      have hmγ : (1 / Real.sqrt γ) * γ * (1 / Real.sqrt γ) = 1 := by
        calc (1 / Real.sqrt γ) * γ * (1 / Real.sqrt γ) = γ / Real.sqrt γ ^ 2 := by ring
          _ = 1 := by rw [hsqγ]; field_simp [hg33.ne']
      have hm11 : (Real.sqrt γ / Real.sqrt d2 * α +
            -(β / (Real.sqrt γ * Real.sqrt d2)) * β) * (Real.sqrt γ / Real.sqrt d2) +
          (Real.sqrt γ / Real.sqrt d2 * β +
            -(β / (Real.sqrt γ * Real.sqrt d2)) * γ) * -(β / (Real.sqrt γ * Real.sqrt d2)) =
          1 := by
        field_simp [hrγ.ne', hrd2.ne']; rw [hsqγ, hsqd]; simp only [d2]; ring
      have hm13 : (Real.sqrt γ / Real.sqrt d2 * β +
          -(β / (Real.sqrt γ * Real.sqrt d2)) * γ) * (1 / Real.sqrt γ) = 0 := by
        field_simp [hrγ.ne', hrd2.ne']; rw [hsqγ]; ring
      have hm31 : 1 / Real.sqrt γ * β * (Real.sqrt γ / Real.sqrt d2) +
          1 / Real.sqrt γ * γ * -(β / (Real.sqrt γ * Real.sqrt d2)) = 0 := by
        field_simp [hrγ.ne', hrd2.ne']; rw [hsqγ]; ring
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [fin4_eq_zero, fin4_eq_one, fin4_eq_two, fin4_eq_three, Matrix.mul_apply,
          Matrix.transpose_apply, Fin.sum_univ_four, P, minkowskiDiag, Matrix.diagonal_apply,
          Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, Fin.reduceEq,
          ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          mul_zero, zero_mul, add_zero, zero_add]
      all_goals try (rw [h11]; exact hm1)
      all_goals try (rw [h22]; exact hm2)
      all_goals try (rw [h33]; exact hmγ)
      all_goals try (rw [h00, h03, h30, h33]; exact hm11)
      all_goals try (rw [h03, h33]; exact hm13)
      all_goals try (rw [h30, h33]; exact hm31)
      all_goals simp [kerrMetric]
  · have hdet2 : kerrMetric M a x 0 0 * kerrMetric M a x 3 3 - kerrMetric M a x 0 3 ^ 2 < 0 := by
      rw [hdetH]; nlinarith
    obtain ⟨p00, p01, p10, p11, hpdet, hp00, hp01, hp11⟩ := exists_lorentzian_2x2 hdet2
    have hr1 : 0 < Real.sqrt (kerrDelta M a (x 1) / kerrSigma a (x 1) (x 2)) :=
      Real.sqrt_pos.2 (div_pos hΔpos hSgpos)
    have hr2 : 0 < Real.sqrt (kerrSigma a (x 1) (x 2)) := Real.sqrt_pos.2 hSgpos
    let P : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j =>
      match i.val, j.val with
      | 0, 0 => p00
      | 0, 3 => p01
      | 3, 0 => p10
      | 3, 3 => p11
      | 1, 1 => Real.sqrt (kerrDelta M a (x 1) / kerrSigma a (x 1) (x 2))
      | 2, 2 => 1 / Real.sqrt (kerrSigma a (x 1) (x 2))
      | _, _ => 0
    refine ⟨P, ?_, ?_⟩
    · have hdetP : P.det = (p00 * p11 - p01 * p10) *
          Real.sqrt (kerrDelta M a (x 1) / kerrSigma a (x 1) (x 2)) *
          (1 / Real.sqrt (kerrSigma a (x 1) (x 2))) :=
        det_fin4_block03 P rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rw [hdetP]
      exact mul_ne_zero (mul_ne_zero hpdet hr1.ne') (one_div_ne_zero hr2.ne')
    · have hsq1 : Real.sqrt (kerrDelta M a (x 1) / kerrSigma a (x 1) (x 2)) ^ 2 =
          kerrDelta M a (x 1) / kerrSigma a (x 1) (x 2) :=
        Real.sq_sqrt (div_nonneg hΔpos.le hSgpos.le)
      have hsq2 : Real.sqrt (kerrSigma a (x 1) (x 2)) ^ 2 = kerrSigma a (x 1) (x 2) :=
        Real.sq_sqrt hSgpos.le
      have h30 : kerrMetric M a x 3 0 = kerrMetric M a x 0 3 := rfl
      have h11 : kerrMetric M a x 1 1 = kerrSigma a (x 1) (x 2) / kerrDelta M a (x 1) := rfl
      have h22 : kerrMetric M a x 2 2 = kerrSigma a (x 1) (x 2) := rfl
      have hm1 : Real.sqrt (kerrDelta M a (x 1) / kerrSigma a (x 1) (x 2)) *
          (kerrSigma a (x 1) (x 2) / kerrDelta M a (x 1)) *
          Real.sqrt (kerrDelta M a (x 1) / kerrSigma a (x 1) (x 2)) = 1 := by
        calc Real.sqrt (kerrDelta M a (x 1) / kerrSigma a (x 1) (x 2)) *
              (kerrSigma a (x 1) (x 2) / kerrDelta M a (x 1)) *
              Real.sqrt (kerrDelta M a (x 1) / kerrSigma a (x 1) (x 2))
            = Real.sqrt (kerrDelta M a (x 1) / kerrSigma a (x 1) (x 2)) ^ 2 *
                (kerrSigma a (x 1) (x 2) / kerrDelta M a (x 1)) := by ring
          _ = 1 := by rw [hsq1]; field_simp [hSgpos.ne', hΔne]
      have hm2 : (1 / Real.sqrt (kerrSigma a (x 1) (x 2))) * kerrSigma a (x 1) (x 2) *
          (1 / Real.sqrt (kerrSigma a (x 1) (x 2))) = 1 := by
        calc (1 / Real.sqrt (kerrSigma a (x 1) (x 2))) * kerrSigma a (x 1) (x 2) *
              (1 / Real.sqrt (kerrSigma a (x 1) (x 2)))
            = kerrSigma a (x 1) (x 2) / Real.sqrt (kerrSigma a (x 1) (x 2)) ^ 2 := by ring
          _ = 1 := by rw [hsq2]; field_simp [hSgpos.ne']
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [fin4_eq_zero, fin4_eq_one, fin4_eq_two, fin4_eq_three, Matrix.mul_apply,
          Matrix.transpose_apply, Fin.sum_univ_four, P, minkowskiDiag, Matrix.diagonal_apply,
          Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, Fin.reduceEq,
          ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          mul_zero, zero_mul, add_zero, zero_add]
      all_goals try (rw [h30]; linarith [hp00, hp01, hp11])
      all_goals try (rw [h11]; exact hm1)
      all_goals try (rw [h22]; exact hm2)
      all_goals simp [kerrMetric]

end MetricAlgebra

section CalculusToolkit

def d12 (a1 a2 : ℝ) : Coord4 →L[ℝ] ℝ :=
  a1 • (ContinuousLinearMap.proj (1 : Fin 4) : Coord4 →L[ℝ] ℝ) +
    a2 • (ContinuousLinearMap.proj (2 : Fin 4) : Coord4 →L[ℝ] ℝ)

private theorem d12_apply (a1 a2 : ℝ) (e : Fin 4) :
    d12 a1 a2 (Pi.single e 1) = if e = 1 then a1 else if e = 2 then a2 else 0 := by
  fin_cases e <;> simp [d12]

private theorem pd_of_d12 {f : Coord4 → ℝ} {a1 a2 : ℝ} {x : Coord4}
    (hf : HasFDerivAt f (d12 a1 a2) x) (e : Fin 4) :
    pd e f x = if e = 1 then a1 else if e = 2 then a2 else 0 := by
  rw [pd, hf.fderiv, d12_apply]

private theorem d12_const (k : ℝ) (x : Coord4) :
    HasFDerivAt (fun _ : Coord4 => k) (d12 0 0) x := by
  have heq : (0 : Coord4 →L[ℝ] ℝ) = d12 0 0 := by ext v; simp [d12]
  rw [← heq]
  exact hasFDerivAt_const k x

private theorem d12_r (x : Coord4) :
    HasFDerivAt (fun y : Coord4 => y 1) (d12 1 0) x := by
  have heq : (ContinuousLinearMap.proj (1 : Fin 4) : Coord4 →L[ℝ] ℝ) = d12 1 0 := by
    ext v; simp [d12]
  rw [← heq]
  exact (ContinuousLinearMap.proj (1 : Fin 4) : Coord4 →L[ℝ] ℝ).hasFDerivAt

private theorem d12_sin (x : Coord4) :
    HasFDerivAt (fun y : Coord4 => Real.sin (y 2)) (d12 0 (Real.cos (x 2))) x := by
  have h1 := (Real.hasDerivAt_sin (x 2)).hasFDerivAt
  have h2 := (ContinuousLinearMap.proj (2 : Fin 4) : Coord4 →L[ℝ] ℝ).hasFDerivAt (x := x)
  have hc := h1.comp x h2
  have heq : (ContinuousLinearMap.toSpanSingleton ℝ (Real.cos (x 2))).comp
      (ContinuousLinearMap.proj (2 : Fin 4) : Coord4 →L[ℝ] ℝ) = d12 0 (Real.cos (x 2)) := by
    ext v; simp [d12]; ring
  rw [heq] at hc
  exact hc

private theorem d12_cos (x : Coord4) :
    HasFDerivAt (fun y : Coord4 => Real.cos (y 2)) (d12 0 (-Real.sin (x 2))) x := by
  have h1 := (Real.hasDerivAt_cos (x 2)).hasFDerivAt
  have h2 := (ContinuousLinearMap.proj (2 : Fin 4) : Coord4 →L[ℝ] ℝ).hasFDerivAt (x := x)
  have hc := h1.comp x h2
  have heq : (ContinuousLinearMap.toSpanSingleton ℝ (-Real.sin (x 2))).comp
      (ContinuousLinearMap.proj (2 : Fin 4) : Coord4 →L[ℝ] ℝ) = d12 0 (-Real.sin (x 2)) := by
    ext v; simp [d12]; ring
  rw [heq] at hc
  exact hc

private theorem d12_add {f g : Coord4 → ℝ} {f1 f2 g1 g2 : ℝ} {x : Coord4}
    (hf : HasFDerivAt f (d12 f1 f2) x) (hg : HasFDerivAt g (d12 g1 g2) x) :
    HasFDerivAt (fun y => f y + g y) (d12 (f1 + g1) (f2 + g2)) x := by
  have hc := hf.add hg
  have heq : d12 f1 f2 + d12 g1 g2 = d12 (f1 + g1) (f2 + g2) := by ext v; simp [d12]; ring
  rw [heq] at hc
  exact hc

private theorem d12_sub {f g : Coord4 → ℝ} {f1 f2 g1 g2 : ℝ} {x : Coord4}
    (hf : HasFDerivAt f (d12 f1 f2) x) (hg : HasFDerivAt g (d12 g1 g2) x) :
    HasFDerivAt (fun y => f y - g y) (d12 (f1 - g1) (f2 - g2)) x := by
  have hc := hf.sub hg
  have heq : d12 f1 f2 - d12 g1 g2 = d12 (f1 - g1) (f2 - g2) := by ext v; simp [d12]; ring
  rw [heq] at hc
  exact hc

private theorem d12_neg {f : Coord4 → ℝ} {f1 f2 : ℝ} {x : Coord4}
    (hf : HasFDerivAt f (d12 f1 f2) x) :
    HasFDerivAt (fun y => -f y) (d12 (-f1) (-f2)) x := by
  have hc := hf.neg
  have heq : -d12 f1 f2 = d12 (-f1) (-f2) := by ext v; simp [d12]; ring
  rw [heq] at hc
  exact hc

private theorem d12_const_mul (c : ℝ) {f : Coord4 → ℝ} {f1 f2 : ℝ} {x : Coord4}
    (hf : HasFDerivAt f (d12 f1 f2) x) :
    HasFDerivAt (fun y => c * f y) (d12 (c * f1) (c * f2)) x := by
  have hc := hf.const_mul c
  have heq : c • d12 f1 f2 = d12 (c * f1) (c * f2) := by ext v; simp [d12]; ring
  rw [heq] at hc
  exact hc

private theorem d12_mul {f g : Coord4 → ℝ} {f1 f2 g1 g2 : ℝ} {x : Coord4}
    (hf : HasFDerivAt f (d12 f1 f2) x) (hg : HasFDerivAt g (d12 g1 g2) x) :
    HasFDerivAt (fun y => f y * g y) (d12 (f1 * g x + f x * g1) (f2 * g x + f x * g2)) x := by
  have hc := hf.mul hg
  have heq : f x • d12 g1 g2 + g x • d12 f1 f2 =
      d12 (f1 * g x + f x * g1) (f2 * g x + f x * g2) := by
    ext v; simp [d12]; ring
  rw [heq] at hc
  exact hc

private theorem d12_sq {f : Coord4 → ℝ} {f1 f2 : ℝ} {x : Coord4}
    (hf : HasFDerivAt f (d12 f1 f2) x) :
    HasFDerivAt (fun y => f y ^ 2) (d12 (2 * f x * f1) (2 * f x * f2)) x := by
  have heq : (fun y => f y ^ 2) = fun y => f y * f y := funext fun y => sq (f y)
  rw [heq]
  have hc := d12_mul hf hf
  have h1 : f1 * f x + f x * f1 = 2 * f x * f1 := by ring
  have h2 : f2 * f x + f x * f2 = 2 * f x * f2 := by ring
  rwa [h1, h2] at hc

private theorem d12_inv_of_mul {g h : Coord4 → ℝ} {g1 g2 : ℝ} {x : Coord4}
    (hg : HasFDerivAt g (d12 g1 g2) x) (hg0 : g x ≠ 0)
    (hdef : ∀ y, g y ≠ 0 → h y * g y = 1) :
    HasFDerivAt h (d12 (-(g1 / g x ^ 2)) (-(g2 / g x ^ 2))) x := by
  have h1 := (hasDerivAt_inv hg0).hasFDerivAt
  have hc := h1.comp x hg
  have heq : (ContinuousLinearMap.toSpanSingleton ℝ (-(g x ^ 2)⁻¹)).comp (d12 g1 g2) =
      d12 (-(g1 / g x ^ 2)) (-(g2 / g x ^ 2)) := by
    ext v; simp [d12]; field_simp [hg0]
  rw [heq] at hc
  have hev : h =ᶠ[𝓝 x] fun y => (g y)⁻¹ := by
    filter_upwards [hg.continuousAt.eventually_ne hg0] with y hy
    exact eq_inv_of_mul_eq_one_left (hdef y hy)
  exact hc.congr_of_eventuallyEq hev

private theorem d12_div_of_mul {f g h : Coord4 → ℝ} {f1 f2 g1 g2 : ℝ} {x : Coord4}
    (hf : HasFDerivAt f (d12 f1 f2) x) (hg : HasFDerivAt g (d12 g1 g2) x) (hg0 : g x ≠ 0)
    (hdef : ∀ y, g y ≠ 0 → h y * g y = f y) :
    HasFDerivAt h
      (d12 ((f1 * g x - f x * g1) / g x ^ 2) ((f2 * g x - f x * g2) / g x ^ 2)) x := by
  have hinv : HasFDerivAt (fun y => (g y)⁻¹) (d12 (-(g1 / g x ^ 2)) (-(g2 / g x ^ 2))) x :=
    d12_inv_of_mul hg hg0 (fun _ hy => inv_mul_cancel₀ hy)
  have hc := d12_mul hf hinv
  have h1 : f1 * (g x)⁻¹ + f x * -(g1 / g x ^ 2) = (f1 * g x - f x * g1) / g x ^ 2 := by
    field_simp [hg0]; ring
  have h2 : f2 * (g x)⁻¹ + f x * -(g2 / g x ^ 2) = (f2 * g x - f x * g2) / g x ^ 2 := by
    field_simp [hg0]; ring
  rw [h1, h2] at hc
  have hev : h =ᶠ[𝓝 x] fun y => f y * (g y)⁻¹ := by
    filter_upwards [hg.continuousAt.eventually_ne hg0] with y hy
    rw [← div_eq_mul_inv, eq_div_iff hy]
    exact hdef y hy
  exact hc.congr_of_eventuallyEq hev

private theorem d12_congr_deriv {f : Coord4 → ℝ} {a1 a2 b1 b2 : ℝ} {x : Coord4}
    (hf : HasFDerivAt f (d12 a1 a2) x) (h1 : a1 = b1) (h2 : a2 = b2) :
    HasFDerivAt f (d12 b1 b2) x := by
  rwa [h1, h2] at hf

private theorem kerrSigma_d12 (a : ℝ) (x : Coord4) :
    HasFDerivAt (fun y : Coord4 => kerrSigma a (y 1) (y 2))
      (d12 (2 * x 1) (-(2 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)))) x := by
  have hr2 := d12_sq (d12_r x)
  have hc2 := d12_const_mul (a ^ 2) (d12_sq (d12_cos x))
  exact d12_congr_deriv (d12_add hr2 hc2) (by ring) (by ring)

private theorem kerrDelta_d12 (M a : ℝ) (x : Coord4) :
    HasFDerivAt (fun y : Coord4 => kerrDelta M a (y 1)) (d12 (2 * (x 1 - M)) 0) x := by
  have h1 := d12_sub (d12_sq (d12_r x)) (d12_const_mul (2 * M) (d12_r x))
  have h2 := d12_add h1 (d12_const (a ^ 2) x)
  exact d12_congr_deriv h2 (by ring) (by ring)

private theorem sinSq_d12 (x : Coord4) :
    HasFDerivAt (fun y : Coord4 => Real.sin (y 2) ^ 2)
      (d12 0 (2 * Real.sin (x 2) * Real.cos (x 2))) x :=
  d12_congr_deriv (d12_sq (d12_sin x)) (by ring) (by ring)

private theorem kerr_g00_d12 (M a : ℝ) {x : Coord4} (hSg : kerrSigma a (x 1) (x 2) ≠ 0) :
    HasFDerivAt (fun y => kerrMetric M a y 0 0)
      (d12 (2 * M * (a ^ 2 * Real.cos (x 2) ^ 2 - x 1 ^ 2) / kerrSigma a (x 1) (x 2) ^ 2)
        (4 * M * a ^ 2 * x 1 * Real.sin (x 2) * Real.cos (x 2) /
          kerrSigma a (x 1) (x 2) ^ 2)) x := by
  have hnum := d12_const_mul (2 * M) (d12_r x)
  have hfrac := d12_div_of_mul hnum (kerrSigma_d12 a x) hSg (fun _ hy => div_mul_cancel₀ _ hy)
  have hall := d12_neg (d12_sub (d12_const 1 x) hfrac)
  refine d12_congr_deriv hall ?_ ?_
  · unfold kerrSigma; field_simp [hSg]; ring
  · unfold kerrSigma; field_simp [hSg]; ring

private theorem kerr_g03_d12 (M a : ℝ) {x : Coord4} (hSg : kerrSigma a (x 1) (x 2) ≠ 0) :
    HasFDerivAt (fun y => kerrMetric M a y 0 3)
      (d12 (2 * M * a * Real.sin (x 2) ^ 2 * (x 1 ^ 2 - a ^ 2 * Real.cos (x 2) ^ 2) /
          kerrSigma a (x 1) (x 2) ^ 2)
        (-(4 * M * a * x 1 * Real.sin (x 2) * Real.cos (x 2) * (x 1 ^ 2 + a ^ 2) /
          kerrSigma a (x 1) (x 2) ^ 2))) x := by
  have hnum := d12_mul (d12_const_mul (2 * M * a) (d12_r x)) (sinSq_d12 x)
  have hall := d12_neg
    (d12_div_of_mul hnum (kerrSigma_d12 a x) hSg (fun _ hy => div_mul_cancel₀ _ hy))
  obtain ⟨-, hs3, -, -, -, -⟩ := sin_pow_elim (x 2)
  refine d12_congr_deriv hall ?_ ?_
  · unfold kerrSigma; field_simp [hSg]; ring
  · unfold kerrSigma; field_simp [hSg]; ring_nf; rw [hs3]; ring

private theorem kerr_g11_d12 (M a : ℝ) {x : Coord4} (hΔ : kerrDelta M a (x 1) ≠ 0) :
    HasFDerivAt (fun y => kerrMetric M a y 1 1)
      (d12 ((2 * x 1 * kerrDelta M a (x 1) - 2 * (x 1 - M) * kerrSigma a (x 1) (x 2)) /
          kerrDelta M a (x 1) ^ 2)
        (-(2 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2) / kerrDelta M a (x 1)))) x := by
  have hall := d12_div_of_mul (kerrSigma_d12 a x) (kerrDelta_d12 M a x) hΔ
    (fun _ hy => div_mul_cancel₀ _ hy)
  refine d12_congr_deriv hall ?_ ?_
  · field_simp [hΔ]
  · field_simp [hΔ]; ring

private theorem kerr_g22_d12 (M a : ℝ) (x : Coord4) :
    HasFDerivAt (fun y => kerrMetric M a y 2 2)
      (d12 (2 * x 1) (-(2 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)))) x :=
  kerrSigma_d12 a x

private theorem kerr_g33_d12 (M a : ℝ) {x : Coord4} (hSg : kerrSigma a (x 1) (x 2) ≠ 0) :
    HasFDerivAt (fun y => kerrMetric M a y 3 3)
      (d12 ((2 * x 1 * kerrSigma a (x 1) (x 2) ^ 2 +
            2 * M * a ^ 2 * Real.sin (x 2) ^ 2 * (a ^ 2 * Real.cos (x 2) ^ 2 - x 1 ^ 2)) *
          Real.sin (x 2) ^ 2 / kerrSigma a (x 1) (x 2) ^ 2)
        (2 * Real.sin (x 2) * Real.cos (x 2) *
          ((x 1 ^ 2 + a ^ 2) * kerrSigma a (x 1) (x 2) ^ 2 +
            2 * M * a ^ 2 * x 1 * Real.sin (x 2) ^ 2 *
              (2 * kerrSigma a (x 1) (x 2) + a ^ 2 * Real.sin (x 2) ^ 2)) /
          kerrSigma a (x 1) (x 2) ^ 2)) x := by
  have hR := d12_add (d12_sq (d12_r x)) (d12_const (a ^ 2) x)
  have hnum := d12_mul (d12_const_mul (2 * M * a ^ 2) (d12_r x)) (sinSq_d12 x)
  have hfrac := d12_div_of_mul hnum (kerrSigma_d12 a x) hSg (fun _ hy => div_mul_cancel₀ _ hy)
  have hall := d12_mul (d12_add hR hfrac) (sinSq_d12 x)
  refine d12_congr_deriv hall ?_ ?_
  · field_simp [hSg]; unfold kerrSigma; ring
  · field_simp [hSg]; unfold kerrSigma; ring

end CalculusToolkit

section ChristoffelStructure

def kerrQ1 (M a r θ : ℝ) (i j : Fin 2) : ℝ :=
  let R := r ^ 2 + a ^ 2
  let Sg := kerrSigma a r θ
  let μ := r ^ 2 - a ^ 2 * Real.cos θ ^ 2
  let s2 := Real.sin θ ^ 2
  match i.val, j.val with
  | 0, 0 => 2 * M * R * μ
  | 0, 1 => -(2 * M * a * s2 * (R * μ + 2 * r ^ 2 * Sg))
  | 1, 0 => 2 * M * a * μ
  | 1, 1 => 2 * (r - M) * Sg ^ 2 - 2 * M * R * μ
  | _, _ => 0

def kerrQ2 (M a r θ : ℝ) (i j : Fin 2) : ℝ :=
  let Sg := kerrSigma a r θ
  let c := Real.cos θ
  let s2 := Real.sin θ ^ 2
  match i.val, j.val with
  | 0, 0 => -(4 * M * a ^ 2 * r * c * s2)
  | 0, 1 => 4 * M * a ^ 3 * r * c * s2 ^ 2
  | 1, 0 => -(4 * M * a * r * c)
  | 1, 1 => 2 * c * Sg ^ 2 + 4 * M * a ^ 2 * r * c * s2
  | _, _ => 0

def kerrDP1 (M a : ℝ) (i j : Fin 2) (x : Coord4) : ℝ :=
  kerrQ1 M a (x 1) (x 2) i j / kerrSigma a (x 1) (x 2) ^ 2

def kerrSP2 (M a : ℝ) (i j : Fin 2) (x : Coord4) : ℝ :=
  kerrQ2 M a (x 1) (x 2) i j / kerrSigma a (x 1) (x 2) ^ 2

def kerrChristoffel (M a : ℝ) (p q w : Fin 4) (x : Coord4) : ℝ :=
  let r := x 1
  let θ := x 2
  let Sg := kerrSigma a r θ
  let Δ := kerrDelta M a r
  let s := Real.sin θ
  let c := Real.cos θ
  match p.val, q.val, w.val with
  | 0, 0, 1 | 0, 1, 0 => kerrDP1 M a 0 0 x / (2 * Δ)
  | 0, 3, 1 | 0, 1, 3 => kerrDP1 M a 0 1 x / (2 * Δ)
  | 3, 0, 1 | 3, 1, 0 => kerrDP1 M a 1 0 x / (2 * Δ)
  | 3, 3, 1 | 3, 1, 3 => kerrDP1 M a 1 1 x / (2 * Δ)
  | 0, 0, 2 | 0, 2, 0 => kerrSP2 M a 0 0 x / (2 * s)
  | 0, 3, 2 | 0, 2, 3 => kerrSP2 M a 0 1 x / (2 * s)
  | 3, 0, 2 | 3, 2, 0 => kerrSP2 M a 1 0 x / (2 * s)
  | 3, 3, 2 | 3, 2, 3 => kerrSP2 M a 1 1 x / (2 * s)
  | 1, 0, 0 => -(1 / (2 * Sg)) * (kerrH M a 0 0 x * kerrDP1 M a 0 0 x +
      kerrH M a 0 1 x * kerrDP1 M a 1 0 x)
  | 1, 0, 3 => -(1 / (2 * Sg)) * (kerrH M a 0 0 x * kerrDP1 M a 0 1 x +
      kerrH M a 0 1 x * kerrDP1 M a 1 1 x)
  | 1, 3, 0 => -(1 / (2 * Sg)) * (kerrH M a 1 0 x * kerrDP1 M a 0 0 x +
      kerrH M a 1 1 x * kerrDP1 M a 1 0 x)
  | 1, 3, 3 => -(1 / (2 * Sg)) * (kerrH M a 1 0 x * kerrDP1 M a 0 1 x +
      kerrH M a 1 1 x * kerrDP1 M a 1 1 x)
  | 2, 0, 0 => -(1 / (2 * Sg * s)) * (kerrH M a 0 0 x * kerrSP2 M a 0 0 x +
      kerrH M a 0 1 x * kerrSP2 M a 1 0 x)
  | 2, 0, 3 => -(1 / (2 * Sg * s)) * (kerrH M a 0 0 x * kerrSP2 M a 0 1 x +
      kerrH M a 0 1 x * kerrSP2 M a 1 1 x)
  | 2, 3, 0 => -(1 / (2 * Sg * s)) * (kerrH M a 1 0 x * kerrSP2 M a 0 0 x +
      kerrH M a 1 1 x * kerrSP2 M a 1 0 x)
  | 2, 3, 3 => -(1 / (2 * Sg * s)) * (kerrH M a 1 0 x * kerrSP2 M a 0 1 x +
      kerrH M a 1 1 x * kerrSP2 M a 1 1 x)
  | 1, 1, 1 => r / Sg - (r - M) / Δ
  | 1, 1, 2 | 1, 2, 1 => -(a ^ 2 * s * c / Sg)
  | 1, 2, 2 => -(r * Δ / Sg)
  | 2, 1, 1 => a ^ 2 * s * c / (Δ * Sg)
  | 2, 1, 2 | 2, 2, 1 => r / Sg
  | 2, 2, 2 => -(a ^ 2 * s * c / Sg)
  | _, _, _ => 0

private theorem kerr_HInv_d1H (M a : ℝ) {x : Coord4} (hx : x ∈ kerrDomain M a) (i j : Fin 2) :
    kerrDelta M a (x 1) * ∑ k : Fin 2, kerrHInv M a i k x * pd 1 (kerrH M a k j) x =
      kerrDP1 M a i j x := by
  have hSg : kerrSigma a (x 1) (x 2) ≠ 0 := hx.1.ne'
  have hΔ : kerrDelta M a (x 1) ≠ 0 := hx.2.1
  have hs : Real.sin (x 2) ≠ 0 := hx.2.2
  have hd00 : pd 1 (kerrH M a 0 0) x =
      2 * M * (a ^ 2 * Real.cos (x 2) ^ 2 - x 1 ^ 2) / kerrSigma a (x 1) (x 2) ^ 2 := by
    change pd 1 (fun y => kerrMetric M a y 0 0) x = _
    simpa using pd_of_d12 (kerr_g00_d12 M a hSg) 1
  have hd01 : pd 1 (kerrH M a 0 1) x =
      2 * M * a * Real.sin (x 2) ^ 2 * (x 1 ^ 2 - a ^ 2 * Real.cos (x 2) ^ 2) /
        kerrSigma a (x 1) (x 2) ^ 2 := by
    change pd 1 (fun y => kerrMetric M a y 0 3) x = _
    simpa using pd_of_d12 (kerr_g03_d12 M a hSg) 1
  have hd10 : pd 1 (kerrH M a 1 0) x = pd 1 (kerrH M a 0 1) x := rfl
  have hd11 : pd 1 (kerrH M a 1 1) x =
      (2 * x 1 * kerrSigma a (x 1) (x 2) ^ 2 +
        2 * M * a ^ 2 * Real.sin (x 2) ^ 2 * (a ^ 2 * Real.cos (x 2) ^ 2 - x 1 ^ 2)) *
        Real.sin (x 2) ^ 2 / kerrSigma a (x 1) (x 2) ^ 2 := by
    change pd 1 (fun y => kerrMetric M a y 3 3) x = _
    simpa using pd_of_d12 (kerr_g33_d12 M a hSg) 1
  obtain ⟨hs2, -, -, -, -, -⟩ := sin_pow_elim (x 2)
  fin_cases i <;> fin_cases j <;>
    simp only [fin2_eq_zero, fin2_eq_one, Fin.sum_univ_two, kerrHInv, kIdx,
      Matrix.cons_val_zero, Matrix.cons_val_one, hd10, hd00, hd01, hd11, kerrDP1, kerrQ1,
      kerrMetricInv, Matrix.of_apply, Fin.val_zero, fin4_val_three]
  · field_simp [hSg, hΔ]
    unfold kerrSigma; ring
  · field_simp [hSg, hΔ]
    unfold kerrSigma; ring
  · field_simp [hSg, hΔ, hs]
    unfold kerrSigma; ring
  · field_simp [hSg, hΔ, hs]
    unfold kerrSigma
    ring_nf; simp only [hs2]; ring

private theorem kerr_HInv_d2H (M a : ℝ) {x : Coord4} (hx : x ∈ kerrDomain M a) (i j : Fin 2) :
    Real.sin (x 2) * ∑ k : Fin 2, kerrHInv M a i k x * pd 2 (kerrH M a k j) x =
      kerrSP2 M a i j x := by
  have hSg : kerrSigma a (x 1) (x 2) ≠ 0 := hx.1.ne'
  have hΔ : kerrDelta M a (x 1) ≠ 0 := hx.2.1
  have hs : Real.sin (x 2) ≠ 0 := hx.2.2
  have hd00 : pd 2 (kerrH M a 0 0) x =
      4 * M * a ^ 2 * x 1 * Real.sin (x 2) * Real.cos (x 2) / kerrSigma a (x 1) (x 2) ^ 2 := by
    change pd 2 (fun y => kerrMetric M a y 0 0) x = _
    simpa using pd_of_d12 (kerr_g00_d12 M a hSg) 2
  have hd01 : pd 2 (kerrH M a 0 1) x =
      -(4 * M * a * x 1 * Real.sin (x 2) * Real.cos (x 2) * (x 1 ^ 2 + a ^ 2) /
        kerrSigma a (x 1) (x 2) ^ 2) := by
    change pd 2 (fun y => kerrMetric M a y 0 3) x = _
    simpa using pd_of_d12 (kerr_g03_d12 M a hSg) 2
  have hd10 : pd 2 (kerrH M a 1 0) x = pd 2 (kerrH M a 0 1) x := rfl
  have hd11 : pd 2 (kerrH M a 1 1) x =
      2 * Real.sin (x 2) * Real.cos (x 2) *
        ((x 1 ^ 2 + a ^ 2) * kerrSigma a (x 1) (x 2) ^ 2 +
          2 * M * a ^ 2 * x 1 * Real.sin (x 2) ^ 2 *
            (2 * kerrSigma a (x 1) (x 2) + a ^ 2 * Real.sin (x 2) ^ 2)) /
        kerrSigma a (x 1) (x 2) ^ 2 := by
    change pd 2 (fun y => kerrMetric M a y 3 3) x = _
    simpa using pd_of_d12 (kerr_g33_d12 M a hSg) 2
  obtain ⟨hs2, -, hs4, -, -, -⟩ := sin_pow_elim (x 2)
  fin_cases i <;> fin_cases j <;>
    simp only [fin2_eq_zero, fin2_eq_one, Fin.sum_univ_two, kerrHInv, kIdx,
      Matrix.cons_val_zero, Matrix.cons_val_one, hd10, hd00, hd01, hd11, kerrSP2, kerrQ2,
      kerrMetricInv, Matrix.of_apply, Fin.val_zero, fin4_val_three]
  · field_simp [hSg, hΔ]
    unfold kerrSigma kerrDelta
    ring_nf; simp only [hs2]; ring
  · field_simp [hSg, hΔ]
    unfold kerrSigma kerrDelta
    ring_nf; simp only [hs2, hs4]; ring
  · field_simp [hSg, hΔ, hs]
    unfold kerrSigma kerrDelta
    ring_nf; simp only [hs2]; ring
  · field_simp [hSg, hΔ, hs]
    unfold kerrSigma kerrDelta
    ring_nf; simp only [hs2, hs4]; ring

private theorem kerr_H_mul_DP1 (M a : ℝ) {x : Coord4} (hx : x ∈ kerrDomain M a) (i j : Fin 2) :
    ∑ k : Fin 2, kerrH M a i k x * kerrDP1 M a k j x =
      kerrDelta M a (x 1) * pd 1 (kerrH M a i j) x := by
  have h1 : ∀ k : Fin 2, kerrDP1 M a k j x =
      kerrDelta M a (x 1) * ∑ l : Fin 2, kerrHInv M a k l x * pd 1 (kerrH M a l j) x :=
    fun k => (kerr_HInv_d1H M a hx k j).symm
  simp_rw [h1]
  have hswap : ∑ k : Fin 2, kerrH M a i k x *
      (kerrDelta M a (x 1) * ∑ l : Fin 2, kerrHInv M a k l x * pd 1 (kerrH M a l j) x) =
      kerrDelta M a (x 1) * ∑ l : Fin 2,
        (∑ k : Fin 2, kerrH M a i k x * kerrHInv M a k l x) * pd 1 (kerrH M a l j) x := by
    simp only [Fin.sum_univ_two]; ring
  rw [hswap]
  simp only [kerrH_mul_inv M a hx]
  fin_cases i <;> simp

private theorem kerr_H_mul_SP2 (M a : ℝ) {x : Coord4} (hx : x ∈ kerrDomain M a) (i j : Fin 2) :
    ∑ k : Fin 2, kerrH M a i k x * kerrSP2 M a k j x =
      Real.sin (x 2) * pd 2 (kerrH M a i j) x := by
  have h1 : ∀ k : Fin 2, kerrSP2 M a k j x =
      Real.sin (x 2) * ∑ l : Fin 2, kerrHInv M a k l x * pd 2 (kerrH M a l j) x :=
    fun k => (kerr_HInv_d2H M a hx k j).symm
  simp_rw [h1]
  have hswap : ∑ k : Fin 2, kerrH M a i k x *
      (Real.sin (x 2) * ∑ l : Fin 2, kerrHInv M a k l x * pd 2 (kerrH M a l j) x) =
      Real.sin (x 2) * ∑ l : Fin 2,
        (∑ k : Fin 2, kerrH M a i k x * kerrHInv M a k l x) * pd 2 (kerrH M a l j) x := by
    simp only [Fin.sum_univ_two]; ring
  rw [hswap]
  simp only [kerrH_mul_inv M a hx]
  fin_cases i <;> simp

private theorem kIdx_zero : kIdx 0 = 0 := rfl
private theorem kIdx_one : kIdx 1 = 3 := rfl

theorem christoffel_kerr (M a : ℝ) {x : Coord4} (hx : x ∈ kerrDomain M a) (p q w : Fin 4) :
    christoffel (kerrMetric M a) p q w x = kerrChristoffel M a p q w x := by
  have hSg : kerrSigma a (x 1) (x 2) ≠ 0 := hx.1.ne'
  have hΔ : kerrDelta M a (x 1) ≠ 0 := hx.2.1
  have hs : Real.sin (x 2) ≠ 0 := hx.2.2
  have hpd0 : ∀ i j : Fin 4, pd 0 (fun y => kerrMetric M a y i j) x = 0 := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals try exact pd_const 0 0
    · exact (pd_of_d12 (kerr_g00_d12 M a hSg) 0).trans (by simp)
    · exact (pd_of_d12 (kerr_g03_d12 M a hSg) 0).trans (by simp)
    · exact (pd_of_d12 (kerr_g11_d12 M a hΔ) 0).trans (by simp)
    · exact (pd_of_d12 (kerr_g22_d12 M a x) 0).trans (by simp)
    · change pd 0 (fun y => kerrMetric M a y 0 3) x = 0
      exact (pd_of_d12 (kerr_g03_d12 M a hSg) 0).trans (by simp)
    · exact (pd_of_d12 (kerr_g33_d12 M a hSg) 0).trans (by simp)
  have hpd3 : ∀ i j : Fin 4, pd 3 (fun y => kerrMetric M a y i j) x = 0 := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals try exact pd_const 0 3
    · exact (pd_of_d12 (kerr_g00_d12 M a hSg) 3).trans (by simp)
    · exact (pd_of_d12 (kerr_g03_d12 M a hSg) 3).trans (by simp)
    · exact (pd_of_d12 (kerr_g11_d12 M a hΔ) 3).trans (by simp)
    · exact (pd_of_d12 (kerr_g22_d12 M a x) 3).trans (by simp)
    · change pd 3 (fun y => kerrMetric M a y 0 3) x = 0
      exact (pd_of_d12 (kerr_g03_d12 M a hSg) 3).trans (by simp)
    · exact (pd_of_d12 (kerr_g33_d12 M a hSg) 3).trans (by simp)
  have h01 : ∀ e : Fin 4, pd e (fun y => kerrMetric M a y 0 1) x = 0 := fun e => pd_const 0 e
  have h02 : ∀ e : Fin 4, pd e (fun y => kerrMetric M a y 0 2) x = 0 := fun e => pd_const 0 e
  have h10 : ∀ e : Fin 4, pd e (fun y => kerrMetric M a y 1 0) x = 0 := fun e => pd_const 0 e
  have h12 : ∀ e : Fin 4, pd e (fun y => kerrMetric M a y 1 2) x = 0 := fun e => pd_const 0 e
  have h13 : ∀ e : Fin 4, pd e (fun y => kerrMetric M a y 1 3) x = 0 := fun e => pd_const 0 e
  have h20 : ∀ e : Fin 4, pd e (fun y => kerrMetric M a y 2 0) x = 0 := fun e => pd_const 0 e
  have h21 : ∀ e : Fin 4, pd e (fun y => kerrMetric M a y 2 1) x = 0 := fun e => pd_const 0 e
  have h23 : ∀ e : Fin 4, pd e (fun y => kerrMetric M a y 2 3) x = 0 := fun e => pd_const 0 e
  have h31 : ∀ e : Fin 4, pd e (fun y => kerrMetric M a y 3 1) x = 0 := fun e => pd_const 0 e
  have h32 : ∀ e : Fin 4, pd e (fun y => kerrMetric M a y 3 2) x = 0 := fun e => pd_const 0 e
  have h11_1 : pd 1 (fun y => kerrMetric M a y 1 1) x =
      (2 * x 1 * kerrDelta M a (x 1) - 2 * (x 1 - M) * kerrSigma a (x 1) (x 2)) /
        kerrDelta M a (x 1) ^ 2 := by
    simpa using pd_of_d12 (kerr_g11_d12 M a hΔ) 1
  have h11_2 : pd 2 (fun y => kerrMetric M a y 1 1) x =
      -(2 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2) / kerrDelta M a (x 1)) := by
    simpa using pd_of_d12 (kerr_g11_d12 M a hΔ) 2
  have h22_1 : pd 1 (fun y => kerrMetric M a y 2 2) x = 2 * x 1 := by
    simpa using pd_of_d12 (kerr_g22_d12 M a x) 1
  have h22_2 : pd 2 (fun y => kerrMetric M a y 2 2) x =
      -(2 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)) := by
    simpa using pd_of_d12 (kerr_g22_d12 M a x) 2
  have hDP1 := kerr_HInv_d1H M a hx
  have hSP2 := kerr_HInv_d2H M a hx
  have hHDP1 := kerr_H_mul_DP1 M a hx
  have hHSP2 := kerr_H_mul_SP2 M a hx
  have hsym30 : (fun y => kerrMetric M a y 3 0) = fun y => kerrMetric M a y 0 3 := rfl
  have hH_eq : ∀ i j : Fin 2,
      kerrH M a i j = fun y => kerrMetric M a y (kIdx i) (kIdx j) := fun _ _ => rfl
  have hDP1_exp : ∀ i j : Fin 2, kerrDP1 M a i j x =
      kerrDelta M a (x 1) *
        (kerrMetricInv M a x (kIdx i) 0 * pd 1 (fun y => kerrMetric M a y 0 (kIdx j)) x +
          kerrMetricInv M a x (kIdx i) 3 * pd 1 (fun y => kerrMetric M a y 3 (kIdx j)) x) := by
    intro i j
    have h := (hDP1 i j).symm
    simp only [Fin.sum_univ_two, hH_eq, kerrHInv, kIdx, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h
    exact h
  have hSP2_exp : ∀ i j : Fin 2, kerrSP2 M a i j x =
      Real.sin (x 2) *
        (kerrMetricInv M a x (kIdx i) 0 * pd 2 (fun y => kerrMetric M a y 0 (kIdx j)) x +
          kerrMetricInv M a x (kIdx i) 3 * pd 2 (fun y => kerrMetric M a y 3 (kIdx j)) x) := by
    intro i j
    have h := (hSP2 i j).symm
    simp only [Fin.sum_univ_two, hH_eq, kerrHInv, kIdx, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h
    exact h
  have hHDP1_exp : ∀ i j : Fin 2,
      kerrH M a i 0 x * kerrDP1 M a 0 j x + kerrH M a i 1 x * kerrDP1 M a 1 j x =
      kerrDelta M a (x 1) * pd 1 (fun y => kerrMetric M a y (kIdx i) (kIdx j)) x := by
    intro i j
    have h := hHDP1 i j
    simp only [Fin.sum_univ_two, hH_eq] at h
    exact h
  have hHSP2_exp : ∀ i j : Fin 2,
      kerrH M a i 0 x * kerrSP2 M a 0 j x + kerrH M a i 1 x * kerrSP2 M a 1 j x =
      Real.sin (x 2) * pd 2 (fun y => kerrMetric M a y (kIdx i) (kIdx j)) x := by
    intro i j
    have h := hHSP2 i j
    simp only [Fin.sum_univ_two, hH_eq] at h
    exact h
  unfold christoffel
  rw [kerrMetric_inv_eq M a hx]
  fin_cases p <;> fin_cases q <;> fin_cases w
  all_goals
    simp only [fin4_eq_zero, fin4_eq_one, fin4_eq_two, fin4_eq_three, Fin.sum_univ_four,
      kerrChristoffel, kerrMetricInv, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      fin4_val_three, hpd0, hpd3, h01, h02, h10, h12, h13, h20, h21, h23, h31, h32,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
  · rw [hDP1_exp 0 0]; simp only [kIdx_zero, kerrMetricInv, Matrix.of_apply,
      Fin.val_zero, fin4_val_three, hsym30]; field_simp [hΔ]
  · rw [hSP2_exp 0 0]; simp only [kIdx_zero, kerrMetricInv, Matrix.of_apply,
      Fin.val_zero, fin4_val_three, hsym30]; field_simp [hs]
  · rw [hDP1_exp 0 0]; simp only [kIdx_zero, kerrMetricInv, Matrix.of_apply,
      Fin.val_zero, fin4_val_three, hsym30]; field_simp [hΔ]
  · rw [hDP1_exp 0 1]; simp only [kIdx_zero, kIdx_one, kerrMetricInv,
      Matrix.of_apply, Fin.val_zero, fin4_val_three, hsym30]; field_simp [hΔ]
  · rw [hSP2_exp 0 0]; simp only [kIdx_zero, kerrMetricInv, Matrix.of_apply,
      Fin.val_zero, fin4_val_three, hsym30]; field_simp [hs]
  · rw [hSP2_exp 0 1]; simp only [kIdx_zero, kIdx_one, kerrMetricInv,
      Matrix.of_apply, Fin.val_zero, fin4_val_three, hsym30]; field_simp [hs]
  · rw [hDP1_exp 0 1]; simp only [kIdx_zero, kIdx_one, kerrMetricInv,
      Matrix.of_apply, Fin.val_zero, fin4_val_three, hsym30]; field_simp [hΔ]
  · rw [hSP2_exp 0 1]; simp only [kIdx_zero, kIdx_one, kerrMetricInv,
      Matrix.of_apply, Fin.val_zero, fin4_val_three, hsym30]; field_simp [hs]
  · rw [hHDP1_exp 0 0]; simp only [kIdx_zero]; field_simp [hSg]; ring
  · rw [hHDP1_exp 0 1]; simp only [kIdx_zero, kIdx_one]
    field_simp [hSg]; ring
  · rw [h11_1]; field_simp [hSg, hΔ]; ring
  · rw [h11_2]; field_simp [hSg, hΔ]
  · rw [h11_2]; field_simp [hSg, hΔ]
  · rw [h22_1]; field_simp [hSg]; ring
  · rw [hHDP1_exp 1 0]; simp only [kIdx_zero, kIdx_one, hsym30]
    field_simp [hSg]; ring
  · rw [hHDP1_exp 1 1]; simp only [kIdx_one]; field_simp [hSg]; ring
  · rw [hHSP2_exp 0 0]; simp only [kIdx_zero]; field_simp [hSg, hs]; ring
  · rw [hHSP2_exp 0 1]; simp only [kIdx_zero, kIdx_one]
    field_simp [hSg, hs]; ring
  · rw [h11_2]; field_simp [hSg, hΔ]; ring
  · rw [h22_1]; field_simp [hSg]
  · rw [h22_1]; field_simp [hSg]
  · rw [h22_2]; field_simp [hSg]; ring
  · rw [hHSP2_exp 1 0]; simp only [kIdx_zero, kIdx_one, hsym30]
    field_simp [hSg, hs]; ring
  · rw [hHSP2_exp 1 1]; simp only [kIdx_one]; field_simp [hSg, hs]; ring
  · rw [hDP1_exp 1 0]; simp only [kIdx_zero, kIdx_one, kerrMetricInv,
      Matrix.of_apply, Fin.val_zero, fin4_val_three, hsym30]; field_simp [hΔ]
  · rw [hSP2_exp 1 0]; simp only [kIdx_zero, kIdx_one, kerrMetricInv,
      Matrix.of_apply, Fin.val_zero, fin4_val_three, hsym30]; field_simp [hs]
  · rw [hDP1_exp 1 0]; simp only [kIdx_zero, kIdx_one, kerrMetricInv,
      Matrix.of_apply, Fin.val_zero, fin4_val_three, hsym30]; field_simp [hΔ]
  · rw [hDP1_exp 1 1]; simp only [kIdx_one, kerrMetricInv, Matrix.of_apply,
      Fin.val_zero, fin4_val_three, hsym30]; field_simp [hΔ]
  · rw [hSP2_exp 1 0]; simp only [kIdx_zero, kIdx_one, kerrMetricInv,
      Matrix.of_apply, Fin.val_zero, fin4_val_three, hsym30]; field_simp [hs]
  · rw [hSP2_exp 1 1]; simp only [kIdx_one, kerrMetricInv, Matrix.of_apply,
      Fin.val_zero, fin4_val_three, hsym30]; field_simp [hs]
  · rw [hDP1_exp 1 1]; simp only [kIdx_one, kerrMetricInv, Matrix.of_apply,
      Fin.val_zero, fin4_val_three, hsym30]; field_simp [hΔ]
  · rw [hSP2_exp 1 1]; simp only [kIdx_one, kerrMetricInv, Matrix.of_apply,
      Fin.val_zero, fin4_val_three, hsym30]; field_simp [hs]

end ChristoffelStructure

section VacuumEinsteinProof

private theorem kerrDP1_trace (M a : ℝ) {x : Coord4} (hSg : kerrSigma a (x 1) (x 2) ≠ 0) :
    kerrDP1 M a 0 0 x + kerrDP1 M a 1 1 x = 2 * (x 1 - M) := by
  simp only [kerrDP1, kerrQ1, Fin.val_zero, Fin.val_one]
  field_simp [hSg]
  ring

private theorem kerrSP2_trace (M a : ℝ) {x : Coord4} (hSg : kerrSigma a (x 1) (x 2) ≠ 0) :
    kerrSP2 M a 0 0 x + kerrSP2 M a 1 1 x = 2 * Real.cos (x 2) := by
  simp only [kerrSP2, kerrQ2, Fin.val_zero, Fin.val_one]
  field_simp [hSg]
  ring

private theorem kerr_divP_00 (M a : ℝ) {x : Coord4} (hSg : kerrSigma a (x 1) (x 2) ≠ 0) :
    DifferentiableAt ℝ (kerrDP1 M a 0 0) x ∧
    DifferentiableAt ℝ (kerrSP2 M a 0 0) x ∧
    Real.sin (x 2) * pd 1 (kerrDP1 M a 0 0) x + pd 2 (kerrSP2 M a 0 0) x = 0 := by
  have hR := d12_add (d12_sq (d12_r x)) (d12_const (a ^ 2) x)
  have hμ := d12_sub (d12_sq (d12_r x)) (d12_const_mul (a ^ 2) (d12_sq (d12_cos x)))
  have hnum1 := d12_mul (d12_const_mul (2 * M) hR) hμ
  have hden := d12_sq (kerrSigma_d12 a x)
  have hDP : HasFDerivAt (kerrDP1 M a 0 0) _ x :=
    d12_div_of_mul hnum1 hden (pow_ne_zero 2 hSg) (fun _ hy => div_mul_cancel₀ _ hy)
  have hnum2 := d12_neg (d12_mul (d12_mul (d12_const_mul (4 * M * a ^ 2) (d12_r x)) (d12_cos x))
    (sinSq_d12 x))
  have hSP : HasFDerivAt (kerrSP2 M a 0 0) _ x :=
    d12_div_of_mul hnum2 hden (pow_ne_zero 2 hSg) (fun _ hy => div_mul_cancel₀ _ hy)
  refine ⟨hDP.differentiableAt, hSP.differentiableAt, ?_⟩
  rw [pd_of_d12 hDP 1, pd_of_d12 hSP 2]
  simp only [Fin.reduceEq, ↓reduceIte]
  obtain ⟨-, hs3, -, -, -, -⟩ := sin_pow_elim (x 2)
  field_simp [hSg]
  unfold kerrSigma
  ring_nf; simp only [hs3]; ring

private theorem kerr_divP_01 (M a : ℝ) {x : Coord4} (hSg : kerrSigma a (x 1) (x 2) ≠ 0) :
    DifferentiableAt ℝ (kerrDP1 M a 0 1) x ∧
    DifferentiableAt ℝ (kerrSP2 M a 0 1) x ∧
    Real.sin (x 2) * pd 1 (kerrDP1 M a 0 1) x + pd 2 (kerrSP2 M a 0 1) x = 0 := by
  have hR := d12_add (d12_sq (d12_r x)) (d12_const (a ^ 2) x)
  have hμ := d12_sub (d12_sq (d12_r x)) (d12_const_mul (a ^ 2) (d12_sq (d12_cos x)))
  have hbr := d12_add (d12_mul hR hμ)
    (d12_mul (d12_const_mul 2 (d12_sq (d12_r x))) (kerrSigma_d12 a x))
  have hnum1 := d12_neg (d12_mul (d12_const_mul (2 * M * a) (sinSq_d12 x)) hbr)
  have hden := d12_sq (kerrSigma_d12 a x)
  have hDP : HasFDerivAt (kerrDP1 M a 0 1) _ x :=
    d12_div_of_mul hnum1 hden (pow_ne_zero 2 hSg) (fun _ hy => div_mul_cancel₀ _ hy)
  have hnum2 := d12_mul (d12_mul (d12_const_mul (4 * M * a ^ 3) (d12_r x)) (d12_cos x))
    (d12_sq (sinSq_d12 x))
  have hSP : HasFDerivAt (kerrSP2 M a 0 1) _ x :=
    d12_div_of_mul hnum2 hden (pow_ne_zero 2 hSg) (fun _ hy => div_mul_cancel₀ _ hy)
  refine ⟨hDP.differentiableAt, hSP.differentiableAt, ?_⟩
  rw [pd_of_d12 hDP 1, pd_of_d12 hSP 2]
  simp only [Fin.reduceEq, ↓reduceIte]
  obtain ⟨-, hs3, -, hs5, -, -⟩ := sin_pow_elim (x 2)
  field_simp [hSg]
  unfold kerrSigma
  ring_nf; simp only [hs3, hs5]; ring

private theorem kerr_divP_10 (M a : ℝ) {x : Coord4} (hSg : kerrSigma a (x 1) (x 2) ≠ 0) :
    DifferentiableAt ℝ (kerrDP1 M a 1 0) x ∧
    DifferentiableAt ℝ (kerrSP2 M a 1 0) x ∧
    Real.sin (x 2) * pd 1 (kerrDP1 M a 1 0) x + pd 2 (kerrSP2 M a 1 0) x = 0 := by
  have hμ := d12_sub (d12_sq (d12_r x)) (d12_const_mul (a ^ 2) (d12_sq (d12_cos x)))
  have hnum1 := d12_const_mul (2 * M * a) hμ
  have hden := d12_sq (kerrSigma_d12 a x)
  have hDP : HasFDerivAt (kerrDP1 M a 1 0) _ x :=
    d12_div_of_mul hnum1 hden (pow_ne_zero 2 hSg) (fun _ hy => div_mul_cancel₀ _ hy)
  have hnum2 := d12_neg (d12_mul (d12_const_mul (4 * M * a) (d12_r x)) (d12_cos x))
  have hSP : HasFDerivAt (kerrSP2 M a 1 0) _ x :=
    d12_div_of_mul hnum2 hden (pow_ne_zero 2 hSg) (fun _ hy => div_mul_cancel₀ _ hy)
  refine ⟨hDP.differentiableAt, hSP.differentiableAt, ?_⟩
  rw [pd_of_d12 hDP 1, pd_of_d12 hSP 2]
  simp only [Fin.reduceEq, ↓reduceIte]
  field_simp [hSg]
  unfold kerrSigma
  ring

private theorem kerr_divP_11 (M a : ℝ) {x : Coord4} (hx : x ∈ kerrDomain M a) :
    DifferentiableAt ℝ (kerrDP1 M a 1 1) x ∧
    DifferentiableAt ℝ (kerrSP2 M a 1 1) x ∧
    Real.sin (x 2) * pd 1 (kerrDP1 M a 1 1) x + pd 2 (kerrSP2 M a 1 1) x = 0 := by
  have hSg : kerrSigma a (x 1) (x 2) ≠ 0 := hx.1.ne'
  obtain ⟨hd1, hd2, hdiv00⟩ := kerr_divP_00 M a hSg
  have h1_ev : kerrDP1 M a 1 1 =ᶠ[𝓝 x] fun y => 2 * (y 1 - M) - kerrDP1 M a 0 0 y := by
    filter_upwards [(kerrDomain_isOpen M a).mem_nhds hx] with y hy
    linarith [kerrDP1_trace M a hy.1.ne']
  have h2_ev : kerrSP2 M a 1 1 =ᶠ[𝓝 x] fun y => 2 * Real.cos (y 2) - kerrSP2 M a 0 0 y := by
    filter_upwards [(kerrDomain_isOpen M a).mem_nhds hx] with y hy
    linarith [kerrSP2_trace M a hy.1.ne']
  have hlin1 : HasFDerivAt (fun y : Coord4 => 2 * (y 1 - M)) (d12 2 0) x :=
    d12_congr_deriv (d12_const_mul 2 (d12_sub (d12_r x) (d12_const M x))) (by ring) (by ring)
  have hlin2 : HasFDerivAt (fun y : Coord4 => 2 * Real.cos (y 2)) (d12 0 (-2 * Real.sin (x 2))) x :=
    d12_congr_deriv (d12_const_mul 2 (d12_cos x)) (by ring) (by ring)
  have hd11 : DifferentiableAt ℝ (kerrDP1 M a 1 1) x :=
    (hlin1.differentiableAt.sub hd1).congr_of_eventuallyEq h1_ev
  have hd22 : DifferentiableAt ℝ (kerrSP2 M a 1 1) x :=
    (hlin2.differentiableAt.sub hd2).congr_of_eventuallyEq h2_ev
  have hp1 : pd 1 (kerrDP1 M a 1 1) x = 2 - pd 1 (kerrDP1 M a 0 0) x := by
    rw [pd, h1_ev.fderiv_eq, ← pd, pd_sub hlin1.differentiableAt hd1, pd_of_d12 hlin1 1]
    simp
  have hp2 : pd 2 (kerrSP2 M a 1 1) x = -(2 * Real.sin (x 2)) - pd 2 (kerrSP2 M a 0 0) x := by
    rw [pd, h2_ev.fderiv_eq, ← pd, pd_sub hlin2.differentiableAt hd2, pd_of_d12 hlin2 2]
    simp
  refine ⟨hd11, hd22, ?_⟩
  rw [hp1, hp2]
  linarith

private theorem kerr_divP (M a : ℝ) {x : Coord4} (hx : x ∈ kerrDomain M a) (i j : Fin 2) :
    DifferentiableAt ℝ (kerrDP1 M a i j) x ∧
    DifferentiableAt ℝ (kerrSP2 M a i j) x ∧
    Real.sin (x 2) * pd 1 (kerrDP1 M a i j) x + pd 2 (kerrSP2 M a i j) x = 0 := by
  fin_cases i <;> fin_cases j
  · exact kerr_divP_00 M a hx.1.ne'
  · exact kerr_divP_01 M a hx.1.ne'
  · exact kerr_divP_10 M a hx.1.ne'
  · exact kerr_divP_11 M a hx

private theorem kerrH_diff (M a : ℝ) {x : Coord4}
    (hSg : kerrSigma a (x 1) (x 2) ≠ 0) (i j : Fin 2) :
    DifferentiableAt ℝ (kerrH M a i j) x := by
  fin_cases i <;> fin_cases j
  · exact (kerr_g00_d12 M a hSg).differentiableAt
  · exact (kerr_g03_d12 M a hSg).differentiableAt
  · exact (kerr_g03_d12 M a hSg).differentiableAt
  · exact (kerr_g33_d12 M a hSg).differentiableAt

private theorem kerrChristoffel_indep_03 (M a : ℝ) (x : Coord4) (p q w : Fin 4) :
    pd 0 (kerrChristoffel M a p q w) x = 0 ∧ pd 3 (kerrChristoffel M a p q w) x = 0 := by
  let L03 : Coord4 →L[ℝ] Coord4 :=
    ContinuousLinearMap.pi fun k : Fin 4 =>
      match k.val with
      | 1 => (ContinuousLinearMap.proj (1 : Fin 4) : Coord4 →L[ℝ] ℝ)
      | 2 => (ContinuousLinearMap.proj (2 : Fin 4) : Coord4 →L[ℝ] ℝ)
      | _ => (0 : Coord4 →L[ℝ] ℝ)
  have hproj : HasFDerivAt (fun y : Coord4 => (![0, y 1, y 2, 0] : Coord4)) L03 x := by
    rw [hasFDerivAt_pi]
    intro k; fin_cases k
    · exact hasFDerivAt_const 0 x
    · exact (ContinuousLinearMap.proj (1 : Fin 4) : Coord4 →L[ℝ] ℝ).hasFDerivAt
    · exact (ContinuousLinearMap.proj (2 : Fin 4) : Coord4 →L[ℝ] ℝ).hasFDerivAt
    · exact hasFDerivAt_const 0 x
  have h03 : ∀ {f : Coord4 → ℝ}, (∀ y : Coord4, f y = f ![0, y 1, y 2, 0]) →
      pd 0 f x = 0 ∧ pd 3 f x = 0 := by
    intro f hf
    have hdir : ∀ e : Fin 4, L03 (Pi.single e 1) = 0 → pd e f x = 0 := by
      intro e he
      by_cases hd : DifferentiableAt ℝ f x
      · have hfx : f = f ∘ (fun y : Coord4 => (![0, y 1, y 2, 0] : Coord4)) := funext hf
        have hdx : DifferentiableAt ℝ f ![0, x 1, x 2, 0] := by
          have heq : (fun y : Coord4 => f (y + (x - ![0, x 1, x 2, 0]))) = f := by
            funext y; rw [hf (y + (x - ![0, x 1, x 2, 0])), hf y]
            have h1 : (y + (x - ![0, x 1, x 2, 0])) 1 = y 1 := by
              change y 1 + (x 1 - x 1) = y 1; ring
            have h2 : (y + (x - ![0, x 1, x 2, 0])) 2 = y 2 := by
              change y 2 + (x 2 - x 2) = y 2; ring
            rw [h1, h2]
          have harg : (![0, x 1, x 2, 0] : Coord4) + (x - ![0, x 1, x 2, 0]) = x :=
            add_sub_cancel _ _
          have hsh : DifferentiableAt ℝ (fun y : Coord4 => y + (x - ![0, x 1, x 2, 0]))
              ![0, x 1, x 2, 0] :=
            differentiableAt_id.fun_add (differentiableAt_const (x - ![0, x 1, x 2, 0]))
          have htr : DifferentiableAt ℝ (fun y : Coord4 => f (y + (x - ![0, x 1, x 2, 0])))
              ![0, x 1, x 2, 0] :=
            DifferentiableAt.comp (f := fun y : Coord4 => y + (x - ![0, x 1, x 2, 0]))
              (g := f) ![0, x 1, x 2, 0] (harg.symm ▸ hd) hsh
          rwa [heq] at htr
        have hch := hdx.hasFDerivAt.comp x hproj
        rw [pd, hfx, hch.fderiv]
        simp [he]
      · rw [pd, fderiv_zero_of_not_differentiableAt hd]; simp
    refine ⟨hdir 0 ?_, hdir 3 ?_⟩
    · ext k; fin_cases k <;> simp [L03]
    · ext k; fin_cases k <;> simp [L03]
  exact h03 (fun y => by
    fin_cases p <;> fin_cases q <;> fin_cases w <;>
      simp [kerrChristoffel, kerrDP1, kerrSP2, kerrH, kerrMetric, kerrSigma, kerrDelta])

private theorem ricci_kerr_killing_block (M a : ℝ) {x : Coord4} (hx : x ∈ kerrDomain M a)
    (i j : Fin 2) :
    ricci (kerrMetric M a) (kIdx i) (kIdx j) x = 0 := by
  have hSg : kerrSigma a (x 1) (x 2) ≠ 0 := hx.1.ne'
  have hΔ : kerrDelta M a (x 1) ≠ 0 := hx.2.1
  have hs : Real.sin (x 2) ≠ 0 := hx.2.2
  have hG : ∀ p q w, christoffel (kerrMetric M a) p q w x = kerrChristoffel M a p q w x :=
    christoffel_kerr M a hx
  have hpd : ∀ e p q w, pd e (christoffel (kerrMetric M a) p q w) x =
      pd e (kerrChristoffel M a p q w) x := fun e p q w =>
    pd_congr (kerrDomain_isOpen M a) (fun y hy => christoffel_kerr M a hy p q w) hx e
  have hpd0 : ∀ p q w, pd 0 (kerrChristoffel M a p q w) x = 0 :=
    fun p q w => (kerrChristoffel_indep_03 M a x p q w).1
  have hpd3 : ∀ p q w, pd 3 (kerrChristoffel M a p q w) x = 0 :=
    fun p q w => (kerrChristoffel_indep_03 M a x p q w).2
  have hdp_sum1 : ∀ i' j' : Fin 2,
      pd 1 (fun y => -(1 / (2 * kerrSigma a (y 1) (y 2))) *
        (kerrH M a i' 0 y * kerrDP1 M a 0 j' y + kerrH M a i' 1 y * kerrDP1 M a 1 j' y)) x =
      (2 * x 1 / kerrSigma a (x 1) (x 2)) *
        ((1 / (2 * kerrSigma a (x 1) (x 2))) *
          (kerrH M a i' 0 x * kerrDP1 M a 0 j' x + kerrH M a i' 1 x * kerrDP1 M a 1 j' x)) -
      (1 / (2 * kerrSigma a (x 1) (x 2))) *
        (pd 1 (kerrH M a i' 0) x * kerrDP1 M a 0 j' x +
          pd 1 (kerrH M a i' 1) x * kerrDP1 M a 1 j' x) -
      (1 / (2 * kerrSigma a (x 1) (x 2))) *
        (kerrH M a i' 0 x * pd 1 (kerrDP1 M a 0 j') x +
          kerrH M a i' 1 x * pd 1 (kerrDP1 M a 1 j') x) := by
    intro i' j'
    have hf : HasFDerivAt (fun y : Coord4 => -(1 / (2 * kerrSigma a (y 1) (y 2)))) _ x :=
      d12_neg (d12_div_of_mul (d12_const 1 x) (d12_const_mul 2 (kerrSigma_d12 a x))
        (mul_ne_zero two_ne_zero hSg) (fun _ hy => div_mul_cancel₀ _ hy))
    have hH0 := kerrH_diff M a hSg i' 0
    have hH1 := kerrH_diff M a hSg i' 1
    have hD0 := (kerr_divP M a hx 0 j').1
    have hD1 := (kerr_divP M a hx 1 j').1
    have hS : DifferentiableAt ℝ (fun y => kerrH M a i' 0 y * kerrDP1 M a 0 j' y +
        kerrH M a i' 1 y * kerrDP1 M a 1 j' y) x :=
      (hH0.fun_mul hD0).fun_add (hH1.fun_mul hD1)
    rw [pd_mul hf.differentiableAt hS 1, pd_of_d12 hf 1,
      pd_add (hH0.fun_mul hD0) (hH1.fun_mul hD1) 1, pd_mul hH0 hD0 1, pd_mul hH1 hD1 1]
    simp only [↓reduceIte]
    field_simp [hSg]
    ring
  have hdp_sum2 : ∀ i' j' : Fin 2,
      pd 2 (fun y => -(1 / (2 * kerrSigma a (y 1) (y 2) * Real.sin (y 2))) *
        (kerrH M a i' 0 y * kerrSP2 M a 0 j' y + kerrH M a i' 1 y * kerrSP2 M a 1 j' y)) x =
      ((-(2 * a ^ 2 * Real.sin (x 2) * Real.cos (x 2)) / kerrSigma a (x 1) (x 2) +
          Real.cos (x 2) / Real.sin (x 2)) *
        ((1 / (2 * kerrSigma a (x 1) (x 2) * Real.sin (x 2))) *
          (kerrH M a i' 0 x * kerrSP2 M a 0 j' x + kerrH M a i' 1 x * kerrSP2 M a 1 j' x))) -
      (1 / (2 * kerrSigma a (x 1) (x 2) * Real.sin (x 2))) *
        (pd 2 (kerrH M a i' 0) x * kerrSP2 M a 0 j' x +
          pd 2 (kerrH M a i' 1) x * kerrSP2 M a 1 j' x) -
      (1 / (2 * kerrSigma a (x 1) (x 2) * Real.sin (x 2))) *
        (kerrH M a i' 0 x * pd 2 (kerrSP2 M a 0 j') x +
          kerrH M a i' 1 x * pd 2 (kerrSP2 M a 1 j') x) := by
    intro i' j'
    have hden := d12_mul (d12_const_mul 2 (kerrSigma_d12 a x)) (d12_sin x)
    have hden0 : 2 * kerrSigma a (x 1) (x 2) * Real.sin (x 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hSg) hs
    have hf : HasFDerivAt
        (fun y : Coord4 => -(1 / (2 * kerrSigma a (y 1) (y 2) * Real.sin (y 2)))) _ x :=
      d12_neg (d12_div_of_mul (d12_const 1 x) hden hden0 (fun _ hy => div_mul_cancel₀ _ hy))
    have hH0 := kerrH_diff M a hSg i' 0
    have hH1 := kerrH_diff M a hSg i' 1
    have hP0 := (kerr_divP M a hx 0 j').2.1
    have hP1 := (kerr_divP M a hx 1 j').2.1
    have hS : DifferentiableAt ℝ (fun y => kerrH M a i' 0 y * kerrSP2 M a 0 j' y +
        kerrH M a i' 1 y * kerrSP2 M a 1 j' y) x :=
      (hH0.fun_mul hP0).fun_add (hH1.fun_mul hP1)
    rw [pd_mul hf.differentiableAt hS 2, pd_of_d12 hf 2,
      pd_add (hH0.fun_mul hP0) (hH1.fun_mul hP1) 2, pd_mul hH0 hP0 2, pd_mul hH1 hP1 2]
    simp only [Fin.reduceEq, ↓reduceIte]
    field_simp [hSg, hs]
    ring
  have htr1 := kerrDP1_trace M a hSg
  have htr2 := kerrSP2_trace M a hSg
  have hHDP := kerr_H_mul_DP1 M a hx
  have hHSP := kerr_H_mul_SP2 M a hx
  have hsymH1 : ∀ i' k' : Fin 2, pd 1 (kerrH M a i' k') x = pd 1 (kerrH M a k' i') x := by
    intro i' k'; fin_cases i' <;> fin_cases k' <;> rfl
  have hsymH2 : ∀ i' k' : Fin 2, pd 2 (kerrH M a i' k') x = pd 2 (kerrH M a k' i') x := by
    intro i' k'; fin_cases i' <;> fin_cases k' <;> rfl
  have hsymDP : ∀ i' j' : Fin 2,
      kerrH M a i' 0 x * kerrDP1 M a 0 j' x + kerrH M a i' 1 x * kerrDP1 M a 1 j' x =
      kerrH M a j' 0 x * kerrDP1 M a 0 i' x + kerrH M a j' 1 x * kerrDP1 M a 1 i' x := by
    intro i' j'
    have h1 := hHDP i' j'
    have h2 := hHDP j' i'
    simp only [Fin.sum_univ_two] at h1 h2
    rw [h1, h2, hsymH1]
  have hsymSP : ∀ i' j' : Fin 2,
      kerrH M a i' 0 x * kerrSP2 M a 0 j' x + kerrH M a i' 1 x * kerrSP2 M a 1 j' x =
      kerrH M a j' 0 x * kerrSP2 M a 0 i' x + kerrH M a j' 1 x * kerrSP2 M a 1 i' x := by
    intro i' j'
    have h1 := hHSP i' j'
    have h2 := hHSP j' i'
    simp only [Fin.sum_univ_two] at h1 h2
    rw [h1, h2, hsymH2]
  have htr1' : kerrDP1 M a 1 1 x = 2 * (x 1 - M) - kerrDP1 M a 0 0 x := by linarith [htr1]
  have htr2' : kerrSP2 M a 1 1 x = 2 * Real.cos (x 2) - kerrSP2 M a 0 0 x := by linarith [htr2]
  have hp1_sub : ∀ i' k' : Fin 2, pd 1 (kerrH M a i' k') x =
      (kerrH M a i' 0 x * kerrDP1 M a 0 k' x + kerrH M a i' 1 x * kerrDP1 M a 1 k' x) /
        kerrDelta M a (x 1) := by
    intro i' k'
    rw [eq_div_iff hΔ, mul_comm]
    simpa [Fin.sum_univ_two] using (hHDP i' k').symm
  have hp2_sub : ∀ i' k' : Fin 2, pd 2 (kerrH M a i' k') x =
      (kerrH M a i' 0 x * kerrSP2 M a 0 k' x + kerrH M a i' 1 x * kerrSP2 M a 1 k' x) /
        Real.sin (x 2) := by
    intro i' k'
    rw [eq_div_iff hs, mul_comm]
    simpa [Fin.sum_univ_two] using (hHSP i' k').symm
  have hdiv_sub : ∀ a' b' : Fin 2,
      pd 2 (kerrSP2 M a a' b') x = -(Real.sin (x 2) * pd 1 (kerrDP1 M a a' b') x) := fun a' b' => by
    linarith [(kerr_divP M a hx a' b').2.2]
  have hG1_eq : ∀ i' j' : Fin 2, kerrChristoffel M a 1 (kIdx i') (kIdx j') =
      fun y => -(1 / (2 * kerrSigma a (y 1) (y 2))) *
        (kerrH M a i' 0 y * kerrDP1 M a 0 j' y + kerrH M a i' 1 y * kerrDP1 M a 1 j' y) := by
    intro i' j'; fin_cases i' <;> fin_cases j' <;> rfl
  have hG2_eq : ∀ i' j' : Fin 2, kerrChristoffel M a 2 (kIdx i') (kIdx j') =
      fun y => -(1 / (2 * kerrSigma a (y 1) (y 2) * Real.sin (y 2))) *
        (kerrH M a i' 0 y * kerrSP2 M a 0 j' y + kerrH M a i' 1 y * kerrSP2 M a 1 j' y) := by
    intro i' j'; fin_cases i' <;> fin_cases j' <;> rfl
  have h10_eq : kerrH M a 1 0 x = kerrH M a 0 1 x := rfl
  have hsymDP_zero :
      kerrH M a 0 0 x * kerrDP1 M a 0 1 x +
        kerrH M a 0 1 x * (2 * (x 1 - M) - 2 * kerrDP1 M a 0 0 x) -
        kerrH M a 1 1 x * kerrDP1 M a 1 0 x = 0 := by
    have h := hsymDP 1 0; rw [h10_eq, htr1'] at h; linarith
  have hsymSP_zero :
      kerrH M a 0 0 x * kerrSP2 M a 0 1 x +
        kerrH M a 0 1 x * (2 * Real.cos (x 2) - 2 * kerrSP2 M a 0 0 x) -
        kerrH M a 1 1 x * kerrSP2 M a 1 0 x = 0 := by
    have h := hsymSP 1 0; rw [h10_eq, htr2'] at h; linarith
  fin_cases i <;> fin_cases j
  all_goals
    rw [ricci, Fin.sum_univ_four]
    simp only [fin2_eq_zero, fin2_eq_one, riemann, Fin.sum_univ_four, hpd, hG, hpd0, hpd3, kIdx,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [kerrChristoffel, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
      mul_zero, add_zero, zero_add, sub_zero]
  · change _ + (pd 1 (kerrChristoffel M a 1 (kIdx 0) (kIdx 0)) x + _) +
      (pd 2 (kerrChristoffel M a 2 (kIdx 0) (kIdx 0)) x + _) + _ = 0
    rw [hG1_eq 0 0, hG2_eq 0 0, hdp_sum1 0 0, hdp_sum2 0 0,
      hp1_sub 0 0, hp1_sub 0 1, hp2_sub 0 0, hp2_sub 0 1,
      hdiv_sub 0 0, hdiv_sub 1 0, hsymDP 1 0, hsymSP 1 0, htr1', htr2']
    field_simp [hSg, hΔ, hs]
    ring
  · change _ + (pd 1 (kerrChristoffel M a 1 (kIdx 1) (kIdx 0)) x + _) +
      (pd 2 (kerrChristoffel M a 2 (kIdx 1) (kIdx 0)) x + _) + _ = 0
    rw [hG1_eq 1 0, hG2_eq 1 0, hdp_sum1 1 0, hdp_sum2 1 0,
      hp1_sub 1 0, hp1_sub 1 1, hp2_sub 1 0, hp2_sub 1 1,
      hdiv_sub 0 0, hdiv_sub 1 0, h10_eq, htr1', htr2']
    have hrhs :
        (kerrDP1 M a 0 0 x / (4 * kerrSigma a (x 1) (x 2) * kerrDelta M a (x 1))) *
          (kerrH M a 0 0 x * kerrDP1 M a 0 1 x +
            kerrH M a 0 1 x * (2 * (x 1 - M) - 2 * kerrDP1 M a 0 0 x) -
            kerrH M a 1 1 x * kerrDP1 M a 1 0 x) +
        (kerrSP2 M a 0 0 x / (4 * kerrSigma a (x 1) (x 2) * Real.sin (x 2) ^ 2)) *
          (kerrH M a 0 0 x * kerrSP2 M a 0 1 x +
            kerrH M a 0 1 x * (2 * Real.cos (x 2) - 2 * kerrSP2 M a 0 0 x) -
            kerrH M a 1 1 x * kerrSP2 M a 1 0 x) = 0 := by
      rw [hsymDP_zero, hsymSP_zero]; ring
    refine Eq.trans ?_ hrhs
    field_simp [hSg, hΔ, hs]
    ring
  · change _ + (pd 1 (kerrChristoffel M a 1 (kIdx 0) (kIdx 1)) x + _) +
      (pd 2 (kerrChristoffel M a 2 (kIdx 0) (kIdx 1)) x + _) + _ = 0
    rw [hG1_eq 0 1, hG2_eq 0 1, hdp_sum1 0 1, hdp_sum2 0 1,
      hp1_sub 0 0, hp1_sub 0 1, hp2_sub 0 0, hp2_sub 0 1,
      hdiv_sub 0 1, hdiv_sub 1 1, h10_eq, htr1', htr2']
    have hrhs :
        (-((2 * (x 1 - M) - kerrDP1 M a 0 0 x) /
            (4 * kerrSigma a (x 1) (x 2) * kerrDelta M a (x 1)))) *
          (kerrH M a 0 0 x * kerrDP1 M a 0 1 x +
            kerrH M a 0 1 x * (2 * (x 1 - M) - 2 * kerrDP1 M a 0 0 x) -
            kerrH M a 1 1 x * kerrDP1 M a 1 0 x) -
        ((2 * Real.cos (x 2) - kerrSP2 M a 0 0 x) /
            (4 * kerrSigma a (x 1) (x 2) * Real.sin (x 2) ^ 2)) *
          (kerrH M a 0 0 x * kerrSP2 M a 0 1 x +
            kerrH M a 0 1 x * (2 * Real.cos (x 2) - 2 * kerrSP2 M a 0 0 x) -
            kerrH M a 1 1 x * kerrSP2 M a 1 0 x) = 0 := by
      rw [hsymDP_zero, hsymSP_zero]; ring
    refine Eq.trans ?_ hrhs
    field_simp [hSg, hΔ, hs]
    ring
  · change _ + (pd 1 (kerrChristoffel M a 1 (kIdx 1) (kIdx 1)) x + _) +
      (pd 2 (kerrChristoffel M a 2 (kIdx 1) (kIdx 1)) x + _) + _ = 0
    rw [hG1_eq 1 1, hG2_eq 1 1, hdp_sum1 1 1, hdp_sum2 1 1,
      hp1_sub 1 0, hp1_sub 1 1, hp2_sub 1 0, hp2_sub 1 1,
      hdiv_sub 0 1, hdiv_sub 1 1, hsymDP 1 0, hsymSP 1 0, htr1', htr2']
    field_simp [hSg, hΔ, hs]
    ring

private def isKillingIdx (i : Fin 4) : Bool := decide (i = 0 ∨ i = 3)

private theorem pd_kerrChristoffel_odd (M a : ℝ) (e p q w : Fin 4) (x : Coord4)
    (h : xor (isKillingIdx p) (xor (isKillingIdx q) (isKillingIdx w)) = true) :
    pd e (kerrChristoffel M a p q w) x = 0 := by
  have h0 : kerrChristoffel M a p q w = fun _ => 0 := by
    funext y
    fin_cases p <;> fin_cases q <;> fin_cases w
    all_goals first | rfl | (exfalso; revert h; decide)
  rw [h0]; exact pd_const 0 e

private theorem ricci_kerr_offblock (M a : ℝ) {x : Coord4} (hx : x ∈ kerrDomain M a)
    {b d : Fin 4}
    (hbd : (b = 0 ∨ b = 3) ∧ (d = 1 ∨ d = 2) ∨ (b = 1 ∨ b = 2) ∧ (d = 0 ∨ d = 3)) :
    ricci (kerrMetric M a) b d x = 0 := by
  have hG : ∀ p q w, christoffel (kerrMetric M a) p q w x = kerrChristoffel M a p q w x :=
    christoffel_kerr M a hx
  have hpd : ∀ e p q w, pd e (christoffel (kerrMetric M a) p q w) x =
      pd e (kerrChristoffel M a p q w) x := fun e p q w =>
    pd_congr (kerrDomain_isOpen M a) (fun y hy => christoffel_kerr M a hy p q w) hx e
  have hpd0 : ∀ p q w, pd 0 (kerrChristoffel M a p q w) x = 0 :=
    fun p q w => (kerrChristoffel_indep_03 M a x p q w).1
  have hpd3 : ∀ p q w, pd 3 (kerrChristoffel M a p q w) x = 0 :=
    fun p q w => (kerrChristoffel_indep_03 M a x p q w).2
  fin_cases b <;> fin_cases d
  all_goals try (exfalso; revert hbd; decide)
  all_goals
    rw [ricci, Fin.sum_univ_four]
    simp only [fin4_eq_zero, fin4_eq_one, fin4_eq_two, fin4_eq_three, riemann, Fin.sum_univ_four,
      hpd, hG, hpd0, hpd3, kerrChristoffel, Fin.val_zero, Fin.val_one, Fin.val_two,
      fin4_val_three, mul_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self]
    simp [pd_kerrChristoffel_odd, isKillingIdx]

theorem riemann_kerr_1212 (M a : ℝ) {x : Coord4} (hx : x ∈ kerrDomain M a) :
    kerrSigma a (x 1) (x 2) ^ 2 * riemann (kerrMetric M a) 1 2 1 2 x =
      M * x 1 * (3 * a ^ 2 * Real.cos (x 2) ^ 2 - x 1 ^ 2) := by
  have hSg : kerrSigma a (x 1) (x 2) ≠ 0 := hx.1.ne'
  have hΔ : kerrDelta M a (x 1) ≠ 0 := hx.2.1
  have hG := christoffel_kerr M a hx
  have hpd : ∀ e p q w, pd e (christoffel (kerrMetric M a) p q w) x =
      pd e (kerrChristoffel M a p q w) x := fun e p q w =>
    pd_congr (kerrDomain_isOpen M a) (fun y hy => christoffel_kerr M a hy p q w) hx e
  have hd1 : HasFDerivAt (kerrChristoffel M a 1 2 2) _ x :=
    d12_neg (d12_div_of_mul (d12_mul (d12_r x) (kerrDelta_d12 M a x)) (kerrSigma_d12 a x) hSg
      (fun _ hy => div_mul_cancel₀ _ hy))
  have hd2 : HasFDerivAt (kerrChristoffel M a 1 1 2) _ x :=
    d12_neg (d12_div_of_mul (d12_mul (d12_const_mul (a ^ 2) (d12_sin x)) (d12_cos x))
      (kerrSigma_d12 a x) hSg (fun _ hy => div_mul_cancel₀ _ hy))
  rw [riemann, Fin.sum_univ_four]
  simp only [hpd, hG, pd_of_d12 hd1 1, pd_of_d12 hd2 2, Fin.reduceEq, ↓reduceIte]
  simp only [kerrChristoffel, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
    mul_zero, add_zero, zero_add, sub_zero]
  obtain ⟨hs2, -, -, -, -, -⟩ := sin_pow_elim (x 2)
  field_simp [hSg, hΔ]
  unfold kerrSigma kerrDelta
  ring_nf; simp only [hs2]; ring

theorem riemann_kerr_2121 (M a : ℝ) {x : Coord4} (hx : x ∈ kerrDomain M a) :
    kerrDelta M a (x 1) * kerrSigma a (x 1) (x 2) ^ 2 * riemann (kerrMetric M a) 2 1 2 1 x =
      M * x 1 * (3 * a ^ 2 * Real.cos (x 2) ^ 2 - x 1 ^ 2) := by
  have hSg : kerrSigma a (x 1) (x 2) ≠ 0 := hx.1.ne'
  have hΔ : kerrDelta M a (x 1) ≠ 0 := hx.2.1
  have hG := christoffel_kerr M a hx
  have hpd : ∀ e p q w, pd e (christoffel (kerrMetric M a) p q w) x =
      pd e (kerrChristoffel M a p q w) x := fun e p q w =>
    pd_congr (kerrDomain_isOpen M a) (fun y hy => christoffel_kerr M a hy p q w) hx e
  have hd1 : HasFDerivAt (kerrChristoffel M a 2 1 1) _ x :=
    d12_div_of_mul (d12_mul (d12_const_mul (a ^ 2) (d12_sin x)) (d12_cos x))
      (d12_mul (kerrDelta_d12 M a x) (kerrSigma_d12 a x)) (mul_ne_zero hΔ hSg)
      (fun _ hy => div_mul_cancel₀ _ hy)
  have hd2 : HasFDerivAt (kerrChristoffel M a 2 2 1) _ x :=
    d12_div_of_mul (d12_r x) (kerrSigma_d12 a x) hSg (fun _ hy => div_mul_cancel₀ _ hy)
  rw [riemann, Fin.sum_univ_four]
  simp only [hpd, hG, pd_of_d12 hd1 2, pd_of_d12 hd2 1, Fin.reduceEq, ↓reduceIte]
  simp only [kerrChristoffel, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero]
  obtain ⟨hs2, -, -, -, -, -⟩ := sin_pow_elim (x 2)
  field_simp [hSg, hΔ]
  unfold kerrSigma kerrDelta
  ring_nf; simp only [hs2]; ring

private theorem riemann_self_zero (g : Coord4 → Matrix (Fin 4) (Fin 4) ℝ)
    (a b c : Fin 4) (x : Coord4) : riemann g a b c c x = 0 := by
  simp [riemann]

private theorem pd_trace_kerr_1 (M a : ℝ) {x : Coord4} (hx : x ∈ kerrDomain M a) (e : Fin 4) :
    kerrDelta M a (x 1) ^ 2 *
        (pd e (kerrChristoffel M a 0 0 1) x + pd e (kerrChristoffel M a 3 3 1) x) =
      if e = 1 then kerrDelta M a (x 1) - 2 * (x 1 - M) ^ 2 else 0 := by
  have hΔ : kerrDelta M a (x 1) ≠ 0 := hx.2.1
  have hinv : DifferentiableAt ℝ (fun y : Coord4 => (2 * kerrDelta M a (y 1))⁻¹) x :=
    (d12_inv_of_mul (d12_const_mul 2 (kerrDelta_d12 M a x)) (mul_ne_zero two_ne_zero hΔ)
      (fun _ hy => inv_mul_cancel₀ hy)).differentiableAt
  have h0 : DifferentiableAt ℝ (kerrChristoffel M a 0 0 1) x := by
    have heq : kerrChristoffel M a 0 0 1 =
        fun y => kerrDP1 M a 0 0 y * (2 * kerrDelta M a (y 1))⁻¹ := by
      funext y; simp [kerrChristoffel, div_eq_mul_inv]
    rw [heq]; exact (kerr_divP M a hx 0 0).1.fun_mul hinv
  have h3 : DifferentiableAt ℝ (kerrChristoffel M a 3 3 1) x := by
    have heq : kerrChristoffel M a 3 3 1 =
        fun y => kerrDP1 M a 1 1 y * (2 * kerrDelta M a (y 1))⁻¹ := by
      funext y; simp [kerrChristoffel, div_eq_mul_inv]
    rw [heq]; exact (kerr_divP M a hx 1 1).1.fun_mul hinv
  have hsum : (fun y => kerrChristoffel M a 0 0 1 y + kerrChristoffel M a 3 3 1 y) =ᶠ[𝓝 x]
      fun y => (y 1 - M) / kerrDelta M a (y 1) := by
    filter_upwards [(kerrDomain_isOpen M a).mem_nhds hx] with y hy
    simp only [kerrChristoffel, Fin.val_zero, Fin.val_one, fin4_val_three]
    rw [← add_div, kerrDP1_trace M a hy.1.ne']
    field_simp [hy.2.1]
  have hd := d12_div_of_mul (d12_sub (d12_r x) (d12_const M x)) (kerrDelta_d12 M a x) hΔ
    (fun _ hy => div_mul_cancel₀ _ hy)
  rw [← pd_add h0 h3 e, pd, hsum.fderiv_eq, ← pd, pd_of_d12 hd e]
  fin_cases e <;> simp only [fin4_eq_zero, fin4_eq_one, fin4_eq_two, fin4_eq_three,
    Fin.reduceEq, ↓reduceIte, mul_zero]
  · field_simp [hΔ]; ring
  · ring

private theorem pd_trace_kerr_2 (M a : ℝ) {x : Coord4} (hx : x ∈ kerrDomain M a) (e : Fin 4) :
    Real.sin (x 2) ^ 2 *
        (pd e (kerrChristoffel M a 0 0 2) x + pd e (kerrChristoffel M a 3 3 2) x) =
      if e = 2 then -1 else 0 := by
  have hs : Real.sin (x 2) ≠ 0 := hx.2.2
  have hinv : DifferentiableAt ℝ (fun y : Coord4 => (2 * Real.sin (y 2))⁻¹) x :=
    (d12_inv_of_mul (d12_const_mul 2 (d12_sin x)) (mul_ne_zero two_ne_zero hs)
      (fun _ hy => inv_mul_cancel₀ hy)).differentiableAt
  have h0 : DifferentiableAt ℝ (kerrChristoffel M a 0 0 2) x := by
    have heq : kerrChristoffel M a 0 0 2 =
        fun y => kerrSP2 M a 0 0 y * (2 * Real.sin (y 2))⁻¹ := by
      funext y; simp [kerrChristoffel, div_eq_mul_inv]
    rw [heq]; exact (kerr_divP M a hx 0 0).2.1.fun_mul hinv
  have h3 : DifferentiableAt ℝ (kerrChristoffel M a 3 3 2) x := by
    have heq : kerrChristoffel M a 3 3 2 =
        fun y => kerrSP2 M a 1 1 y * (2 * Real.sin (y 2))⁻¹ := by
      funext y; simp [kerrChristoffel, div_eq_mul_inv]
    rw [heq]; exact (kerr_divP M a hx 1 1).2.1.fun_mul hinv
  have hsum : (fun y => kerrChristoffel M a 0 0 2 y + kerrChristoffel M a 3 3 2 y) =ᶠ[𝓝 x]
      fun y => Real.cos (y 2) / Real.sin (y 2) := by
    filter_upwards [(kerrDomain_isOpen M a).mem_nhds hx] with y hy
    simp only [kerrChristoffel, Fin.val_zero, Fin.val_two, fin4_val_three]
    rw [← add_div, kerrSP2_trace M a hy.1.ne']
    field_simp [hy.2.2]
  have hd := d12_div_of_mul (d12_cos x) (d12_sin x) hs (fun _ hy => div_mul_cancel₀ _ hy)
  rw [← pd_add h0 h3 e, pd, hsum.fderiv_eq, ← pd, pd_of_d12 hd e]
  fin_cases e <;> simp only [fin4_eq_zero, fin4_eq_one, fin4_eq_two, fin4_eq_three,
    Fin.reduceEq, ↓reduceIte, mul_zero]
  · ring
  · have htrig := Real.sin_sq_add_cos_sq (x 2)
    field_simp [hs]
    linear_combination -htrig

private theorem riemann_kerr_1112 (M a : ℝ) {x : Coord4} (hx : x ∈ kerrDomain M a) :
    riemann (kerrMetric M a) 1 1 1 2 x = 0 := by
  have hSg : kerrSigma a (x 1) (x 2) ≠ 0 := hx.1.ne'
  have hΔ : kerrDelta M a (x 1) ≠ 0 := hx.2.1
  have hG := christoffel_kerr M a hx
  have hpd : ∀ e p q w, pd e (christoffel (kerrMetric M a) p q w) x =
      pd e (kerrChristoffel M a p q w) x := fun e p q w =>
    pd_congr (kerrDomain_isOpen M a) (fun y hy => christoffel_kerr M a hy p q w) hx e
  have hd1 : HasFDerivAt (kerrChristoffel M a 1 2 1) _ x :=
    d12_neg (d12_div_of_mul (d12_mul (d12_const_mul (a ^ 2) (d12_sin x)) (d12_cos x))
      (kerrSigma_d12 a x) hSg (fun _ hy => div_mul_cancel₀ _ hy))
  have hd2 : HasFDerivAt (kerrChristoffel M a 1 1 1) _ x :=
    d12_sub (d12_div_of_mul (d12_r x) (kerrSigma_d12 a x) hSg (fun _ hy => div_mul_cancel₀ _ hy))
      (d12_div_of_mul (d12_sub (d12_r x) (d12_const M x)) (kerrDelta_d12 M a x) hΔ
        (fun _ hy => div_mul_cancel₀ _ hy))
  rw [riemann, Fin.sum_univ_four]
  simp only [hpd, hG, pd_of_d12 hd1 1, pd_of_d12 hd2 2, Fin.reduceEq, ↓reduceIte]
  simp only [kerrChristoffel, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero]
  field_simp [hSg, hΔ]
  ring

private theorem riemann_kerr_2221 (M a : ℝ) {x : Coord4} (hx : x ∈ kerrDomain M a) :
    riemann (kerrMetric M a) 2 2 2 1 x = 0 := by
  have hSg : kerrSigma a (x 1) (x 2) ≠ 0 := hx.1.ne'
  have hΔ : kerrDelta M a (x 1) ≠ 0 := hx.2.1
  have hG := christoffel_kerr M a hx
  have hpd : ∀ e p q w, pd e (christoffel (kerrMetric M a) p q w) x =
      pd e (kerrChristoffel M a p q w) x := fun e p q w =>
    pd_congr (kerrDomain_isOpen M a) (fun y hy => christoffel_kerr M a hy p q w) hx e
  have hd1 : HasFDerivAt (kerrChristoffel M a 2 1 2) _ x :=
    d12_div_of_mul (d12_r x) (kerrSigma_d12 a x) hSg (fun _ hy => div_mul_cancel₀ _ hy)
  have hd2 : HasFDerivAt (kerrChristoffel M a 2 2 2) _ x :=
    d12_neg (d12_div_of_mul (d12_mul (d12_const_mul (a ^ 2) (d12_sin x)) (d12_cos x))
      (kerrSigma_d12 a x) hSg (fun _ hy => div_mul_cancel₀ _ hy))
  rw [riemann, Fin.sum_univ_four]
  simp only [hpd, hG, pd_of_d12 hd1 2, pd_of_d12 hd2 1, Fin.reduceEq, ↓reduceIte]
  simp only [kerrChristoffel, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero]
  field_simp [hSg, hΔ]
  ring

private theorem ricci_kerr_12_and_21 (M a : ℝ) {x : Coord4} (hx : x ∈ kerrDomain M a) :
    ricci (kerrMetric M a) 1 2 x = 0 ∧ ricci (kerrMetric M a) 2 1 x = 0 := by
  have hSg : kerrSigma a (x 1) (x 2) ≠ 0 := hx.1.ne'
  have hΔ : kerrDelta M a (x 1) ≠ 0 := hx.2.1
  have hs : Real.sin (x 2) ≠ 0 := hx.2.2
  have hG := christoffel_kerr M a hx
  have hpd : ∀ e p q w, pd e (christoffel (kerrMetric M a) p q w) x =
      pd e (kerrChristoffel M a p q w) x := fun e p q w =>
    pd_congr (kerrDomain_isOpen M a) (fun y hy => christoffel_kerr M a hy p q w) hx e
  have hpd0 : ∀ p q w, pd 0 (kerrChristoffel M a p q w) x = 0 :=
    fun p q w => (kerrChristoffel_indep_03 M a x p q w).1
  have hpd3 : ∀ p q w, pd 3 (kerrChristoffel M a p q w) x = 0 :=
    fun p q w => (kerrChristoffel_indep_03 M a x p q w).2
  have htr1 : pd 2 (kerrChristoffel M a 0 0 1) x + pd 2 (kerrChristoffel M a 3 3 1) x = 0 := by
    have h := pd_trace_kerr_1 M a hx 2
    simp only [Fin.reduceEq, ↓reduceIte] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hΔ)
  have htr2 : pd 1 (kerrChristoffel M a 0 0 2) x + pd 1 (kerrChristoffel M a 3 3 2) x = 0 := by
    have h := pd_trace_kerr_2 M a hx 1
    simp only [Fin.reduceEq, ↓reduceIte] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hs)
  have halg :
      (-(a ^ 2 * Real.sin (x 2) * Real.cos (x 2) / kerrSigma a (x 1) (x 2)) *
          ((kerrDP1 M a 0 0 x + kerrDP1 M a 1 1 x) / (2 * kerrDelta M a (x 1))) +
        (x 1 / kerrSigma a (x 1) (x 2)) *
          ((kerrSP2 M a 0 0 x + kerrSP2 M a 1 1 x) / (2 * Real.sin (x 2)))) -
      (kerrDP1 M a 0 0 x * kerrSP2 M a 0 0 x + kerrDP1 M a 0 1 x * kerrSP2 M a 1 0 x +
        kerrDP1 M a 1 0 x * kerrSP2 M a 0 1 x + kerrDP1 M a 1 1 x * kerrSP2 M a 1 1 x) /
        (4 * kerrDelta M a (x 1) * Real.sin (x 2)) = 0 := by
    rw [kerrDP1_trace M a hSg, kerrSP2_trace M a hSg]
    simp only [kerrDP1, kerrSP2, kerrQ1, kerrQ2, Fin.val_zero, Fin.val_one]
    obtain ⟨hs2, -, hs4, -, -, -⟩ := sin_pow_elim (x 2)
    field_simp [hSg, hΔ, hs]
    unfold kerrSigma kerrDelta
    ring_nf; simp only [hs2, hs4]; ring
  constructor
  · rw [ricci, Fin.sum_univ_four, riemann_kerr_1112 M a hx, riemann_self_zero]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, hpd0, hpd3]
    simp only [kerrChristoffel, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
      mul_zero, add_zero, sub_zero]
    have hkill :
        -(pd 2 (kerrChristoffel M a 0 0 1) x) - pd 2 (kerrChristoffel M a 3 3 1) x = 0 := by
      linarith [htr1]
    have hrew :
        (0 - pd 2 (kerrChristoffel M a 0 0 1) x +
          (kerrDP1 M a 0 0 x / (2 * kerrDelta M a (x 1)) *
              (-(a ^ 2 * Real.sin (x 2) * Real.cos (x 2) / kerrSigma a (x 1) (x 2))) +
            kerrSP2 M a 0 0 x / (2 * Real.sin (x 2)) * (x 1 / kerrSigma a (x 1) (x 2)) -
            kerrSP2 M a 0 0 x / (2 * Real.sin (x 2)) *
              (kerrDP1 M a 0 0 x / (2 * kerrDelta M a (x 1))) -
            kerrSP2 M a 0 1 x / (2 * Real.sin (x 2)) *
              (kerrDP1 M a 1 0 x / (2 * kerrDelta M a (x 1))))) +
        (0 - pd 2 (kerrChristoffel M a 3 3 1) x +
          (kerrDP1 M a 1 1 x / (2 * kerrDelta M a (x 1)) *
              (-(a ^ 2 * Real.sin (x 2) * Real.cos (x 2) / kerrSigma a (x 1) (x 2))) +
            kerrSP2 M a 1 1 x / (2 * Real.sin (x 2)) * (x 1 / kerrSigma a (x 1) (x 2)) -
            kerrSP2 M a 1 0 x / (2 * Real.sin (x 2)) *
              (kerrDP1 M a 0 1 x / (2 * kerrDelta M a (x 1))) -
            kerrSP2 M a 1 1 x / (2 * Real.sin (x 2)) *
              (kerrDP1 M a 1 1 x / (2 * kerrDelta M a (x 1))))) =
        (-(pd 2 (kerrChristoffel M a 0 0 1) x) - pd 2 (kerrChristoffel M a 3 3 1) x) +
        ((-(a ^ 2 * Real.sin (x 2) * Real.cos (x 2) / kerrSigma a (x 1) (x 2)) *
            ((kerrDP1 M a 0 0 x + kerrDP1 M a 1 1 x) / (2 * kerrDelta M a (x 1))) +
          (x 1 / kerrSigma a (x 1) (x 2)) *
            ((kerrSP2 M a 0 0 x + kerrSP2 M a 1 1 x) / (2 * Real.sin (x 2)))) -
        (kerrDP1 M a 0 0 x * kerrSP2 M a 0 0 x + kerrDP1 M a 0 1 x * kerrSP2 M a 1 0 x +
          kerrDP1 M a 1 0 x * kerrSP2 M a 0 1 x + kerrDP1 M a 1 1 x * kerrSP2 M a 1 1 x) /
          (4 * kerrDelta M a (x 1) * Real.sin (x 2))) := by ring
    linear_combination hrew + hkill + halg
  · rw [ricci, Fin.sum_univ_four, riemann_self_zero, riemann_kerr_2221 M a hx]
    simp only [riemann, Fin.sum_univ_four, hpd, hG, hpd0, hpd3]
    simp only [kerrChristoffel, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
      mul_zero, add_zero, sub_zero]
    have hkill :
        -(pd 1 (kerrChristoffel M a 0 0 2) x) - pd 1 (kerrChristoffel M a 3 3 2) x = 0 := by
      linarith [htr2]
    have hrew :
        (0 - pd 1 (kerrChristoffel M a 0 0 2) x +
          (kerrDP1 M a 0 0 x / (2 * kerrDelta M a (x 1)) *
              (-(a ^ 2 * Real.sin (x 2) * Real.cos (x 2) / kerrSigma a (x 1) (x 2))) +
            kerrSP2 M a 0 0 x / (2 * Real.sin (x 2)) * (x 1 / kerrSigma a (x 1) (x 2)) -
            kerrDP1 M a 0 0 x / (2 * kerrDelta M a (x 1)) *
              (kerrSP2 M a 0 0 x / (2 * Real.sin (x 2))) -
            kerrDP1 M a 0 1 x / (2 * kerrDelta M a (x 1)) *
              (kerrSP2 M a 1 0 x / (2 * Real.sin (x 2))))) +
        (0 - pd 1 (kerrChristoffel M a 3 3 2) x +
          (kerrDP1 M a 1 1 x / (2 * kerrDelta M a (x 1)) *
              (-(a ^ 2 * Real.sin (x 2) * Real.cos (x 2) / kerrSigma a (x 1) (x 2))) +
            kerrSP2 M a 1 1 x / (2 * Real.sin (x 2)) * (x 1 / kerrSigma a (x 1) (x 2)) -
            kerrDP1 M a 1 0 x / (2 * kerrDelta M a (x 1)) *
              (kerrSP2 M a 0 1 x / (2 * Real.sin (x 2))) -
            kerrDP1 M a 1 1 x / (2 * kerrDelta M a (x 1)) *
              (kerrSP2 M a 1 1 x / (2 * Real.sin (x 2))))) =
        (-(pd 1 (kerrChristoffel M a 0 0 2) x) - pd 1 (kerrChristoffel M a 3 3 2) x) +
        ((-(a ^ 2 * Real.sin (x 2) * Real.cos (x 2) / kerrSigma a (x 1) (x 2)) *
            ((kerrDP1 M a 0 0 x + kerrDP1 M a 1 1 x) / (2 * kerrDelta M a (x 1))) +
          (x 1 / kerrSigma a (x 1) (x 2)) *
            ((kerrSP2 M a 0 0 x + kerrSP2 M a 1 1 x) / (2 * Real.sin (x 2)))) -
        (kerrDP1 M a 0 0 x * kerrSP2 M a 0 0 x + kerrDP1 M a 0 1 x * kerrSP2 M a 1 0 x +
          kerrDP1 M a 1 0 x * kerrSP2 M a 0 1 x + kerrDP1 M a 1 1 x * kerrSP2 M a 1 1 x) /
          (4 * kerrDelta M a (x 1) * Real.sin (x 2))) := by ring
    linear_combination hrew + hkill + halg

private theorem ricci_kerr_22 (M a : ℝ) {x : Coord4} (hx : x ∈ kerrDomain M a) :
    ricci (kerrMetric M a) 2 2 x = 0 := by
  have hSg : kerrSigma a (x 1) (x 2) ≠ 0 := hx.1.ne'
  have hΔ : kerrDelta M a (x 1) ≠ 0 := hx.2.1
  have hs : Real.sin (x 2) ≠ 0 := hx.2.2
  have hG := christoffel_kerr M a hx
  have hpd : ∀ e p q w, pd e (christoffel (kerrMetric M a) p q w) x =
      pd e (kerrChristoffel M a p q w) x := fun e p q w =>
    pd_congr (kerrDomain_isOpen M a) (fun y hy => christoffel_kerr M a hy p q w) hx e
  have hpd0 : ∀ p q w, pd 0 (kerrChristoffel M a p q w) x = 0 :=
    fun p q w => (kerrChristoffel_indep_03 M a x p q w).1
  have hpd3 : ∀ p q w, pd 3 (kerrChristoffel M a p q w) x = 0 :=
    fun p q w => (kerrChristoffel_indep_03 M a x p q w).2
  have htr2 : pd 2 (kerrChristoffel M a 0 0 2) x + pd 2 (kerrChristoffel M a 3 3 2) x =
      -(Real.sin (x 2) ^ 2)⁻¹ := by
    have h := pd_trace_kerr_2 M a hx 2
    simp only [↓reduceIte] at h
    have hs2 : Real.sin (x 2) ^ 2 ≠ 0 := pow_ne_zero 2 hs
    field_simp [hs2]
    linarith
  have hR1212 : riemann (kerrMetric M a) 1 2 1 2 x =
      M * x 1 * (3 * a ^ 2 * Real.cos (x 2) ^ 2 - x 1 ^ 2) / kerrSigma a (x 1) (x 2) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hSg), mul_comm]
    exact riemann_kerr_1212 M a hx
  have halg :
      M * x 1 * (3 * a ^ 2 * Real.cos (x 2) ^ 2 - x 1 ^ 2) / kerrSigma a (x 1) (x 2) ^ 2 +
      (Real.sin (x 2) ^ 2)⁻¹ +
      (-(x 1 * kerrDelta M a (x 1) / kerrSigma a (x 1) (x 2)) *
          ((kerrDP1 M a 0 0 x + kerrDP1 M a 1 1 x) / (2 * kerrDelta M a (x 1))) +
        -(a ^ 2 * Real.sin (x 2) * Real.cos (x 2) / kerrSigma a (x 1) (x 2)) *
          ((kerrSP2 M a 0 0 x + kerrSP2 M a 1 1 x) / (2 * Real.sin (x 2)))) -
      (kerrSP2 M a 0 0 x ^ 2 + 2 * kerrSP2 M a 0 1 x * kerrSP2 M a 1 0 x +
        kerrSP2 M a 1 1 x ^ 2) / (4 * Real.sin (x 2) ^ 2) = 0 := by
    rw [kerrDP1_trace M a hSg, kerrSP2_trace M a hSg]
    simp only [kerrSP2, kerrQ2, Fin.val_zero, Fin.val_one]
    obtain ⟨hs2, -, -, -, -, -⟩ := sin_pow_elim (x 2)
    field_simp [hSg, hΔ, hs]
    unfold kerrSigma
    ring_nf; simp only [hs2]; ring
  rw [ricci, Fin.sum_univ_four, riemann_self_zero, hR1212]
  simp only [riemann, Fin.sum_univ_four, hpd, hG, hpd0, hpd3]
  simp only [kerrChristoffel, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
    mul_zero, add_zero, sub_zero]
  linear_combination halg - htr2

private theorem ricci_kerr_11 (M a : ℝ) {x : Coord4} (hx : x ∈ kerrDomain M a) :
    ricci (kerrMetric M a) 1 1 x = 0 := by
  have hSg : kerrSigma a (x 1) (x 2) ≠ 0 := hx.1.ne'
  have hΔ : kerrDelta M a (x 1) ≠ 0 := hx.2.1
  have hs : Real.sin (x 2) ≠ 0 := hx.2.2
  have hG := christoffel_kerr M a hx
  have hpd : ∀ e p q w, pd e (christoffel (kerrMetric M a) p q w) x =
      pd e (kerrChristoffel M a p q w) x := fun e p q w =>
    pd_congr (kerrDomain_isOpen M a) (fun y hy => christoffel_kerr M a hy p q w) hx e
  have hpd0 : ∀ p q w, pd 0 (kerrChristoffel M a p q w) x = 0 :=
    fun p q w => (kerrChristoffel_indep_03 M a x p q w).1
  have hpd3 : ∀ p q w, pd 3 (kerrChristoffel M a p q w) x = 0 :=
    fun p q w => (kerrChristoffel_indep_03 M a x p q w).2
  have htr1 : pd 1 (kerrChristoffel M a 0 0 1) x + pd 1 (kerrChristoffel M a 3 3 1) x =
      (kerrDelta M a (x 1) - 2 * (x 1 - M) ^ 2) / kerrDelta M a (x 1) ^ 2 := by
    have h := pd_trace_kerr_1 M a hx 1
    simp only [↓reduceIte] at h
    rw [eq_div_iff (pow_ne_zero 2 hΔ), mul_comm]
    exact h
  have hR2121 : riemann (kerrMetric M a) 2 1 2 1 x =
      M * x 1 * (3 * a ^ 2 * Real.cos (x 2) ^ 2 - x 1 ^ 2) /
        (kerrDelta M a (x 1) * kerrSigma a (x 1) (x 2) ^ 2) := by
    rw [eq_div_iff (mul_ne_zero hΔ (pow_ne_zero 2 hSg)), mul_comm]
    exact riemann_kerr_2121 M a hx
  have halg :
      M * x 1 * (3 * a ^ 2 * Real.cos (x 2) ^ 2 - x 1 ^ 2) /
        (kerrDelta M a (x 1) * kerrSigma a (x 1) (x 2) ^ 2) -
      (kerrDelta M a (x 1) - 2 * (x 1 - M) ^ 2) / kerrDelta M a (x 1) ^ 2 +
      ((x 1 / kerrSigma a (x 1) (x 2) - (x 1 - M) / kerrDelta M a (x 1)) *
          ((kerrDP1 M a 0 0 x + kerrDP1 M a 1 1 x) / (2 * kerrDelta M a (x 1))) +
        (a ^ 2 * Real.sin (x 2) * Real.cos (x 2) /
            (kerrDelta M a (x 1) * kerrSigma a (x 1) (x 2))) *
          ((kerrSP2 M a 0 0 x + kerrSP2 M a 1 1 x) / (2 * Real.sin (x 2)))) -
      (kerrDP1 M a 0 0 x ^ 2 + 2 * kerrDP1 M a 0 1 x * kerrDP1 M a 1 0 x +
        kerrDP1 M a 1 1 x ^ 2) / (4 * kerrDelta M a (x 1) ^ 2) = 0 := by
    rw [kerrDP1_trace M a hSg, kerrSP2_trace M a hSg]
    simp only [kerrDP1, kerrQ1, Fin.val_zero, Fin.val_one]
    obtain ⟨hs2, -, -, -, -, -⟩ := sin_pow_elim (x 2)
    field_simp [hSg, hΔ, hs]
    unfold kerrSigma kerrDelta
    ring_nf; simp only [hs2]; ring
  rw [ricci, Fin.sum_univ_four, riemann_self_zero, hR2121]
  simp only [riemann, Fin.sum_univ_four, hpd, hG, hpd0, hpd3]
  simp only [kerrChristoffel, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
    mul_zero, add_zero, sub_zero]
  linear_combination halg - htr1

theorem kerr_vacuum_einstein (M a : ℝ) {x : Coord4} (hx : x ∈ kerrDomain M a) :
    ricciMatrix (kerrMetric M a) x = 0 ∧
    scalarCurvature (kerrMetric M a) x = 0 ∧
    einsteinMatrix (kerrMetric M a) x = 0 := by
  have hric : ricciMatrix (kerrMetric M a) x = 0 := by
    ext b d
    simp only [ricciMatrix, Matrix.of_apply, Matrix.zero_apply]
    fin_cases b <;> fin_cases d
    · exact ricci_kerr_killing_block M a hx 0 0
    · exact ricci_kerr_offblock M a hx (by decide)
    · exact ricci_kerr_offblock M a hx (by decide)
    · exact ricci_kerr_killing_block M a hx 0 1
    · exact ricci_kerr_offblock M a hx (by decide)
    · exact ricci_kerr_11 M a hx
    · exact (ricci_kerr_12_and_21 M a hx).1
    · exact ricci_kerr_offblock M a hx (by decide)
    · exact ricci_kerr_offblock M a hx (by decide)
    · exact (ricci_kerr_12_and_21 M a hx).2
    · exact ricci_kerr_22 M a hx
    · exact ricci_kerr_offblock M a hx (by decide)
    · exact ricci_kerr_killing_block M a hx 1 0
    · exact ricci_kerr_offblock M a hx (by decide)
    · exact ricci_kerr_offblock M a hx (by decide)
    · exact ricci_kerr_killing_block M a hx 1 1
  have hsc : scalarCurvature (kerrMetric M a) x = 0 := by
    unfold scalarCurvature
    have hcomp : ∀ b d : Fin 4, ricci (kerrMetric M a) b d x = 0 := fun b d => by
      simpa [ricciMatrix] using congrFun (congrFun hric b) d
    simp [hcomp]
  refine ⟨hric, hsc, ?_⟩
  unfold einsteinMatrix
  rw [hric, hsc, zero_div, zero_smul, sub_zero]

end VacuumEinsteinProof

section HorizonAndErgosphere

def kerrRPlus (M a : ℝ) : ℝ := M + Real.sqrt (M ^ 2 - a ^ 2)

def kerrOmegaH (M a : ℝ) : ℝ := a / (kerrRPlus M a ^ 2 + a ^ 2)

def kerrFrameDragOmega (M a : ℝ) (x : Coord4) : ℝ :=
  -(kerrMetric M a x 0 3 / kerrMetric M a x 3 3)

def kerrHorizonKillingVec (M a : ℝ) : Coord4 :=
  ![1, 0, 0, kerrOmegaH M a]

def quadForm (g : Matrix (Fin 4) (Fin 4) ℝ) (v : Coord4) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, v i * g i j * v j

def kerrErgosphere (M a θ : ℝ) : ℝ :=
  M + Real.sqrt (M ^ 2 - a ^ 2 * Real.cos θ ^ 2)

private theorem kerrRPlus_delta_zero {M a : ℝ} (ha : |a| ≤ M) :
    kerrDelta M a (kerrRPlus M a) = 0 := by
  have ha2 : a ^ 2 ≤ M ^ 2 := by
    have : |a| ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg a]
    rwa [sq_abs] at this
  have hsq : Real.sqrt (M ^ 2 - a ^ 2) ^ 2 = M ^ 2 - a ^ 2 := Real.sq_sqrt (by linarith)
  unfold kerrDelta kerrRPlus
  linear_combination hsq

private theorem kerrRPlus_pos {M a : ℝ} (hM : 0 < M) : 0 < kerrRPlus M a := by
  unfold kerrRPlus
  linarith [Real.sqrt_nonneg (M ^ 2 - a ^ 2)]

theorem kerr_horizon_rigid_rotation {M a : ℝ} {x : Coord4}
    (hM : 0 < M) (ha : |a| ≤ M) (hx1 : x 1 = kerrRPlus M a) (hs : Real.sin (x 2) ≠ 0) :
    0 < kerrSigma a (x 1) (x 2) ∧
    kerrDelta M a (x 1) = 0 ∧
    0 < kerrMetric M a x 3 3 ∧
    kerrFrameDragOmega M a x = kerrOmegaH M a := by
  have hrp_pos : 0 < kerrRPlus M a := kerrRPlus_pos hM
  have hΔ0 : kerrDelta M a (x 1) = 0 := by rw [hx1]; exact kerrRPlus_delta_zero ha
  have h2Mr : 2 * M * x 1 = x 1 ^ 2 + a ^ 2 := by unfold kerrDelta at hΔ0; linarith
  have hSgpos : 0 < kerrSigma a (x 1) (x 2) := by
    unfold kerrSigma; rw [hx1]; nlinarith [sq_nonneg (a * Real.cos (x 2))]
  have hRpos : 0 < x 1 ^ 2 + a ^ 2 := by rw [hx1]; nlinarith [sq_nonneg a]
  have hs2pos : 0 < Real.sin (x 2) ^ 2 := sq_pos_of_ne_zero hs
  have hg33_eq : kerrMetric M a x 3 3 =
      (x 1 ^ 2 + a ^ 2) ^ 2 * Real.sin (x 2) ^ 2 / kerrSigma a (x 1) (x 2) := by
    obtain ⟨hs2, -, -, -, -, -⟩ := sin_pow_elim (x 2)
    simp only [kerrMetric, Matrix.of_apply, fin4_val_three]
    field_simp [hSgpos.ne']
    unfold kerrSigma
    linear_combination a ^ 2 * Real.sin (x 2) ^ 2 * h2Mr + a ^ 2 * (x 1 ^ 2 + a ^ 2) * hs2
  have hg33_pos : 0 < kerrMetric M a x 3 3 := by
    rw [hg33_eq]
    exact div_pos (mul_pos (pow_pos hRpos 2) hs2pos) hSgpos
  have hω : kerrFrameDragOmega M a x = kerrOmegaH M a := by
    unfold kerrFrameDragOmega kerrOmegaH
    rw [hg33_eq, ← hx1]
    simp only [kerrMetric, Matrix.of_apply, Fin.val_zero, fin4_val_three]
    field_simp [hSgpos.ne', hRpos.ne', hs]
    linear_combination a * h2Mr
  exact ⟨hSgpos, hΔ0, hg33_pos, hω⟩

theorem kerr_killing_horizon_null {M a : ℝ} {x : Coord4}
    (hM : 0 < M) (ha : |a| ≤ M) (hx1 : x 1 = kerrRPlus M a) :
    0 < kerrSigma a (x 1) (x 2) ∧
    kerrDelta M a (x 1) = 0 ∧
    quadForm (kerrMetric M a x) (kerrHorizonKillingVec M a) = 0 ∧
    Tendsto (fun r => quadForm (kerrMetric M a ![x 0, r, x 2, x 3]) (kerrHorizonKillingVec M a))
      (𝓝 (kerrRPlus M a)) (𝓝 0) := by
  have hrp_pos : 0 < kerrRPlus M a := kerrRPlus_pos hM
  have hΔ0 : kerrDelta M a (x 1) = 0 := by rw [hx1]; exact kerrRPlus_delta_zero ha
  have h2Mr : 2 * M * x 1 = x 1 ^ 2 + a ^ 2 := by unfold kerrDelta at hΔ0; linarith
  have hSgpos : 0 < kerrSigma a (x 1) (x 2) := by
    unfold kerrSigma; rw [hx1]; nlinarith [sq_nonneg (a * Real.cos (x 2))]
  have hRpos : 0 < x 1 ^ 2 + a ^ 2 := by rw [hx1]; nlinarith [sq_nonneg a]
  have hnull : quadForm (kerrMetric M a x) (kerrHorizonKillingVec M a) = 0 := by
    unfold quadForm kerrHorizonKillingVec kerrOmegaH
    simp only [Fin.sum_univ_four, kerrMetric, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two,
      fin4_val_three, mul_zero, zero_mul, add_zero, one_mul, mul_one]
    rw [← hx1]
    obtain ⟨hs2, -, hs4, -, -, -⟩ := sin_pow_elim (x 2)
    field_simp [hSgpos.ne', hRpos.ne']
    unfold kerrSigma
    have h2 : 2 * M * x 1 - (x 1 ^ 2 + a ^ 2) = 0 := by linarith
    ring_nf
    simp only [hs2, hs4]
    linear_combination (x 1 ^ 4 + 2 * a ^ 2 * x 1 ^ 2 + a ^ 4) * h2 -
      a ^ 2 * (1 - Real.cos (x 2) ^ 2) *
        (2 * (x 1 ^ 2 + a ^ 2) - a ^ 2 * (1 - Real.cos (x 2) ^ 2)) * h2
  have htend : Tendsto
      (fun r => quadForm (kerrMetric M a ![x 0, r, x 2, x 3]) (kerrHorizonKillingVec M a))
      (𝓝 (kerrRPlus M a)) (𝓝 0) := by
    have hSgrp : kerrSigma a (kerrRPlus M a) (x 2) ≠ 0 := by rw [← hx1]; exact hSgpos.ne'
    have hcont : ContinuousAt
        (fun r => quadForm (kerrMetric M a ![x 0, r, x 2, x 3]) (kerrHorizonKillingVec M a))
        (kerrRPlus M a) := by
      unfold quadForm kerrHorizonKillingVec
      simp only [Fin.sum_univ_four, kerrMetric, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two,
        fin4_val_three, mul_zero, zero_mul, add_zero, one_mul, mul_one]
      have hSgc : ContinuousAt (fun r => kerrSigma a r (x 2)) (kerrRPlus M a) := by
        unfold kerrSigma; fun_prop
      fun_prop (disch := exact hSgrp)
    have hat : quadForm (kerrMetric M a ![x 0, kerrRPlus M a, x 2, x 3])
        (kerrHorizonKillingVec M a) = 0 := by
      have heq : kerrMetric M a ![x 0, kerrRPlus M a, x 2, x 3] = kerrMetric M a x := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [kerrMetric, kerrSigma, kerrDelta, hx1]
      rw [heq]; exact hnull
    rw [← hat]
    exact hcont.tendsto
  exact ⟨hSgpos, hΔ0, hnull, htend⟩

theorem kerr_ergosphere_spacelike_time_killing {M a : ℝ} {x : Coord4}
    (hM : 0 < M) (ha : |a| ≤ M) (ha0 : a ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    kerrRPlus M a < kerrErgosphere M a (x 2) ∧
    (∀ r : ℝ, kerrRPlus M a < r → r < kerrErgosphere M a (x 2) →
      ![x 0, r, x 2, x 3] ∈ kerrDomain M a ∧
      0 < kerrMetric M a ![x 0, r, x 2, x 3] 0 0) ∧
    kerrMetric M a ![x 0, kerrErgosphere M a (x 2), x 2, x 3] 0 0 = 0 ∧
    (∀ r : ℝ, kerrErgosphere M a (x 2) < r →
      kerrMetric M a ![x 0, r, x 2, x 3] 0 0 < 0) := by
  have ha2 : a ^ 2 ≤ M ^ 2 := by
    have : |a| ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg a]
    rwa [sq_abs] at this
  have hcos_lt : Real.cos (x 2) ^ 2 < 1 := by
    have h1 := Real.sin_sq_add_cos_sq (x 2)
    have h2 : 0 < Real.sin (x 2) ^ 2 := sq_pos_of_ne_zero hs
    linarith
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_ne_zero ha0
  have hdisc_lt : M ^ 2 - a ^ 2 < M ^ 2 - a ^ 2 * Real.cos (x 2) ^ 2 := by nlinarith
  have hdisc_nn : 0 ≤ M ^ 2 - a ^ 2 := by linarith
  have herg_disc_pos : 0 < M ^ 2 - a ^ 2 * Real.cos (x 2) ^ 2 := by linarith
  have hrp_lt_erg : kerrRPlus M a < kerrErgosphere M a (x 2) := by
    unfold kerrRPlus kerrErgosphere
    linarith [Real.sqrt_lt_sqrt hdisc_nn hdisc_lt]
  have hsq_erg : Real.sqrt (M ^ 2 - a ^ 2 * Real.cos (x 2) ^ 2) ^ 2 =
      M ^ 2 - a ^ 2 * Real.cos (x 2) ^ 2 := Real.sq_sqrt herg_disc_pos.le
  have hsq_rp : Real.sqrt (M ^ 2 - a ^ 2) ^ 2 = M ^ 2 - a ^ 2 := Real.sq_sqrt hdisc_nn
  have hfac_erg : ∀ r : ℝ,
      kerrSigma a r (x 2) - 2 * M * r =
        (r - kerrErgosphere M a (x 2)) *
          (r - (M - Real.sqrt (M ^ 2 - a ^ 2 * Real.cos (x 2) ^ 2))) := by
    intro r; unfold kerrSigma kerrErgosphere; linear_combination hsq_erg
  have hfac_del : ∀ r : ℝ,
      kerrDelta M a r =
        (r - kerrRPlus M a) * (r - (M - Real.sqrt (M ^ 2 - a ^ 2))) := by
    intro r; unfold kerrDelta kerrRPlus; linear_combination hsq_rp
  have hrt_erg_pos : 0 < Real.sqrt (M ^ 2 - a ^ 2 * Real.cos (x 2) ^ 2) :=
    Real.sqrt_pos.2 herg_disc_pos
  have hrt_rp_nn : 0 ≤ Real.sqrt (M ^ 2 - a ^ 2) := Real.sqrt_nonneg _
  have hM_le_rp : M ≤ kerrRPlus M a := by unfold kerrRPlus; linarith
  refine ⟨hrp_lt_erg, ?_, ?_, ?_⟩
  · intro r hr_lo hr_hi
    have hr_pos : 0 < r := by linarith
    have hSgpos : 0 < kerrSigma a r (x 2) := by
      unfold kerrSigma; nlinarith [sq_nonneg (a * Real.cos (x 2))]
    have hΔpos : 0 < kerrDelta M a r := by
      rw [hfac_del r]
      have h1 : 0 < r - kerrRPlus M a := by linarith
      have h2 : 0 < r - (M - Real.sqrt (M ^ 2 - a ^ 2)) := by linarith
      exact mul_pos h1 h2
    have hmem : ![x 0, r, x 2, x 3] ∈ kerrDomain M a := by
      refine ⟨by simpa using hSgpos, by simpa using hΔpos.ne', by simpa using hs⟩
    have hg00_pos : 0 < kerrMetric M a ![x 0, r, x 2, x 3] 0 0 := by
      simp only [kerrMetric, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.val_zero]
      have hsub : kerrSigma a r (x 2) - 2 * M * r < 0 := by
        rw [hfac_erg r]
        have h1 : r - kerrErgosphere M a (x 2) < 0 := by linarith
        have h2 : 0 < r - (M - Real.sqrt (M ^ 2 - a ^ 2 * Real.cos (x 2) ^ 2)) := by linarith
        exact mul_neg_of_neg_of_pos h1 h2
      have heq : -(1 - 2 * M * r / kerrSigma a r (x 2)) =
          -(kerrSigma a r (x 2) - 2 * M * r) / kerrSigma a r (x 2) := by
        field_simp [hSgpos.ne']
      rw [heq]
      exact div_pos (by linarith) hSgpos
    exact ⟨hmem, hg00_pos⟩
  · have herg_pos : 0 < kerrErgosphere M a (x 2) := by linarith
    have hSgpos : 0 < kerrSigma a (kerrErgosphere M a (x 2)) (x 2) := by
      unfold kerrSigma; nlinarith [sq_nonneg (a * Real.cos (x 2))]
    simp only [kerrMetric, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.val_zero]
    have h0 := hfac_erg (kerrErgosphere M a (x 2))
    rw [sub_self, zero_mul] at h0
    field_simp [hSgpos.ne']
    linarith
  · intro r hr_gt
    have hr_pos : 0 < r := by linarith
    have hSgpos : 0 < kerrSigma a r (x 2) := by
      unfold kerrSigma; nlinarith [sq_nonneg (a * Real.cos (x 2))]
    simp only [kerrMetric, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.val_zero]
    have hsub : 0 < kerrSigma a r (x 2) - 2 * M * r := by
      rw [hfac_erg r]
      have h1 : 0 < r - kerrErgosphere M a (x 2) := by linarith
      have h2 : 0 < r - (M - Real.sqrt (M ^ 2 - a ^ 2 * Real.cos (x 2) ^ 2)) := by linarith
      exact mul_pos h1 h2
    have heq : -(1 - 2 * M * r / kerrSigma a r (x 2)) =
        -(kerrSigma a r (x 2) - 2 * M * r) / kerrSigma a r (x 2) := by
      field_simp [hSgpos.ne']
    rw [heq]
    exact div_neg_of_neg_of_pos (by linarith) hSgpos

theorem kerr_4d_rotating_witness :
    let x : Coord4 := ![0, 5, Real.pi / 2, 0]
    x ∈ kerrDomain 2 1 ∧
    (kerrMetric 2 1 x).det = -625 ∧
    IsLorentzianMetricAt (kerrMetric 2 1 x) ∧
    ricciMatrix (kerrMetric 2 1) x = 0 ∧
    scalarCurvature (kerrMetric 2 1) x = 0 ∧
    einsteinMatrix (kerrMetric 2 1) x = 0 ∧
    kerrMetric 2 1 x 0 3 = -(4 / 5) ∧
    kerrMetric 2 1 x 0 3 ≠ 0 ∧
    riemann (kerrMetric 2 1) 1 2 1 2 x = -(2 / 5) ∧
    riemann (kerrMetric 2 1) 1 2 1 2 x ≠ 0 := by
  intro x
  have hcos : Real.cos (x 2) = 0 := by simp [x, Real.cos_pi_div_two]
  have hsin : Real.sin (x 2) = 1 := by simp [x, Real.sin_pi_div_two]
  have hSg : kerrSigma 1 (x 1) (x 2) = 25 := by
    unfold kerrSigma; rw [hcos]; simp [x]; norm_num
  have hΔ : kerrDelta 2 1 (x 1) = 6 := by
    unfold kerrDelta; simp [x]; norm_num
  have hx : x ∈ kerrDomain 2 1 := by
    refine ⟨by rw [hSg]; norm_num, by rw [hΔ]; norm_num, by rw [hsin]; norm_num⟩
  have hdet : (kerrMetric 2 1 x).det = -625 := by
    rw [(kerrMetric_det 2 1 hx).1, hSg, hsin]; norm_num
  have hlor := kerrMetric_isLorentzian 2 1 hx
  obtain ⟨hric, hsc, hein⟩ := kerr_vacuum_einstein 2 1 hx
  have hg03 : kerrMetric 2 1 x 0 3 = -(4 / 5) := by
    simp only [kerrMetric, Matrix.of_apply, Fin.val_zero, fin4_val_three]
    rw [hSg, hsin]; simp [x]; norm_num
  have hR1212 : riemann (kerrMetric 2 1) 1 2 1 2 x = -(2 / 5) := by
    have h := riemann_kerr_1212 2 1 hx
    rw [hSg, hcos] at h
    simp [x] at h
    linarith
  exact ⟨hx, hdet, hlor, hric, hsc, hein, hg03, by rw [hg03]; norm_num,
    hR1212, by rw [hR1212]; norm_num⟩

end HorizonAndErgosphere

end PhysProof.Physics.Gravity.KerrVacuum

namespace PhysProof.Physics.Gravity.KerrVacuum
assert_no_sorry kerrDomain_isOpen
assert_no_sorry kerrMetric_symm
assert_no_sorry kerrH_det
assert_no_sorry kerrMetric_det
assert_no_sorry kerrMetric_mul_inv
assert_no_sorry kerrMetric_inv_eq
assert_no_sorry kerrH_mul_inv
assert_no_sorry kerrMetric_zero_spin_eq_schwarzschild
assert_no_sorry kerrMetric_isLorentzian
assert_no_sorry christoffel_kerr
assert_no_sorry riemann_kerr_1212
assert_no_sorry riemann_kerr_2121
assert_no_sorry kerr_vacuum_einstein
assert_no_sorry kerr_horizon_rigid_rotation
assert_no_sorry kerr_killing_horizon_null
assert_no_sorry kerr_ergosphere_spacelike_time_killing
assert_no_sorry kerr_4d_rotating_witness
assert_pure_kernel kerrDomain_isOpen
assert_pure_kernel kerrMetric_symm
assert_pure_kernel kerrH_det
assert_pure_kernel kerrMetric_det
assert_pure_kernel kerrMetric_mul_inv
assert_pure_kernel kerrMetric_inv_eq
assert_pure_kernel kerrH_mul_inv
assert_pure_kernel kerrMetric_zero_spin_eq_schwarzschild
assert_pure_kernel kerrMetric_isLorentzian
assert_pure_kernel christoffel_kerr
assert_pure_kernel riemann_kerr_1212
assert_pure_kernel riemann_kerr_2121
assert_pure_kernel kerr_vacuum_einstein
assert_pure_kernel kerr_horizon_rigid_rotation
assert_pure_kernel kerr_killing_horizon_null
assert_pure_kernel kerr_ergosphere_spacelike_time_killing
assert_pure_kernel kerr_4d_rotating_witness
end PhysProof.Physics.Gravity.KerrVacuum
