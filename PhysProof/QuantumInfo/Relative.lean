import PhysProof.QuantumInfo.Channel
import PhysProof.QuantumInfo.VonNeumann
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Quantum Relative Entropy and Lieb Concavity — Lieb concavity and Umegaki joint convexity. -/

set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

noncomputable section

open scoped BigOperators ComplexOrder Matrix MatrixOrder Kronecker RealInnerProductSpace

section ParallelSumConcavity

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem posDef_dot_pos {M : Matrix n n ℂ} (hM : M.PosDef) {x : n → ℂ} (hx : x ≠ 0) :
    0 < star x ⬝ᵥ M.mulVec x :=
  (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hx

omit [DecidableEq n] in
theorem posSemidef_dot_nonneg {M : Matrix n n ℂ} (hM : M.PosSemidef) (x : n → ℂ) :
    0 ≤ star x ⬝ᵥ M.mulVec x :=
  (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 x

theorem unitary_mul_conj (U : 𝐔[n]) : U.val * U.valᴴ = 1 :=
  Unitary.coe_mul_star_self U

theorem unitary_conj_mul (U : 𝐔[n]) : U.valᴴ * U.val = 1 :=
  Unitary.coe_star_mul_self U

theorem unitary_row_sq (U : 𝐔[n]) (i : n) : ∑ j : n, ‖U.val i j‖ ^ 2 = 1 := by
  have h := congrFun₂ (unitary_mul_conj U) i i
  have hre := congrArg Complex.re h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hre
  have hterm : ∀ j : n, (U.val i j * star (U.val i j)).re = ‖U.val i j‖ ^ 2 := fun j => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simpa only [Complex.re_sum, hterm, Complex.one_re] using hre

theorem unitary_col_sq (U : 𝐔[n]) (j : n) : ∑ i : n, ‖U.val i j‖ ^ 2 = 1 := by
  have h := congrFun₂ (unitary_conj_mul U) j j
  have hre := congrArg Complex.re h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hre
  have hterm : ∀ i : n, (star (U.val i j) * U.val i j).re = ‖U.val i j‖ ^ 2 := fun i => by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  simpa only [Complex.re_sum, hterm, Complex.one_re] using hre

theorem posDef_conj_unitary {D : Matrix n n ℂ} (hD : D.PosDef) (U : 𝐔[n]) :
    (U.val * D * U.valᴴ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hD.isHermitian.eq, Matrix.mul_assoc]
  · have hne : U.valᴴ.mulVec x ≠ 0 := by
      intro hz
      have hx0 : x = 0 := by
        calc x = (1 : Matrix n n ℂ).mulVec x := (Matrix.one_mulVec x).symm
          _ = (U.val * U.valᴴ).mulVec x := by rw [unitary_mul_conj U]
          _ = U.val.mulVec (U.valᴴ.mulVec x) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hz, Matrix.mulVec_zero]
      exact hx hx0
    have hq : star x ⬝ᵥ (U.val * D * U.valᴴ).mulVec x =
        star (U.valᴴ.mulVec x) ⬝ᵥ D.mulVec (U.valᴴ.mulVec x) := by
      calc star x ⬝ᵥ (U.val * D * U.valᴴ).mulVec x
        _ = star x ⬝ᵥ (U.val * (D * U.valᴴ)).mulVec x := by rw [Matrix.mul_assoc]
        _ = star x ⬝ᵥ U.val.mulVec (D.mulVec (U.valᴴ.mulVec x)) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (star x ᵥ* U.val) ⬝ᵥ D.mulVec (U.valᴴ.mulVec x) := Matrix.dotProduct_mulVec _ _ _
        _ = star (U.valᴴ.mulVec x) ⬝ᵥ D.mulVec (U.valᴴ.mulVec x) := by
            rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [hq]
    exact posDef_dot_pos hD hne

theorem posDef_isUnit {M : Matrix n n ℂ} (hM : M.PosDef) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨x, hx0, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpos := posDef_dot_pos hM hx0
  rw [hMx, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

theorem posDef_inv_mul {M : Matrix n n ℂ} (hM : M.PosDef) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp (posDef_isUnit hM))

theorem posDef_mul_inv {M : Matrix n n ℂ} (hM : M.PosDef) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp (posDef_isUnit hM))

theorem posDef_inv_hermitian {M : Matrix n n ℂ} (hM : M.PosDef) : M⁻¹ᴴ = M⁻¹ := by
  have hmul : M⁻¹ᴴ * M = 1 := by
    have h1 := congrArg Matrix.conjTranspose (posDef_mul_inv hM)
    rw [Matrix.conjTranspose_mul, hM.isHermitian.eq, Matrix.conjTranspose_one] at h1
    exact h1
  calc M⁻¹ᴴ = M⁻¹ᴴ * 1 := (Matrix.mul_one _).symm
    _ = M⁻¹ᴴ * (M * M⁻¹) := by rw [posDef_mul_inv hM]
    _ = (M⁻¹ᴴ * M) * M⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = M⁻¹ := by rw [hmul, Matrix.one_mul]

theorem posDef_inv {M : Matrix n n ℂ} (hM : M.PosDef) : M⁻¹.PosDef := by
  have hH : M⁻¹ᴴ = M⁻¹ := posDef_inv_hermitian hM
  have h1 : M⁻¹ = M⁻¹ * M * M⁻¹ᴴ := by
    rw [hH, posDef_inv_mul hM, Matrix.one_mul]
  rw [h1, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hM.isHermitian.eq, Matrix.mul_assoc]
  · have hne : M⁻¹ᴴ.mulVec x ≠ 0 := by
      intro hz
      rw [hH] at hz
      have hx' : x = 0 := by
        calc x = (1 : Matrix n n ℂ).mulVec x := (Matrix.one_mulVec x).symm
          _ = (M * M⁻¹).mulVec x := by rw [posDef_mul_inv hM]
          _ = M.mulVec (M⁻¹.mulVec x) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hz, Matrix.mulVec_zero]
      exact hx hx'
    have hq : star x ⬝ᵥ (M⁻¹ * M * M⁻¹ᴴ).mulVec x =
        star (M⁻¹ᴴ.mulVec x) ⬝ᵥ M.mulVec (M⁻¹ᴴ.mulVec x) := by
      calc star x ⬝ᵥ (M⁻¹ * M * M⁻¹ᴴ).mulVec x
        _ = star x ⬝ᵥ (M⁻¹ * (M * M⁻¹ᴴ)).mulVec x := by rw [Matrix.mul_assoc]
        _ = star x ⬝ᵥ M⁻¹.mulVec (M.mulVec (M⁻¹ᴴ.mulVec x)) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (star x ᵥ* M⁻¹) ⬝ᵥ M.mulVec (M⁻¹ᴴ.mulVec x) := Matrix.dotProduct_mulVec _ _ _
        _ = star (M⁻¹ᴴ.mulVec x) ⬝ᵥ M.mulVec (M⁻¹ᴴ.mulVec x) := by
            rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [hq]
    exact posDef_dot_pos hM hne

theorem posDef_smul {M : Matrix n n ℂ} (hM : M.PosDef) {t : ℝ} (ht : 0 < t) :
    ((t : ℂ) • M).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      hM.isHermitian.eq]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos (Complex.zero_lt_real.mpr ht) (posDef_dot_pos hM hx)

theorem posDef_add {M N : Matrix n n ℂ} (hM : M.PosDef) (hN : N.PosDef) :
    (M + N).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hM.isHermitian.add hN.isHermitian, fun x hx => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_pos (posDef_dot_pos hM hx) (posDef_dot_pos hN hx)

theorem posDef_convex_comb {M₁ M₂ : Matrix n n ℂ} (h1 : M₁.PosDef) (h2 : M₂.PosDef)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ((s : ℂ) • M₁ + ((1 - s : ℝ) : ℂ) • M₂).PosDef := by
  by_cases h0 : s = 0
  · subst h0; simpa using h2
  · by_cases h1' : s = 1
    · subst h1'; simpa using h1
    · exact posDef_add (posDef_smul h1 (lt_of_le_of_ne hs0 (Ne.symm h0)))
        (posDef_smul h2 (sub_pos.mpr (lt_of_le_of_ne hs1 h1')))

omit [DecidableEq n] in
private theorem dotProduct_hermitian_re_symm {M : Matrix n n ℂ} (hM : M.IsHermitian)
    (u v : n → ℂ) :
    (star u ⬝ᵥ M.mulVec v).re = (star v ⬝ᵥ M.mulVec u).re := by
  have hstar : star (star u ⬝ᵥ M.mulVec v) = star (M.mulVec v) ⬝ᵥ u := by
    simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hconj : star (star u ⬝ᵥ M.mulVec v) = star v ⬝ᵥ M.mulVec u := by
    calc star (star u ⬝ᵥ M.mulVec v)
      _ = star (M.mulVec v) ⬝ᵥ u := hstar
      _ = (star v ᵥ* Mᴴ) ⬝ᵥ u := by rw [Matrix.star_mulVec]
      _ = (star v ᵥ* M) ⬝ᵥ u := by rw [hM.eq]
      _ = star v ⬝ᵥ M.mulVec u := (Matrix.dotProduct_mulVec _ _ _).symm
  have hre := congrArg Complex.re hconj
  simpa only [Complex.star_def, Complex.conj_re] using hre

private theorem parallel_sum_eq_left {M N : Matrix n n ℂ} (hM : M.PosDef) (hN : N.PosDef) :
    (M⁻¹ + N⁻¹)⁻¹ = M * (M + N)⁻¹ * N := by
  have hMN := posDef_add hM hN
  have hinv := posDef_add (posDef_inv hM) (posDef_inv hN)
  have hmul : (M⁻¹ + N⁻¹) * (M * (M + N)⁻¹ * N) = 1 := by
    calc (M⁻¹ + N⁻¹) * (M * (M + N)⁻¹ * N)
      _ = (M⁻¹ * M) * ((M + N)⁻¹ * N) + N⁻¹ * M * (M + N)⁻¹ * N := by
          rw [Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = (1 + N⁻¹ * M) * (M + N)⁻¹ * N := by
          rw [posDef_inv_mul hM, Matrix.one_mul, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul]
      _ = (N⁻¹ * N + N⁻¹ * M) * (M + N)⁻¹ * N := by rw [posDef_inv_mul hN]
      _ = N⁻¹ * ((M + N) * (M + N)⁻¹) * N := by
          rw [← Matrix.mul_add, add_comm N M]; simp only [Matrix.mul_assoc]
      _ = N⁻¹ * N := by rw [posDef_mul_inv hMN, Matrix.mul_one]
      _ = 1 := posDef_inv_mul hN
  calc (M⁻¹ + N⁻¹)⁻¹
    _ = (M⁻¹ + N⁻¹)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (M⁻¹ + N⁻¹)⁻¹ * ((M⁻¹ + N⁻¹) * (M * (M + N)⁻¹ * N)) := by rw [hmul]
    _ = ((M⁻¹ + N⁻¹)⁻¹ * (M⁻¹ + N⁻¹)) * (M * (M + N)⁻¹ * N) := (Matrix.mul_assoc _ _ _).symm
    _ = M * (M + N)⁻¹ * N := by rw [posDef_inv_mul hinv, Matrix.one_mul]

private theorem parallel_sum_eq_right {M N : Matrix n n ℂ} (hM : M.PosDef) (hN : N.PosDef) :
    (M⁻¹ + N⁻¹)⁻¹ = N * (M + N)⁻¹ * M := by
  rw [add_comm M⁻¹ N⁻¹, parallel_sum_eq_left hN hM, add_comm N M]

private theorem parallel_sum_variational_le {M N : Matrix n n ℂ} (hM : M.PosDef) (hN : N.PosDef)
    (v u : n → ℂ) :
    (star v ⬝ᵥ (M⁻¹ + N⁻¹)⁻¹.mulVec v).re ≤
      (star u ⬝ᵥ M.mulVec u).re + (star (v - u) ⬝ᵥ N.mulVec (v - u)).re := by
  let hMN := posDef_add hM hN
  let u₀ : n → ℂ := ((M + N)⁻¹ * N).mulVec v
  let p : n → ℂ := (M⁻¹ + N⁻¹)⁻¹.mulVec v
  have hMu0 : M.mulVec u₀ = p := by
    simp only [u₀, p, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← parallel_sum_eq_left hM hN]
  have hvu0 : v - u₀ = ((M + N)⁻¹ * M).mulVec v := by
    have hsum : (M + N)⁻¹ * N + (M + N)⁻¹ * M = 1 := by
      rw [← Matrix.mul_add, add_comm N M, posDef_inv_mul hMN]
    have h1 : ((M + N)⁻¹ * N).mulVec v + ((M + N)⁻¹ * M).mulVec v = v := by
      rw [← Matrix.add_mulVec, hsum, Matrix.one_mulVec]
    exact eq_sub_of_add_eq' h1 |>.symm |>.trans (by simp)
  have hNvu0 : N.mulVec (v - u₀) = p := by
    rw [hvu0, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← parallel_sum_eq_right hM hN]
  have hnn1 : 0 ≤ (star (u - u₀) ⬝ᵥ M.mulVec (u - u₀)).re :=
    (Complex.le_def.mp (posSemidef_dot_nonneg hM.posSemidef (u - u₀))).1
  have hnn2 : 0 ≤ (star ((v - u) - (v - u₀)) ⬝ᵥ N.mulVec ((v - u) - (v - u₀))).re :=
    (Complex.le_def.mp (posSemidef_dot_nonneg hN.posSemidef ((v - u) - (v - u₀)))).1
  have hexp1 : (star (u - u₀) ⬝ᵥ M.mulVec (u - u₀)).re =
      (star u ⬝ᵥ M.mulVec u).re - 2 * (star u ⬝ᵥ p).re + (star u₀ ⬝ᵥ p).re := by
    have hsub : star (u - u₀) ⬝ᵥ M.mulVec (u - u₀) =
        star u ⬝ᵥ M.mulVec u - star u ⬝ᵥ M.mulVec u₀ - star u₀ ⬝ᵥ M.mulVec u +
          star u₀ ⬝ᵥ M.mulVec u₀ := by
      simp only [star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
      ring
    have hre := congrArg Complex.re hsub
    simp only [Complex.add_re, Complex.sub_re] at hre
    rw [hre, dotProduct_hermitian_re_symm hM.isHermitian u₀ u, hMu0]
    ring
  have hexp2 : (star ((v - u) - (v - u₀)) ⬝ᵥ N.mulVec ((v - u) - (v - u₀))).re =
      (star (v - u) ⬝ᵥ N.mulVec (v - u)).re - 2 * (star (v - u) ⬝ᵥ p).re +
        (star (v - u₀) ⬝ᵥ p).re := by
    have hsub : star ((v - u) - (v - u₀)) ⬝ᵥ N.mulVec ((v - u) - (v - u₀)) =
        star (v - u) ⬝ᵥ N.mulVec (v - u) - star (v - u) ⬝ᵥ N.mulVec (v - u₀) -
          star (v - u₀) ⬝ᵥ N.mulVec (v - u) + star (v - u₀) ⬝ᵥ N.mulVec (v - u₀) := by
      simp only [star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
      ring
    have hre := congrArg Complex.re hsub
    simp only [Complex.add_re, Complex.sub_re] at hre
    rw [hre, dotProduct_hermitian_re_symm hN.isHermitian (v - u₀) (v - u), hNvu0]
    ring
  have hcomb1 : (star u ⬝ᵥ p).re + (star (v - u) ⬝ᵥ p).re = (star v ⬝ᵥ p).re := by
    have h : star u ⬝ᵥ p + star (v - u) ⬝ᵥ p = star v ⬝ᵥ p := by
      rw [← add_dotProduct, ← star_add, add_sub_cancel]
    have hre := congrArg Complex.re h
    simpa only [Complex.add_re] using hre
  have hcomb2 : (star u₀ ⬝ᵥ p).re + (star (v - u₀) ⬝ᵥ p).re = (star v ⬝ᵥ p).re := by
    have h : star u₀ ⬝ᵥ p + star (v - u₀) ⬝ᵥ p = star v ⬝ᵥ p := by
      rw [← add_dotProduct, ← star_add, add_sub_cancel]
    have hre := congrArg Complex.re h
    simpa only [Complex.add_re] using hre
  linarith

private theorem parallel_sum_variational_eq {M N : Matrix n n ℂ} (hM : M.PosDef) (hN : N.PosDef)
    (v : n → ℂ) :
    let u := ((M + N)⁻¹ * N).mulVec v
    (star v ⬝ᵥ (M⁻¹ + N⁻¹)⁻¹.mulVec v).re =
      (star u ⬝ᵥ M.mulVec u).re + (star (v - u) ⬝ᵥ N.mulVec (v - u)).re := by
  intro u
  let hMN := posDef_add hM hN
  let p : n → ℂ := (M⁻¹ + N⁻¹)⁻¹.mulVec v
  have hMu : M.mulVec u = p := by
    simp only [u, p, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← parallel_sum_eq_left hM hN]
  have hvu : v - u = ((M + N)⁻¹ * M).mulVec v := by
    have hsum : (M + N)⁻¹ * N + (M + N)⁻¹ * M = 1 := by
      rw [← Matrix.mul_add, add_comm N M, posDef_inv_mul hMN]
    have h1 : ((M + N)⁻¹ * N).mulVec v + ((M + N)⁻¹ * M).mulVec v = v := by
      rw [← Matrix.add_mulVec, hsum, Matrix.one_mulVec]
    exact eq_sub_of_add_eq' h1 |>.symm |>.trans (by simp)
  have hNvu : N.mulVec (v - u) = p := by
    rw [hvu, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← parallel_sum_eq_right hM hN]
  rw [hMu, hNvu]
  have h : star u ⬝ᵥ p + star (v - u) ⬝ᵥ p = star v ⬝ᵥ p := by
    rw [← add_dotProduct, ← star_add, add_sub_cancel]
  have hre := congrArg Complex.re h
  simpa only [Complex.add_re] using hre.symm

theorem parallel_sum_quad_concave {M₁ M₂ N₁ N₂ : Matrix n n ℂ}
    (hM1 : M₁.PosDef) (hM2 : M₂.PosDef) (hN1 : N₁.PosDef) (hN2 : N₂.PosDef)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (v : n → ℂ) :
    let M := (s : ℂ) • M₁ + ((1 - s : ℝ) : ℂ) • M₂
    let N := (s : ℂ) • N₁ + ((1 - s : ℝ) : ℂ) • N₂
    s * (star v ⬝ᵥ (M₁⁻¹ + N₁⁻¹)⁻¹.mulVec v).re +
      (1 - s) * (star v ⬝ᵥ (M₂⁻¹ + N₂⁻¹)⁻¹.mulVec v).re ≤
      (star v ⬝ᵥ (M⁻¹ + N⁻¹)⁻¹.mulVec v).re := by
  intro M N
  have hM : M.PosDef := posDef_convex_comb hM1 hM2 hs0 hs1
  have hN : N.PosDef := posDef_convex_comb hN1 hN2 hs0 hs1
  let u : n → ℂ := ((M + N)⁻¹ * N).mulVec v
  have h1 := parallel_sum_variational_le hM1 hN1 v u
  have h2 := parallel_sum_variational_le hM2 hN2 v u
  have heq := parallel_sum_variational_eq hM hN v
  have hlinM : (star u ⬝ᵥ M.mulVec u).re =
      s * (star u ⬝ᵥ M₁.mulVec u).re + (1 - s) * (star u ⬝ᵥ M₂.mulVec u).re := by
    simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hlinN : (star (v - u) ⬝ᵥ N.mulVec (v - u)).re =
      s * (star (v - u) ⬝ᵥ N₁.mulVec (v - u)).re +
        (1 - s) * (star (v - u) ⬝ᵥ N₂.mulVec (v - u)).re := by
    simp only [N, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hcomb : s * ((star u ⬝ᵥ M₁.mulVec u).re + (star (v - u) ⬝ᵥ N₁.mulVec (v - u)).re) +
      (1 - s) * ((star u ⬝ᵥ M₂.mulVec u).re + (star (v - u) ⬝ᵥ N₂.mulVec (v - u)).re) =
      (star v ⬝ᵥ (M⁻¹ + N⁻¹)⁻¹.mulVec v).re := by
    rw [heq, hlinM, hlinN]
    ring
  have hs1' : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  nlinarith

end ParallelSumConcavity

private theorem dot_unitary_diag_apply {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix m m ℂ) (f : m → ℂ) (v : m → ℂ) :
    star v ⬝ᵥ (U * Matrix.diagonal f * Uᴴ).mulVec v =
      star (Uᴴ.mulVec v) ⬝ᵥ (Matrix.diagonal f).mulVec (Uᴴ.mulVec v) := by
  calc star v ⬝ᵥ (U * Matrix.diagonal f * Uᴴ).mulVec v
    _ = star v ⬝ᵥ (U * (Matrix.diagonal f * Uᴴ)).mulVec v := by rw [Matrix.mul_assoc]
    _ = star v ⬝ᵥ U.mulVec ((Matrix.diagonal f).mulVec (Uᴴ.mulVec v)) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = (star v ᵥ* U) ⬝ᵥ (Matrix.diagonal f).mulVec (Uᴴ.mulVec v) :=
        Matrix.dotProduct_mulVec _ _ _
    _ = star (Uᴴ.mulVec v) ⬝ᵥ (Matrix.diagonal f).mulVec (Uᴴ.mulVec v) := by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]

theorem trace_conj_diag_mul_diag {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) (f g : m → ℝ) :
    (Mᴴ * Matrix.diagonal (fun i => (f i : ℂ)) * M * Matrix.diagonal (fun j => (g j : ℂ))).trace =
      ∑ i : m, ∑ j : m, ((‖M i j‖ ^ 2 * (f i * g j) : ℝ) : ℂ) := by
  have h1 : (Mᴴ * Matrix.diagonal (fun i => (f i : ℂ)) * M * Matrix.diagonal (fun j => (g j : ℂ))).trace =
      ∑ j : m, ∑ i : m, star (M i j) * (f i : ℂ) * M i j * (g j : ℂ) := by
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hnorm : star (M i j) * M i j = ((‖M i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  calc star (M i j) * (f i : ℂ) * M i j * (g j : ℂ)
    _ = (star (M i j) * M i j) * ((f i : ℂ) * (g j : ℂ)) := by ring
    _ = ((‖M i j‖ ^ 2 * (f i * g j) : ℝ) : ℂ) := by
        rw [hnorm, ← Complex.ofReal_mul, ← Complex.ofReal_mul]

theorem trace_diag_mul_diag_conj {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) (f g : m → ℝ) :
    (Matrix.diagonal (fun i => (f i : ℂ)) * M * Matrix.diagonal (fun j => (g j : ℂ)) * Mᴴ).trace =
      ∑ i : m, ∑ j : m, ((‖M i j‖ ^ 2 * (f i * g j) : ℝ) : ℂ) := by
  have h1 : (Matrix.diagonal (fun i => (f i : ℂ)) * M * Matrix.diagonal (fun j => (g j : ℂ)) * Mᴴ).trace =
      ∑ i : m, ∑ j : m, (f i : ℂ) * M i j * (g j : ℂ) * star (M i j) := by
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply]
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hnorm : M i j * star (M i j) = ((‖M i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc (f i : ℂ) * M i j * (g j : ℂ) * star (M i j)
    _ = (M i j * star (M i j)) * ((f i : ℂ) * (g j : ℂ)) := by ring
    _ = ((‖M i j‖ ^ 2 * (f i * g j) : ℝ) : ℂ) := by
        rw [hnorm, ← Complex.ofReal_mul, ← Complex.ofReal_mul]

section LiebConcavity

variable {d : Type*} [Fintype d] [DecidableEq d]

private def L_op (A : Matrix d d ℂ) : Matrix (d × d) (d × d) ℂ :=
  A ⊗ₖ (1 : Matrix d d ℂ)

private def R_op (B : Matrix d d ℂ) : Matrix (d × d) (d × d) ℂ :=
  (1 : Matrix d d ℂ) ⊗ₖ Bᵀ

private theorem posDef_transpose {B : Matrix d d ℂ} (hB : B.PosDef) : Bᵀ.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    simpa [Matrix.conjTranspose_apply] using congrFun₂ hB.isHermitian.eq j i
  · have hq : star x ⬝ᵥ Bᵀ.mulVec x = star (star x) ⬝ᵥ B.mulVec (star x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hne : star x ≠ 0 := fun hz => hx (by simpa using congrArg star hz)
    rw [hq]
    exact posDef_dot_pos hB hne

private theorem posDef_kronecker {A B : Matrix d d ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    (A ⊗ₖ B).PosDef := by
  let W : 𝐔[d × d] := ⟨hA.isHermitian.eigenvectorUnitary.val ⊗ₖ hB.isHermitian.eigenvectorUnitary.val,
    Matrix.kronecker_mem_unitary hA.isHermitian.eigenvectorUnitary.2 hB.isHermitian.eigenvectorUnitary.2⟩
  let D : Matrix (d × d) (d × d) ℂ := Matrix.diagonal fun p : d × d =>
    ((hA.isHermitian.eigenvalues p.1 * hB.isHermitian.eigenvalues p.2 : ℝ) : ℂ)
  have h1 : A ⊗ₖ B = W.val * D * W.valᴴ := by
    have hsA : A = hA.isHermitian.eigenvectorUnitary.val *
        Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) *
        hA.isHermitian.eigenvectorUnitary.valᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hA.isHermitian.spectral_theorem
    have hsB : B = hB.isHermitian.eigenvectorUnitary.val *
        Matrix.diagonal (fun j => (hB.isHermitian.eigenvalues j : ℂ)) *
        hB.isHermitian.eigenvectorUnitary.valᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hB.isHermitian.spectral_theorem
    conv_lhs => rw [hsA, hsB]
    have hW : W.val = hA.isHermitian.eigenvectorUnitary.val ⊗ₖ hB.isHermitian.eigenvectorUnitary.val := rfl
    rw [hW, Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
    congr 2
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [D, Matrix.kronecker_apply, Matrix.diagonal_apply, Prod.mk.injEq]
    by_cases h1' : i = k <;> by_cases h2' : j = l <;> simp [h1', h2']
  have hD : D.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro ⟨i, j⟩
    exact Complex.zero_lt_real.mpr (mul_pos (hA.eigenvalues_pos i) (hB.eigenvalues_pos j))
  rw [h1]
  exact posDef_conj_unitary hD W

private theorem L_op_posDef {A : Matrix d d ℂ} (hA : A.PosDef) : (L_op A).PosDef :=
  posDef_kronecker hA Matrix.PosDef.one

private theorem R_op_posDef {B : Matrix d d ℂ} (hB : B.PosDef) : (R_op B).PosDef :=
  posDef_kronecker Matrix.PosDef.one (posDef_transpose hB)

private theorem parallel_sum_LR_apply (A B : HermitianMat d ℂ)
    (hA : A.mat.PosDef) (hB : B.mat.PosDef) {t : ℝ} (ht : 0 < t) (K : Matrix d d ℂ) :
    let vK : d × d → ℂ := fun p => K p.1 p.2
    (star vK ⬝ᵥ (((t : ℂ) • L_op A.mat)⁻¹ + (R_op B.mat)⁻¹)⁻¹.mulVec vK).re =
      ∑ i : d, ∑ j : d,
        ‖(A.H.eigenvectorUnitary.valᴴ * K * B.H.eigenvectorUnitary.val) i j‖ ^ 2 *
          (t * A.H.eigenvalues i * B.H.eigenvalues j /
            (t * A.H.eigenvalues i + B.H.eigenvalues j)) := by
  intro vK
  let UA := A.H.eigenvectorUnitary.val
  let UB := B.H.eigenvectorUnitary.val
  let UBbar : Matrix d d ℂ := UB.map (starRingEnd ℂ)
  have hUBbar_unit : UBbar ∈ 𝐔[d] := by
    rw [Matrix.mem_unitaryGroup_iff]
    have hU : UB * UBᴴ = 1 := unitary_mul_conj B.H.eigenvectorUnitary
    ext i j
    have hij := congrArg (starRingEnd ℂ) (congrFun₂ hU i j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, map_sum,
      map_mul, Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply] at hij
    have hite : (starRingEnd ℂ) (if i = j then (1 : ℂ) else 0) = if i = j then 1 else 0 := by
      by_cases h : i = j <;> simp [h]
    rw [hite] at hij
    simpa only [UBbar, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.map_apply, Matrix.one_apply, Complex.star_def, Complex.conj_conj] using hij
  let W : 𝐔[d × d] := ⟨UA ⊗ₖ UBbar, Matrix.kronecker_mem_unitary A.H.eigenvectorUnitary.2 hUBbar_unit⟩
  have hspecA : A.mat = UA * Matrix.diagonal (fun i => (A.H.eigenvalues i : ℂ)) * UAᴴ := by
    simpa [UA, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      A.H.spectral_theorem
  have hspecB : B.mat = UB * Matrix.diagonal (fun j => (B.H.eigenvalues j : ℂ)) * UBᴴ := by
    simpa [UB, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      B.H.spectral_theorem
  have hspecBt : B.matᵀ = UBbar * Matrix.diagonal (fun j => (B.H.eigenvalues j : ℂ)) * UBbarᴴ := by
    have h1 : B.matᵀ = B.mat.map (starRingEnd ℂ) := by
      ext i j
      have h := congrFun₂ B.H.eq j i
      simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply,
        Complex.star_def] using h.symm
    rw [h1]
    conv_lhs => rw [hspecB]
    ext i j
    simp only [Matrix.map_apply]
    rw [Matrix.mul_apply, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal, Matrix.mul_diagonal, map_mul, map_mul,
      Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.conj_ofReal]
    simp only [UBbar, Matrix.map_apply]
  have hL : (t : ℂ) • L_op A.mat =
      W.val * Matrix.diagonal (fun p : d × d => ((t * A.H.eigenvalues p.1 : ℝ) : ℂ)) * W.valᴴ := by
    have hW : W.val = UA ⊗ₖ UBbar := rfl
    rw [hW, Matrix.conjTranspose_kronecker, L_op]
    conv_lhs => rw [hspecA]
    have h1 : (1 : Matrix d d ℂ) = UBbar * (1 : Matrix d d ℂ) * UBbarᴴ := by
      rw [Matrix.mul_one, unitary_mul_conj ⟨UBbar, hUBbar_unit⟩]
    conv_lhs => rw [h1]
    rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.kronecker_apply, Matrix.diagonal_apply,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases h1' : i = k <;> by_cases h2' : j = l <;> simp [h1', h2']
  have hR : R_op B.mat =
      W.val * Matrix.diagonal (fun p : d × d => (B.H.eigenvalues p.2 : ℂ)) * W.valᴴ := by
    have hW : W.val = UA ⊗ₖ UBbar := rfl
    rw [hW, Matrix.conjTranspose_kronecker, R_op, hspecBt]
    have h1 : (1 : Matrix d d ℂ) = UA * (1 : Matrix d d ℂ) * UAᴴ := by
      rw [Matrix.mul_one, unitary_mul_conj A.H.eigenvectorUnitary]
    conv_lhs => rw [h1]
    rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
    congr 2
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [Matrix.kronecker_apply, Matrix.diagonal_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1' : i = k <;> by_cases h2' : j = l <;> simp [h1', h2']
  let lam : d × d → ℝ := fun p =>
    t * A.H.eigenvalues p.1 * B.H.eigenvalues p.2 /
      (t * A.H.eigenvalues p.1 + B.H.eigenvalues p.2)
  have hP : (((t : ℂ) • L_op A.mat)⁻¹ + (R_op B.mat)⁻¹)⁻¹ =
      W.val * Matrix.diagonal (fun p : d × d => (lam p : ℂ)) * W.valᴴ := by
    have hconj_inv : ∀ (f : d × d → ℝ), (∀ p, 0 < f p) →
        (W.val * Matrix.diagonal (fun p => (f p : ℂ)) * W.valᴴ)⁻¹ =
          W.val * Matrix.diagonal (fun p => ((f p)⁻¹ : ℂ)) * W.valᴴ := fun f hf => by
      have hd : (Matrix.diagonal (fun p => (f p : ℂ))).PosDef :=
        Matrix.posDef_diagonal_iff.mpr fun p => Complex.zero_lt_real.mpr (hf p)
      have hpd : (W.val * Matrix.diagonal (fun p => (f p : ℂ)) * W.valᴴ).PosDef :=
        posDef_conj_unitary hd W
      have hmul : (W.val * Matrix.diagonal (fun p => (f p : ℂ)) * W.valᴴ) *
          (W.val * Matrix.diagonal (fun p => ((f p)⁻¹ : ℂ)) * W.valᴴ) = 1 := by
        have h1 : (W.val * Matrix.diagonal (fun p => (f p : ℂ)) * W.valᴴ) *
            (W.val * Matrix.diagonal (fun p => ((f p)⁻¹ : ℂ)) * W.valᴴ) =
            W.val * (Matrix.diagonal (fun p => (f p : ℂ)) *
              ((W.valᴴ * W.val) * Matrix.diagonal (fun p => ((f p)⁻¹ : ℂ)))) * W.valᴴ := by
          simp only [Matrix.mul_assoc]
        rw [h1, unitary_conj_mul W, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
        have hd1 : Matrix.diagonal (fun p => (f p : ℂ) * ((f p)⁻¹ : ℂ)) = 1 := by
          ext p q
          simp only [Matrix.diagonal_apply, Matrix.one_apply]
          split_ifs with h
          · exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hf p).ne')
          · rfl
        rw [hd1, Matrix.mul_one, unitary_mul_conj W]
      calc (W.val * Matrix.diagonal (fun p => (f p : ℂ)) * W.valᴴ)⁻¹
        _ = (W.val * Matrix.diagonal (fun p => (f p : ℂ)) * W.valᴴ)⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = (W.val * Matrix.diagonal (fun p => (f p : ℂ)) * W.valᴴ)⁻¹ *
              ((W.val * Matrix.diagonal (fun p => (f p : ℂ)) * W.valᴴ) *
                (W.val * Matrix.diagonal (fun p => ((f p)⁻¹ : ℂ)) * W.valᴴ)) := by rw [hmul]
        _ = ((W.val * Matrix.diagonal (fun p => (f p : ℂ)) * W.valᴴ)⁻¹ *
              (W.val * Matrix.diagonal (fun p => (f p : ℂ)) * W.valᴴ)) *
              (W.val * Matrix.diagonal (fun p => ((f p)⁻¹ : ℂ)) * W.valᴴ) :=
              (Matrix.mul_assoc _ _ _).symm
        _ = W.val * Matrix.diagonal (fun p => ((f p)⁻¹ : ℂ)) * W.valᴴ := by
            rw [posDef_inv_mul hpd, Matrix.one_mul]
    rw [hL, hR]
    rw [hconj_inv (fun p => t * A.H.eigenvalues p.1) (fun p => mul_pos ht (hA.eigenvalues_pos p.1)),
      hconj_inv (fun p => B.H.eigenvalues p.2) (fun p => hB.eigenvalues_pos p.2)]
    have hadd : W.val * Matrix.diagonal (fun p => (((t * A.H.eigenvalues p.1 : ℝ) : ℂ))⁻¹) * W.valᴴ +
        W.val * Matrix.diagonal (fun p => ((B.H.eigenvalues p.2 : ℂ))⁻¹) * W.valᴴ =
        W.val * Matrix.diagonal (fun p => (((t * A.H.eigenvalues p.1)⁻¹ +
          (B.H.eigenvalues p.2)⁻¹ : ℝ) : ℂ)) * W.valᴴ := by
      rw [← Matrix.add_mul, ← Matrix.mul_add]
      congr 2
      ext p q
      simp only [Matrix.add_apply, Matrix.diagonal_apply, Complex.ofReal_add, Complex.ofReal_inv]
      split_ifs <;> simp
    rw [hadd]
    rw [hconj_inv (fun p => (t * A.H.eigenvalues p.1)⁻¹ + (B.H.eigenvalues p.2)⁻¹)
      (fun p => add_pos (inv_pos.mpr (mul_pos ht (hA.eigenvalues_pos p.1)))
        (inv_pos.mpr (hB.eigenvalues_pos p.2)))]
    congr 2
    ext p q
    simp only [Matrix.diagonal_apply]
    split_ifs with h
    · subst h
      have ha : 0 < t * A.H.eigenvalues p.1 := mul_pos ht (hA.eigenvalues_pos p.1)
      have hb : 0 < B.H.eigenvalues p.2 := hB.eigenvalues_pos p.2
      have hsc : ((t * A.H.eigenvalues p.1)⁻¹ + (B.H.eigenvalues p.2)⁻¹)⁻¹ = lam p := by
        simp only [lam]
        field_simp [ht.ne', (hA.eigenvalues_pos p.1).ne', hb.ne', (add_pos ha hb).ne']
        ring
      rw [← hsc, Complex.ofReal_inv]
    · rfl
  rw [hP, dot_unitary_diag_apply W.val (fun p : d × d => (lam p : ℂ)) vK]
  have hcoord : ∀ i j : d, (W.valᴴ.mulVec vK) (i, j) = (UAᴴ * K * UB) i j := fun i j => by
    simp only [W, Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Matrix.conjTranspose_apply,
      UBbar, Matrix.map_apply, Fintype.sum_prod_type, Matrix.mul_apply, Complex.star_def, vK]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, Complex.conj_conj]
    ring
  have hsum : star (W.valᴴ.mulVec vK) ⬝ᵥ (Matrix.diagonal (fun p : d × d => (lam p : ℂ))).mulVec
      (W.valᴴ.mulVec vK) =
      ∑ i : d, ∑ j : d, ((‖(UAᴴ * K * UB) i j‖ ^ 2 * lam (i, j) : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hcoord i j]
    have hnorm : star ((UAᴴ * K * UB) i j) * (UAᴴ * K * UB) i j =
        ((‖(UAᴴ * K * UB) i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    calc star ((UAᴴ * K * UB) i j) * ((lam (i, j) : ℂ) * (UAᴴ * K * UB) i j)
      _ = (star ((UAᴴ * K * UB) i j) * (UAᴴ * K * UB) i j) * (lam (i, j) : ℂ) := by ring
      _ = ((‖(UAᴴ * K * UB) i j‖ ^ 2 * lam (i, j) : ℝ) : ℂ) := by
          rw [hnorm, Complex.ofReal_mul]
  rw [hsum]
  simp only [Complex.re_sum, Complex.ofReal_re, lam, UA, UB]

theorem trace_rpow_conj_eq_sum (A B : HermitianMat d ℂ) (K : Matrix d d ℂ) (p q : ℝ) :
    (Kᴴ * (A ^ p).mat * K * (B ^ q).mat).trace.re =
      ∑ i : d, ∑ j : d,
        ‖(A.H.eigenvectorUnitary.valᴴ * K * B.H.eigenvectorUnitary.val) i j‖ ^ 2 *
          (A.H.eigenvalues i ^ p * B.H.eigenvalues j ^ q) := by
  let UA := A.H.eigenvectorUnitary.val
  let UB := B.H.eigenvectorUnitary.val
  have hA : (A ^ p).mat = UA * Matrix.diagonal (fun i => ((A.H.eigenvalues i ^ p : ℝ) : ℂ)) * UAᴴ := by
    rw [HermitianMat.rpow_def, HermitianMat.cfc_mat_eq]
  have hB : (B ^ q).mat = UB * Matrix.diagonal (fun j => ((B.H.eigenvalues j ^ q : ℝ) : ℂ)) * UBᴴ := by
    rw [HermitianMat.rpow_def, HermitianMat.cfc_mat_eq]
  let M := UAᴴ * K * UB
  have htr : (Kᴴ * (A ^ p).mat * K * (B ^ q).mat).trace =
      (Mᴴ * Matrix.diagonal (fun i => ((A.H.eigenvalues i ^ p : ℝ) : ℂ)) * M *
        Matrix.diagonal (fun j => ((B.H.eigenvalues j ^ q : ℝ) : ℂ))).trace := by
    rw [hA, hB]
    have hM : Mᴴ = UBᴴ * Kᴴ * UA := by
      simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have h1 : (Kᴴ * (UA * Matrix.diagonal (fun i => ((A.H.eigenvalues i ^ p : ℝ) : ℂ)) * UAᴴ) * K *
        (UB * Matrix.diagonal (fun j => ((B.H.eigenvalues j ^ q : ℝ) : ℂ)) * UBᴴ)).trace =
        (UBᴴ * (Kᴴ * (UA * Matrix.diagonal (fun i => ((A.H.eigenvalues i ^ p : ℝ) : ℂ)) * UAᴴ) * K *
          (UB * Matrix.diagonal (fun j => ((B.H.eigenvalues j ^ q : ℝ) : ℂ))))).trace := by
      rw [← Matrix.mul_assoc _ _ UBᴴ, Matrix.trace_mul_comm]
    rw [h1, hM]
    congr 1
    simp only [M, Matrix.mul_assoc]
  rw [htr, trace_conj_diag_mul_diag M (fun i => A.H.eigenvalues i ^ p) (fun j => B.H.eigenvalues j ^ q)]
  simp only [Complex.re_sum, Complex.ofReal_re, M, UA, UB]

private def liebConst (p : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), u ^ (-p) / (u + 1)

private theorem liebConst_integrable {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    MeasureTheory.IntegrableOn (fun u : ℝ => u ^ (-p) / (u + 1)) (Set.Ioi 0) := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  refine MeasureTheory.IntegrableOn.union ?_ ?_
  · have hdom : MeasureTheory.IntegrableOn (fun u : ℝ => u ^ (-p)) (Set.Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine ContinuousOn.div ?_ (continuousOn_id.add continuousOn_const) ?_
      · exact ContinuousOn.rpow_const continuousOn_id (fun u hu => Or.inl (ne_of_gt hu.1))
      · intro u hu; exact (add_pos hu.1 zero_lt_one).ne'
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 < u := hu.1
      rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hu0.le _) (add_pos hu0 zero_lt_one).le)]
      exact div_le_self (Real.rpow_nonneg hu0.le _) (by linarith)
  · have hdom : MeasureTheory.IntegrableOn (fun u : ℝ => u ^ (-(1 + p))) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.div ?_ (continuousOn_id.add continuousOn_const) ?_
      · exact ContinuousOn.rpow_const continuousOn_id (fun u hu => Or.inl (ne_of_gt (lt_trans zero_lt_one hu)))
      · intro u hu; exact (add_pos (lt_trans zero_lt_one hu) zero_lt_one).ne'
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := lt_trans zero_lt_one hu
      rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hu0.le _) (add_pos hu0 zero_lt_one).le)]
      have h1 : u ^ (-p) / (u + 1) ≤ u ^ (-p) / u :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hu0.le _) hu0 (by linarith)
      have h2 : u ^ (-p) / u = u ^ (-(1 + p)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hu0]
        congr 1; ring
      exact h1.trans_eq h2

private theorem liebConst_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < liebConst p := by
  unfold liebConst
  have hint := liebConst_integrable hp0 hp1
  have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le zero_lt_one hx.1
  have hle : ∫ u in Set.Icc (1 : ℝ) 2, u ^ (-p) / (u + 1) ≤
      ∫ u in Set.Ioi (0 : ℝ), u ^ (-p) / (u + 1) := by
    refine MeasureTheory.setIntegral_mono_set hint ?_ (Filter.Eventually.of_forall hsub)
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    exact div_nonneg (Real.rpow_nonneg hu0.le _) (add_pos hu0 zero_lt_one).le
  have hlow : (0 : ℝ) < ∫ u in Set.Icc (1 : ℝ) 2, u ^ (-p) / (u + 1) := by
    have hconst : ∫ u in Set.Icc (1 : ℝ) 2, (2 ^ (-p) / 3 : ℝ) ≤
        ∫ u in Set.Icc (1 : ℝ) 2, u ^ (-p) / (u + 1) := by
      refine MeasureTheory.setIntegral_mono_on (MeasureTheory.integrableOn_const (by simp))
        (hint.mono_set hsub) measurableSet_Icc ?_
      intro u hu
      have hnum : (2 : ℝ) ^ (-p) ≤ u ^ (-p) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_neg (lt_of_lt_of_le zero_lt_one hu.1).le]
        exact inv_anti₀ (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hu.1) p)
          (Real.rpow_le_rpow (lt_of_lt_of_le zero_lt_one hu.1).le hu.2 hp0.le)
      have hden : u + 1 ≤ 3 := by linarith [hu.2]
      calc (2 : ℝ) ^ (-p) / 3
        _ ≤ u ^ (-p) / 3 := div_le_div_of_nonneg_right hnum (by norm_num)
        _ ≤ u ^ (-p) / (u + 1) := div_le_div_of_nonneg_left
            (Real.rpow_nonneg (lt_of_lt_of_le zero_lt_one hu.1).le _) (by linarith [hu.1]) hden
    have hval : (∫ _u in Set.Icc (1 : ℝ) 2, (2 ^ (-p) / 3 : ℝ)) = 2 ^ (-p) / 3 := by
      rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real, Real.volume_Icc]
      norm_num
    have hpos : (0 : ℝ) < 2 ^ (-p) / 3 := div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)
    linarith
  exact lt_of_lt_of_le hlow hle

private theorem rpow_mul_rpow_eq_integral {p a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 + p)) * (t * a * b / (t * a + b)) =
      liebConst p * (a ^ p * b ^ (1 - p)) := by
  let c : ℝ := a / b
  have hc : 0 < c := div_pos ha hb
  have hident : ∀ t ∈ Set.Ioi (0 : ℝ),
      t ^ (-(1 + p)) * (t * a * b / (t * a + b)) =
        (a ^ p * b ^ (1 - p)) * (c * ((c * t) ^ (-p) / (c * t + 1))) := by
    intro t ht
    have ht0 : 0 < t := ht
    have h1 : t ^ (-(1 + p)) * t = t ^ (-p) := by
      have : t ^ (-(1 + p)) * t ^ (1 : ℝ) = t ^ (-(1 + p) + 1) := (Real.rpow_add ht0 _ _).symm
      simpa [Real.rpow_one, add_comm] using this
    have hct : (c * t) ^ (-p) = c ^ (-p) * t ^ (-p) := Real.mul_rpow hc.le ht0.le
    have hcp : c ^ (-p) * c = a ^ (1 - p) * b ^ (p - 1) := by
      have hc1 : c ^ (-p) * c = c ^ (1 - p) := by
        have := (Real.rpow_add hc (-p) 1).symm
        simpa [Real.rpow_one, sub_eq_add_neg, add_comm] using this
      rw [hc1, Real.div_rpow ha.le hb.le, div_eq_mul_inv, ← Real.rpow_neg hb.le]
      congr 2; ring
    have hden : t * a + b = b * (c * t + 1) := by
      simp only [c]; field_simp [hb.ne']
    have hnum_pow : a ^ p * b ^ (1 - p) * (a ^ (1 - p) * b ^ (p - 1)) = a := by
      calc a ^ p * b ^ (1 - p) * (a ^ (1 - p) * b ^ (p - 1))
        _ = (a ^ p * a ^ (1 - p)) * (b ^ (1 - p) * b ^ (p - 1)) := by ring
        _ = a ^ (p + (1 - p)) * b ^ ((1 - p) + (p - 1)) := by
            rw [← Real.rpow_add ha, ← Real.rpow_add hb]
        _ = a := by simp
    rw [hden, hct]
    calc t ^ (-(1 + p)) * (t * a * b / (b * (c * t + 1)))
      _ = (t ^ (-(1 + p)) * t) * (a * b / (b * (c * t + 1))) := by ring
      _ = t ^ (-p) * (a / (c * t + 1)) := by
          rw [h1]; congr 1; field_simp [hb.ne']
      _ = a * (t ^ (-p) / (c * t + 1)) := by ring
      _ = (a ^ p * b ^ (1 - p) * (c ^ (-p) * c)) * (t ^ (-p) / (c * t + 1)) := by
          rw [hcp, hnum_pow]
      _ = (a ^ p * b ^ (1 - p)) * (c * (c ^ (-p) * t ^ (-p) / (c * t + 1))) := by ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hident]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ => u ^ (-p) / (u + 1)) (0 : ℝ) hc
  simp only [mul_zero, smul_eq_mul] at hsub
  rw [hsub]
  unfold liebConst
  field_simp [hc.ne']

private theorem rpow_integrable {p a b : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ha : 0 < a) (hb : 0 < b) :
    MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-(1 + p)) * (t * a * b / (t * a + b)))
      (Set.Ioi 0) := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  refine MeasureTheory.IntegrableOn.union ?_ ?_
  · have hdom : MeasureTheory.IntegrableOn (fun t : ℝ => a * t ^ (-p)) (Set.Ioc 0 1) := by
      have h0 : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-p)) (Set.Ioc 0 1) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact MeasureTheory.Integrable.const_mul h0 a
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine ContinuousOn.mul ?_ ?_
      · exact ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (ne_of_gt ht.1))
      · refine ContinuousOn.div ((continuousOn_id.mul continuousOn_const).mul continuousOn_const)
          ((continuousOn_id.mul continuousOn_const).add continuousOn_const) ?_
        intro t ht; exact (add_pos (mul_pos ht.1 ha) hb).ne'
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := ht.1
      have hden_pos : 0 < t * a + b := add_pos (mul_pos ht0 ha) hb
      have hnn : 0 ≤ t ^ (-(1 + p)) * (t * a * b / (t * a + b)) :=
        mul_nonneg (Real.rpow_nonneg ht0.le _) (div_nonneg (mul_nonneg (mul_nonneg ht0.le ha.le) hb.le) hden_pos.le)
      rw [Real.norm_of_nonneg hnn]
      have h1 : t ^ (-(1 + p)) * t = t ^ (-p) := by
        have := (Real.rpow_add ht0 (-(1 + p)) 1).symm
        simpa [Real.rpow_one, add_comm] using this
      have hfrac : t * a * b / (t * a + b) ≤ t * a := by
        rw [div_le_iff₀ hden_pos]
        have hta : 0 ≤ t * a := mul_nonneg ht0.le ha.le
        nlinarith [mul_nonneg hta hta]
      calc t ^ (-(1 + p)) * (t * a * b / (t * a + b))
        _ ≤ t ^ (-(1 + p)) * (t * a) := mul_le_mul_of_nonneg_left hfrac (Real.rpow_nonneg ht0.le _)
        _ = a * (t ^ (-(1 + p)) * t) := by ring
        _ = a * t ^ (-p) := by rw [h1]
  · have hdom : MeasureTheory.IntegrableOn (fun t : ℝ => b * t ^ (-(1 + p))) (Set.Ioi 1) :=
      MeasureTheory.Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one) b
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.mul ?_ ?_
      · exact ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (ne_of_gt (lt_trans zero_lt_one ht)))
      · refine ContinuousOn.div ((continuousOn_id.mul continuousOn_const).mul continuousOn_const)
          ((continuousOn_id.mul continuousOn_const).add continuousOn_const) ?_
        intro t ht; exact (add_pos (mul_pos (lt_trans zero_lt_one ht) ha) hb).ne'
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      have hden_pos : 0 < t * a + b := add_pos (mul_pos ht0 ha) hb
      have hnn : 0 ≤ t ^ (-(1 + p)) * (t * a * b / (t * a + b)) :=
        mul_nonneg (Real.rpow_nonneg ht0.le _) (div_nonneg (mul_nonneg (mul_nonneg ht0.le ha.le) hb.le) hden_pos.le)
      rw [Real.norm_of_nonneg hnn]
      have hfrac : t * a * b / (t * a + b) ≤ b := by
        rw [div_le_iff₀ hden_pos]
        nlinarith [mul_nonneg hb.le hb.le]
      calc t ^ (-(1 + p)) * (t * a * b / (t * a + b))
        _ ≤ t ^ (-(1 + p)) * b := mul_le_mul_of_nonneg_left hfrac (Real.rpow_nonneg ht0.le _)
        _ = b * t ^ (-(1 + p)) := by ring

private theorem integrableOn_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ s, MeasureTheory.IntegrableOn (F i) (Set.Ioi 0)) :
    MeasureTheory.IntegrableOn (fun t => ∑ i ∈ s, F i t) (Set.Ioi 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun x hx => hF x (Finset.mem_insert_of_mem hx))

private theorem integral_finset_sum_on {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ s, MeasureTheory.IntegrableOn (F i) (Set.Ioi 0)) :
    (∫ t in Set.Ioi (0 : ℝ), ∑ i ∈ s, F i t) = ∑ i ∈ s, ∫ t in Set.Ioi (0 : ℝ), F i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hF a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum s F fun x hx => hF x (Finset.mem_insert_of_mem hx)),
      ih fun x hx => hF x (Finset.mem_insert_of_mem hx)]

theorem lieb_concavity {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {A₁ A₂ B₁ B₂ : HermitianMat d ℂ}
    (hA1 : A₁.mat.PosDef) (hA2 : A₂.mat.PosDef) (hB1 : B₁.mat.PosDef) (hB2 : B₂.mat.PosDef)
    (K : Matrix d d ℂ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let A : HermitianMat d ℂ := s • A₁ + (1 - s) • A₂
    let B : HermitianMat d ℂ := s • B₁ + (1 - s) • B₂
    s * (Kᴴ * (A₁ ^ p).mat * K * (B₁ ^ (1 - p)).mat).trace.re +
      (1 - s) * (Kᴴ * (A₂ ^ p).mat * K * (B₂ ^ (1 - p)).mat).trace.re ≤
      (Kᴴ * (A ^ p).mat * K * (B ^ (1 - p)).mat).trace.re := by
  intro A B
  have hA : A.mat.PosDef := posDef_convex_comb hA1 hA2 hs0 hs1
  have hB : B.mat.PosDef := posDef_convex_comb hB1 hB2 hs0 hs1
  let vK : d × d → ℂ := fun q => K q.1 q.2
  let f : HermitianMat d ℂ → HermitianMat d ℂ → ℝ → ℝ := fun X Y t =>
    t ^ (-(1 + p)) * (star vK ⬝ᵥ (((t : ℂ) • L_op X.mat)⁻¹ + (R_op Y.mat)⁻¹)⁻¹.mulVec vK).re
  have hrep : ∀ (X Y : HermitianMat d ℂ), X.mat.PosDef → Y.mat.PosDef →
      MeasureTheory.IntegrableOn (f X Y) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), f X Y t =
        liebConst p * (Kᴴ * (X ^ p).mat * K * (Y ^ (1 - p)).mat).trace.re := by
    intro X Y hX hY
    have hfun : ∀ t ∈ Set.Ioi (0 : ℝ), f X Y t =
        ∑ i : d, ∑ j : d,
          ‖(X.H.eigenvectorUnitary.valᴴ * K * Y.H.eigenvectorUnitary.val) i j‖ ^ 2 *
            (t ^ (-(1 + p)) * (t * X.H.eigenvalues i * Y.H.eigenvalues j /
              (t * X.H.eigenvalues i + Y.H.eigenvalues j))) := fun t ht => by
      simp only [f]
      rw [parallel_sum_LR_apply X Y hX hY ht K, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hint_ij : ∀ i j : d, MeasureTheory.IntegrableOn
        (fun t : ℝ => ‖(X.H.eigenvectorUnitary.valᴴ * K * Y.H.eigenvectorUnitary.val) i j‖ ^ 2 *
          (t ^ (-(1 + p)) * (t * X.H.eigenvalues i * Y.H.eigenvalues j /
            (t * X.H.eigenvalues i + Y.H.eigenvalues j)))) (Set.Ioi 0) := fun i j =>
      (rpow_integrable hp0 hp1 (hX.eigenvalues_pos i) (hY.eigenvalues_pos j)).const_mul _
    have hint_sum : MeasureTheory.IntegrableOn
        (fun t : ℝ => ∑ i : d, ∑ j : d,
          ‖(X.H.eigenvectorUnitary.valᴴ * K * Y.H.eigenvectorUnitary.val) i j‖ ^ 2 *
            (t ^ (-(1 + p)) * (t * X.H.eigenvalues i * Y.H.eigenvalues j /
              (t * X.H.eigenvalues i + Y.H.eigenvalues j)))) (Set.Ioi 0) :=
      integrableOn_finset_sum Finset.univ _ fun i _ =>
        integrableOn_finset_sum Finset.univ _ fun j _ => hint_ij i j
    refine ⟨MeasureTheory.IntegrableOn.congr_fun hint_sum (fun t ht => (hfun t ht).symm) measurableSet_Ioi, ?_⟩
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hfun]
    rw [integral_finset_sum_on Finset.univ _ fun i _ =>
      integrableOn_finset_sum Finset.univ _ fun j _ => hint_ij i j]
    have hinner : ∀ i : d,
        (∫ t in Set.Ioi (0 : ℝ), ∑ j : d,
          ‖(X.H.eigenvectorUnitary.valᴴ * K * Y.H.eigenvectorUnitary.val) i j‖ ^ 2 *
            (t ^ (-(1 + p)) * (t * X.H.eigenvalues i * Y.H.eigenvalues j /
              (t * X.H.eigenvalues i + Y.H.eigenvalues j)))) =
        ∑ j : d, ‖(X.H.eigenvectorUnitary.valᴴ * K * Y.H.eigenvectorUnitary.val) i j‖ ^ 2 *
          (liebConst p * (X.H.eigenvalues i ^ p * Y.H.eigenvalues j ^ (1 - p))) := fun i => by
      rw [integral_finset_sum_on Finset.univ _ fun j _ => hint_ij i j]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MeasureTheory.integral_const_mul,
        rpow_mul_rpow_eq_integral (hX.eigenvalues_pos i) (hY.eigenvalues_pos j)]
    simp_rw [hinner]
    rw [trace_rpow_conj_eq_sum X Y K p (1 - p), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨hint1, heq1⟩ := hrep A₁ B₁ hA1 hB1
  obtain ⟨hint2, heq2⟩ := hrep A₂ B₂ hA2 hB2
  obtain ⟨hint, heq⟩ := hrep A B hA hB
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ), s * f A₁ B₁ t + (1 - s) * f A₂ B₂ t ≤ f A B t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hpow_nn : 0 ≤ t ^ (-(1 + p)) := Real.rpow_nonneg ht0.le _
    have hL1 : ((t : ℂ) • L_op A₁.mat).PosDef := posDef_smul (L_op_posDef hA1) ht0
    have hL2 : ((t : ℂ) • L_op A₂.mat).PosDef := posDef_smul (L_op_posDef hA2) ht0
    have hR1 : (R_op B₁.mat).PosDef := R_op_posDef hB1
    have hR2 : (R_op B₂.mat).PosDef := R_op_posDef hB2
    have hquad := parallel_sum_quad_concave hL1 hL2 hR1 hR2 hs0 hs1 vK
    have hLeq : (s : ℂ) • ((t : ℂ) • L_op A₁.mat) + ((1 - s : ℝ) : ℂ) • ((t : ℂ) • L_op A₂.mat) =
        (t : ℂ) • L_op A.mat := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp only [L_op, A, HermitianMat.mat_add, HermitianMat.mat_smul, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.kronecker_apply, Complex.ofReal_sub,
        Complex.ofReal_one]
      ring
    have hReq : (s : ℂ) • R_op B₁.mat + ((1 - s : ℝ) : ℂ) • R_op B₂.mat = R_op B.mat := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp only [R_op, B, HermitianMat.mat_add, HermitianMat.mat_smul, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.kronecker_apply, Matrix.transpose_apply,
        Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [hLeq, hReq] at hquad
    simp only [f]
    have hmul := mul_le_mul_of_nonneg_left hquad hpow_nn
    linarith
  have hint_lhs : MeasureTheory.IntegrableOn (fun t => s * f A₁ B₁ t + (1 - s) * f A₂ B₂ t)
      (Set.Ioi 0) := (hint1.const_mul s).add (hint2.const_mul (1 - s))
  have hmono : ∫ t in Set.Ioi (0 : ℝ), (s * f A₁ B₁ t + (1 - s) * f A₂ B₂ t) ≤
      ∫ t in Set.Ioi (0 : ℝ), f A B t :=
    MeasureTheory.setIntegral_mono_on hint_lhs hint measurableSet_Ioi hpt
  rw [MeasureTheory.integral_add (hint1.const_mul s) (hint2.const_mul (1 - s)),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    heq1, heq2, heq] at hmono
  have hcp := liebConst_pos hp0 hp1
  nlinarith

end LiebConcavity

section UmegakiRelativeEntropy

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem herm_add_nonneg {A B : HermitianMat d ℂ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ A + B :=
  HermitianMat.zero_le_iff.mpr ((HermitianMat.zero_le_iff.mp hA).add (HermitianMat.zero_le_iff.mp hB))

theorem herm_smul_nonneg {r : ℝ} (hr : 0 ≤ r) {A : HermitianMat d ℂ} (hA : 0 ≤ A) :
    0 ≤ r • A := by
  rw [HermitianMat.zero_le_iff, HermitianMat.mat_smul]
  exact (HermitianMat.zero_le_iff.mp hA).smul (Complex.zero_le_real.mpr hr)

theorem herm_finset_sum_nonneg {ι : Type*} (s : Finset ι) (f : ι → HermitianMat d ℂ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∑ i ∈ s, f i := by
  rw [HermitianMat.zero_le_iff, HermitianMat.mat_finset_sum]
  exact Matrix.posSemidef_sum s fun i hi => HermitianMat.zero_le_iff.mp (hf i hi)

theorem herm_trace_finset_sum {ι : Type*} (s : Finset ι) (f : ι → HermitianMat d ℂ) :
    (∑ i ∈ s, f i).trace = ∑ i ∈ s, (f i).trace := by
  rw [HermitianMat.trace, HermitianMat.mat_finset_sum, Matrix.trace_sum, Complex.re_sum]
  rfl

def qRelativeEnt (ρ σ : MState d) : ENNReal :=
  open Classical in
  if σ.M.ker ≤ ρ.M.ker then ENNReal.ofReal ⟪ρ.M, ρ.M.log - σ.M.log⟫ else ⊤

def MState.mix (p : Prob) (ρ₁ ρ₂ : MState d) : MState d where
  M := (p : ℝ) • ρ₁.M + (1 - (p : ℝ)) • ρ₂.M
  nonneg := herm_add_nonneg (herm_smul_nonneg p.2.1 ρ₁.nonneg)
    (herm_smul_nonneg (sub_nonneg.mpr p.2.2) ρ₂.nonneg)
  tr := by
    rw [HermitianMat.trace_add, HermitianMat.trace_smul, HermitianMat.trace_smul, ρ₁.tr, ρ₂.tr]
    ring

def MState.mixFinset {ι : Type*} [Fintype ι] (w : ProbDistribution ι) (ρs : ι → MState d) :
    MState d where
  M := ∑ i : ι, (w i : ℝ) • (ρs i).M
  nonneg := herm_finset_sum_nonneg Finset.univ _ fun i _ =>
    herm_smul_nonneg (w i).2.1 (ρs i).nonneg
  tr := by
    rw [herm_trace_finset_sum]
    simp_rw [HermitianMat.trace_smul, (ρs _).tr, mul_one]
    exact w.normalized

theorem overlap_eq_zero_of_ker_le {A B : HermitianMat d ℂ}
    (hker : B.ker ≤ A.ker) {i j : d}
    (hAi : A.H.eigenvalues i ≠ 0) (hBj : B.H.eigenvalues j = 0) :
    (A.H.eigenvectorUnitary.valᴴ * B.H.eigenvectorUnitary.val) i j = 0 := by
  have hvB : B.H.eigenvectorBasis j ∈ B.ker := by
    rw [HermitianMat.ker, LinearMap.mem_ker]
    apply WithLp.ofLp_injective 2
    change B.mat.mulVec (B.H.eigenvectorBasis j).ofLp = 0
    have hmul := B.H.mulVec_eigenvectorBasis j
    rw [hBj, zero_smul] at hmul
    exact hmul
  have hvA : B.H.eigenvectorBasis j ∈ A.ker := hker hvB
  have hAv0 : A.toLin (B.H.eigenvectorBasis j) = 0 := LinearMap.mem_ker.mp hvA
  have hinner : inner ℂ (A.H.eigenvectorBasis i) (A.toLin (B.H.eigenvectorBasis j)) = 0 := by
    rw [hAv0, inner_zero_right]
  have hsym : inner ℂ (A.H.eigenvectorBasis i) (A.toLin (B.H.eigenvectorBasis j)) =
      inner ℂ (A.toLin (A.H.eigenvectorBasis i)) (B.H.eigenvectorBasis j) := by
    have hA : A.toLin.IsSymmetric := by
      intro x y
      simp only [HermitianMat.toLin, EuclideanSpace.inner_eq_star_dotProduct]
      change y.ofLp ⬝ᵥ star (A.mat.mulVec x.ofLp) = (A.mat.mulVec y.ofLp) ⬝ᵥ star x.ofLp
      rw [dotProduct_comm y.ofLp, dotProduct_comm _ (star x.ofLp),
        Matrix.star_mulVec, A.H.eq, Matrix.dotProduct_mulVec]
    exact (hA _ _).symm
  rw [hsym] at hinner
  have heig : A.toLin (A.H.eigenvectorBasis i) = (A.H.eigenvalues i : ℂ) • A.H.eigenvectorBasis i := by
    apply WithLp.ofLp_injective 2
    exact A.H.mulVec_eigenvectorBasis i
  rw [heig, inner_smul_left, Complex.conj_ofReal] at hinner
  have horth : inner ℂ (A.H.eigenvectorBasis i) (B.H.eigenvectorBasis j) = 0 :=
    (mul_eq_zero.mp hinner).resolve_left (Complex.ofReal_ne_zero.mpr hAi)
  have hmat : (A.H.eigenvectorUnitary.valᴴ * B.H.eigenvectorUnitary.val) i j =
      inner ℂ (A.H.eigenvectorBasis i) (B.H.eigenvectorBasis j) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Pi.star_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [hmat, horth]

theorem relative_inner_eq_sum (A B : HermitianMat d ℂ) :
    ⟪A, A.log - B.log⟫ =
      ∑ i : d, ∑ j : d,
        ‖(A.H.eigenvectorUnitary.valᴴ * B.H.eigenvectorUnitary.val) i j‖ ^ 2 *
          (A.H.eigenvalues i * (Real.log (A.H.eigenvalues i) - Real.log (B.H.eigenvalues j))) := by
  let WU : 𝐔[d] := star A.H.eigenvectorUnitary * B.H.eigenvectorUnitary
  have hWU : WU.val = A.H.eigenvectorUnitary.valᴴ * B.H.eigenvectorUnitary.val := rfl
  have hrow : ∀ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 = 1 := unitary_row_sq WU
  rw [HermitianMat.inner_sub_left]
  have h1 : ⟪A, A.log⟫ = ∑ i : d, A.H.eigenvalues i * Real.log (A.H.eigenvalues i) := by
    rw [HermitianMat.inner_eq_re_trace, HermitianMat.log, HermitianMat.trace_mul_cfc]
  have h2 : ⟪A, B.log⟫ =
      ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 * (A.H.eigenvalues i * Real.log (B.H.eigenvalues j)) := by
    rw [HermitianMat.inner_eq_re_trace]
    let UA := A.H.eigenvectorUnitary.val
    let UB := B.H.eigenvectorUnitary.val
    have hsA : A.mat = UA * Matrix.diagonal (fun i => (A.H.eigenvalues i : ℂ)) * UAᴴ := by
      simpa [UA, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        A.H.spectral_theorem
    have hsB : B.log.mat = UB *
        Matrix.diagonal (fun j => (Real.log (B.H.eigenvalues j) : ℂ)) * UBᴴ := by
      rw [HermitianMat.log, HermitianMat.cfc_mat_eq]
    have hW' : WU.valᴴ = UBᴴ * UA := by
      rw [hWU, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have htr : (A.mat * B.log.mat).trace =
        (Matrix.diagonal (fun i => (A.H.eigenvalues i : ℂ)) * WU.val *
          Matrix.diagonal (fun j => (Real.log (B.H.eigenvalues j) : ℂ)) * WU.valᴴ).trace := by
      conv_lhs => rw [hsA, hsB]
      have hassoc : (UA * Matrix.diagonal (fun i => (A.H.eigenvalues i : ℂ)) * UAᴴ) *
          (UB * Matrix.diagonal (fun j => (Real.log (B.H.eigenvalues j) : ℂ)) * UBᴴ) =
          UA * (Matrix.diagonal (fun i => (A.H.eigenvalues i : ℂ)) * (UAᴴ * UB) *
            Matrix.diagonal (fun j => (Real.log (B.H.eigenvalues j) : ℂ)) * UBᴴ) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, Matrix.trace_mul_comm]
      have h2' : Matrix.diagonal (fun i => (A.H.eigenvalues i : ℂ)) * (UAᴴ * UB) *
            Matrix.diagonal (fun j => (Real.log (B.H.eigenvalues j) : ℂ)) * UBᴴ * UA =
          Matrix.diagonal (fun i => (A.H.eigenvalues i : ℂ)) * WU.val *
            Matrix.diagonal (fun j => (Real.log (B.H.eigenvalues j) : ℂ)) * WU.valᴴ := by
        rw [hW', hWU]; simp only [UA, UB, Matrix.mul_assoc]
      rw [h2']
    rw [htr, trace_diag_mul_diag_conj WU.val (fun i => A.H.eigenvalues i)
      (fun j => Real.log (B.H.eigenvalues j))]
    simp only [Complex.re_sum, Complex.ofReal_re]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hr : A.H.eigenvalues i * Real.log (A.H.eigenvalues i) =
      ∑ j : d, ‖WU.val i j‖ ^ 2 * (A.H.eigenvalues i * Real.log (A.H.eigenvalues i)) := by
    rw [← Finset.sum_mul, hrow i, one_mul]
  rw [hr, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by rw [hWU]; ring

theorem relative_inner_nonneg (ρ σ : MState d) (hker : σ.M.ker ≤ ρ.M.ker) :
    0 ≤ ⟪ρ.M, ρ.M.log - σ.M.log⟫ := by
  let WU : 𝐔[d] := star ρ.M.H.eigenvectorUnitary * σ.M.H.eigenvectorUnitary
  have hWU : WU.val = ρ.M.H.eigenvectorUnitary.valᴴ * σ.M.H.eigenvectorUnitary.val := rfl
  have hrow : ∀ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 = 1 := unitary_row_sq WU
  have hcol : ∀ j : d, ∑ i : d, ‖WU.val i j‖ ^ 2 = 1 := unitary_col_sq WU
  have htr_diff : ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 * (ρ.M.H.eigenvalues i - σ.M.H.eigenvalues j) = 0 := by
    have h1 : ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 * ρ.M.H.eigenvalues i = 1 := by
      simp_rw [← Finset.sum_mul, hrow, one_mul]
      rw [HermitianMat.sum_eigenvalues_eq_trace, ρ.tr]
    have h2 : ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 * σ.M.H.eigenvalues j = 1 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hcol, one_mul]
      rw [HermitianMat.sum_eigenvalues_eq_trace, σ.tr]
    have hsub : (∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 * (ρ.M.H.eigenvalues i - σ.M.H.eigenvalues j)) =
        (∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 * ρ.M.H.eigenvalues i) -
          ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 * σ.M.H.eigenvalues j := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  rw [relative_inner_eq_sum]
  have hge : ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 * (ρ.M.H.eigenvalues i - σ.M.H.eigenvalues j) ≤
      ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 *
        (ρ.M.H.eigenvalues i * (Real.log (ρ.M.H.eigenvalues i) - Real.log (σ.M.H.eigenvalues j))) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hW0 : WU.val i j = 0
    · simp [hW0]
    · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have ha0 : 0 ≤ ρ.M.H.eigenvalues i := ρ.psd.eigenvalues_nonneg i
      have hb0 : 0 ≤ σ.M.H.eigenvalues j := σ.psd.eigenvalues_nonneg j
      by_cases hai : ρ.M.H.eigenvalues i = 0
      · rw [hai]; linarith
      · have hapos : 0 < ρ.M.H.eigenvalues i := lt_of_le_of_ne ha0 (Ne.symm hai)
        have hbj : σ.M.H.eigenvalues j ≠ 0 := fun hz =>
          hW0 (hWU ▸ overlap_eq_zero_of_ker_le hker hai hz)
        have hbpos : 0 < σ.M.H.eigenvalues j := lt_of_le_of_ne hb0 (Ne.symm hbj)
        have hlog := Real.log_le_sub_one_of_pos (div_pos hbpos hapos)
        rw [Real.log_div hbpos.ne' hapos.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hapos.le
        have hcancel : ρ.M.H.eigenvalues i * (σ.M.H.eigenvalues j / ρ.M.H.eigenvalues i - 1) =
            σ.M.H.eigenvalues j - ρ.M.H.eigenvalues i := by
          field_simp [hapos.ne']
        linarith
  simpa only [hWU] using (htr_diff.symm.le.trans hge)

theorem relative_inner_eq_zero_iff (ρ σ : MState d) (hker : σ.M.ker ≤ ρ.M.ker) :
    ⟪ρ.M, ρ.M.log - σ.M.log⟫ = 0 ↔ ρ = σ := by
  constructor
  · intro hz
    let WU : 𝐔[d] := star ρ.M.H.eigenvectorUnitary * σ.M.H.eigenvectorUnitary
    have hWU : WU.val = ρ.M.H.eigenvectorUnitary.valᴴ * σ.M.H.eigenvectorUnitary.val := rfl
    have hrow : ∀ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 = 1 := unitary_row_sq WU
    have hcol : ∀ j : d, ∑ i : d, ‖WU.val i j‖ ^ 2 = 1 := unitary_col_sq WU
    have htr_diff : ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 * (ρ.M.H.eigenvalues i - σ.M.H.eigenvalues j) = 0 := by
      have h1 : ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 * ρ.M.H.eigenvalues i = 1 := by
        simp_rw [← Finset.sum_mul, hrow, one_mul]
        rw [HermitianMat.sum_eigenvalues_eq_trace, ρ.tr]
      have h2 : ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 * σ.M.H.eigenvalues j = 1 := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, hcol, one_mul]
        rw [HermitianMat.sum_eigenvalues_eq_trace, σ.tr]
      have hsub : (∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 * (ρ.M.H.eigenvalues i - σ.M.H.eigenvalues j)) =
          (∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 * ρ.M.H.eigenvalues i) -
            ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 * σ.M.H.eigenvalues j := by
        simp only [mul_sub, Finset.sum_sub_distrib]
      linarith
    have hsum0 : ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 *
        (ρ.M.H.eigenvalues i * (Real.log (ρ.M.H.eigenvalues i) - Real.log (σ.M.H.eigenvalues j)) -
          (ρ.M.H.eigenvalues i - σ.M.H.eigenvalues j)) = 0 := by
      rw [relative_inner_eq_sum] at hz
      have hz' : ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 *
          (ρ.M.H.eigenvalues i * (Real.log (ρ.M.H.eigenvalues i) - Real.log (σ.M.H.eigenvalues j))) = 0 := by
        simpa only [hWU] using hz
      have hsplit : (∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 *
            (ρ.M.H.eigenvalues i * (Real.log (ρ.M.H.eigenvalues i) - Real.log (σ.M.H.eigenvalues j)) -
              (ρ.M.H.eigenvalues i - σ.M.H.eigenvalues j))) =
          (∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 *
            (ρ.M.H.eigenvalues i * (Real.log (ρ.M.H.eigenvalues i) - Real.log (σ.M.H.eigenvalues j)))) -
          ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 * (ρ.M.H.eigenvalues i - σ.M.H.eigenvalues j) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
      linarith
    have hterm_nn : ∀ i j : d, 0 ≤ ‖WU.val i j‖ ^ 2 *
        (ρ.M.H.eigenvalues i * (Real.log (ρ.M.H.eigenvalues i) - Real.log (σ.M.H.eigenvalues j)) -
          (ρ.M.H.eigenvalues i - σ.M.H.eigenvalues j)) := fun i j => by
      by_cases hW0 : WU.val i j = 0
      · simp [hW0]
      · refine mul_nonneg (sq_nonneg _) ?_
        have ha0 := ρ.psd.eigenvalues_nonneg i
        have hb0 := σ.psd.eigenvalues_nonneg j
        by_cases hai : ρ.M.H.eigenvalues i = 0
        · rw [hai]; linarith
        · have hapos : 0 < ρ.M.H.eigenvalues i := lt_of_le_of_ne ha0 (Ne.symm hai)
          have hbj : σ.M.H.eigenvalues j ≠ 0 := fun h =>
            hW0 (hWU ▸ overlap_eq_zero_of_ker_le hker hai h)
          have hbpos : 0 < σ.M.H.eigenvalues j := lt_of_le_of_ne hb0 (Ne.symm hbj)
          have hlog := Real.log_le_sub_one_of_pos (div_pos hbpos hapos)
          rw [Real.log_div hbpos.ne' hapos.ne'] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog hapos.le
          have hcancel : ρ.M.H.eigenvalues i * (σ.M.H.eigenvalues j / ρ.M.H.eigenvalues i - 1) =
              σ.M.H.eigenvalues j - ρ.M.H.eigenvalues i := by field_simp [hapos.ne']
          linarith
    have hcomm : Matrix.diagonal (fun i => (ρ.M.H.eigenvalues i : ℂ)) * WU.val =
        WU.val * Matrix.diagonal (fun j => (σ.M.H.eigenvalues j : ℂ)) := by
      ext i j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hW0 : WU.val i j = 0
      · simp [hW0]
      · have hi := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
            Finset.sum_nonneg fun y _ => hterm_nn x y).mp hsum0 i (Finset.mem_univ i)
        have hij := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hterm_nn i y).mp hi j (Finset.mem_univ j)
        have hWpos : ‖WU.val i j‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hW0)
        have hdiff0 := (mul_eq_zero.mp hij).resolve_left hWpos
        have heq : ρ.M.H.eigenvalues i = σ.M.H.eigenvalues j := by
          have ha0 := ρ.psd.eigenvalues_nonneg i
          have hb0 := σ.psd.eigenvalues_nonneg j
          by_cases hai : ρ.M.H.eigenvalues i = 0
          · rw [hai] at hdiff0; linarith
          · have hapos : 0 < ρ.M.H.eigenvalues i := lt_of_le_of_ne ha0 (Ne.symm hai)
            have hbj : σ.M.H.eigenvalues j ≠ 0 := fun h =>
              hW0 (hWU ▸ overlap_eq_zero_of_ker_le hker hai h)
            have hbpos : 0 < σ.M.H.eigenvalues j := lt_of_le_of_ne hb0 (Ne.symm hbj)
            by_contra hne
            have hdiv_ne : σ.M.H.eigenvalues j / ρ.M.H.eigenvalues i ≠ 1 := by
              intro h1
              exact hne ((div_eq_one_iff_eq hapos.ne').mp h1).symm
            have hlt := Real.log_lt_sub_one_of_pos (div_pos hbpos hapos) hdiv_ne
            rw [Real.log_div hbpos.ne' hapos.ne'] at hlt
            have hmul := mul_lt_mul_of_pos_left hlt hapos
            have hcancel : ρ.M.H.eigenvalues i * (σ.M.H.eigenvalues j / ρ.M.H.eigenvalues i - 1) =
                σ.M.H.eigenvalues j - ρ.M.H.eigenvalues i := by field_simp [hapos.ne']
            linarith
        rw [heq, mul_comm]
    apply MState.ext_m
    have hsρ : ρ.m = ρ.M.H.eigenvectorUnitary.val *
        Matrix.diagonal (fun i => (ρ.M.H.eigenvalues i : ℂ)) * ρ.M.H.eigenvectorUnitary.valᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        ρ.M.H.spectral_theorem
    have hsσ : σ.m = σ.M.H.eigenvectorUnitary.val *
        Matrix.diagonal (fun j => (σ.M.H.eigenvalues j : ℂ)) * σ.M.H.eigenvectorUnitary.valᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        σ.M.H.spectral_theorem
    calc ρ.m
      _ = ρ.M.H.eigenvectorUnitary.val *
            (Matrix.diagonal (fun i => (ρ.M.H.eigenvalues i : ℂ)) * WU.val) *
            σ.M.H.eigenvectorUnitary.valᴴ := by
          rw [hsρ, hWU]
          have h1 : (ρ.M.H.eigenvectorUnitary.val *
              Matrix.diagonal (fun i => (ρ.M.H.eigenvalues i : ℂ)) *
              ρ.M.H.eigenvectorUnitary.valᴴ) *
              (σ.M.H.eigenvectorUnitary.val * σ.M.H.eigenvectorUnitary.valᴴ) =
              ρ.M.H.eigenvectorUnitary.val *
                (Matrix.diagonal (fun i => (ρ.M.H.eigenvalues i : ℂ)) *
                  (ρ.M.H.eigenvectorUnitary.valᴴ * σ.M.H.eigenvectorUnitary.val)) *
                σ.M.H.eigenvectorUnitary.valᴴ := by simp only [Matrix.mul_assoc]
          rw [← h1, unitary_mul_conj σ.M.H.eigenvectorUnitary, Matrix.mul_one]
      _ = ρ.M.H.eigenvectorUnitary.val *
            (WU.val * Matrix.diagonal (fun j => (σ.M.H.eigenvalues j : ℂ))) *
            σ.M.H.eigenvectorUnitary.valᴴ := by rw [hcomm]
      _ = σ.m := by
          rw [hsσ, hWU]
          have h1 : ρ.M.H.eigenvectorUnitary.val *
              ((ρ.M.H.eigenvectorUnitary.valᴴ * σ.M.H.eigenvectorUnitary.val) *
                Matrix.diagonal (fun j => (σ.M.H.eigenvalues j : ℂ))) *
              σ.M.H.eigenvectorUnitary.valᴴ =
              (ρ.M.H.eigenvectorUnitary.val * ρ.M.H.eigenvectorUnitary.valᴴ) *
                (σ.M.H.eigenvectorUnitary.val *
                  Matrix.diagonal (fun j => (σ.M.H.eigenvalues j : ℂ)) *
                  σ.M.H.eigenvectorUnitary.valᴴ) := by simp only [Matrix.mul_assoc]
          rw [h1, unitary_mul_conj ρ.M.H.eigenvectorUnitary, Matrix.one_mul]
  · rintro rfl
    simp

theorem qRelativeEnt_zero_iff (ρ σ : MState d) : qRelativeEnt ρ σ = 0 ↔ ρ = σ := by
  unfold qRelativeEnt
  by_cases hker : σ.M.ker ≤ ρ.M.ker
  · simp only [hker, ↓reduceIte, ENNReal.ofReal_eq_zero]
    constructor
    · intro hle
      exact (relative_inner_eq_zero_iff ρ σ hker).mp (le_antisymm hle (relative_inner_nonneg ρ σ hker))
    · rintro rfl
      simp
  · simp only [hker, ↓reduceIte]
    constructor
    · intro h; exact absurd h ENNReal.top_ne_zero
    · rintro rfl; exact absurd le_rfl hker

private theorem tendsto_rpow_diff_div (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Filter.Tendsto (fun h : ℝ => a * (1 - (b / a) ^ h) / h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (a * (Real.log a - Real.log b))) := by
  have hc : 0 < b / a := div_pos hb ha
  have hd : HasDerivAt (fun h : ℝ => (b / a) ^ h) (Real.log (b / a)) 0 := by
    have hexp : (fun h : ℝ => (b / a) ^ h) = (fun h : ℝ => Real.exp (Real.log (b / a) * h)) := by
      funext h; exact Real.rpow_def_of_pos hc h
    rw [hexp]
    have h1 := (Real.hasDerivAt_exp (Real.log (b / a) * (0 : ℝ))).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_mul (Real.log (b / a)))
    have h2 : HasDerivAt (fun h : ℝ => Real.exp (Real.log (b / a) * h))
        (Real.exp (Real.log (b / a) * 0) * (Real.log (b / a) * 1)) 0 := h1
    simpa [mul_zero, Real.exp_zero, one_mul, mul_one] using h2
  have hsl : Filter.Tendsto (fun h : ℝ => ((b / a) ^ h - (b / a) ^ (0 : ℝ)) / h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log (b / a))) := by
    have h1 := hd.tendsto_slope_zero_right
    simpa [smul_eq_mul, div_eq_inv_mul, Real.rpow_zero] using h1
  have h2 := hsl.const_mul (-a)
  have heq : ∀ h : ℝ, (-a) * (((b / a) ^ h - (b / a) ^ (0 : ℝ)) / h) =
      a * (1 - (b / a) ^ h) / h := fun h => by
    rw [Real.rpow_zero]
    ring
  have hlim : (-a) * Real.log (b / a) = a * (Real.log a - Real.log b) := by
    rw [Real.log_div hb.ne' ha.ne']
    ring
  rw [hlim] at h2
  exact h2.congr heq

theorem relative_inner_posDef_joint_convex {A₁ A₂ B₁ B₂ : HermitianMat d ℂ}
    (hA1 : A₁.mat.PosDef) (hA2 : A₂.mat.PosDef) (hB1 : B₁.mat.PosDef) (hB2 : B₂.mat.PosDef)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let A : HermitianMat d ℂ := s • A₁ + (1 - s) • A₂
    let B : HermitianMat d ℂ := s • B₁ + (1 - s) • B₂
    ⟪A, A.log - B.log⟫ ≤ s * ⟪A₁, A₁.log - B₁.log⟫ + (1 - s) * ⟪A₂, A₂.log - B₂.log⟫ := by
  intro A B
  have hA : A.mat.PosDef := posDef_convex_comb hA1 hA2 hs0 hs1
  have hB : B.mat.PosDef := posDef_convex_comb hB1 hB2 hs0 hs1
  let g : HermitianMat d ℂ → HermitianMat d ℂ → ℝ → ℝ := fun X Y h =>
    (X.trace - ((1 : Matrix d d ℂ)ᴴ * (X ^ (1 - h)).mat * 1 * (Y ^ h).mat).trace.re) / h
  have htend : ∀ (X Y : HermitianMat d ℂ), X.mat.PosDef → Y.mat.PosDef →
      Filter.Tendsto (g X Y) (nhdsWithin 0 (Set.Ioi 0)) (nhds ⟪X, X.log - Y.log⟫) := by
    intro X Y hX hY
    let WU : 𝐔[d] := star X.H.eigenvectorUnitary * Y.H.eigenvectorUnitary
    have hWU : WU.val = X.H.eigenvectorUnitary.valᴴ * Y.H.eigenvectorUnitary.val := rfl
    have hrow : ∀ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 = 1 := unitary_row_sq WU
    have hfun : ∀ h : ℝ, g X Y h =
        ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 *
          (X.H.eigenvalues i * (1 - (Y.H.eigenvalues j / X.H.eigenvalues i) ^ h) / h) := fun h => by
      simp only [g]
      rw [trace_rpow_conj_eq_sum X Y 1 (1 - h) h, ← HermitianMat.sum_eigenvalues_eq_trace X]
      have htr : ∑ i : d, X.H.eigenvalues i =
          ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 * X.H.eigenvalues i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_mul, hrow i, one_mul]
      rw [htr, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hW1 : (X.H.eigenvectorUnitary.valᴴ * (1 : Matrix d d ℂ) * Y.H.eigenvectorUnitary.val) i j =
          WU.val i j := by rw [Matrix.mul_one, hWU]
      rw [hW1]
      have hpow : X.H.eigenvalues i ^ (1 - h) * Y.H.eigenvalues j ^ h =
          X.H.eigenvalues i * (Y.H.eigenvalues j / X.H.eigenvalues i) ^ h := by
        have hx := hX.eigenvalues_pos i
        have hy := hY.eigenvalues_pos j
        rw [Real.div_rpow hy.le hx.le, sub_eq_add_neg, Real.rpow_add hx, Real.rpow_one,
          Real.rpow_neg hx.le]
        ring
      rw [hpow]
      ring
    rw [relative_inner_eq_sum]
    have hsum_tend : ∀ (s₁ : Finset d) (F : d → ℝ → ℝ) (L : d → ℝ),
        (∀ x ∈ s₁, Filter.Tendsto (F x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (L x))) →
        Filter.Tendsto (fun h => ∑ x ∈ s₁, F x h) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (∑ x ∈ s₁, L x)) := by
      intro s₁ F L hF
      classical
      induction s₁ using Finset.induction_on with
      | empty => simp
      | insert x s' hx ih =>
        simp_rw [Finset.sum_insert hx]
        exact (hF x (Finset.mem_insert_self x s')).add
          (ih fun y hy => hF y (Finset.mem_insert_of_mem hy))
    have ht : Filter.Tendsto (fun h : ℝ => ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 *
          (X.H.eigenvalues i * (1 - (Y.H.eigenvalues j / X.H.eigenvalues i) ^ h) / h))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 *
          (X.H.eigenvalues i * (Real.log (X.H.eigenvalues i) - Real.log (Y.H.eigenvalues j))))) := by
      refine hsum_tend Finset.univ _ _ fun i _ => hsum_tend Finset.univ _ _ fun j _ => ?_
      exact (tendsto_rpow_diff_div (X.H.eigenvalues i) (Y.H.eigenvalues j)
        (hX.eigenvalues_pos i) (hY.eigenvalues_pos j)).const_mul _
    simpa only [hWU] using ht.congr (fun h => (hfun h).symm)
  have hev : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      g A B h ≤ s * g A₁ B₁ h + (1 - s) * g A₂ B₂ h := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
    have hh0 : 0 < h := hh.1
    have hh1 : h < 1 := hh.2
    have hlieb := lieb_concavity (p := 1 - h) (by linarith) (by linarith) hA1 hA2 hB1 hB2 1 hs0 hs1
    have h1sub : (1 : ℝ) - (1 - h) = h := by ring
    rw [h1sub] at hlieb
    have htr : A.trace = s * A₁.trace + (1 - s) * A₂.trace := by
      simp only [A, HermitianMat.trace_add, HermitianMat.trace_smul]
    simp only [g]
    set t0 : ℝ := ((1 : Matrix d d ℂ)ᴴ * (A ^ (1 - h)).mat * 1 * (B ^ h).mat).trace.re
    set t1 : ℝ := ((1 : Matrix d d ℂ)ᴴ * (A₁ ^ (1 - h)).mat * 1 * (B₁ ^ h).mat).trace.re
    set t2 : ℝ := ((1 : Matrix d d ℂ)ᴴ * (A₂ ^ (1 - h)).mat * 1 * (B₂ ^ h).mat).trace.re
    have hlieb' : s * t1 + (1 - s) * t2 ≤ t0 := hlieb
    set a0 : ℝ := A.trace
    set a1 : ℝ := A₁.trace
    set a2 : ℝ := A₂.trace
    have htr' : a0 = s * a1 + (1 - s) * a2 := htr
    have hle : a0 - t0 ≤ s * (a1 - t1) + (1 - s) * (a2 - t2) := by linarith
    have hdiv := div_le_div_of_nonneg_right hle hh0.le
    calc (a0 - t0) / h
      _ ≤ (s * (a1 - t1) + (1 - s) * (a2 - t2)) / h := hdiv
      _ = s * ((a1 - t1) / h) + (1 - s) * ((a2 - t2) / h) := by ring
  exact le_of_tendsto_of_tendsto (htend A B hA hB)
    (((htend A₁ B₁ hA1 hB1).const_mul s).add ((htend A₂ B₂ hA2 hB2).const_mul (1 - s))) hev

theorem add_smul_one_cfc_mat (A : HermitianMat d ℂ) (ε : ℝ) (f : ℝ → ℝ) :
    ((A + ε • 1).cfc f).mat =
      A.H.eigenvectorUnitary.val *
        Matrix.diagonal (fun i => (f (A.H.eigenvalues i + ε) : ℂ)) *
        A.H.eigenvectorUnitary.valᴴ := by
  let U := A.H.eigenvectorUnitary
  have heq : A + ε • 1 = (HermitianMat.diagonal ℂ (fun i => A.H.eigenvalues i + ε)).conj U.val := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_one,
      HermitianMat.conj_apply_mat, HermitianMat.diagonal_mat]
    have hsA : A.mat = U.val * Matrix.diagonal (fun i => (A.H.eigenvalues i : ℂ)) * U.valᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        A.H.spectral_theorem
    have h1 : (ε : ℂ) • (1 : Matrix d d ℂ) = U.val * Matrix.diagonal (fun _ : d => (ε : ℂ)) * U.valᴴ := by
      have hd : Matrix.diagonal (fun _ : d => (ε : ℂ)) = (ε : ℂ) • (1 : Matrix d d ℂ) := by
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, unitary_mul_conj U]
    conv_lhs => rw [hsA, h1]
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext i j
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Complex.ofReal_add]
    split_ifs <;> simp
  rw [heq, HermitianMat.cfc_conj_unitary, HermitianMat.cfc_diagonal]
  simp only [HermitianMat.conj_apply_mat, HermitianMat.diagonal_mat, U]
  rfl

theorem relative_inner_tendsto_eps {A B : HermitianMat d ℂ}
    (hB : 0 ≤ B) (hker : B.ker ≤ A.ker) :
    Filter.Tendsto (fun ε : ℝ => ⟪A + ε • 1, (A + ε • 1).log - (B + ε • 1).log⟫)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ⟪A, A.log - B.log⟫) := by
  let UA := A.H.eigenvectorUnitary.val
  let UB := B.H.eigenvectorUnitary.val
  let WU : 𝐔[d] := star A.H.eigenvectorUnitary * B.H.eigenvectorUnitary
  have hWU : WU.val = UAᴴ * UB := rfl
  have hrow : ∀ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 = 1 := unitary_row_sq WU
  have hval : ∀ ε : ℝ, ⟪A + ε • 1, (A + ε • 1).log - (B + ε • 1).log⟫ =
      ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 *
        ((A.H.eigenvalues i + ε) *
          (Real.log (A.H.eigenvalues i + ε) - Real.log (B.H.eigenvalues j + ε))) := fun ε => by
    have hAε : (A + ε • 1).mat = UA * Matrix.diagonal (fun i => ((A.H.eigenvalues i + ε : ℝ) : ℂ)) * UAᴴ := by
      have h := add_smul_one_cfc_mat A ε id
      rw [HermitianMat.cfc_id] at h
      exact h
    have hAlog : (A + ε • 1).log.mat =
        UA * Matrix.diagonal (fun i => (Real.log (A.H.eigenvalues i + ε) : ℂ)) * UAᴴ :=
      add_smul_one_cfc_mat A ε Real.log
    have hBlog : (B + ε • 1).log.mat =
        UB * Matrix.diagonal (fun j => (Real.log (B.H.eigenvalues j + ε) : ℂ)) * UBᴴ :=
      add_smul_one_cfc_mat B ε Real.log
    rw [HermitianMat.inner_sub_left]
    have h1 : ⟪A + ε • 1, (A + ε • 1).log⟫ =
        ∑ i : d, (A.H.eigenvalues i + ε) * Real.log (A.H.eigenvalues i + ε) := by
      rw [HermitianMat.inner_eq_re_trace, hAε, hAlog]
      have hmul : (UA * Matrix.diagonal (fun i => ((A.H.eigenvalues i + ε : ℝ) : ℂ)) * UAᴴ) *
          (UA * Matrix.diagonal (fun i => (Real.log (A.H.eigenvalues i + ε) : ℂ)) * UAᴴ) =
          UA * (Matrix.diagonal (fun i => ((A.H.eigenvalues i + ε : ℝ) : ℂ)) *
            ((UAᴴ * UA) * Matrix.diagonal (fun i => (Real.log (A.H.eigenvalues i + ε) : ℂ)))) * UAᴴ := by
        simp only [Matrix.mul_assoc]
      rw [hmul, unitary_conj_mul A.H.eigenvectorUnitary, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
        Matrix.trace_mul_cycle, unitary_conj_mul A.H.eigenvectorUnitary, Matrix.one_mul,
        Matrix.trace_diagonal]
      simp only [Complex.re_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h2 : ⟪A + ε • 1, (B + ε • 1).log⟫ =
        ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 *
          ((A.H.eigenvalues i + ε) * Real.log (B.H.eigenvalues j + ε)) := by
      rw [HermitianMat.inner_eq_re_trace, hAε, hBlog]
      have hW' : WU.valᴴ = UBᴴ * UA := by
        rw [hWU, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      have hassoc : (UA * Matrix.diagonal (fun i => ((A.H.eigenvalues i + ε : ℝ) : ℂ)) * UAᴴ) *
          (UB * Matrix.diagonal (fun j => (Real.log (B.H.eigenvalues j + ε) : ℂ)) * UBᴴ) =
          UA * (Matrix.diagonal (fun i => ((A.H.eigenvalues i + ε : ℝ) : ℂ)) * (UAᴴ * UB) *
            Matrix.diagonal (fun j => (Real.log (B.H.eigenvalues j + ε) : ℂ)) * UBᴴ) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, Matrix.trace_mul_comm]
      have htr : Matrix.diagonal (fun i => ((A.H.eigenvalues i + ε : ℝ) : ℂ)) * (UAᴴ * UB) *
          Matrix.diagonal (fun j => (Real.log (B.H.eigenvalues j + ε) : ℂ)) * UBᴴ * UA =
          Matrix.diagonal (fun i => ((A.H.eigenvalues i + ε : ℝ) : ℂ)) * WU.val *
            Matrix.diagonal (fun j => (Real.log (B.H.eigenvalues j + ε) : ℂ)) * WU.valᴴ := by
        rw [hW', hWU]; simp only [Matrix.mul_assoc]
      rw [htr, trace_diag_mul_diag_conj WU.val (fun i => A.H.eigenvalues i + ε)
        (fun j => Real.log (B.H.eigenvalues j + ε))]
      simp only [Complex.re_sum, Complex.ofReal_re]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hr : (A.H.eigenvalues i + ε) * Real.log (A.H.eigenvalues i + ε) =
        ∑ j : d, ‖WU.val i j‖ ^ 2 * ((A.H.eigenvalues i + ε) * Real.log (A.H.eigenvalues i + ε)) := by
      rw [← Finset.sum_mul, hrow i, one_mul]
    rw [hr, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [relative_inner_eq_sum]
  have hsum_tend : ∀ (s₁ : Finset d) (F : d → ℝ → ℝ) (L : d → ℝ),
      (∀ x ∈ s₁, Filter.Tendsto (F x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (L x))) →
      Filter.Tendsto (fun ε => ∑ x ∈ s₁, F x ε) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∑ x ∈ s₁, L x)) := by
    intro s₁ F L hF
    classical
    induction s₁ using Finset.induction_on with
    | empty => simp
    | insert x s' hx ih =>
      simp_rw [Finset.sum_insert hx]
      exact (hF x (Finset.mem_insert_self x s')).add
        (ih fun y hy => hF y (Finset.mem_insert_of_mem hy))
  have ht : Filter.Tendsto (fun ε : ℝ => ∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 *
        ((A.H.eigenvalues i + ε) *
          (Real.log (A.H.eigenvalues i + ε) - Real.log (B.H.eigenvalues j + ε))))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ i : d, ∑ j : d, ‖WU.val i j‖ ^ 2 *
        (A.H.eigenvalues i * (Real.log (A.H.eigenvalues i) - Real.log (B.H.eigenvalues j))))) := by
    refine hsum_tend Finset.univ _ _ fun i _ => hsum_tend Finset.univ _ _ fun j _ => ?_
    by_cases hW0 : WU.val i j = 0
    · simp only [hW0, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
      exact tendsto_const_nhds
    · refine Filter.Tendsto.const_mul _ ?_
      have hb0 : 0 ≤ B.H.eigenvalues j := (HermitianMat.zero_le_iff.mp hB).eigenvalues_nonneg j
      by_cases hbj : B.H.eigenvalues j = 0
      · have hai : A.H.eigenvalues i = 0 := by
          by_contra hne
          exact hW0 (hWU ▸ overlap_eq_zero_of_ker_le hker hne hbj)
        simp only [hai, hbj, zero_add, sub_self, mul_zero]
        exact tendsto_const_nhds
      · have hbpos : 0 < B.H.eigenvalues j := lt_of_le_of_ne hb0 (Ne.symm hbj)
        have h1 : Filter.Tendsto (fun ε : ℝ => (A.H.eigenvalues i + ε) * Real.log (A.H.eigenvalues i + ε))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (A.H.eigenvalues i * Real.log (A.H.eigenvalues i))) := by
          have hc : Continuous (fun ε : ℝ => -Real.negMulLog (A.H.eigenvalues i + ε)) :=
            (Real.continuous_negMulLog.comp (continuous_const.add continuous_id)).neg
          have ht1 : Filter.Tendsto (fun ε : ℝ => -Real.negMulLog (A.H.eigenvalues i + ε))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (-Real.negMulLog (A.H.eigenvalues i + 0))) :=
            (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          have hfun : ∀ ε : ℝ, -Real.negMulLog (A.H.eigenvalues i + ε) =
              (A.H.eigenvalues i + ε) * Real.log (A.H.eigenvalues i + ε) := fun ε => by
            unfold Real.negMulLog; ring
          have hlim : -Real.negMulLog (A.H.eigenvalues i + 0) =
              A.H.eigenvalues i * Real.log (A.H.eigenvalues i) := by
            unfold Real.negMulLog; simp
          rw [hlim] at ht1
          exact ht1.congr hfun
        have h2 : Filter.Tendsto (fun ε : ℝ => (A.H.eigenvalues i + ε) * Real.log (B.H.eigenvalues j + ε))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (A.H.eigenvalues i * Real.log (B.H.eigenvalues j))) := by
          have hid : Filter.Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
            Filter.tendsto_id.mono_left nhdsWithin_le_nhds
          have ha_t : Filter.Tendsto (fun ε : ℝ => A.H.eigenvalues i + ε) (nhdsWithin 0 (Set.Ioi 0))
              (nhds (A.H.eigenvalues i)) := by
            simpa only [add_zero] using (tendsto_const_nhds (x := A.H.eigenvalues i)).add hid
          have hb_t : Filter.Tendsto (fun ε : ℝ => Real.log (B.H.eigenvalues j + ε))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log (B.H.eigenvalues j))) := by
            have hadd : Filter.Tendsto (fun ε : ℝ => B.H.eigenvalues j + ε) (nhdsWithin 0 (Set.Ioi 0))
                (nhds (B.H.eigenvalues j)) := by
              simpa only [add_zero] using (tendsto_const_nhds (x := B.H.eigenvalues j)).add hid
            exact (Real.continuousAt_log hbpos.ne').tendsto.comp hadd
          exact ha_t.mul hb_t
        have hsub := h1.sub h2
        simpa only [mul_sub] using hsub
  simpa only [hWU] using ht.congr (fun ε => (hval ε).symm)

theorem ker_convex_comb_le {A₁ A₂ B₁ B₂ : HermitianMat d ℂ}
    (hB1 : 0 ≤ B₁) (hB2 : 0 ≤ B₂)
    (hker1 : B₁.ker ≤ A₁.ker) (hker2 : B₂.ker ≤ A₂.ker)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (s • B₁ + (1 - s) • B₂).ker ≤ (s • A₁ + (1 - s) • A₂).ker := by
  intro v hv
  rw [HermitianMat.ker, LinearMap.mem_ker] at hv ⊢
  have hinner : (inner ℂ v ((s • B₁ + (1 - s) • B₂).toLin v)).re = 0 := by
    rw [hv, inner_zero_right, Complex.zero_re]
  have hlin : (s • B₁ + (1 - s) • B₂).toLin v =
      (s : ℂ) • B₁.toLin v + ((1 - s : ℝ) : ℂ) • B₂.toLin v := by
    apply WithLp.ofLp_injective 2
    change (s • B₁ + (1 - s) • B₂).mat.mulVec v.ofLp =
      (s : ℂ) • B₁.mat.mulVec v.ofLp + ((1 - s : ℝ) : ℂ) • B₂.mat.mulVec v.ofLp
    rw [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_smul,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  rw [hlin, inner_add_right, inner_smul_right, inner_smul_right, Complex.add_re,
    Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hinner
  have hdot_eq : ∀ (M : HermitianMat d ℂ),
      inner ℂ v (M.toLin v) = star v.ofLp ⬝ᵥ M.mat.mulVec v.ofLp := fun M => by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    exact dotProduct_comm _ _
  have hnn1 : 0 ≤ (inner ℂ v (B₁.toLin v)).re := by
    rw [hdot_eq B₁]
    exact (Complex.le_def.mp (posSemidef_dot_nonneg (HermitianMat.zero_le_iff.mp hB1) v.ofLp)).1
  have hnn2 : 0 ≤ (inner ℂ v (B₂.toLin v)).re := by
    rw [hdot_eq B₂]
    exact (Complex.le_def.mp (posSemidef_dot_nonneg (HermitianMat.zero_le_iff.mp hB2) v.ofLp)).1
  have hlinA : (s • A₁ + (1 - s) • A₂).toLin v =
      (s : ℂ) • A₁.toLin v + ((1 - s : ℝ) : ℂ) • A₂.toLin v := by
    apply WithLp.ofLp_injective 2
    change (s • A₁ + (1 - s) • A₂).mat.mulVec v.ofLp =
      (s : ℂ) • A₁.mat.mulVec v.ofLp + ((1 - s : ℝ) : ℂ) • A₂.mat.mulVec v.ofLp
    rw [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_smul,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  rw [hlinA]
  have hker_of_re0 : ∀ (M : HermitianMat d ℂ), 0 ≤ M → (inner ℂ v (M.toLin v)).re = 0 → v ∈ M.ker := by
    intro M hM h0
    rw [HermitianMat.ker, LinearMap.mem_ker]
    have hpsd := HermitianMat.zero_le_iff.mp hM
    have hge := posSemidef_dot_nonneg hpsd v.ofLp
    have hdot : star v.ofLp ⬝ᵥ M.mat.mulVec v.ofLp = 0 := by
      apply Complex.ext
      · rw [hdot_eq M] at h0; exact h0
      · exact (Complex.le_def.mp hge).2.symm
    have hsqrt_sq : M.sqrt.mat * M.sqrt.mat = M.mat := by
      simpa [HermitianMat.mat_pow, sq] using congrArg HermitianMat.mat (HermitianMat.sqrt_sq hM)
    have hsq_norm : star (M.sqrt.mat.mulVec v.ofLp) ⬝ᵥ M.sqrt.mat.mulVec v.ofLp = 0 := by
      calc star (M.sqrt.mat.mulVec v.ofLp) ⬝ᵥ M.sqrt.mat.mulVec v.ofLp
        _ = (star v.ofLp ᵥ* M.sqrt.matᴴ) ⬝ᵥ M.sqrt.mat.mulVec v.ofLp := by rw [Matrix.star_mulVec]
        _ = (star v.ofLp ᵥ* M.sqrt.mat) ⬝ᵥ M.sqrt.mat.mulVec v.ofLp := by rw [M.sqrt.H.eq]
        _ = star v.ofLp ⬝ᵥ M.sqrt.mat.mulVec (M.sqrt.mat.mulVec v.ofLp) :=
            (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star v.ofLp ⬝ᵥ (M.sqrt.mat * M.sqrt.mat).mulVec v.ofLp := by
            rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hsqrt_sq, hdot]
    have hsv0 : M.sqrt.mat.mulVec v.ofLp = 0 := by
      funext i
      have hsum0 : ∑ k : d, ‖M.sqrt.mat.mulVec v.ofLp k‖ ^ 2 = 0 := by
        have hre := congrArg Complex.re hsq_norm
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at hre
        have hterm : ∀ k : d, (star (M.sqrt.mat.mulVec v.ofLp k) * M.sqrt.mat.mulVec v.ofLp k).re =
            ‖M.sqrt.mat.mulVec v.ofLp k‖ ^ 2 := fun k => by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        simpa only [hterm] using hre
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
    apply WithLp.ofLp_injective 2
    change M.mat.mulVec v.ofLp = 0
    rw [← hsqrt_sq, ← Matrix.mulVec_mulVec, hsv0, Matrix.mulVec_zero]
  have hterm1 : (s : ℂ) • A₁.toLin v = 0 := by
    by_cases hs : s = 0
    · simp [hs]
    · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
      have h0 : (inner ℂ v (B₁.toLin v)).re = 0 := by nlinarith [sub_nonneg.mpr hs1]
      have hvA1 : A₁.toLin v = 0 := LinearMap.mem_ker.mp (hker1 (hker_of_re0 B₁ hB1 h0))
      rw [hvA1, smul_zero]
  have hterm2 : ((1 - s : ℝ) : ℂ) • A₂.toLin v = 0 := by
    by_cases hs : s = 1
    · simp [hs]
    · have hspos : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne hs1 hs)
      have h0 : (inner ℂ v (B₂.toLin v)).re = 0 := by nlinarith
      have hvA2 : A₂.toLin v = 0 := LinearMap.mem_ker.mp (hker2 (hker_of_re0 B₂ hB2 h0))
      rw [hvA2, smul_zero]
  rw [hterm1, hterm2, add_zero]

theorem add_eps_posDef {A : HermitianMat d ℂ} (hA : 0 ≤ A) {ε : ℝ} (hε : 0 < ε) :
    (A + ε • 1).mat.PosDef := by
  rw [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_one,
    Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(A + ε • 1).H, fun x hx => ?_⟩
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  have h1 : 0 ≤ star x ⬝ᵥ A.mat.mulVec x := posSemidef_dot_nonneg (HermitianMat.zero_le_iff.mp hA) x
  have h2 : 0 < (ε : ℂ) * (star x ⬝ᵥ x) := by
    have hxpos : 0 < star x ⬝ᵥ x := by
      have h1' := posDef_dot_pos (Matrix.PosDef.one (n := d) (R := ℂ)) hx
      simpa using h1'
    exact mul_pos (Complex.zero_lt_real.mpr hε) hxpos
  exact add_pos_of_nonneg_of_pos h1 h2

theorem relative_inner_joint_convex {A₁ A₂ B₁ B₂ : HermitianMat d ℂ}
    (hA1 : 0 ≤ A₁) (hA2 : 0 ≤ A₂) (hB1 : 0 ≤ B₁) (hB2 : 0 ≤ B₂)
    (hker1 : B₁.ker ≤ A₁.ker) (hker2 : B₂.ker ≤ A₂.ker)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let A := s • A₁ + (1 - s) • A₂
    let B := s • B₁ + (1 - s) • B₂
    ⟪A, A.log - B.log⟫ ≤ s * ⟪A₁, A₁.log - B₁.log⟫ + (1 - s) * ⟪A₂, A₂.log - B₂.log⟫ := by
  intro A B
  have hA : 0 ≤ A := herm_add_nonneg (herm_smul_nonneg hs0 hA1) (herm_smul_nonneg (sub_nonneg.mpr hs1) hA2)
  have hB : 0 ≤ B := herm_add_nonneg (herm_smul_nonneg hs0 hB1) (herm_smul_nonneg (sub_nonneg.mpr hs1) hB2)
  have hker : B.ker ≤ A.ker := ker_convex_comb_le hB1 hB2 hker1 hker2 hs0 hs1
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ⟪A + ε • 1, (A + ε • 1).log - (B + ε • 1).log⟫ ≤
        s * ⟪A₁ + ε • 1, (A₁ + ε • 1).log - (B₁ + ε • 1).log⟫ +
        (1 - s) * ⟪A₂ + ε • 1, (A₂ + ε • 1).log - (B₂ + ε • 1).log⟫ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hpd := relative_inner_posDef_joint_convex
      (add_eps_posDef hA1 hε) (add_eps_posDef hA2 hε)
      (add_eps_posDef hB1 hε) (add_eps_posDef hB2 hε) hs0 hs1
    have hAeq : s • (A₁ + ε • 1) + (1 - s) • (A₂ + ε • 1) = A + ε • 1 := by
      simp only [A, smul_add, smul_smul]; module
    have hBeq : s • (B₁ + ε • 1) + (1 - s) • (B₂ + ε • 1) = B + ε • 1 := by
      simp only [B, smul_add, smul_smul]; module
    rw [hAeq, hBeq] at hpd
    exact hpd
  exact le_of_tendsto_of_tendsto (relative_inner_tendsto_eps hB hker)
    (((relative_inner_tendsto_eps hB1 hker1).const_mul s).add
      ((relative_inner_tendsto_eps hB2 hker2).const_mul (1 - s))) hev

theorem qRelativeEnt_joint_convexity (p : Prob) (ρ₁ ρ₂ σ₁ σ₂ : MState d) :
    qRelativeEnt (MState.mix p ρ₁ ρ₂) (MState.mix p σ₁ σ₂) ≤
      ENNReal.ofReal (p : ℝ) * qRelativeEnt ρ₁ σ₁ +
        ENNReal.ofReal (1 - (p : ℝ)) * qRelativeEnt ρ₂ σ₂ := by
  by_cases hp0 : (p : ℝ) = 0
  · have hmixρ : MState.mix p ρ₁ ρ₂ = ρ₂ := by
      apply MState.ext; simp [MState.mix, hp0]
    have hmixσ : MState.mix p σ₁ σ₂ = σ₂ := by
      apply MState.ext; simp [MState.mix, hp0]
    rw [hmixρ, hmixσ, hp0]
    simp
  · by_cases hp1 : (p : ℝ) = 1
    · have hmixρ : MState.mix p ρ₁ ρ₂ = ρ₁ := by
        apply MState.ext; simp [MState.mix, hp1]
      have hmixσ : MState.mix p σ₁ σ₂ = σ₁ := by
        apply MState.ext; simp [MState.mix, hp1]
      rw [hmixρ, hmixσ, hp1]
      simp
    · have hp_pos : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (Ne.symm hp0)
      have hq_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr (lt_of_le_of_ne p.2.2 hp1)
      unfold qRelativeEnt
      by_cases hk1 : σ₁.M.ker ≤ ρ₁.M.ker
      · by_cases hk2 : σ₂.M.ker ≤ ρ₂.M.ker
        · have hk : (MState.mix p σ₁ σ₂).M.ker ≤ (MState.mix p ρ₁ ρ₂).M.ker :=
            ker_convex_comb_le σ₁.nonneg σ₂.nonneg hk1 hk2 p.2.1 p.2.2
          simp only [hk, hk1, hk2, ↓reduceIte]
          rw [← ENNReal.ofReal_mul p.2.1, ← ENNReal.ofReal_mul (sub_nonneg.mpr p.2.2),
            ← ENNReal.ofReal_add (mul_nonneg p.2.1 (relative_inner_nonneg ρ₁ σ₁ hk1))
              (mul_nonneg (sub_nonneg.mpr p.2.2) (relative_inner_nonneg ρ₂ σ₂ hk2))]
          exact ENNReal.ofReal_le_ofReal (relative_inner_joint_convex
            ρ₁.nonneg ρ₂.nonneg σ₁.nonneg σ₂.nonneg hk1 hk2 p.2.1 p.2.2)
        · simp only [hk2, ↓reduceIte, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hq_pos).ne', add_top]
          exact le_top
      · simp only [hk1, ↓reduceIte, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp_pos).ne', top_add]
        exact le_top

theorem qRelativeEnt_joint_convexity_finset {ι : Type*} [Fintype ι]
    (w : ProbDistribution ι) (ρs σs : ι → MState d) :
    qRelativeEnt (MState.mixFinset w ρs) (MState.mixFinset w σs) ≤
      ∑ i : ι, ENNReal.ofReal (w i : ℝ) * qRelativeEnt (ρs i) (σs i) := by
  classical
  have hgen : ∀ (s : Finset ι) (f : ι → ℝ) (_hf : ∀ i ∈ s, 0 ≤ f i) (_h1 : ∑ i ∈ s, f i = 1)
      (ρM σM : MState d),
      ρM.M = ∑ i ∈ s, f i • (ρs i).M → σM.M = ∑ i ∈ s, f i • (σs i).M →
      qRelativeEnt ρM σM ≤ ∑ i ∈ s, ENNReal.ofReal (f i) * qRelativeEnt (ρs i) (σs i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro f _ h1 _ _ _ _
      simp at h1
    | insert a s ha ih =>
      intro f hf h1 ρM σM hρM hσM
      rw [Finset.sum_insert ha] at h1
      have hfa0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hrest0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hfa1 : f a ≤ 1 := by linarith
      by_cases hfa_eq1 : f a = 1
      · have hrest_eq0 : ∑ i ∈ s, f i = 0 := by linarith
        have hzero : ∀ i ∈ s, f i = 0 := fun i hi =>
          (Finset.sum_eq_zero_iff_of_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj)).mp
            hrest_eq0 i hi
        have hρeq : ρM = ρs a := by
          apply MState.ext
          rw [hρM, Finset.sum_insert ha, hfa_eq1, one_smul]
          have hs0 : ∑ i ∈ s, f i • (ρs i).M = 0 := Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_smul]
          rw [hs0, add_zero]
        have hσeq : σM = σs a := by
          apply MState.ext
          rw [hσM, Finset.sum_insert ha, hfa_eq1, one_smul]
          have hs0 : ∑ i ∈ s, f i • (σs i).M = 0 := Finset.sum_eq_zero fun i hi => by rw [hzero i hi, zero_smul]
          rw [hs0, add_zero]
        rw [hρeq, hσeq, Finset.sum_insert ha, hfa_eq1, ENNReal.ofReal_one, one_mul]
        exact le_self_add
      · have hrest_pos : 0 < 1 - f a := sub_pos.mpr (lt_of_le_of_ne hfa1 hfa_eq1)
        have hrest_eq : ∑ i ∈ s, f i = 1 - f a := by linarith
        let g : ι → ℝ := fun i => f i / (1 - f a)
        have hg_nn : ∀ i ∈ s, 0 ≤ g i := fun i hi =>
          div_nonneg (hf i (Finset.mem_insert_of_mem hi)) hrest_pos.le
        have hg1 : ∑ i ∈ s, g i = 1 := by
          simp only [g, ← Finset.sum_div, hrest_eq, div_self hrest_pos.ne']
        let ρs_tail : MState d :=
          { M := ∑ i ∈ s, g i • (ρs i).M
            nonneg := herm_finset_sum_nonneg s _ fun i hi => herm_smul_nonneg (hg_nn i hi) (ρs i).nonneg
            tr := by
              rw [herm_trace_finset_sum]
              simp_rw [HermitianMat.trace_smul, (ρs _).tr, mul_one]
              exact hg1 }
        let σs_tail : MState d :=
          { M := ∑ i ∈ s, g i • (σs i).M
            nonneg := herm_finset_sum_nonneg s _ fun i hi => herm_smul_nonneg (hg_nn i hi) (σs i).nonneg
            tr := by
              rw [herm_trace_finset_sum]
              simp_rw [HermitianMat.trace_smul, (σs _).tr, mul_one]
              exact hg1 }
        let p : Prob := ⟨f a, hfa0, hfa1⟩
        have hρmix : ρM = MState.mix p (ρs a) ρs_tail := by
          apply MState.ext
          rw [hρM, Finset.sum_insert ha]
          simp only [MState.mix, p, ρs_tail, Finset.smul_sum, smul_smul]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [g]
          rw [mul_div_cancel₀ _ hrest_pos.ne']
        have hσmix : σM = MState.mix p (σs a) σs_tail := by
          apply MState.ext
          rw [hσM, Finset.sum_insert ha]
          simp only [MState.mix, p, σs_tail, Finset.smul_sum, smul_smul]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [g]
          rw [mul_div_cancel₀ _ hrest_pos.ne']
        rw [hρmix, hσmix, Finset.sum_insert ha]
        calc qRelativeEnt (MState.mix p (ρs a) ρs_tail) (MState.mix p (σs a) σs_tail)
          _ ≤ ENNReal.ofReal (f a) * qRelativeEnt (ρs a) (σs a) +
                ENNReal.ofReal (1 - f a) * qRelativeEnt ρs_tail σs_tail :=
              qRelativeEnt_joint_convexity p (ρs a) ρs_tail (σs a) σs_tail
          _ ≤ ENNReal.ofReal (f a) * qRelativeEnt (ρs a) (σs a) +
                ENNReal.ofReal (1 - f a) * ∑ i ∈ s, ENNReal.ofReal (g i) * qRelativeEnt (ρs i) (σs i) := by
              gcongr
              exact ih g hg_nn hg1 ρs_tail σs_tail rfl rfl
          _ = ENNReal.ofReal (f a) * qRelativeEnt (ρs a) (σs a) +
                ∑ i ∈ s, ENNReal.ofReal (f i) * qRelativeEnt (ρs i) (σs i) := by
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [← mul_assoc, ← ENNReal.ofReal_mul hrest_pos.le]
              simp only [g]
              rw [mul_div_cancel₀ _ hrest_pos.ne']
  exact hgen Finset.univ (fun i => (w i : ℝ)) (fun i _ => (w i).2.1) w.normalized
    (MState.mixFinset w ρs) (MState.mixFinset w σs) rfl rfl

end UmegakiRelativeEntropy
