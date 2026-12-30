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

private theorem pauliHermitian_mat (x : Fin 4 → ℝ) :
    (pauliHermitian x).mat = pauliMatrix x := rfl

private theorem pauliMatrix_sub (x y : Fin 4 → ℝ) :
    pauliMatrix y - pauliMatrix x = pauliMatrix (y - x) :=
  (congrArg HermitianMat.mat (pauliHermitian.map_sub y x)).symm

private theorem spatialSq_four (x : Fin 4 → ℝ) :
    ∑ i ∈ Finset.univ.erase (0 : Fin 4), (x i) ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  have hset : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
  rw [hset]
  simp [add_assoc]

private theorem minkowskiQuad_four (x : Fin 4 → ℝ) :
    minkowskiQuad x = -(x 0) ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [minkowskiQuad_eq, spatialSq_four]
  ring

private theorem pauliHermitian_single_zero :
    pauliHermitian (Pi.single (0 : Fin 4) (1 : ℝ)) = 1 := by
  apply HermitianMat.ext
  change pauliMatrix (Pi.single (0 : Fin 4) (1 : ℝ)) = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliMatrix, σX, σY, σZ]

theorem pauliMatrix_eq_effectMatrix (x : Fin 4 → ℝ) :
    pauliMatrix x = effectMatrix (x 0) (fun i : Fin 3 => x i.succ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pauliMatrix, effectMatrix, pauliCombo, σX, σY, σZ]

theorem pauliMatrix_trace (x : Fin 4 → ℝ) :
    (pauliMatrix x).trace = ((2 * x 0 : ℝ) : ℂ) := by
  rw [Matrix.trace_fin_two]
  apply Complex.ext
  · simp [pauliMatrix, σX, σY, σZ]
    ring
  · simp [pauliMatrix, σX, σY, σZ]

theorem pauliMatrix_det (x : Fin 4 → ℝ) :
    (pauliMatrix x).det = ((-minkowskiQuad x : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two, minkowskiQuad_four]
  apply Complex.ext
  · simp [pauliMatrix, σX, σY, σZ, sq]
    ring
  · simp [pauliMatrix, σX, σY, σZ, sq]
    ring

theorem pauliMatrix_posSemidef_iff_causal (x : Fin 4 → ℝ) :
    (pauliMatrix x).PosSemidef ↔ CausalPrecedes (0 : Fin 4 → ℝ) x := by
  rw [pauliMatrix_eq_effectMatrix, effectMatrix_posSemidef_iff, Fin.sum_univ_three]
  unfold CausalPrecedes
  rw [sub_zero, minkowskiQuad_four]
  simp only [Pi.zero_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  change (0 ≤ x 0 ∧ x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ x 0 ^ 2) ↔
    (0 ≤ x 0 ∧ -(x 0) ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ 0)
  constructor <;> rintro ⟨h0, hq⟩ <;> exact ⟨h0, by linarith⟩

theorem pauliMatrix_sub_posSemidef_iff_causalPrecedes (x y : Fin 4 → ℝ) :
    (pauliMatrix y - pauliMatrix x).PosSemidef ↔ CausalPrecedes x y := by
  rw [pauliMatrix_sub, pauliMatrix_posSemidef_iff_causal]
  unfold CausalPrecedes
  rw [sub_zero]
  simp only [Pi.zero_apply, Pi.sub_apply, sub_nonneg]

theorem pauliHermitian_le_iff_causalPrecedes (x y : Fin 4 → ℝ) :
    pauliHermitian x ≤ pauliHermitian y ↔ CausalPrecedes x y := by
  rw [HermitianMat.le_iff]
  exact pauliMatrix_sub_posSemidef_iff_causalPrecedes x y

theorem hermitianMat_le_iff_causalPrecedes (X Y : HermitianMat (Fin 2) ℂ) :
    X ≤ Y ↔ CausalPrecedes (pauliHermitian.symm X) (pauliHermitian.symm Y) := by
  have h := pauliHermitian_le_iff_causalPrecedes (pauliHermitian.symm X) (pauliHermitian.symm Y)
  rw [pauliHermitian.apply_symm_apply, pauliHermitian.apply_symm_apply] at h
  exact h

theorem causalPrecedes_4d_iff_minkowskiPrecedes (x y : Fin 4 → ℝ) :
    CausalPrecedes x y ↔ PhysProof.MinkowskiPrecedes x y := by
  unfold CausalPrecedes PhysProof.MinkowskiPrecedes
  rw [minkowskiQuad_four, PhysProof.lorentzInner_apply]
  simp only [Pi.sub_apply]
  constructor <;> rintro ⟨h0, hq⟩ <;> exact ⟨h0, by nlinarith⟩

theorem pauliMatrix_sub_posSemidef_iff_minkowskiPrecedes (x y : Fin 4 → ℝ) :
    (pauliMatrix y - pauliMatrix x).PosSemidef ↔ PhysProof.MinkowskiPrecedes x y :=
  (pauliMatrix_sub_posSemidef_iff_causalPrecedes x y).trans
    (causalPrecedes_4d_iff_minkowskiPrecedes x y)

private theorem pauliMatrix_posDef_iff (v : Fin 4 → ℝ) :
    (pauliMatrix v).PosDef ↔ 0 < v 0 ∧ minkowskiQuad v < 0 := by
  constructor
  · intro h
    have hpd := Matrix.posDef_iff_dotProduct_mulVec.mp h
    have he0 : (![(1 : ℂ), 0] : Fin 2 → ℂ) ≠ 0 := by
      intro h0
      have := congrFun h0 0
      simp at this
    have he1 : (![(0 : ℂ), 1] : Fin 2 → ℂ) ≠ 0 := by
      intro h0
      have := congrFun h0 1
      simp at this
    have h00 := (Complex.pos_iff.mp (hpd.2 he0)).1
    have h11 := (Complex.pos_iff.mp (hpd.2 he1)).1
    have ha : 0 < v 0 + v 3 := by
      simpa [pauliMatrix, σX, σY, σZ, dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h00
    have hd : 0 < v 0 - v 3 := by
      simpa [pauliMatrix, σX, σY, σZ, dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h11
    have hv0 : 0 < v 0 := by linarith
    let z : Fin 2 → ℂ := ![-(v 1 : ℂ) + (v 2 : ℂ) * Complex.I, ((v 0 + v 3 : ℝ) : ℂ)]
    have hz : z ≠ 0 := by
      intro h0
      have h1 := congrArg Complex.re (congrFun h0 1)
      simp only [z, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_re,
        Pi.zero_apply, Complex.zero_re] at h1
      linarith
    have hqz := (Complex.pos_iff.mp (hpd.2 hz)).1
    have hqz_eq : (star z ⬝ᵥ (pauliMatrix v).mulVec z).re =
        (v 0 + v 3) * (v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2) := by
      simp [z, pauliMatrix, σX, σY, σZ, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hqz_eq] at hqz
    have hdet_pos : 0 < v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2 :=
      pos_of_mul_pos_right hqz ha.le
    rw [minkowskiQuad_four]
    exact ⟨hv0, by linarith⟩
  · rintro ⟨hv0, hq⟩
    rw [minkowskiQuad_four] at hq
    set s : ℝ := v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 with hsdef
    have hsnn : 0 ≤ s := by positivity
    set r : ℝ := Real.sqrt s with hrdef
    have hrnn : 0 ≤ r := Real.sqrt_nonneg s
    have hrsq : r ^ 2 = s := Real.sq_sqrt hsnn
    have hrlt : r < v 0 := by nlinarith
    set eps : ℝ := v 0 - r with hepsdef
    have heps : 0 < eps := by linarith
    let w : Fin 4 → ℝ := ![r, v 1, v 2, v 3]
    have hw_psd : (pauliMatrix w).PosSemidef := by
      rw [pauliMatrix_posSemidef_iff_causal]
      refine ⟨by simpa [w] using hrnn, ?_⟩
      rw [sub_zero, minkowskiQuad_four]
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
      nlinarith [hrsq, hsdef]
    have hdecomp : pauliMatrix v = pauliMatrix w + (eps : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [pauliMatrix, w, eps, σX, σY, σZ] <;> ring
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(pauliHermitian v).H, fun z hz => ?_⟩
    rw [hdecomp, Matrix.add_mulVec, dotProduct_add]
    have h1 : (0 : ℂ) ≤ star z ⬝ᵥ (pauliMatrix w).mulVec z :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hw_psd).2 z
    have h2 : (0 : ℂ) < star z ⬝ᵥ ((eps : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).mulVec z := by
      have hz_pos : 0 < (z 0).re ^ 2 + (z 0).im ^ 2 + (z 1).re ^ 2 + (z 1).im ^ 2 := by
        by_contra hle
        push Not at hle
        have h0r : (z 0).re = 0 := by
          nlinarith [sq_nonneg (z 0).im, sq_nonneg (z 1).re, sq_nonneg (z 1).im]
        have h0i : (z 0).im = 0 := by
          nlinarith [sq_nonneg (z 0).re, sq_nonneg (z 1).re, sq_nonneg (z 1).im]
        have h1r : (z 1).re = 0 := by
          nlinarith [sq_nonneg (z 0).re, sq_nonneg (z 0).im, sq_nonneg (z 1).im]
        have h1i : (z 1).im = 0 := by
          nlinarith [sq_nonneg (z 0).re, sq_nonneg (z 0).im, sq_nonneg (z 1).re]
        apply hz
        ext i
        fin_cases i <;> exact Complex.ext (by assumption) (by assumption)
      rw [Complex.pos_iff]
      constructor
      · have hre : (star z ⬝ᵥ ((eps : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).mulVec z).re =
            eps * ((z 0).re ^ 2 + (z 0).im ^ 2 + (z 1).re ^ 2 + (z 1).im ^ 2) := by
          simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
          ring
        rw [hre]
        exact mul_pos heps hz_pos
      · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        ring
    exact add_pos_of_nonneg_of_pos h1 h2

theorem pauliMatrix_sub_posDef_iff_chronological (x y : Fin 4 → ℝ) :
    (pauliMatrix y - pauliMatrix x).PosDef ↔ Chronological x y := by
  rw [pauliMatrix_sub, pauliMatrix_posDef_iff]
  unfold Chronological
  simp only [Pi.sub_apply, sub_pos]

theorem pauliMatrix_sub_futureNull_iff (x y : Fin 4 → ℝ) :
    IsFutureNull (y - x) ↔
      (pauliMatrix y - pauliMatrix x).PosSemidef ∧
        pauliMatrix y ≠ pauliMatrix x ∧
        (pauliMatrix y - pauliMatrix x).det = 0 := by
  rw [pauliMatrix_sub, pauliMatrix_posSemidef_iff_causal, pauliMatrix_det]
  constructor
  · rintro ⟨h0, hq⟩
    refine ⟨⟨by simpa using h0.le, by simpa using hq.le⟩, ?_, ?_⟩
    · intro heq
      have hxy : y = x := pauliHermitian.injective (HermitianMat.ext heq)
      rw [hxy, sub_self, Pi.zero_apply] at h0
      exact lt_irrefl _ h0
    · rw [hq, neg_zero, Complex.ofReal_zero]
  · rintro ⟨hpsd, hne, hdet⟩
    have hc : CausalPrecedes x y := by
      unfold CausalPrecedes at hpsd ⊢
      simpa [sub_nonneg] using hpsd
    have hxy : x ≠ y := fun h => hne (by rw [h])
    have hlt : x 0 < y 0 := lt_of_causalPrecedes_of_ne hc hxy
    have hq : minkowskiQuad (y - x) = 0 := by
      have hre := congrArg Complex.re hdet
      simp only [Complex.ofReal_re, Complex.zero_re, neg_eq_zero] at hre
      exact hre
    exact ⟨sub_pos.2 hlt, hq⟩

theorem pauliMatrix_sub_posSemidef_iff_state_expectation_le (x y : Fin 4 → ℝ) :
    (pauliMatrix y - pauliMatrix x).PosSemidef ↔
      ∀ ρ : (quantum (Fin 2)).states,
        (pauliMatrix x * (ρ : Matrix (Fin 2) (Fin 2) ℂ)).trace.re ≤
          (pauliMatrix y * (ρ : Matrix (Fin 2) (Fin 2) ℂ)).trace.re := by
  constructor
  · intro h ρ
    have htr := (Complex.nonneg_iff.mp (trace_mul_nonneg h ρ.property.1)).1
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at htr
    linarith
  · intro h
    have hH : (pauliMatrix y - pauliMatrix x).IsHermitian := by
      rw [pauliMatrix_sub]
      exact (pauliHermitian (y - x)).H
    refine posSemidef_of_states hH fun ρ => ?_
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    linarith [h ρ]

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
  simp_rw [pauliMatrix_sub_posSemidef_iff_causalPrecedes]
  exact alexandrov_zeeman_causal (d := 4) (by omega) f

theorem hermitian_order_bijection_iff_lorentz_affine
    (Φ : HermitianMat (Fin 2) ℂ → HermitianMat (Fin 2) ℂ) :
    (Function.Bijective Φ ∧ ∀ X Y, X ≤ Y ↔ Φ X ≤ Φ Y) ↔
      ∃ lam : ℝ, 0 < lam ∧
        ∃ Λ : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ),
          IsOrthochronousLorentz Λ.toLinearMap ∧
          ∃ A : HermitianMat (Fin 2) ℂ,
            ∀ X, Φ X = lam • pauliHermitian (Λ (pauliHermitian.symm X)) + A := by
  let f : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun x => pauliHermitian.symm (Φ (pauliHermitian x))
  have hbij : Function.Bijective Φ ↔ Function.Bijective f := by
    constructor
    · intro h
      exact pauliHermitian.symm.bijective.comp (h.comp pauliHermitian.bijective)
    · intro h
      have hΦ : Φ = fun X => pauliHermitian (f (pauliHermitian.symm X)) := by
        funext X
        simp [f]
      rw [hΦ]
      exact pauliHermitian.bijective.comp (h.comp pauliHermitian.symm.bijective)
  have hord : (∀ X Y, X ≤ Y ↔ Φ X ≤ Φ Y) ↔
      (∀ x y, CausalPrecedes x y ↔ CausalPrecedes (f x) (f y)) := by
    constructor
    · intro h x y
      rw [← pauliHermitian_le_iff_causalPrecedes, ← pauliHermitian_le_iff_causalPrecedes]
      simpa [f] using h (pauliHermitian x) (pauliHermitian y)
    · intro h X Y
      rw [hermitianMat_le_iff_causalPrecedes, hermitianMat_le_iff_causalPrecedes]
      have hxy := h (pauliHermitian.symm X) (pauliHermitian.symm Y)
      simpa [f] using hxy
  rw [hbij, hord, alexandrov_zeeman_causal (d := 4) (by omega) f]
  constructor
  · rintro ⟨lam, hlam, Λ, hΛ, a, hf⟩
    refine ⟨lam, hlam, Λ, hΛ, pauliHermitian a, fun X => ?_⟩
    have h1 := congrArg pauliHermitian (hf (pauliHermitian.symm X))
    simpa [f, map_add, map_smul] using h1
  · rintro ⟨lam, hlam, Λ, hΛ, A, hΦ⟩
    refine ⟨lam, hlam, Λ, hΛ, pauliHermitian.symm A, fun x => ?_⟩
    have h1 := congrArg pauliHermitian.symm (hΦ (pauliHermitian x))
    simpa [f, map_add, map_smul] using h1

theorem hermitian_order_bijection_iff_det_preserving_affine
    (Φ : HermitianMat (Fin 2) ℂ → HermitianMat (Fin 2) ℂ) :
    (Function.Bijective Φ ∧ ∀ X Y, X ≤ Y ↔ Φ X ≤ Φ Y) ↔
      ∃ lam : ℝ, 0 < lam ∧
        ∃ T : HermitianMat (Fin 2) ℂ ≃ₗ[ℝ] HermitianMat (Fin 2) ℂ,
          (∀ X, (T X).mat.det = X.mat.det) ∧
          0 < (T 1).mat.trace.re ∧
          ∃ A : HermitianMat (Fin 2) ℂ,
            ∀ X, Φ X = lam • T X + A := by
  rw [hermitian_order_bijection_iff_lorentz_affine Φ]
  constructor
  · rintro ⟨lam, hlam, Λ, hΛ, A, hΦ⟩
    let T : HermitianMat (Fin 2) ℂ ≃ₗ[ℝ] HermitianMat (Fin 2) ℂ :=
      pauliHermitian.symm.trans (Λ.trans pauliHermitian)
    refine ⟨lam, hlam, T, ?_, ?_, A, fun X => hΦ X⟩
    · intro X
      set x := pauliHermitian.symm X
      have hX : X = pauliHermitian x := (pauliHermitian.apply_symm_apply X).symm
      rw [hX]
      simp only [T, LinearEquiv.trans_apply, pauliHermitian.symm_apply_apply, pauliHermitian_mat]
      rw [pauliMatrix_det, pauliMatrix_det]
      have hq : minkowskiQuad (Λ x) = minkowskiQuad x := hΛ.1 x x
      rw [hq]
    · have h1 : pauliHermitian.symm (1 : HermitianMat (Fin 2) ℂ) = Pi.single 0 1 := by
        rw [← pauliHermitian_single_zero, pauliHermitian.symm_apply_apply]
      simp only [T, LinearEquiv.trans_apply, h1, pauliHermitian_mat]
      rw [pauliMatrix_trace, Complex.ofReal_re]
      have hpos : 0 < Λ (Pi.single 0 1) 0 := hΛ.2
      linarith
  · rintro ⟨lam, hlam, T, hdet, htr, A, hΦ⟩
    let Λ : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
      pauliHermitian.trans (T.trans pauliHermitian.symm)
    have hquad : ∀ v : Fin 4 → ℝ, minkowskiQuad (Λ v) = minkowskiQuad v := fun v => by
      have hd := hdet (pauliHermitian v)
      have hTv : (T (pauliHermitian v)).mat = pauliMatrix (Λ v) := by
        have := congrArg HermitianMat.mat (pauliHermitian.apply_symm_apply (T (pauliHermitian v)))
        exact this.symm
      rw [hTv] at hd
      change (pauliMatrix (Λ v)).det = (pauliMatrix v).det at hd
      rw [pauliMatrix_det, pauliMatrix_det] at hd
      have hre := congrArg Complex.re hd
      simp only [Complex.ofReal_re] at hre
      linarith
    have hΛ : IsOrthochronousLorentz Λ.toLinearMap := by
      refine ⟨fun v w => ?_, ?_⟩
      · have hadd := hquad (v + w)
        rw [map_add, minkowskiQuad_add, minkowskiQuad_add, hquad v, hquad w] at hadd
        change minkowskiInner (Λ v) (Λ w) = minkowskiInner v w
        linarith
      · have hT1 : (T 1).mat = pauliMatrix (Λ (Pi.single 0 1)) := by
          rw [← pauliHermitian_single_zero]
          exact (congrArg HermitianMat.mat
            (pauliHermitian.apply_symm_apply (T (pauliHermitian (Pi.single 0 1))))).symm
        rw [hT1, pauliMatrix_trace, Complex.ofReal_re] at htr
        change 0 < Λ (Pi.single 0 1) 0
        linarith
    refine ⟨lam, hlam, Λ, hΛ, A, fun X => ?_⟩
    rw [hΦ X]
    congr 2
    change T X = pauliHermitian (pauliHermitian.symm (T (pauliHermitian (pauliHermitian.symm X))))
    rw [pauliHermitian.apply_symm_apply, pauliHermitian.apply_symm_apply]

theorem hermitian_posDef_bijection_iff_lorentz_affine
    (Φ : HermitianMat (Fin 2) ℂ → HermitianMat (Fin 2) ℂ) :
    (Function.Bijective Φ ∧
        ∀ X Y, (Y.mat - X.mat).PosDef ↔ ((Φ Y).mat - (Φ X).mat).PosDef) ↔
      ∃ lam : ℝ, 0 < lam ∧
        ∃ Λ : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ),
          IsOrthochronousLorentz Λ.toLinearMap ∧
          ∃ A : HermitianMat (Fin 2) ℂ,
            ∀ X, Φ X = lam • pauliHermitian (Λ (pauliHermitian.symm X)) + A := by
  let f : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun x => pauliHermitian.symm (Φ (pauliHermitian x))
  have hbij : Function.Bijective Φ ↔ Function.Bijective f := by
    constructor
    · intro h
      exact pauliHermitian.symm.bijective.comp (h.comp pauliHermitian.bijective)
    · intro h
      have hΦ : Φ = fun X => pauliHermitian (f (pauliHermitian.symm X)) := by
        funext X
        simp [f]
      rw [hΦ]
      exact pauliHermitian.bijective.comp (h.comp pauliHermitian.symm.bijective)
  have hpd_eq : ∀ X Y : HermitianMat (Fin 2) ℂ,
      (Y.mat - X.mat).PosDef ↔ Chronological (pauliHermitian.symm X) (pauliHermitian.symm Y) := by
    intro X Y
    have hX : X.mat = pauliMatrix (pauliHermitian.symm X) :=
      (congrArg HermitianMat.mat (pauliHermitian.apply_symm_apply X)).symm
    have hY : Y.mat = pauliMatrix (pauliHermitian.symm Y) :=
      (congrArg HermitianMat.mat (pauliHermitian.apply_symm_apply Y)).symm
    rw [hX, hY]
    exact pauliMatrix_sub_posDef_iff_chronological _ _
  have hord : (∀ X Y, (Y.mat - X.mat).PosDef ↔ ((Φ Y).mat - (Φ X).mat).PosDef) ↔
      (∀ x y, Chronological x y ↔ Chronological (f x) (f y)) := by
    constructor
    · intro h x y
      have h1 := h (pauliHermitian x) (pauliHermitian y)
      rw [hpd_eq, hpd_eq, pauliHermitian.symm_apply_apply, pauliHermitian.symm_apply_apply] at h1
      exact h1
    · intro h X Y
      rw [hpd_eq, hpd_eq]
      have h1 := h (pauliHermitian.symm X) (pauliHermitian.symm Y)
      simpa [f] using h1
  rw [hbij, hord, alexandrov_zeeman_chronological (d := 4) (by omega) f]
  constructor
  · rintro ⟨lam, hlam, Λ, hΛ, a, hf⟩
    refine ⟨lam, hlam, Λ, hΛ, pauliHermitian a, fun X => ?_⟩
    have h1 := congrArg pauliHermitian (hf (pauliHermitian.symm X))
    simpa [f, map_add, map_smul] using h1
  · rintro ⟨lam, hlam, Λ, hΛ, A, hΦ⟩
    refine ⟨lam, hlam, Λ, hΛ, pauliHermitian.symm A, fun x => ?_⟩
    have h1 := congrArg pauliHermitian.symm (hΦ (pauliHermitian x))
    simpa [f, map_add, map_smul] using h1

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

private theorem sum_erase_zero_eq_sum_succ {k : ℕ} (f : Fin (k + 1) → ℝ) :
    ∑ i ∈ Finset.univ.erase (0 : Fin (k + 1)), f i = ∑ j : Fin k, f j.succ := by
  have h := Fin.sum_univ_succ f
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : Fin (k + 1)))] at h
  linarith

private theorem minkowskiQuad_ballCoordEquiv_sub (k : ℕ) (p q : ℝ × E k) :
    minkowskiQuad (ballCoordEquiv k q - ballCoordEquiv k p) =
      -(q.1 - p.1) ^ 2 + ‖q.2 - p.2‖ ^ 2 := by
  rw [minkowskiQuad_eq, sum_erase_zero_eq_sum_succ, EuclideanSpace.norm_sq_eq]
  simp only [ballCoordEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
    Fin.cons_zero, Fin.cons_succ, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

theorem ballReading_le_iff_norm_le (k : ℕ) (p q : ℝ × E k) :
    (∀ ω : (ball k).states, ballReading k (p.2, p.1) ω ≤ ballReading k (q.2, q.1) ω) ↔
      ‖q.2 - p.2‖ ≤ q.1 - p.1 := by
  set v : E k := q.2 - p.2
  have hsub : ∀ ω : (ball k).states,
      ballReading k (p.2, p.1) ω ≤ ballReading k (q.2, q.1) ω ↔
        0 ≤ (q.1 - p.1) + inner ℝ v (ω : E k) := fun ω => by
    simp only [ballReading, LinearMap.coe_mk, AddHom.coe_mk, v, inner_sub_left]
    constructor <;> intro h <;> linarith
  simp_rw [hsub]
  constructor
  · intro h
    rcases eq_or_ne v 0 with hv | hv
    · have h0 := h ⟨0, mem_closedBall_zero_iff.2 (by simp)⟩
      simp only [hv, norm_zero, inner_zero_left, add_zero] at h0 ⊢
      exact h0
    · have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
      have hu : -(‖v‖⁻¹ • v) ∈ (ball k).states := by
        refine mem_closedBall_zero_iff.2 ?_
        rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have h1 := h ⟨-(‖v‖⁻¹ • v), hu⟩
      have hi : inner ℝ v (-(‖v‖⁻¹ • v)) = -‖v‖ := by
        rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        have : ‖v‖⁻¹ * ‖v‖ ^ 2 = ‖v‖ := by field_simp
        rw [this]
      rw [hi] at h1
      linarith
  · intro h ω
    have hω : ‖(ω : E k)‖ ≤ 1 := mem_closedBall_zero_iff.1 ω.property
    have hcs : inner ℝ v (-(ω : E k)) ≤ ‖v‖ * ‖-(ω : E k)‖ := real_inner_le_norm v (-(ω : E k))
    rw [inner_neg_right, norm_neg] at hcs
    have hmul : ‖v‖ * ‖(ω : E k)‖ ≤ ‖v‖ := by
      have := mul_le_mul_of_nonneg_left hω (norm_nonneg v)
      simpa using this
    linarith

theorem norm_le_iff_causalPrecedes (k : ℕ) (p q : ℝ × E k) :
    ‖q.2 - p.2‖ ≤ q.1 - p.1 ↔ CausalPrecedes (ballCoordEquiv k p) (ballCoordEquiv k q) := by
  unfold CausalPrecedes
  rw [minkowskiQuad_ballCoordEquiv_sub]
  simp only [ballCoordEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero]
  have hnn : 0 ≤ ‖q.2 - p.2‖ := norm_nonneg _
  constructor
  · intro h
    exact ⟨by linarith, by nlinarith⟩
  · rintro ⟨h0, hq⟩
    nlinarith

theorem ballWeight_le_iff_causalPrecedes (k : ℕ) (x y : Fin (k + 1) → ℝ) :
    (∀ ω : (ball k).states, ballWeight k x ω ≤ ballWeight k y ω) ↔ CausalPrecedes x y := by
  have h := (ballReading_le_iff_norm_le k ((ballCoordEquiv k).symm x)
    ((ballCoordEquiv k).symm y)).trans
    (norm_le_iff_causalPrecedes k ((ballCoordEquiv k).symm x) ((ballCoordEquiv k).symm y))
  rw [(ballCoordEquiv k).apply_symm_apply, (ballCoordEquiv k).apply_symm_apply] at h
  exact h

theorem ballWeight_lt_iff_chronological (k : ℕ) (x y : Fin (k + 1) → ℝ) :
    (∀ ω : (ball k).states, ballWeight k x ω < ballWeight k y ω) ↔ Chronological x y := by
  set p := (ballCoordEquiv k).symm x
  set q := (ballCoordEquiv k).symm y
  set v : E k := q.2 - p.2
  have hsub : ∀ ω : (ball k).states,
      ballWeight k x ω < ballWeight k y ω ↔ 0 < (q.1 - p.1) + inner ℝ v (ω : E k) := fun ω => by
    change ballReading k (p.2, p.1) ω < ballReading k (q.2, q.1) ω ↔ _
    simp only [ballReading, LinearMap.coe_mk, AddHom.coe_mk, v, inner_sub_left]
    constructor <;> intro h <;> linarith
  have hnorm : (∀ ω : (ball k).states, 0 < (q.1 - p.1) + inner ℝ v (ω : E k)) ↔
      ‖v‖ < q.1 - p.1 := by
    constructor
    · intro h
      rcases eq_or_ne v 0 with hv | hv
      · have h0 := h ⟨0, mem_closedBall_zero_iff.2 (by simp)⟩
        simp only [hv, norm_zero, inner_zero_left, add_zero] at h0 ⊢
        exact h0
      · have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
        have hu : -(‖v‖⁻¹ • v) ∈ (ball k).states := by
          refine mem_closedBall_zero_iff.2 ?_
          rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
        have h1 := h ⟨-(‖v‖⁻¹ • v), hu⟩
        have hi : inner ℝ v (-(‖v‖⁻¹ • v)) = -‖v‖ := by
          rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
          have : ‖v‖⁻¹ * ‖v‖ ^ 2 = ‖v‖ := by field_simp
          rw [this]
        rw [hi] at h1
        linarith
    · intro h ω
      have hω : ‖(ω : E k)‖ ≤ 1 := mem_closedBall_zero_iff.1 ω.property
      have hcs : inner ℝ v (-(ω : E k)) ≤ ‖v‖ * ‖-(ω : E k)‖ := real_inner_le_norm v (-(ω : E k))
      rw [inner_neg_right, norm_neg] at hcs
      have hmul : ‖v‖ * ‖(ω : E k)‖ ≤ ‖v‖ := by
        have := mul_le_mul_of_nonneg_left hω (norm_nonneg v)
        simpa using this
      linarith
  simp_rw [hsub]
  rw [hnorm]
  have hxq : minkowskiQuad (y - x) = -(q.1 - p.1) ^ 2 + ‖v‖ ^ 2 := by
    have hmq := minkowskiQuad_ballCoordEquiv_sub k p q
    rwa [show ballCoordEquiv k q = y from (ballCoordEquiv k).apply_symm_apply y,
      show ballCoordEquiv k p = x from (ballCoordEquiv k).apply_symm_apply x] at hmq
  unfold Chronological
  rw [hxq]
  have hp0 : x 0 = p.1 := rfl
  have hq0 : y 0 = q.1 := rfl
  rw [hp0, hq0]
  have hnn : 0 ≤ ‖v‖ := norm_nonneg _
  constructor
  · intro h
    exact ⟨by linarith, by nlinarith⟩
  · rintro ⟨h0, hq'⟩
    nlinarith

theorem ballWeight_three_eq_pauli_trace (x : Fin 4 → ℝ) (ω : (ball 3).states) :
    ballWeight 3 x ω =
      (pauliMatrix x * (ballIsQubit.toEquiv ω : Matrix (Fin 2) (Fin 2) ℂ)).trace.re := by
  have hbloch : (ballIsQubit.toEquiv ω : Matrix (Fin 2) (Fin 2) ℂ) =
      blochMatrix (fun i : Fin 3 => (ω : E 3) i) := by
    change bloch (ω : E 3) = blochMatrix (fun i : Fin 3 => (ω : E 3) i)
    rw [blochMatrix_eq_bloch]
  rw [hbloch, Matrix.trace_mul_comm, pauliMatrix_eq_effectMatrix, blochMatrix_effectMatrix_trace]
  change x 0 + inner ℝ (WithLp.toLp 2 (fun i : Fin 3 => x i.succ)) (ω : E 3) =
    x 0 + ∑ i : Fin 3, x i.succ * (ω : E 3) i
  rw [PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

theorem ballWeight_three_le_iff_posSemidef (x y : Fin 4 → ℝ) :
    (∀ ω : (ball 3).states, ballWeight 3 x ω ≤ ballWeight 3 y ω) ↔
      (pauliMatrix y - pauliMatrix x).PosSemidef :=
  (ballWeight_le_iff_causalPrecedes 3 x y).trans
    (pauliMatrix_sub_posSemidef_iff_causalPrecedes x y).symm

theorem ballWeight_order_bijection_iff_lorentz_affine {k : ℕ} (hk : 2 ≤ k)
    (f : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)) :
    (Function.Bijective f ∧
        ∀ x y, (∀ ω : (ball k).states, ballWeight k x ω ≤ ballWeight k y ω) ↔
          (∀ ω : (ball k).states, ballWeight k (f x) ω ≤ ballWeight k (f y) ω)) ↔
      ∃ lam : ℝ, 0 < lam ∧
        ∃ Λ : (Fin (k + 1) → ℝ) ≃ₗ[ℝ] (Fin (k + 1) → ℝ),
          IsOrthochronousLorentz Λ.toLinearMap ∧
          ∃ a : Fin (k + 1) → ℝ, ∀ x, f x = lam • Λ x + a := by
  simp_rw [ballWeight_le_iff_causalPrecedes]
  exact alexandrov_zeeman_causal (d := k + 1) (by omega) f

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
  let e := ballWeightEquiv k
  let hfun : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) := fun x => e.symm (Φ (e x))
  have hcoe : ∀ x : Fin (k + 1) → ℝ, ((e x : (ball k).readings) : (ball k).states → ℝ) =
      ballWeight k x := fun _ => rfl
  have hbij : Function.Bijective Φ ↔ Function.Bijective hfun := by
    constructor
    · intro h
      exact e.symm.bijective.comp (h.comp e.bijective)
    · intro h
      have hΦ : Φ = fun r => e (hfun (e.symm r)) := by
        funext r
        simp [hfun]
      rw [hΦ]
      exact e.bijective.comp (h.comp e.symm.bijective)
  have hord : (∀ f g : (ball k).readings,
        (∀ ω : (ball k).states, (f : (ball k).states → ℝ) ω ≤ (g : (ball k).states → ℝ) ω) ↔
        (∀ ω : (ball k).states, (Φ f : (ball k).states → ℝ) ω ≤ (Φ g : (ball k).states → ℝ) ω)) ↔
      (∀ x y, (∀ ω : (ball k).states, ballWeight k x ω ≤ ballWeight k y ω) ↔
        (∀ ω : (ball k).states, ballWeight k (hfun x) ω ≤ ballWeight k (hfun y) ω)) := by
    constructor
    · intro h x y
      have hxy := h (e x) (e y)
      rw [hcoe x, hcoe y, ← e.apply_symm_apply (Φ (e x)), ← e.apply_symm_apply (Φ (e y)),
        hcoe, hcoe] at hxy
      exact hxy
    · intro h f g
      have hfg := h (e.symm f) (e.symm g)
      simpa only [hfun, ← hcoe, e.apply_symm_apply] using hfg
  rw [hbij, hord, ballWeight_order_bijection_iff_lorentz_affine hk hfun]
  constructor
  · rintro ⟨lam, hlam, Λ, hΛ, a, hf⟩
    refine ⟨lam, hlam, Λ, hΛ, e a, fun f => ?_⟩
    have h1 := congrArg e (hf (e.symm f))
    simpa [hfun, e, map_add, map_smul] using h1
  · rintro ⟨lam, hlam, Λ, hΛ, c, hΦ⟩
    refine ⟨lam, hlam, Λ, hΛ, e.symm c, fun x => ?_⟩
    have h1 := congrArg e.symm (hΦ (e x))
    simpa [hfun, e, map_add, map_smul] using h1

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
  obtain ⟨f, hbij, hcau, hchr, hnotaff⟩ := exists_nonlinear_causal_chronological_bijection_2d
  let e := ballWeightEquiv 1
  let Φ : (ball 1).readings → (ball 1).readings := fun g => e (f (e.symm g))
  have hcoe : ∀ x : Fin 2 → ℝ, ((e x : (ball 1).readings) : (ball 1).states → ℝ) =
      ballWeight 1 x := fun _ => rfl
  refine ⟨Φ, e.bijective.comp (hbij.comp e.symm.bijective), ?_, ?_, ?_⟩
  · intro g₁ g₂
    have h1 := hcau (e.symm g₁) (e.symm g₂)
    rw [← ballWeight_le_iff_causalPrecedes 1, ← ballWeight_le_iff_causalPrecedes 1] at h1
    simpa only [Φ, ← hcoe, e.apply_symm_apply] using h1
  · intro g₁ g₂
    have h1 := hchr (e.symm g₁) (e.symm g₂)
    rw [← ballWeight_lt_iff_chronological 1, ← ballWeight_lt_iff_chronological 1] at h1
    simpa only [Φ, ← hcoe, e.apply_symm_apply] using h1
  · rintro ⟨L, c, haff⟩
    apply hnotaff
    refine ⟨e.symm.toLinearMap.comp (L.comp e.toLinearMap), e.symm c, fun x => ?_⟩
    have h1 := congrArg e.symm (haff (e x))
    simpa [Φ, map_add] using h1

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
  intro x₁ y₁ x₂ y₂
  have hchr₁ : Chronological x₁ y₁ := by
    refine ⟨by norm_num [x₁, y₁], ?_⟩
    rw [minkowskiQuad_four]
    norm_num [x₁, y₁]
  have hcau₁ : CausalPrecedes x₁ y₁ := ⟨hchr₁.1.le, hchr₁.2.le⟩
  have hpd₁ : (pauliMatrix y₁ - pauliMatrix x₁).PosDef :=
    (pauliMatrix_sub_posDef_iff_chronological x₁ y₁).2 hchr₁
  have hpsd₁ : (pauliMatrix y₁ - pauliMatrix x₁).PosSemidef :=
    (pauliMatrix_sub_posSemidef_iff_causalPrecedes x₁ y₁).2 hcau₁
  have hnull₂ : IsFutureNull (y₂ - x₂) := by
    refine ⟨by norm_num [x₂, y₂], ?_⟩
    rw [minkowskiQuad_four]
    norm_num [x₂, y₂]
  have hcau₂ : CausalPrecedes x₂ y₂ := ⟨sub_nonneg.1 hnull₂.1.le, hnull₂.2.le⟩
  have hpsd₂ : (pauliMatrix y₂ - pauliMatrix x₂).PosSemidef :=
    (pauliMatrix_sub_posSemidef_iff_causalPrecedes x₂ y₂).2 hcau₂
  have hdet₂ : (pauliMatrix y₂ - pauliMatrix x₂).det = 0 := by
    rw [pauliMatrix_sub, pauliMatrix_det, hnull₂.2, neg_zero, Complex.ofReal_zero]
  have hnpd₂ : ¬ (pauliMatrix y₂ - pauliMatrix x₂).PosDef := by
    rw [pauliMatrix_sub_posDef_iff_chronological]
    intro h
    linarith [h.2, hnull₂.2]
  exact ⟨hcau₁, hchr₁, hpd₁, hpsd₁, hcau₂, hnull₂, hpsd₂, hdet₂, hnpd₂⟩

theorem spacelike_pair_fails_posSemidef_control :
    let x : Fin 4 → ℝ := ![1, 0, 0, 0]
    let y : Fin 4 → ℝ := ![2, 2, 0, 0]
    x 0 < y 0 ∧ ¬ CausalPrecedes x y ∧
      ¬ (pauliMatrix y - pauliMatrix x).PosSemidef ∧
      ¬ (pauliMatrix x - pauliMatrix y).PosSemidef ∧
      PhysProof.SpacelikeSeparated x y := by
  intro x y
  have ht : x 0 < y 0 := by norm_num [x, y]
  have hncxy : ¬ CausalPrecedes x y := by
    intro h
    have hq := h.2
    rw [minkowskiQuad_four] at hq
    norm_num [x, y] at hq
  have hncyx : ¬ CausalPrecedes y x := by
    intro h
    linarith [h.1, ht]
  refine ⟨ht, hncxy, ?_, ?_, ?_⟩
  · rwa [pauliMatrix_sub_posSemidef_iff_causalPrecedes]
  · rwa [pauliMatrix_sub_posSemidef_iff_causalPrecedes]
  · exact ⟨fun h => hncxy ((causalPrecedes_4d_iff_minkowskiPrecedes x y).2 h),
      fun h => hncyx ((causalPrecedes_4d_iff_minkowskiPrecedes y x).2 h)⟩

private def sl2Boost4D : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := ![(17 / 8 : ℝ) * x 0 + (15 / 8 : ℝ) * x 3, x 1, x 2,
    (15 / 8 : ℝ) * x 0 + (17 / 8 : ℝ) * x 3]
  invFun x := ![(17 / 8 : ℝ) * x 0 - (15 / 8 : ℝ) * x 3, x 1, x 2,
    -(15 / 8 : ℝ) * x 0 + (17 / 8 : ℝ) * x 3]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring
  left_inv x := by
    ext i
    fin_cases i <;> simp <;> ring
  right_inv x := by
    ext i
    fin_cases i <;> simp <;> ring

private theorem sl2Boost4D_isOrthochronousLorentz :
    IsOrthochronousLorentz sl2Boost4D.toLinearMap := by
  refine ⟨fun v w => ?_, ?_⟩
  · unfold minkowskiInner
    have hset : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
    rw [hset]
    simp [sl2Boost4D]
    ring
  · simp [sl2Boost4D]

private theorem sl2BoostAffine_eq (X : HermitianMat (Fin 2) ℂ) :
    sl2BoostAffine X =
      (3 : ℝ) • pauliHermitian (sl2Boost4D (pauliHermitian.symm X)) +
        pauliHermitian ![1, 2, 0, 0] := by
  set x := pauliHermitian.symm X
  have hX : X = pauliHermitian x := (pauliHermitian.apply_symm_apply X).symm
  rw [hX]
  apply HermitianMat.ext
  change (3 : ℂ) • (sl2BoostMatrix * pauliMatrix x * sl2BoostMatrixᴴ) +
      pauliMatrix ![1, 2, 0, 0] =
    (3 : ℂ) • pauliMatrix (sl2Boost4D x) + pauliMatrix ![1, 2, 0, 0]
  have hH : sl2BoostMatrixᴴ = sl2BoostMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sl2BoostMatrix, Matrix.conjTranspose_apply]
  rw [hH]
  congr 1
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [sl2BoostMatrix, sl2Boost4D, pauliMatrix, σX, σY, σZ, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> ring

theorem sl2BoostAffine_order_iso_witness :
    Function.Bijective sl2BoostAffine ∧
      (∀ X Y, X ≤ Y ↔ sl2BoostAffine X ≤ sl2BoostAffine Y) ∧
      (∀ X Y, (Y.mat - X.mat).PosDef ↔
        ((sl2BoostAffine Y).mat - (sl2BoostAffine X).mat).PosDef) ∧
      sl2BoostAffine 0 ≠ 0 ∧
      sl2BoostAffine 1 - sl2BoostAffine 0 ≠ (3 : ℝ) • (1 : HermitianMat (Fin 2) ℂ) := by
  have hord := (hermitian_order_bijection_iff_lorentz_affine sl2BoostAffine).2
    ⟨3, by norm_num, sl2Boost4D, sl2Boost4D_isOrthochronousLorentz,
      pauliHermitian ![1, 2, 0, 0], sl2BoostAffine_eq⟩
  have hpd := (hermitian_posDef_bijection_iff_lorentz_affine sl2BoostAffine).2
    ⟨3, by norm_num, sl2Boost4D, sl2Boost4D_isOrthochronousLorentz,
      pauliHermitian ![1, 2, 0, 0], sl2BoostAffine_eq⟩
  refine ⟨hord.1, hord.2, hpd.2, ?_, ?_⟩
  · intro h0
    rw [sl2BoostAffine_eq, map_zero, map_zero, map_zero, smul_zero, zero_add] at h0
    have h00 := congrArg (fun M : HermitianMat (Fin 2) ℂ => (M.mat 0 0).re) h0
    rw [pauliHermitian_mat] at h00
    simp [pauliMatrix, σX, σY, σZ] at h00
  · intro h1
    rw [sl2BoostAffine_eq 1, sl2BoostAffine_eq 0, map_zero, map_zero, map_zero, smul_zero,
      zero_add, add_sub_cancel_right] at h1
    have h00 := congrArg (fun M : HermitianMat (Fin 2) ℂ => (M.mat 0 0).re) h1
    have h1coord : pauliHermitian.symm (1 : HermitianMat (Fin 2) ℂ) = Pi.single 0 1 := by
      rw [← pauliHermitian_single_zero, pauliHermitian.symm_apply_apply]
    rw [h1coord, HermitianMat.mat_smul, HermitianMat.mat_smul, pauliHermitian_mat,
      HermitianMat.mat_one] at h00
    simp [sl2Boost4D, pauliMatrix, σX, σY, σZ] at h00
    norm_num at h00

private theorem timeReversalHermitian_pauli (x : Fin 4 → ℝ) :
    timeReversalHermitian (pauliHermitian x) = pauliHermitian ![-x 0, x 1, x 2, x 3] := by
  apply HermitianMat.ext
  change pauliMatrix x - ((pauliMatrix x).trace.re : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
    pauliMatrix ![-x 0, x 1, x 2, x 3]
  rw [pauliMatrix_trace, Complex.ofReal_re]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pauliMatrix, σX, σY, σZ] <;> ring

theorem timeReversalHermitian_flips_order_control :
    Function.Bijective timeReversalHermitian ∧
      (∀ X, (timeReversalHermitian X).mat.det = X.mat.det) ∧
      (timeReversalHermitian 1).mat.trace.re = -2 ∧
      (∀ X Y, X ≤ Y ↔ timeReversalHermitian Y ≤ timeReversalHermitian X) ∧
      (0 : HermitianMat (Fin 2) ℂ) ≤ 1 ∧
      ¬ (timeReversalHermitian 0 ≤ timeReversalHermitian 1) := by
  have hinv : Function.Involutive timeReversalHermitian := fun X => by
    set x := pauliHermitian.symm X
    have hX : X = pauliHermitian x := (pauliHermitian.apply_symm_apply X).symm
    rw [hX, timeReversalHermitian_pauli, timeReversalHermitian_pauli]
    congr 1
    ext i
    fin_cases i <;> simp
  have hrev : ∀ X Y, X ≤ Y ↔ timeReversalHermitian Y ≤ timeReversalHermitian X := fun X Y => by
    set x := pauliHermitian.symm X
    set y := pauliHermitian.symm Y
    have hX : X = pauliHermitian x := (pauliHermitian.apply_symm_apply X).symm
    have hY : Y = pauliHermitian y := (pauliHermitian.apply_symm_apply Y).symm
    rw [hX, hY, timeReversalHermitian_pauli, timeReversalHermitian_pauli,
      pauliHermitian_le_iff_causalPrecedes, pauliHermitian_le_iff_causalPrecedes]
    unfold CausalPrecedes
    rw [minkowskiQuad_four, minkowskiQuad_four]
    simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
    constructor <;> rintro ⟨h0, hq⟩ <;> exact ⟨by linarith, by nlinarith⟩
  refine ⟨hinv.bijective, ?_, ?_, hrev, zero_le_one, ?_⟩
  · intro X
    set x := pauliHermitian.symm X
    have hX : X = pauliHermitian x := (pauliHermitian.apply_symm_apply X).symm
    rw [hX, timeReversalHermitian_pauli]
    change (pauliMatrix ![-x 0, x 1, x 2, x 3]).det = (pauliMatrix x).det
    rw [pauliMatrix_det, pauliMatrix_det, minkowskiQuad_four, minkowskiQuad_four]
    congr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons]
    ring_nf
  · simp [timeReversalHermitian]
    norm_num
  · intro h
    have hle : (1 : HermitianMat (Fin 2) ℂ) ≤ 0 := (hrev 1 0).2 h
    have htr := (Complex.nonneg_iff.mp (HermitianMat.le_iff.mp hle).trace_nonneg).1
    simp at htr
    linarith

private theorem boost2DLinear_isOrthochronousLorentz :
    IsOrthochronousLorentz boost2DLinear := by
  refine ⟨fun v w => ?_, ?_⟩
  · unfold minkowskiInner
    have hset : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
    rw [hset]
    simp [boost2DLinear]
    ring
  · simp [boost2DLinear]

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
  have hL := boost2DLinear_isOrthochronousLorentz
  have hord := (ballReadings_order_bijection_iff_lorentz_affine (k := 2) le_rfl
    boost2DBallAffine).2 ⟨2, by norm_num, hL.toLinearEquiv, hL,
      ballWeightEquiv 2 ![1, 0, 1], fun _ => rfl⟩
  refine ⟨hord.1, hord.2, ?_, ?_⟩
  · intro h0
    have h1 := congrFun (congrArg (ballWeightEquiv 2).symm h0) 0
    simp [boost2DBallAffine, boost2DLinear] at h1
  · intro h1
    have h2 := congrFun (congrArg (ballWeightEquiv 2).symm h1) 0
    simp [boost2DBallAffine, boost2DLinear] at h2
    norm_num at h2

end WitnessesAndControls

end PhysProof.ItFromBit

assert_no_sorry PhysProof.ItFromBit.pauliMatrix_eq_effectMatrix
assert_no_sorry PhysProof.ItFromBit.pauliMatrix_trace
assert_no_sorry PhysProof.ItFromBit.pauliMatrix_det
assert_no_sorry PhysProof.ItFromBit.pauliMatrix_posSemidef_iff_causal
assert_no_sorry PhysProof.ItFromBit.pauliMatrix_sub_posSemidef_iff_causalPrecedes
assert_no_sorry PhysProof.ItFromBit.pauliHermitian_le_iff_causalPrecedes
assert_no_sorry PhysProof.ItFromBit.hermitianMat_le_iff_causalPrecedes
assert_no_sorry PhysProof.ItFromBit.causalPrecedes_4d_iff_minkowskiPrecedes
assert_no_sorry PhysProof.ItFromBit.pauliMatrix_sub_posSemidef_iff_minkowskiPrecedes
assert_no_sorry PhysProof.ItFromBit.pauliMatrix_sub_posDef_iff_chronological
assert_no_sorry PhysProof.ItFromBit.pauliMatrix_sub_futureNull_iff
assert_no_sorry PhysProof.ItFromBit.pauliMatrix_sub_posSemidef_iff_state_expectation_le
assert_no_sorry PhysProof.ItFromBit.pauliMatrix_posSemidef_bijection_iff_lorentz_affine
assert_no_sorry PhysProof.ItFromBit.hermitian_order_bijection_iff_lorentz_affine
assert_no_sorry PhysProof.ItFromBit.hermitian_order_bijection_iff_det_preserving_affine
assert_no_sorry PhysProof.ItFromBit.hermitian_posDef_bijection_iff_lorentz_affine
assert_no_sorry PhysProof.ItFromBit.ballReading_le_iff_norm_le
assert_no_sorry PhysProof.ItFromBit.norm_le_iff_causalPrecedes
assert_no_sorry PhysProof.ItFromBit.ballWeight_le_iff_causalPrecedes
assert_no_sorry PhysProof.ItFromBit.ballWeight_lt_iff_chronological
assert_no_sorry PhysProof.ItFromBit.ballWeight_three_eq_pauli_trace
assert_no_sorry PhysProof.ItFromBit.ballWeight_three_le_iff_posSemidef
assert_no_sorry PhysProof.ItFromBit.ballWeight_order_bijection_iff_lorentz_affine
assert_no_sorry PhysProof.ItFromBit.ballReadings_order_bijection_iff_lorentz_affine
assert_no_sorry PhysProof.ItFromBit.ballWeight_one_exists_non_affine_order_bijection
assert_no_sorry PhysProof.ItFromBit.timelike_and_null_qubit_cone_witness
assert_no_sorry PhysProof.ItFromBit.spacelike_pair_fails_posSemidef_control
assert_no_sorry PhysProof.ItFromBit.sl2BoostAffine_order_iso_witness
assert_no_sorry PhysProof.ItFromBit.timeReversalHermitian_flips_order_control
assert_no_sorry PhysProof.ItFromBit.boost2DBallAffine_order_iso_witness

assert_pure_kernel PhysProof.ItFromBit.pauliMatrix
assert_pure_kernel PhysProof.ItFromBit.pauliCoords
assert_pure_kernel PhysProof.ItFromBit.pauliHermitian
assert_pure_kernel PhysProof.ItFromBit.ballCoordEquiv
assert_pure_kernel PhysProof.ItFromBit.ballWeight
assert_pure_kernel PhysProof.ItFromBit.ballWeightEquiv
assert_pure_kernel PhysProof.ItFromBit.sl2BoostAffine
assert_pure_kernel PhysProof.ItFromBit.timeReversalHermitian
assert_pure_kernel PhysProof.ItFromBit.boost2DBallAffine
assert_pure_kernel PhysProof.ItFromBit.pauliMatrix_eq_effectMatrix
assert_pure_kernel PhysProof.ItFromBit.pauliMatrix_trace
assert_pure_kernel PhysProof.ItFromBit.pauliMatrix_det
assert_pure_kernel PhysProof.ItFromBit.pauliMatrix_posSemidef_iff_causal
assert_pure_kernel PhysProof.ItFromBit.pauliMatrix_sub_posSemidef_iff_causalPrecedes
assert_pure_kernel PhysProof.ItFromBit.pauliHermitian_le_iff_causalPrecedes
assert_pure_kernel PhysProof.ItFromBit.hermitianMat_le_iff_causalPrecedes
assert_pure_kernel PhysProof.ItFromBit.causalPrecedes_4d_iff_minkowskiPrecedes
assert_pure_kernel PhysProof.ItFromBit.pauliMatrix_sub_posSemidef_iff_minkowskiPrecedes
assert_pure_kernel PhysProof.ItFromBit.pauliMatrix_sub_posDef_iff_chronological
assert_pure_kernel PhysProof.ItFromBit.pauliMatrix_sub_futureNull_iff
assert_pure_kernel PhysProof.ItFromBit.pauliMatrix_sub_posSemidef_iff_state_expectation_le
assert_pure_kernel PhysProof.ItFromBit.pauliMatrix_posSemidef_bijection_iff_lorentz_affine
assert_pure_kernel PhysProof.ItFromBit.hermitian_order_bijection_iff_lorentz_affine
assert_pure_kernel PhysProof.ItFromBit.hermitian_order_bijection_iff_det_preserving_affine
assert_pure_kernel PhysProof.ItFromBit.hermitian_posDef_bijection_iff_lorentz_affine
assert_pure_kernel PhysProof.ItFromBit.ballReading_le_iff_norm_le
assert_pure_kernel PhysProof.ItFromBit.norm_le_iff_causalPrecedes
assert_pure_kernel PhysProof.ItFromBit.ballWeight_le_iff_causalPrecedes
assert_pure_kernel PhysProof.ItFromBit.ballWeight_lt_iff_chronological
assert_pure_kernel PhysProof.ItFromBit.ballWeight_three_eq_pauli_trace
assert_pure_kernel PhysProof.ItFromBit.ballWeight_three_le_iff_posSemidef
assert_pure_kernel PhysProof.ItFromBit.ballWeight_order_bijection_iff_lorentz_affine
assert_pure_kernel PhysProof.ItFromBit.ballReadings_order_bijection_iff_lorentz_affine
assert_pure_kernel PhysProof.ItFromBit.ballWeight_one_exists_non_affine_order_bijection
assert_pure_kernel PhysProof.ItFromBit.timelike_and_null_qubit_cone_witness
assert_pure_kernel PhysProof.ItFromBit.spacelike_pair_fails_posSemidef_control
assert_pure_kernel PhysProof.ItFromBit.sl2BoostAffine_order_iso_witness
assert_pure_kernel PhysProof.ItFromBit.timeReversalHermitian_flips_order_control
assert_pure_kernel PhysProof.ItFromBit.boost2DBallAffine_order_iso_witness

assert_statement_coupled PhysProof.ItFromBit.pauliMatrix_eq_effectMatrix
  [PhysProof.ItFromBit.pauliMatrix, PhysProof.ItFromBit.effectMatrix]
assert_statement_coupled PhysProof.ItFromBit.pauliMatrix_sub_posSemidef_iff_causalPrecedes
  [PhysProof.Pregeometry.AlexandrovZeeman.CausalPrecedes, Matrix.PosSemidef,
    PhysProof.ItFromBit.pauliMatrix]
assert_statement_coupled PhysProof.ItFromBit.pauliHermitian_le_iff_causalPrecedes
  [PhysProof.Pregeometry.AlexandrovZeeman.CausalPrecedes, HermitianMat]
assert_statement_coupled PhysProof.ItFromBit.hermitianMat_le_iff_causalPrecedes
  [PhysProof.Pregeometry.AlexandrovZeeman.CausalPrecedes, HermitianMat]
assert_statement_coupled PhysProof.ItFromBit.pauliMatrix_sub_posSemidef_iff_minkowskiPrecedes
  [PhysProof.MinkowskiPrecedes, Matrix.PosSemidef]
assert_statement_coupled PhysProof.ItFromBit.pauliMatrix_sub_posDef_iff_chronological
  [PhysProof.Pregeometry.AlexandrovZeeman.Chronological, Matrix.PosDef]
assert_statement_coupled PhysProof.ItFromBit.pauliMatrix_sub_futureNull_iff
  [PhysProof.Pregeometry.AlexandrovZeeman.IsFutureNull, Matrix.PosSemidef]
assert_statement_coupled PhysProof.ItFromBit.pauliMatrix_sub_posSemidef_iff_state_expectation_le
  [PhysProof.ItFromBit.quantum, Matrix.PosSemidef]
assert_statement_coupled PhysProof.ItFromBit.pauliMatrix_posSemidef_bijection_iff_lorentz_affine
  [PhysProof.Pregeometry.AlexandrovZeeman.IsOrthochronousLorentz, Matrix.PosSemidef]
assert_statement_coupled PhysProof.ItFromBit.hermitian_order_bijection_iff_lorentz_affine
  [PhysProof.Pregeometry.AlexandrovZeeman.IsOrthochronousLorentz, HermitianMat]
assert_statement_coupled PhysProof.ItFromBit.hermitian_order_bijection_iff_det_preserving_affine
  [HermitianMat]
assert_statement_coupled PhysProof.ItFromBit.hermitian_posDef_bijection_iff_lorentz_affine
  [PhysProof.Pregeometry.AlexandrovZeeman.IsOrthochronousLorentz, HermitianMat, Matrix.PosDef]
assert_statement_coupled PhysProof.ItFromBit.ballReading_le_iff_norm_le
  [PhysProof.ItFromBit.ball, PhysProof.ItFromBit.ballReading]
assert_statement_coupled PhysProof.ItFromBit.norm_le_iff_causalPrecedes
  [PhysProof.Pregeometry.AlexandrovZeeman.CausalPrecedes]
assert_statement_coupled PhysProof.ItFromBit.ballWeight_le_iff_causalPrecedes
  [PhysProof.ItFromBit.ball, PhysProof.ItFromBit.ballWeight,
    PhysProof.Pregeometry.AlexandrovZeeman.CausalPrecedes]
assert_statement_coupled PhysProof.ItFromBit.ballWeight_lt_iff_chronological
  [PhysProof.ItFromBit.ball, PhysProof.ItFromBit.ballWeight,
    PhysProof.Pregeometry.AlexandrovZeeman.Chronological]
assert_statement_coupled PhysProof.ItFromBit.ballWeight_three_eq_pauli_trace
  [PhysProof.ItFromBit.ball, PhysProof.ItFromBit.ballIsQubit]
assert_statement_coupled PhysProof.ItFromBit.ballWeight_three_le_iff_posSemidef
  [PhysProof.ItFromBit.ball, Matrix.PosSemidef]
assert_statement_coupled PhysProof.ItFromBit.ballWeight_order_bijection_iff_lorentz_affine
  [PhysProof.ItFromBit.ball, PhysProof.Pregeometry.AlexandrovZeeman.IsOrthochronousLorentz]
assert_statement_coupled PhysProof.ItFromBit.ballReadings_order_bijection_iff_lorentz_affine
  [PhysProof.ItFromBit.ball, PhysProof.ItFromBit.StateSpace.readings,
    PhysProof.Pregeometry.AlexandrovZeeman.IsOrthochronousLorentz]
assert_statement_coupled PhysProof.ItFromBit.ballWeight_one_exists_non_affine_order_bijection
  [PhysProof.ItFromBit.ball, PhysProof.ItFromBit.StateSpace.readings]
assert_statement_coupled PhysProof.ItFromBit.timelike_and_null_qubit_cone_witness
  [PhysProof.Pregeometry.AlexandrovZeeman.CausalPrecedes,
    PhysProof.Pregeometry.AlexandrovZeeman.Chronological,
    PhysProof.Pregeometry.AlexandrovZeeman.IsFutureNull, Matrix.PosDef, Matrix.PosSemidef]
assert_statement_coupled PhysProof.ItFromBit.spacelike_pair_fails_posSemidef_control
  [PhysProof.Pregeometry.AlexandrovZeeman.CausalPrecedes,
    PhysProof.SpacelikeSeparated, Matrix.PosSemidef]
assert_statement_coupled PhysProof.ItFromBit.sl2BoostAffine_order_iso_witness
  [HermitianMat, Matrix.PosDef]
assert_statement_coupled PhysProof.ItFromBit.timeReversalHermitian_flips_order_control
  [HermitianMat]
assert_statement_coupled PhysProof.ItFromBit.boost2DBallAffine_order_iso_witness
  [PhysProof.ItFromBit.ball, PhysProof.ItFromBit.StateSpace.readings]
