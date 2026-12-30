import PhysProof.Foundations.ItFromBit.PairMotions
import PhysProof.Foundations.ItFromBit.QuantumPairs
import PhysProof.Foundations.ItFromBit.QubitPairMotions
import PhysProof.Foundations.ItFromBit.StoredBitTable
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.Quaternion
import Mathlib.Topology.Order.IntermediateValue

/-! Local Tomography Elimination — Compares Jordan dimensions taking composite size N_A · N_B; real and quaternionic fail locality while Hardy plus L25 force N². -/

set_option linter.style.longLine false

noncomputable section

namespace PhysProof.ItFromBit

open Finset Matrix
open scoped Quaternion

def K_classical (N : ℕ) : ℕ := N

def K_real (N : ℕ) : ℕ := N * (N + 1) / 2

def K_complex (N : ℕ) : ℕ := N ^ 2

def K_quat (N : ℕ) : ℕ := N * (2 * N - 1)

def K_dyson (β N : ℝ) : ℝ := N + β * N * (N - 1) / 2

abbrev ClassicalDiag (N : ℕ) : Type := Fin N → ℝ

def RealSymmetric (N : ℕ) : Submodule ℝ (Matrix (Fin N) (Fin N) ℝ) where
  carrier := { A | Aᵀ = A }
  zero_mem' := Matrix.transpose_zero
  add_mem' ha hb := by
    change (_ + _)ᵀ = _ + _
    rw [Matrix.transpose_add, ha, hb]
  smul_mem' c _ ha := by
    change (c • _)ᵀ = c • _
    rw [Matrix.transpose_smul, ha]

abbrev ComplexHermitian (N : ℕ) := selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ)

def QuatHermitian (N : ℕ) : Submodule ℝ (Matrix (Fin N) (Fin N) (Quaternion ℝ)) where
  carrier := { A | Aᴴ = A }
  zero_mem' := Matrix.conjTranspose_zero
  add_mem' ha hb := by
    change (_ + _)ᴴ = _ + _
    rw [Matrix.conjTranspose_add, ha, hb]
  smul_mem' c A ha := by
    change (c • A)ᴴ = c • A
    apply Matrix.ext
    intro i j
    have hij : star (A j i) = A i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun ha i) j
    change star (c • A j i) = c • A i j
    rw [← hij]
    ext <;> simp

theorem finrank_classicalDiag (N : ℕ) : Module.finrank ℝ (ClassicalDiag N) = N := by
  simp

theorem card_upperTri_le (N : ℕ) :
    Fintype.card { p : Fin N × Fin N // p.1 ≤ p.2 } = N * (N + 1) / 2 := by
  induction N with
  | zero =>
    simp
  | succ n ih =>
    let e : { p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2 } ≃
        { p : Fin n × Fin n // p.1 ≤ p.2 } ⊕ Fin (n + 1) :=
      { toFun := fun p =>
          if h : p.val.2 = Fin.last n then
            Sum.inr p.val.1
          else
            Sum.inl ⟨(⟨p.val.1.val, lt_of_le_of_lt p.property (Fin.lt_last_iff_ne_last.2 h)⟩,
              ⟨p.val.2.val, Fin.lt_last_iff_ne_last.2 h⟩), p.property⟩
        invFun := fun s =>
          match s with
          | Sum.inl q => ⟨(q.val.1.castSucc, q.val.2.castSucc), q.property⟩
          | Sum.inr i => ⟨(i, Fin.last n), Fin.le_last i⟩
        left_inv := fun p => by
          by_cases h : p.val.2 = Fin.last n
          · simp only [h, dite_eq_left]
            apply Subtype.ext
            exact Prod.ext rfl h.symm
          · simp only [h, dite_eq_right, not_false_eq_true]
            apply Subtype.ext
            exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
        right_inv := fun s => by
          cases s with
          | inl q =>
            have hne : q.val.2.castSucc ≠ Fin.last n := Fin.castSucc_ne_last q.val.2
            simp only [hne, dite_eq_right, not_false_eq_true]
            rfl
          | inr i =>
            simp }
    rw [Fintype.card_congr e, Fintype.card_sum, ih, Fintype.card_fin]
    have h2 : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
    have hmul : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    omega

theorem card_strictUpperTri (N : ℕ) :
    2 * Fintype.card { p : Fin N × Fin N // p.1 < p.2 } + N = N ^ 2 := by
  induction N with
  | zero =>
    simp
  | succ n ih =>
    let e : { p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2 } ≃
        { p : Fin n × Fin n // p.1 < p.2 } ⊕ Fin n :=
      { toFun := fun p =>
          if h : p.val.2 = Fin.last n then
            Sum.inr ⟨p.val.1.val, by
              have hlt : p.val.1 < Fin.last n := h ▸ p.property
              exact hlt⟩
          else
            Sum.inl ⟨(⟨p.val.1.val, lt_trans p.property (Fin.lt_last_iff_ne_last.2 h)⟩,
              ⟨p.val.2.val, Fin.lt_last_iff_ne_last.2 h⟩), p.property⟩
        invFun := fun s =>
          match s with
          | Sum.inl q => ⟨(q.val.1.castSucc, q.val.2.castSucc), q.property⟩
          | Sum.inr i => ⟨(i.castSucc, Fin.last n), Fin.castSucc_lt_last i⟩
        left_inv := fun p => by
          by_cases h : p.val.2 = Fin.last n
          · simp only [h, dite_eq_left]
            apply Subtype.ext
            exact Prod.ext (Fin.ext rfl) h.symm
          · simp only [h, dite_eq_right, not_false_eq_true]
            apply Subtype.ext
            exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
        right_inv := fun s => by
          cases s with
          | inl q =>
            have hne : q.val.2.castSucc ≠ Fin.last n := Fin.castSucc_ne_last q.val.2
            simp only [hne, dite_eq_right, not_false_eq_true]
            rfl
          | inr i =>
            simp }
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin]
    ring_nf at ih ⊢
    omega

def realSymmetricEquiv (N : ℕ) :
    RealSymmetric N ≃ₗ[ℝ] ({ p : Fin N × Fin N // p.1 ≤ p.2 } → ℝ) where
  toFun A p := A.val p.val.1 p.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    ⟨Matrix.of fun i j =>
      if h : i ≤ j then f ⟨(i, j), h⟩ else f ⟨(j, i), le_of_not_ge h⟩, by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      by_cases hij : i ≤ j
      · by_cases hji : j ≤ i
        · have heq : i = j := le_antisymm hij hji
          subst heq
          simp
        · simp [hij, hji]
      · have hji : j ≤ i := le_of_not_ge hij
        simp [hij, hji]⟩
  left_inv A := by
    apply Subtype.ext
    ext i j
    simp only [Matrix.of_apply]
    by_cases h : i ≤ j
    · simp [h]
    · simp only [h, dite_eq_right, not_false_eq_true]
      have hA := congrFun (congrFun A.property i) j
      simpa [Matrix.transpose_apply] using hA
  right_inv f := by
    funext p
    simp [p.property]

theorem finrank_realSymmetric (N : ℕ) :
    Module.finrank ℝ (RealSymmetric N) = K_real N := by
  rw [(realSymmetricEquiv N).finrank_eq, Module.finrank_pi_fintype]
  simp [K_real, card_upperTri_le]

theorem finrank_complexHermitian (N : ℕ) :
    Module.finrank ℝ (ComplexHermitian N) = K_complex N := by
  simpa [ComplexHermitian, K_complex] using finrank_hermitian (n := Fin N)

private theorem quat_eq_coe_re_of_star_eq {q : Quaternion ℝ} (h : star q = q) :
    q = (q.re : Quaternion ℝ) := by
  have hi : q.imI = 0 := by
    have := congrArg QuaternionAlgebra.imI h
    simp at this
    linarith
  have hj : q.imJ = 0 := by
    have := congrArg QuaternionAlgebra.imJ h
    simp at this
    linarith
  have hk : q.imK = 0 := by
    have := congrArg QuaternionAlgebra.imK h
    simp at this
    linarith
  ext <;> simp [hi, hj, hk]

def quatHermitianEquiv (N : ℕ) :
    QuatHermitian N ≃ₗ[ℝ]
      ((Fin N → ℝ) × ({ p : Fin N × Fin N // p.1 < p.2 } → Quaternion ℝ)) where
  toFun A := (fun i => (A.val i i).re, fun p => A.val p.val.1 p.val.2)
  map_add' _ _ := by
    apply Prod.ext <;> funext i <;> simp
  map_smul' _ _ := by
    apply Prod.ext <;> funext i <;> simp
  invFun du :=
    ⟨Matrix.of fun i j =>
      if h : i < j then du.2 ⟨(i, j), h⟩
      else if h' : j < i then star (du.2 ⟨(j, i), h'⟩)
      else (du.1 i : Quaternion ℝ), by
      apply Matrix.ext
      intro i j
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hnot : ¬ j < i := not_lt.2 hij.le
        simp [hij, hnot]
      · simp
      · have hnot : ¬ i < j := not_lt.2 hji.le
        simp [hji, hnot]⟩
  left_inv A := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij]
    · simp only [lt_irrefl, dite_eq_right, not_false_eq_true]
      have hdiag : star (A.val i i) = A.val i i := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun A.property i) i
      exact (quat_eq_coe_re_of_star_eq hdiag).symm
    · have hnot : ¬ i < j := not_lt.2 hji.le
      simp only [hnot, dite_eq_right, hji, dite_eq_left, not_false_eq_true]
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun A.property i) j
  right_inv du := by
    rcases du with ⟨d, u⟩
    apply Prod.ext
    · funext i
      simp
    · funext p
      simp [p.property]

theorem finrank_quatHermitian_add (N : ℕ) :
    Module.finrank ℝ (QuatHermitian N) + N = 2 * N ^ 2 := by
  rw [(quatHermitianEquiv N).finrank_eq, Module.finrank_prod,
    Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp only [Module.finrank_self, Quaternion.finrank_eq_four, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hc := card_strictUpperTri N
  omega

theorem finrank_quatHermitian (N : ℕ) (hN : 1 ≤ N) :
    Module.finrank ℝ (QuatHermitian N) = K_quat N := by
  have h := finrank_quatHermitian_add N
  have hq : K_quat N + N = 2 * N ^ 2 := by
    unfold K_quat
    have h2N : 1 ≤ 2 * N := by omega
    zify [h2N]
    ring
  omega

theorem real_local_tomography_discrepancy (N_A N_B : ℕ) (hA : 1 ≤ N_A) (hB : 1 ≤ N_B) :
    K_real (N_A * N_B) =
      K_real N_A * K_real N_B + (N_A * (N_A - 1) / 2) * (N_B * (N_B - 1) / 2) := by
  unfold K_real
  have hdA : 2 ∣ N_A * (N_A + 1) := (Nat.even_mul_succ_self N_A).two_dvd
  have hdB : 2 ∣ N_B * (N_B + 1) := (Nat.even_mul_succ_self N_B).two_dvd
  have hdAB : 2 ∣ N_A * N_B * (N_A * N_B + 1) := (Nat.even_mul_succ_self (N_A * N_B)).two_dvd
  have hdA' : 2 ∣ N_A * (N_A - 1) := (Nat.even_mul_pred_self N_A).two_dvd
  have hdB' : 2 ∣ N_B * (N_B - 1) := (Nat.even_mul_pred_self N_B).two_dvd
  obtain ⟨a, ha⟩ := hdA
  obtain ⟨b, hb⟩ := hdB
  obtain ⟨ab, hab⟩ := hdAB
  obtain ⟨a', ha'⟩ := hdA'
  obtain ⟨b', hb'⟩ := hdB'
  have h1 : N_A * (N_A + 1) / 2 = a := by omega
  have h2 : N_B * (N_B + 1) / 2 = b := by omega
  have h3 : N_A * N_B * (N_A * N_B + 1) / 2 = ab := by omega
  have h4 : N_A * (N_A - 1) / 2 = a' := by omega
  have h5 : N_B * (N_B - 1) / 2 = b' := by omega
  rw [h1, h2, h3, h4, h5]
  zify [hA, hB] at ha hb hab ha' hb' ⊢
  nlinarith

theorem real_fails_local_tomography (N_A N_B : ℕ) (hA : 2 ≤ N_A) (hB : 2 ≤ N_B) :
    K_real N_A * K_real N_B < K_real (N_A * N_B) := by
  rw [real_local_tomography_discrepancy N_A N_B (by omega) (by omega)]
  have hA1 : 1 ≤ N_A - 1 := by omega
  have hB1 : 1 ≤ N_B - 1 := by omega
  have hposA : 0 < N_A * (N_A - 1) / 2 := by
    have : 2 ≤ N_A * (N_A - 1) := by nlinarith
    omega
  have hposB : 0 < N_B * (N_B - 1) / 2 := by
    have : 2 ≤ N_B * (N_B - 1) := by nlinarith
    omega
  have hprod : 0 < (N_A * (N_A - 1) / 2) * (N_B * (N_B - 1) / 2) := Nat.mul_pos hposA hposB
  omega

theorem realSymmetric_fails_local_tomography (N_A N_B : ℕ) (hA : 2 ≤ N_A) (hB : 2 ≤ N_B) :
    Module.finrank ℝ (RealSymmetric N_A) * Module.finrank ℝ (RealSymmetric N_B) <
      Module.finrank ℝ (RealSymmetric (N_A * N_B)) := by
  rw [finrank_realSymmetric, finrank_realSymmetric, finrank_realSymmetric]
  exact real_fails_local_tomography N_A N_B hA hB

theorem quat_local_tomography_discrepancy (N_A N_B : ℕ) (hA : 1 ≤ N_A) (hB : 1 ≤ N_B) :
    K_quat N_A * K_quat N_B =
      K_quat (N_A * N_B) + 2 * N_A * N_B * (N_A - 1) * (N_B - 1) := by
  unfold K_quat
  have h2A : 1 ≤ 2 * N_A := by omega
  have h2B : 1 ≤ 2 * N_B := by omega
  have h2AB : 1 ≤ 2 * (N_A * N_B) := by nlinarith
  zify [hA, hB, h2A, h2B, h2AB]
  ring

theorem quat_fails_local_tomography (N_A N_B : ℕ) (hA : 2 ≤ N_A) (hB : 2 ≤ N_B) :
    K_quat (N_A * N_B) < K_quat N_A * K_quat N_B := by
  rw [quat_local_tomography_discrepancy N_A N_B (by omega) (by omega)]
  have hA0 : 0 < N_A := by omega
  have hB0 : 0 < N_B := by omega
  have hA1 : 0 < N_A - 1 := by omega
  have hB1 : 0 < N_B - 1 := by omega
  have hpos : 0 < 2 * N_A * N_B * (N_A - 1) * (N_B - 1) := by positivity
  omega

theorem quatHermitian_fails_local_tomography (N_A N_B : ℕ) (hA : 2 ≤ N_A) (hB : 2 ≤ N_B) :
    Module.finrank ℝ (QuatHermitian (N_A * N_B)) <
      Module.finrank ℝ (QuatHermitian N_A) * Module.finrank ℝ (QuatHermitian N_B) := by
  rw [finrank_quatHermitian (N_A * N_B) (by nlinarith),
    finrank_quatHermitian N_A (by omega),
    finrank_quatHermitian N_B (by omega)]
  exact quat_fails_local_tomography N_A N_B hA hB

theorem classical_satisfies_local_tomography (N_A N_B : ℕ) :
    K_classical (N_A * N_B) = K_classical N_A * K_classical N_B := rfl

theorem complex_satisfies_local_tomography (N_A N_B : ℕ) :
    K_complex (N_A * N_B) = K_complex N_A * K_complex N_B :=
  mul_pow N_A N_B 2

theorem dyson_tomography_discrepancy (β N_A N_B : ℝ) :
    4 * (K_dyson β (N_A * N_B) - K_dyson β N_A * K_dyson β N_B) =
      β * (2 - β) * N_A * N_B * (N_A - 1) * (N_B - 1) := by
  unfold K_dyson
  ring

theorem dyson_local_tomography_iff (β N_A N_B : ℝ) (hA : 1 < N_A) (hB : 1 < N_B) :
    K_dyson β (N_A * N_B) = K_dyson β N_A * K_dyson β N_B ↔ β = 0 ∨ β = 2 := by
  have hfac : N_A * N_B * (N_A - 1) * (N_B - 1) ≠ 0 := by
    have hA0 : N_A ≠ 0 := by linarith
    have hB0 : N_B ≠ 0 := by linarith
    have hA1 : N_A - 1 ≠ 0 := by linarith
    have hB1 : N_B - 1 ≠ 0 := by linarith
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hA0 hB0) hA1) hB1
  constructor
  · intro h
    have h0 := dyson_tomography_discrepancy β N_A N_B
    rw [h, sub_self, mul_zero] at h0
    have hprod : β * (2 - β) * (N_A * N_B * (N_A - 1) * (N_B - 1)) = 0 := by
      linarith
    have hβ : β * (2 - β) = 0 := (mul_eq_zero.1 hprod).resolve_right hfac
    rcases mul_eq_zero.1 hβ with hβ0 | hβ2
    · exact Or.inl hβ0
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> (unfold K_dyson; ring)

theorem not_parameterCount_real : ¬ ParameterCount K_real := by
  intro h
  have hmul := h.mul 2 2 two_pos two_pos
  have hlt := real_fails_local_tomography 2 2 le_rfl le_rfl
  omega

theorem not_parameterCount_quat : ¬ ParameterCount K_quat := by
  intro h
  have hmul := h.mul 2 2 two_pos two_pos
  have hlt := quat_fails_local_tomography 2 2 le_rfl le_rfl
  omega

theorem motion_preserves_pure {V : Type*} [AddCommGroup V] [Module ℝ V] {S : StateSpace V}
    (φ : Motion S) (t : ℝ) {ω : S.states} (hω : S.Pure ω) : S.Pure (φ.flow t ω) := by
  intro ω₁ ω₂ a b ha hb hab hm
  have hinv : ∀ τ, φ.flow (-t) (φ.flow t τ) = τ := fun τ => by
    rw [← φ.flow_add, neg_add_cancel, φ.flow_zero]
  have hfwd : ∀ τ, φ.flow t (φ.flow (-t) τ) = τ := fun τ => by
    rw [← φ.flow_add, add_neg_cancel, φ.flow_zero]
  have hm' : ω = S.mix (φ.flow (-t) ω₁) (φ.flow (-t) ω₂) a b ha.le hb.le hab := by
    rw [← hinv ω, hm, φ.flow_mix]
  have heq := hω _ _ a b ha hb hab hm'
  rw [← hfwd ω₁, ← hfwd ω₂, heq]

def ballOnePos : (ball 1).states :=
  ⟨!₂[1], by simp [ball, norm_line]⟩

def ballOneNeg : (ball 1).states :=
  ⟨!₂[-1], by simp [ball, norm_line]⟩

theorem ballOnePos_pure : (ball 1).Pure ballOnePos :=
  ball_pure (by simp [ballOnePos, norm_line])

theorem ballOneNeg_pure : (ball 1).Pure ballOneNeg :=
  ball_pure (by simp [ballOneNeg, norm_line])

theorem ballOnePos_ne_ballOneNeg : ballOnePos ≠ ballOneNeg := by
  intro h
  have h0 := congrArg (fun ω : (ball 1).states => (ω : E 1) 0) h
  simp [ballOnePos, ballOneNeg] at h0
  norm_num at h0

theorem ball_one_no_continuous_reversible_transition (φ : Motion (ball 1)) (t : ℝ) :
    φ.flow t ballOnePos ≠ ballOneNeg := by
  intro ht
  let f : ℝ → ℝ := fun s => (axisQuestion (0 : Fin 1)).yes (φ.flow s ballOnePos)
  have hf_cont : Continuous f := φ.continuous_yes (axisQuestion 0) ballOnePos
  have hf_val : ∀ s : ℝ, f s = 0 ∨ f s = 1 := by
    intro s
    have hpure : (ball 1).Pure (φ.flow s ballOnePos) := motion_preserves_pure φ s ballOnePos_pure
    have hnorm : ‖(φ.flow s ballOnePos : E 1)‖ = 1 :=
      ball_norm_eq_one_of_pure one_pos hpure
    rw [norm_line] at hnorm
    have hcoord : (φ.flow s ballOnePos : E 1) 0 = 1 ∨ (φ.flow s ballOnePos : E 1) 0 = -1 :=
      abs_eq zero_le_one |>.1 hnorm
    rcases hcoord with h1 | h1
    · right
      simp [f, axisQuestion, h1]
    · left
      simp [f, axisQuestion, h1]
  have hf0 : f 0 = 1 := by
    simp [f, φ.flow_zero, axisQuestion, ballOnePos]
  have hft : f t = 0 := by
    simp [f, ht, axisQuestion, ballOneNeg]
  have hhalf : ∃ s : ℝ, f s = 1 / 2 := by
    rcases le_total 0 t with hle | hle
    · have hmem : (1 / 2 : ℝ) ∈ Set.Icc (f t) (f 0) := by
        rw [hft, hf0]
        constructor <;> norm_num
      obtain ⟨s, -, hs⟩ := intermediate_value_Icc' hle hf_cont.continuousOn hmem
      exact ⟨s, hs⟩
    · have hmem : (1 / 2 : ℝ) ∈ Set.Icc (f t) (f 0) := by
        rw [hft, hf0]
        constructor <;> norm_num
      obtain ⟨s, -, hs⟩ := intermediate_value_Icc hle hf_cont.continuousOn hmem
      exact ⟨s, hs⟩
  obtain ⟨s, hs⟩ := hhalf
  rcases hf_val s with h0 | h1 <;> linarith

theorem classical_bit_no_continuous_reversible_transition (φ : Motion (classical (Fin 2))) (t : ℝ) :
    φ.flow t (ballIsBit.toEquiv ballOnePos) ≠ ballIsBit.toEquiv ballOneNeg := by
  intro ht
  let ψ : Motion (ball 1) := ballIsBit.symm.move φ
  have hψ : ψ.flow t ballOnePos = ballOneNeg := by
    change ballIsBit.toEquiv.symm (φ.flow t (ballIsBit.toEquiv ballOnePos)) = ballOneNeg
    rw [ht, Equiv.symm_apply_apply]
  exact ball_one_no_continuous_reversible_transition ψ t hψ

theorem ball_one_not_transitive_pure :
    ¬ (∀ ω ω' : (ball 1).states, (ball 1).Pure ω → (ball 1).Pure ω' →
        ∃ (φ : Motion (ball 1)) (t : ℝ), φ.flow t ω = ω') := by
  intro h
  obtain ⟨φ, t, ht⟩ := h ballOnePos ballOneNeg ballOnePos_pure ballOneNeg_pure
  exact ball_one_no_continuous_reversible_transition φ t ht

theorem hardy_continuous_reversibility_rules_out_classical {V : ℕ → Type*}
    [∀ N, AddCommGroup (V N)] [∀ N, Module ℝ (V N)]
    (Θ : LevelTheory V) {k : ℕ} (e : SameStates (Θ.system 2) (ball k))
    (hrev : ∀ ω ω' : (Θ.system 2).states, (Θ.system 2).Pure ω → (Θ.system 2).Pure ω' →
      ∃ (φ : Motion (Θ.system 2)) (t : ℝ), φ.flow t ω = ω') :
    ∃ r : ℕ, 2 ≤ r ∧ ∀ N [NeZero N], (Θ.system N).count = N ^ r := by
  obtain ⟨r, hr, hpow⟩ := Θ.exists_count_eq_pow
  have hk2 : k + 1 = 2 ^ r := by
    rw [← ball_count k, ← e.count_eq, hpow 2]
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : r = 1 := by omega
    subst hr1
    have hk1 : k = 1 := by omega
    subst hk1
    apply ball_one_not_transitive_pure
    intro ω ω' hω hω'
    obtain ⟨φ, t, ht⟩ := hrev (e.toEquiv.symm ω) (e.toEquiv.symm ω')
      (e.symm.pure hω) (e.symm.pure hω')
    refine ⟨e.move φ, t, ?_⟩
    change e.toEquiv (φ.flow t (e.toEquiv.symm ω)) = ω'
    rw [ht, Equiv.apply_symm_apply]
  exact ⟨r, hr2, hpow⟩

theorem hardy_simplicity_forces_quadratic {K : ℕ → ℕ} (hK : ParameterCount K)
    (hnonclass : K 2 ≠ 2) :
    (∀ N : ℕ, 0 < N → N ^ 2 ≤ K N) ∧
      ((∀ N : ℕ, 0 < N → K N = N ^ 2) ↔ K 2 = 4) := by
  obtain ⟨r, hr, hpow⟩ := hK.exists_pow
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : r = 1 := by omega
    subst hr1
    exact hnonclass (by simpa using hpow 2 two_pos)
  refine ⟨fun N hN => ?_, ?_⟩
  · rw [hpow N hN]
    exact Nat.pow_le_pow_right hN hr2
  · constructor
    · intro hall
      simpa using hall 2 two_pos
    · intro h2 N hN
      have h2r : 2 ^ r = 2 ^ 2 := by
        rw [← hpow 2 two_pos, h2]
        norm_num
      have hr_eq : r = 2 := Nat.pow_right_injective (by omega : 1 < 2) h2r
      rw [hpow N hN, hr_eq]

theorem hardy_l25_uniquely_forces_N_sq {V : ℕ → Type*}
    [∀ N, AddCommGroup (V N)] [∀ N, Module ℝ (V N)]
    (Θ : LevelTheory V) {k : ℕ} (e : SameStates (Θ.system 2) (ball k))
    (h₁ : (Θ.pair 2 2).TurnsFirst) (h₂ : (Θ.pair 2 2).TurnsSecond)
    (h : (Θ.pair 2 2).Interacts) :
    ∀ N [NeZero N], (Θ.system N).count = N ^ 2 := by
  have hk : k = 3 := Θ.three_questions e h₁ h₂ h
  obtain ⟨r, _, hpow⟩ := Θ.exists_count_eq_pow
  have h2 : 2 ^ r = 4 := by
    rw [← hpow 2, e.count_eq, ball_count, hk]
  have hr : r = 2 := by
    have : 2 ^ r = 2 ^ 2 := by omega
    exact Nat.pow_right_injective (by omega : 1 < 2) this
  intro N hN
  rw [hpow N, hr]

theorem hardy_l25_uniquely_forces_N_sq_nonvacuous :
    ∀ N [NeZero N], (quantumTheory.system N).count = N ^ 2 :=
  hardy_l25_uniquely_forces_N_sq quantumTheory quantumTheory_ball
    quantumTheory_moves.1 quantumTheory_moves.2.1 quantumTheory_moves.2.2

theorem jordan_division_algebra_uniquely_complex (β : ℝ)
    (hloc : K_dyson β (2 * 2) = K_dyson β 2 * K_dyson β 2)
    (hnonclass : β ≠ 0) :
    β = 2 ∧ ∀ N : ℝ, K_dyson β N = N ^ 2 := by
  have h02 := (dyson_local_tomography_iff β 2 2 (by norm_num) (by norm_num)).1 hloc
  have hβ : β = 2 := h02.resolve_left hnonclass
  refine ⟨hβ, fun N => ?_⟩
  rw [hβ]
  unfold K_dyson
  ring

end PhysProof.ItFromBit

assert_pure_kernel PhysProof.ItFromBit.finrank_classicalDiag
assert_pure_kernel PhysProof.ItFromBit.finrank_realSymmetric
assert_pure_kernel PhysProof.ItFromBit.finrank_complexHermitian
assert_pure_kernel PhysProof.ItFromBit.finrank_quatHermitian_add
assert_pure_kernel PhysProof.ItFromBit.finrank_quatHermitian
assert_pure_kernel PhysProof.ItFromBit.real_local_tomography_discrepancy
assert_pure_kernel PhysProof.ItFromBit.real_fails_local_tomography
assert_pure_kernel PhysProof.ItFromBit.realSymmetric_fails_local_tomography
assert_pure_kernel PhysProof.ItFromBit.quat_local_tomography_discrepancy
assert_pure_kernel PhysProof.ItFromBit.quat_fails_local_tomography
assert_pure_kernel PhysProof.ItFromBit.quatHermitian_fails_local_tomography
assert_pure_kernel PhysProof.ItFromBit.dyson_tomography_discrepancy
assert_pure_kernel PhysProof.ItFromBit.dyson_local_tomography_iff
assert_pure_kernel PhysProof.ItFromBit.not_parameterCount_real
assert_pure_kernel PhysProof.ItFromBit.not_parameterCount_quat
assert_pure_kernel PhysProof.ItFromBit.ball_one_no_continuous_reversible_transition
assert_pure_kernel PhysProof.ItFromBit.classical_bit_no_continuous_reversible_transition
assert_pure_kernel PhysProof.ItFromBit.hardy_continuous_reversibility_rules_out_classical
assert_pure_kernel PhysProof.ItFromBit.hardy_simplicity_forces_quadratic
assert_pure_kernel PhysProof.ItFromBit.hardy_l25_uniquely_forces_N_sq
assert_pure_kernel PhysProof.ItFromBit.hardy_l25_uniquely_forces_N_sq_nonvacuous
assert_pure_kernel PhysProof.ItFromBit.jordan_division_algebra_uniquely_complex
