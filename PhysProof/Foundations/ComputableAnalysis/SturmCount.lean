import PhysProof.Foundations.ComputableAnalysis.FiniteDimSpectral
import PhysProof.Analysis.Hermitian.CauchyInterlacing
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Jacobi eigenvalue count with a minor guard — Sign changes in leading principal minors count eigenvalues for a rational Hermitian matrix when the shifted leading minors are nonzero. -/

open Finset Matrix Polynomial
open PhysProof.Hermitian

attribute [local implicit_reducible] Matrix

namespace PhysProof

section T1
open Polynomial

variable {n : ℕ}

theorem lead_symm (A : Matrix (Fin n) (Fin n) ℚ) (hA : ∀ i j, A i j = A j i)
    (k : ℕ) (hk : k ≤ n) : ∀ i j, lead A k hk i j = lead A k hk j i := by
  intro i j; exact hA _ _

theorem blockHerm (A : Matrix (Fin n) (Fin n) ℚ) (hA : ∀ i j, A i j = A j i)
    (k : ℕ) (hk : k ≤ n) :
    ((leadR A k hk).map (fun r : ℝ => (r : ℂ))).IsHermitian :=
  isHermitian_of_symm (lead A k hk) (lead_symm A hA k hk)

noncomputable def blockCount (A : Matrix (Fin n) (Fin n) ℚ) (hA : ∀ i j, A i j = A j i)
    (k : ℕ) (hk : k ≤ n) (t : ℝ) : ℕ :=
  (Finset.univ.filter (fun i : Fin k => (blockHerm A hA k hk).eigenvalues i < t)).card

theorem blockHerm_submatrix_eigenvalues (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : ∀ i j, A i j = A j i) {k : ℕ} (hk : k + 1 ≤ n) :
    ((blockHerm A hA (k + 1) hk).submatrix Fin.castSucc).eigenvalues
      = (blockHerm A hA k (by omega)).eigenvalues := rfl

theorem blockCount_interlace (A : Matrix (Fin n) (Fin n) ℚ) (hA : ∀ i j, A i j = A j i)
    {k : ℕ} (hk : k + 1 ≤ n) (t : ℝ) :
    blockCount A hA k (by omega) t ≤ blockCount A hA (k + 1) hk t
    ∧ blockCount A hA (k + 1) hk t ≤ blockCount A hA k (by omega) t + 1 := by
  have h := countLt_interlace (blockHerm A hA (k + 1) hk) t
  rw [blockHerm_submatrix_eigenvalues A hA hk] at h
  exact h

theorem blockCount_zero (A : Matrix (Fin n) (Fin n) ℚ) (hA : ∀ i j, A i j = A j i)
    (t : ℝ) : blockCount A hA 0 (Nat.zero_le n) t = 0 := by
  simp [blockCount]

theorem blockCount_n (H : RatHermitian n) (t : ℝ) :
    blockCount H.entries H.sym n le_rfl t
      = (Finset.univ.filter (fun i : Fin n => H.isHermitian.eigenvalues i < t)).card := rfl

theorem leadPoly_roots (A : Matrix (Fin n) (Fin n) ℚ) (hA : ∀ i j, A i j = A j i)
    (k : ℕ) (hk : k ≤ n) :
    (leadPoly A k hk).roots = Multiset.map (blockHerm A hA k hk).eigenvalues Finset.univ.val := by
  rw [leadPoly, Polynomial.roots_C_mul _ (by simp : ((-1 : ℝ) ^ k) ≠ 0)]
  exact roots_charpoly_real_of_isHermitian (leadR A k hk) (blockHerm A hA k hk)

theorem card_leadPoly_roots_lt (A : Matrix (Fin n) (Fin n) ℚ) (hA : ∀ i j, A i j = A j i)
    (k : ℕ) (hk : k ≤ n) (t : ℝ) :
    Multiset.card ((leadPoly A k hk).roots.filter (fun r => r < t)) = blockCount A hA k hk t := by
  rw [leadPoly_roots A hA k hk, card_filter_map_eq]
  rfl

theorem leadPoly_roots_card (A : Matrix (Fin n) (Fin n) ℚ) (hA : ∀ i j, A i j = A j i)
    (k : ℕ) (hk : k ≤ n) :
    Multiset.card (leadPoly A k hk).roots = (leadPoly A k hk).natDegree := by
  rw [leadPoly_roots A hA k hk, Multiset.card_map, leadPoly_natDegree]
  simp

theorem leadPoly_eval_pos_iff_even (A : Matrix (Fin n) (Fin n) ℚ) (hA : ∀ i j, A i j = A j i)
    (k : ℕ) (hk : k ≤ n) (t : ℝ) (ht : (leadPoly A k hk).eval t ≠ 0) :
    0 < (leadPoly A k hk).eval t ↔ Even (blockCount A hA k hk t) := by
  have key := eval_mul_neg_one_pow_card_lt_pos (leadPoly A k hk) k
    (leadPoly_roots_card A hA k hk) (leadPoly_natDegree A k hk) (leadPoly_leadingCoeff A k hk) t ht
  rw [card_leadPoly_roots_lt A hA k hk t] at key
  rcases Nat.even_or_odd (blockCount A hA k hk t) with he | ho
  · rw [he.neg_one_pow, mul_one] at key
    exact ⟨fun _ => he, fun _ => key⟩
  · rw [ho.neg_one_pow] at key
    constructor
    · intro hpos; nlinarith
    · intro he'; exact absurd he' (Nat.not_even_iff_odd.mpr ho)

theorem minor_ne_zero_iff (A : Matrix (Fin n) (Fin n) ℚ) (t : ℚ) (k : Fin (n + 1)) :
    leadingMinorSeq (A - t • 1) k ≠ 0
      ↔ (leadPoly A k (by omega)).eval (t : ℝ) ≠ 0 := by
  rw [← leadingMinorSeq_eq_leadPoly_eval A t k]
  exact ⟨fun h hc => h (by exact_mod_cast hc), fun h hc => h (by exact_mod_cast hc)⟩

theorem minor_pos_iff_even (A : Matrix (Fin n) (Fin n) ℚ) (hA : ∀ i j, A i j = A j i)
    (t : ℚ) (k : Fin (n + 1)) (hk : leadingMinorSeq (A - t • 1) k ≠ 0) :
    0 < leadingMinorSeq (A - t • 1) k
      ↔ Even (blockCount A hA k (by omega) ((t : ℝ))) := by
  have hne : (leadPoly A k (by omega)).eval (t : ℝ) ≠ 0 := (minor_ne_zero_iff A t k).mp hk
  have hcast : (0 : ℝ) < ((leadingMinorSeq (A - t • 1) k : ℚ) : ℝ)
      ↔ 0 < leadingMinorSeq (A - t • 1) k := by exact_mod_cast Iff.rfl
  rw [← hcast, leadingMinorSeq_eq_leadPoly_eval A t k]
  exact leadPoly_eval_pos_iff_even A hA k (by omega) (t : ℝ) hne

end T1
section T2
open Polynomial

variable {n : ℕ}

theorem eq_iff_even_iff_even {m p : ℕ} (h1 : m ≤ p) (h2 : p ≤ m + 1) :
    m = p ↔ (Even m ↔ Even p) := by
  rw [Nat.even_iff, Nat.even_iff]
  omega

theorem flagB_eq_true_iff_of_ne_zero {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    flagB a b = true ↔ ¬ ((0 < a) ↔ (0 < b)) := by
  rw [flagB_iff]
  constructor
  · rintro (h | ⟨h0, _⟩)
    · rw [mul_neg_iff] at h
      rcases h with ⟨hpa, hnb⟩ | ⟨hna, hpb⟩
      · intro hiff; have := hiff.mp hpa; linarith
      · intro hiff; have := hiff.mpr hpb; linarith
    · exact absurd h0 ha
  · intro h
    left
    rcases lt_or_gt_of_ne ha with hna | hpa
    · rcases lt_or_gt_of_ne hb with hnb | hpb
      · exact absurd (iff_of_false (by linarith) (by linarith)) h
      · exact mul_neg_of_neg_of_pos hna hpb
    · rcases lt_or_gt_of_ne hb with hnb | hpb
      · exact mul_neg_of_pos_of_neg hpa hnb
      · exact absurd (iff_of_true hpa hpb) h

theorem blockCount_mono (A : Matrix (Fin n) (Fin n) ℚ) (hA : ∀ i j, A i j = A j i)
    (k : ℕ) (hk : k ≤ n) {s t : ℝ} (hst : s ≤ t) :
    blockCount A hA k hk s ≤ blockCount A hA k hk t := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  linarith

theorem flagB_eq_count_step (A : Matrix (Fin n) (Fin n) ℚ) (hA : ∀ i j, A i j = A j i)
    (t : ℚ) {k : ℕ} (hk : k + 1 ≤ n)
    (h0 : leadingMinorSeq (A - t • 1) ⟨k, by omega⟩ ≠ 0)
    (h1 : leadingMinorSeq (A - t • 1) ⟨k + 1, by omega⟩ ≠ 0) :
    blockCount A hA (k + 1) hk (t : ℝ)
      = blockCount A hA k (by omega) (t : ℝ)
        + (if flagB (leadingMinorSeq (A - t • 1) ⟨k, by omega⟩)
                    (leadingMinorSeq (A - t • 1) ⟨k + 1, by omega⟩) then 1 else 0) := by
  have hp0 : 0 < leadingMinorSeq (A - t • 1) (⟨k, by omega⟩ : Fin (n + 1))
      ↔ Even (blockCount A hA k (by omega) (t : ℝ)) :=
    minor_pos_iff_even A hA t ⟨k, by omega⟩ h0
  have hp1 : 0 < leadingMinorSeq (A - t • 1) (⟨k + 1, by omega⟩ : Fin (n + 1))
      ↔ Even (blockCount A hA (k + 1) hk (t : ℝ)) :=
    minor_pos_iff_even A hA t ⟨k + 1, by omega⟩ h1
  obtain ⟨hle, hle'⟩ := blockCount_interlace A hA hk (t : ℝ)
  by_cases hflag : flagB (leadingMinorSeq (A - t • 1) ⟨k, by omega⟩)
                         (leadingMinorSeq (A - t • 1) ⟨k + 1, by omega⟩) = true
  · rw [if_pos hflag]
    have hsig := (flagB_eq_true_iff_of_ne_zero h0 h1).mp hflag
    have hne : blockCount A hA k (by omega) (t : ℝ) ≠ blockCount A hA (k + 1) hk (t : ℝ) := by
      intro he
      have hev : Even (blockCount A hA k (by omega) (t : ℝ))
          ↔ Even (blockCount A hA (k + 1) hk (t : ℝ)) := by rw [he]
      exact hsig (hp0.trans (hev.trans hp1.symm))
    omega
  · rw [if_neg hflag]
    have hsig : ((0 : ℚ) < leadingMinorSeq (A - t • 1) ⟨k, by omega⟩)
        ↔ (0 < leadingMinorSeq (A - t • 1) ⟨k + 1, by omega⟩) := by
      by_contra hc
      exact hflag ((flagB_eq_true_iff_of_ne_zero h0 h1).mpr hc)
    have heq := (eq_iff_even_iff_even hle hle').mpr (hp0.symm.trans (hsig.trans hp1))
    omega

theorem leadingMinorSeq_zero (A : Matrix (Fin n) (Fin n) ℚ) (j : Fin (n + 1)) (hj : j.val = 0) :
    leadingMinorSeq A j = 1 := by
  rw [leadingMinorSeq, dif_pos hj]

theorem flagB_eq_count_step_of_hminors (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : ∀ i j, A i j = A j i) (t : ℚ)
    (hminors : ∀ j : Fin (n + 1), j.val ≠ 0 → leadingMinorSeq (A - t • 1) j ≠ 0)
    {k : ℕ} (hk : k + 1 ≤ n) :
    blockCount A hA (k + 1) hk (t : ℝ)
      = blockCount A hA k (by omega) (t : ℝ)
        + (if flagB (leadingMinorSeq (A - t • 1) ⟨k, by omega⟩)
                    (leadingMinorSeq (A - t • 1) ⟨k + 1, by omega⟩) then 1 else 0) := by
  refine flagB_eq_count_step A hA t hk ?_ (hminors ⟨k + 1, by omega⟩ (Nat.succ_ne_zero k))
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · rw [leadingMinorSeq_zero _ _ rfl]; exact one_ne_zero
  · exact hminors ⟨k, by omega⟩ hpos.ne'

end T2

section T3
open Polynomial

variable {n : ℕ}

theorem prefixChanges_eq_blockCount (A : Matrix (Fin n) (Fin n) ℚ) (hA : ∀ i j, A i j = A j i)
    (t : ℚ) (hminors : ∀ j : Fin (n + 1), j.val ≠ 0 → leadingMinorSeq (A - t • 1) j ≠ 0) :
    ∀ (k : ℕ) (hk : k ≤ n),
      prefixChanges (leadingMinorSeq (A - t • 1)) k hk = blockCount A hA k hk (t : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro hk
    rw [prefixChanges_zero, blockCount_zero]
  | succ k ih =>
    intro hk
    rw [prefixChanges_succ, ih (by omega),
        flagB_eq_count_step_of_hminors A hA t hminors hk]

theorem blockEigenvalue_ne_of_leadPoly_ne_zero (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : ∀ i j, A i j = A j i) (k : ℕ) (hk : k ≤ n) (t : ℝ)
    (hne : (leadPoly A k hk).eval t ≠ 0) :
    ∀ j : Fin k, (blockHerm A hA k hk).eigenvalues j ≠ t := by
  intro j hj
  apply hne
  have hmem : t ∈ (leadPoly A k hk).roots := by
    rw [leadPoly_roots A hA k hk, Multiset.mem_map]
    exact ⟨j, by simp, hj⟩
  exact (Polynomial.mem_roots'.mp hmem).2

theorem countEigsBelow_eq_spectrum_count_proved
    {n : ℕ} (H : RatHermitian n) (t : ℚ)
    (hminors : ∀ k : Fin (n + 1), k.val ≠ 0 →
      leadingMinorSeq (H.entries - t • 1) k ≠ 0) :
    countEigsBelow H.entries t =
      (Finset.univ.filter (fun i => H.isHermitian.eigenvalues i ≤ (t : ℝ))).card := by
  have hnoteig : ∀ j : Fin n, H.isHermitian.eigenvalues j ≠ (t : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · intro j; exact j.elim0
    · have hmin : leadingMinorSeq (H.entries - t • 1) (⟨n, by omega⟩ : Fin (n + 1)) ≠ 0 :=
        hminors ⟨n, by omega⟩ hpos.ne'
      have hne : (leadPoly H.entries n le_rfl).eval ((t : ℚ) : ℝ) ≠ 0 :=
        (minor_ne_zero_iff H.entries t ⟨n, by omega⟩).mp hmin
      exact blockEigenvalue_ne_of_leadPoly_ne_zero H.entries H.sym n le_rfl ((t : ℚ) : ℝ) hne
  calc countEigsBelow H.entries t
      = prefixChanges (leadingMinorSeq (H.entries - t • 1)) n le_rfl :=
        countEigsBelow_eq_prefixChanges H.entries t
    _ = blockCount H.entries H.sym n le_rfl ((t : ℚ) : ℝ) :=
        prefixChanges_eq_blockCount H.entries H.sym t hminors n le_rfl
    _ = (Finset.univ.filter (fun i : Fin n => H.isHermitian.eigenvalues i < ((t : ℚ) : ℝ))).card :=
        blockCount_n H ((t : ℚ) : ℝ)
    _ = (Finset.univ.filter (fun i : Fin n => H.isHermitian.eigenvalues i ≤ ((t : ℚ) : ℝ))).card :=
        (card_filter_le_eq_of_ne H.isHermitian.eigenvalues ((t : ℚ) : ℝ) hnoteig).symm

def diag12 : RatHermitian 2 where
  entries := Matrix.diagonal (fun i : Fin 2 => (i.val : ℚ) + 1)
  sym := by
    intro i j
    simp only [Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]

theorem hminors_diag12 : ∀ k : Fin (2 + 1), k.val ≠ 0 →
    leadingMinorSeq ((Matrix.diagonal (fun i : Fin 2 => (i.val : ℚ) + 1)) - (0 : ℚ) • 1) k ≠ 0 := by
  intro k hk
  rcases k with ⟨kv, hkv⟩
  interval_cases kv
  · exact absurd rfl hk
  · rw [leadingMinorSeq, dif_neg (by simp)]
    rw [Matrix.det_fin_one]
    simp [Fin.castLE]
  · rw [leadingMinorSeq, dif_neg (by simp)]
    rw [Matrix.det_fin_two]
    norm_num [Fin.castLE]

theorem hminors_diag12' : ∀ k : Fin (2 + 1), k.val ≠ 0 →
    leadingMinorSeq (diag12.entries - (0 : ℚ) • 1) k ≠ 0 :=
  hminors_diag12

theorem diag12_jacobi :
    countEigsBelow diag12.entries 0 =
      (Finset.univ.filter (fun i => diag12.isHermitian.eigenvalues i ≤ ((0 : ℚ) : ℝ))).card :=
  countEigsBelow_eq_spectrum_count_proved diag12 0 hminors_diag12'

theorem leadingMinorSeq_diag12_eq :
    leadingMinorSeq (diag12.entries - (0 : ℚ) • 1) =
      fun k => if k.val = 0 then (1 : ℚ) else if k.val = 1 then 1 else 2 := by
  funext k
  rcases k with ⟨kv, hkv⟩
  interval_cases kv
  · simp [leadingMinorSeq]
  · rw [leadingMinorSeq, dif_neg (by simp)]
    rw [Matrix.det_fin_one]
    simp [diag12, Fin.castLE]
  · rw [leadingMinorSeq, dif_neg (by simp)]
    rw [Matrix.det_fin_two]
    norm_num [diag12, Fin.castLE]

theorem diag12_countEigsBelow_zero : countEigsBelow diag12.entries 0 = 0 := by
  rw [countEigsBelow_eq_prefixChanges, leadingMinorSeq_diag12_eq]
  rw [prefixChanges_succ, prefixChanges_succ, prefixChanges_zero]
  norm_num [flagB]

theorem diag12_no_eigenvalue_le_zero :
    ∀ i : Fin 2, ((0 : ℚ) : ℝ) < diag12.isHermitian.eigenvalues i := by
  have hcard : (Finset.univ.filter
      (fun i => diag12.isHermitian.eigenvalues i ≤ ((0 : ℚ) : ℝ))).card = 0 := by
    rw [← diag12_jacobi, diag12_countEigsBelow_zero]
  have hempty := Finset.card_eq_zero.mp hcard
  intro i
  by_contra hcon
  push Not at hcon
  have : i ∈ Finset.univ.filter
      (fun i => diag12.isHermitian.eigenvalues i ≤ ((0 : ℚ) : ℝ)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hcon
  rw [hempty] at this
  exact absurd this (Finset.notMem_empty i)

theorem countEigsBelow_eq_spectrum_count_proved'
    {n : ℕ} [Fintype (Fin n)] [DecidableEq (Fin n)]
    (H : RatHermitian n) (t : ℚ)
    (hminors : ∀ k : Fin (n + 1), k.val ≠ 0 →
      leadingMinorSeq (H.entries - t • 1) k ≠ 0) :
    countEigsBelow H.entries t =
      (Finset.univ.filter
        (fun i : Fin n => H.isHermitian.eigenvalues i ≤ (t : ℝ))).card := by
  have hd : ‹DecidableEq (Fin n)› = instDecidableEqFin n := Subsingleton.elim _ _
  have hf : ‹Fintype (Fin n)› = Fin.fintype n := Subsingleton.elim _ _
  subst hd
  subst hf
  exact countEigsBelow_eq_spectrum_count_proved H t hminors

def sturmH3 : RatHermitian 3 := ⟨!![-1, 0, -2; 0, -2, 0; -2, 0, 1], by decide⟩

theorem jacobi_needs_hminors :
    ¬ (∀ {n : ℕ} (H : RatHermitian n) (t : ℚ),
        countEigsBelow H.entries t =
          (Finset.univ.filter (fun i => H.isHermitian.eigenvalues i ≤ (t : ℝ))).card) := by
  intro h
  exact no_eigenvalue_labelling_matches_countEigsBelow
    ⟨sturmH3.isHermitian.eigenvalues, fun t => h sturmH3 t⟩

end T3

private def Abad : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![1, 0]

private theorem Abad_symm : ∀ i j, Abad i j = Abad j i := by decide

private theorem bad_m0 : leadingMinorSeq (Abad - (1 : ℚ) • 1) ⟨0, by omega⟩ = 1 := by
  rw [leadingMinorSeq, dif_pos rfl]

private theorem bad_m1 : leadingMinorSeq (Abad - (1 : ℚ) • 1) ⟨1, by omega⟩ = 0 := by
  rw [leadingMinorSeq, dif_neg (by norm_num), Matrix.det_fin_one]
  norm_num [Abad, Matrix.diagonal, Fin.castLE, Matrix.one_apply]

private theorem bad_m2 : leadingMinorSeq (Abad - (1 : ℚ) • 1) ⟨2, by omega⟩ = 0 := by
  rw [leadingMinorSeq, dif_neg (by norm_num), Matrix.det_fin_two]
  norm_num [Abad, Matrix.diagonal, Fin.castLE, Matrix.one_apply]

private theorem half_m2 : leadingMinorSeq (Abad - (1/2 : ℚ) • 1) ⟨2, by omega⟩ = -1/4 := by
  rw [leadingMinorSeq, dif_neg (by norm_num), Matrix.det_fin_two]
  norm_num [Abad, Matrix.diagonal, Fin.castLE, Matrix.one_apply]

private theorem half_nu2 :
    blockCount Abad Abad_symm 2 le_rfl (((1/2 : ℚ) : ℝ)) = 1 := by
  have hne : leadingMinorSeq (Abad - (1/2 : ℚ) • 1) ⟨2, by omega⟩ ≠ 0 := by
    rw [half_m2]; norm_num
  have hsign := minor_pos_iff_even Abad Abad_symm (1/2) ⟨2, by omega⟩ hne
  have hnotpos : ¬ (0 < leadingMinorSeq (Abad - (1/2 : ℚ) • 1) ⟨2, by omega⟩) := by
    rw [half_m2]; norm_num
  have hodd : ¬ Even (blockCount Abad Abad_symm 2 le_rfl (((1/2 : ℚ) : ℝ))) := by
    intro he; exact hnotpos (hsign.mpr he)
  have hub : blockCount Abad Abad_symm 2 le_rfl (((1/2 : ℚ) : ℝ)) ≤ 2 := by
    simpa [blockCount] using
      Finset.card_filter_le (Finset.univ : Finset (Fin 2))
        (fun i => (blockHerm Abad Abad_symm 2 le_rfl).eigenvalues i < (((1/2 : ℚ) : ℝ)))
  rw [Nat.even_iff] at hodd
  omega

theorem flagB_eq_count_step_needs_nonvanishing :
    ¬ (∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ) (hA : ∀ i j, A i j = A j i) (t : ℚ)
         (k : ℕ) (hk : k + 1 ≤ m),
         blockCount A hA (k + 1) hk (t : ℝ)
           = blockCount A hA k (by omega) (t : ℝ)
             + (if flagB (leadingMinorSeq (A - t • 1) ⟨k, by omega⟩)
                         (leadingMinorSeq (A - t • 1) ⟨k + 1, by omega⟩) then 1 else 0)) := by
  intro H
  have h1 := H 2 Abad Abad_symm 1 0 (by omega)
  have h2 := H 2 Abad Abad_symm 1 1 (by omega)
  rw [bad_m0, bad_m1] at h1
  rw [bad_m1, bad_m2] at h2
  norm_num [flagB, blockCount_zero] at h1 h2
  rw [h1] at h2
  have hmono := blockCount_mono Abad Abad_symm 2 le_rfl
    (s := (((1/2 : ℚ) : ℝ))) (t := (1 : ℝ)) (by norm_num)
  rw [half_nu2, h2] at hmono
  omega

end PhysProof

assert_no_sorry PhysProof.countEigsBelow_eq_spectrum_count_proved
assert_no_sorry PhysProof.countEigsBelow_eq_spectrum_count_proved'
assert_no_sorry PhysProof.prefixChanges_eq_blockCount
assert_no_sorry PhysProof.flagB_eq_count_step
assert_no_sorry PhysProof.flagB_eq_count_step_of_hminors
assert_no_sorry PhysProof.blockCount_interlace
assert_no_sorry PhysProof.leadPoly_eval_pos_iff_even
assert_no_sorry PhysProof.flagB_eq_count_step_needs_nonvanishing
assert_no_sorry PhysProof.hminors_diag12
assert_no_sorry PhysProof.diag12_jacobi

assert_pure_kernel PhysProof.countEigsBelow_eq_spectrum_count_proved
assert_pure_kernel PhysProof.countEigsBelow_eq_spectrum_count_proved'
assert_pure_kernel PhysProof.prefixChanges_eq_blockCount
assert_pure_kernel PhysProof.flagB_eq_count_step
assert_pure_kernel PhysProof.flagB_eq_count_step_of_hminors
assert_pure_kernel PhysProof.blockCount_interlace
assert_pure_kernel PhysProof.leadPoly_eval_pos_iff_even
assert_pure_kernel PhysProof.flagB_eq_count_step_needs_nonvanishing
assert_pure_kernel PhysProof.hminors_diag12
assert_pure_kernel PhysProof.diag12_jacobi
