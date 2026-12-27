import PhysProof.Foundations.ComputableAnalysis.CertifiedApproximation
import PhysProof.Foundations.ItFromBit.GapDetector
import PhysProof.Analysis.Hermitian.CourantFischerMinMax
import PhysProof.Linter
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! Computable Spectral Theory — Sturm bisection for rational symmetric matrices. Executable definitions, a counterexample for general matrices, and a correctness proof for unreduced tridiagonal ones. The proofs use Classical.choice. -/

attribute [local implicit_reducible] Matrix

namespace PhysProof

def leadingMinorSeq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (k : Fin (n + 1)) : ℚ :=
  if h : k.val = 0 then 1
  else Matrix.det
    (A.submatrix (Fin.castLE (by omega : k.val ≤ n))
                  (Fin.castLE (by omega : k.val ≤ n)))

def signChanges {n : ℕ} (f : Fin (n + 1) → ℚ) : ℕ :=
  (List.finRange n).countP fun k =>
    let a := f ⟨k.val, by omega⟩
    let b := f ⟨k.val + 1, by omega⟩
    a * b < 0 || (a == 0 && b != 0)

def countEigsBelow {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℚ) (t : ℚ) : ℕ :=
  signChanges (leadingMinorSeq (A - t • 1))

def gershRadius {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℚ) (i : Fin n) : ℚ :=
  Finset.univ.sum fun j => if i = j then 0 else |A i j|

def eigLowerBound {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℚ) (hn : 0 < n) : ℚ :=
  (Finset.univ.inf'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    (fun i => A i i - gershRadius A i)) - 1

def eigUpperBound {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℚ) (hn : 0 < n) : ℚ :=
  (Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    (fun i => A i i + gershRadius A i)) + 1

def bisectNth {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (i : ℕ) (lo hi : ℚ) : ℕ → ℚ
  | 0 => (lo + hi) / 2
  | s + 1 =>
    let mid := (lo + hi) / 2
    if countEigsBelow A mid ≤ i then bisectNth A i mid hi s
    else bisectNth A i lo mid s

def log2Ceil (target : ℚ) : ℕ :=
  if target ≤ 1 then 0
  else Nat.clog 2 target.ceil.toNat

def bisectStepsNeeded (width : ℚ) (k : ℕ) : ℕ :=
  log2Ceil (width * (2 * (↑k + 1))) + 1

def bisectInterval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (i : ℕ) (lo hi : ℚ) : ℕ → ℚ × ℚ
  | 0 => (lo, hi)
  | s + 1 =>
    let mid := (lo + hi) / 2
    if countEigsBelow A mid ≤ i then bisectInterval A i mid hi s
    else bisectInterval A i lo mid s

theorem bisectNth_eq_midpoint {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (i : ℕ) (lo hi : ℚ) (s : ℕ) :
    bisectNth A i lo hi s =
      ((bisectInterval A i lo hi s).1 + (bisectInterval A i lo hi s).2) / 2 := by
  induction s generalizing lo hi with
  | zero => simp [bisectNth, bisectInterval]
  | succ s ih =>
    simp only [bisectNth, bisectInterval]
    split <;> exact ih _ _

theorem bisectInterval_width {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (i : ℕ) (lo hi : ℚ) (s : ℕ) :
    (bisectInterval A i lo hi s).2 - (bisectInterval A i lo hi s).1 =
      (hi - lo) / 2 ^ s := by
  induction s generalizing lo hi with
  | zero => simp [bisectInterval]
  | succ s ih =>
    simp only [bisectInterval]
    split
    ·
      rw [ih]
      ring
    ·
      rw [ih]
      ring

theorem bisectInterval_sub_interval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (i : ℕ) (lo hi : ℚ) (hle : lo ≤ hi) (s : ℕ) :
    lo ≤ (bisectInterval A i lo hi s).1 ∧
    (bisectInterval A i lo hi s).2 ≤ hi := by
  induction s generalizing lo hi with
  | zero => simp [bisectInterval]
  | succ s ih =>
    simp only [bisectInterval]
    split
    ·
      obtain ⟨h1, h2⟩ := ih ((lo + hi) / 2) hi (by linarith)
      exact ⟨by linarith, h2⟩
    ·
      obtain ⟨h1, h2⟩ := ih lo ((lo + hi) / 2) (by linarith)
      exact ⟨h1, by linarith⟩

theorem bisectInterval_refines {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (i : ℕ) (lo hi : ℚ) (hle : lo ≤ hi) (s k : ℕ) :
    (bisectInterval A i lo hi s).1 ≤
      (bisectInterval A i lo hi (s + k)).1 ∧
    (bisectInterval A i lo hi (s + k)).2 ≤
      (bisectInterval A i lo hi s).2 := by
  induction s generalizing lo hi with
  | zero =>
    simp [bisectInterval]
    exact bisectInterval_sub_interval A i lo hi hle k
  | succ s ih =>
    simp only [bisectInterval, Nat.succ_add]
    split
    · exact ih _ _ (by linarith)
    · exact ih _ _ (by linarith)

theorem bisectInterval_ordered {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (i : ℕ) (lo hi : ℚ) (hle : lo ≤ hi) (s : ℕ) :
    (bisectInterval A i lo hi s).1 ≤ (bisectInterval A i lo hi s).2 := by
  have h := bisectInterval_width A i lo hi s
  have hpow : (0 : ℚ) < 2 ^ s := by positivity
  linarith [div_nonneg (sub_nonneg.mpr hle) hpow.le]

theorem bisectNth_in_bisectInterval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (i : ℕ) (lo hi : ℚ) (hle : lo ≤ hi) (s : ℕ) :
    (bisectInterval A i lo hi s).1 ≤ bisectNth A i lo hi s ∧
    bisectNth A i lo hi s ≤ (bisectInterval A i lo hi s).2 := by
  rw [bisectNth_eq_midpoint]
  have hord := bisectInterval_ordered A i lo hi hle s
  constructor <;> linarith

theorem bisectNth_dist_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (i : ℕ) (lo hi : ℚ) (hle : lo ≤ hi) (s s' : ℕ) :
    |bisectNth A i lo hi s - bisectNth A i lo hi s'| ≤
      (hi - lo) / 2 ^ min s s' := by
  rw [bisectNth_eq_midpoint A i lo hi s,
      bisectNth_eq_midpoint A i lo hi s']
  set lo_m := (bisectInterval A i lo hi (min s s')).1
  set hi_m := (bisectInterval A i lo hi (min s s')).2
  have hs_eq : min s s' + (s - min s s') = s := by omega
  have hs'_eq : min s s' + (s' - min s s') = s' := by omega
  obtain ⟨hlo_s, hhi_s⟩ :=
    bisectInterval_refines A i lo hi hle (min s s') (s - min s s')
  rw [hs_eq] at hlo_s hhi_s
  obtain ⟨hlo_s', hhi_s'⟩ :=
    bisectInterval_refines A i lo hi hle (min s s') (s' - min s s')
  rw [hs'_eq] at hlo_s' hhi_s'
  have hord_s := bisectInterval_ordered A i lo hi hle s
  have hord_s' := bisectInterval_ordered A i lo hi hle s'
  set a := (bisectInterval A i lo hi s).1
  set b := (bisectInterval A i lo hi s).2
  set a' := (bisectInterval A i lo hi s').1
  set b' := (bisectInterval A i lo hi s').2
  have hwidth_m := bisectInterval_width A i lo hi (min s s')
  rw [abs_le]
  constructor <;> linarith

private theorem rat_ceil_mono {a b : ℚ} (h : a ≤ b) :
    a.ceil ≤ b.ceil :=
  Rat.ceil_le_iff.mpr (h.trans Rat.le_ceil)

private theorem rat_ceil_nonneg {a : ℚ} (h : 0 < a) :
    0 ≤ a.ceil := by
  have : (0 : ℚ) ≤ ↑a.ceil :=
    le_trans (le_of_lt h) Rat.le_ceil
  exact_mod_cast this

private theorem le_ceil_toNat {a : ℚ} (h : 0 < a) :
    a ≤ ↑a.ceil.toNat := by
  have h1 : a ≤ ↑a.ceil := Rat.le_ceil
  have h2 := rat_ceil_nonneg h
  have h4 : (↑a.ceil.toNat : ℚ) = ↑a.ceil := by
    exact_mod_cast Int.toNat_of_nonneg h2
  linarith

private theorem nat_le_pow_clog_rat (N : ℕ) :
    (↑N : ℚ) ≤ (2 : ℚ) ^ Nat.clog 2 N := by
  exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) N

theorem log2Ceil_spec (target : ℚ) :
    (2 : ℚ) ^ log2Ceil target ≥ target := by
  unfold log2Ceil
  split
  · rename_i h; simp; linarith
  · rename_i ht; push_neg at ht
    set N := target.ceil.toNat
    have hle := @le_ceil_toNat target (by linarith)
    have hpow := nat_le_pow_clog_rat N
    linarith

theorem log2Ceil_mono : Monotone log2Ceil := by
  intro a b hab
  unfold log2Ceil
  split_ifs with ha hb hb
  · rfl
  · exact Nat.zero_le _
  · push_neg at ha; linarith
  · exact Nat.clog_mono_right 2
      (Int.toNat_le_toNat (rat_ceil_mono hab))

theorem bisectStepsNeeded_mono (width : ℚ) (hw : 0 ≤ width) :
    Monotone (bisectStepsNeeded width) := by
  intro a b hab
  simp only [bisectStepsNeeded]
  apply Nat.add_le_add_right
  apply log2Ceil_mono
  have : (0 : ℚ) ≤ 2 * (↑a + 1) := by positivity
  have : (↑a : ℚ) ≤ ↑b := Nat.cast_le.mpr hab
  nlinarith

theorem bisectStepsNeeded_precision
    (width : ℚ) (hw : 0 ≤ width) (k : ℕ) :
    width / 2 ^ bisectStepsNeeded width k ≤
      1 / (2 * (↑k + 1)) := by
  simp only [bisectStepsNeeded]
  have hlog := log2Ceil_spec (width * (2 * (↑k + 1)))
  have hk_pos : (0 : ℚ) < 2 * (↑k + 1) := by positivity
  rw [pow_succ]
  have hpow_pos : (0 : ℚ) < 2 ^ log2Ceil (width * (2 * (↑k + 1))) :=
    by positivity
  rcases eq_or_lt_of_le hw with rfl | hw_pos
  ·
    simp; positivity
  ·
    rw [div_le_div_iff₀ (by positivity) hk_pos]
    nlinarith

structure RatHermitian (n : ℕ) where
  entries : Matrix (Fin n) (Fin n) ℚ
  sym : ∀ (i j : Fin n), entries i j = entries j i

noncomputable def RatHermitian.toRealMatrix {n : ℕ} (H : RatHermitian n) :
    Matrix (Fin n) (Fin n) ℝ :=
  H.entries.map (fun q => (q : ℝ))

theorem RatHermitian.isHermitian {n : ℕ} (H : RatHermitian n) :
    (Matrix.IsHermitian (H.toRealMatrix.map (fun r => (r : ℂ)))) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, RatHermitian.toRealMatrix]
  show starRingEnd ℂ (Complex.ofReal (Rat.cast (H.entries j i))) =
       Complex.ofReal (Rat.cast (H.entries i j))
  rw [Complex.conj_ofReal]
  congr 1
  exact_mod_cast H.sym j i

noncomputable def RatHermitian.toComplexMatrix {n : ℕ} (H : RatHermitian n) :
    Matrix (Fin n) (Fin n) ℂ :=
  H.toRealMatrix.map (fun r => (r : ℂ))

theorem eigLowerBound_le_eigUpperBound {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℚ) (hn : 0 < n) :
    eigLowerBound A hn ≤ eigUpperBound A hn := by
  simp only [eigLowerBound, eigUpperBound]
  have hne := Finset.univ_nonempty_iff.mpr ⟨(⟨0, hn⟩ : Fin n)⟩
  have hinf := Finset.inf'_le (fun i => A i i - gershRadius A i)
    (Finset.mem_univ (⟨0, hn⟩ : Fin n))
  have hsup := Finset.le_sup' (fun i => A i i + gershRadius A i)
    (Finset.mem_univ (⟨0, hn⟩ : Fin n))
  have hr : 0 ≤ gershRadius A ⟨0, hn⟩ := by
    simp only [gershRadius]
    apply Finset.sum_nonneg
    intro j _
    split_ifs <;> [exact le_refl 0; exact abs_nonneg _]
  linarith

def eigApprox {n : ℕ} (H : RatHermitian n) (hn : 0 < n)
    (i : Fin n) (k : ℕ) : ℚ :=
  let lo := eigLowerBound H.entries hn
  let hi := eigUpperBound H.entries hn
  let width := hi - lo
  let steps := bisectStepsNeeded width k
  bisectNth H.entries i.val lo hi steps

def RatHermitian.computableEigenvalues {n : ℕ} (H : RatHermitian n)
    (hn : 0 < n) : Fin n → ComputableReal :=
  fun i => {
    approx := eigApprox H hn i
    cauchy_rate := by
      intro m k
      set lo := eigLowerBound H.entries hn
      set hi := eigUpperBound H.entries hn
      set width := hi - lo
      set s_m := bisectStepsNeeded width m
      set s_k := bisectStepsNeeded width k
      change |bisectNth H.entries i.val lo hi s_m -
              bisectNth H.entries i.val lo hi s_k| ≤
             1 / (↑(min m k) + 1)
      have hle : lo ≤ hi :=
        eigLowerBound_le_eigUpperBound H.entries hn
      have hwidth_nn : (0 : ℚ) ≤ width := sub_nonneg.mpr hle
      have hdist := bisectNth_dist_le H.entries i.val
        lo hi hle s_m s_k
      have hmono := bisectStepsNeeded_mono width hwidth_nn
      have hmin_steps : bisectStepsNeeded width (min m k) ≤
          min s_m s_k := le_min
        (hmono (Nat.min_le_left m k))
        (hmono (Nat.min_le_right m k))
      have hdiv_le : width / 2 ^ min s_m s_k ≤
          width / 2 ^ bisectStepsNeeded width (min m k) := by
        gcongr; norm_num
      have hprec := bisectStepsNeeded_precision width
        hwidth_nn (min m k)
      have hmin_pos : (0 : ℚ) < ↑(min m k) + 1 := by
        positivity
      have hfinal : (1 : ℚ) / (2 * (↑(min m k) + 1)) ≤
          1 / (↑(min m k) + 1) := by
        rw [div_le_div_iff₀ (by positivity) hmin_pos]
        nlinarith
      linarith
  }

private lemma leadingMinorSeq_diag01_eq :
    leadingMinorSeq
      ((Matrix.diagonal (fun i : Fin 2 => (i.val : ℚ))) - (0 : ℚ) • 1) =
    fun k => if k.val = 0 then (1 : ℚ) else 0 := by
  funext k
  rcases k with ⟨kv, hkv⟩
  interval_cases kv
  · simp [leadingMinorSeq]
  · rw [leadingMinorSeq, dif_neg (by simp)]
    rw [Matrix.det_fin_one]
    simp [Fin.castLE]
  · rw [leadingMinorSeq, dif_neg (by simp)]
    rw [Matrix.det_fin_two]
    simp

example :
    countEigsBelow (Matrix.diagonal (fun i : Fin 2 => (i.val : ℚ))) 0 = 0 := by
  unfold countEigsBelow
  rw [leadingMinorSeq_diag01_eq]
  unfold signChanges
  rw [List.countP_eq_zero]
  intro k hk
  fin_cases k <;> simp

example :
    leadingMinorSeq
      ((Matrix.diagonal (fun i : Fin 2 => (i.val : ℚ))) - (0 : ℚ) • 1)
      ⟨1, by omega⟩ = 0 := by
  simpa using congrFun leadingMinorSeq_diag01_eq ⟨1, by omega⟩

private def sturmCounterexampleMatrix : Matrix (Fin 3) (Fin 3) ℚ :=
  !![-1, 0, -2; 0, -2, 0; -2, 0, 1]

private lemma leadingMinorSeq_sturm_neg_one :
    leadingMinorSeq (sturmCounterexampleMatrix - (-1 : ℚ) • 1) = ![1, 0, 0, 4] := by
  funext k
  rcases k with ⟨kv, hkv⟩
  interval_cases kv
  · simp [leadingMinorSeq]
  · rw [leadingMinorSeq, dif_neg (by simp)]
    rw [Matrix.det_fin_one]; simp [sturmCounterexampleMatrix]
  · rw [leadingMinorSeq, dif_neg (by simp)]
    rw [Matrix.det_fin_two]; simp [sturmCounterexampleMatrix]
  · rw [leadingMinorSeq, dif_neg (by simp)]
    rw [Matrix.det_fin_three]; simp [sturmCounterexampleMatrix]; norm_num

private lemma leadingMinorSeq_sturm_below :
    leadingMinorSeq (sturmCounterexampleMatrix - (-1001/1000 : ℚ) • 1)
      = ![1, 1/1000, -999/1000000, 3994001001/1000000000] := by
  funext k
  rcases k with ⟨kv, hkv⟩
  interval_cases kv
  · simp [leadingMinorSeq]
  · rw [leadingMinorSeq, dif_neg (by simp)]
    rw [Matrix.det_fin_one]; simp [sturmCounterexampleMatrix]; norm_num
  · rw [leadingMinorSeq, dif_neg (by simp)]
    rw [Matrix.det_fin_two]; simp [sturmCounterexampleMatrix]; norm_num
  · rw [leadingMinorSeq, dif_neg (by simp)]
    rw [Matrix.det_fin_three]; simp [sturmCounterexampleMatrix]; norm_num

theorem countEigsBelow_sturm_neg_one :
    countEigsBelow sturmCounterexampleMatrix (-1) = 1 := by
  unfold countEigsBelow
  rw [leadingMinorSeq_sturm_neg_one]
  unfold signChanges
  rw [show (List.finRange 3) = [0, 1, 2] from rfl]
  simp

theorem countEigsBelow_sturm_below :
    countEigsBelow sturmCounterexampleMatrix (-1001/1000) = 2 := by
  unfold countEigsBelow
  rw [leadingMinorSeq_sturm_below]
  unfold signChanges
  rw [show (List.finRange 3) = [0, 1, 2] from rfl]
  simp [List.countP_cons]; norm_num

theorem countEigsBelow_not_monotone :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℚ) (s t : ℚ),
      s < t ∧ countEigsBelow A t < countEigsBelow A s :=
  ⟨sturmCounterexampleMatrix, -1001/1000, -1, by norm_num,
    by rw [countEigsBelow_sturm_neg_one, countEigsBelow_sturm_below]; norm_num⟩

theorem no_eigenvalue_labelling_matches_countEigsBelow :
    ¬ ∃ e : Fin 3 → ℝ, ∀ t : ℚ,
      countEigsBelow sturmCounterexampleMatrix t
        = (Finset.univ.filter (fun i => e i ≤ (t : ℝ))).card := by
  rintro ⟨e, he⟩
  have hle : ((-1001/1000 : ℚ) : ℝ) ≤ ((-1 : ℚ) : ℝ) := by norm_num
  have hsub : (Finset.univ.filter (fun i => e i ≤ ((-1001/1000 : ℚ) : ℝ)))
      ⊆ (Finset.univ.filter (fun i => e i ≤ ((-1 : ℚ) : ℝ))) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact le_trans hi hle
  have hcard := Finset.card_le_card hsub
  rw [← he, ← he, countEigsBelow_sturm_neg_one, countEigsBelow_sturm_below] at hcard
  omega

assert_pure_kernel no_eigenvalue_labelling_matches_countEigsBelow
assert_pure_kernel countEigsBelow_not_monotone
assert_pure_kernel countEigsBelow_sturm_neg_one
assert_pure_kernel countEigsBelow_sturm_below

private def sturmHermitian : RatHermitian 3 := ⟨sturmCounterexampleMatrix, by decide⟩

private lemma leadingMinorSeq_sturm_general (t : ℚ) :
    leadingMinorSeq (sturmCounterexampleMatrix - t • 1) =
      ![1, -1 - t, (1 + t) * (2 + t), -(2 + t) * (t ^ 2 - 5)] := by
  funext k
  rcases k with ⟨kv, hkv⟩
  interval_cases kv
  · simp [leadingMinorSeq]
  · rw [leadingMinorSeq, dif_neg (by simp)]
    rw [Matrix.det_fin_one]
    simp [sturmCounterexampleMatrix, Matrix.submatrix, Fin.castLE]
  · rw [leadingMinorSeq, dif_neg (by simp)]
    rw [Matrix.det_fin_two]
    simp [sturmCounterexampleMatrix, Matrix.submatrix, Fin.castLE]
    ring
  · rw [leadingMinorSeq, dif_neg (by simp)]
    rw [Matrix.det_fin_three]
    simp [sturmCounterexampleMatrix, Matrix.submatrix, Fin.castLE]
    ring

private lemma countEigsBelow_sturm_zero :
    countEigsBelow sturmCounterexampleMatrix 0 = 2 := by
  unfold countEigsBelow; rw [leadingMinorSeq_sturm_general]; unfold signChanges
  rw [show (List.finRange 3) = [0, 1, 2] from rfl]
  simp

private lemma countEigsBelow_sturm_neg_two :
    countEigsBelow sturmCounterexampleMatrix (-2) = 0 := by
  unfold countEigsBelow; rw [leadingMinorSeq_sturm_general]; unfold signChanges
  rw [show (List.finRange 3) = [0, 1, 2] from rfl]
  simp

private lemma countEigsBelow_sturm_open (t : ℚ) (h1 : -1 < t) (h2 : t < 0) :
    countEigsBelow sturmCounterexampleMatrix t = 2 := by
  unfold countEigsBelow; rw [leadingMinorSeq_sturm_general]; unfold signChanges
  rw [show (List.finRange 3) = [0, 1, 2] from rfl]
  have hp1 : 0 < (1 + t) * (2 + t) := mul_pos (by linarith) (by linarith)
  have hp2 : 0 < (-t + -2) * (t ^ 2 - 5) := mul_pos_of_neg_of_neg (by linarith) (by nlinarith)
  have hp2' : 0 < -(2 + t) * (t ^ 2 - 5) := mul_pos_of_neg_of_neg (by linarith) (by nlinarith)
  have hP : 0 < (1 + t) * (2 + t) * ((-t + -2) * (t ^ 2 - 5)) := mul_pos hp1 hp2
  have hb : (-1 - t) * ((1 + t) * (2 + t)) < 0 := mul_neg_of_neg_of_pos (by linarith) hp1
  have hb0 : (1 + t) * (2 + t) ≠ 0 := ne_of_gt hp1
  simp [List.countP_cons, hb0, hb]
  split_ifs <;> first | omega | (exfalso; linarith)

private lemma bisectInterval_sturm_tail (s : ℕ) : ∀ hi : ℚ, -1 < hi → hi ≤ 0 →
    bisectInterval sturmCounterexampleMatrix 1 (-1) hi s = (-1, -1 + (hi + 1) / 2 ^ s) := by
  induction s with
  | zero => intro hi _ _; simp [bisectInterval]
  | succ s ih =>
    intro hi h1 h2
    simp only [bisectInterval]
    have hmid1 : -1 < (-1 + hi) / 2 := by linarith
    have hmid2 : (-1 + hi) / 2 < 0 := by linarith
    rw [countEigsBelow_sturm_open _ hmid1 hmid2]
    simp only [show ¬ (2 ≤ 1) from by omega, if_false]
    rw [ih _ hmid1 hmid2.le]
    congr 1
    rw [pow_succ]; field_simp; ring

private lemma bisectInterval_sturm_head (s : ℕ) :
    bisectInterval sturmCounterexampleMatrix 1 (-4) 4 (s + 3) = (-1, -1 + 1 / 2 ^ s) := by
  simp only [bisectInterval]
  rw [show ((-4 : ℚ) + 4) / 2 = 0 from by norm_num, countEigsBelow_sturm_zero]
  simp only [show ¬ (2 ≤ 1) from by omega, if_false]
  rw [show ((-4 : ℚ) + 0) / 2 = -2 from by norm_num, countEigsBelow_sturm_neg_two]
  simp only [show (0 ≤ 1) from by omega, if_true]
  rw [show ((-2 : ℚ) + 0) / 2 = -1 from by norm_num, countEigsBelow_sturm_neg_one]
  simp only [le_refl, if_true]
  rw [bisectInterval_sturm_tail s 0 (by norm_num) le_rfl]
  norm_num

private lemma eigLowerBound_sturm : eigLowerBound sturmCounterexampleMatrix (by omega) = -4 := by
  decide +kernel

private lemma eigUpperBound_sturm : eigUpperBound sturmCounterexampleMatrix (by omega) = 4 := by
  decide +kernel

private lemma eigApprox_sturm_one (k : ℕ) :
    |eigApprox sturmHermitian (by omega) ⟨1, by omega⟩ k - (-1)| ≤ 1 / (2 * ((k : ℚ) + 1)) := by
  unfold eigApprox
  simp only
  change |bisectNth sturmCounterexampleMatrix 1
      (eigLowerBound sturmCounterexampleMatrix _) (eigUpperBound sturmCounterexampleMatrix _)
      (bisectStepsNeeded (eigUpperBound sturmCounterexampleMatrix _
        - eigLowerBound sturmCounterexampleMatrix _) k) - (-1)| ≤ _
  rw [eigLowerBound_sturm, eigUpperBound_sturm]
  have hprec := bisectStepsNeeded_precision (4 - (-4)) (by norm_num) k
  generalize hst : bisectStepsNeeded (4 - (-4)) k = st at hprec ⊢
  have hst3 : 3 ≤ st := by
    by_contra hlt
    push Not at hlt
    have h2 : (2 : ℚ) ^ st ≤ 4 := by
      interval_cases st <;> norm_num
    have hk : (1 : ℚ) / (2 * ((k : ℚ) + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (0 : ℚ) ≤ k := by positivity
      nlinarith
    have hpos : (0 : ℚ) < 2 ^ st := by positivity
    have : (4 - (-4) : ℚ) / 2 ^ st ≥ 2 := by
      rw [ge_iff_le, le_div_iff₀ hpos]; linarith
    linarith
  obtain ⟨s, rfl⟩ : ∃ s, st = s + 3 := ⟨st - 3, by omega⟩
  rw [bisectNth_eq_midpoint, bisectInterval_sturm_head s]
  simp only
  have hpow : (0 : ℚ) < 2 ^ s := by positivity
  have hprec' : (8 : ℚ) / 2 ^ (s + 3) ≤ 1 / (2 * ((k : ℚ) + 1)) := by
    have : (4 - (-4) : ℚ) = 8 := by norm_num
    rw [this] at hprec; exact hprec
  have heq : (-1 + (-1 + 1 / 2 ^ s)) / 2 - (-1 : ℚ) = 8 / 2 ^ (s + 3) / 2 := by
    rw [pow_add]; field_simp; ring
  rw [heq, abs_of_nonneg (by positivity)]
  have h8 : (0 : ℚ) ≤ 8 / 2 ^ (s + 3) := by positivity
  linarith

private lemma computableEigenvalues_sturm_one :
    (sturmHermitian.computableEigenvalues (by omega) ⟨1, by omega⟩).toReal = -1 := by
  set x := sturmHermitian.computableEigenvalues (by omega) ⟨1, by omega⟩ with hx
  have hb : ∀ k : ℕ, |x.toReal - (-1)| ≤ 3 / (2 * ((k : ℝ) + 1)) := by
    intro k
    have h1 := x.error_bound k
    have h2 : |(x.approx k : ℝ) - (-1)| ≤ 1 / (2 * ((k : ℝ) + 1)) := by
      have := eigApprox_sturm_one k
      have hcast : ((|eigApprox sturmHermitian (by omega) ⟨1, by omega⟩ k - (-1)| : ℚ) : ℝ)
          ≤ ((1 / (2 * ((k : ℚ) + 1)) : ℚ) : ℝ) := by exact_mod_cast this
      push_cast at hcast
      exact hcast
    calc |x.toReal - (-1)| = |(x.toReal - (x.approx k : ℝ)) + ((x.approx k : ℝ) - (-1))| := by
          ring_nf
      _ ≤ |x.toReal - (x.approx k : ℝ)| + |(x.approx k : ℝ) - (-1)| := abs_add_le _ _
      _ ≤ 1 / ((k : ℝ) + 1) + 1 / (2 * ((k : ℝ) + 1)) := add_le_add h1 h2
      _ = 3 / (2 * ((k : ℝ) + 1)) := by field_simp; ring
  by_contra hne
  have hpos : 0 < |x.toReal - (-1)| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / (2 * |x.toReal - (-1)|))
  have := hb N
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have : 3 / (2 * ((N : ℝ) + 1)) < |x.toReal - (-1)| := by
    rw [div_lt_iff₀ (by positivity)]
    have : 3 / (2 * |x.toReal - (-1)|) < (N : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ (by positivity)] at this
    linarith
  linarith

private lemma mem_spectrum_sturm_iff (l : ℝ) :
    l ∈ spectrum ℝ sturmHermitian.toRealMatrix ↔ (l + 2) * (l ^ 2 - 5) = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  rw [Matrix.algebraMap_eq_diagonal, Matrix.det_fin_three]
  simp [RatHermitian.toRealMatrix, sturmHermitian, sturmCounterexampleMatrix, Matrix.diagonal]
  constructor
  · intro h
    have h' : (l + 2) * (l ^ 2 - 5) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
  · intro h
    have h' : (l + 2) * (l ^ 2 - 5) = 0 := by rcases h with h1 | h1 <;> simp [h1]
    linear_combination h'

private lemma neg_one_notMem_spectrum_sturm :
    (-1 : ℝ) ∉ spectrum ℝ sturmHermitian.toRealMatrix := by
  rw [mem_spectrum_sturm_iff]
  norm_num

private noncomputable def sturmSpectrumSorted : Fin 3 → ℝ :=
  ![-Real.sqrt 5, -2, Real.sqrt 5]

private lemma two_lt_sqrt_five : (2 : ℝ) < Real.sqrt 5 := by
  rw [show (2 : ℝ) = Real.sqrt 4 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sturmSpectrumSorted_mem :
    ∀ j, sturmSpectrumSorted j ∈ spectrum ℝ sturmHermitian.toRealMatrix := by
  intro j
  rw [mem_spectrum_sturm_iff]
  fin_cases j <;> simp [sturmSpectrumSorted]

private lemma sturmSpectrumSorted_monotone : Monotone sturmSpectrumSorted := by
  have h := two_lt_sqrt_five
  rw [Fin.monotone_iff_le_succ]
  intro i
  fin_cases i <;> simp [sturmSpectrumSorted] <;> linarith

private lemma sturmSpectrumSorted_count :
    ∀ j : Fin 3, Finset.card
      (Finset.univ.filter (fun k => sturmSpectrumSorted k ≤ sturmSpectrumSorted j)) = j.val + 1 := by
  have h := two_lt_sqrt_five
  have h1 : ¬ (-2 : ℝ) ≤ -Real.sqrt 5 := by push Not; linarith
  have h2 : ¬ Real.sqrt 5 ≤ -Real.sqrt 5 := by push Not; linarith
  have h3 : ¬ Real.sqrt 5 ≤ -2 := by push Not; linarith
  have h4 : -Real.sqrt 5 ≤ -2 := by linarith
  have h5 : -Real.sqrt 5 ≤ Real.sqrt 5 := by linarith
  have h6 : (-2 : ℝ) ≤ Real.sqrt 5 := by linarith
  intro j
  rw [Finset.card_filter, Fin.sum_univ_three]
  fin_cases j <;> simp [sturmSpectrumSorted, h1, h2, h3, h4, h5, h6]

theorem bisectLimit_is_eigenvalue_hypothesis_yields_false
    (h : ∀ {n : ℕ} (H : RatHermitian n) (hn : 0 < n) (i : Fin n),
      (H.computableEigenvalues hn i).toReal ∈ spectrum ℝ (H.toRealMatrix)) :
    False :=
  neg_one_notMem_spectrum_sturm
    (computableEigenvalues_sturm_one ▸ h sturmHermitian (by omega) ⟨1, by omega⟩)

theorem bisectNth_converges_to_ith_hypothesis_yields_false
    (h : ∀ {n : ℕ} (H : RatHermitian n) (hn : 0 < n) (i : Fin n)
      (eigenvalues_sorted : Fin n → ℝ),
      Monotone eigenvalues_sorted →
      (∀ j, eigenvalues_sorted j ∈ spectrum ℝ (H.toRealMatrix)) →
      (∀ j, Finset.card
        (Finset.univ.filter (fun k => eigenvalues_sorted k ≤
            eigenvalues_sorted j)) = j.val + 1) →
      (H.computableEigenvalues hn i).toReal = eigenvalues_sorted i) :
    False := by
  have hh := h sturmHermitian (by omega) ⟨1, by omega⟩ sturmSpectrumSorted
    sturmSpectrumSorted_monotone sturmSpectrumSorted_mem sturmSpectrumSorted_count
  rw [computableEigenvalues_sturm_one] at hh
  simp [sturmSpectrumSorted] at hh

assert_pure_kernel bisectLimit_is_eigenvalue_hypothesis_yields_false
assert_pure_kernel bisectNth_converges_to_ith_hypothesis_yields_false
assert_pure_kernel computableEigenvalues_sturm_one
assert_pure_kernel neg_one_notMem_spectrum_sturm
assert_pure_kernel sturmSpectrumSorted_mem
assert_pure_kernel sturmSpectrumSorted_count

def IsUnreducedTridiagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  (∀ i j : Fin n, i.val + 1 < j.val ∨ j.val + 1 < i.val → A i j = 0) ∧
  (∀ i : Fin n, ∀ h : i.val + 1 < n, A i ⟨i.val + 1, h⟩ ≠ 0)

instance {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    Decidable (IsUnreducedTridiagonal A) := by
  unfold IsUnreducedTridiagonal; infer_instance

theorem sturmCounterexample_not_unreducedTridiagonal :
    ¬ IsUnreducedTridiagonal sturmCounterexampleMatrix := by
  decide

def pathTridiag3 : Matrix (Fin 3) (Fin 3) ℚ := !![0, 1, 0; 1, 0, 1; 0, 1, 0]

theorem pathTridiag3_isUnreducedTridiagonal :
    IsUnreducedTridiagonal pathTridiag3 := by
  decide

theorem hminors_forall_threshold_unsatisfiable
    {n : ℕ} (hn : 0 < n) (H : RatHermitian n) :
    ¬ (∀ t : ℚ, ∀ k : Fin (n + 1), k.val ≠ 0 →
        leadingMinorSeq (H.entries - t • 1) k ≠ 0) := by
  intro h
  refine h (H.entries ⟨0, hn⟩ ⟨0, hn⟩) ⟨1, by omega⟩ (by simp) ?_
  rw [leadingMinorSeq, dif_neg (by simp)]
  rw [Matrix.det_fin_one]
  simp [Fin.castLE]

assert_pure_kernel sturmCounterexample_not_unreducedTridiagonal
assert_pure_kernel pathTridiag3_isUnreducedTridiagonal
assert_pure_kernel hminors_forall_threshold_unsatisfiable

theorem gershRadius_cast {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (k : Fin n) :
    ((gershRadius A k : ℚ) : ℝ) =
      ∑ j ∈ Finset.univ.erase k, ‖(A.map (fun q : ℚ => (q : ℝ))) k j‖ := by
  unfold gershRadius
  rw [← Finset.filter_ne' Finset.univ k, Finset.sum_filter, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : k = j
  · subst h; simp
  · rw [if_neg h, if_pos (Ne.symm h)]
    simp only [Matrix.map_apply, Real.norm_eq_abs, Rat.cast_abs]

theorem spectrum_mem_gershgorin_bracket {n : ℕ} (H : RatHermitian n) (hn : 0 < n)
    (μ : ℝ) (hμ : μ ∈ spectrum ℝ H.toRealMatrix) :
    (eigLowerBound H.entries hn : ℝ) < μ ∧ μ < (eigUpperBound H.entries hn : ℝ) := by
  have hev : Module.End.HasEigenvalue (Matrix.toLin' H.toRealMatrix) μ := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin']
    exact hμ
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hev
  rw [Metric.mem_closedBall, Real.dist_eq] at hk
  have hrad : ∑ j ∈ Finset.univ.erase k, ‖H.toRealMatrix k j‖ =
      (gershRadius H.entries k : ℝ) := (gershRadius_cast H.entries k).symm
  have hdiag : H.toRealMatrix k k = (H.entries k k : ℝ) := rfl
  rw [hrad, hdiag] at hk
  have hlo : eigLowerBound H.entries hn ≤ H.entries k k - gershRadius H.entries k - 1 := by
    unfold eigLowerBound
    have := Finset.inf'_le (fun i => H.entries i i - gershRadius H.entries i)
      (Finset.mem_univ k)
    linarith
  have hhi : H.entries k k + gershRadius H.entries k + 1 ≤ eigUpperBound H.entries hn := by
    unfold eigUpperBound
    have := Finset.le_sup' (fun i => H.entries i i + gershRadius H.entries i)
      (Finset.mem_univ k)
    linarith
  have hlo' : (eigLowerBound H.entries hn : ℝ) ≤
      (H.entries k k : ℝ) - (gershRadius H.entries k : ℝ) - 1 := by exact_mod_cast hlo
  have hhi' : (H.entries k k : ℝ) + (gershRadius H.entries k : ℝ) + 1 ≤
      (eigUpperBound H.entries hn : ℝ) := by exact_mod_cast hhi
  rw [abs_le] at hk
  constructor <;> linarith [hk.1, hk.2]

theorem RatHermitian.mem_spectrum_toComplexMatrix_iff {n : ℕ} (H : RatHermitian n) (μ : ℝ) :
    μ ∈ spectrum ℝ H.toComplexMatrix ↔ μ ∈ spectrum ℝ H.toRealMatrix := by
  have hC : H.toComplexMatrix = H.toRealMatrix.map (Complex.ofRealHom : ℝ →+* ℂ) := by
    ext i j; simp [RatHermitian.toComplexMatrix]
  rw [hC, ← spectrum.algebraMap_mem_iff ℂ, Matrix.mem_spectrum_iff_isRoot_charpoly,
    Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map,
    Polynomial.IsRoot.def, Polynomial.IsRoot.def, Polynomial.eval_map,
    show (algebraMap ℝ ℂ μ) = Complex.ofRealHom μ from rfl, Polynomial.eval₂_hom]
  exact map_eq_zero_iff Complex.ofRealHom Complex.ofReal_injective

theorem bisectInterval_count_invariant {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (i : ℕ)
    (lo hi : ℚ) (hlo : countEigsBelow A lo ≤ i) (hhi : i < countEigsBelow A hi) (s : ℕ) :
    countEigsBelow A (bisectInterval A i lo hi s).1 ≤ i ∧
      i < countEigsBelow A (bisectInterval A i lo hi s).2 := by
  induction s generalizing lo hi with
  | zero => exact ⟨hlo, hhi⟩
  | succ s ih =>
    simp only [bisectInterval]
    split_ifs with h
    · exact ih _ _ h hhi
    · exact ih _ _ hlo (Nat.lt_of_not_le h)

def IsSturmCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (e : Fin n → ℝ) : Prop :=
  ∀ t : ℚ, countEigsBelow A t = (Finset.univ.filter (fun j => e j < (t : ℝ))).card

theorem countEigsBelow_mono_of_sturm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (e : Fin n → ℝ)
    (h : IsSturmCount A e) : Monotone (countEigsBelow A) := by
  intro s t hst
  rw [h s, h t]
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact lt_of_lt_of_le hj (by exact_mod_cast hst)

theorem countEigsBelow_le_of_sturm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (e : Fin n → ℝ)
    (h : IsSturmCount A e) (t : ℚ) : countEigsBelow A t ≤ n := by
  rw [h t]
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem le_of_card_filter_lt_le {n : ℕ} (e : Fin n → ℝ) (he : Monotone e) (i : Fin n) (t : ℝ)
    (h : (Finset.univ.filter (fun j => e j < t)).card ≤ i.val) : t ≤ e i := by
  by_contra hlt
  push Not at hlt
  have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun j => e j < t) := by
    intro j hj
    rw [Finset.mem_Iic] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact lt_of_le_of_lt (he hj) hlt
  have := Finset.card_le_card hsub
  rw [Fin.card_Iic] at this
  omega

theorem lt_of_lt_card_filter_lt {n : ℕ} (e : Fin n → ℝ) (he : Monotone e) (i : Fin n) (t : ℝ)
    (h : i.val < (Finset.univ.filter (fun j => e j < t)).card) : e i < t := by
  by_contra hge
  push Not at hge
  have hsub : Finset.univ.filter (fun j => e j < t) ⊆ Finset.Iio i := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [Finset.mem_Iio]
    by_contra hij
    push Not at hij
    exact absurd (lt_of_le_of_lt (he hij) hj) (not_lt.mpr hge)
  have := Finset.card_le_card hsub
  rw [Fin.card_Iio] at this
  omega

theorem ComputableReal.toReal_eq_of_approx_near (x : ComputableReal) (L C : ℝ)
    (h : ∀ k : ℕ, |(x.approx k : ℝ) - L| ≤ C / ((k : ℝ) + 1)) : x.toReal = L := by
  have hb : ∀ k : ℕ, |x.toReal - L| ≤ (1 + C) / ((k : ℝ) + 1) := by
    intro k
    have h1 := x.error_bound k
    have h2 := h k
    calc |x.toReal - L|
        = |(x.toReal - (x.approx k : ℝ)) + ((x.approx k : ℝ) - L)| := by ring_nf
      _ ≤ |x.toReal - (x.approx k : ℝ)| + |(x.approx k : ℝ) - L| := abs_add_le _ _
      _ ≤ 1 / ((k : ℝ) + 1) + C / ((k : ℝ) + 1) := add_le_add h1 h2
      _ = (1 + C) / ((k : ℝ) + 1) := by ring
  by_contra hne
  have hpos : 0 < |x.toReal - L| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 + C) / |x.toReal - L|)
  have hbN := hb N
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hlt : (1 + C) / ((N : ℝ) + 1) < |x.toReal - L| := by
    rw [div_lt_iff₀ hpos] at hN
    rw [div_lt_iff₀ hN1]
    nlinarith
  linarith

theorem countEigsBelow_eigLowerBound_of_sturm {n : ℕ} (H : RatHermitian n) (hn : 0 < n)
    (e : Fin n → ℝ) (hspec : ∀ j, e j ∈ spectrum ℝ H.toRealMatrix)
    (hsturm : IsSturmCount H.entries e) :
    countEigsBelow H.entries (eigLowerBound H.entries hn) = 0 := by
  rw [hsturm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  exact not_lt.mpr (spectrum_mem_gershgorin_bracket H hn (e j) (hspec j)).1.le

theorem countEigsBelow_eigUpperBound_of_sturm {n : ℕ} (H : RatHermitian n) (hn : 0 < n)
    (e : Fin n → ℝ) (hspec : ∀ j, e j ∈ spectrum ℝ H.toRealMatrix)
    (hsturm : IsSturmCount H.entries e) :
    countEigsBelow H.entries (eigUpperBound H.entries hn) = n := by
  rw [hsturm]
  have : Finset.univ.filter (fun j => e j < (eigUpperBound H.entries hn : ℝ)) =
      Finset.univ := by
    rw [Finset.filter_eq_self]
    intro j _
    exact (spectrum_mem_gershgorin_bracket H hn (e j) (hspec j)).2
  rw [this, Finset.card_univ, Fintype.card_fin]

theorem eigApprox_eq {n : ℕ} (H : RatHermitian n) (hn : 0 < n) (i : Fin n) (k : ℕ) :
    eigApprox H hn i k =
      bisectNth H.entries i.val (eigLowerBound H.entries hn) (eigUpperBound H.entries hn)
        (bisectStepsNeeded (eigUpperBound H.entries hn - eigLowerBound H.entries hn) k) := rfl

theorem computableEigenvalues_approx {n : ℕ} (H : RatHermitian n) (hn : 0 < n) (i : Fin n)
    (k : ℕ) : (H.computableEigenvalues hn i).approx k = eigApprox H hn i k := rfl

theorem bisectInterval_sandwich_of_sturm {n : ℕ} (H : RatHermitian n) (hn : 0 < n)
    (i : Fin n) (e : Fin n → ℝ) (he : Monotone e)
    (hspec : ∀ j, e j ∈ spectrum ℝ H.toRealMatrix) (hsturm : IsSturmCount H.entries e)
    (s : ℕ) :
    ((bisectInterval H.entries i.val (eigLowerBound H.entries hn)
        (eigUpperBound H.entries hn) s).1 : ℝ) ≤ e i ∧
      e i < ((bisectInterval H.entries i.val (eigLowerBound H.entries hn)
        (eigUpperBound H.entries hn) s).2 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := bisectInterval_count_invariant H.entries i.val
    (eigLowerBound H.entries hn) (eigUpperBound H.entries hn)
    (by rw [countEigsBelow_eigLowerBound_of_sturm H hn e hspec hsturm]; exact Nat.zero_le _)
    (by rw [countEigsBelow_eigUpperBound_of_sturm H hn e hspec hsturm]; exact i.isLt) s
  rw [hsturm] at hlo hhi
  exact ⟨le_of_card_filter_lt_le e he i _ hlo, lt_of_lt_card_filter_lt e he i _ hhi⟩

theorem eigApprox_near_of_sturm {n : ℕ} (H : RatHermitian n) (hn : 0 < n)
    (i : Fin n) (e : Fin n → ℝ) (he : Monotone e)
    (hspec : ∀ j, e j ∈ spectrum ℝ H.toRealMatrix) (hsturm : IsSturmCount H.entries e)
    (k : ℕ) :
    |(eigApprox H hn i k : ℝ) - e i| ≤ (1 / 2) / ((k : ℝ) + 1) := by
  rw [eigApprox_eq]
  set lo := eigLowerBound H.entries hn
  set hi := eigUpperBound H.entries hn
  set st := bisectStepsNeeded (hi - lo) k
  have hle : lo ≤ hi := eigLowerBound_le_eigUpperBound H.entries hn
  obtain ⟨hlo_s, hhi_s⟩ := bisectInterval_sandwich_of_sturm H hn i e he hspec hsturm st
  have hmid := bisectNth_in_bisectInterval H.entries i.val lo hi hle st
  have hw := bisectInterval_width H.entries i.val lo hi st
  have hprec := bisectStepsNeeded_precision (hi - lo) (sub_nonneg.mpr hle) k
  have hmid1 : ((bisectInterval H.entries i.val lo hi st).1 : ℝ) ≤
      (bisectNth H.entries i.val lo hi st : ℝ) := by exact_mod_cast hmid.1
  have hmid2 : ((bisectNth H.entries i.val lo hi st : ℚ) : ℝ) ≤
      ((bisectInterval H.entries i.val lo hi st).2 : ℝ) := by exact_mod_cast hmid.2
  have hwidth : ((bisectInterval H.entries i.val lo hi st).2 : ℝ) -
      ((bisectInterval H.entries i.val lo hi st).1 : ℝ) ≤ 1 / (2 * ((k : ℝ) + 1)) := by
    have : (bisectInterval H.entries i.val lo hi st).2 -
        (bisectInterval H.entries i.val lo hi st).1 ≤ 1 / (2 * ((k : ℚ) + 1)) := by
      rw [hw]; exact hprec
    have h' := (Rat.cast_le (K := ℝ)).mpr this
    push_cast at h'
    exact h'
  have hid : (1 / 2 : ℝ) / ((k : ℝ) + 1) = 1 / (2 * ((k : ℝ) + 1)) := div_div 1 2 _
  rw [abs_le]
  constructor <;> linarith

theorem bisectNth_converges_to_ith_of_sturm_enum {n : ℕ} (H : RatHermitian n)
    (hn : 0 < n) (i : Fin n)
    (eigenvalues_sorted : Fin n → ℝ)
    (hsorted : Monotone eigenvalues_sorted)
    (hspec : ∀ j, eigenvalues_sorted j ∈ spectrum ℝ (H.toRealMatrix))
    (_hcount : ∀ j, Finset.card
      (Finset.univ.filter (fun k => eigenvalues_sorted k ≤
          eigenvalues_sorted j)) = j.val + 1)
    (hsturm : IsSturmCount H.entries eigenvalues_sorted) :
    (H.computableEigenvalues hn i).toReal = eigenvalues_sorted i := by
  apply ComputableReal.toReal_eq_of_approx_near _ _ (1 / 2)
  intro k
  rw [computableEigenvalues_approx]
  exact eigApprox_near_of_sturm H hn i eigenvalues_sorted hsorted hspec hsturm k

theorem bisectLimit_mem_spectrum_of_sturm_enum {n : ℕ} (H : RatHermitian n) (hn : 0 < n)
    (i : Fin n) (e : Fin n → ℝ)
    (hspec : ∀ j, e j ∈ spectrum ℝ H.toRealMatrix) (hsturm : IsSturmCount H.entries e) :
    (H.computableEigenvalues hn i).toReal ∈ spectrum ℝ H.toRealMatrix := by
  set L := (H.computableEigenvalues hn i).toReal with hL
  have hnear : ∀ k : ℕ, ∃ j, |e j - L| ≤ (3 / 2) * (1 / ((k : ℝ) + 1)) := by
    intro k
    set lo := eigLowerBound H.entries hn
    set hi := eigUpperBound H.entries hn
    set st := bisectStepsNeeded (hi - lo) k
    have hle : lo ≤ hi := eigLowerBound_le_eigUpperBound H.entries hn
    obtain ⟨hlo_s, hhi_s⟩ := bisectInterval_count_invariant H.entries i.val lo hi
      (by rw [countEigsBelow_eigLowerBound_of_sturm H hn e hspec hsturm]; exact Nat.zero_le _)
      (by rw [countEigsBelow_eigUpperBound_of_sturm H hn e hspec hsturm]; exact i.isLt) st
    rw [hsturm] at hlo_s hhi_s
    obtain ⟨j, hj2, hj1⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hlo_s hhi_s)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj2 hj1
    refine ⟨j, ?_⟩
    have hmid := bisectNth_in_bisectInterval H.entries i.val lo hi hle st
    have hw := bisectInterval_width H.entries i.val lo hi st
    have hprec := bisectStepsNeeded_precision (hi - lo) (sub_nonneg.mpr hle) k
    have herr := (H.computableEigenvalues hn i).error_bound k
    rw [computableEigenvalues_approx, eigApprox_eq] at herr
    have hmid1 : ((bisectInterval H.entries i.val lo hi st).1 : ℝ) ≤
        (bisectNth H.entries i.val lo hi st : ℝ) := by exact_mod_cast hmid.1
    have hmid2 : ((bisectNth H.entries i.val lo hi st : ℚ) : ℝ) ≤
        ((bisectInterval H.entries i.val lo hi st).2 : ℝ) := by exact_mod_cast hmid.2
    have hwidth : ((bisectInterval H.entries i.val lo hi st).2 : ℝ) -
        ((bisectInterval H.entries i.val lo hi st).1 : ℝ) ≤ 1 / (2 * ((k : ℝ) + 1)) := by
      have : (bisectInterval H.entries i.val lo hi st).2 -
          (bisectInterval H.entries i.val lo hi st).1 ≤ 1 / (2 * ((k : ℚ) + 1)) := by
        rw [hw]; exact hprec
      have h' := (Rat.cast_le (K := ℝ)).mpr this
      push_cast at h'
      exact h'
    have hid : (1 / 2 : ℝ) * (1 / ((k : ℝ) + 1)) = 1 / (2 * ((k : ℝ) + 1)) :=
      one_div_mul_one_div 2 _
    rw [abs_le] at herr ⊢
    constructor <;> linarith [herr.1, herr.2]
  by_contra hL_notin
  have hne : ∀ j, e j ≠ L := fun j h => hL_notin (h ▸ hspec j)
  have hne' : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  set δ := Finset.univ.inf' hne' (fun j => |e j - L|) with hδ
  have hδpos : 0 < δ := by
    rw [hδ, Finset.lt_inf'_iff]
    intro j _
    exact abs_pos.mpr (sub_ne_zero.mpr (hne j))
  obtain ⟨N, hN⟩ := exists_nat_gt ((3 / 2) / δ)
  obtain ⟨j, hj⟩ := hnear N
  have hδle : δ ≤ |e j - L| := Finset.inf'_le (fun j => |e j - L|) (Finset.mem_univ j)
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hlt : (3 / 2) * (1 / ((N : ℝ) + 1)) < δ := by
    rw [div_lt_iff₀ hδpos] at hN
    rw [mul_one_div, div_lt_iff₀ hN1]
    nlinarith
  linarith

theorem bisectLimit_is_eigenvalue_of_sturm {n : ℕ} (H : RatHermitian n) (hn : 0 < n)
    (i : Fin n) (hsturm : IsSturmCount H.entries H.isHermitian.eigenvalues) :
    (H.computableEigenvalues hn i).toReal ∈ spectrum ℝ H.toRealMatrix :=
  bisectLimit_mem_spectrum_of_sturm_enum H hn i H.isHermitian.eigenvalues
    (fun j => (H.mem_spectrum_toComplexMatrix_iff _).mp
      (H.isHermitian.eigenvalues_mem_spectrum_real j))
    hsturm

theorem RatHermitian.range_eigenvalues_eq_spectrum {n : ℕ} (H : RatHermitian n) :
    Set.range H.isHermitian.eigenvalues = spectrum ℝ H.toRealMatrix := by
  rw [← H.isHermitian.spectrum_real_eq_range_eigenvalues]
  ext μ
  exact H.mem_spectrum_toComplexMatrix_iff μ

theorem injective_of_card_filter_le {n : ℕ} (e : Fin n → ℝ)
    (hcount : ∀ j, Finset.card
      (Finset.univ.filter (fun k => e k ≤ e j)) = j.val + 1) :
    Function.Injective e := by
  intro a b hab
  have ha := hcount a
  have hb := hcount b
  rw [hab] at ha
  exact Fin.ext (by omega)

theorem card_filter_lt_eq_eigenvalues {n : ℕ} (H : RatHermitian n) (e : Fin n → ℝ)
    (hspec : ∀ j, e j ∈ spectrum ℝ H.toRealMatrix) (hinj : Function.Injective e) (t : ℝ) :
    (Finset.univ.filter (fun j => e j < t)).card =
      (Finset.univ.filter (fun j => H.isHermitian.eigenvalues j < t)).card := by
  set ev := H.isHermitian.eigenvalues with hev
  have hsub : Finset.univ.image e ⊆ Finset.univ.image ev := by
    intro x hx
    rw [Finset.mem_image] at hx ⊢
    obtain ⟨j, _, rfl⟩ := hx
    have : e j ∈ Set.range ev := by rw [H.range_eigenvalues_eq_spectrum]; exact hspec j
    obtain ⟨k, hk⟩ := this
    exact ⟨k, Finset.mem_univ k, hk⟩
  have hcard_e : (Finset.univ.image e).card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hcard_ev : (Finset.univ.image ev).card ≤ n := by
    calc (Finset.univ.image ev).card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_image_le
      _ = n := by rw [Finset.card_univ, Fintype.card_fin]
  have himg : Finset.univ.image e = Finset.univ.image ev :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard_e]; exact hcard_ev)
  have hev_inj : Function.Injective ev := by
    have h1 : (Finset.univ.image ev).card = (Finset.univ : Finset (Fin n)).card := by
      rw [← himg, hcard_e, Finset.card_univ, Fintype.card_fin]
    have h2 := Finset.card_image_iff.mp h1
    rw [Finset.coe_univ] at h2
    exact Set.injOn_univ.mp h2
  calc (Finset.univ.filter (fun j => e j < t)).card
      = ((Finset.univ.filter (fun j => e j < t)).image e).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ = ((Finset.univ.image e).filter (fun x => x < t)).card := by
        rw [Finset.filter_image]
    _ = ((Finset.univ.image ev).filter (fun x => x < t)).card := by rw [himg]
    _ = ((Finset.univ.filter (fun j => ev j < t)).image ev).card := by
        rw [Finset.filter_image]
    _ = (Finset.univ.filter (fun j => ev j < t)).card :=
        Finset.card_image_of_injective _ hev_inj

theorem isSturmCount_of_eigenvalues {n : ℕ} (H : RatHermitian n) (e : Fin n → ℝ)
    (hspec : ∀ j, e j ∈ spectrum ℝ H.toRealMatrix)
    (hcount : ∀ j, Finset.card
      (Finset.univ.filter (fun k => e k ≤ e j)) = j.val + 1)
    (hsturm : IsSturmCount H.entries H.isHermitian.eigenvalues) :
    IsSturmCount H.entries e := by
  intro t
  rw [hsturm t]
  exact (card_filter_lt_eq_eigenvalues H e hspec (injective_of_card_filter_le e hcount) t).symm

theorem bisectNth_converges_to_ith_of_sturm {n : ℕ} (H : RatHermitian n)
    (hn : 0 < n) (i : Fin n)
    (eigenvalues_sorted : Fin n → ℝ)
    (hsorted : Monotone eigenvalues_sorted)
    (hspec : ∀ j, eigenvalues_sorted j ∈ spectrum ℝ (H.toRealMatrix))
    (hcount : ∀ j, Finset.card
      (Finset.univ.filter (fun k => eigenvalues_sorted k ≤
          eigenvalues_sorted j)) = j.val + 1)
    (hsturm : IsSturmCount H.entries H.isHermitian.eigenvalues) :
    (H.computableEigenvalues hn i).toReal = eigenvalues_sorted i :=
  bisectNth_converges_to_ith_of_sturm_enum H hn i eigenvalues_sorted hsorted hspec hcount
    (isSturmCount_of_eigenvalues H eigenvalues_sorted hspec hcount hsturm)

assert_pure_kernel spectrum_mem_gershgorin_bracket
assert_pure_kernel RatHermitian.mem_spectrum_toComplexMatrix_iff
assert_pure_kernel bisectInterval_count_invariant
assert_pure_kernel countEigsBelow_mono_of_sturm
assert_pure_kernel ComputableReal.toReal_eq_of_approx_near
assert_pure_kernel bisectLimit_mem_spectrum_of_sturm_enum
assert_pure_kernel bisectLimit_is_eigenvalue_of_sturm
assert_pure_kernel bisectNth_converges_to_ith_of_sturm_enum
assert_pure_kernel RatHermitian.range_eigenvalues_eq_spectrum
assert_pure_kernel card_filter_lt_eq_eigenvalues
assert_pure_kernel bisectNth_converges_to_ith_of_sturm

section SturmBrick
open Polynomial

def lead {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) (hk : k ≤ n) : Matrix (Fin k) (Fin k) ℚ :=
  A.submatrix (Fin.castLE hk) (Fin.castLE hk)

noncomputable def leadR {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) (hk : k ≤ n) :
    Matrix (Fin k) (Fin k) ℝ :=
  (lead A k hk).map ((↑) : ℚ → ℝ)

noncomputable def leadPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) (hk : k ≤ n) : ℝ[X] :=
  C ((-1 : ℝ) ^ k) * (leadR A k hk).charpoly

theorem submatrix_castLE_one {n k : ℕ} (hk : k ≤ n) :
    (1 : Matrix (Fin n) (Fin n) ℚ).submatrix (Fin.castLE hk) (Fin.castLE hk) = 1 :=
  Matrix.submatrix_one _ (Fin.castLE_injective hk)

theorem leadR_n {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    leadR A n le_rfl = A.map ((↑) : ℚ → ℝ) := by
  ext i j; rfl

theorem leadPoly_natDegree {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) (hk : k ≤ n) :
    (leadPoly A k hk).natDegree = k := by
  unfold leadPoly
  rw [natDegree_C_mul (by simp), Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem leadPoly_leadingCoeff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) (hk : k ≤ n) :
    (leadPoly A k hk).leadingCoeff = (-1) ^ k := by
  unfold leadPoly
  rw [leadingCoeff_mul, leadingCoeff_C, (Matrix.charpoly_monic _).leadingCoeff, mul_one]

theorem leadPoly_ne_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) (hk : k ≤ n) :
    leadPoly A k hk ≠ 0 := by
  intro h
  have := leadPoly_leadingCoeff A k hk
  rw [h, leadingCoeff_zero] at this
  have : ((-1 : ℝ) ^ k) ≠ 0 := by simp
  exact this (by linarith)

theorem leadingMinorSeq_eq_leadPoly_eval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (t : ℚ)
    (k : Fin (n + 1)) :
    (leadingMinorSeq (A - t • 1) k : ℝ) = (leadPoly A k (by omega)).eval (t : ℝ) := by
  unfold leadingMinorSeq leadPoly
  rw [eval_mul, eval_C, Matrix.eval_charpoly]
  split_ifs with h
  · haveI : IsEmpty (Fin (k : ℕ)) := by rw [h]; infer_instance
    rw [Matrix.det_isEmpty, h]; simp
  · have h1 : ∀ (B : Matrix (Fin (k : ℕ)) (Fin (k : ℕ)) ℚ), ((B.det : ℚ) : ℝ) = (B.map ((↑) : ℚ → ℝ)).det := by
      intro B
      rw [show ((↑) : ℚ → ℝ) = ⇑(Rat.castHom ℝ) from rfl, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rw [h1]
    have h2 : ((A - t • 1).submatrix (Fin.castLE (by omega)) (Fin.castLE (by omega))).map ((↑) : ℚ → ℝ)
        = -(Matrix.scalar (Fin (k : ℕ)) (t : ℝ) - leadR A k (by omega)) := by
      ext i j
      simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.neg_apply, Matrix.scalar_apply, Matrix.diagonal_apply, leadR, lead,
        smul_eq_mul, (Fin.castLE_injective _).eq_iff]
      split_ifs <;> push_cast <;> ring
    rw [h2, Matrix.det_neg, Fintype.card_fin]

theorem det_last_row_two_entries {R : Type*} [CommRing R] {k : ℕ}
    (M : Matrix (Fin (k + 2)) (Fin (k + 2)) R)
    (h : ∀ j : Fin (k + 2), (j : ℕ) < k → M (Fin.last (k + 1)) j = 0) :
    M.det = M (Fin.last (k + 1)) (Fin.last (k + 1)) * (M.submatrix Fin.castSucc Fin.castSucc).det
      - M (Fin.last (k + 1)) ⟨k, by omega⟩ *
        (M.submatrix Fin.castSucc (Fin.succAbove ⟨k, by omega⟩)).det := by
  rw [Matrix.det_succ_row M (Fin.last (k + 1))]
  rw [Fintype.sum_eq_add (Fin.last (k + 1)) ⟨k, by omega⟩ (by simp [Fin.ext_iff]) ?_]
  · rw [Fin.succAbove_last]
    have h1 : ((Fin.last (k + 1) : ℕ) + (Fin.last (k + 1) : ℕ)) = 2 * (k + 1) := by
      simp only [Fin.val_last]; ring
    have h2 : ((Fin.last (k + 1) : ℕ) + ((⟨k, by omega⟩ : Fin (k + 2)) : ℕ)) = 2 * k + 1 := by
      simp only [Fin.val_last]; ring
    rw [h1, h2, pow_mul, neg_one_sq, one_pow, pow_succ, pow_mul, neg_one_sq, one_pow]
    ring
  · intro j hj
    obtain ⟨hj1, hj2⟩ := hj
    rw [Ne, Fin.ext_iff, Fin.val_last] at hj1
    rw [Ne, Fin.ext_iff] at hj2
    have hjk : (j : ℕ) < k := by have := j.isLt; simp at hj2; omega
    rw [h j hjk]; ring

theorem det_last_col_single_entry {R : Type*} [CommRing R] {k : ℕ}
    (N : Matrix (Fin (k + 1)) (Fin (k + 1)) R)
    (h : ∀ i : Fin (k + 1), i ≠ Fin.last k → N i (Fin.last k) = 0) :
    N.det = N (Fin.last k) (Fin.last k) * (N.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_column N (Fin.last k)]
  rw [Fintype.sum_eq_single (Fin.last k) (fun i hi => by rw [h i hi]; ring)]
  rw [Fin.succAbove_last]
  have h1 : ((Fin.last k : ℕ) + (Fin.last k : ℕ)) = 2 * k := by simp only [Fin.val_last]; ring
  rw [h1, pow_mul, neg_one_sq, one_pow, one_mul]

theorem charmatrix_submatrix {R : Type*} [CommRing R] {m n : Type*} [DecidableEq m] [Fintype m]
    [DecidableEq n] [Fintype n] (M : Matrix n n R) (e : m → n) (he : Function.Injective e) :
    (Matrix.charmatrix M).submatrix e e = Matrix.charmatrix (M.submatrix e e) := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg hij, if_neg (fun h => hij (he h))]

theorem leadR_castSucc {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hk : k + 1 ≤ n) :
    (leadR A (k + 1) hk).submatrix Fin.castSucc Fin.castSucc = leadR A k (by omega) := by
  ext i j; rfl

theorem leadR_castSucc_castSucc {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hk : k + 2 ≤ n) :
    (leadR A (k + 2) hk).submatrix (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc)
      = leadR A k (by omega) := by
  ext i j; rfl

theorem succAbove_k_castSucc {k : ℕ} (j : Fin k) :
    Fin.succAbove (⟨k, by omega⟩ : Fin (k + 2)) j.castSucc = j.castSucc.castSucc := by
  rw [Fin.succAbove_of_castSucc_lt]
  rw [Fin.lt_def]; simp

theorem succAbove_k_last {k : ℕ} :
    Fin.succAbove (⟨k, by omega⟩ : Fin (k + 2)) (Fin.last k) = Fin.last (k + 1) := by
  rw [Fin.succAbove_of_le_castSucc]
  · rfl
  · rw [Fin.le_iff_val_le_val]; simp

theorem leadR_charpoly_rec {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hA : ∀ i j, A i j = A j i)
    (htri : IsUnreducedTridiagonal A) (hk : k + 2 ≤ n) :
    (leadR A (k + 2) hk).charpoly =
      (X - C ((A ⟨k + 1, by omega⟩ ⟨k + 1, by omega⟩ : ℚ) : ℝ)) * (leadR A (k + 1) (by omega)).charpoly
        - C ((A ⟨k, by omega⟩ ⟨k + 1, by omega⟩ : ℚ) : ℝ) ^ 2 * (leadR A k (by omega)).charpoly := by
  unfold Matrix.charpoly
  set M := leadR A (k + 2) hk with hM
  have hrow : ∀ j : Fin (k + 2), (j : ℕ) < k → Matrix.charmatrix M (Fin.last (k + 1)) j = 0 := by
    intro j hj
    rw [Matrix.charmatrix_apply_ne _ _ _ (by rw [Ne, Fin.ext_iff, Fin.val_last]; omega)]
    have : M (Fin.last (k + 1)) j = 0 := by
      show ((A (Fin.castLE hk (Fin.last (k + 1))) (Fin.castLE hk j) : ℚ) : ℝ) = 0
      rw [htri.1 _ _ (Or.inr (by simp only [Fin.val_castLE, Fin.val_last]; omega))]
      simp
    rw [this, map_zero, neg_zero]
  rw [det_last_row_two_entries _ hrow]
  rw [charmatrix_submatrix _ _ (Fin.castSucc_injective _), leadR_castSucc]
  set N := (Matrix.charmatrix M).submatrix Fin.castSucc (Fin.succAbove ⟨k, by omega⟩) with hN
  have hcol : ∀ i : Fin (k + 1), i ≠ Fin.last k → N i (Fin.last k) = 0 := by
    intro i hi
    rw [hN, Matrix.submatrix_apply, succAbove_k_last]
    rw [Matrix.charmatrix_apply_ne _ _ _ (by
      rw [Ne, Fin.ext_iff, Fin.val_last, Fin.val_castSucc]; have := i.isLt; omega)]
    have : M i.castSucc (Fin.last (k + 1)) = 0 := by
      show ((A (Fin.castLE hk i.castSucc) (Fin.castLE hk (Fin.last (k + 1))) : ℚ) : ℝ) = 0
      rw [htri.1 _ _ (Or.inl (by
        simp only [Fin.val_castLE, Fin.val_last, Fin.val_castSucc]
        rw [Ne, Fin.ext_iff, Fin.val_last] at hi; have := i.isLt; omega))]
      simp
    rw [this, map_zero, neg_zero]
  rw [det_last_col_single_entry _ hcol]
  have hNsub : N.submatrix Fin.castSucc Fin.castSucc = Matrix.charmatrix (leadR A k (by omega)) := by
    rw [hN, Matrix.submatrix_submatrix]
    have hc : (Fin.succAbove (⟨k, by omega⟩ : Fin (k + 2))) ∘ Fin.castSucc
        = (Fin.castSucc ∘ Fin.castSucc : Fin k → Fin (k + 2)) := by
      funext j; exact succAbove_k_castSucc j
    rw [hc, charmatrix_submatrix _ _ (by
      intro a b hab
      exact Fin.castSucc_injective _ (Fin.castSucc_injective _ hab)), leadR_castSucc_castSucc]
  rw [hNsub]
  have hMll : Matrix.charmatrix M (Fin.last (k + 1)) (Fin.last (k + 1))
      = X - C ((A ⟨k + 1, by omega⟩ ⟨k + 1, by omega⟩ : ℚ) : ℝ) := by
    rw [Matrix.charmatrix_apply_eq]; rfl
  have hMlk : Matrix.charmatrix M (Fin.last (k + 1)) ⟨k, by omega⟩
      = -C ((A ⟨k, by omega⟩ ⟨k + 1, by omega⟩ : ℚ) : ℝ) := by
    rw [Matrix.charmatrix_apply_ne _ _ _ (by rw [Ne, Fin.ext_iff, Fin.val_last]; simp)]
    show -C ((A (Fin.castLE hk (Fin.last (k + 1))) (Fin.castLE hk ⟨k, by omega⟩) : ℚ) : ℝ) = _
    rw [hA]; rfl
  have hNll : N (Fin.last k) (Fin.last k) = -C ((A ⟨k, by omega⟩ ⟨k + 1, by omega⟩ : ℚ) : ℝ) := by
    rw [hN, Matrix.submatrix_apply, succAbove_k_last]
    rw [Matrix.charmatrix_apply_ne _ _ _ (by rw [Ne, Fin.ext_iff, Fin.val_last]; simp)]
    rfl
  rw [hMll, hMlk, hNll]
  ring

theorem prod_sub_sign_pos (t : ℝ) (s : Multiset ℝ) (hs : ∀ r ∈ s, r ≠ t) :
    0 < (s.map (fun r => t - r)).prod * (-1) ^ (Multiset.card (s.filter (fun r => t < r))) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    have hr : r ≠ t := hs r (Multiset.mem_cons_self r s)
    have ih' := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.filter_cons]
    by_cases hlt : t < r
    · rw [if_pos hlt, Multiset.card_add, Multiset.card_singleton, add_comm 1, pow_succ]
      have hneg : 0 < -(t - r) := by linarith
      have := mul_pos hneg ih'
      nlinarith
    · rw [if_neg hlt, zero_add]
      have hpos : 0 < t - r := by
        rcases lt_or_gt_of_ne hr with h | h
        · linarith
        · exfalso; exact hlt h
      have := mul_pos hpos ih'
      nlinarith

theorem eval_sign_of_roots_card (p : ℝ[X]) (hp : Multiset.card p.roots = p.natDegree) (t : ℝ)
    (ht : p.eval t ≠ 0) :
    0 < p.leadingCoeff * p.eval t * (-1) ^ (Multiset.card (p.roots.filter (fun r => t < r))) := by
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C hp
  have hne : ∀ r ∈ p.roots, r ≠ t := by
    intro r hr hrt; subst hrt
    exact ht (mem_roots'.mp hr).2
  have h := prod_sub_sign_pos t p.roots hne
  have heval : p.eval t = p.leadingCoeff * (p.roots.map (fun r => t - r)).prod := by
    conv_lhs => rw [← hfac]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    congr 2
    apply Multiset.map_congr rfl
    intro r _
    simp
  rw [heval]
  have hlc : p.leadingCoeff ≠ 0 := by
    intro h0; rw [leadingCoeff_eq_zero] at h0; rw [h0] at ht; simp at ht
  have hsq : 0 < p.leadingCoeff ^ 2 := by positivity
  have : p.leadingCoeff * (p.leadingCoeff * (p.roots.map (fun r => t - r)).prod) *
      (-1) ^ (Multiset.card (p.roots.filter (fun r => t < r)))
      = p.leadingCoeff ^ 2 * ((p.roots.map (fun r => t - r)).prod *
        (-1) ^ (Multiset.card (p.roots.filter (fun r => t < r)))) := by ring
  rw [this]
  exact mul_pos hsq h

theorem card_filter_gt_add_card_filter_lt (p : ℝ[X]) (t : ℝ) (ht : p.eval t ≠ 0) :
    Multiset.card (p.roots.filter (fun r => t < r)) + Multiset.card (p.roots.filter (fun r => r < t))
      = Multiset.card p.roots := by
  have h := Multiset.filter_add_not (fun r => t < r) p.roots
  have hcongr : p.roots.filter (fun r => ¬ t < r) = p.roots.filter (fun r => r < t) := by
    apply Multiset.filter_congr
    intro r hr
    have hne : r ≠ t := by
      intro hrt; subst hrt; exact ht (mem_roots'.mp hr).2
    constructor
    · intro h'; exact lt_of_le_of_ne (not_lt.mp h') hne
    · intro h'; exact not_lt.mpr h'.le
  rw [hcongr] at h
  rw [← Multiset.card_add, h]

theorem eval_mul_neg_one_pow_card_lt_pos (p : ℝ[X]) (k : ℕ) (hp : Multiset.card p.roots = p.natDegree)
    (hdeg : p.natDegree = k) (hlc : p.leadingCoeff = (-1) ^ k) (t : ℝ) (ht : p.eval t ≠ 0) :
    0 < p.eval t * (-1) ^ (Multiset.card (p.roots.filter (fun r => r < t))) := by
  have h := eval_sign_of_roots_card p hp t ht
  have hsum := card_filter_gt_add_card_filter_lt p t ht
  rw [hlc] at h
  set a := Multiset.card (p.roots.filter (fun r => t < r))
  set b := Multiset.card (p.roots.filter (fun r => r < t))
  have hk : k = a + b := by rw [hsum, hp, hdeg]
  rw [hk, pow_add] at h
  have : (-1 : ℝ) ^ a * (-1) ^ a = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  nlinarith [this]

theorem exists_root_Ioo (p : ℝ[X]) {a b : ℝ} (hab : a < b) (h : p.eval a * p.eval b < 0) :
    ∃ x ∈ Set.Ioo a b, p.eval x = 0 := by
  have ha0 : p.eval a ≠ 0 := fun h0 => by rw [h0, zero_mul] at h; exact lt_irrefl _ h
  rcases lt_or_gt_of_ne ha0 with ha | ha
  · have hb : 0 < p.eval b := by
      by_contra hb; push Not at hb; nlinarith
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo hab.le p.continuousOn
      (show (0 : ℝ) ∈ Set.Ioo (p.eval a) (p.eval b) from ⟨ha, hb⟩)
    exact ⟨x, hx, hx0⟩
  · have hb : p.eval b < 0 := by
      by_contra hb; push Not at hb; nlinarith
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo' hab.le p.continuousOn
      (show (0 : ℝ) ∈ Set.Ioo (p.eval b) (p.eval a) from ⟨hb, ha⟩)
    exact ⟨x, hx, hx0⟩

theorem exists_root_lt_of_sign (p : ℝ[X]) (hp : Multiset.card p.roots = p.natDegree) (c : ℝ)
    (hc : p.leadingCoeff * p.eval c * (-1) ^ p.natDegree < 0) :
    ∃ x < c, p.eval x = 0 := by
  by_contra hcon
  push Not at hcon
  have hc0 : p.eval c ≠ 0 := by
    intro h0; rw [h0] at hc; simp at hc
  have hall : p.roots.filter (fun r => c < r) = p.roots := by
    rw [Multiset.filter_eq_self]
    intro r hr
    rcases lt_trichotomy c r with h | h | h
    · exact h
    · exfalso; subst h; exact hc0 (mem_roots'.mp hr).2
    · exfalso; exact hcon r h (mem_roots'.mp hr).2
  have := eval_sign_of_roots_card p hp c hc0
  rw [hall, hp] at this
  linarith

theorem exists_root_gt_of_sign (p : ℝ[X]) (hp : Multiset.card p.roots = p.natDegree) (c : ℝ)
    (hc : p.leadingCoeff * p.eval c < 0) :
    ∃ x, c < x ∧ p.eval x = 0 := by
  by_contra hcon
  push Not at hcon
  have hc0 : p.eval c ≠ 0 := by
    intro h0; rw [h0] at hc; simp at hc
  have hnone : p.roots.filter (fun r => c < r) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro r hr h
    exact hcon r h (mem_roots'.mp hr).2
  have := eval_sign_of_roots_card p hp c hc0
  rw [hnone] at this
  simp at this
  linarith

def flagB (a b : ℚ) : Bool := a * b < 0 || (a == 0 && b != 0)

def prefixChanges {n : ℕ} (f : Fin (n + 1) → ℚ) (k : ℕ) (hk : k ≤ n) : ℕ :=
  (List.finRange k).countP fun i => flagB (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩)

theorem prefixChanges_n {n : ℕ} (f : Fin (n + 1) → ℚ) :
    prefixChanges f n le_rfl = signChanges f := rfl

theorem prefixChanges_zero {n : ℕ} (f : Fin (n + 1) → ℚ) :
    prefixChanges f 0 (Nat.zero_le _) = 0 := rfl

theorem prefixChanges_succ {n : ℕ} (f : Fin (n + 1) → ℚ) (k : ℕ) (hk : k + 1 ≤ n) :
    prefixChanges f (k + 1) hk =
      prefixChanges f k (by omega) +
        (if flagB (f ⟨k, by omega⟩) (f ⟨k + 1, by omega⟩) then 1 else 0) := by
  unfold prefixChanges
  rw [List.finRange_succ_last, List.countP_append, List.countP_map, List.countP_singleton]
  rfl

theorem flagB_iff (a b : ℚ) : flagB a b = true ↔ (a * b < 0 ∨ (a = 0 ∧ b ≠ 0)) := by
  simp [flagB]

theorem flagB_iff_cast (a b : ℚ) :
    flagB a b = true ↔ ((a : ℝ) * (b : ℝ) < 0 ∨ ((a : ℝ) = 0 ∧ (b : ℝ) ≠ 0)) := by
  rw [flagB_iff]; norm_cast

theorem countEigsBelow_eq_prefixChanges {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (t : ℚ) :
    countEigsBelow A t = prefixChanges (leadingMinorSeq (A - t • 1)) n le_rfl := rfl

theorem charpoly_real_of_isHermitian {k : ℕ} (MR : Matrix (Fin k) (Fin k) ℝ)
    (hH : (MR.map (fun r : ℝ => (r : ℂ))).IsHermitian) :
    MR.charpoly = ∏ i, (X - C (hH.eigenvalues i)) := by
  have h1 : (MR.map (fun r : ℝ => (r : ℂ))).charpoly = (MR.charpoly).map Complex.ofRealHom :=
    Matrix.charpoly_map MR Complex.ofRealHom
  have h2 := hH.charpoly_eq
  rw [h1] at h2
  apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
  rw [h2, Polynomial.map_prod]
  simp

theorem roots_charpoly_real_of_isHermitian {k : ℕ} (MR : Matrix (Fin k) (Fin k) ℝ)
    (hH : (MR.map (fun r : ℝ => (r : ℂ))).IsHermitian) :
    MR.charpoly.roots = Multiset.map hH.eigenvalues Finset.univ.val := by
  rw [charpoly_real_of_isHermitian MR hH, Polynomial.roots_prod]
  · simp [Polynomial.roots_X_sub_C]
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

theorem charpoly_real_roots_card {k : ℕ} (MR : Matrix (Fin k) (Fin k) ℝ)
    (hH : (MR.map (fun r : ℝ => (r : ℂ))).IsHermitian) :
    Multiset.card MR.charpoly.roots = MR.charpoly.natDegree := by
  rw [roots_charpoly_real_of_isHermitian MR hH, Multiset.card_map, Matrix.charpoly_natDegree_eq_dim]
  simp

theorem isHermitian_of_symm {k : ℕ} (M : Matrix (Fin k) (Fin k) ℚ) (hM : ∀ i j, M i j = M j i) :
    ((M.map ((↑) : ℚ → ℝ)).map (fun r : ℝ => (r : ℂ))).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, hM i j]
  rw [← starRingEnd_apply, Complex.conj_ofReal]

example {n : ℕ} (H : RatHermitian n) :
    H.toRealMatrix.charpoly = ∏ i, (X - C (H.isHermitian.eigenvalues i)) :=
  charpoly_real_of_isHermitian H.toRealMatrix H.isHermitian

theorem roots_eq_map_of_injective (p : ℝ[X]) {m : ℕ} (f : Fin m → ℝ) (hf : Function.Injective f)
    (hroots : ∀ j, p.eval (f j) = 0) (hdeg : p.natDegree = m) (hp : p ≠ 0) :
    p.roots = Multiset.map f Finset.univ.val := by
  symm
  apply Multiset.eq_of_le_of_card_le
  · rw [Multiset.le_iff_subset (Finset.univ.nodup.map hf)]
    intro x hx
    rw [Multiset.mem_map] at hx
    obtain ⟨j, _, rfl⟩ := hx
    rw [mem_roots hp]; exact hroots j
  · rw [Multiset.card_map]
    simp only [Finset.card_val, Finset.card_univ, Fintype.card_fin]
    exact (card_roots' p).trans hdeg.le

theorem eq_C_mul_prod_of_distinct_roots (p : ℝ[X]) {m : ℕ} (f : Fin m → ℝ)
    (hf : Function.Injective f) (hroots : ∀ j, p.eval (f j) = 0) (hdeg : p.natDegree = m)
    (hp : p ≠ 0) :
    p = C p.leadingCoeff * ∏ j, (X - C (f j)) := by
  have h := roots_eq_map_of_injective p f hf hroots hdeg hp
  have hcard : Multiset.card p.roots = p.natDegree := by
    rw [h, Multiset.card_map]; simp [hdeg]
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hcard]
  rw [h, Multiset.map_map, Finset.prod_eq_multiset_prod]
  rfl

theorem roots_C_mul_prod {m : ℕ} (c : ℝ) (hc : c ≠ 0) (f : Fin m → ℝ) :
    (C c * ∏ j, (X - C (f j))).roots = Multiset.map f Finset.univ.val := by
  rw [roots_C_mul _ hc, Polynomial.roots_prod]
  · simp [Polynomial.roots_X_sub_C]
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

theorem card_filter_map_eq {m : ℕ} (f : Fin m → ℝ) (t : ℝ) :
    Multiset.card ((Multiset.map f Finset.univ.val).filter (fun r => r < t))
      = (Finset.univ.filter (fun j => f j < t)).card := by
  rw [Multiset.filter_map, Multiset.card_map, Finset.card_def, Finset.filter_val]
  rfl

theorem card_filter_le_le_of_interlace {k : ℕ} (lam : Fin k → ℝ) (mu : Fin (k + 1) → ℝ)
    (hint : ∀ j : Fin k, mu j.castSucc < lam j ∧ lam j < mu j.succ) (t : ℝ) :
    (Finset.univ.filter (fun j => lam j ≤ t)).card ≤ (Finset.univ.filter (fun i => mu i < t)).card := by
  apply Finset.card_le_card_of_injOn Fin.castSucc
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hj ⊢
    exact lt_of_lt_of_le (hint j).1 hj
  · exact (Fin.castSucc_injective k).injOn

theorem card_filter_le_le_succ_of_interlace {k : ℕ} (lam : Fin k → ℝ) (mu : Fin (k + 1) → ℝ)
    (hint : ∀ j : Fin k, mu j.castSucc < lam j ∧ lam j < mu j.succ) (t : ℝ) :
    (Finset.univ.filter (fun i => mu i ≤ t)).card ≤
      (Finset.univ.filter (fun j => lam j < t)).card + 1 := by
  calc (Finset.univ.filter (fun i => mu i ≤ t)).card
      ≤ (insert (0 : Fin (k + 1)) ((Finset.univ.filter (fun j => lam j < t)).image Fin.succ)).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [Finset.mem_insert, Finset.mem_image]
        rcases Fin.eq_zero_or_eq_succ i with h | ⟨j, rfl⟩
        · left; exact h
        · right
          refine ⟨j, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact lt_of_lt_of_le (hint j).2 hi
    _ ≤ ((Finset.univ.filter (fun j => lam j < t)).image Fin.succ).card + 1 :=
        Finset.card_insert_le _ _
    _ ≤ _ := by rw [Finset.card_image_of_injective _ (Fin.succ_injective k)]

theorem card_filter_le_eq_succ_of_eq {k : ℕ} (f : Fin k → ℝ) (hf : Function.Injective f) (j₀ : Fin k) :
    (Finset.univ.filter (fun j => f j ≤ f j₀)).card =
      (Finset.univ.filter (fun j => f j < f j₀)).card + 1 := by
  have : Finset.univ.filter (fun j => f j ≤ f j₀) =
      insert j₀ (Finset.univ.filter (fun j => f j < f j₀)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases h.lt_or_eq with h | h
      · right; exact h
      · left; exact hf h
    · rintro (rfl | h)
      · exact le_rfl
      · exact h.le
  rw [this, Finset.card_insert_of_notMem]
  simp

theorem card_filter_le_eq_of_ne {k : ℕ} (f : Fin k → ℝ) (t : ℝ) (ht : ∀ j, f j ≠ t) :
    (Finset.univ.filter (fun j => f j ≤ t)).card = (Finset.univ.filter (fun j => f j < t)).card := by
  congr 1
  apply Finset.filter_congr
  intro j _
  exact ⟨fun h => lt_of_le_of_ne h (ht j), fun h => h.le⟩

theorem card_filter_lt_mu_eq {k : ℕ} (lam : Fin k → ℝ) (mu : Fin (k + 1) → ℝ)
    (_hlam : StrictMono lam) (hmu : StrictMono mu)
    (hint : ∀ j : Fin k, mu j.castSucc < lam j ∧ lam j < mu j.succ) (i : Fin (k + 1)) :
    (Finset.univ.filter (fun j => lam j < mu i)).card = (i : ℕ) := by
  have hset : Finset.univ.filter (fun j => lam j < mu i) =
      Finset.univ.filter (fun j : Fin k => (j : ℕ) < (i : ℕ)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      by_contra hcon
      push Not at hcon
      have : mu i ≤ mu j.castSucc := hmu.monotone (by rw [Fin.le_iff_val_le_val]; simpa using hcon)
      exact absurd (lt_of_le_of_lt this (hint j).1) (not_lt.mpr h.le)
    · intro h
      have : mu j.succ ≤ mu i := hmu.monotone (by rw [Fin.le_iff_val_le_val]; simp; omega)
      exact lt_of_lt_of_le (hint j).2 this
  rw [hset]
  have hi : (i : ℕ) ≤ k := by have := i.isLt; omega
  have : Finset.univ.filter (fun j : Fin k => (j : ℕ) < (i : ℕ)) =
      (Finset.univ : Finset (Fin (i : ℕ))).map (Fin.castLEEmb hi) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro h; exact ⟨⟨j, h⟩, by ext; simp⟩
    · rintro ⟨j', _, rfl⟩; simp
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem strictMono_of_uniform {k : ℕ} (mu : Fin (k + 1) → ℝ)
    (ex : ∀ i : Fin (k + 2), ∃ x : ℝ, (∀ i' : Fin (k + 1), i'.succ ≤ i → mu i' < x) ∧
                                     (∀ i' : Fin (k + 1), i ≤ i'.castSucc → x < mu i')) :
    ∃ nu : Fin (k + 2) → ℝ, StrictMono nu ∧
      (∀ i : Fin (k + 1), nu i.castSucc < mu i ∧ mu i < nu i.succ) ∧
      ∀ i, (∀ i' : Fin (k + 1), i'.succ ≤ i → mu i' < nu i) ∧
           (∀ i' : Fin (k + 1), i ≤ i'.castSucc → nu i < mu i') := by
  choose nu hnu using ex
  refine ⟨nu, ?_, ?_, hnu⟩
  · intro i i' hii'
    have hii'' : (i : ℕ) < (i' : ℕ) := Fin.lt_def.mp hii'
    have hi : (i : ℕ) < k + 1 := by have := i'.isLt; omega
    have h1 := (hnu i).2 ⟨i, hi⟩ (by rw [Fin.le_iff_val_le_val]; simp)
    have h2 := (hnu i').1 ⟨i, hi⟩ (by rw [Fin.le_iff_val_le_val]; simp; omega)
    exact h1.trans h2
  · intro m
    exact ⟨(hnu m.castSucc).2 m le_rfl, (hnu m.succ).1 m le_rfl⟩

theorem slot_cases {k : ℕ} (i : Fin (k + 2)) :
    i = 0 ∨ (∃ m : Fin k, i = m.succ.castSucc) ∨ i = Fin.last (k + 1) := by
  rcases Fin.eq_zero_or_eq_succ i with h | ⟨j, rfl⟩
  · left; exact h
  · right
    rcases Fin.eq_castSucc_or_eq_last j with ⟨m, rfl⟩ | rfl
    · left; exact ⟨m, rfl⟩
    · right; rfl

theorem lam_ne_mu {k : ℕ} {lam : Fin k → ℝ} {mu : Fin (k + 1) → ℝ} (hmu : StrictMono mu)
    (hint : ∀ j : Fin k, mu j.castSucc < lam j ∧ lam j < mu j.succ) (j : Fin k) (i : Fin (k + 1)) :
    lam j ≠ mu i := by
  intro h
  rcases le_or_gt i j.castSucc with hi | hi
  · have := hmu.monotone hi; linarith [(hint j).1]
  · have hi' : j.succ ≤ i := by
      rw [Fin.lt_def] at hi; rw [Fin.le_iff_val_le_val]; simp at hi ⊢; omega
    have := hmu.monotone hi'; linarith [(hint j).2]

theorem strictMono_of_uniform' {k : ℕ} (mu : Fin (k + 1) → ℝ) (P : ℝ → Prop)
    (ex : ∀ i : Fin (k + 2), ∃ x : ℝ, P x ∧ (∀ i' : Fin (k + 1), i'.succ ≤ i → mu i' < x) ∧
                                     (∀ i' : Fin (k + 1), i ≤ i'.castSucc → x < mu i')) :
    ∃ nu : Fin (k + 2) → ℝ, StrictMono nu ∧ (∀ i, P (nu i)) ∧
      (∀ i : Fin (k + 1), nu i.castSucc < mu i ∧ mu i < nu i.succ) := by
  choose nu hnu using ex
  refine ⟨nu, ?_, fun i => (hnu i).1, ?_⟩
  · intro i i' hii'
    have hii'' : (i : ℕ) < (i' : ℕ) := Fin.lt_def.mp hii'
    have hi : (i : ℕ) < k + 1 := by have := i'.isLt; omega
    have h1 := (hnu i).2.2 ⟨i, hi⟩ (by rw [Fin.le_iff_val_le_val]; simp)
    have h2 := (hnu i').2.1 ⟨i, hi⟩ (by rw [Fin.le_iff_val_le_val]; simp; omega)
    exact h1.trans h2
  · intro m
    exact ⟨(hnu m.castSucc).2.2 m le_rfl, (hnu m.succ).2.1 m le_rfl⟩

theorem interlace_step_core (k : ℕ) (p q r : ℝ[X]) (a b : ℝ) (hb0 : b ≠ 0)
    (hrec : r = (C a - X) * q - C (b ^ 2) * p)
    (hp_deg : p.natDegree = k) (hp_lc : p.leadingCoeff = (-1) ^ k)
    (hr_deg : r.natDegree = k + 2) (hr_lc : r.leadingCoeff = (-1) ^ (k + 2)) (hr_ne : r ≠ 0)
    (hr_split : Multiset.card r.roots = r.natDegree)
    (lam : Fin k → ℝ) (mu : Fin (k + 1) → ℝ) (hlam : StrictMono lam) (hmu : StrictMono mu)
    (hpk : p = C ((-1 : ℝ) ^ k) * ∏ j, (X - C (lam j)))
    (hpk1 : q = C ((-1 : ℝ) ^ (k + 1)) * ∏ j, (X - C (mu j)))
    (hint : ∀ j : Fin k, mu j.castSucc < lam j ∧ lam j < mu j.succ) :
    ∃ nu : Fin (k + 2) → ℝ, StrictMono nu ∧
      r = C ((-1 : ℝ) ^ (k + 2)) * ∏ j, (X - C (nu j)) ∧
      ∀ i : Fin (k + 1), nu i.castSucc < mu i ∧ mu i < nu i.succ := by
  have hp_ne : p ≠ 0 := by
    intro h; rw [h, leadingCoeff_zero] at hp_lc
    have : ((-1 : ℝ) ^ k) ≠ 0 := by simp
    exact this hp_lc.symm
  have hq_ne : q ≠ 0 := by
    rw [hpk1]
    exact mul_ne_zero (by simp) (Finset.prod_ne_zero_iff.mpr (fun j _ => X_sub_C_ne_zero _))
  have hproots : p.roots = Multiset.map lam Finset.univ.val := by
    rw [hpk, roots_C_mul_prod _ (by simp)]
  have hqroots : q.roots = Multiset.map mu Finset.univ.val := by
    rw [hpk1, roots_C_mul_prod _ (by simp)]
  have hp_zero_iff : ∀ t, p.eval t = 0 ↔ ∃ j, lam j = t := by
    intro t; rw [← IsRoot.def, ← mem_roots hp_ne, hproots, Multiset.mem_map]; simp
  have hq_zero_iff : ∀ t, q.eval t = 0 ↔ ∃ i, mu i = t := by
    intro t; rw [← IsRoot.def, ← mem_roots hq_ne, hqroots, Multiset.mem_map]; simp
  have hsign_p : ∀ i : Fin (k + 1), 0 < p.eval (mu i) * (-1) ^ (i : ℕ) := by
    intro i
    have hne : p.eval (mu i) ≠ 0 := by
      rw [Ne, hp_zero_iff]; rintro ⟨j, hj⟩; exact lam_ne_mu hmu hint j i hj
    have := eval_mul_neg_one_pow_card_lt_pos p k
      (by rw [hproots, Multiset.card_map, hp_deg]; simp) hp_deg hp_lc (mu i) hne
    rwa [hproots, card_filter_map_eq, card_filter_lt_mu_eq lam mu hlam hmu hint i] at this
  have hsign_r : ∀ i : Fin (k + 1), 0 < r.eval (mu i) * (-1) ^ ((i : ℕ) + 1) := by
    intro i
    have hq0 : q.eval (mu i) = 0 := (hq_zero_iff _).mpr ⟨i, rfl⟩
    have hr' : r.eval (mu i) = -(b ^ 2 * p.eval (mu i)) := by
      rw [hrec, eval_sub, eval_mul, eval_mul, eval_C, eval_sub, eval_C, eval_X, hq0]; ring
    have hb2 : 0 < b ^ 2 := by positivity
    have : r.eval (mu i) * (-1) ^ ((i : ℕ) + 1) = b ^ 2 * (p.eval (mu i) * (-1) ^ (i : ℕ)) := by
      rw [hr', pow_succ]; ring
    rw [this]; exact mul_pos hb2 (hsign_p i)
  have hsq : ∀ m : ℕ, ((-1 : ℝ) ^ m) ^ 2 = 1 := by
    intro m; rw [← pow_mul, mul_comm, pow_mul]; simp
  have ex : ∀ i : Fin (k + 2), ∃ x : ℝ, r.eval x = 0 ∧
      (∀ i' : Fin (k + 1), i'.succ ≤ i → mu i' < x) ∧
      (∀ i' : Fin (k + 1), i ≤ i'.castSucc → x < mu i') := by
    intro i
    rcases slot_cases i with rfl | ⟨m, rfl⟩ | rfl
    · have h0 := hsign_r 0
      simp only [Fin.val_zero, zero_add, pow_one] at h0
      obtain ⟨x, hx, hx0⟩ := exists_root_lt_of_sign r hr_split (mu 0) (by
        rw [hr_lc, hr_deg]
        have : (-1 : ℝ) ^ (k + 2) * r.eval (mu 0) * (-1) ^ (k + 2)
            = ((-1 : ℝ) ^ (k + 2)) ^ 2 * r.eval (mu 0) := by ring
        rw [this, hsq]; linarith)
      refine ⟨x, hx0, ?_, ?_⟩
      · intro i' hi'; exfalso
        rw [Fin.le_iff_val_le_val] at hi'; simp at hi'
      · intro i' _; exact lt_of_lt_of_le hx (hmu.monotone (Fin.zero_le _))
    · have hlt : mu m.castSucc < mu m.succ := hmu (Fin.castSucc_lt_succ (i := m))
      have h1 := hsign_r m.castSucc
      have h2 := hsign_r m.succ
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
      obtain ⟨x, hx, hx0⟩ := exists_root_Ioo r hlt (by
        have hprod := mul_pos h1 h2
        have : r.eval (mu m.castSucc) * (-1) ^ ((m : ℕ) + 1) *
            (r.eval (mu m.succ) * (-1) ^ ((m : ℕ) + 1 + 1))
            = -(r.eval (mu m.castSucc) * r.eval (mu m.succ)) * ((-1 : ℝ) ^ ((m : ℕ) + 1)) ^ 2 := by
          ring
        rw [this, hsq] at hprod
        linarith)
      refine ⟨x, hx0, ?_, ?_⟩
      · intro i' hi'
        have : i' ≤ m.castSucc := by
          rw [Fin.le_iff_val_le_val] at hi' ⊢; simp at hi' ⊢; omega
        exact lt_of_le_of_lt (hmu.monotone this) hx.1
      · intro i' hi'
        have : m.succ ≤ i' := by
          rw [Fin.le_iff_val_le_val] at hi' ⊢; simp at hi' ⊢; omega
        exact lt_of_lt_of_le hx.2 (hmu.monotone this)
    · have hl := hsign_r (Fin.last k)
      simp only [Fin.val_last] at hl
      obtain ⟨x, hx, hx0⟩ := exists_root_gt_of_sign r hr_split (mu (Fin.last k)) (by
        rw [hr_lc]
        have : (-1 : ℝ) ^ (k + 2) * r.eval (mu (Fin.last k))
            = -(r.eval (mu (Fin.last k)) * (-1) ^ (k + 1)) := by ring
        rw [this]; linarith)
      refine ⟨x, hx0, ?_, ?_⟩
      · intro i' _; exact lt_of_le_of_lt (hmu.monotone (Fin.le_last i')) hx
      · intro i' hi'; exfalso
        rw [Fin.le_iff_val_le_val] at hi'; simp at hi'; have := i'.isLt; omega
  obtain ⟨nu, hnu, hroot, hint'⟩ := strictMono_of_uniform' mu (fun x => r.eval x = 0) ex
  refine ⟨nu, hnu, ?_, hint'⟩
  have := eq_C_mul_prod_of_distinct_roots r nu hnu.injective hroot hr_deg hr_ne
  rwa [hr_lc] at this

theorem leadPoly_rec {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hA : ∀ i j, A i j = A j i)
    (htri : IsUnreducedTridiagonal A) (hk : k + 2 ≤ n) :
    leadPoly A (k + 2) hk =
      (C ((A ⟨k + 1, by omega⟩ ⟨k + 1, by omega⟩ : ℚ) : ℝ) - X) * leadPoly A (k + 1) (by omega)
        - C (((A ⟨k, by omega⟩ ⟨k + 1, by omega⟩ : ℚ) : ℝ) ^ 2) * leadPoly A k (by omega) := by
  unfold leadPoly
  rw [leadR_charpoly_rec A hA htri hk]
  simp only [pow_succ, map_mul, map_neg, map_one, map_pow]
  ring

theorem leadPoly_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hk : 0 ≤ n) : leadPoly A 0 hk = 1 := by
  unfold leadPoly Matrix.charpoly
  rw [Matrix.det_isEmpty]; simp

theorem leadPoly_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hk : 1 ≤ n) :
    leadPoly A 1 hk = C ((-1 : ℝ) ^ 1) *
      ∏ _j : Fin 1, (X - C ((A ⟨0, by omega⟩ ⟨0, by omega⟩ : ℚ) : ℝ)) := by
  unfold leadPoly Matrix.charpoly
  rw [Matrix.det_unique, Matrix.charmatrix_apply_eq, Fin.prod_univ_one]
  rfl

def InterlaceData {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) (hk : k + 1 ≤ n) : Prop :=
  ∃ (lam : Fin k → ℝ) (mu : Fin (k + 1) → ℝ), StrictMono lam ∧ StrictMono mu ∧
    leadPoly A k (by omega) = C ((-1 : ℝ) ^ k) * ∏ j, (X - C (lam j)) ∧
    leadPoly A (k + 1) hk = C ((-1 : ℝ) ^ (k + 1)) * ∏ j, (X - C (mu j)) ∧
    ∀ j : Fin k, mu j.castSucc < lam j ∧ lam j < mu j.succ

theorem interlace_base {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hn : 0 + 1 ≤ n) :
    InterlaceData A 0 hn := by
  refine ⟨Fin.elim0, fun _ => ((A ⟨0, by omega⟩ ⟨0, by omega⟩ : ℚ) : ℝ), ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact i.elim0
  · intro i j h; rw [Fin.lt_def] at h; have := i.isLt; have := j.isLt; omega
  · rw [leadPoly_zero]; simp
  · exact leadPoly_one A hn
  · intro j; exact j.elim0

theorem interlace_step {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hA : ∀ i j, A i j = A j i)
    (htri : IsUnreducedTridiagonal A) (hk : k + 2 ≤ n) (ih : InterlaceData A k (by omega)) :
    InterlaceData A (k + 1) hk := by
  obtain ⟨lam, mu, hlam, hmu, hpk, hpk1, hint⟩ := ih
  have hb0 : ((A ⟨k, by omega⟩ ⟨k + 1, by omega⟩ : ℚ) : ℝ) ≠ 0 := by
    exact_mod_cast htri.2 ⟨k, by omega⟩ (show k + 1 < n by omega)
  have hsplit : Multiset.card (leadPoly A (k + 2) hk).roots = (leadPoly A (k + 2) hk).natDegree := by
    unfold leadPoly
    rw [roots_C_mul _ (by simp), natDegree_C_mul (by simp)]
    exact charpoly_real_roots_card (leadR A (k + 2) hk)
      (isHermitian_of_symm (lead A (k + 2) hk) (fun i j => hA (Fin.castLE hk i) (Fin.castLE hk j)))
  obtain ⟨nu, hnu, hfac, hint'⟩ := interlace_step_core k (leadPoly A k (by omega))
    (leadPoly A (k + 1) (by omega)) (leadPoly A (k + 2) hk) _ _ hb0 (leadPoly_rec A hA htri hk)
    (leadPoly_natDegree A k _) (leadPoly_leadingCoeff A k _)
    (leadPoly_natDegree A (k + 2) hk) (leadPoly_leadingCoeff A (k + 2) hk)
    (leadPoly_ne_zero A (k + 2) hk) hsplit lam mu hlam hmu hpk hpk1 hint
  exact ⟨mu, nu, hmu, hnu, hpk1, hfac, hint'⟩

theorem interlace_all {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hA : ∀ i j, A i j = A j i)
    (htri : IsUnreducedTridiagonal A) : ∀ k, (hk : k + 1 ≤ n) → InterlaceData A k hk := by
  intro k
  induction k with
  | zero => intro hk; exact interlace_base A hk
  | succ k ih => intro hk; exact interlace_step A hA htri hk (ih (by omega))

theorem sturm_step (k : ℕ) (p q : ℝ[X]) (lam : Fin k → ℝ) (mu : Fin (k + 1) → ℝ)
    (hlam : StrictMono lam) (hmu : StrictMono mu)
    (hpk : p = C ((-1 : ℝ) ^ k) * ∏ j, (X - C (lam j)))
    (hpk1 : q = C ((-1 : ℝ) ^ (k + 1)) * ∏ j, (X - C (mu j)))
    (hint : ∀ j : Fin k, mu j.castSucc < lam j ∧ lam j < mu j.succ)
    (hp_deg : p.natDegree = k) (hp_lc : p.leadingCoeff = (-1) ^ k)
    (hq_deg : q.natDegree = k + 1) (hq_lc : q.leadingCoeff = (-1) ^ (k + 1)) (t : ℝ) :
    Multiset.card (q.roots.filter (fun r => r < t)) =
      Multiset.card (p.roots.filter (fun r => r < t)) +
        (if (p.eval t * q.eval t < 0 ∨ (p.eval t = 0 ∧ q.eval t ≠ 0)) then 1 else 0) := by
  have hproots : p.roots = Multiset.map lam Finset.univ.val := by
    rw [hpk, roots_C_mul_prod _ (by simp)]
  have hqroots : q.roots = Multiset.map mu Finset.univ.val := by
    rw [hpk1, roots_C_mul_prod _ (by simp)]
  have hp_ne : p ≠ 0 := by
    rw [hpk]; exact mul_ne_zero (by simp) (Finset.prod_ne_zero_iff.mpr (fun j _ => X_sub_C_ne_zero _))
  have hq_ne : q ≠ 0 := by
    rw [hpk1]; exact mul_ne_zero (by simp) (Finset.prod_ne_zero_iff.mpr (fun j _ => X_sub_C_ne_zero _))
  have hp_zero_iff : ∀ t, p.eval t = 0 ↔ ∃ j, lam j = t := by
    intro t; rw [← IsRoot.def, ← mem_roots hp_ne, hproots, Multiset.mem_map]; simp
  have hq_zero_iff : ∀ t, q.eval t = 0 ↔ ∃ i, mu i = t := by
    intro t; rw [← IsRoot.def, ← mem_roots hq_ne, hqroots, Multiset.mem_map]; simp
  have hpsplit : Multiset.card p.roots = p.natDegree := by
    rw [hproots, Multiset.card_map, hp_deg]; simp
  have hqsplit : Multiset.card q.roots = q.natDegree := by
    rw [hqroots, Multiset.card_map, hq_deg]; simp
  have I3 := card_filter_le_le_of_interlace lam mu hint t
  have I4 := card_filter_le_le_succ_of_interlace lam mu hint t
  rw [hproots, hqroots, card_filter_map_eq, card_filter_map_eq]
  by_cases hp0 : p.eval t = 0
  · obtain ⟨j₀, rfl⟩ := (hp_zero_iff t).mp hp0
    have hq0 : q.eval (lam j₀) ≠ 0 := by
      rw [Ne, hq_zero_iff]; rintro ⟨i, hi⟩; exact lam_ne_mu hmu hint j₀ i hi.symm
    rw [if_pos (Or.inr ⟨hp0, hq0⟩)]
    have e1 := card_filter_le_eq_succ_of_eq lam hlam.injective j₀
    have e2 := card_filter_le_eq_of_ne mu (lam j₀) (fun i h => lam_ne_mu hmu hint j₀ i h.symm)
    omega
  · by_cases hq0 : q.eval t = 0
    · obtain ⟨i₀, rfl⟩ := (hq_zero_iff t).mp hq0
      rw [if_neg (by
        rintro (h | ⟨h, _⟩)
        · rw [hq0, mul_zero] at h; exact lt_irrefl _ h
        · exact hp0 h)]
      have e1 := card_filter_le_eq_succ_of_eq mu hmu.injective i₀
      have e2 := card_filter_le_eq_of_ne lam (mu i₀) (fun j h => lam_ne_mu hmu hint j i₀ h)
      omega
    · have e1 := card_filter_le_eq_of_ne lam t (fun j h => hp0 ((hp_zero_iff t).mpr ⟨j, h⟩))
      have e2 := card_filter_le_eq_of_ne mu t (fun i h => hq0 ((hq_zero_iff t).mpr ⟨i, h⟩))
      have sp := eval_mul_neg_one_pow_card_lt_pos p k hpsplit hp_deg hp_lc t hp0
      have sq := eval_mul_neg_one_pow_card_lt_pos q (k + 1) hqsplit hq_deg hq_lc t hq0
      rw [hproots, card_filter_map_eq] at sp
      rw [hqroots, card_filter_map_eq] at sq
      set L := (Finset.univ.filter (fun j => lam j < t)).card with hL
      set M := (Finset.univ.filter (fun i => mu i < t)).card with hM
      have hsq : ((-1 : ℝ) ^ L) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
      rcases (show M = L ∨ M = L + 1 by omega) with h | h
      · rw [h] at sq
        rw [if_neg]
        · omega
        · rintro (h' | ⟨h', _⟩)
          · have hprod := mul_pos sp sq
            have : p.eval t * (-1) ^ L * (q.eval t * (-1) ^ L)
                = (p.eval t * q.eval t) * ((-1 : ℝ) ^ L) ^ 2 := by ring
            rw [this, hsq] at hprod
            linarith
          · exact hp0 h'
      · rw [h, pow_succ] at sq
        rw [if_pos (Or.inl (by
          have hprod := mul_pos sp sq
          have : p.eval t * (-1) ^ L * (q.eval t * ((-1) ^ L * -1))
              = -(p.eval t * q.eval t) * ((-1 : ℝ) ^ L) ^ 2 := by ring
          rw [this, hsq] at hprod
          linarith))]
        omega

theorem sturm_count_of_unreducedTridiagonal {n : ℕ} (H : RatHermitian n)
    (htri : IsUnreducedTridiagonal H.entries) :
    IsSturmCount H.entries H.isHermitian.eigenvalues := by
  intro t
  rw [countEigsBelow_eq_prefixChanges]
  have main : ∀ k, (hk : k ≤ n) → prefixChanges (leadingMinorSeq (H.entries - t • 1)) k hk =
      Multiset.card ((leadPoly H.entries k hk).roots.filter (fun r => r < (t : ℝ))) := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [prefixChanges_zero, leadPoly_zero, roots_one]
      simp
    | succ k ih =>
      intro hk
      rw [prefixChanges_succ, ih (by omega)]
      obtain ⟨lam, mu, hlam, hmu, hpk, hpk1, hint⟩ := interlace_all H.entries H.sym htri k hk
      rw [sturm_step k _ _ lam mu hlam hmu hpk hpk1 hint (leadPoly_natDegree _ _ _)
        (leadPoly_leadingCoeff _ _ _) (leadPoly_natDegree _ _ _) (leadPoly_leadingCoeff _ _ _) (t : ℝ)]
      congr 1
      apply if_congr _ rfl rfl
      have e1 := leadingMinorSeq_eq_leadPoly_eval H.entries t ⟨k, by omega⟩
      have e2 := leadingMinorSeq_eq_leadPoly_eval H.entries t ⟨k + 1, by omega⟩
      rw [flagB_iff_cast, e1, e2]
  rw [main n le_rfl]
  have hroots : (leadPoly H.entries n le_rfl).roots =
      Multiset.map H.isHermitian.eigenvalues Finset.univ.val := by
    unfold leadPoly
    rw [roots_C_mul _ (by simp), leadR_n]
    exact roots_charpoly_real_of_isHermitian H.toRealMatrix H.isHermitian
  rw [hroots, card_filter_map_eq]

end SturmBrick

theorem bisectLimit_is_eigenvalue {n : ℕ} (H : RatHermitian n) (hn : 0 < n)
    (htri : IsUnreducedTridiagonal H.entries) (i : Fin n) :
    (H.computableEigenvalues hn i).toReal ∈
      spectrum ℝ (H.toRealMatrix) :=
  bisectLimit_is_eigenvalue_of_sturm H hn i (sturm_count_of_unreducedTridiagonal H htri)

theorem bisectNth_converges_to_ith {n : ℕ} (H : RatHermitian n)
    (hn : 0 < n) (htri : IsUnreducedTridiagonal H.entries) (i : Fin n)
    (eigenvalues_sorted : Fin n → ℝ)
    (hsorted : Monotone eigenvalues_sorted)
    (hspec : ∀ j, eigenvalues_sorted j ∈ spectrum ℝ (H.toRealMatrix))
    (hcount : ∀ j, Finset.card
      (Finset.univ.filter (fun k => eigenvalues_sorted k ≤
          eigenvalues_sorted j)) = j.val + 1) :
    (H.computableEigenvalues hn i).toReal = eigenvalues_sorted i :=
  bisectNth_converges_to_ith_of_sturm H hn i eigenvalues_sorted hsorted hspec hcount
    (sturm_count_of_unreducedTridiagonal H htri)

assert_pure_kernel sturm_count_of_unreducedTridiagonal
assert_pure_kernel bisectLimit_is_eigenvalue
assert_pure_kernel bisectNth_converges_to_ith

example : IsUnreducedTridiagonal pathTridiag3 := pathTridiag3_isUnreducedTridiagonal

theorem eigenvalue_in_spectrum {n : ℕ} [Fintype (Fin n)] [DecidableEq (Fin n)]
    (H : RatHermitian n) (i : Fin n) :
    H.isHermitian.eigenvalues i ∈ spectrum ℝ H.toComplexMatrix :=
  H.isHermitian.eigenvalues_mem_spectrum_real i

theorem eigenvalues₀_rev_monotone {n : ℕ} [Fintype (Fin n)] [DecidableEq (Fin n)]
    (H : RatHermitian n) :
    Monotone (H.isHermitian.eigenvalues₀ ∘ ⇑Fin.revPerm) :=
  H.isHermitian.eigenvalues₀_antitone.comp (fun _ _ h => Fin.rev_le_rev.mpr h)

structure UnreducedTridiagonalHermitian (n : ℕ) extends RatHermitian n where
  tridiagonal : IsUnreducedTridiagonal entries

def UnreducedTridiagonalHermitian.computableSpectralGap {n : ℕ}
    (H : UnreducedTridiagonalHermitian n) (hn : 2 ≤ n) : ComputableReal :=
  let eigs := H.computableEigenvalues (by omega)
  eigs ⟨1, by omega⟩ - eigs ⟨0, by omega⟩

theorem UnreducedTridiagonalHermitian.computableSpectralGap_toReal {n : ℕ}
    (H : UnreducedTridiagonalHermitian n) (hn : 2 ≤ n)
    (eigenvalues_sorted : Fin n → ℝ)
    (hsorted : Monotone eigenvalues_sorted)
    (hspec : ∀ j, eigenvalues_sorted j ∈ spectrum ℝ (H.toRealMatrix))
    (hcount : ∀ j, Finset.card
      (Finset.univ.filter (fun k => eigenvalues_sorted k ≤
          eigenvalues_sorted j)) = j.val + 1) :
    (H.computableSpectralGap hn).toReal =
      eigenvalues_sorted ⟨1, by omega⟩ - eigenvalues_sorted ⟨0, by omega⟩ := by
  have h := fun i => bisectNth_converges_to_ith H.toRatHermitian (by omega) H.tridiagonal i
    eigenvalues_sorted hsorted hspec hcount
  change (ComputableReal.add _ (ComputableReal.neg _)).toReal = _
  rw [ComputableReal.toReal_add, ComputableReal.toReal_neg, h, h, sub_eq_add_neg]

assert_pure_kernel UnreducedTridiagonalHermitian.computableSpectralGap_toReal

def RatHermitian.toFiniteSpectrum {n : ℕ} (H : RatHermitian n) (scale : ℕ) :
    FiniteSpectrum :=
  (List.finRange n).map (fun i => ((H.entries i i * ↑scale).floor).toNat)

def TruncationEigenvalueUpperBoundHolds
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (N : ℕ) : Prop :=
  ∀ (V : Submodule ℂ H), Module.finrank ℂ V ≤ N →
    ∀ (x : V), (x : H) ≠ 0 →
      (⨅ y : { y : H // y ≠ 0 }, T.rayleighQuotient y.val) ≤
        T.rayleighQuotient (x : H)

private theorem rayleighQuotient_bddBelow
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) :
    BddBelow (Set.range fun y : { y : H // y ≠ 0 } => T.rayleighQuotient y.val) := by
  refine ⟨-‖T‖, ?_⟩
  rintro r ⟨y, rfl⟩
  have hle : |T.rayleighQuotient y.val| ≤ ‖T‖ := T.rayleighQuotient_le_norm y.val
  linarith [abs_le.mp hle]

theorem truncation_eigenvalue_upper_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (_hsa : IsSelfAdjoint T)
    (N : ℕ) (_hN : 2 ≤ N) :
    TruncationEigenvalueUpperBoundHolds T N := by
  intro V _hV x hx
  exact ciInf_le (rayleighQuotient_bddBelow T) (⟨(x : H), hx⟩)

theorem truncation_eigenvalue_upper_bound_unconditional
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [FiniteDimensional ℂ H]
    (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T)
    (k : ℕ) (hk : k < Module.finrank ℂ H) :
    Module.End.HasEigenvalue (T : H →ₗ[ℂ] H)
      (((⨅ V : { V : Submodule ℂ H // Module.finrank ℂ V = k + 1 },
          ⨆ x : { x : V.val // (x : H) ≠ 0 },
            T.rayleighQuotient (x : H)) : ℝ) : ℂ) :=
  PhysProof.Analysis.Hermitian.courant_fischer_min_max T hsa k hk

end PhysProof

namespace PhysProof
assert_no_sorry RatHermitian.isHermitian
assert_no_sorry truncation_eigenvalue_upper_bound
assert_no_sorry truncation_eigenvalue_upper_bound_unconditional
end PhysProof
