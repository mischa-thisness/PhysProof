/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (see LICENSES/Apache-2.0.txt).
Ported from google-deepmind/formal-papers at commit 642cfe616ff9cac7357068d0bb3f4043ef4a7be6
(PaperLib/Algebra/Lie/Zassenhaus/FormalODE.lean).
Modifications: rewrote `PaperLib.*`/`Papers.*` imports to `PhysProof.ThirdParty.DeepMind.*`.
-/

module

public import PhysProof.ThirdParty.DeepMind.PaperLib.LinearAlgebra.FreeAlgebra.FormalSeries

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Homogeneous Word Series and Formal Linear ODE Calculus — This module develops homogeneous elements in `TauCeti.WordSeries ι R`, their interaction with the. -/

public section

noncomputable section

namespace TauCeti.WordSeries

def IsHomogeneous {ι R : Type*} [Zero R] (S : WordSeries ι R) (d : ℕ) : Prop :=
  ∀ w : FreeMonoid ι, w.toList.length ≠ d → coeff w S = 0

theorem isHomogeneous_def {ι R : Type*} [Zero R] (S : WordSeries ι R) (d : ℕ) :
    S.IsHomogeneous d ↔ ∀ w : FreeMonoid ι, w.toList.length ≠ d → coeff w S = 0 := by rfl

@[simp, grind =]
theorem isHomogeneous_iff {ι R : Type*} [Zero R] (S : WordSeries ι R) (d : ℕ) :
    S.IsHomogeneous d ↔ ∀ w : FreeMonoid ι, w.toList.length ≠ d → coeff w S = 0 := by rfl

theorem IsHomogeneous.add {ι R : Type*} [AddCommMonoid R] {S T : WordSeries ι R} {d : ℕ}
    (hS : S.IsHomogeneous d) (hT : T.IsHomogeneous d) : (S + T).IsHomogeneous d := fun w hw ↦ by
  rw [coeff_add, hS w hw, hT w hw, add_zero]

theorem IsHomogeneous.neg {ι R : Type*} [AddCommGroup R] {S : WordSeries ι R} {d : ℕ}
    (hS : S.IsHomogeneous d) : (-S).IsHomogeneous d := fun w hw ↦ by
  rw [coeff_neg, hS w hw, neg_zero]

theorem IsHomogeneous.sub {ι R : Type*} [AddCommGroup R] {S T : WordSeries ι R} {d : ℕ}
    (hS : S.IsHomogeneous d) (hT : T.IsHomogeneous d) : (S - T).IsHomogeneous d := fun w hw ↦ by
  rw [sub_eq_add_neg, coeff_add, coeff_neg, hS w hw, hT w hw, neg_zero, add_zero]

theorem IsHomogeneous.smul {ι S R : Type*} [Semiring S] [AddCommMonoid R] [Module S R]
    {F : WordSeries ι R} {d : ℕ} (hF : F.IsHomogeneous d) (r : S) :
    (r • F).IsHomogeneous d := fun w hw ↦ by
  rw [coeff_smul, hF w hw, smul_zero]

theorem IsHomogeneous.mul {ι R : Type*} [Semiring R] {S T : WordSeries ι R} {d e : ℕ}
    (hS : S.IsHomogeneous d) (hT : T.IsHomogeneous e) :
    (S * T).IsHomogeneous (d + e) := by
  intro w hw
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hlen := congrArg (fun v : FreeMonoid ι ↦ v.toList.length)
    (Finset.mem_mulAntidiagonal.mp hp)
  simp only [FreeMonoid.toList_mul, List.length_append] at hlen
  by_cases h1 : p.1.toList.length = d
  · have h2 : p.2.toList.length ≠ e := by omega
    rw [hT p.2 h2, mul_zero]
  · rw [hS p.1 h1, zero_mul]

theorem IsHomogeneous.mem_filtration {ι R : Type*} [Semiring R] {S : WordSeries ι R} {d : ℕ}
    (hS : S.IsHomogeneous d) : S ∈ filtration d :=
  (WordSeries.mem_filtration S d).mpr fun w hw ↦ hS w (ne_of_lt hw)

theorem IsHomogeneous.constantCoeff_eq_zero {ι R : Type*} [Semiring R] {S : WordSeries ι R}
    {d : ℕ} (hS : S.IsHomogeneous d) (hd : 1 ≤ d) : constantCoeff S = 0 := by
  rw [constantCoeff_apply]
  exact hS 1 (by simp; omega)

theorem eq_zero_of_isHomogeneous_of_mem_filtration_succ {ι R : Type*} [Semiring R]
    {S : WordSeries ι R} {d : ℕ} (hS : S.IsHomogeneous d) (hfil : S ∈ filtration (d + 1)) :
    S = 0 := by
  ext w
  rw [coeff_zero]
  by_cases hw : w.toList.length = d
  · exact (mem_filtration S (d + 1)).mp hfil w (by omega)
  · exact hS w hw

theorem isHomogeneous_homogeneousProj {R ι : Type*} [CommSemiring R] (S : WordSeries ι R)
    (d : ℕ) : (homogeneousProj R ι d S).IsHomogeneous d := fun w hw ↦ by
  rw [coeff_homogeneousProj, ite_eq_right hw]

theorem IsHomogeneous.homogeneousProj_eq {R ι : Type*} [CommSemiring R] {S : WordSeries ι R}
    {d : ℕ} (hS : S.IsHomogeneous d) : homogeneousProj R ι d S = S := by
  ext w
  rw [coeff_homogeneousProj]
  split_ifs with hw
  · rfl
  · exact (hS w hw).symm

theorem homogeneousProj_sub_mem_filtration_succ {R ι : Type*} [CommRing R] {S : WordSeries ι R}
    {d : ℕ} (hS : S ∈ filtration d) :
    S - homogeneousProj R ι d S ∈ filtration (d + 1) := by
  rw [mem_filtration]
  intro w hw
  rw [sub_eq_add_neg, coeff_add, coeff_neg, coeff_homogeneousProj]
  split_ifs with hwd
  · exact add_neg_cancel (coeff w S)
  · have hlt : w.toList.length < d := by omega
    rw [(mem_filtration S d).mp hS w hlt, neg_zero, add_zero]

theorem mem_filtration_one_iff {ι R : Type*} [Semiring R] {S : WordSeries ι R} :
    S ∈ filtration 1 ↔ constantCoeff S = 0 := by
  rw [filtration_one, RingHom.mem_ker]

theorem mul_mem_filtration_left {ι R : Type*} [Semiring R] (a : WordSeries ι R)
    {b : WordSeries ι R} {d : ℕ} (hb : b ∈ filtration d) : a * b ∈ filtration d :=
  Ideal.mul_mem_left _ a hb

theorem mul_mem_filtration_right {ι R : Type*} [Semiring R] {a : WordSeries ι R} {d : ℕ}
    (ha : a ∈ filtration d) (b : WordSeries ι R) : a * b ∈ filtration d := by
  simpa using mul_mem_filtration ha (by simp : b ∈ filtration 0)

end TauCeti.WordSeries

namespace FormalTimeSeries

open TauCeti TauCeti.WordSeries

theorem isHomogeneous_zero {ι R : Type*} [Zero R] (d : ℕ) :
    (0 : WordSeries ι R).IsHomogeneous d := fun w _ ↦ coeff_zero w

theorem isHomogeneous_C {ι R : Type*} [Semiring R] (r : R) :
    (C r : WordSeries ι R).IsHomogeneous 0 := by
  intro w hw
  classical
  rw [coeff_C, ite_eq_right]
  rintro rfl
  exact hw rfl

theorem isHomogeneous_one {ι R : Type*} [Semiring R] :
    (1 : WordSeries ι R).IsHomogeneous 0 := by
  intro w hw
  classical
  rw [coeff_one, ite_eq_right]
  rintro rfl
  exact hw rfl

theorem isHomogeneous_X {ι R : Type*} [Semiring R] (i : ι) :
    (X i : WordSeries ι R).IsHomogeneous 1 := by
  intro w hw
  classical
  rw [coeff_X, ite_eq_right]
  rintro rfl
  exact hw rfl

def tsConst {ι R : Type*} [Zero R] (S : WordSeries ι R) : ℕ → WordSeries ι R
  | 0 => S
  | _ + 1 => 0

theorem tsConst_def {ι R : Type*} [Zero R] (S : WordSeries ι R) (k : ℕ) :
    tsConst S k = if k = 0 then S else 0 := by
  cases k <;> rfl

@[simp, grind =]
theorem tsConst_zero {ι R : Type*} [Zero R] (S : WordSeries ι R) : tsConst S 0 = S := by rfl

@[simp, grind =]
theorem tsConst_succ {ι R : Type*} [Zero R] (S : WordSeries ι R) (k : ℕ) :
    tsConst S (k + 1) = 0 := by rfl

@[simp]
theorem tsConst_add {ι R : Type*} [AddCommMonoid R] (S T : WordSeries ι R) :
    tsConst (S + T) = tsConst S + tsConst T := by
  funext k
  cases k <;> simp

def tsMul {ι R : Type*} [Semiring R] (F G : ℕ → WordSeries ι R) (k : ℕ) : WordSeries ι R :=
  ∑ p ∈ Finset.antidiagonal k, F p.1 * G p.2

theorem tsMul_def {ι R : Type*} [Semiring R] (F G : ℕ → WordSeries ι R) (k : ℕ) :
    tsMul F G k = ∑ p ∈ Finset.antidiagonal k, F p.1 * G p.2 := by rfl

@[simp, grind =]
theorem tsMul_zero_apply {ι R : Type*} [Semiring R] (F G : ℕ → WordSeries ι R) :
    tsMul F G 0 = F 0 * G 0 := by
  simp [tsMul_def]

theorem tsMul_assoc {ι R : Type*} [Semiring R] (F G H : ℕ → WordSeries ι R) :
    tsMul (tsMul F G) H = tsMul F (tsMul G H) := by
  funext k
  simp only [tsMul_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun ⟨⟨_, c⟩, ⟨a, b⟩⟩ ↦ ⟨(a, b + c), (b, c)⟩)
    (fun ⟨⟨a, _⟩, ⟨b, c⟩⟩ ↦ ⟨(a + b, c), (a, b)⟩)
    (fun ⟨⟨ab, c⟩, ⟨a, b⟩⟩ h ↦ ?_)
    (fun ⟨⟨a, bc⟩, ⟨b, c⟩⟩ h ↦ ?_)
    (fun ⟨⟨ab, c⟩, ⟨a, b⟩⟩ h ↦ ?_)
    (fun ⟨⟨a, bc⟩, ⟨b, c⟩⟩ h ↦ ?_)
    (fun _ _ ↦ mul_assoc _ _ _)
  · simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h ⊢
    rcases h with ⟨h1, rfl⟩
    exact ⟨by omega, trivial⟩
  · simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h ⊢
    rcases h with ⟨h1, rfl⟩
    exact ⟨by omega, trivial⟩
  · simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h
    rcases h with ⟨_, rfl⟩
    rfl
  · simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h
    rcases h with ⟨_, rfl⟩
    rfl

theorem tsMul_add {ι R : Type*} [Semiring R] (F G H : ℕ → WordSeries ι R) :
    tsMul F (G + H) = tsMul F G + tsMul F H := by
  funext k
  simp [tsMul_def, mul_add, Finset.sum_add_distrib]

theorem add_tsMul {ι R : Type*} [Semiring R] (F G H : ℕ → WordSeries ι R) :
    tsMul (F + G) H = tsMul F H + tsMul G H := by
  funext k
  simp [tsMul_def, add_mul, Finset.sum_add_distrib]

@[simp]
theorem tsConst_mul_tsMul {ι R : Type*} [Semiring R] (S : WordSeries ι R)
    (F : ℕ → WordSeries ι R) (k : ℕ) : tsMul (tsConst S) F k = S * F k := by
  rw [tsMul_def, Finset.sum_eq_single (0, k)]
  · simp
  · intro p hp hne
    have hp' := Finset.mem_antidiagonal.mp hp
    rcases p with ⟨i, j⟩
    cases i with
    | zero => exact (hne (Prod.ext rfl (by omega))).elim
    | succ i => simp
  · intro hnot
    exact (hnot (Finset.mem_antidiagonal.mpr (zero_add k))).elim

@[simp]
theorem tsMul_tsConst_mul {ι R : Type*} [Semiring R] (F : ℕ → WordSeries ι R)
    (S : WordSeries ι R) (k : ℕ) : tsMul F (tsConst S) k = F k * S := by
  rw [tsMul_def, Finset.sum_eq_single (k, 0)]
  · simp
  · intro p hp hne
    have hp' := Finset.mem_antidiagonal.mp hp
    rcases p with ⟨i, j⟩
    cases j with
    | zero => exact (hne (Prod.ext (by omega) rfl)).elim
    | succ j => simp
  · intro hnot
    exact (hnot (Finset.mem_antidiagonal.mpr (add_zero k))).elim

@[simp]
theorem tsConst_one_tsMul {ι R : Type*} [Semiring R] (F : ℕ → WordSeries ι R) :
    tsMul (tsConst 1) F = F := by
  funext k
  simp

@[simp]
theorem tsMul_tsConst_one {ι R : Type*} [Semiring R] (F : ℕ → WordSeries ι R) :
    tsMul F (tsConst 1) = F := by
  funext k
  simp

def tsDeriv {ι R : Type*} [AddCommMonoid R] (F : ℕ → WordSeries ι R) (k : ℕ) : WordSeries ι R :=
  (k + 1) • F (k + 1)

theorem tsDeriv_def {ι R : Type*} [AddCommMonoid R] (F : ℕ → WordSeries ι R) (k : ℕ) :
    tsDeriv F k = (k + 1) • F (k + 1) := by rfl

@[simp, grind =]
theorem tsDeriv_apply {ι R : Type*} [AddCommMonoid R] (F : ℕ → WordSeries ι R) (k : ℕ) :
    tsDeriv F k = (k + 1) • F (k + 1) := by rfl

@[simp]
theorem tsDeriv_tsConst {ι R : Type*} [AddCommMonoid R] (S : WordSeries ι R) :
    tsDeriv (tsConst S) = 0 := by
  funext k
  simp

theorem tsDeriv_tsMul {ι R : Type*} [Semiring R] (F G : ℕ → WordSeries ι R) :
    tsDeriv (tsMul F G) = tsMul (tsDeriv F) G + tsMul F (tsDeriv G) := by
  funext k
  rw [tsDeriv_def, tsMul_def, Finset.smul_sum, Pi.add_apply, tsMul_def, tsMul_def]
  have hsplit :
      ∑ p ∈ Finset.antidiagonal (k + 1), (k + 1) • (F p.1 * G p.2) =
        (∑ p ∈ Finset.antidiagonal (k + 1), (p.1 • F p.1) * G p.2) +
          ∑ p ∈ Finset.antidiagonal (k + 1), F p.1 * (p.2 • G p.2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hp, add_nsmul, ← smul_mul_assoc, ← mul_smul_comm]
  rw [hsplit]
  congr 1
  · rw [Finset.Nat.sum_antidiagonal_succ]
    simp
  · rw [Finset.Nat.sum_antidiagonal_succ']
    simp

def tsSumFiltered {ι R : Type*} [AddCommMonoid R] (F : ℕ → WordSeries ι R) : WordSeries ι R :=
  mk fun w ↦ ∑ k ∈ Finset.range (w.toList.length + 1), coeff w (F k)

theorem tsSumFiltered_def {ι R : Type*} [AddCommMonoid R] (F : ℕ → WordSeries ι R) :
    tsSumFiltered F = mk fun w ↦ ∑ k ∈ Finset.range (w.toList.length + 1), coeff w (F k) := by rfl

@[simp, grind =]
theorem coeff_tsSumFiltered {ι R : Type*} [AddCommMonoid R] (F : ℕ → WordSeries ι R)
    (w : FreeMonoid ι) :
    coeff w (tsSumFiltered F) = ∑ k ∈ Finset.range (w.toList.length + 1), coeff w (F k) := by
  rw [tsSumFiltered_def, coeff_mk]

@[simp]
theorem tsSumFiltered_tsConst {ι R : Type*} [AddCommMonoid R] (S : WordSeries ι R) :
    tsSumFiltered (tsConst S) = S := by
  ext w
  rw [coeff_tsSumFiltered, Finset.sum_eq_single 0]
  · rfl
  · intro k _ hk0
    cases k with
    | zero => exact (hk0 rfl).elim
    | succ k => simp
  · simp

theorem coeff_tsSumFiltered_eq_sum_of_le {ι R : Type*} [Semiring R] {F : ℕ → WordSeries ι R}
    (hF : ∀ k, F k ∈ filtration k) {w : FreeMonoid ι} {N : ℕ} (hN : w.toList.length ≤ N) :
    coeff w (tsSumFiltered F) = ∑ k ∈ Finset.range (N + 1), coeff w (F k) := by
  rw [coeff_tsSumFiltered]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot ↦ ?_
  rw [Finset.mem_range, not_lt] at hnot
  exact (mem_filtration (F k) k).mp (hF k) w (by omega)

theorem tsMul_mem_filtration {ι R : Type*} [Semiring R] {F G : ℕ → WordSeries ι R}
    (hF : ∀ k, F k ∈ filtration k) (hG : ∀ k, G k ∈ filtration k) (k : ℕ) :
    tsMul F G k ∈ filtration k := by
  rw [tsMul_def]
  refine Submodule.sum_mem (filtration k) fun p hp ↦ ?_
  rw [← Finset.mem_antidiagonal.mp hp]
  exact mul_mem_filtration (hF p.1) (hG p.2)

private lemma double_sum_eq_sum_antidiagonal_local {M : Type*} [AddCommMonoid M] (n : ℕ)
    (F : ℕ → ℕ → M) (hzero : ∀ i j, n < i + j → F i j = 0) :
    ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), F i j =
      ∑ k ∈ Finset.range (n + 1), ∑ p ∈ Finset.antidiagonal k, F p.1 p.2 := by
  have h1 : ∀ k ∈ Finset.range (n + 1),
      ∑ p ∈ Finset.antidiagonal k, F p.1 p.2 =
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          if i + j = k then F i j else 0 := fun k hk ↦ by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hk_le : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hsub : ∑ i ∈ Finset.range (k + 1), F i (k - i) =
        ∑ i ∈ Finset.range (n + 1), if i ≤ k then F i (k - i) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext i
      simp only [Finset.mem_range, Finset.mem_filter]
      omega
    rw [hsub]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hik : i ≤ k
    · rw [ite_eq_left hik, Finset.sum_eq_single (k - i) (fun _ _ hj ↦ ite_eq_right (by omega))
        (fun hnot ↦ (hnot (Finset.mem_range.mpr (by omega))).elim), ite_eq_left (by omega)]
    · rw [ite_eq_right hik, Finset.sum_eq_zero fun _ _ ↦ ite_eq_right (by omega)]
  symm
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i + j ≤ n
  · rw [Finset.sum_eq_single (i + j) (fun _ _ hk ↦ ite_eq_right (Ne.symm hk))
      (fun hnot ↦ (hnot (Finset.mem_range.mpr (by omega))).elim)]
    simp
  · rw [hzero i j (by omega)]
    exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right (by have := Finset.mem_range.mp hk; omega)

theorem tsSumFiltered_tsMul {ι R : Type*} [Semiring R] {F G : ℕ → WordSeries ι R}
    (hF : ∀ k, F k ∈ filtration k) (hG : ∀ k, G k ∈ filtration k) :
    tsSumFiltered (tsMul F G) = tsSumFiltered F * tsSumFiltered G := by
  ext w
  set d := w.toList.length
  have hrhs : coeff w (tsSumFiltered F * tsSumFiltered G) =
      ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1), coeff w (F i * G j) := by
    rw [coeff_mul]
    have h1 : ∑ p ∈ Finset.mulAntidiagonal w,
        coeff p.1 (tsSumFiltered F) * coeff p.2 (tsSumFiltered G) =
      ∑ p ∈ Finset.mulAntidiagonal w,
        (∑ i ∈ Finset.range (d + 1), coeff p.1 (F i)) *
          (∑ j ∈ Finset.range (d + 1), coeff p.2 (G j)) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hlen := congrArg (fun v : FreeMonoid ι ↦ v.toList.length)
        (Finset.mem_mulAntidiagonal.mp hp)
      simp only [FreeMonoid.toList_mul, List.length_append] at hlen
      rw [coeff_tsSumFiltered_eq_sum_of_le hF (N := d) (by omega),
        coeff_tsSumFiltered_eq_sum_of_le hG (N := d) (by omega)]
    rw [h1]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_mul]
  rw [hrhs, coeff_tsSumFiltered, double_sum_eq_sum_antidiagonal_local d _
    (fun i j hij ↦ (mem_filtration _ _).mp (mul_mem_filtration (hF i) (hG j)) w hij)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [tsMul_def]
  let coeffAdd : WordSeries ι R →+ R := ⟨⟨coeff w, coeff_zero w⟩, coeff_add w⟩
  exact map_sum coeffAdd _ _

private lemma natCast_qsmul {ι R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ)
    (A : WordSeries ι R) : k • A = algebraMap ℚ R (k : ℚ) • A := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, ih, Nat.cast_add, Nat.cast_one, map_add, map_one, add_smul, one_smul]

private lemma eq_of_succ_nsmul_eq {ι R : Type*} [CommRing R] [Algebra ℚ R]
    {A B : WordSeries ι R} (k : ℕ) (h : (k + 1) • A = (k + 1) • B) : A = B := by
  have hq : algebraMap ℚ R ((k + 1 : ℕ) : ℚ) • A = algebraMap ℚ R ((k + 1 : ℕ) : ℚ) • B := by
    simpa only [← natCast_qsmul] using h
  have hinv := congrArg (fun S : WordSeries ι R ↦ algebraMap ℚ R (((k + 1 : ℕ) : ℚ)⁻¹) • S) hq
  have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  simpa only [smul_smul, ← map_mul, inv_mul_cancel₀ hne, map_one, one_smul] using hinv

theorem tsOde_unique {ι R : Type*} [CommRing R] [Algebra ℚ R]
    {F G B : ℕ → WordSeries ι R} (hF : tsDeriv F = tsMul B F) (hG : tsDeriv G = tsMul B G)
    (h0 : F 0 = G 0) : F = G := by
  funext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => exact h0
    | succ k =>
      refine eq_of_succ_nsmul_eq k ?_
      have hFk := congrFun hF k
      have hGk := congrFun hG k
      rw [tsDeriv_def] at hFk hGk
      rw [hFk, hGk, tsMul_def, tsMul_def]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp2 : p.2 < k + 1 := by
        have := Finset.mem_antidiagonal.mp hp
        omega
      rw [ih p.2 hp2]

def tsExp {ι R : Type*} [CommRing R] [Algebra ℚ R] (U : WordSeries ι R) (k : ℕ) :
    WordSeries ι R :=
  algebraMap ℚ R (1 / (k.factorial : ℚ)) • U ^ k

theorem tsExp_def {ι R : Type*} [CommRing R] [Algebra ℚ R] (U : WordSeries ι R) (k : ℕ) :
    tsExp U k = algebraMap ℚ R (1 / (k.factorial : ℚ)) • U ^ k := by rfl

@[simp, grind =]
theorem tsExp_zero {ι R : Type*} [CommRing R] [Algebra ℚ R] (U : WordSeries ι R) :
    tsExp U 0 = 1 := by
  simp [tsExp_def]

theorem tsExp_mem_filtration {ι R : Type*} [CommRing R] [Algebra ℚ R] {U : WordSeries ι R}
    (hU : U ∈ filtration 1) (k : ℕ) : tsExp U k ∈ filtration k := by
  rw [tsExp_def, Algebra.smul_def]
  refine mul_mem_filtration_left _ ?_
  simpa using pow_mem_filtration hU k

theorem tsSumFiltered_tsExp {ι R : Type*} [CommRing R] [Algebra ℚ R] {U : WordSeries ι R}
    (hU : constantCoeff U = 0) : tsSumFiltered (tsExp U) = exp hU := by
  ext w
  rw [coeff_tsSumFiltered, coeff_exp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [tsExp_def, coeff_smul, smul_eq_mul]

theorem tsDeriv_tsExp {ι R : Type*} [CommRing R] [Algebra ℚ R] (U : WordSeries ι R) :
    tsDeriv (tsExp U) = tsMul (tsConst U) (tsExp U) := by
  funext k
  rw [tsDeriv_def, tsConst_mul_tsMul, tsExp_def, tsExp_def, pow_succ', Algebra.mul_smul_comm,
    natCast_qsmul, smul_smul, ← map_mul]
  congr 2
  rw [Nat.factorial_succ, Nat.cast_mul]
  have hne1 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne2 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp

theorem tsDeriv_tsExp_right {ι R : Type*} [CommRing R] [Algebra ℚ R] (U : WordSeries ι R) :
    tsDeriv (tsExp U) = tsMul (tsExp U) (tsConst U) := by
  funext k
  rw [tsDeriv_tsExp, tsConst_mul_tsMul, tsMul_tsConst_mul, tsExp_def, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, ← pow_succ', ← pow_succ]

theorem tsMul_tsExp_neg_left {ι R : Type*} [CommRing R] [Algebra ℚ R] (U : WordSeries ι R) :
    tsMul (tsExp (-U)) (tsExp U) = tsConst 1 := by
  refine tsOde_unique (B := 0) ?_ ?_ (by simp)
  · rw [tsDeriv_tsMul, tsDeriv_tsExp_right (-U), tsDeriv_tsExp U,
      ← tsMul_assoc (tsExp (-U)) (tsConst U), ← add_tsMul, ← tsMul_add, ← tsConst_add,
      neg_add_cancel]
    have hz : tsConst (0 : WordSeries ι R) = 0 := by
      funext r
      cases r <;> rfl
    rw [hz]
    funext k
    simp [tsMul_def]
  · funext k
    simp [tsMul_def]

end FormalTimeSeries

namespace TauCeti.WordSeries

open FormalTimeSeries

theorem exp_congr {ι R : Type*} [CommRing R] [Algebra ℚ R] {f g : WordSeries ι R}
    {hf : constantCoeff f = 0} {hg : constantCoeff g = 0} (h : f = g) :
    exp hf = exp hg := by
  subst h
  rfl

theorem exp_neg_mul_exp {ι R : Type*} [CommRing R] [Algebra ℚ R] {f : WordSeries ι R}
    (hf : constantCoeff f = 0) :
    exp (by simp [hf] : constantCoeff (-f) = 0) * exp hf = 1 := by
  have hfil : f ∈ filtration 1 := mem_filtration_one_iff.mpr hf
  have hfil_neg : -f ∈ filtration 1 := neg_mem hfil
  rw [← tsSumFiltered_tsExp (by simp [hf]), ← tsSumFiltered_tsExp hf,
    ← tsSumFiltered_tsMul (tsExp_mem_filtration hfil_neg) (tsExp_mem_filtration hfil),
    tsMul_tsExp_neg_left, tsSumFiltered_tsConst]

theorem exp_mul_exp_neg {ι R : Type*} [CommRing R] [Algebra ℚ R] {f : WordSeries ι R}
    (hf : constantCoeff f = 0) :
    exp hf * exp (by simp [hf] : constantCoeff (-f) = 0) = 1 := by
  have h := exp_neg_mul_exp (by simp [hf] : constantCoeff (-f) = 0)
  rwa [exp_congr (neg_neg f)] at h

end TauCeti.WordSeries

end
