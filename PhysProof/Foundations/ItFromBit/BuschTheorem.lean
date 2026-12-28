import PhysProof.Foundations.ItFromBit.QuantumQuestions
import PhysProof.QuantumInfo.MState
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Busch's Theorem for Finite-Dimensional Quantum Effects — Every additive probability measure on effects 0 ≤ E ≤ 1 in finite dimension is uniquely represented by a density matrix via Tr(ρ E). -/

set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

noncomputable section

open Finset Matrix
open scoped ComplexOrder MatrixOrder RealInnerProductSpace

namespace PhysProof.ItFromBit

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Effect (d : Type*) [Fintype d] [DecidableEq d] where
  val : HermitianMat d ℂ
  nonneg : 0 ≤ val
  le_one : val ≤ 1

namespace Effect

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem ext {E₁ E₂ : Effect d} (h : E₁.val = E₂.val) : E₁ = E₂ := by
  cases E₁
  cases E₂
  congr

def zero : Effect d where
  val := 0
  nonneg := le_refl 0
  le_one := zero_le_one

def one : Effect d where
  val := 1
  nonneg := zero_le_one
  le_one := le_refl 1

def add (E₁ E₂ : Effect d) (h : E₁.val + E₂.val ≤ 1) : Effect d where
  val := E₁.val + E₂.val
  nonneg := add_nonneg E₁.nonneg E₂.nonneg
  le_one := h

def sub (E₁ E₂ : Effect d) (h : E₁.val ≤ E₂.val) : Effect d where
  val := E₂.val - E₁.val
  nonneg := sub_nonneg.mpr h
  le_one := (sub_le_self E₂.val E₁.nonneg).trans E₂.le_one

theorem isEffect_iff (A : HermitianMat d ℂ) : (0 ≤ A ∧ A ≤ 1) ↔ IsEffect A.mat := by
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨HermitianMat.zero_le_iff.mp h0, HermitianMat.le_iff.mp h1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨HermitianMat.zero_le_iff.mpr h0, HermitianMat.le_iff.mpr h1⟩

theorem isEffect (E : Effect d) : IsEffect E.val.mat :=
  (isEffect_iff E.val).mp ⟨E.nonneg, E.le_one⟩

end Effect

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure EffectMeasure (d : Type*) [Fintype d] [DecidableEq d] where
  toFun : Effect d → ℝ
  nonneg : ∀ E : Effect d, 0 ≤ toFun E
  map_one : toFun Effect.one = 1
  map_add : ∀ (E₁ E₂ : Effect d) (h : E₁.val + E₂.val ≤ 1),
    toFun (Effect.add E₁ E₂ h) = toFun E₁ + toFun E₂

namespace EffectMeasure

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem ext {μ₁ μ₂ : EffectMeasure d} (h : ∀ E : Effect d, μ₁.toFun E = μ₂.toFun E) :
    μ₁ = μ₂ := by
  cases μ₁
  cases μ₂
  congr
  funext E
  exact h E

end EffectMeasure

section BuschProof

variable {d : Type*} [Fintype d] [DecidableEq d]

omit [DecidableEq d] in
private theorem hermitian_smul_nonneg {r : ℝ} (hr : 0 ≤ r) {A : HermitianMat d ℂ} (hA : 0 ≤ A) :
    0 ≤ r • A := by
  simpa using smul_le_smul_of_nonneg_left hA hr

omit [DecidableEq d] in
private theorem hermitian_smul_le_smul_right {r s : ℝ} (hrs : r ≤ s) {A : HermitianMat d ℂ}
    (hA : 0 ≤ A) : r • A ≤ s • A := by
  rw [← sub_nonneg, ← sub_smul]
  exact hermitian_smul_nonneg (sub_nonneg.mpr hrs) hA

private theorem effectMeasure_map_zero (μ : EffectMeasure d) : μ.toFun Effect.zero = 0 := by
  have hle : (Effect.zero (d := d)).val + (Effect.zero (d := d)).val ≤ 1 := by
    change (0 : HermitianMat d ℂ) + 0 ≤ 1
    simp
  have hadd := μ.map_add Effect.zero Effect.zero hle
  have heq : Effect.add (Effect.zero (d := d)) Effect.zero hle = Effect.zero :=
    Effect.ext (zero_add (0 : HermitianMat d ℂ))
  rw [heq] at hadd
  linarith

private theorem effectMeasure_mono (μ : EffectMeasure d) {E₁ E₂ : Effect d} (h : E₁.val ≤ E₂.val) :
    μ.toFun E₁ ≤ μ.toFun E₂ := by
  let D : Effect d := Effect.sub E₁ E₂ h
  have hsum : E₁.val + D.val = E₂.val := add_sub_cancel E₁.val E₂.val
  have hle : E₁.val + D.val ≤ 1 := hsum ▸ E₂.le_one
  have hadd := μ.map_add E₁ D hle
  have heq : Effect.add E₁ D hle = E₂ := Effect.ext hsum
  rw [heq] at hadd
  linarith [μ.nonneg D]

private theorem effectMeasure_map_nsmul (μ : EffectMeasure d) (n : ℕ) (E : Effect d)
    (h : (n : ℝ) • E.val ≤ 1) :
    μ.toFun ⟨(n : ℝ) • E.val, hermitian_smul_nonneg (Nat.cast_nonneg n) E.nonneg, h⟩ =
      (n : ℝ) * μ.toFun E := by
  induction n with
  | zero =>
    have heq : (⟨((0 : ℕ) : ℝ) • E.val, hermitian_smul_nonneg (Nat.cast_nonneg 0) E.nonneg, h⟩ :
        Effect d) = Effect.zero := Effect.ext (by simp [Effect.zero])
    rw [heq, effectMeasure_map_zero]
    simp
  | succ n ih =>
    have hsplit : ((n + 1 : ℕ) : ℝ) • E.val = (n : ℝ) • E.val + E.val := by
      push_cast
      rw [add_smul, one_smul]
    have hprev : (n : ℝ) • E.val ≤ 1 := by
      have hle : (n : ℝ) • E.val ≤ (n : ℝ) • E.val + E.val := le_add_of_nonneg_right E.nonneg
      exact hle.trans (hsplit ▸ h)
    let En : Effect d :=
      ⟨(n : ℝ) • E.val, hermitian_smul_nonneg (Nat.cast_nonneg n) E.nonneg, hprev⟩
    have hle' : En.val + E.val ≤ 1 := hsplit ▸ h
    have hadd := μ.map_add En E hle'
    have heq : Effect.add En E hle' =
        ⟨((n + 1 : ℕ) : ℝ) • E.val, hermitian_smul_nonneg (Nat.cast_nonneg (n + 1)) E.nonneg, h⟩ :=
      Effect.ext hsplit.symm
    rw [← heq, hadd, ih hprev]
    push_cast
    ring

private theorem effectMeasure_map_inv_nat (μ : EffectMeasure d) (m : ℕ) (hm : 0 < m)
    (E : Effect d) :
    μ.toFun ⟨(m : ℝ)⁻¹ • E.val,
      hermitian_smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) E.nonneg,
      (hermitian_smul_le_smul_right (inv_le_one_of_one_le₀ (by exact_mod_cast hm)) E.nonneg).trans
        (by simpa using E.le_one)⟩ = (m : ℝ)⁻¹ * μ.toFun E := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let F : Effect d :=
    ⟨(m : ℝ)⁻¹ • E.val,
      hermitian_smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) E.nonneg,
      (hermitian_smul_le_smul_right (inv_le_one_of_one_le₀ (by exact_mod_cast hm)) E.nonneg).trans
        (by simpa using E.le_one)⟩
  have hmul : (m : ℝ) • F.val = E.val := by
    change (m : ℝ) • ((m : ℝ)⁻¹ • E.val) = E.val
    rw [smul_smul, mul_inv_cancel₀ hmpos.ne', one_smul]
  have hle : (m : ℝ) • F.val ≤ 1 := hmul ▸ E.le_one
  have hns := effectMeasure_map_nsmul μ m F hle
  have heq : (⟨(m : ℝ) • F.val, hermitian_smul_nonneg (Nat.cast_nonneg m) F.nonneg, hle⟩ : Effect d) =
      E := Effect.ext hmul
  rw [heq] at hns
  have hinv : (m : ℝ)⁻¹ * μ.toFun E = (m : ℝ)⁻¹ * ((m : ℝ) * μ.toFun F) := by rw [hns]
  rw [← mul_assoc, inv_mul_cancel₀ hmpos.ne', one_mul] at hinv
  exact hinv.symm

private theorem effectMeasure_map_rat (μ : EffectMeasure d) (q : ℚ) (hq : 0 ≤ q) (E : Effect d)
    (h : (q : ℝ) • E.val ≤ 1) :
    μ.toFun ⟨(q : ℝ) • E.val, hermitian_smul_nonneg (by exact_mod_cast hq) E.nonneg, h⟩ =
      (q : ℝ) * μ.toFun E := by
  let p : ℕ := q.num.toNat
  let m : ℕ := q.den
  have hm : 0 < m := q.pos
  have hp : (p : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  have hqeq : (q : ℝ) = (p : ℝ) * (m : ℝ)⁻¹ := by
    rw [Rat.cast_def, div_eq_mul_inv]
    have hpR : ((q.num : ℤ) : ℝ) = (p : ℝ) := by exact_mod_cast hp.symm
    rw [hpR]
  let F : Effect d :=
    ⟨(m : ℝ)⁻¹ • E.val,
      hermitian_smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) E.nonneg,
      (hermitian_smul_le_smul_right (inv_le_one_of_one_le₀ (by exact_mod_cast hm)) E.nonneg).trans
        (by simpa using E.le_one)⟩
  have hsmul : (p : ℝ) • F.val = (q : ℝ) • E.val := by
    change (p : ℝ) • ((m : ℝ)⁻¹ • E.val) = (q : ℝ) • E.val
    rw [smul_smul, ← hqeq]
  have hple : (p : ℝ) • F.val ≤ 1 := hsmul ▸ h
  have hns := effectMeasure_map_nsmul μ p F hple
  have heq : (⟨(p : ℝ) • F.val, hermitian_smul_nonneg (Nat.cast_nonneg p) F.nonneg, hple⟩ : Effect d) =
      ⟨(q : ℝ) • E.val, hermitian_smul_nonneg (by exact_mod_cast hq) E.nonneg, h⟩ :=
    Effect.ext hsmul
  rw [heq] at hns
  rw [hns, effectMeasure_map_inv_nat μ m hm E, ← mul_assoc, ← hqeq]

private theorem effectMeasure_map_smul_unit (μ : EffectMeasure d) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (E : Effect d) :
    μ.toFun ⟨α • E.val, hermitian_smul_nonneg h0 E.nonneg,
      (hermitian_smul_le_smul_right h1 E.nonneg).trans (by simpa using E.le_one)⟩ =
      α * μ.toFun E := by
  set Eα : Effect d :=
    ⟨α • E.val, hermitian_smul_nonneg h0 E.nonneg,
      (hermitian_smul_le_smul_right h1 E.nonneg).trans (by simpa using E.le_one)⟩
  rcases h0.eq_or_lt with rfl | h0pos
  · have heq : Eα = Effect.zero := Effect.ext (by simp [Eα, Effect.zero])
    rw [heq, effectMeasure_map_zero]
    simp
  rcases h1.eq_or_lt with rfl | h1lt
  · have heq : Eα = E := Effect.ext (by simp [Eα])
    rw [heq, one_mul]
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    rcases (μ.nonneg E).eq_or_lt with hE0 | hEpos
    · obtain ⟨q, hαq, hq1⟩ := exists_rat_btwn h1lt
      have hq0 : 0 ≤ q := by
        have : (0 : ℝ) ≤ (q : ℝ) := le_of_lt (h0pos.trans hαq)
        exact_mod_cast this
      have hqle : (q : ℝ) • E.val ≤ 1 :=
        (hermitian_smul_le_smul_right hq1.le E.nonneg).trans (by simpa using E.le_one)
      let EqEff : Effect d :=
        ⟨(q : ℝ) • E.val, hermitian_smul_nonneg (by exact_mod_cast hq0) E.nonneg, hqle⟩
      have hmono : μ.toFun Eα ≤ μ.toFun EqEff :=
        effectMeasure_mono μ (hermitian_smul_le_smul_right hαq.le E.nonneg)
      have hqval : μ.toFun EqEff = (q : ℝ) * μ.toFun E :=
        effectMeasure_map_rat μ q hq0 E hqle
      rw [hqval, ← hE0, mul_zero] at hmono
      rw [← hE0, mul_zero] at hgt
      linarith
    · have hdiv : α < μ.toFun Eα / μ.toFun E := (lt_div_iff₀ hEpos).mpr hgt
      have hmin : α < min 1 (μ.toFun Eα / μ.toFun E) := lt_min h1lt hdiv
      obtain ⟨q, hαq, hqmin⟩ := exists_rat_btwn hmin
      have hq1 : (q : ℝ) < 1 := lt_of_lt_of_le hqmin (min_le_left _ _)
      have hqdiv : (q : ℝ) < μ.toFun Eα / μ.toFun E := lt_of_lt_of_le hqmin (min_le_right _ _)
      have hq0 : 0 ≤ q := by
        have : (0 : ℝ) ≤ (q : ℝ) := le_of_lt (h0pos.trans hαq)
        exact_mod_cast this
      have hqle : (q : ℝ) • E.val ≤ 1 :=
        (hermitian_smul_le_smul_right hq1.le E.nonneg).trans (by simpa using E.le_one)
      let EqEff : Effect d :=
        ⟨(q : ℝ) • E.val, hermitian_smul_nonneg (by exact_mod_cast hq0) E.nonneg, hqle⟩
      have hmono : μ.toFun Eα ≤ μ.toFun EqEff :=
        effectMeasure_mono μ (hermitian_smul_le_smul_right hαq.le E.nonneg)
      have hqval : μ.toFun EqEff = (q : ℝ) * μ.toFun E :=
        effectMeasure_map_rat μ q hq0 E hqle
      have hqmul : (q : ℝ) * μ.toFun E < μ.toFun Eα := (lt_div_iff₀ hEpos).mp hqdiv
      linarith
  · by_contra hlt
    push Not at hlt
    have hEpos : 0 < μ.toFun E := by
      by_contra hle0
      push Not at hle0
      have hE0 : μ.toFun E = 0 := le_antisymm hle0 (μ.nonneg E)
      rw [hE0, mul_zero] at hlt
      linarith [μ.nonneg Eα]
    have hdiv : μ.toFun Eα / μ.toFun E < α := (div_lt_iff₀ hEpos).mpr hlt
    have hmax : max 0 (μ.toFun Eα / μ.toFun E) < α := max_lt h0pos hdiv
    obtain ⟨q, hmaxq, hqα⟩ := exists_rat_btwn hmax
    have hq0R : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hmaxq
    have hqdiv : μ.toFun Eα / μ.toFun E < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hmaxq
    have hq0 : 0 ≤ q := by exact_mod_cast hq0R.le
    have hqle : (q : ℝ) • E.val ≤ 1 :=
      (hermitian_smul_le_smul_right hqα.le E.nonneg).trans Eα.le_one
    let EqEff : Effect d := ⟨(q : ℝ) • E.val, hermitian_smul_nonneg hq0R.le E.nonneg, hqle⟩
    have hmono : μ.toFun EqEff ≤ μ.toFun Eα :=
      effectMeasure_mono μ (hermitian_smul_le_smul_right hqα.le E.nonneg)
    have hqval : μ.toFun EqEff = (q : ℝ) * μ.toFun E :=
      effectMeasure_map_rat μ q hq0 E hqle
    have hqmul : μ.toFun Eα < (q : ℝ) * μ.toFun E := (div_lt_iff₀ hEpos).mp hqdiv
    linarith

private theorem effectMeasure_map_smul (μ : EffectMeasure d) (α : ℝ) (h0 : 0 ≤ α) (E : Effect d)
    (h : α • E.val ≤ 1) :
    μ.toFun ⟨α • E.val, hermitian_smul_nonneg h0 E.nonneg, h⟩ = α * μ.toFun E := by
  by_cases h1 : α ≤ 1
  · exact effectMeasure_map_smul_unit μ α h0 h1 E
  · push Not at h1
    have hαpos : 0 < α := zero_lt_one.trans h1
    let F : Effect d := ⟨α • E.val, hermitian_smul_nonneg h0 E.nonneg, h⟩
    have hinv0 : 0 ≤ α⁻¹ := inv_nonneg.mpr h0
    have hinv1 : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1.le
    have hunit := effectMeasure_map_smul_unit μ α⁻¹ hinv0 hinv1 F
    have hFE : α⁻¹ • F.val = E.val := by
      change α⁻¹ • (α • E.val) = E.val
      rw [smul_smul, inv_mul_cancel₀ hαpos.ne', one_smul]
    have heq : (⟨α⁻¹ • F.val, hermitian_smul_nonneg hinv0 F.nonneg,
        (hermitian_smul_le_smul_right hinv1 F.nonneg).trans (by simpa using F.le_one)⟩ : Effect d) =
        E := Effect.ext hFE
    rw [heq] at hunit
    calc μ.toFun F = α * (α⁻¹ * μ.toFun F) := by
          rw [← mul_assoc, mul_inv_cancel₀ hαpos.ne', one_mul]
      _ = α * μ.toFun E := by rw [← hunit]

private def scaleEffect (A : HermitianMat d ℂ) (hA : 0 ≤ A) : Effect d where
  val := (A.trace + 1)⁻¹ • A
  nonneg := hermitian_smul_nonneg (inv_nonneg.mpr (by linarith [HermitianMat.trace_nonneg hA])) hA
  le_one := by
    have htr : 0 ≤ A.trace := HermitianMat.trace_nonneg hA
    have hc : 0 < A.trace + 1 := by linarith
    have hle1 : A ≤ (A.trace + 1) • (1 : HermitianMat d ℂ) :=
      (HermitianMat.le_trace_smul_one hA).trans
        (hermitian_smul_le_smul_right (by linarith) zero_le_one)
    have hle2 := smul_le_smul_of_nonneg_left hle1 (inv_nonneg.mpr hc.le)
    rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hle2
    exact hle2

private def coneVal (μ : EffectMeasure d) (A : HermitianMat d ℂ) (hA : 0 ≤ A) : ℝ :=
  (A.trace + 1) * μ.toFun (scaleEffect A hA)

private theorem coneVal_eq_of_smul (μ : EffectMeasure d) {A : HermitianMat d ℂ} (hA : 0 ≤ A)
    {c : ℝ} (hc : 0 < c) (hce : c⁻¹ • A ≤ 1) :
    coneVal μ A hA = c * μ.toFun ⟨c⁻¹ • A, hermitian_smul_nonneg (inv_nonneg.mpr hc.le) hA, hce⟩ := by
  let a : ℝ := A.trace + 1
  have ha : 0 < a := by linarith [HermitianMat.trace_nonneg hA]
  let M : ℝ := max a c
  have hMpos : 0 < M := lt_of_lt_of_le ha (le_max_left a c)
  have haM : a ≤ M := le_max_left a c
  have hcM : c ≤ M := le_max_right a c
  let E₁ : Effect d := scaleEffect A hA
  let E₂ : Effect d := ⟨c⁻¹ • A, hermitian_smul_nonneg (inv_nonneg.mpr hc.le) hA, hce⟩
  have h1 := effectMeasure_map_smul_unit μ (a / M) (div_nonneg ha.le hMpos.le)
    ((div_le_one hMpos).mpr haM) E₁
  have h2 := effectMeasure_map_smul_unit μ (c / M) (div_nonneg hc.le hMpos.le)
    ((div_le_one hMpos).mpr hcM) E₂
  have hsame : (a / M) • E₁.val = (c / M) • E₂.val := by
    change (a / M) • (a⁻¹ • A) = (c / M) • (c⁻¹ • A)
    rw [smul_smul, smul_smul]
    congr 1
    field_simp [ha.ne', hc.ne', hMpos.ne']
  have heq : (⟨(a / M) • E₁.val, hermitian_smul_nonneg (div_nonneg ha.le hMpos.le) E₁.nonneg,
      (hermitian_smul_le_smul_right ((div_le_one hMpos).mpr haM) E₁.nonneg).trans
        (by simpa using E₁.le_one)⟩ : Effect d) =
      ⟨(c / M) • E₂.val, hermitian_smul_nonneg (div_nonneg hc.le hMpos.le) E₂.nonneg,
      (hermitian_smul_le_smul_right ((div_le_one hMpos).mpr hcM) E₂.nonneg).trans
        (by simpa using E₂.le_one)⟩ := Effect.ext hsame
  rw [heq] at h1
  have h3 : (a / M) * μ.toFun E₁ = (c / M) * μ.toFun E₂ := h1.symm.trans h2
  have h4 : M * ((a / M) * μ.toFun E₁) = M * ((c / M) * μ.toFun E₂) := congrArg (M * ·) h3
  have hL : M * ((a / M) * μ.toFun E₁) = a * μ.toFun E₁ := by
    field_simp [hMpos.ne']
  have hR : M * ((c / M) * μ.toFun E₂) = c * μ.toFun E₂ := by
    field_simp [hMpos.ne']
  rw [hL, hR] at h4
  exact h4

private theorem coneVal_eq_effect (μ : EffectMeasure d) (E : Effect d) :
    coneVal μ E.val E.nonneg = μ.toFun E := by
  have hle : (1 : ℝ)⁻¹ • E.val ≤ 1 := by simpa using E.le_one
  have h := coneVal_eq_of_smul μ E.nonneg zero_lt_one hle
  have heq : (⟨(1 : ℝ)⁻¹ • E.val, hermitian_smul_nonneg (inv_nonneg.mpr zero_le_one) E.nonneg, hle⟩ :
      Effect d) = E := Effect.ext (by simp)
  rw [heq, one_mul] at h
  exact h

private theorem coneVal_nonneg (μ : EffectMeasure d) {A : HermitianMat d ℂ} (hA : 0 ≤ A) :
    0 ≤ coneVal μ A hA :=
  mul_nonneg (by linarith [HermitianMat.trace_nonneg hA]) (μ.nonneg _)

private theorem coneVal_zero (μ : EffectMeasure d) :
    coneVal μ 0 (le_refl 0) = 0 := by
  simpa [Effect.zero] using (coneVal_eq_effect μ (Effect.zero (d := d))).trans (effectMeasure_map_zero μ)

private theorem coneVal_smul (μ : EffectMeasure d) {r : ℝ} (hr : 0 ≤ r) {A : HermitianMat d ℂ}
    (hA : 0 ≤ A) :
    coneVal μ (r • A) (hermitian_smul_nonneg hr hA) = r * coneVal μ A hA := by
  rcases hr.eq_or_lt with rfl | hrpos
  · simp only [zero_smul, zero_mul]
    exact coneVal_zero μ
  · let a : ℝ := A.trace + 1
    have ha : 0 < a := by linarith [HermitianMat.trace_nonneg hA]
    let c : ℝ := r * a
    have hc : 0 < c := mul_pos hrpos ha
    have hsm : c⁻¹ • (r • A) = (scaleEffect A hA).val := by
      change (r * a)⁻¹ • (r • A) = a⁻¹ • A
      rw [smul_smul]
      congr 1
      field_simp [hrpos.ne', ha.ne']
    have hce : c⁻¹ • (r • A) ≤ 1 := hsm ▸ (scaleEffect A hA).le_one
    have h := coneVal_eq_of_smul μ (hermitian_smul_nonneg hr hA) hc hce
    have heq : (⟨c⁻¹ • (r • A),
        hermitian_smul_nonneg (inv_nonneg.mpr hc.le) (hermitian_smul_nonneg hr hA), hce⟩ :
        Effect d) = scaleEffect A hA := Effect.ext hsm
    rw [heq] at h
    change coneVal μ (r • A) (hermitian_smul_nonneg hr hA) = r * (a * μ.toFun (scaleEffect A hA))
    rw [h]
    simp only [c]
    ring

private theorem coneVal_add (μ : EffectMeasure d) {A B : HermitianMat d ℂ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    coneVal μ (A + B) (add_nonneg hA hB) = coneVal μ A hA + coneVal μ B hB := by
  let c : ℝ := A.trace + B.trace + 1
  have htrA : 0 ≤ A.trace := HermitianMat.trace_nonneg hA
  have htrB : 0 ≤ B.trace := HermitianMat.trace_nonneg hB
  have hc : 0 < c := by linarith
  have hABle : A + B ≤ c • (1 : HermitianMat d ℂ) := by
    have h1 := HermitianMat.le_trace_smul_one (add_nonneg hA hB)
    rw [HermitianMat.trace_add] at h1
    exact h1.trans (hermitian_smul_le_smul_right (by linarith) zero_le_one)
  have hAle : A ≤ c • (1 : HermitianMat d ℂ) :=
    (le_add_of_nonneg_right hB).trans hABle
  have hBle : B ≤ c • (1 : HermitianMat d ℂ) :=
    (le_add_of_nonneg_left hA).trans hABle
  have hAc : c⁻¹ • A ≤ 1 := by
    have := smul_le_smul_of_nonneg_left hAle (inv_nonneg.mpr hc.le)
    rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at this
  have hBc : c⁻¹ • B ≤ 1 := by
    have := smul_le_smul_of_nonneg_left hBle (inv_nonneg.mpr hc.le)
    rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at this
  have hABc : c⁻¹ • (A + B) ≤ 1 := by
    have := smul_le_smul_of_nonneg_left hABle (inv_nonneg.mpr hc.le)
    rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at this
  let EA : Effect d := ⟨c⁻¹ • A, hermitian_smul_nonneg (inv_nonneg.mpr hc.le) hA, hAc⟩
  let EB : Effect d := ⟨c⁻¹ • B, hermitian_smul_nonneg (inv_nonneg.mpr hc.le) hB, hBc⟩
  have hsum : EA.val + EB.val = c⁻¹ • (A + B) := (smul_add c⁻¹ A B).symm
  have hsum_le : EA.val + EB.val ≤ 1 := hsum ▸ hABc
  rw [coneVal_eq_of_smul μ (add_nonneg hA hB) hc hABc,
    coneVal_eq_of_smul μ hA hc hAc,
    coneVal_eq_of_smul μ hB hc hBc]
  have heq : (⟨c⁻¹ • (A + B), hermitian_smul_nonneg (inv_nonneg.mpr hc.le) (add_nonneg hA hB),
      hABc⟩ : Effect d) = Effect.add EA EB hsum_le := Effect.ext hsum.symm
  rw [heq, μ.map_add EA EB hsum_le, mul_add]

private def extFun (μ : EffectMeasure d) (A : HermitianMat d ℂ) : ℝ :=
  coneVal μ A⁺ (HermitianMat.posPart_nonneg A) -
    coneVal μ (A⁺ - A) (sub_nonneg.mpr (HermitianMat.posPart_le A))

private theorem extFun_eq_sub (μ : EffectMeasure d) {A P Q : HermitianMat d ℂ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h : A = P - Q) :
    extFun μ A = coneVal μ P hP - coneVal μ Q hQ := by
  have hsum : P + (A⁺ - A) = Q + A⁺ := by
    rw [h]
    abel
  have h1 := coneVal_add μ hP (sub_nonneg.mpr (HermitianMat.posPart_le A))
  have h2 := coneVal_add μ hQ (HermitianMat.posPart_nonneg A)
  have hEq : coneVal μ (P + (A⁺ - A)) (add_nonneg hP (sub_nonneg.mpr (HermitianMat.posPart_le A))) =
      coneVal μ (Q + A⁺) (add_nonneg hQ (HermitianMat.posPart_nonneg A)) := by
    congr 1
  rw [h1, h2] at hEq
  unfold extFun
  linarith

private theorem extFun_nonneg_eq (μ : EffectMeasure d) {A : HermitianMat d ℂ} (hA : 0 ≤ A) :
    extFun μ A = coneVal μ A hA := by
  have h := extFun_eq_sub μ hA (le_refl 0) (sub_zero A).symm
  rw [coneVal_zero, sub_zero] at h
  exact h

private def extLin (μ : EffectMeasure d) : HermitianMat d ℂ →ₗ[ℝ] ℝ where
  toFun := extFun μ
  map_add' A B := by
    have hPA := HermitianMat.posPart_nonneg A
    have hQA := sub_nonneg.mpr (HermitianMat.posPart_le A)
    have hPB := HermitianMat.posPart_nonneg B
    have hQB := sub_nonneg.mpr (HermitianMat.posPart_le B)
    have hdecomp : A + B = (A⁺ + B⁺) - ((A⁺ - A) + (B⁺ - B)) := by abel
    rw [extFun_eq_sub μ (add_nonneg hPA hPB) (add_nonneg hQA hQB) hdecomp,
      coneVal_add μ hPA hPB, coneVal_add μ hQA hQB]
    unfold extFun
    ring
  map_smul' r A := by
    have hP := HermitianMat.posPart_nonneg A
    have hQ := sub_nonneg.mpr (HermitianMat.posPart_le A)
    simp only [RingHom.id_apply, smul_eq_mul]
    by_cases hr : 0 ≤ r
    · have hdecomp : r • A = (r • A⁺) - (r • (A⁺ - A)) := by
        rw [← smul_sub]
        congr 1
        abel
      rw [extFun_eq_sub μ (hermitian_smul_nonneg hr hP) (hermitian_smul_nonneg hr hQ) hdecomp,
        coneVal_smul μ hr hP, coneVal_smul μ hr hQ]
      unfold extFun
      ring
    · push Not at hr
      have hs : 0 ≤ -r := by linarith
      have hdecomp : r • A = ((-r) • (A⁺ - A)) - ((-r) • A⁺) := by
        rw [← smul_sub, neg_smul, ← smul_neg]
        congr 1
        abel
      rw [extFun_eq_sub μ (hermitian_smul_nonneg hs hQ) (hermitian_smul_nonneg hs hP) hdecomp,
        coneVal_smul μ hs hQ, coneVal_smul μ hs hP]
      unfold extFun
      ring

private theorem finiteDimensional_hermitianMat (n : Type*) [Fintype n] [DecidableEq n] :
    FiniteDimensional ℝ (HermitianMat n ℂ) := by
  let f : HermitianMat n ℂ →ₗ[ℝ] Matrix n n ℂ :=
    { toFun := HermitianMat.mat
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective f (fun _ _ h => HermitianMat.ext h)

private theorem riesz_hermitianMat (L : HermitianMat d ℂ →ₗ[ℝ] ℝ) :
    ∃ R : HermitianMat d ℂ, ∀ A : HermitianMat d ℂ, L A = ⟪R, A⟫ := by
  have : FiniteDimensional ℝ (HermitianMat d ℂ) := finiteDimensional_hermitianMat d
  let Φ : HermitianMat d ℂ →ₗ[ℝ] Module.Dual ℝ (HermitianMat d ℂ) :=
    { toFun := HermitianMat.innerₗ
      map_add' := fun A B => by
        ext C
        exact HermitianMat.inner_add_left A B C
      map_smul' := fun r A => by
        ext C
        exact HermitianMat.inner_smul_left A C r }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro A hA
    have h0 : ⟪A, A⟫ = 0 := LinearMap.congr_fun hA A
    exact inner_self_eq_zero.mp h0
  have hrank : Module.finrank ℝ (HermitianMat d ℂ) =
      Module.finrank ℝ (Module.Dual ℝ (HermitianMat d ℂ)) :=
    Subspace.dual_finrank_eq.symm
  obtain ⟨R, hR⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1 hinj L
  exact ⟨R, fun A => (LinearMap.congr_fun hR A).symm⟩

end BuschProof

def bornEffectMeasure {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) :
    EffectMeasure d where
  toFun E := (ρ.M.mat * E.val.mat).trace.re
  nonneg E := HermitianMat.inner_ge_zero ρ.nonneg E.nonneg
  map_one := by
    change (ρ.M.mat * (1 : Matrix d d ℂ)).trace.re = 1
    rw [Matrix.mul_one]
    exact ρ.tr
  map_add E₁ E₂ h := by
    change (ρ.M.mat * (E₁.val.mat + E₂.val.mat)).trace.re =
      (ρ.M.mat * E₁.val.mat).trace.re + (ρ.M.mat * E₂.val.mat).trace.re
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]

theorem busch_born_rule {d : Type*} [Fintype d] [DecidableEq d]
    (μ : EffectMeasure d) :
    ∃! ρ : MState d, ∀ E : Effect d, μ.toFun E = (ρ.M.mat * E.val.mat).trace.re := by
  obtain ⟨R, hR⟩ := riesz_hermitianMat (extLin μ)
  have hR_nonneg : 0 ≤ R := by
    rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨R.H, fun x => ?_⟩
    let P : HermitianMat d ℂ :=
      ⟨Matrix.vecMulVec x (star x), (Matrix.PosSemidef.outer_self_conj x).isHermitian⟩
    have hP : 0 ≤ P := HermitianMat.zero_le_iff.mpr (Matrix.PosSemidef.outer_self_conj x)
    have hre : 0 ≤ (star x ⬝ᵥ R.mat *ᵥ x).re := by
      have h1 : 0 ≤ extLin μ P := by
        change 0 ≤ extFun μ P
        rw [extFun_nonneg_eq μ hP]
        exact coneVal_nonneg μ hP
      rw [hR P, HermitianMat.inner_eq_re_trace] at h1
      have h2 : (R.mat * P.mat).trace = star x ⬝ᵥ R.mat *ᵥ x :=
        trace_mul_vecMulVec R.mat x
      rwa [h2] at h1
    have him : (star x ⬝ᵥ R.mat *ᵥ x).im = 0 := by
      simpa using R.H.im_star_dotProduct_mulVec_self x
    exact Complex.nonneg_iff.mpr ⟨hre, him.symm⟩
  have hR_trace : R.trace = 1 := by
    have h1 : extLin μ (1 : HermitianMat d ℂ) = ⟪R, 1⟫ := hR 1
    rw [HermitianMat.inner_one] at h1
    have h2 : extLin μ (1 : HermitianMat d ℂ) = μ.toFun Effect.one := by
      change extFun μ (Effect.one (d := d)).val = _
      rw [extFun_nonneg_eq μ (Effect.one (d := d)).nonneg, coneVal_eq_effect μ Effect.one]
    rw [← h1, h2, μ.map_one]
  let ρ : MState d := ⟨R, hR_nonneg, hR_trace⟩
  refine ⟨ρ, fun E => ?_, fun σ hσ => ?_⟩
  · have h1 : extLin μ E.val = ⟪R, E.val⟫ := hR E.val
    have h2 : extLin μ E.val = μ.toFun E := by
      change extFun μ E.val = _
      rw [extFun_nonneg_eq μ E.nonneg, coneVal_eq_effect μ E]
    rw [← h2, h1, HermitianMat.inner_eq_re_trace]
  · apply MState.ext
    let D : HermitianMat d ℂ := σ.M - ρ.M
    have hzero_eff : ∀ E : Effect d, ⟪D, E.val⟫ = 0 := fun E => by
      have hρE : μ.toFun E = ⟪ρ.M, E.val⟫ := by
        have h1 : extLin μ E.val = ⟪R, E.val⟫ := hR E.val
        have h2 : extLin μ E.val = μ.toFun E := by
          change extFun μ E.val = _
          rw [extFun_nonneg_eq μ E.nonneg, coneVal_eq_effect μ E]
        rw [← h2, h1]
      have hσE : μ.toFun E = ⟪σ.M, E.val⟫ := hσ E
      rw [HermitianMat.inner_sub_right]
      linarith
    have hzero_pos : ∀ {A : HermitianMat d ℂ}, 0 ≤ A → ⟪D, A⟫ = 0 := fun {A} hA => by
      have hc : (A.trace + 1) ≠ 0 := by linarith [HermitianMat.trace_nonneg hA]
      have hsc : A = (A.trace + 1) • (scaleEffect A hA).val := by
        change A = (A.trace + 1) • ((A.trace + 1)⁻¹ • A)
        rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
      rw [hsc, HermitianMat.inner_smul_right, hzero_eff (scaleEffect A hA), mul_zero]
    have hDD : ⟪D, D⟫ = 0 := by
      have hdecomp : D = D⁺ - (D⁺ - D) := by abel
      conv_rhs => rw [← sub_self (0 : ℝ)]
      calc ⟪D, D⟫ = ⟪D, D⁺ - (D⁺ - D)⟫ := by conv_lhs => rhs; rw [hdecomp]
        _ = ⟪D, D⁺⟫ - ⟪D, D⁺ - D⟫ := HermitianMat.inner_sub_left D D⁺ (D⁺ - D)
        _ = 0 - 0 := by
            rw [hzero_pos (HermitianMat.posPart_nonneg D),
              hzero_pos (sub_nonneg.mpr (HermitianMat.posPart_le D))]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hDD)

theorem busch_born_rule_dim_ge_two (n : ℕ) (μ : EffectMeasure (Fin (n + 2))) :
    ∃! ρ : MState (Fin (n + 2)),
      ∀ E : Effect (Fin (n + 2)), μ.toFun E = (ρ.M.mat * E.val.mat).trace.re :=
  busch_born_rule μ

theorem busch_bijection {d : Type*} [Fintype d] [DecidableEq d] :
    Function.Bijective (bornEffectMeasure (d := d)) := by
  constructor
  · intro ρ₁ ρ₂ h
    obtain ⟨ρ, _, huniq⟩ := busch_born_rule (bornEffectMeasure ρ₁)
    have h1 : ρ₁ = ρ := huniq ρ₁ (fun _ => rfl)
    have h2 : ρ₂ = ρ := huniq ρ₂ (fun E => congrFun (congrArg EffectMeasure.toFun h) E)
    exact h1.trans h2.symm
  · intro μ
    obtain ⟨ρ, hρ, _⟩ := busch_born_rule μ
    refine ⟨ρ, EffectMeasure.ext fun E => (hρ E).symm⟩

theorem effectMeasure_fin_zero_isEmpty : IsEmpty (EffectMeasure (Fin 0)) := by
  refine ⟨fun μ => ?_⟩
  have h01 : (Effect.zero (d := Fin 0)) = Effect.one :=
    Effect.ext (HermitianMat.ext (by ext i; exact Fin.elim0 i))
  have h0 := effectMeasure_map_zero μ
  rw [h01, μ.map_one] at h0
  linarith

section QubitWitnessAndNegativeCheck

private def qubitCoherentMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(3 / 4 : ℂ), (1 / 4 : ℂ); (1 / 4 : ℂ), (1 / 4 : ℂ)]

private theorem qubitCoherentMatrix_isHermitian : qubitCoherentMatrix.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qubitCoherentMatrix, Matrix.conjTranspose_apply]

private theorem qubitCoherentMatrix_posSemidef : qubitCoherentMatrix.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨qubitCoherentMatrix_isHermitian, fun x => ?_⟩
  have hid : star x ⬝ᵥ qubitCoherentMatrix *ᵥ x =
      ((1 / 2 : ℝ) : ℂ) * (star (x 0) * x 0) +
        ((1 / 4 : ℝ) : ℂ) * (star (x 0 + x 1) * (x 0 + x 1)) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, qubitCoherentMatrix,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Pi.star_apply, star_add, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  rw [hid]
  exact add_nonneg
    (mul_nonneg (Complex.zero_le_real.mpr (by norm_num)) (star_mul_self_nonneg (x 0)))
    (mul_nonneg (Complex.zero_le_real.mpr (by norm_num)) (star_mul_self_nonneg (x 0 + x 1)))

def qubitCoherentState : MState (Fin 2) where
  M := ⟨qubitCoherentMatrix, qubitCoherentMatrix_isHermitian⟩
  nonneg := HermitianMat.zero_le_iff.mpr qubitCoherentMatrix_posSemidef
  tr := by
    change qubitCoherentMatrix.trace.re = 1
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, qubitCoherentMatrix,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.add_re]
    norm_num

private def qubitPlusMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 / 2 : ℂ), (1 / 2 : ℂ); (1 / 2 : ℂ), (1 / 2 : ℂ)]

private theorem qubitPlusMatrix_isHermitian : qubitPlusMatrix.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qubitPlusMatrix, Matrix.conjTranspose_apply]

private def qubitPlusHerm : HermitianMat (Fin 2) ℂ :=
  ⟨qubitPlusMatrix, qubitPlusMatrix_isHermitian⟩

def qubitPlusEffect : Effect (Fin 2) where
  val := qubitPlusHerm
  nonneg := by
    rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨qubitPlusMatrix_isHermitian, fun x => ?_⟩
    have hid : star x ⬝ᵥ qubitPlusMatrix *ᵥ x =
        ((1 / 2 : ℝ) : ℂ) * (star (x 0 + x 1) * (x 0 + x 1)) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, qubitPlusMatrix,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.star_apply, star_add, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    change 0 ≤ star x ⬝ᵥ qubitPlusMatrix *ᵥ x
    rw [hid]
    exact mul_nonneg (Complex.zero_le_real.mpr (by norm_num)) (star_mul_self_nonneg (x 0 + x 1))
  le_one := by
    rw [HermitianMat.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one.sub qubitPlusMatrix_isHermitian, fun x => ?_⟩
    have hid : star x ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) - qubitPlusMatrix) *ᵥ x =
        ((1 / 2 : ℝ) : ℂ) * (star (x 0 - x 1) * (x 0 - x 1)) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply,
        qubitPlusMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.star_apply, star_sub,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      norm_num
      ring
    change 0 ≤ star x ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) - qubitPlusMatrix) *ᵥ x
    rw [hid]
    exact mul_nonneg (Complex.zero_le_real.mpr (by norm_num)) (star_mul_self_nonneg (x 0 - x 1))

theorem qubit_busch_positive_witness :
    ∃ (μ : EffectMeasure (Fin 2)) (ρ : MState (Fin 2)),
      (∀ E : Effect (Fin 2), μ.toFun E = (ρ.M.mat * E.val.mat).trace.re) ∧
      (∀ σ : MState (Fin 2), (∀ E : Effect (Fin 2), μ.toFun E = (σ.M.mat * E.val.mat).trace.re) →
        σ = ρ) ∧
      ρ.M.mat 0 1 ≠ 0 ∧
      ρ.M.mat 0 0 ≠ ρ.M.mat 1 1 ∧
      μ.toFun qubitPlusEffect = 3 / 4 := by
  let μ : EffectMeasure (Fin 2) := bornEffectMeasure qubitCoherentState
  obtain ⟨ρ, hρ, huniq⟩ := busch_born_rule μ
  have heq : ρ = qubitCoherentState := (huniq qubitCoherentState (fun _ => rfl)).symm
  refine ⟨μ, ρ, hρ, huniq, ?_, ?_, ?_⟩
  · rw [heq]
    change (1 / 4 : ℂ) ≠ 0
    norm_num
  · rw [heq]
    change (3 / 4 : ℂ) ≠ (1 / 4 : ℂ)
    norm_num
  · change (qubitCoherentMatrix * qubitPlusMatrix).trace.re = 3 / 4
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      qubitCoherentMatrix, qubitPlusMatrix, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.add_re, Complex.mul_re]
    norm_num

def squaredTraceFunctional (E : Effect (Fin 2)) : ℝ :=
  ((1 / 2 : ℝ) * E.val.trace) ^ 2

private def halfIdentityEffect : Effect (Fin 2) where
  val := (1 / 2 : ℝ) • (1 : HermitianMat (Fin 2) ℂ)
  nonneg := hermitian_smul_nonneg (by norm_num) zero_le_one
  le_one := by
    have h := hermitian_smul_le_smul_right (r := (1 / 2 : ℝ)) (s := 1) (by norm_num)
      (zero_le_one : (0 : HermitianMat (Fin 2) ℂ) ≤ 1)
    simpa using h

theorem nonadditive_breaks_born_rule :
    (∀ E : Effect (Fin 2), 0 ≤ squaredTraceFunctional E) ∧
    squaredTraceFunctional Effect.zero = 0 ∧
    squaredTraceFunctional Effect.one = 1 ∧
    (∀ E₁ E₂ : Effect (Fin 2), E₁.val ≤ E₂.val →
      squaredTraceFunctional E₁ ≤ squaredTraceFunctional E₂) ∧
    (∀ E : Effect (Fin 2), squaredTraceFunctional E ≤ 1) ∧
    (¬ ∃ ρ : MState (Fin 2), ∀ E : Effect (Fin 2),
      squaredTraceFunctional E = (ρ.M.mat * E.val.mat).trace.re) ∧
    (¬ ∃ L : HermitianMat (Fin 2) ℂ →ₗ[ℝ] ℝ, ∀ E : Effect (Fin 2),
      squaredTraceFunctional E = L E.val) := by
  have hzero : squaredTraceFunctional Effect.zero = 0 := by
    simp [squaredTraceFunctional, Effect.zero]
  have hone : squaredTraceFunctional Effect.one = 1 := by
    simp [squaredTraceFunctional, Effect.one]
  have hmono : ∀ E₁ E₂ : Effect (Fin 2), E₁.val ≤ E₂.val →
      squaredTraceFunctional E₁ ≤ squaredTraceFunctional E₂ := by
    intro E₁ E₂ hle
    have htr : E₁.val.trace ≤ E₂.val.trace := by
      have h0 : 0 ≤ (E₂.val - E₁.val).trace := HermitianMat.trace_nonneg (sub_nonneg.mpr hle)
      rw [HermitianMat.trace_sub] at h0
      linarith
    have hnn1 : 0 ≤ (1 / 2 : ℝ) * E₁.val.trace :=
      mul_nonneg (by norm_num) (HermitianMat.trace_nonneg E₁.nonneg)
    have hnn2 : 0 ≤ (1 / 2 : ℝ) * E₂.val.trace :=
      mul_nonneg (by norm_num) (HermitianMat.trace_nonneg E₂.nonneg)
    have hhalf : (1 / 2 : ℝ) * E₁.val.trace ≤ (1 / 2 : ℝ) * E₂.val.trace := by linarith
    unfold squaredTraceFunctional
    nlinarith
  have hhalf_val : squaredTraceFunctional halfIdentityEffect = 1 / 4 := by
    simp only [squaredTraceFunctional, halfIdentityEffect, HermitianMat.trace_smul,
      HermitianMat.trace_one, Fintype.card_fin, Nat.cast_ofNat]
    norm_num
  refine ⟨fun E => sq_nonneg _, hzero, hone, hmono,
    fun E => (hmono E Effect.one E.le_one).trans hone.le, ?_, ?_⟩
  · rintro ⟨ρ, hρ⟩
    have h1 := hρ halfIdentityEffect
    rw [hhalf_val] at h1
    have h2 : (ρ.M.mat * halfIdentityEffect.val.mat).trace.re = 1 / 2 := by
      change (ρ.M.mat * (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))).trace.re = 1 / 2
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
        Complex.re_ofReal_mul, ← HermitianMat.trace_eq_re_trace, ρ.tr]
      norm_num
    linarith
  · rintro ⟨L, hL⟩
    have h1 := hL Effect.one
    have h2 := hL halfIdentityEffect
    rw [hone] at h1
    rw [hhalf_val] at h2
    have h3 : L halfIdentityEffect.val = (1 / 2 : ℝ) * L Effect.one.val := by
      change L ((1 / 2 : ℝ) • (1 : HermitianMat (Fin 2) ℂ)) = _
      rw [map_smul, smul_eq_mul]
      rfl
    linarith

end QubitWitnessAndNegativeCheck

assert_no_sorry busch_born_rule
assert_no_sorry busch_born_rule_dim_ge_two
assert_no_sorry busch_bijection
assert_no_sorry effectMeasure_fin_zero_isEmpty
assert_no_sorry qubit_busch_positive_witness
assert_no_sorry nonadditive_breaks_born_rule

assert_pure_kernel busch_born_rule
assert_pure_kernel busch_born_rule_dim_ge_two
assert_pure_kernel busch_bijection
assert_pure_kernel effectMeasure_fin_zero_isEmpty
assert_pure_kernel qubit_busch_positive_witness
assert_pure_kernel nonadditive_breaks_born_rule

assert_statement_coupled busch_born_rule [Effect, EffectMeasure, MState]
assert_statement_coupled busch_born_rule_dim_ge_two [Effect, EffectMeasure, MState]
assert_statement_coupled busch_bijection [bornEffectMeasure, EffectMeasure, MState]
assert_statement_coupled effectMeasure_fin_zero_isEmpty [EffectMeasure]
assert_statement_coupled qubit_busch_positive_witness [Effect, EffectMeasure, MState, qubitPlusEffect]
assert_statement_coupled nonadditive_breaks_born_rule [Effect, MState, squaredTraceFunctional]

end PhysProof.ItFromBit
