import PhysProof.Foundations.ItFromBit.YesNoQuestions
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! N bits give at most N answers — If states reflect through a centre with ratio 2^N - 1, no single reading returns more than N stored bits; no shared entanglement. N classical bits obey it; balls and cubes obey it with N = 1. -/

namespace PhysProof.ItFromBit

open Finset

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def StateSpace.ReflectsThrough (S : StateSpace V) (c : S.states) (lam : ℝ) : Prop :=
  0 ≤ lam ∧ ∀ ω : S.states, ∃ ω' : S.states, (1 + lam) • (c : V) = (ω : V) + lam • (ω' : V)

theorem Question.yes_le_of_reflects {S : StateSpace V} {c : S.states} {lam : ℝ}
    (h : S.ReflectsThrough c lam) (q : Question S) (ω : S.states) :
    q.yes ω ≤ (1 + lam) * q.yes c := by
  obtain ⟨hl, h⟩ := h
  obtain ⟨ω', hω'⟩ := h ω
  have hpos : 0 < 1 + lam := by linarith
  have hab : 1 / (1 + lam) + lam / (1 + lam) = 1 := by field_simp
  have hc : c = S.mix ω ω' (1 / (1 + lam)) (lam / (1 + lam)) (by positivity) (by positivity)
      hab := by
    apply Subtype.ext
    have : (c : V) = (1 + lam)⁻¹ • ((1 + lam) • (c : V)) := by
      rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    rw [this, hω', smul_add, smul_smul]
    simp only [StateSpace.mix, div_eq_inv_mul, mul_one]
  rw [hc, q.yes_mix]
  have : (1 + lam) * (1 / (1 + lam) * q.yes ω + lam / (1 + lam) * q.yes ω')
      = q.yes ω + lam * q.yes ω' := by field_simp
  rw [this]
  linarith [mul_nonneg hl (q.nonneg ω')]

theorem Measurement.sum_correct_le {S : StateSpace V} {c : S.states} {lam : ℝ}
    (h : S.ReflectsThrough c lam) {ι : Type*} [Fintype ι] (M : Measurement S ι)
    (store : ι → S.states) : ∑ i, (M.ask i).yes (store i) ≤ 1 + lam :=
  calc ∑ i, (M.ask i).yes (store i) ≤ ∑ i, (1 + lam) * (M.ask i).yes c :=
        sum_le_sum fun i _ => (M.ask i).yes_le_of_reflects h (store i)
    _ = 1 + lam := by rw [← mul_sum, M.total, mul_one]

def StateSpace.ReflectsWithBits (S : StateSpace V) (N : ℕ) : Prop :=
  ∃ c, S.ReflectsThrough c (2 ^ N - 1)

def StateSpace.HoldsBits (S : StateSpace V) (N : ℕ) : Prop :=
  ∃ (M : Measurement S (Fin N → Bool)) (store : (Fin N → Bool) → S.states), M.Identifies store

theorem StateSpace.ReflectsWithBits.chance_le {S : StateSpace V} {N : ℕ}
    (h : S.ReflectsWithBits N) {K : ℕ} (M : Measurement S (Fin K → Bool))
    (store : (Fin K → Bool) → S.states) :
    (∑ x, (M.ask x).yes (store x)) / 2 ^ K ≤ 2 ^ N / 2 ^ K := by
  obtain ⟨c, hc⟩ := h
  have := M.sum_correct_le hc store
  gcongr
  linarith

theorem StateSpace.ReflectsWithBits.answers_le {S : StateSpace V} {N K : ℕ}
    (h : S.ReflectsWithBits N) (hK : S.HoldsBits K) : K ≤ N := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨M, store, hM⟩ := hK
  have h1 := M.sum_correct_le hc store
  have h2 : ∑ x : Fin K → Bool, (M.ask x).yes (store x) = 2 ^ K := by
    rw [sum_congr rfl fun x _ => hM x]
    simp
  rw [h2] at h1
  have h3 : (2 : ℝ) ^ K ≤ 2 ^ N := by linarith
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h3

theorem StateSpace.holdsBits_one {S : StateSpace V} (q : Question S) (ω ω' : S.states)
    (h1 : q.yes ω = 1) (h0 : q.yes ω' = 0) : S.HoldsBits 1 := by
  refine ⟨⟨fun x => if x 0 then q else q.negate, fun τ => ?_⟩, fun x => if x 0 then ω else ω',
    fun x => ?_⟩
  · rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
    simp [Question.negate]
  · cases h : x 0 <;> simp [h, h0, h1, Question.negate]

def classical (ι : Type*) [Fintype ι] [Nonempty ι] : StateSpace (ι → ℝ) where
  states := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}
  convex p hp q hq a b ha hb hab := by
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hp.2, hq.2,
      mul_one, hab]
  nonempty := by
    classical
    exact ⟨Pi.single (Classical.arbitrary ι) 1, Pi.single_nonneg.2 zero_le_one, by simp⟩

section Classical

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem classical_reflects :
    ∃ c, (classical ι).ReflectsThrough c (Fintype.card ι - 1) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine ⟨⟨fun _ => (Fintype.card ι : ℝ)⁻¹, fun _ => by positivity, by simp⟩, by linarith,
    fun ω => ?_⟩
  obtain ⟨p, hp0, hp1⟩ := ω
  rcases h1.eq_or_lt with he | hlt
  · refine ⟨⟨p, hp0, hp1⟩, ?_⟩
    funext i
    have hcard : Fintype.card ι = 1 := by exact_mod_cast he.symm
    obtain ⟨j, hj⟩ := Fintype.card_eq_one_iff.1 hcard
    have : ∑ k, p k = p i := by
      rw [Fintype.sum_eq_single i fun k hk => absurd ((hj k).trans (hj i).symm) hk]
    simp [← he, ← this, hp1]
  · have hd : (0 : ℝ) < Fintype.card ι - 1 := by linarith
    refine ⟨⟨fun i => (1 - p i) / (Fintype.card ι - 1), fun i => div_nonneg ?_ hd.le, ?_⟩, ?_⟩
    · have : p i ≤ ∑ k, p k := single_le_sum (fun k _ => hp0 k) (mem_univ i)
      linarith
    · rw [← sum_div, sum_sub_distrib, hp1]
      simp [div_self hd.ne']
    · funext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      field_simp
      ring

def classicalReading (ι : Type*) [Fintype ι] [Nonempty ι] : Measurement (classical ι) ι where
  ask i :=
    { yes := fun ω => (ω : ι → ℝ) i
      nonneg := fun ω => ω.2.1 i
      le_one := fun ω => by
        rw [← ω.2.2]
        exact single_le_sum (fun k _ => ω.2.1 k) (mem_univ i)
      yes_mix := fun _ _ _ _ _ _ _ => rfl }
  total ω := ω.2.2

theorem classical_identifies : ∃ store, (classicalReading ι).Identifies store := by
  classical
  exact ⟨fun i => ⟨Pi.single i 1, Pi.single_nonneg.2 zero_le_one, by simp⟩,
    fun i => by simp [classicalReading]⟩

end Classical

theorem classical_reflectsWithBits (N : ℕ) : (classical (Fin N → Bool)).ReflectsWithBits N := by
  obtain ⟨c, hc⟩ := classical_reflects (ι := Fin N → Bool)
  exact ⟨c, by simpa using hc⟩

theorem classical_holdsBits (N : ℕ) : (classical (Fin N → Bool)).HoldsBits N :=
  ⟨classicalReading _, classical_identifies⟩

theorem classical_isGreatest (N : ℕ) : IsGreatest {K | (classical (Fin N → Bool)).HoldsBits K} N :=
  ⟨classical_holdsBits N, fun _ hK => (classical_reflectsWithBits N).answers_le hK⟩

noncomputable def ball (k : ℕ) : StateSpace (EuclideanSpace ℝ (Fin k)) where
  states := Metric.closedBall 0 1
  convex := convex_closedBall 0 1
  nonempty := ⟨0, by simp⟩

def cube (k : ℕ) : StateSpace (Fin k → ℝ) where
  states := Set.Icc (-1) 1
  convex := convex_Icc _ _
  nonempty := ⟨0, by constructor <;> intro i <;> simp⟩

theorem ball_reflectsWithBits (k : ℕ) : (ball k).ReflectsWithBits 1 := by
  refine ⟨⟨0, by simp [ball]⟩, by norm_num, fun ω => ⟨⟨-ω, ?_⟩, ?_⟩⟩
  · have := ω.2
    simpa [ball] using this
  · norm_num

theorem cube_reflectsWithBits (k : ℕ) : (cube k).ReflectsWithBits 1 := by
  refine ⟨⟨0, by constructor <;> intro i <;> simp⟩, by norm_num, fun ω => ⟨⟨-ω, ?_⟩, ?_⟩⟩
  · have := ω.2
    exact ⟨neg_le_neg this.2, by simpa using neg_le_neg this.1⟩
  · norm_num

noncomputable def axisQuestion {k : ℕ} (a : Fin k) : Question (ball k) where
  yes ω := (1 + (ω : EuclideanSpace ℝ (Fin k)) a) / 2
  nonneg ω := by
    have h2 : ‖(ω : EuclideanSpace ℝ (Fin k))‖ ≤ 1 := by simpa [ball] using ω.2
    have h3 : |(ω : EuclideanSpace ℝ (Fin k)) a| ≤ 1 := (PiLp.norm_apply_le _ a).trans h2
    linarith [(abs_le.1 h3).1]
  le_one ω := by
    have h2 : ‖(ω : EuclideanSpace ℝ (Fin k))‖ ≤ 1 := by simpa [ball] using ω.2
    have h3 : |(ω : EuclideanSpace ℝ (Fin k)) a| ≤ 1 := (PiLp.norm_apply_le _ a).trans h2
    linarith [(abs_le.1 h3).2]
  yes_mix ω ω' a b ha hb hab := by
    simp only [StateSpace.mix, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -hab / 2

noncomputable def cubeQuestion {k : ℕ} (a : Fin k) : Question (cube k) where
  yes ω := (1 + (ω : Fin k → ℝ) a) / 2
  nonneg ω := by
    have := ω.2.1 a
    simp only [Pi.neg_apply, Pi.one_apply] at this
    linarith
  le_one ω := by
    have := ω.2.2 a
    simp only [Pi.one_apply] at this
    linarith
  yes_mix ω ω' a b ha hb hab := by
    simp only [StateSpace.mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -hab / 2

theorem ball_holdsBits {k : ℕ} (hk : 0 < k) : (ball k).HoldsBits 1 := by
  refine StateSpace.holdsBits_one (axisQuestion ⟨0, hk⟩)
    ⟨EuclideanSpace.single ⟨0, hk⟩ 1, mem_closedBall_zero_iff.2 (by simp)⟩
    ⟨-EuclideanSpace.single ⟨0, hk⟩ 1, mem_closedBall_zero_iff.2 (by simp)⟩ ?_ ?_ <;>
  simp [axisQuestion]

theorem ball_isGreatest {k : ℕ} (hk : 0 < k) : IsGreatest {K | (ball k).HoldsBits K} 1 :=
  ⟨ball_holdsBits hk, fun _ hK => (ball_reflectsWithBits k).answers_le hK⟩

theorem cube_holdsBits {k : ℕ} (hk : 0 < k) : (cube k).HoldsBits 1 := by
  refine StateSpace.holdsBits_one (cubeQuestion ⟨0, hk⟩)
    ⟨1, fun i => by simp, le_rfl⟩ ⟨-1, le_rfl, fun i => by simp⟩ ?_ ?_ <;>
  simp [cubeQuestion]

end PhysProof.ItFromBit
