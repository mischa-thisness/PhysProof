import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Holographic Declarative Memory (convolution algebra + fan law) — Holographic Declarative Memory (Kelly & Reitter, AAAI FS-17-05; Kelly, Kwok & West 2015). -/

set_option linter.style.longLine false

namespace PhysProof.Cognition

open Finset

noncomputable def circConv {n : ℕ} [NeZero n] (f g : ZMod n → ℝ) : ZMod n → ℝ :=
  fun i => ∑ j : ZMod n, f j * g (i - j)

@[inherit_doc] scoped infixl:70 " ⊛ " => circConv

theorem circConv_comm {n : ℕ} [NeZero n] (f g : ZMod n → ℝ) : f ⊛ g = g ⊛ f := by
  funext i
  refine Fintype.sum_equiv (Equiv.subLeft i) _ _ (fun j => ?_)
  simp only [Equiv.subLeft_apply]
  have h : i - (i - j) = j := by ring
  rw [h]; ring

theorem circConv_assoc {n : ℕ} [NeZero n] (f g h : ZMod n → ℝ) :
    (f ⊛ g) ⊛ h = f ⊛ (g ⊛ h) := by
  funext i
  simp only [circConv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Fintype.sum_equiv (Equiv.subRight j) _ _ (fun k => ?_)
  simp only [Equiv.subRight_apply]
  have hidx : i - j - (k - j) = i - k := by ring
  rw [hidx]; ring

theorem circConv_add_right {n : ℕ} [NeZero n] (f g h : ZMod n → ℝ) :
    f ⊛ (g + h) = f ⊛ g + f ⊛ h := by
  funext i
  simp only [circConv, Pi.add_apply, mul_add]
  exact Finset.sum_add_distrib

theorem circConv_add_left {n : ℕ} [NeZero n] (f g h : ZMod n → ℝ) :
    (f + g) ⊛ h = f ⊛ h + g ⊛ h := by
  funext i
  simp only [circConv, Pi.add_apply, add_mul]
  exact Finset.sum_add_distrib

theorem circConv_smul_right {n : ℕ} [NeZero n] (c : ℝ) (f g : ZMod n → ℝ) :
    f ⊛ (c • g) = c • (f ⊛ g) := by
  funext i
  simp only [circConv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

noncomputable def kdelta {n : ℕ} [NeZero n] (a : ZMod n) : ZMod n → ℝ :=
  fun i => if i = a then 1 else 0

theorem circConv_delta_left {n : ℕ} [NeZero n] (f : ZMod n → ℝ) :
    (kdelta 0) ⊛ f = f := by
  funext i
  simp only [circConv, kdelta]
  rw [Finset.sum_eq_single (0 : ZMod n)]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem circConv_zero_right {n : ℕ} [NeZero n] (f : ZMod n → ℝ) :
    f ⊛ (0 : ZMod n → ℝ) = 0 := by
  funext i; simp [circConv]

theorem circConv_conflates_roles {n : ℕ} [NeZero n] (x r y : ZMod n → ℝ) :
    (x ⊛ r) ⊛ y = (y ⊛ r) ⊛ x :=
  calc (x ⊛ r) ⊛ y = y ⊛ (x ⊛ r)   := circConv_comm _ _
    _              = (y ⊛ x) ⊛ r   := (circConv_assoc _ _ _).symm
    _              = (x ⊛ y) ⊛ r   := by rw [circConv_comm y x]
    _              = x ⊛ (y ⊛ r)   := circConv_assoc _ _ _
    _              = (y ⊛ r) ⊛ x   := circConv_comm _ _

theorem circConv_no_roleSensitive_pair {n : ℕ} [NeZero n] :
    ¬ ∃ x r y : ZMod n → ℝ, (x ⊛ r) ⊛ y ≠ (y ⊛ r) ⊛ x := by
  rintro ⟨x, r, y, hne⟩
  exact hne (circConv_conflates_roles x r y)

section Retrieval

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def cueCosine (x y : V) : ℝ := inner ℝ x y / (‖x‖ * ‖y‖)

noncomputable def memoryVector {f : ℕ} (v : Fin f → ℝ) (q : Fin f → V) : V :=
  ∑ i, v i • q i

theorem inner_memoryVector_cue {f : ℕ} {q : Fin f → V} (hq : Orthonormal ℝ q)
    (v : Fin f → ℝ) (k : Fin f) :
    inner ℝ (memoryVector v q) (q k) = v k := by
  simpa [memoryVector] using hq.inner_left_fintype v k

theorem norm_memoryVector_sq {f : ℕ} {q : Fin f → V} (hq : Orthonormal ℝ q)
    (v : Fin f → ℝ) :
    ‖memoryVector v q‖ ^ 2 = ∑ i, (v i) ^ 2 := by
  have h := hq.inner_sum v v Finset.univ
  simp only [starRingEnd_apply, star_trivial] at h
  have h2 : inner ℝ (memoryVector v q) (memoryVector v q) = ∑ i, (v i) ^ 2 := by
    simpa [memoryVector, sq] using h
  rw [← real_inner_self_eq_norm_sq]
  exact h2

theorem norm_memoryVector {f : ℕ} {q : Fin f → V} (hq : Orthonormal ℝ q)
    (v : Fin f → ℝ) :
    ‖memoryVector v q‖ = Real.sqrt (∑ i, (v i) ^ 2) := by
  rw [← norm_memoryVector_sq hq v, Real.sqrt_sq (norm_nonneg _)]

theorem fan_cosine_law {f : ℕ} {q : Fin f → V} (hq : Orthonormal ℝ q)
    (v : Fin f → ℝ) (k : Fin f) :
    cueCosine (memoryVector v q) (q k) = v k / Real.sqrt (∑ i, (v i) ^ 2) := by
  rw [cueCosine, inner_memoryVector_cue hq, norm_memoryVector hq, hq.1 k]
  simp

theorem fan_cosine_uniform {f : ℕ} {q : Fin f → V} (hq : Orthonormal ℝ q)
    (k : Fin f) :
    cueCosine (memoryVector (fun _ => (1 : ℝ)) q) (q k)
      = 1 / Real.sqrt (f : ℝ) := by
  have hsum : ∑ _i : Fin f, ((1 : ℝ)) ^ 2 = (f : ℝ) := by simp
  rw [fan_cosine_law hq _ k, hsum]

theorem fan_cosine_strictAnti {f g : ℕ} (hf : 0 < f) (hfg : f < g) :
    1 / Real.sqrt (g : ℝ) < 1 / Real.sqrt (f : ℝ) := by
  have hfpos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr hf
  have hlt : (f : ℝ) < (g : ℝ) := Nat.cast_lt.mpr hfg
  have hsf : 0 < Real.sqrt (f : ℝ) := Real.sqrt_pos.mpr hfpos
  have hsg : Real.sqrt (f : ℝ) < Real.sqrt (g : ℝ) :=
    Real.sqrt_lt_sqrt (le_of_lt hfpos) hlt
  exact one_div_lt_one_div_of_lt hsf hsg

end Retrieval

noncomputable def activationOfCosine (C : ℝ) : ℝ := Real.log (C ^ 2 / (1 - C ^ 2))

noncomputable def retrievalTime (F A : ℝ) : ℝ := F * Real.exp (-A)

theorem fan_cosine_sq {f : ℕ} (hf : 0 < f) :
    (1 / Real.sqrt (f : ℝ)) ^ 2 = 1 / (f : ℝ) := by
  have hfpos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr hf
  rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hfpos)]

theorem hdm_retrievalTime_linear_in_fan (F : ℝ) {f : ℕ} (hf : 1 < f) :
    retrievalTime F (activationOfCosine (1 / Real.sqrt (f : ℝ))) = F * ((f : ℝ) - 1) := by
  have hf0 : 0 < f := lt_trans Nat.zero_lt_one hf
  have hfpos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr hf0
  have hfgt : (1 : ℝ) < (f : ℝ) := by exact_mod_cast hf
  have hsub : (0 : ℝ) < (f : ℝ) - 1 := by linarith
  have hne : (f : ℝ) ≠ 0 := ne_of_gt hfpos
  have hne1 : (f : ℝ) - 1 ≠ 0 := ne_of_gt hsub
  have hC : (1 / Real.sqrt (f : ℝ)) ^ 2 = 1 / (f : ℝ) := fan_cosine_sq hf0
  have hodds : (1 / Real.sqrt (f : ℝ)) ^ 2 / (1 - (1 / Real.sqrt (f : ℝ)) ^ 2)
      = ((f : ℝ) - 1)⁻¹ := by
    rw [hC]; field_simp
  rw [retrievalTime, activationOfCosine, hodds, Real.log_inv, neg_neg,
    Real.exp_log hsub]

example (f g h : ZMod 256 → ℝ) :
    f ⊛ g = g ⊛ f ∧ (f ⊛ g) ⊛ h = f ⊛ (g ⊛ h) ∧ (kdelta 0) ⊛ f = f :=
  ⟨circConv_comm f g, circConv_assoc f g h, circConv_delta_left f⟩

example : 1 / Real.sqrt (3 : ℝ) < 1 / Real.sqrt (2 : ℝ) :=
  fan_cosine_strictAnti (by norm_num) (by norm_num)

example (F : ℝ) :
    retrievalTime F (activationOfCosine (1 / Real.sqrt ((2 : ℕ) : ℝ))) = F * 1 ∧
    retrievalTime F (activationOfCosine (1 / Real.sqrt ((3 : ℕ) : ℝ))) = F * 2 := by
  refine ⟨?_, ?_⟩
  · rw [hdm_retrievalTime_linear_in_fan F (f := 2) (by norm_num)]; norm_num
  · rw [hdm_retrievalTime_linear_in_fan F (f := 3) (by norm_num)]; norm_num

end PhysProof.Cognition

namespace PhysProof.Cognition
assert_no_sorry circConv_comm
assert_no_sorry circConv_assoc
assert_no_sorry circConv_delta_left
assert_no_sorry circConv_conflates_roles
assert_no_sorry circConv_no_roleSensitive_pair
assert_pure_kernel circConv_conflates_roles
assert_pure_kernel circConv_no_roleSensitive_pair
assert_no_sorry fan_cosine_law
assert_no_sorry fan_cosine_uniform
assert_no_sorry fan_cosine_strictAnti
assert_no_sorry hdm_retrievalTime_linear_in_fan
assert_pure_kernel circConv_comm
assert_pure_kernel circConv_assoc
assert_pure_kernel fan_cosine_law
assert_pure_kernel fan_cosine_strictAnti
assert_pure_kernel hdm_retrievalTime_linear_in_fan
end PhysProof.Cognition
