import PhysProof.Targets.TheoryCerts.Contract
import PhysProof.Targets.TheoryCerts.UvZPrimeLeptoquark.Cert
import PhysProof.QuantumInfo.Prob
import Mathlib.Analysis.Complex.ExponentialBounds
import PhysProof.Util.AssertPureKernel

/-! Gross-Vitells Look-Elsewhere and U(1) Gauge Bridge — Finite-grid Davies upcrossing bound, Gross-Vitells exponential transfer, and anomaly-free U(1)_{B-L} vs quark-decoupled U(1)_{L_mu-L_tau} Drell-Yan contrast. -/

set_option linter.style.longLine false
namespace PhysProof
namespace GrossVitellsLEE

open scoped BigOperators
open PhysProof.TheoryCerts
open PhysProof.TheoryCerts.UvZPrimeLeptoquark

noncomputable def upcrossingCount {n : ℕ} (q : Fin (n + 1) → ℝ) (u : ℝ) : ℕ :=
  open Classical in
  (Finset.univ.filter fun i : Fin n => q i.castSucc < u ∧ u ≤ q i.succ).card

noncomputable def headExceeds {n : ℕ} (q : Fin (n + 1) → ℝ) (u : ℝ) : ℕ :=
  open Classical in
  if u ≤ q 0 then 1 else 0

noncomputable def globalExceeds {n : ℕ} (q : Fin (n + 1) → ℝ) (u : ℝ) : ℕ :=
  open Classical in
  if ∃ i : Fin (n + 1), u ≤ q i then 1 else 0

theorem exists_head_or_upcrossing_of_exists_ge :
    ∀ {n : ℕ} (q : Fin (n + 1) → ℝ) (u : ℝ),
      (∃ i : Fin (n + 1), u ≤ q i) →
      u ≤ q 0 ∨ ∃ j : Fin n, q j.castSucc < u ∧ u ≤ q j.succ := by
  intro n
  induction n with
  | zero =>
    intro q u ⟨i, hi⟩
    left
    simpa [Fin.eq_zero i] using hi
  | succ m ih =>
    intro q u ⟨i, hi⟩
    by_cases hlast : i = Fin.last (m + 1)
    · subst hlast
      by_cases hprev : u ≤ q (Fin.last m).castSucc
      · rcases ih (fun k => q k.castSucc) u ⟨Fin.last m, hprev⟩ with h0 | ⟨j, hj1, hj2⟩
        · exact Or.inl h0
        · exact Or.inr ⟨j.castSucc, hj1, hj2⟩
      · right
        refine ⟨Fin.last m, lt_of_not_ge hprev, ?_⟩
        simpa using hi
    · let i' : Fin (m + 1) := i.castPred hlast
      have hi' : u ≤ q i'.castSucc := by
        simpa [i'] using hi
      rcases ih (fun k => q k.castSucc) u ⟨i', hi'⟩ with h0 | ⟨j, hj1, hj2⟩
      · exact Or.inl h0
      · exact Or.inr ⟨j.castSucc, hj1, hj2⟩

theorem discrete_davies_indicator_bound {n : ℕ} (q : Fin (n + 1) → ℝ) (u : ℝ) :
    globalExceeds q u ≤ headExceeds q u + upcrossingCount q u := by
  classical
  unfold globalExceeds headExceeds upcrossingCount
  split_ifs with hgl h0
  · omega
  · rcases exists_head_or_upcrossing_of_exists_ge q u hgl with h0' | ⟨j, hj⟩
    · exact absurd h0' h0
    · have hmem : j ∈ Finset.univ.filter (fun i : Fin n => q i.castSucc < u ∧ u ≤ q i.succ) := by
        simp [hj]
      have hpos : 0 < (Finset.univ.filter (fun i : Fin n => q i.castSucc < u ∧ u ≤ q i.succ)).card :=
        Finset.card_pos.mpr ⟨j, hmem⟩
      omega
  · omega
  · omega

theorem expected_global_exceedance_le_local_plus_upcrossings
    {Ω : Type*} [Fintype Ω] {n : ℕ}
    (P : ProbDistribution Ω) (q : Ω → Fin (n + 1) → ℝ) (u : ℝ) :
    ∑ ω : Ω, (P ω : ℝ) * (globalExceeds (q ω) u : ℝ) ≤
      (∑ ω : Ω, (P ω : ℝ) * (headExceeds (q ω) u : ℝ)) +
        ∑ ω : Ω, (P ω : ℝ) * (upcrossingCount (q ω) u : ℝ) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hbound : (globalExceeds (q ω) u : ℝ) ≤
      (headExceeds (q ω) u : ℝ) + (upcrossingCount (q ω) u : ℝ) := by
    exact_mod_cast discrete_davies_indicator_bound (q ω) u
  have hp : 0 ≤ (P ω : ℝ) := Prob.zero_le_coe
  nlinarith

theorem zero_upcrossings_mutant_understates_global_exceedance :
    let q : Fin 2 → ℝ := fun i => if i = 0 then 0 else 10
    headExceeds q 9 = 0 ∧ globalExceeds q 9 = 1 ∧ headExceeds q 9 < globalExceeds q 9 := by
  classical
  dsimp only
  have h0 : headExceeds (fun i : Fin 2 => if i = 0 then (0 : ℝ) else 10) 9 = 0 := by
    unfold headExceeds
    simp
  have h1 : globalExceeds (fun i : Fin 2 => if i = 0 then (0 : ℝ) else 10) 9 = 1 := by
    unfold globalExceeds
    have hex : ∃ i : Fin 2, (9 : ℝ) ≤ if i = 0 then 0 else 10 := ⟨1, by norm_num⟩
    simp [hex]
  omega

noncomputable def grossVitellsUpcrossings (N1 u : ℝ) : ℝ :=
  N1 * Real.exp (-u / 2)

noncomputable def grossVitellsBound (pLocal N0 u0 u : ℝ) : ℝ :=
  pLocal + N0 * Real.exp (-(u - u0) / 2)

theorem gross_vitells_upcrossing_transfer (N1 u0 u : ℝ) :
    grossVitellsUpcrossings N1 u =
      grossVitellsUpcrossings N1 u0 * Real.exp (-(u - u0) / 2) := by
  unfold grossVitellsUpcrossings
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem gross_vitells_bound_anti_mono_threshold (pLocal N0 u0 u1 u2 : ℝ)
    (hN0 : 0 ≤ N0) (hu : u1 ≤ u2) :
    grossVitellsBound pLocal N0 u0 u2 ≤ grossVitellsBound pLocal N0 u0 u1 := by
  unfold grossVitellsBound
  have hexp : Real.exp (-(u2 - u0) / 2) ≤ Real.exp (-(u1 - u0) / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  nlinarith

theorem gross_vitells_bound_strictly_exceeds_local (pLocal N0 u0 u : ℝ) (hN0 : 0 < N0) :
    pLocal < grossVitellsBound pLocal N0 u0 u := by
  unfold grossVitellsBound
  have hexp : 0 < Real.exp (-(u - u0) / 2) := Real.exp_pos _
  nlinarith

theorem gross_vitells_three_sigma_local_degrades_under_ten_upcrossings :
    (18 / 100 : ℝ) < grossVitellsBound (135 / 100000) 10 1 9 := by
  unfold grossVitellsBound
  have h1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have h4 : Real.exp 4 < (272 / 100 : ℝ) ^ 4 := by
    have hpow : (Real.exp 1) ^ 4 < (272 / 100 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow ⊢
    linarith
  have hneg : (100 / 272 : ℝ) ^ 4 < Real.exp (-4) := by
    rw [Real.exp_neg]
    have hinv : (100 / 272 : ℝ) ^ 4 = ((272 / 100 : ℝ) ^ 4)⁻¹ := by norm_num
    rw [hinv]
    exact inv_strictAnti₀ (Real.exp_pos 4) h4
  have hval : (-(9 - 1) / 2 : ℝ) = -4 := by norm_num
  rw [hval]
  have hnum : (18 / 100 : ℝ) < (135 / 100000 : ℝ) + 10 * (100 / 272 : ℝ) ^ 4 := by norm_num
  linarith

def u1BMinusLGeneration : List WeylFermionSpec := [
  { su3Rep := 3, su2Dim := 2, y6 := 1, qPrime6 := 2 },
  { su3Rep := (-3), su2Dim := 1, y6 := (-4), qPrime6 := (-2) },
  { su3Rep := (-3), su2Dim := 1, y6 := 2, qPrime6 := (-2) },
  { su3Rep := 1, su2Dim := 2, y6 := (-3), qPrime6 := (-6) },
  { su3Rep := 1, su2Dim := 1, y6 := 6, qPrime6 := 6 },
  { su3Rep := 1, su2Dim := 1, y6 := 0, qPrime6 := 6 }
]

def u1BMinusLFermions : List WeylFermionSpec :=
  u1BMinusLGeneration ++ u1BMinusLGeneration ++ u1BMinusLGeneration

def u1BMinusLWithoutNuR : List WeylFermionSpec :=
  u1BMinusLFermions.filter fun f => !(f.su3Rep == 1 && f.su2Dim == 1 && f.y6 == 0)

def treeLevelQuarkZPrimeCouplingSq (fs : List WeylFermionSpec) : Int :=
  sumInt (fs.map fun f =>
    if su3DimOf f.su3Rep == 3 then su3DimOf f.su3Rep * f.su2Dim * f.qPrime6 * f.qPrime6 else 0)

def treeLevelChargedLeptonZPrimeCouplingSq (fs : List WeylFermionSpec) : Int :=
  sumInt (fs.map fun f =>
    if f.su3Rep == 1 && (f.y6 == (-3) || f.y6 == 6) then f.qPrime6 * f.qPrime6 else 0)

theorem u1_b_minus_l_anomaly_free_and_drell_yan_active :
    checkAnomalies u1BMinusLFermions = true ∧
    hasNonzeroU1PrimeCharge u1BMinusLFermions = true ∧
    treeLevelQuarkZPrimeCouplingSq u1BMinusLFermions = 144 ∧
    0 < treeLevelQuarkZPrimeCouplingSq u1BMinusLFermions ∧
    0 < treeLevelChargedLeptonZPrimeCouplingSq u1BMinusLFermions := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem u1_b_minus_l_without_nuR_anomalous_mutant :
    checkAnomalies u1BMinusLWithoutNuR = false ∧
    cubicU1PrimeSum u1BMinusLWithoutNuR ≠ 0 ∧
    gravU1PrimeSum u1BMinusLWithoutNuR ≠ 0 := by
  refine ⟨by decide, by decide, by decide⟩

theorem u1_lmu_ltau_quark_decoupled_hold :
    checkAnomalies candidateSpec.fermions = true ∧
    hasNonzeroU1PrimeCharge candidateSpec.fermions = true ∧
    treeLevelQuarkZPrimeCouplingSq candidateSpec.fermions = 0 ∧
    (∀ f ∈ candidateSpec.fermions, su3DimOf f.su3Rep = 3 → f.qPrime6 = 0) ∧
    0 < treeLevelChargedLeptonZPrimeCouplingSq candidateSpec.fermions := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem u1_lmu_ltau_drell_yan_quark_production_refuted (T : Prop)
    (hT : T → 0 < treeLevelQuarkZPrimeCouplingSq candidateSpec.fermions) : ¬ T := by
  intro ht
  have hpos := hT ht
  have hzero := u1_lmu_ltau_quark_decoupled_hold.2.2.1
  omega

noncomputable def poissonTailLeTwo (μ : ℝ) : ℝ :=
  (1 + μ + μ ^ 2 / 2) * Real.exp (-μ)

theorem c3a_background_free_zero_event_poisson_exclusion {b s : ℝ} (hb : 0 ≤ b) :
    (3 ≤ s → Real.exp (-(b + s)) < 5 / 100) ∧
    (6 ≤ s → Real.exp (-(b + s)) < 25 / 10000) := by
  have he : (271828 / 100000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he3 : (20085 / 1000 : ℝ) < Real.exp 3 := by
    have hpow : (271828 / 100000 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow ⊢
    linarith
  have he6 : (403 : ℝ) < Real.exp 6 := by
    have hpow : (20085 / 1000 : ℝ) ^ 2 < (Real.exp 3) ^ 2 :=
      pow_lt_pow_left₀ he3 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow ⊢
    linarith
  constructor
  · intro hs
    have hle : Real.exp (-(b + s)) ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
    have hinv : Real.exp (-3) < (20085 / 1000 : ℝ)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_strictAnti₀ (by norm_num) he3
    have hnum : (20085 / 1000 : ℝ)⁻¹ < 5 / 100 := by norm_num
    linarith
  · intro hs
    have hle : Real.exp (-(b + s)) ≤ Real.exp (-6) := Real.exp_le_exp.mpr (by linarith)
    have hinv : Real.exp (-6) < (403 : ℝ)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_strictAnti₀ (by norm_num) he6
    have hnum : (403 : ℝ)⁻¹ < 25 / 10000 := by norm_num
    linarith

theorem c3a_background_free_two_event_poisson_exclusion {b s : ℝ} (hb : 0 ≤ b) (hs : 7 ≤ s) :
    poissonTailLeTwo (b + s) < 3 / 100 := by
  unfold poissonTailLeTwo
  let h : ℝ := b + s - 7
  have hh : 0 ≤ h := by simp only [h]; linarith
  have hsum := Real.sum_le_exp_of_nonneg hh 3
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  have hpoly : 1 + (b + s) + (b + s) ^ 2 / 2 ≤ (65 / 2 : ℝ) * Real.exp h := by
    have hrew : b + s = 7 + h := by simp only [h]; ring
    rw [hrew]
    nlinarith
  have hexp_split : Real.exp (-(b + s)) = Real.exp (-7) * Real.exp (-h) := by
    rw [← Real.exp_add]
    congr 1
    simp only [h]
    ring
  have hbound : (1 + (b + s) + (b + s) ^ 2 / 2) * Real.exp (-(b + s)) ≤
      (65 / 2 : ℝ) * Real.exp (-7) := by
    rw [hexp_split]
    have hmul := mul_le_mul_of_nonneg_right hpoly (mul_pos (Real.exp_pos (-7)) (Real.exp_pos (-h))).le
    have hcancel : (65 / 2 : ℝ) * Real.exp h * (Real.exp (-7) * Real.exp (-h)) =
        (65 / 2 : ℝ) * Real.exp (-7) := by
      have h1 : Real.exp h * Real.exp (-h) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc (65 / 2 : ℝ) * Real.exp h * (Real.exp (-7) * Real.exp (-h))
        _ = (65 / 2 : ℝ) * Real.exp (-7) * (Real.exp h * Real.exp (-h)) := by ring
        _ = (65 / 2 : ℝ) * Real.exp (-7) := by rw [h1, mul_one]
    linarith
  have he : (271828 / 100000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he7 : (1096 : ℝ) < Real.exp 7 := by
    have hpow : (271828 / 100000 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow ⊢
    linarith
  have hinv : Real.exp (-7) < (1096 : ℝ)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_strictAnti₀ (by norm_num) he7
  have hnum : (65 / 2 : ℝ) * (1096 : ℝ)⁻¹ < 3 / 100 := by norm_num
  linarith

theorem c3a_cms_doublemuon_gross_vitells_no_excess :
    grossVitellsBound (2483 / 100000) 3 1 (38532 / 10000) ∈
      Set.Ioo (72 / 100 : ℝ) (75 / 100) := by
  unfold grossVitellsBound
  have hval : (-(38532 / 10000 - 1) / 2 : ℝ) = -(14266 / 10000) := by norm_num
  rw [hval, Set.mem_Ioo]
  have hlo_exp : (414 / 100 : ℝ) < Real.exp (14266 / 10000) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 14266 / 10000) 6
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  have hhi_exp : Real.exp (14266 / 10000) < 430 / 100 := by
    have he1 : Real.exp 1 < 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
    have hstep : Real.exp (4266 / 40000) ≤ (1 - 4266 / 40000 : ℝ)⁻¹ := by
      have h1 := Real.add_one_le_exp (-(4266 / 40000 : ℝ))
      rw [Real.exp_neg] at h1
      have hpos : (0 : ℝ) < 1 - 4266 / 40000 := by norm_num
      have hinv := inv_anti₀ hpos (by linarith : 1 - 4266 / 40000 ≤ (Real.exp (4266 / 40000))⁻¹)
      rwa [inv_inv] at hinv
    have hpow : Real.exp (4266 / 10000) ≤ (1 - 4266 / 40000 : ℝ)⁻¹ ^ 4 := by
      have hp := pow_le_pow_left₀ (Real.exp_pos _).le hstep 4
      rw [← Real.exp_nat_mul] at hp
      have hmul : (4 : ℕ) * (4266 / 40000 : ℝ) = 4266 / 10000 := by norm_num
      rwa [hmul] at hp
    have hsplit : Real.exp (14266 / 10000) = Real.exp 1 * Real.exp (4266 / 10000) := by
      rw [← Real.exp_add]
      congr 1
      norm_num
    have hpow_num : (1 - 4266 / 40000 : ℝ)⁻¹ ^ 4 < 158 / 100 := by norm_num
    rw [hsplit]
    have h1 : Real.exp 1 * Real.exp (4266 / 10000) < (27183 / 10000 : ℝ) * (158 / 100) :=
      mul_lt_mul he1 (lt_of_le_of_lt hpow hpow_num).le (Real.exp_pos _) (by norm_num)
    linarith
  have hneg_lo : (100 / 430 : ℝ) < Real.exp (-(14266 / 10000)) := by
    rw [Real.exp_neg]
    have hinv : (100 / 430 : ℝ) = (430 / 100 : ℝ)⁻¹ := by norm_num
    rw [hinv]
    exact inv_strictAnti₀ (Real.exp_pos _) hhi_exp
  have hneg_hi : Real.exp (-(14266 / 10000)) < 100 / 414 := by
    rw [Real.exp_neg]
    have hinv : (100 / 414 : ℝ) = (414 / 100 : ℝ)⁻¹ := by norm_num
    rw [hinv]
    exact inv_strictAnti₀ (by norm_num) hlo_exp
  constructor <;> linarith

theorem gross_vitells_lee_bridge_verdict :
    (∀ {n : ℕ} (q : Fin (n + 1) → ℝ) (u : ℝ),
      globalExceeds q u ≤ headExceeds q u + upcrossingCount q u) ∧
    (∀ (N1 u0 u : ℝ),
      grossVitellsUpcrossings N1 u =
        grossVitellsUpcrossings N1 u0 * Real.exp (-(u - u0) / 2)) ∧
    (18 / 100 : ℝ) < grossVitellsBound (135 / 100000) 10 1 9 ∧
    grossVitellsBound (2483 / 100000) 3 1 (38532 / 10000) ∈
      Set.Ioo (72 / 100 : ℝ) (75 / 100) ∧
    checkAnomalies u1BMinusLFermions = true ∧
    0 < treeLevelQuarkZPrimeCouplingSq u1BMinusLFermions ∧
    checkAnomalies candidateSpec.fermions = true ∧
    treeLevelQuarkZPrimeCouplingSq candidateSpec.fermions = 0 ∧
    checkAnomalies u1BMinusLWithoutNuR = false :=
  ⟨fun q u => discrete_davies_indicator_bound q u,
   gross_vitells_upcrossing_transfer,
   gross_vitells_three_sigma_local_degrades_under_ten_upcrossings,
   c3a_cms_doublemuon_gross_vitells_no_excess,
   u1_b_minus_l_anomaly_free_and_drell_yan_active.1,
   u1_b_minus_l_anomaly_free_and_drell_yan_active.2.2.2.1,
   u1_lmu_ltau_quark_decoupled_hold.1,
   u1_lmu_ltau_quark_decoupled_hold.2.2.1,
   u1_b_minus_l_without_nuR_anomalous_mutant.1⟩

assert_pure_kernel exists_head_or_upcrossing_of_exists_ge
assert_pure_kernel discrete_davies_indicator_bound
assert_pure_kernel expected_global_exceedance_le_local_plus_upcrossings
assert_pure_kernel zero_upcrossings_mutant_understates_global_exceedance
assert_pure_kernel gross_vitells_upcrossing_transfer
assert_pure_kernel gross_vitells_bound_anti_mono_threshold
assert_pure_kernel gross_vitells_bound_strictly_exceeds_local
assert_pure_kernel gross_vitells_three_sigma_local_degrades_under_ten_upcrossings
assert_pure_kernel u1_b_minus_l_anomaly_free_and_drell_yan_active
assert_pure_kernel u1_b_minus_l_without_nuR_anomalous_mutant
assert_pure_kernel u1_lmu_ltau_quark_decoupled_hold
assert_pure_kernel u1_lmu_ltau_drell_yan_quark_production_refuted
assert_pure_kernel c3a_background_free_zero_event_poisson_exclusion
assert_pure_kernel c3a_background_free_two_event_poisson_exclusion
assert_pure_kernel c3a_cms_doublemuon_gross_vitells_no_excess
assert_pure_kernel gross_vitells_lee_bridge_verdict

end GrossVitellsLEE
end PhysProof
