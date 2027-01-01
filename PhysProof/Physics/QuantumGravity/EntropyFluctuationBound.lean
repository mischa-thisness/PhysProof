import PhysProof.QuantumInfo.VonNeumann
import Mathlib.Analysis.Complex.ExponentialBounds
import PhysProof.Foundations.QuantumDarwinism.SpectrumBroadcastDiagonalApproximation
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Metatheory.StatementCoupling
import Mathlib.Util.AssertNoSorry

/-! Entropy Fluctuation Bound — Finite-dim MState (Fin d) variance bounds from entropy gap D, sharp 1-nat d → ∞ threshold (if D ≤ δ eventually, ε > 0, then V/S < δ + ε), and c/log d family (c > 0); pure spectral math. -/

noncomputable section

open Finset Filter Topology
open scoped BigOperators RealInnerProductSpace

namespace PhysProof.QuantumGravity.EntropyFluctuationBound

section Definitions

def uniformEntropyGap {d : ℕ} (ρ : MState (Fin d)) : ℝ :=
  Real.log (d : ℝ) - Sᵥₙ ρ

def modularVariance {d : ℕ} (ρ : MState (Fin d)) : ℝ :=
  ⟪ρ.M, ρ.M.log ^ 2⟫ - Sᵥₙ ρ ^ 2

def fluctuationToEntropyRatio {d : ℕ} (ρ : MState (Fin d)) : ℝ :=
  modularVariance ρ / Sᵥₙ ρ

def spikyUniformProb (d : ℕ) (hd : 3 ≤ d) : ProbDistribution (Fin d) :=
  ProbDistribution.mk'
    (fun i : Fin d =>
      if i.val = 0 then
        1 / Real.log (d : ℝ)
      else
        (1 - 1 / Real.log (d : ℝ)) / ((d - 1 : ℕ) : ℝ))
    (fun i => by
      have hexp : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hlog_gt : (1 : ℝ) < Real.log (d : ℝ) := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ < Real.log (d : ℝ) := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le hexp h3)
      have hlog_pos : 0 < Real.log (d : ℝ) := lt_trans zero_lt_one hlog_gt
      have hsub_pos : 0 < 1 - 1 / Real.log (d : ℝ) :=
        sub_pos.mpr ((div_lt_one hlog_pos).mpr hlog_gt)
      have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      split_ifs
      · exact div_nonneg zero_le_one hlog_pos.le
      · exact div_nonneg hsub_pos.le hd1_pos.le)
    (by
      let i0 : Fin d := ⟨0, by omega⟩
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin d))
        (fun i : Fin d =>
          if i.val = 0 then 1 / Real.log (d : ℝ)
          else (1 - 1 / Real.log (d : ℝ)) / ((d - 1 : ℕ) : ℝ))
        (Finset.mem_univ i0)
      rw [← hsplit]
      have h0 :
          (if i0.val = 0 then 1 / Real.log (d : ℝ)
            else (1 - 1 / Real.log (d : ℝ)) / ((d - 1 : ℕ) : ℝ)) =
          1 / Real.log (d : ℝ) := by
        simp [i0]
      rw [h0]
      have hconst :
          ∑ i ∈ Finset.univ.erase i0,
            (if i.val = 0 then 1 / Real.log (d : ℝ)
              else (1 - 1 / Real.log (d : ℝ)) / ((d - 1 : ℕ) : ℝ)) =
          ∑ _i ∈ Finset.univ.erase i0,
            (1 - 1 / Real.log (d : ℝ)) / ((d - 1 : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
        have hval : i.val ≠ 0 := fun hz => hne (Fin.ext hz)
        simp [hval]
      rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hd1ne : ((d - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [mul_div_cancel₀ _ hd1ne]
      ring)

def spikyUniformState (d : ℕ) (hd : 3 ≤ d) : MState (Fin d) :=
  MState.ofClassical (spikyUniformProb d hd)

def perturbedUniformProb (d : ℕ) (hd : 2 ≤ d) : ProbDistribution (Fin d) :=
  ProbDistribution.mk'
    (fun i : Fin d =>
      if i.val = 0 then ((d : ℝ) + 1) / (d : ℝ) ^ 2
      else if i.val = 1 then ((d : ℝ) - 1) / (d : ℝ) ^ 2
      else 1 / (d : ℝ))
    (fun i => by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      split_ifs
      · exact div_nonneg (by linarith) (sq_nonneg _)
      · exact div_nonneg (by linarith) (sq_nonneg _)
      · exact div_nonneg zero_le_one hd_pos.le)
    (by
      let i0 : Fin d := ⟨0, by omega⟩
      let i1 : Fin d := ⟨1, by omega⟩
      let f : Fin d → ℝ := fun i =>
        if i.val = 0 then ((d : ℝ) + 1) / (d : ℝ) ^ 2
        else if i.val = 1 then ((d : ℝ) - 1) / (d : ℝ) ^ 2
        else 1 / (d : ℝ)
      have h10 : i1 ≠ i0 := by
        intro h
        have hv := congrArg Fin.val h
        simp [i0, i1] at hv
      have hi1_mem : i1 ∈ Finset.univ.erase i0 :=
        Finset.mem_erase.mpr ⟨h10, Finset.mem_univ i1⟩
      change ∑ i : Fin d, f i = 1
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i0),
        ← Finset.add_sum_erase (Finset.univ.erase i0) f hi1_mem]
      have hf0 : f i0 = ((d : ℝ) + 1) / (d : ℝ) ^ 2 := by simp [f, i0]
      have hf1 : f i1 = ((d : ℝ) - 1) / (d : ℝ) ^ 2 := by simp [f, i1]
      have hrest :
          ∑ i ∈ (Finset.univ.erase i0).erase i1, f i =
          ∑ _i ∈ (Finset.univ.erase i0).erase i1, (1 / (d : ℝ)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
        have hne0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hv0 : i.val ≠ 0 := fun hz => hne0 (Fin.ext hz)
        have hv1 : i.val ≠ 1 := fun hz => hne1 (Fin.ext hz)
        simp [f, hv0, hv1]
      rw [hf0, hf1, hrest, Finset.sum_const, Finset.card_erase_of_mem hi1_mem,
        Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hcast : ((d - 1 - 1 : ℕ) : ℝ) = (d : ℝ) - 2 := by
        rw [show d - 1 - 1 = d - 2 by omega, Nat.cast_sub hd]
        norm_num
      rw [hcast]
      have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hdne]
      ring)

def perturbedUniformState (d : ℕ) (hd : 2 ≤ d) : MState (Fin d) :=
  MState.ofClassical (perturbedUniformProb d hd)

end Definitions

section BoundsAndAsymptotics

private lemma d_pos_of_mstate {d : ℕ} (ρ : MState (Fin d)) : 0 < d := by
  obtain ⟨⟨k, hk⟩⟩ := ρ.nonempty
  omega

private lemma log_sq_eq_cfc {d : ℕ} (ρ : MState (Fin d)) :
    ρ.M.log ^ 2 = ρ.M.cfc (fun x => if 0 < x then Real.log x ^ 2 else 0) := by
  have h1 : ρ.M.log ^ 2 = ρ.M.cfc (fun x => Real.log x ^ 2) := by
    apply HermitianMat.ext
    have hfun : (fun x : ℝ => Real.log x * Real.log x) = fun x : ℝ => Real.log x ^ 2 :=
      funext fun x => (sq (Real.log x)).symm
    rw [HermitianMat.mat_pow, sq, HermitianMat.log, ← HermitianMat.mat_cfc_mul_apply, hfun]
  rw [h1]
  refine HermitianMat.cfc_congr_of_nonneg ρ.M _ _ ρ.nonneg fun x hx => ?_
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · simp [hpos]

private lemma modularVariance_ofClassical {d : ℕ} (p : ProbDistribution (Fin d)) :
    modularVariance (MState.ofClassical p) =
      (∑ i : Fin d, if 0 < (p i : ℝ) then (p i : ℝ) * Real.log (p i : ℝ) ^ 2 else 0) -
        Hₛ p ^ 2 := by
  have hinner :
      ⟪(MState.ofClassical p).M, (MState.ofClassical p).M.log ^ 2⟫ =
        ∑ i : Fin d, if 0 < (p i : ℝ) then (p i : ℝ) * Real.log (p i : ℝ) ^ 2 else 0 := by
    rw [log_sq_eq_cfc, MState.coe_ofClassical, HermitianMat.cfc_diagonal,
      HermitianMat.inner_eq_re_trace, HermitianMat.diagonal_mat, HermitianMat.diagonal_mat,
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    simp only [Function.comp_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    split_ifs <;> ring
  rw [modularVariance, hinner, Sᵥₙ_ofClassical]

private lemma modularVariance_ofClassical_centered {d : ℕ} (p : ProbDistribution (Fin d)) :
    modularVariance (MState.ofClassical p) =
      ∑ i : Fin d,
        if 0 < (p i : ℝ) then (p i : ℝ) * (-Real.log (p i : ℝ) - Hₛ p) ^ 2 else 0 := by
  have hS : ∑ i : Fin d, (p i : ℝ) * Real.log (p i : ℝ) = -Hₛ p := by
    unfold Hₛ H₁ Real.negMulLog
    simp only [neg_mul, Finset.sum_neg_distrib, neg_neg]
  have h1 : ∑ i : Fin d, (p i : ℝ) = 1 := p.normalized
  have hsum_sq :
      (∑ i : Fin d, if 0 < (p i : ℝ) then (p i : ℝ) * Real.log (p i : ℝ) ^ 2 else 0) =
        ∑ i : Fin d, (p i : ℝ) * Real.log (p i : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (Prob.zero_le_coe (p := p i)).eq_or_lt with h0 | hpos
    · simp [← h0]
    · simp [hpos]
  have hsum_cent :
      (∑ i : Fin d, if 0 < (p i : ℝ) then (p i : ℝ) * (-Real.log (p i : ℝ) - Hₛ p) ^ 2 else 0) =
        ∑ i : Fin d, (p i : ℝ) * (-Real.log (p i : ℝ) - Hₛ p) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (Prob.zero_le_coe (p := p i)).eq_or_lt with h0 | hpos
    · simp [← h0]
    · simp [hpos]
  have hexp :
      ∑ i : Fin d, (p i : ℝ) * (-Real.log (p i : ℝ) - Hₛ p) ^ 2 =
      (∑ i : Fin d, (p i : ℝ) * Real.log (p i : ℝ) ^ 2) +
        2 * Hₛ p * (∑ i : Fin d, (p i : ℝ) * Real.log (p i : ℝ)) +
        Hₛ p ^ 2 * (∑ i : Fin d, (p i : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [modularVariance_ofClassical, hsum_sq, hsum_cent, hexp, hS, h1]
  ring

private lemma neg_mul_log_le_one_sub {x : ℝ} (hx0 : 0 < x) :
    -(x * Real.log x) ≤ 1 - x := by
  set t : ℝ := -Real.log x
  have hmul : x * Real.exp t = 1 := by
    have hx_eq : x = Real.exp (-t) := by
      simp [t, Real.exp_log hx0]
    rw [hx_eq, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
  have hstep := mul_le_mul_of_nonneg_left hexp hx0.le
  rw [hmul] at hstep
  dsimp only [t] at hstep
  linarith

private lemma mul_log_sq_le_one_sub {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x * Real.log x ^ 2 ≤ 1 - x := by
  set t : ℝ := -Real.log x
  have ht : 0 ≤ t := neg_nonneg.mpr (Real.log_nonpos hx0.le hx1)
  have hmul : x * Real.exp t = 1 := by
    have hx_eq : x = Real.exp (-t) := by
      simp [t, Real.exp_log hx0]
    rw [hx_eq, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hsum : ∑ k ∈ Finset.range 4, t ^ k / (k.factorial : ℝ) ≤ Real.exp t :=
    Real.sum_le_exp_of_nonneg ht 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum
  norm_num [Nat.factorial] at hsum
  have hpoly : 1 + t ^ 2 ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 := by
    have hdiff :
        (1 + t + t ^ 2 / 2 + t ^ 3 / 6) - (1 + t ^ 2) =
          t * ((t - 3 / 2) ^ 2 + 15 / 4) / 6 := by
      ring
    have hnn : 0 ≤ t * ((t - 3 / 2) ^ 2 + 15 / 4) / 6 := by
      positivity
    linarith
  have hbound : 1 + t ^ 2 ≤ Real.exp t := le_trans hpoly hsum
  have hstep := mul_le_mul_of_nonneg_left hbound hx0.le
  rw [hmul] at hstep
  have hsq : Real.log x ^ 2 = t ^ 2 := by
    dsimp only [t]
    ring
  rw [hsq]
  linarith

private lemma uniformEntropyGap_eq_sum_scaled_log {d : ℕ} (ρ : MState (Fin d)) :
    0 < d ∧
    uniformEntropyGap ρ =
      ∑ i : Fin d,
        if 0 < (ρ.spectrum i : ℝ) then
          (ρ.spectrum i : ℝ) * Real.log ((d : ℝ) * (ρ.spectrum i : ℝ))
        else 0 := by
  have hd_pos : 0 < d := d_pos_of_mstate ρ
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hS_spec :
      ∑ i : Fin d, (ρ.spectrum i : ℝ) * Real.log (ρ.spectrum i : ℝ) = -Sᵥₙ ρ := by
    unfold Sᵥₙ Hₛ H₁ Real.negMulLog
    simp only [neg_mul, Finset.sum_neg_distrib, neg_neg]
  have hterm : ∀ i : Fin d,
      (if 0 < (ρ.spectrum i : ℝ) then
          (ρ.spectrum i : ℝ) * Real.log ((d : ℝ) * (ρ.spectrum i : ℝ))
        else 0) =
      (ρ.spectrum i : ℝ) * Real.log (d : ℝ) +
        (ρ.spectrum i : ℝ) * Real.log (ρ.spectrum i : ℝ) := by
    intro i
    rcases (Prob.zero_le_coe (p := ρ.spectrum i)).eq_or_lt with h0 | hpos
    · simp [← h0]
    · simp only [hpos, ite_true]
      rw [Real.log_mul hd_ne hpos.ne']
      ring
  refine ⟨hd_pos, ?_⟩
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ρ.spectrum.normalized, one_mul, hS_spec,
    uniformEntropyGap]
  ring

private lemma spectral_pinsker_bound {d : ℕ} (ρ : MState (Fin d)) :
    0 < d ∧
    0 ≤ uniformEntropyGap ρ ∧
    (∑ i : Fin d, |(ρ.spectrum i : ℝ) - (d : ℝ)⁻¹|) / 2 ≤
      Real.sqrt (uniformEntropyGap ρ / 2) := by
  have hgap := uniformEntropyGap_eq_sum_scaled_log ρ
  have hd_pos : 0 < d := hgap.1
  have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hd_ne : (d : ℝ) ≠ 0 := hd_rpos.ne'
  have hgap_nn : 0 ≤ uniformEntropyGap ρ := by
    have hle := Sᵥₙ_le_log_d ρ
    rw [Finset.card_univ, Fintype.card_fin] at hle
    exact sub_nonneg.mpr hle
  let p : PhysProof.InformationTheory.FinDist (Fin d) :=
    ⟨fun i => (ρ.spectrum i : ℝ), fun i => Prob.zero_le_coe, ρ.spectrum.normalized⟩
  let u : PhysProof.InformationTheory.FinDist (Fin d) :=
    ⟨fun _ => (d : ℝ)⁻¹, fun _ => inv_nonneg.mpr hd_rpos.le, by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hd_ne]⟩
  have hpinsker :=
    PhysProof.QuantumDarwinism.SpectrumBroadcastDiagonalApproximation.finite_pinsker p u
      (fun i hu => absurd hu (inv_ne_zero hd_ne))
  have hkl : PhysProof.InformationTheory.klDivD p u = uniformEntropyGap ρ := by
    rw [hgap.2]
    unfold PhysProof.InformationTheory.klDivD
    refine Finset.sum_congr rfl fun i _ => ?_
    change (ρ.spectrum i : ℝ) * Real.log ((ρ.spectrum i : ℝ) / (d : ℝ)⁻¹) =
      if 0 < (ρ.spectrum i : ℝ) then
        (ρ.spectrum i : ℝ) * Real.log ((d : ℝ) * (ρ.spectrum i : ℝ))
      else 0
    rcases (Prob.zero_le_coe (p := ρ.spectrum i)).eq_or_lt with h0 | hpos
    · simp [← h0]
    · simp only [hpos, ite_true]
      rw [div_inv_eq_mul, mul_comm (ρ.spectrum i : ℝ) (d : ℝ)]
  rw [hkl] at hpinsker
  exact ⟨hd_pos, hgap_nn, hpinsker⟩

theorem modularVariance_le_of_uniformEntropyGap {d : ℕ} (ρ : MState (Fin d)) :
    0 < d ∧
    0 ≤ uniformEntropyGap ρ ∧
    0 ≤ modularVariance ρ ∧
    modularVariance ρ ≤
      (uniformEntropyGap ρ + Real.sqrt (uniformEntropyGap ρ / 2)) * Real.log (d : ℝ) +
        Real.sqrt (uniformEntropyGap ρ / 2) := by
  have hpb := spectral_pinsker_bound ρ
  have hd_pos : 0 < d := hpb.1
  have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hd_ne : (d : ℝ) ≠ 0 := hd_rpos.ne'
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd_ge1
  have hgap_nn : 0 ≤ uniformEntropyGap ρ := hpb.2.1
  have hinner_spec :
      ⟪ρ.M, ρ.M.log ^ 2⟫ =
        ∑ i : Fin d, (ρ.spectrum i : ℝ) * Real.log (ρ.spectrum i : ℝ) ^ 2 := by
    rw [log_sq_eq_cfc, HermitianMat.inner_eq_re_trace, HermitianMat.trace_mul_cfc]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (ρ.spectrum i : ℝ) *
        (if 0 < (ρ.spectrum i : ℝ) then Real.log (ρ.spectrum i : ℝ) ^ 2 else 0) = _
    rcases (Prob.zero_le_coe (p := ρ.spectrum i)).eq_or_lt with h0 | hpos
    · simp [← h0]
    · simp [hpos]
  have hS_spec :
      ∑ i : Fin d, (ρ.spectrum i : ℝ) * Real.log (ρ.spectrum i : ℝ) = -Sᵥₙ ρ := by
    unfold Sᵥₙ Hₛ H₁ Real.negMulLog
    simp only [neg_mul, Finset.sum_neg_distrib, neg_neg]
  have hvar_cent :
      modularVariance ρ =
        ∑ i : Fin d, (ρ.spectrum i : ℝ) * (-Real.log (ρ.spectrum i : ℝ) - Sᵥₙ ρ) ^ 2 := by
    have h1 : modularVariance ρ =
        ∑ i : Fin d, (ρ.spectrum i : ℝ) * Real.log (ρ.spectrum i : ℝ) ^ 2 - Sᵥₙ ρ ^ 2 := by
      rw [modularVariance, hinner_spec]
    have hexp :
        ∑ i : Fin d, (ρ.spectrum i : ℝ) * (-Real.log (ρ.spectrum i : ℝ) - Sᵥₙ ρ) ^ 2 =
        (∑ i : Fin d, (ρ.spectrum i : ℝ) * Real.log (ρ.spectrum i : ℝ) ^ 2) +
          2 * Sᵥₙ ρ * (∑ i : Fin d, (ρ.spectrum i : ℝ) * Real.log (ρ.spectrum i : ℝ)) +
          Sᵥₙ ρ ^ 2 * (∑ i : Fin d, (ρ.spectrum i : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hexp, hS_spec, ρ.spectrum.normalized, h1]
    ring
  have hvar_nn : 0 ≤ modularVariance ρ := by
    rw [hvar_cent]
    exact Finset.sum_nonneg fun i _ => mul_nonneg Prob.zero_le_coe (sq_nonneg _)
  have hgap_sum :
      uniformEntropyGap ρ =
        ∑ i : Fin d, (ρ.spectrum i : ℝ) * Real.log ((d : ℝ) * (ρ.spectrum i : ℝ)) := by
    rw [(uniformEntropyGap_eq_sum_scaled_log ρ).2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (Prob.zero_le_coe (p := ρ.spectrum i)).eq_or_lt with h0 | hpos
    · simp [← h0]
    · simp [hpos]
  have hvar_scaled :
      modularVariance ρ =
        (∑ i : Fin d, (ρ.spectrum i : ℝ) * Real.log ((d : ℝ) * (ρ.spectrum i : ℝ)) ^ 2) -
          uniformEntropyGap ρ ^ 2 := by
    have hcent2 :
        modularVariance ρ =
        ∑ i : Fin d,
          (ρ.spectrum i : ℝ) *
            (Real.log ((d : ℝ) * (ρ.spectrum i : ℝ)) - uniformEntropyGap ρ) ^ 2 := by
      rw [hvar_cent]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hp : (ρ.spectrum i : ℝ) = 0
      · simp [hp]
      · rw [Real.log_mul hd_ne hp, uniformEntropyGap]
        ring
    have hexp :
        ∑ i : Fin d,
          (ρ.spectrum i : ℝ) *
            (Real.log ((d : ℝ) * (ρ.spectrum i : ℝ)) - uniformEntropyGap ρ) ^ 2 =
        (∑ i : Fin d, (ρ.spectrum i : ℝ) * Real.log ((d : ℝ) * (ρ.spectrum i : ℝ)) ^ 2) -
          2 * uniformEntropyGap ρ *
            (∑ i : Fin d, (ρ.spectrum i : ℝ) * Real.log ((d : ℝ) * (ρ.spectrum i : ℝ))) +
          uniformEntropyGap ρ ^ 2 * (∑ i : Fin d, (ρ.spectrum i : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hcent2, hexp, ← hgap_sum, ρ.spectrum.normalized]
    ring
  have hpinsker_bound := hpb.2.2
  let x : Fin d → ℝ := fun i => (d : ℝ) * (ρ.spectrum i : ℝ)
  let Sge : Finset (Fin d) := Finset.univ.filter fun i => 1 ≤ x i
  let Slt : Finset (Fin d) := Finset.univ.filter fun i => ¬ 1 ≤ x i
  have hpart : ∀ f : Fin d → ℝ, (∑ i ∈ Sge, f i) + (∑ i ∈ Slt, f i) = ∑ i : Fin d, f i :=
    fun f => Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 1 ≤ x i) f
  let A : ℝ := (d : ℝ)⁻¹ * ∑ i ∈ Sge, x i * Real.log (x i)
  let B : ℝ := (d : ℝ)⁻¹ * ∑ i ∈ Slt, -(x i * Real.log (x i))
  let L : ℝ := (d : ℝ)⁻¹ * ∑ i ∈ Slt, (1 - x i)
  have hAB : A - B = uniformEntropyGap ρ := by
    dsimp only [A, B]
    rw [← mul_sub, Finset.sum_neg_distrib, sub_neg_eq_add, hpart, Finset.mul_sum, hgap_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [x]
    rw [← mul_assoc, inv_mul_cancel_left₀ hd_ne]
  have hBL : B ≤ L := by
    dsimp only [B, L]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (inv_nonneg.mpr hd_rpos.le)
    have hnn : 0 ≤ x i := mul_nonneg hd_rpos.le Prob.zero_le_coe
    rcases hnn.eq_or_lt with h0 | hpos
    · simp [← h0]
    · exact neg_mul_log_le_one_sub hpos
  have hL_eq : L = (∑ i : Fin d, |(ρ.spectrum i : ℝ) - (d : ℝ)⁻¹|) / 2 := by
    have hSlt_eq : ∑ i ∈ Slt, ((d : ℝ)⁻¹ - (ρ.spectrum i : ℝ)) = L := by
      dsimp only [L]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [x]
      rw [mul_sub, mul_one, inv_mul_cancel_left₀ hd_ne]
    have hsum0 : ∑ i : Fin d, ((ρ.spectrum i : ℝ) - (d : ℝ)⁻¹) = 0 := by
      rw [Finset.sum_sub_distrib, ρ.spectrum.normalized, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hd_ne, sub_self]
    have hSge_eq : ∑ i ∈ Sge, ((ρ.spectrum i : ℝ) - (d : ℝ)⁻¹) = L := by
      have hsp := hpart (fun i => (ρ.spectrum i : ℝ) - (d : ℝ)⁻¹)
      rw [hsum0] at hsp
      have hneg : ∑ i ∈ Slt, ((ρ.spectrum i : ℝ) - (d : ℝ)⁻¹) = -L := by
        rw [← hSlt_eq, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    have hge_abs : ∑ i ∈ Sge, |(ρ.spectrum i : ℝ) - (d : ℝ)⁻¹| = L := by
      rw [← hSge_eq]
      refine Finset.sum_congr rfl fun i hi => ?_
      have h1 : 1 ≤ (d : ℝ) * (ρ.spectrum i : ℝ) := (Finset.mem_filter.mp hi).2
      have h2 : (d : ℝ)⁻¹ ≤ (ρ.spectrum i : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hd_rpos.le)
        rwa [mul_one, inv_mul_cancel_left₀ hd_ne] at this
      exact abs_of_nonneg (sub_nonneg.mpr h2)
    have hlt_abs : ∑ i ∈ Slt, |(ρ.spectrum i : ℝ) - (d : ℝ)⁻¹| = L := by
      rw [← hSlt_eq]
      refine Finset.sum_congr rfl fun i hi => ?_
      have h1 : (d : ℝ) * (ρ.spectrum i : ℝ) < 1 := not_le.mp (Finset.mem_filter.mp hi).2
      have h2 : (ρ.spectrum i : ℝ) < (d : ℝ)⁻¹ := by
        have := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hd_rpos)
        rwa [mul_one, inv_mul_cancel_left₀ hd_ne] at this
      rw [abs_of_neg (sub_neg.mpr h2)]
      ring
    have htot := hpart (fun i => |(ρ.spectrum i : ℝ) - (d : ℝ)⁻¹|)
    rw [hge_abs, hlt_abs] at htot
    linarith
  have hL_le : L ≤ Real.sqrt (uniformEntropyGap ρ / 2) := by
    rw [hL_eq]
    exact hpinsker_bound
  have hvar_le_sq :
      modularVariance ρ ≤
        (d : ℝ)⁻¹ * ∑ i : Fin d, x i * Real.log (x i) ^ 2 := by
    have heq :
        (d : ℝ)⁻¹ * ∑ i : Fin d, x i * Real.log (x i) ^ 2 =
          ∑ i : Fin d, (ρ.spectrum i : ℝ) * Real.log ((d : ℝ) * (ρ.spectrum i : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [x]
      rw [← mul_assoc, inv_mul_cancel_left₀ hd_ne]
    nlinarith [hvar_scaled, sq_nonneg (uniformEntropyGap ρ)]
  have hge_bound :
      (d : ℝ)⁻¹ * ∑ i ∈ Sge, x i * Real.log (x i) ^ 2 ≤ Real.log (d : ℝ) * A := by
    dsimp only [A]
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hd_rpos.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hx1 : 1 ≤ x i := (Finset.mem_filter.mp hi).2
    have hx_pos : 0 < x i := lt_of_lt_of_le zero_lt_one hx1
    have hx_le_d : x i ≤ (d : ℝ) := by
      dsimp only [x]
      have hle1 : (ρ.spectrum i : ℝ) ≤ 1 := Prob.coe_le_one
      nlinarith
    have hlog_nn : 0 ≤ Real.log (x i) := Real.log_nonneg hx1
    have hlog_le : Real.log (x i) ≤ Real.log (d : ℝ) := Real.log_le_log hx_pos hx_le_d
    have hprod_nn : 0 ≤ x i * Real.log (x i) := mul_nonneg hx_pos.le hlog_nn
    calc x i * Real.log (x i) ^ 2
      _ = Real.log (x i) * (x i * Real.log (x i)) := by ring
      _ ≤ Real.log (d : ℝ) * (x i * Real.log (x i)) :=
          mul_le_mul_of_nonneg_right hlog_le hprod_nn
  have hlt_bound :
      (d : ℝ)⁻¹ * ∑ i ∈ Slt, x i * Real.log (x i) ^ 2 ≤ L := by
    dsimp only [L]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (inv_nonneg.mpr hd_rpos.le)
    have hlt : x i < 1 := not_le.mp (Finset.mem_filter.mp hi).2
    have hnn : 0 ≤ x i := mul_nonneg hd_rpos.le Prob.zero_le_coe
    rcases hnn.eq_or_lt with h0 | hpos
    · simp [← h0]
    · exact mul_log_sq_le_one_sub hpos hlt.le
  have hsplit_sq :
      (d : ℝ)⁻¹ * ∑ i : Fin d, x i * Real.log (x i) ^ 2 =
        ((d : ℝ)⁻¹ * ∑ i ∈ Sge, x i * Real.log (x i) ^ 2) +
          ((d : ℝ)⁻¹ * ∑ i ∈ Slt, x i * Real.log (x i) ^ 2) := by
    rw [← hpart (fun i => x i * Real.log (x i) ^ 2), mul_add]
  have hA_le : A ≤ uniformEntropyGap ρ + Real.sqrt (uniformEntropyGap ρ / 2) := by
    linarith
  have hmain :
      modularVariance ρ ≤
        (uniformEntropyGap ρ + Real.sqrt (uniformEntropyGap ρ / 2)) * Real.log (d : ℝ) +
          Real.sqrt (uniformEntropyGap ρ / 2) := by
    have hmul := mul_le_mul_of_nonneg_left hA_le hlogd_nn
    linarith
  exact ⟨hd_pos, hgap_nn, hvar_nn, hmain⟩

private lemma uniformEntropyGap_pos_of_modularVariance_pos {d : ℕ} {ρ : MState (Fin d)}
    (hV : 0 < modularVariance ρ) : 0 < uniformEntropyGap ρ := by
  have hbd := modularVariance_le_of_uniformEntropyGap ρ
  rcases hbd.2.1.eq_or_lt with h0 | hpos
  · have hle := hbd.2.2.2
    rw [← h0] at hle
    norm_num at hle
    linarith
  · exact hpos

private lemma uniformEntropyGap_ofClassical {d : ℕ} (hd : 0 < d) (p : ProbDistribution (Fin d)) :
    uniformEntropyGap (MState.ofClassical p) =
      ∑ i : Fin d, if 0 < (p i : ℝ) then (p i : ℝ) * Real.log ((d : ℝ) * (p i : ℝ)) else 0 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hterm : ∀ i : Fin d,
      (if 0 < (p i : ℝ) then (p i : ℝ) * Real.log ((d : ℝ) * (p i : ℝ)) else 0) =
        (p i : ℝ) * Real.log (d : ℝ) + (p i : ℝ) * Real.log (p i : ℝ) := by
    intro i
    rcases (Prob.zero_le_coe (p := p i)).eq_or_lt with h0 | hpos
    · simp [← h0]
    · simp only [hpos, ite_true]
      rw [Real.log_mul hd_ne hpos.ne']
      ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, p.normalized, one_mul]
  have hS : ∑ i : Fin d, (p i : ℝ) * Real.log (p i : ℝ) = -Hₛ p := by
    unfold Hₛ H₁ Real.negMulLog
    simp only [neg_mul, Finset.sum_neg_distrib, neg_neg]
  rw [hS, uniformEntropyGap, Sᵥₙ_ofClassical]
  ring

theorem nearUniform_fluctuation_asymptotics
    (d : ℕ → ℕ) (ρ : ∀ n : ℕ, MState (Fin (d n)))
    (hd_top : Tendsto (fun n : ℕ => (d n : ℝ)) atTop atTop) :
    ((∃ δ < (1 / 2 : ℝ), ∀ᶠ n : ℕ in atTop, uniformEntropyGap (ρ n) ≤ δ) →
      ∀ᶠ n : ℕ in atTop, modularVariance (ρ n) < Sᵥₙ (ρ n)) ∧
    (Tendsto (fun n : ℕ => uniformEntropyGap (ρ n)) atTop (𝓝 0) →
      Tendsto (fun n : ℕ => Sᵥₙ (ρ n)) atTop atTop ∧
      (∀ᶠ n : ℕ in atTop, 0 < Sᵥₙ (ρ n)) ∧
      Tendsto (fun n : ℕ => fluctuationToEntropyRatio (ρ n)) atTop (𝓝 0)) := by
  have hlog_top : Tendsto (fun n : ℕ => Real.log (d n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hd_top
  refine ⟨?_, ?_⟩
  · rintro ⟨δ, hδ_lt, hδ_ev⟩
    have hδ_nn : 0 ≤ δ := by
      obtain ⟨n₀, hn₀⟩ := hδ_ev.exists
      exact le_trans (modularVariance_le_of_uniformEntropyGap (ρ n₀)).2.1 hn₀
    have hsqrt_lt : Real.sqrt (δ / 2) < 1 / 2 := by
      have hsq : Real.sqrt (δ / 2) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]
        linarith
      nlinarith [Real.sqrt_nonneg (δ / 2)]
    set c : ℝ := δ + Real.sqrt (δ / 2)
    have hc_nn : 0 ≤ c := add_nonneg hδ_nn (Real.sqrt_nonneg _)
    have hc_lt : c < 1 := by
      dsimp only [c]
      linarith
    set M : ℝ := c / (1 - c) + 1
    have hM_pos : 0 < M := by
      dsimp only [M]
      have h1c : 0 < 1 - c := sub_pos.mpr hc_lt
      have : 0 ≤ c / (1 - c) := div_nonneg hc_nn h1c.le
      linarith
    have hlog_big : ∀ᶠ n : ℕ in atTop, M ≤ Real.log (d n : ℝ) :=
      hlog_top.eventually (Filter.eventually_ge_atTop M)
    filter_upwards [hδ_ev, hlog_big] with n hnδ hnlog
    have hbd := modularVariance_le_of_uniformEntropyGap (ρ n)
    have hsqrt_le : Real.sqrt (uniformEntropyGap (ρ n) / 2) ≤ Real.sqrt (δ / 2) :=
      Real.sqrt_le_sqrt (by linarith)
    have hlog_nn : 0 ≤ Real.log (d n : ℝ) := le_trans hM_pos.le hnlog
    have hV_le : modularVariance (ρ n) ≤ c * Real.log (d n : ℝ) + Real.sqrt (δ / 2) := by
      have h1 :
          (uniformEntropyGap (ρ n) + Real.sqrt (uniformEntropyGap (ρ n) / 2)) *
              Real.log (d n : ℝ) ≤ c * Real.log (d n : ℝ) :=
        mul_le_mul_of_nonneg_right (by dsimp only [c]; linarith) hlog_nn
      linarith [hbd.2.2.2]
    have hS_eq : Sᵥₙ (ρ n) = Real.log (d n : ℝ) - uniformEntropyGap (ρ n) := by
      unfold uniformEntropyGap
      ring
    have h1c_pos : 0 < 1 - c := sub_pos.mpr hc_lt
    have hmul_M : (1 - c) * M = 1 := by
      dsimp only [M]
      field_simp [h1c_pos.ne']
      ring
    have hmul_log : 1 ≤ (1 - c) * Real.log (d n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hnlog h1c_pos.le
      linarith
    dsimp only [c] at hc_lt hmul_log hV_le
    linarith
  · intro hgap_zero
    have hS_top : Tendsto (fun n : ℕ => Sᵥₙ (ρ n)) atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro b
      have hgap_lt : ∀ᶠ n : ℕ in atTop, uniformEntropyGap (ρ n) < 1 :=
        hgap_zero.eventually (gt_mem_nhds zero_lt_one)
      have hlog_ge : ∀ᶠ n : ℕ in atTop, b + 1 ≤ Real.log (d n : ℝ) :=
        hlog_top.eventually (Filter.eventually_ge_atTop (b + 1))
      filter_upwards [hgap_lt, hlog_ge] with n hng hnl
      have hS_eq : Sᵥₙ (ρ n) = Real.log (d n : ℝ) - uniformEntropyGap (ρ n) := by
        unfold uniformEntropyGap
        ring
      linarith
    have hS_pos : ∀ᶠ n : ℕ in atTop, 0 < Sᵥₙ (ρ n) :=
      hS_top.eventually (Filter.eventually_gt_atTop 0)
    have hsqrt_zero :
        Tendsto (fun n : ℕ => Real.sqrt (uniformEntropyGap (ρ n) / 2)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n : ℕ => uniformEntropyGap (ρ n) / 2) atTop (𝓝 0) := by
        simpa using hgap_zero.div_const (2 : ℝ)
      have hcomp := (Real.continuous_sqrt.tendsto 0).comp hdiv
      rw [Real.sqrt_zero] at hcomp
      exact hcomp
    have hinv_log : Tendsto (fun n : ℕ => (Real.log (d n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hlog_top
    have hinv_S : Tendsto (fun n : ℕ => (Sᵥₙ (ρ n))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hS_top
    have hS_div_log :
        Tendsto (fun n : ℕ => Sᵥₙ (ρ n) / Real.log (d n : ℝ)) atTop (𝓝 1) := by
      have hlim :
          Tendsto (fun n : ℕ => 1 - uniformEntropyGap (ρ n) * (Real.log (d n : ℝ))⁻¹)
            atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hgap_zero.mul hinv_log)
      refine hlim.congr' ?_
      filter_upwards [hlog_top.eventually (Filter.eventually_gt_atTop 0)] with n hnl
      have hne : Real.log (d n : ℝ) ≠ 0 := hnl.ne'
      unfold uniformEntropyGap
      field_simp [hne]
      ring
    have hlog_div_S :
        Tendsto (fun n : ℕ => Real.log (d n : ℝ) / Sᵥₙ (ρ n)) atTop (𝓝 1) := by
      simpa [inv_div] using hS_div_log.inv₀ one_ne_zero
    have hsqrt_div_S :
        Tendsto (fun n : ℕ => Real.sqrt (uniformEntropyGap (ρ n) / 2) / Sᵥₙ (ρ n))
          atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hsqrt_zero.mul hinv_S
    have hupper :
        Tendsto
          (fun n : ℕ =>
            (uniformEntropyGap (ρ n) + Real.sqrt (uniformEntropyGap (ρ n) / 2)) *
                (Real.log (d n : ℝ) / Sᵥₙ (ρ n)) +
              Real.sqrt (uniformEntropyGap (ρ n) / 2) / Sᵥₙ (ρ n))
          atTop (𝓝 0) := by
      simpa using ((hgap_zero.add hsqrt_zero).mul hlog_div_S).add hsqrt_div_S
    have hratio_zero :
        Tendsto (fun n : ℕ => fluctuationToEntropyRatio (ρ n)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
      · filter_upwards [hS_pos] with n hnS
        exact div_nonneg (modularVariance_le_of_uniformEntropyGap (ρ n)).2.2.1 hnS.le
      · filter_upwards [hS_pos] with n hnS
        have hbd := (modularVariance_le_of_uniformEntropyGap (ρ n)).2.2.2
        have hdiv := div_le_div_of_nonneg_right hbd hnS.le
        have hrew :
            ((uniformEntropyGap (ρ n) + Real.sqrt (uniformEntropyGap (ρ n) / 2)) *
                Real.log (d n : ℝ) +
              Real.sqrt (uniformEntropyGap (ρ n) / 2)) / Sᵥₙ (ρ n) =
            (uniformEntropyGap (ρ n) + Real.sqrt (uniformEntropyGap (ρ n) / 2)) *
                (Real.log (d n : ℝ) / Sᵥₙ (ρ n)) +
              Real.sqrt (uniformEntropyGap (ρ n) / 2) / Sᵥₙ (ρ n) := by
          ring
        rw [fluctuationToEntropyRatio]
        exact hdiv.trans_eq hrew
    exact ⟨hS_top, hS_pos, hratio_zero⟩

private lemma spikyUniformState_formulas (d : ℕ) (hd : 3 ≤ d) :
    ∃ L p q r : ℝ,
      0 < L ∧ 1 < L ∧ L = Real.log (d : ℝ) ∧
      0 < p ∧ p < 1 ∧ p = 1 / L ∧
      0 < ((d - 1 : ℕ) : ℝ) ∧
      0 < q ∧ q < p ∧ q = (1 - p) / ((d - 1 : ℕ) : ℝ) ∧
      0 < 1 - p ∧ 0 < 1 - 1 / (d : ℝ) ∧
      r = Real.log (1 - p) - Real.log (1 - 1 / (d : ℝ)) ∧
      Sᵥₙ (spikyUniformState d hd) = -(p * Real.log p + (1 - p) * Real.log q) ∧
      modularVariance (spikyUniformState d hd) = p * (1 - p) * (Real.log p - Real.log q) ^ 2 ∧
      uniformEntropyGap (spikyUniformState d hd) = 1 - Real.log L / L + (1 - p) * r ∧
      modularVariance (spikyUniformState d hd) = p * (1 - p) * (L - Real.log L - r) ^ 2 := by
  set L : ℝ := Real.log (d : ℝ)
  set p : ℝ := 1 / L
  set q : ℝ := (1 - 1 / L) / ((d - 1 : ℕ) : ℝ)
  set r : ℝ := Real.log (1 - 1 / L) - Real.log (1 - 1 / (d : ℝ))
  have hexp : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hL_gt : (1 : ℝ) < L := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (d : ℝ) := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le hexp hd3)
  have hL_pos : 0 < L := lt_trans zero_lt_one hL_gt
  have hp_pos : 0 < p := div_pos zero_lt_one hL_pos
  have hp_lt1 : p < 1 := (div_lt_one hL_pos).mpr hL_gt
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
  have hd1_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by rw [hd1_cast]; linarith
  have hq_pos : 0 < q := div_pos h1p_pos hd1_pos
  have hL_lt_d : L < (d : ℝ) := by
    have := Real.log_le_sub_one_of_pos hd_pos
    linarith
  have hq_lt_p : q < p := by
    have hdiff : p - q = ((d : ℝ) - L) / (L * ((d - 1 : ℕ) : ℝ)) := by
      dsimp only [p, q]
      rw [hd1_cast]
      field_simp [hL_pos.ne', (show (d : ℝ) - 1 ≠ 0 by linarith)]
      ring
    have hdiff_pos : 0 < p - q := by
      rw [hdiff]
      exact div_pos (sub_pos.mpr hL_lt_d) (mul_pos hL_pos hd1_pos)
    linarith
  let i0 : Fin d := ⟨0, by omega⟩
  have hprob_val : ∀ i : Fin d,
      (spikyUniformProb d hd i : ℝ) = if i = i0 then p else q := by
    intro i
    change (if i.val = 0 then p else q) = if i = i0 then p else q
    have hiff : i.val = 0 ↔ i = i0 := ⟨fun h => Fin.ext h, fun h => by subst h; rfl⟩
    simp [hiff]
  have hprob_pos : ∀ i : Fin d, 0 < (spikyUniformProb d hd i : ℝ) := fun i => by
    rw [hprob_val i]
    split_ifs
    · exact hp_pos
    · exact hq_pos
  have hcard_erase : ((Finset.univ.erase i0).card : ℝ) = ((d - 1 : ℕ) : ℝ) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
  have hd1_q : ((d - 1 : ℕ) : ℝ) * q = 1 - p := by
    dsimp only [q, p]
    exact mul_div_cancel₀ _ hd1_pos.ne'
  have hS_eq : Sᵥₙ (spikyUniformState d hd) = -(p * Real.log p + (1 - p) * Real.log q) := by
    rw [spikyUniformState, Sᵥₙ_ofClassical]
    unfold Hₛ H₁ Real.negMulLog
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    have h0 : -(spikyUniformProb d hd i0 : ℝ) * Real.log (spikyUniformProb d hd i0 : ℝ) =
        -(p * Real.log p) := by
      rw [hprob_val i0]
      simp
    have hrest :
        ∑ i ∈ Finset.univ.erase i0,
          -(spikyUniformProb d hd i : ℝ) * Real.log (spikyUniformProb d hd i : ℝ) =
        -((1 - p) * Real.log q) := by
      have hconst :
          ∑ i ∈ Finset.univ.erase i0,
            -(spikyUniformProb d hd i : ℝ) * Real.log (spikyUniformProb d hd i : ℝ) =
          ∑ _i ∈ Finset.univ.erase i0, -(q * Real.log q) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
        simp [hprob_val i, hne]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, hcard_erase]
      calc ((d - 1 : ℕ) : ℝ) * -(q * Real.log q)
        _ = -(((d - 1 : ℕ) : ℝ) * q * Real.log q) := by ring
        _ = -((1 - p) * Real.log q) := by rw [hd1_q]
    rw [h0, hrest]
    ring
  have hV_eq :
      modularVariance (spikyUniformState d hd) = p * (1 - p) * (Real.log p - Real.log q) ^ 2 := by
    rw [spikyUniformState, modularVariance_ofClassical]
    have hS' : Hₛ (spikyUniformProb d hd) = -(p * Real.log p + (1 - p) * Real.log q) := by
      rw [← Sᵥₙ_ofClassical]
      exact hS_eq
    have hdrop :
        (∑ i : Fin d,
            if 0 < (spikyUniformProb d hd i : ℝ) then
              (spikyUniformProb d hd i : ℝ) * Real.log (spikyUniformProb d hd i : ℝ) ^ 2
            else 0) =
          ∑ i : Fin d,
            (spikyUniformProb d hd i : ℝ) * Real.log (spikyUniformProb d hd i : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by simp [hprob_pos i]
    rw [hS', hdrop, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    have h0 : (spikyUniformProb d hd i0 : ℝ) * Real.log (spikyUniformProb d hd i0 : ℝ) ^ 2 =
        p * Real.log p ^ 2 := by
      rw [hprob_val i0]
      simp
    have hrest :
        ∑ i ∈ Finset.univ.erase i0,
          (spikyUniformProb d hd i : ℝ) * Real.log (spikyUniformProb d hd i : ℝ) ^ 2 =
        (1 - p) * Real.log q ^ 2 := by
      have hconst :
          ∑ i ∈ Finset.univ.erase i0,
            (spikyUniformProb d hd i : ℝ) * Real.log (spikyUniformProb d hd i : ℝ) ^ 2 =
          ∑ _i ∈ Finset.univ.erase i0, q * Real.log q ^ 2 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
        simp [hprob_val i, hne]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, hcard_erase, ← mul_assoc, hd1_q]
    rw [h0, hrest]
    ring
  have hlog_p : Real.log p = -Real.log L := by
    dsimp only [p]
    rw [one_div, Real.log_inv]
  have h1subd_pos : (0 : ℝ) < 1 - 1 / (d : ℝ) := by
    have : 1 / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr (by linarith)
    linarith
  have hd1_prod : ((d - 1 : ℕ) : ℝ) = (d : ℝ) * (1 - 1 / (d : ℝ)) := by
    rw [hd1_cast]
    field_simp [hd_pos.ne']
  have hlog_q : Real.log q = -L + r := by
    dsimp only [q, r]
    rw [Real.log_div h1p_pos.ne' hd1_pos.ne', hd1_prod,
      Real.log_mul hd_pos.ne' h1subd_pos.ne']
    dsimp only [L]
    ring
  have hD_eq :
      uniformEntropyGap (spikyUniformState d hd) =
        1 - Real.log L / L + (1 - p) * r := by
    rw [uniformEntropyGap, hS_eq, hlog_p, hlog_q]
    dsimp only [p]
    field_simp [hL_pos.ne']
    ring
  have hV_closed :
      modularVariance (spikyUniformState d hd) =
        p * (1 - p) * (L - Real.log L - r) ^ 2 := by
    rw [hV_eq, hlog_p, hlog_q]
    ring
  exact ⟨L, p, q, r, hL_pos, hL_gt, rfl, hp_pos, hp_lt1, rfl, hd1_pos, hq_pos, hq_lt_p, rfl,
    h1p_pos, h1subd_pos, rfl, hS_eq, hV_eq, hD_eq, hV_closed⟩

theorem spikyUniformState_gap_and_fluctuationRatio_tendsto_one :
    (∀ (d : ℕ) (hd : 3 ≤ d),
      0 < Sᵥₙ (spikyUniformState d hd) ∧
      0 < uniformEntropyGap (spikyUniformState d hd) ∧
      0 < modularVariance (spikyUniformState d hd)) ∧
    Tendsto
      (fun n : ℕ => uniformEntropyGap (spikyUniformState (n + 3) (Nat.le_add_left 3 n)))
      atTop (𝓝 1) ∧
    Tendsto
      (fun n : ℕ => fluctuationToEntropyRatio (spikyUniformState (n + 3) (Nat.le_add_left 3 n)))
      atTop (𝓝 1) := by
  have htend_log_div : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    have hsqrt_top : Tendsto Real.sqrt atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro b
      filter_upwards [Filter.eventually_ge_atTop (max 0 b ^ 2)] with x hx
      have h1 : Real.sqrt (max 0 b ^ 2) ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
      rw [Real.sqrt_sq (le_max_left 0 b)] at h1
      exact le_trans (le_max_right 0 b) h1
    have hupper : Tendsto (fun x : ℝ => 2 * (Real.sqrt x)⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (tendsto_inv_atTop_zero.comp hsqrt_top).const_mul (2 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      exact div_nonneg (Real.log_nonneg hx) (by linarith)
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
      have hlog_sq : Real.log x = 2 * Real.log (Real.sqrt x) := by
        have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
        conv_lhs => rw [← hsq]
        rw [Real.log_pow]
        norm_num
      have hlog_le : Real.log (Real.sqrt x) ≤ Real.sqrt x := by
        linarith [Real.log_le_sub_one_of_pos hs_pos]
      have hdiv : Real.log x / x ≤ (2 * Real.sqrt x) / x := by
        rw [hlog_sq]
        exact div_le_div_of_nonneg_right (by linarith) hx_pos.le
      have hsimp : (2 * Real.sqrt x) / x = 2 * (Real.sqrt x)⁻¹ := by
        have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
        rw [div_eq_mul_inv, mul_assoc]
        congr 1
        field_simp [hs_pos.ne', hx_pos.ne']
        linarith
      linarith
  have hpos : ∀ (d : ℕ) (hd : 3 ≤ d),
      0 < Sᵥₙ (spikyUniformState d hd) ∧
      0 < uniformEntropyGap (spikyUniformState d hd) ∧
      0 < modularVariance (spikyUniformState d hd) := by
    intro d hd
    obtain ⟨L, p, q, r, _, _, _, hp_pos, hp_lt1, _, _, hq_pos, hq_lt_p, _, _, _, _,
      hS_eq, hV_eq, _, _⟩ := spikyUniformState_formulas d hd
    have hlogp_neg : Real.log p < 0 := Real.log_neg hp_pos hp_lt1
    have hlogq_neg : Real.log q < 0 := Real.log_neg hq_pos (lt_trans hq_lt_p hp_lt1)
    have hS_pos : 0 < Sᵥₙ (spikyUniformState d hd) := by
      rw [hS_eq]
      nlinarith
    have hV_pos : 0 < modularVariance (spikyUniformState d hd) := by
      rw [hV_eq]
      have hdiff : 0 < Real.log p - Real.log q := sub_pos.mpr (Real.log_lt_log hq_pos hq_lt_p)
      have h1p : 0 < 1 - p := sub_pos.mpr hp_lt1
      positivity
    have hD_pos : 0 < uniformEntropyGap (spikyUniformState d hd) :=
      uniformEntropyGap_pos_of_modularVariance_pos hV_pos
    exact ⟨hS_pos, hD_pos, hV_pos⟩
  let d : ℕ → ℕ := fun n => n + 3
  let L : ℕ → ℝ := fun n => Real.log ((d n : ℕ) : ℝ)
  let r : ℕ → ℝ := fun n => Real.log (1 - 1 / L n) - Real.log (1 - 1 / (d n : ℝ))
  have hd_top : Tendsto (fun n : ℕ => (d n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
  have hL_top : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hd_top
  have hinvL : Tendsto (fun n : ℕ => 1 / L n) atTop (𝓝 0) := by
    simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hL_top
  have hinvd : Tendsto (fun n : ℕ => 1 / (d n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hd_top
  have hlogL_div : Tendsto (fun n : ℕ => Real.log (L n) / L n) atTop (𝓝 0) :=
    htend_log_div.comp hL_top
  have h1L : Tendsto (fun n : ℕ => 1 - 1 / L n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinvL
  have h1d : Tendsto (fun n : ℕ => 1 - 1 / (d n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinvd
  have hlog1L : Tendsto (fun n : ℕ => Real.log (1 - 1 / L n)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp h1L
    rw [Real.log_one] at h
    exact h
  have hlog1d : Tendsto (fun n : ℕ => Real.log (1 - 1 / (d n : ℝ))) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp h1d
    rw [Real.log_one] at h
    exact h
  have hr_zero : Tendsto r atTop (𝓝 0) := by
    simpa [r] using hlog1L.sub hlog1d
  have hD_tend :
      Tendsto
        (fun n : ℕ => uniformEntropyGap (spikyUniformState (n + 3) (Nat.le_add_left 3 n)))
        atTop (𝓝 1) := by
    have hform :
        Tendsto (fun n : ℕ => 1 - Real.log (L n) / L n + (1 - 1 / L n) * r n) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hlogL_div).add (h1L.mul hr_zero)
    refine hform.congr fun n => ?_
    obtain ⟨Ln, pn, _, rn, _, _, hLn, _, _, hpn, _, _, _, _, _, _, hrn, _, _, hD_eq, _⟩ :=
      spikyUniformState_formulas (n + 3) (Nat.le_add_left 3 n)
    rw [hD_eq, hpn, hrn, hpn, hLn]
  have hr_div_L : Tendsto (fun n : ℕ => r n / L n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, one_div] using hr_zero.mul hinvL
  have hV_div_L :
      Tendsto
        (fun n : ℕ =>
          modularVariance (spikyUniformState (n + 3) (Nat.le_add_left 3 n)) / L n)
        atTop (𝓝 1) := by
    have hform :
        Tendsto
          (fun n : ℕ => (1 - 1 / L n) * (1 - Real.log (L n) / L n - r n / L n) ^ 2)
          atTop (𝓝 1) := by
      simpa using
        h1L.mul ((((tendsto_const_nhds (x := (1 : ℝ))).sub hlogL_div).sub hr_div_L).pow 2)
    refine hform.congr fun n => ?_
    obtain ⟨Ln, pn, _, rn, hLn_pos, _, hLn, _, _, hpn, _, _, _, _, _, _, hrn, _, _, _, hV_eq⟩ :=
      spikyUniformState_formulas (n + 3) (Nat.le_add_left 3 n)
    have hL_ne : L n ≠ 0 := by
      dsimp only [L, d]
      rw [← hLn]
      exact hLn_pos.ne'
    rw [hV_eq, hpn, hrn, hpn, hLn]
    change (1 - 1 / L n) * (1 - Real.log (L n) / L n - r n / L n) ^ 2 =
      1 / L n * (1 - 1 / L n) * (L n - Real.log (L n) - r n) ^ 2 / L n
    field_simp [hL_ne]
  have hS_div_L :
      Tendsto
        (fun n : ℕ =>
          Sᵥₙ (spikyUniformState (n + 3) (Nat.le_add_left 3 n)) / L n)
        atTop (𝓝 1) := by
    have hform :
        Tendsto
          (fun n : ℕ =>
            1 - uniformEntropyGap (spikyUniformState (n + 3) (Nat.le_add_left 3 n)) * (1 / L n))
          atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hD_tend.mul hinvL)
    refine hform.congr fun n => ?_
    obtain ⟨Ln, _, _, _, hLn_pos, _, hLn, _⟩ :=
      spikyUniformState_formulas (n + 3) (Nat.le_add_left 3 n)
    have hL_ne : L n ≠ 0 := by
      dsimp only [L, d]
      rw [← hLn]
      exact hLn_pos.ne'
    unfold uniformEntropyGap
    change 1 - (L n - Sᵥₙ (spikyUniformState (n + 3) (Nat.le_add_left 3 n))) * (1 / L n) =
      Sᵥₙ (spikyUniformState (n + 3) (Nat.le_add_left 3 n)) / L n
    field_simp [hL_ne]
    ring
  have hratio_tend :
      Tendsto
        (fun n : ℕ =>
          fluctuationToEntropyRatio (spikyUniformState (n + 3) (Nat.le_add_left 3 n)))
        atTop (𝓝 1) := by
    have hquot :
        Tendsto
          (fun n : ℕ =>
            (modularVariance (spikyUniformState (n + 3) (Nat.le_add_left 3 n)) / L n) /
              (Sᵥₙ (spikyUniformState (n + 3) (Nat.le_add_left 3 n)) / L n))
          atTop (𝓝 1) := by
      have h := hV_div_L.div hS_div_L one_ne_zero
      rw [div_one] at h
      exact h
    refine hquot.congr fun n => ?_
    obtain ⟨Ln, _, _, _, hLn_pos, _, hLn, _⟩ :=
      spikyUniformState_formulas (n + 3) (Nat.le_add_left 3 n)
    have hL_ne : L n ≠ 0 := by
      dsimp only [L, d]
      rw [← hLn]
      exact hLn_pos.ne'
    unfold fluctuationToEntropyRatio
    rw [div_div_div_cancel_right₀ hL_ne]
  exact ⟨hpos, hD_tend, hratio_tend⟩

end BoundsAndAsymptotics

section ConcreteWitnesses

private lemma perturbedUniformState_props (d : ℕ) (hd : 2 ≤ d) :
    0 < modularVariance (perturbedUniformState d hd) ∧
    0 < uniformEntropyGap (perturbedUniformState d hd) ∧
    uniformEntropyGap (perturbedUniformState d hd) ≤ ((d : ℝ) + 1) / (d : ℝ) ^ 3 := by
  have hd_pos : 0 < d := by omega
  have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h10 : i1 ≠ i0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [i0, i1] at hv
  have hi1_mem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h10, Finset.mem_univ i1⟩
  have hp0 : (perturbedUniformProb d hd i0 : ℝ) = ((d : ℝ) + 1) / (d : ℝ) ^ 2 := by
    change (if i0.val = 0 then ((d : ℝ) + 1) / (d : ℝ) ^ 2
      else if i0.val = 1 then ((d : ℝ) - 1) / (d : ℝ) ^ 2 else 1 / (d : ℝ)) = _
    simp [i0]
  have hp1 : (perturbedUniformProb d hd i1 : ℝ) = ((d : ℝ) - 1) / (d : ℝ) ^ 2 := by
    change (if i1.val = 0 then ((d : ℝ) + 1) / (d : ℝ) ^ 2
      else if i1.val = 1 then ((d : ℝ) - 1) / (d : ℝ) ^ 2 else 1 / (d : ℝ)) = _
    simp [i1]
  have hp0_pos : 0 < (perturbedUniformProb d hd i0 : ℝ) := by
    rw [hp0]
    exact div_pos (by linarith) (sq_pos_of_pos hd_rpos)
  have hp1_pos : 0 < (perturbedUniformProb d hd i1 : ℝ) := by
    rw [hp1]
    exact div_pos (by linarith) (sq_pos_of_pos hd_rpos)
  have hp1_lt_p0 : (perturbedUniformProb d hd i1 : ℝ) < (perturbedUniformProb d hd i0 : ℝ) := by
    rw [hp1, hp0]
    exact div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hd_rpos)
  have hV_pos : 0 < modularVariance (perturbedUniformState d hd) := by
    rw [perturbedUniformState, modularVariance_ofClassical_centered]
    let f : Fin d → ℝ := fun i =>
      if 0 < (perturbedUniformProb d hd i : ℝ) then
        (perturbedUniformProb d hd i : ℝ) *
          (-Real.log (perturbedUniformProb d hd i : ℝ) - Hₛ (perturbedUniformProb d hd)) ^ 2
      else 0
    change 0 < ∑ i : Fin d, f i
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i0),
      ← Finset.add_sum_erase (Finset.univ.erase i0) f hi1_mem]
    have hrest_nn : 0 ≤ ∑ i ∈ (Finset.univ.erase i0).erase i1, f i :=
      Finset.sum_nonneg fun i _ => by
        dsimp only [f]
        split_ifs
        · exact mul_nonneg Prob.zero_le_coe (sq_nonneg _)
        · exact le_rfl
    have hlog_ne :
        Real.log (perturbedUniformProb d hd i1 : ℝ) ≠
          Real.log (perturbedUniformProb d hd i0 : ℝ) :=
      (Real.log_lt_log hp1_pos hp1_lt_p0).ne
    have hfi0 : f i0 =
        (perturbedUniformProb d hd i0 : ℝ) *
          (-Real.log (perturbedUniformProb d hd i0 : ℝ) - Hₛ (perturbedUniformProb d hd)) ^ 2 := by
      dsimp only [f]
      simp [hp0_pos]
    have hfi1 : f i1 =
        (perturbedUniformProb d hd i1 : ℝ) *
          (-Real.log (perturbedUniformProb d hd i1 : ℝ) - Hₛ (perturbedUniformProb d hd)) ^ 2 := by
      dsimp only [f]
      simp [hp1_pos]
    have hpair_pos : 0 < f i0 + f i1 := by
      rw [hfi0, hfi1]
      by_cases h0 :
          -Real.log (perturbedUniformProb d hd i0 : ℝ) - Hₛ (perturbedUniformProb d hd) = 0
      · have h1 : -Real.log (perturbedUniformProb d hd i1 : ℝ) -
            Hₛ (perturbedUniformProb d hd) ≠ 0 := by
          intro h1
          apply hlog_ne
          linarith
        have hf1 :
            0 < (perturbedUniformProb d hd i1 : ℝ) *
              (-Real.log (perturbedUniformProb d hd i1 : ℝ) - Hₛ (perturbedUniformProb d hd)) ^ 2 :=
          mul_pos hp1_pos (sq_pos_of_ne_zero h1)
        have hf0 :
            0 ≤ (perturbedUniformProb d hd i0 : ℝ) *
              (-Real.log (perturbedUniformProb d hd i0 : ℝ) - Hₛ (perturbedUniformProb d hd)) ^ 2 :=
          mul_nonneg hp0_pos.le (sq_nonneg _)
        linarith
      · have hf0 :
            0 < (perturbedUniformProb d hd i0 : ℝ) *
              (-Real.log (perturbedUniformProb d hd i0 : ℝ) - Hₛ (perturbedUniformProb d hd)) ^ 2 :=
          mul_pos hp0_pos (sq_pos_of_ne_zero h0)
        have hf1 :
            0 ≤ (perturbedUniformProb d hd i1 : ℝ) *
              (-Real.log (perturbedUniformProb d hd i1 : ℝ) - Hₛ (perturbedUniformProb d hd)) ^ 2 :=
          mul_nonneg hp1_pos.le (sq_nonneg _)
        linarith
    linarith
  have hD_pos : 0 < uniformEntropyGap (perturbedUniformState d hd) :=
    uniformEntropyGap_pos_of_modularVariance_pos hV_pos
  have hD_le : uniformEntropyGap (perturbedUniformState d hd) ≤ ((d : ℝ) + 1) / (d : ℝ) ^ 3 := by
    rw [perturbedUniformState, uniformEntropyGap_ofClassical hd_pos]
    let g : Fin d → ℝ := fun i =>
      if 0 < (perturbedUniformProb d hd i : ℝ) then
        (perturbedUniformProb d hd i : ℝ) *
          Real.log ((d : ℝ) * (perturbedUniformProb d hd i : ℝ))
      else 0
    change ∑ i : Fin d, g i ≤ ((d : ℝ) + 1) / (d : ℝ) ^ 3
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i0),
      ← Finset.add_sum_erase (Finset.univ.erase i0) g hi1_mem]
    have hg_rest : ∑ i ∈ (Finset.univ.erase i0).erase i1, g i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
      have hne0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hv0 : i.val ≠ 0 := fun hz => hne0 (Fin.ext hz)
      have hv1 : i.val ≠ 1 := fun hz => hne1 (Fin.ext hz)
      have hpi : (perturbedUniformProb d hd i : ℝ) = 1 / (d : ℝ) := by
        change (if i.val = 0 then ((d : ℝ) + 1) / (d : ℝ) ^ 2
          else if i.val = 1 then ((d : ℝ) - 1) / (d : ℝ) ^ 2 else 1 / (d : ℝ)) = _
        simp [hv0, hv1]
      dsimp only [g]
      rw [hpi, one_div, mul_inv_cancel₀ hd_rpos.ne', Real.log_one, mul_zero]
      split_ifs <;> rfl
    have hg0 : g i0 ≤ ((d : ℝ) + 1) / (d : ℝ) ^ 3 := by
      dsimp only [g]
      simp only [hp0_pos, ite_true]
      rw [hp0]
      have hprod : (d : ℝ) * (((d : ℝ) + 1) / (d : ℝ) ^ 2) = 1 + 1 / (d : ℝ) := by
        field_simp [hd_rpos.ne']
      rw [hprod]
      have hlog : Real.log (1 + 1 / (d : ℝ)) ≤ 1 / (d : ℝ) := by
        have h1pos : 0 < 1 + 1 / (d : ℝ) := by positivity
        linarith [Real.log_le_sub_one_of_pos h1pos]
      have hcoeff_nn : 0 ≤ ((d : ℝ) + 1) / (d : ℝ) ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hlog hcoeff_nn
      have heq : (((d : ℝ) + 1) / (d : ℝ) ^ 2) * (1 / (d : ℝ)) =
          ((d : ℝ) + 1) / (d : ℝ) ^ 3 := by
        ring
      linarith
    have hg1 : g i1 ≤ 0 := by
      dsimp only [g]
      simp only [hp1_pos, ite_true]
      rw [hp1]
      have hprod : (d : ℝ) * (((d : ℝ) - 1) / (d : ℝ) ^ 2) = 1 - 1 / (d : ℝ) := by
        field_simp [hd_rpos.ne']
      rw [hprod]
      have hnn : 0 ≤ 1 - 1 / (d : ℝ) := by
        have : 1 / (d : ℝ) ≤ 1 := (div_le_one hd_rpos).mpr (by linarith)
        linarith
      have hle1 : 1 - 1 / (d : ℝ) ≤ 1 := by
        have : 0 ≤ 1 / (d : ℝ) := by positivity
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (by linarith) (sq_nonneg (d : ℝ))) (Real.log_nonpos hnn hle1)
    linarith
  exact ⟨hV_pos, hD_pos, hD_le⟩

private lemma witness_perturbed_two :
    let ρ : MState (Fin 2) := perturbedUniformState 2 (le_refl 2)
    Sᵥₙ ρ = 2 * Real.log 2 - (3 / 4 : ℝ) * Real.log 3 ∧
    uniformEntropyGap ρ = (3 / 4 : ℝ) * Real.log 3 - Real.log 2 ∧
    modularVariance ρ = (3 / 16 : ℝ) * Real.log 3 ^ 2 ∧
    0 < Sᵥₙ ρ ∧
    0 < uniformEntropyGap ρ ∧
    0 < modularVariance ρ ∧
    modularVariance ρ <
      (uniformEntropyGap ρ + Real.sqrt (uniformEntropyGap ρ / 2)) * Real.log 2 +
        Real.sqrt (uniformEntropyGap ρ / 2) := by
  dsimp only
  let ρ : MState (Fin 2) := perturbedUniformState 2 (le_refl 2)
  have hp0 : (perturbedUniformProb 2 (le_refl 2) 0 : ℝ) = 3 / 4 := by
    change (if (0 : Fin 2).val = 0 then ((2 : ℝ) + 1) / (2 : ℝ) ^ 2
      else if (0 : Fin 2).val = 1 then ((2 : ℝ) - 1) / (2 : ℝ) ^ 2 else 1 / (2 : ℝ)) = _
    norm_num
  have hp1 : (perturbedUniformProb 2 (le_refl 2) 1 : ℝ) = 1 / 4 := by
    change (if (1 : Fin 2).val = 0 then ((2 : ℝ) + 1) / (2 : ℝ) ^ 2
      else if (1 : Fin 2).val = 1 then ((2 : ℝ) - 1) / (2 : ℝ) ^ 2 else 1 / (2 : ℝ)) = _
    norm_num
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]
    norm_num
  have hlog34 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), hlog4]
  have hlog14 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, hlog4]
  have hS : Sᵥₙ ρ = 2 * Real.log 2 - (3 / 4 : ℝ) * Real.log 3 := by
    dsimp only [ρ]
    rw [perturbedUniformState, Sᵥₙ_ofClassical]
    unfold Hₛ H₁ Real.negMulLog
    rw [Fin.sum_univ_two, hp0, hp1, hlog34, hlog14]
    ring
  have hD : uniformEntropyGap ρ = (3 / 4 : ℝ) * Real.log 3 - Real.log 2 := by
    rw [uniformEntropyGap, hS]
    norm_num
    ring
  have hV : modularVariance ρ = (3 / 16 : ℝ) * Real.log 3 ^ 2 := by
    have hH : Hₛ (perturbedUniformProb 2 (le_refl 2)) =
        2 * Real.log 2 - (3 / 4 : ℝ) * Real.log 3 := by
      rw [← Sᵥₙ_ofClassical]
      exact hS
    change modularVariance (MState.ofClassical (perturbedUniformProb 2 (le_refl 2))) = _
    rw [modularVariance_ofClassical, Fin.sum_univ_two, hp0, hp1, hH, hlog34, hlog14]
    have hpos34 : (0 : ℝ) < 3 / 4 := by norm_num
    have hpos14 : (0 : ℝ) < 1 / 4 := by norm_num
    simp only [hpos34, hpos14, ite_true]
    ring
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < (70 / 100 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog3_gt : (3 / 2 : ℝ) * Real.log 2 < Real.log 3 := by
    have hlt : Real.log ((2 : ℝ) ^ (3 : ℕ)) < Real.log ((3 : ℝ) ^ (2 : ℕ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlt
    norm_num at hlt
    linarith
  have hlog3_lt : Real.log 3 < (8 / 5 : ℝ) * Real.log 2 := by
    have hlt : Real.log ((3 : ℝ) ^ (5 : ℕ)) < Real.log ((2 : ℝ) ^ (8 : ℕ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlt
    norm_num at hlt
    linarith
  have hS_pos : 0 < Sᵥₙ ρ := by rw [hS]; linarith
  have hD_pos : 0 < uniformEntropyGap ρ := by rw [hD]; linarith
  have hV_pos : 0 < modularVariance ρ := by
    rw [hV]
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    positivity
  have hslack :
      modularVariance ρ <
        (uniformEntropyGap ρ + Real.sqrt (uniformEntropyGap ρ / 2)) * Real.log 2 +
          Real.sqrt (uniformEntropyGap ρ / 2) := by
    have hD_gt : (8 / 100 : ℝ) < uniformEntropyGap ρ := by rw [hD]; linarith
    have hsqrt_gt : (2 / 10 : ℝ) < Real.sqrt (uniformEntropyGap ρ / 2) := by
      have hsq : ((2 / 10 : ℝ) ^ 2) < uniformEntropyGap ρ / 2 := by linarith
      have := Real.sqrt_lt_sqrt (by norm_num) hsq
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 10)] at this
    have hV_lt : modularVariance ρ < (24 / 100 : ℝ) := by
      rw [hV]
      have h3_lt : Real.log 3 < (112 / 100 : ℝ) := by linarith
      have h3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
      nlinarith only [h3_lt, h3_pos]
    nlinarith only [hD_gt, hsqrt_gt, hV_lt, hlog2_gt]
  exact ⟨hS, hD, hV, hS_pos, hD_pos, hV_pos, hslack⟩

private lemma spiky_three_real_ineq {L p q : ℝ}
    (hp_pos : 0 < p) (hq_pos : 0 < q)
    (hL : L = Real.log 3) (hp : p = 1 / L) (hq : q = (1 - p) / 2) :
    -(p * Real.log p + (1 - p) * Real.log q) < p * (1 - p) * (Real.log p - Real.log q) ^ 2 := by
  have hlog2_gt : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < (694 / 1000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hL_lo : (1097 / 1000 : ℝ) < L := by
    have hlt : Real.log ((2 : ℝ) ^ (19 : ℕ)) < Real.log ((3 : ℝ) ^ (12 : ℕ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlt
    norm_num at hlt
    rw [hL]
    linarith only [hlt, hlog2_gt]
  have hL_hi : L < (1111 / 1000 : ℝ) := by
    have hlt : Real.log ((3 : ℝ) ^ (10 : ℕ)) < Real.log ((2 : ℝ) ^ (16 : ℕ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlt
    norm_num at hlt
    rw [hL]
    linarith only [hlt, hlog2_lt]
  have hp_lo : (900 / 1000 : ℝ) < p := by
    rw [hp, lt_div_iff₀ (by linarith only [hL_lo])]
    linarith only [hL_hi]
  have hp_hi : p < (912 / 1000 : ℝ) := by
    rw [hp, div_lt_iff₀ (by linarith only [hL_lo])]
    linarith only [hL_lo]
  have hq_lo : (44 / 1000 : ℝ) < q := by rw [hq]; linarith only [hp_hi]
  have hq_hi : q < (50 / 1000 : ℝ) := by rw [hq]; linarith only [hp_lo]
  have hlogp_eq : Real.log p = -Real.log L := by
    rw [hp, one_div, Real.log_inv]
  have hlogL_le : Real.log L ≤ L - 1 := Real.log_le_sub_one_of_pos (by linarith only [hL_lo])
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith only [hL_lo])
  have hnq_pos : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq_pos (by linarith only [hq_hi]))
  have hneg_logq_lt : -Real.log q < (347 / 100 : ℝ) := by
    have hinv_lt : q⁻¹ < (2 : ℝ) ^ (5 : ℕ) := by
      rw [inv_lt_comm₀ hq_pos (by norm_num)]
      have h32 : (((2 : ℝ) ^ (5 : ℕ))⁻¹) < 44 / 1000 := by norm_num
      linarith only [h32, hq_lo]
    have hlog_lt : Real.log (q⁻¹) < Real.log ((2 : ℝ) ^ (5 : ℕ)) :=
      Real.log_lt_log (inv_pos.mpr hq_pos) hinv_lt
    rw [Real.log_inv, Real.log_pow] at hlog_lt
    norm_num at hlog_lt
    linarith only [hlog_lt, hlog2_lt]
  have hS_lt : -(p * Real.log p + (1 - p) * Real.log q) < (45 / 100 : ℝ) := by
    have hrew :
        -(p * Real.log p + (1 - p) * Real.log q) =
          p * Real.log L + (1 - p) * (-Real.log q) := by
      rw [hlogp_eq]
      ring
    rw [hrew]
    have h1 : p * Real.log L < (912 / 1000 : ℝ) * (111 / 1000 : ℝ) := by
      nlinarith only [hp_hi, hlogL_le, hL_hi, hlogL_pos]
    have h2 : (1 - p) * (-Real.log q) < (100 / 1000 : ℝ) * (347 / 100 : ℝ) := by
      nlinarith only [hp_lo, hneg_logq_lt, hnq_pos]
    linarith only [h1, h2]
  have hlog_pq_gt : (277 / 100 : ℝ) < Real.log p - Real.log q := by
    have hdiv_gt : (2 : ℝ) ^ (4 : ℕ) < p / q := by
      rw [lt_div_iff₀ hq_pos]
      have h16 : (2 : ℝ) ^ (4 : ℕ) = 16 := by norm_num
      rw [h16]
      linarith only [hp_lo, hq_hi]
    have hlog_gt : Real.log ((2 : ℝ) ^ (4 : ℕ)) < Real.log (p / q) :=
      Real.log_lt_log (by norm_num) hdiv_gt
    rw [Real.log_pow, Real.log_div hp_pos.ne' hq_pos.ne'] at hlog_gt
    norm_num at hlog_gt
    linarith only [hlog_gt, hlog2_gt]
  have hV_gt : (60 / 100 : ℝ) < p * (1 - p) * (Real.log p - Real.log q) ^ 2 := by
    have hsq_gt : (277 / 100 : ℝ) ^ 2 < (Real.log p - Real.log q) ^ 2 := by
      nlinarith only [hlog_pq_gt]
    have hp1p_gt : (79 / 1000 : ℝ) < p * (1 - p) := by
      nlinarith only [hp_lo, hp_hi]
    nlinarith only [hp1p_gt, hsq_gt]
  linarith only [hS_lt, hV_gt]

private lemma witness_spiky_three :
    let ρ : MState (Fin 3) := spikyUniformState 3 (le_refl 3)
    0 < Sᵥₙ ρ ∧
    0 < uniformEntropyGap ρ ∧
    Sᵥₙ ρ < modularVariance ρ ∧
    1 < fluctuationToEntropyRatio ρ := by
  dsimp only
  obtain ⟨L, p, q, _, _, _, hL, hp_pos, _, hp, _, hq_pos, _, hq, _, _, _, hS_eq, hV_eq, _, _⟩ :=
    spikyUniformState_formulas 3 (le_refl 3)
  have hpos := spikyUniformState_gap_and_fluctuationRatio_tendsto_one.1 3 (le_refl 3)
  have hSV :
      Sᵥₙ (spikyUniformState 3 (le_refl 3)) <
        modularVariance (spikyUniformState 3 (le_refl 3)) := by
    rw [hS_eq, hV_eq]
    have hL3 : L = Real.log 3 := by simpa using hL
    have hq2 : q = (1 - p) / 2 := by simpa using hq
    exact spiky_three_real_ineq hp_pos hq_pos hL3 hp hq2
  have hrat : 1 < fluctuationToEntropyRatio (spikyUniformState 3 (le_refl 3)) := by
    unfold fluctuationToEntropyRatio
    exact (one_lt_div hpos.1).mpr hSV
  exact ⟨hpos.1, hpos.2.1, hSV, hrat⟩

theorem entropy_fluctuation_concrete_witnesses :
    (0 < Sᵥₙ (MState.uniform : MState (Fin 4)) ∧
      Sᵥₙ (MState.uniform : MState (Fin 4)) = Real.log 4 ∧
      uniformEntropyGap (MState.uniform : MState (Fin 4)) = 0 ∧
      modularVariance (MState.uniform : MState (Fin 4)) = 0 ∧
      fluctuationToEntropyRatio (MState.uniform : MState (Fin 4)) = 0) ∧
    (∀ ρ : MState (Fin 1),
      Sᵥₙ ρ = 0 ∧ uniformEntropyGap ρ = 0 ∧ modularVariance ρ = 0) ∧
    (let ρ : MState (Fin 2) := perturbedUniformState 2 (le_refl 2);
      Sᵥₙ ρ = 2 * Real.log 2 - (3 / 4 : ℝ) * Real.log 3 ∧
      uniformEntropyGap ρ = (3 / 4 : ℝ) * Real.log 3 - Real.log 2 ∧
      modularVariance ρ = (3 / 16 : ℝ) * Real.log 3 ^ 2 ∧
      0 < Sᵥₙ ρ ∧
      0 < uniformEntropyGap ρ ∧
      0 < modularVariance ρ ∧
      modularVariance ρ <
        (uniformEntropyGap ρ + Real.sqrt (uniformEntropyGap ρ / 2)) * Real.log 2 +
          Real.sqrt (uniformEntropyGap ρ / 2)) ∧
    (let ρ : MState (Fin 3) := spikyUniformState 3 (le_refl 3);
      0 < Sᵥₙ ρ ∧
      0 < uniformEntropyGap ρ ∧
      Sᵥₙ ρ < modularVariance ρ ∧
      1 < fluctuationToEntropyRatio ρ) ∧
    (let ρ : ∀ n : ℕ, MState (Fin (n + 2)) :=
        fun n => perturbedUniformState (n + 2) (Nat.le_add_left 2 n);
      (∀ n : ℕ, 0 < uniformEntropyGap (ρ n) ∧ 0 < modularVariance (ρ n)) ∧
      Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop ∧
      Tendsto (fun n : ℕ => uniformEntropyGap (ρ n)) atTop (𝓝 0) ∧
      (∀ᶠ n : ℕ in atTop, modularVariance (ρ n) < Sᵥₙ (ρ n)) ∧
      Tendsto (fun n : ℕ => fluctuationToEntropyRatio (ρ n)) atTop (𝓝 0)) := by
  have hw_unif4 :
      0 < Sᵥₙ (MState.uniform : MState (Fin 4)) ∧
      Sᵥₙ (MState.uniform : MState (Fin 4)) = Real.log 4 ∧
      uniformEntropyGap (MState.uniform : MState (Fin 4)) = 0 ∧
      modularVariance (MState.uniform : MState (Fin 4)) = 0 ∧
      fluctuationToEntropyRatio (MState.uniform : MState (Fin 4)) = 0 := by
    have hS : Sᵥₙ (MState.uniform : MState (Fin 4)) = Real.log 4 := by
      rw [MState.uniform, Sᵥₙ_ofClassical, Hₛ_uniform, Finset.card_univ, Fintype.card_fin]
      norm_num
    have hS_pos : 0 < Sᵥₙ (MState.uniform : MState (Fin 4)) := by
      rw [hS]
      exact Real.log_pos (by norm_num)
    have hD : uniformEntropyGap (MState.uniform : MState (Fin 4)) = 0 := by
      rw [uniformEntropyGap, hS]
      norm_num
    have hV : modularVariance (MState.uniform : MState (Fin 4)) = 0 := by
      have hbd := modularVariance_le_of_uniformEntropyGap (MState.uniform : MState (Fin 4))
      have hle := hbd.2.2.2
      rw [hD] at hle
      norm_num at hle
      linarith [hbd.2.2.1]
    have hR : fluctuationToEntropyRatio (MState.uniform : MState (Fin 4)) = 0 := by
      rw [fluctuationToEntropyRatio, hV, zero_div]
    exact ⟨hS_pos, hS, hD, hV, hR⟩
  have hw_fin1 :
      ∀ ρ : MState (Fin 1),
        Sᵥₙ ρ = 0 ∧ uniformEntropyGap ρ = 0 ∧ modularVariance ρ = 0 := by
    intro ρ
    have hS : Sᵥₙ ρ = 0 := by
      have hle := Sᵥₙ_le_log_d ρ
      rw [Finset.card_univ, Fintype.card_fin, Nat.cast_one, Real.log_one] at hle
      exact le_antisymm hle (Sᵥₙ_nonneg ρ)
    have hD : uniformEntropyGap ρ = 0 := by
      rw [uniformEntropyGap, hS]
      simp
    have hV : modularVariance ρ = 0 := by
      have hbd := modularVariance_le_of_uniformEntropyGap ρ
      have hle := hbd.2.2.2
      rw [hD] at hle
      norm_num at hle
      linarith [hbd.2.2.1]
    exact ⟨hS, hD, hV⟩
  have hw_fam :
      let ρ : ∀ n : ℕ, MState (Fin (n + 2)) :=
        fun n => perturbedUniformState (n + 2) (Nat.le_add_left 2 n)
      (∀ n : ℕ, 0 < uniformEntropyGap (ρ n) ∧ 0 < modularVariance (ρ n)) ∧
      Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop ∧
      Tendsto (fun n : ℕ => uniformEntropyGap (ρ n)) atTop (𝓝 0) ∧
      (∀ᶠ n : ℕ in atTop, modularVariance (ρ n) < Sᵥₙ (ρ n)) ∧
      Tendsto (fun n : ℕ => fluctuationToEntropyRatio (ρ n)) atTop (𝓝 0) := by
    dsimp only
    let ρ : ∀ n : ℕ, MState (Fin (n + 2)) :=
      fun n => perturbedUniformState (n + 2) (Nat.le_add_left 2 n)
    have hpos : ∀ n : ℕ, 0 < uniformEntropyGap (ρ n) ∧ 0 < modularVariance (ρ n) := fun n =>
      let hp := perturbedUniformState_props (n + 2) (Nat.le_add_left 2 n)
      ⟨hp.2.1, hp.1⟩
    have hd_top : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
    have hD_zero : Tendsto (fun n : ℕ => uniformEntropyGap (ρ n)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ => (((n + 2 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hd_top
      have hupper :
          Tendsto (fun n : ℕ => (((n + 2 : ℕ) : ℝ) + 1) / ((n + 2 : ℕ) : ℝ) ^ 3)
            atTop (𝓝 0) := by
        have hform :
            Tendsto
              (fun n : ℕ => (((n + 2 : ℕ) : ℝ))⁻¹ ^ 2 + (((n + 2 : ℕ) : ℝ))⁻¹ ^ 3)
              atTop (𝓝 0) := by
          simpa using (hinv.pow 2).add (hinv.pow 3)
        refine hform.congr fun n => ?_
        have hne : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hne]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
      · exact Filter.Eventually.of_forall fun n =>
          (modularVariance_le_of_uniformEntropyGap (ρ n)).2.1
      · exact Filter.Eventually.of_forall fun n =>
          (perturbedUniformState_props (n + 2) (Nat.le_add_left 2 n)).2.2
    have hasym := nearUniform_fluctuation_asymptotics (fun n => n + 2) ρ hd_top
    have hV_lt_S : ∀ᶠ n : ℕ in atTop, modularVariance (ρ n) < Sᵥₙ (ρ n) := by
      refine hasym.1 ⟨(1 / 4 : ℝ), by norm_num, ?_⟩
      filter_upwards [hD_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hn
      exact hn.le
    have hrat_zero : Tendsto (fun n : ℕ => fluctuationToEntropyRatio (ρ n)) atTop (𝓝 0) :=
      (hasym.2 hD_zero).2.2
    exact ⟨hpos, hd_top, hD_zero, hV_lt_S, hrat_zero⟩
  exact ⟨hw_unif4, hw_fin1, witness_perturbed_two, witness_spiky_three, hw_fam⟩

end ConcreteWitnesses

section SharpThreshold

def spikyUniformProbParam (c : ℝ) (d : ℕ) (hd : 3 ≤ d) : ProbDistribution (Fin d) :=
  if h : 0 < c ∧ c < Real.log (d : ℝ) then
    ProbDistribution.mk'
      (fun i : Fin d =>
        if i.val = 0 then
          c / Real.log (d : ℝ)
        else
          (1 - c / Real.log (d : ℝ)) / ((d - 1 : ℕ) : ℝ))
      (fun i => by
        have hexp : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have h3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hlog_gt : (1 : ℝ) < Real.log (d : ℝ) := by
          calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
            _ < Real.log (d : ℝ) := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le hexp h3)
        have hlog_pos : 0 < Real.log (d : ℝ) := lt_trans zero_lt_one hlog_gt
        have hsub_pos : 0 < 1 - c / Real.log (d : ℝ) :=
          sub_pos.mpr ((div_lt_one hlog_pos).mpr h.2)
        have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        split_ifs
        · exact div_nonneg h.1.le hlog_pos.le
        · exact div_nonneg hsub_pos.le hd1_pos.le)
      (by
        let i0 : Fin d := ⟨0, by omega⟩
        have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin d))
          (fun i : Fin d =>
            if i.val = 0 then c / Real.log (d : ℝ)
            else (1 - c / Real.log (d : ℝ)) / ((d - 1 : ℕ) : ℝ))
          (Finset.mem_univ i0)
        rw [← hsplit]
        have h0 :
            (if i0.val = 0 then c / Real.log (d : ℝ)
              else (1 - c / Real.log (d : ℝ)) / ((d - 1 : ℕ) : ℝ)) =
            c / Real.log (d : ℝ) := by
          simp [i0]
        rw [h0]
        have hconst :
            ∑ i ∈ Finset.univ.erase i0,
              (if i.val = 0 then c / Real.log (d : ℝ)
                else (1 - c / Real.log (d : ℝ)) / ((d - 1 : ℕ) : ℝ)) =
            ∑ _i ∈ Finset.univ.erase i0,
              (1 - c / Real.log (d : ℝ)) / ((d - 1 : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
          have hval : i.val ≠ 0 := fun hz => hne (Fin.ext hz)
          simp [hval]
        rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hd1ne : ((d - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [mul_div_cancel₀ _ hd1ne]
        ring)
  else
    letI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    ProbDistribution.uniform

def spikyUniformStateParam (c : ℝ) (d : ℕ) (hd : 3 ≤ d) : MState (Fin d) :=
  MState.ofClassical (spikyUniformProbParam c d hd)

theorem modularVariance_le_tailSplit {d : ℕ} (ρ : MState (Fin d)) {t : ℝ} (ht : 1 < t) :
    0 < d ∧
    modularVariance ρ ≤
      (t / (t - 1)) * uniformEntropyGap ρ * Real.log (d : ℝ) + t ^ 2 + 1 := by
  have hd_pos : 0 < d := d_pos_of_mstate ρ
  have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hd_ne : (d : ℝ) ≠ 0 := hd_rpos.ne'
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd_ge1
  have ht_pos : 0 < t := lt_trans zero_lt_one ht
  have ht1_pos : 0 < t - 1 := sub_pos.mpr ht
  let p : Fin d → ℝ := fun i => (ρ.spectrum i : ℝ)
  let x : Fin d → ℝ := fun i => (d : ℝ) * p i
  let K : ℝ := Real.exp t
  have hK_pos : 0 < K := Real.exp_pos t
  have hK_gt1 : 1 < K := by
    dsimp only [K]
    exact Real.one_lt_exp_iff.mpr ht_pos
  have hp_nn : ∀ i : Fin d, 0 ≤ p i := fun _ => Prob.zero_le_coe
  have hp_sum : ∑ i : Fin d, p i = 1 := ρ.spectrum.normalized
  have hinner_spec :
      ⟪ρ.M, ρ.M.log ^ 2⟫ = ∑ i : Fin d, p i * Real.log (p i) ^ 2 := by
    rw [log_sq_eq_cfc, HermitianMat.inner_eq_re_trace, HermitianMat.trace_mul_cfc]
    refine Finset.sum_congr rfl fun i _ => ?_
    change p i * (if 0 < p i then Real.log (p i) ^ 2 else 0) = p i * Real.log (p i) ^ 2
    rcases (hp_nn i).eq_or_lt with h0 | hpos
    · simp [← h0]
    · simp [hpos]
  have hS_spec : ∑ i : Fin d, p i * Real.log (p i) = -Sᵥₙ ρ := by
    unfold Sᵥₙ Hₛ H₁ Real.negMulLog
    simp only [neg_mul, Finset.sum_neg_distrib, neg_neg]
    rfl
  have hgap_sum : uniformEntropyGap ρ = ∑ i : Fin d, p i * Real.log (x i) := by
    rw [(uniformEntropyGap_eq_sum_scaled_log ρ).2]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if 0 < p i then p i * Real.log (x i) else 0) = p i * Real.log (x i)
    rcases (hp_nn i).eq_or_lt with h0 | hpos
    · simp [← h0]
    · simp [hpos]
  have hvar_le_sq : modularVariance ρ ≤ ∑ i : Fin d, p i * Real.log (x i) ^ 2 := by
    have hterm : ∀ i : Fin d,
        p i * Real.log (x i) ^ 2 =
          p i * Real.log (p i) ^ 2 +
            2 * Real.log (d : ℝ) * (p i * Real.log (p i)) +
            Real.log (d : ℝ) ^ 2 * p i := by
      intro i
      by_cases hp0 : p i = 0
      · simp [hp0]
      · dsimp only [x]
        rw [Real.log_mul hd_ne hp0]
        ring
    have hsum_eq :
        ∑ i : Fin d, p i * Real.log (x i) ^ 2 =
          modularVariance ρ + uniformEntropyGap ρ ^ 2 := by
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← hinner_spec, hS_spec, hp_sum, modularVariance, uniformEntropyGap]
      ring
    nlinarith [hsum_eq, sq_nonneg (uniformEntropyGap ρ)]
  let Shi : Finset (Fin d) := Finset.univ.filter fun i => K < x i
  let Slo : Finset (Fin d) := Finset.univ.filter fun i => ¬ K < x i
  have hpart : ∀ f : Fin d → ℝ, (∑ i ∈ Shi, f i) + (∑ i ∈ Slo, f i) = ∑ i : Fin d, f i :=
    fun f => Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => K < x i) f
  have hlo_sq : ∑ i ∈ Slo, p i * Real.log (x i) ^ 2 ≤ t ^ 2 + 1 := by
    let S1 : Finset (Fin d) := Slo.filter fun i => x i ≤ 1
    let Smid : Finset (Fin d) := Slo.filter fun i => ¬ x i ≤ 1
    have hsplit_lo :
        (∑ i ∈ S1, p i * Real.log (x i) ^ 2) + (∑ i ∈ Smid, p i * Real.log (x i) ^ 2) =
          ∑ i ∈ Slo, p i * Real.log (x i) ^ 2 :=
      Finset.sum_filter_add_sum_filter_not Slo (fun i => x i ≤ 1)
        (fun i => p i * Real.log (x i) ^ 2)
    have hS1_le : ∑ i ∈ S1, p i * Real.log (x i) ^ 2 ≤ 1 := by
      have hpoint : ∑ i ∈ S1, p i * Real.log (x i) ^ 2 ≤ ∑ _i ∈ S1, (d : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hx1 : x i ≤ 1 := (Finset.mem_filter.mp hi).2
        have hx_nn : 0 ≤ x i := mul_nonneg hd_rpos.le (hp_nn i)
        have hxl : x i * Real.log (x i) ^ 2 ≤ 1 := by
          rcases hx_nn.eq_or_lt with h0 | hxpos
          · simp [← h0]
          · linarith [mul_log_sq_le_one_sub hxpos hx1]
        have heq : p i * Real.log (x i) ^ 2 = (d : ℝ)⁻¹ * (x i * Real.log (x i) ^ 2) := by
          dsimp only [x]
          rw [← mul_assoc, inv_mul_cancel_left₀ hd_ne]
        rw [heq]
        calc (d : ℝ)⁻¹ * (x i * Real.log (x i) ^ 2)
          _ ≤ (d : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hxl (inv_nonneg.mpr hd_rpos.le)
          _ = (d : ℝ)⁻¹ := mul_one _
      have huniv : ∑ _i ∈ S1, (d : ℝ)⁻¹ ≤ ∑ _i : Fin d, (d : ℝ)⁻¹ :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => inv_nonneg.mpr hd_rpos.le
      have hcard : ∑ _i : Fin d, (d : ℝ)⁻¹ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_inv_cancel₀ hd_ne]
      linarith
    have hSmid_le : ∑ i ∈ Smid, p i * Real.log (x i) ^ 2 ≤ t ^ 2 := by
      have hpoint : ∑ i ∈ Smid, p i * Real.log (x i) ^ 2 ≤ ∑ i ∈ Smid, p i * t ^ 2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hmem := Finset.mem_filter.mp hi
        have hx_gt1 : 1 < x i := not_le.mp hmem.2
        have hx_leK : x i ≤ K := not_lt.mp (Finset.mem_filter.mp hmem.1).2
        have hx_pos : 0 < x i := lt_trans zero_lt_one hx_gt1
        have hlog_nn : 0 ≤ Real.log (x i) := Real.log_nonneg hx_gt1.le
        have hlog_le : Real.log (x i) ≤ t := by
          calc Real.log (x i)
            _ ≤ Real.log K := Real.log_le_log hx_pos hx_leK
            _ = t := Real.log_exp t
        have hsq : Real.log (x i) ^ 2 ≤ t ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_left hsq (hp_nn i)
      have huniv : ∑ i ∈ Smid, p i * t ^ 2 ≤ ∑ i : Fin d, p i * t ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun i => mul_nonneg (hp_nn i) (sq_nonneg t)
      have htot : ∑ i : Fin d, p i * t ^ 2 = t ^ 2 := by
        rw [← Finset.sum_mul, hp_sum, one_mul]
      linarith
    linarith
  let m : ℝ := ∑ i ∈ Shi, p i
  let Dhi : ℝ := ∑ i ∈ Shi, p i * Real.log (x i)
  let Dlo : ℝ := ∑ i ∈ Slo, p i * Real.log (x i)
  have hm_lo : ∑ i ∈ Slo, p i = 1 - m := by
    have hsp := hpart p
    rw [hp_sum] at hsp
    dsimp only [m]
    linarith
  have hDlo_ge : -m ≤ Dlo := by
    have hpoint : ∑ i ∈ Slo, (p i - (d : ℝ)⁻¹) ≤ Dlo := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hx_nn : 0 ≤ x i := mul_nonneg hd_rpos.le (hp_nn i)
      have hxl : x i - 1 ≤ x i * Real.log (x i) := by
        rcases hx_nn.eq_or_lt with h0 | hxpos
        · simp [← h0]
        · linarith [neg_mul_log_le_one_sub hxpos]
      have hmul := mul_le_mul_of_nonneg_left hxl (inv_nonneg.mpr hd_rpos.le)
      have hlhs : (d : ℝ)⁻¹ * (x i - 1) = p i - (d : ℝ)⁻¹ := by
        dsimp only [x]
        rw [mul_sub, mul_one, inv_mul_cancel_left₀ hd_ne]
      have hrhs : (d : ℝ)⁻¹ * (x i * Real.log (x i)) = p i * Real.log (x i) := by
        dsimp only [x]
        rw [← mul_assoc, inv_mul_cancel_left₀ hd_ne]
      linarith
    have hsub : ∑ i ∈ Slo, (p i - (d : ℝ)⁻¹) = (∑ i ∈ Slo, p i) - ∑ _i ∈ Slo, (d : ℝ)⁻¹ :=
      Finset.sum_sub_distrib p (fun _ => (d : ℝ)⁻¹)
    have hcard_le : ∑ _i ∈ Slo, (d : ℝ)⁻¹ ≤ 1 := by
      have huniv : ∑ _i ∈ Slo, (d : ℝ)⁻¹ ≤ ∑ _i : Fin d, (d : ℝ)⁻¹ :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => inv_nonneg.mpr hd_rpos.le
      have htot : ∑ _i : Fin d, (d : ℝ)⁻¹ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_inv_cancel₀ hd_ne]
      linarith
    linarith
  have hD_split : Dhi + Dlo = uniformEntropyGap ρ := by
    rw [hgap_sum]
    exact hpart fun i => p i * Real.log (x i)
  have hDhi_le_Dm : Dhi ≤ uniformEntropyGap ρ + m := by linarith
  have hmt_le_Dhi : m * t ≤ Dhi := by
    dsimp only [m, Dhi]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hx_gtK : K < x i := (Finset.mem_filter.mp hi).2
    have hlog_gt : t < Real.log (x i) := by
      calc t = Real.log K := (Real.log_exp t).symm
        _ < Real.log (x i) := Real.log_lt_log hK_pos hx_gtK
    exact mul_le_mul_of_nonneg_left hlog_gt.le (hp_nn i)
  have hm_le : m ≤ uniformEntropyGap ρ / (t - 1) := by
    rw [le_div_iff₀ ht1_pos]
    linarith
  have hDhi_le : Dhi ≤ (t / (t - 1)) * uniformEntropyGap ρ := by
    have hrew :
        uniformEntropyGap ρ + uniformEntropyGap ρ / (t - 1) =
          (t / (t - 1)) * uniformEntropyGap ρ := by
      field_simp [ht1_pos.ne']
      ring
    linarith
  have hhi_sq : ∑ i ∈ Shi, p i * Real.log (x i) ^ 2 ≤ Real.log (d : ℝ) * Dhi := by
    dsimp only [Dhi]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hx_gtK : K < x i := (Finset.mem_filter.mp hi).2
    have hx_gt1 : 1 < x i := lt_trans hK_gt1 hx_gtK
    have hx_pos : 0 < x i := lt_trans zero_lt_one hx_gt1
    have hx_le_d : x i ≤ (d : ℝ) := by
      dsimp only [x]
      have hle1 : p i ≤ 1 := Prob.coe_le_one
      nlinarith
    have hlog_nn : 0 ≤ Real.log (x i) := Real.log_nonneg hx_gt1.le
    have hlog_le : Real.log (x i) ≤ Real.log (d : ℝ) := Real.log_le_log hx_pos hx_le_d
    have hprod_nn : 0 ≤ p i * Real.log (x i) := mul_nonneg (hp_nn i) hlog_nn
    calc p i * Real.log (x i) ^ 2
      _ = Real.log (x i) * (p i * Real.log (x i)) := by ring
      _ ≤ Real.log (d : ℝ) * (p i * Real.log (x i)) :=
          mul_le_mul_of_nonneg_right hlog_le hprod_nn
  have hhi_bound :
      ∑ i ∈ Shi, p i * Real.log (x i) ^ 2 ≤
        (t / (t - 1)) * uniformEntropyGap ρ * Real.log (d : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hDhi_le hlogd_nn
    linarith
  have hsplit_sq := hpart fun i => p i * Real.log (x i) ^ 2
  exact ⟨hd_pos, by linarith⟩

theorem nearUniform_fluctuation_oneNat_asymptotics
    {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (ρ : ∀ n : ℕ, MState (Fin (d n))) :
    (∀ δ : ℝ,
      (∀ᶠ n : ℕ in atTop, uniformEntropyGap (ρ n) ≤ δ) →
      ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop,
        0 < Sᵥₙ (ρ n) ∧ modularVariance (ρ n) / Sᵥₙ (ρ n) < δ + ε) ∧
    (∀ δ : ℝ, δ < 1 →
      (∀ᶠ n : ℕ in atTop, uniformEntropyGap (ρ n) ≤ δ) →
      ∀ᶠ n : ℕ in atTop, modularVariance (ρ n) < Sᵥₙ (ρ n)) := by
  have hd_real : Tendsto (fun n : ℕ => (d n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hd
  have hlog_top : Tendsto (fun n : ℕ => Real.log (d n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hd_real
  have hpart1 :
      ∀ δ : ℝ,
        (∀ᶠ n : ℕ in atTop, uniformEntropyGap (ρ n) ≤ δ) →
        ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n : ℕ in atTop,
          0 < Sᵥₙ (ρ n) ∧ modularVariance (ρ n) / Sᵥₙ (ρ n) < δ + ε := by
    intro δ hδ_ev ε hε
    have hδ_nn : 0 ≤ δ := by
      obtain ⟨n₀, hn₀⟩ := hδ_ev.exists
      exact le_trans (modularVariance_le_of_uniformEntropyGap (ρ n₀)).2.1 hn₀
    set t : ℝ := 2 * δ / ε + 2
    have ht_gt1 : 1 < t := by
      dsimp only [t]
      have hdiv_nn : 0 ≤ 2 * δ / ε := by positivity
      linarith
    have ht1_pos : 0 < t - 1 := sub_pos.mpr ht_gt1
    have hcoef_nn : 0 ≤ t / (t - 1) := div_nonneg (by linarith) ht1_pos.le
    set α : ℝ := (t / (t - 1)) * δ
    have hα_lt : α < δ + ε / 2 := by
      have hdiff : (δ + ε / 2) * (t - 1) - t * δ = ε / 2 := by
        dsimp only [t]
        field_simp [hε.ne']
        ring
      have hmul_lt : t * δ < (δ + ε / 2) * (t - 1) := by linarith
      have hrew : α = (t * δ) / (t - 1) := by
        dsimp only [α]
        ring
      rw [hrew, div_lt_iff₀ ht1_pos]
      exact hmul_lt
    set η : ℝ := (δ + ε) - α
    have hη_pos : 0 < η := by
      dsimp only [η]
      linarith
    set M : ℝ := max (δ + 1) (((δ + ε) * δ + t ^ 2 + 2) / η)
    have hlog_big : ∀ᶠ n : ℕ in atTop, M ≤ Real.log (d n : ℝ) :=
      hlog_top.eventually (Filter.eventually_ge_atTop M)
    filter_upwards [hδ_ev, hlog_big] with n hnδ hnlog
    have hlog_ge_δ1 : δ + 1 ≤ Real.log (d n : ℝ) := le_trans (le_max_left _ _) hnlog
    have hlog_ge_rhs : ((δ + ε) * δ + t ^ 2 + 2) / η ≤ Real.log (d n : ℝ) :=
      le_trans (le_max_right _ _) hnlog
    have hlog_nn : 0 ≤ Real.log (d n : ℝ) := by linarith
    have hS_eq : Sᵥₙ (ρ n) = Real.log (d n : ℝ) - uniformEntropyGap (ρ n) := by
      unfold uniformEntropyGap
      ring
    have hS_ge : Real.log (d n : ℝ) - δ ≤ Sᵥₙ (ρ n) := by linarith
    have hS_pos : 0 < Sᵥₙ (ρ n) := by linarith
    have hbd := (modularVariance_le_tailSplit (ρ n) ht_gt1).2
    have hV_le : modularVariance (ρ n) ≤ α * Real.log (d n : ℝ) + t ^ 2 + 1 := by
      have h1 : (t / (t - 1)) * uniformEntropyGap (ρ n) ≤ α :=
        mul_le_mul_of_nonneg_left hnδ hcoef_nn
      have h2 :
          (t / (t - 1)) * uniformEntropyGap (ρ n) * Real.log (d n : ℝ) ≤
            α * Real.log (d n : ℝ) :=
        mul_le_mul_of_nonneg_right h1 hlog_nn
      linarith
    have hη_mul : (δ + ε) * δ + t ^ 2 + 2 ≤ Real.log (d n : ℝ) * η :=
      (div_le_iff₀ hη_pos).mp hlog_ge_rhs
    have hδe_pos : 0 < δ + ε := by linarith
    have hmul_S : (δ + ε) * (Real.log (d n : ℝ) - δ) ≤ (δ + ε) * Sᵥₙ (ρ n) :=
      mul_le_mul_of_nonneg_left hS_ge hδe_pos.le
    have hV_lt : modularVariance (ρ n) < (δ + ε) * Sᵥₙ (ρ n) := by
      dsimp only [η] at hη_mul
      linarith
    exact ⟨hS_pos, (div_lt_iff₀ hS_pos).mpr hV_lt⟩
  refine ⟨hpart1, ?_⟩
  intro δ hδ_lt hδ_ev
  filter_upwards [hpart1 δ hδ_ev (1 - δ) (sub_pos.mpr hδ_lt)] with n ⟨hS_pos, hrat⟩
  have hrat1 : modularVariance (ρ n) / Sᵥₙ (ρ n) < 1 := by linarith
  exact (div_lt_one hS_pos).mp hrat1

private lemma spikyUniformStateParam_formulas {c : ℝ} (hc : 0 < c) (d : ℕ) (hd : 3 ≤ d)
    (hcL : c < Real.log (d : ℝ)) :
    ∃ L p q r : ℝ,
      0 < L ∧ 1 < L ∧ L = Real.log (d : ℝ) ∧
      0 < p ∧ p < 1 ∧ p = c / L ∧
      0 < ((d - 1 : ℕ) : ℝ) ∧
      0 < q ∧ q = (1 - p) / ((d - 1 : ℕ) : ℝ) ∧
      0 < 1 - p ∧ 0 < 1 - 1 / (d : ℝ) ∧
      r = Real.log (1 - p) - Real.log (1 - 1 / (d : ℝ)) ∧
      Sᵥₙ (spikyUniformStateParam c d hd) = -(p * Real.log p + (1 - p) * Real.log q) ∧
      modularVariance (spikyUniformStateParam c d hd) =
        p * (1 - p) * (Real.log p - Real.log q) ^ 2 ∧
      uniformEntropyGap (spikyUniformStateParam c d hd) =
        c + c * (Real.log c / L) - c * (Real.log L / L) + (1 - p) * r ∧
      modularVariance (spikyUniformStateParam c d hd) =
        p * (1 - p) * (L + Real.log c - Real.log L - r) ^ 2 := by
  set L : ℝ := Real.log (d : ℝ)
  set p : ℝ := c / L
  set q : ℝ := (1 - c / L) / ((d - 1 : ℕ) : ℝ)
  set r : ℝ := Real.log (1 - c / L) - Real.log (1 - 1 / (d : ℝ))
  have hexp : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hL_gt : (1 : ℝ) < L := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (d : ℝ) := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le hexp hd3)
  have hL_pos : 0 < L := lt_trans zero_lt_one hL_gt
  have hp_pos : 0 < p := div_pos hc hL_pos
  have hp_lt1 : p < 1 := (div_lt_one hL_pos).mpr hcL
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
  have hd1_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by rw [hd1_cast]; linarith
  have hq_pos : 0 < q := div_pos h1p_pos hd1_pos
  let i0 : Fin d := ⟨0, by omega⟩
  have hcond : 0 < c ∧ c < Real.log (d : ℝ) := ⟨hc, hcL⟩
  have hprob_val : ∀ i : Fin d,
      (spikyUniformProbParam c d hd i : ℝ) = if i = i0 then p else q := by
    intro i
    have hsp : spikyUniformProbParam c d hd =
        ProbDistribution.mk'
          (fun j : Fin d =>
            if j.val = 0 then c / Real.log (d : ℝ)
            else (1 - c / Real.log (d : ℝ)) / ((d - 1 : ℕ) : ℝ))
          (fun j => by
            have hsub_pos : 0 < 1 - c / Real.log (d : ℝ) :=
              sub_pos.mpr ((div_lt_one hL_pos).mpr hcL)
            split_ifs
            · exact div_nonneg hc.le hL_pos.le
            · exact div_nonneg hsub_pos.le hd1_pos.le)
          (by
            have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin d))
              (fun j : Fin d =>
                if j.val = 0 then c / Real.log (d : ℝ)
                else (1 - c / Real.log (d : ℝ)) / ((d - 1 : ℕ) : ℝ))
              (Finset.mem_univ i0)
            rw [← hsplit]
            have h0 :
                (if i0.val = 0 then c / Real.log (d : ℝ)
                  else (1 - c / Real.log (d : ℝ)) / ((d - 1 : ℕ) : ℝ)) =
                c / Real.log (d : ℝ) := by
              simp [i0]
            rw [h0]
            have hconst :
                ∑ j ∈ Finset.univ.erase i0,
                  (if j.val = 0 then c / Real.log (d : ℝ)
                    else (1 - c / Real.log (d : ℝ)) / ((d - 1 : ℕ) : ℝ)) =
                ∑ _j ∈ Finset.univ.erase i0,
                  (1 - c / Real.log (d : ℝ)) / ((d - 1 : ℕ) : ℝ) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hne : j ≠ i0 := (Finset.mem_erase.mp hj).1
              have hval : j.val ≠ 0 := fun hz => hne (Fin.ext hz)
              simp [hval]
            rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_div_cancel₀ _ hd1_pos.ne']
            ring) := by
      unfold spikyUniformProbParam
      rw [dite_eq_left hcond]
    rw [hsp]
    change (if i.val = 0 then p else q) = if i = i0 then p else q
    have hiff : i.val = 0 ↔ i = i0 := ⟨fun h => Fin.ext h, fun h => by subst h; rfl⟩
    simp [hiff]
  have hprob_pos : ∀ i : Fin d, 0 < (spikyUniformProbParam c d hd i : ℝ) := fun i => by
    rw [hprob_val i]
    split_ifs
    · exact hp_pos
    · exact hq_pos
  have hcard_erase : ((Finset.univ.erase i0).card : ℝ) = ((d - 1 : ℕ) : ℝ) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
  have hd1_q : ((d - 1 : ℕ) : ℝ) * q = 1 - p := by
    dsimp only [q, p]
    exact mul_div_cancel₀ _ hd1_pos.ne'
  have hS_eq :
      Sᵥₙ (spikyUniformStateParam c d hd) = -(p * Real.log p + (1 - p) * Real.log q) := by
    rw [spikyUniformStateParam, Sᵥₙ_ofClassical]
    unfold Hₛ H₁ Real.negMulLog
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    have h0 :
        -(spikyUniformProbParam c d hd i0 : ℝ) * Real.log (spikyUniformProbParam c d hd i0 : ℝ) =
        -(p * Real.log p) := by
      rw [hprob_val i0]
      simp
    have hrest :
        ∑ i ∈ Finset.univ.erase i0,
          -(spikyUniformProbParam c d hd i : ℝ) * Real.log (spikyUniformProbParam c d hd i : ℝ) =
        -((1 - p) * Real.log q) := by
      have hconst :
          ∑ i ∈ Finset.univ.erase i0,
            -(spikyUniformProbParam c d hd i : ℝ) * Real.log (spikyUniformProbParam c d hd i : ℝ) =
          ∑ _i ∈ Finset.univ.erase i0, -(q * Real.log q) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
        simp [hprob_val i, hne]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, hcard_erase]
      calc ((d - 1 : ℕ) : ℝ) * -(q * Real.log q)
        _ = -(((d - 1 : ℕ) : ℝ) * q * Real.log q) := by ring
        _ = -((1 - p) * Real.log q) := by rw [hd1_q]
    rw [h0, hrest]
    ring
  have hV_eq :
      modularVariance (spikyUniformStateParam c d hd) =
        p * (1 - p) * (Real.log p - Real.log q) ^ 2 := by
    rw [spikyUniformStateParam, modularVariance_ofClassical]
    have hS' : Hₛ (spikyUniformProbParam c d hd) = -(p * Real.log p + (1 - p) * Real.log q) := by
      rw [← Sᵥₙ_ofClassical]
      exact hS_eq
    have hdrop :
        (∑ i : Fin d,
            if 0 < (spikyUniformProbParam c d hd i : ℝ) then
              (spikyUniformProbParam c d hd i : ℝ) *
                Real.log (spikyUniformProbParam c d hd i : ℝ) ^ 2
            else 0) =
          ∑ i : Fin d,
            (spikyUniformProbParam c d hd i : ℝ) *
              Real.log (spikyUniformProbParam c d hd i : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by simp [hprob_pos i]
    rw [hS', hdrop, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    have h0 :
        (spikyUniformProbParam c d hd i0 : ℝ) *
          Real.log (spikyUniformProbParam c d hd i0 : ℝ) ^ 2 =
        p * Real.log p ^ 2 := by
      rw [hprob_val i0]
      simp
    have hrest :
        ∑ i ∈ Finset.univ.erase i0,
          (spikyUniformProbParam c d hd i : ℝ) *
            Real.log (spikyUniformProbParam c d hd i : ℝ) ^ 2 =
        (1 - p) * Real.log q ^ 2 := by
      have hconst :
          ∑ i ∈ Finset.univ.erase i0,
            (spikyUniformProbParam c d hd i : ℝ) *
              Real.log (spikyUniformProbParam c d hd i : ℝ) ^ 2 =
          ∑ _i ∈ Finset.univ.erase i0, q * Real.log q ^ 2 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
        simp [hprob_val i, hne]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, hcard_erase, ← mul_assoc, hd1_q]
    rw [h0, hrest]
    ring
  have hlog_p : Real.log p = Real.log c - Real.log L := by
    dsimp only [p]
    exact Real.log_div hc.ne' hL_pos.ne'
  have h1subd_pos : (0 : ℝ) < 1 - 1 / (d : ℝ) := by
    have : 1 / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr (by linarith)
    linarith
  have hd1_prod : ((d - 1 : ℕ) : ℝ) = (d : ℝ) * (1 - 1 / (d : ℝ)) := by
    rw [hd1_cast]
    field_simp [hd_pos.ne']
  have hlog_q : Real.log q = -L + r := by
    dsimp only [q, r]
    rw [Real.log_div h1p_pos.ne' hd1_pos.ne', hd1_prod,
      Real.log_mul hd_pos.ne' h1subd_pos.ne']
    dsimp only [L]
    ring
  have hD_eq :
      uniformEntropyGap (spikyUniformStateParam c d hd) =
        c + c * (Real.log c / L) - c * (Real.log L / L) + (1 - p) * r := by
    rw [uniformEntropyGap, hS_eq, hlog_p, hlog_q]
    dsimp only [p]
    field_simp [hL_pos.ne']
    ring
  have hV_closed :
      modularVariance (spikyUniformStateParam c d hd) =
        p * (1 - p) * (L + Real.log c - Real.log L - r) ^ 2 := by
    rw [hV_eq, hlog_p, hlog_q]
    ring
  exact ⟨L, p, q, r, hL_pos, hL_gt, rfl, hp_pos, hp_lt1, rfl, hd1_pos, hq_pos, rfl,
    h1p_pos, h1subd_pos, rfl, hS_eq, hV_eq, hD_eq, hV_closed⟩

theorem spikyUniformStateParam_gap_and_fluctuationRatio_tendsto_c
    {c : ℝ} (hc : 0 < c) :
    (∀ᶠ n : ℕ in atTop,
      0 < Sᵥₙ (spikyUniformStateParam c (n + 3) (Nat.le_add_left 3 n)) ∧
      0 < uniformEntropyGap (spikyUniformStateParam c (n + 3) (Nat.le_add_left 3 n)) ∧
      0 < modularVariance (spikyUniformStateParam c (n + 3) (Nat.le_add_left 3 n))) ∧
    Tendsto
      (fun n : ℕ =>
        uniformEntropyGap (spikyUniformStateParam c (n + 3) (Nat.le_add_left 3 n)))
      atTop (𝓝 c) ∧
    Tendsto
      (fun n : ℕ =>
        fluctuationToEntropyRatio (spikyUniformStateParam c (n + 3) (Nat.le_add_left 3 n)))
      atTop (𝓝 c) := by
  have htend_log_div : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    have hsqrt_top : Tendsto Real.sqrt atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro b
      filter_upwards [Filter.eventually_ge_atTop (max 0 b ^ 2)] with x hx
      have h1 : Real.sqrt (max 0 b ^ 2) ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
      rw [Real.sqrt_sq (le_max_left 0 b)] at h1
      exact le_trans (le_max_right 0 b) h1
    have hupper : Tendsto (fun x : ℝ => 2 * (Real.sqrt x)⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (tendsto_inv_atTop_zero.comp hsqrt_top).const_mul (2 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      exact div_nonneg (Real.log_nonneg hx) (by linarith)
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
      have hlog_sq : Real.log x = 2 * Real.log (Real.sqrt x) := by
        have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
        conv_lhs => rw [← hsq]
        rw [Real.log_pow]
        norm_num
      have hlog_le : Real.log (Real.sqrt x) ≤ Real.sqrt x := by
        linarith [Real.log_le_sub_one_of_pos hs_pos]
      have hdiv : Real.log x / x ≤ (2 * Real.sqrt x) / x := by
        rw [hlog_sq]
        exact div_le_div_of_nonneg_right (by linarith) hx_pos.le
      have hsimp : (2 * Real.sqrt x) / x = 2 * (Real.sqrt x)⁻¹ := by
        have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
        rw [div_eq_mul_inv, mul_assoc]
        congr 1
        field_simp [hs_pos.ne', hx_pos.ne']
        linarith
      linarith
  let d : ℕ → ℕ := fun n => n + 3
  let L : ℕ → ℝ := fun n => Real.log ((d n : ℕ) : ℝ)
  let r : ℕ → ℝ := fun n => Real.log (1 - c / L n) - Real.log (1 - 1 / (d n : ℝ))
  have hd_top : Tendsto (fun n : ℕ => (d n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
  have hL_top : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hd_top
  have hL_pos_all : ∀ n : ℕ, 0 < L n := fun n => by
    have hexp : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h3 : (3 : ℝ) ≤ (d n : ℝ) := by
      dsimp only [d]
      exact_mod_cast Nat.le_add_left 3 n
    have hgt : (1 : ℝ) < L n := by
      dsimp only [L]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log (d n : ℝ) := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le hexp h3)
    exact lt_trans zero_lt_one hgt
  have hcL_ev : ∀ᶠ n : ℕ in atTop, c < L n :=
    hL_top.eventually (Filter.eventually_gt_atTop c)
  have hinvL : Tendsto (fun n : ℕ => 1 / L n) atTop (𝓝 0) := by
    simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hL_top
  have hc_div_L : Tendsto (fun n : ℕ => c / L n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, one_div] using hinvL.const_mul c
  have hlogc_div_L : Tendsto (fun n : ℕ => Real.log c / L n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, one_div] using hinvL.const_mul (Real.log c)
  have hinvd : Tendsto (fun n : ℕ => 1 / (d n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hd_top
  have hlogL_div : Tendsto (fun n : ℕ => Real.log (L n) / L n) atTop (𝓝 0) :=
    htend_log_div.comp hL_top
  have h1cL : Tendsto (fun n : ℕ => 1 - c / L n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hc_div_L
  have h1d : Tendsto (fun n : ℕ => 1 - 1 / (d n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinvd
  have hlog1cL : Tendsto (fun n : ℕ => Real.log (1 - c / L n)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp h1cL
    rw [Real.log_one] at h
    exact h
  have hlog1d : Tendsto (fun n : ℕ => Real.log (1 - 1 / (d n : ℝ))) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp h1d
    rw [Real.log_one] at h
    exact h
  have hr_zero : Tendsto r atTop (𝓝 0) := by
    simpa [r] using hlog1cL.sub hlog1d
  have hD_tend :
      Tendsto
        (fun n : ℕ =>
          uniformEntropyGap (spikyUniformStateParam c (n + 3) (Nat.le_add_left 3 n)))
        atTop (𝓝 c) := by
    have hform :
        Tendsto
          (fun n : ℕ =>
            c + c * (Real.log c / L n) - c * (Real.log (L n) / L n) + (1 - c / L n) * r n)
          atTop (𝓝 c) := by
      simpa using
        (((tendsto_const_nhds (x := c)).add (hlogc_div_L.const_mul c)).sub
          (hlogL_div.const_mul c)).add (h1cL.mul hr_zero)
    refine hform.congr' ?_
    filter_upwards [hcL_ev] with n hncL
    obtain ⟨Ln, pn, _, rn, _, _, hLn, _, _, hpn, _, _, _, _, _, hrn, _, _, hD_eq, _⟩ :=
      spikyUniformStateParam_formulas hc (n + 3) (Nat.le_add_left 3 n) hncL
    rw [hD_eq, hpn, hrn, hpn, hLn]
  have hr_div_L : Tendsto (fun n : ℕ => r n / L n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, one_div] using hr_zero.mul hinvL
  have hV_div_L :
      Tendsto
        (fun n : ℕ =>
          modularVariance (spikyUniformStateParam c (n + 3) (Nat.le_add_left 3 n)) / L n)
        atTop (𝓝 c) := by
    have hform :
        Tendsto
          (fun n : ℕ =>
            c * (1 - c / L n) *
              (1 + Real.log c / L n - Real.log (L n) / L n - r n / L n) ^ 2)
          atTop (𝓝 c) := by
      simpa using
        (h1cL.const_mul c).mul
          (((((tendsto_const_nhds (x := (1 : ℝ))).add hlogc_div_L).sub hlogL_div).sub
            hr_div_L).pow 2)
    refine hform.congr' ?_
    filter_upwards [hcL_ev] with n hncL
    obtain ⟨Ln, pn, _, rn, hLn_pos, _, hLn, _, _, hpn, _, _, _, _, _, hrn, _, _, _, hV_eq⟩ :=
      spikyUniformStateParam_formulas hc (n + 3) (Nat.le_add_left 3 n) hncL
    have hL_ne : L n ≠ 0 := (hL_pos_all n).ne'
    rw [hV_eq, hpn, hrn, hpn, hLn]
    change c * (1 - c / L n) * (1 + Real.log c / L n - Real.log (L n) / L n - r n / L n) ^ 2 =
      c / L n * (1 - c / L n) * (L n + Real.log c - Real.log (L n) - r n) ^ 2 / L n
    field_simp [hL_ne]
  have hS_div_L :
      Tendsto
        (fun n : ℕ =>
          Sᵥₙ (spikyUniformStateParam c (n + 3) (Nat.le_add_left 3 n)) / L n)
        atTop (𝓝 1) := by
    have hform :
        Tendsto
          (fun n : ℕ =>
            1 - uniformEntropyGap (spikyUniformStateParam c (n + 3) (Nat.le_add_left 3 n)) *
              (1 / L n))
          atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hD_tend.mul hinvL)
    refine hform.congr fun n => ?_
    have hL_ne : L n ≠ 0 := (hL_pos_all n).ne'
    unfold uniformEntropyGap
    change 1 - (L n - Sᵥₙ (spikyUniformStateParam c (n + 3) (Nat.le_add_left 3 n))) * (1 / L n) =
      Sᵥₙ (spikyUniformStateParam c (n + 3) (Nat.le_add_left 3 n)) / L n
    field_simp [hL_ne]
    ring
  have hratio_tend :
      Tendsto
        (fun n : ℕ =>
          fluctuationToEntropyRatio (spikyUniformStateParam c (n + 3) (Nat.le_add_left 3 n)))
        atTop (𝓝 c) := by
    have hquot :
        Tendsto
          (fun n : ℕ =>
            (modularVariance (spikyUniformStateParam c (n + 3) (Nat.le_add_left 3 n)) / L n) /
              (Sᵥₙ (spikyUniformStateParam c (n + 3) (Nat.le_add_left 3 n)) / L n))
          atTop (𝓝 c) := by
      have h := hV_div_L.div hS_div_L one_ne_zero
      rw [div_one] at h
      exact h
    refine hquot.congr fun n => ?_
    have hL_ne : L n ≠ 0 := (hL_pos_all n).ne'
    unfold fluctuationToEntropyRatio
    rw [div_div_div_cancel_right₀ hL_ne]
  have hpos_ev :
      ∀ᶠ n : ℕ in atTop,
        0 < Sᵥₙ (spikyUniformStateParam c (n + 3) (Nat.le_add_left 3 n)) ∧
        0 < uniformEntropyGap (spikyUniformStateParam c (n + 3) (Nat.le_add_left 3 n)) ∧
        0 < modularVariance (spikyUniformStateParam c (n + 3) (Nat.le_add_left 3 n)) := by
    have hS_ev := hS_div_L.eventually (lt_mem_nhds zero_lt_one)
    have hD_ev := hD_tend.eventually (lt_mem_nhds hc)
    have hV_ev := hV_div_L.eventually (lt_mem_nhds hc)
    filter_upwards [hS_ev, hD_ev, hV_ev] with n hSn hDn hVn
    have hLn : 0 < L n := hL_pos_all n
    have hS_pos : 0 < Sᵥₙ (spikyUniformStateParam c (n + 3) (Nat.le_add_left 3 n)) :=
      (div_pos_iff_of_pos_right hLn).mp hSn
    have hV_pos : 0 < modularVariance (spikyUniformStateParam c (n + 3) (Nat.le_add_left 3 n)) :=
      (div_pos_iff_of_pos_right hLn).mp hVn
    exact ⟨hS_pos, hDn, hV_pos⟩
  exact ⟨hpos_ev, hD_tend, hratio_tend⟩

theorem entropy_fluctuation_sharp_oneNat_threshold :
    (∀ {d : ℕ} (ρ : MState (Fin d)) {t : ℝ}, 1 < t →
      0 < d ∧
      modularVariance ρ ≤
        (t / (t - 1)) * uniformEntropyGap ρ * Real.log (d : ℝ) + t ^ 2 + 1) ∧
    (∀ {d : ℕ → ℕ}, Tendsto d atTop atTop →
      ∀ (ρ : ∀ n : ℕ, MState (Fin (d n))),
        (∀ δ : ℝ,
          (∀ᶠ n : ℕ in atTop, uniformEntropyGap (ρ n) ≤ δ) →
          ∀ ε : ℝ, 0 < ε →
          ∀ᶠ n : ℕ in atTop,
            0 < Sᵥₙ (ρ n) ∧ modularVariance (ρ n) / Sᵥₙ (ρ n) < δ + ε) ∧
        (∀ δ : ℝ, δ < 1 →
          (∀ᶠ n : ℕ in atTop, uniformEntropyGap (ρ n) ≤ δ) →
          ∀ᶠ n : ℕ in atTop, modularVariance (ρ n) < Sᵥₙ (ρ n))) ∧
    (∀ {c : ℝ}, 0 < c →
      (∀ᶠ n : ℕ in atTop,
        0 < Sᵥₙ (spikyUniformStateParam c (n + 3) (Nat.le_add_left 3 n)) ∧
        0 < uniformEntropyGap (spikyUniformStateParam c (n + 3) (Nat.le_add_left 3 n)) ∧
        0 < modularVariance (spikyUniformStateParam c (n + 3) (Nat.le_add_left 3 n))) ∧
      Tendsto
        (fun n : ℕ =>
          uniformEntropyGap (spikyUniformStateParam c (n + 3) (Nat.le_add_left 3 n)))
        atTop (𝓝 c) ∧
      Tendsto
        (fun n : ℕ =>
          fluctuationToEntropyRatio (spikyUniformStateParam c (n + 3) (Nat.le_add_left 3 n)))
        atTop (𝓝 c)) ∧
    (∀ δ : ℝ, 1 < δ →
      ∃ (d : ℕ → ℕ) (ρ : ∀ n : ℕ, MState (Fin (d n))),
        Tendsto d atTop atTop ∧
        (∀ᶠ n : ℕ in atTop, uniformEntropyGap (ρ n) ≤ δ) ∧
        (∀ᶠ n : ℕ in atTop, Sᵥₙ (ρ n) < modularVariance (ρ n))) := by
  refine ⟨fun {_} ρ {_} ht => modularVariance_le_tailSplit ρ ht,
    fun {_} hd ρ => nearUniform_fluctuation_oneNat_asymptotics hd ρ,
    fun {_} hc => spikyUniformStateParam_gap_and_fluctuationRatio_tendsto_c hc, ?_⟩
  intro δ hδ
  let c : ℝ := (1 + δ) / 2
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith
  have hc_ltδ : c < δ := by dsimp only [c]; linarith
  obtain ⟨hpos_ev, hD_tend, hR_tend⟩ :=
    spikyUniformStateParam_gap_and_fluctuationRatio_tendsto_c hc_pos
  refine ⟨fun n => n + 3,
    fun n => spikyUniformStateParam c (n + 3) (Nat.le_add_left 3 n),
    tendsto_add_atTop_nat 3, ?_, ?_⟩
  · filter_upwards [hD_tend.eventually (gt_mem_nhds hc_ltδ)] with n hDn
    exact hDn.le
  · filter_upwards [hpos_ev, hR_tend.eventually (lt_mem_nhds hc_gt1)] with n hpn hRn
    have hS_pos : 0 < Sᵥₙ (spikyUniformStateParam c (n + 3) (Nat.le_add_left 3 n)) := hpn.1
    exact (one_lt_div hS_pos).mp hRn

end SharpThreshold

assert_pure_kernel modularVariance_le_of_uniformEntropyGap
assert_pure_kernel nearUniform_fluctuation_asymptotics
assert_pure_kernel spikyUniformState_gap_and_fluctuationRatio_tendsto_one
assert_pure_kernel entropy_fluctuation_concrete_witnesses
assert_no_sorry modularVariance_le_tailSplit
assert_no_sorry nearUniform_fluctuation_oneNat_asymptotics
assert_no_sorry spikyUniformStateParam_gap_and_fluctuationRatio_tendsto_c
assert_no_sorry entropy_fluctuation_sharp_oneNat_threshold
assert_pure_kernel modularVariance_le_tailSplit
assert_pure_kernel nearUniform_fluctuation_oneNat_asymptotics
assert_pure_kernel spikyUniformStateParam_gap_and_fluctuationRatio_tendsto_c
assert_pure_kernel entropy_fluctuation_sharp_oneNat_threshold

assert_statement_coupled modularVariance_le_of_uniformEntropyGap
  [uniformEntropyGap, modularVariance, MState]
assert_statement_coupled nearUniform_fluctuation_asymptotics
  [uniformEntropyGap, modularVariance, fluctuationToEntropyRatio, Sᵥₙ, MState]
assert_statement_coupled spikyUniformState_gap_and_fluctuationRatio_tendsto_one
  [spikyUniformState, uniformEntropyGap, modularVariance, fluctuationToEntropyRatio, Sᵥₙ]
assert_statement_coupled entropy_fluctuation_concrete_witnesses
  [MState.uniform, perturbedUniformState, spikyUniformState, uniformEntropyGap,
   modularVariance, fluctuationToEntropyRatio, Sᵥₙ]
assert_statement_coupled modularVariance_le_tailSplit
  [uniformEntropyGap, modularVariance, MState]
assert_statement_coupled nearUniform_fluctuation_oneNat_asymptotics
  [uniformEntropyGap, modularVariance, Sᵥₙ, MState]
assert_statement_coupled spikyUniformStateParam_gap_and_fluctuationRatio_tendsto_c
  [spikyUniformStateParam, uniformEntropyGap, modularVariance, fluctuationToEntropyRatio, Sᵥₙ]
assert_statement_coupled entropy_fluctuation_sharp_oneNat_threshold
  [spikyUniformStateParam, uniformEntropyGap, modularVariance, fluctuationToEntropyRatio, Sᵥₙ, MState]

end PhysProof.QuantumGravity.EntropyFluctuationBound
