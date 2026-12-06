import PhysProof.Foundations.QuantumDarwinism.ObjectivityBound
import PhysProof.Foundations.QuantumDarwinism.DiagonalEntropy
import PhysProof.Foundations.QuantumDarwinism.DiagonalEnergy
import PhysProof.Foundations.InformationTheory.CrossEntropyKL
import PhysProof.Physics.Quantum.DirichletBox
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Region Capacity (Confinement Premise Derived) — The first use of the objectivity theorem with its confinement premise hBek (N·L ≤ bekensteinBound R E) DERIVED from a physical. -/

namespace PhysProof

namespace QuantumDarwinism

open InformationTheory
open scoped BigOperators

structure Resonator (R : ℝ) where
  ℓ : ℝ
  hℓ : 0 < ℓ
  hℓR : ℓ ≤ 2 * R

theorem Resonator.floor {R : ℝ} (r : Resonator R) (m : DirichletEigenmode r.ℓ) :
    Real.pi / (2 * R) ≤ |m.k| :=
  le_trans (div_le_div_of_nonneg_left Real.pi_pos.le r.hℓ r.hℓR) (m.freq_ge r.hℓ)

structure SingleRail (R : ℝ) extends Resonator R where
  m : DirichletEigenmode ℓ

noncomputable def SingleRail.ω {R : ℝ} (c : SingleRail R) : ℝ := |c.m.k|

theorem SingleRail.ω_ge {R : ℝ} (c : SingleRail R) : Real.pi / (2 * R) ≤ c.ω :=
  c.toResonator.floor c.m

theorem SingleRail.ω_ge_len {R : ℝ} (c : SingleRail R) : Real.pi / c.ℓ ≤ c.ω :=
  c.m.freq_ge c.hℓ

structure DualRail (R : ℝ) extends Resonator R where
  a : DirichletEigenmode ℓ
  b : DirichletEigenmode ℓ
  hab : |a.k| ≠ |b.k|

noncomputable def DualRail.ham {R : ℝ} (c : DualRail R) :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  diagRealOp ![|c.a.k|, |c.b.k|]

theorem DualRail.energy_ge {R : ℝ} (c : DualRail R)
    (ρ : DensityOperator (EuclideanSpace ℂ (Fin 2))) :
    Real.pi / (2 * R) ≤ energyExp ρ c.ham := by
  apply energy_floor_diag
  intro i
  fin_cases i
  · exact c.toResonator.floor c.a
  · exact c.toResonator.floor c.b

theorem DualRail.energy_ge_len {R : ℝ} (c : DualRail R)
    (ρ : DensityOperator (EuclideanSpace ℂ (Fin 2))) :
    Real.pi / c.ℓ ≤ energyExp ρ c.ham := by
  apply energy_floor_diag
  intro i
  fin_cases i
  · exact c.a.freq_ge c.hℓ
  · exact c.b.freq_ge c.hℓ

noncomputable def occupationHam (ω : ℝ) :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  diagRealOp ![0, ω]

noncomputable def singleRailEnergy {N : ℕ} {R : ℝ} (p : FinDist (Fin 2))
    (c : Fin N → SingleRail R) : ℝ :=
  ∑ k, energyExp (diagonalDensityOperator p) (occupationHam (c k).ω)

theorem singleRailEnergy_eq {N : ℕ} {R : ℝ} (p : FinDist (Fin 2)) (c : Fin N → SingleRail R) :
    singleRailEnergy p c = p.prob 1 * ∑ k, (c k).ω := by
  unfold singleRailEnergy occupationHam
  simp_rw [energyExp_diagonal, Fin.sum_univ_two]
  simp [Finset.mul_sum]

theorem casBroadcastSetupH_ρ_S (N : ℕ) (p : FinDist (Fin 2)) :
    (casBroadcastSetupH N p).ρ_S = diagonalDensityOperator p :=
  rfl

noncomputable def dualRailEnergy {N : ℕ} {R : ℝ}
    (ρ : Fin N → DensityOperator (EuclideanSpace ℂ (Fin 2))) (c : Fin N → DualRail R) : ℝ :=
  ∑ k, energyExp (ρ k) (c k).ham

theorem sum_floor {N : ℕ} (R : ℝ) (e : Fin N → ℝ) (h : ∀ k, Real.pi / (2 * R) ≤ e k) :
    (N : ℝ) * (Real.pi / (2 * R)) ≤ ∑ k, e k := by
  have := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin N))) => h k)
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using this

theorem H_two_le_log_two (p : FinDist (Fin 2)) : H p ≤ Real.log 2 := by
  have := H_le_log_card p
  simpa using this

theorem log_two_le_pi_sq : Real.log 2 ≤ Real.pi ^ 2 := by
  have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith

theorem hBek_dualRail {N : ℕ} (R : ℝ) (hR : 0 < R) (c : Fin N → DualRail R)
    (ρ : Fin N → DensityOperator (EuclideanSpace ℂ (Fin 2))) :
    (N : ℝ) * Real.log 2 ≤ bekensteinBound R (dualRailEnergy ρ c) := by
  have hsum := sum_floor R _ (fun k => (c k).energy_ge (ρ k))
  have hkey : 2 * Real.pi * R * ((N : ℝ) * (Real.pi / (2 * R))) = Real.pi ^ 2 * N := by
    field_simp
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have h2 : (N : ℝ) * Real.log 2 ≤ Real.pi ^ 2 * N := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right log_two_le_pi_sq hN
  have h3 := mul_le_mul_of_nonneg_left hsum (by positivity : (0:ℝ) ≤ 2 * Real.pi * R)
  unfold bekensteinBound dualRailEnergy at *
  linarith

theorem hBek_dualRail_casimir {N : ℕ} (R : ℝ) (hR : 0 < R) (c : Fin N → DualRail R)
    (ρ : Fin N → DensityOperator (EuclideanSpace ℂ (Fin 2))) :
    (N : ℝ) * Real.log 2 ≤
      bekensteinBound R (dualRailEnergy ρ c - ∑ k, Real.pi / (24 * (c k).ℓ)) := by
  have hk : ∀ k, (23 / 24 : ℝ) * (Real.pi / (2 * R)) ≤
      energyExp (ρ k) (c k).ham - Real.pi / (24 * (c k).ℓ) := by
    intro k
    have h1 := (c k).energy_ge_len (ρ k)
    have hℓ := (c k).hℓ
    have hℓR := (c k).hℓR
    have hle : Real.pi / (2 * R) ≤ Real.pi / (c k).ℓ :=
      div_le_div_of_nonneg_left Real.pi_pos.le hℓ hℓR
    have he : Real.pi / (24 * (c k).ℓ) = (1 / 24) * (Real.pi / (c k).ℓ) := by
      field_simp
    rw [he]
    nlinarith
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin N))) => hk k)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_sub_distrib] at hsum
  have hkey : 2 * Real.pi * R * ((N : ℝ) * ((23 / 24 : ℝ) * (Real.pi / (2 * R)))) =
      (23 / 24) * Real.pi ^ 2 * N := by
    field_simp
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hm : Real.log 2 ≤ (23 / 24) * Real.pi ^ 2 := by
    have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  have h2 : (N : ℝ) * Real.log 2 ≤ (23 / 24) * Real.pi ^ 2 * N := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hm hN
  have h3 := mul_le_mul_of_nonneg_left hsum (by positivity : (0:ℝ) ≤ 2 * Real.pi * R)
  unfold bekensteinBound dualRailEnergy
  linarith

theorem hBek_singleRail {N : ℕ} (R : ℝ) (hR : 0 < R) (c : Fin N → SingleRail R)
    (p : FinDist (Fin 2)) (hreg : H p ≤ Real.pi ^ 2 * p.prob 1) :
    (N : ℝ) * H p ≤ bekensteinBound R (singleRailEnergy p c) := by
  rw [singleRailEnergy_eq]
  have hsum := sum_floor R _ (fun k => (c k).ω_ge)
  have hq : 0 ≤ p.prob 1 := p.nonneg 1
  have hkey : 2 * Real.pi * R * (p.prob 1 * ((N : ℝ) * (Real.pi / (2 * R)))) =
      Real.pi ^ 2 * p.prob 1 * N := by
    field_simp
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have h3 : 2 * Real.pi * R * (p.prob 1 * ((N : ℝ) * (Real.pi / (2 * R)))) ≤
      2 * Real.pi * R * (p.prob 1 * ∑ k, (c k).ω) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left hsum hq
  have h2 : (N : ℝ) * H p ≤ Real.pi ^ 2 * p.prob 1 * N := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hreg hN
  unfold bekensteinBound
  linarith

theorem hBek_singleRail_uniform_casimir {N : ℕ} (R : ℝ) (hR : 0 < R)
    (c : Fin N → SingleRail R) :
    (N : ℝ) * H uniformTwo ≤
      bekensteinBound R (singleRailEnergy uniformTwo c - ∑ k, Real.pi / (24 * (c k).ℓ)) := by
  rw [singleRailEnergy_eq, H_uniformTwo, uniformTwo_prob, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  have hk : ∀ k, (11 / 24 : ℝ) * (Real.pi / (2 * R)) ≤
      1 / 2 * (c k).ω - Real.pi / (24 * (c k).ℓ) := by
    intro k
    have h1 := (c k).ω_ge_len
    have hℓ := (c k).hℓ
    have hℓR := (c k).hℓR
    have hle : Real.pi / (2 * R) ≤ Real.pi / (c k).ℓ :=
      div_le_div_of_nonneg_left Real.pi_pos.le hℓ hℓR
    have he : Real.pi / (24 * (c k).ℓ) = (1 / 24) * (Real.pi / (c k).ℓ) := by
      field_simp
    rw [he]
    nlinarith
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin N))) => hk k)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hkey : 2 * Real.pi * R * ((N : ℝ) * ((11 / 24 : ℝ) * (Real.pi / (2 * R)))) =
      (11 / 24) * Real.pi ^ 2 * N := by
    field_simp
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hm : Real.log 2 ≤ (11 / 24) * Real.pi ^ 2 := by
    have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  have h2 : (N : ℝ) * Real.log 2 ≤ (11 / 24) * Real.pi ^ 2 * N := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hm hN
  have h3 := mul_le_mul_of_nonneg_left hsum (by positivity : (0:ℝ) ≤ 2 * Real.pi * R)
  unfold bekensteinBound
  linarith

theorem dualRail_objectivity (N : ℕ) (hN : 1 ≤ N) (p : FinDist (Fin 2)) (hH : 0 < H p)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (R : ℝ) (hR : 0 < R) (c : Fin N → DualRail R)
    (ρ : Fin N → DensityOperator (EuclideanSpace ℂ (Fin 2))) :
    redundancy (casBroadcastSetupH N p) δ * ((1 - δ) * (casBroadcastSetupH N p).system_entropy) ≤
      2 * bekensteinBound R (dualRailEnergy ρ c) := by
  refine objectivity_geometrically_bounded (N := N) hN (casBroadcastSetupH N p) δ hδ1 hH
    (H p) hH (casBroadcastH_arakiLieb N p) (casBroadcastH_cap N p) (casBroadcastH_ne N hN p δ hδ0)
    R _ ?_
  have h1 := hBek_dualRail R hR c ρ
  have h2 : (N : ℝ) * H p ≤ (N : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left (H_two_le_log_two p) (Nat.cast_nonneg N)
  linarith

theorem dualRail_objectivity_record (N : ℕ) (hN : 1 ≤ N) (p : FinDist (Fin 2)) (hH : 0 < H p)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (R : ℝ) (hR : 0 < R) (c : Fin N → DualRail R) :
    redundancy (casBroadcastSetupH N p) δ * ((1 - δ) * (casBroadcastSetupH N p).system_entropy) ≤
      2 * bekensteinBound R (dualRailEnergy (fun _ => diagonalDensityOperator p) c) :=
  dualRail_objectivity N hN p hH δ hδ0 hδ1 R hR c _

theorem singleRail_objectivity (N : ℕ) (hN : 1 ≤ N) (p : FinDist (Fin 2)) (hH : 0 < H p)
    (hreg : H p ≤ Real.pi ^ 2 * p.prob 1)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (R : ℝ) (hR : 0 < R) (c : Fin N → SingleRail R) :
    redundancy (casBroadcastSetupH N p) δ * ((1 - δ) * (casBroadcastSetupH N p).system_entropy) ≤
      2 * bekensteinBound R (singleRailEnergy p c) :=
  objectivity_geometrically_bounded (N := N) hN (casBroadcastSetupH N p) δ hδ1 hH
    (H p) hH (casBroadcastH_arakiLieb N p) (casBroadcastH_cap N p) (casBroadcastH_ne N hN p δ hδ0)
    R _ (hBek_singleRail R hR c p hreg)

theorem log_two_le_pi_sq_half : Real.log 2 ≤ Real.pi ^ 2 * (1 / 2) := by
  have hl : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith

theorem singleRail_objectivity_uniform (N : ℕ) (hN : 1 ≤ N)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (R : ℝ) (hR : 0 < R) (c : Fin N → SingleRail R) :
    redundancy (casBroadcastSetupH N uniformTwo) δ *
        ((1 - δ) * (casBroadcastSetupH N uniformTwo).system_entropy) ≤
      2 * bekensteinBound R (singleRailEnergy uniformTwo c) := by
  have hH : 0 < H uniformTwo := by rw [H_uniformTwo]; exact Real.log_pos (by norm_num)
  refine singleRail_objectivity N hN uniformTwo hH ?_ δ hδ0 hδ1 R hR c
  rw [H_uniformTwo, uniformTwo_prob]; exact log_two_le_pi_sq_half

noncomputable def gibbsTwo (x : ℝ) : FinDist (Fin 2) where
  prob := ![1 / (1 + Real.exp (-x)), Real.exp (-x) / (1 + Real.exp (-x))]
  nonneg := by
    intro i
    fin_cases i
    · change 0 ≤ 1 / (1 + Real.exp (-x)); positivity
    · change 0 ≤ Real.exp (-x) / (1 + Real.exp (-x)); positivity
  sum_one := by
    rw [Fin.sum_univ_two]
    have h : (0 : ℝ) < 1 + Real.exp (-x) := by positivity
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp

theorem crossEntropy_gibbsTwo (p : FinDist (Fin 2)) (x : ℝ) :
    crossEntropy p (gibbsTwo x) = p.prob 1 * x + Real.log (1 + Real.exp (-x)) := by
  have hZ : (0 : ℝ) < 1 + Real.exp (-x) := by positivity
  have hs : p.prob 0 + p.prob 1 = 1 := by rw [← Fin.sum_univ_two]; exact p.sum_one
  unfold crossEntropy
  rw [Fin.sum_univ_two]
  change -(p.prob 0 * Real.log (1 / (1 + Real.exp (-x))) +
      p.prob 1 * Real.log (Real.exp (-x) / (1 + Real.exp (-x)))) = _
  rw [Real.log_div (by norm_num) hZ.ne', Real.log_div (Real.exp_pos _).ne' hZ.ne',
    Real.log_one, Real.log_exp]
  have : p.prob 0 = 1 - p.prob 1 := by linarith
  rw [this]; ring

theorem H_le_gibbs (p : FinDist (Fin 2)) (x : ℝ) :
    H p ≤ p.prob 1 * x + Real.log (1 + Real.exp (-x)) := by
  rw [← crossEntropy_gibbsTwo]
  apply gibbs_inequality
  intro i
  fin_cases i
  · change 0 < 1 / (1 + Real.exp (-x)); positivity
  · change 0 < Real.exp (-x) / (1 + Real.exp (-x)); positivity

theorem gibbs_correction_small :
    Real.log (1 + Real.exp (-(Real.pi ^ 2))) ≤ Real.exp (-(Real.pi ^ 2)) := by
  have h := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1 + Real.exp (-(Real.pi ^ 2)))
  linarith

theorem hBek_singleRail_gibbs {N : ℕ} (R : ℝ) (hR : 0 < R) (c : Fin N → SingleRail R)
    (p : FinDist (Fin 2)) :
    (N : ℝ) * H p ≤ bekensteinBound R (singleRailEnergy p c) +
      (N : ℝ) * Real.log (1 + Real.exp (-(Real.pi ^ 2))) := by
  rw [singleRailEnergy_eq]
  have hk : ∀ k, H p ≤ p.prob 1 * (2 * Real.pi * R * (c k).ω) +
      Real.log (1 + Real.exp (-(Real.pi ^ 2))) := by
    intro k
    refine (H_le_gibbs p (2 * Real.pi * R * (c k).ω)).trans ?_
    have hx : Real.pi ^ 2 ≤ 2 * Real.pi * R * (c k).ω := by
      have h := (c k).ω_ge
      have : 2 * Real.pi * R * (Real.pi / (2 * R)) = Real.pi ^ 2 := by field_simp
      rw [← this]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    have hlog : Real.log (1 + Real.exp (-(2 * Real.pi * R * (c k).ω))) ≤
        Real.log (1 + Real.exp (-(Real.pi ^ 2))) := by
      apply Real.log_le_log (by positivity)
      have := Real.exp_le_exp.mpr (neg_le_neg hx)
      linarith
    linarith
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin N))) => hk k)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_add_distrib] at hsum
  unfold bekensteinBound
  have : ∑ k, p.prob 1 * (2 * Real.pi * R * (c k).ω) =
      2 * Real.pi * R * (p.prob 1 * ∑ k, (c k).ω) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
  rw [this] at hsum
  linarith

theorem singleRail_objectivity_corrected (N : ℕ) (hN : 1 ≤ N)
    (p : FinDist (Fin 2)) (hH : 0 < H p) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (R : ℝ) (hR : 0 < R) (c : Fin N → SingleRail R) :
    redundancy (casBroadcastSetupH N p) δ * ((1 - δ) * (casBroadcastSetupH N p).system_entropy) ≤
      2 * (bekensteinBound R (singleRailEnergy p c) +
        (N : ℝ) * Real.log (1 + Real.exp (-(Real.pi ^ 2)))) := by
  have hcapf := redundancy_le_of_capacity (N := N) hN (casBroadcastSetupH N p) δ hδ1 hH
    (H p) hH (casBroadcastH_arakiLieb N p) (casBroadcastH_cap N p)
    (casBroadcastH_ne N hN p δ hδ0)
  have := hBek_singleRail_gibbs R hR c p
  linarith

noncomputable def chordResonator (R : ℝ) (hR : 0 < R) : Resonator R :=
  ⟨R, hR, by linarith⟩

noncomputable def chordSingle (R : ℝ) (hR : 0 < R) : SingleRail R :=
  { chordResonator R hR with m := sinMode R hR 0 }

noncomputable def chordDual (R : ℝ) (hR : 0 < R) : DualRail R :=
  { chordResonator R hR with
    a := sinMode R hR 0
    b := sinMode R hR 1
    hab := by
      change |(sinMode R hR 0).k| ≠ |(sinMode R hR 1).k|
      rw [sinMode_abs_k, sinMode_abs_k]
      intro h
      have hpi := Real.pi_pos
      rw [div_left_inj' hR.ne'] at h
      push_cast at h
      nlinarith }

theorem chordSingle_ω (R : ℝ) (hR : 0 < R) : (chordSingle R hR).ω = Real.pi / R := by
  change |(sinMode R hR 0).k| = _
  rw [sinMode_abs_k]; push_cast; ring

noncomputable def diameterResonator (R : ℝ) (hR : 0 < R) : Resonator R :=
  ⟨2 * R, by positivity, le_refl _⟩

noncomputable def diameterSingle (R : ℝ) (hR : 0 < R) : SingleRail R :=
  { diameterResonator R hR with m := sinMode (2 * R) (by positivity) 0 }

theorem diameterSingle_ω (R : ℝ) (hR : 0 < R) :
    (diameterSingle R hR).ω = Real.pi / (2 * R) := by
  change |(sinMode (2 * R) (by positivity) 0).k| = _
  rw [sinMode_abs_k]; push_cast; ring

example : ∀ R (hR : 0 < R),
    redundancy (casBroadcastSetupH 3 uniformTwo) (1/2) *
        ((1 - 1/2) * (casBroadcastSetupH 3 uniformTwo).system_entropy) ≤
      2 * bekensteinBound R
        (dualRailEnergy (fun _ => mixedQubit) (fun _ : Fin 3 => chordDual R hR)) :=
  fun R hR => dualRail_objectivity 3 (by norm_num) uniformTwo
    (by rw [H_uniformTwo]; exact Real.log_pos (by norm_num)) (1/2) (by norm_num) (by norm_num)
    R hR _ _

example (R : ℝ) (hR : 0 < R) :
    redundancy (casBroadcastSetupH 2 uniformTwo) 0 *
        ((1 - 0) * (casBroadcastSetupH 2 uniformTwo).system_entropy) ≤
      2 * bekensteinBound R (singleRailEnergy uniformTwo (fun _ : Fin 2 => chordSingle R hR)) :=
  singleRail_objectivity_uniform 2 (by norm_num) 0 le_rfl (by norm_num) R hR _

noncomputable def diluteDist (t : ℝ) (ht : 0 ≤ t) : FinDist (Fin 2) where
  prob := ![1 - Real.exp (-t), Real.exp (-t)]
  nonneg := by
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, sub_nonneg]
      exact Real.exp_le_one_iff.mpr (by linarith)
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact (Real.exp_pos _).le
  sum_one := by
    rw [Fin.sum_univ_two]; simp

theorem H_diluteDist_ge (t : ℝ) (ht : 0 ≤ t) :
    t * Real.exp (-t) ≤ H (diluteDist t ht) := by
  unfold H
  rw [Fin.sum_univ_two]
  have h0 : 0 ≤ Real.negMulLog ((diluteDist t ht).prob 0) :=
    Real.negMulLog_nonneg ((diluteDist t ht).nonneg 0) ((diluteDist t ht).prob_le_one 0)
  have h1 : Real.negMulLog ((diluteDist t ht).prob 1) = t * Real.exp (-t) := by
    change Real.negMulLog (Real.exp (-t)) = _
    rw [Real.negMulLog, Real.log_exp]; ring
  linarith

theorem H_diluteDist_pos (t : ℝ) (ht : 0 < t) : 0 < H (diluteDist t ht.le) :=
  lt_of_lt_of_le (mul_pos ht (Real.exp_pos _)) (H_diluteDist_ge t ht.le)

theorem pi_sq_lt_9_9225 : Real.pi ^ 2 < 9.9225 := by
  have h := Real.pi_lt_d2
  have h0 := Real.pi_pos
  nlinarith

theorem diluteDist_not_regime :
    ¬ (H (diluteDist 40 (by norm_num)) ≤
      Real.pi ^ 2 * (diluteDist 40 (by norm_num)).prob 1) := by
  have hH := H_diluteDist_ge 40 (by norm_num)
  have hq : (diluteDist 40 (by norm_num)).prob 1 = Real.exp (-40) := rfl
  rw [hq]
  have hpi := pi_sq_lt_9_9225
  have he := Real.exp_pos (-40 : ℝ)
  intro h
  nlinarith

theorem singleRail_dilute_breaks (N : ℕ) (hN : 1 ≤ N) (R : ℝ) (hR : 0 < R) :
    ¬ (redundancy (casBroadcastSetupH N (diluteDist 40 (by norm_num))) 0 *
        ((1 - 0) * (casBroadcastSetupH N (diluteDist 40 (by norm_num))).system_entropy) ≤
      2 * bekensteinBound R
        (singleRailEnergy (diluteDist 40 (by norm_num)) (fun _ : Fin N => chordSingle R hR))) := by
  have hHpos := H_diluteDist_pos 40 (by norm_num)
  rw [casBroadcastH_redundancy N hN _ hHpos 0 le_rfl (by norm_num), singleRailEnergy_eq]
  simp_rw [chordSingle_ω]
  change ¬ ((N : ℝ) * ((1 - 0) * H (diluteDist 40 (by norm_num))) ≤ _)
  have hH := H_diluteDist_ge 40 (by norm_num)
  have hq : (diluteDist 40 (by norm_num)).prob 1 = Real.exp (-40) := rfl
  rw [hq]
  unfold bekensteinBound
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hrhs : 2 * (2 * Real.pi * R * (Real.exp (-40) * ((N : ℝ) * (Real.pi / R)))) =
      4 * Real.pi ^ 2 * Real.exp (-40) * N := by
    field_simp; ring
  rw [hrhs]
  have hpi := pi_sq_lt_9_9225
  have he := Real.exp_pos (-40 : ℝ)
  intro h
  have : (N : ℝ) * (40 * Real.exp (-40)) ≤
      (N : ℝ) * ((1 - 0) * H (diluteDist 40 (by norm_num))) := by
    apply mul_le_mul_of_nonneg_left _ hNpos.le; linarith
  nlinarith [mul_pos hNpos he]

theorem dualRail_dilute_holds (N : ℕ) (hN : 1 ≤ N) (R : ℝ) (hR : 0 < R) :
    redundancy (casBroadcastSetupH N (diluteDist 40 (by norm_num))) 0 *
        ((1 - 0) * (casBroadcastSetupH N (diluteDist 40 (by norm_num))).system_entropy) ≤
      2 * bekensteinBound R
        (dualRailEnergy (fun _ => diagonalDensityOperator (diluteDist 40 (by norm_num)))
          (fun _ : Fin N => chordDual R hR)) :=
  dualRail_objectivity N hN _ (H_diluteDist_pos 40 (by norm_num)) 0 le_rfl (by norm_num) R hR _ _

theorem dualRail_leak_breaks (N : ℕ) (hN : 1 ≤ N) (R : ℝ) (hR : 0 < R) :
    ¬ (redundancy (casBroadcastSetupH N uniformTwo) 0 *
        ((1 - 0) * (casBroadcastSetupH N uniformTwo).system_entropy) ≤
      2 * bekensteinBound R (∑ _k : Fin N,
        energyExp (diagonalDensityOperator uniformTwo)
          (diagRealOp ![|(sinMode (100 * R) (by positivity) 0).k|,
                        |(sinMode (100 * R) (by positivity) 1).k|]))) := by
  have hH : 0 < H uniformTwo := by rw [H_uniformTwo]; exact Real.log_pos (by norm_num)
  rw [casBroadcastH_redundancy N hN _ hH 0 le_rfl (by norm_num)]
  simp_rw [energyExp_diagonal, Fin.sum_univ_two, sinMode_abs_k]
  change ¬ ((N : ℝ) * ((1 - 0) * H uniformTwo) ≤ _)
  rw [H_uniformTwo]
  simp only [uniformTwo_prob, Matrix.cons_val_zero, Matrix.cons_val_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold bekensteinBound
  push_cast
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hrhs : 2 * (2 * Real.pi * R * ((N : ℝ) * (1 / 2 * ((0 + 1) * Real.pi / (100 * R)) +
      1 / 2 * ((1 + 1) * Real.pi / (100 * R))))) = 6 * Real.pi ^ 2 / 100 * N := by
    field_simp; ring
  rw [hrhs]
  have hpi := pi_sq_lt_9_9225
  have hl := Real.log_two_gt_d9
  intro h
  nlinarith

theorem singleRail_leak_breaks (N : ℕ) (hN : 1 ≤ N) (R : ℝ) (hR : 0 < R) :
    ¬ (redundancy (casBroadcastSetupH N uniformTwo) 0 *
        ((1 - 0) * (casBroadcastSetupH N uniformTwo).system_entropy) ≤
      2 * bekensteinBound R (singleRailEnergy uniformTwo
        (fun _ : Fin N => chordSingle (40 * R) (by positivity)))) := by
  have hH : 0 < H uniformTwo := by rw [H_uniformTwo]; exact Real.log_pos (by norm_num)
  rw [casBroadcastH_redundancy N hN _ hH 0 le_rfl (by norm_num), singleRailEnergy_eq]
  simp_rw [chordSingle_ω]
  change ¬ ((N : ℝ) * ((1 - 0) * H uniformTwo) ≤ _)
  rw [H_uniformTwo, uniformTwo_prob]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold bekensteinBound
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hrhs : 2 * (2 * Real.pi * R * (1 / 2 * ((N : ℝ) * (Real.pi / (40 * R))))) =
      Real.pi ^ 2 / 20 * N := by
    field_simp; ring
  rw [hrhs]
  have hpi := pi_sq_lt_9_9225
  have hl := Real.log_two_gt_d9
  intro h
  nlinarith

theorem dualRail_geometry_not_binding (N : ℕ) (hN : 1 ≤ N) (p : FinDist (Fin 2))
    (δ : ℝ) (hδ0 : 0 ≤ δ) (R : ℝ) (hR : 0 < R) (c : Fin N → DualRail R)
    (ρ : Fin N → DensityOperator (EuclideanSpace ℂ (Fin 2))) :
    (N : ℝ) * ((1 - δ) * H p) < 2 * bekensteinBound R (dualRailEnergy ρ c) := by
  have h1 := hBek_dualRail R hR c ρ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hHle := H_two_le_log_two p
  have hH0 := H_nonneg p
  have : (1 - δ) * H p ≤ Real.log 2 := by nlinarith
  nlinarith

theorem singleRail_uniform_geometry_not_binding (N : ℕ) (hN : 1 ≤ N)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (R : ℝ) (hR : 0 < R) (c : Fin N → SingleRail R) :
    (N : ℝ) * ((1 - δ) * H uniformTwo) <
      2 * bekensteinBound R (singleRailEnergy uniformTwo c) := by
  rw [singleRailEnergy_eq, H_uniformTwo, uniformTwo_prob]
  have hsum := sum_floor R _ (fun k => (c k).ω_ge)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hkey : 2 * (2 * Real.pi * R * (1 / 2 * ((N : ℝ) * (Real.pi / (2 * R))))) =
      Real.pi ^ 2 * N := by
    field_simp
  have hmono : 2 * (2 * Real.pi * R * (1 / 2 * ((N : ℝ) * (Real.pi / (2 * R))))) ≤
      2 * (2 * Real.pi * R * (1 / 2 * ∑ k, (c k).ω)) := by
    have : 0 ≤ 2 * Real.pi * R := by positivity
    nlinarith
  have hl : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h1 : (N : ℝ) * ((1 - δ) * Real.log 2) < Real.pi ^ 2 * N := by
    have : (1 - δ) * Real.log 2 < Real.pi ^ 2 := by nlinarith
    nlinarith
  unfold bekensteinBound
  linarith

theorem singleRail_regime_of_hBek_diameter (N : ℕ) (hN : 1 ≤ N) (R : ℝ) (hR : 0 < R)
    (p : FinDist (Fin 2))
    (h : (N : ℝ) * H p ≤ bekensteinBound R
      (singleRailEnergy p (fun _ : Fin N => diameterSingle R hR))) :
    H p ≤ Real.pi ^ 2 * p.prob 1 := by
  rw [singleRailEnergy_eq] at h
  simp_rw [diameterSingle_ω] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  unfold bekensteinBound at h
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hrhs : 2 * Real.pi * R * (p.prob 1 * ((N : ℝ) * (Real.pi / (2 * R)))) =
      (Real.pi ^ 2 * p.prob 1) * N := by field_simp
  rw [hrhs, mul_comm] at h
  exact le_of_mul_le_mul_right h hNpos

theorem singleRail_hBek_all_iff_regime (N : ℕ) (hN : 1 ≤ N) (R : ℝ) (hR : 0 < R)
    (p : FinDist (Fin 2)) :
    (∀ c : Fin N → SingleRail R, (N : ℝ) * H p ≤ bekensteinBound R (singleRailEnergy p c)) ↔
      H p ≤ Real.pi ^ 2 * p.prob 1 :=
  ⟨fun h => singleRail_regime_of_hBek_diameter N hN R hR p (h _),
   fun hreg c => hBek_singleRail R hR c p hreg⟩

end QuantumDarwinism

end PhysProof

namespace PhysProof
assert_no_sorry QuantumDarwinism.Resonator.floor
assert_no_sorry QuantumDarwinism.DualRail.energy_ge
assert_no_sorry QuantumDarwinism.singleRailEnergy_eq
assert_no_sorry QuantumDarwinism.hBek_dualRail
assert_no_sorry QuantumDarwinism.hBek_dualRail_casimir
assert_no_sorry QuantumDarwinism.hBek_singleRail_uniform_casimir
assert_no_sorry QuantumDarwinism.hBek_singleRail
assert_no_sorry QuantumDarwinism.dualRail_objectivity
assert_no_sorry QuantumDarwinism.dualRail_objectivity_record
assert_no_sorry QuantumDarwinism.singleRail_objectivity
assert_no_sorry QuantumDarwinism.singleRail_objectivity_uniform
assert_no_sorry QuantumDarwinism.hBek_singleRail_gibbs
assert_no_sorry QuantumDarwinism.singleRail_objectivity_corrected
assert_no_sorry QuantumDarwinism.chordDual
assert_no_sorry QuantumDarwinism.singleRail_dilute_breaks
assert_no_sorry QuantumDarwinism.dualRail_dilute_holds
assert_no_sorry QuantumDarwinism.dualRail_leak_breaks
assert_no_sorry QuantumDarwinism.singleRail_leak_breaks
assert_no_sorry QuantumDarwinism.dualRail_geometry_not_binding
assert_no_sorry QuantumDarwinism.singleRail_uniform_geometry_not_binding
assert_no_sorry QuantumDarwinism.singleRail_hBek_all_iff_regime
assert_no_sorry QuantumDarwinism.diluteDist_not_regime
assert_no_sorry QuantumDarwinism.gibbs_correction_small
end PhysProof

namespace PhysProof.QuantumDarwinism
assert_pure_kernel Resonator.floor
assert_pure_kernel hBek_dualRail
assert_pure_kernel hBek_dualRail_casimir
assert_pure_kernel hBek_singleRail_uniform_casimir
assert_pure_kernel hBek_singleRail
assert_pure_kernel dualRail_objectivity
assert_pure_kernel singleRail_objectivity
assert_pure_kernel singleRail_objectivity_uniform
assert_pure_kernel singleRail_objectivity_corrected
assert_pure_kernel singleRail_dilute_breaks
assert_pure_kernel dualRail_dilute_holds
assert_pure_kernel dualRail_leak_breaks
assert_pure_kernel singleRail_leak_breaks
assert_pure_kernel dualRail_geometry_not_binding
assert_pure_kernel singleRail_uniform_geometry_not_binding
assert_pure_kernel singleRail_hBek_all_iff_regime
assert_pure_kernel diluteDist_not_regime
assert_pure_kernel gibbs_correction_small
end PhysProof.QuantumDarwinism
