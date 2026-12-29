import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Util.AssertNoSorry

/-! Kerr–Newman Mechanics — Christodoulou–Ruffini mass, First Law, Smarr, and Penrose bounds. -/

noncomputable section

open Set Filter Topology

namespace PhysProof.KerrNewmanMechanics

def knSpin (M J : ℝ) : ℝ := J / M

def knDisc (M J Q : ℝ) : ℝ := M ^ 2 - (J / M) ^ 2 - Q ^ 2

def knRPlus (M J Q : ℝ) : ℝ := M + Real.sqrt (knDisc M J Q)

def knHorizonSumSq (M J Q : ℝ) : ℝ := knRPlus M J Q ^ 2 + (J / M) ^ 2

def knArea (M J Q : ℝ) : ℝ := 4 * Real.pi * knHorizonSumSq M J Q

def knKappa (M J Q : ℝ) : ℝ := Real.sqrt (knDisc M J Q) / knHorizonSumSq M J Q

def knOmegaH (M J Q : ℝ) : ℝ := (J / M) / knHorizonSumSq M J Q

def knPhiH (M J Q : ℝ) : ℝ := Q * knRPlus M J Q / knHorizonSumSq M J Q

def knMirr (A : ℝ) : ℝ := Real.sqrt (A / (16 * Real.pi))

def crMassSq (A J Q : ℝ) : ℝ :=
  A / (16 * Real.pi) + Q ^ 2 / 2 + Real.pi * (Q ^ 4 + 4 * J ^ 2) / A

def crMass (A J Q : ℝ) : ℝ := Real.sqrt (crMassSq A J Q)

def IsSubExtremalKN (M J Q : ℝ) : Prop :=
  0 < M ∧ (J / M) ^ 2 + Q ^ 2 < M ^ 2

def IsAdmissibleKN (M J Q : ℝ) : Prop :=
  0 < M ∧ (J / M) ^ 2 + Q ^ 2 ≤ M ^ 2

theorem knDisc_nonneg {M J Q : ℝ} (h : IsAdmissibleKN M J Q) : 0 ≤ knDisc M J Q := by
  unfold knDisc; linarith [h.2]

theorem knDisc_pos {M J Q : ℝ} (h : IsSubExtremalKN M J Q) : 0 < knDisc M J Q := by
  unfold knDisc; linarith [h.2]

theorem knRPlus_ge_M {M J Q : ℝ} : M ≤ knRPlus M J Q := by
  unfold knRPlus; linarith [Real.sqrt_nonneg (knDisc M J Q)]

theorem knRPlus_pos {M J Q : ℝ} (h : IsAdmissibleKN M J Q) : 0 < knRPlus M J Q :=
  lt_of_lt_of_le h.1 knRPlus_ge_M

theorem knHorizonSumSq_eq {M J Q : ℝ} (h : IsAdmissibleKN M J Q) :
    knHorizonSumSq M J Q = 2 * M * knRPlus M J Q - Q ^ 2 := by
  have hsq : Real.sqrt (knDisc M J Q) ^ 2 = knDisc M J Q := Real.sq_sqrt (knDisc_nonneg h)
  unfold knHorizonSumSq knRPlus
  have h1 : (M + Real.sqrt (knDisc M J Q)) ^ 2 + (J / M) ^ 2 =
      M ^ 2 + 2 * M * Real.sqrt (knDisc M J Q) + Real.sqrt (knDisc M J Q) ^ 2 + (J / M) ^ 2 := by
    ring
  rw [h1, hsq]
  unfold knDisc
  ring

theorem knHorizonSumSq_pos {M J Q : ℝ} (h : IsAdmissibleKN M J Q) :
    0 < knHorizonSumSq M J Q := by
  have hrp : 0 < knRPlus M J Q := knRPlus_pos h
  unfold knHorizonSumSq
  nlinarith [sq_nonneg (J / M)]

theorem knArea_pos {M J Q : ℝ} (h : IsAdmissibleKN M J Q) : 0 < knArea M J Q :=
  mul_pos (mul_pos (by norm_num) Real.pi_pos) (knHorizonSumSq_pos h)

theorem knKappa_pos {M J Q : ℝ} (h : IsSubExtremalKN M J Q) : 0 < knKappa M J Q :=
  div_pos (Real.sqrt_pos.2 (knDisc_pos h)) (knHorizonSumSq_pos ⟨h.1, h.2.le⟩)

theorem knMirr_sq {A : ℝ} (hA : 0 ≤ A) :
    knMirr A ^ 2 = A / (16 * Real.pi) :=
  Real.sq_sqrt (div_nonneg hA (by positivity))

theorem knMirr_pos {A : ℝ} (hA : 0 < A) : 0 < knMirr A :=
  Real.sqrt_pos.2 (div_pos hA (by positivity))

theorem crMassSq_eq_mirr_form {A J Q : ℝ} (hA : 0 < A) :
    knMirr A ≠ 0 ∧
    crMassSq A J Q =
      (knMirr A + Q ^ 2 / (4 * knMirr A)) ^ 2 + J ^ 2 / (4 * knMirr A ^ 2) := by
  have hm_pos : 0 < knMirr A := knMirr_pos hA
  have hmsq : knMirr A ^ 2 = A / (16 * Real.pi) := knMirr_sq hA.le
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨hm_pos.ne', ?_⟩
  have h1 : (knMirr A + Q ^ 2 / (4 * knMirr A)) ^ 2 + J ^ 2 / (4 * knMirr A ^ 2) =
      knMirr A ^ 2 + Q ^ 2 / 2 + (Q ^ 4 / 16 + J ^ 2 / 4) / knMirr A ^ 2 := by
    field_simp [hm_pos.ne']
    ring
  rw [h1, hmsq]
  unfold crMassSq
  field_simp [hA.ne', hpi]
  ring

theorem christodoulou_ruffini_mass_formula {M J Q : ℝ} (h : IsAdmissibleKN M J Q) :
    knMirr (knArea M J Q) ≠ 0 ∧
    M ^ 2 = crMassSq (knArea M J Q) J Q ∧
    M ^ 2 = (knMirr (knArea M J Q) + Q ^ 2 / (4 * knMirr (knArea M J Q))) ^ 2 +
      J ^ 2 / (4 * knMirr (knArea M J Q) ^ 2) := by
  have hA : 0 < knArea M J Q := knArea_pos h
  have hS : 0 < knHorizonSumSq M J Q := knHorizonSumSq_pos h
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hM : M ≠ 0 := h.1.ne'
  have hSeq : knHorizonSumSq M J Q + Q ^ 2 = 2 * M * knRPlus M J Q := by
    linarith [knHorizonSumSq_eq h]
  have hMsq : M ^ 2 = crMassSq (knArea M J Q) J Q := by
    unfold crMassSq knArea
    have halg : (knHorizonSumSq M J Q + Q ^ 2) ^ 2 + 4 * J ^ 2 =
        4 * M ^ 2 * knHorizonSumSq M J Q := by
      rw [hSeq]
      unfold knHorizonSumSq
      field_simp [hM]
      ring
    field_simp [hS.ne', hpi]
    linarith
  obtain ⟨hm_ne, hmirr⟩ := crMassSq_eq_mirr_form (J := J) (Q := Q) hA
  exact ⟨hm_ne, hMsq, hMsq.trans hmirr⟩

theorem kerrNewman_smarr_formula {M J Q : ℝ} (h : IsAdmissibleKN M J Q) :
    M = knKappa M J Q / (4 * Real.pi) * knArea M J Q +
      2 * knOmegaH M J Q * J + knPhiH M J Q * Q := by
  have hS : 0 < knHorizonSumSq M J Q := knHorizonSumSq_pos h
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hM : M ≠ 0 := h.1.ne'
  have hSeq : knHorizonSumSq M J Q + Q ^ 2 = 2 * M * knRPlus M J Q := by
    linarith [knHorizonSumSq_eq h]
  unfold knKappa knArea knOmegaH knPhiH
  field_simp [hS.ne', hpi, hM]
  have hsq : Real.sqrt (knDisc M J Q) = knRPlus M J Q - M := by
    unfold knRPlus; ring
  have hJ2 : J ^ 2 = M ^ 2 * knHorizonSumSq M J Q - M ^ 2 * knRPlus M J Q ^ 2 := by
    have h2 : M ^ 2 * knHorizonSumSq M J Q = M ^ 2 * knRPlus M J Q ^ 2 + J ^ 2 := by
      unfold knHorizonSumSq; field_simp [hM]
    linarith
  have hQ2 : Q ^ 2 = 2 * M * knRPlus M J Q - knHorizonSumSq M J Q := by linarith
  rw [hsq, hJ2, hQ2]
  ring

theorem kerrNewman_area_subextremal_iff {M J Q : ℝ} (h : IsAdmissibleKN M J Q) :
    IsSubExtremalKN M J Q ↔ 16 * Real.pi ^ 2 * (Q ^ 4 + 4 * J ^ 2) < knArea M J Q ^ 2 := by
  have hM : 0 < M := h.1
  have hS : 0 < knHorizonSumSq M J Q := knHorizonSumSq_pos h
  have hSeq : knHorizonSumSq M J Q + Q ^ 2 = 2 * M * knRPlus M J Q := by
    linarith [knHorizonSumSq_eq h]
  have hQ4 : Q ^ 4 + 4 * J ^ 2 =
      4 * M ^ 2 * knHorizonSumSq M J Q - knHorizonSumSq M J Q ^ 2 -
        2 * Q ^ 2 * knHorizonSumSq M J Q := by
    have halg : (knHorizonSumSq M J Q + Q ^ 2) ^ 2 + 4 * J ^ 2 =
        4 * M ^ 2 * knHorizonSumSq M J Q := by
      rw [hSeq]; unfold knHorizonSumSq; field_simp [hM.ne']; ring
    linarith
  have hdiff : knArea M J Q ^ 2 - 16 * Real.pi ^ 2 * (Q ^ 4 + 4 * J ^ 2) =
      64 * Real.pi ^ 2 * M * knHorizonSumSq M J Q * Real.sqrt (knDisc M J Q) := by
    unfold knArea
    rw [hQ4]
    have hrt : knRPlus M J Q - M = Real.sqrt (knDisc M J Q) := by unfold knRPlus; ring
    have hfac : knHorizonSumSq M J Q ^ 2 -
        (4 * M ^ 2 * knHorizonSumSq M J Q - knHorizonSumSq M J Q ^ 2 -
          2 * Q ^ 2 * knHorizonSumSq M J Q) =
        2 * knHorizonSumSq M J Q * (knHorizonSumSq M J Q + Q ^ 2 - 2 * M ^ 2) := by ring
    have h2 : knHorizonSumSq M J Q + Q ^ 2 - 2 * M ^ 2 =
        2 * M * Real.sqrt (knDisc M J Q) := by
      rw [hSeq, ← hrt]; ring
    linear_combination 16 * Real.pi ^ 2 * hfac + 32 * Real.pi ^ 2 * knHorizonSumSq M J Q * h2
  have hpos : 0 < 64 * Real.pi ^ 2 * M * knHorizonSumSq M J Q := by
    have := Real.pi_pos; positivity
  constructor
  · intro hsub
    have hrt : 0 < Real.sqrt (knDisc M J Q) := Real.sqrt_pos.2 (knDisc_pos hsub)
    nlinarith
  · intro hlt
    refine ⟨hM, ?_⟩
    have hrt : 0 < Real.sqrt (knDisc M J Q) := by nlinarith
    have hd : 0 < knDisc M J Q := Real.sqrt_pos.1 hrt
    unfold knDisc at hd; linarith

theorem crMassSq_hasDerivAt {A J Q : ℝ → ℝ} {A' J' Q' s : ℝ}
    (hA0 : A s ≠ 0) (hA : HasDerivAt A A' s) (hJ : HasDerivAt J J' s) (hQ : HasDerivAt Q Q' s) :
    HasDerivAt (fun t => crMassSq (A t) (J t) (Q t))
      ((1 / (16 * Real.pi) - Real.pi * (Q s ^ 4 + 4 * J s ^ 2) / A s ^ 2) * A' +
        (8 * Real.pi * J s / A s) * J' +
        (Q s + 4 * Real.pi * Q s ^ 3 / A s) * Q') s := by
  have h1 : HasDerivAt (fun t => A t / (16 * Real.pi)) (A' / (16 * Real.pi)) s :=
    hA.div_const (16 * Real.pi)
  have h2 : HasDerivAt (fun t => Q t ^ 2 / 2) (Q s * Q') s := by
    have hq2 := (hQ.pow 2).div_const 2
    convert hq2 using 1
    ring
  have hnum : HasDerivAt (fun t => Real.pi * (Q t ^ 4 + 4 * J t ^ 2))
      (Real.pi * (4 * Q s ^ 3 * Q' + 8 * J s * J')) s := by
    have hq4 : HasDerivAt (fun t => Q t ^ 4) (4 * Q s ^ 3 * Q') s := by
      have := hQ.pow 4
      convert this using 1
    have hj2 : HasDerivAt (fun t => 4 * J t ^ 2) (8 * J s * J') s := by
      have := (hJ.pow 2).const_mul 4
      convert this using 1
      ring
    exact (hq4.add hj2).const_mul Real.pi
  have h3 := hnum.div hA hA0
  have hall := (h1.add h2).add h3
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine hall.congr_deriv ?_
  field_simp [hA0, hpi]
  ring

theorem crMassSq_partials_eq_kn_coeffs {M J Q : ℝ} (h : IsAdmissibleKN M J Q) :
    let A := knArea M J Q
    A ^ 2 - 16 * Real.pi ^ 2 * (Q ^ 4 + 4 * J ^ 2) =
      4 * M * knKappa M J Q * A ^ 2 ∧
    8 * Real.pi * J = 2 * M * knOmegaH M J Q * A ∧
    Q * A + 4 * Real.pi * Q ^ 3 = 2 * M * knPhiH M J Q * A := by
  intro A
  have hM : M ≠ 0 := h.1.ne'
  have hS : 0 < knHorizonSumSq M J Q := knHorizonSumSq_pos h
  have hSeq : knHorizonSumSq M J Q + Q ^ 2 = 2 * M * knRPlus M J Q := by
    linarith [knHorizonSumSq_eq h]
  have hQ4 : Q ^ 4 + 4 * J ^ 2 =
      4 * M ^ 2 * knHorizonSumSq M J Q - knHorizonSumSq M J Q ^ 2 -
        2 * Q ^ 2 * knHorizonSumSq M J Q := by
    have halg : (knHorizonSumSq M J Q + Q ^ 2) ^ 2 + 4 * J ^ 2 =
        4 * M ^ 2 * knHorizonSumSq M J Q := by
      rw [hSeq]; unfold knHorizonSumSq; field_simp [hM]; ring
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have hrt : Real.sqrt (knDisc M J Q) = knRPlus M J Q - M := by unfold knRPlus; ring
    have hQ2 : Q ^ 2 = 2 * M * knRPlus M J Q - knHorizonSumSq M J Q := by linarith
    unfold A knArea knKappa
    rw [hQ4, hrt, hQ2]
    field_simp [hS.ne']
    ring
  · unfold A knArea knOmegaH
    field_simp [hS.ne', hM]
    ring
  · unfold A knArea knPhiH
    field_simp [hS.ne']
    linear_combination Q * hSeq

theorem kerrNewman_first_law {M J Q A : ℝ → ℝ} {M' J' Q' A' s : ℝ}
    (hsub : IsAdmissibleKN (M s) (J s) (Q s))
    (hA_eq : A =ᶠ[𝓝 s] fun t => knArea (M t) (J t) (Q t))
    (hsub_ev : ∀ᶠ t in 𝓝 s, IsAdmissibleKN (M t) (J t) (Q t))
    (hM : HasDerivAt M M' s) (hJ : HasDerivAt J J' s)
    (hQ : HasDerivAt Q Q' s) (hA : HasDerivAt A A' s) :
    M' = knKappa (M s) (J s) (Q s) / (8 * Real.pi) * A' +
      knOmegaH (M s) (J s) (Q s) * J' +
      knPhiH (M s) (J s) (Q s) * Q' := by
  have hAs : A s = knArea (M s) (J s) (Q s) := hA_eq.self_of_nhds
  have hA0 : A s ≠ 0 := by rw [hAs]; exact (knArea_pos hsub).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hEq : (fun t => M t ^ 2) =ᶠ[𝓝 s] fun t => crMassSq (A t) (J t) (Q t) := by
    filter_upwards [hA_eq, hsub_ev] with t htA htsub
    rw [htA]
    exact (christodoulou_ruffini_mass_formula htsub).2.1
  have hdL : HasDerivAt (fun t => M t ^ 2) (2 * M s * M') s := by
    have := hM.pow 2
    convert this using 1
    ring
  have hdR := (crMassSq_hasDerivAt hA0 hA hJ hQ).congr_of_eventuallyEq hEq
  have heq_d := hdL.unique hdR
  obtain ⟨hcA, hcJ, hcQ⟩ := crMassSq_partials_eq_kn_coeffs hsub
  rw [← hAs] at hcA hcJ hcQ
  have hcA' : 1 / (16 * Real.pi) - Real.pi * (Q s ^ 4 + 4 * J s ^ 2) / A s ^ 2 =
      2 * M s * (knKappa (M s) (J s) (Q s) / (8 * Real.pi)) := by
    have hsp : 1 / (16 * Real.pi) - Real.pi * (Q s ^ 4 + 4 * J s ^ 2) / A s ^ 2 =
        (A s ^ 2 - 16 * Real.pi ^ 2 * (Q s ^ 4 + 4 * J s ^ 2)) / (16 * Real.pi * A s ^ 2) := by
      field_simp [hA0, hpi]
    rw [hsp, hcA]; field_simp [hA0, hpi]; ring
  have hcJ' : 8 * Real.pi * J s / A s = 2 * M s * knOmegaH (M s) (J s) (Q s) := by
    rw [hcJ]; field_simp [hA0]
  have hcQ' : Q s + 4 * Real.pi * Q s ^ 3 / A s = 2 * M s * knPhiH (M s) (J s) (Q s) := by
    have hsp : Q s + 4 * Real.pi * Q s ^ 3 / A s = (Q s * A s + 4 * Real.pi * Q s ^ 3) / A s := by
      field_simp [hA0]
    rw [hsp, hcQ]; field_simp [hA0]
  rw [hcA', hcJ', hcQ'] at heq_d
  have h2M : 2 * M s ≠ 0 := mul_ne_zero two_ne_zero hsub.1.ne'
  apply mul_left_cancel₀ h2M
  linarith

theorem kerrNewman_first_law_from_AJQ {A J Q : ℝ → ℝ} {A' J' Q' s : ℝ}
    (hApos : 0 < A s)
    (hsubA : 16 * Real.pi ^ 2 * (Q s ^ 4 + 4 * J s ^ 2) ≤ A s ^ 2)
    (hA : HasDerivAt A A' s) (hJ : HasDerivAt J J' s) (hQ : HasDerivAt Q Q' s) :
    let M0 := crMass (A s) (J s) (Q s)
    IsAdmissibleKN M0 (J s) (Q s) ∧
    knArea M0 (J s) (Q s) = A s ∧
    HasDerivAt (fun t => crMass (A t) (J t) (Q t))
      (knKappa M0 (J s) (Q s) / (8 * Real.pi) * A' +
        knOmegaH M0 (J s) (Q s) * J' +
        knPhiH M0 (J s) (Q s) * Q') s := by
  intro M0
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcr_pos : 0 < crMassSq (A s) (J s) (Q s) := by
    unfold crMassSq
    have h1 : 0 < A s / (16 * Real.pi) := div_pos hApos (by positivity)
    have h2 : 0 ≤ Q s ^ 2 / 2 := by positivity
    have h3 : 0 ≤ Real.pi * (Q s ^ 4 + 4 * J s ^ 2) / A s := by positivity
    linarith
  have hM0_pos : 0 < M0 := Real.sqrt_pos.2 hcr_pos
  have hM0_sq : M0 ^ 2 = crMassSq (A s) (J s) (Q s) := Real.sq_sqrt hcr_pos.le
  have hM0_adm : IsAdmissibleKN M0 (J s) (Q s) := by
    refine ⟨hM0_pos, ?_⟩
    have hgoal : (J s) ^ 2 + M0 ^ 2 * Q s ^ 2 ≤ M0 ^ 4 := by
      have h4 : M0 ^ 4 - M0 ^ 2 * Q s ^ 2 - J s ^ 2 =
          (A s ^ 2 - 16 * Real.pi ^ 2 * (Q s ^ 4 + 4 * J s ^ 2)) ^ 2 /
            (256 * Real.pi ^ 2 * A s ^ 2) := by
        have hsq : M0 ^ 4 = (crMassSq (A s) (J s) (Q s)) ^ 2 := by
          rw [← hM0_sq]; ring
        rw [hsq, hM0_sq]
        unfold crMassSq
        field_simp [hApos.ne', hpi.ne']
        ring
      have hnn : 0 ≤ (A s ^ 2 - 16 * Real.pi ^ 2 * (Q s ^ 4 + 4 * J s ^ 2)) ^ 2 /
          (256 * Real.pi ^ 2 * A s ^ 2) := by positivity
      linarith
    have hdiv : (J s / M0) ^ 2 + Q s ^ 2 = ((J s) ^ 2 + M0 ^ 2 * Q s ^ 2) / M0 ^ 2 := by
      field_simp [hM0_pos.ne']
    rw [hdiv, div_le_iff₀ (pow_pos hM0_pos 2)]
    linarith
  have hArea_eq : knArea M0 (J s) (Q s) = A s := by
    have hdisc_eq : knDisc M0 (J s) (Q s) =
        ((A s ^ 2 - 16 * Real.pi ^ 2 * (Q s ^ 4 + 4 * J s ^ 2)) /
          (16 * Real.pi * M0 * A s)) ^ 2 := by
      unfold knDisc
      have h4 : 256 * Real.pi ^ 2 * A s ^ 2 * (M0 ^ 4 - M0 ^ 2 * Q s ^ 2 - J s ^ 2) =
          (A s ^ 2 - 16 * Real.pi ^ 2 * (Q s ^ 4 + 4 * J s ^ 2)) ^ 2 := by
        have hsq : M0 ^ 4 = (crMassSq (A s) (J s) (Q s)) ^ 2 := by
          rw [← hM0_sq]; ring
        rw [hsq, hM0_sq]
        unfold crMassSq
        field_simp [hApos.ne', hpi.ne']
        ring
      field_simp [hM0_pos.ne', hApos.ne', hpi.ne']
      linear_combination h4
    have hnum_nn : 0 ≤ (A s ^ 2 - 16 * Real.pi ^ 2 * (Q s ^ 4 + 4 * J s ^ 2)) /
        (16 * Real.pi * M0 * A s) :=
      div_nonneg (by linarith) (by positivity)
    have hsqrt : Real.sqrt (knDisc M0 (J s) (Q s)) =
        (A s ^ 2 - 16 * Real.pi ^ 2 * (Q s ^ 4 + 4 * J s ^ 2)) /
          (16 * Real.pi * M0 * A s) := by
      rw [hdisc_eq, Real.sqrt_sq hnum_nn]
    unfold knArea
    rw [knHorizonSumSq_eq hM0_adm]
    unfold knRPlus
    rw [hsqrt]
    have hM2 : M0 ^ 2 = A s / (16 * Real.pi) + Q s ^ 2 / 2 +
        Real.pi * (Q s ^ 4 + 4 * J s ^ 2) / A s := hM0_sq
    have hexpand : 2 * M0 * (M0 + (A s ^ 2 - 16 * Real.pi ^ 2 * (Q s ^ 4 + 4 * J s ^ 2)) /
        (16 * Real.pi * M0 * A s)) =
        2 * M0 ^ 2 + (A s ^ 2 - 16 * Real.pi ^ 2 * (Q s ^ 4 + 4 * J s ^ 2)) /
          (8 * Real.pi * A s) := by
      field_simp [hM0_pos.ne', hApos.ne', hpi.ne']
      ring
    rw [hexpand, hM2]
    field_simp [hApos.ne', hpi.ne']
    ring
  have hd_sq := crMassSq_hasDerivAt hApos.ne' hA hJ hQ
  have hd_sqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (crMassSq (A s) (J s) (Q s))))
      (crMassSq (A s) (J s) (Q s)) :=
    Real.hasDerivAt_sqrt hcr_pos.ne'
  have hd_M : HasDerivAt (fun t => crMass (A t) (J t) (Q t))
      (1 / (2 * M0) *
        ((1 / (16 * Real.pi) - Real.pi * (Q s ^ 4 + 4 * J s ^ 2) / A s ^ 2) * A' +
          (8 * Real.pi * J s / A s) * J' +
          (Q s + 4 * Real.pi * Q s ^ 3 / A s) * Q')) s :=
    hd_sqrt.comp s hd_sq
  obtain ⟨hcA, hcJ, hcQ⟩ := crMassSq_partials_eq_kn_coeffs hM0_adm
  rw [hArea_eq] at hcA hcJ hcQ
  have hcA' : 1 / (16 * Real.pi) - Real.pi * (Q s ^ 4 + 4 * J s ^ 2) / A s ^ 2 =
      2 * M0 * (knKappa M0 (J s) (Q s) / (8 * Real.pi)) := by
    have hsp : 1 / (16 * Real.pi) - Real.pi * (Q s ^ 4 + 4 * J s ^ 2) / A s ^ 2 =
        (A s ^ 2 - 16 * Real.pi ^ 2 * (Q s ^ 4 + 4 * J s ^ 2)) / (16 * Real.pi * A s ^ 2) := by
      field_simp [hApos.ne', hpi.ne']
    rw [hsp, hcA]; field_simp [hApos.ne', hpi.ne']; ring
  have hcJ' : 8 * Real.pi * J s / A s = 2 * M0 * knOmegaH M0 (J s) (Q s) := by
    rw [hcJ]; field_simp [hApos.ne']
  have hcQ' : Q s + 4 * Real.pi * Q s ^ 3 / A s = 2 * M0 * knPhiH M0 (J s) (Q s) := by
    have hsp : Q s + 4 * Real.pi * Q s ^ 3 / A s = (Q s * A s + 4 * Real.pi * Q s ^ 3) / A s := by
      field_simp [hApos.ne']
    rw [hsp, hcQ]; field_simp [hApos.ne']
  refine ⟨hM0_adm, hArea_eq, hd_M.congr_deriv ?_⟩
  rw [hcA', hcJ', hcQ']
  field_simp [hM0_pos.ne']

theorem penrose_second_law_energy_bound {M J Q A : ℝ → ℝ} {M' J' Q' A' s : ℝ}
    (hsub : IsSubExtremalKN (M s) (J s) (Q s))
    (hA_eq : A =ᶠ[𝓝 s] fun t => knArea (M t) (J t) (Q t))
    (hsub_ev : ∀ᶠ t in 𝓝 s, IsAdmissibleKN (M t) (J t) (Q t))
    (hM : HasDerivAt M M' s) (hJ : HasDerivAt J J' s)
    (hQ : HasDerivAt Q Q' s) (hA : HasDerivAt A A' s) :
    (0 ≤ A' ↔ knOmegaH (M s) (J s) (Q s) * J' + knPhiH (M s) (J s) (Q s) * Q' ≤ M') ∧
    (0 < A' ↔ knOmegaH (M s) (J s) (Q s) * J' + knPhiH (M s) (J s) (Q s) * Q' < M') := by
  have h1 := kerrNewman_first_law ⟨hsub.1, hsub.2.le⟩ hA_eq hsub_ev hM hJ hQ hA
  have hcoeff : 0 < knKappa (M s) (J s) (Q s) / (8 * Real.pi) :=
    div_pos (knKappa_pos hsub) (by positivity)
  constructor
  · constructor
    · intro hA'
      have : 0 ≤ knKappa (M s) (J s) (Q s) / (8 * Real.pi) * A' := mul_nonneg hcoeff.le hA'
      linarith
    · intro hM'
      have hmul : 0 ≤ knKappa (M s) (J s) (Q s) / (8 * Real.pi) * A' := by linarith
      exact nonneg_of_mul_nonneg_right hmul hcoeff
  · constructor
    · intro hA'
      have : 0 < knKappa (M s) (J s) (Q s) / (8 * Real.pi) * A' := mul_pos hcoeff hA'
      linarith
    · intro hM'
      have hmul : 0 < knKappa (M s) (J s) (Q s) / (8 * Real.pi) * A' := by linarith
      exact pos_of_mul_pos_right hmul hcoeff.le

theorem irreducible_mass_lower_bound {M J Q : ℝ} (h : IsAdmissibleKN M J Q) :
    knMirr (knArea M J Q) ≤ M := by
  obtain ⟨hm_ne, -, hcr⟩ := christodoulou_ruffini_mass_formula h
  have hm_pos : 0 < knMirr (knArea M J Q) := knMirr_pos (knArea_pos h)
  have h1 : 0 ≤ Q ^ 2 / (4 * knMirr (knArea M J Q)) := by positivity
  have h2 : 0 ≤ J ^ 2 / (4 * knMirr (knArea M J Q) ^ 2) := by positivity
  have hsq : knMirr (knArea M J Q) ^ 2 ≤ M ^ 2 := by nlinarith
  nlinarith [h.1]

theorem second_law_global_mass_extraction_bound {M₁ J₁ Q₁ M₂ J₂ Q₂ : ℝ}
    (h₂ : IsAdmissibleKN M₂ J₂ Q₂)
    (harea : knArea M₁ J₁ Q₁ ≤ knArea M₂ J₂ Q₂) :
    M₁ - M₂ ≤ M₁ - knMirr (knArea M₁ J₁ Q₁) := by
  have hm12 : knMirr (knArea M₁ J₁ Q₁) ≤ knMirr (knArea M₂ J₂ Q₂) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right harea (by positivity))
  have hm2 : knMirr (knArea M₂ J₂ Q₂) ≤ M₂ := irreducible_mass_lower_bound h₂
  linarith

theorem extremal_kerr_extraction_efficiency {M J : ℝ}
    (hM : 0 < M) (hJ : |J| ≤ M ^ 2) :
    Real.sqrt 2 ≠ 0 ∧
    M ≠ 0 ∧
    (M - knMirr (knArea M J 0)) / M ≤ 1 - 1 / Real.sqrt 2 ∧
    ((M - knMirr (knArea M J 0)) / M = 1 - 1 / Real.sqrt 2 ↔ |J| = M ^ 2) ∧
    29 / 100 < 1 - 1 / Real.sqrt 2 ∧ 1 - 1 / Real.sqrt 2 < 30 / 100 := by
  have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hJsq : (J / M) ^ 2 ≤ M ^ 2 := by
    have h1 : J ^ 2 ≤ M ^ 4 := by
      have : |J| ^ 2 ≤ (M ^ 2) ^ 2 := by nlinarith [abs_nonneg J]
      rw [sq_abs] at this
      linarith
    rw [div_pow, div_le_iff₀ (pow_pos hM 2)]
    linarith
  have hadm : IsAdmissibleKN M J 0 := ⟨hM, by linarith⟩
  have hMirr_ge : M / Real.sqrt 2 ≤ knMirr (knArea M J 0) := by
    have hA_ge : 8 * Real.pi * M ^ 2 ≤ knArea M J 0 := by
      unfold knArea
      rw [knHorizonSumSq_eq hadm]
      have hge := knRPlus_ge_M (M := M) (J := J) (Q := 0)
      have hpi := Real.pi_pos
      have hmul : 8 * Real.pi * M * M ≤ 8 * Real.pi * M * knRPlus M J 0 :=
        mul_le_mul_of_nonneg_left hge (by positivity)
      linarith
    have hsq : (M / Real.sqrt 2) ^ 2 ≤ knMirr (knArea M J 0) ^ 2 := by
      rw [knMirr_sq (knArea_pos hadm).le, div_pow, hsq2]
      have hpi := Real.pi_pos
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    nlinarith [div_nonneg hM.le hrt2_pos.le, knMirr_pos (knArea_pos hadm)]
  have heff : (M - knMirr (knArea M J 0)) / M ≤ 1 - 1 / Real.sqrt 2 := by
    have hsub : M - knMirr (knArea M J 0) ≤ M * (1 - 1 / Real.sqrt 2) := by
      have : M * (1 - 1 / Real.sqrt 2) = M - M / Real.sqrt 2 := by ring
      linarith
    exact (div_le_iff₀ hM).2 (by linarith)
  have hiff : (M - knMirr (knArea M J 0)) / M = 1 - 1 / Real.sqrt 2 ↔ |J| = M ^ 2 := by
    constructor
    · intro heq
      have hm_eq : knMirr (knArea M J 0) = M / Real.sqrt 2 := by
        have h1 : M - knMirr (knArea M J 0) = M * (1 - 1 / Real.sqrt 2) := by
          have := (div_eq_iff hM.ne').1 heq
          linarith
        have h2 : M * (1 - 1 / Real.sqrt 2) = M - M / Real.sqrt 2 := by ring
        linarith
      have hAsq := congrArg (fun t => t ^ 2) hm_eq
      rw [knMirr_sq (knArea_pos hadm).le, div_pow, hsq2] at hAsq
      have hAeq : knArea M J 0 = 8 * Real.pi * M ^ 2 := by
        have hpi := Real.pi_ne_zero
        field_simp [hpi] at hAsq
        linarith
      unfold knArea at hAeq
      rw [knHorizonSumSq_eq hadm] at hAeq
      have hrp_eq : knRPlus M J 0 = M := by
        have hpi := Real.pi_pos
        have hmul : (8 * Real.pi * M) * knRPlus M J 0 = (8 * Real.pi * M) * M := by linarith
        exact mul_left_cancel₀ (by positivity) hmul
      have hrt0 : Real.sqrt (knDisc M J 0) = 0 := by unfold knRPlus at hrp_eq; linarith
      have hd0 : knDisc M J 0 = 0 := (Real.sqrt_eq_zero (knDisc_nonneg hadm)).1 hrt0
      unfold knDisc at hd0
      have hJ2 : J ^ 2 = M ^ 4 := by field_simp [hM.ne'] at hd0; linarith
      have habs2 : |J| ^ 2 = (M ^ 2) ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg J]
    · intro habs
      have hJ2 : (J / M) ^ 2 = M ^ 2 := by
        have h1 : J ^ 2 = M ^ 4 := by rw [← sq_abs J, habs]; ring
        field_simp [hM.ne']; linarith
      have hd0 : knDisc M J 0 = 0 := by unfold knDisc; linarith
      have hAeq : knArea M J 0 = 8 * Real.pi * M ^ 2 := by
        unfold knArea
        rw [knHorizonSumSq_eq hadm]
        unfold knRPlus
        rw [hd0, Real.sqrt_zero]
        ring
      have hm_eq : knMirr (knArea M J 0) = M / Real.sqrt 2 := by
        rw [hAeq]
        unfold knMirr
        have hpi := Real.pi_ne_zero
        have h1 : 8 * Real.pi * M ^ 2 / (16 * Real.pi) = (M / Real.sqrt 2) ^ 2 := by
          rw [div_pow, hsq2]; field_simp [hpi]; ring
        rw [h1, Real.sqrt_sq (div_nonneg hM.le hrt2_pos.le)]
      rw [hm_eq]
      field_simp [hM.ne', hrt2_pos.ne']
  have hlo : 29 / 100 < 1 - 1 / Real.sqrt 2 := by
    have h1 : 1 / Real.sqrt 2 < 71 / 100 := by
      rw [div_lt_iff₀ hrt2_pos]
      have : (100 / 71 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    linarith
  have hhi : 1 - 1 / Real.sqrt 2 < 30 / 100 := by
    have h1 : 70 / 100 < 1 / Real.sqrt 2 := by
      rw [lt_div_iff₀ hrt2_pos]
      have : Real.sqrt 2 < 100 / 70 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    linarith
  exact ⟨hrt2_pos.ne', hM.ne', heff, hiff, hlo, hhi⟩

theorem extremal_zero_temperature_limit_in_charge {M J : ℝ}
    (hM : 0 < M) (hJ : (J / M) ^ 2 < M ^ 2) :
    let Qmax := Real.sqrt (M ^ 2 - (J / M) ^ 2)
    Tendsto (fun Q => knKappa M J Q) (𝓝[<] Qmax) (𝓝[>] 0) ∧
    Tendsto (fun Q => knArea M J Q) (𝓝[<] Qmax) (𝓝 (4 * Real.pi * (M ^ 2 + (J / M) ^ 2))) ∧
    0 < 4 * Real.pi * (M ^ 2 + (J / M) ^ 2) := by
  intro Qmax
  have hQmax_pos : 0 < Qmax := Real.sqrt_pos.2 (by linarith)
  have hQmax_sq : Qmax ^ 2 = M ^ 2 - (J / M) ^ 2 := Real.sq_sqrt (by linarith)
  have hS_cont : Continuous (fun Q => knHorizonSumSq M J Q) := by
    unfold knHorizonSumSq knRPlus knDisc
    fun_prop
  have hS_at : knHorizonSumSq M J Qmax = M ^ 2 + (J / M) ^ 2 := by
    unfold knHorizonSumSq knRPlus knDisc
    rw [hQmax_sq]
    have h0 : M ^ 2 - (J / M) ^ 2 - (M ^ 2 - (J / M) ^ 2) = 0 := by ring
    rw [h0, Real.sqrt_zero, add_zero]
  have hS_pos : 0 < M ^ 2 + (J / M) ^ 2 := by nlinarith [sq_nonneg (J / M)]
  have hκ_cont : ContinuousAt (fun Q => knKappa M J Q) Qmax := by
    have hnum : ContinuousAt (fun Q => Real.sqrt (knDisc M J Q)) Qmax := by
      unfold knDisc; exact Continuous.continuousAt (by fun_prop)
    have hden : knHorizonSumSq M J Qmax ≠ 0 := by rw [hS_at]; exact hS_pos.ne'
    exact hnum.div hS_cont.continuousAt hden
  have hκ_at : knKappa M J Qmax = 0 := by
    unfold knKappa knDisc
    rw [hQmax_sq]
    have h0 : M ^ 2 - (J / M) ^ 2 - (M ^ 2 - (J / M) ^ 2) = 0 := by ring
    rw [h0, Real.sqrt_zero, zero_div]
  have hκ_tend : Tendsto (fun Q => knKappa M J Q) (𝓝[<] Qmax) (𝓝 0) := by
    rw [← hκ_at]
    exact hκ_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hκ_pos_ev : ∀ᶠ Q in 𝓝[<] Qmax, 0 < knKappa M J Q := by
    have hmem : Set.Ioo (0 : ℝ) Qmax ∈ 𝓝[<] Qmax := Ioo_mem_nhdsLT hQmax_pos
    filter_upwards [hmem] with Q hQ
    have hQsq : Q ^ 2 < Qmax ^ 2 := by nlinarith [hQ.1, hQ.2]
    exact knKappa_pos ⟨hM, by linarith⟩
  have hA_tend : Tendsto (fun Q => knArea M J Q) (𝓝[<] Qmax)
      (𝓝 (4 * Real.pi * (M ^ 2 + (J / M) ^ 2))) := by
    have hA_cont : Continuous (fun Q => knArea M J Q) := continuous_const.mul hS_cont
    have hA_at : knArea M J Qmax = 4 * Real.pi * (M ^ 2 + (J / M) ^ 2) := by
      unfold knArea; rw [hS_at]
    rw [← hA_at]
    exact hA_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hκ_tend hκ_pos_ev,
    hA_tend, mul_pos (mul_pos (by norm_num) Real.pi_pos) hS_pos⟩

theorem kerrNewman_subextremal_witness :
    let M : ℝ := 5
    let J : ℝ := 15
    let Q : ℝ := 3
    IsSubExtremalKN M J Q ∧
    knRPlus M J Q = 5 + Real.sqrt 7 ∧
    knArea M J Q = 4 * Real.pi * (41 + 10 * Real.sqrt 7) ∧
    0 < knKappa M J Q ∧
    0 < knOmegaH M J Q ∧
    0 < knPhiH M J Q ∧
    M = knKappa M J Q / (4 * Real.pi) * knArea M J Q +
      2 * knOmegaH M J Q * J + knPhiH M J Q * Q ∧
    M ^ 2 = crMassSq (knArea M J Q) J Q := by
  intro M J Q
  have hsub : IsSubExtremalKN M J Q := by
    refine ⟨by norm_num [M], ?_⟩
    norm_num [M, J, Q]
  have hdisc : knDisc M J Q = 7 := by unfold knDisc; norm_num [M, J, Q]
  have hrp : knRPlus M J Q = 5 + Real.sqrt 7 := by unfold knRPlus; rw [hdisc]
  have hS : knHorizonSumSq M J Q = 41 + 10 * Real.sqrt 7 := by
    rw [knHorizonSumSq_eq ⟨hsub.1, hsub.2.le⟩, hrp]
    norm_num [M, Q]
    ring
  have hA : knArea M J Q = 4 * Real.pi * (41 + 10 * Real.sqrt 7) := by
    unfold knArea; rw [hS]
  have hSpos : 0 < knHorizonSumSq M J Q := knHorizonSumSq_pos ⟨hsub.1, hsub.2.le⟩
  exact ⟨hsub, hrp, hA, knKappa_pos hsub,
    div_pos (by norm_num [M, J]) hSpos,
    div_pos (mul_pos (by norm_num [Q]) (knRPlus_pos ⟨hsub.1, hsub.2.le⟩)) hSpos,
    kerrNewman_smarr_formula ⟨hsub.1, hsub.2.le⟩,
    (christodoulou_ruffini_mass_formula ⟨hsub.1, hsub.2.le⟩).2.1⟩

end PhysProof.KerrNewmanMechanics

namespace PhysProof.KerrNewmanMechanics
assert_no_sorry christodoulou_ruffini_mass_formula
assert_no_sorry kerrNewman_smarr_formula
assert_no_sorry kerrNewman_area_subextremal_iff
assert_no_sorry kerrNewman_first_law
assert_no_sorry kerrNewman_first_law_from_AJQ
assert_no_sorry penrose_second_law_energy_bound
assert_no_sorry irreducible_mass_lower_bound
assert_no_sorry second_law_global_mass_extraction_bound
assert_no_sorry extremal_kerr_extraction_efficiency
assert_no_sorry extremal_zero_temperature_limit_in_charge
assert_no_sorry kerrNewman_subextremal_witness
assert_pure_kernel christodoulou_ruffini_mass_formula
assert_pure_kernel kerrNewman_smarr_formula
assert_pure_kernel kerrNewman_area_subextremal_iff
assert_pure_kernel kerrNewman_first_law
assert_pure_kernel kerrNewman_first_law_from_AJQ
assert_pure_kernel penrose_second_law_energy_bound
assert_pure_kernel irreducible_mass_lower_bound
assert_pure_kernel second_law_global_mass_extraction_bound
assert_pure_kernel extremal_kerr_extraction_efficiency
assert_pure_kernel extremal_zero_temperature_limit_in_charge
assert_pure_kernel kerrNewman_subextremal_witness
end PhysProof.KerrNewmanMechanics
