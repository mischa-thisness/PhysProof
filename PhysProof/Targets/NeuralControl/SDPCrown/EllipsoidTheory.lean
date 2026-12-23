import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import PhysProof.Util.AssertPureKernel

/-! SDP-CROWN Ellipsoid Theory — Clean-room Thms 4.1, 5.2, 5.3, C.1 & √n gap (2506.06665). -/

noncomputable section

namespace PhysProof.NeuralControl.SDPCrown

open Finset BigOperators

def relu (x : ℝ) : ℝ := max x 0

def sdpPhi {n : ℕ} (c xhat g : Fin n → ℝ) (lam : ℝ) (i : Fin n) : ℝ :=
  min (min (c i - g i - lam * xhat i) (g i + lam * xhat i)) 0

def sdpH {n : ℕ} (c xhat g : Fin n → ℝ) (rho lam : ℝ) : ℝ :=
  -(1 / 2 : ℝ) *
    (lam * (rho ^ 2 - ∑ i : Fin n, (xhat i) ^ 2) +
      (1 / lam) * ∑ i : Fin n, (sdpPhi c xhat g lam i) ^ 2)

private lemma coord_ball_square_bound (ci xi xhati gi lam : ℝ) (hlam : 0 < lam) :
    let phi := min (min (ci - gi - lam * xhati) (gi + lam * xhati)) 0
    ci * relu xi - gi * xi + (lam / 2) * (xi ^ 2 - 2 * xhati * xi) ≥ -(phi ^ 2) / (2 * lam) := by
  intro phi
  have h1 : phi ≤ ci - gi - lam * xhati := le_trans (min_le_left _ _) (min_le_left _ _)
  have h2 : phi ≤ gi + lam * xhati := le_trans (min_le_left _ _) (min_le_right _ _)
  rcases le_total 0 xi with hpos | hneg
  · have hr : relu xi = xi := max_eq_left hpos
    rw [hr]
    have hmul : phi * xi ≤ (ci - gi - lam * xhati) * xi :=
      mul_le_mul_of_nonneg_right h1 hpos
    have hsq : 0 ≤ (lam * xi + phi) ^ 2 := sq_nonneg _
    have hquad : -(phi ^ 2) / (2 * lam) ≤ (lam / 2) * xi ^ 2 + phi * xi := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    nlinarith
  · have hr : relu xi = 0 := max_eq_right hneg
    rw [hr]
    have hmul : -(phi * xi) ≤ -(gi + lam * xhati) * xi := by
      have := mul_le_mul_of_nonpos_right h2 hneg
      linarith
    have hsq : 0 ≤ (lam * xi - phi) ^ 2 := sq_nonneg _
    have hquad : -(phi ^ 2) / (2 * lam) ≤ (lam / 2) * xi ^ 2 - phi * xi := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    nlinarith

theorem sdpCrown_ball_lb {n : ℕ} (c xhat g x : Fin n → ℝ) (rho lam : ℝ)
    (hlam : 0 < lam)
    (hball : ∑ i : Fin n, (x i - xhat i) ^ 2 ≤ rho ^ 2) :
    ∑ i : Fin n, g i * x i + sdpH c xhat g rho lam ≤ ∑ i : Fin n, c i * relu (x i) := by
  have hcoord : ∀ i : Fin n,
      -(sdpPhi c xhat g lam i) ^ 2 / (2 * lam) ≤
        c i * relu (x i) - g i * x i + (lam / 2) * ((x i) ^ 2 - 2 * xhat i * x i) :=
    fun i => coord_ball_square_bound (c i) (x i) (xhat i) (g i) lam hlam
  have hsum :
      -(∑ i : Fin n, (sdpPhi c xhat g lam i) ^ 2) / (2 * lam) ≤
        ∑ i : Fin n, c i * relu (x i) - ∑ i : Fin n, g i * x i +
        (lam / 2) * ∑ i : Fin n, ((x i) ^ 2 - 2 * xhat i * x i) := by
    have h0 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcoord i)
    rw [← Finset.sum_div, Finset.sum_neg_distrib] at h0
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h0
    exact h0
  have hquad_exp :
      ∑ i : Fin n, ((x i) ^ 2 - 2 * xhat i * x i) =
        ∑ i : Fin n, (x i - xhat i) ^ 2 - ∑ i : Fin n, (xhat i) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hball_shift :
      ∑ i : Fin n, ((x i) ^ 2 - 2 * xhat i * x i) ≤ rho ^ 2 - ∑ i : Fin n, (xhat i) ^ 2 := by
    rw [hquad_exp]
    linarith
  have hlam_mul :
      (lam / 2) * ∑ i : Fin n, ((x i) ^ 2 - 2 * xhat i * x i) ≤
        (lam / 2) * (rho ^ 2 - ∑ i : Fin n, (xhat i) ^ 2) :=
    mul_le_mul_of_nonneg_left hball_shift (by linarith)
  unfold sdpH
  have hdiv :
      (∑ i : Fin n, (sdpPhi c xhat g lam i) ^ 2) / (2 * lam) =
        (1 / 2 : ℝ) * ((1 / lam) * ∑ i : Fin n, (sdpPhi c xhat g lam i) ^ 2) := by
    field_simp
  have hneg_div :
      -(∑ i : Fin n, (sdpPhi c xhat g lam i) ^ 2) / (2 * lam) =
        -((∑ i : Fin n, (sdpPhi c xhat g lam i) ^ 2) / (2 * lam)) := neg_div _ _
  linarith

theorem sdpCrown_ball_lb_needs_ball :
    ¬ ∀ {n : ℕ} (c xhat g x : Fin n → ℝ) (rho lam : ℝ), 0 < lam →
      ∑ i : Fin n, g i * x i + sdpH c xhat g rho lam ≤ ∑ i : Fin n, c i * relu (x i) := by
  intro h
  have h1 := h (n := 1) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 1) 0 1 one_pos
  norm_num [sdpH, sdpPhi, relu] at h1

theorem sdpCrown_ball_lb_needs_pos_lam :
    ¬ ∀ {n : ℕ} (c xhat g x : Fin n → ℝ) (rho lam : ℝ),
      ∑ i : Fin n, (x i - xhat i) ^ 2 ≤ rho ^ 2 →
      ∑ i : Fin n, g i * x i + sdpH c xhat g rho lam ≤ ∑ i : Fin n, c i * relu (x i) := by
  intro h
  have h1 := h (n := 1) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 1) 1 (-1) (by norm_num)
  norm_num [sdpH, sdpPhi, relu] at h1

def sdpPhi0 {n : ℕ} (c g : Fin n → ℝ) (i : Fin n) : ℝ :=
  min (min (c i - g i) (g i)) 0

theorem sdpCrown_zeroCenter_lb {n : ℕ} (c g x : Fin n → ℝ) (rho : ℝ)
    (hrho : 0 ≤ rho)
    (hball : ∑ i : Fin n, (x i) ^ 2 ≤ rho ^ 2) :
    ∑ i : Fin n, g i * x i - rho * Real.sqrt (∑ i : Fin n, (sdpPhi0 c g i) ^ 2) ≤
      ∑ i : Fin n, c i * relu (x i) := by
  have hterm : ∀ i : Fin n, sdpPhi0 c g i * |x i| ≤ c i * relu (x i) - g i * x i := by
    intro i
    have h1 : sdpPhi0 c g i ≤ c i - g i := le_trans (min_le_left _ _) (min_le_left _ _)
    have h2 : sdpPhi0 c g i ≤ g i := le_trans (min_le_left _ _) (min_le_right _ _)
    rcases le_total 0 (x i) with hpos | hneg
    · rw [abs_of_nonneg hpos, show relu (x i) = x i from max_eq_left hpos]
      nlinarith
    · rw [abs_of_nonpos hneg, show relu (x i) = 0 from max_eq_right hneg]
      nlinarith
  have hsum : ∑ i : Fin n, sdpPhi0 c g i * |x i| ≤
      ∑ i : Fin n, (c i * relu (x i) - g i * x i) :=
    Finset.sum_le_sum fun i _ => hterm i
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => -sdpPhi0 c g i) (fun i => |x i|)
  have hneg_sq : ∑ i : Fin n, (-sdpPhi0 c g i) ^ 2 = ∑ i : Fin n, (sdpPhi0 c g i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have habs_sq : ∑ i : Fin n, |x i| ^ 2 = ∑ i : Fin n, (x i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => sq_abs (x i)
  rw [hneg_sq, habs_sq] at hcs
  have hprod : (∑ i : Fin n, (-sdpPhi0 c g i) * |x i|) ^ 2 ≤
      (rho * Real.sqrt (∑ i : Fin n, (sdpPhi0 c g i) ^ 2)) ^ 2 := by
    have hnn : 0 ≤ ∑ i : Fin n, (sdpPhi0 c g i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [mul_pow, Real.sq_sqrt hnn]
    calc (∑ i : Fin n, (-sdpPhi0 c g i) * |x i|) ^ 2
      _ ≤ (∑ i : Fin n, (sdpPhi0 c g i) ^ 2) * (∑ i : Fin n, (x i) ^ 2) := hcs
      _ ≤ (∑ i : Fin n, (sdpPhi0 c g i) ^ 2) * rho ^ 2 :=
          mul_le_mul_of_nonneg_left hball hnn
      _ = rho ^ 2 * ∑ i : Fin n, (sdpPhi0 c g i) ^ 2 := mul_comm _ _
  have hrhs_nn : 0 ≤ rho * Real.sqrt (∑ i : Fin n, (sdpPhi0 c g i) ^ 2) :=
    mul_nonneg hrho (Real.sqrt_nonneg _)
  have hle_abs : ∑ i : Fin n, (-sdpPhi0 c g i) * |x i| ≤
      rho * Real.sqrt (∑ i : Fin n, (sdpPhi0 c g i) ^ 2) := by
    have h1 := le_of_sq_le_sq hprod hrhs_nn
    exact h1
  have hneg_sum : ∑ i : Fin n, (-sdpPhi0 c g i) * |x i| = -∑ i : Fin n, sdpPhi0 c g i * |x i| := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [Finset.sum_sub_distrib] at hsum
  linarith

theorem sdpCrown_zeroCenter_tight {n : ℕ} (c g : Fin n → ℝ) (rho : ℝ) (hrho : 0 ≤ rho) :
    ∃ x : Fin n → ℝ,
      (∑ i : Fin n, (x i) ^ 2 ≤ rho ^ 2) ∧
      ∑ i : Fin n, c i * relu (x i) - ∑ i : Fin n, g i * x i =
        -rho * Real.sqrt (∑ i : Fin n, (sdpPhi0 c g i) ^ 2) := by
  set S : ℝ := ∑ i : Fin n, (sdpPhi0 c g i) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  by_cases hS : S = 0
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · simp [sq_nonneg rho]
    · simp [relu, hS]
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS)
    have hsq_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS_pos
    let x : Fin n → ℝ := fun i =>
      if c i - g i ≤ g i then
        -rho * sdpPhi0 c g i / Real.sqrt S
      else
        rho * sdpPhi0 c g i / Real.sqrt S
    refine ⟨x, ?_, ?_⟩
    · have hnorm : ∑ i : Fin n, (x i) ^ 2 = rho ^ 2 := by
        have hxi : ∀ i : Fin n, (x i) ^ 2 = rho ^ 2 * (sdpPhi0 c g i) ^ 2 / S := by
          intro i
          dsimp only [x]
          split_ifs
          · rw [div_pow, Real.sq_sqrt hS_nn]
            ring
          · rw [div_pow, Real.sq_sqrt hS_nn]
            ring
        simp only [hxi, ← Finset.sum_div, ← Finset.mul_sum]
        change rho ^ 2 * S / S = rho ^ 2
        field_simp [hS]
      exact le_of_eq hnorm
    · rw [← Finset.sum_sub_distrib]
      have hterm : ∀ i : Fin n,
          c i * relu (x i) - g i * x i = -rho * (sdpPhi0 c g i) ^ 2 / Real.sqrt S := by
        intro i
        have hphi_le0 : sdpPhi0 c g i ≤ 0 := min_le_right _ _
        dsimp only [x]
        by_cases hle : c i - g i ≤ g i
        · simp only [hle, ↓reduceIte]
          have hphi_eq : sdpPhi0 c g i = min (c i - g i) 0 := by
            unfold sdpPhi0
            rw [min_eq_left hle]
          have hx_nn : 0 ≤ -rho * sdpPhi0 c g i / Real.sqrt S := by
            apply div_nonneg _ hsq_pos.le
            nlinarith
          rw [show relu (-rho * sdpPhi0 c g i / Real.sqrt S) =
              -rho * sdpPhi0 c g i / Real.sqrt S from max_eq_left hx_nn]
          by_cases hcg : c i - g i ≤ 0
          · have hp : sdpPhi0 c g i = c i - g i := by rw [hphi_eq, min_eq_left hcg]
            rw [hp]
            ring
          · push Not at hcg
            have hp : sdpPhi0 c g i = 0 := by rw [hphi_eq, min_eq_right hcg.le]
            rw [hp]
            ring
        · simp only [hle, ↓reduceIte]
          push Not at hle
          have hphi_eq : sdpPhi0 c g i = min (g i) 0 := by
            unfold sdpPhi0
            rw [min_eq_right hle.le]
          have hx_np : rho * sdpPhi0 c g i / Real.sqrt S ≤ 0 := by
            apply div_nonpos_of_nonpos_of_nonneg _ hsq_pos.le
            nlinarith
          rw [show relu (rho * sdpPhi0 c g i / Real.sqrt S) = 0 from max_eq_right hx_np]
          by_cases hg : g i ≤ 0
          · have hp : sdpPhi0 c g i = g i := by rw [hphi_eq, min_eq_left hg]
            rw [hp]
            ring
          · push Not at hg
            have hp : sdpPhi0 c g i = 0 := by rw [hphi_eq, min_eq_right hg.le]
            rw [hp]
            ring
      simp only [hterm, ← Finset.sum_div, ← Finset.mul_sum]
      change -rho * S / Real.sqrt S = -rho * Real.sqrt S
      have hsq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS_nn
      rw [div_eq_iff hsq_pos.ne']
      nlinarith

def sdpPhiExt {n : ℕ} (c xhat rhoHat xtilde rhoTilde g tau : Fin n → ℝ)
    (lam : ℝ) (i : Fin n) : ℝ :=
  rhoHat i *
    min (min
      (c i - g i + tau i * (rhoTilde i - xtilde i) - lam * (rhoHat i)⁻¹ ^ 2 * xhat i)
      (g i + tau i * (rhoTilde i + xtilde i) + lam * (rhoHat i)⁻¹ ^ 2 * xhat i)) 0

def sdpHExt {n : ℕ} (c xhat rhoHat xtilde rhoTilde g tau : Fin n → ℝ) (lam : ℝ) : ℝ :=
  -(1 / 2 : ℝ) *
    (lam * (1 - ∑ i : Fin n, ((rhoHat i)⁻¹ * xhat i) ^ 2) +
      2 * ∑ i : Fin n, tau i * ((rhoTilde i) ^ 2 - (xtilde i) ^ 2) +
      (1 / lam) * ∑ i : Fin n, (sdpPhiExt c xhat rhoHat xtilde rhoTilde g tau lam i) ^ 2)

private lemma coord_ext_square_bound (ci xi xhati rhi xti rti gi ti lam : ℝ)
    (hlam : 0 < lam) (hrh : 0 < rhi) (hti : 0 ≤ ti) (hrt : 0 ≤ rti)
    (hcross : |xti| ≤ rti)
    (hbox : (xi - xti) ^ 2 ≤ rti ^ 2) :
    let phi := rhi * min (min
      (ci - gi + ti * (rti - xti) - lam * rhi⁻¹ ^ 2 * xhati)
      (gi + ti * (rti + xti) + lam * rhi⁻¹ ^ 2 * xhati)) 0;
    -(phi ^ 2) / (2 * lam) ≤
      ci * relu xi - gi * xi +
        (lam / 2) * (rhi⁻¹ ^ 2 * (xi ^ 2 - 2 * xhati * xi)) +
        ti * (rti ^ 2 - xti ^ 2) := by
  intro phi
  have h1 : phi / rhi ≤ ci - gi + ti * (rti - xti) - lam * rhi⁻¹ ^ 2 * xhati := by
    have hd : phi / rhi = min (min
        (ci - gi + ti * (rti - xti) - lam * rhi⁻¹ ^ 2 * xhati)
        (gi + ti * (rti + xti) + lam * rhi⁻¹ ^ 2 * xhati)) 0 := by
      dsimp only [phi]
      field_simp [hrh.ne']
    rw [hd]
    exact le_trans (min_le_left _ _) (min_le_left _ _)
  have h2 : phi / rhi ≤ gi + ti * (rti + xti) + lam * rhi⁻¹ ^ 2 * xhati := by
    have hd : phi / rhi = min (min
        (ci - gi + ti * (rti - xti) - lam * rhi⁻¹ ^ 2 * xhati)
        (gi + ti * (rti + xti) + lam * rhi⁻¹ ^ 2 * xhati)) 0 := by
      dsimp only [phi]
      field_simp [hrh.ne']
    rw [hd]
    exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hbox_lin : |xi - xti| ≤ rti := by
    have hsq : |xi - xti| ^ 2 ≤ rti ^ 2 := by simpa [sq_abs] using hbox
    exact le_of_sq_le_sq hsq hrt
  have hx_le : xi ≤ xti + rti := by
    have := (abs_le.mp hbox_lin).2
    linarith
  have hx_ge : xti - rti ≤ xi := by
    have := (abs_le.mp hbox_lin).1
    linarith
  have hcross_le : xti ≤ rti := (abs_le.mp hcross).2
  have hcross_ge : -rti ≤ xti := (abs_le.mp hcross).1
  rcases le_total 0 xi with hpos | hneg
  · have hr : relu xi = xi := max_eq_left hpos
    rw [hr]
    have hbox_pen : ti * (rti - xti) * xi ≤ ti * (rti ^ 2 - xti ^ 2) := by
      have : ti * (rti - xti) * (xti + rti - xi) ≥ 0 := by
        have hrx : 0 ≤ rti - xti := by linarith
        exact mul_nonneg (mul_nonneg hti hrx) (by linarith)
      nlinarith
    have hmul : (phi / rhi) * xi ≤
        (ci - gi + ti * (rti - xti) - lam * rhi⁻¹ ^ 2 * xhati) * xi :=
      mul_le_mul_of_nonneg_right h1 hpos
    have hsq : 0 ≤ (lam * rhi⁻¹ * xi + phi) ^ 2 := sq_nonneg _
    have hquad : -(phi ^ 2) / (2 * lam) ≤ (lam / 2) * rhi⁻¹ ^ 2 * xi ^ 2 + (phi / rhi) * xi := by
      rw [div_le_iff₀ (by linarith)]
      have hrel : (phi / rhi) * xi * (2 * lam) = 2 * lam * rhi⁻¹ * xi * phi := by
        field_simp [hrh.ne']
      nlinarith
    nlinarith
  · have hr : relu xi = 0 := max_eq_right hneg
    rw [hr]
    have hbox_pen : -(ti * (rti + xti) * xi) ≤ ti * (rti ^ 2 - xti ^ 2) := by
      have : ti * (rti + xti) * (xi - (xti - rti)) ≥ 0 := by
        have hrx : 0 ≤ rti + xti := by linarith
        exact mul_nonneg (mul_nonneg hti hrx) (by linarith)
      nlinarith
    have hmul : -((phi / rhi) * xi) ≤
        -(gi + ti * (rti + xti) + lam * rhi⁻¹ ^ 2 * xhati) * xi := by
      have := mul_le_mul_of_nonpos_right h2 hneg
      linarith
    have hsq : 0 ≤ (lam * rhi⁻¹ * xi - phi) ^ 2 := sq_nonneg _
    have hquad : -(phi ^ 2) / (2 * lam) ≤ (lam / 2) * rhi⁻¹ ^ 2 * xi ^ 2 - (phi / rhi) * xi := by
      rw [div_le_iff₀ (by linarith)]
      have hrel : (phi / rhi) * xi * (2 * lam) = 2 * lam * rhi⁻¹ * xi * phi := by
        field_simp [hrh.ne']
      nlinarith
    nlinarith

theorem sdpCrown_ellipsoid_box_lb {n : ℕ}
    (c xhat rhoHat xtilde rhoTilde g tau x : Fin n → ℝ) (lam : ℝ)
    (hlam : 0 < lam)
    (hrh : ∀ i, 0 < rhoHat i)
    (hti : ∀ i, 0 ≤ tau i)
    (hrt : ∀ i, 0 ≤ rhoTilde i)
    (hcross : ∀ i, |xtilde i| ≤ rhoTilde i)
    (hell : ∑ i : Fin n, ((rhoHat i)⁻¹ * (x i - xhat i)) ^ 2 ≤ 1)
    (hbox : ∀ i, (x i - xtilde i) ^ 2 ≤ (rhoTilde i) ^ 2) :
    ∑ i : Fin n, g i * x i + sdpHExt c xhat rhoHat xtilde rhoTilde g tau lam ≤
      ∑ i : Fin n, c i * relu (x i) := by
  have hcoord : ∀ i : Fin n,
      -(sdpPhiExt c xhat rhoHat xtilde rhoTilde g tau lam i) ^ 2 / (2 * lam) ≤
        c i * relu (x i) - g i * x i +
          (lam / 2) * ((rhoHat i)⁻¹ ^ 2 * ((x i) ^ 2 - 2 * xhat i * x i)) +
          tau i * ((rhoTilde i) ^ 2 - (xtilde i) ^ 2) :=
    fun i => coord_ext_square_bound (c i) (x i) (xhat i) (rhoHat i) (xtilde i) (rhoTilde i)
      (g i) (tau i) lam hlam (hrh i) (hti i) (hrt i) (hcross i) (hbox i)
  have hsum :
      -(∑ i : Fin n, (sdpPhiExt c xhat rhoHat xtilde rhoTilde g tau lam i) ^ 2) / (2 * lam) ≤
        ∑ i : Fin n, c i * relu (x i) - ∑ i : Fin n, g i * x i +
        (lam / 2) * ∑ i : Fin n, ((rhoHat i)⁻¹ ^ 2 * ((x i) ^ 2 - 2 * xhat i * x i)) +
        ∑ i : Fin n, tau i * ((rhoTilde i) ^ 2 - (xtilde i) ^ 2) := by
    have h0 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcoord i)
    rw [← Finset.sum_div, Finset.sum_neg_distrib] at h0
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum] at h0
    exact h0
  have hquad_exp :
      ∑ i : Fin n, ((rhoHat i)⁻¹ ^ 2 * ((x i) ^ 2 - 2 * xhat i * x i)) =
        ∑ i : Fin n, ((rhoHat i)⁻¹ * (x i - xhat i)) ^ 2 -
        ∑ i : Fin n, ((rhoHat i)⁻¹ * xhat i) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hell_shift :
      ∑ i : Fin n, ((rhoHat i)⁻¹ ^ 2 * ((x i) ^ 2 - 2 * xhat i * x i)) ≤
        1 - ∑ i : Fin n, ((rhoHat i)⁻¹ * xhat i) ^ 2 := by
    rw [hquad_exp]
    linarith
  have hlam_mul :
      (lam / 2) * ∑ i : Fin n, ((rhoHat i)⁻¹ ^ 2 * ((x i) ^ 2 - 2 * xhat i * x i)) ≤
        (lam / 2) * (1 - ∑ i : Fin n, ((rhoHat i)⁻¹ * xhat i) ^ 2) :=
    mul_le_mul_of_nonneg_left hell_shift (by linarith)
  unfold sdpHExt
  have hdiv :
      (∑ i : Fin n, (sdpPhiExt c xhat rhoHat xtilde rhoTilde g tau lam i) ^ 2) / (2 * lam) =
        (1 / 2 : ℝ) * ((1 / lam) *
          ∑ i : Fin n, (sdpPhiExt c xhat rhoHat xtilde rhoTilde g tau lam i) ^ 2) := by
    field_simp
  have hneg_div :
      -(∑ i : Fin n, (sdpPhiExt c xhat rhoHat xtilde rhoTilde g tau lam i) ^ 2) / (2 * lam) =
        -((∑ i : Fin n, (sdpPhiExt c xhat rhoHat xtilde rhoTilde g tau lam i) ^ 2) / (2 * lam)) :=
    neg_div _ _
  linarith

theorem sdpCrown_strictly_tighter_sqrt_n (n : ℕ) (hn : 2 ≤ n) :
    let c : Fin n → ℝ := fun _ => -1
    let g : Fin n → ℝ := fun _ => -(1 / 2 : ℝ)
    let chordOffset : ℝ := -(n : ℝ) / 2
    let sdpOffset : ℝ := -Real.sqrt (∑ i : Fin n, (sdpPhi0 c g i) ^ 2)
    chordOffset < sdpOffset ∧ sdpOffset = -(Real.sqrt (n : ℝ)) / 2 := by
  intro c g chordOffset sdpOffset
  have hphi : ∀ i : Fin n, sdpPhi0 c g i = -(1 / 2 : ℝ) := by
    intro i
    simp only [sdpPhi0, c, g]
    norm_num
  have hsum : ∑ i : Fin n, (sdpPhi0 c g i) ^ 2 = (n : ℝ) / 4 := by
    simp only [hphi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsdp_eq : sdpOffset = -(Real.sqrt (n : ℝ)) / 2 := by
    dsimp only [sdpOffset]
    rw [hsum, Real.sqrt_div (Nat.cast_nonneg n),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
    ring
  refine ⟨?_, hsdp_eq⟩
  rw [hsdp_eq]
  dsimp only [chordOffset]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq : Real.sqrt (n : ℝ) < (n : ℝ) := by
    have hlt : (n : ℝ) < (n : ℝ) ^ 2 := by nlinarith
    have := Real.sqrt_lt_sqrt (Nat.cast_nonneg n) hlt
    rwa [Real.sqrt_sq (Nat.cast_nonneg n)] at this
  linarith

theorem sdpCrown_ext_counterexample_without_crossing_box :
    let c : Fin 1 → ℝ := fun _ => 0
    let xhat : Fin 1 → ℝ := fun _ => 0
    let rhoHat : Fin 1 → ℝ := fun _ => 1
    let xtilde : Fin 1 → ℝ := fun _ => 2
    let rhoTilde : Fin 1 → ℝ := fun _ => 1
    let g : Fin 1 → ℝ := fun _ => 0
    let tau : Fin 1 → ℝ := fun _ => 10
    let x : Fin 1 → ℝ := fun _ => 1
    (∑ i : Fin 1, ((rhoHat i)⁻¹ * (x i - xhat i)) ^ 2 ≤ 1) ∧
    (∀ i, (x i - xtilde i) ^ 2 ≤ (rhoTilde i) ^ 2) ∧
    ∑ i : Fin 1, c i * relu (x i) <
      ∑ i : Fin 1, g i * x i + sdpHExt c xhat rhoHat xtilde rhoTilde g tau 10 := by
  refine ⟨?_, ?_, ?_⟩
  · simp
  · intro i
    norm_num
  · unfold sdpHExt sdpPhiExt relu
    norm_num

assert_pure_kernel sdpCrown_ball_lb
assert_pure_kernel sdpCrown_ball_lb_needs_ball
assert_pure_kernel sdpCrown_ball_lb_needs_pos_lam
assert_pure_kernel sdpCrown_zeroCenter_lb
assert_pure_kernel sdpCrown_zeroCenter_tight
assert_pure_kernel sdpCrown_ellipsoid_box_lb
assert_pure_kernel sdpCrown_strictly_tighter_sqrt_n
assert_pure_kernel sdpCrown_ext_counterexample_without_crossing_box

end PhysProof.NeuralControl.SDPCrown
