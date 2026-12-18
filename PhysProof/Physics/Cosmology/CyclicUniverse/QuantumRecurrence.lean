import PhysProof.Physics.Cosmology.CyclicUniverse.BoltzmannEntropy
import PhysProof.ThirdParty.DeepMind.QuantumRecurrence.StateRecurrence
import PhysProof.ThirdParty.DeepMind.QuantumRecurrence.UnitaryRecurrence
import PhysProof.ThirdParty.DeepMind.QuantumRecurrence.RandomHamiltonianLowerBound
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Real.Irrational
import PhysProof.Util.AssertPureKernel

/-! Quantum Recurrence — `Periodicity.lean` proves one half of the dichotomy in arXiv:2605.30405v1 (Carroll-Diachenko-Dulani 2026), §II. -/

set_option linter.style.longLine false

namespace PhysProof
namespace CyclicUniverse

open Complex Real Filter

variable {D m : ℕ}

theorem simultaneous_dirichlet (θ : Fin D → ℝ) {M : ℕ} (hM : 0 < M) :
    ∃ m : ℕ, 0 < m ∧ m ≤ M ^ D ∧
      ∃ p : Fin D → ℤ, ∀ k, |(m : ℝ) * θ k - p k| < 1 / M := by
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let f : ℕ → Fin D → ℤ := fun j k => ⌊Int.fract ((j : ℝ) * θ k) * M⌋
  let S : Finset ℕ := Finset.range (M ^ D + 1)
  let T : Finset (Fin D → ℤ) := Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) M
  have hcard : T.card < S.card := by
    simp [S, T, Fintype.card_piFinset, Int.card_Ico]
  have hmaps : Set.MapsTo f S T := by
    intro j _
    simp only [T, f, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Ico]
    intro k
    constructor
    · exact Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg _) hMR.le)
    · rw [Int.floor_lt]
      push_cast
      exact mul_lt_of_lt_one_left hMR (Int.fract_lt_one _)
  have key : ∀ x y : ℕ, x < y → y ≤ M ^ D → f x = f y →
      ∃ m : ℕ, 0 < m ∧ m ≤ M ^ D ∧
        ∃ p : Fin D → ℤ, ∀ k, |(m : ℝ) * θ k - p k| < 1 / M := by
    intro x y hxy hy hf
    refine ⟨y - x, Nat.sub_pos_of_lt hxy, le_trans (Nat.sub_le _ _) hy,
      fun k => ⌊(y : ℝ) * θ k⌋ - ⌊(x : ℝ) * θ k⌋, fun k => ?_⟩
    have hfk : ⌊Int.fract ((y : ℝ) * θ k) * M⌋ = ⌊Int.fract ((x : ℝ) * θ k) * M⌋ :=
      (congrFun hf k).symm
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hfk
    have hid : ((y - x : ℕ) : ℝ) * θ k - ((⌊(y : ℝ) * θ k⌋ - ⌊(x : ℝ) * θ k⌋ : ℤ) : ℝ)
        = Int.fract ((y : ℝ) * θ k) - Int.fract ((x : ℝ) * θ k) := by
      rw [Nat.cast_sub hxy.le]
      push_cast
      simp only [Int.fract]
      ring
    rw [hid, lt_div_iff₀ hMR]
    calc |Int.fract ((y : ℝ) * θ k) - Int.fract ((x : ℝ) * θ k)| * M
        = |Int.fract ((y : ℝ) * θ k) * M - Int.fract ((x : ℝ) * θ k) * M| := by
          rw [← sub_mul, abs_mul, abs_of_pos hMR]
      _ < 1 := h1
  obtain ⟨x, hx, y, hy, hne, hfxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hx' : x ≤ M ^ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
  have hy' : y ≤ M ^ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
  rcases lt_or_gt_of_ne hne with h | h
  · exact key x y h hy' hfxy
  · exact key y x h hx' hfxy.symm

theorem simultaneous_dirichlet_scaled (θ : Fin D → ℝ) (K : ℝ) {M : ℕ} (hM : 0 < M) :
    ∃ m : ℕ, 0 < m ∧ m ≤ M ^ D ∧
      ∃ p : Fin D → ℤ, ∀ k, |(m : ℝ) * K * θ k - p k| < 1 / M := by
  obtain ⟨m, hm0, hmM, p, hp⟩ := simultaneous_dirichlet (fun k => K * θ k) hM
  exact ⟨m, hm0, hmM, p, fun k => by rw [mul_assoc]; exact hp k⟩

theorem phase_recurrence_quantitative (E : Fin D → ℝ) {M : ℕ} (hM : 0 < M) (K : ℝ) :
    ∃ m : ℕ, 0 < m ∧ m ≤ M ^ D ∧ ∀ k,
      ‖Complex.exp ((↑(-(E k) * ((m : ℝ) * K)) : ℂ) * Complex.I) - 1‖ < 2 * Real.pi / M := by
  obtain ⟨m, hm0, hmM, p, hp⟩ :=
    simultaneous_dirichlet (fun k => -(E k) * K / (2 * Real.pi)) hM
  refine ⟨m, hm0, hmM, fun k => ?_⟩
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpk : |(m : ℝ) * (-(E k) * K / (2 * Real.pi)) - p k| < 1 / M := hp k
  have hphase : -(E k) * ((m : ℝ) * K)
      = (p k : ℝ) * (2 * Real.pi)
        + 2 * Real.pi * ((m : ℝ) * (-(E k) * K / (2 * Real.pi)) - p k) := by
    field_simp
    ring
  have hexp : Complex.exp ((↑(-(E k) * ((m : ℝ) * K)) : ℂ) * Complex.I)
      = Complex.exp (Complex.I *
          ↑(2 * Real.pi * ((m : ℝ) * (-(E k) * K / (2 * Real.pi)) - p k))) := by
    rw [hphase]
    push_cast
    rw [show (((p k : ℂ) * (2 * π) + 2 * π * ((m : ℂ) * (-(E k : ℂ) * K / (2 * π)) - p k)) * I)
        = (p k : ℂ) * (2 * π * I)
          + I * (2 * π * ((m : ℂ) * (-(E k : ℂ) * K / (2 * π)) - p k)) by ring]
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  rw [hexp]
  calc ‖Complex.exp (Complex.I *
          ↑(2 * Real.pi * ((m : ℝ) * (-(E k) * K / (2 * Real.pi)) - p k))) - 1‖
      ≤ ‖2 * Real.pi * ((m : ℝ) * (-(E k) * K / (2 * Real.pi)) - p k)‖ :=
        Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = 2 * Real.pi * |(m : ℝ) * (-(E k) * K / (2 * Real.pi)) - p k| := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos h2pi]
    _ < 2 * Real.pi * (1 / M) := by gcongr
    _ = 2 * Real.pi / M := by ring

theorem phase_recurrence (E : Fin D → ℝ) {δ : ℝ} (hδ : 0 < δ) (T₀ : ℝ) :
    ∃ t ≥ T₀, ∀ k, ‖Complex.exp ((↑(-(E k) * t) : ℂ) * Complex.I) - 1‖ < δ := by
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * Real.pi / δ)
  have hMR : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hM0 : 0 < M := by exact_mod_cast hMR
  have hb : 2 * Real.pi / M < δ := by
    rw [div_lt_iff₀ hMR]
    rw [div_lt_iff₀ hδ] at hM
    linarith
  obtain ⟨m, hm0, -, hm⟩ := phase_recurrence_quantitative E hM0 (max T₀ 1)
  refine ⟨(m : ℝ) * max T₀ 1, ?_, fun k => lt_trans (hm k) hb⟩
  have hK : (0 : ℝ) ≤ max T₀ 1 := le_trans zero_le_one (le_max_right _ _)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  calc T₀ ≤ max T₀ 1 := le_max_left _ _
    _ = 1 * max T₀ 1 := (one_mul _).symm
    _ ≤ (m : ℝ) * max T₀ 1 := by gcongr

theorem norm_psi_sub_initial (α : Fin D → ℂ) (E : Fin D → ℝ) (t : ℝ) (k : Fin D) :
    ‖psi α E t k - α k‖ = ‖α k‖ * ‖Complex.exp ((↑(-(E k) * t) : ℂ) * Complex.I) - 1‖ := by
  unfold psi
  rw [← norm_mul, mul_sub, mul_one]

theorem psi_recurrence_quantitative (α : Fin D → ℂ) (E : Fin D → ℝ) {M : ℕ} (hM : 0 < M)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ t, K ≤ t ∧ t ≤ (M : ℝ) ^ D * K ∧ ∀ k,
      ‖psi α E t k - α k‖ ≤ 2 * Real.pi * ‖α k‖ / M := by
  obtain ⟨m, hm0, hmM, hm⟩ := phase_recurrence_quantitative E hM K
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hmM' : (m : ℝ) ≤ (M : ℝ) ^ D := by exact_mod_cast hmM
  refine ⟨(m : ℝ) * K, ?_, by gcongr, fun k => ?_⟩
  · calc K = 1 * K := (one_mul K).symm
      _ ≤ (m : ℝ) * K := by gcongr
  · rw [norm_psi_sub_initial]
    calc ‖α k‖ * ‖Complex.exp ((↑(-(E k) * ((m : ℝ) * K)) : ℂ) * Complex.I) - 1‖
        ≤ ‖α k‖ * (2 * Real.pi / M) := mul_le_mul_of_nonneg_left (hm k).le (norm_nonneg _)
      _ = 2 * Real.pi * ‖α k‖ / M := by ring

theorem psi_recurrence_coord (α : Fin D → ℂ) (E : Fin D → ℝ) {ε : ℝ} (hε : 0 < ε)
    (T₀ : ℝ) : ∃ t ≥ T₀, ∀ k, ‖psi α E t k - α k‖ < ε := by
  have hA : 0 < ‖α‖ + 1 := by positivity
  obtain ⟨t, ht, hph⟩ := phase_recurrence E (div_pos hε hA) T₀
  refine ⟨t, ht, fun k => ?_⟩
  rw [norm_psi_sub_initial]
  calc ‖α k‖ * ‖Complex.exp ((↑(-(E k) * t) : ℂ) * Complex.I) - 1‖
      ≤ ‖α‖ * (ε / (‖α‖ + 1)) :=
        mul_le_mul (norm_le_pi_norm α k) (hph k).le (norm_nonneg _) (norm_nonneg _)
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ hA]
        nlinarith [norm_nonneg α]

theorem psi_recurrence (α : Fin D → ℂ) (E : Fin D → ℝ) {ε : ℝ} (hε : 0 < ε) (T₀ : ℝ) :
    ∃ t ≥ T₀, ‖psi α E t - psi α E 0‖ < ε := by
  obtain ⟨t, ht, h⟩ := psi_recurrence_coord α E hε T₀
  refine ⟨t, ht, ?_⟩
  rw [psi_zero, pi_norm_lt_iff hε]
  intro k
  simpa only [Pi.sub_apply] using h k

theorem psi_recurrence_frequently (α : Fin D → ℂ) (E : Fin D → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ t in atTop, ‖psi α E t - psi α E 0‖ < ε :=
  Filter.frequently_atTop.mpr fun T₀ => psi_recurrence α E hε T₀

theorem psi_recurrence_l2 (α : Fin D → ℂ) (E : Fin D → ℝ) {ε : ℝ} (hε : 0 < ε) (T₀ : ℝ) :
    ∃ t ≥ T₀, ∑ k, ‖psi α E t k - α k‖ ^ 2 < ε ^ 2 := by
  have hS0 : 0 ≤ ∑ k, ‖α k‖ ^ 2 := Finset.sum_nonneg fun k _ => by positivity
  have hS1 : 0 < ∑ k, ‖α k‖ ^ 2 + 1 := by linarith
  obtain ⟨t, ht, hph⟩ := phase_recurrence E (div_pos hε hS1) T₀
  refine ⟨t, ht, ?_⟩
  have hδ0 : 0 < ε / (∑ k, ‖α k‖ ^ 2 + 1) := div_pos hε hS1
  calc ∑ k, ‖psi α E t k - α k‖ ^ 2
      ≤ ∑ k, ‖α k‖ ^ 2 * (ε / (∑ k, ‖α k‖ ^ 2 + 1)) ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_psi_sub_initial, mul_pow]
        gcongr
        exact (hph k).le
    _ = (∑ k, ‖α k‖ ^ 2) * (ε / (∑ k, ‖α k‖ ^ 2 + 1)) ^ 2 := by rw [← Finset.sum_mul]
    _ < ε ^ 2 := by
        set S := ∑ k, ‖α k‖ ^ 2
        rw [div_pow, mul_div_assoc', div_lt_iff₀ (by positivity)]
        have hε2 : 0 < ε ^ 2 := by positivity
        nlinarith [mul_pos hε2 (by positivity : (0 : ℝ) < S ^ 2 + S + 1)]

theorem observable_recurrence {X : Type*} [PseudoMetricSpace X] (α : Fin D → ℂ)
    (E : Fin D → ℝ) {F : (Fin D → ℂ) → X} (hF : ContinuousAt F α) {ε : ℝ} (hε : 0 < ε)
    (T₀ : ℝ) : ∃ t ≥ T₀, dist (F (psi α E t)) (F (psi α E 0)) < ε := by
  obtain ⟨δ, hδ, hFδ⟩ := Metric.continuousAt_iff.mp hF ε hε
  obtain ⟨t, ht, hclose⟩ := psi_recurrence α E hδ T₀
  refine ⟨t, ht, ?_⟩
  rw [psi_zero] at hclose ⊢
  exact hFδ (by rwa [dist_eq_norm])

theorem continuous_pa_vec (C : Coarsegraining D m) :
    Continuous (fun v : Fin D → ℂ => fun a => (qform (C.M a) v).re) := by
  unfold qform
  fun_prop

theorem continuous_sqb_state (C : Coarsegraining D m) :
    Continuous (fun v : Fin D → ℂ => ∑ a, (qform (C.M a) v).re * Real.log (C.dim a)) := by
  unfold qform
  fun_prop

theorem pa_recurrence (C : Coarsegraining D m) (α : Fin D → ℂ) (E : Fin D → ℝ) {ε : ℝ}
    (hε : 0 < ε) (T₀ : ℝ) : ∃ t ≥ T₀, ∀ a, |pa C α E a t - pa C α E a 0| < ε := by
  obtain ⟨t, ht, h⟩ := observable_recurrence α E (continuous_pa_vec C).continuousAt hε T₀
  refine ⟨t, ht, fun a => ?_⟩
  have := (dist_pi_lt_iff hε).mp h a
  rw [Real.dist_eq] at this
  exact this

theorem SQB_recurrence (C : Coarsegraining D m) (α : Fin D → ℂ) (E : Fin D → ℝ) {ε : ℝ}
    (hε : 0 < ε) (T₀ : ℝ) : ∃ t ≥ T₀, |SQB C α E t - SQB C α E 0| < ε := by
  obtain ⟨t, ht, h⟩ := observable_recurrence α E (continuous_sqb_state C).continuousAt hε T₀
  refine ⟨t, ht, ?_⟩
  rw [Real.dist_eq] at h
  exact h

theorem SQB_recurrence_frequently (C : Coarsegraining D m) (α : Fin D → ℂ) (E : Fin D → ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∃ᶠ t in atTop, |SQB C α E t - SQB C α E 0| < ε :=
  Filter.frequently_atTop.mpr fun T₀ => SQB_recurrence C α E hε T₀

theorem quantum_recurrence_simultaneous (C : Coarsegraining D m) (α : Fin D → ℂ)
    (E : Fin D → ℝ) {ε : ℝ} (hε : 0 < ε) (T₀ : ℝ) :
    ∃ t ≥ T₀, ‖psi α E t - psi α E 0‖ < ε ∧ (∀ a, |pa C α E a t - pa C α E a 0| < ε) ∧
      |SQB C α E t - SQB C α E 0| < ε := by
  have hF : Continuous (fun v : Fin D → ℂ =>
      (v, ((fun a => (qform (C.M a) v).re),
        ∑ a, (qform (C.M a) v).re * Real.log (C.dim a)))) :=
    continuous_id.prodMk ((continuous_pa_vec C).prodMk (continuous_sqb_state C))
  obtain ⟨t, ht, h⟩ := observable_recurrence α E hF.continuousAt hε T₀
  refine ⟨t, ht, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rwa [dist_eq_norm] at h1, fun a => ?_, by rwa [Real.dist_eq] at h3⟩
  have := (dist_pi_lt_iff hε).mp h2 a
  rwa [Real.dist_eq] at this

theorem exact_recurrence_of_commensurable (α : Fin D → ℂ) {E : Fin D → ℝ} {ω : ℝ}
    (h : Commensurable E ω) (T₀ : ℝ) : ∃ t ≥ T₀, psi α E t = psi α E 0 := by
  have hT : 0 < period ω := period_pos h.1
  obtain ⟨n, hn⟩ := exists_nat_ge (T₀ / period ω)
  refine ⟨n * period ω, ?_, (psi_periodic' α h).nat_mul_eq n⟩
  rwa [div_le_iff₀ hT] at hn

theorem psi_return_of_populated_commensurable (α : Fin D → ℂ) (E : Fin D → ℝ) {ω : ℝ}
    (hω : 0 < ω) (h : ∀ k, α k ≠ 0 → ∃ p : ℤ, E k = (p : ℝ) * ω) (n : ℤ) :
    psi α E ((n : ℝ) * (2 * π / ω)) = psi α E 0 := by
  funext k
  rw [psi_zero]
  by_cases hk : α k = 0
  · simp [psi, hk]
  obtain ⟨p, hp⟩ := h k hk
  have key : Complex.exp ((↑(-(E k) * ((n : ℝ) * (2 * π / ω))) : ℂ) * Complex.I) = 1 :=
    phase_one_iff.mpr ⟨-(p * n), by rw [hp]; push_cast; field_simp⟩
  unfold psi
  rw [key, mul_one]

theorem exact_recurrence_of_populated_commensurable (α : Fin D → ℂ) (E : Fin D → ℝ) {ω : ℝ}
    (hω : 0 < ω) (h : ∀ k, α k ≠ 0 → ∃ p : ℤ, E k = (p : ℝ) * ω) (T₀ : ℝ) :
    ∃ t ≥ T₀, psi α E t = psi α E 0 := by
  have hP : 0 < 2 * π / ω := by positivity
  obtain ⟨n, hn⟩ := exists_nat_ge (T₀ / (2 * π / ω))
  refine ⟨((n : ℤ) : ℝ) * (2 * π / ω), ?_, psi_return_of_populated_commensurable α E hω h n⟩
  rw [div_le_iff₀ hP] at hn
  push_cast
  exact hn

theorem exact_return_iff_populated_commensurable (α : Fin D → ℂ) (E : Fin D → ℝ) :
    (∃ T : ℝ, T ≠ 0 ∧ psi α E T = psi α E 0) ↔
      ∃ ω : ℝ, 0 < ω ∧ ∀ k, α k ≠ 0 → ∃ p : ℤ, E k = (p : ℝ) * ω := by
  constructor
  · rintro ⟨T, hT, hper⟩
    refine ⟨2 * π / |T|, div_pos (by positivity) (abs_pos.mpr hT), fun k hk => ?_⟩
    obtain ⟨n, hn⟩ := phase_one_iff.mp (phase_one_of_period α E k hk hper)
    rcases lt_or_gt_of_ne hT with hneg | hpos
    · refine ⟨n, ?_⟩
      rw [abs_of_neg hneg]
      field_simp
      linarith
    · refine ⟨-n, ?_⟩
      rw [abs_of_pos hpos]
      field_simp
      push_cast
      linarith
  · rintro ⟨ω, hω, h⟩
    refine ⟨2 * π / ω, (div_pos (by positivity) hω).ne', ?_⟩
    simpa using psi_return_of_populated_commensurable α E hω h 1

theorem exact_return_without_commensurable :
    (∀ T₀ : ℝ, ∃ t ≥ T₀,
        psi ![(1 : ℂ), 0] ![1, Real.sqrt 2] t = psi ![(1 : ℂ), 0] ![1, Real.sqrt 2] 0) ∧
      ¬ ∃ ω, Commensurable ![(1 : ℝ), Real.sqrt 2] ω := by
  refine ⟨exact_recurrence_of_populated_commensurable _ _ (ω := 1) one_pos ?_, ?_⟩
  · intro k hk
    fin_cases k
    · exact ⟨1, by simp⟩
    · simp at hk
  · rintro ⟨ω, hc⟩
    exact (no_period_of_irrational ![(1 : ℂ), 1] ![1, Real.sqrt 2] 0 1 (by simp) (by simp)
      (by simp) (by simpa using irrational_sqrt_two)).1 (period ω) (period_pos hc.1).ne'
      (by rw [psi_period_eq_initial _ hc, psi_zero])

theorem ne_zero_of_irrational_ratio {E : Fin D → ℝ} {j k : Fin D}
    (hirr : Irrational (E k / E j)) : E j ≠ 0 :=
  (div_ne_zero_iff.mp hirr.ne_zero).2

theorem recurrence_without_period (α : Fin D → ℂ) (E : Fin D → ℝ) (j k : Fin D)
    (hj : α j ≠ 0) (hk : α k ≠ 0) (hirr : Irrational (E k / E j)) :
    (∀ ε > 0, ∀ T₀ : ℝ, ∃ t ≥ T₀, ‖psi α E t - psi α E 0‖ < ε) ∧
      ∀ T : ℝ, T ≠ 0 → psi α E T ≠ psi α E 0 :=
  ⟨fun _ hε T₀ => psi_recurrence α E hε T₀,
    fun T hT hper => (no_period_of_irrational α E j k hj hk
      (ne_zero_of_irrational_ratio hirr) hirr).1 T hT hper⟩

theorem recurrence_distance_pos_of_irrational (α : Fin D → ℂ) (E : Fin D → ℝ) (j k : Fin D)
    (hj : α j ≠ 0) (hk : α k ≠ 0) (hirr : Irrational (E k / E j))
    {t : ℝ} (ht : t ≠ 0) : 0 < ‖psi α E t - psi α E 0‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr
    (fun hper => (no_period_of_irrational α E j k hj hk (ne_zero_of_irrational_ratio hirr)
      hirr).1 t ht hper))

theorem psi_recurrence_eps_zero_false (α : Fin D → ℂ) (E : Fin D → ℝ) (j k : Fin D)
    (hj : α j ≠ 0) (hk : α k ≠ 0) (hirr : Irrational (E k / E j)) :
    ¬ ∀ T₀ : ℝ, ∃ t ≥ T₀, ‖psi α E t - psi α E 0‖ ≤ 0 := by
  intro h
  obtain ⟨t, ht, h0⟩ := h 1
  have hpos := recurrence_distance_pos_of_irrational α E j k hj hk hirr
    (lt_of_lt_of_le one_pos ht).ne'
  linarith

example : (∀ ε > 0, ∀ T₀ : ℝ, ∃ t ≥ T₀,
      ‖psi ![(1 : ℂ), 1] ![1, Real.sqrt 2] t - psi ![(1 : ℂ), 1] ![1, Real.sqrt 2] 0‖ < ε) ∧
    ∀ T : ℝ, T ≠ 0 →
      psi ![(1 : ℂ), 1] ![1, Real.sqrt 2] T ≠ psi ![(1 : ℂ), 1] ![1, Real.sqrt 2] 0 :=
  recurrence_without_period _ _ 0 1 (by simp) (by simp) (by simpa using irrational_sqrt_two)

example : ¬ ∀ T₀ : ℝ, ∃ t ≥ T₀,
    ‖psi ![(1 : ℂ), 1] ![1, Real.sqrt 2] t - psi ![(1 : ℂ), 1] ![1, Real.sqrt 2] 0‖ ≤ 0 :=
  psi_recurrence_eps_zero_false _ _ 0 1 (by simp) (by simp)
    (by simpa using irrational_sqrt_two)

example (T₀ : ℝ) : ∃ t ≥ T₀, psi ![(1 : ℂ), 1] ![1, 2] t = psi ![(1 : ℂ), 1] ![1, 2] 0 :=
  exact_recurrence_of_commensurable _ (ω := 1)
    ⟨one_pos, fun k => by fin_cases k <;> [exact ⟨1, by simp⟩; exact ⟨2, by simp⟩]⟩ T₀

example : ¬ ∀ (α : Fin 2 → ℂ) (E : Fin 2 → ℝ),
    ¬ ∀ T₀ : ℝ, ∃ t ≥ T₀, ‖psi α E t - psi α E 0‖ ≤ 0 := by
  intro h
  apply h ![1, 1] ![1, 2]
  intro T₀
  obtain ⟨t, ht, he⟩ := exact_recurrence_of_commensurable ![(1 : ℂ), 1] (E := ![1, 2]) (ω := 1)
    ⟨one_pos, fun k => by fin_cases k <;> [exact ⟨1, by simp⟩; exact ⟨2, by simp⟩]⟩ T₀
  exact ⟨t, ht, by rw [he, sub_self, norm_zero]⟩

example : ¬ ∀ (α : Fin 2 → ℂ) (E : Fin 2 → ℝ),
    (∃ T : ℝ, T ≠ 0 ∧ psi α E T = psi α E 0) → ∃ ω, Commensurable E ω := by
  intro h
  obtain ⟨hret, hnot⟩ := exact_return_without_commensurable
  obtain ⟨t, ht, he⟩ := hret 1
  exact hnot (h _ _ ⟨t, (lt_of_lt_of_le one_pos ht).ne', he⟩)

example : ∃ T : ℝ, T ≠ 0 ∧ psi ![(1 : ℂ), 1] ![1, 2] T = psi ![(1 : ℂ), 1] ![1, 2] 0 :=
  (exact_return_iff_populated_commensurable _ _).mpr
    ⟨1, one_pos, fun k _ => by fin_cases k <;> [exact ⟨1, by simp⟩; exact ⟨2, by simp⟩]⟩

example : ¬ ∃ m : ℕ, 0 < m ∧ m ≤ (0 : ℕ) ^ 1 ∧
    ∃ p : Fin 1 → ℤ, ∀ k, |(m : ℝ) * (fun _ => (0 : ℝ)) k - p k| < 1 / ((0 : ℕ) : ℝ) := by
  rintro ⟨m, hm, hm0, -⟩
  simp at hm0
  omega

example (m : ℕ) (hm : 0 < m) (p : ℤ) : (m : ℝ) * Real.sqrt 2 - p ≠ 0 :=
  sub_ne_zero.mpr ((irrational_sqrt_two.natCast_mul hm.ne').ne_int p)

example (α : Fin D → ℂ) (E : Fin D → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, ‖psi α E t - psi α E 0‖ < ε :=
  ⟨0, by simpa using hε⟩

theorem tight_state_recurrence_upper_bound {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ₀ : PhysProof.ThirdParty.DeepMind.QuantumRecurrence.PureState d)
    {ε : ℝ} (hε : 0 < ε) :
    PhysProof.ThirdParty.DeepMind.QuantumRecurrence.recTime
        (fun t => PhysProof.ThirdParty.DeepMind.QuantumRecurrence.evolvePureState H hH t ψ₀)
        ψ₀ ε ≤
      PhysProof.ThirdParty.DeepMind.QuantumRecurrence.exitTime
        (fun t => PhysProof.ThirdParty.DeepMind.QuantumRecurrence.evolvePureState H hH t ψ₀)
        ψ₀ ε * (2 * Real.pi / ε + 1) ^ (d - 1) :=
  PhysProof.ThirdParty.DeepMind.QuantumRecurrence.state_recTime_le H hH ψ₀ hε

theorem tight_unitary_recurrence_upper_bound {d : ℕ}
    (lam : Fin d → ℝ) {k_min k_max : Fin d}
    (hgap : lam k_min < lam k_max) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) :
    PhysProof.ThirdParty.DeepMind.QuantumRecurrence.recTime
        (fun t => PhysProof.ThirdParty.DeepMind.QuantumRecurrence.diagonalChannelFlow lam t
          (PhysProof.ThirdParty.DeepMind.QuantumRecurrence.idQuantumChannel d))
        (PhysProof.ThirdParty.DeepMind.QuantumRecurrence.idQuantumChannel d) ε <
      (Real.pi * ε / (lam k_max - lam k_min)) * (4 * Real.pi / ε + 1) ^ (d - 1) :=
  PhysProof.ThirdParty.DeepMind.QuantumRecurrence.unitary_recTime_lt_of_eigenvalue_gap
    lam hgap hε hε2

theorem random_hamiltonian_exponential_recurrence_lower_bound {d : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {lam : Ω → Fin d → ℝ}
    (h : PhysProof.ThirdParty.DeepMind.QuantumRecurrence.IsUniformEigenvalues P lam)
    {ε : ℝ} (hε0 : 0 < ε) (hε_hi : ε < 1 / 300) :
    1 - (3 / 4 : ℝ) ^ d - 5 * Real.exp (-(d : ℝ) / 400) ≤
      P.real {ω : Ω |
        (1 / 300 * (1 / ε)) ^ (d - 2) <
          PhysProof.ThirdParty.DeepMind.QuantumRecurrence.recTime
            (fun t => PhysProof.ThirdParty.DeepMind.QuantumRecurrence.eigenEvolvePureState
              (lam ω) t (PhysProof.ThirdParty.DeepMind.QuantumRecurrence.uniformSuperpositionPureState hd))
            (PhysProof.ThirdParty.DeepMind.QuantumRecurrence.uniformSuperpositionPureState hd) ε ∧
        PhysProof.ThirdParty.DeepMind.QuantumRecurrence.exitTime
            (fun t => PhysProof.ThirdParty.DeepMind.QuantumRecurrence.eigenEvolvePureState
              (lam ω) t (PhysProof.ThirdParty.DeepMind.QuantumRecurrence.uniformSuperpositionPureState hd))
            (PhysProof.ThirdParty.DeepMind.QuantumRecurrence.uniformSuperpositionPureState hd) ε < 6 * ε ∧
        (1 / 6) *
          PhysProof.ThirdParty.DeepMind.QuantumRecurrence.exitTime
            (fun t => PhysProof.ThirdParty.DeepMind.QuantumRecurrence.eigenEvolvePureState
              (lam ω) t (PhysProof.ThirdParty.DeepMind.QuantumRecurrence.uniformSuperpositionPureState hd))
            (PhysProof.ThirdParty.DeepMind.QuantumRecurrence.uniformSuperpositionPureState hd) ε *
          (1 / 300 * (1 / ε)) ^ (d - 1) <
          PhysProof.ThirdParty.DeepMind.QuantumRecurrence.recTime
            (fun t => PhysProof.ThirdParty.DeepMind.QuantumRecurrence.eigenEvolvePureState
              (lam ω) t (PhysProof.ThirdParty.DeepMind.QuantumRecurrence.uniformSuperpositionPureState hd))
            (PhysProof.ThirdParty.DeepMind.QuantumRecurrence.uniformSuperpositionPureState hd) ε} :=
  PhysProof.ThirdParty.DeepMind.QuantumRecurrence.thm_lower_bound_random hd h hε0 hε_hi

end CyclicUniverse
end PhysProof

namespace PhysProof
assert_no_sorry CyclicUniverse.simultaneous_dirichlet
assert_no_sorry CyclicUniverse.simultaneous_dirichlet_scaled
assert_no_sorry CyclicUniverse.phase_recurrence_quantitative
assert_no_sorry CyclicUniverse.phase_recurrence
assert_no_sorry CyclicUniverse.norm_psi_sub_initial
assert_no_sorry CyclicUniverse.psi_recurrence_quantitative
assert_no_sorry CyclicUniverse.psi_recurrence_coord
assert_no_sorry CyclicUniverse.psi_recurrence
assert_no_sorry CyclicUniverse.psi_recurrence_frequently
assert_no_sorry CyclicUniverse.psi_recurrence_l2
assert_no_sorry CyclicUniverse.observable_recurrence
assert_no_sorry CyclicUniverse.continuous_pa_vec
assert_no_sorry CyclicUniverse.continuous_sqb_state
assert_no_sorry CyclicUniverse.pa_recurrence
assert_no_sorry CyclicUniverse.SQB_recurrence
assert_no_sorry CyclicUniverse.SQB_recurrence_frequently
assert_no_sorry CyclicUniverse.quantum_recurrence_simultaneous
assert_no_sorry CyclicUniverse.exact_recurrence_of_commensurable
assert_no_sorry CyclicUniverse.psi_return_of_populated_commensurable
assert_no_sorry CyclicUniverse.exact_recurrence_of_populated_commensurable
assert_no_sorry CyclicUniverse.exact_return_iff_populated_commensurable
assert_no_sorry CyclicUniverse.exact_return_without_commensurable
assert_no_sorry CyclicUniverse.ne_zero_of_irrational_ratio
assert_no_sorry CyclicUniverse.recurrence_without_period
assert_no_sorry CyclicUniverse.recurrence_distance_pos_of_irrational
assert_no_sorry CyclicUniverse.psi_recurrence_eps_zero_false
assert_pure_kernel CyclicUniverse.simultaneous_dirichlet
assert_pure_kernel CyclicUniverse.simultaneous_dirichlet_scaled
assert_pure_kernel CyclicUniverse.phase_recurrence_quantitative
assert_pure_kernel CyclicUniverse.phase_recurrence
assert_pure_kernel CyclicUniverse.norm_psi_sub_initial
assert_pure_kernel CyclicUniverse.psi_recurrence_quantitative
assert_pure_kernel CyclicUniverse.psi_recurrence_coord
assert_pure_kernel CyclicUniverse.psi_recurrence
assert_pure_kernel CyclicUniverse.psi_recurrence_frequently
assert_pure_kernel CyclicUniverse.psi_recurrence_l2
assert_pure_kernel CyclicUniverse.observable_recurrence
assert_pure_kernel CyclicUniverse.continuous_pa_vec
assert_pure_kernel CyclicUniverse.continuous_sqb_state
assert_pure_kernel CyclicUniverse.pa_recurrence
assert_pure_kernel CyclicUniverse.SQB_recurrence
assert_pure_kernel CyclicUniverse.SQB_recurrence_frequently
assert_pure_kernel CyclicUniverse.quantum_recurrence_simultaneous
assert_pure_kernel CyclicUniverse.exact_recurrence_of_commensurable
assert_pure_kernel CyclicUniverse.psi_return_of_populated_commensurable
assert_pure_kernel CyclicUniverse.exact_recurrence_of_populated_commensurable
assert_pure_kernel CyclicUniverse.exact_return_iff_populated_commensurable
assert_pure_kernel CyclicUniverse.exact_return_without_commensurable
assert_pure_kernel CyclicUniverse.ne_zero_of_irrational_ratio
assert_pure_kernel CyclicUniverse.recurrence_without_period
assert_pure_kernel CyclicUniverse.recurrence_distance_pos_of_irrational
assert_pure_kernel CyclicUniverse.psi_recurrence_eps_zero_false
assert_no_sorry CyclicUniverse.tight_state_recurrence_upper_bound
assert_no_sorry CyclicUniverse.tight_unitary_recurrence_upper_bound
assert_no_sorry CyclicUniverse.random_hamiltonian_exponential_recurrence_lower_bound
assert_pure_kernel CyclicUniverse.tight_state_recurrence_upper_bound
assert_pure_kernel CyclicUniverse.tight_unitary_recurrence_upper_bound
assert_pure_kernel CyclicUniverse.random_hamiltonian_exponential_recurrence_lower_bound
end PhysProof
