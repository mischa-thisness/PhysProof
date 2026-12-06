/- @dashboard
id: cyclic_universe_periodicity
label: Quantum Cyclic Universe — Exact Periodicity
domain: cosmology_gravity
phase: 10
difficulty: medium
blocks: cyclic_universe_entropy, cyclic_universe_bb_bound
blockedBy: cyclic_universe_spectrum
desc: The mathematical heart of Carroll-Diachenko-Dulani (2026) — a commensurable spectrum makes unitary evolution exactly periodic (psi α E (t+T)=psi α E t, T=2π/ω), AND the converse necessity (an irrational energy ratio between two populated modes forbids any period).
relevance: A finite-dimensional unitary evolution is recurrent but generically never returns exactly (its orbit is dense on a (D-1)-torus). The paper's single non-generic assumption — commensurable energies, all integer multiples of one fiducial scale ω — collapses the dense torus to a closed one-dimensional loop: every phase advances by an integer multiple of 2π over T_*=2π/ω, so the state returns exactly. This node proves BOTH directions honestly: psi_periodic (commensurable ⟹ exactly periodic, via Complex.exp_int_mul_two_pi_mul_I) and period_forces_rational_ratio / no_period_of_irrational (exact periodicity ⟹ rational energy ratios among populated modes). Commensurability is therefore necessary, not decorative.
diffRationale: Medium. The forward direction is a clean exp-of-integer-multiple-of-2πi argument; the necessity direction extracts integer winding numbers from exp_eq_one_iff and reconstructs a rational ratio, refuting Irrational. Zero axioms, zero sorrys.
ref: Carroll, Diachenko, Dulani, arXiv:2605.30405 (2026), §II eqs. (6)-(7)
url: https://arxiv.org/abs/2605.30405
links:
  - Carroll, Diachenko, Dulani 2026: Toward a Phenomenologically Acceptable Quantum Cyclic Universe | https://arxiv.org/abs/2605.30405 | paper
integrity: 100
findings: 0
contagion: 0
-/

/- NARRATIVE
This file formalizes when a quantum universe truly comes back to exactly where it started — the mathematical heart of Carroll, Diachenko, and Dulani's 2026 cyclic-cosmology paper (arXiv:2605.30405, §II, eqs. 6-7). A finite-dimensional unitary evolution always recurs arbitrarily close to its initial state, but generically never returns exactly, since its phases fill a torus densely; the paper's single non-generic assumption is that the energies are commensurable, all integer multiples of one fiducial scale ω, which collapses that dense torus to a closed loop with fundamental period T_* = 2π/ω. The module proves both halves of the resulting dichotomy. The forward direction, psi_periodic and its Function.Periodic repackaging psi_periodic', shows commensurability implies exact periodicity, resting on phase_one_iff (a real-valued repackaging of Complex.exp_eq_one_iff) so each per-mode phase factor e^{-iE_k T_*} equals one; psi_period_eq_initial specializes this to recover the initial state. The converse necessity, period_forces_rational_ratio and no_period_of_irrational, extracts integer winding numbers via phase_one_of_period and reconstructs a rational energy ratio between any two populated modes, so a single irrational ratio forbids any nonzero period. The empirical link is cosmological: exact recurrence of a quantum cyclic universe demands this commensurate-spectrum condition, not a decorative assumption. The formalization is complete and honest — zero sorrys, zero axioms, with assert_no_sorry guards on all seven theorems confirming both directions are genuinely closed.
-/

/- PLAIN
Picture several runners circling one track at different steady speeds, each like an energy mode whose phase is a position on the loop. They all cross the exact starting line together again only if their lap times are whole-number multiples of one shared beat, a property the file calls **Commensurable**. This module proves both sides of that fact for a quantum universe's evolving state: matched rhythms guarantee an exact return after one fundamental lap, and if even two runners' speeds sit in an irrational ratio, the whole group never lines up perfectly on the start line again.
confidence: 80
breaks: Runners-on-a-track captures the phases and the rational-vs-irrational lap ratio, but drops the complex amplitudes (only populated modes count) and the gap between arbitrarily-close recurrence and exact return.
<svg viewBox="0 0 80 80" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round"><circle cx="40" cy="42" r="24" stroke="var(--green)" stroke-width="2.4"/><circle cx="40" cy="42" r="1.6" fill="var(--text2)" stroke="var(--text2)"/><line x1="40" y1="9" x2="40" y2="16" stroke="var(--text2)"/><line x1="40" y1="42" x2="35" y2="19" stroke="var(--green)"/><line x1="40" y1="42" x2="45" y2="19" stroke="var(--green)"/><line x1="40" y1="42" x2="60" y2="54" stroke="var(--amber)"/><circle cx="35" cy="19" r="2.6" fill="var(--green)" stroke="var(--green)"/><circle cx="45" cy="19" r="2.6" fill="var(--green)" stroke="var(--green)"/><circle cx="60" cy="54" r="2.6" stroke="var(--amber)"/><path d="M 56 17 A 27 27 0 0 1 64 26" stroke="var(--text2)"/><polyline points="61 24 64 26 62 29" stroke="var(--text2)"/></svg>
-/
/-
Copyright (c) 2026 PhysProof contributors. All rights reserved.
Released under the Apache 2.0 license.

# The quantum cyclic universe: exact periodicity from a commensurable spectrum

The mathematical heart of **arXiv:2605.30405v1** (Carroll-Diachenko-Dulani 2026), §II.

A finite-dimensional unitary evolution is *recurrent* (it returns arbitrarily close to its
start) by the quantum recurrence theorem, but generically never returns *exactly*: its
orbit is dense on a `(D-1)`-torus of phases. Carroll-Diachenko-Dulani observe that one
non-generic assumption changes this completely. If the (shifted) energies are
**commensurable** — all integer multiples of one fiducial scale `ω` — then every phase
advances by an integer multiple of `2π` after the period `T_* = 2π/ω`, and the state
returns *exactly* to itself. The orbit collapses from a dense torus-fill to a closed
one-dimensional loop.

This file proves both halves of that dichotomy, honestly:

* `psi_periodic` / `psi_periodic'` — **commensurable ⟹ exactly periodic** (paper eqs. 6-7).
  The proof is `Complex.exp_int_mul_two_pi_mul_I`: the per-mode phase factor over one
  period is `e^{-i E_k T_*} = e^{-2π i p_k} = 1`.
* `period_forces_rational_ratio` / `no_period_of_irrational` — **the converse necessity**:
  if the evolution is exactly periodic and two modes are populated, their energy ratio is
  forced to be *rational*. So commensurability is not a decorative hypothesis; it is exactly
  the condition for exact periodicity. A single irrational energy ratio destroys it.

Charter Layer: Physics/Cosmology. No axiom, no sorry.

## References
* S. M. Carroll, N. Diachenko, S. Dulani, arXiv:2605.30405v1 [gr-qc] (2026), §II, eqs. (6)-(7).
-/

import PhysProof.Physics.Cosmology.CyclicUniverse.Spectrum
import PhysProof.ThirdParty.DeepMind.PaperLib.Dynamics.Torus.KroneckerContinuous
import PhysProof.ThirdParty.DeepMind.PaperLib.NumberTheory.Equidistribution.Multivariate
import PhysProof.Util.AssertPureKernel
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.Real.Irrational

-- The @dashboard block carries long prose (desc/relevance) by design.
set_option linter.style.longLine false

namespace PhysProof
namespace CyclicUniverse

open Complex Real

variable {D : ℕ}

/-! ## A phase is trivial exactly at integer multiples of `2π` -/

/-- `e^{iθ} = 1` (for real `θ`) iff `θ` is an integer multiple of `2π`. A thin real-valued
    repackaging of `Complex.exp_eq_one_iff`. -/
theorem phase_one_iff {θ : ℝ} :
    Complex.exp ((↑θ : ℂ) * Complex.I) = 1 ↔ ∃ n : ℤ, θ = (n : ℝ) * (2 * Real.pi) := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hI : (↑θ : ℂ) * Complex.I = (↑((n : ℝ) * (2 * Real.pi)) : ℂ) * Complex.I := by
      rw [hn]; push_cast; ring
    have := mul_right_cancel₀ Complex.I_ne_zero hI
    exact_mod_cast this
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [hn]; push_cast; ring⟩

/-! ## Commensurable ⟹ exactly periodic with fundamental period (paper eqs. 6-7) -/

/-- **Exact periodicity equation.** If the spectrum is commensurable with fiducial scale `ω`,
    the evolved state satisfies `psi α E (t + T_*) = psi α E t` for `T_* = 2π/ω`. -/
theorem psi_periodic_eq (α : Fin D → ℂ) {E : Fin D → ℝ} {ω : ℝ}
    (h : Commensurable E ω) (t : ℝ) :
    psi α E (t + period ω) = psi α E t := by
  obtain ⟨hω, hp⟩ := h
  funext k
  obtain ⟨p, hpk⟩ := hp k
  unfold psi
  congr 1
  -- The per-period phase factor is 1.
  have key : Complex.exp ((↑(-(E k) * period ω) : ℂ) * Complex.I) = 1 := by
    have hθ : -(E k) * period ω = ((-p : ℤ) : ℝ) * (2 * Real.pi) := by
      have hωne : ω ≠ 0 := hω.ne'
      rw [hpk]; unfold period; push_cast; field_simp
    rw [phase_one_iff]; exact ⟨-p, hθ⟩
  -- Split the exponent and absorb the trivial factor.
  have hsplit : (↑(-(E k) * (t + period ω)) : ℂ) * Complex.I
      = (↑(-(E k) * t) : ℂ) * Complex.I + (↑(-(E k) * period ω) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hsplit, Complex.exp_add, key, mul_one]

/-- If the evolution returns to its start at time `T` and mode `i` is populated, then the
    mode's phase has completed an integer number of turns: `e^{-i E_i T} = 1`. -/
theorem phase_one_of_period (α : Fin D → ℂ) (E : Fin D → ℝ) (i : Fin D)
    (hi : α i ≠ 0) {T : ℝ} (hper : psi α E T = psi α E 0) :
    Complex.exp ((↑(-(E i) * T) : ℂ) * Complex.I) = 1 := by
  have h := congrFun hper i
  rw [psi_zero] at h
  unfold psi at h
  have h2 : α i * Complex.exp ((↑(-(E i) * T) : ℂ) * Complex.I) = α i * 1 := by
    rw [mul_one]; exact h
  exact mul_left_cancel₀ hi h2

/-- Bézout linear combination for the gcd of `|f k|` over a finite set `s`. -/
private lemma exists_int_linear_comb_eq_finset_gcd {ι : Type*}
    (s : Finset ι) (f : ι → ℤ) :
    ∃ c : ι → ℤ, ∑ k ∈ s, c k * f k = ((s.gcd (fun k => (f k).natAbs) : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨fun _ => 0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨c, hc⟩ := ih
    set g : ℕ := s.gcd (fun k => (f k).natAbs)
    let c' : ι → ℤ :=
      fun k => if k = a then Int.gcdA (f a) (g : ℤ) else Int.gcdB (f a) (g : ℤ) * c k
    refine ⟨c', ?_⟩
    rw [Finset.sum_insert ha]
    have hca : c' a = Int.gcdA (f a) (g : ℤ) := by simp [c']
    have hcs : ∑ k ∈ s, c' k * f k = Int.gcdB (f a) (g : ℤ) * ∑ k ∈ s, c k * f k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hne : k ≠ a := fun h => ha (h ▸ hk)
      simp only [c', hne, ↓reduceIte]
      ring
    rw [hca, hcs, hc]
    have hbez : ((Int.gcd (f a) (g : ℤ) : ℕ) : ℤ) =
        f a * Int.gcdA (f a) (g : ℤ) + (g : ℤ) * Int.gcdB (f a) (g : ℤ) :=
      Int.gcd_eq_gcd_ab (f a) (g : ℤ)
    have hgcd : (insert a s).gcd (fun k => (f k).natAbs) = Int.gcd (f a) (g : ℤ) := by
      rw [Finset.gcd_insert]
      change Nat.gcd (f a).natAbs g = Int.gcd (f a) (g : ℤ)
      rw [Int.gcd_def, Int.natAbs_natCast]
    rw [hgcd, hbez]
    ring

/-- **Exact periodicity and fundamental period (`PP-0022`).** If the spectrum is commensurable
    with fiducial scale `ω`, then:
    1. `psi α E (t + T_*) = psi α E t` for all `t : ℝ`, where `T_* = 2π/ω`;
    2. `T_*` is the **least (fundamental) positive period** whenever the populated mode
       multipliers `p_k` (`E_k = p_k ω`, `α_k ≠ 0`) are globally coprime (no integer `d > 1`
       divides every populated `p_k`). (Paper eqs. 6-7.) -/
theorem psi_periodic (α : Fin D → ℂ) {E : Fin D → ℝ} {ω : ℝ}
    (h : Commensurable E ω) :
    (∀ t : ℝ, psi α E (t + period ω) = psi α E t) ∧
    ((∃ p : Fin D → ℤ, (∀ k, E k = (p k : ℝ) * ω) ∧
        (∀ d : ℕ, 1 < d → ∃ k, α k ≠ 0 ∧ ¬ (d : ℤ) ∣ p k)) →
      ∀ T : ℝ, 0 < T → T < period ω → psi α E T ≠ psi α E 0) := by
  refine ⟨psi_periodic_eq α h, ?_⟩
  rintro ⟨p, hp, hcoprime⟩ T hTpos hTlt hper
  have hω : 0 < ω := h.1
  have hP : 0 < period ω := period_pos hω
  have hm_exists : ∀ k : Fin D, α k ≠ 0 → ∃ m : ℤ, (p k : ℝ) * (T / period ω) = (m : ℝ) := by
    intro k hk
    obtain ⟨n, hn⟩ := phase_one_iff.mp (phase_one_of_period α E k hk hper)
    refine ⟨-n, ?_⟩
    have h2pi : 2 * Real.pi = ω * period ω := by
      unfold period; field_simp [hω.ne']
    have hEq : -((p k : ℝ) * ω) * T = (n : ℝ) * (ω * period ω) := by
      simpa [hp k, h2pi] using hn
    push_cast
    field_simp [hP.ne']
    have hmul : (p k : ℝ) * T * ω = -(period ω * (n : ℝ)) * ω := by linarith
    exact mul_right_cancel₀ hω.ne' hmul
  classical
  let S : Finset (Fin D) := Finset.univ.filter (fun k => α k ≠ 0)
  let g : ℕ := S.gcd (fun k => (p k).natAbs)
  have hg_ne_zero : g ≠ 0 := by
    intro hg0
    obtain ⟨k, hkα, hndvd⟩ := hcoprime 2 (by norm_num)
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkα⟩
    have hpk0 : (p k).natAbs = 0 := (Finset.gcd_eq_zero_iff.mp hg0) k hkS
    have hpk : p k = 0 := Int.natAbs_eq_zero.mp hpk0
    exact hndvd (by rw [hpk]; exact dvd_zero _)
  have hg_le_one : g ≤ 1 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨k, hkα, hndvd⟩ := hcoprime g hgt
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkα⟩
    have hdvdNat : g ∣ (p k).natAbs := Finset.gcd_dvd hkS
    exact hndvd (Int.ofNat_dvd_left.mpr hdvdNat)
  have hg_eq_one : g = 1 := by omega
  obtain ⟨c, hc⟩ := exists_int_linear_comb_eq_finset_gcd S p
  have hc1 : ∑ k ∈ S, c k * p k = 1 := by
    rw [hc]
    change (g : ℤ) = 1
    exact_mod_cast hg_eq_one
  let m : Fin D → ℤ := fun k =>
    if hk : α k ≠ 0 then Classical.choose (hm_exists k hk) else 0
  have hm_spec : ∀ k ∈ S, (p k : ℝ) * (T / period ω) = (m k : ℝ) := by
    intro k hkS
    have hkα : α k ≠ 0 := (Finset.mem_filter.mp hkS).2
    have hmk : m k = Classical.choose (hm_exists k hkα) := by simp [m, hkα]
    rw [hmk]
    exact Classical.choose_spec (hm_exists k hkα)
  let N : ℤ := ∑ k ∈ S, c k * m k
  have hN : (N : ℝ) = T / period ω := by
    calc (N : ℝ)
        = ∑ k ∈ S, (c k : ℝ) * (m k : ℝ) := by simp [N]
      _ = ∑ k ∈ S, (c k : ℝ) * ((p k : ℝ) * (T / period ω)) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [hm_spec k hk]
      _ = (∑ k ∈ S, (c k : ℝ) * (p k : ℝ)) * (T / period ω) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = ((∑ k ∈ S, c k * p k : ℤ) : ℝ) * (T / period ω) := by push_cast; rfl
      _ = T / period ω := by rw [hc1]; simp
  have h0lt : (0 : ℝ) < (N : ℝ) := by rw [hN]; exact div_pos hTpos hP
  have hlt1 : (N : ℝ) < (1 : ℝ) := by rw [hN]; exact (div_lt_one hP).mpr hTlt
  have hN0 : (0 : ℤ) < N := by exact_mod_cast h0lt
  have hN1 : N < (1 : ℤ) := by exact_mod_cast hlt1
  omega

/-- **Exact periodicity, packaged as `Function.Periodic`.** The evolution `t ↦ psi α E t`
    has period `T_* = 2π/ω`. -/
theorem psi_periodic' (α : Fin D → ℂ) {E : Fin D → ℝ} {ω : ℝ}
    (h : Commensurable E ω) :
    Function.Periodic (psi α E) (period ω) :=
  fun t => psi_periodic_eq α h t

/-- The state returns to its initial condition after the period: `psi α E T_* = α`. -/
theorem psi_period_eq_initial (α : Fin D → ℂ) {E : Fin D → ℝ} {ω : ℝ}
    (h : Commensurable E ω) :
    psi α E (period ω) = α := by
  have := psi_periodic_eq α h 0
  rwa [zero_add, psi_zero] at this

/-! ## Necessity: exact periodicity forces commensurate energy ratios -/

/-- **Necessity of commensurability.** If the evolution is exactly periodic with a nonzero
    period `T`, and two modes `j, k` are populated (`α_j, α_k ≠ 0`) with `E_j ≠ 0`, then the
    energy ratio `E_k / E_j` is *rational*. Exact periodicity is impossible with irrational
    energy ratios among populated modes. -/
theorem period_forces_rational_ratio (α : Fin D → ℂ) (E : Fin D → ℝ) (j k : Fin D)
    (hj : α j ≠ 0) (hk : α k ≠ 0) (hEj : E j ≠ 0) {T : ℝ} (hT : T ≠ 0)
    (hper : psi α E T = psi α E 0) :
    ∃ q : ℚ, E k / E j = (q : ℝ) := by
  have hjp := phase_one_of_period α E j hj hper
  have hkp := phase_one_of_period α E k hk hper
  rw [phase_one_iff] at hjp hkp
  obtain ⟨m, hm⟩ := hjp
  obtain ⟨n, hn⟩ := hkp
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  -- Cross relation E_k · m = E_j · n.
  have hcross : E k * (m : ℝ) = E j * (n : ℝ) := by
    have e : E k * (m : ℝ) * (2 * Real.pi) = E j * (n : ℝ) * (2 * Real.pi) := by
      calc E k * (m : ℝ) * (2 * Real.pi)
          = E k * ((m : ℝ) * (2 * Real.pi)) := by ring
        _ = E k * (-(E j) * T) := by rw [← hm]
        _ = E j * (-(E k) * T) := by ring
        _ = E j * ((n : ℝ) * (2 * Real.pi)) := by rw [← hn]
        _ = E j * (n : ℝ) * (2 * Real.pi) := by ring
    exact mul_right_cancel₀ h2pi.ne' e
  -- m ≠ 0, since -(E_j)·T ≠ 0.
  have hm0 : (m : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hm
    exact (mul_ne_zero (neg_ne_zero.mpr hEj) hT) hm
  refine ⟨(n : ℚ) / (m : ℚ), ?_⟩
  push_cast
  rw [div_eq_div_iff hEj hm0, hcross]; ring

/-- Elementary Dirichlet pigeonhole helper for coordinatewise approximate recurrence in
    `Periodicity.lean` (avoids any import cycle with `QuantumRecurrence.lean`). -/
private lemma psi_recurrence_coord_aux (α : Fin D → ℂ) (E : Fin D → ℝ)
    {ε : ℝ} (hε : 0 < ε) (T₀ : ℝ) :
    ∃ t ≥ T₀, ∀ i, ‖psi α E t i - α i‖ < ε := by
  have hA : 0 < ‖α‖ + 1 := by positivity
  set δ : ℝ := ε / (‖α‖ + 1)
  have hδ : 0 < δ := div_pos hε hA
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * Real.pi / δ)
  have hMR : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hM0 : 0 < M := by exact_mod_cast hMR
  have h2pi_lt : 2 * Real.pi / M < δ := by
    rw [div_lt_iff₀ hMR]
    rw [div_lt_iff₀ hδ] at hM
    linarith
  set K : ℝ := max T₀ 1
  let θ : Fin D → ℝ := fun i => -(E i) * K / (2 * Real.pi)
  let f : ℕ → Fin D → ℤ := fun j i => ⌊Int.fract ((j : ℝ) * θ i) * M⌋
  let S : Finset ℕ := Finset.range (M ^ D + 1)
  let B : Finset (Fin D → ℤ) := Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) M
  have hcard : B.card < S.card := by
    simp [S, B, Fintype.card_piFinset, Int.card_Ico]
  have hmaps : Set.MapsTo f S B := by
    intro j _
    simp only [B, f, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Ico]
    intro i
    exact ⟨Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg _) hMR.le), by
      rw [Int.floor_lt]; push_cast; exact mul_lt_of_lt_one_left hMR (Int.fract_lt_one _)⟩
  have hdir : ∃ m : ℕ, 0 < m ∧ ∃ p : Fin D → ℤ, ∀ i, |(m : ℝ) * θ i - p i| < 1 / M := by
    have key : ∀ x y : ℕ, x < y → f x = f y →
        ∃ m : ℕ, 0 < m ∧ ∃ p : Fin D → ℤ, ∀ i, |(m : ℝ) * θ i - p i| < 1 / M := by
      intro x y hxy hf
      refine ⟨y - x, Nat.sub_pos_of_lt hxy, fun i => ⌊(y : ℝ) * θ i⌋ - ⌊(x : ℝ) * θ i⌋, fun i => ?_⟩
      have hfk : ⌊Int.fract ((y : ℝ) * θ i) * M⌋ = ⌊Int.fract ((x : ℝ) * θ i) * M⌋ :=
        (congrFun hf i).symm
      have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hfk
      have hid : ((y - x : ℕ) : ℝ) * θ i - ((⌊(y : ℝ) * θ i⌋ - ⌊(x : ℝ) * θ i⌋ : ℤ) : ℝ)
          = Int.fract ((y : ℝ) * θ i) - Int.fract ((x : ℝ) * θ i) := by
        rw [Nat.cast_sub hxy.le]; push_cast; simp only [Int.fract]; ring
      rw [hid, lt_div_iff₀ hMR]
      calc |Int.fract ((y : ℝ) * θ i) - Int.fract ((x : ℝ) * θ i)| * M
          = |Int.fract ((y : ℝ) * θ i) * M - Int.fract ((x : ℝ) * θ i) * M| := by
              rw [← sub_mul, abs_mul, abs_of_pos hMR]
        _ < 1 := h1
    obtain ⟨x, _, y, _, hne, hfxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
    rcases lt_or_gt_of_ne hne with h | h
    · exact key x y h hfxy
    · exact key y x h hfxy.symm
  obtain ⟨m, hm0, p, hp⟩ := hdir
  refine ⟨(m : ℝ) * K, ?_, fun i => ?_⟩
  · have hK0 : (0 : ℝ) ≤ K := le_trans zero_le_one (le_max_right _ _)
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    calc T₀ ≤ K := le_max_left _ _
      _ = 1 * K := (one_mul _).symm
      _ ≤ (m : ℝ) * K := by gcongr
  · have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hphase : -(E i) * ((m : ℝ) * K)
        = (p i : ℝ) * (2 * Real.pi) + 2 * Real.pi * ((m : ℝ) * θ i - p i) := by
      dsimp [θ]; field_simp; ring
    have hexp : Complex.exp ((↑(-(E i) * ((m : ℝ) * K)) : ℂ) * Complex.I)
        = Complex.exp (Complex.I * ↑(2 * Real.pi * ((m : ℝ) * θ i - p i))) := by
      rw [hphase]
      push_cast
      rw [show (((p i : ℂ) * (2 * π) + 2 * π * ((m : ℂ) * (θ i : ℂ) - p i)) * I)
          = (p i : ℂ) * (2 * π * I) + I * (2 * π * ((m : ℂ) * (θ i : ℂ) - p i)) by ring]
      rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    have hph : ‖Complex.exp ((↑(-(E i) * ((m : ℝ) * K)) : ℂ) * Complex.I) - 1‖ < δ := by
      rw [hexp]
      calc ‖Complex.exp (Complex.I * ↑(2 * Real.pi * ((m : ℝ) * θ i - p i))) - 1‖
          ≤ ‖2 * Real.pi * ((m : ℝ) * θ i - p i)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
        _ = 2 * Real.pi * |(m : ℝ) * θ i - p i| := by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos h2pi]
        _ < 2 * Real.pi * (1 / M) := by gcongr; exact hp i
        _ = 2 * Real.pi / M := by ring
        _ < δ := h2pi_lt
    have hcoord : ‖psi α E ((m : ℝ) * K) i - α i‖ =
        ‖α i‖ * ‖Complex.exp ((↑(-(E i) * ((m : ℝ) * K)) : ℂ) * Complex.I) - 1‖ := by
      unfold psi; rw [← norm_mul, mul_sub, mul_one]
    rw [hcoord]
    calc ‖α i‖ * ‖Complex.exp ((↑(-(E i) * ((m : ℝ) * K)) : ℂ) * Complex.I) - 1‖
        ≤ ‖α‖ * ‖Complex.exp ((↑(-(E i) * ((m : ℝ) * K)) : ℂ) * Complex.I) - 1‖ :=
          mul_le_mul_of_nonneg_right (norm_le_pi_norm α i) (norm_nonneg _)
      _ ≤ ‖α‖ * δ := mul_le_mul_of_nonneg_left hph.le (norm_nonneg _)
      _ < (‖α‖ + 1) * δ := by nlinarith
      _ = ε := mul_div_cancel₀ ε hA.ne'

/-- **Irrational-ratio dichotomy (`PP-0023`).** If two populated modes `j, k` (`α_j, α_k ≠ 0`,
    `E_j ≠ 0`) have an irrational energy ratio `E_k / E_j`, then:
    1. **No exact return:** `psi α E T ≠ psi α E 0` for every `T ≠ 0`;
    2. **Phase-torus density (Kronecker):** the forward-time two-mode phase flow
       `t ↦ (-(E_j) t / 2π, -(E_k) t / 2π) mod ℤ²` has dense range in `UnitAddTorus (Fin 2)`;
    3. **Arbitrarily late approximate recurrence:** for every `ε > 0` and `T₀ : ℝ`, there exists
       `t ≥ T₀` with `‖psi α E t i - α i‖ < ε` for every mode `i`;
    4. **Genericity (measure-zero commensurability):** the set of commensurable spectra in
       `Fin D → ℝ` has Lebesgue measure zero. -/
theorem no_period_of_irrational (α : Fin D → ℂ) (E : Fin D → ℝ) (j k : Fin D)
    (hj : α j ≠ 0) (hk : α k ≠ 0) (hEj : E j ≠ 0)
    (hirr : Irrational (E k / E j)) :
    (∀ T : ℝ, T ≠ 0 → psi α E T ≠ psi α E 0) ∧
    DenseRange (fun t : Set.Ioi (0 : ℝ) =>
      UnitAddTorus.torusMk ((t : ℝ) • ![-(E j) / (2 * Real.pi), -(E k) / (2 * Real.pi)])) ∧
    (∀ ε > 0, ∀ T₀ : ℝ, ∃ t ≥ T₀, ∀ i, ‖psi α E t i - α i‖ < ε) ∧
    (MeasureTheory.volume {E' : Fin D → ℝ | ∃ ω' : ℝ, Commensurable E' ω'} = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T hT hper
    obtain ⟨q, hq⟩ := period_forces_rational_ratio α E j k hj hk hEj hT hper
    exact hirr ⟨q, hq.symm⟩
  · have hs_li :
        LinearIndependent ℚ (![-(E j) / (2 * Real.pi), -(E k) / (2 * Real.pi)] : Fin 2 → ℝ) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def] at hc
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hlin : (c 0 : ℝ) * E j + (c 1 : ℝ) * E k = 0 := by
        have hmul := congrArg (fun x => -(2 * Real.pi) * x) hc
        simp only [mul_zero] at hmul
        have hrew : -(2 * Real.pi) * ((c 0 : ℝ) * (-(E j) / (2 * Real.pi)) +
            (c 1 : ℝ) * (-(E k) / (2 * Real.pi))) = (c 0 : ℝ) * E j + (c 1 : ℝ) * E k := by
          field_simp [h2pi]
          ring
        linarith
      have hc1 : c 1 = 0 := by
        by_contra hc1ne
        have hc1R : (c 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc1ne
        have hrat : ((-(c 0 / c 1) : ℚ) : ℝ) = E k / E j := by
          push_cast
          rw [eq_div_iff hEj]
          field_simp [hc1R]
          linarith
        exact hirr ⟨-(c 0 / c 1), hrat⟩
      have hc0 : c 0 = 0 := by
        rw [hc1, Rat.cast_zero, zero_mul, add_zero] at hlin
        have hc0R : (c 0 : ℝ) = 0 := (mul_eq_zero.mp hlin).resolve_right hEj
        exact Rat.cast_eq_zero.mp hc0R
      intro i
      fin_cases i
      · exact hc0
      · exact hc1
    exact UnitAddTorus.denseRange_pos_smul_torusMk hs_li
  · intro ε hε T₀
    exact psi_recurrence_coord_aux α E hε T₀
  · have hjk : j ≠ k := by
      intro hEq
      subst hEq
      have h1 : ((1 : ℚ) : ℝ) = E j / E j := by
        rw [Rat.cast_one, div_self hEj]
      exact hirr ⟨1, h1⟩
    let V0 : Submodule ℝ (Fin D → ℝ) :=
      LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin D => ℝ) j)
    have hV0_ne : V0 ≠ ⊤ := by
      intro htop
      have hmem : (Pi.single j (1 : ℝ) : Fin D → ℝ) ∈ V0 := by rw [htop]; trivial
      have h0 : (Pi.single j (1 : ℝ) : Fin D → ℝ) j = 0 := hmem
      simp at h0
    let Vq : ℚ → Submodule ℝ (Fin D → ℝ) := fun q =>
      LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin D => ℝ) k -
        (q : ℝ) • LinearMap.proj (R := ℝ) (φ := fun _ : Fin D => ℝ) j)
    have hVq_ne : ∀ q : ℚ, Vq q ≠ ⊤ := by
      intro q htop
      have hmem : (Pi.single k (1 : ℝ) : Fin D → ℝ) ∈ Vq q := by rw [htop]; trivial
      have h0 : (Pi.single k (1 : ℝ) : Fin D → ℝ) k -
          (q : ℝ) * (Pi.single k (1 : ℝ) : Fin D → ℝ) j = 0 := by
        simpa [Vq, LinearMap.mem_ker] using hmem
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hjk] at h0
      norm_num at h0
    have hsub : {E' : Fin D → ℝ | ∃ ω' : ℝ, Commensurable E' ω'} ⊆
        (V0 : Set (Fin D → ℝ)) ∪ ⋃ q : ℚ, (Vq q : Set (Fin D → ℝ)) := by
      rintro E' ⟨ω', _, hp'⟩
      obtain ⟨pj, hpj⟩ := hp' j
      obtain ⟨pk, hpk⟩ := hp' k
      by_cases hpj0 : pj = 0
      · left
        change E' j = 0
        rw [hpj, hpj0, Int.cast_zero, zero_mul]
      · right
        refine Set.mem_iUnion.mpr ⟨(pk : ℚ) / (pj : ℚ), ?_⟩
        change E' k - (((pk : ℚ) / (pj : ℚ) : ℚ) : ℝ) * E' j = 0
        rw [hpj, hpk]
        have hpjR : (pj : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hpj0
        push_cast
        field_simp [hpjR]
        ring
    refine MeasureTheory.measure_mono_null hsub ?_
    refine MeasureTheory.measure_union_null ?_ ?_
    · exact MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume V0 hV0_ne
    · exact MeasureTheory.measure_iUnion_null fun q =>
        MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume (Vq q) (hVq_ne q)

/-! ## Type checks -/

#check @psi_periodic_eq
#check @psi_periodic
#check @psi_periodic'
#check @period_forces_rational_ratio
#check @no_period_of_irrational

end CyclicUniverse
end PhysProof

-- ============================================================
-- Sorry/axiom regression guards (s611 + Track D): both halves of the periodicity dichotomy are clean.
namespace PhysProof
assert_no_sorry CyclicUniverse.phase_one_iff
assert_no_sorry CyclicUniverse.psi_periodic_eq
assert_no_sorry CyclicUniverse.psi_periodic
assert_no_sorry CyclicUniverse.psi_periodic'
assert_no_sorry CyclicUniverse.psi_period_eq_initial
assert_no_sorry CyclicUniverse.phase_one_of_period
assert_no_sorry CyclicUniverse.period_forces_rational_ratio
assert_no_sorry CyclicUniverse.no_period_of_irrational
assert_pure_kernel CyclicUniverse.psi_periodic
assert_pure_kernel CyclicUniverse.no_period_of_irrational
end PhysProof
-- ============================================================
