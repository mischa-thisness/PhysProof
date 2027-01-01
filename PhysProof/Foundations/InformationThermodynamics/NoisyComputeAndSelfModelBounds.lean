import PhysProof.Foundations.InformationTheory.CompassionateDecision
import PhysProof.Foundations.Metatheory.StatementCoupling

/-! Noisy Markov Horizon and Finite-Set Recovery Bounds — Dobrushin contraction compute-horizon bounds and finite-set counting/pigeonhole exact-recovery error bounds, not a theory of consciousness or AI self-models. -/

set_option linter.style.longLine false

namespace PhysProof.InformationThermodynamics

open scoped BigOperators
open PhysProof.InformationTheory PhysProof.CompassionateDecision

noncomputable def markovStep {S : Type*} [Fintype S]
    (K : S → FinDist S) (μ : FinDist S) : FinDist S where
  prob := fun y => ∑ x : S, μ.prob x * (K x).prob y
  nonneg := fun y => Finset.sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) ((K x).nonneg y)
  sum_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (K _).sum_one, mul_one]
    exact μ.sum_one

noncomputable def markovIter {S : Type*} [Fintype S]
    (K : S → FinDist S) (t : ℕ) (μ : FinDist S) : FinDist S :=
  (markovStep K)^[t] μ

noncomputable def markovStateDist {S : Type*} [Fintype S] [DecidableEq S]
    (K : S → FinDist S) (t : ℕ) (x : S) : FinDist S :=
  markovIter K t (dirac x)

noncomputable def dobrushinCoeff {S : Type*} [Fintype S] [Nonempty S]
    (K : S → FinDist S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : S × S => totalVariation (K p.1) (K p.2)

noncomputable def eventProb {S : Type*} [Fintype S]
    (μ : FinDist S) (E : S → Bool) : ℝ :=
  ∑ s : S, if E s = true then μ.prob s else 0

noncomputable def distinguishError {S : Type*} [Fintype S]
    (μ ν : FinDist S) (readout : S → Bool) : ℝ :=
  (eventProb μ (fun s => !readout s) + eventProb ν readout) / 2

noncomputable def bscKernel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Bool → FinDist Bool :=
  fun x =>
    { prob := fun y => if y = x then 1 - p else p
      nonneg := fun y => by split_ifs <;> linarith
      sum_one := by cases x <;> simp [Fintype.sum_bool] <;> ring }

noncomputable def identityKernel {S : Type*} [Fintype S] [DecidableEq S] : S → FinDist S :=
  fun x => dirac x

private lemma totalVariation_nonneg {S : Type*} [Fintype S] (μ ν : FinDist S) :
    0 ≤ totalVariation μ ν := by
  unfold totalVariation
  exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

private lemma totalVariation_le_one {S : Type*} [Fintype S] (μ ν : FinDist S) :
    totalVariation μ ν ≤ 1 := by
  unfold totalVariation
  have hsum : ∑ s : S, |μ.prob s - ν.prob s| ≤ 2 := by
    calc
      ∑ s : S, |μ.prob s - ν.prob s|
          ≤ ∑ s : S, (μ.prob s + ν.prob s) := by
        refine Finset.sum_le_sum fun s _ => ?_
        have h1 := μ.nonneg s
        have h2 := ν.nonneg s
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      _ = (∑ s : S, μ.prob s) + (∑ s : S, ν.prob s) := Finset.sum_add_distrib
      _ = 2 := by rw [μ.sum_one, ν.sum_one]; norm_num
  linarith

private lemma totalVariation_le_dobrushinCoeff {S : Type*} [Fintype S] [Nonempty S]
    (K : S → FinDist S) (x y : S) :
    totalVariation (K x) (K y) ≤ dobrushinCoeff K :=
  Finset.le_sup' (f := fun p : S × S => totalVariation (K p.1) (K p.2)) (Finset.mem_univ (x, y))

private lemma dobrushinCoeff_nonneg {S : Type*} [Fintype S] [Nonempty S]
    (K : S → FinDist S) : 0 ≤ dobrushinCoeff K := by
  obtain ⟨x₀⟩ := ‹Nonempty S›
  exact (totalVariation_nonneg (K x₀) (K x₀)).trans (totalVariation_le_dobrushinCoeff K x₀ x₀)

private lemma markovStateDist_succ {S : Type*} [Fintype S] [DecidableEq S]
    (K : S → FinDist S) (t : ℕ) (x : S) :
    markovStateDist K (t + 1) x = markovStep K (markovStateDist K t x) := by
  simp only [markovStateDist, markovIter, Function.iterate_succ_apply']

private lemma eventProb_compl_add {S : Type*} [Fintype S]
    (μ : FinDist S) (E : S → Bool) :
    eventProb μ (fun s => !E s) + eventProb μ E = 1 := by
  unfold eventProb
  rw [← Finset.sum_add_distrib]
  have h : ∀ s : S, (if (!E s) = true then μ.prob s else 0) +
      (if E s = true then μ.prob s else 0) = μ.prob s := by
    intro s
    cases E s <;> simp
  rw [Finset.sum_congr rfl fun s _ => h s, μ.sum_one]

private lemma distinguishError_ge_totalVariation {S : Type*} [Fintype S]
    (μ ν : FinDist S) (readout : S → Bool) :
    (1 - totalVariation μ ν) / 2 ≤ distinguishError μ ν readout := by
  have hcompl := eventProb_compl_add μ readout
  have htv := expectation_sub_le_totalVariation μ ν
    (fun s => if readout s = true then (1 : ℝ) else 0) 1
    (fun s => by split_ifs <;> norm_num)
  have hexp : ∀ d : FinDist S,
      expectation d (fun s => if readout s = true then (1 : ℝ) else 0) =
        eventProb d readout := by
    intro d
    unfold expectation eventProb
    refine Finset.sum_congr rfl fun s _ => by by_cases hr : readout s = true <;> simp [hr]
  rw [hexp μ, hexp ν, one_mul] at htv
  have hle : eventProb μ readout - eventProb ν readout ≤ totalVariation μ ν :=
    (le_abs_self _).trans htv
  unfold distinguishError
  linarith

private lemma markovStep_identityKernel {S : Type*} [Fintype S] [DecidableEq S]
    (μ : FinDist S) :
    markovStep (identityKernel (S := S)) μ = μ := by
  apply FinDist.ext
  intro y
  change (∑ x : S, μ.prob x * (if y = x then (1 : ℝ) else 0)) = μ.prob y
  simp

private lemma markovStateDist_identityKernel {S : Type*} [Fintype S] [DecidableEq S]
    (t : ℕ) (x : S) :
    markovStateDist (identityKernel (S := S)) t x = dirac x := by
  induction t with
  | zero => rfl
  | succ n ih =>
    rw [markovStateDist_succ, ih, markovStep_identityKernel]

theorem markovStep_totalVariation_le_dobrushin {S : Type*} [Fintype S] [Nonempty S]
    (K : S → FinDist S) (μ ν : FinDist S) :
    totalVariation (markovStep K μ) (markovStep K ν) ≤
      dobrushinCoeff K * totalVariation μ ν := by
  let a : S → ℝ := fun x => max (μ.prob x - ν.prob x) 0
  let b : S → ℝ := fun x => max (ν.prob x - μ.prob x) 0
  have ha_nonneg : ∀ x : S, 0 ≤ a x := fun x => le_max_right _ _
  have hb_nonneg : ∀ x : S, 0 ≤ b x := fun x => le_max_right _ _
  have hab_sub : ∀ x : S, a x - b x = μ.prob x - ν.prob x := by
    intro x
    dsimp only [a, b]
    rcases le_total (μ.prob x) (ν.prob x) with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have hab_add : ∀ x : S, a x + b x = |μ.prob x - ν.prob x| := by
    intro x
    dsimp only [a, b]
    rcases le_total (μ.prob x) (ν.prob x) with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring
  have hdiff_zero : ∑ x : S, (a x - b x) = 0 := by
    calc
      ∑ x : S, (a x - b x) = ∑ x : S, (μ.prob x - ν.prob x) :=
        Finset.sum_congr rfl fun x _ => hab_sub x
      _ = (∑ x : S, μ.prob x) - (∑ x : S, ν.prob x) := by rw [Finset.sum_sub_distrib]
      _ = 0 := by rw [μ.sum_one, ν.sum_one, sub_self]
  have hsum_eq : ∑ x : S, a x = ∑ x : S, b x := by
    rw [Finset.sum_sub_distrib] at hdiff_zero
    linarith
  have hsum_add : (∑ x : S, a x) + (∑ x : S, b x) = 2 * totalVariation μ ν := by
    rw [← Finset.sum_add_distrib]
    have hcongr : ∑ x : S, (a x + b x) = ∑ x : S, |μ.prob x - ν.prob x| :=
      Finset.sum_congr rfl fun x _ => hab_add x
    rw [hcongr]
    unfold totalVariation
    ring
  have hsum_a : ∑ x : S, a x = totalVariation μ ν := by linarith
  have hsum_b : ∑ x : S, b x = totalVariation μ ν := by linarith
  set Z : ℝ := totalVariation μ ν
  have hZnn : 0 ≤ Z := totalVariation_nonneg μ ν
  rcases eq_or_lt_of_le hZnn with hZ0 | hZpos
  · have hsum0 : ∑ x : S, |μ.prob x - ν.prob x| = 0 := by
      have hZ0' : totalVariation μ ν = 0 := hZ0.symm
      unfold totalVariation at hZ0'
      linarith
    have hprob : ∀ x : S, μ.prob x = ν.prob x := fun x =>
      sub_eq_zero.mp (abs_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).mp hsum0 x (Finset.mem_univ x)))
    have hstep : markovStep K μ = markovStep K ν := by
      apply FinDist.ext
      intro y
      change (∑ x : S, μ.prob x * (K x).prob y) = ∑ x : S, ν.prob x * (K x).prob y
      exact Finset.sum_congr rfl fun x _ => by rw [hprob x]
    rw [hstep, ← hZ0, mul_zero]
    unfold totalVariation
    simp
  · have hpoint : ∀ y : S,
        Z * ((markovStep K μ).prob y - (markovStep K ν).prob y) =
          ∑ x : S, ∑ x' : S, a x * b x' * ((K x).prob y - (K x').prob y) := by
      intro y
      have h1 : ∑ x : S, ∑ x' : S, a x * b x' * ((K x).prob y - (K x').prob y) =
          (∑ x : S, a x * (K x).prob y) * (∑ x' : S, b x') -
          (∑ x : S, a x) * (∑ x' : S, b x' * (K x').prob y) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x' _ => by ring
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x' _ => by ring
      rw [h1, hsum_a, hsum_b]
      have h2 : (markovStep K μ).prob y - (markovStep K ν).prob y =
          (∑ x : S, a x * (K x).prob y) - (∑ x : S, b x * (K x).prob y) := by
        change (∑ x : S, μ.prob x * (K x).prob y) - (∑ x : S, ν.prob x * (K x).prob y) = _
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← sub_mul, ← sub_mul, hab_sub x]
      rw [h2]
      ring
    have hbound : Z * ∑ y : S, |(markovStep K μ).prob y - (markovStep K ν).prob y| ≤
        2 * dobrushinCoeff K * (Z * Z) := by
      calc
        Z * ∑ y : S, |(markovStep K μ).prob y - (markovStep K ν).prob y|
            = ∑ y : S, |Z * ((markovStep K μ).prob y - (markovStep K ν).prob y)| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [abs_mul, abs_of_pos hZpos]
        _ = ∑ y : S, |∑ x : S, ∑ x' : S, a x * b x' * ((K x).prob y - (K x').prob y)| := by
          refine Finset.sum_congr rfl fun y _ => by rw [hpoint y]
        _ ≤ ∑ y : S, ∑ x : S, ∑ x' : S, a x * b x' * |(K x).prob y - (K x').prob y| := by
          refine Finset.sum_le_sum fun y _ => ?_
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine Finset.sum_le_sum fun x _ => ?_
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine Finset.sum_le_sum fun x' _ => ?_
          rw [abs_mul, abs_of_nonneg (mul_nonneg (ha_nonneg x) (hb_nonneg x'))]
        _ = ∑ x : S, ∑ x' : S, a x * b x' * ∑ y : S, |(K x).prob y - (K x').prob y| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [Finset.mul_sum]
        _ ≤ ∑ x : S, ∑ x' : S, a x * b x' * (2 * dobrushinCoeff K) := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (ha_nonneg x) (hb_nonneg x'))
          have hle := totalVariation_le_dobrushinCoeff K x x'
          unfold totalVariation at hle
          linarith
        _ = 2 * dobrushinCoeff K * (Z * Z) := by
          have hfac : ∑ x : S, ∑ x' : S, a x * b x' * (2 * dobrushinCoeff K) =
              2 * dobrushinCoeff K * ((∑ x : S, a x) * (∑ x' : S, b x')) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x' _ => by ring
          rw [hfac, hsum_a, hsum_b]
    have hmul : Z * totalVariation (markovStep K μ) (markovStep K ν) ≤
        Z * (dobrushinCoeff K * Z) := by
      unfold totalVariation
      linarith
    exact le_of_mul_le_mul_left hmul hZpos

theorem noisy_markov_tv_and_readout_bounds {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (K : S → FinDist S) (γ : ℝ) (hdob : dobrushinCoeff K ≤ 1 - γ)
    (x y : S) (t : ℕ) :
    totalVariation (markovStateDist K t x) (markovStateDist K t y) ≤ (1 - γ) ^ t ∧
    ∀ readout : S → Bool,
      (1 - (1 - γ) ^ t) / 2 ≤
        distinguishError (markovStateDist K t x) (markovStateDist K t y) readout := by
  have h1γ : 0 ≤ 1 - γ := (dobrushinCoeff_nonneg K).trans hdob
  have htv : totalVariation (markovStateDist K t x) (markovStateDist K t y) ≤ (1 - γ) ^ t := by
    induction t with
    | zero =>
      simpa [markovStateDist, markovIter] using totalVariation_le_one (dirac x) (dirac y)
    | succ n ih =>
      rw [markovStateDist_succ, markovStateDist_succ, pow_succ']
      calc
        totalVariation (markovStep K (markovStateDist K n x))
            (markovStep K (markovStateDist K n y))
            ≤ dobrushinCoeff K *
                totalVariation (markovStateDist K n x) (markovStateDist K n y) :=
          markovStep_totalVariation_le_dobrushin K _ _
        _ ≤ (1 - γ) * totalVariation (markovStateDist K n x) (markovStateDist K n y) :=
          mul_le_mul_of_nonneg_right hdob (totalVariation_nonneg _ _)
        _ ≤ (1 - γ) * (1 - γ) ^ n := mul_le_mul_of_nonneg_left ih h1γ
  refine ⟨htv, fun readout => ?_⟩
  have hlc := distinguishError_ge_totalVariation
    (markovStateDist K t x) (markovStateDist K t y) readout
  linarith

theorem noisy_compute_horizon_bound {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (K : S → FinDist S) (γ δ : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ : 0 < δ)
    (hdob : dobrushinCoeff K ≤ 1 - γ)
    (x y : S) (readout : S → Bool) (t : ℕ)
    (hrel : distinguishError (markovStateDist K t x) (markovStateDist K t y) readout ≤
      (1 - δ) / 2) :
    δ ≤ (1 - γ) ^ t ∧
    0 < -Real.log (1 - γ) ∧
    (t : ℝ) ≤ (-Real.log δ) / (-Real.log (1 - γ)) := by
  have hlb := (noisy_markov_tv_and_readout_bounds K γ hdob x y t).2 readout
  have h1 : δ ≤ (1 - γ) ^ t := by linarith
  have hlog_neg : Real.log (1 - γ) < 0 := Real.log_neg (by linarith) (by linarith)
  have h2 : 0 < -Real.log (1 - γ) := by linarith
  have h3 : (t : ℝ) ≤ (-Real.log δ) / (-Real.log (1 - γ)) := by
    rw [le_div_iff₀ h2]
    have hlog := Real.log_le_log hδ h1
    rw [Real.log_pow] at hlog
    linarith
  exact ⟨h1, h2, h3⟩

theorem noisy_compute_horizon_controls :
    (let K := bscKernel (1 / 4) (by norm_num) (by norm_num)
     dobrushinCoeff K = 1 / 2 ∧
     totalVariation (markovStateDist K 2 true) (markovStateDist K 2 false) = 1 / 4 ∧
     distinguishError (markovStateDist K 2 true) (markovStateDist K 2 false) id = 3 / 8 ∧
     ∀ (t : ℕ) (readout : Bool → Bool),
       distinguishError (markovStateDist K t true) (markovStateDist K t false) readout ≤ 3 / 8 →
       t ≤ 2) ∧
    (dobrushinCoeff (identityKernel (S := Bool)) = 1 ∧
     ∀ t : ℕ,
       totalVariation (markovStateDist (identityKernel (S := Bool)) t true)
         (markovStateDist (identityKernel (S := Bool)) t false) = 1 ∧
       distinguishError (markovStateDist (identityKernel (S := Bool)) t true)
         (markovStateDist (identityKernel (S := Bool)) t false) id = 0) := by
  constructor
  · dsimp only
    let K := bscKernel (1 / 4) (by norm_num) (by norm_num)
    have hdob : dobrushinCoeff K = 1 / 2 := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun p _ => ?_
        rcases p with ⟨a, b⟩
        cases a <;> cases b <;>
          norm_num [K, totalVariation, bscKernel, Fintype.sum_bool]
      · have hge := totalVariation_le_dobrushinCoeff K true false
        have hval : totalVariation (K true) (K false) = 1 / 2 := by
          norm_num [K, totalVariation, bscKernel, Fintype.sum_bool]
        linarith
    have htv2 : totalVariation (markovStateDist K 2 true) (markovStateDist K 2 false) = 1 / 4 := by
      norm_num [K, totalVariation, markovStateDist, markovIter, markovStep, bscKernel, dirac,
        Fintype.sum_bool]
    have herr2 : distinguishError (markovStateDist K 2 true) (markovStateDist K 2 false) id =
        3 / 8 := by
      norm_num [K, distinguishError, eventProb, markovStateDist, markovIter, markovStep,
        bscKernel, dirac, Fintype.sum_bool]
    refine ⟨hdob, htv2, herr2, ?_⟩
    intro t readout hrel
    have hbound := (noisy_compute_horizon_bound K (1 / 2) (1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by linarith) true false readout t
      (by linarith)).1
    by_contra hgt
    have h3 : 3 ≤ t := by omega
    have hpow : (1 - (1 / 2 : ℝ)) ^ t ≤ (1 - (1 / 2 : ℝ)) ^ 3 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h3
    norm_num at hpow
    linarith
  · have hdob_id : dobrushinCoeff (identityKernel (S := Bool)) = 1 := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun p _ => ?_
        rcases p with ⟨a, b⟩
        cases a <;> cases b <;>
          norm_num [totalVariation, identityKernel, dirac, Fintype.sum_bool]
      · have hge := totalVariation_le_dobrushinCoeff (identityKernel (S := Bool)) true false
        have hval : totalVariation (identityKernel (S := Bool) true)
            (identityKernel (S := Bool) false) = 1 := by
          norm_num [totalVariation, identityKernel, dirac, Fintype.sum_bool]
        linarith
    refine ⟨hdob_id, fun t => ?_⟩
    rw [markovStateDist_identityKernel, markovStateDist_identityKernel]
    constructor
    · norm_num [totalVariation, dirac, Fintype.sum_bool]
    · norm_num [distinguishError, eventProb, dirac, Fintype.sum_bool]

def misclassifiedCount {Whole Sub : Type*} [Fintype Whole] [DecidableEq Whole]
    (enc : Whole → Sub) (dec : Sub → Whole) : ℕ :=
  (Finset.univ.filter fun w : Whole => dec (enc w) ≠ w).card

noncomputable def uniformErrorRate {Whole Sub : Type*} [Fintype Whole] [DecidableEq Whole]
    (enc : Whole → Sub) (dec : Sub → Whole) : ℝ :=
  (misclassifiedCount enc dec : ℝ) / (Fintype.card Whole : ℝ)

noncomputable def weightedErrorProb {Whole Sub : Type*} [Fintype Whole] [DecidableEq Whole]
    (p : FinDist Whole) (enc : Whole → Sub) (dec : Sub → Whole) : ℝ :=
  ∑ w : Whole, if dec (enc w) ≠ w then p.prob w else 0

theorem exact_recovery_count_and_weighted_error_bounds
    {Whole Sub : Type*} [Fintype Whole] [Fintype Sub] [DecidableEq Whole]
    (enc : Whole → Sub) (dec : Sub → Whole) :
    Fintype.card Whole ≤ misclassifiedCount enc dec + Fintype.card Sub ∧
    ∀ (p : FinDist Whole) (p_max : ℝ), (∀ w : Whole, p.prob w ≤ p_max) →
      1 - (Fintype.card Sub : ℝ) * p_max ≤ weightedErrorProb p enc dec := by
  let good : Finset Whole := Finset.univ.filter fun w : Whole => dec (enc w) = w
  have hgood_le : good.card ≤ Fintype.card Sub := by
    have hinj : Function.Injective (fun w : {w : Whole // w ∈ good} => enc w.val) := by
      intro w₁ w₂ h
      dsimp only at h
      have hw₁ : dec (enc w₁.val) = w₁.val := (Finset.mem_filter.mp w₁.property).2
      have hw₂ : dec (enc w₂.val) = w₂.val := (Finset.mem_filter.mp w₂.property).2
      apply Subtype.ext
      rw [← hw₁, h, hw₂]
    have hcard := Fintype.card_le_of_injective _ hinj
    simpa [Fintype.card_coe] using hcard
  have hpart : misclassifiedCount enc dec + good.card = Fintype.card Whole := by
    unfold misclassifiedCount
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset Whole)) (p := fun w : Whole => dec (enc w) ≠ w)
    have hgood_eq : (Finset.univ.filter fun w : Whole => ¬dec (enc w) ≠ w) = good := by
      ext w
      simp [good]
    rw [hgood_eq, Finset.card_univ] at h
    exact h
  refine ⟨by omega, ?_⟩
  intro p p_max hpmax
  obtain ⟨w₀, hw₀⟩ := p.exists_pos
  have hpmax_nonneg : 0 ≤ p_max := le_trans hw₀.le (hpmax w₀)
  have hsplit : weightedErrorProb p enc dec + ∑ w ∈ good, p.prob w = 1 := by
    unfold weightedErrorProb
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    have hterm : ∀ w : Whole,
        (if dec (enc w) ≠ w then p.prob w else 0) +
          (if dec (enc w) = w then p.prob w else 0) = p.prob w := by
      intro w
      by_cases hw : dec (enc w) = w <;> simp [hw]
    rw [Finset.sum_congr rfl fun w _ => hterm w, p.sum_one]
  have hgood_sum : ∑ w ∈ good, p.prob w ≤ (Fintype.card Sub : ℝ) * p_max := by
    calc
      ∑ w ∈ good, p.prob w ≤ ∑ _w ∈ good, p_max := Finset.sum_le_sum fun w _ => hpmax w
      _ = (good.card : ℝ) * p_max := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card Sub : ℝ) * p_max :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hgood_le) hpmax_nonneg
  linarith

theorem uniform_recovery_error_lower_bound
    {Whole Sub : Type*} [Fintype Whole] [Fintype Sub] [DecidableEq Whole]
    (hWhole : 0 < Fintype.card Whole)
    (enc : Whole → Sub) (dec : Sub → Whole) :
    1 - (Fintype.card Sub : ℝ) / (Fintype.card Whole : ℝ) ≤ uniformErrorRate enc dec ∧
    (Fintype.card Sub < Fintype.card Whole → 0 < uniformErrorRate enc dec) := by
  have hWpos : (0 : ℝ) < Fintype.card Whole := by exact_mod_cast hWhole
  have hcount : (Fintype.card Whole : ℝ) ≤
      (misclassifiedCount enc dec : ℝ) + (Fintype.card Sub : ℝ) := by
    exact_mod_cast (exact_recovery_count_and_weighted_error_bounds enc dec).1
  have h1 : 1 - (Fintype.card Sub : ℝ) / (Fintype.card Whole : ℝ) ≤ uniformErrorRate enc dec := by
    unfold uniformErrorRate
    rw [sub_le_iff_le_add, ← add_div, one_le_div hWpos]
    exact hcount
  refine ⟨h1, ?_⟩
  intro hlt
  have hltR : (Fintype.card Sub : ℝ) < Fintype.card Whole := by exact_mod_cast hlt
  have hdiv : (Fintype.card Sub : ℝ) / (Fintype.card Whole : ℝ) < 1 := (div_lt_one hWpos).mpr hltR
  linarith

theorem exact_recovery_error_controls
    {Whole Sub : Type*} [Fintype Whole] [Fintype Sub] [DecidableEq Whole] :
    (Nonempty Whole → Fintype.card Whole ≤ Fintype.card Sub →
      ∃ (enc : Whole → Sub) (dec : Sub → Whole),
        uniformErrorRate enc dec = 0 ∧
        ∀ p : FinDist Whole, weightedErrorProb p enc dec = 0) ∧
    (Fintype.card Sub = 1 → 1 < Fintype.card Whole →
      0 < 1 - 1 / (Fintype.card Whole : ℝ) ∧
      (∀ (enc : Whole → Sub) (dec : Sub → Whole),
        1 - 1 / (Fintype.card Whole : ℝ) ≤ uniformErrorRate enc dec) ∧
      (∃ (enc : Whole → Sub) (dec : Sub → Whole),
        uniformErrorRate enc dec = 1 - 1 / (Fintype.card Whole : ℝ))) := by
  constructor
  · intro hne hle
    have : Nonempty Whole := hne
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hle
    refine ⟨f, Function.invFun f, ?_, ?_⟩
    · have hzero : misclassifiedCount f (Function.invFun f) = 0 := by
        unfold misclassifiedCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w _
        simp [Function.leftInverse_invFun f.injective w]
      simp [uniformErrorRate, hzero]
    · intro p
      unfold weightedErrorProb
      refine Finset.sum_eq_zero fun w _ => ?_
      simp [Function.leftInverse_invFun f.injective w]
  · intro hSub hWhole
    have hWpos : 0 < Fintype.card Whole := by omega
    have hWgt : (1 : ℝ) < Fintype.card Whole := by exact_mod_cast hWhole
    have hWposR : (0 : ℝ) < Fintype.card Whole := by linarith
    have hpos : 0 < 1 - 1 / (Fintype.card Whole : ℝ) := by
      have hdiv : 1 / (Fintype.card Whole : ℝ) < 1 := (div_lt_one hWposR).mpr hWgt
      linarith
    refine ⟨hpos, ?_, ?_⟩
    · intro enc dec
      have hlb := (uniform_recovery_error_lower_bound hWpos enc dec).1
      simpa [hSub] using hlb
    · obtain ⟨s₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card Sub)
      obtain ⟨w₀⟩ := Fintype.card_pos_iff.mp hWpos
      refine ⟨fun _ => s₀, fun _ => w₀, ?_⟩
      have hcard : misclassifiedCount (fun _ : Whole => s₀) (fun _ : Sub => w₀) =
          Fintype.card Whole - 1 := by
        unfold misclassifiedCount
        have hfilt : (Finset.univ.filter fun w : Whole => w₀ ≠ w) = Finset.univ.erase w₀ := by
          ext w
          simp [ne_comm]
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ w₀), Finset.card_univ]
      unfold uniformErrorRate
      rw [hcard, Nat.cast_sub (by omega : 1 ≤ Fintype.card Whole), Nat.cast_one]
      field_simp [hWposR.ne']

assert_no_sorry markovStep_totalVariation_le_dobrushin
assert_no_sorry noisy_markov_tv_and_readout_bounds
assert_no_sorry noisy_compute_horizon_bound
assert_no_sorry noisy_compute_horizon_controls
assert_no_sorry exact_recovery_count_and_weighted_error_bounds
assert_no_sorry uniform_recovery_error_lower_bound
assert_no_sorry exact_recovery_error_controls

assert_pure_kernel markovStep_totalVariation_le_dobrushin
assert_pure_kernel noisy_markov_tv_and_readout_bounds
assert_pure_kernel noisy_compute_horizon_bound
assert_pure_kernel noisy_compute_horizon_controls
assert_pure_kernel exact_recovery_count_and_weighted_error_bounds
assert_pure_kernel uniform_recovery_error_lower_bound
assert_pure_kernel exact_recovery_error_controls

assert_statement_coupled markovStep_totalVariation_le_dobrushin [markovStep, totalVariation, dobrushinCoeff]
assert_statement_coupled noisy_markov_tv_and_readout_bounds [dobrushinCoeff, totalVariation, markovStateDist, distinguishError]
assert_statement_coupled noisy_compute_horizon_bound [dobrushinCoeff, distinguishError, markovStateDist, Real.log]
assert_statement_coupled noisy_compute_horizon_controls [bscKernel, dobrushinCoeff, totalVariation, markovStateDist, distinguishError, identityKernel]
assert_statement_coupled exact_recovery_count_and_weighted_error_bounds [misclassifiedCount, weightedErrorProb]
assert_statement_coupled uniform_recovery_error_lower_bound [uniformErrorRate]
assert_statement_coupled exact_recovery_error_controls [uniformErrorRate, weightedErrorProb]

end PhysProof.InformationThermodynamics
