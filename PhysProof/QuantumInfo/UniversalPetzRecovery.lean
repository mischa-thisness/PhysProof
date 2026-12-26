import PhysProof.QuantumInfo.PetzRecovery
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# One recovery channel for every input state

For a channel `T` and a full-rank reference state `σ`, the universal recovery channel is the average of
the rotated Petz channels over the density `beta0`. It depends on `T` and `σ`, not on the input state.

* `jrsww_universal_petz_recovery_bound`: the relative entropy that `T` loses bounds how well this one
  channel recovers `ρ`.
* `ssa_exact_recovery_local_iff` and `fawzi_renner_universal_local_recovery_bound`: the same for a state
  of three systems, where the recovery acts on the middle system only.
* `universalPetz_reference_recovery_bound`: the same with a reference system that the channel leaves alone.

Scope: finite dimension, and `ρ`, `σ`, `T ρ`, `T σ` all positive definite. The bound is for the fidelity of
the averaged channel. Junge, Renner, Sutter, Wilde and Winter prove a stronger one, with the average of
the logarithm of the fidelities; that form is proved in `UniversalPetzLogBound`.
-/

set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

noncomputable section

open Complex Filter Topology MeasureTheory
open scoped BigOperators ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder RealInnerProductSpace

namespace PhysProof.QuantumInfo.UniversalPetzRecovery

universe u

open PhysProof.QuantumInfo.PetzRecovery

section UniversalJRSWWRecovery

variable {m n : Type u} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma continuous_finset_sum_ewr {α ι M : Type*} [TopologicalSpace α]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset ι) {f : ι → α → M} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a => ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_ewr {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℝ → E} (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable fun t : ℝ => ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun t : ℝ => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      funext t; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_ewr {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ t : ℝ, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t : ℝ, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun t : ℝ => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      funext t; exact Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_ewr s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma integral_ofReal_ewr {f : ℝ → ℝ} (hf : Integrable f) :
    (∫ t : ℝ, (f t : ℂ)) = ((∫ t : ℝ, f t : ℝ) : ℂ) := by
  simpa using Complex.ofRealCLM.integral_comp_comm hf

private lemma integrable_of_nonneg_hasDerivAt_bounded {f F : ℝ → ℝ} {L U : ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ t, 0 ≤ f t)
    (hderiv : ∀ t, HasDerivAt F (f t) t) (hL : ∀ t, L ≤ F t) (hU : ∀ t, F t ≤ U) :
    Integrable f := by
  refine integrable_of_intervalIntegral_norm_bounded (U - L)
    (a := fun i : ℕ => -(i : ℝ)) (b := fun i : ℕ => (i : ℝ))
    (fun i : ℕ => (hf_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self))
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    tendsto_natCast_atTop_atTop
    (Eventually.of_forall fun i => ?_)
  have hnorm : (∫ x in (-(i : ℝ))..(i : ℝ), ‖f x‖) = ∫ x in (-(i : ℝ))..(i : ℝ), f x :=
    intervalIntegral.integral_congr fun x _ => Real.norm_of_nonneg (hf_nn x)
  rw [hnorm, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    (hf_cont.intervalIntegrable _ _)]
  linarith [hU (i : ℝ), hL (-(i : ℝ))]

theorem integral_comp_neg_ewr {f : ℝ → ℝ} (hf : Integrable f) :
    (∫ t : ℝ, f (-t)) = ∫ t : ℝ, f t := by
  have hneg : Integrable (fun t : ℝ => f (-t)) := hf.comp_neg
  have h1 : Tendsto (fun R : ℝ => ∫ x in (-R)..R, f (-x)) atTop (𝓝 (∫ t : ℝ, f (-t))) :=
    intervalIntegral_tendsto_integral hneg tendsto_neg_atTop_atBot tendsto_id
  have h2 : Tendsto (fun R : ℝ => ∫ x in (-R)..R, f x) atTop (𝓝 (∫ t : ℝ, f t)) :=
    intervalIntegral_tendsto_integral hf tendsto_neg_atTop_atBot tendsto_id
  have heq : (fun R : ℝ => ∫ x in (-R)..R, f (-x)) = fun R : ℝ => ∫ x in (-R)..R, f x := by
    funext R
    rw [intervalIntegral.integral_comp_neg]
    simp
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- The probability density `(π/2) / (cosh (π t) + 1)` on the real line. -/
def beta0 (t : ℝ) : ℝ :=
  (Real.pi / 2) / (Real.cosh (Real.pi * t) + 1)

theorem beta0_pos (t : ℝ) : 0 < beta0 t := by
  unfold beta0
  exact div_pos (half_pos Real.pi_pos) (by linarith [Real.cosh_pos (Real.pi * t)])

theorem beta0_nonneg (t : ℝ) : 0 ≤ beta0 t :=
  (beta0_pos t).le

theorem beta0_neg (t : ℝ) : beta0 (-t) = beta0 t := by
  simp [beta0, mul_neg, Real.cosh_neg]

theorem beta0_continuous : Continuous beta0 := by
  unfold beta0
  refine continuous_const.div
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).add continuous_const) ?_
  intro t
  change Real.cosh (Real.pi * t) + 1 ≠ 0
  linarith [Real.cosh_pos (Real.pi * t)]

private lemma beta0_antideriv_hasDerivAt (t : ℝ) :
    HasDerivAt (fun x : ℝ => (1 + Real.exp (-(Real.pi * x)))⁻¹) (beta0 t) t := by
  have hden : 1 + Real.exp (-(Real.pi * t)) ≠ 0 := by linarith [Real.exp_pos (-(Real.pi * t))]
  have h1 : HasDerivAt (fun x : ℝ => -(Real.pi * x)) (-Real.pi) t := by
    have h0 : HasDerivAt (fun x : ℝ => Real.pi * x) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    exact h0.neg
  have h2 : HasDerivAt (fun x : ℝ => 1 + Real.exp (-(Real.pi * x)))
      (Real.exp (-(Real.pi * t)) * (-Real.pi)) t :=
    h1.exp.const_add (1 : ℝ)
  have h3 := h2.inv hden
  refine h3.congr_deriv ?_
  have hcosh : Real.cosh (Real.pi * t) =
      (Real.exp (Real.pi * t) + Real.exp (-(Real.pi * t))) / 2 := Real.cosh_eq (Real.pi * t)
  have hmul : Real.exp (Real.pi * t) * Real.exp (-(Real.pi * t)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hden_cosh : Real.cosh (Real.pi * t) + 1 ≠ 0 := by
    linarith [Real.cosh_pos (Real.pi * t)]
  unfold beta0
  rw [hcosh]
  field_simp [hden, hden_cosh]
  nlinarith [hmul, sq_nonneg (1 + Real.exp (-(Real.pi * t)))]

private lemma beta0_antideriv_tendsto_atTop :
    Tendsto (fun x : ℝ => (1 + Real.exp (-(Real.pi * x)))⁻¹) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => Real.pi * x) atTop atTop :=
    Filter.Tendsto.const_mul_atTop Real.pi_pos tendsto_id
  have h2 : Tendsto (fun x : ℝ => Real.exp (-(Real.pi * x))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
  have h3 : Tendsto (fun x : ℝ => 1 + Real.exp (-(Real.pi * x))) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add h2
  simpa using h3.inv₀ (by norm_num)

private lemma beta0_antideriv_tendsto_atBot :
    Tendsto (fun x : ℝ => (1 + Real.exp (-(Real.pi * x)))⁻¹) atBot (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.pi * x) atBot atBot :=
    Filter.Tendsto.const_mul_atBot Real.pi_pos tendsto_id
  have h2 : Tendsto (fun x : ℝ => -(Real.pi * x)) atBot atTop :=
    tendsto_neg_atBot_atTop.comp h1
  have h3 : Tendsto (fun x : ℝ => 1 + Real.exp (-(Real.pi * x))) atBot atTop :=
    Filter.tendsto_atTop_add_const_left _ 1 (Real.tendsto_exp_atTop.comp h2)
  exact tendsto_inv_atTop_zero.comp h3

theorem beta0_integrable : Integrable beta0 :=
  integrable_of_nonneg_hasDerivAt_bounded (L := 0) (U := 1)
    beta0_continuous beta0_nonneg beta0_antideriv_hasDerivAt
    (fun t => inv_nonneg.mpr (by linarith [Real.exp_pos (-(Real.pi * t))]))
    (fun t => inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (-(Real.pi * t))]))

theorem integral_beta0 : ∫ t : ℝ, beta0 t = 1 := by
  have h := integral_of_hasDerivAt_of_tendsto beta0_antideriv_hasDerivAt
    beta0_integrable beta0_antideriv_tendsto_atBot beta0_antideriv_tendsto_atTop
  simpa using h

private lemma continuous_cpow_imag_entry {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.PosDef) (a b : ℝ) (i j : d) :
    Continuous (fun t : ℝ => hA.cpow ((a : ℂ) + Complex.I * ((b * t : ℝ) : ℂ)) i j) := by
  have hfun : (fun t : ℝ => hA.cpow ((a : ℂ) + Complex.I * ((b * t : ℝ) : ℂ)) i j) =
      fun t : ℝ => ∑ k : d,
        (hA.isHermitian.eigenvectorUnitary : Matrix d d ℂ) i k *
          ((hA.isHermitian.eigenvalues k : ℂ) ^ ((a : ℂ) + Complex.I * ((b * t : ℝ) : ℂ))) *
          star ((hA.isHermitian.eigenvectorUnitary : Matrix d d ℂ) j k) := by
    funext t
    simp only [Matrix.PosDef.cpow, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hfun]
  refine continuous_finset_sum_ewr Finset.univ fun k _ => ?_
  have hne : (hA.isHermitian.eigenvalues k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hA.eigenvalues_pos k).ne'
  have hexp : Continuous (fun t : ℝ => (a : ℂ) + Complex.I * ((b * t : ℝ) : ℂ)) :=
    continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
  have hcpow : Continuous (fun t : ℝ => (hA.isHermitian.eigenvalues k : ℂ) ^ ((a : ℂ) + Complex.I * ((b * t : ℝ) : ℂ))) := by
    have heq : (fun t : ℝ => (hA.isHermitian.eigenvalues k : ℂ) ^ ((a : ℂ) + Complex.I * ((b * t : ℝ) : ℂ))) =
        fun t : ℝ => Complex.exp (Complex.log (hA.isHermitian.eigenvalues k : ℂ) * ((a : ℂ) + Complex.I * ((b * t : ℝ) : ℂ))) := by
      funext t; exact Complex.cpow_def_of_ne_zero hne _
    rw [heq]
    exact Complex.continuous_exp.comp (continuous_const.mul hexp)
  exact (continuous_const.mul hcpow).mul continuous_const

private lemma continuous_rotatedPetzMap (T : CPTPMap m n) {σ : MState m}
    (hσ : σ.m.PosDef) (hTσ : (T σ).m.PosDef) (Y : Matrix n n ℂ) :
    Continuous (fun t : ℝ => rotatedPetzMap T hσ hTσ t Y) := by
  have h1 : Continuous (fun t : ℝ => hσ.cpow (((1 : ℂ) + Complex.I * (t : ℂ)) / 2)) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have heq : (fun t : ℝ => hσ.cpow (((1 : ℂ) + Complex.I * (t : ℂ)) / 2) i j) =
        fun t : ℝ => hσ.cpow (((1 / 2 : ℝ) : ℂ) + Complex.I * (((1 / 2 * t : ℝ)) : ℂ)) i j := by
      funext t; congr 2; push_cast; ring
    rw [heq]; exact continuous_cpow_imag_entry hσ (1 / 2) (1 / 2) i j
  have h2 : Continuous (fun t : ℝ => hσ.cpow (((1 : ℂ) - Complex.I * (t : ℂ)) / 2)) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have heq : (fun t : ℝ => hσ.cpow (((1 : ℂ) - Complex.I * (t : ℂ)) / 2) i j) =
        fun t : ℝ => hσ.cpow (((1 / 2 : ℝ) : ℂ) + Complex.I * (((-(1 / 2) * t : ℝ)) : ℂ)) i j := by
      funext t; congr 2; push_cast; ring
    rw [heq]; exact continuous_cpow_imag_entry hσ (1 / 2) (-(1 / 2)) i j
  have h3 : Continuous (fun t : ℝ => hTσ.cpow (-((1 : ℂ) + Complex.I * (t : ℂ)) / 2)) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have heq : (fun t : ℝ => hTσ.cpow (-((1 : ℂ) + Complex.I * (t : ℂ)) / 2) i j) =
        fun t : ℝ => hTσ.cpow (((-(1 / 2) : ℝ) : ℂ) + Complex.I * (((-(1 / 2) * t : ℝ)) : ℂ)) i j := by
      funext t; congr 2; push_cast; ring
    rw [heq]; exact continuous_cpow_imag_entry hTσ (-(1 / 2)) (-(1 / 2)) i j
  have h4 : Continuous (fun t : ℝ => hTσ.cpow (-((1 : ℂ) - Complex.I * (t : ℂ)) / 2)) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have heq : (fun t : ℝ => hTσ.cpow (-((1 : ℂ) - Complex.I * (t : ℂ)) / 2) i j) =
        fun t : ℝ => hTσ.cpow (((-(1 / 2) : ℝ) : ℂ) + Complex.I * (((1 / 2 * t : ℝ)) : ℂ)) i j := by
      funext t; congr 2; push_cast; ring
    rw [heq]; exact continuous_cpow_imag_entry hTσ (-(1 / 2)) (1 / 2) i j
  have hadj : Continuous (Matrix.adjointMap T.map) :=
    ((Matrix.adjointMap T.map).restrictScalars ℝ).continuous_of_finiteDimensional
  have hmid : Continuous (fun t : ℝ => Matrix.adjointMap T.map
      (hTσ.cpow (-((1 : ℂ) + Complex.I * (t : ℂ)) / 2) * Y *
        hTσ.cpow (-((1 : ℂ) - Complex.I * (t : ℂ)) / 2))) :=
    hadj.comp ((h3.mul continuous_const).mul h4)
  exact (h1.mul hmid).mul h2

private lemma entry_norm_cpow_imag_le {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.PosDef) (a : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (i j : d), ‖hA.cpow ((a : ℂ) + Complex.I * (t : ℂ)) i j‖ ≤ C := by
  let U : Matrix d d ℂ := hA.isHermitian.eigenvectorUnitary
  let lam : d → ℝ := hA.isHermitian.eigenvalues
  let term : d → d → ℝ := fun i j => ∑ k : d, ‖U i k‖ * (lam k) ^ a * ‖star (U j k)‖
  have hterm_nn : ∀ i j : d, 0 ≤ term i j := fun i j =>
    Finset.sum_nonneg fun k _ => by have := (hA.eigenvalues_pos k).le; positivity
  let C : ℝ := ∑ i : d, ∑ j : d, term i j
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm_nn i j
  refine ⟨C, hC, fun t i j => ?_⟩
  have hentry : hA.cpow ((a : ℂ) + Complex.I * (t : ℂ)) i j =
      ∑ k : d, U i k * ((lam k : ℂ) ^ ((a : ℂ) + Complex.I * (t : ℂ))) * star (U j k) := by
    simp only [Matrix.PosDef.cpow, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, U, lam]
  have hbound : ‖hA.cpow ((a : ℂ) + Complex.I * (t : ℂ)) i j‖ ≤ term i j := by
    rw [hentry]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hA.eigenvalues_pos k)]
    simp [lam]
  have h1 : term i j ≤ ∑ j' : d, term i j' :=
    Finset.single_le_sum (f := fun j' => term i j') (fun j' _ => hterm_nn i j') (Finset.mem_univ j)
  have h2 : (∑ j' : d, term i j') ≤ C :=
    Finset.single_le_sum (f := fun i' => ∑ j' : d, term i' j')
      (fun i' _ => Finset.sum_nonneg fun j' _ => hterm_nn i' j') (Finset.mem_univ i)
  exact hbound.trans (h1.trans h2)

private lemma entry_norm_mul_le {a b c : Type*} [Fintype b] (A : Matrix a b ℂ) (B : Matrix b c ℂ)
    (CA CB : ℝ) (hCA : 0 ≤ CA)
    (hA_le : ∀ x y, ‖A x y‖ ≤ CA) (hB_le : ∀ x y, ‖B x y‖ ≤ CB) :
    ∀ x z, ‖(A * B) x z‖ ≤ (Fintype.card b : ℝ) * CA * CB := fun x z => by
  simp only [Matrix.mul_apply]
  calc ‖∑ y, A x y * B y z‖ ≤ ∑ y, ‖A x y * B y z‖ := norm_sum_le _ _
    _ ≤ ∑ _y, CA * CB := Finset.sum_le_sum fun y _ => by
        rw [norm_mul]; exact mul_le_mul (hA_le x y) (hB_le y z) (norm_nonneg _) hCA
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma entry_norm_rotatedPetzMap_le (T : CPTPMap m n) {σ : MState m}
    (hσ : σ.m.PosDef) (hTσ : (T σ).m.PosDef) (Y : Matrix n n ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (i j : m), ‖rotatedPetzMap T hσ hTσ t Y i j‖ ≤ C := by
  obtain ⟨K, hK, _⟩ := exists_kraus_cptp T
  obtain ⟨Cσ, hCσ, hσ_le⟩ := entry_norm_cpow_imag_le hσ (1 / 2)
  obtain ⟨CTσ, hCTσ, hTσ_le⟩ := entry_norm_cpow_imag_le hTσ (-(1 / 2))
  let CY : ℝ := ∑ a : n, ∑ b : n, ‖Y a b‖
  let CK : ℝ := ∑ r : n × m, ∑ a : n, ∑ b : m, ‖K r a b‖
  have hCY : 0 ≤ CY := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hCK : 0 ≤ CK := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hY_le : ∀ a b : n, ‖Y a b‖ ≤ CY := fun a b =>
    (Finset.single_le_sum (f := fun b' => ‖Y a b'‖) (fun b' _ => norm_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a' => ∑ b' : n, ‖Y a' b'‖)
        (fun a' _ => Finset.sum_nonneg fun b' _ => norm_nonneg _) (Finset.mem_univ a))
  have hK_le : ∀ r a b, ‖K r a b‖ ≤ CK := fun r a b =>
    ((Finset.single_le_sum (f := fun b' => ‖K r a b'‖) (fun b' _ => norm_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a' => ∑ b' : m, ‖K r a' b'‖)
        (fun a' _ => Finset.sum_nonneg fun b' _ => norm_nonneg _) (Finset.mem_univ a))).trans
      (Finset.single_le_sum (f := fun r' => ∑ a' : n, ∑ b' : m, ‖K r' a' b'‖)
        (fun r' _ => Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b' _ => norm_nonneg _) (Finset.mem_univ r))
  let CM : ℝ := (Fintype.card n : ℝ) * ((Fintype.card n : ℝ) * CTσ * CY) * CTσ
  let CAdj : ℝ := (Fintype.card (n × m) : ℝ) * ((Fintype.card n : ℝ) * ((Fintype.card n : ℝ) * CK * CM) * CK)
  let C : ℝ := (Fintype.card m : ℝ) * ((Fintype.card m : ℝ) * Cσ * CAdj) * Cσ
  refine ⟨C, by positivity, fun t i j => ?_⟩
  have h1 : ∀ x y, ‖hσ.cpow (((1 : ℂ) + Complex.I * (t : ℂ)) / 2) x y‖ ≤ Cσ := fun x y => by
    have heq : ((1 : ℂ) + Complex.I * (t : ℂ)) / 2 = ((1 / 2 : ℝ) : ℂ) + Complex.I * (((t / 2 : ℝ)) : ℂ) := by
      push_cast; ring
    rw [heq]; exact hσ_le (t / 2) x y
  have h2 : ∀ x y, ‖hσ.cpow (((1 : ℂ) - Complex.I * (t : ℂ)) / 2) x y‖ ≤ Cσ := fun x y => by
    have heq : ((1 : ℂ) - Complex.I * (t : ℂ)) / 2 = ((1 / 2 : ℝ) : ℂ) + Complex.I * (((-t / 2 : ℝ)) : ℂ) := by
      push_cast; ring
    rw [heq]; exact hσ_le (-t / 2) x y
  have h3 : ∀ x y, ‖hTσ.cpow (-((1 : ℂ) + Complex.I * (t : ℂ)) / 2) x y‖ ≤ CTσ := fun x y => by
    have heq : -((1 : ℂ) + Complex.I * (t : ℂ)) / 2 = ((-(1 / 2) : ℝ) : ℂ) + Complex.I * (((-t / 2 : ℝ)) : ℂ) := by
      push_cast; ring
    rw [heq]; exact hTσ_le (-t / 2) x y
  have h4 : ∀ x y, ‖hTσ.cpow (-((1 : ℂ) - Complex.I * (t : ℂ)) / 2) x y‖ ≤ CTσ := fun x y => by
    have heq : -((1 : ℂ) - Complex.I * (t : ℂ)) / 2 = ((-(1 / 2) : ℝ) : ℂ) + Complex.I * (((t / 2 : ℝ)) : ℂ) := by
      push_cast; ring
    rw [heq]; exact hTσ_le (t / 2) x y
  have hmid : ∀ x y, ‖(hTσ.cpow (-((1 : ℂ) + Complex.I * (t : ℂ)) / 2) * Y *
      hTσ.cpow (-((1 : ℂ) - Complex.I * (t : ℂ)) / 2)) x y‖ ≤ CM :=
    entry_norm_mul_le _ _ ((Fintype.card n : ℝ) * CTσ * CY) CTσ (by positivity)
      (entry_norm_mul_le _ _ CTσ CY hCTσ h3 hY_le) h4
  have hadj : ∀ x y, ‖Matrix.adjointMap T.map (hTσ.cpow (-((1 : ℂ) + Complex.I * (t : ℂ)) / 2) * Y *
      hTσ.cpow (-((1 : ℂ) - Complex.I * (t : ℂ)) / 2)) x y‖ ≤ CAdj := fun x y => by
    rw [adjointMap_eq_of_kraus T K hK, Matrix.sum_apply]
    let midM := hTσ.cpow (-((1 : ℂ) + Complex.I * (t : ℂ)) / 2) * Y *
      hTσ.cpow (-((1 : ℂ) - Complex.I * (t : ℂ)) / 2)
    calc ‖∑ r : n × m, ((K r)ᴴ * midM * K r) x y‖
        ≤ ∑ r : n × m, ‖((K r)ᴴ * midM * K r) x y‖ := norm_sum_le _ _
      _ ≤ ∑ _r : n × m, (Fintype.card n : ℝ) * ((Fintype.card n : ℝ) * CK * CM) * CK :=
          Finset.sum_le_sum fun r _ =>
            entry_norm_mul_le ((K r)ᴴ * midM) (K r) ((Fintype.card n : ℝ) * CK * CM) CK (by positivity)
              (entry_norm_mul_le (K r)ᴴ midM CK CM hCK (fun a b => by
                rw [Matrix.conjTranspose_apply, norm_star]; exact hK_le r b a) hmid) (hK_le r) x y
      _ = CAdj := by simp [CAdj, Finset.sum_const, nsmul_eq_mul]
  exact entry_norm_mul_le
    (hσ.cpow (((1 : ℂ) + Complex.I * (t : ℂ)) / 2) *
      Matrix.adjointMap T.map (hTσ.cpow (-((1 : ℂ) + Complex.I * (t : ℂ)) / 2) * Y *
        hTσ.cpow (-((1 : ℂ) - Complex.I * (t : ℂ)) / 2)))
    (hσ.cpow (((1 : ℂ) - Complex.I * (t : ℂ)) / 2))
    ((Fintype.card m : ℝ) * Cσ * CAdj) Cσ (by positivity)
    (entry_norm_mul_le (hσ.cpow (((1 : ℂ) + Complex.I * (t : ℂ)) / 2))
      (Matrix.adjointMap T.map (hTσ.cpow (-((1 : ℂ) + Complex.I * (t : ℂ)) / 2) * Y *
        hTσ.cpow (-((1 : ℂ) - Complex.I * (t : ℂ)) / 2)))
      Cσ CAdj hCσ h1 hadj) h2 i j

private lemma integrable_beta0_mul_rotatedPetzMap_entry (T : CPTPMap m n) {σ : MState m}
    (hσ : σ.m.PosDef) (hTσ : (T σ).m.PosDef) (Y : Matrix n n ℂ) (i j : m) :
    Integrable (fun t : ℝ => (beta0 t : ℂ) * rotatedPetzMap T hσ hTσ t Y i j) := by
  obtain ⟨C, hC, hle⟩ := entry_norm_rotatedPetzMap_le T hσ hTσ Y
  have hcont : Continuous (fun t : ℝ => (beta0 t : ℂ) * rotatedPetzMap T hσ hTσ t Y i j) :=
    (Complex.continuous_ofReal.comp beta0_continuous).mul
      ((continuous_apply_apply i j).comp (continuous_rotatedPetzMap T hσ hTσ Y))
  refine (beta0_integrable.const_mul C).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (beta0_nonneg t), mul_comm]
  exact mul_le_mul_of_nonneg_right (hle t i j) (beta0_nonneg t)

def universalPetzMap (T : CPTPMap m n) {σ : MState m}
    (hσ : σ.m.PosDef) (hTσ : (T σ).m.PosDef) : MatrixMap n m ℂ where
  toFun Y := Matrix.of fun i j => ∫ t : ℝ, (beta0 t : ℂ) * rotatedPetzMap T hσ hTσ t Y i j
  map_add' Y₁ Y₂ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, map_add, mul_add]
    exact integral_add (integrable_beta0_mul_rotatedPetzMap_entry T hσ hTσ Y₁ i j)
      (integrable_beta0_mul_rotatedPetzMap_entry T hσ hTσ Y₂ i j)
  map_smul' c Y := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul]
    have heq : (fun t : ℝ => (beta0 t : ℂ) * (c * rotatedPetzMap T hσ hTσ t Y i j)) =
        fun t : ℝ => c * ((beta0 t : ℂ) * rotatedPetzMap T hσ hTσ t Y i j) := by
      funext t; ring
    rw [heq, integral_const_mul]

private lemma universalPetzMap_isCompletelyPositive (T : CPTPMap m n) {σ : MState m}
    (hσ : σ.m.PosDef) (hTσ : (T σ).m.PosDef) :
    (universalPetzMap T hσ hTσ).IsCompletelyPositive := by
  rw [MatrixMap.isCompletelyPositive_iff_choi_posSemidef]
  have hpsd_t : ∀ t : ℝ, (MatrixMap.choi_matrix (rotatedPetzMap T hσ hTσ t)).PosSemidef := fun t =>
    (rotatedPetzCPTP T hσ hTσ t).choi_PSD_of_CPTP
  have hchoi_entry : ∀ p q : m × n,
      MatrixMap.choi_matrix (universalPetzMap T hσ hTσ) p q =
        ∫ t : ℝ, (beta0 t : ℂ) * MatrixMap.choi_matrix (rotatedPetzMap T hσ hTσ t) p q :=
    fun _ _ => rfl
  have hint_choi : ∀ p q : m × n,
      Integrable (fun t : ℝ => (beta0 t : ℂ) * MatrixMap.choi_matrix (rotatedPetzMap T hσ hTσ t) p q) :=
    fun p q => integrable_beta0_mul_rotatedPetzMap_entry T hσ hTσ (Matrix.single p.2 q.2 1) p.1 q.1
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext p q
    rw [Matrix.conjTranspose_apply, hchoi_entry q p, hchoi_entry p q]
    have hconj : star (∫ t : ℝ, (beta0 t : ℂ) * MatrixMap.choi_matrix (rotatedPetzMap T hσ hTσ t) q p) =
        ∫ t : ℝ, star ((beta0 t : ℂ) * MatrixMap.choi_matrix (rotatedPetzMap T hσ hTσ t) q p) := by
      simpa using (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (hint_choi q p)).symm
    rw [hconj]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    have hhs := congrFun₂ (hpsd_t t).isHermitian.eq p q
    rw [Matrix.conjTranspose_apply] at hhs
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, hhs, mul_comm]
  · have hquad_eq : star v ⬝ᵥ MatrixMap.choi_matrix (universalPetzMap T hσ hTσ) *ᵥ v =
        ∫ t : ℝ, (beta0 t : ℂ) * (star v ⬝ᵥ MatrixMap.choi_matrix (rotatedPetzMap T hσ hTσ t) *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hchoi_entry, Finset.mul_sum]
      have hterm : ∀ p q : m × n,
          star (v p) * ((∫ t : ℝ, (beta0 t : ℂ) * MatrixMap.choi_matrix (rotatedPetzMap T hσ hTσ t) p q) * v q) =
          ∫ t : ℝ, (beta0 t : ℂ) * (star (v p) * (MatrixMap.choi_matrix (rotatedPetzMap T hσ hTσ t) p q * v q)) :=
        fun p q => by
          rw [← integral_mul_const, ← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun t => by ring)
      have hint_pq : ∀ p q : m × n,
          Integrable (fun t : ℝ => (beta0 t : ℂ) *
            (star (v p) * (MatrixMap.choi_matrix (rotatedPetzMap T hσ hTσ t) p q * v q))) := fun p q => by
        have heq : (fun t : ℝ => (beta0 t : ℂ) *
            (star (v p) * (MatrixMap.choi_matrix (rotatedPetzMap T hσ hTσ t) p q * v q))) =
            fun t : ℝ => (star (v p) * v q) *
              ((beta0 t : ℂ) * MatrixMap.choi_matrix (rotatedPetzMap T hσ hTσ t) p q) := by
          funext t; ring
        rw [heq]; exact (hint_choi p q).const_mul _
      simp_rw [hterm]
      have hinner : ∀ p : m × n,
          (∑ q : m × n, ∫ t : ℝ, (beta0 t : ℂ) *
            (star (v p) * (MatrixMap.choi_matrix (rotatedPetzMap T hσ hTσ t) p q * v q))) =
          ∫ t : ℝ, ∑ q : m × n, (beta0 t : ℂ) *
            (star (v p) * (MatrixMap.choi_matrix (rotatedPetzMap T hσ hTσ t) p q * v q)) := fun p =>
        (integral_finset_sum_ewr Finset.univ fun q _ => hint_pq p q).symm
      refine Eq.trans ?_ (integral_finset_sum_ewr Finset.univ fun p _ =>
        integrable_finset_sum_ewr Finset.univ fun q _ => hint_pq p q).symm
      exact Finset.sum_congr rfl fun p _ => hinner p
    have hint_q : Integrable (fun t : ℝ =>
        (beta0 t : ℂ) * (star v ⬝ᵥ MatrixMap.choi_matrix (rotatedPetzMap T hσ hTσ t) *ᵥ v)) := by
      have hexp : (fun t : ℝ => (beta0 t : ℂ) * (star v ⬝ᵥ MatrixMap.choi_matrix (rotatedPetzMap T hσ hTσ t) *ᵥ v)) =
          fun t : ℝ => ∑ p : m × n, ∑ q : m × n,
            (star (v p) * v q) * ((beta0 t : ℂ) * MatrixMap.choi_matrix (rotatedPetzMap T hσ hTσ t) p q) := by
        funext t
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      rw [hexp]
      exact integrable_finset_sum_ewr Finset.univ fun p _ =>
        integrable_finset_sum_ewr Finset.univ fun q _ => (hint_choi p q).const_mul _
    rw [hquad_eq, RCLike.nonneg_iff]
    constructor
    · change 0 ≤ Complex.reCLM (∫ t : ℝ, (beta0 t : ℂ) * (star v ⬝ᵥ MatrixMap.choi_matrix (rotatedPetzMap T hσ hTσ t) *ᵥ v))
      rw [← Complex.reCLM.integral_comp_comm hint_q]
      refine integral_nonneg fun t => ?_
      change 0 ≤ ((beta0 t : ℂ) * (star v ⬝ᵥ MatrixMap.choi_matrix (rotatedPetzMap T hσ hTσ t) *ᵥ v)).re
      rw [Complex.re_ofReal_mul]
      exact mul_nonneg (beta0_nonneg t)
        (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpsd_t t)).2 v)).1
    · change Complex.imCLM (∫ t : ℝ, (beta0 t : ℂ) * (star v ⬝ᵥ MatrixMap.choi_matrix (rotatedPetzMap T hσ hTσ t) *ᵥ v)) = 0
      rw [← Complex.imCLM.integral_comp_comm hint_q]
      have hzero : ∀ t : ℝ, Complex.imCLM ((beta0 t : ℂ) *
          (star v ⬝ᵥ MatrixMap.choi_matrix (rotatedPetzMap T hσ hTσ t) *ᵥ v)) = 0 := fun t => by
        change ((beta0 t : ℂ) * (star v ⬝ᵥ MatrixMap.choi_matrix (rotatedPetzMap T hσ hTσ t) *ᵥ v)).im = 0
        have him : (star v ⬝ᵥ MatrixMap.choi_matrix (rotatedPetzMap T hσ hTσ t) *ᵥ v).im = 0 :=
          (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpsd_t t)).2 v)).2
        rw [Complex.im_ofReal_mul, him, mul_zero]
      simp_rw [hzero]
      exact integral_zero _ _

private lemma universalPetzMap_isTracePreserving (T : CPTPMap m n) {σ : MState m}
    (hσ : σ.m.PosDef) (hTσ : (T σ).m.PosDef) :
    (universalPetzMap T hσ hTσ).IsTracePreserving := by
  intro Y
  change (∑ i : m, ∫ t : ℝ, (beta0 t : ℂ) * rotatedPetzMap T hσ hTσ t Y i i) = Y.trace
  rw [← integral_finset_sum_ewr Finset.univ fun i _ => integrable_beta0_mul_rotatedPetzMap_entry T hσ hTσ Y i i]
  have htr : ∀ t : ℝ, (∑ i : m, (beta0 t : ℂ) * rotatedPetzMap T hσ hTσ t Y i i) =
      (beta0 t : ℂ) * Y.trace := fun t => by
    rw [← Finset.mul_sum]
    exact congrArg ((beta0 t : ℂ) * ·) ((rotatedPetzCPTP T hσ hTσ t).TP Y)
  simp_rw [htr]
  rw [integral_mul_const, integral_ofReal_ewr beta0_integrable, integral_beta0, Complex.ofReal_one, one_mul]

/-- The average of the rotated Petz channels over `beta0`. It depends on `T` and `σ` only. -/
def universalPetzCPTP (T : CPTPMap m n) {σ : MState m}
    (hσ : σ.m.PosDef) (hTσ : (T σ).m.PosDef) : CPTPMap n m where
  map := universalPetzMap T hσ hTσ
  cp := universalPetzMap_isCompletelyPositive T hσ hTσ
  TP := universalPetzMap_isTracePreserving T hσ hTσ

/-- The universal recovery channel recovers the reference state `σ` exactly. -/
theorem universalPetzCPTP_recover_reference (T : CPTPMap m n) {σ : MState m}
    (hσ : σ.m.PosDef) (hTσ : (T σ).m.PosDef) :
    universalPetzCPTP T hσ hTσ (T σ) = σ := by
  apply MState.ext_m
  ext i j
  change (∫ t : ℝ, (beta0 t : ℂ) * rotatedPetzMap T hσ hTσ t (T σ).m i j) = σ.m i j
  have hpt : ∀ t : ℝ, rotatedPetzMap T hσ hTσ t (T σ).m i j = σ.m i j := fun t =>
    congrFun₂ (congrArg MState.m (rotatedPetzCPTP_recover_reference T hσ hTσ t)) i j
  simp_rw [hpt]
  rw [integral_mul_const, integral_ofReal_ewr beta0_integrable, integral_beta0, Complex.ofReal_one, one_mul]

private lemma cfc_sqrt_eq_cfc_real_sqrt {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.PosSemidef) :
    CFC.sqrt A = cfc (Real.sqrt : ℝ → ℝ) A := by
  let U : Matrix d d ℂ := hA.isHermitian.eigenvectorUnitary.val
  let lam : d → ℝ := hA.isHermitian.eigenvalues
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  let B : Matrix d d ℂ := U * Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ)) * Uᴴ
  have hB_psd : B.PosSemidef := by
    have hD : (Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i; rw [RCLike.nonneg_iff]; exact ⟨Real.sqrt_nonneg _, rfl⟩
    exact hD.mul_mul_conjTranspose_same U
  have hB_sq : B * B = A := by
    have hspec : A = U * Matrix.diagonal (fun i => ((lam i : ℝ) : ℂ)) * Uᴴ := by
      simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hA.isHermitian.spectral_theorem
    rw [hspec]
    dsimp only [B]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (U * Matrix.diagonal _) Uᴴ U, hUU, Matrix.mul_one,
      Matrix.mul_assoc U (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    have hdiag : Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ) * ((Real.sqrt (lam i) : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => ((lam i : ℝ) : ℂ)) := by
      congr 1; funext i
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
    rw [hdiag]
  have h1 : CFC.sqrt A = B := (CFC.sqrt_eq_iff A B hA.nonneg hB_psd.nonneg).mpr hB_sq
  have h2 : cfc (Real.sqrt : ℝ → ℝ) A = B := by
    rw [hA.isHermitian.cfc_eq]
    rfl
  exact h1.trans h2.symm

private lemma trace_sqrt_eq_sum_sqrt_eigenvalues {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.PosSemidef) :
    (CFC.sqrt A).trace.re = ∑ i : d, Real.sqrt (hA.isHermitian.eigenvalues i) := by
  rw [cfc_sqrt_eq_cfc_real_sqrt hA, hA.isHermitian.cfc_eq]
  let U : Matrix d d ℂ := hA.isHermitian.eigenvectorUnitary.val
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  change (U * Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) * Uᴴ).trace.re = _
  rw [Matrix.trace_mul_comm (U * Matrix.diagonal _) Uᴴ, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
    Matrix.trace_diagonal, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _

private lemma trace_sqrt_variational_le {d : Type*} [Fintype d] [DecidableEq d]
    {A S_half S_inv_half : Matrix d d ℂ} (hA : A.PosSemidef)
    (hH1 : S_halfᴴ = S_half) (hH2 : S_inv_halfᴴ = S_inv_half)
    (hinv : S_half * S_inv_half = 1) :
    2 * (CFC.sqrt A).trace.re ≤
      (S_half * S_half).trace.re + (S_inv_half * S_inv_half * A).trace.re := by
  let S : Matrix d d ℂ := CFC.sqrt A
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hS_H : Sᴴ = S := hS_psd.isHermitian.eq
  have hS_sq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  let X : Matrix d d ℂ := S_half - S_inv_half * S
  have hXX : (Xᴴ * X).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self X
  have hnn : 0 ≤ (Xᴴ * X).trace.re :=
    HermitianMat.trace_nonneg (A := ⟨_, hXX.isHermitian⟩) (HermitianMat.zero_le_iff.mpr hXX)
  have hinv' : S_inv_half * S_half = 1 := by
    have := congrArg Matrix.conjTranspose hinv
    simpa [Matrix.conjTranspose_mul, hH1, hH2] using this
  have hexp : (Xᴴ * X).trace =
      (S_half * S_half).trace - 2 * S.trace + (S_inv_half * S_inv_half * A).trace := by
    have hX_adj : Xᴴ = S_half - S * S_inv_half := by
      simp only [X, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hH1, hH2, hS_H]
    rw [hX_adj, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
    have ht1 : (S_half * (S_inv_half * S)).trace = S.trace := by
      rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
    have ht2 : (S * S_inv_half * S_half).trace = S.trace := by
      rw [Matrix.mul_assoc, hinv', Matrix.mul_one]
    have ht3 : (S * S_inv_half * (S_inv_half * S)).trace = (S_inv_half * S_inv_half * A).trace := by
      calc (S * S_inv_half * (S_inv_half * S)).trace
          = ((S * S_inv_half * S_inv_half) * S).trace := by simp only [Matrix.mul_assoc]
        _ = (S * (S * S_inv_half * S_inv_half)).trace := Matrix.trace_mul_comm _ _
        _ = (A * (S_inv_half * S_inv_half)).trace := by
            congr 1; simp only [← Matrix.mul_assoc, hS_sq]
        _ = (S_inv_half * S_inv_half * A).trace := Matrix.trace_mul_comm _ _
    rw [ht1, ht2, ht3]
    ring
  rw [hexp, Complex.add_re, Complex.sub_re, Complex.mul_re] at hnn
  norm_num at hnn
  linarith

private lemma trace_sqrt_eps_upper {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    ∃ S_half S_inv_half : Matrix d d ℂ,
      S_halfᴴ = S_half ∧ S_inv_halfᴴ = S_inv_half ∧ S_half * S_inv_half = 1 ∧
      (S_half * S_half).trace.re + (S_inv_half * S_inv_half * A).trace.re ≤
        2 * (CFC.sqrt A).trace.re + (Fintype.card d : ℝ) * Real.sqrt ε := by
  let U : Matrix d d ℂ := hA.isHermitian.eigenvectorUnitary.val
  let lam : d → ℝ := hA.isHermitian.eigenvalues
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal (fun i => ((lam i : ℝ) : ℂ)) * Uᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hA.isHermitian.spectral_theorem
  let r : d → ℝ := fun i => Real.sqrt (Real.sqrt (lam i + ε))
  have hr_pos : ∀ i : d, 0 < r i := fun i =>
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith [hA.eigenvalues_nonneg i]))
  let S_half : Matrix d d ℂ := U * Matrix.diagonal (fun i => ((r i : ℝ) : ℂ)) * Uᴴ
  let S_inv_half : Matrix d d ℂ := U * Matrix.diagonal (fun i => (((r i)⁻¹ : ℝ) : ℂ)) * Uᴴ
  refine ⟨S_half, S_inv_half, ?_, ?_, ?_, ?_⟩
  · have hstar : (star fun i : d => ((r i : ℝ) : ℂ)) = fun i => ((r i : ℝ) : ℂ) := by
      funext i; simp
    simp [S_half, Matrix.conjTranspose_mul, Matrix.mul_assoc, hstar]
  · have hstar : (star fun i : d => ((r i : ℝ) : ℂ)⁻¹) = fun i => ((r i : ℝ) : ℂ)⁻¹ := by
      funext i; simp
    simp [S_inv_half, Matrix.conjTranspose_mul, Matrix.mul_assoc, hstar]
  · dsimp only [S_half, S_inv_half]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (U * Matrix.diagonal _) Uᴴ U, hUU, Matrix.mul_one,
      Matrix.mul_assoc U (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    have hdiag1 : Matrix.diagonal (fun i => ((r i : ℝ) : ℂ) * (((r i)⁻¹ : ℝ) : ℂ)) = 1 := by
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.one_apply]
      by_cases h : i = j
      · subst h; simp only [↓reduceIte, ← Complex.ofReal_mul, mul_inv_cancel₀ (hr_pos i).ne',
          Complex.ofReal_one]
      · simp [h]
    rw [hdiag1, Matrix.mul_one, hUU']
  · have htr1 : (S_half * S_half).trace.re = ∑ i : d, Real.sqrt (lam i + ε) := by
      dsimp only [S_half]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc (U * Matrix.diagonal _) Uᴴ U, hUU, Matrix.mul_one,
        Matrix.mul_assoc U (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal,
        Matrix.trace_mul_comm (U * Matrix.diagonal _) Uᴴ, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
        Matrix.trace_diagonal, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.ofReal_mul, Complex.ofReal_re, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
    have htr2 : (S_inv_half * S_inv_half * A).trace.re =
        ∑ i : d, lam i / Real.sqrt (lam i + ε) := by
      conv_lhs => rw [hspec]
      dsimp only [S_inv_half]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc (U * Matrix.diagonal _) Uᴴ U, hUU, Matrix.mul_one,
        Matrix.mul_assoc U (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal,
        Matrix.mul_assoc (U * Matrix.diagonal _) Uᴴ U, hUU, Matrix.mul_one,
        Matrix.mul_assoc U (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal,
        Matrix.trace_mul_comm (U * Matrix.diagonal _) Uᴴ, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
        Matrix.trace_diagonal, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re,
        ← mul_inv, Real.mul_self_sqrt (Real.sqrt_nonneg _), div_eq_inv_mul]
    rw [htr1, htr2, trace_sqrt_eq_sum_sqrt_eigenvalues hA, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hcard : (Fintype.card d : ℝ) * Real.sqrt ε = ∑ _i : d, Real.sqrt ε := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hcard, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hli : 0 ≤ lam i := hA.eigenvalues_nonneg i
    have hs1 : Real.sqrt (lam i + ε) ≤ Real.sqrt (lam i) + Real.sqrt ε := by
      have hsq : lam i + ε ≤ (Real.sqrt (lam i) + Real.sqrt ε) ^ 2 := by
        nlinarith [Real.sq_sqrt hli, Real.sq_sqrt hε.le,
          mul_nonneg (Real.sqrt_nonneg (lam i)) (Real.sqrt_nonneg ε)]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hs2 : lam i / Real.sqrt (lam i + ε) ≤ Real.sqrt (lam i) := by
      have hpos_den : 0 < Real.sqrt (lam i + ε) := Real.sqrt_pos.mpr (by linarith)
      rw [div_le_iff₀ hpos_den]
      calc lam i = Real.sqrt (lam i) * Real.sqrt (lam i) := (Real.mul_self_sqrt hli).symm
        _ ≤ Real.sqrt (lam i) * Real.sqrt (lam i + ε) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
    linarith

theorem continuous_uhlmannRootFidelity_rotatedPetz (T : CPTPMap m n) {ρ σ : MState m}
    (hσ : σ.m.PosDef) (hTσ : (T σ).m.PosDef) :
    Continuous (fun t : ℝ => uhlmannRootFidelity ρ (rotatedPetzCPTP T hσ hTσ t (T ρ))) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix m m ℂ) := Matrix.l2OpNormedAlgebraReal
  let M : ℝ → Matrix m m ℂ := fun t =>
    ρ.M.sqrt.mat * rotatedPetzMap T hσ hTσ t (T ρ).m * ρ.M.sqrt.mat
  have hM_cont : Continuous M :=
    (continuous_const.mul (continuous_rotatedPetzMap T hσ hTσ (T ρ).m)).mul continuous_const
  have hM_psd : ∀ t : ℝ, (M t).PosSemidef := fun t => by
    have h := (rotatedPetzCPTP T hσ hTσ t (T ρ)).psd.mul_mul_conjTranspose_same ρ.M.sqrt.mat
    rwa [ρ.M.sqrt.H.eq] at h
  have hM_sa : ∀ t : ℝ, IsSelfAdjoint (M t) := fun t => (hM_psd t).isHermitian
  have hsqrt_eq : (fun t : ℝ => CFC.sqrt (M t)) = fun t : ℝ => cfc (Real.sqrt : ℝ → ℝ) (M t) :=
    funext fun t => cfc_sqrt_eq_cfc_real_sqrt (hM_psd t)
  have hsqrt_cont : Continuous (fun t : ℝ => CFC.sqrt (M t)) := by
    rw [hsqrt_eq]
    refine Continuous.cfc (s := fun t => Set.Icc (-‖M t‖ - 1) (‖M t‖ + 1))
      Real.sqrt hM_cont (fun _ => isCompact_Icc) (fun t₀ => ?_)
      (fun _ => Real.continuous_sqrt.continuousOn) hM_sa
    have hopen : IsOpen {t : ℝ | ‖M t‖ < ‖M t₀‖ + 1} :=
      isOpen_lt (continuous_norm.comp hM_cont) continuous_const
    have hmem : t₀ ∈ {t : ℝ | ‖M t‖ < ‖M t₀‖ + 1} := by simp
    filter_upwards [hopen.mem_nhds hmem] with t ht μ hμ
    have hle_norm : ‖μ‖ ≤ ‖M t‖ := by
      have h1 : ‖(μ : ℂ)‖ ≤ ‖M t‖ := by
        have hmemC : (μ : ℂ) ∈ spectrum ℂ (M t) := spectrum.algebraMap_mem ℂ hμ
        exact spectrum.norm_le_norm_of_mem hmemC
      simpa using h1
    rw [Real.norm_eq_abs] at hle_norm
    have habs := abs_le.mp hle_norm
    exact ⟨by linarith, by linarith⟩
  have htr : Continuous (fun X : Matrix m m ℂ => X.trace.re) :=
    Complex.continuous_re.comp (((Matrix.traceLinearMap m ℂ ℂ).restrictScalars ℝ).continuous_of_finiteDimensional)
  exact htr.comp hsqrt_cont

theorem integral_beta0_uhlmannRootFidelity_le_universal (T : CPTPMap m n) {ρ σ : MState m}
    (hσ : σ.m.PosDef) (hTσ : (T σ).m.PosDef) :
    ∫ t : ℝ, beta0 t * uhlmannRootFidelity ρ (rotatedPetzCPTP T hσ hTσ t (T ρ)) ≤
      uhlmannRootFidelity ρ (universalPetzCPTP T hσ hTσ (T ρ)) := by
  let A_t : ℝ → Matrix m m ℂ := fun t =>
    ρ.M.sqrt.mat * rotatedPetzMap T hσ hTσ t (T ρ).m * ρ.M.sqrt.mat
  let Abar : Matrix m m ℂ :=
    ρ.M.sqrt.mat * (universalPetzCPTP T hσ hTσ (T ρ)).m * ρ.M.sqrt.mat
  have hAbar_psd : Abar.PosSemidef := by
    have h := (universalPetzCPTP T hσ hTσ (T ρ)).psd.mul_mul_conjTranspose_same ρ.M.sqrt.mat
    rwa [ρ.M.sqrt.H.eq] at h
  have hA_t_psd : ∀ t : ℝ, (A_t t).PosSemidef := fun t => by
    have h := (rotatedPetzCPTP T hσ hTσ t (T ρ)).psd.mul_mul_conjTranspose_same ρ.M.sqrt.mat
    rwa [ρ.M.sqrt.H.eq] at h
  have hint_At_entry : ∀ i j : m, Integrable (fun t : ℝ => (beta0 t : ℂ) * A_t t i j) := fun i j => by
    have hexp : (fun t : ℝ => (beta0 t : ℂ) * A_t t i j) =
        fun t : ℝ => ∑ l : m, ∑ k : m,
          (ρ.M.sqrt.mat i k * ρ.M.sqrt.mat l j) *
            ((beta0 t : ℂ) * rotatedPetzMap T hσ hTσ t (T ρ).m k l) := by
      funext t
      simp only [A_t, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hexp]
    exact integrable_finset_sum_ewr Finset.univ fun l _ =>
      integrable_finset_sum_ewr Finset.univ fun k _ =>
        (integrable_beta0_mul_rotatedPetzMap_entry T hσ hTσ (T ρ).m k l).const_mul _
  have hAbar_entry : ∀ i j : m, Abar i j = ∫ t : ℝ, (beta0 t : ℂ) * A_t t i j := fun i j => by
    change (ρ.M.sqrt.mat * universalPetzMap T hσ hTσ (T ρ).m * ρ.M.sqrt.mat) i j = _
    simp only [universalPetzMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Matrix.of_apply,
      Finset.sum_mul, Finset.mul_sum]
    have hterm : ∀ l k : m,
        ρ.M.sqrt.mat i k * (∫ t : ℝ, (beta0 t : ℂ) * rotatedPetzMap T hσ hTσ t (T ρ).m k l) *
          ρ.M.sqrt.mat l j =
        ∫ t : ℝ, (ρ.M.sqrt.mat i k * ρ.M.sqrt.mat l j) *
          ((beta0 t : ℂ) * rotatedPetzMap T hσ hTσ t (T ρ).m k l) := fun l k => by
      rw [← integral_const_mul, ← integral_mul_const]
      exact integral_congr_ae (Eventually.of_forall fun t => by ring)
    simp_rw [hterm]
    have hinner : ∀ l : m,
        (∑ k : m, ∫ t : ℝ, (ρ.M.sqrt.mat i k * ρ.M.sqrt.mat l j) *
          ((beta0 t : ℂ) * rotatedPetzMap T hσ hTσ t (T ρ).m k l)) =
        ∫ t : ℝ, ∑ k : m, (ρ.M.sqrt.mat i k * ρ.M.sqrt.mat l j) *
          ((beta0 t : ℂ) * rotatedPetzMap T hσ hTσ t (T ρ).m k l) := fun l =>
      (integral_finset_sum_ewr Finset.univ fun k _ =>
        (integrable_beta0_mul_rotatedPetzMap_entry T hσ hTσ (T ρ).m k l).const_mul _).symm
    simp_rw [hinner]
    rw [← integral_finset_sum_ewr Finset.univ fun l _ =>
      integrable_finset_sum_ewr Finset.univ fun k _ =>
        (integrable_beta0_mul_rotatedPetzMap_entry T hσ hTσ (T ρ).m k l).const_mul _]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [A_t, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
  have hint_fid : Integrable (fun t : ℝ => beta0 t * uhlmannRootFidelity ρ (rotatedPetzCPTP T hσ hTσ t (T ρ))) := by
    refine beta0_integrable.mono'
      ((beta0_continuous.mul (continuous_uhlmannRootFidelity_rotatedPetz T hσ hTσ)).aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (beta0_nonneg t) (uhlmannRootFidelity_nonneg _ _))]
    exact mul_le_of_le_one_right (beta0_nonneg t) (uhlmannRootFidelity_le_one _ _)
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let ε : ℝ := (δ / ((Fintype.card m : ℝ) + 1)) ^ 2
  have hε : 0 < ε := sq_pos_of_pos (div_pos hδ (by positivity))
  obtain ⟨S_half, S_inv_half, hH1, hH2, hinv, hS_up⟩ := trace_sqrt_eps_upper hAbar_psd hε
  let W : Matrix m m ℂ := S_inv_half * S_inv_half
  have hint_W_complex : Integrable (fun t : ℝ => (beta0 t : ℂ) * (W * A_t t).trace) := by
    have hexp : (fun t : ℝ => (beta0 t : ℂ) * (W * A_t t).trace) =
        fun t : ℝ => ∑ i : m, ∑ k : m, W i k * ((beta0 t : ℂ) * A_t t k i) := by
      funext t
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hexp]
    exact integrable_finset_sum_ewr Finset.univ fun i _ =>
      integrable_finset_sum_ewr Finset.univ fun k _ => (hint_At_entry k i).const_mul _
  have hint_W_re : Integrable (fun t : ℝ => beta0 t * (W * A_t t).trace.re) := by
    have heq : (fun t : ℝ => beta0 t * (W * A_t t).trace.re) =
        fun t : ℝ => Complex.reCLM ((beta0 t : ℂ) * (W * A_t t).trace) := by
      funext t; change _ = ((beta0 t : ℂ) * (W * A_t t).trace).re; rw [Complex.re_ofReal_mul]
    rw [heq]; exact Complex.reCLM.integrable_comp hint_W_complex
  have hW_int : (∫ t : ℝ, beta0 t * (W * A_t t).trace.re) = (W * Abar).trace.re := by
    have hC : (∫ t : ℝ, (beta0 t : ℂ) * (W * A_t t).trace) = (W * Abar).trace := by
      symm
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hAbar_entry]
      have hterm : ∀ i k : m, W i k * (∫ t : ℝ, (beta0 t : ℂ) * A_t t k i) =
          ∫ t : ℝ, W i k * ((beta0 t : ℂ) * A_t t k i) := fun i k => (integral_const_mul _ _).symm
      simp_rw [hterm]
      have hinner : ∀ i : m, (∑ k : m, ∫ t : ℝ, W i k * ((beta0 t : ℂ) * A_t t k i)) =
          ∫ t : ℝ, ∑ k : m, W i k * ((beta0 t : ℂ) * A_t t k i) := fun i =>
        (integral_finset_sum_ewr Finset.univ fun k _ => (hint_At_entry k i).const_mul _).symm
      simp_rw [hinner]
      rw [← integral_finset_sum_ewr Finset.univ (f := fun i t => ∑ k : m, W i k * ((beta0 t : ℂ) * A_t t k i))
        fun i _ => integrable_finset_sum_ewr Finset.univ fun k _ => (hint_At_entry k i).const_mul _]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    have heq : (fun t : ℝ => beta0 t * (W * A_t t).trace.re) =
        fun t : ℝ => Complex.reCLM ((beta0 t : ℂ) * (W * A_t t).trace) := by
      funext t; change _ = ((beta0 t : ℂ) * (W * A_t t).trace).re; rw [Complex.re_ofReal_mul]
    rw [heq, Complex.reCLM.integral_comp_comm hint_W_complex, hC]; rfl
  have hle_int : ∫ t : ℝ, 2 * (beta0 t * uhlmannRootFidelity ρ (rotatedPetzCPTP T hσ hTσ t (T ρ))) ≤
      ∫ t : ℝ, (beta0 t * (S_half * S_half).trace.re + beta0 t * (W * A_t t).trace.re) := by
    refine integral_mono (hint_fid.const_mul 2) ((beta0_integrable.mul_const _).add hint_W_re) fun t => ?_
    have hvar := trace_sqrt_variational_le (hA_t_psd t) hH1 hH2 hinv
    have hmul := mul_le_mul_of_nonneg_left hvar (beta0_nonneg t)
    change 2 * (beta0 t * (CFC.sqrt (A_t t)).trace.re) ≤ _
    linarith
  rw [integral_const_mul, integral_add (beta0_integrable.mul_const _) hint_W_re,
    integral_mul_const, integral_beta0, one_mul, hW_int] at hle_int
  have hsqrt_eps : Real.sqrt ε = δ / ((Fintype.card m : ℝ) + 1) :=
    Real.sqrt_sq (div_pos hδ (by positivity)).le
  have herr : (Fintype.card m : ℝ) * Real.sqrt ε ≤ 2 * δ := by
    rw [hsqrt_eps]
    have hden : (0 : ℝ) < (Fintype.card m : ℝ) + 1 := by positivity
    have hle1 : (Fintype.card m : ℝ) / ((Fintype.card m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hden]; linarith
    have hmul : (Fintype.card m : ℝ) * (δ / ((Fintype.card m : ℝ) + 1)) =
        ((Fintype.card m : ℝ) / ((Fintype.card m : ℝ) + 1)) * δ := by ring
    rw [hmul]; nlinarith
  change ∫ t : ℝ, beta0 t * uhlmannRootFidelity ρ (rotatedPetzCPTP T hσ hTσ t (T ρ)) ≤
    (CFC.sqrt Abar).trace.re + δ
  linarith

def betaTheta (θ t : ℝ) : ℝ :=
  Real.sin (Real.pi * θ) / (2 * (Real.cosh (Real.pi * t) + Real.cos (Real.pi * θ)))

def alphaTheta (θ t : ℝ) : ℝ :=
  betaTheta (1 - θ) t

private lemma betaTheta_denom_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (t : ℝ) :
    0 < Real.cosh (Real.pi * t) + Real.cos (Real.pi * θ) := by
  have hcos_lt : -1 < Real.cos (Real.pi * θ) := by
    have hsin : 0 < Real.sin (Real.pi * θ) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0) (by nlinarith [Real.pi_pos])
    have hsq := Real.sin_sq_add_cos_sq (Real.pi * θ)
    have hlt1 : Real.cos (Real.pi * θ) ^ 2 < 1 := by nlinarith
    nlinarith [sq_nonneg (Real.cos (Real.pi * θ) + 1)]
  linarith [Real.one_le_cosh (Real.pi * t)]

theorem betaTheta_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (t : ℝ) :
    0 < betaTheta θ t := by
  have hsin : 0 < Real.sin (Real.pi * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0) (by nlinarith [Real.pi_pos])
  unfold betaTheta
  exact div_pos hsin (by linarith [betaTheta_denom_pos h0 h1 t])

theorem betaTheta_continuous {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    Continuous (betaTheta θ) := by
  unfold betaTheta
  refine continuous_const.div
    (continuous_const.mul ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).add continuous_const)) ?_
  intro t
  change 2 * (Real.cosh (Real.pi * t) + Real.cos (Real.pi * θ)) ≠ 0
  exact ne_of_gt (mul_pos two_pos (betaTheta_denom_pos h0 h1 t))

private lemma alphaTheta_eq {θ : ℝ} (t : ℝ) :
    alphaTheta θ t = Real.sin (Real.pi * θ) / (2 * (Real.cosh (Real.pi * t) - Real.cos (Real.pi * θ))) := by
  unfold alphaTheta betaTheta
  have harg : Real.pi * (1 - θ) = Real.pi - Real.pi * θ := by ring
  rw [harg, Real.sin_pi_sub, Real.cos_pi_sub]
  ring

private lemma betaTheta_antideriv_hasDerivAt {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (t : ℝ) :
    HasDerivAt
      (fun x : ℝ => Real.arctan ((Real.exp (Real.pi * x) + Real.cos (Real.pi * θ)) / Real.sin (Real.pi * θ)) / Real.pi)
      (betaTheta θ t) t := by
  have hsin : 0 < Real.sin (Real.pi * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0) (by nlinarith [Real.pi_pos])
  have hu : HasDerivAt (fun x : ℝ => (Real.exp (Real.pi * x) + Real.cos (Real.pi * θ)) / Real.sin (Real.pi * θ))
      ((Real.exp (Real.pi * t) * Real.pi) / Real.sin (Real.pi * θ)) t := by
    have h1' : HasDerivAt (fun x : ℝ => Real.pi * x) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    have h2' : HasDerivAt (fun x : ℝ => Real.exp (Real.pi * x) + Real.cos (Real.pi * θ))
        (Real.exp (Real.pi * t) * Real.pi) t :=
      h1'.exp.add_const (Real.cos (Real.pi * θ))
    exact h2'.div_const (Real.sin (Real.pi * θ))
  have hatan := (Real.hasDerivAt_arctan _).comp t hu
  have hdiv := hatan.div_const Real.pi
  refine hdiv.congr_deriv ?_
  have hcosh : Real.cosh (Real.pi * t) =
      (Real.exp (Real.pi * t) + (Real.exp (Real.pi * t))⁻¹) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg]
  have hpyth : Real.sin (Real.pi * θ) ^ 2 = 1 - Real.cos (Real.pi * θ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (Real.pi * θ)]
  have hexp_ne : Real.exp (Real.pi * t) ≠ 0 := (Real.exp_pos (Real.pi * t)).ne'
  have hden1 : 1 + ((Real.exp (Real.pi * t) + Real.cos (Real.pi * θ)) / Real.sin (Real.pi * θ)) ^ 2 ≠ 0 := by
    positivity
  have hden2 : 2 * (Real.cosh (Real.pi * t) + Real.cos (Real.pi * θ)) ≠ 0 :=
    (mul_pos two_pos (betaTheta_denom_pos h0 h1 t)).ne'
  have h1' : 1 + ((Real.exp (Real.pi * t) + Real.cos (Real.pi * θ)) / Real.sin (Real.pi * θ)) ^ 2 =
      (Real.exp (Real.pi * t) ^ 2 + 2 * Real.cos (Real.pi * θ) * Real.exp (Real.pi * t) + 1) /
        Real.sin (Real.pi * θ) ^ 2 := by
    field_simp [hsin.ne']
    rw [hpyth]
    ring
  have h2' : 2 * (Real.cosh (Real.pi * t) + Real.cos (Real.pi * θ)) =
      (Real.exp (Real.pi * t) ^ 2 + 2 * Real.cos (Real.pi * θ) * Real.exp (Real.pi * t) + 1) /
        Real.exp (Real.pi * t) := by
    rw [hcosh]
    field_simp [hexp_ne]
    ring
  have hnum_ne : Real.exp (Real.pi * t) ^ 2 + 2 * Real.cos (Real.pi * θ) * Real.exp (Real.pi * t) + 1 ≠ 0 := by
    intro h0'
    rw [h0', zero_div] at h2'
    exact hden2 h2'
  unfold betaTheta
  rw [h1', h2']
  field_simp [hsin.ne', Real.pi_pos.ne', hexp_ne, hnum_ne]

theorem betaTheta_integrable {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    Integrable (betaTheta θ) :=
  integrable_of_nonneg_hasDerivAt_bounded (L := -(1 / 2)) (U := 1 / 2)
    (betaTheta_continuous h0 h1) (fun t => (betaTheta_pos h0 h1 t).le)
    (betaTheta_antideriv_hasDerivAt h0 h1)
    (fun t => by
      have hlt := Real.neg_pi_div_two_lt_arctan ((Real.exp (Real.pi * t) + Real.cos (Real.pi * θ)) / Real.sin (Real.pi * θ))
      have hdiv : -(Real.pi / 2) / Real.pi ≤
          Real.arctan ((Real.exp (Real.pi * t) + Real.cos (Real.pi * θ)) / Real.sin (Real.pi * θ)) / Real.pi :=
        div_le_div_of_nonneg_right hlt.le Real.pi_pos.le
      have hval : -(Real.pi / 2) / Real.pi = -(1 / 2) := by
        rw [neg_div, div_div, mul_comm 2 Real.pi, ← div_div, div_self Real.pi_pos.ne']
      linarith)
    (fun t => by
      have hlt := Real.arctan_lt_pi_div_two ((Real.exp (Real.pi * t) + Real.cos (Real.pi * θ)) / Real.sin (Real.pi * θ))
      have hdiv : Real.arctan ((Real.exp (Real.pi * t) + Real.cos (Real.pi * θ)) / Real.sin (Real.pi * θ)) / Real.pi ≤
          (Real.pi / 2) / Real.pi :=
        div_le_div_of_nonneg_right hlt.le Real.pi_pos.le
      have hval : (Real.pi / 2) / Real.pi = 1 / 2 := by
        rw [div_div, mul_comm 2 Real.pi, ← div_div, div_self Real.pi_pos.ne']
      linarith)

theorem integral_betaTheta {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    ∫ t : ℝ, betaTheta θ t = θ := by
  have hsin : 0 < Real.sin (Real.pi * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0) (by nlinarith [Real.pi_pos])
  have htop : Tendsto
      (fun x : ℝ => Real.arctan ((Real.exp (Real.pi * x) + Real.cos (Real.pi * θ)) / Real.sin (Real.pi * θ)) / Real.pi)
      atTop (𝓝 ((Real.pi / 2) / Real.pi)) := by
    have h1' : Tendsto (fun x : ℝ => Real.exp (Real.pi * x)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop Real.pi_pos tendsto_id)
    have h2' : Tendsto (fun x : ℝ => (Real.exp (Real.pi * x) + Real.cos (Real.pi * θ)) / Real.sin (Real.pi * θ))
        atTop atTop :=
      (Filter.tendsto_atTop_add_const_right _ _ h1').atTop_div_const hsin
    exact ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h2').div_const Real.pi
  have hbot : Tendsto
      (fun x : ℝ => Real.arctan ((Real.exp (Real.pi * x) + Real.cos (Real.pi * θ)) / Real.sin (Real.pi * θ)) / Real.pi)
      atBot (𝓝 (Real.arctan (Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ)) / Real.pi)) := by
    have h1' : Tendsto (fun x : ℝ => Real.exp (Real.pi * x)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atBot Real.pi_pos tendsto_id)
    have h2' : Tendsto (fun x : ℝ => (Real.exp (Real.pi * x) + Real.cos (Real.pi * θ)) / Real.sin (Real.pi * θ))
        atBot (𝓝 (Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ))) := by
      simpa only [zero_add] using (h1'.add tendsto_const_nhds).div_const (Real.sin (Real.pi * θ))
    exact ((Real.continuous_arctan.continuousAt.tendsto).comp h2').div_const Real.pi
  have hint := integral_of_hasDerivAt_of_tendsto (betaTheta_antideriv_hasDerivAt h0 h1)
    (betaTheta_integrable h0 h1) hbot htop
  have hcot : Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ) =
      Real.tan (Real.pi / 2 - Real.pi * θ) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  have hatan_val : Real.arctan (Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ)) =
      Real.pi / 2 - Real.pi * θ := by
    rw [hcot]
    exact Real.arctan_tan (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  rw [hint, hatan_val]
  field_simp [Real.pi_pos.ne']
  ring

theorem integral_alphaTheta {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    ∫ t : ℝ, alphaTheta θ t = 1 - θ :=
  integral_betaTheta (by linarith) (by linarith)

private def stripPoissonKernel (θ : ℝ) (w : ℂ) : ℂ :=
  (Complex.I * (Real.sin (Real.pi * θ) : ℂ)) /
    (2 * (Complex.cos ((Real.pi : ℂ) * w) - (Real.cos (Real.pi * θ) : ℂ)))

private lemma cos_pi_sub_cos_ne_zero {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1)
    {w : ℂ} (hw0 : 0 ≤ w.re) (hw1 : w.re ≤ 1) (hne : w ≠ (θ : ℂ)) :
    Complex.cos ((Real.pi : ℂ) * w) - (Real.cos (Real.pi * θ) : ℂ) ≠ 0 := by
  intro heq
  have hcos : Complex.cos ((Real.pi : ℂ) * w) = Complex.cos ((Real.pi : ℂ) * (θ : ℂ)) := by
    have h1' : (Real.cos (Real.pi * θ) : ℂ) = Complex.cos ((Real.pi : ℂ) * (θ : ℂ)) := by
      rw [← Complex.ofReal_mul, Complex.ofReal_cos]
    rw [← h1']
    exact sub_eq_zero.mp heq
  have hsub : Complex.cos ((Real.pi : ℂ) * w) - Complex.cos ((Real.pi : ℂ) * (θ : ℂ)) = 0 :=
    sub_eq_zero.mpr hcos
  rw [Complex.cos_sub_cos] at hsub
  have hprod : Complex.sin (((Real.pi : ℂ) * w + (Real.pi : ℂ) * (θ : ℂ)) / 2) = 0 ∨
      Complex.sin (((Real.pi : ℂ) * w - (Real.pi : ℂ) * (θ : ℂ)) / 2) = 0 := by
    have h2 : (-2 : ℂ) ≠ 0 := by norm_num
    rcases mul_eq_zero.mp hsub with hL | hR
    · left; exact (mul_eq_zero.mp hL).resolve_left h2
    · right; exact hR
  rcases hprod with hplus | hminus
  · rw [Complex.sin_eq_zero_iff] at hplus
    rcases hplus with ⟨k, hk⟩
    have hw_eq : w + (θ : ℂ) = 2 * (k : ℂ) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      have h1' : (Real.pi : ℂ) * (w + (θ : ℂ)) = (Real.pi : ℂ) * (2 * (k : ℂ)) := by
        linear_combination 2 * hk
      exact mul_left_cancel₀ hpi h1'
    have hre := congrArg Complex.re hw_eq
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
      Complex.intCast_re, Complex.im_ofNat, Complex.intCast_im, mul_zero, sub_zero] at hre
    have hk_le : k ≤ 0 ∨ 1 ≤ k := by omega
    rcases hk_le with hk0 | hk1
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      linarith
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
  · rw [Complex.sin_eq_zero_iff] at hminus
    rcases hminus with ⟨k, hk⟩
    have hw_eq : w - (θ : ℂ) = 2 * (k : ℂ) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      have h1' : (Real.pi : ℂ) * (w - (θ : ℂ)) = (Real.pi : ℂ) * (2 * (k : ℂ)) := by
        linear_combination 2 * hk
      exact mul_left_cancel₀ hpi h1'
    have hre := congrArg Complex.re hw_eq
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
      Complex.intCast_re, Complex.im_ofNat, Complex.intCast_im, mul_zero, sub_zero] at hre
    have hk0 : k = 0 := by
      by_contra hkne
      have : k ≤ -1 ∨ 1 ≤ k := by omega
      rcases this with hkm | hkp
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast hkm
        linarith
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkp
        linarith
    subst hk0
    simp only [Int.cast_zero, mul_zero] at hw_eq
    exact hne (sub_eq_zero.mp hw_eq)

private lemma norm_cos_ge_sinh_abs (z : ℂ) :
    Real.sinh |z.im| ≤ ‖Complex.cos z‖ := by
  have hcos : Complex.cos z = (Complex.exp (z * Complex.I) + Complex.exp (-(z * Complex.I))) / 2 := by
    rw [Complex.cos, neg_mul]
  rw [hcos, norm_div, Complex.norm_ofNat]
  have h1 : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by
    rw [Complex.norm_exp]; simp
  have h2 : ‖Complex.exp (-(z * Complex.I))‖ = Real.exp z.im := by
    rw [Complex.norm_exp]; simp
  have htri1 : Real.exp z.im - Real.exp (-z.im) ≤ ‖Complex.exp (z * Complex.I) + Complex.exp (-(z * Complex.I))‖ := by
    have h := norm_sub_norm_le (Complex.exp (-(z * Complex.I))) (-Complex.exp (z * Complex.I))
    rw [sub_neg_eq_add, add_comm, norm_neg, h1, h2] at h
    exact h
  have htri2 : Real.exp (-z.im) - Real.exp z.im ≤ ‖Complex.exp (z * Complex.I) + Complex.exp (-(z * Complex.I))‖ := by
    have h := norm_sub_norm_le (Complex.exp (z * Complex.I)) (-Complex.exp (-(z * Complex.I)))
    rw [sub_neg_eq_add, norm_neg, h1, h2] at h
    exact h
  rw [Real.sinh_eq]
  rcases le_total 0 z.im with him | him
  · rw [abs_of_nonneg him]; linarith
  · rw [abs_of_nonpos him, neg_neg]; linarith

theorem holomorphic_strip_poisson_eq {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1)
    {h : ℂ → ℂ} (h_diff : Differentiable ℂ h)
    (h_bdd : BddAbove ((norm ∘ h) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1)) :
    h (θ : ℂ) =
      (∫ y : ℝ, (alphaTheta θ y : ℂ) * h (Complex.I * (y : ℂ))) +
      (∫ y : ℝ, (betaTheta θ y : ℂ) * h (1 + Complex.I * (y : ℂ))) := by
  obtain ⟨M₀, hM₀⟩ := h_bdd
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM_le : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖h z‖ ≤ M := fun z hz0 hz1 =>
    (hM₀ ⟨z, ⟨hz0, hz1⟩, rfl⟩).trans (le_max_left _ _)
  have hsin : 0 < Real.sin (Real.pi * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0) (by nlinarith [Real.pi_pos])
  let F : ℂ → ℂ := fun w =>
    if w = (θ : ℂ) then (-Complex.I / (2 * (Real.pi : ℂ))) * deriv h (θ : ℂ)
    else stripPoissonKernel θ w * (h w - h (θ : ℂ))
  have hF_cont_at_theta : ContinuousAt F (θ : ℂ) := by
    rw [continuousAt_iff_punctured_nhds]
    have hslope_h : Tendsto (fun w : ℂ => (h w - h (θ : ℂ)) / (w - (θ : ℂ)))
        (𝓝[≠] (θ : ℂ)) (𝓝 (deriv h (θ : ℂ))) := by
      have hs := hasDerivAt_iff_tendsto_slope.mp (h_diff (θ : ℂ)).hasDerivAt
      refine hs.congr fun w => ?_
      rw [slope_def_field]
    have hcos_deriv : HasDerivAt (fun w : ℂ => Complex.cos ((Real.pi : ℂ) * w))
        (-((Real.pi : ℂ) * (Real.sin (Real.pi * θ) : ℂ))) (θ : ℂ) := by
      have h1' : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) * w) (Real.pi : ℂ) (θ : ℂ) := by
        simpa using (hasDerivAt_id (θ : ℂ)).const_mul (Real.pi : ℂ)
      have h2' := (Complex.hasDerivAt_cos ((Real.pi : ℂ) * (θ : ℂ))).comp (θ : ℂ) h1'
      refine h2'.congr_deriv ?_
      rw [← Complex.ofReal_mul, Complex.ofReal_sin]; ring
    have hslope_cos : Tendsto
        (fun w : ℂ => (Complex.cos ((Real.pi : ℂ) * w) - (Real.cos (Real.pi * θ) : ℂ)) / (w - (θ : ℂ)))
        (𝓝[≠] (θ : ℂ)) (𝓝 (-((Real.pi : ℂ) * (Real.sin (Real.pi * θ) : ℂ)))) := by
      have hs := hasDerivAt_iff_tendsto_slope.mp hcos_deriv
      have hcos_at : Complex.cos ((Real.pi : ℂ) * (θ : ℂ)) = (Real.cos (Real.pi * θ) : ℂ) := by
        rw [← Complex.ofReal_mul, Complex.ofReal_cos]
      refine hs.congr fun w => ?_
      rw [slope_def_field, hcos_at]
    have hne_lim : -((Real.pi : ℂ) * (Real.sin (Real.pi * θ) : ℂ)) ≠ 0 := by
      exact neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
        (Complex.ofReal_ne_zero.mpr hsin.ne'))
    have hprod := (tendsto_const_nhds (x := (Complex.I * (Real.sin (Real.pi * θ) : ℂ)) / 2)).mul
      ((hslope_cos.inv₀ hne_lim).mul hslope_h)
    have hlim_eq : ((Complex.I * (Real.sin (Real.pi * θ) : ℂ)) / 2) *
        ((-((Real.pi : ℂ) * (Real.sin (Real.pi * θ) : ℂ)))⁻¹ * deriv h (θ : ℂ)) = F (θ : ℂ) := by
      simp only [F, ↓reduceIte]
      have hsinC : (Real.sin (Real.pi * θ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin.ne'
      have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      field_simp [hsinC, hpiC]
    rw [hlim_eq] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hwne : w ≠ (θ : ℂ) := hw
    have hwsub : w - (θ : ℂ) ≠ 0 := sub_ne_zero.mpr hwne
    simp only [F, hwne, ↓reduceIte, stripPoissonKernel]
    field_simp [hwsub]
  have hF_rect_zero : ∀ R : ℝ, 1 ≤ R →
      (((∫ x in (0 : ℝ)..1, F (↑x + ↑(-R) * Complex.I)) -
        ∫ x in (0 : ℝ)..1, F (↑x + ↑R * Complex.I)) +
        Complex.I • ∫ y in (-R)..R, F (↑(1 : ℝ) + ↑y * Complex.I)) -
        Complex.I • ∫ y in (-R)..R, F (↑(0 : ℝ) + ↑y * Complex.I) = 0 := by
    intro R hR
    let z : ℂ := Complex.ofReal 0 + Complex.ofReal (-R) * Complex.I
    let w : ℂ := Complex.ofReal 1 + Complex.ofReal R * Complex.I
    have hz_re : z.re = 0 := by simp [z]
    have hz_im : z.im = -R := by simp [z]
    have hw_re : w.re = 1 := by simp [w]
    have hw_im : w.im = R := by simp [w]
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      F z w {(θ : ℂ)} (Set.countable_singleton _)
      (by
        intro u hu
        by_cases huθ : u = (θ : ℂ)
        · subst huθ; exact hF_cont_at_theta.continuousWithinAt
        · have hu_re0 : 0 ≤ u.re := by
            have := hu.1; rw [hz_re, hw_re, Set.uIcc_of_le zero_le_one] at this; exact this.1
          have hu_re1 : u.re ≤ 1 := by
            have := hu.1; rw [hz_re, hw_re, Set.uIcc_of_le zero_le_one] at this; exact this.2
          have hden : 2 * (Complex.cos ((Real.pi : ℂ) * u) - (Real.cos (Real.pi * θ) : ℂ)) ≠ 0 :=
            mul_ne_zero two_ne_zero (cos_pi_sub_cos_ne_zero h0 h1 hu_re0 hu_re1 huθ)
          have hcont_raw : ContinuousAt (fun v => stripPoissonKernel θ v * (h v - h (θ : ℂ))) u := by
            refine (continuousAt_const.div
              (continuousAt_const.mul ((Complex.continuous_cos.continuousAt.comp
                (continuousAt_const.mul continuousAt_id)).sub continuousAt_const)) hden).mul
              ((h_diff.continuous.continuousAt).sub continuousAt_const)
          have heq_nhds : F =ᶠ[𝓝 u] fun v => stripPoissonKernel θ v * (h v - h (θ : ℂ)) := by
            filter_upwards [isOpen_ne.mem_nhds huθ] with v hv
            simp [F, hv]
          exact (hcont_raw.congr heq_nhds.symm).continuousWithinAt)
      (by
        intro u hu
        have huθ : u ≠ (θ : ℂ) := hu.2
        have hu_re0 : 0 ≤ u.re := by
          have := hu.1.1; rw [hz_re, hw_re, min_eq_left zero_le_one] at this; exact this.1.le
        have hu_re1 : u.re ≤ 1 := by
          have := hu.1.1; rw [hz_re, hw_re, max_eq_right zero_le_one] at this; exact this.2.le
        have hden : 2 * (Complex.cos ((Real.pi : ℂ) * u) - (Real.cos (Real.pi * θ) : ℂ)) ≠ 0 :=
          mul_ne_zero two_ne_zero (cos_pi_sub_cos_ne_zero h0 h1 hu_re0 hu_re1 huθ)
        have hdiff_raw : DifferentiableAt ℂ (fun v => stripPoissonKernel θ v * (h v - h (θ : ℂ))) u := by
          refine ((differentiableAt_const _).div
            ((differentiableAt_const _).mul
              (((Complex.differentiable_cos.differentiableAt.comp u
                ((differentiableAt_const _).mul differentiableAt_id)).sub
                  (differentiableAt_const _)))) hden).mul
            ((h_diff u).sub (differentiableAt_const _))
        have heq_nhds : F =ᶠ[𝓝 u] fun v => stripPoissonKernel θ v * (h v - h (θ : ℂ)) := by
          filter_upwards [isOpen_ne.mem_nhds huθ] with v hv
          simp [F, hv]
        exact hdiff_raw.congr_of_eventuallyEq heq_nhds)
    simpa only [hz_re, hz_im, hw_re, hw_im] using hrect
  have hRight_edge : ∀ y : ℝ,
      Complex.I • F (↑(1 : ℝ) + ↑y * Complex.I) =
        (betaTheta θ y : ℂ) * (h (1 + Complex.I * (y : ℂ)) - h (θ : ℂ)) := fun y => by
    have hne : (↑(1 : ℝ) + ↑y * Complex.I : ℂ) ≠ (θ : ℂ) := fun heq => by
      have := congrArg Complex.re heq
      simp at this; linarith
    simp only [F, hne, ↓reduceIte, stripPoissonKernel, smul_eq_mul]
    have harg : (Real.pi : ℂ) * ((1 : ℂ) + (y : ℂ) * Complex.I) =
        ((Real.pi * y : ℝ) : ℂ) * Complex.I + (Real.pi : ℂ) := by push_cast; ring
    have hcos1 : Complex.cos ((Real.pi : ℂ) * ((1 : ℂ) + (y : ℂ) * Complex.I)) =
        -(Real.cosh (Real.pi * y) : ℂ) := by
      rw [harg, Complex.cos_add_pi, Complex.cos_mul_I, Complex.ofReal_cosh]
    simp only [Complex.ofReal_one, hcos1]
    have harg_h : (1 : ℂ) + (y : ℂ) * Complex.I = 1 + Complex.I * (y : ℂ) := by ring
    rw [harg_h]
    unfold betaTheta
    push_cast
    have hden_eq : (2 : ℂ) * (-Complex.cosh ((Real.pi : ℂ) * (y : ℂ)) - Complex.cos ((Real.pi : ℂ) * (θ : ℂ))) =
        -(2 * (Complex.cosh ((Real.pi : ℂ) * (y : ℂ)) + Complex.cos ((Real.pi : ℂ) * (θ : ℂ)))) := by ring
    rw [hden_eq, div_neg, neg_mul, mul_neg, ← mul_assoc, mul_div_assoc', ← mul_assoc, Complex.I_mul_I]
    ring
  have hLeft_edge : ∀ y : ℝ,
      -(Complex.I • F (↑(0 : ℝ) + ↑y * Complex.I)) =
        (alphaTheta θ y : ℂ) * (h (Complex.I * (y : ℂ)) - h (θ : ℂ)) := fun y => by
    simp only [Complex.ofReal_zero, zero_add]
    have hne : ((y : ℂ) * Complex.I : ℂ) ≠ (θ : ℂ) := fun heq => by
      have := congrArg Complex.re heq
      simp at this; linarith
    simp only [F, hne, ↓reduceIte, stripPoissonKernel, smul_eq_mul]
    have harg : (Real.pi : ℂ) * ((y : ℂ) * Complex.I) = ((Real.pi * y : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hcos0 : Complex.cos ((Real.pi : ℂ) * ((y : ℂ) * Complex.I)) = (Real.cosh (Real.pi * y) : ℂ) := by
      rw [harg, Complex.cos_mul_I, Complex.ofReal_cosh]
    rw [hcos0, alphaTheta_eq]
    have harg_h : (y : ℂ) * Complex.I = Complex.I * (y : ℂ) := by ring
    rw [harg_h]
    push_cast
    rw [← mul_assoc, mul_div_assoc', ← mul_assoc, Complex.I_mul_I]
    ring
  have hHoriz_tendsto : ∀ s : ℝ, s = 1 ∨ s = -1 →
      Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..1, F (↑x + ↑(s * R) * Complex.I)) atTop (𝓝 0) := by
    intro s hs
    have habs_s : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hbound : ∀ᶠ R : ℝ in atTop,
        ‖∫ x in (0 : ℝ)..1, F (↑x + ↑(s * R) * Complex.I)‖ ≤
          (2 * M) / (2 * (Real.sinh (Real.pi * R) - 1)) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hsinh_gt1 : 1 < Real.sinh (Real.pi * R) := by
        have hpiR : 3 ≤ Real.pi * R := by nlinarith [Real.pi_gt_three]
        have hexp_ge : 4 ≤ Real.exp (Real.pi * R) := by
          calc (4 : ℝ) = 1 + 3 := by norm_num
            _ ≤ 1 + Real.pi * R := by linarith
            _ ≤ Real.exp (Real.pi * R) := by linarith [Real.add_one_le_exp (Real.pi * R)]
        have hexp_neg : Real.exp (-(Real.pi * R)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith)
        rw [Real.sinh_eq]
        linarith
      have hden_pos : 0 < 2 * (Real.sinh (Real.pi * R) - 1) := by linarith
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (2 * M) / (2 * (Real.sinh (Real.pi * R) - 1)))
        fun x hx => ?_).trans (by simp [abs_of_nonneg (show (0 : ℝ) ≤ 1 - 0 by norm_num)])
      rw [Set.uIoc_of_le zero_le_one] at hx
      let w : ℂ := ↑x + ↑(s * R) * Complex.I
      have hwne : w ≠ (θ : ℂ) := fun heq => by
        have him := congrArg Complex.im heq
        simp only [w, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at him
        have hne0 : s * R ≠ 0 := by rcases hs with rfl | rfl <;> linarith
        exact hne0 him
      have hF_eq : F w = stripPoissonKernel θ w * (h w - h (θ : ℂ)) := if_neg hwne
      rw [hF_eq, norm_mul, stripPoissonKernel, norm_div]
      have hnum1 : ‖Complex.I * (Real.sin (Real.pi * θ) : ℂ)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact Real.abs_sin_le_one _
      have hnum2 : ‖h w - h (θ : ℂ)‖ ≤ 2 * M := by
        have h1' : ‖h w‖ ≤ M := hM_le w (by simp [w]; exact hx.1.le) (by simp [w]; exact hx.2)
        have h2' : ‖h (θ : ℂ)‖ ≤ M := hM_le (θ : ℂ) (by simp [h0.le]) (by simp [h1.le])
        exact (norm_sub_le _ _).trans (by linarith)
      have hden_ge : 2 * (Real.sinh (Real.pi * R) - 1) ≤
          ‖(2 : ℂ) * (Complex.cos ((Real.pi : ℂ) * w) - (Real.cos (Real.pi * θ) : ℂ))‖ := by
        rw [norm_mul, Complex.norm_ofNat]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have h1' := norm_cos_ge_sinh_abs ((Real.pi : ℂ) * w)
        have him_w : ((Real.pi : ℂ) * w).im = Real.pi * (s * R) := by
          simp [w]
        rw [him_w, abs_mul, abs_mul, abs_of_pos Real.pi_pos, habs_s, one_mul,
          abs_of_pos (by linarith : 0 < R)] at h1'
        have h2' : ‖(Real.cos (Real.pi * θ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
        have htri := norm_sub_norm_le (Complex.cos ((Real.pi : ℂ) * w)) (Real.cos (Real.pi * θ) : ℂ)
        linarith
      calc ‖Complex.I * (Real.sin (Real.pi * θ) : ℂ)‖ /
              ‖(2 : ℂ) * (Complex.cos ((Real.pi : ℂ) * w) - (Real.cos (Real.pi * θ) : ℂ))‖ *
              ‖h w - h (θ : ℂ)‖
          ≤ 1 / (2 * (Real.sinh (Real.pi * R) - 1)) * (2 * M) := by
            refine mul_le_mul (div_le_div₀ zero_le_one hnum1 hden_pos hden_ge) hnum2
              (norm_nonneg _) (by positivity)
        _ = (2 * M) / (2 * (Real.sinh (Real.pi * R) - 1)) := by ring
    have hlim_rhs : Tendsto (fun R : ℝ => (2 * M) / (2 * (Real.sinh (Real.pi * R) - 1))) atTop (𝓝 0) := by
      have hsinh_top : Tendsto (fun R : ℝ => Real.sinh (Real.pi * R)) atTop atTop := by
        have h1' : Tendsto (fun R : ℝ => Real.exp (Real.pi * R)) atTop atTop :=
          Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop Real.pi_pos tendsto_id)
        have h2' : Tendsto (fun R : ℝ => -Real.exp (-(Real.pi * R))) atTop (𝓝 (-0)) :=
          (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
            (Filter.Tendsto.const_mul_atTop Real.pi_pos tendsto_id))).neg
        have h3' : Tendsto (fun R : ℝ => (Real.exp (Real.pi * R) + -Real.exp (-(Real.pi * R))) / 2) atTop atTop :=
          (h1'.atTop_add h2').atTop_div_const two_pos
        simpa [Real.sinh_eq, sub_eq_add_neg] using h3'
      have hden_top : Tendsto (fun R : ℝ => 2 * (Real.sinh (Real.pi * R) - 1)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop two_pos (Filter.tendsto_atTop_add_const_right _ (-1) hsinh_top)
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := 2 * M)).mul (tendsto_inv_atTop_zero.comp hden_top)
    exact squeeze_zero_norm' hbound hlim_rhs
  have hint_beta_h : Integrable (fun y : ℝ => (betaTheta θ y : ℂ) * (h (1 + Complex.I * (y : ℂ)) - h (θ : ℂ))) := by
    refine ((betaTheta_integrable h0 h1).const_mul (2 * M)).mono'
      (((Complex.continuous_ofReal.comp (betaTheta_continuous h0 h1)).mul
        ((h_diff.continuous.comp (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))).sub
          continuous_const)).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (betaTheta_pos h0 h1 y).le, mul_comm]
    have h1' : ‖h (1 + Complex.I * (y : ℂ))‖ ≤ M := hM_le _ (by simp) (by simp)
    have h2' : ‖h (θ : ℂ)‖ ≤ M := hM_le _ (by simp [h0.le]) (by simp [h1.le])
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by linarith)) (betaTheta_pos h0 h1 y).le
  have hint_alpha_h : Integrable (fun y : ℝ => (alphaTheta θ y : ℂ) * (h (Complex.I * (y : ℂ)) - h (θ : ℂ))) := by
    have hcont_a : Continuous (alphaTheta θ) := betaTheta_continuous (by linarith) (by linarith)
    have hint_a : Integrable (alphaTheta θ) := betaTheta_integrable (by linarith) (by linarith)
    refine (hint_a.const_mul (2 * M)).mono'
      (((Complex.continuous_ofReal.comp hcont_a).mul
        ((h_diff.continuous.comp (continuous_const.mul Complex.continuous_ofReal)).sub
          continuous_const)).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    have ha_nn : 0 ≤ alphaTheta θ y := (betaTheta_pos (by linarith) (by linarith) y).le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha_nn, mul_comm]
    have h1' : ‖h (Complex.I * (y : ℂ))‖ ≤ M := hM_le _ (by simp) (by simp)
    have h2' : ‖h (θ : ℂ)‖ ≤ M := hM_le _ (by simp [h0.le]) (by simp [h1.le])
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by linarith)) ha_nn
  have hlim_sum : Tendsto (fun R : ℝ =>
      (((∫ x in (0 : ℝ)..1, F (↑x + ↑(-R) * Complex.I)) -
        ∫ x in (0 : ℝ)..1, F (↑x + ↑R * Complex.I)) +
        Complex.I • ∫ y in (-R)..R, F (↑(1 : ℝ) + ↑y * Complex.I)) -
        Complex.I • ∫ y in (-R)..R, F (↑(0 : ℝ) + ↑y * Complex.I)) atTop
      (𝓝 ((0 - 0) +
        (∫ y : ℝ, (betaTheta θ y : ℂ) * (h (1 + Complex.I * (y : ℂ)) - h (θ : ℂ))) +
        (∫ y : ℝ, (alphaTheta θ y : ℂ) * (h (Complex.I * (y : ℂ)) - h (θ : ℂ))))) := by
    have h1' : Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..1, F (↑x + ↑(-R) * Complex.I)) atTop (𝓝 0) := by
      simpa using hHoriz_tendsto (-1) (Or.inr rfl)
    have h2' : Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..1, F (↑x + ↑R * Complex.I)) atTop (𝓝 0) := by
      simpa using hHoriz_tendsto 1 (Or.inl rfl)
    have h3' : Tendsto (fun R : ℝ => Complex.I • ∫ y in (-R)..R, F (↑(1 : ℝ) + ↑y * Complex.I)) atTop
        (𝓝 (∫ y : ℝ, (betaTheta θ y : ℂ) * (h (1 + Complex.I * (y : ℂ)) - h (θ : ℂ)))) := by
      have heq : (fun R : ℝ => Complex.I • ∫ y in (-R)..R, F (↑(1 : ℝ) + ↑y * Complex.I)) =
          fun R : ℝ => ∫ y in (-R)..R, (betaTheta θ y : ℂ) * (h (1 + Complex.I * (y : ℂ)) - h (θ : ℂ)) := by
        funext R
        rw [← intervalIntegral.integral_smul]
        exact intervalIntegral.integral_congr fun y _ => hRight_edge y
      rw [heq]
      exact intervalIntegral_tendsto_integral hint_beta_h tendsto_neg_atTop_atBot tendsto_id
    have h4' : Tendsto (fun R : ℝ => -(Complex.I • ∫ y in (-R)..R, F (↑(0 : ℝ) + ↑y * Complex.I))) atTop
        (𝓝 (∫ y : ℝ, (alphaTheta θ y : ℂ) * (h (Complex.I * (y : ℂ)) - h (θ : ℂ)))) := by
      have heq : (fun R : ℝ => -(Complex.I • ∫ y in (-R)..R, F (↑(0 : ℝ) + ↑y * Complex.I))) =
          fun R : ℝ => ∫ y in (-R)..R, (alphaTheta θ y : ℂ) * (h (Complex.I * (y : ℂ)) - h (θ : ℂ)) := by
        funext R
        rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun y _ => hLeft_edge y
      rw [heq]
      exact intervalIntegral_tendsto_integral hint_alpha_h tendsto_neg_atTop_atBot tendsto_id
    have hsum := ((h1'.sub h2').add h3').add h4'
    refine hsum.congr fun R => by ring
  have hlim_zero : Tendsto (fun R : ℝ =>
      (((∫ x in (0 : ℝ)..1, F (↑x + ↑(-R) * Complex.I)) -
        ∫ x in (0 : ℝ)..1, F (↑x + ↑R * Complex.I)) +
        Complex.I • ∫ y in (-R)..R, F (↑(1 : ℝ) + ↑y * Complex.I)) -
        Complex.I • ∫ y in (-R)..R, F (↑(0 : ℝ) + ↑y * Complex.I)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR; exact (hF_rect_zero R hR).symm)
  have hzero_eq : (∫ y : ℝ, (betaTheta θ y : ℂ) * (h (1 + Complex.I * (y : ℂ)) - h (θ : ℂ))) +
      (∫ y : ℝ, (alphaTheta θ y : ℂ) * (h (Complex.I * (y : ℂ)) - h (θ : ℂ))) = 0 := by
    have := tendsto_nhds_unique hlim_sum hlim_zero
    simpa only [sub_self, zero_add] using this
  have hint_beta_only : Integrable (fun y : ℝ => (betaTheta θ y : ℂ) * h (1 + Complex.I * (y : ℂ))) := by
    refine ((betaTheta_integrable h0 h1).const_mul M).mono'
      (((Complex.continuous_ofReal.comp (betaTheta_continuous h0 h1)).mul
        (h_diff.continuous.comp (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)))).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (betaTheta_pos h0 h1 y).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM_le _ (by simp) (by simp)) (betaTheta_pos h0 h1 y).le
  have hint_alpha_only : Integrable (fun y : ℝ => (alphaTheta θ y : ℂ) * h (Complex.I * (y : ℂ))) := by
    have hcont_a : Continuous (alphaTheta θ) := betaTheta_continuous (by linarith) (by linarith)
    have hint_a : Integrable (alphaTheta θ) := betaTheta_integrable (by linarith) (by linarith)
    refine (hint_a.const_mul M).mono'
      (((Complex.continuous_ofReal.comp hcont_a).mul
        (h_diff.continuous.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    have ha_nn : 0 ≤ alphaTheta θ y := (betaTheta_pos (by linarith) (by linarith) y).le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha_nn, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM_le _ (by simp) (by simp)) ha_nn
  have hint_a_real : Integrable (alphaTheta θ) :=
    betaTheta_integrable (show 0 < 1 - θ by linarith) (show 1 - θ < 1 by linarith)
  have hint_beta_c : Integrable (fun y : ℝ => (betaTheta θ y : ℂ) * h (θ : ℂ)) :=
    (Complex.ofRealCLM.integrable_comp (betaTheta_integrable h0 h1)).mul_const _
  have hint_alpha_c : Integrable (fun y : ℝ => (alphaTheta θ y : ℂ) * h (θ : ℂ)) :=
    (Complex.ofRealCLM.integrable_comp hint_a_real).mul_const _
  have hsplit_b : (∫ y : ℝ, (betaTheta θ y : ℂ) * (h (1 + Complex.I * (y : ℂ)) - h (θ : ℂ))) =
      (∫ y : ℝ, (betaTheta θ y : ℂ) * h (1 + Complex.I * (y : ℂ))) -
      (θ : ℂ) * h (θ : ℂ) := by
    have heq : (fun y : ℝ => (betaTheta θ y : ℂ) * (h (1 + Complex.I * (y : ℂ)) - h (θ : ℂ))) =
        fun y : ℝ => (betaTheta θ y : ℂ) * h (1 + Complex.I * (y : ℂ)) - (betaTheta θ y : ℂ) * h (θ : ℂ) := by
      funext y; ring
    rw [heq, integral_sub hint_beta_only hint_beta_c, integral_mul_const,
      integral_ofReal_ewr (betaTheta_integrable h0 h1), integral_betaTheta h0 h1]
  have hsplit_a : (∫ y : ℝ, (alphaTheta θ y : ℂ) * (h (Complex.I * (y : ℂ)) - h (θ : ℂ))) =
      (∫ y : ℝ, (alphaTheta θ y : ℂ) * h (Complex.I * (y : ℂ))) -
      ((1 - θ : ℝ) : ℂ) * h (θ : ℂ) := by
    have heq : (fun y : ℝ => (alphaTheta θ y : ℂ) * (h (Complex.I * (y : ℂ)) - h (θ : ℂ))) =
        fun y : ℝ => (alphaTheta θ y : ℂ) * h (Complex.I * (y : ℂ)) - (alphaTheta θ y : ℂ) * h (θ : ℂ) := by
      funext y; ring
    rw [heq, integral_sub hint_alpha_only hint_alpha_c, integral_mul_const,
      integral_ofReal_ewr hint_a_real, integral_alphaTheta h0 h1]
  rw [hsplit_b, hsplit_a] at hzero_eq
  push_cast at hzero_eq
  linear_combination -hzero_eq

private lemma holomorphic_strip_poisson_interp {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1)
    {h : ℂ → ℂ} (h_diff : Differentiable ℂ h)
    (h_bdd : BddAbove ((norm ∘ h) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1))
    {A : ℝ} (hA : 0 < A) (ha : ∀ y : ℝ, ‖h (Complex.I * (y : ℂ))‖ ≤ A)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ y : ℝ, 0 ≤ g y) (hg_le1 : ∀ y : ℝ, g y ≤ 1)
    (hb : ∀ y : ℝ, ‖h (1 + Complex.I * (y : ℂ))‖ ≤ g y)
    (hgBar_pos : 0 < θ⁻¹ * ∫ y : ℝ, betaTheta θ y * g y) :
    ‖h (θ : ℂ)‖ ≤ A ^ (1 - θ) * (θ⁻¹ * ∫ y : ℝ, betaTheta θ y * g y) ^ θ := by
  let gBar : ℝ := θ⁻¹ * ∫ y : ℝ, betaTheta θ y * g y
  let c : ℝ := Real.log (A / gBar)
  have hexp_c : Real.exp c = A / gBar := Real.exp_log (div_pos hA hgBar_pos)
  let hc : ℂ → ℂ := fun z => Complex.exp ((c : ℂ) * z) * h z
  have hc_diff : Differentiable ℂ hc :=
    (Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id)).mul h_diff
  have hc_bdd : BddAbove ((norm ∘ hc) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    obtain ⟨M₀, hM₀⟩ := h_bdd
    refine ⟨max 1 (Real.exp c) * max M₀ 0, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [Function.comp_apply, hc, norm_mul, Complex.norm_exp, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have h1' : Real.exp (c * z.re) ≤ max 1 (Real.exp c) := by
      rcases le_total c 0 with hc0 | hc0
      · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hc0 hz.1)).trans (le_max_left _ _)
      · exact (Real.exp_le_exp.mpr (by nlinarith [hz.2])).trans (le_max_right _ _)
    have h2' : ‖h z‖ ≤ max M₀ 0 := (hM₀ ⟨z, hz, rfl⟩).trans (le_max_left _ _)
    exact mul_le_mul h1' h2' (norm_nonneg _) (le_trans zero_le_one (le_max_left _ _))
  have hpois := holomorphic_strip_poisson_eq h0 h1 hc_diff hc_bdd
  have hnorm_lhs : ‖hc (θ : ℂ)‖ = Real.exp (c * θ) * ‖h (θ : ℂ)‖ := by
    simp [hc, norm_mul, Complex.norm_exp]
  have hint_a : Integrable (fun y : ℝ => alphaTheta θ y * A) :=
    (betaTheta_integrable (show 0 < 1 - θ by linarith) (show 1 - θ < 1 by linarith)).mul_const A
  have hint_b : Integrable (fun y : ℝ => betaTheta θ y * (Real.exp c * g y)) := by
    refine ((betaTheta_integrable h0 h1).const_mul (Real.exp c)).mono'
      (((betaTheta_continuous h0 h1).mul (continuous_const.mul hg_cont)).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    have hnn : 0 ≤ betaTheta θ y * (Real.exp c * g y) :=
      mul_nonneg (betaTheta_pos h0 h1 y).le (mul_nonneg (Real.exp_pos c).le (hg_nn y))
    rw [Real.norm_of_nonneg hnn]
    have hle_exp : Real.exp c * g y ≤ Real.exp c :=
      mul_le_of_le_one_right (Real.exp_pos c).le (hg_le1 y)
    calc betaTheta θ y * (Real.exp c * g y) ≤ betaTheta θ y * Real.exp c :=
          mul_le_mul_of_nonneg_left hle_exp (betaTheta_pos h0 h1 y).le
      _ = Real.exp c * betaTheta θ y := mul_comm _ _
  have hbound_a : ‖∫ y : ℝ, (alphaTheta θ y : ℂ) * hc (Complex.I * (y : ℂ))‖ ≤ (1 - θ) * A := by
    calc ‖∫ y : ℝ, (alphaTheta θ y : ℂ) * hc (Complex.I * (y : ℂ))‖
        ≤ ∫ y : ℝ, ‖(alphaTheta θ y : ℂ) * hc (Complex.I * (y : ℂ))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, alphaTheta θ y * A := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hint_a
            (Eventually.of_forall fun y => ?_)
          dsimp only
          have ha_nn : 0 ≤ alphaTheta θ y := (betaTheta_pos (by linarith) (by linarith) y).le
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha_nn]
          refine mul_le_mul_of_nonneg_left ?_ ha_nn
          simp only [hc, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
            Real.exp_zero, one_mul]
          exact ha y
      _ = (1 - θ) * A := by rw [integral_mul_const, integral_alphaTheta h0 h1]
  have hbound_b : ‖∫ y : ℝ, (betaTheta θ y : ℂ) * hc (1 + Complex.I * (y : ℂ))‖ ≤
      θ * Real.exp c * gBar := by
    calc ‖∫ y : ℝ, (betaTheta θ y : ℂ) * hc (1 + Complex.I * (y : ℂ))‖
        ≤ ∫ y : ℝ, ‖(betaTheta θ y : ℂ) * hc (1 + Complex.I * (y : ℂ))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, betaTheta θ y * (Real.exp c * g y) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hint_b
            (Eventually.of_forall fun y => ?_)
          dsimp only
          have hb_nn : 0 ≤ betaTheta θ y := (betaTheta_pos h0 h1 y).le
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb_nn]
          refine mul_le_mul_of_nonneg_left ?_ hb_nn
          simp only [hc, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.add_re, Complex.one_re, Complex.I_re, Complex.I_im,
            mul_zero, zero_mul, add_zero, sub_zero, mul_one]
          exact mul_le_mul_of_nonneg_left (hb y) (Real.exp_pos c).le
      _ = Real.exp c * ∫ y : ℝ, betaTheta θ y * g y := by
          have heq : (fun y : ℝ => betaTheta θ y * (Real.exp c * g y)) =
              fun y : ℝ => Real.exp c * (betaTheta θ y * g y) := by funext y; ring
          rw [heq, integral_const_mul]
      _ = θ * Real.exp c * gBar := by
          dsimp only [gBar]
          field_simp [h0.ne']
  have hle_sum : Real.exp (c * θ) * ‖h (θ : ℂ)‖ ≤ (1 - θ) * A + θ * Real.exp c * gBar := by
    rw [← hnorm_lhs, hpois]
    exact (norm_add_le _ _).trans (add_le_add hbound_a hbound_b)
  have hRHS_eq : (1 - θ) * A + θ * Real.exp c * gBar = A := by
    rw [hexp_c, mul_assoc, div_mul_cancel₀ A hgBar_pos.ne']
    ring
  rw [hRHS_eq] at hle_sum
  have hpos_exp : 0 < Real.exp (c * θ) := Real.exp_pos _
  have hdiv : ‖h (θ : ℂ)‖ ≤ A * Real.exp (-(c * θ)) := by
    rw [Real.exp_neg]
    have hmul := mul_le_mul_of_nonneg_right hle_sum (inv_pos.mpr hpos_exp).le
    have hlhs : Real.exp (c * θ) * ‖h (θ : ℂ)‖ * (Real.exp (c * θ))⁻¹ = ‖h (θ : ℂ)‖ := by
      field_simp [hpos_exp.ne']
    linarith
  have hrpow : A * Real.exp (-(c * θ)) = A ^ (1 - θ) * gBar ^ θ := by
    rw [Real.rpow_def_of_pos hA, Real.rpow_def_of_pos hgBar_pos, ← Real.exp_add]
    have hA_exp : A = Real.exp (Real.log A) := (Real.exp_log hA).symm
    conv_lhs => rw [hA_exp, ← Real.exp_add]
    congr 1
    dsimp only [c]
    rw [Real.log_div hA.ne' hgBar_pos.ne']
    ring
  exact hdiv.trans_eq hrpow

/-- For full-rank `ρ` and `σ` with full-rank images, one channel, chosen without knowing `ρ`, recovers `ρ` from
`T ρ` with root fidelity `F` such that `-2 log F ≤ D(ρ‖σ) - D(T ρ‖T σ)`. This is the bound for the averaged
channel; `jrsww_log_average_recovery_bound` is the stronger one. -/
theorem jrsww_universal_petz_recovery_bound (T : CPTPMap m n) {ρ σ : MState m}
    (hρ : ρ.m.PosDef) (hσ : σ.m.PosDef)
    (hTρ : (T ρ).m.PosDef) (hTσ : (T σ).m.PosDef) :
    let F_univ : ℝ := uhlmannRootFidelity ρ (universalPetzCPTP T hσ hTσ (T ρ))
    0 < F_univ ∧ F_univ ≤ 1 ∧
    -2 * Real.log F_univ ≤ (qRelativeEnt ρ σ).toReal - (qRelativeEnt (T ρ) (T σ)).toReal ∧
    Real.exp (-((qRelativeEnt ρ σ).toReal - (qRelativeEnt (T ρ) (T σ)).toReal)) ≤ F_univ ^ 2 := by
  intro F_univ
  have hF_pos : 0 < F_univ := uhlmannRootFidelity_pos_of_posDef hρ _
  have hF_le1 : F_univ ≤ 1 := uhlmannRootFidelity_le_one _ _
  let g : ℝ → ℝ := fun y => uhlmannRootFidelity ρ (rotatedPetzCPTP T hσ hTσ (-y) (T ρ))
  have hg_cont : Continuous g :=
    (continuous_uhlmannRootFidelity_rotatedPetz T hσ hTσ).comp continuous_neg
  have hg_pos : ∀ y : ℝ, 0 < g y := fun y => uhlmannRootFidelity_pos_of_posDef hρ _
  have hg_le1 : ∀ y : ℝ, g y ≤ 1 := fun y => uhlmannRootFidelity_le_one _ _
  let gBar : ℝ → ℝ := fun θ => θ⁻¹ * ∫ y : ℝ, betaTheta θ y * g y
  have hgBar_eq : ∀ θ : ℝ, 0 < θ → θ < 1 → gBar θ = ∫ y : ℝ, (betaTheta θ y / θ) * g y := fun θ _ _ => by
    dsimp only [gBar]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => by ring)
  have hgBar_pos : ∀ θ : ℝ, 0 < θ → θ < 1 → 0 < gBar θ := fun θ h0 h1 => by
    have hint : Integrable (fun y : ℝ => betaTheta θ y * g y) := by
      refine (betaTheta_integrable h0 h1).mono'
        ((betaTheta_continuous h0 h1).mul hg_cont).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (betaTheta_pos h0 h1 y).le (hg_pos y).le)]
      exact mul_le_of_le_one_right (betaTheta_pos h0 h1 y).le (hg_le1 y)
    have hpos_int : 0 < ∫ y : ℝ, betaTheta θ y * g y :=
      integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ))
        ((betaTheta_continuous h0 h1).mul hg_cont) hint
        (fun y => mul_nonneg (betaTheta_pos h0 h1 y).le (hg_pos y).le)
        (mul_pos (betaTheta_pos h0 h1 0) (hg_pos 0)).ne'
    exact mul_pos (inv_pos.mpr h0) hpos_int
  have hint_avg : Integrable (fun y : ℝ => beta0 y * g y) := by
    refine beta0_integrable.mono' (beta0_continuous.mul hg_cont).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (beta0_nonneg y) (hg_pos y).le)]
    exact mul_le_of_le_one_right (beta0_nonneg y) (hg_le1 y)
  have havg_eq : (∫ y : ℝ, beta0 y * g y) =
      ∫ t : ℝ, beta0 t * uhlmannRootFidelity ρ (rotatedPetzCPTP T hσ hTσ t (T ρ)) := by
    rw [← integral_comp_neg_ewr hint_avg]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp [g, beta0_neg]
  have havg_pos : 0 < ∫ y : ℝ, beta0 y * g y :=
    integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ))
      (beta0_continuous.mul hg_cont) hint_avg
      (fun y => mul_nonneg (beta0_nonneg y) (hg_pos y).le)
      (mul_pos (beta0_pos 0) (hg_pos 0)).ne'
  have hgBar_tendsto : Tendsto gBar (𝓝[>] 0) (𝓝 (∫ y : ℝ, beta0 y * g y)) := by
    have hlim_int : Tendsto (fun θ : ℝ => ∫ y : ℝ, (betaTheta θ y / θ) * g y)
        (𝓝[>] 0) (𝓝 (∫ y : ℝ, beta0 y * g y)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun y => 2 * beta0 y) ?_ ?_
        (beta0_integrable.const_mul 2) ?_
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2⁻¹ by norm_num)] with θ hθ
        exact (((betaTheta_continuous hθ.1 (by linarith [hθ.2])).div_const θ).mul hg_cont).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2⁻¹ by norm_num)] with θ hθ
        refine Eventually.of_forall fun y => ?_
        have hpos_val : 0 ≤ (betaTheta θ y / θ) * g y :=
          mul_nonneg (div_nonneg (betaTheta_pos hθ.1 (by linarith [hθ.2]) y).le hθ.1.le) (hg_pos y).le
        rw [Real.norm_of_nonneg hpos_val]
        have hsin_le : Real.sin (Real.pi * θ) ≤ Real.pi * θ :=
          Real.sin_le (mul_pos Real.pi_pos hθ.1).le
        have hcos_nn : 0 ≤ Real.cos (Real.pi * θ) :=
          Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, hθ.1], by nlinarith [Real.pi_pos, hθ.2]⟩
        have hcosh_ge1 : 1 ≤ Real.cosh (Real.pi * y) := Real.one_le_cosh (Real.pi * y)
        have hbt_le : betaTheta θ y / θ ≤ 2 * beta0 y := by
          unfold betaTheta beta0
          have h1' : Real.sin (Real.pi * θ) / (2 * (Real.cosh (Real.pi * y) + Real.cos (Real.pi * θ))) / θ =
              (Real.sin (Real.pi * θ) / θ) / (2 * (Real.cosh (Real.pi * y) + Real.cos (Real.pi * θ))) := by
            ring
          rw [h1']
          have hnum_le : Real.sin (Real.pi * θ) / θ ≤ Real.pi := by
            rw [div_le_iff₀ hθ.1]; exact hsin_le
          have hden_pos : 0 < 2 * Real.cosh (Real.pi * y) := by linarith
          calc (Real.sin (Real.pi * θ) / θ) / (2 * (Real.cosh (Real.pi * y) + Real.cos (Real.pi * θ)))
              ≤ Real.pi / (2 * Real.cosh (Real.pi * y)) :=
                div_le_div₀ Real.pi_pos.le hnum_le hden_pos (by linarith)
            _ ≤ 2 * ((Real.pi / 2) / (Real.cosh (Real.pi * y) + 1)) := by
                have hpos1 : 0 < Real.cosh (Real.pi * y) + 1 := by linarith
                rw [show 2 * ((Real.pi / 2) / (Real.cosh (Real.pi * y) + 1)) =
                    Real.pi / (Real.cosh (Real.pi * y) + 1) by ring]
                exact div_le_div_of_nonneg_left Real.pi_pos.le hpos1 (by linarith)
        exact (mul_le_of_le_one_right (div_nonneg (betaTheta_pos hθ.1 (by linarith [hθ.2]) y).le hθ.1.le)
          (hg_le1 y)).trans hbt_le
      · refine Eventually.of_forall fun y => ?_
        have hsin_lim : Tendsto (fun θ : ℝ => Real.sin (Real.pi * θ) / θ) (𝓝[>] 0) (𝓝 Real.pi) := by
          have h1' : HasDerivAt (fun θ : ℝ => Real.pi * θ) Real.pi 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).const_mul Real.pi
          have hd : HasDerivAt (fun θ : ℝ => Real.sin (Real.pi * θ)) Real.pi 0 :=
            ((Real.hasDerivAt_sin (Real.pi * 0)).comp 0 h1').congr_deriv (by simp)
          simpa [div_eq_inv_mul] using hd.tendsto_slope_zero_right
        have hden_lim : Tendsto (fun θ : ℝ => 2 * (Real.cosh (Real.pi * y) + Real.cos (Real.pi * θ)))
            (𝓝[>] 0) (𝓝 (2 * (Real.cosh (Real.pi * y) + 1))) := by
          have hc : ContinuousAt (fun θ : ℝ => 2 * (Real.cosh (Real.pi * y) + Real.cos (Real.pi * θ))) 0 :=
            continuousAt_const.mul (continuousAt_const.add
              (Real.continuous_cos.continuousAt.comp (continuousAt_const.mul continuousAt_id)))
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        have hden_ne : 2 * (Real.cosh (Real.pi * y) + 1) ≠ 0 := by
          have := Real.cosh_pos (Real.pi * y); positivity
        have hq := (hsin_lim.div hden_lim hden_ne).mul (tendsto_const_nhds (x := g y))
        have hlim_val : Real.pi / (2 * (Real.cosh (Real.pi * y) + 1)) * g y = beta0 y * g y := by
          unfold beta0
          have hpos : Real.cosh (Real.pi * y) + 1 ≠ 0 := by have := Real.cosh_pos (Real.pi * y); linarith
          field_simp [hpos]
        rw [hlim_val] at hq
        refine hq.congr fun θ => ?_
        dsimp only [Pi.div_apply]
        unfold betaTheta
        ring
    refine hlim_int.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with θ hθ
    exact (hgBar_eq θ hθ.1 hθ.2).symm
  obtain ⟨Mfun, hlhs_lim, hfamily⟩ := rotated_petz_strip_family T hρ hσ hTρ hTσ
  have hbound_strip : ∀ θ : ℝ, 0 < θ → θ < 1 →
      Real.log (Mfun θ) / θ ≤ (2 / (1 + θ)) * Real.log (gBar θ) := by
    intro θ h0 h1
    obtain ⟨hM_pos, h, h_diff, h_bdd, hθ_norm, ha_edge, hb_edge⟩ := hfamily θ h0 h1
    have hA_pos : 0 < (Mfun θ) ^ (2⁻¹ : ℝ) := Real.rpow_pos_of_pos hM_pos _
    have hgB_pos : 0 < gBar θ := hgBar_pos θ h0 h1
    have hinterp := holomorphic_strip_poisson_interp h0 h1 h_diff h_bdd hA_pos ha_edge
      hg_cont (fun y => (hg_pos y).le) hg_le1 hb_edge hgB_pos
    rw [hθ_norm, ← Real.rpow_mul hM_pos.le] at hinterp
    have hlog := Real.log_le_log hM_pos hinterp
    rw [Real.log_mul (Real.rpow_pos_of_pos hM_pos _).ne' (Real.rpow_pos_of_pos hgB_pos _).ne',
      Real.log_rpow hM_pos, Real.log_rpow hgB_pos] at hlog
    have h1θ_pos : 0 < 1 + θ := by linarith
    have hlin : ((1 + θ) / 2) * Real.log (Mfun θ) ≤ θ * Real.log (gBar θ) := by linarith
    rw [div_le_iff₀ h0]
    have hmul := mul_le_mul_of_nonneg_left hlin (show 0 ≤ 2 / (1 + θ) by positivity)
    have hlhs : 2 / (1 + θ) * ((1 + θ) / 2 * Real.log (Mfun θ)) = Real.log (Mfun θ) := by
      field_simp [h1θ_pos.ne']
    have hrhs : 2 / (1 + θ) * (θ * Real.log (gBar θ)) = 2 / (1 + θ) * Real.log (gBar θ) * θ := by ring
    linarith
  have hrhs_lim : Tendsto (fun θ : ℝ => (2 / (1 + θ)) * Real.log (gBar θ)) (𝓝[>] 0)
      (𝓝 (2 * Real.log (∫ y : ℝ, beta0 y * g y))) := by
    have hfac : Tendsto (fun θ : ℝ => 2 / (1 + θ)) (𝓝[>] 0) (𝓝 2) := by
      have hc : ContinuousAt (fun θ : ℝ => 2 / (1 + θ)) 0 :=
        continuousAt_const.div (continuousAt_const.add continuousAt_id) (show (1 : ℝ) + 0 ≠ 0 by norm_num)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact hfac.mul ((Real.continuousAt_log havg_pos.ne').tendsto.comp hgBar_tendsto)
  have hev : ∀ᶠ θ : ℝ in 𝓝[>] 0, Real.log (Mfun θ) / θ ≤ (2 / (1 + θ)) * Real.log (gBar θ) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with θ hθ
    exact hbound_strip θ hθ.1 hθ.2
  have hle_avg := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hev
  have hconc : ∫ y : ℝ, beta0 y * g y ≤ F_univ := by
    rw [havg_eq]
    exact integral_beta0_uhlmannRootFidelity_le_universal T hσ hTσ
  have hlog_le : Real.log (∫ y : ℝ, beta0 y * g y) ≤ Real.log F_univ :=
    Real.log_le_log havg_pos hconc
  have hbound : -2 * Real.log F_univ ≤
      (qRelativeEnt ρ σ).toReal - (qRelativeEnt (T ρ) (T σ)).toReal := by
    linarith
  have hexp : Real.exp (-((qRelativeEnt ρ σ).toReal - (qRelativeEnt (T ρ) (T σ)).toReal)) ≤
      F_univ ^ 2 := by
    have h1' : -((qRelativeEnt ρ σ).toReal - (qRelativeEnt (T ρ) (T σ)).toReal) ≤
        Real.log (F_univ ^ 2) := by
      rw [Real.log_pow]; push_cast; linarith
    calc Real.exp (-((qRelativeEnt ρ σ).toReal - (qRelativeEnt (T ρ) (T σ)).toReal))
        ≤ Real.exp (Real.log (F_univ ^ 2)) := Real.exp_le_exp.mpr h1'
      _ = F_univ ^ 2 := Real.exp_log (pow_pos hF_pos 2)
  exact ⟨hF_pos, hF_le1, hbound, hexp⟩

end UniversalJRSWWRecovery

section SSALocalityAndTripartiteWitnesses

variable {d₁ d₂ d₃ : Type u}
  [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂] [Fintype d₃] [DecidableEq d₃]

def liftLocalChannel (d₁ : Type*) [Fintype d₁] [DecidableEq d₁]
    (R : CPTPMap d₂ (d₂ × d₃)) : CPTPMap (d₁ × d₂) ((d₁ × d₂) × d₃) :=
  CPTPMap.ofEquiv (Equiv.prodAssoc d₁ d₂ d₃).symm ∘ₘ ((CPTPMap.id (dIn := d₁)).prod R)

private lemma cptpMap_traceRight_apply_ewr {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : MState (a × b)) :
    (CPTPMap.traceRight : CPTPMap (a × b) a) ρ = ρ.traceRight := by
  apply MState.ext_m
  ext i j
  change (∑ k : b,
    (Matrix.of fun (x : a) (p : a × b) => if p.1 = x ∧ p.2 = k then (1 : ℂ) else 0) * ρ.m *
    (Matrix.of fun (x : a) (p : a × b) => if p.1 = x ∧ p.2 = k then (1 : ℂ) else 0)ᴴ) i j =
    ∑ k : b, ρ.m (i, k) (j, k)
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ∀ x : a, ∀ y : b,
      (∑ p₁ : a, ∑ p₂ : b, (if p₁ = i ∧ p₂ = k then (1 : ℂ) else 0) * ρ.m (p₁, p₂) (x, y)) *
        star (if x = j ∧ y = k then (1 : ℂ) else 0) =
      if x = j ∧ y = k then ρ.m (i, k) (j, k) else 0 := fun x y => by
    have hinner : (∑ p₁ : a, ∑ p₂ : b, (if p₁ = i ∧ p₂ = k then (1 : ℂ) else 0) * ρ.m (p₁, p₂) (x, y)) =
        ρ.m (i, k) (x, y) := by
      rw [Finset.sum_eq_single i
        (fun p₁ _ hp₁ => Finset.sum_eq_zero fun p₂ _ => by simp [hp₁])
        (fun h => absurd (Finset.mem_univ i) h)]
      rw [Finset.sum_eq_single k (fun p₂ _ hp₂ => by simp [hp₂]) (fun h => absurd (Finset.mem_univ k) h)]
      simp
    rw [hinner]
    by_cases hxy : x = j ∧ y = k
    · rcases hxy with ⟨rfl, rfl⟩; simp
    · simp [hxy]
  simp_rw [h1]
  rw [Finset.sum_eq_single j
    (fun x _ hx => Finset.sum_eq_zero fun y _ => by simp [hx])
    (fun h => absurd (Finset.mem_univ j) h)]
  rw [Finset.sum_eq_single k (fun y _ hy => by simp [hy]) (fun h => absurd (Finset.mem_univ k) h)]
  simp

private lemma adjointMap_traceRight_apply {a b : Type u} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (Y : Matrix a a ℂ) :
    Matrix.adjointMap (CPTPMap.traceRight : CPTPMap (a × b) a).map Y =
      Y ⊗ₖ (1 : Matrix b b ℂ) := by
  let K : b → Matrix a (a × b) ℂ := fun k =>
    Matrix.of fun (i : a) (p : a × b) => if p.1 = i ∧ p.2 = k then (1 : ℂ) else 0
  rw [adjointMap_eq_of_kraus (CPTPMap.traceRight : CPTPMap (a × b) a) K rfl Y]
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.kronecker_apply, Matrix.one_apply, K]
  have hk : ∀ k : b,
      (∑ x : a, (∑ y : a, (starRingEnd ℂ) (if i₁ = y ∧ j₁ = k then (1 : ℂ) else 0) * Y y x) *
        (if i₂ = x ∧ j₂ = k then 1 else 0)) =
      if k = j₁ ∧ j₁ = j₂ then Y i₁ i₂ else 0 := fun k => by
    have hinner : ∀ x : a, (∑ y : a, (starRingEnd ℂ) (if i₁ = y ∧ j₁ = k then (1 : ℂ) else 0) * Y y x) =
        if j₁ = k then Y i₁ x else 0 := fun x => by
      by_cases hjk : j₁ = k
      · subst hjk
        rw [Finset.sum_eq_single i₁
          (fun y _ hy => by
            have hne : i₁ ≠ y := Ne.symm hy
            simp [hne])
          (fun h => absurd (Finset.mem_univ i₁) h)]
        simp
      · simp [hjk]
    simp_rw [hinner]
    by_cases hkj : k = j₁
    · subst hkj
      by_cases hj : k = j₂
      · subst hj
        rw [Finset.sum_eq_single i₂
          (fun x _ hx => by
            have hne : i₂ ≠ x := Ne.symm hx
            simp [hne])
          (fun h => absurd (Finset.mem_univ i₂) h)]
        simp
      · have hne : j₂ ≠ k := Ne.symm hj
        simp [hj, hne]
    · have hne : j₁ ≠ k := Ne.symm hkj
      simp [hkj, hne]
  trans (∑ k : b, if k = j₁ ∧ j₁ = j₂ then Y i₁ i₂ else 0)
  · exact Finset.sum_congr rfl fun k _ => hk k
  · by_cases hj : j₁ = j₂
    · subst hj; simp
    · simp [hj]

private lemma posDef_cpow_eq_of_unitary_diag {k : Type*} [Fintype k] [DecidableEq k]
    {B : Matrix k k ℂ} (hB : B.PosDef) (Q : Matrix k k ℂ) (hQ1 : Qᴴ * Q = 1) (hQ2 : Q * Qᴴ = 1)
    (ev : k → ℝ) (heq : B = Q * Matrix.diagonal (fun i => (ev i : ℂ)) * Qᴴ) (z : ℂ) :
    hB.cpow z = Q * Matrix.diagonal (fun i => (ev i : ℂ) ^ z) * Qᴴ := by
  let U : Matrix k k ℂ := hB.isHermitian.eigenvectorUnitary.val
  let lam : k → ℝ := hB.isHermitian.eigenvalues
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hB.isHermitian.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hB.isHermitian.eigenvectorUnitary
  have hspec : B = U * Matrix.diagonal (fun j => (lam j : ℂ)) * Uᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hB.isHermitian.spectral_theorem
  let W : Matrix k k ℂ := Qᴴ * U
  have hcomm : W * Matrix.diagonal (fun j => (lam j : ℂ)) =
      Matrix.diagonal (fun i => (ev i : ℂ)) * W := by
    have h1 : Qᴴ * B * U = W * Matrix.diagonal (fun j => (lam j : ℂ)) := by
      conv_lhs => rw [hspec]
      simp only [W, Matrix.mul_assoc]
      rw [hUU, Matrix.mul_one]
    have h2 : Qᴴ * B * U = Matrix.diagonal (fun i => (ev i : ℂ)) * W := by
      conv_lhs => rw [heq]
      simp only [W, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Qᴴ Q, hQ1, Matrix.one_mul]
    exact h1.symm.trans h2
  have hcomm_z : W * Matrix.diagonal (fun j => (lam j : ℂ) ^ z) =
      Matrix.diagonal (fun i => (ev i : ℂ) ^ z) * W := by
    ext i j
    have hij := congrFun₂ hcomm i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij ⊢
    by_cases hw : W i j = 0
    · simp [hw]
    · have hev : (lam j : ℂ) = (ev i : ℂ) := mul_left_cancel₀ hw (by linear_combination hij)
      rw [hev]
      ring
  have hcpow : hB.cpow z = U * Matrix.diagonal (fun j => (lam j : ℂ) ^ z) * Uᴴ := by
    simp [Matrix.PosDef.cpow, U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def]
  rw [hcpow]
  calc U * Matrix.diagonal (fun j => (lam j : ℂ) ^ z) * Uᴴ
      = (Q * Qᴴ) * U * Matrix.diagonal (fun j => (lam j : ℂ) ^ z) * Uᴴ := by rw [hQ2, Matrix.one_mul]
    _ = Q * (W * Matrix.diagonal (fun j => (lam j : ℂ) ^ z)) * Uᴴ := by
        simp only [W, Matrix.mul_assoc]
    _ = Q * (Matrix.diagonal (fun i => (ev i : ℂ) ^ z) * W) * Uᴴ := by rw [hcomm_z]
    _ = Q * Matrix.diagonal (fun i => (ev i : ℂ) ^ z) * (Qᴴ * (U * Uᴴ)) := by
        simp only [W, Matrix.mul_assoc]
    _ = Q * Matrix.diagonal (fun i => (ev i : ℂ) ^ z) * Qᴴ := by
        rw [hUU', Matrix.mul_one]

private lemma cpow_smul_one_kronecker [Nonempty d₁] {A : Matrix d₂ d₂ ℂ}
    {c : ℝ} (hc : 0 < c) (hA : A.PosDef)
    (hCA : ((((c : ℝ) : ℂ) • (1 : Matrix d₁ d₁ ℂ)) ⊗ₖ A).PosDef) (z : ℂ) :
    hCA.cpow z = ((c : ℂ) ^ z • (1 : Matrix d₁ d₁ ℂ)) ⊗ₖ hA.cpow z := by
  let U := hA.isHermitian.eigenvectorUnitary.val
  let lam := hA.isHermitian.eigenvalues
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  let W : Matrix (d₁ × d₂) (d₁ × d₂) ℂ := (1 : Matrix d₁ d₁ ℂ) ⊗ₖ U
  have hWW : Wᴴ * W = 1 := by
    simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hUU, Matrix.one_kronecker_one]
  have hWW' : W * Wᴴ = 1 := by
    simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hUU', Matrix.one_kronecker_one]
  have hspecA : A = U * Matrix.diagonal (fun j => (lam j : ℂ)) * Uᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hA.isHermitian.spectral_theorem
  have hspecCA : (((c : ℝ) : ℂ) • (1 : Matrix d₁ d₁ ℂ)) ⊗ₖ A =
      W * Matrix.diagonal (fun p : d₁ × d₂ => ((c * lam p.2 : ℝ) : ℂ)) * Wᴴ := by
    have h1 : ((c : ℝ) : ℂ) • (1 : Matrix d₁ d₁ ℂ) =
        (1 : Matrix d₁ d₁ ℂ) * (((c : ℝ) : ℂ) • (1 : Matrix d₁ d₁ ℂ)) * (1 : Matrix d₁ d₁ ℂ)ᴴ := by simp
    conv_lhs => rw [h1, hspecA]
    simp only [W, Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul]
    congr 2
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Matrix.kronecker_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      smul_eq_mul, Prod.mk.injEq, Complex.ofReal_mul]
    by_cases h1' : i₁ = i₂ <;> by_cases h2' : j₁ = j₂ <;> simp [h1', h2']
  rw [posDef_cpow_eq_of_unitary_diag hCA W hWW hWW' (fun p => c * lam p.2) hspecCA z,
    posDef_cpow_eq_of_unitary_diag hA U hUU hUU' lam hspecA z]
  have h1 : ((c : ℂ) ^ z • (1 : Matrix d₁ d₁ ℂ)) =
      (1 : Matrix d₁ d₁ ℂ) * ((c : ℂ) ^ z • (1 : Matrix d₁ d₁ ℂ)) * (1 : Matrix d₁ d₁ ℂ)ᴴ := by simp
  conv_rhs => rw [h1]
  simp only [W, Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul]
  congr 2
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.diagonal_apply, Matrix.kronecker_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Prod.mk.injEq, Complex.ofReal_mul]
  by_cases h1' : i₁ = i₂ <;> by_cases h2' : j₁ = j₂
  · subst h1'; subst h2'
    simp only [and_self, ↓reduceIte, mul_one]
    exact Complex.mul_cpow_ofReal_nonneg hc.le (hA.eigenvalues_pos j₁).le z
  · simp [h1', h2']
  · simp [h1', h2']
  · simp [h1', h2']

private lemma cpow_relabel_equiv {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {A : Matrix a a ℂ} (hA : A.PosDef) (e : b ≃ a)
    (hAe : (A.submatrix e e).PosDef) (z : ℂ) :
    hAe.cpow z = (hA.cpow z).submatrix e e := by
  let P : Matrix b a ℂ := Matrix.of fun i j => if e i = j then 1 else 0
  have hPP' : P * Pᴴ = 1 := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    have ht : ∀ k : a, (if e i = k then (1 : ℂ) else 0) * star (if e j = k then 1 else 0) =
        if k = e i then (if i = j then 1 else 0) else 0 := fun k => by
      by_cases hk : k = e i
      · subst hk
        by_cases hij : i = j
        · subst hij; simp
        · have hne : e j ≠ e i := fun h => hij (e.injective h.symm)
          simp [hij, hne]
      · have hne : e i ≠ k := Ne.symm hk
        simp [hk, hne]
    simp_rw [ht]; simp
  have hP'P : Pᴴ * P = 1 := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    have ht : ∀ k : b, star (if e k = i then (1 : ℂ) else 0) * (if e k = j then 1 else 0) =
        if k = e.symm i then (if i = j then 1 else 0) else 0 := fun k => by
      by_cases hk : k = e.symm i
      · subst hk
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      · have hne : e k ≠ i := fun h => hk (e.injective (by simp [h]))
        simp [hk, hne]
    simp_rw [ht]; simp
  have hconj : ∀ X : Matrix a a ℂ, P * X * Pᴴ = X.submatrix e e := fun X => by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.submatrix_apply]
    have hinner : ∀ x : a, (∑ y : a, (if e i = y then (1 : ℂ) else 0) * X y x) = X (e i) x := fun x => by
      rw [Finset.sum_eq_single (e i) (fun y _ hy => by simp [Ne.symm hy]) (fun h => absurd (Finset.mem_univ _) h)]
      simp
    simp_rw [hinner]
    rw [Finset.sum_eq_single (e j) (fun x _ hx => by simp [Ne.symm hx]) (fun h => absurd (Finset.mem_univ _) h)]
    simp
  let U : Matrix a a ℂ := hA.isHermitian.eigenvectorUnitary.val
  let lam : a → ℝ := hA.isHermitian.eigenvalues
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hspecA : A = U * Matrix.diagonal (fun k => (lam k : ℂ)) * Uᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hA.isHermitian.spectral_theorem
  let Q : Matrix b a ℂ := P * U
  have hQQ' : Q * Qᴴ = 1 := by
    dsimp only [Q]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hUU', Matrix.one_mul, hPP']
  have hQ'Q : Qᴴ * Q = 1 := by
    dsimp only [Q]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ, hP'P, Matrix.one_mul, hUU]
  let Qe : Matrix b b ℂ := Q.submatrix id e
  have hQe_mul : ∀ D : Matrix a a ℂ, Qe * D.submatrix e e * Qeᴴ = Q * D * Qᴴ := fun D => by
    ext i j
    simp only [Qe, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
    have h1 : ∀ y : b, (∑ x : b, Q i (e x) * D (e x) (e y)) = ∑ x : a, Q i x * D x (e y) := fun y =>
      e.sum_comp (fun x => Q i x * D x (e y))
    simp_rw [h1]
    exact e.sum_comp (fun y => (∑ x : a, Q i x * D x y) * star (Q j y))
  have hQe_u1 : Qeᴴ * Qe = 1 := by
    ext i j
    have := congrFun₂ hQ'Q (e i) (e j)
    simpa [Qe, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.one_apply,
      e.injective.eq_iff] using this
  have hQe_u2 : Qe * Qeᴴ = 1 := by
    have h1 := hQe_mul 1
    have h1sub : (1 : Matrix a a ℂ).submatrix e e = 1 := by
      ext i j; simp [Matrix.submatrix_apply, Matrix.one_apply, e.injective.eq_iff]
    rw [h1sub, Matrix.mul_one] at h1
    rw [h1, Matrix.mul_one, hQQ']
  have hspecAe : A.submatrix e e =
      Qe * Matrix.diagonal (fun i : b => (lam (e i) : ℂ)) * Qeᴴ := by
    have hdiag_sub : (Matrix.diagonal (fun k => (lam k : ℂ))).submatrix e e =
        Matrix.diagonal (fun i : b => (lam (e i) : ℂ)) := by
      ext i j; simp [Matrix.submatrix_apply, Matrix.diagonal_apply, e.injective.eq_iff]
    rw [← hdiag_sub, hQe_mul, ← hconj A, hspecA]
    simp only [Q, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [posDef_cpow_eq_of_unitary_diag hAe Qe hQe_u1 hQe_u2 (fun i => lam (e i)) hspecAe z]
  have hdiag_sub2 : (Matrix.diagonal (fun k => (lam k : ℂ) ^ z)).submatrix e e =
      Matrix.diagonal (fun i : b => (lam (e i) : ℂ) ^ z) := by
    ext i j; simp [Matrix.submatrix_apply, Matrix.diagonal_apply, e.injective.eq_iff]
  rw [← hdiag_sub2, hQe_mul, ← hconj (hA.cpow z)]
  have hA_cpow : hA.cpow z = U * Matrix.diagonal (fun k => (lam k : ℂ) ^ z) * Uᴴ := by
    simp [Matrix.PosDef.cpow, U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def]
  rw [hA_cpow]
  simp only [Q, Matrix.conjTranspose_mul, Matrix.mul_assoc]

def ssaLocalRotatedPetzCPTP {ρ : MState (d₁ × d₂ × d₃)} (hρ : ρ.m.PosDef) (t : ℝ) :
    CPTPMap d₂ (d₂ × d₃) :=
  rotatedPetzCPTP CPTPMap.traceRight (posDef_traceLeft_of_posDef hρ)
    (by
      rw [cptpMap_traceRight_apply_ewr]
      exact posDef_traceRight_of_posDef (posDef_traceLeft_of_posDef hρ)) t

def ssaLocalUniversalPetzCPTP {ρ : MState (d₁ × d₂ × d₃)} (hρ : ρ.m.PosDef) :
    CPTPMap d₂ (d₂ × d₃) :=
  universalPetzCPTP CPTPMap.traceRight (posDef_traceLeft_of_posDef hρ)
    (by
      rw [cptpMap_traceRight_apply_ewr]
      exact posDef_traceRight_of_posDef (posDef_traceLeft_of_posDef hρ))

private lemma liftLocalChannel_apply_kron (R : CPTPMap d₂ (d₂ × d₃))
    (X₁ : Matrix d₁ d₁ ℂ) (X₂ : Matrix d₂ d₂ ℂ) :
    (liftLocalChannel d₁ R).map (X₁ ⊗ₖ X₂) =
      (X₁ ⊗ₖ R.map X₂).submatrix (Equiv.prodAssoc d₁ d₂ d₃) (Equiv.prodAssoc d₁ d₂ d₃) := by
  simp only [liftLocalChannel, CPTPMap.compose, CPTPMap.prod, CPTPMap.id, LinearMap.comp_apply]
  rw [MatrixMap.kron_map_of_kron_state, MatrixMap.id_apply]
  ext i j
  simp only [CPTPMap.ofEquiv, MatrixMap.conj_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Matrix.submatrix_apply]
  have hinner : ∀ x : d₁ × (d₂ × d₃),
      (∑ y : d₁ × (d₂ × d₃),
        (if (Equiv.prodAssoc d₁ d₂ d₃).symm y = i then (1 : ℂ) else 0) * (X₁ ⊗ₖ R.map X₂) y x) =
      (X₁ ⊗ₖ R.map X₂) (Equiv.prodAssoc d₁ d₂ d₃ i) x := fun x => by
    rw [Finset.sum_eq_single (Equiv.prodAssoc d₁ d₂ d₃ i)
      (fun y _ hy => by
        have hne : (Equiv.prodAssoc d₁ d₂ d₃).symm y ≠ i := fun h =>
          hy (by rw [← h, Equiv.apply_symm_apply])
        rw [if_neg hne, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  simp_rw [hinner]
  rw [Finset.sum_eq_single (Equiv.prodAssoc d₁ d₂ d₃ j)
    (fun x _ hx => by
      have hne : (Equiv.prodAssoc d₁ d₂ d₃).symm x ≠ j := fun h =>
        hx (by rw [← h, Equiv.apply_symm_apply])
      rw [if_neg hne, star_zero, mul_zero])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp

private lemma matrix_prod_decomp (Y : Matrix (d₁ × d₂) (d₁ × d₂) ℂ) :
    Y = ∑ a₁ : d₁, ∑ a₂ : d₁, ∑ b₁ : d₂, ∑ b₂ : d₂,
      Y (a₁, b₁) (a₂, b₂) • (Matrix.single a₁ a₂ (1 : ℂ) ⊗ₖ Matrix.single b₁ b₂ (1 : ℂ)) := by
  conv_lhs => rw [MatrixMap.matrix_eq_sum_single Y]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have hswap : ∀ b₁ : d₂, ∑ a₁ : d₁, ∑ a₂ : d₁, ∑ b₂ : d₂,
      Y (a₁, b₁) (a₂, b₂) • Matrix.single (a₁, b₁) (a₂, b₂) (1 : ℂ) =
      ∑ a₁ : d₁, ∑ a₂ : d₁, ∑ b₂ : d₂,
        Y (a₁, b₁) (a₂, b₂) • (Matrix.single a₁ a₂ (1 : ℂ) ⊗ₖ Matrix.single b₁ b₂ (1 : ℂ)) := by
    intro b₁
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
      Finset.sum_congr rfl fun b₂ _ => ?_
    congr 1
    ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    simp only [Matrix.single, Matrix.kronecker_apply, Prod.mk.injEq]
    by_cases h1 : a₁ = x₁ <;> by_cases h2 : a₂ = x₂ <;> by_cases h3 : b₁ = y₁ <;> by_cases h4 : b₂ = y₂ <;>
      simp [h1, h2, h3, h4]
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm

theorem rotatedPetzCPTP_ssa_eq_liftLocal [Nonempty d₁] {ρ : MState (d₁ × d₂ × d₃)} (hρ : ρ.m.PosDef)
    (t : ℝ) :
    let trC : CPTPMap ((d₁ × d₂) × d₃) (d₁ × d₂) := CPTPMap.traceRight
    let B : MState ((d₁ × d₂) × d₃) := ((MState.uniform : MState d₁).prod ρ.traceLeft).assoc'
    let hB : B.m.PosDef := posDef_relabel_of_posDef
      (posDef_uniform_prod_of_posDef (posDef_traceLeft_of_posDef hρ)) (Equiv.prodAssoc d₁ d₂ d₃)
    let hTB : (trC B).m.PosDef := by
      rw [cptpMap_traceRight_apply_ewr]
      exact posDef_traceRight_of_posDef hB
    rotatedPetzCPTP trC hB hTB t = liftLocalChannel d₁ (ssaLocalRotatedPetzCPTP hρ t) := by
  intro trC B hB hTB
  apply CPTPMap.ext
  apply LinearMap.ext
  intro Y
  let c : ℝ := (Fintype.card d₁ : ℝ)⁻¹
  have hc : 0 < c := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hu_mat : (MState.uniform : MState d₁).m = ((c : ℝ) : ℂ) • (1 : Matrix d₁ d₁ ℂ) := by
    ext i j
    simp only [MState.uniform, MState.coe_ofClassical, MState.m, HermitianMat.diagonal_mat,
      Matrix.diagonal_apply, ProbDistribution.uniform_def, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, c]
    by_cases h : i = j <;> simp [h]
  let ρBC : MState (d₂ × d₃) := ρ.traceLeft
  have hBC : ρBC.m.PosDef := posDef_traceLeft_of_posDef hρ
  let trCloc : CPTPMap (d₂ × d₃) d₂ := CPTPMap.traceRight
  have hBred : (trCloc ρBC).m.PosDef := by
    rw [cptpMap_traceRight_apply_ewr]
    exact posDef_traceRight_of_posDef hBC
  have hprod_pd : ((((c : ℝ) : ℂ) • (1 : Matrix d₁ d₁ ℂ)) ⊗ₖ ρBC.m).PosDef := by
    rw [← hu_mat]
    exact posDef_uniform_prod_of_posDef hBC
  have hprod_red_pd : ((((c : ℝ) : ℂ) • (1 : Matrix d₁ d₁ ℂ)) ⊗ₖ (trCloc ρBC).m).PosDef := by
    rw [← hu_mat]
    exact posDef_uniform_prod_of_posDef hBred
  have hB_eq : B.m = ((((c : ℝ) : ℂ) • (1 : Matrix d₁ d₁ ℂ)) ⊗ₖ ρBC.m).submatrix
      (Equiv.prodAssoc d₁ d₂ d₃) (Equiv.prodAssoc d₁ d₂ d₃) := by
    change ((MState.uniform : MState d₁).prod ρBC).m.submatrix _ _ = _
    rw [show ((MState.uniform : MState d₁).prod ρBC).m = (MState.uniform : MState d₁).m ⊗ₖ ρBC.m from rfl, hu_mat]
  have hTB_eq : (trC B).m = (((c : ℝ) : ℂ) • (1 : Matrix d₁ d₁ ℂ)) ⊗ₖ (trCloc ρBC).m := by
    rw [cptpMap_traceRight_apply_ewr B, cptpMap_traceRight_apply_ewr ρBC]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [B, MState.traceRight_M, MState.m, MState.assoc', MState.relabel_m, MState.prod,
      HermitianMat.traceRight_mat, HermitianMat.kronecker_mat, Matrix.traceRight_apply,
      Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.kronecker_apply, ← Finset.mul_sum]
    have : (MState.uniform : MState d₁).M.mat i₁ i₂ = (((c : ℝ) : ℂ) • (1 : Matrix d₁ d₁ ℂ)) i₁ i₂ :=
      congrFun₂ hu_mat i₁ i₂
    rw [this]
  have hcpow_B : ∀ z : ℂ, hB.cpow z =
      (((c : ℂ) ^ z • (1 : Matrix d₁ d₁ ℂ)) ⊗ₖ hBC.cpow z).submatrix
        (Equiv.prodAssoc d₁ d₂ d₃) (Equiv.prodAssoc d₁ d₂ d₃) := fun z => by
    have hB' : (((((c : ℝ) : ℂ) • (1 : Matrix d₁ d₁ ℂ)) ⊗ₖ ρBC.m).submatrix
        (Equiv.prodAssoc d₁ d₂ d₃) (Equiv.prodAssoc d₁ d₂ d₃)).PosDef := by
      rwa [← hB_eq]
    have h1 := cpow_relabel_equiv hprod_pd (Equiv.prodAssoc d₁ d₂ d₃) hB' z
    rw [cpow_smul_one_kronecker hc hBC hprod_pd z] at h1
    have hcongr : ∀ {M₁ M₂ : Matrix ((d₁ × d₂) × d₃) ((d₁ × d₂) × d₃) ℂ}
        (h₁ : M₁.PosDef) (h₂ : M₂.PosDef), M₁ = M₂ → h₁.cpow z = h₂.cpow z := by
      rintro _ _ _ _ rfl; rfl
    exact (hcongr hB hB' hB_eq).trans h1
  have hcpow_TB : ∀ z : ℂ, hTB.cpow z =
      ((c : ℂ) ^ z • (1 : Matrix d₁ d₁ ℂ)) ⊗ₖ hBred.cpow z := fun z => by
    have hcongr : ∀ {M₁ M₂ : Matrix (d₁ × d₂) (d₁ × d₂) ℂ}
        (h₁ : M₁.PosDef) (h₂ : M₂.PosDef), M₁ = M₂ → h₁.cpow z = h₂.cpow z := by
      rintro _ _ _ _ rfl; rfl
    exact (hcongr hTB hprod_red_pd hTB_eq).trans (cpow_smul_one_kronecker hc hBred hprod_red_pd z)
  have hbasis : ∀ (X₁ : Matrix d₁ d₁ ℂ) (X₂ : Matrix d₂ d₂ ℂ),
      rotatedPetzMap trC hB hTB t (X₁ ⊗ₖ X₂) =
        (liftLocalChannel d₁ (ssaLocalRotatedPetzCPTP hρ t)).map (X₁ ⊗ₖ X₂) := by
    intro X₁ X₂
    let z₁ : ℂ := ((1 : ℂ) + Complex.I * (t : ℂ)) / 2
    let z₂ : ℂ := ((1 : ℂ) - Complex.I * (t : ℂ)) / 2
    have hmul_sub : ∀ (M N : Matrix (d₁ × (d₂ × d₃)) (d₁ × (d₂ × d₃)) ℂ),
        M.submatrix (Equiv.prodAssoc d₁ d₂ d₃) (Equiv.prodAssoc d₁ d₂ d₃) *
          N.submatrix (Equiv.prodAssoc d₁ d₂ d₃) (Equiv.prodAssoc d₁ d₂ d₃) =
        (M * N).submatrix (Equiv.prodAssoc d₁ d₂ d₃) (Equiv.prodAssoc d₁ d₂ d₃) := fun M N => by
      ext i j
      simp only [Matrix.mul_apply, Matrix.submatrix_apply]
      exact (Equiv.prodAssoc d₁ d₂ d₃).sum_comp (fun p => M (Equiv.prodAssoc d₁ d₂ d₃ i) p * N p (Equiv.prodAssoc d₁ d₂ d₃ j))
    have hadj_kron : Matrix.adjointMap trC.map
        ((((c : ℂ) ^ (-z₁) • (1 : Matrix d₁ d₁ ℂ)) ⊗ₖ hBred.cpow (-z₁)) * (X₁ ⊗ₖ X₂) *
          (((c : ℂ) ^ (-z₂) • (1 : Matrix d₁ d₁ ℂ)) ⊗ₖ hBred.cpow (-z₂))) =
        ((((c : ℂ) ^ (-z₁) * (c : ℂ) ^ (-z₂)) • X₁) ⊗ₖ
          (Matrix.adjointMap trCloc.map (hBred.cpow (-z₁) * X₂ * hBred.cpow (-z₂)))).submatrix
          (Equiv.prodAssoc d₁ d₂ d₃) (Equiv.prodAssoc d₁ d₂ d₃) := by
      rw [adjointMap_traceRight_apply, adjointMap_traceRight_apply,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      ext ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩
      simp only [Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.kronecker_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
      ring
    have hscalar_cancel : (c : ℂ) ^ z₁ * ((c : ℂ) ^ (-z₁) * (c : ℂ) ^ (-z₂)) * (c : ℂ) ^ z₂ = 1 := by
      have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      calc (c : ℂ) ^ z₁ * ((c : ℂ) ^ (-z₁) * (c : ℂ) ^ (-z₂)) * (c : ℂ) ^ z₂
          = ((c : ℂ) ^ z₁ * (c : ℂ) ^ (-z₁)) * ((c : ℂ) ^ (-z₂) * (c : ℂ) ^ z₂) := by ring
        _ = (c : ℂ) ^ (z₁ + -z₁) * (c : ℂ) ^ (-z₂ + z₂) := by
            rw [← Complex.cpow_add _ _ hc0, ← Complex.cpow_add _ _ hc0]
        _ = 1 := by simp
    have hlhs : rotatedPetzMap trC hB hTB t (X₁ ⊗ₖ X₂) =
        (X₁ ⊗ₖ rotatedPetzMap trCloc hBC hBred t X₂).submatrix
          (Equiv.prodAssoc d₁ d₂ d₃) (Equiv.prodAssoc d₁ d₂ d₃) := by
      have hnz1 : -((1 : ℂ) + Complex.I * (t : ℂ)) / 2 = -z₁ := by simp only [z₁]; ring
      have hnz2 : -((1 : ℂ) - Complex.I * (t : ℂ)) / 2 = -z₂ := by simp only [z₂]; ring
      simp only [rotatedPetzMap, LinearMap.coe_mk, AddHom.coe_mk, hnz1, hnz2]
      change hB.cpow z₁ * Matrix.adjointMap trC.map (hTB.cpow (-z₁) * (X₁ ⊗ₖ X₂) * hTB.cpow (-z₂)) *
          hB.cpow z₂ =
        (X₁ ⊗ₖ (hBC.cpow z₁ * Matrix.adjointMap trCloc.map (hBred.cpow (-z₁) * X₂ * hBred.cpow (-z₂)) *
          hBC.cpow z₂)).submatrix (Equiv.prodAssoc d₁ d₂ d₃) (Equiv.prodAssoc d₁ d₂ d₃)
      rw [hcpow_B z₁, hcpow_B z₂, hcpow_TB (-z₁), hcpow_TB (-z₂), hadj_kron,
        hmul_sub, hmul_sub, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      congr 1
      have hX1 : ((c : ℂ) ^ z₁ • (1 : Matrix d₁ d₁ ℂ)) *
          (((c : ℂ) ^ (-z₁) * (c : ℂ) ^ (-z₂)) • X₁) *
          ((c : ℂ) ^ z₂ • (1 : Matrix d₁ d₁ ℂ)) = X₁ := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
        rw [show (c : ℂ) ^ z₂ * ((c : ℂ) ^ (-z₁) * (c : ℂ) ^ (-z₂) * (c : ℂ) ^ z₁) =
            (c : ℂ) ^ z₁ * ((c : ℂ) ^ (-z₁) * (c : ℂ) ^ (-z₂)) * (c : ℂ) ^ z₂ by ring,
          hscalar_cancel, one_smul]
      rw [hX1]
    exact hlhs.trans (liftLocalChannel_apply_kron (ssaLocalRotatedPetzCPTP hρ t) X₁ X₂).symm
  conv_lhs => rw [matrix_prod_decomp Y]
  conv_rhs => rw [matrix_prod_decomp Y]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
    Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
  congr 1
  exact hbasis _ _

theorem universalPetzCPTP_ssa_eq_liftLocal [Nonempty d₁] {ρ : MState (d₁ × d₂ × d₃)} (hρ : ρ.m.PosDef) :
    let trC : CPTPMap ((d₁ × d₂) × d₃) (d₁ × d₂) := CPTPMap.traceRight
    let B : MState ((d₁ × d₂) × d₃) := ((MState.uniform : MState d₁).prod ρ.traceLeft).assoc'
    let hB : B.m.PosDef := posDef_relabel_of_posDef
      (posDef_uniform_prod_of_posDef (posDef_traceLeft_of_posDef hρ)) (Equiv.prodAssoc d₁ d₂ d₃)
    let hTB : (trC B).m.PosDef := by
      rw [cptpMap_traceRight_apply_ewr]
      exact posDef_traceRight_of_posDef hB
    universalPetzCPTP trC hB hTB = liftLocalChannel d₁ (ssaLocalUniversalPetzCPTP hρ) := by
  intro trC B hB hTB
  apply CPTPMap.ext
  apply LinearMap.ext
  intro Y
  have hbasis : ∀ (X₁ : Matrix d₁ d₁ ℂ) (X₂ : Matrix d₂ d₂ ℂ),
      universalPetzMap trC hB hTB (X₁ ⊗ₖ X₂) =
        (liftLocalChannel d₁ (ssaLocalUniversalPetzCPTP hρ)).map (X₁ ⊗ₖ X₂) := by
    intro X₁ X₂
    rw [liftLocalChannel_apply_kron]
    ext ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩
    change (∫ t : ℝ, (beta0 t : ℂ) * rotatedPetzMap trC hB hTB t (X₁ ⊗ₖ X₂) ((a₁, b₁), c₁) ((a₂, b₂), c₂)) = _
    have hpt_k : ∀ t : ℝ, rotatedPetzMap trC hB hTB t (X₁ ⊗ₖ X₂) ((a₁, b₁), c₁) ((a₂, b₂), c₂) =
        X₁ a₁ a₂ * (ssaLocalRotatedPetzCPTP hρ t).map X₂ (b₁, c₁) (b₂, c₂) := fun t => by
      have h1 := congrArg (fun C => C.map (X₁ ⊗ₖ X₂)) (rotatedPetzCPTP_ssa_eq_liftLocal hρ t)
      rw [liftLocalChannel_apply_kron] at h1
      exact congrFun₂ h1 ((a₁, b₁), c₁) ((a₂, b₂), c₂)
    simp_rw [hpt_k]
    have hpull : (fun t : ℝ => (beta0 t : ℂ) * (X₁ a₁ a₂ * (ssaLocalRotatedPetzCPTP hρ t).map X₂ (b₁, c₁) (b₂, c₂))) =
        fun t : ℝ => X₁ a₁ a₂ * ((beta0 t : ℂ) * (ssaLocalRotatedPetzCPTP hρ t).map X₂ (b₁, c₁) (b₂, c₂)) := by
      funext t; ring
    rw [hpull, integral_const_mul]
    rfl
  conv_lhs => rw [matrix_prod_decomp Y]
  conv_rhs => rw [matrix_prod_decomp Y]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
    Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
  congr 1
  exact hbasis _ _

/-- For a full-rank state of three systems, the conditional mutual information is zero exactly when the Petz
channel, acting on the middle system alone, rebuilds the state after the third system is lost. -/
theorem ssa_exact_recovery_local_iff [Nonempty d₁] {ρ : MState (d₁ × d₂ × d₃)} (hρ : ρ.m.PosDef) :
    qcmi ρ = 0 ↔ liftLocalChannel d₁ (ssaLocalRotatedPetzCPTP hρ 0) ρ.assoc'.traceRight = ρ.assoc' := by
  have h1 := ssa_exact_recovery_iff hρ
  have h2 := rotatedPetzCPTP_ssa_eq_liftLocal hρ 0
  have htr : (CPTPMap.traceRight : CPTPMap ((d₁ × d₂) × d₃) (d₁ × d₂)) ρ.assoc' = ρ.assoc'.traceRight :=
    cptpMap_traceRight_apply_ewr ρ.assoc'
  dsimp only [petzRecoveryCPTP] at h1
  rw [h2, htr] at h1
  exact h1

/-- For a full-rank state of three systems, a channel on the middle system alone rebuilds the lost third system
with root fidelity `F` such that `-2 log F ≤ I(A:C|B)`. Small conditional mutual information means good
recovery. -/
theorem fawzi_renner_universal_local_recovery_bound [Nonempty d₁] {ρ : MState (d₁ × d₂ × d₃)}
    (hρ : ρ.m.PosDef) :
    let R_loc : CPTPMap d₂ (d₂ × d₃) := ssaLocalUniversalPetzCPTP hρ
    let F_loc : ℝ := uhlmannRootFidelity ρ.assoc' (liftLocalChannel d₁ R_loc ρ.assoc'.traceRight)
    0 < F_loc ∧ F_loc ≤ 1 ∧
    -2 * Real.log F_loc ≤ qcmi ρ ∧
    Real.exp (-(qcmi ρ)) ≤ F_loc ^ 2 := by
  intro R_loc F_loc
  let trC : CPTPMap ((d₁ × d₂) × d₃) (d₁ × d₂) := CPTPMap.traceRight
  let A : MState ((d₁ × d₂) × d₃) := ρ.assoc'
  let B : MState ((d₁ × d₂) × d₃) := ((MState.uniform : MState d₁).prod ρ.traceLeft).assoc'
  have hA : A.m.PosDef := posDef_relabel_of_posDef hρ (Equiv.prodAssoc d₁ d₂ d₃)
  have hB : B.m.PosDef := posDef_relabel_of_posDef
    (posDef_uniform_prod_of_posDef (posDef_traceLeft_of_posDef hρ)) (Equiv.prodAssoc d₁ d₂ d₃)
  have hTA : (trC A).m.PosDef := by
    rw [cptpMap_traceRight_apply_ewr]; exact posDef_traceRight_of_posDef hA
  have hTB : (trC B).m.PosDef := by
    rw [cptpMap_traceRight_apply_ewr]; exact posDef_traceRight_of_posDef hB
  have hj := jrsww_universal_petz_recovery_bound trC hA hB hTA hTB
  have hloc : universalPetzCPTP trC hB hTB (trC A) = liftLocalChannel d₁ R_loc ρ.assoc'.traceRight := by
    rw [universalPetzCPTP_ssa_eq_liftLocal hρ, cptpMap_traceRight_apply_ewr]
  have hdiff := qcmi_eq_relativeEntropy_diff hρ
  dsimp only [F_loc]
  rw [← hloc]
  rw [← hdiff] at hj
  exact hj

private def tripartiteMarkovState : MState (Fin 2 × Fin 2 × Fin 2) :=
  qubitDiagThreeQuarter.prod ((MState.uniform : MState (Fin 2)).prod qubitDiagThreeQuarter)

private lemma tripartiteMarkovState_posDef : tripartiteMarkovState.m.PosDef := by
  have hdiag : tripartiteMarkovState.m = Matrix.diagonal (fun p : Fin 2 × Fin 2 × Fin 2 =>
      (if p.1 = 0 then ((3 / 4 : ℝ) : ℂ) else ((1 / 4 : ℝ) : ℂ)) *
      ((2⁻¹ : ℝ) : ℂ) *
      (if p.2.2 = 0 then ((3 / 4 : ℝ) : ℂ) else ((1 / 4 : ℝ) : ℂ))) := by
    ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
    simp only [tripartiteMarkovState, MState.prod, MState.m, HermitianMat.kronecker_mat,
      Matrix.kronecker_apply, Matrix.diagonal_apply]
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases c₁ <;>
      fin_cases a₂ <;> fin_cases b₂ <;> fin_cases c₂ <;>
      simp [qubitDiagThreeQuarter, MState.uniform, MState.coe_ofClassical,
        HermitianMat.diagonal_mat, ProbDistribution.uniform_def, mul_assoc]
  rw [hdiag, Matrix.posDef_diagonal_iff]
  intro ⟨a, b, c⟩
  fin_cases a <;> fin_cases c <;> (rw [RCLike.pos_iff]; constructor <;> norm_num)

private lemma tripartiteMarkovState_traceRight :
    tripartiteMarkovState.assoc'.traceRight =
      qubitDiagThreeQuarter.prod (MState.uniform : MState (Fin 2)) := by
  apply MState.ext_m
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [tripartiteMarkovState, MState.assoc', MState.relabel_m, MState.traceRight_M,
    MState.prod, MState.m, HermitianMat.traceRight_mat, HermitianMat.kronecker_mat,
    Matrix.traceRight_apply, Matrix.submatrix_apply, Equiv.prodAssoc_apply,
    Matrix.kronecker_apply, Fin.sum_univ_two]
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [qubitDiagThreeQuarter, MState.uniform, MState.coe_ofClassical,
      HermitianMat.diagonal_mat, ProbDistribution.uniform_def] <;> norm_num

/-- A full-rank state of three qubits with zero conditional mutual information, recovered exactly. -/
theorem ssa_tripartite_markov_witness :
    ∃ (ρ : MState (Fin 2 × Fin 2 × Fin 2)) (hρ : ρ.m.PosDef),
      qcmi ρ = 0 ∧
      liftLocalChannel (Fin 2) (ssaLocalRotatedPetzCPTP hρ 0) ρ.assoc'.traceRight = ρ.assoc' ∧
      liftLocalChannel (Fin 2) (ssaLocalUniversalPetzCPTP hρ) ρ.assoc'.traceRight = ρ.assoc' ∧
      uhlmannRootFidelity ρ.assoc'
        (liftLocalChannel (Fin 2) (ssaLocalUniversalPetzCPTP hρ) ρ.assoc'.traceRight) = 1 := by
  have htrL : tripartiteMarkovState.traceLeft =
      (MState.uniform : MState (Fin 2)).prod qubitDiagThreeQuarter := by
    simp [tripartiteMarkovState]
  have htrB : (CPTPMap.traceRight : CPTPMap (Fin 2 × Fin 2) (Fin 2)) tripartiteMarkovState.traceLeft =
      (MState.uniform : MState (Fin 2)) := by
    rw [cptpMap_traceRight_apply_ewr, htrL]; simp
  have hrot0 : liftLocalChannel (Fin 2) (ssaLocalRotatedPetzCPTP tripartiteMarkovState_posDef 0)
      tripartiteMarkovState.assoc'.traceRight = tripartiteMarkovState.assoc' := by
    have hloc_rec : ssaLocalRotatedPetzCPTP tripartiteMarkovState_posDef 0 (MState.uniform : MState (Fin 2)) =
        tripartiteMarkovState.traceLeft := by
      rw [← htrB]
      exact rotatedPetzCPTP_recover_reference (CPTPMap.traceRight : CPTPMap (Fin 2 × Fin 2) (Fin 2))
        (posDef_traceLeft_of_posDef tripartiteMarkovState_posDef)
        (by rw [cptpMap_traceRight_apply_ewr]; exact posDef_traceRight_of_posDef (posDef_traceLeft_of_posDef tripartiteMarkovState_posDef)) 0
    rw [tripartiteMarkovState_traceRight]
    apply MState.ext_m
    change (liftLocalChannel (Fin 2) (ssaLocalRotatedPetzCPTP tripartiteMarkovState_posDef 0)).map
      (qubitDiagThreeQuarter.m ⊗ₖ (MState.uniform : MState (Fin 2)).m) = _
    rw [liftLocalChannel_apply_kron]
    change (qubitDiagThreeQuarter.m ⊗ₖ
      (ssaLocalRotatedPetzCPTP tripartiteMarkovState_posDef 0 (MState.uniform : MState (Fin 2))).m).submatrix _ _ = _
    rw [hloc_rec, htrL]
    rfl
  have hqcmi0 : qcmi tripartiteMarkovState = 0 :=
    (ssa_exact_recovery_local_iff tripartiteMarkovState_posDef).mpr hrot0
  have huniv : liftLocalChannel (Fin 2) (ssaLocalUniversalPetzCPTP tripartiteMarkovState_posDef)
      tripartiteMarkovState.assoc'.traceRight = tripartiteMarkovState.assoc' := by
    have hloc_rec : ssaLocalUniversalPetzCPTP tripartiteMarkovState_posDef (MState.uniform : MState (Fin 2)) =
        tripartiteMarkovState.traceLeft := by
      rw [← htrB]
      exact universalPetzCPTP_recover_reference (CPTPMap.traceRight : CPTPMap (Fin 2 × Fin 2) (Fin 2))
        (posDef_traceLeft_of_posDef tripartiteMarkovState_posDef)
        (by rw [cptpMap_traceRight_apply_ewr]; exact posDef_traceRight_of_posDef (posDef_traceLeft_of_posDef tripartiteMarkovState_posDef))
    rw [tripartiteMarkovState_traceRight]
    apply MState.ext_m
    change (liftLocalChannel (Fin 2) (ssaLocalUniversalPetzCPTP tripartiteMarkovState_posDef)).map
      (qubitDiagThreeQuarter.m ⊗ₖ (MState.uniform : MState (Fin 2)).m) = _
    rw [liftLocalChannel_apply_kron]
    change (qubitDiagThreeQuarter.m ⊗ₖ
      (ssaLocalUniversalPetzCPTP tripartiteMarkovState_posDef (MState.uniform : MState (Fin 2))).m).submatrix _ _ = _
    rw [hloc_rec, htrL]
    rfl
  refine ⟨tripartiteMarkovState, tripartiteMarkovState_posDef, hqcmi0, hrot0, huniv, ?_⟩
  rw [huniv]
  exact uhlmannRootFidelity_self _

private def tripartiteNonMarkovState : MState (Fin 2 × Fin 2 × Fin 2) where
  M := ⟨Matrix.diagonal fun p : Fin 2 × Fin 2 × Fin 2 =>
      if p.1 = p.2.2 then ((3 / 16 : ℝ) : ℂ) else ((1 / 16 : ℝ) : ℂ), by
    ext p q
    by_cases h : p = q
    · subst h; by_cases h1 : p.1 = p.2.2 <;> simp [h1]
    · simp [h, Ne.symm h]⟩
  nonneg := by
    have hpsd : (Matrix.diagonal fun p : Fin 2 × Fin 2 × Fin 2 =>
        if p.1 = p.2.2 then ((3 / 16 : ℝ) : ℂ) else ((1 / 16 : ℝ) : ℂ)).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro ⟨a, b, c⟩
      fin_cases a <;> fin_cases c <;> (rw [RCLike.nonneg_iff]; constructor <;> norm_num)
    exact HermitianMat.zero_le_iff.mpr hpsd
  tr := by
    change (Matrix.diagonal fun p : Fin 2 × Fin 2 × Fin 2 =>
      if p.1 = p.2.2 then ((3 / 16 : ℝ) : ℂ) else ((1 / 16 : ℝ) : ℂ)).trace.re = 1
    simp only [Matrix.trace_diagonal, Fintype.sum_prod_type, Fin.sum_univ_two,
      Complex.add_re, Complex.ofReal_re]
    norm_num

private lemma tripartiteNonMarkovState_posDef : tripartiteNonMarkovState.m.PosDef := by
  change (Matrix.diagonal fun p : Fin 2 × Fin 2 × Fin 2 =>
    if p.1 = p.2.2 then ((3 / 16 : ℝ) : ℂ) else ((1 / 16 : ℝ) : ℂ)).PosDef
  rw [Matrix.posDef_diagonal_iff]
  intro ⟨a, b, c⟩
  fin_cases a <;> fin_cases c <;> (rw [RCLike.pos_iff]; constructor <;> norm_num)

private lemma tripartiteNonMarkovState_no_local_recovery
    (R : CPTPMap (Fin 2) (Fin 2 × Fin 2)) :
    liftLocalChannel (Fin 2) R tripartiteNonMarkovState.assoc'.traceRight ≠ tripartiteNonMarkovState.assoc' := by
  intro heq
  have htrR : tripartiteNonMarkovState.assoc'.traceRight =
      (MState.uniform : MState (Fin 2)).prod (MState.uniform : MState (Fin 2)) := by
    apply MState.ext_m
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [tripartiteNonMarkovState, MState.assoc', MState.relabel_m, MState.traceRight_M,
        MState.prod, MState.uniform, MState.coe_ofClassical, MState.m,
        HermitianMat.traceRight_mat, HermitianMat.kronecker_mat, HermitianMat.diagonal_mat,
        Matrix.traceRight_apply, Matrix.kronecker_apply,
        ProbDistribution.uniform_def, Fin.sum_univ_two] <;> norm_num
  rw [htrR] at heq
  have hprod_eq : (liftLocalChannel (Fin 2) R ((MState.uniform : MState (Fin 2)).prod (MState.uniform : MState (Fin 2)))).m =
      ((MState.uniform : MState (Fin 2)).m ⊗ₖ (R (MState.uniform : MState (Fin 2))).m).submatrix
        (Equiv.prodAssoc (Fin 2) (Fin 2) (Fin 2)) (Equiv.prodAssoc (Fin 2) (Fin 2) (Fin 2)) :=
    liftLocalChannel_apply_kron R _ _
  have hu0 : (MState.uniform : MState (Fin 2)).m 0 0 = ((2 : ℝ)⁻¹ : ℂ) := by
    simp [MState.uniform, MState.coe_ofClassical, MState.m, HermitianMat.diagonal_mat,
      ProbDistribution.uniform_def]
  have hu1 : (MState.uniform : MState (Fin 2)).m 1 1 = ((2 : ℝ)⁻¹ : ℂ) := by
    simp [MState.uniform, MState.coe_ofClassical, MState.m, HermitianMat.diagonal_mat,
      ProbDistribution.uniform_def]
  have h000 := congrArg (fun τ : MState ((Fin 2 × Fin 2) × Fin 2) => τ.m ((0, 0), 0) ((0, 0), 0)) heq
  have h100 := congrArg (fun τ : MState ((Fin 2 × Fin 2) × Fin 2) => τ.m ((1, 0), 0) ((1, 0), 0)) heq
  rw [hprod_eq] at h000 h100
  simp only [Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.kronecker_apply, hu0, hu1] at h000 h100
  have hr000 : tripartiteNonMarkovState.assoc'.m ((0, 0), 0) ((0, 0), 0) = ((3 / 16 : ℝ) : ℂ) := by
    simp [tripartiteNonMarkovState, MState.assoc', MState.relabel_m, MState.m]
  have hr100 : tripartiteNonMarkovState.assoc'.m ((1, 0), 0) ((1, 0), 0) = ((1 / 16 : ℝ) : ℂ) := by
    simp [tripartiteNonMarkovState, MState.assoc', MState.relabel_m, MState.m]
  rw [hr000] at h000
  rw [hr100] at h100
  rw [h000] at h100
  have hre := congrArg Complex.re h100
  norm_num at hre

/-- A full-rank state of three qubits that no channel on the middle qubit recovers exactly. -/
theorem ssa_tripartite_nonmarkov_negative_control :
    ∃ (ρ : MState (Fin 2 × Fin 2 × Fin 2)) (hρ : ρ.m.PosDef),
      0 < qcmi ρ ∧
      (∀ R : CPTPMap (Fin 2) (Fin 2 × Fin 2), liftLocalChannel (Fin 2) R ρ.assoc'.traceRight ≠ ρ.assoc') ∧
      liftLocalChannel (Fin 2) (ssaLocalUniversalPetzCPTP hρ) ρ.assoc'.traceRight ≠ ρ.assoc' := by
  refine ⟨tripartiteNonMarkovState, tripartiteNonMarkovState_posDef, ?_,
    tripartiteNonMarkovState_no_local_recovery,
    tripartiteNonMarkovState_no_local_recovery _⟩
  have hnn : 0 ≤ qcmi tripartiteNonMarkovState := by
    unfold qcmi
    linarith [Sᵥₙ_strong_subadditivity tripartiteNonMarkovState]
  refine lt_of_le_of_ne hnn fun h0 => ?_
  exact tripartiteNonMarkovState_no_local_recovery (ssaLocalRotatedPetzCPTP tripartiteNonMarkovState_posDef 0)
    ((ssa_exact_recovery_local_iff tripartiteNonMarkovState_posDef).mp h0.symm)

end SSALocalityAndTripartiteWitnesses

section RecoveryWithReference

variable {dIn dOut dR : Type u}
  [Fintype dIn] [DecidableEq dIn] [Fintype dOut] [DecidableEq dOut]
  [Fintype dR] [DecidableEq dR]

private lemma id_prod_apply_prod [Nonempty dR] (N : CPTPMap dIn dOut) (σ : MState dIn) :
    ((CPTPMap.id (dIn := dR)).prod N) ((MState.uniform : MState dR).prod σ) =
      (MState.uniform : MState dR).prod (N σ) := by
  apply MState.ext_m
  simp only [CPTPMap.prod, CPTPMap.id, MState.prod, MState.m, HermitianMat.kronecker_mat]
  change (MatrixMap.kron (MatrixMap.id dR ℂ) N.map) ((MState.uniform : MState dR).m ⊗ₖ σ.m) = _
  rw [MatrixMap.kron_map_of_kron_state, MatrixMap.id_apply]
  rfl

private lemma adjointMap_id_prod_kron (N : CPTPMap dIn dOut)
    (X₁ : Matrix dR dR ℂ) (X₂ : Matrix dOut dOut ℂ) :
    Matrix.adjointMap ((CPTPMap.id (dIn := dR)).prod N).map (X₁ ⊗ₖ X₂) =
      X₁ ⊗ₖ Matrix.adjointMap N.map X₂ := by
  obtain ⟨K, hK, _⟩ := exists_kraus_cptp N
  let K' : dOut × dIn → Matrix (dR × dOut) (dR × dIn) ℂ := fun r => (1 : Matrix dR dR ℂ) ⊗ₖ K r
  have hK' : ((CPTPMap.id (dIn := dR)).prod N).map = MatrixMap.of_kraus K' K' := by
    apply LinearMap.ext
    intro Y
    rw [matrix_prod_decomp Y]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
      Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
    congr 1
    simp only [CPTPMap.prod, CPTPMap.id, MatrixMap.of_kraus_apply, K']
    rw [MatrixMap.kron_map_of_kron_state, MatrixMap.id_apply, hK, MatrixMap.of_kraus_apply]
    ext ⟨r₁, s₁⟩ ⟨r₂, s₂⟩
    simp only [Matrix.kronecker_apply, Matrix.sum_apply, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Finset.mul_sum]
  rw [adjointMap_eq_of_kraus _ K' hK' (X₁ ⊗ₖ X₂), adjointMap_eq_of_kraus N K hK X₂]
  ext ⟨r₁, s₁⟩ ⟨r₂, s₂⟩
  simp only [K', Matrix.sum_apply, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.kronecker_apply, Finset.mul_sum]

theorem rotatedPetzCPTP_id_prod_eq_id_prod [Nonempty dR] (N : CPTPMap dIn dOut)
    {σ : MState dIn} (hσ : σ.m.PosDef) (hNσ : (N σ).m.PosDef) (t : ℝ) :
    let N_R : CPTPMap (dR × dIn) (dR × dOut) := (CPTPMap.id (dIn := dR)).prod N
    let σ_R : MState (dR × dIn) := (MState.uniform : MState dR).prod σ
    let hσ_R : σ_R.m.PosDef := posDef_uniform_prod_of_posDef hσ
    let hNσ_R : (N_R σ_R).m.PosDef := by
      rw [id_prod_apply_prod]
      exact posDef_uniform_prod_of_posDef hNσ
    rotatedPetzCPTP N_R hσ_R hNσ_R t = (CPTPMap.id (dIn := dR)).prod (rotatedPetzCPTP N hσ hNσ t) := by
  intro N_R σ_R hσ_R hNσ_R
  apply CPTPMap.ext
  apply LinearMap.ext
  intro Y
  let c : ℝ := (Fintype.card dR : ℝ)⁻¹
  have hc : 0 < c := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hu_mat : (MState.uniform : MState dR).m = ((c : ℝ) : ℂ) • (1 : Matrix dR dR ℂ) := by
    ext i j
    simp only [MState.uniform, MState.coe_ofClassical, MState.m, HermitianMat.diagonal_mat,
      Matrix.diagonal_apply, ProbDistribution.uniform_def, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, c]
    by_cases h : i = j <;> simp [h]
  have hσR_eq : σ_R.m = (((c : ℝ) : ℂ) • (1 : Matrix dR dR ℂ)) ⊗ₖ σ.m := by
    change (MState.uniform : MState dR).m ⊗ₖ σ.m = _
    rw [hu_mat]
  have hNσR_eq : (N_R σ_R).m = (((c : ℝ) : ℂ) • (1 : Matrix dR dR ℂ)) ⊗ₖ (N σ).m := by
    rw [id_prod_apply_prod]
    change (MState.uniform : MState dR).m ⊗ₖ (N σ).m = _
    rw [hu_mat]
  have hprod_pd : ((((c : ℝ) : ℂ) • (1 : Matrix dR dR ℂ)) ⊗ₖ σ.m).PosDef := by
    rwa [← hσR_eq]
  have hNprod_pd : ((((c : ℝ) : ℂ) • (1 : Matrix dR dR ℂ)) ⊗ₖ (N σ).m).PosDef := by
    rwa [← hNσR_eq]
  have hcpow_σR : ∀ z : ℂ, hσ_R.cpow z = ((c : ℂ) ^ z • (1 : Matrix dR dR ℂ)) ⊗ₖ hσ.cpow z := fun z => by
    have hcongr : ∀ {M₁ M₂ : Matrix (dR × dIn) (dR × dIn) ℂ}
        (h₁ : M₁.PosDef) (h₂ : M₂.PosDef), M₁ = M₂ → h₁.cpow z = h₂.cpow z := by
      rintro _ _ _ _ rfl; rfl
    exact (hcongr hσ_R hprod_pd hσR_eq).trans (cpow_smul_one_kronecker hc hσ hprod_pd z)
  have hcpow_NσR : ∀ z : ℂ, hNσ_R.cpow z = ((c : ℂ) ^ z • (1 : Matrix dR dR ℂ)) ⊗ₖ hNσ.cpow z := fun z => by
    have hcongr : ∀ {M₁ M₂ : Matrix (dR × dOut) (dR × dOut) ℂ}
        (h₁ : M₁.PosDef) (h₂ : M₂.PosDef), M₁ = M₂ → h₁.cpow z = h₂.cpow z := by
      rintro _ _ _ _ rfl; rfl
    exact (hcongr hNσ_R hNprod_pd hNσR_eq).trans (cpow_smul_one_kronecker hc hNσ hNprod_pd z)
  have hbasis : ∀ (X₁ : Matrix dR dR ℂ) (X₂ : Matrix dOut dOut ℂ),
      rotatedPetzMap N_R hσ_R hNσ_R t (X₁ ⊗ₖ X₂) =
        ((CPTPMap.id (dIn := dR)).prod (rotatedPetzCPTP N hσ hNσ t)).map (X₁ ⊗ₖ X₂) := by
    intro X₁ X₂
    let z₁ : ℂ := ((1 : ℂ) + Complex.I * (t : ℂ)) / 2
    let z₂ : ℂ := ((1 : ℂ) - Complex.I * (t : ℂ)) / 2
    have hnz1 : -((1 : ℂ) + Complex.I * (t : ℂ)) / 2 = -z₁ := by simp only [z₁]; ring
    have hnz2 : -((1 : ℂ) - Complex.I * (t : ℂ)) / 2 = -z₂ := by simp only [z₂]; ring
    have hscalar_cancel : (c : ℂ) ^ z₁ * ((c : ℂ) ^ (-z₁) * (c : ℂ) ^ (-z₂)) * (c : ℂ) ^ z₂ = 1 := by
      have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      calc (c : ℂ) ^ z₁ * ((c : ℂ) ^ (-z₁) * (c : ℂ) ^ (-z₂)) * (c : ℂ) ^ z₂
          = ((c : ℂ) ^ z₁ * (c : ℂ) ^ (-z₁)) * ((c : ℂ) ^ (-z₂) * (c : ℂ) ^ z₂) := by ring
        _ = (c : ℂ) ^ (z₁ + -z₁) * (c : ℂ) ^ (-z₂ + z₂) := by
            rw [← Complex.cpow_add _ _ hc0, ← Complex.cpow_add _ _ hc0]
        _ = 1 := by simp
    simp only [CPTPMap.prod, CPTPMap.id]
    rw [MatrixMap.kron_map_of_kron_state, MatrixMap.id_apply]
    simp only [rotatedPetzCPTP, rotatedPetzMap, LinearMap.coe_mk, AddHom.coe_mk, hnz1, hnz2]
    change hσ_R.cpow z₁ * Matrix.adjointMap N_R.map (hNσ_R.cpow (-z₁) * (X₁ ⊗ₖ X₂) * hNσ_R.cpow (-z₂)) *
        hσ_R.cpow z₂ =
      X₁ ⊗ₖ (hσ.cpow z₁ * Matrix.adjointMap N.map (hNσ.cpow (-z₁) * X₂ * hNσ.cpow (-z₂)) * hσ.cpow z₂)
    rw [hcpow_σR z₁, hcpow_σR z₂, hcpow_NσR (-z₁), hcpow_NσR (-z₂),
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    have hmid_smul : ((c : ℂ) ^ (-z₁) • (1 : Matrix dR dR ℂ)) * X₁ * ((c : ℂ) ^ (-z₂) • (1 : Matrix dR dR ℂ)) =
        ((c : ℂ) ^ (-z₁) * (c : ℂ) ^ (-z₂)) • X₁ := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, mul_comm]
    rw [hmid_smul, adjointMap_id_prod_kron N, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    have hX1 : ((c : ℂ) ^ z₁ • (1 : Matrix dR dR ℂ)) * (((c : ℂ) ^ (-z₁) * (c : ℂ) ^ (-z₂)) • X₁) *
        ((c : ℂ) ^ z₂ • (1 : Matrix dR dR ℂ)) = X₁ := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
      rw [show (c : ℂ) ^ z₂ * ((c : ℂ) ^ (-z₁) * (c : ℂ) ^ (-z₂) * (c : ℂ) ^ z₁) =
          (c : ℂ) ^ z₁ * ((c : ℂ) ^ (-z₁) * (c : ℂ) ^ (-z₂)) * (c : ℂ) ^ z₂ by ring,
        hscalar_cancel, one_smul]
    rw [hX1]
  conv_lhs => rw [matrix_prod_decomp Y]
  conv_rhs => rw [matrix_prod_decomp Y]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
    Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
  exact congrArg (Y (a₁, b₁) (a₂, b₂) • ·) (hbasis _ _)

/-- The universal recovery channel of `id ⊗ N` is `id ⊗` the universal recovery channel of `N`. -/
theorem universalPetzCPTP_id_prod_eq_id_prod [Nonempty dR] (N : CPTPMap dIn dOut)
    {σ : MState dIn} (hσ : σ.m.PosDef) (hNσ : (N σ).m.PosDef) :
    let N_R : CPTPMap (dR × dIn) (dR × dOut) := (CPTPMap.id (dIn := dR)).prod N
    let σ_R : MState (dR × dIn) := (MState.uniform : MState dR).prod σ
    let hσ_R : σ_R.m.PosDef := posDef_uniform_prod_of_posDef hσ
    let hNσ_R : (N_R σ_R).m.PosDef := by
      rw [id_prod_apply_prod]
      exact posDef_uniform_prod_of_posDef hNσ
    universalPetzCPTP N_R hσ_R hNσ_R = (CPTPMap.id (dIn := dR)).prod (universalPetzCPTP N hσ hNσ) := by
  intro N_R σ_R hσ_R hNσ_R
  apply CPTPMap.ext
  apply LinearMap.ext
  intro Y
  conv_lhs => rw [matrix_prod_decomp Y]
  conv_rhs => rw [matrix_prod_decomp Y]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
    Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
  congr 1
  ext ⟨r₁, s₁⟩ ⟨r₂, s₂⟩
  change (∫ t : ℝ, (beta0 t : ℂ) * rotatedPetzMap N_R hσ_R hNσ_R t
      (Matrix.single a₁ a₂ 1 ⊗ₖ Matrix.single b₁ b₂ 1) (r₁, s₁) (r₂, s₂)) =
    ((CPTPMap.id (dIn := dR)).prod (universalPetzCPTP N hσ hNσ)).map
      (Matrix.single a₁ a₂ 1 ⊗ₖ Matrix.single b₁ b₂ 1) (r₁, s₁) (r₂, s₂)
  have hpt : ∀ t : ℝ, rotatedPetzMap N_R hσ_R hNσ_R t
        (Matrix.single a₁ a₂ 1 ⊗ₖ Matrix.single b₁ b₂ 1) (r₁, s₁) (r₂, s₂) =
      Matrix.single a₁ a₂ (1 : ℂ) r₁ r₂ * rotatedPetzMap N hσ hNσ t (Matrix.single b₁ b₂ 1) s₁ s₂ := fun t => by
    have hrot := congrFun₂ (LinearMap.congr_fun (congrArg CPTPMap.map
      (rotatedPetzCPTP_id_prod_eq_id_prod N hσ hNσ t)) (Matrix.single a₁ a₂ 1 ⊗ₖ Matrix.single b₁ b₂ 1))
      (r₁, s₁) (r₂, s₂)
    simpa [CPTPMap.prod, CPTPMap.id, MatrixMap.kron_map_of_kron_state, MatrixMap.id_apply,
      Matrix.kronecker_apply, rotatedPetzCPTP, N_R] using hrot
  simp_rw [hpt]
  have hmul_int : (∫ t : ℝ, (beta0 t : ℂ) * (Matrix.single a₁ a₂ (1 : ℂ) r₁ r₂ *
        rotatedPetzMap N hσ hNσ t (Matrix.single b₁ b₂ 1) s₁ s₂)) =
      Matrix.single a₁ a₂ (1 : ℂ) r₁ r₂ *
        ∫ t : ℝ, (beta0 t : ℂ) * rotatedPetzMap N hσ hNσ t (Matrix.single b₁ b₂ 1) s₁ s₂ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun t => by ring)
  rw [hmul_int]
  simp only [CPTPMap.prod, CPTPMap.id]
  rw [MatrixMap.kron_map_of_kron_state, MatrixMap.id_apply, Matrix.kronecker_apply]
  rfl

/-- Recovery with a reference system `dR` that the channel `N` leaves alone: the universal recovery channel
of `N` alone, applied next to the identity on `dR`, satisfies the bound for every full-rank joint state. -/
theorem universalPetz_reference_recovery_bound [Nonempty dR] (N : CPTPMap dIn dOut)
    {ρ_RB : MState (dR × dIn)} {σ_B : MState dIn}
    (hρ_RB : ρ_RB.m.PosDef) (hσ_B : σ_B.m.PosDef)
    (hNρ_RB : (((CPTPMap.id (dIn := dR)).prod N) ρ_RB).m.PosDef)
    (hNσ_B : (N σ_B).m.PosDef) :
    let N_R : CPTPMap (dR × dIn) (dR × dOut) := (CPTPMap.id (dIn := dR)).prod N
    let σ_RB : MState (dR × dIn) := (MState.uniform : MState dR).prod σ_B
    let R_A : CPTPMap dOut dIn := universalPetzCPTP N hσ_B hNσ_B
    let F_ref : ℝ := uhlmannRootFidelity ρ_RB (((CPTPMap.id (dIn := dR)).prod R_A) (N_R ρ_RB))
    0 < F_ref ∧ F_ref ≤ 1 ∧
    ((CPTPMap.id (dIn := dR)).prod R_A) (N_R σ_RB) = σ_RB ∧
    (qRelativeEnt (N_R ρ_RB) (N_R σ_RB) = qRelativeEnt ρ_RB σ_RB ↔
      ((CPTPMap.id (dIn := dR)).prod (petzRecoveryCPTP N hσ_B hNσ_B)) (N_R ρ_RB) = ρ_RB) ∧
    -2 * Real.log F_ref ≤ (qRelativeEnt ρ_RB σ_RB).toReal - (qRelativeEnt (N_R ρ_RB) (N_R σ_RB)).toReal ∧
    Real.exp (-((qRelativeEnt ρ_RB σ_RB).toReal - (qRelativeEnt (N_R ρ_RB) (N_R σ_RB)).toReal)) ≤ F_ref ^ 2 := by
  intro N_R σ_RB R_A F_ref
  have hσ_RB : σ_RB.m.PosDef := posDef_uniform_prod_of_posDef hσ_B
  have hNσ_RB : (N_R σ_RB).m.PosDef := by
    rw [id_prod_apply_prod]
    exact posDef_uniform_prod_of_posDef hNσ_B
  have hloc_univ : universalPetzCPTP N_R hσ_RB hNσ_RB = (CPTPMap.id (dIn := dR)).prod R_A :=
    universalPetzCPTP_id_prod_eq_id_prod N hσ_B hNσ_B
  have hloc_petz : petzRecoveryCPTP N_R hσ_RB hNσ_RB = (CPTPMap.id (dIn := dR)).prod (petzRecoveryCPTP N hσ_B hNσ_B) :=
    rotatedPetzCPTP_id_prod_eq_id_prod N hσ_B hNσ_B 0
  have hj := jrsww_universal_petz_recovery_bound N_R hρ_RB hσ_RB hNρ_RB hNσ_RB
  have href := universalPetzCPTP_recover_reference N_R hσ_RB hNσ_RB
  have hex := petz_exact_recovery_iff N_R hρ_RB hσ_RB hNρ_RB hNσ_RB
  rw [hloc_univ] at hj href
  rw [hloc_petz] at hex
  exact ⟨hj.1, hj.2.1, href, hex, hj.2.2.1, hj.2.2.2⟩

end RecoveryWithReference

assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.integral_beta0
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.universalPetzCPTP
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.universalPetzCPTP_recover_reference
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.integral_beta0_uhlmannRootFidelity_le_universal
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.integral_betaTheta
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.integral_alphaTheta
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.jrsww_universal_petz_recovery_bound
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.rotatedPetzCPTP_ssa_eq_liftLocal
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.universalPetzCPTP_ssa_eq_liftLocal
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.ssa_exact_recovery_local_iff
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.fawzi_renner_universal_local_recovery_bound
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.ssa_tripartite_markov_witness
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.ssa_tripartite_nonmarkov_negative_control
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.rotatedPetzCPTP_id_prod_eq_id_prod
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.universalPetzCPTP_id_prod_eq_id_prod
assert_pure_kernel PhysProof.QuantumInfo.UniversalPetzRecovery.universalPetz_reference_recovery_bound

end PhysProof.QuantumInfo.UniversalPetzRecovery
