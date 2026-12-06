import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Util.AssertNoSorry
import PhysProof.Analysis.Measure.Cylindrical
import PhysProof.Analysis.Measure.GaussianCylindrical
import PhysProof.Analysis.Measure.RapidDecreaseNuclear
import PhysProof.Util.AssertPureKernel

/-! Centred Gaussian measures on `s′` for every tempered diagonal covariance — Formalizes `Tempered`, `nonneg_of_bound`, `weight_sq_nonneg`, `diagonalGaussian_weight_sq_one`. -/

noncomputable section

open MeasureTheory Complex ProbabilityTheory
open scoped BigOperators InnerProductSpace

namespace PhysProof

namespace RapidDecreaseDiagonalGaussian

open RapidDecrease CylindricalMeasure GaussianCylindrical

def Tempered (c : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∃ k : ℕ, ∀ n, |c n| ≤ C * rapidWeight k n ^ 2

theorem nonneg_of_bound {c : ℕ → ℝ} {C : ℝ} {k : ℕ}
    (hC : ∀ n, |c n| ≤ C * rapidWeight k n ^ 2) : 0 ≤ C := by
  by_contra hneg
  have hw : 0 < rapidWeight k 0 ^ 2 := pow_pos (rapidWeight_pos k 0) 2
  have := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hw
  linarith [hC 0, abs_nonneg (c 0)]

theorem Tempered.exists_nonneg {c : ℕ → ℝ} (hc : Tempered c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ n, |c n| ≤ C * rapidWeight k n ^ 2 := by
  obtain ⟨C, k, hC⟩ := hc
  exact ⟨C, nonneg_of_bound hC, k, hC⟩

theorem Tempered.neg {c : ℕ → ℝ} (hc : Tempered c) : Tempered fun n => -c n := by
  obtain ⟨C, k, hC⟩ := hc
  exact ⟨C, k, fun n => by rw [abs_neg]; exact hC n⟩

theorem tempered_zero : Tempered fun _ => 0 :=
  ⟨0, 0, fun n => by simp⟩

theorem tempered_one : Tempered fun _ => 1 :=
  ⟨1, 0, fun n => by simp [rapidWeight]⟩

theorem tempered_weight_sq (j : ℕ) : Tempered fun n => rapidWeight j n ^ 2 :=
  ⟨1, j, fun n => by rw [abs_of_nonneg (by positivity), one_mul]⟩

theorem summable_mul_mul {c : ℕ → ℝ} (hc : Tempered c) (f g : RapidDecrease) :
    Summable fun n => c n * f.seq n * g.seq n := by
  obtain ⟨C, hC0, k, hC⟩ := hc.exists_nonneg
  have hf := lp_summable_sq (weightLp k f)
  have hg := lp_summable_sq (weightLp k g)
  refine Summable.of_norm_bounded ((hf.add hg).mul_left (C / 2)) fun n => ?_
  simp only [weightLp_apply, Real.norm_eq_abs, abs_mul]
  set w := rapidWeight k n
  have hw : 0 ≤ w := (rapidWeight_pos k n).le
  have h1 : |c n| * |f.seq n| * |g.seq n| ≤ C * w ^ 2 * (|f.seq n| * |g.seq n|) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC n) (by positivity)
  have h2 : (w * f.seq n) ^ 2 = (w * |f.seq n|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
  have h3 : (w * g.seq n) ^ 2 = (w * |g.seq n|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
  rw [h2, h3]
  nlinarith [mul_nonneg hC0 (sq_nonneg (w * |f.seq n| - w * |g.seq n|))]

def diagCov (c : ℕ → ℝ) (hc : Tempered c) : LinearMap.BilinForm ℝ RapidDecrease :=
  LinearMap.mk₂ ℝ (fun f g => ∑' n, c n * f.seq n * g.seq n)
    (fun f f' g => by
      simp only [seq_add, Pi.add_apply, mul_add, add_mul]
      exact (summable_mul_mul hc f g).tsum_add (summable_mul_mul hc f' g))
    (fun r f g => by
      simp only [seq_smul, Pi.smul_apply, smul_eq_mul]
      rw [← tsum_mul_left]
      exact tsum_congr fun n => by ring)
    (fun f g g' => by
      simp only [seq_add, Pi.add_apply, mul_add]
      exact (summable_mul_mul hc f g).tsum_add (summable_mul_mul hc f g'))
    (fun r f g => by
      simp only [seq_smul, Pi.smul_apply, smul_eq_mul]
      rw [← tsum_mul_left]
      exact tsum_congr fun n => by ring)

variable (c : ℕ → ℝ) (hc : Tempered c)

theorem diagCov_apply (f g : RapidDecrease) :
    diagCov c hc f g = ∑' n, c n * f.seq n * g.seq n := rfl

theorem diagCov_self (f : RapidDecrease) :
    diagCov c hc f f = ∑' n, c n * f.seq n ^ 2 :=
  tsum_congr fun n => by ring

theorem diagCov_symm (f g : RapidDecrease) : diagCov c hc f g = diagCov c hc g f :=
  tsum_congr fun n => by ring

theorem diagCov_nonneg {c : ℕ → ℝ} (hc : Tempered c) (hnn : ∀ n, 0 ≤ c n) (f : RapidDecrease) :
    0 ≤ diagCov c hc f f := by
  rw [diagCov_self]
  exact tsum_nonneg fun n => mul_nonneg (hnn n) (sq_nonneg _)

theorem diagCov_unitSeq (m n : ℕ) :
    diagCov c hc (unitSeq m) (unitSeq n) = if m = n then c n else 0 := by
  rw [diagCov_apply, tsum_eq_single n]
  · by_cases h : m = n
    · subst h; simp
    · simp [Ne.symm h, h]
  · intro k hk
    simp [Pi.single_apply, hk]

theorem diagCov_unitSeq_self (n : ℕ) : diagCov c hc (unitSeq n) (unitSeq n) = c n := by
  rw [diagCov_unitSeq]; simp

theorem sqrt_le_sqrt_mul {C x w : ℝ} (hC0 : 0 ≤ C) (hw : 0 ≤ w) (h : |x| ≤ C * w ^ 2) :
    Real.sqrt x ≤ Real.sqrt C * w :=
  calc Real.sqrt x ≤ Real.sqrt (C * w ^ 2) := Real.sqrt_le_sqrt ((le_abs_self x).trans h)
    _ = Real.sqrt C * w := by rw [Real.sqrt_mul hC0, Real.sqrt_sq hw]

theorem memℓp_sqrtWeight {c : ℕ → ℝ} (hc : Tempered c) (f : RapidDecrease) :
    Memℓp (fun n => Real.sqrt (c n) * f.seq n) 2 := by
  obtain ⟨C, hC0, k, hC⟩ := hc.exists_nonneg
  refine ((f.memℓp_weight k).const_mul (Real.sqrt C)).mono' fun n => ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_pos (rapidWeight_pos k n), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (sqrt_le_sqrt_mul hC0 (rapidWeight_pos k n).le (hC n)) (abs_nonneg _)

def sqrtWeightLp {c : ℕ → ℝ} (hc : Tempered c) : RapidDecrease →ₗ[ℝ] lp (fun _ : ℕ => ℝ) 2 where
  toFun f := ⟨fun n => Real.sqrt (c n) * f.seq n, memℓp_sqrtWeight hc f⟩
  map_add' f g := lp.ext (by funext n; simp [mul_add]; rfl)
  map_smul' r f := lp.ext (by funext n; simp [smul_eq_mul]; ring)

theorem sqrtWeightLp_apply {c : ℕ → ℝ} (hc : Tempered c) (f : RapidDecrease) (n : ℕ) :
    sqrtWeightLp hc f n = Real.sqrt (c n) * f.seq n := rfl

theorem summable_sqrtWeight_sq {c : ℕ → ℝ} (hc : Tempered c) (f : RapidDecrease) :
    Summable fun n => (Real.sqrt (c n) * f.seq n) ^ 2 :=
  lp_summable_sq (sqrtWeightLp hc f)

theorem norm_sq_sqrtWeightLp {c : ℕ → ℝ} (hc : Tempered c) (f : RapidDecrease) :
    ‖sqrtWeightLp hc f‖ ^ 2 = ∑' n, (Real.sqrt (c n) * f.seq n) ^ 2 :=
  lp_norm_sq_eq_tsum _

theorem norm_sqrtWeightLp_le {c : ℕ → ℝ} (hc : Tempered c) {C : ℝ} {k : ℕ}
    (hC : ∀ n, |c n| ≤ C * rapidWeight k n ^ 2) (f : RapidDecrease) :
    ‖sqrtWeightLp hc f‖ ≤ Real.sqrt C * rapidSeminorm k f := by
  have hC0 : 0 ≤ C := nonneg_of_bound hC
  have hsq : ‖sqrtWeightLp hc f‖ ^ 2 ≤ (Real.sqrt C * rapidSeminorm k f) ^ 2 := by
    rw [norm_sq_sqrtWeightLp, mul_pow, Real.sq_sqrt hC0, rapidSeminorm_sq_eq_tsum,
      ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n => ?_) (summable_sqrtWeight_sq hc f)
      ((lp_summable_sq (weightLp k f)).mul_left C)
    have h1 : Real.sqrt (c n) ^ 2 ≤ C * rapidWeight k n ^ 2 :=
      calc Real.sqrt (c n) ^ 2 ≤ Real.sqrt |c n| ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (le_abs_self _)) 2
        _ = |c n| := Real.sq_sqrt (abs_nonneg _)
        _ ≤ C * rapidWeight k n ^ 2 := hC n
    calc (Real.sqrt (c n) * f.seq n) ^ 2 = Real.sqrt (c n) ^ 2 * f.seq n ^ 2 := by ring
      _ ≤ C * rapidWeight k n ^ 2 * f.seq n ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = C * (rapidWeight k n * f.seq n) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (apply_nonneg _ _)) (by norm_num)).1 hsq

theorem continuous_sqrtWeightLp {c : ℕ → ℝ} (hc : Tempered c) :
    Continuous (sqrtWeightLp hc) := by
  obtain ⟨C, k, hC⟩ := hc
  refine withSeminorms_rapidSeminorm.continuous_normedSpace_rng _ (sqrtWeightLp _)
    ⟨{k}, ⟨Real.sqrt C, Real.sqrt_nonneg C⟩, fun f => ?_⟩
  simp only [Finset.sup_singleton, Seminorm.comp_apply, coe_normSeminorm]
  exact norm_sqrtWeightLp_le _ hC f

theorem sqrt_sq_sub_sqrt_neg_sq (x : ℝ) : Real.sqrt x ^ 2 - Real.sqrt (-x) ^ 2 = x := by
  rcases le_total 0 x with hx | hx
  · rw [Real.sq_sqrt hx, Real.sqrt_eq_zero'.2 (by linarith)]; ring
  · rw [Real.sqrt_eq_zero'.2 hx, Real.sq_sqrt (show (0 : ℝ) ≤ -x by linarith)]; ring

theorem diagCov_self_eq_norm_sq_sub (f : RapidDecrease) :
    diagCov c hc f f = ‖sqrtWeightLp hc f‖ ^ 2 - ‖sqrtWeightLp hc.neg f‖ ^ 2 := by
  rw [norm_sq_sqrtWeightLp, norm_sq_sqrtWeightLp,
    ← (summable_sqrtWeight_sq hc f).tsum_sub (summable_sqrtWeight_sq hc.neg f), diagCov_self]
  refine tsum_congr fun n => ?_
  have h := sqrt_sq_sub_sqrt_neg_sq (c n)
  calc c n * f.seq n ^ 2 = (Real.sqrt (c n) ^ 2 - Real.sqrt (-c n) ^ 2) * f.seq n ^ 2 := by
        rw [h]
    _ = _ := by ring

theorem continuous_diagCov_self : Continuous fun f => diagCov c hc f f := by
  have h : (fun f => diagCov c hc f f) =
      fun f => ‖sqrtWeightLp hc f‖ ^ 2 - ‖sqrtWeightLp hc.neg f‖ ^ 2 :=
    funext (diagCov_self_eq_norm_sq_sub c hc)
  rw [h]
  exact ((continuous_sqrtWeightLp hc).norm.pow 2).sub
    ((continuous_sqrtWeightLp hc.neg).norm.pow 2)

abbrev diagGaussian {c : ℕ → ℝ} (hc : Tempered c) (hnn : ∀ n, 0 ≤ c n) :
    CylindricalMeasure RapidDecrease :=
  gaussian (diagCov c hc) (diagCov_symm c hc) (diagCov_nonneg hc hnn)

variable {c}

theorem diagonalGaussian_exists (hnn : ∀ n, 0 ≤ c n) :
    ∃ ν : Measure (WeakDual ℝ RapidDecrease), IsProbabilityMeasure ν ∧
      Extends ν (diagGaussian hc hnn) ∧
      ∀ f, charFunctional ν f = exp (-((∑' n, c n * f.seq n ^ 2 : ℝ) : ℂ) / 2) := by
  obtain ⟨ν, hprob, hν, hchar⟩ := minlos_gaussian (diagCov c hc) (diagCov_symm c hc)
    (diagCov_nonneg hc hnn) (continuous_diagCov_self c hc)
  exact ⟨ν, hprob, hν, fun f => by rw [hchar, diagCov_self]⟩

theorem diagonalGaussian_unique (hnn : ∀ n, 0 ≤ c n) :
    ∃! ν : Measure (WeakDual ℝ RapidDecrease), IsProbabilityMeasure ν ∧
      Extends ν (diagGaussian hc hnn) :=
  minlos_gaussian_unique _ _ _ (continuous_diagCov_self c hc)

theorem diagGaussian_twoPoint (hnn : ∀ n, 0 ≤ c n) (f g : RapidDecrease) :
    (diagGaussian hc hnn).twoPoint f g = ∑' n, c n * f.seq n * g.seq n :=
  gaussian_twoPoint _ _ _ f g

theorem diagGaussian_twoPoint_unitSeq (hnn : ∀ n, 0 ≤ c n) (m n : ℕ) :
    (diagGaussian hc hnn).twoPoint (unitSeq m) (unitSeq n) = if m = n then c n else 0 := by
  rw [gaussian_twoPoint, diagCov_unitSeq]

theorem bilinGram_diagCov_unitSeq (N : ℕ) :
    bilinGram (diagCov c hc) (fun i : Fin N => unitSeq i) = Matrix.diagonal fun i : Fin N => c i := by
  ext i j
  rw [bilinGram, Matrix.of_apply, diagCov_unitSeq, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · have h' : (i : ℕ) ≠ j := fun h' => h (Fin.ext h')
    simp [h, h']

theorem diagGaussian_marginal_unitSeq (hnn : ∀ n, 0 ≤ c n) (N : ℕ) :
    (diagGaussian hc hnn).marginal N (fun i => unitSeq i) =
      (multivariateGaussian 0 (Matrix.diagonal fun i : Fin N => c i)).map WithLp.ofLp := by
  rw [gaussian_marginal, bilinGram_diagCov_unitSeq]

theorem diagGaussian_eq_diracZero_iff (hnn : ∀ n, 0 ≤ c n) :
    diagGaussian hc hnn = diracZero ↔ ∀ n, c n = 0 := by
  rw [gaussian_eq_diracZero_iff]
  constructor
  · intro h n
    have := h (unitSeq n)
    rwa [diagCov_unitSeq_self] at this
  · intro h f
    rw [diagCov_apply]
    simp [h]

theorem eq_dirac_iff_of_extends_diagGaussian (hnn : ∀ n, 0 ≤ c n)
    (ν : Measure (WeakDual ℝ RapidDecrease)) [IsProbabilityMeasure ν]
    (hν : Extends ν (diagGaussian hc hnn)) :
    ν = Measure.dirac 0 ↔ ∀ n, c n = 0 := by
  constructor
  · intro h0 n
    by_contra hn
    refine ne_dirac_of_extends_gaussian _ _ _ ν hν (f := unitSeq n) ?_ h0
    rw [diagCov_unitSeq_self]
    exact hn
  · intro h
    have hd : diagGaussian hc hnn = diracZero := (diagGaussian_eq_diracZero_iff hc hnn).2 h
    rw [hd] at hν
    exact eq_of_extends diracZero hν CylindricalMeasure.extends_dirac_zero

theorem eq_dirac_of_extends_diagGaussian_zero (ν : Measure (WeakDual ℝ RapidDecrease))
    [IsProbabilityMeasure ν]
    (hν : Extends ν (diagGaussian tempered_zero fun _ => le_refl (0 : ℝ))) :
    ν = Measure.dirac 0 :=
  (eq_dirac_iff_of_extends_diagGaussian _ _ ν hν).2 fun _ => rfl

theorem diagGaussian_injective {c c' : ℕ → ℝ} {hc : Tempered c} {hc' : Tempered c'}
    {hnn : ∀ n, 0 ≤ c n} {hnn' : ∀ n, 0 ≤ c' n}
    (h : diagGaussian hc hnn = diagGaussian hc' hnn') : c = c' := by
  funext n
  have := congrArg (fun μ : CylindricalMeasure RapidDecrease =>
    μ.twoPoint (unitSeq n) (unitSeq n)) h
  simpa [diagGaussian_twoPoint_unitSeq] using this

theorem eq_of_extends_diagGaussian {c c' : ℕ → ℝ} {hc : Tempered c} {hc' : Tempered c'}
    {hnn : ∀ n, 0 ≤ c n} {hnn' : ∀ n, 0 ≤ c' n}
    {ν : Measure (WeakDual ℝ RapidDecrease)} [IsProbabilityMeasure ν]
    (h₁ : Extends ν (diagGaussian hc hnn)) (h₂ : Extends ν (diagGaussian hc' hnn')) :
    c = c' :=
  diagGaussian_injective
    ((ofMeasure_eq_of_extends ν _ h₁).symm.trans (ofMeasure_eq_of_extends ν _ h₂))

theorem ne_of_extends_of_ne {c c' : ℕ → ℝ} {hc : Tempered c} {hc' : Tempered c'}
    {hnn : ∀ n, 0 ≤ c n} {hnn' : ∀ n, 0 ≤ c' n} (hne : c ≠ c')
    (ν ν' : Measure (WeakDual ℝ RapidDecrease)) [IsProbabilityMeasure ν]
    (h₁ : Extends ν (diagGaussian hc hnn)) (h₂ : Extends ν' (diagGaussian hc' hnn')) :
    ν ≠ ν' := by
  rintro rfl
  exact hne (eq_of_extends_diagGaussian h₁ h₂)

theorem exists_charFn_iff_nonneg_coeff (hc : Tempered c) :
    (∃ μ : CylindricalMeasure RapidDecrease,
      ∀ f, μ.charFn f = exp (-((diagCov c hc f f : ℝ) : ℂ) / 2)) ↔ ∀ n, 0 ≤ c n := by
  rw [exists_charFn_iff_nonneg]
  constructor
  · intro h n
    have := h (unitSeq n)
    rwa [diagCov_unitSeq_self] at this
  · exact fun h f => diagCov_nonneg hc h f

theorem gaussian_congr {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B B' : LinearMap.BilinForm ℝ E} (h : B = B') (hs : ∀ f g, B f g = B g f)
    (hp : ∀ f, 0 ≤ B f f) (hs' : ∀ f g, B' f g = B' g f) (hp' : ∀ f, 0 ≤ B' f f) :
    gaussian B hs hp = gaussian B' hs' hp' := by
  subst h; rfl

theorem diagCov_one : diagCov (fun _ => 1) tempered_one = ell2Cov := by
  refine LinearMap.ext₂ fun f g => ?_
  rw [diagCov_apply, ell2Cov_eq_tsum]
  exact tsum_congr fun n => by ring

theorem diagGaussian_one :
    diagGaussian tempered_one (fun _ => zero_le_one) =
      gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg :=
  gaussian_congr diagCov_one _ _ _ _

theorem memℓp_weight_halfPow (k : ℕ) :
    Memℓp (fun n => rapidWeight k n * (1 / 2 : ℝ) ^ n) 2 := by
  rw [memℓp_gen_iff (by simp)]
  have h2 : ((2 : ENNReal).toReal) = (2 : ℝ) := by simp
  simp only [h2]
  have hfun : (fun n : ℕ => ‖rapidWeight k n * (1 / 2 : ℝ) ^ n‖ ^ (2 : ℝ)) =
      fun n : ℕ => ((n : ℝ) + 1) ^ (2 * k) * (1 / 4 : ℝ) ^ n := by
    funext n
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold rapidWeight; positivity), Real.rpow_two,
      rapidWeight, mul_pow, ← pow_mul, mul_comm k 2]
    congr 1
    rw [← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  rw [hfun]
  have hg := (summable_nat_add_iff 1).2
    (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (2 * k) (r := 1 / 4) (by norm_num))
  refine (hg.mul_left 4).congr fun n => ?_
  push_cast
  ring

def halfPow : RapidDecrease := mk (fun n => (1 / 2 : ℝ) ^ n) memℓp_weight_halfPow

theorem not_summable_geometric :
    ¬ Summable fun n => (4 : ℝ) ^ n * halfPow.seq n ^ 2 := by
  have hone : (fun n => (4 : ℝ) ^ n * halfPow.seq n ^ 2) = fun _ => (1 : ℝ) := by
    funext n
    simp only [halfPow, seq_mk]
    rw [← pow_mul, mul_comm n 2, pow_mul, ← mul_pow]
    norm_num
  rw [hone]
  intro h
  have := Finite.of_summable_const one_pos h
  exact not_finite ℕ

theorem not_tempered_four_pow : ¬ Tempered fun n => (4 : ℝ) ^ n := by
  intro hc
  apply not_summable_geometric
  refine (summable_mul_mul hc halfPow halfPow).congr fun n => ?_
  ring

theorem weight_sq_nonneg (j : ℕ) : ∀ n, 0 ≤ rapidWeight j n ^ 2 := fun _ => sq_nonneg _

theorem diagonalGaussian_weight_sq_one :
    ∃! ν : Measure (WeakDual ℝ RapidDecrease), IsProbabilityMeasure ν ∧
      Extends ν (diagGaussian (tempered_weight_sq 1) (weight_sq_nonneg 1)) ∧
      (∀ f, charFunctional ν f =
        exp (-((∑' n, rapidWeight 1 n ^ 2 * f.seq n ^ 2 : ℝ) : ℂ) / 2)) ∧
      ν ≠ Measure.dirac 0 := by
  obtain ⟨ν, hprob, hν, hchar⟩ := diagonalGaussian_exists (tempered_weight_sq 1)
    (weight_sq_nonneg 1)
  refine ⟨ν, ⟨hprob, hν, hchar, fun h0 => ?_⟩, fun ν' hν' => eq_of_extends _ hν'.2.1 hν⟩
  have h := ((eq_dirac_iff_of_extends_diagGaussian _ _ ν hν).1 h0) 0
  norm_num [rapidWeight] at h

example : (diagGaussian (tempered_weight_sq 1) (weight_sq_nonneg 1)).twoPoint
    (unitSeq 2) (unitSeq 2) = 9 := by
  rw [diagGaussian_twoPoint_unitSeq]
  norm_num [rapidWeight]

example : diagCov _ (tempered_weight_sq 1) (unitSeq 1 + unitSeq 3) (unitSeq 1 + unitSeq 3) =
    20 := by
  simp only [map_add, LinearMap.add_apply, diagCov_unitSeq]
  norm_num [rapidWeight]

example : (diagGaussian tempered_one (fun _ => zero_le_one)).twoPoint
    (unitSeq 0) (unitSeq 1) ≠ 1 := by
  rw [diagGaussian_twoPoint_unitSeq]
  norm_num

example (f : RapidDecrease) :
    ‖sqrtWeightLp tempered_one f‖ ≤ Real.sqrt 1 * rapidSeminorm 0 f :=
  norm_sqrtWeightLp_le _ (fun n => by simp [rapidWeight]) f

example : ‖sqrtWeightLp tempered_one (unitSeq 0)‖ ^ 2 = 1 := by
  rw [norm_sq_sqrtWeightLp, tsum_eq_single 0 (fun n hn => by simp [hn])]
  simp

example : ¬ ‖sqrtWeightLp tempered_one (unitSeq 0)‖ ≤ Real.sqrt 0 * rapidSeminorm 0 (unitSeq 0) := by
  intro h
  have h1 : ‖sqrtWeightLp tempered_one (unitSeq 0)‖ ^ 2 = 1 := by
    rw [norm_sq_sqrtWeightLp, tsum_eq_single 0 (fun n hn => by simp [hn])]
    simp
  rw [Real.sqrt_zero, zero_mul] at h
  have h0 : ‖sqrtWeightLp tempered_one (unitSeq 0)‖ = 0 := le_antisymm h (norm_nonneg _)
  rw [h0] at h1
  norm_num at h1

example : ¬ ∃ μ : CylindricalMeasure RapidDecrease,
    ∀ f, μ.charFn f = exp (-((diagCov _ tempered_one.neg f f : ℝ) : ℂ) / 2) := by
  rw [exists_charFn_iff_nonneg_coeff]
  intro h
  have := h 0
  norm_num at this

assert_no_sorry diagonalGaussian_exists
assert_no_sorry diagonalGaussian_unique

assert_pure_kernel nonneg_of_bound
assert_pure_kernel Tempered.exists_nonneg
assert_pure_kernel summable_mul_mul
assert_pure_kernel diagCov_symm
assert_pure_kernel diagCov_nonneg
assert_pure_kernel diagCov_unitSeq
assert_pure_kernel norm_sqrtWeightLp_le
assert_pure_kernel continuous_sqrtWeightLp
assert_pure_kernel diagCov_self_eq_norm_sq_sub
assert_pure_kernel continuous_diagCov_self
assert_pure_kernel diagonalGaussian_exists
assert_pure_kernel diagonalGaussian_unique
assert_pure_kernel diagGaussian_twoPoint
assert_pure_kernel diagGaussian_twoPoint_unitSeq
assert_pure_kernel bilinGram_diagCov_unitSeq
assert_pure_kernel diagGaussian_marginal_unitSeq
assert_pure_kernel diagGaussian_eq_diracZero_iff
assert_pure_kernel eq_dirac_iff_of_extends_diagGaussian
assert_pure_kernel eq_dirac_of_extends_diagGaussian_zero
assert_pure_kernel diagGaussian_injective
assert_pure_kernel eq_of_extends_diagGaussian
assert_pure_kernel ne_of_extends_of_ne
assert_pure_kernel exists_charFn_iff_nonneg_coeff
assert_pure_kernel diagCov_one
assert_pure_kernel diagGaussian_one
assert_pure_kernel memℓp_weight_halfPow
assert_pure_kernel not_summable_geometric
assert_pure_kernel not_tempered_four_pow
assert_pure_kernel diagonalGaussian_weight_sq_one

end RapidDecreaseDiagonalGaussian

end PhysProof
