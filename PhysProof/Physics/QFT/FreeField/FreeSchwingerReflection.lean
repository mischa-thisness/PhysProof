import Mathlib
import PhysProof.Physics.QFT.FreeField.FreeSchwingerSplitting

/-! Free Schwinger Reflection Positivity — Each term of the splitting is an integral over momenta of a squared modulus, so the free Schwinger functions are reflection positive. -/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology ComplexConjugate RealInnerProductSpace

namespace PhysProof.FreeSchwinger
open OSSchwartz WickPairing MassiveGreen

variable {m : ℝ} {j k : ℕ}

section oneParticle

def spatial (u : Spacetime) : Momentum := WithLp.toLp 2 fun i : Fin 3 => u i.succ

theorem spatial_sub (u v : Spacetime) : spatial (u - v) = spatial u - spatial v := rfl

theorem measurable_spatial : Measurable spatial := by
  refine (PiLp.volume_preserving_toLp (Fin 3)).measurable.comp ?_
  exact Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp
    (PiLp.volume_preserving_ofLp (Fin 4)).measurable

theorem spatial_reflectPoint (u : Spacetime) : spatial (reflectPoint u) = spatial u := by
  refine congrArg (WithLp.toLp 2) (funext fun i => ?_)
  have h := timeReflectSpacetime_coord u i.succ
  exact h.trans (if_neg (Nat.succ_ne_zero _))

theorem norm_sq_eq_time_spatial (u : Spacetime) : ‖u‖ ^ 2 = time u ^ 2 + ‖spatial u‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  rfl

def wave (m : ℝ) (u : Spacetime) (p : Momentum) : ℂ :=
  ((√(momentumWeight m p) * Real.exp (-(energy m p * time u)) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ⟪spatial u, p⟫)

theorem momentumWeight_nonneg (hm : 0 < m) (p : Momentum) : 0 ≤ momentumWeight m p := by
  have h := energy_pos hm p
  unfold momentumWeight
  positivity

theorem measurable_wave (m : ℝ) :
    Measurable fun z : Spacetime × Momentum => wave m z.1 z.2 := by
  have h1 := (continuous_energy m).measurable
  have h2 := measurable_time
  have h3 := measurable_spatial
  have h4 : Measurable fun z : Spacetime × Momentum => (⟪spatial z.1, z.2⟫ : ℝ) :=
    (h3.comp measurable_fst).inner measurable_snd
  have h5 : Measurable (momentumWeight m) := by
    unfold momentumWeight
    fun_prop
  unfold wave
  refine Measurable.mul (Complex.measurable_ofReal.comp ?_) ?_
  · exact ((h5.comp measurable_snd).sqrt).mul
      (((h1.comp measurable_snd).mul (h2.comp measurable_fst)).neg.exp)
  · exact ((Complex.measurable_ofReal.comp h4).const_mul Complex.I).cexp

theorem conj_wave_mul_wave (hm : 0 < m) (u v : Spacetime) (p : Momentum) :
    conj (wave m u p) * wave m v p =
      ((momentumWeight m p * Real.exp (-(energy m p * (time u + time v))) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ⟪spatial v - spatial u, p⟫) := by
  have h1 : √(momentumWeight m p) * √(momentumWeight m p) = momentumWeight m p :=
    Real.mul_self_sqrt (momentumWeight_nonneg hm p)
  have h2 : Real.exp (-(energy m p * (time u + time v))) =
      Real.exp (-(energy m p * time u)) * Real.exp (-(energy m p * time v)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : Complex.exp (Complex.I * ⟪spatial v - spatial u, p⟫) =
      Complex.exp (-Complex.I * ⟪spatial u, p⟫) * Complex.exp (Complex.I * ⟪spatial v, p⟫) := by
    rw [← Complex.exp_add, inner_sub_left]
    congr 1
    push_cast
    ring
  have h4 : ((√(momentumWeight m p) : ℝ) : ℂ) * ((√(momentumWeight m p) : ℝ) : ℂ) =
      ((momentumWeight m p : ℝ) : ℂ) := by rw [← Complex.ofReal_mul, h1]
  unfold wave
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, h2, h3]
  simp only [Complex.ofReal_mul]
  rw [← h4]
  ring

theorem norm_wave (u : Spacetime) (p : Momentum) :
    ‖wave m u p‖ = √(momentumWeight m p) * Real.exp (-(energy m p * time u)) := by
  unfold wave
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

theorem propagator_reflect_eq (u v : Spacetime) :
    propagator m (reflectPoint u) v =
      green m ((time u + time v) ^ 2 + ‖spatial v - spatial u‖ ^ 2) := by
  rw [propagator, norm_sq_eq_time_spatial, time_sub, time_reflectPoint, spatial_sub,
    spatial_reflectPoint, norm_sub_rev (spatial u)]
  congr 2
  ring

theorem integral_conj_wave (hm : 0 < m) {u v : Spacetime} (hu : 0 < time u) (hv : 0 < time v) :
    Integrable (fun p => conj (wave m u p) * wave m v p) ∧
      ∫ p, conj (wave m u p) * wave m v p = (propagator m (reflectPoint u) v : ℂ) := by
  have h := green_eq_momentum hm (add_pos hu hv) (spatial v - spatial u)
  simp only [conj_wave_mul_wave hm]
  rw [propagator_reflect_eq]
  exact ⟨h.1, h.2.symm⟩

theorem integral_norm_wave (hm : 0 < m) {u v : Spacetime} (hu : 0 < time u)
    (hv : 0 < time v) :
    Integrable (fun p => ‖wave m u p‖ * ‖wave m v p‖) ∧
      ∫ p, ‖wave m u p‖ * ‖wave m v p‖ = green m ((time u + time v) ^ 2) := by
  have h := green_eq_momentum hm (add_pos hu hv) 0
  have hform : ∀ p, ((momentumWeight m p *
      Real.exp (-(energy m p * (time u + time v))) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ⟪(0 : Momentum), p⟫) = ((‖wave m u p‖ * ‖wave m v p‖ : ℝ) : ℂ) := by
    intro p
    have h1 := congrArg norm (conj_wave_mul_wave hm u v p)
    rw [norm_mul, RCLike.norm_conj, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
      mul_one, Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg (momentumWeight_nonneg hm p) (Real.exp_pos _).le)] at h1
    rw [h1, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  simp only [hform, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero] at h
  constructor
  · simpa using h.1.re
  · have h2 := h.2
    rw [integral_complex_ofReal] at h2
    exact (Complex.ofReal_injective h2).symm

end oneParticle

section positivity

def particleAmp (m : ℝ) (l : ℕ) (x : Configuration j) (p : Fin l → Momentum) : ℂ :=
  amp (pointKernel m (point x)) (fun q a => wave m (point x a) q) l p univ

theorem measurable_particleAmp (m : ℝ) (l : ℕ) :
    Measurable fun z : Configuration j × (Fin l → Momentum) => particleAmp m l z.1 z.2 := by
  have hE : ∀ a : Fin j, Measurable fun q : Configuration j × Momentum =>
      wave m (point q.1 a) q.2 := by
    intro a
    have h1 : Measurable fun q : Configuration j × Momentum => point q.1 a :=
      (measurable_point a).comp measurable_fst
    have h2 := (measurable_wave m).comp (h1.prodMk measurable_snd)
    exact h2
  have h := measurable_amp (C := fun x : Configuration j => pointKernel m (point x))
    (E := fun (x : Configuration j) (q : Momentum) (a : Fin j) => wave m (point x a) q)
    measurable_pointKernel hE l univ
  exact h

def smeared (f : Test j) (l : ℕ) (m : ℝ) (p : Fin l → Momentum) (x : Configuration j) : ℂ :=
  (f x : ℂ) * particleAmp m l x p

theorem measurable_smeared (f : Test j) (l : ℕ) (m : ℝ) :
    Measurable fun z : Configuration j × (Fin l → Momentum) => smeared f l m z.2 z.1 :=
  (Complex.measurable_ofReal.comp (f.continuous.measurable.comp measurable_fst)).mul
    (measurable_particleAmp m l)

def integrand (m : ℝ) (f : Test j) (g : Test k) (l : ℕ)
    (z : (Configuration j × Configuration k) × (Fin l → Momentum)) : ℂ :=
  conj (smeared f l m z.2 z.1.1) * smeared g l m z.2 z.1.2

theorem measurable_integrand (m : ℝ) (f : Test j) (g : Test k) (l : ℕ) :
    Measurable (integrand m f g l) := by
  have h1 : Measurable fun z : (Configuration j × Configuration k) × (Fin l → Momentum) =>
      smeared f l m z.2 z.1.1 := by
    have hz : Measurable fun z : (Configuration j × Configuration k) × (Fin l → Momentum) =>
        (z.1.1, z.2) := (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have h := (measurable_smeared f l m).comp hz
    exact h
  have h2 : Measurable fun z : (Configuration j × Configuration k) × (Fin l → Momentum) =>
      smeared g l m z.2 z.1.2 := by
    have hz : Measurable fun z : (Configuration j × Configuration k) × (Fin l → Momentum) =>
        (z.1.2, z.2) := (measurable_snd.comp measurable_fst).prodMk measurable_snd
    have h := (measurable_smeared g l m).comp hz
    exact h
  exact (Complex.continuous_conj.measurable.comp h1).mul h2

theorem integrand_eq (f : Test j) (g : Test k) (l : ℕ)
    (q : Configuration j × Configuration k) (p : Fin l → Momentum) :
    integrand m f g l (q, p) = ((testPair f g q : ℝ) : ℂ) *
      (conj (particleAmp m l q.1 p) * particleAmp m l q.2 p) := by
  simp only [integrand, smeared, testPair, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

variable {f : Test j} {g : Test k}

theorem momentum_section (hm : 0 < m) (hf : PositiveTimeOrdered f) (hg : PositiveTimeOrdered g)
    (l : ℕ) (q : Configuration j × Configuration k) :
    Integrable (fun p => integrand m f g l (q, p)) ∧
      ∫ p, integrand m f g l (q, p) = ((crossAt m 0 l q.1 q.2 * testPair f g q : ℝ) : ℂ) ∧
        ∫ p, ‖integrand m f g l (q, p)‖ ≤ majorant f g q := by
  simp only [integrand_eq]
  by_cases h0 : testPair f g q = 0
  · simp only [h0, Complex.ofReal_zero, zero_mul, mul_zero, norm_zero, integral_zero]
    exact ⟨integrable_zero _ _ _, trivial, majorant_nonneg f g q⟩
  · have hx : f q.1 ≠ 0 := left_ne_zero_of_mul h0
    have hy : g q.2 ≠ 0 := right_ne_zero_of_mul h0
    have hw := fun (a : Fin j) (b : Fin k) =>
      integral_conj_wave hm (hf.time_pos hx a) (hg.time_pos hy b)
    have hn := fun (a : Fin j) (b : Fin k) =>
      integral_norm_wave hm (hf.time_pos hx a) (hg.time_pos hy b)
    have hc := cross_eq_integral (μ := (volume : Measure Momentum))
      (C₁ := pointKernel m (point q.1)) (C₂ := pointKernel m (point q.2))
      (D := joinKernel m 0 q.1 q.2) (E₁ := fun p a => wave m (point q.1 a) p)
      (E₂ := fun p b => wave m (point q.2 b) p) (fun a b => (hw a b).1)
      (fun a b => by rw [(hw a b).2, joinKernel, add_zero]) l univ univ
    have ha := integral_absAmp (μ := (volume : Measure Momentum))
      (C₁ := pointKernel m (point q.1)) (C₂ := pointKernel m (point q.2))
      (D := fun a b => green m ((time (point q.1 a) + time (point q.2 b)) ^ 2))
      (E₁ := fun p a => wave m (point q.1 a) p) (E₂ := fun p b => wave m (point q.2 b) p)
      (fun a b => (hn a b).1) (fun a b => (hn a b).2) l univ univ
    refine ⟨hc.1.const_mul _, ?_, ?_⟩
    · rw [integral_const_mul]
      refine (congrArg _ hc.2).trans ?_
      rw [← Complex.ofReal_mul, mul_comm]
      rfl
    · simp only [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      rw [integral_const_mul]
      have h1 : ∫ p : Fin l → Momentum, ‖particleAmp m l q.1 p‖ * ‖particleAmp m l q.2 p‖ ≤
          cross (pointKernel m (point q.1)) (pointKernel m (point q.2))
            (fun a b => green m ((time (point q.1 a) + time (point q.2 b)) ^ 2)) l univ univ := by
        refine le_trans ?_ ha.2.le
        refine integral_mono_of_nonneg (Eventually.of_forall fun p => by positivity) ha.1
          (Eventually.of_forall fun p => ?_)
        exact mul_le_mul (norm_amp_le (pointKernel_nonneg _) _ l p univ)
          (norm_amp_le (pointKernel_nonneg _) _ l p univ) (norm_nonneg _)
          (absAmp_nonneg (pointKernel_nonneg _) _ l p univ)
      calc |testPair f g q| * ∫ p : Fin l → Momentum,
              ‖particleAmp m l q.1 p‖ * ‖particleAmp m l q.2 p‖
          ≤ |testPair f g q| * cross (pointKernel m (point q.1)) (pointKernel m (point q.2))
              (fun a b => green m ((time (point q.1 a) + time (point q.2 b)) ^ 2)) l univ univ :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ ≤ majorant f g q := by
            rw [mul_comm]
            refine cross_le_majorant hm.le hf hg hx hy (fun a b => green_nonneg _ _)
              (fun a b => ?_) l
            have hpa := hf.time_pos hx a
            have hpb := hg.time_pos hy b
            have h2 := green_le (m := m) hm.le (q := (time (point q.1 a) + time (point q.2 b)) ^ 2)
              hpa le_rfl (by nlinarith)
            rw [mul_zero, neg_zero, Real.exp_zero] at h2
            refine (h2.trans ?_).trans (le_singular q.1 (some (a, none)))
            show 1 / (4 * Real.pi ^ 2 * time (point q.1 a) ^ 2) ≤ (time (point q.1 a) ^ 2)⁻¹
            rw [one_div]
            refine inv_anti₀ (by positivity) (le_mul_of_one_le_left (by positivity) ?_)
            nlinarith [Real.pi_gt_three]

theorem integrable_integrand (hm : 0 < m) (hf : PositiveTimeOrdered f)
    (hg : PositiveTimeOrdered g) (l : ℕ) :
    Integrable (integrand m f g l) := by
  have hmeas := (measurable_integrand m f g l)
  refine (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun q => (momentum_section hm hf hg l q).1, ?_⟩
  refine (integrable_majorant hf hg).mono'
    (hmeas.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    (Eventually.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun p => norm_nonneg _)]
  exact (momentum_section hm hf hg l q).2.2

def momentumState (m : ℝ) (f : Test j) (l : ℕ) (p : Fin l → Momentum) : ℂ :=
  ∫ x, smeared f l m p x

theorem integral_integrand_position (f : Test j) (g : Test k) (l : ℕ) (p : Fin l → Momentum) :
    ∫ q : Configuration j × Configuration k, integrand m f g l (q, p) =
      conj (momentumState m f l p) * momentumState m g l p := by
  refine (integral_prod_mul (fun x => conj (smeared f l m p x)) fun y => smeared g l m p y).trans ?_
  rw [integral_conj]
  rfl

theorem joined_eq_momentum (hm : 0 < m) (hf : PositiveTimeOrdered f)
    (hg : PositiveTimeOrdered g) (l : ℕ) :
    Integrable (fun p => conj (momentumState m f l p) * momentumState m g l p) ∧
      (joined m 0 f g l : ℂ) =
        ∫ p, conj (momentumState m f l p) * momentumState m g l p := by
  have hI := integrable_integrand hm hf hg l
  constructor
  · exact hI.integral_prod_right.congr
      (Eventually.of_forall fun p => integral_integrand_position f g l p)
  · calc (joined m 0 f g l : ℂ)
        = ∫ q : Configuration j × Configuration k,
            ((crossAt m 0 l q.1 q.2 * testPair f g q : ℝ) : ℂ) := integral_complex_ofReal.symm
      _ = ∫ q : Configuration j × Configuration k, ∫ p, integrand m f g l (q, p) :=
          integral_congr_ae (Eventually.of_forall fun q => (momentum_section hm hf hg l q).2.1.symm)
      _ = ∫ p, ∫ q : Configuration j × Configuration k, integrand m f g l (q, p) :=
          integral_integral_swap hI
      _ = _ := integral_congr_ae
          (Eventually.of_forall fun p => integral_integrand_position f g l p)

theorem sum_joined_nonneg (hm : 0 < m) (N l : ℕ) (f : (n : ℕ) → Test n)
    (hf : ∀ n, PositiveTimeOrdered (f n)) :
    0 ≤ ∑ j ∈ range N, ∑ k ∈ range N, joined m 0 (f j) (f k) l := by
  have hterm := fun j k => joined_eq_momentum hm (hf j) (hf k) l
  have h1 : ((∑ j ∈ range N, ∑ k ∈ range N, joined m 0 (f j) (f k) l : ℝ) : ℂ) =
      ((∫ p : Fin l → Momentum, ‖∑ j ∈ range N, momentumState m (f j) l p‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, Complex.ofReal_sum]
    simp only [Complex.ofReal_sum]
    rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => (hterm j k).2]
    rw [Finset.sum_congr rfl fun j _ =>
      (integral_finsetSum (range N) fun k _ => (hterm j k).1).symm]
    rw [← integral_finsetSum (range N) fun j _ =>
      integrable_finsetSum (range N) fun k _ => (hterm j k).1]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    show ∑ j ∈ range N, ∑ k ∈ range N,
      conj (momentumState m (f j) l p) * momentumState m (f k) l p = _
    rw [← Finset.sum_mul_sum, ← map_sum, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_injective h1]
  exact integral_nonneg fun p => by positivity

theorem hierarchy_reflection_positive (hm : 0 < m) (N : ℕ) (f : (n : ℕ) → Test n)
    (h : (j k : ℕ) → Test (j + k)) (hf : ∀ n, PositiveTimeOrdered (f n))
    (hh : ∀ j k, IsReflectedProduct (f j) (f k) (h j k)) :
    0 ≤ ∑ j ∈ range N, ∑ k ∈ range N, hierarchy m hm (j + k) (h j k) := by
  have hd : 0 ≤ time (0 : Spacetime) := le_of_eq rfl
  have h1 : ∀ j ∈ range N, ∀ k ∈ range N, hierarchy m hm (j + k) (h j k) =
      ∑ l ∈ range (N + 1), joined m 0 (f j) (f k) l / (l.factorial : ℝ) := by
    intro j hj k _
    refine hierarchy_eq_sum_joined hm hd (hf j) (hf k) ?_ (mem_range.mp hj).le
    rw [blockTranslate_zero]
    exact hh j k
  rw [Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl (h1 j hj)]
  have h2 : ∑ j ∈ range N, ∑ k ∈ range N, ∑ l ∈ range (N + 1),
      joined m 0 (f j) (f k) l / (l.factorial : ℝ) =
        ∑ l ∈ range (N + 1), (∑ j ∈ range N, ∑ k ∈ range N, joined m 0 (f j) (f k) l) /
          (l.factorial : ℝ) := by
    simp only [Finset.sum_div]
    rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
  rw [h2]
  exact Finset.sum_nonneg fun l _ => div_nonneg (sum_joined_nonneg hm N l f hf) (by positivity)

end positivity

end PhysProof.FreeSchwinger
