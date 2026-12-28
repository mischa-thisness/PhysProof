import PhysProof.Physics.QFT.Antiparticles.FreeCharge
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! Four Worlds — One world has antiparticles, and worlds without them lack the speed limit, a lowest energy or any delivery of charge. -/

noncomputable section
open MeasureTheory Set Function SchwartzMap
open scoped FourierTransform SchwartzMap ComplexConjugate

namespace PhysProof.Antiparticles
open UnboundedOperator

namespace FourWorlds

abbrev Device := 𝓢(ℝ, ℂ)

theorem memLp_weight {w : ℝ → ℝ} (hw : Measurable w) (hb : ∀ p, |w p| ≤ 1 + p ^ 2)
    (f : Device) : MemLp (fun p => (w p : ℂ) * 𝓕 f p) 2 (volume : Measure ℝ) := by
  have hg : (fun p : ℝ => ((1 + p ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  refine ((smulLeftCLM ℂ (fun p : ℝ => ((1 + p ^ 2 : ℝ) : ℂ)) (𝓕 f)).memLp 2 two_ne_zero
    volume).mono ?_ (ae_of_all _ fun p => ?_)
  · exact ((Complex.measurable_ofReal.comp hw).mul
      (𝓕 f).continuous.measurable).aestronglyMeasurable
  · rw [smulLeftCLM_apply_apply hg, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (hb p) (norm_nonneg _)

theorem memLp_conj {w : ℝ → ℝ} (hw : Measurable w) (hb : ∀ p, |w p| ≤ 1 + p ^ 2)
    (f : Device) : MemLp (fun p => (w p : ℂ) * conj (𝓕 f p)) 2 (volume : Measure ℝ) := by
  refine (memLp_weight hw hb f).mono ?_ (ae_of_all _ fun p => ?_)
  · exact ((Complex.measurable_ofReal.comp hw).mul
      (Complex.continuous_conj.comp (𝓕 f).continuous).measurable).aestronglyMeasurable
  · rw [norm_mul, norm_mul, Complex.norm_conj]

theorem fourier_shift (f : Device) (t p : ℝ) :
    𝓕 (f.compSubConstCLM ℂ (-t)) p = phaseSymbol (fun q => 2 * Real.pi * q) t p * 𝓕 f p := by
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (innerₗ ℝ) (f : ℝ → ℂ) t) p
  have h0 : (f.compSubConstCLM ℂ (-t) : ℝ → ℂ) = (f : ℝ → ℂ) ∘ fun v => v + t :=
    funext fun v => by simp
  rw [fourier_coe, h0]
  refine h.trans ?_
  change (Real.fourierChar (inner ℝ t p) : ℂ) * 𝓕 f p = _
  rw [Real.fourierChar_apply, phaseSymbol]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

theorem fourier_derivative (f : Device) (p : ℝ) :
    𝓕 (derivCLM ℂ ℂ f) p = 2 * Real.pi * Complex.I * p * 𝓕 f p :=
  congrFun (Real.fourier_deriv f.integrable f.differentiable (derivCLM ℂ ℂ f).integrable) p

theorem overlap_fourier (f g : Device) (t : ℝ)
    (h : ∀ x, f (x + t) = 0 ∨ g x = 0) :
    ∫ p, inner ℂ (phaseSymbol (fun q => 2 * Real.pi * q) t p * 𝓕 f p) (𝓕 g p) = 0 := by
  have hp := integral_inner_fourier_fourier (f.compSubConstCLM ℂ (-t)) g
  simp only [fourier_shift] at hp
  rw [hp]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
  change inner ℂ (f (x - -t)) (g x) = 0
  rw [sub_neg_eq_add]
  rcases h x with h | h <;> rw [h]
  · exact inner_zero_left _
  · exact inner_zero_right _

theorem overlap_momentum (f g : Device) (t : ℝ)
    (h : ∀ x ∈ tsupport g, f (x + t) = 0) :
    ∫ p, inner ℂ (phaseSymbol (fun q => 2 * Real.pi * q) t p * 𝓕 f p)
      ((p : ℂ) * 𝓕 g p) = 0 := by
  have h0 := overlap_fourier f (derivCLM ℂ ℂ g) t fun x => by
    by_cases hx : x ∈ tsupport g
    · exact Or.inl (h x hx)
    · right
      exact image_eq_zero_of_notMem_tsupport fun hx' => hx (tsupport_derivCLM_subset ℂ g hx')
  have h1 : ∀ p : ℝ, inner ℂ (phaseSymbol (fun q => 2 * Real.pi * q) t p * 𝓕 f p)
      (𝓕 (derivCLM ℂ ℂ g) p) = (2 * Real.pi * Complex.I) *
        inner ℂ (phaseSymbol (fun q => 2 * Real.pi * q) t p * 𝓕 f p) ((p : ℂ) * 𝓕 g p) := by
    intro p
    rw [fourier_derivative, ← inner_smul_right, smul_eq_mul]
    congr 1
    ring
  simp only [h1, integral_const_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left Complex.two_pi_I_ne_zero

theorem inner_wave {F : FreeCharge ℝ Device (volume : Measure ℝ)} (t : ℝ)
    {u v : Lp ℂ 2 (volume : Measure ℝ)} {fu fv : ℝ → ℂ} (hu : u =ᵐ[volume] fu)
    (hv : v =ᵐ[volume] fv) :
    inner ℂ (F.wave t u) v = ∫ p, inner ℂ (phaseSymbol F.freq t p * fu p) (fv p) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [phaseL2_coeFn F.freq F.measurable_freq t u, hu, hv] with p h1 h2 h3
  have h1' : F.wave t u p = phaseSymbol F.freq t p * u p := h1
  change inner ℂ (F.wave t u p) (v p) = _
  rw [h1', h2, h3]

theorem inner_wave' {F : FreeCharge ℝ Device (volume : Measure ℝ)} (t : ℝ)
    {u v : Lp ℂ 2 (volume : Measure ℝ)} {fu fv : ℝ → ℂ} (hu : u =ᵐ[volume] fu)
    (hv : v =ᵐ[volume] fv) :
    inner ℂ v (F.wave t u) = ∫ p, inner ℂ (fv p) (phaseSymbol F.freq t p * fu p) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [phaseL2_coeFn F.freq F.measurable_freq t u, hu, hv] with p h1 h2 h3
  have h1' : F.wave t u p = phaseSymbol F.freq t p * u p := h1
  change inner ℂ (v p) (F.wave t u p) = _
  rw [h1', h2, h3]

def strength (p : ℝ) : ℝ := √(max p 0)

theorem measurable_strength : Measurable strength :=
  (Real.continuous_sqrt.comp (continuous_id.max continuous_const)).measurable

theorem measurable_strength_neg : Measurable fun p => strength (-p) :=
  measurable_strength.comp measurable_neg

theorem strength_of_nonpos {p : ℝ} (h : p ≤ 0) : strength p = 0 := by
  rw [strength, max_eq_right h, Real.sqrt_zero]

theorem strength_mul_self {p : ℝ} (h : 0 ≤ p) : strength p * strength p = p := by
  rw [strength, max_eq_left h, Real.mul_self_sqrt h]

theorem strength_ne_zero {p : ℝ} (h : 0 < p) : strength p ≠ 0 := by
  rw [strength, max_eq_left h.le]
  exact (Real.sqrt_pos.mpr h).ne'

theorem pos_of_strength_ne_zero {p : ℝ} (hp : strength p ≠ 0) : 0 < p := by
  by_contra h
  exact hp (strength_of_nonpos (not_lt.mp h))

theorem abs_strength_le (p : ℝ) : |strength p| ≤ 1 + p ^ 2 := by
  rw [strength, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, max_le ?_ (by positivity)⟩
  nlinarith [sq_nonneg (p - 1), sq_nonneg (p ^ 2), sq_nonneg p]

theorem abs_strength_neg_le (p : ℝ) : |strength (-p)| ≤ 1 + p ^ 2 := by
  have := abs_strength_le (-p)
  rwa [neg_sq] at this

def rightward (f : Device) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_weight measurable_strength abs_strength_le f).toLp _

def mirrored (f : Device) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_conj measurable_strength_neg abs_strength_neg_le f).toLp _

def everyWave (f : Device) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_weight measurable_const (fun p => by rw [abs_one]; nlinarith [sq_nonneg p]) f).toLp _

theorem rightward_coeFn (f : Device) :
    rightward f =ᵐ[volume] fun p : ℝ => (strength p : ℂ) * 𝓕 f p := MemLp.coeFn_toLp _

theorem mirrored_coeFn (f : Device) :
    mirrored f =ᵐ[volume] fun p : ℝ => (strength (-p) : ℂ) * conj (𝓕 f p) := MemLp.coeFn_toLp _

theorem everyWave_coeFn (f : Device) : everyWave f =ᵐ[volume] fun p : ℝ => 𝓕 f p := by
  filter_upwards [MemLp.coeFn_toLp (memLp_weight (w := fun _ => 1) measurable_const
    (fun p => by rw [abs_one]; nlinarith [sq_nonneg p]) f)] with p hp
  exact hp.trans (by simp)

def withAntiparticles : FreeCharge ℝ Device (volume : Measure ℝ) where
  freq p := 2 * Real.pi * |p|
  unit p := if 0 < p then 1 else -1
  measurable_freq := by fun_prop
  measurable_unit := Measurable.ite measurableSet_Ioi measurable_const measurable_const
  place f := tsupport f
  particle := rightward
  antiparticle := mirrored
  particle_unit f := by
    filter_upwards [rightward_coeFn f] with p hp
    by_cases h : 0 < p
    · exact Or.inr (ite_eq_left h)
    · left
      rw [hp, strength_of_nonpos (not_lt.mp h), Complex.ofReal_zero, zero_mul]
  antiparticle_unit f := by
    filter_upwards [mirrored_coeFn f] with p hp
    by_cases h : 0 < p
    · left
      rw [hp, strength_of_nonpos (by linarith), Complex.ofReal_zero, zero_mul]
    · exact Or.inr (ite_eq_right h)

def withoutAntiparticles : FreeCharge ℝ Device (volume : Measure ℝ) where
  freq p := 2 * Real.pi * |p|
  unit _ := 1
  measurable_freq := by fun_prop
  measurable_unit := measurable_const
  place f := tsupport f
  particle := rightward
  antiparticle _ := 0
  particle_unit _ := ae_of_all _ fun _ => Or.inr rfl
  antiparticle_unit _ := by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with p hp
    exact Or.inl hp

def emptySea : FreeCharge ℝ Device (volume : Measure ℝ) where
  freq p := 2 * Real.pi * p
  unit _ := 1
  measurable_freq := by fun_prop
  measurable_unit := measurable_const
  place f := tsupport f
  particle := everyWave
  antiparticle _ := 0
  particle_unit _ := ae_of_all _ fun _ => Or.inr rfl
  antiparticle_unit _ := by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with p hp
    exact Or.inl hp

def frozen : FreeCharge ℝ Device (volume : Measure ℝ) where
  freq _ := 1
  unit _ := 1
  measurable_freq := measurable_const
  measurable_unit := measurable_const
  place f := tsupport f
  particle := everyWave
  antiparticle _ := 0
  particle_unit _ := ae_of_all _ fun _ => Or.inr rfl
  antiparticle_unit _ := by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with p hp
    exact Or.inl hp

theorem vanishes_of_outOfReach {a b : Device} {t : ℝ}
    (h : ∀ p ∈ tsupport a, ∀ q ∈ tsupport b, |t| < dist p q) :
    ∀ x ∈ tsupport a, b (x + t) = 0 := by
  intro x hx
  by_contra hne
  have := h x hx (x + t) (subset_tsupport _ hne)
  simp at this

theorem emptySea_speedLimit : emptySea.theory.SpeedLimit := by
  refine emptySea.speedLimit_of_response_eq_zero fun a b t hab => sub_eq_zero.mpr ?_
  have hv := vanishes_of_outOfReach hab
  have h1 : inner ℂ (emptySea.wave t (everyWave b)) (everyWave a) = 0 := by
    rw [inner_wave t (everyWave_coeFn b) (everyWave_coeFn a)]
    refine overlap_fourier b a t fun x => ?_
    by_cases hx : x ∈ tsupport a
    · exact Or.inl (hv x hx)
    · exact Or.inr (image_eq_zero_of_notMem_tsupport hx)
  exact h1.trans (inner_zero_left _).symm

theorem frozen_speedLimit : frozen.theory.SpeedLimit := by
  refine frozen.speedLimit_of_response_eq_zero fun a b t hab => sub_eq_zero.mpr ?_
  have hv := vanishes_of_outOfReach (t := 0) fun p hp q hq => by
    rw [abs_zero]
    exact (abs_nonneg t).trans_lt (hab p hp q hq)
  have h1 : inner ℂ (frozen.wave t (everyWave b)) (everyWave a) = 0 := by
    rw [inner_wave t (everyWave_coeFn b) (everyWave_coeFn a)]
    have h2 := overlap_fourier b a 0 fun x => by
      by_cases hx : x ∈ tsupport a
      · exact Or.inl (hv x hx)
      · exact Or.inr (image_eq_zero_of_notMem_tsupport hx)
    have h3 : ∀ p : ℝ, inner ℂ (phaseSymbol frozen.freq t p * 𝓕 b p) (𝓕 a p) =
        conj (Complex.exp (Complex.I * t)) *
          inner ℂ (phaseSymbol (fun q => 2 * Real.pi * q) 0 p * 𝓕 b p) (𝓕 a p) := fun p => by
      simp [phaseSymbol, frozen, RCLike.inner_apply]
      ring
    simp only [h3, integral_const_mul, h2, mul_zero]
  exact h1.trans (inner_zero_left _).symm

theorem response_withAntiparticles (a b : Device) (t : ℝ) : withAntiparticles.response t a b =
    ∫ p, inner ℂ (phaseSymbol (fun q => 2 * Real.pi * q) t p * 𝓕 b p) ((p : ℂ) * 𝓕 a p) := by
  have hi1 := L2.integrable_inner (𝕜 := ℂ) (withAntiparticles.wave t (rightward b)) (rightward a)
  have hi2 := L2.integrable_inner (𝕜 := ℂ) (mirrored a) (withAntiparticles.wave t (mirrored b))
  change inner ℂ (withAntiparticles.wave t (rightward b)) (rightward a) -
    inner ℂ (mirrored a) (withAntiparticles.wave t (mirrored b)) = _
  rw [L2.inner_def, L2.inner_def, ← integral_sub hi1 hi2]
  refine integral_congr_ae ?_
  filter_upwards [phaseL2_coeFn withAntiparticles.freq withAntiparticles.measurable_freq t
      (rightward b), phaseL2_coeFn withAntiparticles.freq withAntiparticles.measurable_freq t
      (mirrored b), rightward_coeFn a, rightward_coeFn b, mirrored_coeFn a,
      mirrored_coeFn b] with p h1 h2 h3 h4 h5 h6
  have h1' : withAntiparticles.wave t (rightward b) p =
      phaseSymbol withAntiparticles.freq t p * rightward b p := h1
  have h2' : withAntiparticles.wave t (mirrored b) p =
      phaseSymbol withAntiparticles.freq t p * mirrored b p := h2
  change inner ℂ (withAntiparticles.wave t (rightward b) p) (rightward a p) -
    inner ℂ (mirrored a p) (withAntiparticles.wave t (mirrored b) p) = _
  rw [h1', h2', h3, h4, h5, h6]
  rcases le_total 0 p with h | h
  · have hs : strength (-p) = 0 := strength_of_nonpos (by linarith)
    have hf : phaseSymbol withAntiparticles.freq t p =
        phaseSymbol (fun q => 2 * Real.pi * q) t p := by
      simp only [phaseSymbol, withAntiparticles, abs_of_nonneg h]
    have hq : (strength p : ℂ) * (strength p : ℂ) = p := by exact_mod_cast strength_mul_self h
    rw [hs, hf]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.ofReal_zero, zero_mul,
      mul_zero, sub_zero]
    linear_combination (𝓕 a p * (conj (phaseSymbol (fun q => 2 * Real.pi * q) t p) *
      conj (𝓕 b p))) * hq
  · have hs : strength p = 0 := strength_of_nonpos h
    have hf : phaseSymbol withAntiparticles.freq t p =
        conj (phaseSymbol (fun q => 2 * Real.pi * q) t p) := by
      simp only [phaseSymbol, withAntiparticles, abs_of_nonpos h, ← Complex.exp_conj]
      rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
      congr 1
      push_cast
      ring
    have hq : (strength (-p) : ℂ) * (strength (-p) : ℂ) = -p := by
      exact_mod_cast strength_mul_self (neg_nonneg.mpr h)
    rw [hs, hf]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.ofReal_zero, zero_mul,
      mul_zero, zero_sub, Complex.conj_conj]
    linear_combination -(𝓕 a p * (conj (phaseSymbol (fun q => 2 * Real.pi * q) t p) *
      conj (𝓕 b p))) * hq

theorem withAntiparticles_speedLimit : withAntiparticles.theory.SpeedLimit :=
  withAntiparticles.speedLimit_of_response_eq_zero fun a b t hab =>
    (response_withAntiparticles a b t).trans
      (overlap_momentum b a t (vanishes_of_outOfReach hab))

def bump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

def here : Device :=
  HasCompactSupport.toSchwartzMap (f := fun x => ((bump x : ℝ) : ℂ))
    (bump.hasCompactSupport.comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp bump.contDiff)

def there : Device := here.compSubConstCLM ℂ 3

theorem here_apply (x : ℝ) : here x = ((bump x : ℝ) : ℂ) := rfl

theorem there_apply (x : ℝ) : there x = here (x - 3) := rfl

theorem tsupport_here : tsupport here ⊆ Metric.closedBall 0 1 := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  rw [mem_support, here_apply, Ne, Complex.ofReal_eq_zero] at hx
  exact Metric.ball_subset_closedBall (bump.support_eq ▸ hx)

theorem tsupport_there : tsupport there ⊆ Metric.closedBall 3 1 := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  have := tsupport_here (subset_tsupport _ (show here (x - 3) ≠ 0 from hx))
  rwa [mem_closedBall_iff_norm, sub_zero, ← mem_closedBall_iff_norm] at this

theorem here_zero : here 0 ≠ 0 := by
  rw [here_apply, Complex.ofReal_ne_zero]
  exact (bump.pos_of_mem_ball (Metric.mem_ball_self bump.rOut_pos)).ne'

theorem fourier_here_zero : 𝓕 here 0 ≠ 0 := by
  have h : 𝓕 here 0 = ((∫ x, bump x : ℝ) : ℂ) := by
    rw [fourier_coe, Real.fourier_eq, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [here_apply]
  rw [h, Complex.ofReal_ne_zero]
  exact bump.integral_pos.ne'

theorem not_ae_zero {w : ℝ → ℝ} (hw : ∀ p, 0 < p → w p ≠ 0) :
    ¬ (fun p : ℝ => ((w p : ℝ) : ℂ) * 𝓕 here p) =ᵐ[volume] 0 := by
  intro h
  have ho : IsOpen ({p : ℝ | 𝓕 here p ≠ 0} ∩ Ioi 0) :=
    ((𝓕 here).continuous.isOpen_preimage _ isOpen_ne).inter isOpen_Ioi
  have hne : ({p : ℝ | 𝓕 here p ≠ 0} ∩ Ioi 0).Nonempty := by
    have h1 : ∀ᶠ p in nhdsWithin (0 : ℝ) (Ioi 0), 𝓕 here p ≠ 0 :=
      ((𝓕 here).continuous.continuousAt.eventually_ne fourier_here_zero).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨p, hp, hp0⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨p, hp, hp0⟩
  refine (ho.measure_pos volume hne).ne' (measure_mono_null (fun p hp => ?_) h)
  change ¬ ((w p : ℝ) : ℂ) * 𝓕 here p = 0
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (hw p hp.2)) hp.1

theorem fourier_there (p : ℝ) :
    phaseSymbol (fun q => 2 * Real.pi * q) 3 p * 𝓕 there p = 𝓕 here p := by
  have h : there.compSubConstCLM ℂ (-3) = here := by
    ext x
    simp [there]
  rw [← fourier_shift, h]

theorem apart (F : FreeCharge ℝ Device (volume : Measure ℝ)) (h : ∀ f, F.place f = tsupport f)
    {g : Device} (hg : g ≠ 0) (hs : tsupport g ⊆ Metric.closedBall 3 1) :
    F.theory.Apart here g := by
  obtain ⟨x, hx⟩ : ∃ x, g x ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hg (SchwartzMap.ext hne)
  refine ⟨⟨0, ?_⟩, ⟨x, ?_⟩, 1, one_pos, fun p hp q hq => ?_⟩
  · change (0 : ℝ) ∈ F.place here
    rw [h]
    exact subset_tsupport _ here_zero
  · change x ∈ F.place g
    rw [h]
    exact subset_tsupport _ hx
  · have hp' : p ∈ tsupport here := h here ▸ hp
    have hq' : q ∈ tsupport g := h g ▸ hq
    have h1 := abs_le.mp (by simpa using tsupport_here hp' : |p| ≤ 1)
    have h2 := abs_le.mp (by simpa [Real.dist_eq] using hs hq' : |q - 3| ≤ 1)
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [h1.2, h2.1])]
    linarith [h1.2, h2.1]

theorem there_ne_zero : there ≠ 0 := fun h =>
  here_zero (by simpa [there_apply] using congrArg (fun f : Device => f 3) h)

theorem overlap_ne_zero {F : FreeCharge ℝ Device (volume : Measure ℝ)} {w : ℝ → ℝ}
    (hw : ∀ p, 0 < p → w p ≠ 0)
    (hp : ∀ f, F.particle f =ᵐ[volume] fun p : ℝ => ((w p : ℝ) : ℂ) * 𝓕 f p)
    (hf : ∀ p, w p ≠ 0 → F.freq p = 2 * Real.pi * p) :
    inner ℂ (F.wave 3 (F.particle there)) (F.particle here) ≠ 0 := by
  have h : F.wave 3 (F.particle there) = F.particle here := by
    refine Lp.ext ?_
    filter_upwards [phaseL2_coeFn F.freq F.measurable_freq 3 (F.particle there), hp there,
      hp here] with p h1 h2 h3
    have h1' : F.wave 3 (F.particle there) p =
        phaseSymbol F.freq 3 p * F.particle there p := h1
    rw [h1', h2, h3, ← fourier_there]
    by_cases h0 : w p = 0
    · simp [h0]
    · rw [phaseSymbol, phaseSymbol, hf p h0]
      ring
  rw [h, Ne, inner_self_eq_zero]
  intro h0
  refine not_ae_zero hw ((hp here).symm.trans ?_)
  rw [h0]
  exact Lp.coeFn_zero ℂ 2 volume

theorem delivers_of_overlap {F : FreeCharge ℝ Device (volume : Measure ℝ)}
    (h : ∀ f, F.place f = tsupport f) (ha : F.antiparticle here = 0)
    (ho : inner ℂ (F.wave 3 (F.particle there)) (F.particle here) ≠ 0) : F.theory.Delivers := by
  refine ⟨here, there, apart F h there_ne_zero tsupport_there, 3, three_pos, ?_⟩
  rw [F.influence_of_no_antiparticle 3 ha]
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr ho)

theorem withoutAntiparticles_overlap :
    inner ℂ (withoutAntiparticles.wave 3 (withoutAntiparticles.particle there))
      (withoutAntiparticles.particle here) ≠ 0 :=
  overlap_ne_zero (fun _ => strength_ne_zero) rightward_coeFn fun p hp => by
    change 2 * Real.pi * |p| = _
    rw [abs_of_pos (pos_of_strength_ne_zero hp)]

theorem withoutAntiparticles_delivers : withoutAntiparticles.theory.Delivers :=
  delivers_of_overlap (fun _ => rfl) rfl withoutAntiparticles_overlap

theorem emptySea_delivers : emptySea.theory.Delivers :=
  delivers_of_overlap (fun _ => rfl) rfl <|
    overlap_ne_zero (w := fun _ => 1) (fun _ _ => one_ne_zero)
      (fun f => (everyWave_coeFn f).trans (ae_of_all _ fun p => by simp)) fun _ _ => rfl

def slopeThere : Device := (derivCLM ℂ ℂ here).compSubConstCLM ℂ 3

theorem tsupport_slopeThere : tsupport slopeThere ⊆ Metric.closedBall 3 1 := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  have := tsupport_here (tsupport_derivCLM_subset ℂ here
    (subset_tsupport _ (show derivCLM ℂ ℂ here (x - 3) ≠ 0 from hx)))
  rwa [mem_closedBall_iff_norm, sub_zero, ← mem_closedBall_iff_norm] at this

theorem fourier_slopeThere (p : ℝ) : phaseSymbol (fun q => 2 * Real.pi * q) 3 p *
    𝓕 slopeThere p = 2 * Real.pi * Complex.I * p * 𝓕 here p := by
  have h : slopeThere.compSubConstCLM ℂ (-3) = derivCLM ℂ ℂ here := by
    ext x
    simp [slopeThere]
  rw [← fourier_shift, h, fourier_derivative]

theorem weight_pos {w : ℝ → ℝ} (hw : Measurable w) (hb : ∀ p, |w p| ≤ 1 + p ^ 2)
    (h0 : ∀ p, 0 < p → w p ≠ 0) : 0 < ∫ p, ‖(w p : ℂ) * 𝓕 here p‖ ^ 2 := by
  have hi : Integrable fun p : ℝ => ‖(w p : ℂ) * 𝓕 here p‖ ^ 2 := by
    simpa using (memLp_weight hw hb here).integrable_norm_pow two_ne_zero
  refine lt_of_le_of_ne (integral_nonneg fun p => sq_nonneg _) fun h => not_ae_zero h0 ?_
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg _) hi).mp h.symm] with p hp
  exact norm_eq_zero.mp (by simpa using hp)

theorem slopeThere_ne_zero : slopeThere ≠ 0 := fun h => by
  refine not_ae_zero (w := fun p => p) (fun p hp => hp.ne') (ae_of_all _ fun p => ?_)
  have h1 := fourier_slopeThere p
  rw [h, FourierTransform.fourier_zero, zero_apply, mul_zero, mul_assoc] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_left Complex.two_pi_I_ne_zero

theorem inner_slope (c : ℂ) (r : ℝ) : inner ℂ (2 * Real.pi * Complex.I * r * c) ((r : ℂ) * c) =
    -(2 * Real.pi * Complex.I) * ((‖(r : ℂ) * c‖ ^ 2 : ℝ) : ℂ) := by
  have h : inner ℂ ((r : ℂ) * c) ((r : ℂ) * c) = ((‖(r : ℂ) * c‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have hc : conj (2 * Real.pi * Complex.I) = -(2 * Real.pi * Complex.I) := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    ring
  rw [mul_assoc, ← smul_eq_mul (2 * Real.pi * Complex.I), inner_smul_left, h, hc]

theorem response_slope : withAntiparticles.response 3 here slopeThere =
    -(2 * Real.pi * Complex.I) * ((∫ p : ℝ, ‖(p : ℂ) * 𝓕 here p‖ ^ 2 : ℝ) : ℂ) := by
  rw [response_withAntiparticles, ← integral_complex_ofReal, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  change inner ℂ (phaseSymbol (fun q => 2 * Real.pi * q) 3 p * 𝓕 slopeThere p) _ = _
  rw [fourier_slopeThere, inner_slope]

theorem overlap_slope : inner ℂ (withAntiparticles.wave 3 (withAntiparticles.particle slopeThere))
      (withAntiparticles.particle here) =
    -(2 * Real.pi * Complex.I) * ((∫ p : ℝ, ‖((max p 0 : ℝ) : ℂ) * 𝓕 here p‖ ^ 2 : ℝ) : ℂ) := by
  change inner ℂ (withAntiparticles.wave 3 (rightward slopeThere)) (rightward here) = _
  rw [inner_wave 3 (rightward_coeFn slopeThere) (rightward_coeFn here),
    ← integral_complex_ofReal, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  change inner ℂ (phaseSymbol withAntiparticles.freq 3 p * ((strength p : ℂ) * 𝓕 slopeThere p))
    ((strength p : ℂ) * 𝓕 here p) =
      -(2 * Real.pi * Complex.I) * ((‖((max p 0 : ℝ) : ℂ) * 𝓕 here p‖ ^ 2 : ℝ) : ℂ)
  rcases le_total p 0 with h | h
  · rw [strength_of_nonpos h, max_eq_right h]
    simp
  · have hf : phaseSymbol withAntiparticles.freq 3 p =
        phaseSymbol (fun q => 2 * Real.pi * q) 3 p := by
      simp only [phaseSymbol, withAntiparticles, abs_of_nonneg h]
    have hq : (strength p : ℂ) * (strength p : ℂ) = p := by exact_mod_cast strength_mul_self h
    rw [hf, mul_left_comm, fourier_slopeThere, max_eq_left h, ← inner_slope]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    linear_combination (𝓕 here p * (conj (2 : ℂ) * (Real.pi : ℂ) * conj Complex.I * (p : ℂ) *
      conj (𝓕 here p))) * hq

theorem withAntiparticles_influence : withAntiparticles.theory.influence 3 here slopeThere =
    (2 * Real.pi) ^ 2 * (∫ p : ℝ, ‖(p : ℂ) * 𝓕 here p‖ ^ 2) *
      ∫ p : ℝ, ‖((max p 0 : ℝ) : ℂ) * 𝓕 here p‖ ^ 2 := by
  rw [withAntiparticles.influence_eq, response_slope, overlap_slope, ← Complex.ofReal_re (_ * _)]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  push_cast
  linear_combination -(4 * (Real.pi : ℂ) ^ 2 *
    ((∫ p : ℝ, ‖(p : ℂ) * 𝓕 here p‖ ^ 2 : ℝ) : ℂ) *
    ((∫ p : ℝ, ‖((max p 0 : ℝ) : ℂ) * 𝓕 here p‖ ^ 2 : ℝ) : ℂ)) * Complex.I_sq

theorem withAntiparticles_delivers : withAntiparticles.theory.Delivers := by
  refine ⟨here, slopeThere, apart _ (fun _ => rfl) slopeThere_ne_zero tsupport_slopeThere, 3,
    three_pos, ?_⟩
  rw [withAntiparticles_influence]
  have h1 := weight_pos (w := fun p => p) measurable_id (fun p => abs_le.mpr
    ⟨by nlinarith [sq_nonneg (p + 1)], by nlinarith [sq_nonneg (p - 1)]⟩) fun p hp => hp.ne'
  have h2 := weight_pos (w := fun p => max p 0) (measurable_id.max measurable_const)
    (fun p => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by nlinarith [sq_nonneg (p - 1)]) (by positivity))
    fun p hp => by rw [max_eq_left hp.le]; exact hp.ne'
  positivity

theorem lowestEnergy_of_abs (F : FreeCharge ℝ Device (volume : Measure ℝ))
    (h : ∀ p, F.freq p = 2 * Real.pi * |p|) : F.theory.LowestEnergy :=
  F.lowestEnergy fun p => by
    rw [h]
    positivity

theorem world_with_antiparticles :
    withAntiparticles.theory.SpeedLimit ∧ ¬ withAntiparticles.theory.EarlyInfluence ∧
      withAntiparticles.theory.LowestEnergy ∧ withAntiparticles.theory.Delivers ∧
      withAntiparticles.theory.OppositeChargeExists :=
  have hE := lowestEnergy_of_abs withAntiparticles fun _ => rfl
  ⟨withAntiparticles_speedLimit,
    withAntiparticles.theory.no_earlyInfluence_of_speedLimit withAntiparticles_speedLimit, hE,
    withAntiparticles_delivers,
    withAntiparticles.theory.oppositeChargeExists_of_speedLimit_lowestEnergy_delivers
      withAntiparticles_speedLimit hE withAntiparticles_delivers⟩

theorem world_without_speedLimit :
    withoutAntiparticles.theory.FasterThanLightSignal ∧
      withoutAntiparticles.theory.EarlyInfluence ∧
      ¬ withoutAntiparticles.theory.SpeedLimit ∧ withoutAntiparticles.theory.LowestEnergy ∧
      withoutAntiparticles.theory.Delivers ∧
      ¬ withoutAntiparticles.theory.OppositeChargeExists :=
  have hE := lowestEnergy_of_abs withoutAntiparticles fun _ => rfl
  have hA := withoutAntiparticles.no_opposite fun _ => rfl
  have hF := withoutAntiparticles.theory
    |>.fasterThanLightSignal_of_no_oppositeCharge_lowestEnergy_delivers hE
      withoutAntiparticles_delivers hA
  have hI := withoutAntiparticles.theory.earlyInfluence_of_signal hF
  ⟨hF, hI, fun hS => withoutAntiparticles.theory.no_earlyInfluence_of_speedLimit hS hI, hE,
    withoutAntiparticles_delivers, hA⟩

theorem world_without_lowestEnergy :
    emptySea.theory.SpeedLimit ∧ ¬ emptySea.theory.EarlyInfluence ∧
      ¬ emptySea.theory.LowestEnergy ∧ emptySea.theory.Delivers ∧
      ¬ emptySea.theory.OppositeChargeExists :=
  have hA := emptySea.no_opposite fun _ => rfl
  ⟨emptySea_speedLimit, emptySea.theory.no_earlyInfluence_of_speedLimit emptySea_speedLimit,
    fun hE => hA (emptySea.theory.oppositeChargeExists_of_speedLimit_lowestEnergy_delivers
      emptySea_speedLimit hE emptySea_delivers), emptySea_delivers, hA⟩

theorem frozen_emits : frozen.theory.emit here frozen.theory.empty ≠ 0 := fun h => by
  have h1 : BoseFockSpace.creation _ (everyWave here) (BoseFockSpace.vacuum _) = 0 := by
    have h2 : BoseFockSpace.creation _ (everyWave here) (BoseFockSpace.vacuum _) +
        BoseFockSpace.annihilation _ 0 (BoseFockSpace.vacuum _) = 0 := congrArg Subtype.val h
    rwa [BoseFockSpace.vacuum_annihilation, add_zero] at h2
  refine BoseFockSpace.DomainEscaper.creation_vacuum_ne_zero _ (fun h0 => ?_) h1
  refine not_ae_zero (w := fun _ => 1) (fun _ _ => one_ne_zero) ?_
  filter_upwards [everyWave_coeFn here, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with p h2 h3
  rw [h0, h3] at h2
  simpa using h2.symm

theorem world_without_delivery :
    frozen.theory.SpeedLimit ∧ ¬ frozen.theory.EarlyInfluence ∧ frozen.theory.LowestEnergy ∧
      (∃ d, frozen.theory.emit d frozen.theory.empty ≠ 0) ∧ ¬ frozen.theory.Delivers ∧
      (∀ a b, frozen.theory.Apart a b → ∀ t,
        frozen.theory.click t b (frozen.theory.emit a frozen.theory.empty) = 0) ∧
      ¬ frozen.theory.OppositeChargeExists :=
  have hA := frozen.no_opposite fun _ => rfl
  have hE := frozen.lowestEnergy fun _ => zero_le_one
  have hD : ¬ frozen.theory.Delivers := fun hD =>
    hA (frozen.theory.oppositeChargeExists_of_speedLimit_lowestEnergy_delivers
      frozen_speedLimit hE hD)
  ⟨frozen_speedLimit, frozen.theory.no_earlyInfluence_of_speedLimit frozen_speedLimit, hE,
    ⟨here, frozen_emits⟩, hD, fun _ _ =>
      frozen.theory.never_found_of_no_oppositeCharge_lowestEnergy_not_delivers hE hA hD, hA⟩

end FourWorlds

assert_pure_kernel FourWorlds.overlap_fourier
assert_pure_kernel FourWorlds.overlap_momentum
assert_pure_kernel FourWorlds.world_with_antiparticles
assert_pure_kernel FourWorlds.world_without_speedLimit
assert_pure_kernel FourWorlds.world_without_lowestEnergy
assert_pure_kernel FourWorlds.world_without_delivery

end PhysProof.Antiparticles
