import PhysProof.Linter
import PhysProof.Physics.QFT.Constructive.LatticeFreeFieldEuclideanLimitRiemann
import PhysProof.Physics.QFT.Constructive.LatticeFreeFieldEuclideanLimitWick

/-! Lattice Free Field on Sites — The two-point sum over lattice sites as a momentum integral, and the lattice Parseval identity with its limit. The limit of the correlations is in LatticeFreeFieldEuclideanLimitSymmetry. -/

noncomputable section

namespace PhysProof.LatticeFreeField

open MeasureTheory Filter Topology Real
open scoped FourierTransform SchwartzMap

variable {d n : ℕ} {a m : ℝ}

def siteTwoPoint (a m : ℝ) (f g : Space d → ℂ) : ℂ :=
  (a : ℂ) ^ d * (a : ℂ) ^ d * ∑' z : (Fin d → ℤ) × (Fin d → ℤ),
    f (latticePoint a z.1) * latticePropagator a m (latticePoint a z.1 - latticePoint a z.2) *
      g (latticePoint a z.2)

def siteCorrelation (a m : ℝ) (f : Fin n → Space d → ℂ) : ℂ :=
  wickSum fun i j => siteTwoPoint a m (f i) (f j)

def siteFourier (a : ℝ) (f : Space d → ℂ) (ξ : Space d) : ℂ :=
  (a : ℂ) ^ d * ∑' n : Fin d → ℤ, (𝐞 (-inner ℝ ξ (latticePoint a n)) : ℂ) * f (latticePoint a n)

theorem schwartz_decay (f : 𝓢(Space d, ℂ)) :
    ∃ C, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * decayWeight d x := by
  refine ⟨2 ^ (d + 1) * (Finset.Iic (d + 1, 0)).sup
    (fun m => SchwartzMap.seminorm ℝ (E := Space d) (F := ℂ) m.1 m.2) f,
    mul_nonneg (by positivity) (apply_nonneg _ _), fun x => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (d + 1, 0))
    (k := d + 1) (n := 0) le_rfl le_rfl f x
  rw [norm_iteratedFDeriv_zero] at h
  rw [decayWeight, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact h

theorem schwartz_summable (ha : 0 < a) (f : 𝓢(Space d, ℂ)) :
    Summable fun n : Fin d → ℤ => ‖f (latticePoint a n)‖ := by
  obtain ⟨C, hC0, hC⟩ := schwartz_decay f
  exact summable_site ha hC hC0

theorem siteFourier_tendsto (f : 𝓢(Space d, ℂ)) (ξ : Space d) :
    Tendsto (fun a : ℝ => siteFourier a f ξ) (𝓝[>] 0) (𝓝 (𝓕 (f : Space d → ℂ) ξ)) := by
  obtain ⟨C, hC0, hC⟩ := schwartz_decay f
  have hc : Continuous fun x : Space d => (𝐞 (-inner ℝ ξ x) : ℂ) * f x := by
    refine Continuous.mul ?_ f.continuous
    simp only [Real.fourierChar_apply]
    fun_prop
  have h := riemannSum_tendsto (h := fun x : Space d => (𝐞 (-inner ℝ ξ x) : ℂ) * f x) hc
    (fun x => by rw [norm_mul, norm_phase, one_mul]; exact hC x) hC0
  have e : 𝓕 (f : Space d → ℂ) ξ = ∫ x : Space d, (𝐞 (-inner ℝ ξ x) : ℂ) * f x := by
    rw [Real.fourier_eq]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [Circle.smul_def, real_inner_comm]
  rw [e]
  exact h

theorem siteFourier_summable (ha : 0 < a) (f : 𝓢(Space d, ℂ)) (ξ : Space d) :
    Summable fun n : Fin d → ℤ =>
      ‖(𝐞 (-inner ℝ ξ (latticePoint a n)) : ℂ) * f (latticePoint a n)‖ := by
  simp only [norm_mul, norm_phase, one_mul]
  exact schwartz_summable ha f

theorem continuous_siteFourier (ha : 0 < a) (f : 𝓢(Space d, ℂ)) :
    Continuous (siteFourier a (f : Space d → ℂ)) := by
  refine continuous_const.mul (continuous_tsum (fun n => ?_) (schwartz_summable ha f) fun n ξ => ?_)
  · refine Continuous.mul ?_ continuous_const
    simp only [Real.fourierChar_apply]
    fun_prop
  · rw [norm_mul, norm_phase, one_mul]

theorem siteTwoPoint_eq (ha : 0 < a) (hm : 0 < m) (f g : 𝓢(Space d, ℂ)) :
    siteTwoPoint a m f g = ∫ ξ : Space d, (latticeWeight a m ((2 * π) • ξ) : ℂ) *
      (siteFourier a f (-ξ) * siteFourier a g ξ) := by
  let T : (Fin d → ℤ) × (Fin d → ℤ) → Space d → ℂ := fun z ξ =>
    (f (latticePoint a z.1) * g (latticePoint a z.2)) * ((latticeWeight a m ((2 * π) • ξ) : ℂ) *
      (𝐞 (inner ℝ ξ (latticePoint a z.1 - latticePoint a z.2)) : ℂ))
  have hT : ∀ z, Integrable (T z) := fun z => (integrable_weight_phase ha hm _).const_mul _
  have hTn : ∀ z, ∫ ξ, ‖T z ξ‖ = ‖f (latticePoint a z.1)‖ * ‖g (latticePoint a z.2)‖ *
      ∫ ξ : Space d, ‖(latticeWeight a m ((2 * π) • ξ) : ℂ)‖ := fun z => by
    simp only [T, norm_mul, norm_phase, mul_one]
    rw [integral_const_mul]
  have hS : Summable fun z => ∫ ξ, ‖T z ξ‖ := by
    simp only [hTn]
    exact ((schwartz_summable ha f).mul_of_nonneg (schwartz_summable ha g)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).mul_right _
  have h1 := integral_tsum_of_summable_integral_norm hT hS
  have h2 : ∀ z : (Fin d → ℤ) × (Fin d → ℤ), f (latticePoint a z.1) *
      latticePropagator a m (latticePoint a z.1 - latticePoint a z.2) * g (latticePoint a z.2) =
        ∫ ξ, T z ξ := fun z => by
    simp only [T, latticePropagator]
    rw [integral_const_mul]
    ring
  unfold siteTwoPoint
  simp only [h2]
  rw [h1, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [siteFourier]
  have h3 := tsum_mul_tsum_of_summable_norm (siteFourier_summable ha f (-ξ))
    (siteFourier_summable ha g ξ)
  have h4 : ∀ z, T z ξ = (latticeWeight a m ((2 * π) • ξ) : ℂ) *
      (((𝐞 (-inner ℝ (-ξ) (latticePoint a z.1)) : ℂ) * f (latticePoint a z.1)) *
        ((𝐞 (-inner ℝ ξ (latticePoint a z.2)) : ℂ) * g (latticePoint a z.2))) := fun z => by
    simp only [T]
    rw [inner_neg_left, neg_neg, inner_sub_right, sub_eq_add_neg, AddChar.map_add_eq_mul,
      Circle.coe_mul]
    ring
  simp only [h4]
  rw [tsum_mul_left, ← h3]
  ring

theorem latticePoint_sub (a : ℝ) (n k : Fin d → ℤ) :
    latticePoint a n - latticePoint a k = latticePoint a (n - k) := by
  ext i
  simp [latticePoint, mul_sub]

theorem star_phase (t : ℝ) : (starRingEnd ℂ) (𝐞 t : ℂ) = (𝐞 (-t) : ℂ) := by
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

theorem integral_zone_siteFourier_sq (ha : 0 < a) (f : 𝓢(Space d, ℂ)) :
    ((∫ ξ in dualZone d a, ‖siteFourier a f ξ‖ ^ 2 : ℝ) : ℂ) =
      (a : ℂ) ^ d * ∑' n : Fin d → ℤ, ((‖f (latticePoint a n)‖ ^ 2 : ℝ) : ℂ) := by
  let T : (Fin d → ℤ) × (Fin d → ℤ) → Space d → ℂ := fun z ξ =>
    ((starRingEnd ℂ) (f (latticePoint a z.1)) * f (latticePoint a z.2)) *
      (𝐞 (inner ℝ ξ (latticePoint a (z.1 - z.2))) : ℂ)
  have hfin : IsFiniteMeasure (volume.restrict (dualZone d a)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (volume_dualZone_ne_top d a).lt_top⟩
  have hph : ∀ x : Space d, Integrable (fun ξ : Space d => (𝐞 (inner ℝ ξ x) : ℂ))
      (volume.restrict (dualZone d a)) := fun x =>
    Integrable.of_bound (continuous_phase x).aestronglyMeasurable 1
      (Eventually.of_forall fun _ => (norm_phase _).le)
  have hT : ∀ z, Integrable (T z) (volume.restrict (dualZone d a)) := fun z =>
    (hph _).const_mul _
  have hTn : ∀ z, ∫ ξ in dualZone d a, ‖T z ξ‖ =
      ‖f (latticePoint a z.1)‖ * ‖f (latticePoint a z.2)‖ * volume.real (dualZone d a) :=
    fun z => by
      simp only [T, norm_mul, norm_phase, mul_one, RCLike.norm_conj]
      rw [MeasureTheory.setIntegral_const, smul_eq_mul]
      ring
  have hS : Summable fun z => ∫ ξ in dualZone d a, ‖T z ξ‖ := by
    simp only [hTn]
    exact ((schwartz_summable ha f).mul_of_nonneg (schwartz_summable ha f)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).mul_right _
  have hsq : ∀ ξ : Space d, ((‖siteFourier a f ξ‖ ^ 2 : ℝ) : ℂ) =
      (a : ℂ) ^ d * (a : ℂ) ^ d * ∑' z, T z ξ := fun ξ => by
    have hs := siteFourier_summable ha f ξ
    have hs' : Summable fun n : Fin d → ℤ => ‖(starRingEnd ℂ)
        ((𝐞 (-inner ℝ ξ (latticePoint a n)) : ℂ) * f (latticePoint a n))‖ := by
      simpa only [RCLike.norm_conj] using hs
    have h3 := tsum_mul_tsum_of_summable_norm hs' hs
    have h4 : ∀ z, T z ξ = (starRingEnd ℂ)
        ((𝐞 (-inner ℝ ξ (latticePoint a z.1)) : ℂ) * f (latticePoint a z.1)) *
          ((𝐞 (-inner ℝ ξ (latticePoint a z.2)) : ℂ) * f (latticePoint a z.2)) := fun z => by
      simp only [T]
      rw [map_mul, star_phase, neg_neg, ← latticePoint_sub, inner_sub_right, sub_eq_add_neg,
        AddChar.map_add_eq_mul, Circle.coe_mul]
      ring
    simp only [h4]
    rw [← h3, ← Complex.conj_tsum, Complex.ofReal_pow, ← Complex.conj_mul']
    simp only [siteFourier, map_mul, map_pow, Complex.conj_ofReal]
    ring
  rw [← integral_complex_ofReal]
  simp only [hsq]
  rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm hT hS]
  have hz : ∀ z, ∫ ξ in dualZone d a, T z ξ = if z.1 = z.2 then
      ((‖f (latticePoint a z.1)‖ ^ 2 : ℝ) : ℂ) * ((a : ℂ) ^ d)⁻¹ else 0 := fun z => by
    have h5 := zoneKernel_latticePoint ha (z.1 - z.2)
    rw [zoneKernel] at h5
    simp only [T]
    rw [integral_const_mul, h5]
    simp only [sub_eq_zero]
    split_ifs with h
    · rw [← h, Complex.conj_mul']
      push_cast
      ring
    · rw [mul_zero]
  have hsum : Summable fun z => ∫ ξ in dualZone d a, T z ξ :=
    hS.of_norm_bounded fun z => norm_integral_le_integral_norm _
  rw [hsum.tsum_prod]
  have hin : ∀ n : Fin d → ℤ, ∑' k, ∫ ξ in dualZone d a, T (n, k) ξ =
      ((‖f (latticePoint a n)‖ ^ 2 : ℝ) : ℂ) * ((a : ℂ) ^ d)⁻¹ := fun n => by
    simp only [hz]
    rw [tsum_eq_single n fun k hk => if_neg hk.symm, if_pos rfl]
  simp only [hin]
  rw [tsum_mul_right]
  have hne : (a : ℂ) ^ d ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ha.ne')
  field_simp

theorem zone_siteFourier_sq_tendsto (f : 𝓢(Space d, ℂ)) :
    Tendsto (fun a : ℝ => ∫ ξ in dualZone d a, ‖siteFourier a f ξ‖ ^ 2) (𝓝[>] 0)
      (𝓝 (∫ ξ, ‖𝓕 (f : Space d → ℂ) ξ‖ ^ 2)) := by
  obtain ⟨C, hC0, hC⟩ := schwartz_decay f
  have hw : ∀ x : Space d, decayWeight d x ≤ 1 := fun x =>
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg x]))
  have h := riemannSum_tendsto (h := fun x : Space d => ((‖f x‖ ^ 2 : ℝ) : ℂ)) (C := C * C)
    (by fun_prop) (fun x => by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h0 := decayWeight_nonneg x
      have h1 : ‖f x‖ ≤ C := (hC x).trans (mul_le_of_le_one_right hC0 (hw x))
      calc ‖f x‖ ^ 2 = ‖f x‖ * ‖f x‖ := sq _
        _ ≤ C * (C * decayWeight d x) := mul_le_mul h1 (hC x) (norm_nonneg _) hC0
        _ = _ := by ring) (mul_nonneg hC0 hC0)
  rw [integral_complex_ofReal, ← SchwartzMap.integral_norm_sq_fourier f] at h
  have h2 := (Complex.continuous_re.tendsto _).comp h
  rw [Complex.ofReal_re] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [Function.comp_apply, ← integral_zone_siteFourier_sq ha f, Complex.ofReal_re]

end PhysProof.LatticeFreeField

assert_no_sorry PhysProof.LatticeFreeField.siteTwoPoint_eq
assert_no_sorry PhysProof.LatticeFreeField.integral_zone_siteFourier_sq
assert_no_sorry PhysProof.LatticeFreeField.zone_siteFourier_sq_tendsto
assert_pure_kernel PhysProof.LatticeFreeField.siteTwoPoint_eq
assert_pure_kernel PhysProof.LatticeFreeField.integral_zone_siteFourier_sq
assert_pure_kernel PhysProof.LatticeFreeField.zone_siteFourier_sq_tendsto
