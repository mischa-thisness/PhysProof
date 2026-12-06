import PhysProof.Physics.QFT.FreeField.MassShellLorentz
import PhysProof.Physics.QFT.Axioms.WightmanAxioms
import PhysProof.Util.AssertPureKernel

/-! Forward-cone support and the massive particle-sector gap — The actual n-particle momentum symbol is the sum of the positive mass-shell four-vectors. -/

noncomputable section
open scoped BigOperators

namespace PhysProof.MassShellSpectrum

abbrev Momentum := MassShellLorentz.Momentum

instance massShellMeasure_sigmaFinite (m : ℝ) :
    MeasureTheory.SigmaFinite (MassShellLorentz.measure m) := by
  unfold MassShellLorentz.measure
  exact MeasureTheory.SigmaFinite.withDensity_ofReal _

def totalMomentum (m : ℝ) (n : ℕ) (p : Fin n → Momentum) : Fin 4 → ℝ :=
  fun μ => ∑ i, 2 * Real.pi * MassShellLorentz.shell m (p i) μ

@[simp] theorem totalMomentum_time (m : ℝ) (n : ℕ) (p : Fin n → Momentum) :
    totalMomentum m n p 0 = 2 * Real.pi * ∑ i, MassShellLorentz.energy m (p i) := by
  simp [totalMomentum, Finset.mul_sum]

@[simp] theorem totalMomentum_spatial (m : ℝ) (n : ℕ) (p : Fin n → Momentum)
    (j : Fin 3) : totalMomentum m n p j.succ = 2 * Real.pi * (∑ i, p i) j := by
  simp [totalMomentum, Finset.mul_sum]

def augmented (m : ℝ) (p : Momentum) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (Fin.cons m (WithLp.ofLp p))

@[simp] theorem augmented_zero (m : ℝ) (p : Momentum) : augmented m p 0 = m := rfl
@[simp] theorem augmented_succ (m : ℝ) (p : Momentum) (j : Fin 3) :
    augmented m p j.succ = p j := rfl

theorem augmented_norm_sq (m : ℝ) (p : Momentum) :
    ‖augmented m p‖ ^ 2 = m ^ 2 + ‖p‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  simp only [augmented_zero, augmented_succ, EuclideanSpace.real_norm_sq_eq]

theorem augmented_norm (m : ℝ) (p : Momentum) :
    ‖augmented m p‖ = MassShellLorentz.energy m p := by
  change ‖augmented m p‖ = Real.sqrt (‖p‖ ^ 2 + m ^ 2)
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
  rw [augmented_norm_sq, Real.sq_sqrt (by positivity)]
  ring

theorem sum_augmented (m : ℝ) (n : ℕ) (p : Fin n → Momentum) :
    ∑ i, augmented m (p i) = augmented ((n : ℝ) * m) (∑ i, p i) := by
  ext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp
  · simp

theorem sum_energy_sq_lower_bound (m : ℝ) (n : ℕ) (p : Fin n → Momentum) :
    ((n : ℝ) * m) ^ 2 + ‖∑ i, p i‖ ^ 2 ≤
      (∑ i, MassShellLorentz.energy m (p i)) ^ 2 := by
  have h := norm_sum_le (Finset.univ : Finset (Fin n)) (fun i => augmented m (p i))
  simp only [augmented_norm, sum_augmented] at h
  have hleft := augmented_norm_sq ((n : ℝ) * m) (∑ i, p i)
  rw [augmented_norm] at hleft
  have hs : 0 ≤ ∑ i, MassShellLorentz.energy m (p i) :=
    Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  nlinarith [show 0 ≤ MassShellLorentz.energy ((n : ℝ) * m) (∑ i, p i) from
    Real.sqrt_nonneg _]

private theorem lorentz_self_coordinates (q : Fin 4 → ℝ) :
    lorentzInner q q = -(q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2 := by
  simp [lorentzInner, minkowskiMetric, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

theorem totalMomentum_lorentz (m : ℝ) (n : ℕ) (p : Fin n → Momentum) :
    lorentzInner (totalMomentum m n p) (totalMomentum m n p) =
      (2 * Real.pi) ^ 2 *
        (-(∑ i, MassShellLorentz.energy m (p i)) ^ 2 + ‖∑ i, p i‖ ^ 2) := by
  rw [lorentz_self_coordinates, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rw [totalMomentum_time]
  change -(2 * Real.pi * ∑ i, MassShellLorentz.energy m (p i)) ^ 2 +
    (totalMomentum m n p (0 : Fin 3).succ) ^ 2 +
    (totalMomentum m n p (1 : Fin 3).succ) ^ 2 +
    (totalMomentum m n p (2 : Fin 3).succ) ^ 2 = _
  rw [totalMomentum_spatial, totalMomentum_spatial, totalMomentum_spatial]
  ring

theorem invariantMass_sq_lower_bound (m : ℝ) (n : ℕ) (p : Fin n → Momentum) :
    (2 * Real.pi * (n : ℝ) * m) ^ 2 ≤
      -lorentzInner (totalMomentum m n p) (totalMomentum m n p) := by
  rw [totalMomentum_lorentz]
  have h := mul_le_mul_of_nonneg_left (sum_energy_sq_lower_bound m n p)
    (sq_nonneg (2 * Real.pi))
  nlinarith only [h]

theorem totalMomentum_mem_forwardLightCone (m : ℝ) (n : ℕ) (p : Fin n → Momentum) :
    totalMomentum m n p ∈ forwardLightCone := by
  constructor
  · rw [totalMomentum_time]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _)
  · have h := invariantMass_sq_lower_bound m n p
    nlinarith [sq_nonneg (2 * Real.pi * (n : ℝ) * m)]

theorem mass_le_energy (m : ℝ) (hm : 0 ≤ m) (p : Momentum) :
    m ≤ MassShellLorentz.energy m p := by
  unfold MassShellLorentz.energy
  calc
    m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm).symm
    _ ≤ Real.sqrt (‖p‖ ^ 2 + m ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖p‖])

theorem energy_lower_bound (m : ℝ) (hm : 0 ≤ m) (n : ℕ) (p : Fin n → Momentum) :
    2 * Real.pi * (n : ℝ) * m ≤ totalMomentum m n p 0 := by
  rw [totalMomentum_time]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (fun i _ => mass_le_energy m hm (p i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  nlinarith [Real.pi_pos]

theorem positive_sector_energy_gap (m : ℝ) (hm : 0 < m) (n : ℕ) (hn : 0 < n)
    (p : Fin n → Momentum) : 2 * Real.pi * m ≤ totalMomentum m n p 0 := by
  have h := energy_lower_bound m hm.le n p
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmul := mul_le_mul_of_nonneg_right hn' (show 0 ≤ 2 * Real.pi * m by positivity)
  nlinarith only [h, hmul]

theorem invariantMass_lower_bound (m : ℝ) (hm : 0 ≤ m) (n : ℕ)
    (p : Fin n → Momentum) :
    2 * Real.pi * (n : ℝ) * m ≤
      Real.sqrt (-lorentzInner (totalMomentum m n p) (totalMomentum m n p)) := by
  have h := invariantMass_sq_lower_bound m n p
  have hnon : 0 ≤ -lorentzInner (totalMomentum m n p) (totalMomentum m n p) :=
    le_trans (sq_nonneg _) h
  have hs := Real.sq_sqrt hnon
  have hp := Real.sqrt_nonneg (-lorentzInner (totalMomentum m n p) (totalMomentum m n p))
  have hc : 0 ≤ 2 * Real.pi * (n : ℝ) * m :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
      (Nat.cast_nonneg n)) hm
  nlinarith

theorem totalMomentum_permute (m : ℝ) (n : ℕ) (p : Fin n → Momentum)
    (σ : Equiv.Perm (Fin n)) : totalMomentum m n (p ∘ σ) = totalMomentum m n p := by
  funext μ
  exact Equiv.sum_comp σ (fun i => 2 * Real.pi * MassShellLorentz.shell m (p i) μ)

theorem continuous_totalMomentum (m : ℝ) (n : ℕ) : Continuous (totalMomentum m n) := by
  apply continuous_pi
  intro μ
  refine Fin.cases ?_ (fun j => ?_) μ
  · simp only [totalMomentum_time]
    unfold MassShellLorentz.energy
    fun_prop
  · simp only [totalMomentum_spatial]
    fun_prop

theorem measurable_totalMomentum (m : ℝ) (n : ℕ) : Measurable (totalMomentum m n) :=
  (continuous_totalMomentum m n).measurable

@[simp] theorem totalMomentum_vacuum (m : ℝ) (p : Fin 0 → Momentum) :
    totalMomentum m 0 p = 0 := by ext μ; simp [totalMomentum]

theorem totalMomentum_rest (m : ℝ) (hm : 0 ≤ m) (n : ℕ) :
    totalMomentum m n (fun _ => 0) = Pi.single 0 (2 * Real.pi * (n : ℝ) * m) := by
  ext μ
  refine Fin.cases ?_ (fun j => ?_) μ
  · simp [totalMomentum_time, MassShellLorentz.energy, Real.sqrt_sq hm, mul_assoc]
  · simp [totalMomentum_spatial]

theorem preimage_compl_forwardLightCone (m : ℝ) (n : ℕ) :
    totalMomentum m n ⁻¹' forwardLightConeᶜ = ∅ := by
  ext p
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
    not_not]
  exact totalMomentum_mem_forwardLightCone m n p

theorem totalMomentum_energy_not_mem_Ioo (m : ℝ) (hm : 0 < m) (n : ℕ)
    (p : Fin n → Momentum) : totalMomentum m n p 0 ∉ Set.Ioo 0 (2 * Real.pi * m) := by
  cases n with
  | zero => simp
  | succ n =>
    intro hp
    exact (not_lt_of_ge (positive_sector_energy_gap m hm (n + 1) (by omega) p)) hp.2

theorem one_particle_invariantMass_sq (m : ℝ) (p : Momentum) :
    -lorentzInner (totalMomentum m 1 (fun _ => p)) (totalMomentum m 1 (fun _ => p)) =
      (2 * Real.pi * m) ^ 2 := by
  rw [totalMomentum_lorentz]
  simp only [Fin.sum_univ_one]
  unfold MassShellLorentz.energy
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem opposite_pair_totalMomentum (m : ℝ) (p : Momentum) :
    totalMomentum m 2 ![p, -p] = Pi.single 0 (4 * Real.pi * MassShellLorentz.energy m p) := by
  ext μ
  refine Fin.cases ?_ (fun j => ?_) μ
  · simp [totalMomentum_time, Fin.sum_univ_two, MassShellLorentz.energy]
    ring
  · simp [totalMomentum_spatial, Fin.sum_univ_two]

theorem moving_particle_spatial :
    totalMomentum 1 1 (fun _ => WithLp.toLp 2 ![(1 : ℝ), 0, 0]) 1 = 2 * Real.pi := by
  change totalMomentum 1 1 (fun _ => WithLp.toLp 2 ![(1 : ℝ), 0, 0])
    (0 : Fin 3).succ = _
  rw [totalMomentum_spatial]
  simp

theorem vacuum_below_particle_threshold (m : ℝ) (hm : 0 < m) :
    totalMomentum m 0 (fun i => Fin.elim0 i) 0 < 2 * Real.pi * m := by
  simp only [totalMomentum_vacuum, Pi.zero_apply]
  exact mul_pos (mul_pos (by norm_num) Real.pi_pos) hm

theorem massless_nonempty_rest_zero : totalMomentum 0 2 (fun _ => 0) = 0 := by
  rw [totalMomentum_rest 0 (by norm_num)]
  simp

assert_pure_kernel massShellMeasure_sigmaFinite
assert_pure_kernel sum_energy_sq_lower_bound
assert_pure_kernel totalMomentum_mem_forwardLightCone
assert_pure_kernel invariantMass_sq_lower_bound
assert_pure_kernel energy_lower_bound
assert_pure_kernel positive_sector_energy_gap
assert_pure_kernel invariantMass_lower_bound
assert_pure_kernel totalMomentum_permute
assert_pure_kernel measurable_totalMomentum
assert_pure_kernel totalMomentum_vacuum
assert_pure_kernel totalMomentum_rest
assert_pure_kernel preimage_compl_forwardLightCone
assert_pure_kernel totalMomentum_energy_not_mem_Ioo
assert_pure_kernel one_particle_invariantMass_sq
assert_pure_kernel opposite_pair_totalMomentum
assert_pure_kernel moving_particle_spatial
assert_pure_kernel vacuum_below_particle_threshold
assert_pure_kernel massless_nonempty_rest_zero

end PhysProof.MassShellSpectrum
