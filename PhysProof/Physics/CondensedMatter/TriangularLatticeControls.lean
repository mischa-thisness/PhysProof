module

public import PhysProof.Physics.CondensedMatter.TriangularLatticeBridge
public meta import PhysProof.Util.AssertPureKernel

/-! Triangular Lattice Controls — The lattice does not minimize energy against a single point, nor for a potential that charges only its nearest-neighbour distance. -/

public section

namespace PhysProof.Physics.CondensedMatter.TriangularLatticeControls

noncomputable section

open Finset Filter Topology MeasureTheory OAI.AtomicTriangular
open scoped ENNReal

theorem triangular_lattice_universal_energy_minimum_needs_densityOne :
    ¬ ∀ (g : ℝ → ℝ) (C : Set Plane), AdmissiblePotential g → LocallyFinite C →
      latticeEnergy g ≤ energy g C := by
  intro h
  have hg : AdmissiblePotential fun _ => 1 := by
    refine ⟨contDiffOn_const, fun _ _ => zero_le_one, fun r t _ => ?_⟩
    rw [iteratedDeriv_const]
    split_ifs with hr
    · simp [hr]
    · simp
  have h1 := h (fun _ => 1) {0} hg fun R => (Set.finite_singleton 0).inter_of_left _
  have h2 : energy (fun _ => 1) {0} = 0 := by
    have : diskEnergy (fun _ => 1) ({0} : Set Plane) = fun _ => 0 := by
      funext R
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun x hx =>
        Finset.sum_eq_zero fun y hy => absurd ?_ (Finset.ne_of_mem_erase hy))
      have hmem : ∀ z ∈ diskPoints ({0} : Set Plane) R, z = 0 := fun z hz => by
        unfold diskPoints OAI.TriangularUniversal.diskPoints at hz
        split_ifs at hz with hf
        · exact ((Set.Finite.mem_toFinset hf).1 hz).1
        · simp at hz
      rw [hmem x hx, hmem y (Finset.mem_of_mem_erase hy)]
    simp [energy, OAI.TriangularUniversal.energy, this]
  have hp : triangularPoint (1, 0) ≠ 0 := by
    intro h0
    have h3 := congrFun (congrArg (fun v : Plane => (v : Fin 2 → ℝ)) h0) 0
    have hb : 0 < Real.sqrt b := Real.sqrt_pos.mpr (by unfold b; positivity)
    simp [triangularPoint, hb.ne'] at h3
  have h4 : (1 : ℝ≥0∞) ≤ latticeEnergy fun _ => 1 := by
    have := le_tsum (fun _ : {x : Plane // x ∈ A ∧ x ≠ 0} => ENNReal.ofReal 1)
      ⟨triangularPoint (1, 0), ⟨(1, 0), rfl⟩, hp⟩
    simpa [latticeEnergy] using this
  rw [h2] at h1
  exact one_ne_zero (le_antisymm (h4.trans h1) zero_le_one)

theorem norm_axis (a : ℝ) : ‖(EuclideanSpace.single 0 a : Plane)‖ = |a| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.sqrt_sq_eq_abs]

theorem nearest_sq : b * ‖triangularPoint (1, 0)‖ ^ 2 = 1 := by
  have hb : 0 < b := by unfold b; positivity
  have h1 : triangularPoint (1, 0) = (Real.sqrt b)⁻¹ • EuclideanSpace.single 0 (1 : ℝ) := by
    simp [triangularPoint]
  rw [h1, norm_smul, norm_axis, abs_one, mul_one, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt hb.le, mul_inv_cancel₀ hb.ne']

theorem not_rational (r : ℚ) : b * r ≠ 1 := by
  intro h
  have h3 : Irrational (Real.sqrt 3) := by
    have := Nat.Prime.irrational_sqrt (p := 3) (by norm_num)
    exact_mod_cast this
  refine h3 ⟨2 * r⁻¹, ?_⟩
  have h4 : b = (r : ℝ)⁻¹ := eq_inv_of_mul_eq_one_left h
  push_cast
  rw [← h4, b]
  ring

theorem exists_radius (n : ℕ) :
    ∃ x : ℚ, 0 < x ∧ (n : ℝ) < Real.pi * (x : ℝ) ^ 2 ∧ Real.pi * (x : ℝ) ^ 2 < n + 1 := by
  obtain ⟨x, h1, h2⟩ := exists_rat_btwn (Real.sqrt_lt_sqrt (by positivity : (0 : ℝ) ≤ n / Real.pi)
    (div_lt_div_of_pos_right (lt_add_one (n : ℝ)) Real.pi_pos))
  have hx : (0 : ℝ) < x := (Real.sqrt_nonneg _).trans_lt h1
  rw [Real.sqrt_lt' hx, div_lt_iff₀ Real.pi_pos] at h1
  rw [Real.lt_sqrt hx.le, lt_div_iff₀ Real.pi_pos] at h2
  exact ⟨x, by exact_mod_cast hx, by linarith, by linarith⟩

def radius (n : ℕ) : ℚ := (exists_radius n).choose

theorem radius_pos (n : ℕ) : (0 : ℝ) < radius n :=
  Rat.cast_pos.mpr (exists_radius n).choose_spec.1

theorem lt_area (n : ℕ) : (n : ℝ) < Real.pi * (radius n : ℝ) ^ 2 :=
  (exists_radius n).choose_spec.2.1

theorem area_lt (n : ℕ) : Real.pi * (radius n : ℝ) ^ 2 < n + 1 :=
  (exists_radius n).choose_spec.2.2

def point (n : ℕ) : Plane := EuclideanSpace.single 0 (radius n : ℝ)

theorem norm_point (n : ℕ) : ‖point n‖ = radius n := by
  rw [point, norm_axis, abs_of_pos (radius_pos n)]

theorem point_injective : Function.Injective point := by
  have hs : StrictMono fun n => (radius n : ℝ) := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    have h0 := lt_area (n + 1)
    push_cast at h0
    have h1 := (area_lt n).trans h0
    exact lt_of_pow_lt_pow_left₀ 2 (radius_pos _).le (lt_of_mul_lt_mul_left h1 Real.pi_pos.le)
  intro m n h
  refine hs.injective ?_
  have := congrArg norm h
  rwa [norm_point, norm_point] at this

def onLine : Set Plane := Set.range point

theorem lt_of_mem_disk {R : ℝ} {n : ℕ} (h : point n ∈ Metric.closedBall (0 : Plane) R) :
    n < ⌊Real.pi * R ^ 2⌋₊ + 1 := by
  rw [mem_closedBall_zero_iff, norm_point] at h
  have h1 := (lt_area n).trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (radius_pos n).le h 2) Real.pi_pos.le)
  exact Nat.lt_succ_of_le (Nat.le_floor h1.le)

theorem mem_disk {R : ℝ} (hR : 0 ≤ R) {n : ℕ} (h : n < ⌊Real.pi * R ^ 2⌋₊) :
    point n ∈ Metric.closedBall (0 : Plane) R := by
  rw [mem_closedBall_zero_iff, norm_point]
  have h1 : ((n + 1 : ℕ) : ℝ) ≤ Real.pi * R ^ 2 :=
    (Nat.le_floor_iff (by positivity)).mp h
  push_cast at h1
  have h2 := (area_lt n).trans_le h1
  exact (lt_of_pow_lt_pow_left₀ 2 hR (lt_of_mul_lt_mul_left h2 Real.pi_pos.le)).le

theorem finite_disk (R : ℝ) : (onLine ∩ Metric.closedBall (0 : Plane) R).Finite := by
  refine ((Set.finite_lt_nat (⌊Real.pi * R ^ 2⌋₊ + 1)).image point).subset ?_
  rintro _ ⟨⟨n, rfl⟩, hn⟩
  exact ⟨n, lt_of_mem_disk hn, rfl⟩

theorem count_bounds {R : ℝ} (hR : 0 ≤ R) :
    ⌊Real.pi * R ^ 2⌋₊ ≤ diskCount onLine R ∧ diskCount onLine R ≤ ⌊Real.pi * R ^ 2⌋₊ + 1 := by
  classical
  have hd : OAI.TriangularUniversal.diskPoints onLine R = (finite_disk R).toFinset := by
    unfold OAI.TriangularUniversal.diskPoints
    rw [dite_eq_left (finite_disk R)]
  unfold diskCount OAI.TriangularUniversal.diskCount
  rw [hd]
  constructor
  · calc ⌊Real.pi * R ^ 2⌋₊ = ((Finset.range ⌊Real.pi * R ^ 2⌋₊).image point).card := by
          rw [Finset.card_image_of_injective _ point_injective, Finset.card_range]
      _ ≤ _ := by
          refine Finset.card_le_card fun p hp => ?_
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
          exact (Set.Finite.mem_toFinset _).mpr ⟨⟨n, rfl⟩, mem_disk hR (Finset.mem_range.mp hn)⟩
  · calc _ ≤ ((Finset.range (⌊Real.pi * R ^ 2⌋₊ + 1)).image point).card := by
          refine Finset.card_le_card fun p hp => ?_
          obtain ⟨⟨n, rfl⟩, hn⟩ := (Set.Finite.mem_toFinset _).mp hp
          exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (lt_of_mem_disk hn), rfl⟩
      _ = _ := by rw [Finset.card_image_of_injective _ point_injective, Finset.card_range]

theorem densityOne_onLine : DensityOne onLine := by
  have hsq : Tendsto (fun R : ℝ => Real.pi * R ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num)).const_mul_atTop Real.pi_pos
  have hinv : Tendsto (fun R : ℝ => (Real.pi * R ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsq
  have hlo : Tendsto (fun R : ℝ => 1 - (Real.pi * R ^ 2)⁻¹) atTop (𝓝 1) := by
    simpa using hinv.const_sub 1
  have hhi : Tendsto (fun R : ℝ => 1 + (Real.pi * R ^ 2)⁻¹) atTop (𝓝 1) := by
    simpa using hinv.const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with R hR
    have hp : 0 < Real.pi * R ^ 2 := by positivity
    have h1 := (count_bounds hR.le).1
    have h2 := Nat.sub_one_lt_floor (Real.pi * R ^ 2)
    have h3 : (⌊Real.pi * R ^ 2⌋₊ : ℝ) ≤ diskCount onLine R := by exact_mod_cast h1
    rw [le_div_iff₀ hp, sub_mul, inv_mul_cancel₀ hp.ne']
    linarith
  · filter_upwards [eventually_gt_atTop 0] with R hR
    have hp : 0 < Real.pi * R ^ 2 := by positivity
    have h1 := (count_bounds hR.le).2
    have h2 := Nat.floor_le hp.le
    have h3 : (diskCount onLine R : ℝ) ≤ ⌊Real.pi * R ^ 2⌋₊ + 1 := by exact_mod_cast h1
    rw [div_le_iff₀ hp, add_mul, inv_mul_cancel₀ hp.ne']
    linarith

open Classical in
def spike (t : ℝ) : ℝ := if b * t = 1 then 1 else 0

theorem spike_onLine (m n : ℕ) : spike (‖point m - point n‖ ^ 2) = 0 := by
  have h1 : point m - point n = EuclideanSpace.single 0 ((radius m : ℝ) - radius n) := by
    ext i
    fin_cases i <;> simp [point]
  have h2 : ‖point m - point n‖ ^ 2 = (((radius m - radius n) ^ 2 : ℚ) : ℝ) := by
    rw [h1, norm_axis, sq_abs]
    push_cast
    ring
  rw [h2, spike, ite_eq_right (not_rational _)]

theorem energy_onLine : energy spike onLine = 0 := by
  have h : ∀ R, diskEnergy spike onLine R = 0 := by
    intro R
    have hmem : ∀ p ∈ diskPoints onLine R, ∃ n, point n = p := by
      intro p hp
      unfold diskPoints OAI.TriangularUniversal.diskPoints at hp
      split_ifs at hp with hf
      · exact ((Set.Finite.mem_toFinset _).mp hp).1
      · simp at hp
    unfold diskEnergy OAI.TriangularUniversal.diskEnergy
    rw [Finset.sum_eq_zero, mul_zero]
    intro p hp
    refine Finset.sum_eq_zero fun q hq => ?_
    obtain ⟨m, rfl⟩ := hmem p hp
    obtain ⟨n, rfl⟩ := hmem q (Finset.mem_of_mem_erase hq)
    rw [spike_onLine, ENNReal.ofReal_zero]
  unfold energy OAI.TriangularUniversal.energy
  rw [show OAI.TriangularUniversal.diskEnergy spike onLine = fun _ => 0 from funext h]
  simp

theorem triangular_lattice_universal_energy_minimum_needs_admissiblePotential :
    ¬ ∀ (g : ℝ → ℝ) (C : Set Plane), LocallyFinite C → DensityOne C →
      latticeEnergy g ≤ energy g C := by
  intro h
  have h1 := h spike onLine finite_disk densityOne_onLine
  rw [energy_onLine] at h1
  have hne : triangularPoint (1, 0) ≠ 0 := by
    intro h0
    have h2 := nearest_sq
    rw [h0, norm_zero] at h2
    norm_num at h2
  have h2 : (1 : ℝ≥0∞) ≤ latticeEnergy spike := by
    have h3 := le_tsum (fun a : {x : Plane // x ∈ A ∧ x ≠ 0} =>
      ENNReal.ofReal (spike (‖a.val‖ ^ 2))) ⟨triangularPoint (1, 0), ⟨(1, 0), rfl⟩, hne⟩
    simp only [spike, nearest_sq, ite_true, ENNReal.ofReal_one] at h3
    exact h3
  exact one_ne_zero (le_antisymm (h2.trans h1) zero_le_one)

assert_pure_kernel densityOne_onLine
assert_pure_kernel triangular_lattice_universal_energy_minimum_needs_densityOne
assert_pure_kernel triangular_lattice_universal_energy_minimum_needs_admissiblePotential

end

end PhysProof.Physics.CondensedMatter.TriangularLatticeControls

end
