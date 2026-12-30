import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PhysProof.Physics.Gravity.NonBoxSurfaceFactor

/-! Surface Factor for Prisms and Round Bodies — Quantum rules, all places alike, O(3) rotation symmetry, volume-zero invariance, fading sharing cover prisms, polytopes; cylinders and balls also assume convex monotonicity; flat space. -/

open Set Filter Function Topology Asymptotics MeasureTheory PhysProof.Gravity.CellEntropyBound
  PhysProof.Gravity.CellEntropyLimitedFrames PhysProof.Gravity.CellEntropyExamples
  PhysProof.Gravity.BoxEntropy PhysProof.Gravity.LargeBoxEntropy
  PhysProof.Gravity.OneSurfaceFactor PhysProof.Gravity.BoxEntropyExamples
  PhysProof.Gravity.BoxEntropyGrid PhysProof.Gravity.PositiveSurfaceFactor
  PhysProof.Gravity.SurfaceFactorExample PhysProof.Gravity.ZeroFactorExamples
  PhysProof.Gravity.NonBoxSurfaceFactor
open scoped ENNReal

noncomputable section

namespace PhysProof.Gravity.RoundBodySurfaceFactor

private def orthoFrameFunPos (w : Space) (ρ : ℝ) (y : Space) : Space :=
  WithLp.toLp 2
    ![(-w 1 / ρ) * y 0 + (-w 0 * w 2 / ρ) * y 1 + w 0 * y 2,
      (w 0 / ρ) * y 0 + (-w 1 * w 2 / ρ) * y 1 + w 1 * y 2,
      ρ * y 1 + w 2 * y 2]

private def orthoFrameInvPos (w : Space) (ρ : ℝ) (x : Space) : Space :=
  WithLp.toLp 2
    ![(-w 1 / ρ) * x 0 + (w 0 / ρ) * x 1,
      (-w 0 * w 2 / ρ) * x 0 + (-w 1 * w 2 / ρ) * x 1 + ρ * x 2,
      w 0 * x 0 + w 1 * x 1 + w 2 * x 2]

private theorem norm_sq_eq_sum_coords (x : Space) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private def orthoFrameOfUnitPos (w : Space) (hw : ‖w‖ = 1)
    (hρ : 0 < √(w 0 ^ 2 + w 1 ^ 2)) : Space ≃ₗᵢ[ℝ] Space where
  toFun := orthoFrameFunPos w √(w 0 ^ 2 + w 1 ^ 2)
  invFun := orthoFrameInvPos w √(w 0 ^ 2 + w 1 ^ 2)
  left_inv y := by
    set ρ := √(w 0 ^ 2 + w 1 ^ 2) with hρdef
    have hρne : ρ ≠ 0 := hρ.ne'
    have hρsq : ρ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := Real.sq_sqrt (by positivity)
    have hwn : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
      have h1 := norm_sq_eq_sum_coords w
      rw [hw, one_pow] at h1
      linarith
    ext j
    fin_cases j
    · simp only [orthoFrameFunPos, orthoFrameInvPos, Fin.zero_eta, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      field_simp [hρne]
      rw [hρsq]
      ring
    · simp only [orthoFrameFunPos, orthoFrameInvPos, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hρne]
      ring_nf
      rw [show ρ ^ 4 = (ρ ^ 2) ^ 2 by ring, show ρ ^ 3 = ρ ^ 2 * ρ by ring, hρsq]
      linear_combination (w 0 ^ 2 + w 1 ^ 2) * y 1 * hwn
    · simp only [orthoFrameFunPos, orthoFrameInvPos, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hρne]
      ring_nf
      rw [hρsq]
      linear_combination ρ * y 2 * hwn
  right_inv x := by
    set ρ := √(w 0 ^ 2 + w 1 ^ 2) with hρdef
    have hρne : ρ ≠ 0 := hρ.ne'
    have hρsq : ρ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := Real.sq_sqrt (by positivity)
    have hwn : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
      have h1 := norm_sq_eq_sum_coords w
      rw [hw, one_pow] at h1
      linarith
    ext j
    fin_cases j
    · simp only [orthoFrameFunPos, orthoFrameInvPos, Fin.zero_eta, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hρne]
      ring_nf
      rw [hρsq]
      linear_combination (w 0 ^ 2 * x 0 + w 0 * w 1 * x 1) * hwn
    · simp only [orthoFrameFunPos, orthoFrameInvPos, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hρne]
      ring_nf
      rw [hρsq]
      linear_combination (w 0 * w 1 * x 0 + w 1 ^ 2 * x 1) * hwn
    · simp only [orthoFrameFunPos, orthoFrameInvPos, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hρne]
      ring_nf
      rw [hρsq]
      linear_combination x 2 * hwn
  map_add' x y := by
    ext j
    fin_cases j <;> simp [orthoFrameFunPos] <;> ring
  map_smul' r x := by
    ext j
    fin_cases j <;> simp [orthoFrameFunPos] <;> ring
  norm_map' y := by
    set ρ := √(w 0 ^ 2 + w 1 ^ 2) with hρdef
    have hρne : ρ ≠ 0 := hρ.ne'
    have hρsq : ρ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := Real.sq_sqrt (by positivity)
    have hwn : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
      have h1 := norm_sq_eq_sum_coords w
      rw [hw, one_pow] at h1
      linarith
    change ‖orthoFrameFunPos w ρ y‖ = ‖y‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_eq_sum_coords, norm_sq_eq_sum_coords]
    simp only [orthoFrameFunPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hρne]
    ring_nf
    rw [show ρ ^ 4 = (ρ ^ 2) ^ 2 by ring, show ρ ^ 3 = ρ ^ 2 * ρ by ring, hρsq]
    linear_combination (w 0 ^ 2 + w 1 ^ 2) * (y 1 ^ 2 + y 2 ^ 2) * hwn

private def orthoFrameOfUnitAxis (w : Space) (hw : ‖w‖ = 1)
    (hρ : ¬ 0 < √(w 0 ^ 2 + w 1 ^ 2)) : Space ≃ₗᵢ[ℝ] Space where
  toFun y := WithLp.toLp 2 ![y 0, y 1, w 2 * y 2]
  invFun x := WithLp.toLp 2 ![x 0, x 1, w 2 * x 2]
  left_inv y := by
    have h01 : w 0 ^ 2 + w 1 ^ 2 = 0 := by
      have hle : √(w 0 ^ 2 + w 1 ^ 2) ≤ 0 := not_lt.mp hρ
      have h0 : √(w 0 ^ 2 + w 1 ^ 2) = 0 := le_antisymm hle (Real.sqrt_nonneg _)
      exact (Real.sqrt_eq_zero (by positivity)).mp h0
    have hw2 : w 2 ^ 2 = 1 := by
      have h1 := norm_sq_eq_sum_coords w
      rw [hw, one_pow] at h1
      linarith
    ext j
    fin_cases j
    · simp
    · simp
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      linear_combination y 2 * hw2
  right_inv x := by
    have h01 : w 0 ^ 2 + w 1 ^ 2 = 0 := by
      have hle : √(w 0 ^ 2 + w 1 ^ 2) ≤ 0 := not_lt.mp hρ
      have h0 : √(w 0 ^ 2 + w 1 ^ 2) = 0 := le_antisymm hle (Real.sqrt_nonneg _)
      exact (Real.sqrt_eq_zero (by positivity)).mp h0
    have hw2 : w 2 ^ 2 = 1 := by
      have h1 := norm_sq_eq_sum_coords w
      rw [hw, one_pow] at h1
      linarith
    ext j
    fin_cases j
    · simp
    · simp
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      linear_combination x 2 * hw2
  map_add' x y := by
    ext j
    fin_cases j <;> simp [mul_add]
  map_smul' r x := by
    ext j
    fin_cases j <;> simp [mul_left_comm]
  norm_map' y := by
    have h01 : w 0 ^ 2 + w 1 ^ 2 = 0 := by
      have hle : √(w 0 ^ 2 + w 1 ^ 2) ≤ 0 := not_lt.mp hρ
      have h0 : √(w 0 ^ 2 + w 1 ^ 2) = 0 := le_antisymm hle (Real.sqrt_nonneg _)
      exact (Real.sqrt_eq_zero (by positivity)).mp h0
    have hw2 : w 2 ^ 2 = 1 := by
      have h1 := norm_sq_eq_sum_coords w
      rw [hw, one_pow] at h1
      linarith
    change ‖(WithLp.toLp 2 ![y 0, y 1, w 2 * y 2] : Space)‖ = ‖y‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_eq_sum_coords, norm_sq_eq_sum_coords]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination y 2 ^ 2 * hw2

def orthoFrame (w : Space) : Space ≃ₗᵢ[ℝ] Space :=
  open Classical in
  if hw : ‖w‖ = 1 then
    if hρ : 0 < √(w 0 ^ 2 + w 1 ^ 2) then
      orthoFrameOfUnitPos w hw hρ
    else
      orthoFrameOfUnitAxis w hw hρ
  else
    LinearIsometryEquiv.refl ℝ Space

def polySet {m : ℕ} (u : Fin m → Space) (c : Fin m → ℝ) : Set Space :=
  {x | ∀ i : Fin m, inner ℝ x (u i) < c i}

def facet2D {m : ℕ} (u : Fin m → Space) (c : Fin m → ℝ) (i : Fin m)
    (R : Space ≃ₗᵢ[ℝ] Space) : Set (Fin 2 → ℝ) :=
  {y | ∀ j : Fin m, j ≠ i → inner ℝ (R (WithLp.toLp 2 ![y 0, y 1, c i])) (u j) < c j}

def polyWallArea {m : ℕ} (u : Fin m → Space) (c : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, volume.real (facet2D u c i (orthoFrame (u i)))

def regPrism (n : ℕ) (R h : ℝ) : Set Space :=
  {x | (∀ k : Fin n, Real.cos (2 * Real.pi * k / n) * x 0 +
      Real.sin (2 * Real.pi * k / n) * x 1 < R * Real.cos (Real.pi / n)) ∧
    0 ≤ x 2 ∧ x 2 < h}

def regPrismWallArea (n : ℕ) (R h : ℝ) : ℝ :=
  n * R ^ 2 * Real.sin (2 * Real.pi / n) + 2 * n * R * Real.sin (Real.pi / n) * h

def cyl (R h : ℝ) : Set Space :=
  {x | x 0 ^ 2 + x 1 ^ 2 < R ^ 2 ∧ 0 ≤ x 2 ∧ x 2 < h}

def cylWallArea (R h : ℝ) : ℝ :=
  2 * Real.pi * R ^ 2 + 2 * Real.pi * R * h

def ballWallArea (R : ℝ) : ℝ :=
  4 * Real.pi * R ^ 2

def ConvexMonotone (s : Set Space → ℝ) : Prop :=
  ∀ A B : Set Space, Convex ℝ A → Convex ℝ B → MeasurableSet A → Bornology.IsBounded A →
    MeasurableSet B → Bornology.IsBounded B → A ⊆ B → s A ≤ s B

theorem regPrismWallArea_smul (t : ℝ) (n : ℕ) (R h : ℝ) :
    regPrismWallArea n (t * R) (t * h) = t ^ 2 * regPrismWallArea n R h := by
  rw [regPrismWallArea, regPrismWallArea]
  ring

theorem cylWallArea_smul (t R h : ℝ) :
    cylWallArea (t * R) (t * h) = t ^ 2 * cylWallArea R h := by
  rw [cylWallArea, cylWallArea]
  ring

theorem ballWallArea_smul (t R : ℝ) :
    ballWallArea (t * R) = t ^ 2 * ballWallArea R := by
  rw [ballWallArea, ballWallArea]
  ring

theorem regPrismWallArea_tendsto_cylWallArea (R h : ℝ) :
    Tendsto (fun n : ℕ => regPrismWallArea n R h) atTop (𝓝 (cylWallArea R h)) := by
  sorry

theorem cylWallArea_lt_axisStaircase {R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    cylWallArea R h < 2 * Real.pi * R ^ 2 + 8 * R * h := by
  rw [cylWallArea]
  have hpi : Real.pi < 4 := lt_of_le_of_ne Real.pi_le_four fun heq => by
    have h2 := Real.cos_two_neg
    rw [show (2 : ℝ) = Real.pi / 2 by linarith, Real.cos_pi_div_two] at h2
    exact lt_irrefl 0 h2
  have hRh : 0 < R * h := mul_pos hR hh
  nlinarith

theorem ballWallArea_lt_axisStaircase {R : ℝ} (hR : 0 < R) :
    ballWallArea R < 6 * Real.pi * R ^ 2 := by
  rw [ballWallArea]
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  nlinarith [Real.pi_pos]

theorem polytope_has_surface_factor_of_factor {s : Set Space → ℝ} {ε σ : ℝ} {η : ℝ → ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hnull : NullInsensitive s)
    (hε : 0 < ε) (hshare : ShareFadesAcross s ε η) (hη : Tendsto η atTop (𝓝 0))
    (hblk : HasBlockSurfaceFactor s σ) {m : ℕ} {u : Fin m → Space} {c : Fin m → ℝ}
    (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u)
    (hbdd : Bornology.IsBounded (polySet u c)) :
    Tendsto (perSquare s (polySet u c)) atTop (𝓝 (σ * polyWallArea u c)) := by
  sorry

theorem regPrism_has_surface_factor_of_factor {s : Set Space → ℝ} {ε σ : ℝ} {η : ℝ → ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hnull : NullInsensitive s)
    (hε : 0 < ε) (hshare : ShareFadesAcross s ε η) (hη : Tendsto η atTop (𝓝 0))
    (hblk : HasBlockSurfaceFactor s σ) {n : ℕ} (hn : 3 ≤ n) {R h : ℝ} (hR : 0 < R)
    (hh : 0 < h) (Q : Space ≃ₗᵢ[ℝ] Space) (v : Space) :
    Tendsto (perSquare s ((· + v) '' (Q '' regPrism n R h))) atTop
      (𝓝 (σ * regPrismWallArea n R h)) := by
  sorry

theorem entropy_has_regPrism_and_polytope_factor {S : Set (Fin 4 → ℝ) → ℝ≥0∞} {ε : ℝ}
    {S₀ : ℝ≥0∞} {η : ℝ → ℝ} (hε : 0 < ε) (hS₀ : S₀ ≠ ⊤)
    (hcell : ∀ Γ, IsCellEntropyUpTo S ε S₀ Γ) (hreg : IsRegionEntropy (atRest S))
    (hrot : RotationInvariant (atRest S)) (hnull : NullInsensitive (atRest S))
    (hshare : ShareFadesAcross (atRest S) ε η) (hη : Tendsto η atTop (𝓝 0)) :
    ∃ σ, 0 ≤ σ ∧ HasBlockSurfaceFactor (atRest S) σ ∧
      (0 < σ ↔ ∃ X ∈ blocks, 0 < atRest S X) ∧
      (∀ {m : ℕ} {u : Fin m → Space} {c : Fin m → ℝ}, (∀ i, ‖u i‖ = 1) →
        Function.Injective u → Bornology.IsBounded (polySet u c) →
        Tendsto (perSquare (atRest S) (polySet u c)) atTop (𝓝 (σ * polyWallArea u c))) ∧
      ∀ {n : ℕ}, 3 ≤ n → ∀ {R h : ℝ}, 0 < R → 0 < h →
        ∀ (Q : Space ≃ₗᵢ[ℝ] Space) (v : Space),
          Tendsto (perSquare (atRest S) ((· + v) '' (Q '' regPrism n R h))) atTop
            (𝓝 (σ * regPrismWallArea n R h)) := by
  sorry

theorem cyl_has_surface_factor_of_factor {s : Set Space → ℝ} {ε σ : ℝ} {η : ℝ → ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hnull : NullInsensitive s)
    (hε : 0 < ε) (hshare : ShareFadesAcross s ε η) (hη : Tendsto η atTop (𝓝 0))
    (hblk : HasBlockSurfaceFactor s σ) (hmono : ConvexMonotone s)
    {R h : ℝ} (hR : 0 < R) (hh : 0 < h) (Q : Space ≃ₗᵢ[ℝ] Space) (v : Space) :
    Tendsto (perSquare s ((· + v) '' (Q '' cyl R h))) atTop (𝓝 (σ * cylWallArea R h)) := by
  sorry

theorem ball_has_surface_factor_of_factor {s : Set Space → ℝ} {ε σ : ℝ} {η : ℝ → ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hnull : NullInsensitive s)
    (hε : 0 < ε) (hshare : ShareFadesAcross s ε η) (hη : Tendsto η atTop (𝓝 0))
    (hblk : HasBlockSurfaceFactor s σ) (hmono : ConvexMonotone s)
    {R : ℝ} (hR : 0 < R) (v : Space) :
    Tendsto (perSquare s (Metric.ball v R)) atTop (𝓝 (σ * ballWallArea R)) := by
  sorry

theorem entropy_has_roundBody_factor {S : Set (Fin 4 → ℝ) → ℝ≥0∞} {ε : ℝ}
    {S₀ : ℝ≥0∞} {η : ℝ → ℝ} (hε : 0 < ε) (hS₀ : S₀ ≠ ⊤)
    (hcell : ∀ Γ, IsCellEntropyUpTo S ε S₀ Γ) (hreg : IsRegionEntropy (atRest S))
    (hrot : RotationInvariant (atRest S)) (hnull : NullInsensitive (atRest S))
    (hshare : ShareFadesAcross (atRest S) ε η) (hη : Tendsto η atTop (𝓝 0))
    (hmono : ConvexMonotone (atRest S)) :
    ∃ σ, 0 ≤ σ ∧ HasBlockSurfaceFactor (atRest S) σ ∧
      (0 < σ ↔ ∃ X ∈ blocks, 0 < atRest S X) ∧
      (∀ {R h : ℝ}, 0 < R → 0 < h → ∀ (Q : Space ≃ₗᵢ[ℝ] Space) (v : Space),
        Tendsto (perSquare (atRest S) ((· + v) '' (Q '' cyl R h))) atTop
          (𝓝 (σ * cylWallArea R h))) ∧
      ∀ {R : ℝ}, 0 < R → ∀ (v : Space),
        Tendsto (perSquare (atRest S) (Metric.ball v R)) atTop (𝓝 (σ * ballWallArea R)) := by
  sorry

theorem isotropic_witness_meets_all_convex {ε : ℝ} (hε : 0 < ε) :
    ∃ S₀ : ℝ≥0∞, S₀ ≠ ⊤ ∧
      (∀ Γ, IsCellEntropyUpTo (repairedIso ε) ε S₀ Γ) ∧
      IsRegionEntropy (atRest (repairedIso ε)) ∧
      RotationInvariant (atRest (repairedIso ε)) ∧
      NullInsensitive (atRest (repairedIso ε)) ∧
      ShareFadesAcross (atRest (repairedIso ε)) ε 0 ∧
      ConvexMonotone (atRest (repairedIso ε)) ∧
      ∃ X ∈ blocks, 0 < atRest (repairedIso ε) X := by
  sorry

theorem axis_rules_fail_on_round_bodies {ε R h : ℝ} (hε : 0 < ε) (hR : 0 < R) (hh : 0 < h) :
    ∃ S₀ : ℝ≥0∞, S₀ ≠ ⊤ ∧
      (∀ Γ, IsCellEntropyUpTo (repairedAxisRegion ε) ε S₀ Γ) ∧
      IsRegionEntropy (atRest (repairedAxisRegion ε)) ∧
      NullInsensitive (atRest (repairedAxisRegion ε)) ∧
      ShareFadesAcross (atRest (repairedAxisRegion ε)) ε 0 ∧
      SameInAllDirections (atRest (repairedAxisRegion ε)) ∧
      ConvexMonotone (atRest (repairedAxisRegion ε)) ∧
      HasBlockSurfaceFactor (atRest (repairedAxisRegion ε)) ε ∧
      ¬ RotationInvariant (atRest (repairedAxisRegion ε)) ∧
      Tendsto (perSquare (atRest (repairedAxisRegion ε)) (cyl R h)) atTop
        (𝓝 ((2 * Real.pi * R ^ 2 + 8 * R * h) * ε)) ∧
      ε * cylWallArea R h < (2 * Real.pi * R ^ 2 + 8 * R * h) * ε ∧
      Tendsto (perSquare (atRest (repairedAxisRegion ε)) (Metric.ball (0 : Space) R)) atTop
        (𝓝 (6 * Real.pi * R ^ 2 * ε)) ∧
      ε * ballWallArea R < 6 * Real.pi * R ^ 2 * ε := by
  sorry

assert_pure_kernel regPrismWallArea_smul
assert_pure_kernel cylWallArea_smul
assert_pure_kernel ballWallArea_smul
assert_pure_kernel cylWallArea_lt_axisStaircase
assert_pure_kernel ballWallArea_lt_axisStaircase

end PhysProof.Gravity.RoundBodySurfaceFactor
