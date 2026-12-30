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
  have hmul : ∀ c : ℝ, Tendsto (fun n : ℕ => (n : ℝ) * Real.sin (c / n)) atTop (𝓝 c) := by
    intro c
    by_cases hc : c = 0
    · subst hc; simp
    · have hd : Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
        have h1 := (Real.hasDerivAt_sin 0).tendsto_slope_zero
        simpa [slope_def_field, div_eq_inv_mul] using h1
      have hdiv : Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, ?_⟩
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact div_ne_zero hc hn0
      have h2 : Tendsto (fun n : ℕ => c * (Real.sin (c / n) / (c / n))) atTop (𝓝 (c * 1)) :=
        (hd.comp hdiv).const_mul c
      rw [mul_one] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hc, hn0]
  have h1 := (hmul (2 * Real.pi)).mul_const (R ^ 2)
  have h2 := ((hmul Real.pi).const_mul 2).mul_const (R * h)
  have h3 := h1.add h2
  refine h3.congr' (Eventually.of_forall fun n => ?_) |>.trans_eq ?_
  · rw [regPrismWallArea]; ring
  · rw [cylWallArea]; ring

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

private theorem orthoFrame_apply_two {w : Space} (hw : ‖w‖ = 1) :
    orthoFrame w (EuclideanSpace.single 2 1) = w := by
  classical
  simp only [orthoFrame, hw, ↓reduceDIte]
  split_ifs with hρ
  · ext j
    change orthoFrameFunPos w √(w 0 ^ 2 + w 1 ^ 2) (EuclideanSpace.single 2 1) j = w j
    fin_cases j <;> simp [orthoFrameFunPos]
  · have h01 : w 0 ^ 2 + w 1 ^ 2 = 0 := by
      have hle : √(w 0 ^ 2 + w 1 ^ 2) ≤ 0 := not_lt.mp hρ
      exact (Real.sqrt_eq_zero (by positivity)).mp (le_antisymm hle (Real.sqrt_nonneg _))
    have hw0 : w 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 1)])
    have hw1 : w 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 0)])
    ext j
    change (WithLp.toLp 2 ![((EuclideanSpace.single 2 (1 : ℝ) : Space) 0),
      ((EuclideanSpace.single 2 (1 : ℝ) : Space) 1),
      w 2 * ((EuclideanSpace.single 2 (1 : ℝ) : Space) 2)] : Space) j = w j
    fin_cases j <;> simp [hw0, hw1]

private theorem isBounded_shift' (a : Space) {X : Set Space} (hX : Bornology.IsBounded X) :
    Bornology.IsBounded ((· + a) '' X) := by
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hX
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨M + ‖a‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 := hM hx
  rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
  linarith [norm_add_le x a]

private theorem isBounded_image_iso' (R : Space ≃ₗᵢ[ℝ] Space) {X : Set Space}
    (hX : Bornology.IsBounded X) : Bornology.IsBounded (R '' X) := by
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hX
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 := hM hx
  rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
  rwa [R.norm_map]

private theorem isBounded_grown' (t : ℝ) {X : Set Space} (hX : Bornology.IsBounded X) :
    Bornology.IsBounded (grown t X) := by
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hX
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨|t| * M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 := hM hx
  rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg t)

private theorem measurableSet_shift' (a : Space) {X : Set Space} (hX : MeasurableSet X) :
    MeasurableSet ((· + a) '' X) := by
  rw [image_add_right]
  exact measurable_add_const (-a) hX

private theorem measurableSet_image_iso' (R : Space ≃ₗᵢ[ℝ] Space) {X : Set Space}
    (hX : MeasurableSet X) : MeasurableSet (R '' X) := by
  rw [R.image_eq_preimage_symm]
  exact R.symm.continuous.measurable hX

private theorem measurableSet_grown' {t : ℝ} (ht : 0 < t) {X : Set Space} (hX : MeasurableSet X) :
    MeasurableSet (grown t X) := by
  have heq : grown t X = (fun x : Space => t⁻¹ • x) ⁻¹' X := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa [inv_smul_smul₀ ht.ne'] using hy
    · intro hx; exact ⟨t⁻¹ • x, hx, smul_inv_smul₀ ht.ne' x⟩
  rw [heq]
  exact (continuous_const_smul t⁻¹).measurable hX

private theorem grown_image_iso' (t : ℝ) (R : Space ≃ₗᵢ[ℝ] Space) (X : Set Space) :
    grown t (R '' X) = R '' grown t X := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨t • y, ⟨y, hy, rfl⟩, R.map_smul t y⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨R y, ⟨y, hy, rfl⟩, (R.map_smul t y).symm⟩

private theorem volume_real_iso' (R : Space ≃ₗᵢ[ℝ] Space) (X : Set Space) :
    volume.real (R '' X) = volume.real X := by
  rw [Measure.real, Measure.real, R.image_eq_preimage_symm]
  congr 1
  exact R.symm.measurePreserving.measure_preimage_equiv (f := R.symm.toMeasurableEquiv) _

private theorem cutPairs_image_iso' (R : Space ≃ₗᵢ[ℝ] Space) (v : Space) (X : Set Space) :
    cutPairs v (R '' X) = cutPairs (R.symm v) X := by
  have h1 : (· + v) '' (R '' X) = R '' ((· + R.symm v) '' X) := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y + R.symm v, ⟨y, hy, rfl⟩, by rw [R.map_add, R.apply_symm_apply]⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨R y, ⟨y, hy, rfl⟩, by rw [R.map_add, R.apply_symm_apply]⟩
  rw [cutPairs, h1, ← image_symmDiff R.injective, volume_real_iso', cutPairs]

private theorem vol_ne_top {X : Set Space} (hX : Bornology.IsBounded X) : volume X ≠ ⊤ :=
  hX.measure_lt_top.ne

private theorem convex_image_iso (R : Space ≃ₗᵢ[ℝ] Space) {X : Set Space} (hX : Convex ℝ X) :
    Convex ℝ (R '' X) :=
  hX.linear_image R.toLinearMap

private theorem cutPairs_eq_two_mul_sdiff' {a : Space} {X : Set Space}
    (mX : MeasurableSet X) (bX : Bornology.IsBounded X) :
    cutPairs a X = 2 * volume.real (X \ ((· + a) '' X)) := by
  have mX' := measurableSet_shift' a mX
  have fX := vol_ne_top bX
  have fX' := vol_ne_top (isBounded_shift' a bX)
  have h1 := measureReal_inter_add_sdiff (μ := volume) (s := X) mX' fX
  have h2 := measureReal_inter_add_sdiff (μ := volume) (s := (· + a) '' X) mX fX'
  rw [inter_comm ((· + a) '' X) X, volume_real_shift] at h2
  rw [cutPairs, measureReal_symmDiff_eq mX mX' fX fX']
  linarith

private def spaceToProd2 : Space ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)

private theorem spaceToProd2_measurePreserving :
    MeasurePreserving spaceToProd2 volume (volume.prod volume) :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).comp
    (PiLp.volume_preserving_ofLp (Fin 3))

private theorem spaceToProd2_symm_apply (z : ℝ) (y : Fin 2 → ℝ) :
    spaceToProd2.symm (z, y) = WithLp.toLp 2 ![y 0, y 1, z] := by
  ext j
  fin_cases j <;> rfl

private theorem volume_sdiff_shift_oneDim {I : Set ℝ} {c : ℝ} (hc : 0 < c)
    (hI : Convex ℝ I) (hbI : Bornology.IsBounded I) :
    volume (I \ ((· + c) '' I)) = min (volume I) (ENNReal.ofReal c) := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hbddB : BddBelow I := hbI.bddBelow
    have hbddA : BddAbove I := hbI.bddAbove
    set a := sInf I with ha
    set b := sSup I with hb
    have hab : a ≤ b := by
      obtain ⟨x, hx⟩ := hne
      exact (csInf_le hbddB hx).trans (le_csSup hbddA hx)
    have hsub1 : Ioo a b ⊆ I := fun x hx => by
      obtain ⟨u, hu, hua⟩ := exists_lt_of_csInf_lt hne hx.1
      obtain ⟨v, hv, hvb⟩ := exists_lt_of_lt_csSup hne hx.2
      exact hI.ordConnected.out hu hv ⟨hua.le, hvb.le⟩
    have hsub2 : I ⊆ Icc a b := fun x hx => ⟨csInf_le hbddB hx, le_csSup hbddA hx⟩
    have hvolI : volume I = ENNReal.ofReal (b - a) := by
      refine le_antisymm ?_ ?_
      · exact (measure_mono hsub2).trans_eq Real.volume_Icc
      · exact (Real.volume_Ioo (a := a) (b := b)).symm.trans_le (measure_mono hsub1)
    have hsh1 : Ioo (a + c) (b + c) ⊆ (· + c) '' I := fun x hx =>
      ⟨x - c, hsub1 ⟨by linarith [hx.1], by linarith [hx.2]⟩, sub_add_cancel x c⟩
    have hsh2 : (· + c) '' I ⊆ Icc (a + c) (b + c) := by
      rintro _ ⟨x, hx, rfl⟩
      have h1 := hsub2 hx
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have hlo : Ioo a (min b (a + c)) ⊆ I \ ((· + c) '' I) := fun x hx => by
      refine ⟨hsub1 ⟨hx.1, lt_of_lt_of_le hx.2 (min_le_left _ _)⟩, fun hx' => ?_⟩
      have h1 := hsh2 hx'
      linarith [lt_of_lt_of_le hx.2 (min_le_right _ _), h1.1]
    have hhi : I \ ((· + c) '' I) ⊆ Icc a (min b (a + c)) := fun x hx => by
      have h1 := hsub2 hx.1
      refine ⟨h1.1, le_min h1.2 ?_⟩
      by_contra! hgt
      rcases lt_or_ge x (b + c) with hlt | hge
      · exact hx.2 (hsh1 ⟨hgt, hlt⟩)
      · linarith [h1.2, hc]
    have hvolS : volume (I \ ((· + c) '' I)) = ENNReal.ofReal (min b (a + c) - a) := by
      refine le_antisymm ?_ ?_
      · exact (measure_mono hhi).trans_eq Real.volume_Icc
      · exact (Real.volume_Ioo (a := a) (b := min b (a + c))).symm.trans_le (measure_mono hlo)
    rw [hvolS, hvolI, show min b (a + c) - a = min (b - a) c by
      rcases le_total b (a + c) with h | h
      · rw [min_eq_left h, min_eq_left (by linarith)]
      · rw [min_eq_right h, min_eq_right (by linarith)]; ring,
      Monotone.map_min (fun _ _ h => ENNReal.ofReal_le_ofReal h)]

private theorem cutPairs_single2_eq_lintegral {c : ℝ} (hc : 0 < c) {X : Set Space}
    (hX : Convex ℝ X) (mX : MeasurableSet X) (bX : Bornology.IsBounded X) :
    cutPairs (EuclideanSpace.single 2 c) X =
      2 * (∫⁻ y : Fin 2 → ℝ,
        min (volume {z : ℝ | WithLp.toLp 2 ![y 0, y 1, z] ∈ X}) (ENNReal.ofReal c)).toReal := by
  rw [cutPairs_eq_two_mul_sdiff' mX bX, Measure.real]
  congr 2
  set E : Set Space := X \ ((· + (EuclideanSpace.single 2 c : Space)) '' X) with hEdef
  have mE : MeasurableSet E := mX.diff (measurableSet_shift' _ mX)
  have hmp := spaceToProd2_measurePreserving
  have hvolE : volume E = (volume.prod volume) (spaceToProd2 '' E) := by
    rw [← hmp.measure_preimage (spaceToProd2.measurableSet_image.mpr mE).nullMeasurableSet,
      Set.preimage_image_eq _ spaceToProd2.injective]
  rw [hvolE, Measure.prod_apply_symm (spaceToProd2.measurableSet_image.mpr mE)]
  refine lintegral_congr fun y => ?_
  let I : Set ℝ := {z : ℝ | WithLp.toLp 2 ![y 0, y 1, z] ∈ X}
  have hsec : (fun z => (z, y)) ⁻¹' (spaceToProd2 '' E) = I \ ((· + c) '' I) := by
    ext z
    simp only [mem_preimage, mem_image, hEdef, Set.mem_sdiff, I, mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨hx, hx'⟩, hxy⟩
      have hxe : x = WithLp.toLp 2 ![y 0, y 1, z] := by
        have h1 := congrArg spaceToProd2.symm hxy
        simpa [spaceToProd2_symm_apply] using h1
      rw [hxe] at hx hx'
      refine ⟨hx, ?_⟩
      rintro ⟨w, hw, rfl⟩
      refine hx' ⟨WithLp.toLp 2 ![y 0, y 1, w], hw, ?_⟩
      ext j
      fin_cases j <;> simp
    · rintro ⟨hz, hz'⟩
      refine ⟨WithLp.toLp 2 ![y 0, y 1, z], ⟨hz, ?_⟩, ?_⟩
      · rintro ⟨w, hw, hwx⟩
        have h0 := congrFun (congrArg WithLp.ofLp hwx) 0
        have h1 := congrFun (congrArg WithLp.ofLp hwx) 1
        have h2 := congrFun (congrArg WithLp.ofLp hwx) 2
        simp only [PiLp.add_apply, PiLp.single_apply, show (0 : Fin 3) ≠ 2 by decide,
          show (1 : Fin 3) ≠ 2 by decide, ite_false, ite_true, add_zero, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
        refine hz' ⟨w 2, ?_, h2⟩
        have hweq : WithLp.toLp 2 ![y 0, y 1, w 2] = w := by
          ext j
          fin_cases j <;> simp [h0, h1]
        rwa [hweq]
      · rw [← spaceToProd2_symm_apply, MeasurableEquiv.apply_symm_apply]
  have hIconv : Convex ℝ I := fun z₁ hz₁ z₂ hz₂ a b ha hb hab => by
    have h1 := hX hz₁ hz₂ ha hb hab
    have heq : a • WithLp.toLp 2 ![y 0, y 1, z₁] + b • WithLp.toLp 2 ![y 0, y 1, z₂] =
        WithLp.toLp 2 ![y 0, y 1, a * z₁ + b * z₂] := by
      ext j
      fin_cases j
      · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero]
        linear_combination y 0 * hab
      · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_one, Matrix.cons_val_zero]
        linear_combination y 1 * hab
      · simp only [Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val]
    simpa [I, heq] using h1
  have hIbdd : Bornology.IsBounded I := by
    obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp bX
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨M, fun z hz => ?_⟩
    have h1 := hM hz
    rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
    have h2 : |z| ≤ ‖(WithLp.toLp 2 ![y 0, y 1, z] : Space)‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 ![y 0, y 1, z] : Space) 2
    simpa [Real.norm_eq_abs] using h2.trans h1
  rw [hsec, volume_sdiff_shift_oneDim hc hIconv hIbdd]

private theorem cutPairs_convexMonotone (v : Space) : ConvexMonotone (cutPairs v) := by
  intro A B hA hB mA bA mB bB hAB
  by_cases hv : v = 0
  · subst hv
    simp [cutPairs]
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let w : Space := ‖v‖⁻¹ • v
    have hw : ‖w‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv.ne']
    let R := orthoFrame w
    have hRv : R.symm v = EuclideanSpace.single 2 ‖v‖ := by
      apply R.injective
      rw [R.apply_symm_apply, show (EuclideanSpace.single 2 ‖v‖ : Space) =
          ‖v‖ • EuclideanSpace.single 2 1 by ext j; fin_cases j <;> simp,
        R.map_smul, orthoFrame_apply_two hw, smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]
    have hEq (X : Set Space) :
        cutPairs v X = cutPairs (EuclideanSpace.single 2 ‖v‖) (R.symm '' X) := by
      rw [← hRv, ← cutPairs_image_iso' R, show R '' (R.symm '' X) = X by
        ext x; simp [R.apply_symm_apply]]
    rw [hEq A, hEq B,
      cutPairs_single2_eq_lintegral hnv (convex_image_iso R.symm hA)
        (measurableSet_image_iso' R.symm mA) (isBounded_image_iso' R.symm bA),
      cutPairs_single2_eq_lintegral hnv (convex_image_iso R.symm hB)
        (measurableSet_image_iso' R.symm mB) (isBounded_image_iso' R.symm bB)]
    refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ?_ (lintegral_mono fun y => ?_))
      zero_le_two
    · have hfin : (∫⁻ y : Fin 2 → ℝ,
          min (volume {z : ℝ | WithLp.toLp 2 ![y 0, y 1, z] ∈ R.symm '' B})
            (ENNReal.ofReal ‖v‖)) ≤ volume (R.symm '' B) := by
        have h1 : volume (R.symm '' B) =
            ∫⁻ y : Fin 2 → ℝ, volume {z : ℝ | WithLp.toLp 2 ![y 0, y 1, z] ∈ R.symm '' B} := by
          have mB' := measurableSet_image_iso' R.symm mB
          have hvolB : volume (R.symm '' B) =
              (volume.prod volume) (spaceToProd2 '' (R.symm '' B)) := by
            rw [← spaceToProd2_measurePreserving.measure_preimage
                (spaceToProd2.measurableSet_image.mpr mB').nullMeasurableSet,
              Set.preimage_image_eq _ spaceToProd2.injective]
          rw [hvolB, Measure.prod_apply_symm (spaceToProd2.measurableSet_image.mpr mB')]
          refine lintegral_congr fun y => congrArg volume ?_
          ext z
          simp only [mem_preimage, mem_image, mem_ofPred_eq]
          constructor
          · rintro ⟨x, hx, hxy⟩
            have hxe : x = WithLp.toLp 2 ![y 0, y 1, z] := by
              have h2 := congrArg spaceToProd2.symm hxy
              simpa [spaceToProd2_symm_apply] using h2
            rwa [← hxe]
          · intro hz
            exact ⟨WithLp.toLp 2 ![y 0, y 1, z], hz, by
              rw [← spaceToProd2_symm_apply, MeasurableEquiv.apply_symm_apply]⟩
        rw [h1]
        exact lintegral_mono fun y => min_le_left _ _
      exact ne_top_of_le_ne_top (vol_ne_top (isBounded_image_iso' R.symm bB)) hfin
    · exact min_le_min_right _ (measure_mono fun z hz => image_mono hAB hz)

private theorem integrableOn_cutPairs' (ε : ℝ) {X : Set Space}
    (mX : MeasurableSet X) (bX : Bornology.IsBounded X) :
    IntegrableOn (fun v => cutPairs v X) (Metric.closedBall (0 : Space) ε) volume := by
  let E : Set (Space × Space) :=
    ((Prod.snd ⁻¹' X) \ ((fun p : Space × Space => p.2 - p.1) ⁻¹' X)) ∪
    (((fun p : Space × Space => p.2 - p.1) ⁻¹' X) \ (Prod.snd ⁻¹' X))
  have mE : MeasurableSet E := by
    have m1 : MeasurableSet (Prod.snd ⁻¹' X : Set (Space × Space)) := continuous_snd.measurable mX
    have m2 : MeasurableSet ((fun p : Space × Space => p.2 - p.1) ⁻¹' X) :=
      (continuous_snd.sub continuous_fst).measurable mX
    exact (m1.diff m2).union (m2.diff m1)
  have hsec (v : Space) : Prod.mk v ⁻¹' E = symmDiff X ((· + v) '' X) := by
    ext x
    simp only [E, mem_preimage, mem_union, Set.mem_sdiff, mem_symmDiff, image_add_right]
    rfl
  have hm : Measurable (fun v : Space => cutPairs v X) := by
    have h1 : (fun v : Space => cutPairs v X) = fun v => (volume (Prod.mk v ⁻¹' E)).toReal := by
      funext v; rw [cutPairs, Measure.real, hsec v]
    rw [h1]
    exact (measurable_measure_prodMk_left mE).ennreal_toReal
  have hbd : ∀ v, ‖cutPairs v X‖ ≤ 2 * volume.real X := fun v => by
    rw [cutPairs_eq_two_mul_sdiff' mX bX, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg zero_le_two measureReal_nonneg)]
    exact mul_le_mul_of_nonneg_left
      (measureReal_mono Set.sdiff_subset bX.measure_lt_top.ne) zero_le_two
  exact (integrableOn_const Metric.isBounded_closedBall.measure_lt_top.ne).mono'
    hm.aestronglyMeasurable (ae_of_all _ hbd)

private theorem isoPairs_convexMonotone (ε : ℝ) : ConvexMonotone (isoPairs ε) :=
  fun A B hA hB mA bA mB bB hAB =>
    setIntegral_mono_on (integrableOn_cutPairs' ε mA bA) (integrableOn_cutPairs' ε mB bB)
      measurableSet_closedBall fun v _ => cutPairs_convexMonotone v A B hA hB mA bA mB bB hAB

private theorem neighbourPairs_convexMonotone (ε : ℝ) : ConvexMonotone (neighbourPairs ε) :=
  fun A B hA hB mA bA mB bB hAB =>
    Finset.sum_le_sum fun _ _ => cutPairs_convexMonotone _ A B hA hB mA bA mB bB hAB

private theorem cutPairs_le_region' {ε : ℝ} {X Y : Set Space} {R : Set (Fin 4 → ℝ)}
    (h : SameObservers (slice 0 X) (slice 0 Y ∪ R))
    (bX : Bornology.IsBounded X) (bY : Bornology.IsBounded Y) {a : Space} (ha : ‖a‖ ≤ ε) :
    ENNReal.ofReal (cutPairs a X) ≤ ENNReal.ofReal (cutPairs a Y) + 2 * volume (near ε R) := by
  have hYX := subset_of_sameObservers h
  have hof (Z : Set Space) (bZ : Bornology.IsBounded Z) :
      ENNReal.ofReal (cutPairs a Z) = volume (symmDiff Z ((· + a) '' Z)) :=
    ofReal_measureReal (measure_ne_top_of_subset symmDiff_subset_union
      (bZ.union (isBounded_shift' a bZ)).measure_lt_top.ne)
  rw [hof X bX, hof Y bY]
  have hsub : symmDiff X ((· + a) '' X) ⊆
      symmDiff Y ((· + a) '' Y) ∪ (near ε R ∪ (· + a) '' near ε R) := by
    rintro z (⟨hz, hz'⟩ | ⟨⟨w, hw, rfl⟩, hz⟩)
    · have h1 : z - a ∉ X := fun h1 => hz' ⟨z - a, h1, sub_add_cancel z a⟩
      by_cases hzY : z ∈ Y
      · refine Or.inl (Or.inl ⟨hzY, ?_⟩)
        rintro ⟨w, hw, rfl⟩
        exact h1 (by simpa using hYX hw)
      · exact Or.inr (Or.inl (mem_near h hz hzY h1 (by simpa using ha)))
    · by_cases hwY : w ∈ Y
      · exact Or.inl (Or.inr ⟨⟨w, hwY, rfl⟩, fun h1 => hz (hYX h1)⟩)
      · exact Or.inr (Or.inr ⟨w, mem_near h hw hwY hz (by simpa using ha), rfl⟩)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  gcongr
  refine (measure_union_le _ _).trans_eq ?_
  rw [image_add_right, measure_preimage_add_right, two_mul]

private theorem atRest_repairedIso' (ε : ℝ) {X : Set Space}
    (mX : MeasurableSet X) (bX : Bornology.IsBounded X) :
    atRest (repairedIso ε) X = isoPairs ε X := by
  have h0 : 0 ≤ isoPairs ε X :=
    setIntegral_nonneg measurableSet_closedBall fun _ _ => measureReal_nonneg
  have h1 : repairedIso ε (slice 0 X) = ENNReal.ofReal (isoPairs ε X) := by
    refine le_antisymm ?_ (le_iInf₂ fun p hp => ?_)
    · refine (iInf₂_le (f := fun (p : Set Space × Set (Fin 4 → ℝ)) _ =>
          ENNReal.ofReal (isoPairs ε p.1) +
            2 * volume (Metric.closedBall (0 : Space) ε) * volume (near ε p.2))
        (X, ∅) ⟨mX, bX, fun e w _ => by simp⟩).trans_eq ?_
      simp [near]
    · have iX := integrableOn_cutPairs' ε mX bX
      have iY := integrableOn_cutPairs' ε hp.1 hp.2.1
      rw [isoPairs, isoPairs,
        ofReal_integral_eq_lintegral_ofReal iX (ae_of_all _ fun _ => measureReal_nonneg),
        ofReal_integral_eq_lintegral_ofReal iY (ae_of_all _ fun _ => measureReal_nonneg)]
      have hmono : ∫⁻ v in Metric.closedBall (0 : Space) ε, ENNReal.ofReal (cutPairs v X) ≤
          ∫⁻ v in Metric.closedBall (0 : Space) ε,
            (ENNReal.ofReal (cutPairs v p.1) + 2 * volume (near ε p.2)) := by
        refine setLIntegral_mono' measurableSet_closedBall fun v hv => ?_
        rw [Metric.mem_closedBall, dist_zero_right] at hv
        exact cutPairs_le_region' hp.2.2 bX hp.2.1 hv
      refine hmono.trans ?_
      rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      refine le_of_eq ?_
      ring
  rw [atRest, h1, ENNReal.toReal_ofReal h0]

private theorem atRest_repairedAxisRegion' {ε : ℝ} (hε : 0 < ε) {X : Set Space}
    (mX : MeasurableSet X) (bX : Bornology.IsBounded X) :
    atRest (repairedAxisRegion ε) X = neighbourPairs ε X := by
  have h0 : 0 ≤ neighbourPairs ε X := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have h1 : repairedAxisRegion ε (slice 0 X) = ENNReal.ofReal (neighbourPairs ε X) := by
    refine le_antisymm ?_ (le_iInf₂ fun p hp => ?_)
    · refine (iInf₂_le (f := fun (p : Set Space × Set (Fin 4 → ℝ)) _ =>
          ENNReal.ofReal (neighbourPairs ε p.1) + 6 * volume (near ε p.2))
        (X, ∅) ⟨mX, bX, fun e w _ => by simp⟩).trans_eq ?_
      simp [near]
    · have hnn (Z : Set Space) (i : Fin 3) : 0 ≤ cutPairs (EuclideanSpace.single i ε) Z :=
        measureReal_nonneg
      rw [neighbourPairs, neighbourPairs, ENNReal.ofReal_sum_of_nonneg fun i _ => hnn X i,
        ENNReal.ofReal_sum_of_nonneg fun i _ => hnn p.1 i]
      have h2 (i : Fin 3) := cutPairs_le_region' (ε := ε) hp.2.2 bX hp.2.1
        (a := EuclideanSpace.single i ε) (by simp [abs_of_pos hε])
      refine (Finset.sum_le_sum fun i _ => h2 i).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← mul_assoc]
      norm_num
  rw [atRest, h1, ENNReal.toReal_ofReal h0]

private theorem volume_disk2D {r : ℝ} (hr : 0 ≤ r) :
    volume {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 < r ^ 2} = ENNReal.ofReal (Real.pi * r ^ 2) := by
  have hpre : {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 < r ^ 2} =
      (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹'
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    ext y
    simp only [mem_preimage, Metric.mem_ball, dist_zero_right, mem_ofPred_eq]
    rw [← sq_lt_sq₀ (norm_nonneg _) hr, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [hpre, (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
      Metric.isOpen_ball.measurableSet.nullMeasurableSet,
    EuclideanSpace.volume_ball]
  have hG : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    rw [div_self two_ne_zero, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  simp only [Fintype.card_fin, Nat.cast_ofNat, hG, div_one, Real.sq_sqrt Real.pi_pos.le,
    ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (sq_nonneg r)]
  congr 1
  ring

private theorem measurableSet_cyl (R h : ℝ) : MeasurableSet (cyl R h) := by
  have heq : cyl R h = ((fun x : Space => x 0 ^ 2 + x 1 ^ 2) ⁻¹' Iio (R ^ 2)) ∩
      ((fun x : Space => x 2) ⁻¹' Ico 0 h) := by
    ext x; simp [cyl]
  rw [heq]
  have hp (j : Fin 3) : Continuous (fun x : Space => x j) :=
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous
  exact ((((hp 0).pow 2).add ((hp 1).pow 2)).measurable measurableSet_Iio).inter
    ((hp 2).measurable measurableSet_Ico)

private theorem isBounded_cyl {R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    Bornology.IsBounded (cyl R h) := by
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨R + h, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (sq_le_sq₀ (norm_nonneg x) (by positivity)).mp ?_
  rw [norm_sq_eq_sum_coords]
  have hx2 : x 2 ^ 2 ≤ h ^ 2 := by nlinarith [hx.2.1, hx.2.2]
  nlinarith [hx.1, mul_pos hR hh]

private theorem convex_cyl (R h : ℝ) : Convex ℝ (cyl R h) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith [hx.2.1, hy.2.1],
    by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith [hy.2.2]
      · have h1 : a * x 2 < a * h := mul_lt_mul_of_pos_left hx.2.2 ha'
        have h2 : b * y 2 ≤ b * h := mul_le_mul_of_nonneg_left hy.2.2.le hb
        have h3 : a * h + b * h = h := by rw [← add_mul, hab, one_mul]
        linarith⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hcs : (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 ≤
      a * (x 0 ^ 2 + x 1 ^ 2) + b * (y 0 ^ 2 + y 1 ^ 2) := by
    have h1 : 0 ≤ a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by positivity
    have h2 : a * (x 0 ^ 2 + x 1 ^ 2) + b * (y 0 ^ 2 + y 1 ^ 2) -
        ((a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2) =
        a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) +
        (1 - a - b) * (a * (x 0 ^ 2 + x 1 ^ 2) + b * (y 0 ^ 2 + y 1 ^ 2)) := by ring
    have h3 : 1 - a - b = 0 := by linarith
    rw [h3, zero_mul, add_zero] at h2
    linarith
  have hlt : a * (x 0 ^ 2 + x 1 ^ 2) + b * (y 0 ^ 2 + y 1 ^ 2) < R ^ 2 := by
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simp [hy.1]
    · rcases hb.eq_or_lt with rfl | hb'
      · have ha1 : a = 1 := by linarith
        subst ha1; simp [hx.1]
      · nlinarith [hx.1, hy.1]
  exact lt_of_le_of_lt hcs hlt

private theorem grown_cyl {t R h : ℝ} (ht : 0 < t) :
    grown t (cyl R h) = cyl (t * R) (t * h) := by
  ext x
  constructor
  · rintro ⟨y, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨?_, mul_nonneg ht.le h2, mul_lt_mul_of_pos_left h3 ht⟩
    simp only [PiLp.smul_apply, smul_eq_mul]
    nlinarith [sq_pos_of_pos ht]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨t⁻¹ • x, ⟨?_, mul_nonneg (inv_nonneg.mpr ht.le) h2, (inv_mul_lt_iff₀ ht).mpr h3⟩,
      smul_inv_smul₀ ht.ne' x⟩
    simp only [PiLp.smul_apply, smul_eq_mul]
    have h4 := mul_lt_mul_of_pos_left h1 (inv_pos.mpr (sq_pos_of_pos ht))
    have e1 : (t ^ 2)⁻¹ * (x 0 ^ 2 + x 1 ^ 2) = (t⁻¹ * x 0) ^ 2 + (t⁻¹ * x 1) ^ 2 := by
      field_simp
    have e2 : (t ^ 2)⁻¹ * (t * R) ^ 2 = R ^ 2 := by field_simp
    linarith

private theorem grown_ball_zero {t R : ℝ} (ht : 0 < t) :
    grown t (Metric.ball (0 : Space) R) = Metric.ball (0 : Space) (t * R) := by
  ext x
  simp only [grown, mem_image, Metric.mem_ball, dist_zero_right]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact mul_lt_mul_of_pos_left hy ht
  · intro hx
    refine ⟨t⁻¹ • x, ?_, smul_inv_smul₀ ht.ne' x⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
    exact (inv_mul_lt_iff₀ ht).mpr hx

private theorem cutPairs_cyl_tendsto {ε R h : ℝ} (hε : 0 < ε) (hR : 0 < R) (hh : 0 < h) :
    Tendsto (fun t : ℝ => neighbourPairs ε (grown t (cyl R h)) / t ^ 2) atTop
      (𝓝 ((2 * Real.pi * R ^ 2 + 8 * R * h) * ε)) := by
  let swap02 : Space ≃ₗᵢ[ℝ] Space :=
    { toFun := fun x => WithLp.toLp 2 ![x 2, x 1, x 0]
      invFun := fun x => WithLp.toLp 2 ![x 2, x 1, x 0]
      left_inv := fun x => by ext j; fin_cases j <;> rfl
      right_inv := fun x => by ext j; fin_cases j <;> rfl
      map_add' := fun x y => by ext j; fin_cases j <;> rfl
      map_smul' := fun r x => by ext j; fin_cases j <;> rfl
      norm_map' := fun x => by
        change ‖(WithLp.toLp 2 ![x 2, x 1, x 0] : Space)‖ = ‖x‖
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [norm_sq_eq_sum_coords, norm_sq_eq_sum_coords]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring }
  let swap01 : Space ≃ₗᵢ[ℝ] Space :=
    { toFun := fun x => WithLp.toLp 2 ![x 1, x 0, x 2]
      invFun := fun x => WithLp.toLp 2 ![x 1, x 0, x 2]
      left_inv := fun x => by ext j; fin_cases j <;> rfl
      right_inv := fun x => by ext j; fin_cases j <;> rfl
      map_add' := fun x y => by ext j; fin_cases j <;> rfl
      map_smul' := fun r x => by ext j; fin_cases j <;> rfl
      norm_map' := fun x => by
        change ‖(WithLp.toLp 2 ![x 1, x 0, x 2] : Space)‖ = ‖x‖
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [norm_sq_eq_sum_coords, norm_sq_eq_sum_coords]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring }
  have hc2 (t : ℝ) (ht : 0 < t) (hth : ε ≤ t * h) :
      cutPairs (EuclideanSpace.single 2 ε) (cyl (t * R) (t * h)) =
        2 * Real.pi * R ^ 2 * ε * t ^ 2 := by
    rw [cutPairs_single2_eq_lintegral hε (convex_cyl _ _) (measurableSet_cyl _ _)
      (isBounded_cyl (mul_pos ht hR) (mul_pos ht hh))]
    have hcongr : ∀ y : Fin 2 → ℝ,
        min (volume {z : ℝ | WithLp.toLp 2 ![y 0, y 1, z] ∈ cyl (t * R) (t * h)})
          (ENNReal.ofReal ε) =
        ({y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 < (t * R) ^ 2}).indicator
          (fun _ => ENNReal.ofReal ε) y := by
      intro y
      by_cases hy : y 0 ^ 2 + y 1 ^ 2 < (t * R) ^ 2
      · have hset :
            {z : ℝ | WithLp.toLp 2 ![y 0, y 1, z] ∈ cyl (t * R) (t * h)} = Ico 0 (t * h) := by
          ext z; simp [cyl, hy]
        rw [hset, Real.volume_Ico, sub_zero, indicator_of_mem hy,
          min_eq_right (ENNReal.ofReal_le_ofReal hth)]
      · have hset : {z : ℝ | WithLp.toLp 2 ![y 0, y 1, z] ∈ cyl (t * R) (t * h)} = ∅ := by
          ext z; simp [cyl, hy]
        rw [hset, measure_empty, min_eq_left zero_le, indicator_of_notMem hy]
    simp_rw [hcongr]
    have mdisk : MeasurableSet {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 < (t * R) ^ 2} :=
      ((continuous_apply 0).pow 2 |>.add ((continuous_apply 1).pow 2)).measurable measurableSet_Iio
    rw [lintegral_indicator mdisk, setLIntegral_const, volume_disk2D (mul_nonneg ht.le hR.le),
      ← ENNReal.ofReal_mul hε.le, ENNReal.toReal_ofReal (by positivity)]
    ring
  have hc0_bounds (t : ℝ) (ht : 0 < t) (htR : ε ≤ t * R) :
      4 * R * h * ε * t ^ 2 - 4 * h * ε ^ 2 * t ≤
        cutPairs (EuclideanSpace.single 0 ε) (cyl (t * R) (t * h)) ∧
      cutPairs (EuclideanSpace.single 0 ε) (cyl (t * R) (t * h)) ≤ 4 * R * h * ε * t ^ 2 := by
    have hsw : swap02.symm (EuclideanSpace.single 0 ε) = EuclideanSpace.single 2 ε := by
      apply swap02.injective
      rw [swap02.apply_symm_apply]
      ext j; fin_cases j <;> simp [swap02]
    have hswapEq : cutPairs (EuclideanSpace.single 0 ε) (cyl (t * R) (t * h)) =
        cutPairs (EuclideanSpace.single 2 ε) (swap02.symm '' cyl (t * R) (t * h)) := by
      rw [← hsw, ← cutPairs_image_iso' swap02, show swap02 '' (swap02.symm '' cyl (t * R) (t * h)) =
        cyl (t * R) (t * h) by ext x; simp [swap02.apply_symm_apply]]
    rw [hswapEq, cutPairs_single2_eq_lintegral hε
      (convex_image_iso swap02.symm (convex_cyl _ _))
      (measurableSet_image_iso' swap02.symm (measurableSet_cyl _ _))
      (isBounded_image_iso' swap02.symm (isBounded_cyl (mul_pos ht hR) (mul_pos ht hh)))]
    let RectOut : Set (Fin 2 → ℝ) := {y | y 0 ∈ Ico 0 (t * h) ∧ y 1 ∈ Ioo (-(t * R)) (t * R)}
    let RectIn : Set (Fin 2 → ℝ) :=
      {y | y 0 ∈ Ico 0 (t * h) ∧ y 1 ∈ Ioo (-(t * R - ε)) (t * R - ε)}
    have mOut : MeasurableSet RectOut :=
      ((continuous_apply 0).measurable measurableSet_Ico).inter
        ((continuous_apply 1).measurable measurableSet_Ioo)
    have mIn : MeasurableSet RectIn :=
      ((continuous_apply 0).measurable measurableSet_Ico).inter
        ((continuous_apply 1).measurable measurableSet_Ioo)
    have hvolOut : volume RectOut = ENNReal.ofReal (2 * R * h * t ^ 2) := by
      have heq : RectOut = Set.univ.pi ![Ico 0 (t * h), Ioo (-(t * R)) (t * R)] := by
        ext y; simp [RectOut, Fin.forall_fin_two]
      rw [heq, volume_pi_pi, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Ico, Real.volume_Ioo,
        sub_zero, sub_neg_eq_add, ← ENNReal.ofReal_mul (mul_nonneg ht.le hh.le)]
      congr 1; ring
    have hvolIn : volume RectIn = ENNReal.ofReal (2 * (t * R - ε) * (t * h)) := by
      have heq : RectIn = Set.univ.pi ![Ico 0 (t * h), Ioo (-(t * R - ε)) (t * R - ε)] := by
        ext y; simp [RectIn, Fin.forall_fin_two]
      rw [heq, volume_pi_pi, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Ico, Real.volume_Ioo,
        sub_zero, sub_neg_eq_add, ← ENNReal.ofReal_mul (mul_nonneg ht.le hh.le)]
      congr 1; ring
    have hmem_sw (y : Fin 2 → ℝ) (z : ℝ) :
        WithLp.toLp 2 ![y 0, y 1, z] ∈ swap02.symm '' cyl (t * R) (t * h) ↔
        z ^ 2 + y 1 ^ 2 < (t * R) ^ 2 ∧ 0 ≤ y 0 ∧ y 0 < t * h := by
      rw [swap02.symm.image_eq_preimage_symm, LinearIsometryEquiv.symm_symm, mem_preimage]
      simp [swap02, cyl]
    have hle_out : (∫⁻ y : Fin 2 → ℝ,
          min (volume {z : ℝ | WithLp.toLp 2 ![y 0, y 1, z] ∈ swap02.symm '' cyl (t * R) (t * h)})
            (ENNReal.ofReal ε)) ≤
        ENNReal.ofReal (2 * R * h * ε * t ^ 2) := by
      have hpw : ∀ y : Fin 2 → ℝ,
          min (volume {z : ℝ | WithLp.toLp 2 ![y 0, y 1, z] ∈ swap02.symm '' cyl (t * R) (t * h)})
            (ENNReal.ofReal ε) ≤ RectOut.indicator (fun _ => ENNReal.ofReal ε) y := by
        intro y
        by_cases hy : y ∈ RectOut
        · rw [indicator_of_mem hy]; exact min_le_right _ _
        · rw [indicator_of_notMem hy]
          have hemp :
              {z : ℝ | WithLp.toLp 2 ![y 0, y 1, z] ∈ swap02.symm '' cyl (t * R) (t * h)} = ∅ := by
            ext z
            simp only [mem_ofPred_eq, hmem_sw, mem_empty_iff_false, iff_false]
            rintro ⟨h1, h2, h3⟩
            refine hy ⟨⟨h2, h3⟩, ?_⟩
            have hy1sq : y 1 ^ 2 < (t * R) ^ 2 := by nlinarith [sq_nonneg z]
            have habs : |y 1| < t * R := by
              rw [← sq_lt_sq₀ (abs_nonneg _) (mul_nonneg ht.le hR.le), sq_abs]
              exact hy1sq
            exact abs_lt.mp habs
          rw [hemp, measure_empty, min_eq_left zero_le]
      refine (lintegral_mono hpw).trans ?_
      rw [lintegral_indicator mOut, setLIntegral_const, hvolOut,
        ← ENNReal.ofReal_mul hε.le]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    have hge_in : ENNReal.ofReal (2 * (t * R - ε) * (t * h) * ε) ≤
        ∫⁻ y : Fin 2 → ℝ,
          min (volume {z : ℝ | WithLp.toLp 2 ![y 0, y 1, z] ∈ swap02.symm '' cyl (t * R) (t * h)})
            (ENNReal.ofReal ε) := by
      have hpw : ∀ y : Fin 2 → ℝ,
          RectIn.indicator (fun _ => ENNReal.ofReal ε) y ≤
          min (volume {z : ℝ | WithLp.toLp 2 ![y 0, y 1, z] ∈ swap02.symm '' cyl (t * R) (t * h)})
            (ENNReal.ofReal ε) := by
        intro y
        by_cases hy : y ∈ RectIn
        · rw [indicator_of_mem hy]
          refine le_min ?_ le_rfl
          have hsub : Ioo (-(ε / 2)) (ε / 2) ⊆
              {z : ℝ | WithLp.toLp 2 ![y 0, y 1, z] ∈ swap02.symm '' cyl (t * R) (t * h)} := by
            intro z hz
            rw [mem_ofPred_eq, hmem_sw]
            refine ⟨?_, hy.1.1, hy.1.2⟩
            have hy1 : |y 1| < t * R - ε := abs_lt.mpr hy.2
            have hz1 : |z| < ε / 2 := abs_lt.mpr hz
            have h1 : y 1 ^ 2 < (t * R - ε) ^ 2 := by
              rw [← sq_abs (y 1)]
              exact sq_lt_sq' (by linarith [abs_nonneg (y 1)]) hy1
            have h2 : z ^ 2 < (ε / 2) ^ 2 := by
              rw [← sq_abs z]
              exact sq_lt_sq' (by linarith [abs_nonneg z]) hz1
            nlinarith
          refine (measure_mono hsub).trans' ?_
          rw [Real.volume_Ioo]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        · rw [indicator_of_notMem hy]; exact zero_le
      refine (lintegral_mono hpw).trans' ?_
      rw [lintegral_indicator mIn, setLIntegral_const, hvolIn, ← ENNReal.ofReal_mul hε.le]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    have hfin : (∫⁻ y : Fin 2 → ℝ,
        min (volume {z : ℝ | WithLp.toLp 2 ![y 0, y 1, z] ∈ swap02.symm '' cyl (t * R) (t * h)})
          (ENNReal.ofReal ε)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_out
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_out
    have h2 := ENNReal.toReal_mono hfin hge_in
    rw [ENNReal.toReal_ofReal (by positivity)] at h1
    rw [ENNReal.toReal_ofReal (by have hsub : 0 ≤ t * R - ε := sub_nonneg.mpr htR; positivity)]
      at h2
    constructor <;> linarith
  have hc1_eq (t : ℝ) :
      cutPairs (EuclideanSpace.single 1 ε) (cyl (t * R) (t * h)) =
      cutPairs (EuclideanSpace.single 0 ε) (cyl (t * R) (t * h)) := by
    have hsw : swap01.symm (EuclideanSpace.single 1 ε) = EuclideanSpace.single 0 ε := by
      apply swap01.injective
      rw [swap01.apply_symm_apply]
      ext j; fin_cases j <;> simp [swap01]
    have himg : swap01 '' cyl (t * R) (t * h) = cyl (t * R) (t * h) := by
      ext x
      constructor
      · rintro ⟨y, ⟨h1, h2, h3⟩, rfl⟩
        exact ⟨by change y 1 ^ 2 + y 0 ^ 2 < (t * R) ^ 2; linarith, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨swap01 x, ⟨by change x 1 ^ 2 + x 0 ^ 2 < (t * R) ^ 2; linarith, h2, h3⟩, ?_⟩
        ext j; fin_cases j <;> rfl
    conv_lhs => rw [← himg]
    rw [cutPairs_image_iso' swap01, hsw]
  have hlo : Tendsto (fun t : ℝ => (2 * Real.pi * R ^ 2 + 8 * R * h) * ε - 8 * h * ε ^ 2 * t⁻¹)
      atTop (𝓝 ((2 * Real.pi * R ^ 2 + 8 * R * h) * ε - 8 * h * ε ^ 2 * 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul _)
  rw [mul_zero, sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  all_goals
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (ε / h),
      eventually_ge_atTop (ε / R)] with t ht hth htR
    have hth' : ε ≤ t * h := (div_le_iff₀ hh).mp hth
    have htR' : ε ≤ t * R := (div_le_iff₀ hR).mp htR
    rw [grown_cyl ht, neighbourPairs, Fin.sum_univ_three, hc1_eq t, hc2 t ht hth']
    obtain ⟨h0l, h0u⟩ := hc0_bounds t ht htR'
  · rw [le_div_iff₀ (sq_pos_of_pos ht)]
    have e1 : ((2 * Real.pi * R ^ 2 + 8 * R * h) * ε - 8 * h * ε ^ 2 * t⁻¹) * t ^ 2 =
        (2 * Real.pi * R ^ 2 + 8 * R * h) * ε * t ^ 2 - 8 * h * ε ^ 2 * t := by field_simp
    linarith
  · rw [div_le_iff₀ (sq_pos_of_pos ht)]
    linarith

private theorem cutPairs_ball_tendsto {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    Tendsto (fun t : ℝ => neighbourPairs ε (grown t (Metric.ball (0 : Space) R)) / t ^ 2) atTop
      (𝓝 (6 * Real.pi * R ^ 2 * ε)) := by
  have hcoord_eq (i : Fin 3) (t : ℝ) :
      cutPairs (EuclideanSpace.single i ε) (Metric.ball (0 : Space) (t * R)) =
      cutPairs (EuclideanSpace.single 2 ε) (Metric.ball (0 : Space) (t * R)) := by
    let sw : Space ≃ₗᵢ[ℝ] Space :=
      { toFun := fun x => WithLp.toLp 2 (x ∘ Equiv.swap i 2)
        invFun := fun x => WithLp.toLp 2 (x ∘ Equiv.swap i 2)
        left_inv := fun x => by ext j; simp
        right_inv := fun x => by ext j; simp
        map_add' := fun x y => by ext j; rfl
        map_smul' := fun r x => by ext j; rfl
        norm_map' := fun x => by
          change ‖(WithLp.toLp 2 (x ∘ Equiv.swap i 2) : Space)‖ = ‖x‖
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          exact Equiv.sum_comp (Equiv.swap i 2) fun j => ‖x j‖ ^ 2 }
    have hball : sw '' Metric.ball (0 : Space) (t * R) = Metric.ball (0 : Space) (t * R) := by
      ext x
      rw [sw.image_eq_preimage_symm, mem_preimage, Metric.mem_ball, Metric.mem_ball,
        dist_zero_right, dist_zero_right, sw.symm.norm_map]
    have hvec : sw.symm (EuclideanSpace.single i ε) = EuclideanSpace.single 2 ε := by
      ext j
      change (EuclideanSpace.single i ε : Space) (Equiv.swap i 2 j) =
        (EuclideanSpace.single 2 ε : Space) j
      by_cases hj : j = 2
      · subst hj; simp
      · have hne : Equiv.swap i 2 j ≠ i := fun h => hj (by
          have := congrArg (Equiv.swap i 2) h; simpa using this)
        simp [hj, hne]
    conv_lhs => rw [← hball]
    rw [cutPairs_image_iso' sw, hvec]
  have hc2_bounds (t : ℝ) (ht : 0 < t) (htR : ε ≤ t * R) :
      2 * Real.pi * R ^ 2 * ε * t ^ 2 - (Real.pi / 2) * ε ^ 3 ≤
        cutPairs (EuclideanSpace.single 2 ε) (Metric.ball (0 : Space) (t * R)) ∧
      cutPairs (EuclideanSpace.single 2 ε) (Metric.ball (0 : Space) (t * R)) ≤
        2 * Real.pi * R ^ 2 * ε * t ^ 2 := by
    rw [cutPairs_single2_eq_lintegral hε (convex_ball 0 _) Metric.isOpen_ball.measurableSet
      Metric.isBounded_ball]
    let DOut : Set (Fin 2 → ℝ) := {y | y 0 ^ 2 + y 1 ^ 2 < (t * R) ^ 2}
    let rIn : ℝ := √((t * R) ^ 2 - (ε / 2) ^ 2)
    have hrIn_sq : rIn ^ 2 = (t * R) ^ 2 - (ε / 2) ^ 2 := Real.sq_sqrt (by nlinarith)
    let DIn : Set (Fin 2 → ℝ) := {y | y 0 ^ 2 + y 1 ^ 2 < rIn ^ 2}
    have mOut : MeasurableSet DOut :=
      ((continuous_apply 0).pow 2 |>.add ((continuous_apply 1).pow 2)).measurable measurableSet_Iio
    have mIn : MeasurableSet DIn :=
      ((continuous_apply 0).pow 2 |>.add ((continuous_apply 1).pow 2)).measurable measurableSet_Iio
    have hmemB (y : Fin 2 → ℝ) (z : ℝ) :
        WithLp.toLp 2 ![y 0, y 1, z] ∈ Metric.ball (0 : Space) (t * R) ↔
        y 0 ^ 2 + y 1 ^ 2 + z ^ 2 < (t * R) ^ 2 := by
      rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) (mul_nonneg ht.le hR.le),
        norm_sq_eq_sum_coords]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hle_out : (∫⁻ y : Fin 2 → ℝ,
          min (volume {z : ℝ | WithLp.toLp 2 ![y 0, y 1, z] ∈ Metric.ball (0 : Space) (t * R)})
            (ENNReal.ofReal ε)) ≤ ENNReal.ofReal (Real.pi * R ^ 2 * ε * t ^ 2) := by
      have hpw : ∀ y : Fin 2 → ℝ,
          min (volume {z : ℝ | WithLp.toLp 2 ![y 0, y 1, z] ∈ Metric.ball (0 : Space) (t * R)})
            (ENNReal.ofReal ε) ≤ DOut.indicator (fun _ => ENNReal.ofReal ε) y := by
        intro y
        by_cases hy : y ∈ DOut
        · rw [indicator_of_mem hy]; exact min_le_right _ _
        · rw [indicator_of_notMem hy]
          have hemp :
              {z : ℝ | WithLp.toLp 2 ![y 0, y 1, z] ∈ Metric.ball (0 : Space) (t * R)} = ∅ := by
            ext z; simp only [mem_ofPred_eq, hmemB, mem_empty_iff_false, iff_false]
            intro h1
            have h2 : y 0 ^ 2 + y 1 ^ 2 < (t * R) ^ 2 := by nlinarith [sq_nonneg z]
            exact hy h2
          rw [hemp, measure_empty, min_eq_left zero_le]
      refine (lintegral_mono hpw).trans ?_
      rw [lintegral_indicator mOut, setLIntegral_const, volume_disk2D (mul_nonneg ht.le hR.le),
        ← ENNReal.ofReal_mul hε.le]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    have hge_in : ENNReal.ofReal (Real.pi * rIn ^ 2 * ε) ≤
        ∫⁻ y : Fin 2 → ℝ,
          min (volume {z : ℝ | WithLp.toLp 2 ![y 0, y 1, z] ∈ Metric.ball (0 : Space) (t * R)})
            (ENNReal.ofReal ε) := by
      have hpw : ∀ y : Fin 2 → ℝ,
          DIn.indicator (fun _ => ENNReal.ofReal ε) y ≤
          min (volume {z : ℝ | WithLp.toLp 2 ![y 0, y 1, z] ∈ Metric.ball (0 : Space) (t * R)})
            (ENNReal.ofReal ε) := by
        intro y
        by_cases hy : y ∈ DIn
        · rw [indicator_of_mem hy]
          refine le_min ?_ le_rfl
          have hsub : Ioo (-(ε / 2)) (ε / 2) ⊆
              {z : ℝ | WithLp.toLp 2 ![y 0, y 1, z] ∈ Metric.ball (0 : Space) (t * R)} := by
            intro z hz
            rw [mem_ofPred_eq, hmemB]
            have hz1 : z ^ 2 < (ε / 2) ^ 2 := by
              rw [← sq_abs z]
              exact sq_lt_sq' (by linarith [abs_nonneg z, abs_lt.mpr hz]) (abs_lt.mpr hz)
            have hy1 : y 0 ^ 2 + y 1 ^ 2 < (t * R) ^ 2 - (ε / 2) ^ 2 := hrIn_sq ▸ hy
            linarith
          refine (measure_mono hsub).trans' ?_
          rw [Real.volume_Ioo]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        · rw [indicator_of_notMem hy]; exact bot_le
      refine (lintegral_mono hpw).trans' ?_
      rw [lintegral_indicator mIn, setLIntegral_const, volume_disk2D (Real.sqrt_nonneg _),
        ← ENNReal.ofReal_mul hε.le]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    have hfin : (∫⁻ y : Fin 2 → ℝ,
        min (volume {z : ℝ | WithLp.toLp 2 ![y 0, y 1, z] ∈ Metric.ball (0 : Space) (t * R)})
          (ENNReal.ofReal ε)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_out
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_out
    have h2 := ENNReal.toReal_mono hfin hge_in
    rw [ENNReal.toReal_ofReal (by positivity)] at h1
    rw [ENNReal.toReal_ofReal (by positivity)] at h2
    rw [hrIn_sq] at h2
    constructor <;> linarith
  have hlo : Tendsto (fun t : ℝ => 6 * Real.pi * R ^ 2 * ε - (3 * Real.pi / 2) * ε ^ 3 * (t ^ 2)⁻¹)
      atTop (𝓝 (6 * Real.pi * R ^ 2 * ε - (3 * Real.pi / 2) * ε ^ 3 * 0)) :=
    tendsto_const_nhds.sub
      ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)).const_mul _)
  rw [mul_zero, sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  all_goals
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (ε / R)] with t ht htR
    have htR' : ε ≤ t * R := (div_le_iff₀ hR).mp htR
    rw [grown_ball_zero ht, neighbourPairs, Fin.sum_univ_three, hcoord_eq 0 t, hcoord_eq 1 t]
    obtain ⟨hl, hu⟩ := hc2_bounds t ht htR'
  · rw [le_div_iff₀ (sq_pos_of_pos ht)]
    have e1 : (6 * Real.pi * R ^ 2 * ε - (3 * Real.pi / 2) * ε ^ 3 * (t ^ 2)⁻¹) * t ^ 2 =
        6 * Real.pi * R ^ 2 * ε * t ^ 2 - (3 * Real.pi / 2) * ε ^ 3 := by field_simp
    linarith
  · rw [div_le_iff₀ (sq_pos_of_pos ht)]
    linarith

private theorem cutPairs_isRegionEntropy' (a : Space) : IsRegionEntropy (cutPairs a) where
  nonneg _ _ _ := measureReal_nonneg
  strongSubadditive X Y mX bX mY bY := by
    have mX' := measurableSet_shift' a mX
    have mY' := measurableSet_shift' a mY
    have fX := vol_ne_top (bX.union (isBounded_shift' a bX))
    have fY := vol_ne_top (bY.union (isBounded_shift' a bY))
    have fXY : volume (X ∪ (· + a) '' X ∪ (Y ∪ (· + a) '' Y)) ≠ ⊤ :=
      (measure_union_lt_top fX.lt_top fY.lt_top).ne
    have h0 : (· + a) '' (X ∩ Y) = (· + a) '' X ∩ (· + a) '' Y :=
      image_inter (add_left_injective a)
    rw [cutPairs, cutPairs, cutPairs, cutPairs, image_union, h0]
    generalize (· + a) '' X = X' at *
    generalize (· + a) '' Y = Y' at *
    rw [← measureReal_union_add_inter ((mX.inter mY).symmDiff (mX'.inter mY'))
        (measure_ne_top_of_subset (fun x hx => ?_) fXY)
        (measure_ne_top_of_subset (fun x hx => ?_) fXY),
      ← measureReal_union_add_inter (mY.symmDiff mY')
        (measure_ne_top_of_subset (fun x hx => ?_) fXY)
        (measure_ne_top_of_subset (fun x hx => ?_) fXY)]
    · refine add_le_add (measureReal_mono (fun x hx => ?_)
        (measure_ne_top_of_subset (fun x hx => ?_) fXY))
        (measureReal_mono (fun x hx => ?_) (measure_ne_top_of_subset (fun x hx => ?_) fXY)) <;>
      · simp only [mem_union, mem_inter_iff, mem_symmDiff] at hx ⊢; tauto
    all_goals
      simp only [mem_union, mem_inter_iff, mem_symmDiff] at hx ⊢; tauto
  triangle X Y _ bX _ bY hXY := by
    have fX := vol_ne_top (bX.union (isBounded_shift' a bX))
    have fY := vol_ne_top (bY.union (isBounded_shift' a bY))
    have fXY : volume (X ∪ (· + a) '' X ∪ (Y ∪ (· + a) '' Y)) ≠ ⊤ :=
      (measure_union_lt_top fX.lt_top fY.lt_top).ne
    have hXY' : Disjoint ((· + a) '' X) ((· + a) '' Y) :=
      (disjoint_image_iff (add_left_injective a)).mpr hXY
    rw [cutPairs, cutPairs, cutPairs, image_union]
    generalize (· + a) '' X = X' at *
    generalize (· + a) '' Y = Y' at *
    refine (measureReal_mono (fun x hx => ?_) (measure_ne_top_of_subset (fun x hx => ?_) fXY)).trans
      (measureReal_union_le (symmDiff (X ∪ Y) (X' ∪ Y')) (symmDiff Y Y'))
    · have h1 : x ∈ X → x ∉ Y := fun h h' => hXY.le_bot ⟨h, h'⟩
      have h2 : x ∈ X' → x ∉ Y' := fun h h' => hXY'.le_bot ⟨h, h'⟩
      simp only [mem_union, mem_symmDiff] at hx ⊢; tauto
    · simp only [mem_union, mem_symmDiff] at hx ⊢; tauto
  shift b X _ _ := by
    have h : (· + a) '' ((· + b) '' X) = (· + b) '' ((· + a) '' X) := by
      simp only [image_image, add_right_comm]
    rw [cutPairs, h, ← image_symmDiff (add_left_injective b), volume_real_shift, cutPairs]

private theorem isoPairs_isRegionEntropy' (ε : ℝ) : IsRegionEntropy (isoPairs ε) where
  nonneg X _ _ := setIntegral_nonneg measurableSet_closedBall fun _ _ => measureReal_nonneg
  strongSubadditive X Y mX bX mY bY := by
    have i1 := integrableOn_cutPairs' ε (mX.union mY) (bX.union bY)
    have i2 := integrableOn_cutPairs' ε (mX.inter mY) (bX.subset inter_subset_left)
    have i3 := integrableOn_cutPairs' ε mX bX
    have i4 := integrableOn_cutPairs' ε mY bY
    rw [isoPairs, isoPairs, isoPairs, isoPairs, ← integral_add i1 i2, ← integral_add i3 i4]
    exact setIntegral_mono_on (i1.add i2) (i3.add i4) measurableSet_closedBall fun v _ =>
      (cutPairs_isRegionEntropy' v).strongSubadditive X Y mX bX mY bY
  triangle X Y mX bX mY bY hd := by
    have i1 := integrableOn_cutPairs' ε mX bX
    have i2 := integrableOn_cutPairs' ε (mX.union mY) (bX.union bY)
    have i3 := integrableOn_cutPairs' ε mY bY
    rw [isoPairs, isoPairs, isoPairs, ← integral_add i2 i3]
    exact setIntegral_mono_on i1 (i2.add i3) measurableSet_closedBall fun v _ =>
      (cutPairs_isRegionEntropy' v).triangle X Y mX bX mY bY hd
  shift a X mX bX := setIntegral_congr_fun measurableSet_closedBall fun v _ =>
    (cutPairs_isRegionEntropy' v).shift a X mX bX

private theorem neighbourPairs_isRegionEntropy' (ε : ℝ) : IsRegionEntropy (neighbourPairs ε) where
  nonneg X mX bX := Finset.sum_nonneg fun _ _ => (cutPairs_isRegionEntropy' _).nonneg X mX bX
  strongSubadditive X Y mX bX mY bY := by
    rw [neighbourPairs, neighbourPairs, neighbourPairs, neighbourPairs,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ =>
      (cutPairs_isRegionEntropy' _).strongSubadditive X Y mX bX mY bY
  triangle X Y mX bX mY bY hd := by
    rw [neighbourPairs, neighbourPairs, neighbourPairs, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ => (cutPairs_isRegionEntropy' _).triangle X Y mX bX mY bY hd
  shift a X mX bX := Finset.sum_congr rfl fun _ _ => (cutPairs_isRegionEntropy' _).shift a X mX bX

private theorem cutPairs_nullInsensitive' (a : Space) : NullInsensitive (cutPairs a) :=
  fun X Y _ _ _ _ hXY => by
    have hXY' : volume (symmDiff ((· + a) '' X) ((· + a) '' Y)) = 0 := by
      rw [← image_symmDiff (add_left_injective a), image_add_right, measure_preimage_add_right]
      exact hXY
    have hsub : symmDiff (symmDiff X ((· + a) '' X)) (symmDiff Y ((· + a) '' Y)) ⊆
        symmDiff X Y ∪ symmDiff ((· + a) '' X) ((· + a) '' Y) := by
      intro x hx; simp only [mem_union, mem_symmDiff] at hx ⊢; tauto
    have hzero : volume (symmDiff (symmDiff X ((· + a) '' X)) (symmDiff Y ((· + a) '' Y))) = 0 :=
      measure_mono_null hsub (measure_union_null hXY hXY')
    have heq : volume (symmDiff X ((· + a) '' X)) = volume (symmDiff Y ((· + a) '' Y)) :=
      measure_congr (ae_eq_set.mpr ⟨measure_mono_null subset_union_left hzero,
        measure_mono_null subset_union_right hzero⟩)
    simp only [cutPairs, Measure.real, heq]

theorem isotropic_witness_meets_all_convex {ε : ℝ} (hε : 0 < ε) :
    ∃ S₀ : ℝ≥0∞, S₀ ≠ ⊤ ∧
      (∀ Γ, IsCellEntropyUpTo (repairedIso ε) ε S₀ Γ) ∧
      IsRegionEntropy (atRest (repairedIso ε)) ∧
      RotationInvariant (atRest (repairedIso ε)) ∧
      NullInsensitive (atRest (repairedIso ε)) ∧
      ShareFadesAcross (atRest (repairedIso ε)) ε 0 ∧
      ConvexMonotone (atRest (repairedIso ε)) ∧
      ∃ X ∈ blocks, 0 < atRest (repairedIso ε) X := by
  have hS₀ : 2 * volume (Metric.closedBall (0 : Space) ε) * ENNReal.ofReal (6 * ε ^ 3) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      Metric.isBounded_closedBall.measure_lt_top.ne) ENNReal.ofReal_ne_top
  have hat {X : Set Space} (mX : MeasurableSet X) (bX : Bornology.IsBounded X) :=
    atRest_repairedIso' ε mX bX
  have hE := isoPairs_isRegionEntropy' ε
  have hcell : ∀ Γ, IsCellEntropyUpTo (repairedIso ε) ε
      (2 * volume (Metric.closedBall (0 : Space) ε) * ENNReal.ofReal (6 * ε ^ 3)) Γ := fun Γ =>
    { subadditive := fun A B _ => by
        conv_rhs => simp only [repairedIso, ENNReal.iInf_add, ENNReal.add_iInf]
        refine le_iInf₂ fun p hp => le_iInf₂ fun q hq => ?_
        have h1 : SameObservers (A ∪ B) (slice 0 (q.1 ∪ p.1) ∪ (q.2 ∪ p.2)) := fun e w hw => by
          rw [slice_zero_union]; simp only [meets_union, hq.2.2 e w hw, hp.2.2 e w hw]; tauto
        refine (iInf₂_le (f := fun (p : Set Space × Set (Fin 4 → ℝ)) _ =>
            ENNReal.ofReal (isoPairs ε p.1) +
              2 * volume (Metric.closedBall (0 : Space) ε) * volume (near ε p.2))
          (q.1 ∪ p.1, q.2 ∪ p.2) ⟨hq.1.union hp.1, hq.2.1.union hp.2.1, h1⟩).trans ?_
        have h2 : ENNReal.ofReal (isoPairs ε (q.1 ∪ p.1)) ≤
            ENNReal.ofReal (isoPairs ε q.1) + ENNReal.ofReal (isoPairs ε p.1) := by
          rw [← ENNReal.ofReal_add (hE.nonneg _ hq.1 hq.2.1) (hE.nonneg _ hp.1 hp.2.1)]
          have h3 := hE.strongSubadditive _ _ hq.1 hq.2.1 hp.1 hp.2.1
          have h4 := hE.nonneg _ (hq.1.inter hp.1) (hq.2.1.subset inter_subset_left)
          exact ENNReal.ofReal_le_ofReal (by linarith)
        have h3 : volume (near ε (q.2 ∪ p.2)) ≤ volume (near ε q.2) + volume (near ε p.2) := by
          rw [near_union]; exact measure_union_le _ _
        calc _ ≤ ENNReal.ofReal (isoPairs ε q.1) + ENNReal.ofReal (isoPairs ε p.1) +
              2 * volume (Metric.closedBall (0 : Space) ε) *
                (volume (near ε q.2) + volume (near ε p.2)) := by gcongr
          _ = _ := by ring
      bending := fun X τ v hv hτ hedge => by
        have h := sameObservers_bend hv hτ hedge
        have h1 : ∀ p : Set Space × Set (Fin 4 → ℝ),
            (MeasurableSet p.1 ∧ Bornology.IsBounded p.1 ∧
              SameObservers (slice τ X) (slice 0 p.1 ∪ p.2)) ↔
            (MeasurableSet p.1 ∧ Bornology.IsBounded p.1 ∧
              SameObservers (slice 0 X) (slice 0 p.1 ∪ p.2)) := fun p =>
          and_congr_right fun _ => and_congr_right fun _ =>
            ⟨fun hB e w hw => (h e w hw).symm.trans (hB e w hw),
             fun hB e w hw => (h e w hw).trans (hB e w hw)⟩
        simp only [repairedIso, h1]
      cell_le := fun i η _ a A hA => by
        refine (iInf₂_le (f := fun (p : Set Space × Set (Fin 4 → ℝ)) _ =>
            ENNReal.ofReal (isoPairs ε p.1) +
              2 * volume (Metric.closedBall (0 : Space) ε) * volume (near ε p.2))
          (∅, (· + a) '' (boostAlong i η '' A))
          ⟨MeasurableSet.empty, Bornology.isBounded_empty, fun e w _ => by simp [slice]⟩).trans ?_
        have h0 : isoPairs ε ∅ = 0 := by simp [isoPairs, cutPairs]
        rw [h0, ENNReal.ofReal_zero, zero_add]
        gcongr
        exact volume_near_cell_le hε i η a hA }
  refine ⟨_, hS₀, hcell, ?_, ?_, ?_, ?_, ?_, box 1, cuboid_mem_blocks 0 1, ?_⟩
  · refine ⟨fun X mX bX => by rw [hat mX bX]; exact hE.nonneg X mX bX,
      fun X Y mX bX mY bY => by
        rw [hat mX bX, hat mY bY, hat (mX.union mY) (bX.union bY),
          hat (mX.inter mY) (bX.subset inter_subset_left)]
        exact hE.strongSubadditive X Y mX bX mY bY,
      fun X Y mX bX mY bY hd => by
        rw [hat mX bX, hat mY bY, hat (mX.union mY) (bX.union bY)]
        exact hE.triangle X Y mX bX mY bY hd,
      fun a X mX bX => by
        rw [hat mX bX, hat (measurableSet_shift' a mX) (isBounded_shift' a bX)]
        exact hE.shift a X mX bX⟩
  · intro R X mX bX
    rw [hat mX bX, hat (measurableSet_image_iso' R mX) (isBounded_image_iso' R bX)]
    have hball : R.symm ⁻¹' Metric.closedBall (0 : Space) ε = Metric.closedBall (0 : Space) ε := by
      ext v; simp [Metric.mem_closedBall, dist_zero_right]
    have h1 : isoPairs ε (R '' X) =
        ∫ v in R.symm ⁻¹' Metric.closedBall (0 : Space) ε, cutPairs (R.symm v) X := by
      rw [hball, isoPairs]
      exact setIntegral_congr_fun measurableSet_closedBall fun v _ => cutPairs_image_iso' R v X
    rw [h1]
    exact R.symm.measurePreserving.setIntegral_preimage_emb
      R.symm.toHomeomorph.isOpenEmbedding.measurableEmbedding
      (fun v => cutPairs v X) (Metric.closedBall (0 : Space) ε)
  · intro X Y mX bX mY bY hXY
    rw [hat mX bX, hat mY bY]
    exact setIntegral_congr_fun measurableSet_closedBall fun v _ =>
      cutPairs_nullInsensitive' v X Y mX bX mY bY hXY
  · intro L i u v u' v' _ _ hgap _
    have hb := slab_mem_blocks L i
    have m1 := measurableSet_of_mem_blocks (hb u v)
    have b1 := isBounded_of_mem_blocks (hb u v)
    have m2 := measurableSet_of_mem_blocks (hb u' v')
    have b2 := isBounded_of_mem_blocks (hb u' v')
    rw [shared, slab_union, hat m1 b1, hat m2 b2, hat (m1.union m2) (b1.union b2)]
    have h3 : isoPairs ε (slab L i (Ico u v) ∪ slab L i (Ico u' v')) =
        isoPairs ε (slab L i (Ico u v)) + isoPairs ε (slab L i (Ico u' v')) := by
      rw [isoPairs, isoPairs, isoPairs,
        ← integral_add (integrableOn_cutPairs' ε m1 b1) (integrableOn_cutPairs' ε m2 b2)]
      refine setIntegral_congr_fun measurableSet_closedBall fun w hw => ?_
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      exact cutPairs_union (hb u v) (hb u' v') fun x hx y hy =>
        hw.trans_lt (hgap.trans_lt (gap_lt_norm hx hy))
    rw [h3]; simp
  · intro A B hA hB mA bA mB bB hAB
    rw [hat mA bA, hat mB bB]
    exact isoPairs_convexMonotone ε A B hA hB mA bA mB bB hAB
  · have hmb1 : MeasurableSet (box 1) := measurableSet_cuboid 0 1
    have hbb1 : Bornology.IsBounded (box 1) := isBounded_cuboid 0 1
    rw [hat hmb1 hbb1]
    set r := min (ε / 2) (1 / 4) with hr
    have hr0 : 0 < r := lt_min (by linarith) (by norm_num)
    have hrε : r ≤ ε / 2 := min_le_left _ _
    have hr4 : r ≤ 1 / 4 := min_le_right _ _
    let K : Set Space := cuboid (fun _ => r / 2) (fun _ => r)
    have hKsub : K ⊆ Metric.closedBall (0 : Space) ε := fun v hv => by
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (sq_le_sq₀ (norm_nonneg v) hε.le).mp ?_
      rw [norm_sq_eq_sum_coords]
      have hc (j : Fin 3) : v j ^ 2 ≤ r ^ 2 := by
        have hj := hv j; nlinarith
      nlinarith [hc 0, hc 1, hc 2, sq_nonneg r, sq_nonneg ε]
    have hKcut : ∀ v ∈ K, (r / 2) * (1 - r) ^ 2 ≤ cutPairs v (box 1) := fun v hv => by
      rw [cutPairs_eq_two_mul_sdiff' hmb1 hbb1]
      let D : Set Space := cuboid ![0, r, r] ![r / 2, 1, 1]
      have hDsub : D ⊆ box 1 \ ((· + v) '' box 1) := fun x hx => by
        refine ⟨fun j => ?_, ?_⟩
        · fin_cases j
          · have hx0 := hx 0; simp only [Matrix.cons_val_zero] at hx0
            simp only [Fin.zero_eta, Pi.zero_apply, Pi.one_apply]; exact ⟨hx0.1, by linarith⟩
          · have hx1 := hx 1; simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hx1
            simp only [Fin.mk_one, Pi.zero_apply, Pi.one_apply]; exact ⟨by linarith, hx1.2⟩
          · have hx2 := hx 2; simp only [Matrix.cons_val] at hx2
            simp only [Fin.reduceFinMk, Pi.zero_apply, Pi.one_apply]; exact ⟨by linarith, hx2.2⟩
        · rintro ⟨y, hy, hyx⟩
          have h0 := congrFun (congrArg WithLp.ofLp hyx) 0
          have hy0 := (hy 0).1; have hv0 := (hv 0).1; have hx0 := (hx 0).2
          simp only [PiLp.add_apply, Pi.zero_apply] at h0 hy0
          simp only [Matrix.cons_val_zero] at hx0
          linarith
      have hDvol : volume.real D = (r / 2) * (1 - r) ^ 2 := by
        rw [volume_real_cuboid, Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero,
          max_eq_left (by linarith : 0 ≤ r / 2), max_eq_left (by linarith : 0 ≤ 1 - r)]
        ring
      have hle := measureReal_mono hDsub (vol_ne_top (hbb1.subset Set.sdiff_subset))
      rw [hDvol] at hle
      have hpos : 0 ≤ (r / 2) * (1 - r) ^ 2 := by positivity
      linarith
    have hKvol : 0 < volume.real K := by
      rw [volume_real_cuboid, Fin.prod_univ_three]
      simp only [show r - r / 2 = r / 2 by ring, max_eq_left (by linarith : 0 ≤ r / 2)]
      positivity
    have hle1 : ∫ v in K, cutPairs v (box 1) ≤ isoPairs ε (box 1) :=
      setIntegral_mono_set (integrableOn_cutPairs' ε hmb1 hbb1)
        (ae_of_all _ fun _ => measureReal_nonneg) (Eventually.of_forall hKsub)
    have hle2 : ((r / 2) * (1 - r) ^ 2) * volume.real K ≤ ∫ v in K, cutPairs v (box 1) := by
      have hconst : ∫ _ in K, ((r / 2) * (1 - r) ^ 2 : ℝ) =
          ((r / 2) * (1 - r) ^ 2) * volume.real K := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [← hconst]
      exact setIntegral_mono_on (integrableOn_const (vol_ne_top (isBounded_cuboid _ _)))
        ((integrableOn_cutPairs' ε hmb1 hbb1).mono_set hKsub) (measurableSet_cuboid _ _) hKcut
    have hpos : 0 < ((r / 2) * (1 - r) ^ 2) * volume.real K := by
      have : 0 < 1 - r := by linarith
      positivity
    linarith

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
  have hat {X : Set Space} (mX : MeasurableSet X) (bX : Bornology.IsBounded X) :=
    atRest_repairedAxisRegion' hε mX bX
  have hnb : IsRegionEntropy (neighbourPairs ε) := neighbourPairs_isRegionEntropy' ε
  have hcell : ∀ Γ, IsCellEntropyUpTo (repairedAxisRegion ε) ε (ENNReal.ofReal (36 * ε ^ 3)) Γ :=
    fun Γ =>
      { subadditive := fun A B _ => by
          conv_rhs => simp only [repairedAxisRegion, ENNReal.iInf_add, ENNReal.add_iInf]
          refine le_iInf₂ fun p hp => le_iInf₂ fun q hq => ?_
          have h1 : SameObservers (A ∪ B) (slice 0 (q.1 ∪ p.1) ∪ (q.2 ∪ p.2)) := fun e w hw => by
            rw [slice_zero_union]; simp only [meets_union, hq.2.2 e w hw, hp.2.2 e w hw]; tauto
          refine (iInf₂_le (f := fun (p : Set Space × Set (Fin 4 → ℝ)) _ =>
              ENNReal.ofReal (neighbourPairs ε p.1) + 6 * volume (near ε p.2))
            (q.1 ∪ p.1, q.2 ∪ p.2) ⟨hq.1.union hp.1, hq.2.1.union hp.2.1, h1⟩).trans ?_
          have h2 : ENNReal.ofReal (neighbourPairs ε (q.1 ∪ p.1)) ≤
              ENNReal.ofReal (neighbourPairs ε q.1) + ENNReal.ofReal (neighbourPairs ε p.1) := by
            rw [← ENNReal.ofReal_add (hnb.nonneg _ hq.1 hq.2.1) (hnb.nonneg _ hp.1 hp.2.1)]
            have h3 := hnb.strongSubadditive _ _ hq.1 hq.2.1 hp.1 hp.2.1
            have h4 := hnb.nonneg _ (hq.1.inter hp.1) (hq.2.1.subset inter_subset_left)
            exact ENNReal.ofReal_le_ofReal (by linarith)
          have h3 : volume (near ε (q.2 ∪ p.2)) ≤ volume (near ε q.2) + volume (near ε p.2) := by
            rw [near_union]; exact measure_union_le _ _
          calc _ ≤ ENNReal.ofReal (neighbourPairs ε q.1) + ENNReal.ofReal (neighbourPairs ε p.1) +
                6 * (volume (near ε q.2) + volume (near ε p.2)) := by gcongr
            _ = _ := by ring
        bending := fun X τ v hv hτ hedge => by
          have h0 := sameObservers_bend hv hτ hedge
          have h1 : ∀ p : Set Space × Set (Fin 4 → ℝ),
              (MeasurableSet p.1 ∧ Bornology.IsBounded p.1 ∧
                SameObservers (slice τ X) (slice 0 p.1 ∪ p.2)) ↔
              (MeasurableSet p.1 ∧ Bornology.IsBounded p.1 ∧
                SameObservers (slice 0 X) (slice 0 p.1 ∪ p.2)) := fun p =>
            and_congr_right fun _ => and_congr_right fun _ =>
              ⟨fun hB e w hw => (h0 e w hw).symm.trans (hB e w hw),
               fun hB e w hw => (h0 e w hw).trans (hB e w hw)⟩
          simp only [repairedAxisRegion, h1]
        cell_le := fun i η _ a A hA => by
          refine (iInf₂_le (f := fun (p : Set Space × Set (Fin 4 → ℝ)) _ =>
              ENNReal.ofReal (neighbourPairs ε p.1) + 6 * volume (near ε p.2))
            (∅, (· + a) '' (boostAlong i η '' A))
            ⟨MeasurableSet.empty, Bornology.isBounded_empty, fun e w _ => by simp [slice]⟩).trans ?_
          have h0 : neighbourPairs ε ∅ = 0 := by simp [neighbourPairs, cutPairs]
          rw [h0, ENNReal.ofReal_zero, zero_add]
          refine (mul_le_mul_right (volume_near_cell_le hε i η a hA) 6).trans_eq ?_
          rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by simp, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring }
  have hreg : IsRegionEntropy (atRest (repairedAxisRegion ε)) :=
    ⟨fun X mX bX => by rw [hat mX bX]; exact hnb.nonneg X mX bX,
     fun X Y mX bX mY bY => by
       rw [hat mX bX, hat mY bY, hat (mX.union mY) (bX.union bY),
         hat (mX.inter mY) (bX.subset inter_subset_left)]
       exact hnb.strongSubadditive X Y mX bX mY bY,
     fun X Y mX bX mY bY hd => by
       rw [hat mX bX, hat mY bY, hat (mX.union mY) (bX.union bY)]
       exact hnb.triangle X Y mX bX mY bY hd,
     fun a X mX bX => by
       rw [hat mX bX, hat (measurableSet_shift' a mX) (isBounded_shift' a bX)]
       exact hnb.shift a X mX bX⟩
  have hnull : NullInsensitive (atRest (repairedAxisRegion ε)) := fun X Y mX bX mY bY hXY => by
    rw [hat mX bX, hat mY bY]
    exact Finset.sum_congr rfl fun _ _ => cutPairs_nullInsensitive' _ X Y mX bX mY bY hXY
  have hshare : ShareFadesAcross (atRest (repairedAxisRegion ε)) ε 0 :=
    fun L i u v u' v' hL k1 k2 k3 => by
      have hb := slab_mem_blocks L i
      have h4 := neighbourPairs_shareFadesAcross hε L i u v u' v' hL k1 k2 k3
      rw [shared, slab_union] at h4 ⊢
      rwa [hat (measurableSet_of_mem_blocks (hb u v)) (isBounded_of_mem_blocks (hb u v)),
        hat (measurableSet_of_mem_blocks (hb u' v')) (isBounded_of_mem_blocks (hb u' v')),
        hat (measurableSet_of_mem_blocks (union_mem_blocks (hb u v) (hb u' v')))
          (isBounded_of_mem_blocks (union_mem_blocks (hb u v) (hb u' v')))]
  have hturn : SameInAllDirections (atRest (repairedAxisRegion ε)) := fun L σ => by
    have mb (M : Fin 3 → ℝ) : MeasurableSet (box M) := measurableSet_cuboid 0 M
    have bb (M : Fin 3 → ℝ) : Bornology.IsBounded (box M) := isBounded_cuboid 0 M
    rw [hat (mb (L ∘ σ)) (bb (L ∘ σ)), hat (mb L) (bb L)]
    exact neighbourPairs_sameInAllDirections hε L σ
  have hmono : ConvexMonotone (atRest (repairedAxisRegion ε)) :=
    fun A B hA hB mA bA mB bB hAB => by
      rw [hat mA bA, hat mB bB]
      exact neighbourPairs_convexMonotone ε A B hA hB mA bA mB bB hAB
  have hsf : HasSurfaceFactor (atRest (repairedAxisRegion ε)) ε := fun L hL => by
    refine (Asymptotics.isLittleO_zero _ _).congr' ?_ .rfl
    filter_upwards [eventually_le_smul hL ε] with t ht
    have mb : MeasurableSet (box (t • L)) := measurableSet_cuboid 0 (t • L)
    have bb : Bornology.IsBounded (box (t • L)) := isBounded_cuboid 0 (t • L)
    rw [hat mb bb]
    exact (sub_eq_zero.mpr (neighbourPairs_box hε ht)).symm
  have hblk : HasBlockSurfaceFactor (atRest (repairedAxisRegion ε)) ε :=
    block_has_surface_factor hreg.toIsBlockEntropy
      (wallBounded_atRest hcell hε ENNReal.ofReal_ne_top)
      (hshare.shareLittleAcross hreg.toIsBlockEntropy tendsto_const_nhds) hsf
  have htenCyl : Tendsto (perSquare (atRest (repairedAxisRegion ε)) (cyl R h)) atTop
      (𝓝 ((2 * Real.pi * R ^ 2 + 8 * R * h) * ε)) := by
    refine (cutPairs_cyl_tendsto hε hR hh).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [perSquare, hat (measurableSet_grown' ht (measurableSet_cyl R h))
      (isBounded_grown' t (isBounded_cyl hR hh))]
  have htenBall : Tendsto (perSquare (atRest (repairedAxisRegion ε)) (Metric.ball (0 : Space) R))
      atTop (𝓝 (6 * Real.pi * R ^ 2 * ε)) := by
    refine (cutPairs_ball_tendsto hε hR).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [perSquare, hat (measurableSet_grown' ht Metric.isOpen_ball.measurableSet)
      (isBounded_grown' t Metric.isBounded_ball)]
  have hnotrot : ¬ RotationInvariant (atRest (repairedAxisRegion ε)) := fun hrot => by
    have hball := ball_has_surface_factor_of_factor hreg hrot hnull hε hshare tendsto_const_nhds
      hblk hmono hR (0 : Space)
    have heq := tendsto_nhds_unique hball htenBall
    linarith [mul_lt_mul_of_pos_left (ballWallArea_lt_axisStaircase hR) hε]
  refine ⟨ENNReal.ofReal (36 * ε ^ 3), ENNReal.ofReal_ne_top, hcell, hreg, hnull, hshare, hturn,
    hmono, hblk, hnotrot, htenCyl, by nlinarith [cylWallArea_lt_axisStaircase hR hh],
    htenBall, by nlinarith [ballWallArea_lt_axisStaircase hR]⟩

assert_pure_kernel regPrismWallArea_smul
assert_pure_kernel cylWallArea_smul
assert_pure_kernel ballWallArea_smul
assert_pure_kernel cylWallArea_lt_axisStaircase
assert_pure_kernel ballWallArea_lt_axisStaircase

end PhysProof.Gravity.RoundBodySurfaceFactor
