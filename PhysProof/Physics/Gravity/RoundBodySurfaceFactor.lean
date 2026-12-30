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
  refine ⟨?_, by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [hx.2.1, hy.2.1],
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

private def swap02Iso : Space ≃ₗᵢ[ℝ] Space where
  toFun := fun x => WithLp.toLp 2 ![x 2, x 1, x 0]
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
    ring

private def swap01Iso : Space ≃ₗᵢ[ℝ] Space where
  toFun := fun x => WithLp.toLp 2 ![x 1, x 0, x 2]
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
    ring

private theorem cutPairs_cyl_tendsto {ε R h : ℝ} (hε : 0 < ε) (hR : 0 < R) (hh : 0 < h) :
    Tendsto (fun t : ℝ => neighbourPairs ε (grown t (cyl R h)) / t ^ 2) atTop
      (𝓝 ((2 * Real.pi * R ^ 2 + 8 * R * h) * ε)) := by
  let swap02 := swap02Iso
  let swap01 := swap01Iso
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
      ext j; fin_cases j <;> simp [swap02, swap02Iso]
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
      simp [swap02, swap02Iso, cyl]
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
      ext j; fin_cases j <;> simp [swap01, swap01Iso]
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

private theorem inner_eq_sum_coords (x y : Space) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private theorem inner_apply_two_eq {w : Space} {R : Space ≃ₗᵢ[ℝ] Space}
    (hR : R (EuclideanSpace.single 2 1) = w) (x : Space) :
    inner ℝ x w = (R.symm x) 2 := by
  rw [← hR, ← R.symm.inner_map_map, R.symm_apply_apply, inner_eq_sum_coords]
  simp

private theorem inner_orthoFrame_eq {w : Space} (hw : ‖w‖ = 1) (y : Fin 2 → ℝ) (z : ℝ) :
    inner ℝ (orthoFrame w (WithLp.toLp 2 ![y 0, y 1, z])) w = z := by
  rw [inner_apply_two_eq (orthoFrame_apply_two hw), (orthoFrame w).symm_apply_apply]
  rfl

private theorem volume_plane_zero {w : Space} (hw : ‖w‖ = 1) (d : ℝ) :
    volume {x : Space | inner ℝ x w = d} = 0 := by
  let R := orthoFrame w
  have hpre : {x : Space | inner ℝ x w = d} = R.symm ⁻¹' {y : Space | y 2 = d} := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, inner_apply_two_eq (orthoFrame_apply_two hw), R]
  have mPl : MeasurableSet {y : Space | y 2 = d} :=
    ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous.measurable
      (measurableSet_singleton d))
  rw [hpre, R.symm.measurePreserving.measure_preimage mPl.nullMeasurableSet]
  have hpre2 : {y : Space | y 2 = d} = spaceToProd2 ⁻¹' (({d} : Set ℝ) ×ˢ Set.univ) := by
    ext y
    simp only [mem_ofPred_eq, mem_preimage, mem_prod, mem_singleton_iff, mem_univ, and_true]
    rfl
  rw [hpre2, spaceToProd2_measurePreserving.measure_preimage
      ((measurableSet_singleton d).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.prod_prod, Real.volume_singleton, zero_mul]

private theorem volume_line2D_zero {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    volume {y : Fin 2 → ℝ | a * y 0 + b * y 1 = c} = 0 := by
  rcases hab with ha | hb
  · let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
    let S : Set (ℝ × (Fin 1 → ℝ)) := {p | a * p.1 + b * p.2 0 = c}
    have hc : Continuous (fun p : ℝ × (Fin 1 → ℝ) => a * p.1 + b * p.2 0) :=
      (continuous_const.mul continuous_fst).add
        (continuous_const.mul ((continuous_apply 0).comp continuous_snd))
    have mS : MeasurableSet S := hc.measurable (measurableSet_singleton c)
    have hpre : {y : Fin 2 → ℝ | a * y 0 + b * y 1 = c} = e ⁻¹' S := by
      ext y; rfl
    rw [hpre, hmp.measure_preimage mS.nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_apply_symm mS]
    refine (lintegral_congr fun z => ?_).trans lintegral_zero
    have hsec : (fun x : ℝ => (x, z)) ⁻¹' S = {(c - b * z 0) / a} := by
      ext x
      simp only [S, mem_preimage, mem_ofPred_eq, mem_singleton_iff]
      constructor
      · intro h; field_simp [ha]; linarith
      · intro h; rw [h]; field_simp [ha]; ring
    rw [hsec, Real.volume_singleton]
  · let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 1
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 1
    let S : Set (ℝ × (Fin 1 → ℝ)) := {p | a * p.2 0 + b * p.1 = c}
    have hc : Continuous (fun p : ℝ × (Fin 1 → ℝ) => a * p.2 0 + b * p.1) :=
      (continuous_const.mul ((continuous_apply 0).comp continuous_snd)).add
        (continuous_const.mul continuous_fst)
    have mS : MeasurableSet S := hc.measurable (measurableSet_singleton c)
    have hpre : {y : Fin 2 → ℝ | a * y 0 + b * y 1 = c} = e ⁻¹' S := by
      ext y; rfl
    rw [hpre, hmp.measure_preimage mS.nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_apply_symm mS]
    refine (lintegral_congr fun z => ?_).trans lintegral_zero
    have hsec : (fun x : ℝ => (x, z)) ⁻¹' S = {(c - a * z 0) / b} := by
      ext x
      simp only [S, mem_preimage, mem_ofPred_eq, mem_singleton_iff]
      constructor
      · intro h; field_simp [hb]; linarith
      · intro h; rw [h]; field_simp [hb]; ring
    rw [hsec, Real.volume_singleton]

private theorem facet2D_measure_eq_of_apply_two {m : ℕ} (u : Fin m → Space) (c : Fin m → ℝ)
    (i : Fin m) {R₁ R₂ : Space ≃ₗᵢ[ℝ] Space} (h₁ : R₁ (EuclideanSpace.single 2 1) = u i)
    (h₂ : R₂ (EuclideanSpace.single 2 1) = u i) :
    volume.real (facet2D u c i R₁) = volume.real (facet2D u c i R₂) := by
  let Q : Space ≃ₗᵢ[ℝ] Space := R₁.trans R₂.symm
  have hQe2 : Q (EuclideanSpace.single 2 1) = EuclideanSpace.single 2 1 := by
    simp [Q, h₁, ← h₂]
  have hQ2 (x : Space) : (Q x) 2 = x 2 := by
    have h1 := inner_apply_two_eq hQe2 (Q x)
    rw [Q.symm_apply_apply] at h1
    rw [← h1, inner_eq_sum_coords]
    simp
  have hQs2 (x : Space) : (Q.symm x) 2 = x 2 := by
    have h := hQ2 (Q.symm x); rw [Q.apply_symm_apply] at h; exact h.symm
  let lift (y : EuclideanSpace ℝ (Fin 2)) : Space := WithLp.toLp 2 ![y 0, y 1, 0]
  let proj (x : Space) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 0, x 1]
  have hlift_proj (x : Space) (hx : x 2 = 0) : lift (proj x) = x := by
    ext j; fin_cases j <;> simp [lift, proj, hx]
  let Q₂ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun y => proj (Q (lift y))
      invFun := fun y => proj (Q.symm (lift y))
      left_inv := fun y => by
        ext j
        have h0 : (Q (lift y)) 2 = 0 := by rw [hQ2]; rfl
        have h1 : lift (proj (Q (lift y))) = Q (lift y) := hlift_proj _ h0
        simp only [h1, Q.symm_apply_apply]
        fin_cases j <;> rfl
      right_inv := fun y => by
        ext j
        have h0 : (Q.symm (lift y)) 2 = 0 := by rw [hQs2]; rfl
        have h1 : lift (proj (Q.symm (lift y))) = Q.symm (lift y) := hlift_proj _ h0
        simp only [h1, Q.apply_symm_apply]
        fin_cases j <;> rfl
      map_add' := fun y₁ y₂ => by
        have hl : lift (y₁ + y₂) = lift y₁ + lift y₂ := by
          ext j; fin_cases j <;> simp [lift]
        ext j; fin_cases j <;> simp [proj, hl, Q.map_add]
      map_smul' := fun r y => by
        have hl : lift (r • y) = r • lift y := by
          ext j; fin_cases j <;> simp [lift]
        ext j; fin_cases j <;> simp [proj, hl, Q.map_smul]
      norm_map' := fun y => by
        change ‖proj (Q (lift y))‖ = ‖y‖
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        have h0 : (Q (lift y)) 2 = 0 := by rw [hQ2]; rfl
        have hsq : ‖Q (lift y)‖ ^ 2 = ‖lift y‖ ^ 2 := by rw [Q.norm_map]
        rw [norm_sq_eq_sum_coords, norm_sq_eq_sum_coords, h0] at hsq
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [proj, lift, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at hsq ⊢
        linarith }
  have hQlift (y : Fin 2 → ℝ) :
      R₁ (WithLp.toLp 2 ![y 0, y 1, c i]) =
        R₂ (WithLp.toLp 2 ![(Q₂ (WithLp.toLp 2 y)) 0, (Q₂ (WithLp.toLp 2 y)) 1, c i]) := by
    have hsplit : (WithLp.toLp 2 ![y 0, y 1, c i] : Space) =
        lift (WithLp.toLp 2 y) + c i • EuclideanSpace.single 2 1 := by
      ext j; fin_cases j <;> simp [lift]
    have hQeq : Q (WithLp.toLp 2 ![y 0, y 1, c i]) =
        WithLp.toLp 2 ![(Q₂ (WithLp.toLp 2 y)) 0, (Q₂ (WithLp.toLp 2 y)) 1, c i] := by
      rw [hsplit, Q.map_add, Q.map_smul, hQe2]
      have h0 : (Q (lift (WithLp.toLp 2 y))) 2 = 0 := by rw [hQ2]; rfl
      ext j; fin_cases j <;> simp [Q₂, proj, h0]
    calc R₁ (WithLp.toLp 2 ![y 0, y 1, c i])
        = R₂ (Q (WithLp.toLp 2 ![y 0, y 1, c i])) := by simp [Q]
      _ = _ := by rw [hQeq]
  have mF2 : MeasurableSet (facet2D u c i R₂) := by
    have heq : facet2D u c i R₂ =
        ⋂ j : Fin m, ⋂ (_ : j ≠ i),
          (fun y : Fin 2 → ℝ => inner ℝ (R₂ (WithLp.toLp 2 ![y 0, y 1, c i])) (u j)) ⁻¹' Iio (c j) := by
      ext y; simp [facet2D]
    rw [heq]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
    have hc : Continuous (fun y : Fin 2 → ℝ => (WithLp.toLp 2 ![y 0, y 1, c i] : Space)) := by
      have h1 : Continuous (fun y : Fin 2 → ℝ => ![y 0, y 1, c i]) := by
        refine continuous_pi fun k => ?_
        fin_cases k
        · exact continuous_apply 0
        · exact continuous_apply 1
        · exact continuous_const
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp h1
    exact ((R₂.continuous.comp hc).inner continuous_const).measurable measurableSet_Iio
  have hpre : facet2D u c i R₁ =
      (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹'
        (Q₂ ⁻¹' (WithLp.ofLp ⁻¹' facet2D u c i R₂)) := by
    ext y
    simp only [facet2D, mem_ofPred_eq, mem_preimage, hQlift]
  have hmp1 := PiLp.volume_preserving_toLp (Fin 2)
  have hmp2 := Q₂.measurePreserving
  have hmp3 := PiLp.volume_preserving_ofLp (Fin 2)
  have m1 : MeasurableSet (WithLp.ofLp ⁻¹' facet2D u c i R₂) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ)).measurable mF2
  have m2 : MeasurableSet (Q₂ ⁻¹' (WithLp.ofLp ⁻¹' facet2D u c i R₂)) :=
    Q₂.continuous.measurable m1
  rw [Measure.real, Measure.real, hpre, hmp1.measure_preimage m2.nullMeasurableSet,
    hmp2.measure_preimage m1.nullMeasurableSet, hmp3.measure_preimage mF2.nullMeasurableSet]

private theorem polySet_isOpen {m : ℕ} (u : Fin m → Space) (c : Fin m → ℝ) :
    IsOpen (polySet u c) := by
  have heq : polySet u c = ⋂ i : Fin m, (fun x : Space => inner ℝ x (u i)) ⁻¹' Iio (c i) := by
    ext x; simp [polySet]
  rw [heq]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Iio.preimage (continuous_id.inner continuous_const)

private theorem polySet_measurable {m : ℕ} (u : Fin m → Space) (c : Fin m → ℝ) :
    MeasurableSet (polySet u c) :=
  (polySet_isOpen u c).measurableSet

private theorem polySet_convex {m : ℕ} (u : Fin m → Space) (c : Fin m → ℝ) :
    Convex ℝ (polySet u c) := by
  intro x hx y hy a b ha hb hab i
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy i
  · have h1 : a * inner ℝ x (u i) < a * c i := mul_lt_mul_of_pos_left (hx i) ha'
    have h2 : b * inner ℝ y (u i) ≤ b * c i := mul_le_mul_of_nonneg_left (hy i).le hb
    have h3 : a * c i + b * c i = c i := by rw [← add_mul, hab, one_mul]
    linarith

private theorem facet2D_isOpen {m : ℕ} (u : Fin m → Space) (c : Fin m → ℝ) (i : Fin m)
    (R : Space ≃ₗᵢ[ℝ] Space) : IsOpen (facet2D u c i R) := by
  have heq : facet2D u c i R =
      ⋂ j : Fin m, ⋂ (_ : j ≠ i),
        (fun y : Fin 2 → ℝ => inner ℝ (R (WithLp.toLp 2 ![y 0, y 1, c i])) (u j)) ⁻¹' Iio (c j) := by
    ext y; simp [facet2D]
  rw [heq]
  refine isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ => ?_
  have hc : Continuous (fun y : Fin 2 → ℝ => (WithLp.toLp 2 ![y 0, y 1, c i] : Space)) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun k => ?_)
    fin_cases k
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_const
  exact isOpen_Iio.preimage ((R.continuous.comp hc).inner continuous_const)

private theorem facet2D_push_inward {m : ℕ} {u : Fin m → Space} {c : Fin m → ℝ}
    (hu : ∀ k, ‖u k‖ = 1) {i : Fin m} {R : Space ≃ₗᵢ[ℝ] Space}
    (hR : R (EuclideanSpace.single 2 1) = u i) {y : Fin 2 → ℝ} (hy : y ∈ facet2D u c i R) :
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ, R (WithLp.toLp 2 ![y 0, y 1, c i - t]) ∈ polySet u c := by
  let x₀ := R (WithLp.toLp 2 ![y 0, y 1, c i])
  have hdiff : ∀ j : Fin m, 0 < if j = i then 1 else c j - inner ℝ x₀ (u j) := fun j => by
    split_ifs with hji
    · exact one_pos
    · exact sub_pos.mpr (hy j hji)
  have hex : ∃ δ > 0, ∀ j : Fin m, j ≠ i → δ < c j - inner ℝ x₀ (u j) := by
    by_cases hne : (Finset.univ.erase i).Nonempty
    · let δ := (Finset.univ.erase i).inf' hne (fun j => c j - inner ℝ x₀ (u j)) / 2
      have hδ0 : 0 < δ := by
        apply div_pos _ two_pos
        rw [Finset.lt_inf'_iff]
        intro j hj
        exact sub_pos.mpr (hy j (Finset.ne_of_mem_erase hj))
      refine ⟨δ, hδ0, fun j hji => ?_⟩
      have hle := Finset.inf'_le (fun j => c j - inner ℝ x₀ (u j))
        (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      dsimp only [δ] at hδ0 ⊢
      linarith
    · refine ⟨1, one_pos, fun j hji => ?_⟩
      exact absurd ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩ hne
  obtain ⟨δ, hδ0, hδ⟩ := hex
  refine ⟨δ, hδ0, fun t ht j => ?_⟩
  have hshift : R (WithLp.toLp 2 ![y 0, y 1, c i - t]) = x₀ - t • u i := by
    have h1 : (WithLp.toLp 2 ![y 0, y 1, c i - t] : Space) =
        WithLp.toLp 2 ![y 0, y 1, c i] - t • EuclideanSpace.single 2 1 := by
      ext k; fin_cases k <;> simp
    rw [h1, R.map_sub, R.map_smul, hR]
  rw [hshift, inner_sub_left, inner_smul_left, conj_trivial]
  by_cases hji : j = i
  · subst hji
    have hx₀i : inner ℝ x₀ (u j) = c j := by
      rw [inner_apply_two_eq hR, R.symm_apply_apply]; rfl
    have hui : inner ℝ (u j) (u j) = 1 := by
      rw [real_inner_self_eq_norm_sq, hu j, one_pow]
    rw [hx₀i, hui, mul_one]; linarith [ht.1]
  · have hcs : |inner ℝ (u i) (u j)| ≤ 1 := by
      simpa [hu i, hu j] using abs_real_inner_le_norm (u i) (u j)
    have hle : -1 ≤ inner ℝ (u i) (u j) := (abs_le.mp hcs).1
    have hlt := hδ j hji
    nlinarith [ht.1, ht.2]

private theorem facet2D_mem_closure {m : ℕ} {u : Fin m → Space} {c : Fin m → ℝ}
    (hu : ∀ k, ‖u k‖ = 1) {i : Fin m} {R : Space ≃ₗᵢ[ℝ] Space}
    (hR : R (EuclideanSpace.single 2 1) = u i) {y : Fin 2 → ℝ} (hy : y ∈ facet2D u c i R) :
    R (WithLp.toLp 2 ![y 0, y 1, c i]) ∈ closure (polySet u c) := by
  obtain ⟨δ, hδ0, hpush⟩ := facet2D_push_inward hu hR hy
  rw [Metric.mem_closure_iff]
  intro r hr
  set t := min (δ / 2) (r / 2)
  have ht0 : 0 < t := lt_min (by linarith) (by linarith)
  have htδ : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨R (WithLp.toLp 2 ![y 0, y 1, c i - t]), hpush t ⟨ht0, htδ⟩, ?_⟩
  rw [R.dist_map, dist_eq_norm]
  have hsub : (WithLp.toLp 2 ![y 0, y 1, c i] : Space) - WithLp.toLp 2 ![y 0, y 1, c i - t] =
      t • EuclideanSpace.single 2 1 := by
    ext k; fin_cases k <;> simp
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
  have hn1 : ‖(EuclideanSpace.single 2 (1 : ℝ) : Space)‖ = 1 := by simp
  rw [hn1, mul_one]
  exact lt_of_le_of_lt (min_le_right _ _) (by linarith)

private theorem facet2D_isBounded {m : ℕ} {u : Fin m → Space} {c : Fin m → ℝ}
    (hu : ∀ k, ‖u k‖ = 1) (hbdd : Bornology.IsBounded (polySet u c)) (i : Fin m)
    {R : Space ≃ₗᵢ[ℝ] Space} (hR : R (EuclideanSpace.single 2 1) = u i) :
    Bornology.IsBounded (facet2D u c i R) := by
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hbdd
  have hcl : closure (polySet u c) ⊆ Metric.closedBall 0 M :=
    closure_minimal hM Metric.isClosed_closedBall
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨M, fun y hy => ?_⟩
  have h1 := hcl (facet2D_mem_closure hu hR hy)
  rw [Metric.mem_closedBall, dist_zero_right, R.norm_map] at h1
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (norm_nonneg _ |>.trans h1)]
  intro k
  have hk : ‖(WithLp.toLp 2 ![y 0, y 1, c i] : Space) k.castSucc‖ ≤
      ‖(WithLp.toLp 2 ![y 0, y 1, c i] : Space)‖ := PiLp.norm_apply_le _ _
  fin_cases k
  · exact hk.trans h1
  · exact hk.trans h1

private theorem polyWallArea_eq_zero_of_empty {m : ℕ} {u : Fin m → Space} {c : Fin m → ℝ}
    (hu : ∀ k, ‖u k‖ = 1) (hemp : polySet u c = ∅) :
    polyWallArea u c = 0 := by
  rw [polyWallArea]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hf : facet2D u c i (orthoFrame (u i)) = ∅ := by
    ext y
    simp only [mem_empty_iff_false, iff_false]
    intro hy
    obtain ⟨δ, hδ0, hpush⟩ := facet2D_push_inward hu (orthoFrame_apply_two (hu i)) hy
    have hmem := hpush (δ / 2) ⟨by linarith, by linarith⟩
    rw [hemp] at hmem
    exact hmem
  rw [hf, measureReal_empty]

private theorem polyWallArea_eq_of_polySet_eq {m₁ m₂ : ℕ} {u₁ : Fin m₁ → Space} {c₁ : Fin m₁ → ℝ}
    {u₂ : Fin m₂ → Space} {c₂ : Fin m₂ → ℝ} (hu₁ : ∀ i, ‖u₁ i‖ = 1) (hinj₁ : Function.Injective u₁)
    (hu₂ : ∀ j, ‖u₂ j‖ = 1) (hinj₂ : Function.Injective u₂)
    (heq : polySet u₁ c₁ = polySet u₂ c₂) :
    polyWallArea u₁ c₁ = polyWallArea u₂ c₂ := by
  classical
  have hmatch : ∀ {k₁ k₂ : ℕ} {a₁ : Fin k₁ → Space} {d₁ : Fin k₁ → ℝ}
      {a₂ : Fin k₂ → Space} {d₂ : Fin k₂ → ℝ},
      (∀ i, ‖a₁ i‖ = 1) → (∀ j, ‖a₂ j‖ = 1) → Function.Injective a₂ →
      polySet a₁ d₁ = polySet a₂ d₂ →
      ∀ (i : Fin k₁) (y : Fin 2 → ℝ), y ∈ facet2D a₁ d₁ i (orthoFrame (a₁ i)) →
      ∃ j : Fin k₂, a₂ j = a₁ i ∧ d₂ j = d₁ i ∧ y ∈ facet2D a₂ d₂ j (orthoFrame (a₂ j)) := by
    intro k₁ k₂ a₁ d₁ a₂ d₂ ha₁ ha₂ ha₂inj hpeq i y hy
    let R := orthoFrame (a₁ i)
    have hR : R (EuclideanSpace.single 2 1) = a₁ i := orthoFrame_apply_two (ha₁ i)
    let p := R (WithLp.toLp 2 ![y 0, y 1, d₁ i])
    have hpi : inner ℝ p (a₁ i) = d₁ i := inner_orthoFrame_eq (ha₁ i) y (d₁ i)
    have hball_ex : ∃ r > 0, ∀ x ∈ Metric.ball p r, ∀ i' ≠ i, inner ℝ x (a₁ i') < d₁ i' := by
      by_cases hne : (Finset.univ.erase i).Nonempty
      · let r := (Finset.univ.erase i).inf' hne (fun i' => d₁ i' - inner ℝ p (a₁ i'))
        have hr0 : 0 < r := by
          rw [Finset.lt_inf'_iff]; intro i' hi'
          exact sub_pos.mpr (hy i' (Finset.ne_of_mem_erase hi'))
        refine ⟨r, hr0, fun x hx i' hi' => ?_⟩
        have hle := Finset.inf'_le (fun i' => d₁ i' - inner ℝ p (a₁ i'))
          (Finset.mem_erase.mpr ⟨hi', Finset.mem_univ i'⟩)
        have hcs : inner ℝ (x - p) (a₁ i') ≤ ‖x - p‖ := by
          simpa [ha₁ i'] using real_inner_le_norm (x - p) (a₁ i')
        rw [inner_sub_left] at hcs
        rw [Metric.mem_ball, dist_eq_norm] at hx
        linarith
      · refine ⟨1, one_pos, fun _ _ i' hi' => ?_⟩
        exact absurd ⟨i', Finset.mem_erase.mpr ⟨hi', Finset.mem_univ i'⟩⟩ hne
    obtain ⟨r, hr0, hball⟩ := hball_ex
    have hinP : ∀ v : Space, ‖v‖ < r → inner ℝ v (a₁ i) < 0 → p + v ∈ polySet a₂ d₂ := fun v hv1 hv2 => by
      rw [← hpeq]
      intro i'
      by_cases hi' : i' = i
      · subst hi'; rw [inner_add_left, hpi]; linarith
      · exact hball (p + v) (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv1) i' hi'
    have huniq_eq : ∀ j : Fin k₂, d₂ j ≤ inner ℝ p (a₂ j) → a₂ j = a₁ i ∧ d₂ j = d₁ i := fun j hj => by
      have hneg : ∀ v : Space, ‖v‖ < r → inner ℝ v (a₁ i) < 0 → inner ℝ v (a₂ j) < 0 := fun v hv1 hv2 => by
        have hm := hinP v hv1 hv2 j
        rw [inner_add_left] at hm
        linarith
      set α := inner ℝ (a₂ j) (a₁ i)
      let w := a₂ j - α • a₁ i
      have hwi : inner ℝ w (a₁ i) = 0 := by
        simp only [w, inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
          ha₁ i, one_pow, mul_one, α, sub_self]
      have hwj : inner ℝ w (a₂ j) = ‖w‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        have h1 : inner ℝ w (a₂ j) - inner ℝ w w = inner ℝ w (α • a₁ i) := by
          rw [← inner_sub_right]; simp [w]
        rw [inner_smul_right, hwi, mul_zero] at h1
        linarith
      have hw0 : w = 0 := by
        by_contra hne
        have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hne
        set t := min (r / (4 * ‖w‖)) 1
        have ht0 : 0 < t := lt_min (by positivity) one_pos
        have htw : t * ‖w‖ ≤ r / 4 := by
          have h1 := mul_le_mul_of_nonneg_right (min_le_left (r / (4 * ‖w‖)) 1) hwn.le
          have h2 : r / (4 * ‖w‖) * ‖w‖ = r / 4 := by field_simp [hwn.ne']
          linarith
        set δ := min (r / 4) (t * ‖w‖ ^ 2 / (2 * (|α| + 1)))
        have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
        let v := t • w - δ • a₁ i
        have hvn : ‖v‖ < r := by
          calc ‖t • w - δ • a₁ i‖ ≤ ‖t • w‖ + ‖δ • a₁ i‖ := norm_sub_le _ _
            _ = t * ‖w‖ + δ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht0,
                abs_of_pos hδ0, ha₁ i, mul_one]
            _ ≤ r / 4 + r / 4 := add_le_add htw (min_le_left _ _)
            _ < r := by linarith
        have hvi : inner ℝ v (a₁ i) < 0 := by
          simp only [v, inner_sub_left, inner_smul_left, conj_trivial, hwi,
            real_inner_self_eq_norm_sq, ha₁ i, one_pow, mul_zero, mul_one, zero_sub]
          linarith
        have hvj : 0 < inner ℝ v (a₂ j) := by
          have h1 : inner ℝ v (a₂ j) = t * ‖w‖ ^ 2 - δ * α := by
            simp only [v, inner_sub_left, inner_smul_left, conj_trivial, hwj,
              real_inner_comm (a₁ i) (a₂ j), α]
          have h2 : δ * |α| ≤ δ * (|α| + 1) := by nlinarith
          have h3 : δ * (|α| + 1) ≤ t * ‖w‖ ^ 2 / 2 := by
            have := mul_le_mul_of_nonneg_right (min_le_right (r / 4) (t * ‖w‖ ^ 2 / (2 * (|α| + 1))))
              (show 0 ≤ |α| + 1 by positivity)
            have h4 : t * ‖w‖ ^ 2 / (2 * (|α| + 1)) * (|α| + 1) = t * ‖w‖ ^ 2 / 2 := by
              field_simp
            linarith
          have h4 : δ * α ≤ δ * |α| := mul_le_mul_of_nonneg_left (le_abs_self α) hδ0.le
          have h5 : 0 < t * ‖w‖ ^ 2 := by positivity
          linarith
        exact absurd (hneg v hvn hvi) (not_lt.mpr hvj.le)
      have haeq : a₂ j = α • a₁ i := sub_eq_zero.mp hw0
      have hαsq : |α| = 1 := by
        have h1 : ‖a₂ j‖ = |α| * ‖a₁ i‖ := by rw [haeq, norm_smul, Real.norm_eq_abs]
        rw [ha₂ j, ha₁ i, mul_one] at h1; exact h1.symm
      have hαpos : 0 < α := by
        have h1 := hneg (-(r / 2) • a₁ i)
          (by rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith), ha₁ i, mul_one]; linarith)
          (by rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, ha₁ i, one_pow, mul_one]; linarith)
        rw [inner_smul_left, conj_trivial, real_inner_comm, show inner ℝ (a₂ j) (a₁ i) = α from rfl] at h1
        nlinarith
      have hα1 : α = 1 := by rwa [abs_of_pos hαpos] at hαsq
      have hu_eq : a₂ j = a₁ i := by rw [haeq, hα1, one_smul]
      refine ⟨hu_eq, le_antisymm ?_ ?_⟩
      · rwa [hu_eq, hpi] at hj
      · by_contra! hlt
        set s := min (r / 2) ((d₁ i - d₂ j) / 2)
        have hs0 : 0 < s := lt_min (by linarith) (by linarith)
        have hm := hinP ((-s) • a₁ i)
          (by rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hs0, ha₁ i, mul_one]
              exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
          (by rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, ha₁ i, one_pow, mul_one]
              linarith) j
        rw [inner_add_left, hu_eq, hpi, inner_smul_left, conj_trivial,
          real_inner_self_eq_norm_sq, ha₁ i, one_pow, mul_one] at hm
        have hs2 : s ≤ (d₁ i - d₂ j) / 2 := min_le_right _ _
        linarith
    have hpnot : p ∉ polySet a₂ d₂ := by
      rw [← hpeq]; intro hp; exact lt_irrefl (d₁ i) (hpi ▸ hp i)
    simp only [polySet, mem_ofPred_eq, not_forall, not_lt] at hpnot
    obtain ⟨j, hj⟩ := hpnot
    obtain ⟨huj, hdj⟩ := huniq_eq j hj
    refine ⟨j, huj, hdj, fun k hkj => ?_⟩
    by_contra! hk
    rw [huj, hdj] at hk
    obtain ⟨huk, _⟩ := huniq_eq k hk
    exact hkj (ha₂inj (huk.trans huj.symm))
  let S₁ : Finset (Fin m₁) := Finset.univ.filter fun i => (facet2D u₁ c₁ i (orthoFrame (u₁ i))).Nonempty
  let S₂ : Finset (Fin m₂) := Finset.univ.filter fun j => (facet2D u₂ c₂ j (orthoFrame (u₂ j))).Nonempty
  have hsum₁ : polyWallArea u₁ c₁ = ∑ i ∈ S₁, volume.real (facet2D u₁ c₁ i (orthoFrame (u₁ i))) := by
    rw [polyWallArea, ← Finset.sum_subset (Finset.filter_subset
      (fun i => (facet2D u₁ c₁ i (orthoFrame (u₁ i))).Nonempty) Finset.univ)]
    intro i _ hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.not_nonempty_iff_eq_empty] at hi
    rw [hi, measureReal_empty]
  have hsum₂ : polyWallArea u₂ c₂ = ∑ j ∈ S₂, volume.real (facet2D u₂ c₂ j (orthoFrame (u₂ j))) := by
    rw [polyWallArea, ← Finset.sum_subset (Finset.filter_subset
      (fun j => (facet2D u₂ c₂ j (orthoFrame (u₂ j))).Nonempty) Finset.univ)]
    intro j _ hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.not_nonempty_iff_eq_empty] at hj
    rw [hj, measureReal_empty]
  rw [hsum₁, hsum₂]
  have hbij : ∀ i ∈ S₁, ∃ j ∈ S₂, u₂ j = u₁ i ∧ c₂ j = c₁ i ∧
      facet2D u₁ c₁ i (orthoFrame (u₁ i)) = facet2D u₂ c₂ j (orthoFrame (u₂ j)) := by
    intro i hi
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨y₀, hy₀⟩ := hi
    obtain ⟨j, huj, hdj, hy₀'⟩ := hmatch hu₁ hu₂ hinj₂ heq i y₀ hy₀
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨y₀, hy₀'⟩⟩, huj, hdj, ?_⟩
    ext y
    constructor
    · intro hy
      obtain ⟨j', huj', _, hy'⟩ := hmatch hu₁ hu₂ hinj₂ heq i y hy
      have hjj' : j' = j := hinj₂ (huj'.trans huj.symm)
      rwa [← hjj']
    · intro hy
      obtain ⟨i', hui', _, hy'⟩ := hmatch hu₂ hu₁ hinj₁ heq.symm j y hy
      have hii' : i' = i := hinj₁ (hui'.trans huj)
      rwa [← hii']
  refine Finset.sum_bij (fun i hi => (hbij i hi).choose)
    (fun i hi => (hbij i hi).choose_spec.1)
    (fun i₁ hi₁ i₂ hi₂ heq' => by
      have h1 := (hbij i₁ hi₁).choose_spec.2.1
      have h2 := (hbij i₂ hi₂).choose_spec.2.1
      rw [heq'] at h1
      exact hinj₁ (h1.symm.trans h2))
    (fun j hj => by
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨y₀, hy₀⟩ := hj
      obtain ⟨i, hui, _, hy₀'⟩ := hmatch hu₂ hu₁ hinj₁ heq.symm j y₀ hy₀
      have hiS₁ : i ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨y₀, hy₀'⟩⟩
      refine ⟨i, hiS₁, hinj₂ ?_⟩
      exact (hbij i hiS₁).choose_spec.2.1.trans hui)
    (fun i hi => congrArg volume.real (hbij i hi).choose_spec.2.2.2)

private theorem shared_mono_region' {s : Set Space → ℝ} (hs : IsRegionEntropy s)
    {A A' B B' : Set Space} (mA : MeasurableSet A) (bA : Bornology.IsBounded A)
    (mA' : MeasurableSet A') (bA' : Bornology.IsBounded A')
    (mB : MeasurableSet B) (bB : Bornology.IsBounded B)
    (mB' : MeasurableSet B') (bB' : Bornology.IsBounded B')
    (hAA' : A ⊆ A') (hBB' : B ⊆ B') (hdisj : Disjoint A' B') :
    s A + s B - s (A ∪ B) ≤ s A' + s B' - s (A' ∪ B') := by
  have h1 := hs.strongSubadditive (A ∪ B) A' (mA.union mB) (bA.union bB) mA' bA'
  have h2 := hs.strongSubadditive (A' ∪ B) B' (mA'.union mB) (bA'.union bB) mB' bB'
  have hu1 : (A ∪ B) ∪ A' = A' ∪ B := by
    ext x; simp only [mem_union]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl (hAA' h)
      · exact Or.inr h
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
  have hi1 : (A ∪ B) ∩ A' = A := by
    ext x; simp only [mem_inter_iff, mem_union]
    exact ⟨fun ⟨h, h'⟩ => h.elim id fun hb => False.elim (hdisj.le_bot ⟨h', hBB' hb⟩),
      fun h => ⟨Or.inl h, hAA' h⟩⟩
  have hu2 : (A' ∪ B) ∪ B' = A' ∪ B' := by
    ext x; simp only [mem_union]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (hBB' h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
  have hi2 : (A' ∪ B) ∩ B' = B := by
    ext x; simp only [mem_inter_iff, mem_union]
    exact ⟨fun ⟨h, h'⟩ => h.elim (fun ha => False.elim (hdisj.le_bot ⟨ha, h'⟩)) id,
      fun h => ⟨Or.inr h, hBB' h⟩⟩
  rw [hu1, hi1] at h1
  rw [hu2, hi2] at h2
  linarith

private theorem perSquare_shared_gap_tendsto {s : Set Space → ℝ} {ε : ℝ} {η : ℝ → ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s)
    (hshare : ShareFadesAcross s ε η) (hη : Tendsto η atTop (𝓝 0))
    {U V : Set Space} (mU : MeasurableSet U) (bU : Bornology.IsBounded U)
    (mV : MeasurableSet V) (bV : Bornology.IsBounded V)
    {w : Space} (hw : ‖w‖ = 1) {a b : ℝ} (hab : a < b)
    (hU : ∀ x ∈ U, inner ℝ x w < a) (hV : ∀ y ∈ V, b ≤ inner ℝ y w) :
    Tendsto (fun t => perSquare s U t + perSquare s V t - perSquare s (U ∪ V) t)
      atTop (𝓝 0) := by
  let R := orthoFrame w
  have hR : R (EuclideanSpace.single 2 1) = w := orthoFrame_apply_two hw
  let U' := R.symm '' U
  let V' := R.symm '' V
  have mU' : MeasurableSet U' := measurableSet_image_iso' R.symm mU
  have bU' : Bornology.IsBounded U' := isBounded_image_iso' R.symm bU
  have mV' : MeasurableSet V' := measurableSet_image_iso' R.symm mV
  have bV' : Bornology.IsBounded V' := isBounded_image_iso' R.symm bV
  obtain ⟨M₀, hM₀⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp (bU'.union bV')
  set M := max M₀ 0 + 1
  have hM0 : 0 < M := by positivity
  have hcoord : ∀ x ∈ U' ∪ V', ∀ j : Fin 3, -M < x j ∧ x j < M := fun x hx j => by
    have h1 := hM₀ hx
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 : |x j| ≤ M₀ :=
      le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j) h1
    rw [abs_le] at h2
    have hlt : M₀ < M := lt_of_le_of_lt (le_max_left _ _) (by linarith)
    exact ⟨by linarith, by linarith⟩
  let a₀ := min (-M) (a - 1)
  let b₀ := max M (b + 1)
  let L : Fin 3 → ℝ := fun _ => 2 * M
  let p : Space := WithLp.toLp 2 ![M, M, 0]
  have hUp : (· + p) '' U' ⊆ slab L 2 (Ico a₀ a) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, fun j hj => ?_⟩
    · simp only [p, PiLp.add_apply, Matrix.cons_val, add_zero, mem_Ico]
      refine ⟨(min_le_left _ _).trans (hcoord x (Or.inl hx) 2).1.le, ?_⟩
      obtain ⟨z, hz, rfl⟩ := hx
      rw [← inner_apply_two_eq hR]
      exact hU z hz
    · have hc := hcoord x (Or.inl hx) j
      fin_cases j
      · change -M < x 0 ∧ x 0 < M at hc
        simp only [p, L, Fin.zero_eta, PiLp.add_apply, Matrix.cons_val_zero]
        exact ⟨by linarith, by linarith⟩
      · change -M < x 1 ∧ x 1 < M at hc
        simp only [p, L, Fin.mk_one, PiLp.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact ⟨by linarith, by linarith⟩
      · exact absurd rfl hj
  have hVp : (· + p) '' V' ⊆ slab L 2 (Ico b b₀) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, fun j hj => ?_⟩
    · simp only [p, PiLp.add_apply, Matrix.cons_val, add_zero, mem_Ico]
      refine ⟨?_, (hcoord x (Or.inr hx) 2).2.trans_le (le_max_left _ _)⟩
      obtain ⟨z, hz, rfl⟩ := hx
      rw [← inner_apply_two_eq hR]
      exact hV z hz
    · have hc := hcoord x (Or.inr hx) j
      fin_cases j
      · change -M < x 0 ∧ x 0 < M at hc
        simp only [p, L, Fin.zero_eta, PiLp.add_apply, Matrix.cons_val_zero]
        exact ⟨by linarith, by linarith⟩
      · change -M < x 1 ∧ x 1 < M at hc
        simp only [p, L, Fin.mk_one, PiLp.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact ⟨by linarith, by linarith⟩
      · exact absurd rfl hj
  have hlit := hshare.shareLittleAcross hs.toIsBlockEntropy hη L 2 a₀ a b b₀
    (fun _ _ => by positivity) (lt_of_le_of_lt (min_le_right _ _) (by linarith)) hab
    (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  have hhi : Tendsto (fun t => shared s (t • L) 2 (t * a₀) (t * a) (t * b) (t * b₀) / t ^ 2)
      atTop (𝓝 0) := hlit.tendsto_div_nhds_zero
  refine squeeze_zero' ?_ ?_ hhi
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have hdisj : Disjoint (grown t U) (grown t V) := Set.disjoint_left.mpr fun x hxU hxV => by
      obtain ⟨u, hu, rfl⟩ := hxU
      obtain ⟨v, hv, heq⟩ := hxV
      have huveq : u = v := smul_right_injective Space ht.ne' heq.symm
      subst huveq
      linarith [hU u hu, hV u hv]
    have hss := hs.strongSubadditive (grown t U) (grown t V) (measurableSet_grown' ht mU)
      (isBounded_grown' t bU) (measurableSet_grown' ht mV) (isBounded_grown' t bV)
    rw [← grown_union, hdisj.inter_eq] at hss
    have h0 := hs.nonneg ∅ MeasurableSet.empty Bornology.isBounded_empty
    simp only [perSquare]
    rw [← add_div, ← sub_div]
    exact div_nonneg (by linarith) (sq_nonneg t)
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have hdisjS : Disjoint (slab (t • L) 2 (Ico (t * a₀) (t * a)))
        (slab (t • L) 2 (Ico (t * b) (t * b₀))) := Set.disjoint_left.mpr fun x h1 h2 => by
      linarith [h1.1.2, h2.1.1, mul_lt_mul_of_pos_left hab ht]
    have hgrow_slab (u v : ℝ) :
        grown t (slab L 2 (Ico u v)) = slab (t • L) 2 (Ico (t * u) (t * v)) := by
      ext x
      constructor
      · rintro ⟨y, ⟨hy2, hyo⟩, rfl⟩
        refine ⟨⟨mul_le_mul_of_nonneg_left hy2.1 ht.le, mul_lt_mul_of_pos_left hy2.2 ht⟩, fun j hj => ?_⟩
        simp only [PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]
        exact ⟨mul_nonneg ht.le (hyo j hj).1, mul_lt_mul_of_pos_left (hyo j hj).2 ht⟩
      · rintro ⟨hx2, hxo⟩
        refine ⟨t⁻¹ • x, ⟨?_, fun j hj => ?_⟩, smul_inv_smul₀ ht.ne' x⟩
        · simp only [PiLp.smul_apply, smul_eq_mul, mem_Ico]
          exact ⟨(le_inv_mul_iff₀ ht).mpr hx2.1, (inv_mul_lt_iff₀ ht).mpr hx2.2⟩
        · simp only [PiLp.smul_apply, smul_eq_mul]
          exact ⟨mul_nonneg (inv_nonneg.mpr ht.le) (hxo j hj).1,
            (inv_mul_lt_iff₀ ht).mpr (by simpa [Pi.smul_apply, smul_eq_mul] using (hxo j hj).2)⟩
    have hSubU : grown t ((· + p) '' U') ⊆ slab (t • L) 2 (Ico (t * a₀) (t * a)) := by
      rw [← hgrow_slab]; exact image_mono hUp
    have hSubV : grown t ((· + p) '' V') ⊆ slab (t • L) 2 (Ico (t * b) (t * b₀)) := by
      rw [← hgrow_slab]; exact image_mono hVp
    have hmono := shared_mono_region' hs
      (measurableSet_grown' ht (measurableSet_shift' p mU'))
      (isBounded_grown' t (isBounded_shift' p bU'))
      (measurableSet_of_mem_blocks (slab_mem_blocks (t • L) 2 (t * a₀) (t * a)))
      (isBounded_of_mem_blocks (slab_mem_blocks (t • L) 2 (t * a₀) (t * a)))
      (measurableSet_grown' ht (measurableSet_shift' p mV'))
      (isBounded_grown' t (isBounded_shift' p bV'))
      (measurableSet_of_mem_blocks (slab_mem_blocks (t • L) 2 (t * b) (t * b₀)))
      (isBounded_of_mem_blocks (slab_mem_blocks (t • L) 2 (t * b) (t * b₀)))
      hSubU hSubV hdisjS
    have hEq (X : Set Space) (mX : MeasurableSet X) (bX : Bornology.IsBounded X) :
        s (grown t ((· + p) '' (R.symm '' X))) = s (grown t X) := by
      rw [grown_shift, grown_image_iso', hs.shift _ _
        (measurableSet_image_iso' R.symm (measurableSet_grown' ht mX))
        (isBounded_image_iso' R.symm (isBounded_grown' t bX)),
        hrot R.symm _ (measurableSet_grown' ht mX) (isBounded_grown' t bX)]
    rw [← grown_union, ← image_union, ← image_union,
      hEq U mU bU, hEq V mV bV, hEq (U ∪ V) (mU.union mV) (bU.union bV)] at hmono
    rw [shared, slab_union]
    simp only [perSquare]
    rw [← add_div, ← sub_div]
    exact div_le_div_of_nonneg_right hmono (sq_nonneg t)

private theorem perSquare_iUnion_separated {s : Set Space → ℝ} {ε σ : ℝ} {η : ℝ → ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s)
    (hshare : ShareFadesAcross s ε η) (hη : Tendsto η atTop (𝓝 0))
    (hblk : HasBlockSurfaceFactor s σ) {k : ℕ} (A : Fin k → Set Space)
    (mA : ∀ i, MeasurableSet (A i)) (bA : ∀ i, Bornology.IsBounded (A i))
    (hsep : ∀ i : Fin k, ∃ (w : Space) (a b : ℝ), ‖w‖ = 1 ∧ a < b ∧
      (∀ x ∈ A i, b ≤ inner ℝ x w) ∧ (∀ j ≠ i, ∀ y ∈ A j, inner ℝ y w < a)) :
    Tendsto (fun t => perSquare s (⋃ i : Fin k, A i) t - ∑ i : Fin k, perSquare s (A i) t)
      atTop (𝓝 0) := by
  induction k with
  | zero =>
    have hu : (⋃ i : Fin 0, A i) = ∅ := by simp
    rw [hu]
    simpa [Finset.sum_empty, sub_zero, blockWallArea_empty, mul_zero] using
      tendsto_div_sq_of_hasBlockSurfaceFactor hblk empty_mem_blocks
  | succ k ih =>
    have hu : (⋃ i : Fin (k + 1), A i) = (⋃ i : Fin k, A i.castSucc) ∪ A (Fin.last k) := by
      ext x
      simp only [mem_iUnion, mem_union]
      constructor
      · rintro ⟨i, hi⟩
        exact Fin.lastCases (fun hi => Or.inr hi) (fun i' hi' => Or.inl ⟨i', hi'⟩) i hi
      · rintro (⟨i, hi⟩ | hi)
        · exact ⟨i.castSucc, hi⟩
        · exact ⟨Fin.last k, hi⟩
    obtain ⟨w, a, b, hw, hab, hlast, hprev⟩ := hsep (Fin.last k)
    have hgap := perSquare_shared_gap_tendsto hs hrot hshare hη
      (MeasurableSet.iUnion fun i : Fin k => mA i.castSucc)
      (Bornology.isBounded_iUnion.mpr fun i : Fin k => bA i.castSucc)
      (mA (Fin.last k)) (bA (Fin.last k)) hw hab
      (fun y hy => by
        obtain ⟨i, hi⟩ := mem_iUnion.mp hy
        exact hprev i.castSucc (Fin.castSucc_ne_last i) y hi) hlast
    have hih := ih (fun i => A i.castSucc) (fun i => mA i.castSucc) (fun i => bA i.castSucc)
      fun i => by
        obtain ⟨wi, ai, bi, hwi, habi, hbi, hai⟩ := hsep i.castSucc
        exact ⟨wi, ai, bi, hwi, habi, hbi, fun j hj => hai j.castSucc (by simpa using hj)⟩
    have hcomb := hih.sub hgap
    rw [sub_self] at hcomb
    refine hcomb.congr fun t => ?_
    rw [hu, Fin.sum_univ_castSucc]
    ring

private def dyadicSq (N : ℕ) (p q : ℤ) : Set (Fin 2 → ℝ) :=
  let s : ℝ := (2 : ℝ)⁻¹ ^ N
  {y | (p : ℝ) * s ≤ y 0 ∧ y 0 < ((p : ℝ) + 1) * s ∧
       (q : ℝ) * s ≤ y 1 ∧ y 1 < ((q : ℝ) + 1) * s}

private def dyadicClosedSq (N : ℕ) (p q : ℤ) : Set (Fin 2 → ℝ) :=
  let s : ℝ := (2 : ℝ)⁻¹ ^ N
  {y | (p : ℝ) * s ≤ y 0 ∧ y 0 ≤ ((p : ℝ) + 1) * s ∧
       (q : ℝ) * s ≤ y 1 ∧ y 1 ≤ ((q : ℝ) + 1) * s}

private theorem measurableSet_dyadicSq (N : ℕ) (p q : ℤ) :
    MeasurableSet (dyadicSq N p q) := by
  have heq : dyadicSq N p q =
      ((fun y : Fin 2 → ℝ => y 0) ⁻¹' Ico ((p : ℝ) * (2 : ℝ)⁻¹ ^ N) (((p : ℝ) + 1) * (2 : ℝ)⁻¹ ^ N)) ∩
      ((fun y : Fin 2 → ℝ => y 1) ⁻¹' Ico ((q : ℝ) * (2 : ℝ)⁻¹ ^ N) (((q : ℝ) + 1) * (2 : ℝ)⁻¹ ^ N)) := by
    ext y; simp only [dyadicSq, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ico]; tauto
  rw [heq]
  exact ((continuous_apply 0).measurable measurableSet_Ico).inter
    ((continuous_apply 1).measurable measurableSet_Ico)

private theorem isCompact_dyadicClosedSq (N : ℕ) (p q : ℤ) :
    IsCompact (dyadicClosedSq N p q) := by
  have heq : dyadicClosedSq N p q =
      Set.univ.pi ![Icc ((p : ℝ) * (2 : ℝ)⁻¹ ^ N) (((p : ℝ) + 1) * (2 : ℝ)⁻¹ ^ N),
        Icc ((q : ℝ) * (2 : ℝ)⁻¹ ^ N) (((q : ℝ) + 1) * (2 : ℝ)⁻¹ ^ N)] := by
    ext y; simp only [dyadicClosedSq, mem_ofPred_eq, mem_univ_pi, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mem_Icc]; tauto
  rw [heq]
  exact isCompact_univ_pi fun k => by fin_cases k <;> exact isCompact_Icc

private theorem dyadic_inner_approx {U : Set (Fin 2 → ℝ)} (hUopen : IsOpen U)
    (hUbdd : Bornology.IsBounded U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (S : Finset (ℤ × ℤ)),
      (∀ pq ∈ S, dyadicClosedSq N pq.1 pq.2 ⊆ U) ∧
      volume.real U - δ ≤ volume.real (⋃ pq ∈ S, dyadicSq N pq.1 pq.2) := by
  classical
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hUbdd
  set B : ℕ := Nat.ceil (max M 0) + 1
  have hB : ∀ y ∈ U, ∀ k : Fin 2, -(B : ℝ) < y k ∧ y k < (B : ℝ) := fun y hy k => by
    have h1 := hM hy
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 : |y k| ≤ M := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y k) h1
    have hMB : M < (B : ℝ) := by
      have hc : max M 0 ≤ (Nat.ceil (max M 0) : ℝ) := Nat.le_ceil _
      have : M ≤ max M 0 := le_max_left _ _
      push_cast [B]; linarith
    exact abs_lt.mp (lt_of_le_of_lt h2 hMB)
  let boxIdx (N : ℕ) : Finset (ℤ × ℤ) :=
    Finset.Icc (-(B * 2 ^ N : ℤ)) (B * 2 ^ N) ×ˢ Finset.Icc (-(B * 2 ^ N : ℤ)) (B * 2 ^ N)
  let S_in (N : ℕ) : Finset (ℤ × ℤ) :=
    (boxIdx N).filter fun pq => dyadicClosedSq N pq.1 pq.2 ⊆ U
  let A_in (N : ℕ) : Set (Fin 2 → ℝ) := ⋃ pq ∈ S_in N, dyadicSq N pq.1 pq.2
  have hstep_pos (N : ℕ) : (0 : ℝ) < (2 : ℝ)⁻¹ ^ N := by positivity
  have hmono : Monotone A_in := by
    refine monotone_nat_of_le_succ fun N y hy => ?_
    obtain ⟨pq, hpq, hyq⟩ := mem_iUnion₂.mp hy
    simp only [S_in, boxIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hpq
    set s := (2 : ℝ)⁻¹ ^ N with hsdef
    have hyq' : (pq.1 : ℝ) * s ≤ y 0 ∧ y 0 < ((pq.1 : ℝ) + 1) * s ∧
        (pq.2 : ℝ) * s ≤ y 1 ∧ y 1 < ((pq.2 : ℝ) + 1) * s := hyq
    have hs : (2 : ℝ)⁻¹ ^ (N + 1) = s / 2 := by rw [pow_succ, hsdef]; ring
    let p' : ℤ := if y 0 < ((pq.1 : ℝ) + 1 / 2) * s then 2 * pq.1 else 2 * pq.1 + 1
    let q' : ℤ := if y 1 < ((pq.2 : ℝ) + 1 / 2) * s then 2 * pq.2 else 2 * pq.2 + 1
    have hp'_mem : (p' : ℝ) * (s / 2) ≤ y 0 ∧ y 0 < ((p' : ℝ) + 1) * (s / 2) := by
      dsimp only [p']; split_ifs with h
      · push_cast; exact ⟨by linarith [hyq'.1], by linarith⟩
      · push_cast; exact ⟨by linarith, by linarith [hyq'.2.1]⟩
    have hq'_mem : (q' : ℝ) * (s / 2) ≤ y 1 ∧ y 1 < ((q' : ℝ) + 1) * (s / 2) := by
      dsimp only [q']; split_ifs with h
      · push_cast; exact ⟨by linarith [hyq'.2.2.1], by linarith⟩
      · push_cast; exact ⟨by linarith, by linarith [hyq'.2.2.2]⟩
    have hsub : dyadicClosedSq (N + 1) p' q' ⊆ dyadicClosedSq N pq.1 pq.2 := fun z hz => by
      simp only [dyadicClosedSq, hs] at hz ⊢
      have hp0 : (pq.1 : ℝ) * s ≤ (p' : ℝ) * (s / 2) ∧ ((p' : ℝ) + 1) * (s / 2) ≤ ((pq.1 : ℝ) + 1) * s := by
        dsimp only [p']; split_ifs <;> (push_cast; constructor <;> linarith [hstep_pos N])
      have hq0 : (pq.2 : ℝ) * s ≤ (q' : ℝ) * (s / 2) ∧ ((q' : ℝ) + 1) * (s / 2) ≤ ((pq.2 : ℝ) + 1) * s := by
        dsimp only [q']; split_ifs <;> (push_cast; constructor <;> linarith [hstep_pos N])
      exact ⟨hp0.1.trans hz.1, hz.2.1.trans hp0.2, hq0.1.trans hz.2.2.1, hz.2.2.2.trans hq0.2⟩
    have hp'_bd : -(B * 2 ^ (N + 1) : ℤ) ≤ p' ∧ p' ≤ (B * 2 ^ (N + 1) : ℤ) := by
      have hpow : (B : ℤ) * 2 ^ (N + 1) = 2 * ((B : ℤ) * 2 ^ N) := by rw [pow_succ]; ring
      rw [hpow]
      have hlt : pq.1 < (B : ℤ) * 2 ^ N := by
        by_contra! hge
        have h1 : (B : ℝ) ≤ (pq.1 : ℝ) * s := by
          have : ((B : ℤ) * 2 ^ N : ℝ) ≤ (pq.1 : ℝ) := by exact_mod_cast hge
          have hmul := mul_le_mul_of_nonneg_right this (show 0 ≤ s by rw [hsdef]; positivity)
          have h2 : ((B : ℤ) * 2 ^ N : ℝ) * s = (B : ℝ) := by
            simp only [hsdef, Int.cast_natCast, inv_pow, mul_assoc,
              mul_inv_cancel₀ (pow_ne_zero N (two_ne_zero : (2 : ℝ) ≠ 0)), mul_one]
          linarith
        have hyU : y ∈ U := hpq.2 ⟨hyq'.1, hyq'.2.1.le, hyq'.2.2.1, hyq'.2.2.2.le⟩
        linarith [(hB y hyU 0).2, hyq'.1]
      dsimp only [p']; split_ifs <;> omega
    have hq'_bd : -(B * 2 ^ (N + 1) : ℤ) ≤ q' ∧ q' ≤ (B * 2 ^ (N + 1) : ℤ) := by
      have hpow : (B : ℤ) * 2 ^ (N + 1) = 2 * ((B : ℤ) * 2 ^ N) := by rw [pow_succ]; ring
      rw [hpow]
      have hlt : pq.2 < (B : ℤ) * 2 ^ N := by
        by_contra! hge
        have h1 : (B : ℝ) ≤ (pq.2 : ℝ) * s := by
          have : ((B : ℤ) * 2 ^ N : ℝ) ≤ (pq.2 : ℝ) := by exact_mod_cast hge
          have hmul := mul_le_mul_of_nonneg_right this (show 0 ≤ s by rw [hsdef]; positivity)
          have h2 : ((B : ℤ) * 2 ^ N : ℝ) * s = (B : ℝ) := by
            simp only [hsdef, Int.cast_natCast, inv_pow, mul_assoc,
              mul_inv_cancel₀ (pow_ne_zero N (two_ne_zero : (2 : ℝ) ≠ 0)), mul_one]
          linarith
        have hyU : y ∈ U := hpq.2 ⟨hyq'.1, hyq'.2.1.le, hyq'.2.2.1, hyq'.2.2.2.le⟩
        linarith [(hB y hyU 1).2, hyq'.2.2.1]
      dsimp only [q']; split_ifs <;> omega
    exact mem_iUnion₂.mpr ⟨(p', q'), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hp'_bd, Finset.mem_Icc.mpr hq'_bd⟩,
       hsub.trans hpq.2⟩,
      by simp only [dyadicSq, hs]; exact ⟨hp'_mem.1, hp'_mem.2, hq'_mem.1, hq'_mem.2⟩⟩
  have hunion : (⋃ N, A_in N) = U := by
    ext y
    constructor
    · intro hy
      obtain ⟨N, hyN⟩ := mem_iUnion.mp hy
      obtain ⟨pq, hpq, hyq⟩ := mem_iUnion₂.mp hyN
      exact (Finset.mem_filter.mp hpq).2 ⟨hyq.1, hyq.2.1.le, hyq.2.2.1, hyq.2.2.2.le⟩
    · intro hy
      obtain ⟨r, hr0, hrsub⟩ := Metric.isOpen_iff.mp hUopen y hy
      have htend : Tendsto (fun N : ℕ => (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (r / 2) (by linarith)
      set s := (2 : ℝ)⁻¹ ^ N with hsdef
      have hs_lt : s < r / 2 := by
        have h1 := hN N le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_pos (hstep_pos N)] at h1
        exact h1
      have h2N : (2 : ℝ) ^ N * s = 1 := by
        simp only [hsdef, inv_pow, mul_inv_cancel₀ (pow_ne_zero N (two_ne_zero : (2 : ℝ) ≠ 0))]
      let p : ℤ := ⌊y 0 * (2 : ℝ) ^ N⌋
      let q : ℤ := ⌊y 1 * (2 : ℝ) ^ N⌋
      have hp_lo : (p : ℝ) * s ≤ y 0 := by
        have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (y 0 * (2 : ℝ) ^ N)) (hstep_pos N).le
        rwa [mul_assoc, h2N, mul_one] at h1
      have hp_hi : y 0 < ((p : ℝ) + 1) * s := by
        have h1 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (y 0 * (2 : ℝ) ^ N)) (hstep_pos N)
        rwa [mul_assoc, h2N, mul_one] at h1
      have hq_lo : (q : ℝ) * s ≤ y 1 := by
        have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (y 1 * (2 : ℝ) ^ N)) (hstep_pos N).le
        rwa [mul_assoc, h2N, mul_one] at h1
      have hq_hi : y 1 < ((q : ℝ) + 1) * s := by
        have h1 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (y 1 * (2 : ℝ) ^ N)) (hstep_pos N)
        rwa [mul_assoc, h2N, mul_one] at h1
      have hsub : dyadicClosedSq N p q ⊆ U := fun z hz => by
        have hz' : (p : ℝ) * s ≤ z 0 ∧ z 0 ≤ ((p : ℝ) + 1) * s ∧
            (q : ℝ) * s ≤ z 1 ∧ z 1 ≤ ((q : ℝ) + 1) * s := hz
        refine hrsub ?_
        rw [Metric.mem_ball, dist_pi_lt_iff hr0]
        intro k
        fin_cases k
        · change dist (z 0) (y 0) < r; rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz'.1, hz'.2.1]
        · change dist (z 1) (y 1) < r; rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz'.2.2.1, hz'.2.2.2]
      have hp_bd : -(B * 2 ^ N : ℤ) ≤ p ∧ p ≤ (B * 2 ^ N : ℤ) := by
        have hB0 := hB y hy 0
        have h1 : (-(B * 2 ^ N : ℤ) : ℝ) ≤ y 0 * (2 : ℝ) ^ N := by
          push_cast; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
        have h2 : y 0 * (2 : ℝ) ^ N < (((B * 2 ^ N : ℤ) + 1 : ℤ) : ℝ) := by
          push_cast; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
        exact ⟨Int.le_floor.mpr h1, Int.lt_add_one_iff.mp (Int.floor_lt.mpr h2)⟩
      have hq_bd : -(B * 2 ^ N : ℤ) ≤ q ∧ q ≤ (B * 2 ^ N : ℤ) := by
        have hB1 := hB y hy 1
        have h1 : (-(B * 2 ^ N : ℤ) : ℝ) ≤ y 1 * (2 : ℝ) ^ N := by
          push_cast; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
        have h2 : y 1 * (2 : ℝ) ^ N < (((B * 2 ^ N : ℤ) + 1 : ℤ) : ℝ) := by
          push_cast; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
        exact ⟨Int.le_floor.mpr h1, Int.lt_add_one_iff.mp (Int.floor_lt.mpr h2)⟩
      exact mem_iUnion.mpr ⟨N, mem_iUnion₂.mpr ⟨(p, q), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hp_bd, Finset.mem_Icc.mpr hq_bd⟩, hsub⟩,
        ⟨hp_lo, hp_hi, hq_lo, hq_hi⟩⟩⟩
  have htend : Tendsto (fun N => volume (A_in N)) atTop (𝓝 (volume U)) := by
    rw [← hunion]
    exact MeasureTheory.tendsto_measure_iUnion_atTop hmono
  have htendR : Tendsto (fun N => volume.real (A_in N)) atTop (𝓝 (volume.real U)) :=
    (ENNReal.continuousAt_toReal hUbdd.measure_lt_top.ne).tendsto.comp htend
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htendR) δ hδ
  have h1 := hN N le_rfl
  rw [Real.dist_eq, abs_lt] at h1
  exact ⟨N, S_in N, fun pq hpq => (Finset.mem_filter.mp hpq).2, by linarith⟩

private theorem dyadic_outer_approx {K : Set (Fin 2 → ℝ)} (hKclosed : IsClosed K)
    (hKbdd : Bornology.IsBounded K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (S : Finset (ℤ × ℤ)),
      K ⊆ interior (⋃ pq ∈ S, dyadicSq N pq.1 pq.2) ∧
      volume.real (⋃ pq ∈ S, dyadicSq N pq.1 pq.2) ≤ volume.real K + δ := by
  classical
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hKbdd
  set B : ℕ := Nat.ceil (max M 0) + 1
  have hB : ∀ y ∈ K, ∀ k : Fin 2, -(B : ℝ) < y k ∧ y k < (B : ℝ) := fun y hy k => by
    have h1 := hM hy
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 : |y k| ≤ M := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y k) h1
    have hMB : M < (B : ℝ) := by
      have hc : max M 0 ≤ (Nat.ceil (max M 0) : ℝ) := Nat.le_ceil _
      have : M ≤ max M 0 := le_max_left _ _
      push_cast [B]; linarith
    exact abs_lt.mp (lt_of_le_of_lt h2 hMB)
  let boxIdx (N : ℕ) : Finset (ℤ × ℤ) :=
    Finset.Icc (-((B + 2) * 2 ^ N : ℤ)) ((B + 2) * 2 ^ N) ×ˢ
      Finset.Icc (-((B + 2) * 2 ^ N : ℤ)) ((B + 2) * 2 ^ N)
  let S_out (N : ℕ) : Finset (ℤ × ℤ) :=
    (boxIdx N).filter fun pq =>
      let s : ℝ := (2 : ℝ)⁻¹ ^ N
      ∃ y ∈ K, ((pq.1 : ℝ) - 1) * s ≤ y 0 ∧ y 0 ≤ ((pq.1 : ℝ) + 2) * s ∧
               ((pq.2 : ℝ) - 1) * s ≤ y 1 ∧ y 1 ≤ ((pq.2 : ℝ) + 2) * s
  let O_out (N : ℕ) : Set (Fin 2 → ℝ) := ⋃ pq ∈ S_out N, dyadicSq N pq.1 pq.2
  have hstep_pos (N : ℕ) : (0 : ℝ) < (2 : ℝ)⁻¹ ^ N := by positivity
  have hKsub (N : ℕ) : K ⊆ interior (O_out N) := by
    intro y hy
    rw [mem_interior]
    set s := (2 : ℝ)⁻¹ ^ N with hsdef
    refine ⟨Metric.ball y s, fun y' hy' => ?_, Metric.isOpen_ball, Metric.mem_ball_self (hstep_pos N)⟩
    rw [Metric.mem_ball, dist_pi_lt_iff (hstep_pos N)] at hy'
    have h2N : (2 : ℝ) ^ N * s = 1 := by
      simp only [hsdef, inv_pow, mul_inv_cancel₀ (pow_ne_zero N (two_ne_zero : (2 : ℝ) ≠ 0))]
    let p : ℤ := ⌊y' 0 * (2 : ℝ) ^ N⌋
    let q : ℤ := ⌊y' 1 * (2 : ℝ) ^ N⌋
    have hp_lo : (p : ℝ) * s ≤ y' 0 := by
      have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (y' 0 * (2 : ℝ) ^ N)) (hstep_pos N).le
      rwa [mul_assoc, h2N, mul_one] at h1
    have hp_hi : y' 0 < ((p : ℝ) + 1) * s := by
      have h1 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (y' 0 * (2 : ℝ) ^ N)) (hstep_pos N)
      rwa [mul_assoc, h2N, mul_one] at h1
    have hq_lo : (q : ℝ) * s ≤ y' 1 := by
      have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (y' 1 * (2 : ℝ) ^ N)) (hstep_pos N).le
      rwa [mul_assoc, h2N, mul_one] at h1
    have hq_hi : y' 1 < ((q : ℝ) + 1) * s := by
      have h1 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (y' 1 * (2 : ℝ) ^ N)) (hstep_pos N)
      rwa [mul_assoc, h2N, mul_one] at h1
    have hd0 : |y' 0 - y 0| < s := by rw [← Real.dist_eq]; exact hy' 0
    have hd1 : |y' 1 - y 1| < s := by rw [← Real.dist_eq]; exact hy' 1
    rw [abs_lt] at hd0 hd1
    have hsle1 : s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hB0 := hB y hy 0
    have hB1 := hB y hy 1
    have hp_bd : -((B + 2) * 2 ^ N : ℤ) ≤ p ∧ p ≤ ((B + 2) * 2 ^ N : ℤ) := by
      have h1 : (-((B + 2) * 2 ^ N : ℤ) : ℝ) ≤ y' 0 * (2 : ℝ) ^ N := by
        push_cast; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
      have h2 : y' 0 * (2 : ℝ) ^ N < ((((B + 2) * 2 ^ N : ℤ) + 1 : ℤ) : ℝ) := by
        push_cast; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
      exact ⟨Int.le_floor.mpr h1, Int.lt_add_one_iff.mp (Int.floor_lt.mpr h2)⟩
    have hq_bd : -((B + 2) * 2 ^ N : ℤ) ≤ q ∧ q ≤ ((B + 2) * 2 ^ N : ℤ) := by
      have h1 : (-((B + 2) * 2 ^ N : ℤ) : ℝ) ≤ y' 1 * (2 : ℝ) ^ N := by
        push_cast; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
      have h2 : y' 1 * (2 : ℝ) ^ N < ((((B + 2) * 2 ^ N : ℤ) + 1 : ℤ) : ℝ) := by
        push_cast; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
      exact ⟨Int.le_floor.mpr h1, Int.lt_add_one_iff.mp (Int.floor_lt.mpr h2)⟩
    refine mem_iUnion₂.mpr ⟨(p, q), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hp_bd, Finset.mem_Icc.mpr hq_bd⟩, ?_⟩,
      ⟨hp_lo, hp_hi, hq_lo, hq_hi⟩⟩
    exact ⟨y, hy, by dsimp only; rw [← hsdef]; linarith, by dsimp only; rw [← hsdef]; linarith,
      by dsimp only; rw [← hsdef]; linarith, by dsimp only; rw [← hsdef]; linarith⟩
  have hanti : Antitone O_out := by
    refine antitone_nat_of_succ_le fun N y' hy' => ?_
    obtain ⟨pq, hpq, hyq⟩ := mem_iUnion₂.mp hy'
    simp only [S_out, boxIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hpq
    obtain ⟨y, hyK, hy0l, hy0u, hy1l, hy1u⟩ := hpq.2
    set s := (2 : ℝ)⁻¹ ^ N with hsdef
    have hs : (2 : ℝ)⁻¹ ^ (N + 1) = s / 2 := by rw [pow_succ, hsdef]; ring
    have hyq' : (pq.1 : ℝ) * (s / 2) ≤ y' 0 ∧ y' 0 < ((pq.1 : ℝ) + 1) * (s / 2) ∧
        (pq.2 : ℝ) * (s / 2) ≤ y' 1 ∧ y' 1 < ((pq.2 : ℝ) + 1) * (s / 2) := by
      simpa only [dyadicSq, hs, mem_ofPred_eq] using hyq
    rw [hs] at hy0l hy0u hy1l hy1u
    let p : ℤ := pq.1 / 2
    let q : ℤ := pq.2 / 2
    have hp2 : 2 * p ≤ pq.1 ∧ pq.1 ≤ 2 * p + 1 := ⟨by omega, by omega⟩
    have hq2 : 2 * q ≤ pq.2 ∧ pq.2 ≤ 2 * q + 1 := ⟨by omega, by omega⟩
    have hp2r : 2 * (p : ℝ) ≤ (pq.1 : ℝ) ∧ (pq.1 : ℝ) ≤ 2 * (p : ℝ) + 1 :=
      ⟨by exact_mod_cast hp2.1, by exact_mod_cast hp2.2⟩
    have hq2r : 2 * (q : ℝ) ≤ (pq.2 : ℝ) ∧ (pq.2 : ℝ) ≤ 2 * (q : ℝ) + 1 :=
      ⟨by exact_mod_cast hq2.1, by exact_mod_cast hq2.2⟩
    have hpow : ((B + 2 : ℕ) : ℤ) * 2 ^ (N + 1) = 2 * (((B + 2 : ℕ) : ℤ) * 2 ^ N) := by
      rw [pow_succ]; ring
    have hp_bd : -((B + 2) * 2 ^ N : ℤ) ≤ p ∧ p ≤ ((B + 2) * 2 ^ N : ℤ) := by
      have h1 := hpq.1.1
      push_cast at h1 hpow ⊢
      omega
    have hq_bd : -((B + 2) * 2 ^ N : ℤ) ≤ q ∧ q ≤ ((B + 2) * 2 ^ N : ℤ) := by
      have h1 := hpq.1.2
      push_cast at h1 hpow ⊢
      omega
    have hsp : 0 < s := hstep_pos N
    refine mem_iUnion₂.mpr ⟨(p, q), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hp_bd, Finset.mem_Icc.mpr hq_bd⟩, ?_⟩, ?_⟩
    · refine ⟨y, hyK, ?_, ?_, ?_, ?_⟩ <;> (dsimp only; rw [← hsdef]; nlinarith)
    · simp only [dyadicSq, ← hsdef]
      exact ⟨by nlinarith [hyq'.1], by nlinarith [hyq'.2.1],
        by nlinarith [hyq'.2.2.1], by nlinarith [hyq'.2.2.2]⟩
  have hinter : (⋂ N, O_out N) = K := by
    ext y'
    constructor
    · intro hy'
      rw [← hKclosed.closure_eq, Metric.mem_closure_iff]
      intro r hr
      have htend : Tendsto (fun N : ℕ => (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (r / 4) (by linarith)
      have hs_lt : (2 : ℝ)⁻¹ ^ N < r / 4 := by
        have h1 := hN N le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_pos (hstep_pos N)] at h1
        exact h1
      obtain ⟨pq, hpq, hyq⟩ := mem_iUnion₂.mp (mem_iInter.mp hy' N)
      obtain ⟨y, hyK, hy0l, hy0u, hy1l, hy1u⟩ := (Finset.mem_filter.mp hpq).2
      have hyq' : (pq.1 : ℝ) * (2 : ℝ)⁻¹ ^ N ≤ y' 0 ∧ y' 0 < ((pq.1 : ℝ) + 1) * (2 : ℝ)⁻¹ ^ N ∧
          (pq.2 : ℝ) * (2 : ℝ)⁻¹ ^ N ≤ y' 1 ∧ y' 1 < ((pq.2 : ℝ) + 1) * (2 : ℝ)⁻¹ ^ N := hyq
      refine ⟨y, hyK, ?_⟩
      rw [dist_pi_lt_iff hr]
      intro k
      fin_cases k
      · change dist (y' 0) (y 0) < r; rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hyq'.1, hyq'.2.1]
      · change dist (y' 1) (y 1) < r; rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hyq'.2.2.1, hyq'.2.2.2]
    · intro hyK
      exact mem_iInter.mpr fun N => interior_subset (hKsub N hyK)
  have mO (N : ℕ) : MeasurableSet (O_out N) :=
    Finset.measurableSet_biUnion _ fun pq _ => measurableSet_dyadicSq N pq.1 pq.2
  have hfin0 : volume (O_out 0) ≠ ⊤ := by
    have hb0 : Bornology.IsBounded (O_out 0) := by
      refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨(B : ℝ) + 4, fun y hy => ?_⟩
      obtain ⟨pq, hpq, hyq⟩ := mem_iUnion₂.mp hy
      simp only [S_out, boxIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        pow_zero, mul_one] at hpq
      have hyq' : (pq.1 : ℝ) ≤ y 0 ∧ y 0 < (pq.1 : ℝ) + 1 ∧
          (pq.2 : ℝ) ≤ y 1 ∧ y 1 < (pq.2 : ℝ) + 1 := by
        simpa only [dyadicSq, pow_zero, mul_one, mem_ofPred_eq] using hyq
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
      intro k
      have hp1 : -((B : ℝ) + 2) ≤ (pq.1 : ℝ) ∧ (pq.1 : ℝ) ≤ (B : ℝ) + 2 :=
        ⟨by exact_mod_cast hpq.1.1.1, by exact_mod_cast hpq.1.1.2⟩
      have hq1 : -((B : ℝ) + 2) ≤ (pq.2 : ℝ) ∧ (pq.2 : ℝ) ≤ (B : ℝ) + 2 :=
        ⟨by exact_mod_cast hpq.1.2.1, by exact_mod_cast hpq.1.2.2⟩
      fin_cases k
      · change ‖y 0‖ ≤ (B : ℝ) + 4; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hyq'.1, hyq'.2.1]
      · change ‖y 1‖ ≤ (B : ℝ) + 4; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hyq'.2.2.1, hyq'.2.2.2]
    exact hb0.measure_lt_top.ne
  have htend : Tendsto (fun N => volume (O_out N)) atTop (𝓝 (volume K)) := by
    rw [← hinter]
    exact MeasureTheory.tendsto_measure_iInter_atTop (fun N => (mO N).nullMeasurableSet) hanti ⟨0, hfin0⟩
  have htendR : Tendsto (fun N => volume.real (O_out N)) atTop (𝓝 (volume.real K)) :=
    (ENNReal.continuousAt_toReal hKbdd.measure_lt_top.ne).tendsto.comp htend
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htendR) δ hδ
  have h1 := hN N le_rfl
  rw [Real.dist_eq, abs_lt] at h1
  exact ⟨N, S_out N, hKsub N, by linarith⟩

private theorem finset_biUnion_mem_blocks {α : Type*} (S : Finset α) (B : α → Set Space)
    (hB : ∀ a ∈ S, B a ∈ blocks) : (⋃ a ∈ S, B a) ∈ blocks := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using empty_mem_blocks
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact union_mem_blocks (hB a (Finset.mem_insert_self a s))
      (ih fun b hb => hB b (Finset.mem_insert_of_mem hb))

private theorem repairedAxisRegion_hasBlockSurfaceFactor {ε : ℝ} (hε : 0 < ε) :
    HasBlockSurfaceFactor (atRest (repairedAxisRegion ε)) ε := by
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
  have hshare : ShareFadesAcross (atRest (repairedAxisRegion ε)) ε 0 :=
    fun L i u v u' v' hL k1 k2 k3 => by
      have hb := slab_mem_blocks L i
      have h4 := neighbourPairs_shareFadesAcross hε L i u v u' v' hL k1 k2 k3
      rw [shared, slab_union] at h4 ⊢
      rwa [hat (measurableSet_of_mem_blocks (hb u v)) (isBounded_of_mem_blocks (hb u v)),
        hat (measurableSet_of_mem_blocks (hb u' v')) (isBounded_of_mem_blocks (hb u' v')),
        hat (measurableSet_of_mem_blocks (union_mem_blocks (hb u v) (hb u' v')))
          (isBounded_of_mem_blocks (union_mem_blocks (hb u v) (hb u' v')))]
  have hsf : HasSurfaceFactor (atRest (repairedAxisRegion ε)) ε := fun L hL => by
    refine (Asymptotics.isLittleO_zero _ _).congr' ?_ .rfl
    filter_upwards [eventually_le_smul hL ε] with t ht
    have mb : MeasurableSet (box (t • L)) := measurableSet_cuboid 0 (t • L)
    have bb : Bornology.IsBounded (box (t • L)) := isBounded_cuboid 0 (t • L)
    rw [hat mb bb]
    exact (sub_eq_zero.mpr (neighbourPairs_box hε ht)).symm
  exact block_has_surface_factor hreg.toIsBlockEntropy
    (wallBounded_atRest hcell hε ENNReal.ofReal_ne_top)
    (hshare.shareLittleAcross hreg.toIsBlockEntropy tendsto_const_nhds) hsf

open scoped Pointwise in
private theorem cutPairs_grown {t : ℝ} (ht : 0 < t) (a : Space) (X : Set Space) :
    cutPairs a (grown t X) = t ^ 3 * cutPairs (t⁻¹ • a) X := by
  have hsh : (· + a) '' grown t X = grown t ((· + t⁻¹ • a) '' X) := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y + t⁻¹ • a, ⟨y, hy, rfl⟩, by dsimp only; rw [smul_add, smul_inv_smul₀ ht.ne']⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨t • y, ⟨y, hy, rfl⟩, by dsimp only; rw [smul_add, smul_inv_smul₀ ht.ne']⟩
  have hsd : symmDiff (grown t X) ((· + a) '' grown t X) =
      (t • ·) '' symmDiff X ((· + t⁻¹ • a) '' X) := by
    rw [hsh, grown, grown, ← image_symmDiff (smul_right_injective Space ht.ne')]
  rw [cutPairs, cutPairs, hsd, Measure.real, Measure.real]
  have hvol : volume ((t • ·) '' symmDiff X ((· + t⁻¹ • a) '' X)) =
      ENNReal.ofReal (t ^ 3) * volume (symmDiff X ((· + t⁻¹ • a) '' X)) := by
    have hsm := Measure.addHaar_smul volume t (symmDiff X ((· + t⁻¹ • a) '' X))
    have hfr : Module.finrank ℝ Space = 3 := by simp [Space]
    rw [hfr, abs_of_pos (pow_pos ht 3)] at hsm
    exact hsm
  rw [hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

private theorem cutPairs_single2_split_z {E₁ E₂ : Set Space}
    (m1 : MeasurableSet E₁) (b1 : Bornology.IsBounded E₁)
    (m2 : MeasurableSet E₂) (b2 : Bornology.IsBounded E₂)
    {d h δ : ℝ} (hδ0 : 0 < δ) (hδh : δ < h) {O : Set (Fin 2 → ℝ)} (mO : MeasurableSet O)
    (h1 : ∀ x ∈ E₁, x 2 < d) (h2 : ∀ x ∈ E₂, d ≤ x 2)
    (h3 : ∀ (y : Fin 2 → ℝ) (z : ℝ), d - h ≤ z → z < d →
      (WithLp.toLp 2 ![y 0, y 1, z] ∈ E₁ ↔ y ∈ O))
    (h4 : ∀ (y : Fin 2 → ℝ) (z : ℝ), d ≤ z → z < d + h →
      (WithLp.toLp 2 ![y 0, y 1, z] ∈ E₂ ↔ y ∈ O)) :
    cutPairs (EuclideanSpace.single 2 δ) E₁ + cutPairs (EuclideanSpace.single 2 δ) E₂ -
      cutPairs (EuclideanSpace.single 2 δ) (E₁ ∪ E₂) = 2 * (δ * volume.real O) := by
  let sh (X : Set Space) := (· + (EuclideanSpace.single 2 δ : Space)) '' X
  let C := E₂ ∩ sh E₁
  have mC : MeasurableSet C := m2.inter (measurableSet_shift' _ m1)
  have mS1 : MeasurableSet (symmDiff E₁ (sh E₁)) := m1.symmDiff (measurableSet_shift' _ m1)
  have mS2 : MeasurableSet (symmDiff E₂ (sh E₂)) := m2.symmDiff (measurableSet_shift' _ m2)
  have fS1 : volume (symmDiff E₁ (sh E₁)) ≠ ⊤ :=
    vol_ne_top ((b1.union (isBounded_shift' _ b1)).subset symmDiff_subset_union)
  have fS2 : volume (symmDiff E₂ (sh E₂)) ≠ ⊤ :=
    vol_ne_top ((b2.union (isBounded_shift' _ b2)).subset symmDiff_subset_union)
  have fC : volume C ≠ ⊤ := vol_ne_top (b2.subset inter_subset_left)
  have h12 : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun x a b => by linarith [h1 x a, h2 x b]
  have h12' : Disjoint (sh E₁) (sh E₂) := (disjoint_image_iff (add_left_injective _)).mpr h12
  have h1s2 : Disjoint E₁ (sh E₂) := Set.disjoint_left.mpr fun x a ⟨y, hy, hyx⟩ => by
    have e2 := congrFun (congrArg WithLp.ofLp hyx) 2
    simp only [PiLp.add_apply, PiLp.single_apply, ite_true] at e2
    linarith [h1 x a, h2 y hy]
  have hCsub1 : C ⊆ symmDiff E₁ (sh E₁) := fun x ⟨hx2, hx1'⟩ =>
    Or.inr ⟨hx1', fun hx1 => h12.le_bot ⟨hx1, hx2⟩⟩
  have hCsub2 : C ⊆ symmDiff E₂ (sh E₂) := fun x ⟨hx2, hx1'⟩ =>
    Or.inl ⟨hx2, fun hx2' => h12'.le_bot ⟨hx1', hx2'⟩⟩
  have hdisjD : Disjoint (symmDiff E₁ (sh E₁) \ C) (symmDiff E₂ (sh E₂) \ C) :=
    Set.disjoint_left.mpr fun x ⟨hx1, hxnC⟩ ⟨hx2, _⟩ => by
      have a1 : x ∈ E₁ → x ∉ E₂ := fun ha hb => h12.le_bot ⟨ha, hb⟩
      have a2 : x ∈ sh E₁ → x ∉ sh E₂ := fun ha hb => h12'.le_bot ⟨ha, hb⟩
      have a3 : x ∈ E₁ → x ∉ sh E₂ := fun ha hb => h1s2.le_bot ⟨ha, hb⟩
      simp only [mem_symmDiff, C, mem_inter_iff] at hx1 hx2 hxnC
      tauto
  have hUeq : symmDiff (E₁ ∪ E₂) (sh (E₁ ∪ E₂)) =
      (symmDiff E₁ (sh E₁) \ C) ∪ (symmDiff E₂ (sh E₂) \ C) := by
    ext x
    have a1 : x ∈ E₁ → x ∉ E₂ := fun ha hb => h12.le_bot ⟨ha, hb⟩
    have a2 : x ∈ sh E₁ → x ∉ sh E₂ := fun ha hb => h12'.le_bot ⟨ha, hb⟩
    have a3 : x ∈ E₁ → x ∉ sh E₂ := fun ha hb => h1s2.le_bot ⟨ha, hb⟩
    simp only [sh, image_union, mem_union, mem_symmDiff, Set.mem_sdiff, C, mem_inter_iff]
    tauto
  have hvol1 : volume.real (symmDiff E₁ (sh E₁) \ C) + volume.real C =
      volume.real (symmDiff E₁ (sh E₁)) := by
    rw [← measureReal_union disjoint_sdiff_left mC (measure_ne_top_of_subset Set.sdiff_subset fS1) fC,
      Set.sdiff_union_of_subset hCsub1]
  have hvol2 : volume.real (symmDiff E₂ (sh E₂) \ C) + volume.real C =
      volume.real (symmDiff E₂ (sh E₂)) := by
    rw [← measureReal_union disjoint_sdiff_left mC (measure_ne_top_of_subset Set.sdiff_subset fS2) fC,
      Set.sdiff_union_of_subset hCsub2]
  have hvolU : volume.real (symmDiff (E₁ ∪ E₂) (sh (E₁ ∪ E₂))) =
      volume.real (symmDiff E₁ (sh E₁) \ C) + volume.real (symmDiff E₂ (sh E₂) \ C) := by
    rw [hUeq, measureReal_union hdisjD (mS2.diff mC)
      (measure_ne_top_of_subset Set.sdiff_subset fS1)
      (measure_ne_top_of_subset Set.sdiff_subset fS2)]
  have hCeq : C = spaceToProd2 ⁻¹' (Ico d (d + δ) ×ˢ O) := by
    ext x
    simp only [C, sh, mem_inter_iff, mem_image, mem_preimage, mem_prod, mem_Ico]
    have hxvec : WithLp.toLp 2 ![![x 0, x 1] 0, ![x 0, x 1] 1, x 2] = x := by
      ext k; fin_cases k <;> rfl
    have hsp : spaceToProd2 x = (x 2, ![x 0, x 1]) := by
      apply spaceToProd2.symm.injective
      rw [spaceToProd2.symm_apply_apply, spaceToProd2_symm_apply, hxvec]
    rw [hsp]
    constructor
    · rintro ⟨hx2, ⟨w, hw1, hwx⟩⟩
      have e2 := congrFun (congrArg WithLp.ofLp hwx) 2
      simp only [PiLp.add_apply, PiLp.single_apply, ite_true] at e2
      have hx2ge : d ≤ x 2 := h2 x hx2
      have hx2lt : x 2 < d + δ := by linarith only [e2, h1 w hw1]
      refine ⟨⟨hx2ge, hx2lt⟩, ?_⟩
      have hx2' : WithLp.toLp 2 ![![x 0, x 1] 0, ![x 0, x 1] 1, x 2] ∈ E₂ := by rwa [hxvec]
      exact (h4 ![x 0, x 1] (x 2) hx2ge (lt_trans hx2lt (add_lt_add_of_le_of_lt le_rfl hδh))).mp hx2'
    · rintro ⟨⟨hx2ge, hx2lt⟩, hxO⟩
      have hxE2 : x ∈ E₂ := by
        have hmem := (h4 ![x 0, x 1] (x 2) hx2ge
          (lt_trans hx2lt (add_lt_add_of_le_of_lt le_rfl hδh))).mpr hxO
        rwa [hxvec] at hmem
      have hadd_x : WithLp.toLp 2 ![![x 0, x 1] 0, ![x 0, x 1] 1, x 2 - δ] +
          (EuclideanSpace.single 2 δ : Space) = x := by
        ext k
        fin_cases k
        · change x 0 + (0 : ℝ) = x 0; ring
        · change x 1 + (0 : ℝ) = x 1; ring
        · change (x 2 - δ) + δ = x 2; ring
      exact ⟨hxE2, WithLp.toLp 2 ![![x 0, x 1] 0, ![x 0, x 1] 1, x 2 - δ],
        (h3 ![x 0, x 1] (x 2 - δ) (by linarith only [hx2ge, hδh]) (by linarith only [hx2lt])).mpr hxO,
        hadd_x⟩
  have hvolC : volume.real C = δ * volume.real O := by
    rw [Measure.real, hCeq,
      spaceToProd2_measurePreserving.measure_preimage (measurableSet_Ico.prod mO).nullMeasurableSet,
      Measure.prod_prod, Real.volume_Ico, add_sub_cancel_left, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hδ0.le, Measure.real]
  rw [cutPairs, cutPairs, cutPairs, hvolU]
  linarith only [hvol1, hvol2, hvolC]

private theorem blockWallArea_split_z {E₁ E₂ : Set Space} (hE₁ : E₁ ∈ blocks) (hE₂ : E₂ ∈ blocks)
    {d h : ℝ} (hh : 0 < h) {O : Set (Fin 2 → ℝ)} (mO : MeasurableSet O)
    (h1 : ∀ x ∈ E₁, x 2 < d) (h2 : ∀ x ∈ E₂, d ≤ x 2)
    (h3 : ∀ (y : Fin 2 → ℝ) (z : ℝ), d - h ≤ z → z < d →
      (WithLp.toLp 2 ![y 0, y 1, z] ∈ E₁ ↔ y ∈ O))
    (h4 : ∀ (y : Fin 2 → ℝ) (z : ℝ), d ≤ z → z < d + h →
      (WithLp.toLp 2 ![y 0, y 1, z] ∈ E₂ ↔ y ∈ O)) :
    blockWallArea E₁ + blockWallArea E₂ - blockWallArea (E₁ ∪ E₂) = 2 * volume.real O := by
  have hblk1 := repairedAxisRegion_hasBlockSurfaceFactor one_pos
  have m1 := measurableSet_of_mem_blocks hE₁
  have b1 := isBounded_of_mem_blocks hE₁
  have m2 := measurableSet_of_mem_blocks hE₂
  have b2 := isBounded_of_mem_blocks hE₂
  have hlim : Tendsto (fun t => perSquare (atRest (repairedAxisRegion 1)) E₁ t +
      perSquare (atRest (repairedAxisRegion 1)) E₂ t -
      perSquare (atRest (repairedAxisRegion 1)) (E₁ ∪ E₂) t) atTop
      (𝓝 (blockWallArea E₁ + blockWallArea E₂ - blockWallArea (E₁ ∪ E₂))) := by
    have t1 := tendsto_div_sq_of_hasBlockSurfaceFactor hblk1 hE₁
    have t2 := tendsto_div_sq_of_hasBlockSurfaceFactor hblk1 hE₂
    have t3 := tendsto_div_sq_of_hasBlockSurfaceFactor hblk1 (union_mem_blocks hE₁ hE₂)
    simpa [one_mul] using (t1.add t2).sub t3
  have hconst : Tendsto (fun t => perSquare (atRest (repairedAxisRegion 1)) E₁ t +
      perSquare (atRest (repairedAxisRegion 1)) E₂ t -
      perSquare (atRest (repairedAxisRegion 1)) (E₁ ∪ E₂) t) atTop (𝓝 (2 * volume.real O)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (1 / h)] with t ht
    have ht0 : 0 < t := lt_trans (by positivity) ht
    set δ := t⁻¹ with hδdef
    have hδ0 : 0 < δ := inv_pos.mpr ht0
    have hδh : δ < h := by
      rw [hδdef, inv_lt_comm₀ ht0 hh]
      simpa only [one_div] using ht
    have hscale (X : Set Space) (mX : MeasurableSet X) (bX : Bornology.IsBounded X) :
        perSquare (atRest (repairedAxisRegion 1)) X t = neighbourPairs δ X / δ := by
      rw [perSquare, atRest_repairedAxisRegion' one_pos (measurableSet_grown' ht0 mX)
        (isBounded_grown' t bX), neighbourPairs, neighbourPairs]
      have hterm (j : Fin 3) : cutPairs (EuclideanSpace.single j 1) (grown t X) =
          t ^ 3 * cutPairs (EuclideanSpace.single j δ) X := by
        rw [cutPairs_grown ht0]
        congr 2
        ext k; fin_cases j <;> fin_cases k <;> simp [hδdef]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [hδdef]; field_simp
    rw [hscale E₁ m1 b1, hscale E₂ m2 b2, hscale (E₁ ∪ E₂) (m1.union m2) (b1.union b2)]
    have hadd01 (j : Fin 3) (hj : j ≠ 2) :
        cutPairs (EuclideanSpace.single j δ) (E₁ ∪ E₂) =
        cutPairs (EuclideanSpace.single j δ) E₁ + cutPairs (EuclideanSpace.single j δ) E₂ := by
      let sh (X : Set Space) := (· + (EuclideanSpace.single j δ : Space)) '' X
      have hdisj : Disjoint (symmDiff E₁ (sh E₁)) (symmDiff E₂ (sh E₂)) :=
        Set.disjoint_left.mpr fun x hx1 hx2 => by
          have hx1' : x 2 < d := by
            rcases hx1 with ⟨h, _⟩ | ⟨⟨y, hy, rfl⟩, _⟩
            · exact h1 x h
            · simp only [PiLp.add_apply, PiLp.single_apply, hj.symm, ite_false, add_zero]
              exact h1 y hy
          have hx2' : d ≤ x 2 := by
            rcases hx2 with ⟨h, _⟩ | ⟨⟨y, hy, rfl⟩, _⟩
            · exact h2 x h
            · simp only [PiLp.add_apply, PiLp.single_apply, hj.symm, ite_false, add_zero]
              exact h2 y hy
          linarith
      have hsd : symmDiff (E₁ ∪ E₂) (sh (E₁ ∪ E₂)) =
          symmDiff E₁ (sh E₁) ∪ symmDiff E₂ (sh E₂) := by
        have hU12 : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun x a b => by linarith [h1 x a, h2 x b]
        have hU12' : Disjoint (sh E₁) (sh E₂) := (disjoint_image_iff (add_left_injective _)).mpr hU12
        have hU1s2 : Disjoint E₁ (sh E₂) := Set.disjoint_left.mpr fun x a ⟨y, hy, hyx⟩ => by
          have e2 := congrFun (congrArg WithLp.ofLp hyx) 2
          simp only [PiLp.add_apply, PiLp.single_apply, hj.symm, ite_false, add_zero] at e2
          linarith [h1 x a, h2 y hy]
        have hU2s1 : Disjoint E₂ (sh E₁) := Set.disjoint_left.mpr fun x a ⟨y, hy, hyx⟩ => by
          have e2 := congrFun (congrArg WithLp.ofLp hyx) 2
          simp only [PiLp.add_apply, PiLp.single_apply, hj.symm, ite_false, add_zero] at e2
          linarith [h2 x a, h1 y hy]
        ext x
        simp only [sh, image_union, mem_union, mem_symmDiff]
        have a1 : x ∈ E₁ → x ∉ E₂ := fun ha hb => hU12.le_bot ⟨ha, hb⟩
        have a2 : x ∈ sh E₁ → x ∉ sh E₂ := fun ha hb => hU12'.le_bot ⟨ha, hb⟩
        have a3 : x ∈ E₁ → x ∉ sh E₂ := fun ha hb => hU1s2.le_bot ⟨ha, hb⟩
        have a4 : x ∈ E₂ → x ∉ sh E₁ := fun ha hb => hU2s1.le_bot ⟨ha, hb⟩
        tauto
      rw [cutPairs, cutPairs, cutPairs, hsd, measureReal_union hdisj
        ((m2.symmDiff (measurableSet_shift' _ m2)))
        (vol_ne_top ((b1.union (isBounded_shift' _ b1)).subset symmDiff_subset_union))
        (vol_ne_top ((b2.union (isBounded_shift' _ b2)).subset symmDiff_subset_union))]
    have hdiff2 := cutPairs_single2_split_z m1 b1 m2 b2 hδ0 hδh mO h1 h2 h3 h4
    rw [neighbourPairs, neighbourPairs, neighbourPairs, Fin.sum_univ_three, Fin.sum_univ_three,
      Fin.sum_univ_three, hadd01 0 (by decide), hadd01 1 (by decide)]
    have hnum :
        (cutPairs (EuclideanSpace.single 0 δ) E₁ + cutPairs (EuclideanSpace.single 1 δ) E₁ +
            cutPairs (EuclideanSpace.single 2 δ) E₁) / δ +
          (cutPairs (EuclideanSpace.single 0 δ) E₂ + cutPairs (EuclideanSpace.single 1 δ) E₂ +
            cutPairs (EuclideanSpace.single 2 δ) E₂) / δ -
          (cutPairs (EuclideanSpace.single 0 δ) E₁ + cutPairs (EuclideanSpace.single 0 δ) E₂ +
            (cutPairs (EuclideanSpace.single 1 δ) E₁ + cutPairs (EuclideanSpace.single 1 δ) E₂) +
            cutPairs (EuclideanSpace.single 2 δ) (E₁ ∪ E₂)) / δ =
        (cutPairs (EuclideanSpace.single 2 δ) E₁ + cutPairs (EuclideanSpace.single 2 δ) E₂ -
          cutPairs (EuclideanSpace.single 2 δ) (E₁ ∪ E₂)) / δ := by ring
    rw [hnum, hdiff2]
    field_simp [hδ0.ne']
  exact tendsto_nhds_unique hlim hconst

private theorem polytope_perSquare_liminf_ge {s : Set Space → ℝ} {ε σ : ℝ} {η : ℝ → ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s)
    (hshare : ShareFadesAcross s ε η) (hη : Tendsto η atTop (𝓝 0))
    (hblk : HasBlockSurfaceFactor s σ) {m : ℕ} {u : Fin m → Space} {c : Fin m → ℝ}
    (hu : ∀ i, ‖u i‖ = 1) (hbdd : Bornology.IsBounded (polySet u c))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in atTop, σ * polyWallArea u c - δ ≤ perSquare s (polySet u c) t := by
  classical
  have hσ0 : 0 ≤ σ := factor_nonneg hs.toIsBlockEntropy (hasSurfaceFactor_of_hasBlockSurfaceFactor hblk)
  by_cases hm : m = 0
  · subst hm
    have hP : polySet u c = Set.univ := by ext x; simp [polySet]
    rw [hP] at hbdd
    obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hbdd
    have h1 := hM (mem_univ (WithLp.toLp 2 ![|M| + 1, 0, 0]))
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 : |M| + 1 ≤ ‖(WithLp.toLp 2 ![|M| + 1, 0, 0] : Space)‖ := by
      have := PiLp.norm_apply_le (WithLp.toLp 2 ![|M| + 1, 0, 0] : Space) 0
      simpa [Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < |M| + 1)] using this
    linarith [le_abs_self M]
  have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  set δ₁ := δ / (2 * (σ + 1) * m)
  have hδ₁ : 0 < δ₁ := by positivity
  have happrox : ∀ i : Fin m, ∃ (N : ℕ) (S : Finset (ℤ × ℤ)),
      (∀ pq ∈ S, dyadicClosedSq N pq.1 pq.2 ⊆ facet2D u c i (orthoFrame (u i))) ∧
      volume.real (facet2D u c i (orthoFrame (u i))) - δ₁ ≤
        volume.real (⋃ pq ∈ S, dyadicSq N pq.1 pq.2) := fun i =>
    dyadic_inner_approx (facet2D_isOpen u c i _) (facet2D_isBounded hu hbdd i (orthoFrame_apply_two (hu i))) hδ₁
  choose N S hSsub hSvol using happrox
  let K (i : Fin m) : Set (Fin 2 → ℝ) := ⋃ pq ∈ S i, dyadicClosedSq (N i) pq.1 pq.2
  let O (i : Fin m) : Set (Fin 2 → ℝ) := ⋃ pq ∈ S i, dyadicSq (N i) pq.1 pq.2
  have hKcomp (i : Fin m) : IsCompact (K i) :=
    (S i).isCompact_biUnion fun pq _ => isCompact_dyadicClosedSq (N i) pq.1 pq.2
  have hKsub (i : Fin m) : K i ⊆ facet2D u c i (orthoFrame (u i)) :=
    iUnion₂_subset fun pq hpq => hSsub i pq hpq
  have hη_pair : ∀ (i j : Fin m), j ≠ i → ∃ ηij > 0, ∀ y ∈ K i,
      inner ℝ (orthoFrame (u i) (WithLp.toLp 2 ![y 0, y 1, c i])) (u j) ≤ c j - ηij := fun i j hji => by
    by_cases hne : (K i).Nonempty
    · have hc : Continuous (fun y : Fin 2 → ℝ =>
          c j - inner ℝ (orthoFrame (u i) (WithLp.toLp 2 ![y 0, y 1, c i])) (u j)) := by
        refine continuous_const.sub (((orthoFrame (u i)).continuous.comp ?_).inner continuous_const)
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun k => ?_)
        fin_cases k
        · exact continuous_apply 0
        · exact continuous_apply 1
        · exact continuous_const
      obtain ⟨y₀, hy₀, hmin⟩ := (hKcomp i).exists_isMinOn hne hc.continuousOn
      have hpos : 0 < c j - inner ℝ (orthoFrame (u i) (WithLp.toLp 2 ![y₀ 0, y₀ 1, c i])) (u j) :=
        sub_pos.mpr (hKsub i hy₀ j hji)
      refine ⟨_, hpos, fun y hy => ?_⟩
      have hle : c j - inner ℝ (orthoFrame (u i) (WithLp.toLp 2 ![y₀ 0, y₀ 1, c i])) (u j) ≤
          c j - inner ℝ (orthoFrame (u i) (WithLp.toLp 2 ![y 0, y 1, c i])) (u j) := hmin hy
      linarith
    · exact ⟨1, one_pos, fun y hy => absurd ⟨y, hy⟩ hne⟩
  have hη_all : ∃ η₀ > 0, ∀ (i j : Fin m), j ≠ i → ∀ y ∈ K i,
      inner ℝ (orthoFrame (u i) (WithLp.toLp 2 ![y 0, y 1, c i])) (u j) ≤ c j - η₀ := by
    let pairs : Finset (Fin m × Fin m) := (Finset.univ ×ˢ Finset.univ).filter fun p => p.2 ≠ p.1
    by_cases hne : pairs.Nonempty
    · let f (p : Fin m × Fin m) : ℝ := if h : p.2 ≠ p.1 then (hη_pair p.1 p.2 h).choose else 1
      let η₀ := pairs.inf' hne f
      have hη₀ : 0 < η₀ := by
        rw [Finset.lt_inf'_iff]; intro p hp
        have hne' : p.2 ≠ p.1 := (Finset.mem_filter.mp hp).2
        simp only [f, dite_eq_left hne']
        exact (hη_pair p.1 p.2 hne').choose_spec.1
      refine ⟨η₀, hη₀, fun i j hji y hy => ?_⟩
      have hle : η₀ ≤ f (i, j) := Finset.inf'_le f
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hji⟩)
      simp only [f, dite_eq_left hji] at hle
      linarith [(hη_pair i j hji).choose_spec.2 y hy]
    · refine ⟨1, one_pos, fun i j hji => ?_⟩
      exact absurd ⟨(i, j), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hji⟩⟩ hne
  obtain ⟨η₀, hη₀, hgap⟩ := hη_all
  let h : ℝ := η₀ / 4
  have hh : 0 < h := by dsimp only [h]; linarith
  let E_A (i : Fin m) : Set Space :=
    let s := (2 : ℝ)⁻¹ ^ (N i)
    ⋃ pq ∈ S i, cuboid ![(pq.1 : ℝ) * s, (pq.2 : ℝ) * s, c i - h]
      ![((pq.1 : ℝ) + 1) * s, ((pq.2 : ℝ) + 1) * s, c i]
  let E_B (i : Fin m) : Set Space :=
    let s := (2 : ℝ)⁻¹ ^ (N i)
    ⋃ pq ∈ S i, cuboid ![(pq.1 : ℝ) * s, (pq.2 : ℝ) * s, c i]
      ![((pq.1 : ℝ) + 1) * s, ((pq.2 : ℝ) + 1) * s, c i + h]
  let A (i : Fin m) : Set Space := orthoFrame (u i) '' E_A i
  let B (i : Fin m) : Set Space := orthoFrame (u i) '' E_B i
  have hEA_blk (i : Fin m) : E_A i ∈ blocks :=
    finset_biUnion_mem_blocks (S i) _ fun _ _ => cuboid_mem_blocks _ _
  have hEB_blk (i : Fin m) : E_B i ∈ blocks :=
    finset_biUnion_mem_blocks (S i) _ fun _ _ => cuboid_mem_blocks _ _
  have mA (i : Fin m) : MeasurableSet (A i) :=
    measurableSet_image_iso' _ (measurableSet_of_mem_blocks (hEA_blk i))
  have bA (i : Fin m) : Bornology.IsBounded (A i) :=
    isBounded_image_iso' _ (isBounded_of_mem_blocks (hEA_blk i))
  have mB (i : Fin m) : MeasurableSet (B i) :=
    measurableSet_image_iso' _ (measurableSet_of_mem_blocks (hEB_blk i))
  have bB (i : Fin m) : Bornology.IsBounded (B i) :=
    isBounded_image_iso' _ (isBounded_of_mem_blocks (hEB_blk i))
  have hAsub (i : Fin m) : A i ⊆ polySet u c := by
    rintro _ ⟨z, hz, rfl⟩ j
    obtain ⟨pq, hpq, hzc⟩ := mem_iUnion₂.mp hz
    have hz0 := hzc 0; have hz1 := hzc 1; have hz2 := hzc 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hz0 hz1 hz2
    let y : Fin 2 → ℝ := ![z 0, z 1]
    have hyK : y ∈ K i := mem_iUnion₂.mpr ⟨pq, hpq, ⟨hz0.1, hz0.2.le, hz1.1, hz1.2.le⟩⟩
    have hzvec : z = WithLp.toLp 2 ![y 0, y 1, c i] + (z 2 - c i) • EuclideanSpace.single 2 1 := by
      ext k; fin_cases k <;> simp [y]
    rw [hzvec, (orthoFrame (u i)).map_add, (orthoFrame (u i)).map_smul,
      orthoFrame_apply_two (hu i), inner_add_left, inner_smul_left, conj_trivial]
    by_cases hji : j = i
    · subst hji
      rw [inner_orthoFrame_eq (hu j), real_inner_self_eq_norm_sq, hu j, one_pow, mul_one]
      linarith
    · have hcs : |inner ℝ (u i) (u j)| ≤ 1 := by
        simpa [hu i, hu j] using abs_real_inner_le_norm (u i) (u j)
      have h1 := hgap i j hji y hyK
      have h2 : (z 2 - c i) * inner ℝ (u i) (u j) ≤ h := by
        have ha : |z 2 - c i| ≤ h := abs_le.mpr ⟨by linarith, by linarith⟩
        calc (z 2 - c i) * inner ℝ (u i) (u j) ≤ |(z 2 - c i) * inner ℝ (u i) (u j)| := le_abs_self _
          _ = |z 2 - c i| * |inner ℝ (u i) (u j)| := abs_mul _ _
          _ ≤ h * 1 := mul_le_mul ha hcs (abs_nonneg _) hh.le
          _ = h := mul_one h
      dsimp only [h] at h2
      linarith
  have hBdisj (i : Fin m) : Disjoint (polySet u c) (B i) := Set.disjoint_left.mpr fun x hx hxB => by
    obtain ⟨z, hz, rfl⟩ := hxB
    obtain ⟨pq, _, hzc⟩ := mem_iUnion₂.mp hz
    have hz2 := hzc 2
    simp only [Matrix.cons_val] at hz2
    have hxi : inner ℝ (orthoFrame (u i) z) (u i) = z 2 := by
      rw [inner_apply_two_eq (orthoFrame_apply_two (hu i)), (orthoFrame (u i)).symm_apply_apply]
    linarith [hx i]
  have hABsep : ∀ i : Fin m, ∀ x ∈ A i ∪ B i, c i - h ≤ inner ℝ x (u i) := fun i x hx => by
    rcases hx with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ <;>
    · rw [inner_apply_two_eq (orthoFrame_apply_two (hu i)), (orthoFrame (u i)).symm_apply_apply]
      obtain ⟨pq, _, hzc⟩ := mem_iUnion₂.mp hz
      have hz2 := hzc 2; simp only [Matrix.cons_val] at hz2; linarith
  have hABother : ∀ (i j : Fin m), j ≠ i → ∀ x ∈ A j ∪ B j,
      inner ℝ x (u i) < c i - 2 * h := fun i j hji x hx => by
    have hmem : ∃ z, x = orthoFrame (u j) z ∧ ∃ pq ∈ S j,
        (pq.1 : ℝ) * (2 : ℝ)⁻¹ ^ (N j) ≤ z 0 ∧ z 0 < ((pq.1 : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (N j) ∧
        (pq.2 : ℝ) * (2 : ℝ)⁻¹ ^ (N j) ≤ z 1 ∧ z 1 < ((pq.2 : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (N j) ∧
        c j - h ≤ z 2 ∧ z 2 < c j + h := by
      rcases hx with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ <;>
      · obtain ⟨pq, hpq, hzc⟩ := mem_iUnion₂.mp hz
        have h0 := hzc 0; have h1 := hzc 1; have h2 := hzc 2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
        exact ⟨z, rfl, pq, hpq, h0.1, h0.2, h1.1, h1.2, by linarith, by linarith⟩
    obtain ⟨z, rfl, pq, hpq, h0l, h0u, h1l, h1u, h2l, h2u⟩ := hmem
    let y : Fin 2 → ℝ := ![z 0, z 1]
    have hyK : y ∈ K j := mem_iUnion₂.mpr ⟨pq, hpq, ⟨h0l, h0u.le, h1l, h1u.le⟩⟩
    have hzvec : z = WithLp.toLp 2 ![y 0, y 1, c j] + (z 2 - c j) • EuclideanSpace.single 2 1 := by
      ext k; fin_cases k <;> simp [y]
    rw [hzvec, (orthoFrame (u j)).map_add, (orthoFrame (u j)).map_smul,
      orthoFrame_apply_two (hu j), inner_add_left, inner_smul_left, conj_trivial]
    have hcs : |inner ℝ (u j) (u i)| ≤ 1 := by
      simpa [hu j, hu i] using abs_real_inner_le_norm (u j) (u i)
    have h1 := hgap j i hji.symm y hyK
    have h2 : (z 2 - c j) * inner ℝ (u j) (u i) ≤ h := by
      have ha : |z 2 - c j| ≤ h := abs_le.mpr ⟨by linarith, by linarith⟩
      calc (z 2 - c j) * inner ℝ (u j) (u i) ≤ |(z 2 - c j) * inner ℝ (u j) (u i)| := le_abs_self _
        _ = |z 2 - c j| * |inner ℝ (u j) (u i)| := abs_mul _ _
        _ ≤ h * 1 := mul_le_mul ha hcs (abs_nonneg _) hh.le
        _ = h := mul_one h
    dsimp only [h] at h2 ⊢
    linarith
  have hsepA := perSquare_iUnion_separated hs hrot hshare hη hblk A mA bA fun i =>
    ⟨u i, c i - 2 * h, c i - h, hu i, by linarith, fun x hx => hABsep i x (Or.inl hx),
      fun j hji y hy => hABother i j hji y (Or.inl hy)⟩
  have hsepB := perSquare_iUnion_separated hs hrot hshare hη hblk B mB bB fun i =>
    ⟨u i, c i - 2 * h, c i - h, hu i, by linarith, fun x hx => hABsep i x (Or.inr hx),
      fun j hji y hy => hABother i j hji y (Or.inr hy)⟩
  have hsepAB := perSquare_iUnion_separated hs hrot hshare hη hblk (fun i => A i ∪ B i)
    (fun i => (mA i).union (mB i)) (fun i => (bA i).union (bB i)) fun i =>
    ⟨u i, c i - 2 * h, c i - h, hu i, by linarith, hABsep i, hABother i⟩
  have hterm (i : Fin m) :
      Tendsto (fun t => perSquare s (A i) t + perSquare s (B i) t - perSquare s (A i ∪ B i) t)
        atTop (𝓝 (2 * σ * volume.real (O i))) := by
    have hrotEq (X : Set Space) (hX : X ∈ blocks) :
        Tendsto (perSquare s (orthoFrame (u i) '' X)) atTop (𝓝 (σ * blockWallArea X)) := by
      refine (tendsto_div_sq_of_hasBlockSurfaceFactor hblk hX).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [perSquare, perSquare, grown_image_iso',
        hrot (orthoFrame (u i)) _ (measurableSet_grown' ht (measurableSet_of_mem_blocks hX))
          (isBounded_grown' t (isBounded_of_mem_blocks hX))]
    have hU : A i ∪ B i = orthoFrame (u i) '' (E_A i ∪ E_B i) := (image_union _ _ _).symm
    rw [hU]
    have hcomb := ((hrotEq _ (hEA_blk i)).add (hrotEq _ (hEB_blk i))).sub
      (hrotEq _ (union_mem_blocks (hEA_blk i) (hEB_blk i)))
    have hbw : blockWallArea (E_A i) + blockWallArea (E_B i) - blockWallArea (E_A i ∪ E_B i) =
        2 * volume.real (O i) := by
      refine blockWallArea_split_z (hEA_blk i) (hEB_blk i) hh
        (Finset.measurableSet_biUnion _ fun pq _ => measurableSet_dyadicSq (N i) pq.1 pq.2)
        (fun x hx => by
          obtain ⟨pq, _, hxc⟩ := mem_iUnion₂.mp hx; simpa using (hxc 2).2)
        (fun x hx => by
          obtain ⟨pq, _, hxc⟩ := mem_iUnion₂.mp hx; simpa using (hxc 2).1)
        (fun y z hz1 hz2 => by
          simp only [E_A, O, mem_iUnion, exists_prop, dyadicSq]
          refine exists_congr fun pq => and_congr_right fun _ => ?_
          constructor
          · intro hc; exact ⟨(hc 0).1, (hc 0).2, (hc 1).1, (hc 1).2⟩
          · rintro ⟨a0, b0, a1, b1⟩ k; fin_cases k
            · exact ⟨a0, b0⟩
            · exact ⟨a1, b1⟩
            · exact ⟨hz1, hz2⟩)
        (fun y z hz1 hz2 => by
          simp only [E_B, O, mem_iUnion, exists_prop, dyadicSq]
          refine exists_congr fun pq => and_congr_right fun _ => ?_
          constructor
          · intro hc; exact ⟨(hc 0).1, (hc 0).2, (hc 1).1, (hc 1).2⟩
          · rintro ⟨a0, b0, a1, b1⟩ k; fin_cases k
            · exact ⟨a0, b0⟩
            · exact ⟨a1, b1⟩
            · exact ⟨hz1, hz2⟩)
    refine hcomb.trans_eq ?_
    rw [← mul_add, ← mul_sub, hbw]; ring
  have hsum : Tendsto (fun t =>
      (perSquare s (⋃ i, A i) t + perSquare s (⋃ i, B i) t -
        perSquare s ((⋃ i, A i) ∪ (⋃ i, B i)) t) / 2) atTop
      (𝓝 (σ * ∑ i : Fin m, volume.real (O i))) := by
    have hsum_terms : Tendsto (fun t =>
        ∑ i : Fin m, (perSquare s (A i) t + perSquare s (B i) t - perSquare s (A i ∪ B i) t))
        atTop (𝓝 (∑ i : Fin m, 2 * σ * volume.real (O i))) := by
      have hgen : ∀ (S' : Finset (Fin m)), Tendsto (fun t =>
          ∑ i ∈ S', (perSquare s (A i) t + perSquare s (B i) t - perSquare s (A i ∪ B i) t))
          atTop (𝓝 (∑ i ∈ S', 2 * σ * volume.real (O i))) := fun S' => by
        induction S' using Finset.induction_on with
        | empty => simpa using tendsto_const_nhds
        | insert a s' ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hterm a).add ih
      exact hgen Finset.univ
    have htot := ((hsepA.add hsepB).sub hsepAB).add hsum_terms
    have hdiv := htot.div_const 2
    refine hdiv.congr' (Eventually.of_forall fun t => ?_) |>.trans_eq ?_
    · have hu : (⋃ i : Fin m, A i) ∪ (⋃ i : Fin m, B i) = ⋃ i : Fin m, (A i ∪ B i) :=
        (Set.iUnion_union_distrib A B).symm
      rw [hu, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    · rw [add_zero, sub_zero, zero_add, ← Finset.mul_sum]; ring
  have hvol_close : σ * polyWallArea u c - δ / 2 ≤ σ * ∑ i : Fin m, volume.real (O i) := by
    rw [polyWallArea]
    have h1 : ∑ i : Fin m, (volume.real (facet2D u c i (orthoFrame (u i))) - δ₁) ≤
        ∑ i : Fin m, volume.real (O i) := Finset.sum_le_sum fun i _ => hSvol i
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : σ * ((m : ℝ) * δ₁) ≤ δ / 2 := by
      have h3 : (m : ℝ) * δ₁ = δ / (2 * (σ + 1)) := by
        simp only [δ₁]; field_simp [hmpos.ne']
      rw [h3]
      have h4 : σ * (δ / (2 * (σ + 1))) ≤ (σ + 1) * (δ / (2 * (σ + 1))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h5 : (σ + 1) * (δ / (2 * (σ + 1))) = δ / 2 := by field_simp
      linarith
    nlinarith
  have hev : ∀ᶠ t in atTop, dist ((perSquare s (⋃ i, A i) t + perSquare s (⋃ i, B i) t -
      perSquare s ((⋃ i, A i) ∪ (⋃ i, B i)) t) / 2)
      (σ * ∑ i : Fin m, volume.real (O i)) < δ / 2 :=
    eventually_atTop.mpr ((Metric.tendsto_atTop.mp hsum) (δ / 2) (by linarith))
  filter_upwards [hev, eventually_gt_atTop 0] with t ht ht0
  rw [Real.dist_eq, abs_lt] at ht
  have hAall : (⋃ i, A i) ⊆ polySet u c := iUnion_subset hAsub
  have hBall : Disjoint (polySet u c) (⋃ i, B i) := disjoint_iUnion_right.mpr hBdisj
  have hmono := shared_mono_region' hs
    (measurableSet_grown' ht0 (MeasurableSet.iUnion mA))
    (isBounded_grown' t (Bornology.isBounded_iUnion.mpr bA))
    (measurableSet_grown' ht0 (polySet_measurable u c))
    (isBounded_grown' t hbdd)
    (measurableSet_grown' ht0 (MeasurableSet.iUnion mB))
    (isBounded_grown' t (Bornology.isBounded_iUnion.mpr bB))
    (measurableSet_grown' ht0 (MeasurableSet.iUnion mB))
    (isBounded_grown' t (Bornology.isBounded_iUnion.mpr bB))
    (image_mono hAall) Subset.rfl
    (disjoint_image_of_injective (smul_right_injective Space ht0.ne') hBall)
  have htri := hs.triangle (grown t (⋃ i, B i)) (grown t (polySet u c))
    (measurableSet_grown' ht0 (MeasurableSet.iUnion mB))
    (isBounded_grown' t (Bornology.isBounded_iUnion.mpr bB))
    (measurableSet_grown' ht0 (polySet_measurable u c))
    (isBounded_grown' t hbdd)
    (disjoint_image_of_injective (smul_right_injective Space ht0.ne') hBall.symm)
  rw [union_comm (grown t (⋃ i, B i)), ← grown_union] at htri
  rw [← grown_union, ← grown_union] at hmono
  have hle : (perSquare s (⋃ i, A i) t + perSquare s (⋃ i, B i) t -
      perSquare s ((⋃ i, A i) ∪ (⋃ i, B i)) t) / 2 ≤ perSquare s (polySet u c) t := by
    simp only [perSquare]
    rw [← add_div, ← sub_div, div_div, div_le_div_iff₀ (by positivity) (sq_pos_of_pos ht0)]
    nlinarith [sq_pos_of_pos ht0, hmono, htri]
  linarith

private theorem plane_cut_shared_limsup {s : Set Space → ℝ} {σ : ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hnull : NullInsensitive s)
    (hblk : HasBlockSurfaceFactor s σ) {m : ℕ} {u : Fin m → Space} {c : Fin m → ℝ}
    (hu : ∀ i, ‖u i‖ = 1) (hbdd : Bornology.IsBounded (polySet u c))
    {v : Space} (hv : ‖v‖ = 1) (d : ℝ)
    (hne : ({y : Fin 2 → ℝ | ∀ i : Fin m,
      inner ℝ (orthoFrame v (WithLp.toLp 2 ![y 0, y 1, d])) (u i) < c i}).Nonempty)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in atTop,
      perSquare s (polySet u c ∩ {x | inner ℝ x v < d}) t +
      perSquare s (polySet u c ∩ {x | inner ℝ x (-v) < -d}) t -
      perSquare s (polySet u c) t ≤
      2 * σ * volume.real {y : Fin 2 → ℝ | ∀ i : Fin m,
        inner ℝ (orthoFrame v (WithLp.toLp 2 ![y 0, y 1, d])) (u i) < c i} + δ := by
  classical
  have hσ0 : 0 ≤ σ := factor_nonneg hs.toIsBlockEntropy (hasSurfaceFactor_of_hasBlockSurfaceFactor hblk)
  let R := orthoFrame v
  have hR : R (EuclideanSpace.single 2 1) = v := orthoFrame_apply_two hv
  let U_cut : Set (Fin 2 → ℝ) := {y | ∀ i : Fin m, inner ℝ (R (WithLp.toLp 2 ![y 0, y 1, d])) (u i) < c i}
  let K_cut : Set (Fin 2 → ℝ) := {y | ∀ i : Fin m, inner ℝ (R (WithLp.toLp 2 ![y 0, y 1, d])) (u i) ≤ c i}
  have hKclosed : IsClosed K_cut := by
    have heq : K_cut = ⋂ i : Fin m,
        (fun y : Fin 2 → ℝ => inner ℝ (R (WithLp.toLp 2 ![y 0, y 1, d])) (u i)) ⁻¹' Iic (c i) := by
      ext y; simp [K_cut]
    rw [heq]
    refine isClosed_iInter fun i => isClosed_Iic.preimage ((R.continuous.comp ?_).inner continuous_const)
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun k => ?_)
    fin_cases k
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_const
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨M₀, hM₀⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hbdd
  have hclM : closure (polySet u c) ⊆ Metric.closedBall 0 M₀ :=
    closure_minimal hM₀ Metric.isClosed_closedBall
  have hKbdd : Bornology.IsBounded K_cut := by
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨M₀, fun y hy => ?_⟩
    have hmemCl : R (WithLp.toLp 2 ![y 0, y 1, d]) ∈ closure (polySet u c) := by
      rw [Metric.mem_closure_iff]
      intro r hr
      set D := ‖(WithLp.toLp 2 ![y 0, y 1, d] : Space) - WithLp.toLp 2 ![y₀ 0, y₀ 1, d]‖ + 1
      have hD0 : 0 < D := by positivity
      set α := min (1 / 2) (r / (2 * D))
      have hα0 : 0 < α := lt_min (by norm_num) (by positivity)
      have hα1 : α < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      let pα := (1 - α) • R (WithLp.toLp 2 ![y 0, y 1, d]) + α • R (WithLp.toLp 2 ![y₀ 0, y₀ 1, d])
      refine ⟨pα, fun i => ?_, ?_⟩
      · simp only [pα, inner_add_left, inner_smul_left, conj_trivial]
        have h1 : (1 - α) * inner ℝ (R (WithLp.toLp 2 ![y 0, y 1, d])) (u i) ≤ (1 - α) * c i :=
          mul_le_mul_of_nonneg_left (hy i) (by linarith)
        have h2 : α * inner ℝ (R (WithLp.toLp 2 ![y₀ 0, y₀ 1, d])) (u i) < α * c i :=
          mul_lt_mul_of_pos_left (hy₀ i) hα0
        linarith
      · rw [dist_eq_norm]
        have hsub : R (WithLp.toLp 2 ![y 0, y 1, d]) - pα =
            α • R (WithLp.toLp 2 ![y 0, y 1, d] - WithLp.toLp 2 ![y₀ 0, y₀ 1, d]) := by
          simp only [pα, R.map_sub, sub_smul, one_smul, smul_sub]; abel
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hα0, R.norm_map]
        have hα2 : α * D ≤ r / 2 := by
          have h1 := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (r / (2 * D))) hD0.le
          have hcan : r / (2 * D) * D = r / 2 := by field_simp [hD0.ne']
          linarith
        have hDlt : ‖(WithLp.toLp 2 ![y 0, y 1, d] : Space) - WithLp.toLp 2 ![y₀ 0, y₀ 1, d]‖ < D := by
          dsimp only [D]; linarith
        nlinarith
    have h1 := hclM hmemCl
    rw [Metric.mem_closedBall, dist_zero_right, R.norm_map] at h1
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h1)]
    intro k
    have hk : ‖(WithLp.toLp 2 ![y 0, y 1, d] : Space) k.castSucc‖ ≤
        ‖(WithLp.toLp 2 ![y 0, y 1, d] : Space)‖ := PiLp.norm_apply_le _ _
    fin_cases k <;> exact hk.trans h1
  have hvolK : volume.real K_cut = volume.real U_cut := by
    have hdiff : volume (K_cut \ U_cut) = 0 := by
      have hsub : K_cut \ U_cut ⊆ ⋃ i : Fin m,
          {y : Fin 2 → ℝ | inner ℝ (R (WithLp.toLp 2 ![y 0, y 1, d])) (u i) = c i} := by
        intro y ⟨hyK, hyU⟩
        simp only [U_cut, mem_ofPred_eq, not_forall, not_lt] at hyU
        obtain ⟨i, hi⟩ := hyU
        exact mem_iUnion.mpr ⟨i, le_antisymm (hyK i) hi⟩
      refine measure_mono_null hsub (measure_iUnion_null fun i => ?_)
      let w := R.symm (u i)
      have hwn : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
        have h1 := norm_sq_eq_sum_coords w
        rw [R.symm.norm_map, hu i, one_pow] at h1; linarith
      have hlin (y : Fin 2 → ℝ) :
          inner ℝ (R (WithLp.toLp 2 ![y 0, y 1, d])) (u i) = w 0 * y 0 + w 1 * y 1 + w 2 * d := by
        rw [← R.symm.inner_map_map, R.symm_apply_apply, inner_eq_sum_coords]
        simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      have heq : {y : Fin 2 → ℝ | inner ℝ (R (WithLp.toLp 2 ![y 0, y 1, d])) (u i) = c i} =
          {y : Fin 2 → ℝ | w 0 * y 0 + w 1 * y 1 = c i - w 2 * d} := by
        ext y; simp only [mem_ofPred_eq, hlin]; constructor <;> intro h <;> linarith
      rw [heq]
      by_cases hab : w 0 ≠ 0 ∨ w 1 ≠ 0
      · exact volume_line2D_zero hab
      · push_neg at hab
        have h0 : {y : Fin 2 → ℝ | w 0 * y 0 + w 1 * y 1 = c i - w 2 * d} = ∅ := by
          ext y; simp only [mem_ofPred_eq, hab.1, hab.2, zero_mul, add_zero, mem_empty_iff_false,
            iff_false]
          have hlt := hy₀ i
          rw [hlin, hab.1, hab.2] at hlt
          linarith
        rw [h0, measure_empty]
    have hsub : U_cut ⊆ K_cut := fun y hy i => (hy i).le
    have hvol : volume K_cut = volume U_cut :=
      measure_congr (ae_eq_set.mpr ⟨hdiff, by rw [Set.diff_eq_empty.mpr hsub, measure_empty]⟩)
    simp only [Measure.real, hvol]
  obtain ⟨N, S, hKint, hOvol⟩ := dyadic_outer_approx hKclosed hKbdd (show 0 < δ / (4 * (σ + 1)) by positivity)
  let O_N : Set (Fin 2 → ℝ) := ⋃ pq ∈ S, dyadicSq N pq.1 pq.2
  have hO_int_open : IsOpen (interior O_N) := isOpen_interior
  let proj2 (x : Space) : Fin 2 → ℝ := fun k => (R.symm x) k.castSucc
  have hproj_cont : Continuous proj2 := continuous_pi fun k =>
    ((EuclideanSpace.proj k.castSucc : Space →L[ℝ] ℝ).continuous).comp R.symm.continuous
  let W : Set Space := closure (polySet u c) \ (proj2 ⁻¹' interior O_N)
  have hWcomp : IsCompact W :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure).diff
      (hO_int_open.preimage hproj_cont)
  have hh_ex : ∃ h > 0, ∀ x ∈ closure (polySet u c), |inner ℝ x v - d| ≤ h → proj2 x ∈ O_N := by
    by_cases hWne : W.Nonempty
    · have hcont : Continuous (fun x : Space => |inner ℝ x v - d|) :=
        ((continuous_id.inner continuous_const).sub continuous_const).abs
      obtain ⟨x₀, hx₀W, hmin⟩ := hWcomp.exists_isMinOn hWne hcont.continuousOn
      have hx₀pos : 0 < |inner ℝ x₀ v - d| := by
        refine abs_pos.mpr (sub_ne_zero.mpr fun heq => hx₀W.2 ?_)
        refine hKint fun i => ?_
        have hcl_i : closure (polySet u c) ⊆ {x : Space | inner ℝ x (u i) ≤ c i} := by
          have hcl_set : IsClosed {x : Space | inner ℝ x (u i) ≤ c i} :=
            isClosed_Iic.preimage (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const)
          exact closure_minimal (fun x hx => (hx i).le) hcl_set
        have hrx : R (WithLp.toLp 2 ![proj2 x₀ 0, proj2 x₀ 1, d]) = x₀ := by
          apply R.symm.injective; rw [R.symm_apply_apply]
          ext k; fin_cases k
          · rfl
          · rfl
          · change d = (R.symm x₀) 2; rw [← inner_apply_two_eq hR, heq]
        rw [hrx]
        exact hcl_i hx₀W.1
      refine ⟨|inner ℝ x₀ v - d| / 2, by linarith, fun x hx hle => ?_⟩
      by_contra hnot
      have hxW : x ∈ W := ⟨hx, fun hint => hnot (interior_subset hint)⟩
      have hminx : |inner ℝ x₀ v - d| ≤ |inner ℝ x v - d| := hmin hxW
      linarith
    · refine ⟨1, one_pos, fun x hx _ => ?_⟩
      by_contra hnot
      exact hWne ⟨x, hx, fun hint => hnot (interior_subset hint)⟩
  obtain ⟨h, hh0, hh_proj⟩ := hh_ex
  let s_step : ℝ := (2 : ℝ)⁻¹ ^ N
  have hObdd : Bornology.IsBounded O_N := by
    refine (Bornology.isBounded_biUnion_finset S).mpr fun pq _ => ?_
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr
      ⟨(|(pq.1 : ℝ)| + |(pq.2 : ℝ)| + 2) * s_step, fun y hy => ?_⟩
    have hy' : (pq.1 : ℝ) * s_step ≤ y 0 ∧ y 0 < ((pq.1 : ℝ) + 1) * s_step ∧
        (pq.2 : ℝ) * s_step ≤ y 1 ∧ y 1 < ((pq.2 : ℝ) + 1) * s_step := hy
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    fin_cases k
    · change ‖y 0‖ ≤ (|(pq.1 : ℝ)| + |(pq.2 : ℝ)| + 2) * s_step; rw [Real.norm_eq_abs, abs_le]
      have ha := le_abs_self (pq.1 : ℝ); have hb := neg_abs_le (pq.1 : ℝ)
      constructor <;> nlinarith [hy'.1, hy'.2.1, show 0 < s_step by positivity, abs_nonneg (pq.2 : ℝ)]
    · change ‖y 1‖ ≤ (|(pq.1 : ℝ)| + |(pq.2 : ℝ)| + 2) * s_step; rw [Real.norm_eq_abs, abs_le]
      have ha := le_abs_self (pq.2 : ℝ); have hb := neg_abs_le (pq.2 : ℝ)
      constructor <;> nlinarith [hy'.2.2.1, hy'.2.2.2, show 0 < s_step by positivity, abs_nonneg (pq.1 : ℝ)]
  obtain ⟨M₁, hM₁⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hObdd
  let M : ℝ := max (max M₀ M₁) 0 + |d| + h + 2
  have hM0 : 0 < M := by positivity
  let E₁ : Set Space :=
    (⋃ pq ∈ S, cuboid ![(pq.1 : ℝ) * s_step, (pq.2 : ℝ) * s_step, d - h]
      ![((pq.1 : ℝ) + 1) * s_step, ((pq.2 : ℝ) + 1) * s_step, d]) ∪
    cuboid ![-M, -M, -M] ![M, M, d - h]
  let E₂ : Set Space :=
    (⋃ pq ∈ S, cuboid ![(pq.1 : ℝ) * s_step, (pq.2 : ℝ) * s_step, d]
      ![((pq.1 : ℝ) + 1) * s_step, ((pq.2 : ℝ) + 1) * s_step, d + h]) ∪
    cuboid ![-M, -M, d + h] ![M, M, M]
  have hE₁ : E₁ ∈ blocks := union_mem_blocks
    (finset_biUnion_mem_blocks S _ fun _ _ => cuboid_mem_blocks _ _) (cuboid_mem_blocks _ _)
  have hE₂ : E₂ ∈ blocks := union_mem_blocks
    (finset_biUnion_mem_blocks S _ fun _ _ => cuboid_mem_blocks _ _) (cuboid_mem_blocks _ _)
  have hbw : blockWallArea E₁ + blockWallArea E₂ - blockWallArea (E₁ ∪ E₂) = 2 * volume.real O_N := by
    refine blockWallArea_split_z hE₁ hE₂ hh0
      (Finset.measurableSet_biUnion _ fun pq _ => measurableSet_dyadicSq N pq.1 pq.2)
      (fun x hx => by
        rcases hx with hx1 | hx2
        · obtain ⟨pq, _, hxc⟩ := mem_iUnion₂.mp hx1; simpa using (hxc 2).2
        · have h2 := (hx2 2).2; simp only [Matrix.cons_val] at h2; linarith)
      (fun x hx => by
        rcases hx with hx1 | hx2
        · obtain ⟨pq, _, hxc⟩ := mem_iUnion₂.mp hx1; simpa using (hxc 2).1
        · have h2 := (hx2 2).1; simp only [Matrix.cons_val] at h2; linarith)
      (fun y z hz1 hz2 => by
        constructor
        · rintro (hx1 | hx2)
          · obtain ⟨pq, hpq, hxc⟩ := mem_iUnion₂.mp hx1
            exact mem_iUnion₂.mpr ⟨pq, hpq, ⟨(hxc 0).1, (hxc 0).2, (hxc 1).1, (hxc 1).2⟩⟩
          · have h2 := (hx2 2).2; simp only [Matrix.cons_val] at h2; linarith
        · intro hyO
          obtain ⟨pq, hpq, hyq⟩ := mem_iUnion₂.mp hyO
          left
          refine mem_iUnion₂.mpr ⟨pq, hpq, fun k => ?_⟩
          fin_cases k
          · exact ⟨hyq.1, hyq.2.1⟩
          · exact ⟨hyq.2.2.1, hyq.2.2.2⟩
          · exact ⟨hz1, hz2⟩)
      (fun y z hz1 hz2 => by
        constructor
        · rintro (hx1 | hx2)
          · obtain ⟨pq, hpq, hxc⟩ := mem_iUnion₂.mp hx1
            exact mem_iUnion₂.mpr ⟨pq, hpq, ⟨(hxc 0).1, (hxc 0).2, (hxc 1).1, (hxc 1).2⟩⟩
          · have h2 := (hx2 2).1; simp only [Matrix.cons_val] at h2; linarith
        · intro hyO
          obtain ⟨pq, hpq, hyq⟩ := mem_iUnion₂.mp hyO
          left
          refine mem_iUnion₂.mpr ⟨pq, hpq, fun k => ?_⟩
          fin_cases k
          · exact ⟨hyq.1, hyq.2.1⟩
          · exact ⟨hyq.2.2.1, hyq.2.2.2⟩
          · exact ⟨hz1, hz2⟩)
  let P₁ := polySet u c ∩ {x | inner ℝ x v < d}
  let P₂cl := polySet u c ∩ {x | d ≤ inner ℝ x v}
  let P₂ := polySet u c ∩ {x | inner ℝ x (-v) < -d}
  have hcoordP : ∀ x ∈ polySet u c, ∀ k : Fin 3, -M ≤ (R.symm x) k ∧ (R.symm x) k < M := fun x hx k => by
    have h1 := hM₀ hx
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 : |(R.symm x) k| ≤ M₀ :=
      le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (R.symm x) k)
        (by simpa [R.symm.norm_map] using h1)
    rw [abs_le] at h2
    have hlt : M₀ < M := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _))
      (by dsimp only [M]; linarith [abs_nonneg d])
    exact ⟨by linarith, by linarith⟩
  have hP₁sub : P₁ ⊆ R '' E₁ := fun x ⟨hxP, hxlt⟩ => by
    rw [mem_ofPred_eq] at hxlt
    refine ⟨R.symm x, ?_, R.apply_symm_apply x⟩
    have hz : (R.symm x) 2 = inner ℝ x v := (inner_apply_two_eq hR x).symm
    rcases lt_or_ge (inner ℝ x v) (d - h) with hlt | hge
    · right
      intro k
      fin_cases k
      · exact hcoordP x hxP 0
      · exact hcoordP x hxP 1
      · simp only [Fin.reduceFinMk, Matrix.cons_val]
        exact ⟨(hcoordP x hxP 2).1, by rw [hz]; exact hlt⟩
    · left
      have hyO : proj2 x ∈ O_N := hh_proj x (subset_closure hxP) (abs_le.mpr ⟨by linarith, by linarith⟩)
      obtain ⟨pq, hpq, hyq⟩ := mem_iUnion₂.mp hyO
      refine mem_iUnion₂.mpr ⟨pq, hpq, fun k => ?_⟩
      fin_cases k
      · exact ⟨hyq.1, hyq.2.1⟩
      · exact ⟨hyq.2.2.1, hyq.2.2.2⟩
      · simp only [Fin.reduceFinMk, Matrix.cons_val]
        exact ⟨by linarith only [hz, hge], by linarith only [hz, hxlt]⟩
  have hP₂sub : P₂cl ⊆ R '' E₂ := fun x ⟨hxP, hxge⟩ => by
    rw [mem_ofPred_eq] at hxge
    refine ⟨R.symm x, ?_, R.apply_symm_apply x⟩
    have hz : (R.symm x) 2 = inner ℝ x v := (inner_apply_two_eq hR x).symm
    rcases lt_or_ge (inner ℝ x v) (d + h) with hlt | hge
    · left
      have hyO : proj2 x ∈ O_N := hh_proj x (subset_closure hxP) (abs_le.mpr ⟨by linarith, by linarith⟩)
      obtain ⟨pq, hpq, hyq⟩ := mem_iUnion₂.mp hyO
      refine mem_iUnion₂.mpr ⟨pq, hpq, fun k => ?_⟩
      fin_cases k
      · exact ⟨hyq.1, hyq.2.1⟩
      · exact ⟨hyq.2.2.1, hyq.2.2.2⟩
      · simp only [Fin.reduceFinMk, Matrix.cons_val]
        exact ⟨by linarith only [hz, hxge], by linarith only [hz, hlt]⟩
    · right
      intro k
      fin_cases k
      · exact hcoordP x hxP 0
      · exact hcoordP x hxP 1
      · simp only [Fin.reduceFinMk, Matrix.cons_val]
        exact ⟨by linarith only [hz, hge], (hcoordP x hxP 2).2⟩
  have hdisjQ : Disjoint (R '' E₁) (R '' E₂) :=
    (disjoint_image_iff R.injective).mpr (Set.disjoint_left.mpr fun x hx1 hx2 => by
      have k1 : x 2 < d := by
        rcases hx1 with h' | h'
        · obtain ⟨pq, _, hxc⟩ := mem_iUnion₂.mp h'; simpa using (hxc 2).2
        · have h2 := (h' 2).2; simp only [Matrix.cons_val] at h2; linarith
      have k2 : d ≤ x 2 := by
        rcases hx2 with h' | h'
        · obtain ⟨pq, _, hxc⟩ := mem_iUnion₂.mp h'; simpa using (hxc 2).1
        · have h2 := (h' 2).1; simp only [Matrix.cons_val] at h2; linarith
      linarith)
  have hrotLim (X : Set Space) (hX : X ∈ blocks) :
      Tendsto (perSquare s (R '' X)) atTop (𝓝 (σ * blockWallArea X)) := by
    refine (tendsto_div_sq_of_hasBlockSurfaceFactor hblk hX).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [perSquare, perSquare, grown_image_iso',
      hrot R _ (measurableSet_grown' ht (measurableSet_of_mem_blocks hX))
        (isBounded_grown' t (isBounded_of_mem_blocks hX))]
  have hQlim : Tendsto (fun t => perSquare s (R '' E₁) t + perSquare s (R '' E₂) t -
      perSquare s (R '' E₁ ∪ R '' E₂) t) atTop (𝓝 (2 * σ * volume.real O_N)) := by
    rw [← image_union]
    have h1 := ((hrotLim E₁ hE₁).add (hrotLim E₂ hE₂)).sub (hrotLim (E₁ ∪ E₂) (union_mem_blocks hE₁ hE₂))
    refine h1.trans_eq ?_
    rw [← mul_add, ← mul_sub, hbw]; ring
  have mP₁ : MeasurableSet P₁ := (polySet_measurable u c).inter
    ((Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).measurable measurableSet_Iio)
  have mP₂cl : MeasurableSet P₂cl := (polySet_measurable u c).inter
    ((Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).measurable measurableSet_Ici)
  have mP₂ : MeasurableSet P₂ := (polySet_measurable u c).inter
    ((Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).measurable measurableSet_Iio)
  have hev : ∀ᶠ t in atTop,
      dist (perSquare s (R '' E₁) t + perSquare s (R '' E₂) t -
        perSquare s (R '' E₁ ∪ R '' E₂) t) (2 * σ * volume.real O_N) < δ / 2 :=
    eventually_atTop.mpr ((Metric.tendsto_atTop.mp hQlim) (δ / 2) (by linarith))
  filter_upwards [hev, eventually_gt_atTop 0] with t ht ht0
  rw [Real.dist_eq, abs_lt] at ht
  have hP₂eq : s (grown t P₂) = s (grown t P₂cl) := by
    refine hnull _ _ (measurableSet_grown' ht0 mP₂) (isBounded_grown' t (hbdd.subset inter_subset_left))
      (measurableSet_grown' ht0 mP₂cl) (isBounded_grown' t (hbdd.subset inter_subset_left)) ?_
    refine measure_mono_null ?_ (volume_plane_zero hv (t * d))
    intro x hx
    have hsub : symmDiff (grown t P₂) (grown t P₂cl) = grown t (symmDiff P₂ P₂cl) :=
      (image_symmDiff (smul_right_injective Space ht0.ne') P₂ P₂cl).symm
    rw [hsub] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hyd : inner ℝ y v = d := by
      simp only [mem_symmDiff, P₂, P₂cl, mem_inter_iff, mem_ofPred_eq, inner_neg_right] at hy
      rcases hy with ⟨⟨_, h1⟩, h2⟩ | ⟨⟨h1, h2⟩, h3⟩
      · exfalso; exact h2 ⟨‹_›, by linarith⟩
      · by_contra hne
        exact h3 ⟨h1, by linarith [lt_of_le_of_ne h2 (Ne.symm hne)]⟩
    rw [mem_ofPred_eq, inner_smul_left, conj_trivial, hyd]
  have hPunion : P₁ ∪ P₂cl = polySet u c := by
    ext x
    simp only [P₁, P₂cl, mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => h.elim And.left And.left, fun hx =>
      (lt_or_ge (inner ℝ x v) d).elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)⟩
  have hmono := shared_mono_region' hs
    (measurableSet_grown' ht0 mP₁) (isBounded_grown' t (hbdd.subset inter_subset_left))
    (measurableSet_grown' ht0 (measurableSet_image_iso' R (measurableSet_of_mem_blocks hE₁)))
    (isBounded_grown' t (isBounded_image_iso' R (isBounded_of_mem_blocks hE₁)))
    (measurableSet_grown' ht0 mP₂cl) (isBounded_grown' t (hbdd.subset inter_subset_left))
    (measurableSet_grown' ht0 (measurableSet_image_iso' R (measurableSet_of_mem_blocks hE₂)))
    (isBounded_grown' t (isBounded_image_iso' R (isBounded_of_mem_blocks hE₂)))
    (image_mono hP₁sub) (image_mono hP₂sub)
    (disjoint_image_of_injective (smul_right_injective Space ht0.ne') hdisjQ)
  rw [← grown_union, ← grown_union, hPunion] at hmono
  have hle : perSquare s P₁ t + perSquare s P₂ t - perSquare s (polySet u c) t ≤
      perSquare s (R '' E₁) t + perSquare s (R '' E₂) t - perSquare s (R '' E₁ ∪ R '' E₂) t := by
    simp only [perSquare, hP₂eq]
    rw [← add_div, ← sub_div, ← add_div, ← sub_div]
    exact div_le_div_of_nonneg_right hmono (sq_nonneg t)
  have hObound : 2 * σ * volume.real O_N ≤ 2 * σ * volume.real U_cut + δ / 2 := by
    rw [← hvolK]
    have h1 : 2 * σ * (δ / (4 * (σ + 1))) ≤ δ / 2 := by
      have h2 : 2 * σ * (δ / (4 * (σ + 1))) ≤ 2 * (σ + 1) * (δ / (4 * (σ + 1))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h3 : 2 * (σ + 1) * (δ / (4 * (σ + 1))) = δ / 2 := by field_simp; ring
      linarith
    nlinarith
  linarith

private theorem poly_add_halfSpace_exists {m : ℕ} (u : Fin m → Space) (c : Fin m → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u) {v : Space} (hv : ‖v‖ = 1) (d : ℝ) :
    ∃ (m' : ℕ) (u' : Fin m' → Space) (c' : Fin m' → ℝ),
      (∀ i, ‖u' i‖ = 1) ∧ Function.Injective u' ∧
      polySet u' c' = polySet u c ∩ {x | inner ℝ x v < d} := by
  classical
  by_cases hex : ∃ i₀ : Fin m, u i₀ = v
  · obtain ⟨i₀, hi₀⟩ := hex
    refine ⟨m, u, Function.update c i₀ (min (c i₀) d), hu, hinj, ?_⟩
    ext x
    simp only [polySet, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨fun i => ?_, ?_⟩
      · by_cases hi : i = i₀
        · subst hi; have := h i; simp only [Function.update_self, lt_min_iff] at this; exact this.1
        · simpa [Function.update_of_ne hi] using h i
      · have := h i₀; simp only [Function.update_self, lt_min_iff, hi₀] at this; exact this.2
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = i₀
      · subst hi; simp only [Function.update_self, lt_min_iff]; exact ⟨h1 i, hi₀.symm ▸ h2⟩
      · simp only [Function.update_of_ne hi]; exact h1 i
  · push_neg at hex
    refine ⟨m + 1, Fin.snoc u v, Fin.snoc c d, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hv
      · simpa using hu j
    · intro i₁ i₂ heq
      refine Fin.lastCases (fun heq => ?_) (fun j₁ heq => ?_) i₁ heq
      · refine Fin.lastCases (fun _ => rfl) (fun j₂ heq => ?_) i₂ heq
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
        exact absurd heq.symm (hex j₂)
      · refine Fin.lastCases (fun heq => ?_) (fun j₂ heq => ?_) i₂ heq
        · simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
          exact absurd heq (hex j₁)
        · simp only [Fin.snoc_castSucc] at heq
          exact congrArg Fin.castSucc (hinj heq)
    · ext x
      simp only [polySet, mem_inter_iff, mem_ofPred_eq]
      constructor
      · intro h
        exact ⟨fun i => by simpa using h i.castSucc, by simpa using h (Fin.last m)⟩
      · rintro ⟨h1, h2⟩ i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa using h2
        · simpa using h1 j

private theorem polyWallArea_split_plane {m m₁ m₂ : ℕ} {u : Fin m → Space} {c : Fin m → ℝ}
    {u₁ : Fin m₁ → Space} {c₁ : Fin m₁ → ℝ} {u₂ : Fin m₂ → Space} {c₂ : Fin m₂ → ℝ}
    (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u)
    (hu₁ : ∀ i, ‖u₁ i‖ = 1) (hinj₁ : Function.Injective u₁)
    (hu₂ : ∀ i, ‖u₂ i‖ = 1) (hinj₂ : Function.Injective u₂)
    (hbdd : Bornology.IsBounded (polySet u c))
    {v : Space} (hv : ‖v‖ = 1) (d : ℝ)
    (hP₁ : polySet u₁ c₁ = polySet u c ∩ {x | inner ℝ x v < d})
    (hP₂ : polySet u₂ c₂ = polySet u c ∩ {x | inner ℝ x (-v) < -d})
    (hne : ({y : Fin 2 → ℝ | ∀ i : Fin m,
      inner ℝ (orthoFrame v (WithLp.toLp 2 ![y 0, y 1, d])) (u i) < c i}).Nonempty) :
    polyWallArea u₁ c₁ + polyWallArea u₂ c₂ =
      polyWallArea u c + 2 * volume.real {y : Fin 2 → ℝ | ∀ i : Fin m,
        inner ℝ (orthoFrame v (WithLp.toLp 2 ![y 0, y 1, d])) (u i) < c i} := by
  classical
  let R := orthoFrame v
  have hR : R (EuclideanSpace.single 2 1) = v := orthoFrame_apply_two hv
  let U_cut : Set (Fin 2 → ℝ) := {y | ∀ i : Fin m, inner ℝ (R (WithLp.toLp 2 ![y 0, y 1, d])) (u i) < c i}
  obtain ⟨y₀, hy₀⟩ := hne
  have hnegv_ne : -v ≠ v := fun h => by
    have h1 : (2 : ℝ) • v = 0 := by
      have hvv : v + v = 0 := by nth_rw 2 [← h]; exact add_neg_cancel v
      rw [two_smul]; exact hvv
    have h2 : ‖(2 : ℝ) • v‖ = 0 := by rw [h1, norm_zero]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos, hv, mul_one] at h2
    norm_num at h2
  have hU_neg : volume.real {y : Fin 2 → ℝ | ∀ i : Fin m,
      inner ℝ (orthoFrame (-v) (WithLp.toLp 2 ![y 0, y 1, -d])) (u i) < c i} = volume.real U_cut := by
    let R' : Space ≃ₗᵢ[ℝ] Space := R.trans (LinearIsometryEquiv.neg ℝ)
    have hR' : R' (EuclideanSpace.single 2 1) = (Fin.snoc u (-v) : Fin (m + 1) → Space) (Fin.last m) := by
      rw [Fin.snoc_last]; simp [R', hR]
    have hO' : orthoFrame (-v) (EuclideanSpace.single 2 1) =
        (Fin.snoc u (-v) : Fin (m + 1) → Space) (Fin.last m) := by
      rw [Fin.snoc_last]; exact orthoFrame_apply_two (by simpa using hv)
    have hF : volume.real (facet2D (Fin.snoc u (-v)) (Fin.snoc c (-d)) (Fin.last m) (orthoFrame (-v))) =
        volume.real (facet2D (Fin.snoc u (-v)) (Fin.snoc c (-d)) (Fin.last m) R') :=
      facet2D_measure_eq_of_apply_two _ _ _ hO' hR'
    have hL : facet2D (Fin.snoc u (-v)) (Fin.snoc c (-d)) (Fin.last m) (orthoFrame (-v)) =
        {y : Fin 2 → ℝ | ∀ i : Fin m,
          inner ℝ (orthoFrame (-v) (WithLp.toLp 2 ![y 0, y 1, -d])) (u i) < c i} := by
      ext y
      simp only [facet2D, Fin.snoc_last, mem_ofPred_eq]
      constructor
      · intro h i; simpa using h i.castSucc (Fin.castSucc_ne_last i)
      · intro h j hj
        refine Fin.lastCases (fun h' => absurd rfl h') (fun i _ => by simpa using h i) j hj
    have hRset : facet2D (Fin.snoc u (-v)) (Fin.snoc c (-d)) (Fin.last m) R' =
        (fun y : Fin 2 → ℝ => -y) ⁻¹' U_cut := by
      ext y
      simp only [facet2D, Fin.snoc_last, mem_ofPred_eq, mem_preimage, U_cut]
      have hvec : R' (WithLp.toLp 2 ![y 0, y 1, -d]) = R (WithLp.toLp 2 ![-y 0, -y 1, d]) := by
        have h1 : -(WithLp.toLp 2 ![y 0, y 1, -d] : Space) = WithLp.toLp 2 ![-y 0, -y 1, d] := by
          ext k; fin_cases k <;> simp
        change -(R (WithLp.toLp 2 ![y 0, y 1, -d])) = R (WithLp.toLp 2 ![-y 0, -y 1, d])
        rw [← map_neg R, h1]
      constructor
      · intro h i; have hi := h i.castSucc (Fin.castSucc_ne_last i); simpa [hvec] using hi
      · intro h j hj
        refine Fin.lastCases (fun h' => absurd rfl h') (fun i _ => by
          simpa [hvec] using h i) j hj
    rw [← hL, hF, hRset, Measure.real, Measure.real]
    have hneg_mp : MeasurePreserving (fun y : Fin 2 → ℝ => -y) volume volume :=
      Measure.measurePreserving_neg volume
    have mU : MeasurableSet U_cut := by
      have heq : U_cut = facet2D (Fin.snoc u v) (Fin.snoc c d) (Fin.last m) R := by
        ext y; simp only [U_cut, facet2D, Fin.snoc_last, mem_ofPred_eq]
        constructor
        · intro h j hj
          exact Fin.lastCases (fun h' => absurd rfl h') (fun i _ => by simpa using h i) j hj
        · intro h i; simpa using h i.castSucc (Fin.castSucc_ne_last i)
      rw [heq]; exact (facet2D_isOpen _ _ _ _).measurableSet
    rw [hneg_mp.measure_preimage mU.nullMeasurableSet]
  have hcanon (w : Space) (hw : ‖w‖ = 1) (e : ℝ) (w_ne : w = v ∧ e = d ∨ w = -v ∧ e = -d)
      {m' : ℕ} {u' : Fin m' → Space} {c' : Fin m' → ℝ}
      (hu' : ∀ i, ‖u' i‖ = 1) (hinj' : Function.Injective u')
      (hP' : polySet u' c' = polySet u c ∩ {x | inner ℝ x w < e}) :
      polyWallArea u' c' =
        (∑ i : Fin m, if u i = w then volume.real U_cut
          else volume.real (facet2D u c i (orthoFrame (u i)) ∩
            {y | inner ℝ (orthoFrame (u i) (WithLp.toLp 2 ![y 0, y 1, c i])) w < e})) +
        (if ∃ i : Fin m, u i = w then 0 else volume.real U_cut) := by
    have hcut_area : volume.real {y : Fin 2 → ℝ | ∀ i : Fin m,
        inner ℝ (orthoFrame w (WithLp.toLp 2 ![y 0, y 1, e])) (u i) < c i} = volume.real U_cut := by
      rcases w_ne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact hU_neg
    have hlt_w : ∀ i : Fin m, u i = w → e < c i := fun i hui => by
      have h1 := hy₀ i
      rcases w_ne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hui, inner_orthoFrame_eq hv] at h1; exact h1
      · rw [hui, inner_neg_right, inner_orthoFrame_eq hv] at h1; exact h1
    by_cases hex : ∃ i₀ : Fin m, u i₀ = w
    · obtain ⟨i₀, hi₀⟩ := hex
      have hlt0 : e < c i₀ := hlt_w i₀ hi₀
      have hc' : polySet u (Function.update c i₀ e) = polySet u' c' := by
        rw [hP']
        ext x; simp only [polySet, mem_inter_iff, mem_ofPred_eq]
        constructor
        · intro h
          refine ⟨fun i => ?_, ?_⟩
          · by_cases hi : i = i₀
            · subst hi; have := h i; simp only [Function.update_self] at this; linarith
            · simpa [Function.update_of_ne hi] using h i
          · have := h i₀; simp only [Function.update_self, hi₀] at this; exact this
        · rintro ⟨h1, h2⟩ i
          by_cases hi : i = i₀
          · subst hi; simp only [Function.update_self]; rwa [hi₀]
          · simp only [Function.update_of_ne hi]; exact h1 i
      rw [← polyWallArea_eq_of_polySet_eq hu hinj hu' hinj' hc', polyWallArea,
        if_pos ⟨i₀, hi₀⟩, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i = i₀
      · subst hi
        rw [if_pos hi₀, ← hcut_area]
        congr 1
        ext y
        simp only [facet2D, Function.update_self, mem_ofPred_eq]
        constructor
        · intro h j
          by_cases hj : j = i
          · subst hj; rw [hi₀, inner_orthoFrame_eq hw]; exact hlt0
          · simpa [Function.update_of_ne hj, hi₀] using h j hj
        · intro h j hj
          simpa [Function.update_of_ne hj, hi₀] using h j
      · have hne_w : u i ≠ w := fun h => hi (hinj (h.trans hi₀.symm))
        rw [if_neg hne_w]
        congr 1
        ext y
        simp only [facet2D, Function.update_of_ne hi, mem_inter_iff, mem_ofPred_eq]
        constructor
        · intro h
          refine ⟨fun j hj => ?_, ?_⟩
          · by_cases hji0 : j = i₀
            · subst hji0; have := h j hj; simp only [Function.update_self] at this; linarith
            · simpa [Function.update_of_ne hji0] using h j hj
          · have := h i₀ (Ne.symm hi); simpa [Function.update_self, hi₀] using this
        · rintro ⟨h1, h2⟩ j hj
          by_cases hji0 : j = i₀
          · subst hji0; simpa [Function.update_self, hi₀] using h2
          · simpa [Function.update_of_ne hji0] using h1 j hj
    · push_neg at hex
      have hinj_s : Function.Injective (Fin.snoc u w) := by
        intro a b hab
        refine Fin.lastCases (fun hab => ?_) (fun a' hab => ?_) a hab
        · refine Fin.lastCases (fun _ => rfl) (fun b' hab => ?_) b hab
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact absurd hab.symm (hex b')
        · refine Fin.lastCases (fun hab => ?_) (fun b' hab => ?_) b hab
          · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
            exact absurd hab (hex a')
          · simp only [Fin.snoc_castSucc] at hab
            exact congrArg Fin.castSucc (hinj hab)
      have hu_s : ∀ i : Fin (m + 1), ‖(Fin.snoc u w : Fin (m + 1) → Space) i‖ = 1 := fun i =>
        Fin.lastCases (by rw [Fin.snoc_last]; exact hw) (fun j => by rw [Fin.snoc_castSucc]; exact hu j) i
      have hs_eq : polySet (Fin.snoc u w) (Fin.snoc c e) = polySet u' c' := by
        rw [hP']
        ext x; simp only [polySet, mem_inter_iff, mem_ofPred_eq]
        constructor
        · intro h
          exact ⟨fun i => by simpa using h i.castSucc, by simpa using h (Fin.last m)⟩
        · rintro ⟨h1, h2⟩ i
          refine Fin.lastCases (by rw [Fin.snoc_last, Fin.snoc_last]; exact h2)
            (fun j => by rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact h1 j) i
      rw [← polyWallArea_eq_of_polySet_eq hu_s hinj_s hu' hinj' hs_eq, polyWallArea,
        Fin.sum_univ_castSucc, if_neg (by intro ⟨i, hi⟩; exact hex i hi)]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [if_neg (hex i)]
        congr 1
        ext y
        simp only [facet2D, Fin.snoc_castSucc, mem_inter_iff, mem_ofPred_eq]
        constructor
        · intro h
          exact ⟨fun j hj => by simpa using h j.castSucc (by simpa using hj),
            by simpa using h (Fin.last m) (Fin.castSucc_ne_last i).symm⟩
        · rintro ⟨h1, h2⟩ j hj
          refine Fin.lastCases (fun _ => by simpa using h2)
            (fun j' hj' => by simpa using h1 j' (by simpa using hj')) j hj
      · rw [← hcut_area]
        congr 1
        ext y
        simp only [facet2D, Fin.snoc_last, mem_ofPred_eq]
        constructor
        · intro h i; simpa using h i.castSucc (Fin.castSucc_ne_last i)
        · intro h j hj
          refine Fin.lastCases (fun h' => absurd rfl h') (fun i _ => by simpa using h i) j hj
  rw [hcanon v hv d (Or.inl ⟨rfl, rfl⟩) hu₁ hinj₁ hP₁,
    hcanon (-v) (by simpa using hv) (-d) (Or.inr ⟨rfl, rfl⟩) hu₂ hinj₂ hP₂]
  have hterm_add (i : Fin m) :
      (if u i = v then volume.real U_cut
        else volume.real (facet2D u c i (orthoFrame (u i)) ∩
          {y | inner ℝ (orthoFrame (u i) (WithLp.toLp 2 ![y 0, y 1, c i])) v < d})) +
      (if u i = -v then volume.real U_cut
        else volume.real (facet2D u c i (orthoFrame (u i)) ∩
          {y | inner ℝ (orthoFrame (u i) (WithLp.toLp 2 ![y 0, y 1, c i])) (-v) < -d})) =
      volume.real (facet2D u c i (orthoFrame (u i))) +
        (if u i = v then volume.real U_cut else 0) +
        (if u i = -v then volume.real U_cut else 0) := by
    by_cases hv1 : u i = v
    · have hv2 : u i ≠ -v := fun h => hnegv_ne (h.symm.trans hv1)
      rw [if_pos hv1, if_neg hv2, if_pos hv1, if_neg hv2, add_zero]
      have hlt : d < c i := by
        have h1 := hy₀ i; rwa [hv1, inner_orthoFrame_eq hv] at h1
      have hfull : facet2D u c i (orthoFrame (u i)) ∩
          {y | inner ℝ (orthoFrame (u i) (WithLp.toLp 2 ![y 0, y 1, c i])) (-v) < -d} =
          facet2D u c i (orthoFrame (u i)) := by
        refine inter_eq_left.mpr fun y _ => ?_
        rw [mem_ofPred_eq, inner_neg_right, ← hv1, inner_orthoFrame_eq (hu i)]
        linarith
      rw [hfull]; ring
    · by_cases hv2 : u i = -v
      · rw [if_neg hv1, if_pos hv2, if_neg hv1, if_pos hv2, add_zero]
        have hlt : -d < c i := by
          have h1 := hy₀ i; rwa [hv2, inner_neg_right, inner_orthoFrame_eq hv] at h1
        have hfull : facet2D u c i (orthoFrame (u i)) ∩
            {y | inner ℝ (orthoFrame (u i) (WithLp.toLp 2 ![y 0, y 1, c i])) v < d} =
            facet2D u c i (orthoFrame (u i)) := by
          refine inter_eq_left.mpr fun y _ => ?_
          rw [mem_ofPred_eq, show v = -(u i) by rw [hv2, neg_neg], inner_neg_right,
            inner_orthoFrame_eq (hu i)]
          linarith
        rw [hfull]
      · rw [if_neg hv1, if_neg hv2, if_neg hv1, if_neg hv2, add_zero, add_zero]
        let F := facet2D u c i (orthoFrame (u i))
        let R_i := orthoFrame (u i)
        let A := F ∩ {y | inner ℝ (R_i (WithLp.toLp 2 ![y 0, y 1, c i])) v < d}
        let B := F ∩ {y | inner ℝ (R_i (WithLp.toLp 2 ![y 0, y 1, c i])) (-v) < -d}
        have hdisj : Disjoint A B := Set.disjoint_left.mpr fun y ⟨_, h1⟩ ⟨_, h2⟩ => by
          rw [mem_ofPred_eq] at h1
          rw [mem_ofPred_eq, inner_neg_right] at h2
          linarith
        have hcontB : Continuous (fun y : Fin 2 → ℝ =>
            inner ℝ (R_i (WithLp.toLp 2 ![y 0, y 1, c i])) (-v)) := by
          have hc1 : Continuous (fun y : Fin 2 → ℝ => (WithLp.toLp 2 ![y 0, y 1, c i] : Space)) := by
            refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun k => ?_)
            fin_cases k
            · exact continuous_apply 0
            · exact continuous_apply 1
            · exact continuous_const
          exact (R_i.continuous.comp hc1).inner continuous_const
        have mB : MeasurableSet B := (facet2D_isOpen u c i R_i).measurableSet.inter
          (hcontB.measurable measurableSet_Iio)
        have bF := facet2D_isBounded hu hbdd i (orthoFrame_apply_two (hu i))
        have fA : volume A ≠ ⊤ := (bF.subset inter_subset_left).measure_lt_top.ne
        have fB : volume B ≠ ⊤ := (bF.subset inter_subset_left).measure_lt_top.ne
        rw [← measureReal_union hdisj mB fA fB]
        have hline0 : volume {y : Fin 2 → ℝ | inner ℝ (R_i (WithLp.toLp 2 ![y 0, y 1, c i])) v = d} = 0 := by
          let w := R_i.symm v
          have hlin (y : Fin 2 → ℝ) :
              inner ℝ (R_i (WithLp.toLp 2 ![y 0, y 1, c i])) v = w 0 * y 0 + w 1 * y 1 + w 2 * c i := by
            rw [← R_i.symm.inner_map_map, R_i.symm_apply_apply, inner_eq_sum_coords]
            simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
          have hne01 : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
            by_contra h0; push_neg at h0
            have hwn : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
              have h1 := norm_sq_eq_sum_coords w
              rw [R_i.symm.norm_map, hv, one_pow] at h1; linarith
            rw [h0.1, h0.2] at hwn
            have hw2 : w 2 = 1 ∨ w 2 = -1 := sq_eq_one_iff.mp (by linarith)
            have hv_eq : v = w 2 • u i := by
              have hw_eq : w = w 2 • EuclideanSpace.single 2 1 := by
                ext k; fin_cases k <;> simp [h0.1, h0.2]
              calc v = R_i w := (R_i.apply_symm_apply v).symm
                _ = R_i (w 2 • EuclideanSpace.single 2 1) := by rw [← hw_eq]
                _ = w 2 • R_i (EuclideanSpace.single 2 1) := R_i.map_smul _ _
                _ = w 2 • u i := by rw [orthoFrame_apply_two (hu i)]
            rcases hw2 with h1 | h1
            · rw [h1, one_smul] at hv_eq; exact hv1 hv_eq.symm
            · rw [h1, neg_one_smul] at hv_eq; exact hv2 (by rw [hv_eq, neg_neg])
          have heq : {y : Fin 2 → ℝ | inner ℝ (R_i (WithLp.toLp 2 ![y 0, y 1, c i])) v = d} =
              {y : Fin 2 → ℝ | w 0 * y 0 + w 1 * y 1 = d - w 2 * c i} := by
            ext y; simp only [mem_ofPred_eq, hlin]; constructor <;> intro h <;> linarith
          rw [heq]; exact volume_line2D_zero hne01
        have hvol_eq : volume (A ∪ B) = volume F := by
          refine measure_congr (ae_eq_set.mpr ⟨?_, ?_⟩)
          · rw [Set.diff_eq_empty.mpr (union_subset inter_subset_left inter_subset_left), measure_empty]
          · refine measure_mono_null (fun y ⟨hyF, hyAB⟩ => ?_) hline0
            simp only [A, B, mem_union, mem_inter_iff, mem_ofPred_eq, inner_neg_right,
              not_or, not_and, not_lt] at hyAB
            exact le_antisymm (by linarith [hyAB.2 hyF]) (hyAB.1 hyF)
        simp only [Measure.real, hvol_eq, F]
  have hsum_v : (∑ i : Fin m, if u i = v then volume.real U_cut else 0) +
      (if ∃ i : Fin m, u i = v then 0 else volume.real U_cut) = volume.real U_cut := by
    by_cases hex : ∃ i₀ : Fin m, u i₀ = v
    · obtain ⟨i₀, hi₀⟩ := hex
      rw [if_pos ⟨i₀, hi₀⟩, add_zero, Finset.sum_eq_single i₀]
      · rw [if_pos hi₀]
      · intro j _ hji; rw [if_neg fun h => hji (hinj (h.trans hi₀.symm))]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · rw [if_neg hex, Finset.sum_eq_zero, zero_add]
      intro i _; rw [if_neg fun h => hex ⟨i, h⟩]
  have hsum_nv : (∑ i : Fin m, if u i = -v then volume.real U_cut else 0) +
      (if ∃ i : Fin m, u i = -v then 0 else volume.real U_cut) = volume.real U_cut := by
    by_cases hex : ∃ i₀ : Fin m, u i₀ = -v
    · obtain ⟨i₀, hi₀⟩ := hex
      rw [if_pos ⟨i₀, hi₀⟩, add_zero, Finset.sum_eq_single i₀]
      · rw [if_pos hi₀]
      · intro j _ hji; rw [if_neg fun h => hji (hinj (h.trans hi₀.symm))]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · rw [if_neg hex, Finset.sum_eq_zero, zero_add]
      intro i _; rw [if_neg fun h => hex ⟨i, h⟩]
  have hadd := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => hterm_add i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hadd
  rw [polyWallArea]
  linarith

private theorem polytope_chop_step {s : Set Space → ℝ} {ε σ : ℝ} {η : ℝ → ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hnull : NullInsensitive s)
    (hshare : ShareFadesAcross s ε η) (hη : Tendsto η atTop (𝓝 0))
    (hblk : HasBlockSurfaceFactor s σ) {m : ℕ} {u : Fin m → Space} {c : Fin m → ℝ}
    (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u)
    (hbdd : Bornology.IsBounded (polySet u c))
    (hP : Tendsto (perSquare s (polySet u c)) atTop (𝓝 (σ * polyWallArea u c)))
    {v : Space} (hv : ‖v‖ = 1) (d : ℝ) :
    ∃ (m' : ℕ) (u' : Fin m' → Space) (c' : Fin m' → ℝ),
      (∀ i, ‖u' i‖ = 1) ∧ Function.Injective u' ∧
      polySet u' c' = polySet u c ∩ {x | inner ℝ x v < d} ∧
      Tendsto (perSquare s (polySet u' c')) atTop (𝓝 (σ * polyWallArea u' c')) := by
  obtain ⟨m₁, u₁, c₁, hu₁, hinj₁, hP₁⟩ := poly_add_halfSpace_exists u c hu hinj hv d
  obtain ⟨m₂, u₂, c₂, hu₂, hinj₂, hP₂⟩ :=
    poly_add_halfSpace_exists u c hu hinj (by simpa using hv : ‖-v‖ = 1) (-d)
  refine ⟨m₁, u₁, c₁, hu₁, hinj₁, hP₁, ?_⟩
  let R := orthoFrame v
  have hR : R (EuclideanSpace.single 2 1) = v := orthoFrame_apply_two hv
  let U_cut : Set (Fin 2 → ℝ) := {y | ∀ i : Fin m, inner ℝ (R (WithLp.toLp 2 ![y 0, y 1, d])) (u i) < c i}
  by_cases hne : U_cut.Nonempty
  · have harea := polyWallArea_split_plane hu hinj hu₁ hinj₁ hu₂ hinj₂ hbdd hv d hP₁ hP₂ hne
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hlo1 := polytope_perSquare_liminf_ge hs hrot hshare hη hblk hu₁
      (hP₁ ▸ hbdd.subset inter_subset_left) (show 0 < δ / 4 by linarith)
    have hlo2 := polytope_perSquare_liminf_ge hs hrot hshare hη hblk hu₂
      (hP₂ ▸ hbdd.subset inter_subset_left) (show 0 < δ / 4 by linarith)
    have hup := plane_cut_shared_limsup hs hrot hnull hblk hu hbdd hv d hne (show 0 < δ / 4 by linarith)
    have hPev : ∀ᶠ t in atTop,
        dist (perSquare s (polySet u c) t) (σ * polyWallArea u c) < δ / 4 :=
      eventually_atTop.mpr ((Metric.tendsto_atTop.mp hP) (δ / 4) (by linarith))
    have hev : ∀ᶠ t in atTop,
        σ * polyWallArea u₁ c₁ - δ / 4 ≤ perSquare s (polySet u₁ c₁) t ∧
        σ * polyWallArea u₂ c₂ - δ / 4 ≤ perSquare s (polySet u₂ c₂) t ∧
        perSquare s (polySet u₁ c₁) t + perSquare s (polySet u₂ c₂) t - perSquare s (polySet u c) t ≤
          2 * σ * volume.real U_cut + δ / 4 ∧
        dist (perSquare s (polySet u c) t) (σ * polyWallArea u c) < δ / 4 := by
      filter_upwards [hlo1, hlo2, hup, hPev] with t a1 a2 a3 a4
      rw [hP₁, hP₂]
      exact ⟨by rwa [← hP₁], by rwa [← hP₂], a3, a4⟩
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hev
    refine ⟨t₀, fun t ht => ?_⟩
    obtain ⟨a1, a2, a3, a4⟩ := ht₀ t ht
    rw [Real.dist_eq, abs_lt] at a4 ⊢
    have hσ_area : σ * polyWallArea u₁ c₁ + σ * polyWallArea u₂ c₂ =
        σ * polyWallArea u c + 2 * σ * volume.real U_cut := by
      linear_combination σ * harea
    constructor <;> linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have h_or : polySet u₁ c₁ = ∅ ∨ polySet u₂ c₂ = ∅ := by
      by_contra hboth
      simp only [not_or, Set.ne_empty_iff_nonempty] at hboth
      obtain ⟨x₁, hx₁⟩ := hboth.1
      obtain ⟨x₂, hx₂⟩ := hboth.2
      rw [hP₁] at hx₁; rw [hP₂] at hx₂
      have h1 : inner ℝ x₁ v < d := hx₁.2
      have h2 : d < inner ℝ x₂ v := by have := hx₂.2; rw [mem_ofPred_eq, inner_neg_right] at this; linarith
      set α := (d - inner ℝ x₁ v) / (inner ℝ x₂ v - inner ℝ x₁ v)
      have hα0 : 0 < α := div_pos (by linarith) (by linarith)
      have hα1 : α < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      let x₀ := (1 - α) • x₁ + α • x₂
      have hx₀P : x₀ ∈ polySet u c := polySet_convex u c hx₁.1 hx₂.1 (by linarith) hα0.le (by ring)
      have hx₀v : inner ℝ x₀ v = d := by
        simp only [x₀, inner_add_left, inner_smul_left, conj_trivial]
        have hmul : α * (inner ℝ x₂ v - inner ℝ x₁ v) = d - inner ℝ x₁ v :=
          div_mul_cancel₀ _ (by linarith)
        linarith
      let y : Fin 2 → ℝ := ![(R.symm x₀) 0, (R.symm x₀) 1]
      have hy_eq : R (WithLp.toLp 2 ![y 0, y 1, d]) = x₀ := by
        apply R.symm.injective; rw [R.symm_apply_apply]
        ext k; fin_cases k
        · rfl
        · rfl
        · change d = (R.symm x₀) 2; rw [← inner_apply_two_eq hR, hx₀v]
      have hyU : y ∈ U_cut := fun i => by rw [hy_eq]; exact hx₀P i
      rw [hne] at hyU; exact hyU
    rcases h_or with h1 | h2
    · rw [polyWallArea_eq_zero_of_empty hu₁ h1, h1, mul_zero]
      simpa [blockWallArea_empty, mul_zero] using
        tendsto_div_sq_of_hasBlockSurfaceFactor hblk empty_mem_blocks
    · have hPe : polySet u₁ c₁ = polySet u c := by
        rw [hP₁]
        refine inter_eq_left.mpr fun x hxP => ?_
        rw [mem_ofPred_eq]
        by_contra! hge
        rcases hge.eq_or_lt with heq | hlt
        · obtain ⟨r, hr0, hrsub⟩ := Metric.isOpen_iff.mp (polySet_isOpen u c) x hxP
          let x' := x + (r / 2) • v
          have hx'P : x' ∈ polySet u c := hrsub (by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_pos (by linarith), hv, mul_one]; linarith)
          have hx'2 : x' ∈ polySet u₂ c₂ := by
            rw [hP₂]; refine ⟨hx'P, ?_⟩
            rw [mem_ofPred_eq, inner_neg_right, inner_add_left, inner_smul_left, conj_trivial,
              real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
            linarith
          rw [h2] at hx'2; exact hx'2
        · have hx2 : x ∈ polySet u₂ c₂ := by
            rw [hP₂]; refine ⟨hxP, ?_⟩
            rw [mem_ofPred_eq, inner_neg_right]; linarith
          rw [h2] at hx2; exact hx2
      rw [polyWallArea_eq_of_polySet_eq hu₁ hinj₁ hu hinj hPe, hPe]
      exact hP

private theorem cubePoly_has_surface_factor {s : Set Space → ℝ} {σ : ℝ}
    (hnull : NullInsensitive s) (hblk : HasBlockSurfaceFactor s σ) {M : ℝ} (hM : 0 < M) :
    let u₀ : Fin 6 → Space :=
      ![EuclideanSpace.single 0 1, -(EuclideanSpace.single 0 1),
        EuclideanSpace.single 1 1, -(EuclideanSpace.single 1 1),
        EuclideanSpace.single 2 1, -(EuclideanSpace.single 2 1)]
    let c₀ : Fin 6 → ℝ := fun _ => M
    (∀ i, ‖u₀ i‖ = 1) ∧ Function.Injective u₀ ∧
    Bornology.IsBounded (polySet u₀ c₀) ∧
    (∀ x : Space, x ∈ polySet u₀ c₀ ↔ ∀ j : Fin 3, -M < x j ∧ x j < M) ∧
    Tendsto (perSquare s (polySet u₀ c₀)) atTop (𝓝 (σ * polyWallArea u₀ c₀)) := by
  let u₀ : Fin 6 → Space :=
    ![EuclideanSpace.single 0 1, -(EuclideanSpace.single 0 1),
      EuclideanSpace.single 1 1, -(EuclideanSpace.single 1 1),
      EuclideanSpace.single 2 1, -(EuclideanSpace.single 2 1)]
  let c₀ : Fin 6 → ℝ := fun _ => M
  have hu₀ : ∀ i, ‖u₀ i‖ = 1 := fun i => by fin_cases i <;> simp [u₀]
  have hinj₀ : Function.Injective u₀ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | (
      exfalso
      have h0 := congrFun (congrArg WithLp.ofLp hab) 0
      have h1 := congrFun (congrArg WithLp.ofLp hab) 1
      have h2 := congrFun (congrArg WithLp.ofLp hab) 2
      simp [u₀] at h0 h1 h2
      try linarith)
  have hinner_u₀ (x : Space) :
      inner ℝ x (u₀ 0) = x 0 ∧ inner ℝ x (u₀ 1) = -x 0 ∧
      inner ℝ x (u₀ 2) = x 1 ∧ inner ℝ x (u₀ 3) = -x 1 ∧
      inner ℝ x (u₀ 4) = x 2 ∧ inner ℝ x (u₀ 5) = -x 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [u₀, inner_eq_sum_coords]
  have hmem : ∀ x : Space, x ∈ polySet u₀ c₀ ↔ ∀ j : Fin 3, -M < x j ∧ x j < M := fun x => by
    obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hinner_u₀ x
    constructor
    · intro hx j
      fin_cases j
      · change -M < x 0 ∧ x 0 < M
        have a := hx 0; have b := hx 1; change inner ℝ x (u₀ 0) < M at a
        change inner ℝ x (u₀ 1) < M at b; exact ⟨by linarith, by linarith⟩
      · change -M < x 1 ∧ x 1 < M
        have a := hx 2; have b := hx 3; change inner ℝ x (u₀ 2) < M at a
        change inner ℝ x (u₀ 3) < M at b; exact ⟨by linarith, by linarith⟩
      · change -M < x 2 ∧ x 2 < M
        have a := hx 4; have b := hx 5; change inner ℝ x (u₀ 4) < M at a
        change inner ℝ x (u₀ 5) < M at b; exact ⟨by linarith, by linarith⟩
    · intro hx i
      fin_cases i
      · change inner ℝ x (u₀ 0) < M; linarith [(hx 0).2]
      · change inner ℝ x (u₀ 1) < M; linarith [(hx 0).1]
      · change inner ℝ x (u₀ 2) < M; linarith [(hx 1).2]
      · change inner ℝ x (u₀ 3) < M; linarith [(hx 1).1]
      · change inner ℝ x (u₀ 4) < M; linarith [(hx 2).2]
      · change inner ℝ x (u₀ 5) < M; linarith [(hx 2).1]
  have hsubC : polySet u₀ c₀ ⊆ cuboid (fun _ => -M) (fun _ => M) := fun x hx j =>
    ⟨(hmem x |>.mp hx j).1.le, (hmem x |>.mp hx j).2⟩
  have hbdd₀ : Bornology.IsBounded (polySet u₀ c₀) := (isBounded_cuboid _ _).subset hsubC
  have hface_area (i : Fin 6) : volume.real (facet2D u₀ c₀ i (orthoFrame (u₀ i))) = 4 * M ^ 2 := by
    have hsq (R : Space ≃ₗᵢ[ℝ] Space) (hR : R (EuclideanSpace.single 2 1) = u₀ i)
        (hR0 : ∀ y : Fin 2 → ℝ, y ∈ facet2D u₀ c₀ i R ↔ -M < y 0 ∧ y 0 < M ∧ -M < y 1 ∧ y 1 < M) :
        volume.real (facet2D u₀ c₀ i (orthoFrame (u₀ i))) = 4 * M ^ 2 := by
      rw [facet2D_measure_eq_of_apply_two u₀ c₀ i (orthoFrame_apply_two (hu₀ i)) hR]
      have heq : facet2D u₀ c₀ i R = Set.univ.pi ![Ioo (-M) M, Ioo (-M) M] := by
        ext y; rw [hR0]; simp only [mem_univ_pi, Fin.forall_fin_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, mem_Ioo]; tauto
      rw [heq, Measure.real, volume_pi_pi, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Ioo, sub_neg_eq_add,
        ← ENNReal.ofReal_mul (by linarith : 0 ≤ M + M)]
      rw [ENNReal.toReal_ofReal (by positivity)]
      ring
    have hby (R : Space ≃ₗᵢ[ℝ] Space) (hR : R (EuclideanSpace.single 2 1) = u₀ i)
        (hxy : ∀ y : Fin 2 → ℝ,
          (∀ j : Fin 6, j ≠ i → inner ℝ (R (WithLp.toLp 2 ![y 0, y 1, M])) (u₀ j) < M) ↔
          -M < y 0 ∧ y 0 < M ∧ -M < y 1 ∧ y 1 < M) :
        volume.real (facet2D u₀ c₀ i (orthoFrame (u₀ i))) = 4 * M ^ 2 :=
      hsq R hR fun y => hxy y
    fin_cases i
    · refine hby swap02Iso (by ext k; fin_cases k <;> simp [swap02Iso, u₀]) fun y => ?_
      have hv : swap02Iso (WithLp.toLp 2 ![y 0, y 1, M]) = WithLp.toLp 2 ![M, y 1, y 0] := by
        ext k; fin_cases k <;> rfl
      simp_rw [hv]; obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hinner_u₀ (WithLp.toLp 2 ![M, y 1, y 0])
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2 e3 e4 e5
      constructor
      · intro h; exact ⟨by linarith [h 5 (by decide)], by linarith [h 4 (by decide)],
          by linarith [h 3 (by decide)], by linarith [h 2 (by decide)]⟩
      · rintro ⟨a0, b0, a1, b1⟩ j hj; fin_cases j
        · exact absurd rfl hj
        · change inner ℝ _ (u₀ 1) < M; linarith
        · change inner ℝ _ (u₀ 2) < M; linarith
        · change inner ℝ _ (u₀ 3) < M; linarith
        · change inner ℝ _ (u₀ 4) < M; linarith
        · change inner ℝ _ (u₀ 5) < M; linarith
    · refine hby (swap02Iso.trans (LinearIsometryEquiv.neg ℝ))
        (by ext k; fin_cases k <;> simp [swap02Iso, u₀]) fun y => ?_
      have hv : (swap02Iso.trans (LinearIsometryEquiv.neg ℝ)) (WithLp.toLp 2 ![y 0, y 1, M]) =
          WithLp.toLp 2 ![-M, -y 1, -y 0] := by ext k; fin_cases k <;> rfl
      simp_rw [hv]; obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hinner_u₀ (WithLp.toLp 2 ![-M, -y 1, -y 0])
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2 e3 e4 e5
      constructor
      · intro h; exact ⟨by linarith [h 4 (by decide)], by linarith [h 5 (by decide)],
          by linarith [h 2 (by decide)], by linarith [h 3 (by decide)]⟩
      · rintro ⟨a0, b0, a1, b1⟩ j hj; fin_cases j
        · change inner ℝ _ (u₀ 0) < M; linarith
        · exact absurd rfl hj
        · change inner ℝ _ (u₀ 2) < M; linarith
        · change inner ℝ _ (u₀ 3) < M; linarith
        · change inner ℝ _ (u₀ 4) < M; linarith
        · change inner ℝ _ (u₀ 5) < M; linarith
    · refine hby (swap02Iso.trans swap01Iso)
        (by ext k; fin_cases k <;> simp [swap02Iso, swap01Iso, u₀]) fun y => ?_
      have hv : (swap02Iso.trans swap01Iso) (WithLp.toLp 2 ![y 0, y 1, M]) =
          WithLp.toLp 2 ![y 1, M, y 0] := by ext k; fin_cases k <;> rfl
      simp_rw [hv]; obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hinner_u₀ (WithLp.toLp 2 ![y 1, M, y 0])
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2 e3 e4 e5
      constructor
      · intro h; exact ⟨by linarith [h 5 (by decide)], by linarith [h 4 (by decide)],
          by linarith [h 1 (by decide)], by linarith [h 0 (by decide)]⟩
      · rintro ⟨a0, b0, a1, b1⟩ j hj; fin_cases j
        · change inner ℝ _ (u₀ 0) < M; linarith
        · change inner ℝ _ (u₀ 1) < M; linarith
        · exact absurd rfl hj
        · change inner ℝ _ (u₀ 3) < M; linarith
        · change inner ℝ _ (u₀ 4) < M; linarith
        · change inner ℝ _ (u₀ 5) < M; linarith
    · refine hby ((swap02Iso.trans swap01Iso).trans (LinearIsometryEquiv.neg ℝ))
        (by ext k; fin_cases k <;> simp [swap02Iso, swap01Iso, u₀]) fun y => ?_
      have hv : ((swap02Iso.trans swap01Iso).trans (LinearIsometryEquiv.neg ℝ))
          (WithLp.toLp 2 ![y 0, y 1, M]) = WithLp.toLp 2 ![-y 1, -M, -y 0] := by
        ext k; fin_cases k <;> rfl
      simp_rw [hv]; obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hinner_u₀ (WithLp.toLp 2 ![-y 1, -M, -y 0])
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2 e3 e4 e5
      constructor
      · intro h; exact ⟨by linarith [h 4 (by decide)], by linarith [h 5 (by decide)],
          by linarith [h 0 (by decide)], by linarith [h 1 (by decide)]⟩
      · rintro ⟨a0, b0, a1, b1⟩ j hj; fin_cases j
        · change inner ℝ _ (u₀ 0) < M; linarith
        · change inner ℝ _ (u₀ 1) < M; linarith
        · change inner ℝ _ (u₀ 2) < M; linarith
        · exact absurd rfl hj
        · change inner ℝ _ (u₀ 4) < M; linarith
        · change inner ℝ _ (u₀ 5) < M; linarith
    · refine hby (LinearIsometryEquiv.refl ℝ Space) (by ext k; fin_cases k <;> simp [u₀]) fun y => ?_
      have hv : (LinearIsometryEquiv.refl ℝ Space) (WithLp.toLp 2 ![y 0, y 1, M]) =
          WithLp.toLp 2 ![y 0, y 1, M] := rfl
      simp_rw [hv]; obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hinner_u₀ (WithLp.toLp 2 ![y 0, y 1, M])
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2 e3 e4 e5
      constructor
      · intro h; exact ⟨by linarith [h 1 (by decide)], by linarith [h 0 (by decide)],
          by linarith [h 3 (by decide)], by linarith [h 2 (by decide)]⟩
      · rintro ⟨a0, b0, a1, b1⟩ j hj; fin_cases j
        · change inner ℝ _ (u₀ 0) < M; linarith
        · change inner ℝ _ (u₀ 1) < M; linarith
        · change inner ℝ _ (u₀ 2) < M; linarith
        · change inner ℝ _ (u₀ 3) < M; linarith
        · exact absurd rfl hj
        · change inner ℝ _ (u₀ 5) < M; linarith
    · refine hby (LinearIsometryEquiv.neg ℝ) (by ext k; fin_cases k <;> simp [u₀]) fun y => ?_
      have hv : (LinearIsometryEquiv.neg ℝ) (WithLp.toLp 2 ![y 0, y 1, M]) =
          WithLp.toLp 2 ![-y 0, -y 1, -M] := by ext k; fin_cases k <;> rfl
      simp_rw [hv]; obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hinner_u₀ (WithLp.toLp 2 ![-y 0, -y 1, -M])
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2 e3 e4 e5
      constructor
      · intro h; exact ⟨by linarith [h 0 (by decide)], by linarith [h 1 (by decide)],
          by linarith [h 2 (by decide)], by linarith [h 3 (by decide)]⟩
      · rintro ⟨a0, b0, a1, b1⟩ j hj; fin_cases j
        · change inner ℝ _ (u₀ 0) < M; linarith
        · change inner ℝ _ (u₀ 1) < M; linarith
        · change inner ℝ _ (u₀ 2) < M; linarith
        · change inner ℝ _ (u₀ 3) < M; linarith
        · change inner ℝ _ (u₀ 4) < M; linarith
        · exact absurd rfl hj
  have harea : polyWallArea u₀ c₀ = 24 * M ^ 2 := by
    rw [polyWallArea]
    simp_rw [hface_area]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hC_lim : Tendsto (perSquare s (cuboid (fun _ => -M) (fun _ => M))) atTop (𝓝 (σ * (24 * M ^ 2))) := by
    have h1 := tendsto_div_sq_of_hasBlockSurfaceFactor hblk (cuboid_mem_blocks (fun _ => -M) (fun _ => M))
    have hsh : cuboid (fun _ => -M) (fun _ => M) =
        (· + WithLp.toLp 2 ![-M, -M, -M]) '' box (fun _ => 2 * M) := by
      ext x
      constructor
      · intro hx
        refine ⟨x - WithLp.toLp 2 ![-M, -M, -M], fun j => ?_, sub_add_cancel _ _⟩
        have hj := hx j
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.sub_apply,
          Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj ⊢ <;>
          exact ⟨by linarith, by linarith⟩
      · rintro ⟨y, hy, rfl⟩ j
        have hj := hy j
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.add_apply,
          Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj ⊢ <;>
          exact ⟨by linarith, by linarith⟩
    have hbw : blockWallArea (cuboid (fun _ => -M) (fun _ => M)) = 24 * M ^ 2 := by
      rw [hsh, blockWallArea_shift, blockWallArea_box (fun _ => by linarith)]
      simp only [wallArea]; ring
    rwa [hbw] at h1
  refine ⟨hu₀, hinj₀, hbdd₀, hmem, ?_⟩
  rw [harea]
  refine hC_lim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [perSquare]
  congr 1
  refine hnull _ _ (measurableSet_grown' ht (measurableSet_cuboid _ _))
    (isBounded_grown' t (isBounded_cuboid _ _)) (measurableSet_grown' ht (polySet_measurable u₀ c₀))
    (isBounded_grown' t hbdd₀) ?_
  have hsd : symmDiff (grown t (cuboid (fun _ => -M) (fun _ => M))) (grown t (polySet u₀ c₀)) ⊆
      ⋃ j : Fin 3, {x : Space | inner ℝ x (EuclideanSpace.single j 1) = -(t * M)} := by
    rw [grown, grown, ← image_symmDiff (smul_right_injective Space ht.ne')]
    rintro _ ⟨y, hy, rfl⟩
    have hnot : y ∈ cuboid (fun _ => -M) (fun _ => M) ∧ y ∉ polySet u₀ c₀ :=
      hy.elim id fun ⟨h1, h2⟩ => absurd (hsubC h1) h2
    have hex : ∃ j : Fin 3, y j = -M := by
      by_contra hall
      push_neg at hall
      refine hnot.2 ((hmem y).mpr fun j => ?_)
      exact ⟨lt_of_le_of_ne (hnot.1 j).1 (Ne.symm (hall j)), (hnot.1 j).2⟩
    obtain ⟨j, hj⟩ := hex
    refine mem_iUnion.mpr ⟨j, ?_⟩
    rw [mem_ofPred_eq, inner_smul_left, conj_trivial, inner_eq_sum_coords]
    fin_cases j
    · change y 0 = -M at hj; simp [hj]
    · change y 1 = -M at hj; simp [hj]
    · change y 2 = -M at hj; simp [hj]
  exact measure_mono_null hsd (measure_iUnion_null fun j =>
    volume_plane_zero (by simp : ‖(EuclideanSpace.single j (1 : ℝ) : Space)‖ = 1) (-(t * M)))

theorem polytope_has_surface_factor_of_factor {s : Set Space → ℝ} {ε σ : ℝ} {η : ℝ → ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hnull : NullInsensitive s)
    (hε : 0 < ε) (hshare : ShareFadesAcross s ε η) (hη : Tendsto η atTop (𝓝 0))
    (hblk : HasBlockSurfaceFactor s σ) {m : ℕ} {u : Fin m → Space} {c : Fin m → ℝ}
    (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u)
    (hbdd : Bornology.IsBounded (polySet u c)) :
    Tendsto (perSquare s (polySet u c)) atTop (𝓝 (σ * polyWallArea u c)) := by
  have _ := hε
  obtain ⟨M₀, hM₀⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hbdd
  let M : ℝ := max M₀ 0 + 1
  have hM : 0 < M := by positivity
  obtain ⟨hu₀, hinj₀, hbdd₀, hmem₀, hten₀⟩ := cubePoly_has_surface_factor hnull hblk hM
  let u₀ : Fin 6 → Space :=
    ![EuclideanSpace.single 0 1, -(EuclideanSpace.single 0 1),
      EuclideanSpace.single 1 1, -(EuclideanSpace.single 1 1),
      EuclideanSpace.single 2 1, -(EuclideanSpace.single 2 1)]
  let c₀ : Fin 6 → ℝ := fun _ => M
  have hPsub : polySet u c ⊆ polySet u₀ c₀ := fun x hx => (hmem₀ x).mpr fun j => by
    have h1 := hM₀ hx
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 : |x j| ≤ M₀ :=
      le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j) h1
    have hlt : M₀ < M := lt_of_le_of_lt (le_max_left _ _) (by dsimp only [M]; linarith)
    exact abs_lt.mp (lt_of_le_of_lt h2 hlt)
  have hind : ∀ k : ℕ, k ≤ m →
      ∃ (mk : ℕ) (uk : Fin mk → Space) (ck : Fin mk → ℝ),
        (∀ i, ‖uk i‖ = 1) ∧ Function.Injective uk ∧
        polySet uk ck = polySet u₀ c₀ ∩ {x | ∀ i : Fin m, i.val < k → inner ℝ x (u i) < c i} ∧
        Tendsto (perSquare s (polySet uk ck)) atTop (𝓝 (σ * polyWallArea uk ck)) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨6, u₀, c₀, hu₀, hinj₀, ?_, hten₀⟩
      ext x; simp
    | succ k ih =>
      obtain ⟨mk, uk, ck, huk, hinjk, hPk, htenk⟩ := ih (Nat.le_of_succ_le hk)
      have hbddk : Bornology.IsBounded (polySet uk ck) := hPk ▸ hbdd₀.subset inter_subset_left
      let ik : Fin m := ⟨k, hk⟩
      obtain ⟨mk', uk', ck', huk', hinjk', hPk', htenk'⟩ :=
        polytope_chop_step hs hrot hnull hshare hη hblk huk hinjk hbddk htenk (hu ik) (c ik)
      refine ⟨mk', uk', ck', huk', hinjk', ?_, htenk'⟩
      rw [hPk', hPk]
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, and_assoc]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact h1 i hlt
        · have hieq : i = ik := Fin.ext heq
          rwa [hieq]
      · intro h
        exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h ik (Nat.lt_succ_self k)⟩
  obtain ⟨mf, uf, cf, huf, hinjf, hPf, htenf⟩ := hind m le_rfl
  have hPeq : polySet uf cf = polySet u c := by
    rw [hPf]
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, polySet]
    exact ⟨fun ⟨_, h⟩ i => h i i.isLt, fun h => ⟨hPsub h, fun i _ => h i⟩⟩
  rw [polyWallArea_eq_of_polySet_eq huf hinjf hu hinj hPeq, hPeq] at htenf
  exact htenf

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
