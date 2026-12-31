import PhysProof.Physics.Gravity.RoundBodySurfaceFactor

/-! Smooth and Non-Convex Surface Factor — Under round-body rules (shift, O(3), fading, convex monotonicity), convex bodies, separated unions, plane-glued bodies, and convex shells share one factor; flat space, factor size unfixed. -/

open Set Filter Function Topology Asymptotics MeasureTheory PhysProof.Gravity.CellEntropyBound
  PhysProof.Gravity.CellEntropyLimitedFrames PhysProof.Gravity.CellEntropyExamples
  PhysProof.Gravity.BoxEntropy PhysProof.Gravity.LargeBoxEntropy
  PhysProof.Gravity.OneSurfaceFactor PhysProof.Gravity.BoxEntropyExamples
  PhysProof.Gravity.BoxEntropyGrid PhysProof.Gravity.PositiveSurfaceFactor
  PhysProof.Gravity.SurfaceFactorExample PhysProof.Gravity.ZeroFactorExamples
  PhysProof.Gravity.NonBoxSurfaceFactor PhysProof.Gravity.RoundBodySurfaceFactor
open scoped ENNReal

noncomputable section

namespace PhysProof.Gravity.SmoothAndNonConvexSurfaceFactor

def convexWallArea (K : Set Space) : ℝ :=
  sInf {A : ℝ | ∃ (m : ℕ) (u : Fin m → Space) (c : Fin m → ℝ),
    (∀ i, ‖u i‖ = 1) ∧ Function.Injective u ∧ Bornology.IsBounded (polySet u c) ∧
    K ⊆ polySet u c ∧ A = polyWallArea u c}

def ellipsoid (a b c : ℝ) : Set Space :=
  {x | (x 0 / a) ^ 2 + (x 1 / b) ^ 2 + (x 2 / c) ^ 2 < 1}

def hemisphere (R : ℝ) : Set Space :=
  Metric.ball (0 : Space) R ∩ {x | 0 ≤ x 2}

def hemisphereWallArea (R : ℝ) : ℝ :=
  3 * Real.pi * R ^ 2

def capsule (R h : ℝ) : Set Space :=
  Metric.ball (0 : Space) R ∪ cyl R h ∪ Metric.ball (EuclideanSpace.single 2 h) R

def capsuleWallArea (R h : ℝ) : ℝ :=
  4 * Real.pi * R ^ 2 + 2 * Real.pi * R * h

def sphericalShell (R₁ R₂ : ℝ) : Set Space :=
  Metric.ball (0 : Space) R₂ \ Metric.ball (0 : Space) R₁

def sphericalShellWallArea (R₁ R₂ : ℝ) : ℝ :=
  ballWallArea R₂ + ballWallArea R₁

def annularCyl (R₁ R₂ h : ℝ) : Set Space :=
  cyl R₂ h \ cyl R₁ h

def annularCylWallArea (R₁ R₂ h : ℝ) : ℝ :=
  2 * Real.pi * (R₂ ^ 2 - R₁ ^ 2) + 2 * Real.pi * (R₂ + R₁) * h

def spool (R₁ h₁ R₂ h₂ : ℝ) : Set Space :=
  cyl R₂ h₂ ∪ ((· + EuclideanSpace.single 2 h₂) '' cyl R₁ h₁) ∪
    ((· + EuclideanSpace.single 2 (h₂ + h₁)) '' cyl R₂ h₂)

def spoolWallArea (R₁ h₁ R₂ h₂ : ℝ) : ℝ :=
  4 * Real.pi * R₂ ^ 2 + 4 * Real.pi * R₂ * h₂ + 2 * Real.pi * R₁ * h₁ - 2 * Real.pi * R₁ ^ 2

def nestedBallInShell (R₀ R₁ R₂ : ℝ) : Set Space :=
  Metric.ball (0 : Space) R₀ ∪ sphericalShell R₁ R₂

def nestedBallInShellWallArea (R₀ R₁ R₂ : ℝ) : ℝ :=
  ballWallArea R₀ + ballWallArea R₁ + ballWallArea R₂

def halfCutPairs (a : Space) (X : Set Space) : ℝ :=
  cutPairs a X + volume.real (symmDiff X ((· + a) '' X) ∩ {x : Space | 0 ≤ x 0 + x 1 + x 2})

def halfIsoPairs (ε : ℝ) (X : Set Space) : ℝ :=
  ∫ v in Metric.closedBall (0 : Space) ε, halfCutPairs v X

def repairedHalfIso (ε : ℝ) (A : Set (Fin 4 → ℝ)) : ℝ≥0∞ :=
  ⨅ (p : Set Space × Set (Fin 4 → ℝ))
    (_ : MeasurableSet p.1 ∧ Bornology.IsBounded p.1 ∧ SameObservers A (slice 0 p.1 ∪ p.2)),
      ENNReal.ofReal (halfIsoPairs ε p.1) +
        4 * volume (Metric.closedBall (0 : Space) ε) * volume (near ε p.2)

def slabBallCenter (k i j : ℕ) : Space :=
  WithLp.toLp 2
    ![(3 : ℝ) / 2 * (2 : ℝ)⁻¹ ^ (k + 1),
      ((i : ℝ) + 1 / 2) * (2 : ℝ)⁻¹ ^ (k + 1),
      ((j : ℝ) + 1 / 2) * (2 : ℝ)⁻¹ ^ (k + 1)]

def slabBallRadius (k : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ (k + 3)

def infiniteAreaBalls : Set Space :=
  ⋃ (k : ℕ) (i : Fin (2 ^ (k + 1))) (j : Fin (2 ^ (k + 1))),
    Metric.ball (slabBallCenter k i.val j.val) (slabBallRadius k)

theorem hemisphereWallArea_smul (t R : ℝ) :
    hemisphereWallArea (t * R) = t ^ 2 * hemisphereWallArea R := by
  sorry

theorem capsuleWallArea_smul (t R h : ℝ) :
    capsuleWallArea (t * R) (t * h) = t ^ 2 * capsuleWallArea R h := by
  sorry

theorem sphericalShellWallArea_smul (t R₁ R₂ : ℝ) :
    sphericalShellWallArea (t * R₁) (t * R₂) = t ^ 2 * sphericalShellWallArea R₁ R₂ := by
  sorry

theorem annularCylWallArea_smul (t R₁ R₂ h : ℝ) :
    annularCylWallArea (t * R₁) (t * R₂) (t * h) = t ^ 2 * annularCylWallArea R₁ R₂ h := by
  sorry

theorem spoolWallArea_smul (t R₁ h₁ R₂ h₂ : ℝ) :
    spoolWallArea (t * R₁) (t * h₁) (t * R₂) (t * h₂) = t ^ 2 * spoolWallArea R₁ h₁ R₂ h₂ := by
  sorry

theorem nestedBallInShellWallArea_smul (t R₀ R₁ R₂ : ℝ) :
    nestedBallInShellWallArea (t * R₀) (t * R₁) (t * R₂) =
      t ^ 2 * nestedBallInShellWallArea R₀ R₁ R₂ := by
  sorry

theorem sphericalShellWallArea_lt_axisStaircase {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    sphericalShellWallArea R₁ R₂ < 6 * Real.pi * (R₂ ^ 2 + R₁ ^ 2) := by
  sorry

theorem annularCylWallArea_lt_axisStaircase {R₁ R₂ h : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hh : 0 < h) :
    annularCylWallArea R₁ R₂ h < 2 * Real.pi * (R₂ ^ 2 - R₁ ^ 2) + 8 * (R₂ + R₁) * h := by
  sorry

theorem not_convex_sphericalShell {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) :
    ¬ Convex ℝ (sphericalShell R₁ R₂) := by
  sorry

theorem not_convex_annularCyl {R₁ R₂ h : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hh : 0 < h) :
    ¬ Convex ℝ (annularCyl R₁ R₂ h) := by
  sorry

theorem not_convex_spool {R₁ h₁ R₂ h₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hh₁ : 0 < h₁)
    (hh₂ : 0 < h₂) : ¬ Convex ℝ (spool R₁ h₁ R₂ h₂) := by
  sorry

theorem ellipsoid_convex_bounded_interior {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Convex ℝ (ellipsoid a b c) ∧ MeasurableSet (ellipsoid a b c) ∧
      Bornology.IsBounded (ellipsoid a b c) ∧
      Metric.ball (0 : Space) (min a (min b c)) ⊆ ellipsoid a b c := by
  sorry

theorem separated_shared_isLittleO {s : Set Space → ℝ} {σ : ℝ}
    (hs : IsRegionEntropy s) (hblk : HasBlockSurfaceFactor s σ)
    {A B : Set Space} (mA : MeasurableSet A) (bA : Bornology.IsBounded A)
    (mB : MeasurableSet B) (bB : Bornology.IsBounded B)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ x ∈ A, ∀ y ∈ B, δ ≤ ‖x - y‖) :
    (fun t : ℝ => s (grown t A) + s (grown t B) - s (grown t (A ∪ B))) =o[atTop]
      fun t => t ^ 2 := by
  sorry

theorem separated_union_has_surface_factor {s : Set Space → ℝ} {σ L₁ L₂ : ℝ}
    (hs : IsRegionEntropy s) (hblk : HasBlockSurfaceFactor s σ)
    {A B : Set Space} (mA : MeasurableSet A) (bA : Bornology.IsBounded A)
    (mB : MeasurableSet B) (bB : Bornology.IsBounded B)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ x ∈ A, ∀ y ∈ B, δ ≤ ‖x - y‖)
    (hA : Tendsto (perSquare s A) atTop (𝓝 L₁)) (hB : Tendsto (perSquare s B) atTop (𝓝 L₂)) :
    Tendsto (perSquare s (A ∪ B)) atTop (𝓝 (L₁ + L₂)) := by
  sorry

theorem finset_separated_union_has_surface_factor {ι : Type*}
    {s : Set Space → ℝ} {σ : ℝ} (hs : IsRegionEntropy s) (hblk : HasBlockSurfaceFactor s σ)
    (F : Finset ι) (X : ι → Set Space) (L : ι → ℝ)
    (hm : ∀ i ∈ F, MeasurableSet (X i)) (hb : ∀ i ∈ F, Bornology.IsBounded (X i))
    (hsep : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ∃ δ > 0, ∀ x ∈ X i, ∀ y ∈ X j, δ ≤ ‖x - y‖)
    (hL : ∀ i ∈ F, Tendsto (perSquare s (X i)) atTop (𝓝 (L i))) :
    Tendsto (perSquare s (⋃ i ∈ F, X i)) atTop (𝓝 (∑ i ∈ F, L i)) := by
  sorry

theorem plane_gluing_shared_tendsto {s : Set Space → ℝ} {σ : ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hblk : HasBlockSurfaceFactor s σ)
    {X₁ X₂ : Set Space} (m₁ : MeasurableSet X₁) (b₁ : Bornology.IsBounded X₁)
    (m₂ : MeasurableSet X₂) (b₂ : Bornology.IsBounded X₂)
    {v : Space} (hv : ‖v‖ = 1) (d : ℝ)
    (hside₁ : ∀ x ∈ X₁, inner ℝ x v < d) (hside₂ : ∀ x ∈ X₂, d ≤ inner ℝ x v)
    {U : Set (Fin 2 → ℝ)} (hUopen : IsOpen U)
    (hthick : ∀ y ∈ U, ∃ r > 0,
      (∀ y' : Fin 2 → ℝ, dist y' y < r → ∀ z ∈ Ioo (d - r) d,
        orthoFrame v (WithLp.toLp 2 ![y' 0, y' 1, z]) ∈ X₁) ∧
      (∀ y' : Fin 2 → ℝ, dist y' y < r → ∀ z ∈ Ioo d (d + r),
        orthoFrame v (WithLp.toLp 2 ![y' 0, y' 1, z]) ∈ X₂))
    (hnull_bd : volume ({y : Fin 2 → ℝ |
      orthoFrame v (WithLp.toLp 2 ![y 0, y 1, d]) ∈ closure X₁ ∩ closure X₂} \ U) = 0) :
    Tendsto (fun t : ℝ => perSquare s X₁ t + perSquare s X₂ t - perSquare s (X₁ ∪ X₂) t)
      atTop (𝓝 (2 * σ * volume.real U)) := by
  sorry

theorem plane_gluing_has_surface_factor {s : Set Space → ℝ} {σ L₁ L₂ : ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hblk : HasBlockSurfaceFactor s σ)
    {X₁ X₂ : Set Space} (m₁ : MeasurableSet X₁) (b₁ : Bornology.IsBounded X₁)
    (m₂ : MeasurableSet X₂) (b₂ : Bornology.IsBounded X₂)
    {v : Space} (hv : ‖v‖ = 1) (d : ℝ)
    (hside₁ : ∀ x ∈ X₁, inner ℝ x v < d) (hside₂ : ∀ x ∈ X₂, d ≤ inner ℝ x v)
    {U : Set (Fin 2 → ℝ)} (hUopen : IsOpen U)
    (hthick : ∀ y ∈ U, ∃ r > 0,
      (∀ y' : Fin 2 → ℝ, dist y' y < r → ∀ z ∈ Ioo (d - r) d,
        orthoFrame v (WithLp.toLp 2 ![y' 0, y' 1, z]) ∈ X₁) ∧
      (∀ y' : Fin 2 → ℝ, dist y' y < r → ∀ z ∈ Ioo d (d + r),
        orthoFrame v (WithLp.toLp 2 ![y' 0, y' 1, z]) ∈ X₂))
    (hnull_bd : volume ({y : Fin 2 → ℝ |
      orthoFrame v (WithLp.toLp 2 ![y 0, y 1, d]) ∈ closure X₁ ∩ closure X₂} \ U) = 0)
    (h₁ : Tendsto (perSquare s X₁) atTop (𝓝 L₁))
    (h₂ : Tendsto (perSquare s X₂) atTop (𝓝 L₂)) :
    Tendsto (perSquare s (X₁ ∪ X₂)) atTop (𝓝 (L₁ + L₂ - 2 * σ * volume.real U)) := by
  sorry

theorem box_diff_has_surface_factor {s : Set Space → ℝ} {σ L : ℝ}
    (hs : IsRegionEntropy s) (hblk : HasBlockSurfaceFactor s σ)
    {a b : Fin 3 → ℝ} (hab : ∀ j, a j < b j)
    {K : Set Space} (mK : MeasurableSet K) {δ : ℝ} (hδ : 0 < δ)
    (hclear : ∀ x ∈ K, ∀ j : Fin 3, a j + δ ≤ x j ∧ x j ≤ b j - δ)
    (hK : Tendsto (perSquare s K) atTop (𝓝 L)) :
    Tendsto (perSquare s (cuboid a b \ K)) atTop (𝓝 (σ * wallArea (b - a) + L)) := by
  sorry

theorem convexWallArea_mono {K₁ K₂ : Set Space} (hsub : K₁ ⊆ K₂) (hb₂ : Bornology.IsBounded K₂) :
    convexWallArea K₁ ≤ convexWallArea K₂ := by
  sorry

theorem convexWallArea_polySet {m : ℕ} {u : Fin m → Space} {c : Fin m → ℝ}
    (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u) (hbdd : Bornology.IsBounded (polySet u c)) :
    convexWallArea (polySet u c) = polyWallArea u c := by
  sorry

theorem convexWallArea_ball {R : ℝ} (hR : 0 < R) (v : Space) :
    convexWallArea (Metric.ball v R) = ballWallArea R := by
  sorry

theorem convexWallArea_cyl {R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    convexWallArea (cyl R h) = cylWallArea R h := by
  sorry

theorem convexWallArea_hemisphere {R : ℝ} (hR : 0 < R) :
    convexWallArea (hemisphere R) = hemisphereWallArea R := by
  sorry

theorem convexWallArea_capsule {R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    convexWallArea (capsule R h) = capsuleWallArea R h := by
  sorry

theorem convexWallArea_ellipsoid_bounds {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ballWallArea (min a (min b c)) ≤ convexWallArea (ellipsoid a b c) ∧
      convexWallArea (ellipsoid a b c) ≤ ballWallArea (max a (max b c)) := by
  sorry

theorem convexBody_has_surface_factor_of_factor {s : Set Space → ℝ} {ε σ : ℝ} {η : ℝ → ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hnull : NullInsensitive s)
    (hε : 0 < ε) (hshare : ShareFadesAcross s ε η) (hη : Tendsto η atTop (𝓝 0))
    (hblk : HasBlockSurfaceFactor s σ) (hmono : ConvexMonotone s)
    {K : Set Space} (hconv : Convex ℝ K) (mK : MeasurableSet K) (bK : Bornology.IsBounded K)
    {x₀ : Space} {r : ℝ} (hr : 0 < r) (hball : Metric.ball x₀ r ⊆ K) :
    Tendsto (perSquare s K) atTop (𝓝 (σ * convexWallArea K)) := by
  sorry

theorem ellipsoid_has_surface_factor_of_factor {s : Set Space → ℝ} {ε σ : ℝ} {η : ℝ → ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hnull : NullInsensitive s)
    (hε : 0 < ε) (hshare : ShareFadesAcross s ε η) (hη : Tendsto η atTop (𝓝 0))
    (hblk : HasBlockSurfaceFactor s σ) (hmono : ConvexMonotone s)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (Q : Space ≃ₗᵢ[ℝ] Space) (v : Space) :
    Tendsto (perSquare s ((· + v) '' (Q '' ellipsoid a b c))) atTop
      (𝓝 (σ * convexWallArea (ellipsoid a b c))) := by
  sorry

theorem capsule_has_surface_factor_of_factor {s : Set Space → ℝ} {ε σ : ℝ} {η : ℝ → ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hnull : NullInsensitive s)
    (hε : 0 < ε) (hshare : ShareFadesAcross s ε η) (hη : Tendsto η atTop (𝓝 0))
    (hblk : HasBlockSurfaceFactor s σ) (hmono : ConvexMonotone s)
    {R h : ℝ} (hR : 0 < R) (hh : 0 < h) (Q : Space ≃ₗᵢ[ℝ] Space) (v : Space) :
    Tendsto (perSquare s ((· + v) '' (Q '' capsule R h))) atTop
      (𝓝 (σ * capsuleWallArea R h)) := by
  sorry

theorem convex_shell_has_surface_factor_of_factor {s : Set Space → ℝ} {ε σ : ℝ} {η : ℝ → ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hnull : NullInsensitive s)
    (hε : 0 < ε) (hshare : ShareFadesAcross s ε η) (hη : Tendsto η atTop (𝓝 0))
    (hblk : HasBlockSurfaceFactor s σ) (hmono : ConvexMonotone s)
    {K₁ K₂ : Set Space} (hconv₁ : Convex ℝ K₁) (mK₁ : MeasurableSet K₁)
    {x₁ : Space} {r₁ : ℝ} (hr₁ : 0 < r₁) (hball₁ : Metric.ball x₁ r₁ ⊆ K₁)
    (hconv₂ : Convex ℝ K₂) (mK₂ : MeasurableSet K₂) (bK₂ : Bornology.IsBounded K₂)
    {δ : ℝ} (hδ : 0 < δ) (hclear : ∀ x ∈ K₁, Metric.ball x δ ⊆ K₂) :
    Tendsto (perSquare s (K₂ \ K₁)) atTop
      (𝓝 (σ * (convexWallArea K₂ + convexWallArea K₁))) := by
  sorry

theorem sphericalShell_has_surface_factor_of_factor {s : Set Space → ℝ} {ε σ : ℝ} {η : ℝ → ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hnull : NullInsensitive s)
    (hε : 0 < ε) (hshare : ShareFadesAcross s ε η) (hη : Tendsto η atTop (𝓝 0))
    (hblk : HasBlockSurfaceFactor s σ) (hmono : ConvexMonotone s)
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (v₁ v₂ : Space) (hfit : ‖v₁ - v₂‖ + R₁ < R₂) :
    Tendsto (perSquare s (Metric.ball v₂ R₂ \ Metric.ball v₁ R₁)) atTop
      (𝓝 (σ * sphericalShellWallArea R₁ R₂)) := by
  sorry

theorem annularCyl_has_surface_factor_of_factor {s : Set Space → ℝ} {ε σ : ℝ} {η : ℝ → ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hnull : NullInsensitive s)
    (hε : 0 < ε) (hshare : ShareFadesAcross s ε η) (hη : Tendsto η atTop (𝓝 0))
    (hblk : HasBlockSurfaceFactor s σ) (hmono : ConvexMonotone s)
    {R₁ R₂ h : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hh : 0 < h)
    (Q : Space ≃ₗᵢ[ℝ] Space) (v : Space) :
    Tendsto (perSquare s ((· + v) '' (Q '' annularCyl R₁ R₂ h))) atTop
      (𝓝 (σ * annularCylWallArea R₁ R₂ h)) := by
  sorry

theorem spool_has_surface_factor_of_factor {s : Set Space → ℝ} {ε σ : ℝ} {η : ℝ → ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hnull : NullInsensitive s)
    (hε : 0 < ε) (hshare : ShareFadesAcross s ε η) (hη : Tendsto η atTop (𝓝 0))
    (hblk : HasBlockSurfaceFactor s σ) (hmono : ConvexMonotone s)
    {R₁ h₁ R₂ h₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (Q : Space ≃ₗᵢ[ℝ] Space) (v : Space) :
    Tendsto (perSquare s ((· + v) '' (Q '' spool R₁ h₁ R₂ h₂))) atTop
      (𝓝 (σ * spoolWallArea R₁ h₁ R₂ h₂)) := by
  sorry

theorem nestedBallInShell_has_surface_factor_of_factor {s : Set Space → ℝ} {ε σ : ℝ} {η : ℝ → ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hnull : NullInsensitive s)
    (hε : 0 < ε) (hshare : ShareFadesAcross s ε η) (hη : Tendsto η atTop (𝓝 0))
    (hblk : HasBlockSurfaceFactor s σ) (hmono : ConvexMonotone s)
    {R₀ R₁ R₂ : ℝ} (hR₀ : 0 < R₀) (h01 : R₀ < R₁) (h12 : R₁ < R₂) (v : Space) :
    Tendsto (perSquare s ((· + v) '' nestedBallInShell R₀ R₁ R₂)) atTop
      (𝓝 (σ * nestedBallInShellWallArea R₀ R₁ R₂)) := by
  sorry

theorem entropy_has_smoothAndNonConvex_factor {S : Set (Fin 4 → ℝ) → ℝ≥0∞} {ε : ℝ}
    {S₀ : ℝ≥0∞} {η : ℝ → ℝ} (hε : 0 < ε) (hS₀ : S₀ ≠ ⊤)
    (hcell : ∀ Γ, IsCellEntropyUpTo S ε S₀ Γ) (hreg : IsRegionEntropy (atRest S))
    (hrot : RotationInvariant (atRest S)) (hnull : NullInsensitive (atRest S))
    (hshare : ShareFadesAcross (atRest S) ε η) (hη : Tendsto η atTop (𝓝 0))
    (hmono : ConvexMonotone (atRest S)) :
    ∃ σ, 0 ≤ σ ∧ HasBlockSurfaceFactor (atRest S) σ ∧
      (0 < σ ↔ ∃ X ∈ blocks, 0 < atRest S X) ∧
      (∀ {K : Set Space}, Convex ℝ K → MeasurableSet K → Bornology.IsBounded K →
        (∃ (x₀ : Space) (r : ℝ), 0 < r ∧ Metric.ball x₀ r ⊆ K) →
        Tendsto (perSquare (atRest S) K) atTop (𝓝 (σ * convexWallArea K))) ∧
      (∀ {R h : ℝ}, 0 < R → 0 < h → ∀ (Q : Space ≃ₗᵢ[ℝ] Space) (v : Space),
        Tendsto (perSquare (atRest S) ((· + v) '' (Q '' capsule R h))) atTop
          (𝓝 (σ * capsuleWallArea R h))) ∧
      (∀ {K₁ K₂ : Set Space}, Convex ℝ K₁ → MeasurableSet K₁ →
        (∃ (x₁ : Space) (r₁ : ℝ), 0 < r₁ ∧ Metric.ball x₁ r₁ ⊆ K₁) →
        Convex ℝ K₂ → MeasurableSet K₂ → Bornology.IsBounded K₂ →
        (∃ δ > 0, ∀ x ∈ K₁, Metric.ball x δ ⊆ K₂) →
        Tendsto (perSquare (atRest S) (K₂ \ K₁)) atTop
          (𝓝 (σ * (convexWallArea K₂ + convexWallArea K₁)))) ∧
      (∀ {R₁ R₂ : ℝ}, 0 < R₁ → ∀ (v₁ v₂ : Space), ‖v₁ - v₂‖ + R₁ < R₂ →
        Tendsto (perSquare (atRest S) (Metric.ball v₂ R₂ \ Metric.ball v₁ R₁)) atTop
          (𝓝 (σ * sphericalShellWallArea R₁ R₂))) ∧
      (∀ {R₁ R₂ h : ℝ}, 0 < R₁ → R₁ < R₂ → 0 < h → ∀ (Q : Space ≃ₗᵢ[ℝ] Space) (v : Space),
        Tendsto (perSquare (atRest S) ((· + v) '' (Q '' annularCyl R₁ R₂ h))) atTop
          (𝓝 (σ * annularCylWallArea R₁ R₂ h))) ∧
      (∀ {R₁ h₁ R₂ h₂ : ℝ}, 0 < R₁ → R₁ < R₂ → 0 < h₁ → 0 < h₂ →
        ∀ (Q : Space ≃ₗᵢ[ℝ] Space) (v : Space),
          Tendsto (perSquare (atRest S) ((· + v) '' (Q '' spool R₁ h₁ R₂ h₂))) atTop
            (𝓝 (σ * spoolWallArea R₁ h₁ R₂ h₂))) ∧
      (∀ {R₀ R₁ R₂ : ℝ}, 0 < R₀ → R₀ < R₁ → R₁ < R₂ → ∀ (v : Space),
        Tendsto (perSquare (atRest S) ((· + v) '' nestedBallInShell R₀ R₁ R₂)) atTop
          (𝓝 (σ * nestedBallInShellWallArea R₀ R₁ R₂))) ∧
      (∀ {n : ℕ} (K : Fin n → Set Space),
        (∀ i, Convex ℝ (K i) ∧ MeasurableSet (K i) ∧ Bornology.IsBounded (K i) ∧
          ∃ (x₀ : Space) (r : ℝ), 0 < r ∧ Metric.ball x₀ r ⊆ K i) →
        (∀ i j : Fin n, i ≠ j → ∃ δ > 0, ∀ x ∈ K i, ∀ y ∈ K j, δ ≤ ‖x - y‖) →
        Tendsto (perSquare (atRest S) (⋃ i : Fin n, K i)) atTop
          (𝓝 (σ * ∑ i : Fin n, convexWallArea (K i)))) := by
  sorry

theorem isotropic_witness_smooth_and_nonconvex {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧
      HasBlockSurfaceFactor (atRest (repairedIso ε)) σ ∧
      Tendsto (perSquare (atRest (repairedIso ε)) (ellipsoid 1 2 3)) atTop
        (𝓝 (σ * convexWallArea (ellipsoid 1 2 3))) ∧
      Tendsto (perSquare (atRest (repairedIso ε)) (capsule 1 2)) atTop
        (𝓝 (σ * capsuleWallArea 1 2)) ∧
      Tendsto (perSquare (atRest (repairedIso ε)) (sphericalShell 1 2)) atTop
        (𝓝 (σ * sphericalShellWallArea 1 2)) ∧
      Tendsto (perSquare (atRest (repairedIso ε)) (annularCyl 1 2 3)) atTop
        (𝓝 (σ * annularCylWallArea 1 2 3)) ∧
      Tendsto (perSquare (atRest (repairedIso ε)) (spool 1 2 3 1)) atTop
        (𝓝 (σ * spoolWallArea 1 2 3 1)) ∧
      Tendsto (perSquare (atRest (repairedIso ε)) (nestedBallInShell 1 2 3)) atTop
        (𝓝 (σ * nestedBallInShellWallArea 1 2 3)) := by
  sorry

theorem axis_rules_fail_on_nonconvex_shells {ε R₁ R₂ h : ℝ} (hε : 0 < ε) (hR₁ : 0 < R₁)
    (hR : R₁ < R₂) (hh : 0 < h) :
    ∃ S₀ : ℝ≥0∞, S₀ ≠ ⊤ ∧
      (∀ Γ, IsCellEntropyUpTo (repairedAxisRegion ε) ε S₀ Γ) ∧
      IsRegionEntropy (atRest (repairedAxisRegion ε)) ∧
      NullInsensitive (atRest (repairedAxisRegion ε)) ∧
      ShareFadesAcross (atRest (repairedAxisRegion ε)) ε 0 ∧
      SameInAllDirections (atRest (repairedAxisRegion ε)) ∧
      ConvexMonotone (atRest (repairedAxisRegion ε)) ∧
      HasBlockSurfaceFactor (atRest (repairedAxisRegion ε)) ε ∧
      ¬ RotationInvariant (atRest (repairedAxisRegion ε)) ∧
      Tendsto (perSquare (atRest (repairedAxisRegion ε)) (sphericalShell R₁ R₂)) atTop
        (𝓝 (6 * Real.pi * (R₂ ^ 2 + R₁ ^ 2) * ε)) ∧
      ε * sphericalShellWallArea R₁ R₂ < 6 * Real.pi * (R₂ ^ 2 + R₁ ^ 2) * ε ∧
      Tendsto (perSquare (atRest (repairedAxisRegion ε)) (annularCyl R₁ R₂ h)) atTop
        (𝓝 ((2 * Real.pi * (R₂ ^ 2 - R₁ ^ 2) + 8 * (R₂ + R₁) * h) * ε)) ∧
      ε * annularCylWallArea R₁ R₂ h <
        (2 * Real.pi * (R₂ ^ 2 - R₁ ^ 2) + 8 * (R₂ + R₁) * h) * ε := by
  sorry

theorem inhomogeneous_breaks_universal_factor {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    ∃ S₀ : ℝ≥0∞, S₀ ≠ ⊤ ∧
      (∀ Γ, IsCellEntropyUpTo (repairedHalfIso ε) ε S₀ Γ) ∧
      (∀ X, MeasurableSet X → Bornology.IsBounded X → 0 ≤ atRest (repairedHalfIso ε) X) ∧
      (∀ X Y, MeasurableSet X → Bornology.IsBounded X → MeasurableSet Y → Bornology.IsBounded Y →
        atRest (repairedHalfIso ε) (X ∪ Y) + atRest (repairedHalfIso ε) (X ∩ Y) ≤
          atRest (repairedHalfIso ε) X + atRest (repairedHalfIso ε) Y) ∧
      (∀ X Y, MeasurableSet X → Bornology.IsBounded X → MeasurableSet Y → Bornology.IsBounded Y →
        Disjoint X Y →
        atRest (repairedHalfIso ε) X ≤
          atRest (repairedHalfIso ε) (X ∪ Y) + atRest (repairedHalfIso ε) Y) ∧
      NullInsensitive (atRest (repairedHalfIso ε)) ∧
      ShareFadesAcross (atRest (repairedHalfIso ε)) ε 0 ∧
      SameInAllDirections (atRest (repairedHalfIso ε)) ∧
      ¬ IsRegionEntropy (atRest (repairedHalfIso ε)) ∧
      ∃ L : ℝ, 0 < L ∧
        Tendsto (perSquare (atRest (repairedHalfIso ε))
          (Metric.ball (WithLp.toLp 2 ![-2 * R, -2 * R, -2 * R]) R)) atTop (𝓝 L) ∧
        Tendsto (perSquare (atRest (repairedHalfIso ε))
          (Metric.ball (WithLp.toLp 2 ![2 * R, 2 * R, 2 * R]) R)) atTop (𝓝 (2 * L)) := by
  sorry

theorem irregular_open_set_diverges {ε : ℝ} (hε : 0 < ε) :
    IsOpen infiniteAreaBalls ∧ MeasurableSet infiniteAreaBalls ∧
      Bornology.IsBounded infiniteAreaBalls ∧ infiniteAreaBalls ⊆ box 1 ∧
      Tendsto (perSquare (atRest (repairedIso ε)) infiniteAreaBalls) atTop atTop := by
  sorry

assert_pure_kernel convexWallArea
assert_pure_kernel ellipsoid
assert_pure_kernel hemisphere
assert_pure_kernel hemisphereWallArea
assert_pure_kernel capsule
assert_pure_kernel capsuleWallArea
assert_pure_kernel sphericalShell
assert_pure_kernel sphericalShellWallArea
assert_pure_kernel annularCyl
assert_pure_kernel annularCylWallArea
assert_pure_kernel spool
assert_pure_kernel spoolWallArea
assert_pure_kernel nestedBallInShell
assert_pure_kernel nestedBallInShellWallArea
assert_pure_kernel halfCutPairs
assert_pure_kernel halfIsoPairs
assert_pure_kernel repairedHalfIso
assert_pure_kernel slabBallCenter
assert_pure_kernel slabBallRadius
assert_pure_kernel infiniteAreaBalls

end PhysProof.Gravity.SmoothAndNonConvexSurfaceFactor
