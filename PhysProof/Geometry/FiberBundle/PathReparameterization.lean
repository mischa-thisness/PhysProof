import PhysProof.Geometry.FiberBundle.GluedHorizontalLift

/-! Changing the clock of a chartwise horizontal lift — The clock has a genuine continuous derivative. -/

noncomputable section
open Set
namespace PhysProof.UnitaryBundleLift

structure IntervalClock (a b c d : ℝ) where
  time : ℝ → ℝ
  speed : ℝ → ℝ
  maps : MapsTo time (Icc a b) (Icc c d)
  deriv : ∀ t ∈ Icc a b, HasDerivWithinAt time (speed t) (Icc a b) t
  cont_speed : ContinuousOn speed (Icc a b)

namespace IntervalClock
variable {a b c d : ℝ}

theorem continuousOn (θ : IntervalClock a b c d) : ContinuousOn θ.time (Icc a b) :=
  HasDerivWithinAt.continuousOn θ.deriv

def id (a b : ℝ) : IntervalClock a b a b where
  time := fun t => t
  speed := fun _ => 1
  maps := fun _ ht => ht
  deriv := fun t _ => hasDerivWithinAt_id t _
  cont_speed := continuousOn_const

def restrict (θ : IntervalClock a b c d) (hmono : MonotoneOn θ.time (Icc a b))
    {e f : ℝ} (hef : e ≤ f) (hsub : Icc e f ⊆ Icc a b) :
    IntervalClock e f (θ.time e) (θ.time f) where
  time := θ.time
  speed := θ.speed
  maps := fun _ ht => ⟨hmono (hsub ⟨le_rfl, hef⟩) (hsub ht) ht.1,
    hmono (hsub ht) (hsub ⟨hef, le_rfl⟩) ht.2⟩
  deriv := fun t ht => (θ.deriv t (hsub ht)).mono hsub
  cont_speed := θ.cont_speed.mono hsub

end IntervalClock

namespace IntervalPath
variable {a b c d : ℝ}

def reparam (γ : IntervalPath a b) (θ : IntervalClock c d a b) : IntervalPath c d where
  pos := fun t => γ.pos (θ.time t)
  vel := fun t => θ.speed t • γ.vel (θ.time t)
  deriv := fun t ht => (γ.deriv _ (θ.maps ht)).scomp t (θ.deriv t ht) θ.maps
  cont_vel := θ.cont_speed.smul (γ.cont_vel.comp θ.continuousOn θ.maps)

@[simp] theorem reparam_id (γ : IntervalPath a b) : γ.reparam (.id a b) = γ := by
  cases γ
  simp [reparam, IntervalClock.id]

assert_pure_kernel reparam
end IntervalPath

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [StarRing 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸]

namespace OpenPlanarConnection
variable {a b c d : ℝ}

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem Horizontal.reparam {P : OpenPlanarConnection 𝔸} {γ : IntervalPath a b}
    {g : ℝ → 𝔸} (hg : P.Horizontal γ g) (θ : IntervalClock c d a b) :
    P.Horizontal (γ.reparam θ) (fun t => g (θ.time t)) := by
  intro t ht
  simpa only [Function.comp_def, along, IntervalPath.reparam, map_smul,
    smul_mul_assoc, smul_neg] using
    (hg _ (θ.maps ht)).scomp t (θ.deriv t ht) θ.maps

assert_pure_kernel Horizontal.reparam
end OpenPlanarConnection

namespace PlanarTransportAtlas
variable [CompleteSpace 𝔸] {F : (ℝ × ℝ) → Type*} {ι : Type*}
  (B : PlanarTransportAtlas 𝔸 F ι) {a b c d : ℝ}
  (γ : IntervalPath a b) (θ : IntervalClock c d a b)

def reparamLift (f : (t : Icc a b) → F (γ.pos t))
    (t : Icc c d) : F ((γ.reparam θ).pos t) := f ⟨θ.time t, θ.maps t.2⟩

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] [CompleteSpace 𝔸] in
theorem Covers.reparam (hcover : B.Covers γ) : B.Covers (γ.reparam θ) :=
  fun _ ht => hcover _ (θ.maps ht)

theorem reparamLift_initial (hab : a ≤ b) (hcd : c ≤ d) (hstart : θ.time c = a)
    (f : (t : Icc a b) → F (γ.pos t)) :
    HEq (reparamLift γ θ f ⟨c, le_rfl, hcd⟩) (f ⟨a, le_rfl, hab⟩) :=
  congr_arg_heq f (Subtype.ext hstart)

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] [CompleteSpace 𝔸] in
theorem IsHorizontal.reparam (hmono : MonotoneOn θ.time (Icc c d))
    {f : (t : Icc a b) → F (γ.pos t)} (hf : B.IsHorizontal γ f) :
    B.IsHorizontal (γ.reparam θ) (reparamLift γ θ f) := by
  intro e k p
  have he : e ∈ Icc c d := p.subset ⟨le_rfl, p.ordered⟩
  have hk : k ∈ Icc c d := p.subset ⟨p.ordered, le_rfl⟩
  let q : B.Piece γ (θ.time e) (θ.time k) := {
    lower := (θ.maps he).1
    upper := (θ.maps hk).2
    ordered := hmono he hk p.ordered
    chart := p.chart
    contains := by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc p.ordered
        (θ.continuousOn.mono p.subset) hs
      exact p.contains t ht }
  let κ := θ.restrict hmono p.ordered p.subset
  obtain ⟨g, hg, heq⟩ := hf q
  refine ⟨fun t => g (θ.time t), ?_, ?_⟩
  · exact hg.reparam κ
  · intro t ht
    exact heq (θ.time t) (κ.maps ht)

theorem gluedLift_reparam (hmono : MonotoneOn θ.time (Icc c d))
    (q : B.Itinerary γ a b) (r : B.Itinerary (γ.reparam θ) c d)
    (z : F (γ.pos a)) :
    B.gluedLift (γ.reparam θ) r
      (reparamLift γ θ (B.gluedLift γ q z) ⟨c, le_rfl, r.ordered⟩) =
      reparamLift γ θ (B.gluedLift γ q z) :=
  (B.horizontal_unique (γ.reparam θ) r _
    (IsHorizontal.reparam B γ θ hmono (B.gluedLift_horizontal γ q z)) rfl).symm

theorem gluedLift_reparam_final (hmono : MonotoneOn θ.time (Icc c d))
    (hend : θ.time d = b) (q : B.Itinerary γ a b)
    (r : B.Itinerary (γ.reparam θ) c d) (z : F (γ.pos a)) :
    HEq (B.gluedLift (γ.reparam θ) r
      (reparamLift γ θ (B.gluedLift γ q z) ⟨c, le_rfl, r.ordered⟩)
      ⟨d, r.ordered, le_rfl⟩) (q.eval z) := by
  rw [B.gluedLift_reparam γ θ hmono q r z]
  exact (congr_arg_heq (B.gluedLift γ q z) (Subtype.ext hend)).trans
    (heq_of_eq (B.gluedLift_final γ q z))

theorem itinerary_reparam (hmono : MonotoneOn θ.time (Icc c d))
    (hstart : θ.time c = a) (hend : θ.time d = b)
    (q : B.Itinerary γ a b) (r : B.Itinerary (γ.reparam θ) c d)
    (z : F (γ.pos a)) (w : F ((γ.reparam θ).pos c)) (hw : HEq w z) :
    HEq (r.eval w) (q.eval z) := by
  have h := B.gluedLift_reparam_final γ θ hmono hend q r z
  have hs : reparamLift γ θ (B.gluedLift γ q z) ⟨c, le_rfl, r.ordered⟩ = w := by
    exact eq_of_heq ((reparamLift_initial γ θ q.ordered r.ordered hstart _).trans
      ((heq_of_eq (B.gluedLift_initial γ q z)).trans hw.symm))
  rw [hs, B.gluedLift_final] at h
  exact h

assert_pure_kernel IsHorizontal.reparam
assert_pure_kernel gluedLift_reparam
assert_pure_kernel gluedLift_reparam_final
assert_pure_kernel itinerary_reparam

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] [CompleteSpace 𝔸] in
theorem IsHorizontal.reparam_of_clock {f : (t : Icc a b) → F (γ.pos t)}
    (hf : B.IsHorizontal γ f) :
    B.IsHorizontal (γ.reparam θ) (reparamLift γ θ f) := by
  intro e k p
  have hcont := θ.continuousOn.mono p.subset
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr p.ordered) hcont
  obtain ⟨v, hv, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr p.ordered) hcont
  let q : B.Piece γ (θ.time u) (θ.time v) := {
    lower := (θ.maps (p.subset hu)).1
    upper := (θ.maps (p.subset hv)).2
    ordered := hmin hv
    chart := p.chart
    contains := by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := isPreconnected_Icc.intermediate_value hu hv hcont hs
      exact p.contains t ht }
  let κ : IntervalClock e k (θ.time u) (θ.time v) := {
    time := θ.time
    speed := θ.speed
    maps := fun _ ht => ⟨hmin ht, hmax ht⟩
    deriv := fun t ht => (θ.deriv t (p.subset ht)).mono p.subset
    cont_speed := θ.cont_speed.mono p.subset }
  obtain ⟨g, hg, heq⟩ := hf q
  refine ⟨fun t => g (θ.time t), hg.reparam κ, ?_⟩
  intro t ht
  exact heq (θ.time t) (κ.maps ht)

theorem gluedLift_clock (q : B.Itinerary γ a b)
    (r : B.Itinerary (γ.reparam θ) c d) (z : F (γ.pos a)) :
    B.gluedLift (γ.reparam θ) r
      (reparamLift γ θ (B.gluedLift γ q z) ⟨c, le_rfl, r.ordered⟩) =
      reparamLift γ θ (B.gluedLift γ q z) :=
  (B.horizontal_unique (γ.reparam θ) r _
    (IsHorizontal.reparam_of_clock B γ θ (B.gluedLift_horizontal γ q z)) rfl).symm

theorem itinerary_clock (hstart : θ.time c = a) (hend : θ.time d = b)
    (q : B.Itinerary γ a b) (r : B.Itinerary (γ.reparam θ) c d)
    (z : F (γ.pos a)) (w : F ((γ.reparam θ).pos c)) (hw : HEq w z) :
    HEq (r.eval w) (q.eval z) := by
  have hs : reparamLift γ θ (B.gluedLift γ q z) ⟨c, le_rfl, r.ordered⟩ = w := by
    exact eq_of_heq ((reparamLift_initial γ θ q.ordered r.ordered hstart _).trans
      ((heq_of_eq (B.gluedLift_initial γ q z)).trans hw.symm))
  have hg := B.gluedLift_clock γ θ q r z
  rw [hs] at hg
  have h : HEq (reparamLift γ θ (B.gluedLift γ q z) ⟨d, r.ordered, le_rfl⟩)
      (q.eval z) :=
    (congr_arg_heq (B.gluedLift γ q z) (Subtype.ext hend)).trans
      (heq_of_eq (B.gluedLift_final γ q z))
  rw [← hg, B.gluedLift_final] at h
  exact h

assert_pure_kernel IsHorizontal.reparam_of_clock
assert_pure_kernel gluedLift_clock
assert_pure_kernel itinerary_clock
end PlanarTransportAtlas
end PhysProof.UnitaryBundleLift
