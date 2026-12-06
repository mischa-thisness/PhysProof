import PhysProof.Geometry.FiberBundle.ChartedPathTransport

/-! A horizontal lift assembled from open charts — The lift takes values in the actual varying fibres. -/

noncomputable section
open Set
namespace PhysProof.UnitaryBundleLift.PlanarTransportAtlas
universe u v
variable {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [StarRing 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸] [CompleteSpace 𝔸]
  {F : (ℝ × ℝ) → Type v} {ι : Type*}
  (B : PlanarTransportAtlas 𝔸 F ι) {a b : ℝ} (γ : IntervalPath a b)

def IsHorizontal (f : (t : Icc a b) → F (γ.pos t)) : Prop :=
  ∀ {c d : ℝ} (p : B.Piece γ c d), ∃ g : ℝ → 𝔸,
    (B.connection p.chart).Horizontal (γ.restrict p.subset) g ∧
    ∀ t (ht : t ∈ Icc c d),
      (B.coord p.chart (γ.pos t) (f ⟨t, p.subset ht⟩) : 𝔸) = g t

def gluedLift (q : B.Itinerary γ a b) (z : F (γ.pos a))
    (t : Icc a b) : F (γ.pos t) :=
  (Classical.choice (q.exists_prefix t t.2.1 t.2.2)).eval z

theorem gluedLift_eq (q : B.Itinerary γ a b) (z : F (γ.pos a))
    (t : Icc a b) (r : B.Itinerary γ a t) : B.gluedLift γ q z t = r.eval z :=
  (Classical.choice (q.exists_prefix t t.2.1 t.2.2)).eval_eq r z

theorem gluedLift_initial (q : B.Itinerary γ a b) (z : F (γ.pos a)) :
    B.gluedLift γ q z ⟨a, le_rfl, q.ordered⟩ = z :=
  B.gluedLift_eq γ q z ⟨a, le_rfl, q.ordered⟩ (.nil a)

theorem gluedLift_final (q : B.Itinerary γ a b) (z : F (γ.pos a)) :
    B.gluedLift γ q z ⟨b, q.ordered, le_rfl⟩ = q.eval z :=
  B.gluedLift_eq γ q z ⟨b, q.ordered, le_rfl⟩ q

theorem gluedLift_horizontal (q : B.Itinerary γ a b) (z : F (γ.pos a)) :
    B.IsHorizontal γ (B.gluedLift γ q z) := by
  intro c d p
  let r := Classical.choice (q.exists_prefix c p.lower (p.ordered.trans p.upper))
  let P := B.connection p.chart
  let w := B.coord p.chart (γ.pos c) (r.eval z)
  let g := P.lift (γ.restrict p.subset) p.ordered p.contains w
  have hg := P.lift_spec (γ.restrict p.subset) p.ordered p.contains w
  refine ⟨g, hg.2.1, ?_⟩
  intro t ht
  let s := p.restrict le_rfl ht.2 ht.1
  have heq := B.gluedLift_eq γ q z ⟨t, p.subset ht⟩
    (r.append (.cons s (.nil _)))
  rw [heq, IntervalTransportSystem.Chain.eval_append]
  change (B.coord p.chart (γ.pos t) (s.map (r.eval z)) : 𝔸) = g t
  simp only [Piece.map, s, Piece.restrict, Equiv.apply_symm_apply]
  exact P.transport_eq (γ.restrict s.subset) ht.1 s.contains w
    (hg.2.1.restrict (Icc_subset_Icc le_rfl ht.2)) hg.1

theorem IsHorizontal.map_eq {f : (t : Icc a b) → F (γ.pos t)}
    (hf : B.IsHorizontal γ f) {c d : ℝ} (p : B.Piece γ c d) :
    p.map (f ⟨c, p.lower, p.ordered.trans p.upper⟩) =
      f ⟨d, p.lower.trans p.ordered, p.upper⟩ := by
  obtain ⟨g, hg, heq⟩ := hf p
  apply (B.coord p.chart (γ.pos d)).injective
  apply Subtype.ext
  simp only [Piece.map, Equiv.apply_symm_apply]
  exact ((B.connection p.chart).transport_eq (γ.restrict p.subset) p.ordered p.contains _ hg
    (heq c ⟨le_rfl, p.ordered⟩).symm).trans (heq d ⟨p.ordered, le_rfl⟩).symm

theorem IsHorizontal.eval_eq {f : (t : Icc a b) → F (γ.pos t)}
    (hf : B.IsHorizontal γ f) {c d : ℝ} (q : B.Itinerary γ c d) :
    ∀ (hc : c ∈ Icc a b) (hd : d ∈ Icc a b), q.eval (f ⟨c, hc⟩) = f ⟨d, hd⟩ := by
  induction q with
  | nil => intro _ _; rfl
  | @cons c e d p q ih =>
    intro hc hd
    change q.eval (p.map (f ⟨c, hc⟩)) = _
    rw [hf.map_eq B γ p]
    exact ih _ hd

theorem horizontal_unique (q : B.Itinerary γ a b) (z : F (γ.pos a))
    {f : (t : Icc a b) → F (γ.pos t)} (hf : B.IsHorizontal γ f)
    (h0 : f ⟨a, le_rfl, q.ordered⟩ = z) : f = B.gluedLift γ q z := by
  funext t
  let r := Classical.choice (q.exists_prefix t t.2.1 t.2.2)
  have h := hf.eval_eq B γ r ⟨le_rfl, q.ordered⟩ t.2
  rw [h0] at h
  exact h.symm

theorem existsUnique_horizontal (hab : a ≤ b) (hcover : B.Covers γ)
    (z : F (γ.pos a)) : ∃! f : (t : Icc a b) → F (γ.pos t),
      B.IsHorizontal γ f ∧ f ⟨a, le_rfl, hab⟩ = z := by
  let q := Classical.choice (B.exists_itinerary γ hab hcover)
  exact ⟨B.gluedLift γ q z,
    ⟨B.gluedLift_horizontal γ q z, B.gluedLift_initial γ q z⟩,
    fun _ hf => B.horizontal_unique γ q z hf.1 hf.2⟩

def reverseLift (f : (t : Icc a b) → F (γ.pos t))
    (t : Icc a b) : F (γ.reverse.pos t) :=
  f ⟨a + b - t, IntervalPath.reverseTime_mapsTo a b t.2⟩

theorem IsHorizontal.reverse {f : (t : Icc a b) → F (γ.pos t)}
    (hf : B.IsHorizontal γ f) : B.IsHorizontal γ.reverse (reverseLift γ f) := by
  intro c d p
  let q : B.Piece γ (a + b - d) (a + b - c) := {
    lower := by linarith [p.upper]
    upper := by linarith [p.lower]
    ordered := by linarith [p.ordered]
    chart := p.chart
    contains := by
      intro t ht
      have htime : a + b - t ∈ Icc c d := by
        constructor <;> linarith [ht.1, ht.2]
      have h := p.contains (a + b - t) htime
      simpa only [IntervalPath.reverse, show a + b - (a + b - t) = t by ring] using h }
  obtain ⟨g, hg, heq⟩ := hf q
  have hmaps : MapsTo (fun t => a + b - t) (Icc c d) (Icc (a + b - d) (a + b - c)) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨fun t => g (a + b - t), ?_, ?_⟩
  · intro t ht
    simpa only [q, Function.comp_def, neg_one_smul, OpenPlanarConnection.along,
      IntervalPath.restrict, IntervalPath.reverse, map_neg, neg_mul, neg_neg] using
      (hg _ (hmaps ht)).scomp t
        ((hasDerivWithinAt_id t (Icc c d)).const_sub (a + b)) hmaps
  · intro t ht
    exact heq (a + b - t) (hmaps ht)

theorem reverseLift_initial (hab : a ≤ b) (f : (t : Icc a b) → F (γ.pos t)) :
    HEq (reverseLift γ f ⟨a, le_rfl, hab⟩) (f ⟨b, hab, le_rfl⟩) := by
  exact congr_arg_heq f (Subtype.ext (by dsimp; ring))

theorem reverseLift_final (hab : a ≤ b) (f : (t : Icc a b) → F (γ.pos t)) :
    HEq (reverseLift γ f ⟨b, hab, le_rfl⟩) (f ⟨a, le_rfl, hab⟩) := by
  exact congr_arg_heq f (Subtype.ext (by dsimp; ring))

theorem gluedLift_reverse (q : B.Itinerary γ a b) (r : B.Itinerary γ.reverse a b)
    (z : F (γ.pos a)) :
    B.gluedLift γ.reverse r (reverseLift γ (B.gluedLift γ q z) ⟨a, le_rfl, r.ordered⟩) =
      reverseLift γ (B.gluedLift γ q z) :=
  (B.horizontal_unique γ.reverse r _ (IsHorizontal.reverse B γ (B.gluedLift_horizontal γ q z))
    rfl).symm

theorem gluedLift_reverse_final (q : B.Itinerary γ a b) (r : B.Itinerary γ.reverse a b)
    (z : F (γ.pos a)) :
    HEq (B.gluedLift γ.reverse r
      (reverseLift γ (B.gluedLift γ q z) ⟨a, le_rfl, r.ordered⟩) ⟨b, r.ordered, le_rfl⟩) z := by
  rw [B.gluedLift_reverse γ q r z]
  exact (reverseLift_final γ r.ordered _).trans (heq_of_eq (B.gluedLift_initial γ q z))

assert_pure_kernel gluedLift_horizontal
assert_pure_kernel existsUnique_horizontal
assert_pure_kernel IsHorizontal.reverse
assert_pure_kernel gluedLift_reverse
assert_pure_kernel gluedLift_reverse_final
end PhysProof.UnitaryBundleLift.PlanarTransportAtlas
