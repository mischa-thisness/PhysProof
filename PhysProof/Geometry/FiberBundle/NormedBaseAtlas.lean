import PhysProof.Geometry.FiberBundle.NormedBasePullback
import PhysProof.Geometry.FiberBundle.GluedHorizontalLift

/-! Normed Base Atlas — This module extends the open-chart unitary frame transition, finite itinerary subdivision. -/

noncomputable section
open Set
open scoped NNReal Manifold ContDiff

namespace PhysProof.UnitaryBundleLift

namespace BaseIntervalPath
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}

def reverse (γ : BaseIntervalPath E a b) : BaseIntervalPath E a b where
  pos := fun t => γ.pos (a + b - t)
  vel := fun t => -γ.vel (a + b - t)
  deriv := fun t ht => by
    simpa only [Function.comp_def, neg_one_smul] using
      (γ.deriv _ (IntervalPath.reverseTime_mapsTo a b ht)).scomp t
        ((hasDerivWithinAt_id t (Icc a b)).const_sub (a + b))
        (IntervalPath.reverseTime_mapsTo a b)
  cont_vel := (γ.cont_vel.comp (continuous_const.sub continuous_id).continuousOn
    (IntervalPath.reverseTime_mapsTo a b)).neg

@[simp] theorem reverse_pos_start (γ : BaseIntervalPath E a b) :
    γ.reverse.pos a = γ.pos b := by
  simp [reverse]

@[simp] theorem reverse_pos_end (γ : BaseIntervalPath E a b) :
    γ.reverse.pos b = γ.pos a := by
  simp [reverse]

@[simp] theorem reverse_reverse (γ : BaseIntervalPath E a b) :
    γ.reverse.reverse = γ := by
  have ht (t : ℝ) : a + b - (a + b - t) = t := by ring
  cases γ
  simp only [reverse, ht, neg_neg]

end BaseIntervalPath

namespace OpenBaseConnection
variable {E 𝔸 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [StarRing 𝔸]
  [StarModule ℝ 𝔸] [ContinuousStar 𝔸] {a b c d : ℝ}

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem Contains.reverse {P : OpenBaseConnection E 𝔸} {γ : BaseIntervalPath E a b}
    (h : P.Contains γ) : P.Contains γ.reverse :=
  fun _ ht => h (IntervalPath.reverseTime_mapsTo a b ht)

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
@[simp] theorem along_reverse (P : OpenBaseConnection E 𝔸)
    (γ : BaseIntervalPath E a b) (t : ℝ) :
    P.along γ.reverse t = -P.along γ (a + b - t) := by
  simp only [along, BaseIntervalPath.reverse, map_neg]

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem Horizontal.reverse {P : OpenBaseConnection E 𝔸} {γ : BaseIntervalPath E a b}
    {g : ℝ → 𝔸} (hg : P.Horizontal γ g) :
    P.Horizontal γ.reverse (fun t => g (a + b - t)) := by
  intro t ht
  simpa only [Function.comp_def, neg_one_smul, along_reverse, neg_mul, neg_neg] using
    (hg _ (IntervalPath.reverseTime_mapsTo a b ht)).scomp t
      ((hasDerivWithinAt_id t (Icc a b)).const_sub (a + b))
      (IntervalPath.reverseTime_mapsTo a b)

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem Horizontal.restrict {P : OpenBaseConnection E 𝔸} {γ : BaseIntervalPath E a b}
    {g : ℝ → 𝔸} (hg : P.Horizontal γ g) (h : Icc c d ⊆ Icc a b) :
    P.Horizontal (γ.restrict h) g :=
  fun t ht => (hg t (h ht)).mono h

def lift [CompleteSpace 𝔸] (P : OpenBaseConnection E 𝔸) (γ : BaseIntervalPath E a b)
    (hab : a ≤ b) (h : P.Contains γ) (z : unitary 𝔸) : ℝ → 𝔸 :=
  (P.exists_horizontal γ hab h z).choose

theorem lift_spec [CompleteSpace 𝔸] (P : OpenBaseConnection E 𝔸)
    (γ : BaseIntervalPath E a b) (hab : a ≤ b) (h : P.Contains γ) (z : unitary 𝔸) :
    P.lift γ hab h z a = (z : 𝔸) ∧ P.Horizontal γ (P.lift γ hab h z) ∧
      ∀ t ∈ Icc a b, P.lift γ hab h z t ∈ unitary 𝔸 :=
  (P.exists_horizontal γ hab h z).choose_spec

def transport [CompleteSpace 𝔸] (P : OpenBaseConnection E 𝔸)
    (γ : BaseIntervalPath E a b) (hab : a ≤ b) (h : P.Contains γ) (z : unitary 𝔸) :
    unitary 𝔸 :=
  ⟨P.lift γ hab h z b, (P.lift_spec γ hab h z).2.2 b ⟨hab, le_rfl⟩⟩

theorem transport_eq [CompleteSpace 𝔸] (P : OpenBaseConnection E 𝔸)
    (γ : BaseIntervalPath E a b) (hab : a ≤ b) (h : P.Contains γ) (z : unitary 𝔸)
    {g : ℝ → 𝔸} (hg : P.Horizontal γ g) (h0 : g a = (z : 𝔸)) :
    (P.transport γ hab h z : 𝔸) = g b :=
  P.horizontal_unique γ h (P.lift_spec γ hab h z).2.1 hg
    ((P.lift_spec γ hab h z).1.trans h0.symm) ⟨hab, le_rfl⟩

theorem transport_refl [CompleteSpace 𝔸] (P : OpenBaseConnection E 𝔸)
    (γ : BaseIntervalPath E a a) (h : P.Contains γ) (z : unitary 𝔸) :
    P.transport γ le_rfl h z = z :=
  Subtype.ext (P.lift_spec γ le_rfl h z).1

theorem transport_reverse_transport [CompleteSpace 𝔸] (P : OpenBaseConnection E 𝔸)
    (γ : BaseIntervalPath E a b) (hab : a ≤ b) (h : P.Contains γ) (z : unitary 𝔸) :
    P.transport γ.reverse hab h.reverse (P.transport γ hab h z) = z := by
  apply Subtype.ext
  have hg := P.lift_spec γ hab h z
  have heq := P.transport_eq γ.reverse hab h.reverse (P.transport γ hab h z)
    hg.2.1.reverse (by simp [transport])
  simpa only [add_sub_cancel_right] using heq.trans (by simpa using hg.1)

theorem transport_transport_reverse [CompleteSpace 𝔸] (P : OpenBaseConnection E 𝔸)
    (γ : BaseIntervalPath E a b) (hab : a ≤ b) (h : P.Contains γ) (z : unitary 𝔸) :
    P.transport γ hab h (P.transport γ.reverse hab h.reverse z) = z := by
  simpa only [BaseIntervalPath.reverse_reverse] using
    P.transport_reverse_transport γ.reverse hab h.reverse z

def transportEquiv [CompleteSpace 𝔸] (P : OpenBaseConnection E 𝔸)
    (γ : BaseIntervalPath E a b) (hab : a ≤ b) (h : P.Contains γ) :
    unitary 𝔸 ≃ unitary 𝔸 where
  toFun := P.transport γ hab h
  invFun := P.transport γ.reverse hab h.reverse
  left_inv := P.transport_reverse_transport γ hab h
  right_inv := P.transport_transport_reverse γ hab h

theorem transport_split [CompleteSpace 𝔸] (P : OpenBaseConnection E 𝔸)
    (γ : BaseIntervalPath E a b) (h : P.Contains γ) (hac : a ≤ c) (hcb : c ≤ b)
    (z : unitary 𝔸) :
    P.transport (γ.restrict (Icc_subset_Icc hac le_rfl)) hcb
      (fun _ ht => h ((Icc_subset_Icc hac le_rfl) ht))
      (P.transport (γ.restrict (Icc_subset_Icc le_rfl hcb)) hac
        (fun _ ht => h ((Icc_subset_Icc le_rfl hcb) ht)) z) =
      P.transport γ (hac.trans hcb) h z := by
  let g := P.lift γ (hac.trans hcb) h z
  have hg := P.lift_spec γ (hac.trans hcb) h z
  have hleft := P.transport_eq (γ.restrict (Icc_subset_Icc le_rfl hcb)) hac
    (fun _ ht => h ((Icc_subset_Icc le_rfl hcb) ht)) z
    (hg.2.1.restrict (Icc_subset_Icc le_rfl hcb)) hg.1
  apply Subtype.ext
  exact P.transport_eq (γ.restrict (Icc_subset_Icc hac le_rfl)) hcb
    (fun _ ht => h ((Icc_subset_Icc hac le_rfl) ht)) _
    (hg.2.1.restrict (Icc_subset_Icc hac le_rfl)) hleft.symm

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
def onDomain (P : OpenBaseConnection E 𝔸) (U : Set E) (hU : IsOpen U)
    (hsub : U ⊆ P.domain) : OpenBaseConnection E 𝔸 where
  domain := U
  isOpen_domain := hU
  form := P.form
  smooth := P.smooth.mono hsub
  anti := fun x hx v => P.anti x (hsub hx) v

end OpenBaseConnection

variable {E 𝔸 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [StarRing 𝔸]
  [StarModule ℝ 𝔸] [ContinuousStar 𝔸]

structure OpenBaseFrameChange (P Q : OpenBaseConnection E 𝔸) where
  val : E → 𝔸
  smooth : ContDiffOn ℝ ⊤ val (P.domain ∩ Q.domain)
  mem_unitary : ∀ x ∈ P.domain ∩ Q.domain, val x ∈ unitary 𝔸
  law : ∀ x ∈ P.domain ∩ Q.domain, ∀ v,
    Q.form x v = (val x * P.form x v - fderiv ℝ val x v) * star (val x)

namespace OpenBaseFrameChange
variable {P Q : OpenBaseConnection E 𝔸} {a b : ℝ}

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem hasFDerivAt (u : OpenBaseFrameChange P Q) {x : E}
    (hx : x ∈ P.domain ∩ Q.domain) : HasFDerivAt u.val (fderiv ℝ u.val x) x :=
  ((u.smooth.differentiableOn (by simp)).differentiableAt
    ((P.isOpen_domain.inter Q.isOpen_domain).mem_nhds hx)).hasFDerivAt

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem horizontal (u : OpenBaseFrameChange P Q) (γ : BaseIntervalPath E a b)
    (hP : P.Contains γ) (hQ : Q.Contains γ) {g : ℝ → 𝔸}
    (hg : P.Horizontal γ g) : Q.Horizontal γ (fun t => u.val (γ.pos t) * g t) := by
  intro t ht
  have hx : γ.pos t ∈ P.domain ∩ Q.domain := ⟨hP ht, hQ ht⟩
  have hd := ((u.hasFDerivAt hx).comp_hasDerivWithinAt t (γ.deriv t ht)).mul (hg t ht)
  have cancel (w : 𝔸) : star (u.val (γ.pos t)) * (u.val (γ.pos t) * w) = w := by
    rw [← mul_assoc, Unitary.star_mul_self_of_mem (u.mem_unitary _ hx), one_mul]
  convert hd using 1 <;> try rfl
  change -(Q.form (γ.pos t) (γ.vel t) * (u.val (γ.pos t) * g t)) = _
  rw [u.law _ hx]
  simp only [sub_mul, mul_assoc, cancel, OpenBaseConnection.along, Function.comp_apply]
  noncomm_ring

def start (u : OpenBaseFrameChange P Q) (γ : BaseIntervalPath E a b) (hab : a ≤ b)
    (hP : P.Contains γ) (hQ : Q.Contains γ) (z : unitary 𝔸) : unitary 𝔸 :=
  ⟨u.val (γ.pos a) * z, (unitary 𝔸).mul_mem
    (u.mem_unitary _ ⟨hP ⟨le_rfl, hab⟩, hQ ⟨le_rfl, hab⟩⟩) z.2⟩

theorem transport [CompleteSpace 𝔸] (u : OpenBaseFrameChange P Q)
    (γ : BaseIntervalPath E a b) (hab : a ≤ b)
    (hP : P.Contains γ) (hQ : Q.Contains γ) (z : unitary 𝔸) :
    (Q.transport γ hab hQ (u.start γ hab hP hQ z) : 𝔸) =
      u.val (γ.pos b) * (P.transport γ hab hP z : 𝔸) :=
  Q.transport_eq γ hab hQ _
    (u.horizontal γ hP hQ (P.lift_spec γ hab hP z).2.1)
    (by rw [(P.lift_spec γ hab hP z).1]; rfl)

end OpenBaseFrameChange

namespace BaseUnitaryFrame

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
def coordinates (u : BaseUnitaryFrame E 𝔸) (x : E) : unitary 𝔸 ≃ unitary 𝔸 where
  toFun := fun z => ⟨u.val x, u.mem_unitary x⟩ * z
  invFun := fun z => (⟨u.val x, u.mem_unitary x⟩ : unitary 𝔸)⁻¹ * z
  left_inv := fun z => by simp [← mul_assoc]
  right_inv := fun z => by simp [← mul_assoc]

def identity : BaseUnitaryFrame E 𝔸 where
  val := fun _ => 1
  mem_unitary := fun _ => (unitary 𝔸).one_mem
  smooth := contDiff_const

end BaseUnitaryFrame

universe u v w

structure NormedTransportAtlas (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (𝔸 : Type v) [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [StarRing 𝔸]
    (F : E → Type w) (ι : Type*) where
  connection : ι → OpenBaseConnection E 𝔸
  coord : ∀ (_i : ι), ∀ x : E, F x ≃ unitary 𝔸
  change : ∀ i j, OpenBaseFrameChange (connection i) (connection j)
  coord_change : ∀ i j (x : E), x ∈ (connection i).domain ∩ (connection j).domain →
    ∀ z : F x, (coord j x z : 𝔸) = (change i j).val x * (coord i x z : 𝔸)

namespace NormedTransportAtlas
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝔸 : Type v} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [StarRing 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸]
  {F : E → Type w} {ι : Type*}
  (B : NormedTransportAtlas E 𝔸 F ι) {a b : ℝ} (γ : BaseIntervalPath E a b)

structure Piece (c d : ℝ) where
  lower : a ≤ c
  upper : d ≤ b
  ordered : c ≤ d
  chart : ι
  contains : ∀ t ∈ Icc c d, γ.pos t ∈ (B.connection chart).domain

namespace Piece
variable {B γ} {c d e f : ℝ}

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem subset (p : B.Piece γ c d) : Icc c d ⊆ Icc a b :=
  Icc_subset_Icc p.lower p.upper

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
def restrict (p : B.Piece γ c d) (hce : c ≤ e) (hfd : f ≤ d) (hef : e ≤ f) :
    B.Piece γ e f where
  lower := p.lower.trans hce
  upper := hfd.trans p.upper
  ordered := hef
  chart := p.chart
  contains := fun _ ht => p.contains _ (Icc_subset_Icc hce hfd ht)

def map [CompleteSpace 𝔸] (p : B.Piece γ c d) (z : F (γ.pos c)) : F (γ.pos d) :=
  (B.coord p.chart (γ.pos d)).symm
    ((B.connection p.chart).transport (γ.restrict p.subset) p.ordered p.contains
      (B.coord p.chart (γ.pos c) z))

def equiv [CompleteSpace 𝔸] (p : B.Piece γ c d) : F (γ.pos c) ≃ F (γ.pos d) :=
  ((B.coord p.chart (γ.pos c)).trans
    ((B.connection p.chart).transportEquiv (γ.restrict p.subset) p.ordered p.contains)).trans
      (B.coord p.chart (γ.pos d)).symm

@[simp] theorem equiv_apply [CompleteSpace 𝔸] (p : B.Piece γ c d) (z : F (γ.pos c)) :
    p.equiv z = p.map z := rfl

theorem map_bijective [CompleteSpace 𝔸] (p : B.Piece γ c d) :
    Function.Bijective p.map :=
  p.equiv.bijective

theorem map_refl [CompleteSpace 𝔸] (p : B.Piece γ c c) (z : F (γ.pos c)) :
    p.map z = z := by
  exact (congrArg (B.coord p.chart (γ.pos c)).symm
    ((B.connection p.chart).transport_refl (γ.restrict p.subset) p.contains
      (B.coord p.chart (γ.pos c) z))).trans
        ((B.coord p.chart (γ.pos c)).symm_apply_apply z)

theorem map_unique [CompleteSpace 𝔸] (p q : B.Piece γ c d) (z : F (γ.pos c)) :
    p.map z = q.map z := by
  apply (B.coord q.chart (γ.pos d)).injective
  apply Subtype.ext
  have hd : γ.pos d ∈ (B.connection p.chart).domain ∩ (B.connection q.chart).domain :=
    ⟨p.contains _ ⟨p.ordered, le_rfl⟩, q.contains _ ⟨q.ordered, le_rfl⟩⟩
  rw [B.coord_change p.chart q.chart _ hd]
  have hstart : (B.change p.chart q.chart).start (γ.restrict p.subset)
      p.ordered p.contains q.contains (B.coord p.chart (γ.pos c) z) =
      B.coord q.chart (γ.pos c) z := by
    apply Subtype.ext
    exact (B.coord_change p.chart q.chart _
      ⟨p.contains _ ⟨le_rfl, p.ordered⟩, q.contains _ ⟨le_rfl, q.ordered⟩⟩ z).symm
  have h := (B.change p.chart q.chart).transport (γ.restrict p.subset)
    p.ordered p.contains q.contains (B.coord p.chart (γ.pos c) z)
  rw [hstart] at h
  simp only [map, Equiv.apply_symm_apply]
  convert h.symm using 1 <;> rfl

theorem map_split [CompleteSpace 𝔸] (p : B.Piece γ c d)
    (hce : c ≤ e) (hed : e ≤ d) (z : F (γ.pos c)) :
    (p.restrict hce le_rfl hed).map ((p.restrict le_rfl hed hce).map z) = p.map z := by
  apply (B.coord p.chart (γ.pos d)).injective
  simp only [map, restrict, Equiv.apply_symm_apply]
  exact (B.connection p.chart).transport_split (γ.restrict p.subset) p.contains
    hce hed (B.coord p.chart (γ.pos c) z)

end Piece

def system [CompleteSpace 𝔸] : IntervalTransportSystem (fun t => F (γ.pos t)) where
  Piece := B.Piece γ
  ordered := Piece.ordered
  map := Piece.map
  restrict := by
    intro c d p e f hce hfd hef
    exact p.restrict hce hfd hef
  map_refl := Piece.map_refl
  map_unique := Piece.map_unique
  map_split := by
    intro c d p e hce hed z
    exact p.map_split hce hed z

abbrev Itinerary [CompleteSpace 𝔸] (c d : ℝ) := (B.system γ).Chain c d

theorem itinerary_bijective [CompleteSpace 𝔸] {c d : ℝ} (q : B.Itinerary γ c d) :
    Function.Bijective q.eval := by
  induction q with
  | nil => exact Function.bijective_id
  | cons p q ih => exact ih.comp p.map_bijective

theorem transport_independent [CompleteSpace 𝔸] {c d : ℝ}
    (p q : B.Itinerary γ c d) (z : F (γ.pos c)) : p.eval z = q.eval z :=
  p.eval_eq q z

def Covers : Prop := ∀ t ∈ Icc a b, ∃ i, γ.pos t ∈ (B.connection i).domain

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem Covers.reverse (h : B.Covers γ) : B.Covers γ.reverse :=
  fun _ ht => h _ (IntervalPath.reverseTime_mapsTo a b ht)

theorem exists_itinerary [CompleteSpace 𝔸] (hab : a ≤ b) (hcover : B.Covers γ) :
    Nonempty (B.Itinerary γ a b) := by
  let U : ι → Set (Icc a b) := fun i => {t | γ.pos t ∈ (B.connection i).domain}
  have hU : ∀ i, IsOpen (U i) := fun i =>
    (B.connection i).isOpen_domain.preimage γ.continuousOn.restrict
  have hcov : univ ⊆ ⋃ i, U i := by
    intro t _
    obtain ⟨i, hi⟩ := hcover t t.2
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨t, ht0, hmono, ⟨N, hN⟩, hi⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab hU hcov
  choose idx hidx using hi
  let pieces : ∀ n, B.Piece γ (t n) (t (n + 1)) := fun n => {
    lower := (t n).2.1
    upper := (t (n + 1)).2.2
    ordered := hmono (Nat.le_succ n)
    chart := idx n
    contains := fun s hs => hidx n (show (⟨s, ⟨(t n).2.1.trans hs.1,
      hs.2.trans (t (n + 1)).2.2⟩⟩ : Icc a b) ∈ Icc (t n) (t (n + 1)) from hs) }
  have build : ∀ n, Nonempty (B.Itinerary γ (t 0) (t n)) := by
    intro n
    induction n with
    | zero => exact ⟨.nil _⟩
    | succ n ih =>
      obtain ⟨q⟩ := ih
      exact ⟨q.append (.cons (pieces n) (.nil _))⟩
  simpa only [ht0, hN N le_rfl] using build N

def IsHorizontal (f : (t : Icc a b) → F (γ.pos t)) : Prop :=
  ∀ {c d : ℝ} (p : B.Piece γ c d), ∃ g : ℝ → 𝔸,
    (B.connection p.chart).Horizontal (γ.restrict p.subset) g ∧
    ∀ t (ht : t ∈ Icc c d),
      (B.coord p.chart (γ.pos t) (f ⟨t, p.subset ht⟩) : 𝔸) = g t

def gluedLift [CompleteSpace 𝔸] (q : B.Itinerary γ a b) (z : F (γ.pos a))
    (t : Icc a b) : F (γ.pos t) :=
  (Classical.choice (q.exists_prefix t t.2.1 t.2.2)).eval z

theorem gluedLift_eq [CompleteSpace 𝔸] (q : B.Itinerary γ a b) (z : F (γ.pos a))
    (t : Icc a b) (r : B.Itinerary γ a t) : B.gluedLift γ q z t = r.eval z :=
  (Classical.choice (q.exists_prefix t t.2.1 t.2.2)).eval_eq r z

theorem gluedLift_initial [CompleteSpace 𝔸] (q : B.Itinerary γ a b) (z : F (γ.pos a)) :
    B.gluedLift γ q z ⟨a, le_rfl, q.ordered⟩ = z :=
  B.gluedLift_eq γ q z ⟨a, le_rfl, q.ordered⟩ (.nil a)

theorem gluedLift_final [CompleteSpace 𝔸] (q : B.Itinerary γ a b) (z : F (γ.pos a)) :
    B.gluedLift γ q z ⟨b, q.ordered, le_rfl⟩ = q.eval z :=
  B.gluedLift_eq γ q z ⟨b, q.ordered, le_rfl⟩ q

theorem gluedLift_horizontal [CompleteSpace 𝔸] (q : B.Itinerary γ a b)
    (z : F (γ.pos a)) : B.IsHorizontal γ (B.gluedLift γ q z) := by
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

theorem IsHorizontal.map_eq [CompleteSpace 𝔸] {f : (t : Icc a b) → F (γ.pos t)}
    (hf : B.IsHorizontal γ f) {c d : ℝ} (p : B.Piece γ c d) :
    p.map (f ⟨c, p.lower, p.ordered.trans p.upper⟩) =
      f ⟨d, p.lower.trans p.ordered, p.upper⟩ := by
  obtain ⟨g, hg, heq⟩ := hf p
  apply (B.coord p.chart (γ.pos d)).injective
  apply Subtype.ext
  simp only [Piece.map, Equiv.apply_symm_apply]
  exact ((B.connection p.chart).transport_eq (γ.restrict p.subset) p.ordered p.contains _ hg
    (heq c ⟨le_rfl, p.ordered⟩).symm).trans (heq d ⟨p.ordered, le_rfl⟩).symm

theorem IsHorizontal.eval_eq [CompleteSpace 𝔸] {f : (t : Icc a b) → F (γ.pos t)}
    (hf : B.IsHorizontal γ f) {c d : ℝ} (q : B.Itinerary γ c d) :
    ∀ (hc : c ∈ Icc a b) (hd : d ∈ Icc a b), q.eval (f ⟨c, hc⟩) = f ⟨d, hd⟩ := by
  induction q with
  | nil => intro _ _; rfl
  | @cons c e d p q ih =>
    intro hc hd
    change q.eval (p.map (f ⟨c, hc⟩)) = _
    rw [hf.map_eq B γ p]
    exact ih _ hd

theorem horizontal_unique [CompleteSpace 𝔸] (q : B.Itinerary γ a b) (z : F (γ.pos a))
    {f : (t : Icc a b) → F (γ.pos t)} (hf : B.IsHorizontal γ f)
    (h0 : f ⟨a, le_rfl, q.ordered⟩ = z) : f = B.gluedLift γ q z := by
  funext t
  let r := Classical.choice (q.exists_prefix t t.2.1 t.2.2)
  have h := hf.eval_eq B γ r ⟨le_rfl, q.ordered⟩ t.2
  rw [h0] at h
  exact h.symm

theorem existsUnique_horizontal [CompleteSpace 𝔸] (hab : a ≤ b) (hcover : B.Covers γ)
    (z : F (γ.pos a)) : ∃! f : (t : Icc a b) → F (γ.pos t),
      B.IsHorizontal γ f ∧ f ⟨a, le_rfl, hab⟩ = z := by
  let q := Classical.choice (B.exists_itinerary γ hab hcover)
  exact ⟨B.gluedLift γ q z,
    ⟨B.gluedLift_horizontal γ q z, B.gluedLift_initial γ q z⟩,
    fun _ hf => B.horizontal_unique γ q z hf.1 hf.2⟩

def reverseLift (f : (t : Icc a b) → F (γ.pos t))
    (t : Icc a b) : F (γ.reverse.pos t) :=
  f ⟨a + b - t, IntervalPath.reverseTime_mapsTo a b t.2⟩

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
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
      simpa only [BaseIntervalPath.reverse, show a + b - (a + b - t) = t by ring] using h }
  obtain ⟨g, hg, heq⟩ := hf q
  have hmaps : MapsTo (fun t => a + b - t) (Icc c d) (Icc (a + b - d) (a + b - c)) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨fun t => g (a + b - t), ?_, ?_⟩
  · intro t ht
    simpa only [q, Function.comp_def, neg_one_smul, OpenBaseConnection.along,
      BaseIntervalPath.restrict, BaseIntervalPath.reverse, map_neg, neg_mul, neg_neg] using
      (hg _ (hmaps ht)).scomp t
        ((hasDerivWithinAt_id t (Icc c d)).const_sub (a + b)) hmaps
  · intro t ht
    exact heq (a + b - t) (hmaps ht)

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem reverseLift_initial (hab : a ≤ b) (f : (t : Icc a b) → F (γ.pos t)) :
    HEq (reverseLift γ f ⟨a, le_rfl, hab⟩) (f ⟨b, hab, le_rfl⟩) :=
  congr_arg_heq f (Subtype.ext (by dsimp; ring))

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem reverseLift_final (hab : a ≤ b) (f : (t : Icc a b) → F (γ.pos t)) :
    HEq (reverseLift γ f ⟨b, hab, le_rfl⟩) (f ⟨a, le_rfl, hab⟩) :=
  congr_arg_heq f (Subtype.ext (by dsimp; ring))

theorem gluedLift_reverse [CompleteSpace 𝔸] (q : B.Itinerary γ a b)
    (r : B.Itinerary γ.reverse a b) (z : F (γ.pos a)) :
    B.gluedLift γ.reverse r (reverseLift γ (B.gluedLift γ q z) ⟨a, le_rfl, r.ordered⟩) =
      reverseLift γ (B.gluedLift γ q z) :=
  (B.horizontal_unique γ.reverse r _
    (IsHorizontal.reverse B γ (B.gluedLift_horizontal γ q z)) rfl).symm

theorem gluedLift_reverse_final [CompleteSpace 𝔸] (q : B.Itinerary γ a b)
    (r : B.Itinerary γ.reverse a b) (z : F (γ.pos a)) :
    HEq (B.gluedLift γ.reverse r
      (reverseLift γ (B.gluedLift γ q z) ⟨a, le_rfl, r.ordered⟩) ⟨b, r.ordered, le_rfl⟩) z := by
  rw [B.gluedLift_reverse γ q r z]
  exact (reverseLift_final γ r.ordered _).trans (heq_of_eq (B.gluedLift_initial γ q z))

def ofFrames (P : OpenBaseConnection E 𝔸) (hP : P.domain = univ)
    (u : ι → BaseUnitaryFrame E 𝔸) (U : ι → Set E) (hU : ∀ i, IsOpen (U i)) :
    NormedTransportAtlas E 𝔸 (fun _ => unitary 𝔸) ι where
  connection := fun i =>
    ((u i).gauge P).onDomain (U i) (hU i) (by rw [BaseUnitaryFrame.gauge, hP]; exact subset_univ _)
  coord := fun i x => (u i).coordinates x
  change := fun i j => {
    val := ((u j).comp (u i).inv).val
    smooth := ((u j).comp (u i).inv).smooth.contDiffOn
    mem_unitary := fun x _ => ((u j).comp (u i).inv).mem_unitary x
    law := fun x _ v => by
      change ((u j).gauge P).form x v = _
      have hid : ((u j).gauge ((u i).inv.gauge ((u i).gauge P))).form x v =
          ((u j).gauge P).form x v := by
        change (u j).gaugeForm ((u i).inv.gauge ((u i).gauge P)) x v =
          (u j).gaugeForm P x v
        simp only [BaseUnitaryFrame.gaugeForm_apply, (u i).gauge_inv_form P]
      rw [← hid, ← BaseUnitaryFrame.gauge_comp_form]
      rfl }
  coord_change := fun i j x _ z => by
    change (u j).val x * (z : 𝔸) =
      ((u j).val x * star ((u i).val x)) * ((u i).val x * (z : 𝔸))
    rw [mul_assoc, ← mul_assoc (star _) _, Unitary.star_mul_self_of_mem ((u i).mem_unitary x),
      one_mul]

end NormedTransportAtlas

namespace FourDimAtlasExample

abbrev Base := NormedBaseExample.Base

def domain : Bool → Set Base
  | false => {x | x 0 < 3 / 4}
  | true => {x | 1 / 4 < x 0}

theorem domain_open (i : Bool) : IsOpen (domain i) := by
  cases i
  · exact isOpen_lt (continuous_apply 0) continuous_const
  · exact isOpen_lt continuous_const (continuous_apply 0)

def frames : Bool → BaseUnitaryFrame Base (Quaternion ℝ)
  | false => .identity
  | true => QuaternionBase.movingFourFrame

def atlas : NormedTransportAtlas Base (Quaternion ℝ) (fun _ => unitary (Quaternion ℝ)) Bool :=
  .ofFrames NormedBaseExample.connection rfl frames domain domain_open

theorem covers : atlas.Covers NormedBaseExample.path := by
  intro t _
  by_cases h : t < 3 / 4
  · exact ⟨false, by change t ^ 1 < 3 / 4; linarith⟩
  · exact ⟨true, by change 1 / 4 < t ^ 1; linarith⟩

theorem no_single_chart (i : Bool) :
    ¬ (atlas.connection i).Contains NormedBaseExample.path := by
  intro h
  cases i
  · have := h (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
    norm_num [atlas, NormedTransportAtlas.ofFrames, OpenBaseConnection.onDomain,
      NormedBaseExample.path, domain] at this
  · have := h (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    norm_num [atlas, NormedTransportAtlas.ofFrames, OpenBaseConnection.onDomain,
      NormedBaseExample.path, domain] at this

theorem unique_lift (z : unitary (Quaternion ℝ)) :
    ∃! f : (t : Icc (0 : ℝ) 1) → unitary (Quaternion ℝ),
      atlas.IsHorizontal NormedBaseExample.path f ∧ f ⟨0, by norm_num⟩ = z :=
  atlas.existsUnique_horizontal NormedBaseExample.path (by norm_num) covers z

def itinerary (c : ℝ) (hc : 1 / 4 < c) (hc' : c < 3 / 4) :
    atlas.Itinerary NormedBaseExample.path 0 1 :=
  .cons {
    lower := le_rfl
    upper := by linarith
    ordered := by linarith
    chart := false
    contains := by intro t ht; change t ^ 1 < 3 / 4; linarith [ht.2] }
  (.cons {
    lower := by linarith
    upper := le_rfl
    ordered := by linarith
    chart := true
    contains := by intro t ht; change 1 / 4 < t ^ 1; linarith [ht.1] }
    (.nil _))

theorem seam_switch_independent (z : unitary (Quaternion ℝ)) :
    (itinerary (1 / 3) (by norm_num) (by norm_num)).eval z =
      (itinerary (2 / 3) (by norm_num) (by norm_num)).eval z :=
  atlas.transport_independent NormedBaseExample.path _ _ z

theorem return_journey (z : unitary (Quaternion ℝ)) :
    ∃ r : atlas.Itinerary NormedBaseExample.path.reverse 0 1,
      r.eval ((itinerary (1 / 2) (by norm_num) (by norm_num)).eval z) = z := by
  let q := itinerary (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨r⟩ := atlas.exists_itinerary NormedBaseExample.path.reverse (by norm_num)
    (NormedTransportAtlas.Covers.reverse atlas NormedBaseExample.path covers)
  refine ⟨r, ?_⟩
  have h := eq_of_heq (atlas.gluedLift_reverse_final NormedBaseExample.path q r z)
  have hstart : NormedTransportAtlas.reverseLift (F := fun _ => unitary (Quaternion ℝ))
      NormedBaseExample.path (atlas.gluedLift NormedBaseExample.path q z)
      ⟨0, le_rfl, r.ordered⟩ = q.eval z :=
    (eq_of_heq (NormedTransportAtlas.reverseLift_initial NormedBaseExample.path r.ordered _)).trans
      (atlas.gluedLift_final NormedBaseExample.path q z)
  rw [hstart, atlas.gluedLift_final] at h
  exact h

theorem conjugation_alone_wrong_4d :
    (atlas.connection true).form 0 (Pi.single 0 1) ≠
      QuaternionBase.movingFourFrame.val 0 *
        (atlas.connection false).form 0 (Pi.single 0 1) *
          star (QuaternionBase.movingFourFrame.val 0) := by
  simp only [atlas, NormedTransportAtlas.ofFrames, OpenBaseConnection.onDomain, frames,
    BaseUnitaryFrame.gauge, BaseUnitaryFrame.gaugeForm_apply,
    QuaternionBase.movingFourFrame_derivative, BaseUnitaryFrame.identity]
  have h0 : NormedBaseExample.connection.form 0 (Pi.single 0 1) = 0 := by
    change NormedBaseExample.fourForm 0 (Pi.single 0 1) = 0
    simp [NormedBaseExample.fourForm_apply]
  have hu0 : QuaternionBase.movingFourFrame.val 0 = 1 := by
    simp [QuaternionBase.movingFourFrame, SmoothUnitaryFrame.rotating]
  rw [h0, hu0]
  simp only [mul_zero, zero_sub, star_one, mul_one]
  intro h
  have hi := congrArg (fun q : Quaternion ℝ => q.imI) h
  norm_num [quatI, Quaternion.imI_zero] at hi

example : Nonempty (atlas.Itinerary NormedBaseExample.path 0 1) :=
  atlas.exists_itinerary NormedBaseExample.path (by norm_num) covers

example : ∃ r : atlas.Itinerary NormedBaseExample.path.reverse 0 1,
    r.eval ((itinerary (1 / 2) (by norm_num) (by norm_num)).eval 1) = 1 :=
  return_journey 1

end FourDimAtlasExample

assert_no_sorry OpenBaseConnection.transport_split
assert_no_sorry OpenBaseConnection.transportEquiv
assert_no_sorry OpenBaseFrameChange.horizontal
assert_no_sorry OpenBaseFrameChange.transport
assert_no_sorry NormedTransportAtlas.Piece.map_unique
assert_no_sorry NormedTransportAtlas.Piece.map_split
assert_no_sorry NormedTransportAtlas.exists_itinerary
assert_no_sorry NormedTransportAtlas.gluedLift_horizontal
assert_no_sorry NormedTransportAtlas.existsUnique_horizontal
assert_no_sorry NormedTransportAtlas.IsHorizontal.reverse
assert_no_sorry NormedTransportAtlas.gluedLift_reverse_final
assert_no_sorry FourDimAtlasExample.covers
assert_no_sorry FourDimAtlasExample.no_single_chart
assert_no_sorry FourDimAtlasExample.unique_lift
assert_no_sorry FourDimAtlasExample.seam_switch_independent
assert_no_sorry FourDimAtlasExample.return_journey
assert_no_sorry FourDimAtlasExample.conjugation_alone_wrong_4d

assert_pure_kernel BaseIntervalPath.reverse
assert_pure_kernel BaseIntervalPath.reverse_reverse
assert_pure_kernel OpenBaseConnection.Horizontal.reverse
assert_pure_kernel OpenBaseConnection.transport_reverse_transport
assert_pure_kernel OpenBaseConnection.transport_transport_reverse
assert_pure_kernel OpenBaseConnection.transportEquiv
assert_pure_kernel OpenBaseConnection.transport_split
assert_pure_kernel OpenBaseFrameChange.horizontal
assert_pure_kernel OpenBaseFrameChange.transport
assert_pure_kernel NormedTransportAtlas.Piece.map_unique
assert_pure_kernel NormedTransportAtlas.Piece.map_bijective
assert_pure_kernel NormedTransportAtlas.itinerary_bijective
assert_pure_kernel NormedTransportAtlas.transport_independent
assert_pure_kernel NormedTransportAtlas.exists_itinerary
assert_pure_kernel NormedTransportAtlas.gluedLift_horizontal
assert_pure_kernel NormedTransportAtlas.existsUnique_horizontal
assert_pure_kernel NormedTransportAtlas.IsHorizontal.reverse
assert_pure_kernel NormedTransportAtlas.gluedLift_reverse
assert_pure_kernel NormedTransportAtlas.gluedLift_reverse_final
assert_pure_kernel NormedTransportAtlas.ofFrames
assert_pure_kernel FourDimAtlasExample.covers
assert_pure_kernel FourDimAtlasExample.no_single_chart
assert_pure_kernel FourDimAtlasExample.unique_lift
assert_pure_kernel FourDimAtlasExample.seam_switch_independent
assert_pure_kernel FourDimAtlasExample.return_journey
assert_pure_kernel FourDimAtlasExample.conjugation_alone_wrong_4d

end PhysProof.UnitaryBundleLift
