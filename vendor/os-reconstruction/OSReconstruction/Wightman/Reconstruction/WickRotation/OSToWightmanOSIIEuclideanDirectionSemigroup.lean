/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIComplexSemigroupContraction
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIEuclideanRotationSource
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIPositiveTimeHilbertRealEdge

@[expose] public section

noncomputable section

open Complex Topology
open scoped Classical

namespace OSReconstruction

variable {d n m : ℕ} [NeZero d]

/-- A rotated source, packaged in the positive-time Schwartz submodule. -/
noncomputable def osiiEuclideanRotatePositiveTimeComponent
    (R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (hR : R.transpose * R = 1)
    (φ : SchwartzNPoint d n)
    (hφ :
      tsupport ((φ : SchwartzNPoint d n) : NPointDomain d n → ℂ) ⊆
        osiiEuclideanRotationOrderedPositiveTimeRegion (d := d) (n := n) R) :
    euclideanPositiveTimeSubmodule (d := d) n :=
  ⟨osiiEuclideanRotateSchwartz R hR φ,
    osiiEuclideanRotateSchwartz_tsupport_orderedPositive R hR φ hφ⟩

omit [NeZero d] in
/-- Closed support of a conjugate tensor product, block by block. -/
theorem tsupport_conj_tensorProduct_subset_split
    (left : SchwartzNPoint d n) (right : SchwartzNPoint d m)
    {A : Set (NPointDomain d n)} {B : Set (NPointDomain d m)}
    (hleft : tsupport (left : NPointDomain d n → ℂ) ⊆ A)
    (hright : tsupport (right : NPointDomain d m → ℂ) ⊆ B) :
    tsupport ((left.conj.tensorProduct right : SchwartzNPoint d (n + m)) :
        NPointDomain d (n + m) → ℂ) ⊆
      {x | splitFirst n m x ∈ A ∧ splitLast n m x ∈ B} := by
  have hclosed : IsClosed {x : NPointDomain d (n + m) |
      splitFirst n m x ∈ tsupport (left : NPointDomain d n → ℂ) ∧
        splitLast n m x ∈ tsupport (right : NPointDomain d m → ℂ)} :=
    ((isClosed_tsupport _).preimage (continuous_splitFirst (d := d))).inter
      ((isClosed_tsupport _).preimage (continuous_splitLast (d := d)))
  have hsub : tsupport ((left.conj.tensorProduct right : SchwartzNPoint d (n + m)) :
        NPointDomain d (n + m) → ℂ) ⊆ {x : NPointDomain d (n + m) |
      splitFirst n m x ∈ tsupport (left : NPointDomain d n → ℂ) ∧
        splitLast n m x ∈ tsupport (right : NPointDomain d m → ℂ)} := by
    refine closure_minimal ?_ hclosed
    intro x hx
    have hx' : starRingEnd ℂ (left (splitFirst n m x)) * right (splitLast n m x) ≠ 0 := hx
    refine ⟨subset_tsupport _ ?_, subset_tsupport _ ?_⟩
    · intro h0
      exact hx' (by rw [h0, map_zero, zero_mul])
    · exact right_ne_zero_of_mul hx'
  intro x hx
  exact ⟨hleft (hsub hx).1, hright (hsub hx).2⟩

omit [NeZero d] in
theorem mem_reflectedChronologicalRegion_of_split_neg_pos
    {x : NPointDomain d (n + m)}
    (hx : splitFirst n m x ∈ OrderedNegativeTimeRegion d n ∧
      splitLast n m x ∈ OrderedPositiveTimeRegion d m) :
    x ∈ ReflectedChronologicalRegion d n m :=
  ⟨fun i j hij => (hx.1 i).2 j hij, fun i j hij => (hx.2 i).2 j hij,
    fun i j => (hx.1 i).1.trans (hx.2 j).1⟩

omit [NeZero d] in
/-- In the reflected chronological order no two times are equal. -/
theorem not_mem_EqualTimeLocus_of_reflectedChronological
    {x : NPointDomain d (n + m)}
    (hx : x ∈ ReflectedChronologicalRegion d n m) :
    x ∉ EqualTimeLocus d (n + m) := by
  rintro ⟨i, j, hij, h⟩
  obtain ⟨hneg, hpos, hcross⟩ := hx
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      rcases lt_or_gt_of_ne (fun hc : i = j => hij (by rw [hc])) with hlt | hlt
      · exact absurd h (hneg i j hlt).ne'
      · exact absurd h (hneg j i hlt).ne
    | right j => exact absurd h (hcross i j).ne
  | right i =>
    induction j using Fin.addCases with
    | left j => exact absurd h (hcross j i).ne'
    | right j =>
      rcases lt_or_gt_of_ne (fun hc : i = j => hij (by rw [hc])) with hlt | hlt
      · exact absurd h (hpos i j hlt).ne
      · exact absurd h (hpos j i hlt).ne'

omit [NeZero d] in
theorem vanishes_of_tsupport_subset_reflectedChronological
    (f : SchwartzNPoint d (n + m))
    (hf : tsupport (f : NPointDomain d (n + m) → ℂ) ⊆
      ReflectedChronologicalRegion d n m) :
    VanishesToInfiniteOrderOnCoincidence f :=
  VanishesToInfiniteOrderOnCoincidence_of_tsupport_disjoint f
    (Set.disjoint_left.mpr fun _ hx =>
      not_mem_EqualTimeLocus_of_reflectedChronological (hf hx))

/-- The time order of two points in the frames `(T, e)` and `(T, -e)` is their
order in the original time. -/
theorem time_lt_of_all_axisPair
    {T : ℝ} (hT : 0 < T) {y z : SpacetimeDim d}
    (h : ∀ a : osiiAxisPairIndex d,
      ((osiiAxisPairRotationData T a).matrix.mulVec y) 0 <
        ((osiiAxisPairRotationData T a).matrix.mulVec z) 0) :
    y 0 < z 0 := by
  have hr : 0 < (osiiAxisPairRadius T)⁻¹ := inv_pos.mpr (osiiAxisPairRadius_pos T)
  let e : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  have h1 := h (e, true)
  have h2 := h (e, false)
  simp only [(osiiAxisPairRotationData T _).mulVec_time] at h1 h2
  have h1' := (mul_lt_mul_iff_right₀ hr).mp h1
  have h2' := (mul_lt_mul_iff_right₀ hr).mp h2
  simp only [Bool.false_eq_true, if_false, if_true] at h1' h2'
  nlinarith

/-- Order in the two frames `(T, e)` and `(T, -e)` implies order in the original
time. -/
theorem orderedPositive_of_all_axisPair
    {T : ℝ} (hT : 0 < T) {A : Set (NPointDomain d n)}
    (h : ∀ a : osiiAxisPairIndex d, A ⊆
      osiiEuclideanRotationOrderedPositiveTimeRegion
        (d := d) (n := n) (osiiAxisPairRotationData T a).matrix) :
    A ⊆ OrderedPositiveTimeRegion d n := by
  intro x hx i
  have hr : 0 < (osiiAxisPairRadius T)⁻¹ := inv_pos.mpr (osiiAxisPairRadius_pos T)
  let e : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  have hp := h (e, true) hx i
  have hm := h (e, false) hx i
  constructor
  · have h1 := hp.1
    have h2 := hm.1
    simp only [(osiiAxisPairRotationData T _).mulVec_time] at h1 h2
    have h1' := (mul_pos_iff_of_pos_left hr).mp h1
    have h2' := (mul_pos_iff_of_pos_left hr).mp h2
    simp only [Bool.false_eq_true, if_false, if_true] at h1' h2'
    nlinarith
  · intro j hij
    have h1 := hp.2 j hij
    have h2 := hm.2 j hij
    simp only [(osiiAxisPairRotationData T _).mulVec_time] at h1 h2
    have h1' := (mul_lt_mul_iff_right₀ hr).mp h1
    have h2' := (mul_lt_mul_iff_right₀ hr).mp h2
    simp only [Bool.false_eq_true, if_false, if_true] at h1' h2'
    nlinarith

/-- Order in the two frames `(T, e)` and `(T, -e)` implies order in the original
time. -/
theorem orderedNegative_of_all_axisPair
    {T : ℝ} (hT : 0 < T) {A : Set (NPointDomain d n)}
    (h : ∀ a : osiiAxisPairIndex d, A ⊆
      osiiEuclideanRotationOrderedNegativeTimeRegion
        (d := d) (n := n) (osiiAxisPairRotationData T a).matrix) :
    A ⊆ OrderedNegativeTimeRegion d n := by
  intro x hx i
  have hr : 0 < (osiiAxisPairRadius T)⁻¹ := inv_pos.mpr (osiiAxisPairRadius_pos T)
  let e : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  have hp := h (e, true) hx i
  have hm := h (e, false) hx i
  constructor
  · have h1 := hp.1
    have h2 := hm.1
    simp only [(osiiAxisPairRotationData T _).mulVec_time] at h1 h2
    have h1' := lt_of_mul_lt_mul_left (h1.trans_eq (mul_zero _).symm) hr.le
    have h2' := lt_of_mul_lt_mul_left (h2.trans_eq (mul_zero _).symm) hr.le
    simp only [Bool.false_eq_true, if_false, if_true] at h1' h2'
    nlinarith
  · intro j hij
    have h1 := hp.2 j hij
    have h2 := hm.2 j hij
    simp only [(osiiAxisPairRotationData T _).mulVec_time] at h1 h2
    have h1' := (mul_lt_mul_iff_right₀ hr).mp h1
    have h2' := (mul_lt_mul_iff_right₀ hr).mp h2
    simp only [Bool.false_eq_true, if_false, if_true] at h1' h2'
    nlinarith

/-- The directional input attached to one signed axis-pair direction. -/
noncomputable abbrev osiiAxisPairDirection
    (OS : ChronologicalSchwingerData d) (T : ℝ) (a : osiiAxisPairIndex d) :
    DirectionalBranch d OS.S (osiiAxisPairRotationData T a).matrix :=
  OS.direction (osiiAxisPairRotationData T a).matrix
    (osiiAxisPairRotationData T a).orthogonal
    (osiiAxisPairRotationData T a).det_one

/-- Left vector of one axis-pair direction, on sources written in the rotated
frame. -/
noncomputable abbrev osiiDirectionalLeftCLM
    (OS : ChronologicalSchwingerData d) (T : ℝ) (a : osiiAxisPairIndex d) (n : ℕ) :
    euclideanPositiveTimeSubmodule (d := d) n →L[ℂ] (osiiAxisPairDirection OS T a).H :=
  (osiiAxisPairDirection OS T a).left n

/-- Right vector of one axis-pair direction, on sources written in the rotated
frame. -/
noncomputable abbrev osiiDirectionalRightCLM
    (OS : ChronologicalSchwingerData d) (T : ℝ) (a : osiiAxisPairIndex d) (n : ℕ) :
    euclideanPositiveTimeSubmodule (d := d) n →L[ℂ] (osiiAxisPairDirection OS T a).H :=
  (osiiAxisPairDirection OS T a).right n

/-- The norm of an `n`-point source, either as an Osterwalder-Schrader vector or
as the left or right vector of a direction. The bounds for all of these are the
same. -/
def OSIISourceNorm (OS : ChronologicalSchwingerData d) (n : ℕ)
    (N : euclideanPositiveTimeSubmodule (d := d) n → ℝ) : Prop :=
  (∀ f, N f = ‖osiiPositiveTimeSingleVectorCLM OS n f‖) ∨
    ∃ (R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (hR : R.transpose * R = 1)
      (hdet : R.det = 1),
      (∀ f, N f = ‖(OS.direction R hR hdet).left n f‖) ∨
        (∀ f, N f = ‖(OS.direction R hR hdet).right n f‖)

theorem osiiSourceNorm_left (OS : ChronologicalSchwingerData d) (T : ℝ)
    (a : osiiAxisPairIndex d) (n : ℕ) :
    OSIISourceNorm OS n fun f => ‖osiiDirectionalLeftCLM OS T a n f‖ :=
  Or.inr ⟨_, _, _, Or.inl fun _ => rfl⟩

theorem osiiSourceNorm_right (OS : ChronologicalSchwingerData d) (T : ℝ)
    (a : osiiAxisPairIndex d) (n : ℕ) :
    OSIISourceNorm OS n fun f => ‖osiiDirectionalRightCLM OS T a n f‖ :=
  Or.inr ⟨_, _, _, Or.inr fun _ => rfl⟩

/-- Matrix elements of the directional evolution are jointly continuous. -/
theorem _root_.DirectionalBranch.continuousOn_inner_evolution
    {S : SchwingerFunctions d} {R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (B : DirectionalBranch d S R) :
    ContinuousOn (fun p : B.H × ℂ × B.H =>
        @inner ℂ B.H _ p.1 (B.evolution p.2.1 p.2.2))
      {p | 0 < p.2.1.re} := by
  rintro ⟨x₀, z₀, y₀⟩ hz₀
  have hz₀' : 0 < z₀.re := hz₀
  have hweak : ContinuousAt (fun z => @inner ℂ B.H _ x₀ (B.evolution z y₀)) z₀ :=
    ((B.evolution_differentiableOn x₀ y₀).continuousOn).continuousAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz₀')
  have hsum : Filter.Tendsto (fun p : B.H × ℂ × B.H =>
      ‖p.1 - x₀‖ * ‖p.2.2‖ + ‖x₀‖ * ‖p.2.2 - y₀‖ +
        ‖@inner ℂ B.H _ x₀ (B.evolution p.2.1 y₀) -
          @inner ℂ B.H _ x₀ (B.evolution z₀ y₀)‖)
      (nhdsWithin (x₀, z₀, y₀) {p | 0 < p.2.1.re}) (nhds 0) := by
    have h3 : ContinuousAt (fun p : B.H × ℂ × B.H =>
        @inner ℂ B.H _ x₀ (B.evolution p.2.1 y₀)) (x₀, z₀, y₀) :=
      ContinuousAt.comp (f := fun p : B.H × ℂ × B.H => p.2.1) (x := (x₀, z₀, y₀))
        hweak (by fun_prop)
    have hc : ContinuousAt (fun p : B.H × ℂ × B.H =>
        ‖p.1 - x₀‖ * ‖p.2.2‖ + ‖x₀‖ * ‖p.2.2 - y₀‖ +
          ‖@inner ℂ B.H _ x₀ (B.evolution p.2.1 y₀) -
            @inner ℂ B.H _ x₀ (B.evolution z₀ y₀)‖) (x₀, z₀, y₀) := by
      have h12 : ContinuousAt (fun p : B.H × ℂ × B.H =>
          ‖p.1 - x₀‖ * ‖p.2.2‖ + ‖x₀‖ * ‖p.2.2 - y₀‖) (x₀, z₀, y₀) := by fun_prop
      exact h12.add (h3.sub continuousAt_const).norm
    have := hc.tendsto
    simp only [sub_self, norm_zero, zero_mul, mul_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  change Filter.Tendsto _ _ (nhds (@inner ℂ B.H _ x₀ (B.evolution z₀ y₀)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hsum
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp' : ‖B.evolution p.2.1‖ ≤ 1 := B.evolution_norm_le_one _ hp
  have hle : ∀ y : B.H, ‖B.evolution p.2.1 y‖ ≤ ‖y‖ := fun y =>
    (ContinuousLinearMap.le_opNorm _ _).trans
      (by simpa using mul_le_mul_of_nonneg_right hp' (norm_nonneg y))
  have hdecomp :
      @inner ℂ B.H _ p.1 (B.evolution p.2.1 p.2.2) -
          @inner ℂ B.H _ x₀ (B.evolution z₀ y₀) =
        @inner ℂ B.H _ (p.1 - x₀) (B.evolution p.2.1 p.2.2) +
          @inner ℂ B.H _ x₀ (B.evolution p.2.1 (p.2.2 - y₀)) +
          (@inner ℂ B.H _ x₀ (B.evolution p.2.1 y₀) -
            @inner ℂ B.H _ x₀ (B.evolution z₀ y₀)) := by
    rw [inner_sub_left, map_sub, inner_sub_right]
    ring
  rw [hdecomp]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) le_rfl)
  · exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hle _) (norm_nonneg _))
  · exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hle _) (norm_nonneg _))

/-- A pair of source tests admissible for the canonical rotation attached to
one signed axis-pair direction. -/
structure OSIIAxisPairRotatedSourcePacket
    (d n m : ℕ) [NeZero d]
    (T : ℝ) (a : osiiAxisPairIndex d) where
  left : SchwartzNPoint d n
  left_support :
    tsupport ((left : SchwartzNPoint d n) : NPointDomain d n → ℂ) ⊆
      osiiEuclideanRotationOrderedPositiveTimeRegion (d := d) (n := n)
        (osiiAxisPairRotationData T a).matrix
  right : SchwartzNPoint d m
  right_support :
    tsupport ((right : SchwartzNPoint d m) : NPointDomain d m → ℂ) ⊆
      osiiEuclideanRotationOrderedPositiveTimeRegion (d := d) (n := m)
        (osiiAxisPairRotationData T a).matrix

namespace OSIIAxisPairRotatedSourcePacket

/-- Build an admissible directional packet from ordinary ordered
positive-time sources in the selected rotated frame. -/
noncomputable def ofRotatedPositive
    (T : ℝ) (a : osiiAxisPairIndex d)
    (left : SchwartzNPoint d n)
    (hleft :
      tsupport ((left : SchwartzNPoint d n) : NPointDomain d n → ℂ) ⊆
        OrderedPositiveTimeRegion d n)
    (right : SchwartzNPoint d m)
    (hright :
      tsupport ((right : SchwartzNPoint d m) : NPointDomain d m → ℂ) ⊆
        OrderedPositiveTimeRegion d m) :
    OSIIAxisPairRotatedSourcePacket d n m T a where
  left :=
    osiiEuclideanUnrotateSchwartz
      (osiiAxisPairRotationData T a).matrix
      (osiiAxisPairRotationData T a).orthogonal left
  left_support :=
    osiiEuclideanUnrotateSchwartz_tsupport_orderedPositive
      (osiiAxisPairRotationData T a).matrix
      (osiiAxisPairRotationData T a).orthogonal left hleft
  right :=
    osiiEuclideanUnrotateSchwartz
      (osiiAxisPairRotationData T a).matrix
      (osiiAxisPairRotationData T a).orthogonal right
  right_support :=
    osiiEuclideanUnrotateSchwartz_tsupport_orderedPositive
      (osiiAxisPairRotationData T a).matrix
      (osiiAxisPairRotationData T a).orthogonal right hright

/-- Freeze every inactive axis-pair coefficient into an ordinary
positive-time source in the selected rotated frame. The `T > 1` condition
ensures that the rotated frozen translation has nonnegative time component. -/
noncomputable def ofRotatedPositiveFrozen
    (T : ℝ) (hT : 1 < T)
    (c : osiiAxisPairIndex d → ℝ)
    (hc : ∀ b, 0 ≤ c b)
    (a : osiiAxisPairIndex d)
    (left : SchwartzNPoint d n)
    (hleft :
      tsupport ((left : SchwartzNPoint d n) : NPointDomain d n → ℂ) ⊆
        OrderedPositiveTimeRegion d n)
    (right : SchwartzNPoint d m)
    (hright :
      tsupport ((right : SchwartzNPoint d m) : NPointDomain d m → ℂ) ⊆
        OrderedPositiveTimeRegion d m) :
    OSIIAxisPairRotatedSourcePacket d n m T a :=
  ofRotatedPositive T a left hleft
    (translateSchwartzNPoint (d := d)
      ((osiiAxisPairRotationData T a).matrix.mulVec
        (osiiAxisPairFrozenTranslation (d := d) T c a)) right)
    (osiiEuclideanTranslation_preserves_orderedPositive
      ((osiiAxisPairRotationData T a).matrix.mulVec
        (osiiAxisPairFrozenTranslation (d := d) T c a))
      ((osiiAxisPairRotationData T a).mulVec_frozenTranslation_time_nonneg
        hT c hc)
      right hright)

/-- Build a directional packet from one common left source. The inserted
compensation makes the inverse-rotated real edge recover that source exactly. -/
noncomputable def compensatedLeft
    (T : ℝ) (a : osiiAxisPairIndex d)
    (left : SchwartzNPoint d n)
    (hleft :
      tsupport ((left : SchwartzNPoint d n) : NPointDomain d n → ℂ) ⊆
        osiiEuclideanRotationOrderedNegativeTimeRegion
          (d := d) (n := n) (osiiAxisPairRotationData T a).matrix)
    (right : SchwartzNPoint d m)
    (hright :
      tsupport ((right : SchwartzNPoint d m) : NPointDomain d m → ℂ) ⊆
        osiiEuclideanRotationOrderedPositiveTimeRegion
          (d := d) (n := m) (osiiAxisPairRotationData T a).matrix) :
    OSIIAxisPairRotatedSourcePacket d n m T a where
  left :=
    osiiEuclideanCompensatedLeftSchwartz
      (osiiAxisPairRotationData T a).matrix
      (osiiAxisPairRotationData T a).orthogonal left
  left_support :=
    osiiEuclideanCompensatedLeftSchwartz_tsupport_orderedPositive
      (osiiAxisPairRotationData T a).matrix
      (osiiAxisPairRotationData T a).orthogonal left hleft
  right := right
  right_support := hright

/-- Freeze all inactive nonnegative axis-pair coefficients into the right
source while retaining one active semigroup coefficient. -/
noncomputable def compensatedFrozen
    (T : ℝ) (hT : 1 < T)
    (c : osiiAxisPairIndex d → ℝ)
    (hc : ∀ b, 0 ≤ c b)
    (a : osiiAxisPairIndex d)
    (left : SchwartzNPoint d n)
    (hleft :
      tsupport ((left : SchwartzNPoint d n) : NPointDomain d n → ℂ) ⊆
        osiiEuclideanRotationOrderedNegativeTimeRegion
          (d := d) (n := n) (osiiAxisPairRotationData T a).matrix)
    (right : SchwartzNPoint d m)
    (hright :
      tsupport ((right : SchwartzNPoint d m) : NPointDomain d m → ℂ) ⊆
        osiiEuclideanRotationOrderedPositiveTimeRegion
          (d := d) (n := m) (osiiAxisPairRotationData T a).matrix) :
    OSIIAxisPairRotatedSourcePacket d n m T a :=
  compensatedLeft T a left hleft
    (translateSchwartzNPoint (d := d)
      (osiiAxisPairFrozenTranslation (d := d) T c a) right)
    (osiiEuclideanTranslation_preserves_orientedPositive
      (osiiAxisPairRotationData T a).matrix
      (osiiAxisPairFrozenTranslation (d := d) T c a)
      ((osiiAxisPairRotationData T a).mulVec_frozenTranslation_time_nonneg
        hT c hc)
      right hright)

/-- Canonical common source on the full positive axis-pair real edge. -/
def commonRealSource
    (T : ℝ) (c : osiiAxisPairIndex d → ℝ)
    (left : SchwartzNPoint d n) (right : SchwartzNPoint d m) :
    SchwartzNPoint d (n + m) :=
  left.conj.tensorProduct
    (translateSchwartzNPoint (d := d)
      (∑ b : osiiAxisPairIndex d,
        c b • osiiAxisPairDir (d := d) T b) right)

/-- The matrix element of the directional evolution owned by a source packet. -/
noncomputable def branchOfOS
    (P : OSIIAxisPairRotatedSourcePacket d n m T a)
    (OS : ChronologicalSchwingerData d) :
    ℂ → ℂ :=
  fun z =>
    @inner ℂ (osiiAxisPairDirection OS T a).H _
      (osiiDirectionalLeftCLM OS T a n
        (osiiEuclideanRotatePositiveTimeComponent
          (osiiAxisPairRotationData T a).matrix
          (osiiAxisPairRotationData T a).orthogonal P.left P.left_support))
      ((osiiAxisPairDirection OS T a).evolution ((osiiAxisPairRadius T : ℂ) * z)
        (osiiDirectionalRightCLM OS T a m
          (osiiEuclideanRotatePositiveTimeComponent
            (osiiAxisPairRotationData T a).matrix
            (osiiAxisPairRotationData T a).orthogonal P.right P.right_support)))

/-- The same branch, with the growth hypothesis as an unused index. -/
def branch
    (P : OSIIAxisPairRotatedSourcePacket d n m T a)
    (OS : ChronologicalSchwingerData d)
    (_lgc : OSLinearGrowthCondition d OS) :
    ℂ → ℂ :=
  P.branchOfOS OS

theorem branch_eq_branchOfOS
    (P : OSIIAxisPairRotatedSourcePacket d n m T a)
    (OS : ChronologicalSchwingerData d)
    (lgc : OSLinearGrowthCondition d OS)
    (z : ℂ) (_hz : 0 < z.re) :
    P.branch OS lgc z = P.branchOfOS OS z := rfl

/-- Every packet branch is holomorphic on the right half-plane. -/
theorem branchOfOS_differentiableOn
    (P : OSIIAxisPairRotatedSourcePacket d n m T a)
    (OS : ChronologicalSchwingerData d) :
    DifferentiableOn ℂ (P.branchOfOS OS) {z : ℂ | 0 < z.re} := by
  have hscale :
      DifferentiableOn ℂ
        (fun z : ℂ => (osiiAxisPairRadius T : ℂ) * z)
        {z : ℂ | 0 < z.re} :=
    (differentiable_id.const_mul (osiiAxisPairRadius T : ℂ)).differentiableOn
  exact ((osiiAxisPairDirection OS T a).evolution_differentiableOn _ _).comp hscale
    (fun z hz => by
      simpa [Complex.mul_re] using mul_pos (osiiAxisPairRadius_pos T) hz)

/-- The packet branch is bounded by the product of its two vector norms. -/
theorem norm_branchOfOS_le
    (P : OSIIAxisPairRotatedSourcePacket d n m T a)
    (OS : ChronologicalSchwingerData d)
    (z : ℂ) (hz : 0 < z.re) :
    ‖P.branchOfOS OS z‖ ≤
      ‖osiiDirectionalLeftCLM OS T a n
          (osiiEuclideanRotatePositiveTimeComponent
            (osiiAxisPairRotationData T a).matrix
            (osiiAxisPairRotationData T a).orthogonal
            P.left P.left_support)‖ *
        ‖osiiDirectionalRightCLM OS T a m
          (osiiEuclideanRotatePositiveTimeComponent
            (osiiAxisPairRotationData T a).matrix
            (osiiAxisPairRotationData T a).orthogonal
            P.right P.right_support)‖ := by
  have hw : 0 < ((osiiAxisPairRadius T : ℂ) * z).re := by
    simpa [Complex.mul_re] using mul_pos (osiiAxisPairRadius_pos T) hz
  refine (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right
    ((osiiAxisPairDirection OS T a).evolution_norm_le_one _ hw) (norm_nonneg _)).trans ?_
  rw [one_mul]

/-- The actual original-OS branch depends only on the two Schwartz sources;
ordered-support witnesses remain propositionally irrelevant. -/
theorem branchOfOS_eq_of_source_eq
    (P Q : OSIIAxisPairRotatedSourcePacket d n m T a)
    (hleft : P.left = Q.left)
    (hright : P.right = Q.right)
    (OS : ChronologicalSchwingerData d) :
    P.branchOfOS OS = Q.branchOfOS OS := by
  rcases P with ⟨Pleft, Pleft_support, Pright, Pright_support⟩
  rcases Q with ⟨Qleft, Qleft_support, Qright, Qright_support⟩
  dsimp at hleft hright ⊢
  subst Qleft
  subst Qright
  rfl

/-- A packet branch depends only on its two Schwartz sources; support proofs
are propositionally irrelevant. -/
theorem branch_eq_of_source_eq
    (P Q : OSIIAxisPairRotatedSourcePacket d n m T a)
    (hleft : P.left = Q.left)
    (hright : P.right = Q.right)
    (OS : ChronologicalSchwingerData d)
    (lgc : OSLinearGrowthCondition d OS) :
    P.branch OS lgc = Q.branch OS lgc := by
  rcases P with ⟨Pleft, Pleft_support, Pright, Pright_support⟩
  rcases Q with ⟨Qleft, Qleft_support, Qright, Qright_support⟩
  dsimp at hleft hright ⊢
  subst Qleft
  subst Qright
  rfl

/-- Every admissible source packet gives a holomorphic one-direction branch. -/
theorem branch_differentiableOn
    (P : OSIIAxisPairRotatedSourcePacket d n m T a)
    (OS : ChronologicalSchwingerData d)
    (lgc : OSLinearGrowthCondition d OS) :
    DifferentiableOn ℂ (P.branch OS lgc) {z : ℂ | 0 < z.re} :=
  P.branchOfOS_differentiableOn OS

/-- The zero-diagonal source produced directly by the rotated positive-time
semigroup on a positive real coefficient. -/
noncomputable def rotatedRealSource
    (P : OSIIAxisPairRotatedSourcePacket d n m T a)
    (u : ℝ) :
    SchwartzNPoint d (n + m) :=
  (osiiEuclideanRotateSchwartz
      (osiiAxisPairRotationData T a).matrix
      (osiiAxisPairRotationData T a).orthogonal
      P.left).osConjTensorProduct
    (osiiEuclideanRotateSchwartz
      (osiiAxisPairRotationData T a).matrix
      (osiiAxisPairRotationData T a).orthogonal
      (translateSchwartzNPoint (d := d)
        (u • osiiAxisPairDir (d := d) T a) P.right))

/-- The source obtained by transporting the semigroup real edge back to the
original Euclidean coordinates. This is the object to compare with a common
Section 4.3 Schwinger germ. -/
noncomputable def unrotatedRealSource
    (P : OSIIAxisPairRotatedSourcePacket d n m T a)
    (u : ℝ) :
    SchwartzNPoint d (n + m) :=
  osiiEuclideanUnrotateSchwartz
    (osiiAxisPairRotationData T a).matrix
    (osiiAxisPairRotationData T a).orthogonal
    (P.rotatedRealSource u)

/-- Pointwise form of the comparison source. The right block is now translated
by the genuine signed spacetime direction; all residual direction dependence
is isolated in the conjugated time reflection on the left block. -/
@[simp] theorem unrotatedRealSource_apply
    (P : OSIIAxisPairRotatedSourcePacket d n m T a)
    (u : ℝ) (x : NPointDomain d (n + m)) :
    P.unrotatedRealSource u x =
      starRingEnd ℂ
          (P.left (fun i =>
            osiiEuclideanRotatedTimeReflection
              (osiiAxisPairRotationData T a).matrix
              (splitFirst n m x i))) *
        P.right (fun j =>
          splitLast n m x j -
            u • osiiAxisPairDir (d := d) T a) := by
  simp only [unrotatedRealSource, rotatedRealSource,
    osiiEuclideanUnrotateSchwartz_apply,
    osiiEuclideanRotateSchwartz_apply,
    SchwartzNPoint.osConjTensorProduct, SchwartzMap.tensorProduct_apply,
    SchwartzNPoint.osConj_apply, timeReflectionN,
    osiiEuclideanRotatedTimeReflection, translateSchwartzNPoint_apply]
  apply congrArg₂ (· * ·)
  · apply congrArg (starRingEnd ℂ)
    congr 1
  · congr 1
    funext j
    change
      (osiiAxisPairRotationData T a).matrix.transpose.mulVec
          ((osiiAxisPairRotationData T a).matrix.mulVec
            (splitLast n m x j)) -
        u • osiiAxisPairDir (d := d) T a =
      splitLast n m x j -
        u • osiiAxisPairDir (d := d) T a
    rw [Matrix.mulVec_mulVec,
      (osiiAxisPairRotationData T a).orthogonal]
    simp

/- The compensated packet removes all direction dependence from the left
factor of the inverse-rotated real edge. -/
@[simp] theorem compensatedLeft_unrotatedRealSource_apply
    (T : ℝ) (a : osiiAxisPairIndex d)
    (left : SchwartzNPoint d n)
    (hleft :
      tsupport ((left : SchwartzNPoint d n) : NPointDomain d n → ℂ) ⊆
        osiiEuclideanRotationOrderedNegativeTimeRegion
          (d := d) (n := n) (osiiAxisPairRotationData T a).matrix)
    (right : SchwartzNPoint d m)
    (hright :
      tsupport ((right : SchwartzNPoint d m) : NPointDomain d m → ℂ) ⊆
        osiiEuclideanRotationOrderedPositiveTimeRegion
          (d := d) (n := m) (osiiAxisPairRotationData T a).matrix)
    (u : ℝ) (x : NPointDomain d (n + m)) :
    (compensatedLeft T a left hleft right hright).unrotatedRealSource u x =
      starRingEnd ℂ (left (splitFirst n m x)) *
        right (fun j =>
          splitLast n m x j -
            u • osiiAxisPairDir (d := d) T a) := by
  rw [unrotatedRealSource_apply]
  simp only [compensatedLeft, osiiEuclideanCompensatedLeftSchwartz_apply]
  apply congrArg₂ (· * ·)
  · apply congrArg (starRingEnd ℂ)
    congr 1
    funext i
    exact
      osiiEuclideanRotatedTimeReflection_involutive
        (osiiAxisPairRotationData T a).matrix
        (osiiAxisPairRotationData T a).orthogonal
        (splitFirst n m x i)
  · rfl

/- At the selected coefficient, every frozen packet has the same full
axis-pair translation on its inverse-rotated real edge. -/
@[simp] theorem compensatedFrozen_unrotatedRealSource_selected_apply
    (T : ℝ) (hT : 1 < T)
    (c : osiiAxisPairIndex d → ℝ)
    (hc : ∀ b, 0 ≤ c b)
    (a : osiiAxisPairIndex d)
    (left : SchwartzNPoint d n)
    (hleft :
      tsupport ((left : SchwartzNPoint d n) : NPointDomain d n → ℂ) ⊆
        osiiEuclideanRotationOrderedNegativeTimeRegion
          (d := d) (n := n) (osiiAxisPairRotationData T a).matrix)
    (right : SchwartzNPoint d m)
    (hright :
      tsupport ((right : SchwartzNPoint d m) : NPointDomain d m → ℂ) ⊆
        osiiEuclideanRotationOrderedPositiveTimeRegion
          (d := d) (n := m) (osiiAxisPairRotationData T a).matrix)
    (x : NPointDomain d (n + m)) :
    (compensatedFrozen T hT c hc a left hleft right hright).unrotatedRealSource
        (c a) x =
      starRingEnd ℂ (left (splitFirst n m x)) *
        right (fun j =>
          splitLast n m x j -
            ∑ b : osiiAxisPairIndex d,
              c b • osiiAxisPairDir (d := d) T b) := by
  rw [compensatedFrozen, compensatedLeft_unrotatedRealSource_apply]
  simp only [translateSchwartzNPoint_apply]
  apply congrArg₂ (· * ·)
  · rfl
  · congr 1
    funext j
    rw [← osiiAxisPairFrozenTranslation_add_selected
      (d := d) T c a]
    module

omit [NeZero d] in
@[simp] theorem commonRealSource_apply
    (T : ℝ) (c : osiiAxisPairIndex d → ℝ)
    (left : SchwartzNPoint d n) (right : SchwartzNPoint d m)
    (x : NPointDomain d (n + m)) :
    commonRealSource T c left right x =
      starRingEnd ℂ (left (splitFirst n m x)) *
        right (fun j =>
          splitLast n m x j -
            ∑ b : osiiAxisPairIndex d,
              c b • osiiAxisPairDir (d := d) T b) := by
  rfl

theorem compensatedFrozen_unrotatedRealSource_selected_eq_commonRealSource
    (T : ℝ) (hT : 1 < T)
    (c : osiiAxisPairIndex d → ℝ)
    (hc : ∀ b, 0 ≤ c b)
    (a : osiiAxisPairIndex d)
    (left : SchwartzNPoint d n)
    (hleft :
      tsupport ((left : SchwartzNPoint d n) : NPointDomain d n → ℂ) ⊆
        osiiEuclideanRotationOrderedNegativeTimeRegion
          (d := d) (n := n) (osiiAxisPairRotationData T a).matrix)
    (right : SchwartzNPoint d m)
    (hright :
      tsupport ((right : SchwartzNPoint d m) : NPointDomain d m → ℂ) ⊆
        osiiEuclideanRotationOrderedPositiveTimeRegion
          (d := d) (n := m) (osiiAxisPairRotationData T a).matrix) :
    (compensatedFrozen T hT c hc a left hleft right hright).unrotatedRealSource
        (c a) =
      commonRealSource T c left right := by
  ext x
  exact compensatedFrozen_unrotatedRealSource_selected_apply
    T hT c hc a left hleft right hright x

/-- The common source of two blocks that are ordered in the original time is in
the reflected chronological order. -/
theorem commonRealSource_tsupport_reflectedChronological
    (T : ℝ) (hT : 1 < T)
    (c : osiiAxisPairIndex d → ℝ)
    (hc : ∀ b, 0 ≤ c b)
    (left : SchwartzNPoint d n)
    (hleft : tsupport (left : NPointDomain d n → ℂ) ⊆ OrderedNegativeTimeRegion d n)
    (right : SchwartzNPoint d m)
    (hright : tsupport (right : NPointDomain d m → ℂ) ⊆ OrderedPositiveTimeRegion d m) :
    tsupport (commonRealSource T c left right : NPointDomain d (n + m) → ℂ) ⊆
      ReflectedChronologicalRegion d n m := by
  have h := tsupport_conj_tensorProduct_subset_split left
    (translateSchwartzNPoint (d := d)
      (∑ b : osiiAxisPairIndex d, c b • osiiAxisPairDir (d := d) T b) right) hleft
    (osiiEuclideanTranslation_preserves_orderedPositive _ (by
      rw [Finset.sum_apply]
      refine Finset.sum_nonneg fun b _ => ?_
      have hdir : osiiAxisPairDir (d := d) T b 0 = T := by simp [osiiAxisPairDir]
      rw [Pi.smul_apply, hdir, smul_eq_mul]
      exact mul_nonneg (hc b) (by linarith)) right hright)
  exact fun x hx => mem_reflectedChronologicalRegion_of_split_neg_pos (h hx)

/-- The edge of the directional input, in the original coordinates. -/
theorem branchOfOS_ofReal_eq_unrotated_schwinger
    (P : OSIIAxisPairRotatedSourcePacket d n m T a)
    (OS : ChronologicalSchwingerData d)
    (u : ℝ) (hu : 0 < u)
    (hsupp : tsupport (P.unrotatedRealSource u : NPointDomain d (n + m) → ℂ) ⊆
      ReflectedChronologicalRegion d n m) :
    P.branchOfOS OS (u : ℂ) =
      OS.S (n + m) (ZeroDiagonalSchwartz.ofClassical
        (P.unrotatedRealSource u)) := by
  have hzero := vanishes_of_tsupport_subset_reflectedChronological _ hsupp
  have hcoe := ZeroDiagonalSchwartz.coe_ofClassical_of_vanishes
    (f := P.unrotatedRealSource u) hzero
  have hut : 0 < osiiAxisPairRadius T * u := mul_pos (osiiAxisPairRadius_pos T) hu
  have hedge := (osiiAxisPairDirection OS T a).edge n m
    (osiiEuclideanRotatePositiveTimeComponent
      (osiiAxisPairRotationData T a).matrix
      (osiiAxisPairRotationData T a).orthogonal P.left P.left_support)
    (osiiEuclideanRotatePositiveTimeComponent
      (osiiAxisPairRotationData T a).matrix
      (osiiAxisPairRotationData T a).orthogonal P.right P.right_support)
    (osiiAxisPairRadius T * u) hut
    (ZeroDiagonalSchwartz.ofClassical (P.unrotatedRealSource u))
    (by
      intro x
      rw [hcoe, unrotatedRealSource, osiiEuclideanUnrotateSchwartz_apply,
        rotatedRealSource, osiiEuclideanRotateSchwartz_translate,
        osiiAxisPairRotation_mulVec_smul_dir
          (osiiAxisPairRotationData T a).orthogonal
          (osiiAxisPairRotationData T a).transpose_timeShift]
      simp only [SchwartzNPoint.osConjTensorProduct, SchwartzMap.tensorProduct_apply,
        SchwartzNPoint.osConj_apply, translateSchwartzNPoint_apply, mul_comm u]
      rfl)
    (by rw [hcoe]; exact hsupp)
  rw [← hedge, branchOfOS]
  push_cast
  rfl

/-- The compensated frozen packet has the common source as its real edge. The
sources are ordered both in the rotated and in the original time. -/
theorem compensatedFrozen_branchOfOS_selected_eq_common_schwinger
    (OS : ChronologicalSchwingerData d)
    (T : ℝ) (hT : 1 < T)
    (c : osiiAxisPairIndex d → ℝ)
    (hc : ∀ b, 0 ≤ c b)
    (a : osiiAxisPairIndex d)
    (hca : 0 < c a)
    (left : SchwartzNPoint d n)
    (hleft :
      tsupport ((left : SchwartzNPoint d n) : NPointDomain d n → ℂ) ⊆
        osiiEuclideanRotationOrderedNegativeTimeRegion
          (d := d) (n := n) (osiiAxisPairRotationData T a).matrix)
    (right : SchwartzNPoint d m)
    (hright :
      tsupport ((right : SchwartzNPoint d m) : NPointDomain d m → ℂ) ⊆
        osiiEuclideanRotationOrderedPositiveTimeRegion
          (d := d) (n := m) (osiiAxisPairRotationData T a).matrix)
    (hcommon : tsupport (commonRealSource T c left right : NPointDomain d (n + m) → ℂ) ⊆
      ReflectedChronologicalRegion d n m) :
    (compensatedFrozen T hT c hc a left hleft right hright).branchOfOS
        OS (c a : ℂ) =
      OS.S (n + m) (ZeroDiagonalSchwartz.ofClassical
        (commonRealSource T c left right)) := by
  have heq := compensatedFrozen_unrotatedRealSource_selected_eq_commonRealSource
    T hT c hc a left hleft right hright
  rw [branchOfOS_ofReal_eq_unrotated_schwinger
    (compensatedFrozen T hT c hc a left hleft right hright) OS (c a) hca
    (by
      rw [heq]
      exact hcommon), heq]

theorem compensatedFrozen_branch_selected_eq_common_schwinger
    (OS : ChronologicalSchwingerData d)
    (lgc : OSLinearGrowthCondition d OS)
    (T : ℝ) (hT : 1 < T)
    (c : osiiAxisPairIndex d → ℝ)
    (hc : ∀ b, 0 ≤ c b)
    (a : osiiAxisPairIndex d)
    (hca : 0 < c a)
    (left : SchwartzNPoint d n)
    (hleft :
      tsupport ((left : SchwartzNPoint d n) : NPointDomain d n → ℂ) ⊆
        osiiEuclideanRotationOrderedNegativeTimeRegion
          (d := d) (n := n) (osiiAxisPairRotationData T a).matrix)
    (right : SchwartzNPoint d m)
    (hright :
      tsupport ((right : SchwartzNPoint d m) : NPointDomain d m → ℂ) ⊆
        osiiEuclideanRotationOrderedPositiveTimeRegion
          (d := d) (n := m) (osiiAxisPairRotationData T a).matrix)
    (hcommon : tsupport (commonRealSource T c left right : NPointDomain d (n + m) → ℂ) ⊆
      ReflectedChronologicalRegion d n m) :
    (compensatedFrozen T hT c hc a left hleft right hright).branch
        OS lgc (c a : ℂ) =
      OS.S (n + m) (ZeroDiagonalSchwartz.ofClassical
        (commonRealSource T c left right)) :=
  compensatedFrozen_branchOfOS_selected_eq_common_schwinger
    OS T hT c hc a hca left hleft right hright hcommon

/-- Compensated frozen branches depend on the real coefficient base only away
from their selected active coefficient. -/
theorem compensatedFrozen_branch_congr_of_eq_off_selected
    (OS : ChronologicalSchwingerData d)
    (lgc : OSLinearGrowthCondition d OS)
    (T : ℝ) (hT : 1 < T)
    {c e : osiiAxisPairIndex d → ℝ}
    (hc : ∀ b, 0 ≤ c b)
    (he : ∀ b, 0 ≤ e b)
    (a : osiiAxisPairIndex d)
    (hce : ∀ b, b ≠ a → c b = e b)
    (left : SchwartzNPoint d n)
    (hleft :
      tsupport ((left : SchwartzNPoint d n) : NPointDomain d n → ℂ) ⊆
        osiiEuclideanRotationOrderedNegativeTimeRegion
          (d := d) (n := n) (osiiAxisPairRotationData T a).matrix)
    (right : SchwartzNPoint d m)
    (hright :
      tsupport ((right : SchwartzNPoint d m) : NPointDomain d m → ℂ) ⊆
        osiiEuclideanRotationOrderedPositiveTimeRegion
          (d := d) (n := m) (osiiAxisPairRotationData T a).matrix) :
    (compensatedFrozen T hT c hc a
        left hleft right hright).branch OS lgc =
      (compensatedFrozen T hT e he a
        left hleft right hright).branch OS lgc := by
  apply branch_eq_of_source_eq
  · rfl
  · dsimp [compensatedFrozen, compensatedLeft]
    rw [osiiAxisPairFrozenTranslation_congr_of_eq_off_selected T a hce]

end OSIIAxisPairRotatedSourcePacket

end OSReconstruction
