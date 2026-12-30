import PhysProof.Physics.Gravity.SurfaceFactorExample
import PhysProof.Physics.Gravity.SurfaceFactorSize

/-! An Entropy With a Surface Factor, the Same at All Times — An example meets every assumption of the surface law, has a factor above zero and is alike at all places and times. It singles out observers at rest and is no model of nature. -/

open Set Filter Topology MeasureTheory PhysProof.Gravity.CellEntropyBound
  PhysProof.Gravity.CellEntropyLimitedFrames PhysProof.Gravity.CellEntropyExamples
  PhysProof.Gravity.BoxEntropy PhysProof.Gravity.LargeBoxEntropy
  PhysProof.Gravity.OneSurfaceFactor PhysProof.Gravity.BoxEntropyExamples
  PhysProof.Gravity.SurfaceFactorExample PhysProof.Gravity.SurfaceFactorSize
open scoped ENNReal

noncomputable section

namespace PhysProof.Gravity.SteadyEntropyExample

def nearAt (ε t : ℝ) (R : Set (Fin 4 → ℝ)) : Set Space := {x | ∃ s, |s - t| ≤ ε ∧ event s x ∈ R}

def pieces (F : Finset (ℝ × Set Space)) : Set (Fin 4 → ℝ) := ⋃ p ∈ F, slice (fun _ => p.1) p.2

def steadyCost (ε : ℝ) (p : Finset (ℝ × Set Space) × Set (Fin 4 → ℝ)) : ℝ≥0∞ :=
  ∑ q ∈ p.1, ENNReal.ofReal (neighbourPairs ε q.2) + 6 * ⨆ t, volume (nearAt ε t p.2)

def IsSplit (A : Set (Fin 4 → ℝ)) (p : Finset (ℝ × Set Space) × Set (Fin 4 → ℝ)) : Prop :=
  (∀ q ∈ p.1, q.2 ∈ blocks) ∧ SameObservers A (pieces p.1 ∪ p.2)

def steadyPairs (ε : ℝ) (A : Set (Fin 4 → ℝ)) : ℝ≥0∞ :=
  ⨅ (p : Finset (ℝ × Set Space) × Set (Fin 4 → ℝ)) (_ : IsSplit A p), steadyCost ε p

theorem steadyPairs_le {ε : ℝ} {A : Set (Fin 4 → ℝ)}
    {p : Finset (ℝ × Set Space) × Set (Fin 4 → ℝ)} (h : IsSplit A p) :
    steadyPairs ε A ≤ steadyCost ε p := iInf₂_le p h

theorem steadyPairs_union_le (ε : ℝ) (A B : Set (Fin 4 → ℝ)) :
    steadyPairs ε (A ∪ B) ≤ steadyPairs ε A + steadyPairs ε B := by
  classical
  conv_rhs => simp only [steadyPairs, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf₂ fun p hp => le_iInf₂ fun q hq => ?_
  have h1 : IsSplit (A ∪ B) (q.1 ∪ p.1, q.2 ∪ p.2) := by
    refine ⟨fun r hr => (Finset.mem_union.mp hr).elim (hq.1 r) (hp.1 r), fun e w hw => ?_⟩
    have h2 : pieces (q.1 ∪ p.1) = pieces q.1 ∪ pieces p.1 := Finset.set_biUnion_union _ _ _
    simp only [h2, meets_union, hq.2 e w hw, hp.2 e w hw]
    tauto
  refine (steadyPairs_le h1).trans ?_
  have h3 : ∑ r ∈ q.1 ∪ p.1, ENNReal.ofReal (neighbourPairs ε r.2) ≤
      ∑ r ∈ q.1, ENNReal.ofReal (neighbourPairs ε r.2) +
        ∑ r ∈ p.1, ENNReal.ofReal (neighbourPairs ε r.2) := by
    rw [← Finset.sum_union_inter]
    exact le_self_add
  have h4 : ⨆ t, volume (nearAt ε t (q.2 ∪ p.2)) ≤
      (⨆ t, volume (nearAt ε t q.2)) + ⨆ t, volume (nearAt ε t p.2) := by
    refine iSup_le fun t => ?_
    have h5 : nearAt ε t (q.2 ∪ p.2) = nearAt ε t q.2 ∪ nearAt ε t p.2 := by
      ext x
      simp only [nearAt, mem_union, mem_ofPred_eq]
      grind
    rw [h5]
    exact (measure_union_le _ _).trans (add_le_add (le_iSup (fun t => volume (nearAt ε t q.2)) t)
      (le_iSup (fun t => volume (nearAt ε t p.2)) t))
  simp only [steadyCost]
  calc _ ≤ ∑ r ∈ q.1, ENNReal.ofReal (neighbourPairs ε r.2) +
        ∑ r ∈ p.1, ENNReal.ofReal (neighbourPairs ε r.2) +
        6 * ((⨆ t, volume (nearAt ε t q.2)) + ⨆ t, volume (nearAt ε t p.2)) := by gcongr
    _ = _ := by ring

theorem steadyPairs_congr {ε : ℝ} {A A' : Set (Fin 4 → ℝ)} (h : SameObservers A A') :
    steadyPairs ε A = steadyPairs ε A' := by
  have h1 : ∀ p, IsSplit A p ↔ IsSplit A' p := fun p =>
    and_congr_right fun _ => ⟨fun hB e w hw => (h e w hw).symm.trans (hB e w hw),
      fun hB e w hw => (h e w hw).trans (hB e w hw)⟩
  simp only [steadyPairs, h1]

theorem event_add_event (s t : ℝ) (x y : Space) :
    event s x + event t y = event (s + t) (x + y) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [event_zero, event_succ]

theorem exists_event (a : Fin 4 → ℝ) : ∃ s x, a = event s x :=
  ⟨a 0, WithLp.toLp 2 fun j => a j.succ, funext fun j => Fin.cases rfl (fun _ => rfl) j⟩

theorem nearAt_shift (ε t s : ℝ) (y : Space) (R : Set (Fin 4 → ℝ)) :
    nearAt ε t ((· + event s y) '' R) = (· + y) '' nearAt ε (t - s) R := by
  ext x
  constructor
  · rintro ⟨r, hr, e, he, hx⟩
    obtain ⟨r', x', rfl⟩ := exists_event e
    simp only [event_add_event] at hx
    have h0 := congrFun hx 0
    have h1 : x' + y = x := by
      ext j
      simpa [event_succ] using congrFun hx j.succ
    simp only [event_zero] at h0
    refine ⟨x', ⟨r', ?_, he⟩, h1⟩
    rwa [show r' - (t - s) = r - t by linarith]
  · rintro ⟨x', ⟨r, hr, he⟩, rfl⟩
    refine ⟨r + s, ?_, _, he, event_add_event _ _ _ _⟩
    rwa [show r + s - t = r - (t - s) by ring]

theorem isCellEntropyUpTo_steadyPairs {ε : ℝ} (hε : 0 < ε) (Γ : ℝ) :
    IsCellEntropyUpTo (steadyPairs ε) ε (ENNReal.ofReal (36 * ε ^ 3)) Γ where
  subadditive A B _ := steadyPairs_union_le ε A B
  bending X τ v hv hτ hedge := steadyPairs_congr (sameObservers_bend hv hτ hedge)
  cell_le i η _ a A hA := by
    refine (steadyPairs_le (p := (∅, (· + a) '' (boostAlong i η '' A)))
      ⟨by simp, fun e w _ => by simp [pieces]⟩).trans ?_
    have h1 : ⨆ t, volume (nearAt ε t ((· + a) '' (boostAlong i η '' A))) ≤
        ENNReal.ofReal (6 * ε ^ 3) := by
      refine iSup_le fun t => ?_
      have h2 := volume_near_cell_le hε i η (a + event (-t) 0) hA
      have h3 : near ε ((· + (a + event (-t) 0)) '' (boostAlong i η '' A)) =
          nearAt ε t ((· + a) '' (boostAlong i η '' A)) := by
        have h4 : (· + (a + event (-t) 0)) '' (boostAlong i η '' A) =
            (· + event (-t) 0) '' ((· + a) '' (boostAlong i η '' A)) := by
          simp only [image_image, add_assoc]
        have h5 (Q : Set (Fin 4 → ℝ)) : near ε Q = nearAt ε 0 Q := by simp [near, nearAt]
        rw [h4, h5, nearAt_shift]
        simp
      rwa [h3] at h2
    rw [steadyCost, Finset.sum_empty, zero_add]
    refine (mul_le_mul_right h1 6).trans_eq ?_
    rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring

theorem sameObservers_shift (a : Fin 4 → ℝ) {A B : Set (Fin 4 → ℝ)} (h : SameObservers A B) :
    SameObservers ((· + a) '' A) ((· + a) '' B) := by
  have hm (A : Set (Fin 4 → ℝ)) (e w : Fin 4 → ℝ) :
      Meets ((· + a) '' A) e w ↔ Meets A (e - a) w := by
    refine exists_congr fun s => ⟨?_, fun h => ⟨_, h, by simp only []; abel⟩⟩
    rintro ⟨x, hx, h⟩
    rwa [show e - a + s • w = x by rw [eq_sub_of_add_eq h]; abel]
  intro e w hw
  rw [hm, hm]
  exact h _ w hw

theorem steadyPairs_shift_le (ε : ℝ) (a : Fin 4 → ℝ) (A : Set (Fin 4 → ℝ)) :
    steadyPairs ε ((· + a) '' A) ≤ steadyPairs ε A := by
  classical
  obtain ⟨s, y, rfl⟩ := exists_event a
  refine le_iInf₂ fun p hp => ?_
  let g : ℝ × Set Space → ℝ × Set Space := fun q => (q.1 + s, (· + y) '' q.2)
  have h1 : pieces (p.1.image g) = (· + event s y) '' pieces p.1 := by
    rw [pieces, Finset.set_biUnion_finset_image, pieces, image_iUnion₂]
    refine iUnion₂_congr fun q _ => ?_
    simp only [g, slice, image_image, event_add_event]
  have h2 : IsSplit ((· + event s y) '' A) (p.1.image g, (· + event s y) '' p.2) := by
    refine ⟨fun q hq => ?_, ?_⟩
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
      exact shift_mem_blocks y (hp.1 r hr)
    · simp only [h1, ← image_union]
      exact sameObservers_shift _ hp.2
  refine (steadyPairs_le h2).trans ?_
  simp only [steadyCost]
  refine add_le_add ?_ (mul_le_mul_right (iSup_le fun t => ?_) 6)
  · refine (Finset.sum_image_le_of_nonneg fun _ _ => zero_le).trans
      (Finset.sum_le_sum fun q hq => ?_)
    rw [(neighbourPairs_isBlockEntropy ε).shift y q.2 (hp.1 q hq)]
  · rw [nearAt_shift, image_add_right, measure_preimage_add_right]
    exact le_iSup (fun t => volume (nearAt ε t p.2)) (t - s)

theorem steadyPairs_shift (ε : ℝ) (a : Fin 4 → ℝ) (A : Set (Fin 4 → ℝ)) :
    steadyPairs ε ((· + a) '' A) = steadyPairs ε A := by
  refine le_antisymm (steadyPairs_shift_le ε a A) ?_
  have h := steadyPairs_shift_le ε (-a) ((· + a) '' A)
  rwa [image_image, show (fun x => x + a + -a) = id from funext fun x => by simp, image_id] at h

section

variable {ε : ℝ} {X : Set Space} {F : Finset (ℝ × Set Space)} {R : Set (Fin 4 → ℝ)}

theorem event_mem_pieces {t : ℝ} {x : Space} :
    event t x ∈ pieces F ↔ ∃ q ∈ F, t = q.1 ∧ x ∈ q.2 := by
  simp only [pieces, mem_iUnion, exists_prop]
  refine exists_congr fun q => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨y, hy, h⟩
    have h0 := congrFun h 0
    have h1 : y = x := by
      ext j
      simpa [event_succ] using congrFun h j.succ
    exact ⟨h0.symm, h1 ▸ hy⟩
  · rintro ⟨rfl, hx⟩
    exact ⟨x, hx, rfl⟩

theorem piece_subset (h : SameObservers (slice 0 X) (pieces F ∪ R)) {q : ℝ × Set Space}
    (hq : q ∈ F) : q.2 ⊆ X := fun y hy => by
  obtain ⟨s, hs⟩ := (h (event q.1 y) (event 1 0) (timelike_event (by simp))).mpr
    ⟨0, Or.inl (by simpa using event_mem_pieces.mpr ⟨q, hq, rfl, hy⟩)⟩
  rw [event_add_smul, event_mem_slice_zero] at hs
  simpa using hs.2

theorem mem_nearAt (h : SameObservers (slice 0 X) (pieces F ∪ R)) {x x' : Space} (hx : x ∈ X)
    (hxF : ∀ q ∈ F, x ∉ q.2) (hx' : x' ∉ X) (hd : ‖x - x'‖ ≤ ε) : x ∈ nearAt ε 0 R := by
  obtain ⟨s, hs⟩ := (h (event 0 x) (event 1 0) (timelike_event (by simp))).mp
    ⟨0, by simpa using event_mem_slice_zero.mpr ⟨rfl, hx⟩⟩
  rw [event_add_smul] at hs
  simp only [zero_add, mul_one, smul_zero, add_zero] at hs
  have hR : event s x ∈ R := hs.resolve_left fun h1 => by
    obtain ⟨q, hq, -, h2⟩ := event_mem_pieces.mp h1
    exact hxF q hq h2
  refine ⟨s, ?_, hR⟩
  rw [sub_zero]
  by_contra! hlt
  obtain ⟨r, hr⟩ := (h (event s x) (event s (x - x')) (timelike_event (hd.trans_lt hlt))).mpr
    ⟨0, Or.inr (by simpa using hR)⟩
  rw [event_add_smul, event_mem_slice_zero] at hr
  have hs0 : s ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at hlt
    exact absurd ((norm_nonneg _).trans hd) (not_le.mpr hlt)
  have hr1 : r = -1 := by
    have h1 : s * (r + 1) = 0 := by linarith [hr.1]
    linarith [(mul_eq_zero.mp h1).resolve_left hs0]
  refine hx' ?_
  have h2 := hr.2
  rwa [hr1, neg_one_smul, neg_sub, add_sub_cancel] at h2

theorem cutPairs_le_pieces (h : SameObservers (slice 0 X) (pieces F ∪ R)) (hX : X ∈ blocks)
    (hF : ∀ q ∈ F, q.2 ∈ blocks) {a : Space} (ha : ‖a‖ ≤ ε) :
    ENNReal.ofReal (cutPairs a X) ≤
      ∑ q ∈ F, ENNReal.ofReal (cutPairs a q.2) + 2 * volume (nearAt ε 0 R) := by
  rw [ofReal_cutPairs hX, Finset.sum_congr rfl fun q hq => ofReal_cutPairs (hF q hq)]
  have hsub : symmDiff X ((· + a) '' X) ⊆ (⋃ q ∈ F, symmDiff q.2 ((· + a) '' q.2)) ∪
      (nearAt ε 0 R ∪ (· + a) '' nearAt ε 0 R) := by
    rintro z (⟨hz, hz'⟩ | ⟨⟨w, hw, rfl⟩, hz⟩)
    · have h1 : z - a ∉ X := fun h1 => hz' ⟨z - a, h1, sub_add_cancel z a⟩
      by_cases hzF : ∃ q ∈ F, z ∈ q.2
      · obtain ⟨q, hq, hzq⟩ := hzF
        refine Or.inl (mem_iUnion₂.mpr ⟨q, hq, Or.inl ⟨hzq, ?_⟩⟩)
        rintro ⟨w, hw, rfl⟩
        exact h1 (by simpa using piece_subset h hq hw)
      · push Not at hzF
        exact Or.inr (Or.inl (mem_nearAt h hz hzF h1 (by simpa using ha)))
    · by_cases hwF : ∃ q ∈ F, w ∈ q.2
      · obtain ⟨q, hq, hwq⟩ := hwF
        exact Or.inl (mem_iUnion₂.mpr
          ⟨q, hq, Or.inr ⟨⟨w, hwq, rfl⟩, fun h1 => hz (piece_subset h hq h1)⟩⟩)
      · push Not at hwF
        exact Or.inr (Or.inr ⟨w, mem_nearAt h hw hwF hz (by simpa using ha), rfl⟩)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine add_le_add (measure_biUnion_finset_le _ _) ((measure_union_le _ _).trans_eq ?_)
  rw [image_add_right, measure_preimage_add_right, two_mul]

theorem neighbourPairs_le_pieces (hε : 0 < ε) (h : SameObservers (slice 0 X) (pieces F ∪ R))
    (hX : X ∈ blocks) (hF : ∀ q ∈ F, q.2 ∈ blocks) : ENNReal.ofReal (neighbourPairs ε X) ≤
      ∑ q ∈ F, ENNReal.ofReal (neighbourPairs ε q.2) + 6 * volume (nearAt ε 0 R) := by
  have h0 (Z : Set Space) (i : Fin 3) : 0 ≤ cutPairs (EuclideanSpace.single i ε) Z :=
    measureReal_nonneg
  have h2 (Z : Set Space) : ENNReal.ofReal (neighbourPairs ε Z) =
      ∑ i : Fin 3, ENNReal.ofReal (cutPairs (EuclideanSpace.single i ε) Z) := by
    rw [neighbourPairs, ENNReal.ofReal_sum_of_nonneg fun i _ => h0 Z i]
  simp only [h2]
  have h1 (i : Fin 3) := cutPairs_le_pieces (ε := ε) h hX hF (a := EuclideanSpace.single i ε)
    (by simp [abs_of_pos hε])
  refine (Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  norm_num

theorem atRest_steadyPairs (hε : 0 < ε) (hX : X ∈ blocks) :
    atRest (steadyPairs ε) X = neighbourPairs ε X := by
  have h0 := (neighbourPairs_isBlockEntropy ε).nonneg X hX
  have h1 : steadyPairs ε (slice 0 X) = ENNReal.ofReal (neighbourPairs ε X) := by
    refine le_antisymm ?_ (le_iInf₂ fun p hp => ?_)
    · refine (steadyPairs_le (p := ({(0, X)}, ∅)) ⟨by simpa using hX, fun e w _ => ?_⟩).trans_eq ?_
      · simp only [pieces, Finset.mem_singleton, iUnion_iUnion_eq_left, union_empty]
        rfl
      · simp [steadyCost, nearAt]
    · refine (neighbourPairs_le_pieces hε hp.2 hX hp.1).trans ?_
      rw [steadyCost]
      gcongr
      exact le_iSup (fun t => volume (nearAt ε t p.2)) 0
  rw [atRest, h1, ENNReal.toReal_ofReal h0]

end

theorem surfaceRules_steadyPairs {ε : ℝ} (hε : 0 < ε) :
    SurfaceRules (steadyPairs ε) ε (ENNReal.ofReal (36 * ε ^ 3)) 0 ε := by
  have h {X : Set Space} (hX : X ∈ blocks) := atRest_steadyPairs hε hX
  have hb (L : Fin 3 → ℝ) : box L ∈ blocks := cuboid_mem_blocks 0 L
  have hE := neighbourPairs_isBlockEntropy ε
  refine ⟨isCellEntropyUpTo_steadyPairs hε, ⟨fun X hX => ?_, fun X hX Y hY => ?_,
    fun X hX Y hY hXY => ?_, fun a X hX => ?_⟩, fun L i u v u' v' hL h1 h2 h3 => ?_,
    tendsto_const_nhds, fun L τ => ?_, fun L hL => ?_⟩
  · rw [h hX]
    exact hE.nonneg X hX
  · rw [h hX, h hY, h (union_mem_blocks hX hY), h (inter_mem_blocks hX hY)]
    exact hE.strongSubadditive X hX Y hY
  · rw [h hX, h hY, h (union_mem_blocks hX hY)]
    exact hE.triangle X hX Y hY hXY
  · rw [h hX, h (shift_mem_blocks a hX)]
    exact hE.shift a X hX
  · have hs := slab_mem_blocks L i
    have h4 := neighbourPairs_shareFadesAcross hε L i u v u' v' hL h1 h2 h3
    rw [shared, slab_union] at h4 ⊢
    rwa [h (hs u v), h (hs u' v'), h (union_mem_blocks (hs u v) (hs u' v'))]
  · rw [h (hb _), h (hb _)]
    exact neighbourPairs_sameInAllDirections hε L τ
  · refine (Asymptotics.isLittleO_zero _ _).congr' ?_ .rfl
    filter_upwards [eventually_le_smul hL ε] with t ht
    rw [h (hb _)]
    exact (sub_eq_zero.mpr (neighbourPairs_box hε ht)).symm

assert_no_sorry surfaceRules_steadyPairs
assert_pure_kernel steadyPairs_shift
assert_pure_kernel surfaceRules_steadyPairs

end PhysProof.Gravity.SteadyEntropyExample
