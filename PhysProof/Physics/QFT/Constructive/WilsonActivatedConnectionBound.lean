import PhysProof.Physics.QFT.Constructive.WilsonActivatedConnectivity
import PhysProof.Physics.QFT.Constructive.WilsonActivatedTwoCopy
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Connection probabilities under the actual two-copy union law — The actual union law satisfies prescribed-set bounds for distinct plaquettes. -/

noncomputable section
namespace PhysProof.WilsonActivatedConnectionBound

open MeasureTheory WilsonConfiguration WilsonGibbs ActivatedPlaquette
open LatticeRectangle WilsonPlaquetteGraph WilsonPlaquettePaths WilsonActivatedConnectivity
open scoped BigOperators ENNReal

variable {N d L : ℕ} [NeZero L]

abbrev degreeBound (d : ℕ) : ℕ := 4 * (2 * (d - 1) - 1)

def pathTuples {p r : TorusPlaq d L} (w : (plaqGraph d L).Walk p r) :=
  w.support.toFinset.image plaqTuple

def simplePaths (n : ℕ) (p r : TorusPlaq d L) :=
  ((plaqGraph d L).finsetWalkLength n p r).filter (fun w => w.IsPath)

def activePathEvent (p : TorusPlaq d L) (n : ℕ) : Set (Activation (torusPlaquettes d L)) :=
  {C | ∃ r, ∃ w ∈ simplePaths n p r, pathTuples w ⊆ C.val}

def SeparatedAt (S T : Finset (Edge d L)) (m : ℕ) : Prop :=
  ∀ p ∈ touching S, ∀ r ∈ touching T, (m : ℕ∞) ≤ (plaqGraph d L).edist p r

private theorem pathTuples_subset {p r : TorusPlaq d L} (w : (plaqGraph d L).Walk p r) :
    pathTuples w ⊆ torusPlaquettes d L := by
  intro t ht
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ht
  exact (mem_torusPlaquettes (plaqTuple s)).mpr ⟨s, rfl⟩

omit [NeZero L] in
private theorem pathTuples_card {p r : TorusPlaq d L} (w : (plaqGraph d L).Walk p r)
    (hw : w.IsPath) : (pathTuples w).card = w.length + 1 :=
  torus_path_tuple_card w hw

theorem unionJoint_activePathEvent_le {β : ℝ} (hβ : 0 ≤ β)
    (H : Set (ConfigSpace N (Edge d L) × ConfigSpace N (Edge d L))) (hH : MeasurableSet H)
    (p : TorusPlaq d L) (n : ℕ) :
    unionJoint (torusPlaquettes d L) β (H ×ˢ activePathEvent p n) ≤
      ENNReal.ofReal (pathWeight (plaqGraph d L) p (activationBound (2 * β)) n) *
        unionJoint (torusPlaquettes d L) β (H ×ˢ Set.univ) := by
  classical
  let κ := unionJoint (N := N) (torusPlaquettes d L) β
  let q := activationBound (2 * β)
  let b := κ (H ×ˢ Set.univ)
  have hq : 0 ≤ q := activationBound_nonneg (by linarith)
  have hcover : H ×ˢ activePathEvent p n ⊆
      ⋃ r, ⋃ w ∈ simplePaths n p r, H ×ˢ {C | pathTuples w ⊆ C.val} := by
    rintro z ⟨hzH, r, w, hw, hzC⟩
    exact Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr
      ⟨w, Set.mem_iUnion.mpr ⟨hw, hzH, hzC⟩⟩⟩
  calc
    κ (H ×ˢ activePathEvent p n)
        ≤ ∑ r, ∑ w ∈ simplePaths n p r, κ (H ×ˢ {C | pathTuples w ⊆ C.val}) := by
      apply (measure_mono hcover).trans
      apply (measure_iUnion_fintype_le κ _).trans
      exact Finset.sum_le_sum fun r _ => measure_biUnion_finset_le (simplePaths n p r) _
    _ ≤ ∑ r, ∑ _w ∈ simplePaths n p r, ENNReal.ofReal q ^ (n + 1) * b := by
      apply Finset.sum_le_sum
      intro r _
      apply Finset.sum_le_sum
      intro w hw
      obtain ⟨hwn, hpath⟩ := Finset.mem_filter.mp hw
      have hlen := SimpleGraph.mem_finsetWalkLength_iff.mp hwn
      simpa only [pathTuples_card w hpath, hlen] using
        unionJoint_prescribed_links (torusPlaquettes d L) (pathTuples w)
          (pathTuples_subset w) hβ H hH
    _ = ENNReal.ofReal (pathWeight (plaqGraph d L) p q n) * b := by
      rw [pathWeight, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_pow hq, ENNReal.ofReal_natCast]
      simp [pathCount, simplePaths, Finset.sum_mul, mul_assoc]

theorem connected_subset_path_tail {S T : Finset (Edge d L)} (hST : Disjoint S T)
    (m : ℕ) (hsep : SeparatedAt S T m) :
    {C : Activation (torusPlaquettes d L) | Connected C S T} ⊆
      ⋃ p ∈ touching S, ⋃ k : ℕ, activePathEvent p (m + k) := by
  classical
  intro C hC
  obtain ⟨p, hp, r, hr, w, hw, hactive, _⟩ := connected_disjoint_has_prescribed_path hST hC
  have hlen : m ≤ w.length := ENat.coe_le_coe.mp ((hsep p hp r hr).trans w.edist_le)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hlen
  refine Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr
    ⟨hp, Set.mem_iUnion.mpr ⟨k, r, w, ?_, hactive⟩⟩⟩
  exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_finsetWalkLength_iff.mpr hk, hw⟩

theorem unionJoint_connected_le {β : ℝ} (hβ : 0 ≤ β)
    (hsmall : (degreeBound d : ℝ) * activationBound (2 * β) < 1)
    (H : Set (ConfigSpace N (Edge d L) × ConfigSpace N (Edge d L))) (hH : MeasurableSet H)
    (S T : Finset (Edge d L)) (hST : Disjoint S T) (m : ℕ) (hsep : SeparatedAt S T m) :
    unionJoint (torusPlaquettes d L) β (H ×ˢ {C | Connected C S T}) ≤
      ENNReal.ofReal ((touching S).card * activationBound (2 * β) *
        ((degreeBound d : ℝ) * activationBound (2 * β)) ^ m /
          (1 - (degreeBound d : ℝ) * activationBound (2 * β))) *
        unionJoint (torusPlaquettes d L) β (H ×ˢ Set.univ) := by
  classical
  let κ := unionJoint (N := N) (torusPlaquettes d L) β
  let q := activationBound (2 * β)
  let b := κ (H ×ˢ Set.univ)
  let tail := q * ((degreeBound d : ℝ) * q) ^ m / (1 - (degreeBound d : ℝ) * q)
  have hq : 0 ≤ q := activationBound_nonneg (by linarith)
  have hdegree : ∀ p : TorusPlaq d L, (plaqGraph d L).degree p ≤ degreeBound d := degree_le
  have hroot (p : TorusPlaq d L) :
      κ (H ×ˢ ⋃ k : ℕ, activePathEvent p (m + k)) ≤ ENNReal.ofReal tail * b := by
    have hs := summable_pathWeight_tail (plaqGraph d L) (degreeBound d) hdegree p hq hsmall m
    have hn (k : ℕ) : 0 ≤ pathWeight (plaqGraph d L) p q (m + k) :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq _)
    calc
      κ (H ×ˢ ⋃ k : ℕ, activePathEvent p (m + k))
          ≤ ∑' k : ℕ, κ (H ×ˢ activePathEvent p (m + k)) := by
        rw [Set.prod_iUnion]
        exact measure_iUnion_le _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (pathWeight (plaqGraph d L) p q (m + k)) * b :=
        ENNReal.tsum_le_tsum fun k => unionJoint_activePathEvent_le hβ H hH p (m + k)
      _ = ENNReal.ofReal (∑' k : ℕ, pathWeight (plaqGraph d L) p q (m + k)) * b := by
        rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hn hs]
      _ ≤ ENNReal.ofReal tail * b :=
        mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (pathWeight_tail_le (plaqGraph d L) (degreeBound d) hdegree p hq hsmall m)) b
  calc
    κ (H ×ˢ {C | Connected C S T})
        ≤ κ (H ×ˢ ⋃ p ∈ touching S, ⋃ k : ℕ, activePathEvent p (m + k)) :=
      measure_mono (Set.prod_mono_right (connected_subset_path_tail hST m hsep))
    _ ≤ ∑ p ∈ touching S, κ (H ×ˢ ⋃ k : ℕ, activePathEvent p (m + k)) := by
      rw [Set.prod_iUnion₂]
      exact measure_biUnion_finset_le (touching S) _
    _ ≤ ∑ _p ∈ touching S, ENNReal.ofReal tail * b := Finset.sum_le_sum fun p _ => hroot p
    _ = (ENNReal.ofReal ((touching S).card : ℝ) * ENNReal.ofReal tail) * b := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ = ENNReal.ofReal ((touching S).card * q * ((degreeBound d : ℝ) * q) ^ m /
        (1 - (degreeBound d : ℝ) * q)) * b := by
      rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      congr 1
      dsimp [tail]
      ring

theorem unionJoint_connection_probability_le {β : ℝ} (hβ : 0 ≤ β)
    (hsmall : (degreeBound d : ℝ) * activationBound (2 * β) < 1)
    (S T : Finset (Edge d L)) (hST : Disjoint S T) (m : ℕ) (hsep : SeparatedAt S T m) :
    unionJoint (N := N) (torusPlaquettes d L) β (Set.univ ×ˢ {C | Connected C S T}) ≤
      ENNReal.ofReal ((touching S).card * activationBound (2 * β) *
        ((degreeBound d : ℝ) * activationBound (2 * β)) ^ m /
          (1 - (degreeBound d : ℝ) * activationBound (2 * β))) := by
  letI := unionJoint_isProbability (N := N) (torusPlaquettes d L) hβ
  simpa only [Set.univ_prod_univ, measure_univ, mul_one] using
    unionJoint_connected_le (N := N) hβ hsmall Set.univ MeasurableSet.univ S T hST m hsep

theorem unionJoint_connected_le_support_card {β : ℝ} (hβ : 0 ≤ β)
    (hsmall : (degreeBound d : ℝ) * activationBound (2 * β) < 1)
    (H : Set (ConfigSpace N (Edge d L) × ConfigSpace N (Edge d L))) (hH : MeasurableSet H)
    (S T : Finset (Edge d L)) (hST : Disjoint S T) (m : ℕ) (hsep : SeparatedAt S T m) :
    unionJoint (torusPlaquettes d L) β (H ×ˢ {C | Connected C S T}) ≤
      ENNReal.ofReal ((S.card * (2 * (d - 1)) : ℕ) * activationBound (2 * β) *
        ((degreeBound d : ℝ) * activationBound (2 * β)) ^ m /
          (1 - (degreeBound d : ℝ) * activationBound (2 * β))) *
        unionJoint (torusPlaquettes d L) β (H ×ˢ Set.univ) := by
  have hq : 0 ≤ activationBound (2 * β) := activationBound_nonneg (by linarith)
  have hcard : ((touching S).card : ℝ) ≤ (S.card * (2 * (d - 1)) : ℕ) := by
    exact_mod_cast card_touching_le S
  apply (unionJoint_connected_le hβ hsmall H hH S T hST m hsep).trans
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hq)
      (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hq) _)) (sub_nonneg.mpr hsmall.le)

theorem unionJoint_four_connected_le {β : ℝ} (hβ : 0 ≤ β) (hβsmall : β < 1 / 80)
    (H : Set (ConfigSpace N (Edge 4 L) × ConfigSpace N (Edge 4 L))) (hH : MeasurableSet H)
    (S T : Finset (Edge 4 L)) (hST : Disjoint S T) (m : ℕ) (hsep : SeparatedAt S T m) :
    unionJoint (torusPlaquettes 4 L) β (H ×ˢ {C | Connected C S T}) ≤
      ENNReal.ofReal ((touching S).card * activationBound (2 * β) *
        (20 * activationBound (2 * β)) ^ m / (1 - 20 * activationBound (2 * β))) *
        unionJoint (torusPlaquettes 4 L) β (H ×ˢ Set.univ) := by
  have hsmall : (degreeBound 4 : ℝ) * activationBound (2 * β) < 1 := by
    simpa [degreeBound, activationBound_two_mul, doubledActivation] using
      doubled_degree_four_lt_one hβsmall
  simpa [degreeBound] using unionJoint_connected_le hβ hsmall H hH S T hST m hsep

theorem activePathEvent_zero (p : TorusPlaq d L) :
    activePathEvent p 0 = {C | Active C p} := by
  classical
  ext C
  constructor
  · rintro ⟨r, w, _, hw⟩
    exact hw (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr w.start_mem_support))
  · intro hp
    refine ⟨p, .nil, ?_, ?_⟩
    · simp [simplePaths, SimpleGraph.finsetWalkLength]
    · change plaqTuple p ∈ C.val at hp
      simpa [pathTuples] using hp

theorem unionJoint_stationary_le {β : ℝ} (hβ : 0 ≤ β)
    (H : Set (ConfigSpace N (Edge d L) × ConfigSpace N (Edge d L))) (hH : MeasurableSet H)
    (p : TorusPlaq d L) :
    unionJoint (torusPlaquettes d L) β (H ×ˢ {C | Active C p}) ≤
      ENNReal.ofReal (activationBound (2 * β)) *
        unionJoint (torusPlaquettes d L) β (H ×ˢ Set.univ) := by
  simpa [activePathEvent_zero] using unionJoint_activePathEvent_le hβ H hH p 0

theorem unionJoint_connected_empty (β : ℝ)
    (H : Set (ConfigSpace N (Edge d L) × ConfigSpace N (Edge d L)))
    (T : Finset (Edge d L)) :
    unionJoint (torusPlaquettes d L) β (H ×ˢ {C | Connected C ∅ T}) = 0 := by
  simp

theorem unionJoint_connected_of_zero_conditioning (β : ℝ)
    (H : Set (ConfigSpace N (Edge d L) × ConfigSpace N (Edge d L)))
    (S T : Finset (Edge d L))
    (hH : unionJoint (torusPlaquettes d L) β (H ×ˢ Set.univ) = 0) :
    unionJoint (torusPlaquettes d L) β (H ×ˢ {C | Connected C S T}) = 0 := by
  exact measure_mono_null (Set.prod_mono_right (Set.subset_univ _)) hH

theorem connected_event_empty_of_card_le (S T : Finset (Edge d L))
    (hST : Disjoint S T) (m : ℕ) (hsep : SeparatedAt S T m)
    (hm : Fintype.card (TorusPlaq d L) ≤ m) :
    {C : Activation (torusPlaquettes d L) | Connected C S T} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro C hC
  obtain ⟨p, hp, r, hr, w, hw, _, _⟩ := connected_disjoint_has_prescribed_path hST hC
  have hlen : m ≤ w.length := ENat.coe_le_coe.mp ((hsep p hp r hr).trans w.edist_le)
  have hlt := hw.length_lt
  omega

theorem unionJoint_connected_of_card_le (β : ℝ)
    (H : Set (ConfigSpace N (Edge d L) × ConfigSpace N (Edge d L)))
    (S T : Finset (Edge d L)) (hST : Disjoint S T) (m : ℕ)
    (hsep : SeparatedAt S T m) (hm : Fintype.card (TorusPlaq d L) ≤ m) :
    unionJoint (torusPlaquettes d L) β (H ×ˢ {C | Connected C S T}) = 0 := by
  rw [connected_event_empty_of_card_le S T hST m hsep hm]
  simp

theorem unionJoint_connected_overlap (β : ℝ)
    (H : Set (ConfigSpace N (Edge d L) × ConfigSpace N (Edge d L)))
    {S T : Finset (Edge d L)} (hST : (S ∩ T).Nonempty) :
    unionJoint (torusPlaquettes d L) β (H ×ˢ {C | Connected C S T}) =
      unionJoint (torusPlaquettes d L) β (H ×ˢ Set.univ) := by
  have hevent : {C : Activation (torusPlaquettes d L) | Connected C S T} = Set.univ :=
    Set.eq_univ_of_forall fun C => connected_of_overlap C hST
  rw [hevent]

theorem unionJoint_connected_zero
    (H : Set (ConfigSpace N (Edge d L) × ConfigSpace N (Edge d L))) (hH : MeasurableSet H)
    (S T : Finset (Edge d L)) (hST : Disjoint S T) :
    unionJoint (torusPlaquettes d L) 0 (H ×ˢ {C | Connected C S T}) = 0 := by
  have hsmall : (degreeBound d : ℝ) * activationBound (2 * (0 : ℝ)) < 1 := by
    simp [activationBound]
  have hsep : SeparatedAt S T 0 := fun _ _ _ _ => bot_le
  apply le_antisymm _ bot_le
  simpa [activationBound] using unionJoint_connected_le (le_refl 0) hsmall H hH S T hST 0 hsep

theorem connected_event_empty_of_disconnected (S T : Finset (Edge d L))
    (hST : Disjoint S T)
    (hdisc : ∀ p ∈ touching S, ∀ r ∈ touching T, (plaqGraph d L).edist p r = ⊤) :
    {C : Activation (torusPlaquettes d L) | Connected C S T} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro C hC
  obtain ⟨p, hp, r, hr, w, _, _, _⟩ := connected_disjoint_has_prescribed_path hST hC
  simpa [hdisc p hp r hr] using w.edist_le

theorem unionJoint_connected_disconnected (β : ℝ)
    (H : Set (ConfigSpace N (Edge d L) × ConfigSpace N (Edge d L)))
    (S T : Finset (Edge d L)) (hST : Disjoint S T)
    (hdisc : ∀ p ∈ touching S, ∀ r ∈ touching T, (plaqGraph d L).edist p r = ⊤) :
    unionJoint (torusPlaquettes d L) β (H ×ˢ {C | Connected C S T}) = 0 := by
  rw [connected_event_empty_of_disconnected S T hST hdisc]
  simp

example : (⊥ : SimpleGraph (Fin 2)).edist 0 1 = ⊤ :=
  SimpleGraph.edist_bot_of_ne (by decide)

example : unionJoint (N := 2) (torusPlaquettes 2 1) 0
    (Set.univ ×ˢ {C | Connected C {(![0, 0], 0)} {(![0, 0], 1)}}) = 0 :=
  unionJoint_connected_zero Set.univ MeasurableSet.univ _ _ (by decide)

example : unionJoint (N := 2) (torusPlaquettes 2 1) 0
    (Set.univ ×ˢ {C | Connected C {(![0, 0], 0)} {(![0, 0], 0)}}) = 1 := by
  rw [unionJoint_connected_overlap 0 Set.univ (by simp)]
  letI := unionJoint_isProbability (N := 2) (torusPlaquettes 2 1) (le_refl 0)
  simp

theorem su2_four_three_connection_le_three_tenths :
    unionJoint (N := 2) (torusPlaquettes 4 3) (1 / 160)
      (Set.univ ×ˢ {C | Connected C {((0 : Site 4 3), 0)} {((0 : Site 4 3), 1)}}) ≤
        ENNReal.ofReal (3 / 10) := by
  let q : ℝ := activationBound (2 * (1 / 160))
  have hq : q ≤ 1 / 40 := by
    dsimp [q]
    calc
      activationBound (2 * (1 / 160 : ℝ)) ≤ 2 * (2 * (1 / 160)) :=
        activationBound_le_two_mul _
      _ = 1 / 40 := by norm_num
  have hsmall : 20 * q < 1 := by linarith
  have hden : 0 < 1 - 20 * q := by linarith
  have hβ : (0 : ℝ) ≤ 1 / 160 := by norm_num
  have h := unionJoint_connected_le_support_card (N := 2) (d := 4) (L := 3) hβ
    (by simpa [degreeBound, q] using hsmall) Set.univ MeasurableSet.univ
    {((0 : Site 4 3), 0)} {((0 : Site 4 3), 1)} (by decide) 0
    (fun _ _ _ _ => bot_le)
  have hmass := (unionJoint_isProbability (N := 2) (torusPlaquettes 4 3) hβ).measure_univ
  rw [Set.univ_prod_univ, hmass, mul_one] at h
  have hb : unionJoint (N := 2) (torusPlaquettes 4 3) (1 / 160)
      (Set.univ ×ˢ {C | Connected C {((0 : Site 4 3), 0)} {((0 : Site 4 3), 1)}}) ≤
        ENNReal.ofReal (6 * q / (1 - 20 * q)) := by
    simpa [degreeBound, q] using h
  apply hb.trans (ENNReal.ofReal_le_ofReal ?_)
  apply (div_le_iff₀ hden).mpr
  linarith

theorem two_three_touching_disjoint :
    Disjoint (touching {((![0, 0] : Site 2 3), 0)})
      (touching {((![1, 0] : Site 2 3), 0)}) := by
  decide

theorem two_three_separated_one :
    SeparatedAt {((![0, 0] : Site 2 3), 0)} {((![1, 0] : Site 2 3), 0)} 1 := by
  intro p hp r hr
  have hpr : p ≠ r := by
    intro heq
    subst r
    exact Finset.disjoint_left.mp two_three_touching_disjoint hp hr
  exact Order.one_le_iff_pos.mpr ((plaqGraph 2 3).edist_pos_of_ne hpr)

theorem su2_two_three_separated_connection_le_one_over_180 :
    unionJoint (N := 2) (torusPlaquettes 2 3) (1 / 160)
      (Set.univ ×ˢ {C | Connected C {((![0, 0] : Site 2 3), 0)}
        {((![1, 0] : Site 2 3), 0)}}) ≤ ENNReal.ofReal (1 / 180) := by
  let q : ℝ := activationBound (2 * (1 / 160))
  have hq0 : 0 ≤ q := activationBound_nonneg (by norm_num)
  have hq : q ≤ 1 / 40 := by
    dsimp [q]
    calc
      activationBound (2 * (1 / 160 : ℝ)) ≤ 2 * (2 * (1 / 160)) :=
        activationBound_le_two_mul _
      _ = 1 / 40 := by norm_num
  have hsmall : 4 * q < 1 := by linarith
  have hden : 0 < 1 - 4 * q := by linarith
  have hβ : (0 : ℝ) ≤ 1 / 160 := by norm_num
  have h := unionJoint_connected_le_support_card (N := 2) (d := 2) (L := 3) hβ
    (by simpa [degreeBound, q] using hsmall) Set.univ MeasurableSet.univ
    {((![0, 0] : Site 2 3), 0)} {((![1, 0] : Site 2 3), 0)} (by decide) 1
    two_three_separated_one
  have hmass := (unionJoint_isProbability (N := 2) (torusPlaquettes 2 3) hβ).measure_univ
  rw [Set.univ_prod_univ, hmass, mul_one] at h
  have hb : unionJoint (N := 2) (torusPlaquettes 2 3) (1 / 160)
      (Set.univ ×ˢ {C | Connected C {((![0, 0] : Site 2 3), 0)}
        {((![1, 0] : Site 2 3), 0)}}) ≤
        ENNReal.ofReal (2 * q * (4 * q) / (1 - 4 * q)) := by
    simpa [degreeBound, q] using h
  apply hb.trans (ENNReal.ofReal_le_ofReal ?_)
  apply (div_le_iff₀ hden).mpr
  nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hq)]

assert_pure_kernel unionJoint_activePathEvent_le
assert_pure_kernel connected_subset_path_tail
assert_pure_kernel unionJoint_connected_le
assert_pure_kernel unionJoint_connection_probability_le
assert_pure_kernel unionJoint_connected_le_support_card
assert_pure_kernel unionJoint_four_connected_le
assert_pure_kernel activePathEvent_zero
assert_pure_kernel unionJoint_stationary_le
assert_pure_kernel unionJoint_connected_of_zero_conditioning
assert_pure_kernel connected_event_empty_of_card_le
assert_pure_kernel unionJoint_connected_of_card_le
assert_pure_kernel unionJoint_connected_overlap
assert_pure_kernel unionJoint_connected_zero
assert_pure_kernel connected_event_empty_of_disconnected
assert_pure_kernel unionJoint_connected_disconnected
assert_pure_kernel su2_four_three_connection_le_three_tenths
assert_pure_kernel two_three_touching_disjoint
assert_pure_kernel two_three_separated_one
assert_pure_kernel su2_two_three_separated_connection_le_one_over_180

end PhysProof.WilsonActivatedConnectionBound
