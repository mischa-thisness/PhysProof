import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.Order.SuccPred.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Three Regions in a Tree — If the largest region of radius r + s plus twice the largest of r - s is below three times the smallest of r, and 2s ≤ r, a tree is an endless line with twigs shorter than s. Square grids pass. -/

namespace PhysProof.Pregeometry.ThreeRegions

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

noncomputable def regionSize (G : SimpleGraph V) (x : V) (r : ℕ) : ℕ :=
  {y | G.dist y x ≤ r}.ncard

def ThreeRegionRule (G : SimpleGraph V) (r s : ℕ) : Prop :=
  ∃ t, t + s = r ∧
    ∀ x y z, regionSize G x (r + s) + 2 * regionSize G y t < 3 * regionSize G z r

def ThreeBranches (G : SimpleGraph V) (m : V) (s : ℕ) : Prop :=
  ∃ a b c, G.dist m a = s ∧ G.dist m b = s ∧ G.dist m c = s ∧
    G.dist a b = 2 * s ∧ G.dist a c = 2 * s ∧ G.dist b c = 2 * s

def IsEndlessLine (G : SimpleGraph V) (γ : ℤ → V) : Prop :=
  ∀ i j, G.dist (γ i) (γ j) = (i - j).natAbs

theorem ncard_add_ncard_add_ncard_le {A B C K M : Set V} (hM : M.Finite) (hK : K.Finite)
    (hA : A ⊆ M) (hB : B ⊆ M) (hC : C ⊆ M)
    (hAB : A ∩ B ⊆ K) (hAC : A ∩ C ⊆ K) (hBC : B ∩ C ⊆ K) :
    A.ncard + B.ncard + C.ncard ≤ M.ncard + 2 * K.ncard := by
  have h₁ := Set.ncard_union_add_ncard_inter A B (hM.subset hA) (hM.subset hB)
  have h₂ := Set.ncard_union_add_ncard_inter (A ∪ B) C
    (hM.subset (Set.union_subset hA hB)) (hM.subset hC)
  have h₃ : (A ∩ B).ncard ≤ K.ncard := Set.ncard_le_ncard hAB hK
  have h₄ : ((A ∪ B) ∩ C).ncard ≤ K.ncard := by
    refine Set.ncard_le_ncard ?_ hK
    rw [Set.union_inter_distrib_right]
    exact Set.union_subset hAC hBC
  have h₅ : (A ∪ B ∪ C).ncard ≤ M.ncard :=
    Set.ncard_le_ncard (Set.union_subset (Set.union_subset hA hB) hC) hM
  omega

theorem regionSize_add_le_of_separates (hG : G.Connected)
    (hfin : ∀ x r, {y | G.dist y x ≤ r}.Finite) {m a b c : V} {r s e : ℕ} (hs : s ≤ r)
    (ha : G.dist m a = s) (hb : G.dist m b = s) (hc : G.dist m c = s)
    (hab : ∀ x, G.dist x m + s ≤ G.dist x a + e ∨ G.dist x m + s ≤ G.dist x b + e)
    (hac : ∀ x, G.dist x m + s ≤ G.dist x a + e ∨ G.dist x m + s ≤ G.dist x c + e)
    (hbc : ∀ x, G.dist x m + s ≤ G.dist x b + e ∨ G.dist x m + s ≤ G.dist x c + e) :
    regionSize G a r + regionSize G b r + regionSize G c r ≤
      regionSize G m (r + s) + 2 * regionSize G m (r - s + e) := by
  have sub : ∀ {z}, G.dist m z = s → {y | G.dist y z ≤ r} ⊆ {y | G.dist y m ≤ r + s} := by
    intro z hz y hy
    have h := hG.dist_triangle (u := y) (v := z) (w := m)
    rw [G.dist_comm (u := z) (v := m), hz] at h
    simp only [Set.mem_ofPred_eq] at hy ⊢
    omega
  have inter : ∀ {z w}, (∀ x, G.dist x m + s ≤ G.dist x z + e ∨ G.dist x m + s ≤ G.dist x w + e) →
      {y | G.dist y z ≤ r} ∩ {y | G.dist y w ≤ r} ⊆ {y | G.dist y m ≤ r - s + e} := by
    rintro z w h y ⟨h₁, h₂⟩
    simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
    rcases h y with h | h <;> omega
  exact ncard_add_ncard_add_ncard_le (hfin _ _) (hfin _ _) (sub ha) (sub hb) (sub hc)
    (inter hab) (inter hac) (inter hbc)

theorem dist_add_dist_of_mem_support (hG : G.Connected) {x a m : V} {p : G.Walk x a}
    (hp : p.length = G.dist x a) (hm : m ∈ p.support) :
    G.dist x m + G.dist m a = G.dist x a := by
  classical
  have h := congrArg Walk.length (p.take_spec hm)
  rw [Walk.length_append] at h
  have h₁ := dist_le (p.takeUntil m hm)
  have h₂ := dist_le (p.dropUntil m hm)
  have h₃ := hG.dist_triangle (u := x) (v := m) (w := a)
  omega

theorem dist_add_dist_or_of_isTree (hG : G.IsTree) {m a b : V}
    (hab : G.dist a m + G.dist m b = G.dist a b) (x : V) :
    G.dist x m + G.dist m a = G.dist x a ∨ G.dist x m + G.dist m b = G.dist x b := by
  classical
  have hc := hG.connected
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x a
  obtain ⟨q, hq⟩ := hc.exists_walk_length_eq_dist x b
  obtain ⟨u, hu⟩ := hc.exists_walk_length_eq_dist a m
  obtain ⟨v, hv⟩ := hc.exists_walk_length_eq_dist m b
  have huv : (u.append v).IsPath :=
    Walk.isPath_of_length_eq_dist _ (by rw [Walk.length_append, hu, hv, hab])
  have heq : (⟨u.append v, huv⟩ : G.Path a b) = (p.reverse.append q).toPath :=
    (hG.isAcyclic.subsingleton_path _ _).elim _ _
  have hm : m ∈ (u.append v).support := by
    rw [Walk.mem_support_append_iff]; exact Or.inl u.end_mem_support
  have hm' : m ∈ ((p.reverse.append q).toPath : G.Walk a b).support := by
    rw [← heq]; exact hm
  have hm'' := Walk.support_toPath_subset_support _ hm'
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hm''
  exact hm''.imp (dist_add_dist_of_mem_support hc hp) (dist_add_dist_of_mem_support hc hq)

theorem exists_dist_eq_of_le_dist (hG : G.Connected) {x a : V} {n : ℕ} (hn : n ≤ G.dist x a) :
    ∃ c, G.dist x c = n ∧ G.dist c a = G.dist x a - n := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x a
  have h₁ := dist_le (p.take n)
  have h₂ := dist_le (p.drop n)
  rw [Walk.take_length] at h₁
  rw [Walk.drop_length] at h₂
  have h₃ := dist_add_dist_of_mem_support hG hp (p.getVert_mem_support n)
  exact ⟨p.getVert n, by omega, by omega⟩

theorem pos_of_threeRegionRule (hG : G.Connected) {r s : ℕ} (h : ThreeRegionRule G r s) :
    0 < s := by
  obtain ⟨x⟩ := hG.nonempty
  obtain ⟨t, rfl, h⟩ := h
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have h₁ := h x x x
    rw [Nat.add_zero] at h₁
    omega
  · exact hs

theorem finite_region_of_threeRegionRule (hG : G.Connected) {r s : ℕ}
    (h : ThreeRegionRule G r s) (x : V) (n : ℕ) : {y | G.dist y x ≤ n}.Finite := by
  have hs := pos_of_threeRegionRule hG h
  obtain ⟨t, rfl, h⟩ := h
  have hfin : ∀ z, {y | G.dist y z ≤ t + s}.Finite := fun z ↦ by
    refine Set.finite_of_ncard_ne_zero ?_
    have h₁ := h z z z
    simp only [regionSize] at h₁
    omega
  induction n with
  | zero => exact (hfin x).subset fun y (hy : G.dist y x ≤ 0) ↦ show G.dist y x ≤ t + s by omega
  | succ n ih =>
    refine (ih.biUnion fun z _ ↦ hfin z).subset fun y (hy : G.dist y x ≤ n + 1) ↦ ?_
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    obtain ⟨c, h₁, h₂⟩ := exists_dist_eq_of_le_dist hG (x := y) (a := x) (n := min 1 (G.dist y x))
      (Nat.min_le_right _ _)
    exact ⟨c, by omega, by omega⟩

theorem not_threeBranches_of_isTree_of_threeRegionRule (hG : G.IsTree) {r s : ℕ}
    (h : ThreeRegionRule G r s) (m : V) : ¬ ThreeBranches G m s := by
  have hfin := finite_region_of_threeRegionRule hG.connected h
  rintro ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
  obtain ⟨t, rfl, h⟩ := h
  have key : ∀ {z w}, G.dist m z = s → G.dist m w = s → G.dist z w = 2 * s →
      ∀ x, G.dist x m + s ≤ G.dist x z + 0 ∨ G.dist x m + s ≤ G.dist x w + 0 := by
    intro z w hz hw hzw x
    have h := dist_add_dist_or_of_isTree hG (m := m) (a := z) (b := w)
      (by rw [G.dist_comm (u := z) (v := m)]; omega) x
    omega
  have h₁ := regionSize_add_le_of_separates (e := 0) hG.connected hfin (Nat.le_add_left s t)
    ha hb hc (key ha hb hab) (key ha hc hac) (key hb hc hbc)
  rw [Nat.add_zero, Nat.add_sub_cancel] at h₁
  have h₂ := h m m a
  have h₃ := h m m b
  have h₄ := h m m c
  omega

theorem regionSize_lt_of_threeRegionRule (hG : G.Connected) {r s t : ℕ}
    (h : ThreeRegionRule G r s) (ht : t + s = r) (x y : V) :
    regionSize G y t < regionSize G x r := by
  have hfin := finite_region_of_threeRegionRule hG h
  obtain ⟨t', ht', h⟩ := h
  obtain rfl : t = t' := by omega
  have h₁ : regionSize G y t ≤ regionSize G y (r + s) :=
    Set.ncard_le_ncard (fun z (hz : G.dist z y ≤ t) ↦ show G.dist z y ≤ r + s by omega) (hfin _ _)
  have h₂ := h y y x
  omega

theorem exists_dist_lt_of_threeRegionRule (hG : G.IsTree) {r s : ℕ} (hs : 2 * s ≤ r)
    (h : ThreeRegionRule G r s) {m x : V} (hx : s ≤ G.dist m x) :
    ∃ y, G.dist m x < G.dist m y ∧ G.dist x y < G.dist m x + G.dist m y := by
  have hfin := finite_region_of_threeRegionRule hG.connected h
  by_contra hend
  push Not at hend
  rw [G.dist_comm] at hx
  obtain ⟨c, hxc, hcm⟩ := exists_dist_eq_of_le_dist hG.connected hx
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (show s ≤ r by omega)
  refine absurd (regionSize_lt_of_threeRegionRule hG.connected h rfl x c) (not_lt.2 ?_)
  refine Set.ncard_le_ncard (fun y (hy : G.dist y x ≤ t + s) ↦ show G.dist y c ≤ t from ?_)
    (hfin _ _)
  have h₁ := hend y
  have h₂ := dist_add_dist_or_of_isTree hG (m := c) (a := x) (b := m) (by omega) y
  have h₃ := hG.connected.dist_triangle (u := y) (v := m) (w := c)
  rw [G.dist_comm (u := c) (v := x)] at h₂
  rw [G.dist_comm (u := m) (v := c)] at h₃
  rw [G.dist_comm (u := x) (v := y), G.dist_comm (u := m) (v := y),
    G.dist_comm (u := m) (v := x)] at h₁
  omega

theorem dist_ray (hG : G.IsTree) {p : ℕ → V} (hadj : ∀ k, G.Adj (p k) (p (k + 1)))
    (hne : ∀ k, p (k + 2) ≠ p k) {x : V} (hx : G.dist x (p 1) = G.dist x (p 0) + 1) (n : ℕ) :
    G.dist x (p n) = G.dist x (p 0) + n := by
  have step : ∀ k, G.dist x (p (k + 1)) = G.dist x (p k) + 1 := by
    intro k
    induction k with
    | zero => exact hx
    | succ k ih =>
      have h₁ := dist_eq_one_iff_adj.2 (hadj k)
      have h₂ := dist_eq_one_iff_adj.2 (hadj (k + 1))
      have h₃ := hG.dist_eq_dist_add_one_of_adj (p k) (hadj (k + 1))
      have h₄ : 0 < G.dist (p k) (p (k + 1 + 1)) := hG.connected.pos_dist_of_ne (hne k).symm
      have h₅ := dist_add_dist_or_of_isTree hG (m := p (k + 1)) (a := p k) (b := p (k + 1 + 1))
        (by omega) x
      rw [G.dist_comm (u := p (k + 1)) (v := p k)] at h₅
      omega
  induction n with
  | zero => rfl
  | succ n ih => rw [step n, ih, Nat.add_assoc]

def IsDeepLink (G : SimpleGraph V) (s : ℕ) (u v : V) : Prop :=
  G.Adj u v ∧ ∃ y, G.dist u y = G.dist v y + 1 ∧ s ≤ G.dist u y

theorem IsDeepLink.exists_next (hG : G.IsTree) {r s : ℕ} (hs : 2 * s ≤ r)
    (h : ThreeRegionRule G r s) {u v : V} (huv : IsDeepLink G s u v) :
    ∃ w, IsDeepLink G s v w ∧ w ≠ u := by
  obtain ⟨hadj, y, hy, hsy⟩ := huv
  obtain ⟨z, hz, hyz⟩ := exists_dist_lt_of_threeRegionRule hG hs h hsy
  have hpos := pos_of_threeRegionRule hG.connected h
  have hvz : G.dist u z = G.dist v z + 1 := by
    have h₁ := hG.dist_eq_dist_add_one_of_adj z hadj
    rw [G.dist_comm (u := z) (v := u), G.dist_comm (u := z) (v := v)] at h₁
    refine h₁.resolve_right fun h₂ ↦ ?_
    have h₃ := dist_eq_one_iff_adj.2 hadj.symm
    have h₄ := dist_add_dist_or_of_isTree hG (m := u) (a := v) (b := z) (by omega) y
    rw [G.dist_comm (u := u) (v := v), G.dist_comm (u := y) (v := u),
      G.dist_comm (u := y) (v := v)] at h₄
    omega
  obtain ⟨w, hvw, hwz⟩ :=
    exists_dist_eq_of_le_dist hG.connected (x := v) (a := z) (n := 1) (by omega)
  refine ⟨w, ⟨dist_eq_one_iff_adj.1 hvw, z, by omega, by omega⟩, ?_⟩
  rintro rfl
  omega

theorem IsDeepLink.exists_ray (hG : G.IsTree) {r s : ℕ} (hs : 2 * s ≤ r)
    (h : ThreeRegionRule G r s) {u v : V} (huv : IsDeepLink G s u v) :
    ∃ p : ℕ → V, p 0 = u ∧ p 1 = v ∧ (∀ k, G.Adj (p k) (p (k + 1))) ∧ ∀ k, p (k + 2) ≠ p k := by
  choose next hnext hne using fun e : {e : V × V // IsDeepLink G s e.1 e.2} ↦
    IsDeepLink.exists_next hG hs h e.property
  let f : {e : V × V // IsDeepLink G s e.1 e.2} → {e : V × V // IsDeepLink G s e.1 e.2} :=
    fun e ↦ ⟨(e.val.2, next e), hnext e⟩
  let e₀ : {e : V × V // IsDeepLink G s e.1 e.2} := ⟨(u, v), huv⟩
  have hf : ∀ k, (f^[k + 1] e₀).val.1 = (f^[k] e₀).val.2 := fun k ↦ by
    rw [Function.iterate_succ_apply']
  refine ⟨fun k ↦ (f^[k] e₀).val.1, rfl, rfl, fun k ↦ ?_, fun k ↦ ?_⟩
  · simp only [hf]
    exact (f^[k] e₀).property.left
  · simp only [hf]
    rw [Function.iterate_succ_apply']
    exact hne _

theorem exists_isEndlessLine_of_threeRegionRule (hG : G.IsTree) {r s : ℕ} (hs : 2 * s ≤ r)
    (h : ThreeRegionRule G r s) : ∃ γ : ℤ → V, IsEndlessLine G γ := by
  have hfin := finite_region_of_threeRegionRule hG.connected h
  have hpos := pos_of_threeRegionRule hG.connected h
  have ray : ∀ {p : ℕ → V}, (∀ k, G.Adj (p k) (p (k + 1))) → (∀ k, p (k + 2) ≠ p k) →
      ∀ i n, G.dist (p i) (p (i + n)) = n := by
    intro p hadj hne i n
    have h₁ := dist_ray hG (p := fun k ↦ p (i + k)) (fun k ↦ hadj (i + k)) (fun k ↦ hne (i + k))
      (x := p i) (by simpa using dist_eq_one_iff_adj.2 (hadj i)) n
    simpa using h₁
  obtain ⟨m₀⟩ := hG.connected.nonempty
  obtain ⟨y, hy⟩ : ∃ y, s ≤ G.dist m₀ y := by
    by_contra hall
    push Not at hall
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (show s ≤ r by omega)
    refine absurd (regionSize_lt_of_threeRegionRule hG.connected h rfl m₀ m₀) (not_lt.2 ?_)
    refine Set.ncard_le_ncard (fun z _ ↦ show G.dist z m₀ ≤ t from ?_) (hfin _ _)
    have := hall z
    rw [G.dist_comm] at this
    omega
  obtain ⟨w, hw, hwy⟩ :=
    exists_dist_eq_of_le_dist hG.connected (x := m₀) (a := y) (n := 1) (by omega)
  have hdeep : IsDeepLink G s m₀ w := ⟨dist_eq_one_iff_adj.1 hw, y, by omega, hy⟩
  obtain ⟨p, hp₀, hp₁, hp, hp'⟩ := hdeep.exists_ray hG hs h
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hright : IsDeepLink G (t + 1) (p (t + 1)) (p (t + 2)) :=
    ⟨hp _, p (t + 1 + (t + 1)), by
      rw [ray hp hp', show t + 1 + (t + 1) = t + 2 + t by omega, ray hp hp'], (ray hp hp' _ _).ge⟩
  have hback : ∀ n, G.dist (p n) (p 0) = n := fun n ↦ by
    simpa [G.dist_comm] using ray hp hp' 0 n
  have hleft : IsDeepLink G (t + 1) (p (t + 1)) (p t) :=
    ⟨(hp t).symm, p 0, by rw [hback, hback], (hback _).ge⟩
  obtain ⟨a, ha₀, ha₁, ha, ha'⟩ := hright.exists_ray hG hs h
  obtain ⟨b, hb₀, hb₁, hb, hb'⟩ := hleft.exists_ray hG hs h
  have hab : G.dist (a 1) (b 1) = G.dist (a 1) (b 0) + 1 := by
    have h₁ := hG.dist_eq_dist_add_one_of_adj (a 1) (hb 0)
    have h₂ := hG.connected.pos_dist_of_ne (hp' t)
    have h₃ := dist_eq_one_iff_adj.2 (ha 0).symm
    rw [ha₁, hb₁, hb₀] at *
    rw [ha₀] at h₃
    omega
  have hopp : ∀ i j, G.dist (a i) (b j) = i + j := by
    intro i j
    have h₁ : G.dist (b j) (a 1) = G.dist (b j) (a 0) + 1 := by
      have h₂ := dist_ray hG hb hb' hab j
      have h₃ := ray hb hb' 0 j
      have h₄ : G.dist (a 1) (a 0) = 1 := dist_eq_one_iff_adj.2 (ha 0).symm
      rw [Nat.zero_add, hb₀] at h₃
      rw [ha₀] at h₄ ⊢
      rw [hb₀] at h₂
      rw [G.dist_comm (u := b j) (v := a 1), G.dist_comm (u := b j) (v := p (t + 1))]
      omega
    have h₅ := dist_ray hG ha ha' h₁ i
    have h₆ := ray hb hb' 0 j
    rw [Nat.zero_add, hb₀, G.dist_comm] at h₆
    rw [ha₀, h₆] at h₅
    rw [G.dist_comm, h₅, Nat.add_comm]
  refine ⟨fun i ↦ if 0 ≤ i then a i.toNat else b (-i).toNat, ?_⟩
  have same : ∀ {q : ℕ → V}, (∀ k, G.Adj (q k) (q (k + 1))) → (∀ k, q (k + 2) ≠ q k) →
      ∀ i j, G.dist (q i) (q j) = ((i : ℤ) - j).natAbs := by
    intro q hq hq' i j
    rcases le_total i j with hij | hij
    · have := ray hq hq' i (j - i)
      rw [Nat.add_sub_cancel' hij] at this
      omega
    · have := ray hq hq' j (i - j)
      rw [Nat.add_sub_cancel' hij, G.dist_comm] at this
      omega
  intro i j
  by_cases hi : 0 ≤ i <;> by_cases hj : 0 ≤ j <;> simp only [hi, hj, ite_true, ite_false]
  · rw [same ha ha']; omega
  · rw [hopp]; omega
  · rw [G.dist_comm, hopp]; omega
  · rw [same hb hb']; omega

theorem dist_endlessLine_of_nearest (hG : G.IsTree) {γ : ℤ → V} (hγ : IsEndlessLine G γ) {x : V}
    {i : ℤ} (hi : ∀ j, G.dist x (γ i) ≤ G.dist x (γ j)) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (n : ℕ) :
    G.dist x (γ (i + ε * n)) = G.dist x (γ i) + n := by
  have hadj : ∀ k : ℕ, G.Adj (γ (i + ε * k)) (γ (i + ε * (k + 1 : ℕ))) := by
    intro k
    rw [← dist_eq_one_iff_adj, hγ]
    rcases hε with rfl | rfl <;> push_cast <;> omega
  have hne : ∀ k : ℕ, γ (i + ε * (k + 2 : ℕ)) ≠ γ (i + ε * k) := by
    intro k hk
    have h := hγ (i + ε * (k + 2 : ℕ)) (i + ε * k)
    rw [hk, dist_self] at h
    rcases hε with rfl | rfl <;> push_cast at h <;> omega
  have hzero : γ (i + ε * (0 : ℕ)) = γ i := by simp
  have h := dist_ray hG (p := fun k : ℕ ↦ γ (i + ε * k)) hadj hne (x := x) (by
    have h₁ := hG.dist_eq_dist_add_one_of_adj x (hadj 0)
    have h₂ := hi (i + ε * (0 + 1 : ℕ))
    rw [hzero] at h₁ ⊢
    exact h₁.resolve_left (by omega)) n
  simpa only [hzero] using h

theorem exists_endlessLine_forall_dist_lt_of_threeRegionRule (hG : G.IsTree) {r s : ℕ}
    (hs : 2 * s ≤ r) (h : ThreeRegionRule G r s) :
    ∃ γ : ℤ → V, IsEndlessLine G γ ∧ ∀ x, ∃ i, G.dist x (γ i) < s := by
  obtain ⟨γ, hγ⟩ := exists_isEndlessLine_of_threeRegionRule hG hs h
  refine ⟨γ, hγ, fun x ↦ ?_⟩
  by_contra hfar
  push Not at hfar
  obtain ⟨i, hi⟩ : ∃ i, ∀ j, G.dist x (γ i) ≤ G.dist x (γ j) :=
    ⟨_, fun j ↦ Function.argmin_le (fun i ↦ G.dist x (γ i)) j⟩
  have hup := dist_endlessLine_of_nearest hG hγ hi (ε := 1) (Or.inl rfl) s
  have hdown := dist_endlessLine_of_nearest hG hγ hi (ε := -1) (Or.inr rfl) s
  obtain ⟨c, hc, hcx⟩ := exists_dist_eq_of_le_dist hG.connected (x := γ i) (a := x) (n := s)
    (by rw [G.dist_comm]; exact hfar i)
  have far : ∀ j, G.dist x (γ j) = G.dist x (γ i) + s → G.dist (γ i) (γ j) = s →
      G.dist (γ j) c = 2 * s := by
    intro j hj hij
    have t₁ := hG.connected.dist_triangle (u := x) (v := c) (w := γ j)
    have t₂ := hG.connected.dist_triangle (u := γ j) (v := γ i) (w := c)
    have t₃ := hfar i
    rw [G.dist_comm (u := x) (v := c), G.dist_comm (u := c) (v := γ j)] at t₁
    rw [G.dist_comm (u := γ j) (v := γ i)] at t₂
    rw [G.dist_comm (u := x) (v := γ i)] at hj t₃
    omega
  have hi₁ : G.dist (γ i) (γ (i + 1 * s)) = s := by rw [hγ]; omega
  have hi₂ : G.dist (γ i) (γ (i + -1 * s)) = s := by rw [hγ]; omega
  exact not_threeBranches_of_isTree_of_threeRegionRule hG h (γ i)
    ⟨γ (i + 1 * s), γ (i + -1 * s), c, hi₁, hi₂, hc, by rw [hγ]; omega,
      far _ hup hi₁, far _ hdown hi₂⟩

theorem not_threeRegionRule_of_isTree_of_finite [Finite V] (hG : G.IsTree) {r s : ℕ}
    (hs : 2 * s ≤ r) : ¬ ThreeRegionRule G r s := by
  intro h
  obtain ⟨γ, hγ⟩ := exists_isEndlessLine_of_threeRegionRule hG hs h
  refine not_injective_infinite_finite γ fun i j hij ↦ ?_
  have := hγ i j
  rw [hij, dist_self] at this
  omega

theorem dist_boxProd {W : Type*} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    (x y : V × W) : (G □ H).dist x y = G.dist x.1 y.1 + H.dist x.2 y.2 := by
  have h := edist_boxProd (G := G) (H := H) x y
  rw [← (hG.boxProd hH x y).coe_dist_eq_edist, ← (hG x.1 y.1).coe_dist_eq_edist,
    ← (hH x.2 y.2).coe_dist_eq_edist] at h
  exact_mod_cast h

theorem not_threeBranches_of_boxProd_of_threeRegionRule {W : Type*} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.Connected) {r s : ℕ} (h : ThreeRegionRule (G □ H) r s) (m : V) :
    ¬ ThreeBranches G m s := by
  have hfin := finite_region_of_threeRegionRule (hG.connected.boxProd hH) h
  rintro ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
  obtain ⟨t, rfl, h⟩ := h
  obtain ⟨k⟩ := hH.nonempty
  have key : ∀ {z w}, G.dist m z = s → G.dist m w = s → G.dist z w = 2 * s →
      ∀ x, (G □ H).dist x (m, k) + s ≤ (G □ H).dist x (z, k) + 0 ∨
        (G □ H).dist x (m, k) + s ≤ (G □ H).dist x (w, k) + 0 := by
    intro z w hz hw hzw x
    have h := dist_add_dist_or_of_isTree hG (m := m) (a := z) (b := w)
      (by rw [G.dist_comm (u := z) (v := m)]; omega) x.1
    simp only [dist_boxProd hG.connected hH]
    omega
  have arm : ∀ {z}, G.dist m z = s → (G □ H).dist (m, k) (z, k) = s := by
    intro z hz
    rw [dist_boxProd hG.connected hH, hz, dist_self, Nat.add_zero]
  have h₁ := regionSize_add_le_of_separates (e := 0) (hG.connected.boxProd hH) hfin
    (Nat.le_add_left s t) (arm ha) (arm hb) (arm hc) (key ha hb hab) (key ha hc hac) (key hb hc hbc)
  rw [Nat.add_zero, Nat.add_sub_cancel] at h₁
  have h₂ := h (m, k) (m, k) (a, k)
  have h₃ := h (m, k) (m, k) (b, k)
  have h₄ := h (m, k) (m, k) (c, k)
  omega

theorem isTree_int : (hasse ℤ).IsTree :=
  ⟨⟨preconnected_hasse_of_succOrder ℤ⟩, isAcyclic_hasse_of_linearOrder ℤ⟩

theorem dist_int (i j : ℤ) : (hasse ℤ).dist i j = (i - j).natAbs := by
  have hadj : ∀ i : ℤ, (hasse ℤ).Adj i (i + 1) :=
    fun i ↦ hasse_adj.2 (Or.inl (Order.covBy_add_one i))
  have key : ∀ (i : ℤ) (n : ℕ), (hasse ℤ).dist i (i + n) = n := by
    intro i n
    have h := dist_ray isTree_int (p := fun k : ℕ ↦ i + k)
      (fun k ↦ by simpa [add_assoc] using hadj (i + k)) (fun k ↦ by simp) (x := i)
      (by simp) n
    simpa using h
  rcases le_total i j with hij | hij
  · have := key i (j - i).toNat
    rw [show i + ((j - i).toNat : ℤ) = j by omega] at this
    omega
  · have := key j (i - j).toNat
    rw [show j + ((i - j).toNat : ℤ) = i by omega, dist_comm] at this
    omega

theorem regionSize_int (i : ℤ) (r : ℕ) : regionSize (hasse ℤ) i r = 2 * r + 1 := by
  have h : {y | (hasse ℤ).dist y i ≤ r} = Set.Icc (i - r) (i + r) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, dist_int]
    omega
  rw [regionSize, h, ← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
  omega

theorem line_threeRegionRule {r s : ℕ} (hs : 0 < s) (hr : s ≤ r) :
    ThreeRegionRule (hasse ℤ) r s := by
  refine ⟨r - s, by omega, fun x y z ↦ ?_⟩
  rw [regionSize_int, regionSize_int, regionSize_int]
  omega

theorem path_threeRegionRule {r s : ℕ} (hs : s ≤ r) (hr : r < 2 * s) :
    ThreeRegionRule (pathGraph (r + 1)) r s := by
  have hc := connected_pathGraph_add_one r
  have hall : ∀ x y, (pathGraph (r + 1)).dist y x ≤ r := by
    intro x y
    obtain ⟨p, hp, hlen⟩ := hc.exists_path_of_dist y x
    have h := hp.length_lt
    rw [Fintype.card_fin] at h
    omega
  have hcard : ∀ x n, regionSize (pathGraph (r + 1)) x n ≤ r + 1 := by
    intro x n
    have h := Set.ncard_le_ncard (Set.subset_univ {y | (pathGraph (r + 1)).dist y x ≤ n})
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  have hfull : ∀ x, regionSize (pathGraph (r + 1)) x r = r + 1 := by
    intro x
    have h : {y | (pathGraph (r + 1)).dist y x ≤ r} = Set.univ :=
      Set.eq_univ_of_forall fun y ↦ hall x y
    rw [regionSize, h, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  let f : pathGraph (r + 1) →g hasse ℤ :=
    ⟨fun i ↦ (i : ℤ), fun {a b} h ↦ by
      rw [pathGraph_adj] at h
      rw [← dist_eq_one_iff_adj, dist_int]
      omega⟩
  have hsmall : ∀ x n, regionSize (pathGraph (r + 1)) x n ≤ 2 * n + 1 := by
    intro x n
    rw [← regionSize_int (f x) n]
    refine Set.ncard_le_ncard_of_injOn f (fun y hy ↦ ?_) (fun a _ b _ hab ↦ ?_) ?_
    · obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist y x
      have h := dist_le (p.map f)
      rw [Walk.length_map, hp] at h
      exact h.trans hy
    · exact Fin.ext (Nat.cast_injective (R := ℤ) hab)
    · refine Set.finite_of_ncard_ne_zero ?_
      have h := regionSize_int (f x) n
      rw [regionSize] at h
      omega
  refine ⟨r - s, by omega, fun x y z ↦ ?_⟩
  have h₁ := hcard x (r + s)
  have h₂ := hsmall y (r - s)
  rw [hfull z]
  omega

theorem exists_path_threeRegionRule_iff {r s : ℕ} :
    (∃ n, ThreeRegionRule (pathGraph (n + 1)) r s) ↔ s ≤ r ∧ r < 2 * s := by
  refine ⟨fun ⟨n, h⟩ ↦ ⟨?_, ?_⟩, fun h ↦ ⟨r, path_threeRegionRule h.1 h.2⟩⟩
  · obtain ⟨t, ht, -⟩ := h
    omega
  · by_contra hr
    exact not_threeRegionRule_of_isTree_of_finite
      ⟨connected_pathGraph_add_one n, isAcyclic_hasse_of_linearOrder _⟩ (not_lt.1 hr) h

theorem regionSize_squareGrid (x : ℤ × ℤ) (r : ℕ) :
    regionSize (hasse ℤ □ hasse ℤ) x r = (r + 1) ^ 2 + r ^ 2 := by
  classical
  let even : ℕ × ℕ → ℤ × ℤ := fun q ↦ (x.1 + q.1 - q.2, x.2 + q.1 + q.2 - r)
  let odd : ℕ × ℕ → ℤ × ℤ := fun q ↦ (x.1 + q.1 - q.2, x.2 + q.1 + q.2 + 1 - r)
  have heven : Function.Injective even := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [even, Prod.mk.injEq] at h ⊢
    omega
  have hodd : Function.Injective odd := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [odd, Prod.mk.injEq] at h ⊢
    omega
  have hdisj : Disjoint ((Finset.range (r + 1) ×ˢ Finset.range (r + 1)).image even)
      ((Finset.range r ×ˢ Finset.range r).image odd) := by
    rw [Finset.disjoint_left]
    rintro _ h₁ h₂
    obtain ⟨⟨a, b⟩, -, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨⟨c, d⟩, -, h⟩ := Finset.mem_image.1 h₂
    simp only [even, odd, Prod.mk.injEq] at h
    omega
  have hset : {y | (hasse ℤ □ hasse ℤ).dist y x ≤ r} =
      ↑((Finset.range (r + 1) ×ˢ Finset.range (r + 1)).image even ∪
        (Finset.range r ×ˢ Finset.range r).image odd) := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, dist_boxProd isTree_int.connected isTree_int.connected, dist_int,
      Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Prod.exists, even, odd, Prod.mk.injEq]
    constructor
    · intro h
      rcases Int.emod_two_eq_zero_or_one (a - x.1 + (b - x.2) + r) with h₁ | h₁
      · exact Or.inl ⟨((a - x.1 + (b - x.2) + r) / 2).toNat, ((b - x.2 - (a - x.1) + r) / 2).toNat,
          by omega⟩
      · exact Or.inr ⟨((a - x.1 + (b - x.2) + r) / 2).toNat, ((b - x.2 - (a - x.1) + r) / 2).toNat,
          by omega⟩
    · rintro (⟨c, d, h⟩ | ⟨c, d, h⟩) <;> omega
  rw [regionSize, hset, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ heven, Finset.card_image_of_injective _ hodd,
    Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range]
  ring

theorem squareGrid_threeRegionRule {r s : ℕ} (hs : 0 < s) (hr : 2 * s ≤ r) :
    ThreeRegionRule (hasse ℤ □ hasse ℤ) r s := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
  refine ⟨s + t, by omega, fun x y z ↦ ?_⟩
  rw [regionSize_squareGrid, regionSize_squareGrid, regionSize_squareGrid]
  nlinarith [mul_pos hs hs, Nat.zero_le (s * t)]

end PhysProof.Pregeometry.ThreeRegions
