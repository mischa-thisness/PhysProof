import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Pregeometry.CausalSet
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Iterate
import Mathlib.Order.Minimal
import Mathlib.Order.WellFounded

/-! Causal Order from Bits — Countably many events with given, finite reading of each other: one consistent outcome for all free choices and a situation with all influences at work make their chains of influence a past-finite causal set. -/

namespace PhysProof.Pregeometry.CausalOrderFromBits

open Function Relation

universe u v w

variable {E : Type u} {X : E → Type v} {A : E → Type w}

def AtMostOneOutcome (ω : ∀ j, (∀ i, A i) → X j) : Prop :=
  ∀ f : ∀ i, X i → A i, ∀ a b : ∀ i, A i,
    (∀ i, a i = f i (ω i a)) → (∀ i, b i = f i (ω i b)) → a = b

def Consistent (ω : ∀ j, (∀ i, A i) → X j) : Prop :=
  ∀ f : ∀ i, X i → A i, ∃! a : ∀ i, A i, ∀ i, a i = f i (ω i a)

def ReadsFinitelyMany (ω : ∀ j, (∀ i, A i) → X j) : Prop :=
  ∀ j, ∃ P : Finset E, ∀ a b : ∀ i, A i, (∀ i ∈ P, a i = b i) → ω j a = ω j b

def ActiveAt [DecidableEq E] (ω : ∀ j, (∀ i, A i) → X j) (a : ∀ i, A i) (i j : E) : Prop :=
  ∃ x : A i, ω j (update a i x) ≠ ω j a

def Influences [DecidableEq E] (ω : ∀ j, (∀ i, A i) → X j) (i j : E) : Prop :=
  ∃ a : ∀ i, A i, ActiveAt ω a i j

def JointlyActive [DecidableEq E] (ω : ∀ j, (∀ i, A i) → X j) : Prop :=
  ∃ a : ∀ i, A i, ∀ i j, Influences ω i j → ActiveAt ω a i j

theorem Consistent.atMostOneOutcome {ω : ∀ j, (∀ i, A i) → X j} (h : Consistent ω) :
    AtMostOneOutcome ω :=
  fun f _ _ ha hb => (h f).unique ha hb

theorem atMostOneOutcome_iff (ω : ∀ j, (∀ i, A i) → X j) :
    AtMostOneOutcome ω ↔
      ∀ a b : ∀ i, A i, a ≠ b → ∃ i, a i ≠ b i ∧ ω i a = ω i b := by
  classical
  constructor
  · intro h a b hab
    by_contra hcon
    push Not at hcon
    refine hab (h (fun i x => if x = ω i a then a i else b i) a b ?_ ?_)
    · intro i
      simp
    · intro i
      by_cases hi : a i = b i
      · simp [hi]
      · simp [(hcon i hi).symm]
  · intro h f a b ha hb
    by_contra hab
    obtain ⟨i, hi, hω⟩ := h a b hab
    exact hi (by rw [ha i, hb i, hω])

variable [DecidableEq E]

theorem eq_of_finite_difference (ω : ∀ j, (∀ i, A i) → X j) (j : E) (T : Finset E)
    (a b : ∀ i, A i) (hoff : ∀ i, i ∉ T → a i = b i)
    (hon : ∀ i, Influences ω i j → a i = b i) : ω j a = ω j b := by
  induction T using Finset.induction_on generalizing a with
  | empty => exact congrArg (ω j) (funext fun i => hoff i (Finset.notMem_empty i))
  | insert k T _ ih =>
    have hstep : ω j (update a k (b k)) = ω j a := by
      by_contra hne
      have hk : a k = b k := hon k ⟨a, b k, hne⟩
      rw [← hk, update_eq_self] at hne
      exact hne rfl
    rw [← hstep]
    refine ih (update a k (b k)) ?_ ?_
    · intro i hi
      by_cases hik : i = k
      · subst hik
        simp
      · rw [update_of_ne hik]
        exact hoff i (by simp [hik, hi])
    · intro i hi
      by_cases hik : i = k
      · subst hik
        simp
      · rw [update_of_ne hik]
        exact hon i hi

theorem ReadsFinitelyMany.eq_of_influencers {ω : ∀ j, (∀ i, A i) → X j}
    (hfin : ReadsFinitelyMany ω) (j : E) (a b : ∀ i, A i)
    (hon : ∀ i, Influences ω i j → a i = b i) : ω j a = ω j b := by
  classical
  obtain ⟨P, hP⟩ := hfin j
  have h1 : ω j a = ω j (fun i => if i ∈ P then a i else b i) :=
    hP _ _ fun i hi => by simp [hi]
  rw [h1]
  refine eq_of_finite_difference ω j P _ b (fun i hi => by simp [hi]) fun i hi => ?_
  by_cases hiP : i ∈ P
  · simpa [hiP] using hon i hi
  · simp [hiP]

theorem ReadsFinitelyMany.finite_influencers {ω : ∀ j, (∀ i, A i) → X j}
    (hfin : ReadsFinitelyMany ω) (j : E) : {i | Influences ω i j}.Finite := by
  obtain ⟨P, hP⟩ := hfin j
  refine P.finite_toSet.subset fun i hi => ?_
  obtain ⟨a, x, hne⟩ := hi
  by_contra hiP
  exact hne (hP _ _ fun k hk => update_of_ne (fun h => hiP (by simpa [h] using hk)) _ _)

theorem not_atMostOneOutcome_of_single_influencers {ω : ∀ j, (∀ i, A i) → X j}
    (a : ∀ i, A i) (D : Set E) (hD : D.Nonempty) (c : E → E)
    (hc : ∀ i ∈ D, ActiveAt ω a i (c i))
    (hsingle : ∀ j ∈ D, ∃ i ∈ D, c i = j ∧ ∀ k ∈ D, Influences ω k j → k = i)
    (hread : ∀ j ∈ D, ∀ a b : ∀ i, A i, (∀ i, i ∉ D → a i = b i) →
      (∀ i, Influences ω i j → a i = b i) → ω j a = ω j b) :
    ¬ AtMostOneOutcome ω := by
  classical
  obtain ⟨d, hd⟩ := hD
  have hex : ∀ i, ∃ x : A i, i ∈ D → ω (c i) (update a i x) ≠ ω (c i) a := by
    intro i
    by_cases hi : i ∈ D
    · obtain ⟨x, hx⟩ := hc i hi
      exact ⟨x, fun _ => hx⟩
    · exact ⟨a i, fun h => absurd h hi⟩
  choose x hx using hex
  set b : ∀ i, A i := fun i => if i ∈ D then x i else a i with hb
  rw [atMostOneOutcome_iff]
  intro h
  have hab : a ≠ b := by
    intro hab
    refine hx d hd ?_
    have hxd : x d = a d := by
      have := congrFun hab d
      simpa [hb, hd] using this.symm
    rw [hxd, update_eq_self]
  obtain ⟨j, hj, hω⟩ := h a b hab
  have hjD : j ∈ D := by
    by_contra hjD
    exact hj (by simp [hb, hjD])
  obtain ⟨i, hi, rfl, huniq⟩ := hsingle j hjD
  refine hx i hi ?_
  rw [hω]
  refine hread (c i) hjD _ _ ?_ ?_
  · intro k hk
    have hki : k ≠ i := fun h => hk (h ▸ hi)
    simp [hb, hk, update_of_ne hki]
  · intro k hk
    by_cases hkD : k ∈ D
    · obtain rfl := huniq k hkD hk
      simp [hb, hkD]
    · have hki : k ≠ i := fun h => hkD (h ▸ hi)
      simp [hb, hkD, update_of_ne hki]

omit [DecidableEq E] in
theorem exists_finite_chain {R : E → E → Prop} {a b : E} (h : TransGen R a b) :
    ∃ T : Finset E, a ∈ T ∧ b ∈ T ∧ (∀ x ∈ T, x = a ∨ ∃ y ∈ T, R y x) ∧ ∃ y ∈ T, R y b := by
  classical
  induction h with
  | @single b hab =>
    refine ⟨{a, b}, by simp, by simp, ?_, a, by simp, hab⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Or.inl rfl
    · obtain rfl := Finset.mem_singleton.mp hx
      exact Or.inr ⟨a, by simp, hab⟩
  | @tail b c _ hbc ih =>
    obtain ⟨T, haT, hbT, hT, -⟩ := ih
    refine ⟨insert c T, by simp [haT], by simp, ?_, b, by simp [hbT], hbc⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Or.inr ⟨b, by simp [hbT], hbc⟩
    · rcases hT x hx with h | ⟨y, hy, hyx⟩
      · exact Or.inl h
      · exact Or.inr ⟨y, by simp [hy], hyx⟩

theorem loop_has_inactive_influence {ω : ∀ j, (∀ i, A i) → X j} (h : AtMostOneOutcome ω)
    (a : ∀ i, A i) (T₀ : Finset E) (hne₀ : T₀.Nonempty)
    (hT₀ : ∀ x ∈ T₀, ∃ y ∈ T₀, Influences ω y x) :
    ∃ i ∈ T₀, ∃ j ∈ T₀, Influences ω i j ∧ ¬ ActiveAt ω a i j := by
  classical
  by_contra hact
  push Not at hact
  obtain ⟨T, hsub, hT⟩ := exists_minimal_le_of_wellFoundedLT
    (fun T : Finset E => T.Nonempty ∧ ∀ x ∈ T, ∃ y ∈ T, Influences ω y x) T₀ ⟨hne₀, hT₀⟩
  obtain ⟨⟨hne, hpar⟩, hmin⟩ := hT
  have hchild : ∀ i, ∃ j, i ∈ T → j ∈ T ∧ ∀ y ∈ T, Influences ω y j → y = i := by
    intro i
    by_cases hi : i ∈ T
    · by_cases hemp : (T.erase i).Nonempty
      · have hnot : ¬ ∀ x ∈ T.erase i, ∃ y ∈ T.erase i, Influences ω y x := by
          intro hall
          exact Finset.notMem_erase i T (hmin ⟨hemp, hall⟩ (Finset.erase_subset i T) hi)
        push Not at hnot
        obtain ⟨j, hj, hjn⟩ := hnot
        refine ⟨j, fun _ => ⟨Finset.mem_of_mem_erase hj, fun y hy hyj => ?_⟩⟩
        by_contra hyi
        exact hjn y (Finset.mem_erase.mpr ⟨hyi, hy⟩) hyj
      · refine ⟨i, fun _ => ⟨hi, fun y hy _ => ?_⟩⟩
        by_contra hyi
        exact hemp ⟨y, Finset.mem_erase.mpr ⟨hyi, hy⟩⟩
    · exact ⟨i, fun h => absurd h hi⟩
  choose c hc using hchild
  have hinj : Set.InjOn c T := by
    intro i hi k hk hik
    obtain ⟨y, hy, hyi⟩ := hpar (c i) (hc i hi).1
    rw [← (hc i hi).2 y hy hyi, ← (hc k hk).2 y hy (hik ▸ hyi)]
  have hsurj : Set.SurjOn c T T :=
    Finset.surjOn_of_injOn_of_card_le c (fun i hi => (hc i hi).1) hinj le_rfl
  refine not_atMostOneOutcome_of_single_influencers a (T : Set E) hne c ?_ ?_ ?_ h
  · intro i hi
    obtain ⟨y, hy, hyi⟩ := hpar (c i) (hc i hi).1
    exact hact i (hsub hi) (c i) (hsub (hc i hi).1) ((hc i hi).2 y hy hyi ▸ hyi)
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := hsurj hj
    exact ⟨i, hi, rfl, (hc i hi).2⟩
  · intro j _ b d hoff hon
    exact eq_of_finite_difference ω j T b d (fun i hi => hoff i (by simpa using hi)) hon

theorem no_causal_loop {ω : ∀ j, (∀ i, A i) → X j} (h : AtMostOneOutcome ω)
    (hact : JointlyActive ω) (e : E) : ¬ TransGen (Influences ω) e e := by
  intro he
  obtain ⟨a, ha⟩ := hact
  obtain ⟨T, heT, -, hT, y, hy, hye⟩ := exists_finite_chain he
  obtain ⟨i, -, j, -, hij, hnot⟩ := loop_has_inactive_influence h a T ⟨e, heT⟩
    fun x hx => (hT x hx).elim (fun hxe => ⟨y, hy, hxe ▸ hye⟩) id
  exact hnot (ha i j hij)

theorem wellFounded_influences {ω : ∀ j, (∀ i, A i) → X j} (h : AtMostOneOutcome ω)
    (hact : JointlyActive ω) (hfin : ReadsFinitelyMany ω) : WellFounded (Influences ω) := by
  classical
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨x, hx⟩ => ?_⟩
  have hdesc : ∀ m n, m < n → TransGen (Influences ω) (x n) (x m) := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact TransGen.single (hx m)
    | succ n _ ih => exact TransGen.head (hx n) ih
  have hback : ∀ m n, Influences ω (x m) (x n) → n < m := by
    intro m n hmn
    by_contra hle
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hle) with hlt | rfl
    · exact no_causal_loop h hact (x m) (TransGen.head hmn (hdesc m n hlt))
    · exact no_causal_loop h hact (x m) (TransGen.single hmn)
  have hxinj : Injective x := by
    intro m n hmn
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact no_causal_loop h hact (x m) (by simpa [← hmn] using hdesc m n hlt)
    · exact no_causal_loop h hact (x n) (by simpa [hmn] using hdesc n m hlt)
  have hfar : ∀ n, ∃ m, Influences ω (x m) (x n) ∧ ∀ k, Influences ω (x k) (x n) → k ≤ m := by
    intro n
    have hset : {m | Influences ω (x m) (x n)}.Finite :=
      (hfin.finite_influencers (x n)).preimage hxinj.injOn
    obtain ⟨m, hm, hmax⟩ := hset.exists_maximal ⟨n + 1, hx n⟩
    exact ⟨m, hm, fun k hk => (le_total k m).elim id fun hmk => hmax hk hmk⟩
  choose g hg hgmax using hfar
  let s : ℕ → ℕ := fun n => g^[n] 0
  have hs : ∀ n, s (n + 1) = g (s n) := fun n => iterate_succ_apply' g n 0
  have hsmono : StrictMono s :=
    strictMono_nat_of_lt_succ fun n => by rw [hs]; exact hback _ _ (hg (s n))
  have hyinj : Injective fun n => x (s n) := hxinj.comp hsmono.injective
  let c : E → E := fun e => if he : ∃ n, x (s (n + 1)) = e then x (s he.choose) else e
  have hcy : ∀ n, c (x (s (n + 1))) = x (s n) := by
    intro n
    have he : ∃ m, x (s (m + 1)) = x (s (n + 1)) := ⟨n, rfl⟩
    have hch : he.choose = n := by
      have := hyinj he.choose_spec
      omega
    simp only [c, dite_eq_left he, hch]
  obtain ⟨a₀, ha₀⟩ := hact
  refine not_atMostOneOutcome_of_single_influencers a₀
    (Set.range fun n => x (s (n + 1))) ⟨_, 0, rfl⟩ c ?_ ?_ ?_ h
  · rintro _ ⟨n, rfl⟩
    simp only [hcy]
    refine ha₀ _ _ ?_
    rw [hs]
    exact hg (s n)
  · rintro _ ⟨n, rfl⟩
    refine ⟨x (s (n + 1 + 1)), ⟨n + 1, rfl⟩, hcy (n + 1), ?_⟩
    rintro _ ⟨m, rfl⟩ hm
    have h1 : s (m + 1) ≤ s (n + 1 + 1) := by
      rw [hs (n + 1)]
      exact hgmax _ _ hm
    have h2 : s (n + 1) < s (m + 1) := hback _ _ hm
    have h3 := hsmono.le_iff_le.mp h1
    have h4 := hsmono.lt_iff_lt.mp h2
    have h5 : m = n + 1 := by omega
    simp only [h5]
  · intro j _ a b _ hon
    exact hfin.eq_of_influencers j a b hon

theorem finite_past {ω : ∀ j, (∀ i, A i) → X j} (h : AtMostOneOutcome ω)
    (hact : JointlyActive ω) (hfin : ReadsFinitelyMany ω) (e : E) :
    {i | TransGen (Influences ω) i e}.Finite := by
  induction e using (wellFounded_influences h hact hfin).induction with
  | _ e ih =>
    refine ((hfin.finite_influencers e).union
      ((hfin.finite_influencers e).biUnion fun p hp => ih p hp)).subset ?_
    intro i hi
    rcases TransGen.tail'_iff.mp hi with ⟨p, hip, hpe⟩
    rcases reflTransGen_iff_eq_or_transGen.mp hip with rfl | hip
    · exact Or.inl hpe
    · exact Or.inr (Set.mem_biUnion hpe hip)

theorem consistent_of_wellFounded [∀ i, Nonempty (A i)] {ω : ∀ j, (∀ i, A i) → X j}
    (hfin : ReadsFinitelyMany ω) (hwf : WellFounded (Influences ω)) : Consistent ω := by
  classical
  intro f
  let F : ∀ e, (∀ i, Influences ω i e → A i) → A e := fun e rec =>
    f e (ω e fun i => if hi : Influences ω i e then rec i hi else Classical.arbitrary (A i))
  refine ⟨hwf.fix F, fun e => ?_, fun b hb => funext fun e => ?_⟩
  · rw [hwf.fix_eq]
    refine congrArg (f e) (hfin.eq_of_influencers e _ _ fun i hi => ?_)
    simp [hi]
  · induction e using hwf.induction with
    | _ e ih =>
      rw [hb e, hwf.fix_eq]
      refine congrArg (f e) (hfin.eq_of_influencers e _ _ fun i hi => ?_)
      simp [hi, ih i hi]

theorem consistent_iff_pastFinite_order {ω : ∀ j, (∀ i, A i) → X j}
    (hact : JointlyActive ω) (hfin : ReadsFinitelyMany ω) :
    Consistent ω ↔
      (∀ e, ¬ TransGen (Influences ω) e e) ∧
        ∀ e, {i | TransGen (Influences ω) i e}.Finite := by
  refine ⟨fun h => ⟨no_causal_loop h.atMostOneOutcome hact,
    finite_past h.atMostOneOutcome hact hfin⟩, fun ⟨hirr, hpast⟩ => ?_⟩
  have : ∀ i, Nonempty (A i) := fun i => ⟨hact.choose i⟩
  refine consistent_of_wellFounded hfin ?_
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨x, hx⟩ => ?_⟩
  have hdesc : ∀ m n, m < n → TransGen (Influences ω) (x n) (x m) := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact TransGen.single (hx m)
    | succ n _ ih => exact TransGen.head (hx n) ih
  have hinj : Injective fun n => x (n + 1) := by
    intro m n hmn
    by_contra hne
    simp only at hmn
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact hirr (x (m + 1)) (by simpa [← hmn] using hdesc (m + 1) (n + 1) (by omega))
    · exact hirr (x (n + 1)) (by simpa [hmn] using hdesc (n + 1) (m + 1) (by omega))
  exact Set.infinite_of_injective_forall_mem hinj
    (fun n => hdesc 0 (n + 1) n.succ_pos) (hpast (x 0))

@[instance_reducible]
noncomputable def causalSetOfBits [Countable E] {ω : ∀ j, (∀ i, A i) → X j}
    (h : Consistent ω) (hact : JointlyActive ω) (hfin : ReadsFinitelyMany ω) : CausalSet E :=
  letI order : PartialOrder E :=
    { le := ReflTransGen (Influences ω)
      le_refl := fun _ => ReflTransGen.refl
      le_trans := fun _ _ _ => ReflTransGen.trans
      le_antisymm := fun a b hab hba => by
        rcases reflTransGen_iff_eq_or_transGen.mp hab with hba' | hab'
        · exact hba'.symm
        · exact absurd (hab'.trans_left hba) (no_causal_loop h.atMostOneOutcome hact a) }
  { toPartialOrder := order
    toLocallyFiniteOrder := LocallyFiniteOrder.ofFiniteIcc fun x y =>
      ((finite_past h.atMostOneOutcome hact hfin y).insert y).subset fun i hi => by
        rcases reflTransGen_iff_eq_or_transGen.mp hi.2 with hiy | hiy
        · exact Or.inl hiy.symm
        · exact Or.inr hiy }

theorem causalSetOfBits_lt_iff [Countable E] {ω : ∀ j, (∀ i, A i) → X j}
    (h : Consistent ω) (hact : JointlyActive ω) (hfin : ReadsFinitelyMany ω) (i j : E) :
    (causalSetOfBits h hact hfin).lt i j ↔ TransGen (Influences ω) i j := by
  let _ := causalSetOfBits h hact hfin
  change i < j ↔ _
  rw [lt_iff_le_and_ne]
  change ReflTransGen (Influences ω) i j ∧ i ≠ j ↔ _
  constructor
  · rintro ⟨hij, hne⟩
    exact (reflTransGen_iff_eq_or_transGen.mp hij).resolve_left fun h => hne h.symm
  · intro hij
    refine ⟨hij.to_reflTransGen, ?_⟩
    rintro rfl
    exact no_causal_loop h.atMostOneOutcome hact i hij

end PhysProof.Pregeometry.CausalOrderFromBits

assert_pure_kernel PhysProof.Pregeometry.CausalOrderFromBits.atMostOneOutcome_iff
assert_pure_kernel PhysProof.Pregeometry.CausalOrderFromBits.loop_has_inactive_influence
assert_pure_kernel PhysProof.Pregeometry.CausalOrderFromBits.no_causal_loop
assert_pure_kernel PhysProof.Pregeometry.CausalOrderFromBits.finite_past
assert_pure_kernel PhysProof.Pregeometry.CausalOrderFromBits.consistent_iff_pastFinite_order
assert_pure_kernel PhysProof.Pregeometry.CausalOrderFromBits.causalSetOfBits_lt_iff
