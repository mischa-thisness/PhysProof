import PhysProof.Foundations.Pregeometry.TwoLayerSuppression
import PhysProof.Foundations.Metatheory.StatementCoupling
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Two-Layer Oscillating Sum — Exact sum `∑ C(n,k)((1+z)^(n-k)-1)^k` and `≤ 3^n` bound vs `≥ 2^⌊n²/4⌋` count for `cos θ ≤ -1/2` (2D/4D BD). Labelled height-≤2 orders only (`÷n!` is not unlabelled); sum need not vanish. -/

noncomputable section
open Finset Filter Topology
open scoped BigOperators

namespace PhysProof.Pregeometry.TwoLayerOscillatingSum

open PhysProof.Pregeometry

open Classical in
def twoLayerOrders (n : ℕ) : Finset (PartialOrder (Fin n)) :=
  haveI : Finite (PartialOrder (Fin n)) := ThreeLayer.finite_partialOrder
  (Set.toFinite {P : PartialOrder (Fin n) | ¬ ThreeLayer.HasThreeChain P}).toFinset

open Classical in
def strictRelCount {n : ℕ} (P : PartialOrder (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => P.lt p.1 p.2).card

def phaseWeight (θ : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * (θ : ℂ)))

def twoLayerWeightSum (n : ℕ) (z : ℂ) : ℂ :=
  ∑ P ∈ twoLayerOrders n, z ^ strictRelCount P

def twoLayerClosedForm (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℂ) * ((1 + z) ^ (n - k) - 1) ^ k

def twoLayerCountClosedForm (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), Nat.choose n k * (2 ^ (n - k) - 1) ^ k

def twoLayerOscillatingAvg (n : ℕ) (z : ℂ) : ℝ :=
  ‖twoLayerWeightSum n z‖ / (ThreeLayer.twoLayerCount n : ℝ)

open Classical in
def finCausalSet {n : ℕ} (P : PartialOrder (Fin n)) : CausalSet (Fin n) :=
  { toPartialOrder := P
    toLocallyFiniteOrder :=
      @LocallyFiniteOrder.ofIcc (Fin n) P inferInstance
        (fun x y => Finset.univ.filter fun z => P.le x z ∧ P.le z y)
        (fun x y z => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    countable := Finite.to_countable }

def bdActionOfOrder {n : ℕ} (P : PartialOrder (Fin n)) (d maxK : ℕ) : ℝ :=
  @benincasaDowkerAction (Fin n) (finCausalSet P) inferInstance inferInstance
    (fun x y => Classical.propDecidable (P.le x y)) d maxK

def twoLayerOscillatingBDSum (n d maxK : ℕ) (γ : ℝ) : ℂ :=
  ∑ P ∈ twoLayerOrders n,
    Complex.exp (Complex.I * (γ : ℂ) * (bdActionOfOrder P d maxK : ℂ))

def twoLayerOscillatingBDAvg (n d maxK : ℕ) (γ : ℝ) : ℝ :=
  ‖twoLayerOscillatingBDSum n d maxK γ‖ / (ThreeLayer.twoLayerCount n : ℝ)

def IsOrderIso {n : ℕ} (P Q : PartialOrder (Fin n)) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ x y : Fin n, P.lt x y ↔ Q.lt (σ x) (σ y)

def twoLayerSetoid (n : ℕ) :
    Setoid {P : PartialOrder (Fin n) // ¬ ThreeLayer.HasThreeChain P} where
  r P Q := IsOrderIso P.1 Q.1
  iseqv :=
    { refl := fun _ => ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩
      symm := fun ⟨σ, hσ⟩ => ⟨σ.symm, fun x y => by
        have h := (hσ (σ.symm x) (σ.symm y)).symm
        rw [σ.apply_symm_apply, σ.apply_symm_apply] at h
        exact h⟩
      trans := fun ⟨σ, hσ⟩ ⟨τ, hτ⟩ => ⟨σ.trans τ, fun x y =>
        (hσ x y).trans (hτ (σ x) (σ y))⟩ }

abbrev TwoLayerIsoClass (n : ℕ) : Type :=
  Quotient (twoLayerSetoid n)

private theorem strictRelCount_eq_of_isOrderIso {n : ℕ} {P Q : PartialOrder (Fin n)}
    (h : IsOrderIso P Q) : strictRelCount P = strictRelCount Q := by
  classical
  obtain ⟨σ, hσ⟩ := h
  unfold strictRelCount
  refine Finset.card_bij (fun p _ => (σ p.1, σ p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact (hσ p.1 p.2).mp hp
  · intro p₁ _ p₂ _ heq
    exact Prod.ext (σ.injective (congrArg Prod.fst heq))
      (σ.injective (congrArg Prod.snd heq))
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(σ.symm q.1, σ.symm q.2), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hq' : Q.lt (σ (σ.symm q.1)) (σ (σ.symm q.2)) := by
        rw [σ.apply_symm_apply, σ.apply_symm_apply]
        exact hq
      exact (hσ (σ.symm q.1) (σ.symm q.2)).mpr hq'
    · exact Prod.ext (σ.apply_symm_apply q.1) (σ.apply_symm_apply q.2)

def isoClassStrictRelCount {n : ℕ} : TwoLayerIsoClass n → ℕ :=
  Quotient.lift (fun P => strictRelCount P.1) (fun _ _ h => strictRelCount_eq_of_isOrderIso h)

def twoLayerIsoClassFintype (n : ℕ) : Fintype (TwoLayerIsoClass n) :=
  haveI : Finite (PartialOrder (Fin n)) := ThreeLayer.finite_partialOrder
  @Fintype.ofFinite (TwoLayerIsoClass n)
    (Finite.of_surjective (Quotient.mk (twoLayerSetoid n)) (fun c => Quotient.exists_rep c))

def unlabelledTwoLayerWeightSum (n : ℕ) (z : ℂ) : ℂ :=
  letI : Fintype (TwoLayerIsoClass n) := twoLayerIsoClassFintype n
  ∑ c : TwoLayerIsoClass n, z ^ isoClassStrictRelCount c

def vPoset3 : PartialOrder (Fin 3) :=
  ThreeLayer.layeredOrder (∅ : Finset (Fin 3)) ({0} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3))
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (by decide)
    (fun _ _ => False) (fun _ _ => True)

theorem mem_twoLayerOrders {n : ℕ} {P : PartialOrder (Fin n)} :
    P ∈ twoLayerOrders n ↔ ¬ ThreeLayer.HasThreeChain P := by
  unfold twoLayerOrders
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

theorem mem_twoLayerOrders_iff_isTwoLayer {n : ℕ} {P : PartialOrder (Fin n)} :
    P ∈ twoLayerOrders n ↔ @TwoLayerSuppression.IsTwoLayer (Fin n) P := by
  rw [mem_twoLayerOrders, TwoLayerSuppression.isTwoLayer_iff_not_hasThreeChain]

theorem card_twoLayerOrders (n : ℕ) :
    (twoLayerOrders n).card = ThreeLayer.twoLayerCount n := by
  have : Finite (PartialOrder (Fin n)) := ThreeLayer.finite_partialOrder
  unfold twoLayerOrders ThreeLayer.twoLayerCount
  exact (Set.ncard_eq_toFinset_card {P : PartialOrder (Fin n) | ¬ ThreeLayer.HasThreeChain P}
    (Set.toFinite _)).symm

private def twoLayerExactCodes (n : ℕ) :
    Finset (Σ _ : Finset (Fin n), Fin n → Finset (Fin n)) :=
  Finset.univ.sigma fun A : Finset (Fin n) => ThreeLayer.neighbourChoices A Aᶜ

@[instance_reducible]
private def decodeTwoLayerExact {n : ℕ}
    (c : Σ _ : Finset (Fin n), Fin n → Finset (Fin n)) : PartialOrder (Fin n) :=
  ThreeLayer.layeredOrder (∅ : Finset (Fin n)) c.1 c.1ᶜ
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) disjoint_compl_right
    (fun _ _ => False) (fun x y => y ∈ c.2 x)

private theorem decodeTwoLayerExact_lt_iff {n : ℕ} {A : Finset (Fin n)}
    {U : Fin n → Finset (Fin n)} (hU : U ∈ ThreeLayer.neighbourChoices A Aᶜ) (x y : Fin n) :
    (decodeTwoLayerExact ⟨A, U⟩).lt x y ↔ y ∈ U x := by
  obtain ⟨hmem, hnot⟩ := ThreeLayer.neighbourChoices_mem hU
  unfold decodeTwoLayerExact
  rw [ThreeLayer.layeredOrder_lt]
  unfold ThreeLayer.LayerRel
  simp only [Finset.notMem_empty, false_and, false_or, or_false]
  constructor
  · exact fun h => h.2.2
  · intro hy
    by_cases hx : x ∈ A
    · exact ⟨hx, (hmem x hx).1 hy, hy⟩
    · rw [hnot x hx] at hy
      exact absurd hy (Finset.notMem_empty y)

private theorem decodeTwoLayerExact_noThreeChain {n : ℕ}
    (c : Σ _ : Finset (Fin n), Fin n → Finset (Fin n)) :
    ¬ ThreeLayer.HasThreeChain (decodeTwoLayerExact c) := by
  rintro ⟨x, y, z, hxy, hyz⟩
  unfold decodeTwoLayerExact at hxy hyz
  rw [ThreeLayer.layeredOrder_lt] at hxy hyz
  unfold ThreeLayer.LayerRel at hxy hyz
  simp only [Finset.notMem_empty, false_and, false_or, or_false] at hxy hyz
  exact Finset.mem_compl.mp hxy.2.1 hyz.1

private theorem strictRelCount_decodeTwoLayerExact {n : ℕ} {A : Finset (Fin n)}
    {U : Fin n → Finset (Fin n)} (hU : U ∈ ThreeLayer.neighbourChoices A Aᶜ) :
    strictRelCount (decodeTwoLayerExact ⟨A, U⟩) = ∑ x ∈ A, (U x).card := by
  classical
  obtain ⟨_, hnot⟩ := ThreeLayer.neighbourChoices_mem hU
  unfold strictRelCount
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hy : p.2 ∈ U p.1 := (decodeTwoLayerExact_lt_iff hU p.1 p.2).mp hp
    have hx : p.1 ∈ A := by
      by_contra hx
      rw [hnot p.1 hx] at hy
      exact Finset.notMem_empty p.2 hy
    exact Finset.mem_sigma.mpr ⟨hx, hy⟩
  · intro p₁ _ p₂ _ heq
    exact Prod.ext (congrArg Sigma.fst heq) (eq_of_heq (Sigma.mk.inj heq).2)
  · intro q hq
    obtain ⟨hx, hy⟩ := Finset.mem_sigma.mp hq
    refine ⟨(q.1, q.2), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (decodeTwoLayerExact_lt_iff hU q.1 q.2).mpr hy

private theorem sum_powerset_pow_card {α : Type*} [DecidableEq α] (D : Finset α) (z : ℂ) :
    ∑ S ∈ D.powerset, z ^ S.card = (1 + z) ^ D.card := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert a D ha ih =>
    have hdisj : Disjoint D.powerset (D.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
      exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))
    have hinj : Set.InjOn (insert a) (D.powerset : Set (Finset α)) := by
      intro S₁ hS₁ S₂ hS₂ heq
      have h1 : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
      have h2 : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
      ext x
      by_cases hx : x = a
      · subst hx; exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
      · have hm : x ∈ insert a S₁ ↔ x ∈ insert a S₂ := by rw [heq]
        simpa [Finset.mem_insert, hx] using hm
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj,
      Finset.card_insert_of_notMem ha, pow_succ]
    have hterm : ∑ S ∈ D.powerset, z ^ (insert a S).card = z * ∑ S ∈ D.powerset, z ^ S.card := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hnot : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
      rw [Finset.card_insert_of_notMem hnot, pow_succ']
    rw [hterm, ih]
    ring

private theorem sum_powerset_erase_empty_pow_card {α : Type*} [DecidableEq α]
    (D : Finset α) (z : ℂ) :
    ∑ S ∈ D.powerset.erase ∅, z ^ S.card = (1 + z) ^ D.card - 1 := by
  have h := Finset.add_sum_erase D.powerset (fun S => z ^ S.card) (Finset.empty_mem_powerset D)
  rw [sum_powerset_pow_card, Finset.card_empty, pow_zero] at h
  exact eq_sub_of_add_eq' h

private theorem sum_neighbourChoices_weight (n : ℕ) (A : Finset (Fin n)) (z : ℂ) :
    ∑ U ∈ ThreeLayer.neighbourChoices A Aᶜ, z ^ (∑ x ∈ A, (U x).card) =
      ((1 + z) ^ Aᶜ.card - 1) ^ A.card := by
  have hprod : ∀ U : Fin n → Finset (Fin n),
      z ^ (∑ x ∈ A, (U x).card) =
        ∏ x : Fin n, if x ∈ A then z ^ (U x).card else 1 := by
    intro U
    rw [← Finset.prod_pow_eq_pow_sum, Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [hprod]
  unfold ThreeLayer.neighbourChoices
  rw [← Finset.prod_univ_sum
    (t := fun b => if b ∈ A then Aᶜ.powerset.erase ∅ else {∅})
    (f := fun x S => if x ∈ A then z ^ S.card else 1)]
  have hfactor : ∀ x : Fin n,
      (∑ S ∈ (if x ∈ A then Aᶜ.powerset.erase ∅ else {∅}),
        if x ∈ A then z ^ S.card else 1) =
      if x ∈ A then (1 + z) ^ Aᶜ.card - 1 else 1 := by
    intro x
    by_cases hx : x ∈ A
    · simp only [hx, ↓reduceIte]
      exact sum_powerset_erase_empty_pow_card Aᶜ z
    · simp only [hx, ↓reduceIte, Finset.sum_singleton]
  rw [Finset.prod_congr rfl fun x _ => hfactor x, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const]

theorem twoLayerWeightSum_eq_closedForm (n : ℕ) (z : ℂ) :
    twoLayerWeightSum n z = twoLayerClosedForm n z := by
  classical
  have hbij : twoLayerWeightSum n z =
      ∑ c ∈ twoLayerExactCodes n, z ^ (∑ x ∈ c.1, (c.2 x).card) := by
    unfold twoLayerWeightSum
    symm
    refine Finset.sum_bij (fun c _ => decodeTwoLayerExact c) ?_ ?_ ?_ ?_
    · intro c _
      exact mem_twoLayerOrders.mpr (decodeTwoLayerExact_noThreeChain c)
    · intro c₁ hc₁ c₂ hc₂ heq
      rcases c₁ with ⟨A₁, U₁⟩
      rcases c₂ with ⟨A₂, U₂⟩
      have hU₁ : U₁ ∈ ThreeLayer.neighbourChoices A₁ A₁ᶜ := (Finset.mem_sigma.mp hc₁).2
      have hU₂ : U₂ ∈ ThreeLayer.neighbourChoices A₂ A₂ᶜ := (Finset.mem_sigma.mp hc₂).2
      have hA : A₁ = A₂ := by
        ext x
        constructor
        · intro hx
          obtain ⟨y, hy⟩ := ((ThreeLayer.neighbourChoices_mem hU₁).1 x hx).2
          have hlt : (decodeTwoLayerExact ⟨A₂, U₂⟩).lt x y := by
            rw [← heq]
            exact (decodeTwoLayerExact_lt_iff hU₁ x y).mpr hy
          have hy₂ : y ∈ U₂ x := (decodeTwoLayerExact_lt_iff hU₂ x y).mp hlt
          by_contra hx₂
          rw [(ThreeLayer.neighbourChoices_mem hU₂).2 x hx₂] at hy₂
          exact Finset.notMem_empty y hy₂
        · intro hx
          obtain ⟨y, hy⟩ := ((ThreeLayer.neighbourChoices_mem hU₂).1 x hx).2
          have hlt : (decodeTwoLayerExact ⟨A₁, U₁⟩).lt x y := by
            rw [heq]
            exact (decodeTwoLayerExact_lt_iff hU₂ x y).mpr hy
          have hy₁ : y ∈ U₁ x := (decodeTwoLayerExact_lt_iff hU₁ x y).mp hlt
          by_contra hx₁
          rw [(ThreeLayer.neighbourChoices_mem hU₁).2 x hx₁] at hy₁
          exact Finset.notMem_empty y hy₁
      subst hA
      have hU : U₁ = U₂ := by
        funext x
        ext y
        rw [← decodeTwoLayerExact_lt_iff hU₁ x y, heq, decodeTwoLayerExact_lt_iff hU₂ x y]
      subst hU
      rfl
    · intro P hP
      have hno3 : ¬ ThreeLayer.HasThreeChain P := mem_twoLayerOrders.mp hP
      let A : Finset (Fin n) := Finset.univ.filter fun x => ∃ y, P.lt x y
      let U : Fin n → Finset (Fin n) := fun x => Finset.univ.filter fun y => P.lt x y
      have hU : U ∈ ThreeLayer.neighbourChoices A Aᶜ := by
        rw [ThreeLayer.neighbourChoices, Fintype.mem_piFinset]
        intro x
        by_cases hx : x ∈ A
        · rw [ite_eq_left hx, Finset.mem_erase, Finset.mem_powerset]
          refine ⟨?_, ?_⟩
          · obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hx).2
            exact Finset.ne_empty_iff_nonempty.mpr
              ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
          · intro y hy
            rw [Finset.mem_compl]
            intro hyA
            obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hyA).2
            exact hno3 ⟨x, y, z, (Finset.mem_filter.mp hy).2, hz⟩
        · rw [ite_eq_right hx, Finset.mem_singleton]
          refine Finset.eq_empty_of_forall_notMem fun y hy => hx ?_
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, (Finset.mem_filter.mp hy).2⟩
      refine ⟨⟨A, U⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hU⟩, ?_⟩
      refine PartialOrder.ext_lt fun x y => ?_
      rw [decodeTwoLayerExact_lt_iff hU x y]
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    · intro c hc
      rcases c with ⟨A, U⟩
      have hU : U ∈ ThreeLayer.neighbourChoices A Aᶜ := (Finset.mem_sigma.mp hc).2
      rw [strictRelCount_decodeTwoLayerExact hU]
  rw [hbij, twoLayerExactCodes, Finset.sum_sigma]
  have hinner : (∑ A : Finset (Fin n), ∑ U ∈ ThreeLayer.neighbourChoices A Aᶜ,
      z ^ (∑ x ∈ A, (U x).card)) =
      ∑ A : Finset (Fin n), ((1 + z) ^ (n - A.card) - 1) ^ A.card :=
    Finset.sum_congr rfl fun A _ => by
      simpa only [Finset.card_compl, Fintype.card_fin] using sum_neighbourChoices_weight n A z
  rw [hinner]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (n + 1)) (g := Finset.card)
    (fun A _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      simpa [Fintype.card_fin] using Finset.card_le_univ A)))]
  unfold twoLayerClosedForm
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconst : (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = k),
      ((1 + z) ^ (n - A.card) - 1) ^ A.card) =
      ∑ _A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = k),
        ((1 + z) ^ (n - k) - 1) ^ k :=
    Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.mp hA).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hfil : Finset.univ.filter (fun A : Finset (Fin n) => A.card = k) =
      Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
  rw [hfil, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem twoLayerWeightSum_phase_eq_closedForm (n : ℕ) (θ : ℝ) :
    twoLayerWeightSum n (phaseWeight θ) = twoLayerClosedForm n (phaseWeight θ) :=
  twoLayerWeightSum_eq_closedForm n (phaseWeight θ)

theorem twoLayerCount_eq_closedForm (n : ℕ) :
    ThreeLayer.twoLayerCount n = twoLayerCountClosedForm n := by
  have h := twoLayerWeightSum_eq_closedForm n 1
  unfold twoLayerWeightSum twoLayerClosedForm at h
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, card_twoLayerOrders] at h
  have hrhs : (∑ k ∈ Finset.range (n + 1),
      (Nat.choose n k : ℂ) * ((1 + (1 : ℂ)) ^ (n - k) - 1) ^ k) =
      (twoLayerCountClosedForm n : ℂ) := by
    unfold twoLayerCountClosedForm
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [Nat.cast_sub (Nat.one_le_two_pow)]
    push_cast
    norm_num
  rw [hrhs] at h
  exact Nat.cast_injective h

private theorem phaseWeight_eq_cos_sub_sin (θ : ℝ) :
    phaseWeight θ = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  unfold phaseWeight
  have heq : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast
  ring

theorem norm_one_add_phaseWeight_sq (θ : ℝ) :
    ‖1 + phaseWeight θ‖ ^ 2 = 2 + 2 * Real.cos θ := by
  rw [phaseWeight_eq_cos_sub_sin, Complex.sq_norm, Complex.normSq_apply]
  have hre : (1 + ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I)).re = 1 + Real.cos θ := by
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im]
    ring
  have him : (1 + ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I)).im = -Real.sin θ := by
    simp only [Complex.add_im, Complex.one_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im]
    ring
  rw [hre, him]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem norm_one_add_phaseWeight_le_one_iff (θ : ℝ) :
    ‖1 + phaseWeight θ‖ ≤ 1 ↔ Real.cos θ ≤ -(1 / 2 : ℝ) := by
  have hnn : 0 ≤ ‖1 + phaseWeight θ‖ := norm_nonneg _
  have hsq := norm_one_add_phaseWeight_sq θ
  constructor
  · intro h
    have h1 : ‖1 + phaseWeight θ‖ ^ 2 ≤ 1 := by nlinarith
    linarith
  · intro h
    have h1 : ‖1 + phaseWeight θ‖ ^ 2 ≤ 1 := by linarith
    nlinarith

private theorem cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]

private theorem sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three]

private theorem cos_three_pi_div_four : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
  rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_four]

private theorem sin_three_pi_div_four : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
  rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_four]

theorem cos_le_neg_half_of_mem_Icc {θ : ℝ}
    (hlo : 2 * Real.pi / 3 ≤ θ) (hhi : θ ≤ 4 * Real.pi / 3) :
    Real.cos θ ≤ -(1 / 2 : ℝ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [← cos_two_pi_div_three]
  rcases le_total θ Real.pi with hle | hge
  · exact Real.antitoneOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, hle⟩ hlo
  · rw [← Real.cos_two_pi_sub θ]
    exact Real.antitoneOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

theorem norm_twoLayerWeightSum_le_three_pow_of_norm_le_one (n : ℕ) {z : ℂ}
    (hz : ‖1 + z‖ ≤ 1) :
    ‖twoLayerWeightSum n z‖ ≤ (3 : ℝ) ^ n := by
  rw [twoLayerWeightSum_eq_closedForm]
  unfold twoLayerClosedForm
  calc
    ‖∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℂ) * ((1 + z) ^ (n - k) - 1) ^ k‖
      ≤ ∑ k ∈ Finset.range (n + 1), ‖(Nat.choose n k : ℂ) * ((1 + z) ^ (n - k) - 1) ^ k‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (2 : ℝ) ^ k := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul, Complex.norm_natCast, norm_pow]
        have hbase : ‖(1 + z) ^ (n - k) - 1‖ ≤ 2 := by
          calc
            ‖(1 + z) ^ (n - k) - 1‖ ≤ ‖(1 + z) ^ (n - k)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = ‖1 + z‖ ^ (n - k) + 1 := by rw [norm_pow, norm_one]
            _ ≤ 1 + 1 := by linarith [pow_le_one₀ (norm_nonneg (1 + z)) hz (n := n - k)]
            _ = 2 := by norm_num
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hbase k) (Nat.cast_nonneg _)
    _ = (2 + 1 : ℝ) ^ n := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [one_pow]
        ring
    _ = (3 : ℝ) ^ n := by norm_num

theorem norm_twoLayerWeightSum_le_three_pow (n : ℕ) {θ : ℝ}
    (hθ : Real.cos θ ≤ -(1 / 2 : ℝ)) :
    ‖twoLayerWeightSum n (phaseWeight θ)‖ ≤ (3 : ℝ) ^ n :=
  norm_twoLayerWeightSum_le_three_pow_of_norm_le_one n
    ((norm_one_add_phaseWeight_le_one_iff θ).mpr hθ)

theorem two_pow_quarter_sq_le_twoLayerCount (n : ℕ) :
    2 ^ (n ^ 2 / 4) ≤ ThreeLayer.twoLayerCount n := by
  classical
  have : Finite (PartialOrder (Fin n)) := ThreeLayer.finite_partialOrder
  obtain ⟨B, -, hB⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := n / 2) (by simp; omega)
  have hnc := ThreeLayer.layeredOrders_ncard
    (A := (∅ : Finset (Fin n))) (B := B) (C := Bᶜ)
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) disjoint_compl_right
  have hsub : ThreeLayer.layeredOrders (∅ : Finset (Fin n)) B Bᶜ
      (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) disjoint_compl_right ⊆
      {P : PartialOrder (Fin n) | ¬ ThreeLayer.HasThreeChain P} := by
    rintro P ⟨R, S, rfl⟩ ⟨x, y, z, hxy, hyz⟩
    rw [ThreeLayer.layeredOrder_lt] at hxy hyz
    unfold ThreeLayer.LayerRel at hxy hyz
    simp only [Finset.notMem_empty, false_and, false_or, or_false] at hxy hyz
    exact Finset.mem_compl.mp hxy.2.1 hyz.1
  have hle : (ThreeLayer.layeredOrders (∅ : Finset (Fin n)) B Bᶜ
      (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) disjoint_compl_right).ncard ≤
      ThreeLayer.twoLayerCount n :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [hnc, hB, Finset.card_compl, hB, Finset.card_empty, Fintype.card_fin, zero_add] at hle
  have hexp : n / 2 * (n - n / 2) = n ^ 2 / 4 := by
    have hsum : n / 4 + TwoLayerSuppression.krTopSize n = n - n / 2 := by
      unfold TwoLayerSuppression.krTopSize
      omega
    rw [← TwoLayerSuppression.kr_exponent_eq_quarter_sq n, ← hsum]
    ring
  rwa [hexp] at hle

theorem norm_twoLayerWeightSum_div_count_le (n : ℕ) {θ : ℝ}
    (hθ : Real.cos θ ≤ -(1 / 2 : ℝ)) :
    (0 : ℝ) < (ThreeLayer.twoLayerCount n : ℝ) ∧
    ‖twoLayerWeightSum n (phaseWeight θ)‖ / (ThreeLayer.twoLayerCount n : ℝ) ≤
      (3 : ℝ) ^ n / (2 : ℝ) ^ (n ^ 2 / 4) := by
  have hpos : (0 : ℝ) < (ThreeLayer.twoLayerCount n : ℝ) :=
    Nat.cast_pos.mpr (ThreeLayer.twoLayerCount_pos n)
  refine ⟨hpos, ?_⟩
  have hnum : ‖twoLayerWeightSum n (phaseWeight θ)‖ ≤ (3 : ℝ) ^ n :=
    norm_twoLayerWeightSum_le_three_pow n hθ
  have hden : (2 : ℝ) ^ (n ^ 2 / 4) ≤ (ThreeLayer.twoLayerCount n : ℝ) := by
    exact_mod_cast two_pow_quarter_sq_le_twoLayerCount n
  exact div_le_div₀ (by positivity) hnum (by positivity) hden

theorem three_pow_div_two_pow_quarter_sq_le {n : ℕ} (hn : 16 ≤ n) :
    (3 : ℝ) ^ n / (2 : ℝ) ^ (n ^ 2 / 4) ≤ ((1 : ℝ) / 2) ^ (n ^ 2 / 8) := by
  have hexp : 2 * n + n ^ 2 / 8 ≤ n ^ 2 / 4 := by
    have hsq : 16 * n ≤ n ^ 2 := by nlinarith
    omega
  rw [one_div, inv_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n ^ 2 / 4)),
    inv_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n ^ 2 / 8))]
  calc
    (3 : ℝ) ^ n * (2 : ℝ) ^ (n ^ 2 / 8)
      ≤ (4 : ℝ) ^ n * (2 : ℝ) ^ (n ^ 2 / 8) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) n) (by positivity)
    _ = (2 : ℝ) ^ (2 * n + n ^ 2 / 8) := by
        rw [pow_add, pow_mul]
        norm_num
    _ ≤ (2 : ℝ) ^ (n ^ 2 / 4) := pow_le_pow_right₀ (by norm_num) hexp

theorem norm_twoLayerWeightSum_div_count_tendsto_zero {θ : ℝ}
    (hθ : Real.cos θ ≤ -(1 / 2 : ℝ)) :
    Tendsto (fun n : ℕ => twoLayerOscillatingAvg n (phaseWeight θ)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n : ℕ => n ^ 2 / 8) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (8 * b + 8)] with n hn
    have h1 : 8 * b ≤ n ^ 2 := by nlinarith
    omega
  have hlim : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ (n ^ 2 / 8)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hsq
  refine squeeze_zero' (Eventually.of_forall fun n => by
    unfold twoLayerOscillatingAvg
    exact div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) ?_ hlim
  filter_upwards [eventually_ge_atTop 16] with n hn
  exact (norm_twoLayerWeightSum_div_count_le n hθ).2.trans (three_pow_div_two_pow_quarter_sq_le hn)

theorem twoLayerWeightSum_neg_one {n : ℕ} (hn : 1 ≤ n) :
    twoLayerWeightSum n (-1 : ℂ) = (-1 : ℂ) ^ (n + 1) := by
  rw [twoLayerWeightSum_eq_closedForm]
  unfold twoLayerClosedForm
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, sub_self, zero_pow (by omega),
    mul_zero, add_zero]
  have hterm : ∑ k ∈ Finset.range n,
      (Nat.choose n k : ℂ) * ((1 + (-1 : ℂ)) ^ (n - k) - 1) ^ k =
      ∑ k ∈ Finset.range n, (Nat.choose n k : ℂ) * (-1 : ℂ) ^ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hlt : k < n := Finset.mem_range.mp hk
    rw [add_neg_cancel, zero_pow (by omega), zero_sub]
  rw [hterm]
  have hbin : (0 : ℂ) = ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℂ) * (-1 : ℂ) ^ k := by
    have h := add_pow (-1 : ℂ) 1 n
    rw [neg_add_cancel, zero_pow (by omega)] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow]
    ring
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at hbin
  rw [pow_succ']
  linear_combination -hbin

theorem norm_twoLayerWeightSum_pi (n : ℕ) :
    ‖twoLayerWeightSum n (phaseWeight Real.pi)‖ = 1 := by
  have hpi : phaseWeight Real.pi = (-1 : ℂ) := by
    rw [phaseWeight_eq_cos_sub_sin, Real.cos_pi, Real.sin_pi]
    simp
  rw [hpi]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [twoLayerWeightSum_eq_closedForm]
    unfold twoLayerClosedForm
    simp
  · rw [twoLayerWeightSum_neg_one hn, norm_pow, norm_neg, norm_one, one_pow]

theorem twoLayerWeightSum_pi_ne_zero (n : ℕ) :
    twoLayerWeightSum n (phaseWeight Real.pi) ≠ 0 := by
  intro h
  have h1 := norm_twoLayerWeightSum_pi n
  rw [h, norm_zero] at h1
  norm_num at h1

theorem intervalCount_zero_finCausalSet {n : ℕ} {P : PartialOrder (Fin n)}
    (hP : ¬ ThreeLayer.HasThreeChain P) :
    @TwoLayerSuppression.intervalCount (Fin n) (finCausalSet P) inferInstance inferInstance
      (fun x y => Classical.propDecidable (P.le x y)) 0 = strictRelCount P := by
  classical
  have h2 : @TwoLayerSuppression.IsTwoLayer (Fin n) (finCausalSet P).toPartialOrder :=
    (TwoLayerSuppression.isTwoLayer_iff_not_hasThreeChain (Fin n) (P := P)).mpr hP
  rw [@TwoLayerSuppression.intervalCount_zero_of_isTwoLayer (Fin n) (finCausalSet P)
    inferInstance inferInstance (fun x y => Classical.propDecidable (P.le x y)) h2]
  unfold strictRelCount
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  change (if P.le x y ∧ x ≠ y then (1 : ℕ) else 0) = if P.lt x y then 1 else 0
  have hiff : (P.le x y ∧ x ≠ y) ↔ P.lt x y := (@lt_iff_le_and_ne _ P x y).symm
  by_cases hlt : P.lt x y
  · rw [ite_eq_left (hiff.mpr hlt), ite_eq_left hlt]
  · rw [ite_eq_right (fun h => hlt (hiff.mp h)), ite_eq_right hlt]

theorem bdActionOfOrder_twoLayer_2d {n : ℕ} {P : PartialOrder (Fin n)}
    (hP : ¬ ThreeLayer.HasThreeChain P) (maxK : ℕ) :
    bdActionOfOrder P 2 maxK = (n : ℝ) - 2 * (strictRelCount P : ℝ) := by
  unfold bdActionOfOrder
  have h2 : @TwoLayerSuppression.IsTwoLayer (Fin n) (finCausalSet P).toPartialOrder :=
    (TwoLayerSuppression.isTwoLayer_iff_not_hasThreeChain (Fin n) (P := P)).mpr hP
  rw [@TwoLayerSuppression.benincasaDowkerAction_twoLayer_2d (Fin n) (finCausalSet P)
    inferInstance inferInstance (fun x y => Classical.propDecidable (P.le x y)) h2 maxK,
    Fintype.card_fin, intervalCount_zero_finCausalSet hP]

theorem bdActionOfOrder_twoLayer_4d {n : ℕ} {P : PartialOrder (Fin n)}
    (hP : ¬ ThreeLayer.HasThreeChain P) (maxK : ℕ) :
    bdActionOfOrder P 4 maxK =
      TwoLayerSuppression.bdCoeff4 * ((n : ℝ) - (strictRelCount P : ℝ)) := by
  unfold bdActionOfOrder
  have h2 : @TwoLayerSuppression.IsTwoLayer (Fin n) (finCausalSet P).toPartialOrder :=
    (TwoLayerSuppression.isTwoLayer_iff_not_hasThreeChain (Fin n) (P := P)).mpr hP
  rw [@TwoLayerSuppression.benincasaDowkerAction_twoLayer_4d (Fin n) (finCausalSet P)
    inferInstance inferInstance (fun x y => Classical.propDecidable (P.le x y)) h2 maxK,
    Fintype.card_fin, intervalCount_zero_finCausalSet hP]

theorem twoLayerOscillatingBDSum_2d (n maxK : ℕ) (γ : ℝ) :
    twoLayerOscillatingBDSum n 2 maxK γ =
      Complex.exp (Complex.I * (γ : ℂ) * (n : ℂ)) *
        twoLayerWeightSum n (phaseWeight (2 * γ)) := by
  unfold twoLayerOscillatingBDSum twoLayerWeightSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [bdActionOfOrder_twoLayer_2d (mem_twoLayerOrders.mp hP) maxK]
  unfold phaseWeight
  rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem twoLayerOscillatingBDSum_2d_closed_form (n maxK : ℕ) (γ : ℝ) :
    twoLayerOscillatingBDSum n 2 maxK γ =
      Complex.exp (Complex.I * (γ : ℂ) * (n : ℂ)) *
        twoLayerClosedForm n (phaseWeight (2 * γ)) := by
  rw [twoLayerOscillatingBDSum_2d, twoLayerWeightSum_eq_closedForm]

theorem norm_twoLayerOscillatingBDSum_2d (n maxK : ℕ) (γ : ℝ) :
    ‖twoLayerOscillatingBDSum n 2 maxK γ‖ =
      ‖twoLayerWeightSum n (phaseWeight (2 * γ))‖ := by
  rw [twoLayerOscillatingBDSum_2d, norm_mul]
  have hunit : ‖Complex.exp (Complex.I * (γ : ℂ) * (n : ℂ))‖ = 1 := by
    have heq : Complex.I * (γ : ℂ) * (n : ℂ) = ((γ * (n : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  rw [hunit, one_mul]

theorem norm_twoLayerOscillatingBDSum_2d_le (n maxK : ℕ) {γ : ℝ}
    (hγ : Real.cos (2 * γ) ≤ -(1 / 2 : ℝ)) :
    ‖twoLayerOscillatingBDSum n 2 maxK γ‖ ≤ (3 : ℝ) ^ n := by
  rw [norm_twoLayerOscillatingBDSum_2d]
  exact norm_twoLayerWeightSum_le_three_pow n hγ

theorem norm_twoLayerOscillatingBDSum_2d_div_count_le (n maxK : ℕ) {γ : ℝ}
    (hγ : Real.cos (2 * γ) ≤ -(1 / 2 : ℝ)) :
    (0 : ℝ) < (ThreeLayer.twoLayerCount n : ℝ) ∧
    ‖twoLayerOscillatingBDSum n 2 maxK γ‖ / (ThreeLayer.twoLayerCount n : ℝ) ≤
      (3 : ℝ) ^ n / (2 : ℝ) ^ (n ^ 2 / 4) := by
  rw [norm_twoLayerOscillatingBDSum_2d]
  exact norm_twoLayerWeightSum_div_count_le n hγ

theorem norm_twoLayerOscillatingBDSum_2d_div_count_tendsto_zero (maxK : ℕ) {γ : ℝ}
    (hγ : Real.cos (2 * γ) ≤ -(1 / 2 : ℝ)) :
    Tendsto (fun n : ℕ => twoLayerOscillatingBDAvg n 2 maxK γ) atTop (𝓝 0) := by
  have heq : (fun n : ℕ => twoLayerOscillatingBDAvg n 2 maxK γ) =
      fun n : ℕ => twoLayerOscillatingAvg n (phaseWeight (2 * γ)) := by
    funext n
    unfold twoLayerOscillatingBDAvg twoLayerOscillatingAvg
    rw [norm_twoLayerOscillatingBDSum_2d]
  rw [heq]
  exact norm_twoLayerWeightSum_div_count_tendsto_zero hγ

theorem twoLayerOscillatingBDSum_4d (n maxK : ℕ) (γ : ℝ) :
    twoLayerOscillatingBDSum n 4 maxK γ =
      Complex.exp (Complex.I * (γ : ℂ) * (TwoLayerSuppression.bdCoeff4 : ℂ) * (n : ℂ)) *
        twoLayerWeightSum n (phaseWeight (γ * TwoLayerSuppression.bdCoeff4)) := by
  unfold twoLayerOscillatingBDSum twoLayerWeightSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [bdActionOfOrder_twoLayer_4d (mem_twoLayerOrders.mp hP) maxK]
  unfold phaseWeight
  rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem twoLayerOscillatingBDSum_4d_closed_form (n maxK : ℕ) (γ : ℝ) :
    twoLayerOscillatingBDSum n 4 maxK γ =
      Complex.exp (Complex.I * (γ : ℂ) * (TwoLayerSuppression.bdCoeff4 : ℂ) * (n : ℂ)) *
        twoLayerClosedForm n (phaseWeight (γ * TwoLayerSuppression.bdCoeff4)) := by
  rw [twoLayerOscillatingBDSum_4d, twoLayerWeightSum_eq_closedForm]

theorem norm_twoLayerOscillatingBDSum_4d (n maxK : ℕ) (γ : ℝ) :
    ‖twoLayerOscillatingBDSum n 4 maxK γ‖ =
      ‖twoLayerWeightSum n (phaseWeight (γ * TwoLayerSuppression.bdCoeff4))‖ := by
  rw [twoLayerOscillatingBDSum_4d, norm_mul]
  have hunit :
      ‖Complex.exp (Complex.I * (γ : ℂ) * (TwoLayerSuppression.bdCoeff4 : ℂ) * (n : ℂ))‖ = 1 := by
    have heq : Complex.I * (γ : ℂ) * (TwoLayerSuppression.bdCoeff4 : ℂ) * (n : ℂ) =
        ((γ * TwoLayerSuppression.bdCoeff4 * (n : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  rw [hunit, one_mul]

theorem norm_twoLayerOscillatingBDSum_4d_le (n maxK : ℕ) {γ : ℝ}
    (hγ : Real.cos (γ * TwoLayerSuppression.bdCoeff4) ≤ -(1 / 2 : ℝ)) :
    ‖twoLayerOscillatingBDSum n 4 maxK γ‖ ≤ (3 : ℝ) ^ n := by
  rw [norm_twoLayerOscillatingBDSum_4d]
  exact norm_twoLayerWeightSum_le_three_pow n hγ

theorem norm_twoLayerOscillatingBDSum_4d_div_count_le (n maxK : ℕ) {γ : ℝ}
    (hγ : Real.cos (γ * TwoLayerSuppression.bdCoeff4) ≤ -(1 / 2 : ℝ)) :
    (0 : ℝ) < (ThreeLayer.twoLayerCount n : ℝ) ∧
    ‖twoLayerOscillatingBDSum n 4 maxK γ‖ / (ThreeLayer.twoLayerCount n : ℝ) ≤
      (3 : ℝ) ^ n / (2 : ℝ) ^ (n ^ 2 / 4) := by
  rw [norm_twoLayerOscillatingBDSum_4d]
  exact norm_twoLayerWeightSum_div_count_le n hγ

theorem norm_twoLayerOscillatingBDSum_4d_div_count_tendsto_zero (maxK : ℕ) {γ : ℝ}
    (hγ : Real.cos (γ * TwoLayerSuppression.bdCoeff4) ≤ -(1 / 2 : ℝ)) :
    Tendsto (fun n : ℕ => twoLayerOscillatingBDAvg n 4 maxK γ) atTop (𝓝 0) := by
  have heq : (fun n : ℕ => twoLayerOscillatingBDAvg n 4 maxK γ) =
      fun n : ℕ => twoLayerOscillatingAvg n (phaseWeight (γ * TwoLayerSuppression.bdCoeff4)) := by
    funext n
    unfold twoLayerOscillatingBDAvg twoLayerOscillatingAvg
    rw [norm_twoLayerOscillatingBDSum_4d]
  rw [heq]
  exact norm_twoLayerWeightSum_div_count_tendsto_zero hγ

@[instance_reducible]
private def poset2Empty : PartialOrder (Fin 2) :=
  ThreeLayer.layeredOrder (∅ : Finset (Fin 2)) (∅ : Finset (Fin 2)) (∅ : Finset (Fin 2))
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
    (fun _ _ => False) (fun _ _ => False)

@[instance_reducible]
private def poset2Link : PartialOrder (Fin 2) :=
  ThreeLayer.layeredOrder (∅ : Finset (Fin 2)) ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2))
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (by decide)
    (fun _ _ => False) (fun _ _ => True)

private theorem poset2Empty_lt (x y : Fin 2) : ¬ poset2Empty.lt x y := by
  unfold poset2Empty
  rw [ThreeLayer.layeredOrder_lt]
  unfold ThreeLayer.LayerRel
  simp

private theorem poset2Link_lt (x y : Fin 2) : poset2Link.lt x y ↔ x = 0 ∧ y = 1 := by
  unfold poset2Link
  rw [ThreeLayer.layeredOrder_lt]
  unfold ThreeLayer.LayerRel
  simp

private theorem strictRelCount_poset2Empty : strictRelCount poset2Empty = 0 := by
  classical
  unfold strictRelCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _
  exact poset2Empty_lt p.1 p.2

private theorem strictRelCount_poset2Link : strictRelCount poset2Link = 1 := by
  classical
  unfold strictRelCount
  have hfil : Finset.univ.filter (fun p : Fin 2 × Fin 2 => poset2Link.lt p.1 p.2) =
      {((0 : Fin 2), (1 : Fin 2))} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, poset2Link_lt,
      Finset.mem_singleton, Prod.mk.injEq]
  rw [hfil, Finset.card_singleton]

theorem unlabelledTwoLayerWeightSum_two (z : ℂ) :
    unlabelledTwoLayerWeightSum 2 z = 1 + z := by
  classical
  have h0 : ¬ ThreeLayer.HasThreeChain poset2Empty := by
    rintro ⟨x, y, _, hxy, _⟩; exact poset2Empty_lt x y hxy
  have h1 : ¬ ThreeLayer.HasThreeChain poset2Link := by
    rintro ⟨x, y, z, hxy, hyz⟩
    rw [poset2Link_lt] at hxy hyz
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    exact h01 (hyz.1.symm.trans hxy.2)
  let c0 : TwoLayerIsoClass 2 := Quotient.mk (twoLayerSetoid 2) ⟨poset2Empty, h0⟩
  let c1 : TwoLayerIsoClass 2 := Quotient.mk (twoLayerSetoid 2) ⟨poset2Link, h1⟩
  have hne : c0 ≠ c1 := by
    intro heq
    have hcnt : isoClassStrictRelCount c0 = isoClassStrictRelCount c1 := congrArg _ heq
    change strictRelCount poset2Empty = strictRelCount poset2Link at hcnt
    rw [strictRelCount_poset2Empty, strictRelCount_poset2Link] at hcnt
    omega
  let _ : Fintype (TwoLayerIsoClass 2) := twoLayerIsoClassFintype 2
  have huniv : (Finset.univ : Finset (TwoLayerIsoClass 2)) = {c0, c1} := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨⟨P, hP⟩, rfl⟩ := Quotient.exists_rep c
    by_cases h01 : P.lt 0 1
    · right
      apply Quotient.sound
      refine ⟨Equiv.refl _, fun x y => ?_⟩
      rw [Equiv.refl_apply, Equiv.refl_apply, poset2Link_lt]
      fin_cases x <;> fin_cases y
      · exact ⟨fun h => absurd h (@lt_irrefl _ P.toPreorder 0), fun h => by cases h.2⟩
      · exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => h01⟩
      · exact ⟨fun h => absurd (@lt_trans _ P.toPreorder _ _ _ h01 h)
          (@lt_irrefl _ P.toPreorder 0), fun h => by cases h.1⟩
      · exact ⟨fun h => absurd h (@lt_irrefl _ P.toPreorder 1), fun h => by cases h.1⟩
    · by_cases h10 : P.lt 1 0
      · right
        apply Quotient.sound
        refine ⟨Equiv.swap (0 : Fin 2) 1, fun x y => ?_⟩
        rw [poset2Link_lt]
        fin_cases x <;> fin_cases y
        · exact ⟨fun h => absurd h (@lt_irrefl _ P.toPreorder 0),
            fun h => by simp at h⟩
        · exact ⟨fun h => absurd h h01, fun h => by simp at h⟩
        · exact ⟨fun _ => by simp, fun _ => h10⟩
        · exact ⟨fun h => absurd h (@lt_irrefl _ P.toPreorder 1),
            fun h => by simp at h⟩
      · left
        apply Quotient.sound
        refine ⟨Equiv.refl _, fun x y => ?_⟩
        rw [Equiv.refl_apply, Equiv.refl_apply]
        refine ⟨fun h => ?_, fun h => absurd h (poset2Empty_lt x y)⟩
        fin_cases x <;> fin_cases y
        · exact absurd h (@lt_irrefl _ P.toPreorder 0)
        · exact absurd h h01
        · exact absurd h h10
        · exact absurd h (@lt_irrefl _ P.toPreorder 1)
  unfold unlabelledTwoLayerWeightSum
  change ∑ c ∈ (Finset.univ : Finset (TwoLayerIsoClass 2)), z ^ isoClassStrictRelCount c = 1 + z
  rw [huniv, Finset.sum_pair hne]
  change z ^ strictRelCount poset2Empty + z ^ strictRelCount poset2Link = 1 + z
  rw [strictRelCount_poset2Empty, strictRelCount_poset2Link, pow_zero, pow_one]

theorem twoLayerWeightSum_zero (z : ℂ) :
    twoLayerWeightSum 0 z = 1 := by
  rw [twoLayerWeightSum_eq_closedForm]
  unfold twoLayerClosedForm
  simp

theorem twoLayerWeightSum_one (z : ℂ) :
    twoLayerWeightSum 1 z = 1 := by
  rw [twoLayerWeightSum_eq_closedForm]
  unfold twoLayerClosedForm
  simp [Finset.sum_range_succ]

theorem twoLayerWeightSum_two (z : ℂ) :
    twoLayerWeightSum 2 z = 1 + 2 * z := by
  rw [twoLayerWeightSum_eq_closedForm]
  unfold twoLayerClosedForm
  simp [Finset.sum_range_succ]

theorem twoLayerWeightSum_three (z : ℂ) :
    twoLayerWeightSum 3 z = 1 + 6 * z + 6 * z ^ 2 := by
  rw [twoLayerWeightSum_eq_closedForm]
  unfold twoLayerClosedForm
  simp [Finset.sum_range_succ]
  ring

theorem twoLayerWeightSum_four (z : ℂ) :
    twoLayerWeightSum 4 z = 1 + 12 * z + 36 * z ^ 2 + 32 * z ^ 3 + 6 * z ^ 4 := by
  rw [twoLayerWeightSum_eq_closedForm]
  unfold twoLayerClosedForm
  simp [Finset.sum_range_succ]
  rw [show Nat.choose 4 2 = 6 by decide]
  push_cast
  ring

theorem labelled_div_factorial_ne_unlabelled_two (z : ℂ) :
    twoLayerWeightSum 2 z / (Nat.factorial 2 : ℂ) ≠ unlabelledTwoLayerWeightSum 2 z := by
  rw [twoLayerWeightSum_two, unlabelledTwoLayerWeightSum_two]
  intro h
  have h2 : (Nat.factorial 2 : ℂ) = 2 := by norm_num
  rw [h2, div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)] at h
  have h0 : (1 : ℂ) = 2 := by linear_combination h
  norm_num at h0

@[instance_reducible]
private def poset3Empty : PartialOrder (Fin 3) :=
  ThreeLayer.layeredOrder (∅ : Finset (Fin 3)) (∅ : Finset (Fin 3)) (∅ : Finset (Fin 3))
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
    (fun _ _ => False) (fun _ _ => False)

@[instance_reducible]
private def poset3Link : PartialOrder (Fin 3) :=
  ThreeLayer.layeredOrder (∅ : Finset (Fin 3)) ({0} : Finset (Fin 3)) ({1} : Finset (Fin 3))
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (by decide)
    (fun _ _ => False) (fun _ _ => True)

@[instance_reducible]
private def lambdaPoset3 : PartialOrder (Fin 3) :=
  ThreeLayer.layeredOrder (∅ : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) ({2} : Finset (Fin 3))
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (by decide)
    (fun _ _ => False) (fun _ _ => True)

private theorem poset3Empty_lt (x y : Fin 3) : ¬ poset3Empty.lt x y := by
  unfold poset3Empty
  rw [ThreeLayer.layeredOrder_lt]
  unfold ThreeLayer.LayerRel
  simp

private theorem poset3Link_lt (x y : Fin 3) : poset3Link.lt x y ↔ x = 0 ∧ y = 1 := by
  unfold poset3Link
  rw [ThreeLayer.layeredOrder_lt]
  unfold ThreeLayer.LayerRel
  simp

private theorem vPoset3_lt (x y : Fin 3) : vPoset3.lt x y ↔ x = 0 ∧ y ≠ 0 := by
  unfold vPoset3
  rw [ThreeLayer.layeredOrder_lt]
  unfold ThreeLayer.LayerRel
  simp only [Finset.notMem_empty, false_and, false_or, or_false, Finset.mem_singleton,
    Finset.mem_insert, and_true]
  constructor
  · rintro ⟨rfl, hy⟩
    refine ⟨rfl, ?_⟩
    rcases hy with rfl | rfl <;> decide
  · rintro ⟨rfl, hy⟩
    refine ⟨rfl, ?_⟩
    fin_cases y
    · exact absurd rfl hy
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem lambdaPoset3_lt (x y : Fin 3) : lambdaPoset3.lt x y ↔ x ≠ 2 ∧ y = 2 := by
  unfold lambdaPoset3
  rw [ThreeLayer.layeredOrder_lt]
  unfold ThreeLayer.LayerRel
  simp only [Finset.notMem_empty, false_and, false_or, or_false, Finset.mem_singleton,
    Finset.mem_insert, and_true]
  constructor
  · rintro ⟨hx, rfl⟩
    refine ⟨?_, rfl⟩
    rcases hx with rfl | rfl <;> decide
  · rintro ⟨hx, rfl⟩
    refine ⟨?_, rfl⟩
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hx

private theorem strictRelCount_poset3Empty : strictRelCount poset3Empty = 0 := by
  classical
  unfold strictRelCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _
  exact poset3Empty_lt p.1 p.2

private theorem strictRelCount_poset3Link : strictRelCount poset3Link = 1 := by
  classical
  unfold strictRelCount
  have hfil : Finset.univ.filter (fun p : Fin 3 × Fin 3 => poset3Link.lt p.1 p.2) =
      {((0 : Fin 3), (1 : Fin 3))} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, poset3Link_lt,
      Finset.mem_singleton, Prod.mk.injEq]
  rw [hfil, Finset.card_singleton]

private theorem strictRelCount_vPoset3 : strictRelCount vPoset3 = 2 := by
  classical
  unfold strictRelCount
  have hfil : Finset.univ.filter (fun p : Fin 3 × Fin 3 => vPoset3.lt p.1 p.2) =
      {((0 : Fin 3), (1 : Fin 3)), ((0 : Fin 3), (2 : Fin 3))} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, vPoset3_lt,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, hy⟩
      fin_cases y
      · exact absurd rfl hy
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> refine ⟨rfl, by decide⟩
  rw [hfil, Finset.card_pair (by decide)]

private theorem strictRelCount_lambdaPoset3 : strictRelCount lambdaPoset3 = 2 := by
  classical
  unfold strictRelCount
  have hfil : Finset.univ.filter (fun p : Fin 3 × Fin 3 => lambdaPoset3.lt p.1 p.2) =
      {((0 : Fin 3), (2 : Fin 3)), ((1 : Fin 3), (2 : Fin 3))} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lambdaPoset3_lt,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, rfl⟩
      fin_cases x
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hx
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> refine ⟨by decide, rfl⟩
  rw [hfil, Finset.card_pair (by decide)]

private theorem vPoset3_not_iso_lambdaPoset3 : ¬ IsOrderIso vPoset3 lambdaPoset3 := by
  rintro ⟨σ, hσ⟩
  have h1 : lambdaPoset3.lt (σ 0) (σ 1) := (hσ 0 1).mp ((vPoset3_lt 0 1).mpr ⟨rfl, by decide⟩)
  have h2 : lambdaPoset3.lt (σ 0) (σ 2) := (hσ 0 2).mp ((vPoset3_lt 0 2).mpr ⟨rfl, by decide⟩)
  have e1 : σ 1 = 2 := ((lambdaPoset3_lt _ _).mp h1).2
  have e2 : σ 2 = 2 := ((lambdaPoset3_lt _ _).mp h2).2
  have h12 : (1 : Fin 3) = 2 := σ.injective (e1.trans e2.symm)
  exact absurd h12 (by decide)

theorem unlabelledTwoLayerWeightSum_three (z : ℂ) :
    unlabelledTwoLayerWeightSum 3 z = 1 + z + 2 * z ^ 2 := by
  classical
  have h0 : ¬ ThreeLayer.HasThreeChain poset3Empty := by
    rintro ⟨x, y, _, hxy, _⟩; exact poset3Empty_lt x y hxy
  have h1 : ¬ ThreeLayer.HasThreeChain poset3Link := by
    rintro ⟨x, y, w, hxy, hyw⟩
    rw [poset3Link_lt] at hxy hyw
    exact absurd (hyw.1.symm.trans hxy.2) (by decide)
  have hV : ¬ ThreeLayer.HasThreeChain vPoset3 := by
    rintro ⟨x, y, w, hxy, hyw⟩
    rw [vPoset3_lt] at hxy hyw
    exact hxy.2 hyw.1
  have hL : ¬ ThreeLayer.HasThreeChain lambdaPoset3 := by
    rintro ⟨x, y, w, hxy, hyw⟩
    rw [lambdaPoset3_lt] at hxy hyw
    exact hyw.1 hxy.2
  let c0 : TwoLayerIsoClass 3 := Quotient.mk (twoLayerSetoid 3) ⟨poset3Empty, h0⟩
  let c1 : TwoLayerIsoClass 3 := Quotient.mk (twoLayerSetoid 3) ⟨poset3Link, h1⟩
  let cV : TwoLayerIsoClass 3 := Quotient.mk (twoLayerSetoid 3) ⟨vPoset3, hV⟩
  let cL : TwoLayerIsoClass 3 := Quotient.mk (twoLayerSetoid 3) ⟨lambdaPoset3, hL⟩
  have h01 : c0 ≠ c1 := fun h => by
    have hc : strictRelCount poset3Empty = strictRelCount poset3Link :=
      congrArg isoClassStrictRelCount h
    rw [strictRelCount_poset3Empty, strictRelCount_poset3Link] at hc; omega
  have h0V : c0 ≠ cV := fun h => by
    have hc : strictRelCount poset3Empty = strictRelCount vPoset3 :=
      congrArg isoClassStrictRelCount h
    rw [strictRelCount_poset3Empty, strictRelCount_vPoset3] at hc; omega
  have h0L : c0 ≠ cL := fun h => by
    have hc : strictRelCount poset3Empty = strictRelCount lambdaPoset3 :=
      congrArg isoClassStrictRelCount h
    rw [strictRelCount_poset3Empty, strictRelCount_lambdaPoset3] at hc; omega
  have h1V : c1 ≠ cV := fun h => by
    have hc : strictRelCount poset3Link = strictRelCount vPoset3 :=
      congrArg isoClassStrictRelCount h
    rw [strictRelCount_poset3Link, strictRelCount_vPoset3] at hc; omega
  have h1L : c1 ≠ cL := fun h => by
    have hc : strictRelCount poset3Link = strictRelCount lambdaPoset3 :=
      congrArg isoClassStrictRelCount h
    rw [strictRelCount_poset3Link, strictRelCount_lambdaPoset3] at hc; omega
  have hVL : cV ≠ cL := fun h => vPoset3_not_iso_lambdaPoset3 (Quotient.exact h)
  let _ : Fintype (TwoLayerIsoClass 3) := twoLayerIsoClassFintype 3
  have huniv : (Finset.univ : Finset (TwoLayerIsoClass 3)) = {c0, c1, cV, cL} := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨⟨P, hP⟩, rfl⟩ := Quotient.exists_rep c
    let A : Finset (Fin 3) := Finset.univ.filter fun x => ∃ y, P.lt x y
    have hA_le : A.card ≤ 3 := by simpa [Fintype.card_fin] using Finset.card_le_univ A
    have hA_lt_mem : ∀ x y, P.lt x y → x ∈ A ∧ y ∉ A := by
      intro x y hxy
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hxy⟩, fun hy => ?_⟩
      obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hy).2
      exact hP ⟨x, y, w, hxy, hw⟩
    rcases (by omega : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 ∨ A.card = 3) with
      hc0 | hc1 | hc2 | hc3
    · left
      apply Quotient.sound
      refine ⟨Equiv.refl _, fun x y => ?_⟩
      rw [Equiv.refl_apply, Equiv.refl_apply]
      refine ⟨fun h => ?_, fun h => absurd h (poset3Empty_lt x y)⟩
      have hx : x ∈ A := (hA_lt_mem x y h).1
      rw [Finset.card_eq_zero.mp hc0] at hx
      exact absurd hx (Finset.notMem_empty x)
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
      let U : Finset (Fin 3) := Finset.univ.filter fun y => P.lt a y
      have hU_sub : U ⊆ ({a} : Finset (Fin 3))ᶜ := by
        intro y hy
        rw [Finset.mem_compl, ← ha]
        exact (hA_lt_mem a y (Finset.mem_filter.mp hy).2).2
      have hU_pos : 0 < U.card := by
        have haA : a ∈ A := ha.symm ▸ Finset.mem_singleton_self a
        obtain ⟨y, hy⟩ := (Finset.mem_filter.mp haA).2
        exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
      have hU_le : U.card ≤ 2 := by
        have hc := Finset.card_le_card hU_sub
        rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin] at hc
        exact hc
      rcases (by omega : U.card = 1 ∨ U.card = 2) with hu1 | hu2
      · right; left
        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hu1
        have hba : b ≠ a := by
          have hmem : b ∈ ({a} : Finset (Fin 3))ᶜ := hU_sub (hb.symm ▸ Finset.mem_singleton_self b)
          simpa using hmem
        let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap a 0
        have hb' : σ₁ b ≠ 0 := by
          intro h
          exact hba (σ₁.injective (h.trans (Equiv.swap_apply_left a 0).symm))
        let σ : Equiv.Perm (Fin 3) :=
          if σ₁ b = 1 then σ₁ else σ₁.trans (Equiv.swap (1 : Fin 3) 2)
        have hσa : σ a = 0 := by
          dsimp only [σ]
          split_ifs
          · exact Equiv.swap_apply_left a 0
          · rw [Equiv.trans_apply, Equiv.swap_apply_left a 0]
            exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
        have hσb : σ b = 1 := by
          dsimp only [σ]
          split_ifs with h1
          · exact h1
          · rw [Equiv.trans_apply]
            have h2 : σ₁ b = 2 := by
              generalize hv : σ₁ b = v at hb' h1
              fin_cases v
              · exact absurd rfl hb'
              · exact absurd rfl h1
              · rfl
            rw [h2]
            exact Equiv.swap_apply_right 1 2
        apply Quotient.sound
        refine ⟨σ, fun x y => ?_⟩
        rw [poset3Link_lt]
        constructor
        · intro hxy
          have hxA : x ∈ A := (hA_lt_mem x y hxy).1
          rw [ha, Finset.mem_singleton] at hxA
          have hyU : y ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA ▸ hxy⟩
          rw [hb, Finset.mem_singleton] at hyU
          exact ⟨hxA ▸ hσa, hyU ▸ hσb⟩
        · rintro ⟨hx0, hy1⟩
          have hxa : x = a := σ.injective (hx0.trans hσa.symm)
          have hyb : y = b := σ.injective (hy1.trans hσb.symm)
          rw [hxa, hyb]
          have hbU : b ∈ U := hb.symm ▸ Finset.mem_singleton_self b
          exact (Finset.mem_filter.mp hbU).2
      · right; right; left
        have hU_eq : U = ({a} : Finset (Fin 3))ᶜ :=
          Finset.eq_of_subset_of_card_le hU_sub (by
            rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]; omega)
        let σ : Equiv.Perm (Fin 3) := Equiv.swap a 0
        have hσa : σ a = 0 := Equiv.swap_apply_left a 0
        apply Quotient.sound
        refine ⟨σ, fun x y => ?_⟩
        rw [vPoset3_lt]
        constructor
        · intro hxy
          have hxA : x ∈ A := (hA_lt_mem x y hxy).1
          rw [ha, Finset.mem_singleton] at hxA
          have hyne : y ≠ a := by
            have hy : y ∉ A := (hA_lt_mem x y hxy).2
            rw [ha, Finset.mem_singleton] at hy
            exact hy
          refine ⟨hxA ▸ hσa, fun hy0 => hyne (σ.injective (hy0.trans hσa.symm))⟩
        · rintro ⟨hx0, hy0⟩
          have hxa : x = a := σ.injective (hx0.trans hσa.symm)
          have hya : y ≠ a := fun h => hy0 (h ▸ hσa)
          rw [hxa]
          have hyU : y ∈ U := by
            rw [hU_eq, Finset.mem_compl, Finset.mem_singleton]
            exact hya
          exact (Finset.mem_filter.mp hyU).2
    · right; right; right
      have hAc : Aᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, hc2]
      obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hAc
      let σ : Equiv.Perm (Fin 3) := Equiv.swap t 2
      have hσt : σ t = 2 := Equiv.swap_apply_left t 2
      apply Quotient.sound
      refine ⟨σ, fun x y => ?_⟩
      rw [lambdaPoset3_lt]
      constructor
      · intro hxy
        have hyAc : y ∈ Aᶜ := Finset.mem_compl.mpr (hA_lt_mem x y hxy).2
        rw [ht, Finset.mem_singleton] at hyAc
        have hxt : x ≠ t := fun h => by
          have hxA : x ∈ A := (hA_lt_mem x y hxy).1
          have htAc : t ∈ Aᶜ := ht.symm ▸ Finset.mem_singleton_self t
          exact Finset.mem_compl.mp htAc (h ▸ hxA)
        exact ⟨fun hx2 => hxt (σ.injective (hx2.trans hσt.symm)), hyAc ▸ hσt⟩
      · rintro ⟨hx2, hy2⟩
        have hyt : y = t := σ.injective (hy2.trans hσt.symm)
        have hxt : x ≠ t := fun h => hx2 (h ▸ hσt)
        rw [hyt]
        have hxA : x ∈ A := by
          by_contra hx
          have hxAc : x ∈ Aᶜ := Finset.mem_compl.mpr hx
          rw [ht, Finset.mem_singleton] at hxAc
          exact hxt hxAc
        obtain ⟨y', hy'⟩ := (Finset.mem_filter.mp hxA).2
        have hy'Ac : y' ∈ Aᶜ := Finset.mem_compl.mpr (hA_lt_mem x y' hy').2
        rw [ht, Finset.mem_singleton] at hy'Ac
        rwa [hy'Ac] at hy'
    · exfalso
      have hA_univ : A = Finset.univ :=
        Finset.eq_univ_of_card A (by rw [Fintype.card_fin]; exact hc3)
      have h0A : (0 : Fin 3) ∈ A := hA_univ.symm ▸ Finset.mem_univ _
      obtain ⟨y, hy⟩ := (Finset.mem_filter.mp h0A).2
      have hyNot : y ∉ A := (hA_lt_mem 0 y hy).2
      exact hyNot (hA_univ.symm ▸ Finset.mem_univ y)
  unfold unlabelledTwoLayerWeightSum
  change ∑ c ∈ (Finset.univ : Finset (TwoLayerIsoClass 3)), z ^ isoClassStrictRelCount c =
    1 + z + 2 * z ^ 2
  rw [huniv]
  rw [Finset.sum_insert (by simp [h01, h0V, h0L]),
    Finset.sum_insert (by simp [h1V, h1L]),
    Finset.sum_pair hVL]
  change z ^ strictRelCount poset3Empty +
    (z ^ strictRelCount poset3Link +
      (z ^ strictRelCount vPoset3 + z ^ strictRelCount lambdaPoset3)) = 1 + z + 2 * z ^ 2
  rw [strictRelCount_poset3Empty, strictRelCount_poset3Link, strictRelCount_vPoset3,
    strictRelCount_lambdaPoset3]
  ring

theorem labelled_div_factorial_ne_unlabelled_three_phase (θ : ℝ) :
    twoLayerWeightSum 3 (phaseWeight θ) / (Nat.factorial 3 : ℂ) ≠
      unlabelledTwoLayerWeightSum 3 (phaseWeight θ) := by
  rw [twoLayerWeightSum_three, unlabelledTwoLayerWeightSum_three]
  intro h
  have h6 : (Nat.factorial 3 : ℂ) = 6 := by norm_num
  rw [h6, div_eq_iff (by norm_num : (6 : ℂ) ≠ 0)] at h
  have hsq : phaseWeight θ ^ 2 = -(5 / 6 : ℂ) := by
    linear_combination -h / 6
  have hnorm1 : ‖phaseWeight θ‖ = 1 := by
    unfold phaseWeight
    have heq : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  have hnorm2 : ‖phaseWeight θ ^ 2‖ = 1 := by
    rw [norm_pow, hnorm1, one_pow]
  rw [hsq] at hnorm2
  have h56 : ‖-(5 / 6 : ℂ)‖ = (5 / 6 : ℝ) := by
    rw [norm_neg, show (5 / 6 : ℂ) = ((5 / 6 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real]
    norm_num
  rw [h56] at hnorm2
  norm_num at hnorm2

theorem twoLayerCount_small :
    ThreeLayer.twoLayerCount 0 = 1 ∧
    ThreeLayer.twoLayerCount 1 = 1 ∧
    ThreeLayer.twoLayerCount 2 = 3 ∧
    ThreeLayer.twoLayerCount 3 = 13 ∧
    ThreeLayer.twoLayerCount 4 = 87 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [twoLayerCount_eq_closedForm]; unfold twoLayerCountClosedForm; decide)

theorem witness_vPoset3_bdAction :
    ¬ ThreeLayer.HasThreeChain vPoset3 ∧
    strictRelCount vPoset3 = 2 ∧
    bdActionOfOrder vPoset3 2 2 = -1 ∧
    bdActionOfOrder vPoset3 4 3 = TwoLayerSuppression.bdCoeff4 := by
  have hno3 : ¬ ThreeLayer.HasThreeChain vPoset3 := by
    rintro ⟨x, y, w, hxy, hyw⟩
    rw [vPoset3_lt] at hxy hyw
    exact hxy.2 hyw.1
  refine ⟨hno3, strictRelCount_vPoset3, ?_, ?_⟩
  · rw [bdActionOfOrder_twoLayer_2d hno3 2, strictRelCount_vPoset3]
    push_cast
    ring
  · rw [bdActionOfOrder_twoLayer_4d hno3 3, strictRelCount_vPoset3]
    push_cast
    ring

private theorem phaseWeight_two_pi_div_three :
    phaseWeight (2 * Real.pi / 3) =
      -(1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [phaseWeight_eq_cos_sub_sin, cos_two_pi_div_three, sin_two_pi_div_three]
  push_cast
  ring

theorem witness_theta_two_pi_div_three_n3 :
    Real.cos (2 * Real.pi / 3) ≤ -(1 / 2 : ℝ) ∧
    twoLayerWeightSum 3 (phaseWeight (2 * Real.pi / 3)) = (-5 : ℂ) ∧
    twoLayerWeightSum 3 (phaseWeight (2 * Real.pi / 3)) ≠ 0 ∧
    ‖twoLayerWeightSum 3 (phaseWeight (2 * Real.pi / 3))‖ ≤ (3 : ℝ) ^ 3 := by
  have hcos : Real.cos (2 * Real.pi / 3) ≤ -(1 / 2 : ℝ) := by
    rw [cos_two_pi_div_three]
  have hval : twoLayerWeightSum 3 (phaseWeight (2 * Real.pi / 3)) = (-5 : ℂ) := by
    rw [twoLayerWeightSum_three, phaseWeight_two_pi_div_three]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.sub_re,
        Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
        sq, Complex.sub_im, Complex.neg_im, Complex.div_ofNat_im, Complex.mul_im]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    · simp only [Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_im, Complex.sub_im,
        Complex.neg_im, Complex.div_ofNat_im, Complex.ofReal_im, Complex.I_im,
        Complex.ofReal_re, Complex.I_re, Complex.re_ofNat, Complex.im_ofNat,
        sq, Complex.sub_re, Complex.neg_re, Complex.div_ofNat_re, Complex.mul_re]
      ring
  refine ⟨hcos, hval, ?_, ?_⟩
  · rw [hval]; norm_num
  · exact norm_twoLayerWeightSum_le_three_pow 3 hcos

theorem witness_theta_two_pi_div_three_n4 :
    Real.cos (2 * Real.pi / 3) ≤ -(1 / 2 : ℝ) ∧
    ‖twoLayerWeightSum 4 (phaseWeight (2 * Real.pi / 3))‖ ^ 2 = 279 ∧
    (16 : ℝ) < ‖twoLayerWeightSum 4 (phaseWeight (2 * Real.pi / 3))‖ ∧
    ‖twoLayerWeightSum 4 (phaseWeight (2 * Real.pi / 3))‖ ≤ (3 : ℝ) ^ 4 := by
  have hcos : Real.cos (2 * Real.pi / 3) ≤ -(1 / 2 : ℝ) := by
    rw [cos_two_pi_div_three]
  have hval : twoLayerWeightSum 4 (phaseWeight (2 * Real.pi / 3)) =
      (6 : ℂ) + ((9 * Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
    rw [twoLayerWeightSum_four]
    let w := phaseWeight (2 * Real.pi / 3)
    have hw : w = -(1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I :=
      phaseWeight_two_pi_div_three
    have hcube : w ^ 2 + w + 1 = 0 := by
      rw [hw]
      apply Complex.ext
      · simp only [sq, Complex.add_re, Complex.one_re, Complex.one_im, Complex.mul_re,
          Complex.sub_re, Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im, Complex.sub_im, Complex.neg_im, Complex.div_ofNat_im,
          Complex.mul_im, Complex.zero_re]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      · simp only [sq, Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_im,
          Complex.sub_im, Complex.neg_im, Complex.div_ofNat_im, Complex.ofReal_im, Complex.I_im,
          Complex.ofReal_re, Complex.I_re, Complex.sub_re, Complex.neg_re, Complex.div_ofNat_re,
          Complex.mul_re, Complex.zero_im]
        ring
    have hlin : 1 + 12 * w + 36 * w ^ 2 + 32 * w ^ 3 + 6 * w ^ 4 = -3 - 18 * w := by
      linear_combination (6 * w ^ 2 + 26 * w + 4) * hcube
    change 1 + 12 * w + 36 * w ^ 2 + 32 * w ^ 3 + 6 * w ^ 4 = _
    rw [hlin, hw]
    push_cast
    ring
  have hsq : ‖twoLayerWeightSum 4 (phaseWeight (2 * Real.pi / 3))‖ ^ 2 = 279 := by
    rw [hval, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.im_ofNat, Complex.mul_im]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  refine ⟨hcos, hsq, ?_, norm_twoLayerWeightSum_le_three_pow 4 hcos⟩
  have hnn : 0 ≤ ‖twoLayerWeightSum 4 (phaseWeight (2 * Real.pi / 3))‖ := norm_nonneg _
  nlinarith

theorem witness_theta_three_pi_div_four_n3 :
    2 * Real.pi / 3 ≤ 3 * Real.pi / 4 ∧
    3 * Real.pi / 4 ≤ 4 * Real.pi / 3 ∧
    Real.cos (3 * Real.pi / 4) < -(1 / 2 : ℝ) ∧
    ‖twoLayerWeightSum 3 (phaseWeight (3 * Real.pi / 4))‖ ^ 2 = 73 - 42 * Real.sqrt 2 ∧
    (3 : ℝ) < ‖twoLayerWeightSum 3 (phaseWeight (3 * Real.pi / 4))‖ ∧
    ‖twoLayerWeightSum 3 (phaseWeight (3 * Real.pi / 4))‖ ≤ (3 : ℝ) ^ 3 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlo : 2 * Real.pi / 3 ≤ 3 * Real.pi / 4 := by linarith
  have hhi : 3 * Real.pi / 4 ≤ 4 * Real.pi / 3 := by linarith
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hcos_lt : Real.cos (3 * Real.pi / 4) < -(1 / 2 : ℝ) := by
    rw [cos_three_pi_div_four]
    nlinarith
  have hw : phaseWeight (3 * Real.pi / 4) =
      -((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [phaseWeight_eq_cos_sub_sin, cos_three_pi_div_four, sin_three_pi_div_four]
    push_cast
    ring
  have hval : twoLayerWeightSum 3 (phaseWeight (3 * Real.pi / 4)) =
      ((1 - 3 * Real.sqrt 2 : ℝ) : ℂ) + ((6 - 3 * Real.sqrt 2 : ℝ) : ℂ) * Complex.I := by
    rw [twoLayerWeightSum_three, hw]
    apply Complex.ext
    · simp only [sq, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.sub_re,
        Complex.neg_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.sub_im, Complex.neg_im, Complex.mul_im]
      nlinarith
    · simp only [sq, Complex.add_im, Complex.one_im, Complex.mul_im, Complex.sub_im,
        Complex.neg_im, Complex.ofReal_im, Complex.I_im, Complex.ofReal_re, Complex.I_re,
        Complex.re_ofNat, Complex.im_ofNat, Complex.sub_re, Complex.neg_re, Complex.mul_re]
      nlinarith
  have hsq : ‖twoLayerWeightSum 3 (phaseWeight (3 * Real.pi / 4))‖ ^ 2 = 73 - 42 * Real.sqrt 2 := by
    rw [hval, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.mul_im]
    nlinarith
  refine ⟨hlo, hhi, hcos_lt, hsq, ?_, norm_twoLayerWeightSum_le_three_pow 3 hcos_lt.le⟩
  have hnn : 0 ≤ ‖twoLayerWeightSum 3 (phaseWeight (3 * Real.pi / 4))‖ := norm_nonneg _
  have hgt9 : (9 : ℝ) < 73 - 42 * Real.sqrt 2 := by nlinarith
  nlinarith

theorem witness_bd_2d_coupling :
    Real.cos (2 * (Real.pi / 3)) ≤ -(1 / 2 : ℝ) ∧
    ‖twoLayerOscillatingBDSum 3 2 2 (Real.pi / 3)‖ = 5 ∧
    ‖twoLayerOscillatingBDSum 3 2 2 (Real.pi / 3)‖ ≤ (3 : ℝ) ^ 3 ∧
    (0 : ℝ) < (ThreeLayer.twoLayerCount 8 : ℝ) ∧
    ‖twoLayerOscillatingBDSum 8 2 2 (Real.pi / 3)‖ / (ThreeLayer.twoLayerCount 8 : ℝ) < 1 / 9 := by
  have heq : 2 * (Real.pi / 3) = 2 * Real.pi / 3 := by ring
  have hcos : Real.cos (2 * (Real.pi / 3)) ≤ -(1 / 2 : ℝ) := by
    rw [heq, cos_two_pi_div_three]
  have h3 : ‖twoLayerOscillatingBDSum 3 2 2 (Real.pi / 3)‖ = 5 := by
    rw [norm_twoLayerOscillatingBDSum_2d, heq, witness_theta_two_pi_div_three_n3.2.1]
    norm_num
  have h8 := norm_twoLayerOscillatingBDSum_2d_div_count_le 8 2 hcos
  refine ⟨hcos, h3, by rw [h3]; norm_num, h8.1, ?_⟩
  exact lt_of_le_of_lt h8.2 (by norm_num)

theorem witness_bd_4d_coupling :
    Real.cos ((Real.pi * Real.sqrt 6 / 6) * TwoLayerSuppression.bdCoeff4) ≤ -(1 / 2 : ℝ) ∧
    ‖twoLayerOscillatingBDSum 3 4 3 (Real.pi * Real.sqrt 6 / 6)‖ = 5 ∧
    ‖twoLayerOscillatingBDSum 3 4 3 (Real.pi * Real.sqrt 6 / 6)‖ ≤ (3 : ℝ) ^ 3 ∧
    (0 : ℝ) < (ThreeLayer.twoLayerCount 8 : ℝ) ∧
    ‖twoLayerOscillatingBDSum 8 4 3 (Real.pi * Real.sqrt 6 / 6)‖ /
      (ThreeLayer.twoLayerCount 8 : ℝ) < 1 / 9 := by
  have h6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have heq : (Real.pi * Real.sqrt 6 / 6) * TwoLayerSuppression.bdCoeff4 = 2 * Real.pi / 3 := by
    unfold TwoLayerSuppression.bdCoeff4
    field_simp [h6]
    ring
  have hcos : Real.cos ((Real.pi * Real.sqrt 6 / 6) * TwoLayerSuppression.bdCoeff4) ≤
      -(1 / 2 : ℝ) := by
    rw [heq, cos_two_pi_div_three]
  have h3 : ‖twoLayerOscillatingBDSum 3 4 3 (Real.pi * Real.sqrt 6 / 6)‖ = 5 := by
    rw [norm_twoLayerOscillatingBDSum_4d, heq, witness_theta_two_pi_div_three_n3.2.1]
    norm_num
  have h8 := norm_twoLayerOscillatingBDSum_4d_div_count_le 8 3 hcos
  refine ⟨hcos, h3, by rw [h3]; norm_num, h8.1, ?_⟩
  exact lt_of_le_of_lt h8.2 (by norm_num)

theorem negative_control_theta_zero_exceeds_three_pow :
    -(1 / 2 : ℝ) < Real.cos 0 ∧
    (3 : ℝ) ^ 4 < ‖twoLayerWeightSum 4 (phaseWeight 0)‖ := by
  refine ⟨by rw [Real.cos_zero]; norm_num, ?_⟩
  have h0 : phaseWeight 0 = 1 := by
    unfold phaseWeight
    simp
  rw [h0, twoLayerWeightSum_four]
  norm_num

assert_no_sorry twoLayerWeightSum_eq_closedForm
assert_no_sorry twoLayerWeightSum_phase_eq_closedForm
assert_no_sorry twoLayerCount_eq_closedForm
assert_no_sorry norm_one_add_phaseWeight_sq
assert_no_sorry norm_one_add_phaseWeight_le_one_iff
assert_no_sorry cos_le_neg_half_of_mem_Icc
assert_no_sorry norm_twoLayerWeightSum_le_three_pow_of_norm_le_one
assert_no_sorry norm_twoLayerWeightSum_le_three_pow
assert_no_sorry two_pow_quarter_sq_le_twoLayerCount
assert_no_sorry norm_twoLayerWeightSum_div_count_le
assert_no_sorry three_pow_div_two_pow_quarter_sq_le
assert_no_sorry norm_twoLayerWeightSum_div_count_tendsto_zero
assert_no_sorry twoLayerWeightSum_neg_one
assert_no_sorry norm_twoLayerWeightSum_pi
assert_no_sorry twoLayerWeightSum_pi_ne_zero
assert_no_sorry intervalCount_zero_finCausalSet
assert_no_sorry bdActionOfOrder_twoLayer_2d
assert_no_sorry bdActionOfOrder_twoLayer_4d
assert_no_sorry twoLayerOscillatingBDSum_2d
assert_no_sorry twoLayerOscillatingBDSum_2d_closed_form
assert_no_sorry norm_twoLayerOscillatingBDSum_2d
assert_no_sorry norm_twoLayerOscillatingBDSum_2d_le
assert_no_sorry norm_twoLayerOscillatingBDSum_2d_div_count_le
assert_no_sorry norm_twoLayerOscillatingBDSum_2d_div_count_tendsto_zero
assert_no_sorry twoLayerOscillatingBDSum_4d
assert_no_sorry twoLayerOscillatingBDSum_4d_closed_form
assert_no_sorry norm_twoLayerOscillatingBDSum_4d
assert_no_sorry norm_twoLayerOscillatingBDSum_4d_le
assert_no_sorry norm_twoLayerOscillatingBDSum_4d_div_count_le
assert_no_sorry norm_twoLayerOscillatingBDSum_4d_div_count_tendsto_zero
assert_no_sorry unlabelledTwoLayerWeightSum_two
assert_no_sorry labelled_div_factorial_ne_unlabelled_two
assert_no_sorry unlabelledTwoLayerWeightSum_three
assert_no_sorry labelled_div_factorial_ne_unlabelled_three_phase
assert_no_sorry twoLayerWeightSum_zero
assert_no_sorry twoLayerWeightSum_one
assert_no_sorry twoLayerWeightSum_two
assert_no_sorry twoLayerWeightSum_three
assert_no_sorry twoLayerWeightSum_four
assert_no_sorry twoLayerCount_small
assert_no_sorry witness_vPoset3_bdAction
assert_no_sorry witness_theta_two_pi_div_three_n3
assert_no_sorry witness_theta_two_pi_div_three_n4
assert_no_sorry witness_theta_three_pi_div_four_n3
assert_no_sorry witness_bd_2d_coupling
assert_no_sorry witness_bd_4d_coupling
assert_no_sorry negative_control_theta_zero_exceeds_three_pow

assert_pure_kernel twoLayerWeightSum_eq_closedForm
assert_pure_kernel twoLayerWeightSum_phase_eq_closedForm
assert_pure_kernel twoLayerCount_eq_closedForm
assert_pure_kernel norm_one_add_phaseWeight_le_one_iff
assert_pure_kernel cos_le_neg_half_of_mem_Icc
assert_pure_kernel norm_twoLayerWeightSum_le_three_pow_of_norm_le_one
assert_pure_kernel norm_twoLayerWeightSum_le_three_pow
assert_pure_kernel two_pow_quarter_sq_le_twoLayerCount
assert_pure_kernel norm_twoLayerWeightSum_div_count_le
assert_pure_kernel three_pow_div_two_pow_quarter_sq_le
assert_pure_kernel norm_twoLayerWeightSum_div_count_tendsto_zero
assert_pure_kernel twoLayerWeightSum_neg_one
assert_pure_kernel norm_twoLayerWeightSum_pi
assert_pure_kernel twoLayerWeightSum_pi_ne_zero
assert_pure_kernel bdActionOfOrder_twoLayer_2d
assert_pure_kernel bdActionOfOrder_twoLayer_4d
assert_pure_kernel twoLayerOscillatingBDSum_2d_closed_form
assert_pure_kernel norm_twoLayerOscillatingBDSum_2d_le
assert_pure_kernel norm_twoLayerOscillatingBDSum_2d_div_count_le
assert_pure_kernel norm_twoLayerOscillatingBDSum_2d_div_count_tendsto_zero
assert_pure_kernel twoLayerOscillatingBDSum_4d_closed_form
assert_pure_kernel norm_twoLayerOscillatingBDSum_4d_le
assert_pure_kernel norm_twoLayerOscillatingBDSum_4d_div_count_le
assert_pure_kernel norm_twoLayerOscillatingBDSum_4d_div_count_tendsto_zero
assert_pure_kernel unlabelledTwoLayerWeightSum_two
assert_pure_kernel labelled_div_factorial_ne_unlabelled_two
assert_pure_kernel unlabelledTwoLayerWeightSum_three
assert_pure_kernel labelled_div_factorial_ne_unlabelled_three_phase
assert_pure_kernel twoLayerWeightSum_zero
assert_pure_kernel twoLayerWeightSum_one
assert_pure_kernel twoLayerWeightSum_two
assert_pure_kernel twoLayerWeightSum_three
assert_pure_kernel twoLayerWeightSum_four
assert_pure_kernel twoLayerCount_small
assert_pure_kernel witness_vPoset3_bdAction
assert_pure_kernel witness_theta_two_pi_div_three_n3
assert_pure_kernel witness_theta_two_pi_div_three_n4
assert_pure_kernel witness_theta_three_pi_div_four_n3
assert_pure_kernel witness_bd_2d_coupling
assert_pure_kernel witness_bd_4d_coupling
assert_pure_kernel negative_control_theta_zero_exceeds_three_pow

assert_statement_coupled mem_twoLayerOrders [twoLayerOrders, ThreeLayer.HasThreeChain]
assert_statement_coupled mem_twoLayerOrders_iff_isTwoLayer [twoLayerOrders, TwoLayerSuppression.IsTwoLayer]
assert_statement_coupled card_twoLayerOrders [twoLayerOrders, ThreeLayer.twoLayerCount]
assert_statement_coupled twoLayerWeightSum_eq_closedForm [twoLayerWeightSum, twoLayerClosedForm]
assert_statement_coupled twoLayerWeightSum_phase_eq_closedForm [twoLayerWeightSum, twoLayerClosedForm, phaseWeight]
assert_statement_coupled twoLayerCount_eq_closedForm [ThreeLayer.twoLayerCount, twoLayerCountClosedForm]
assert_statement_coupled norm_one_add_phaseWeight_le_one_iff [phaseWeight]
assert_statement_coupled cos_le_neg_half_of_mem_Icc [Real.cos, Real.pi]
assert_statement_coupled norm_twoLayerWeightSum_le_three_pow_of_norm_le_one [twoLayerWeightSum]
assert_statement_coupled norm_twoLayerWeightSum_le_three_pow [twoLayerWeightSum, phaseWeight]
assert_statement_coupled two_pow_quarter_sq_le_twoLayerCount [ThreeLayer.twoLayerCount]
assert_statement_coupled norm_twoLayerWeightSum_div_count_le [twoLayerWeightSum, phaseWeight, ThreeLayer.twoLayerCount]
assert_statement_coupled norm_twoLayerWeightSum_div_count_tendsto_zero [twoLayerOscillatingAvg, phaseWeight]
assert_statement_coupled twoLayerWeightSum_neg_one [twoLayerWeightSum]
assert_statement_coupled norm_twoLayerWeightSum_pi [twoLayerWeightSum, phaseWeight]
assert_statement_coupled intervalCount_zero_finCausalSet [TwoLayerSuppression.intervalCount, finCausalSet, strictRelCount, ThreeLayer.HasThreeChain]
assert_statement_coupled bdActionOfOrder_twoLayer_2d [bdActionOfOrder, strictRelCount, ThreeLayer.HasThreeChain]
assert_statement_coupled bdActionOfOrder_twoLayer_4d [bdActionOfOrder, TwoLayerSuppression.bdCoeff4, strictRelCount, ThreeLayer.HasThreeChain]
assert_statement_coupled twoLayerOscillatingBDSum_2d [twoLayerOscillatingBDSum, twoLayerWeightSum, phaseWeight]
assert_statement_coupled twoLayerOscillatingBDSum_2d_closed_form [twoLayerOscillatingBDSum, twoLayerClosedForm, phaseWeight]
assert_statement_coupled norm_twoLayerOscillatingBDSum_2d_le [twoLayerOscillatingBDSum]
assert_statement_coupled norm_twoLayerOscillatingBDSum_2d_div_count_le [twoLayerOscillatingBDSum, ThreeLayer.twoLayerCount]
assert_statement_coupled norm_twoLayerOscillatingBDSum_2d_div_count_tendsto_zero [twoLayerOscillatingBDAvg]
assert_statement_coupled twoLayerOscillatingBDSum_4d [twoLayerOscillatingBDSum, TwoLayerSuppression.bdCoeff4, twoLayerWeightSum, phaseWeight]
assert_statement_coupled twoLayerOscillatingBDSum_4d_closed_form [twoLayerOscillatingBDSum, TwoLayerSuppression.bdCoeff4, twoLayerClosedForm, phaseWeight]
assert_statement_coupled norm_twoLayerOscillatingBDSum_4d_le [twoLayerOscillatingBDSum, TwoLayerSuppression.bdCoeff4]
assert_statement_coupled norm_twoLayerOscillatingBDSum_4d_div_count_le [twoLayerOscillatingBDSum, TwoLayerSuppression.bdCoeff4, ThreeLayer.twoLayerCount]
assert_statement_coupled norm_twoLayerOscillatingBDSum_4d_div_count_tendsto_zero [twoLayerOscillatingBDAvg, TwoLayerSuppression.bdCoeff4]
assert_statement_coupled labelled_div_factorial_ne_unlabelled_two [twoLayerWeightSum, unlabelledTwoLayerWeightSum]
assert_statement_coupled labelled_div_factorial_ne_unlabelled_three_phase [twoLayerWeightSum, unlabelledTwoLayerWeightSum, phaseWeight]
assert_statement_coupled witness_vPoset3_bdAction [vPoset3, ThreeLayer.HasThreeChain, strictRelCount, bdActionOfOrder, TwoLayerSuppression.bdCoeff4]
assert_statement_coupled witness_theta_two_pi_div_three_n3 [twoLayerWeightSum, phaseWeight]
assert_statement_coupled witness_theta_two_pi_div_three_n4 [twoLayerWeightSum, phaseWeight]
assert_statement_coupled witness_theta_three_pi_div_four_n3 [twoLayerWeightSum, phaseWeight]
assert_statement_coupled witness_bd_2d_coupling [twoLayerOscillatingBDSum, ThreeLayer.twoLayerCount]
assert_statement_coupled witness_bd_4d_coupling [twoLayerOscillatingBDSum, TwoLayerSuppression.bdCoeff4, ThreeLayer.twoLayerCount]
assert_statement_coupled negative_control_theta_zero_exceeds_three_pow [twoLayerWeightSum, phaseWeight]

end PhysProof.Pregeometry.TwoLayerOscillatingSum
