import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Topology.MetricSpace.Kuratowski
import PhysProof.Physics.Gravity.BentSlices

/-! Exact Entropy in One Dimension — Finite, non-negative, strongly subadditive entropy, equal for bent slices and all frames, depends only on the number of separated intervals. Shared information is zero if it fades. Casini (2004). -/

open Set PhysProof.Gravity.BentSlices

noncomputable section

namespace PhysProof.Gravity.ExactEntropyOneDimension

def slice (τ : ℝ → ℝ) (X : Set ℝ) : Set (ℝ × ℝ) := (fun x => (τ x, x)) '' X

def boosted (η : ℝ) (e : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cosh η * e.1 + Real.sinh η * e.2, Real.sinh η * e.1 + Real.cosh η * e.2)

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure IsRegion (X : Set ℝ) : Prop where
  isOpen : IsOpen X
  isBounded : Bornology.IsBounded X
  finite_frontier : (frontier X).Finite

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure IsExactEntropy (S : Set (ℝ × ℝ) → ℝ) : Prop where
  nonneg : ∀ A, 0 ≤ S A
  strongSubadditive : ∀ (τ : ℝ → ℝ) (v : ℝ), v < 1 → SlowerThanLight v τ →
    ∀ X Y, IsRegion X → IsRegion Y →
      S (slice τ (X ∪ Y)) + S (slice τ (X ∩ Y)) ≤ S (slice τ X) + S (slice τ Y)
  bending : ∀ (τ σ : ℝ → ℝ) (v : ℝ), v < 1 → SlowerThanLight v τ → SlowerThanLight v σ →
    ∀ X, IsRegion X → EqOn τ σ (frontier X) → S (slice τ X) = S (slice σ X)
  shift : ∀ a A, S ((· + a) '' A) = S A
  boost : ∀ η A, S (boosted η '' A) = S A

def Before (p q : ℝ × ℝ) : Prop := |q.1 - p.1| < q.2 - p.2

theorem Before.trans {p q r : ℝ × ℝ} (h : Before p q) (h' : Before q r) : Before p r := by
  unfold Before at *
  have := abs_sub_le r.1 q.1 p.1
  linarith

local instance : IsTrans (ℝ × ℝ) Before := ⟨fun _ _ _ => Before.trans⟩

theorem Before.lt {p q : ℝ × ℝ} (h : Before p q) : p.2 < q.2 := by
  have := (abs_nonneg _).trans_lt h
  linarith

theorem exists_common_speed (l : List (ℝ × ℝ)) (h : l.Pairwise Before) :
    ∃ v : ℝ, 0 ≤ v ∧ v < 1 ∧ ∀ p ∈ l, ∀ q ∈ l, |p.1 - q.1| ≤ v * |p.2 - q.2| := by
  have hsymm : Std.Symm fun p q : ℝ × ℝ => |p.1 - q.1| < |p.2 - q.2| :=
    ⟨fun p q h => by rwa [abs_sub_comm, abs_sub_comm q.2]⟩
  have hpair : ∀ p ∈ l, ∀ q ∈ l, |p.1 - q.1| < |p.2 - q.2| ∨ p = q := fun p hp q hq => by
    by_cases hpq : p = q
    · exact Or.inr hpq
    · refine Or.inl ((h.imp fun {p q} h => ?_).forall (R := fun p q : ℝ × ℝ =>
        |p.1 - q.1| < |p.2 - q.2|) hp hq hpq)
      rw [abs_sub_comm, abs_sub_comm p.2]
      exact h.trans_le (le_abs_self _)
  let F : Finset ℝ :=
    insert 0 ((l.toFinset ×ˢ l.toFinset).image fun r => |r.1.1 - r.2.1| / |r.1.2 - r.2.2|)
  have hF : F.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  refine ⟨F.max' hF, F.le_max' 0 (Finset.mem_insert_self _ _), ?_, fun p hp q hq => ?_⟩
  · rw [Finset.max'_lt_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact one_pos
    · obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hy
      simp only [Finset.mem_product, List.mem_toFinset] at hpq
      rcases hpair p hpq.1 q hpq.2 with h | rfl
      · exact (div_lt_one ((abs_nonneg _).trans_lt h)).mpr h
      · simp
  · rcases hpair p hp q hq with h | rfl
    · rw [← div_le_iff₀ ((abs_nonneg _).trans_lt h)]
      refine F.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(p, q), ?_, rfl⟩))
      simp [hp, hq]
    · simp

theorem exists_slice_through (l : List (ℝ × ℝ)) (h : l.Pairwise Before) :
    ∃ (v : ℝ) (τ : ℝ → ℝ), v < 1 ∧ SlowerThanLight v τ ∧ ∀ p ∈ l, τ p.2 = p.1 := by
  classical
  obtain ⟨v, hv0, hv1, hv⟩ := exists_common_speed l h
  let f : ℝ → ℝ := fun x => if h : ∃ p ∈ l, p.2 = x then h.choose.1 else 0
  have hf : ∀ p ∈ l, f p.2 = p.1 := fun p hp => by
    have hex : ∃ q ∈ l, q.2 = p.2 := ⟨p, hp, rfl⟩
    have h1 := hv _ hex.choose_spec.1 p hp
    rw [hex.choose_spec.2, sub_self, abs_zero, mul_zero] at h1
    simp only [f, dite_eq_left hex]
    linarith [abs_nonpos_iff.mp h1]
  have hL : LipschitzOnWith v.toNNReal f {x | ∃ p ∈ l, p.2 = x} := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    rw [hf p hp, hf q hq, Real.dist_eq, Real.dist_eq, Real.coe_toNNReal v hv0]
    exact hv p hp q hq
  obtain ⟨g, hg, hfg⟩ := hL.extend_real
  refine ⟨v, g, hv1, fun x y => ?_, fun p hp => ?_⟩
  · have := hg.dist_le_mul x y
    rwa [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal v hv0] at this
  · rw [← hfg ⟨p, hp, rfl⟩, hf p hp]

theorem isRegion_Ioo (a b : ℝ) : IsRegion (Ioo a b) where
  isOpen := isOpen_Ioo
  isBounded := Metric.isBounded_Ioo a b
  finite_frontier := by
    rcases lt_or_ge a b with h | h
    · rw [frontier_Ioo h]
      exact (Set.finite_singleton b).insert a
    · simp [Ioo_eq_empty_of_le h]

theorem IsRegion.union {X Y : Set ℝ} (hX : IsRegion X) (hY : IsRegion Y) : IsRegion (X ∪ Y) where
  isOpen := hX.isOpen.union hY.isOpen
  isBounded := hX.isBounded.union hY.isBounded
  finite_frontier := (hX.finite_frontier.union hY.finite_frontier).subset
    ((frontier_union_subset X Y).trans (union_subset_union inter_subset_left inter_subset_right))

theorem frontier_union_subset_union (X Y : Set ℝ) :
    frontier (X ∪ Y) ⊆ frontier X ∪ frontier Y :=
  (frontier_union_subset X Y).trans (union_subset_union inter_subset_left inter_subset_right)

theorem constant_of_concave {f : ℝ → ℝ} (h0 : ∀ x, 0 ≤ f x)
    (h : ∀ l L r, 0 < l → l < L → l * L < r ^ 2 → r ≤ (l + L) / 2 → 0 < r →
      f L + f l ≤ 2 * f r) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : f a = f b := by
  have hmono : ∀ a b, 0 < a → a < b → f a ≤ f b := by
    intro a b ha hab
    by_contra hlt
    push Not at hlt
    have hn : ∀ n : ℕ, f (a + n * (b - a)) + n * (f a - f b) ≤ f a ∧
        f (a + (n + 1) * (b - a)) + (f a - f b) ≤ f (a + n * (b - a)) := by
      intro n
      induction n with
      | zero => constructor <;> simp
      | succ n ih =>
        have hd : 0 < b - a := sub_pos.mpr hab
        have h1 := h (a + n * (b - a)) (a + (n + 2) * (b - a)) (a + (n + 1) * (b - a))
          (by positivity) (by nlinarith) (by nlinarith) (by linarith) (by positivity)
        push_cast
        have e : (n : ℝ) + 1 + 1 = n + 2 := by ring
        rw [e]
        constructor
        · linarith [ih.1, ih.2]
        · linarith [ih.2]
    obtain ⟨n, hN⟩ := exists_nat_gt (f a / (f a - f b))
    rw [div_lt_iff₀ (by linarith)] at hN
    linarith [(hn n).1, h0 (a + n * (b - a))]
  have hanti : ∀ a b, 0 < a → a < b → f b ≤ f a := by
    intro a b ha hab
    by_contra hlt
    push Not at hlt
    have hn : ∀ n : ℕ, ∃ x y, 0 < y ∧ y < x ∧ f y + (f b - f a) ≤ f x ∧
        f y + n * (f b - f a) ≤ f a := by
      intro n
      induction n with
      | zero => exact ⟨b, a, ha, hab, by linarith, by simp⟩
      | succ n ih =>
        obtain ⟨x, y, hy, hyx, h1, h2⟩ := ih
        have hx := hy.trans hyx
        have h3 : max 0 (2 * y - x) < y ^ 2 / x := max_lt (by positivity) (by
          rw [lt_div_iff₀ hx]
          nlinarith [mul_pos (sub_pos.mpr hyx) (sub_pos.mpr hyx)])
        obtain ⟨z, hz1, hz2⟩ := exists_between h3
        rw [max_lt_iff] at hz1
        rw [lt_div_iff₀ hx] at hz2
        have hzy : z < y := by nlinarith
        have h4 := h z x y hz1.1 (hzy.trans hyx) hz2 (by linarith [hz1.2]) hy
        refine ⟨y, z, hz1.1, hzy, by linarith, ?_⟩
        push_cast
        linarith
    obtain ⟨n, hN⟩ := exists_nat_gt (f a / (f b - f a))
    rw [div_lt_iff₀ (by linarith)] at hN
    obtain ⟨x, y, -, -, -, h2⟩ := hn n
    linarith [h0 y]
  rcases lt_trichotomy a b with h | rfl | h
  · exact le_antisymm (hmono a b ha h) (hanti a b ha h)
  · rfl
  · exact le_antisymm (hanti b a hb h) (hmono b a hb h)

section Straight

variable {S : Set (ℝ × ℝ) → ℝ} (hS : IsExactEntropy S)
include hS

theorem IsExactEntropy.congr {τ σ : ℝ → ℝ} {v w : ℝ} (hv : v < 1) (hτ : SlowerThanLight v τ)
    (hw : w < 1) (hσ : SlowerThanLight w σ) {X : Set ℝ} (hX : IsRegion X)
    (h : EqOn τ σ (frontier X)) : S (slice τ X) = S (slice σ X) :=
  hS.bending τ σ (max v w) (max_lt hv hw)
    (fun x y => (hτ x y).trans (mul_le_mul_of_nonneg_right (le_max_left v w) (norm_nonneg _)))
    (fun x y => (hσ x y).trans (mul_le_mul_of_nonneg_right (le_max_right v w) (norm_nonneg _)))
    X hX h

theorem IsExactEntropy.straight {m : ℝ} (hm : |m| < 1) (hm2 : 0 < 1 - m ^ 2) (t₀ x₀ : ℝ)
    (X : Set ℝ) : S (slice (fun x => t₀ + m * (x - x₀)) X) =
      S (slice 0 ((fun x => (x - x₀) * √(1 - m ^ 2)) '' X)) := by
  have hr := Real.sqrt_pos.mpr hm2
  have hr2 := Real.sq_sqrt hm2.le
  rw [← hS.shift (-t₀, -x₀) (slice (fun x => t₀ + m * (x - x₀)) X),
    ← hS.boost (-Real.artanh m)]
  congr 1
  simp only [slice, image_image]
  refine image_congr fun x _ => ?_
  have hmem : m ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hm
  simp only [boosted, Real.cosh_neg, Real.sinh_neg, Real.cosh_artanh hmem, Real.sinh_artanh hmem,
    Prod.fst_add, Prod.snd_add, Pi.zero_apply, Prod.mk.injEq]
  constructor
  · field_simp
    ring
  · field_simp
    rw [hr2]
    ring

end Straight

theorem slowerThanLight_line {m : ℝ} (t₀ x₀ : ℝ) :
    SlowerThanLight |m| fun x : ℝ => t₀ + m * (x - x₀) := fun x y => by
  rw [show t₀ + m * (x - x₀) - (t₀ + m * (y - x₀)) = m * (x - y) by ring, abs_mul,
    Real.norm_eq_abs]

theorem image_scale_Ioo {r : ℝ} (hr : 0 < r) (x₀ a b : ℝ) :
    (fun x => (x - x₀) * r) '' Ioo a b = Ioo ((a - x₀) * r) ((b - x₀) * r) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨mul_lt_mul_of_pos_right (sub_lt_sub_right hx.1 _) hr,
      mul_lt_mul_of_pos_right (sub_lt_sub_right hx.2 _) hr⟩
  · rintro ⟨h1, h2⟩
    refine ⟨y / r + x₀, ⟨?_, ?_⟩, by field_simp; ring⟩
    · rw [← sub_lt_iff_lt_add, lt_div_iff₀ hr]
      exact h1
    · rw [← lt_sub_iff_add_lt, div_lt_iff₀ hr]
      exact h2

theorem abs_slope_lt_one {τ : ℝ → ℝ} {v b c : ℝ} (hv : v < 1) (hτ : SlowerThanLight v τ)
    (hbc : b < c) : |(τ c - τ b) / (c - b)| < 1 := by
  have h := hτ c b
  have h0 : 0 < c - b := sub_pos.mpr hbc
  rw [Real.norm_eq_abs, abs_of_pos h0] at h
  rw [abs_div, abs_of_pos h0, div_lt_one h0]
  nlinarith

theorem eq_scaled {b c t L : ℝ} (hbc : b < c) (hL : 0 < L) (h : L ^ 2 = (c - b) ^ 2 - t ^ 2) :
    (c - b) * √(1 - (t / (c - b)) ^ 2) = L := by
  have h0 : 0 < c - b := sub_pos.mpr hbc
  have h1 : 1 - (t / (c - b)) ^ 2 = L ^ 2 / (c - b) ^ 2 := by
    rw [h]
    field_simp
  rw [h1, Real.sqrt_div (sq_nonneg L), Real.sqrt_sq hL.le, Real.sqrt_sq h0.le]
  field_simp

theorem pairwise_of_chain {l : List (ℝ × ℝ)} (h : l.IsChain Before) : l.Pairwise Before :=
  List.isChain_iff_pairwise.mp h

theorem before_of_slowerThanLight {τ : ℝ → ℝ} {v a b : ℝ} (hv : v < 1)
    (hτ : SlowerThanLight v τ) (hab : a < b) : Before (τ a, a) (τ b, b) := by
  have h := hτ b a
  have h0 : 0 < b - a := sub_pos.mpr hab
  rw [Real.norm_eq_abs, abs_of_pos h0] at h
  exact h.trans_lt (mul_lt_of_lt_one_left h0 hv)

section OneInterval

variable {S : Set (ℝ × ℝ) → ℝ} (hS : IsExactEntropy S)
include hS

theorem IsExactEntropy.interval_eq {τ : ℝ → ℝ} {v a b L : ℝ} (hv : v < 1)
    (hτ : SlowerThanLight v τ) (hab : a < b) (hL : 0 < L)
    (h : L ^ 2 = (b - a) ^ 2 - (τ b - τ a) ^ 2) :
    S (slice τ (Ioo a b)) = S (slice 0 (Ioo 0 L)) := by
  have hm := abs_slope_lt_one hv hτ hab
  rw [hS.congr hv hτ hm (slowerThanLight_line (τ a) a) (isRegion_Ioo a b) ?_,
    hS.straight hm (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hm)), image_scale_Ioo, sub_self, zero_mul, eq_scaled hab hL h]
  · exact Real.sqrt_pos.mpr (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hm))
  · rw [frontier_Ioo hab]
    have h0 : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    rintro x (rfl | rfl)
    · simp
    · simp only []
      field_simp
      ring

theorem IsExactEntropy.interval_concave (l L r : ℝ) (hl : 0 < l) (hlL : l < L)
    (h : l * L < r ^ 2) (hr : r ≤ (l + L) / 2) (hr0 : 0 < r) :
    S (slice 0 (Ioo 0 L)) + S (slice 0 (Ioo 0 l)) ≤ 2 * S (slice 0 (Ioo 0 r)) := by
  set T := √(((l + L) / 2) ^ 2 - r ^ 2) with hT
  have hT2 : T ^ 2 = ((l + L) / 2) ^ 2 - r ^ 2 := Real.sq_sqrt (by nlinarith)
  have hT0 : 0 ≤ T := Real.sqrt_nonneg _
  have hTlt : T < (L - l) / 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
    rw [hT2]
    nlinarith
  obtain ⟨v, τ, hv, hτ, hval⟩ := exists_slice_through
    [(T, -(L / 2)), (0, -(l / 2)), (0, l / 2), (T, L / 2)] (pairwise_of_chain (by
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, Before, sub_zero,
        zero_sub, abs_neg, abs_of_nonneg hT0, sub_self, abs_zero]
      refine ⟨by linarith, by linarith, by linarith⟩))
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hval
  obtain ⟨h1, h2, h3, h4⟩ := hval
  have hssa := hS.strongSubadditive τ v hv hτ (Ioo (-(L / 2)) (l / 2)) (Ioo (-(l / 2)) (L / 2))
    (isRegion_Ioo _ _) (isRegion_Ioo _ _)
  rw [Ioo_union_Ioo' (by linarith) (by linarith), Ioo_inter_Ioo,
    min_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
    min_eq_left (by linarith)] at hssa
  rw [hS.interval_eq (L := L) hv hτ (by linarith) (by linarith) (by rw [h1, h4]; ring),
    hS.interval_eq (L := l) hv hτ (by linarith) hl (by rw [h2, h3]; ring),
    hS.interval_eq (L := r) hv hτ (by linarith) hr0 (by rw [h1, h3]; nlinarith),
    hS.interval_eq (L := r) hv hτ (by linarith) hr0 (by rw [h2, h4]; nlinarith)] at hssa
  linarith

theorem IsExactEntropy.interval_const {τ : ℝ → ℝ} {v a b : ℝ} (hv : v < 1)
    (hτ : SlowerThanLight v τ) (hab : a < b) :
    S (slice τ (Ioo a b)) = S (slice 0 (Ioo 0 1)) := by
  have h0 := before_of_slowerThanLight hv hτ hab
  have h1 : 0 < (b - a) ^ 2 - (τ b - τ a) ^ 2 := by
    have := sq_lt_sq' (by linarith [(abs_lt.mp h0).1]) (abs_lt.mp h0).2
    simp only [] at this
    linarith
  rw [hS.interval_eq (L := √((b - a) ^ 2 - (τ b - τ a) ^ 2)) hv hτ hab (Real.sqrt_pos.mpr h1)
    (Real.sq_sqrt h1.le)]
  exact constant_of_concave (f := fun L => S (slice 0 (Ioo 0 L))) (fun _ => hS.nonneg _)
    hS.interval_concave (Real.sqrt_pos.mpr h1) one_pos

end OneInterval

section TwoIntervals

variable {S : Set (ℝ × ℝ) → ℝ} (hS : IsExactEntropy S)
include hS

theorem IsExactEntropy.outer_grow {τ : ℝ → ℝ} {v a' a b c d d' : ℝ} (hv : v < 1)
    (hτ : SlowerThanLight v τ) (h1 : a' < a) (h2 : a < b) (h3 : b < c) (h4 : c < d)
    (h5 : d < d') : S (slice τ (Ioo a' b ∪ Ioo c d')) ≤ S (slice τ (Ioo a b ∪ Ioo c d)) := by
  have hleft := hS.strongSubadditive τ v hv hτ (Ioo a b ∪ Ioo c d) (Ioo a' ((a + b) / 2))
    ((isRegion_Ioo _ _).union (isRegion_Ioo _ _)) (isRegion_Ioo _ _)
  have hright := hS.strongSubadditive τ v hv hτ (Ioo a' b ∪ Ioo c d) (Ioo ((c + d) / 2) d')
    ((isRegion_Ioo _ _).union (isRegion_Ioo _ _)) (isRegion_Ioo _ _)
  have e1 : Ioo a b ∪ Ioo c d ∪ Ioo a' ((a + b) / 2) = Ioo a' b ∪ Ioo c d := by
    ext x; simp only [mem_union, mem_Ioo]; grind
  have e2 : (Ioo a b ∪ Ioo c d) ∩ Ioo a' ((a + b) / 2) = Ioo a ((a + b) / 2) := by
    ext x; simp only [mem_union, mem_inter_iff, mem_Ioo]; grind
  have e3 : Ioo a' b ∪ Ioo c d ∪ Ioo ((c + d) / 2) d' = Ioo a' b ∪ Ioo c d' := by
    ext x; simp only [mem_union, mem_Ioo]; grind
  have e4 : (Ioo a' b ∪ Ioo c d) ∩ Ioo ((c + d) / 2) d' = Ioo ((c + d) / 2) d := by
    ext x; simp only [mem_union, mem_inter_iff, mem_Ioo]; grind
  rw [e1, e2, hS.interval_const hv hτ (by linarith), hS.interval_const hv hτ (by linarith)] at hleft
  rw [e3, e4, hS.interval_const hv hτ (by linarith),
    hS.interval_const hv hτ (by linarith)] at hright
  linarith

theorem IsExactEntropy.outer_shrink {τ : ℝ → ℝ} {v a' a b c d d' : ℝ} (hv : v < 1)
    (hτ : SlowerThanLight v τ) (h1 : a' < a) (h2 : a < b) (h3 : b < c) (h4 : c < d)
    (h5 : d < d') : S (slice τ (Ioo a b ∪ Ioo c d)) ≤ S (slice τ (Ioo a' b ∪ Ioo c d')) := by
  have h := hS.strongSubadditive τ v hv hτ (Ioo a' b ∪ Ioo c d') (Ioo a d)
    ((isRegion_Ioo _ _).union (isRegion_Ioo _ _)) (isRegion_Ioo _ _)
  have e1 : Ioo a' b ∪ Ioo c d' ∪ Ioo a d = Ioo a' d' := by
    ext x; simp only [mem_union, mem_Ioo]; grind
  have e2 : (Ioo a' b ∪ Ioo c d') ∩ Ioo a d = Ioo a b ∪ Ioo c d := by
    ext x; simp only [mem_union, mem_inter_iff, mem_Ioo]; grind
  rw [e1, e2, hS.interval_const hv hτ (by linarith), hS.interval_const hv hτ (by linarith)] at h
  linarith

theorem IsExactEntropy.outer_free {τ : ℝ → ℝ} {v a a' b c d d' : ℝ} (hv : v < 1)
    (hτ : SlowerThanLight v τ) (h1 : a < b) (h1' : a' < b) (h3 : b < c) (h4 : c < d)
    (h4' : c < d') : S (slice τ (Ioo a b ∪ Ioo c d)) = S (slice τ (Ioo a' b ∪ Ioo c d')) := by
  have key : ∀ {a d A D}, A < a → a < b → c < d → d < D →
      S (slice τ (Ioo a b ∪ Ioo c d)) = S (slice τ (Ioo A b ∪ Ioo c D)) := fun h1 h2 h4 h5 =>
    le_antisymm (hS.outer_shrink hv hτ h1 h2 h3 h4 h5) (hS.outer_grow hv hτ h1 h2 h3 h4 h5)
  rw [key (A := min a a' - 1) (D := max d d' + 1) (by linarith [min_le_left a a']) h1 h4
      (by linarith [le_max_left d d']),
    key (A := min a a' - 1) (D := max d d' + 1) (by linarith [min_le_right a a']) h1' h4'
      (by linarith [le_max_right d d'])]

theorem IsExactEntropy.gap_eq {τ : ℝ → ℝ} {v a b c d L : ℝ} (hv : v < 1)
    (hτ : SlowerThanLight v τ) (hab : a < b) (hbc : b < c) (hcd : c < d) (hL : 0 < L)
    (h : L ^ 2 = (c - b) ^ 2 - (τ c - τ b) ^ 2) :
    S (slice τ (Ioo a b ∪ Ioo c d)) = S (slice 0 (Ioo (-1) 0 ∪ Ioo L (L + 1))) := by
  set m := (τ c - τ b) / (c - b) with hmdef
  have hm : |m| < 1 := abs_slope_lt_one hv hτ hbc
  have h1m : 0 < 1 - |m| := sub_pos.mpr hm
  set σ : ℝ → ℝ := fun x => τ b + m * (x - b) with hσdef
  have hσ : SlowerThanLight |m| σ := slowerThanLight_line (τ b) b
  have hσb : σ b = τ b := by simp [hσdef]
  have hσc : σ c = τ c := by
    have h0 : c - b ≠ 0 := (sub_pos.mpr hbc).ne'
    simp only [hσdef, hmdef]
    field_simp
    ring
  obtain ⟨A, hA, hAa⟩ : ∃ A < a, Before (σ A, A) (τ a, a) := by
    refine ⟨b - (2 * (b - a) / (1 - |m|) + 1), ?_, ?_⟩
    · have h2 : 2 * (b - a) ≤ 2 * (b - a) / (1 - |m|) := by
        rw [le_div_iff₀ h1m]
        nlinarith [abs_nonneg m]
      linarith
    · set R := 2 * (b - a) / (1 - |m|) + 1 with hR
      have h2 : R * (1 - |m|) = 2 * (b - a) + (1 - |m|) := by
        rw [hR]
        field_simp
      have h3 := before_of_slowerThanLight hv hτ hab
      have h4 := hσ (b - R) b
      have h5 : 0 < R := by
        rw [hR]
        have := sub_pos.mpr hab
        positivity
      rw [hσb, sub_sub_cancel_left, norm_neg, Real.norm_eq_abs, abs_of_pos h5] at h4
      unfold Before at h3 ⊢
      simp only [] at h3 ⊢
      have h6 := abs_le.mp h4
      have h7 := abs_lt.mp h3
      rw [abs_lt]
      constructor <;> nlinarith
  obtain ⟨D, hD, hDd⟩ : ∃ D > d, Before (τ d, d) (σ D, D) := by
    refine ⟨c + (2 * (d - c) / (1 - |m|) + 1), ?_, ?_⟩
    · have h2 : 2 * (d - c) ≤ 2 * (d - c) / (1 - |m|) := by
        rw [le_div_iff₀ h1m]
        nlinarith [abs_nonneg m]
      linarith
    · set R := 2 * (d - c) / (1 - |m|) + 1 with hR
      have h2 : R * (1 - |m|) = 2 * (d - c) + (1 - |m|) := by
        rw [hR]
        field_simp
      have h3 := before_of_slowerThanLight hv hτ hcd
      have h4 := hσ (c + R) c
      have h5 : 0 < R := by
        rw [hR]
        have := sub_pos.mpr hcd
        positivity
      rw [hσc, add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos h5] at h4
      unfold Before at h3 ⊢
      simp only [] at h3 ⊢
      have h6 := abs_le.mp h4
      have h7 := abs_lt.mp h3
      rw [abs_lt]
      constructor <;> nlinarith
  obtain ⟨w, ρ, hw, hρ, hval⟩ := exists_slice_through
    [(σ A, A), (τ a, a), (τ b, b), (τ c, c), (τ d, d), (σ D, D)] (pairwise_of_chain (by
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨hAa, before_of_slowerThanLight hv hτ hab, before_of_slowerThanLight hv hτ hbc,
        before_of_slowerThanLight hv hτ hcd, hDd⟩))
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hval
  obtain ⟨hρA, hρa, hρb, hρc, hρd, hρD⟩ := hval
  have hreg : ∀ a b c d : ℝ, IsRegion (Ioo a b ∪ Ioo c d) := fun a b c d =>
    (isRegion_Ioo _ _).union (isRegion_Ioo _ _)
  have hfr : ∀ {a b c d : ℝ}, a < b → c < d → ∀ x ∈ frontier (Ioo a b ∪ Ioo c d),
      x = a ∨ x = b ∨ x = c ∨ x = d := fun h1 h2 x hx => by
    have := frontier_union_subset_union _ _ hx
    rw [frontier_Ioo h1, frontier_Ioo h2] at this
    simp only [mem_union, mem_insert_iff, mem_singleton_iff] at this
    tauto
  have hm1 : 0 < 1 - m ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hm)
  have hm2 : 0 < √(1 - m ^ 2) := Real.sqrt_pos.mpr hm1
  calc S (slice τ (Ioo a b ∪ Ioo c d))
      = S (slice ρ (Ioo a b ∪ Ioo c d)) := hS.congr hv hτ hw hρ (hreg _ _ _ _) fun x hx => by
        rcases hfr hab hcd x hx with rfl | rfl | rfl | rfl
        exacts [hρa.symm, hρb.symm, hρc.symm, hρd.symm]
    _ = S (slice ρ (Ioo A b ∪ Ioo c D)) :=
        hS.outer_free hw hρ hab (hA.trans hab) hbc hcd (hcd.trans hD)
    _ = S (slice σ (Ioo A b ∪ Ioo c D)) := hS.congr hw hρ hm hσ (hreg _ _ _ _) fun x hx => by
        rcases hfr (hA.trans hab) (hcd.trans hD) x hx with rfl | rfl | rfl | rfl
        exacts [hρA, hρb.trans hσb.symm, hρc.trans hσc.symm, hρD]
    _ = S (slice 0 (Ioo ((A - b) * √(1 - m ^ 2)) 0 ∪ Ioo L ((D - b) * √(1 - m ^ 2)))) := by
        rw [hS.straight hm hm1, image_union, image_scale_Ioo hm2, image_scale_Ioo hm2, sub_self,
          zero_mul, hmdef, eq_scaled hbc hL h]
    _ = S (slice 0 (Ioo (-1) 0 ∪ Ioo L (L + 1))) := by
        have h0 : SlowerThanLight 0 (0 : ℝ → ℝ) := fun x y => by simp
        refine hS.outer_free zero_lt_one h0 ?_ (by linarith) hL ?_ (by linarith)
        · exact mul_neg_of_neg_of_pos (by linarith) hm2
        · rw [← eq_scaled hbc hL h]
          exact mul_lt_mul_of_pos_right (by linarith) hm2

theorem IsExactEntropy.gap_concave (l L r : ℝ) (hl : 0 < l) (hlL : l < L)
    (h : l * L < r ^ 2) (hr : r ≤ (l + L) / 2) (hr0 : 0 < r) :
    S (slice 0 (Ioo (-1) 0 ∪ Ioo L (L + 1))) + S (slice 0 (Ioo (-1) 0 ∪ Ioo l (l + 1))) ≤
      2 * S (slice 0 (Ioo (-1) 0 ∪ Ioo r (r + 1))) := by
  set T := √(((l + L) / 2) ^ 2 - r ^ 2) with hT
  have hT2 : T ^ 2 = ((l + L) / 2) ^ 2 - r ^ 2 := Real.sq_sqrt (by nlinarith)
  have hT0 : 0 ≤ T := Real.sqrt_nonneg _
  have hTlt : T < (L - l) / 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
    rw [hT2]
    nlinarith
  obtain ⟨v, τ, hv, hτ, hval⟩ := exists_slice_through
    [(T, -(L / 2)), (0, -(l / 2)), (0, l / 2), (T, L / 2)] (pairwise_of_chain (by
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, Before, sub_zero,
        zero_sub, abs_neg, abs_of_nonneg hT0, sub_self, abs_zero]
      refine ⟨by linarith, by linarith, by linarith⟩))
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hval
  obtain ⟨h1, h2, h3, h4⟩ := hval
  have hssa := hS.strongSubadditive τ v hv hτ
    (Ioo (-(L / 2) - 1) (-(L / 2)) ∪ Ioo (l / 2) (L / 2 + 1))
    (Ioo (-(L / 2) - 1) (-(l / 2)) ∪ Ioo (L / 2) (L / 2 + 1))
    ((isRegion_Ioo _ _).union (isRegion_Ioo _ _)) ((isRegion_Ioo _ _).union (isRegion_Ioo _ _))
  have e1 : Ioo (-(L / 2) - 1) (-(L / 2)) ∪ Ioo (l / 2) (L / 2 + 1) ∪
      (Ioo (-(L / 2) - 1) (-(l / 2)) ∪ Ioo (L / 2) (L / 2 + 1)) =
      Ioo (-(L / 2) - 1) (-(l / 2)) ∪ Ioo (l / 2) (L / 2 + 1) := by
    ext x; simp only [mem_union, mem_Ioo]; grind
  have e2 : (Ioo (-(L / 2) - 1) (-(L / 2)) ∪ Ioo (l / 2) (L / 2 + 1)) ∩
      (Ioo (-(L / 2) - 1) (-(l / 2)) ∪ Ioo (L / 2) (L / 2 + 1)) =
      Ioo (-(L / 2) - 1) (-(L / 2)) ∪ Ioo (L / 2) (L / 2 + 1) := by
    ext x; simp only [mem_union, mem_inter_iff, mem_Ioo]; grind
  rw [e1, e2,
    hS.gap_eq (L := l) hv hτ (by linarith) (by linarith) (by linarith) hl (by rw [h2, h3]; ring),
    hS.gap_eq (L := L) hv hτ (by linarith) (by linarith) (by linarith) (by linarith)
      (by rw [h1, h4]; ring),
    hS.gap_eq (L := r) hv hτ (by linarith) (by linarith) (by linarith) hr0
      (by rw [h1, h3]; nlinarith),
    hS.gap_eq (L := r) hv hτ (by linarith) (by linarith) (by linarith) hr0
      (by rw [h2, h4]; nlinarith)] at hssa
  linarith

theorem IsExactEntropy.pair_const {τ : ℝ → ℝ} {v a b c d : ℝ} (hv : v < 1)
    (hτ : SlowerThanLight v τ) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    S (slice τ (Ioo a b ∪ Ioo c d)) = S (slice 0 (Ioo (-1) 0 ∪ Ioo 1 (1 + 1))) := by
  have h0 := before_of_slowerThanLight hv hτ hbc
  have h1 : 0 < (c - b) ^ 2 - (τ c - τ b) ^ 2 := by
    have := sq_lt_sq' (by linarith [(abs_lt.mp h0).1]) (abs_lt.mp h0).2
    simp only [] at this
    linarith
  rw [hS.gap_eq (L := √((c - b) ^ 2 - (τ c - τ b) ^ 2)) hv hτ hab hbc hcd (Real.sqrt_pos.mpr h1)
    (Real.sq_sqrt h1.le)]
  exact constant_of_concave (f := fun L => S (slice 0 (Ioo (-1) 0 ∪ Ioo L (L + 1))))
    (fun _ => hS.nonneg _) hS.gap_concave (Real.sqrt_pos.mpr h1) one_pos

end TwoIntervals

inductive IsIntervals : ℕ → Set ℝ → ℝ → Prop
  | nil (c : ℝ) : IsIntervals 0 ∅ c
  | cons {n : ℕ} {X : Set ℝ} {c a b : ℝ} :
      IsIntervals n X c → c < a → a < b → IsIntervals (n + 1) (X ∪ Ioo a b) b

theorem IsIntervals.subset {n : ℕ} {X : Set ℝ} {c : ℝ} (h : IsIntervals n X c) : X ⊆ Iio c := by
  induction h with
  | nil c => exact empty_subset _
  | cons h hca hab ih =>
    exact union_subset (ih.trans (Iio_subset_Iio (hca.trans hab).le)) fun x hx => hx.2

theorem IsIntervals.isRegion {n : ℕ} {X : Set ℝ} {c : ℝ} (h : IsIntervals n X c) :
    IsRegion X := by
  induction h with
  | nil c => simpa using isRegion_Ioo 0 0
  | cons h hca hab ih => exact ih.union (isRegion_Ioo _ _)

section ManyIntervals

variable {S : Set (ℝ × ℝ) → ℝ} (hS : IsExactEntropy S)
include hS

def oneInterval (S : Set (ℝ × ℝ) → ℝ) : ℝ := S (slice 0 (Ioo 0 1))

def extraInterval (S : Set (ℝ × ℝ) → ℝ) : ℝ :=
  S (slice 0 (Ioo (-1) 0 ∪ Ioo 1 (1 + 1))) - S (slice 0 (Ioo 0 1))

theorem IsExactEntropy.entropy_intervals {n : ℕ} {τ : ℝ → ℝ} {v : ℝ} (hv : v < 1)
    (hτ : SlowerThanLight v τ) : ∀ {X : Set ℝ} {c : ℝ}, IsIntervals (n + 1) X c →
      S (slice τ X) = oneInterval S + n * extraInterval S := by
  induction n with
  | zero =>
    rintro _ _ (_ | ⟨h, hca, hab⟩)
    cases h
    rw [empty_union, hS.interval_const hv hτ hab]
    simp [oneInterval]
  | succ n ih =>
    rintro _ d (_ | @⟨_, _, b, c, _, h, hbc, hcd⟩)
    obtain _ | @⟨_, X, a₀, a, _, h', ha, hab⟩ := h
    have hX := h'.subset
    have hXr := h'.isRegion
    have hX' : ∀ x ∈ X, x < a := fun x hx => (hX hx).trans ha
    have hup := hS.strongSubadditive τ v hv hτ (X ∪ Ioo a b) (Ioo ((a + b) / 2) b ∪ Ioo c d)
      (hXr.union (isRegion_Ioo _ _)) ((isRegion_Ioo _ _).union (isRegion_Ioo _ _))
    have hlo := hS.strongSubadditive τ v hv hτ (X ∪ Ioo a b ∪ Ioo c d)
      (Ioo ((a + b) / 2) ((c + d) / 2)) ((hXr.union (isRegion_Ioo _ _)).union (isRegion_Ioo _ _))
      (isRegion_Ioo _ _)
    have e1 : X ∪ Ioo a b ∪ (Ioo ((a + b) / 2) b ∪ Ioo c d) = X ∪ Ioo a b ∪ Ioo c d := by
      ext x; simp only [mem_union, mem_Ioo]; grind
    have e2 : (X ∪ Ioo a b) ∩ (Ioo ((a + b) / 2) b ∪ Ioo c d) = Ioo ((a + b) / 2) b := by
      ext x
      have := hX' x
      simp only [mem_union, mem_inter_iff, mem_Ioo]; grind
    have e3 : X ∪ Ioo a b ∪ Ioo c d ∪ Ioo ((a + b) / 2) ((c + d) / 2) = X ∪ Ioo a d := by
      ext x; simp only [mem_union, mem_Ioo]; grind
    have e4 : (X ∪ Ioo a b ∪ Ioo c d) ∩ Ioo ((a + b) / 2) ((c + d) / 2) =
        Ioo ((a + b) / 2) b ∪ Ioo c ((c + d) / 2) := by
      ext x
      have := hX' x
      simp only [mem_union, mem_inter_iff, mem_Ioo]; grind
    have hab' : (a + b) / 2 < b := by linarith
    have hcd' : c < (c + d) / 2 := by linarith
    rw [e1, e2, ih (h'.cons ha hab), hS.pair_const hv hτ hab' hbc hcd,
      hS.interval_const hv hτ hab'] at hup
    rw [e3, e4, ih (h'.cons ha (by linarith)), hS.pair_const hv hτ hab' hbc hcd',
      hS.interval_const hv hτ (by linarith)] at hlo
    push_cast
    unfold oneInterval extraInterval at *
    linarith

theorem IsExactEntropy.extraInterval_nonneg : 0 ≤ extraInterval S := by
  by_contra hlt
  push Not at hlt
  have hex : ∀ n : ℕ, ∃ X c, IsIntervals n X c := fun n => by
    induction n with
    | zero => exact ⟨∅, 0, .nil 0⟩
    | succ n ih =>
      obtain ⟨X, c, h⟩ := ih
      exact ⟨_, _, h.cons (a := c + 1) (b := c + 2) (by linarith) (by linarith)⟩
  obtain ⟨n, hN⟩ := exists_nat_gt (oneInterval S / -extraInterval S)
  rw [div_lt_iff₀ (by linarith)] at hN
  obtain ⟨X, c, h⟩ := hex (n + 1)
  have h1 := hS.entropy_intervals zero_lt_one (τ := 0) (fun x y => by simp) h
  linarith [hS.nonneg (slice 0 X)]

theorem IsExactEntropy.extraInterval_le : extraInterval S ≤ oneInterval S := by
  have h := hS.strongSubadditive 0 0 zero_lt_one (fun x y => by simp) (Ioo (-1) 0)
    (Ioo 1 (1 + 1)) (isRegion_Ioo _ _) (isRegion_Ioo _ _)
  rw [hS.interval_const zero_lt_one (τ := 0) (fun x y => by simp) (by norm_num : (-1 : ℝ) < 0),
    hS.interval_const zero_lt_one (τ := 0) (fun x y => by simp)
      (by norm_num : (1 : ℝ) < 1 + 1)] at h
  unfold extraInterval oneInterval
  linarith [hS.nonneg (slice 0 (Ioo (-1) 0 ∩ Ioo 1 (1 + 1)))]

end ManyIntervals

def mutualInformation (S : Set (ℝ × ℝ) → ℝ) (τ : ℝ → ℝ) (X Y : Set ℝ) : ℝ :=
  S (slice τ X) + S (slice τ Y) - S (slice τ (X ∪ Y))

def CorrelationsFade (S : Set (ℝ × ℝ) → ℝ) : Prop :=
  ∀ ε > 0, ∃ a b c d : ℝ, a < b ∧ b < c ∧ c < d ∧
    mutualInformation S 0 (Ioo a b) (Ioo c d) < ε

theorem mutualInformation_const {S : Set (ℝ × ℝ) → ℝ} (hS : IsExactEntropy S) {τ : ℝ → ℝ}
    {v a b c d : ℝ} (hv : v < 1) (hτ : SlowerThanLight v τ) (hab : a < b) (hbc : b < c)
    (hcd : c < d) :
    mutualInformation S τ (Ioo a b) (Ioo c d) = oneInterval S - extraInterval S := by
  rw [mutualInformation, hS.interval_const hv hτ hab, hS.interval_const hv hτ hcd,
    hS.pair_const hv hτ hab hbc hcd, extraInterval, oneInterval]
  ring

theorem entropy_eq_mul_of_correlationsFade {S : Set (ℝ × ℝ) → ℝ} (hS : IsExactEntropy S)
    (hfade : CorrelationsFade S) {n : ℕ} (hn : 1 ≤ n) {τ : ℝ → ℝ} {v : ℝ} (hv : v < 1)
    (hτ : SlowerThanLight v τ) {X : Set ℝ} {c : ℝ} (hX : IsIntervals n X c) :
    S (slice τ X) = n * oneInterval S := by
  have h1 : oneInterval S = extraInterval S := by
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) hS.extraInterval_le
    obtain ⟨a, b, c, d, hab, hbc, hcd, h⟩ := hfade ε hε
    rw [mutualInformation_const hS zero_lt_one (fun x y => by simp) hab hbc hcd] at h
    linarith
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [hS.entropy_intervals hv hτ hX, ← h1]
  push_cast
  ring

theorem no_correlations_of_correlationsFade {S : Set (ℝ × ℝ) → ℝ} (hS : IsExactEntropy S)
    (hfade : CorrelationsFade S) {τ : ℝ → ℝ} {v a b c d : ℝ} (hv : v < 1)
    (hτ : SlowerThanLight v τ) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    mutualInformation S τ (Ioo a b) (Ioo c d) = 0 := by
  have h1 : IsIntervals 1 (Ioo a b) b := by
    simpa using (IsIntervals.nil (a - 1)).cons (by linarith) hab
  have h2 : IsIntervals 1 (Ioo c d) d := by
    simpa using (IsIntervals.nil (c - 1)).cons (by linarith) hcd
  rw [mutualInformation, entropy_eq_mul_of_correlationsFade hS hfade le_rfl hv hτ h1,
    entropy_eq_mul_of_correlationsFade hS hfade le_rfl hv hτ h2,
    entropy_eq_mul_of_correlationsFade hS hfade one_le_two hv hτ (h1.cons hbc hcd)]
  push_cast
  ring

def edgeCount (A : Set (ℝ × ℝ)) : ℝ := (closure A \ A).ncard

theorem closure_diff_slice {τ : ℝ → ℝ} (hτ : Continuous τ) {X : Set ℝ} (hX : IsOpen X) :
    closure (slice τ X) \ slice τ X = (fun x => (τ x, x)) '' frontier X := by
  have hemb : Topology.IsClosedEmbedding fun x : ℝ => (τ x, x) :=
    .of_continuous_injective_isClosedMap (hτ.prodMk continuous_id)
      (fun x y h => (Prod.mk.inj h).2) fun C hC => by
      have h : (fun x => (τ x, x)) '' C = {p : ℝ × ℝ | p.2 ∈ C ∧ p.1 = τ p.2} := by
        ext ⟨t, x⟩
        constructor
        · rintro ⟨y, hy, h⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact ⟨hy, rfl⟩
        · rintro ⟨h1, h2⟩
          exact ⟨x, h1, Prod.ext h2.symm rfl⟩
      rw [h]
      exact (hC.preimage continuous_snd).inter
        (isClosed_eq continuous_fst (hτ.comp continuous_snd))
  rw [slice, hemb.closure_image_eq, ← image_sdiff hemb.injective, hX.frontier_eq]

theorem edgeCount_slice {τ : ℝ → ℝ} (hτ : Continuous τ) {X : Set ℝ} (hX : IsOpen X) :
    edgeCount (slice τ X) = (frontier X).ncard := by
  rw [edgeCount, closure_diff_slice hτ hX,
    ncard_image_of_injective _ fun x y h => (Prod.mk.inj h).2]

theorem edgeCount_image (e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (A : Set (ℝ × ℝ)) :
    edgeCount (e '' A) = edgeCount A := by
  rw [edgeCount, ← e.image_closure, ← image_sdiff e.injective,
    ncard_image_of_injective _ e.injective, edgeCount]

theorem boosted_neg_boosted (η : ℝ) (e : ℝ × ℝ) : boosted (-η) (boosted η e) = e := by
  have h := Real.cosh_sq_sub_sinh_sq η
  refine Prod.ext ?_ ?_ <;> simp only [boosted, Real.cosh_neg, Real.sinh_neg]
  · linear_combination e.1 * h
  · linear_combination e.2 * h

def boostHomeomorph (η : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := boosted η
  invFun := boosted (-η)
  left_inv := boosted_neg_boosted η
  right_inv e := by simpa using boosted_neg_boosted (-η) e
  continuous_toFun := by unfold boosted; fun_prop
  continuous_invFun := by unfold boosted; fun_prop

theorem isExactEntropy_edgeCount : IsExactEntropy edgeCount where
  nonneg A := Nat.cast_nonneg _
  strongSubadditive τ v _ hτ X Y hX hY := by
    have hc := hτ.continuous
    rw [edgeCount_slice hc (hX.isOpen.union hY.isOpen), edgeCount_slice hc hX.isOpen,
      edgeCount_slice hc (hX.isOpen.inter hY.isOpen), edgeCount_slice hc hY.isOpen]
    have hf := hX.finite_frontier.union hY.finite_frontier
    have h1 : frontier (X ∪ Y) ⊆ frontier X ∪ frontier Y := frontier_union_subset_union X Y
    have h2 : frontier (X ∩ Y) ⊆ frontier X ∪ frontier Y :=
      (frontier_inter_subset X Y).trans
        (union_subset_union inter_subset_left inter_subset_right)
    have h3 : frontier (X ∪ Y) ∩ frontier (X ∩ Y) ⊆ frontier X ∩ frontier Y := fun z hz => by
      have h4 : z ∉ X ∪ Y := by
        have := hz.1
        rw [(hX.isOpen.union hY.isOpen).frontier_eq] at this
        exact this.2
      have h5 := frontier_subset_closure hz.2
      rw [hX.isOpen.frontier_eq, hY.isOpen.frontier_eq]
      exact ⟨⟨closure_mono inter_subset_left h5, fun h => h4 (Or.inl h)⟩,
        ⟨closure_mono inter_subset_right h5, fun h => h4 (Or.inr h)⟩⟩
    have h6 := ncard_union_add_ncard_inter (frontier (X ∪ Y)) (frontier (X ∩ Y))
      (hf.subset h1) (hf.subset h2)
    have h7 := ncard_union_add_ncard_inter (frontier X) (frontier Y) hX.finite_frontier
      hY.finite_frontier
    have h8 := ncard_le_ncard (union_subset h1 h2) hf
    have h9 := ncard_le_ncard h3 (hX.finite_frontier.inter_of_left _)
    exact_mod_cast (by omega : (frontier (X ∪ Y)).ncard + (frontier (X ∩ Y)).ncard ≤
      (frontier X).ncard + (frontier Y).ncard)
  bending τ σ v _ hτ hσ X hX _ := by
    rw [edgeCount_slice hτ.continuous hX.isOpen, edgeCount_slice hσ.continuous hX.isOpen]
  shift a A := edgeCount_image (Homeomorph.addRight a) A
  boost η A := edgeCount_image (boostHomeomorph η) A

theorem edgeCount_interval {a b : ℝ} (h : a < b) : edgeCount (slice 0 (Ioo a b)) = 2 := by
  rw [edgeCount_slice continuous_zero isOpen_Ioo, frontier_Ioo h, ncard_pair h.ne]
  norm_num

theorem correlationsFade_edgeCount : CorrelationsFade edgeCount := fun ε hε => by
  refine ⟨-1, 0, 1, 1 + 1, by norm_num, by norm_num, by norm_num, ?_⟩
  have h : frontier (Ioo (-1 : ℝ) 0 ∪ Ioo 1 (1 + 1)) = {-1, 0} ∪ {1, 1 + 1} := by
    have hd : Disjoint (closure (Ioo (-1 : ℝ) 0)) (closure (Ioo 1 (1 + 1))) := by
      rw [closure_Ioo (by norm_num), closure_Ioo (by norm_num), Set.disjoint_left]
      rintro x ⟨-, h1⟩ ⟨h2, -⟩
      linarith
    rw [(isOpen_Ioo.union isOpen_Ioo).frontier_eq, closure_union, closure_Ioo (by norm_num),
      closure_Ioo (by norm_num)]
    ext x
    simp only [mem_sdiff, mem_union, mem_Icc, mem_Ioo, mem_insert_iff, mem_singleton_iff]
    grind
  have h4 : ({-1, 0} ∪ {1, 1 + 1} : Set ℝ).ncard = 4 := by
    have : ({-1, 0} ∪ {1, 1 + 1} : Set ℝ) = (({-1, 0, 1, 2} : Finset ℝ) : Set ℝ) := by
      ext x
      simp [one_add_one_eq_two]
      tauto
    rw [this, ncard_coe_finset]
    norm_num
  rw [mutualInformation, edgeCount_interval (by norm_num), edgeCount_interval (by norm_num),
    edgeCount_slice continuous_zero (isOpen_Ioo.union isOpen_Ioo), h, h4]
  norm_num
  exact hε

assert_no_sorry entropy_eq_mul_of_correlationsFade
assert_pure_kernel IsExactEntropy.entropy_intervals
assert_pure_kernel IsExactEntropy.interval_const
assert_pure_kernel mutualInformation_const
assert_pure_kernel entropy_eq_mul_of_correlationsFade
assert_pure_kernel no_correlations_of_correlationsFade
assert_pure_kernel isExactEntropy_edgeCount
assert_pure_kernel correlationsFade_edgeCount

end PhysProof.Gravity.ExactEntropyOneDimension
