import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Topology.MetricSpace.Kuratowski
import PhysProof.Physics.Gravity.BentSlices

/-! Exact Entropy Law in One Space Dimension — Finite entropy with strong subadditivity and exact change of frame depends only on the number of intervals. If correlations fade with distance, there are none at all. After Casini (2004). -/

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

instance : IsTrans (ℝ × ℝ) Before := ⟨fun _ _ _ => Before.trans⟩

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

theorem IsExactEntropy.straight {m : ℝ} (hm : |m| < 1) (t₀ x₀ : ℝ) (X : Set ℝ) :
    S (slice (fun x => t₀ + m * (x - x₀)) X) =
      S (slice 0 ((fun x => (x - x₀) * √(1 - m ^ 2)) '' X)) := by
  have hm2 : 0 < 1 - m ^ 2 := by nlinarith [sq_abs m, abs_nonneg m]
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
    hS.straight hm, image_scale_Ioo, sub_self, zero_mul, eq_scaled hab hL h]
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

end PhysProof.Gravity.ExactEntropyOneDimension
