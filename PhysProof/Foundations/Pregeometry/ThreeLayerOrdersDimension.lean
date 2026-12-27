import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.ThreeLayerOrdersRatio
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecificLimits.Normed

/-! Typical finite causal orders are not two-dimensional — for each fixed `d` the fraction of labelled orders that embed in `ℝ ^ d` with the product order tends to zero, in particular those of points in 1+1 Minkowski spacetime. -/

namespace PhysProof.Pregeometry.ThreeLayer

open Finset Filter Topology

def EmbedsInProduct {α : Type*} (d : ℕ) (P : PartialOrder α) : Prop :=
  ∃ f : α → Fin d → ℝ, ∀ x y, P.le x y ↔ ∀ i, f x i ≤ f y i

def EmbedsInMinkowskiTwo {α : Type*} (P : PartialOrder α) : Prop :=
  ∃ t s : α → ℝ, ∀ x y, P.le x y ↔ |s y - s x| ≤ t y - t x

theorem embedsInProduct_of_minkowskiTwo {α : Type*} {P : PartialOrder α}
    (h : EmbedsInMinkowskiTwo P) : EmbedsInProduct 2 P := by
  obtain ⟨t, s, h⟩ := h
  refine ⟨fun x => ![t x - s x, t x + s x], fun x y => ?_⟩
  rw [h, Fin.forall_fin_two, abs_le]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

open Classical in
noncomputable def valueRank {n : ℕ} (g : Fin n → ℝ) (x : Fin n) : Fin n :=
  ⟨(Finset.univ.filter fun y => g y < g x).card, by
    have h : x ∉ Finset.univ.filter fun y => g y < g x := fun hx =>
      lt_irrefl _ (Finset.mem_filter.mp hx).2
    have h2 := Finset.card_lt_univ_of_notMem h
    rwa [Fintype.card_fin] at h2⟩

open Classical in
theorem valueRank_val {n : ℕ} (g : Fin n → ℝ) (x : Fin n) :
    (valueRank g x).val = (Finset.univ.filter fun y => g y < g x).card :=
  rfl

theorem valueRank_le_iff {n : ℕ} (g : Fin n → ℝ) (x y : Fin n) :
    valueRank g x ≤ valueRank g y ↔ g x ≤ g y := by
  classical
  constructor
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    have hl : (valueRank g y).val < (valueRank g x).val := by
      rw [valueRank_val, valueRank_val]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => ?_, fun he => ?_⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.trans hlt⟩
      · have hx := (Finset.ext_iff.mp he y).mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        exact lt_irrefl _ (Finset.mem_filter.mp hx).2
    exact absurd (Fin.le_def.mp h) (Nat.not_le.mpr hl)
  · intro h
    refine Fin.mk_le_mk.mpr (Finset.card_le_card fun z hz => ?_)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.trans_le h⟩

noncomputable def productOrderCount (d n : ℕ) : ℕ :=
  {P : PartialOrder (Fin n) | EmbedsInProduct d P}.ncard

noncomputable def minkowskiTwoOrderCount (n : ℕ) : ℕ :=
  {P : PartialOrder (Fin n) | EmbedsInMinkowskiTwo P}.ncard

theorem productOrderCount_le (d n : ℕ) : productOrderCount d n ≤ (n ^ d) ^ n := by
  have hr : ∀ P : {P : PartialOrder (Fin n) | EmbedsInProduct d P},
      ∃ r : Fin n → Fin d → Fin n, ∀ x y, P.1.le x y ↔ ∀ i, r x i ≤ r y i := by
    rintro ⟨P, f, hf⟩
    refine ⟨fun x i => valueRank (fun z => f z i) x, fun x y => ?_⟩
    exact (hf x y).trans (forall_congr' fun i => (valueRank_le_iff (fun z => f z i) x y).symm)
  choose r hr using hr
  have hinj : Function.Injective r := by
    intro P Q h
    refine Subtype.ext (PartialOrder.ext fun x y => ?_)
    exact (hr P x y).trans (by rw [h]; exact (hr Q x y).symm)
  have h := Nat.card_le_card_of_injective r hinj
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin] at h
  exact h

theorem minkowskiTwoOrderCount_le (n : ℕ) :
    minkowskiTwoOrderCount n ≤ productOrderCount 2 n := by
  haveI := finite_partialOrder (α := Fin n)
  exact Set.ncard_le_ncard (fun P hP => embedsInProduct_of_minkowskiTwo hP) (Set.toFinite _)

theorem eventually_pow_le_two_pow_div (d : ℕ) : ∀ᶠ n : ℕ in atTop, n ^ d ≤ 2 ^ (n / 8) := by
  have hq : Tendsto (fun n : ℕ => n / 8) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (8 * b)] with n hn
    omega
  have h := tendsto_pow_const_div_const_pow_of_one_lt d (r := (2 : ℝ)) (by norm_num)
  have h1 : ∀ᶠ q : ℕ in atTop, (q : ℝ) ^ d / 2 ^ q < 1 / 15 ^ d :=
    h.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hq.eventually h1, eventually_ge_atTop 8] with n hn h8
  have h2 : n ≤ 15 * (n / 8) := by omega
  refine (Nat.pow_le_pow_left h2 d).trans ?_
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hn
  have h3 : (n / 8) ^ d * 15 ^ d < 1 * 2 ^ (n / 8) := by exact_mod_cast hn
  rw [mul_pow]
  linarith

theorem productOrderCount_mul_two_pow_le (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, productOrderCount d n * 2 ^ n ≤ orderCount n := by
  filter_upwards [eventually_pow_le_two_pow_div d, eventually_ge_atTop 48] with n h1 hn
  have h2 : productOrderCount d n ≤ 2 ^ (n / 8 * n) := by
    rw [pow_mul]
    exact (productOrderCount_le d n).trans (Nat.pow_le_pow_left h1 n)
  calc productOrderCount d n * 2 ^ n ≤ 2 ^ (n / 8 * n) * 2 ^ n := Nat.mul_le_mul_right _ h2
    _ = 2 ^ (n / 8 * n + n) := (pow_add _ _ _).symm
    _ ≤ 2 ^ ((n / 2) * ((n + 1) / 2)) :=
        Nat.pow_le_pow_right (by norm_num) (eighth_mul_add_le_half_mul_half hn)
    _ ≤ orderCount n := two_pow_half_mul_half_le_card_partialOrder n

theorem productOrder_fraction_tendsto_zero (d : ℕ) :
    Tendsto (fun n : ℕ => (productOrderCount d n : ℝ) / orderCount n) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hlim
  filter_upwards [productOrderCount_mul_two_pow_le d] with n h
  have h' : (productOrderCount d n : ℝ) * 2 ^ n ≤ orderCount n := by exact_mod_cast h
  have hp : (0 : ℝ) < orderCount n := by exact_mod_cast orderCount_pos n
  rw [one_div, inv_pow, div_le_iff₀ hp, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact h'

theorem minkowskiTwoOrder_fraction_tendsto_zero :
    Tendsto (fun n : ℕ => (minkowskiTwoOrderCount n : ℝ) / orderCount n) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) (productOrder_fraction_tendsto_zero 2)
  exact div_le_div_of_nonneg_right (by exact_mod_cast minkowskiTwoOrderCount_le n) (by positivity)

theorem finOrder_embedsInMinkowskiTwo (n : ℕ) :
    EmbedsInMinkowskiTwo (inferInstance : PartialOrder (Fin n)) := by
  refine ⟨fun x => (x : ℝ), fun _ => 0, fun x y => ?_⟩
  rw [sub_self, abs_zero, sub_nonneg, Nat.cast_le]
  exact Fin.le_def

end PhysProof.Pregeometry.ThreeLayer

assert_no_sorry PhysProof.Pregeometry.ThreeLayer.productOrder_fraction_tendsto_zero
assert_no_sorry PhysProof.Pregeometry.ThreeLayer.minkowskiTwoOrder_fraction_tendsto_zero
assert_pure_kernel PhysProof.Pregeometry.ThreeLayer.productOrder_fraction_tendsto_zero
assert_pure_kernel PhysProof.Pregeometry.ThreeLayer.minkowskiTwoOrder_fraction_tendsto_zero
