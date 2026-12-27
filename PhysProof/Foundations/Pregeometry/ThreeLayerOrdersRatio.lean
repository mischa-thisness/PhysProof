import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.ThreeLayerOrdersCount
import PhysProof.Foundations.Pregeometry.ThreeLayerOrdersUpper
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.Order.Field

/-! Typical finite orders are not thin — three-layer orders exponentially outnumber those without a three-point chain, so fractions of height at most two and of total orders tend to zero. That almost all are three-layer is not shown. -/

namespace PhysProof.Pregeometry.ThreeLayer

open Finset Filter Topology

noncomputable def orderCount (n : ℕ) : ℕ := Nat.card (PartialOrder (Fin n))

noncomputable def threeLayerCount (n : ℕ) : ℕ :=
  {P : PartialOrder (Fin n) | FullThreeLayer P}.ncard

noncomputable def twoLayerCount (n : ℕ) : ℕ :=
  {P : PartialOrder (Fin n) | ¬ HasThreeChain P}.ncard

noncomputable def threeChainCount (n : ℕ) : ℕ :=
  {P : PartialOrder (Fin n) | HasThreeChain P}.ncard

noncomputable def totalOrderCount (n : ℕ) : ℕ :=
  {P : PartialOrder (Fin n) | IsTotalOrder P}.ncard

theorem threeLayerCount_le_orderCount (n : ℕ) : threeLayerCount n ≤ orderCount n := by
  haveI := finite_partialOrder (α := Fin n)
  exact Set.ncard_le_card _

theorem threeChainCount_add_twoLayerCount (n : ℕ) :
    threeChainCount n + twoLayerCount n = orderCount n := by
  haveI := finite_partialOrder (α := Fin n)
  exact Set.ncard_add_ncard_compl {P : PartialOrder (Fin n) | HasThreeChain P}

theorem orderCount_pos (n : ℕ) : 0 < orderCount n :=
  lt_of_lt_of_le (by positivity) (two_pow_half_mul_half_le_card_partialOrder n)

def discreteOrder (n : ℕ) : PartialOrder (Fin n) :=
  layeredOrder ∅ ∅ ∅ (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
    (Finset.disjoint_empty_left _) (fun _ _ => False) (fun _ _ => False)

theorem twoLayerCount_pos (n : ℕ) : 0 < twoLayerCount n := by
  haveI := finite_partialOrder (α := Fin n)
  refine (Set.ncard_pos (Set.toFinite _)).mpr ⟨discreteOrder n, ?_⟩
  rintro ⟨x, y, -, h, -⟩
  have h' := (layeredOrder_lt _ _ _ _ _ x y).mp h
  rcases h' with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (Finset.notMem_empty _)

theorem two_pow_le_succ_mul_choose_half (n : ℕ) : 2 ^ n ≤ (n + 1) * n.choose (n / 2) := by
  rw [← Nat.sum_range_choose n]
  refine (Finset.sum_le_card_nsmul _ _ _ fun r _ => Nat.choose_le_middle r n).trans ?_
  rw [Finset.card_range, smul_eq_mul]

theorem eight_mul_add_eight_le_two_pow {q : ℕ} (hq : 6 ≤ q) : 8 * q + 8 ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih => rw [pow_succ]; omega

theorem two_pow_mul_le_two_mul_pow {k j m : ℕ} (hm : 4 * m ≤ 2 ^ k) (hkj : k ≤ j) :
    (2 : ℝ) ^ (m * (k + j)) ≤ 2 * ((2 ^ k - 1) ^ m * (2 ^ j - 1) ^ m) := by
  have hk0 : (0 : ℝ) < 2 ^ k := by positivity
  have hkj' : (2 : ℝ) ^ k ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hkj
  have hm' : 4 * (m : ℝ) ≤ 2 ^ k := by exact_mod_cast hm
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · norm_num
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
  have hx1 : (2 : ℝ) / 2 ^ k ≤ 1 := by
    rw [div_le_one hk0]
    linarith
  have hx0 : (0 : ℝ) ≤ 2 / 2 ^ k := by positivity
  have hbern := one_add_mul_le_pow (a := -((2 : ℝ) / 2 ^ k)) (by linarith) m
  have hmx : (m : ℝ) * (2 / 2 ^ k) ≤ 1 / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hk0]
    linarith
  have hhalf : (1 : ℝ) / 2 ≤ (1 + -((2 : ℝ) / 2 ^ k)) ^ m := by
    refine le_trans ?_ hbern
    linarith
  have hprod : (2 : ℝ) ^ (k + j) * (1 + -((2 : ℝ) / 2 ^ k)) ≤ (2 ^ k - 1) * (2 ^ j - 1) := by
    have e : (2 : ℝ) ^ (k + j) * (1 + -((2 : ℝ) / 2 ^ k)) = 2 ^ k * 2 ^ j - 2 * 2 ^ j := by
      rw [pow_add]
      field_simp
      ring
    rw [e]
    nlinarith
  have hpow := pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith)) hprod m
  rw [mul_pow, ← pow_mul, mul_comm (k + j) m, mul_pow] at hpow
  have hP : (0 : ℝ) < 2 ^ (m * (k + j)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hhalf hP.le]

theorem threeLayerCount_lower {n : ℕ} (hn : 23 ≤ n) :
    2 ^ n * 2 ^ ((n + 1) / 2) * 2 ^ ((n / 2) * ((n + 1) / 2)) ≤
      2 * (n + 1) * ((n + 1) / 2 + 1) * threeLayerCount n := by
  have h := choose_mul_choose_mul_pow_le_ncard (α := Fin n) (m := n / 2) (by omega)
    ((n + 1) / 2 / 2)
  rw [Fintype.card_fin, show n - n / 2 = (n + 1) / 2 by omega] at h
  change _ ≤ threeLayerCount n at h
  generalize threeLayerCount n = N at h ⊢
  have h1 := two_pow_le_succ_mul_choose_half n
  have h2 := two_pow_le_succ_mul_choose_half ((n + 1) / 2)
  have hk : 4 * (n / 2) ≤ 2 ^ ((n + 1) / 2 / 2) := by
    have := eight_mul_add_eight_le_two_pow (q := (n + 1) / 2 / 2) (by omega)
    omega
  have h3 := two_pow_mul_le_two_mul_pow (j := (n + 1) / 2 - (n + 1) / 2 / 2) hk (by omega)
  rw [show (n + 1) / 2 / 2 + ((n + 1) / 2 - (n + 1) / 2 / 2) = (n + 1) / 2 by omega] at h3
  have h3' : 2 ^ ((n / 2) * ((n + 1) / 2)) ≤ 2 * ((2 ^ ((n + 1) / 2 / 2) - 1) ^ (n / 2) *
      (2 ^ ((n + 1) / 2 - (n + 1) / 2 / 2) - 1) ^ (n / 2)) := by
    have c : ∀ a : ℕ, (((2 ^ a - 1 : ℕ)) : ℝ) = 2 ^ a - 1 := by
      intro a
      rw [Nat.cast_sub Nat.one_le_two_pow]
      norm_num
    rw [← c, ← c] at h3
    exact_mod_cast h3
  generalize (2 ^ ((n + 1) / 2 / 2) - 1) ^ (n / 2) *
      (2 ^ ((n + 1) / 2 - (n + 1) / 2 / 2) - 1) ^ (n / 2) = T at h h3'
  calc 2 ^ n * 2 ^ ((n + 1) / 2) * 2 ^ ((n / 2) * ((n + 1) / 2))
      ≤ ((n + 1) * n.choose (n / 2)) *
          (((n + 1) / 2 + 1) * ((n + 1) / 2).choose ((n + 1) / 2 / 2)) * (2 * T) :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3'
    _ = 2 * (n + 1) * ((n + 1) / 2 + 1) *
          (n.choose (n / 2) * (((n + 1) / 2).choose ((n + 1) / 2 / 2) * T)) := by ring
    _ ≤ 2 * (n + 1) * ((n + 1) / 2 + 1) * N := Nat.mul_le_mul_left _ h

theorem twoLayerCount_mul_two_pow_le {n : ℕ} (hn : 23 ≤ n) :
    twoLayerCount n * 2 ^ ((n + 1) / 2) ≤ 12 * ((n + 1) / 2) ^ 2 * threeLayerCount n := by
  have h1 : twoLayerCount n ≤ 2 ^ n * 2 ^ ((n / 2) * ((n + 1) / 2)) := twoLayer_ncard_le n
  have h2 := threeLayerCount_lower hn
  have h3 : 2 * (n + 1) * ((n + 1) / 2 + 1) ≤ 12 * ((n + 1) / 2) ^ 2 := by
    have ha : n + 1 ≤ 2 * ((n + 1) / 2) + 1 := by omega
    have hb : 12 ≤ (n + 1) / 2 := by omega
    generalize (n + 1) / 2 = h at ha hb ⊢
    nlinarith
  calc twoLayerCount n * 2 ^ ((n + 1) / 2)
      ≤ 2 ^ n * 2 ^ ((n / 2) * ((n + 1) / 2)) * 2 ^ ((n + 1) / 2) := Nat.mul_le_mul_right _ h1
    _ = 2 ^ n * 2 ^ ((n + 1) / 2) * 2 ^ ((n / 2) * ((n + 1) / 2)) := by ring
    _ ≤ _ := h2.trans (Nat.mul_le_mul_right _ h3)

theorem tendsto_half_atTop : Tendsto (fun n : ℕ => (n + 1) / 2) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [eventually_ge_atTop (2 * b)] with n hn
  omega

theorem tendsto_majorant :
    Tendsto (fun n : ℕ => 12 * ((((n + 1) / 2 : ℕ) : ℝ) ^ 2 / 2 ^ ((n + 1) / 2))) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2 (r := (2 : ℝ)) (by norm_num)).comp
    tendsto_half_atTop
  simpa using h.const_mul 12

theorem twoLayer_div_threeLayer_tendsto_zero :
    Tendsto (fun n : ℕ => (twoLayerCount n : ℝ) / threeLayerCount n) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ tendsto_majorant
  filter_upwards [eventually_ge_atTop 23] with n hn
  have h := twoLayerCount_mul_two_pow_le hn
  have hpos : 0 < threeLayerCount n := by
    rcases Nat.eq_zero_or_pos (threeLayerCount n) with h0 | h0
    · rw [h0, mul_zero] at h
      have := Nat.mul_pos (twoLayerCount_pos n) (Nat.two_pow_pos ((n + 1) / 2))
      omega
    · exact h0
  have h' : (twoLayerCount n : ℝ) * 2 ^ ((n + 1) / 2) ≤
      12 * (((n + 1) / 2 : ℕ) : ℝ) ^ 2 * threeLayerCount n := by exact_mod_cast h
  have hp : (0 : ℝ) < threeLayerCount n := by exact_mod_cast hpos
  rw [mul_div_assoc', div_le_div_iff₀ hp (by positivity)]
  exact h'

theorem threeLayer_div_twoLayer_tendsto_atTop :
    Tendsto (fun n : ℕ => (threeLayerCount n : ℝ) / twoLayerCount n) atTop atTop := by
  have h : Tendsto (fun n : ℕ => (twoLayerCount n : ℝ) / threeLayerCount n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨twoLayer_div_threeLayer_tendsto_zero, ?_⟩
    filter_upwards [eventually_ge_atTop 23] with n hn
    have h := threeLayerCount_lower hn
    have h2 : 0 < threeLayerCount n := by
      rcases Nat.eq_zero_or_pos (threeLayerCount n) with h0 | h0
      · rw [h0, mul_zero] at h
        exact absurd h (Nat.not_le.mpr (by positivity))
      · exact h0
    have h1 := twoLayerCount_pos n
    exact Set.mem_Ioi.mpr (div_pos (Nat.cast_pos.mpr h1) (Nat.cast_pos.mpr h2))
  refine h.inv_tendsto_nhdsGT_zero.congr fun n => ?_
  rw [Pi.inv_apply, inv_div]

theorem twoLayer_fraction_tendsto_zero :
    Tendsto (fun n : ℕ => (twoLayerCount n : ℝ) / orderCount n) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
    twoLayer_div_threeLayer_tendsto_zero
  filter_upwards [eventually_ge_atTop 23] with n hn
  have h := threeLayerCount_lower hn
  have h2 : 0 < threeLayerCount n := by
    rcases Nat.eq_zero_or_pos (threeLayerCount n) with h0 | h0
    · rw [h0, mul_zero] at h
      exact absurd h (Nat.not_le.mpr (by positivity))
    · exact h0
  exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast h2)
    (by exact_mod_cast threeLayerCount_le_orderCount n)

theorem threeChain_fraction_tendsto_one :
    Tendsto (fun n : ℕ => (threeChainCount n : ℝ) / orderCount n) atTop (𝓝 1) := by
  have h := twoLayer_fraction_tendsto_zero.const_sub 1
  rw [sub_zero] at h
  refine h.congr fun n => ?_
  have hp : (0 : ℝ) < orderCount n := by exact_mod_cast orderCount_pos n
  have hs : (threeChainCount n : ℝ) + twoLayerCount n = orderCount n := by
    exact_mod_cast threeChainCount_add_twoLayerCount n
  rw [eq_div_iff hp.ne', sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']
  linarith

theorem eighth_mul_add_le_half_mul_half {n : ℕ} (hn : 48 ≤ n) :
    n / 8 * n + n ≤ (n / 2) * ((n + 1) / 2) := by
  have ha : 4 * (n / 8) ≤ n / 2 := by omega
  have hb : n ≤ 2 * (n / 2) + 1 := by omega
  have hc : n / 2 ≤ (n + 1) / 2 := by omega
  have hd : 24 ≤ n / 2 := by omega
  refine le_trans ?_ (Nat.mul_le_mul_left _ hc)
  generalize n / 8 = q at ha ⊢
  generalize n / 2 = m at ha hb hd ⊢
  nlinarith [Nat.mul_le_mul_left (q + 1) hb, Nat.mul_le_mul_right (2 * m + 1) ha]

theorem factorial_mul_two_pow_le_orderCount {n : ℕ} (hn : 48 ≤ n) :
    n.factorial * 2 ^ n ≤ orderCount n := by
  have h1 : n ≤ 2 ^ (n / 8) := by
    have := eight_mul_add_eight_le_two_pow (q := n / 8) (by omega)
    omega
  have h2 : n.factorial ≤ 2 ^ (n / 8 * n) := by
    rw [pow_mul]
    exact (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left h1 n)
  calc n.factorial * 2 ^ n ≤ 2 ^ (n / 8 * n) * 2 ^ n := Nat.mul_le_mul_right _ h2
    _ = 2 ^ (n / 8 * n + n) := (pow_add _ _ _).symm
    _ ≤ 2 ^ ((n / 2) * ((n + 1) / 2)) := Nat.pow_le_pow_right (by norm_num)
        (eighth_mul_add_le_half_mul_half hn)
    _ ≤ orderCount n := two_pow_half_mul_half_le_card_partialOrder n

theorem totalOrder_fraction_tendsto_zero :
    Tendsto (fun n : ℕ => (totalOrderCount n : ℝ) / orderCount n) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop 48] with n hn
  have h1 : totalOrderCount n ≤ n.factorial := totalOrder_ncard_le n
  have h : totalOrderCount n * 2 ^ n ≤ orderCount n :=
    (Nat.mul_le_mul_right _ h1).trans (factorial_mul_two_pow_le_orderCount hn)
  have h' : (totalOrderCount n : ℝ) * 2 ^ n ≤ orderCount n := by exact_mod_cast h
  have hp : (0 : ℝ) < orderCount n := by exact_mod_cast orderCount_pos n
  rw [one_div, inv_pow, div_le_iff₀ hp, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact h'

end PhysProof.Pregeometry.ThreeLayer

assert_no_sorry PhysProof.Pregeometry.ThreeLayer.threeLayerCount_lower
assert_no_sorry PhysProof.Pregeometry.ThreeLayer.threeLayer_div_twoLayer_tendsto_atTop
assert_no_sorry PhysProof.Pregeometry.ThreeLayer.twoLayer_fraction_tendsto_zero
assert_no_sorry PhysProof.Pregeometry.ThreeLayer.threeChain_fraction_tendsto_one
assert_no_sorry PhysProof.Pregeometry.ThreeLayer.totalOrder_fraction_tendsto_zero
assert_pure_kernel PhysProof.Pregeometry.ThreeLayer.threeLayerCount_lower
assert_pure_kernel PhysProof.Pregeometry.ThreeLayer.threeLayer_div_twoLayer_tendsto_atTop
assert_pure_kernel PhysProof.Pregeometry.ThreeLayer.twoLayer_fraction_tendsto_zero
assert_pure_kernel PhysProof.Pregeometry.ThreeLayer.threeChain_fraction_tendsto_one
assert_pure_kernel PhysProof.Pregeometry.ThreeLayer.totalOrder_fraction_tendsto_zero
