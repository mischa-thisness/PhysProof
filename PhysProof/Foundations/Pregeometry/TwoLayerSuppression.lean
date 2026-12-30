import PhysProof.Foundations.Pregeometry.BenincasaDowkerAction
import PhysProof.Foundations.Pregeometry.CausalSetBipartiteCount
import PhysProof.Foundations.Pregeometry.ThreeLayerOrdersRatio
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Two-Layer BD Suppression — Real weights exp(+βS) suppress dense vs sparse 2-layer orders (not oscillating exp(iS/ħ) path integral); hourglass unsuppressed under real weights too. -/

noncomputable section
open Finset Filter Topology
open scoped BigOperators

namespace PhysProof.Pregeometry.TwoLayerSuppression

open PhysProof.Pregeometry
open PhysProof.Pregeometry.BipartiteCount

def IsTwoLayer (C : Type*) [PartialOrder C] : Prop :=
  ∀ x y z : C, ¬ (x < y ∧ y < z)

theorem isTwoLayer_iff_not_hasThreeChain (C : Type*) [P : PartialOrder C] :
    IsTwoLayer C ↔ ¬ ThreeLayer.HasThreeChain P := by
  unfold IsTwoLayer ThreeLayer.HasThreeChain
  push Not
  rfl

def intervalCount (C : Type*) [CausalSet C] [DecidableEq C] [Fintype C] [DecidableLE C]
    (k : ℕ) : ℕ :=
  ∑ x : C, ∑ y : C, if x ≤ y ∧ x ≠ y then orderIntervalCount x y k else 0

theorem benincasaDowkerAction_eq_sum_intervalCount (C : Type*) [CausalSet C] [DecidableEq C]
    [Fintype C] [DecidableLE C] (d maxK : ℕ) :
    benincasaDowkerAction (C := C) d maxK =
      bdElementCoefficient d * (Fintype.card C : ℝ) +
        ∑ k ∈ Finset.range (maxK + 1), bdCoefficient d k * (intervalCount C k : ℝ) := by
  unfold benincasaDowkerAction intervalCount
  congr 1
  have hterm : ∀ x y : C,
      (if x ≤ y ∧ x ≠ y then
        ∑ k ∈ Finset.range (maxK + 1), bdCoefficient d k * (orderIntervalCount x y k : ℝ)
      else 0) =
      ∑ k ∈ Finset.range (maxK + 1),
        bdCoefficient d k * ((if x ≤ y ∧ x ≠ y then orderIntervalCount x y k else 0 : ℕ) : ℝ) := by
    intro x y
    split_ifs
    · rfl
    · simp
  simp_rw [hterm]
  have hswap : ∀ x : C,
      (∑ y : C, ∑ k ∈ Finset.range (maxK + 1),
        bdCoefficient d k * ((if x ≤ y ∧ x ≠ y then orderIntervalCount x y k else 0 : ℕ) : ℝ)) =
      ∑ k ∈ Finset.range (maxK + 1), ∑ y : C,
        bdCoefficient d k * ((if x ≤ y ∧ x ≠ y then orderIntervalCount x y k else 0 : ℕ) : ℝ) :=
    fun _ => Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Nat.cast_sum, Finset.mul_sum]

theorem openCausalInterval_eq_empty_of_isTwoLayer {C : Type*} [CausalSet C] [DecidableEq C]
    [Fintype C] [DecidableLE C] (h2 : IsTwoLayer C) (x y : C) :
    openCausalInterval x y = ∅ := by
  ext z
  simp only [openCausalInterval, causalInterval, Finset.mem_filter, Finset.mem_Icc,
    Finset.notMem_empty, iff_false, not_and]
  intro hxy hzx hzy
  exact h2 x z y ⟨lt_of_le_of_ne hxy.1 hzx.symm, lt_of_le_of_ne hxy.2 hzy⟩

theorem intervalCount_eq_zero_of_isTwoLayer {C : Type*} [CausalSet C] [DecidableEq C]
    [Fintype C] [DecidableLE C] (h2 : IsTwoLayer C) {k : ℕ} (hk : 0 < k) :
    intervalCount C k = 0 := by
  unfold intervalCount
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro y _
  split_ifs with hxy
  · unfold orderIntervalCount
    rw [openCausalInterval_eq_empty_of_isTwoLayer h2 x y, Finset.card_empty]
    simp [Nat.ne_of_lt hk]
  · rfl

theorem intervalCount_zero_of_isTwoLayer {C : Type*} [CausalSet C] [DecidableEq C]
    [Fintype C] [DecidableLE C] (h2 : IsTwoLayer C) :
    intervalCount C 0 = ∑ x : C, ∑ y : C, if x ≤ y ∧ x ≠ y then 1 else 0 := by
  unfold intervalCount
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs with hxy
  · unfold orderIntervalCount
    rw [openCausalInterval_eq_empty_of_isTwoLayer h2 x y, Finset.card_empty]
    simp
  · rfl

theorem benincasaDowkerAction_twoLayer {C : Type*} [CausalSet C] [DecidableEq C]
    [Fintype C] [DecidableLE C] (h2 : IsTwoLayer C) (d maxK : ℕ) :
    benincasaDowkerAction (C := C) d maxK =
      bdElementCoefficient d * (Fintype.card C : ℝ) +
        bdCoefficient d 0 * (intervalCount C 0 : ℝ) := by
  rw [benincasaDowkerAction_eq_sum_intervalCount]
  congr 1
  rw [Finset.sum_eq_single 0]
  · intro k _ hk0
    rw [intervalCount_eq_zero_of_isTwoLayer h2 (Nat.pos_of_ne_zero hk0), Nat.cast_zero, mul_zero]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ maxK)) h0

theorem bdElementCoefficient_two : bdElementCoefficient 2 = 1 := by
  simp [bdElementCoefficient]

theorem bdCoefficient_two_zero : bdCoefficient 2 0 = -2 := by
  simp [bdCoefficient, bdCoefficient2d]

theorem bdCoefficient_two_one : bdCoefficient 2 1 = 4 := by
  simp [bdCoefficient, bdCoefficient2d]

theorem bdCoefficient_two_two : bdCoefficient 2 2 = -2 := by
  simp [bdCoefficient, bdCoefficient2d]

theorem gamma_three_halves : Real.Gamma ((3 : ℝ) / 2) = Real.sqrt Real.pi / 2 := by
  rw [show ((3 : ℝ) / 2) = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
  ring

theorem causalDiamondVolumeCoeff_four : causalDiamondVolumeCoeff 4 = Real.pi / 6 := by
  unfold causalDiamondVolumeCoeff
  have h4 : ¬ (4 ≤ 1) := by decide
  rw [ite_eq_right h4]
  have h32 : (((4 : ℕ) : ℝ) - 1) / 2 = 3 / 2 := by norm_num
  have hm1 : (2 - ((4 : ℕ) : ℝ)) / 2 = -1 := by norm_num
  rw [h32, hm1, gamma_three_halves]
  have hpi : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num,
      Real.rpow_add Real.pi_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hpi, show (2 : ℝ) ^ (-1 : ℝ) = (2 : ℝ)⁻¹ by exact Real.rpow_neg_one 2]
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsq]
  norm_num

theorem glaserCoefficient_four_one : glaserCoefficient 4 1 = 1 := by
  unfold glaserCoefficient
  simp only [one_ne_zero, ↓reduceIte, Finset.range_one, Finset.sum_singleton]
  have hpos : Real.Gamma 4 ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  norm_num [Real.Gamma_one, hpos]

theorem glaserCoefficient_four_two : glaserCoefficient 4 2 = -9 := by
  unfold glaserCoefficient
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Real.Gamma_nat_eq_factorial]

def bdCoeff4 : ℝ := 4 / Real.sqrt 6

theorem bdCoeff4_pos : 0 < bdCoeff4 := by
  unfold bdCoeff4
  positivity

theorem bdElementCoefficient_four : bdElementCoefficient 4 = bdCoeff4 := by
  unfold bdElementCoefficient bdAlpha bdCoeff4
  have h42 : ¬ (4 = 2) := by decide
  rw [ite_eq_right h42, causalDiamondVolumeCoeff_four]
  dsimp only
  have hpos : (0 : ℝ) ≤ Real.pi / 6 := by positivity
  rw [ite_eq_left hpos]
  have hexp : (2 : ℝ) / ((4 : ℕ) : ℝ) = 1 / 2 := by norm_num
  have hgam : (((4 : ℕ) : ℝ) + 2) / ((4 : ℕ) : ℝ) = 3 / 2 := by norm_num
  rw [hexp, hgam, ← Real.sqrt_eq_rpow, Real.sqrt_div Real.pi_pos.le, gamma_three_halves]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  simp only [↓reduceIte, neg_neg]
  field_simp [hpi, h6]
  ring

theorem bdCoefficient_four_zero : bdCoefficient 4 0 = -bdCoeff4 := by
  unfold bdCoefficient bdBeta bdCoeff4
  have h42 : ¬ (4 = 2) := by decide
  rw [ite_eq_right h42, glaserCoefficient_four_one, mul_one, causalDiamondVolumeCoeff_four]
  dsimp only
  have hpos : (0 : ℝ) ≤ Real.pi / 6 := by positivity
  rw [ite_eq_left hpos]
  have hexp : (2 : ℝ) / ((4 : ℕ) : ℝ) = 1 / 2 := by norm_num
  rw [hexp, ← Real.sqrt_eq_rpow, Real.sqrt_div Real.pi_pos.le]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h3 : Real.Gamma ((4 : ℝ) / 2 + 1) = 2 := by
    rw [show (4 : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have h4 : Real.Gamma ((4 : ℝ) / 2 + 2) = 6 := by
    rw [show (4 : ℝ) / 2 + 2 = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have h4' : Real.Gamma (4 : ℝ) = 6 := by
    rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  simp only [↓reduceIte, Nat.cast_ofNat, h3, h4, h4', Real.Gamma_one_half_eq]
  field_simp [hpi, h6]
  ring

theorem bdCoefficient_four_one : bdCoefficient 4 1 = 9 * bdCoeff4 := by
  have h0 := bdCoefficient_four_zero
  unfold bdCoefficient at h0 ⊢
  have h42 : ¬ (4 = 2) := by decide
  rw [ite_eq_right h42] at h0 ⊢
  rw [glaserCoefficient_four_one, mul_one] at h0
  rw [glaserCoefficient_four_two]
  linarith

theorem benincasaDowkerAction_twoLayer_2d {C : Type*} [CausalSet C] [DecidableEq C]
    [Fintype C] [DecidableLE C] (h2 : IsTwoLayer C) (maxK : ℕ) :
    benincasaDowkerAction (C := C) 2 maxK =
      (Fintype.card C : ℝ) - 2 * (intervalCount C 0 : ℝ) := by
  rw [benincasaDowkerAction_twoLayer h2 2 maxK, bdElementCoefficient_two, bdCoefficient_two_zero]
  ring

theorem benincasaDowkerAction_twoLayer_4d {C : Type*} [CausalSet C] [DecidableEq C]
    [Fintype C] [DecidableLE C] (h2 : IsTwoLayer C) (maxK : ℕ) :
    benincasaDowkerAction (C := C) 4 maxK =
      bdCoeff4 * ((Fintype.card C : ℝ) - (intervalCount C 0 : ℝ)) := by
  rw [benincasaDowkerAction_twoLayer h2 4 maxK, bdElementCoefficient_four, bdCoefficient_four_zero]
  ring

abbrev BipartiteMatrix (a b : ℕ) : Type := Fin a → Fin b → Bool

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure BipartitePoset (a b : ℕ) (E : BipartiteMatrix a b) where
  val : Fin (a + b)

scoped instance bipartitePoset_decidableEq (a b : ℕ) (E : BipartiteMatrix a b) :
    DecidableEq (BipartitePoset a b E) :=
  fun x y => decidable_of_iff (x.val = y.val) ⟨fun h => by cases x; cases y; simp_all,
    fun h => congrArg BipartitePoset.val h⟩

scoped instance bipartitePoset_fintype (a b : ℕ) (E : BipartiteMatrix a b) :
    Fintype (BipartitePoset a b E) :=
  Fintype.ofEquiv (Fin (a + b))
    { toFun := BipartitePoset.mk
      invFun := BipartitePoset.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

scoped instance bipartitePoset_partialOrder (a b : ℕ) (E : BipartiteMatrix a b) :
    PartialOrder (BipartitePoset a b E) where
  le x y := bipartiteRel a b E x.val y.val
  le_refl x := bipartiteRel_refl a b E x.val
  le_trans _ _ _ h1 h2 := bipartiteRel_trans a b E h1 h2
  le_antisymm x y h1 h2 := by
    cases x; cases y
    congr
    exact bipartiteRel_antisymm a b E h1 h2

scoped instance bipartitePoset_decidableLE (a b : ℕ) (E : BipartiteMatrix a b) :
    DecidableLE (BipartitePoset a b E) := by
  intro x y
  change Decidable (bipartiteRel a b E x.val y.val)
  unfold bipartiteRel
  infer_instance

scoped instance bipartitePoset_locallyFinite (a b : ℕ) (E : BipartiteMatrix a b) :
    LocallyFiniteOrder (BipartitePoset a b E) :=
  LocallyFiniteOrder.ofIcc' (BipartitePoset a b E)
    (fun x y => Finset.univ.filter fun z => x ≤ z ∧ z ≤ y)
    (fun x y z => by simp)

scoped instance bipartitePoset_causalSet (a b : ℕ) (E : BipartiteMatrix a b) :
    CausalSet (BipartitePoset a b E) where
  toPartialOrder := bipartitePoset_partialOrder a b E
  toLocallyFiniteOrder := bipartitePoset_locallyFinite a b E
  countable := Finite.to_countable

theorem card_bipartitePoset (a b : ℕ) (E : BipartiteMatrix a b) :
    Fintype.card (BipartitePoset a b E) = a + b := by
  rw [Fintype.card_congr (show BipartitePoset a b E ≃ Fin (a + b) from
    { toFun := BipartitePoset.val
      invFun := BipartitePoset.mk
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }), Fintype.card_fin]

theorem bipartitePoset_isTwoLayer (a b : ℕ) (E : BipartiteMatrix a b) :
    IsTwoLayer (BipartitePoset a b E) := by
  intro x y z ⟨hxy, hyz⟩
  have hxy' : x.val ≠ y.val := fun h => hxy.ne (by cases x; cases y; simp_all)
  have hyz' : y.val ≠ z.val := fun h => hyz.ne (by cases y; cases z; simp_all)
  rcases hxy.le with h | ⟨_, hj1, _⟩
  · exact hxy' h
  · rcases hyz.le with h | ⟨hi2, _, _⟩
    · exact hyz' h
    · omega

def bipartiteLinkCount {a b : ℕ} (E : BipartiteMatrix a b) : ℕ :=
  ∑ u : Fin a, ∑ v : Fin b, if E u v = true then 1 else 0

theorem bipartitePoset_intervalCount_zero (a b : ℕ) (E : BipartiteMatrix a b) :
    intervalCount (BipartitePoset a b E) 0 = bipartiteLinkCount E := by
  rw [intervalCount_zero_of_isTwoLayer (bipartitePoset_isTwoLayer a b E)]
  let _ : ∀ i j : Fin (a + b), Decidable (bipartiteRel a b E i j) :=
    fun i j => bipartitePoset_decidableLE a b E ⟨i⟩ ⟨j⟩
  let e : BipartitePoset a b E ≃ Fin (a + b) :=
    { toFun := BipartitePoset.val
      invFun := BipartitePoset.mk
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsum :
      (∑ x : BipartitePoset a b E, ∑ y : BipartitePoset a b E,
        if x ≤ y ∧ x ≠ y then (1 : ℕ) else 0) =
      ∑ i : Fin (a + b), ∑ j : Fin (a + b),
        if bipartiteRel a b E i j ∧ i ≠ j then (1 : ℕ) else 0 := by
    refine Fintype.sum_equiv e _ _ fun x => ?_
    refine Fintype.sum_equiv e _ _ fun y => ?_
    have hne : (x ≠ y) ↔ (x.val ≠ y.val) :=
      not_congr ⟨fun h => congrArg BipartitePoset.val h, fun h => by cases x; cases y; simp_all⟩
    by_cases h1 : x ≤ y ∧ x ≠ y
    · have h2 : bipartiteRel a b E (e x) (e y) ∧ e x ≠ e y := ⟨h1.1, hne.mp h1.2⟩
      rw [ite_eq_left h1, ite_eq_left h2]
    · have h2 : ¬ (bipartiteRel a b E (e x) (e y) ∧ e x ≠ e y) :=
        fun h => h1 ⟨h.1, hne.mpr h.2⟩
      rw [ite_eq_right h1, ite_eq_right h2]
  rw [hsum]
  rw [Fin.sum_univ_add]
  have htop : (∑ i : Fin b, ∑ j : Fin (a + b),
      if bipartiteRel a b E (Fin.natAdd a i) j ∧ Fin.natAdd a i ≠ j then (1 : ℕ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rw [ite_eq_right]
    rintro ⟨hrel, hne⟩
    rcases hrel with heq | ⟨hi, _, _⟩
    · exact hne heq
    · simp only [Fin.val_natAdd] at hi
      omega
  rw [htop, add_zero]
  unfold bipartiteLinkCount
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fin.sum_univ_add]
  have hbot : (∑ j : Fin a,
      if bipartiteRel a b E (Fin.castAdd b u) (Fin.castAdd b j) ∧
        Fin.castAdd b u ≠ Fin.castAdd b j then (1 : ℕ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [ite_eq_right]
    rintro ⟨hrel, hne⟩
    rcases hrel with heq | ⟨_, hj, _⟩
    · exact hne heq
    · simp only [Fin.val_castAdd] at hj
      omega
  rw [hbot, zero_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hiff : (bipartiteRel a b E (Fin.castAdd b u) (Fin.natAdd a v) ∧
      Fin.castAdd b u ≠ Fin.natAdd a v) ↔ E u v = true := by
    have hne : Fin.castAdd b u ≠ Fin.natAdd a v := by
      intro heq
      have hv := congrArg Fin.val heq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    constructor
    · rintro ⟨hrel, -⟩
      rcases hrel with heq | ⟨hi, hj, hE⟩
      · exact absurd heq hne
      · have hu : (⟨(Fin.castAdd b u).val, hi⟩ : Fin a) = u := Fin.ext rfl
        have hv : (⟨(Fin.natAdd a v).val - a,
            Nat.sub_lt_left_of_lt_add hj (Fin.natAdd a v).isLt⟩ : Fin b) = v :=
          Fin.ext (by simp)
        rwa [hu, hv] at hE
    · intro hE
      refine ⟨Or.inr ⟨u.isLt, by simp, ?_⟩, hne⟩
      have hv : (⟨(Fin.natAdd a v).val - a,
          Nat.sub_lt_left_of_lt_add (by simp) (Fin.natAdd a v).isLt⟩ : Fin b) = v :=
        Fin.ext (by simp)
      simpa only [Fin.val_castAdd, Fin.eta, hv] using hE
  by_cases hE : E u v = true
  · rw [ite_eq_left (hiff.mpr hE), ite_eq_left hE]
  · rw [ite_eq_right (fun h => hE (hiff.mp h)), ite_eq_right hE]

theorem bipartitePoset_intervalCount_pos (a b : ℕ) (E : BipartiteMatrix a b) {k : ℕ}
    (hk : 0 < k) :
    intervalCount (BipartitePoset a b E) k = 0 :=
  intervalCount_eq_zero_of_isTwoLayer (bipartitePoset_isTwoLayer a b E) hk

theorem bipartitePoset_bdAction_2d (a b : ℕ) (E : BipartiteMatrix a b) (maxK : ℕ) :
    benincasaDowkerAction (C := BipartitePoset a b E) 2 maxK =
      ((a + b : ℕ) : ℝ) - 2 * (bipartiteLinkCount E : ℝ) := by
  rw [benincasaDowkerAction_twoLayer_2d (bipartitePoset_isTwoLayer a b E) maxK,
    card_bipartitePoset, bipartitePoset_intervalCount_zero]

theorem bipartitePoset_bdAction_4d (a b : ℕ) (E : BipartiteMatrix a b) (maxK : ℕ) :
    benincasaDowkerAction (C := BipartitePoset a b E) 4 maxK =
      bdCoeff4 * (((a + b : ℕ) : ℝ) - (bipartiteLinkCount E : ℝ)) := by
  rw [benincasaDowkerAction_twoLayer_4d (bipartitePoset_isTwoLayer a b E) maxK,
    card_bipartitePoset, bipartitePoset_intervalCount_zero]

def twoLayerAction (c₀ c₁ : ℝ) {a b : ℕ} (E : BipartiteMatrix a b) : ℝ :=
  c₀ * ((a + b : ℕ) : ℝ) - c₁ * (bipartiteLinkCount E : ℝ)

theorem twoLayerAction_eq_bdAction_2d (a b : ℕ) (E : BipartiteMatrix a b) (maxK : ℕ) :
    twoLayerAction 1 2 E = benincasaDowkerAction (C := BipartitePoset a b E) 2 maxK := by
  rw [twoLayerAction, one_mul, bipartitePoset_bdAction_2d]

theorem twoLayerAction_eq_bdAction_4d (a b : ℕ) (E : BipartiteMatrix a b) (maxK : ℕ) :
    twoLayerAction bdCoeff4 bdCoeff4 E =
      benincasaDowkerAction (C := BipartitePoset a b E) 4 maxK := by
  rw [twoLayerAction, bipartitePoset_bdAction_4d]
  ring

private def matrixEquiv (a b : ℕ) : BipartiteMatrix a b ≃ (Fin a × Fin b → Bool) :=
  (Equiv.curry (Fin a) (Fin b) Bool).symm

private theorem exp_linkCount_eq_prod {a b : ℕ} (w : ℝ) (E : BipartiteMatrix a b) :
    Real.exp (w * (bipartiteLinkCount E : ℝ)) =
      ∏ p : Fin a × Fin b, if matrixEquiv a b E p = true then Real.exp w else 1 := by
  unfold bipartiteLinkCount
  rw [Nat.cast_sum, Finset.mul_sum, Real.exp_sum, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [Nat.cast_sum, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hm : matrixEquiv a b E (u, v) = E u v := rfl
  rw [hm]
  by_cases h : E u v = true <;> simp [h]

private theorem exp_twoLayerAction_eq_prod {a b : ℕ} (c₀ c₁ β : ℝ) (E : BipartiteMatrix a b) :
    Real.exp (β * twoLayerAction c₀ c₁ E) =
      Real.exp (β * c₀ * ((a + b : ℕ) : ℝ)) *
        ∏ p : Fin a × Fin b, if matrixEquiv a b E p = true then Real.exp (-(β * c₁)) else 1 := by
  rw [← exp_linkCount_eq_prod (-(β * c₁)) E, ← Real.exp_add]
  unfold twoLayerAction
  congr 1
  ring

private theorem sum_exp_linkCount (a b : ℕ) (w : ℝ) :
    (∑ E : BipartiteMatrix a b, Real.exp (w * (bipartiteLinkCount E : ℝ))) =
      (1 + Real.exp w) ^ (a * b) := by
  simp_rw [exp_linkCount_eq_prod w]
  rw [Fintype.sum_equiv (matrixEquiv a b) _
    (fun f => ∏ p : Fin a × Fin b, if f p = true then Real.exp w else 1) (fun _ => rfl)]
  rw [← Fintype.prod_sum (fun (_ : Fin a × Fin b) (x : Bool) => if x = true then Real.exp w else 1)]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Finset.prod_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin]
  ring

def twoLayerPartitionFn (a b : ℕ) (c₀ c₁ β : ℝ) : ℝ :=
  ∑ E : BipartiteMatrix a b, Real.exp (β * twoLayerAction c₀ c₁ E)

theorem twoLayerPartitionFn_eq_closed_form (a b : ℕ) (c₀ c₁ β : ℝ) :
    twoLayerPartitionFn a b c₀ c₁ β =
      Real.exp (β * c₀ * ((a + b : ℕ) : ℝ)) * (1 + Real.exp (-(β * c₁))) ^ (a * b) := by
  unfold twoLayerPartitionFn twoLayerAction
  have hterm : ∀ E : BipartiteMatrix a b,
      Real.exp (β * (c₀ * ((a + b : ℕ) : ℝ) - c₁ * (bipartiteLinkCount E : ℝ))) =
        Real.exp (β * c₀ * ((a + b : ℕ) : ℝ)) *
          Real.exp (-(β * c₁) * (bipartiteLinkCount E : ℝ)) := by
    intro E
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, sum_exp_linkCount]

theorem twoLayerPartitionFn_2d (a b : ℕ) (β : ℝ) (maxK : ℕ) :
    (∑ E : BipartiteMatrix a b,
      Real.exp (β * benincasaDowkerAction (C := BipartitePoset a b E) 2 maxK)) =
      Real.exp (β * ((a + b : ℕ) : ℝ)) * (1 + Real.exp (-(2 * β))) ^ (a * b) := by
  simp_rw [← twoLayerAction_eq_bdAction_2d a b _ maxK]
  have h := twoLayerPartitionFn_eq_closed_form a b 1 2 β
  unfold twoLayerPartitionFn at h
  rw [h, mul_one, mul_comm β 2]

theorem twoLayerPartitionFn_4d (a b : ℕ) (β : ℝ) (maxK : ℕ) :
    (∑ E : BipartiteMatrix a b,
      Real.exp (β * benincasaDowkerAction (C := BipartitePoset a b E) 4 maxK)) =
      Real.exp (β * bdCoeff4 * ((a + b : ℕ) : ℝ)) *
        (1 + Real.exp (-(β * bdCoeff4))) ^ (a * b) := by
  simp_rw [← twoLayerAction_eq_bdAction_4d a b _ maxK]
  exact twoLayerPartitionFn_eq_closed_form a b bdCoeff4 bdCoeff4 β

theorem twoLayerPartitionFn_pos (a b : ℕ) (c₀ c₁ β : ℝ) :
    0 < twoLayerPartitionFn a b c₀ c₁ β := by
  rw [twoLayerPartitionFn_eq_closed_form]
  positivity

def gibbsProb (a b : ℕ) (c₀ c₁ β : ℝ) (E : BipartiteMatrix a b) : ℝ :=
  Real.exp (β * twoLayerAction c₀ c₁ E) / twoLayerPartitionFn a b c₀ c₁ β

def gibbsLinkProb (c₁ β : ℝ) : ℝ :=
  Real.exp (-(β * c₁)) / (1 + Real.exp (-(β * c₁)))

theorem gibbsLinkProb_bounds (c₁ β : ℝ) :
    0 < gibbsLinkProb c₁ β ∧ gibbsLinkProb c₁ β < 1 := by
  unfold gibbsLinkProb
  have hpos : 0 < Real.exp (-(β * c₁)) := Real.exp_pos _
  constructor
  · positivity
  · rw [div_lt_one (by linarith)]
    linarith

theorem gibbsLinkProb_lt_half_of_pos {c₁ β : ℝ} (h : 0 < β * c₁) :
    gibbsLinkProb c₁ β < 1 / 2 := by
  unfold gibbsLinkProb
  have hlt : Real.exp (-(β * c₁)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden : 0 < 1 + Real.exp (-(β * c₁)) := by positivity
  rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
  linarith

theorem gibbsLinkProb_gt_half_of_neg {c₁ β : ℝ} (h : β * c₁ < 0) :
    1 / 2 < gibbsLinkProb c₁ β := by
  unfold gibbsLinkProb
  have hgt : 1 < Real.exp (-(β * c₁)) := Real.one_lt_exp_iff.mpr (by linarith)
  have hden : 0 < 1 + Real.exp (-(β * c₁)) := by positivity
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden]
  linarith

theorem gibbsProb_nonneg (a b : ℕ) (c₀ c₁ β : ℝ) (E : BipartiteMatrix a b) :
    0 ≤ gibbsProb a b c₀ c₁ β E :=
  div_nonneg (Real.exp_pos _).le (twoLayerPartitionFn_pos a b c₀ c₁ β).le

theorem sum_gibbsProb_eq_one (a b : ℕ) (c₀ c₁ β : ℝ) :
    (∑ E : BipartiteMatrix a b, gibbsProb a b c₀ c₁ β E) = 1 := by
  unfold gibbsProb
  rw [← Finset.sum_div]
  change twoLayerPartitionFn a b c₀ c₁ β / twoLayerPartitionFn a b c₀ c₁ β = 1
  exact div_self (twoLayerPartitionFn_pos a b c₀ c₁ β).ne'

theorem gibbs_mgf_linkCount (a b : ℕ) (c₀ c₁ β t : ℝ) :
    (∑ E : BipartiteMatrix a b,
      gibbsProb a b c₀ c₁ β E * Real.exp (t * (bipartiteLinkCount E : ℝ))) =
      (1 - gibbsLinkProb c₁ β + gibbsLinkProb c₁ β * Real.exp t) ^ (a * b) := by
  have hnum : (∑ E : BipartiteMatrix a b,
      Real.exp (β * twoLayerAction c₀ c₁ E) * Real.exp (t * (bipartiteLinkCount E : ℝ))) =
      Real.exp (β * c₀ * ((a + b : ℕ) : ℝ)) *
        (1 + Real.exp (t - β * c₁)) ^ (a * b) := by
    have hterm : ∀ E : BipartiteMatrix a b,
        Real.exp (β * twoLayerAction c₀ c₁ E) * Real.exp (t * (bipartiteLinkCount E : ℝ)) =
          Real.exp (β * c₀ * ((a + b : ℕ) : ℝ)) *
            Real.exp ((t - β * c₁) * (bipartiteLinkCount E : ℝ)) := by
      intro E
      unfold twoLayerAction
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, sum_exp_linkCount]
  have hsum : (∑ E : BipartiteMatrix a b,
      gibbsProb a b c₀ c₁ β E * Real.exp (t * (bipartiteLinkCount E : ℝ))) =
      (∑ E : BipartiteMatrix a b,
        Real.exp (β * twoLayerAction c₀ c₁ E) * Real.exp (t * (bipartiteLinkCount E : ℝ))) /
        twoLayerPartitionFn a b c₀ c₁ β := by
    unfold gibbsProb
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [hsum, hnum, twoLayerPartitionFn_eq_closed_form]
  have hexp0 : Real.exp (β * c₀ * ((a + b : ℕ) : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
  have hden0 : 1 + Real.exp (-(β * c₁)) ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hexp0, ← div_pow]
  congr 1
  unfold gibbsLinkProb
  rw [Real.exp_sub, show Real.exp (-(β * c₁)) = (Real.exp (β * c₁))⁻¹ from Real.exp_neg _]
  have he : Real.exp (β * c₁) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hden0, he]
  ring

private theorem sum_prod_bool_single (a b : ℕ) (w : ℝ) (p₀ : Fin a × Fin b) :
    (∑ f : Fin a × Fin b → Bool,
      (∏ p : Fin a × Fin b, if f p = true then Real.exp w else 1) *
        (if f p₀ = true then (1 : ℝ) else 0)) * (1 + Real.exp w) =
      Real.exp w * (1 + Real.exp w) ^ (a * b) := by
  have hab : 1 ≤ a * b := Nat.mul_pos (Fin.pos p₀.1) (Fin.pos p₀.2)
  have hterm : ∀ f : Fin a × Fin b → Bool,
      (∏ p : Fin a × Fin b, if f p = true then Real.exp w else 1) *
        (if f p₀ = true then (1 : ℝ) else 0) =
      ∏ p : Fin a × Fin b,
        if p = p₀ then (if f p = true then Real.exp w else 0)
        else (if f p = true then Real.exp w else 1) := by
    intro f
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₀)]
    have hrest : (∏ p ∈ Finset.univ.erase p₀,
        if p = p₀ then (if f p = true then Real.exp w else 0)
        else (if f p = true then Real.exp w else 1)) =
        ∏ p ∈ Finset.univ.erase p₀, if f p = true then Real.exp w else 1 := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hp)]
    rw [ite_eq_left rfl, hrest]
    cases f p₀ <;> simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (p : Fin a × Fin b) (x : Bool) =>
    if p = p₀ then (if x = true then Real.exp w else 0)
    else (if x = true then Real.exp w else 1))]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₀)]
  have hrest : (∏ p ∈ Finset.univ.erase p₀, ∑ x : Bool,
      if p = p₀ then (if x = true then Real.exp w else 0)
      else (if x = true then Real.exp w else 1)) =
      (1 + Real.exp w) ^ (a * b - 1) := by
    have h1 : ∀ p ∈ Finset.univ.erase p₀,
        (∑ x : Bool, if p = p₀ then (if x = true then Real.exp w else 0)
          else (if x = true then Real.exp w else 1)) = 1 + Real.exp w := by
      intro p hp
      rw [Fintype.sum_bool, ite_eq_right (Finset.ne_of_mem_erase hp),
        ite_eq_right (Finset.ne_of_mem_erase hp)]
      simp [add_comm]
    rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [hrest, Fintype.sum_bool, ite_eq_left rfl, ite_eq_left rfl]
  simp only [↓reduceIte, Bool.false_eq_true, add_zero]
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hab]

private theorem sum_prod_bool_pair (a b : ℕ) (w : ℝ) {p₁ p₂ : Fin a × Fin b} (hne : p₁ ≠ p₂) :
    (∑ f : Fin a × Fin b → Bool,
      (∏ p : Fin a × Fin b, if f p = true then Real.exp w else 1) *
        ((if f p₁ = true then (1 : ℝ) else 0) * (if f p₂ = true then (1 : ℝ) else 0))) *
      ((1 + Real.exp w) * (1 + Real.exp w)) =
      Real.exp w * Real.exp w * (1 + Real.exp w) ^ (a * b) := by
  have hab : 2 ≤ a * b := by
    have hcard : 2 ≤ Fintype.card (Fin a × Fin b) := by
      have hsub : ({p₁, p₂} : Finset (Fin a × Fin b)) ⊆ Finset.univ := Finset.subset_univ _
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair hne, Finset.card_univ] at h2
      exact h2
    simpa [Fintype.card_prod, Fintype.card_fin] using hcard
  let g : (Fin a × Fin b) → Bool → ℝ := fun p x =>
    if p = p₁ ∨ p = p₂ then (if x = true then Real.exp w else 0)
    else (if x = true then Real.exp w else 1)
  have hterm : ∀ f : Fin a × Fin b → Bool,
      (∏ p : Fin a × Fin b, if f p = true then Real.exp w else 1) *
        ((if f p₁ = true then (1 : ℝ) else 0) * (if f p₂ = true then (1 : ℝ) else 0)) =
      ∏ p : Fin a × Fin b, g p (f p) := by
    intro f
    have hp2 : p₂ ∈ Finset.univ.erase p₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p₂⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₁),
      ← Finset.mul_prod_erase (Finset.univ.erase p₁) _ hp2,
      ← Finset.mul_prod_erase Finset.univ (fun p => g p (f p)) (Finset.mem_univ p₁),
      ← Finset.mul_prod_erase (Finset.univ.erase p₁) (fun p => g p (f p)) hp2]
    have hrest : (∏ p ∈ (Finset.univ.erase p₁).erase p₂, g p (f p)) =
        ∏ p ∈ (Finset.univ.erase p₁).erase p₂, if f p = true then Real.exp w else 1 := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have h2 : p ≠ p₂ := Finset.ne_of_mem_erase hp
      have h1 : p ≠ p₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)
      simp [g, h1, h2]
    rw [hrest]
    simp only [g, true_or, or_true, ↓reduceIte]
    cases f p₁ <;> cases f p₂ <;> simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum g]
  have hp2 : p₂ ∈ Finset.univ.erase p₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p₂⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₁),
    ← Finset.mul_prod_erase (Finset.univ.erase p₁) _ hp2]
  have hrest : (∏ p ∈ (Finset.univ.erase p₁).erase p₂, ∑ x : Bool, g p x) =
      (1 + Real.exp w) ^ (a * b - 2) := by
    have h1 : ∀ p ∈ (Finset.univ.erase p₁).erase p₂,
        (∑ x : Bool, g p x) = 1 + Real.exp w := by
      intro p hp
      have h2 : p ≠ p₂ := Finset.ne_of_mem_erase hp
      have h1 : p ≠ p₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)
      rw [Fintype.sum_bool]
      simp [g, h1, h2, add_comm]
    rw [Finset.prod_congr rfl h1, Finset.prod_const,
      Finset.card_erase_of_mem hp2, Finset.card_erase_of_mem (Finset.mem_univ _), Nat.sub_sub]
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [hrest, Fintype.sum_bool, Fintype.sum_bool]
  simp only [g, true_or, or_true, ↓reduceIte, Bool.false_eq_true, add_zero]
  have hpow : (1 + Real.exp w) ^ (a * b - 2) * ((1 + Real.exp w) * (1 + Real.exp w)) =
      (1 + Real.exp w) ^ (a * b) := by
    rw [← sq, ← pow_add, Nat.sub_add_cancel hab]
  calc Real.exp w * (Real.exp w * (1 + Real.exp w) ^ (a * b - 2)) *
        ((1 + Real.exp w) * (1 + Real.exp w))
      = Real.exp w * Real.exp w *
          ((1 + Real.exp w) ^ (a * b - 2) * ((1 + Real.exp w) * (1 + Real.exp w))) := by ring
    _ = Real.exp w * Real.exp w * (1 + Real.exp w) ^ (a * b) := by rw [hpow]

private theorem gibbs_entry_expectation (a b : ℕ) (c₀ c₁ β : ℝ) (p₀ : Fin a × Fin b) :
    (∑ E : BipartiteMatrix a b,
      gibbsProb a b c₀ c₁ β E * (if E p₀.1 p₀.2 = true then (1 : ℝ) else 0)) =
      gibbsLinkProb c₁ β := by
  let w : ℝ := -(β * c₁)
  have hnum_mul : (∑ E : BipartiteMatrix a b,
      Real.exp (β * twoLayerAction c₀ c₁ E) * (if E p₀.1 p₀.2 = true then (1 : ℝ) else 0)) *
      (1 + Real.exp w) =
      Real.exp (β * c₀ * ((a + b : ℕ) : ℝ)) * (Real.exp w * (1 + Real.exp w) ^ (a * b)) := by
    have hterm : ∀ E : BipartiteMatrix a b,
        Real.exp (β * twoLayerAction c₀ c₁ E) * (if E p₀.1 p₀.2 = true then (1 : ℝ) else 0) =
        Real.exp (β * c₀ * ((a + b : ℕ) : ℝ)) *
          ((∏ p : Fin a × Fin b, if matrixEquiv a b E p = true then Real.exp w else 1) *
            (if matrixEquiv a b E p₀ = true then (1 : ℝ) else 0)) := by
      intro E
      rw [exp_twoLayerAction_eq_prod c₀ c₁ β E, mul_assoc]
      rfl
    simp_rw [hterm]
    rw [← Finset.mul_sum, mul_assoc]
    congr 1
    rw [Fintype.sum_equiv (matrixEquiv a b) _
      (fun f => (∏ p : Fin a × Fin b, if f p = true then Real.exp w else 1) *
        (if f p₀ = true then (1 : ℝ) else 0)) (fun _ => rfl)]
    exact sum_prod_bool_single a b w p₀
  have hsum : (∑ E : BipartiteMatrix a b,
      gibbsProb a b c₀ c₁ β E * (if E p₀.1 p₀.2 = true then (1 : ℝ) else 0)) =
      (∑ E : BipartiteMatrix a b,
        Real.exp (β * twoLayerAction c₀ c₁ E) * (if E p₀.1 p₀.2 = true then (1 : ℝ) else 0)) /
        twoLayerPartitionFn a b c₀ c₁ β := by
    unfold gibbsProb
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  have hden : 1 + Real.exp w ≠ 0 := by positivity
  have hZ : twoLayerPartitionFn a b c₀ c₁ β ≠ 0 := (twoLayerPartitionFn_pos a b c₀ c₁ β).ne'
  rw [hsum]
  unfold gibbsLinkProb
  rw [div_eq_div_iff hZ hden, twoLayerPartitionFn_eq_closed_form]
  change (∑ E : BipartiteMatrix a b,
      Real.exp (β * twoLayerAction c₀ c₁ E) * (if E p₀.1 p₀.2 = true then (1 : ℝ) else 0)) *
      (1 + Real.exp w) =
    Real.exp w * (Real.exp (β * c₀ * ((a + b : ℕ) : ℝ)) * (1 + Real.exp w) ^ (a * b))
  rw [hnum_mul]
  ring

private theorem gibbs_pair_expectation (a b : ℕ) (c₀ c₁ β : ℝ)
    {p₁ p₂ : Fin a × Fin b} (hne : p₁ ≠ p₂) :
    (∑ E : BipartiteMatrix a b,
      gibbsProb a b c₀ c₁ β E *
        ((if E p₁.1 p₁.2 = true then (1 : ℝ) else 0) *
          (if E p₂.1 p₂.2 = true then (1 : ℝ) else 0))) =
      gibbsLinkProb c₁ β * gibbsLinkProb c₁ β := by
  let w : ℝ := -(β * c₁)
  have hnum_mul : (∑ E : BipartiteMatrix a b,
      Real.exp (β * twoLayerAction c₀ c₁ E) *
        ((if E p₁.1 p₁.2 = true then (1 : ℝ) else 0) *
          (if E p₂.1 p₂.2 = true then (1 : ℝ) else 0))) *
      ((1 + Real.exp w) * (1 + Real.exp w)) =
      Real.exp (β * c₀ * ((a + b : ℕ) : ℝ)) *
        (Real.exp w * Real.exp w * (1 + Real.exp w) ^ (a * b)) := by
    have hterm : ∀ E : BipartiteMatrix a b,
        Real.exp (β * twoLayerAction c₀ c₁ E) *
          ((if E p₁.1 p₁.2 = true then (1 : ℝ) else 0) *
            (if E p₂.1 p₂.2 = true then (1 : ℝ) else 0)) =
        Real.exp (β * c₀ * ((a + b : ℕ) : ℝ)) *
          ((∏ p : Fin a × Fin b, if matrixEquiv a b E p = true then Real.exp w else 1) *
            ((if matrixEquiv a b E p₁ = true then (1 : ℝ) else 0) *
              (if matrixEquiv a b E p₂ = true then (1 : ℝ) else 0))) := by
      intro E
      rw [exp_twoLayerAction_eq_prod c₀ c₁ β E, mul_assoc]
      rfl
    simp_rw [hterm]
    rw [← Finset.mul_sum, mul_assoc]
    congr 1
    rw [Fintype.sum_equiv (matrixEquiv a b) _
      (fun f => (∏ p : Fin a × Fin b, if f p = true then Real.exp w else 1) *
        ((if f p₁ = true then (1 : ℝ) else 0) * (if f p₂ = true then (1 : ℝ) else 0)))
      (fun _ => rfl)]
    exact sum_prod_bool_pair a b w hne
  have hsum : (∑ E : BipartiteMatrix a b,
      gibbsProb a b c₀ c₁ β E *
        ((if E p₁.1 p₁.2 = true then (1 : ℝ) else 0) *
          (if E p₂.1 p₂.2 = true then (1 : ℝ) else 0))) =
      (∑ E : BipartiteMatrix a b,
        Real.exp (β * twoLayerAction c₀ c₁ E) *
          ((if E p₁.1 p₁.2 = true then (1 : ℝ) else 0) *
            (if E p₂.1 p₂.2 = true then (1 : ℝ) else 0))) /
        twoLayerPartitionFn a b c₀ c₁ β := by
    unfold gibbsProb
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  have hden : (1 + Real.exp w) * (1 + Real.exp w) ≠ 0 := by positivity
  have hZ : twoLayerPartitionFn a b c₀ c₁ β ≠ 0 := (twoLayerPartitionFn_pos a b c₀ c₁ β).ne'
  rw [hsum]
  unfold gibbsLinkProb
  rw [div_mul_div_comm, div_eq_div_iff hZ hden, twoLayerPartitionFn_eq_closed_form]
  change (∑ E : BipartiteMatrix a b,
      Real.exp (β * twoLayerAction c₀ c₁ E) *
        ((if E p₁.1 p₁.2 = true then (1 : ℝ) else 0) *
          (if E p₂.1 p₂.2 = true then (1 : ℝ) else 0))) *
      ((1 + Real.exp w) * (1 + Real.exp w)) =
    Real.exp w * Real.exp w *
      (Real.exp (β * c₀ * ((a + b : ℕ) : ℝ)) * (1 + Real.exp w) ^ (a * b))
  rw [hnum_mul]
  ring

theorem gibbs_expected_linkCount (a b : ℕ) (c₀ c₁ β : ℝ) :
    (∑ E : BipartiteMatrix a b, gibbsProb a b c₀ c₁ β E * (bipartiteLinkCount E : ℝ)) =
      ((a * b : ℕ) : ℝ) * gibbsLinkProb c₁ β := by
  have hlink : ∀ E : BipartiteMatrix a b,
      (bipartiteLinkCount E : ℝ) =
        ∑ p : Fin a × Fin b, if E p.1 p.2 = true then (1 : ℝ) else 0 := by
    intro E
    unfold bipartiteLinkCount
    rw [Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  simp_rw [hlink, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [gibbs_entry_expectation]
  simp [Fintype.card_prod, Fintype.card_fin]

theorem gibbs_variance_linkCount (a b : ℕ) (c₀ c₁ β : ℝ) :
    (∑ E : BipartiteMatrix a b,
      gibbsProb a b c₀ c₁ β E *
        ((bipartiteLinkCount E : ℝ) - ((a * b : ℕ) : ℝ) * gibbsLinkProb c₁ β) ^ 2) =
      ((a * b : ℕ) : ℝ) * gibbsLinkProb c₁ β * (1 - gibbsLinkProb c₁ β) := by
  let p := gibbsLinkProb c₁ β
  let μ := ((a * b : ℕ) : ℝ) * p
  have hlink : ∀ E : BipartiteMatrix a b,
      (bipartiteLinkCount E : ℝ) =
        ∑ q : Fin a × Fin b, if E q.1 q.2 = true then (1 : ℝ) else 0 := by
    intro E
    unfold bipartiteLinkCount
    rw [Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  have hsq : (∑ E : BipartiteMatrix a b,
      gibbsProb a b c₀ c₁ β E * (bipartiteLinkCount E : ℝ) ^ 2) =
      ((a * b : ℕ) : ℝ) * p + ((a * b : ℕ) : ℝ) * (((a * b : ℕ) : ℝ) - 1) * (p * p) := by
    have hexp : ∀ E : BipartiteMatrix a b,
        gibbsProb a b c₀ c₁ β E * (bipartiteLinkCount E : ℝ) ^ 2 =
          ∑ q₁ : Fin a × Fin b, ∑ q₂ : Fin a × Fin b,
            gibbsProb a b c₀ c₁ β E *
              ((if E q₁.1 q₁.2 = true then (1 : ℝ) else 0) *
                (if E q₂.1 q₂.2 = true then (1 : ℝ) else 0)) := by
      intro E
      rw [sq, hlink, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₁ _ => Finset.mul_sum _ _ _
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hinner : ∀ q₁ : Fin a × Fin b,
        (∑ E : BipartiteMatrix a b, ∑ q₂ : Fin a × Fin b,
          gibbsProb a b c₀ c₁ β E *
            ((if E q₁.1 q₁.2 = true then (1 : ℝ) else 0) *
              (if E q₂.1 q₂.2 = true then (1 : ℝ) else 0))) =
        p + (((a * b : ℕ) : ℝ) - 1) * (p * p) := by
      intro q₁
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ q₁)]
      have hdiag : (∑ E : BipartiteMatrix a b,
          gibbsProb a b c₀ c₁ β E *
            ((if E q₁.1 q₁.2 = true then (1 : ℝ) else 0) *
              (if E q₁.1 q₁.2 = true then (1 : ℝ) else 0))) = p := by
        have hid : ∀ E : BipartiteMatrix a b,
            (if E q₁.1 q₁.2 = true then (1 : ℝ) else 0) *
              (if E q₁.1 q₁.2 = true then (1 : ℝ) else 0) =
            if E q₁.1 q₁.2 = true then (1 : ℝ) else 0 := fun E => by
          split_ifs <;> ring
        simp_rw [hid]
        exact gibbs_entry_expectation a b c₀ c₁ β q₁
      have hoff : (∑ q₂ ∈ Finset.univ.erase q₁, ∑ E : BipartiteMatrix a b,
          gibbsProb a b c₀ c₁ β E *
            ((if E q₁.1 q₁.2 = true then (1 : ℝ) else 0) *
              (if E q₂.1 q₂.2 = true then (1 : ℝ) else 0))) =
          (((a * b : ℕ) : ℝ) - 1) * (p * p) := by
        have h1 : ∀ q₂ ∈ Finset.univ.erase q₁,
            (∑ E : BipartiteMatrix a b,
              gibbsProb a b c₀ c₁ β E *
                ((if E q₁.1 q₁.2 = true then (1 : ℝ) else 0) *
                  (if E q₂.1 q₂.2 = true then (1 : ℝ) else 0))) = p * p :=
          fun q₂ hq₂ => gibbs_pair_expectation a b c₀ c₁ β (Finset.ne_of_mem_erase hq₂).symm
        rw [Finset.sum_congr rfl h1, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), nsmul_eq_mul]
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        have hab : 1 ≤ a * b := Nat.mul_pos (Fin.pos q₁.1) (Fin.pos q₁.2)
        rw [Nat.cast_sub hab, Nat.cast_one]
      rw [hdiag, hoff]
    simp_rw [hinner]
    rw [Finset.sum_const, nsmul_eq_mul]
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    ring
  have hexpand : (∑ E : BipartiteMatrix a b,
      gibbsProb a b c₀ c₁ β E * ((bipartiteLinkCount E : ℝ) - μ) ^ 2) =
      (∑ E : BipartiteMatrix a b, gibbsProb a b c₀ c₁ β E * (bipartiteLinkCount E : ℝ) ^ 2) -
      2 * μ * (∑ E : BipartiteMatrix a b, gibbsProb a b c₀ c₁ β E * (bipartiteLinkCount E : ℝ)) +
      μ ^ 2 * (∑ E : BipartiteMatrix a b, gibbsProb a b c₀ c₁ β E) := by
    have hterm : ∀ E : BipartiteMatrix a b,
        gibbsProb a b c₀ c₁ β E * ((bipartiteLinkCount E : ℝ) - μ) ^ 2 =
          gibbsProb a b c₀ c₁ β E * (bipartiteLinkCount E : ℝ) ^ 2 -
          2 * μ * (gibbsProb a b c₀ c₁ β E * (bipartiteLinkCount E : ℝ)) +
          μ ^ 2 * gibbsProb a b c₀ c₁ β E := fun E => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change (∑ E : BipartiteMatrix a b,
    gibbsProb a b c₀ c₁ β E * ((bipartiteLinkCount E : ℝ) - μ) ^ 2) = _
  rw [hexpand, hsq, gibbs_expected_linkCount, sum_gibbsProb_eq_one]
  dsimp only [μ, p]
  ring

theorem gibbs_linkDensity_chebyshev {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c₀ c₁ β : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    (∑ E ∈ Finset.univ.filter (fun E : BipartiteMatrix a b =>
        ε ≤ |(bipartiteLinkCount E : ℝ) / ((a * b : ℕ) : ℝ) - gibbsLinkProb c₁ β|),
      gibbsProb a b c₀ c₁ β E) ≤
      gibbsLinkProb c₁ β * (1 - gibbsLinkProb c₁ β) / (((a * b : ℕ) : ℝ) * ε ^ 2) := by
  have hab : 0 < ((a * b : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos ha hb
  let S := Finset.univ.filter (fun E : BipartiteMatrix a b =>
    ε ≤ |(bipartiteLinkCount E : ℝ) / ((a * b : ℕ) : ℝ) - gibbsLinkProb c₁ β|)
  have hmarkov : (((a * b : ℕ) : ℝ) * ε) ^ 2 * (∑ E ∈ S, gibbsProb a b c₀ c₁ β E) ≤
      ∑ E : BipartiteMatrix a b,
        gibbsProb a b c₀ c₁ β E *
          ((bipartiteLinkCount E : ℝ) - ((a * b : ℕ) : ℝ) * gibbsLinkProb c₁ β) ^ 2 := by
    rw [Finset.mul_sum]
    calc
      ∑ E ∈ S, (((a * b : ℕ) : ℝ) * ε) ^ 2 * gibbsProb a b c₀ c₁ β E
        ≤ ∑ E ∈ S, gibbsProb a b c₀ c₁ β E *
            ((bipartiteLinkCount E : ℝ) - ((a * b : ℕ) : ℝ) * gibbsLinkProb c₁ β) ^ 2 := by
          refine Finset.sum_le_sum fun E hE => ?_
          have hmem : ε ≤ |(bipartiteLinkCount E : ℝ) / ((a * b : ℕ) : ℝ) -
              gibbsLinkProb c₁ β| := (Finset.mem_filter.mp hE).2
          have hdiff : ((a * b : ℕ) : ℝ) * ε ≤
              |(bipartiteLinkCount E : ℝ) - ((a * b : ℕ) : ℝ) * gibbsLinkProb c₁ β| := by
            have heq : (bipartiteLinkCount E : ℝ) - ((a * b : ℕ) : ℝ) * gibbsLinkProb c₁ β =
                ((a * b : ℕ) : ℝ) *
                  ((bipartiteLinkCount E : ℝ) / ((a * b : ℕ) : ℝ) - gibbsLinkProb c₁ β) := by
              field_simp [hab.ne']
            rw [heq, abs_mul, abs_of_pos hab]
            exact mul_le_mul_of_nonneg_left hmem hab.le
          have hsq : (((a * b : ℕ) : ℝ) * ε) ^ 2 ≤
              ((bipartiteLinkCount E : ℝ) - ((a * b : ℕ) : ℝ) * gibbsLinkProb c₁ β) ^ 2 := by
            rw [← sq_abs ((bipartiteLinkCount E : ℝ) - ((a * b : ℕ) : ℝ) * gibbsLinkProb c₁ β)]
            exact pow_le_pow_left₀ (by positivity) hdiff 2
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hsq (gibbsProb_nonneg a b c₀ c₁ β E)
      _ ≤ ∑ E : BipartiteMatrix a b, gibbsProb a b c₀ c₁ β E *
            ((bipartiteLinkCount E : ℝ) - ((a * b : ℕ) : ℝ) * gibbsLinkProb c₁ β) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun E _ _ => mul_nonneg (gibbsProb_nonneg a b c₀ c₁ β E) (sq_nonneg _)
  rw [gibbs_variance_linkCount] at hmarkov
  have hden : 0 < (((a * b : ℕ) : ℝ) * ε) ^ 2 := by positivity
  have h1 : (∑ E ∈ S, gibbsProb a b c₀ c₁ β E) ≤
      (((a * b : ℕ) : ℝ) * gibbsLinkProb c₁ β * (1 - gibbsLinkProb c₁ β)) /
        (((a * b : ℕ) : ℝ) * ε) ^ 2 :=
    (le_div_iff₀' hden).mpr hmarkov
  refine h1.trans (le_of_eq ?_)
  field_simp [hab.ne', hε.ne']

theorem mul_le_add_sq_div_four (a b : ℕ) :
    ((a * b : ℕ) : ℝ) ≤ (((a + b : ℕ) : ℝ)) ^ 2 / 4 := by
  push_cast
  nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ))]

def denseTwoLayerPartitionFn (a b : ℕ) (c₀ c₁ β δ : ℝ) : ℝ :=
  ∑ E ∈ Finset.univ.filter (fun E : BipartiteMatrix a b =>
    δ * (((a + b : ℕ) : ℝ)) ^ 2 ≤ (bipartiteLinkCount E : ℝ)),
    Real.exp (β * twoLayerAction c₀ c₁ E)

def sparseTwoLayerPartitionFn (a b : ℕ) (c₀ c₁ β B : ℝ) : ℝ :=
  ∑ E ∈ Finset.univ.filter (fun E : BipartiteMatrix a b =>
    (bipartiteLinkCount E : ℝ) ≤ B),
    Real.exp (β * twoLayerAction c₀ c₁ E)

def denseToSparseRatio (a b : ℕ) (c₀ c₁ β δ B : ℝ) : ℝ :=
  denseTwoLayerPartitionFn a b c₀ c₁ β δ / sparseTwoLayerPartitionFn a b c₀ c₁ β B

theorem sparseTwoLayerPartitionFn_ge_antichain (a b : ℕ) (c₀ c₁ β : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    Real.exp (β * c₀ * ((a + b : ℕ) : ℝ)) ≤ sparseTwoLayerPartitionFn a b c₀ c₁ β B := by
  let E₀ : BipartiteMatrix a b := fun _ _ => false
  have hlink0 : bipartiteLinkCount E₀ = 0 := by simp [bipartiteLinkCount, E₀]
  have hmem : E₀ ∈ Finset.univ.filter (fun E : BipartiteMatrix a b =>
      (bipartiteLinkCount E : ℝ) ≤ B) := by
    simp [hlink0, hB]
  have hact : Real.exp (β * twoLayerAction c₀ c₁ E₀) =
      Real.exp (β * c₀ * ((a + b : ℕ) : ℝ)) := by
    simp [twoLayerAction, hlink0, mul_assoc]
  rw [← hact]
  exact Finset.single_le_sum (fun E _ => (Real.exp_pos _).le) hmem

theorem sparseTwoLayerPartitionFn_pos (a b : ℕ) (c₀ c₁ β : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    0 < sparseTwoLayerPartitionFn a b c₀ c₁ β B :=
  lt_of_lt_of_le (Real.exp_pos _) (sparseTwoLayerPartitionFn_ge_antichain a b c₀ c₁ β hB)

theorem denseTwoLayerPartitionFn_le (a b : ℕ) (c₀ : ℝ) {c₁ β : ℝ} (hc₁ : 0 < c₁) (hβ : 0 < β)
    (δ : ℝ) :
    denseTwoLayerPartitionFn a b c₀ c₁ β δ ≤
      Real.exp (β * c₀ * ((a + b : ℕ) : ℝ)) *
        Real.exp (-((β * c₁ * δ - Real.log 2 / 4) * (((a + b : ℕ) : ℝ)) ^ 2)) := by
  let S := Finset.univ.filter (fun E : BipartiteMatrix a b =>
    δ * (((a + b : ℕ) : ℝ)) ^ 2 ≤ (bipartiteLinkCount E : ℝ))
  have hterm : ∀ E ∈ S,
      Real.exp (β * twoLayerAction c₀ c₁ E) ≤
        Real.exp (β * c₀ * ((a + b : ℕ) : ℝ) - β * c₁ * δ * (((a + b : ℕ) : ℝ)) ^ 2) := by
    intro E hE
    have hge : δ * (((a + b : ℕ) : ℝ)) ^ 2 ≤ (bipartiteLinkCount E : ℝ) :=
      (Finset.mem_filter.mp hE).2
    apply Real.exp_le_exp.mpr
    unfold twoLayerAction
    have hprod : β * c₁ * (δ * (((a + b : ℕ) : ℝ)) ^ 2) ≤
        β * c₁ * (bipartiteLinkCount E : ℝ) :=
      mul_le_mul_of_nonneg_left hge (mul_pos hβ hc₁).le
    linarith
  have hcard : (S.card : ℝ) ≤ Real.exp ((Real.log 2 / 4) * (((a + b : ℕ) : ℝ)) ^ 2) := by
    have h1 : S.card ≤ 2 ^ (a * b) := by
      calc
        S.card ≤ (Finset.univ : Finset (BipartiteMatrix a b)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ (a * b) := by
          simp only [BipartiteMatrix, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
            Fintype.card_fin, Finset.prod_const, ← pow_mul, mul_comm]
    have h2 : (S.card : ℝ) ≤ (2 : ℝ) ^ (a * b) := by exact_mod_cast h1
    have h3 : (2 : ℝ) ^ (a * b) = Real.exp (((a * b : ℕ) : ℝ) * Real.log 2) := by
      rw [mul_comm (((a * b : ℕ) : ℝ)), Real.exp_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
    have h4 : ((a * b : ℕ) : ℝ) * Real.log 2 ≤ (Real.log 2 / 4) * (((a + b : ℕ) : ℝ)) ^ 2 := by
      have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hmul := mul_le_mul_of_nonneg_right (mul_le_add_sq_div_four a b) hlog
      linarith
    exact h2.trans (h3.le.trans (Real.exp_le_exp.mpr h4))
  calc
    denseTwoLayerPartitionFn a b c₀ c₁ β δ
      ≤ ∑ _E ∈ S, Real.exp (β * c₀ * ((a + b : ℕ) : ℝ) -
          β * c₁ * δ * (((a + b : ℕ) : ℝ)) ^ 2) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * Real.exp (β * c₀ * ((a + b : ℕ) : ℝ) -
          β * c₁ * δ * (((a + b : ℕ) : ℝ)) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp ((Real.log 2 / 4) * (((a + b : ℕ) : ℝ)) ^ 2) *
          Real.exp (β * c₀ * ((a + b : ℕ) : ℝ) -
            β * c₁ * δ * (((a + b : ℕ) : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    _ = Real.exp (β * c₀ * ((a + b : ℕ) : ℝ)) *
          Real.exp (-((β * c₁ * δ - Real.log 2 / 4) * (((a + b : ℕ) : ℝ)) ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

theorem denseTwoLayerPartitionFn_le_sparse_mul_exp (a b : ℕ) (c₀ : ℝ) {c₁ β B : ℝ}
    (hc₁ : 0 < c₁) (hβ : 0 < β) (hB : 0 ≤ B) (δ : ℝ) :
    denseTwoLayerPartitionFn a b c₀ c₁ β δ ≤
      sparseTwoLayerPartitionFn a b c₀ c₁ β B *
        Real.exp (-((β * c₁ * δ - Real.log 2 / 4) * (((a + b : ℕ) : ℝ)) ^ 2)) := by
  exact (denseTwoLayerPartitionFn_le a b c₀ hc₁ hβ δ).trans
    (mul_le_mul_of_nonneg_right (sparseTwoLayerPartitionFn_ge_antichain a b c₀ c₁ β hB)
      (Real.exp_pos _).le)

theorem dense_div_sparse_exp_bound (a b : ℕ) (c₀ : ℝ) {c₁ β B : ℝ}
    (hc₁ : 0 < c₁) (hβ : 0 < β) (hB : 0 ≤ B) (δ : ℝ) :
    denseToSparseRatio a b c₀ c₁ β δ B ≤
      Real.exp (-((β * c₁ * δ - Real.log 2 / 4) * (((a + b : ℕ) : ℝ)) ^ 2)) := by
  unfold denseToSparseRatio
  exact (div_le_iff₀ (sparseTwoLayerPartitionFn_pos a b c₀ c₁ β hB)).mpr
    (by
      rw [mul_comm]
      exact denseTwoLayerPartitionFn_le_sparse_mul_exp a b c₀ hc₁ hβ hB δ)

theorem dense_gibbs_prob_exp_bound (a b : ℕ) (c₀ : ℝ) {c₁ β : ℝ}
    (hc₁ : 0 < c₁) (hβ : 0 < β) (δ : ℝ) :
    (∑ E ∈ Finset.univ.filter (fun E : BipartiteMatrix a b =>
        δ * (((a + b : ℕ) : ℝ)) ^ 2 ≤ (bipartiteLinkCount E : ℝ)),
      gibbsProb a b c₀ c₁ β E) ≤
      Real.exp (-((β * c₁ * δ - Real.log 2 / 4) * (((a + b : ℕ) : ℝ)) ^ 2)) := by
  have hsum : (∑ E ∈ Finset.univ.filter (fun E : BipartiteMatrix a b =>
      δ * (((a + b : ℕ) : ℝ)) ^ 2 ≤ (bipartiteLinkCount E : ℝ)),
      gibbsProb a b c₀ c₁ β E) =
      denseTwoLayerPartitionFn a b c₀ c₁ β δ / twoLayerPartitionFn a b c₀ c₁ β := by
    unfold gibbsProb denseTwoLayerPartitionFn
    rw [← Finset.sum_div]
  rw [hsum, div_le_iff₀ (twoLayerPartitionFn_pos a b c₀ c₁ β)]
  have hZ : Real.exp (β * c₀ * ((a + b : ℕ) : ℝ)) ≤ twoLayerPartitionFn a b c₀ c₁ β := by
    rw [twoLayerPartitionFn_eq_closed_form]
    have h1 : (1 : ℝ) ≤ (1 + Real.exp (-(β * c₁))) ^ (a * b) :=
      one_le_pow₀ (by linarith [Real.exp_pos (-(β * c₁))])
    nlinarith [Real.exp_pos (β * c₀ * ((a + b : ℕ) : ℝ))]
  calc
    denseTwoLayerPartitionFn a b c₀ c₁ β δ
      ≤ Real.exp (β * c₀ * ((a + b : ℕ) : ℝ)) *
          Real.exp (-((β * c₁ * δ - Real.log 2 / 4) * (((a + b : ℕ) : ℝ)) ^ 2)) :=
        denseTwoLayerPartitionFn_le a b c₀ hc₁ hβ δ
    _ ≤ Real.exp (-((β * c₁ * δ - Real.log 2 / 4) * (((a + b : ℕ) : ℝ)) ^ 2)) *
          twoLayerPartitionFn a b c₀ c₁ β := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hZ (Real.exp_pos _).le

private theorem tendsto_exp_neg_const_mul_sq {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun n : ℕ => Real.exp (-(κ * (n : ℝ) ^ 2))) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun n : ℕ => κ * (n : ℝ) ^ 2) atTop atTop :=
    hsq.const_mul_atTop hκ
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmul)

theorem dense_div_sparse_tendsto_zero (a b : ℕ → ℕ) (hab : ∀ n, a n + b n = n)
    (c₀ : ℝ) {c₁ β δ : ℝ} (hc₁ : 0 < c₁) (hδ : 0 < δ)
    (hβ : Real.log 2 / (4 * c₁ * δ) < β) (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) :
    Tendsto (fun n : ℕ => denseToSparseRatio (a n) (b n) c₀ c₁ β δ (B n)) atTop (𝓝 0) := by
  have hβpos : 0 < β :=
    lt_trans (div_pos (Real.log_pos (by norm_num)) (by positivity)) hβ
  have hκ : 0 < β * c₁ * δ - Real.log 2 / 4 := by
    have h1 : Real.log 2 < β * (4 * c₁ * δ) := (div_lt_iff₀ (by positivity)).mp hβ
    linarith
  refine squeeze_zero (fun n => by
    unfold denseToSparseRatio denseTwoLayerPartitionFn
    exact div_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
      (sparseTwoLayerPartitionFn_pos _ _ _ _ _ (hB n)).le)
    (fun n => by
      have h := dense_div_sparse_exp_bound (a n) (b n) c₀ hc₁ hβpos (hB n) δ
      rwa [hab n] at h)
    (tendsto_exp_neg_const_mul_sq hκ)

theorem dense_div_sparseOrder_exp_bound (a b : ℕ) (c₀ : ℝ) {c₁ β C : ℝ}
    (hc₁ : 0 < c₁) (hβ : 0 < β) (δ : ℝ) (E_sp : BipartiteMatrix a b)
    (hsp : (bipartiteLinkCount E_sp : ℝ) ≤ C * (((a + b : ℕ) : ℝ)) ^ ((3 : ℝ) / 2)) :
    denseTwoLayerPartitionFn a b c₀ c₁ β δ / Real.exp (β * twoLayerAction c₀ c₁ E_sp) ≤
      Real.exp (-((β * c₁ * δ - Real.log 2 / 4) * (((a + b : ℕ) : ℝ)) ^ 2) +
        β * c₁ * C * (((a + b : ℕ) : ℝ)) ^ ((3 : ℝ) / 2)) := by
  rw [div_le_iff₀ (Real.exp_pos _)]
  have hsp_lb : Real.exp (β * c₀ * ((a + b : ℕ) : ℝ) -
      β * c₁ * C * (((a + b : ℕ) : ℝ)) ^ ((3 : ℝ) / 2)) ≤
      Real.exp (β * twoLayerAction c₀ c₁ E_sp) := by
    apply Real.exp_le_exp.mpr
    unfold twoLayerAction
    have hmul : β * c₁ * (bipartiteLinkCount E_sp : ℝ) ≤
        β * c₁ * (C * (((a + b : ℕ) : ℝ)) ^ ((3 : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left hsp (mul_pos hβ hc₁).le
    linarith
  calc
    denseTwoLayerPartitionFn a b c₀ c₁ β δ
      ≤ Real.exp (β * c₀ * ((a + b : ℕ) : ℝ)) *
          Real.exp (-((β * c₁ * δ - Real.log 2 / 4) * (((a + b : ℕ) : ℝ)) ^ 2)) :=
        denseTwoLayerPartitionFn_le a b c₀ hc₁ hβ δ
    _ = Real.exp (-((β * c₁ * δ - Real.log 2 / 4) * (((a + b : ℕ) : ℝ)) ^ 2) +
          β * c₁ * C * (((a + b : ℕ) : ℝ)) ^ ((3 : ℝ) / 2)) *
        Real.exp (β * c₀ * ((a + b : ℕ) : ℝ) -
          β * c₁ * C * (((a + b : ℕ) : ℝ)) ^ ((3 : ℝ) / 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsp_lb (Real.exp_pos _).le

theorem dense_div_sparseOrder_tendsto_zero (a b : ℕ → ℕ) (hab : ∀ n, a n + b n = n)
    (c₀ : ℝ) {c₁ β δ : ℝ} (C : ℝ) (hc₁ : 0 < c₁) (hδ : 0 < δ)
    (hβ : Real.log 2 / (4 * c₁ * δ) < β)
    (E_sp : ∀ n, BipartiteMatrix (a n) (b n))
    (hsp : ∀ n, (bipartiteLinkCount (E_sp n) : ℝ) ≤ C * (n : ℝ) ^ ((3 : ℝ) / 2)) :
    Tendsto (fun n : ℕ =>
      denseTwoLayerPartitionFn (a n) (b n) c₀ c₁ β δ /
        Real.exp (β * twoLayerAction c₀ c₁ (E_sp n))) atTop (𝓝 0) := by
  have hβpos : 0 < β :=
    lt_trans (div_pos (Real.log_pos (by norm_num)) (by positivity)) hβ
  have hκ : 0 < β * c₁ * δ - Real.log 2 / 4 := by
    have h1 : Real.log 2 < β * (4 * c₁ * δ) := (div_lt_iff₀ (by positivity)).mp hβ
    linarith
  let κ := β * c₁ * δ - Real.log 2 / 4
  let A := β * c₁ * C
  have hdom : ∀ᶠ n : ℕ in atTop,
      -(κ * (n : ℝ) ^ 2) + A * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ -(κ / 2 * (n : ℝ) ^ 2) := by
    have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hsqrt.eventually_ge_atTop (2 * A / κ), eventually_ge_atTop 1] with n hn h1
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hpow : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) := by
      rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add (by exact_mod_cast h1),
        Real.rpow_one, Real.sqrt_eq_rpow]
    have hnsq : (n : ℝ) ^ 2 = (n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by
      rw [mul_assoc, Real.mul_self_sqrt hn0, sq]
    have hA : A ≤ κ / 2 * Real.sqrt (n : ℝ) := by
      have hdiv := (div_le_iff₀ hκ).mp hn
      dsimp only [κ] at hdiv ⊢
      linarith
    have hmul : A * ((n : ℝ) * Real.sqrt (n : ℝ)) ≤
        (κ / 2 * Real.sqrt (n : ℝ)) * ((n : ℝ) * Real.sqrt (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hA (by positivity)
    rw [hpow]
    have hcmp : (κ / 2 * Real.sqrt (n : ℝ)) * ((n : ℝ) * Real.sqrt (n : ℝ)) =
        κ / 2 * (n : ℝ) ^ 2 := by
      rw [hnsq]; ring
    linarith
  refine squeeze_zero' (Eventually.of_forall fun n => by
    unfold denseTwoLayerPartitionFn
    exact div_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (Real.exp_pos _).le)
    ?_ (tendsto_exp_neg_const_mul_sq (half_pos hκ))
  filter_upwards [hdom] with n hn
  have hb := dense_div_sparseOrder_exp_bound (a n) (b n) c₀ hc₁ hβpos δ (E_sp n)
    (by rw [hab n]; exact hsp n)
  rw [hab n] at hb
  exact hb.trans (Real.exp_le_exp.mpr hn)

theorem real_weight_dense_suppression_2d (a b : ℕ → ℕ) (hab : ∀ n, a n + b n = n)
    {β δ : ℝ} (hδ : 0 < δ) (hβ : Real.log 2 / (8 * δ) < β)
    (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) :
    Tendsto (fun n : ℕ => denseToSparseRatio (a n) (b n) 1 2 β δ (B n)) atTop (𝓝 0) :=
  dense_div_sparse_tendsto_zero a b hab 1 (by norm_num) hδ
    (by convert hβ using 1; ring) B hB

theorem real_weight_dense_suppression_4d (a b : ℕ → ℕ) (hab : ∀ n, a n + b n = n)
    {β δ : ℝ} (hδ : 0 < δ) (hβ : Real.sqrt 6 * Real.log 2 / (16 * δ) < β)
    (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) :
    Tendsto (fun n : ℕ => denseToSparseRatio (a n) (b n) bdCoeff4 bdCoeff4 β δ (B n))
      atTop (𝓝 0) := by
  refine dense_div_sparse_tendsto_zero a b hab bdCoeff4 bdCoeff4_pos hδ ?_ B hB
  convert hβ using 1
  unfold bdCoeff4
  have h6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h6, hδ.ne']
  ring

def fullTwoLayerDensePartitionFn (n : ℕ) (c₀ c₁ β δ : ℝ) : ℝ :=
  ∑ S : Finset (Fin n), denseTwoLayerPartitionFn S.card (n - S.card) c₀ c₁ β δ

def fullTwoLayerSparsePartitionFn (n : ℕ) (c₀ c₁ β B : ℝ) : ℝ :=
  ∑ S : Finset (Fin n), sparseTwoLayerPartitionFn S.card (n - S.card) c₀ c₁ β B

def fullTwoLayerDenseToSparseRatio (n : ℕ) (c₀ c₁ β δ B : ℝ) : ℝ :=
  fullTwoLayerDensePartitionFn n c₀ c₁ β δ / fullTwoLayerSparsePartitionFn n c₀ c₁ β B

theorem fullTwoLayer_dense_div_sparse_bound (n : ℕ) (c₀ : ℝ) {c₁ β B : ℝ}
    (hc₁ : 0 < c₁) (hβ : 0 < β) (hB : 0 ≤ B) (δ : ℝ) :
    fullTwoLayerDenseToSparseRatio n c₀ c₁ β δ B ≤
      Real.exp (Real.log 2 * (n : ℝ) - (β * c₁ * δ - Real.log 2 / 4) * (n : ℝ) ^ 2) := by
  have hsp_pos : 0 < fullTwoLayerSparsePartitionFn n c₀ c₁ β B := by
    unfold fullTwoLayerSparsePartitionFn
    have h0 := sparseTwoLayerPartitionFn_pos 0 (n - 0) c₀ c₁ β hB
    exact lt_of_lt_of_le h0
      (Finset.single_le_sum (fun S _ => (sparseTwoLayerPartitionFn_pos _ _ _ _ _ hB).le)
        (Finset.mem_univ (∅ : Finset (Fin n))))
  have hsp_ge : Real.exp (β * c₀ * (n : ℝ)) ≤ fullTwoLayerSparsePartitionFn n c₀ c₁ β B := by
    unfold fullTwoLayerSparsePartitionFn
    have h0 := sparseTwoLayerPartitionFn_ge_antichain 0 (n - 0) c₀ c₁ β hB
    simp only [Nat.sub_zero, zero_add] at h0
    exact h0.trans (Finset.single_le_sum
      (fun S _ => (sparseTwoLayerPartitionFn_pos _ _ _ _ _ hB).le)
      (Finset.mem_univ (∅ : Finset (Fin n))))
  have hnum_le : fullTwoLayerDensePartitionFn n c₀ c₁ β δ ≤
      (2 : ℝ) ^ n * (Real.exp (β * c₀ * (n : ℝ)) *
        Real.exp (-((β * c₁ * δ - Real.log 2 / 4) * (n : ℝ) ^ 2))) := by
    unfold fullTwoLayerDensePartitionFn
    have hterm : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))),
        denseTwoLayerPartitionFn S.card (n - S.card) c₀ c₁ β δ ≤
          Real.exp (β * c₀ * (n : ℝ)) *
            Real.exp (-((β * c₁ * δ - Real.log 2 / 4) * (n : ℝ) ^ 2)) := by
      intro S _
      have hcard : S.card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ S
      have h := denseTwoLayerPartitionFn_le S.card (n - S.card) c₀ hc₁ hβ δ
      rwa [Nat.add_sub_of_le hcard] at h
    calc
      ∑ S : Finset (Fin n), denseTwoLayerPartitionFn S.card (n - S.card) c₀ c₁ β δ
        ≤ ∑ _S : Finset (Fin n), Real.exp (β * c₀ * (n : ℝ)) *
            Real.exp (-((β * c₁ * δ - Real.log 2 / 4) * (n : ℝ) ^ 2)) :=
          Finset.sum_le_sum hterm
      _ = (2 : ℝ) ^ n * (Real.exp (β * c₀ * (n : ℝ)) *
            Real.exp (-((β * c₁ * δ - Real.log 2 / 4) * (n : ℝ) ^ 2))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  unfold fullTwoLayerDenseToSparseRatio
  rw [div_le_iff₀ hsp_pos]
  have h2n : (2 : ℝ) ^ n = Real.exp (Real.log 2 * (n : ℝ)) := by
    rw [Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
  rw [h2n] at hnum_le
  calc
    fullTwoLayerDensePartitionFn n c₀ c₁ β δ
      ≤ Real.exp (Real.log 2 * (n : ℝ) - (β * c₁ * δ - Real.log 2 / 4) * (n : ℝ) ^ 2) *
          Real.exp (β * c₀ * (n : ℝ)) := by
        refine hnum_le.trans (le_of_eq ?_)
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsp_ge (Real.exp_pos _).le

theorem fullTwoLayer_dense_div_sparse_tendsto_zero (c₀ : ℝ) {c₁ β δ : ℝ}
    (hc₁ : 0 < c₁) (hδ : 0 < δ) (hβ : Real.log 2 / (4 * c₁ * δ) < β)
    (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) :
    Tendsto (fun n : ℕ => fullTwoLayerDenseToSparseRatio n c₀ c₁ β δ (B n)) atTop (𝓝 0) := by
  have hβpos : 0 < β :=
    lt_trans (div_pos (Real.log_pos (by norm_num)) (by positivity)) hβ
  have hκ : 0 < β * c₁ * δ - Real.log 2 / 4 := by
    have h1 : Real.log 2 < β * (4 * c₁ * δ) := (div_lt_iff₀ (by positivity)).mp hβ
    linarith
  let κ := β * c₁ * δ - Real.log 2 / 4
  have hdom : ∀ᶠ n : ℕ in atTop,
      Real.log 2 * (n : ℝ) - κ * (n : ℝ) ^ 2 ≤ -(κ / 2 * (n : ℝ) ^ 2) := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (2 * Real.log 2 / κ)] with n hn
    have h1 : Real.log 2 ≤ κ / 2 * (n : ℝ) := by
      have hdiv := (div_le_iff₀ hκ).mp hn
      dsimp only [κ] at hdiv ⊢
      linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  refine squeeze_zero' (Eventually.of_forall fun n => by
    unfold fullTwoLayerDenseToSparseRatio fullTwoLayerDensePartitionFn fullTwoLayerSparsePartitionFn
    exact div_nonneg
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
      (Finset.sum_nonneg fun _ _ => (sparseTwoLayerPartitionFn_pos _ _ _ _ _ (hB n)).le))
    ?_ (tendsto_exp_neg_const_mul_sq (half_pos hκ))
  filter_upwards [hdom] with n hn
  exact (fullTwoLayer_dense_div_sparse_bound n c₀ hc₁ hβpos (hB n) δ).trans (Real.exp_le_exp.mpr hn)

def krBotLayer (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i.val < n / 4

def krMidLayer (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => n / 4 ≤ i.val ∧ i.val < n / 4 + n / 2

def krTopLayer (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => n / 4 + n / 2 ≤ i.val

def krTopSize (n : ℕ) : ℕ := n - n / 4 - n / 2

theorem krLayers_disjoint (n : ℕ) :
    Disjoint (krBotLayer n) (krMidLayer n) ∧
    Disjoint (krBotLayer n) (krTopLayer n) ∧
    Disjoint (krMidLayer n) (krTopLayer n) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [Finset.disjoint_left] <;>
    intro x h1 h2 <;> simp only [krBotLayer, krMidLayer, krTopLayer, Finset.mem_filter,
      Finset.mem_univ, true_and] at h1 h2 <;> omega

theorem krLayers_card (n : ℕ) :
    (krBotLayer n).card = n / 4 ∧
    (krMidLayer n).card = n / 2 ∧
    (krTopLayer n).card = krTopSize n ∧
    (n + 3) / 4 ≤ krTopSize n ∧
    n / 4 + n / 2 + krTopSize n = n := by
  have hbot : (krBotLayer n).card = n / 4 := by
    have hbij : (krBotLayer n).card = (Finset.univ : Finset (Fin (n / 4))).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
    simpa [Fintype.card_fin] using hbij
  have hmid : (krMidLayer n).card = n / 2 := by
    have hbij : (krMidLayer n).card = (Finset.univ : Finset (Fin (n / 2))).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val - n / 4, by
          have := (Finset.mem_filter.mp hi).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have hv : a.val - n / 4 = b.val - n / 4 := by simpa using congrArg Fin.val h
          exact Fin.ext (by omega))
        (fun j _ => ⟨⟨n / 4 + j.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, Fin.ext (by simp)⟩)
    simpa [Fintype.card_fin] using hbij
  have htop : (krTopLayer n).card = krTopSize n := by
    have hbij : (krTopLayer n).card = (Finset.univ : Finset (Fin (krTopSize n))).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val - (n / 4 + n / 2), by
          have := (Finset.mem_filter.mp hi).2; unfold krTopSize; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have hv : a.val - (n / 4 + n / 2) = b.val - (n / 4 + n / 2) := by
            simpa using congrArg Fin.val h
          exact Fin.ext (by omega))
        (fun j _ => ⟨⟨n / 4 + n / 2 + j.val, by
            have := j.isLt; unfold krTopSize at this; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, Fin.ext (by simp)⟩)
    simpa [Fintype.card_fin] using hbij
  refine ⟨hbot, hmid, htop, ?_, ?_⟩ <;> unfold krTopSize <;> omega

theorem kr_exponent_eq_quarter_sq (n : ℕ) :
    (n / 4) * (n / 2) + (n / 2) * krTopSize n = n ^ 2 / 4 := by
  have hsum : n / 4 + krTopSize n = (n + 1) / 2 := by unfold krTopSize; omega
  have hmul : (n / 4) * (n / 2) + (n / 2) * krTopSize n = (n / 2) * ((n + 1) / 2) := by
    rw [← hsum]; ring
  rw [hmul]
  rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
  · have h1 : 2 * q / 2 = q := by omega
    have h2 : (2 * q + 1) / 2 = q := by omega
    have h3 : (2 * q) ^ 2 / 4 = q * q := by
      rw [show (2 * q) ^ 2 = 4 * (q * q) by ring, Nat.mul_div_cancel_left _ (by decide)]
    rw [h1, h2, h3]
  · have h1 : (2 * q + 1) / 2 = q := by omega
    have h2 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
    have h3 : (2 * q + 1) ^ 2 / 4 = q * (q + 1) := by
      rw [show (2 * q + 1) ^ 2 = 4 * (q * (q + 1)) + 1 by ring]
      omega
    rw [h1, h2, h3]

theorem threeLayer_fixedPartition_ncard (n : ℕ) :
    (ThreeLayer.layeredOrders (krBotLayer n) (krMidLayer n) (krTopLayer n)
      (krLayers_disjoint n).1 (krLayers_disjoint n).2.1 (krLayers_disjoint n).2.2).ncard =
      2 ^ ((n / 4) * (n / 2) + (n / 2) * krTopSize n) ∧
    2 ^ ((n / 4) * (n / 2) + (n / 2) * ((n + 3) / 4)) ≤
      2 ^ ((n / 4) * (n / 2) + (n / 2) * krTopSize n) ∧
    2 ^ (n ^ 2 / 4) ≤ ThreeLayer.orderCount n := by
  obtain ⟨hbot, hmid, htop, hge, _⟩ := krLayers_card n
  have hnc := ThreeLayer.layeredOrders_ncard (krLayers_disjoint n).1
    (krLayers_disjoint n).2.1 (krLayers_disjoint n).2.2
  rw [hbot, hmid, htop] at hnc
  have hexp : n / 2 * (n / 4 + krTopSize n) = n / 4 * (n / 2) + n / 2 * krTopSize n := by ring
  rw [hexp] at hnc
  refine ⟨hnc, ?_, ?_⟩
  · exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  · rw [← kr_exponent_eq_quarter_sq, ← hnc]
    have _ := ThreeLayer.finite_partialOrder (α := Fin n)
    exact Set.ncard_le_card _

private theorem twelve_mul_sq_lt_two_pow {h : ℕ} (hh : 12 ≤ h) : 12 * h ^ 2 < 2 ^ h := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ h hh ih =>
    calc 12 * (h + 1) ^ 2 ≤ 2 * (12 * h ^ 2) := by nlinarith
      _ < 2 * 2 ^ h := by omega
      _ = 2 ^ (h + 1) := by rw [pow_succ]; ring

theorem twoLayerCount_lt_threeLayerCount {n : ℕ} (hn : 23 ≤ n) :
    ThreeLayer.twoLayerCount n < ThreeLayer.threeLayerCount n := by
  have h := ThreeLayer.twoLayerCount_mul_two_pow_le hn
  have h12 : 12 ≤ (n + 1) / 2 := by omega
  have hpow := twelve_mul_sq_lt_two_pow h12
  have hpos := ThreeLayer.twoLayerCount_pos n
  nlinarith

theorem threeLayerCount_gt_two_pow_quarter_sq {n : ℕ} (hn : 23 ≤ n) :
    2 ^ (n ^ 2 / 4) < ThreeLayer.threeLayerCount n := by
  have h := ThreeLayer.threeLayerCount_lower hn
  have hsq : (n / 2) * ((n + 1) / 2) = n ^ 2 / 4 := by
    have hsum : n / 4 + krTopSize n = (n + 1) / 2 := by unfold krTopSize; omega
    rw [← kr_exponent_eq_quarter_sq, ← hsum]
    ring
  rw [hsq] at h
  have h12 : 12 ≤ (n + 1) / 2 := by omega
  have hpow := twelve_mul_sq_lt_two_pow h12
  have hdom : 2 * (n + 1) * ((n + 1) / 2 + 1) < 2 ^ n * 2 ^ ((n + 1) / 2) := by
    have hle : 2 * (n + 1) * ((n + 1) / 2 + 1) ≤ 12 * ((n + 1) / 2) ^ 2 := by
      have ha : n + 1 ≤ 2 * ((n + 1) / 2) + 1 := by omega
      generalize (n + 1) / 2 = m at ha h12 ⊢
      nlinarith
    have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    nlinarith
  have hpos : 0 < 2 ^ (n ^ 2 / 4) := Nat.two_pow_pos _
  by_contra hle
  push Not at hle
  have h1 := Nat.mul_le_mul_left (2 * (n + 1) * ((n + 1) / 2 + 1)) hle
  have h2 := Nat.mul_lt_mul_of_pos_right hdom hpos
  omega

set_option genInjectivity false in
set_option genSizeOfSpec false in
inductive Hourglass (m : ℕ) : Type
  | bot (i : Fin m)
  | mid
  | top (j : Fin m)
  deriving DecidableEq

def hourglassEquiv (m : ℕ) : Hourglass m ≃ Fin m ⊕ Unit ⊕ Fin m where
  toFun
    | .bot i => Sum.inl i
    | .mid => Sum.inr (Sum.inl ())
    | .top j => Sum.inr (Sum.inr j)
  invFun
    | Sum.inl i => .bot i
    | Sum.inr (Sum.inl ()) => .mid
    | Sum.inr (Sum.inr j) => .top j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with i | ⟨⟨⟩ | j⟩ <;> rfl

scoped instance hourglass_fintype (m : ℕ) : Fintype (Hourglass m) :=
  Fintype.ofEquiv _ (hourglassEquiv m).symm

def hourglassLE {m : ℕ} : Hourglass m → Hourglass m → Prop
  | .bot i, .bot j => i = j
  | .bot _, .mid => True
  | .bot _, .top _ => True
  | .mid, .bot _ => False
  | .mid, .mid => True
  | .mid, .top _ => True
  | .top _, .bot _ => False
  | .top _, .mid => False
  | .top i, .top j => i = j

scoped instance hourglass_partialOrder (m : ℕ) : PartialOrder (Hourglass m) where
  le := hourglassLE
  le_refl x := by cases x <;> simp [hourglassLE]
  le_trans x y z h1 h2 := by
    cases x <;> cases y <;> cases z <;> simp_all [hourglassLE]
  le_antisymm x y h1 h2 := by
    cases x <;> cases y <;> simp_all [hourglassLE]

scoped instance hourglass_decidableLE (m : ℕ) : DecidableLE (Hourglass m) := by
  intro x y
  change Decidable (hourglassLE x y)
  cases x <;> cases y <;> simp only [hourglassLE] <;> infer_instance

scoped instance hourglass_locallyFinite (m : ℕ) : LocallyFiniteOrder (Hourglass m) :=
  LocallyFiniteOrder.ofIcc' (Hourglass m)
    (fun x y => Finset.univ.filter fun z => x ≤ z ∧ z ≤ y)
    (fun x y z => by simp)

scoped instance hourglass_causalSet (m : ℕ) : CausalSet (Hourglass m) where
  toPartialOrder := hourglass_partialOrder m
  toLocallyFiniteOrder := hourglass_locallyFinite m
  countable := Finite.to_countable

theorem card_hourglass (m : ℕ) : Fintype.card (Hourglass m) = 2 * m + 1 := by
  rw [Fintype.card_congr (hourglassEquiv m)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  ring

theorem hourglass_not_isTwoLayer {m : ℕ} (hm : 1 ≤ m) : ¬ IsTwoLayer (Hourglass m) := by
  intro h2
  let b0 : Hourglass m := .bot ⟨0, hm⟩
  let t0 : Hourglass m := .top ⟨0, hm⟩
  have h1 : b0 < .mid := ⟨trivial, by intro h; exact h⟩
  have h2' : (.mid : Hourglass m) < t0 := ⟨trivial, by intro h; exact h⟩
  exact h2 b0 .mid t0 ⟨h1, h2'⟩

private theorem hourglass_openInterval_bot_top {m : ℕ} (i j : Fin m) :
    openCausalInterval (Hourglass.bot i) (Hourglass.top j) = {Hourglass.mid} := by
  ext z
  simp only [openCausalInterval, causalInterval, Finset.mem_filter, Finset.mem_Icc,
    Finset.mem_singleton]
  cases z with
  | bot k =>
    constructor
    · rintro ⟨⟨h1, _⟩, hne, _⟩
      exact absurd (congrArg Hourglass.bot h1.symm) hne
    · intro h; cases h
  | mid =>
    refine ⟨fun _ => rfl, fun _ => ⟨⟨trivial, trivial⟩, by simp⟩⟩
  | top k =>
    constructor
    · rintro ⟨⟨_, h2⟩, _, hne⟩
      exact absurd (congrArg Hourglass.top h2) hne
    · intro h; cases h

private theorem hourglass_openInterval_bot_mid {m : ℕ} (i : Fin m) :
    openCausalInterval (Hourglass.bot i) Hourglass.mid = ∅ := by
  ext z
  simp only [openCausalInterval, causalInterval, Finset.mem_filter, Finset.mem_Icc,
    Finset.notMem_empty, iff_false, not_and]
  cases z with
  | bot k =>
    intro h hne _
    exact hne (congrArg Hourglass.bot h.1.symm)
  | mid =>
    intro _ _ hne
    exact hne rfl
  | top k =>
    intro h _ _
    exact h.2

private theorem hourglass_openInterval_mid_top {m : ℕ} (j : Fin m) :
    openCausalInterval Hourglass.mid (Hourglass.top j) = ∅ := by
  ext z
  simp only [openCausalInterval, causalInterval, Finset.mem_filter, Finset.mem_Icc,
    Finset.notMem_empty, iff_false, not_and]
  cases z with
  | bot k =>
    intro h _ _
    exact h.1
  | mid =>
    intro _ hne _
    exact hne rfl
  | top k =>
    intro h _ hne
    exact hne (congrArg Hourglass.top h.2)

private theorem hourglass_sum_split {m : ℕ} (f : Hourglass m → ℕ) :
    (∑ x : Hourglass m, f x) =
      (∑ i : Fin m, f (Hourglass.bot i)) + f Hourglass.mid +
        (∑ j : Fin m, f (Hourglass.top j)) := by
  rw [Fintype.sum_equiv (hourglassEquiv m) f (fun s => f ((hourglassEquiv m).symm s))
    (fun x => by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, hourglassEquiv, Equiv.coe_fn_symm_mk]
  ring

theorem hourglass_intervalCount (m k : ℕ) :
    intervalCount (Hourglass m) k =
      if k = 0 then 2 * m else if k = 1 then m ^ 2 else 0 := by
  unfold intervalCount
  rw [hourglass_sum_split]
  have hbot : (∑ i : Fin m, ∑ y : Hourglass m,
      if Hourglass.bot i ≤ y ∧ Hourglass.bot i ≠ y then
        orderIntervalCount (Hourglass.bot i) y k
      else 0) =
      (if k = 0 then m else 0) + (if k = 1 then m ^ 2 else 0) := by
    have hinner : ∀ i : Fin m,
        (∑ y : Hourglass m,
          if Hourglass.bot i ≤ y ∧ Hourglass.bot i ≠ y then
            orderIntervalCount (Hourglass.bot i) y k
          else 0) =
        (if k = 0 then 1 else 0) + (if k = 1 then m else 0) := by
      intro i
      rw [hourglass_sum_split]
      have h1 : (∑ i' : Fin m,
          if Hourglass.bot i ≤ Hourglass.bot i' ∧ Hourglass.bot i ≠ Hourglass.bot i' then
            orderIntervalCount (Hourglass.bot i) (Hourglass.bot i') k
          else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i' _
        rw [ite_eq_right]
        rintro ⟨hle, hne⟩
        exact hne (congrArg Hourglass.bot hle)
      have h2 : (if Hourglass.bot i ≤ Hourglass.mid ∧ Hourglass.bot i ≠ Hourglass.mid then
          orderIntervalCount (Hourglass.bot i) Hourglass.mid k else 0) =
          if k = 0 then 1 else 0 := by
        have hlt : Hourglass.bot i ≤ Hourglass.mid ∧ Hourglass.bot i ≠ Hourglass.mid :=
          ⟨trivial, by simp⟩
        rw [ite_eq_left hlt]
        unfold orderIntervalCount
        rw [hourglass_openInterval_bot_mid, Finset.card_empty]
        by_cases hk : k = 0 <;> simp [hk, Ne.symm]
      have h3 : (∑ j : Fin m,
          if Hourglass.bot i ≤ Hourglass.top j ∧ Hourglass.bot i ≠ Hourglass.top j then
            orderIntervalCount (Hourglass.bot i) (Hourglass.top j) k
          else 0) = if k = 1 then m else 0 := by
        have hj : ∀ j : Fin m,
            (if Hourglass.bot i ≤ Hourglass.top j ∧ Hourglass.bot i ≠ Hourglass.top j then
              orderIntervalCount (Hourglass.bot i) (Hourglass.top j) k
            else 0) = if k = 1 then 1 else 0 := by
          intro j
          have hlt : Hourglass.bot i ≤ Hourglass.top j ∧ Hourglass.bot i ≠ Hourglass.top j :=
            ⟨trivial, by simp⟩
          rw [ite_eq_left hlt]
          unfold orderIntervalCount
          rw [hourglass_openInterval_bot_top, Finset.card_singleton]
          by_cases hk : k = 1 <;> simp [hk, Ne.symm]
        simp_rw [hj]
        by_cases hk : k = 1 <;> simp [hk]
      rw [h1, h2, h3, zero_add]
    simp_rw [hinner, Finset.sum_add_distrib]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hk1 : k = 1
      · subst hk1; simp [sq]
      · simp [hk0, hk1]
  have hmid : (∑ y : Hourglass m,
      if Hourglass.mid ≤ y ∧ Hourglass.mid ≠ y then
        orderIntervalCount Hourglass.mid y k
      else 0) =
      if k = 0 then m else 0 := by
    rw [hourglass_sum_split]
    have h1 : (∑ i : Fin m,
        if Hourglass.mid ≤ Hourglass.bot i ∧ Hourglass.mid ≠ Hourglass.bot i then
          orderIntervalCount Hourglass.mid (Hourglass.bot i) k
        else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [ite_eq_right]
      rintro ⟨hle, _⟩
      exact hle
    have h2 : (if (Hourglass.mid : Hourglass m) ≤ Hourglass.mid ∧
        (Hourglass.mid : Hourglass m) ≠ Hourglass.mid
        then orderIntervalCount (Hourglass.mid : Hourglass m) Hourglass.mid k else 0) = 0 := by
      simp
    have h3 : (∑ j : Fin m,
        if Hourglass.mid ≤ Hourglass.top j ∧ Hourglass.mid ≠ Hourglass.top j then
          orderIntervalCount Hourglass.mid (Hourglass.top j) k
        else 0) = if k = 0 then m else 0 := by
      have hj : ∀ j : Fin m,
          (if Hourglass.mid ≤ Hourglass.top j ∧ Hourglass.mid ≠ Hourglass.top j then
            orderIntervalCount Hourglass.mid (Hourglass.top j) k
          else 0) = if k = 0 then 1 else 0 := by
        intro j
        have hlt : Hourglass.mid ≤ Hourglass.top j ∧ Hourglass.mid ≠ Hourglass.top j :=
          ⟨trivial, by simp⟩
        rw [ite_eq_left hlt]
        unfold orderIntervalCount
        rw [hourglass_openInterval_mid_top, Finset.card_empty]
        by_cases hk : k = 0 <;> simp [hk, Ne.symm]
      simp_rw [hj]
      by_cases hk : k = 0 <;> simp [hk]
    rw [h1, h2, h3, zero_add, zero_add]
  have htop : (∑ j : Fin m, ∑ y : Hourglass m,
      if Hourglass.top j ≤ y ∧ Hourglass.top j ≠ y then
        orderIntervalCount (Hourglass.top j) y k
      else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro y _
    rw [ite_eq_right]
    rintro ⟨hle, hne⟩
    cases y with
    | bot _ => exact hle
    | mid => exact hle
    | top j' => exact hne (congrArg Hourglass.top hle)
  rw [hbot, hmid, htop, add_zero]
  by_cases hk0 : k = 0
  · subst hk0; simp; ring
  · by_cases hk1 : k = 1
    · subst hk1; simp
    · simp [hk0, hk1]

theorem hourglass_intervalCount_one_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < intervalCount (Hourglass m) 1 := by
  rw [hourglass_intervalCount]
  simp only [one_ne_zero, ↓reduceIte]
  exact Nat.pow_pos hm

theorem hourglass_bdAction_2d (m : ℕ) {maxK : ℕ} (hK : 1 ≤ maxK) :
    benincasaDowkerAction (C := Hourglass m) 2 maxK =
      4 * (m : ℝ) ^ 2 - 2 * (m : ℝ) + 1 := by
  rw [benincasaDowkerAction_eq_sum_intervalCount, bdElementCoefficient_two, card_hourglass]
  have hsum : (∑ k ∈ Finset.range (maxK + 1),
      bdCoefficient 2 k * (intervalCount (Hourglass m) k : ℝ)) =
      bdCoefficient 2 0 * (intervalCount (Hourglass m) 0 : ℝ) +
        bdCoefficient 2 1 * (intervalCount (Hourglass m) 1 : ℝ) := by
    have h01 : ({0, 1} : Finset ℕ) ⊆ Finset.range (maxK + 1) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hk ⊢
      omega
    rw [← Finset.sum_subset h01]
    · rw [Finset.sum_pair (by decide)]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [hourglass_intervalCount, ite_eq_right hk.1, ite_eq_right hk.2, Nat.cast_zero, mul_zero]
  rw [hsum, bdCoefficient_two_zero, bdCoefficient_two_one,
    hourglass_intervalCount, hourglass_intervalCount]
  simp only [↓reduceIte, one_ne_zero]
  push_cast
  ring

theorem hourglass_bdAction_4d (m : ℕ) {maxK : ℕ} (hK : 1 ≤ maxK) :
    benincasaDowkerAction (C := Hourglass m) 4 maxK =
      bdCoeff4 * (9 * (m : ℝ) ^ 2 + 1) := by
  rw [benincasaDowkerAction_eq_sum_intervalCount, bdElementCoefficient_four, card_hourglass]
  have hsum : (∑ k ∈ Finset.range (maxK + 1),
      bdCoefficient 4 k * (intervalCount (Hourglass m) k : ℝ)) =
      bdCoefficient 4 0 * (intervalCount (Hourglass m) 0 : ℝ) +
        bdCoefficient 4 1 * (intervalCount (Hourglass m) 1 : ℝ) := by
    have h01 : ({0, 1} : Finset ℕ) ⊆ Finset.range (maxK + 1) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hk ⊢
      omega
    rw [← Finset.sum_subset h01]
    · rw [Finset.sum_pair (by decide)]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [hourglass_intervalCount, ite_eq_right hk.1, ite_eq_right hk.2, Nat.cast_zero, mul_zero]
  rw [hsum, bdCoefficient_four_zero, bdCoefficient_four_one,
    hourglass_intervalCount, hourglass_intervalCount]
  simp only [↓reduceIte, one_ne_zero]
  push_cast
  ring

theorem hourglass_twoLayer_formula_fails {m maxK : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ maxK) :
    benincasaDowkerAction (C := Hourglass m) 2 maxK ≠
      (Fintype.card (Hourglass m) : ℝ) - 2 * (intervalCount (Hourglass m) 0 : ℝ) ∧
    benincasaDowkerAction (C := Hourglass m) 4 maxK ≠
      bdCoeff4 * ((Fintype.card (Hourglass m) : ℝ) - (intervalCount (Hourglass m) 0 : ℝ)) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hc4 := bdCoeff4_pos
  rw [hourglass_bdAction_2d m hK, hourglass_bdAction_4d m hK, card_hourglass,
    hourglass_intervalCount]
  simp only [↓reduceIte]
  push_cast
  constructor
  · intro h; nlinarith
  · intro h
    have h1 : 9 * (m : ℝ) ^ 2 + 1 = 2 * (m : ℝ) + 1 - 2 * (m : ℝ) :=
      mul_left_cancel₀ hc4.ne' h
    nlinarith

theorem hourglass_unsuppressed_2d {m maxK : ℕ} (hm : 2 ≤ m) (hK : 1 ≤ maxK)
    {β : ℝ} (hβ : 0 < β) :
    Real.exp (β * (Fintype.card (Hourglass m) : ℝ)) <
      Real.exp (β * benincasaDowkerAction (C := Hourglass m) 2 maxK) := by
  apply Real.exp_lt_exp.mpr
  rw [hourglass_bdAction_2d m hK, card_hourglass]
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  push_cast
  exact mul_lt_mul_of_pos_left (by nlinarith) hβ

theorem hourglass_unsuppressed_4d {m maxK : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ maxK)
    {β : ℝ} (hβ : 0 < β) :
    Real.exp (β * bdCoeff4 * (Fintype.card (Hourglass m) : ℝ)) <
      Real.exp (β * benincasaDowkerAction (C := Hourglass m) 4 maxK) := by
  apply Real.exp_lt_exp.mpr
  rw [hourglass_bdAction_4d m hK, card_hourglass, ← mul_assoc]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hβc : 0 < β * bdCoeff4 := mul_pos hβ bdCoeff4_pos
  push_cast
  exact mul_lt_mul_of_pos_left (by nlinarith) hβc

theorem hourglass_weight_ratio_tendsto_atTop_2d {maxK : ℕ} (hK : 1 ≤ maxK)
    {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun m : ℕ =>
      Real.exp (β * benincasaDowkerAction (C := Hourglass m) 2 maxK) /
        Real.exp (β * (Fintype.card (Hourglass m) : ℝ))) atTop atTop := by
  have heq : (fun m : ℕ =>
      Real.exp (β * benincasaDowkerAction (C := Hourglass m) 2 maxK) /
        Real.exp (β * (Fintype.card (Hourglass m) : ℝ))) =
      fun m : ℕ => Real.exp (β * (4 * (m : ℝ) ^ 2 - 4 * (m : ℝ))) := by
    funext m
    rw [hourglass_bdAction_2d m hK, card_hourglass, ← Real.exp_sub]
    congr 1
    push_cast
    ring
  rw [heq]
  have hpoly : Tendsto (fun m : ℕ => β * (4 * (m : ℝ) ^ 2 - 4 * (m : ℝ))) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop
          (mul_pos hβ (by norm_num : (0 : ℝ) < 2)))
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp only [Function.comp_apply]
    have h2 : 2 * (m : ℝ) ^ 2 ≤ 4 * (m : ℝ) ^ 2 - 4 * (m : ℝ) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left h2 hβ.le
    linarith
  exact Real.tendsto_exp_atTop.comp hpoly

theorem hourglass_weight_ratio_tendsto_atTop_4d {maxK : ℕ} (hK : 1 ≤ maxK)
    {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun m : ℕ =>
      Real.exp (β * benincasaDowkerAction (C := Hourglass m) 4 maxK) /
        Real.exp (β * bdCoeff4 * (Fintype.card (Hourglass m) : ℝ))) atTop atTop := by
  have heq : (fun m : ℕ =>
      Real.exp (β * benincasaDowkerAction (C := Hourglass m) 4 maxK) /
        Real.exp (β * bdCoeff4 * (Fintype.card (Hourglass m) : ℝ))) =
      fun m : ℕ => Real.exp (β * bdCoeff4 * (9 * (m : ℝ) ^ 2 - 2 * (m : ℝ))) := by
    funext m
    rw [hourglass_bdAction_4d m hK, card_hourglass, ← Real.exp_sub]
    congr 1
    push_cast
    ring
  rw [heq]
  have hβc : 0 < β * bdCoeff4 := mul_pos hβ bdCoeff4_pos
  have hpoly : Tendsto (fun m : ℕ => β * bdCoeff4 * (9 * (m : ℝ) ^ 2 - 2 * (m : ℝ)))
      atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop
          (mul_pos hβc (by norm_num : (0 : ℝ) < 7)))
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp only [Function.comp_apply]
    have h7 : 7 * (m : ℝ) ^ 2 ≤ 9 * (m : ℝ) ^ 2 - 2 * (m : ℝ) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left h7 hβc.le
    linarith
  exact Real.tendsto_exp_atTop.comp hpoly

assert_no_sorry intervalCount_eq_zero_of_isTwoLayer
assert_pure_kernel intervalCount_eq_zero_of_isTwoLayer
assert_no_sorry benincasaDowkerAction_twoLayer
assert_pure_kernel benincasaDowkerAction_twoLayer
assert_no_sorry benincasaDowkerAction_twoLayer_2d
assert_pure_kernel benincasaDowkerAction_twoLayer_2d
assert_no_sorry benincasaDowkerAction_twoLayer_4d
assert_pure_kernel benincasaDowkerAction_twoLayer_4d
assert_no_sorry bipartitePoset_bdAction_2d
assert_pure_kernel bipartitePoset_bdAction_2d
assert_no_sorry bipartitePoset_bdAction_4d
assert_pure_kernel bipartitePoset_bdAction_4d
assert_no_sorry twoLayerPartitionFn_eq_closed_form
assert_pure_kernel twoLayerPartitionFn_eq_closed_form
assert_no_sorry twoLayerPartitionFn_2d
assert_pure_kernel twoLayerPartitionFn_2d
assert_no_sorry twoLayerPartitionFn_4d
assert_pure_kernel twoLayerPartitionFn_4d
assert_no_sorry gibbs_mgf_linkCount
assert_pure_kernel gibbs_mgf_linkCount
assert_no_sorry gibbs_expected_linkCount
assert_pure_kernel gibbs_expected_linkCount
assert_no_sorry gibbs_variance_linkCount
assert_pure_kernel gibbs_variance_linkCount
assert_no_sorry gibbs_linkDensity_chebyshev
assert_pure_kernel gibbs_linkDensity_chebyshev
assert_no_sorry gibbsLinkProb_lt_half_of_pos
assert_pure_kernel gibbsLinkProb_lt_half_of_pos
assert_no_sorry gibbsLinkProb_gt_half_of_neg
assert_pure_kernel gibbsLinkProb_gt_half_of_neg
assert_no_sorry dense_div_sparse_exp_bound
assert_pure_kernel dense_div_sparse_exp_bound
assert_no_sorry dense_gibbs_prob_exp_bound
assert_pure_kernel dense_gibbs_prob_exp_bound
assert_no_sorry dense_div_sparse_tendsto_zero
assert_pure_kernel dense_div_sparse_tendsto_zero
assert_no_sorry dense_div_sparseOrder_exp_bound
assert_pure_kernel dense_div_sparseOrder_exp_bound
assert_no_sorry dense_div_sparseOrder_tendsto_zero
assert_pure_kernel dense_div_sparseOrder_tendsto_zero
assert_no_sorry real_weight_dense_suppression_2d
assert_pure_kernel real_weight_dense_suppression_2d
assert_no_sorry real_weight_dense_suppression_4d
assert_pure_kernel real_weight_dense_suppression_4d
assert_no_sorry fullTwoLayer_dense_div_sparse_bound
assert_pure_kernel fullTwoLayer_dense_div_sparse_bound
assert_no_sorry fullTwoLayer_dense_div_sparse_tendsto_zero
assert_pure_kernel fullTwoLayer_dense_div_sparse_tendsto_zero
assert_no_sorry threeLayer_fixedPartition_ncard
assert_pure_kernel threeLayer_fixedPartition_ncard
assert_no_sorry twoLayerCount_lt_threeLayerCount
assert_pure_kernel twoLayerCount_lt_threeLayerCount
assert_no_sorry threeLayerCount_gt_two_pow_quarter_sq
assert_pure_kernel threeLayerCount_gt_two_pow_quarter_sq
assert_no_sorry hourglass_not_isTwoLayer
assert_pure_kernel hourglass_not_isTwoLayer
assert_no_sorry hourglass_intervalCount
assert_pure_kernel hourglass_intervalCount
assert_no_sorry hourglass_intervalCount_one_pos
assert_pure_kernel hourglass_intervalCount_one_pos
assert_no_sorry hourglass_bdAction_2d
assert_pure_kernel hourglass_bdAction_2d
assert_no_sorry hourglass_bdAction_4d
assert_pure_kernel hourglass_bdAction_4d
assert_no_sorry hourglass_twoLayer_formula_fails
assert_pure_kernel hourglass_twoLayer_formula_fails
assert_no_sorry hourglass_unsuppressed_2d
assert_pure_kernel hourglass_unsuppressed_2d
assert_no_sorry hourglass_unsuppressed_4d
assert_pure_kernel hourglass_unsuppressed_4d
assert_no_sorry hourglass_weight_ratio_tendsto_atTop_2d
assert_pure_kernel hourglass_weight_ratio_tendsto_atTop_2d
assert_no_sorry hourglass_weight_ratio_tendsto_atTop_4d
assert_pure_kernel hourglass_weight_ratio_tendsto_atTop_4d

end PhysProof.Pregeometry.TwoLayerSuppression
