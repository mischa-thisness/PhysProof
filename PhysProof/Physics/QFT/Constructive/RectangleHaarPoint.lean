import PhysProof.Physics.QFT.Constructive.RectangleExpectation
import PhysProof.Physics.QFT.Constructive.HaarPointExpectation
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! The Haar point kills every odd loop, not just the plaquette — road-003 U4b sub-unit (ii), first half — the center trick generalized from a Fin-4 plaquette to an oriented edge. -/

namespace PhysProof
namespace LatticeRectangle

open MeasureTheory Matrix WilsonConfiguration WilsonGibbs

variable {E : Type*} [Fintype E] [DecidableEq E]

theorem negOneSU2_mul_self : negOneSU2 * negOneSU2 = 1 := by
  apply Subtype.ext
  change ((-1 : Matrix (Fin 2) (Fin 2) ℂ)) * (-1) = 1
  rw [neg_mul_neg, one_mul]

@[simp] theorem negOneSU2_sq : negOneSU2 ^ 2 = 1 := by
  rw [pow_two, negOneSU2_mul_self]

@[simp] theorem negOneSU2_inv : negOneSU2⁻¹ = negOneSU2 :=
  inv_eq_of_mul_eq_one_right negOneSU2_mul_self

theorem negOneSU2_commute (g : GaugeGroup 2) : Commute negOneSU2 g := by
  apply Subtype.ext
  simp [coe_negOneSU2]

def hits (l : List (E × Bool)) (e₀ : E) : ℕ :=
  l.countP fun eb => decide (eb.1 = e₀)

omit [Fintype E] in
@[simp] theorem hits_nil (e₀ : E) : hits ([] : List (E × Bool)) e₀ = 0 := rfl

omit [Fintype E] in
theorem hits_cons_hit {eb : E × Bool} {e₀ : E} (h : eb.1 = e₀)
    (l : List (E × Bool)) : hits (eb :: l) e₀ = hits l e₀ + 1 := by
  simp [hits, List.countP_cons, h]

omit [Fintype E] in
theorem hits_cons_miss {eb : E × Bool} {e₀ : E} (h : eb.1 ≠ e₀)
    (l : List (E × Bool)) : hits (eb :: l) e₀ = hits l e₀ := by
  simp [hits, List.countP_cons, h]

omit [Fintype E] in
theorem edgeFactor_centerFlip_miss (e₀ : E) (U : ConfigSpace 2 E)
    (eb : E × Bool) (h : eb.1 ≠ e₀) :
    edgeFactor (centerFlip e₀ * U) eb = edgeFactor U eb := by
  have happ : (centerFlip e₀ * U) eb.1 = U eb.1 := by
    simp [centerFlip, Function.update_apply, h]
  unfold edgeFactor
  rw [happ]

omit [Fintype E] in
theorem edgeFactor_centerFlip_hit (e₀ : E) (U : ConfigSpace 2 E)
    (eb : E × Bool) (h : eb.1 = e₀) :
    edgeFactor (centerFlip e₀ * U) eb = negOneSU2 * edgeFactor U eb := by
  have happ : (centerFlip e₀ * U) eb.1 = negOneSU2 * U eb.1 := by
    simp [centerFlip, h]
  have key : ∀ g : GaugeGroup 2, (negOneSU2 * g)⁻¹ = negOneSU2 * g⁻¹ := by
    intro g
    rw [_root_.mul_inv_rev, negOneSU2_inv, ← (negOneSU2_commute g⁻¹).eq]
  unfold edgeFactor
  rw [happ]
  by_cases hb : eb.2 = true
  · simp [hb]
  · simp [hb, key]

theorem negOneSU2_pow_commute (n : ℕ) (g : GaugeGroup 2) :
    Commute (negOneSU2 ^ n) g := (negOneSU2_commute g).pow_left n

theorem center_rearrange (n : ℕ) (a b : GaugeGroup 2) :
    negOneSU2 * a * (negOneSU2 ^ n * b) = negOneSU2 ^ (n + 1) * (a * b) := by
  have hcomm : a * negOneSU2 ^ n = negOneSU2 ^ n * a :=
    (negOneSU2_pow_commute n a).symm.eq
  rw [pow_succ]
  calc negOneSU2 * a * (negOneSU2 ^ n * b)
      = negOneSU2 * (a * negOneSU2 ^ n) * b := by simp [mul_assoc]
    _ = negOneSU2 * (negOneSU2 ^ n * a) * b := by rw [hcomm]
    _ = negOneSU2 * negOneSU2 ^ n * (a * b) := by simp [mul_assoc]
    _ = negOneSU2 ^ n * negOneSU2 * (a * b) := by
          rw [(negOneSU2_commute (negOneSU2 ^ n)).eq]

omit [Fintype E] in
theorem loopHolonomy_centerFlip (e₀ : E) (U : ConfigSpace 2 E)
    (l : List (E × Bool)) :
    loopHolonomy (centerFlip e₀ * U) l
      = negOneSU2 ^ hits l e₀ * loopHolonomy U l := by
  induction l with
  | nil => simp
  | cons eb t ih =>
      rw [loopHolonomy_cons, loopHolonomy_cons, ih]
      by_cases h : eb.1 = e₀
      · rw [edgeFactor_centerFlip_hit e₀ U eb h, hits_cons_hit h]
        exact center_rearrange _ _ _
      · rw [edgeFactor_centerFlip_miss e₀ U eb h, hits_cons_miss h,
          ← mul_assoc, ← (negOneSU2_pow_commute (hits t e₀) _).eq, mul_assoc]

omit [Fintype E] in
theorem loopObservable_centerFlip_mul (e₀ : E) (l : List (E × Bool))
    (hodd : Odd (hits l e₀)) (U : ConfigSpace 2 E) :
    loopObservable (N := 2) l (centerFlip e₀ * U)
      = -loopObservable (N := 2) l U := by
  obtain ⟨k, hk⟩ := hodd
  have hpow : negOneSU2 ^ hits l e₀ = negOneSU2 := by
    rw [hk, pow_add, pow_mul, negOneSU2_sq, one_pow, one_mul, pow_one]
  unfold loopObservable
  rw [loopHolonomy_centerFlip, hpow]
  have hcoe : ((negOneSU2 * loopHolonomy U l : GaugeGroup 2)
      : Matrix (Fin 2) (Fin 2) ℂ)
      = -((loopHolonomy U l : GaugeGroup 2) : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp [coe_negOneSU2]
  rw [hcoe, Matrix.trace_neg, Complex.neg_re, mul_neg]

theorem loopExpectation_haar_zero (P : Finset (Fin 4 → E × Bool))
    (e₀ : E) (l : List (E × Bool)) (hodd : Odd (hits l e₀)) :
    loopExpectation (N := 2) (E := E) P 0 l = 0 := by
  unfold loopExpectation
  rw [wilsonGibbs_zero]
  exact integral_eq_zero_of_mul_left_eq_neg (g := centerFlip e₀)
    (fun U => loopObservable_centerFlip_mul e₀ l hodd U)

theorem wilsonW_haar_zero {d L : ℕ} [NeZero L]
    (P : Finset (Fin 4 → Edge d L × Bool)) (x : Site d L) (μ ν : Fin d)
    (I J : ℕ) (e₀ : Edge d L) (hodd : Odd (hits (rectangleLoop x μ ν I J) e₀)) :
    wilsonW (N := 2) P 0 x μ ν I J = 0 :=
  loopExpectation_haar_zero P e₀ _ hodd

omit [Fintype E] in
theorem hits_append (l₁ l₂ : List (E × Bool)) (e₀ : E) :
    hits (l₁ ++ l₂) e₀ = hits l₁ e₀ + hits l₂ e₀ := by
  simp [hits, List.countP_append]

theorem hits_reverseWalk {d L : ℕ} (l : List (Edge d L × Bool))
    (e₀ : Edge d L) : hits (reverseWalk l) e₀ = hits l e₀ := by
  simp [hits, reverseWalk, List.countP_map, Function.comp_def]

theorem hits_forwardLeg {d L : ℕ} (y : Site d L) (μ : Fin d) (n : ℕ)
    (e₀ : Edge d L) :
    hits (forwardLeg y μ n) e₀
      = (List.range n).countP fun k => decide ((shiftBy y μ k, μ) = e₀) := by
  simp [hits, forwardLeg, List.countP_map, Function.comp_def]

theorem hits_forwardLeg_dir_ne {d L : ℕ} (y x : Site d L) (μ ν : Fin d)
    (h : ν ≠ μ) (n : ℕ) :
    hits (forwardLeg y ν n) ((x, μ) : Edge d L) = 0 := by
  rw [hits_forwardLeg]
  refine List.countP_eq_zero.mpr fun k _ => ?_
  simp [Prod.ext_iff, h]

theorem hits_forwardLeg_site_ne {d L : ℕ} [NeZero L] (x : Site d L)
    (μ ν : Fin d) (hμν : μ ≠ ν) (I J : ℕ) (hJ : ¬ (L ∣ J)) :
    hits (forwardLeg (shiftBy x ν J) μ I) ((x, μ) : Edge d L) = 0 := by
  have hne : ∀ k : ℕ, shiftBy (shiftBy x ν J) μ k ≠ x := by
    intro k hEq
    have h1 := congrFun hEq ν
    rw [shiftBy, Function.update_of_ne (Ne.symm hμν), shiftBy,
      Function.update_self] at h1
    have hz : x ν + (J : ZMod L) = x ν + 0 := by simpa using h1
    exact hJ ((ZMod.natCast_eq_zero_iff J L).mp (add_left_cancel hz))
  rw [hits_forwardLeg]
  refine List.countP_eq_zero.mpr fun k _ => ?_
  simp [Prod.ext_iff, hne k]

theorem countP_range_zero_eq_one {I : ℕ} (hI : 0 < I) :
    (List.range I).countP (fun k => decide (k = 0)) = 1 := by
  induction I with
  | zero => omega
  | succ n ih =>
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; decide
      · rw [List.range_succ, List.countP_append, ih h]
        simp; omega

theorem hits_forwardLeg_base {d L : ℕ} [NeZero L] (x : Site d L) (μ : Fin d)
    (I : ℕ) (hI : 0 < I) (hIL : I ≤ L) :
    hits (forwardLeg x μ I) ((x, μ) : Edge d L) = 1 := by
  rw [hits_forwardLeg]
  have hcongr : ∀ k ∈ List.range I,
      (decide ((shiftBy x μ k, μ) = ((x, μ) : Edge d L)) = true
        ↔ decide (k = 0) = true) := by
    intro k hk
    rw [List.mem_range] at hk
    have hkL : k < L := lt_of_lt_of_le hk hIL
    have hiff : shiftBy x μ k = x ↔ k = 0 := by
      constructor
      · intro hEq
        have h1 := congrFun hEq μ
        rw [shiftBy, Function.update_self] at h1
        have hz : x μ + (k : ZMod L) = x μ + 0 := by simpa using h1
        exact Nat.eq_zero_of_dvd_of_lt
          ((ZMod.natCast_eq_zero_iff k L).mp (add_left_cancel hz)) hkL
      · rintro rfl; simp
    simp [Prod.ext_iff, hiff]
  rw [List.countP_congr hcongr]
  exact countP_range_zero_eq_one hI

theorem hits_rectangleLoop_base {d L : ℕ} [NeZero L] (x : Site d L)
    (μ ν : Fin d) (hμν : μ ≠ ν) (I J : ℕ) (hI : 0 < I) (hIL : I ≤ L)
    (hJ : ¬ (L ∣ J)) :
    hits (rectangleLoop x μ ν I J) ((x, μ) : Edge d L) = 1 := by
  rw [rectangleLoop, hits_append, hits_append, hits_append,
    hits_reverseWalk, hits_reverseWalk,
    hits_forwardLeg_base x μ I hI hIL,
    hits_forwardLeg_dir_ne (shiftBy x μ I) x μ ν (Ne.symm hμν) J,
    hits_forwardLeg_site_ne x μ ν hμν I J hJ,
    hits_forwardLeg_dir_ne x x μ ν (Ne.symm hμν) J]

theorem wilsonW_haar_zero_of_ne {d L : ℕ} [NeZero L]
    (P : Finset (Fin 4 → Edge d L × Bool)) (x : Site d L) (μ ν : Fin d)
    (hμν : μ ≠ ν) (I J : ℕ) (hI : 0 < I) (hIL : I ≤ L) (hJ : ¬ (L ∣ J)) :
    wilsonW (N := 2) P 0 x μ ν I J = 0 :=
  wilsonW_haar_zero P x μ ν I J (x, μ)
    (by rw [hits_rectangleLoop_base x μ ν hμν I J hI hIL hJ]; exact odd_one)

theorem hits_rectangleLoop_base_wrapped {d L : ℕ} [NeZero L] (x : Site d L)
    (μ ν : Fin d) (hμν : μ ≠ ν) (I : ℕ) (hI : 0 < I) (hIL : I ≤ L) :
    hits (rectangleLoop x μ ν I L) ((x, μ) : Edge d L) = 2 := by
  have hwrap : shiftBy x ν L = x := by
    funext ρ
    by_cases h : ρ = ν
    · subst h; simp [shiftBy, ZMod.natCast_self]
    · simp [shiftBy, Function.update_of_ne h]
  rw [rectangleLoop, hits_append, hits_append, hits_append,
    hits_reverseWalk, hits_reverseWalk, hwrap,
    hits_forwardLeg_base x μ I hI hIL,
    hits_forwardLeg_dir_ne (shiftBy x μ I) x μ ν (Ne.symm hμν) L,
    hits_forwardLeg_dir_ne x x μ ν (Ne.symm hμν) L]

theorem countP_le_one_of_unique {α : Type*} (l : List α) (p : α → Bool)
    (h : ∀ a ∈ l, ∀ b ∈ l, p a → p b → a = b) (hl : l.Nodup) :
    l.countP p ≤ 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.countP_cons]
      by_cases hp : p a
      · have hzero : t.countP p = 0 := by
          refine List.countP_eq_zero.mpr fun b hb hpb => ?_
          have hab : a = b := h a (by simp) b (by simp [hb]) hp hpb
          exact (List.nodup_cons.mp hl).1 (by rw [hab]; exact hb)
        simp [hzero, hp]
      · simp only [hp, if_false, Bool.false_eq_true, add_zero]
        exact ih (fun a' ha' b' hb' => h a' (by simp [ha']) b' (by simp [hb']))
          (List.nodup_cons.mp hl).2

omit [Fintype E] in
theorem hits_forwardLeg_of_dir_ne' {d L : ℕ} (y : Site d L) (ν : Fin d)
    (n : ℕ) (e₀ : Edge d L) (h : e₀.2 ≠ ν) :
    hits (forwardLeg y ν n) e₀ = 0 := by
  rw [hits_forwardLeg]
  refine List.countP_eq_zero.mpr fun k _ => ?_
  simp only [decide_eq_true_eq]
  intro hEq
  exact h (by rw [← hEq])

omit [Fintype E] in
theorem hits_forwardLeg_of_coord_ne {d L : ℕ} (y : Site d L) (μ ρ : Fin d)
    (hρμ : ρ ≠ μ) (n : ℕ) (e₀ : Edge d L) (h : e₀.1 ρ ≠ y ρ) :
    hits (forwardLeg y μ n) e₀ = 0 := by
  rw [hits_forwardLeg]
  refine List.countP_eq_zero.mpr fun k _ => ?_
  simp only [decide_eq_true_eq]
  intro hEq
  apply h
  rw [← hEq]
  simp [shiftBy, Function.update_of_ne hρμ]

theorem hits_forwardLeg_le_one {d L : ℕ} [NeZero L] (y : Site d L) (μ : Fin d)
    (n : ℕ) (hn : n ≤ L) (e₀ : Edge d L) : hits (forwardLeg y μ n) e₀ ≤ 1 := by
  rw [hits_forwardLeg]
  refine countP_le_one_of_unique _ _ ?_ (List.nodup_range)
  intro a ha b hb hpa hpb
  rw [List.mem_range] at ha hb
  simp only [decide_eq_true_eq] at hpa hpb
  have hsite : shiftBy y μ a = shiftBy y μ b :=
    congrArg Prod.fst (hpa.trans hpb.symm)
  have hmu := congrFun hsite μ
  rw [shiftBy, Function.update_self, shiftBy, Function.update_self] at hmu
  have hcast : ((a : ZMod L)) = (b : ZMod L) := add_left_cancel hmu
  have hval := congrArg ZMod.val hcast
  rwa [ZMod.val_cast_of_lt (lt_of_lt_of_le ha hn),
    ZMod.val_cast_of_lt (lt_of_lt_of_le hb hn)] at hval

theorem rectangleLoop_hits_le_one {d L : ℕ} [NeZero L] (x : Site d L)
    (μ ν : Fin d) (hμν : μ ≠ ν) (I J : ℕ) (hI : I ≤ L) (hJ : J ≤ L)
    (hIdvd : ¬ (L ∣ I)) (hJdvd : ¬ (L ∣ J)) (e₀ : Edge d L) :
    hits (rectangleLoop x μ ν I J) e₀ ≤ 1 := by
  have hshiftν : (shiftBy x ν J) ν ≠ x ν := by
    rw [shiftBy, Function.update_self]
    intro hEq
    have hz : x ν + (J : ZMod L) = x ν + 0 := by simpa using hEq
    exact hJdvd ((ZMod.natCast_eq_zero_iff J L).mp (add_left_cancel hz))
  have hshiftμ : (shiftBy x μ I) μ ≠ x μ := by
    rw [shiftBy, Function.update_self]
    intro hEq
    have hz : x μ + (I : ZMod L) = x μ + 0 := by simpa using hEq
    exact hIdvd ((ZMod.natCast_eq_zero_iff I L).mp (add_left_cancel hz))
  rw [rectangleLoop, hits_append, hits_append, hits_append,
    hits_reverseWalk, hits_reverseWalk]
  by_cases hdμ : e₀.2 = μ
  ·
    have hν : e₀.2 ≠ ν := by rw [hdμ]; exact hμν
    rw [hits_forwardLeg_of_dir_ne' (shiftBy x μ I) ν J e₀ hν,
      hits_forwardLeg_of_dir_ne' x ν J e₀ hν]
    by_cases hline : e₀.1 ν = x ν
    ·
      rw [hits_forwardLeg_of_coord_ne (shiftBy x ν J) μ ν (Ne.symm hμν) I e₀
        (by rw [hline]; exact fun h => hshiftν h.symm)]
      have := hits_forwardLeg_le_one x μ I hI e₀
      omega
    · rw [hits_forwardLeg_of_coord_ne x μ ν (Ne.symm hμν) I e₀ hline]
      have := hits_forwardLeg_le_one (shiftBy x ν J) μ I hI e₀
      omega
  · by_cases hdν : e₀.2 = ν
    · have hμ' : e₀.2 ≠ μ := hdμ
      rw [hits_forwardLeg_of_dir_ne' x μ I e₀ hμ',
        hits_forwardLeg_of_dir_ne' (shiftBy x ν J) μ I e₀ hμ']
      by_cases hline : e₀.1 μ = x μ
      · rw [hits_forwardLeg_of_coord_ne (shiftBy x μ I) ν μ hμν J e₀
          (by rw [hline]; exact fun h => hshiftμ h.symm)]
        have := hits_forwardLeg_le_one x ν J hJ e₀
        omega
      · rw [hits_forwardLeg_of_coord_ne x ν μ hμν J e₀ hline]
        have := hits_forwardLeg_le_one (shiftBy x μ I) ν J hJ e₀
        omega
    ·
      rw [hits_forwardLeg_of_dir_ne' x μ I e₀ hdμ,
        hits_forwardLeg_of_dir_ne' (shiftBy x μ I) ν J e₀ hdν,
        hits_forwardLeg_of_dir_ne' (shiftBy x ν J) μ I e₀ hdμ,
        hits_forwardLeg_of_dir_ne' x ν J e₀ hdν]
      omega

theorem not_hits_le_one_wrapped {d L : ℕ} [NeZero L] (x : Site d L)
    (μ ν : Fin d) (hμν : μ ≠ ν) (I : ℕ) (hI : 0 < I) (hIL : I ≤ L) :
    ¬ (∀ e₀ : Edge d L, hits (rectangleLoop x μ ν I L) e₀ ≤ 1) := by
  intro h
  have hbase := h ((x, μ) : Edge d L)
  rw [hits_rectangleLoop_base_wrapped x μ ν hμν I hI hIL] at hbase
  omega

example : ∀ e₀ : Edge 2 3,
    hits (rectangleLoop ((fun _ => 0) : Site 2 3) 0 1 2 1) e₀ ≤ 1 :=
  fun e₀ => rectangleLoop_hits_le_one _ 0 1 (by decide) 2 1 (by norm_num)
    (by norm_num) (by decide) (by decide) e₀

example : ∀ e₀ : Edge 2 3,
    hits (rectangleLoop ((fun _ => 0) : Site 2 3) 0 1 2 1) e₀ ≤ 1 := by decide

theorem anchorRect21_hits_base :
    hits (rectangleLoop ((fun _ => 0) : Site 2 3) 0 1 2 1)
      (((fun _ => 0) : Site 2 3), 0) = 1 := by
  decide

theorem rectangle_haar_point_refutes_positivity
    (P : Finset (Fin 4 → Edge 2 3 × Bool)) :
    ¬ (0 < wilsonW (N := 2) P 0 ((fun _ => 0) : Site 2 3) 0 1 2 1) := by
  rw [wilsonW_haar_zero P _ 0 1 2 1 (((fun _ => 0) : Site 2 3), 0)
    (by rw [anchorRect21_hits_base]; exact odd_one)]
  exact lt_irrefl 0

theorem hits_rectangleLoop_base_dual {d L : ℕ} [NeZero L] (x : Site d L)
    (μ ν : Fin d) (hμν : μ ≠ ν) (I J : ℕ) (hJ : 0 < J) (hJL : J ≤ L)
    (hI : ¬ (L ∣ I)) :
    hits (rectangleLoop x μ ν I J) ((x, ν) : Edge d L) = 1 := by
  rw [rectangleLoop, hits_append, hits_append, hits_append,
    hits_reverseWalk, hits_reverseWalk,
    hits_forwardLeg_dir_ne x x ν μ hμν I,
    hits_forwardLeg_site_ne x ν μ (Ne.symm hμν) J I hI,
    hits_forwardLeg_dir_ne (shiftBy x ν J) x ν μ hμν I,
    hits_forwardLeg_base x ν J hJ hJL]

theorem wilsonW_haar_zero_of_ne_dual {d L : ℕ} [NeZero L]
    (P : Finset (Fin 4 → Edge d L × Bool)) (x : Site d L) (μ ν : Fin d)
    (hμν : μ ≠ ν) (I J : ℕ) (hJ : 0 < J) (hJL : J ≤ L) (hI : ¬ (L ∣ I)) :
    wilsonW (N := 2) P 0 x μ ν I J = 0 :=
  wilsonW_haar_zero P x μ ν I J (x, ν)
    (by rw [hits_rectangleLoop_base_dual x μ ν hμν I J hJ hJL hI]; exact odd_one)

example {d L : ℕ} [NeZero L] (P : Finset (Fin 4 → Edge d L × Bool))
    (x : Site d L) (μ ν : Fin d) (hμν : μ ≠ ν) (I : ℕ) (hI0 : 0 < I)
    (hIL : I < L) : wilsonW (N := 2) P 0 x μ ν I L = 0 :=
  wilsonW_haar_zero_of_ne_dual P x μ ν hμν I L (Nat.pos_of_ne_zero
    (NeZero.ne L)) le_rfl (fun h => absurd (Nat.le_of_dvd hI0 h) (not_le.mpr hIL))

example : hits (rectangleLoop ((fun _ => 0) : Site 2 3) 0 1 2 1)
    (((fun _ => 0) : Site 2 3), 0) = 1 :=
  hits_rectangleLoop_base _ 0 1 (by decide) 2 1 (by norm_num) (by norm_num)
    (by decide)

example : hits (rectangleLoop ((fun _ => 0) : Site 2 3) 0 1 2 1)
    (((fun _ => 0) : Site 2 3), 0) = 1 := by decide

example : hits (rectangleLoop ((fun _ => 0) : Site 2 3) 0 1 2 3)
    (((fun _ => 0) : Site 2 3), 0) = 2 :=
  hits_rectangleLoop_base_wrapped _ 0 1 (by decide) 2 (by norm_num) (by norm_num)

example : hits (rectangleLoop ((fun _ => 0) : Site 2 3) 0 1 2 3)
    (((fun _ => 0) : Site 2 3), 0) = 2 := by decide

end LatticeRectangle
end PhysProof

namespace PhysProof.LatticeRectangle
assert_no_sorry negOneSU2_commute
assert_no_sorry edgeFactor_centerFlip_hit
assert_no_sorry loopHolonomy_centerFlip
assert_no_sorry loopObservable_centerFlip_mul
assert_no_sorry loopExpectation_haar_zero
assert_no_sorry wilsonW_haar_zero
assert_no_sorry hits_rectangleLoop_base
assert_no_sorry wilsonW_haar_zero_of_ne
assert_no_sorry hits_rectangleLoop_base_wrapped
assert_no_sorry rectangleLoop_hits_le_one
assert_no_sorry not_hits_le_one_wrapped
assert_no_sorry hits_rectangleLoop_base_dual
assert_no_sorry wilsonW_haar_zero_of_ne_dual
assert_no_sorry rectangle_haar_point_refutes_positivity
end PhysProof.LatticeRectangle

namespace PhysProof.LatticeRectangle
assert_pure_kernel loopHolonomy_centerFlip
assert_pure_kernel loopObservable_centerFlip_mul
assert_pure_kernel wilsonW_haar_zero
assert_pure_kernel hits_rectangleLoop_base
assert_pure_kernel wilsonW_haar_zero_of_ne
assert_pure_kernel hits_rectangleLoop_base_wrapped
assert_pure_kernel rectangleLoop_hits_le_one
assert_pure_kernel not_hits_le_one_wrapped
assert_pure_kernel hits_rectangleLoop_base_dual
assert_pure_kernel wilsonW_haar_zero_of_ne_dual
assert_pure_kernel rectangle_haar_point_refutes_positivity
end PhysProof.LatticeRectangle
