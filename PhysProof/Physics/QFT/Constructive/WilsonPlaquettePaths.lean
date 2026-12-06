import PhysProof.Physics.QFT.Constructive.WilsonPlaquetteGraph
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Analysis.SpecificLimits.Basic

/-! Counts and weighted tails of actual plaquette paths — This is the combinatorial part of M2 road unit U5. -/

noncomputable section

namespace PhysProof.WilsonPlaquettePaths

open scoped BigOperators
open WilsonPlaquetteGraph

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def walkCount (u : V) (n : ℕ) : ℕ :=
  ∑ v : V, (G.finsetWalkLength n u v).card

def pathCount (u : V) (n : ℕ) : ℕ :=
  ∑ v : V, ((G.finsetWalkLength n u v).filter (fun w => w.IsPath)).card

@[simp] theorem walkCount_zero (u : V) : walkCount G u 0 = 1 := by
  rw [walkCount, Finset.sum_eq_single u]
  · simp [SimpleGraph.finsetWalkLength]
  · intro v _ hv
    simp [SimpleGraph.finsetWalkLength, Ne.symm hv]
  · simp

@[simp] theorem pathCount_zero (u : V) : pathCount G u 0 = 1 := by
  rw [pathCount, Finset.sum_eq_single u]
  · simp only [SimpleGraph.finsetWalkLength]
    rw [Finset.filter_true_of_mem (by
      intro w hw
      have hw' := Finset.mem_singleton.mp hw
      subst w
      exact SimpleGraph.Walk.IsPath.nil)]
    simp
  · intro v _ hv
    simp [SimpleGraph.finsetWalkLength, Ne.symm hv]
  · simp

theorem walkCount_succ_le (u : V) (n : ℕ) :
    walkCount G u (n + 1) ≤ ∑ w : G.neighborSet u, walkCount G w n := by
  unfold walkCount
  calc
    (∑ v : V, (G.finsetWalkLength (n + 1) u v).card)
        ≤ ∑ v : V, ∑ w : G.neighborSet u, (G.finsetWalkLength n w v).card := by
      apply Finset.sum_le_sum
      intro v _
      simp only [SimpleGraph.finsetWalkLength]
      exact (Finset.card_biUnion_le).trans_eq (by simp)
    _ = ∑ w : G.neighborSet u, ∑ v : V, (G.finsetWalkLength n w v).card :=
      Finset.sum_comm

theorem walkCount_le_pow (D : ℕ) (hD : ∀ v : V, G.degree v ≤ D)
    (u : V) (n : ℕ) : walkCount G u n ≤ D ^ n := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    calc
      walkCount G u (n + 1) ≤ ∑ w : G.neighborSet u, walkCount G w n :=
        walkCount_succ_le G u n
      _ ≤ ∑ _w : G.neighborSet u, D ^ n := Finset.sum_le_sum fun w _ => ih w
      _ = G.degree u * D ^ n := by
        simp only [Finset.sum_const, Finset.card_univ,
          SimpleGraph.card_neighborSet_eq_degree, nsmul_eq_mul, Nat.cast_id]
      _ ≤ D * D ^ n := Nat.mul_le_mul_right _ (hD u)
      _ = D ^ (n + 1) := by rw [pow_succ, Nat.mul_comm]

theorem pathCount_le_walkCount (u : V) (n : ℕ) :
    pathCount G u n ≤ walkCount G u n :=
  Finset.sum_le_sum fun _ _ => Finset.card_filter_le _ _

theorem pathCount_le_pow (D : ℕ) (hD : ∀ v : V, G.degree v ≤ D)
    (u : V) (n : ℕ) : pathCount G u n ≤ D ^ n :=
  (pathCount_le_walkCount G u n).trans (walkCount_le_pow G D hD u n)

omit [Fintype V] [DecidableRel G.Adj] in
theorem path_support_card {u v : V} (w : G.Walk u v) (hw : w.IsPath) :
    w.support.toFinset.card = w.length + 1 := by
  rw [List.toFinset_card_of_nodup hw.support_nodup, w.length_support]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem backtrack_not_isPath {u v : V} (h : G.Adj u v) :
    ¬ (SimpleGraph.Walk.cons h (SimpleGraph.Walk.cons h.symm .nil)).IsPath := by
  simp

theorem pathCount_eq_zero_of_card_le (u : V) {n : ℕ} (hn : Fintype.card V ≤ n) :
    pathCount G u n = 0 := by
  apply Finset.sum_eq_zero
  intro v _
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨hwn, hpath⟩ := Finset.mem_filter.mp hw
  have hlen := SimpleGraph.mem_finsetWalkLength_iff.mp hwn
  have hlt := hpath.length_lt
  omega

def pathWeight (u : V) (q : ℝ) (n : ℕ) : ℝ :=
  (pathCount G u n : ℝ) * q ^ (n + 1)

theorem pathWeight_le (D : ℕ) (hD : ∀ v : V, G.degree v ≤ D)
    (u : V) {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    pathWeight G u q n ≤ q * ((D : ℝ) * q) ^ n := by
  have hc : (pathCount G u n : ℝ) ≤ (D : ℝ) ^ n := by
    exact_mod_cast pathCount_le_pow G D hD u n
  calc
    pathWeight G u q n ≤ (D : ℝ) ^ n * q ^ (n + 1) :=
      mul_le_mul_of_nonneg_right hc (pow_nonneg hq _)
    _ = q * ((D : ℝ) * q) ^ n := by rw [mul_pow, pow_succ]; ring

theorem summable_pathWeight_tail (D : ℕ) (hD : ∀ v : V, G.degree v ≤ D)
    (u : V) {q : ℝ} (hq : 0 ≤ q) (hsmall : (D : ℝ) * q < 1) (m : ℕ) :
    Summable (fun k : ℕ => pathWeight G u q (m + k)) := by
  have hgeo := (summable_geometric_of_lt_one
    (mul_nonneg (Nat.cast_nonneg D) hq) hsmall).mul_left
      (q * ((D : ℝ) * q) ^ m)
  apply Summable.of_nonneg_of_le
    (fun k => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq _))
    (fun k => ?_) hgeo
  change pathWeight G u q (m + k) ≤ _
  simpa only [pow_add, mul_assoc] using pathWeight_le G D hD u hq (m + k)

theorem pathWeight_tail_le (D : ℕ) (hD : ∀ v : V, G.degree v ≤ D)
    (u : V) {q : ℝ} (hq : 0 ≤ q) (hsmall : (D : ℝ) * q < 1) (m : ℕ) :
    (∑' k : ℕ, pathWeight G u q (m + k)) ≤
      q * ((D : ℝ) * q) ^ m / (1 - (D : ℝ) * q) := by
  have hgeo := (summable_geometric_of_lt_one
    (mul_nonneg (Nat.cast_nonneg D) hq) hsmall).mul_left
      (q * ((D : ℝ) * q) ^ m)
  calc
    (∑' k : ℕ, pathWeight G u q (m + k))
        ≤ ∑' k : ℕ, (q * ((D : ℝ) * q) ^ m) * ((D : ℝ) * q) ^ k :=
      (summable_pathWeight_tail G D hD u hq hsmall m).tsum_le_tsum
        (fun k => by simpa only [pow_add, mul_assoc] using
          pathWeight_le G D hD u hq (m + k)) hgeo
    _ = q * ((D : ℝ) * q) ^ m / (1 - (D : ℝ) * q) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one
        (mul_nonneg (Nat.cast_nonneg D) hq) hsmall, div_eq_mul_inv]

theorem pathWeight_tail_eq_zero_of_card_le (u : V) (q : ℝ) {m : ℕ}
    (hm : Fintype.card V ≤ m) : (∑' k : ℕ, pathWeight G u q (m + k)) = 0 := by
  have hz (k : ℕ) : pathWeight G u q (m + k) = 0 := by
    simp [pathWeight, pathCount_eq_zero_of_card_le G u (hm.trans (Nat.le_add_right m k))]
  simp only [hz, tsum_zero]

@[simp] theorem pathWeight_zero (u : V) (n : ℕ) : pathWeight G u 0 n = 0 := by
  simp [pathWeight]

@[simp] theorem pathWeight_length_zero (u : V) (q : ℝ) : pathWeight G u q 0 = q := by
  simp [pathWeight]

end FiniteGraph

section Torus

variable {d L : ℕ} [NeZero L]

theorem torus_pathCount_le (p : TorusPlaq d L) (n : ℕ) :
    pathCount (plaqGraph d L) p n ≤ (4 * (2 * (d - 1) - 1)) ^ n :=
  pathCount_le_pow _ _ degree_le p n

omit [NeZero L] in
theorem torus_path_tuple_card {p r : TorusPlaq d L} (w : (plaqGraph d L).Walk p r)
    (hw : w.IsPath) :
    (w.support.toFinset.image plaqTuple).card = w.length + 1 := by
  rw [Finset.card_image_of_injective _ (plaqTuple_injective d L)]
  exact path_support_card _ w hw

def doubledActivation (β : ℝ) : ℝ := 1 - Real.exp (-4 * β)

theorem doubledActivation_eq_union (β : ℝ) :
    doubledActivation β = 1 - (Real.exp (-2 * β)) ^ 2 := by
  unfold doubledActivation
  rw [pow_two, ← Real.exp_add]
  congr 2
  ring

theorem doubledActivation_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ doubledActivation β := by
  unfold doubledActivation
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))

theorem doubledActivation_le_four_mul (β : ℝ) : doubledActivation β ≤ 4 * β := by
  unfold doubledActivation
  linarith [Real.add_one_le_exp (-4 * β)]

theorem doubled_degree_four_lt_one {β : ℝ} (hβ : β < 1 / 80) :
    20 * doubledActivation β < 1 := by
  have h := doubledActivation_le_four_mul β
  linarith

theorem torus_four_pathWeight_tail_le (p : TorusPlaq 4 L)
    {β : ℝ} (hβ : 0 ≤ β) (hsmall : β < 1 / 80) (m : ℕ) :
    (∑' k : ℕ, pathWeight (plaqGraph 4 L) p (doubledActivation β) (m + k)) ≤
      doubledActivation β * (20 * doubledActivation β) ^ m /
        (1 - 20 * doubledActivation β) := by
  apply pathWeight_tail_le (plaqGraph 4 L) 20
  · intro v
    simpa using degree_le v
  · exact doubledActivation_nonneg hβ
  · exact doubled_degree_four_lt_one hsmall

example : pathCount (plaqGraph 2 3) originPlaq 0 = 1 := pathCount_zero _ _

theorem torus_two_three_walkCount_two : walkCount (plaqGraph 2 3) originPlaq 2 = 16 := by
  decide

theorem torus_two_three_pathCount_two : pathCount (plaqGraph 2 3) originPlaq 2 = 12 := by
  simp only [pathCount, SimpleGraph.Walk.isPath_def]
  decide

example : pathCount (plaqGraph 2 3) originPlaq 9 = 0 := by
  apply pathCount_eq_zero_of_card_le
  decide

example : 20 * doubledActivation (1 / 160) < 1 :=
  doubled_degree_four_lt_one (by norm_num)

example : (∑' k : ℕ, pathWeight (plaqGraph 2 3) originPlaq 0 k) = 0 := by simp

assert_pure_kernel walkCount_le_pow
assert_pure_kernel path_support_card
assert_pure_kernel backtrack_not_isPath
assert_pure_kernel pathCount_eq_zero_of_card_le
assert_pure_kernel summable_pathWeight_tail
assert_pure_kernel pathWeight_tail_le
assert_pure_kernel torus_pathCount_le
assert_pure_kernel torus_path_tuple_card
assert_pure_kernel pathWeight_length_zero
assert_pure_kernel doubledActivation_eq_union
assert_pure_kernel torus_four_pathWeight_tail_le
assert_pure_kernel torus_two_three_walkCount_two
assert_pure_kernel torus_two_three_pathCount_two

end Torus
end PhysProof.WilsonPlaquettePaths
