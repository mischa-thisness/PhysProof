import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Neighbours from Correlations — If links are the strongest correlations and each step closer raises them, links are the pairs with no third site more correlated with both; in a triangle, no link may be the weakest alone. -/

namespace PhysProof.Pregeometry

variable {V α : Type*} [LinearOrder α]

def IsCorrelationNeighbour (c : V → V → α) (u v : V) : Prop :=
  u ≠ v ∧ ∀ w, w ≠ u → w ≠ v → ¬ (c u v < c u w ∧ c u v < c w v)

theorem adj_iff_isCorrelationNeighbour {G : SimpleGraph V} (hG : G.Connected) {c : V → V → α}
    (hlink : ∀ u v, G.Adj u v → ∀ x y, x ≠ y → ¬ G.Adj x y → c x y < c u v)
    (htri : ∀ u v w, G.Adj u v → G.Adj u w → G.Adj w v → c u w ≤ c u v ∨ c w v ≤ c u v)
    (hstep : ∀ u w v, G.Adj u w → w ≠ v → G.dist u v = G.dist w v + 1 → c u v < c w v)
    (u v : V) : G.Adj u v ↔ IsCorrelationNeighbour c u v := by
  constructor
  · refine fun h => ⟨h.ne, fun w hwu hwv hw => ?_⟩
    by_cases huw : G.Adj u w
    · by_cases hwv' : G.Adj w v
      · exact (htri u v w h huw hwv').elim (not_le.2 hw.1) (not_le.2 hw.2)
      · exact lt_asymm hw.2 (hlink u v h w v hwv hwv')
    · exact lt_asymm hw.1 (hlink u v h u w hwu.symm huw)
  · rintro ⟨hne, h⟩
    by_contra hadj
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
    cases p with
    | nil => exact hne rfl
    | @cons _ w _ huw q =>
      rw [SimpleGraph.Walk.length_cons] at hp
      have hwv : w ≠ v := by
        rintro rfl
        exact hadj huw
      have hq : G.dist w v ≤ q.length := SimpleGraph.dist_le q
      have ht : G.dist u v ≤ G.dist u w + G.dist w v := hG.dist_triangle
      rw [SimpleGraph.dist_eq_one_iff_adj.2 huw] at ht
      exact h w huw.ne' hwv ⟨hlink u w huw u v hne hadj, hstep u w v huw hwv (by omega)⟩

theorem adj_iff_isCorrelationNeighbour_of_dist {G : SimpleGraph V} (hG : G.Connected) {f : ℕ → α}
    (hf : StrictAntiOn f (Set.Ici 1)) {c : V → V → α}
    (hc : ∀ u v, u ≠ v → c u v = f (G.dist u v)) (u v : V) :
    G.Adj u v ↔ IsCorrelationNeighbour c u v := by
  have hone : ∀ x y, G.Adj x y → c x y = f 1 := fun x y h => by
    rw [hc x y h.ne, SimpleGraph.dist_eq_one_iff_adj.2 h]
  refine adj_iff_isCorrelationNeighbour hG (fun u v h x y hxy hn => ?_)
    (fun u v w h h₁ _ => Or.inl (by rw [hone u v h, hone u w h₁]))
    (fun u w v _ hwv hd => ?_) u v
  · have h₁ : 1 ≤ G.dist x y := hG.pos_dist_of_ne hxy
    have h₂ : G.dist x y ≠ 1 := fun h => hn (SimpleGraph.dist_eq_one_iff_adj.1 h)
    rw [hc x y hxy, hone u v h]
    exact hf (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h₁) (by omega)
  · have h₁ : 1 ≤ G.dist w v := hG.pos_dist_of_ne hwv
    have huv : u ≠ v := by
      rintro rfl
      simp at hd
    rw [hc u v huv, hc w v hwv]
    exact hf (Set.mem_Ici.2 h₁) (Set.mem_Ici.2 (by omega)) (by omega)

assert_pure_kernel adj_iff_isCorrelationNeighbour
assert_pure_kernel adj_iff_isCorrelationNeighbour_of_dist

end PhysProof.Pregeometry
