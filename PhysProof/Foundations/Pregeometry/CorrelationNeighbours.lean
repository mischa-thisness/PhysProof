import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Neighbours from correlations — In a connected network whose correlation falls strictly with distance, neighbours are the pairs with no third site more correlated with both. -/

namespace PhysProof.Pregeometry

variable {V α : Type*} [LinearOrder α]

def IsCorrelationNeighbour (c : V → V → α) (u v : V) : Prop :=
  u ≠ v ∧ ∀ w, w ≠ u → w ≠ v → ¬ (c u v < c u w ∧ c u v < c w v)

theorem adj_iff_isCorrelationNeighbour {G : SimpleGraph V} (hG : G.Connected) {f : ℕ → α}
    (hf : StrictAntiOn f (Set.Ici 1)) {c : V → V → α}
    (hc : ∀ u v, u ≠ v → c u v = f (G.dist u v)) (u v : V) :
    G.Adj u v ↔ IsCorrelationNeighbour c u v := by
  constructor
  · intro h
    refine ⟨h.ne, fun w hwu _ hw => ?_⟩
    have h₁ : 1 ≤ G.dist u w := hG.pos_dist_of_ne hwu.symm
    have hle := hf.antitoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h₁) h₁
    rw [hc u v h.ne, hc u w hwu.symm, SimpleGraph.dist_eq_one_iff_adj.2 h] at hw
    exact absurd hw.1 (not_lt.2 hle)
  · rintro ⟨hne, h⟩
    by_contra hadj
    have h₁ : 1 ≤ G.dist u v := hG.pos_dist_of_ne hne
    have h₂ : G.dist u v ≠ 1 := fun h => hadj (SimpleGraph.dist_eq_one_iff_adj.1 h)
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
    cases p with
    | nil => exact hne rfl
    | @cons _ w _ huw q =>
      rw [SimpleGraph.Walk.length_cons] at hp
      have huw₁ : G.dist u w = 1 := SimpleGraph.dist_eq_one_iff_adj.2 huw
      have hq : G.dist w v ≤ q.length := SimpleGraph.dist_le q
      have hwv : w ≠ v := by
        rintro rfl
        exact hadj huw
      have hwv₁ : 1 ≤ G.dist w v := hG.pos_dist_of_ne hwv
      refine h w huw.ne' hwv ⟨?_, ?_⟩
      · rw [hc u v hne, hc u w huw.ne, huw₁]
        exact hf (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h₁) (by omega)
      · rw [hc u v hne, hc w v hwv]
        exact hf (Set.mem_Ici.2 hwv₁) (Set.mem_Ici.2 h₁) (by omega)

assert_pure_kernel adj_iff_isCorrelationNeighbour

end PhysProof.Pregeometry
