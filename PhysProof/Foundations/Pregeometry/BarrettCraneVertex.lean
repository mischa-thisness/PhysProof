import PhysProof.Algebra.LieGroup.SU2Recoupling

/-! Four-valent vertex pairings and their closed pentagon contraction — Setup for the 10j integral. -/

noncomputable section
open scoped BigOperators
namespace PhysProof.Pregeometry
open PhysProof.SU2Irreps PhysProof.SU2Recoupling

def vertexPairing (l a b c d : ℕ) (i : Fin (a + 1)) (j : Fin (b + 1))
    (p : Fin (c + 1)) (q : Fin (d + 1)) : ℂ :=
  ∑ M : Fin (l + 1), cgEntry a b l i j M * cgEntry c d l p q M

def ringContraction (a b l : Fin 5 → ℕ) : ℂ :=
  ∑ v : (k : Fin 5) → Fin (a k + 1), ∑ u : (k : Fin 5) → Fin (b k + 1),
    ∏ k : Fin 5, vertexPairing (l k) (a k) (b k) (b (k + 4)) (a (k + 3))
      (v k) (u k) (u (k + 4)) (v (k + 3))

end PhysProof.Pregeometry
