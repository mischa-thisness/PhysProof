import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import PhysProof.Physics.QFT.Constructive.LatticeContinuumSymmetry
import Mathlib.NumberTheory.Niven
import Mathlib.Util.AssertNoSorry

/-! Pythagorean rotation symmetry — The 3-4-5 rotation is irrational in turns, so for a convergent, bounded, hypercubic invariant lattice family it is the only rotation whose recovery must be assumed to get E(d) in the limit. -/

open Filter Topology

namespace PhysProof.Constructive.LatticeContinuum

variable {n d : ℕ} {ι : Type*} {l : Filter ι}

theorem irrational_turn_of_cos_three_fifths {θ : ℝ} (hθ : Real.cos θ = 3 / 5) :
    Irrational (θ / (2 * Real.pi)) := by
  rintro ⟨q, hq⟩
  have h1 : θ = ((2 * q : ℚ) : ℝ) * Real.pi := by
    have hπ : (2 * Real.pi) ≠ 0 := by positivity
    rw [eq_div_iff hπ] at hq
    push_cast
    linarith
  have h2 := niven ⟨2 * q, h1⟩ ⟨3 / 5, by rw [hθ]; push_cast; rfl⟩
  rw [hθ] at h2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
  rcases h2 with h | h | h | h | h <;> norm_num at h

theorem cos_arccos_three_fifths : Real.cos (Real.arccos (3 / 5)) = 3 / 5 :=
  Real.cos_arccos (by norm_num) (by norm_num)

theorem closed_subgroup_eq_top_of_pythagorean_rotation (H : Subgroup (OrthogonalMatrix d))
    (hclosed : IsClosed (H : Set (OrthogonalMatrix d))) (hcube : hypercubicGroup d ≤ H)
    {i j : Fin d} (hij : i ≠ j) (hmem : planeRotation hij (Real.arccos (3 / 5)) ∈ H) : H = ⊤ :=
  closed_subgroup_eq_top_of_hypercubic_of_irrational_rotation H hclosed hcube hij
    (irrational_turn_of_cos_three_fifths cos_arccos_three_fifths) hmem

theorem continuum_limit_euclidean_of_pythagorean_rotation [l.NeBot]
    {T : ι → NPointTest n d →ₗ[ℂ] ℂ} {S : NPointTest n d → ℂ}
    {a : ι → ℝ} (ha : Tendsto a l (𝓝 0)) (ha0 : ∀ᶠ i in l, a i ≠ 0)
    (p : Seminorm ℂ (NPointTest n d)) (hp : Continuous p)
    (hbound : ∀ᶠ i in l, ∀ f, ‖T i f‖ ≤ p f)
    (htrans : ∀ᶠ i in l, IsLatticeTranslationInvariant (a i) (T i))
    (hcube : ∀ᶠ i in l, IsHypercubicInvariant (T i))
    {j k : Fin d} (hjk : j ≠ k) {r : ι → ℝ} (hr : Tendsto r l (𝓝 0))
    (hbreak : ∀ f, ∃ C : ℝ, ∀ᶠ i in l,
      ‖T i (rotateTest n (planeRotation hjk (Real.arccos (3 / 5))) f) - T i f‖ ≤ C * r i)
    (hlim : ∀ f, Tendsto (fun i => T i f) l (𝓝 (S f))) : IsEuclideanInvariant S :=
  continuum_limit_euclidean_of_one_rotation_restored ha ha0 p hp hbound htrans hcube hjk
    (irrational_turn_of_cos_three_fifths cos_arccos_three_fifths) hr hbreak hlim

assert_no_sorry closed_subgroup_eq_top_of_pythagorean_rotation
assert_no_sorry continuum_limit_euclidean_of_pythagorean_rotation
assert_pure_kernel closed_subgroup_eq_top_of_pythagorean_rotation
assert_pure_kernel continuum_limit_euclidean_of_pythagorean_rotation

end PhysProof.Constructive.LatticeContinuum
