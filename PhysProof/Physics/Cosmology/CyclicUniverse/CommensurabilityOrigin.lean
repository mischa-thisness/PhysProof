import PhysProof.Physics.Cosmology.CyclicUniverse.Periodicity
import Mathlib.Algebra.Order.Round

/-! Quantum Cyclic Universe — Why Commensurability Is Not Fine-Tuned — Attacks the paper's deepest open question ("why should the spectrum be commensurable? we have no idea"). -/

set_option linter.style.longLine false

namespace PhysProof
namespace CyclicUniverse

open Complex Real

variable {D : ℕ}

def IsHOSubset (E : Fin D → ℝ) (ω : ℝ) : Prop := ∀ k, ∃ n : ℤ, E k = (n : ℝ) * ω

theorem commensurable_iff_hoSubset (E : Fin D → ℝ) (ω : ℝ) :
    Commensurable E ω ↔ (0 < ω ∧ IsHOSubset E ω) := Iff.rfl

theorem commensurable_imp_rational_ratios {E : Fin D → ℝ} {ω : ℝ}
    (h : Commensurable E ω) (j k : Fin D) (hEj : E j ≠ 0) :
    ∃ q : ℚ, E k / E j = (q : ℝ) := by
  obtain ⟨hω, hp⟩ := h
  obtain ⟨pj, hpj⟩ := hp j
  obtain ⟨pk, hpk⟩ := hp k
  have hpjne : (pj : ℝ) ≠ 0 := fun h0 => hEj (by rw [hpj, h0, zero_mul])
  refine ⟨(pk : ℚ) / (pj : ℚ), ?_⟩
  rw [hpk, hpj]
  push_cast
  field_simp

theorem commensurable_dense (E : Fin D → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (E' : Fin D → ℝ) (ω : ℝ), Commensurable E' ω ∧ ∀ k, |E k - E' k| < ε := by
  refine ⟨fun k => (round (E k / ε) : ℝ) * ε, ε,
          ⟨hε, fun k => ⟨round (E k / ε), rfl⟩⟩, ?_⟩
  intro k
  have hround : |E k / ε - (round (E k / ε) : ℝ)| ≤ 1 / 2 := abs_sub_round (E k / ε)
  have hfac : E k - (round (E k / ε) : ℝ) * ε = ε * (E k / ε - (round (E k / ε) : ℝ)) := by
    field_simp
  rw [hfac, abs_mul, abs_of_pos hε]
  have hmul : ε * |E k / ε - (round (E k / ε) : ℝ)| ≤ ε * (1 / 2) :=
    mul_le_mul_of_nonneg_left hround hε.le
  linarith

theorem commensurable_approx_error (E : Fin D → ℝ) {ε : ℝ} (hε : 0 < ε) (k : Fin D) :
    |E k - (round (E k / ε) : ℝ) * ε| ≤ ε / 2 := by
  have hround : |E k / ε - (round (E k / ε) : ℝ)| ≤ 1 / 2 := abs_sub_round (E k / ε)
  have hfac : E k - (round (E k / ε) : ℝ) * ε = ε * (E k / ε - (round (E k / ε) : ℝ)) := by
    field_simp
  rw [hfac, abs_mul, abs_of_pos hε]
  have hmul : ε * |E k / ε - (round (E k / ε) : ℝ)| ≤ ε * (1 / 2) :=
    mul_le_mul_of_nonneg_left hround hε.le
  linarith

end CyclicUniverse
end PhysProof

namespace PhysProof
assert_no_sorry CyclicUniverse.commensurable_iff_hoSubset
assert_no_sorry CyclicUniverse.commensurable_imp_rational_ratios
assert_no_sorry CyclicUniverse.commensurable_dense
assert_no_sorry CyclicUniverse.commensurable_approx_error
end PhysProof
