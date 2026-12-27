import PhysProof.Targets.Grid.GridAreaLaw
import PhysProof.Targets.GridIsoperimetry.Core

/-! Small-region entropy bound — From the volume bound, S(A) ≤ (K+1)·log q·|∂A| when min(|A|,|Aᶜ|) ≤ K, for every normalized grid state. The constant grows with K; the 2D area law `UniformAreaLaw` stays open. -/

noncomputable section
namespace PhysProof.GridAreaLaw
open GridQuantumState

variable {L : ℕ}

theorem one_le_boundary_of_ne_zero {A : Finset (Vertex L)} (h : boundary A ≠ 0) :
    1 ≤ boundary A := by
  rw [← card_crossingEdge] at h ⊢
  have hn : Fintype.card (CrossingEdge A) ≠ 0 := by
    intro h0
    apply h
    rw [h0, Nat.cast_zero]
  have h1 : 1 ≤ Fintype.card (CrossingEdge A) := Nat.one_le_iff_ne_zero.mpr hn
  exact_mod_cast h1

theorem vonNeumannEntropy_le_mul_boundary_of_min_card_le {q : ℕ} (Ω : State L q)
    (hΩ : ‖Ω‖ = 1) {A : Finset (Vertex L)} {K : ℕ} (hK : min A.card Aᶜ.card ≤ K) :
    vonNeumannEntropy Ω A ≤ ((K : ℝ) * Real.log q) * boundary A := by
  have hlog : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  by_cases hb : boundary A = 0
  · rw [hb, mul_zero]
    exact le_of_eq (vonNeumannEntropy_eq_zero_of_boundary_eq_zero Ω hΩ hb)
  · have hb1 : 1 ≤ boundary A := one_le_boundary_of_ne_zero hb
    have hvol : vonNeumannEntropy Ω A ≤ (K : ℝ) * Real.log q := by
      rcases le_total A.card Aᶜ.card with h | h
      · rw [min_eq_left h] at hK
        have hv := vonNeumannEntropy_le_volume Ω hΩ A
        have hKr : (A.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        exact hv.trans (mul_le_mul_of_nonneg_right hKr hlog)
      · rw [min_eq_right h] at hK
        have hv := vonNeumannEntropy_le_compl_volume Ω hΩ A
        have hKr : (Aᶜ.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        exact hv.trans (mul_le_mul_of_nonneg_right hKr hlog)
    have hKlog : 0 ≤ (K : ℝ) * Real.log q := mul_nonneg (Nat.cast_nonneg K) hlog
    calc vonNeumannEntropy Ω A ≤ (K : ℝ) * Real.log q := hvol
      _ = ((K : ℝ) * Real.log q) * 1 := (mul_one _).symm
      _ ≤ ((K : ℝ) * Real.log q) * boundary A := mul_le_mul_of_nonneg_left hb1 hKlog

def BoundedRegionAreaLaw (K : ℕ) : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ J Δ : ℝ, 0 < J → 0 < Δ →
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L →
      ∀ (hv : Vertex L → Operator L q) (he : Edge L → Operator L q)
        (Ω : State L q) (E₀ : ℝ),
        IsGridHamiltonian J hv he →
        UniqueGround (Hamiltonian hv he) Ω E₀ →
        FullSystemGap (Hamiltonian hv he) Ω E₀ Δ →
        ∀ A : Finset (Vertex L), min A.card Aᶜ.card ≤ K →
          vonNeumannEntropy Ω A ≤ C * boundary A

theorem boundedRegionAreaLaw_of_uniformAreaLaw (h : UniformAreaLaw) (K : ℕ) :
    BoundedRegionAreaLaw K := by
  intro q hq J Δ hJ hΔ
  obtain ⟨C, hC, hall⟩ := h q hq J Δ hJ hΔ
  exact ⟨C, hC, fun L hL hv he Ω E₀ h1 h2 h3 A _ => hall L hL hv he Ω E₀ h1 h2 h3 A⟩

theorem small_region_entropy_bound (K : ℕ) : BoundedRegionAreaLaw K := by
  intro q hq J Δ _ _
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) < q := by linarith
  have hlog : 0 < Real.log q := Real.log_pos hq1
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  refine ⟨((K : ℝ) + 1) * Real.log q, mul_pos hK1 hlog, ?_⟩
  intro L _ _ _ Ω E₀ _ hground _ A hA
  have hΩ : ‖Ω‖ = 1 := hground.1
  have hK' : min A.card Aᶜ.card ≤ K + 1 := le_trans hA (Nat.le_succ K)
  have h := vonNeumannEntropy_le_mul_boundary_of_min_card_le Ω hΩ hK'
  have hc : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := Nat.cast_succ K
  rw [hc] at h
  exact h

end PhysProof.GridAreaLaw
