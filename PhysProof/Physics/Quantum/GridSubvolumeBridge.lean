import Mathlib.Util.AssertNoSorry
import OAI.MathematicalPhysics.PEPSSubvolume.Subvolume
import PhysProof.Physics.Quantum.GridState
import PhysProof.Util.AssertPureKernel

/-! Grid Subvolume Entanglement Bridge — Unconditional 2D gapped square-box subvolume law `S(Ω_box) ≤ C · n^(1+e)` for some `e < 1` on `PhysProof.GridQuantumState`. -/

namespace PhysProof.GridQuantumState

noncomputable section

def edgeEquiv (L : ℕ) :
    Edge L ≃ OAI.PolynomialPEPS.PinnedEntropy.Edge L where
  toFun e := ⟨e.val, e.property⟩
  invFun e := ⟨e.val, e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma hamiltonian_eq {L q : ℕ}
    (hv : Vertex L → Operator L q) (he : Edge L → Operator L q) :
    Hamiltonian hv he =
      OAI.PolynomialPEPS.PinnedEntropy.Hamiltonian hv (fun e => he ((edgeEquiv L).symm e)) := by
  unfold Hamiltonian OAI.PolynomialPEPS.PinnedEntropy.Hamiltonian
  congr 1

private lemma isGridHamiltonian_iff {L q : ℕ} {J : ℝ}
    (hv : Vertex L → Operator L q) (he : Edge L → Operator L q) :
    IsGridHamiltonian J hv he ↔
      OAI.PolynomialPEPS.PinnedEntropy.IsGridHamiltonian J hv
        (fun e => he ((edgeEquiv L).symm e)) := by
  unfold IsGridHamiltonian OAI.PolynomialPEPS.PinnedEntropy.IsGridHamiltonian
  rw [← hamiltonian_eq hv he]
  refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, fun e => h2 ((edgeEquiv L).symm e), h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, fun e => h2 (edgeEquiv L e), h3⟩⟩

private lemma hermitian_eigenvalues_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    hA.eigenvalues = hB.eigenvalues := by
  subst h
  rfl

private lemma vonNeumannEntropy_eq {L q : ℕ} (Ω : State L q) (A : Finset (Vertex L)) :
    vonNeumannEntropy Ω A = OAI.PolynomialPEPS.PinnedEntropy.vonNeumannEntropy Ω A := by
  unfold vonNeumannEntropy OAI.PolynomialPEPS.PinnedEntropy.vonNeumannEntropy
  have hrd : reducedDensity Ω A = OAI.PolynomialPEPS.PinnedEntropy.reducedDensity Ω A := by
    unfold reducedDensity OAI.PolynomialPEPS.PinnedEntropy.reducedDensity
    rfl
  have heig := hermitian_eigenvalues_congr
    (reducedDensity_isHermitian Ω A)
    (OAI.PolynomialPEPS.PinnedEntropy.reducedDensity_isHermitian Ω A) hrd
  rw [heig]

theorem uniform_subvolume_square (q : ℕ) (hq : 2 ≤ q) (J Δ : ℝ)
    (hJ : 0 < J) (hΔ : 0 < Δ) :
    ∃ C e : ℝ, 0 < C ∧ 0 < e ∧ e < 1 ∧
      ∀ (L : ℕ) (hv : Vertex L → Operator L q) (he : Edge L → Operator L q)
        (Ω : State L q) (E₀ : ℝ),
        ‖Ω‖ = 1 → IsGridHamiltonian J hv he →
        asMap (Hamiltonian hv he) Ω = (E₀ : ℂ) • Ω →
        FullSystemGap (Hamiltonian hv he) Ω E₀ Δ →
        ∀ (lo₁ lo₂ : ℤ) (n : ℕ), 0 < n →
          vonNeumannEntropy Ω (OAI.PolynomialPEPS.Subvolume.RectangleTiling.box lo₁ lo₂ 1 n) ≤
            C * Real.rpow n (1 + e) := by
  obtain ⟨C, e, hC, he0, he1, hsub⟩ :=
    OAI.PolynomialPEPS.Subvolume.RectangleTiling.uniform_subvolume_square q hq J Δ hJ hΔ
  refine ⟨C, e, hC, he0, he1, fun L hv he Ω E₀ hΩ hH hground hgap lo₁ lo₂ n hn => ?_⟩
  rw [vonNeumannEntropy_eq]
  have hHam := hamiltonian_eq hv he
  have hH' := (isGridHamiltonian_iff hv he).mp hH
  have hground' :
      OAI.PolynomialPEPS.PinnedEntropy.asMap
        (OAI.PolynomialPEPS.PinnedEntropy.Hamiltonian hv (fun e => he ((edgeEquiv L).symm e))) Ω =
        (E₀ : ℂ) • Ω := by
    rw [← hHam]
    exact hground
  have hgap' :
      OAI.PolynomialPEPS.PinnedEntropy.FullSystemGap
        (OAI.PolynomialPEPS.PinnedEntropy.Hamiltonian hv (fun e => he ((edgeEquiv L).symm e)))
        Ω E₀ Δ := by
    rw [← hHam]
    exact hgap
  exact hsub L hv (fun e => he ((edgeEquiv L).symm e)) Ω E₀ hΩ hH' hground' hgap' lo₁ lo₂ n hn

assert_no_sorry uniform_subvolume_square
assert_pure_kernel uniform_subvolume_square

end

end PhysProof.GridQuantumState
