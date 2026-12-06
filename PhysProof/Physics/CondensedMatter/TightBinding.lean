import PhysProof.Physics.CondensedMatter.CrystalLattice
import PhysProof.Analysis.UnboundedOperator.Spectrum
import PhysProof.Analysis.UnboundedOperator.AnalyticVector
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Util.AssertNoSorry

/-! Tight Binding — Tight-binding Hamiltonian as Hermitian matrix, wraps to UnboundedOperator. -/

namespace PhysProof

structure TightBindingHamiltonian (N : ℕ) where
  hopping : Fin N → Fin N → ℂ
  onsite : Fin N → ℝ
  hermitian : ∀ (i j : Fin N),
    hopping i j = starRingEnd ℂ (hopping j i)

def sshModel (N : ℕ) (t1 t2 : ℝ) : TightBindingHamiltonian (2 * N) where
  hopping := fun i j =>
    if j.val = i.val + 1 ∨ i.val = j.val + 1 then
      if (min i.val j.val) % 2 = 0 then (t1 : ℂ) else (t2 : ℂ)
    else 0
  onsite := fun _ => 0
  hermitian := fun i j => by
    have h1 : (i.val = j.val + 1 ∨ j.val = i.val + 1) =
              (j.val = i.val + 1 ∨ i.val = j.val + 1) := propext Or.comm
    have h2 : min j.val i.val = min i.val j.val := Nat.min_comm j.val i.val
    simp only [h1, h2]
    split_ifs <;> simp [Complex.conj_ofReal, map_zero]

def TightBindingHamiltonian.toMatrix {N : ℕ}
    (H : TightBindingHamiltonian N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of (fun i j => H.hopping i j + if i = j then (H.onsite i : ℂ) else 0)

theorem TightBindingHamiltonian.matrix_isHermitian {N : ℕ}
    (H : TightBindingHamiltonian N) :
    H.toMatrix.IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, toMatrix, Matrix.of_apply]
  rw [star_add, H.hermitian i j]
  congr 1
  by_cases hij : j = i
  · subst hij; simp [Complex.conj_ofReal]
  · rw [if_neg hij, if_neg (Ne.symm hij), star_zero]

noncomputable def TightBindingHamiltonian.toCLM {N : ℕ}
    (H : TightBindingHamiltonian N) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  ⟨Matrix.toEuclideanLin H.toMatrix,
   (Matrix.toEuclideanLin H.toMatrix).continuous_of_finiteDimensional⟩

noncomputable def TightBindingHamiltonian.toUnboundedOperator {N : ℕ}
    (H : TightBindingHamiltonian N)
    [Fact (0 < N)] :
    UnboundedOperator (EuclideanSpace ℂ (Fin N)) :=
  UnboundedOperator.ofContinuousLinearMap H.toCLM

theorem TightBindingHamiltonian.isSelfAdjoint {N : ℕ}
    (H : TightBindingHamiltonian N)
    [Fact (0 < N)] :
    H.toUnboundedOperator.IsSelfAdjoint := by
  set T := H.toUnboundedOperator with hT_def
  have hclm_eq : H.toCLM = Matrix.toEuclideanCLM (𝕜 := ℂ) H.toMatrix :=
    ContinuousLinearMap.ext (fun _ => rfl)
  have hclm_sa : IsSelfAdjoint H.toCLM := by
    rw [hclm_eq, IsSelfAdjoint, ← map_star]
    congr 1
    exact H.matrix_isHermitian
  have hsym : ∀ (x y : EuclideanSpace ℂ (Fin N)),
      @inner ℂ _ _ (H.toCLM x) y = @inner ℂ _ _ x (H.toCLM y) := by
    intro x y
    rw [← ContinuousLinearMap.adjoint_inner_right]
    congr 1
    exact congr_fun (congr_arg _ hclm_sa) y
  refine ⟨?_, ?_⟩
  ·
    ext h
    constructor
    ·
      intro _
      exact ⟨H.toCLM h, fun x => (hsym h (↑x)).symm⟩
    ·
      intro _
      exact Submodule.mem_top
  ·
    intro x hmem
    apply T.domain_dense.eq_of_inner_left ℂ
    intro v hv
    have spec := hmem.choose_spec ⟨v, hv⟩
    rw [← spec]
    show @inner ℂ _ _ (↑x) (T.toFun ⟨v, hv⟩) = @inner ℂ _ _ (T.toFun x) v
    change @inner ℂ _ _ (↑x) (H.toCLM v) = @inner ℂ _ _ (H.toCLM ↑x) v
    exact (hsym ↑x v).symm

theorem TightBindingHamiltonian.toCLM_isSelfAdjoint {N : ℕ}
    (H : TightBindingHamiltonian N) :
    IsSelfAdjoint H.toCLM := by
  have hclm_eq : H.toCLM = Matrix.toEuclideanCLM (𝕜 := ℂ) H.toMatrix :=
    ContinuousLinearMap.ext (fun _ => rfl)
  rw [hclm_eq, IsSelfAdjoint, ← map_star]
  congr 1
  exact H.matrix_isHermitian

theorem TightBindingHamiltonian.exists_global_isometry {N : ℕ}
    (H : TightBindingHamiltonian N) [Fact (0 < N)] (s : ℝ) :
    ∃ Φ : EuclideanSpace ℂ (Fin N) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N),
      ∀ v : (UnboundedOperator.candidateU_global H.toUnboundedOperator
              (Complex.I * (s : ℂ))).domain,
        Φ (v : EuclideanSpace ℂ (Fin N))
          = UnboundedOperator.candidateU_global H.toUnboundedOperator
              (Complex.I * (s : ℂ)) v :=
  UnboundedOperator.boundedSelfAdjoint_exists_global_isometry H.toCLM_isSelfAdjoint s

private lemma ofCLM_shift_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (f : E →L[ℂ] E) (z : ℂ) (v : E) :
    (UnboundedOperator.ofContinuousLinearMap f).shiftByScalar z
      ⟨v, Submodule.mem_top⟩ = f v - z • v := rfl

theorem TightBindingHamiltonian.spectrum_eq_eigenvalues {N : ℕ}
    (H : TightBindingHamiltonian N) [Fact (0 < N)] :
    H.toUnboundedOperator.spectrum =
      { z : ℂ | ∃ (v : EuclideanSpace ℂ (Fin N)),
        v ≠ 0 ∧ H.toCLM v = z • v } := by
  ext z
  simp only [UnboundedOperator.spectrum, Set.mem_compl_iff, Set.mem_setOf_eq]
  constructor
  ·
    intro hz
    by_contra h_no_ev
    push_neg at h_no_ev
    apply hz; clear hz
    set shift := H.toCLM.toLinearMap - z • LinearMap.id
    have hshift_inj : Function.Injective shift := by
      intro a b hab
      by_contra h_ne
      simp only [shift, LinearMap.sub_apply, ContinuousLinearMap.coe_coe,
        LinearMap.smul_apply, LinearMap.id_apply] at hab
      exact h_no_ev (a - b) (sub_ne_zero.mpr h_ne) (by
        rw [← sub_eq_zero, map_sub, smul_sub, sub_sub_sub_comm, sub_eq_zero]; exact hab)
    have hshift_surj : Function.Surjective shift :=
      LinearMap.injective_iff_surjective.mp hshift_inj
    have hinj : Function.Injective (H.toUnboundedOperator.shiftByScalar z) := by
      intro ⟨a, _⟩ ⟨b, _⟩ hab
      exact Subtype.ext (hshift_inj (show shift a = shift b from hab))
    have hsurj : Function.Surjective (H.toUnboundedOperator.shiftByScalar z) := by
      intro y
      obtain ⟨x, hx⟩ := hshift_surj y
      exact ⟨⟨x, Submodule.mem_top⟩, show shift x = y from hx⟩
    have hclosed : H.toUnboundedOperator.IsClosed := by
      change _root_.IsClosed (H.toUnboundedOperator.graph :
        Set (EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin N)))
      apply IsSeqClosed.isClosed
      intro u p hu hlim
      have hfst : Filter.Tendsto (fun n => (u n).1) Filter.atTop (nhds p.1) :=
        (continuous_fst.tendsto _).comp hlim
      have hsnd : Filter.Tendsto (fun n => (u n).2) Filter.atTop (nhds p.2) :=
        (continuous_snd.tendsto _).comp hlim
      choose xu hxu using hu
      have hvals : ∀ n, (u n).1 = ↑(xu n) ∧ (u n).2 = H.toCLM ↑(xu n) := by
        intro n
        have := hxu n
        exact ⟨(congr_arg Prod.fst this).symm, (congr_arg Prod.snd this).symm⟩
      have hTconv : Filter.Tendsto (fun n => H.toCLM (u n).1) Filter.atTop (nhds (H.toCLM p.1)) :=
        (H.toCLM.continuous.tendsto _).comp hfst
      have hsnd' : Filter.Tendsto (fun n => (u n).2) Filter.atTop (nhds (H.toCLM p.1)) := by
        have : (fun n => (u n).2) = (fun n => H.toCLM (u n).1) := by
          ext n; rw [(hvals n).2, (hvals n).1]
        rw [this]; exact hTconv
      have hp2 : p.2 = H.toCLM p.1 := tendsto_nhds_unique hsnd hsnd'
      refine ⟨⟨p.1, Submodule.mem_top⟩, ?_⟩
      have : H.toUnboundedOperator.toFun ⟨p.1, Submodule.mem_top⟩ = H.toCLM p.1 := rfl
      rw [Prod.mk.injEq]; exact ⟨rfl, by rw [this, hp2]⟩
    exact ⟨⟨hinj, hsurj⟩, UnboundedOperator.closed_bijective_boundedInverse
      H.toUnboundedOperator z hclosed hinj hsurj⟩
  ·
    rintro ⟨v, hv_ne, hv_ev⟩
    intro ⟨⟨hinj, _⟩, _⟩
    let x : H.toUnboundedOperator.domain := ⟨v, Submodule.mem_top⟩
    have hx_zero : H.toUnboundedOperator.shiftByScalar z x = 0 :=
      show H.toCLM v - z • v = 0 from by rw [hv_ev, sub_self]
    have hx_ne : x ≠ 0 := fun h => hv_ne (congr_arg Subtype.val h)
    exact hx_ne (hinj (by rw [hx_zero, map_zero]))

end PhysProof

namespace PhysProof
assert_no_sorry TightBindingHamiltonian.isSelfAdjoint
assert_no_sorry TightBindingHamiltonian.matrix_isHermitian
assert_no_sorry TightBindingHamiltonian.spectrum_eq_eigenvalues
assert_no_sorry TightBindingHamiltonian.toCLM
assert_no_sorry TightBindingHamiltonian.toUnboundedOperator
assert_no_sorry sshModel
assert_no_sorry TightBindingHamiltonian.toCLM_isSelfAdjoint
assert_no_sorry TightBindingHamiltonian.exists_global_isometry
end PhysProof
