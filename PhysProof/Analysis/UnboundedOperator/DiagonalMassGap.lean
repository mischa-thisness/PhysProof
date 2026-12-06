import PhysProof.Analysis.UnboundedOperator.DiagonalPVMOnHilbertBasis
import PhysProof.Analysis.UnboundedOperator.DiagonalFunctionalCalculus
import PhysProof.Analysis.UnboundedOperator.PVMIntegration
import PhysProof.Analysis.UnboundedOperator.Adjoint
import Mathlib.Util.AssertNoSorry
import PhysProof.Analysis.UnboundedOperator.ClampedIntegral

/-! First HasMassGap Witness (DiagonalMassGap) — Constructs the first nontrivial instance of the Clay-target predicate HasMassGap: a bounded diagonal operator whose real symbol. -/

open scoped ENNReal
open Filter Function

namespace PhysProof

namespace UnboundedOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem ofContinuousLinearMap_adjointDomain_eq_top
    {f : H →L[ℂ] H} (hf : _root_.IsSelfAdjoint f) :
    ((ofContinuousLinearMap f).adjointDomain : Set H) = Set.univ := by
  refine Set.eq_univ_of_forall (fun y => ?_)
  refine ⟨f y, fun x => ?_⟩
  have hsymm : ∀ a b : H, @inner ℂ H _ (f a) b = @inner ℂ H _ a (f b) := by
    intro a b
    have h := hf.adjoint_eq
    calc @inner ℂ H _ (f a) b
        = @inner ℂ H _ ((ContinuousLinearMap.adjoint f) a) b := by rw [h]
      _ = @inner ℂ H _ a (f b) := ContinuousLinearMap.adjoint_inner_left f b a
  exact (hsymm y ↑x).symm

theorem ofContinuousLinearMap_isSelfAdjoint
    {f : H →L[ℂ] H} (hf : _root_.IsSelfAdjoint f) :
    (ofContinuousLinearMap f).IsSelfAdjoint := by
  constructor
  ·
    rw [ofContinuousLinearMap_adjointDomain_eq_top hf]
    rfl
  ·
    intro x hmem
    set z := (⟨(↑x : H), hmem⟩ :
      (ofContinuousLinearMap f).adjointDomain).property.choose with hz
    have hspec := (⟨(↑x : H), hmem⟩ :
      (ofContinuousLinearMap f).adjointDomain).property.choose_spec
    have hsymm : ∀ a b : H, @inner ℂ H _ (f a) b = @inner ℂ H _ a (f b) := by
      intro a b
      have h := hf.adjoint_eq
      calc @inner ℂ H _ (f a) b
          = @inner ℂ H _ ((ContinuousLinearMap.adjoint f) a) b := by rw [h]
        _ = @inner ℂ H _ a (f b) := ContinuousLinearMap.adjoint_inner_left f b a
    have hdiff : ∀ w : H, @inner ℂ H _ (z - f ↑x) w = 0 := by
      intro w
      have hw : w ∈ (⊤ : Submodule ℂ H) := trivial
      have h1 : @inner ℂ H _ (↑x : H) (f w) = @inner ℂ H _ z w := hspec ⟨w, hw⟩
      have h2 : @inner ℂ H _ (f ↑x) w = @inner ℂ H _ (↑x : H) (f w) :=
        hsymm ↑x w
      rw [inner_sub_left, ← h1, ← h2, sub_self]
    have hzero : z - f ↑x = 0 := by
      have := hdiff (z - f ↑x)
      rwa [inner_self_eq_zero] at this
    have : z = f ↑x := by
      have h := sub_eq_zero.mp hzero
      exact h
    exact this

variable {ι : Type*} [Nonempty ι]

noncomputable def diagGapOperator (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (M : ℝ) (hM : ∀ i, ‖(lam i : ℂ)‖ ≤ M) : UnboundedOperator H :=
  ofContinuousLinearMap (diagOnBasis b (fun i => (lam i : ℂ)) M hM)

theorem diagGapOperator_isSelfAdjoint (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (M : ℝ) (hM : ∀ i, ‖(lam i : ℂ)‖ ≤ M) :
    (diagGapOperator b lam M hM).IsSelfAdjoint :=
  ofContinuousLinearMap_isSelfAdjoint
    (diagOnBasis_isSelfAdjoint b _ M hM (fun i => by
      simp [Complex.star_def, Complex.conj_ofReal]))

open ProjectionValuedMeasure in
theorem clampIntegral_diagPVM_eq_diagOnBasis_of_le (b : HilbertBasis ι ℂ H)
    (lam : ι → ℝ) (M : ℝ) (hM : ∀ i, ‖(lam i : ℂ)‖ ≤ M) (N : ℕ)
    (hN : M ≤ (N : ℝ)) :
    clampIntegral (diagPVM b lam) N
      = diagOnBasis b (fun i => (lam i : ℂ)) M hM := by
  have heval : clampIntegral (diagPVM b lam) N
      = diagOnBasis b (fun i => clampId N (lam i)) (N : ℝ)
          (fun i => norm_clampId_le N (lam i)) :=
    integralBoundedContinuous_diagPVM b lam (clampId N) (N : ℝ)
      (norm_clampId_le N) (clampId_continuous N)
  rw [heval]
  ext x
  rw [diagOnBasis_apply, diagOnBasis_apply]
  congr 1
  apply lp.ext
  funext i
  simp only [mulLp_apply, smul_eq_mul]
  have habs : |lam i| ≤ (N : ℝ) := by
    have h := hM i
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    exact h.trans hN
  rw [clampId_of_abs_le N habs]

open ProjectionValuedMeasure in
theorem tendsto_clampIntegrals_diagOnBasis (b : HilbertBasis ι ℂ H)
    (lam : ι → ℝ) (M : ℝ) (hM : ∀ i, ‖(lam i : ℂ)‖ ≤ M) (x : H) :
    Tendsto (fun N : ℕ => clampIntegral (diagPVM b lam) N x) atTop
      (nhds (diagOnBasis b (fun i => (lam i : ℂ)) M hM x)) := by
  refine tendsto_atTop_of_eventually_const (i₀ := ⌈M⌉₊) (fun N hN => ?_)
  rw [clampIntegral_diagPVM_eq_diagOnBasis_of_le b lam M hM N
    ((Nat.le_ceil M).trans (Nat.cast_le.mpr hN))]

open ProjectionValuedMeasure in
theorem mem_clampDomain_diagPVM_of_bounded (b : HilbertBasis ι ℂ H)
    (lam : ι → ℝ) (M : ℝ) (hM : ∀ i, ‖(lam i : ℂ)‖ ≤ M) (x : H) :
    x ∈ (clampedIntegralUnbounded (diagPVM b lam)).domain := by
  rw [mem_clampDomain_iff]
  exact ((tendsto_clampIntegrals_diagOnBasis b lam M hM x).norm).bddAbove_range

open ProjectionValuedMeasure in
theorem diagGapOperator_representsC_raw (b : HilbertBasis ι ℂ H)
    (lam : ι → ℝ) (M : ℝ) (hM : ∀ i, ‖(lam i : ℂ)‖ ≤ M) :
    PVMRepresentsC (diagGapOperator b lam M hM) (diagPVM b lam) := by
  constructor
  · ext z
    simp only [SetLike.mem_coe]
    exact ⟨fun _ => mem_clampDomain_diagPVM_of_bounded b lam M hM z,
      fun _ => trivial⟩
  · intro x hxT hxE y
    have happ : (clampedIntegralUnbounded (diagPVM b lam)).toFun ⟨x, hxE⟩
        = diagOnBasis b (fun i => (lam i : ℂ)) M hM x :=
      clampedIntegralUnbounded_apply_eq_of_tendsto _ x hxE
        (tendsto_clampIntegrals_diagOnBasis b lam M hM x)
    rw [happ]
    rfl

noncomputable def diagSpectralMeasure (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (M : ℝ) (hM : ∀ i, ‖(lam i : ℂ)‖ ≤ M) :
    SpectralMeasure (diagGapOperator b lam M hM)
      (diagGapOperator_isSelfAdjoint b lam M hM) :=
  ⟨diagPVM b lam, diagGapOperator_representsC_raw b lam M hM⟩

theorem diagPVM_hasMassGap (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (M : ℝ) (hM : ∀ i, ‖(lam i : ℂ)‖ ≤ M) (Δ : ℝ) (hΔ : 0 < Δ)
    (hgap : ∀ i, lam i ∉ Set.Ioo 0 Δ) (hmass : ∃ i, lam i ∈ Set.Ici Δ) :
    HasMassGap (diagGapOperator b lam M hM)
      (diagGapOperator_isSelfAdjoint b lam M hM)
      (diagSpectralMeasure b lam M hM) Δ :=
  ⟨hΔ,
   fun _S hS => diagProj_gap_window_zero b lam hgap hS,
   diagProj_mass_present b lam hmass⟩

theorem hasMassGap_exists (b : HilbertBasis ι ℂ H) (Δ : ℝ) (hΔ : 0 < Δ) :
    ∃ (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint)
      (E : SpectralMeasure T hsa), HasMassGap T hsa E Δ := by
  have hM : ∀ _ : ι, ‖((Δ : ℝ) : ℂ)‖ ≤ |Δ| := fun _ => by
    simp [Complex.norm_real]
  exact ⟨diagGapOperator b (fun _ => Δ) |Δ| hM,
    diagGapOperator_isSelfAdjoint b _ |Δ| hM,
    diagSpectralMeasure b _ |Δ| hM,
    diagPVM_hasMassGap b _ |Δ| hM Δ hΔ
      (fun _ h => absurd h.2 (lt_irrefl Δ))
      ⟨Classical.arbitrary ι, le_refl Δ⟩⟩

end UnboundedOperator

end PhysProof

namespace PhysProof
assert_no_sorry UnboundedOperator.ofContinuousLinearMap_adjointDomain_eq_top
assert_no_sorry UnboundedOperator.ofContinuousLinearMap_isSelfAdjoint
assert_no_sorry UnboundedOperator.diagGapOperator_isSelfAdjoint
assert_no_sorry UnboundedOperator.diagGapOperator_representsC_raw
assert_no_sorry UnboundedOperator.diagPVM_hasMassGap
assert_no_sorry UnboundedOperator.hasMassGap_exists
end PhysProof
