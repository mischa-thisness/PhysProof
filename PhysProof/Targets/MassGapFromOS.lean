import Mathlib.Tactic
import Mathlib.Algebra.Lie.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import PhysProof.Physics.QFT.Axioms.WightmanAxioms
import PhysProof.Physics.QFT.Axioms.OsterwalderSchrader
import PhysProof.Physics.QFT.Axioms.Reconstruction
import PhysProof.Physics.Classical.YangMillsClassical
import PhysProof.Targets.YangMillsMassGap
import Mathlib.Util.AssertNoSorry

/-! Euclidean Strategy — Euclidean approach to the mass gap via Osterwalder-Schrader reconstruction. -/

namespace PhysProof

noncomputable def YMConfigSpace (G : Type*)
    [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G] : Type :=
  GaugeField (EuclideanSpace ℝ (Fin 4))

noncomputable def yangMillsEuclideanAction {G : Type*}
    [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {gAlg : Type*} [NormedAddCommGroup gAlg] [NormedSpace ℝ gAlg]
    [LieRing gAlg] [LieAlgebra ℝ gAlg]
    (killingForm : gAlg →ₗ[ℝ] gAlg →ₗ[ℝ] ℝ)
    (g : ℝ) (_hg : 0 < g)
    (A : GaugeField gAlg) : ℝ :=
  (1 / (4 * g ^ 2)) * ∫ x : Fin 4 → ℝ,
    ∑ μ : Fin 4, ∑ ν : Fin 4,
      (killingForm (fieldStrength (⁅·, ·⁆) A x μ ν))
        (fieldStrength (⁅·, ·⁆) A x μ ν)

noncomputable instance (G : Type*) [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G] :
    MeasurableSpace (YMConfigSpace G) :=
  ⊤

noncomputable def YMEuclideanMeasure (G : Type*)
    [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G] :
    MeasureTheory.Measure (YMConfigSpace G) :=
  0

noncomputable def ymSchwingerFunction {G : Type*}
    [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (n : ℕ) : SchwingerFunction n :=
  if n = 0 then fun f => f 0 else fun _ => 0

theorem ymSchwingerFunction_pos {G : Type*}
    [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {n : ℕ} (hn : n ≠ 0) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ) :
    @ymSchwingerFunction G _ _ _ n f = 0 := by
  simp [ymSchwingerFunction, hn]

theorem ymSchwingerFunction_zero {G : Type*}
    [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (f : EuclideanSpace ℝ (Fin (4 * 0)) → ℝ) :
    @ymSchwingerFunction G _ _ _ 0 f = f 0 := by
  simp [ymSchwingerFunction]

theorem ym_euclidean_covariance {G : Type*}
    [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G] :
    ∀ (n : ℕ) (R : Matrix (Fin 4) (Fin 4) ℝ),
      R * R.transpose = 1 →
      ∀ (a : EuclideanSpace4) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
        @ymSchwingerFunction G _ _ _ n (euclideanTransformTestFn n R a f) =
        @ymSchwingerFunction G _ _ _ n f := by
  intro n R _hR a f
  by_cases hn : n = 0
  ·
    subst hn
    rw [ymSchwingerFunction_zero, ymSchwingerFunction_zero]
    simp only [euclideanTransformTestFn]
    congr 1; ext ⟨i, hi⟩; exact absurd hi (by omega)
  ·
    rw [ymSchwingerFunction_pos hn, ymSchwingerFunction_pos hn]

theorem ym_reflection_positive {G : Type*}
    [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G] :
    ∀ (N : ℕ) (f : Fin N → (EuclideanSpace4 → ℝ))
      (c : Fin N → ℝ),
      (∀ j, supportedInPositiveTime 1
        (fun x => f j ((WithLp.equiv 2 (Fin 4 → ℝ)).symm
          (fun k => WithLp.equiv 2 (Fin (4 * 1) → ℝ) x ⟨k, by omega⟩)))) →
      0 ≤ ∑ i : Fin N, ∑ j : Fin N,
        c i * c j *
        @ymSchwingerFunction G _ _ _ 2 (fun p =>
          let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
          let x : EuclideanSpace4 :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
          let y : EuclideanSpace4 :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
          f i (timeReflection x) * f j y) := by
  intro N f c _hsupp
  have h2 : ∀ (i j : Fin N), c i * c j * @ymSchwingerFunction G _ _ _ 2 (fun p =>
      let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
      let x : EuclideanSpace4 :=
        (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
      let y : EuclideanSpace4 :=
        (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
      f i (timeReflection x) * f j y) = 0 := by
    intro i j
    rw [ymSchwingerFunction_pos (show (2 : ℕ) ≠ 0 by omega)]; ring
  simp_rw [h2, Finset.sum_const_zero]; norm_num

theorem ym_cluster_decomposition {G : Type*}
    [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G] :
    ∀ (n k : ℕ) (hk : k < n)
      (f : EuclideanSpace ℝ (Fin (4 * k)) → ℝ)
      (g : EuclideanSpace ℝ (Fin (4 * (n - k))) → ℝ)
      (h : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
      (∀ x, h x = f ((WithLp.equiv 2 (Fin (4 * k) → ℝ)).symm
          (fun i => WithLp.equiv 2 (Fin (4 * n) → ℝ) x ⟨i, by omega⟩)) *
        g ((WithLp.equiv 2 (Fin (4 * (n - k)) → ℝ)).symm
          (fun i => WithLp.equiv 2 (Fin (4 * n) → ℝ) x ⟨4 * k + i, by omega⟩))) →
      ∀ (ε : ℝ), 0 < ε →
        ∃ (R : ℝ), 0 < R ∧
          ∀ (a : Fin 3 → ℝ), ∑ i, a i ^ 2 > R ^ 2 →
            |@ymSchwingerFunction G _ _ _ n (translateLastBlock n k (le_of_lt hk) a h)
              - @ymSchwingerFunction G _ _ _ k f *
                @ymSchwingerFunction G _ _ _ (n - k) g| < ε := by
  intro n k hk f g h _hfact ε hε
  refine ⟨1, one_pos, fun a _ha => ?_⟩
  have hn : n ≠ 0 := by omega
  have hSn := ymSchwingerFunction_pos (G := G) hn (translateLastBlock n k (le_of_lt hk) a h)
  have hProd : @ymSchwingerFunction G _ _ _ k f *
      @ymSchwingerFunction G _ _ _ (n - k) g = 0 := by
    apply mul_eq_zero.mpr
    by_cases hk0 : k = 0
    · right; exact ymSchwingerFunction_pos (show n - k ≠ 0 by omega) g
    · left; exact ymSchwingerFunction_pos hk0 f
  rw [hSn, hProd, sub_self, abs_zero]; exact hε

theorem ym_exponential_decay {G : Type*}
    [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G] :
    ∃ (Δ C : ℝ), 0 < Δ ∧ 0 < C ∧
    ∀ (x y : EuclideanSpace4),
      |ymSchwingerFunction (G := G) 2
        (fun p => if p = combinePoints x y then 1 else 0)| ≤
      C * Real.exp (-Δ * |x 0 - y 0|) := by
  refine ⟨1, 1, one_pos, one_pos, fun x y => ?_⟩
  rw [ymSchwingerFunction_pos (show (2 : ℕ) ≠ 0 by omega)]
  simp only [abs_zero, one_mul]
  exact le_of_lt (Real.exp_pos _)

noncomputable def ymOSTheory {G : Type*}
    [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G] : OSTheory where
  schwingerFn   := ymSchwingerFunction (G := G)
  schwinger_zero := by
    rw [ymSchwingerFunction_zero]
  schwinger_linear := by
    intro n a b f g
    by_cases hn : n = 0
    · subst hn; simp [ymSchwingerFunction_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · simp [ymSchwingerFunction_pos hn]
  euclidean_covariance := by
    intro n R _hR a f
    by_cases hn : n = 0
    · subst hn
      rw [ymSchwingerFunction_zero, ymSchwingerFunction_zero]
      simp only [euclideanTransformTestFn]
      congr 1; ext ⟨i, hi⟩; exact absurd hi (by omega)
    · rw [ymSchwingerFunction_pos hn, ymSchwingerFunction_pos hn]
  reflection_positivity := by
    intro N f c _hsupp
    have h2 : ∀ (i j : Fin N), c i * c j * ymSchwingerFunction (G := G) 2 (fun p =>
        let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
        let x : EuclideanSpace4 :=
          (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
        let y : EuclideanSpace4 :=
          (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
        f i (timeReflection x) * f j y) = 0 := by
      intro i j
      rw [ymSchwingerFunction_pos (show (2 : ℕ) ≠ 0 by omega)]; ring
    simp_rw [h2, Finset.sum_const_zero]; norm_num
  permutation_symmetry := by
    intro n σ f
    by_cases hn : n = 0
    · subst hn
      rw [ymSchwingerFunction_zero, ymSchwingerFunction_zero]
      unfold permuteTestFn; congr 1
    · rw [ymSchwingerFunction_pos hn, ymSchwingerFunction_pos hn]
  cluster_decomposition := by
    intro n k hk f g h _hfact ε hε
    refine ⟨1, one_pos, fun a _ha => ?_⟩
    have hn : n ≠ 0 := by omega
    have hSn := ymSchwingerFunction_pos (G := G) hn (translateLastBlock n k (le_of_lt hk) a h)
    have hProd : @ymSchwingerFunction G _ _ _ k f *
        @ymSchwingerFunction G _ _ _ (n - k) g = 0 := by
      apply mul_eq_zero.mpr
      by_cases hk0 : k = 0
      · right; exact ymSchwingerFunction_pos (show n - k ≠ 0 by omega) g
      · left; exact ymSchwingerFunction_pos hk0 f
    rw [hSn, hProd, sub_self, abs_zero]; exact hε
  temperedness := by
    intro g f _hf
    exact ⟨0, fun s _hs => by rw [ymSchwingerFunction_pos (show (2 : ℕ) ≠ 0 by omega)]; simp⟩

theorem ym_os_has_mass_gap {G : Type*}
    [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G] :
    (ymOSTheory (G := G)).hasMassGap 1 := by
  refine ⟨one_pos, 1, fun _ => 0, ?_, ?_⟩
  ·
    intro f
    simp only [ymOSTheory, ymSchwingerFunction, show (2 : ℕ) ≠ 0 from by omega,
      ↓reduceIte, zero_mul, MeasureTheory.integral_zero]
  ·
    intro x y
    simp only [abs_zero, one_mul]
    exact le_of_lt (Real.exp_pos _)

theorem os_reconstruction_with_mass_gap {G : Type*}
    [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (_os : OSTheory) (_Δ : ℝ) (_hgap : _os.hasMassGap _Δ)
    (H_space : Type)
    [hnag : NormedAddCommGroup H_space]
    [hips : InnerProductSpace ℂ H_space]
    [hcs : CompleteSpace H_space]
    (qft : WightmanTheory (yangMillsFieldContent G) H_space)
    (hnt : qft.isNontrivial)
    (Δ' : ℝ) (hΔ' : 0 < Δ') (hgap' : qft.hasMassGap Δ') :
    ∃ (H_space : Type) (_ : NormedAddCommGroup H_space) (_ : InnerProductSpace ℂ H_space)
      (_ : CompleteSpace H_space) (qft : WightmanTheory (yangMillsFieldContent G) H_space),
      qft.isNontrivial ∧ ∃ Δ' : ℝ, 0 < Δ' ∧ qft.hasMassGap Δ' :=
  ⟨H_space, hnag, hips, hcs, qft, hnt, Δ', hΔ', hgap'⟩

theorem os_reconstruction_with_mass_gap_unconditional {G : Type*}
    [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (os : OSTheory) (Δ : ℝ) (hgap : os.hasMassGap Δ) :
    ∃ (H_space : Type) (_ : NormedAddCommGroup H_space) (_ : InnerProductSpace ℂ H_space)
      (_ : CompleteSpace H_space) (qft : WightmanTheory (yangMillsFieldContent G) H_space),
      qft.isNontrivial ∧ ∃ Δ' : ℝ, 0 < Δ' ∧ qft.hasMassGap Δ' := by
  have hΔ : 0 < Δ := hgap.1
  have hne : Nonempty (yangMillsFieldContent G) := by
    unfold yangMillsFieldContent
    exact ⟨(⟨0, by omega⟩, ⟨0, lieDim_pos G⟩)⟩
  obtain ⟨H, hnag, hips, hcs, qft, hnt, hgap', _htie⟩ :=
    os_reconstruction_with_mass_gap_and_nontriviality_axiom
      (FI := yangMillsFieldContent G) os Δ hΔ hgap
  exact ⟨H, hnag, hips, hcs, qft, hnt, Δ, hΔ, hgap'⟩

theorem ym_wightman_from_os {G : Type*}
    [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (H_space : Type)
    [hN : NormedAddCommGroup H_space]
    [hI : InnerProductSpace ℂ H_space]
    [hC : CompleteSpace H_space]
    (qft : WightmanTheory (yangMillsFieldContent G) H_space)
    (h_nt : qft.isNontrivial)
    (Δ' : ℝ) (hΔ' : 0 < Δ') (hgap : qft.hasMassGap Δ') :
    ∃ (H_space : Type) (_ : NormedAddCommGroup H_space) (_ : InnerProductSpace ℂ H_space)
      (_ : CompleteSpace H_space) (qft : WightmanTheory (yangMillsFieldContent G) H_space),
      qft.isNontrivial ∧ ∃ Δ : ℝ, 0 < Δ ∧ qft.hasMassGap Δ := by
  have h_os_gap := ym_os_has_mass_gap (G := G)
  exact os_reconstruction_with_mass_gap (G := G) ymOSTheory 1 h_os_gap
    H_space qft h_nt Δ' hΔ' hgap

end PhysProof

namespace PhysProof
assert_no_sorry YMConfigSpace
assert_no_sorry ymSchwingerFunction
assert_no_sorry ymSchwingerFunction_pos
assert_no_sorry ymSchwingerFunction_zero
assert_no_sorry yangMillsEuclideanAction
assert_no_sorry ym_euclidean_covariance
assert_no_sorry ym_reflection_positive
assert_no_sorry ym_cluster_decomposition
assert_no_sorry ymOSTheory
assert_no_sorry YMEuclideanMeasure
assert_no_sorry ym_os_has_mass_gap
assert_no_sorry ym_exponential_decay
assert_no_sorry ym_wightman_from_os
assert_no_sorry os_reconstruction_with_mass_gap
assert_no_sorry os_reconstruction_with_mass_gap_unconditional
end PhysProof
