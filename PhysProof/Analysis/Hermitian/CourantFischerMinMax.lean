import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Util.AssertNoSorry

/-! Courant-Fischer min-max for intermediate k — The Courant-Fischer characterization of eigenvalues of a self-adjoint operator `T` on a finite-dimensional Hilbert space `H` states. -/

namespace PhysProof.Analysis.Hermitian

open Module Submodule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

noncomputable def courantFischerValue
    (T : H →L[ℂ] H) (k : ℕ) : ℝ :=
  ⨅ V : { V : Submodule ℂ H // Module.finrank ℂ V = k + 1 },
    ⨆ x : { x : V.val // (x : H) ≠ 0 },
      T.rayleighQuotient (x : H)

theorem rayleighQuotient_iSup_on_span_singleton
    (T : H →L[ℂ] H) (v : H) (hv : v ≠ 0) :
    ⨆ x : { x : (Submodule.span ℂ ({v} : Set H)) // (x : H) ≠ 0 },
      T.rayleighQuotient (x : H) = T.rayleighQuotient v := by
  have hvmem : v ∈ Submodule.span ℂ ({v} : Set H) :=
    Submodule.mem_span_singleton.mpr ⟨1, by simp⟩
  haveI : Nonempty { x : (Submodule.span ℂ ({v} : Set H)) // (x : H) ≠ 0 } :=
    ⟨⟨⟨v, hvmem⟩, hv⟩⟩
  apply le_antisymm
  ·
    refine ciSup_le ?_
    rintro ⟨⟨x, hxmem⟩, hxne⟩
    obtain ⟨c, hcv⟩ := Submodule.mem_span_singleton.mp hxmem
    have hc : c ≠ 0 := by
      intro hc0
      apply hxne
      simp [← hcv, hc0]
    show T.rayleighQuotient x ≤ T.rayleighQuotient v
    rw [← hcv, T.rayleigh_smul v hc]
  ·
    have hbdd : BddAbove (Set.range fun y :
        { x : (Submodule.span ℂ ({v} : Set H)) // (x : H) ≠ 0 } =>
        T.rayleighQuotient (y.1 : H)) := by
      obtain ⟨M, hM⟩ := T.bddAbove_rayleighQuotient
      refine ⟨M, ?_⟩
      rintro _ ⟨y, rfl⟩
      have habs : |T.rayleighQuotient (y.1 : H)| ≤ M := hM ⟨_, rfl⟩
      exact (le_abs_self _).trans habs
    refine le_ciSup_of_le hbdd ⟨⟨v, hvmem⟩, hv⟩ ?_
    rfl

theorem courant_fischer_min_max_base
    (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T) (hpos : 0 < Module.finrank ℂ H) :
    Module.End.HasEigenvalue (T : H →ₗ[ℂ] H)
      ((courantFischerValue T 0 : ℝ) : ℂ) := by
  haveI : Nontrivial H := Module.finrank_pos_iff.mp hpos
  have hT : (T : H →ₗ[ℂ] H).IsSymmetric := hsa.isSymmetric
  have hMathlib := hT.hasEigenvalue_iInf_of_finiteDimensional
  have hbddBelow_rhs :
      BddBelow (Set.range fun x : { x : H // x ≠ 0 } =>
        T.rayleighQuotient (x : H)) := by
    obtain ⟨M, hM⟩ := T.bddAbove_rayleighQuotient
    refine ⟨-M, ?_⟩
    rintro _ ⟨y, rfl⟩
    have habs : |T.rayleighQuotient (y : H)| ≤ M := hM ⟨_, rfl⟩
    have := neg_abs_le (T.rayleighQuotient (y : H))
    linarith
  have hbddBelow_lhs :
      BddBelow (Set.range fun V : { V : Submodule ℂ H // Module.finrank ℂ V = 0 + 1 } =>
        ⨆ x : { x : V.val // (x : H) ≠ 0 }, T.rayleighQuotient (x : H)) := by
    obtain ⟨M, hM⟩ := T.bddAbove_rayleighQuotient
    refine ⟨-M, ?_⟩
    rintro _ ⟨V, rfl⟩
    haveI : Nontrivial V.val :=
      Module.nontrivial_of_finrank_pos (by rw [V.2]; omega)
    obtain ⟨w, hw⟩ : ∃ w : V.val, w ≠ 0 := exists_ne 0
    have hwH_ne : (w : H) ≠ 0 := fun h => hw (Subtype.ext h)
    have hbdd_inner :
        BddAbove (Set.range fun y : { x : V.val // (x : H) ≠ 0 } =>
          T.rayleighQuotient (y.1 : H)) := by
      refine ⟨M, ?_⟩
      rintro _ ⟨y, rfl⟩
      exact (le_abs_self _).trans (hM ⟨_, rfl⟩)
    have hge : T.rayleighQuotient (w : H) ≤
        ⨆ x : { x : V.val // (x : H) ≠ 0 }, T.rayleighQuotient (x : H) :=
      le_ciSup_of_le hbdd_inner ⟨w, hwH_ne⟩ le_rfl
    have habs : |T.rayleighQuotient (w : H)| ≤ M := hM ⟨_, rfl⟩
    have := neg_abs_le (T.rayleighQuotient (w : H))
    linarith
  obtain ⟨v₀, hv₀⟩ : ∃ v : H, v ≠ 0 := exists_ne 0
  haveI : Nonempty { x : H // x ≠ 0 } := ⟨⟨v₀, hv₀⟩⟩
  haveI : Nonempty { V : Submodule ℂ H // Module.finrank ℂ V = 0 + 1 } :=
    ⟨⟨Submodule.span ℂ ({v₀} : Set H), by simp [finrank_span_singleton hv₀]⟩⟩
  have hInfEq : courantFischerValue T 0 =
      ⨅ x : { x : H // x ≠ 0 }, T.rayleighQuotient (x : H) := by
    apply le_antisymm
    ·
      refine le_ciInf ?_
      rintro ⟨v, hv⟩
      have hVdim : Module.finrank ℂ (Submodule.span ℂ ({v} : Set H)) = 0 + 1 := by
        simp [finrank_span_singleton hv]
      refine ciInf_le_of_le hbddBelow_lhs
        ⟨Submodule.span ℂ ({v} : Set H), hVdim⟩ ?_
      exact le_of_eq (rayleighQuotient_iSup_on_span_singleton T v hv)
    ·
      refine le_ciInf ?_
      rintro ⟨V, hVdim⟩
      haveI : Nontrivial (↥V) :=
        Module.nontrivial_of_finrank_pos (by rw [hVdim]; omega)
      obtain ⟨v, hv⟩ : ∃ v : (↥V), v ≠ 0 := exists_ne 0
      have hvH_ne : (v : H) ≠ 0 := fun h => hv (Subtype.ext h)
      have hbdd_inner :
          BddAbove (Set.range fun y : { x : (↥V) // (x : H) ≠ 0 } =>
            T.rayleighQuotient (y.1 : H)) := by
        obtain ⟨M, hM⟩ := T.bddAbove_rayleighQuotient
        refine ⟨M, ?_⟩
        rintro _ ⟨y, rfl⟩
        exact (le_abs_self _).trans (hM ⟨_, rfl⟩)
      calc (⨅ x : { x : H // x ≠ 0 }, T.rayleighQuotient (x : H))
          ≤ T.rayleighQuotient (v : H) := ciInf_le hbddBelow_rhs ⟨(v : H), hvH_ne⟩
        _ ≤ _ := le_ciSup_of_le hbdd_inner ⟨v, hvH_ne⟩ le_rfl
  rw [hInfEq]
  exact hMathlib

theorem selfAdjoint_invariant_orthogonalComplement_of_eigenvector
    (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T)
    {v₀ : H} {μ : ℂ} (hev : T v₀ = μ • v₀) {x : H}
    (hx : x ∈ (Submodule.span ℂ ({v₀} : Set H))ᗮ) :
    T x ∈ (Submodule.span ℂ ({v₀} : Set H))ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hx
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  rw [show (inner ℂ v₀ (T x) : ℂ) = inner ℂ (T v₀) x from by
        rw [← T.adjoint_inner_right, hsa.adjoint_eq],
      hev, inner_smul_left, hx, mul_zero]

theorem finrank_orthogonal_span_singleton
    {v₀ : H} (hv₀ : v₀ ≠ 0) :
    Module.finrank ℂ ((Submodule.span ℂ ({v₀} : Set H))ᗮ) =
      Module.finrank ℂ H - 1 := by
  have hsum :
      Module.finrank ℂ (Submodule.span ℂ ({v₀} : Set H)) +
        Module.finrank ℂ (Submodule.span ℂ ({v₀} : Set H))ᗮ =
      Module.finrank ℂ H :=
    (Submodule.span ℂ ({v₀} : Set H)).finrank_add_finrank_orthogonal
  have hspan : Module.finrank ℂ (Submodule.span ℂ ({v₀} : Set H)) = 1 := by
    simp [finrank_span_singleton hv₀]
  omega

theorem isSymmetric_restrict_orthogonalComplement_of_eigenvector
    (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T)
    {v₀ : H} {μ : ℂ} (hev : T v₀ = μ • v₀) :
    LinearMap.IsSymmetric
      ((T : H →ₗ[ℂ] H).restrict
        (p := (Submodule.span ℂ ({v₀} : Set H))ᗮ)
        (fun _ hx =>
          selfAdjoint_invariant_orthogonalComplement_of_eigenvector
            T hsa hev hx)) :=
  hsa.isSymmetric.restrict_invariant _

theorem hasEigenvalue_of_restrict_invariant
    {T : H →ₗ[ℂ] H} {V : Submodule ℂ H}
    (hV : ∀ v ∈ V, T v ∈ V) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (T.restrict hV) μ) :
    Module.End.HasEigenvalue T μ := by
  obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff] at hw
  obtain ⟨hwmem, hwne⟩ := hw
  rw [Module.End.mem_eigenspace_iff] at hwmem
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := (w : H)) ?_
  rw [Module.End.hasEigenvector_iff]
  refine ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    have h := congrArg ((↑·) : V → H) hwmem
    simpa [LinearMap.restrict_apply, Submodule.coe_smul_of_tower] using h
  · intro h
    exact hwne (Subtype.ext h)

noncomputable def restrictedOperator
    (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T)
    {v₀ : H} {μ : ℂ} (hev : T v₀ = μ • v₀) :
    ((Submodule.span ℂ ({v₀} : Set H))ᗮ) →L[ℂ]
      ((Submodule.span ℂ ({v₀} : Set H))ᗮ) :=
  LinearMap.toContinuousLinearMap
    ((T : H →ₗ[ℂ] H).restrict
      (p := (Submodule.span ℂ ({v₀} : Set H))ᗮ)
      (fun _ hx =>
        selfAdjoint_invariant_orthogonalComplement_of_eigenvector
          T hsa hev hx))

@[simp]
theorem restrictedOperator_coe
    (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T)
    {v₀ : H} {μ : ℂ} (hev : T v₀ = μ • v₀) :
    ((restrictedOperator T hsa hev : _ →L[ℂ] _) : _ →ₗ[ℂ] _) =
      ((T : H →ₗ[ℂ] H).restrict
        (p := (Submodule.span ℂ ({v₀} : Set H))ᗮ)
        (fun _ hx =>
          selfAdjoint_invariant_orthogonalComplement_of_eigenvector
            T hsa hev hx)) := rfl

theorem exists_eigenvector_of_selfAdjoint
    (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T) (hpos : 0 < Module.finrank ℂ H) :
    ∃ (v₀ : H) (μ : ℂ), T v₀ = μ • v₀ ∧ v₀ ≠ 0 := by
  haveI : Nontrivial H := Module.finrank_pos_iff.mp hpos
  have hT : (T : H →ₗ[ℂ] H).IsSymmetric := hsa.isSymmetric
  set n := Module.finrank ℂ H
  have hn : Module.finrank ℂ H = n := rfl
  have h0 : 0 < n := hpos
  let i : Fin n := ⟨0, h0⟩
  refine ⟨hT.eigenvectorBasis hn i,
          ((hT.eigenvalues hn i : ℝ) : ℂ), ?_, ?_⟩
  ·
    exact hT.apply_eigenvectorBasis hn i
  ·
    have := (hT.eigenvectorBasis hn).orthonormal.ne_zero i
    exact this

theorem finrank_span_bottom_eigenvectors
    (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T) (k : ℕ)
    (hk : k + 1 ≤ Module.finrank ℂ H) :
    Module.finrank ℂ
      (Submodule.span ℂ
        (Set.range fun (j : Fin (k + 1)) =>
          hsa.isSymmetric.eigenvectorBasis
            (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
            ⟨Module.finrank ℂ H - 1 - j, by omega⟩))
      = k + 1 := by
  have hT : (T : H →ₗ[ℂ] H).IsSymmetric := hsa.isSymmetric
  have h_inj : Function.Injective
      (fun j : Fin (k + 1) =>
        (⟨Module.finrank ℂ H - 1 - j, by omega⟩ :
          Fin (Module.finrank ℂ H))) := by
    intro a b hab
    simp only [Fin.mk.injEq] at hab
    apply Fin.ext
    omega
  have h_lin : LinearIndependent ℂ (fun (j : Fin (k + 1)) =>
      hT.eigenvectorBasis
        (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
        ⟨Module.finrank ℂ H - 1 - j, by omega⟩) :=
    ((hT.eigenvectorBasis
        (rfl : Module.finrank ℂ H = Module.finrank ℂ H)).orthonormal.comp
        _ h_inj).linearIndependent
  rw [finrank_span_eq_card h_lin, Fintype.card_fin]

theorem eigenvalues_in_bottom_range_le_top
    (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T) (k : ℕ)
    (hk : k + 1 ≤ Module.finrank ℂ H)
    (j : Fin (k + 1)) :
    hsa.isSymmetric.eigenvalues
        (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
        ⟨Module.finrank ℂ H - 1 - j, by omega⟩
      ≤ hsa.isSymmetric.eigenvalues
        (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
        ⟨Module.finrank ℂ H - 1 - k, by omega⟩ := by
  refine hsa.isSymmetric.eigenvalues_antitone
    (rfl : Module.finrank ℂ H = Module.finrank ℂ H) ?_
  show Module.finrank ℂ H - 1 - k ≤ Module.finrank ℂ H - 1 - (j : ℕ)
  have hj : (j : ℕ) ≤ k := Nat.lt_succ_iff.mp j.isLt
  omega

theorem bottom_eigenspace_is_T_invariant
    (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T) (k : ℕ)
    (hk : k + 1 ≤ Module.finrank ℂ H)
    {x : H}
    (hx : x ∈ Submodule.span ℂ
      (Set.range fun (j : Fin (k + 1)) =>
        hsa.isSymmetric.eigenvectorBasis
          (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
          ⟨Module.finrank ℂ H - 1 - j, by omega⟩)) :
    T x ∈ Submodule.span ℂ
      (Set.range fun (j : Fin (k + 1)) =>
        hsa.isSymmetric.eigenvectorBasis
          (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
          ⟨Module.finrank ℂ H - 1 - j, by omega⟩) := by
  have hT := hsa.isSymmetric
  set V := Submodule.span ℂ
    (Set.range fun (j : Fin (k + 1)) =>
      hT.eigenvectorBasis (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
        ⟨Module.finrank ℂ H - 1 - j, by omega⟩) with hV_def
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  ·
    rintro _ ⟨j, rfl⟩
    have h_eigen := hT.apply_eigenvectorBasis
      (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
      ⟨Module.finrank ℂ H - 1 - j, by omega⟩
    rw [show T (hT.eigenvectorBasis _ _) =
        ((hT.eigenvalues _ _ : ℝ) : ℂ) • hT.eigenvectorBasis _ _ from h_eigen]
    refine Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨j, rfl⟩
  ·
    rw [map_zero]
    exact Submodule.zero_mem _
  ·
    intro a b _ _ ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  ·
    intro c a _ ha
    rw [map_smul]
    exact Submodule.smul_mem _ _ ha

theorem rayleighQuotient_eigenvectorBasis
    (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T)
    (hn : Module.finrank ℂ H = Module.finrank ℂ H)
    (i : Fin (Module.finrank ℂ H)) :
    T.rayleighQuotient (hsa.isSymmetric.eigenvectorBasis hn i)
      = hsa.isSymmetric.eigenvalues hn i := by
  have hT := hsa.isSymmetric
  have h_norm : ‖hT.eigenvectorBasis hn i‖ = 1 :=
    (hT.eigenvectorBasis hn).orthonormal.1 i
  have h_eigen : T (hT.eigenvectorBasis hn i) =
      ((hT.eigenvalues hn i : ℝ) : ℂ) • hT.eigenvectorBasis hn i :=
    hT.apply_eigenvectorBasis hn i
  show T.reApplyInnerSelf (hT.eigenvectorBasis hn i) /
       ‖(hT.eigenvectorBasis hn i : H)‖ ^ 2 = hT.eigenvalues hn i
  rw [h_norm, one_pow, div_one]
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, h_eigen, inner_smul_left]
  simp [inner_self_eq_norm_sq_to_K, h_norm]

theorem rayleighQuotient_at_generator_le_top
    (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T) (k : ℕ)
    (hk : k + 1 ≤ Module.finrank ℂ H)
    (j : Fin (k + 1)) :
    T.rayleighQuotient
        (hsa.isSymmetric.eigenvectorBasis
          (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
          ⟨Module.finrank ℂ H - 1 - j, by omega⟩)
      ≤ hsa.isSymmetric.eigenvalues
          (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
          ⟨Module.finrank ℂ H - 1 - k, by omega⟩ := by
  rw [rayleighQuotient_eigenvectorBasis T hsa _ _]
  exact eigenvalues_in_bottom_range_le_top T hsa k hk j

theorem T_sum_eigenvectorBasis_smul
    (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T)
    {ι : Type*} (s : Finset ι)
    (idx : ι → Fin (Module.finrank ℂ H))
    (c : ι → ℂ) :
    T (∑ i ∈ s, c i • hsa.isSymmetric.eigenvectorBasis
        (rfl : Module.finrank ℂ H = Module.finrank ℂ H) (idx i))
      = ∑ i ∈ s,
          c i •
            ((hsa.isSymmetric.eigenvalues
                (rfl : Module.finrank ℂ H = Module.finrank ℂ H) (idx i) : ℝ) : ℂ) •
              hsa.isSymmetric.eigenvectorBasis
                (rfl : Module.finrank ℂ H = Module.finrank ℂ H) (idx i) := by
  have hT := hsa.isSymmetric
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, map_smul, ih]
    congr 2
    exact hT.apply_eigenvectorBasis _ (idx a)

theorem inner_sum_eigenvectorBasis_self
    (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T)
    {ι : Type*} (s : Finset ι)
    (idx : ι → Fin (Module.finrank ℂ H))
    (h_inj : Function.Injective idx)
    (c : ι → ℂ) :
    (inner ℂ
      (∑ i ∈ s, c i • hsa.isSymmetric.eigenvectorBasis
        (rfl : Module.finrank ℂ H = Module.finrank ℂ H) (idx i))
      (∑ i ∈ s, c i • hsa.isSymmetric.eigenvectorBasis
        (rfl : Module.finrank ℂ H = Module.finrank ℂ H) (idx i)))
      = ∑ i ∈ s, (starRingEnd ℂ) (c i) * c i := by
  have hT := hsa.isSymmetric
  have h_orth : Orthonormal ℂ (fun i : ι =>
      hT.eigenvectorBasis (rfl : Module.finrank ℂ H = Module.finrank ℂ H) (idx i)) :=
    (hT.eigenvectorBasis _).orthonormal.comp _ h_inj
  exact h_orth.inner_sum c c s

theorem inner_T_sum_eigenvectorBasis_self
    (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T)
    {ι : Type*} (s : Finset ι)
    (idx : ι → Fin (Module.finrank ℂ H))
    (h_inj : Function.Injective idx)
    (c : ι → ℂ) :
    (inner ℂ
      (T (∑ i ∈ s, c i • hsa.isSymmetric.eigenvectorBasis
        (rfl : Module.finrank ℂ H = Module.finrank ℂ H) (idx i)))
      (∑ i ∈ s, c i • hsa.isSymmetric.eigenvectorBasis
        (rfl : Module.finrank ℂ H = Module.finrank ℂ H) (idx i)))
      = ∑ i ∈ s,
          (starRingEnd ℂ)
            (c i * ((hsa.isSymmetric.eigenvalues
                (rfl : Module.finrank ℂ H = Module.finrank ℂ H) (idx i) : ℝ) : ℂ))
          * c i := by
  have hT := hsa.isSymmetric
  rw [T_sum_eigenvectorBasis_smul T hsa s idx c]
  simp_rw [smul_smul]
  have h_orth : Orthonormal ℂ (fun i : ι =>
      hT.eigenvectorBasis (rfl : Module.finrank ℂ H = Module.finrank ℂ H) (idx i)) :=
    (hT.eigenvectorBasis _).orthonormal.comp _ h_inj
  exact h_orth.inner_sum _ _ s

theorem norm_sq_sum_eigenvectorBasis
    (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T)
    {ι : Type*} (s : Finset ι)
    (idx : ι → Fin (Module.finrank ℂ H))
    (h_inj : Function.Injective idx)
    (c : ι → ℂ) :
    ‖∑ i ∈ s, c i • hsa.isSymmetric.eigenvectorBasis
        (rfl : Module.finrank ℂ H = Module.finrank ℂ H) (idx i)‖ ^ 2
      = ∑ i ∈ s, ‖c i‖ ^ 2 := by
  have hT := hsa.isSymmetric
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ H _ _ _ _,
      inner_sum_eigenvectorBasis_self T hsa s idx h_inj c]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [RCLike.conj_mul, ← Complex.ofReal_pow]

theorem re_inner_T_sum_eigenvectorBasis_self
    (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T)
    {ι : Type*} (s : Finset ι)
    (idx : ι → Fin (Module.finrank ℂ H))
    (h_inj : Function.Injective idx)
    (c : ι → ℂ) :
    RCLike.re (inner ℂ
      (T (∑ i ∈ s, c i • hsa.isSymmetric.eigenvectorBasis
        (rfl : Module.finrank ℂ H = Module.finrank ℂ H) (idx i)))
      (∑ i ∈ s, c i • hsa.isSymmetric.eigenvectorBasis
        (rfl : Module.finrank ℂ H = Module.finrank ℂ H) (idx i)))
      = ∑ i ∈ s,
          hsa.isSymmetric.eigenvalues
            (rfl : Module.finrank ℂ H = Module.finrank ℂ H) (idx i)
          * ‖c i‖ ^ 2 := by
  rw [inner_T_sum_eigenvectorBasis_self T hsa s idx h_inj c, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [map_mul, Complex.conj_ofReal, Complex.sq_norm, Complex.normSq_apply,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

private lemma weighted_average_le_max
    {ι : Type*} (s : Finset ι) (a w : ι → ℝ) (M : ℝ)
    (h_a : ∀ i ∈ s, a i ≤ M) (h_w : ∀ i ∈ s, 0 ≤ w i)
    (h_pos : 0 < ∑ i ∈ s, w i) :
    (∑ i ∈ s, a i * w i) / (∑ i ∈ s, w i) ≤ M := by
  rw [div_le_iff₀ h_pos]
  calc (∑ i ∈ s, a i * w i)
      ≤ ∑ i ∈ s, M * w i := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_right (h_a i hi) (h_w i hi)
    _ = M * ∑ i ∈ s, w i := by rw [← Finset.mul_sum]

private lemma weighted_average_ge_min
    {ι : Type*} (s : Finset ι) (a w : ι → ℝ) (m : ℝ)
    (h_a : ∀ i ∈ s, m ≤ a i) (h_w : ∀ i ∈ s, 0 ≤ w i)
    (h_pos : 0 < ∑ i ∈ s, w i) :
    m ≤ (∑ i ∈ s, a i * w i) / (∑ i ∈ s, w i) := by
  rw [le_div_iff₀ h_pos]
  calc m * ∑ i ∈ s, w i
      = ∑ i ∈ s, m * w i := by rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ s, a i * w i := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_right (h_a i hi) (h_w i hi)

theorem rayleighQuotient_bottom_witness_le_top
    (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T) (k : ℕ)
    (hk : k + 1 ≤ Module.finrank ℂ H)
    (c : Fin (k + 1) → ℂ)
    (hx_ne : (∑ j : Fin (k + 1), c j • hsa.isSymmetric.eigenvectorBasis
        (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
        ⟨Module.finrank ℂ H - 1 - j, by omega⟩) ≠ 0) :
    T.rayleighQuotient
        (∑ j : Fin (k + 1), c j • hsa.isSymmetric.eigenvectorBasis
          (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
          ⟨Module.finrank ℂ H - 1 - j, by omega⟩)
      ≤ hsa.isSymmetric.eigenvalues
          (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
          ⟨Module.finrank ℂ H - 1 - k, by omega⟩ := by
  set idx : Fin (k + 1) → Fin (Module.finrank ℂ H) :=
    fun j => ⟨Module.finrank ℂ H - 1 - j, by omega⟩ with h_idx_def
  have h_inj : Function.Injective idx := by
    intro a b hab
    simp only [h_idx_def, Fin.mk.injEq] at hab
    apply Fin.ext
    omega
  set x : H := ∑ j : Fin (k + 1), c j • hsa.isSymmetric.eigenvectorBasis
      (rfl : Module.finrank ℂ H = Module.finrank ℂ H) (idx j) with h_x_def
  have h_norm_sq : ‖x‖ ^ 2 = ∑ j : Fin (k + 1), ‖c j‖ ^ 2 :=
    norm_sq_sum_eigenvectorBasis T hsa Finset.univ idx h_inj c
  have h_num : RCLike.re (inner ℂ (T x) x) =
      ∑ j : Fin (k + 1),
        hsa.isSymmetric.eigenvalues
          (rfl : Module.finrank ℂ H = Module.finrank ℂ H) (idx j)
        * ‖c j‖ ^ 2 :=
    re_inner_T_sum_eigenvectorBasis_self T hsa Finset.univ idx h_inj c
  have h_pos : 0 < ∑ j : Fin (k + 1), ‖c j‖ ^ 2 := by
    rw [← h_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hx_ne) 2
  have h_bound : ∀ j ∈ (Finset.univ : Finset (Fin (k + 1))),
      hsa.isSymmetric.eigenvalues
        (rfl : Module.finrank ℂ H = Module.finrank ℂ H) (idx j)
        ≤ hsa.isSymmetric.eigenvalues
            (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
            ⟨Module.finrank ℂ H - 1 - k, by omega⟩ := by
    intro j _
    exact eigenvalues_in_bottom_range_le_top T hsa k hk j
  have h_nn : ∀ j ∈ (Finset.univ : Finset (Fin (k + 1))), (0 : ℝ) ≤ ‖c j‖ ^ 2 := by
    intro _ _; exact sq_nonneg _
  show T.reApplyInnerSelf x / ‖(x : H)‖ ^ 2 ≤ _
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, h_num, h_norm_sq]
  exact weighted_average_le_max Finset.univ _ _ _ h_bound h_nn h_pos

theorem rayleighQuotient_le_top_on_bottom_eigenspan
    (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T) (k : ℕ)
    (hk : k + 1 ≤ Module.finrank ℂ H)
    {x : H}
    (hx_mem : x ∈ Submodule.span ℂ
      (Set.range fun (j : Fin (k + 1)) =>
        hsa.isSymmetric.eigenvectorBasis
          (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
          ⟨Module.finrank ℂ H - 1 - j, by omega⟩))
    (hx_ne : x ≠ 0) :
    T.rayleighQuotient x
      ≤ hsa.isSymmetric.eigenvalues
          (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
          ⟨Module.finrank ℂ H - 1 - k, by omega⟩ := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hx_mem
  rw [← hc]
  have hx_sum_ne :
      (∑ j : Fin (k + 1), c j • hsa.isSymmetric.eigenvectorBasis
        (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
        ⟨Module.finrank ℂ H - 1 - j, by omega⟩) ≠ 0 := by
    rw [hc]; exact hx_ne
  exact rayleighQuotient_bottom_witness_le_top T hsa k hk c hx_sum_ne

theorem courantFischerValue_le_top
    (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T) (k : ℕ)
    (hk : k + 1 < Module.finrank ℂ H) :
    courantFischerValue T (k + 1)
      ≤ hsa.isSymmetric.eigenvalues
          (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
          ⟨Module.finrank ℂ H - 1 - (k + 1), by omega⟩ := by
  set V₀ : Submodule ℂ H := Submodule.span ℂ
    (Set.range fun (j : Fin ((k + 1) + 1)) =>
      hsa.isSymmetric.eigenvectorBasis
        (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
        ⟨Module.finrank ℂ H - 1 - j, by omega⟩) with hV₀_def
  have hV₀_dim : Module.finrank ℂ V₀ = (k + 1) + 1 :=
    finrank_span_bottom_eigenvectors T hsa (k + 1) (by omega)
  have hbddBelow :
      BddBelow (Set.range fun V : { V : Submodule ℂ H //
          Module.finrank ℂ V = (k + 1) + 1 } =>
        ⨆ x : { x : V.val // (x : H) ≠ 0 }, T.rayleighQuotient (x : H)) := by
    obtain ⟨M, hM⟩ := T.bddAbove_rayleighQuotient
    refine ⟨-M, ?_⟩
    rintro _ ⟨V, rfl⟩
    haveI : Nontrivial V.val :=
      Module.nontrivial_of_finrank_pos (by rw [V.2]; omega)
    obtain ⟨w, hw⟩ : ∃ w : V.val, w ≠ 0 := exists_ne 0
    have hwH_ne : (w : H) ≠ 0 := fun h => hw (Subtype.ext h)
    have hbdd_inner :
        BddAbove (Set.range fun y : { x : V.val // (x : H) ≠ 0 } =>
          T.rayleighQuotient (y.1 : H)) := by
      refine ⟨M, ?_⟩
      rintro _ ⟨y, rfl⟩
      exact (le_abs_self _).trans (hM ⟨_, rfl⟩)
    have hge : T.rayleighQuotient (w : H) ≤
        ⨆ x : { x : V.val // (x : H) ≠ 0 }, T.rayleighQuotient (x : H) :=
      le_ciSup_of_le hbdd_inner ⟨w, hwH_ne⟩ le_rfl
    have habs : |T.rayleighQuotient (w : H)| ≤ M := hM ⟨_, rfl⟩
    have := neg_abs_le (T.rayleighQuotient (w : H))
    linarith
  refine (ciInf_le hbddBelow ⟨V₀, hV₀_dim⟩).trans ?_
  haveI : Nontrivial V₀ :=
    Module.nontrivial_of_finrank_pos (by rw [hV₀_dim]; omega)
  haveI : Nonempty { x : V₀ // (x : H) ≠ 0 } := by
    obtain ⟨w, hw⟩ : ∃ w : V₀, w ≠ 0 := exists_ne 0
    exact ⟨⟨w, fun h => hw (Subtype.ext h)⟩⟩
  refine ciSup_le ?_
  rintro ⟨⟨x, hx_mem⟩, hx_ne⟩
  have hx_ne_H : x ≠ 0 := by simpa using hx_ne
  exact rayleighQuotient_le_top_on_bottom_eigenspan T hsa (k + 1) (by omega)
    hx_mem hx_ne_H

theorem finrank_span_top_eigenvectors
    (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T) (m : ℕ)
    (hm : m ≤ Module.finrank ℂ H) :
    Module.finrank ℂ
      (Submodule.span ℂ
        (Set.range fun (j : Fin m) =>
          hsa.isSymmetric.eigenvectorBasis
            (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
            ⟨j, by omega⟩))
      = m := by
  have hT : (T : H →ₗ[ℂ] H).IsSymmetric := hsa.isSymmetric
  have h_inj : Function.Injective
      (fun j : Fin m =>
        (⟨j, by omega⟩ : Fin (Module.finrank ℂ H))) := by
    intro a b hab
    simp only [Fin.mk.injEq] at hab
    exact Fin.ext hab
  have h_lin : LinearIndependent ℂ (fun (j : Fin m) =>
      hT.eigenvectorBasis
        (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
        ⟨j, by omega⟩) :=
    ((hT.eigenvectorBasis
        (rfl : Module.finrank ℂ H = Module.finrank ℂ H)).orthonormal.comp
        _ h_inj).linearIndependent
  rw [finrank_span_eq_card h_lin, Fintype.card_fin]

theorem eigenvalues_in_top_range_ge_bottom
    (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T) (m : ℕ)
    (hm : m ≤ Module.finrank ℂ H) (hm_pos : 0 < m)
    (j : Fin m) :
    hsa.isSymmetric.eigenvalues
        (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
        ⟨m - 1, by omega⟩
      ≤ hsa.isSymmetric.eigenvalues
        (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
        ⟨j, by omega⟩ := by
  refine hsa.isSymmetric.eigenvalues_antitone
    (rfl : Module.finrank ℂ H = Module.finrank ℂ H) ?_
  show (j : ℕ) ≤ m - 1
  have : (j : ℕ) < m := j.isLt
  omega

theorem rayleighQuotient_top_witness_ge_bottom
    (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T) (m : ℕ)
    (hm : m ≤ Module.finrank ℂ H) (hm_pos : 0 < m)
    (c : Fin m → ℂ)
    (hx_ne : (∑ j : Fin m, c j • hsa.isSymmetric.eigenvectorBasis
        (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
        ⟨j, by omega⟩) ≠ 0) :
    hsa.isSymmetric.eigenvalues
        (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
        ⟨m - 1, by omega⟩
      ≤ T.rayleighQuotient
        (∑ j : Fin m, c j • hsa.isSymmetric.eigenvectorBasis
          (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
          ⟨j, by omega⟩) := by
  set idx : Fin m → Fin (Module.finrank ℂ H) :=
    fun j => ⟨j, by omega⟩ with h_idx_def
  have h_inj : Function.Injective idx := by
    intro a b hab
    simp only [h_idx_def, Fin.mk.injEq] at hab
    exact Fin.ext hab
  set x : H := ∑ j : Fin m, c j • hsa.isSymmetric.eigenvectorBasis
      (rfl : Module.finrank ℂ H = Module.finrank ℂ H) (idx j) with h_x_def
  have h_norm_sq : ‖x‖ ^ 2 = ∑ j : Fin m, ‖c j‖ ^ 2 :=
    norm_sq_sum_eigenvectorBasis T hsa Finset.univ idx h_inj c
  have h_num : RCLike.re (inner ℂ (T x) x) =
      ∑ j : Fin m,
        hsa.isSymmetric.eigenvalues
          (rfl : Module.finrank ℂ H = Module.finrank ℂ H) (idx j)
        * ‖c j‖ ^ 2 :=
    re_inner_T_sum_eigenvectorBasis_self T hsa Finset.univ idx h_inj c
  have h_pos : 0 < ∑ j : Fin m, ‖c j‖ ^ 2 := by
    rw [← h_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hx_ne) 2
  have h_bound : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      hsa.isSymmetric.eigenvalues
        (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
        ⟨m - 1, by omega⟩
        ≤ hsa.isSymmetric.eigenvalues
            (rfl : Module.finrank ℂ H = Module.finrank ℂ H) (idx j) := by
    intro j _
    exact eigenvalues_in_top_range_ge_bottom T hsa m hm hm_pos j
  have h_nn : ∀ j ∈ (Finset.univ : Finset (Fin m)), (0 : ℝ) ≤ ‖c j‖ ^ 2 := by
    intro _ _; exact sq_nonneg _
  show _ ≤ T.reApplyInnerSelf x / ‖(x : H)‖ ^ 2
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, h_num, h_norm_sq]
  exact weighted_average_ge_min Finset.univ _ _ _ h_bound h_nn h_pos

theorem rayleighQuotient_ge_bottom_on_top_eigenspan
    (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T) (m : ℕ)
    (hm : m ≤ Module.finrank ℂ H) (hm_pos : 0 < m)
    {x : H}
    (hx_mem : x ∈ Submodule.span ℂ
      (Set.range fun (j : Fin m) =>
        hsa.isSymmetric.eigenvectorBasis
          (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
          ⟨j, by omega⟩))
    (hx_ne : x ≠ 0) :
    hsa.isSymmetric.eigenvalues
        (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
        ⟨m - 1, by omega⟩
      ≤ T.rayleighQuotient x := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hx_mem
  rw [← hc]
  have hx_sum_ne :
      (∑ j : Fin m, c j • hsa.isSymmetric.eigenvectorBasis
        (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
        ⟨j, by omega⟩) ≠ 0 := by
    rw [hc]; exact hx_ne
  exact rayleighQuotient_top_witness_ge_bottom T hsa m hm hm_pos c hx_sum_ne

theorem courantFischerValue_ge_top
    (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T) (k : ℕ)
    (hk : k + 1 < Module.finrank ℂ H) :
    hsa.isSymmetric.eigenvalues
        (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
        ⟨Module.finrank ℂ H - 1 - (k + 1), by omega⟩
      ≤ courantFischerValue T (k + 1) := by
  set n := Module.finrank ℂ H with hn_def
  haveI : Nonempty { V : Submodule ℂ H // Module.finrank ℂ V = k + 1 + 1 } := by
    refine ⟨⟨Submodule.span ℂ
      (Set.range fun (j : Fin (k + 1 + 1)) =>
        hsa.isSymmetric.eigenvectorBasis
          (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
          ⟨n - 1 - j, by omega⟩), ?_⟩⟩
    exact finrank_span_bottom_eigenvectors T hsa (k + 1) (by omega)
  refine le_ciInf ?_
  rintro ⟨V, hV_dim⟩
  set U : Submodule ℂ H := Submodule.span ℂ
    (Set.range fun (j : Fin (n - k - 1)) =>
      hsa.isSymmetric.eigenvectorBasis
        (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
        ⟨j, by omega⟩) with hU_def
  have hU_dim : Module.finrank ℂ U = n - k - 1 :=
    finrank_span_top_eigenvectors T hsa (n - k - 1) (by omega)
  have h_sum_eq : Module.finrank ℂ ((V ⊔ U : Submodule ℂ H)) +
      Module.finrank ℂ ((V ⊓ U : Submodule ℂ H))
      = Module.finrank ℂ V + Module.finrank ℂ U :=
    Submodule.finrank_sup_add_finrank_inf_eq V U
  have h_sup_le_n : Module.finrank ℂ ((V ⊔ U : Submodule ℂ H)) ≤ n :=
    Submodule.finrank_le _
  have h_inter_pos : 0 < Module.finrank ℂ ((V ⊓ U : Submodule ℂ H)) := by
    have := h_sum_eq
    rw [hV_dim, hU_dim] at this
    omega
  haveI : Nontrivial (V ⊓ U : Submodule ℂ H) :=
    Module.nontrivial_of_finrank_pos h_inter_pos
  obtain ⟨w, hw_ne⟩ : ∃ w : (V ⊓ U : Submodule ℂ H), w ≠ 0 := exists_ne 0
  have hw_H_ne : (w : H) ≠ 0 := fun h => hw_ne (Subtype.ext h)
  have hw_in_V : (w : H) ∈ V := w.property.1
  have hw_in_U : (w : H) ∈ U := w.property.2
  have h_rq_ge : hsa.isSymmetric.eigenvalues
      (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
      ⟨(n - k - 1) - 1, by omega⟩
    ≤ T.rayleighQuotient (w : H) :=
    rayleighQuotient_ge_bottom_on_top_eigenspan T hsa (n - k - 1)
      (by omega) (by omega) hw_in_U hw_H_ne
  have h_idx_eq : hsa.isSymmetric.eigenvalues
      (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
      ⟨n - 1 - (k + 1), by omega⟩
    = hsa.isSymmetric.eigenvalues
      (rfl : Module.finrank ℂ H = Module.finrank ℂ H)
      ⟨(n - k - 1) - 1, by omega⟩ := by
    congr 1; apply Fin.ext
    show n - 1 - (k + 1) = (n - k - 1) - 1
    omega
  have hbdd_sup_V :
      BddAbove (Set.range fun y : { x : V // (x : H) ≠ 0 } =>
        T.rayleighQuotient (y.1 : H)) := by
    obtain ⟨M, hM⟩ := T.bddAbove_rayleighQuotient
    refine ⟨M, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact (le_abs_self _).trans (hM ⟨_, rfl⟩)
  have h_w_le_sup : T.rayleighQuotient (w : H) ≤
      ⨆ x : { x : V // (x : H) ≠ 0 }, T.rayleighQuotient (x : H) :=
    le_ciSup_of_le hbdd_sup_V ⟨⟨(w : H), hw_in_V⟩, hw_H_ne⟩ le_rfl
  rw [h_idx_eq]
  exact h_rq_ge.trans h_w_le_sup

theorem courant_fischer_min_max_step
    (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T) (k : ℕ)
    (hk : k + 1 < Module.finrank ℂ H) :
    Module.End.HasEigenvalue (T : H →ₗ[ℂ] H)
      ((courantFischerValue T (k + 1) : ℝ) : ℂ) := by
  have hpos : 0 < Module.finrank ℂ H := lt_trans (Nat.succ_pos k) hk
  haveI : Nontrivial H := Module.finrank_pos_iff.mp hpos
  have hT : (T : H →ₗ[ℂ] H).IsSymmetric := hsa.isSymmetric
  have hn_def : Module.finrank ℂ H = Module.finrank ℂ H := rfl
  have hidx : Module.finrank ℂ H - 1 - (k + 1) < Module.finrank ℂ H := by
    have : k + 1 < Module.finrank ℂ H := hk
    omega
  let i : Fin (Module.finrank ℂ H) :=
    ⟨Module.finrank ℂ H - 1 - (k + 1), hidx⟩
  have heigen : Module.End.HasEigenvalue (T : H →ₗ[ℂ] H)
      ((hT.eigenvalues hn_def i : ℝ) : ℂ) :=
    hT.hasEigenvalue_eigenvalues hn_def i
  have hCF : courantFischerValue T (k + 1) = hT.eigenvalues hn_def i :=
    le_antisymm
      (courantFischerValue_le_top T hsa k hk)
      (courantFischerValue_ge_top T hsa k hk)
  rw [show ((courantFischerValue T (k + 1) : ℝ) : ℂ) =
         ((hT.eigenvalues hn_def i : ℝ) : ℂ) from by rw [hCF]]
  exact heigen

theorem courant_fischer_min_max
    (T : H →L[ℂ] H) (hsa : IsSelfAdjoint T)
    (k : ℕ) (hk : k < Module.finrank ℂ H) :
    Module.End.HasEigenvalue (T : H →ₗ[ℂ] H)
      ((courantFischerValue T k : ℝ) : ℂ) := by
  induction k with
  | zero => exact courant_fischer_min_max_base T hsa hk
  | succ k _ih => exact courant_fischer_min_max_step T hsa k hk

end PhysProof.Analysis.Hermitian

namespace PhysProof.Analysis.Hermitian
assert_no_sorry courant_fischer_min_max_base
assert_no_sorry courant_fischer_min_max_step
end PhysProof.Analysis.Hermitian
