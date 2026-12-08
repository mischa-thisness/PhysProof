import PhysProof.Analysis.HilbertSchmidt
import EllipticPdes.Fredholm.CompactOperator
import EllipticPdes.Spectrum.CompactSpectrum
import PhysProof.Util.AssertPureKernel

/-! Compact & Fredholm Bridge — Hilbert-Schmidt Fredholm & discrete spectrum (2609.32561). -/

noncomputable section

namespace PhysProof.Analysis.SpectralTheory

open InnerProductSpace PhysProof.Analysis

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem traceClass_isCompact (T : H →L[ℂ] H) (htc : IsTraceClass T) :
    IsCompactOperator T := by
  obtain ⟨A, B, hA, _, hcomp⟩ := htc
  have hAB : T = A.comp B := ContinuousLinearMap.ext hcomp
  rw [hAB]
  exact (hilbertSchmidt_isCompact A hA).comp_clm B

theorem hilbertSchmidt_fredholm_alternative (T : H →L[ℂ] H) (hT : IsHilbertSchmidt T) :
    FiniteDimensional ℂ (LinearMap.ker (1 - T : H →L[ℂ] H).toLinearMap) ∧
    IsClosed (Set.range (1 - T : H →L[ℂ] H)) ∧
    LinearMap.range (1 - T : H →L[ℂ] H).toLinearMap =
      (LinearMap.ker (1 - ContinuousLinearMap.adjoint T : H →L[ℂ] H).toLinearMap)ᗮ ∧
    (LinearMap.ker (1 - T : H →L[ℂ] H).toLinearMap = ⊥ ↔
      LinearMap.range (1 - T : H →L[ℂ] H).toLinearMap = ⊤) ∧
    Module.finrank ℂ
        (LinearMap.ker (1 - ContinuousLinearMap.adjoint T : H →L[ℂ] H).toLinearMap) =
      Module.finrank ℂ (LinearMap.ker (1 - T : H →L[ℂ] H).toLinearMap) :=
  (hilbertSchmidt_isCompact T hT).fredholm_alternative

theorem hilbertSchmidt_fredholm_dichotomy (T : H →L[ℂ] H) (hT : IsHilbertSchmidt T) :
    (∀ y : H, ∃! u : H, (1 - T : H →L[ℂ] H) u = y) ∨
      ∃ u : H, u ≠ 0 ∧ (1 - T : H →L[ℂ] H) u = 0 :=
  (hilbertSchmidt_isCompact T hT).fredholm_dichotomy

theorem hilbertSchmidt_discrete_spectrum (T : H →L[ℂ] H) (hT : IsHilbertSchmidt T)
    (hinf : ¬ FiniteDimensional ℂ H) :
    (0 : ℂ) ∈ spectrum ℂ T ∧
    spectrum ℂ T \ {0} = {μ : ℂ | Module.End.HasEigenvalue T.toLinearMap μ} \ {0} ∧
    (spectrum ℂ T \ {0}).Countable ∧
    ∀ δ : ℝ, 0 < δ → {μ ∈ spectrum ℂ T | δ ≤ ‖μ‖}.Finite := by
  have hK := hilbertSchmidt_isCompact T hT
  refine ⟨hK.zero_mem_spectrum hinf, hK.spectrum_diff_zero_eq, ?_, fun δ hδ => ?_⟩
  · refine hK.countable_setOf_hasEigenvalue_ne_zero.mono ?_
    rw [hK.spectrum_diff_zero_eq]
    exact fun μ ⟨hμ, h0⟩ => ⟨hμ, h0⟩
  · refine (hK.finite_setOf_hasEigenvalue_norm_ge hδ).subset fun μ ⟨hmem, hnorm⟩ => ?_
    have h0 : μ ≠ 0 := by
      rintro rfl
      simp at hnorm
      linarith
    exact ⟨(hK.hasEigenvalue_iff_mem_spectrum h0).mpr hmem, hnorm⟩

theorem traceClass_fredholm_alternative (T : H →L[ℂ] H) (htc : IsTraceClass T) :
    FiniteDimensional ℂ (LinearMap.ker (1 - T : H →L[ℂ] H).toLinearMap) ∧
    IsClosed (Set.range (1 - T : H →L[ℂ] H)) ∧
    LinearMap.range (1 - T : H →L[ℂ] H).toLinearMap =
      (LinearMap.ker (1 - ContinuousLinearMap.adjoint T : H →L[ℂ] H).toLinearMap)ᗮ ∧
    (LinearMap.ker (1 - T : H →L[ℂ] H).toLinearMap = ⊥ ↔
      LinearMap.range (1 - T : H →L[ℂ] H).toLinearMap = ⊤) ∧
    Module.finrank ℂ
        (LinearMap.ker (1 - ContinuousLinearMap.adjoint T : H →L[ℂ] H).toLinearMap) =
      Module.finrank ℂ (LinearMap.ker (1 - T : H →L[ℂ] H).toLinearMap) :=
  (traceClass_isCompact T htc).fredholm_alternative

theorem traceClass_discrete_spectrum (T : H →L[ℂ] H) (htc : IsTraceClass T)
    (hinf : ¬ FiniteDimensional ℂ H) :
    (0 : ℂ) ∈ spectrum ℂ T ∧
    spectrum ℂ T \ {0} = {μ : ℂ | Module.End.HasEigenvalue T.toLinearMap μ} \ {0} ∧
    (spectrum ℂ T \ {0}).Countable ∧
    ∀ δ : ℝ, 0 < δ → {μ ∈ spectrum ℂ T | δ ≤ ‖μ‖}.Finite := by
  have hK := traceClass_isCompact T htc
  refine ⟨hK.zero_mem_spectrum hinf, hK.spectrum_diff_zero_eq, ?_, fun δ hδ => ?_⟩
  · refine hK.countable_setOf_hasEigenvalue_ne_zero.mono ?_
    rw [hK.spectrum_diff_zero_eq]
    exact fun μ ⟨hμ, h0⟩ => ⟨hμ, h0⟩
  · refine (hK.finite_setOf_hasEigenvalue_norm_ge hδ).subset fun μ ⟨hmem, hnorm⟩ => ?_
    have h0 : μ ≠ 0 := by
      rintro rfl
      simp at hnorm
      linarith
    exact ⟨(hK.hasEigenvalue_iff_mem_spectrum h0).mpr hmem, hnorm⟩

omit [CompleteSpace H] in
theorem id_not_compact_of_infinite_dim (hinf : ¬ FiniteDimensional ℂ H) :
    ¬ IsCompactOperator (ContinuousLinearMap.id ℂ H) :=
  (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).not.mpr hinf

theorem id_not_hilbertSchmidt_of_infinite_dim (hinf : ¬ FiniteDimensional ℂ H) :
    ¬ IsHilbertSchmidt (ContinuousLinearMap.id ℂ H) :=
  fun hhs => id_not_compact_of_infinite_dim hinf (hilbertSchmidt_isCompact _ hhs)

omit [CompleteSpace H] in
theorem id_zero_not_mem_spectrum :
    (0 : ℂ) ∉ spectrum ℂ (ContinuousLinearMap.id ℂ H) := by
  rw [spectrum.zero_mem_iff]
  push Not
  exact isUnit_one

omit [CompleteSpace H] in
theorem id_ker_one_sub_not_finiteDimensional (hinf : ¬ FiniteDimensional ℂ H) :
    ¬ FiniteDimensional ℂ
      (LinearMap.ker (1 - ContinuousLinearMap.id ℂ H : H →L[ℂ] H).toLinearMap) := by
  have hker : LinearMap.ker (1 - ContinuousLinearMap.id ℂ H : H →L[ℂ] H).toLinearMap = ⊤ := by
    rw [show (ContinuousLinearMap.id ℂ H : H →L[ℂ] H) = 1 from rfl, sub_self]
    simp
  rw [hker]
  intro hfd
  exact hinf (Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := H)))

assert_pure_kernel traceClass_isCompact
assert_pure_kernel hilbertSchmidt_fredholm_alternative
assert_pure_kernel hilbertSchmidt_fredholm_dichotomy
assert_pure_kernel hilbertSchmidt_discrete_spectrum
assert_pure_kernel traceClass_fredholm_alternative
assert_pure_kernel traceClass_discrete_spectrum
assert_pure_kernel id_not_compact_of_infinite_dim
assert_pure_kernel id_not_hilbertSchmidt_of_infinite_dim
assert_pure_kernel id_zero_not_mem_spectrum
assert_pure_kernel id_ker_one_sub_not_finiteDimensional

end PhysProof.Analysis.SpectralTheory
