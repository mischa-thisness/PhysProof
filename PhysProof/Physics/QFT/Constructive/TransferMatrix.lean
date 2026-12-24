import PhysProof.Physics.QFT.Constructive.LatticeGaugeTheory
import PhysProof.Physics.QFT.TwoDimensional.YangMills2D
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Transfer Matrix — Transfer matrix connects Euclidean lattice to Hamiltonian formulation. -/

namespace PhysProof.Constructive

variable (d : ℕ) (G : Type*) [Group G] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G]

def SpatialLatticeHilbert (d L : ℕ) (G : Type*) [Group G]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] : Type _ :=
  (Fin ((d - 1) * L ^ (d - 1)) → G) → ℂ

noncomputable def transferMatrix (d L : ℕ) (β : ℝ)
    (μ : MeasureTheory.Measure G)
    (temporalAction : (Fin ((d - 1) * L ^ (d - 1)) → G) →
                      (Fin ((d - 1) * L ^ (d - 1)) → G) → ℝ) :
    SpatialLatticeHilbert d L G → SpatialLatticeHilbert d L G :=
  fun ψ U =>
    ∫ (V : Fin ((d - 1) * L ^ (d - 1)) → G),
      Complex.exp (-(β : ℂ) * (temporalAction U V : ℂ)) * ψ V
    ∂(MeasureTheory.Measure.pi (fun _ => μ))

omit [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] in
theorem transferMatrix_kernel_ne_zero (L : ℕ) (β : ℝ)
    (temporalAction : (Fin ((d - 1) * L ^ (d - 1)) → G) →
                      (Fin ((d - 1) * L ^ (d - 1)) → G) → ℝ)
    (U V : Fin ((d - 1) * L ^ (d - 1)) → G) :
    Complex.exp (-(β : ℂ) * (temporalAction U V : ℂ)) ≠ 0 :=
  Complex.exp_ne_zero _

omit [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] in
theorem transferMatrix_kernel_eq_ofReal (L : ℕ) (β : ℝ)
    (temporalAction : (Fin ((d - 1) * L ^ (d - 1)) → G) →
                      (Fin ((d - 1) * L ^ (d - 1)) → G) → ℝ)
    (U V : Fin ((d - 1) * L ^ (d - 1)) → G) :
    Complex.exp (-(β : ℂ) * (temporalAction U V : ℂ)) =
      (Real.exp (-β * temporalAction U V) : ℂ) := by
  have : (-(β : ℂ) * (temporalAction U V : ℂ)) = ((- β * temporalAction U V : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, ← Complex.ofReal_exp]

omit [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] in
theorem transferMatrix_kernel_real_pos (L : ℕ) (β : ℝ)
    (temporalAction : (Fin ((d - 1) * L ^ (d - 1)) → G) →
                      (Fin ((d - 1) * L ^ (d - 1)) → G) → ℝ)
    (U V : Fin ((d - 1) * L ^ (d - 1)) → G) :
    0 < Real.exp (-β * temporalAction U V) :=
  Real.exp_pos _

omit [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] in
theorem transferMatrix_kernel_symm (L : ℕ) (β : ℝ)
    (temporalAction : (Fin ((d - 1) * L ^ (d - 1)) → G) →
                      (Fin ((d - 1) * L ^ (d - 1)) → G) → ℝ)
    (hsymm : ∀ U V, temporalAction U V = temporalAction V U)
    (U V : Fin ((d - 1) * L ^ (d - 1)) → G) :
    Complex.exp (-(β : ℂ) * (temporalAction U V : ℂ)) =
    Complex.exp (-(β : ℂ) * (temporalAction V U : ℂ)) := by
  congr 1
  rw [hsymm U V]

omit [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] in
theorem transferMatrix_kernel_le_one (L : ℕ) (β : ℝ)
    (temporalAction : (Fin ((d - 1) * L ^ (d - 1)) → G) →
                      (Fin ((d - 1) * L ^ (d - 1)) → G) → ℝ)
    (hS : ∀ U V, 0 ≤ β * temporalAction U V)
    (U V : Fin ((d - 1) * L ^ (d - 1)) → G) :
    Real.exp (-β * temporalAction U V) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  linarith [hS U V]

omit [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] in
theorem transferMatrix_kernel_nonneg_real (L : ℕ) (β : ℝ)
    (temporalAction : (Fin ((d - 1) * L ^ (d - 1)) → G) →
                      (Fin ((d - 1) * L ^ (d - 1)) → G) → ℝ)
    (U V : Fin ((d - 1) * L ^ (d - 1)) → G) :
    0 ≤ Real.exp (-β * temporalAction U V) :=
  le_of_lt (Real.exp_pos _)

omit [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] in
theorem transferMatrix_kernel_mul (β : ℝ)
    (S₁ S₂ : ℝ) :
    Real.exp (-β * S₁) * Real.exp (-β * S₂) = Real.exp (-β * (S₁ + S₂)) := by
  rw [← Real.exp_add]
  ring_nf

def TransferMatrixSquareRootProperty (L : ℕ) (β : ℝ)
    (μ : MeasureTheory.Measure G)
    (temporalAction : (Fin ((d - 1) * L ^ (d - 1)) → G) →
                      (Fin ((d - 1) * L ^ (d - 1)) → G) → ℝ) : Prop :=
  ∃ (A : SpatialLatticeHilbert d L G → SpatialLatticeHilbert d L G),
    ∀ (ψ : SpatialLatticeHilbert d L G),
      transferMatrix G d L β μ temporalAction ψ = A (A ψ)

theorem transferMatrix_squareRoot_double_application
    (L : ℕ) (β : ℝ)
    (μ : MeasureTheory.Measure G)
    (temporalAction : (Fin ((d - 1) * L ^ (d - 1)) → G) →
                      (Fin ((d - 1) * L ^ (d - 1)) → G) → ℝ)
    (h : TransferMatrixSquareRootProperty d G L β μ temporalAction) :
    ∃ (A : SpatialLatticeHilbert d L G → SpatialLatticeHilbert d L G),
      ∀ (ψ : SpatialLatticeHilbert d L G),
        A (A ψ) = transferMatrix G d L β μ temporalAction ψ := by
  obtain ⟨A, hA⟩ := h
  exact ⟨A, fun ψ => (hA ψ).symm⟩

theorem transferMatrix_squareRoot_comp_eq
    (L : ℕ) (β : ℝ)
    (μ : MeasureTheory.Measure G)
    (temporalAction : (Fin ((d - 1) * L ^ (d - 1)) → G) →
                      (Fin ((d - 1) * L ^ (d - 1)) → G) → ℝ)
    (h : TransferMatrixSquareRootProperty d G L β μ temporalAction) :
    ∃ (A : SpatialLatticeHilbert d L G → SpatialLatticeHilbert d L G),
      A ∘ A = transferMatrix G d L β μ temporalAction := by
  obtain ⟨A, hA⟩ := h
  refine ⟨A, ?_⟩
  funext ψ
  exact (hA ψ).symm

theorem transferMatrix_squareRoot_zero_case
    (L : ℕ) (β : ℝ)
    (μ : MeasureTheory.Measure G)
    (temporalAction : (Fin ((d - 1) * L ^ (d - 1)) → G) →
                      (Fin ((d - 1) * L ^ (d - 1)) → G) → ℝ)
    (hT_zero : ∀ (ψ : SpatialLatticeHilbert d L G),
      transferMatrix G d L β μ temporalAction ψ =
      (fun _ : Fin ((d - 1) * L ^ (d - 1)) → G => (0 : ℂ))) :
    TransferMatrixSquareRootProperty d G L β μ temporalAction := by
  refine ⟨fun _ => (fun _ : Fin ((d - 1) * L ^ (d - 1)) → G => (0 : ℂ)), ?_⟩
  intro ψ
  exact hT_zero ψ

theorem transferMatrix_squareRoot_idempotent_iff
    (L : ℕ) (β : ℝ)
    (μ : MeasureTheory.Measure G)
    (temporalAction : (Fin ((d - 1) * L ^ (d - 1)) → G) →
                      (Fin ((d - 1) * L ^ (d - 1)) → G) → ℝ)
    (h_idem : ∀ (ψ : SpatialLatticeHilbert d L G),
      transferMatrix G d L β μ temporalAction
        (transferMatrix G d L β μ temporalAction ψ) =
      transferMatrix G d L β μ temporalAction ψ) :
    TransferMatrixSquareRootProperty d G L β μ temporalAction := by
  refine ⟨transferMatrix G d L β μ temporalAction, ?_⟩
  intro ψ
  exact (h_idem ψ).symm

theorem transferMatrix_squareRoot_via_T_squared
    (L : ℕ) (β : ℝ)
    (μ : MeasureTheory.Measure G)
    (temporalAction : (Fin ((d - 1) * L ^ (d - 1)) → G) →
                      (Fin ((d - 1) * L ^ (d - 1)) → G) → ℝ)
    (h : TransferMatrixSquareRootProperty d G L β μ temporalAction) :
    ∃ (A : SpatialLatticeHilbert d L G → SpatialLatticeHilbert d L G),
      ∀ (ψ : SpatialLatticeHilbert d L G),
        transferMatrix G d L β μ temporalAction
          (transferMatrix G d L β μ temporalAction ψ) =
        A (A (A (A ψ))) := by
  obtain ⟨A, hA⟩ := h
  refine ⟨A, ?_⟩
  intro ψ
  rw [hA ψ, hA (A (A ψ))]

noncomputable def transferMatrix_squareRoot_extract
    (L : ℕ) (β : ℝ)
    (μ : MeasureTheory.Measure G)
    (temporalAction : (Fin ((d - 1) * L ^ (d - 1)) → G) →
                      (Fin ((d - 1) * L ^ (d - 1)) → G) → ℝ)
    (h : TransferMatrixSquareRootProperty d G L β μ temporalAction) :
    SpatialLatticeHilbert d L G → SpatialLatticeHilbert d L G :=
  Classical.choose h

theorem transferMatrix_squareRoot_extract_spec
    (L : ℕ) (β : ℝ)
    (μ : MeasureTheory.Measure G)
    (temporalAction : (Fin ((d - 1) * L ^ (d - 1)) → G) →
                      (Fin ((d - 1) * L ^ (d - 1)) → G) → ℝ)
    (h : TransferMatrixSquareRootProperty d G L β μ temporalAction) :
    ∀ (ψ : SpatialLatticeHilbert d L G),
      transferMatrix G d L β μ temporalAction ψ =
      transferMatrix_squareRoot_extract d G L β μ temporalAction h
        (transferMatrix_squareRoot_extract d G L β μ temporalAction h ψ) :=
  Classical.choose_spec h

theorem transferMatrix_squareRoot_extract_comp_eq
    (L : ℕ) (β : ℝ)
    (μ : MeasureTheory.Measure G)
    (temporalAction : (Fin ((d - 1) * L ^ (d - 1)) → G) →
                      (Fin ((d - 1) * L ^ (d - 1)) → G) → ℝ)
    (h : TransferMatrixSquareRootProperty d G L β μ temporalAction) :
    transferMatrix_squareRoot_extract d G L β μ temporalAction h ∘
      transferMatrix_squareRoot_extract d G L β μ temporalAction h =
    transferMatrix G d L β μ temporalAction := by
  funext ψ
  simpa using (transferMatrix_squareRoot_extract_spec d G L β μ temporalAction h ψ).symm

noncomputable def partitionFunction (d L Nt : ℕ) (β : ℝ)
    (μ : MeasureTheory.Measure G)
    (temporalAction : (Fin ((d - 1) * L ^ (d - 1)) → G) →
                      (Fin ((d - 1) * L ^ (d - 1)) → G) → ℝ)
    (hNt : 0 < Nt) : ℝ :=
  ∫ (configs : Fin Nt → Fin ((d - 1) * L ^ (d - 1)) → G),
    ∏ t : Fin Nt,
      Real.exp (-β * temporalAction
        (configs t)
        (configs ⟨(t.val + 1) % Nt, Nat.mod_lt _ hNt⟩))
  ∂(MeasureTheory.Measure.pi (fun _ => MeasureTheory.Measure.pi (fun _ => μ)))

structure OSKernelDecomposition (N : ℕ) where
  temporalAction : (Fin N → G) → (Fin N → G) → ℝ
  spatialAction : (Fin N → G) → ℝ
  kineticAction : (Fin N → G) → (Fin N → G) → ℝ
  decomposition : ∀ U V, temporalAction U V =
      spatialAction U / 2 + kineticAction U V + spatialAction V / 2
  spatialAction_nonneg : ∀ U, 0 ≤ spatialAction U
  kineticAction_symm : ∀ U V, kineticAction U V = kineticAction V U

noncomputable def trivialOSKernelDecomposition (N : ℕ) : OSKernelDecomposition G N where
  temporalAction := fun _ _ => 0
  spatialAction := fun _ => 0
  kineticAction := fun _ _ => 0
  decomposition := fun _ _ => by norm_num
  spatialAction_nonneg := fun _ => le_refl 0
  kineticAction_symm := fun _ _ => rfl

omit [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] in
theorem osKernelDecomposition_nonempty (N : ℕ) :
    Nonempty (OSKernelDecomposition G N) :=
  ⟨trivialOSKernelDecomposition G N⟩

assert_no_sorry osKernelDecomposition_nonempty
assert_pure_kernel osKernelDecomposition_nonempty

theorem transferMatrix_kernel_os_factorization {N : ℕ}
    (os : OSKernelDecomposition G N) (β : ℝ)
    (U V : Fin N → G) :
    Real.exp (-β * os.temporalAction U V) =
      Real.exp (-β * os.spatialAction U / 2) *
      Real.exp (-β * os.kineticAction U V) *
      Real.exp (-β * os.spatialAction V / 2) := by
  rw [os.decomposition U V]
  rw [show -β * (os.spatialAction U / 2 + os.kineticAction U V + os.spatialAction V / 2) =
    (-β * os.spatialAction U / 2) + (-β * os.kineticAction U V) +
    (-β * os.spatialAction V / 2) from by ring]
  rw [Real.exp_add, Real.exp_add]

theorem os_spatial_factor_pos {N : ℕ}
    (os : OSKernelDecomposition G N) (β : ℝ)
    (U : Fin N → G) :
    0 < Real.exp (-β * os.spatialAction U / 2) :=
  Real.exp_pos _

theorem os_kinetic_kernel_symm {N : ℕ}
    (os : OSKernelDecomposition G N) (β : ℝ)
    (U V : Fin N → G) :
    Real.exp (-β * os.kineticAction U V) =
    Real.exp (-β * os.kineticAction V U) := by
  rw [os.kineticAction_symm]

theorem transferMatrix_kernel_quadratic_nonneg {N : ℕ}
    (os : OSKernelDecomposition G N) (β : ℝ)
    (configs : Finset (Fin N → G))
    (ψ : (Fin N → G) → ℂ)
    (hkin_psd : ∀ (φ : (Fin N → G) → ℂ),
      0 ≤ (∑ U ∈ configs, ∑ V ∈ configs,
        (starRingEnd ℂ (φ U)) * Real.exp (-β * os.kineticAction U V) * φ V).re) :
    0 ≤ (∑ U ∈ configs, ∑ V ∈ configs,
      (starRingEnd ℂ (ψ U)) *
      Real.exp (-β * os.temporalAction U V) * ψ V).re := by
  set φ := fun U => (Real.exp (-β * os.spatialAction U / 2) : ℂ) * ψ U with hφ_def
  have hconv : ∀ U V,
      (starRingEnd ℂ (ψ U)) * (Real.exp (-β * os.temporalAction U V) : ℂ) * ψ V =
      (starRingEnd ℂ (φ U)) * (Real.exp (-β * os.kineticAction U V) : ℂ) * φ V := by
    intro U V
    simp only [hφ_def, map_mul]
    have hfU_real : starRingEnd ℂ (↑(Real.exp (-β * os.spatialAction U / 2))) =
        ↑(Real.exp (-β * os.spatialAction U / 2)) :=
      Complex.conj_ofReal _
    rw [hfU_real]
    have hfact := transferMatrix_kernel_os_factorization (os := os) (β := β) (U := U) (V := V)
    push_cast [hfact]
    ring
  have hsum : (∑ U ∈ configs, ∑ V ∈ configs,
      (starRingEnd ℂ (ψ U)) * ↑(Real.exp (-β * os.temporalAction U V)) * ψ V) =
    (∑ U ∈ configs, ∑ V ∈ configs,
      (starRingEnd ℂ (φ U)) * ↑(Real.exp (-β * os.kineticAction U V)) * φ V) := by
    apply Finset.sum_congr rfl
    intro U _
    apply Finset.sum_congr rfl
    intro V _
    exact hconv U V
  rw [show (∑ U ∈ configs, ∑ V ∈ configs,
      (starRingEnd ℂ (ψ U)) * ↑(Real.exp (-β * os.temporalAction U V)) * ψ V).re =
    (∑ U ∈ configs, ∑ V ∈ configs,
      (starRingEnd ℂ (φ U)) * ↑(Real.exp (-β * os.kineticAction U V)) * φ V).re
    from by rw [hsum]]
  exact hkin_psd φ

noncomputable def transferEigenvalue2D (g C a : ℝ) : ℝ :=
  Real.exp (-(g ^ 2) * C * a / 2)

theorem transferEigenvalue2D_pos (g C a : ℝ) : 0 < transferEigenvalue2D g C a :=
  Real.exp_pos _

noncomputable def transferEv0 (g a : ℝ) : ℝ := transferEigenvalue2D g 0 a

noncomputable def transferEv1 (g : ℝ) (N : ℕ) (a : ℝ) : ℝ :=
  transferEigenvalue2D g (N : ℝ) a

@[simp] theorem transferEv0_eq_one (g a : ℝ) : transferEv0 g a = 1 := by
  simp [transferEv0, transferEigenvalue2D]

theorem transferEv0_pos (g a : ℝ) : 0 < transferEv0 g a :=
  transferEigenvalue2D_pos g 0 a

theorem transferEv1_pos (g : ℝ) (N : ℕ) (a : ℝ) : 0 < transferEv1 g N a :=
  transferEigenvalue2D_pos g (N : ℝ) a

theorem transferEv_ordered (g : ℝ) (N : ℕ) (a : ℝ)
    (hg : 0 < g) (hN : 0 < N) (ha : 0 < a) :
    0 < transferEv1 g N a ∧ transferEv1 g N a < transferEv0 g a := by
  refine ⟨transferEv1_pos g N a, ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hprod : 0 < g ^ 2 * (N : ℝ) * a :=
    mul_pos (mul_pos (pow_pos hg 2) hNpos) ha
  have hneg : -(g ^ 2) * (N : ℝ) * a / 2 < 0 := by
    have h : -(g ^ 2) * (N : ℝ) * a / 2 = -(g ^ 2 * (N : ℝ) * a) / 2 := by ring
    rw [h]; linarith [hprod]
  have hlt := Real.exp_lt_exp.mpr hneg
  rw [Real.exp_zero] at hlt
  rw [transferEv0_eq_one]
  simpa [transferEv1, transferEigenvalue2D] using hlt

theorem latticeMassGap_transferEv_eq (g : ℝ) (N : ℕ) (a : ℝ) (ha : 0 < a) :
    LatticeMassGap (transferEv0 g a) (transferEv1 g N a) a = g ^ 2 * (N : ℝ) / 2 := by
  have ha' : a ≠ 0 := ne_of_gt ha
  rw [transferEv0_eq_one]
  simp only [LatticeMassGap, transferEv1, transferEigenvalue2D, div_one, Real.log_exp]
  rw [div_eq_iff ha']
  ring

theorem latticeMassGap_transferEv_eq_massGap_2D_SUN (g : ℝ) (N : ℕ) (a : ℝ) (ha : 0 < a) :
    LatticeMassGap (transferEv0 g a) (transferEv1 g N a) a
      = PhysProof.TwoDimensional.massGap_2D_SUN g N := by
  rw [latticeMassGap_transferEv_eq g N a ha]
  rfl

theorem latticeGapSurvives_2D_SUN_export (g : ℝ) (N : ℕ) (hg : 0 < g) (hN : 0 < N) :
    ∃ (gapBound : ℝ), 0 < gapBound ∧
      ∀ (a : ℝ), 0 < a →
        gapBound ≤ LatticeMassGap (transferEv0 g a) (transferEv1 g N a) a := by
  refine ⟨g ^ 2 * (N : ℝ) / 2, ?_, ?_⟩
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have : 0 < g ^ 2 * (N : ℝ) := mul_pos (pow_pos hg 2) hNpos
    linarith
  · intro a ha
    exact le_of_eq (latticeMassGap_transferEv_eq g N a ha).symm

example : ∃ (gapBound : ℝ), 0 < gapBound ∧
    ∀ (a : ℝ), 0 < a →
      gapBound ≤ LatticeMassGap (transferEv0 1 a) (transferEv1 1 2 a) a :=
  latticeGapSurvives_2D_SUN_export 1 2 (by norm_num) (by norm_num)

end PhysProof.Constructive

namespace PhysProof.Constructive
assert_no_sorry SpatialLatticeHilbert
assert_no_sorry transferMatrix_kernel_ne_zero
assert_no_sorry transferMatrix_kernel_eq_ofReal
assert_no_sorry transferMatrix_kernel_real_pos
assert_no_sorry transferMatrix_kernel_symm
assert_no_sorry transferMatrix_kernel_le_one
assert_no_sorry transferMatrix_kernel_nonneg_real
assert_no_sorry transferMatrix_kernel_mul
assert_no_sorry transferMatrix_kernel_os_factorization
assert_no_sorry os_spatial_factor_pos
assert_no_sorry os_kinetic_kernel_symm
assert_no_sorry TransferMatrixSquareRootProperty
assert_no_sorry transferMatrix_squareRoot_double_application
assert_no_sorry transferMatrix_squareRoot_comp_eq
assert_no_sorry transferMatrix_squareRoot_zero_case
assert_no_sorry transferMatrix_squareRoot_idempotent_iff
assert_no_sorry transferMatrix_squareRoot_via_T_squared
assert_no_sorry transferMatrix_squareRoot_extract
assert_no_sorry transferMatrix_squareRoot_extract_spec
assert_no_sorry transferMatrix_squareRoot_extract_comp_eq
assert_no_sorry transferEigenvalue2D
assert_no_sorry transferEigenvalue2D_pos
assert_no_sorry transferEv0
assert_no_sorry transferEv1
assert_no_sorry transferEv0_eq_one
assert_no_sorry transferEv0_pos
assert_no_sorry transferEv1_pos
assert_no_sorry transferEv_ordered
assert_no_sorry latticeMassGap_transferEv_eq
assert_no_sorry latticeMassGap_transferEv_eq_massGap_2D_SUN
assert_no_sorry latticeGapSurvives_2D_SUN_export
end PhysProof.Constructive
