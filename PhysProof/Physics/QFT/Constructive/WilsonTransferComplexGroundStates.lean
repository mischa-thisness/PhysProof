import PhysProof.Physics.QFT.Constructive.WilsonTemporalGroundState
import PhysProof.Physics.QFT.Constructive.KernelTransferJentzsch
import PhysProof.Analysis.RealComplexL2Jentzsch
import PhysProof.Analysis.ContinuousKernelJentzsch
import PhysProof.Analysis.ContinuousKernelHilbertSchmidt
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! The three Wilson kernel operators on complex `L²`: ground state, `n`-step decay, Hilbert–Schmidt — Formalizes `temporalKernelOperator_isComplexificationOf`. -/

noncomputable section

namespace PhysProof.WilsonTransferComplexGroundStates

open MeasureTheory PhysProof.Analysis PhysProof.Analysis.RealComplexL2
open scoped InnerProductSpace

section Generic

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem isComplexificationOf_pow {Tc : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    {Tr : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (h : IsComplexificationOf Tc Tr) (n : ℕ) :
    IsComplexificationOf (Tc ^ n) (Tr ^ n) := by
  intro u
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, h]

private theorem complex_pow_decay {Tc : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    {Tr : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (h : IsComplexificationOf Tc Tr) {v₀ : Lp ℝ 2 μ} {δ : ℝ}
    (hdecay : ∀ (n : ℕ) (w : Lp ℝ 2 μ), ⟪v₀, w⟫_ℝ = 0 → ‖(Tr ^ n) w‖ ≤ δ ^ n * ‖w‖)
    (n : ℕ) (w : Lp ℂ 2 μ) (hw : ⟪ofRealL2 μ v₀, w⟫_ℂ = 0) : ‖(Tc ^ n) w‖ ≤ δ ^ n * ‖w‖ :=
  complexified_uniformGap (isComplexificationOf_pow h n) (hdecay n) w hw

private theorem eq_of_pos_of_simple [NeZero μ] {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {v₀ v : Lp ℝ 2 μ}
    (hsimple : ∀ w : Lp ℝ 2 μ, T w = ‖T‖ • w → ∃ c : ℝ, w = c • v₀) (hv₀1 : ‖v₀‖ = 1)
    (hv₀pos : ∀ᵐ x ∂μ, 0 < v₀ x) (hv1 : ‖v‖ = 1) (hvpos : ∀ᵐ x ∂μ, 0 < v x)
    (hv : T v = ‖T‖ • v) : v = v₀ := by
  obtain ⟨c, rfl⟩ := hsimple v hv
  have hc : |c| = 1 := by
    rw [norm_smul, hv₀1, mul_one, Real.norm_eq_abs] at hv1
    exact hv1
  have hcpos : 0 < c := by
    obtain ⟨x, hx0, hx1, hx2⟩ := (hv₀pos.and (hvpos.and (Lp.coeFn_smul c v₀))).exists
    rw [hx2, Pi.smul_apply, smul_eq_mul] at hx1
    exact (pos_iff_pos_of_mul_pos hx1).2 hx0
  rw [abs_of_pos hcpos] at hc
  rw [hc, one_smul]

private theorem eq_of_complex_topEigen [NeZero μ] {Tc : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    {Tr : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (h : IsComplexificationOf Tc Tr)
    (hgs : ∃ v₀ : Lp ℝ 2 μ, ‖v₀‖ = 1 ∧ (∀ᵐ x ∂μ, 0 < v₀ x) ∧
      ∀ w : Lp ℝ 2 μ, Tr w = ‖Tr‖ • w → ∃ c : ℝ, w = c • v₀)
    {u v : Lp ℝ 2 μ} (hu1 : ‖u‖ = 1) (hupos : ∀ᵐ x ∂μ, 0 < u x)
    (hu : Tc (ofRealL2 μ u) = (‖Tc‖ : ℂ) • ofRealL2 μ u)
    (hv1 : ‖v‖ = 1) (hvpos : ∀ᵐ x ∂μ, 0 < v x)
    (hv : Tc (ofRealL2 μ v) = (‖Tc‖ : ℂ) • ofRealL2 μ v) : v = u := by
  obtain ⟨v₀, h01, h0pos, hsimple⟩ := hgs
  have hreal : ∀ w : Lp ℝ 2 μ, Tc (ofRealL2 μ w) = (‖Tc‖ : ℂ) • ofRealL2 μ w →
      Tr w = ‖Tr‖ • w := fun w hw => by
    rw [← h.norm_eq]
    exact (h.apply_ofRealL2_eq_smul_iff ‖Tc‖ w).1 hw
  rw [eq_of_pos_of_simple hsimple h01 h0pos hv1 hvpos (hreal v hv),
    eq_of_pos_of_simple hsimple h01 h0pos hu1 hupos (hreal u hu)]

private theorem ofRealL2_const_one [IsFiniteMeasure μ] :
    ofRealL2 μ (Lp.const 2 μ (1 : ℝ)) = Lp.const 2 μ (1 : ℂ) := by
  apply Lp.ext
  filter_upwards [coeFn_ofRealL2 (Lp.const 2 μ (1 : ℝ)),
    Lp.coeFn_const (μ := μ) (p := 2) (c := (1 : ℝ)),
    Lp.coeFn_const (μ := μ) (p := 2) (c := (1 : ℂ))] with x h1 h2 h3
  rw [h1, h2, h3]
  simp

private theorem ofRealL2_orthogonal {v₀ w : Lp ℝ 2 μ} (hw : w ≠ 0) (horth : ⟪v₀, w⟫_ℝ = 0) :
    ofRealL2 μ w ≠ 0 ∧ ⟪ofRealL2 μ v₀, ofRealL2 μ w⟫_ℂ = 0 := by
  refine ⟨fun h => hw ?_, ?_⟩
  · rw [← norm_eq_zero, ← norm_ofRealL2, h, norm_zero]
  · rw [inner_ofRealL2_eq_zero_iff, reL2_ofRealL2, imL2_ofRealL2, inner_zero_right]
    exact ⟨horth, rfl⟩

private theorem norm_ofReal_exp_sq (a : ℝ) : ‖((Real.exp a : ℝ) : ℂ)‖ ^ 2 = Real.exp (2 * a) := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos a).le, sq, ← Real.exp_add, two_mul]

end Generic

section Temporal

open WilsonConfiguration LatticeRectangle WilsonTemporalTransfer WilsonTemporalGroundState

variable (N ds L : ℕ) [NeZero L]

theorem temporalKernelOperator_isComplexificationOf (β : ℝ) :
    IsComplexificationOf
      (ContinuousKernelCompact.kernelOperator (configMeasure N (Edge ds L))
        (temporalKernelCMComplex β))
      (realTemporalTransfer N ds L β) :=
  kernelOperator_ofReal_isComplexificationOf _ (temporalKernelCM β) _ fun _ => rfl

theorem temporalTransfer_isComplexificationOf {β : ℝ} (hβ : 0 ≤ β) :
    IsComplexificationOf (temporalTransfer N ds L hβ) (realTemporalTransfer N ds L β) := by
  rw [temporalTransfer_eq_kernelOperator]
  exact temporalKernelOperator_isComplexificationOf N ds L β

theorem temporalKernelOperator_complexGroundState (β : ℝ) :
    ∃ v₀ : RealSliceState N ds L, ‖v₀‖ = 1 ∧ (∀ᵐ U ∂configMeasure N (Edge ds L), 0 < v₀ U) ∧
      ‖ContinuousKernelCompact.kernelOperator (configMeasure N (Edge ds L))
          (temporalKernelCMComplex β)‖ = ‖realTemporalTransfer N ds L β‖ ∧
      ‖ofRealL2 _ v₀‖ = 1 ∧
      ContinuousKernelCompact.kernelOperator (configMeasure N (Edge ds L))
          (temporalKernelCMComplex β) (ofRealL2 _ v₀) =
        (‖ContinuousKernelCompact.kernelOperator (configMeasure N (Edge ds L))
          (temporalKernelCMComplex β)‖ : ℂ) • ofRealL2 _ v₀ ∧
      (∀ w : State N ds L, ContinuousKernelCompact.kernelOperator (configMeasure N (Edge ds L))
          (temporalKernelCMComplex β) w =
        (‖ContinuousKernelCompact.kernelOperator (configMeasure N (Edge ds L))
          (temporalKernelCMComplex β)‖ : ℂ) • w → ∃ c : ℂ, w = c • ofRealL2 _ v₀) ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ δ < ‖ContinuousKernelCompact.kernelOperator (configMeasure N (Edge ds L))
          (temporalKernelCMComplex β)‖ ∧
        ∀ w : State N ds L, ⟪ofRealL2 _ v₀, w⟫_ℂ = 0 →
          ‖ContinuousKernelCompact.kernelOperator (configMeasure N (Edge ds L))
            (temporalKernelCMComplex β) w‖ ≤ δ * ‖w‖ :=
  complexified_jentzsch_uniformGap _ (realTemporalTransfer_isCompactOperator N ds L β)
    (fun f g => realTemporalTransfer_isSymmetric N ds L β f g)
    (realTemporalTransfer_ne_zero N ds L β) (realTemporalTransfer_isPositivityImproving N ds L β)
    _ (temporalKernelOperator_isComplexificationOf N ds L β)

theorem temporalTransfer_complexGroundState {β : ℝ} (hβ : 0 ≤ β) :
    ∃ v₀ : RealSliceState N ds L, ‖v₀‖ = 1 ∧ (∀ᵐ U ∂configMeasure N (Edge ds L), 0 < v₀ U) ∧
      ‖temporalTransfer N ds L hβ‖ = ‖realTemporalTransfer N ds L β‖ ∧ ‖ofRealL2 _ v₀‖ = 1 ∧
      temporalTransfer N ds L hβ (ofRealL2 _ v₀) =
        (‖temporalTransfer N ds L hβ‖ : ℂ) • ofRealL2 _ v₀ ∧
      (∀ w : State N ds L, temporalTransfer N ds L hβ w = (‖temporalTransfer N ds L hβ‖ : ℂ) • w →
        ∃ c : ℂ, w = c • ofRealL2 _ v₀) ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ δ < ‖temporalTransfer N ds L hβ‖ ∧
        ∀ w : State N ds L, ⟪ofRealL2 _ v₀, w⟫_ℂ = 0 →
          ‖temporalTransfer N ds L hβ w‖ ≤ δ * ‖w‖ :=
  complexified_jentzsch_uniformGap _ (realTemporalTransfer_isCompactOperator N ds L β)
    (fun f g => realTemporalTransfer_isSymmetric N ds L β f g)
    (realTemporalTransfer_ne_zero N ds L β) (realTemporalTransfer_isPositivityImproving N ds L β)
    _ (temporalTransfer_isComplexificationOf N ds L hβ)

theorem realTemporalTransfer_pow_decay (β : ℝ) :
    ∃ v₀ : RealSliceState N ds L, ‖v₀‖ = 1 ∧
      realTemporalTransfer N ds L β v₀ = ‖realTemporalTransfer N ds L β‖ • v₀ ∧
      (∀ᵐ U ∂configMeasure N (Edge ds L), 0 < v₀ U) ∧
      (∀ w : RealSliceState N ds L,
        realTemporalTransfer N ds L β w = ‖realTemporalTransfer N ds L β‖ • w →
          ∃ c : ℝ, w = c • v₀) ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ δ < ‖realTemporalTransfer N ds L β‖ ∧
        (∀ (n : ℕ) (w : RealSliceState N ds L), ⟪v₀, w⟫_ℝ = 0 →
          ‖(realTemporalTransfer N ds L β ^ n) w‖ ≤ δ ^ n * ‖w‖) ∧
        ∀ (n : ℕ) (f g : RealSliceState N ds L),
          |⟪f, (realTemporalTransfer N ds L β ^ n) g⟫_ℝ -
              ‖realTemporalTransfer N ds L β‖ ^ n * (⟪f, v₀⟫_ℝ * ⟪v₀, g⟫_ℝ)| ≤
            δ ^ n * (‖f‖ * ‖g‖) :=
  ContinuousKernelJentzsch.kernelOperator_pow_decay_of_pos _ (K := temporalKernelCM β)
    (fun p => temporalKernel_pos β p.1 p.2) fun U V => temporalKernel_symm β V U

theorem realTemporalTransfer_normalizedPow_tendsto (β : ℝ) :
    ∃ v₀ : RealSliceState N ds L, ‖v₀‖ = 1 ∧
      realTemporalTransfer N ds L β v₀ = ‖realTemporalTransfer N ds L β‖ • v₀ ∧
      (∀ᵐ U ∂configMeasure N (Edge ds L), 0 < v₀ U) ∧
      ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
        (∀ (n : ℕ) (f g : RealSliceState N ds L),
          |⟪f, (realTemporalTransfer N ds L β ^ n) g⟫_ℝ / ‖realTemporalTransfer N ds L β‖ ^ n -
              ⟪f, v₀⟫_ℝ * ⟪v₀, g⟫_ℝ| ≤ r ^ n * (‖f‖ * ‖g‖)) ∧
        ∀ f g : RealSliceState N ds L, Filter.Tendsto
          (fun n : ℕ => ⟪f, (realTemporalTransfer N ds L β ^ n) g⟫_ℝ /
            ‖realTemporalTransfer N ds L β‖ ^ n) Filter.atTop (nhds (⟪f, v₀⟫_ℝ * ⟪v₀, g⟫_ℝ)) :=
  ContinuousKernelJentzsch.kernelOperator_normalizedPow_tendsto _ (K := temporalKernelCM β)
    (fun p => temporalKernel_pos β p.1 p.2) fun U V => temporalKernel_symm β V U

theorem temporalTransfer_pow_decay {β : ℝ} (hβ : 0 ≤ β) :
    ∃ v₀ : RealSliceState N ds L, ‖v₀‖ = 1 ∧ (∀ᵐ U ∂configMeasure N (Edge ds L), 0 < v₀ U) ∧
      temporalTransfer N ds L hβ (ofRealL2 _ v₀) =
        (‖temporalTransfer N ds L hβ‖ : ℂ) • ofRealL2 _ v₀ ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ δ < ‖temporalTransfer N ds L hβ‖ ∧
        ∀ (n : ℕ) (w : State N ds L), ⟪ofRealL2 _ v₀, w⟫_ℂ = 0 →
          ‖(temporalTransfer N ds L hβ ^ n) w‖ ≤ δ ^ n * ‖w‖ := by
  obtain ⟨v₀, h1, hT, hpos, -, δ, hδ0, hδT, hdec, -⟩ := realTemporalTransfer_pow_decay N ds L β
  have h := temporalTransfer_isComplexificationOf N ds L hβ
  refine ⟨v₀, h1, hpos, ?_, δ, hδ0, by rw [h.norm_eq]; exact hδT,
    complex_pow_decay h hdec⟩
  rw [h.norm_eq, h.apply_ofRealL2_eq_smul_iff]
  exact hT

theorem temporalKernelOperator_isHilbertSchmidt (β : ℝ) :
    IsHilbertSchmidt (ContinuousKernelCompact.kernelOperator (configMeasure N (Edge ds L))
      (temporalKernelCMComplex β)) :=
  ContinuousKernelHilbertSchmidt.kernelOperator_isHilbertSchmidt _ _

theorem temporalTransfer_isHilbertSchmidt {β : ℝ} (hβ : 0 ≤ β) :
    IsHilbertSchmidt (temporalTransfer N ds L hβ) := by
  rw [temporalTransfer_eq_kernelOperator]
  exact temporalKernelOperator_isHilbertSchmidt N ds L β

theorem temporalTransfer_comp_self_isTraceClass {β : ℝ} (hβ : 0 ≤ β) :
    IsTraceClass ((temporalTransfer N ds L hβ).comp (temporalTransfer N ds L hβ)) := by
  rw [temporalTransfer_eq_kernelOperator]
  exact ContinuousKernelHilbertSchmidt.kernelOperator_comp_isTraceClass _ _ _

private theorem norm_temporalKernelCMComplex_sq (β : ℝ) (U V : Slice N ds L) :
    ‖temporalKernelCMComplex β (U, V)‖ ^ 2 = temporalKernel (2 * β) U V := by
  change ‖((temporalKernel β U V : ℝ) : ℂ)‖ ^ 2 = _
  rw [temporalKernel_eq_exp, temporalKernel_eq_exp, norm_ofReal_exp_sq]
  congr 1
  ring

theorem hasSum_norm_sq_temporalKernelOperator (β : ℝ) {ι : Type*}
    (b : HilbertBasis ι ℂ (State N ds L)) :
    HasSum (fun i => ‖ContinuousKernelCompact.kernelOperator (configMeasure N (Edge ds L))
        (temporalKernelCMComplex β) (b i)‖ ^ 2)
      (∫ U, ∫ V, temporalKernel (2 * β) U V ∂configMeasure N (Edge ds L)
        ∂configMeasure N (Edge ds L)) := by
  simpa only [norm_temporalKernelCMComplex_sq] using
    ContinuousKernelHilbertSchmidt.hasSum_norm_sq_kernelOperator_eq_integral_kernel _ b
      (temporalKernelCMComplex β)

theorem hasSum_norm_sq_temporalTransfer {β : ℝ} (hβ : 0 ≤ β) {ι : Type*}
    (b : HilbertBasis ι ℂ (State N ds L)) :
    HasSum (fun i => ‖temporalTransfer N ds L hβ (b i)‖ ^ 2)
      (∫ U, ∫ V, temporalKernel (2 * β) U V ∂configMeasure N (Edge ds L)
        ∂configMeasure N (Edge ds L)) := by
  rw [temporalTransfer_eq_kernelOperator]
  exact hasSum_norm_sq_temporalKernelOperator N ds L β b

end Temporal

section SliceTransfer

open Constructive.TransferMatrixL2 (sliceMeasure SliceState transferKernel transferKernel_apply
  transferL2)
open Constructive.KernelTransferJentzsch (RealSliceState realTransferL2
  transferL2_eq_kernelOperator realTransferL2_isCompactOperator realTransferL2_isSymmetric
  realTransferL2_ne_zero realTransferL2_isPositivityImproving)

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] {μ : Measure G} [IsProbabilityMeasure μ] {n : ℕ}

theorem transferL2_isComplexificationOf (β : ℝ) (S : (Fin n → G) → (Fin n → G) → ℝ)
    (hS : Continuous (Function.uncurry S)) :
    IsComplexificationOf (transferL2 μ β S hS) (realTransferL2 μ β S hS) := by
  rw [transferL2_eq_kernelOperator]
  exact kernelOperator_ofReal_isComplexificationOf _ (transferKernel β S hS) _ fun _ => rfl

theorem transferL2_complexGroundState [T2Space G] (β : ℝ) (S : (Fin n → G) → (Fin n → G) → ℝ)
    (hS : Continuous (Function.uncurry S)) (hsymm : ∀ U V, S U V = S V U) :
    ∃ v₀ : RealSliceState μ n, ‖v₀‖ = 1 ∧ (∀ᵐ U ∂sliceMeasure μ n, 0 < v₀ U) ∧
      ‖transferL2 μ β S hS‖ = ‖realTransferL2 μ β S hS‖ ∧ ‖ofRealL2 _ v₀‖ = 1 ∧
      transferL2 μ β S hS (ofRealL2 _ v₀) = (‖transferL2 μ β S hS‖ : ℂ) • ofRealL2 _ v₀ ∧
      (∀ w : SliceState μ n, transferL2 μ β S hS w = (‖transferL2 μ β S hS‖ : ℂ) • w →
        ∃ c : ℂ, w = c • ofRealL2 _ v₀) ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ δ < ‖transferL2 μ β S hS‖ ∧
        ∀ w : SliceState μ n, ⟪ofRealL2 _ v₀, w⟫_ℂ = 0 →
          ‖transferL2 μ β S hS w‖ ≤ δ * ‖w‖ :=
  complexified_jentzsch_uniformGap _ (realTransferL2_isCompactOperator β S hS)
    (realTransferL2_isSymmetric β S hS hsymm) (realTransferL2_ne_zero β S hS)
    (realTransferL2_isPositivityImproving β S hS) _ (transferL2_isComplexificationOf β S hS)

theorem realTransferL2_pow_decay [T2Space G] (β : ℝ) (S : (Fin n → G) → (Fin n → G) → ℝ)
    (hS : Continuous (Function.uncurry S)) (hsymm : ∀ U V, S U V = S V U) :
    ∃ v₀ : RealSliceState μ n, ‖v₀‖ = 1 ∧
      realTransferL2 μ β S hS v₀ = ‖realTransferL2 μ β S hS‖ • v₀ ∧
      (∀ᵐ U ∂sliceMeasure μ n, 0 < v₀ U) ∧
      (∀ w : RealSliceState μ n, realTransferL2 μ β S hS w = ‖realTransferL2 μ β S hS‖ • w →
        ∃ c : ℝ, w = c • v₀) ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ δ < ‖realTransferL2 μ β S hS‖ ∧
        (∀ (k : ℕ) (w : RealSliceState μ n), ⟪v₀, w⟫_ℝ = 0 →
          ‖(realTransferL2 μ β S hS ^ k) w‖ ≤ δ ^ k * ‖w‖) ∧
        ∀ (k : ℕ) (f g : RealSliceState μ n),
          |⟪f, (realTransferL2 μ β S hS ^ k) g⟫_ℝ -
              ‖realTransferL2 μ β S hS‖ ^ k * (⟪f, v₀⟫_ℝ * ⟪v₀, g⟫_ℝ)| ≤
            δ ^ k * (‖f‖ * ‖g‖) :=
  ContinuousKernelJentzsch.kernelOperator_pow_decay_of_pos _ (K := transferKernel β S hS)
    (fun _ => Real.exp_pos _) fun U V => by simp only [transferKernel_apply, hsymm V U]

theorem realTransferL2_normalizedPow_tendsto [T2Space G] (β : ℝ)
    (S : (Fin n → G) → (Fin n → G) → ℝ) (hS : Continuous (Function.uncurry S))
    (hsymm : ∀ U V, S U V = S V U) :
    ∃ v₀ : RealSliceState μ n, ‖v₀‖ = 1 ∧
      realTransferL2 μ β S hS v₀ = ‖realTransferL2 μ β S hS‖ • v₀ ∧
      (∀ᵐ U ∂sliceMeasure μ n, 0 < v₀ U) ∧
      ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
        (∀ (k : ℕ) (f g : RealSliceState μ n),
          |⟪f, (realTransferL2 μ β S hS ^ k) g⟫_ℝ / ‖realTransferL2 μ β S hS‖ ^ k -
              ⟪f, v₀⟫_ℝ * ⟪v₀, g⟫_ℝ| ≤ r ^ k * (‖f‖ * ‖g‖)) ∧
        ∀ f g : RealSliceState μ n, Filter.Tendsto
          (fun k : ℕ => ⟪f, (realTransferL2 μ β S hS ^ k) g⟫_ℝ /
            ‖realTransferL2 μ β S hS‖ ^ k) Filter.atTop (nhds (⟪f, v₀⟫_ℝ * ⟪v₀, g⟫_ℝ)) :=
  ContinuousKernelJentzsch.kernelOperator_normalizedPow_tendsto _ (K := transferKernel β S hS)
    (fun _ => Real.exp_pos _) fun U V => by simp only [transferKernel_apply, hsymm V U]

theorem transferL2_pow_decay [T2Space G] (β : ℝ) (S : (Fin n → G) → (Fin n → G) → ℝ)
    (hS : Continuous (Function.uncurry S)) (hsymm : ∀ U V, S U V = S V U) :
    ∃ v₀ : RealSliceState μ n, ‖v₀‖ = 1 ∧ (∀ᵐ U ∂sliceMeasure μ n, 0 < v₀ U) ∧
      transferL2 μ β S hS (ofRealL2 _ v₀) = (‖transferL2 μ β S hS‖ : ℂ) • ofRealL2 _ v₀ ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ δ < ‖transferL2 μ β S hS‖ ∧
        ∀ (k : ℕ) (w : SliceState μ n), ⟪ofRealL2 _ v₀, w⟫_ℂ = 0 →
          ‖(transferL2 μ β S hS ^ k) w‖ ≤ δ ^ k * ‖w‖ := by
  obtain ⟨v₀, h1, hT, hpos, -, δ, hδ0, hδT, hdec, -⟩ :=
    realTransferL2_pow_decay (μ := μ) β S hS hsymm
  have h := transferL2_isComplexificationOf (μ := μ) β S hS
  refine ⟨v₀, h1, hpos, ?_, δ, hδ0, by rw [h.norm_eq]; exact hδT, complex_pow_decay h hdec⟩
  rw [h.norm_eq, h.apply_ofRealL2_eq_smul_iff]
  exact hT

end SliceTransfer

section SliceTransferHS

open Constructive.TransferMatrixL2 (sliceMeasure SliceState transferKernel transferL2)
open Constructive.KernelTransferJentzsch (transferL2_eq_kernelOperator)

variable {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] {μ : Measure G} [IsProbabilityMeasure μ] {n : ℕ}

theorem transferL2_isHilbertSchmidt (β : ℝ) (S : (Fin n → G) → (Fin n → G) → ℝ)
    (hS : Continuous (Function.uncurry S)) : IsHilbertSchmidt (transferL2 μ β S hS) := by
  rw [transferL2_eq_kernelOperator]
  exact ContinuousKernelHilbertSchmidt.kernelOperator_isHilbertSchmidt _ _

theorem transferL2_comp_self_isTraceClass (β : ℝ) (S : (Fin n → G) → (Fin n → G) → ℝ)
    (hS : Continuous (Function.uncurry S)) :
    IsTraceClass ((transferL2 μ β S hS).comp (transferL2 μ β S hS)) := by
  rw [transferL2_eq_kernelOperator]
  exact ContinuousKernelHilbertSchmidt.kernelOperator_comp_isTraceClass _ _ _

theorem hasSum_norm_sq_transferL2 (β : ℝ) (S : (Fin n → G) → (Fin n → G) → ℝ)
    (hS : Continuous (Function.uncurry S)) {ι : Type*} (b : HilbertBasis ι ℂ (SliceState μ n)) :
    HasSum (fun i => ‖transferL2 μ β S hS (b i)‖ ^ 2)
      (∫ U, ∫ V, Real.exp (-(2 * β) * S U V) ∂sliceMeasure μ n ∂sliceMeasure μ n) := by
  have hK : ∀ U V : Fin n → G,
      ‖Constructive.KernelTransferJentzsch.ofRealKernel (transferKernel β S hS) (U, V)‖ ^ 2 =
        Real.exp (-(2 * β) * S U V) := by
    intro U V
    change ‖((Real.exp (-β * S U V) : ℝ) : ℂ)‖ ^ 2 = _
    rw [norm_ofReal_exp_sq]
    congr 1
    ring
  rw [transferL2_eq_kernelOperator]
  simpa only [hK] using
    ContinuousKernelHilbertSchmidt.hasSum_norm_sq_kernelOperator_eq_integral_kernel _ b
      (Constructive.KernelTransferJentzsch.ofRealKernel (transferKernel β S hS))

end SliceTransferHS

section WilsonGram

open WilsonLinkHaar WilsonTransferL2

variable {N : ℕ} (ν : Fin 4)

theorem wilsonKernelOperator_isComplexificationOf (β : ℝ) :
    IsComplexificationOf
      (ContinuousKernelCompact.kernelOperator (halfMeasure N ν) (kernelCMComplex ν β))
      (realKernelOperator (N := N) ν β) :=
  kernelOperator_ofReal_isComplexificationOf _ (kernelCM ν β) _ fun _ => rfl

theorem wilsonTransfer_isComplexificationOf {β : ℝ} (hβ : 0 ≤ β) :
    IsComplexificationOf (transfer (N := N) ν hβ) (realKernelOperator (N := N) ν β) := by
  rw [transfer_eq_kernelOperator]
  exact wilsonKernelOperator_isComplexificationOf ν β

theorem wilsonKernelOperator_complexGroundState (β : ℝ) :
    ∃ v₀ : Lp ℝ 2 (halfMeasure N ν), ‖v₀‖ = 1 ∧ (∀ᵐ X ∂halfMeasure N ν, 0 < v₀ X) ∧
      ‖ContinuousKernelCompact.kernelOperator (halfMeasure N ν) (kernelCMComplex ν β)‖ =
        ‖realKernelOperator (N := N) ν β‖ ∧ ‖ofRealL2 _ v₀‖ = 1 ∧
      ContinuousKernelCompact.kernelOperator (halfMeasure N ν) (kernelCMComplex ν β)
          (ofRealL2 _ v₀) =
        (‖ContinuousKernelCompact.kernelOperator (halfMeasure N ν) (kernelCMComplex ν β)‖ : ℂ) •
          ofRealL2 _ v₀ ∧
      (∀ w : State N ν,
        ContinuousKernelCompact.kernelOperator (halfMeasure N ν) (kernelCMComplex ν β) w =
          (‖ContinuousKernelCompact.kernelOperator (halfMeasure N ν) (kernelCMComplex ν β)‖ : ℂ) •
            w → ∃ c : ℂ, w = c • ofRealL2 _ v₀) ∧
      ∃ δ : ℝ, 0 ≤ δ ∧
        δ < ‖ContinuousKernelCompact.kernelOperator (halfMeasure N ν) (kernelCMComplex ν β)‖ ∧
        ∀ w : State N ν, ⟪ofRealL2 _ v₀, w⟫_ℂ = 0 →
          ‖ContinuousKernelCompact.kernelOperator (halfMeasure N ν) (kernelCMComplex ν β) w‖ ≤
            δ * ‖w‖ :=
  complexified_jentzsch_uniformGap _ (realKernelOperator_isCompactOperator ν β)
    (fun f g => realKernelOperator_isSymmetric ν β f g)
    (ContinuousKernelJentzsch.kernelOperator_ne_zero_of_pos _ fun p => kernel_pos ν β p.1 p.2)
    (ContinuousKernelJentzsch.kernelOperator_isPositivityImproving_of_pos _
      fun p => kernel_pos ν β p.1 p.2)
    _ (wilsonKernelOperator_isComplexificationOf ν β)

theorem wilsonGram_complexGroundState {β : ℝ} (hβ : 0 ≤ β) :
    ∃ v₀ : Lp ℝ 2 (halfMeasure N ν), ‖v₀‖ = 1 ∧ (∀ᵐ X ∂halfMeasure N ν, 0 < v₀ X) ∧
      ‖transfer (N := N) ν hβ‖ = ‖realKernelOperator (N := N) ν β‖ ∧ ‖ofRealL2 _ v₀‖ = 1 ∧
      transfer ν hβ (ofRealL2 _ v₀) = (‖transfer (N := N) ν hβ‖ : ℂ) • ofRealL2 _ v₀ ∧
      (∀ w : State N ν, transfer ν hβ w = (‖transfer (N := N) ν hβ‖ : ℂ) • w →
        ∃ c : ℂ, w = c • ofRealL2 _ v₀) ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ δ < ‖transfer (N := N) ν hβ‖ ∧
        ∀ w : State N ν, ⟪ofRealL2 _ v₀, w⟫_ℂ = 0 → ‖transfer ν hβ w‖ ≤ δ * ‖w‖ :=
  complexified_jentzsch_uniformGap _ (realKernelOperator_isCompactOperator ν β)
    (fun f g => realKernelOperator_isSymmetric ν β f g)
    (ContinuousKernelJentzsch.kernelOperator_ne_zero_of_pos _ fun p => kernel_pos ν β p.1 p.2)
    (ContinuousKernelJentzsch.kernelOperator_isPositivityImproving_of_pos _
      fun p => kernel_pos ν β p.1 p.2)
    _ (wilsonTransfer_isComplexificationOf ν hβ)

theorem realKernelOperator_pow_decay (β : ℝ) :
    ∃ v₀ : Lp ℝ 2 (halfMeasure N ν), ‖v₀‖ = 1 ∧
      realKernelOperator ν β v₀ = ‖realKernelOperator (N := N) ν β‖ • v₀ ∧
      (∀ᵐ X ∂halfMeasure N ν, 0 < v₀ X) ∧
      (∀ w : Lp ℝ 2 (halfMeasure N ν),
        realKernelOperator ν β w = ‖realKernelOperator (N := N) ν β‖ • w →
          ∃ c : ℝ, w = c • v₀) ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ δ < ‖realKernelOperator (N := N) ν β‖ ∧
        (∀ (n : ℕ) (w : Lp ℝ 2 (halfMeasure N ν)), ⟪v₀, w⟫_ℝ = 0 →
          ‖(realKernelOperator (N := N) ν β ^ n) w‖ ≤ δ ^ n * ‖w‖) ∧
        ∀ (n : ℕ) (f g : Lp ℝ 2 (halfMeasure N ν)),
          |⟪f, (realKernelOperator (N := N) ν β ^ n) g⟫_ℝ -
              ‖realKernelOperator (N := N) ν β‖ ^ n * (⟪f, v₀⟫_ℝ * ⟪v₀, g⟫_ℝ)| ≤
            δ ^ n * (‖f‖ * ‖g‖) :=
  ContinuousKernelJentzsch.kernelOperator_pow_decay_of_pos _ (K := kernelCM ν β)
    (fun p => kernel_pos ν β p.1 p.2) fun X Y => kernel_symm ν β Y X

theorem realKernelOperator_normalizedPow_tendsto (β : ℝ) :
    ∃ v₀ : Lp ℝ 2 (halfMeasure N ν), ‖v₀‖ = 1 ∧
      realKernelOperator ν β v₀ = ‖realKernelOperator (N := N) ν β‖ • v₀ ∧
      (∀ᵐ X ∂halfMeasure N ν, 0 < v₀ X) ∧
      ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
        (∀ (n : ℕ) (f g : Lp ℝ 2 (halfMeasure N ν)),
          |⟪f, (realKernelOperator (N := N) ν β ^ n) g⟫_ℝ /
              ‖realKernelOperator (N := N) ν β‖ ^ n - ⟪f, v₀⟫_ℝ * ⟪v₀, g⟫_ℝ| ≤
            r ^ n * (‖f‖ * ‖g‖)) ∧
        ∀ f g : Lp ℝ 2 (halfMeasure N ν), Filter.Tendsto
          (fun n : ℕ => ⟪f, (realKernelOperator (N := N) ν β ^ n) g⟫_ℝ /
            ‖realKernelOperator (N := N) ν β‖ ^ n) Filter.atTop
          (nhds (⟪f, v₀⟫_ℝ * ⟪v₀, g⟫_ℝ)) :=
  ContinuousKernelJentzsch.kernelOperator_normalizedPow_tendsto _ (K := kernelCM ν β)
    (fun p => kernel_pos ν β p.1 p.2) fun X Y => kernel_symm ν β Y X

theorem wilsonTransfer_pow_decay {β : ℝ} (hβ : 0 ≤ β) :
    ∃ v₀ : Lp ℝ 2 (halfMeasure N ν), ‖v₀‖ = 1 ∧ (∀ᵐ X ∂halfMeasure N ν, 0 < v₀ X) ∧
      transfer ν hβ (ofRealL2 _ v₀) = (‖transfer (N := N) ν hβ‖ : ℂ) • ofRealL2 _ v₀ ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ δ < ‖transfer (N := N) ν hβ‖ ∧
        ∀ (n : ℕ) (w : State N ν), ⟪ofRealL2 _ v₀, w⟫_ℂ = 0 →
          ‖(transfer (N := N) ν hβ ^ n) w‖ ≤ δ ^ n * ‖w‖ := by
  obtain ⟨v₀, h1, hT, hpos, -, δ, hδ0, hδT, hdec, -⟩ := realKernelOperator_pow_decay (N := N) ν β
  have h := wilsonTransfer_isComplexificationOf (N := N) ν hβ
  refine ⟨v₀, h1, hpos, ?_, δ, hδ0, by rw [h.norm_eq]; exact hδT, complex_pow_decay h hdec⟩
  rw [h.norm_eq, h.apply_ofRealL2_eq_smul_iff]
  exact hT

theorem wilsonKernelOperator_isHilbertSchmidt (β : ℝ) :
    IsHilbertSchmidt
      (ContinuousKernelCompact.kernelOperator (halfMeasure N ν) (kernelCMComplex ν β)) :=
  ContinuousKernelHilbertSchmidt.kernelOperator_isHilbertSchmidt _ _

theorem wilsonTransfer_isHilbertSchmidt {β : ℝ} (hβ : 0 ≤ β) :
    IsHilbertSchmidt (transfer (N := N) ν hβ) := by
  rw [transfer_eq_kernelOperator]
  exact wilsonKernelOperator_isHilbertSchmidt ν β

theorem wilsonTransfer_comp_self_isTraceClass {β : ℝ} (hβ : 0 ≤ β) :
    IsTraceClass ((transfer (N := N) ν hβ).comp (transfer (N := N) ν hβ)) := by
  rw [transfer_eq_kernelOperator]
  exact ContinuousKernelHilbertSchmidt.kernelOperator_comp_isTraceClass _ _ _

private theorem norm_kernelCMComplex_sq (β : ℝ) (X Y : HalfConfig N ν) :
    ‖kernelCMComplex ν β (X, Y)‖ ^ 2 =
      Real.exp (-(2 * β) * WilsonGibbs.wilsonGibbsAction
        (WilsonPlaquetteGraph.torusPlaquettes 4 4) (glue ν X Y)) := by
  change ‖((Real.exp (-β * WilsonGibbs.wilsonGibbsAction
    (WilsonPlaquetteGraph.torusPlaquettes 4 4) (glue ν X Y)) : ℝ) : ℂ)‖ ^ 2 = _
  rw [norm_ofReal_exp_sq]
  exact congrArg Real.exp (by ring)

theorem hasSum_norm_sq_wilsonKernelOperator (β : ℝ) {ι : Type*}
    (b : HilbertBasis ι ℂ (State N ν)) :
    HasSum (fun i =>
        ‖ContinuousKernelCompact.kernelOperator (halfMeasure N ν) (kernelCMComplex ν β) (b i)‖ ^ 2)
      (∫ X, ∫ Y, Real.exp (-(2 * β) * WilsonGibbs.wilsonGibbsAction
        (WilsonPlaquetteGraph.torusPlaquettes 4 4) (glue ν X Y)) ∂halfMeasure N ν
        ∂halfMeasure N ν) := by
  simpa only [norm_kernelCMComplex_sq] using
    ContinuousKernelHilbertSchmidt.hasSum_norm_sq_kernelOperator_eq_integral_kernel _ b
      (kernelCMComplex ν β)

theorem hasSum_norm_sq_wilsonTransfer {β : ℝ} (hβ : 0 ≤ β) {ι : Type*}
    (b : HilbertBasis ι ℂ (State N ν)) :
    HasSum (fun i => ‖transfer (N := N) ν hβ (b i)‖ ^ 2)
      (∫ X, ∫ Y, Real.exp (-(2 * β) * WilsonGibbs.wilsonGibbsAction
        (WilsonPlaquetteGraph.torusPlaquettes 4 4) (glue ν X Y)) ∂halfMeasure N ν
        ∂halfMeasure N ν) := by
  rw [transfer_eq_kernelOperator]
  exact hasSum_norm_sq_wilsonKernelOperator ν β b

end WilsonGram

section TemporalControls

open WilsonConfiguration LatticeRectangle WilsonTemporalTransfer WilsonTemporalGroundState

variable (N ds L : ℕ) [NeZero L]

theorem temporalTransfer_zero_complexGroundState :
    ‖temporalTransfer N ds L (le_refl (0 : ℝ))‖ = 1 ∧
      temporalTransfer N ds L (le_refl (0 : ℝ)) (unitState N ds L) = unitState N ds L ∧
      ∀ v : RealSliceState N ds L, ‖v‖ = 1 → (∀ᵐ U ∂configMeasure N (Edge ds L), 0 < v U) →
        temporalTransfer N ds L (le_refl (0 : ℝ)) (ofRealL2 _ v) =
          (‖temporalTransfer N ds L (le_refl (0 : ℝ))‖ : ℂ) • ofRealL2 _ v →
        ofRealL2 _ v = unitState N ds L := by
  have hnorm := norm_temporalTransfer_zero N ds L
  have hfix : temporalTransfer N ds L (le_refl (0 : ℝ)) (unitState N ds L) = unitState N ds L := by
    rw [temporalTransfer_zero_eq_rankOne, InnerProductSpace.rankOne_apply,
      inner_self_eq_norm_sq_to_K, norm_unitState]
    simp
  have hone : ofRealL2 (configMeasure N (Edge ds L)) (realOne N ds L) = unitState N ds L :=
    ofRealL2_const_one
  have honepos : ∀ᵐ U ∂configMeasure N (Edge ds L), 0 < realOne N ds L U := by
    filter_upwards [realOne_ae_eq N ds L] with U hU
    rw [hU]
    norm_num
  refine ⟨hnorm, hfix, fun v hv1 hvpos hv => ?_⟩
  obtain ⟨v₀, h01, -, h0pos, hsimple, -⟩ := temporalSlice_groundState N ds L 0
  rw [← hone, eq_of_complex_topEigen (temporalTransfer_isComplexificationOf N ds L le_rfl)
    ⟨v₀, h01, h0pos, hsimple⟩ (norm_realOne N ds L) honepos
    (by rw [hone, hfix, hnorm]; simp) hv1 hvpos hv]

theorem temporalTransfer_zero_uniqueness_needs_positivity :
    ¬ ∀ v : RealSliceState N ds L, ‖v‖ = 1 →
        temporalTransfer N ds L (le_refl (0 : ℝ)) (ofRealL2 _ v) =
          (‖temporalTransfer N ds L (le_refl (0 : ℝ))‖ : ℂ) • ofRealL2 _ v →
        ofRealL2 _ v = unitState N ds L := by
  intro hall
  obtain ⟨hnorm, hfix, -⟩ := temporalTransfer_zero_complexGroundState N ds L
  have hone : ofRealL2 (configMeasure N (Edge ds L)) (realOne N ds L) = unitState N ds L :=
    ofRealL2_const_one
  have h := hall (-realOne N ds L) (by rw [norm_neg, norm_realOne])
    (by rw [map_neg, hone, map_neg, hfix, hnorm]; simp)
  rw [map_neg, hone] at h
  have h2 : (2 : ℂ) • unitState N ds L = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel _
  rcases smul_eq_zero.1 h2 with h2 | h2
  · norm_num at h2
  · have h3 := norm_unitState N ds L
    rw [h2, norm_zero] at h3
    exact zero_ne_one h3

theorem hasSum_norm_sq_temporalTransfer_zero {ι : Type*} (b : HilbertBasis ι ℂ (State N ds L)) :
    HasSum (fun i => ‖temporalTransfer N ds L (le_refl (0 : ℝ)) (b i)‖ ^ 2) 1 ∧
      ‖temporalTransfer N ds L (le_refl (0 : ℝ))‖ ^ 2 = 1 := by
  refine ⟨?_, by rw [norm_temporalTransfer_zero, one_pow]⟩
  simpa [temporalKernel_zero] using
    hasSum_norm_sq_temporalTransfer N ds L (le_refl (0 : ℝ)) b

theorem temporalTransfer_I_smul_groundState {β : ℝ} (hβ : 0 ≤ β) :
    ∃ v₀ : RealSliceState N ds L, ‖v₀‖ = 1 ∧ (∀ᵐ U ∂configMeasure N (Edge ds L), 0 < v₀ U) ∧
      temporalTransfer N ds L hβ (Complex.I • ofRealL2 _ v₀) =
        (‖temporalTransfer N ds L hβ‖ : ℂ) • (Complex.I • ofRealL2 _ v₀) ∧
      ¬ ∃ c : ℝ, Complex.I • ofRealL2 _ v₀ = (c : ℂ) • ofRealL2 _ v₀ := by
  obtain ⟨v₀, h1, hv, hpos, -⟩ := temporalSlice_groundState N ds L β
  have hv0 : v₀ ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h1
    exact zero_ne_one h1
  obtain ⟨hI, hnot⟩ := RealComplexL2.Controls.I_smul_topEigenvector
    (temporalTransfer_isComplexificationOf N ds L hβ) hv hv0
  exact ⟨v₀, h1, hpos, hI, hnot⟩

theorem temporalTransfer_not_realSimplicity {β : ℝ} (hβ : 0 ≤ β) :
    ¬ ∃ v₀ : RealSliceState N ds L, ∀ w : State N ds L,
      temporalTransfer N ds L hβ w = (‖temporalTransfer N ds L hβ‖ : ℂ) • w →
        ∃ c : ℝ, w = (c : ℂ) • ofRealL2 _ v₀ := by
  rintro ⟨v₀, hall⟩
  obtain ⟨u, h1, hu, -⟩ := temporalSlice_groundState N ds L β
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h1
    exact zero_ne_one h1
  obtain ⟨hI, -⟩ := RealComplexL2.Controls.I_smul_topEigenvector
    (temporalTransfer_isComplexificationOf N ds L hβ) hu hu0
  obtain ⟨c, hc⟩ := hall _ hI
  have him := congrArg (imL2 (configMeasure N (Edge ds L))) hc
  rw [imL2_I_smul_ofRealL2, imL2_ofReal_smul, imL2_ofRealL2, smul_zero] at him
  exact hu0 him

theorem temporalTransfer_not_uniformBound {β : ℝ} (hβ : 0 ≤ β) :
    ¬ ∃ δ : ℝ, δ < ‖temporalTransfer N ds L hβ‖ ∧
      ∀ w : State N ds L, ‖temporalTransfer N ds L hβ w‖ ≤ δ * ‖w‖ := by
  rintro ⟨δ, hδ, hall⟩
  obtain ⟨v₀, h1, hv, -⟩ := temporalSlice_groundState N ds L β
  have hv0 : v₀ ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h1
    exact zero_ne_one h1
  exact RealComplexL2.Controls.uniformGap_needs_orthogonality
    (temporalTransfer_isComplexificationOf N ds L hβ) hv hv0 hδ hall

theorem temporalTransfer_not_powBound {β : ℝ} (hβ : 0 ≤ β) :
    ¬ ∃ δ : ℝ, δ < ‖temporalTransfer N ds L hβ‖ ∧
      ∀ (n : ℕ) (w : State N ds L), ‖(temporalTransfer N ds L hβ ^ n) w‖ ≤ δ ^ n * ‖w‖ := by
  rintro ⟨δ, hδ, hall⟩
  exact temporalTransfer_not_uniformBound N ds L hβ ⟨δ, hδ, fun w => by simpa using hall 1 w⟩

theorem temporalTransfer_complexGap_nonvacuous (ds L : ℕ) [NeZero L] [NeZero ds] {β : ℝ}
    (hβ : 0 ≤ β) :
    ∃ v₀ : RealSliceState 2 ds L, ‖v₀‖ = 1 ∧ (∀ᵐ U ∂configMeasure 2 (Edge ds L), 0 < v₀ U) ∧
      temporalTransfer 2 ds L hβ (ofRealL2 _ v₀) =
        (‖temporalTransfer 2 ds L hβ‖ : ℂ) • ofRealL2 _ v₀ ∧
      ∃ w : State 2 ds L, w ≠ 0 ∧ ⟪ofRealL2 _ v₀, w⟫_ℂ = 0 ∧
        ‖temporalTransfer 2 ds L hβ w‖ < ‖temporalTransfer 2 ds L hβ‖ * ‖w‖ := by
  obtain ⟨v₀, h1, hpos, -, -, heig, -, δ, -, hδ, hgap⟩ :=
    temporalTransfer_complexGroundState 2 ds L hβ
  obtain ⟨w, hw0, horth⟩ := exists_ne_zero_inner_eq_zero ds L v₀
  obtain ⟨hw0', horth'⟩ := ofRealL2_orthogonal hw0 horth
  exact ⟨v₀, h1, hpos, heig, _, hw0', horth',
    (hgap _ horth').trans_lt (mul_lt_mul_of_pos_right hδ (norm_pos_iff.mpr hw0'))⟩

theorem temporalTransfer_not_isComplexificationOf_zeroCoupling (ds L : ℕ) [NeZero L] [NeZero ds]
    {β : ℝ} (hβ : 0 < β) :
    ¬ IsComplexificationOf (temporalTransfer 2 ds L hβ.le) (realTemporalTransfer 2 ds L 0) := by
  intro h0
  apply realTemporalTransfer_ne_zeroCoupling ds L hβ
  have h := temporalTransfer_isComplexificationOf 2 ds L hβ.le
  ext1 u
  apply ofRealL2_injective
  rw [← h u, ← h0 u]

end TemporalControls

section WilsonControls

open WilsonLinkHaar WilsonTransferL2

variable {N : ℕ} (ν : Fin 4)

theorem wilsonTransfer_zero_complexGroundState :
    ‖transfer (N := N) ν (le_refl (0 : ℝ))‖ = 1 ∧
      transfer (N := N) ν (le_refl (0 : ℝ)) (unitState ν) = unitState ν ∧
      ∀ v : Lp ℝ 2 (halfMeasure N ν), ‖v‖ = 1 → (∀ᵐ X ∂halfMeasure N ν, 0 < v X) →
        transfer (N := N) ν (le_refl (0 : ℝ)) (ofRealL2 _ v) =
          (‖transfer (N := N) ν (le_refl (0 : ℝ))‖ : ℂ) • ofRealL2 _ v →
        ofRealL2 _ v = unitState ν := by
  have hnorm := norm_transfer_zero (N := N) ν
  have hfix : transfer (N := N) ν (le_refl (0 : ℝ)) (unitState ν) = unitState ν := by
    rw [transfer_zero_eq_rankOne, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K,
      norm_unitState]
    simp
  have hone : ofRealL2 (halfMeasure N ν) (WilsonTransferL2Real.realOne ν) = unitState ν :=
    ofRealL2_const_one
  have honepos : ∀ᵐ X ∂halfMeasure N ν, 0 < WilsonTransferL2Real.realOne (N := N) ν X := by
    filter_upwards [WilsonTransferL2Real.realOne_ae_eq (N := N) ν] with X hX
    rw [hX]
    norm_num
  refine ⟨hnorm, hfix, fun v hv1 hvpos hv => ?_⟩
  obtain ⟨v₀, h01, -, h0pos, hsimple, -⟩ :=
    Constructive.KernelTransferJentzsch.realKernelOperator_groundState (N := N) ν 0
  rw [← hone, eq_of_complex_topEigen (wilsonTransfer_isComplexificationOf ν le_rfl)
    ⟨v₀, h01, h0pos, hsimple⟩ (WilsonTransferL2Real.norm_realOne ν) honepos
    (by rw [hone, hfix, hnorm]; simp) hv1 hvpos hv]

theorem hasSum_norm_sq_wilsonTransfer_zero {ι : Type*} (b : HilbertBasis ι ℂ (State N ν)) :
    HasSum (fun i => ‖transfer (N := N) ν (le_refl (0 : ℝ)) (b i)‖ ^ 2) 1 ∧
      ‖transfer (N := N) ν (le_refl (0 : ℝ))‖ ^ 2 = 1 ∧
      ((halfMeasure N ν).real Set.univ * ‖kernelCMComplex (N := N) ν 0‖) ^ 2 = 1 := by
  refine ⟨?_, by rw [norm_transfer_zero, one_pow],
    by rw [← norm_transfer_zero_eq_bound, norm_transfer_zero, one_pow]⟩
  simpa using hasSum_norm_sq_wilsonTransfer (N := N) ν (le_refl (0 : ℝ)) b

end WilsonControls

open WilsonConfiguration LatticeRectangle WilsonTemporalTransfer WilsonTemporalGroundState in
example : ∃ v₀ : RealSliceState 2 3 4, ‖v₀‖ = 1 ∧ (∀ᵐ U ∂configMeasure 2 (Edge 3 4), 0 < v₀ U) ∧
    temporalTransfer 2 3 4 (show (0 : ℝ) ≤ 1 by norm_num) (ofRealL2 _ v₀) =
      (‖temporalTransfer 2 3 4 (show (0 : ℝ) ≤ 1 by norm_num)‖ : ℂ) • ofRealL2 _ v₀ ∧
    ∃ w : State 2 3 4, w ≠ 0 ∧ ⟪ofRealL2 _ v₀, w⟫_ℂ = 0 ∧
      ‖temporalTransfer 2 3 4 (show (0 : ℝ) ≤ 1 by norm_num) w‖ <
        ‖temporalTransfer 2 3 4 (show (0 : ℝ) ≤ 1 by norm_num)‖ * ‖w‖ :=
  temporalTransfer_complexGap_nonvacuous 3 4 (by norm_num)

open WilsonConfiguration LatticeRectangle WilsonTemporalTransfer WilsonTemporalGroundState in
example : ∃ v₀ : RealSliceState 2 3 4, ‖v₀‖ = 1 ∧ ∃ δ : ℝ, δ <
    ‖ContinuousKernelCompact.kernelOperator (configMeasure 2 (Edge 3 4))
      (temporalKernelCMComplex (-1))‖ ∧
    ∀ w : State 2 3 4, ⟪ofRealL2 _ v₀, w⟫_ℂ = 0 →
      ‖ContinuousKernelCompact.kernelOperator (configMeasure 2 (Edge 3 4))
        (temporalKernelCMComplex (-1)) w‖ ≤ δ * ‖w‖ := by
  obtain ⟨v₀, h1, -, -, -, -, -, δ, -, hδ, hgap⟩ := temporalKernelOperator_complexGroundState 2 3 4 (-1)
  exact ⟨v₀, h1, δ, hδ, hgap⟩

open WilsonConfiguration LatticeRectangle WilsonTemporalTransfer WilsonTemporalGroundState in
example : ∃ v₀ : RealSliceState 2 3 4, ofRealL2 _ v₀ = unitState 2 3 4 ∧ ∃ δ : ℝ, 0 ≤ δ ∧
    δ < ‖temporalTransfer 2 3 4 (le_refl (0 : ℝ))‖ ∧
    ∀ w : State 2 3 4, ⟪ofRealL2 _ v₀, w⟫_ℂ = 0 →
      ‖temporalTransfer 2 3 4 (le_refl (0 : ℝ)) w‖ ≤ δ * ‖w‖ := by
  obtain ⟨v₀, h1, hpos, -, -, heig, -, δ, hδ0, hδ, hgap⟩ :=
    temporalTransfer_complexGroundState 2 3 4 (le_refl (0 : ℝ))
  exact ⟨v₀, (temporalTransfer_zero_complexGroundState 2 3 4).2.2 v₀ h1 hpos heig, δ, hδ0, hδ,
    hgap⟩

open WilsonLinkHaar WilsonTransferL2 in
example : ∃ v₀ : Lp ℝ 2 (halfMeasure 2 (0 : Fin 4)), ‖v₀‖ = 1 ∧
    (∀ᵐ X ∂halfMeasure 2 (0 : Fin 4), 0 < v₀ X) ∧ ∃ δ : ℝ, δ <
      ‖transfer (N := 2) (0 : Fin 4) (show (0 : ℝ) ≤ 1 by norm_num)‖ ∧
    ∀ w : State 2 (0 : Fin 4), ⟪ofRealL2 _ v₀, w⟫_ℂ = 0 →
      ‖transfer (N := 2) (0 : Fin 4) (show (0 : ℝ) ≤ 1 by norm_num) w‖ ≤ δ * ‖w‖ := by
  obtain ⟨v₀, h1, hpos, -, -, -, -, δ, -, hδ, hgap⟩ :=
    wilsonGram_complexGroundState (N := 2) (0 : Fin 4) (show (0 : ℝ) ≤ 1 by norm_num)
  exact ⟨v₀, h1, hpos, δ, hδ, hgap⟩

open WilsonLinkHaar WilsonTransferL2 in
example : IsHilbertSchmidt (transfer (N := 2) (0 : Fin 4) (show (0 : ℝ) ≤ 1 by norm_num)) ∧
    IsTraceClass ((transfer (N := 2) (0 : Fin 4) (show (0 : ℝ) ≤ 1 by norm_num)).comp
      (transfer (N := 2) (0 : Fin 4) (show (0 : ℝ) ≤ 1 by norm_num))) :=
  ⟨wilsonTransfer_isHilbertSchmidt (0 : Fin 4) _, wilsonTransfer_comp_self_isTraceClass (0 : Fin 4) _⟩

open Constructive.TransferMatrixL2 WilsonConfiguration in
example : (∃ v₀ : Constructive.KernelTransferJentzsch.RealSliceState (suHaar 2) 3, ‖v₀‖ = 1 ∧
      ∃ δ : ℝ, δ < ‖transferL2 (suHaar 2) 1 (wilsonKineticAction 2 3)
        (continuous_wilsonKineticAction 2 3)‖ ∧
      ∀ w : SliceState (suHaar 2) 3, ⟪ofRealL2 _ v₀, w⟫_ℂ = 0 →
        ‖transferL2 (suHaar 2) 1 (wilsonKineticAction 2 3)
          (continuous_wilsonKineticAction 2 3) w‖ ≤ δ * ‖w‖) ∧
    IsHilbertSchmidt (transferL2 (suHaar 2) 1 (wilsonKineticAction 2 3)
      (continuous_wilsonKineticAction 2 3)) := by
  refine ⟨?_, transferL2_isHilbertSchmidt _ _ _⟩
  obtain ⟨v₀, h1, -, -, -, -, -, δ, -, hδ, hgap⟩ :=
    transferL2_complexGroundState (μ := suHaar 2) 1 (wilsonKineticAction 2 3)
      (continuous_wilsonKineticAction 2 3) (wilsonKineticAction_symm 2 3)
  exact ⟨v₀, h1, δ, hδ, hgap⟩

assert_pure_kernel temporalKernelOperator_isComplexificationOf
assert_pure_kernel temporalTransfer_isComplexificationOf
assert_pure_kernel temporalKernelOperator_complexGroundState
assert_pure_kernel temporalTransfer_complexGroundState
assert_pure_kernel realTemporalTransfer_pow_decay
assert_pure_kernel realTemporalTransfer_normalizedPow_tendsto
assert_pure_kernel temporalTransfer_pow_decay
assert_pure_kernel temporalKernelOperator_isHilbertSchmidt
assert_pure_kernel temporalTransfer_isHilbertSchmidt
assert_pure_kernel temporalTransfer_comp_self_isTraceClass
assert_pure_kernel hasSum_norm_sq_temporalKernelOperator
assert_pure_kernel hasSum_norm_sq_temporalTransfer
assert_pure_kernel transferL2_isComplexificationOf
assert_pure_kernel transferL2_complexGroundState
assert_pure_kernel realTransferL2_pow_decay
assert_pure_kernel realTransferL2_normalizedPow_tendsto
assert_pure_kernel transferL2_pow_decay
assert_pure_kernel transferL2_isHilbertSchmidt
assert_pure_kernel transferL2_comp_self_isTraceClass
assert_pure_kernel hasSum_norm_sq_transferL2
assert_pure_kernel wilsonKernelOperator_isComplexificationOf
assert_pure_kernel wilsonTransfer_isComplexificationOf
assert_pure_kernel wilsonKernelOperator_complexGroundState
assert_pure_kernel wilsonGram_complexGroundState
assert_pure_kernel realKernelOperator_pow_decay
assert_pure_kernel realKernelOperator_normalizedPow_tendsto
assert_pure_kernel wilsonTransfer_pow_decay
assert_pure_kernel wilsonKernelOperator_isHilbertSchmidt
assert_pure_kernel wilsonTransfer_isHilbertSchmidt
assert_pure_kernel wilsonTransfer_comp_self_isTraceClass
assert_pure_kernel hasSum_norm_sq_wilsonKernelOperator
assert_pure_kernel hasSum_norm_sq_wilsonTransfer
assert_pure_kernel temporalTransfer_zero_complexGroundState
assert_pure_kernel temporalTransfer_zero_uniqueness_needs_positivity
assert_pure_kernel hasSum_norm_sq_temporalTransfer_zero
assert_pure_kernel temporalTransfer_I_smul_groundState
assert_pure_kernel temporalTransfer_not_realSimplicity
assert_pure_kernel temporalTransfer_not_uniformBound
assert_pure_kernel temporalTransfer_not_powBound
assert_pure_kernel temporalTransfer_complexGap_nonvacuous
assert_pure_kernel temporalTransfer_not_isComplexificationOf_zeroCoupling
assert_pure_kernel wilsonTransfer_zero_complexGroundState
assert_pure_kernel hasSum_norm_sq_wilsonTransfer_zero

end PhysProof.WilsonTransferComplexGroundStates
