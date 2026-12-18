import PhysProof.Physics.QFT.Constructive.TransferMatrixL2
import PhysProof.Physics.QFT.Constructive.WilsonGramPerronFrobenius
import PhysProof.Physics.QFT.Constructive.WilsonTransferL2Compact
import PhysProof.Analysis.ContinuousKernelCompact
import PhysProof.Analysis.JentzschSimplicity
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Kernel Transfer Jentzsch — `JentzschSimplicity.jentzsch_uniformGap_of_positivityImproving` proves, for a compact, self-adjoint, nonzero, positivity-improving operator `T` on real `L²(X, μ)`. -/

noncomputable section

namespace PhysProof.Constructive.KernelTransferJentzsch

open MeasureTheory PhysProof.Analysis
open scoped InnerProductSpace ENNReal

section Generic

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (ν : Measure X) [IsFiniteMeasure ν]

omit [MeasurableSpace X] [BorelSpace X] in
theorem exists_pos_le_kernel_row (K : C(X × X, ℝ)) (hpos : ∀ x y, 0 < K (x, y)) (x : X) :
    ∃ c > 0, ∀ y, c ≤ K (x, y) := by
  obtain ⟨y₀, -, hy₀⟩ := (isCompact_univ (X := X)).exists_isMinOn ⟨x, Set.mem_univ _⟩
    (K.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  exact ⟨K (x, y₀), hpos x y₀, fun y => isMinOn_iff.mp hy₀ y (Set.mem_univ _)⟩

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X] in
theorem integral_pos_of_nonneg_of_ne_zero {f : Lp ℝ 2 ν} (hf : ∀ᵐ y ∂ν, 0 ≤ f y)
    (hne : f ≠ 0) : 0 < ∫ y, f y ∂ν := by
  have hint : Integrable f ν := MemLp.integrable (by norm_num) (Lp.memLp f)
  have h0 : 0 ≤ ∫ y, f y ∂ν := integral_nonneg_of_ae hf
  refine h0.lt_of_ne fun h => hne ?_
  rw [Lp.eq_zero_iff_ae_eq_zero]
  exact (integral_eq_zero_iff_of_nonneg_ae hf hint).mp h.symm

theorem integrable_kernel_mul (K : C(X × X, ℝ)) (f : Lp ℝ 2 ν) (x : X) :
    Integrable (fun y => K (x, y) * f y) ν := by
  have hint : Integrable f ν := MemLp.integrable (by norm_num) (Lp.memLp f)
  refine (hint.norm.const_mul ‖K‖).mono' ?_ ?_
  · exact (K.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)
  · exact Filter.Eventually.of_forall fun y => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (K.norm_coe_le_norm (x, y)) (norm_nonneg _)

theorem kernel_integral_pos (K : C(X × X, ℝ)) (hpos : ∀ x y, 0 < K (x, y))
    {f : Lp ℝ 2 ν} (hf : ∀ᵐ y ∂ν, 0 ≤ f y) (hne : f ≠ 0) (x : X) :
    0 < ∫ y, K (x, y) * f y ∂ν := by
  obtain ⟨c, hc0, hc⟩ := exists_pos_le_kernel_row K hpos x
  have hint : Integrable f ν := MemLp.integrable (by norm_num) (Lp.memLp f)
  have hlow : c * ∫ y, f y ∂ν ≤ ∫ y, K (x, y) * f y ∂ν := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hint.const_mul c) (integrable_kernel_mul ν K f x)
    filter_upwards [hf] with y hy
    exact mul_le_mul_of_nonneg_right (hc y) hy
  exact (mul_pos hc0 (integral_pos_of_nonneg_of_ne_zero ν hf hne)).trans_le hlow

theorem kernelOperator_isPositivityImproving_of_pos (K : C(X × X, ℝ))
    (hpos : ∀ x y, 0 < K (x, y)) :
    IsPositivityImproving ν ⇑(ContinuousKernelCompact.kernelOperator ν K) := by
  intro f hf hne
  filter_upwards [ContinuousKernelCompact.kernelOperator_coeFn ν K f] with x hx
  rw [hx]
  exact kernel_integral_pos ν K hpos hf hne x

theorem kernelOperator_ne_zero_of_pos [NeZero ν] (K : C(X × X, ℝ))
    (hpos : ∀ x y, 0 < K (x, y)) :
    ContinuousKernelCompact.kernelOperator ν K ≠ 0 := by
  intro h0
  have hnotfalse : ¬ ∀ᵐ _x ∂ν, False := by
    intro h
    rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at h
    exact NeZero.ne ν h
  let one : Lp ℝ 2 ν := Lp.const 2 ν (1 : ℝ)
  have hone : (one : X → ℝ) =ᵐ[ν] fun _ => (1 : ℝ) := Lp.coeFn_const (μ := ν) (p := 2) (c := 1)
  have hne : one ≠ 0 := by
    intro h
    apply hnotfalse
    have h' : (one : X → ℝ) =ᵐ[ν] ((0 : Lp ℝ 2 ν) : X → ℝ) := by rw [h]
    filter_upwards [hone, Lp.coeFn_zero ℝ 2 ν, h'] with x h1 h2 h3
    rw [h3, h2] at h1
    exact one_ne_zero h1.symm
  have hpi := kernelOperator_isPositivityImproving_of_pos ν K hpos one
    (by filter_upwards [hone] with x hx; rw [hx]; norm_num) hne
  rw [h0] at hpi
  apply hnotfalse
  filter_upwards [hpi, Lp.coeFn_zero ℝ 2 ν] with x h1 h2
  rw [zero_apply, h2] at h1
  exact lt_irrefl _ h1

theorem kernelOperator_isSymmetric_of_symm [SecondCountableTopology X] (K : C(X × X, ℝ))
    (hsymm : ∀ x y, K (y, x) = K (x, y)) :
    ∀ f g : Lp ℝ 2 ν, ⟪ContinuousKernelCompact.kernelOperator ν K f, g⟫_ℝ =
      ⟪f, ContinuousKernelCompact.kernelOperator ν K g⟫_ℝ :=
  ContinuousKernelCompact.kernelOperator_isSymmetric ν K fun x y => by
    rw [hsymm x y, RCLike.conj_to_real]

theorem kernelOperator_groundState_of_pos [T2Space X] [SecondCountableTopology X] [NeZero ν]
    (K : C(X × X, ℝ)) (hpos : ∀ x y, 0 < K (x, y)) (hsymm : ∀ x y, K (y, x) = K (x, y)) :
    ∃ v₀ : Lp ℝ 2 ν, ‖v₀‖ = 1 ∧
      ContinuousKernelCompact.kernelOperator ν K v₀ =
        ‖ContinuousKernelCompact.kernelOperator ν K‖ • v₀ ∧
      (∀ᵐ x ∂ν, 0 < v₀ x) ∧
      (∀ w : Lp ℝ 2 ν, ContinuousKernelCompact.kernelOperator ν K w =
        ‖ContinuousKernelCompact.kernelOperator ν K‖ • w → ∃ c : ℝ, w = c • v₀) ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ δ < ‖ContinuousKernelCompact.kernelOperator ν K‖ ∧
        ∀ w : Lp ℝ 2 ν, ⟪v₀, w⟫_ℝ = 0 →
          ‖ContinuousKernelCompact.kernelOperator ν K w‖ ≤ δ * ‖w‖ :=
  jentzsch_uniformGap_of_positivityImproving _
    (ContinuousKernelCompact.kernelOperator_isCompactOperator ν K)
    (kernelOperator_isSymmetric_of_symm ν K hsymm)
    (kernelOperator_ne_zero_of_pos ν K hpos)
    (kernelOperator_isPositivityImproving_of_pos ν K hpos)

end Generic

section ComplexCompact

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {ν : Measure X} [IsProbabilityMeasure ν]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
def ofRealKernel (k : C(X × X, ℝ)) : C(X × X, ℂ) :=
  ⟨fun p => (k p : ℂ), Complex.continuous_ofReal.comp k.continuous⟩

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
@[simp] theorem ofRealKernel_apply (k : C(X × X, ℝ)) (p : X × X) :
    ofRealKernel k p = (k p : ℂ) := rfl

theorem kernelOp_eq_kernelOperator (k : C(X × X, ℝ)) :
    TransferMatrixL2.kernelOp ν k = ContinuousKernelCompact.kernelOperator ν (ofRealKernel k) :=
  ContinuousKernelCompact.eq_kernelOperator_of_coeFn _ _ _ fun f =>
    TransferMatrixL2.kernelOp_coeFn k f

theorem kernelOp_isCompactOperator [T2Space X] (k : C(X × X, ℝ)) :
    IsCompactOperator (TransferMatrixL2.kernelOp ν k) := by
  rw [kernelOp_eq_kernelOperator]
  exact ContinuousKernelCompact.kernelOperator_isCompactOperator ν _

end ComplexCompact

section Transfer

open TransferMatrixL2 (sliceMeasure transferKernel transferKernel_apply transferL2)

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G] (μ : Measure G) [IsProbabilityMeasure μ]

abbrev RealSliceState (n : ℕ) := Lp ℝ 2 (sliceMeasure μ n)

def realTransferL2 {n : ℕ} (β : ℝ) (S : (Fin n → G) → (Fin n → G) → ℝ)
    (hS : Continuous (Function.uncurry S)) : RealSliceState μ n →L[ℝ] RealSliceState μ n :=
  ContinuousKernelCompact.kernelOperator (sliceMeasure μ n) (transferKernel β S hS)

variable {μ}

theorem realTransferL2_coeFn {n : ℕ} (β : ℝ) (S : (Fin n → G) → (Fin n → G) → ℝ)
    (hS : Continuous (Function.uncurry S)) (f : RealSliceState μ n) :
    realTransferL2 μ β S hS f =ᵐ[sliceMeasure μ n]
      fun U => ∫ V, Real.exp (-β * S U V) * f V ∂sliceMeasure μ n :=
  ContinuousKernelCompact.kernelOperator_coeFn _ _ f

theorem transferL2_eq_kernelOperator {n : ℕ} (β : ℝ) (S : (Fin n → G) → (Fin n → G) → ℝ)
    (hS : Continuous (Function.uncurry S)) :
    transferL2 μ β S hS =
      ContinuousKernelCompact.kernelOperator (sliceMeasure μ n)
        (ofRealKernel (transferKernel β S hS)) :=
  kernelOp_eq_kernelOperator (ν := sliceMeasure μ n) _

theorem transferL2_isCompactOperator [T2Space G] {n : ℕ} (β : ℝ)
    (S : (Fin n → G) → (Fin n → G) → ℝ) (hS : Continuous (Function.uncurry S)) :
    IsCompactOperator (transferL2 μ β S hS) :=
  kernelOp_isCompactOperator (ν := sliceMeasure μ n) _

theorem realTransferL2_isCompactOperator [T2Space G] {n : ℕ} (β : ℝ)
    (S : (Fin n → G) → (Fin n → G) → ℝ) (hS : Continuous (Function.uncurry S)) :
    IsCompactOperator (realTransferL2 μ β S hS) :=
  ContinuousKernelCompact.kernelOperator_isCompactOperator _ _

theorem realTransferL2_isSymmetric {n : ℕ} (β : ℝ) (S : (Fin n → G) → (Fin n → G) → ℝ)
    (hS : Continuous (Function.uncurry S)) (hsymm : ∀ U V, S U V = S V U) :
    ∀ f g : RealSliceState μ n,
      ⟪realTransferL2 μ β S hS f, g⟫_ℝ = ⟪f, realTransferL2 μ β S hS g⟫_ℝ :=
  kernelOperator_isSymmetric_of_symm _ _ fun U V => by
    simp only [transferKernel_apply, hsymm V U]

theorem realTransferL2_isPositivityImproving {n : ℕ} (β : ℝ)
    (S : (Fin n → G) → (Fin n → G) → ℝ) (hS : Continuous (Function.uncurry S)) :
    IsPositivityImproving (sliceMeasure μ n) ⇑(realTransferL2 μ β S hS) :=
  kernelOperator_isPositivityImproving_of_pos _ _ fun _ _ => Real.exp_pos _

theorem realTransferL2_ne_zero {n : ℕ} (β : ℝ) (S : (Fin n → G) → (Fin n → G) → ℝ)
    (hS : Continuous (Function.uncurry S)) : realTransferL2 μ β S hS ≠ 0 :=
  kernelOperator_ne_zero_of_pos _ _ fun _ _ => Real.exp_pos _

theorem realTransferL2_groundState [T2Space G] {n : ℕ} (β : ℝ)
    (S : (Fin n → G) → (Fin n → G) → ℝ) (hS : Continuous (Function.uncurry S))
    (hsymm : ∀ U V, S U V = S V U) :
    ∃ v₀ : RealSliceState μ n, ‖v₀‖ = 1 ∧
      realTransferL2 μ β S hS v₀ = ‖realTransferL2 μ β S hS‖ • v₀ ∧
      (∀ᵐ U ∂sliceMeasure μ n, 0 < v₀ U) ∧
      (∀ w : RealSliceState μ n, realTransferL2 μ β S hS w = ‖realTransferL2 μ β S hS‖ • w →
        ∃ c : ℝ, w = c • v₀) ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ δ < ‖realTransferL2 μ β S hS‖ ∧
        ∀ w : RealSliceState μ n, ⟪v₀, w⟫_ℝ = 0 →
          ‖realTransferL2 μ β S hS w‖ ≤ δ * ‖w‖ :=
  kernelOperator_groundState_of_pos _ _ (fun _ _ => Real.exp_pos _) fun U V => by
    simp only [transferKernel_apply, hsymm V U]

end Transfer

section WilsonTemporalGauge

open TransferMatrixL2 (sliceMeasure wilsonKineticAction continuous_wilsonKineticAction
  wilsonKineticAction_symm continuous_halfSandwich transferL2)
open WilsonConfiguration

theorem wilsonTemporalGauge_realGroundState (N n : ℕ) (β : ℝ)
    (s : (Fin n → GaugeGroup N) → ℝ) (hs : Continuous s) :
    ∃ v₀ : RealSliceState (suHaar N) n, ‖v₀‖ = 1 ∧
      realTransferL2 (suHaar N) β (fun U V => s U / 2 + wilsonKineticAction N n U V + s V / 2)
          (continuous_halfSandwich s hs _ (continuous_wilsonKineticAction N n)) v₀ =
        ‖realTransferL2 (suHaar N) β
          (fun U V => s U / 2 + wilsonKineticAction N n U V + s V / 2)
          (continuous_halfSandwich s hs _ (continuous_wilsonKineticAction N n))‖ • v₀ ∧
      (∀ᵐ U ∂sliceMeasure (suHaar N) n, 0 < v₀ U) ∧
      (∀ w : RealSliceState (suHaar N) n,
        realTransferL2 (suHaar N) β (fun U V => s U / 2 + wilsonKineticAction N n U V + s V / 2)
            (continuous_halfSandwich s hs _ (continuous_wilsonKineticAction N n)) w =
          ‖realTransferL2 (suHaar N) β
            (fun U V => s U / 2 + wilsonKineticAction N n U V + s V / 2)
            (continuous_halfSandwich s hs _ (continuous_wilsonKineticAction N n))‖ • w →
          ∃ c : ℝ, w = c • v₀) ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ δ < ‖realTransferL2 (suHaar N) β
          (fun U V => s U / 2 + wilsonKineticAction N n U V + s V / 2)
          (continuous_halfSandwich s hs _ (continuous_wilsonKineticAction N n))‖ ∧
        ∀ w : RealSliceState (suHaar N) n, ⟪v₀, w⟫_ℝ = 0 →
          ‖realTransferL2 (suHaar N) β
            (fun U V => s U / 2 + wilsonKineticAction N n U V + s V / 2)
            (continuous_halfSandwich s hs _ (continuous_wilsonKineticAction N n)) w‖ ≤
            δ * ‖w‖ :=
  realTransferL2_groundState β _ _ fun U V => by
    rw [wilsonKineticAction_symm N n U V]
    ring

theorem wilsonTemporalGauge_transferL2_isCompactOperator (N n : ℕ) (β : ℝ)
    (s : (Fin n → GaugeGroup N) → ℝ) (hs : Continuous s) :
    IsCompactOperator (transferL2 (suHaar N) β
      (fun U V => s U / 2 + wilsonKineticAction N n U V + s V / 2)
      (continuous_halfSandwich s hs _ (continuous_wilsonKineticAction N n))) :=
  transferL2_isCompactOperator β _ _

end WilsonTemporalGauge

section WilsonGram

open WilsonLinkHaar

variable {N : ℕ} (ν : Fin 4)

theorem realKernelOperator_groundState (β : ℝ) :
    ∃ v₀ : Lp ℝ 2 (halfMeasure N ν), ‖v₀‖ = 1 ∧
      WilsonTransferL2.realKernelOperator ν β v₀ =
        ‖WilsonTransferL2.realKernelOperator (N := N) ν β‖ • v₀ ∧
      (∀ᵐ X ∂halfMeasure N ν, 0 < v₀ X) ∧
      (∀ w : Lp ℝ 2 (halfMeasure N ν), WilsonTransferL2.realKernelOperator ν β w =
        ‖WilsonTransferL2.realKernelOperator (N := N) ν β‖ • w → ∃ c : ℝ, w = c • v₀) ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ δ < ‖WilsonTransferL2.realKernelOperator (N := N) ν β‖ ∧
        ∀ w : Lp ℝ 2 (halfMeasure N ν), ⟪v₀, w⟫_ℝ = 0 →
          ‖WilsonTransferL2.realKernelOperator ν β w‖ ≤ δ * ‖w‖ :=
  kernelOperator_groundState_of_pos _ _ (fun X Y => WilsonTransferL2.kernel_pos ν β X Y)
    fun X Y => WilsonTransferL2.kernel_symm ν β Y X

theorem wilsonGram_uniformGap {β : ℝ} (hβ : 0 ≤ β) :
    ∃ v₀ : Lp ℝ 2 (halfMeasure N ν), ‖v₀‖ = 1 ∧
      WilsonTransferL2Real.realTransfer ν hβ v₀ =
        ‖WilsonTransferL2Real.realTransfer (N := N) ν hβ‖ • v₀ ∧
      (∀ᵐ X ∂halfMeasure N ν, 0 < v₀ X) ∧
      (∀ w : Lp ℝ 2 (halfMeasure N ν), WilsonTransferL2Real.realTransfer ν hβ w =
        ‖WilsonTransferL2Real.realTransfer (N := N) ν hβ‖ • w → ∃ c : ℝ, w = c • v₀) ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ δ < ‖WilsonTransferL2Real.realTransfer (N := N) ν hβ‖ ∧
        ∀ w : Lp ℝ 2 (halfMeasure N ν), ⟪v₀, w⟫_ℝ = 0 →
          ‖WilsonTransferL2Real.realTransfer ν hβ w‖ ≤ δ * ‖w‖ :=
  jentzsch_uniformGap_of_positivityImproving _
    (WilsonGramPerronFrobenius.realTransfer_isCompactOperator ν hβ)
    (fun f g => WilsonTransferL2Real.realTransfer_isSymmetric ν hβ f g)
    (WilsonTransferL2Real.realTransfer_ne_zero ν hβ)
    (WilsonTransferL2Real.realTransfer_isPositivityImproving ν hβ)

end WilsonGram

section Controls

open TransferMatrixL2 (boolUniform boolAntiKernel boolSign boolAntiKernel_symm
  scalarPairing_boolAntiKernel integral_boolUniform)

theorem not_groundState_of_nonneg_kernel :
    ¬ ∀ K : C(Bool × Bool, ℝ), (∀ x y, 0 ≤ K (x, y)) → (∀ x y, K (y, x) = K (x, y)) →
      ∃ v₀ : Lp ℝ 2 boolUniform, ‖v₀‖ = 1 ∧
        ContinuousKernelCompact.kernelOperator boolUniform K v₀ =
          ‖ContinuousKernelCompact.kernelOperator boolUniform K‖ • v₀ ∧
        (∀ᵐ x ∂boolUniform, 0 < v₀ x) ∧
        (∀ w : Lp ℝ 2 boolUniform, ContinuousKernelCompact.kernelOperator boolUniform K w =
          ‖ContinuousKernelCompact.kernelOperator boolUniform K‖ • w → ∃ c : ℝ, w = c • v₀) ∧
        ∃ δ : ℝ, 0 ≤ δ ∧ δ < ‖ContinuousKernelCompact.kernelOperator boolUniform K‖ ∧
          ∀ w : Lp ℝ 2 boolUniform, ⟪v₀, w⟫_ℝ = 0 →
            ‖ContinuousKernelCompact.kernelOperator boolUniform K w‖ ≤ δ * ‖w‖ := by
  intro h
  obtain ⟨-, -, -, -, -, δ, hδ0, hδ, -⟩ := h 0 (fun _ _ => le_rfl) (fun _ _ => rfl)
  rw [ContinuousKernelCompact.kernelOperator_zero, norm_zero] at hδ
  linarith

theorem boolAnti_groundState :
    ∃ v₀ : Lp ℝ 2 boolUniform, ‖v₀‖ = 1 ∧
      ContinuousKernelCompact.kernelOperator boolUniform boolAntiKernel v₀ =
        ‖ContinuousKernelCompact.kernelOperator boolUniform boolAntiKernel‖ • v₀ ∧
      (∀ᵐ x ∂boolUniform, 0 < v₀ x) ∧
      (∀ w : Lp ℝ 2 boolUniform,
        ContinuousKernelCompact.kernelOperator boolUniform boolAntiKernel w =
          ‖ContinuousKernelCompact.kernelOperator boolUniform boolAntiKernel‖ • w →
          ∃ c : ℝ, w = c • v₀) ∧
      ∃ δ : ℝ, 0 ≤ δ ∧
        δ < ‖ContinuousKernelCompact.kernelOperator boolUniform boolAntiKernel‖ ∧
        ∀ w : Lp ℝ 2 boolUniform, ⟪v₀, w⟫_ℝ = 0 →
          ‖ContinuousKernelCompact.kernelOperator boolUniform boolAntiKernel w‖ ≤ δ * ‖w‖ :=
  kernelOperator_groundState_of_pos _ _ (fun _ _ => Real.exp_pos _)
    fun x y => (boolAntiKernel_symm x y).symm

theorem boolSign_memLp : MemLp boolSign 2 boolUniform :=
  MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun b => by cases b <;> simp [boolSign])

theorem boolAnti_not_nonneg :
    ¬ ∀ f : Lp ℝ 2 boolUniform,
      0 ≤ ⟪f, ContinuousKernelCompact.kernelOperator boolUniform boolAntiKernel f⟫_ℝ := by
  intro h
  have h0 := h (boolSign_memLp.toLp boolSign)
  rw [ContinuousKernelCompact.inner_kernelOperator_eq_integral] at h0
  have hcongr : (∫ p : Bool × Bool, starRingEnd ℝ ((boolSign_memLp.toLp boolSign) p.1) *
      boolAntiKernel p * (boolSign_memLp.toLp boolSign) p.2 ∂boolUniform.prod boolUniform) =
      WilsonPositivePairing.scalarPairing boolUniform (fun p : Bool × Bool => boolAntiKernel p)
        boolSign boolSign := by
    unfold WilsonPositivePairing.scalarPairing
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp boolSign_memLp.coeFn_toLp,
      Measure.quasiMeasurePreserving_snd.ae_eq_comp boolSign_memLp.coeFn_toLp] with p h1 h2
    simp only [Function.comp_apply] at h1 h2
    rw [h1, h2, RCLike.conj_to_real]
    ring
  rw [hcongr, scalarPairing_boolAntiKernel] at h0
  have : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
  linarith

theorem not_groundState_zero_measure :
    ¬ ∀ K : C(Bool × Bool, ℝ), (∀ x y, 0 < K (x, y)) → (∀ x y, K (y, x) = K (x, y)) →
      ∃ v₀ : Lp ℝ 2 (0 : Measure Bool), ‖v₀‖ = 1 ∧
        ContinuousKernelCompact.kernelOperator (0 : Measure Bool) K v₀ =
          ‖ContinuousKernelCompact.kernelOperator (0 : Measure Bool) K‖ • v₀ := by
  intro h
  obtain ⟨v₀, hv₁, -⟩ := h 1 (fun _ _ => one_pos) (fun _ _ => rfl)
  have hv₀ : v₀ = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero, Filter.EventuallyEq, ae_zero]
    exact Filter.eventually_bot
  rw [hv₀, norm_zero] at hv₁
  exact zero_ne_one hv₁

theorem boolUniform_singleton_ne_zero (x : Bool) : boolUniform {x} ≠ 0 := by
  simp [TransferMatrixL2.boolUniform]

theorem forall_of_ae_boolUniform {p : Bool → Prop} (h : ∀ᵐ x ∂boolUniform, p x) :
    ∀ x, p x := fun x => ae_iff_of_countable.mp h x (boolUniform_singleton_ne_zero x)

def boolSkewKernel : C(Bool × Bool, ℝ) :=
  ⟨fun p => if p = (true, false) then 4 else 1, continuous_of_discreteTopology⟩

theorem boolSkewKernel_pos (x y : Bool) : 0 < boolSkewKernel (x, y) := by
  simp only [boolSkewKernel, ContinuousMap.coe_mk]
  split_ifs <;> norm_num

theorem kernelOperator_bool_apply (K : C(Bool × Bool, ℝ)) (f : Lp ℝ 2 boolUniform) (x : Bool) :
    ContinuousKernelCompact.kernelOperator boolUniform K f x =
      (K (x, true) * f true + K (x, false) * f false) / 2 := by
  rw [forall_of_ae_boolUniform (ContinuousKernelCompact.kernelOperator_coeFn boolUniform K f) x]
  exact integral_boolUniform _

theorem norm_sq_bool (f : Lp ℝ 2 boolUniform) :
    ‖f‖ ^ 2 = (f true ^ 2 + f false ^ 2) / 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [integral_boolUniform]
  ring

theorem smul_apply_bool (c : ℝ) (f : Lp ℝ 2 boolUniform) (x : Bool) :
    (c • f) x = c * f x := by
  rw [forall_of_ae_boolUniform (Lp.coeFn_smul c f) x]
  rfl

theorem boolE_memLp : MemLp (fun b : Bool => if b then (0 : ℝ) else 1) 2 boolUniform :=
  MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun b => by cases b <;> simp)

def boolE : Lp ℝ 2 boolUniform := boolE_memLp.toLp (fun b : Bool => if b then (0 : ℝ) else 1)

theorem boolE_apply (x : Bool) : boolE x = if x then 0 else 1 :=
  forall_of_ae_boolUniform boolE_memLp.coeFn_toLp x

theorem boolSkew_no_norm_eigenvector :
    ¬ ∃ v₀ : Lp ℝ 2 boolUniform, ‖v₀‖ = 1 ∧
      ContinuousKernelCompact.kernelOperator boolUniform boolSkewKernel v₀ =
        ‖ContinuousKernelCompact.kernelOperator boolUniform boolSkewKernel‖ • v₀ := by
  rintro ⟨v₀, hv₁, hv⟩
  set T := ContinuousKernelCompact.kernelOperator boolUniform boolSkewKernel with hT
  set l := ‖T‖ with hl
  have hl0 : 0 ≤ l := norm_nonneg _
  have ht := congrArg (fun g : Lp ℝ 2 boolUniform => g true) hv
  have hf := congrArg (fun g : Lp ℝ 2 boolUniform => g false) hv
  simp only [hT, kernelOperator_bool_apply, smul_apply_bool] at ht hf
  simp only [boolSkewKernel, ContinuousMap.coe_mk] at ht hf
  norm_num at ht hf
  have hn := norm_sq_bool v₀
  rw [hv₁] at hn
  have hTe2 : ‖T boolE‖ ^ 2 ≤ (l * ‖boolE‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm boolE) 2
  rw [mul_pow, norm_sq_bool, norm_sq_bool] at hTe2
  simp only [hT, kernelOperator_bool_apply, boolE_apply] at hTe2
  simp only [boolSkewKernel, ContinuousMap.coe_mk] at hTe2
  norm_num at hTe2
  have hl32 : 3 / 2 < l := by nlinarith
  have key : v₀ false * ((2 * l - 3) * (2 * l + 1)) = 0 := by
    linear_combination 2 * (1 - 2 * l) * hf - 2 * ht
  have hb : v₀ false = 0 :=
    (mul_eq_zero.mp key).resolve_right (mul_pos (by linarith) (by linarith)).ne'
  have ha : v₀ true = 0 := by
    rw [hb] at hf
    linarith
  rw [ha, hb] at hn
  norm_num at hn

theorem not_groundState_without_symm :
    ¬ ∀ K : C(Bool × Bool, ℝ), (∀ x y, 0 < K (x, y)) →
      ∃ v₀ : Lp ℝ 2 boolUniform, ‖v₀‖ = 1 ∧
        ContinuousKernelCompact.kernelOperator boolUniform K v₀ =
          ‖ContinuousKernelCompact.kernelOperator boolUniform K‖ • v₀ ∧
        (∀ᵐ x ∂boolUniform, 0 < v₀ x) ∧
        (∀ w : Lp ℝ 2 boolUniform, ContinuousKernelCompact.kernelOperator boolUniform K w =
          ‖ContinuousKernelCompact.kernelOperator boolUniform K‖ • w → ∃ c : ℝ, w = c • v₀) ∧
        ∃ δ : ℝ, 0 ≤ δ ∧ δ < ‖ContinuousKernelCompact.kernelOperator boolUniform K‖ ∧
          ∀ w : Lp ℝ 2 boolUniform, ⟪v₀, w⟫_ℝ = 0 →
            ‖ContinuousKernelCompact.kernelOperator boolUniform K w‖ ≤ δ * ‖w‖ := by
  intro h
  obtain ⟨v₀, hv₁, hv, -⟩ := h boolSkewKernel boolSkewKernel_pos
  exact boolSkew_no_norm_eigenvector ⟨v₀, hv₁, hv⟩

end Controls

end PhysProof.Constructive.KernelTransferJentzsch

namespace PhysProof.Constructive.KernelTransferJentzsch

open MeasureTheory WilsonConfiguration
open TransferMatrixL2 (wilsonKineticAction continuous_wilsonKineticAction
  wilsonKineticAction_symm transferL2)

example : ∃ v₀ : RealSliceState (suHaar 2) 1, ‖v₀‖ = 1 ∧
    (∀ᵐ U ∂TransferMatrixL2.sliceMeasure (suHaar 2) 1, 0 < v₀ U) ∧
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < ‖realTransferL2 (suHaar 2) (-1) (wilsonKineticAction 2 1)
      (continuous_wilsonKineticAction 2 1)‖ := by
  obtain ⟨v₀, h1, -, hpos, -, δ, hδ0, hδ, -⟩ := realTransferL2_groundState (μ := suHaar 2) (-1)
    (wilsonKineticAction 2 1) (continuous_wilsonKineticAction 2 1)
    (wilsonKineticAction_symm 2 1)
  exact ⟨v₀, h1, hpos, δ, hδ0, hδ⟩

example : ∃ v₀ : RealSliceState (suHaar 2) 2, ‖v₀‖ = 1 ∧
    (∀ᵐ U ∂TransferMatrixL2.sliceMeasure (suHaar 2) 2, 0 < v₀ U) := by
  obtain ⟨v₀, h1, -, hpos, -⟩ :=
    wilsonTemporalGauge_realGroundState 2 2 (-1) (fun _ => 0) continuous_const
  exact ⟨v₀, h1, hpos⟩

example : IsCompactOperator (transferL2 (suHaar 2) 1 (wilsonKineticAction 2 2)
    (continuous_wilsonKineticAction 2 2)) :=
  transferL2_isCompactOperator 1 _ _

example : ∃ v₀ : Lp ℝ 2 (WilsonLinkHaar.halfMeasure 2 (0 : Fin 4)), ‖v₀‖ = 1 ∧
    (∀ᵐ X ∂WilsonLinkHaar.halfMeasure 2 (0 : Fin 4), 0 < v₀ X) := by
  obtain ⟨v₀, h1, -, hpos, -⟩ := realKernelOperator_groundState (N := 2) (0 : Fin 4) (-1)
  exact ⟨v₀, h1, hpos⟩

example : ∃ δ : ℝ, 0 ≤ δ ∧
    δ < ‖WilsonTransferL2Real.realTransfer (N := 2) (0 : Fin 4) zero_le_one‖ := by
  obtain ⟨-, -, -, -, -, δ, hδ0, hδ, -⟩ := wilsonGram_uniformGap (N := 2) (0 : Fin 4) zero_le_one
  exact ⟨δ, hδ0, hδ⟩

end PhysProof.Constructive.KernelTransferJentzsch

namespace PhysProof.Constructive.KernelTransferJentzsch

assert_no_sorry kernelOperator_groundState_of_pos
assert_no_sorry realTransferL2_groundState
assert_no_sorry transferL2_isCompactOperator
assert_no_sorry realKernelOperator_groundState
assert_no_sorry wilsonGram_uniformGap
assert_no_sorry wilsonTemporalGauge_realGroundState

assert_pure_kernel exists_pos_le_kernel_row
assert_pure_kernel integral_pos_of_nonneg_of_ne_zero
assert_pure_kernel integrable_kernel_mul
assert_pure_kernel kernel_integral_pos
assert_pure_kernel kernelOperator_isPositivityImproving_of_pos
assert_pure_kernel kernelOperator_ne_zero_of_pos
assert_pure_kernel kernelOperator_isSymmetric_of_symm
assert_pure_kernel kernelOperator_groundState_of_pos
assert_pure_kernel ofRealKernel
assert_pure_kernel ofRealKernel_apply
assert_pure_kernel kernelOp_eq_kernelOperator
assert_pure_kernel kernelOp_isCompactOperator
assert_pure_kernel RealSliceState
assert_pure_kernel realTransferL2
assert_pure_kernel realTransferL2_coeFn
assert_pure_kernel transferL2_eq_kernelOperator
assert_pure_kernel transferL2_isCompactOperator
assert_pure_kernel realTransferL2_isCompactOperator
assert_pure_kernel realTransferL2_isSymmetric
assert_pure_kernel realTransferL2_isPositivityImproving
assert_pure_kernel realTransferL2_ne_zero
assert_pure_kernel realTransferL2_groundState
assert_pure_kernel wilsonTemporalGauge_realGroundState
assert_pure_kernel wilsonTemporalGauge_transferL2_isCompactOperator
assert_pure_kernel realKernelOperator_groundState
assert_pure_kernel wilsonGram_uniformGap
assert_pure_kernel not_groundState_of_nonneg_kernel
assert_pure_kernel boolAnti_groundState
assert_pure_kernel boolSign_memLp
assert_pure_kernel boolAnti_not_nonneg
assert_pure_kernel boolUniform_singleton_ne_zero
assert_pure_kernel forall_of_ae_boolUniform
assert_pure_kernel boolSkewKernel
assert_pure_kernel boolSkewKernel_pos
assert_pure_kernel kernelOperator_bool_apply
assert_pure_kernel norm_sq_bool
assert_pure_kernel smul_apply_bool
assert_pure_kernel boolE_memLp
assert_pure_kernel boolE
assert_pure_kernel boolE_apply
assert_pure_kernel boolSkew_no_norm_eigenvector
assert_pure_kernel not_groundState_without_symm
assert_pure_kernel not_groundState_zero_measure

end PhysProof.Constructive.KernelTransferJentzsch
