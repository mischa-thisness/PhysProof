import PhysProof.Analysis.ContinuousKernelHilbertSchmidt
import PhysProof.Util.AssertPureKernel

/-! The trace of a product of two continuous-kernel operators — Formalizes the setting where let `X` be a compact space with its Borel σ-algebra and a finite measure `μ`. -/

noncomputable section

namespace PhysProof.ContinuousKernelTrace

open MeasureTheory Filter Topology PhysProof.ContinuousKernelCompact
  PhysProof.ContinuousKernelHilbertSchmidt
open scoped InnerProductSpace ENNReal

variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable (μ : Measure X) [IsFiniteMeasure μ]

theorem integral_kernel_eq_applyFn (M : C(X × X, 𝕜)) (x : X) :
    ∫ y, M (x, y) ∂μ = applyFn μ M (incl 𝕜 μ 1) x := by
  rw [applyFn_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (E := 𝕜) (p := 2) μ (𝕜 := 𝕜) (1 : C(X, 𝕜))]
    with y hy
  rw [hy]
  simp

theorem continuous_integral_kernel (M : C(X × X, 𝕜)) :
    Continuous fun x => ∫ y, M (x, y) ∂μ := by
  simp_rw [integral_kernel_eq_applyFn]
  exact continuous_applyFn μ M _

omit [BorelSpace X] in
theorem integrable_kernel_section [OpensMeasurableSpace X] (M : C(X × X, 𝕜)) (x : X) :
    Integrable (fun y => M (x, y)) μ :=
  (M.continuous.comp (Continuous.prodMk_right x)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem integrable_integral_kernel (M : C(X × X, 𝕜)) :
    Integrable (fun x => ∫ y, M (x, y) ∂μ) μ :=
  (continuous_integral_kernel μ M).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def iteratedIntegral : C(X × X, 𝕜) →ₗ[𝕜] 𝕜 where
  toFun M := ∫ x, ∫ y, M (x, y) ∂μ ∂μ
  map_add' M N := by
    simp only [ContinuousMap.add_apply]
    rw [← integral_add (integrable_integral_kernel μ M) (integrable_integral_kernel μ N)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact integral_add (integrable_kernel_section μ M x) (integrable_kernel_section μ N x)
  map_smul' c M := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact integral_const_mul c _

theorem iteratedIntegral_apply (M : C(X × X, 𝕜)) :
    iteratedIntegral μ M = ∫ x, ∫ y, M (x, y) ∂μ ∂μ := rfl

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
variable (𝕜) in
def normSqKernel (M : C(X × X, 𝕜)) : C(X × X, 𝕜) :=
  ⟨fun p => ((‖M p‖ ^ 2 : ℝ) : 𝕜), RCLike.continuous_ofReal.comp (M.continuous.norm.pow 2)⟩

theorem iteratedIntegral_normSqKernel (M : C(X × X, 𝕜)) :
    iteratedIntegral μ (normSqKernel 𝕜 M) = ((∫ x, ∫ y, ‖M (x, y)‖ ^ 2 ∂μ ∂μ : ℝ) : 𝕜) := by
  rw [iteratedIntegral_apply, ← integral_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← integral_ofReal]
  rfl

theorem hasSum_inner_of_hasSum_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {ι : Type*} {u v : ι → E} {a₁ a₂ a₃ a₄ : ℝ}
    (h₁ : HasSum (fun i => ‖u i + v i‖ ^ 2) a₁) (h₂ : HasSum (fun i => ‖u i - v i‖ ^ 2) a₂)
    (h₃ : HasSum (fun i => ‖u i - (RCLike.I : 𝕜) • v i‖ ^ 2) a₃)
    (h₄ : HasSum (fun i => ‖u i + (RCLike.I : 𝕜) • v i‖ ^ 2) a₄) :
    HasSum (fun i => ⟪u i, v i⟫_𝕜)
      (((a₁ : 𝕜) - a₂ + ((a₃ : 𝕜) - a₄) * RCLike.I) / 4) := by
  have c₁ := (RCLike.hasSum_ofReal (𝕜 := 𝕜)).2 h₁
  have c₂ := (RCLike.hasSum_ofReal (𝕜 := 𝕜)).2 h₂
  have c₃ := (RCLike.hasSum_ofReal (𝕜 := 𝕜)).2 h₃
  have c₄ := (RCLike.hasSum_ofReal (𝕜 := 𝕜)).2 h₄
  have := (((c₁.sub c₂).add ((c₃.sub c₄).mul_right RCLike.I)).div_const 4)
  convert this using 1
  funext i
  rw [inner_eq_sum_norm_sq_div_four]
  push_cast
  ring

theorem kernelOperator_sub (K L : C(X × X, 𝕜)) :
    kernelOperator μ (K - L) = kernelOperator μ K - kernelOperator μ L :=
  (kernelOperatorCLM μ).map_sub K L

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem star_mul_eq_polarization (K L : C(X × X, 𝕜)) :
    star K * L = (4 : 𝕜)⁻¹ • ((normSqKernel 𝕜 (K + L) - normSqKernel 𝕜 (K - L)) +
      (RCLike.I : 𝕜) • (normSqKernel 𝕜 (K - (RCLike.I : 𝕜) • L) -
        normSqKernel 𝕜 (K + (RCLike.I : 𝕜) • L))) := by
  ext p
  have h := inner_eq_sum_norm_sq_div_four (𝕜 := 𝕜) (K p) (L p)
  rw [RCLike.inner_apply'] at h
  simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, ContinuousMap.smul_apply,
    ContinuousMap.add_apply, ContinuousMap.sub_apply, normSqKernel, ContinuousMap.coe_mk,
    smul_eq_mul, RCLike.star_def]
  rw [h]
  push_cast
  ring_nf

section Basis

variable {ι : Type*} (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 μ))

theorem hasSum_inner_kernelOperator_kernelOperator (K L : C(X × X, 𝕜)) :
    HasSum (fun i => ⟪kernelOperator μ K (b i), kernelOperator μ L (b i)⟫_𝕜)
      (∫ x, ∫ y, starRingEnd 𝕜 (K (x, y)) * L (x, y) ∂μ ∂μ) := by
  have h₁ := hasSum_norm_sq_kernelOperator_eq_integral_kernel μ b (K + L)
  have h₂ := hasSum_norm_sq_kernelOperator_eq_integral_kernel μ b (K - L)
  have h₃ := hasSum_norm_sq_kernelOperator_eq_integral_kernel μ b (K - (RCLike.I : 𝕜) • L)
  have h₄ := hasSum_norm_sq_kernelOperator_eq_integral_kernel μ b (K + (RCLike.I : 𝕜) • L)
  simp only [kernelOperator_add, kernelOperator_sub, kernelOperator_smul,
    add_apply, sub_apply, smul_apply] at h₁ h₂ h₃ h₄
  convert hasSum_inner_of_hasSum_norm_sq h₁ h₂ h₃ h₄ using 1
  have e : (∫ x, ∫ y, starRingEnd 𝕜 (K (x, y)) * L (x, y) ∂μ ∂μ) =
      iteratedIntegral μ (star K * L) := rfl
  rw [e, star_mul_eq_polarization, map_smul, map_add, map_sub, map_smul, map_sub,
    iteratedIntegral_normSqKernel, iteratedIntegral_normSqKernel, iteratedIntegral_normSqKernel,
    iteratedIntegral_normSqKernel, smul_eq_mul, smul_eq_mul]
  simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    smul_eq_mul]
  simp_rw [show ∀ x y, ‖K (x, y) - RCLike.I * L (x, y)‖ ^ 2 =
      ‖-(RCLike.I * L (x, y)) + K (x, y)‖ ^ 2 from fun x y => by congr 1; ring,
    show ∀ x y, ‖K (x, y) + RCLike.I * L (x, y)‖ ^ 2 =
      ‖RCLike.I * L (x, y) + K (x, y)‖ ^ 2 from fun x y => by congr 1; ring]
  ring

theorem tsum_inner_kernelOperator_kernelOperator_eq (K L : C(X × X, 𝕜)) {κ : Type*}
    (b' : HilbertBasis κ 𝕜 (Lp 𝕜 2 μ)) :
    ∑' i, ⟪kernelOperator μ K (b i), kernelOperator μ L (b i)⟫_𝕜 =
      ∑' j, ⟪kernelOperator μ K (b' j), kernelOperator μ L (b' j)⟫_𝕜 := by
  rw [(hasSum_inner_kernelOperator_kernelOperator μ b K L).tsum_eq,
    (hasSum_inner_kernelOperator_kernelOperator μ b' K L).tsum_eq]

end Basis

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
def kernelAdjoint (K : C(X × X, 𝕜)) : C(X × X, 𝕜) := (star K).comp ContinuousMap.prodSwap

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
@[simp] theorem kernelAdjoint_apply (K : C(X × X, 𝕜)) (x y : X) :
    kernelAdjoint K (x, y) = starRingEnd 𝕜 (K (y, x)) := rfl

def col (L : C(X × X, 𝕜)) (z : X) : Lp 𝕜 2 μ :=
  incl 𝕜 μ ((L.comp ContinuousMap.prodSwap).curry z)

theorem row_kernelAdjoint (L : C(X × X, 𝕜)) (z : X) :
    row μ (kernelAdjoint L) z = col μ L z := by
  unfold row col
  congr 1
  ext y
  simp [ContinuousMap.curry_apply, kernelAdjoint]

theorem continuous_col (L : C(X × X, 𝕜)) : Continuous (col μ L) := by
  have h : col μ L = row μ (kernelAdjoint L) := funext fun z => (row_kernelAdjoint μ L z).symm
  rw [h]
  exact continuous_row μ _

def convKernel (K L : C(X × X, 𝕜)) : C(X × X, 𝕜) :=
  ⟨fun p => ⟪row μ K p.1, col μ L p.2⟫_𝕜,
    ((continuous_row μ K).comp continuous_fst).inner ((continuous_col μ L).comp continuous_snd)⟩

theorem convKernel_apply (K L : C(X × X, 𝕜)) (x z : X) :
    convKernel μ K L (x, z) = ∫ y, K (x, y) * L (y, z) ∂μ := by
  change applyFn μ K (col μ L z) x = _
  rw [applyFn_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (E := 𝕜) (p := 2) μ (𝕜 := 𝕜)
    ((L.comp ContinuousMap.prodSwap).curry z)] with y hy
  simp only [col]
  rw [hy]
  simp [ContinuousMap.curry_apply]

theorem row_convKernel (K L : C(X × X, 𝕜)) (x : X) :
    row μ (convKernel μ K L) x = kernelOperator μ (kernelAdjoint L) (row μ K x) := by
  change incl 𝕜 μ _ = incl 𝕜 μ (toCont μ (kernelAdjoint L) (row μ K x))
  congr 1
  ext z
  change starRingEnd 𝕜 ⟪row μ K x, col μ L z⟫_𝕜 = ⟪row μ (kernelAdjoint L) z, row μ K x⟫_𝕜
  rw [row_kernelAdjoint, inner_conj_symm]

section SecondCountable

variable [SecondCountableTopology X]

theorem kernelOperator_adjoint (K : C(X × X, 𝕜)) :
    ContinuousLinearMap.adjoint (kernelOperator μ K) = kernelOperator μ (kernelAdjoint K) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro f g
  rw [← inner_conj_symm, inner_kernelOperator_eq_integral, inner_kernelOperator_eq_integral,
    ← integral_conj, ← integral_prod_swap]
  apply integral_congr_ae
  exact Eventually.of_forall fun p => by
    obtain ⟨x, y⟩ := p
    simp only [Prod.swap_prod_mk, kernelAdjoint_apply, map_mul, RCLike.conj_conj]
    ring

theorem kernelOperator_comp (K L : C(X × X, 𝕜)) :
    (kernelOperator μ K).comp (kernelOperator μ L) = kernelOperator μ (convKernel μ K L) := by
  ext1 f
  change incl 𝕜 μ (toCont μ K (kernelOperator μ L f)) =
    incl 𝕜 μ (toCont μ (convKernel μ K L) f)
  congr 1
  ext x
  change ⟪row μ K x, kernelOperator μ L f⟫_𝕜 = ⟪row μ (convKernel μ K L) x, f⟫_𝕜
  rw [row_convKernel, ← kernelOperator_adjoint, ContinuousLinearMap.adjoint_inner_left]

theorem integrable_kernel_prod (M : C(X × X, 𝕜)) : Integrable (fun p => M p) (μ.prod μ) :=
  M.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integral_integral_swap_kernel (M : C(X × X, 𝕜)) :
    ∫ x, ∫ y, M (x, y) ∂μ ∂μ = ∫ x, ∫ y, M (y, x) ∂μ ∂μ :=
  integral_integral_swap (f := fun x y => M (x, y)) (integrable_kernel_prod μ M)

end SecondCountable

section Trace

variable [SecondCountableTopology X] {ι : Type*} (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 μ))

theorem hasSum_trace_kernelOperator_comp (K L : C(X × X, 𝕜)) :
    HasSum (fun i => ⟪b i, kernelOperator μ K (kernelOperator μ L (b i))⟫_𝕜)
      (∫ x, ∫ y, K (x, y) * L (y, x) ∂μ ∂μ) := by
  have h := hasSum_inner_kernelOperator_kernelOperator μ b (kernelAdjoint K) L
  simp_rw [← kernelOperator_adjoint, ContinuousLinearMap.adjoint_inner_left] at h
  convert h using 1
  have hs := integral_integral_swap_kernel μ (K * L.comp ContinuousMap.prodSwap)
  simp only [ContinuousMap.mul_apply, ContinuousMap.comp_apply,
    ContinuousMap.prodSwap_apply] at hs
  rw [hs]
  simp only [kernelAdjoint_apply, RCLike.conj_conj]

theorem hasSum_trace_kernelOperator_comp_convKernel (K L : C(X × X, 𝕜)) :
    HasSum (fun i => ⟪b i, kernelOperator μ K (kernelOperator μ L (b i))⟫_𝕜)
      (∫ x, convKernel μ K L (x, x) ∂μ) := by
  simp_rw [convKernel_apply]
  exact hasSum_trace_kernelOperator_comp μ b K L

theorem hasSum_trace_kernelOperator_convKernel (K L : C(X × X, 𝕜)) :
    HasSum (fun i => ⟪b i, kernelOperator μ (convKernel μ K L) (b i)⟫_𝕜)
      (∫ x, convKernel μ K L (x, x) ∂μ) := by
  simp_rw [← kernelOperator_comp]
  exact hasSum_trace_kernelOperator_comp_convKernel μ b K L

theorem tsum_trace_kernelOperator_comp_eq (K L : C(X × X, 𝕜)) {κ : Type*}
    (b' : HilbertBasis κ 𝕜 (Lp 𝕜 2 μ)) :
    ∑' i, ⟪b i, kernelOperator μ K (kernelOperator μ L (b i))⟫_𝕜 =
      ∑' j, ⟪b' j, kernelOperator μ K (kernelOperator μ L (b' j))⟫_𝕜 := by
  rw [(hasSum_trace_kernelOperator_comp μ b K L).tsum_eq,
    (hasSum_trace_kernelOperator_comp μ b' K L).tsum_eq]

omit [SecondCountableTopology X] in
theorem integral_convKernel_diag_comm [SecondCountableTopology X] (K L : C(X × X, 𝕜)) :
    ∫ x, convKernel μ K L (x, x) ∂μ = ∫ x, convKernel μ L K (x, x) ∂μ := by
  simp_rw [convKernel_apply]
  have hs := integral_integral_swap_kernel μ (K * L.comp ContinuousMap.prodSwap)
  simp only [ContinuousMap.mul_apply, ContinuousMap.comp_apply,
    ContinuousMap.prodSwap_apply] at hs
  rw [hs]
  simp_rw [mul_comm]

theorem hasSum_trace_kernelOperator_comp_comm (K L : C(X × X, 𝕜)) :
    HasSum (fun i => ⟪b i, kernelOperator μ L (kernelOperator μ K (b i))⟫_𝕜)
      (∫ x, convKernel μ K L (x, x) ∂μ) := by
  rw [integral_convKernel_diag_comm]
  exact hasSum_trace_kernelOperator_comp_convKernel μ b L K

end Trace

def iterKernel (K : C(X × X, 𝕜)) : ℕ → C(X × X, 𝕜)
  | 0 => K
  | n + 1 => convKernel μ K (iterKernel K n)

theorem iterKernel_zero (K : C(X × X, 𝕜)) : iterKernel μ K 0 = K := rfl

theorem iterKernel_succ (K : C(X × X, 𝕜)) (n : ℕ) :
    iterKernel μ K (n + 1) = convKernel μ K (iterKernel μ K n) := rfl

section Powers

variable [SecondCountableTopology X]

theorem kernelOperator_iterKernel (K : C(X × X, 𝕜)) (n : ℕ) :
    kernelOperator μ (iterKernel μ K n) = kernelOperator μ K ^ (n + 1) := by
  induction n with
  | zero => simp [iterKernel_zero]
  | succ n ih =>
    rw [iterKernel_succ, ← kernelOperator_comp, ih, pow_succ' _ (n + 1)]
    rfl

variable {ι : Type*} (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 μ))

theorem hasSum_trace_kernelOperator_pow (K : C(X × X, 𝕜)) (n : ℕ) :
    HasSum (fun i => ⟪b i, (kernelOperator μ K ^ (n + 2)) (b i)⟫_𝕜)
      (∫ x, iterKernel μ K (n + 1) (x, x) ∂μ) := by
  rw [pow_succ', ← kernelOperator_iterKernel, iterKernel_succ]
  exact hasSum_trace_kernelOperator_comp_convKernel μ b K (iterKernel μ K n)

theorem hasSum_trace_kernelOperator_pow' (K : C(X × X, 𝕜)) {m : ℕ} (hm : 2 ≤ m) :
    HasSum (fun i => ⟪b i, (kernelOperator μ K ^ m) (b i)⟫_𝕜)
      (∫ x, iterKernel μ K (m - 1) (x, x) ∂μ) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  exact hasSum_trace_kernelOperator_pow μ b K n

end Powers

end PhysProof.ContinuousKernelTrace

namespace PhysProof.ContinuousKernelTrace

open MeasureTheory PhysProof.ContinuousKernelCompact PhysProof.ContinuousKernelHilbertSchmidt
  AddCircle
open scoped InnerProductSpace

example (K L : C(unitInterval × unitInterval, ℂ)) {ι : Type*}
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (volume : Measure unitInterval))) :
    HasSum (fun i => ⟪b i, kernelOperator volume K (kernelOperator volume L (b i))⟫_ℂ)
      (∫ x, ∫ y, K (x, y) * L (y, x)) :=
  hasSum_trace_kernelOperator_comp _ b K L

example (K : C(unitInterval × unitInterval, ℝ)) {ι : Type*}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure unitInterval))) :
    HasSum (fun i => ⟪b i, (kernelOperator volume K ^ 3) (b i)⟫_ℝ)
      (∫ x, iterKernel volume K 2 (x, x)) :=
  hasSum_trace_kernelOperator_pow' _ b K (by norm_num)

example (K L : C(Indiscrete2 × Indiscrete2, ℂ)) {ι : Type*}
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (Measure.dirac (⟨true⟩ : Indiscrete2)))) :
    HasSum (fun i => ⟪kernelOperator (Measure.dirac (⟨true⟩ : Indiscrete2)) K (b i),
        kernelOperator (Measure.dirac (⟨true⟩ : Indiscrete2)) L (b i)⟫_ℂ)
      (∫ x, ∫ y, starRingEnd ℂ (K (x, y)) * L (x, y) ∂Measure.dirac ⟨true⟩
        ∂Measure.dirac ⟨true⟩) :=
  hasSum_inner_kernelOperator_kernelOperator _ b K L

theorem convKernel_one_one_of_prob {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    convKernel μ (1 : C(X × X, ℂ)) 1 = 1 := by
  ext ⟨x, z⟩
  rw [convKernel_apply]
  simp [probReal_univ]

theorem kernelOperator_one_comp_one_circle {T : ℝ} [Fact (0 < T)] :
    (kernelOperator haarAddCircle (1 : C(AddCircle T × AddCircle T, ℂ))).comp
      (kernelOperator haarAddCircle 1) = kernelOperator haarAddCircle 1 := by
  rw [kernelOperator_comp, convKernel_one_one_of_prob]

theorem hasSum_trace_kernelOperator_one_one_circle {T : ℝ} [Fact (0 < T)] {ι : Type*}
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (haarAddCircle (T := T)))) :
    HasSum (fun i => ⟪b i, kernelOperator haarAddCircle (1 : C(AddCircle T × AddCircle T, ℂ))
      (kernelOperator haarAddCircle 1 (b i))⟫_ℂ) 1 := by
  have h := hasSum_trace_kernelOperator_comp haarAddCircle b
    (1 : C(AddCircle T × AddCircle T, ℂ)) 1
  simpa [probReal_univ] using h

def swapKernel : C(Fin 2 × Fin 2, ℂ) :=
  ⟨fun p => if p.1 = p.2 then 0 else 1, continuous_of_discreteTopology⟩

theorem hasSum_trace_swapKernel {ι : Type*}
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (Measure.count : Measure (Fin 2)))) :
    HasSum (fun i => ⟪b i, kernelOperator Measure.count swapKernel
      (kernelOperator Measure.count swapKernel (b i))⟫_ℂ) 2 := by
  have h := hasSum_trace_kernelOperator_comp (Measure.count : Measure (Fin 2)) b
    swapKernel swapKernel
  convert h using 1
  simp [swapKernel, integral_count, Fin.sum_univ_two]
  norm_num

theorem not_hasSum_inner_kernelOperator_noConj {ι : Type*}
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (Measure.dirac ()))) :
    ¬ HasSum (fun i =>
        ⟪kernelOperator (Measure.dirac ()) (ContinuousMap.const (Unit × Unit) Complex.I) (b i),
          kernelOperator (Measure.dirac ()) (ContinuousMap.const (Unit × Unit) Complex.I)
            (b i)⟫_ℂ)
      (∫ x, ∫ y, ContinuousMap.const (Unit × Unit) Complex.I (x, y) *
        ContinuousMap.const (Unit × Unit) Complex.I (x, y)
          ∂Measure.dirac () ∂Measure.dirac ()) := by
  intro h
  have h' := hasSum_inner_kernelOperator_kernelOperator (Measure.dirac ()) b
    (ContinuousMap.const (Unit × Unit) Complex.I) (ContinuousMap.const (Unit × Unit) Complex.I)
  have := h.unique h'
  simp at this
  norm_num at this

def unit01 : C(Fin 2 × Fin 2, ℂ) :=
  ⟨fun p => if p = (0, 1) then 1 else 0, continuous_of_discreteTopology⟩

def unit10 : C(Fin 2 × Fin 2, ℂ) :=
  ⟨fun p => if p = (1, 0) then 1 else 0, continuous_of_discreteTopology⟩

theorem convKernel_unit01_self :
    convKernel (Measure.count : Measure (Fin 2)) unit01 unit01 = 0 := by
  ext ⟨x, z⟩
  rw [convKernel_apply]
  fin_cases x <;> fin_cases z <;> simp [unit01, integral_count]

theorem kernelOperator_unit01_comp_self :
    (kernelOperator (Measure.count : Measure (Fin 2)) unit01).comp
      (kernelOperator Measure.count unit01) = 0 := by
  rw [kernelOperator_comp, convKernel_unit01_self, kernelOperator_zero]

theorem not_hasSum_trace_kernelOperator_noTranspose {ι : Type*}
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (Measure.count : Measure (Fin 2)))) :
    ¬ HasSum (fun i => ⟪b i, kernelOperator Measure.count unit01
        (kernelOperator Measure.count unit01 (b i))⟫_ℂ)
      (∫ x, ∫ y, unit01 (x, y) * unit01 (x, y) ∂Measure.count ∂Measure.count) := by
  intro h
  have h' := hasSum_trace_kernelOperator_comp (Measure.count : Measure (Fin 2)) b unit01 unit01
  have := h.unique h'
  simp [unit01, integral_count, Fin.sum_univ_two] at this

theorem convKernel_ne_comm :
    convKernel (Measure.count : Measure (Fin 2)) unit01 unit10 ≠
      convKernel Measure.count unit10 unit01 := by
  intro h
  have h1 := congrArg (fun M : C(Fin 2 × Fin 2, ℂ) => M (0, 0)) h
  simp only [convKernel_apply] at h1
  simp [unit01, unit10, integral_count] at h1

theorem kernelOperator_comp_ne_comm :
    (kernelOperator (Measure.count : Measure (Fin 2)) unit01).comp
        (kernelOperator Measure.count unit10) ≠
      (kernelOperator Measure.count unit10).comp (kernelOperator Measure.count unit01) := by
  intro h
  rw [kernelOperator_comp, kernelOperator_comp] at h
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (Measure.count : Measure (Fin 2)))
  have h1 := hasSum_inner_kernelOperator_kernelOperator (Measure.count : Measure (Fin 2)) b
    (convKernel Measure.count unit01 unit10) (convKernel Measure.count unit01 unit10)
  have h2 := hasSum_inner_kernelOperator_kernelOperator (Measure.count : Measure (Fin 2)) b
    (convKernel Measure.count unit01 unit10) (convKernel Measure.count unit10 unit01)
  rw [← h] at h2
  have := h1.unique h2
  simp only [convKernel_apply] at this
  simp [unit01, unit10, integral_count, Fin.sum_univ_two] at this

end PhysProof.ContinuousKernelTrace

namespace PhysProof.ContinuousKernelTrace

assert_pure_kernel integral_kernel_eq_applyFn
assert_pure_kernel iteratedIntegral_apply
assert_pure_kernel normSqKernel
assert_pure_kernel kernelAdjoint
assert_pure_kernel kernelAdjoint_apply
assert_pure_kernel col
assert_pure_kernel iterKernel_zero
assert_pure_kernel iterKernel_succ
assert_pure_kernel swapKernel
assert_pure_kernel unit01
assert_pure_kernel unit10
assert_pure_kernel continuous_integral_kernel
assert_pure_kernel integrable_kernel_section
assert_pure_kernel integrable_integral_kernel
assert_pure_kernel iteratedIntegral
assert_pure_kernel iteratedIntegral_normSqKernel
assert_pure_kernel hasSum_inner_of_hasSum_norm_sq
assert_pure_kernel kernelOperator_sub
assert_pure_kernel star_mul_eq_polarization
assert_pure_kernel hasSum_inner_kernelOperator_kernelOperator
assert_pure_kernel tsum_inner_kernelOperator_kernelOperator_eq
assert_pure_kernel row_kernelAdjoint
assert_pure_kernel continuous_col
assert_pure_kernel convKernel
assert_pure_kernel convKernel_apply
assert_pure_kernel row_convKernel
assert_pure_kernel kernelOperator_adjoint
assert_pure_kernel kernelOperator_comp
assert_pure_kernel integrable_kernel_prod
assert_pure_kernel integral_integral_swap_kernel
assert_pure_kernel hasSum_trace_kernelOperator_comp
assert_pure_kernel hasSum_trace_kernelOperator_comp_convKernel
assert_pure_kernel hasSum_trace_kernelOperator_convKernel
assert_pure_kernel tsum_trace_kernelOperator_comp_eq
assert_pure_kernel integral_convKernel_diag_comm
assert_pure_kernel hasSum_trace_kernelOperator_comp_comm
assert_pure_kernel iterKernel
assert_pure_kernel kernelOperator_iterKernel
assert_pure_kernel hasSum_trace_kernelOperator_pow
assert_pure_kernel hasSum_trace_kernelOperator_pow'
assert_pure_kernel convKernel_one_one_of_prob
assert_pure_kernel kernelOperator_one_comp_one_circle
assert_pure_kernel hasSum_trace_kernelOperator_one_one_circle
assert_pure_kernel hasSum_trace_swapKernel
assert_pure_kernel not_hasSum_inner_kernelOperator_noConj
assert_pure_kernel not_hasSum_trace_kernelOperator_noTranspose
assert_pure_kernel convKernel_ne_comm
assert_pure_kernel convKernel_unit01_self
assert_pure_kernel kernelOperator_unit01_comp_self
assert_pure_kernel kernelOperator_comp_ne_comm

end PhysProof.ContinuousKernelTrace
