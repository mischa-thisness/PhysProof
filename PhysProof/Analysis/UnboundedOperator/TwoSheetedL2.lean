import PhysProof.Analysis.UnboundedOperator.AntiunitaryConjugation
import PhysProof.Analysis.UnboundedOperator.PhaseMultiplicationOnL2
import PhysProof.Util.AssertPureKernel

/-! Square-Integrable Functions On Two Sheets — L² over two copies of a measure space splits into two slices, and an operator on one sheet acts on both. -/

noncomputable section
open MeasureTheory

namespace PhysProof.TwoSheetedL2

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

def sheet (b : Bool) (x : α) : α × Bool := (x, b)

theorem sheet_embedding (b : Bool) : MeasurableEmbedding (sheet (α := α) b) :=
  measurableEmbedding_prod_mk_right b

def doubled : Measure (α × Bool) := μ.map (sheet true) + μ.map (sheet false)

theorem sigmaFinite_doubled [SigmaFinite μ] : SigmaFinite (doubled μ) := by
  have h1 : SigmaFinite (μ.map (sheet true)) := (sheet_embedding true).sigmaFinite_map
  have h2 : SigmaFinite (μ.map (sheet false)) := (sheet_embedding false).sigmaFinite_map
  unfold doubled
  infer_instance

theorem ae_doubled {P : α × Bool → Prop} :
    (∀ᵐ q ∂doubled μ, P q) ↔ ∀ b, ∀ᵐ x ∂μ, P (sheet b x) := by
  unfold doubled
  rw [ae_add_measure_iff, (sheet_embedding true).ae_map_iff, (sheet_embedding false).ae_map_iff]
  exact ⟨fun h b => by cases b; exacts [h.2, h.1], fun h => ⟨h true, h false⟩⟩

theorem memLp_doubled {F : α × Bool → ℂ} :
    MemLp F 2 (doubled μ) ↔ ∀ b, MemLp (F ∘ sheet b) 2 μ := by
  unfold doubled
  rw [memLp_add_measure, (sheet_embedding true).memLp_map_measure_iff,
    (sheet_embedding false).memLp_map_measure_iff]
  exact ⟨fun h b => by cases b; exacts [h.2, h.1], fun h => ⟨h true, h false⟩⟩

theorem integral_doubled {F : α × Bool → ℂ} (hF : Integrable F (doubled μ)) :
    ∫ q, F q ∂doubled μ = ∫ x, F (sheet true x) ∂μ + ∫ x, F (sheet false x) ∂μ := by
  unfold doubled at hF ⊢
  have h := integrable_add_measure.mp hF
  rw [integral_add_measure h.1 h.2, (sheet_embedding true).integral_map,
    (sheet_embedding false).integral_map]

def slice (b : Bool) (F : Lp ℂ 2 (doubled μ)) : Lp ℂ 2 μ :=
  ((memLp_doubled μ).mp (Lp.memLp F) b).toLp (⇑F ∘ sheet b)

theorem slice_coeFn (b : Bool) (F : Lp ℂ 2 (doubled μ)) :
    slice μ b F =ᵐ[μ] fun x => F (sheet b x) :=
  MemLp.coeFn_toLp ((memLp_doubled μ).mp (Lp.memLp F) b)

theorem memLp_glue (u : Bool → Lp ℂ 2 μ) :
    MemLp (fun q : α × Bool => u q.2 q.1) 2 (doubled μ) :=
  (memLp_doubled μ).mpr fun b => Lp.memLp (u b)

def glue (u : Bool → Lp ℂ 2 μ) : Lp ℂ 2 (doubled μ) :=
  (memLp_glue μ u).toLp fun q : α × Bool => u q.2 q.1

theorem glue_coeFn (u : Bool → Lp ℂ 2 μ) :
    glue μ u =ᵐ[doubled μ] fun q => u q.2 q.1 :=
  MemLp.coeFn_toLp (memLp_glue μ u)

theorem slice_glue (b : Bool) (u : Bool → Lp ℂ 2 μ) : slice μ b (glue μ u) = u b := by
  refine Lp.ext ?_
  have h := (ae_doubled μ).mp (glue_coeFn μ u) b
  filter_upwards [slice_coeFn μ b (glue μ u), h] with x h1 h2
  rw [h1]
  exact h2

theorem ext_slice {F G : Lp ℂ 2 (doubled μ)} (h : ∀ b, slice μ b F = slice μ b G) : F = G := by
  have hae : ∀ᵐ q ∂doubled μ, F q = G q := by
    refine (ae_doubled μ).mpr fun b => ?_
    filter_upwards [slice_coeFn μ b F, slice_coeFn μ b G] with x h1 h2
    rw [← h1, ← h2, h b]
  exact Lp.ext hae

theorem slice_add (b : Bool) (F G : Lp ℂ 2 (doubled μ)) :
    slice μ b (F + G) = slice μ b F + slice μ b G := by
  refine Lp.ext ?_
  have h := (ae_doubled μ).mp (Lp.coeFn_add F G) b
  filter_upwards [slice_coeFn μ b (F + G), slice_coeFn μ b F, slice_coeFn μ b G, h,
    Lp.coeFn_add (slice μ b F) (slice μ b G)] with x h1 h2 h3 h4 h5
  rw [h1, h5, Pi.add_apply, h2, h3]
  exact h4

theorem slice_smul (b : Bool) (c : ℂ) (F : Lp ℂ 2 (doubled μ)) :
    slice μ b (c • F) = c • slice μ b F := by
  refine Lp.ext ?_
  have h := (ae_doubled μ).mp (Lp.coeFn_smul c F) b
  filter_upwards [slice_coeFn μ b (c • F), slice_coeFn μ b F, h,
    Lp.coeFn_smul c (slice μ b F)] with x h1 h2 h3 h4
  rw [h1, h4, Pi.smul_apply, h2]
  exact h3

theorem inner_eq (F G : Lp ℂ 2 (doubled μ)) :
    (inner ℂ F G : ℂ) = ∑ b, inner ℂ (slice μ b F) (slice μ b G) := by
  rw [Fintype.sum_bool, L2.inner_def, L2.inner_def, L2.inner_def,
    integral_doubled μ (L2.integrable_inner F G)]
  refine congrArg₂ (· + ·) (integral_congr_ae ?_) (integral_congr_ae ?_)
  · filter_upwards [slice_coeFn μ true F, slice_coeFn μ true G] with x h1 h2
    exact congrArg₂ (fun y z : ℂ => (inner ℂ y z : ℂ)) h1.symm h2.symm
  · filter_upwards [slice_coeFn μ false F, slice_coeFn μ false G] with x h1 h2
    exact congrArg₂ (fun y z : ℂ => (inner ℂ y z : ℂ)) h1.symm h2.symm

def double (T : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ) :
    Lp ℂ 2 (doubled μ) →ₗᵢ[ℂ] Lp ℂ 2 (doubled μ) :=
  LinearMap.isometryOfInner
    { toFun := fun F => glue μ fun b => T (slice μ b F)
      map_add' := fun F G => ext_slice μ fun b => by
        simp only [slice_add, slice_glue, map_add]
      map_smul' := fun c F => ext_slice μ fun b => by
        simp only [slice_smul, slice_glue, map_smul, RingHom.id_apply] }
    fun F G => by
      show (inner ℂ (glue μ fun b => T (slice μ b F)) (glue μ fun b => T (slice μ b G)) : ℂ) =
        inner ℂ F G
      rw [inner_eq, inner_eq μ F G]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [slice_glue, slice_glue]
      exact T.inner_map_map _ _

theorem slice_double (T : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ) (b : Bool) (F : Lp ℂ 2 (doubled μ)) :
    slice μ b (double μ T F) = T (slice μ b F) :=
  slice_glue μ b fun c => T (slice μ c F)

theorem double_comp (S T : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ) :
    double μ (S.comp T) = (double μ S).comp (double μ T) :=
  LinearIsometry.ext fun F => ext_slice μ fun b =>
    (slice_double μ (S.comp T) b F).trans
      ((slice_double μ S b (double μ T F)).trans
        (congrArg (fun z => S z) (slice_double μ T b F))).symm

theorem double_id : double μ LinearIsometry.id = LinearIsometry.id :=
  LinearIsometry.ext fun F => ext_slice μ fun b => slice_double μ _ b F

def doubleInvolution (C : AntiunitaryInvolution (Lp ℂ 2 μ)) :
    AntiunitaryInvolution (Lp ℂ 2 (doubled μ)) where
  toFun F := glue μ fun b => C.toFun (slice μ b F)
  antilinear c d F G := ext_slice μ fun b => by
    simp only [slice_add, slice_smul, slice_glue, C.antilinear]
  antiunitary F G := by
    show (inner ℂ (glue μ fun b => C.toFun (slice μ b F))
      (glue μ fun b => C.toFun (slice μ b G)) : ℂ) = inner ℂ G F
    rw [inner_eq, inner_eq μ G F]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [slice_glue, slice_glue]
    exact C.antiunitary _ _
  involution F := ext_slice μ fun b => by simp only [slice_glue, C.involution]

theorem slice_doubleInvolution (C : AntiunitaryInvolution (Lp ℂ 2 μ)) (b : Bool)
    (F : Lp ℂ 2 (doubled μ)) :
    slice μ b ((doubleInvolution μ C).toFun F) = C.toFun (slice μ b F) :=
  slice_glue μ b fun c => C.toFun (slice μ c F)

def single (b : Bool) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 (doubled μ) :=
  LinearMap.isometryOfInner
    { toFun := fun u => glue μ fun c => if c = b then u else 0
      map_add' := fun u v => ext_slice μ fun c => by
        simp only [slice_add, slice_glue]
        by_cases h : c = b <;> simp [h]
      map_smul' := fun r u => ext_slice μ fun c => by
        simp only [slice_smul, slice_glue, RingHom.id_apply]
        by_cases h : c = b <;> simp [h] }
    fun u v => by
      show (inner ℂ (glue μ fun c => if c = b then u else 0)
        (glue μ fun c => if c = b then v else 0) : ℂ) = inner ℂ u v
      rw [inner_eq, Fintype.sum_eq_single b]
      · rw [slice_glue, slice_glue, ite_eq_left rfl, ite_eq_left rfl]
      · intro c hc
        rw [slice_glue, slice_glue, ite_eq_right hc, ite_eq_right hc]
        exact inner_zero_left _

theorem slice_single (b c : Bool) (u : Lp ℂ 2 μ) :
    slice μ c (single μ b u) = if c = b then u else 0 :=
  slice_glue μ c fun d => if d = b then u else 0

theorem slice_single_self (b : Bool) (u : Lp ℂ 2 μ) : slice μ b (single μ b u) = u := by
  rw [slice_single, ite_eq_left rfl]

theorem slice_single_of_ne {b c : Bool} (h : c ≠ b) (u : Lp ℂ 2 μ) :
    slice μ c (single μ b u) = 0 := by
  rw [slice_single, ite_eq_right h]

theorem sum_single_slice (F : Lp ℂ 2 (doubled μ)) : ∑ b, single μ b (slice μ b F) = F := by
  rw [Fintype.sum_bool]
  refine ext_slice μ fun c => ?_
  rw [slice_add]
  cases c
  · rw [slice_single_of_ne μ Bool.false_ne_true, slice_single_self, zero_add]
  · rw [slice_single_self, slice_single_of_ne μ Bool.false_ne_true.symm, add_zero]

theorem inner_single_self (b : Bool) (u v : Lp ℂ 2 μ) :
    (inner ℂ (single μ b u) (single μ b v) : ℂ) = inner ℂ u v :=
  (single μ b).inner_map_map u v

theorem inner_single_of_ne {b c : Bool} (h : b ≠ c) (u v : Lp ℂ 2 μ) :
    (inner ℂ (single μ b u) (single μ c v) : ℂ) = 0 := by
  rw [inner_eq]
  refine Finset.sum_eq_zero fun d _ => ?_
  by_cases hd : d = b
  · rw [slice_single_of_ne μ (fun hc : d = c => h (hd.symm.trans hc)) v]
    exact inner_zero_right _
  · rw [slice_single_of_ne μ hd u]
    exact inner_zero_left _

theorem double_single (T : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ) (b : Bool) (u : Lp ℂ 2 μ) :
    double μ T (single μ b u) = single μ b (T u) := by
  refine ext_slice μ fun c => ?_
  rw [slice_double]
  by_cases h : c = b
  · subst h
    rw [slice_single_self, slice_single_self]
  · rw [slice_single_of_ne μ h, slice_single_of_ne μ h, map_zero]

theorem doubleInvolution_single (C : AntiunitaryInvolution (Lp ℂ 2 μ)) (b : Bool)
    (u : Lp ℂ 2 μ) :
    (doubleInvolution μ C).toFun (single μ b u) = single μ b (C.toFun u) := by
  refine ext_slice μ fun c => ?_
  rw [slice_doubleInvolution]
  by_cases h : c = b
  · subst h
    rw [slice_single_self, slice_single_self]
  · rw [slice_single_of_ne μ h, slice_single_of_ne μ h, C.map_zero]

theorem dense_span_single {ι : Type*} (R : ι → Lp ℂ 2 μ)
    (hR : Dense ((Submodule.span ℂ (Set.range R)) : Set (Lp ℂ 2 μ))) :
    Dense ((Submodule.span ℂ (Set.range fun i : Bool × ι => single μ i.1 (R i.2))) :
      Set (Lp ℂ 2 (doubled μ))) := by
  let K := (Submodule.span ℂ
    (Set.range fun i : Bool × ι => single μ i.1 (R i.2))).topologicalClosure
  have hK : IsClosed (K : Set (Lp ℂ 2 (doubled μ))) := Submodule.isClosed_topologicalClosure _
  have hb : ∀ (b : Bool) (u : Lp ℂ 2 μ), single μ b u ∈ K := by
    intro b u
    let W : Submodule ℂ (Lp ℂ 2 μ) := K.comap (single μ b).toLinearMap
    have hle : Submodule.span ℂ (Set.range R) ≤ W := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      show single μ b (R i) ∈ K
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(b, i), rfl⟩)
    have hW : IsClosed (W : Set (Lp ℂ 2 μ)) := hK.preimage (single μ b).continuous
    have hcl : closure ((Submodule.span ℂ (Set.range R) : Submodule ℂ (Lp ℂ 2 μ)) :
        Set (Lp ℂ 2 μ)) ⊆ W := closure_minimal (fun x hx => hle hx) hW
    exact hcl (hR u)
  refine Submodule.dense_iff_topologicalClosure_eq_top.mpr (eq_top_iff.mpr fun F _ => ?_)
  rw [← sum_single_slice μ F]
  exact Submodule.sum_mem K fun b _ => hb b _

open UnboundedOperator in
theorem slice_phaseL2 (ω : α → ℝ) (hω : Measurable ω) (t : ℝ) (b : Bool)
    (F : Lp ℂ 2 (doubled μ)) :
    slice μ b (phaseL2 (fun q : α × Bool => ω q.1) (hω.comp measurable_fst) t F) =
      phaseL2 ω hω t (slice μ b F) := by
  refine eq_phaseL2_of_ae ω hω t (slice μ b F) _ ?_
  have h := (ae_doubled μ).mp (phaseL2_coeFn (μ := doubled μ) (fun q : α × Bool => ω q.1)
    (hω.comp measurable_fst) t F) b
  filter_upwards [slice_coeFn μ b
    (phaseL2 (fun q : α × Bool => ω q.1) (hω.comp measurable_fst) t F),
    slice_coeFn μ b F, h] with x h1 h2 h3
  rw [h1, h2]
  exact h3

assert_pure_kernel sigmaFinite_doubled
assert_pure_kernel ae_doubled
assert_pure_kernel memLp_doubled
assert_pure_kernel integral_doubled
assert_pure_kernel slice_glue
assert_pure_kernel ext_slice
assert_pure_kernel inner_eq
assert_pure_kernel double
assert_pure_kernel double_comp
assert_pure_kernel double_id
assert_pure_kernel doubleInvolution
assert_pure_kernel single
assert_pure_kernel sum_single_slice
assert_pure_kernel inner_single_of_ne
assert_pure_kernel double_single
assert_pure_kernel doubleInvolution_single
assert_pure_kernel dense_span_single
assert_pure_kernel slice_phaseL2

end PhysProof.TwoSheetedL2
