import PhysProof.Physics.QFT.Constructive.WilsonPositiveKernel
import PhysProof.Physics.QFT.Constructive.WilsonEvenTorusReflection
import PhysProof.Physics.QFT.Constructive.WilsonEvenTorusLinkReflection
import PhysProof.Physics.QFT.Constructive.WilsonBlockTower
import PhysProof.Physics.QFT.Constructive.TransferMatrix
import PhysProof.Util.AssertNotAxiom

/-! Wilson Transfer Square Root — Despite the module name, no theorem here is stated for `WilsonTransferL2.transfer` or for the `transferMatrix` of an action that couples adjacent slices. -/

noncomputable section

namespace PhysProof.WilsonTransferSquareRoot

open MeasureTheory ProbabilityTheory
open WilsonConfiguration WilsonGibbs LatticeRectangle WilsonPlaquetteGraph
open WilsonTorusSymmetry WilsonReflectionPairing WilsonPositiveKernel
open WilsonEvenTorusReflection WilsonEvenTorusLinkReflection
open WilsonBlockResampling WilsonBlockConditionalExpectation WilsonBlockL2 WilsonBlockTower
open scoped BigOperators MeasureTheory

section ExponentialKernelSquareRoot

variable {X I : Type*} [MeasurableSpace X] [Fintype I]

def expFeature (φ : I → X → ℝ) (t : ℝ) {n : ℕ} (s : Fin n → I) (x : X) : ℝ :=
  Real.sqrt (t ^ n / n.factorial) * monomial φ s x

def expFeatureCoeff (μ : Measure X) (φ : I → X → ℝ) (t : ℝ)
    (f : X → ℝ) {n : ℕ} (s : Fin n → I) : ℝ :=
  ∫ x, f x * expFeature φ t s x ∂μ

omit [Fintype I] in
theorem expFeatureCoeff_eq_sqrt_mul_integral (μ : Measure X) (φ : I → X → ℝ) (t : ℝ)
    (f : X → ℝ) {n : ℕ} (s : Fin n → I) :
    expFeatureCoeff μ φ t f s =
      Real.sqrt (t ^ n / n.factorial) * ∫ x, f x * monomial φ s x ∂μ := by
  unfold expFeatureCoeff expFeature
  have heq : (fun x => f x * (Real.sqrt (t ^ n / n.factorial) * monomial φ s x)) =
      fun x => Real.sqrt (t ^ n / n.factorial) * (f x * monomial φ s x) := by
    funext x
    ring
  rw [heq, integral_const_mul]

omit [Fintype I] in
theorem expFeatureCoeff_smul (μ : Measure X) (φ : I → X → ℝ) (t c : ℝ)
    (f : X → ℝ) {n : ℕ} (s : Fin n → I) :
    expFeatureCoeff μ φ t (fun x => c * f x) s = c * expFeatureCoeff μ φ t f s := by
  unfold expFeatureCoeff
  have heq : (fun x => c * f x * expFeature φ t s x) =
      fun x => c * (f x * expFeature φ t s x) := by
    funext x
    ring
  rw [heq, integral_const_mul]

omit [Fintype I] in
theorem expFeatureCoeff_add (μ : Measure X) [IsFiniteMeasure μ]
    (φ : I → X → ℝ) (hφm : ∀ i, Measurable (φ i)) {R : ℝ} (hφ : ∀ i x, |φ i x| ≤ R)
    (t : ℝ) {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    {Mf Mg : ℝ} (hMf : ∀ x, |f x| ≤ Mf) (hMg : ∀ x, |g x| ≤ Mg)
    {n : ℕ} (s : Fin n → I) :
    expFeatureCoeff μ φ t (fun x => f x + g x) s =
      expFeatureCoeff μ φ t f s + expFeatureCoeff μ φ t g s := by
  rw [expFeatureCoeff_eq_sqrt_mul_integral, expFeatureCoeff_eq_sqrt_mul_integral,
    expFeatureCoeff_eq_sqrt_mul_integral]
  have hadd : (fun x => (f x + g x) * monomial φ s x) =
      fun x => f x * monomial φ s x + g x * monomial φ s x := by
    funext x
    ring
  rw [hadd, integral_add (integrable_weighted_monomial μ hf hMf hφm hφ s)
    (integrable_weighted_monomial μ hg hMg hφm hφ s), mul_add]

theorem integral_dotKernel_pow_bilinear (μ : Measure X) [IsFiniteMeasure μ]
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    {Mf Mg : ℝ} (hMf : ∀ x, |f x| ≤ Mf) (hMg : ∀ x, |g x| ≤ Mg)
    {φ : I → X → ℝ} (hφm : ∀ i, Measurable (φ i))
    {R : ℝ} (hφ : ∀ i x, |φ i x| ≤ R) (n : ℕ) :
    (∫ p : X × X, f p.1 * g p.2 * dotKernel φ p.1 p.2 ^ n ∂μ.prod μ) =
      ∑ s : Fin n → I,
        (∫ x, f x * monomial φ s x ∂μ) * (∫ y, g y * monomial φ s y ∂μ) := by
  have heq (p : X × X) : f p.1 * g p.2 * dotKernel φ p.1 p.2 ^ n =
      ∑ s : Fin n → I, (f p.1 * monomial φ s p.1) * (g p.2 * monomial φ s p.2) := by
    rw [dotKernel_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  simp_rw [heq]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro s _
    exact integral_prod_mul (fun x => f x * monomial φ s x)
      (fun y => g y * monomial φ s y)
  · intro s _
    exact (integrable_weighted_monomial μ hf hMf hφm hφ s).mul_prod
      (integrable_weighted_monomial μ hg hMg hφm hφ s)

theorem integral_exp_term_eq_sum_mul_expFeatureCoeff (μ : Measure X) [IsFiniteMeasure μ]
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    {Mf Mg : ℝ} (hMf : ∀ x, |f x| ≤ Mf) (hMg : ∀ x, |g x| ≤ Mg)
    {φ : I → X → ℝ} (hφm : ∀ i, Measurable (φ i))
    {R : ℝ} (hφ : ∀ i x, |φ i x| ≤ R) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (∫ p : X × X,
      f p.1 * g p.2 * ((t * dotKernel φ p.1 p.2) ^ n / n.factorial) ∂μ.prod μ) =
      ∑ s : Fin n → I, expFeatureCoeff μ φ t f s * expFeatureCoeff μ φ t g s := by
  have heq (p : X × X) :
      f p.1 * g p.2 * ((t * dotKernel φ p.1 p.2) ^ n / n.factorial) =
        (t ^ n / n.factorial) * (f p.1 * g p.2 * dotKernel φ p.1 p.2 ^ n) := by
    rw [mul_pow]
    ring
  simp_rw [heq]
  rw [integral_const_mul, integral_dotKernel_pow_bilinear μ hf hg hMf hMg hφm hφ n,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [expFeatureCoeff_eq_sqrt_mul_integral, expFeatureCoeff_eq_sqrt_mul_integral]
  have hnonneg : 0 ≤ t ^ n / (n.factorial : ℝ) := by positivity
  calc
    (t ^ n / (n.factorial : ℝ)) *
        ((∫ x, f x * monomial φ s x ∂μ) * (∫ y, g y * monomial φ s y ∂μ))
      = (Real.sqrt (t ^ n / n.factorial) * Real.sqrt (t ^ n / n.factorial)) *
          ((∫ x, f x * monomial φ s x ∂μ) * (∫ y, g y * monomial φ s y ∂μ)) := by
        rw [Real.mul_self_sqrt hnonneg]
    _ = (Real.sqrt (t ^ n / n.factorial) * ∫ x, f x * monomial φ s x ∂μ) *
          (Real.sqrt (t ^ n / n.factorial) * ∫ y, g y * monomial φ s y ∂μ) := by
        ring

theorem integral_exp_term_eq_sum_sq_expFeatureCoeff (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M)
    {φ : I → X → ℝ} (hφm : ∀ i, Measurable (φ i))
    {R : ℝ} (hφ : ∀ i x, |φ i x| ≤ R) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (∫ p : X × X,
      f p.1 * f p.2 * ((t * dotKernel φ p.1 p.2) ^ n / n.factorial) ∂μ.prod μ) =
      ∑ s : Fin n → I, (expFeatureCoeff μ φ t f s) ^ 2 := by
  rw [integral_exp_term_eq_sum_mul_expFeatureCoeff μ hf hf hM hM hφm hφ ht n]
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem hasSum_expFeatureCoeff_sq (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Measurable f) (hfb : ∃ M, ∀ x, |f x| ≤ M)
    {φ : I → X → ℝ} (hφm : ∀ i, Measurable (φ i))
    (hφb : ∃ R, ∀ i x, |φ i x| ≤ R) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n : ℕ => ∑ s : Fin n → I, (expFeatureCoeff μ φ t f s) ^ 2)
      (∫ p : X × X, f p.1 * f p.2 * Real.exp (t * dotKernel φ p.1 p.2) ∂μ.prod μ) := by
  obtain ⟨M, hM⟩ := hfb
  obtain ⟨R, hR⟩ := hφb
  have hφ : ∀ i x, |φ i x| ≤ |R| := fun i x => (hR i x).trans (le_abs_self R)
  let D := (Fintype.card I : ℝ) * |R| ^ 2
  let a : ℕ → X × X → ℝ := fun n p =>
    f p.1 * f p.2 * ((t * dotKernel φ p.1 p.2) ^ n / n.factorial)
  let b : ℕ → X × X → ℝ := fun n _ => |M| ^ 2 * ((t * D) ^ n / n.factorial)
  have ham : ∀ n, AEStronglyMeasurable (a n) (μ.prod μ) := by
    intro n
    exact (((hf.comp measurable_fst).mul (hf.comp measurable_snd)).mul
      ((((measurable_dotKernel hφm).const_mul t).pow_const n).div_const _)).aestronglyMeasurable
  have hab : ∀ n, ∀ᵐ p ∂μ.prod μ, ‖a n p‖ ≤ b n p := by
    intro n
    apply Filter.Eventually.of_forall
    intro p
    dsimp [a, b]
    simp only [abs_mul, abs_div, abs_pow, abs_of_nonneg ht,
      abs_of_nonneg (show 0 ≤ (n.factorial : ℝ) by positivity)]
    apply mul_le_mul
    · rw [pow_two]
      exact mul_le_mul ((hM _).trans (le_abs_self M)) ((hM _).trans (le_abs_self M))
        (abs_nonneg _) (abs_nonneg _)
    · apply div_le_div_of_nonneg_right _ (by positivity)
      apply pow_le_pow_left₀ (mul_nonneg ht (abs_nonneg _))
      exact mul_le_mul_of_nonneg_left (abs_dotKernel_le (abs_nonneg R) hφ _ _) ht
    · positivity
    · positivity
  have hbs : ∀ᵐ p ∂μ.prod μ, Summable (fun n => b n p) :=
    Filter.Eventually.of_forall fun _ =>
      (NormedSpace.expSeries_div_summable (t * D)).mul_left (|M| ^ 2)
  have hbi : Integrable (fun p => ∑' n, b n p) (μ.prod μ) := by
    change Integrable (fun _p : X × X => ∑' n : ℕ, |M| ^ 2 * ((t * D) ^ n / n.factorial)) _
    exact integrable_const _
  have has : ∀ᵐ p ∂μ.prod μ,
      HasSum (fun n => a n p)
        (f p.1 * f p.2 * Real.exp (t * dotKernel φ p.1 p.2)) := by
    apply Filter.Eventually.of_forall
    intro p
    simpa only [a, Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (t * dotKernel φ p.1 p.2)).mul_left (f p.1 * f p.2)
  have hi := hasSum_integral_of_dominated_convergence b ham hab hbs hbi has
  have hterm : (fun n : ℕ => ∫ p : X × X, a n p ∂μ.prod μ) =
      fun n : ℕ => ∑ s : Fin n → I, (expFeatureCoeff μ φ t f s) ^ 2 := by
    funext n
    exact integral_exp_term_eq_sum_sq_expFeatureCoeff μ hf hM hφm hφ ht n
  simpa only [hterm] using hi

theorem integral_exp_dotKernel_eq_tsum_sq (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Measurable f) (hfb : ∃ M, ∀ x, |f x| ≤ M)
    {φ : I → X → ℝ} (hφm : ∀ i, Measurable (φ i))
    (hφb : ∃ R, ∀ i x, |φ i x| ≤ R) {t : ℝ} (ht : 0 ≤ t) :
    (∫ p : X × X, f p.1 * f p.2 * Real.exp (t * dotKernel φ p.1 p.2) ∂μ.prod μ) =
      ∑' n : ℕ, ∑ s : Fin n → I, (expFeatureCoeff μ φ t f s) ^ 2 :=
  (hasSum_expFeatureCoeff_sq μ hf hfb hφm hφb ht).tsum_eq.symm

omit [MeasurableSpace X] [Fintype I] in
def realEntryFamily {N : ℕ} {J : Type*} (A : J → X → GaugeGroup N) :
    (J × (Fin N × Fin N × Bool)) → X → ℝ :=
  fun i x => realEntry i.2 (A i.1 x)

omit [Fintype I] in
theorem hasSum_exp_sum_normalizedTrace_eq_sq {N : ℕ} {J : Type*} [Fintype J]
    (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Measurable f) (hfb : ∃ M, ∀ x, |f x| ≤ M)
    (A : J → X → GaugeGroup N) (hA : ∀ j, Measurable (A j)) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n : ℕ => ∑ s : Fin n → J × (Fin N × Fin N × Bool),
      (expFeatureCoeff μ (realEntryFamily A) (t / (N : ℝ)) f s) ^ 2)
      (∫ p : X × X, f p.1 * f p.2 *
        Real.exp (t * ∑ j, normalizedTrace (A j p.1 * (A j p.2)⁻¹)) ∂μ.prod μ) := by
  have hφm : ∀ i : J × (Fin N × Fin N × Bool), Measurable (realEntryFamily A i) :=
    fun i => (continuous_realEntry i.2).measurable.comp (hA i.1)
  have hφb : ∃ R, ∀ i x, |realEntryFamily A i x| ≤ R :=
    ⟨1, fun i x => abs_realEntry_le_one i.2 (A i.1 x)⟩
  have heq (p : X × X) : (t * ∑ j, normalizedTrace (A j p.1 * (A j p.2)⁻¹)) =
      (t / (N : ℝ)) * dotKernel (realEntryFamily A) p.1 p.2 := by
    simp only [normalizedTrace_mul_inv_realEntry, dotKernel, Fintype.sum_prod_type,
      realEntryFamily, ← Finset.mul_sum]
    ring
  simpa only [heq] using hasSum_expFeatureCoeff_sq μ hf hfb hφm hφb
    (div_nonneg ht (Nat.cast_nonneg N))

omit [Fintype I] in
theorem integral_exp_sum_normalizedTrace_eq_tsum_sq {N : ℕ} {J : Type*} [Fintype J]
    (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Measurable f) (hfb : ∃ M, ∀ x, |f x| ≤ M)
    (A : J → X → GaugeGroup N) (hA : ∀ j, Measurable (A j)) {t : ℝ} (ht : 0 ≤ t) :
    (∫ p : X × X, f p.1 * f p.2 *
      Real.exp (t * ∑ j, normalizedTrace (A j p.1 * (A j p.2)⁻¹)) ∂μ.prod μ) =
      ∑' n : ℕ, ∑ s : Fin n → J × (Fin N × Fin N × Bool),
        (expFeatureCoeff μ (realEntryFamily A) (t / (N : ℝ)) f s) ^ 2 :=
  (hasSum_exp_sum_normalizedTrace_eq_sq μ hf hfb A hA ht).tsum_eq.symm

end ExponentialKernelSquareRoot

section HeatBathSquareRoot

variable {N : ℕ} {E : Type*} [Fintype E]

theorem heatBath_smul (P : Finset (Fin 4 → E × Bool)) (B : Finset E) (β c : ℝ)
    (F : ConfigSpace N E → ℝ) (U : ConfigSpace N E) :
    heatBath P B β (fun W => c * F W) U = c * heatBath P B β F U := by
  unfold heatBath
  exact integral_const_mul c (fun V => F (replaceBlock B U V))

theorem heatBath_add (P : Finset (Fin 4 → E × Bool)) (B : Finset E) (β : ℝ)
    {F G : ConfigSpace N E → ℝ} (hF : Measurable F) (hG : Measurable G)
    {MF MG : ℝ} (hFb : ∀ U, |F U| ≤ MF) (hGb : ∀ U, |G U| ≤ MG)
    (U : ConfigSpace N E) :
    heatBath P B β (fun W => F W + G W) U =
      heatBath P B β F U + heatBath P B β G U := by
  unfold heatBath
  exact integral_add (integrable_fiber_observable P B β hF hFb U)
    (integrable_fiber_observable P B β hG hGb U)

theorem integral_mul_heatBath_eq_inner_heatBath (P : Finset (Fin 4 → E × Bool)) (B : Finset E)
    (β : ℝ) {F G : ConfigSpace N E → ℝ} (hF : Measurable F) (hG : Measurable G)
    {MF MG : ℝ} (hMF : 0 ≤ MF) (hMG : 0 ≤ MG)
    (hFb : ∀ U, |F U| ≤ MF) (hGb : ∀ U, |G U| ≤ MG) :
    (∫ U, F U * heatBath P B β G U ∂wilsonGibbs P β) =
      ∫ U, heatBath P B β F U * heatBath P B β G U ∂wilsonGibbs P β := by
  have hd := detailed_balance P B β hF (measurable_heatBath P B β hG) hMF hMG
    hFb (abs_heatBath_le P B β hGb)
  simp_rw [heatBath_idempotent] at hd
  simpa only [mul_comm (heatBath P B β G _)] using hd

theorem integral_mul_heatBath_nonneg (P : Finset (Fin 4 → E × Bool)) (B : Finset E)
    (β : ℝ) {F : ConfigSpace N E → ℝ} (hF : Measurable F) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ U, |F U| ≤ M) :
    0 ≤ ∫ U, F U * heatBath P B β F U ∂wilsonGibbs P β := by
  rw [integral_mul_heatBath_eq_sq P B β hF hM hbound]
  exact integral_nonneg fun _ => sq_nonneg _

def openHalvesBlock (d m : ℕ) [NeZero m] (ν : Fin d) : Finset (Edge d (2 * m)) :=
  Finset.univ.filter (fun e => ¬ BoundaryEven m ν e)

@[simp]
theorem mem_openHalvesBlock_iff {d m : ℕ} [NeZero m] (ν : Fin d) (e : Edge d (2 * m)) :
    e ∈ openHalvesBlock d m ν ↔ ¬ BoundaryEven m ν e := by
  simp [openHalvesBlock]

theorem coe_openHalvesBlock_compl {d m : ℕ} [NeZero m] (ν : Fin d) :
    ((openHalvesBlock d m ν : Set (Edge d (2 * m)))ᶜ) = {e | BoundaryEven m ν e} := by
  ext e
  simp [mem_openHalvesBlock_iff]

theorem heatBath_openHalvesBlock_fixes_boundary {d m : ℕ} [NeZero m]
    (P : Finset (Fin 4 → Edge d (2 * m) × Bool)) (ν : Fin d) (β : ℝ)
    {F : ConfigSpace N (Edge d (2 * m)) → ℝ}
    (hF : DependsOn F {e | BoundaryEven m ν e})
    (U : ConfigSpace N (Edge d (2 * m))) :
    heatBath P (openHalvesBlock d m ν) β F U = F U := by
  apply heatBath_of_dependsOn_compl P (openHalvesBlock d m ν) β
  simpa only [coe_openHalvesBlock_compl] using hF

theorem openHalvesBlock_heatBath_projection {d m : ℕ} [NeZero m] (ν : Fin d) (β : ℝ)
    {F G : ConfigSpace N (Edge d (2 * m)) → ℝ} (hF : Measurable F) (hG : Measurable G)
    {MF MG : ℝ} (hMF : 0 ≤ MF) (hMG : 0 ≤ MG)
    (hFb : ∀ U, |F U| ≤ MF) (hGb : ∀ U, |G U| ≤ MG) :
    let P := torusPlaquettes d (2 * m)
    let B := openHalvesBlock d m ν
    (∀ U, heatBath P B β (heatBath P B β F) U = heatBath P B β F U) ∧
    (∫ U, F U * heatBath P B β G U ∂wilsonGibbs P β) =
      (∫ U, heatBath P B β F U * heatBath P B β G U ∂wilsonGibbs P β) ∧
    0 ≤ ∫ U, F U * heatBath P B β F U ∂wilsonGibbs P β := by
  refine ⟨heatBath_idempotent _ _ β F,
    integral_mul_heatBath_eq_inner_heatBath _ _ β hF hG hMF hMG hFb hGb,
    integral_mul_heatBath_nonneg _ _ β hF hMF hFb⟩

end HeatBathSquareRoot

section SeparatedTransferSquareRoot

open Constructive

variable (d : ℕ) (G : Type*) [Group G] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G]

abbrev SliceConfig (d L : ℕ) (G : Type*) : Type _ :=
  Fin ((d - 1) * L ^ (d - 1)) → G

omit [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] in
def separatedTemporalAction (L : ℕ) (s : SliceConfig d L G → ℝ)
    (U V : SliceConfig d L G) : ℝ :=
  s U + s V

omit [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] in
theorem separatedTemporalAction_kernel_factor (L : ℕ) (β : ℝ)
    (s : SliceConfig d L G → ℝ) (U V : SliceConfig d L G) :
    Complex.exp (-(β : ℂ) * (separatedTemporalAction d G L s U V : ℂ)) =
      Complex.exp (-(β : ℂ) * (s U : ℂ)) * Complex.exp (-(β : ℂ) * (s V : ℂ)) := by
  unfold separatedTemporalAction
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

omit [IsTopologicalGroup G] in
theorem transferMatrix_separated_apply (L : ℕ) (β : ℝ) (μ : Measure G)
    (s : SliceConfig d L G → ℝ) (ψ : SpatialLatticeHilbert d L G) (U : SliceConfig d L G) :
    transferMatrix G d L β μ (separatedTemporalAction d G L s) ψ U =
      Complex.exp (-(β : ℂ) * (s U : ℂ)) *
        ∫ V : SliceConfig d L G,
          Complex.exp (-(β : ℂ) * (s V : ℂ)) * ψ V ∂Measure.pi (fun _ => μ) := by
  unfold transferMatrix
  simp_rw [separatedTemporalAction_kernel_factor d G L β s, mul_assoc]
  exact integral_const_mul (Complex.exp (-(β : ℂ) * (s U : ℂ)))
    (fun V => Complex.exp (-(β : ℂ) * (s V : ℂ)) * ψ V)

omit [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] in
def separatedSliceNorm (L : ℕ) (β : ℝ) (μ : Measure G)
    (s : SliceConfig d L G → ℝ) : ℝ :=
  ∫ W : SliceConfig d L G,
    Real.exp (-2 * β * s W) ∂Measure.pi (fun _ => μ)

omit [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] in
theorem separatedSliceNorm_nonneg (L : ℕ) (β : ℝ) (μ : Measure G)
    (s : SliceConfig d L G → ℝ) :
    0 ≤ separatedSliceNorm d G L β μ s :=
  integral_nonneg fun _ => (Real.exp_pos _).le

omit [IsTopologicalGroup G] in
theorem transferMatrix_separated_comp_self (L : ℕ) (β : ℝ) (μ : Measure G)
    (s : SliceConfig d L G → ℝ) (ψ : SpatialLatticeHilbert d L G) (U : SliceConfig d L G) :
    transferMatrix G d L β μ (separatedTemporalAction d G L s)
      (transferMatrix G d L β μ (separatedTemporalAction d G L s) ψ) U =
      (separatedSliceNorm d G L β μ s : ℂ) *
        transferMatrix G d L β μ (separatedTemporalAction d G L s) ψ U := by
  let ν : Measure (SliceConfig d L G) := Measure.pi (fun _ => μ)
  let I : ℂ := ∫ V : SliceConfig d L G,
    Complex.exp (-(β : ℂ) * (s V : ℂ)) * ψ V ∂ν
  rw [transferMatrix_separated_apply d G L β μ s,
    transferMatrix_separated_apply d G L β μ s ψ U]
  have hinner : (∫ W : SliceConfig d L G,
      Complex.exp (-(β : ℂ) * (s W : ℂ)) *
        transferMatrix G d L β μ (separatedTemporalAction d G L s) ψ W ∂ν) =
      (separatedSliceNorm d G L β μ s : ℂ) * I := by
    have hfun : (fun W : SliceConfig d L G =>
        Complex.exp (-(β : ℂ) * (s W : ℂ)) *
          transferMatrix G d L β μ (separatedTemporalAction d G L s) ψ W) =
        fun W : SliceConfig d L G =>
          I * ((Real.exp (-2 * β * s W) : ℝ) : ℂ) := by
      funext W
      rw [transferMatrix_separated_apply d G L β μ s ψ W, ← mul_assoc, ← Complex.exp_add]
      have hexp : Complex.exp (-(β : ℂ) * (s W : ℂ) + -(β : ℂ) * (s W : ℂ)) =
          ((Real.exp (-2 * β * s W) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]
        congr 1
        push_cast
        ring
      rw [hexp]
      ring
    have hpull : (∫ W : SliceConfig d L G,
        I * ((Real.exp (-2 * β * s W) : ℝ) : ℂ) ∂ν) =
        I * ∫ W : SliceConfig d L G, ((Real.exp (-2 * β * s W) : ℝ) : ℂ) ∂ν :=
      integral_const_mul I (fun W : SliceConfig d L G => ((Real.exp (-2 * β * s W) : ℝ) : ℂ))
    rw [hfun, hpull, integral_complex_ofReal]
    change I * (separatedSliceNorm d G L β μ s : ℂ) = _
    ring
  rw [hinner]
  ring

omit [IsTopologicalGroup G] in
def separatedTransferSqrt (L : ℕ) (β : ℝ) (μ : Measure G)
    (s : SliceConfig d L G → ℝ) :
    SpatialLatticeHilbert d L G → SpatialLatticeHilbert d L G :=
  fun ψ U =>
    ((Real.sqrt (separatedSliceNorm d G L β μ s))⁻¹ : ℂ) *
      transferMatrix G d L β μ (separatedTemporalAction d G L s) ψ U

omit [IsTopologicalGroup G] in
theorem separatedTransferSqrt_smul (L : ℕ) (β : ℝ) (μ : Measure G)
    (s : SliceConfig d L G → ℝ) (c : ℂ) (ψ : SpatialLatticeHilbert d L G) :
    separatedTransferSqrt d G L β μ s (fun V => c * ψ V) =
      fun U => c * separatedTransferSqrt d G L β μ s ψ U := by
  funext U
  simp only [separatedTransferSqrt, transferMatrix]
  simp_rw [mul_left_comm _ c]
  have hpull : (∫ V : SliceConfig d L G,
      c * (Complex.exp (-(β : ℂ) * (separatedTemporalAction d G L s U V : ℂ)) * ψ V)
        ∂Measure.pi (fun _ => μ)) =
      c * ∫ V : SliceConfig d L G,
        Complex.exp (-(β : ℂ) * (separatedTemporalAction d G L s U V : ℂ)) * ψ V
          ∂Measure.pi (fun _ => μ) :=
    integral_const_mul c _
  rw [hpull]
  ring

omit [IsTopologicalGroup G] in
theorem separatedTransferSqrt_comp_self (L : ℕ) (β : ℝ) (μ : Measure G)
    (s : SliceConfig d L G → ℝ) (hZ : 0 < separatedSliceNorm d G L β μ s)
    (ψ : SpatialLatticeHilbert d L G) :
    separatedTransferSqrt d G L β μ s (separatedTransferSqrt d G L β μ s ψ) =
      transferMatrix G d L β μ (separatedTemporalAction d G L s) ψ := by
  let c : ℂ := ((Real.sqrt (separatedSliceNorm d G L β μ s))⁻¹ : ℂ)
  change separatedTransferSqrt d G L β μ s (fun V => c *
    transferMatrix G d L β μ (separatedTemporalAction d G L s) ψ V) = _
  rw [separatedTransferSqrt_smul]
  funext U
  dsimp [separatedTransferSqrt, c]
  rw [transferMatrix_separated_comp_self d G L β μ s ψ U]
  have hsqrt_ne : (Real.sqrt (separatedSliceNorm d G L β μ s) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hZ).ne'
  have hsq : (Real.sqrt (separatedSliceNorm d G L β μ s) : ℂ) *
      (Real.sqrt (separatedSliceNorm d G L β μ s) : ℂ) =
      (separatedSliceNorm d G L β μ s : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hZ.le
  calc
    (Real.sqrt (separatedSliceNorm d G L β μ s) : ℂ)⁻¹ *
        ((Real.sqrt (separatedSliceNorm d G L β μ s) : ℂ)⁻¹ *
          ((separatedSliceNorm d G L β μ s : ℂ) *
            transferMatrix G d L β μ (separatedTemporalAction d G L s) ψ U))
      = ((Real.sqrt (separatedSliceNorm d G L β μ s) : ℂ)⁻¹ *
          (Real.sqrt (separatedSliceNorm d G L β μ s) : ℂ)) *
        ((Real.sqrt (separatedSliceNorm d G L β μ s) : ℂ)⁻¹ *
          (Real.sqrt (separatedSliceNorm d G L β μ s) : ℂ)) *
        transferMatrix G d L β μ (separatedTemporalAction d G L s) ψ U := by
        rw [← hsq]
        ring
    _ = transferMatrix G d L β μ (separatedTemporalAction d G L s) ψ U := by
        rw [inv_mul_cancel₀ hsqrt_ne, one_mul, one_mul]

omit [IsTopologicalGroup G] in
theorem separatedTransferMatrix_squareRootProperty (L : ℕ) (β : ℝ) (μ : Measure G)
    (s : SliceConfig d L G → ℝ) (hZ : 0 < separatedSliceNorm d G L β μ s) :
    TransferMatrixSquareRootProperty d G L β μ (separatedTemporalAction d G L s) :=
  ⟨separatedTransferSqrt d G L β μ s,
    fun ψ => (separatedTransferSqrt_comp_self d G L β μ s hZ ψ).symm⟩

end SeparatedTransferSquareRoot

section EvenTorusTransferFeatureExpansion

variable {N d m : ℕ} [NeZero m]

def evenTorusRealFeature (ν : Fin d) :
    (CrossingPlaquetteEven (d := d) m ν × (Fin N × Fin N × Bool)) →
      HalfConfigEven N (d := d) m ν → ℝ :=
  realEntryFamily (crossingFeatureEven ν)

def evenTorusDampedObservable (ν : Fin d) (β : ℝ)
    (F : HalfConfigEven N (d := d) m ν → ℝ) (X : HalfConfigEven N (d := d) m ν) : ℝ :=
  Real.exp (-β * halfActionEven ν X) * F X

def evenTorusScale (N d m : ℕ) [NeZero m] (ν : Fin d) (β : ℝ) : ℝ :=
  (partitionZ (configMeasure N (Edge d (2 * m)))
    (wilsonGibbsAction (torusPlaquettes d (2 * m))) β)⁻¹ *
    Real.exp (-β * (Fintype.card (CrossingPlaquetteEven (d := d) m ν) : ℝ))

theorem evenTorusScale_nonneg (N d m : ℕ) [NeZero m] (ν : Fin d) (β : ℝ) :
    0 ≤ evenTorusScale N d m ν β :=
  mul_nonneg (inv_nonneg.mpr (le_of_lt (wilsonPartitionZ_pos _ _)))
    (le_of_lt (Real.exp_pos _))

def evenTorusReflectionFeatureCoeff (ν : Fin d) (β : ℝ)
    (F : HalfConfigEven N (d := d) m ν → ℝ) {n : ℕ}
    (s : Fin n → CrossingPlaquetteEven (d := d) m ν × (Fin N × Fin N × Bool)) : ℝ :=
  Real.sqrt (evenTorusScale N d m ν β) *
    expFeatureCoeff (halfMeasureEven N m ν) (evenTorusRealFeature ν) (β / (N : ℝ))
      (evenTorusDampedObservable ν β F) s

theorem evenTorusReflectionFeatureCoeff_smul (ν : Fin d) (β c : ℝ)
    (F : HalfConfigEven N (d := d) m ν → ℝ) {n : ℕ}
    (s : Fin n → CrossingPlaquetteEven (d := d) m ν × (Fin N × Fin N × Bool)) :
    evenTorusReflectionFeatureCoeff ν β (fun X => c * F X) s =
      c * evenTorusReflectionFeatureCoeff ν β F s := by
  unfold evenTorusReflectionFeatureCoeff
  have hdamp : evenTorusDampedObservable ν β (fun X => c * F X) =
      fun X => c * evenTorusDampedObservable ν β F X := by
    funext X
    unfold evenTorusDampedObservable
    ring
  rw [hdamp, expFeatureCoeff_smul]
  ring

theorem hasSum_evenTorusReflectionFeatureCoeff_sq (ν : Fin d) {β : ℝ} (hβ : 0 ≤ β)
    {F : HalfConfigEven N (d := d) m ν → ℝ}
    (hF : WilsonPositivePairing.BoundedMeasurable F) :
    HasSum
      (fun n : ℕ =>
        ∑ s : Fin n → CrossingPlaquetteEven (d := d) m ν × (Fin N × Fin N × Bool),
          (evenTorusReflectionFeatureCoeff ν β F s) ^ 2)
      (WilsonPositivePairing.scalarPairing (halfMeasureEven N m ν)
        (doubledWeightEven ν β) F F) := by
  let f : HalfConfigEven N (d := d) m ν → ℝ := evenTorusDampedObservable ν β F
  have hfm : Measurable f :=
    (((continuous_halfActionEven (N := N) (d := d) (m := m) ν).measurable.const_mul (-β)).exp).mul
      hF.1
  obtain ⟨D, _, hD⟩ := exists_abs_le (halfActionEven (N := N) (d := d) (m := m) ν)
    (continuous_halfActionEven ν)
  obtain ⟨M, hM⟩ := hF.2
  have hfb : ∃ B, ∀ X, |f X| ≤ B := by
    refine ⟨Real.exp (|β| * D) * |M|, fun X => ?_⟩
    dsimp only [f, evenTorusDampedObservable]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul _ ((hM X).trans (le_abs_self M)) (abs_nonneg _)
      (le_of_lt (Real.exp_pos _))
    apply Real.exp_le_exp.mpr
    calc
      -β * halfActionEven ν X ≤ |-β * halfActionEven ν X| := le_abs_self _
      _ = |β| * |halfActionEven ν X| := by rw [abs_mul, abs_neg]
      _ ≤ |β| * D := mul_le_mul_of_nonneg_left (hD X) (abs_nonneg _)
  have hbase := hasSum_exp_sum_normalizedTrace_eq_sq (halfMeasureEven N m ν) hfm hfb
    (crossingFeatureEven ν) (fun q => (continuous_crossingFeatureEven ν q).measurable) hβ
  have hmul := hbase.mul_left (evenTorusScale N d m ν β)
  have hterm (n : ℕ) :
      evenTorusScale N d m ν β *
        (∑ s : Fin n → CrossingPlaquetteEven (d := d) m ν × (Fin N × Fin N × Bool),
          (expFeatureCoeff (halfMeasureEven N m ν) (realEntryFamily (crossingFeatureEven ν))
            (β / (N : ℝ)) f s) ^ 2) =
      ∑ s : Fin n → CrossingPlaquetteEven (d := d) m ν × (Fin N × Fin N × Bool),
        (evenTorusReflectionFeatureCoeff ν β F s) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    unfold evenTorusReflectionFeatureCoeff evenTorusRealFeature
    rw [mul_pow, Real.sq_sqrt (evenTorusScale_nonneg N d m ν β)]
  have hid (p : HalfConfigEven N (d := d) m ν × HalfConfigEven N (d := d) m ν) :
      doubledWeightEven ν β p * F p.1 * F p.2 =
        evenTorusScale N d m ν β *
          (f p.1 * f p.2 * Real.exp (β * ∑ q : CrossingPlaquetteEven (d := d) m ν,
            normalizedTrace (crossingFeatureEven ν q p.1 *
              (crossingFeatureEven ν q p.2)⁻¹))) := by
    dsimp only [doubledWeightEven, evenTorusScale, f, evenTorusDampedObservable]
    rw [wilsonAction_glueEven]
    rw [show -β * ((Fintype.card (CrossingPlaquetteEven (d := d) m ν) : ℝ) +
          halfActionEven ν p.1 + halfActionEven ν p.2 -
          ∑ q : CrossingPlaquetteEven (d := d) m ν,
            normalizedTrace (crossingFeatureEven ν q p.1 *
              (crossingFeatureEven ν q p.2)⁻¹)) =
        -β * (Fintype.card (CrossingPlaquetteEven (d := d) m ν) : ℝ) +
          (-β * halfActionEven ν p.1) + (-β * halfActionEven ν p.2) +
          β * ∑ q : CrossingPlaquetteEven (d := d) m ν,
            normalizedTrace (crossingFeatureEven ν q p.1 *
              (crossingFeatureEven ν q p.2)⁻¹) by ring]
    simp only [Real.exp_add]
    ring
  have hint :
      WilsonPositivePairing.scalarPairing (halfMeasureEven N m ν)
        (doubledWeightEven ν β) F F =
      evenTorusScale N d m ν β *
        (∫ p : HalfConfigEven N (d := d) m ν × HalfConfigEven N (d := d) m ν,
          f p.1 * f p.2 * Real.exp (β * ∑ q : CrossingPlaquetteEven (d := d) m ν,
            normalizedTrace (crossingFeatureEven ν q p.1 *
              (crossingFeatureEven ν q p.2)⁻¹))
          ∂(halfMeasureEven N m ν).prod (halfMeasureEven N m ν)) := by
    unfold WilsonPositivePairing.scalarPairing
    simp_rw [hid]
    exact integral_const_mul _ _
  rw [hint]
  simpa only [hterm] using hmul

theorem doubledWeightEven_scalarPairing_eq_tsum_sq (ν : Fin d) {β : ℝ} (hβ : 0 ≤ β)
    {F : HalfConfigEven N (d := d) m ν → ℝ}
    (hF : WilsonPositivePairing.BoundedMeasurable F) :
    WilsonPositivePairing.scalarPairing (halfMeasureEven N m ν)
      (doubledWeightEven ν β) F F =
      ∑' n : ℕ, ∑ s : Fin n → CrossingPlaquetteEven (d := d) m ν × (Fin N × Fin N × Bool),
        (evenTorusReflectionFeatureCoeff ν β F s) ^ 2 :=
  (hasSum_evenTorusReflectionFeatureCoeff_sq ν hβ hF).tsum_eq.symm

example (ν : Fin 4) {β : ℝ} (hβ : 0 ≤ β) :
    WilsonPositivePairing.scalarPairing (halfMeasureEven 2 3 ν)
      (doubledWeightEven (m := 3) ν β)
      (halfLinkTraceEven (m := 3) ν) (halfLinkTraceEven (m := 3) ν) =
      ∑' n : ℕ, ∑ s : Fin n → CrossingPlaquetteEven (d := 4) 3 ν × (Fin 2 × Fin 2 × Bool),
        (evenTorusReflectionFeatureCoeff ν β (halfLinkTraceEven (m := 3) ν) s) ^ 2 := by
  obtain ⟨M, _, hM⟩ := exists_abs_le _ (continuous_halfLinkTraceEven (d := 4) (m := 3) ν)
  exact doubledWeightEven_scalarPairing_eq_tsum_sq ν hβ
    ⟨(continuous_halfLinkTraceEven ν).measurable, ⟨M, hM⟩⟩

end EvenTorusTransferFeatureExpansion

assert_no_sorry expFeature
assert_no_sorry expFeatureCoeff
assert_no_sorry expFeatureCoeff_eq_sqrt_mul_integral
assert_no_sorry expFeatureCoeff_smul
assert_no_sorry expFeatureCoeff_add
assert_no_sorry integral_dotKernel_pow_bilinear
assert_no_sorry integral_exp_term_eq_sum_mul_expFeatureCoeff
assert_no_sorry integral_exp_term_eq_sum_sq_expFeatureCoeff
assert_no_sorry hasSum_expFeatureCoeff_sq
assert_no_sorry integral_exp_dotKernel_eq_tsum_sq
assert_no_sorry realEntryFamily
assert_no_sorry hasSum_exp_sum_normalizedTrace_eq_sq
assert_no_sorry integral_exp_sum_normalizedTrace_eq_tsum_sq
assert_no_sorry heatBath_smul
assert_no_sorry heatBath_add
assert_no_sorry integral_mul_heatBath_eq_inner_heatBath
assert_no_sorry integral_mul_heatBath_nonneg
assert_no_sorry openHalvesBlock
assert_no_sorry mem_openHalvesBlock_iff
assert_no_sorry coe_openHalvesBlock_compl
assert_no_sorry heatBath_openHalvesBlock_fixes_boundary
assert_no_sorry openHalvesBlock_heatBath_projection
assert_no_sorry separatedTemporalAction
assert_no_sorry separatedTemporalAction_kernel_factor
assert_no_sorry transferMatrix_separated_apply
assert_no_sorry separatedSliceNorm_nonneg
assert_no_sorry transferMatrix_separated_comp_self
assert_no_sorry separatedTransferSqrt
assert_no_sorry separatedTransferSqrt_smul
assert_no_sorry separatedTransferSqrt_comp_self
assert_no_sorry separatedTransferMatrix_squareRootProperty
assert_no_sorry evenTorusRealFeature
assert_no_sorry evenTorusDampedObservable
assert_no_sorry evenTorusScale
assert_no_sorry evenTorusScale_nonneg
assert_no_sorry evenTorusReflectionFeatureCoeff
assert_no_sorry evenTorusReflectionFeatureCoeff_smul
assert_no_sorry hasSum_evenTorusReflectionFeatureCoeff_sq
assert_no_sorry doubledWeightEven_scalarPairing_eq_tsum_sq

assert_not_axiom separatedTransferMatrix_squareRootProperty
  uses Constructive.transferMatrix_spectral_square_root_exists

assert_pure_kernel expFeature
assert_pure_kernel expFeatureCoeff
assert_pure_kernel expFeatureCoeff_eq_sqrt_mul_integral
assert_pure_kernel expFeatureCoeff_smul
assert_pure_kernel expFeatureCoeff_add
assert_pure_kernel integral_dotKernel_pow_bilinear
assert_pure_kernel integral_exp_term_eq_sum_mul_expFeatureCoeff
assert_pure_kernel integral_exp_term_eq_sum_sq_expFeatureCoeff
assert_pure_kernel hasSum_expFeatureCoeff_sq
assert_pure_kernel integral_exp_dotKernel_eq_tsum_sq
assert_pure_kernel realEntryFamily
assert_pure_kernel hasSum_exp_sum_normalizedTrace_eq_sq
assert_pure_kernel integral_exp_sum_normalizedTrace_eq_tsum_sq
assert_pure_kernel heatBath_smul
assert_pure_kernel heatBath_add
assert_pure_kernel integral_mul_heatBath_eq_inner_heatBath
assert_pure_kernel integral_mul_heatBath_nonneg
assert_pure_kernel openHalvesBlock
assert_pure_kernel mem_openHalvesBlock_iff
assert_pure_kernel coe_openHalvesBlock_compl
assert_pure_kernel heatBath_openHalvesBlock_fixes_boundary
assert_pure_kernel openHalvesBlock_heatBath_projection
assert_pure_kernel separatedTemporalAction
assert_pure_kernel separatedTemporalAction_kernel_factor
assert_pure_kernel transferMatrix_separated_apply
assert_pure_kernel separatedSliceNorm_nonneg
assert_pure_kernel transferMatrix_separated_comp_self
assert_pure_kernel separatedTransferSqrt
assert_pure_kernel separatedTransferSqrt_smul
assert_pure_kernel separatedTransferSqrt_comp_self
assert_pure_kernel separatedTransferMatrix_squareRootProperty
assert_pure_kernel evenTorusRealFeature
assert_pure_kernel evenTorusDampedObservable
assert_pure_kernel evenTorusScale
assert_pure_kernel evenTorusScale_nonneg
assert_pure_kernel evenTorusReflectionFeatureCoeff
assert_pure_kernel evenTorusReflectionFeatureCoeff_smul
assert_pure_kernel hasSum_evenTorusReflectionFeatureCoeff_sq
assert_pure_kernel doubledWeightEven_scalarPairing_eq_tsum_sq

@[deprecated openHalvesBlock_heatBath_projection (since := "2026-10-17")]
alias openHalvesBlock_heatBath_squareRoot := openHalvesBlock_heatBath_projection

@[deprecated evenTorusReflectionFeatureCoeff (since := "2026-10-17")]
alias evenTorusTransferFeatureCoeff := evenTorusReflectionFeatureCoeff

@[deprecated evenTorusReflectionFeatureCoeff_smul (since := "2026-10-17")]
alias evenTorusTransferFeatureCoeff_smul := evenTorusReflectionFeatureCoeff_smul

@[deprecated hasSum_evenTorusReflectionFeatureCoeff_sq (since := "2026-10-17")]
alias hasSum_evenTorusTransferFeatureCoeff_sq := hasSum_evenTorusReflectionFeatureCoeff_sq

end PhysProof.WilsonTransferSquareRoot
