import PhysProof.Physics.QFT.Constructive.WilsonLinkReflectionPositivity
import PhysProof.Physics.QFT.Constructive.WilsonEvenTorusLinkReflection
import PhysProof.Physics.QFT.Constructive.WilsonFiniteTorusSign
import PhysProof.Physics.QFT.Constructive.TransferMatrix

/-! Wilson OS Transfer Kernel — (link-reflection) Gram kernel `exp (-β wilsonGibbsAction (torusPlaquettes 4 4) (glue ν X Y))` (with `torusPlaquettes d (2 m)` and `glueEven ν X Y` on the even tori) on pairs. -/

set_option maxRecDepth 10000
noncomputable section

namespace PhysProof.WilsonOSTransferKernel

open MeasureTheory WilsonConfiguration WilsonGibbs LatticeRectangle WilsonPlaquetteGraph
open WilsonTorusSymmetry WilsonTorusReflection WilsonReflectionPairing WilsonPositiveKernel
open WilsonLinkReflection WilsonLinkHaar WilsonLinkAction WilsonLinkInteraction
open WilsonLinkReflectionPositivity WilsonEvenTorusReflection WilsonEvenTorusLinkReflection
open scoped BigOperators ENNReal

variable {N : ℕ}

theorem sum_dotKernel_pow {X I : Type*} [Fintype I] (configs : Finset X)
    (f : X → ℝ) (φ : I → X → ℝ) (n : ℕ) :
    (∑ x ∈ configs, ∑ y ∈ configs, f x * f y * dotKernel φ x y ^ n) =
      ∑ s : Fin n → I, (∑ x ∈ configs, f x * monomial φ s x) ^ 2 := by
  have hterm (x y : X) : f x * f y * dotKernel φ x y ^ n =
      ∑ s : Fin n → I, (f x * monomial φ s x) * (f y * monomial φ s y) := by
    rw [dotKernel_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  simp_rw [hterm]
  conv_lhs =>
    arg 2
    ext x
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum]

theorem sum_exp_coefficient_nonneg {X I : Type*} [Fintype I] (configs : Finset X)
    (f : X → ℝ) (φ : I → X → ℝ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ ∑ x ∈ configs, ∑ y ∈ configs,
      f x * f y * ((t * dotKernel φ x y) ^ n / n.factorial) := by
  have hterm (x y : X) :
      f x * f y * ((t * dotKernel φ x y) ^ n / n.factorial) =
        (t ^ n / n.factorial) * (f x * f y * dotKernel φ x y ^ n) := by
    rw [mul_pow]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_dotKernel_pow]
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun s _ => sq_nonneg _

theorem sum_exp_dotKernel_nonneg {X I : Type*} [Fintype I] (configs : Finset X)
    (f : X → ℝ) (φ : I → X → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ∑ x ∈ configs, ∑ y ∈ configs,
      f x * f y * Real.exp (t * dotKernel φ x y) := by
  have hpoint (x y : X) :
      HasSum (fun n : ℕ => f x * f y * ((t * dotKernel φ x y) ^ n / n.factorial))
        (f x * f y * Real.exp (t * dotKernel φ x y)) := by
    simpa only [Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (t * dotKernel φ x y)).mul_left (f x * f y)
  have hsum :
      HasSum (fun n : ℕ => ∑ x ∈ configs, ∑ y ∈ configs,
        f x * f y * ((t * dotKernel φ x y) ^ n / n.factorial))
        (∑ x ∈ configs, ∑ y ∈ configs, f x * f y * Real.exp (t * dotKernel φ x y)) :=
    hasSum_sum fun x _ => hasSum_sum fun y _ => hpoint x y
  exact hsum.nonneg fun n => sum_exp_coefficient_nonneg configs f φ ht n

theorem sum_exp_sum_normalizedTrace_nonneg {X J : Type*} [Fintype J]
    (configs : Finset X) (f : X → ℝ) (A : J → X → GaugeGroup N) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ∑ x ∈ configs, ∑ y ∈ configs,
      f x * f y * Real.exp (t * ∑ j : J, normalizedTrace (A j x * (A j y)⁻¹)) := by
  let φ : (J × (Fin N × Fin N × Bool)) → X → ℝ :=
    fun i x => realEntry i.2 (A i.1 x)
  have heq (x y : X) : (t * ∑ j : J, normalizedTrace (A j x * (A j y)⁻¹)) =
      (t / (N : ℝ)) * dotKernel φ x y := by
    simp only [normalizedTrace_mul_inv_realEntry, dotKernel, Fintype.sum_prod_type, φ,
      ← Finset.mul_sum]
    ring
  simpa only [heq] using sum_exp_dotKernel_nonneg configs f φ
    (div_nonneg ht (Nat.cast_nonneg N))

theorem re_star_mul_real_mul (z w : ℂ) (r : ℝ) :
    (starRingEnd ℂ z * (r : ℂ) * w).re = r * (z.re * w.re + z.im * w.im) := by
  simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem complex_sum_exp_sum_normalizedTrace_nonneg {X J : Type*} [Fintype J]
    (configs : Finset X) (ψ : X → ℂ) (A : J → X → GaugeGroup N) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (∑ x ∈ configs, ∑ y ∈ configs,
      (starRingEnd ℂ (ψ x)) *
        Real.exp (t * ∑ j : J, normalizedTrace (A j x * (A j y)⁻¹)) * ψ y).re := by
  simp only [Complex.re_sum, re_star_mul_real_mul]
  have hsplit (x y : X) :
      Real.exp (t * ∑ j : J, normalizedTrace (A j x * (A j y)⁻¹)) *
        ((ψ x).re * (ψ y).re + (ψ x).im * (ψ y).im) =
      (ψ x).re * (ψ y).re * Real.exp (t * ∑ j : J, normalizedTrace (A j x * (A j y)⁻¹)) +
        (ψ x).im * (ψ y).im * Real.exp (t * ∑ j : J, normalizedTrace (A j x * (A j y)⁻¹)) := by
    ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  exact add_nonneg
    (sum_exp_sum_normalizedTrace_nonneg configs (fun x => (ψ x).re) A ht)
    (sum_exp_sum_normalizedTrace_nonneg configs (fun x => (ψ x).im) A ht)

abbrev HalfLinkCard (ν : Fin 4) : ℕ :=
  Fintype.card (HalfEdge (d := 4) ν)

def halfEdgeEquivFin (ν : Fin 4) : HalfEdge (d := 4) ν ≃ Fin (HalfLinkCard ν) :=
  Fintype.equivFin (HalfEdge (d := 4) ν)

def toHalfConfig (ν : Fin 4) (U : Fin (HalfLinkCard ν) → GaugeGroup N) :
    HalfConfig N ν :=
  fun e => U (halfEdgeEquivFin ν e)

def ofHalfConfig (ν : Fin 4) (X : HalfConfig N ν) :
    Fin (HalfLinkCard ν) → GaugeGroup N :=
  fun i => X ((halfEdgeEquivFin ν).symm i)

@[simp] theorem toHalfConfig_ofHalfConfig (ν : Fin 4) (X : HalfConfig N ν) :
    toHalfConfig ν (ofHalfConfig ν X) = X := by
  funext e
  simp [toHalfConfig, ofHalfConfig]

@[simp] theorem ofHalfConfig_toHalfConfig (ν : Fin 4)
    (U : Fin (HalfLinkCard ν) → GaugeGroup N) :
    ofHalfConfig ν (toHalfConfig ν U) = U := by
  funext i
  simp [toHalfConfig, ofHalfConfig]

@[simp] theorem toHalfConfig_one (ν : Fin 4) :
    toHalfConfig ν (1 : Fin (HalfLinkCard ν) → GaugeGroup N) = 1 :=
  rfl

@[simp] theorem ofHalfConfig_one (ν : Fin 4) :
    ofHalfConfig ν (1 : HalfConfig N ν) = 1 :=
  rfl

theorem halfAction_nonneg (ν : Fin 4) (X : HalfConfig N ν) :
    0 ≤ halfAction ν X := by
  unfold halfAction positiveAction
  apply Finset.sum_nonneg
  intro p _
  split_ifs
  · exact plaqAction_nonneg (plaqTuple p) (completion ν X)
  · exact le_rfl

theorem crossingAction_glue_symm (ν : Fin 4) (X Y : HalfConfig N ν) :
    crossingAction ν (glue ν X Y) = crossingAction ν (glue ν Y X) := by
  rw [crossingAction_glue, crossingAction_glue]
  refine congrArg (_ - ·) ?_
  apply Finset.sum_congr rfl
  intro p _
  exact trace_pair_symm (crossingFeature ν p X) (crossingFeature ν p Y)

def wilsonOSKernelDecomposition (N : ℕ) (ν : Fin 4) :
    Constructive.OSKernelDecomposition (GaugeGroup N) (HalfLinkCard ν) where
  temporalAction U V :=
    wilsonGibbsAction (torusPlaquettes 4 4) (glue ν (toHalfConfig ν U) (toHalfConfig ν V))
  spatialAction U :=
    2 * halfAction ν (toHalfConfig ν U)
  kineticAction U V :=
    crossingAction ν (glue ν (toHalfConfig ν U) (toHalfConfig ν V))
  decomposition U V := by
    rw [WilsonLinkAction.wilsonAction_split, positiveAction_glue,
      linkReflectConfig_glue, positiveAction_glue]
    ring
  spatialAction_nonneg U :=
    mul_nonneg (by norm_num) (halfAction_nonneg ν (toHalfConfig ν U))
  kineticAction_symm U V :=
    crossingAction_glue_symm ν (toHalfConfig ν U) (toHalfConfig ν V)

theorem glue_one_one (ν : Fin 4) :
    glue ν (1 : HalfConfig N ν) (1 : HalfConfig N ν) = 1 := by
  have h : (1 : HalfConfig N ν) = constantBoundaryHalf ν 1 := by
    funext i
    rcases i with e | p <;> rfl
  rw [h, glue_constantBoundaryHalf]

theorem completion_one (ν : Fin 4) :
    completion ν (1 : HalfConfig N ν) = 1 :=
  glue_one_one ν

theorem wilsonOSKernelDecomposition_zero_at_one (ν : Fin 4) :
    (wilsonOSKernelDecomposition 2 ν).temporalAction 1 1 = 0 ∧
      (wilsonOSKernelDecomposition 2 ν).spatialAction 1 = 0 ∧
      (wilsonOSKernelDecomposition 2 ν).kineticAction 1 1 = 0 := by
  have hplaq : ∀ p : TorusPlaq 4 4,
      plaqAction (N := 2) (plaqTuple p) (1 : ConfigSpace 2 (Edge 4 4)) = 0 :=
    fun p => plaqAction_one (by decide) (plaqTuple p)
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [wilsonOSKernelDecomposition]
    rw [toHalfConfig_one, glue_one_one]
    exact WilsonFiniteTorusSign.torusAction_one
  · dsimp only [wilsonOSKernelDecomposition, halfAction, positiveAction]
    rw [toHalfConfig_one, completion_one, Finset.sum_eq_zero]
    · ring
    · intro p _
      split_ifs
      · exact hplaq p
      · rfl
  · dsimp only [wilsonOSKernelDecomposition, crossingAction]
    rw [toHalfConfig_one, glue_one_one]
    apply Finset.sum_eq_zero
    intro p _
    split_ifs
    · exact hplaq p
    · rfl

def originCrossingPlaq : CrossingPlaquette (0 : Fin 4) :=
  ⟨(0, ⟨(0, 1), by decide⟩), by simp [CrossingPlaq, Crosses]⟩

def originBoundarySite : BoundarySite (d := 4) (0 : Fin 4) :=
  ⟨crossingSite 0 originCrossingPlaq, crossingSite_mem 0 originCrossingPlaq⟩

def kineticWitnessHalf : HalfConfig 2 (0 : Fin 4) :=
  centerFlip (Sum.inl (tangentEdge 0 originBoundarySite
    (crossingDirection 0 originCrossingPlaq) (crossingDirection_ne 0 originCrossingPlaq)))

theorem originCrossingPlaq_action_eq_two :
    plaqAction (plaqTuple originCrossingPlaq.1) (glue 0 kineticWitnessHalf 1) = 2 := by
  unfold plaqAction
  rw [crossing_plaq_glue]
  unfold crossingFeature kineticWitnessHalf originBoundarySite
  rw [halfTransport_one, inv_one, mul_one, halfTransport_centerFlip]
  norm_num

theorem wilsonOSKernelDecomposition_kineticAction_ge_two :
    2 ≤ (wilsonOSKernelDecomposition 2 0).kineticAction
          (ofHalfConfig 0 kineticWitnessHalf) 1 ∧
      2 ≤ (wilsonOSKernelDecomposition 2 0).temporalAction
          (ofHalfConfig 0 kineticWitnessHalf) 1 := by
  have hkin : 2 ≤ (wilsonOSKernelDecomposition 2 0).kineticAction
      (ofHalfConfig 0 kineticWitnessHalf) 1 := by
    change 2 ≤ crossingAction 0 (glue 0 (toHalfConfig 0 (ofHalfConfig 0 kineticWitnessHalf))
      (toHalfConfig 0 1))
    rw [toHalfConfig_ofHalfConfig, toHalfConfig_one]
    unfold crossingAction
    have hle := Finset.single_le_sum
      (f := fun p : TorusPlaq 4 4 =>
        if CrossingPlaq 0 p then plaqAction (plaqTuple p) (glue 0 kineticWitnessHalf 1) else 0)
      (fun p _ => by
        split_ifs
        · exact plaqAction_nonneg (plaqTuple p) (glue 0 kineticWitnessHalf 1)
        · exact le_rfl)
      ( Finset.mem_univ originCrossingPlaq.1 )
    simpa only [if_pos originCrossingPlaq.2, originCrossingPlaq_action_eq_two] using hle
  refine ⟨hkin, ?_⟩
  rw [(wilsonOSKernelDecomposition 2 0).decomposition]
  have hsp1 := (wilsonOSKernelDecomposition 2 0).spatialAction_nonneg
    (ofHalfConfig 0 kineticWitnessHalf)
  have hsp2 := (wilsonOSKernelDecomposition 2 0).spatialAction_nonneg 1
  linarith

def internalPositivePlaq : TorusPlaq 4 4 :=
  (shift (0 : Site 4 4) 0, ⟨(1, 2), by decide⟩)

theorem internalPositivePlaq_isPositive :
    PositivePlaq 0 internalPositivePlaq := by
  simp [PositivePlaq, Crosses, internalPositivePlaq, shift, shiftBy]

def internalFirstEdge : InternalEdge (d := 4) (0 : Fin 4) :=
  ⟨(plaqTuple internalPositivePlaq 0).1,
    positivePlaq_support 0 internalPositivePlaq internalPositivePlaq_isPositive 0⟩

def spatialWitnessHalf : HalfConfig 2 (0 : Fin 4) :=
  centerFlip (Sum.inl internalFirstEdge)

theorem internalPositivePlaq_action_eq_two :
    plaqAction (plaqTuple internalPositivePlaq) (completion 0 spatialWitnessHalf) = 2 := by
  have hcongr : plaqAction (plaqTuple internalPositivePlaq) (completion 0 spatialWitnessHalf) =
      plaqAction (plaqTuple internalPositivePlaq)
        (centerFlip (plaqTuple internalPositivePlaq 0).1) := by
    apply plaqAction_congr_tuple
    intro i
    let ei : InternalEdge (d := 4) (0 : Fin 4) :=
      ⟨(plaqTuple internalPositivePlaq i).1,
        positivePlaq_support 0 internalPositivePlaq internalPositivePlaq_isPositive i⟩
    change completion 0 spatialWitnessHalf ei.1 =
      centerFlip internalFirstEdge.1 ei.1
    rw [completion_internal 0 spatialWitnessHalf ei]
    unfold spatialWitnessHalf internal
    by_cases h : ei = internalFirstEdge
    · rw [h]
      simp [centerFlip]
    · have hval : ei.1 ≠ internalFirstEdge.1 := fun hv => h (Subtype.ext hv)
      have hsum : (Sum.inl ei : HalfEdge (d := 4) 0) ≠ Sum.inl internalFirstEdge :=
        fun hs => h (Sum.inl.inj hs)
      simp [centerFlip, hval, hsum]
  rw [hcongr]
  change 1 - plaqObservable (plaqTuple internalPositivePlaq)
    (centerFlip (plaqTuple internalPositivePlaq 0).1) = 2
  rw [WilsonFiniteTorusSign.plaqObservable_centerFlip (by decide) internalPositivePlaq]
  norm_num

theorem wilsonOSKernelDecomposition_spatialAction_ge_four :
    4 ≤ (wilsonOSKernelDecomposition 2 0).spatialAction
          (ofHalfConfig 0 spatialWitnessHalf) := by
  change 4 ≤ 2 * halfAction 0 (toHalfConfig 0 (ofHalfConfig 0 spatialWitnessHalf))
  rw [toHalfConfig_ofHalfConfig]
  have hhalf : 2 ≤ halfAction 0 spatialWitnessHalf := by
    unfold halfAction positiveAction
    have hle := Finset.single_le_sum
      (f := fun p : TorusPlaq 4 4 =>
        if PositivePlaq 0 p then plaqAction (plaqTuple p) (completion 0 spatialWitnessHalf) else 0)
      (fun p _ => by
        split_ifs
        · exact plaqAction_nonneg (plaqTuple p) (completion 0 spatialWitnessHalf)
        · exact le_rfl)
      (Finset.mem_univ internalPositivePlaq)
    simpa only [if_pos internalPositivePlaq_isPositive,
      internalPositivePlaq_action_eq_two] using hle
  linarith

theorem wilsonOSKernelDecomposition_ne_trivial :
    (wilsonOSKernelDecomposition 2 0).spatialAction ≠
        (Constructive.trivialOSKernelDecomposition (GaugeGroup 2) (HalfLinkCard 0)).spatialAction ∧
      (wilsonOSKernelDecomposition 2 0).kineticAction ≠
        (Constructive.trivialOSKernelDecomposition (GaugeGroup 2) (HalfLinkCard 0)).kineticAction ∧
      (wilsonOSKernelDecomposition 2 0).temporalAction ≠
        (Constructive.trivialOSKernelDecomposition (GaugeGroup 2) (HalfLinkCard 0)).temporalAction ∧
      wilsonOSKernelDecomposition 2 0 ≠
        Constructive.trivialOSKernelDecomposition (GaugeGroup 2) (HalfLinkCard 0) := by
  have hsp := wilsonOSKernelDecomposition_spatialAction_ge_four
  have hkin := wilsonOSKernelDecomposition_kineticAction_ge_two.1
  have htemp := wilsonOSKernelDecomposition_kineticAction_ge_two.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h (ofHalfConfig 0 spatialWitnessHalf)
    simp only [Constructive.trivialOSKernelDecomposition] at h0
    linarith
  · intro h
    have h0 := congrFun (congrFun h (ofHalfConfig 0 kineticWitnessHalf)) 1
    simp only [Constructive.trivialOSKernelDecomposition] at h0
    linarith
  · intro h
    have h0 := congrFun (congrFun h (ofHalfConfig 0 kineticWitnessHalf)) 1
    simp only [Constructive.trivialOSKernelDecomposition] at h0
    linarith
  · intro h
    have h0 := congrFun (congrArg Constructive.OSKernelDecomposition.spatialAction h)
      (ofHalfConfig 0 spatialWitnessHalf)
    simp only [Constructive.trivialOSKernelDecomposition] at h0
    linarith

theorem exp_neg_beta_kineticAction_eq (ν : Fin 4) (β : ℝ)
    (U V : Fin (HalfLinkCard ν) → GaugeGroup N) :
    Real.exp (-β * (wilsonOSKernelDecomposition N ν).kineticAction U V) =
      Real.exp (-β * (Fintype.card (CrossingPlaquette ν) : ℝ)) *
        Real.exp (β * ∑ p : CrossingPlaquette ν,
          normalizedTrace (crossingFeature ν p (toHalfConfig ν U) *
            (crossingFeature ν p (toHalfConfig ν V))⁻¹)) := by
  change Real.exp (-β * crossingAction ν (glue ν (toHalfConfig ν U) (toHalfConfig ν V))) = _
  rw [crossingAction_glue, ← Real.exp_add]
  congr 1
  ring

theorem wilsonOSKernel_kinetic_psd (ν : Fin 4) {β : ℝ} (hβ : 0 ≤ β)
    (configs : Finset (Fin (HalfLinkCard ν) → GaugeGroup N))
    (φ : (Fin (HalfLinkCard ν) → GaugeGroup N) → ℂ) :
    0 ≤ (∑ U ∈ configs, ∑ V ∈ configs,
      (starRingEnd ℂ (φ U)) *
        Real.exp (-β * (wilsonOSKernelDecomposition N ν).kineticAction U V) * φ V).re := by
  let C : ℝ := Real.exp (-β * (Fintype.card (CrossingPlaquette ν) : ℝ))
  have hC : 0 ≤ C := le_of_lt (Real.exp_pos _)
  have hterm (U V : Fin (HalfLinkCard ν) → GaugeGroup N) :
      (starRingEnd ℂ (φ U) *
        (Real.exp (-β * (wilsonOSKernelDecomposition N ν).kineticAction U V) : ℂ) * φ V).re =
      C * (starRingEnd ℂ (φ U) *
        (Real.exp (β * ∑ p : CrossingPlaquette ν,
          normalizedTrace (crossingFeature ν p (toHalfConfig ν U) *
            (crossingFeature ν p (toHalfConfig ν V))⁻¹)) : ℂ) * φ V).re := by
    rw [exp_neg_beta_kineticAction_eq, re_star_mul_real_mul, re_star_mul_real_mul]
    dsimp [C]
    ring
  simp only [Complex.re_sum]
  simp_rw [hterm, ← Finset.mul_sum]
  apply mul_nonneg hC
  simpa only [Complex.re_sum] using
    complex_sum_exp_sum_normalizedTrace_nonneg configs φ
      (fun p U => crossingFeature ν p (toHalfConfig ν U)) hβ

theorem wilsonOSKernel_quadratic_nonneg (ν : Fin 4) {β : ℝ} (hβ : 0 ≤ β)
    (configs : Finset (Fin (HalfLinkCard ν) → GaugeGroup N))
    (ψ : (Fin (HalfLinkCard ν) → GaugeGroup N) → ℂ) :
    0 ≤ (∑ U ∈ configs, ∑ V ∈ configs,
      (starRingEnd ℂ (ψ U)) *
        Real.exp (-β * (wilsonOSKernelDecomposition N ν).temporalAction U V) * ψ V).re :=
  Constructive.transferMatrix_kernel_quadratic_nonneg (GaugeGroup N)
    (wilsonOSKernelDecomposition N ν) β configs ψ
    (wilsonOSKernel_kinetic_psd ν hβ configs)

theorem wilsonLinkReflectionGram_haar_real_nonneg (ν : Fin 4) {β : ℝ} (hβ : 0 ≤ β)
    {f : HalfConfig N ν → ℝ} (hf : WilsonPositivePairing.BoundedMeasurable f) :
    0 ≤ ∫ p : HalfConfig N ν × HalfConfig N ν,
      Real.exp (-β * wilsonGibbsAction (torusPlaquettes 4 4) (glue ν p.1 p.2)) *
        f p.1 * f p.2 ∂(halfMeasure N ν).prod (halfMeasure N ν) := by
  let Z : ℝ := partitionZ (configMeasure N (Edge 4 4)) (wilsonGibbsAction (torusPlaquettes 4 4)) β
  have hZ : 0 < Z := wilsonPartitionZ_pos (torusPlaquettes 4 4) β
  have hpos := actual_scalar_positive (N := N) ν hβ f hf
  unfold WilsonPositivePairing.scalarPairing doubledWeight at hpos
  have hid (p : HalfConfig N ν × HalfConfig N ν) :
      Real.exp (-β * wilsonGibbsAction (torusPlaquettes 4 4) (glue ν p.1 p.2)) *
        f p.1 * f p.2 =
      Z * (Z⁻¹ * Real.exp (-β * wilsonGibbsAction (torusPlaquettes 4 4) (glue ν p.1 p.2)) *
        f p.1 * f p.2) := by
    have hZne : Z ≠ 0 := ne_of_gt hZ
    field_simp [hZne]
  simp_rw [hid]
  rw [integral_const_mul]
  exact mul_nonneg (le_of_lt hZ) hpos

theorem wilsonLinkReflectionGram_haar_complex_nonneg (ν : Fin 4) {β : ℝ} (hβ : 0 ≤ β)
    {ψ : HalfConfig N ν → ℂ}
    (hψ_re : WilsonPositivePairing.BoundedMeasurable (fun X => (ψ X).re))
    (hψ_im : WilsonPositivePairing.BoundedMeasurable (fun X => (ψ X).im)) :
    0 ≤ ∫ p : HalfConfig N ν × HalfConfig N ν,
      (starRingEnd ℂ (ψ p.1) *
        (Real.exp (-β * wilsonGibbsAction (torusPlaquettes 4 4) (glue ν p.1 p.2)) : ℂ) *
        ψ p.2).re ∂(halfMeasure N ν).prod (halfMeasure N ν) := by
  let K : HalfConfig N ν × HalfConfig N ν → ℝ := fun p =>
    Real.exp (-β * wilsonGibbsAction (torusPlaquettes 4 4) (glue ν p.1 p.2))
  have hK : WilsonPositivePairing.BoundedMeasurable K := by
    have hR : Continuous (fun r : ℝ => Real.exp (-β * r)) := by fun_prop
    have hD := hR.comp (continuous_wilsonGibbsAction (N := N) (torusPlaquettes 4 4))
    have hcont : Continuous K := hD.comp (continuous_glue (N := N) ν)
    obtain ⟨M, _, hM⟩ := exists_abs_le K hcont
    exact ⟨hcont.measurable, ⟨M, hM⟩⟩
  have hsplit (p : HalfConfig N ν × HalfConfig N ν) :
      (starRingEnd ℂ (ψ p.1) * (K p : ℂ) * ψ p.2).re =
        (K p * (ψ p.1).re * (ψ p.2).re) + (K p * (ψ p.1).im * (ψ p.2).im) := by
    rw [re_star_mul_real_mul]
    ring
  change 0 ≤ ∫ p : HalfConfig N ν × HalfConfig N ν,
    (starRingEnd ℂ (ψ p.1) * (K p : ℂ) * ψ p.2).re ∂(halfMeasure N ν).prod (halfMeasure N ν)
  simp_rw [hsplit]
  rw [integral_add
    (WilsonPositivePairing.integrable_scalarPairing (halfMeasure N ν) hK hψ_re hψ_re)
    (WilsonPositivePairing.integrable_scalarPairing (halfMeasure N ν) hK hψ_im hψ_im)]
  exact add_nonneg
    (wilsonLinkReflectionGram_haar_real_nonneg ν hβ hψ_re)
    (wilsonLinkReflectionGram_haar_real_nonneg ν hβ hψ_im)

theorem wilsonOSKernel_singleton_one_eq_one (β : ℝ) :
    (∑ U ∈ ({1} : Finset (Fin (HalfLinkCard 0) → GaugeGroup 2)),
      ∑ V ∈ ({1} : Finset (Fin (HalfLinkCard 0) → GaugeGroup 2)),
        (starRingEnd ℂ (1 : ℂ)) *
          Real.exp (-β * (wilsonOSKernelDecomposition 2 0).temporalAction U V) * (1 : ℂ)).re = 1 := by
  simp [wilsonOSKernelDecomposition_zero_at_one]

theorem wilsonOSKernel_kinetic_witness_values :
    (wilsonOSKernelDecomposition 2 0).kineticAction 1 1 = 0 ∧
      2 ≤ (wilsonOSKernelDecomposition 2 0).kineticAction
        (ofHalfConfig 0 kineticWitnessHalf) 1 :=
  ⟨(wilsonOSKernelDecomposition_zero_at_one 0).2.2,
    wilsonOSKernelDecomposition_kineticAction_ge_two.1⟩

example {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ (∑ U ∈ ({1, ofHalfConfig 0 kineticWitnessHalf} :
          Finset (Fin (HalfLinkCard 0) → GaugeGroup 2)),
      ∑ V ∈ ({1, ofHalfConfig 0 kineticWitnessHalf} :
          Finset (Fin (HalfLinkCard 0) → GaugeGroup 2)),
        (starRingEnd ℂ (1 : ℂ)) *
          Real.exp (-β * (wilsonOSKernelDecomposition 2 0).temporalAction U V) * (1 : ℂ)).re :=
  wilsonOSKernel_quadratic_nonneg 0 hβ _ (fun _ => 1)

abbrev HalfLinkCardEven (d m : ℕ) [NeZero m] (ν : Fin d) : ℕ :=
  Fintype.card (HalfEdgeEven (d := d) m ν)

def halfEdgeEvenEquivFin (d m : ℕ) [NeZero m] (ν : Fin d) :
    HalfEdgeEven (d := d) m ν ≃ Fin (HalfLinkCardEven d m ν) :=
  Fintype.equivFin (HalfEdgeEven (d := d) m ν)

def toHalfConfigEven (d m : ℕ) [NeZero m] (ν : Fin d)
    (U : Fin (HalfLinkCardEven d m ν) → GaugeGroup N) :
    HalfConfigEven N (d := d) m ν :=
  fun e => U (halfEdgeEvenEquivFin d m ν e)

def ofHalfConfigEven (d m : ℕ) [NeZero m] (ν : Fin d)
    (X : HalfConfigEven N (d := d) m ν) :
    Fin (HalfLinkCardEven d m ν) → GaugeGroup N :=
  fun i => X ((halfEdgeEvenEquivFin d m ν).symm i)

@[simp] theorem toHalfConfigEven_ofHalfConfigEven (d m : ℕ) [NeZero m] (ν : Fin d)
    (X : HalfConfigEven N (d := d) m ν) :
    toHalfConfigEven d m ν (ofHalfConfigEven d m ν X) = X := by
  funext e
  simp [toHalfConfigEven, ofHalfConfigEven]

@[simp] theorem ofHalfConfigEven_toHalfConfigEven (d m : ℕ) [NeZero m] (ν : Fin d)
    (U : Fin (HalfLinkCardEven d m ν) → GaugeGroup N) :
    ofHalfConfigEven d m ν (toHalfConfigEven d m ν U) = U := by
  funext i
  simp [toHalfConfigEven, ofHalfConfigEven]

@[simp] theorem toHalfConfigEven_one (d m : ℕ) [NeZero m] (ν : Fin d) :
    toHalfConfigEven d m ν (1 : Fin (HalfLinkCardEven d m ν) → GaugeGroup N) = 1 :=
  rfl

@[simp] theorem ofHalfConfigEven_one (d m : ℕ) [NeZero m] (ν : Fin d) :
    ofHalfConfigEven d m ν (1 : HalfConfigEven N (d := d) m ν) = 1 :=
  rfl

theorem halfActionEven_nonneg {d m : ℕ} [NeZero m] (ν : Fin d)
    (X : HalfConfigEven N (d := d) m ν) :
    0 ≤ halfActionEven ν X := by
  unfold halfActionEven WilsonEvenTorusLinkReflection.positiveActionEven
  apply Finset.sum_nonneg
  intro p _
  split_ifs
  · exact plaqAction_nonneg (plaqTuple p) (completionEven ν X)
  · exact le_rfl

theorem crossingActionEven_glue_symm {d m : ℕ} [NeZero m] (ν : Fin d)
    (X Y : HalfConfigEven N (d := d) m ν) :
    crossingActionEven ν (glueEven ν X Y) = crossingActionEven ν (glueEven ν Y X) := by
  rw [crossingActionEven_glue, crossingActionEven_glue]
  refine congrArg (_ - ·) ?_
  apply Finset.sum_congr rfl
  intro p _
  exact trace_pair_symm (crossingFeatureEven ν p X) (crossingFeatureEven ν p Y)

def wilsonEvenOSKernelDecomposition (N d m : ℕ) [NeZero m] (ν : Fin d) :
    Constructive.OSKernelDecomposition (GaugeGroup N) (HalfLinkCardEven d m ν) where
  temporalAction U V :=
    wilsonGibbsAction (torusPlaquettes d (2 * m))
      (glueEven ν (toHalfConfigEven d m ν U) (toHalfConfigEven d m ν V))
  spatialAction U :=
    2 * halfActionEven ν (toHalfConfigEven d m ν U)
  kineticAction U V :=
    crossingActionEven ν (glueEven ν (toHalfConfigEven d m ν U) (toHalfConfigEven d m ν V))
  decomposition U V := by
    rw [wilsonAction_link_split_even, positiveActionEven_glue,
      linkReflectConfig_glueEven, positiveActionEven_glue]
    ring
  spatialAction_nonneg U :=
    mul_nonneg (by norm_num) (halfActionEven_nonneg ν (toHalfConfigEven d m ν U))
  kineticAction_symm U V :=
    crossingActionEven_glue_symm ν (toHalfConfigEven d m ν U) (toHalfConfigEven d m ν V)

theorem exp_neg_beta_kineticActionEven_eq {d m : ℕ} [NeZero m] (ν : Fin d) (β : ℝ)
    (U V : Fin (HalfLinkCardEven d m ν) → GaugeGroup N) :
    Real.exp (-β * (wilsonEvenOSKernelDecomposition N d m ν).kineticAction U V) =
      Real.exp (-β * (Fintype.card (CrossingPlaquetteEven (d := d) m ν) : ℝ)) *
        Real.exp (β * ∑ p : CrossingPlaquetteEven (d := d) m ν,
          normalizedTrace (crossingFeatureEven ν p (toHalfConfigEven d m ν U) *
            (crossingFeatureEven ν p (toHalfConfigEven d m ν V))⁻¹)) := by
  dsimp only [wilsonEvenOSKernelDecomposition]
  rw [crossingActionEven_glue, ← Real.exp_add]
  congr 1
  ring

theorem wilsonEvenOSKernel_kinetic_psd {d m : ℕ} [NeZero m] (ν : Fin d) {β : ℝ} (hβ : 0 ≤ β)
    (configs : Finset (Fin (HalfLinkCardEven d m ν) → GaugeGroup N))
    (φ : (Fin (HalfLinkCardEven d m ν) → GaugeGroup N) → ℂ) :
    0 ≤ (∑ U ∈ configs, ∑ V ∈ configs,
      (starRingEnd ℂ (φ U)) *
        Real.exp (-β * (wilsonEvenOSKernelDecomposition N d m ν).kineticAction U V) * φ V).re := by
  let C : ℝ := Real.exp (-β * (Fintype.card (CrossingPlaquetteEven (d := d) m ν) : ℝ))
  have hC : 0 ≤ C := le_of_lt (Real.exp_pos _)
  have hterm (U V : Fin (HalfLinkCardEven d m ν) → GaugeGroup N) :
      (starRingEnd ℂ (φ U) *
        (Real.exp (-β *
          (wilsonEvenOSKernelDecomposition N d m ν).kineticAction U V) : ℂ) * φ V).re =
      C * (starRingEnd ℂ (φ U) *
        (Real.exp (β * ∑ p : CrossingPlaquetteEven (d := d) m ν,
          normalizedTrace (crossingFeatureEven ν p (toHalfConfigEven d m ν U) *
            (crossingFeatureEven ν p (toHalfConfigEven d m ν V))⁻¹)) : ℂ) * φ V).re := by
    rw [exp_neg_beta_kineticActionEven_eq, re_star_mul_real_mul, re_star_mul_real_mul]
    dsimp [C]
    ring
  simp only [Complex.re_sum]
  simp_rw [hterm, ← Finset.mul_sum]
  apply mul_nonneg hC
  simpa only [Complex.re_sum] using
    complex_sum_exp_sum_normalizedTrace_nonneg configs φ
      (fun p U => crossingFeatureEven ν p (toHalfConfigEven d m ν U)) hβ

theorem wilsonEvenOSKernel_quadratic_nonneg {d m : ℕ} [NeZero m] (ν : Fin d) {β : ℝ} (hβ : 0 ≤ β)
    (configs : Finset (Fin (HalfLinkCardEven d m ν) → GaugeGroup N))
    (ψ : (Fin (HalfLinkCardEven d m ν) → GaugeGroup N) → ℂ) :
    0 ≤ (∑ U ∈ configs, ∑ V ∈ configs,
      (starRingEnd ℂ (ψ U)) *
        Real.exp (-β * (wilsonEvenOSKernelDecomposition N d m ν).temporalAction U V) * ψ V).re :=
  Constructive.transferMatrix_kernel_quadratic_nonneg (GaugeGroup N)
    (wilsonEvenOSKernelDecomposition N d m ν) β configs ψ
    (wilsonEvenOSKernel_kinetic_psd ν hβ configs)

theorem wilsonEvenLinkReflectionGram_haar_real_nonneg {d m : ℕ} [NeZero m] (ν : Fin d)
    {β : ℝ} (hβ : 0 ≤ β)
    {f : HalfConfigEven N (d := d) m ν → ℝ} (hf : WilsonPositivePairing.BoundedMeasurable f) :
    0 ≤ ∫ p : HalfConfigEven N (d := d) m ν × HalfConfigEven N (d := d) m ν,
      Real.exp (-β * wilsonGibbsAction (torusPlaquettes d (2 * m)) (glueEven ν p.1 p.2)) *
        f p.1 * f p.2 ∂(halfMeasureEven N m ν).prod (halfMeasureEven N m ν) := by
  let Z : ℝ :=
    partitionZ (configMeasure N (Edge d (2 * m))) (wilsonGibbsAction (torusPlaquettes d (2 * m))) β
  have hZ : 0 < Z := wilsonPartitionZ_pos (torusPlaquettes d (2 * m)) β
  have hpos := actual_scalar_positive_even (N := N) (d := d) (m := m) ν hβ f hf
  unfold WilsonPositivePairing.scalarPairing doubledWeightEven at hpos
  have hid (p : HalfConfigEven N (d := d) m ν × HalfConfigEven N (d := d) m ν) :
      Real.exp (-β * wilsonGibbsAction (torusPlaquettes d (2 * m)) (glueEven ν p.1 p.2)) *
        f p.1 * f p.2 =
      Z * (Z⁻¹ * Real.exp (-β * wilsonGibbsAction (torusPlaquettes d (2 * m))
        (glueEven ν p.1 p.2)) * f p.1 * f p.2) := by
    have hZne : Z ≠ 0 := ne_of_gt hZ
    field_simp [hZne]
  simp_rw [hid]
  rw [integral_const_mul]
  exact mul_nonneg (le_of_lt hZ) hpos

theorem wilsonEvenLinkReflectionGram_haar_complex_nonneg {d m : ℕ} [NeZero m] (ν : Fin d)
    {β : ℝ} (hβ : 0 ≤ β)
    {ψ : HalfConfigEven N (d := d) m ν → ℂ}
    (hψ_re : WilsonPositivePairing.BoundedMeasurable (fun X => (ψ X).re))
    (hψ_im : WilsonPositivePairing.BoundedMeasurable (fun X => (ψ X).im)) :
    0 ≤ ∫ p : HalfConfigEven N (d := d) m ν × HalfConfigEven N (d := d) m ν,
      (starRingEnd ℂ (ψ p.1) *
        (Real.exp (-β * wilsonGibbsAction (torusPlaquettes d (2 * m)) (glueEven ν p.1 p.2)) : ℂ) *
        ψ p.2).re ∂(halfMeasureEven N m ν).prod (halfMeasureEven N m ν) := by
  let K : HalfConfigEven N (d := d) m ν × HalfConfigEven N (d := d) m ν → ℝ := fun p =>
    Real.exp (-β * wilsonGibbsAction (torusPlaquettes d (2 * m)) (glueEven ν p.1 p.2))
  have hK : WilsonPositivePairing.BoundedMeasurable K := by
    have hR : Continuous (fun r : ℝ => Real.exp (-β * r)) := by fun_prop
    have hD := hR.comp (continuous_wilsonGibbsAction (N := N) (torusPlaquettes d (2 * m)))
    have hcont : Continuous K := hD.comp (continuous_glueEven (N := N) (d := d) (m := m) ν)
    obtain ⟨M, _, hM⟩ := exists_abs_le K hcont
    exact ⟨hcont.measurable, ⟨M, hM⟩⟩
  have hsplit (p : HalfConfigEven N (d := d) m ν × HalfConfigEven N (d := d) m ν) :
      (starRingEnd ℂ (ψ p.1) * (K p : ℂ) * ψ p.2).re =
        (K p * (ψ p.1).re * (ψ p.2).re) + (K p * (ψ p.1).im * (ψ p.2).im) := by
    rw [re_star_mul_real_mul]
    ring
  change 0 ≤ ∫ p : HalfConfigEven N (d := d) m ν × HalfConfigEven N (d := d) m ν,
    (starRingEnd ℂ (ψ p.1) * (K p : ℂ) * ψ p.2).re
      ∂(halfMeasureEven N m ν).prod (halfMeasureEven N m ν)
  simp_rw [hsplit]
  rw [integral_add
    (WilsonPositivePairing.integrable_scalarPairing (halfMeasureEven N m ν) hK hψ_re hψ_re)
    (WilsonPositivePairing.integrable_scalarPairing (halfMeasureEven N m ν) hK hψ_im hψ_im)]
  exact add_nonneg
    (wilsonEvenLinkReflectionGram_haar_real_nonneg ν hβ hψ_re)
    (wilsonEvenLinkReflectionGram_haar_real_nonneg ν hβ hψ_im)

example {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ (∑ U ∈ ({1} : Finset (Fin (HalfLinkCardEven 4 3 0) → GaugeGroup 2)),
      ∑ V ∈ ({1} : Finset (Fin (HalfLinkCardEven 4 3 0) → GaugeGroup 2)),
        (starRingEnd ℂ (1 : ℂ)) *
          Real.exp (-β *
            (wilsonEvenOSKernelDecomposition 2 4 3 0).temporalAction U V) * (1 : ℂ)).re :=
  wilsonEvenOSKernel_quadratic_nonneg (N := 2) (d := 4) (m := 3) 0 hβ _ (fun _ => 1)

assert_no_sorry sum_exp_dotKernel_nonneg
assert_no_sorry complex_sum_exp_sum_normalizedTrace_nonneg
assert_no_sorry wilsonOSKernelDecomposition
assert_no_sorry wilsonOSKernelDecomposition_ne_trivial
assert_no_sorry wilsonOSKernel_kinetic_psd
assert_no_sorry wilsonOSKernel_quadratic_nonneg
assert_no_sorry wilsonLinkReflectionGram_haar_complex_nonneg
assert_no_sorry wilsonEvenOSKernelDecomposition
assert_no_sorry wilsonEvenOSKernel_kinetic_psd
assert_no_sorry wilsonEvenOSKernel_quadratic_nonneg
assert_no_sorry wilsonEvenLinkReflectionGram_haar_real_nonneg
assert_no_sorry wilsonEvenLinkReflectionGram_haar_complex_nonneg

assert_pure_kernel sum_dotKernel_pow
assert_pure_kernel sum_exp_coefficient_nonneg
assert_pure_kernel sum_exp_dotKernel_nonneg
assert_pure_kernel sum_exp_sum_normalizedTrace_nonneg
assert_pure_kernel re_star_mul_real_mul
assert_pure_kernel complex_sum_exp_sum_normalizedTrace_nonneg
assert_pure_kernel halfEdgeEquivFin
assert_pure_kernel toHalfConfig
assert_pure_kernel ofHalfConfig
assert_pure_kernel halfAction_nonneg
assert_pure_kernel crossingAction_glue_symm
assert_pure_kernel wilsonOSKernelDecomposition
assert_pure_kernel glue_one_one
assert_pure_kernel completion_one
assert_pure_kernel wilsonOSKernelDecomposition_zero_at_one
assert_pure_kernel originCrossingPlaq_action_eq_two
assert_pure_kernel wilsonOSKernelDecomposition_kineticAction_ge_two
assert_pure_kernel internalPositivePlaq_action_eq_two
assert_pure_kernel wilsonOSKernelDecomposition_spatialAction_ge_four
assert_pure_kernel wilsonOSKernelDecomposition_ne_trivial
assert_pure_kernel exp_neg_beta_kineticAction_eq
assert_pure_kernel wilsonOSKernel_kinetic_psd
assert_pure_kernel wilsonOSKernel_quadratic_nonneg
assert_pure_kernel wilsonLinkReflectionGram_haar_real_nonneg
assert_pure_kernel wilsonLinkReflectionGram_haar_complex_nonneg
assert_pure_kernel wilsonOSKernel_singleton_one_eq_one
assert_pure_kernel halfEdgeEvenEquivFin
assert_pure_kernel toHalfConfigEven
assert_pure_kernel ofHalfConfigEven
assert_pure_kernel halfActionEven_nonneg
assert_pure_kernel crossingActionEven_glue_symm
assert_pure_kernel wilsonEvenOSKernelDecomposition
assert_pure_kernel exp_neg_beta_kineticActionEven_eq
assert_pure_kernel wilsonEvenOSKernel_kinetic_psd
assert_pure_kernel wilsonEvenOSKernel_quadratic_nonneg
assert_pure_kernel wilsonEvenLinkReflectionGram_haar_real_nonneg
assert_pure_kernel wilsonEvenLinkReflectionGram_haar_complex_nonneg

@[deprecated wilsonLinkReflectionGram_haar_real_nonneg (since := "2026-10-17")]
alias wilsonTransferKernel_haar_real_nonneg := wilsonLinkReflectionGram_haar_real_nonneg

@[deprecated wilsonLinkReflectionGram_haar_complex_nonneg (since := "2026-10-17")]
alias wilsonTransferKernel_haar_complex_nonneg := wilsonLinkReflectionGram_haar_complex_nonneg

@[deprecated wilsonEvenLinkReflectionGram_haar_real_nonneg (since := "2026-10-17")]
alias wilsonEvenTransferKernel_haar_real_nonneg := wilsonEvenLinkReflectionGram_haar_real_nonneg

@[deprecated wilsonEvenLinkReflectionGram_haar_complex_nonneg (since := "2026-10-17")]
alias wilsonEvenTransferKernel_haar_complex_nonneg :=
  wilsonEvenLinkReflectionGram_haar_complex_nonneg

@[deprecated wilsonOSKernel_kinetic_witness_values (since := "2026-10-17")]
alias wilsonOSKernel_kinetic_negative_beta_control := wilsonOSKernel_kinetic_witness_values

end PhysProof.WilsonOSTransferKernel
