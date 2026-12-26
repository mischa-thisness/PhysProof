/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import Mathlib.MeasureTheory.Integral.Pi
public import OSReconstruction.Wightman.Reconstruction.DenseCLM
public import Mathlib.LinearAlgebra.Complex.Module
public import OSReconstruction.SCV.DistributionalUniqueness
public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceDensity

@[expose] public section

noncomputable section

open scoped Topology FourierTransform BoundedContinuousFunction
open Set MeasureTheory Filter

attribute [local instance 101] secondCountableTopologyEither_of_left

namespace OSReconstruction

/-- Closed positive orthant in the finite Euclidean time variables. -/
def section43TimePositiveRegion (n : ℕ) : Set (Fin n → ℝ) :=
  {τ | ∀ i : Fin n, 0 ≤ τ i}

/-- Strict positive orthant in the finite Euclidean time variables. -/
def section43TimeStrictPositiveRegion (n : ℕ) : Set (Fin n → ℝ) :=
  {τ | ∀ i : Fin n, 0 < τ i}

/-- The one-sided collar around the finite-time positive orthant. -/
def section43TimePositiveThickening (n : ℕ) (ε : ℝ) : Set (Fin n → ℝ) :=
  {τ | ∀ i : Fin n, -ε ≤ τ i}

/-- Product cutoff for the finite-time positive orthant.  It is one on the
closed positive orthant and vanishes once any coordinate is at most `-1`. -/
noncomputable def section43TimePositiveCutoff (n : ℕ) :
    (Fin n → ℝ) → ℂ :=
  fun τ => ∏ i : Fin n, (SCV.smoothCutoff (τ i) : ℂ)

/-- The finite-time positive cutoff is exactly `1` on the closed positive
orthant. -/
theorem section43TimePositiveCutoff_eq_one_of_mem
    {n : ℕ} {τ : Fin n → ℝ}
    (hτ : τ ∈ section43TimePositiveRegion n) :
    section43TimePositiveCutoff n τ = 1 := by
  rw [section43TimePositiveCutoff]
  apply Finset.prod_eq_one
  intro i _hi
  have hi : 0 ≤ τ i := hτ i
  rw [SCV.smoothCutoff_one_of_nonneg hi]
  simp

/-- The finite-time positive cutoff vanishes when one coordinate lies at or
below `-1`. -/
theorem section43TimePositiveCutoff_eq_zero_of_time_le_neg_one
    {n : ℕ} {τ : Fin n → ℝ} {i : Fin n}
    (hi : τ i ≤ -1) :
    section43TimePositiveCutoff n τ = 0 := by
  rw [section43TimePositiveCutoff]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by
    rw [SCV.smoothCutoff_zero_of_le_neg_one hi]
    simp)

/-- The finite-time positive cutoff vanishes outside the unit one-sided
collar. -/
theorem section43TimePositiveCutoff_eq_zero_of_not_mem_thickening_one
    {n : ℕ} {τ : Fin n → ℝ}
    (hτ : τ ∉ section43TimePositiveThickening n 1) :
    section43TimePositiveCutoff n τ = 0 := by
  rw [section43TimePositiveThickening] at hτ
  rcases not_forall.mp hτ with ⟨i, hi_not⟩
  have hi : τ i < -1 := not_le.mp hi_not
  exact section43TimePositiveCutoff_eq_zero_of_time_le_neg_one
    (n := n) (τ := τ) (i := i) (le_of_lt hi)

/-- The finite-time product cutoff has temperate growth. -/
theorem section43TimePositiveCutoff_hasTemperateGrowth
    (n : ℕ) :
    Function.HasTemperateGrowth (section43TimePositiveCutoff n) := by
  classical
  change Function.HasTemperateGrowth
    (fun τ : Fin n → ℝ => ∏ i : Fin n, (SCV.smoothCutoff (τ i) : ℂ))
  let factor : Fin n → (Fin n → ℝ) → ℂ := fun i τ =>
    (SCV.smoothCutoff (τ i) : ℂ)
  have hfactor : ∀ i : Fin n, Function.HasTemperateGrowth (factor i) := by
    intro i
    have hcoord : Function.HasTemperateGrowth (fun τ : Fin n → ℝ => τ i) := by
      change Function.HasTemperateGrowth
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n)
          (φ := fun _ => ℝ) i)
      exact (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n)
        (φ := fun _ => ℝ) i).hasTemperateGrowth
    simpa [factor, Function.comp_def] using
      SCV.smoothCutoff_complex_hasTemperateGrowth.comp hcoord
  have hprod : Function.HasTemperateGrowth
      (fun τ : Fin n → ℝ => ∏ i : Fin n, factor i τ) := by
    let P : Finset (Fin n) → Prop := fun s =>
      Function.HasTemperateGrowth
        (fun τ : Fin n → ℝ => ∏ i ∈ s, factor i τ)
    change P Finset.univ
    refine Finset.induction_on (Finset.univ : Finset (Fin n)) ?empty ?insert
    · simp [P, Function.HasTemperateGrowth.const]
    · intro a s has ih
      have ha : Function.HasTemperateGrowth (factor a) := hfactor a
      have hs : Function.HasTemperateGrowth
          (fun τ : Fin n → ℝ => ∏ i ∈ s, factor i τ) := ih
      simp only [P, Finset.prod_insert has]
      change Function.HasTemperateGrowth
        (factor a * fun τ : Fin n → ℝ => ∏ i ∈ s, factor i τ)
      exact ha.mul hs
  simpa [factor] using hprod

/-- Pure tensor of one-variable time Schwartz functions. -/
noncomputable def section43TimeProductTensor
    {n : ℕ} (fs : Fin n → SchwartzMap ℝ ℂ) :
    SchwartzMap (Fin n → ℝ) ℂ :=
  SchwartzMap.productTensor fs

/-- Translate a one-dimensional Schwartz function:
`(section43TranslateSchwartzReal t₀ f)(x) = f (x + t₀)`. -/
def section43TranslateSchwartzReal (t₀ : ℝ) (f : SchwartzMap ℝ ℂ) :
    SchwartzMap ℝ ℂ :=
  ⟨fun x => f (x + t₀),
   f.smooth'.comp (contDiff_id.add contDiff_const),
   fun k n => by
     obtain ⟨Ck, hCk⟩ := f.decay' k n
     obtain ⟨C0, hC0⟩ := f.decay' 0 n
     have hderiv : ∀ x, iteratedFDeriv ℝ n (fun z => f.toFun (z + t₀)) x =
         iteratedFDeriv ℝ n f.toFun (x + t₀) :=
       fun x => iteratedFDeriv_comp_add_right n t₀ x
     have hC0' : ∀ y, ‖iteratedFDeriv ℝ n f.toFun y‖ ≤ C0 := by
       intro y
       have := hC0 y
       simp [pow_zero] at this
       linarith
     refine ⟨2 ^ (k - 1) * (Ck + ‖t₀‖ ^ k * C0), fun x => ?_⟩
     show ‖x‖ ^ k *
       ‖iteratedFDeriv ℝ n (fun z => f.toFun (z + t₀)) x‖ ≤ _
     rw [hderiv]
     have hnorm_x : ‖x‖ ≤ ‖x + t₀‖ + ‖t₀‖ := by
       calc
         ‖x‖ = ‖(x + t₀) - t₀‖ := by ring_nf
         _ ≤ ‖x + t₀‖ + ‖t₀‖ := norm_sub_le _ _
     calc
       ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f.toFun (x + t₀)‖
           ≤ (‖x + t₀‖ + ‖t₀‖) ^ k *
             ‖iteratedFDeriv ℝ n f.toFun (x + t₀)‖ := by
             gcongr
       _ ≤ (2 ^ (k - 1) * (‖x + t₀‖ ^ k + ‖t₀‖ ^ k)) *
             ‖iteratedFDeriv ℝ n f.toFun (x + t₀)‖ := by
             gcongr
             exact add_pow_le (norm_nonneg _) (norm_nonneg _) k
       _ = 2 ^ (k - 1) *
             (‖x + t₀‖ ^ k *
                ‖iteratedFDeriv ℝ n f.toFun (x + t₀)‖ +
              ‖t₀‖ ^ k *
                ‖iteratedFDeriv ℝ n f.toFun (x + t₀)‖) := by
             ring
       _ ≤ 2 ^ (k - 1) * (Ck + ‖t₀‖ ^ k * C0) := by
             gcongr
             · exact hCk (x + t₀)
             · exact hC0' (x + t₀)⟩

@[simp] theorem section43TranslateSchwartzReal_apply
    (t₀ : ℝ) (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    section43TranslateSchwartzReal t₀ f x = f (x + t₀) := rfl

/-- Identify finite time tuples with tuples of one-point time functions, so the
existing product-tensor density theorem at `d = 0` can be transported to
`SchwartzMap (Fin n → ℝ) ℂ`. -/
noncomputable def section43TimeAsOnePointCLE (n : ℕ) :
    (Fin n → ℝ) ≃L[ℝ] (Fin n → Fin 1 → ℝ) :=
  ContinuousLinearEquiv.piCongrRight
    (fun _ : Fin n => (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm)

@[simp] theorem section43TimeAsOnePointCLE_apply
    (n : ℕ) (x : Fin n → ℝ) (i : Fin n) (j : Fin 1) :
    section43TimeAsOnePointCLE n x i j = x i := by
  simp [section43TimeAsOnePointCLE, ContinuousLinearEquiv.piCongrRight]

@[simp] theorem section43TimeAsOnePointCLE_symm_apply
    (n : ℕ) (x : Fin n → Fin 1 → ℝ) (i : Fin n) :
    (section43TimeAsOnePointCLE n).symm x i = x i 0 := by
  change (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ) (x i) = x i 0
  simp [ContinuousLinearEquiv.coe_funUnique]

/-- Pulling a one-point-coordinate product tensor back to ordinary time
coordinates is the product tensor of the pulled-back one-variable factors. -/
theorem section43TimeAsOnePoint_symm_productTensor
    {n : ℕ} (fs : Fin n → SchwartzMap (Fin 1 → ℝ) ℂ) :
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (section43TimeAsOnePointCLE n)
        (SchwartzMap.productTensor fs)
      =
    section43TimeProductTensor
      (fun i : Fin n =>
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
          (fs i)) := by
  ext x
  simp only [section43TimeProductTensor, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    SchwartzMap.productTensor_apply, Function.comp_apply]
  refine Finset.prod_congr rfl ?_
  intro i _hi
  congr 1

/-- The span of ordinary finite-time product tensors is dense in the finite-time
Schwartz space.  This is `productTensor_span_dense 0 n` transported from
one-point spacetime coordinates to ordinary real time coordinates. -/
theorem section43_timeProductTensor_span_dense (n : ℕ) :
    Dense
      (((Submodule.span ℂ
        {F : SchwartzMap (Fin n → ℝ) ℂ |
          ∃ fs : Fin n → SchwartzMap ℝ ℂ,
            F = section43TimeProductTensor fs}) :
        Submodule ℂ (SchwartzMap (Fin n → ℝ) ℂ)) :
        Set (SchwartzMap (Fin n → ℝ) ℂ)) := by
  let A := SchwartzMap (Fin n → ℝ) ℂ
  let B := SchwartzMap (Fin n → Fin 1 → ℝ) ℂ
  let P : Set A :=
    {F : A | ∃ fs : Fin n → SchwartzMap ℝ ℂ,
      F = section43TimeProductTensor fs}
  let M : Submodule ℂ A := Submodule.span ℂ P
  let P0 : Set B :=
    {F : B | ∃ fs : Fin n → SchwartzMap (Fin 1 → ℝ) ℂ,
      F = SchwartzMap.productTensor fs}
  let M0 : Submodule ℂ B := Submodule.span ℂ P0
  let toA : B →L[ℂ] A :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (section43TimeAsOnePointCLE n)
  let toB : A →L[ℂ] B :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (section43TimeAsOnePointCLE n).symm
  change Dense (M : Set A)
  have hM0_dense : Dense (M0 : Set B) := by
    simpa [M0, P0, B, SchwartzNPointSpace, NPointSpacetime] using
      productTensor_span_dense 0 n
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  apply Submodule.eq_top_iff'.mpr
  intro x
  let preM : Submodule ℂ B := M.topologicalClosure.comap toA.toLinearMap
  have hM0_le : M0 ≤ preM := by
    refine Submodule.span_le.mpr ?_
    intro y hy
    rcases hy with ⟨fs, rfl⟩
    change toA (SchwartzMap.productTensor fs) ∈ M.topologicalClosure
    have hP : toA (SchwartzMap.productTensor fs) ∈ P := by
      refine ⟨fun i : Fin n =>
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm (fs i), ?_⟩
      exact section43TimeAsOnePoint_symm_productTensor fs
    exact M.le_topologicalClosure (Submodule.subset_span hP)
  have hpre_closed : IsClosed (preM : Set B) := by
    change IsClosed {y : B | toA y ∈ (M.topologicalClosure : Set A)}
    exact M.isClosed_topologicalClosure.preimage toA.continuous
  have htop_le_pre : (⊤ : Submodule ℂ B) ≤ preM := by
    have hclosure : M0.topologicalClosure ≤ preM :=
      M0.topologicalClosure_minimal hM0_le hpre_closed
    rwa [(Submodule.dense_iff_topologicalClosure_eq_top).mp hM0_dense] at hclosure
  have hxpre : toB x ∈ preM := htop_le_pre trivial
  change toA (toB x) ∈ M.topologicalClosure at hxpre
  have hback : toA (toB x) = x := by
    ext y
    rfl
  rwa [hback] at hxpre

/-- A compact subset of the strict positive half-line has a positive lower
margin from the boundary. -/
theorem exists_positive_margin_of_isCompact_subset_Ioi
    {K : Set ℝ} (hK_compact : IsCompact K) (hK_pos : K ⊆ Set.Ioi (0 : ℝ)) :
    ∃ δ > 0, K ⊆ Set.Ici δ := by
  classical
  by_cases hne : K.Nonempty
  · obtain ⟨x0, hx0, hx0_min⟩ :=
      hK_compact.exists_isMinOn hne continuous_id.continuousOn
    have hx0_pos : 0 < x0 := hK_pos hx0
    refine ⟨x0 / 2, by linarith, ?_⟩
    intro x hx
    have hle : x0 ≤ x := isMinOn_iff.mp hx0_min x hx
    exact Set.mem_Ici.mpr (by linarith)
  · refine ⟨1, by norm_num, ?_⟩
    intro x hx
    exact False.elim (hne ⟨x, hx⟩)

/-- A compact Schwartz source supported in the strict positive time orthant. -/
structure Section43CompactStrictPositiveTimeSource (n : ℕ) where
  f : SchwartzMap (Fin n → ℝ) ℂ
  positive :
    tsupport (f : (Fin n → ℝ) → ℂ) ⊆
      section43TimeStrictPositiveRegion n
  compact : HasCompactSupport (f : (Fin n → ℝ) → ℂ)

namespace Section43CompactStrictPositiveTimeSource

theorem ext_f {n : ℕ}
    {g h : Section43CompactStrictPositiveTimeSource n}
    (hf : g.f = h.f) : g = h := by
  cases g
  cases h
  simp at hf
  subst hf
  rfl

theorem f_injective (n : ℕ) :
    Function.Injective
      (fun g : Section43CompactStrictPositiveTimeSource n => g.f) := by
  intro g h hf
  exact ext_f hf

instance (n : ℕ) : Zero (Section43CompactStrictPositiveTimeSource n) where
  zero :=
    { f := 0
      positive := by
        intro t ht
        exfalso
        simpa only [FunLike.coe_zero, tsupport_zero, Set.mem_empty_iff_false] using ht
      compact := by
        change HasCompactSupport (0 : (Fin n → ℝ) → ℂ)
        exact HasCompactSupport.zero }

instance (n : ℕ) : Add (Section43CompactStrictPositiveTimeSource n) where
  add g h :=
    { f := g.f + h.f
      positive := by
        intro t ht
        have ht' := tsupport_add (g.f : (Fin n → ℝ) → ℂ)
          (h.f : (Fin n → ℝ) → ℂ) ht
        exact ht'.elim (fun hg => g.positive hg) (fun hh => h.positive hh)
      compact := by
        change HasCompactSupport
          ((g.f : (Fin n → ℝ) → ℂ) + (h.f : (Fin n → ℝ) → ℂ))
        exact HasCompactSupport.add g.compact h.compact }

set_option maxHeartbeats 800000 in
instance (n : ℕ) : SMul ℕ (Section43CompactStrictPositiveTimeSource n) where
  smul m g :=
    { f := (m : ℂ) • g.f
      positive := by
        exact
          (tsupport_smul_subset_right
            (fun _ : Fin n → ℝ => (m : ℂ))
            (g.f : (Fin n → ℝ) → ℂ)).trans g.positive
      compact := by
        change HasCompactSupport
          ((fun _ : Fin n → ℝ => (m : ℂ)) *
            (g.f : (Fin n → ℝ) → ℂ))
        exact
          HasCompactSupport.smul_left
            (f := fun _ : Fin n → ℝ => (m : ℂ))
            (f' := (g.f : (Fin n → ℝ) → ℂ)) g.compact }

set_option maxHeartbeats 800000 in
instance (n : ℕ) : AddCommMonoid (Section43CompactStrictPositiveTimeSource n) :=
  Function.Injective.addCommMonoid
    (fun g : Section43CompactStrictPositiveTimeSource n => g.f)
    (f_injective n) rfl
    (by intro g h; rfl)
    (by
      intro g m
      change (m : ℂ) • g.f = m • g.f
      rw [Nat.cast_smul_eq_nsmul ℂ])

set_option maxHeartbeats 800000 in
instance (n : ℕ) : SMul ℂ (Section43CompactStrictPositiveTimeSource n) where
  smul c g :=
    { f := c • g.f
      positive := by
        exact
          (tsupport_smul_subset_right
            (fun _ : Fin n → ℝ => c)
            (g.f : (Fin n → ℝ) → ℂ)).trans g.positive
      compact := by
        change HasCompactSupport
          ((fun _ : Fin n → ℝ => c) * (g.f : (Fin n → ℝ) → ℂ))
        exact
          HasCompactSupport.smul_left
            (f := fun _ : Fin n → ℝ => c)
            (f' := (g.f : (Fin n → ℝ) → ℂ)) g.compact }

def fAddMonoidHom (n : ℕ) :
    Section43CompactStrictPositiveTimeSource n →+
      SchwartzMap (Fin n → ℝ) ℂ where
  toFun := fun g => g.f
  map_zero' := rfl
  map_add' := by intro g h; rfl

set_option maxHeartbeats 800000 in
instance (n : ℕ) : Module ℂ (Section43CompactStrictPositiveTimeSource n) :=
  Function.Injective.module ℂ (fAddMonoidHom n)
    (by
      intro g h hf
      exact (f_injective n) hf)
    (by intro c g; rfl)

end Section43CompactStrictPositiveTimeSource

/-- The real-linear functional whose exponential gives the finite-time
Laplace kernel for a fixed source-time vector `τ`. -/
noncomputable def section43TimeLaplaceLinearMap
    (n : ℕ) (τ : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℂ where
  toFun := fun σ => -(∑ i : Fin n, (τ i : ℂ) * (σ i : ℂ))
  map_add' := by
    intro σ σ'
    simp only [Pi.add_apply, Complex.ofReal_add, mul_add]
    rw [Finset.sum_add_distrib]
    ring
  map_smul' := by
    intro c σ
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    calc
      -(∑ i : Fin n, (τ i : ℂ) * ((c : ℂ) * (σ i : ℂ)))
          = -(∑ i : Fin n, (c : ℂ) * ((τ i : ℂ) * (σ i : ℂ))) := by
              congr 1
              exact Finset.sum_congr rfl (fun i _hi => by ring)
      _ = (RingHom.id ℝ) c • -(∑ i : Fin n, (τ i : ℂ) * (σ i : ℂ)) := by
              simp [Finset.mul_sum]

/-- Continuous version of the finite-time Laplace linear functional. -/
noncomputable def section43TimeLaplaceLinearCLM
    (n : ℕ) (τ : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℂ :=
  ContinuousLinearMap.mk (section43TimeLaplaceLinearMap n τ) (by
    have hcont :
        Continuous fun σ : Fin n → ℝ =>
          -(∑ i : Fin n, (τ i : ℂ) * (σ i : ℂ)) := by
      fun_prop
    simpa [section43TimeLaplaceLinearMap] using hcont)

@[simp] theorem section43TimeLaplaceLinearCLM_apply
    (n : ℕ) (τ σ : Fin n → ℝ) :
    section43TimeLaplaceLinearCLM n τ σ =
      -(∑ i : Fin n, (τ i : ℂ) * (σ i : ℂ)) := rfl

/-- The topological support of a product tensor is contained in the product of
the topological supports of its one-variable compact factors. -/
theorem tsupport_section43TimeProductTensor_subset_pi_tsupport
    {n : ℕ} (gs : Fin n → Section43CompactPositiveTimeSource1D) :
    tsupport
      ((section43TimeProductTensor (fun i : Fin n => (gs i).f) :
          SchwartzMap (Fin n → ℝ) ℂ) : (Fin n → ℝ) → ℂ)
      ⊆ {x | ∀ i : Fin n, x i ∈ tsupport ((gs i).f : ℝ → ℂ)} := by
  intro x hx i
  by_contra hxi
  have hlocal :
      ((gs i).f : ℝ → ℂ) =ᶠ[𝓝 (x i)] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp hxi
  have hcoord :
      Tendsto (fun y : Fin n → ℝ => y i) (𝓝 x) (𝓝 (x i)) :=
    (continuous_apply i).continuousAt
  have hlocal_pi :
      ∀ᶠ y in 𝓝 x, (gs i).f (y i) = 0 :=
    hcoord.eventually hlocal
  have hprod_zero :
      ((section43TimeProductTensor (fun i : Fin n => (gs i).f) :
          SchwartzMap (Fin n → ℝ) ℂ) : (Fin n → ℝ) → ℂ) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hlocal_pi] with y hy
    rw [section43TimeProductTensor, SchwartzMap.productTensor_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hy
  exact (notMem_tsupport_iff_eventuallyEq.mpr hprod_zero) hx

/-- A product tensor of compact one-variable strict-positive time sources has
compact support in finite time space. -/
theorem hasCompactSupport_section43TimeProductTensor
    {n : ℕ} (gs : Fin n → Section43CompactPositiveTimeSource1D) :
    HasCompactSupport
      ((section43TimeProductTensor (fun i : Fin n => (gs i).f) :
          SchwartzMap (Fin n → ℝ) ℂ) : (Fin n → ℝ) → ℂ) := by
  let K : Set (Fin n → ℝ) :=
    Set.pi Set.univ (fun i : Fin n => tsupport ((gs i).f : ℝ → ℂ))
  have hKcompact : IsCompact K := by
    exact isCompact_univ_pi (fun i => (gs i).compact.isCompact)
  refine HasCompactSupport.of_support_subset_isCompact hKcompact ?_
  intro x hx
  have hx_tsupport :
      x ∈ tsupport
        ((section43TimeProductTensor (fun i : Fin n => (gs i).f) :
            SchwartzMap (Fin n → ℝ) ℂ) : (Fin n → ℝ) → ℂ) :=
    subset_tsupport _ hx
  have hxKset :
      x ∈ {x | ∀ i : Fin n, x i ∈ tsupport ((gs i).f : ℝ → ℂ)} :=
    tsupport_section43TimeProductTensor_subset_pi_tsupport gs hx_tsupport
  simpa [K, Set.pi] using hxKset

/-- The product of one-variable compact strict-positive time sources is a
compact strict-positive source in the finite time variables. -/
noncomputable def section43TimeProductSource
    {n : ℕ} (gs : Fin n → Section43CompactPositiveTimeSource1D) :
    Section43CompactStrictPositiveTimeSource n :=
  { f := section43TimeProductTensor (fun i : Fin n => (gs i).f)
    positive := by
      intro x hx i
      exact (gs i).positive
        (tsupport_section43TimeProductTensor_subset_pi_tsupport gs hx i)
    compact := hasCompactSupport_section43TimeProductTensor gs }

/-- Translating a one-dimensional compact strict-positive source to the right
by a nonnegative amount keeps it a compact strict-positive source. -/
noncomputable def section43CompactPositiveTimeSource1D_translateRight
    (g : Section43CompactPositiveTimeSource1D) (a : ℝ) (ha : 0 ≤ a) :
    Section43CompactPositiveTimeSource1D :=
  { f := section43TranslateSchwartzReal (-a) g.f
    positive := by
      intro x hx
      have hx_pre :
          x + (-a) ∈ tsupport (g.f : ℝ → ℂ) := by
        change x ∈ tsupport ((g.f : SchwartzMap ℝ ℂ) ∘ fun y : ℝ => y + (-a)) at hx
        exact tsupport_comp_subset_preimage
          (g.f : ℝ → ℂ)
          (f := fun y : ℝ => y + (-a))
          (Homeomorph.addRight (-a)).continuous hx
      have hpre : 0 < x + (-a) := g.positive hx_pre
      have hxa : a < x := by
        linarith
      exact lt_of_le_of_lt ha hxa
    compact := by
      change HasCompactSupport ((g.f : SchwartzMap ℝ ℂ) ∘ fun y : ℝ => y + (-a))
      simpa [Function.comp_def] using
        g.compact.comp_homeomorph (Homeomorph.addRight (-a)) }

/-- A translated finite product source is the product of the translated
one-dimensional sources. -/
theorem section43TimeProductSource_translateRight_apply
    {m : ℕ}
    (gs : Fin m → Section43CompactPositiveTimeSource1D)
    (a : Fin m → ℝ) (ha : ∀ i : Fin m, 0 ≤ a i)
    (x : Fin m → ℝ) :
    (SCV.translateSchwartz (-a) (section43TimeProductSource gs).f) x =
      (section43TimeProductSource
        (fun i : Fin m =>
          section43CompactPositiveTimeSource1D_translateRight
            (gs i) (a i) (ha i))).f x := by
  rw [SCV.translateSchwartz_apply]
  change
    (section43TimeProductTensor (fun i : Fin m => (gs i).f)) (x + -a) =
      (section43TimeProductTensor
        (fun i : Fin m =>
          (section43CompactPositiveTimeSource1D_translateRight
            (gs i) (a i) (ha i)).f)) x
  rw [section43TimeProductTensor, SchwartzMap.productTensor_apply,
    section43TimeProductTensor, SchwartzMap.productTensor_apply]
  refine Finset.prod_congr rfl ?_
  intro i _hi
  simp [Pi.add_apply, section43CompactPositiveTimeSource1D_translateRight]

/-- The multitime Laplace integrand of a product source factors coordinatewise.
This is the finite-product Fubini calculation needed for the product-source
representative theorem. -/
theorem section43TimeProductSource_integral_eq_product_raw
    {n : ℕ} (gs : Fin n → Section43CompactPositiveTimeSource1D)
    (σ : Fin n → ℝ) :
    (∫ τ : Fin n → ℝ,
      Complex.exp (-(∑ i : Fin n, (τ i : ℂ) * (σ i : ℂ))) *
        (section43TimeProductSource gs).f τ) =
      ∏ i : Fin n,
        ∫ t : ℝ, Complex.exp (-(t : ℂ) * (σ i : ℂ)) * (gs i).f t := by
  have hpoint :
      (fun τ : Fin n → ℝ =>
        Complex.exp (-(∑ i : Fin n, (τ i : ℂ) * (σ i : ℂ))) *
          (section43TimeProductSource gs).f τ)
        =
      (fun τ : Fin n → ℝ =>
        ∏ i : Fin n,
          Complex.exp (-(τ i : ℂ) * (σ i : ℂ)) * (gs i).f (τ i)) := by
    funext τ
    have hexp :
        Complex.exp (-(∑ i : Fin n, (τ i : ℂ) * (σ i : ℂ))) =
          ∏ i : Fin n, Complex.exp (-(τ i : ℂ) * (σ i : ℂ)) := by
      calc
        Complex.exp (-(∑ i : Fin n, (τ i : ℂ) * (σ i : ℂ)))
            = Complex.exp (∑ i : Fin n, -(τ i : ℂ) * (σ i : ℂ)) := by
                congr 1
                rw [← Finset.sum_neg_distrib]
                exact Finset.sum_congr rfl (fun i _hi => by ring)
        _ = ∏ i : Fin n, Complex.exp (-(τ i : ℂ) * (σ i : ℂ)) := by
                exact Complex.exp_sum Finset.univ
                  (fun i : Fin n => -(τ i : ℂ) * (σ i : ℂ))
    change
      Complex.exp (-(∑ i : Fin n, (τ i : ℂ) * (σ i : ℂ))) *
          ((SchwartzMap.productTensor (fun i : Fin n => (gs i).f) :
              SchwartzMap (Fin n → ℝ) ℂ) τ) =
        ∏ i : Fin n, Complex.exp (-(τ i : ℂ) * (σ i : ℂ)) * (gs i).f (τ i)
    rw [SchwartzMap.productTensor_apply, hexp, Finset.prod_mul_distrib]
  rw [hpoint]
  exact integral_fintype_prod_volume_eq_prod
    (fun i : Fin n => fun t : ℝ =>
      Complex.exp (-(t : ℂ) * (σ i : ℂ)) * (gs i).f t)

/-- One-dimensional normalized compact positive source supported in an
arbitrarily small ball around zero. -/
theorem exists_section43CompactPositiveTimeSource1D_approx_identity
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g : Section43CompactPositiveTimeSource1D,
      (∀ x : ℝ, 0 ≤ (g.f x).re) ∧
      (∀ x : ℝ, (g.f x).im = 0) ∧
      (∫ x : ℝ, g.f x = 1) ∧
      Function.support (g.f : ℝ → ℂ) ⊆ Metric.ball (0 : ℝ) ε := by
  let c : ℝ := ε / 2
  let b : ContDiffBump c := ⟨ε / 8, ε / 4, by linarith, by linarith⟩
  let f : ℝ → ℂ := fun x => (b x : ℂ)
  have hf_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) f :=
    (Complex.ofRealCLM.contDiff.of_le le_top).comp b.contDiff
  have hf_compact : HasCompactSupport f :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  let g₀ := HasCompactSupport.toSchwartzMap hf_compact hf_smooth
  have hg₀_int_ne : ∫ x : ℝ, g₀ x ≠ 0 := by
    change ∫ x, (↑(b x) : ℂ) ≠ 0
    rw [integral_complex_ofReal]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt b.integral_pos)
  let φ : SchwartzMap ℝ ℂ := (∫ x : ℝ, g₀ x)⁻¹ • g₀
  have hφ_pos : tsupport (φ : ℝ → ℂ) ⊆ Set.Ioi (0 : ℝ) := by
    intro x hx
    have hsubset : tsupport (φ : ℝ → ℂ) ⊆ tsupport (g₀ : ℝ → ℂ) := by
      exact tsupport_smul_subset_right
        (fun _ : ℝ => (∫ u : ℝ, g₀ u)⁻¹)
        (g₀ : ℝ → ℂ)
    have hx_supp : x ∈ Metric.closedBall c (ε / 4 : ℝ) := by
      have h_tsup_f : tsupport f ⊆ Metric.closedBall c (ε / 4) := by
        intro y hy
        rw [← b.tsupport_eq]
        exact tsupport_comp_subset Complex.ofReal_zero _ hy
      exact h_tsup_f (hsubset hx)
    rw [Metric.mem_closedBall, Real.dist_eq] at hx_supp
    have hcoord' := abs_le.mp hx_supp
    simp [c] at hcoord'
    show 0 < x
    linarith
  have hφ_compact : HasCompactSupport (φ : ℝ → ℂ) :=
    hf_compact.smul_left
  let g : Section43CompactPositiveTimeSource1D :=
    { f := φ
      positive := hφ_pos
      compact := hφ_compact }
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [g, φ, SchwartzMap.smul_apply, smul_eq_mul]
    rw [Complex.mul_re]
    have hg₀_im : (g₀ x).im = 0 := Complex.ofReal_im (b x)
    have hg₀_re : 0 ≤ (g₀ x).re := Complex.ofReal_re (b x) ▸ b.nonneg
    have hint_im : (∫ u : ℝ, g₀ u).im = 0 := by
      rw [show (fun u => g₀ u) = (fun u => (↑(b u) : ℂ)) from rfl]
      rw [integral_complex_ofReal]
      simp
    have hinv_im : ((∫ u : ℝ, g₀ u)⁻¹).im = 0 := by
      rw [Complex.inv_im, hint_im]
      ring_nf
    rw [hg₀_im, hinv_im]
    ring_nf
    apply mul_nonneg _ hg₀_re
    rw [Complex.inv_re]
    apply div_nonneg
    · change 0 ≤ (∫ u, (↑(b u) : ℂ)).re
      rw [integral_complex_ofReal]
      simp only [Complex.ofReal_re]
      exact le_of_lt b.integral_pos
    · exact Complex.normSq_nonneg _
  · intro x
    simp only [g, φ, SchwartzMap.smul_apply, smul_eq_mul]
    rw [Complex.mul_im]
    have hg₀_im : (g₀ x).im = 0 := Complex.ofReal_im (b x)
    have hint_im : (∫ u : ℝ, g₀ u).im = 0 := by
      rw [show (fun u => g₀ u) = (fun u => (↑(b u) : ℂ)) from rfl]
      rw [integral_complex_ofReal]
      simp
    have hinv_im : ((∫ u : ℝ, g₀ u)⁻¹).im = 0 := by
      rw [Complex.inv_im, hint_im]
      ring_nf
    rw [hg₀_im, hinv_im]
    ring_nf
  · change ∫ x : ℝ, (∫ u : ℝ, g₀ u)⁻¹ • g₀ x = 1
    rw [MeasureTheory.integral_smul]
    simpa [smul_eq_mul] using inv_mul_cancel₀ hg₀_int_ne
  · intro x hx
    have hx_tsupport : x ∈ tsupport (φ : ℝ → ℂ) :=
      subset_tsupport _ hx
    have hsubset : tsupport (φ : ℝ → ℂ) ⊆ tsupport (g₀ : ℝ → ℂ) := by
      exact tsupport_smul_subset_right
        (fun _ : ℝ => (∫ u : ℝ, g₀ u)⁻¹)
        (g₀ : ℝ → ℂ)
    have hx_supp : x ∈ Metric.closedBall c (ε / 4 : ℝ) := by
      have h_tsup_f : tsupport f ⊆ Metric.closedBall c (ε / 4) := by
        intro y hy
        rw [← b.tsupport_eq]
        exact tsupport_comp_subset Complex.ofReal_zero _ hy
      exact h_tsup_f (hsubset hx_tsupport)
    rw [Metric.mem_ball]
    have hc : dist c (0 : ℝ) = ε / 2 := by
      simp [c, abs_of_pos hε]
    have hx' : dist x c ≤ ε / 4 := by
      simpa [Metric.mem_closedBall] using hx_supp
    linarith [dist_triangle x c 0]

/-- Multitime imaginary-axis kernel obtained by tensoring the one-variable
Paley-Wiener kernels coordinatewise. -/
noncomputable def section43TimeImagAxisProductKernel
    {n : ℕ} (τ : Fin n → ℝ) : SchwartzMap (Fin n → ℝ) ℂ :=
  section43TimeProductTensor (fun i : Fin n => section43ImagAxisPsiKernel (τ i))

end OSReconstruction
