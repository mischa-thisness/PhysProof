import PhysProof.Analysis.FunctionalIntegral.OSTransferSemigroup
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Multi-Mode OS Hamiltonian — Finite-rank K-mode OS space, eigenbasis, and spectral gap. -/

noncomputable section

open scoped BigOperators NNReal
open Filter Topology Matrix

namespace PhysProof.ReflPos.MultiMode

def multiModeReflectionPositive {K : ℕ} (w m : Fin K → ℝ) (hw : ∀ k, 0 ≤ w k) :
    ReflectionPositive where
  S₂ f g := ∑ k : Fin K, w k *
    laplaceFunctional (m k) (positiveTimePart (f ∘ euclideanTimeReflection)) *
    laplaceFunctional (m k) (positiveTimePart g)
  bilinear_left a b f₁ f₂ g := by
    have h : (a • f₁ + b • f₂) ∘ euclideanTimeReflection =
        a • (f₁ ∘ euclideanTimeReflection) + b • (f₂ ∘ euclideanTimeReflection) := rfl
    rw [h, map_add, map_smul, map_smul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  bilinear_right a b f g₁ g₂ := by
    rw [map_add, map_smul, map_smul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  symmetry f g _ _ := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [comp_reflection_twice, comp_reflection_twice]
    ring
  positivity f _ := by
    refine Finset.sum_nonneg fun k _ => ?_
    rw [comp_reflection_twice, mul_assoc]
    exact mul_nonneg (hw k) (mul_self_nonneg _)

theorem multiMode_osForm {K : ℕ} {w m : Fin K → ℝ} (hw : ∀ k, 0 ≤ w k)
    (f g : positiveTimeTestFunctions) :
    osForm (multiModeReflectionPositive w m hw) f g =
      ∑ k : Fin K, w k * laplaceFunctional (m k) f * laplaceFunctional (m k) g := by
  change (∑ k : Fin K, w k *
    laplaceFunctional (m k) (positiveTimePart ((f.val ∘ _) ∘ _)) *
    laplaceFunctional (m k) (positiveTimePart g.val)) = _
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [comp_reflection_twice, positiveTimePart_coe, positiveTimePart_coe]

def modeCoord {K : ℕ} (w m : Fin K → ℝ) :
    positiveTimeTestFunctions →ₗ[ℝ] EuclideanSpace ℝ (Fin K) where
  toFun f := WithLp.toLp 2 (fun k => Real.sqrt (w k) * laplaceFunctional (m k) f)
  map_add' f g := by
    apply WithLp.ofLp_injective
    ext k
    change Real.sqrt (w k) * laplaceFunctional (m k) (f + g) =
      Real.sqrt (w k) * laplaceFunctional (m k) f + Real.sqrt (w k) * laplaceFunctional (m k) g
    rw [map_add, mul_add]
  map_smul' c f := by
    apply WithLp.ofLp_injective
    ext k
    change Real.sqrt (w k) * laplaceFunctional (m k) (c • f) =
      c * (Real.sqrt (w k) * laplaceFunctional (m k) f)
    rw [map_smul, smul_eq_mul]
    ring

theorem inner_modeCoord {K : ℕ} {w m : Fin K → ℝ} (hw : ∀ k, 0 ≤ w k)
    (f g : positiveTimeTestFunctions) :
    inner ℝ (modeCoord w m f) (modeCoord w m g) =
      osForm (multiModeReflectionPositive w m hw) f g := by
  rw [PiLp.inner_apply, multiMode_osForm]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (Real.sqrt (w k) * laplaceFunctional (m k) g) *
      (Real.sqrt (w k) * laplaceFunctional (m k) f) = _
  calc (Real.sqrt (w k) * laplaceFunctional (m k) g) *
        (Real.sqrt (w k) * laplaceFunctional (m k) f)
      = (Real.sqrt (w k) * Real.sqrt (w k)) *
        laplaceFunctional (m k) f * laplaceFunctional (m k) g := by ring
    _ = w k * laplaceFunctional (m k) f * laplaceFunctional (m k) g := by
        rw [Real.mul_self_sqrt (hw k)]

theorem norm_sq_modeCoord {K : ℕ} {w m : Fin K → ℝ} (hw : ∀ k, 0 ≤ w k)
    (f : positiveTimeTestFunctions) :
    ‖modeCoord w m f‖ ^ 2 = osForm (multiModeReflectionPositive w m hw) f f := by
  rw [← real_inner_self_eq_norm_sq, inner_modeCoord hw]

theorem norm_osVector_eq_norm_modeCoord {K : ℕ} {w m : Fin K → ℝ} (hw : ∀ k, 0 ≤ w k)
    (f : positiveTimeTestFunctions) :
    ‖osVector (multiModeReflectionPositive w m hw) f‖ = ‖modeCoord w m f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [osVector_norm_sq, norm_sq_modeCoord hw]

def timePoint (n : ℕ) : EuclideanSpace ℝ (Fin 4) :=
  EuclideanSpace.single (0 : Fin 4) ((n : ℝ) + 1)

theorem timePoint_mem (n : ℕ) : timePoint n ∈ positiveTimeHalfSpace := by
  change 0 < (timePoint n) 0
  have h0 : (timePoint n) 0 = (n : ℝ) + 1 := by simp [timePoint]
  rw [h0]
  positivity

def timeIndicator (n : ℕ) : positiveTimeTestFunctions :=
  ⟨fun x => if x = timePoint n then 1 else 0, fun x hx => by
    by_cases h : x = timePoint n
    · subst h; exact timePoint_mem n
    · exact absurd (by simp [h]) hx⟩

theorem timeIndicator_mem_finitelySupported (n : ℕ) :
    timeIndicator n ∈ finitelySupported := by
  refine Set.Finite.subset (Set.finite_singleton (timePoint n)) fun x hx => ?_
  rw [Set.mem_singleton_iff]
  by_contra h
  exact hx (by simp [timeIndicator, h])

theorem laplaceFunctional_timeIndicator (m : ℝ) (n : ℕ) :
    laplaceFunctional m (timeIndicator n) = Real.exp (-m) * (Real.exp (-m)) ^ n := by
  rw [laplaceFunctional_apply m (timeIndicator_mem_finitelySupported n),
      finsum_eq_single _ (timePoint n)]
  · have h1 : (timeIndicator n).val (timePoint n) = 1 := by simp [timeIndicator]
    have h2 : (timePoint n) 0 = (n : ℝ) + 1 := by simp [timePoint]
    rw [h1, h2, one_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    ring
  · intro x hx
    have h1 : (timeIndicator n).val x = 0 := by simp [timeIndicator, hx]
    rw [h1, zero_mul]

def modeMatrix {K : ℕ} (w m : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun k j => Real.sqrt (w k) * laplaceFunctional (m k) (timeIndicator j.val)

theorem det_modeMatrix_ne_zero {K : ℕ} {w m : Fin K → ℝ}
    (hw : ∀ k, 0 < w k) (hm : Function.Injective m) :
    (modeMatrix w m).det ≠ 0 := by
  have hmat : modeMatrix w m =
      Matrix.diagonal (fun k => Real.sqrt (w k) * Real.exp (-m k)) *
        Matrix.vandermonde (fun k => Real.exp (-m k)) := by
    ext k j
    simp only [modeMatrix, Matrix.of_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply,
      laplaceFunctional_timeIndicator]
    ring
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
  refine mul_ne_zero ?_ (Matrix.det_vandermonde_ne_zero_iff.mpr ?_)
  · rw [Finset.prod_ne_zero_iff]
    intro k _
    exact mul_ne_zero (Real.sqrt_pos.mpr (hw k)).ne' (Real.exp_pos _).ne'
  · intro i j hij
    exact hm (neg_injective (Real.exp_injective hij))

def modePreimage {K : ℕ} (w m : Fin K → ℝ) :
    EuclideanSpace ℝ (Fin K) →ₗ[ℝ] positiveTimeTestFunctions where
  toFun v := ∑ j : Fin K, (((modeMatrix w m)⁻¹ *ᵥ v.ofLp) j) • timeIndicator j.val
  map_add' u v := by
    have hadd : (modeMatrix w m)⁻¹ *ᵥ (u + v).ofLp =
        (modeMatrix w m)⁻¹ *ᵥ u.ofLp + (modeMatrix w m)⁻¹ *ᵥ v.ofLp := by
      rw [WithLp.ofLp_add, Matrix.mulVec_add]
    rw [hadd, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.add_apply, add_smul]
  map_smul' c v := by
    have hsmul : (modeMatrix w m)⁻¹ *ᵥ (c • v).ofLp =
        c • ((modeMatrix w m)⁻¹ *ᵥ v.ofLp) := by
      rw [WithLp.ofLp_smul, Matrix.mulVec_smul]
    rw [hsmul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_smul]

theorem modePreimage_mem_finitelySupported {K : ℕ} (w m : Fin K → ℝ)
    (v : EuclideanSpace ℝ (Fin K)) :
    modePreimage w m v ∈ finitelySupported :=
  Submodule.sum_mem _ fun (j : Fin K) _ =>
    Submodule.smul_mem _ _ (timeIndicator_mem_finitelySupported j.val)

theorem modeCoord_modePreimage {K : ℕ} {w m : Fin K → ℝ}
    (hw : ∀ k, 0 < w k) (hm : Function.Injective m) (v : EuclideanSpace ℝ (Fin K)) :
    modeCoord w m (modePreimage w m v) = v := by
  have hunit : IsUnit (modeMatrix w m).det := isUnit_iff_ne_zero.mpr (det_modeMatrix_ne_zero hw hm)
  apply WithLp.ofLp_injective
  ext k
  change WithLp.ofLp (modeCoord w m
    (∑ j : Fin K, (((modeMatrix w m)⁻¹ *ᵥ v.ofLp) j) • timeIndicator j.val)) k = v.ofLp k
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  have hsum : (∑ j : Fin K,
      WithLp.ofLp (modeCoord w m ((((modeMatrix w m)⁻¹ *ᵥ v.ofLp) j) • timeIndicator j.val)) k) =
      ((modeMatrix w m) *ᵥ ((modeMatrix w m)⁻¹ *ᵥ v.ofLp)) k := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    change (((modeMatrix w m)⁻¹ *ᵥ v.ofLp) j) *
        (Real.sqrt (w k) * laplaceFunctional (m k) (timeIndicator j.val)) =
      (Real.sqrt (w k) * laplaceFunctional (m k) (timeIndicator j.val)) *
        (((modeMatrix w m)⁻¹ *ᵥ v.ofLp) j)
    exact mul_comm _ _
  rw [hsum, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

def multiModeDomain {K : ℕ} (w m : Fin K → ℝ)
    (hw : ∀ k, 0 < w k) (hm : ∀ k, 0 ≤ m k) (hinj : Function.Injective m) :
    TimeTranslationDomain (multiModeReflectionPositive w m (fun k => (hw k).le)) where
  space := finitelySupported
  dense f ε hε := by
    refine ⟨modePreimage w m (modeCoord w m f), modePreimage_mem_finitelySupported w m _, ?_⟩
    rw [← norm_sq_modeCoord (fun k => (hw k).le), map_sub,
        modeCoord_modePreimage hw hinj (modeCoord w m f), sub_self, norm_zero, zero_pow two_ne_zero]
    exact hε
  shift_mem t _ hf := timeShift_mem_finitelySupported t hf
  invariant t f hf g hg := by
    rw [timeShift_reflected]
    change osForm (multiModeReflectionPositive w m (fun k => (hw k).le)) f (timeShift t g) =
      osForm (multiModeReflectionPositive w m (fun k => (hw k).le)) (timeShift t f) g
    rw [multiMode_osForm, multiMode_osForm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [laplaceFunctional_timeShift (m k) t hf, laplaceFunctional_timeShift (m k) t hg]
    ring
  bounded f hf := by
    refine ⟨osForm (multiModeReflectionPositive w m (fun k => (hw k).le)) f f, fun t => ?_⟩
    rw [multiMode_osForm, multiMode_osForm]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [laplaceFunctional_timeShift (m k) t hf]
    have h1 : Real.exp (-(m k * t)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (hm k) t.coe_nonneg))
    have h2 : 0 ≤ w k * laplaceFunctional (m k) f * laplaceFunctional (m k) f := by
      rw [mul_assoc]
      exact mul_nonneg (hw k).le (mul_self_nonneg _)
    nlinarith

private lemma continuous_sum_fin {ι : Type*} (s : Finset ι) (g : ι → ℝ≥0 → ℝ)
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous fun t => ∑ i ∈ s, g i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hrew : (fun t => ∑ i ∈ insert a s, g i t) = fun t => g a t + ∑ i ∈ s, g i t := by
      funext t; exact Finset.sum_insert ha
    rw [hrew]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

theorem multiModeDomain_isContinuous {K : ℕ} (w m : Fin K → ℝ)
    (hw : ∀ k, 0 < w k) (hm : ∀ k, 0 ≤ m k) (hinj : Function.Injective m) :
    (multiModeDomain w m hw hm hinj).IsContinuous := by
  intro f hf
  have hcont : Continuous fun t : ℝ≥0 =>
      ∑ k : Fin K, w k * laplaceFunctional (m k) f *
        (Real.exp (-(m k * t)) * laplaceFunctional (m k) f) :=
    continuous_sum_fin Finset.univ _ fun k _ => by fun_prop
  have htend := hcont.tendsto 0
  simp only [NNReal.coe_zero, mul_zero, neg_zero, Real.exp_zero, one_mul] at htend
  rw [multiMode_osForm]
  refine htend.congr fun t => ?_
  rw [multiMode_osForm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [laplaceFunctional_timeShift (m k) t hf]

theorem multiMode_hamiltonian_isSelfAdjoint {K : ℕ} (w m : Fin K → ℝ)
    (hw : ∀ k, 0 < w k) (hm : ∀ k, 0 ≤ m k) (hinj : Function.Injective m) :
    IsSelfAdjoint (multiModeDomain w m hw hm hinj).hamiltonian :=
  TimeTranslationDomain.hamiltonian_isSelfAdjoint (multiModeDomain_isContinuous w m hw hm hinj)

def modeLift {K : ℕ} (w m : Fin K → ℝ)
    (hw : ∀ k, 0 < w k) (hinj : Function.Injective m) :
    EuclideanSpace ℝ (Fin K) →ₗᵢ[ℝ]
      OSHilbertSpace (multiModeReflectionPositive w m (fun k => (hw k).le)) where
  toLinearMap :=
    (osVector (multiModeReflectionPositive w m (fun k => (hw k).le))).comp (modePreimage w m)
  norm_map' v := by
    change ‖osVector (multiModeReflectionPositive w m (fun k => (hw k).le))
      (modePreimage w m v)‖ = ‖v‖
    rw [norm_osVector_eq_norm_modeCoord (fun k => (hw k).le), modeCoord_modePreimage hw hinj v]

theorem modeLift_modeCoord {K : ℕ} {w m : Fin K → ℝ}
    (hw : ∀ k, 0 < w k) (hinj : Function.Injective m) (f : positiveTimeTestFunctions) :
    modeLift w m hw hinj (modeCoord w m f) =
      osVector (multiModeReflectionPositive w m (fun k => (hw k).le)) f := by
  change osVector (multiModeReflectionPositive w m (fun k => (hw k).le))
    (modePreimage w m (modeCoord w m f)) = _
  refine osVector_eq_of_osForm_sub _ ?_
  rw [← norm_sq_modeCoord (fun k => (hw k).le), map_sub,
      modeCoord_modePreimage hw hinj (modeCoord w m f), sub_self, norm_zero, zero_pow two_ne_zero]

theorem modeLift_surjective {K : ℕ} {w m : Fin K → ℝ}
    (hw : ∀ k, 0 < w k) (hinj : Function.Injective m) :
    Function.Surjective (modeLift w m hw hinj) := by
  let rp := multiModeReflectionPositive w m (fun k => (hw k).le)
  intro x
  have hseq : ∀ n : ℕ, ∃ f : positiveTimeTestFunctions,
      dist x (osVector rp f) < 1 / ((n : ℝ) + 1) := fun n =>
    Metric.mem_closure_range_iff.mp (osVector_denseRange rp x) (1 / ((n : ℝ) + 1)) (by positivity)
  choose f hf using hseq
  let u : ℕ → EuclideanSpace ℝ (Fin K) := fun n => modeCoord w m (f n)
  have hlim : Tendsto (fun n => modeLift w m hw hinj (u n)) atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [modeLift_modeCoord hw hinj (f n), dist_comm]
    have h1 : 1 / ((n : ℝ) + 1) < ε := by
      have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hpos]
      have hmul : 1 < ε * (N : ℝ) := by
        rw [div_lt_iff₀ hε] at hN
        linarith
      nlinarith
    exact (hf n).trans h1
  have hcauchy_lift : CauchySeq (fun n => modeLift w m hw hinj (u n)) := hlim.cauchySeq
  have hcauchy_u : CauchySeq u := by
    rw [Metric.cauchySeq_iff] at hcauchy_lift ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy_lift ε hε
    refine ⟨N, fun a ha b hb => ?_⟩
    rw [← (modeLift w m hw hinj).dist_map (u a) (u b)]
    exact hN a ha b hb
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcauchy_u
  have hlim2 : Tendsto (fun n => modeLift w m hw hinj (u n)) atTop
      (𝓝 (modeLift w m hw hinj v)) :=
    ((modeLift w m hw hinj).continuous.tendsto v).comp hv
  exact ⟨v, tendsto_nhds_unique hlim2 hlim⟩

def multiModeIso {K : ℕ} (w m : Fin K → ℝ)
    (hw : ∀ k, 0 < w k) (hinj : Function.Injective m) :
    EuclideanSpace ℝ (Fin K) ≃ₗᵢ[ℝ]
      OSHilbertSpace (multiModeReflectionPositive w m (fun k => (hw k).le)) :=
  LinearIsometryEquiv.ofSurjective (modeLift w m hw hinj) (modeLift_surjective hw hinj)

theorem multiMode_finrank {K : ℕ} (w m : Fin K → ℝ)
    (hw : ∀ k, 0 < w k) (hinj : Function.Injective m) :
    Module.finrank ℝ
      (OSHilbertSpace (multiModeReflectionPositive w m (fun k => (hw k).le))) = K := by
  rw [← (multiModeIso w m hw hinj).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]

def multiModeEigenvec {K : ℕ} (w m : Fin K → ℝ)
    (hw : ∀ k, 0 < w k) (hinj : Function.Injective m) (k : Fin K) :
    OSHilbertSpace (multiModeReflectionPositive w m (fun k => (hw k).le)) :=
  modeLift w m hw hinj (EuclideanSpace.single k (1 : ℝ))

theorem multiModeEigenvec_orthonormal {K : ℕ} (w m : Fin K → ℝ)
    (hw : ∀ k, 0 < w k) (hinj : Function.Injective m) :
    Orthonormal ℝ (multiModeEigenvec w m hw hinj) := by
  have hstd := (EuclideanSpace.basisFun (Fin K) ℝ).orthonormal
  refine ⟨fun k => ?_, fun j k hjk => ?_⟩
  · unfold multiModeEigenvec
    rw [(modeLift w m hw hinj).norm_map, ← EuclideanSpace.basisFun_apply]
    exact hstd.1 k
  · unfold multiModeEigenvec
    dsimp only
    rw [(modeLift w m hw hinj).inner_map_map, ← EuclideanSpace.basisFun_apply,
        ← EuclideanSpace.basisFun_apply]
    exact hstd.2 hjk

theorem multiMode_transfer_diag {K : ℕ} (w m : Fin K → ℝ)
    (hw : ∀ k, 0 < w k) (hm : ∀ k, 0 ≤ m k) (hinj : Function.Injective m)
    (t : ℝ≥0) (v : EuclideanSpace ℝ (Fin K)) :
    (multiModeDomain w m hw hm hinj).transfer.op t (modeLift w m hw hinj v) =
      modeLift w m hw hinj (WithLp.toLp 2 fun k => Real.exp (-(m k * t)) * v k) := by
  let D := multiModeDomain w m hw hm hinj
  have hmem : modePreimage w m v ∈ D.space := modePreimage_mem_finitelySupported w m v
  change D.transfer.op t (osVector _ (modePreimage w m v)) = _
  rw [D.transfer_apply t hmem]
  have hcoord : modeCoord w m (timeShift t (modePreimage w m v)) =
      WithLp.toLp 2 fun k => Real.exp (-(m k * t)) * v k := by
    apply WithLp.ofLp_injective
    ext k
    change Real.sqrt (w k) * laplaceFunctional (m k) (timeShift t (modePreimage w m v)) =
      Real.exp (-(m k * t)) * v k
    rw [laplaceFunctional_timeShift (m k) t hmem]
    have hv := congrArg (fun u : EuclideanSpace ℝ (Fin K) => u k)
      (modeCoord_modePreimage hw hinj v)
    change Real.sqrt (w k) * laplaceFunctional (m k) (modePreimage w m v) = v k at hv
    rw [← hv]
    ring
  rw [← hcoord, modeLift_modeCoord hw hinj]

theorem multiMode_transfer_eigenvec {K : ℕ} (w m : Fin K → ℝ)
    (hw : ∀ k, 0 < w k) (hm : ∀ k, 0 ≤ m k) (hinj : Function.Injective m)
    (t : ℝ≥0) (k : Fin K) :
    (multiModeDomain w m hw hm hinj).transfer.op t (multiModeEigenvec w m hw hinj k) =
      Real.exp (-(m k * t)) • multiModeEigenvec w m hw hinj k := by
  unfold multiModeEigenvec
  rw [multiMode_transfer_diag w m hw hm hinj t, ← map_smul]
  congr 1
  apply WithLp.ofLp_injective
  ext j
  change Real.exp (-(m j * t)) * EuclideanSpace.single k (1 : ℝ) j =
    Real.exp (-(m k * t)) * EuclideanSpace.single k (1 : ℝ) j
  simp only [PiLp.single_apply]
  split_ifs with h
  · subst h; rfl
  · ring

theorem multiMode_eigenvec_isEnergy {K : ℕ} (w m : Fin K → ℝ)
    (hw : ∀ k, 0 < w k) (hm : ∀ k, 0 ≤ m k) (hinj : Function.Injective m) (k : Fin K) :
    (multiModeDomain w m hw hm hinj).transfer.IsEnergy
      (multiModeEigenvec w m hw hinj k) (m k • multiModeEigenvec w m hw hinj k) :=
  SymmetricContractionSemigroup.isEnergy_of_op_eq_exp fun t =>
    multiMode_transfer_eigenvec w m hw hm hinj t k

theorem multiMode_hamiltonian_eigenvec {K : ℕ} (w m : Fin K → ℝ)
    (hw : ∀ k, 0 < w k) (hm : ∀ k, 0 ≤ m k) (hinj : Function.Injective m) (k : Fin K) :
    ∃ h : multiModeEigenvec w m hw hinj k ∈ (multiModeDomain w m hw hm hinj).hamiltonian.domain,
      (multiModeDomain w m hw hm hinj).hamiltonian ⟨multiModeEigenvec w m hw hinj k, h⟩ =
        m k • multiModeEigenvec w m hw hinj k :=
  ⟨(multiMode_eigenvec_isEnergy w m hw hm hinj k).mem_domain,
    (multiMode_eigenvec_isEnergy w m hw hm hinj k).hamiltonian_eq⟩

private lemma isEnergy_finset_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U : SymmetricContractionSemigroup H} {ι : Type*} (s : Finset ι) (x y : ι → H)
    (h : ∀ k ∈ s, U.IsEnergy (x k) (y k)) :
    U.IsEnergy (∑ k ∈ s, x k) (∑ k ∈ s, y k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using SymmetricContractionSemigroup.isEnergy_zero (U := U)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem multiMode_isEnergy_diag {K : ℕ} (w m : Fin K → ℝ)
    (hw : ∀ k, 0 < w k) (hm : ∀ k, 0 ≤ m k) (hinj : Function.Injective m)
    (v : EuclideanSpace ℝ (Fin K)) :
    (multiModeDomain w m hw hm hinj).transfer.IsEnergy
      (modeLift w m hw hinj v)
      (modeLift w m hw hinj (WithLp.toLp 2 fun k => m k * v k)) := by
  have hv : v = ∑ k : Fin K, v k • EuclideanSpace.single k (1 : ℝ) := by
    apply WithLp.ofLp_injective
    ext j
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hmv : (WithLp.toLp 2 fun k => m k * v k : EuclideanSpace ℝ (Fin K)) =
      ∑ k : Fin K, v k • (m k • EuclideanSpace.single k (1 : ℝ)) := by
    apply WithLp.ofLp_injective
    ext j
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    change m j * v j = _
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have hx : modeLift w m hw hinj v = ∑ k : Fin K, v k • multiModeEigenvec w m hw hinj k := by
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [map_smul]; rfl
  have hy : modeLift w m hw hinj (WithLp.toLp 2 fun k => m k * v k) =
      ∑ k : Fin K, v k • (m k • multiModeEigenvec w m hw hinj k) := by
    conv_lhs => rw [hmv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [map_smul, map_smul]; rfl
  rw [hx, hy]
  exact isEnergy_finset_sum Finset.univ _ _ fun k _ =>
    (multiMode_eigenvec_isEnergy w m hw hm hinj k).smul (v k)

theorem multiMode_hamiltonian_diag {K : ℕ} (w m : Fin K → ℝ)
    (hw : ∀ k, 0 < w k) (hm : ∀ k, 0 ≤ m k) (hinj : Function.Injective m)
    (v : EuclideanSpace ℝ (Fin K)) :
    ∃ h : modeLift w m hw hinj v ∈ (multiModeDomain w m hw hm hinj).hamiltonian.domain,
      (multiModeDomain w m hw hm hinj).hamiltonian ⟨modeLift w m hw hinj v, h⟩ =
        modeLift w m hw hinj (WithLp.toLp 2 fun k => m k * v k) :=
  ⟨(multiMode_isEnergy_diag w m hw hm hinj v).mem_domain,
    (multiMode_isEnergy_diag w m hw hm hinj v).hamiltonian_eq⟩

theorem multiMode_spectral_mass_gap {K : ℕ} [NeZero K] (w m : Fin K → ℝ)
    (hw : ∀ k, 0 < w k) (hm : ∀ k, 0 ≤ m k) (hinj : Function.Injective m)
    {Δ : ℝ} (h0 : m 0 = 0) (hgap : ∀ k : Fin K, k ≠ 0 → Δ ≤ m k)
    (x : OSHilbertSpace (multiModeReflectionPositive w m (fun k => (hw k).le)))
    (horth : inner ℝ (multiModeEigenvec w m hw hinj 0) x = 0) :
    (∃ h₀ : multiModeEigenvec w m hw hinj 0 ∈ (multiModeDomain w m hw hm hinj).hamiltonian.domain,
      (multiModeDomain w m hw hm hinj).hamiltonian ⟨multiModeEigenvec w m hw hinj 0, h₀⟩ = 0) ∧
    (∃ h : x ∈ (multiModeDomain w m hw hm hinj).hamiltonian.domain,
      Δ * ‖x‖ ^ 2 ≤ inner ℝ x ((multiModeDomain w m hw hm hinj).hamiltonian ⟨x, h⟩)) ∧
    (∀ t : ℝ≥0,
      ‖(multiModeDomain w m hw hm hinj).transfer.op t x‖ ≤ Real.exp (-(Δ * t)) * ‖x‖) := by
  let v := (multiModeIso w m hw hinj).symm x
  have hxv : modeLift w m hw hinj v = x := (multiModeIso w m hw hinj).apply_symm_apply x
  have hv0 : v 0 = 0 := by
    have hi : inner ℝ (EuclideanSpace.single (0 : Fin K) (1 : ℝ)) v = 0 := by
      rw [← (modeLift w m hw hinj).inner_map_map, hxv]
      exact horth
    simpa [EuclideanSpace.inner_single_left] using hi
  obtain ⟨h0dom, h0H⟩ := multiMode_hamiltonian_eigenvec w m hw hm hinj 0
  obtain ⟨hxdom, hxH⟩ := multiMode_hamiltonian_diag w m hw hm hinj v
  refine ⟨⟨h0dom, by rw [h0H, h0, zero_smul]⟩, ?_, ?_⟩
  · rw [← hxv]
    refine ⟨hxdom, ?_⟩
    rw [hxH, (modeLift w m hw hinj).inner_map_map, PiLp.inner_apply,
        (modeLift w m hw hinj).norm_map, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    change Δ * ‖v k‖ ^ 2 ≤ (m k * v k) * v k
    rw [Real.norm_eq_abs, sq_abs]
    by_cases hk : k = 0
    · subst hk; rw [hv0]; ring_nf; exact le_rfl
    · have hle : Δ ≤ m k := hgap k hk
      nlinarith [sq_nonneg (v k)]
  · intro t
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).1 ?_
    rw [← hxv, multiMode_transfer_diag w m hw hm hinj t v,
        (modeLift w m hw hinj).norm_map, (modeLift w m hw hinj).norm_map,
        mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    change ‖Real.exp (-(m k * t)) * v k‖ ^ 2 ≤ (Real.exp (-(Δ * t))) ^ 2 * ‖v k‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
    by_cases hk : k = 0
    · subst hk; rw [hv0]; ring_nf; exact le_rfl
    · have hle : Δ ≤ m k := hgap k hk
      have hexp : Real.exp (-(m k * t)) ≤ Real.exp (-(Δ * t)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hle t.coe_nonneg))
      have hexp_sq : (Real.exp (-(m k * t))) ^ 2 ≤ (Real.exp (-(Δ * t))) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hexp 2
      calc (Real.exp (-(m k * t)) * v k) ^ 2
          = (Real.exp (-(m k * t))) ^ 2 * (v k) ^ 2 := by ring
        _ ≤ (Real.exp (-(Δ * t))) ^ 2 * (v k) ^ 2 :=
            mul_le_mul_of_nonneg_right hexp_sq (sq_nonneg (v k))

def twoModeUnitWeights : Fin 2 → ℝ := ![1, 1]

theorem twoModeUnitWeights_pos : ∀ k : Fin 2, 0 < twoModeUnitWeights k := by
  intro k; fin_cases k <;> norm_num [twoModeUnitWeights]

theorem twoModeUnitWeights_nonneg : ∀ k : Fin 2, 0 ≤ twoModeUnitWeights k :=
  fun k => (twoModeUnitWeights_pos k).le

def twoLevelMasses (m₁ : ℝ) : Fin 2 → ℝ := ![0, m₁]

theorem twoLevelMasses_nonneg {m₁ : ℝ} (hm₁ : 0 < m₁) : ∀ k : Fin 2, 0 ≤ twoLevelMasses m₁ k := by
  intro k; fin_cases k <;> simp [twoLevelMasses, hm₁.le]

theorem twoLevelMasses_injective {m₁ : ℝ} (hm₁ : 0 < m₁) :
    Function.Injective (twoLevelMasses m₁) := by
  intro a b hab
  fin_cases a <;> fin_cases b
  · rfl
  · simp only [twoLevelMasses, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hab
    exact absurd hab.symm hm₁.ne'
  · simp only [twoLevelMasses, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hab
    exact absurd hab hm₁.ne'
  · rfl

theorem multiMode_two_level_gap_sharp (m₁ : ℝ) (hm₁ : 0 < m₁) {Δ' : ℝ} (hgt : m₁ < Δ') :
    let e₁ := multiModeEigenvec twoModeUnitWeights (twoLevelMasses m₁)
      twoModeUnitWeights_pos (twoLevelMasses_injective hm₁) 1
    inner ℝ (multiModeEigenvec twoModeUnitWeights (twoLevelMasses m₁)
      twoModeUnitWeights_pos (twoLevelMasses_injective hm₁) 0) e₁ = 0 ∧
    ‖e₁‖ = 1 ∧
    ∃ h : e₁ ∈ (multiModeDomain twoModeUnitWeights (twoLevelMasses m₁)
      twoModeUnitWeights_pos (twoLevelMasses_nonneg hm₁)
      (twoLevelMasses_injective hm₁)).hamiltonian.domain,
      inner ℝ e₁ ((multiModeDomain twoModeUnitWeights (twoLevelMasses m₁)
        twoModeUnitWeights_pos (twoLevelMasses_nonneg hm₁)
        (twoLevelMasses_injective hm₁)).hamiltonian ⟨e₁, h⟩) < Δ' * ‖e₁‖ ^ 2 := by
  intro e₁
  have horth := multiModeEigenvec_orthonormal twoModeUnitWeights (twoLevelMasses m₁)
    twoModeUnitWeights_pos (twoLevelMasses_injective hm₁)
  have h01 : inner ℝ (multiModeEigenvec twoModeUnitWeights (twoLevelMasses m₁)
      twoModeUnitWeights_pos (twoLevelMasses_injective hm₁) 0) e₁ = 0 :=
    horth.2 (by decide : (0 : Fin 2) ≠ 1)
  have hnorm : ‖e₁‖ = 1 := horth.1 1
  obtain ⟨hdom, hH⟩ := multiMode_hamiltonian_eigenvec twoModeUnitWeights (twoLevelMasses m₁)
    twoModeUnitWeights_pos (twoLevelMasses_nonneg hm₁) (twoLevelMasses_injective hm₁) 1
  refine ⟨h01, hnorm, hdom, ?_⟩
  rw [hH, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm]
  simp only [twoLevelMasses, Matrix.cons_val_one, Matrix.cons_val_zero]
  linarith

theorem degenerate_two_mode_collapses (m₀ : ℝ) :
    ∀ f : positiveTimeTestFunctions,
      Real.exp (-m₀) •
          osVector (multiModeReflectionPositive twoModeUnitWeights ![m₀, m₀]
            twoModeUnitWeights_nonneg) f =
        laplaceFunctional m₀ f •
          osVector (multiModeReflectionPositive twoModeUnitWeights ![m₀, m₀]
            twoModeUnitWeights_nonneg) unitTimeIndicator := by
  intro f
  rw [← map_smul, ← map_smul]
  refine osVector_eq_of_osForm_sub _ ?_
  rw [multiMode_osForm]
  simp only [Fin.sum_univ_two, twoModeUnitWeights, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_sub, map_smul, laplaceFunctional_unitTimeIndicator, smul_eq_mul, one_mul]
  ring

assert_pure_kernel multiModeReflectionPositive
assert_pure_kernel multiMode_osForm
assert_pure_kernel inner_modeCoord
assert_pure_kernel det_modeMatrix_ne_zero
assert_pure_kernel modeCoord_modePreimage
assert_pure_kernel multiModeDomain
assert_pure_kernel multiModeDomain_isContinuous
assert_pure_kernel multiMode_hamiltonian_isSelfAdjoint
assert_pure_kernel modeLift
assert_pure_kernel modeLift_surjective
assert_pure_kernel multiModeIso
assert_pure_kernel multiMode_finrank
assert_pure_kernel multiModeEigenvec_orthonormal
assert_pure_kernel multiMode_transfer_diag
assert_pure_kernel multiMode_transfer_eigenvec
assert_pure_kernel multiMode_hamiltonian_eigenvec
assert_pure_kernel multiMode_hamiltonian_diag
assert_pure_kernel multiMode_spectral_mass_gap
assert_pure_kernel multiMode_two_level_gap_sharp
assert_pure_kernel degenerate_two_mode_collapses

assert_no_sorry multiMode_hamiltonian_isSelfAdjoint
assert_no_sorry multiMode_finrank
assert_no_sorry multiModeEigenvec_orthonormal
assert_no_sorry multiMode_hamiltonian_eigenvec
assert_no_sorry multiMode_hamiltonian_diag
assert_no_sorry multiMode_spectral_mass_gap
assert_no_sorry multiMode_two_level_gap_sharp
assert_no_sorry degenerate_two_mode_collapses

end PhysProof.ReflPos.MultiMode
