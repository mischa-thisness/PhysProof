/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
/-
Copyright (c) 2026 ModularPhysics Contributors.
Released under Apache 2.0 license.
Authors: ModularPhysics Contributors
-/
module

public import OSReconstruction.SCV.DistributionalEOWHolomorphic
public import OSReconstruction.SCV.DistributionalEOWApproxIdentity
public import OSReconstruction.SCV.ProductDensity

@[expose] public section

noncomputable section

open Complex MeasureTheory Metric Set Filter
open scoped BigOperators LineDeriv

namespace SCV

variable {m : ℕ}

/-- The recovered real-direction mollifier is continuous on a core chart domain
whenever all real translates used by the compact kernel support stay inside the
domain where the recovered representative is continuous. -/
theorem continuousOn_realMollifyLocal_of_translate_margin
    (H : ComplexChartSpace m → ℂ)
    (ψ : SchwartzMap (Fin m → ℝ) ℂ)
    (Ucore U0 : Set (ComplexChartSpace m))
    (hU0_open : IsOpen U0)
    (hH_cont : ContinuousOn H U0)
    (hψ_compact : HasCompactSupport (ψ : (Fin m → ℝ) → ℂ))
    (hmargin :
      ∀ z ∈ Ucore, ∀ t ∈ tsupport (ψ : (Fin m → ℝ) → ℂ),
        z + realEmbed t ∈ U0) :
    ContinuousOn (fun z : ComplexChartSpace m =>
      ∫ t : Fin m → ℝ, H (z + realEmbed t) * ψ t) Ucore := by
  let k : Set (Fin m → ℝ) := tsupport (ψ : (Fin m → ℝ) → ℂ)
  let f : ComplexChartSpace m → (Fin m → ℝ) → ℂ :=
    fun z t => H (z + realEmbed t) * ψ t
  have hk : IsCompact k := by
    simpa only [k, HasCompactSupport] using hψ_compact
  have hf : ContinuousOn f.uncurry (Ucore ×ˢ univ) := by
    intro p hp
    rcases hp with ⟨hpU, -⟩
    by_cases ht : p.2 ∈ k
    · have hp_shift : p.1 + realEmbed p.2 ∈ U0 :=
        hmargin p.1 hpU p.2 ht
      have hH_at : ContinuousAt H (p.1 + realEmbed p.2) :=
        (hH_cont (p.1 + realEmbed p.2) hp_shift).continuousAt
          (hU0_open.mem_nhds hp_shift)
      have hshift_at :
          ContinuousAt
            (fun q : ComplexChartSpace m × (Fin m → ℝ) =>
              q.1 + realEmbed q.2) p :=
        (continuous_fst.add
          ((continuous_realEmbed (m := m)).comp continuous_snd)).continuousAt
      have hleft :
          ContinuousAt
            (fun q : ComplexChartSpace m × (Fin m → ℝ) =>
              H (q.1 + realEmbed q.2)) p :=
        ContinuousAt.comp_of_eq hH_at hshift_at rfl
      have hright :
          ContinuousAt
            (fun q : ComplexChartSpace m × (Fin m → ℝ) => ψ q.2) p :=
        ContinuousAt.comp ψ.continuous.continuousAt continuous_snd.continuousAt
      change ContinuousWithinAt
        (fun q : ComplexChartSpace m × (Fin m → ℝ) =>
          H (q.1 + realEmbed q.2) * ψ q.2) (Ucore ×ˢ univ) p
      exact (hleft.mul hright).continuousWithinAt
    · have hψ_zero :
          (ψ : (Fin m → ℝ) → ℂ) =ᶠ[nhds p.2] fun _ => 0 := by
        have ht' : p.2 ∉ tsupport (ψ : (Fin m → ℝ) → ℂ) := by
          simpa [k] using ht
        rwa [notMem_tsupport_iff_eventuallyEq] at ht'
      have hψ_zero_pair :
          (fun q : ComplexChartSpace m × (Fin m → ℝ) => ψ q.2)
            =ᶠ[nhds p] fun _ => 0 :=
        hψ_zero.comp_tendsto continuous_snd.continuousAt
      have hprod_zero : f.uncurry =ᶠ[nhds p] fun _ => 0 := by
        filter_upwards [hψ_zero_pair] with q hq
        change H (q.1 + realEmbed q.2) * ψ q.2 = 0
        simp [hq]
      exact hprod_zero.continuousAt.continuousWithinAt
  have hfs : ∀ p, ∀ x, p ∈ Ucore → x ∉ k → f p x = 0 := by
    intro p x _ hx
    have hψ_zero : ψ x = 0 :=
      image_eq_zero_of_notMem_tsupport (by simpa [k] using hx)
    simp [f, hψ_zero]
  simpa [f] using
    continuousOn_integral_of_compact_support
      (μ := volume) hk hf hfs

/-- The real-convolution test is supported in the larger chart domain whenever
the real translates of the support of the complex test by the support of the
real kernel stay in that domain. -/
theorem realConvolutionTest_supportsInOpen_of_translate_margin
    (φ : SchwartzMap (ComplexChartSpace m) ℂ)
    (ψ : SchwartzMap (Fin m → ℝ) ℂ)
    (Ucore U0 : Set (ComplexChartSpace m))
    (hφ : SupportsInOpen (φ : ComplexChartSpace m → ℂ) Ucore)
    (hψ_compact : HasCompactSupport (ψ : (Fin m → ℝ) → ℂ))
    (hmargin :
      ∀ z ∈ Ucore, ∀ t ∈ tsupport (ψ : (Fin m → ℝ) → ℂ),
        z + realEmbed t ∈ U0) :
    SupportsInOpen
      (realConvolutionTest φ ψ : ComplexChartSpace m → ℂ) U0 := by
  let K : Set (ComplexChartSpace m) :=
    (fun p : ComplexChartSpace m × (Fin m → ℝ) => p.1 + realEmbed p.2) ''
      (tsupport (φ : ComplexChartSpace m → ℂ) ×ˢ
        tsupport (ψ : (Fin m → ℝ) → ℂ))
  have hshift_cont :
      Continuous
        (fun p : ComplexChartSpace m × (Fin m → ℝ) =>
          p.1 + realEmbed p.2) :=
    continuous_fst.add ((continuous_realEmbed (m := m)).comp continuous_snd)
  have hK_compact : IsCompact K :=
    (hφ.1.prod hψ_compact).image hshift_cont
  have hK_closed : IsClosed K := hK_compact.isClosed
  have hsupport_subset :
      Function.support (realConvolutionTest φ ψ : ComplexChartSpace m → ℂ)
        ⊆ K := by
    intro y hy
    by_contra hyK
    have hpoint_zero :
        ∀ t : Fin m → ℝ, φ (y - realEmbed t) * ψ t = 0 := by
      intro t
      by_cases ht : t ∈ tsupport (ψ : (Fin m → ℝ) → ℂ)
      · have hz_not :
            y - realEmbed t ∉ tsupport (φ : ComplexChartSpace m → ℂ) := by
          intro hz
          have hy_mem : y ∈ K := by
            refine ⟨(y - realEmbed t, t), ⟨hz, ht⟩, ?_⟩
            ext i
            simp
          exact hyK hy_mem
        have hφ_zero : φ (y - realEmbed t) = 0 :=
          image_eq_zero_of_notMem_tsupport hz_not
        simp [hφ_zero]
      · have hψ_zero : ψ t = 0 := image_eq_zero_of_notMem_tsupport ht
        simp [hψ_zero]
    have hconv_zero : realConvolutionTest φ ψ y = 0 := by
      rw [realConvolutionTest_apply]
      calc
        (∫ t : Fin m → ℝ, φ (y - realEmbed t) * ψ t) =
            ∫ _t : Fin m → ℝ, 0 := by
              apply integral_congr_ae
              filter_upwards with t
              exact hpoint_zero t
        _ = 0 := by simp
    exact hy hconv_zero
  have htsubK :
      tsupport (realConvolutionTest φ ψ : ComplexChartSpace m → ℂ) ⊆ K :=
    closure_minimal hsupport_subset hK_closed
  refine ⟨?_, htsubK.trans ?_⟩
  · exact hK_compact.of_isClosed_subset (isClosed_tsupport _) htsubK
  · intro y hy
    rcases hy with ⟨p, hp, rfl⟩
    exact hmargin p.1 (hφ.2 hp.1) p.2 hp.2

/-- Pairing the recovered representative with the real-convolution test is the
same as pairing the real-direction mollification of the representative with
the original complex-chart test.  This is the compact-support Fubini and
translation-invariance step in the pointwise kernel-representation bridge. -/
theorem realConvolutionTest_pairing_eq_mollifier_pairing
    (H : ComplexChartSpace m → ℂ)
    (φ : SchwartzMap (ComplexChartSpace m) ℂ)
    (ψ : SchwartzMap (Fin m → ℝ) ℂ)
    (Ucore U0 : Set (ComplexChartSpace m))
    (hU0_open : IsOpen U0)
    (hH_cont : ContinuousOn H U0)
    (hφ : SupportsInOpen (φ : ComplexChartSpace m → ℂ) Ucore)
    (hψ_compact : HasCompactSupport (ψ : (Fin m → ℝ) → ℂ))
    (hmargin :
      ∀ z ∈ Ucore, ∀ t ∈ tsupport (ψ : (Fin m → ℝ) → ℂ),
        z + realEmbed t ∈ U0) :
    (∫ y : ComplexChartSpace m,
      H y * realConvolutionTest φ ψ y) =
      ∫ z : ComplexChartSpace m,
        (∫ t : Fin m → ℝ, H (z + realEmbed t) * ψ t) * φ z := by
  let J : ComplexChartSpace m → (Fin m → ℝ) → ℂ :=
    fun y t => H y * (φ (y - realEmbed t) * ψ t)
  have hJ_cont : Continuous J.uncurry := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases ht : p.2 ∈ tsupport (ψ : (Fin m → ℝ) → ℂ)
    · by_cases hz :
        p.1 - realEmbed p.2 ∈ tsupport (φ : ComplexChartSpace m → ℂ)
      · have hpU : p.1 ∈ U0 := by
          have htmp := hmargin (p.1 - realEmbed p.2) (hφ.2 hz) p.2 ht
          simpa using htmp
        have hH_at : ContinuousAt H p.1 :=
          (hH_cont p.1 hpU).continuousAt (hU0_open.mem_nhds hpU)
        have hH_comp :
            ContinuousAt
              (fun q : ComplexChartSpace m × (Fin m → ℝ) => H q.1) p :=
          ContinuousAt.comp hH_at continuous_fst.continuousAt
        have hshift_minus :
            ContinuousAt
              (fun q : ComplexChartSpace m × (Fin m → ℝ) =>
                q.1 - realEmbed q.2) p :=
          (continuous_fst.sub
            ((continuous_realEmbed (m := m)).comp continuous_snd)).continuousAt
        have hφ_comp :
            ContinuousAt
              (fun q : ComplexChartSpace m × (Fin m → ℝ) =>
                φ (q.1 - realEmbed q.2)) p :=
          ContinuousAt.comp φ.continuous.continuousAt hshift_minus
        have hψ_comp :
            ContinuousAt
              (fun q : ComplexChartSpace m × (Fin m → ℝ) => ψ q.2) p :=
          ContinuousAt.comp ψ.continuous.continuousAt
            continuous_snd.continuousAt
        change ContinuousAt
          (fun q : ComplexChartSpace m × (Fin m → ℝ) =>
            H q.1 * (φ (q.1 - realEmbed q.2) * ψ q.2)) p
        exact hH_comp.mul (hφ_comp.mul hψ_comp)
      · have hφ_zero :
            (φ : ComplexChartSpace m → ℂ)
              =ᶠ[nhds (p.1 - realEmbed p.2)] fun _ => 0 := by
          rwa [notMem_tsupport_iff_eventuallyEq] at hz
        have hshift_minus :
            ContinuousAt
              (fun q : ComplexChartSpace m × (Fin m → ℝ) =>
                q.1 - realEmbed q.2) p :=
          (continuous_fst.sub
            ((continuous_realEmbed (m := m)).comp continuous_snd)).continuousAt
        have hφ_zero_pair :
            (fun q : ComplexChartSpace m × (Fin m → ℝ) =>
              φ (q.1 - realEmbed q.2))
              =ᶠ[nhds p] fun _ => 0 :=
          hφ_zero.comp_tendsto hshift_minus
        have hJ_zero : J.uncurry =ᶠ[nhds p] fun _ => 0 := by
          filter_upwards [hφ_zero_pair] with q hq
          change H q.1 * (φ (q.1 - realEmbed q.2) * ψ q.2) = 0
          simp [hq]
        exact hJ_zero.continuousAt
    · have hψ_zero :
          (ψ : (Fin m → ℝ) → ℂ) =ᶠ[nhds p.2] fun _ => 0 := by
        rwa [notMem_tsupport_iff_eventuallyEq] at ht
      have hψ_zero_pair :
          (fun q : ComplexChartSpace m × (Fin m → ℝ) => ψ q.2)
            =ᶠ[nhds p] fun _ => 0 :=
        hψ_zero.comp_tendsto continuous_snd.continuousAt
      have hJ_zero : J.uncurry =ᶠ[nhds p] fun _ => 0 := by
        filter_upwards [hψ_zero_pair] with q hq
        change H q.1 * (φ (q.1 - realEmbed q.2) * ψ q.2) = 0
        simp [hq]
      exact hJ_zero.continuousAt
  have hJ_compact : HasCompactSupport J.uncurry := by
    let L : Set (ComplexChartSpace m × (Fin m → ℝ)) :=
      (fun p : ComplexChartSpace m × (Fin m → ℝ) =>
        (p.1 + realEmbed p.2, p.2)) ''
        (tsupport (φ : ComplexChartSpace m → ℂ) ×ˢ
          tsupport (ψ : (Fin m → ℝ) → ℂ))
    have hmap_cont :
        Continuous
          (fun p : ComplexChartSpace m × (Fin m → ℝ) =>
            (p.1 + realEmbed p.2, p.2)) := by
      exact
        (continuous_fst.add
          ((continuous_realEmbed (m := m)).comp continuous_snd)).prodMk
            continuous_snd
    have hL_compact : IsCompact L :=
      (hφ.1.prod hψ_compact).image hmap_cont
    have hL_closed : IsClosed L := hL_compact.isClosed
    have hsupport_subset : Function.support J.uncurry ⊆ L := by
      intro p hp
      by_contra hpL
      have hpoint_zero : J.uncurry p = 0 := by
        by_cases ht : p.2 ∈ tsupport (ψ : (Fin m → ℝ) → ℂ)
        · have hz_not :
              p.1 - realEmbed p.2 ∉
                tsupport (φ : ComplexChartSpace m → ℂ) := by
            intro hz
            have hp_mem : p ∈ L := by
              refine ⟨(p.1 - realEmbed p.2, p.2), ⟨hz, ht⟩, ?_⟩
              ext i <;> simp
            exact hpL hp_mem
          have hφ_zero : φ (p.1 - realEmbed p.2) = 0 :=
            image_eq_zero_of_notMem_tsupport hz_not
          change H p.1 * (φ (p.1 - realEmbed p.2) * ψ p.2) = 0
          simp [hφ_zero]
        · have hψ_zero : ψ p.2 = 0 :=
            image_eq_zero_of_notMem_tsupport ht
          change H p.1 * (φ (p.1 - realEmbed p.2) * ψ p.2) = 0
          simp [hψ_zero]
      exact hp hpoint_zero
    have htsubL : tsupport J.uncurry ⊆ L :=
      closure_minimal hsupport_subset hL_closed
    exact hL_compact.of_isClosed_subset (isClosed_tsupport _) htsubL
  let M : ComplexChartSpace m → (Fin m → ℝ) → ℂ :=
    fun z t => H (z + realEmbed t) * (φ z * ψ t)
  have hM_cont : Continuous M.uncurry := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hz : p.1 ∈ tsupport (φ : ComplexChartSpace m → ℂ)
    · by_cases ht : p.2 ∈ tsupport (ψ : (Fin m → ℝ) → ℂ)
      · have hpU : p.1 + realEmbed p.2 ∈ U0 :=
          hmargin p.1 (hφ.2 hz) p.2 ht
        have hH_at : ContinuousAt H (p.1 + realEmbed p.2) :=
          (hH_cont (p.1 + realEmbed p.2) hpU).continuousAt
            (hU0_open.mem_nhds hpU)
        have hshift_at :
            ContinuousAt
              (fun q : ComplexChartSpace m × (Fin m → ℝ) =>
                q.1 + realEmbed q.2) p :=
          (continuous_fst.add
            ((continuous_realEmbed (m := m)).comp continuous_snd)).continuousAt
        have hH_comp :
            ContinuousAt
              (fun q : ComplexChartSpace m × (Fin m → ℝ) =>
                H (q.1 + realEmbed q.2)) p :=
          ContinuousAt.comp_of_eq hH_at hshift_at rfl
        have hφ_comp :
            ContinuousAt
              (fun q : ComplexChartSpace m × (Fin m → ℝ) => φ q.1) p :=
          ContinuousAt.comp φ.continuous.continuousAt
            continuous_fst.continuousAt
        have hψ_comp :
            ContinuousAt
              (fun q : ComplexChartSpace m × (Fin m → ℝ) => ψ q.2) p :=
          ContinuousAt.comp ψ.continuous.continuousAt
            continuous_snd.continuousAt
        change ContinuousAt
          (fun q : ComplexChartSpace m × (Fin m → ℝ) =>
            H (q.1 + realEmbed q.2) * (φ q.1 * ψ q.2)) p
        exact hH_comp.mul (hφ_comp.mul hψ_comp)
      · have hψ_zero :
            (ψ : (Fin m → ℝ) → ℂ) =ᶠ[nhds p.2] fun _ => 0 := by
          rwa [notMem_tsupport_iff_eventuallyEq] at ht
        have hψ_zero_pair :
            (fun q : ComplexChartSpace m × (Fin m → ℝ) => ψ q.2)
              =ᶠ[nhds p] fun _ => 0 :=
          hψ_zero.comp_tendsto continuous_snd.continuousAt
        have hM_zero : M.uncurry =ᶠ[nhds p] fun _ => 0 := by
          filter_upwards [hψ_zero_pair] with q hq
          change H (q.1 + realEmbed q.2) * (φ q.1 * ψ q.2) = 0
          simp [hq]
        exact hM_zero.continuousAt
    · have hφ_zero :
          (φ : ComplexChartSpace m → ℂ) =ᶠ[nhds p.1] fun _ => 0 := by
        rwa [notMem_tsupport_iff_eventuallyEq] at hz
      have hφ_zero_pair :
          (fun q : ComplexChartSpace m × (Fin m → ℝ) => φ q.1)
            =ᶠ[nhds p] fun _ => 0 :=
        hφ_zero.comp_tendsto continuous_fst.continuousAt
      have hM_zero : M.uncurry =ᶠ[nhds p] fun _ => 0 := by
        filter_upwards [hφ_zero_pair] with q hq
        change H (q.1 + realEmbed q.2) * (φ q.1 * ψ q.2) = 0
        simp [hq]
      exact hM_zero.continuousAt
  have hM_compact : HasCompactSupport M.uncurry := by
    have hsupport_subset :
        Function.support M.uncurry ⊆
          tsupport (φ : ComplexChartSpace m → ℂ) ×ˢ
            tsupport (ψ : (Fin m → ℝ) → ℂ) := by
      intro p hp
      by_contra hp_prod
      have hzero : M.uncurry p = 0 := by
        by_cases hz : p.1 ∈ tsupport (φ : ComplexChartSpace m → ℂ)
        · have ht : p.2 ∉ tsupport (ψ : (Fin m → ℝ) → ℂ) := by
            intro ht
            exact hp_prod ⟨hz, ht⟩
          have hψ_zero : ψ p.2 = 0 :=
            image_eq_zero_of_notMem_tsupport ht
          change H (p.1 + realEmbed p.2) * (φ p.1 * ψ p.2) = 0
          simp [hψ_zero]
        · have hφ_zero : φ p.1 = 0 :=
            image_eq_zero_of_notMem_tsupport hz
          change H (p.1 + realEmbed p.2) * (φ p.1 * ψ p.2) = 0
          simp [hφ_zero]
      exact hp hzero
    have hprod_compact :
        IsCompact
          (tsupport (φ : ComplexChartSpace m → ℂ) ×ˢ
            tsupport (ψ : (Fin m → ℝ) → ℂ)) :=
      hφ.1.prod hψ_compact
    have htsub :
        tsupport M.uncurry ⊆
          tsupport (φ : ComplexChartSpace m → ℂ) ×ˢ
            tsupport (ψ : (Fin m → ℝ) → ℂ) :=
      closure_minimal hsupport_subset hprod_compact.isClosed
    exact hprod_compact.of_isClosed_subset (isClosed_tsupport _) htsub
  have hleft_expand :
      (∫ y : ComplexChartSpace m, H y * realConvolutionTest φ ψ y) =
        ∫ y : ComplexChartSpace m, ∫ t : Fin m → ℝ, J y t := by
    apply integral_congr_ae
    filter_upwards with y
    rw [realConvolutionTest_apply]
    exact
      (MeasureTheory.integral_const_mul (H y)
        (fun t : Fin m → ℝ => φ (y - realEmbed t) * ψ t)).symm
  have hswap_J :
      (∫ y : ComplexChartSpace m, ∫ t : Fin m → ℝ, J y t) =
        ∫ t : Fin m → ℝ, ∫ y : ComplexChartSpace m, J y t :=
    MeasureTheory.integral_integral_swap_of_hasCompactSupport hJ_cont hJ_compact
  have hchange :
      (∫ t : Fin m → ℝ, ∫ y : ComplexChartSpace m, J y t) =
        ∫ t : Fin m → ℝ, ∫ z : ComplexChartSpace m, M z t := by
    apply integral_congr_ae
    filter_upwards with t
    simpa [J, M] using
      (MeasureTheory.integral_add_right_eq_self
        (μ := (volume : Measure (ComplexChartSpace m)))
        (fun y : ComplexChartSpace m => J y t) (realEmbed t)).symm
  have hswap_M :
      (∫ t : Fin m → ℝ, ∫ z : ComplexChartSpace m, M z t) =
        ∫ z : ComplexChartSpace m, ∫ t : Fin m → ℝ, M z t :=
    (MeasureTheory.integral_integral_swap_of_hasCompactSupport hM_cont hM_compact).symm
  have hright_contract :
      (∫ z : ComplexChartSpace m, ∫ t : Fin m → ℝ, M z t) =
        ∫ z : ComplexChartSpace m,
          (∫ t : Fin m → ℝ, H (z + realEmbed t) * ψ t) * φ z := by
    apply integral_congr_ae
    filter_upwards with z
    calc
      (∫ t : Fin m → ℝ, M z t) =
          ∫ t : Fin m → ℝ, (H (z + realEmbed t) * ψ t) * φ z := by
            apply integral_congr_ae
            filter_upwards with t
            simp [M]
            ring
      _ =
          (∫ t : Fin m → ℝ, H (z + realEmbed t) * ψ t) * φ z := by
            exact
              MeasureTheory.integral_mul_const (φ z)
                (fun t : Fin m → ℝ => H (z + realEmbed t) * ψ t)
  calc
    (∫ y : ComplexChartSpace m, H y * realConvolutionTest φ ψ y)
        = ∫ y : ComplexChartSpace m, ∫ t : Fin m → ℝ, J y t :=
          hleft_expand
    _ = ∫ t : Fin m → ℝ, ∫ y : ComplexChartSpace m, J y t := hswap_J
    _ = ∫ t : Fin m → ℝ, ∫ z : ComplexChartSpace m, M z t := hchange
    _ = ∫ z : ComplexChartSpace m, ∫ t : Fin m → ℝ, M z t := hswap_M
    _ =
        ∫ z : ComplexChartSpace m,
          (∫ t : Fin m → ℝ, H (z + realEmbed t) * ψ t) * φ z :=
          hright_contract

/-- Fundamental-lemma endpoint for the pointwise kernel-representation bridge:
if two continuous local kernels have zero difference against every Schwartz
test supported in an open chart subdomain, then they agree pointwise there. -/
theorem regularizedEnvelope_pointwise_eq_of_test_integral_zero
    (Ucore : Set (ComplexChartSpace m))
    (Gψ Hψ : ComplexChartSpace m → ℂ)
    (hUcore_open : IsOpen Ucore)
    (hG_cont : ContinuousOn Gψ Ucore)
    (hH_cont : ContinuousOn Hψ Ucore)
    (htest_zero :
      ∀ φ : SchwartzMap (ComplexChartSpace m) ℂ,
        SupportsInOpen (φ : ComplexChartSpace m → ℂ) Ucore →
          (∫ z : ComplexChartSpace m, (Gψ z - Hψ z) * φ z) = 0) :
    ∀ z ∈ Ucore, Gψ z = Hψ z := by
  have hdiff_zero :
      ∀ z ∈ Ucore, (Gψ z - Hψ z) = 0 :=
    eq_zero_on_open_of_supportsInOpen_schwartz_integral_zero
      hUcore_open (hG_cont.sub hH_cont) htest_zero
  intro z hz
  exact sub_eq_zero.mp (hdiff_zero z hz)

/-- Fundamental-lemma endpoint in equality-of-pairings form: if two continuous
local kernels have the same integral against every Schwartz test supported in
an open chart subdomain, then they agree pointwise there.  The explicit
integrability hypotheses keep the integral algebra honest. -/
theorem regularizedEnvelope_pointwise_eq_of_test_integral_eq
    (Ucore : Set (ComplexChartSpace m))
    (Gψ Hψ : ComplexChartSpace m → ℂ)
    (hUcore_open : IsOpen Ucore)
    (hG_cont : ContinuousOn Gψ Ucore)
    (hH_cont : ContinuousOn Hψ Ucore)
    (hG_int :
      ∀ φ : SchwartzMap (ComplexChartSpace m) ℂ,
        SupportsInOpen (φ : ComplexChartSpace m → ℂ) Ucore →
          Integrable fun z : ComplexChartSpace m => Gψ z * φ z)
    (hH_int :
      ∀ φ : SchwartzMap (ComplexChartSpace m) ℂ,
        SupportsInOpen (φ : ComplexChartSpace m → ℂ) Ucore →
          Integrable fun z : ComplexChartSpace m => Hψ z * φ z)
    (htest_eq :
      ∀ φ : SchwartzMap (ComplexChartSpace m) ℂ,
        SupportsInOpen (φ : ComplexChartSpace m → ℂ) Ucore →
          (∫ z : ComplexChartSpace m, Gψ z * φ z) =
            ∫ z : ComplexChartSpace m, Hψ z * φ z) :
    ∀ z ∈ Ucore, Gψ z = Hψ z := by
  refine regularizedEnvelope_pointwise_eq_of_test_integral_zero
    Ucore Gψ Hψ hUcore_open hG_cont hH_cont ?_
  intro φ hφ
  calc
    (∫ z : ComplexChartSpace m, (Gψ z - Hψ z) * φ z) =
        ∫ z : ComplexChartSpace m, Gψ z * φ z - Hψ z * φ z := by
          apply integral_congr_ae
          filter_upwards with z
          ring
    _ =
        (∫ z : ComplexChartSpace m, Gψ z * φ z) -
          ∫ z : ComplexChartSpace m, Hψ z * φ z := by
          exact MeasureTheory.integral_sub (hG_int φ hφ) (hH_int φ hφ)
    _ = 0 := sub_eq_zero.mpr (htest_eq φ hφ)

end SCV
