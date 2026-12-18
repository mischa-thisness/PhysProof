import PhysProof.Foundations.Pregeometry.MyrheimMeyerConcentration
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.FloorPow
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Myrheim Meyer Strong Law — Summable deviations on quartic prefixes give an almost-sure subsequence limit. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace PhysProof.MyrheimMeyerStrongLaw
open MyrheimMeyerTwoDimensional (Event Precedes)
open MyrheimMeyerDiamondTransport (Diamond)
open MyrheimMeyerDiamondTransport.Diamond
open MyrheimMeyerConcentration

def subsequence (k : ℕ) : ℕ := (k+2)^4

theorem subsequence_ge_two (k : ℕ) : 2 ≤ subsequence k := by
  dsimp [subsequence]
  exact (by omega : 2 ≤ k+2).trans (le_self_pow₀ (by omega) (by decide : 4 ≠ 0))

theorem subsequence_tendsto : Tendsto subsequence atTop atTop := by
  exact (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp (tendsto_add_atTop_nat 2)

def prefixCount (n : ℕ) (ω : ℕ → Event) : ℝ :=
  causalCount (MyrheimMeyerPoisson.samplePrefix n ω)

theorem prefixCount_nonneg (n : ℕ) (ω : ℕ → Event) : 0 ≤ prefixCount n ω := by
  classical
  change 0 ≤ ∑ ij ∈ (Finset.univ : Finset (Fin n)).offDiag,
    pairScore ij (MyrheimMeyerPoisson.samplePrefix n ω)
  exact Finset.sum_nonneg (fun ij _ => (pairScore_bounds ij _).1)

theorem prefixCount_monotone (ω : ℕ → Event) : Monotone (fun n => prefixCount n ω) := by
  classical
  intro m n hmn
  let e : (Fin m × Fin m) ↪ (Fin n × Fin n) :=
    ⟨fun ij => (ij.1.castLE hmn,ij.2.castLE hmn), by
      intro a b h
      apply Prod.ext <;> apply Fin.ext
      · exact congrArg (fun p => p.1.val) h
      · exact congrArg (fun p => p.2.val) h⟩
  have hs : (Finset.univ : Finset (Fin m)).offDiag.map e ⊆
      (Finset.univ : Finset (Fin n)).offDiag := by
    intro ij hij
    rcases Finset.mem_map.mp hij with ⟨kl,hkl,rfl⟩
    simp only [Finset.mem_offDiag,Finset.mem_univ,true_and] at hkl ⊢
    intro heq
    exact hkl (Fin.ext (congrArg (fun i : Fin n => i.val) heq))
  calc
    prefixCount m ω = ∑ ij ∈ (Finset.univ : Finset (Fin m)).offDiag.map e,
        pairScore ij (MyrheimMeyerPoisson.samplePrefix n ω) := by
      rw [Finset.sum_map]
      change (∑ ij ∈ (Finset.univ : Finset (Fin m)).offDiag,
        pairScore ij (MyrheimMeyerPoisson.samplePrefix m ω)) = _
      apply Finset.sum_congr rfl
      intro ij _
      rfl
    _ ≤ prefixCount n ω :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun ij _ _ => (pairScore_bounds ij _).1)

theorem subsequence_deviation_bound (D : Diamond) (k : ℕ) :
    (Pregeometry.PoissonSpatial.placementLaw D.law)
      {ω | 1/((k:ℝ)+2) ≤ |prefixFraction (subsequence k) ω-1/2|} ≤
        ENNReal.ofReal (64/((k:ℝ)+2)^2) := by
  have hp : 0 < (k:ℝ)+2 := by positivity
  have hb := deviation_probability_bound D (subsequence k) (subsequence_ge_two k)
    (1/((k:ℝ)+2)) (by positivity)
  rw [← prefixFraction_deviation_law D] at hb
  have he : (64/(subsequence k:ℝ))/(1/((k:ℝ)+2))^2 = 64/((k:ℝ)+2)^2 := by
    simp only [subsequence,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat]
    field_simp
  rw [he] at hb
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hb

theorem ae_subsequence_tendsto (D : Diamond) :
    ∀ᵐ ω ∂Pregeometry.PoissonSpatial.placementLaw D.law,
      Tendsto (fun k => prefixFraction (subsequence k) ω) atTop (𝓝 (1/2:ℝ)) := by
  have hsum : Summable (fun k : ℕ => 64/((k:ℝ)+2)^2) := by
    have h := (summable_nat_add_iff 2).2 (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    simpa only [Nat.cast_add,Nat.cast_ofNat,mul_one_div] using h.mul_left 64
  have hs : (∑' k : ℕ, (Pregeometry.PoissonSpatial.placementLaw D.law)
      {ω | 1/((k:ℝ)+2) ≤ |prefixFraction (subsequence k) ω-1/2|}) ≠ ∞ := by
    apply ne_of_lt
    calc
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (64/((k:ℝ)+2)^2) :=
        ENNReal.tsum_le_tsum (subsequence_deviation_bound D)
      _ < ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum]
        exact ENNReal.ofReal_lt_top
  filter_upwards [ae_eventually_notMem hs] with ω hω
  have he : ∀ᶠ k in atTop,
      |prefixFraction (subsequence k) ω-1/2| ≤ 1/((k:ℝ)+2) := by
    filter_upwards [hω] with k hk
    exact (lt_of_not_ge hk).le
  have hzero : Tendsto (fun k : ℕ => 1/((k:ℝ)+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (by
      simpa only [Function.comp_def,Nat.cast_add,Nat.cast_ofNat] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2))
  have hz := squeeze_zero' (Filter.Eventually.of_forall fun k => abs_nonneg _) he hzero
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs] using hz

theorem subsequence_ratio_tendsto :
    Tendsto (fun k => (subsequence (k+1):ℝ)/subsequence k) atTop (𝓝 1) := by
  have hz : Tendsto (fun k : ℕ => 1/((k:ℝ)+2)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_ofNat] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)
  have h := (hz.const_add 1).pow 4
  norm_num only [add_zero,one_pow] at h
  apply h.congr'
  exact Filter.Eventually.of_forall fun k => by
    simp only [subsequence,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat]
    field_simp
    ring

theorem normalized_count (n : ℕ) (hn : 2 ≤ n) (ω : ℕ → Event) :
    prefixCount n ω/(n:ℝ)^2 = (prefixFraction n ω/2)*(1-1/(n:ℝ)) := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := by linarith
  have hn1 : (n:ℝ)-1 ≠ 0 := by linarith
  unfold prefixFraction causalFraction prefixCount
  field_simp

theorem subsequence_sqrt_count (ω : ℕ → Event)
    (hf : Tendsto (fun k => prefixFraction (subsequence k) ω) atTop (𝓝 (1 / 2 : ℝ))) :
    Tendsto (fun k => Real.sqrt (prefixCount (subsequence k) ω)/(subsequence k:ℝ))
      atTop (𝓝 (1/2:ℝ)) := by
  have hz : Tendsto (fun k => 1/(subsequence k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
      subsequence_tendsto)
  have hc : Tendsto (fun k => prefixCount (subsequence k) ω/(subsequence k:ℝ)^2)
      atTop (𝓝 (1/4:ℝ)) := by
    have h := (hf.div_const 2).mul (hz.const_sub 1)
    norm_num only [div_div,one_mul,mul_one,sub_zero] at h
    convert h using 1
    ext k
    exact normalized_count _ (subsequence_ge_two k) ω
  have h := hc.sqrt
  have hs : Real.sqrt (1/4:ℝ) = 1/2 := by
    rw [Real.sqrt_div (by norm_num)]
    norm_num
  simp only [Real.sqrt_div (prefixCount_nonneg _ ω),Real.sqrt_sq (Nat.cast_nonneg _),hs] at h
  exact h

theorem full_fraction_of_subsequence (ω : ℕ → Event)
    (hf : Tendsto (fun k => prefixFraction (subsequence k) ω) atTop (𝓝 (1 / 2 : ℝ))) :
    Tendsto (fun n => prefixFraction n ω) atTop (𝓝 (1/2:ℝ)) := by
  have hu : Monotone (fun n => Real.sqrt (prefixCount n ω)) :=
    fun m n hmn => Real.sqrt_le_sqrt (prefixCount_monotone ω hmn)
  have hs : Tendsto (fun n : ℕ => Real.sqrt (prefixCount n ω)/(n:ℝ))
      atTop (𝓝 (1/2:ℝ)) := by
    apply tendsto_div_of_monotone_of_exists_subseq_tendsto_div _ _ hu
    intro a ha
    refine ⟨subsequence,?_,subsequence_tendsto,subsequence_sqrt_count ω hf⟩
    filter_upwards [subsequence_ratio_tendsto (gt_mem_nhds ha)] with k hk
    have hp : 0 < (subsequence k:ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (subsequence_ge_two k))
    exact (div_le_iff₀ hp).mp hk.le
  have hz : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := ((hs.pow 2).const_mul 2).div (hz.const_sub 1) (by norm_num : (1:ℝ)-0 ≠ 0)
  norm_num only [one_div,inv_pow,one_pow,sub_zero,div_one] at h
  have hlim : Tendsto (fun n : ℕ => (2*(Real.sqrt (prefixCount n ω)/(n:ℝ))^2)/
      (1-1/(n:ℝ))) atTop (𝓝 (1/2:ℝ)) := by
    simpa only [one_div,Pi.div_def] using h
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := by linarith
  have hn1 : (n:ℝ)-1 ≠ 0 := by linarith
  rw [div_pow,Real.sq_sqrt (prefixCount_nonneg n ω)]
  unfold prefixFraction causalFraction prefixCount
  field_simp

theorem ae_prefixFraction_tendsto (D : Diamond) :
    ∀ᵐ ω ∂Pregeometry.PoissonSpatial.placementLaw D.law,
      Tendsto (fun n => prefixFraction n ω) atTop (𝓝 (1/2:ℝ)) := by
  filter_upwards [ae_subsequence_tendsto D] with ω hω
  exact full_fraction_of_subsequence ω hω

theorem ae_normalized_count_tendsto (D : Diamond) :
    ∀ᵐ ω ∂Pregeometry.PoissonSpatial.placementLaw D.law,
      Tendsto (fun n => prefixCount n ω/(n:ℝ)^2) atTop (𝓝 (1/4:ℝ)) := by
  filter_upwards [ae_prefixFraction_tendsto D] with ω hf
  have hz : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (hf.div_const 2).mul (hz.const_sub 1)
  norm_num only [div_div,one_mul,mul_one,sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (normalized_count n hn ω).symm

theorem constant_stream_fraction (p : Event) (n : ℕ) (hn : 2 ≤ n) :
    prefixFraction n (fun _ => p) = 2 := by
  classical
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := by linarith
  have hn1 : (n:ℝ)-1 ≠ 0 := by linarith
  have hc : prefixCount n (fun _ => p) = (n:ℝ)*((n:ℝ)-1) := by
    simp [prefixCount,causalCount,MyrheimMeyerPoisson.samplePrefix,Precedes,
      Finset.offDiag_card,Nat.cast_sub (Nat.le_mul_self n)]
    ring
  change 2/((n:ℝ)*((n:ℝ)-1))*prefixCount n (fun _ => p) = 2
  rw [hc]
  field_simp

theorem constant_stream_not_consistent (p : Event) :
    ¬ Tendsto (fun n => prefixFraction n (fun _ => p)) atTop (𝓝 (1/2:ℝ)) := by
  intro h
  have htwo : Tendsto (fun n => prefixFraction n (fun _ => p)) atTop (𝓝 (2:ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact (constant_stream_fraction p n hn).symm
  have := tendsto_nhds_unique h htwo
  norm_num at this

theorem constant_streams_null (D : Diamond) :
    (Pregeometry.PoissonSpatial.placementLaw D.law)
      {ω | ∃ p : Event, ∀ n : ℕ, ω n = p} = 0 := by
  apply measure_mono_null _ (ae_iff.mp (ae_prefixFraction_tendsto D))
  rintro ω ⟨p,hp⟩
  have heq : ω = fun _ => p := funext hp
  rw [heq]
  exact constant_stream_not_consistent p

example : subsequence 0 = 16 := by norm_num [subsequence]
example (p : Event) : prefixFraction 2 (fun _ => p) = 2 :=
  constant_stream_fraction p 2 le_rfl
example (D : Diamond) :
    ∀ᵐ ω ∂Pregeometry.PoissonSpatial.placementLaw D.law,
      Tendsto (fun n => prefixFraction n ω) atTop (𝓝 (1 / 2 : ℝ)) :=
  ae_prefixFraction_tendsto D

assert_pure_kernel subsequence
assert_pure_kernel subsequence_ge_two
assert_pure_kernel subsequence_tendsto
assert_pure_kernel prefixCount
assert_pure_kernel prefixCount_nonneg
assert_pure_kernel prefixCount_monotone
assert_pure_kernel subsequence_deviation_bound
assert_pure_kernel ae_subsequence_tendsto
assert_pure_kernel subsequence_ratio_tendsto
assert_pure_kernel normalized_count
assert_pure_kernel subsequence_sqrt_count
assert_pure_kernel full_fraction_of_subsequence
assert_pure_kernel ae_prefixFraction_tendsto
assert_pure_kernel ae_normalized_count_tendsto
assert_pure_kernel constant_stream_fraction
assert_pure_kernel constant_stream_not_consistent
assert_pure_kernel constant_streams_null
end PhysProof.MyrheimMeyerStrongLaw
