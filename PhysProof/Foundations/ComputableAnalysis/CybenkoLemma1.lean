import Mathlib.MeasureTheory.VectorMeasure.Basic
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Util.AssertNoSorry
import PhysProof.Targets.NeuralVerification
import PhysProof.Util.AssertPureKernel

/-! ReLU analogue of Cybenko 1989 Lemma 1 — Equal Jordan mass on closed half-spaces, then the ReLU discriminatory property (mu = 0), for compactly supported signed measures. -/

namespace PhysProof.CybenkoLemma1

open MeasureTheory Filter Topology

variable {n : ℕ}

noncomputable def reluRamp (w : Fin n → ℝ) (b : ℝ) : (Fin n → ℝ) → ℝ :=
  fun x => relu (∑ i : Fin n, w i * x i + b)

lemma reluRamp_continuous (w : Fin n → ℝ) (b : ℝ) :
    Continuous (reluRamp w b) := by
  unfold reluRamp
  have hsum : Continuous (fun x : Fin n → ℝ => ∑ i : Fin n, w i * x i) :=
    continuous_finsetSum Finset.univ fun i _ => continuous_const.mul (continuous_apply i)
  exact relu_continuous.comp (hsum.add continuous_const)

@[simp] lemma reluRamp_zero (w : Fin n → ℝ) (b : ℝ) :
    reluRamp w b (0 : Fin n → ℝ) = relu b := by
  unfold reluRamp
  simp

theorem relu_succ_sub_relu_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    relu (t + 1) - relu t = 1 := by
  simp only [relu]
  rw [max_eq_right (by linarith), max_eq_right ht]
  ring

theorem relu_succ_sub_relu_of_add_one_nonpos {t : ℝ} (ht : t + 1 ≤ 0) :
    relu (t + 1) - relu t = 0 := by
  simp only [relu]
  rw [max_eq_left ht, max_eq_left (by linarith)]
  ring

theorem abs_relu_succ_sub_relu_le_one (t : ℝ) : |relu (t + 1) - relu t| ≤ 1 := by
  simp only [relu]
  rcases le_total 0 t with h | h
  · rw [max_eq_right (by linarith), max_eq_right h]; norm_num
  · rcases le_total 0 (t + 1) with h' | h'
    · rw [max_eq_right h', max_eq_left h, abs_le]; constructor <;> linarith
    · rw [max_eq_left h', max_eq_left h]; norm_num

theorem strongDual_apply_eq_sum (L : StrongDual ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    L x = ∑ i, L (Pi.single i 1) * x i := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (Pi.single i (x i) : Fin n → ℝ) = x i • (Pi.single i 1 : Fin n → ℝ) := by
    ext j; simp [Pi.single_apply]
  rw [this, map_smul, smul_eq_mul, mul_comm]

theorem relu_ramp_diff_eq_reluRamp_sub (L : StrongDual ℝ (Fin n → ℝ)) (c : ℝ) (k : ℝ)
    (x : Fin n → ℝ) :
    relu (k * (L x - c) + 1) - relu (k * (L x - c))
      = reluRamp (fun i => k * L (Pi.single i 1)) (-(k * c) + 1) x
        - reluRamp (fun i => k * L (Pi.single i 1)) (-(k * c)) x := by
  have h : ∑ i, k * L (Pi.single i 1) * x i = k * L x := by
    rw [strongDual_apply_eq_sum L x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [reluRamp, h]
  congr 2 <;> ring

theorem tendsto_relu_ramp_diff_indicator (s : ℝ) :
    Tendsto (fun k : ℕ => relu ((k : ℝ) * s + 1) - relu ((k : ℝ) * s)) atTop
      (𝓝 (Set.indicator {t : ℝ | 0 ≤ t} (fun _ => (1 : ℝ)) s)) := by
  by_cases hs : 0 ≤ s
  · rw [Set.indicator_of_mem (show s ∈ {t : ℝ | 0 ≤ t} from hs)]
    refine tendsto_const_nhds.congr (fun k => ?_)
    exact (relu_succ_sub_relu_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hs)).symm
  · rw [Set.indicator_of_notMem (show s ∉ {t : ℝ | 0 ≤ t} from hs)]
    push Not at hs
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (-s))
    refine tendsto_atTop_of_eventually_const (i₀ := N) (fun k hk => ?_)
    apply relu_succ_sub_relu_of_add_one_nonpos
    have hpos : 0 < -s := by linarith
    have h1 : (1 : ℝ) / (-s) < k := lt_of_lt_of_le hN (by exact_mod_cast hk)
    rw [div_lt_iff₀ hpos] at h1
    nlinarith

theorem integrable_reluRamp_of_compact_support (K : Set (Fin n → ℝ)) (hK : IsCompact K)
    (ρ : Measure (Fin n → ℝ)) [IsFiniteMeasure ρ] (hρ : ρ Kᶜ = 0) (w : Fin n → ℝ) (b : ℝ) :
    Integrable (reluRamp w b) ρ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (reluRamp_continuous w b).continuousOn
  refine Integrable.of_bound (reluRamp_continuous w b).aestronglyMeasurable C ?_
  have hae : ∀ᵐ x ∂ρ, x ∈ K := by
    rw [ae_iff]
    simpa [Set.compl_def] using hρ
  filter_upwards [hae] with x hx
  exact hC x hx

theorem jordan_parts_eq_on_halfspace
    (K : Set (Fin n → ℝ)) (hK : IsCompact K) (μ : SignedMeasure (Fin n → ℝ))
    (hKpos : μ.toJordanDecomposition.posPart Kᶜ = 0)
    (hKneg : μ.toJordanDecomposition.negPart Kᶜ = 0)
    (hμ : ∀ w : Fin n → ℝ, ∀ b : ℝ,
      ∫ x, reluRamp w b x ∂(μ.toJordanDecomposition.posPart)
        - ∫ x, reluRamp w b x ∂(μ.toJordanDecomposition.negPart) = 0)
    (L : StrongDual ℝ (Fin n → ℝ)) (c : ℝ) :
    μ.toJordanDecomposition.posPart {x | c ≤ L x}
      = μ.toJordanDecomposition.negPart {x | c ≤ L x} := by
  set P := μ.toJordanDecomposition.posPart
  set N := μ.toJordanDecomposition.negPart
  set S : Set (Fin n → ℝ) := {x | c ≤ L x}
  have hSmeas : MeasurableSet S :=
    measurableSet_le measurable_const L.continuous.measurable
  let F : ℕ → (Fin n → ℝ) → ℝ := fun k x =>
    relu ((k : ℝ) * (L x - c) + 1) - relu ((k : ℝ) * (L x - c))
  have hFcont : ∀ k, Continuous (F k) := by
    intro k
    simp only [F, relu]
    fun_prop
  have hFeq : ∀ k, ∫ x, F k x ∂P = ∫ x, F k x ∂N := by
    intro k
    have e : F k = fun x =>
        reluRamp (fun i => (k : ℝ) * L (Pi.single i 1)) (-((k : ℝ) * c) + 1) x
          - reluRamp (fun i => (k : ℝ) * L (Pi.single i 1)) (-((k : ℝ) * c)) x := by
      funext x; exact relu_ramp_diff_eq_reluRamp_sub L c k x
    rw [e, integral_sub (integrable_reluRamp_of_compact_support K hK P hKpos _ _)
        (integrable_reluRamp_of_compact_support K hK P hKpos _ _),
      integral_sub (integrable_reluRamp_of_compact_support K hK N hKneg _ _)
        (integrable_reluRamp_of_compact_support K hK N hKneg _ _)]
    have h1 := hμ (fun i => (k : ℝ) * L (Pi.single i 1)) (-((k : ℝ) * c) + 1)
    have h2 := hμ (fun i => (k : ℝ) * L (Pi.single i 1)) (-((k : ℝ) * c))
    linarith
  have hlim : ∀ (ρ : Measure (Fin n → ℝ)) [IsFiniteMeasure ρ],
      Tendsto (fun k => ∫ x, F k x ∂ρ) atTop (𝓝 (ρ.real S)) := by
    intro ρ _
    have hind : ∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂ρ = ρ.real S :=
      integral_indicator_one hSmeas
    rw [← hind]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun k => (hFcont k).aestronglyMeasurable) (integrable_const 1)
      (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs]
      exact abs_relu_succ_sub_relu_le_one _
    · have := tendsto_relu_ramp_diff_indicator (L x - c)
      have hindx : Set.indicator {t : ℝ | 0 ≤ t} (fun _ => (1 : ℝ)) (L x - c)
          = S.indicator (fun _ => (1 : ℝ)) x := by
        by_cases hx : c ≤ L x
        · rw [Set.indicator_of_mem (show L x - c ∈ {t : ℝ | 0 ≤ t} by simp; linarith),
            Set.indicator_of_mem (show x ∈ S from hx)]
        · rw [Set.indicator_of_notMem (show L x - c ∉ {t : ℝ | 0 ≤ t} by simp; linarith),
            Set.indicator_of_notMem (show x ∉ S from hx)]
      rw [hindx] at this
      exact this
  have hP := hlim P
  have hN := hlim N
  simp_rw [hFeq] at hP
  have hreal : P.real S = N.real S := tendsto_nhds_unique hP hN
  rw [measureReal_def, measureReal_def] at hreal
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P S) (measure_ne_top N S)).mp hreal

theorem relu_discriminatory_axiom
    (K : Set (Fin n → ℝ)) (hK : IsCompact K)
    (μ : SignedMeasure (Fin n → ℝ))
    (hKpos : μ.toJordanDecomposition.posPart Kᶜ = 0)
    (hKneg : μ.toJordanDecomposition.negPart Kᶜ = 0)
    (hμ : ∀ w : Fin n → ℝ, ∀ b : ℝ,
      ∫ x, reluRamp w b x ∂(μ.toJordanDecomposition.posPart)
        - ∫ x, reluRamp w b x ∂(μ.toJordanDecomposition.negPart) = 0) :
    μ = 0 := by
  set P := μ.toJordanDecomposition.posPart
  set N := μ.toJordanDecomposition.negPart
  have hmap : ∀ L : StrongDual ℝ (Fin n → ℝ), P.map L = N.map L := by
    intro L
    refine Measure.ext_of_Ici _ _ (fun c => ?_)
    rw [Measure.map_apply L.continuous.measurable measurableSet_Ici,
      Measure.map_apply L.continuous.measurable measurableSet_Ici]
    exact jordan_parts_eq_on_halfspace K hK μ hKpos hKneg hμ L c
  have hPN : P = N := by
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one, hmap L]
  have hsing : P ⟂ₘ N := μ.toJordanDecomposition.mutuallySingular
  rw [← hPN] at hsing
  have hP0 : P = 0 := (Measure.MutuallySingular.self_iff P).mp hsing
  have hN0 : N = 0 := hPN ▸ hP0
  have hj : μ.toJordanDecomposition = 0 :=
    JordanDecomposition.ext (hP0.trans JordanDecomposition.zero_posPart.symm)
      (hN0.trans JordanDecomposition.zero_negPart.symm)
  rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition μ, hj,
    JordanDecomposition.toSignedMeasure_zero]

end PhysProof.CybenkoLemma1

assert_no_sorry PhysProof.CybenkoLemma1.relu_discriminatory_axiom
assert_no_sorry PhysProof.CybenkoLemma1.jordan_parts_eq_on_halfspace

assert_pure_kernel PhysProof.CybenkoLemma1.relu_discriminatory_axiom
assert_pure_kernel PhysProof.CybenkoLemma1.jordan_parts_eq_on_halfspace
