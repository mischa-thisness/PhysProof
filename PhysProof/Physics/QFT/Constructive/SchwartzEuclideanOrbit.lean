import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Util.AssertNoSorry

/-! Euclidean orbits of Schwartz functions — Translations and rotations act continuously on n-point test functions, in the Schwartz topology. -/

open Filter Topology SchwartzMap

namespace PhysProof.Constructive.LatticeContinuum

section General

variable {X V F : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem schwartz_weighted_tail {k : ℕ} {r C y z t : ℝ} (hr : 0 < r) (ht : r ≤ t) (hC : 0 ≤ C)
    (hy : t ^ (k + 1) * y ≤ C) (hz : t ^ (k + 1) * z ≤ C) :
    t ^ k * (y + z) ≤ 2 * C / r := by
  have htpos : 0 < t := hr.trans_le ht
  have h1 : t ^ k * (y + z) ≤ 2 * C / t := by
    rw [le_div_iff₀ htpos]
    calc t ^ k * (y + z) * t = t ^ (k + 1) * y + t ^ (k + 1) * z := by ring
      _ ≤ 2 * C := by linarith
  exact h1.trans (div_le_div_of_nonneg_left (by positivity) hr ht)

theorem schwartz_continuousAt_of_joint [ProperSpace V] (Φ : X → 𝓢(V, F)) (x₀ : X)
    (hjoint : ∀ n : ℕ, Continuous fun q : X × V => iteratedFDeriv ℝ n (Φ q.1) q.2)
    (hbound : ∀ k n : ℕ, ∃ C : ℝ, ∀ᶠ g in 𝓝 x₀, ∀ v,
      ‖v‖ ^ k * ‖iteratedFDeriv ℝ n (Φ g) v‖ ≤ C) :
    ContinuousAt Φ x₀ := by
  refine ((schwartz_withSeminorms ℝ V F).tendsto_nhds Φ (Φ x₀)).2 ?_
  rintro ⟨k, n⟩ ε hε
  obtain ⟨C₀, hC₀⟩ := hbound (k + 1) n
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ g in 𝓝 x₀, ∀ v,
      ‖v‖ ^ (k + 1) * ‖iteratedFDeriv ℝ n (Φ g) v‖ ≤ C :=
    ⟨max C₀ 0, le_max_right _ _, hC₀.mono fun g hg v => (hg v).trans (le_max_left _ _)⟩
  have hsub : ∀ g v, iteratedFDeriv ℝ n (Φ g - Φ x₀ : 𝓢(V, F)) v =
      iteratedFDeriv ℝ n (Φ g) v - iteratedFDeriv ℝ n (Φ x₀) v := by
    intro g v
    exact iteratedFDeriv_sub_apply ((Φ g).contDiffAt n) ((Φ x₀).contDiffAt n)
  set r : ℝ := 4 * C / ε + 1 with hr
  have hrpos : 0 < r := by positivity
  have hcomp : ∀ᶠ g in 𝓝 x₀, ∀ v ∈ Metric.closedBall (0 : V) r,
      ‖v‖ ^ k * ‖iteratedFDeriv ℝ n (Φ g) v - iteratedFDeriv ℝ n (Φ x₀) v‖ < ε / 2 := by
    refine (isCompact_closedBall (0 : V) r).eventually_forall_of_forall_eventually
      (P := fun g v => ‖v‖ ^ k *
        ‖iteratedFDeriv ℝ n (Φ g) v - iteratedFDeriv ℝ n (Φ x₀) v‖ < ε / 2) ?_
    intro v _
    have hc : Continuous fun q : X × V => ‖q.2‖ ^ k *
        ‖iteratedFDeriv ℝ n (Φ q.1) q.2 - iteratedFDeriv ℝ n (Φ x₀) q.2‖ := by
      have h0 : Continuous fun q : X × V => iteratedFDeriv ℝ n (Φ x₀) q.2 :=
        (hjoint n).comp (continuous_const.prodMk continuous_snd)
      exact (continuous_snd.norm.pow k).mul ((hjoint n).sub h0).norm
    refine hc.continuousAt.eventually_lt continuousAt_const ?_
    simpa using half_pos hε
  filter_upwards [hC, hcomp] with g hg hgc
  have hx₀ := hC.self_of_nhds
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k n _ (half_pos hε).le ?_)
    (half_lt_self hε)
  intro v
  rw [hsub]
  by_cases hv : ‖v‖ ≤ r
  · exact (hgc v (by simpa using hv)).le
  · have hv' : r ≤ ‖v‖ := (not_le.1 hv).le
    calc ‖v‖ ^ k * ‖iteratedFDeriv ℝ n (Φ g) v - iteratedFDeriv ℝ n (Φ x₀) v‖
        ≤ ‖v‖ ^ k * (‖iteratedFDeriv ℝ n (Φ g) v‖ + ‖iteratedFDeriv ℝ n (Φ x₀) v‖) := by
          gcongr
          exact norm_sub_le _ _
      _ ≤ 2 * C / r := schwartz_weighted_tail hrpos hv' hC0 (hg v) (hx₀ v)
      _ ≤ ε / 2 := by
          rw [div_le_div_iff₀ hrpos two_pos, hr]
          have : ε * (4 * C / ε + 1) = 4 * C + ε := by field_simp
          rw [this]
          linarith

theorem continuous_schwartz_translate [ProperSpace V] [NormedSpace ℂ F]
    (f : 𝓢(V, F)) : Continuous fun b : V => compSubConstCLM ℂ b f := by
  have hd : ∀ (n : ℕ) (b v : V), iteratedFDeriv ℝ n (compSubConstCLM ℂ b f) v =
      iteratedFDeriv ℝ n f (v - b) := fun n b v => iteratedFDeriv_comp_sub n b v
  refine continuous_iff_continuousAt.2 fun b₀ => schwartz_continuousAt_of_joint _ b₀ ?_ ?_
  · intro n
    simp only [hd]
    exact ((f.smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top)).comp
      (continuous_snd.sub continuous_fst)
  · intro k n
    set A : ℝ := ‖b₀‖ + 1
    refine ⟨(1 + A) ^ k * (2 ^ k * ((Finset.Iic (k, n)).sup
      (schwartzSeminormFamily ℝ V F)) f), ?_⟩
    have hball : ∀ᶠ b in 𝓝 b₀, ‖b‖ < A :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const (lt_add_one _)
    filter_upwards [hball] with b hb v
    rw [hd]
    have h1 : ‖v‖ ≤ (1 + A) * (1 + ‖v - b‖) := by
      have h2 : ‖v‖ ≤ ‖v - b‖ + ‖b‖ := by simpa using norm_add_le (v - b) b
      have h3 : 0 ≤ A * ‖v - b‖ := by positivity
      nlinarith [norm_nonneg (v - b)]
    calc ‖v‖ ^ k * ‖iteratedFDeriv ℝ n f (v - b)‖
        ≤ ((1 + A) * (1 + ‖v - b‖)) ^ k * ‖iteratedFDeriv ℝ n f (v - b)‖ := by gcongr
      _ = (1 + A) ^ k * ((1 + ‖v - b‖) ^ k * ‖iteratedFDeriv ℝ n f (v - b)‖) := by
          rw [mul_pow, mul_assoc]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, n)) le_rfl le_rfl f (v - b)

theorem continuous_schwartz_isometry_orbit [ProperSpace V] (f : 𝓢(V, F))
    (Φ : X → 𝓢(V, F)) (L : X → V →L[ℝ] V) (hL : Continuous L)
    (hiso : ∀ g v, ‖L g v‖ = ‖v‖) (hΦ : ∀ g v, Φ g v = f (L g v)) : Continuous Φ := by
  have hd : ∀ (n : ℕ) (g : X) (v : V), iteratedFDeriv ℝ n (Φ g) v =
      (iteratedFDeriv ℝ n f (L g v)).compContinuousLinearMap fun _ => L g := by
    intro n g v
    have : (Φ g : V → F) = f ∘ L g := funext (hΦ g)
    rw [this]
    exact (L g).iteratedFDeriv_comp_right (f.smooth ⊤) v (mod_cast le_top)
  refine continuous_iff_continuousAt.2 fun g₀ => schwartz_continuousAt_of_joint _ g₀ ?_ ?_
  · intro n
    simp only [hd]
    have h1 : Continuous fun q : X × V => iteratedFDeriv ℝ n f (L q.1 q.2) :=
      ((f.smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top)).comp
        ((hL.comp continuous_fst).clm_apply continuous_snd)
    have h2 : Continuous fun q : X × V =>
        ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
          (fun _ : Fin n => V) (fun _ : Fin n => V) F (fun _ => L q.1) :=
      (ContinuousMultilinearMap.cont _).comp
        (continuous_pi fun _ => hL.comp continuous_fst)
    exact h2.clm_apply h1
  · intro k n
    refine ⟨SchwartzMap.seminorm ℝ k n f, Eventually.of_forall fun g v => ?_⟩
    rw [hd]
    have hLn : ‖L g‖ ≤ 1 :=
      (L g).opNorm_le_bound zero_le_one fun w => by rw [hiso, one_mul]
    have h3 : ‖(iteratedFDeriv ℝ n f (L g v)).compContinuousLinearMap fun _ => L g‖ ≤
        ‖iteratedFDeriv ℝ n f (L g v)‖ := by
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rw [Finset.prod_const]
      exact pow_le_one₀ (norm_nonneg _) hLn
    calc ‖v‖ ^ k * _ ≤ ‖L g v‖ ^ k * ‖iteratedFDeriv ℝ n f (L g v)‖ := by
          rw [hiso]
          gcongr
      _ ≤ _ := le_seminorm ℝ k n f (L g v)

end General

abbrev OrthogonalMatrix (d : ℕ) := Matrix.orthogonalGroup (Fin d) ℝ

abbrev Configuration (n d : ℕ) := Fin n → EuclideanSpace ℝ (Fin d)

abbrev NPointTest (n d : ℕ) := 𝓢(Configuration n d, ℂ)

noncomputable def rotatePoint {d : ℕ} (R : OrthogonalMatrix d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (R : Matrix (Fin d) (Fin d) ℝ)

theorem rotatePoint_apply {d : ℕ} (R : OrthogonalMatrix d) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : rotatePoint R x i = ∑ j, R.1 i j * x j := by
  rfl

theorem rotatePoint_mul {d : ℕ} (R R' : OrthogonalMatrix d) (x : EuclideanSpace ℝ (Fin d)) :
    rotatePoint (R * R') x = rotatePoint R (rotatePoint R' x) := by
  unfold rotatePoint
  rw [Matrix.UnitaryGroup.mul_val, map_mul]
  rfl

theorem rotatePoint_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    rotatePoint (1 : OrthogonalMatrix d) x = x := by
  unfold rotatePoint
  rw [Matrix.UnitaryGroup.one_val, map_one]
  rfl

theorem rotatePoint_norm {d : ℕ} (R : OrthogonalMatrix d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖rotatePoint R x‖ = ‖x‖ := by
  have hm : rotatePoint R ∈
      unitary (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) R.2
  exact ContinuousLinearMap.norm_map_of_mem_unitary hm x

theorem continuous_rotatePoint {d : ℕ} : Continuous (rotatePoint (d := d)) := by
  have h : Continuous (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) :=
    LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toAlgEquiv.toLinearMap
  exact h.comp continuous_subtype_val

noncomputable def rotateConfigurationCLM (n : ℕ) {d : ℕ} (R : OrthogonalMatrix d) :
    Configuration n d →L[ℝ] Configuration n d :=
  ContinuousLinearMap.pi fun k => (rotatePoint R).comp (ContinuousLinearMap.proj k)

theorem rotateConfigurationCLM_apply {n d : ℕ} (R : OrthogonalMatrix d)
    (x : Configuration n d) (k : Fin n) :
    rotateConfigurationCLM n R x k = rotatePoint R (x k) := rfl

theorem rotateConfigurationCLM_mul {n d : ℕ} (R R' : OrthogonalMatrix d)
    (x : Configuration n d) : rotateConfigurationCLM n (R * R') x =
      rotateConfigurationCLM n R (rotateConfigurationCLM n R' x) :=
  funext fun k => rotatePoint_mul R R' (x k)

theorem rotateConfigurationCLM_one {n d : ℕ} (x : Configuration n d) :
    rotateConfigurationCLM n (1 : OrthogonalMatrix d) x = x :=
  funext fun k => rotatePoint_one (x k)

theorem rotateConfigurationCLM_norm {n d : ℕ} (R : OrthogonalMatrix d)
    (x : Configuration n d) : ‖rotateConfigurationCLM n R x‖ = ‖x‖ := by
  simp only [Pi.norm_def, Pi.nnnorm_def]
  congr 1
  refine Finset.sup_congr rfl fun k _ => ?_
  exact NNReal.eq (rotatePoint_norm R (x k))

theorem continuous_rotateConfigurationCLM (n d : ℕ) :
    Continuous fun R : OrthogonalMatrix d => rotateConfigurationCLM n R := by
  refine continuous_clm_apply.2 fun x => continuous_pi fun k => ?_
  exact (continuous_rotatePoint (d := d)).clm_apply continuous_const

noncomputable def rotateConfiguration (n : ℕ) {d : ℕ} (R : OrthogonalMatrix d) :
    Configuration n d ≃L[ℝ] Configuration n d :=
  ContinuousLinearEquiv.equivOfInverse (rotateConfigurationCLM n R) (rotateConfigurationCLM n R⁻¹)
    (fun x => by rw [← rotateConfigurationCLM_mul, inv_mul_cancel, rotateConfigurationCLM_one])
    (fun x => by rw [← rotateConfigurationCLM_mul, mul_inv_cancel, rotateConfigurationCLM_one])

noncomputable def translateTest (n : ℕ) {d : ℕ} (b : EuclideanSpace ℝ (Fin d)) :
    NPointTest n d →L[ℂ] NPointTest n d :=
  compSubConstCLM ℂ (fun _ => b)

noncomputable def rotateTest (n : ℕ) {d : ℕ} (R : OrthogonalMatrix d) :
    NPointTest n d →L[ℂ] NPointTest n d :=
  compCLMOfContinuousLinearEquiv ℂ (rotateConfiguration n R)

theorem translateTest_apply {n d : ℕ} (b : EuclideanSpace ℝ (Fin d)) (f : NPointTest n d)
    (x : Configuration n d) : translateTest n b f x = f fun k => x k - b := rfl

theorem rotateTest_apply {n d : ℕ} (R : OrthogonalMatrix d) (f : NPointTest n d)
    (x : Configuration n d) : rotateTest n R f x = f fun k => rotatePoint R (x k) := rfl

theorem rotateTest_mul {n d : ℕ} (R R' : OrthogonalMatrix d) (f : NPointTest n d) :
    rotateTest n (R * R') f = rotateTest n R' (rotateTest n R f) := by
  ext x
  simp only [rotateTest_apply, rotatePoint_mul]

theorem rotateTest_one {n d : ℕ} (f : NPointTest n d) :
    rotateTest n (1 : OrthogonalMatrix d) f = f := by
  ext x
  simp only [rotateTest_apply, rotatePoint_one]

theorem continuous_translateTest {n d : ℕ} (f : NPointTest n d) :
    Continuous fun b : EuclideanSpace ℝ (Fin d) => translateTest n b f :=
  (continuous_schwartz_translate f).comp (continuous_pi fun _ => continuous_id)

theorem continuous_rotateTest {n d : ℕ} (f : NPointTest n d) :
    Continuous fun R : OrthogonalMatrix d => rotateTest n R f :=
  continuous_schwartz_isometry_orbit f _ (rotateConfigurationCLM n)
    (continuous_rotateConfigurationCLM n d) rotateConfigurationCLM_norm fun _ _ => rfl

assert_no_sorry continuous_translateTest
assert_no_sorry continuous_rotateTest
assert_pure_kernel continuous_translateTest
assert_pure_kernel continuous_rotateTest

end PhysProof.Constructive.LatticeContinuum
