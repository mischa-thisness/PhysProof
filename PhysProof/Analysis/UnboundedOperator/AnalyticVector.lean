import PhysProof.Analysis.UnboundedOperator.Adjoint
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Util.AssertNoSorry
import PhysProof.Analysis.UnboundedOperator.Closure
import PhysProof.Analysis.UnboundedOperator.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Analytic Vectors & Nelson's Theorem — Nelson's analytic-vector criterion for essential self-adjointness. -/

noncomputable section

namespace PhysProof

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace UnboundedOperator

structure AnalyticOrbit (T : UnboundedOperator H) (x : H) where
  seq : ℕ → H
  seq_zero : seq 0 = x
  seq_in_domain : ∀ n, seq n ∈ T.domain
  seq_step : ∀ n, T.toFun ⟨seq n, seq_in_domain n⟩ = seq (n + 1)
  radius : ℝ
  radius_pos : 0 < radius
  series_summable :
    Summable (fun n : ℕ => ‖seq n‖ * radius ^ n / (Nat.factorial n : ℝ))

def AnalyticVector (T : UnboundedOperator H) (x : H) : Prop :=
  Nonempty (AnalyticOrbit T x)

def analyticVectorSet (T : UnboundedOperator H) : Set H :=
  { x : H | AnalyticVector T x }

def HasDenseAnalyticVectors (T : UnboundedOperator H) : Prop :=
  Dense (analyticVectorSet T)

def AnalyticOrbit.zero (T : UnboundedOperator H) : AnalyticOrbit T (0 : H) where
  seq _ := (0 : H)
  seq_zero := rfl
  seq_in_domain _ := Submodule.zero_mem _
  seq_step _ := T.toFun.map_zero
  radius := 1
  radius_pos := one_pos
  series_summable := by simp

def AnalyticOrbit.zeroAtRadius (T : UnboundedOperator H) (R : ℝ) (hR : 0 < R) :
    AnalyticOrbit T (0 : H) where
  seq _ := (0 : H)
  seq_zero := rfl
  seq_in_domain _ := Submodule.zero_mem _
  seq_step _ := T.toFun.map_zero
  radius := R
  radius_pos := hR
  series_summable := by simp

lemma zero_isAnalyticVector (T : UnboundedOperator H) :
    AnalyticVector T (0 : H) :=
  ⟨AnalyticOrbit.zero T⟩

lemma zero_mem_analyticVectorSet (T : UnboundedOperator H) :
    (0 : H) ∈ analyticVectorSet T :=
  zero_isAnalyticVector T

lemma AnalyticOrbit.radius_pos' {T : UnboundedOperator H} {x : H}
    (o : AnalyticOrbit T x) : 0 < o.radius :=
  o.radius_pos

def AnalyticOrbit.smul {T : UnboundedOperator H} {x : H}
    (o : AnalyticOrbit T x) (c : ℂ) : AnalyticOrbit T (c • x) where
  seq n := c • o.seq n
  seq_zero := by rw [o.seq_zero]
  seq_in_domain n := Submodule.smul_mem _ c (o.seq_in_domain n)
  seq_step n := by
    have h_subtype :
        (⟨c • o.seq n, Submodule.smul_mem _ c (o.seq_in_domain n)⟩ : T.domain)
          = c • (⟨o.seq n, o.seq_in_domain n⟩ : T.domain) := rfl
    rw [h_subtype, LinearMap.map_smul, o.seq_step]
  radius := o.radius
  radius_pos := o.radius_pos
  series_summable := by
    have hfn :
        (fun n : ℕ => ‖c • o.seq n‖ * o.radius ^ n / (Nat.factorial n : ℝ))
          = (fun n : ℕ => ‖c‖ *
              (‖o.seq n‖ * o.radius ^ n / (Nat.factorial n : ℝ))) := by
      funext n
      rw [norm_smul]
      ring
    rw [hfn]
    exact o.series_summable.mul_left _

lemma AnalyticVector.smul {T : UnboundedOperator H} {x : H} (c : ℂ)
    (h : AnalyticVector T x) : AnalyticVector T (c • x) := by
  obtain ⟨o⟩ := h
  exact ⟨o.smul c⟩

lemma analyticVectorSet_smul_mem {T : UnboundedOperator H} {x : H} (c : ℂ)
    (hx : x ∈ analyticVectorSet T) : c • x ∈ analyticVectorSet T :=
  AnalyticVector.smul c hx

lemma AnalyticOrbit.summable_at_smaller_radius
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    {r : ℝ} (hr_nonneg : 0 ≤ r) (hr_le : r ≤ o.radius) :
    Summable (fun n : ℕ => ‖o.seq n‖ * r ^ n / (Nat.factorial n : ℝ)) := by
  apply Summable.of_nonneg_of_le _ _ o.series_summable
  · intro n
    have : 0 ≤ r ^ n := pow_nonneg hr_nonneg n
    have : 0 ≤ ‖o.seq n‖ := norm_nonneg _
    positivity
  · intro n
    have h_pow : r ^ n ≤ o.radius ^ n := pow_le_pow_left₀ hr_nonneg hr_le n
    have h_fact_pos : 0 < (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.factorial_pos n
    apply div_le_div_of_nonneg_right _ h_fact_pos.le
    exact mul_le_mul_of_nonneg_left h_pow (norm_nonneg _)

def AnalyticOrbit.add {T : UnboundedOperator H} {x y : H}
    (a : AnalyticOrbit T x) (b : AnalyticOrbit T y) :
    AnalyticOrbit T (x + y) where
  seq n := a.seq n + b.seq n
  seq_zero := by rw [a.seq_zero, b.seq_zero]
  seq_in_domain n :=
    Submodule.add_mem _ (a.seq_in_domain n) (b.seq_in_domain n)
  seq_step n := by
    have h_subtype :
        (⟨a.seq n + b.seq n,
            Submodule.add_mem _ (a.seq_in_domain n) (b.seq_in_domain n)⟩
            : T.domain)
          = (⟨a.seq n, a.seq_in_domain n⟩ : T.domain)
              + ⟨b.seq n, b.seq_in_domain n⟩ := rfl
    rw [h_subtype, LinearMap.map_add, a.seq_step, b.seq_step]
  radius := min a.radius b.radius
  radius_pos := lt_min a.radius_pos b.radius_pos
  series_summable := by
    set r : ℝ := min a.radius b.radius with hr_def
    have hr_pos : 0 < r := lt_min a.radius_pos b.radius_pos
    have hr_le_a : r ≤ a.radius := min_le_left _ _
    have hr_le_b : r ≤ b.radius := min_le_right _ _
    have ha_at_r : Summable (fun n : ℕ =>
        ‖a.seq n‖ * r ^ n / (Nat.factorial n : ℝ)) :=
      a.summable_at_smaller_radius hr_pos.le hr_le_a
    have hb_at_r : Summable (fun n : ℕ =>
        ‖b.seq n‖ * r ^ n / (Nat.factorial n : ℝ)) :=
      b.summable_at_smaller_radius hr_pos.le hr_le_b
    have hab_at_r : Summable (fun n : ℕ =>
        ‖a.seq n‖ * r ^ n / (Nat.factorial n : ℝ)
          + ‖b.seq n‖ * r ^ n / (Nat.factorial n : ℝ)) :=
      ha_at_r.add hb_at_r
    apply Summable.of_nonneg_of_le _ _ hab_at_r
    · intro n
      positivity
    · intro n
      have h_tri : ‖a.seq n + b.seq n‖ ≤ ‖a.seq n‖ + ‖b.seq n‖ :=
        norm_add_le _ _
      have h_rn : 0 ≤ r ^ n := pow_nonneg hr_pos.le n
      have h_fact_pos : 0 < (Nat.factorial n : ℝ) := by
        exact_mod_cast Nat.factorial_pos n
      calc ‖a.seq n + b.seq n‖ * r ^ n / (Nat.factorial n : ℝ)
          ≤ (‖a.seq n‖ + ‖b.seq n‖) * r ^ n / (Nat.factorial n : ℝ) := by
            apply div_le_div_of_nonneg_right _ h_fact_pos.le
            exact mul_le_mul_of_nonneg_right h_tri h_rn
        _ = ‖a.seq n‖ * r ^ n / (Nat.factorial n : ℝ)
              + ‖b.seq n‖ * r ^ n / (Nat.factorial n : ℝ) := by ring

lemma AnalyticVector.add {T : UnboundedOperator H} {x y : H}
    (hx : AnalyticVector T x) (hy : AnalyticVector T y) :
    AnalyticVector T (x + y) := by
  obtain ⟨a⟩ := hx
  obtain ⟨b⟩ := hy
  exact ⟨a.add b⟩

lemma analyticVectorSet_add_mem {T : UnboundedOperator H} {x y : H}
    (hx : x ∈ analyticVectorSet T) (hy : y ∈ analyticVectorSet T) :
    x + y ∈ analyticVectorSet T :=
  AnalyticVector.add hx hy

def analyticSubmodule (T : UnboundedOperator H) : Submodule ℂ H where
  carrier := analyticVectorSet T
  zero_mem' := zero_mem_analyticVectorSet T
  add_mem' := analyticVectorSet_add_mem
  smul_mem' c _ hx := analyticVectorSet_smul_mem c hx

@[simp] lemma analyticSubmodule_coe (T : UnboundedOperator H) :
    (analyticSubmodule T : Set H) = analyticVectorSet T := rfl

lemma mem_analyticSubmodule_iff {T : UnboundedOperator H} {x : H} :
    x ∈ analyticSubmodule T ↔ AnalyticVector T x := Iff.rfl

lemma dense_analyticSubmodule_iff_hasDense (T : UnboundedOperator H) :
    Dense ((analyticSubmodule T : Set H)) ↔ HasDenseAnalyticVectors T :=
  Iff.rfl

def UniformAnalyticVector (T : UnboundedOperator H) (R : ℝ) (x : H) : Prop :=
  ∃ o : AnalyticOrbit T x, R ≤ o.radius

def uniformAnalyticVectorSet (T : UnboundedOperator H) (R : ℝ) : Set H :=
  { x : H | UniformAnalyticVector T R x }

lemma zero_mem_uniformAnalyticVectorSet (T : UnboundedOperator H) {R : ℝ}
    (hR : 0 < R) : (0 : H) ∈ uniformAnalyticVectorSet T R :=
  ⟨AnalyticOrbit.zeroAtRadius T R hR, le_refl R⟩

lemma uniformAnalyticVectorSet_smul_mem {T : UnboundedOperator H} {R : ℝ}
    {x : H} (c : ℂ) (hx : x ∈ uniformAnalyticVectorSet T R) :
    c • x ∈ uniformAnalyticVectorSet T R := by
  obtain ⟨o, ho⟩ := hx
  exact ⟨o.smul c, ho⟩

lemma uniformAnalyticVectorSet_add_mem {T : UnboundedOperator H} {R : ℝ}
    {x y : H} (hx : x ∈ uniformAnalyticVectorSet T R)
    (hy : y ∈ uniformAnalyticVectorSet T R) :
    x + y ∈ uniformAnalyticVectorSet T R := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨a.add b, le_min ha hb⟩

def uniformAnalyticSubmodule (T : UnboundedOperator H) (R : ℝ) (hR : 0 < R) :
    Submodule ℂ H where
  carrier := uniformAnalyticVectorSet T R
  zero_mem' := zero_mem_uniformAnalyticVectorSet T hR
  add_mem' := uniformAnalyticVectorSet_add_mem
  smul_mem' c _ hx := uniformAnalyticVectorSet_smul_mem c hx

lemma UniformAnalyticVector.toAnalyticVector
    {T : UnboundedOperator H} {R : ℝ} {x : H}
    (hx : UniformAnalyticVector T R x) : AnalyticVector T x := by
  obtain ⟨o, _⟩ := hx
  exact ⟨o⟩

lemma uniformAnalyticSubmodule_le_analyticSubmodule
    (T : UnboundedOperator H) {R : ℝ} (hR : 0 < R) :
    uniformAnalyticSubmodule T R hR ≤ analyticSubmodule T :=
  fun _ hx => UniformAnalyticVector.toAnalyticVector hx

lemma AnalyticOrbit.summable_complex_smul
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    (t : ℂ) (ht : ‖t‖ < o.radius) :
    Summable (fun n : ℕ =>
      (t ^ n / (Nat.factorial n : ℂ)) • o.seq n) := by
  apply Summable.of_norm
  have h_norm_eq :
      (fun n : ℕ => ‖(t ^ n / (Nat.factorial n : ℂ)) • o.seq n‖)
        = (fun n : ℕ =>
            ‖o.seq n‖ * ‖t‖ ^ n / (Nat.factorial n : ℝ)) := by
    funext n
    rw [norm_smul, norm_div, norm_pow, RCLike.norm_natCast]
    ring
  rw [h_norm_eq]
  exact o.summable_at_smaller_radius (norm_nonneg _) ht.le

noncomputable def AnalyticOrbit.expOrbit
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x) (t : ℂ) : H :=
  ∑' n : ℕ, (t ^ n / (Nat.factorial n : ℂ)) • o.seq n

lemma AnalyticOrbit.hasSum_expOrbit
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    (t : ℂ) (ht : ‖t‖ < o.radius) :
    HasSum (fun n : ℕ => (t ^ n / (Nat.factorial n : ℂ)) • o.seq n)
           (o.expOrbit t) :=
  (o.summable_complex_smul t ht).hasSum

@[simp] lemma AnalyticOrbit.expOrbit_zero
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x) :
    o.expOrbit 0 = x := by
  unfold AnalyticOrbit.expOrbit
  rw [tsum_eq_single 0]
  · simp [o.seq_zero]
  · intro n hn
    have h_n_pos : 0 < n := Nat.pos_of_ne_zero hn
    rw [zero_pow h_n_pos.ne', zero_div, zero_smul]

lemma AnalyticOrbit.expOrbit_add
    {T : UnboundedOperator H} {x y : H}
    (a : AnalyticOrbit T x) (b : AnalyticOrbit T y) (t : ℂ)
    (ha : ‖t‖ < a.radius) (hb : ‖t‖ < b.radius) :
    (a.add b).expOrbit t = a.expOrbit t + b.expOrbit t := by
  have h_func_eq :
      (fun n : ℕ => (t ^ n / (Nat.factorial n : ℂ)) • (a.add b).seq n)
        = (fun n : ℕ => (t ^ n / (Nat.factorial n : ℂ)) • a.seq n
              + (t ^ n / (Nat.factorial n : ℂ)) • b.seq n) := by
    funext n
    show (t ^ n / (Nat.factorial n : ℂ)) • (a.seq n + b.seq n)
        = (t ^ n / (Nat.factorial n : ℂ)) • a.seq n
            + (t ^ n / (Nat.factorial n : ℂ)) • b.seq n
    exact smul_add _ _ _
  have hsum :
      HasSum (fun n : ℕ => (t ^ n / (Nat.factorial n : ℂ)) • (a.add b).seq n)
             (a.expOrbit t + b.expOrbit t) := by
    rw [h_func_eq]
    exact (a.hasSum_expOrbit t ha).add (b.hasSum_expOrbit t hb)
  unfold AnalyticOrbit.expOrbit
  exact hsum.tsum_eq

lemma AnalyticOrbit.expOrbit_smul
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    (c : ℂ) (t : ℂ) (ht : ‖t‖ < o.radius) :
    (o.smul c).expOrbit t = c • o.expOrbit t := by
  have h_func_eq :
      (fun n : ℕ => (t ^ n / (Nat.factorial n : ℂ)) • (o.smul c).seq n)
        = (fun n : ℕ =>
            c • ((t ^ n / (Nat.factorial n : ℂ)) • o.seq n)) := by
    funext n
    show (t ^ n / (Nat.factorial n : ℂ)) • (c • o.seq n)
        = c • ((t ^ n / (Nat.factorial n : ℂ)) • o.seq n)
    exact smul_comm _ _ _
  have hsum :
      HasSum (fun n : ℕ => (t ^ n / (Nat.factorial n : ℂ)) • (o.smul c).seq n)
             (c • o.expOrbit t) := by
    rw [h_func_eq]
    exact (o.hasSum_expOrbit t ht).const_smul c
  unfold AnalyticOrbit.expOrbit
  exact hsum.tsum_eq

lemma AnalyticOrbit.norm_expOrbit_le
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    (t : ℂ) (ht : ‖t‖ < o.radius) :
    ‖o.expOrbit t‖
        ≤ ∑' n : ℕ, ‖o.seq n‖ * ‖t‖ ^ n / (Nat.factorial n : ℝ) := by
  unfold AnalyticOrbit.expOrbit
  have h_norm_eq :
      (fun n : ℕ => ‖(t ^ n / (Nat.factorial n : ℂ)) • o.seq n‖)
        = (fun n : ℕ =>
            ‖o.seq n‖ * ‖t‖ ^ n / (Nat.factorial n : ℝ)) := by
    funext n
    rw [norm_smul, norm_div, norm_pow, RCLike.norm_natCast]
    ring
  have h_summable_norm :
      Summable (fun n : ℕ => ‖(t ^ n / (Nat.factorial n : ℂ)) • o.seq n‖) := by
    rw [h_norm_eq]
    exact o.summable_at_smaller_radius (norm_nonneg _) ht.le
  calc ‖∑' n : ℕ, (t ^ n / (Nat.factorial n : ℂ)) • o.seq n‖
      ≤ ∑' n : ℕ, ‖(t ^ n / (Nat.factorial n : ℂ)) • o.seq n‖ :=
        norm_tsum_le_tsum_norm h_summable_norm
    _ = ∑' n : ℕ, ‖o.seq n‖ * ‖t‖ ^ n / (Nat.factorial n : ℝ) := by
        rw [h_norm_eq]

@[simp] lemma AnalyticOrbit.expOrbit_zero_orbit
    (T : UnboundedOperator H) (t : ℂ) :
    (AnalyticOrbit.zero T).expOrbit t = (0 : H) := by
  unfold AnalyticOrbit.expOrbit
  show (∑' _n : ℕ, (t ^ _n / (Nat.factorial _n : ℂ)) • (0 : H)) = 0
  simp

lemma AnalyticOrbit.norm_expOrbit_sub_seq_zero_le
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    (t : ℂ) (ht : ‖t‖ < o.radius) :
    ‖o.expOrbit t - x‖
        ≤ ∑' n : ℕ,
            ‖o.seq (n + 1)‖ * ‖t‖ ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
  have h_summable := o.summable_complex_smul t ht
  have h_split :
      o.expOrbit t
        = (t ^ 0 / (Nat.factorial 0 : ℂ)) • o.seq 0 +
            ∑' n : ℕ,
              (t ^ (n + 1) / (Nat.factorial (n + 1) : ℂ)) • o.seq (n + 1) := by
    unfold AnalyticOrbit.expOrbit
    exact h_summable.tsum_eq_zero_add
  have h_zero_term :
      (t ^ 0 / (Nat.factorial 0 : ℂ)) • o.seq 0 = x := by
    simp [o.seq_zero]
  have h_diff :
      o.expOrbit t - x
        = ∑' n : ℕ,
            (t ^ (n + 1) / (Nat.factorial (n + 1) : ℂ)) • o.seq (n + 1) := by
    rw [h_split, h_zero_term]
    abel
  have h_norm_eq :
      (fun n : ℕ =>
          ‖(t ^ (n + 1) / (Nat.factorial (n + 1) : ℂ)) • o.seq (n + 1)‖)
        = (fun n : ℕ =>
            ‖o.seq (n + 1)‖ * ‖t‖ ^ (n + 1)
              / (Nat.factorial (n + 1) : ℝ)) := by
    funext n
    rw [norm_smul, norm_div, norm_pow, RCLike.norm_natCast]
    ring
  have h_norm_summable_full :=
    o.summable_at_smaller_radius (norm_nonneg t) ht.le
  have h_norm_summable_shifted :
      Summable (fun n : ℕ =>
        ‖(t ^ (n + 1) / (Nat.factorial (n + 1) : ℂ)) • o.seq (n + 1)‖) := by
    rw [h_norm_eq]
    exact (summable_nat_add_iff 1).mpr h_norm_summable_full
  calc ‖o.expOrbit t - x‖
      = ‖∑' n : ℕ,
            (t ^ (n + 1) / (Nat.factorial (n + 1) : ℂ)) • o.seq (n + 1)‖ := by
        rw [h_diff]
    _ ≤ ∑' n : ℕ,
            ‖(t ^ (n + 1) / (Nat.factorial (n + 1) : ℂ)) • o.seq (n + 1)‖ :=
        norm_tsum_le_tsum_norm h_norm_summable_shifted
    _ = ∑' n : ℕ,
            ‖o.seq (n + 1)‖ * ‖t‖ ^ (n + 1)
              / (Nat.factorial (n + 1) : ℝ) := by
        rw [h_norm_eq]

lemma AnalyticOrbit.norm_expOrbit_sub_seq_zero_factor
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    (t : ℂ) (ht : ‖t‖ < o.radius) :
    ‖o.expOrbit t - x‖
        ≤ ‖t‖ *
            ∑' n : ℕ,
              ‖o.seq (n + 1)‖ * ‖t‖ ^ n
                / (Nat.factorial (n + 1) : ℝ) := by
  have h_bound := o.norm_expOrbit_sub_seq_zero_le t ht
  have h_eq :
      (fun n : ℕ =>
          ‖o.seq (n + 1)‖ * ‖t‖ ^ (n + 1)
            / (Nat.factorial (n + 1) : ℝ))
        = (fun n : ℕ =>
            ‖t‖ *
              (‖o.seq (n + 1)‖ * ‖t‖ ^ n
                / (Nat.factorial (n + 1) : ℝ))) := by
    funext n
    rw [pow_succ]
    ring
  rw [h_eq, tsum_mul_left] at h_bound
  exact h_bound

lemma AnalyticOrbit.continuousAt_expOrbit_zero
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x) :
    ContinuousAt o.expOrbit 0 := by
  rw [ContinuousAt, o.expOrbit_zero, tendsto_iff_norm_sub_tendsto_zero]
  set r : ℝ := o.radius / 2 with hr_def
  have hr_pos : 0 < r := half_pos o.radius_pos
  have hr_lt_radius : r < o.radius := half_lt_self o.radius_pos
  have h_summable_at_r := o.summable_at_smaller_radius hr_pos.le hr_lt_radius.le
  have h_shifted_at_r :
      Summable (fun n : ℕ =>
        ‖o.seq (n + 1)‖ * r ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) :=
    (summable_nat_add_iff 1).mpr h_summable_at_r
  have h_summable_K :
      Summable (fun n : ℕ =>
        ‖o.seq (n + 1)‖ * r ^ n / (Nat.factorial (n + 1) : ℝ)) := by
    have h_eq :
        (fun n : ℕ =>
            ‖o.seq (n + 1)‖ * r ^ n / (Nat.factorial (n + 1) : ℝ))
          = (fun n : ℕ =>
              (1 / r) *
                (‖o.seq (n + 1)‖ * r ^ (n + 1)
                  / (Nat.factorial (n + 1) : ℝ))) := by
      funext n
      rw [pow_succ]
      field_simp
    rw [h_eq]
    exact h_shifted_at_r.mul_left _
  set K : ℝ :=
    ∑' n : ℕ, ‖o.seq (n + 1)‖ * r ^ n / (Nat.factorial (n + 1) : ℝ) with hK_def
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun _ : ℂ => (0 : ℝ)) (h := fun t : ℂ => ‖t‖ * K)
  ·
    exact tendsto_const_nhds
  ·
    have h_norm : Filter.Tendsto (fun t : ℂ => ‖t‖) (nhds 0) (nhds 0) := by
      simpa using continuous_norm.tendsto (0 : ℂ)
    simpa using h_norm.mul_const K
  ·
    exact Filter.Eventually.of_forall (fun _ => norm_nonneg _)
  ·
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr_pos) (fun t ht => ?_)
    rw [Metric.mem_ball, dist_zero_right] at ht
    have h_t_le_r : ‖t‖ ≤ r := ht.le
    have h_t_lt_radius : ‖t‖ < o.radius := lt_trans ht hr_lt_radius
    have h_factor_bound := o.norm_expOrbit_sub_seq_zero_factor t h_t_lt_radius
    have h_inner_summable :
        Summable (fun n : ℕ =>
          ‖o.seq (n + 1)‖ * ‖t‖ ^ n / (Nat.factorial (n + 1) : ℝ)) := by
      apply Summable.of_nonneg_of_le _ _ h_summable_K
      · intro n; positivity
      · intro n
        have h_pow_le : ‖t‖ ^ n ≤ r ^ n :=
          pow_le_pow_left₀ (norm_nonneg _) h_t_le_r n
        have h_seq_norm : 0 ≤ ‖o.seq (n + 1)‖ := norm_nonneg _
        have h_fact_pos : 0 < (Nat.factorial (n + 1) : ℝ) := by
          exact_mod_cast Nat.factorial_pos (n + 1)
        apply div_le_div_of_nonneg_right _ h_fact_pos.le
        exact mul_le_mul_of_nonneg_left h_pow_le h_seq_norm
    have h_inner_le_K :
        ∑' n : ℕ, ‖o.seq (n + 1)‖ * ‖t‖ ^ n / (Nat.factorial (n + 1) : ℝ) ≤ K := by
      apply Summable.tsum_le_tsum _ h_inner_summable h_summable_K
      intro n
      have h_pow_le : ‖t‖ ^ n ≤ r ^ n :=
        pow_le_pow_left₀ (norm_nonneg _) h_t_le_r n
      have h_fact_pos : 0 < (Nat.factorial (n + 1) : ℝ) := by
        exact_mod_cast Nat.factorial_pos (n + 1)
      apply div_le_div_of_nonneg_right _ h_fact_pos.le
      exact mul_le_mul_of_nonneg_left h_pow_le (norm_nonneg _)
    exact le_trans h_factor_bound
      (mul_le_mul_of_nonneg_left h_inner_le_K (norm_nonneg _))

lemma AnalyticOrbit.continuousOn_expOrbit_closedBall
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    {r : ℝ} (hr_pos : 0 < r) (hr_lt : r < o.radius) :
    ContinuousOn o.expOrbit (Metric.closedBall (0 : ℂ) r) := by
  unfold AnalyticOrbit.expOrbit
  apply continuousOn_tsum
    (f := fun (n : ℕ) (t : ℂ) => (t ^ n / (Nat.factorial n : ℂ)) • o.seq n)
    (u := fun n : ℕ => ‖o.seq n‖ * r ^ n / (Nat.factorial n : ℝ))
  · intro n
    apply Continuous.continuousOn
    exact ((continuous_pow n).div_const _).smul continuous_const
  · exact o.summable_at_smaller_radius hr_pos.le hr_lt.le
  · intro n t ht
    rw [Metric.mem_closedBall, dist_zero_right] at ht
    rw [norm_smul, norm_div, norm_pow, RCLike.norm_natCast]
    have h_pow_le : ‖t‖ ^ n ≤ r ^ n :=
      pow_le_pow_left₀ (norm_nonneg _) ht n
    have h_fact_pos : 0 < (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.factorial_pos n
    have h_seq_nonneg : 0 ≤ ‖o.seq n‖ := norm_nonneg _
    rw [show ‖t‖ ^ n / (Nat.factorial n : ℝ) * ‖o.seq n‖
          = ‖o.seq n‖ * ‖t‖ ^ n / (Nat.factorial n : ℝ) by ring]
    apply div_le_div_of_nonneg_right _ h_fact_pos.le
    exact mul_le_mul_of_nonneg_left h_pow_le h_seq_nonneg

lemma AnalyticOrbit.continuousAt_expOrbit
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    {t₀ : ℂ} (ht₀ : ‖t₀‖ < o.radius) :
    ContinuousAt o.expOrbit t₀ := by
  obtain ⟨r, hr_t₀, hr_radius⟩ := exists_between ht₀
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg t₀) hr_t₀
  have h_continuousOn :=
    o.continuousOn_expOrbit_closedBall hr_pos hr_radius
  have h_ball_mem : Metric.closedBall (0 : ℂ) r ∈ nhds t₀ := by
    apply Filter.mem_of_superset (Metric.ball_mem_nhds t₀ (by linarith : 0 < r - ‖t₀‖))
    intro s hs
    rw [Metric.mem_ball, dist_eq_norm] at hs
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [show ‖s‖ = ‖s - t₀ + t₀‖ from by congr 1; abel]
    calc ‖s - t₀ + t₀‖ ≤ ‖s - t₀‖ + ‖t₀‖ := norm_add_le _ _
      _ ≤ (r - ‖t₀‖) + ‖t₀‖ := by linarith
      _ = r := by ring
  exact h_continuousOn.continuousAt h_ball_mem

lemma AnalyticOrbit.norm_expOrbit_sub_first_two_le
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    (t : ℂ) (ht : ‖t‖ < o.radius) :
    ‖o.expOrbit t - x - t • o.seq 1‖
        ≤ ∑' n : ℕ,
            ‖o.seq (n + 2)‖ * ‖t‖ ^ (n + 2)
              / (Nat.factorial (n + 2) : ℝ) := by
  have h_summable := o.summable_complex_smul t ht
  have h_split :
      o.expOrbit t
        = (∑ i ∈ Finset.range 2, (t ^ i / (Nat.factorial i : ℂ)) • o.seq i) +
          ∑' n : ℕ, (t ^ (n + 2) / (Nat.factorial (n + 2) : ℂ)) • o.seq (n + 2) := by
    unfold AnalyticOrbit.expOrbit
    exact (h_summable.sum_add_tsum_nat_add 2).symm
  have h_two_sum :
      (∑ i ∈ Finset.range 2, (t ^ i / (Nat.factorial i : ℂ)) • o.seq i)
        = x + t • o.seq 1 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
    simp [o.seq_zero]
  have h_diff :
      o.expOrbit t - x - t • o.seq 1
        = ∑' n : ℕ, (t ^ (n + 2) / (Nat.factorial (n + 2) : ℂ)) • o.seq (n + 2) := by
    rw [h_split, h_two_sum]
    abel
  have h_norm_eq :
      (fun n : ℕ =>
          ‖(t ^ (n + 2) / (Nat.factorial (n + 2) : ℂ)) • o.seq (n + 2)‖)
        = (fun n : ℕ =>
            ‖o.seq (n + 2)‖ * ‖t‖ ^ (n + 2)
              / (Nat.factorial (n + 2) : ℝ)) := by
    funext n
    rw [norm_smul, norm_div, norm_pow, RCLike.norm_natCast]
    ring
  have h_norm_summable_full :=
    o.summable_at_smaller_radius (norm_nonneg t) ht.le
  have h_norm_summable_shifted_2 :
      Summable (fun n : ℕ =>
        ‖(t ^ (n + 2) / (Nat.factorial (n + 2) : ℂ)) • o.seq (n + 2)‖) := by
    rw [h_norm_eq]
    exact (summable_nat_add_iff 2).mpr h_norm_summable_full
  calc ‖o.expOrbit t - x - t • o.seq 1‖
      = ‖∑' n : ℕ,
            (t ^ (n + 2) / (Nat.factorial (n + 2) : ℂ)) • o.seq (n + 2)‖ := by
        rw [h_diff]
    _ ≤ ∑' n : ℕ,
            ‖(t ^ (n + 2) / (Nat.factorial (n + 2) : ℂ)) • o.seq (n + 2)‖ :=
        norm_tsum_le_tsum_norm h_norm_summable_shifted_2
    _ = ∑' n : ℕ,
            ‖o.seq (n + 2)‖ * ‖t‖ ^ (n + 2)
              / (Nat.factorial (n + 2) : ℝ) := by
        rw [h_norm_eq]

lemma AnalyticOrbit.hasDerivAt_expOrbit_zero
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x) :
    HasDerivAt o.expOrbit (o.seq 1) 0 := by
  rw [hasDerivAt_iff_isLittleO]
  simp only [sub_zero, o.expOrbit_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  set r : ℝ := o.radius / 2 with hr_def
  have hr_pos : 0 < r := half_pos o.radius_pos
  have hr_lt_radius : r < o.radius := half_lt_self o.radius_pos
  have h_K_summable :
      Summable (fun n : ℕ =>
        ‖o.seq (n + 2)‖ * r ^ n / (Nat.factorial (n + 2) : ℝ)) := by
    have h_at_r := o.summable_at_smaller_radius hr_pos.le hr_lt_radius.le
    have h_shift_2 :
        Summable (fun n : ℕ =>
          ‖o.seq (n + 2)‖ * r ^ (n + 2) / (Nat.factorial (n + 2) : ℝ)) :=
      (summable_nat_add_iff 2).mpr h_at_r
    have h_eq :
        (fun n : ℕ =>
            ‖o.seq (n + 2)‖ * r ^ n / (Nat.factorial (n + 2) : ℝ))
          = (fun n : ℕ =>
              (1 / r ^ 2) *
                (‖o.seq (n + 2)‖ * r ^ (n + 2)
                  / (Nat.factorial (n + 2) : ℝ))) := by
      funext n
      rw [show r ^ (n + 2) = r ^ 2 * r ^ n from by ring]
      field_simp
    rw [h_eq]
    exact h_shift_2.mul_left _
  set K : ℝ :=
    ∑' n : ℕ, ‖o.seq (n + 2)‖ * r ^ n / (Nat.factorial (n + 2) : ℝ) with hK_def
  have hK_nonneg : 0 ≤ K :=
    tsum_nonneg (fun n => by positivity)
  have hK_plus_1_pos : 0 < K + 1 := by linarith
  refine Filter.eventually_of_mem
    (Metric.ball_mem_nhds 0 (lt_min hr_pos (div_pos hε hK_plus_1_pos)))
    (fun y hy => ?_)
  rw [Metric.mem_ball, dist_zero_right] at hy
  have h_y_lt_r : ‖y‖ < r := lt_of_lt_of_le hy (min_le_left _ _)
  have h_y_le_r : ‖y‖ ≤ r := h_y_lt_r.le
  have h_y_lt_radius : ‖y‖ < o.radius := lt_trans h_y_lt_r hr_lt_radius
  have h_y_lt_eps_div : ‖y‖ < ε / (K + 1) :=
    lt_of_lt_of_le hy (min_le_right _ _)
  have h_bound := o.norm_expOrbit_sub_first_two_le y h_y_lt_radius
  have h_inner_summable_at_y :
      Summable (fun n : ℕ =>
        ‖o.seq (n + 2)‖ * ‖y‖ ^ n / (Nat.factorial (n + 2) : ℝ)) := by
    apply Summable.of_nonneg_of_le _ _ h_K_summable
    · intro n; positivity
    · intro n
      have h_pow_le : ‖y‖ ^ n ≤ r ^ n :=
        pow_le_pow_left₀ (norm_nonneg _) h_y_le_r n
      have h_fact_pos : 0 < (Nat.factorial (n + 2) : ℝ) := by
        exact_mod_cast Nat.factorial_pos (n + 2)
      apply div_le_div_of_nonneg_right _ h_fact_pos.le
      apply mul_le_mul_of_nonneg_left h_pow_le (norm_nonneg _)
  have h_inner_le_K :
      ∑' n : ℕ, ‖o.seq (n + 2)‖ * ‖y‖ ^ n / (Nat.factorial (n + 2) : ℝ)
        ≤ K := by
    apply Summable.tsum_le_tsum _ h_inner_summable_at_y h_K_summable
    intro n
    have h_pow_le : ‖y‖ ^ n ≤ r ^ n :=
      pow_le_pow_left₀ (norm_nonneg _) h_y_le_r n
    have h_fact_pos : 0 < (Nat.factorial (n + 2) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (n + 2)
    apply div_le_div_of_nonneg_right _ h_fact_pos.le
    apply mul_le_mul_of_nonneg_left h_pow_le (norm_nonneg _)
  have h_factor :
      ∑' n : ℕ,
          ‖o.seq (n + 2)‖ * ‖y‖ ^ (n + 2) / (Nat.factorial (n + 2) : ℝ)
        = ‖y‖ ^ 2 *
            ∑' n : ℕ,
              ‖o.seq (n + 2)‖ * ‖y‖ ^ n / (Nat.factorial (n + 2) : ℝ) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [show ‖y‖ ^ (n + 2) = ‖y‖ ^ 2 * ‖y‖ ^ n from by ring]
    ring
  have h_norm_le_y2K :
      ‖o.expOrbit y - x - y • o.seq 1‖ ≤ ‖y‖ ^ 2 * K := by
    apply le_trans h_bound
    rw [h_factor]
    apply mul_le_mul_of_nonneg_left h_inner_le_K (sq_nonneg _)
  have h_y_K1 : ‖y‖ * (K + 1) ≤ ε := by
    have h_step :=
      mul_lt_mul_of_pos_right h_y_lt_eps_div hK_plus_1_pos
    rw [div_mul_cancel₀ _ hK_plus_1_pos.ne'] at h_step
    exact h_step.le
  have h_y2K_le : ‖y‖ ^ 2 * K ≤ ε * ‖y‖ := by
    have h_norm_nn : 0 ≤ ‖y‖ := norm_nonneg _
    calc ‖y‖ ^ 2 * K
        ≤ ‖y‖ ^ 2 * (K + 1) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          linarith
      _ = ‖y‖ * (‖y‖ * (K + 1)) := by ring
      _ ≤ ‖y‖ * ε := mul_le_mul_of_nonneg_left h_y_K1 h_norm_nn
      _ = ε * ‖y‖ := mul_comm _ _
  exact le_trans h_norm_le_y2K h_y2K_le

lemma AnalyticOrbit.continuousOn_expOrbit_ball
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x) :
    ContinuousOn o.expOrbit (Metric.ball (0 : ℂ) o.radius) := by
  intro t ht
  rw [Metric.mem_ball, dist_zero_right] at ht
  exact (o.continuousAt_expOrbit ht).continuousWithinAt

lemma AnalyticOrbit.summable_shifted_at_half_radius
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x) :
    Summable (fun n : ℕ =>
      ‖o.seq (n + 1)‖ * (o.radius / 2) ^ n / (Nat.factorial n : ℝ)) := by
  have h_radius_pos := o.radius_pos
  set S : ℝ := ∑' n : ℕ, ‖o.seq n‖ * o.radius ^ n / (Nat.factorial n : ℝ)
    with hS_def
  have hS_nonneg : 0 ≤ S := tsum_nonneg (fun _ => by positivity)
  have h_term_le_S : ∀ n : ℕ,
      ‖o.seq n‖ * o.radius ^ n / (Nat.factorial n : ℝ) ≤ S := fun n => by
    apply o.series_summable.le_tsum n
    intro _ _; positivity
  have h_half_norm : ‖(1 / 2 : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs]; norm_num
  have h_pow_one_geom :
      Summable (fun n : ℕ => (n : ℝ) ^ 1 * (1 / 2 : ℝ) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 h_half_norm
  have h_n_geom : Summable (fun n : ℕ => (n : ℝ) * (1 / 2 : ℝ) ^ n) := by
    apply h_pow_one_geom.congr
    intro n; rw [pow_one]
  have h_geom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_norm_lt_one h_half_norm
  have h_n1_geom :
      Summable (fun n : ℕ => ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n) :=
    (h_n_geom.add h_geom).congr (fun n => by ring)
  have h_bound_summable :
      Summable (fun n : ℕ =>
        (S / o.radius) * (((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n)) :=
    h_n1_geom.mul_left _
  apply Summable.of_nonneg_of_le _ _ h_bound_summable
  · intro n; positivity
  · intro n
    have h_n1 := h_term_le_S (n + 1)
    have h_factorial_pos : 0 < (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.factorial_pos n
    have h_factorial_succ_pos : 0 < (Nat.factorial (n + 1) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (n + 1)
    have h_two_pos : (0 : ℝ) < 2 := by norm_num
    have h_two_pow_pos : 0 < (2 : ℝ) ^ n := pow_pos h_two_pos n
    have h_radius_ne : o.radius ≠ 0 := h_radius_pos.ne'
    have h_two_pow_ne : (2 : ℝ) ^ n ≠ 0 := h_two_pow_pos.ne'
    have h_factorial_ne : (Nat.factorial n : ℝ) ≠ 0 := h_factorial_pos.ne'
    have h_factorial_succ_ne : (Nat.factorial (n + 1) : ℝ) ≠ 0 := h_factorial_succ_pos.ne'
    have h_factorial_eq :
        (Nat.factorial (n + 1) : ℝ) = ((n : ℝ) + 1) * (Nat.factorial n : ℝ) := by
      push_cast [Nat.factorial_succ]
      ring
    rw [div_le_iff₀ h_factorial_succ_pos] at h_n1
    calc ‖o.seq (n + 1)‖ * (o.radius / 2) ^ n / (Nat.factorial n : ℝ)
        = ‖o.seq (n + 1)‖ * o.radius ^ (n + 1)
            / (o.radius * (2 : ℝ) ^ n * (Nat.factorial n : ℝ)) := by
          rw [div_pow, pow_succ]; field_simp
      _ ≤ (S * (Nat.factorial (n + 1) : ℝ))
            / (o.radius * (2 : ℝ) ^ n * (Nat.factorial n : ℝ)) := by
          apply div_le_div_of_nonneg_right h_n1
          positivity
      _ = (S / o.radius) * (((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n) := by
          rw [h_factorial_eq, div_pow, one_pow]; field_simp

def AnalyticOrbit.shift {T : UnboundedOperator H} {x : H}
    (o : AnalyticOrbit T x) :
    AnalyticOrbit T (o.seq 1) where
  seq n := o.seq (n + 1)
  seq_zero := rfl
  seq_in_domain n := o.seq_in_domain (n + 1)
  seq_step n := by
    have h := o.seq_step (n + 1)
    convert h using 2
  radius := o.radius / 2
  radius_pos := half_pos o.radius_pos
  series_summable := o.summable_shifted_at_half_radius

@[simp] lemma AnalyticOrbit.shift_seq_zero
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x) :
    (o.shift).seq 0 = o.seq 1 := rfl

@[simp] lemma AnalyticOrbit.shift_seq
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x) (n : ℕ) :
    (o.shift).seq n = o.seq (n + 1) := rfl

@[simp] lemma AnalyticOrbit.shift_radius
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x) :
    (o.shift).radius = o.radius / 2 := rfl

lemma AnalyticOrbit.seq_one_isAnalyticVector
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x) :
    AnalyticVector T (o.seq 1) :=
  ⟨o.shift⟩

@[simp] lemma AnalyticOrbit.shift_expOrbit_zero
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x) :
    (o.shift).expOrbit 0 = o.seq 1 :=
  o.shift.expOrbit_zero

lemma AnalyticOrbit.hasDerivAt_expOrbit_zero_via_shift
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x) :
    HasDerivAt o.expOrbit ((o.shift).expOrbit 0) 0 := by
  rw [o.shift.expOrbit_zero]
  exact o.hasDerivAt_expOrbit_zero

lemma AnalyticOrbit.expOrbit_term_hasDerivAt
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    (n : ℕ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => (w ^ n / (Nat.factorial n : ℂ)) • o.seq n)
      (((n : ℂ) * z ^ (n - 1) / (Nat.factorial n : ℂ)) • o.seq n) z :=
  ((hasDerivAt_pow n z).div_const _).smul_const (o.seq n)

lemma AnalyticOrbit.expOrbit_term_deriv_norm_le
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    (n : ℕ) (z : ℂ) (r : ℝ) (_hr_nn : 0 ≤ r) (hz : ‖z‖ ≤ r) :
    ‖((n : ℂ) * z ^ (n - 1) / (Nat.factorial n : ℂ)) • o.seq n‖ ≤
      (n : ℝ) * r ^ (n - 1) / (Nat.factorial n : ℝ) * ‖o.seq n‖ := by
  rw [norm_smul, norm_div, norm_mul, norm_pow, RCLike.norm_natCast,
      RCLike.norm_natCast]
  have h_pow_le : ‖z‖ ^ (n - 1) ≤ r ^ (n - 1) :=
    pow_le_pow_left₀ (norm_nonneg _) hz (n - 1)
  have h_fact_pos : 0 < (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  have h_n_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply div_le_div_of_nonneg_right _ h_fact_pos.le
  exact mul_le_mul_of_nonneg_left h_pow_le h_n_nn

private lemma cpow_taylor_remainder_pointwise (t h : ℂ) (n : ℕ) :
    ‖(t + h) ^ n - t ^ n - (n : ℂ) * h * t ^ (n - 1)‖ ≤
      ‖h‖ ^ 2 * ((n * (n - 1) : ℕ) : ℝ) / 2 * (‖t‖ + ‖h‖) ^ (n - 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    ·
      subst hn0; simp
    ·
      have h_recur :
          (t + h) ^ (n + 1) - t ^ (n + 1) - ((n + 1 : ℕ) : ℂ) * h * t ^ ((n + 1) - 1) =
            (t + h) * ((t + h) ^ n - t ^ n - (n : ℂ) * h * t ^ (n - 1)) +
              (n : ℂ) * h ^ 2 * t ^ (n - 1) := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        push_cast
        ring
      rw [h_recur]
      have h_th_norm_le : ‖t + h‖ ≤ ‖t‖ + ‖h‖ := norm_add_le _ _
      have h_t_pow_le : ‖t‖ ^ (n - 1) ≤ (‖t‖ + ‖h‖) ^ (n - 1) :=
        pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg h]) _
      have h_t_h_nn : (0 : ℝ) ≤ ‖t‖ + ‖h‖ := by
        linarith [norm_nonneg t, norm_nonneg h]
      have h_R_nn : (0 : ℝ) ≤ ‖(t + h) ^ n - t ^ n - (n : ℂ) * h * t ^ (n - 1)‖ :=
        norm_nonneg _
      have h_norm_eq :
          ‖(t + h) * ((t + h) ^ n - t ^ n - (n : ℂ) * h * t ^ (n - 1))‖ +
            ‖(n : ℂ) * h ^ 2 * t ^ (n - 1)‖ =
          ‖t + h‖ * ‖(t + h) ^ n - t ^ n - (n : ℂ) * h * t ^ (n - 1)‖ +
            (n : ℝ) * ‖h‖ ^ 2 * ‖t‖ ^ (n - 1) := by
        rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
      have h_chain :
          ‖(t + h) * ((t + h) ^ n - t ^ n - (n : ℂ) * h * t ^ (n - 1)) +
              (n : ℂ) * h ^ 2 * t ^ (n - 1)‖ ≤
          (‖t‖ + ‖h‖) *
              (‖h‖ ^ 2 * ((n * (n - 1) : ℕ) : ℝ) / 2 * (‖t‖ + ‖h‖) ^ (n - 2)) +
            (n : ℝ) * ‖h‖ ^ 2 * (‖t‖ + ‖h‖) ^ (n - 1) := by
        calc _ ≤ ‖(t + h) * ((t + h) ^ n - t ^ n - (n : ℂ) * h * t ^ (n - 1))‖ +
                ‖(n : ℂ) * h ^ 2 * t ^ (n - 1)‖ := norm_add_le _ _
          _ = ‖t + h‖ * ‖(t + h) ^ n - t ^ n - (n : ℂ) * h * t ^ (n - 1)‖ +
              (n : ℝ) * ‖h‖ ^ 2 * ‖t‖ ^ (n - 1) := h_norm_eq
          _ ≤ (‖t‖ + ‖h‖) *
                (‖h‖ ^ 2 * ((n * (n - 1) : ℕ) : ℝ) / 2 * (‖t‖ + ‖h‖) ^ (n - 2)) +
              (n : ℝ) * ‖h‖ ^ 2 * (‖t‖ + ‖h‖) ^ (n - 1) := by
              apply add_le_add
              · exact mul_le_mul h_th_norm_le ih h_R_nn h_t_h_nn
              · exact mul_le_mul_of_nonneg_left h_t_pow_le (by positivity)
      refine h_chain.trans ?_
      have h_split_n : n = 1 ∨ 2 ≤ n := by omega
      rcases h_split_n with hn_eq | hn_gt
      ·
        subst hn_eq
        push_cast
        ring_nf
        nlinarith [norm_nonneg t, norm_nonneg h, sq_nonneg ‖h‖,
                   mul_nonneg (norm_nonneg t) (norm_nonneg h)]
      ·
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
        simp only [Nat.add_sub_cancel,
          show (k + 2 + 1 : ℕ) - 2 = k + 1 from by omega,
          show (k + 2 : ℕ) - 1 = k + 1 from by omega,
          show (k + 2 : ℕ) - 2 = k from by omega]
        push_cast
        rw [show (‖t‖ + ‖h‖) ^ (k + 1) = (‖t‖ + ‖h‖) * (‖t‖ + ‖h‖) ^ k from by
          rw [pow_succ]; ring]
        apply le_of_eq
        ring

private lemma AnalyticOrbit.taylor_remainder_coeff_summable
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    (R : ℝ) (hR_nn : 0 ≤ R) (hR_lt : R < o.radius) :
    Summable (fun n : ℕ =>
      ((n * (n - 1) : ℕ) : ℝ) / 2 * R ^ (n - 2)
        / (Nat.factorial n : ℝ) * ‖o.seq n‖) := by
  have h_radius_pos := o.radius_pos
  set r0 : ℝ := (R + o.radius) / 2 with hr0_def
  have hr0_pos : 0 < r0 := by
    rw [hr0_def]; linarith
  have hR_lt_r0 : R < r0 := by rw [hr0_def]; linarith
  have hr0_lt_radius : r0 < o.radius := by rw [hr0_def]; linarith
  have hr0_nn : 0 ≤ r0 := hr0_pos.le
  have hr0_ne : r0 ≠ 0 := hr0_pos.ne'
  have hr0_sq_pos : 0 < r0 ^ 2 := pow_pos hr0_pos 2
  have hr0_sq_ne : r0 ^ 2 ≠ 0 := hr0_sq_pos.ne'
  set q : ℝ := R / r0 with hq_def
  have hq_nn : 0 ≤ q := div_nonneg hR_nn hr0_pos.le
  have hq_lt_one : q < 1 := by
    rw [hq_def, div_lt_one hr0_pos]; exact hR_lt_r0
  have hq_norm_lt : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hq_nn]; exact hq_lt_one
  have hR_eq : R = q * r0 := by
    rw [hq_def]; field_simp
  have h_poly_geom :
      Summable (fun m : ℕ => (((m + 1) * (m + 2) : ℕ) : ℝ) * q ^ m) := by
    have h_n2_geom :
        Summable (fun m : ℕ => (m : ℝ) ^ 2 * q ^ m) :=
      summable_pow_mul_geometric_of_norm_lt_one 2 hq_norm_lt
    have h_n_geom :
        Summable (fun m : ℕ => (m : ℝ) * q ^ m) := by
      have := summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm_lt
      apply this.congr
      intro m; rw [pow_one]
    have h_geom :
        Summable (fun m : ℕ => q ^ m) :=
      summable_geometric_of_norm_lt_one hq_norm_lt
    have h_sum :=
      (h_n2_geom.add (h_n_geom.mul_left 3)).add (h_geom.mul_left 2)
    apply h_sum.congr
    intro m
    push_cast
    ring
  have h_poly_geom_tendsto : Filter.Tendsto
      (fun m : ℕ => (((m + 1) * (m + 2) : ℕ) : ℝ) * q ^ m) Filter.atTop (nhds 0) :=
    h_poly_geom.tendsto_atTop_zero
  have h_poly_geom_bdd :
      BddAbove (Set.range (fun m : ℕ =>
        (((m + 1) * (m + 2) : ℕ) : ℝ) * q ^ m)) :=
    h_poly_geom_tendsto.bddAbove_range
  obtain ⟨C₀, hC₀_bdd⟩ := h_poly_geom_bdd
  set C : ℝ := max C₀ 0 with hC_def
  have hC_nn : 0 ≤ C := le_max_right _ _
  have h_poly_geom_le_C : ∀ m : ℕ,
      (((m + 1) * (m + 2) : ℕ) : ℝ) * q ^ m ≤ C := fun m =>
    le_trans (hC₀_bdd ⟨m, rfl⟩) (le_max_left _ _)
  have h_r0_struct_summable :
      Summable (fun n : ℕ => ‖o.seq n‖ * r0 ^ n / (Nat.factorial n : ℝ)) :=
    o.summable_at_smaller_radius hr0_nn hr0_lt_radius.le
  set D : ℝ := C / (2 * r0 ^ 2) with hD_def
  have hD_nn : 0 ≤ D := by
    apply div_nonneg hC_nn
    positivity
  have h_dom_summable :
      Summable (fun n : ℕ =>
        D * (‖o.seq n‖ * r0 ^ n / (Nat.factorial n : ℝ))) :=
    h_r0_struct_summable.mul_left D
  apply Summable.of_nonneg_of_le _ _ h_dom_summable
  · intro n
    have h_fact_pos : 0 < (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.factorial_pos n
    have h_pow_nn : 0 ≤ R ^ (n - 2) := pow_nonneg hR_nn _
    have h_coef_nn : 0 ≤ ((n * (n - 1) : ℕ) : ℝ) / 2 := by
      apply div_nonneg
      · exact_mod_cast Nat.zero_le _
      · norm_num
    positivity
  ·
    intro n
    have h_fact_pos : 0 < (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.factorial_pos n
    have h_fact_ne : (Nat.factorial n : ℝ) ≠ 0 := h_fact_pos.ne'
    have h_seq_nn : (0 : ℝ) ≤ ‖o.seq n‖ := norm_nonneg _
    rcases Nat.lt_or_ge n 2 with hn_lt | hn_ge
    ·
      interval_cases n
      ·
        show ((0 * (0 - 1) : ℕ) : ℝ) / 2 * R ^ (0 - 2) / (Nat.factorial 0 : ℝ)
            * ‖o.seq 0‖
          ≤ D * (‖o.seq 0‖ * r0 ^ 0 / (Nat.factorial 0 : ℝ))
        simp
        positivity
      ·
        show ((1 * (1 - 1) : ℕ) : ℝ) / 2 * R ^ (1 - 2) / (Nat.factorial 1 : ℝ)
            * ‖o.seq 1‖
          ≤ D * (‖o.seq 1‖ * r0 ^ 1 / (Nat.factorial 1 : ℝ))
        simp
        positivity
    ·
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      simp only [Nat.add_sub_cancel]
      have h_seq_2_nn : (0 : ℝ) ≤ ‖o.seq (m + 2)‖ := norm_nonneg _
      have h_fact_2_pos : (0 : ℝ) < (Nat.factorial (m + 2) : ℝ) := by
        exact_mod_cast Nat.factorial_pos (m + 2)
      have h_fact_2_ne : (Nat.factorial (m + 2) : ℝ) ≠ 0 := h_fact_2_pos.ne'
      have h_nat_nn : (0 : ℝ) ≤ (((m + 1) * (m + 2) : ℕ) : ℝ) := by
        positivity
      have h_qm_nn : (0 : ℝ) ≤ q ^ m := pow_nonneg hq_nn m
      have h_r0_pow_nn : (0 : ℝ) ≤ r0 ^ m := pow_nonneg hr0_nn m
      have h_R_pow_nn : (0 : ℝ) ≤ R ^ m := pow_nonneg hR_nn m
      have h_nat_eq : (((m + 2) * (m + 2 - 1) : ℕ) : ℝ)
          = (((m + 1) * (m + 2) : ℕ) : ℝ) := by
        push_cast
        ring
      have h_LHS_eq :
          (((m + 2) * (m + 2 - 1) : ℕ) : ℝ) / 2 * R ^ m
              / (Nat.factorial (m + 2) : ℝ) * ‖o.seq (m + 2)‖
            = ((((m + 1) * (m + 2) : ℕ) : ℝ) * q ^ m)
                * (r0 ^ m / 2 * ‖o.seq (m + 2)‖
                    / (Nat.factorial (m + 2) : ℝ)) := by
        rw [h_nat_eq]
        rw [show R ^ m = q ^ m * r0 ^ m from by rw [hR_eq]; rw [mul_pow]]
        field_simp
      have h_RHS_eq :
          D * (‖o.seq (m + 2)‖ * r0 ^ (m + 2) / (Nat.factorial (m + 2) : ℝ))
            = C * (r0 ^ m / 2 * ‖o.seq (m + 2)‖
                / (Nat.factorial (m + 2) : ℝ)) := by
        rw [hD_def]
        rw [show r0 ^ (m + 2) = r0 ^ m * r0 ^ 2 from by ring]
        field_simp
      rw [h_LHS_eq, h_RHS_eq]
      apply mul_le_mul_of_nonneg_right (h_poly_geom_le_C m)
      positivity

private lemma AnalyticOrbit.shifted_first_deriv_summable
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    (R : ℝ) (hR_nn : 0 ≤ R) (hR_lt : R < o.radius) :
    Summable (fun n : ℕ =>
      (n : ℝ) * R ^ (n - 1)
        / (Nat.factorial n : ℝ) * ‖o.seq n‖) := by
  have h_radius_pos := o.radius_pos
  set r0 : ℝ := (R + o.radius) / 2 with hr0_def
  have hr0_pos : 0 < r0 := by rw [hr0_def]; linarith
  have hR_lt_r0 : R < r0 := by rw [hr0_def]; linarith
  have hr0_lt_radius : r0 < o.radius := by rw [hr0_def]; linarith
  have hr0_nn : 0 ≤ r0 := hr0_pos.le
  have hr0_ne : r0 ≠ 0 := hr0_pos.ne'
  set q : ℝ := R / r0 with hq_def
  have hq_nn : 0 ≤ q := div_nonneg hR_nn hr0_pos.le
  have hq_lt_one : q < 1 := by
    rw [hq_def, div_lt_one hr0_pos]; exact hR_lt_r0
  have hq_norm_lt : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hq_nn]; exact hq_lt_one
  have hR_eq : R = q * r0 := by rw [hq_def]; field_simp
  have h_poly_geom :
      Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * q ^ m) := by
    have h_n_geom :
        Summable (fun m : ℕ => (m : ℝ) * q ^ m) := by
      have := summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm_lt
      apply this.congr
      intro m; rw [pow_one]
    have h_geom :
        Summable (fun m : ℕ => q ^ m) :=
      summable_geometric_of_norm_lt_one hq_norm_lt
    have h_sum := h_n_geom.add h_geom
    apply h_sum.congr
    intro m; push_cast; ring
  have h_poly_geom_tendsto : Filter.Tendsto
      (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * q ^ m) Filter.atTop (nhds 0) :=
    h_poly_geom.tendsto_atTop_zero
  have h_poly_geom_bdd :
      BddAbove (Set.range (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * q ^ m)) :=
    h_poly_geom_tendsto.bddAbove_range
  obtain ⟨C₀, hC₀_bdd⟩ := h_poly_geom_bdd
  set C : ℝ := max C₀ 0 with hC_def
  have hC_nn : 0 ≤ C := le_max_right _ _
  have h_poly_geom_le_C : ∀ m : ℕ,
      ((m + 1 : ℕ) : ℝ) * q ^ m ≤ C := fun m =>
    le_trans (hC₀_bdd ⟨m, rfl⟩) (le_max_left _ _)
  have h_r0_struct_summable :
      Summable (fun n : ℕ => ‖o.seq n‖ * r0 ^ n / (Nat.factorial n : ℝ)) :=
    o.summable_at_smaller_radius hr0_nn hr0_lt_radius.le
  set D : ℝ := C / r0 with hD_def
  have hD_nn : 0 ≤ D := div_nonneg hC_nn hr0_pos.le
  have h_dom_summable :
      Summable (fun n : ℕ =>
        D * (‖o.seq n‖ * r0 ^ n / (Nat.factorial n : ℝ))) :=
    h_r0_struct_summable.mul_left D
  apply Summable.of_nonneg_of_le _ _ h_dom_summable
  · intro n
    have h_fact_pos : 0 < (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.factorial_pos n
    have h_pow_nn : 0 ≤ R ^ (n - 1) := pow_nonneg hR_nn _
    positivity
  · intro n
    have h_fact_pos : 0 < (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.factorial_pos n
    have h_fact_ne : (Nat.factorial n : ℝ) ≠ 0 := h_fact_pos.ne'
    have h_seq_nn : (0 : ℝ) ≤ ‖o.seq n‖ := norm_nonneg _
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    ·
      subst hn0
      simp
      positivity
    ·
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have h_fact_1_pos : (0 : ℝ) < (Nat.factorial (m + 1) : ℝ) := by
        exact_mod_cast Nat.factorial_pos (m + 1)
      have h_fact_1_ne : (Nat.factorial (m + 1) : ℝ) ≠ 0 := h_fact_1_pos.ne'
      have h_qm_nn : (0 : ℝ) ≤ q ^ m := pow_nonneg hq_nn m
      have h_r0_pow_nn : (0 : ℝ) ≤ r0 ^ m := pow_nonneg hr0_nn m
      have h_R_pow_nn : (0 : ℝ) ≤ R ^ m := pow_nonneg hR_nn m
      have h_LHS_eq :
          ((m + 1 : ℕ) : ℝ) * R ^ m / (Nat.factorial (m + 1) : ℝ)
              * ‖o.seq (m + 1)‖
            = (((m + 1 : ℕ) : ℝ) * q ^ m)
                * (r0 ^ m * ‖o.seq (m + 1)‖
                    / (Nat.factorial (m + 1) : ℝ)) := by
        rw [show R ^ m = q ^ m * r0 ^ m from by rw [hR_eq]; rw [mul_pow]]
        field_simp
      have h_RHS_eq :
          D * (‖o.seq (m + 1)‖ * r0 ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))
            = C * (r0 ^ m * ‖o.seq (m + 1)‖
                / (Nat.factorial (m + 1) : ℝ)) := by
        rw [hD_def]
        rw [show r0 ^ (m + 1) = r0 ^ m * r0 from by ring]
        field_simp
      rw [h_LHS_eq, h_RHS_eq]
      apply mul_le_mul_of_nonneg_right (h_poly_geom_le_C m)
      positivity

lemma AnalyticOrbit.norm_expOrbit_taylor_bound_at_t
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    (t h : ℂ) (ht : ‖t‖ < o.radius / 2) (hh : ‖h‖ < o.radius / 4) :
    ∃ (C : ℝ), 0 ≤ C ∧
      ‖o.expOrbit (t + h) - o.expOrbit t - h • (o.shift).expOrbit t‖ ≤
        C * ‖h‖ ^ 2 := by
  set R : ℝ := ‖t‖ + ‖h‖ with hR_def
  have h_radius_pos := o.radius_pos
  have h_radius_half_pos : 0 < o.radius / 2 := half_pos o.radius_pos
  have h_t_nn : (0 : ℝ) ≤ ‖t‖ := norm_nonneg _
  have h_h_nn : (0 : ℝ) ≤ ‖h‖ := norm_nonneg _
  have hR_nn : 0 ≤ R := by rw [hR_def]; linarith
  have hR_lt : R < o.radius := by
    rw [hR_def]; linarith
  have h_t_lt_radius : ‖t‖ < o.radius := lt_of_lt_of_le ht (by linarith)
  have h_th_lt_radius : ‖t + h‖ < o.radius :=
    lt_of_le_of_lt (norm_add_le t h) hR_lt
  have h_t_lt_shift_radius : ‖t‖ < (o.shift).radius := by
    rw [AnalyticOrbit.shift_radius]; exact ht
  have h_coef_summable :=
    o.taylor_remainder_coeff_summable R hR_nn hR_lt
  set C : ℝ := ∑' n : ℕ,
      (((n * (n - 1) : ℕ) : ℝ) / 2 * R ^ (n - 2)
        / (Nat.factorial n : ℝ) * ‖o.seq n‖) with hC_def
  have hC_nn : 0 ≤ C := by
    rw [hC_def]
    apply tsum_nonneg
    intro n
    have h_fact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.factorial_pos n
    have h_pow_nn : (0 : ℝ) ≤ R ^ (n - 2) := pow_nonneg hR_nn _
    have h_coef_nn : (0 : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) / 2 := by
      apply div_nonneg
      · exact_mod_cast Nat.zero_le _
      · norm_num
    have h_seq_nn : (0 : ℝ) ≤ ‖o.seq n‖ := norm_nonneg _
    positivity
  refine ⟨C, hC_nn, ?_⟩
  have h_sum_b :
      HasSum (fun n : ℕ => ((t + h) ^ n / (Nat.factorial n : ℂ)) • o.seq n)
             (o.expOrbit (t + h)) :=
    o.hasSum_expOrbit (t + h) h_th_lt_radius
  have h_sum_a :
      HasSum (fun n : ℕ => (t ^ n / (Nat.factorial n : ℂ)) • o.seq n)
             (o.expOrbit t) :=
    o.hasSum_expOrbit t h_t_lt_radius
  have h_sum_shift_evol :
      HasSum (fun n : ℕ => (t ^ n / (Nat.factorial n : ℂ)) • (o.shift).seq n)
             ((o.shift).expOrbit t) :=
    (o.shift).hasSum_expOrbit t h_t_lt_shift_radius
  have h_sum_h_shift :
      HasSum (fun n : ℕ =>
          h • ((t ^ n / (Nat.factorial n : ℂ)) • (o.shift).seq n))
             (h • (o.shift).expOrbit t) :=
    h_sum_shift_evol.const_smul h
  have h_func_eq_g :
      (fun n : ℕ => h • ((t ^ n / (Nat.factorial n : ℂ)) • (o.shift).seq n))
        = (fun n : ℕ =>
            ((h * t ^ n) / (Nat.factorial n : ℂ)) • o.seq (n + 1)) := by
    funext n
    rw [AnalyticOrbit.shift_seq, smul_smul]
    congr 1; ring
  have h_sum_g :
      HasSum (fun n : ℕ =>
          ((h * t ^ n) / (Nat.factorial n : ℂ)) • o.seq (n + 1))
             (h • (o.shift).expOrbit t) := by
    rw [← h_func_eq_g]; exact h_sum_h_shift
  set f : ℕ → H := fun n =>
    (((n : ℂ) * h * t ^ (n - 1)) / (Nat.factorial n : ℂ)) • o.seq n
    with hf_def
  have hf_zero : f 0 = 0 := by
    show (((0 : ℕ) : ℂ) * h * t ^ ((0 : ℕ) - 1) /
            (Nat.factorial 0 : ℂ)) • o.seq 0 = 0
    simp
  have hf_succ : ∀ n : ℕ, f (n + 1)
        = ((h * t ^ n) / (Nat.factorial n : ℂ)) • o.seq (n + 1) := by
    intro n
    show (((n + 1 : ℕ) : ℂ) * h * t ^ ((n + 1 : ℕ) - 1)
            / (Nat.factorial (n + 1) : ℂ)) • o.seq (n + 1)
        = ((h * t ^ n) / (Nat.factorial n : ℂ)) • o.seq (n + 1)
    congr 1
    have h_fact_succ : (Nat.factorial (n + 1) : ℂ) =
        ((n + 1 : ℕ) : ℂ) * (Nat.factorial n : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h_n_succ_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero n
    have h_fact_ne : (Nat.factorial n : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos n).ne'
    rw [Nat.add_sub_cancel, h_fact_succ]
    field_simp
  have h_func_eq_f_succ :
      (fun n : ℕ => ((h * t ^ n) / (Nat.factorial n : ℂ)) • o.seq (n + 1))
        = (fun n : ℕ => f (n + 1)) := by
    funext n; rw [hf_succ n]
  have h_sum_f_succ : HasSum (fun n : ℕ => f (n + 1))
      (h • (o.shift).expOrbit t) := by
    rw [← h_func_eq_f_succ]; exact h_sum_g
  have h_sum_f : HasSum f (h • (o.shift).expOrbit t) := by
    have := h_sum_f_succ.zero_add
    rwa [hf_zero, zero_add] at this
  have h_sum_diff :
      HasSum (fun n : ℕ =>
          ((t + h) ^ n / (Nat.factorial n : ℂ)) • o.seq n
          - (t ^ n / (Nat.factorial n : ℂ)) • o.seq n
          - f n)
        (o.expOrbit (t + h) - o.expOrbit t - h • (o.shift).expOrbit t) :=
    (h_sum_b.sub h_sum_a).sub h_sum_f
  have h_summand_eq : ∀ n : ℕ,
      ((t + h) ^ n / (Nat.factorial n : ℂ)) • o.seq n
        - (t ^ n / (Nat.factorial n : ℂ)) • o.seq n - f n
      = (((t + h) ^ n - t ^ n - (n : ℂ) * h * t ^ (n - 1))
            / (Nat.factorial n : ℂ)) • o.seq n := by
    intro n
    have h_fact_ne : (Nat.factorial n : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos n).ne'
    show ((t + h) ^ n / (Nat.factorial n : ℂ)) • o.seq n
          - (t ^ n / (Nat.factorial n : ℂ)) • o.seq n
          - (((n : ℂ) * h * t ^ (n - 1)) / (Nat.factorial n : ℂ)) • o.seq n
        = (((t + h) ^ n - t ^ n - (n : ℂ) * h * t ^ (n - 1))
              / (Nat.factorial n : ℂ)) • o.seq n
    rw [← sub_smul, ← sub_smul]
    congr 1
    field_simp
  have h_func_eq_diff :
      (fun n : ℕ =>
          ((t + h) ^ n / (Nat.factorial n : ℂ)) • o.seq n
          - (t ^ n / (Nat.factorial n : ℂ)) • o.seq n
          - f n)
        = (fun n : ℕ =>
          (((t + h) ^ n - t ^ n - (n : ℂ) * h * t ^ (n - 1))
              / (Nat.factorial n : ℂ)) • o.seq n) := by
    funext n; rw [h_summand_eq n]
  have h_sum_diff' :
      HasSum (fun n : ℕ =>
          (((t + h) ^ n - t ^ n - (n : ℂ) * h * t ^ (n - 1))
              / (Nat.factorial n : ℂ)) • o.seq n)
        (o.expOrbit (t + h) - o.expOrbit t - h • (o.shift).expOrbit t) := by
    rw [← h_func_eq_diff]; exact h_sum_diff
  have h_per_term_bound : ∀ n : ℕ,
      ‖(((t + h) ^ n - t ^ n - (n : ℂ) * h * t ^ (n - 1))
            / (Nat.factorial n : ℂ)) • o.seq n‖
        ≤ ‖h‖ ^ 2 *
            (((n * (n - 1) : ℕ) : ℝ) / 2 * R ^ (n - 2)
              / (Nat.factorial n : ℝ) * ‖o.seq n‖) := by
    intro n
    have h_fact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.factorial_pos n
    have h_fact_ne : (Nat.factorial n : ℝ) ≠ 0 := h_fact_pos.ne'
    have h_seq_nn : (0 : ℝ) ≤ ‖o.seq n‖ := norm_nonneg _
    have h_helper1 := cpow_taylor_remainder_pointwise t h n
    have h_lhs_eq :
        ‖(((t + h) ^ n - t ^ n - (n : ℂ) * h * t ^ (n - 1))
              / (Nat.factorial n : ℂ)) • o.seq n‖
          = ‖(t + h) ^ n - t ^ n - (n : ℂ) * h * t ^ (n - 1)‖
              / (Nat.factorial n : ℝ) * ‖o.seq n‖ := by
      rw [norm_smul, norm_div, RCLike.norm_natCast]
    rw [h_lhs_eq]
    have h_R_eq : ‖t‖ + ‖h‖ = R := rfl
    rw [h_R_eq] at h_helper1
    have h_h_pow_nn : (0 : ℝ) ≤ ‖h‖ ^ 2 := by positivity
    have h_coef_nn : (0 : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.zero_le _
    have h_R_pow_nn : (0 : ℝ) ≤ R ^ (n - 2) := pow_nonneg hR_nn _
    have h_step1 :
        ‖(t + h) ^ n - t ^ n - (n : ℂ) * h * t ^ (n - 1)‖
            / (Nat.factorial n : ℝ)
          ≤ ‖h‖ ^ 2 * ((n * (n - 1) : ℕ) : ℝ) / 2 * R ^ (n - 2)
              / (Nat.factorial n : ℝ) := by
      exact div_le_div_of_nonneg_right h_helper1 h_fact_pos.le
    calc ‖(t + h) ^ n - t ^ n - (n : ℂ) * h * t ^ (n - 1)‖
              / (Nat.factorial n : ℝ) * ‖o.seq n‖
        ≤ (‖h‖ ^ 2 * ((n * (n - 1) : ℕ) : ℝ) / 2 * R ^ (n - 2)
              / (Nat.factorial n : ℝ)) * ‖o.seq n‖ :=
            mul_le_mul_of_nonneg_right h_step1 h_seq_nn
      _ = ‖h‖ ^ 2 *
            (((n * (n - 1) : ℕ) : ℝ) / 2 * R ^ (n - 2)
              / (Nat.factorial n : ℝ) * ‖o.seq n‖) := by ring
  have h_dom_summable : Summable
      (fun n : ℕ => ‖h‖ ^ 2 *
          (((n * (n - 1) : ℕ) : ℝ) / 2 * R ^ (n - 2)
              / (Nat.factorial n : ℝ) * ‖o.seq n‖)) :=
    h_coef_summable.mul_left _
  have h_norm_summable : Summable
      (fun n : ℕ => ‖(((t + h) ^ n - t ^ n - (n : ℂ) * h * t ^ (n - 1))
            / (Nat.factorial n : ℂ)) • o.seq n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) h_per_term_bound
      h_dom_summable
  have h_value_eq :
      (o.expOrbit (t + h) - o.expOrbit t - h • (o.shift).expOrbit t)
        = ∑' n : ℕ, (((t + h) ^ n - t ^ n - (n : ℂ) * h * t ^ (n - 1))
            / (Nat.factorial n : ℂ)) • o.seq n :=
    h_sum_diff'.tsum_eq.symm
  rw [h_value_eq]
  calc ‖∑' n : ℕ,
            (((t + h) ^ n - t ^ n - (n : ℂ) * h * t ^ (n - 1))
              / (Nat.factorial n : ℂ)) • o.seq n‖
      ≤ ∑' n : ℕ, ‖(((t + h) ^ n - t ^ n - (n : ℂ) * h * t ^ (n - 1))
              / (Nat.factorial n : ℂ)) • o.seq n‖ :=
          norm_tsum_le_tsum_norm h_norm_summable
    _ ≤ ∑' n : ℕ, ‖h‖ ^ 2 *
            (((n * (n - 1) : ℕ) : ℝ) / 2 * R ^ (n - 2)
              / (Nat.factorial n : ℝ) * ‖o.seq n‖) :=
          Summable.tsum_le_tsum h_per_term_bound h_norm_summable h_dom_summable
    _ = ‖h‖ ^ 2 * C := by
          rw [hC_def, tsum_mul_left]
    _ = C * ‖h‖ ^ 2 := by ring

lemma AnalyticOrbit.hasDerivAt_expOrbit_general
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    (t : ℂ) (ht : ‖t‖ < o.radius / 2) :
    HasDerivAt o.expOrbit ((o.shift).expOrbit t) t := by
  set r0 : ℝ := (‖t‖ + o.radius / 2) / 2 with hr0_def
  have h_radius_half_pos : 0 < o.radius / 2 := half_pos o.radius_pos
  have hr0_pos : 0 < r0 := by
    rw [hr0_def]; have : 0 ≤ ‖t‖ := norm_nonneg _; linarith
  have h_t_lt_r0 : ‖t‖ < r0 := by rw [hr0_def]; linarith
  have h_r0_lt_half : r0 < o.radius / 2 := by
    rw [hr0_def]; have : 0 ≤ ‖t‖ := norm_nonneg _; linarith
  have h_main : HasDerivAt
      (fun z : ℂ => ∑' n : ℕ, (z ^ n / (Nat.factorial n : ℂ)) • o.seq n)
      (∑' n : ℕ,
        ((n : ℂ) * t ^ (n - 1) / (Nat.factorial n : ℂ)) • o.seq n) t := by
    have hu_sum : Summable (fun n : ℕ =>
        (n : ℝ) * r0 ^ (n - 1) / (Nat.factorial n : ℝ) * ‖o.seq n‖) := by
      have h_shift_summable :
          Summable (fun m : ℕ =>
            ‖o.seq (m + 1)‖ * r0 ^ m / (Nat.factorial m : ℝ)) :=
        (o.shift).summable_at_smaller_radius hr0_pos.le h_r0_lt_half.le
      have h_shifted_eq :
          (fun m : ℕ =>
            (((m + 1 : ℕ) : ℝ) * r0 ^ ((m + 1) - 1)
              / (Nat.factorial (m + 1) : ℝ) * ‖o.seq (m + 1)‖)) =
          (fun m : ℕ =>
            ‖o.seq (m + 1)‖ * r0 ^ m / (Nat.factorial m : ℝ)) := by
        funext m
        have h_fact_succ : (Nat.factorial (m + 1) : ℝ) =
            ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have h_succ_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by
          exact_mod_cast Nat.succ_ne_zero m
        simp only [Nat.add_sub_cancel]
        rw [h_fact_succ]
        field_simp
      have h_shifted_u_summable :
          Summable (fun m : ℕ =>
            (((m + 1 : ℕ) : ℝ) * r0 ^ ((m + 1) - 1)
              / (Nat.factorial (m + 1) : ℝ) * ‖o.seq (m + 1)‖)) := by
        rw [h_shifted_eq]; exact h_shift_summable
      exact (summable_nat_add_iff 1).mp h_shifted_u_summable
    have h0_sum : Summable (fun n : ℕ => ((0 : ℂ) ^ n / (Nat.factorial n : ℂ)) • o.seq n) := by
      apply summable_of_ne_finset_zero (s := Finset.range 1)
      intro n hn
      simp only [Finset.mem_range, not_lt] at hn
      have h_n_ne : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
      show ((0:ℂ) ^ n / (Nat.factorial n : ℂ)) • o.seq n = (0 : H)
      rw [zero_pow h_n_ne]
      simp
    exact hasDerivAt_tsum_of_isPreconnected
      (g := fun n z => (z ^ n / (Nat.factorial n : ℂ)) • o.seq n)
      (g' := fun n z => ((n : ℂ) * z ^ (n - 1) / (Nat.factorial n : ℂ)) • o.seq n)
      (t := Metric.ball (0 : ℂ) r0) (y₀ := (0 : ℂ))
      (u := fun n : ℕ =>
        (n : ℝ) * r0 ^ (n - 1) / (Nat.factorial n : ℝ) * ‖o.seq n‖)
      hu_sum Metric.isOpen_ball (convex_ball (0 : ℂ) r0).isPreconnected
      (fun n y _ => o.expOrbit_term_hasDerivAt n y)
      (fun n y hy => o.expOrbit_term_deriv_norm_le n y r0 hr0_pos.le
        (by rw [Metric.mem_ball, dist_zero_right] at hy; exact hy.le))
      (Metric.mem_ball_self hr0_pos) h0_sum
      (by rw [Metric.mem_ball, dist_zero_right]; exact h_t_lt_r0)
  have h_shift_eq :
      ∑' n : ℕ, ((n : ℂ) * t ^ (n - 1) / (Nat.factorial n : ℂ)) • o.seq n =
        (o.shift).expOrbit t := by
    have h_t_le : ‖t‖ ≤ r0 := h_t_lt_r0.le
    have h_u_summable :
        Summable (fun n : ℕ =>
          (n : ℝ) * r0 ^ (n - 1) / (Nat.factorial n : ℝ) * ‖o.seq n‖) := by
      have h_shift_summable :
          Summable (fun m : ℕ =>
            ‖o.seq (m + 1)‖ * r0 ^ m / (Nat.factorial m : ℝ)) :=
        (o.shift).summable_at_smaller_radius hr0_pos.le h_r0_lt_half.le
      have h_shifted_eq :
          (fun m : ℕ =>
            (((m + 1 : ℕ) : ℝ) * r0 ^ ((m + 1) - 1)
              / (Nat.factorial (m + 1) : ℝ) * ‖o.seq (m + 1)‖)) =
          (fun m : ℕ =>
            ‖o.seq (m + 1)‖ * r0 ^ m / (Nat.factorial m : ℝ)) := by
        funext m
        have h_fact_succ : (Nat.factorial (m + 1) : ℝ) =
            ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have h_succ_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by
          exact_mod_cast Nat.succ_ne_zero m
        simp only [Nat.add_sub_cancel]
        rw [h_fact_succ]
        field_simp
      have h_shifted_u_summable :
          Summable (fun m : ℕ =>
            (((m + 1 : ℕ) : ℝ) * r0 ^ ((m + 1) - 1)
              / (Nat.factorial (m + 1) : ℝ) * ‖o.seq (m + 1)‖)) := by
        rw [h_shifted_eq]; exact h_shift_summable
      exact (summable_nat_add_iff 1).mp h_shifted_u_summable
    have h_lhs_summable :
        Summable (fun n : ℕ =>
          ((n : ℂ) * t ^ (n - 1) / (Nat.factorial n : ℂ)) • o.seq n) := by
      apply Summable.of_norm_bounded h_u_summable
      intro n
      exact o.expOrbit_term_deriv_norm_le n t r0 hr0_pos.le h_t_le
    rw [h_lhs_summable.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_div, zero_smul, zero_add]
    apply tsum_congr
    intro m
    have h_fact_succ_c : (Nat.factorial (m + 1) : ℂ) =
        ((m + 1 : ℕ) : ℂ) * (Nat.factorial m : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h_succ_ne_c : ((m + 1 : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero m
    have h_fact_ne_c : (Nat.factorial m : ℂ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero m
    simp only [Nat.add_sub_cancel]
    rw [h_fact_succ_c]
    congr 1
    field_simp
  rw [← h_shift_eq]
  exact h_main

lemma AnalyticOrbit.hasDerivAt_shift_expOrbit_general
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    (t : ℂ) (ht : ‖t‖ < o.radius / 4) :
    HasDerivAt (o.shift).expOrbit (((o.shift).shift).expOrbit t) t := by
  apply (o.shift).hasDerivAt_expOrbit_general
  show ‖t‖ < (o.shift).radius / 2
  have h_shift_radius : (o.shift).radius = o.radius / 2 := rfl
  rw [h_shift_radius]
  linarith

def AnalyticOrbit.kthExpOrbit
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x) :
    ℕ → ℂ → H
  | 0     => o.expOrbit
  | k + 1 => (o.shift).kthExpOrbit k

@[simp] lemma AnalyticOrbit.kthExpOrbit_zero
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x) :
    o.kthExpOrbit 0 = o.expOrbit := rfl

lemma AnalyticOrbit.kthExpOrbit_succ
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x) (k : ℕ) :
    o.kthExpOrbit (k + 1) = (o.shift).kthExpOrbit k := rfl

lemma AnalyticOrbit.kthExpOrbit_one
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x) :
    o.kthExpOrbit 1 = (o.shift).expOrbit := rfl

lemma AnalyticOrbit.kthExpOrbit_two
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x) :
    o.kthExpOrbit 2 = ((o.shift).shift).expOrbit := rfl

lemma AnalyticOrbit.hasDerivAt_kthExpOrbit
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    (k : ℕ) (t : ℂ) (ht : ‖t‖ < o.radius / 2 ^ (k + 1)) :
    HasDerivAt (o.kthExpOrbit k) (o.kthExpOrbit (k + 1) t) t := by
  induction k generalizing x o with
  | zero =>
    change HasDerivAt o.expOrbit ((o.shift).expOrbit t) t
    apply o.hasDerivAt_expOrbit_general
    have h_pow_one : (2 : ℝ) ^ (0 + 1) = 2 := by norm_num
    rw [h_pow_one] at ht
    exact ht
  | succ k ih =>
    change HasDerivAt ((o.shift).kthExpOrbit k) ((o.shift).kthExpOrbit (k + 1) t) t
    apply ih (o := o.shift)
    rw [AnalyticOrbit.shift_radius]
    have h_eq : o.radius / 2 / 2 ^ (k + 1) = o.radius / 2 ^ (k + 1 + 1) := by
      rw [pow_succ]
      ring
    rw [h_eq]
    exact ht

lemma AnalyticOrbit.exists_kth_shift
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x) (k : ℕ) :
    ∃ (y : H) (ok : AnalyticOrbit T y),
      o.kthExpOrbit k = ok.expOrbit ∧ ok.radius = o.radius / 2 ^ k := by
  induction k generalizing x o with
  | zero =>
    refine ⟨x, o, rfl, ?_⟩
    simp
  | succ k ih =>
    obtain ⟨y, ok, h_eq, h_rad⟩ := ih (o := o.shift)
    refine ⟨y, ok, ?_, ?_⟩
    ·
      change (o.shift).kthExpOrbit k = ok.expOrbit
      exact h_eq
    ·
      rw [h_rad, AnalyticOrbit.shift_radius, pow_succ]
      ring

lemma AnalyticOrbit.norm_kthExpOrbit_le
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    (k : ℕ) (t : ℂ) (ht : ‖t‖ < o.radius / 2 ^ k) :
    ∃ (y : H) (ok : AnalyticOrbit T y),
      ok.radius = o.radius / 2 ^ k ∧
      ‖o.kthExpOrbit k t‖
        ≤ ∑' n : ℕ, ‖ok.seq n‖ * ‖t‖ ^ n / (Nat.factorial n : ℝ) := by
  obtain ⟨y, ok, h_eq, h_rad⟩ := o.exists_kth_shift k
  refine ⟨y, ok, h_rad, ?_⟩
  have h_fun_eq : o.kthExpOrbit k t = ok.expOrbit t := by rw [h_eq]
  rw [h_fun_eq]
  apply ok.norm_expOrbit_le
  rw [h_rad]
  exact ht

@[simp] lemma AnalyticOrbit.kthExpOrbit_eval_zero
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x) (k : ℕ) :
    o.kthExpOrbit k 0 = o.seq k := by
  induction k generalizing x o with
  | zero =>
    change o.expOrbit 0 = o.seq 0
    rw [o.expOrbit_zero, o.seq_zero]
  | succ k ih =>
    change (o.shift).kthExpOrbit k 0 = o.seq (k + 1)
    rw [ih (o := o.shift), AnalyticOrbit.shift_seq]

lemma AnalyticOrbit.exists_kth_shift_strong
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x) (k : ℕ) :
    ∃ (y : H) (ok : AnalyticOrbit T y),
      o.kthExpOrbit k = ok.expOrbit ∧
      ok.radius = o.radius / 2 ^ k ∧
      ∀ n, ok.seq n = o.seq (n + k) := by
  induction k generalizing x o with
  | zero =>
    refine ⟨x, o, rfl, ?_, ?_⟩
    · simp
    · intro n; rw [Nat.add_zero]
  | succ k ih =>
    obtain ⟨y, ok, h_eq, h_rad, h_seq⟩ := ih (o := o.shift)
    refine ⟨y, ok, ?_, ?_, ?_⟩
    · change (o.shift).kthExpOrbit k = ok.expOrbit
      exact h_eq
    · rw [h_rad, AnalyticOrbit.shift_radius, pow_succ]
      ring
    · intro n
      rw [h_seq n, AnalyticOrbit.shift_seq]
      rfl

lemma AnalyticOrbit.norm_partialSum_le
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    (t : ℂ) (N : ℕ) :
    ‖∑ n ∈ Finset.range N,
        (t ^ n / (Nat.factorial n : ℂ)) • o.seq n‖
      ≤ ∑ n ∈ Finset.range N,
        ‖o.seq n‖ * ‖t‖ ^ n / (Nat.factorial n : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro n _
  rw [norm_smul, norm_div, norm_pow, RCLike.norm_natCast]
  ring_nf
  rfl

lemma AnalyticOrbit.norm_partialSum_le_tsum
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    (t : ℂ) (ht : ‖t‖ < o.radius) (N : ℕ) :
    ‖∑ n ∈ Finset.range N,
        (t ^ n / (Nat.factorial n : ℂ)) • o.seq n‖
      ≤ ∑' n : ℕ, ‖o.seq n‖ * ‖t‖ ^ n / (Nat.factorial n : ℝ) := by
  refine (o.norm_partialSum_le t N).trans ?_
  have h_summable :
      Summable (fun n : ℕ => ‖o.seq n‖ * ‖t‖ ^ n / (Nat.factorial n : ℝ)) :=
    o.summable_at_smaller_radius (norm_nonneg _) ht.le
  have h_nonneg : ∀ n : ℕ,
      0 ≤ ‖o.seq n‖ * ‖t‖ ^ n / (Nat.factorial n : ℝ) := by
    intro n
    have h_norm_nn : 0 ≤ ‖o.seq n‖ := norm_nonneg _
    have h_pow_nn : 0 ≤ ‖t‖ ^ n := pow_nonneg (norm_nonneg _) n
    have h_fact_pos : 0 < (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.factorial_pos n
    positivity
  exact h_summable.sum_le_tsum _ (fun n _ => h_nonneg n)

lemma AnalyticOrbit.tendsto_partialSum_expOrbit
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    (t : ℂ) (ht : ‖t‖ < o.radius) :
    Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range N,
        (t ^ n / (Nat.factorial n : ℂ)) • o.seq n)
      Filter.atTop
      (nhds (o.expOrbit t)) :=
  (o.hasSum_expOrbit t ht).tendsto_sum_nat

lemma AnalyticOrbit.partialSum_cauchySeq
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    (t : ℂ) (ht : ‖t‖ < o.radius) :
    CauchySeq (fun N : ℕ => ∑ n ∈ Finset.range N,
        (t ^ n / (Nat.factorial n : ℂ)) • o.seq n) :=
  (o.tendsto_partialSum_expOrbit t ht).cauchySeq

lemma AnalyticOrbit.norm_expOrbit_le_at_larger_t
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    {t₁ t₂ : ℂ} (h_le : ‖t₁‖ ≤ ‖t₂‖) (h_lt : ‖t₂‖ < o.radius) :
    ‖o.expOrbit t₁‖
        ≤ ∑' n : ℕ, ‖o.seq n‖ * ‖t₂‖ ^ n / (Nat.factorial n : ℝ) := by
  have h_t1_lt : ‖t₁‖ < o.radius := lt_of_le_of_lt h_le h_lt
  have h_small := o.norm_expOrbit_le t₁ h_t1_lt
  have h_summable_t1 :
      Summable (fun n : ℕ => ‖o.seq n‖ * ‖t₁‖ ^ n / (Nat.factorial n : ℝ)) :=
    o.summable_at_smaller_radius (norm_nonneg _) h_t1_lt.le
  have h_summable_t2 :
      Summable (fun n : ℕ => ‖o.seq n‖ * ‖t₂‖ ^ n / (Nat.factorial n : ℝ)) :=
    o.summable_at_smaller_radius (norm_nonneg _) h_lt.le
  refine h_small.trans ?_
  apply h_summable_t1.tsum_le_tsum _ h_summable_t2
  intro n
  have h_norm_nn : 0 ≤ ‖o.seq n‖ := norm_nonneg _
  have h_pow_le : ‖t₁‖ ^ n ≤ ‖t₂‖ ^ n :=
    pow_le_pow_left₀ (norm_nonneg _) h_le n
  have h_fact_pos : 0 < (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  apply div_le_div_of_nonneg_right _ h_fact_pos.le
  exact mul_le_mul_of_nonneg_left h_pow_le h_norm_nn

lemma AnalyticOrbit.norm_expOrbit_le_at_half_radius
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    {t : ℂ} (ht : ‖t‖ ≤ o.radius / 2) :
    ‖o.expOrbit t‖
        ≤ ∑' n : ℕ,
            ‖o.seq n‖ * (o.radius / 2) ^ n / (Nat.factorial n : ℝ) := by
  set R : ℝ := o.radius with hR_def
  have hR_pos : 0 < R := o.radius_pos
  have hR2_pos : (0 : ℝ) < R / 2 := by positivity
  set t₂ : ℂ := ((R / 2 : ℝ) : ℂ) with ht2_def
  have h_norm_t2 : ‖t₂‖ = R / 2 := by
    rw [ht2_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR2_pos]
  have h_le : ‖t‖ ≤ ‖t₂‖ := h_norm_t2 ▸ ht
  have h_lt : ‖t₂‖ < o.radius := by
    rw [h_norm_t2]
    have : R / 2 < R := by linarith
    exact this
  have h_bound := o.norm_expOrbit_le_at_larger_t h_le h_lt
  rw [h_norm_t2] at h_bound
  exact h_bound

lemma AnalyticOrbit.tendsto_norm_expOrbit_sub_partialSum
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    (t : ℂ) (ht : ‖t‖ < o.radius) :
    Filter.Tendsto
      (fun N : ℕ => ‖o.expOrbit t -
        ∑ n ∈ Finset.range N, (t ^ n / (Nat.factorial n : ℂ)) • o.seq n‖)
      Filter.atTop
      (nhds 0) := by
  have h_diff : Filter.Tendsto
      (fun N : ℕ => o.expOrbit t -
        ∑ n ∈ Finset.range N, (t ^ n / (Nat.factorial n : ℂ)) • o.seq n)
      Filter.atTop (nhds 0) := by
    have := (o.tendsto_partialSum_expOrbit t ht).const_sub (o.expOrbit t)
    simpa using this
  simpa only [Function.comp_def, norm_zero] using
    (continuous_norm.tendsto (0 : H)).comp h_diff

lemma AnalyticOrbit.continuousAt_kthExpOrbit
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    (k : ℕ) (t : ℂ) (ht : ‖t‖ < o.radius / 2 ^ (k + 1)) :
    ContinuousAt (o.kthExpOrbit k) t :=
  (o.hasDerivAt_kthExpOrbit k t ht).continuousAt

lemma AnalyticOrbit.norm_kthExpOrbit_le_explicit
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    (k : ℕ) (t : ℂ) (ht : ‖t‖ < o.radius / 2 ^ k) :
    ‖o.kthExpOrbit k t‖
        ≤ ∑' n : ℕ, ‖o.seq (n + k)‖ * ‖t‖ ^ n / (Nat.factorial n : ℝ) := by
  obtain ⟨y, ok, h_eq, h_rad, h_seq⟩ := o.exists_kth_shift_strong k
  have h_fun_eq : o.kthExpOrbit k t = ok.expOrbit t := by rw [h_eq]
  rw [h_fun_eq]
  have h_bound := ok.norm_expOrbit_le t (by rw [h_rad]; exact ht)
  refine h_bound.trans ?_
  apply le_of_eq
  apply tsum_congr
  intro n
  rw [h_seq n]

lemma AnalyticOrbit.seq_eq_of_same_basepoint
    {T : UnboundedOperator H} {x : H}
    (o₁ o₂ : AnalyticOrbit T x) :
    o₁.seq = o₂.seq := by
  funext n
  induction n with
  | zero => rw [o₁.seq_zero, o₂.seq_zero]
  | succ k ih =>
    rw [← o₁.seq_step k, ← o₂.seq_step k]
    congr 1
    exact Subtype.ext ih

lemma AnalyticOrbit.expOrbit_eq_of_same_basepoint
    {T : UnboundedOperator H} {x : H}
    (o₁ o₂ : AnalyticOrbit T x) (t : ℂ) :
    o₁.expOrbit t = o₂.expOrbit t := by
  unfold AnalyticOrbit.expOrbit
  rw [AnalyticOrbit.seq_eq_of_same_basepoint o₁ o₂]

noncomputable def AnalyticVector.candidateU {T : UnboundedOperator H}
    (t : ℂ) {x : H} (hx : AnalyticVector T x) : H :=
  (Classical.choice hx).expOrbit t

lemma AnalyticVector.candidateU_eq {T : UnboundedOperator H} (t : ℂ)
    {x : H} (o : AnalyticOrbit T x) :
    AnalyticVector.candidateU t (⟨o⟩ : AnalyticVector T x) = o.expOrbit t := by
  unfold AnalyticVector.candidateU
  exact AnalyticOrbit.expOrbit_eq_of_same_basepoint _ o t

lemma AnalyticVector.candidateU_eq_expOrbit
    {T : UnboundedOperator H} (t : ℂ) {x : H} (o : AnalyticOrbit T x)
    (hx : AnalyticVector T x) :
    AnalyticVector.candidateU t hx = o.expOrbit t := by
  unfold AnalyticVector.candidateU
  exact AnalyticOrbit.expOrbit_eq_of_same_basepoint _ o t

@[simp] lemma AnalyticVector.candidateU_zero {T : UnboundedOperator H}
    {x : H} (hx : AnalyticVector T x) :
    AnalyticVector.candidateU 0 hx = x := by
  obtain ⟨o⟩ := hx
  rw [AnalyticVector.candidateU_eq 0 o, o.expOrbit_zero]

lemma AnalyticVector.candidateU_smul {T : UnboundedOperator H}
    (t : ℂ) (c : ℂ) {x : H} (o : AnalyticOrbit T x) (ht : ‖t‖ < o.radius) :
    AnalyticVector.candidateU t (AnalyticVector.smul c ⟨o⟩ :
        AnalyticVector T (c • x))
      = c • AnalyticVector.candidateU t (⟨o⟩ : AnalyticVector T x) := by
  show AnalyticVector.candidateU t (⟨o.smul c⟩ : AnalyticVector T (c • x))
      = c • AnalyticVector.candidateU t (⟨o⟩ : AnalyticVector T x)
  rw [AnalyticVector.candidateU_eq t (o.smul c),
      AnalyticVector.candidateU_eq t o]
  exact o.expOrbit_smul c t ht

lemma AnalyticVector.candidateU_add {T : UnboundedOperator H}
    (t : ℂ) {x y : H}
    (a : AnalyticOrbit T x) (b : AnalyticOrbit T y)
    (ha : ‖t‖ < a.radius) (hb : ‖t‖ < b.radius) :
    AnalyticVector.candidateU t (AnalyticVector.add ⟨a⟩ ⟨b⟩ :
        AnalyticVector T (x + y))
      = AnalyticVector.candidateU t (⟨a⟩ : AnalyticVector T x)
          + AnalyticVector.candidateU t (⟨b⟩ : AnalyticVector T y) := by
  show AnalyticVector.candidateU t (⟨a.add b⟩ : AnalyticVector T (x + y))
      = AnalyticVector.candidateU t (⟨a⟩ : AnalyticVector T x)
          + AnalyticVector.candidateU t (⟨b⟩ : AnalyticVector T y)
  rw [AnalyticVector.candidateU_eq t (a.add b),
      AnalyticVector.candidateU_eq t a,
      AnalyticVector.candidateU_eq t b]
  exact AnalyticOrbit.expOrbit_add a b t ha hb

lemma AnalyticVector.candidateU_norm_le_at_half_radius
    {T : UnboundedOperator H} (t : ℂ) {x : H}
    (o : AnalyticOrbit T x) (ht : ‖t‖ ≤ o.radius / 2) :
    ‖AnalyticVector.candidateU t (⟨o⟩ : AnalyticVector T x)‖
      ≤ ∑' n : ℕ, ‖o.seq n‖ * (o.radius / 2) ^ n / (Nat.factorial n : ℝ) := by
  rw [AnalyticVector.candidateU_eq t o]
  exact o.norm_expOrbit_le_at_half_radius ht

@[simp] lemma AnalyticVector.candidateU_zero_vector
    {T : UnboundedOperator H} (t : ℂ)
    (h0 : AnalyticVector T (0 : H)) :
    AnalyticVector.candidateU t h0 = 0 := by
  show AnalyticVector.candidateU t (⟨AnalyticOrbit.zero T⟩ :
        AnalyticVector T 0) = 0
  rw [AnalyticVector.candidateU_eq t (AnalyticOrbit.zero T)]
  exact AnalyticOrbit.expOrbit_zero_orbit T t

lemma AnalyticVector.continuousOn_candidateU_on_ball
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x) :
    ContinuousOn (fun t : ℂ =>
        AnalyticVector.candidateU t (⟨o⟩ : AnalyticVector T x))
      (Metric.ball (0 : ℂ) o.radius) := by
  have h_eq :
      (fun t : ℂ => AnalyticVector.candidateU t (⟨o⟩ : AnalyticVector T x))
        = o.expOrbit := by
    funext t
    exact AnalyticVector.candidateU_eq t o
  rw [h_eq]
  exact o.continuousOn_expOrbit_ball

lemma AnalyticVector.hasDerivAt_candidateU
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    (t : ℂ) (ht : ‖t‖ < o.radius / 2) :
    HasDerivAt
      (fun s : ℂ => AnalyticVector.candidateU s (⟨o⟩ : AnalyticVector T x))
      ((o.shift).expOrbit t) t := by
  have h_eq :
      (fun s : ℂ => AnalyticVector.candidateU s (⟨o⟩ : AnalyticVector T x))
        = o.expOrbit := by
    funext s
    exact AnalyticVector.candidateU_eq s o
  rw [h_eq]
  exact o.hasDerivAt_expOrbit_general t ht

noncomputable def AnalyticVector.candidateU_on_submodule
    {T : UnboundedOperator H} (t : ℂ)
    (x : analyticSubmodule T) : H :=
  AnalyticVector.candidateU t (mem_analyticSubmodule_iff.mp x.property)

@[simp] lemma AnalyticVector.candidateU_on_submodule_zero
    {T : UnboundedOperator H} (x : analyticSubmodule T) :
    AnalyticVector.candidateU_on_submodule 0 x = x.val := by
  unfold AnalyticVector.candidateU_on_submodule
  exact AnalyticVector.candidateU_zero _

@[simp] lemma AnalyticVector.candidateU_on_submodule_zero_vector
    {T : UnboundedOperator H} (t : ℂ) :
    AnalyticVector.candidateU_on_submodule t (0 : analyticSubmodule T) = 0 := by
  unfold AnalyticVector.candidateU_on_submodule
  exact AnalyticVector.candidateU_zero_vector t _

lemma AnalyticVector.candidateU_on_submodule_smul
    {T : UnboundedOperator H} (t : ℂ) (c : ℂ) {x : H}
    (o : AnalyticOrbit T x) (ht : ‖t‖ < o.radius)
    (hx : x ∈ analyticSubmodule T) (hcx : c • x ∈ analyticSubmodule T) :
    AnalyticVector.candidateU_on_submodule t ⟨c • x, hcx⟩
      = c • AnalyticVector.candidateU_on_submodule t ⟨x, hx⟩ := by
  unfold AnalyticVector.candidateU_on_submodule
  rw [AnalyticVector.candidateU_eq_expOrbit t (o.smul c) _,
      AnalyticVector.candidateU_eq_expOrbit t o _]
  exact o.expOrbit_smul c t ht

lemma AnalyticVector.candidateU_on_submodule_add
    {T : UnboundedOperator H} (t : ℂ) {x y : H}
    (a : AnalyticOrbit T x) (b : AnalyticOrbit T y)
    (ha : ‖t‖ < a.radius) (hb : ‖t‖ < b.radius)
    (hx : x ∈ analyticSubmodule T) (hy : y ∈ analyticSubmodule T)
    (hxy : x + y ∈ analyticSubmodule T) :
    AnalyticVector.candidateU_on_submodule t ⟨x + y, hxy⟩
      = AnalyticVector.candidateU_on_submodule t ⟨x, hx⟩
          + AnalyticVector.candidateU_on_submodule t ⟨y, hy⟩ := by
  unfold AnalyticVector.candidateU_on_submodule
  rw [AnalyticVector.candidateU_eq_expOrbit t (a.add b) _,
      AnalyticVector.candidateU_eq_expOrbit t a _,
      AnalyticVector.candidateU_eq_expOrbit t b _]
  exact AnalyticOrbit.expOrbit_add a b t ha hb

lemma AnalyticVector.candidateU_on_submodule_smul_of_uniform
    {T : UnboundedOperator H} {R : ℝ} (hR : 0 < R) (t : ℂ) (htR : ‖t‖ < R)
    (c : ℂ) {x : H} (hx : x ∈ uniformAnalyticSubmodule T R hR) :
    AnalyticVector.candidateU_on_submodule t
        ⟨c • x,
          uniformAnalyticSubmodule_le_analyticSubmodule T hR
            (uniformAnalyticVectorSet_smul_mem c hx)⟩
      = c • AnalyticVector.candidateU_on_submodule t
        ⟨x, uniformAnalyticSubmodule_le_analyticSubmodule T hR hx⟩ := by
  obtain ⟨o, ho⟩ := hx
  exact AnalyticVector.candidateU_on_submodule_smul t c o
    (lt_of_lt_of_le htR ho) _ _

lemma AnalyticVector.candidateU_on_submodule_add_of_uniform
    {T : UnboundedOperator H} {R : ℝ} (hR : 0 < R) (t : ℂ) (htR : ‖t‖ < R)
    {x y : H}
    (hx : x ∈ uniformAnalyticSubmodule T R hR)
    (hy : y ∈ uniformAnalyticSubmodule T R hR) :
    AnalyticVector.candidateU_on_submodule t
        ⟨x + y,
          uniformAnalyticSubmodule_le_analyticSubmodule T hR
            (uniformAnalyticVectorSet_add_mem hx hy)⟩
      = AnalyticVector.candidateU_on_submodule t
          ⟨x, uniformAnalyticSubmodule_le_analyticSubmodule T hR hx⟩
        + AnalyticVector.candidateU_on_submodule t
          ⟨y, uniformAnalyticSubmodule_le_analyticSubmodule T hR hy⟩ := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact AnalyticVector.candidateU_on_submodule_add t a b
    (lt_of_lt_of_le htR ha) (lt_of_lt_of_le htR hb) _ _ _

noncomputable def AnalyticVector.candidateU_LinearMap
    {T : UnboundedOperator H} {R : ℝ} (hR : 0 < R) (t : ℂ) (htR : ‖t‖ < R) :
    uniformAnalyticSubmodule T R hR →ₗ[ℂ] H where
  toFun x := AnalyticVector.candidateU_on_submodule t
    ⟨x.val, uniformAnalyticSubmodule_le_analyticSubmodule T hR x.property⟩
  map_add' x y :=
    AnalyticVector.candidateU_on_submodule_add_of_uniform hR t htR
      x.property y.property
  map_smul' c x :=
    AnalyticVector.candidateU_on_submodule_smul_of_uniform hR t htR c
      x.property

lemma AnalyticVector.candidateU_LinearMap_eq_expOrbit
    {T : UnboundedOperator H} {R : ℝ} (hR : 0 < R) (t : ℂ) (htR : ‖t‖ < R)
    {x : H} (hx : x ∈ uniformAnalyticSubmodule T R hR)
    (o : AnalyticOrbit T x) :
    AnalyticVector.candidateU_LinearMap hR t htR ⟨x, hx⟩ = o.expOrbit t := by
  show AnalyticVector.candidateU_on_submodule t
      ⟨x, uniformAnalyticSubmodule_le_analyticSubmodule T hR hx⟩
    = o.expOrbit t
  unfold AnalyticVector.candidateU_on_submodule
  exact AnalyticVector.candidateU_eq_expOrbit t o _

@[simp] lemma AnalyticVector.candidateU_LinearMap_apply_zero
    {T : UnboundedOperator H} {R : ℝ} (hR : 0 < R) (htR : ‖(0 : ℂ)‖ < R)
    {x : H} (hx : x ∈ uniformAnalyticSubmodule T R hR) :
    AnalyticVector.candidateU_LinearMap hR 0 htR ⟨x, hx⟩ = x := by
  show AnalyticVector.candidateU_on_submodule 0
      ⟨x, uniformAnalyticSubmodule_le_analyticSubmodule T hR hx⟩ = x
  exact AnalyticVector.candidateU_on_submodule_zero _

lemma AnalyticVector.candidateU_LinearMap_zero
    {T : UnboundedOperator H} {R : ℝ} (hR : 0 < R) (htR : ‖(0 : ℂ)‖ < R) :
    AnalyticVector.candidateU_LinearMap (T := T) hR 0 htR
      = (uniformAnalyticSubmodule T R hR).subtype := by
  refine LinearMap.ext fun ⟨x, hx⟩ => ?_
  exact AnalyticVector.candidateU_LinearMap_apply_zero hR htR hx

lemma uniformAnalyticSubmodule_le_of_le {T : UnboundedOperator H} {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (h : R₂ ≤ R₁) :
    uniformAnalyticSubmodule T R₁ hR₁ ≤ uniformAnalyticSubmodule T R₂ hR₂ := by
  intro x hx
  obtain ⟨o, ho⟩ := hx
  exact ⟨o, le_trans h ho⟩

lemma analyticVectorSet_subset_iUnion_uniform (T : UnboundedOperator H) :
    analyticVectorSet T ⊆ ⋃ R ∈ Set.Ioi (0 : ℝ), uniformAnalyticVectorSet T R := by
  intro x hx
  obtain ⟨o⟩ := hx
  refine Set.mem_iUnion₂.mpr ⟨o.radius, ?_, ?_⟩
  · exact Set.mem_Ioi.mpr o.radius_pos
  · exact ⟨o, le_refl _⟩

lemma dense_iUnion_uniform_of_dense_analytic
    {T : UnboundedOperator H} (hd : HasDenseAnalyticVectors T) :
    Dense (⋃ R ∈ Set.Ioi (0 : ℝ), uniformAnalyticVectorSet T R) :=
  hd.mono (analyticVectorSet_subset_iUnion_uniform T)

lemma candidateU_LinearMap_compatible
    {T : UnboundedOperator H} {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (h : R₂ ≤ R₁)
    (t : ℂ) (htR₂ : ‖t‖ < R₂)
    {x : H} (hx₁ : x ∈ uniformAnalyticSubmodule T R₁ hR₁) :
    AnalyticVector.candidateU_LinearMap hR₂ t htR₂
        ⟨x, uniformAnalyticSubmodule_le_of_le hR₁ hR₂ h hx₁⟩
      = AnalyticVector.candidateU_LinearMap hR₁ t (lt_of_lt_of_le htR₂ h)
          ⟨x, hx₁⟩ := rfl

lemma candidateU_LinearMap_apply_norm_le_via_orbit
    {T : UnboundedOperator H} {R : ℝ} (hR : 0 < R) (t : ℂ) (ht : ‖t‖ < R)
    {x : H} (hx : x ∈ uniformAnalyticSubmodule T R hR)
    (o : AnalyticOrbit T x) (ho : ‖t‖ ≤ o.radius / 2) :
    ‖AnalyticVector.candidateU_LinearMap hR t ht ⟨x, hx⟩‖
      ≤ ∑' n : ℕ, ‖o.seq n‖ * (o.radius / 2) ^ n / (Nat.factorial n : ℝ) := by
  rw [AnalyticVector.candidateU_LinearMap_eq_expOrbit hR t ht hx o]
  exact o.norm_expOrbit_le_at_half_radius ho

lemma range_candidateU_LinearMap_zero
    {T : UnboundedOperator H} {R : ℝ} (hR : 0 < R) (htR : ‖(0 : ℂ)‖ < R) :
    LinearMap.range (AnalyticVector.candidateU_LinearMap (T := T) hR 0 htR)
      = uniformAnalyticSubmodule T R hR := by
  rw [AnalyticVector.candidateU_LinearMap_zero hR htR]
  exact Submodule.range_subtype _

lemma ker_candidateU_LinearMap_zero
    {T : UnboundedOperator H} {R : ℝ} (hR : 0 < R) (htR : ‖(0 : ℂ)‖ < R) :
    LinearMap.ker (AnalyticVector.candidateU_LinearMap (T := T) hR 0 htR) = ⊥ := by
  rw [AnalyticVector.candidateU_LinearMap_zero hR htR]
  exact Submodule.ker_subtype _

lemma candidateU_LinearMap_zero_injective
    {T : UnboundedOperator H} {R : ℝ} (hR : 0 < R) (htR : ‖(0 : ℂ)‖ < R) :
    Function.Injective (AnalyticVector.candidateU_LinearMap (T := T) hR 0 htR) := by
  rw [← LinearMap.ker_eq_bot]
  exact ker_candidateU_LinearMap_zero hR htR

lemma exists_uniformAnalyticSubmodule_le_both
    {T : UnboundedOperator H} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    ∃ (R : ℝ) (hR : 0 < R),
      R ≤ R₁ ∧ R ≤ R₂ ∧
      uniformAnalyticSubmodule T R₁ hR₁ ≤ uniformAnalyticSubmodule T R hR ∧
      uniformAnalyticSubmodule T R₂ hR₂ ≤ uniformAnalyticSubmodule T R hR := by
  refine ⟨min R₁ R₂, lt_min hR₁ hR₂, min_le_left _ _, min_le_right _ _, ?_, ?_⟩
  · exact uniformAnalyticSubmodule_le_of_le hR₁ (lt_min hR₁ hR₂) (min_le_left _ _)
  · exact uniformAnalyticSubmodule_le_of_le hR₂ (lt_min hR₁ hR₂) (min_le_right _ _)

lemma uniformAnalyticVectorSet_subset_analyticVectorSet
    {T : UnboundedOperator H} {R : ℝ} (hR : 0 < R) :
    uniformAnalyticVectorSet T R ⊆ analyticVectorSet T :=
  uniformAnalyticSubmodule_le_analyticSubmodule T hR

lemma iUnion_uniformAnalyticVectorSet_subset (T : UnboundedOperator H) :
    (⋃ R ∈ Set.Ioi (0 : ℝ), uniformAnalyticVectorSet T R) ⊆ analyticVectorSet T := by
  intro x hx
  obtain ⟨R, hR_mem, hx_mem⟩ := Set.mem_iUnion₂.mp hx
  exact uniformAnalyticVectorSet_subset_analyticVectorSet (Set.mem_Ioi.mp hR_mem) hx_mem

lemma analyticVectorSet_eq_iUnion_uniform (T : UnboundedOperator H) :
    analyticVectorSet T = ⋃ R ∈ Set.Ioi (0 : ℝ), uniformAnalyticVectorSet T R :=
  Set.Subset.antisymm
    (analyticVectorSet_subset_iUnion_uniform T)
    (iUnion_uniformAnalyticVectorSet_subset T)

@[simp] lemma uniformAnalyticSubmodule_coe
    (T : UnboundedOperator H) {R : ℝ} (hR : 0 < R) :
    (uniformAnalyticSubmodule T R hR : Set H) = uniformAnalyticVectorSet T R := rfl

lemma uniformAnalyticSubmodule_proof_irrelevance
    (T : UnboundedOperator H) {R : ℝ} (hR hR' : 0 < R) :
    uniformAnalyticSubmodule T R hR = uniformAnalyticSubmodule T R hR' := rfl

lemma continuous_candidateU_LinearMap_zero
    {T : UnboundedOperator H} {R : ℝ} (hR : 0 < R) (htR : ‖(0 : ℂ)‖ < R) :
    Continuous (AnalyticVector.candidateU_LinearMap (T := T) hR 0 htR) := by
  rw [AnalyticVector.candidateU_LinearMap_zero hR htR]
  exact continuous_subtype_val

lemma candidateU_LinearMap_factor_inclusion
    {T : UnboundedOperator H} {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (h : R₂ ≤ R₁)
    (t : ℂ) (htR₂ : ‖t‖ < R₂) :
    (AnalyticVector.candidateU_LinearMap hR₂ t htR₂).comp
        (Submodule.inclusion
          (uniformAnalyticSubmodule_le_of_le (T := T) hR₁ hR₂ h))
      = AnalyticVector.candidateU_LinearMap hR₁ t (lt_of_lt_of_le htR₂ h) := by
  refine LinearMap.ext fun ⟨x, hx⟩ => ?_
  exact candidateU_LinearMap_compatible hR₁ hR₂ h t htR₂ hx

@[simp] lemma candidateU_LinearMap_apply_eq
    {T : UnboundedOperator H} {R : ℝ} (hR : 0 < R) (t : ℂ) (htR : ‖t‖ < R)
    {x : H} (hx : x ∈ uniformAnalyticSubmodule T R hR) :
    AnalyticVector.candidateU_LinearMap hR t htR ⟨x, hx⟩
      = AnalyticVector.candidateU_on_submodule t
          ⟨x, uniformAnalyticSubmodule_le_analyticSubmodule T hR hx⟩ := rfl

lemma AnalyticOrbit.inner_seq_shift
    {T : UnboundedOperator H} (hsym : T.IsSymmetric)
    {x : H} (o : AnalyticOrbit T x) (n m : ℕ) :
    @inner ℂ H _ (o.seq n) (o.seq m) = @inner ℂ H _ x (o.seq (n + m)) := by
  induction n generalizing m with
  | zero =>
    rw [Nat.zero_add, o.seq_zero]
  | succ n ih =>
    rw [show o.seq (n + 1) = T.toFun ⟨o.seq n, o.seq_in_domain n⟩ from
          (o.seq_step n).symm]
    rw [hsym ⟨o.seq n, o.seq_in_domain n⟩ ⟨o.seq m, o.seq_in_domain m⟩]
    rw [show (T.toFun ⟨o.seq m, o.seq_in_domain m⟩ : H) = o.seq (m + 1) from
          o.seq_step m]
    rw [ih (m + 1)]
    congr 2
    omega

lemma AnalyticOrbit.inner_seq_eq_of_add_eq
    {T : UnboundedOperator H} (hsym : T.IsSymmetric)
    {x : H} (o : AnalyticOrbit T x) {n₁ m₁ n₂ m₂ : ℕ}
    (h : n₁ + m₁ = n₂ + m₂) :
    @inner ℂ H _ (o.seq n₁) (o.seq m₁) = @inner ℂ H _ (o.seq n₂) (o.seq m₂) := by
  rw [o.inner_seq_shift hsym n₁ m₁, o.inner_seq_shift hsym n₂ m₂, h]

lemma AnalyticOrbit.inner_seq_self_eq
    {T : UnboundedOperator H} (hsym : T.IsSymmetric)
    {x : H} (o : AnalyticOrbit T x) (n : ℕ) :
    @inner ℂ H _ (o.seq n) (o.seq n) = @inner ℂ H _ x (o.seq (2 * n)) := by
  rw [o.inner_seq_shift hsym n n]
  congr 2
  omega

lemma AnalyticOrbit.norm_sq_seq_eq_re_inner_shift
    {T : UnboundedOperator H} (hsym : T.IsSymmetric)
    {x : H} (o : AnalyticOrbit T x) (n : ℕ) :
    ‖o.seq n‖ ^ 2 = (@inner ℂ H _ x (o.seq (2 * n))).re := by
  rw [← o.inner_seq_self_eq hsym n,
      @inner_self_eq_norm_sq_to_K ℂ H _ _ _ (o.seq n)]
  norm_cast

lemma AnalyticOrbit.im_inner_x_seq_two_n_eq_zero
    {T : UnboundedOperator H} (hsym : T.IsSymmetric)
    {x : H} (o : AnalyticOrbit T x) (n : ℕ) :
    (@inner ℂ H _ x (o.seq (2 * n))).im = 0 := by
  rw [← o.inner_seq_self_eq hsym n,
      @inner_self_eq_norm_sq_to_K ℂ H _ _ _ (o.seq n)]
  norm_cast

lemma AnalyticOrbit.inner_x_seq_two_n_eq_norm_sq
    {T : UnboundedOperator H} (hsym : T.IsSymmetric)
    {x : H} (o : AnalyticOrbit T x) (n : ℕ) :
    @inner ℂ H _ x (o.seq (2 * n)) = ((‖o.seq n‖ ^ 2 : ℝ) : ℂ) := by
  refine Complex.ext ?_ ?_
  · rw [Complex.ofReal_re]
    exact (o.norm_sq_seq_eq_re_inner_shift hsym n).symm
  · rw [Complex.ofReal_im]
    exact o.im_inner_x_seq_two_n_eq_zero hsym n

lemma AnalyticOrbit.re_inner_x_seq_two_n_nonneg
    {T : UnboundedOperator H} (hsym : T.IsSymmetric)
    {x : H} (o : AnalyticOrbit T x) (n : ℕ) :
    0 ≤ (@inner ℂ H _ x (o.seq (2 * n))).re := by
  rw [← o.norm_sq_seq_eq_re_inner_shift hsym n]
  exact sq_nonneg _

lemma AnalyticOrbit.inner_sum_smul_seq_eq
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    (a : ℕ → ℂ) (N : ℕ) (y : H) :
    @inner ℂ H _ (∑ n ∈ Finset.range N, a n • o.seq n) y
      = ∑ n ∈ Finset.range N,
          starRingEnd ℂ (a n) * @inner ℂ H _ (o.seq n) y := by
  rw [sum_inner]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [inner_smul_left]

lemma AnalyticOrbit.inner_seq_sum_smul_eq
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    (y : H) (a : ℕ → ℂ) (N : ℕ) :
    @inner ℂ H _ y (∑ n ∈ Finset.range N, a n • o.seq n)
      = ∑ n ∈ Finset.range N, a n * @inner ℂ H _ y (o.seq n) := by
  rw [inner_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [inner_smul_right]

lemma AnalyticOrbit.inner_sum_smul_seq_sum_smul_eq
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    (a b : ℕ → ℂ) (N M : ℕ) :
    @inner ℂ H _
        (∑ n ∈ Finset.range N, a n • o.seq n)
        (∑ m ∈ Finset.range M, b m • o.seq m)
      = ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range M,
          starRingEnd ℂ (a n) * b m * @inner ℂ H _ (o.seq n) (o.seq m) := by
  rw [o.inner_sum_smul_seq_eq a N]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [o.inner_seq_sum_smul_eq _ b M, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  ring

lemma AnalyticOrbit.inner_sum_smul_seq_sum_smul_eq_shifted
    {T : UnboundedOperator H} (hsym : T.IsSymmetric)
    {x : H} (o : AnalyticOrbit T x)
    (a b : ℕ → ℂ) (N M : ℕ) :
    @inner ℂ H _
        (∑ n ∈ Finset.range N, a n • o.seq n)
        (∑ m ∈ Finset.range M, b m • o.seq m)
      = ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range M,
          starRingEnd ℂ (a n) * b m * @inner ℂ H _ x (o.seq (n + m)) := by
  rw [o.inner_sum_smul_seq_sum_smul_eq a b N M]
  refine Finset.sum_congr rfl (fun n _ =>
    Finset.sum_congr rfl (fun m _ => ?_))
  rw [o.inner_seq_shift hsym n m]

lemma AnalyticOrbit.norm_sq_sum_smul_seq_eq_collapsed
    {T : UnboundedOperator H} (hsym : T.IsSymmetric)
    {x : H} (o : AnalyticOrbit T x) (a : ℕ → ℂ) (N : ℕ) :
    (((‖∑ n ∈ Finset.range N, a n • o.seq n‖ : ℝ) : ℂ)) ^ 2
      = ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          starRingEnd ℂ (a n) * a m * @inner ℂ H _ x (o.seq (n + m)) :=
  (@inner_self_eq_norm_sq_to_K ℂ H _ _ _
        (∑ n ∈ Finset.range N, a n • o.seq n)).symm.trans
    (o.inner_sum_smul_seq_sum_smul_eq_shifted hsym a a N N)

lemma AnalyticOrbit.norm_sq_sum_smul_seq_eq_re_collapsed
    {T : UnboundedOperator H} (hsym : T.IsSymmetric)
    {x : H} (o : AnalyticOrbit T x) (a : ℕ → ℂ) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, a n • o.seq n‖ ^ 2
      = (∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          starRingEnd ℂ (a n) * a m *
            @inner ℂ H _ x (o.seq (n + m))).re := by
  have h := o.norm_sq_sum_smul_seq_eq_collapsed hsym a N
  have h_re := congrArg Complex.re h
  rw [show (((↑‖∑ n ∈ Finset.range N, a n • o.seq n‖ : ℂ)) ^ 2 : ℂ) =
        ((‖∑ n ∈ Finset.range N, a n • o.seq n‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re] at h_re
  exact h_re

lemma AnalyticOrbit.norm_sq_partialSum_one
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x) (a : ℕ → ℂ) :
    ‖∑ n ∈ Finset.range 1, a n • o.seq n‖ ^ 2 = ‖a 0‖ ^ 2 * ‖x‖ ^ 2 := by
  simp [Finset.sum_range_one, norm_smul, o.seq_zero, mul_pow]

lemma AnalyticOrbit.im_inner_x_seq_eq_zero
    {T : UnboundedOperator H} (hsym : T.IsSymmetric)
    {x : H} (o : AnalyticOrbit T x) (n : ℕ) :
    (@inner ℂ H _ x (o.seq n)).im = 0 := by
  have h_swap : @inner ℂ H _ (o.seq n) x = @inner ℂ H _ x (o.seq n) := by
    have := o.inner_seq_shift hsym n 0
    rw [Nat.add_zero, o.seq_zero] at this
    exact this
  have h_conj : starRingEnd ℂ (@inner ℂ H _ x (o.seq n))
              = @inner ℂ H _ (o.seq n) x := inner_conj_symm (o.seq n) x
  have h_eq : starRingEnd ℂ (@inner ℂ H _ x (o.seq n))
            = @inner ℂ H _ x (o.seq n) := h_conj.trans h_swap
  have h_im := congrArg Complex.im h_eq
  rw [Complex.conj_im] at h_im
  linarith

lemma AnalyticOrbit.inner_x_seq_eq_ofReal_re
    {T : UnboundedOperator H} (hsym : T.IsSymmetric)
    {x : H} (o : AnalyticOrbit T x) (n : ℕ) :
    @inner ℂ H _ x (o.seq n) = (((@inner ℂ H _ x (o.seq n)).re : ℝ) : ℂ) := by
  refine Complex.ext ?_ ?_
  · rw [Complex.ofReal_re]
  · rw [Complex.ofReal_im]
    exact o.im_inner_x_seq_eq_zero hsym n

@[simp] lemma AnalyticOrbit.norm_sq_partialSum_zero
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x) (a : ℕ → ℂ) :
    ‖∑ n ∈ Finset.range 0, a n • o.seq n‖ ^ 2 = 0 := by
  simp

lemma AnalyticOrbit.im_inner_seq_seq_eq_zero
    {T : UnboundedOperator H} (hsym : T.IsSymmetric)
    {x : H} (o : AnalyticOrbit T x) (n m : ℕ) :
    (@inner ℂ H _ (o.seq n) (o.seq m)).im = 0 := by
  rw [o.inner_seq_shift hsym n m]
  exact o.im_inner_x_seq_eq_zero hsym (n + m)

lemma AnalyticOrbit.inner_seq_seq_eq_ofReal_re
    {T : UnboundedOperator H} (hsym : T.IsSymmetric)
    {x : H} (o : AnalyticOrbit T x) (n m : ℕ) :
    @inner ℂ H _ (o.seq n) (o.seq m)
      = (((@inner ℂ H _ (o.seq n) (o.seq m)).re : ℝ) : ℂ) := by
  refine Complex.ext ?_ ?_
  · rw [Complex.ofReal_re]
  · rw [Complex.ofReal_im]
    exact o.im_inner_seq_seq_eq_zero hsym n m

lemma AnalyticOrbit.inner_sum_smul_seq_sum_smul_eq_shifted_ofReal
    {T : UnboundedOperator H} (hsym : T.IsSymmetric)
    {x : H} (o : AnalyticOrbit T x)
    (a b : ℕ → ℂ) (N M : ℕ) :
    @inner ℂ H _
        (∑ n ∈ Finset.range N, a n • o.seq n)
        (∑ m ∈ Finset.range M, b m • o.seq m)
      = ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range M,
          starRingEnd ℂ (a n) * b m *
            (((@inner ℂ H _ x (o.seq (n + m))).re : ℝ) : ℂ) := by
  rw [o.inner_sum_smul_seq_sum_smul_eq_shifted hsym a b N M]
  refine Finset.sum_congr rfl (fun n _ =>
    Finset.sum_congr rfl (fun m _ => ?_))
  conv_lhs => rw [o.inner_x_seq_eq_ofReal_re hsym (n + m)]

lemma AnalyticOrbit.re_inner_sum_smul_seq_sum_smul
    {T : UnboundedOperator H} (hsym : T.IsSymmetric)
    {x : H} (o : AnalyticOrbit T x)
    (a b : ℕ → ℂ) (N M : ℕ) :
    (@inner ℂ H _
        (∑ n ∈ Finset.range N, a n • o.seq n)
        (∑ m ∈ Finset.range M, b m • o.seq m)).re
      = ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range M,
          (starRingEnd ℂ (a n) * b m).re *
            (@inner ℂ H _ x (o.seq (n + m))).re := by
  rw [o.inner_sum_smul_seq_sum_smul_eq_shifted_ofReal hsym a b N M,
      Complex.re_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]

lemma AnalyticOrbit.norm_sq_sum_smul_seq_eq_real
    {T : UnboundedOperator H} (hsym : T.IsSymmetric)
    {x : H} (o : AnalyticOrbit T x) (a : ℕ → ℂ) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, a n • o.seq n‖ ^ 2
      = ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          (starRingEnd ℂ (a n) * a m).re *
            (@inner ℂ H _ x (o.seq (n + m))).re := by
  rw [← o.re_inner_sum_smul_seq_sum_smul hsym a a N N,
      @inner_self_eq_norm_sq_to_K ℂ H _ _ _
        (∑ n ∈ Finset.range N, a n • o.seq n)]
  norm_cast

lemma AnalyticOrbit.diagonal_partialSum_terms_nonneg
    {T : UnboundedOperator H} (hsym : T.IsSymmetric)
    {x : H} (o : AnalyticOrbit T x) (a : ℕ → ℂ) (N : ℕ) :
    0 ≤ ∑ n ∈ Finset.range N,
          (starRingEnd ℂ (a n) * a n).re *
            (@inner ℂ H _ x (o.seq (2 * n))).re := by
  apply Finset.sum_nonneg
  intro n _
  apply mul_nonneg
  ·
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im,
        neg_mul, sub_neg_eq_add]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  · exact o.re_inner_x_seq_two_n_nonneg hsym n

lemma AnalyticOrbit.diagonal_partialSum_sum_eq
    {T : UnboundedOperator H} (hsym : T.IsSymmetric)
    {x : H} (o : AnalyticOrbit T x) (a : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range N,
        (starRingEnd ℂ (a n) * a n).re *
          (@inner ℂ H _ x (o.seq (2 * n))).re
      = ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 * ‖o.seq n‖ ^ 2 := by
  refine Finset.sum_congr rfl (fun n _ => ?_)
  have hca : ((starRingEnd ℂ (a n) * a n).re : ℝ) = ‖a n‖ ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  rw [hca, ← o.norm_sq_seq_eq_re_inner_shift hsym n]

lemma AnalyticOrbit.offdiagonal_pair_symmetric
    {T : UnboundedOperator H}
    {x : H} (o : AnalyticOrbit T x) (a : ℕ → ℂ) (n m : ℕ) :
    (starRingEnd ℂ (a n) * a m).re *
        (@inner ℂ H _ x (o.seq (n + m))).re
      = (starRingEnd ℂ (a m) * a n).re *
          (@inner ℂ H _ x (o.seq (m + n))).re := by
  congr 1
  ·
    rw [show starRingEnd ℂ (a m) * a n
            = starRingEnd ℂ (starRingEnd ℂ (a n) * a m) from by
      simp [map_mul, mul_comm]]
    exact (Complex.conj_re _).symm
  ·
    rw [Nat.add_comm]

lemma AnalyticOrbit.bilinear_sum_swap_invariant
    {T : UnboundedOperator H}
    {x : H} (o : AnalyticOrbit T x) (a : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        (starRingEnd ℂ (a n) * a m).re *
          (@inner ℂ H _ x (o.seq (n + m))).re)
      = (∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        (starRingEnd ℂ (a m) * a n).re *
          (@inner ℂ H _ x (o.seq (m + n))).re) := by
  refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun m _ => ?_))
  exact o.offdiagonal_pair_symmetric a n m

lemma AnalyticOrbit.double_sum_diagonal_plus_offdiagonal
    (N : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, F n m)
      = (∑ n ∈ Finset.range N, F n n)
        + (∑ n ∈ Finset.range N, ∑ m ∈ (Finset.range N).erase n, F n m) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  exact (Finset.add_sum_erase _ _ hn).symm

lemma AnalyticOrbit.bilinear_sum_decomposition
    {T : UnboundedOperator H} (hsym : T.IsSymmetric)
    {x : H} (o : AnalyticOrbit T x) (a : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        (starRingEnd ℂ (a n) * a m).re *
          (@inner ℂ H _ x (o.seq (n + m))).re)
      = (∑ n ∈ Finset.range N, ‖a n‖ ^ 2 * ‖o.seq n‖ ^ 2)
        + (∑ n ∈ Finset.range N, ∑ m ∈ (Finset.range N).erase n,
            (starRingEnd ℂ (a n) * a m).re *
              (@inner ℂ H _ x (o.seq (n + m))).re) := by
  rw [AnalyticOrbit.double_sum_diagonal_plus_offdiagonal N
        (fun n m => (starRingEnd ℂ (a n) * a m).re *
          (@inner ℂ H _ x (o.seq (n + m))).re)]
  congr 1
  have hbridge : (fun n => (starRingEnd ℂ (a n) * a n).re *
                            (@inner ℂ H _ x (o.seq (n + n))).re)
               = (fun n => (starRingEnd ℂ (a n) * a n).re *
                            (@inner ℂ H _ x (o.seq (2 * n))).re) := by
    funext n; rw [Nat.two_mul]
  rw [show (∑ n ∈ Finset.range N, (starRingEnd ℂ (a n) * a n).re *
              (@inner ℂ H _ x (o.seq (n + n))).re)
        = (∑ n ∈ Finset.range N, (starRingEnd ℂ (a n) * a n).re *
              (@inner ℂ H _ x (o.seq (2 * n))).re) from by
      apply Finset.sum_congr rfl
      intro n _
      rw [Nat.two_mul]]
  exact o.diagonal_partialSum_sum_eq hsym a N

lemma AnalyticOrbit.offdiagonal_eq_lower_plus_upper
    (N : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ n ∈ Finset.range N, ∑ m ∈ (Finset.range N).erase n, F n m)
      = (∑ n ∈ Finset.range N, ∑ m ∈ (Finset.range N).filter (· < n), F n m)
        + (∑ n ∈ Finset.range N, ∑ m ∈ (Finset.range N).filter (n < ·), F n m) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.range N).erase n) (· < n) (F n)]
  congr 1
  ·
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext m
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hmrange⟩, hmn⟩; exact ⟨hmrange, hmn⟩
    · rintro ⟨hmrange, hmn⟩; exact ⟨⟨ne_of_lt hmn, hmrange⟩, hmn⟩
  ·
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext m
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range, not_lt]
    constructor
    · rintro ⟨⟨hmne, hmrange⟩, hnlem⟩
      exact ⟨hmrange, lt_of_le_of_ne hnlem (Ne.symm hmne)⟩
    · rintro ⟨hmrange, hnltm⟩
      exact ⟨⟨(ne_of_lt hnltm).symm, hmrange⟩, le_of_lt hnltm⟩

lemma AnalyticOrbit.sum_strictLower_eq_strictUpper
    (N : ℕ) (F : ℕ → ℕ → ℝ) (hF : ∀ n m, F n m = F m n) :
    (∑ n ∈ Finset.range N, ∑ m ∈ (Finset.range N).filter (· < n), F n m)
      = (∑ n ∈ Finset.range N, ∑ m ∈ (Finset.range N).filter (n < ·), F n m) := by
  rw [Finset.sum_comm' (s := Finset.range N)
        (t := fun n => (Finset.range N).filter (· < n))
        (t' := Finset.range N)
        (s' := fun m => (Finset.range N).filter (m < ·))
        (f := fun n m => F n m)
        (by intro n m; simp only [Finset.mem_filter, Finset.mem_range]; tauto)]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  exact hF b a

lemma AnalyticOrbit.offdiagonal_eq_two_mul_strictUpper
    (N : ℕ) (F : ℕ → ℕ → ℝ) (hF : ∀ n m, F n m = F m n) :
    (∑ n ∈ Finset.range N, ∑ m ∈ (Finset.range N).erase n, F n m)
      = 2 * ∑ n ∈ Finset.range N, ∑ m ∈ (Finset.range N).filter (n < ·), F n m := by
  rw [AnalyticOrbit.offdiagonal_eq_lower_plus_upper N F,
      AnalyticOrbit.sum_strictLower_eq_strictUpper N F hF, two_mul]

lemma AnalyticOrbit.bilinear_sum_halved_decomposition
    {T : UnboundedOperator H} (hsym : T.IsSymmetric)
    {x : H} (o : AnalyticOrbit T x) (a : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        (starRingEnd ℂ (a n) * a m).re *
          (@inner ℂ H _ x (o.seq (n + m))).re)
      = (∑ n ∈ Finset.range N, ‖a n‖ ^ 2 * ‖o.seq n‖ ^ 2)
        + 2 * (∑ n ∈ Finset.range N, ∑ m ∈ (Finset.range N).filter (n < ·),
            (starRingEnd ℂ (a n) * a m).re *
              (@inner ℂ H _ x (o.seq (n + m))).re) := by
  rw [o.bilinear_sum_decomposition hsym a N,
      AnalyticOrbit.offdiagonal_eq_two_mul_strictUpper N
        (fun n m => (starRingEnd ℂ (a n) * a m).re *
          (@inner ℂ H _ x (o.seq (n + m))).re)
        (fun n m => o.offdiagonal_pair_symmetric a n m)]

lemma AnalyticOrbit.norm_sq_sum_smul_seq_eq_halved
    {T : UnboundedOperator H} (hsym : T.IsSymmetric)
    {x : H} (o : AnalyticOrbit T x) (a : ℕ → ℂ) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, a n • o.seq n‖ ^ 2
      = (∑ n ∈ Finset.range N, ‖a n‖ ^ 2 * ‖o.seq n‖ ^ 2)
        + 2 * (∑ n ∈ Finset.range N, ∑ m ∈ (Finset.range N).filter (n < ·),
            (starRingEnd ℂ (a n) * a m).re *
              (@inner ℂ H _ x (o.seq (n + m))).re) := by
  rw [o.norm_sq_sum_smul_seq_eq_real hsym a N,
      o.bilinear_sum_halved_decomposition hsym a N]

lemma AnalyticOrbit.expCoeff_conj_mul (t : ℝ) (n m : ℕ) :
    starRingEnd ℂ ((Complex.I * (t : ℂ)) ^ n / (Nat.factorial n : ℂ)) *
        ((Complex.I * (t : ℂ)) ^ m / (Nat.factorial m : ℂ))
      = (-1 : ℂ) ^ n * (Complex.I * (t : ℂ)) ^ (n + m) /
          ((Nat.factorial n : ℂ) * (Nat.factorial m : ℂ)) := by
  rw [map_div₀, map_pow, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast,
      show (-Complex.I) * (t : ℂ) = (-1) * (Complex.I * (t : ℂ)) from by ring,
      mul_pow, div_mul_div_comm, pow_add]
  ring

lemma AnalyticOrbit.expCoeff_conj_mul_re (t : ℝ) (n m : ℕ) :
    (starRingEnd ℂ ((Complex.I * (t : ℂ)) ^ n / (Nat.factorial n : ℂ)) *
        ((Complex.I * (t : ℂ)) ^ m / (Nat.factorial m : ℂ))).re
      = ((-1 : ℝ) ^ n * t ^ (n + m) /
          ((Nat.factorial n : ℝ) * (Nat.factorial m : ℝ))) *
        (Complex.I ^ (n + m)).re := by
  rw [AnalyticOrbit.expCoeff_conj_mul t n m,
      show (-1 : ℂ) ^ n * (Complex.I * (t : ℂ)) ^ (n + m) /
            ((Nat.factorial n : ℂ) * (Nat.factorial m : ℂ))
        = (((-1 : ℝ) ^ n * t ^ (n + m) /
            ((Nat.factorial n : ℝ) * (Nat.factorial m : ℝ)) : ℝ) : ℂ) *
            Complex.I ^ (n + m)
        from by push_cast; ring,
      Complex.re_ofReal_mul]

lemma AnalyticOrbit.alternating_inv_factorial_sum_eq_zero (k : ℕ) (hk : k ≠ 0) :
    ∑ n ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ n / ((Nat.factorial n : ℝ) * (Nat.factorial (k - n) : ℝ)) = 0 := by
  have hk_fact : (Nat.factorial k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hterm : ∀ n ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ n / ((Nat.factorial n : ℝ) * (Nat.factorial (k - n) : ℝ))
        = (-1 : ℝ) ^ n * (Nat.choose k n : ℝ) / (Nat.factorial k : ℝ) := by
    intro n hn
    have hnk : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hC : (Nat.choose k n : ℝ) * ((Nat.factorial n : ℝ) * (Nat.factorial (k - n) : ℝ))
              = (Nat.factorial k : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial hnk
      have h' : ((Nat.choose k n * Nat.factorial n * Nat.factorial (k - n) : ℕ) : ℝ)
                = ((Nat.factorial k : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at h'
      linarith [h']
    have hn0 : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hkn0 : (Nat.factorial (k - n) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [div_eq_div_iff (mul_ne_zero hn0 hkn0) hk_fact, ← hC]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, div_eq_zero_iff]
  left
  have hZ : (∑ n ∈ Finset.range (k + 1), ((-1) ^ n * (Nat.choose k n : ℤ))) = 0 :=
    Int.alternating_sum_range_choose_of_ne hk
  calc ∑ n ∈ Finset.range (k + 1), (-1 : ℝ) ^ n * (Nat.choose k n : ℝ)
      = ∑ n ∈ Finset.range (k + 1), (((-1) ^ n * (Nat.choose k n : ℤ) : ℤ) : ℝ) := by
        refine Finset.sum_congr rfl (fun n _ => ?_); push_cast; ring
    _ = (((∑ n ∈ Finset.range (k + 1), ((-1) ^ n * (Nat.choose k n : ℤ)) : ℤ) : ℤ) : ℝ) := by
        rw [Int.cast_sum]
    _ = 0 := by rw [hZ]; simp

lemma AnalyticOrbit.expCoeff_antidiagonal_sum_eq_zero (t : ℝ) (k : ℕ) (hk : k ≠ 0) :
    ∑ n ∈ Finset.range (k + 1),
        starRingEnd ℂ ((Complex.I * (t : ℂ)) ^ n / (Nat.factorial n : ℂ)) *
          ((Complex.I * (t : ℂ)) ^ (k - n) / (Nat.factorial (k - n) : ℂ)) = 0 := by
  have hsum : ∑ n ∈ Finset.range (k + 1),
        starRingEnd ℂ ((Complex.I * (t : ℂ)) ^ n / (Nat.factorial n : ℂ)) *
          ((Complex.I * (t : ℂ)) ^ (k - n) / (Nat.factorial (k - n) : ℂ))
        = (Complex.I * (t : ℂ)) ^ k *
            ∑ n ∈ Finset.range (k + 1),
              (-1 : ℂ) ^ n / ((Nat.factorial n : ℂ) * (Nat.factorial (k - n) : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hnk : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [AnalyticOrbit.expCoeff_conj_mul t n (k - n), Nat.add_sub_cancel' hnk]
    ring
  have hcast : (∑ n ∈ Finset.range (k + 1),
        (-1 : ℂ) ^ n / ((Nat.factorial n : ℂ) * (Nat.factorial (k - n) : ℂ)))
      = ((∑ n ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ n / ((Nat.factorial n : ℝ) * (Nat.factorial (k - n) : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    push_cast; ring
  rw [hsum, hcast, AnalyticOrbit.alternating_inv_factorial_sum_eq_zero k hk,
      Complex.ofReal_zero, mul_zero]

lemma AnalyticOrbit.expCoeff_antidiagonal_sum (t : ℝ) (k : ℕ) :
    ∑ n ∈ Finset.range (k + 1),
        starRingEnd ℂ ((Complex.I * (t : ℂ)) ^ n / (Nat.factorial n : ℂ)) *
          ((Complex.I * (t : ℂ)) ^ (k - n) / (Nat.factorial (k - n) : ℂ))
      = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [Finset.sum_range_one]
  · rw [if_neg hk]
    exact AnalyticOrbit.expCoeff_antidiagonal_sum_eq_zero t k hk

lemma AnalyticOrbit.norm_expCoeff (t : ℝ) (n : ℕ) :
    ‖(Complex.I * (t : ℂ)) ^ n / (Nat.factorial n : ℂ)‖
      = |t| ^ n / (Nat.factorial n : ℝ) := by
  rw [norm_div, norm_pow, RCLike.norm_natCast, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]

lemma AnalyticOrbit.expCoeff_natAntidiagonal_sum (t : ℝ) (k : ℕ) :
    ∑ p ∈ Finset.antidiagonal k,
        starRingEnd ℂ ((Complex.I * (t : ℂ)) ^ p.1 / (Nat.factorial p.1 : ℂ)) *
          ((Complex.I * (t : ℂ)) ^ p.2 / (Nat.factorial p.2 : ℂ))
      = if k = 0 then 1 else 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
        (fun p : ℕ × ℕ =>
          starRingEnd ℂ ((Complex.I * (t : ℂ)) ^ p.1 / (Nat.factorial p.1 : ℂ)) *
            ((Complex.I * (t : ℂ)) ^ p.2 / (Nat.factorial p.2 : ℂ))) k]
  exact AnalyticOrbit.expCoeff_antidiagonal_sum t k

lemma AnalyticOrbit.summable_unitary_smul
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    (s : ℝ) (hs : |s| < o.radius) :
    Summable (fun n : ℕ =>
      ((Complex.I * (s : ℂ)) ^ n / (Nat.factorial n : ℂ)) • o.seq n) := by
  refine o.summable_complex_smul (Complex.I * (s : ℂ)) ?_
  rwa [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

lemma AnalyticOrbit.inner_x_tsum {x : H} {g : ℕ → H} (hg : Summable g) :
    @inner ℂ H _ x (∑' n, g n) = ∑' n, @inner ℂ H _ x (g n) := by
  have h := hg.hasSum.mapL (innerSL ℂ x)
  rw [← innerSL_apply_apply (𝕜 := ℂ) x (∑' n, g n), ← h.tsum_eq]
  simp only [innerSL_apply_apply]

lemma AnalyticOrbit.inner_tsum_x {x : H} {g : ℕ → H} (hg : Summable g) :
    @inner ℂ H _ (∑' n, g n) x = ∑' n, @inner ℂ H _ (g n) x := by
  rw [← inner_conj_symm (∑' n, g n) x, inner_x_tsum hg, Complex.conj_tsum]
  simp only [inner_conj_symm]

lemma AnalyticOrbit.inner_tsum_tsum {g : ℕ → H} (hg : Summable g) :
    @inner ℂ H _ (∑' n, g n) (∑' m, g m)
      = ∑' n, ∑' m, @inner ℂ H _ (g n) (g m) := by
  rw [inner_tsum_x hg]
  exact tsum_congr (fun n => inner_x_tsum hg)

lemma AnalyticOrbit.inner_smul_seq_smul_seq
    {T : UnboundedOperator H} (hsym : T.IsSymmetric)
    {x : H} (o : AnalyticOrbit T x) (a : ℕ → ℂ) (n m : ℕ) :
    @inner ℂ H _ (a n • o.seq n) (a m • o.seq m)
      = starRingEnd ℂ (a n) * a m * @inner ℂ H _ x (o.seq (n + m)) := by
  rw [inner_smul_left, inner_smul_right, o.inner_seq_shift hsym n m]
  ring

lemma AnalyticOrbit.summable_norm_unitary_smul
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    (s : ℝ) (hs : |s| < o.radius) :
    Summable (fun n : ℕ =>
      ‖((Complex.I * (s : ℂ)) ^ n / (Nat.factorial n : ℂ)) • o.seq n‖) := by
  have h_norm_eq :
      (fun n : ℕ => ‖((Complex.I * (s : ℂ)) ^ n / (Nat.factorial n : ℂ)) • o.seq n‖)
        = (fun n : ℕ => ‖o.seq n‖ * |s| ^ n / (Nat.factorial n : ℝ)) := by
    funext n
    rw [norm_smul, norm_div, norm_pow, RCLike.norm_natCast, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_eq_abs]
    ring
  rw [h_norm_eq]
  exact o.summable_at_smaller_radius (abs_nonneg s) hs.le

lemma AnalyticOrbit.summable_inner_orbit_prod {g : ℕ → H}
    (hg : Summable (fun n : ℕ => ‖g n‖)) :
    Summable (fun p : ℕ × ℕ => @inner ℂ H _ (g p.1) (g p.2)) := by
  refine Summable.of_norm_bounded
    (hg.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)) ?_
  intro p
  exact norm_inner_le_norm (g p.1) (g p.2)

lemma tsum_tsum_eq_tsum_sum_antidiagonal_complex {F : ℕ × ℕ → ℂ} (hF : Summable F) :
    ∑' n : ℕ, ∑' m : ℕ, F (n, m) = ∑' k : ℕ, ∑ p ∈ Finset.antidiagonal k, F p := by
  rw [← hF.tsum_prod, ← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq F]
  have hsig : Summable
      (fun q : Σ k : ℕ, Finset.antidiagonal k => F (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd q)) :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hF
  rw [hsig.tsum_sigma]
  refine tsum_congr fun k => ?_
  rw [tsum_fintype]
  exact Finset.sum_attach (Finset.antidiagonal k) (fun p => F p)

lemma AnalyticOrbit.inner_self_expOrbit_unitary
    {T : UnboundedOperator H} (hsym : T.IsSymmetric)
    {x : H} (o : AnalyticOrbit T x) (s : ℝ) (hs : |s| < o.radius) :
    @inner ℂ H _ (o.expOrbit (Complex.I * (s : ℂ))) (o.expOrbit (Complex.I * (s : ℂ)))
      = @inner ℂ H _ x x := by
  have hgsum : Summable (fun n : ℕ =>
      ((Complex.I * (s : ℂ)) ^ n / (Nat.factorial n : ℂ)) • o.seq n) :=
    o.summable_unitary_smul s hs
  have hgnorm : Summable (fun n : ℕ =>
      ‖((Complex.I * (s : ℂ)) ^ n / (Nat.factorial n : ℂ)) • o.seq n‖) :=
    o.summable_norm_unitary_smul s hs
  rw [show o.expOrbit (Complex.I * (s : ℂ))
        = ∑' n : ℕ, ((Complex.I * (s : ℂ)) ^ n / (Nat.factorial n : ℂ)) • o.seq n from rfl,
      inner_tsum_tsum hgsum,
      tsum_tsum_eq_tsum_sum_antidiagonal_complex
        (F := fun p : ℕ × ℕ => @inner ℂ H _
          (((Complex.I * (s : ℂ)) ^ p.1 / (Nat.factorial p.1 : ℂ)) • o.seq p.1)
          (((Complex.I * (s : ℂ)) ^ p.2 / (Nat.factorial p.2 : ℂ)) • o.seq p.2))
        (AnalyticOrbit.summable_inner_orbit_prod hgnorm)]
  have hterm : ∀ k : ℕ,
      (∑ p ∈ Finset.antidiagonal k, @inner ℂ H _
          (((Complex.I * (s : ℂ)) ^ p.1 / (Nat.factorial p.1 : ℂ)) • o.seq p.1)
          (((Complex.I * (s : ℂ)) ^ p.2 / (Nat.factorial p.2 : ℂ)) • o.seq p.2))
        = (if k = 0 then (1 : ℂ) else 0) * @inner ℂ H _ x (o.seq k) := by
    intro k
    rw [← AnalyticOrbit.expCoeff_natAntidiagonal_sum s k, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hpk : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
    rw [o.inner_smul_seq_smul_seq hsym
          (fun n => (Complex.I * (s : ℂ)) ^ n / (Nat.factorial n : ℂ)) p.1 p.2, hpk]
  rw [tsum_congr hterm, tsum_eq_single 0 (fun k hk => by rw [if_neg hk, zero_mul])]
  simp [o.seq_zero]

lemma AnalyticOrbit.norm_expOrbit_unitary
    {T : UnboundedOperator H} (hsym : T.IsSymmetric)
    {x : H} (o : AnalyticOrbit T x) (s : ℝ) (hs : |s| < o.radius) :
    ‖o.expOrbit (Complex.I * (s : ℂ))‖ = ‖x‖ := by
  have hsq : ‖o.expOrbit (Complex.I * (s : ℂ))‖ ^ 2 = ‖x‖ ^ 2 := by
    have h := o.inner_self_expOrbit_unitary hsym s hs
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (o.expOrbit (Complex.I * (s : ℂ))),
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x] at h
    exact_mod_cast h
  calc ‖o.expOrbit (Complex.I * (s : ℂ))‖
      = Real.sqrt (‖o.expOrbit (Complex.I * (s : ℂ))‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (‖x‖ ^ 2) := by rw [hsq]
    _ = ‖x‖ := Real.sqrt_sq (norm_nonneg _)

lemma AnalyticOrbit.expOrbit_unitary_ne_zero
    {T : UnboundedOperator H} (hsym : T.IsSymmetric)
    {x : H} (o : AnalyticOrbit T x) (hx : x ≠ 0) (s : ℝ) (hs : |s| < o.radius) :
    o.expOrbit (Complex.I * (s : ℂ)) ≠ 0 := by
  intro h
  have h2 := o.norm_expOrbit_unitary hsym s hs
  rw [h, norm_zero] at h2
  exact hx (norm_eq_zero.mp h2.symm)

lemma AnalyticOrbit.continuousAt_unitary_orbit
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    (s₀ : ℝ) (hs₀ : |s₀| < o.radius) :
    ContinuousAt (fun s : ℝ => o.expOrbit (Complex.I * (s : ℂ))) s₀ := by
  have hcomp : ContinuousAt (fun s : ℝ => Complex.I * (s : ℂ)) s₀ :=
    (continuous_const.mul Complex.continuous_ofReal).continuousAt
  have hnorm : ‖Complex.I * (s₀ : ℂ)‖ < o.radius := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hs₀
  have hg : ContinuousAt o.expOrbit (Complex.I * (s₀ : ℂ)) := o.continuousAt_expOrbit hnorm
  exact hg.tendsto.comp hcomp.tendsto

@[simp] lemma AnalyticOrbit.expOrbit_unitary_zero
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x) :
    o.expOrbit (Complex.I * ((0 : ℝ) : ℂ)) = x := by
  simp

lemma AnalyticOrbit.inner_x_expOrbit_unitary
    {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x)
    (s : ℝ) (hs : |s| < o.radius) :
    @inner ℂ H _ x (o.expOrbit (Complex.I * (s : ℂ)))
      = ∑' n : ℕ,
          ((Complex.I * (s : ℂ)) ^ n / (Nat.factorial n : ℂ)) * @inner ℂ H _ x (o.seq n) := by
  rw [show o.expOrbit (Complex.I * (s : ℂ))
        = ∑' n : ℕ, ((Complex.I * (s : ℂ)) ^ n / (Nat.factorial n : ℂ)) • o.seq n from rfl,
      inner_x_tsum (o.summable_unitary_smul s hs)]
  refine tsum_congr fun n => ?_
  rw [inner_smul_right]

lemma closedOp_mem_graph_of_seq_tendsto
    {T : UnboundedOperator H} (hT : T.IsClosed)
    {x : ℕ → T.domain} {v w : H}
    (hv : Filter.Tendsto (fun n => (↑(x n) : H)) Filter.atTop (nhds v))
    (hw : Filter.Tendsto (fun n => T.toFun (x n)) Filter.atTop (nhds w)) :
    (v, w) ∈ (T.graph : Set (H × H)) :=
  IsClosed.mem_of_tendsto hT (hv.prodMk_nhds hw)
    (Filter.Eventually.of_forall (fun n => ⟨x n, rfl⟩))

lemma AnalyticOrbit.expOrbit_mem_graph_shift
    {T : UnboundedOperator H} (hTc : T.IsClosed) {x : H} (o : AnalyticOrbit T x)
    (t : ℂ) (ht : ‖t‖ < o.radius) (hts : ‖t‖ < (o.shift).radius) :
    (o.expOrbit t, (o.shift).expOrbit t) ∈ (T.graph : Set (H × H)) := by
  have hmem : ∀ N, (∑ n ∈ Finset.range N, (t ^ n / (Nat.factorial n : ℂ)) • o.seq n) ∈ T.domain :=
    fun N => Submodule.sum_mem _ (fun n _ => T.domain.smul_mem _ (o.seq_in_domain n))
  set xN : ℕ → T.domain :=
    fun N => ⟨∑ n ∈ Finset.range N, (t ^ n / (Nat.factorial n : ℂ)) • o.seq n, hmem N⟩ with hxN
  have hv : Filter.Tendsto (fun N => (↑(xN N) : H)) Filter.atTop (nhds (o.expOrbit t)) :=
    (o.hasSum_expOrbit t ht).tendsto_sum_nat
  have hTeq : ∀ N, T.toFun (xN N)
      = ∑ n ∈ Finset.range N, (t ^ n / (Nat.factorial n : ℂ)) • (o.shift).seq n := by
    intro N
    have hsplit : xN N = ∑ n ∈ Finset.range N,
        (t ^ n / (Nat.factorial n : ℂ)) • (⟨o.seq n, o.seq_in_domain n⟩ : T.domain) := by
      apply Subtype.ext
      simp only [hxN, Submodule.coe_sum, Submodule.coe_smul]
    rw [hsplit, map_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [map_smul, AnalyticOrbit.shift_seq]
    congr 1
    exact o.seq_step n
  have hw : Filter.Tendsto (fun N => T.toFun (xN N)) Filter.atTop (nhds ((o.shift).expOrbit t)) := by
    rw [show (fun N => T.toFun (xN N))
          = (fun N => ∑ n ∈ Finset.range N, (t ^ n / (Nat.factorial n : ℂ)) • (o.shift).seq n)
        from funext hTeq]
    exact ((o.shift).hasSum_expOrbit t hts).tendsto_sum_nat
  exact closedOp_mem_graph_of_seq_tendsto hTc hv hw

lemma AnalyticOrbit.hasDerivAt_expOrbit_eq_T
    {T : UnboundedOperator H} (hTc : T.IsClosed) {x : H} (o : AnalyticOrbit T x)
    (t : ℂ) (ht : ‖t‖ < o.radius / 2) :
    ∃ (hmem : o.expOrbit t ∈ T.domain),
      HasDerivAt o.expOrbit (T.toFun ⟨o.expOrbit t, hmem⟩) t := by
  have ht_rad : ‖t‖ < o.radius := ht.trans (half_lt_self o.radius_pos)
  have ht_shift : ‖t‖ < (o.shift).radius := by rw [AnalyticOrbit.shift_radius]; exact ht
  obtain ⟨z, hz⟩ := o.expOrbit_mem_graph_shift hTc t ht_rad ht_shift
  have hzfst : (↑z : H) = o.expOrbit t := congrArg Prod.fst hz
  have hzsnd : T.toFun z = (o.shift).expOrbit t := congrArg Prod.snd hz
  refine ⟨hzfst ▸ z.2, ?_⟩
  have hzeq : (⟨o.expOrbit t, hzfst ▸ z.2⟩ : T.domain) = z := Subtype.ext hzfst.symm
  rw [hzeq, hzsnd]
  exact o.hasDerivAt_expOrbit_general t ht

lemma expCoeff_add_antidiagonal (s t : ℂ) (n : ℕ) :
    (s + t) ^ n / (Nat.factorial n : ℂ)
      = ∑ p ∈ Finset.antidiagonal n,
          (s ^ p.1 / (Nat.factorial p.1 : ℂ)) * (t ^ p.2 / (Nat.factorial p.2 : ℂ)) := by
  rw [(Commute.all s t).add_pow' n, Finset.sum_div]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hpn : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
  have hp1n : p.1 ≤ n := hpn ▸ Nat.le_add_right p.1 p.2
  have hsub : n - p.1 = p.2 := by omega
  have hfact : (Nat.choose n p.1 : ℂ) * (Nat.factorial p.1 : ℂ) * (Nat.factorial p.2 : ℂ)
      = (Nat.factorial n : ℂ) := by
    have h := Nat.choose_mul_factorial_mul_factorial hp1n
    rw [hsub] at h
    have hc : ((Nat.choose n p.1 * Nat.factorial p.1 * Nat.factorial p.2 : ℕ) : ℂ)
        = ((Nat.factorial n : ℕ) : ℂ) := by exact_mod_cast h
    push_cast at hc
    linear_combination hc
  have h10 : (Nat.factorial p.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p.1)
  have h20 : (Nat.factorial p.2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p.2)
  have hn0 : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [nsmul_eq_mul]
  field_simp
  linear_combination (s ^ p.1 * t ^ p.2) * hfact

lemma tsum_tsum_eq_tsum_sum_antidiagonal_vec {F : ℕ × ℕ → H} (hF : Summable F) :
    ∑' n : ℕ, ∑' m : ℕ, F (n, m) = ∑' k : ℕ, ∑ p ∈ Finset.antidiagonal k, F p := by
  rw [← hF.tsum_prod, ← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq F]
  have hsig : Summable
      (fun q : Σ k : ℕ, Finset.antidiagonal k => F (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd q)) :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hF
  rw [hsig.tsum_sigma]
  refine tsum_congr fun k => ?_
  rw [tsum_fintype]
  exact Finset.sum_attach (Finset.antidiagonal k) (fun p => F p)

lemma expCoeff_add_antidiagonal_real (a b : ℝ) (n : ℕ) :
    (a + b) ^ n / (Nat.factorial n : ℝ)
      = ∑ p ∈ Finset.antidiagonal n,
          (a ^ p.1 / (Nat.factorial p.1 : ℝ)) * (b ^ p.2 / (Nat.factorial p.2 : ℝ)) := by
  rw [(Commute.all a b).add_pow' n, Finset.sum_div]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hpn : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
  have hp1n : p.1 ≤ n := hpn ▸ Nat.le_add_right p.1 p.2
  have hsub : n - p.1 = p.2 := by omega
  have hfact : (Nat.choose n p.1 : ℝ) * (Nat.factorial p.1 : ℝ) * (Nat.factorial p.2 : ℝ)
      = (Nat.factorial n : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial hp1n
    rw [hsub] at h
    have hc : ((Nat.choose n p.1 * Nat.factorial p.1 * Nat.factorial p.2 : ℕ) : ℝ)
        = ((Nat.factorial n : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hc
    linear_combination hc
  have h10 : (Nat.factorial p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p.1)
  have h20 : (Nat.factorial p.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p.2)
  have hn0 : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [nsmul_eq_mul]
  field_simp
  linear_combination (a ^ p.1 * b ^ p.2) * hfact

lemma AnalyticOrbit.summable_norm_pair_orbit {T : UnboundedOperator H} {x : H}
    (o : AnalyticOrbit T x) (s t : ℂ) (hst : ‖s‖ + ‖t‖ < o.radius) :
    Summable (fun p : ℕ × ℕ =>
      ‖((s ^ p.1 / (Nat.factorial p.1 : ℂ)) * (t ^ p.2 / (Nat.factorial p.2 : ℂ)))
        • o.seq (p.1 + p.2)‖) := by
  have hrw : (fun p : ℕ × ℕ =>
        ‖((s ^ p.1 / (Nat.factorial p.1 : ℂ)) * (t ^ p.2 / (Nat.factorial p.2 : ℂ)))
          • o.seq (p.1 + p.2)‖)
      = (fun p : ℕ × ℕ =>
          ‖s‖ ^ p.1 / (Nat.factorial p.1 : ℝ) * (‖t‖ ^ p.2 / (Nat.factorial p.2 : ℝ))
            * ‖o.seq (p.1 + p.2)‖) := by
    funext p
    rw [norm_smul, norm_mul, norm_div, norm_div, norm_pow, norm_pow,
      RCLike.norm_natCast, RCLike.norm_natCast]
  rw [hrw]
  set g : ℕ × ℕ → ℝ := fun p =>
    ‖s‖ ^ p.1 / (Nat.factorial p.1 : ℝ) * (‖t‖ ^ p.2 / (Nat.factorial p.2 : ℝ))
      * ‖o.seq (p.1 + p.2)‖ with hg
  refine Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mp ?_
  change Summable (fun q : (Σ n : ℕ, Finset.antidiagonal n) =>
    g (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd q))
  set G : (Σ n : ℕ, Finset.antidiagonal n) → ℝ :=
    fun q => g (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd q) with hGdef
  have hGnonneg : ∀ q, 0 ≤ G q := by
    intro q
    rw [hGdef, hg]
    positivity
  rw [summable_sigma_of_nonneg hGnonneg]
  refine ⟨fun n => Summable.of_finite, ?_⟩
  have houter : ∀ n : ℕ, (∑' p : Finset.antidiagonal n, G ⟨n, p⟩)
      = ‖o.seq n‖ * (‖s‖ + ‖t‖) ^ n / (Nat.factorial n : ℝ) := by
    intro n
    have htsum_eq : (∑' p : Finset.antidiagonal n, G ⟨n, p⟩)
        = ∑ p ∈ Finset.antidiagonal n, g p := by
      rw [tsum_fintype]
      exact Finset.sum_attach (Finset.antidiagonal n) (fun p => g p)
    rw [htsum_eq]
    have hrw2 : (∑ p ∈ Finset.antidiagonal n, g p)
        = ‖o.seq n‖ * ∑ p ∈ Finset.antidiagonal n,
            (‖s‖ ^ p.1 / (Nat.factorial p.1 : ℝ) * (‖t‖ ^ p.2 / (Nat.factorial p.2 : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p hp => ?_)
      have hpn : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
      rw [hg]
      simp only [hpn]
      ring
    rw [hrw2, ← expCoeff_add_antidiagonal_real ‖s‖ ‖t‖ n]
    ring
  rw [funext houter]
  exact o.summable_at_smaller_radius
    (r := ‖s‖ + ‖t‖) (add_nonneg (norm_nonneg s) (norm_nonneg t)) hst.le

lemma AnalyticOrbit.expOrbit_add_param_pair {T : UnboundedOperator H} {x : H}
    (o : AnalyticOrbit T x) (s t : ℂ) (hst : ‖s‖ + ‖t‖ < o.radius) :
    o.expOrbit (s + t)
      = ∑' p : ℕ × ℕ, ((s ^ p.1 / (Nat.factorial p.1 : ℂ)) * (t ^ p.2 / (Nat.factorial p.2 : ℂ)))
          • o.seq (p.1 + p.2) := by
  set F : ℕ × ℕ → H := fun p =>
    ((s ^ p.1 / (Nat.factorial p.1 : ℂ)) * (t ^ p.2 / (Nat.factorial p.2 : ℂ)))
      • o.seq (p.1 + p.2) with hF
  have hFsum : Summable F := (o.summable_norm_pair_orbit s t hst).of_norm
  rw [hFsum.tsum_prod, tsum_tsum_eq_tsum_sum_antidiagonal_vec hFsum]
  have hterm : ∀ k : ℕ, (∑ p ∈ Finset.antidiagonal k, F p)
      = ((s + t) ^ k / (Nat.factorial k : ℂ)) • o.seq k := by
    intro k
    have hstep : (∑ p ∈ Finset.antidiagonal k, F p)
        = ∑ p ∈ Finset.antidiagonal k,
            ((s ^ p.1 / (Nat.factorial p.1 : ℂ)) * (t ^ p.2 / (Nat.factorial p.2 : ℂ)))
              • o.seq k := by
      refine Finset.sum_congr rfl (fun p hp => ?_)
      have hpk : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
      simp only [hF, hpk]
    rw [hstep, ← Finset.sum_smul, ← expCoeff_add_antidiagonal s t k]
  rw [tsum_congr hterm]
  rfl

lemma AnalyticOrbit.expOrbit_add_param {T : UnboundedOperator H} {x : H}
    (o : AnalyticOrbit T x) (s t : ℂ) (hst : ‖s‖ + ‖t‖ < o.radius) :
    o.expOrbit (s + t) = ∑' k : ℕ, (s ^ k / (Nat.factorial k : ℂ)) • o.kthExpOrbit k t := by
  set F : ℕ × ℕ → H := fun p =>
    ((s ^ p.1 / (Nat.factorial p.1 : ℂ)) * (t ^ p.2 / (Nat.factorial p.2 : ℂ)))
      • o.seq (p.1 + p.2) with hF
  have hFsum : Summable F := (o.summable_norm_pair_orbit s t hst).of_norm
  rw [o.expOrbit_add_param_pair s t hst, hFsum.tsum_prod]
  refine tsum_congr (fun k => ?_)
  obtain ⟨y, ok, hk_eq, _, hk_seq⟩ := o.exists_kth_shift_strong k
  have hinner : ∀ m : ℕ, F (k, m)
      = (s ^ k / (Nat.factorial k : ℂ)) • ((t ^ m / (Nat.factorial m : ℂ)) • ok.seq m) := by
    intro m
    rw [hF]
    simp only
    rw [mul_smul, hk_seq m, Nat.add_comm m k]
  rw [tsum_congr hinner, tsum_const_smul'']
  rw [show (∑' m : ℕ, (t ^ m / (Nat.factorial m : ℂ)) • ok.seq m) = ok.expOrbit t from rfl,
    ← hk_eq]

lemma candidateU_LinearMap_norm_imag_eq
    {T : UnboundedOperator H} (hsym : T.IsSymmetric) {R : ℝ} (hR : 0 < R)
    (s : ℝ) (hsR : ‖Complex.I * (s : ℂ)‖ < R)
    {x : H} (hx : x ∈ uniformAnalyticSubmodule T R hR) :
    ‖AnalyticVector.candidateU_LinearMap hR (Complex.I * (s : ℂ)) hsR ⟨x, hx⟩‖ = ‖x‖ := by
  have hex : ∃ o : AnalyticOrbit T x, R ≤ o.radius := hx
  obtain ⟨o, hoR⟩ := hex
  rw [AnalyticVector.candidateU_LinearMap_eq_expOrbit hR (Complex.I * (s : ℂ)) hsR hx o]
  have habs : ‖Complex.I * (s : ℂ)‖ = |s| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hsrad : |s| < o.radius := by rw [habs] at hsR; exact lt_of_lt_of_le hsR hoR
  exact o.norm_expOrbit_unitary hsym s hsrad

noncomputable def candidateU_LinearIsometry_imag
    {T : UnboundedOperator H} (hsym : T.IsSymmetric) {R : ℝ} (hR : 0 < R)
    (s : ℝ) (hsR : ‖Complex.I * (s : ℂ)‖ < R) :
    uniformAnalyticSubmodule T R hR →ₗᵢ[ℂ] H where
  toLinearMap := AnalyticVector.candidateU_LinearMap hR (Complex.I * (s : ℂ)) hsR
  norm_map' := fun v => by
    obtain ⟨x, hx⟩ := v
    exact candidateU_LinearMap_norm_imag_eq hsym hR s hsR hx

noncomputable def candidateU_pmapAt (T : UnboundedOperator H) (t : ℂ) {R : ℝ}
    (hR : 0 < R) (htR : ‖t‖ < R) : H →ₗ.[ℂ] H :=
  ⟨uniformAnalyticSubmodule T R hR, AnalyticVector.candidateU_LinearMap hR t htR⟩

@[simp] lemma candidateU_pmapAt_domain (T : UnboundedOperator H) (t : ℂ) {R : ℝ}
    (hR : 0 < R) (htR : ‖t‖ < R) :
    (candidateU_pmapAt T t hR htR).domain = uniformAnalyticSubmodule T R hR := rfl

def candidateU_pmapFamily (T : UnboundedOperator H) (t : ℂ) : Set (H →ₗ.[ℂ] H) :=
  { f | ∃ (R : ℝ) (hR : 0 < R) (htR : ‖t‖ < R), f = candidateU_pmapAt T t hR htR }

lemma candidateU_pmapFamily_nonempty (T : UnboundedOperator H) (t : ℂ) :
    (candidateU_pmapFamily T t).Nonempty := by
  have hR : (0 : ℝ) < ‖t‖ + 1 := by positivity
  have htR : ‖t‖ < ‖t‖ + 1 := by linarith
  exact ⟨candidateU_pmapAt T t hR htR, ‖t‖ + 1, hR, htR, rfl⟩

lemma candidateU_pmapFamily_directedOn (T : UnboundedOperator H) (t : ℂ) :
    DirectedOn (· ≤ ·) (candidateU_pmapFamily T t) := by
  rintro f ⟨R₁, hR₁, htR₁, rfl⟩ g ⟨R₂, hR₂, htR₂, rfl⟩
  refine ⟨candidateU_pmapAt T t (lt_min hR₁ hR₂) (lt_min htR₁ htR₂),
    ⟨min R₁ R₂, lt_min hR₁ hR₂, lt_min htR₁ htR₂, rfl⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact uniformAnalyticSubmodule_le_of_le hR₁ (lt_min hR₁ hR₂) (min_le_left R₁ R₂)
  · rintro ⟨xv, hxv⟩ ⟨yv, hyv⟩ (hxy : xv = yv)
    subst hxy
    rfl
  · exact uniformAnalyticSubmodule_le_of_le hR₂ (lt_min hR₁ hR₂) (min_le_right R₁ R₂)
  · rintro ⟨xv, hxv⟩ ⟨yv, hyv⟩ (hxy : xv = yv)
    subst hxy
    rfl

noncomputable def candidateU_global (T : UnboundedOperator H) (t : ℂ) : H →ₗ.[ℂ] H :=
  LinearPMap.sSup (candidateU_pmapFamily T t) (candidateU_pmapFamily_directedOn T t)

lemma candidateU_global_domain (T : UnboundedOperator H) (t : ℂ) :
    (candidateU_global T t).domain
      = sSup (LinearPMap.domain '' candidateU_pmapFamily T t) :=
  LinearPMap.domain_sSup _

lemma mem_domain_candidateU_global (T : UnboundedOperator H) (t : ℂ) {x : H} :
    x ∈ (candidateU_global T t).domain
      ↔ ∃ (R : ℝ) (hR : 0 < R) (_htR : ‖t‖ < R),
          x ∈ uniformAnalyticSubmodule T R hR := by
  rw [candidateU_global,
    LinearPMap.mem_domain_sSup_iff (candidateU_pmapFamily_nonempty T t)
      (candidateU_pmapFamily_directedOn T t)]
  constructor
  · rintro ⟨f, ⟨R, hR, htR, rfl⟩, hxf⟩
    exact ⟨R, hR, htR, hxf⟩
  · rintro ⟨R, hR, htR, hx⟩
    exact ⟨candidateU_pmapAt T t hR htR, ⟨R, hR, htR, rfl⟩, hx⟩

lemma candidateU_global_apply (T : UnboundedOperator H) (t : ℂ) {R : ℝ}
    (hR : 0 < R) (htR : ‖t‖ < R) {x : H} (hx : x ∈ uniformAnalyticSubmodule T R hR)
    (hxg : x ∈ (candidateU_global T t).domain) :
    candidateU_global T t ⟨x, hxg⟩
      = AnalyticVector.candidateU_LinearMap hR t htR ⟨x, hx⟩ := by
  have hl : candidateU_pmapAt T t hR htR ∈ candidateU_pmapFamily T t := ⟨R, hR, htR, rfl⟩
  exact LinearPMap.sSup_apply (candidateU_pmapFamily_directedOn T t) hl ⟨x, hx⟩

lemma candidateU_global_norm_imag_eq (T : UnboundedOperator H) (hsym : T.IsSymmetric)
    (s : ℝ) {x : H} (hxg : x ∈ (candidateU_global T (Complex.I * (s : ℂ))).domain) :
    ‖candidateU_global T (Complex.I * (s : ℂ)) ⟨x, hxg⟩‖ = ‖x‖ := by
  obtain ⟨R, hR, htR, hx⟩ :=
    (mem_domain_candidateU_global T (Complex.I * (s : ℂ))).mp hxg
  rw [candidateU_global_apply T (Complex.I * (s : ℂ)) hR htR hx hxg]
  exact candidateU_LinearMap_norm_imag_eq hsym hR s htR hx

noncomputable def candidateU_global_LinearIsometry_imag (T : UnboundedOperator H)
    (hsym : T.IsSymmetric) (s : ℝ) :
    (candidateU_global T (Complex.I * (s : ℂ))).domain →ₗᵢ[ℂ] H where
  toLinearMap := (candidateU_global T (Complex.I * (s : ℂ))).toFun
  norm_map' := fun v => candidateU_global_norm_imag_eq T hsym s v.property

theorem candidateU_global_extends_to_isometry (T : UnboundedOperator H)
    (hsym : T.IsSymmetric) (s : ℝ)
    (hdense : Dense ((candidateU_global T (Complex.I * (s : ℂ))).domain : Set H)) :
    ∃ Φ : H →ₗᵢ[ℂ] H, ∀ v : (candidateU_global T (Complex.I * (s : ℂ))).domain,
      Φ (v : H) = candidateU_global T (Complex.I * (s : ℂ)) v := by
  set c : ℂ := Complex.I * (s : ℂ) with hc
  set D : Submodule ℂ H := (candidateU_global T c).domain with hD
  haveI : IsUniformAddGroup (↥D) := D.toAddSubgroup.isUniformAddGroup
  set φ : D →ₗᵢ[ℂ] H := candidateU_global_LinearIsometry_imag T hsym s with hφ
  set φSL : D →L[ℂ] H := φ.toContinuousLinearMap with hφSL
  set e : D →L[ℂ] H := D.subtypeL with he
  have hui : IsUniformInducing e := isUniformEmbedding_subtype_val.isUniformInducing
  have hde : DenseRange e := by
    have hr : Set.range e = (D : Set H) := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩; exact z.2
      · intro hy; exact ⟨⟨y, hy⟩, rfl⟩
    rw [DenseRange, hr]; exact hdense
  set Φcl : H →L[ℂ] H := φSL.extend e with hΦcl
  have hiso : ∀ x : H, ‖Φcl x‖ = ‖x‖ := by
    intro x
    refine hde.induction_on x (isClosed_eq Φcl.cont.norm continuous_norm) (fun y => ?_)
    rw [hΦcl, ContinuousLinearMap.extend_eq φSL hde hui y]
    have hφn : ‖φSL y‖ = ‖y‖ := φ.norm_map y
    have hen : ‖e y‖ = ‖y‖ := (Submodule.subtypeₗᵢ D).norm_map y
    rw [hφn, hen]
  refine ⟨{ toLinearMap := Φcl.toLinearMap, norm_map' := hiso }, fun v => ?_⟩
  show Φcl (v : H) = candidateU_global T c v
  have hv : (v : H) = e v := rfl
  rw [hv, hΦcl, ContinuousLinearMap.extend_eq φSL hde hui v]
  rfl

def HasDenseUniformAnalyticVectorsAbove (T : UnboundedOperator H) (c : ℝ) : Prop :=
  Dense (⋃ R ∈ Set.Ioi c, uniformAnalyticVectorSet T R)

lemma hasDenseUniformAnalyticVectorsAbove_zero_of_hasDense
    {T : UnboundedOperator H} (hd : HasDenseAnalyticVectors T) :
    HasDenseUniformAnalyticVectorsAbove T 0 :=
  dense_iUnion_uniform_of_dense_analytic hd

lemma coe_domain_candidateU_global (T : UnboundedOperator H) (t : ℂ) :
    ((candidateU_global T t).domain : Set H)
      = ⋃ R ∈ Set.Ioi ‖t‖, uniformAnalyticVectorSet T R := by
  ext x
  simp only [SetLike.mem_coe, mem_domain_candidateU_global, Set.mem_iUnion₂, Set.mem_Ioi]
  constructor
  · rintro ⟨R, _hR, htR, hx⟩
    exact ⟨R, htR, hx⟩
  · rintro ⟨R, htR, hx⟩
    exact ⟨R, lt_of_le_of_lt (norm_nonneg t) htR, htR, hx⟩

lemma dense_domain_candidateU_global_iff (T : UnboundedOperator H) (t : ℂ) :
    Dense ((candidateU_global T t).domain : Set H)
      ↔ HasDenseUniformAnalyticVectorsAbove T ‖t‖ := by
  change Dense ((candidateU_global T t).domain : Set H)
      ↔ Dense (⋃ R ∈ Set.Ioi ‖t‖, uniformAnalyticVectorSet T R)
  rw [coe_domain_candidateU_global]

theorem exists_global_isometry_of_dense_uniform_analytic
    (T : UnboundedOperator H) (hsym : T.IsSymmetric) (s : ℝ)
    (hdense : HasDenseUniformAnalyticVectorsAbove T |s|) :
    ∃ Φ : H →ₗᵢ[ℂ] H,
      ∀ v : (candidateU_global T (Complex.I * (s : ℂ))).domain,
        Φ (v : H) = candidateU_global T (Complex.I * (s : ℂ)) v := by
  refine candidateU_global_extends_to_isometry T hsym s ?_
  rw [dense_domain_candidateU_global_iff]
  have hn : ‖Complex.I * (s : ℂ)‖ = |s| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [hn]
  exact hdense

def trivialZeroOperator : UnboundedOperator H where
  domain := ⊤
  domain_dense := by rw [Submodule.top_coe]; exact dense_univ
  toFun := 0

@[simp] lemma trivialZeroOperator_toFun (v : (trivialZeroOperator (H := H)).domain) :
    (trivialZeroOperator (H := H)).toFun v = 0 := rfl

lemma trivialZeroOperator_isSymmetric : (trivialZeroOperator (H := H)).IsSymmetric := by
  intro x y
  simp

def trivialZeroOrbit (x : H) : AnalyticOrbit (trivialZeroOperator (H := H)) x where
  seq := fun n => if n = 0 then x else 0
  seq_zero := by simp
  seq_in_domain := fun _ => Submodule.mem_top
  seq_step := fun n => by simp [Nat.succ_ne_zero]
  radius := 1
  radius_pos := one_pos
  series_summable := by
    refine summable_of_ne_finset_zero (s := {0}) ?_
    intro n hn
    have hn0 : n ≠ 0 := by simpa using hn
    simp [hn0]

example (x : H) (s : ℝ) (hs : |s| < 1) :
    ‖(trivialZeroOrbit x).expOrbit (Complex.I * (s : ℂ))‖ = ‖x‖ :=
  (trivialZeroOrbit x).norm_expOrbit_unitary trivialZeroOperator_isSymmetric s hs

example (x : H) (s : ℝ) (hs : |s| < 1) :
    x ∈ (candidateU_global (trivialZeroOperator (H := H))
      (Complex.I * (s : ℂ))).domain := by
  rw [mem_domain_candidateU_global]
  refine ⟨1, one_pos, ?_, ⟨trivialZeroOrbit x, le_refl (1 : ℝ)⟩⟩
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact hs

example (s : ℝ)
    (v : (candidateU_global (trivialZeroOperator (H := H)) (Complex.I * (s : ℂ))).domain) :
    ‖candidateU_global (trivialZeroOperator (H := H)) (Complex.I * (s : ℂ)) v‖
      = ‖(v : H)‖ :=
  candidateU_global_norm_imag_eq (trivialZeroOperator (H := H))
    trivialZeroOperator_isSymmetric s v.property

def trivialZeroOrbitAt (x : H) (R : ℝ) (hR : 0 < R) :
    AnalyticOrbit (trivialZeroOperator (H := H)) x where
  seq := fun n => if n = 0 then x else 0
  seq_zero := by simp
  seq_in_domain := fun _ => Submodule.mem_top
  seq_step := fun n => by simp
  radius := R
  radius_pos := hR
  series_summable := by
    refine summable_of_ne_finset_zero (s := {0}) ?_
    intro n hn
    have hn0 : n ≠ 0 := by simpa using hn
    simp [hn0]

lemma trivialZeroOperator_hasDenseUniformAnalyticVectorsAbove (c : ℝ) :
    HasDenseUniformAnalyticVectorsAbove (trivialZeroOperator (H := H)) c := by
  change Dense (⋃ R ∈ Set.Ioi c, uniformAnalyticVectorSet (trivialZeroOperator (H := H)) R)
  have hsub : (Set.univ : Set H)
      ⊆ ⋃ R ∈ Set.Ioi c, uniformAnalyticVectorSet (trivialZeroOperator (H := H)) R := by
    intro x _
    have hcR : c < max c 0 + 1 := lt_of_le_of_lt (le_max_left c 0) (by linarith)
    have hR : 0 < max c 0 + 1 := lt_of_le_of_lt (le_max_right c 0) (by linarith)
    exact Set.mem_iUnion₂.mpr
      ⟨max c 0 + 1, Set.mem_Ioi.mpr hcR,
        ⟨trivialZeroOrbitAt x (max c 0 + 1) hR, le_refl _⟩⟩
  exact dense_univ.mono hsub

theorem trivialZeroOperator_exists_global_isometry (s : ℝ) :
    ∃ Φ : H →ₗᵢ[ℂ] H,
      ∀ v : (candidateU_global (trivialZeroOperator (H := H))
              (Complex.I * (s : ℂ))).domain,
        Φ (v : H)
          = candidateU_global (trivialZeroOperator (H := H)) (Complex.I * (s : ℂ)) v :=
  exists_global_isometry_of_dense_uniform_analytic _ trivialZeroOperator_isSymmetric s
    (trivialZeroOperator_hasDenseUniformAnalyticVectorsAbove |s|)

@[simp] lemma ofContinuousLinearMap_toFun (f : H →L[ℂ] H)
    (v : (ofContinuousLinearMap f).domain) :
    (ofContinuousLinearMap f).toFun v = f (v : H) := rfl

lemma norm_pow_apply_le (f : H →L[ℂ] H) (x : H) (n : ℕ) :
    ‖(f ^ n) x‖ ≤ ‖f‖ ^ n * ‖x‖ := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep : (f ^ (k + 1)) x = f ((f ^ k) x) := by
      rw [pow_succ', ContinuousLinearMap.mul_apply]
    calc ‖(f ^ (k + 1)) x‖ = ‖f ((f ^ k) x)‖ := by rw [hstep]
      _ ≤ ‖f‖ * ‖(f ^ k) x‖ := f.le_opNorm _
      _ ≤ ‖f‖ * (‖f‖ ^ k * ‖x‖) := mul_le_mul_of_nonneg_left ih (norm_nonneg f)
      _ = ‖f‖ ^ (k + 1) * ‖x‖ := by ring

def boundedOrbit (f : H →L[ℂ] H) (x : H) (R : ℝ) (hR : 0 < R) :
    AnalyticOrbit (ofContinuousLinearMap f) x where
  seq n := (f ^ n) x
  seq_zero := by simp
  seq_in_domain _ := Submodule.mem_top
  seq_step n := by
    simp only [ofContinuousLinearMap_toFun]
    rw [pow_succ', ContinuousLinearMap.mul_apply]
  radius := R
  radius_pos := hR
  series_summable := by
    have hdom : Summable (fun n => ‖x‖ * ((‖f‖ * R) ^ n / (Nat.factorial n : ℝ))) :=
      (Real.summable_pow_div_factorial (‖f‖ * R)).mul_left ‖x‖
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hdom
    have hbound := norm_pow_apply_le f x n
    have key : ‖(f ^ n) x‖ * R ^ n ≤ ‖x‖ * (‖f‖ * R) ^ n := by
      rw [mul_pow]
      calc ‖(f ^ n) x‖ * R ^ n
          ≤ (‖f‖ ^ n * ‖x‖) * R ^ n :=
            mul_le_mul_of_nonneg_right hbound (by positivity)
        _ = ‖x‖ * (‖f‖ ^ n * R ^ n) := by ring
    calc ‖(f ^ n) x‖ * R ^ n / (Nat.factorial n : ℝ)
        ≤ ‖x‖ * (‖f‖ * R) ^ n / (Nat.factorial n : ℝ) := by gcongr
      _ = ‖x‖ * ((‖f‖ * R) ^ n / (Nat.factorial n : ℝ)) := mul_div_assoc _ _ _

lemma boundedOperator_hasDenseUniformAnalyticVectorsAbove (f : H →L[ℂ] H) (c : ℝ) :
    HasDenseUniformAnalyticVectorsAbove (ofContinuousLinearMap f) c := by
  change Dense (⋃ R ∈ Set.Ioi c, uniformAnalyticVectorSet (ofContinuousLinearMap f) R)
  have hsub : (Set.univ : Set H)
      ⊆ ⋃ R ∈ Set.Ioi c, uniformAnalyticVectorSet (ofContinuousLinearMap f) R := by
    intro x _
    have hcR : c < max c 0 + 1 := lt_of_le_of_lt (le_max_left c 0) (by linarith)
    have hR : 0 < max c 0 + 1 := lt_of_le_of_lt (le_max_right c 0) (by linarith)
    exact Set.mem_iUnion₂.mpr
      ⟨max c 0 + 1, Set.mem_Ioi.mpr hcR,
        ⟨boundedOrbit f x (max c 0 + 1) hR, le_refl _⟩⟩
  exact dense_univ.mono hsub

lemma ofContinuousLinearMap_isSymmetric {f : H →L[ℂ] H} (hf : _root_.IsSelfAdjoint f) :
    (ofContinuousLinearMap f).IsSymmetric := by
  intro x y
  simp only [ofContinuousLinearMap_toFun]
  have hadj : ContinuousLinearMap.adjoint f = f :=
    (ContinuousLinearMap.star_eq_adjoint f).symm.trans hf
  calc @inner ℂ H _ (f (x : H)) (y : H)
      = @inner ℂ H _ ((ContinuousLinearMap.adjoint f) (x : H)) (y : H) := by rw [hadj]
    _ = @inner ℂ H _ (x : H) (f (y : H)) :=
        ContinuousLinearMap.adjoint_inner_left f (y : H) (x : H)

theorem boundedSelfAdjoint_exists_global_isometry {f : H →L[ℂ] H}
    (hf : _root_.IsSelfAdjoint f) (s : ℝ) :
    ∃ Φ : H →ₗᵢ[ℂ] H,
      ∀ v : (candidateU_global (ofContinuousLinearMap f)
              (Complex.I * (s : ℂ))).domain,
        Φ (v : H)
          = candidateU_global (ofContinuousLinearMap f) (Complex.I * (s : ℂ)) v :=
  exists_global_isometry_of_dense_uniform_analytic _
    (ofContinuousLinearMap_isSymmetric hf) s
    (boundedOperator_hasDenseUniformAnalyticVectorsAbove f |s|)

example (s : ℝ) :
    ∃ Φ : H →ₗᵢ[ℂ] H,
      ∀ v : (candidateU_global (ofContinuousLinearMap (1 : H →L[ℂ] H))
              (Complex.I * (s : ℂ))).domain,
        Φ (v : H)
          = candidateU_global (ofContinuousLinearMap (1 : H →L[ℂ] H))
              (Complex.I * (s : ℂ)) v :=
  boundedSelfAdjoint_exists_global_isometry
    (_root_.IsSelfAdjoint.one (R := H →L[ℂ] H)) s

namespace NelsonRoute

lemma mem_graph_iff' {S : UnboundedOperator H} {a b : H} :
    (a, b) ∈ (S.graph : Set (H × H)) ↔ ∃ h : a ∈ S.domain, S.toFun ⟨a, h⟩ = b := by
  constructor
  · rintro ⟨w, hw⟩
    have h1 : (w : H) = a := congrArg Prod.fst hw
    have h2 : S.toFun w = b := congrArg Prod.snd hw
    subst h1
    exact ⟨w.2, h2⟩
  · rintro ⟨h, hb⟩
    exact ⟨⟨a, h⟩, Prod.ext rfl hb⟩

lemma isClosable_of_isSymmetric {T : UnboundedOperator H} (hsym : T.IsSymmetric) :
    T.IsClosable := by
  intro y hy
  have hS_closed : _root_.IsClosed (⋂ (x : T.domain), { p : H × H |
      inner ℂ p.1 (T.toFun x) = inner ℂ p.2 (↑x : H) }) :=
    isClosed_iInter fun x => isClosed_eq
      (continuous_fst.inner continuous_const) (continuous_snd.inner continuous_const)
  have hgraph_sub : (T.graph : Set (H × H)) ⊆ ⋂ (x : T.domain), { p : H × H |
      inner ℂ p.1 (T.toFun x) = inner ℂ p.2 (↑x : H) } := by
    intro p ⟨u, hu⟩
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    intro x
    have h1 : p.1 = ↑u := (congr_arg Prod.fst hu).symm
    have h2 : p.2 = T.toFun u := (congr_arg Prod.snd hu).symm
    rw [h1, h2]
    exact (hsym u x).symm
  have hmem := closure_minimal hgraph_sub hS_closed hy
  simp only [Set.mem_iInter, Set.mem_setOf_eq] at hmem
  apply T.domain_dense.eq_of_inner_left ℂ
  intro v hv
  rw [inner_zero_left]
  have h := hmem ⟨v, hv⟩
  rw [inner_zero_left] at h
  exact h.symm

lemma closure_isSymmetric {T : UnboundedOperator H} (hsym : T.IsSymmetric) :
    (UnboundedOperator.closure T).IsSymmetric := by
  have hcl := isClosable_of_isSymmetric hsym
  intro a b
  let G : Set (H × H) := (T.graph : Set (H × H))
  let C : Set ((H × H) × (H × H)) := {p | inner ℂ p.1.2 p.2.1 = inner ℂ p.1.1 p.2.2}
  have hC : _root_.IsClosed C :=
    isClosed_eq ((continuous_snd.comp continuous_fst).inner (continuous_fst.comp continuous_snd))
      ((continuous_fst.comp continuous_fst).inner (continuous_snd.comp continuous_snd))
  have hGG : G ×ˢ G ⊆ C := by
    rintro ⟨p, q⟩ ⟨⟨u, rfl⟩, ⟨w, rfl⟩⟩
    exact hsym u w
  have ha : ((a : H), (UnboundedOperator.closure T).toFun a) ∈ _root_.closure G := by
    rw [← closure_graph hcl]; exact ⟨a, rfl⟩
  have hb : ((b : H), (UnboundedOperator.closure T).toFun b) ∈ _root_.closure G := by
    rw [← closure_graph hcl]; exact ⟨b, rfl⟩
  have hmem : (((a : H), (UnboundedOperator.closure T).toFun a),
      ((b : H), (UnboundedOperator.closure T).toFun b)) ∈ C :=
    closure_minimal hGG hC (by rw [closure_prod_eq]; exact Set.mk_mem_prod ha hb)
  exact hmem

lemma ofExtension_mem {T S : UnboundedOperator H} (hST : S.IsExtensionOf T) {x : H}
    (o : AnalyticOrbit T x) (n : ℕ) : o.seq n ∈ S.domain := by
  have h := (mem_graph_iff' (S := S)).mp
    (hST (show (o.seq n, o.seq (n + 1)) ∈ (T.graph : Set (H × H)) from
      ⟨⟨o.seq n, o.seq_in_domain n⟩, Prod.ext rfl (o.seq_step n)⟩))
  exact h.1

lemma ofExtension_step {T S : UnboundedOperator H} (hST : S.IsExtensionOf T) {x : H}
    (o : AnalyticOrbit T x) (n : ℕ) :
    S.toFun ⟨o.seq n, ofExtension_mem hST o n⟩ = o.seq (n + 1) := by
  have h := (mem_graph_iff' (S := S)).mp
    (hST (show (o.seq n, o.seq (n + 1)) ∈ (T.graph : Set (H × H)) from
      ⟨⟨o.seq n, o.seq_in_domain n⟩, Prod.ext rfl (o.seq_step n)⟩))
  exact h.2

def ofExtension {T S : UnboundedOperator H} (hST : S.IsExtensionOf T) {x : H}
    (o : AnalyticOrbit T x) : AnalyticOrbit S x where
  seq := o.seq
  seq_zero := o.seq_zero
  seq_in_domain := ofExtension_mem hST o
  seq_step := ofExtension_step hST o
  radius := o.radius
  radius_pos := o.radius_pos
  series_summable := o.series_summable

lemma hasDenseAnalyticVectors_of_extension {T S : UnboundedOperator H}
    (hST : S.IsExtensionOf T) (hd : HasDenseAnalyticVectors T) : HasDenseAnalyticVectors S :=
  Dense.mono (s₁ := analyticVectorSet T) (s₂ := analyticVectorSet S)
    (fun x hx => ⟨ofExtension hST (show AnalyticVector T x from hx).some⟩) hd

lemma summable_nshift {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x) (k : ℕ) :
    Summable (fun n : ℕ => ‖o.seq (n + k)‖ * (o.radius / 2) ^ n / (Nat.factorial n : ℝ)) := by
  have hr := o.radius_pos
  set S : ℝ := ∑' n, ‖o.seq n‖ * o.radius ^ n / (Nat.factorial n : ℝ) with hS
  have hle : ∀ m, ‖o.seq m‖ * o.radius ^ m / (Nat.factorial m : ℝ) ≤ S := fun m =>
    o.series_summable.le_tsum m (fun _ _ => by positivity)
  have hS0 : 0 ≤ S := le_trans (by positivity) (hle 0)
  have hgeom : Summable (fun n : ℕ => (((n + k).choose k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n) :=
    summable_choose_mul_geometric_of_norm_lt_one k (by rw [Real.norm_eq_abs]; norm_num)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (hgeom.mul_left (S * (Nat.factorial k : ℝ) / o.radius ^ k))
  have h1 := hle (n + k)
  have hfac : ((Nat.factorial (n + k) : ℕ) : ℝ)
      = (((n + k).choose k : ℕ) : ℝ) * (Nat.factorial n : ℝ) * (Nat.factorial k : ℝ) := by
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial n k).symm
  have hnf : (0 : ℝ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  have hkf : (0 : ℝ) < Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
  have hnkf : (0 : ℝ) < Nat.factorial (n + k) := by exact_mod_cast Nat.factorial_pos (n + k)
  rw [div_le_iff₀ hnkf] at h1
  calc ‖o.seq (n + k)‖ * (o.radius / 2) ^ n / (Nat.factorial n : ℝ)
      = (‖o.seq (n + k)‖ * o.radius ^ (n + k)) / (o.radius ^ k * 2 ^ n * Nat.factorial n) := by
        rw [div_pow, pow_add]; field_simp
    _ ≤ (S * Nat.factorial (n + k)) / (o.radius ^ k * 2 ^ n * Nat.factorial n) := by
        apply div_le_div_of_nonneg_right h1; positivity
    _ = S * (Nat.factorial k : ℝ) / o.radius ^ k
          * ((((n + k).choose k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n) := by
        rw [hfac, one_div, inv_pow]; field_simp

def nshift {T : UnboundedOperator H} {x : H} (o : AnalyticOrbit T x) (k : ℕ) :
    AnalyticOrbit T (o.seq k) where
  seq n := o.seq (n + k)
  seq_zero := by simp
  seq_in_domain n := o.seq_in_domain (n + k)
  seq_step n := by
    rw [o.seq_step (n + k)]; congr 1; omega
  radius := o.radius / 2
  radius_pos := half_pos o.radius_pos
  series_summable := summable_nshift o k

lemma unitaryStep {S : UnboundedOperator H} (hc : S.IsClosed) (hsym : S.IsSymmetric) {x : H}
    (o : AnalyticOrbit S x) (s : ℝ) (hs : |s| < o.radius / 4) :
    ∃ o' : AnalyticOrbit S (o.expOrbit (Complex.I * (s : ℂ))), o'.radius = o.radius := by
  have hr := o.radius_pos
  have habs : ‖Complex.I * (s : ℂ)‖ = |s| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hgraph : ∀ n, ((nshift o n).expOrbit (Complex.I * s),
      (nshift o (n + 1)).expOrbit (Complex.I * s)) ∈ (S.graph : Set (H × H)) := by
    intro n
    have h := AnalyticOrbit.expOrbit_mem_graph_shift hc (nshift o n) (Complex.I * s)
      (by rw [habs]; change |s| < o.radius / 2; linarith)
      (by rw [habs]; change |s| < o.radius / 2 / 2; linarith)
    have heq : (nshift o n).shift.expOrbit (Complex.I * s)
        = (nshift o (n + 1)).expOrbit (Complex.I * s) := by
      unfold AnalyticOrbit.expOrbit
      refine tsum_congr (fun m => ?_)
      change _ • o.seq (m + 1 + n) = _ • o.seq (m + (n + 1))
      rw [show m + 1 + n = m + (n + 1) by omega]
    rwa [heq] at h
  refine ⟨{ seq := fun n => (nshift o n).expOrbit (Complex.I * s),
            seq_zero := ?_,
            seq_in_domain := fun n => ((mem_graph_iff' (S := S)).mp (hgraph n)).1,
            seq_step := fun n => ((mem_graph_iff' (S := S)).mp (hgraph n)).2,
            radius := o.radius, radius_pos := hr,
            series_summable := ?_ }, rfl⟩
  · unfold AnalyticOrbit.expOrbit
    rfl
  · have hn : ∀ n, ‖(nshift o n).expOrbit (Complex.I * s)‖ = ‖o.seq n‖ := fun n =>
      AnalyticOrbit.norm_expOrbit_unitary hsym (nshift o n) s
        (by change |s| < o.radius / 2; linarith)
    change Summable (fun n : ℕ =>
      ‖(nshift o n).expOrbit (Complex.I * s)‖ * o.radius ^ n / (Nat.factorial n : ℝ))
    simp_rw [hn]
    exact o.series_summable

lemma inner_seq_of_eigen {S : UnboundedOperator H} {u : H} {c : ℂ}
    (hu : ∀ y : S.domain, inner ℂ u (S.toFun y) = c * inner ℂ u (y : H))
    {x : H} (o : AnalyticOrbit S x) (n : ℕ) :
    inner ℂ u (o.seq n) = c ^ n * inner ℂ u x := by
  induction n with
  | zero => rw [o.seq_zero, pow_zero, one_mul]
  | succ n ih =>
    rw [← o.seq_step n, hu ⟨o.seq n, o.seq_in_domain n⟩]
    change c * inner ℂ u (o.seq n) = _
    rw [ih, pow_succ]; ring

lemma inner_expOrbit_of_eigen {S : UnboundedOperator H} {u : H} {c : ℂ}
    (hu : ∀ y : S.domain, inner ℂ u (S.toFun y) = c * inner ℂ u (y : H))
    {x : H} (o : AnalyticOrbit S x) (t : ℂ) (ht : ‖t‖ < o.radius) :
    inner ℂ u (o.expOrbit t) = Complex.exp (c * t) * inner ℂ u x := by
  have hsum := o.summable_complex_smul t ht
  unfold AnalyticOrbit.expOrbit
  rw [AnalyticOrbit.inner_x_tsum hsum]
  have hterm : ∀ n : ℕ, inner ℂ u ((t ^ n / (Nat.factorial n : ℂ)) • o.seq n)
      = ((c * t) ^ n / (Nat.factorial n : ℂ)) * inner ℂ u x := by
    intro n; rw [inner_smul_right, inner_seq_of_eigen hu o n]; ring
  rw [tsum_congr hterm, tsum_mul_right]
  congr 1
  rw [Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.expSeries_div_hasSum_exp (c * t)).tsum_eq

lemma iterate_unitaryStep {S : UnboundedOperator H} (hc : S.IsClosed) (hsym : S.IsSymmetric)
    {u : H} {c : ℂ} (hu : ∀ y : S.domain, inner ℂ u (S.toFun y) = c * inner ℂ u (y : H))
    {x : H} (o : AnalyticOrbit S x) (s : ℝ) (hs : |s| < o.radius / 4) (k : ℕ) :
    ∃ (φ : H) (o' : AnalyticOrbit S φ), o'.radius = o.radius ∧ ‖φ‖ = ‖x‖ ∧
      inner ℂ u φ = Complex.exp (c * (Complex.I * (s : ℂ))) ^ k * inner ℂ u x := by
  induction k with
  | zero => exact ⟨x, o, rfl, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨φ, o', hr, hn, hi⟩ := ih
    have hs' : |s| < o'.radius / 4 := by rw [hr]; exact hs
    obtain ⟨o'', hr''⟩ := unitaryStep hc hsym o' s hs'
    have hpos := o'.radius_pos
    refine ⟨_, o'', hr''.trans hr, ?_, ?_⟩
    · rw [AnalyticOrbit.norm_expOrbit_unitary hsym o' s (by linarith [abs_nonneg s]), hn]
    · have hts : ‖Complex.I * (s : ℂ)‖ < o'.radius := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        linarith [abs_nonneg s]
      rw [inner_expOrbit_of_eigen hu o' _ hts, hi, pow_succ]; ring

lemma inner_eq_zero_of_eigen {S : UnboundedOperator H} (hc : S.IsClosed) (hsym : S.IsSymmetric)
    {u : H} {c : ℂ} (hcim : c.im ≠ 0)
    (hu : ∀ y : S.domain, inner ℂ u (S.toFun y) = c * inner ℂ u (y : H))
    {x : H} (hx : AnalyticVector S x) : inner ℂ u x = 0 := by
  obtain ⟨o⟩ := hx
  have hr := o.radius_pos
  set a : ℝ := |c.im| with ha
  have ha_pos : 0 < a := abs_pos.mpr hcim
  set s : ℝ := -(c.im / a) * (o.radius / 8) with hs_def
  have hs_abs : |s| = o.radius / 8 := by
    rw [hs_def, abs_mul, abs_neg, abs_div, ha, abs_abs, div_self (abs_pos.mpr hcim).ne', one_mul,
      abs_of_pos (by positivity)]
  have hs : |s| < o.radius / 4 := by rw [hs_abs]; linarith
  have hre : (c * (Complex.I * (s : ℂ))).re = a * (o.radius / 8) := by
    have h1 : (c * (Complex.I * (s : ℂ))).re = -c.im * s := by simp [Complex.mul_re]
    have h2 : c.im * c.im = a * a := (abs_mul_abs_self c.im).symm
    rw [h1, hs_def]
    calc -c.im * (-(c.im / a) * (o.radius / 8)) = (c.im * c.im) / a * (o.radius / 8) := by ring
      _ = (a * a) / a * (o.radius / 8) := by rw [h2]
      _ = a * (o.radius / 8) := by rw [mul_self_div_self]
  have hL : 1 < ‖Complex.exp (c * (Complex.I * (s : ℂ)))‖ := by
    rw [Complex.norm_exp, hre]
    have := Real.add_one_le_exp (a * (o.radius / 8))
    have : 0 < a * (o.radius / 8) := by positivity
    linarith
  by_contra hne
  have hpos : 0 < ‖inner ℂ u x‖ := norm_pos_iff.mpr hne
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (‖u‖ * ‖x‖ / ‖inner ℂ u x‖) hL
  obtain ⟨φ, o', -, hφn, hφi⟩ := iterate_unitaryStep hc hsym hu o s hs k
  have hbound : ‖inner ℂ u φ‖ ≤ ‖u‖ * ‖x‖ := by rw [← hφn]; exact norm_inner_le_norm u φ
  rw [hφi, norm_mul, norm_pow] at hbound
  rw [div_lt_iff₀ hpos] at hk
  linarith

lemma ker_trivial_of_dense_analytic {S : UnboundedOperator H} (hc : S.IsClosed)
    (hsym : S.IsSymmetric) (hd : HasDenseAnalyticVectors S) {z : ℂ} (hz : z.im ≠ 0) :
    ∀ y : H, (∀ x : S.domain, inner ℂ (S.shiftByScalar z x) y = 0) → y = 0 := by
  intro y hy
  have hu : ∀ w : S.domain, inner ℂ y (S.toFun w) = z * inner ℂ y (w : H) := by
    intro w
    have h := hy w
    simp only [UnboundedOperator.shiftByScalar, LinearMap.coe_mk, AddHom.coe_mk] at h
    rw [inner_sub_left, inner_smul_left, sub_eq_zero] at h
    have h1 := congrArg (starRingEnd ℂ) h
    simp only [map_mul, starRingEnd_self_apply, inner_conj_symm] at h1
    exact h1
  exact Dense.eq_zero_of_inner_left ℂ hd (fun v hv => inner_eq_zero_of_eigen hc hsym hz hu hv)

lemma surjective_shiftByScalar_of_closed_symmetric {S : UnboundedOperator H}
    (hc : S.IsClosed) (hsym : S.IsSymmetric) {z : ℂ} (hz : z.im ≠ 0)
    (hker : ∀ y : H, (∀ x : S.domain, inner ℂ (S.shiftByScalar z x) y = 0) → y = 0) :
    Function.Surjective (S.shiftByScalar z) := by
  have hest : ∀ x : S.domain, |z.im| * ‖(↑x : H)‖ ≤ ‖S.shiftByScalar z x‖ :=
    hsym.norm_shiftByScalar_le z
  have him_pos : (0 : ℝ) < |z.im| := abs_pos.mpr hz
  set K := LinearMap.range (S.shiftByScalar z) with hK_def
  have hK_closed : _root_.IsClosed (K : Set H) := IsSeqClosed.isClosed (fun u p hu hlim => by
    choose x hx using fun n => LinearMap.mem_range.mp (hu n)
    have hcauchy : CauchySeq (fun n => (↑(x n) : H)) := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq
        (|z.im| * ε) (mul_pos him_pos hε)
      exact ⟨N, fun m hm => by
        have hNm := hN m hm
        rw [dist_eq_norm] at hNm ⊢
        rw [norm_sub_rev] at hNm
        have est := hest (x N - x m)
        rw [map_sub, hx N, hx m, Submodule.coe_sub] at est
        rw [norm_sub_rev (↑(x m) : H) (↑(x N) : H)]
        nlinarith [lt_of_le_of_lt est hNm]⟩
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hTx_eq : ∀ n, S.toFun (x n) = u n + z • (↑(x n) : H) := fun n => by
      have h := hx n
      simp only [UnboundedOperator.shiftByScalar, LinearMap.coe_mk, AddHom.coe_mk] at h
      exact sub_eq_iff_eq_add.mp h
    have hTx_conv : Filter.Tendsto (fun n => S.toFun (x n))
        Filter.atTop (nhds (p + z • x₀)) := by
      simp_rw [hTx_eq]
      exact hlim.add (hx₀.const_smul z)
    have hgraph_mem : (x₀, p + z • x₀) ∈ (S.graph : Set (H × H)) := by
      have hmem_closure : (x₀, p + z • x₀) ∈ _root_.closure (S.graph : Set (H × H)) :=
        mem_closure_of_tendsto (hx₀.prodMk_nhds hTx_conv)
          (by filter_upwards with n; exact ⟨x n, rfl⟩)
      rwa [hc.closure_eq] at hmem_closure
    obtain ⟨w, hw⟩ := hgraph_mem
    have hw1 : (↑w : H) = x₀ := congr_arg Prod.fst hw
    have hw2 : S.toFun w = p + z • x₀ := congr_arg Prod.snd hw
    exact LinearMap.mem_range.mpr ⟨w, by
      simp only [UnboundedOperator.shiftByScalar, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hw2, hw1, add_sub_cancel_right]⟩)
  have hK_orth : Kᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    apply hker y
    intro v
    have h := (K.mem_orthogonal y).mp hy (S.shiftByScalar z v)
      (LinearMap.mem_range.mpr ⟨v, rfl⟩)
    exact h
  have hK_top : K = ⊤ := by
    haveI : CompleteSpace K := hK_closed.completeSpace_coe
    exact Submodule.orthogonal_eq_bot_iff.mp hK_orth
  intro y
  have hy_mem : y ∈ K := hK_top.symm ▸ Submodule.mem_top
  exact LinearMap.mem_range.mp hy_mem

lemma isSelfAdjoint_of_isSymmetric_of_surjective {S : UnboundedOperator H}
    (hsym : S.IsSymmetric)
    (hI : Function.Surjective (S.shiftByScalar Complex.I))
    (hnI : Function.Surjective (S.shiftByScalar (-Complex.I))) : S.IsSelfAdjoint := by
  refine isSelfAdjoint_of_isSymmetric_of_adjointDomain_le hsym ?_
  intro z hz
  obtain ⟨z_star, hz_star⟩ := hz
  obtain ⟨x₀, hx₀⟩ := hnI (z_star + Complex.I • z)
  set v := z - (↑x₀ : H) with hv_def
  suffices hv_zero : v = 0 by
    rw [hv_def, sub_eq_zero] at hv_zero
    rw [SetLike.mem_coe, hv_zero]; exact x₀.property
  have hAx₀ : S.toFun x₀ = z_star + Complex.I • v := by
    have hshift_eq : S.shiftByScalar (-Complex.I) x₀ = z_star + Complex.I • z := hx₀
    simp only [UnboundedOperator.shiftByScalar, LinearMap.coe_mk, AddHom.coe_mk] at hshift_eq
    have h1 : S.toFun x₀ = z_star + Complex.I • z - Complex.I • (↑x₀ : H) := by
      have : S.toFun x₀ = (z_star + Complex.I • z) + (-Complex.I) • (↑x₀ : H) := by
        rwa [sub_eq_iff_eq_add] at hshift_eq
      rw [this]; simp only [neg_smul]; abel
    rw [h1, hv_def]; simp only [smul_sub]; abel
  have hv_orth : ∀ w : S.domain, inner ℂ v (S.shiftByScalar Complex.I w) = 0 := by
    intro w
    have hshift : S.shiftByScalar Complex.I w = S.toFun w - Complex.I • (↑w : H) := rfl
    rw [hshift, inner_sub_right]
    have hv_inner_Aw : inner ℂ v (S.toFun w)
        = inner ℂ z (S.toFun w) - inner ℂ (↑x₀ : H) (S.toFun w) := by
      rw [hv_def, inner_sub_left]
    have hz_Aw := hz_star w
    have hx₀_Aw : inner ℂ (↑x₀ : H) (S.toFun w) = inner ℂ (S.toFun x₀) (↑w : H) :=
      (hsym x₀ w).symm
    rw [hv_inner_Aw, hz_Aw, hx₀_Aw, hAx₀, inner_add_left, inner_smul_left, inner_smul_right]
    simp only [Complex.conj_I]
    ring
  have hv_all : ∀ y : H, inner ℂ v y = 0 := fun y => by
    obtain ⟨w, hw⟩ := hI y; rw [← hw]; exact hv_orth w
  exact inner_self_eq_zero.mp (hv_all v)

theorem nelson_from_route (T : UnboundedOperator H) (hsym : T.IsSymmetric)
    (hdense : HasDenseAnalyticVectors T) : T.IsEssSelfAdjoint := by
  have hcl : T.IsClosable := isClosable_of_isSymmetric hsym
  have hSc : (UnboundedOperator.closure T).IsClosed := closure_isClosed hcl
  have hSsym : (UnboundedOperator.closure T).IsSymmetric := closure_isSymmetric hsym
  have hSd : HasDenseAnalyticVectors (UnboundedOperator.closure T) :=
    hasDenseAnalyticVectors_of_extension (closure_isExtension hcl) hdense
  have hIim : (Complex.I).im ≠ 0 := by simp
  have hnIim : (-Complex.I).im ≠ 0 := by simp
  refine isEssSelfAdjoint_of_closure_isSelfAdjoint hcl ?_
  exact isSelfAdjoint_of_isSymmetric_of_surjective hSsym
    (surjective_shiftByScalar_of_closed_symmetric hSc hSsym hIim
      (ker_trivial_of_dense_analytic hSc hSsym hSd hIim))
    (surjective_shiftByScalar_of_closed_symmetric hSc hSsym hnIim
      (ker_trivial_of_dense_analytic hSc hSsym hSd hnIim))

end NelsonRoute

theorem nelson_analytic_vector_ess_self_adjoint_axiom
    (T : UnboundedOperator H)
    (hsym : T.IsSymmetric)
    (hdense : HasDenseAnalyticVectors T) :
    T.IsEssSelfAdjoint :=
  NelsonRoute.nelson_from_route T hsym hdense

end UnboundedOperator

end PhysProof

end

namespace PhysProof
assert_no_sorry UnboundedOperator.AnalyticOrbit.hasDerivAt_expOrbit_general
assert_no_sorry UnboundedOperator.AnalyticOrbit.norm_expOrbit_taylor_bound_at_t
assert_no_sorry UnboundedOperator.AnalyticOrbit.hasDerivAt_kthExpOrbit
assert_no_sorry UnboundedOperator.AnalyticOrbit.exists_kth_shift
assert_no_sorry UnboundedOperator.AnalyticOrbit.norm_kthExpOrbit_le
assert_no_sorry UnboundedOperator.AnalyticOrbit.kthExpOrbit_eval_zero
assert_no_sorry UnboundedOperator.AnalyticOrbit.exists_kth_shift_strong
assert_no_sorry UnboundedOperator.AnalyticOrbit.norm_kthExpOrbit_le_explicit
assert_no_sorry UnboundedOperator.AnalyticOrbit.continuousAt_kthExpOrbit
assert_no_sorry UnboundedOperator.AnalyticOrbit.tendsto_partialSum_expOrbit
assert_no_sorry UnboundedOperator.AnalyticOrbit.norm_partialSum_le
assert_no_sorry UnboundedOperator.AnalyticOrbit.norm_partialSum_le_tsum
assert_no_sorry UnboundedOperator.AnalyticOrbit.partialSum_cauchySeq
assert_no_sorry UnboundedOperator.AnalyticOrbit.norm_expOrbit_le_at_larger_t
assert_no_sorry UnboundedOperator.AnalyticOrbit.norm_expOrbit_le_at_half_radius
assert_no_sorry UnboundedOperator.AnalyticOrbit.tendsto_norm_expOrbit_sub_partialSum
assert_no_sorry UnboundedOperator.AnalyticOrbit.seq_eq_of_same_basepoint
assert_no_sorry UnboundedOperator.AnalyticOrbit.expOrbit_eq_of_same_basepoint
assert_no_sorry UnboundedOperator.AnalyticVector.candidateU_eq
assert_no_sorry UnboundedOperator.AnalyticVector.candidateU_zero
assert_no_sorry UnboundedOperator.AnalyticVector.candidateU_smul
assert_no_sorry UnboundedOperator.AnalyticVector.candidateU_add
assert_no_sorry UnboundedOperator.AnalyticVector.candidateU_norm_le_at_half_radius
assert_no_sorry UnboundedOperator.AnalyticVector.candidateU_zero_vector
assert_no_sorry UnboundedOperator.AnalyticVector.continuousOn_candidateU_on_ball
assert_no_sorry UnboundedOperator.AnalyticVector.hasDerivAt_candidateU
assert_no_sorry UnboundedOperator.AnalyticVector.candidateU_on_submodule_zero
assert_no_sorry UnboundedOperator.AnalyticVector.candidateU_LinearMap_apply_zero
assert_no_sorry UnboundedOperator.AnalyticVector.candidateU_LinearMap_zero
assert_no_sorry UnboundedOperator.uniformAnalyticSubmodule_le_of_le
assert_no_sorry UnboundedOperator.analyticVectorSet_subset_iUnion_uniform
assert_no_sorry UnboundedOperator.dense_iUnion_uniform_of_dense_analytic
assert_no_sorry UnboundedOperator.candidateU_LinearMap_compatible
assert_no_sorry UnboundedOperator.candidateU_LinearMap_apply_norm_le_via_orbit
assert_no_sorry UnboundedOperator.range_candidateU_LinearMap_zero
assert_no_sorry UnboundedOperator.ker_candidateU_LinearMap_zero
assert_no_sorry UnboundedOperator.candidateU_LinearMap_zero_injective
assert_no_sorry UnboundedOperator.exists_uniformAnalyticSubmodule_le_both
assert_no_sorry UnboundedOperator.uniformAnalyticVectorSet_subset_analyticVectorSet
assert_no_sorry UnboundedOperator.iUnion_uniformAnalyticVectorSet_subset
assert_no_sorry UnboundedOperator.analyticVectorSet_eq_iUnion_uniform
assert_no_sorry UnboundedOperator.uniformAnalyticSubmodule_coe
assert_no_sorry UnboundedOperator.uniformAnalyticSubmodule_proof_irrelevance
assert_no_sorry UnboundedOperator.continuous_candidateU_LinearMap_zero
assert_no_sorry UnboundedOperator.candidateU_LinearMap_factor_inclusion
assert_no_sorry UnboundedOperator.candidateU_LinearMap_apply_eq
assert_no_sorry UnboundedOperator.AnalyticOrbit.inner_seq_shift
assert_no_sorry UnboundedOperator.AnalyticOrbit.inner_seq_eq_of_add_eq
assert_no_sorry UnboundedOperator.AnalyticOrbit.inner_seq_self_eq
assert_no_sorry UnboundedOperator.AnalyticOrbit.norm_sq_seq_eq_re_inner_shift
assert_no_sorry UnboundedOperator.AnalyticOrbit.im_inner_x_seq_two_n_eq_zero
assert_no_sorry UnboundedOperator.AnalyticOrbit.inner_x_seq_two_n_eq_norm_sq
assert_no_sorry UnboundedOperator.AnalyticOrbit.re_inner_x_seq_two_n_nonneg
assert_no_sorry UnboundedOperator.AnalyticOrbit.inner_sum_smul_seq_eq
assert_no_sorry UnboundedOperator.AnalyticOrbit.inner_seq_sum_smul_eq
assert_no_sorry UnboundedOperator.AnalyticOrbit.inner_sum_smul_seq_sum_smul_eq
assert_no_sorry UnboundedOperator.AnalyticOrbit.inner_sum_smul_seq_sum_smul_eq_shifted
assert_no_sorry UnboundedOperator.AnalyticOrbit.norm_sq_sum_smul_seq_eq_collapsed
assert_no_sorry UnboundedOperator.AnalyticOrbit.norm_sq_sum_smul_seq_eq_re_collapsed
assert_no_sorry UnboundedOperator.AnalyticOrbit.norm_sq_partialSum_one
assert_no_sorry UnboundedOperator.AnalyticOrbit.im_inner_x_seq_eq_zero
assert_no_sorry UnboundedOperator.AnalyticOrbit.inner_x_seq_eq_ofReal_re
assert_no_sorry UnboundedOperator.AnalyticOrbit.norm_sq_partialSum_zero
assert_no_sorry UnboundedOperator.AnalyticOrbit.im_inner_seq_seq_eq_zero
assert_no_sorry UnboundedOperator.AnalyticOrbit.inner_seq_seq_eq_ofReal_re
assert_no_sorry UnboundedOperator.AnalyticOrbit.inner_sum_smul_seq_sum_smul_eq_shifted_ofReal
assert_no_sorry UnboundedOperator.AnalyticOrbit.re_inner_sum_smul_seq_sum_smul
assert_no_sorry UnboundedOperator.AnalyticOrbit.norm_sq_sum_smul_seq_eq_real
assert_no_sorry UnboundedOperator.AnalyticOrbit.diagonal_partialSum_terms_nonneg
assert_no_sorry UnboundedOperator.AnalyticOrbit.diagonal_partialSum_sum_eq
assert_no_sorry UnboundedOperator.AnalyticOrbit.offdiagonal_eq_lower_plus_upper
assert_no_sorry UnboundedOperator.AnalyticOrbit.sum_strictLower_eq_strictUpper
assert_no_sorry UnboundedOperator.AnalyticOrbit.offdiagonal_eq_two_mul_strictUpper
assert_no_sorry UnboundedOperator.AnalyticOrbit.bilinear_sum_halved_decomposition
assert_no_sorry UnboundedOperator.AnalyticOrbit.norm_sq_sum_smul_seq_eq_halved
assert_no_sorry UnboundedOperator.AnalyticOrbit.expCoeff_conj_mul
assert_no_sorry UnboundedOperator.AnalyticOrbit.expCoeff_conj_mul_re
assert_no_sorry UnboundedOperator.AnalyticOrbit.alternating_inv_factorial_sum_eq_zero
assert_no_sorry UnboundedOperator.AnalyticOrbit.expCoeff_antidiagonal_sum_eq_zero
assert_no_sorry UnboundedOperator.AnalyticOrbit.expCoeff_antidiagonal_sum
assert_no_sorry UnboundedOperator.AnalyticOrbit.expCoeff_natAntidiagonal_sum
assert_no_sorry UnboundedOperator.AnalyticOrbit.norm_expCoeff
assert_no_sorry UnboundedOperator.AnalyticOrbit.summable_unitary_smul
assert_no_sorry UnboundedOperator.AnalyticOrbit.summable_norm_unitary_smul
assert_no_sorry UnboundedOperator.AnalyticOrbit.summable_inner_orbit_prod
assert_no_sorry UnboundedOperator.AnalyticOrbit.inner_x_tsum
assert_no_sorry UnboundedOperator.AnalyticOrbit.inner_tsum_x
assert_no_sorry UnboundedOperator.AnalyticOrbit.inner_tsum_tsum
assert_no_sorry UnboundedOperator.AnalyticOrbit.inner_smul_seq_smul_seq
assert_no_sorry UnboundedOperator.tsum_tsum_eq_tsum_sum_antidiagonal_complex
assert_no_sorry UnboundedOperator.AnalyticOrbit.inner_self_expOrbit_unitary
assert_no_sorry UnboundedOperator.AnalyticOrbit.norm_expOrbit_unitary
assert_no_sorry UnboundedOperator.AnalyticOrbit.expOrbit_unitary_ne_zero
assert_no_sorry UnboundedOperator.AnalyticOrbit.continuousAt_unitary_orbit
assert_no_sorry UnboundedOperator.AnalyticOrbit.expOrbit_unitary_zero
assert_no_sorry UnboundedOperator.AnalyticOrbit.inner_x_expOrbit_unitary
assert_no_sorry UnboundedOperator.closedOp_mem_graph_of_seq_tendsto
assert_no_sorry UnboundedOperator.AnalyticOrbit.expOrbit_mem_graph_shift
assert_no_sorry UnboundedOperator.AnalyticOrbit.hasDerivAt_expOrbit_eq_T
assert_no_sorry UnboundedOperator.expCoeff_add_antidiagonal
assert_no_sorry UnboundedOperator.tsum_tsum_eq_tsum_sum_antidiagonal_vec
assert_no_sorry UnboundedOperator.expCoeff_add_antidiagonal_real
assert_no_sorry UnboundedOperator.AnalyticOrbit.summable_norm_pair_orbit
assert_no_sorry UnboundedOperator.AnalyticOrbit.expOrbit_add_param_pair
assert_no_sorry UnboundedOperator.AnalyticOrbit.expOrbit_add_param
assert_no_sorry UnboundedOperator.candidateU_LinearMap_norm_imag_eq
assert_no_sorry UnboundedOperator.candidateU_LinearIsometry_imag
assert_no_sorry UnboundedOperator.candidateU_pmapAt
assert_no_sorry UnboundedOperator.candidateU_pmapFamily_nonempty
assert_no_sorry UnboundedOperator.candidateU_pmapFamily_directedOn
assert_no_sorry UnboundedOperator.candidateU_global
assert_no_sorry UnboundedOperator.candidateU_global_domain
assert_no_sorry UnboundedOperator.mem_domain_candidateU_global
assert_no_sorry UnboundedOperator.candidateU_global_apply
assert_no_sorry UnboundedOperator.candidateU_global_norm_imag_eq
assert_no_sorry UnboundedOperator.candidateU_global_LinearIsometry_imag
assert_no_sorry UnboundedOperator.candidateU_global_extends_to_isometry
assert_no_sorry UnboundedOperator.trivialZeroOperator_isSymmetric
assert_no_sorry UnboundedOperator.hasDenseUniformAnalyticVectorsAbove_zero_of_hasDense
assert_no_sorry UnboundedOperator.coe_domain_candidateU_global
assert_no_sorry UnboundedOperator.dense_domain_candidateU_global_iff
assert_no_sorry UnboundedOperator.exists_global_isometry_of_dense_uniform_analytic
assert_no_sorry UnboundedOperator.trivialZeroOperator_hasDenseUniformAnalyticVectorsAbove
assert_no_sorry UnboundedOperator.trivialZeroOperator_exists_global_isometry
assert_no_sorry UnboundedOperator.ofContinuousLinearMap_toFun
assert_no_sorry UnboundedOperator.norm_pow_apply_le
assert_no_sorry UnboundedOperator.boundedOrbit
assert_no_sorry UnboundedOperator.boundedOperator_hasDenseUniformAnalyticVectorsAbove
assert_no_sorry UnboundedOperator.ofContinuousLinearMap_isSymmetric
assert_no_sorry UnboundedOperator.boundedSelfAdjoint_exists_global_isometry
end PhysProof
