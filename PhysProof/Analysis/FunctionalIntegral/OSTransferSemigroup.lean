import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry
import PhysProof.Analysis.FunctionalIntegral.ReflectionPositivity
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! OS Transfer Semigroup — Self-adjoint H ≥ 0 on real OSHilbertSpace from a chosen dense shift-stable subspace with shift symmetry, bounded orbits, continuity; H may depend on it. Rank-one example with H = m. No Wightman reconstruction. -/

noncomputable section

open Filter Topology NNReal UniformSpace

namespace PhysProof

namespace ReflPos

theorem le_of_sq_le_mul_succ {a : ℝ} {b : ℕ → ℝ} (ha : 0 ≤ a) (hb : ∀ n, 0 ≤ b n)
    (h : ∀ n, b n ^ 2 ≤ a * b (n + 1)) (hC : ∃ C, ∀ n, b n ≤ C) : b 0 ≤ a := by
  have hbdd : BddAbove (Set.range b) := by
    obtain ⟨C, hC⟩ := hC
    exact ⟨C, by rintro _ ⟨n, rfl⟩; exact hC n⟩
  have hle : ∀ n, b n ≤ ⨆ k, b k := fun n => le_ciSup hbdd n
  have hS0 : 0 ≤ ⨆ k, b k := (hb 0).trans (hle 0)
  have hsqrt : (⨆ k, b k) ≤ Real.sqrt (a * ⨆ k, b k) := by
    refine ciSup_le fun n => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact (h n).trans (mul_le_mul_of_nonneg_left (hle (n + 1)) ha)
  have hsq : (⨆ k, b k) ^ 2 ≤ a * ⨆ k, b k := by
    have h1 := pow_le_pow_left₀ hS0 hsqrt 2
    rwa [Real.sq_sqrt (mul_nonneg ha hS0)] at h1
  by_contra hlt
  rw [not_le] at hlt
  have h2 : a < ⨆ k, b k := hlt.trans_le (hle 0)
  have h3 : 0 < ⨆ k, b k := ha.trans_lt h2
  nlinarith

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure SymmetricShift {V H : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (ι : V →ₗ[ℝ] H) where
  shift : ℝ≥0 → V →ₗ[ℝ] V
  shift_zero : ∀ f, shift 0 f = f
  shift_add : ∀ s t f, shift (s + t) f = shift s (shift t f)
  symm : ∀ t f g, inner ℝ (ι (shift t f)) (ι g) = inner ℝ (ι f) (ι (shift t g))
  bounded : ∀ f, ∃ C : ℝ, ∀ t, inner ℝ (ι f) (ι (shift t f)) ≤ C

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure SymmetricContractionSemigroup (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] where
  op : ℝ≥0 → H →L[ℝ] H
  op_zero : ∀ x, op 0 x = x
  op_add : ∀ s t x, op (s + t) x = op s (op t x)
  symm : ∀ t x y, inner ℝ (op t x) y = inner ℝ x (op t y)
  norm_le : ∀ t x, ‖op t x‖ ≤ ‖x‖

namespace SymmetricShift

variable {V H : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {ι : V →ₗ[ℝ] H} (T : SymmetricShift ι)

theorem inner_shift_self (t : ℝ≥0) (f : V) :
    inner ℝ (ι f) (ι (T.shift (t + t) f)) = ‖ι (T.shift t f)‖ ^ 2 := by
  rw [T.shift_add, ← T.symm, real_inner_self_eq_norm_sq]

theorem norm_shift_sq_le (t : ℝ≥0) (f : V) :
    ‖ι (T.shift t f)‖ ^ 2 ≤ ‖ι f‖ * ‖ι (T.shift (t + t) f)‖ := by
  rw [← T.inner_shift_self]
  exact real_inner_le_norm _ _

theorem norm_shift_bounded (f : V) : ∃ C : ℝ, ∀ t, ‖ι (T.shift t f)‖ ≤ C := by
  obtain ⟨C, hC⟩ := T.bounded f
  refine ⟨Real.sqrt C, fun t => Real.le_sqrt_of_sq_le ?_⟩
  rw [← T.inner_shift_self]
  exact hC _

theorem norm_shift_le (t : ℝ≥0) (f : V) : ‖ι (T.shift t f)‖ ≤ ‖ι f‖ := by
  have h := le_of_sq_le_mul_succ (a := ‖ι f‖) (b := fun n => ‖ι (T.shift (2 ^ n * t) f)‖)
    (norm_nonneg _) (fun _ => norm_nonneg _)
    (fun n => by
      have h1 := T.norm_shift_sq_le (2 ^ n * t) f
      have h2 : (2 : ℝ≥0) ^ n * t + 2 ^ n * t = 2 ^ (n + 1) * t := by ring
      rwa [h2] at h1)
    (by
      obtain ⟨C, hC⟩ := T.norm_shift_bounded f
      exact ⟨C, fun n => hC _⟩)
  simpa using h

variable [CompleteSpace H]

def extend (t : ℝ≥0) : H →L[ℝ] H := (ι ∘ₗ T.shift t).extendOfNorm ι

variable (hι : DenseRange ι)

include hι in
theorem extend_apply (t : ℝ≥0) (f : V) : T.extend t (ι f) = ι (T.shift t f) :=
  LinearMap.extendOfNorm_eq hι
    ⟨1, fun g => by rw [one_mul]; exact T.norm_shift_le t g⟩ f

def semigroup : SymmetricContractionSemigroup H where
  op := T.extend
  op_zero x := by
    refine hι.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ?_
    rw [T.extend_apply hι, T.shift_zero]
  op_add s t x := by
    refine hι.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ?_
    rw [T.extend_apply hι, T.extend_apply hι, T.extend_apply hι, T.shift_add]
  symm t x y := by
    refine hι.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ?_
    refine hι.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) fun g => ?_
    rw [T.extend_apply hι, T.extend_apply hι, T.symm]
  norm_le t x := by
    refine hι.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun f => ?_
    rw [T.extend_apply hι]
    exact T.norm_shift_le t f

theorem semigroup_apply (t : ℝ≥0) (f : V) :
    (T.semigroup hι).op t (ι f) = ι (T.shift t f) :=
  T.extend_apply hι t f

theorem semigroup_eq_smul {t : ℝ≥0} {c : ℝ} (h : ∀ f, ι (T.shift t f) = c • ι f) (x : H) :
    (T.semigroup hι).op t x = c • x := by
  refine hι.induction_on x
    (isClosed_eq ((T.semigroup hι).op t).continuous (continuous_const_smul c)) fun f => ?_
  rw [T.semigroup_apply hι, h]

end SymmetricShift

namespace SymmetricContractionSemigroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (U : SymmetricContractionSemigroup H)

theorem inner_op_self (t : ℝ≥0) (x : H) :
    inner ℝ (U.op t x) x = ‖U.op (t / 2) x‖ ^ 2 := by
  have h : t = t / 2 + t / 2 := (add_halves t).symm
  conv_lhs => rw [h]
  rw [U.op_add, U.symm, real_inner_self_eq_norm_sq]

theorem op_isPositive (t : ℝ≥0) : (U.op t).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨fun x y => U.symm t x y, fun x => ?_⟩
  rw [U.inner_op_self]
  positivity

theorem inner_op_self_le (t : ℝ≥0) (x : H) : inner ℝ (U.op t x) x ≤ ‖x‖ ^ 2 := by
  rw [U.inner_op_self]
  exact pow_le_pow_left₀ (norm_nonneg _) (U.norm_le _ _) 2

theorem one_sub_op_isPositive (t : ℝ≥0) : (1 - U.op t).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · change inner ℝ (x - U.op t x) y = inner ℝ x (y - U.op t y)
    rw [inner_sub_left, inner_sub_right, U.symm]
  · change 0 ≤ inner ℝ (x - U.op t x) x
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    linarith [U.inner_op_self_le t x]

theorem norm_op_le_one (t : ℝ≥0) : ‖U.op t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact U.norm_le t x

def IsStronglyContinuous : Prop := ∀ x, Continuous fun t => U.op t x

theorem norm_sub_op_sq (t : ℝ≥0) (x : H) :
    ‖U.op t x - x‖ ^ 2 =
      inner ℝ (U.op (t + t) x) x - 2 * inner ℝ (U.op t x) x + ‖x‖ ^ 2 := by
  rw [norm_sub_sq_real, U.op_add, U.symm t (U.op t x) x, real_inner_self_eq_norm_sq]

theorem tendsto_op_of_inner {x : H}
    (h : Tendsto (fun t => inner ℝ (U.op t x) x) (𝓝 0) (𝓝 (‖x‖ ^ 2))) :
    Tendsto (fun t => U.op t x) (𝓝 0) (𝓝 x) := by
  have h2 : Tendsto (fun t : ℝ≥0 => t + t) (𝓝 0) (𝓝 0) := by
    have : Continuous fun t : ℝ≥0 => t + t := by fun_prop
    simpa using this.tendsto 0
  have h3 : Tendsto (fun t => ‖U.op t x - x‖ ^ 2) (𝓝 0) (𝓝 0) := by
    simp only [U.norm_sub_op_sq]
    have h4 := ((h.comp h2).sub (h.const_mul 2)).add_const (‖x‖ ^ 2)
    have h5 : ‖x‖ ^ 2 - 2 * ‖x‖ ^ 2 + ‖x‖ ^ 2 = 0 := by ring
    rw [h5] at h4
    exact h4
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h6 := (Real.continuous_sqrt.tendsto 0).comp h3
  rw [Real.sqrt_zero] at h6
  refine h6.congr fun t => ?_
  exact Real.sqrt_sq (norm_nonneg _)

theorem norm_op_sub_op_le (s t : ℝ≥0) (x : H) :
    ‖U.op s x - U.op t x‖ ≤ ‖U.op (nnDist s t) x - x‖ := by
  wlog hst : s ≤ t generalizing s t with key
  · rw [norm_sub_rev, nnDist_comm]
    exact key t s (le_of_not_ge hst)
  have ht : t = s + nnDist s t := by
    apply NNReal.eq
    rw [NNReal.coe_add, coe_nnDist, NNReal.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))]
    ring
  have h1 : U.op t x = U.op s (U.op (nnDist s t) x) := by
    rw [← U.op_add, ← ht]
  rw [h1, ← map_sub, norm_sub_rev (U.op (nnDist s t) x) x]
  exact U.norm_le s _

theorem isStronglyContinuous_of_dense {s : Set H} (hs : Dense s)
    (h : ∀ x ∈ s, Tendsto (fun t => U.op t x) (𝓝 0) (𝓝 x)) : U.IsStronglyContinuous := by
  have h0 : ∀ x, Tendsto (fun t => U.op t x) (𝓝 0) (𝓝 x) := by
    intro x
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨y, hy, hxy⟩ := hs.exists_dist_lt x (by positivity : (0 : ℝ) < ε / 3)
    filter_upwards [(Metric.tendsto_nhds.1 (h y hy)) (ε / 3) (by positivity)] with t ht
    have h1 : dist (U.op t x) (U.op t y) ≤ dist x y := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact U.norm_le t _
    have h2 := dist_triangle4 (U.op t x) (U.op t y) y x
    rw [dist_comm y x] at h2
    linarith
  intro x
  rw [continuous_iff_continuousAt]
  intro t
  unfold ContinuousAt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun s : ℝ≥0 => nnDist s t) (𝓝 t) (𝓝 0) := by
    have : Continuous fun s : ℝ≥0 => nnDist s t := by fun_prop
    simpa using this.tendsto t
  have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 (h0 x)).comp h1
  exact squeeze_zero (fun _ => norm_nonneg _) (fun s => U.norm_op_sub_op_le s t x) h2

def IsEnergy (x y : H) : Prop :=
  Tendsto (fun t : ℝ => t⁻¹ • (x - U.op t.toNNReal x)) (𝓝[>] 0) (𝓝 y)

variable {U}

theorem IsEnergy.unique {x y z : H} (h₁ : U.IsEnergy x y) (h₂ : U.IsEnergy x z) : y = z :=
  tendsto_nhds_unique h₁ h₂

theorem IsEnergy.add {x x' y y' : H} (h : U.IsEnergy x y) (h' : U.IsEnergy x' y') :
    U.IsEnergy (x + x') (y + y') := by
  refine (Tendsto.add h h').congr fun t => ?_
  rw [map_add, ← smul_add]
  congr 1
  abel

theorem IsEnergy.smul {x y : H} (c : ℝ) (h : U.IsEnergy x y) : U.IsEnergy (c • x) (c • y) := by
  refine (Tendsto.const_smul h c).congr fun t => ?_
  rw [map_smul, ← smul_sub, smul_comm]

theorem isEnergy_zero : U.IsEnergy 0 0 := by
  unfold IsEnergy
  simp

theorem IsEnergy.op {x y : H} (s : ℝ≥0) (h : U.IsEnergy x y) :
    U.IsEnergy (U.op s x) (U.op s y) := by
  refine (((U.op s).continuous.tendsto y).comp h).congr fun t => ?_
  simp only [Function.comp_apply]
  rw [map_smul, map_sub, ← U.op_add, ← U.op_add, add_comm]

theorem isEnergy_of_op_eq_exp {m : ℝ} {x : H}
    (h : ∀ t : ℝ≥0, U.op t x = Real.exp (-(m * t)) • x) : U.IsEnergy x (m • x) := by
  have d : HasDerivAt (fun t : ℝ => Real.exp (-(m * t))) (-m) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul m).fun_neg).exp
  have l := (d.tendsto_slope_zero_right.smul_const x).neg
  rw [neg_smul, neg_neg] at l
  refine l.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (0 : ℝ) ≤ t := le_of_lt ht
  rw [h, Real.coe_toNNReal t ht', zero_add, mul_zero, neg_zero, Real.exp_zero,
    smul_eq_mul, mul_smul, ← smul_neg, sub_smul, one_smul, neg_sub]

theorem IsEnergy.symm {x y x' y' : H} (h : U.IsEnergy x y) (h' : U.IsEnergy x' y') :
    inner ℝ y x' = inner ℝ x y' := by
  have h1 := Tendsto.inner (𝕜 := ℝ) h (tendsto_const_nhds (x := x'))
  have h2 := Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := x)) h'
  refine tendsto_nhds_unique h1 (h2.congr fun t => ?_)
  rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right, U.symm]

theorem IsEnergy.nonneg {x y : H} (h : U.IsEnergy x y) : 0 ≤ inner ℝ x y := by
  have h1 := Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := x)) h
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (0 : ℝ) < t := ht
  rw [real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, ← U.symm]
  exact mul_nonneg (inv_nonneg.2 ht'.le) (sub_nonneg.2 (U.inner_op_self_le _ x))

variable (U)

def energyDomain : Submodule ℝ H where
  carrier := { x | ∃ y, U.IsEnergy x y }
  zero_mem' := ⟨0, isEnergy_zero⟩
  add_mem' := by
    rintro x x' ⟨y, h⟩ ⟨y', h'⟩
    exact ⟨y + y', h.add h'⟩
  smul_mem' := by
    rintro c x ⟨y, h⟩
    exact ⟨c • y, h.smul c⟩

theorem mem_energyDomain {x : H} : x ∈ U.energyDomain ↔ ∃ y, U.IsEnergy x y := Iff.rfl

def energyValue (x : U.energyDomain) : H := Classical.choose (U.mem_energyDomain.1 x.2)

theorem energyValue_spec (x : U.energyDomain) : U.IsEnergy (x : H) (U.energyValue x) :=
  Classical.choose_spec (U.mem_energyDomain.1 x.2)

def hamiltonian : H →ₗ.[ℝ] H where
  domain := U.energyDomain
  toFun :=
    { toFun := U.energyValue
      map_add' := fun x x' =>
        (U.energyValue_spec (x + x')).unique ((U.energyValue_spec x).add (U.energyValue_spec x'))
      map_smul' := fun c x =>
        (U.energyValue_spec (c • x)).unique ((U.energyValue_spec x).smul c) }

theorem hamiltonian_isEnergy (x : U.hamiltonian.domain) :
    U.IsEnergy (x : H) (U.hamiltonian x) :=
  U.energyValue_spec x

variable {U}

theorem IsEnergy.mem_domain {x y : H} (h : U.IsEnergy x y) : x ∈ U.hamiltonian.domain :=
  U.mem_energyDomain.2 ⟨y, h⟩

theorem IsEnergy.hamiltonian_eq {x y : H} (h : U.IsEnergy x y) :
    U.hamiltonian ⟨x, h.mem_domain⟩ = y :=
  (U.hamiltonian_isEnergy ⟨x, h.mem_domain⟩).unique h

variable (U)

theorem hamiltonian_isFormalAdjoint : U.hamiltonian.IsFormalAdjoint U.hamiltonian :=
  fun x y => (U.hamiltonian_isEnergy x).symm (U.hamiltonian_isEnergy y)

theorem hamiltonian_nonneg (x : U.hamiltonian.domain) :
    0 ≤ inner ℝ (x : H) (U.hamiltonian x) :=
  (U.hamiltonian_isEnergy x).nonneg

theorem hamiltonian_op (s : ℝ≥0) (x : U.hamiltonian.domain) :
    ∃ h : U.op s x ∈ U.hamiltonian.domain,
      U.hamiltonian ⟨U.op s x, h⟩ = U.op s (U.hamiltonian x) :=
  ⟨((U.hamiltonian_isEnergy x).op s).mem_domain,
    ((U.hamiltonian_isEnergy x).op s).hamiltonian_eq⟩

def damped (x : H) (t : ℝ) : H := Real.exp (-t) • U.op t.toNNReal x

variable {U}

theorem continuous_damped (hU : U.IsStronglyContinuous) (x : H) : Continuous (U.damped x) := by
  unfold damped
  exact (Real.continuous_exp.comp continuous_neg).smul ((hU x).comp continuous_real_toNNReal)

theorem damped_zero (x : H) : U.damped x 0 = x := by
  simp [damped, U.op_zero]

theorem damped_add (x : H) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Real.exp (-t) • U.op t.toNNReal (U.damped x s) = U.damped x (s + t) := by
  unfold damped
  rw [map_smul, ← U.op_add, smul_smul, ← Real.exp_add, Real.toNNReal_add hs ht,
    add_comm t.toNNReal]
  congr 2
  ring

variable [CompleteSpace H]

theorem damped_integral (hU : U.IsStronglyContinuous) (x : H) {h t : ℝ} (hh : 0 ≤ h)
    (ht : 0 ≤ t) :
    Real.exp (-t) • U.op t.toNNReal (∫ s in (0 : ℝ)..h, U.damped x s) =
      ∫ s in t..(h + t), U.damped x s := by
  have h1 : (∫ s in (0 : ℝ)..h, (Real.exp (-t) • U.op t.toNNReal) (U.damped x s)) =
      (Real.exp (-t) • U.op t.toNNReal) (∫ s in (0 : ℝ)..h, U.damped x s) :=
    ContinuousLinearMap.intervalIntegral_comp_comm _
      ((continuous_damped hU x).intervalIntegrable 0 h)
  change (Real.exp (-t) • U.op t.toNNReal) (∫ s in (0 : ℝ)..h, U.damped x s) = _
  rw [← h1]
  have h2 := intervalIntegral.integral_comp_add_right (a := 0) (b := h) (U.damped x) t
  rw [zero_add] at h2
  rw [← h2]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le hh] at hs
  exact damped_add x hs.1 ht

theorem tendsto_damped_integral (hU : U.IsStronglyContinuous) (x : H) {h : ℝ} (hh : 0 ≤ h) :
    Tendsto (fun t : ℝ => t⁻¹ • ((∫ s in (0 : ℝ)..h, U.damped x s) -
        Real.exp (-t) • U.op t.toNNReal (∫ s in (0 : ℝ)..h, U.damped x s)))
      (𝓝[>] 0) (𝓝 (x - U.damped x h)) := by
  have hc := continuous_damped hU x
  have hi : ∀ a b : ℝ, IntervalIntegrable (U.damped x) MeasureTheory.volume a b :=
    fun a b => hc.intervalIntegrable a b
  have d1 : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, U.damped x s) (U.damped x 0) 0 :=
    (hc.integral_hasStrictDerivAt 0 0).hasDerivAt
  have d2 : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, U.damped x s) (U.damped x h) h :=
    (hc.integral_hasStrictDerivAt 0 h).hasDerivAt
  have l1 := d1.tendsto_slope_zero_right
  have l2 := d2.tendsto_slope_zero_right
  rw [damped_zero] at l1
  refine (l1.sub l2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (0 : ℝ) ≤ t := le_of_lt ht
  rw [damped_integral hU x hh ht', ← smul_sub, zero_add, intervalIntegral.integral_same, sub_zero]
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hi 0 t) (hi t (h + t))
  rw [← e1]
  congr 1
  abel

theorem isEnergy_damped_integral (hU : U.IsStronglyContinuous) (x : H) {h : ℝ} (hh : 0 ≤ h) :
    U.IsEnergy (∫ s in (0 : ℝ)..h, U.damped x s)
      (x - U.damped x h - ∫ s in (0 : ℝ)..h, U.damped x s) := by
  set z := ∫ s in (0 : ℝ)..h, U.damped x s with hz
  have l1 : Tendsto (fun t : ℝ => t⁻¹ • (z - Real.exp (-t) • U.op t.toNNReal z))
      (𝓝[>] 0) (𝓝 (x - U.damped x h)) := tendsto_damped_integral hU x hh
  have d : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-1) 0 := by
    simpa using (hasDerivAt_neg (0 : ℝ)).exp
  have l2 := d.tendsto_slope_zero_right
  have l3 : Tendsto (fun t : ℝ => U.op t.toNNReal z) (𝓝[>] 0) (𝓝 z) := by
    have h3 : Continuous fun t : ℝ => U.op t.toNNReal z := (hU z).comp continuous_real_toNNReal
    have h4 := h3.tendsto 0
    rw [Real.toNNReal_zero, U.op_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  have l4 := l1.add (l2.smul l3)
  rw [neg_one_smul, ← sub_eq_add_neg] at l4
  refine l4.congr fun t => ?_
  simp only [zero_add, neg_zero, Real.exp_zero, smul_eq_mul]
  rw [mul_smul, ← smul_add, sub_smul, one_smul]
  congr 1
  abel

theorem hamiltonian_dense (hU : U.IsStronglyContinuous) :
    Dense (U.hamiltonian.domain : Set H) := by
  intro x
  have d1 : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, U.damped x s) (U.damped x 0) 0 :=
    ((continuous_damped hU x).integral_hasStrictDerivAt 0 0).hasDerivAt
  have l1 := d1.tendsto_slope_zero_right
  rw [damped_zero] at l1
  refine mem_closure_of_tendsto l1 ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [zero_add, intervalIntegral.integral_same, sub_zero]
  exact U.hamiltonian.domain.smul_mem _
    (isEnergy_damped_integral hU x (le_of_lt ht)).mem_domain

theorem exists_hamiltonian_add_self (hU : U.IsStronglyContinuous) (z : H) :
    ∃ x : U.hamiltonian.domain, U.hamiltonian x + x = z := by
  set G : H →L[ℝ] H := Real.exp (-1) • U.op (1 : ℝ).toNNReal with hG
  have hlt : ‖G‖ < 1 := by
    have h1 : ‖G‖ ≤ Real.exp (-1) := by
      rw [hG, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have := mul_le_mul_of_nonneg_left (U.norm_op_le_one (1 : ℝ).toNNReal) (Real.exp_pos (-1)).le
      rwa [mul_one] at this
    exact h1.trans_lt (Real.exp_lt_one_iff.2 (by norm_num))
  obtain ⟨w, hw⟩ : ∃ w, w - G w = z := by
    refine ⟨(↑(Units.oneSub G hlt)⁻¹ : H →L[ℝ] H) z, ?_⟩
    have h2 : ((Units.oneSub G hlt : H →L[ℝ] H) * (↑(Units.oneSub G hlt)⁻¹ : H →L[ℝ] H)) z = z := by
      rw [Units.mul_inv]
      rfl
    exact h2
  have he := isEnergy_damped_integral hU w zero_le_one
  refine ⟨⟨_, he.mem_domain⟩, ?_⟩
  rw [he.hamiltonian_eq]
  exact (sub_add_cancel _ _).trans hw

theorem hamiltonian_isSelfAdjoint (hU : U.IsStronglyContinuous) :
    IsSelfAdjoint U.hamiltonian := by
  have hd := hamiltonian_dense hU
  have hle : U.hamiltonian ≤ U.hamiltonian.adjoint :=
    LinearPMap.IsFormalAdjoint.le_adjoint hd U.hamiltonian_isFormalAdjoint
  have hadj := LinearPMap.adjoint_isFormalAdjoint hd
  rw [LinearPMap.isSelfAdjoint_def]
  refine (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 ?_)).symm
  intro y hy
  obtain ⟨z, hz⟩ := exists_hamiltonian_add_self hU (U.hamiltonian.adjoint ⟨y, hy⟩ + y)
  obtain ⟨w, hw⟩ := exists_hamiltonian_add_self hU (y - z)
  have h1 := hadj ⟨y, hy⟩ w
  have h2 := U.hamiltonian_isFormalAdjoint z w
  have h3 : inner ℝ (y - (z : H)) (y - (z : H)) = 0 := by
    have h4 : inner ℝ (U.hamiltonian z + (z : H)) (w : H) =
        inner ℝ (U.hamiltonian.adjoint ⟨y, hy⟩ + y) (w : H) := by rw [hz]
    have h6 : inner ℝ (y - (z : H)) (U.hamiltonian w + (w : H)) = 0 := by
      rw [inner_add_left, inner_add_left, h1, h2] at h4
      rw [inner_sub_left, inner_add_right, inner_add_right]
      linarith
    rwa [hw] at h6
  have h5 : y = z := sub_eq_zero.1 (inner_self_eq_zero.1 h3)
  rw [h5]
  exact z.2

end SymmetricContractionSemigroup

section Completed

variable (E : Type*) [SeminormedAddCommGroup E]

abbrev SepCompletion : Type _ :=
  @Completion (SeparationQuotient E) SeparationQuotient.instUniformSpace

@[instance_reducible]
def sepNormedAddCommGroup : NormedAddCommGroup (SepCompletion E) := inferInstance

theorem sepCompleteSpace :
    @CompleteSpace (SepCompletion E)
      (sepNormedAddCommGroup E).toPseudoMetricSpace.toUniformSpace :=
  inferInstanceAs (CompleteSpace (Completion (SeparationQuotient E)))

variable [InnerProductSpace ℝ E]

@[instance_reducible]
def sepInnerProductSpace :
    @InnerProductSpace ℝ (SepCompletion E) _
      (sepNormedAddCommGroup E).toSeminormedAddCommGroup :=
  inferInstanceAs (InnerProductSpace ℝ (Completion (SeparationQuotient E)))

attribute [local instance] sepNormedAddCommGroup sepInnerProductSpace in
def sepMap : E →ₗ[ℝ] SepCompletion E where
  toFun f := ((SeparationQuotient.mk f : SeparationQuotient E) : SepCompletion E)
  map_add' f g := by
    rw [SeparationQuotient.mk_add]
    exact Completion.coe_add _ _
  map_smul' c f := by
    rw [SeparationQuotient.mk_smul]
    exact Completion.coe_smul _ _

attribute [local instance] sepNormedAddCommGroup sepInnerProductSpace in
theorem sepMap_inner (f g : E) : inner ℝ (sepMap E f) (sepMap E g) = inner ℝ f g :=
  (Completion.inner_coe (𝕜 := ℝ) (SeparationQuotient.mk f : SeparationQuotient E)
    (SeparationQuotient.mk g)).trans (SeparationQuotient.inner_mk_mk f g)

attribute [local instance] sepNormedAddCommGroup sepInnerProductSpace in
theorem sepMap_denseRange : DenseRange (sepMap E) :=
  Completion.denseRange_coe.comp SeparationQuotient.surjective_mk.denseRange
    (Completion.continuous_coe _)

end Completed

section OSSpace

variable (rp : ReflectionPositive)

@[instance_reducible]
def osInnerProductSpace :
    @InnerProductSpace ℝ positiveTimeTestFunctions _ (osSeminormedAddCommGroup rp) :=
  InnerProductSpace.ofCore (osPreInnerProductCore rp)

instance instNormedAddCommGroupOSHilbertSpace : NormedAddCommGroup (OSHilbertSpace rp) :=
  @sepNormedAddCommGroup positiveTimeTestFunctions (osSeminormedAddCommGroup rp)

instance instInnerProductSpaceOSHilbertSpace : InnerProductSpace ℝ (OSHilbertSpace rp) :=
  @sepInnerProductSpace positiveTimeTestFunctions (osSeminormedAddCommGroup rp)
    (osInnerProductSpace rp)

instance instCompleteSpaceOSHilbertSpace : CompleteSpace (OSHilbertSpace rp) :=
  @sepCompleteSpace positiveTimeTestFunctions (osSeminormedAddCommGroup rp)

def osVector : positiveTimeTestFunctions →ₗ[ℝ] OSHilbertSpace rp :=
  @sepMap positiveTimeTestFunctions (osSeminormedAddCommGroup rp) (osInnerProductSpace rp)

theorem osVector_inner (f g : positiveTimeTestFunctions) :
    inner ℝ (osVector rp f) (osVector rp g) = osForm rp f g :=
  @sepMap_inner positiveTimeTestFunctions (osSeminormedAddCommGroup rp)
    (osInnerProductSpace rp) f g

theorem osVector_denseRange : DenseRange (osVector rp) :=
  @sepMap_denseRange positiveTimeTestFunctions (osSeminormedAddCommGroup rp)
    (osInnerProductSpace rp)

theorem osVector_norm_sq (f : positiveTimeTestFunctions) :
    ‖osVector rp f‖ ^ 2 = osForm rp f f := by
  rw [← real_inner_self_eq_norm_sq, osVector_inner]

theorem osVector_eq_of_osForm_sub {f g : positiveTimeTestFunctions}
    (h : osForm rp (f - g) (f - g) = 0) : osVector rp f = osVector rp g := by
  rw [← osVector_norm_sq, map_sub] at h
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h))

end OSSpace

section Translation

theorem timeReflection_apply (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    euclideanTimeReflection x i = if i = 0 then -(x i) else x i := rfl

theorem timeTranslation_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    euclideanTimeTranslation t x i = if i = 0 then x i - t else x i := rfl

theorem mem_positiveTimeHalfSpace (x : EuclideanSpace ℝ (Fin 4)) :
    x ∈ positiveTimeHalfSpace ↔ 0 < x 0 := Iff.rfl

theorem timeTranslation_zero (x : EuclideanSpace ℝ (Fin 4)) :
    euclideanTimeTranslation 0 x = x := by
  ext i
  rw [timeTranslation_apply]
  split_ifs <;> simp

theorem timeTranslation_comp (s t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    euclideanTimeTranslation s (euclideanTimeTranslation t x) =
      euclideanTimeTranslation (s + t) x := by
  ext i
  simp only [timeTranslation_apply]
  split_ifs
  · ring
  · rfl

theorem translation_reflection_translation (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    euclideanTimeTranslation t (euclideanTimeReflection (euclideanTimeTranslation t x)) =
      euclideanTimeReflection x := by
  ext i
  simp only [timeTranslation_apply, timeReflection_apply]
  split_ifs
  · ring
  · rfl

def timeTranslationEquiv (t : ℝ) :
    EuclideanSpace ℝ (Fin 4) ≃ EuclideanSpace ℝ (Fin 4) where
  toFun := euclideanTimeTranslation t
  invFun := euclideanTimeTranslation (-t)
  left_inv x := by rw [timeTranslation_comp, neg_add_cancel, timeTranslation_zero]
  right_inv x := by rw [timeTranslation_comp, add_neg_cancel, timeTranslation_zero]

def timeShift (t : ℝ≥0) : positiveTimeTestFunctions →ₗ[ℝ] positiveTimeTestFunctions where
  toFun f := ⟨fun x => f.1 (euclideanTimeTranslation t x), by
    intro x hx
    have h1 := (mem_positiveTimeHalfSpace _).1 (f.2 _ hx)
    rw [timeTranslation_apply, if_pos rfl] at h1
    have h2 : (0 : ℝ) ≤ t := t.2
    exact (mem_positiveTimeHalfSpace x).2 (by linarith)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem timeShift_apply (t : ℝ≥0) (f : positiveTimeTestFunctions)
    (x : EuclideanSpace ℝ (Fin 4)) :
    (timeShift t f).1 x = f.1 (euclideanTimeTranslation t x) := rfl

theorem timeShift_eq_timeTranslateTestFn (t : ℝ≥0) (f : positiveTimeTestFunctions) :
    (timeShift t f).1 = timeTranslateTestFn (-(t : ℝ)) f.1 := by
  funext x
  rw [timeShift_apply, timeTranslateTestFn, neg_neg]

theorem timeShift_zero (f : positiveTimeTestFunctions) : timeShift 0 f = f := by
  refine Subtype.ext (funext fun x => ?_)
  rw [timeShift_apply, NNReal.coe_zero, timeTranslation_zero]

theorem timeShift_add (s t : ℝ≥0) (f : positiveTimeTestFunctions) :
    timeShift (s + t) f = timeShift s (timeShift t f) := by
  refine Subtype.ext (funext fun x => ?_)
  rw [timeShift_apply, timeShift_apply, timeShift_apply, timeTranslation_comp, NNReal.coe_add,
    add_comm]

theorem timeShift_reflected (t : ℝ≥0) (f : positiveTimeTestFunctions) :
    ((timeShift t f).1 ∘ euclideanTimeReflection) ∘ euclideanTimeTranslation t =
      f.1 ∘ euclideanTimeReflection := by
  funext x
  simp only [Function.comp_apply]
  rw [timeShift_apply, translation_reflection_translation]

end Translation

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure TimeTranslationDomain (rp : ReflectionPositive) where
  space : Submodule ℝ positiveTimeTestFunctions
  dense : ∀ f : positiveTimeTestFunctions, ∀ ε : ℝ, 0 < ε →
    ∃ g ∈ space, osForm rp (f - g) (f - g) < ε
  shift_mem : ∀ (t : ℝ≥0), ∀ f ∈ space, timeShift t f ∈ space
  invariant : ∀ (t : ℝ≥0), ∀ f ∈ space, ∀ g ∈ space,
    rp.S₂ (((timeShift t f).1 ∘ euclideanTimeReflection) ∘ euclideanTimeTranslation t)
        (g.1 ∘ euclideanTimeTranslation t) =
      rp.S₂ ((timeShift t f).1 ∘ euclideanTimeReflection) g.1
  bounded : ∀ f ∈ space, ∃ C : ℝ, ∀ t : ℝ≥0, osForm rp f (timeShift t f) ≤ C

namespace TimeTranslationDomain

variable {rp : ReflectionPositive} (D : TimeTranslationDomain rp)

theorem osForm_timeShift (t : ℝ≥0) {f g : positiveTimeTestFunctions} (hf : f ∈ D.space)
    (hg : g ∈ D.space) : osForm rp (timeShift t f) g = osForm rp f (timeShift t g) := by
  have h := D.invariant t f hf g hg
  rw [timeShift_reflected] at h
  exact h.symm

def vector : D.space →ₗ[ℝ] OSHilbertSpace rp := osVector rp ∘ₗ D.space.subtype

theorem vector_apply (f : D.space) : D.vector f = osVector rp f.1 := rfl

theorem vector_denseRange : DenseRange D.vector := by
  intro x
  rw [Metric.mem_closure_range_iff]
  intro ε hε
  obtain ⟨f, hf⟩ := Metric.mem_closure_range_iff.1 (osVector_denseRange rp x) (ε / 2) (half_pos hε)
  obtain ⟨g, hg, hfg⟩ := D.dense f ((ε / 2) ^ 2) (by positivity)
  refine ⟨⟨g, hg⟩, ?_⟩
  rw [← osVector_norm_sq, map_sub, ← dist_eq_norm] at hfg
  have h1 := lt_of_pow_lt_pow_left₀ 2 (half_pos hε).le hfg
  have h2 := dist_triangle x (osVector rp f) (osVector rp g)
  rw [vector_apply]
  linarith

def shift : SymmetricShift D.vector where
  shift t := (timeShift t).restrict (D.shift_mem t)
  shift_zero f := Subtype.ext (timeShift_zero f.1)
  shift_add s t f := Subtype.ext (timeShift_add s t f.1)
  symm t f g := by
    change inner ℝ (osVector rp (timeShift t f.1)) (osVector rp g.1) =
      inner ℝ (osVector rp f.1) (osVector rp (timeShift t g.1))
    rw [osVector_inner, osVector_inner]
    exact D.osForm_timeShift t f.2 g.2
  bounded f := by
    obtain ⟨C, hC⟩ := D.bounded f.1 f.2
    refine ⟨C, fun t => ?_⟩
    change inner ℝ (osVector rp f.1) (osVector rp (timeShift t f.1)) ≤ C
    rw [osVector_inner]
    exact hC t

theorem osForm_timeShift_le (t : ℝ≥0) {f : positiveTimeTestFunctions} (hf : f ∈ D.space) :
    osForm rp (timeShift t f) (timeShift t f) ≤ osForm rp f f := by
  rw [← osVector_norm_sq, ← osVector_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (D.shift.norm_shift_le t ⟨f, hf⟩) 2

def transfer : SymmetricContractionSemigroup (OSHilbertSpace rp) :=
  D.shift.semigroup D.vector_denseRange

theorem transfer_apply (t : ℝ≥0) {f : positiveTimeTestFunctions} (hf : f ∈ D.space) :
    D.transfer.op t (osVector rp f) = osVector rp (timeShift t f) :=
  D.shift.semigroup_apply D.vector_denseRange t ⟨f, hf⟩

theorem transfer_isPositive (t : ℝ≥0) : (D.transfer.op t).IsPositive :=
  D.transfer.op_isPositive t

theorem one_sub_transfer_isPositive (t : ℝ≥0) : (1 - D.transfer.op t).IsPositive :=
  D.transfer.one_sub_op_isPositive t

def IsContinuous : Prop :=
  ∀ f ∈ D.space, Tendsto (fun t : ℝ≥0 => osForm rp f (timeShift t f)) (𝓝 0)
    (𝓝 (osForm rp f f))

variable {D}

theorem transfer_isStronglyContinuous (hD : D.IsContinuous) :
    D.transfer.IsStronglyContinuous := by
  refine D.transfer.isStronglyContinuous_of_dense D.vector_denseRange ?_
  rintro _ ⟨f, rfl⟩
  refine D.transfer.tendsto_op_of_inner ?_
  rw [vector_apply, osVector_norm_sq]
  refine (hD f.1 f.2).congr fun t => ?_
  rw [D.transfer_apply t f.2, osVector_inner]
  exact (D.osForm_timeShift t f.2 f.2).symm

variable (D)

def hamiltonian : OSHilbertSpace rp →ₗ.[ℝ] OSHilbertSpace rp := D.transfer.hamiltonian

theorem hamiltonian_nonneg (x : D.hamiltonian.domain) :
    0 ≤ inner ℝ (x : OSHilbertSpace rp) (D.hamiltonian x) :=
  D.transfer.hamiltonian_nonneg x

theorem hamiltonian_transfer (s : ℝ≥0) (x : D.hamiltonian.domain) :
    ∃ h : D.transfer.op s x ∈ D.hamiltonian.domain,
      D.hamiltonian ⟨D.transfer.op s x, h⟩ = D.transfer.op s (D.hamiltonian x) :=
  D.transfer.hamiltonian_op s x

variable {D}

theorem hamiltonian_isSelfAdjoint (hD : D.IsContinuous) : IsSelfAdjoint D.hamiltonian :=
  SymmetricContractionSemigroup.hamiltonian_isSelfAdjoint (transfer_isStronglyContinuous hD)

theorem hamiltonian_domain_dense (hD : D.IsContinuous) :
    Dense (D.hamiltonian.domain : Set (OSHilbertSpace rp)) :=
  SymmetricContractionSemigroup.hamiltonian_dense (transfer_isStronglyContinuous hD)

end TimeTranslationDomain

section ExponentialKernel

def finitelySupported : Submodule ℝ positiveTimeTestFunctions where
  carrier := { f | (Function.support f.1).Finite }
  zero_mem' := by
    change (Function.support (0 : EuclideanSpace ℝ (Fin 4) → ℝ)).Finite
    rw [Function.support_zero]
    exact Set.finite_empty
  add_mem' := by
    intro f g hf hg
    refine (Set.Finite.union hf hg).subset fun x hx => ?_
    by_contra h
    rw [Set.mem_union, not_or, Function.notMem_support, Function.notMem_support] at h
    refine hx ?_
    change f.1 x + g.1 x = 0
    rw [h.1, h.2, add_zero]
  smul_mem' := by
    intro c f hf
    exact Set.Finite.subset hf (Function.support_const_smul_subset c f.1)

theorem mem_finitelySupported (f : positiveTimeTestFunctions) :
    f ∈ finitelySupported ↔ (Function.support f.1).Finite := Iff.rfl

theorem finite_support_mul_exp (m : ℝ) {f : positiveTimeTestFunctions}
    (hf : f ∈ finitelySupported) :
    Function.HasFiniteSupport fun x : EuclideanSpace ℝ (Fin 4) => f.1 x * Real.exp (-(m * x 0)) := by
  refine Set.Finite.subset ((mem_finitelySupported f).1 hf) fun x hx => ?_
  exact left_ne_zero_of_mul (Function.mem_support.1 hx)

def laplaceSum (m : ℝ) : finitelySupported →ₗ[ℝ] ℝ where
  toFun f := ∑ᶠ x : EuclideanSpace ℝ (Fin 4), f.1.1 x * Real.exp (-(m * x 0))
  map_add' f g := by
    rw [← finsum_add_distrib (finite_support_mul_exp m f.2) (finite_support_mul_exp m g.2)]
    exact finsum_congr fun x => add_mul _ _ _
  map_smul' c f := by
    rw [RingHom.id_apply, smul_eq_mul, mul_finsum]
    exact finsum_congr fun x => mul_assoc _ _ _

def laplaceFunctional (m : ℝ) : positiveTimeTestFunctions →ₗ[ℝ] ℝ :=
  Classical.choose (LinearMap.exists_extend (laplaceSum m))

theorem laplaceFunctional_apply (m : ℝ) {f : positiveTimeTestFunctions}
    (hf : f ∈ finitelySupported) :
    laplaceFunctional m f =
      ∑ᶠ x : EuclideanSpace ℝ (Fin 4), f.1 x * Real.exp (-(m * x 0)) :=
  LinearMap.congr_fun (Classical.choose_spec (LinearMap.exists_extend (laplaceSum m))) ⟨f, hf⟩

def positiveTimePart :
    (EuclideanSpace ℝ (Fin 4) → ℝ) →ₗ[ℝ] positiveTimeTestFunctions where
  toFun f := ⟨fun x => if 0 < x 0 then f x else 0, fun x hx => by
    by_contra h
    exact hx (if_neg fun h' => h ((mem_positiveTimeHalfSpace x).2 h'))⟩
  map_add' f g := by
    refine Subtype.ext (funext fun x => ?_)
    change (if 0 < x 0 then f x + g x else 0) =
      (if 0 < x 0 then f x else 0) + (if 0 < x 0 then g x else 0)
    split_ifs
    · rfl
    · rw [add_zero]
  map_smul' c f := by
    refine Subtype.ext (funext fun x => ?_)
    change (if 0 < x 0 then c * f x else 0) = c * (if 0 < x 0 then f x else 0)
    split_ifs
    · rfl
    · rw [mul_zero]

theorem positiveTimePart_coe (f : positiveTimeTestFunctions) : positiveTimePart f.1 = f := by
  refine Subtype.ext (funext fun x => ?_)
  change (if 0 < x 0 then f.1 x else 0) = f.1 x
  by_cases h : 0 < x 0
  · rw [if_pos h]
  · rw [if_neg h]
    by_contra h'
    exact h ((mem_positiveTimeHalfSpace x).1 (f.2 x fun h0 => h' h0.symm))

theorem comp_reflection_twice (f : EuclideanSpace ℝ (Fin 4) → ℝ) :
    (f ∘ euclideanTimeReflection) ∘ euclideanTimeReflection = f := by
  funext x
  simp only [Function.comp_apply]
  rw [euclideanTimeReflection_involutive x]

def exponentialReflectionPositive (m : ℝ) : ReflectionPositive where
  S₂ f g := laplaceFunctional m (positiveTimePart (f ∘ euclideanTimeReflection)) *
    laplaceFunctional m (positiveTimePart g)
  bilinear_left a b f₁ f₂ g := by
    have h : (a • f₁ + b • f₂) ∘ euclideanTimeReflection =
        a • (f₁ ∘ euclideanTimeReflection) + b • (f₂ ∘ euclideanTimeReflection) := rfl
    rw [h]
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  bilinear_right a b f g₁ g₂ := by
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  symmetry f g _ _ := by
    rw [comp_reflection_twice, comp_reflection_twice, mul_comm]
  positivity f _ := by
    rw [comp_reflection_twice]
    exact mul_self_nonneg _

theorem exponential_osForm (m : ℝ) (f g : positiveTimeTestFunctions) :
    osForm (exponentialReflectionPositive m) f g =
      laplaceFunctional m f * laplaceFunctional m g := by
  change laplaceFunctional m (positiveTimePart ((f.1 ∘ _) ∘ _)) *
    laplaceFunctional m (positiveTimePart g.1) = _
  rw [comp_reflection_twice, positiveTimePart_coe, positiveTimePart_coe]

theorem exponential_osForm_kernel (m : ℝ) {f g : positiveTimeTestFunctions}
    (hf : f ∈ finitelySupported) (hg : g ∈ finitelySupported) :
    osForm (exponentialReflectionPositive m) f g =
      ∑ᶠ x : EuclideanSpace ℝ (Fin 4), ∑ᶠ y : EuclideanSpace ℝ (Fin 4),
        f.1 x * g.1 y * Real.exp (-(m * |euclideanTimeReflection x 0 - y 0|)) := by
  rw [exponential_osForm, laplaceFunctional_apply m hf, laplaceFunctional_apply m hg, finsum_mul]
  refine finsum_congr fun x => ?_
  rw [mul_finsum]
  refine finsum_congr fun y => ?_
  by_cases hx : f.1 x = 0
  · simp [hx]
  by_cases hy : g.1 y = 0
  · simp [hy]
  have hx0 := (mem_positiveTimeHalfSpace x).1 (f.2 x hx)
  have hy0 := (mem_positiveTimeHalfSpace y).1 (g.2 y hy)
  have h1 : |euclideanTimeReflection x 0 - y 0| = x 0 + y 0 := by
    rw [timeReflection_apply, if_pos rfl, abs_of_neg (by linarith)]
    ring
  rw [h1, mul_add, neg_add, Real.exp_add]
  ring

theorem timeShift_mem_finitelySupported (t : ℝ≥0) {f : positiveTimeTestFunctions}
    (hf : f ∈ finitelySupported) : timeShift t f ∈ finitelySupported :=
  Set.Finite.preimage (timeTranslationEquiv t).injective.injOn ((mem_finitelySupported f).1 hf)

theorem laplaceFunctional_timeShift (m : ℝ) (t : ℝ≥0) {f : positiveTimeTestFunctions}
    (hf : f ∈ finitelySupported) :
    laplaceFunctional m (timeShift t f) = Real.exp (-(m * t)) * laplaceFunctional m f := by
  rw [laplaceFunctional_apply m (timeShift_mem_finitelySupported t hf),
    laplaceFunctional_apply m hf, mul_finsum,
    ← finsum_comp_equiv (timeTranslationEquiv t)
      (f := fun y : EuclideanSpace ℝ (Fin 4) =>
        Real.exp (-(m * t)) * (f.1 y * Real.exp (-(m * y 0))))]
  refine finsum_congr fun x => ?_
  change f.1 (euclideanTimeTranslation t x) * _ =
    _ * (f.1 (euclideanTimeTranslation t x) *
      Real.exp (-(m * euclideanTimeTranslation t x 0)))
  rw [timeTranslation_apply, if_pos rfl, mul_left_comm, ← Real.exp_add]
  congr 2
  ring

theorem unitTimeIndicator_mem : unitTimeIndicator ∈ finitelySupported := by
  refine Set.Finite.subset (Set.finite_singleton unitTimePoint) fun x hx => ?_
  by_contra h
  exact hx (if_neg h)

theorem laplaceFunctional_unitTimeIndicator (m : ℝ) :
    laplaceFunctional m unitTimeIndicator = Real.exp (-m) := by
  rw [laplaceFunctional_apply m unitTimeIndicator_mem, finsum_eq_single _ unitTimePoint]
  · have h1 : unitTimeIndicator.1 unitTimePoint = 1 := if_pos rfl
    have h2 : unitTimePoint 0 = 1 := by simp [unitTimePoint]
    rw [h1, h2, one_mul, mul_one]
  · intro x hx
    have h1 : unitTimeIndicator.1 x = 0 := if_neg hx
    rw [h1, zero_mul]

def exponentialDomain (m : ℝ) (hm : 0 ≤ m) :
    TimeTranslationDomain (exponentialReflectionPositive m) where
  space := finitelySupported
  dense f ε hε := by
    refine ⟨(laplaceFunctional m f / Real.exp (-m)) • unitTimeIndicator,
      finitelySupported.smul_mem _ unitTimeIndicator_mem, ?_⟩
    rw [exponential_osForm, map_sub, map_smul, laplaceFunctional_unitTimeIndicator, smul_eq_mul,
      div_mul_cancel₀ _ (Real.exp_pos _).ne', sub_self, zero_mul]
    exact hε
  shift_mem t _ hf := timeShift_mem_finitelySupported t hf
  invariant t f hf g hg := by
    rw [timeShift_reflected]
    change osForm (exponentialReflectionPositive m) f (timeShift t g) =
      osForm (exponentialReflectionPositive m) (timeShift t f) g
    rw [exponential_osForm, exponential_osForm, laplaceFunctional_timeShift m t hf,
      laplaceFunctional_timeShift m t hg]
    ring
  bounded f hf := by
    refine ⟨laplaceFunctional m f * laplaceFunctional m f, fun t => ?_⟩
    rw [exponential_osForm, laplaceFunctional_timeShift m t hf]
    have h1 : Real.exp (-(m * t)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hm t.2))
    nlinarith [mul_self_nonneg (laplaceFunctional m f)]

theorem exponentialDomain_isContinuous (m : ℝ) (hm : 0 ≤ m) :
    (exponentialDomain m hm).IsContinuous := by
  intro f hf
  have h1 : Continuous fun t : ℝ≥0 =>
      laplaceFunctional m f * (Real.exp (-(m * t)) * laplaceFunctional m f) := by fun_prop
  have h2 := h1.tendsto 0
  rw [NNReal.coe_zero, mul_zero, neg_zero, Real.exp_zero, one_mul] at h2
  rw [exponential_osForm]
  refine h2.congr fun t => ?_
  rw [exponential_osForm, laplaceFunctional_timeShift m t hf]

theorem exponential_transfer (m : ℝ) (hm : 0 ≤ m) (t : ℝ≥0)
    (x : OSHilbertSpace (exponentialReflectionPositive m)) :
    (exponentialDomain m hm).transfer.op t x = Real.exp (-(m * t)) • x := by
  refine (exponentialDomain m hm).shift.semigroup_eq_smul
    (exponentialDomain m hm).vector_denseRange (fun f => ?_) x
  change osVector (exponentialReflectionPositive m) (timeShift t f.1) =
    Real.exp (-(m * t)) • osVector (exponentialReflectionPositive m) f.1
  rw [← map_smul]
  refine osVector_eq_of_osForm_sub _ ?_
  rw [exponential_osForm, map_sub, map_smul, laplaceFunctional_timeShift m t f.2, smul_eq_mul,
    sub_self, zero_mul]

theorem exponential_isEnergy (m : ℝ) (hm : 0 ≤ m)
    (x : OSHilbertSpace (exponentialReflectionPositive m)) :
    (exponentialDomain m hm).transfer.IsEnergy x (m • x) :=
  SymmetricContractionSemigroup.isEnergy_of_op_eq_exp fun t => exponential_transfer m hm t x

theorem exponential_hamiltonian (m : ℝ) (hm : 0 ≤ m)
    (x : OSHilbertSpace (exponentialReflectionPositive m)) :
    ∃ h : x ∈ (exponentialDomain m hm).hamiltonian.domain,
      (exponentialDomain m hm).hamiltonian ⟨x, h⟩ = m • x :=
  ⟨(exponential_isEnergy m hm x).mem_domain, (exponential_isEnergy m hm x).hamiltonian_eq⟩

theorem exponential_osVector_ne_zero (m : ℝ) :
    osVector (exponentialReflectionPositive m) unitTimeIndicator ≠ 0 := by
  intro h
  have h1 := osVector_norm_sq (exponentialReflectionPositive m) unitTimeIndicator
  rw [h, norm_zero, exponential_osForm, laplaceFunctional_unitTimeIndicator] at h1
  have h2 := mul_pos (Real.exp_pos (-m)) (Real.exp_pos (-m))
  norm_num at h1

end ExponentialKernel

assert_no_sorry SymmetricShift.norm_shift_le
assert_pure_kernel SymmetricShift.norm_shift_le
assert_no_sorry SymmetricContractionSemigroup.hamiltonian_isSelfAdjoint
assert_pure_kernel SymmetricContractionSemigroup.hamiltonian_isSelfAdjoint
assert_no_sorry TimeTranslationDomain.osForm_timeShift_le
assert_pure_kernel TimeTranslationDomain.osForm_timeShift_le
assert_no_sorry TimeTranslationDomain.hamiltonian_isSelfAdjoint
assert_pure_kernel TimeTranslationDomain.hamiltonian_isSelfAdjoint
assert_no_sorry TimeTranslationDomain.hamiltonian_nonneg
assert_pure_kernel TimeTranslationDomain.hamiltonian_nonneg
assert_no_sorry exponential_hamiltonian
assert_pure_kernel exponential_hamiltonian
assert_no_sorry exponential_osVector_ne_zero
assert_pure_kernel exponential_osVector_ne_zero

end ReflPos

end PhysProof
