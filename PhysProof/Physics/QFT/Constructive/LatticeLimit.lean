import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.Floor
import PhysProof.Util.AssertPureKernel

/-! Lattice Mass Gap Limit — If symmetric transfer matrices share a gap, and norms of embedded vectors, vacua and correlation functions converge, the limit keeps the decay bound. No semigroup law or Hamiltonian is claimed. -/

open Filter Topology
open scoped InnerProductSpace

namespace PhysProof

section VacuumProjection

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem inner_vacuum_sub_eq_zero {ω : K} (hω : ‖ω‖ = 1) (x : K) :
    ⟪ω, x - ⟪ω, x⟫_ℂ • ω⟫_ℂ = 0 := by
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hω]
  simp

theorem norm_sub_vacuum_sq {ω : K} (hω : ‖ω‖ = 1) (x : K) :
    ‖x - ⟪ω, x⟫_ℂ • ω‖ ^ 2 = ‖x‖ ^ 2 - ‖⟪ω, x⟫_ℂ‖ ^ 2 := by
  have h := inner_vacuum_sub_eq_zero hω x
  have h0 : ⟪⟪ω, x⟫_ℂ • ω, x - ⟪ω, x⟫_ℂ • ω⟫_ℂ = 0 := by rw [inner_smul_left, h, mul_zero]
  have hp := norm_add_sq (𝕜 := ℂ) (⟪ω, x⟫_ℂ • ω) (x - ⟪ω, x⟫_ℂ • ω)
  rw [add_sub_cancel, h0, norm_smul, hω, mul_one] at hp
  simp only [map_zero, mul_zero, add_zero] at hp
  linarith

theorem transferMatrix_pow_gap {T : K →L[ℂ] K} {ω : K} {q : ℝ} (hq : 0 ≤ q) (hvac : T ω = ω)
    (hsymm : (T : K →ₗ[ℂ] K).IsSymmetric)
    (hgap : ∀ w, ⟪ω, w⟫_ℂ = 0 → ‖T w‖ ≤ q * ‖w‖) (n : ℕ) :
    (T ^ n) ω = ω ∧ ∀ w, ⟪ω, w⟫_ℂ = 0 → ⟪ω, (T ^ n) w⟫_ℂ = 0 ∧ ‖(T ^ n) w‖ ≤ q ^ n * ‖w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨by rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih.1, hvac], fun w hw => ?_⟩
    obtain ⟨h0, hn⟩ := ih.2 w hw
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    constructor
    · have := hsymm ω ((T ^ n) w)
      simp only [ContinuousLinearMap.coe_coe, hvac] at this
      rw [← this, h0]
    · calc ‖T ((T ^ n) w)‖ ≤ q * ‖(T ^ n) w‖ := hgap _ h0
        _ ≤ q * (q ^ n * ‖w‖) := by gcongr
        _ = q ^ (n + 1) * ‖w‖ := by ring

end VacuumProjection

theorem tendsto_inner_of_tendsto_norm {ι : Type*} {l : Filter ι}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
    (J : ∀ i, H →ₗ[ℂ] K i) (hJ : ∀ v, Tendsto (fun i => ‖J i v‖) l (𝓝 ‖v‖)) (u v : H) :
    Tendsto (fun i => ⟪J i u, J i v⟫_ℂ) l (𝓝 ⟪u, v⟫_ℂ) := by
  have c : ∀ w, Tendsto (fun i => ((‖J i w‖ : ℝ) : ℂ) ^ 2) l (𝓝 (((‖w‖ : ℝ) : ℂ) ^ 2)) :=
    fun w => ((Complex.continuous_ofReal.tendsto _).comp (hJ w)).pow 2
  simp only [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ), ← map_add, ← map_sub, ← map_smul]
  exact (((c _).sub (c _)).add (((c _).sub (c _)).mul_const _)).div_const _

theorem tendsto_exp_neg_mul_pow_floor {ι : Type*} {l : Filter ι} {a : ι → ℝ}
    (ha : Tendsto a l (𝓝[>] 0)) (m : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun i => Real.exp (-(m * a i)) ^ ⌊t / a i⌋₊) l (𝓝 (Real.exp (-(m * t)))) := by
  have ha0 : ∀ᶠ i in l, 0 < a i := ha.eventually self_mem_nhdsWithin
  have hn : Tendsto (fun i => a i * (⌊t / a i⌋₊ : ℝ)) l (𝓝 t) := by
    have h1 : Tendsto (fun i => t - a i) l (𝓝 t) := by
      simpa using tendsto_const_nhds.sub (ha.mono_right nhdsWithin_le_nhds)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
    · filter_upwards [ha0] with i hi
      have := Nat.lt_floor_add_one (t / a i)
      rw [div_lt_iff₀ hi] at this
      linarith
    · filter_upwards [ha0] with i hi
      have := Nat.floor_le (div_nonneg ht hi.le)
      rw [le_div_iff₀ hi] at this
      linarith
  have h := (Real.continuous_exp.tendsto _).comp ((hn.const_mul m).neg)
  refine h.congr fun i => ?_
  rw [Function.comp_apply, ← Real.exp_natCast_mul]
  ring_nf

theorem latticeCorrelation_gap_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
    {a : ι → ℝ} (ha : Tendsto a l (𝓝[>] 0)) {T : ∀ i, K i →L[ℂ] K i} {ω : ∀ i, K i} {m : ℝ}
    (hω : ∀ᶠ i in l, ‖ω i‖ = 1) (hvac : ∀ᶠ i in l, T i (ω i) = ω i)
    (hsymm : ∀ᶠ i in l, (T i : K i →ₗ[ℂ] K i).IsSymmetric)
    (hgap : ∀ᶠ i in l, ∀ w, ⟪ω i, w⟫_ℂ = 0 → ‖T i w‖ ≤ Real.exp (-(m * a i)) * ‖w‖)
    {J : ∀ i, H →ₗ[ℂ] K i} {Ω : H} (hJ : ∀ v, Tendsto (fun i => ‖J i v‖) l (𝓝 ‖v‖))
    (hJΩ : Tendsto (fun i => ‖J i Ω - ω i‖) l (𝓝 0)) {S : ℝ → H →ₗ[ℂ] H} {t : ℝ} (ht : 0 ≤ t)
    (hS : ∀ u v, Tendsto (fun i => ⟪J i u, (T i ^ ⌊t / a i⌋₊) (J i v)⟫_ℂ) l (𝓝 ⟪u, S t v⟫_ℂ))
    (u v : H) :
    ‖⟪u, S t v⟫_ℂ - ⟪Ω, v⟫_ℂ * ⟪u, Ω⟫_ℂ‖ ≤
      ‖u‖ * (Real.exp (-(m * t)) * Real.sqrt (‖v‖ ^ 2 - ‖⟪Ω, v⟫_ℂ‖ ^ 2)) := by
  have hin := tendsto_inner_of_tendsto_norm J hJ
  have hright : ∀ w, Tendsto (fun i => ⟪J i w, ω i⟫_ℂ) l (𝓝 ⟪w, Ω⟫_ℂ) := by
    intro w
    have hz : Tendsto (fun i => ⟪J i w, J i Ω - ω i⟫_ℂ) l (𝓝 0) := by
      refine squeeze_zero_norm (fun i => norm_inner_le_norm _ _) ?_
      simpa using (hJ w).mul hJΩ
    simpa [inner_sub_right] using (hin w Ω).sub hz
  have hleft : ∀ w, Tendsto (fun i => ⟪ω i, J i w⟫_ℂ) l (𝓝 ⟪Ω, w⟫_ℂ) := by
    intro w
    simpa only [Function.comp_def, inner_conj_symm] using
      (Complex.continuous_conj.tendsto _).comp (hright w)
  have hexp := tendsto_exp_neg_mul_pow_floor ha m ht
  have hsq : Tendsto (fun i => Real.sqrt (‖J i v‖ ^ 2 - ‖⟪ω i, J i v⟫_ℂ‖ ^ 2)) l
      (𝓝 (Real.sqrt (‖v‖ ^ 2 - ‖⟪Ω, v⟫_ℂ‖ ^ 2))) :=
    (Real.continuous_sqrt.tendsto _).comp (((hJ v).pow 2).sub ((hleft v).norm.pow 2))
  refine le_of_tendsto_of_tendsto ((hS u v).sub ((hleft v).mul (hright u))).norm
    ((hJ u).mul (hexp.mul hsq)) ?_
  filter_upwards [hω, hvac, hsymm, hgap] with i h1 h2 h3 h4
  obtain ⟨p1, p2⟩ := transferMatrix_pow_gap (Real.exp_nonneg _) h2 h3 h4 ⌊t / a i⌋₊
  have p3 := (p2 _ (inner_vacuum_sub_eq_zero h1 (J i v))).2
  rw [map_sub, map_smul, p1] at p3
  rw [← inner_smul_right, ← inner_sub_right]
  refine (norm_inner_le_norm _ _).trans ?_
  gcongr
  rwa [← norm_sub_vacuum_sq h1, Real.sqrt_sq (norm_nonneg _)]

theorem continuumLimit_decay_of_latticeGap {ι : Type*} {l : Filter ι} [l.NeBot]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
    {a : ι → ℝ} (ha : Tendsto a l (𝓝[>] 0)) {T : ∀ i, K i →L[ℂ] K i} {ω : ∀ i, K i} {m : ℝ}
    (hω : ∀ᶠ i in l, ‖ω i‖ = 1) (hvac : ∀ᶠ i in l, T i (ω i) = ω i)
    (hsymm : ∀ᶠ i in l, (T i : K i →ₗ[ℂ] K i).IsSymmetric)
    (hgap : ∀ᶠ i in l, ∀ w, ⟪ω i, w⟫_ℂ = 0 → ‖T i w‖ ≤ Real.exp (-(m * a i)) * ‖w‖)
    {J : ∀ i, H →ₗ[ℂ] K i} {Ω : H} (hJ : ∀ v, Tendsto (fun i => ‖J i v‖) l (𝓝 ‖v‖))
    (hJΩ : Tendsto (fun i => ‖J i Ω - ω i‖) l (𝓝 0)) {S : ℝ → H →ₗ[ℂ] H}
    (hS : ∀ t, 0 ≤ t → ∀ u v,
      Tendsto (fun i => ⟪J i u, (T i ^ ⌊t / a i⌋₊) (J i v)⟫_ℂ) l (𝓝 ⟪u, S t v⟫_ℂ)) :
    ∀ t, 0 ≤ t → S t Ω = Ω ∧ ∀ v, ⟪Ω, v⟫_ℂ = 0 → ‖S t v‖ ≤ Real.exp (-(m * t)) * ‖v‖ := by
  intro t ht
  have key := latticeCorrelation_gap_of_tendsto ha hω hvac hsymm hgap hJ hJΩ ht (hS t ht)
  have hΩ : ‖Ω‖ = 1 := by
    have h1 : Tendsto (fun i => ‖ω i‖) l (𝓝 ‖Ω‖) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun i => ‖J i Ω‖ - ‖J i Ω - ω i‖)
        (h := fun i => ‖J i Ω‖ + ‖J i Ω - ω i‖) (by simpa using (hJ Ω).sub hJΩ)
        (by simpa using (hJ Ω).add hJΩ) (fun i => ?_) (fun i => ?_)
      · have := norm_sub_norm_le (J i Ω) (ω i)
        simp only
        linarith
      · have := norm_sub_norm_le (ω i) (J i Ω)
        rw [norm_sub_rev] at this
        simp only
        linarith
    exact tendsto_nhds_unique (h1.congr' hω) tendsto_const_nhds
  constructor
  · refine ext_inner_left ℂ fun u => ?_
    have := key u Ω
    rw [inner_self_eq_norm_sq_to_K, hΩ] at this
    simpa [sub_eq_zero] using this
  · intro v hv
    have := key (S t v) v
    rw [hv, inner_self_eq_norm_sq_to_K] at this
    simp only [zero_mul, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Real.sqrt_sq (norm_nonneg v), norm_pow, RCLike.norm_ofReal, abs_norm] at this
    rcases (norm_nonneg (S t v)).eq_or_lt with h | h
    · rw [← h]; positivity
    · rw [sq] at this
      exact le_of_mul_le_mul_left this h

section SharpExample

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

noncomputable def vacuumDecay (Ω : H) (q : ℝ) : H →L[ℂ] H :=
  (q : ℂ) • ContinuousLinearMap.id ℂ H + ((1 - q : ℝ) : ℂ) • (innerSL ℂ Ω).smulRight Ω

theorem vacuumDecay_apply (Ω : H) (q : ℝ) (v : H) :
    vacuumDecay Ω q v = (q : ℂ) • v + (((1 - q : ℝ) : ℂ) * ⟪Ω, v⟫_ℂ) • Ω := by
  simp [vacuumDecay, smul_smul]

theorem vacuumDecay_vacuum {Ω : H} (hΩ : ‖Ω‖ = 1) (q : ℝ) : vacuumDecay Ω q Ω = Ω := by
  rw [vacuumDecay_apply, inner_self_eq_norm_sq_to_K, hΩ, ← add_smul]
  simp

theorem vacuumDecay_of_inner_eq_zero {Ω v : H} (hv : ⟪Ω, v⟫_ℂ = 0) (q : ℝ) :
    vacuumDecay Ω q v = (q : ℂ) • v := by
  rw [vacuumDecay_apply, hv, mul_zero, zero_smul, add_zero]

theorem vacuumDecay_isSymmetric (Ω : H) (q : ℝ) :
    (vacuumDecay Ω q : H →ₗ[ℂ] H).IsSymmetric := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe, vacuumDecay_apply, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, map_mul, Complex.conj_ofReal, inner_conj_symm]
  ring

theorem vacuumDecay_pow {Ω : H} (hΩ : ‖Ω‖ = 1) (q : ℝ) (n : ℕ) :
    vacuumDecay Ω q ^ n = vacuumDecay Ω (q ^ n) := by
  induction n with
  | zero => ext v; simp [vacuumDecay_apply]
  | succ n ih =>
    ext v
    rw [pow_succ', ih, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      vacuumDecay_apply Ω (q ^ n), map_add, map_smul, map_smul, vacuumDecay_vacuum hΩ,
      vacuumDecay_apply, vacuumDecay_apply, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
    push_cast
    congr 2; ring

theorem exists_sharp_continuumLimit {Ω : H} (hΩ : ‖Ω‖ = 1) (m : ℝ) :
    ∃ (a : ℕ → ℝ) (T : ℕ → H →L[ℂ] H) (S : ℝ → H →ₗ[ℂ] H),
      Tendsto a atTop (𝓝[>] 0) ∧ (∀ i, T i Ω = Ω) ∧
      (∀ i, (T i : H →ₗ[ℂ] H).IsSymmetric) ∧
      (∀ i w, ⟪Ω, w⟫_ℂ = 0 → ‖T i w‖ ≤ Real.exp (-(m * a i)) * ‖w‖) ∧
      (∀ t, 0 ≤ t → ∀ u v,
        Tendsto (fun i => ⟪u, (T i ^ ⌊t / a i⌋₊) v⟫_ℂ) atTop (𝓝 ⟪u, S t v⟫_ℂ)) ∧
      ∀ t v, ⟪Ω, v⟫_ℂ = 0 → ‖S t v‖ = Real.exp (-(m * t)) * ‖v‖ := by
  have ha : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun i => by simp only [Set.mem_Ioi]; positivity⟩
  have hnorm : ∀ (s : ℝ) (v : H), ⟪Ω, v⟫_ℂ = 0 →
      ‖vacuumDecay Ω (Real.exp s) v‖ = Real.exp s * ‖v‖ := fun s v hv => by
    rw [vacuumDecay_of_inner_eq_zero hv, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      Real.abs_exp]
  refine ⟨fun i => 1 / ((i : ℝ) + 1), fun i => vacuumDecay Ω (Real.exp (-(m * (1 / ((i : ℝ) + 1))))),
    fun t => vacuumDecay Ω (Real.exp (-(m * t))), ha, fun i => vacuumDecay_vacuum hΩ _,
    fun i => vacuumDecay_isSymmetric Ω _, fun i w hw => (hnorm _ w hw).le, fun t ht u v => ?_,
    fun t v hv => hnorm _ v hv⟩
  have hexp := tendsto_exp_neg_mul_pow_floor ha m ht
  have hc := (Complex.continuous_ofReal.tendsto _).comp hexp
  simp only [vacuumDecay_pow hΩ, vacuumDecay_apply, ContinuousLinearMap.coe_coe, inner_add_right,
    inner_smul_right, Complex.ofReal_sub, Complex.ofReal_one]
  exact (hc.mul_const _).add (((tendsto_const_nhds.sub hc).mul_const _).mul_const _)

end SharpExample

end PhysProof

assert_pure_kernel PhysProof.latticeCorrelation_gap_of_tendsto
assert_pure_kernel PhysProof.continuumLimit_decay_of_latticeGap
assert_pure_kernel PhysProof.exists_sharp_continuumLimit
