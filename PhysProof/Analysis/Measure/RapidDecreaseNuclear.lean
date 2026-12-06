import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.PSeries
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Util.AssertNoSorry
import PhysProof.Analysis.Measure.Minlos
import PhysProof.Util.AssertPureKernel

/-! The rapidly decreasing sequence space `s` is a separable countably-Hilbert nuclear space — Formalizes `rapidWeight`, `rapidWeight_pos`, `continuous_rankOneGaussian_charFn`. -/

noncomputable section

open Filter Topology
open scoped BigOperators InnerProductSpace ENNReal

namespace PhysProof

def rapidWeight (k n : ℕ) : ℝ := ((n : ℝ) + 1) ^ k

theorem rapidWeight_pos (k n : ℕ) : 0 < rapidWeight k n := by
  unfold rapidWeight; positivity

theorem rapidWeight_succ (k n : ℕ) :
    rapidWeight (k + 1) n = ((n : ℝ) + 1) * rapidWeight k n := by
  unfold rapidWeight; ring

theorem rapidWeight_le (k : ℕ) {n N : ℕ} (h : n ≤ N) : rapidWeight k n ≤ rapidWeight k N := by
  unfold rapidWeight
  have : (n : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ h
  exact pow_le_pow_left₀ (by positivity) this k

def rapidDecreaseSubmodule : Submodule ℝ (ℕ → ℝ) where
  carrier := {a | ∀ k : ℕ, Memℓp (fun n => rapidWeight k n * a n) 2}
  add_mem' := by
    intro a b ha hb k
    have := (ha k).add (hb k)
    convert this using 1
    funext n; simp [mul_add]
  zero_mem' := by
    intro k
    convert (zero_memℓp : Memℓp (0 : ℕ → ℝ) 2) using 1
    funext n; simp
  smul_mem' := by
    intro c a ha k
    have := (ha k).const_mul c
    convert this using 1
    funext n; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem mem_rapidDecreaseSubmodule_of_eventually_zero {a : ℕ → ℝ} {N : ℕ}
    (ha : ∀ n, N ≤ n → a n = 0) : a ∈ rapidDecreaseSubmodule := by
  intro k
  refine Memℓp.of_exponent_ge (q := 0) ?_ (by simp)
  refine memℓp_zero ((Set.finite_lt_nat N).subset ?_)
  intro n hn
  change rapidWeight k n * a n ≠ 0 at hn
  change n < N
  by_contra h
  exact hn (by rw [ha n (not_lt.1 h), mul_zero])

def RapidDecrease : Type := ↥rapidDecreaseSubmodule

namespace RapidDecrease

instance : AddCommGroup RapidDecrease := inferInstanceAs (AddCommGroup rapidDecreaseSubmodule)
instance : Module ℝ RapidDecrease := inferInstanceAs (Module ℝ rapidDecreaseSubmodule)

def seq (a : RapidDecrease) : ℕ → ℝ := (a : rapidDecreaseSubmodule).1

theorem memℓp_weight (a : RapidDecrease) (k : ℕ) :
    Memℓp (fun n => rapidWeight k n * a.seq n) 2 := (a : rapidDecreaseSubmodule).2 k

def mk (a : ℕ → ℝ) (ha : ∀ k : ℕ, Memℓp (fun n => rapidWeight k n * a n) 2) :
    RapidDecrease :=
  (⟨a, ha⟩ : rapidDecreaseSubmodule)

@[simp] theorem seq_mk (a : ℕ → ℝ) (ha) : (mk a ha).seq = a := rfl
@[simp] theorem seq_add (a b : RapidDecrease) : (a + b).seq = a.seq + b.seq := rfl
@[simp] theorem seq_sub (a b : RapidDecrease) : (a - b).seq = a.seq - b.seq := rfl
@[simp] theorem seq_neg (a : RapidDecrease) : (-a).seq = -a.seq := rfl
@[simp] theorem seq_zero : (0 : RapidDecrease).seq = 0 := rfl
@[simp] theorem seq_smul (c : ℝ) (a : RapidDecrease) : (c • a).seq = c • a.seq := rfl

theorem ext {a b : RapidDecrease} (h : a.seq = b.seq) : a = b :=
  Subtype.ext (p := fun x => x ∈ rapidDecreaseSubmodule) h

def seqLinear : RapidDecrease →ₗ[ℝ] (ℕ → ℝ) where
  toFun := seq
  map_add' := seq_add
  map_smul' := seq_smul

def weightLp (k : ℕ) : RapidDecrease →ₗ[ℝ] lp (fun _ : ℕ => ℝ) 2 where
  toFun a := ⟨fun n => rapidWeight k n * a.seq n, a.memℓp_weight k⟩
  map_add' a b := lp.ext (by funext n; simp [mul_add]; rfl)
  map_smul' c a := lp.ext (by funext n; simp [smul_eq_mul]; ring)

@[simp] theorem weightLp_apply (k : ℕ) (a : RapidDecrease) (n : ℕ) :
    weightLp k a n = rapidWeight k n * a.seq n := rfl

theorem lp_norm_sq_eq_tsum (f : lp (fun _ : ℕ => ℝ) 2) : ‖f‖ ^ 2 = ∑' n, f n ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  congr 1; funext n
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem lp_summable_sq (f : lp (fun _ : ℕ => ℝ) 2) : Summable (fun n => f n ^ 2) := by
  have h := (lp.memℓp f).summable (by norm_num : (0:ℝ) < (2:ℝ≥0∞).toReal)
  simpa [Real.norm_eq_abs, sq_abs] using h

theorem inner_single_single (i j : ℕ) :
    ⟪lp.single (E := fun _ : ℕ => ℝ) 2 i 1, lp.single (E := fun _ : ℕ => ℝ) 2 j 1⟫_ℝ =
      if i = j then 1 else 0 := by
  rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]
  split_ifs <;> simp

theorem weight_sq_shift (k n : ℕ) (t : ℝ) :
    (rapidWeight k n * t) ^ 2 = (((n : ℝ) + 1) ^ 2)⁻¹ * (rapidWeight (k + 1) n * t) ^ 2 := by
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [rapidWeight_succ]; field_simp

theorem summable_inv_succ_sq : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 (by norm_num : 1 < 2))
  simpa [Nat.cast_add, Nat.cast_one] using h

end RapidDecrease

open RapidDecrease

def rapidSeminorm (k : ℕ) : Seminorm ℝ RapidDecrease :=
  (normSeminorm ℝ (lp (fun _ : ℕ => ℝ) 2)).comp (weightLp k)

theorem rapidSeminorm_apply (k : ℕ) (a : RapidDecrease) :
    rapidSeminorm k a = ‖weightLp k a‖ := rfl

theorem rapidSeminorm_sq_eq_tsum (k : ℕ) (x : RapidDecrease) :
    rapidSeminorm k x ^ 2 = ∑' n, (rapidWeight k n * x.seq n) ^ 2 := by
  rw [rapidSeminorm_apply, lp_norm_sq_eq_tsum]; rfl

instance RapidDecrease.instTopologicalSpace : TopologicalSpace RapidDecrease :=
  (SeminormFamily.moduleFilterBasis (𝕜 := ℝ) rapidSeminorm).topology

theorem withSeminorms_rapidSeminorm : WithSeminorms rapidSeminorm := ⟨rfl⟩

instance : IsTopologicalAddGroup RapidDecrease :=
  withSeminorms_rapidSeminorm.isTopologicalAddGroup

instance : ContinuousSMul ℝ RapidDecrease := withSeminorms_rapidSeminorm.continuousSMul

theorem continuous_weightLp (k : ℕ) : Continuous (weightLp k) :=
  withSeminorms_rapidSeminorm.continuous_normedSpace_rng _ (weightLp k)
    ⟨{k}, 1, by rw [Finset.sup_singleton, one_smul]; exact le_rfl⟩

theorem rapidSeminorm_isHilbertian (k : ℕ) : (rapidSeminorm k).IsHilbertian := by
  intro x y
  simp only [rapidSeminorm_apply, map_add, map_sub]
  have := parallelogram_law_with_norm ℝ (weightLp k x) (weightLp k y)
  nlinarith [this]

theorem rapidSeminorm_innerProd (k : ℕ) (x y : RapidDecrease) :
    (rapidSeminorm k).innerProd x y = ⟪weightLp k x, weightLp k y⟫_ℝ := by
  simp only [Seminorm.innerProd, rapidSeminorm_apply, map_add, map_sub]
  rw [norm_add_sq_real, norm_sub_sq_real]; ring

theorem orthonormal_weightLp {k m : ℕ} {e : Fin m → RapidDecrease}
    (he : (rapidSeminorm k).IsOrthonormalSeq e) :
    Orthonormal ℝ (fun i => weightLp k (e i)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [← rapidSeminorm_innerProd]
  exact he i j

theorem rapidSeminorm_mono (k : ℕ) : rapidSeminorm k ≤ rapidSeminorm (k + 1) := by
  intro x
  show ‖weightLp k x‖ ≤ ‖weightLp (k + 1) x‖
  have h1 := lp_norm_sq_eq_tsum (weightLp k x)
  have h2 := lp_norm_sq_eq_tsum (weightLp (k + 1) x)
  have hle : ‖weightLp k x‖ ^ 2 ≤ ‖weightLp (k + 1) x‖ ^ 2 := by
    rw [h1, h2]
    refine (lp_summable_sq _).tsum_le_tsum (fun n => ?_) (lp_summable_sq _)
    simp only [weightLp_apply, rapidWeight_succ, mul_pow]
    have hw : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
      nlinarith
    have hnn : 0 ≤ rapidWeight k n ^ 2 * x.seq n ^ 2 := by positivity
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 hle

theorem rapidSeminorm_monotone : Monotone rapidSeminorm :=
  monotone_nat_of_le_succ rapidSeminorm_mono

theorem rapidSeminorm_isHilbertSchmidtEmbedding (k : ℕ) :
    (rapidSeminorm (k + 1)).IsHilbertSchmidtEmbedding (rapidSeminorm k) := by
  refine ⟨rapidSeminorm_mono k, ∑' n : ℕ, (((n : ℝ) + 1) ^ 2)⁻¹, ?_⟩
  intro m e he
  have hon := orthonormal_weightLp he
  have hb : ∀ n : ℕ, ∑ i, (weightLp (k + 1) (e i) n) ^ 2 ≤ 1 := by
    intro n
    have h := hon.sum_inner_products_le (x := lp.single (E := fun _ : ℕ => ℝ) 2 n 1)
      (s := Finset.univ)
    have hδ : ‖lp.single (E := fun _ : ℕ => ℝ) 2 n 1‖ = 1 := by
      rw [lp.norm_single (by norm_num)]; simp
    have hi : ∀ i, ‖⟪weightLp (k + 1) (e i), lp.single (E := fun _ : ℕ => ℝ) 2 n 1⟫_ℝ‖ ^ 2 =
        (weightLp (k + 1) (e i) n) ^ 2 := by
      intro i
      rw [lp.inner_single_right, Real.norm_eq_abs, sq_abs]
      simp
    rw [hδ, one_pow] at h
    simpa only [hi] using h
  have hterm : ∀ i : Fin m, ∀ n : ℕ,
      (((n : ℝ) + 1) ^ 2)⁻¹ * (weightLp (k + 1) (e i) n) ^ 2 = (weightLp k (e i) n) ^ 2 := by
    intro i n
    rw [weightLp_apply, weightLp_apply, weight_sq_shift k n]
  have hsum : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹ * (weightLp (k + 1) (e i) n) ^ 2) := by
    intro i _
    simp_rw [hterm i]
    exact lp_summable_sq _
  calc ∑ i, rapidSeminorm k (e i) ^ 2
      = ∑ i, ∑' n : ℕ, (((n : ℝ) + 1) ^ 2)⁻¹ * (weightLp (k + 1) (e i) n) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [rapidSeminorm_apply, lp_norm_sq_eq_tsum]
        simp_rw [hterm i]
    _ = ∑' n : ℕ, ∑ i, (((n : ℝ) + 1) ^ 2)⁻¹ * (weightLp (k + 1) (e i) n) ^ 2 :=
        (Summable.tsum_finsetSum hsum).symm
    _ ≤ ∑' n : ℕ, (((n : ℝ) + 1) ^ 2)⁻¹ := by
        refine Summable.tsum_le_tsum (fun n => ?_) (summable_sum hsum) summable_inv_succ_sq
        rw [← Finset.mul_sum]
        have hc : 0 ≤ (((n : ℝ) + 1) ^ 2)⁻¹ := by positivity
        exact mul_le_of_le_one_right hc (hb n)

theorem isHilbertNuclear_rapidDecrease : IsHilbertNuclear RapidDecrease :=
  ⟨⟨rapidSeminorm, rapidSeminorm_isHilbertian, withSeminorms_rapidSeminorm,
    rapidSeminorm_isHilbertSchmidtEmbedding⟩⟩

instance : IsHilbertNuclear RapidDecrease := isHilbertNuclear_rapidDecrease

namespace RapidDecrease

def truncSeq (N : ℕ) (q : Fin N → ℚ) : ℕ → ℝ :=
  fun n => if h : n < N then (q ⟨n, h⟩ : ℝ) else 0

def ratSeq (p : Σ N : ℕ, Fin N → ℚ) : RapidDecrease :=
  mk (truncSeq p.1 p.2) (mem_rapidDecreaseSubmodule_of_eventually_zero (N := p.1) fun n hn => by
    simp [truncSeq, not_lt.2 hn])

@[simp] theorem ratSeq_seq (p : Σ N : ℕ, Fin N → ℚ) : (ratSeq p).seq = truncSeq p.1 p.2 := rfl

theorem exists_ratSeq_near (x : RapidDecrease) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : (Σ N : ℕ, Fin N → ℚ), rapidSeminorm K (ratSeq p - x) < ε := by
  set g : ℕ → ℝ := fun n => (rapidWeight K n * x.seq n) ^ 2 with hg
  have hε2 : 0 < ε ^ 2 / 2 := by positivity
  obtain ⟨N, hN⟩ := ((tendsto_sum_nat_add g).eventually (gt_mem_nhds hε2)).exists
  set W := rapidWeight K N with hWdef
  have hW : 0 < W := rapidWeight_pos K N
  set η : ℝ := ε / (2 * ((N : ℝ) + 1) * W) with hηdef
  have hη : 0 < η := by positivity
  have hq : ∀ n : Fin N, ∃ q : ℚ, |(q : ℝ) - x.seq n| < η := by
    intro n
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show x.seq n - η < x.seq n + η by linarith)
    exact ⟨q, by rw [abs_lt]; constructor <;> linarith⟩
  choose q hq using hq
  refine ⟨⟨N, q⟩, ?_⟩
  set y := ratSeq ⟨N, q⟩ - x with hy
  set h : ℕ → ℝ := fun n => (rapidWeight K n * y.seq n) ^ 2 with hh
  have hsum : Summable h := lp_summable_sq (weightLp K y)
  have hsq : rapidSeminorm K y ^ 2 = ∑ n ∈ Finset.range N, h n + ∑' k, h (k + N) := by
    rw [rapidSeminorm_sq_eq_tsum, hsum.sum_add_tsum_nat_add N]
  have htail : ∑' k, h (k + N) = ∑' k, g (k + N) := by
    congr 1; funext k
    have hk : ¬ (k + N < N) := by omega
    simp only [hh, hg, hy, seq_sub, Pi.sub_apply, ratSeq_seq, truncSeq, hk, ↓reduceDIte]
    ring
  have hhead : ∑ n ∈ Finset.range N, h n ≤ ∑ n ∈ Finset.range N, (W * η) ^ 2 := by
    apply Finset.sum_le_sum
    intro n hn
    have hnN : n < N := Finset.mem_range.1 hn
    simp only [hh, hy, seq_sub, Pi.sub_apply, ratSeq_seq, truncSeq, hnN, ↓reduceDIte]
    have hwle : rapidWeight K n ≤ W := rapidWeight_le K hnN.le
    have hd := hq ⟨n, hnN⟩
    have habs : |rapidWeight K n * ((q ⟨n, hnN⟩ : ℝ) - x.seq n)| ≤ W * η := by
      rw [abs_mul, abs_of_pos (rapidWeight_pos K n)]
      exact mul_le_mul hwle hd.le (abs_nonneg _) hW.le
    calc (rapidWeight K n * ((q ⟨n, hnN⟩ : ℝ) - x.seq n)) ^ 2
        = |rapidWeight K n * ((q ⟨n, hnN⟩ : ℝ) - x.seq n)| ^ 2 := (sq_abs _).symm
      _ ≤ (W * η) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hheadval : ∑ n ∈ Finset.range N, (W * η) ^ 2 ≤ ε ^ 2 / 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hWη : W * η = ε / (2 * ((N : ℝ) + 1)) := by
      rw [hηdef]; field_simp
    rw [hWη, div_pow]
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have hε0 : 0 ≤ ε ^ 2 := by positivity
    have hN2 : (N : ℝ) * 2 ≤ (2 * ((N : ℝ) + 1)) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hN2 hε0]
  have hlt : rapidSeminorm K y ^ 2 < ε ^ 2 := by
    rw [hsq, htail]
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt

end RapidDecrease

theorem separableSpace_rapidDecrease : TopologicalSpace.SeparableSpace RapidDecrease := by
  refine ⟨⟨Set.range ratSeq, Set.countable_range _, fun x => ?_⟩⟩
  rw [mem_closure_iff_nhds]
  intro t ht
  obtain ⟨s, r, hr, hsub⟩ := (withSeminorms_rapidSeminorm.mem_nhds_iff x t).1 ht
  obtain ⟨p, hp⟩ := exists_ratSeq_near x (s.sup id) hr
  refine ⟨ratSeq p, hsub ?_, p, rfl⟩
  rw [Seminorm.mem_ball]
  have hle : s.sup rapidSeminorm ≤ rapidSeminorm (s.sup id) :=
    Finset.sup_le fun j hj => rapidSeminorm_monotone (Finset.le_sup (f := id) hj)
  exact lt_of_le_of_lt (Seminorm.le_def.1 hle _) hp

instance : TopologicalSpace.SeparableSpace RapidDecrease := separableSpace_rapidDecrease

theorem rapidSeminorm_zero_eq_zero_iff (x : RapidDecrease) :
    rapidSeminorm 0 x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [rapidSeminorm_apply, norm_eq_zero] at h
    apply RapidDecrease.ext
    funext n
    have := congrArg (fun f : lp (fun _ : ℕ => ℝ) 2 => f n) h
    simpa [rapidWeight] using this
  · rintro rfl
    simp

instance : T2Space RapidDecrease := by
  rw [IsTopologicalAddGroup.t2Space_iff_zero_closed]
  have : ({0} : Set RapidDecrease) = rapidSeminorm 0 ⁻¹' {0} := by
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_preimage, rapidSeminorm_zero_eq_zero_iff]
  rw [this]
  exact isClosed_singleton.preimage (withSeminorms_rapidSeminorm.continuous_seminorm 0)

theorem minlos_rapidDecrease (μ : CylindricalMeasure RapidDecrease)
    (hcont : Continuous μ.charFn) :
    ∃ ν : MeasureTheory.Measure (WeakDual ℝ RapidDecrease),
      MeasureTheory.IsProbabilityMeasure ν ∧ CylindricalMeasure.Extends ν μ :=
  minlos_extension μ hcont

namespace RapidDecrease

def unitSeq (n : ℕ) : RapidDecrease :=
  mk (Pi.single n 1) (mem_rapidDecreaseSubmodule_of_eventually_zero (N := n + 1) fun m hm => by
    rw [Pi.single_apply]; split_ifs with h
    · omega
    · rfl)

@[simp] theorem unitSeq_seq (n : ℕ) : (unitSeq n).seq = Pi.single n 1 := rfl

theorem weightLp_unitSeq (k n : ℕ) :
    weightLp k (unitSeq n) = rapidWeight k n • lp.single (E := fun _ : ℕ => ℝ) 2 n 1 := by
  apply lp.ext; funext m
  rw [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, weightLp_apply, unitSeq_seq,
    Pi.single_apply, smul_eq_mul]
  split_ifs with h
  · subst h; rfl
  · simp

theorem weightLp_normalized_unitSeq (k n : ℕ) :
    weightLp k ((rapidWeight k n)⁻¹ • unitSeq n) = lp.single (E := fun _ : ℕ => ℝ) 2 n 1 := by
  rw [map_smul, weightLp_unitSeq, smul_smul, inv_mul_cancel₀ (rapidWeight_pos k n).ne',
    one_smul]

theorem rapidSeminorm_unitSeq (k n : ℕ) : rapidSeminorm k (unitSeq n) = rapidWeight k n := by
  rw [rapidSeminorm_apply, weightLp_unitSeq, norm_smul, lp.norm_single (by norm_num),
    Real.norm_eq_abs, abs_of_pos (rapidWeight_pos k n)]
  simp

theorem linearIndependent_unitSeq : LinearIndependent ℝ unitSeq := by
  apply LinearIndependent.of_comp seqLinear
  have h : (seqLinear ∘ unitSeq) = fun n : ℕ => (Pi.single n (1 : ℝ) : ℕ → ℝ) := rfl
  rw [h]
  exact Pi.linearIndependent_single_one ℕ ℝ

theorem not_finiteDimensional : ¬ FiniteDimensional ℝ RapidDecrease := fun _ =>
  Module.Finite.not_linearIndependent_of_infinite unitSeq linearIndependent_unitSeq

end RapidDecrease

theorem not_isHilbertSchmidtEmbedding_self (k : ℕ) :
    ¬ (rapidSeminorm k).IsHilbertSchmidtEmbedding (rapidSeminorm k) := by
  rintro ⟨-, C, hC⟩
  set m := ⌈C⌉₊ + 1 with hm
  let u : Fin m → RapidDecrease := fun i => (rapidWeight k i)⁻¹ • unitSeq i
  have hon : (rapidSeminorm k).IsOrthonormalSeq u := by
    intro i j
    rw [rapidSeminorm_innerProd, weightLp_normalized_unitSeq, weightLp_normalized_unitSeq,
      inner_single_single]
    simp [Fin.val_inj]
  have hnorm : ∀ i, rapidSeminorm k (u i) = 1 := by
    intro i
    rw [rapidSeminorm_apply, weightLp_normalized_unitSeq, lp.norm_single (by norm_num)]
    simp
  have hbound := hC m u hon
  simp only [hnorm, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hbound
  have hlt : C < (m : ℝ) := by
    rw [hm]; push_cast
    linarith [Nat.le_ceil C]
  linarith

theorem not_rapidSeminorm_succ_le (k : ℕ) : ¬ rapidSeminorm (k + 1) ≤ rapidSeminorm k := by
  intro h
  have h1 := Seminorm.le_def.1 h (unitSeq 1)
  rw [rapidSeminorm_unitSeq, rapidSeminorm_unitSeq, rapidWeight_succ] at h1
  have hp := rapidWeight_pos k 1
  norm_num at h1
  linarith

theorem not_isHilbertSchmidtEmbedding_reverse (k : ℕ) :
    ¬ (rapidSeminorm k).IsHilbertSchmidtEmbedding (rapidSeminorm (k + 1)) :=
  fun h => not_rapidSeminorm_succ_le k h.1

def ell2Cov : LinearMap.BilinForm ℝ RapidDecrease :=
  LinearMap.mk₂ ℝ (fun f g => ⟪weightLp 0 f, weightLp 0 g⟫_ℝ)
    (fun f f' g => by rw [map_add, inner_add_left])
    (fun c f g => by rw [map_smul, real_inner_smul_left, smul_eq_mul])
    (fun f g g' => by rw [map_add, inner_add_right])
    (fun c f g => by rw [map_smul, real_inner_smul_right, smul_eq_mul])

theorem ell2Cov_apply (f g : RapidDecrease) :
    ell2Cov f g = ⟪weightLp 0 f, weightLp 0 g⟫_ℝ := rfl

theorem ell2Cov_eq_tsum (f g : RapidDecrease) : ell2Cov f g = ∑' n, f.seq n * g.seq n := by
  rw [ell2Cov_apply, lp.inner_eq_tsum]
  congr 1; funext n
  simp [rapidWeight, mul_comm]

theorem ell2Cov_symm (f g : RapidDecrease) : ell2Cov f g = ell2Cov g f := by
  rw [ell2Cov_apply, ell2Cov_apply]; exact real_inner_comm _ _

theorem ell2Cov_self (f : RapidDecrease) : ell2Cov f f = rapidSeminorm 0 f ^ 2 := by
  rw [ell2Cov_apply, rapidSeminorm_apply]; exact real_inner_self_eq_norm_sq _

theorem ell2Cov_nonneg (f : RapidDecrease) : 0 ≤ ell2Cov f f := by
  rw [ell2Cov_self]; positivity

theorem continuous_ell2Cov_self : Continuous fun f : RapidDecrease => ell2Cov f f := by
  simp_rw [ell2Cov_self]
  exact (withSeminorms_rapidSeminorm.continuous_seminorm 0).pow 2

namespace RapidDecrease

def coord (n : ℕ) : RapidDecrease →ₗ[ℝ] ℝ := (LinearMap.proj n) ∘ₗ seqLinear

@[simp] theorem coord_apply (n : ℕ) (a : RapidDecrease) : coord n a = a.seq n := rfl

theorem continuous_coord (n : ℕ) : Continuous (coord n) := by
  refine withSeminorms_rapidSeminorm.continuous_real_rng (coord n) ⟨{0}, 1, fun x => ?_⟩
  rw [Finset.sup_singleton, one_smul, rapidSeminorm_apply]
  have h := lp.norm_apply_le_norm (by norm_num) (weightLp 0 x) n
  rw [weightLp_apply, Real.norm_eq_abs] at h
  simp only [rapidWeight, pow_zero, one_mul] at h
  exact (le_abs_self _).trans h

end RapidDecrease

def CylindricalMeasure.comapLinear {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) (μ : CylindricalMeasure F) :
    CylindricalMeasure E where
  marginal n f := μ.marginal n (fun i => L (f i))
  isProbabilityMeasure n f := μ.isProbabilityMeasure n _
  consistent f M := by
    have h := μ.consistent (fun i => L (f i)) M
    have hL : (fun j => L (∑ i, M j i • f i)) = fun j => ∑ i, M j i • L (f i) := by
      funext j; rw [map_sum]; simp only [map_smul]
    rw [hL]
    exact h

theorem CylindricalMeasure.charFn_comapLinear {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) (μ : CylindricalMeasure F) (f : E) :
    (μ.comapLinear L).charFn f = μ.charFn (L f) := rfl

def rankOneGaussian : CylindricalMeasure RapidDecrease :=
  CylindricalMeasure.gaussianLine.comapLinear (RapidDecrease.coord 0)

theorem rankOneGaussian_charFn (f : RapidDecrease) :
    rankOneGaussian.charFn f = Complex.exp (-(((f.seq 0 : ℝ) : ℂ) ^ 2) / 2) :=
  CylindricalMeasure.gaussianLine_charFn _

theorem continuous_rankOneGaussian_charFn : Continuous rankOneGaussian.charFn :=
  CylindricalMeasure.continuous_gaussianLine_charFn.comp (RapidDecrease.continuous_coord 0)

theorem minlos_rankOneGaussian :
    ∃ ν : MeasureTheory.Measure (WeakDual ℝ RapidDecrease),
      MeasureTheory.IsProbabilityMeasure ν ∧
      CylindricalMeasure.Extends ν rankOneGaussian ∧ ν ≠ MeasureTheory.Measure.dirac 0 := by
  obtain ⟨ν, hprob, hν⟩ := minlos_rapidDecrease rankOneGaussian continuous_rankOneGaussian_charFn
  refine ⟨ν, hprob, hν, ?_⟩
  intro hzero
  have hchar := CylindricalMeasure.charFn_eq_charFunctional_of_extends ν rankOneGaussian hν
    (RapidDecrease.unitSeq 0)
  apply CylindricalMeasure.gaussianLine_charFn_one_ne_one
  have h1 : rankOneGaussian.charFn (RapidDecrease.unitSeq 0) =
      CylindricalMeasure.gaussianLine.charFn 1 := by
    rw [rankOneGaussian, CylindricalMeasure.charFn_comapLinear]
    congr 1
  rw [← h1, hchar, CylindricalMeasure.charFunctional, hzero]
  have hf : MeasureTheory.StronglyMeasurable
      (fun ω : WeakDual ℝ RapidDecrease =>
        Complex.exp (Complex.I * (ω (RapidDecrease.unitSeq 0) : ℂ))) :=
    (((Complex.measurable_ofReal.comp
      (WeakDual.measurable_eval (RapidDecrease.unitSeq 0))).const_mul
      Complex.I).cexp.stronglyMeasurable)
  rw [MeasureTheory.integral_dirac' _ (0 : WeakDual ℝ RapidDecrease) hf]
  change Complex.exp (Complex.I * (0 : ℂ)) = 1
  simp

example : (inferInstance : TopologicalSpace RapidDecrease) =
    (SeminormFamily.moduleFilterBasis (𝕜 := ℝ) rapidSeminorm).topology := rfl

example : rapidSeminorm 2 (RapidDecrease.unitSeq 3) = 16 := by
  rw [RapidDecrease.rapidSeminorm_unitSeq]; norm_num [rapidWeight]

example : rapidSeminorm 0 (RapidDecrease.unitSeq 5) = 1 := by
  rw [RapidDecrease.rapidSeminorm_unitSeq]; norm_num [rapidWeight]

example : ell2Cov (RapidDecrease.unitSeq 1) (RapidDecrease.unitSeq 1) = 1 := by
  rw [ell2Cov_self, RapidDecrease.rapidSeminorm_unitSeq]; norm_num [rapidWeight]

example : ell2Cov (RapidDecrease.unitSeq 1) (RapidDecrease.unitSeq 2) = 0 := by
  rw [ell2Cov_apply, RapidDecrease.weightLp_unitSeq, RapidDecrease.weightLp_unitSeq,
    real_inner_smul_left, real_inner_smul_right, RapidDecrease.inner_single_single]
  norm_num

example : IsHilbertNuclear RapidDecrease := inferInstance
example : TopologicalSpace.SeparableSpace RapidDecrease := inferInstance
example : IsTopologicalAddGroup RapidDecrease := inferInstance
example : ContinuousSMul ℝ RapidDecrease := inferInstance

assert_no_sorry isHilbertNuclear_rapidDecrease
assert_no_sorry separableSpace_rapidDecrease
assert_no_sorry minlos_rapidDecrease
assert_no_sorry minlos_rankOneGaussian

assert_pure_kernel rapidSeminorm_isHilbertian
assert_pure_kernel rapidSeminorm_innerProd
assert_pure_kernel rapidSeminorm_mono
assert_pure_kernel rapidSeminorm_isHilbertSchmidtEmbedding
assert_pure_kernel isHilbertNuclear_rapidDecrease
assert_pure_kernel RapidDecrease.exists_ratSeq_near
assert_pure_kernel separableSpace_rapidDecrease
assert_pure_kernel rapidSeminorm_zero_eq_zero_iff
assert_pure_kernel continuous_weightLp
assert_pure_kernel minlos_rapidDecrease
assert_pure_kernel RapidDecrease.linearIndependent_unitSeq
assert_pure_kernel RapidDecrease.not_finiteDimensional
assert_pure_kernel not_isHilbertSchmidtEmbedding_self
assert_pure_kernel not_isHilbertSchmidtEmbedding_reverse
assert_pure_kernel ell2Cov_eq_tsum
assert_pure_kernel ell2Cov_symm
assert_pure_kernel ell2Cov_nonneg
assert_pure_kernel continuous_ell2Cov_self
assert_pure_kernel RapidDecrease.continuous_coord
assert_pure_kernel CylindricalMeasure.charFn_comapLinear
assert_pure_kernel rankOneGaussian_charFn
assert_pure_kernel continuous_rankOneGaussian_charFn
assert_pure_kernel minlos_rankOneGaussian

end PhysProof
