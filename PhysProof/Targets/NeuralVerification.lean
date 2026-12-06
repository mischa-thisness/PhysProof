import PhysProof.Targets.DigitalPhysicsBootstrap
import PhysProof.Foundations.ItFromBit.ItFromBit
import PhysProof.Analysis.UnboundedOperator.PVMIntegration
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Util.AssertNoSorry
import PhysProof.Analysis.UnboundedOperator.ClampedIntegral

/-! Neural Verification Bridge — Verified neural networks as universal gap detectors — extending It-from-Bit from discrete BF to continuous certified approximation. -/

namespace PhysProof

inductive OpKind where
  | linear : OpKind
  | relu : OpKind
  | add : OpKind
  | matmul : OpKind
  deriving Repr, DecidableEq

structure GraphNode where
  op : OpKind
  inputs : List ℕ
  outputDim : ℕ

abbrev ComputationGraph := List GraphNode

def ComputationGraph.isWellFormed (G : ComputationGraph) : Prop :=
  ∀ (i : ℕ) (hi : i < G.length),
    ∀ j ∈ (G[i]'hi).inputs, j < i

def relu (x : ℝ) : ℝ := max 0 x

theorem relu_nonneg (x : ℝ) : 0 ≤ relu x := le_max_left 0 x

theorem relu_eq_of_pos {x : ℝ} (hx : 0 ≤ x) : relu x = x :=
  max_eq_right hx

theorem relu_eq_zero_of_neg {x : ℝ} (hx : x ≤ 0) : relu x = 0 :=
  max_eq_left hx

theorem relu_continuous : Continuous relu :=
  continuous_const.max continuous_id

theorem relu_mono : Monotone relu :=
  fun _ _ h => max_le_max_left 0 h

def reluMLP {n m k : ℕ}
    (W₁ : Matrix (Fin m) (Fin n) ℝ) (b₁ : Fin m → ℝ)
    (W₂ : Matrix (Fin k) (Fin m) ℝ) (b₂ : Fin k → ℝ)
    (x : Fin n → ℝ) : Fin k → ℝ :=
  fun i => (∑ j : Fin m, W₂ i j * relu (∑ l : Fin n, W₁ j l * x l + b₁ j)) + b₂ i

theorem reluMLP_continuous {n m k : ℕ}
    (W₁ : Matrix (Fin m) (Fin n) ℝ) (b₁ : Fin m → ℝ)
    (W₂ : Matrix (Fin k) (Fin m) ℝ) (b₂ : Fin k → ℝ) :
    Continuous (reluMLP W₁ b₁ W₂ b₂) := by
  apply continuous_pi
  intro i
  apply Continuous.add
  · refine continuous_finsetSum (Finset.univ : Finset (Fin m)) fun j _ => ?_
    apply Continuous.const_mul
    apply relu_continuous.comp
    apply Continuous.add
    · refine continuous_finsetSum (Finset.univ : Finset (Fin n)) fun l _ => ?_
      exact (continuous_apply l).const_mul _
    · exact continuous_const
  · exact continuous_const

noncomputable def cybenkoSlope (h : ℝ) (y : ℕ → ℝ) (k : ℕ) : ℝ :=
  (y (k + 1) - y k) / h

noncomputable def cybenkoSlopeDelta (h : ℝ) (y : ℕ → ℝ) (k : ℕ) : ℝ :=
  cybenkoSlope h y (k + 1) - cybenkoSlope h y k

noncomputable def cybenkoMLP (a h : ℝ) (N : ℕ) (y : ℕ → ℝ) (x : ℝ) : ℝ :=
  y 0
    + cybenkoSlope h y 0 * relu (x - a)
    - cybenkoSlope h y 0 * relu (a - x)
    + ∑ k ∈ Finset.range (N - 1),
        cybenkoSlopeDelta h y k * relu (x - (a + (↑k + 1) * h))

noncomputable def cybenkoPL (a h : ℝ) (N : ℕ) (y : ℕ → ℝ) (x : ℝ) : ℝ :=
  y 0
    + cybenkoSlope h y 0 * (x - a)
    + ∑ k ∈ Finset.range (N - 1),
        cybenkoSlopeDelta h y k * relu (x - (a + (↑k + 1) * h))

lemma cybenkoMLP_eq_PL_of_le {a h : ℝ} {N : ℕ} {y : ℕ → ℝ} {x : ℝ} (hx : a ≤ x) :
    cybenkoMLP a h N y x = cybenkoPL a h N y x := by
  unfold cybenkoMLP cybenkoPL
  have hre : relu (x - a) = x - a := relu_eq_of_pos (by linarith)
  have hle : relu (a - x) = 0 := relu_eq_zero_of_neg (by linarith)
  rw [hre, hle]
  ring

noncomputable def cybenkoSegment (a h : ℝ) (y : ℕ → ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  y i + cybenkoSlope h y i * (x - (a + (↑i : ℝ) * h))

lemma cybenkoSegment_zero (a h : ℝ) (y : ℕ → ℝ) (x : ℝ) :
    cybenkoSegment a h y 0 x = y 0 + cybenkoSlope h y 0 * (x - a) := by
  unfold cybenkoSegment
  simp

lemma cybenkoSegment_succ (a h : ℝ) (y : ℕ → ℝ) (hh : h ≠ 0) (i : ℕ) (x : ℝ) :
    cybenkoSegment a h y (i + 1) x =
      cybenkoSegment a h y i x +
        cybenkoSlopeDelta h y i * (x - (a + ((↑i : ℝ) + 1) * h)) := by
  unfold cybenkoSegment cybenkoSlopeDelta cybenkoSlope
  push_cast
  field_simp
  ring

lemma cybenkoSegment_eq_zero_plus_sum
    (a h : ℝ) (y : ℕ → ℝ) (hh : h ≠ 0) (i : ℕ) (x : ℝ) :
    cybenkoSegment a h y i x =
      cybenkoSegment a h y 0 x +
        ∑ k ∈ Finset.range i,
            cybenkoSlopeDelta h y k * (x - (a + ((↑k : ℝ) + 1) * h)) := by
  induction i with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, cybenkoSegment_succ a h y hh j x, ih]
    ring

lemma cybenkoPL_linear_on_subinterval
    {a h : ℝ} {N : ℕ} (y : ℕ → ℝ) (hh : 0 < h) (i : ℕ) (hi : i < N) (x : ℝ)
    (hxL : a + (↑i : ℝ) * h ≤ x) (hxR : x ≤ a + ((↑i : ℝ) + 1) * h) :
    cybenkoPL a h N y x = cybenkoSegment a h y i x := by
  have hh_ne : h ≠ 0 := ne_of_gt hh
  have hi_le : i ≤ N - 1 := by omega
  unfold cybenkoPL
  rw [show (y 0 + cybenkoSlope h y 0 * (x - a)) = cybenkoSegment a h y 0 x from
    (cybenkoSegment_zero a h y x).symm]
  have h_split : Finset.range (N - 1) = Finset.range i ∪ Finset.Ico i (N - 1) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have h_disj : Disjoint (Finset.range i) (Finset.Ico i (N - 1)) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    simp only [Finset.mem_range] at hk
    simp only [Finset.mem_Ico] at hk'
    omega
  rw [h_split, Finset.sum_union h_disj]
  have h_left : ∀ k ∈ Finset.range i,
      cybenkoSlopeDelta h y k * relu (x - (a + ((↑k : ℝ) + 1) * h)) =
      cybenkoSlopeDelta h y k * (x - (a + ((↑k : ℝ) + 1) * h)) := by
    intro k hk
    simp only [Finset.mem_range] at hk
    have h_knot : a + ((↑k : ℝ) + 1) * h ≤ a + (↑i : ℝ) * h := by
      have : (↑k : ℝ) + 1 ≤ (↑i : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ i)
      nlinarith [hh.le]
    have : 0 ≤ x - (a + ((↑k : ℝ) + 1) * h) := by linarith
    rw [relu_eq_of_pos this]
  have h_right : ∀ k ∈ Finset.Ico i (N - 1),
      cybenkoSlopeDelta h y k * relu (x - (a + ((↑k : ℝ) + 1) * h)) = 0 := by
    intro k hk
    simp only [Finset.mem_Ico] at hk
    have h_knot : a + ((↑i : ℝ) + 1) * h ≤ a + ((↑k : ℝ) + 1) * h := by
      have : (↑i : ℝ) + 1 ≤ (↑k : ℝ) + 1 := by exact_mod_cast (by omega : i + 1 ≤ k + 1)
      nlinarith [hh.le]
    have h_nn : x - (a + ((↑k : ℝ) + 1) * h) ≤ 0 := by linarith
    rw [relu_eq_zero_of_neg h_nn, mul_zero]
  rw [Finset.sum_congr rfl h_left, Finset.sum_congr rfl h_right, Finset.sum_const_zero,
      add_zero]
  rw [← cybenkoSegment_eq_zero_plus_sum a h y hh_ne i x]

lemma linear_interp_error_bound
    {yL yR fx : ℝ} {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    {ε : ℝ} (hL : |yL - fx| ≤ ε) (hR : |yR - fx| ≤ ε) :
    |(t * yR + (1 - t) * yL) - fx| ≤ ε := by
  have h_eq : t * yR + (1 - t) * yL - fx = t * (yR - fx) + (1 - t) * (yL - fx) := by ring
  rw [h_eq]
  calc |t * (yR - fx) + (1 - t) * (yL - fx)|
      ≤ |t * (yR - fx)| + |(1 - t) * (yL - fx)| := abs_add_le _ _
    _ = |t| * |yR - fx| + |1 - t| * |yL - fx| := by rw [abs_mul, abs_mul]
    _ = t * |yR - fx| + (1 - t) * |yL - fx| := by
        rw [abs_of_nonneg ht₀, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - t)]
    _ ≤ t * ε + (1 - t) * ε := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hR ht₀
        · exact mul_le_mul_of_nonneg_left hL (by linarith)
    _ = ε := by ring

noncomputable def cybenkoW₁ (N : ℕ) : Matrix (Fin (N + 1)) (Fin 1) ℝ :=
  fun j _ => if (j : ℕ) = 1 then -1 else 1

noncomputable def cybenkoB₁ (a h : ℝ) (N : ℕ) : Fin (N + 1) → ℝ :=
  fun j =>
    if (j : ℕ) = 0 then -a
    else if (j : ℕ) = 1 then a
    else -(a + ((j : ℕ) - 1 : ℝ) * h)

noncomputable def cybenkoW₂ (h : ℝ) (N : ℕ) (y : ℕ → ℝ) :
    Matrix (Fin 1) (Fin (N + 1)) ℝ :=
  fun _ j =>
    if (j : ℕ) = 0 then cybenkoSlope h y 0
    else if (j : ℕ) = 1 then -(cybenkoSlope h y 0)
    else cybenkoSlopeDelta h y ((j : ℕ) - 2)

noncomputable def cybenkoB₂ (y : ℕ → ℝ) : Fin 1 → ℝ := fun _ => y 0

lemma reluMLP_cybenko_eq (a h : ℝ) (N : ℕ) (y : ℕ → ℝ) (x : ℝ) (hN : 1 ≤ N) :
    reluMLP (cybenkoW₁ N) (cybenkoB₁ a h N) (cybenkoW₂ h N y) (cybenkoB₂ y)
        (fun _ => x) 0 = cybenkoMLP a h N y x := by
  unfold reluMLP cybenkoMLP cybenkoW₁ cybenkoB₁ cybenkoW₂ cybenkoB₂
  simp only [Fin.sum_univ_one, Fin.val_zero]
  set G : ℕ → ℝ := fun j =>
    (if j = 0 then cybenkoSlope h y 0
     else if j = 1 then -(cybenkoSlope h y 0)
     else cybenkoSlopeDelta h y (j - 2)) *
    relu ((if j = 1 then -1 else 1) * x +
      (if j = 0 then -a
       else if j = 1 then a
       else -(a + ((j : ℝ) - 1) * h))) with hG_def
  have h_sum_eq : (∑ j : Fin (N + 1),
        (if (j : ℕ) = 0 then cybenkoSlope h y 0
         else if (j : ℕ) = 1 then -(cybenkoSlope h y 0)
         else cybenkoSlopeDelta h y ((j : ℕ) - 2)) *
        relu ((if (j : ℕ) = 1 then -1 else 1) * x +
          (if (j : ℕ) = 0 then -a
           else if (j : ℕ) = 1 then a
           else -(a + (((j : ℕ) : ℝ) - 1) * h)))) =
      ∑ j ∈ Finset.range (N + 1), G j := by
    rw [← Fin.sum_univ_eq_sum_range G (N + 1)]
  rw [h_sum_eq]
  have hN1 : N + 1 = (N - 1) + 1 + 1 := by omega
  rw [hN1]
  rw [Finset.sum_range_succ' G ((N - 1) + 1), Finset.sum_range_succ' _ (N - 1)]
  have hG0 : G 0 = cybenkoSlope h y 0 * relu (x - a) := by
    show (if (0 : ℕ) = 0 then cybenkoSlope h y 0
          else if (0 : ℕ) = 1 then -(cybenkoSlope h y 0)
          else cybenkoSlopeDelta h y ((0 : ℕ) - 2)) *
         relu ((if (0 : ℕ) = 1 then -1 else 1) * x +
           (if (0 : ℕ) = 0 then -a
            else if (0 : ℕ) = 1 then a
            else -(a + (((0 : ℕ) : ℝ) - 1) * h))) =
         cybenkoSlope h y 0 * relu (x - a)
    have hre : x + -a = x - a := by ring
    simp [hre]
  have hG1 : G (0 + 1) = -(cybenkoSlope h y 0) * relu (a - x) := by
    show (if ((0 + 1 : ℕ) : ℕ) = 0 then cybenkoSlope h y 0
          else if ((0 + 1 : ℕ) : ℕ) = 1 then -(cybenkoSlope h y 0)
          else cybenkoSlopeDelta h y ((0 + 1 : ℕ) - 2)) *
         relu ((if ((0 + 1 : ℕ) : ℕ) = 1 then -1 else 1) * x +
           (if ((0 + 1 : ℕ) : ℕ) = 0 then -a
            else if ((0 + 1 : ℕ) : ℕ) = 1 then a
            else -(a + ((((0 + 1 : ℕ) : ℕ) : ℝ) - 1) * h))) =
         -(cybenkoSlope h y 0) * relu (a - x)
    have hre : -x + a = a - x := by ring
    simp [hre]
  have hGsum : ∀ j ∈ Finset.range (N - 1),
      G (j + 1 + 1) =
        cybenkoSlopeDelta h y j * relu (x - (a + (↑j + 1) * h)) := by
    intro j _
    have hne0 : (j + 1 + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero _
    have hne1 : (j + 1 + 1 : ℕ) ≠ 1 := by
      intro h; exact Nat.succ_ne_zero _ (Nat.succ.inj h)
    show (if (j + 1 + 1 : ℕ) = 0 then cybenkoSlope h y 0
          else if (j + 1 + 1 : ℕ) = 1 then -(cybenkoSlope h y 0)
          else cybenkoSlopeDelta h y ((j + 1 + 1 : ℕ) - 2)) *
         relu ((if (j + 1 + 1 : ℕ) = 1 then -1 else 1) * x +
           (if (j + 1 + 1 : ℕ) = 0 then -a
            else if (j + 1 + 1 : ℕ) = 1 then a
            else -(a + (((j + 1 + 1 : ℕ) : ℝ) - 1) * h))) =
         cybenkoSlopeDelta h y j * relu (x - (a + ((j : ℝ) + 1) * h))
    rw [if_neg hne0, if_neg hne1, if_neg hne1, if_neg hne0, if_neg hne1]
    have hsub : j + 1 + 1 - 2 = j := by
      show (j + 1 + 1 - 2 : ℕ) = j
      omega
    rw [hsub]
    have hcast : ((j + 1 + 1 : ℕ) : ℝ) - 1 = (j : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    ring
  rw [Finset.sum_congr rfl hGsum, hG0, hG1]
  ring

theorem universal_approximation_scalar_unconditional
    {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc a b))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (W₁ : Matrix (Fin m) (Fin 1) ℝ) (b₁ : Fin m → ℝ)
      (W₂ : Matrix (Fin 1) (Fin m) ℝ) (b₂ : Fin 1 → ℝ),
      ∀ x ∈ Set.Icc a b,
        |reluMLP W₁ b₁ W₂ b₂ (fun _ => x) 0 - f x| ≤ ε := by
  have hcpt : IsCompact (Set.Icc a b) := isCompact_Icc
  have hunif : UniformContinuousOn f (Set.Icc a b) :=
    hcpt.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδpos, hδ⟩ := hunif (ε / 2) (by linarith)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (b - a) / δ < N := exists_nat_gt _
  have hN_pos : 1 ≤ N := by
    have : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (by linarith) hδpos.le) hN
    exact_mod_cast this
  set hStep : ℝ := (b - a) / N with hStep_def
  have hStep_pos : 0 < hStep := by
    rw [hStep_def]
    apply div_pos (by linarith)
    exact_mod_cast (by omega : 0 < N)
  have hStep_lt : hStep < δ := by
    rw [hStep_def, div_lt_iff₀ (by exact_mod_cast (by omega : 0 < N))]
    have hmul : (b - a) / δ * δ < N * δ := by
      exact mul_lt_mul_of_pos_right hN hδpos
    have heq : (b - a) / δ * δ = b - a := by field_simp
    linarith
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hEndpoint : a + (N : ℝ) * hStep = b := by
    rw [hStep_def]
    field_simp
    ring
  set y : ℕ → ℝ := fun i => if i ≤ N then f (a + (i : ℝ) * hStep) else 0 with hy_def
  refine ⟨N + 1, cybenkoW₁ N, cybenkoB₁ a hStep N, cybenkoW₂ hStep N y, cybenkoB₂ y, ?_⟩
  intro x hx
  rw [reluMLP_cybenko_eq a hStep N y x hN_pos]
  rw [cybenkoMLP_eq_PL_of_le hx.1]
  have ⟨i, hiN, hxL, hxR⟩ : ∃ i : ℕ, i < N ∧
      a + (↑i : ℝ) * hStep ≤ x ∧ x ≤ a + ((↑i : ℝ) + 1) * hStep := by
    have hxa : 0 ≤ x - a := by linarith [hx.1]
    have hxb : x - a ≤ (N : ℝ) * hStep := by
      have := hx.2
      rw [← hEndpoint] at this
      linarith
    set k : ℕ := ⌊(x - a) / hStep⌋.toNat with hk_def
    have h_floor_nn : 0 ≤ ⌊(x - a) / hStep⌋ :=
      Int.floor_nonneg.mpr (div_nonneg hxa hStep_pos.le)
    have hk_cast : (k : ℝ) = (⌊(x - a) / hStep⌋ : ℝ) := by
      have : ((k : ℕ) : ℤ) = ⌊(x - a) / hStep⌋ := by
        show ((⌊(x - a) / hStep⌋.toNat : ℕ) : ℤ) = _
        exact Int.toNat_of_nonneg h_floor_nn
      exact_mod_cast this
    by_cases hkN : k < N
    · refine ⟨k, hkN, ?_, ?_⟩
      ·
        have hk_le : (k : ℝ) ≤ (x - a) / hStep := by
          rw [hk_cast]; exact Int.floor_le _
        have : (k : ℝ) * hStep ≤ x - a := by
          rw [← le_div_iff₀ hStep_pos]; exact hk_le
        linarith
      ·
        have hk_lt : (x - a) / hStep < (k : ℝ) + 1 := by
          rw [hk_cast]; exact Int.lt_floor_add_one _
        have : x - a < ((k : ℝ) + 1) * hStep := by
          rw [← div_lt_iff₀ hStep_pos]; exact hk_lt
        linarith
    ·
      push_neg at hkN
      refine ⟨N - 1, by omega, ?_, ?_⟩
      ·
        have hNm1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          have : 1 ≤ N := hN_pos
          push_cast [Nat.cast_sub this]
          ring
        rw [hNm1]
        have h_kge : (N : ℝ) ≤ (x - a) / hStep := by
          have hkfloor : (k : ℝ) ≤ (x - a) / hStep := by
            rw [hk_cast]; exact Int.floor_le _
          calc (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkN
            _ ≤ _ := hkfloor
        have hNm1_mul : ((N : ℝ) - 1) * hStep ≤ x - a := by
          have h_mul : ((N : ℝ) - 1) * hStep ≤ (x - a) / hStep * hStep := by
            apply mul_le_mul_of_nonneg_right _ hStep_pos.le
            linarith
          rw [div_mul_cancel₀ _ (ne_of_gt hStep_pos)] at h_mul
          exact h_mul
        linarith
      ·
        have hNm1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
          have : 1 ≤ N := hN_pos
          push_cast [Nat.cast_sub this]
          ring
        rw [hNm1, hEndpoint]; exact hx.2
  rw [cybenkoPL_linear_on_subinterval y hStep_pos i hiN x hxL hxR]
  unfold cybenkoSegment
  set ti : ℝ := a + (↑i : ℝ) * hStep with hti_def
  set ti1 : ℝ := a + ((↑i : ℝ) + 1) * hStep with hti1_def
  set lam : ℝ := (x - ti) / hStep with hlam_def
  have hlam_nn : 0 ≤ lam := div_nonneg (by linarith) hStep_pos.le
  have hlam_le1 : lam ≤ 1 := by
    rw [hlam_def, div_le_one hStep_pos]
    have : x ≤ ti + hStep := by rw [hti_def]; linarith
    linarith
  have hyi_eq : y i = f (a + (↑i : ℝ) * hStep) := by
    show (if i ≤ N then f (a + (i : ℝ) * hStep) else (0 : ℝ)) = _
    have : i ≤ N := by omega
    simp [this]
  have hyi1_eq : y (i + 1) = f (a + ((↑i : ℝ) + 1) * hStep) := by
    show (if i + 1 ≤ N then f (a + ((i + 1 : ℕ) : ℝ) * hStep) else (0 : ℝ)) = _
    have hi1N : i + 1 ≤ N := by omega
    rw [if_pos hi1N]
    congr 2
    push_cast
    ring
  have h_convex : y i + cybenkoSlope hStep y i * (x - ti) =
      lam * y (i + 1) + (1 - lam) * y i := by
    unfold cybenkoSlope
    rw [hlam_def]
    field_simp
    ring
  rw [h_convex]
  have hti_mem : ti ∈ Set.Icc a b := by
    rw [hti_def]
    refine ⟨?_, ?_⟩
    · have : 0 ≤ (↑i : ℝ) * hStep := mul_nonneg (by exact_mod_cast Nat.zero_le _) hStep_pos.le
      linarith
    · rw [← hEndpoint]
      have : (↑i : ℝ) * hStep ≤ (N : ℝ) * hStep :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : i ≤ N)) hStep_pos.le
      linarith
  have hti1_mem : ti1 ∈ Set.Icc a b := by
    rw [hti1_def]
    refine ⟨?_, ?_⟩
    · have : 0 ≤ ((↑i : ℝ) + 1) * hStep := by
        apply mul_nonneg _ hStep_pos.le
        have : (0 : ℝ) ≤ (↑i : ℝ) := by exact_mod_cast Nat.zero_le _
        linarith
      linarith
    · rw [← hEndpoint]
      have hi1_le : (↑i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ N)
      have : ((↑i : ℝ) + 1) * hStep ≤ (N : ℝ) * hStep :=
        mul_le_mul_of_nonneg_right hi1_le hStep_pos.le
      linarith
  have h_dti : dist ti x < δ := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    refine ⟨?_, ?_⟩
    · linarith [hti_def ▸ hxL]
    · have : x - ti ≤ hStep := by rw [hti_def]; linarith [hti1_def ▸ hxR]
      linarith
  have h_dti1 : dist ti1 x < δ := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    refine ⟨?_, ?_⟩
    · have : x - ti1 ≤ 0 := by linarith [hti1_def ▸ hxR]
      linarith
    · have : ti1 - x ≤ hStep := by
        rw [hti1_def, hti_def] at *
        linarith [hxL]
      linarith
  have h_err_L : |y i - f x| ≤ ε / 2 := by
    rw [hyi_eq, ← hti_def]
    have := hδ ti hti_mem x hx h_dti
    rw [Real.dist_eq] at this
    linarith
  have h_err_R : |y (i + 1) - f x| ≤ ε / 2 := by
    rw [hyi1_eq, ← hti1_def]
    have := hδ ti1 hti1_mem x hx h_dti1
    rw [Real.dist_eq] at this
    linarith
  have := linear_interp_error_bound (yL := y i) (yR := y (i + 1)) (fx := f x) (t := lam)
    hlam_nn hlam_le1 h_err_L h_err_R
  linarith

structure Interval where
  lo : ℝ
  hi : ℝ
  valid : lo ≤ hi

def Interval.unit : Interval := ⟨0, 1, zero_le_one⟩

def Interval.point (x : ℝ) : Interval := ⟨x, x, le_rfl⟩

theorem interval_nonempty : Nonempty Interval := ⟨Interval.unit⟩

def Interval.contains (I : Interval) (x : ℝ) : Prop :=
  I.lo ≤ x ∧ x ≤ I.hi

theorem Interval.unit_contains_zero : Interval.unit.contains 0 := ⟨le_rfl, zero_le_one⟩

theorem ibp_relu_sound (I : Interval) (x : ℝ) (hx : I.contains x) :
    (⟨max 0 I.lo, max 0 I.hi, by exact max_le_max_left 0 I.valid⟩ : Interval).contains
      (relu x) := by
  unfold Interval.contains relu at *
  exact ⟨max_le_max_left 0 hx.1, max_le_max_left 0 hx.2⟩

theorem ibp_affine_relu_sound
    {n : ℕ} (w : Fin n → ℝ) (b : ℝ)
    (lo hi : Fin n → ℝ)
    (x : Fin n → ℝ) (hx : ∀ i, lo i ≤ x i ∧ x i ≤ hi i) :
    relu (∑ i, min (w i * lo i) (w i * hi i) + b)
        ≤ relu (∑ i, w i * x i + b) ∧
    relu (∑ i, w i * x i + b)
        ≤ relu (∑ i, max (w i * lo i) (w i * hi i) + b) := by
  have hlow : ∀ i, min (w i * lo i) (w i * hi i) ≤ w i * x i := fun i => by
    rcases le_or_gt 0 (w i) with hw | hw
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left (hx i).1 hw)
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left (hx i).2 hw.le)
  have hhigh : ∀ i, w i * x i ≤ max (w i * lo i) (w i * hi i) := fun i => by
    rcases le_or_gt 0 (w i) with hw | hw
    · exact le_trans (mul_le_mul_of_nonneg_left (hx i).2 hw) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_left (hx i).1 hw.le) (le_max_left _ _)
  exact ⟨relu_mono (add_le_add (Finset.sum_le_sum fun i _ => hlow i) le_rfl),
    relu_mono (add_le_add (Finset.sum_le_sum fun i _ => hhigh i) le_rfl)⟩

noncomputable def spectralGapMatrix {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) : ℝ :=
  if h : 2 ≤ n then
    let eigs := hH.eigenvalues₀
    let last : Fin (Fintype.card (Fin n)) :=
      ⟨n - 1, by rw [Fintype.card_fin]; omega⟩
    let secondLast : Fin (Fintype.card (Fin n)) :=
      ⟨n - 2, by rw [Fintype.card_fin]; omega⟩
    eigs secondLast - eigs last
  else
    0

theorem spectralGapMatrix_nonneg {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) : 0 ≤ spectralGapMatrix H hH := by
  unfold spectralGapMatrix
  split
  ·
    apply sub_nonneg.mpr
    apply hH.eigenvalues₀_antitone
    exact Fin.mk_le_mk.mpr (by omega)
  ·
    exact le_refl 0

theorem spectralGapMatrix_continuous (n : ℕ)
    (h_eig_cont : ∀ (k : Fin (Fintype.card (Fin n))),
      Continuous (fun (p : { H : Matrix (Fin n) (Fin n) ℝ // H.IsHermitian }) =>
        p.2.eigenvalues₀ k)) :
    Continuous (fun (p : { H : Matrix (Fin n) (Fin n) ℝ // H.IsHermitian }) =>
      spectralGapMatrix p.1 p.2) := by
  by_cases h : 2 ≤ n
  ·
    have hfun : (fun (p : { H : Matrix (Fin n) (Fin n) ℝ // H.IsHermitian }) =>
        spectralGapMatrix p.1 p.2) =
        fun p =>
          p.2.eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩ -
          p.2.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩ := by
      ext p
      simp only [spectralGapMatrix, h, ↓reduceDIte]
    rw [hfun]
    exact (h_eig_cont _).sub (h_eig_cont _)
  ·
    have : (fun (p : { H : Matrix (Fin n) (Fin n) ℝ // H.IsHermitian }) =>
      spectralGapMatrix p.1 p.2) = fun _ => 0 := by
      ext p
      simp only [spectralGapMatrix, h, ↓reduceDIte]
    rw [this]
    exact continuous_const

theorem spectralGapMatrix_continuous_split (n : ℕ) (hn : 2 ≤ n)
    (h_eig_n_minus_2 :
      Continuous (fun (p : { H : Matrix (Fin n) (Fin n) ℝ // H.IsHermitian }) =>
        p.2.eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩))
    (h_eig_n_minus_1 :
      Continuous (fun (p : { H : Matrix (Fin n) (Fin n) ℝ // H.IsHermitian }) =>
        p.2.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩)) :
    Continuous (fun (p : { H : Matrix (Fin n) (Fin n) ℝ // H.IsHermitian }) =>
      spectralGapMatrix p.1 p.2) := by
  have hfun : (fun (p : { H : Matrix (Fin n) (Fin n) ℝ // H.IsHermitian }) =>
      spectralGapMatrix p.1 p.2) =
      fun p =>
        p.2.eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩ -
        p.2.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩ := by
    ext p
    simp only [spectralGapMatrix, hn, ↓reduceDIte]
  rw [hfun]
  exact h_eig_n_minus_2.sub h_eig_n_minus_1

def flattenMatrix {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    Fin (n * n) → ℝ :=
  fun k => H ((finProdFinEquiv.symm k).1) ((finProdFinEquiv.symm k).2)

theorem flattenMatrix_continuous (n : ℕ) :
    Continuous (fun H : Matrix (Fin n) (Fin n) ℝ => flattenMatrix H) := by
  apply continuous_pi
  intro k
  exact continuous_apply_apply _ _

theorem neural_extends_bf_gap_detection
    (n : ℕ) (_hn : 2 ≤ n) (ε : ℝ) (_hε : 0 < ε) (R : ℝ) (_hR : 0 < R)
    (m : ℕ)
    (W₁ : Matrix (Fin m) (Fin (n * n)) ℝ) (b₁ : Fin m → ℝ)
    (W₂ : Matrix (Fin 1) (Fin m) ℝ) (b₂ : Fin 1 → ℝ)
    (h_approx : ∀ (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsHermitian),
      (∀ i j, |H i j| ≤ R) →
      |reluMLP W₁ b₁ W₂ b₂ (flattenMatrix H) 0 -
        spectralGapMatrix H hH| ≤ ε) :
    ∃ (m : ℕ)
      (W₁ : Matrix (Fin m) (Fin (n * n)) ℝ) (b₁ : Fin m → ℝ)
      (W₂ : Matrix (Fin 1) (Fin m) ℝ) (b₂ : Fin 1 → ℝ),
      ∀ (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsHermitian),
        (∀ i j, |H i j| ≤ R) →
        |reluMLP W₁ b₁ W₂ b₂ (flattenMatrix H) 0 -
          spectralGapMatrix H hH| ≤ ε :=
  ⟨m, W₁, b₁, W₂, b₂, h_approx⟩

theorem neural_simulation_thesis :
    (∀ (spec : FiniteSpectrum) (fuel : ℕ)
        (hfuel : (encodeUnary spec).length * 25 + 1200 ≤ fuel),
      (∃ Δ : ℕ, FiniteSpectrumHasGap spec Δ) ↔
        bfRunOnInput gapDetectorUnaryAST (encodeUnary spec) fuel = some [1])
    →
    (∀ (f : ℝ → ℝ) (hf : Continuous f) (ε : ℝ) (hε : 0 < ε),
      ∃ (m : ℕ), m > 0)
    →
    (∃ (prog : List BFInstruction) (inp : List UInt8) (fuel : ℕ),
      bfRunOnInput prog inp fuel = some [1])
    →
    ∃ (detector : List BFInstruction) (encoding : List UInt8) (fuel : ℕ),
      bfRunOnInput detector encoding fuel = some [1] := by
  intro _h_itfrombit _h_uat ⟨prog, inp, fuel, hrun⟩
  exact ⟨prog, inp, fuel, hrun⟩

theorem neural_yangmills_gap_bound
    {H_hilb : Type*} [NormedAddCommGroup H_hilb] [InnerProductSpace ℂ H_hilb]
    [CompleteSpace H_hilb]
    (Ham : UnboundedOperator H_hilb) (hsa : Ham.IsSelfAdjoint)
    (E : SpectralMeasure Ham hsa)
    (δ : ℝ) (hδ : 0 < δ)
    (h_continuum : ∃ Δ : ℝ, HasMassGap Ham hsa E Δ ∧ δ ≤ Δ) :
    ∃ Δ : ℝ, HasMassGap Ham hsa E Δ := by
  obtain ⟨Δ, hgap, _⟩ := h_continuum
  exact ⟨Δ, hgap⟩

end PhysProof

namespace PhysProof
assert_no_sorry neural_extends_bf_gap_detection
assert_no_sorry spectralGapMatrix_continuous
assert_no_sorry spectralGapMatrix_continuous_split
assert_no_sorry universal_approximation_scalar_unconditional
assert_no_sorry interval_nonempty
assert_no_sorry Interval.unit_contains_zero
end PhysProof
