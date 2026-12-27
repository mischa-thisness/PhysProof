import PhysProof.Foundations.ItFromBit.BallPairGenerators
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Coupled balls have dimension three — For generators on two balls: a Lie algebra that keeps local chances nonnegative, contains a coupling, and whose turns generate all linear maps of each ball, forces 3. After Masanes et al. (2014). -/

namespace PhysProof.ItFromBit

attribute [local simp] FourForm.swap_apply

open Finset

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem exists_orthogonal {k : ℕ} (w : Fin k → EuclideanSpace ℝ n) (hk : k < Fintype.card n) :
    ∃ x ≠ 0, ∀ i, inner ℝ (w i) x = 0 := by
  let S := Submodule.span ℝ (Set.range w)
  have hS : Module.finrank ℝ S ≤ k := by
    simpa [Set.finrank] using finrank_range_le_card (R := ℝ) w
  have hS2 := S.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace] at hS2
  have : Sᗮ ≠ ⊥ := fun h0 => by rw [h0, finrank_bot] at hS2; omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
  exact ⟨x, hx0, fun i => (S.mem_orthogonal x).1 hx _ (Submodule.subset_span ⟨i, rfl⟩)⟩

omit [DecidableEq n] in
theorem exists_orthogonal_one [Nontrivial n] (f : EuclideanSpace ℝ n) :
    ∃ x ≠ 0, inner ℝ f x = 0 := by
  obtain ⟨x, hx, h⟩ := exists_orthogonal ![f] Fintype.one_lt_card
  exact ⟨x, hx, h 0⟩

omit [DecidableEq n] in
theorem three_le_card {a b c : EuclideanSpace ℝ n} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : inner ℝ a b = 0) (hac : inner ℝ a c = 0) (hbc : inner ℝ b c = 0) :
    3 ≤ Fintype.card n := by
  have hba : inner ℝ b a = 0 := by rw [real_inner_comm, hab]
  have hca : inner ℝ c a = 0 := by rw [real_inner_comm, hac]
  have hcb : inner ℝ c b = 0 := by rw [real_inner_comm, hbc]
  have hli : LinearIndependent ℝ ![a, b, c] := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ) ?_ ?_
    · simp [Fin.forall_fin_succ, ha, hb, hc]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption
  simpa using hli.fintype_card_le_finrank

noncomputable def thenAt (q r : FourForm n) (ξ η ζ θ : Row n) : ℝ :=
  q ξ η one one * r one one ζ θ +
    ∑ i, q ξ η (hat (axis i)) one * r (hat (axis i)) one ζ θ +
    ∑ j, q ξ η one (hat (axis j)) * r one (hat (axis j)) ζ θ +
    ∑ i, ∑ j, q ξ η (hat (axis i)) (hat (axis j)) * r (hat (axis i)) (hat (axis j)) ζ θ

structure FlowAlgebra (G : Set (FourForm n)) : Prop where
  add : ∀ q ∈ G, ∀ r ∈ G, q + r ∈ G
  smul : ∀ (c : ℝ), ∀ q ∈ G, c • q ∈ G
  commutator : ∀ q ∈ G, ∀ r ∈ G, ∃ s ∈ G, ∀ ξ η ζ θ,
    s ξ η ζ θ = thenAt q r ξ η ζ θ - thenAt r q ξ η ζ θ
  chances : ∀ q ∈ G, ∃ q₂, KeepsChances q q₂

structure TurnsLeft (h : FourForm n) (A : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) : Prop where
  one_left : ∀ η ζ θ, h one η ζ θ = 0
  one_right : ∀ ξ η θ, h ξ η one θ = 0
  one_one : ∀ u x, h (hat u) one (hat x) one = inner ℝ u (A x)
  one_hat : ∀ u x y, h (hat u) one (hat x) (hat y) = 0
  hat_one : ∀ u v x, h (hat u) (hat v) (hat x) one = 0
  hat_hat : ∀ u v x y, h (hat u) (hat v) (hat x) (hat y) = inner ℝ u (A x) * inner ℝ v y

def leftTurns (G : Set (FourForm n)) :
    Set (Module.End ℝ (EuclideanSpace ℝ n)) := {A | ∃ h ∈ G, TurnsLeft h A}

theorem swap_swap (q : FourForm n) : q.swap.swap = q := by
  ext; rfl

theorem thenAt_swap (q r : FourForm n) (ξ η ζ θ : Row n) :
    thenAt q.swap r.swap ξ η ζ θ = thenAt q r η ξ θ ζ := by
  simp only [thenAt, FourForm.swap_apply]
  rw [sum_comm (s := univ) (t := univ)]
  ring

namespace FlowAlgebra

variable {G : Set (FourForm n)}

theorem swap (hG : FlowAlgebra G) : FlowAlgebra (FourForm.swap ⁻¹' G) where
  add q hq r hr := hG.add _ hq _ hr
  smul c q hq := hG.smul c _ hq
  commutator q hq r hr := by
    obtain ⟨s, hs, h⟩ := hG.commutator _ hq _ hr
    refine ⟨s.swap, by simpa [swap_swap] using hs, fun ξ η ζ θ => ?_⟩
    rw [FourForm.swap_apply, h, thenAt_swap, thenAt_swap]
  chances q hq := by
    obtain ⟨q₂, h⟩ := hG.chances _ hq
    exact ⟨q₂.swap, by simpa [swap_swap] using h.swap⟩

theorem sum_first (q : FourForm n) (η ζ θ : Row n) (u : EuclideanSpace ℝ n) :
    ∑ i, q (hat (axis i)) η ζ θ * u i = q (hat u) η ζ θ := by
  simpa using sum_axis_mul (((LinearMap.applyₗ θ).comp
    ((LinearMap.applyₗ ζ).comp ((LinearMap.applyₗ η).comp q))).comp hat) u

theorem sum_second (q : FourForm n) (ξ ζ θ : Row n) (v : EuclideanSpace ℝ n) :
    ∑ i, q ξ (hat (axis i)) ζ θ * v i = q ξ (hat v) ζ θ := by
  simpa using sum_axis_mul (((LinearMap.applyₗ θ).comp
    ((LinearMap.applyₗ ζ).comp (q ξ))).comp hat) v

theorem sum_third (q : FourForm n) (ξ η θ : Row n) (x : EuclideanSpace ℝ n) :
    ∑ i, q ξ η (hat (axis i)) θ * x i = q ξ η (hat x) θ := by
  simpa using sum_axis_mul (((q ξ η).flip θ).comp hat) x

theorem sum_fourth (q : FourForm n) (ξ η ζ : Row n) (y : EuclideanSpace ℝ n) :
    ∑ i, q ξ η ζ (hat (axis i)) * y i = q ξ η ζ (hat y) := by
  simpa using sum_axis_mul ((q ξ η ζ).comp hat) y

theorem thenAt_turn_left (q : FourForm n) {h : FourForm n} {A : Module.End ℝ (EuclideanSpace ℝ n)}
    (hh : TurnsLeft h A) (ξ η : Row n) (x y : EuclideanSpace ℝ n) :
    thenAt q h ξ η (hat x) (hat y) = q ξ η (hat (A x)) (hat y) := by
  simp only [thenAt, hh.one_left, hh.one_hat, hh.hat_hat, mul_zero, sum_const_zero, zero_add,
    inner_axis]
  rw [← sum_third q ξ η (hat y) (A x)]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_fourth q ξ η _ y, sum_mul]
  exact sum_congr rfl fun j _ => by ring

theorem thenAt_turn_right (q : FourForm n) {h : FourForm n} {A : Module.End ℝ (EuclideanSpace ℝ n)}
    (hh : TurnsLeft h A) (u : EuclideanSpace ℝ n) (ζ θ : Row n) :
    thenAt h q (hat u) one ζ θ = ∑ i, inner ℝ u (A (axis i)) * q (hat (axis i)) one ζ θ := by
  simp only [thenAt, hh.one_right, hh.one_hat, hh.one_one, zero_mul, sum_const_zero, zero_add,
    add_zero]

def Reaches (G : Set (FourForm n)) (Z : Module.End ℝ (EuclideanSpace ℝ n)) : Prop :=
  ∀ q ∈ G, ∃ r ∈ G, (∀ v x y, r one (hat v) (hat x) (hat y) = q one (hat v) (hat (Z x)) (hat y)) ∧
    ∀ y, (∀ u x, q (hat u) one (hat x) (hat y) = 0) → ∀ u x, r (hat u) one (hat x) (hat y) = 0

theorem reaches_of_mem_adjoin (hG : FlowAlgebra G) {Z : Module.End ℝ (EuclideanSpace ℝ n)}
    (hZ : Z ∈ Algebra.adjoin ℝ (leftTurns G)) : Reaches G Z := by
  induction hZ using Algebra.adjoin_induction with
  | mem A hA =>
    obtain ⟨h, hh, hA⟩ := hA
    intro q hq
    obtain ⟨s, hs, e⟩ := hG.commutator q hq h hh
    refine ⟨s, hs, fun v x y => ?_, fun y hy u x => ?_⟩
    · rw [e, thenAt_turn_left q hA]
      simp [thenAt, hA.one_left]
    · rw [e, thenAt_turn_left q hA, thenAt_turn_right q hA, hy, zero_sub, neg_eq_zero]
      exact sum_eq_zero fun i _ => by rw [hy, mul_zero]
  | algebraMap c =>
    intro q hq
    refine ⟨c • q, hG.smul c q hq, fun v x y => ?_, fun y hy u x => ?_⟩
    · simp [Module.algebraMap_end_apply]
    · simp [hy]
  | add Z Z' _ _ h h' =>
    intro q hq
    obtain ⟨r, hr, e, k⟩ := h q hq
    obtain ⟨r', hr', e', k'⟩ := h' q hq
    refine ⟨r + r', hG.add r hr r' hr', fun v x y => ?_, fun y hy u x => ?_⟩
    · simp [e, e']
    · simp [k y hy, k' y hy]
  | mul Z Z' _ _ h h' =>
    intro q hq
    obtain ⟨r, hr, e, k⟩ := h q hq
    obtain ⟨r', hr', e', k'⟩ := h' r hr
    exact ⟨r', hr', fun v x y => by rw [e', e]; rfl, fun y hy => k' y (k y hy)⟩

theorem balance [Nonempty n] (hG : FlowAlgebra G) {q : FourForm n} (hq : q ∈ G)
    (x y : EuclideanSpace ℝ n) :
    ‖y‖ ^ 2 * ∑ i, ∑ j, q (hat (axis i)) one (hat x) (hat (axis j)) ^ 2 +
      ∑ j, q one (hat (axis j)) (hat x) (hat y) ^ 2 =
    ‖x‖ ^ 2 * ∑ j, ∑ i, q one (hat (axis j)) (hat (axis i)) (hat y) ^ 2 +
      ∑ i, q (hat (axis i)) one (hat x) (hat y) ^ 2 := by
  obtain ⟨q₂, h⟩ := hG.chances q hq
  obtain ⟨a, x, hx, rfl⟩ := exists_unit x
  obtain ⟨b, y, hy, rfl⟩ := exists_unit y
  have := (h.rest_eq_zero_and_balance hx hy).2
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, norm_smul, hx, hy, mul_one, mul_pow,
    Real.norm_eq_abs, sq_abs, ← mul_sum]
  linear_combination a ^ 2 * b ^ 2 * this

theorem split [Nonempty n] (hG : FlowAlgebra G) {q : FourForm n} (hq : q ∈ G)
    (u v x y : EuclideanSpace ℝ n) : q (hat u) (hat v) (hat x) (hat y) =
      q (hat u) one (hat x) one * inner ℝ v y + inner ℝ u x * q one (hat v) one (hat y) := by
  obtain ⟨q₂, h⟩ := hG.chances q hq
  have key : KeepsChances.rest q u v x y = 0 := by
    obtain ⟨a, x, hx, rfl⟩ := exists_unit x
    obtain ⟨b, y, hy, rfl⟩ := exists_unit y
    have h0 := (h.rest_eq_zero_and_balance hx hy).1
    have h1 : ∀ i, KeepsChances.rest q (axis i) v x y = 0 := fun i => by
      have : ∑ j, KeepsChances.rest q (axis i) (axis j) x y * v j =
          KeepsChances.rest q (axis i) v x y := by
        simp only [KeepsChances.rest, sub_mul, sum_sub_distrib, inner_axis]
        congr 1
        · congr 1
          · exact sum_second q _ _ _ v
          · rw [PiLp.inner_apply, mul_sum]
            exact sum_congr rfl fun j _ => by simp; ring
        · rw [← sum_second q _ _ _ v, mul_sum]
          exact sum_congr rfl fun j _ => by ring
      rw [← this]
      exact sum_eq_zero fun j _ => by rw [h0, zero_mul]
    have h2 : KeepsChances.rest q u v x y = 0 := by
      have : ∑ i, KeepsChances.rest q (axis i) v x y * u i = KeepsChances.rest q u v x y := by
        simp only [KeepsChances.rest, sub_mul, sum_sub_distrib, inner_axis]
        congr 1
        · congr 1
          · exact sum_first q _ _ _ u
          · rw [← sum_first q _ _ _ u, sum_mul]
            exact sum_congr rfl fun j _ => by ring
        · rw [PiLp.inner_apply, sum_mul]
          exact sum_congr rfl fun j _ => by simp; ring
      rw [← this]
      exact sum_eq_zero fun i _ => by rw [h1, zero_mul]
    have h3 : KeepsChances.rest q u (v) (a • x) (b • y) = a * b * KeepsChances.rest q u v x y := by
      simp only [KeepsChances.rest, map_smul, LinearMap.smul_apply, smul_eq_mul, inner_smul_right]
      ring
    rw [h3, h2, mul_zero]
  rw [KeepsChances.rest] at key
  linarith

theorem first_eq_zero [Nontrivial n] (hG : FlowAlgebra G) {q : FourForm n} (hq : q ∈ G)
    (h : ∀ v x y, q one (hat v) (hat x) (hat y) = 0) (u x y : EuclideanSpace ℝ n) :
    q (hat u) one (hat x) (hat y) = 0 := by
  have h1 : ∀ y, ‖y‖ ^ 2 * ∑ i, ∑ j, q (hat (axis i)) one (hat x) (hat (axis j)) ^ 2 =
      ∑ i, q (hat (axis i)) one (hat x) (hat y) ^ 2 := fun y => by
    have := hG.balance hq x y
    simpa [h] using this
  set m := ∑ i, ∑ j, q (hat (axis i)) one (hat x) (hat (axis j)) ^ 2 with hm
  have h2 : (Fintype.card n : ℝ) * m = m := by
    have e : ∑ j : n, ∑ i, q (hat (axis i)) one (hat x) (hat (axis j)) ^ 2 = m := sum_comm
    have e2 := sum_congr rfl fun (j : n) (_ : j ∈ univ) => h1 (axis j)
    rw [e] at e2
    simpa using e2
  have hc : (1 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.one_lt_card
  have h3 : m = 0 := by nlinarith
  have h4 : ∀ i, q (hat (axis i)) one (hat x) (hat y) = 0 := fun i => by
    have := h1 y
    rw [h3, mul_zero] at this
    exact pow_eq_zero_iff two_ne_zero |>.1
      ((sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 this.symm i (mem_univ i))
  rw [← sum_first q _ _ _ u]
  exact sum_eq_zero fun i _ => by rw [h4, zero_mul]

noncomputable def turnOf (q : FourForm n) (f : EuclideanSpace ℝ n) :
    EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n where
  toFun x := WithLp.toLp 2 fun i => q (hat (axis i)) one (hat x) (hat f)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

theorem inner_turnOf (q : FourForm n) (f u x : EuclideanSpace ℝ n) :
    inner ℝ u (turnOf q f x) = q (hat u) one (hat x) (hat f) := by
  rw [← sum_first q _ _ _ u, PiLp.inner_apply]
  exact sum_congr rfl fun i _ => by simp [turnOf]

theorem norm_turnOf (q : FourForm n) (f x : EuclideanSpace ℝ n) :
    ‖turnOf q f x‖ ^ 2 = ∑ i, q (hat (axis i)) one (hat x) (hat f) ^ 2 := by
  rw [norm_sq_eq_sum]
  exact sum_congr rfl fun i _ => by simp [turnOf, pow_two]

omit [Fintype n] in
theorem turnOf_add (q r : FourForm n) (f x : EuclideanSpace ℝ n) :
    turnOf (q + r) f x = turnOf q f x + turnOf r f x := by
  ext i; simp [turnOf]

theorem alt_turnOf [Nonempty n] (hG : FlowAlgebra G) {q : FourForm n} (hq : q ∈ G)
    (f u x : EuclideanSpace ℝ n) :
    inner ℝ u (turnOf q f x) = -inner ℝ (turnOf q f u) x := by
  obtain ⟨q₂, h⟩ := hG.chances q hq
  rw [inner_turnOf, real_inner_comm, inner_turnOf, h.alt_left_pair]

theorem turnOf_commute [Nontrivial n] (hG : FlowAlgebra G) {q r : FourForm n} (hq : q ∈ G)
    (hr : r ∈ G) {f x : EuclideanSpace ℝ n} (hf : ‖f‖ = 1)
    (hqf : ∀ u x y, q (hat u) one (hat x) (hat y) = inner ℝ f y * q (hat u) one (hat x) (hat f))
    (hrf : ∀ u x y, r (hat u) one (hat x) (hat y) = inner ℝ f y * r (hat u) one (hat x) (hat f))
    (hqx : ∀ v y, q one (hat v) (hat x) (hat y) = 0)
    (hrx : ∀ v y, r one (hat v) (hat x) (hat y) = 0) :
    turnOf q f (turnOf r f x) = turnOf r f (turnOf q f x) := by
  obtain ⟨y, hy, hfy⟩ : ∃ y : EuclideanSpace ℝ n, ‖y‖ = 1 ∧ inner ℝ f y = 0 := by
    obtain ⟨z, hz, hz0⟩ := exists_orthogonal_one f
    exact ⟨‖z‖⁻¹ • z, norm_smul_inv_norm hz, by rw [inner_smul_right, hz0, mul_zero]⟩
  have one_one : ∀ q ∈ G, ∀ r ∈ G,
      (∀ u x y, q (hat u) one (hat x) (hat y) = inner ℝ f y * q (hat u) one (hat x) (hat f)) →
      (∀ u x y, r (hat u) one (hat x) (hat y) = inner ℝ f y * r (hat u) one (hat x) (hat f)) →
      ∀ u, thenAt q r (hat u) one (hat x) one =
      ∑ i, q (hat u) one (hat (axis i)) one * r (hat (axis i)) one (hat x) one +
        inner ℝ u (turnOf q f (turnOf r f x)) := by
    intro q hq r hr hqf hrf u
    obtain ⟨q₂, h⟩ := hG.chances q hq
    obtain ⟨r₂, k⟩ := hG.chances r hr
    have a1 : q (hat u) one one one = 0 := (h.left_all 0 u 0).2.1
    have a2 : ∀ j, q (hat u) one one (hat (axis j)) = 0 := fun j => (h.left_all 0 u _).2.2.2.1
    have a3 : ∀ i j, q (hat u) one (hat (axis i)) (hat (axis j)) *
        r (hat (axis i)) (hat (axis j)) (hat x) one =
        (q (hat u) one (hat (axis i)) (hat f) * turnOf r f x i) * (f j * f j) := fun i j => by
      rw [(k.right_all (axis i) x (axis j)).2.2.2.2.2.2, hqf, hrf, real_inner_comm, inner_axis]
      simp only [turnOf, LinearMap.coe_mk, AddHom.coe_mk]
      ring
    simp only [thenAt, a1, a2, a3, zero_mul, zero_add, sum_const_zero, add_zero]
    simp only [← mul_sum, ← norm_sq_eq_sum, hf, inner_turnOf, one_pow, mul_one, sum_third]
  have two_two : ∀ q ∈ G, ∀ r ∈ G,
      (∀ u x y, q (hat u) one (hat x) (hat y) = inner ℝ f y * q (hat u) one (hat x) (hat f)) →
      (∀ v y, r one (hat v) (hat x) (hat y) = 0) →
      ∀ u, thenAt q r (hat u) (hat y) (hat x) (hat y) =
      ∑ i, q (hat u) one (hat (axis i)) one * r (hat (axis i)) one (hat x) one +
        inner ℝ u x * ∑ j, q one (hat y) one (hat (axis j)) * r one (hat (axis j)) one (hat y) := by
    intro q hq r hr hqf hrx u
    obtain ⟨q₂, h⟩ := hG.chances q hq
    obtain ⟨r₂, k⟩ := hG.chances r hr
    have b1 : r one one (hat x) (hat y) = 0 := (k.total_zero x y).2.2.2
    have b2 : ∀ i, q (hat u) (hat y) (hat (axis i)) one = 0 := fun i => by
      rw [(h.right_all u (axis i) y).2.2.2.2.2.2, hqf, hfy, zero_mul]
    have b3 : ∑ i, r (hat (axis i)) one (hat x) one * x i = 0 := by
      rw [sum_first, (k.left_all 0 x 0).1]
    have b4 : ∑ j, q one (hat y) one (hat (axis j)) * y j = 0 := by
      rw [sum_fourth, (h.right_all 0 0 y).1]
    have b5 : r one (hat y) one (hat y) = 0 := (k.right_all 0 0 y).1
    have b6 : ∑ j, r one (hat (axis j)) one (hat y) * y j = 0 := by rw [sum_second, b5]
    have b7 : ∀ i j, q (hat u) (hat y) (hat (axis i)) (hat (axis j)) *
        r (hat (axis i)) (hat (axis j)) (hat x) (hat y) =
        (q (hat u) one (hat (axis i)) one * r (hat (axis i)) one (hat x) one) * (y j * y j) +
        (q (hat u) one (hat (axis i)) one * x i) * (r one (hat (axis j)) one (hat y) * y j) +
        (r (hat (axis i)) one (hat x) one * u i) * (q one (hat y) one (hat (axis j)) * y j) +
        (u i * x i) * (q one (hat y) one (hat (axis j)) * r one (hat (axis j)) one (hat y)) := by
      intro i j
      rw [hG.split hq, hG.split hr, inner_axis, inner_axis, real_inner_comm, inner_axis,
        real_inner_comm (axis i) u, inner_axis]
      ring
    simp only [thenAt, b1, b2, hrx, b7, zero_mul, mul_zero, zero_add, sum_const_zero,
      sum_add_distrib, ← mul_sum, ← sum_mul, b4, b6, add_zero, ← norm_sq_eq_sum, hy, one_pow,
      mul_one]
    congr 1
    rw [PiLp.inner_apply]
    congr 1
    exact sum_congr rfl fun i _ => by simp [mul_comm]
  obtain ⟨s, hs, e⟩ := hG.commutator q hq r hr
  obtain ⟨s₂, l⟩ := hG.chances s hs
  refine ext_inner_left ℝ fun u => ?_
  have h1 := (l.right_all u x y).2.2.2.2.2.1
  rw [e, e, hy, two_two q hq r hr hqf hrx, two_two r hr q hq hrf hqx, one_one q hq r hr hqf hrf,
    one_one r hr q hq hrf hqf] at h1
  have h2 : ∑ j, q one (hat y) one (hat (axis j)) * r one (hat (axis j)) one (hat y) =
      ∑ j, r one (hat y) one (hat (axis j)) * q one (hat (axis j)) one (hat y) := by
    obtain ⟨q₂, h⟩ := hG.chances q hq
    obtain ⟨r₂, k⟩ := hG.chances r hr
    refine sum_congr rfl fun j _ => ?_
    rw [h.alt_right y, k.alt_right y]
    ring
  rw [h2] at h1
  linarith

theorem card_eq_three_of_first (hG : FlowAlgebra G)
    (hl : Algebra.adjoin ℝ (leftTurns G) = ⊤)
    (hr : Algebra.adjoin ℝ (leftTurns (FourForm.swap ⁻¹' G)) = ⊤)
    {q₀ : FourForm n} (hq₀ : q₀ ∈ G) {u₀ x₀ y₀ : EuclideanSpace ℝ n}
    (h₀ : q₀ (hat u₀) one (hat x₀) (hat y₀) ≠ 0) : Fintype.card n = 3 := by
  have hne : Nonempty n := by
    by_contra hem
    rw [not_nonempty_iff] at hem
    exact h₀ (by rw [Subsingleton.elim y₀ 0]; simp)
  obtain ⟨p₀, k₀⟩ := hG.chances q₀ hq₀
  have hnt : Nontrivial n := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have i := hne.some
    have e : ∀ x : EuclideanSpace ℝ n, x = x i • axis i := fun x => by
      ext j; simp [Subsingleton.elim j i]
    apply h₀
    rw [e u₀, e x₀]
    simp only [map_smul, LinearMap.smul_apply, (k₀.left_all 0 (axis i) y₀).2.2.1, smul_zero]
  obtain ⟨f, hf⟩ : ∃ f : EuclideanSpace ℝ n, ‖f‖ = 1 := by
    obtain ⟨i⟩ := hne; exact ⟨axis i, by simp⟩
  have dirac : ∀ (g z : EuclideanSpace ℝ n), ∃ Z : Module.End ℝ (EuclideanSpace ℝ n),
      ∀ x, Z x = (inner ℝ g x : ℝ) • z := fun g z =>
    ⟨((innerSL ℝ g).toLinearMap).smulRight z, fun x => rfl⟩
  obtain ⟨Z, hZ⟩ := dirac f y₀
  obtain ⟨r₁, hr₁, e₁, -⟩ := hG.swap.reaches_of_mem_adjoin (Z := Z)
    (by rw [hr]; exact Algebra.mem_top) q₀.swap (by simpa [swap_swap] using hq₀)
  set q₁ := r₁.swap with hq₁def
  have hq₁ : q₁ ∈ G := hr₁
  have e₁' : ∀ u x y, q₁ (hat u) one (hat x) (hat y) =
      inner ℝ f y * q₀ (hat u) one (hat x) (hat y₀) := fun u x y => by
    have := e₁ u y x
    simp only [hZ, FourForm.swap_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at this
    exact this
  have hN : ∃ v x y, q₁ one (hat v) (hat x) (hat y) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have := hG.first_eq_zero hq₁ hcon u₀ x₀ f
    rw [e₁', real_inner_self_eq_norm_sq, hf] at this
    exact h₀ (by simpa using this)
  obtain ⟨v₁, x₁, y₁, h₁⟩ := hN
  have hP : ∀ g, ∃ q ∈ G, (∀ v x y, q one (hat v) (hat x) (hat y) =
      inner ℝ g x * q₁ one (hat v) (hat x₁) (hat y)) ∧
      ∀ u x y, q (hat u) one (hat x) (hat y) = inner ℝ f y * q (hat u) one (hat x) (hat f) := by
    intro g
    obtain ⟨Z, hZ⟩ := dirac g x₁
    obtain ⟨q, hq, e, k⟩ := hG.reaches_of_mem_adjoin (Z := Z) (by rw [hl]; exact Algebra.mem_top)
      q₁ hq₁
    refine ⟨q, hq, fun v x y => by rw [e, hZ]; simp, fun u x y => ?_⟩
    have h0 := k (y - (inner ℝ f y : ℝ) • f) (fun u x => by
      rw [e₁', inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hf]; simp) u x
    rw [map_sub, map_smul, map_sub, map_smul, sub_eq_zero] at h0
    exact h0
  set a : EuclideanSpace ℝ n → ℝ := fun y => ∑ j, q₁ one (hat (axis j)) (hat x₁) (hat y) ^ 2 with ha
  have hbal : ∀ g, ∀ q ∈ G, (∀ v x y, q one (hat v) (hat x) (hat y) =
      inner ℝ g x * q₁ one (hat v) (hat x₁) (hat y)) →
      (∀ u x y, q (hat u) one (hat x) (hat y) = inner ℝ f y * q (hat u) one (hat x) (hat f)) →
      ∀ x y, ‖y‖ ^ 2 * ‖turnOf q f x‖ ^ 2 + inner ℝ g x ^ 2 * a y =
        ‖x‖ ^ 2 * (‖g‖ ^ 2 * a y) + inner ℝ f y ^ 2 * ‖turnOf q f x‖ ^ 2 := by
    intro g q hq hqN hqM x y
    have := hG.balance hq x y
    have c1 : ∀ i j, q (hat (axis i)) one (hat x) (hat (axis j)) ^ 2 =
        q (hat (axis i)) one (hat x) (hat f) ^ 2 * (f j * f j) := fun i j => by
      rw [hqM, real_inner_comm, inner_axis]; ring
    have c2 : ∀ i, q (hat (axis i)) one (hat x) (hat y) ^ 2 =
        inner ℝ f y ^ 2 * q (hat (axis i)) one (hat x) (hat f) ^ 2 := fun i => by
      rw [hqM]; ring
    have c3 : ∀ i j, q one (hat (axis j)) (hat (axis i)) (hat y) ^ 2 =
        (g i * g i) * q₁ one (hat (axis j)) (hat x₁) (hat y) ^ 2 := fun i j => by
      rw [hqN, real_inner_comm, inner_axis]; ring
    have c4 : ∀ j, q one (hat (axis j)) (hat x) (hat y) ^ 2 =
        inner ℝ g x ^ 2 * q₁ one (hat (axis j)) (hat x₁) (hat y) ^ 2 := fun j => by
      rw [hqN]; ring
    simp only [c1, c2, c3, c4, ← mul_sum, ← sum_mul, ← norm_sq_eq_sum, hf, one_pow, mul_one,
      ← norm_turnOf] at this
    exact this
  have haf : a f = 0 := by
    obtain ⟨x, hx, hfx⟩ := exists_orthogonal_one f
    obtain ⟨q, hq, hqN, hqM⟩ := hP f
    have := hbal f q hq hqN hqM x f
    rw [hfx, real_inner_self_eq_norm_sq, hf] at this
    have hx2 : ‖x‖ ^ 2 ≠ 0 := by simpa using hx
    have h3 : ‖x‖ ^ 2 * a f = 0 := by linarith
    exact (mul_eq_zero.1 h3).resolve_left hx2
  have hf0 : ∀ v, q₁ one (hat v) (hat x₁) (hat f) = 0 := fun v => by
    rw [← sum_second q₁ _ _ _ v]
    refine sum_eq_zero fun j _ => ?_
    have := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 haf j (mem_univ j)
    rw [pow_eq_zero_iff two_ne_zero |>.1 this, zero_mul]
  set y₂ := y₁ - (inner ℝ f y₁ : ℝ) • f with hy₂
  have hfy₂ : inner ℝ f y₂ = 0 := by
    rw [hy₂, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hf]; simp
  have hay : 0 < a y₂ := by
    refine lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) fun h0 => h₁ ?_
    have h3 : q₁ one (hat v₁) (hat x₁) (hat y₂) = 0 := by
      rw [← sum_second q₁ _ _ _ v₁]
      refine sum_eq_zero fun j _ => ?_
      have := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h0.symm j (mem_univ j)
      rw [pow_eq_zero_iff two_ne_zero |>.1 this, zero_mul]
    rw [hy₂, map_sub, map_smul, map_sub, map_smul, hf0, smul_zero, sub_zero] at h3
    exact h3
  have hy₂0 : 0 < ‖y₂‖ ^ 2 := by
    have : y₂ ≠ 0 := fun h0 => hay.ne' (by rw [h0]; simp [ha])
    positivity
  set κ := a y₂ / ‖y₂‖ ^ 2 with hκ
  have hκ0 : 0 < κ := div_pos hay hy₂0
  have hnorm : ∀ g, ∀ q ∈ G, (∀ v x y, q one (hat v) (hat x) (hat y) =
      inner ℝ g x * q₁ one (hat v) (hat x₁) (hat y)) →
      (∀ u x y, q (hat u) one (hat x) (hat y) = inner ℝ f y * q (hat u) one (hat x) (hat f)) →
      ∀ x, ‖turnOf q f x‖ ^ 2 = κ * (‖x‖ ^ 2 * ‖g‖ ^ 2 - inner ℝ g x ^ 2) := by
    intro g q hq hqN hqM x
    have := hbal g q hq hqN hqM x y₂
    rw [hfy₂] at this
    rw [hκ, div_mul_eq_mul_div, eq_div_iff hy₂0.ne']
    linarith
  obtain ⟨g, hg0, hfg⟩ := exists_orthogonal_one f
  set e := ‖g‖⁻¹ • g with he
  have he1 : ‖e‖ = 1 := norm_smul_inv_norm hg0
  have hfe : inner ℝ f e = 0 := by rw [he, inner_smul_right, hfg, mul_zero]
  obtain ⟨p, hp, hpN, hpM⟩ := hP f
  obtain ⟨r, hr, hrN, hrM⟩ := hP e
  have np := hnorm f p hp hpN hpM
  have nr := hnorm e r hr hrN hrM
  have ns := hnorm (f + e) (p + r) (hG.add p hp r hr)
    (fun v x y => by simp only [LinearMap.add_apply, hpN, hrN, inner_add_left]; ring)
    (fun u x y => by simp only [LinearMap.add_apply]; rw [hpM, hrM]; ring)
  have hfe2 : ‖f + e‖ ^ 2 = 2 := by rw [norm_add_sq_real, hfe, hf, he1]; norm_num
  have cross : ∀ x, inner ℝ (turnOf p f x) (turnOf r f x) = -κ * (inner ℝ f x * inner ℝ e x) := by
    intro x
    have h3 := ns x
    rw [turnOf_add, norm_add_sq_real, np, nr, hfe2, hf, he1, inner_add_left] at h3
    linarith
  have anti : ∀ x, inner ℝ f x = 0 → inner ℝ e x = 0 →
      turnOf p f (turnOf r f x) + turnOf r f (turnOf p f x) = 0 := by
    intro x hx1 hx2
    refine ext_inner_left ℝ fun u => ?_
    have h3 := cross (x + u)
    have h4 := cross x
    have h5 := cross u
    simp only [map_add, inner_add_left, inner_add_right, hx1, hx2] at h3 h4 h5
    rw [inner_add_right, inner_zero_right, hG.alt_turnOf hp f u, hG.alt_turnOf hr f u]
    rw [real_inner_comm (turnOf p f x) (turnOf r f u)]
    linarith
  have small : ∀ x, inner ℝ f x = 0 → inner ℝ e x = 0 →
      κ * ‖x‖ ^ 2 = inner ℝ (turnOf r f f) x ^ 2 := by
    intro x hx1 hx2
    have h3 := hG.turnOf_commute hp hr hf hpM hrM (fun v y => by rw [hpN, hx1, zero_mul])
      (fun v y => by rw [hrN, hx2, zero_mul])
    have h4 := anti x hx1 hx2
    rw [← h3, ← two_smul ℝ, smul_eq_zero] at h4
    have h5 := h4.resolve_left two_ne_zero
    have h6 := np (turnOf r f x)
    rw [h5, norm_zero, hf, nr, he1, hx2, hG.alt_turnOf hr] at h6
    have h7 := (mul_eq_zero.1 (h6.symm.trans (by norm_num))).resolve_left hκ0.ne'
    linarith
  have hpf : turnOf p f f = 0 := by
    have := np f
    rw [real_inner_self_eq_norm_sq, hf] at this
    simpa using this
  have hpe : turnOf p f e ≠ 0 := fun h0 => by
    have := np e
    rw [h0, hf, he1, hfe] at this
    norm_num at this
    exact hκ0.ne this
  have hpe1 : inner ℝ f (turnOf p f e) = 0 := by
    rw [hG.alt_turnOf hp, hpf, inner_zero_left, neg_zero]
  have hpe2 : inner ℝ e (turnOf p f e) = 0 := by
    have := hG.alt_turnOf hp f e e
    rw [real_inner_comm] at this
    linarith [real_inner_comm e (turnOf p f e)]
  refine le_antisymm (not_lt.1 fun hlt => ?_) ?_
  · obtain ⟨x, hx0, hx⟩ := exists_orthogonal ![f, e, turnOf r f f] hlt
    have h3 := small x (hx 0) (hx 1)
    have h4 : inner ℝ (turnOf r f f) x = 0 := hx 2
    rw [h4] at h3
    have : 0 < κ * ‖x‖ ^ 2 := by positivity
    linarith
  · exact three_le_card (norm_ne_zero_iff.1 (by rw [hf]; exact one_ne_zero))
      (norm_ne_zero_iff.1 (by rw [he1]; exact one_ne_zero)) hpe hfe hpe1 hpe2

theorem card_eq_three (hG : FlowAlgebra G)
    (hl : Algebra.adjoin ℝ (leftTurns G) = ⊤)
    (hr : Algebra.adjoin ℝ (leftTurns (FourForm.swap ⁻¹' G)) = ⊤)
    {q : FourForm n} (hq : q ∈ G) {w x y : EuclideanSpace ℝ n}
    (h : q (hat w) one (hat x) (hat y) ≠ 0 ∨ q one (hat w) (hat x) (hat y) ≠ 0) :
    Fintype.card n = 3 := by
  rcases h with h | h
  · exact hG.card_eq_three_of_first hl hr hq h
  · have e : FourForm.swap ⁻¹' (FourForm.swap ⁻¹' G) = G := by
      ext q; simp [swap_swap]
    exact hG.swap.card_eq_three_of_first hr (by rwa [e]) (q₀ := q.swap)
      (by simpa [swap_swap] using hq) (x₀ := y) (y₀ := x) h

end FlowAlgebra

end PhysProof.ItFromBit
