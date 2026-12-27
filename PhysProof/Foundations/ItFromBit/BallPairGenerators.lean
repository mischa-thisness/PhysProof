import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Interactions between two balls — A generator of flows on a pair of balls that keeps local chances nonnegative is two rotations plus a coupling whose two halves balance. A step towards Masanes et al. (2014). -/

namespace PhysProof.ItFromBit

open Finset

variable {n : Type*} [Fintype n] [DecidableEq n]

abbrev Row (n : Type*) := Option n → ℝ

abbrev Table (n : Type*) := Option n × Option n → ℝ

abbrev FourForm (n : Type*) :=
  Row n →ₗ[ℝ] Row n →ₗ[ℝ] Row n →ₗ[ℝ] Row n →ₗ[ℝ] ℝ

noncomputable def one : Row n := fun o => o.elim 1 fun _ => 0

noncomputable def hat : EuclideanSpace ℝ n →ₗ[ℝ] Row n where
  toFun x := fun o => o.elim 0 fun i => x i
  map_add' x y := by ext o; cases o <;> simp
  map_smul' c x := by ext o; cases o <;> simp

noncomputable abbrev axis (i : n) : EuclideanSpace ℝ n := EuclideanSpace.single i 1

theorem sum_axis {F : Type*} [AddCommGroup F] [Module ℝ F] (f : EuclideanSpace ℝ n →ₗ[ℝ] F)
    (x : EuclideanSpace ℝ n) : ∑ i, x i • f (axis i) = f x := by
  conv_rhs => rw [← (EuclideanSpace.basisFun n ℝ).sum_repr x]
  simp

theorem sum_axis_mul (f : EuclideanSpace ℝ n →ₗ[ℝ] ℝ) (x : EuclideanSpace ℝ n) :
    ∑ i, f (axis i) * x i = f x := by
  rw [← sum_axis f x]
  exact sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]

omit [DecidableEq n] in
theorem norm_sq_eq_sum (x : EuclideanSpace ℝ n) : ‖x‖ ^ 2 = ∑ i, x i * x i := by
  rw [EuclideanSpace.norm_sq_eq]
  exact sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, pow_two]

theorem inner_axis (i : n) (x : EuclideanSpace ℝ n) : inner ℝ (axis i) x = x i := by
  simp [axis, EuclideanSpace.inner_single_left]

omit [DecidableEq n] in
theorem exists_unit [Nonempty n] (x : EuclideanSpace ℝ n) :
    ∃ (c : ℝ) (e : EuclideanSpace ℝ n), ‖e‖ = 1 ∧ x = c • e := by
  rcases eq_or_ne x 0 with rfl | hx
  · classical
    obtain ⟨i⟩ := ‹Nonempty n›
    exact ⟨0, axis i, by simp, by simp⟩
  · exact ⟨‖x‖, ‖x‖⁻¹ • x, norm_smul_inv_norm hx, by
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]⟩

def FourForm.swap (q : FourForm n) : FourForm n :=
  LinearMap.mk₂ ℝ (fun ξ η => LinearMap.mk₂ ℝ (fun ζ θ => q η ξ θ ζ)
      (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp))
    (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp)

@[local simp]
theorem FourForm.swap_apply (q : FourForm n) (ξ η ζ θ : Row n) :
    q.swap ξ η ζ θ = q η ξ θ ζ := rfl

structure KeepsChances (q q₂ : FourForm n) : Prop where
  total : ∀ x y : EuclideanSpace ℝ n, ‖x‖ = 1 → ‖y‖ = 1 → q one one (one + hat x) (one + hat y) = 0
  right : ∀ u x y : EuclideanSpace ℝ n, ‖u‖ = 1 → ‖x‖ = 1 → ‖y‖ = 1 →
    q (one + hat u) (one - hat y) (one + hat x) (one + hat y) = 0
  left : ∀ v x y : EuclideanSpace ℝ n, ‖v‖ = 1 → ‖x‖ = 1 → ‖y‖ = 1 →
    q (one - hat x) (one + hat v) (one + hat x) (one + hat y) = 0
  right₂ : ∀ x y z : EuclideanSpace ℝ n, ‖x‖ = 1 → ‖y‖ = 1 → inner ℝ y z = 0 →
    0 ≤ q₂ (one + hat x) (one - hat y) (one + hat x) (one + hat y) / 2 +
      2 * q (one + hat x) (hat z) (one + hat x) (one + hat y) + 4 * ‖z‖ ^ 2
  left₂ : ∀ x y z : EuclideanSpace ℝ n, ‖x‖ = 1 → ‖y‖ = 1 → inner ℝ x z = 0 →
    0 ≤ q₂ (one - hat x) (one + hat y) (one + hat x) (one + hat y) / 2 +
      2 * q (hat z) (one + hat y) (one + hat x) (one + hat y) + 4 * ‖z‖ ^ 2
  square : ∀ ξ η ζ θ, q₂ ξ η ζ θ = q ξ η one one * q one one ζ θ +
    ∑ i, q ξ η (hat (axis i)) one * q (hat (axis i)) one ζ θ +
    ∑ j, q ξ η one (hat (axis j)) * q one (hat (axis j)) ζ θ +
    ∑ i, ∑ j, q ξ η (hat (axis i)) (hat (axis j)) * q (hat (axis i)) (hat (axis j)) ζ θ

namespace KeepsChances

variable {q q₂ : FourForm n}

theorem swap (h : KeepsChances q q₂) : KeepsChances q.swap q₂.swap where
  total x y hx hy := h.total y x hy hx
  right u x y hu hx hy := h.left u y x hu hy hx
  left v x y hv hx hy := h.right v y x hv hy hx
  right₂ x y z hx hy hz := h.left₂ y x z hy hx hz
  left₂ x y z hx hy hz := h.right₂ y x z hy hx hz
  square ξ η ζ θ := by
    simp only [FourForm.swap_apply]
    rw [h.square, sum_comm (s := univ) (t := univ)]
    ring

theorem total_parts (h : KeepsChances q q₂) (x y : EuclideanSpace ℝ n) (hx : ‖x‖ = 1)
    (hy : ‖y‖ = 1) : q one one one one = 0 ∧ q one one (hat x) one = 0 ∧
      q one one one (hat y) = 0 ∧ q one one (hat x) (hat y) = 0 := by
  have h1 := h.total x y hx hy
  have h2 := h.total (-x) y (by rwa [norm_neg]) hy
  have h3 := h.total x (-y) hx (by rwa [norm_neg])
  have h4 := h.total (-x) (-y) (by rwa [norm_neg]) (by rwa [norm_neg])
  simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (h1 + h2 + h3 + h4) / 4
  · linear_combination (h1 - h2 + h3 - h4) / 4
  · linear_combination (h1 + h2 - h3 - h4) / 4
  · linear_combination (h1 - h2 - h3 + h4) / 4

theorem right_parts (h : KeepsChances q q₂) (u x y : EuclideanSpace ℝ n) (hu : ‖u‖ = 1)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    q one (hat y) one (hat y) = 0 ∧ q one (hat y) one one = 0 ∧
    q one (hat y) (hat x) (hat y) = 0 ∧ q one (hat y) (hat x) one = 0 ∧
    q (hat u) (hat y) one (hat y) = q (hat u) one one one ∧
    q (hat u) (hat y) one one = q (hat u) one one (hat y) ∧
    q (hat u) (hat y) (hat x) (hat y) = q (hat u) one (hat x) one ∧
    q (hat u) (hat y) (hat x) one = q (hat u) one (hat x) (hat y) := by
  obtain ⟨t1, t2, t3, t4⟩ := h.total_parts x y hx hy
  have nu : ‖-u‖ = 1 := by rwa [norm_neg]
  have nx : ‖-x‖ = 1 := by rwa [norm_neg]
  have ny : ‖-y‖ = 1 := by rwa [norm_neg]
  have h1 := h.right u x y hu hx hy
  have h2 := h.right (-u) x y nu hx hy
  have h3 := h.right u (-x) y hu nx hy
  have h4 := h.right (-u) (-x) y nu nx hy
  have h5 := h.right u x (-y) hu hx ny
  have h6 := h.right (-u) x (-y) nu hx ny
  have h7 := h.right u (-x) (-y) hu nx ny
  have h8 := h.right (-u) (-x) (-y) nu nx ny
  simp only [map_add, map_sub, map_neg, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.neg_apply, t1, t2, t3, t4] at h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination -(h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8) / 8
  · linear_combination -(h1 + h2 + h3 + h4 - h5 - h6 - h7 - h8) / 8
  · linear_combination -(h1 + h2 - h3 - h4 + h5 + h6 - h7 - h8) / 8
  · linear_combination -(h1 + h2 - h3 - h4 - h5 - h6 + h7 + h8) / 8
  · linear_combination -(h1 - h2 + h3 - h4 + h5 - h6 + h7 - h8) / 8
  · linear_combination -(h1 - h2 + h3 - h4 - h5 + h6 - h7 + h8) / 8
  · linear_combination -(h1 - h2 - h3 + h4 + h5 - h6 - h7 + h8) / 8
  · linear_combination -(h1 - h2 - h3 + h4 - h5 + h6 + h7 - h8) / 8

variable [Nonempty n]

theorem total_zero (h : KeepsChances q q₂) (x y : EuclideanSpace ℝ n) :
    q one one one one = 0 ∧ q one one (hat x) one = 0 ∧
      q one one one (hat y) = 0 ∧ q one one (hat x) (hat y) = 0 := by
  obtain ⟨a, x, hx, rfl⟩ := exists_unit x
  obtain ⟨b, y, hy, rfl⟩ := exists_unit y
  obtain ⟨t1, t2, t3, t4⟩ := h.total_parts x y hx hy
  simp [t1, t2, t3, t4]

theorem right_all (h : KeepsChances q q₂) (u x y : EuclideanSpace ℝ n) :
    q one (hat y) one (hat y) = 0 ∧ q one (hat y) one one = 0 ∧
    q one (hat y) (hat x) (hat y) = 0 ∧ q one (hat y) (hat x) one = 0 ∧
    q (hat u) (hat y) one one = q (hat u) one one (hat y) ∧
    q (hat u) (hat y) (hat x) (hat y) = ‖y‖ ^ 2 * q (hat u) one (hat x) one ∧
    q (hat u) (hat y) (hat x) one = q (hat u) one (hat x) (hat y) := by
  obtain ⟨a, u, hu, rfl⟩ := exists_unit u
  obtain ⟨b, x, hx, rfl⟩ := exists_unit x
  obtain ⟨c, y, hy, rfl⟩ := exists_unit y
  obtain ⟨t1, t2, t3, t4, -, t5, t6, t7⟩ := h.right_parts u x y hu hx hy
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, t1, t2, t3, t4, t5, t6, t7, norm_smul,
    hy, Real.norm_eq_abs, mul_one, sq_abs, mul_zero, true_and]
  constructor <;> ring

theorem left_all (h : KeepsChances q q₂) (v x y : EuclideanSpace ℝ n) :
    q (hat x) one (hat x) one = 0 ∧ q (hat x) one one one = 0 ∧
    q (hat x) one (hat x) (hat y) = 0 ∧ q (hat x) one one (hat y) = 0 ∧
    q (hat x) (hat v) one one = q one (hat v) (hat x) one ∧
    q (hat x) (hat v) (hat x) (hat y) = ‖x‖ ^ 2 * q one (hat v) one (hat y) ∧
    q (hat x) (hat v) one (hat y) = q one (hat v) (hat x) (hat y) :=
  h.swap.right_all v y x

theorem alt_left (h : KeepsChances q q₂) (u x : EuclideanSpace ℝ n) :
    q (hat u) one (hat x) one = -q (hat x) one (hat u) one := by
  have h1 := (h.left_all 0 (u + x) 0).1
  have h2 := (h.left_all 0 u 0).1
  have h3 := (h.left_all 0 x 0).1
  simp only [map_add, LinearMap.add_apply, h2, h3] at h1
  linarith

theorem alt_left_pair (h : KeepsChances q q₂) (u x y : EuclideanSpace ℝ n) :
    q (hat u) one (hat x) (hat y) = -q (hat x) one (hat u) (hat y) := by
  have h1 := (h.left_all 0 (u + x) y).2.2.1
  have h2 := (h.left_all 0 u y).2.2.1
  have h3 := (h.left_all 0 x y).2.2.1
  simp only [map_add, LinearMap.add_apply, h2, h3] at h1
  linarith

theorem alt_right (h : KeepsChances q q₂) (v y : EuclideanSpace ℝ n) :
    q one (hat v) one (hat y) = -q one (hat y) one (hat v) := h.swap.alt_left v y

theorem alt_right_pair (h : KeepsChances q q₂) (v x y : EuclideanSpace ℝ n) :
    q one (hat v) (hat x) (hat y) = -q one (hat y) (hat x) (hat v) := h.swap.alt_left_pair v y x

noncomputable def rest (q : FourForm n) (u v x y : EuclideanSpace ℝ n) : ℝ :=
  q (hat u) (hat v) (hat x) (hat y) - q (hat u) one (hat x) one * inner ℝ v y -
    inner ℝ u x * q one (hat v) one (hat y)

theorem rest_right (h : KeepsChances q q₂) (u v x y : EuclideanSpace ℝ n) :
    rest q u v x y = -rest q u y x v := by
  have h1 := (h.right_all u x (v + y)).2.2.2.2.2.1
  have h2 := (h.right_all u x v).2.2.2.2.2.1
  have h3 := (h.right_all u x y).2.2.2.2.2.1
  have h4 := h.alt_right v y
  simp only [map_add, LinearMap.add_apply, h2, h3, norm_add_sq_real] at h1
  simp only [rest, h4, real_inner_comm v y]
  linear_combination h1

theorem rest_left (h : KeepsChances q q₂) (u v x y : EuclideanSpace ℝ n) :
    rest q u v x y = -rest q x v u y := by
  have := h.swap.rest_right v u y x
  simp only [rest, FourForm.swap_apply] at this ⊢
  linear_combination this

theorem rest_symm (h : KeepsChances q q₂) (u v x y : EuclideanSpace ℝ n) :
    rest q u v x y = rest q x y u v := by
  rw [h.rest_right, h.rest_left, neg_neg]

theorem sum_sq_left (h : KeepsChances q q₂) (x y : EuclideanSpace ℝ n) :
    ∑ i, ∑ j, (q (hat (axis i)) one (hat x) one * y j +
        x i * q one (hat (axis j)) one (hat y)) ^ 2 =
      ‖y‖ ^ 2 * ∑ i, q (hat (axis i)) one (hat x) one ^ 2 +
      ‖x‖ ^ 2 * ∑ j, q one (hat (axis j)) one (hat y) ^ 2 := by
  have e1 : ∑ i, q (hat (axis i)) one (hat x) one * x i = 0 := by
    have := sum_axis_mul (((LinearMap.applyₗ one).comp
      ((LinearMap.applyₗ (hat x)).comp ((LinearMap.applyₗ one).comp q))).comp hat) x
    simp only [LinearMap.comp_apply, LinearMap.applyₗ_apply_apply] at this
    rw [this, (h.left_all 0 x 0).1]
  have : ∀ i j, (q (hat (axis i)) one (hat x) one * y j +
      x i * q one (hat (axis j)) one (hat y)) ^ 2
      = q (hat (axis i)) one (hat x) one ^ 2 * (y j * y j) +
        (x i * x i) * q one (hat (axis j)) one (hat y) ^ 2 +
        2 * ((q (hat (axis i)) one (hat x) one * x i) *
          (y j * q one (hat (axis j)) one (hat y))) := fun i j => by ring
  simp only [this, sum_add_distrib, ← mul_sum, ← sum_mul, e1, zero_mul, mul_zero, add_zero,
    norm_sq_eq_sum]
  ring

theorem square_left (h : KeepsChances q q₂) (x : EuclideanSpace ℝ n) :
    q₂ (hat x) one (hat x) one = -∑ i, q (hat (axis i)) one (hat x) one ^ 2 -
      ∑ i, ∑ j, q (hat (axis i)) one (hat x) (hat (axis j)) ^ 2 := by
  rw [h.square, (h.left_all 0 x 0).2.1, zero_mul, zero_add]
  have e1 : ∀ i, q (hat x) one (hat (axis i)) one * q (hat (axis i)) one (hat x) one =
      -q (hat (axis i)) one (hat x) one ^ 2 := fun i => by rw [h.alt_left x]; ring
  have e2 : ∀ j, q (hat x) one one (hat (axis j)) = 0 := fun j => (h.left_all 0 x _).2.2.2.1
  have e3 : ∀ i j, q (hat x) one (hat (axis i)) (hat (axis j)) *
      q (hat (axis i)) (hat (axis j)) (hat x) one =
      -q (hat (axis i)) one (hat x) (hat (axis j)) ^ 2 := fun i j => by
    rw [(h.right_all (axis i) x (axis j)).2.2.2.2.2.2, h.alt_left_pair x]; ring
  simp only [e1, e2, e3, zero_mul, sum_const_zero, sum_neg_distrib]
  ring

theorem square_pair (h : KeepsChances q q₂) {x y : EuclideanSpace ℝ n} (hx : ‖x‖ = 1)
    (hy : ‖y‖ = 1) :
    q₂ (hat x) (hat y) (hat x) (hat y) = -∑ i, q (hat (axis i)) one (hat x) (hat y) ^ 2 -
      ∑ j, q one (hat (axis j)) (hat x) (hat y) ^ 2 -
      ∑ i, q (hat (axis i)) one (hat x) one ^ 2 - ∑ j, q one (hat (axis j)) one (hat y) ^ 2 +
      ∑ i, ∑ j, rest q (axis i) (axis j) x y ^ 2 := by
  have e0 : q (hat x) (hat y) one one = 0 := by
    rw [(h.right_all x 0 y).2.2.2.2.1, (h.left_all 0 x y).2.2.2.1]
  have e1 : ∀ i, q (hat x) (hat y) (hat (axis i)) one * q (hat (axis i)) one (hat x) (hat y) =
      -q (hat (axis i)) one (hat x) (hat y) ^ 2 := fun i => by
    rw [(h.right_all x (axis i) y).2.2.2.2.2.2, h.alt_left_pair x]; ring
  have e2 : ∀ j, q (hat x) (hat y) one (hat (axis j)) * q one (hat (axis j)) (hat x) (hat y) =
      -q one (hat (axis j)) (hat x) (hat y) ^ 2 := fun j => by
    rw [(h.left_all y x (axis j)).2.2.2.2.2.2, h.alt_right_pair y]; ring
  have e3 : ∀ i j, q (hat x) (hat y) (hat (axis i)) (hat (axis j)) *
      q (hat (axis i)) (hat (axis j)) (hat x) (hat y) = rest q (axis i) (axis j) x y ^ 2 -
      (q (hat (axis i)) one (hat x) one * y j + x i * q one (hat (axis j)) one (hat y)) ^ 2 := by
    intro i j
    have h1 := h.rest_symm x y (axis i) (axis j)
    have h2 := h.alt_left x (axis i)
    have h3 := h.alt_right y (axis j)
    have i1 := inner_axis i x
    have i2 := inner_axis j y
    have i3 : inner ℝ x (axis i) = x i := by rw [real_inner_comm, i1]
    have i4 : inner ℝ y (axis j) = y j := by rw [real_inner_comm, i2]
    have h4 : q (hat x) (hat y) (hat (axis i)) (hat (axis j)) = rest q (axis i) (axis j) x y -
        (q (hat (axis i)) one (hat x) one * y j + x i * q one (hat (axis j)) one (hat y)) := by
      rw [← h1]; simp only [rest, h2, h3, i3, i4]; ring
    have h5 : q (hat (axis i)) (hat (axis j)) (hat x) (hat y) = rest q (axis i) (axis j) x y +
        (q (hat (axis i)) one (hat x) one * y j + x i * q one (hat (axis j)) one (hat y)) := by
      simp only [rest, i1, i2]; ring
    rw [h4, h5]; ring
  rw [h.square, e0, zero_mul, zero_add]
  simp only [e1, e2, e3, sum_neg_distrib, sum_sub_distrib, h.sum_sq_left, hx, hy]
  ring

theorem bound_right (h : KeepsChances q q₂) {x y : EuclideanSpace ℝ n} (hx : ‖x‖ = 1)
    (hy : ‖y‖ = 1) :
    2 * ∑ i, (q one (hat (axis i)) one (hat y) + q one (hat (axis i)) (hat x) (hat y)) ^ 2 ≤
      q₂ (one + hat x) (one - hat y) (one + hat x) (one + hat y) := by
  set g : EuclideanSpace ℝ n := WithLp.toLp 2 fun i =>
    q one (hat (axis i)) one (hat y) + q one (hat (axis i)) (hat x) (hat y) with hg
  let f : EuclideanSpace ℝ n →ₗ[ℝ] ℝ :=
    ((LinearMap.applyₗ (hat y)).comp ((LinearMap.applyₗ (one + hat x)).comp (q one))).comp hat
  have hf : ∀ v, f v = q one (hat v) one (hat y) + q one (hat v) (hat x) (hat y) := fun v => by
    simp [f]
  have hin : ∀ v, inner ℝ v g = f v := fun v => by
    rw [← sum_axis_mul f v, PiLp.inner_apply]
    refine sum_congr rfl fun i _ => ?_
    simp [hg, hf]
  have hyg : inner ℝ y ((-(1 / 2 : ℝ)) • g) = 0 := by
    rw [inner_smul_right, hin, hf, (h.right_all 0 x y).1, (h.right_all 0 x y).2.2.1]
    simp
  have key := h.right₂ x y _ hx hy hyg
  have hc : q (one + hat x) (hat g) (one + hat x) (one + hat y) = 2 * ‖g‖ ^ 2 := by
    obtain ⟨-, r2, -, r4, -, -, -⟩ := h.right_all 0 x g
    obtain ⟨-, -, -, -, l5, l6, l7⟩ := h.left_all g x y
    have l8 := (h.left_all g x 0).2.2.2.2.1
    have hk : q (hat x) (hat g) (hat x) one = 0 := by
      rw [(h.right_all x x g).2.2.2.2.2.2, (h.left_all 0 x g).2.2.1]
    simp only [map_add, LinearMap.add_apply, r2, r4, l5, l6, l7, hk, hx]
    have h1 := hin g
    rw [real_inner_self_eq_norm_sq, hf] at h1
    linear_combination -2 * h1
  have hg2 : ‖g‖ ^ 2 =
      ∑ i, (q one (hat (axis i)) one (hat y) + q one (hat (axis i)) (hat x) (hat y)) ^ 2 := by
    rw [norm_sq_eq_sum]
    exact sum_congr rfl fun i _ => by simp [hg, pow_two]
  rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hc, norm_smul, mul_pow] at key
  rw [← hg2]
  rw [smul_eq_mul, show ‖(-(1 / 2 : ℝ))‖ = 1 / 2 by norm_num] at key
  linarith

theorem balance_le (h : KeepsChances q q₂) {x y : EuclideanSpace ℝ n} (hx : ‖x‖ = 1)
    (hy : ‖y‖ = 1) :
    ∑ i, ∑ j, rest q (axis i) (axis j) x y ^ 2 +
      ∑ i, ∑ j, q (hat (axis i)) one (hat x) (hat (axis j)) ^ 2 +
      ∑ j, q one (hat (axis j)) (hat x) (hat y) ^ 2 ≤
    ∑ j, ∑ i, q one (hat (axis j)) (hat (axis i)) (hat y) ^ 2 +
      ∑ i, q (hat (axis i)) one (hat x) (hat y) ^ 2 := by
  have nx : ‖-x‖ = 1 := by rwa [norm_neg]
  have ny : ‖-y‖ = 1 := by rwa [norm_neg]
  have h1 := h.bound_right hx hy
  have h2 := h.bound_right nx hy
  have h3 := h.bound_right hx ny
  have h4 := h.bound_right nx ny
  have t : q₂ one one one one = 0 := by
    rw [h.square]
    have t1 := (h.total_zero 0 0).1
    have t2 := fun x => (h.total_zero x 0).2.1
    have t3 := fun y => (h.total_zero 0 y).2.2.1
    have t4 := fun x y => (h.total_zero x y).2.2.2
    simp [t1, t2, t3, t4]
  have s1 := h.square_left x
  have s2 := h.swap.square_left y
  have s3 := h.square_pair hx hy
  simp only [FourForm.swap_apply] at s2
  simp only [map_add, map_sub, map_neg, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.neg_apply] at h1 h2 h3 h4
  have e : ∀ a b : n → ℝ, ∑ i, (a i + b i) ^ 2 = ∑ i, a i ^ 2 + ∑ i, b i ^ 2 + 2 * ∑ i, a i * b i :=
    fun a b => by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
  simp only [e, neg_sq, neg_neg, neg_mul, mul_neg, sum_neg_distrib] at h1 h2 h3 h4
  linarith

theorem rest_eq_zero_and_balance (h : KeepsChances q q₂) {x y : EuclideanSpace ℝ n}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (∀ i j, rest q (axis i) (axis j) x y = 0) ∧
    ∑ i, ∑ j, q (hat (axis i)) one (hat x) (hat (axis j)) ^ 2 +
      ∑ j, q one (hat (axis j)) (hat x) (hat y) ^ 2 =
    ∑ j, ∑ i, q one (hat (axis j)) (hat (axis i)) (hat y) ^ 2 +
      ∑ i, q (hat (axis i)) one (hat x) (hat y) ^ 2 := by
  have h1 := h.balance_le hx hy
  have h2 := h.swap.balance_le hy hx
  have e : ∑ i, ∑ j, rest q.swap (axis i) (axis j) y x ^ 2 =
      ∑ i, ∑ j, rest q (axis i) (axis j) x y ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [rest, FourForm.swap_apply]
    ring
  rw [e] at h2
  simp only [FourForm.swap_apply] at h2
  have h3 : 0 ≤ ∑ i, ∑ j, rest q (axis i) (axis j) x y ^ 2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  have h4 : ∑ i, ∑ j, rest q (axis i) (axis j) x y ^ 2 = 0 := by linarith
  refine ⟨fun i j => ?_, by linarith⟩
  have h5 := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _).1 h4 i
    (mem_univ i)
  exact pow_eq_zero_iff two_ne_zero |>.1
    ((sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h5 j (mem_univ j))

end KeepsChances

end PhysProof.ItFromBit
