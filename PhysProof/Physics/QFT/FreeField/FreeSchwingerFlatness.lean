import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Order.Group.Lattice
import PhysProof.Physics.QFT.FreeField.FreeSchwingerHierarchy

/-! Free Schwinger Flatness — Test functions ordered in positive time vanish fast enough at time zero and at equal times to be integrated against every inverse power of the time gaps. -/

noncomputable section
open MeasureTheory Finset Set
open scoped LineDeriv SchwartzMap

namespace PhysProof.FreeSchwinger
open OSSchwartz WickPairing MassiveGreen

variable {m : ℝ} {n : ℕ}

section line

theorem exists_decay_bound (f : Test n) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, (1 + ‖x‖) ^ K * |f x| ≤ C := by
  refine ⟨2 ^ K * (Finset.Iic (K, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f,
    mul_nonneg (by positivity) (apply_nonneg _ _), fun x => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (K, 0)) (k := K) (n := 0)
    le_rfl le_rfl f x
  rw [norm_iteratedFDeriv_zero] at h
  exact h

theorem hasDerivAt_line (f : Test n) (v x : Configuration n) (s : ℝ) :
    HasDerivAt (fun r : ℝ => f (x - r • v)) (-(∂_{v} f) (x - s • v)) s := by
  have h1 : HasDerivAt (fun r : ℝ => x - r • v) (-v) s := by
    have h := ((hasDerivAt_id s).smul_const v).const_sub x
    rw [one_smul] at h
    exact h
  have h2 := (f.differentiableAt (x := x - s • v)).hasFDerivAt.comp_hasDerivAt s h1
  refine h2.congr_deriv ?_
  rw [map_neg, SchwartzMap.lineDerivOp_apply_eq_fderiv]

theorem lineDeriv_eq_zero {f : Test n} {v x : Configuration n} {δ t : ℝ}
    (h : ∀ s, δ ≤ s → f (x - s • v) = 0) (ht : δ ≤ t) : (∂_{v} f) (x - t • v) = 0 := by
  have h1 := (hasDerivAt_line f v x t).hasDerivWithinAt (s := Ici t)
  have h2 : HasDerivWithinAt (fun r : ℝ => f (x - r • v)) 0 (Ici t) t :=
    (hasDerivWithinAt_const t (Ici t) (0 : ℝ)).congr (fun s hs => h s (ht.trans hs)) (h t ht)
  have h3 := (uniqueDiffWithinAt_Ici t).eq_deriv _ h1 h2
  exact neg_eq_zero.mp h3

theorem exists_flat_bound (v : Configuration n) (K P : ℕ) :
    ∀ f : Test n, ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Configuration n) (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
      (∀ s, δ ≤ s → f (x - s • v) = 0) → (1 + ‖x‖) ^ K * |f x| ≤ C * δ ^ P := by
  induction P with
  | zero =>
    intro f
    obtain ⟨C, hC, h⟩ := exists_decay_bound f K
    exact ⟨C, hC, fun x δ _ _ _ => by rw [pow_zero, mul_one]; exact h x⟩
  | succ P ih =>
    intro f
    obtain ⟨C, hC, h⟩ := ih (∂_{v} f)
    refine ⟨(1 + ‖v‖) ^ K * C, by positivity, fun x δ h0 h1 hf => ?_⟩
    have hx : 0 < (1 + ‖x‖) ^ K := by positivity
    have hbound : ∀ s ∈ Ico (0 : ℝ) δ, ‖-(∂_{v} f) (x - s • v)‖ ≤
        (1 + ‖v‖) ^ K * C * δ ^ P / (1 + ‖x‖) ^ K := by
      intro s hs
      have h2 := h (x - s • v) (δ - s) (sub_nonneg.mpr hs.2.le) (by linarith [hs.1])
        fun r hr => by
          rw [sub_sub, ← add_smul]
          exact lineDeriv_eq_zero hf (by linarith)
      have h3 : (δ - s) ^ P ≤ δ ^ P :=
        pow_le_pow_left₀ (sub_nonneg.mpr hs.2.le) (by linarith [hs.1]) P
      have h4 : 1 + ‖x‖ ≤ (1 + ‖v‖) * (1 + ‖x - s • v‖) := by
        have h5 : ‖x‖ ≤ ‖x - s • v‖ + ‖s • v‖ := by
          simpa using norm_add_le (x - s • v) (s • v)
        have h6 : ‖s • v‖ ≤ ‖v‖ := by
          rw [norm_smul, Real.norm_of_nonneg hs.1]
          exact mul_le_of_le_one_left (norm_nonneg v) (hs.2.le.trans h1)
        nlinarith [norm_nonneg v, norm_nonneg (x - s • v),
          mul_nonneg (norm_nonneg v) (norm_nonneg (x - s • v))]
      rw [norm_neg, Real.norm_eq_abs, le_div_iff₀ hx]
      calc |(∂_{v} f) (x - s • v)| * (1 + ‖x‖) ^ K
          ≤ |(∂_{v} f) (x - s • v)| * ((1 + ‖v‖) * (1 + ‖x - s • v‖)) ^ K :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h4 K) (abs_nonneg _)
        _ = (1 + ‖v‖) ^ K * ((1 + ‖x - s • v‖) ^ K * |(∂_{v} f) (x - s • v)|) := by
            rw [mul_pow]
            ring
        _ ≤ (1 + ‖v‖) ^ K * (C * δ ^ P) :=
            mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hC))
              (by positivity)
        _ = _ := (mul_assoc _ _ _).symm
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s _ => (hasDerivAt_line f v x s).hasDerivWithinAt) hbound δ ⟨h0, le_rfl⟩
    rw [hf δ le_rfl, zero_smul, sub_zero, zero_sub, norm_neg, Real.norm_eq_abs, sub_zero] at hmvt
    calc (1 + ‖x‖) ^ K * |f x|
        ≤ (1 + ‖x‖) ^ K * ((1 + ‖v‖) ^ K * C * δ ^ P / (1 + ‖x‖) ^ K * δ) :=
          mul_le_mul_of_nonneg_left hmvt hx.le
      _ = (1 + ‖v‖) ^ K * C * δ ^ (P + 1) := by
          rw [pow_succ]
          field_simp

theorem exists_wall_bound (f : Test n) (v : Configuration n) (K N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Configuration n) (δ : ℝ), 0 < δ →
      (∀ s, δ ≤ s → f (x - s • v) = 0) →
        (1 + ‖x‖) ^ K * |f x| * ((δ ^ 2)⁻¹) ^ N ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_flat_bound v K (2 * N) f
  obtain ⟨C', hC', h'⟩ := exists_decay_bound f K
  refine ⟨C + C', add_nonneg hC hC', fun x δ hδ hf => ?_⟩
  rcases le_or_gt δ 1 with h1 | h1
  · have h2 := h x δ hδ.le h1 hf
    calc (1 + ‖x‖) ^ K * |f x| * ((δ ^ 2)⁻¹) ^ N ≤ C * δ ^ (2 * N) * ((δ ^ 2)⁻¹) ^ N :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = C := by
          rw [pow_mul, inv_pow, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
      _ ≤ C + C' := le_add_of_nonneg_right hC'
  · have h2 : ((δ ^ 2)⁻¹) ^ N ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ h1.le))
    calc (1 + ‖x‖) ^ K * |f x| * ((δ ^ 2)⁻¹) ^ N ≤ (1 + ‖x‖) ^ K * |f x| * 1 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ C + C' := by
          rw [mul_one]
          exact (h' x).trans (le_add_of_nonneg_left hC)

end line

section walls

def timeUnit (a : Fin n) : Configuration n := EuclideanSpace.single (coordinateIndex n (a, 0)) 1

theorem time_point_sub_timeUnit (x : Configuration n) (s : ℝ) (a i : Fin n) :
    time (point (x - s • timeUnit a) i) = time (point x i) - if i = a then s else 0 := by
  have h : ∀ y : Configuration n, time (point y i) = y (coordinateIndex n (i, 0)) := fun y =>
    point_coord y i 0
  rw [h, h, PiLp.sub_apply, PiLp.smul_apply, timeUnit, PiLp.single_apply]
  congr 1
  have h2 : (coordinateIndex n (i, 0) = coordinateIndex n (a, 0)) ↔ i = a := by
    rw [(coordinateIndex n).injective.eq_iff, Prod.mk.injEq]
    exact and_iff_left rfl
  simp only [h2, smul_eq_mul, mul_ite, mul_one, mul_zero]

theorem _root_.PhysProof.OSSchwartz.PositiveTimeOrdered.time_pos {f : Test n}
    (hf : PositiveTimeOrdered f) {x : Configuration n} (hx : f x ≠ 0) (a : Fin n) :
    0 < time (point x a) := by
  by_contra h
  refine hx (hf.1 x ⟨a, ?_⟩)
  rw [← time_point]
  exact not_lt.mp h

theorem _root_.PhysProof.OSSchwartz.PositiveTimeOrdered.eq_zero_of_time_nonpos {f : Test n}
    (hf : PositiveTimeOrdered f) {x : Configuration n} {a : Fin n}
    (h : time (point x a) ≤ 0) : f x = 0 := by
  by_contra hx
  exact absurd (hf.time_pos hx a) (not_lt.mpr h)

theorem _root_.PhysProof.OSSchwartz.PositiveTimeOrdered.eq_zero_of_time_le {f : Test n}
    (hf : PositiveTimeOrdered f) {x : Configuration n} {a b : Fin n} (hab : a < b)
    (h : time (point x b) ≤ time (point x a)) : f x = 0 := by
  by_contra hx
  exact absurd (hf.2 x hx a b hab) (not_lt.mpr h)

abbrev Wall (n : ℕ) := Option (Fin n × Option (Fin n))

def wallGap (x : Configuration n) : Wall n → ℝ
  | none => 1
  | some (a, none) => time (point x a)
  | some (a, some b) => time (point x a) - time (point x b)

def singular (x : Configuration n) : ℝ := ∑ w : Wall n, (wallGap x w ^ 2)⁻¹

theorem le_singular (x : Configuration n) (w : Wall n) : (wallGap x w ^ 2)⁻¹ ≤ singular x :=
  Finset.single_le_sum (f := fun w => (wallGap x w ^ 2)⁻¹) (fun _ _ => by positivity)
    (Finset.mem_univ w)

theorem one_le_singular (x : Configuration n) : 1 ≤ singular x := by
  have h := le_singular x none
  simpa [wallGap] using h

theorem measurable_singular : Measurable (singular : Configuration n → ℝ) := by
  have h : ∀ a : Fin n, Measurable fun x : Configuration n => time (point x a) := fun a =>
    measurable_time.comp (measurable_point a)
  unfold singular
  refine Finset.measurable_sum _ fun w _ => Measurable.inv (Measurable.pow_const ?_ 2)
  match w with
  | none => exact measurable_const
  | some (a, none) => exact h a
  | some (a, some b) => exact (h a).sub (h b)

theorem exists_order_bound {f : Test n} (hf : PositiveTimeOrdered f) {a b : Fin n} (hab : a < b)
    (K N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Configuration n,
      (1 + ‖x‖) ^ K * |f x| * (((time (point x b) - time (point x a)) ^ 2)⁻¹) ^ N ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_wall_bound f (timeUnit b) K N
  refine ⟨C, hC, fun x => ?_⟩
  by_cases hx : f x = 0
  · rw [hx, abs_zero, mul_zero, zero_mul]
    exact hC
  · refine h x _ (sub_pos.mpr (hf.2 x hx a b hab)) fun s hs => hf.eq_zero_of_time_le hab ?_
    rw [time_point_sub_timeUnit, time_point_sub_timeUnit, if_pos rfl, if_neg hab.ne]
    linarith

theorem exists_gap_bound {f : Test n} (hf : PositiveTimeOrdered f) (w : Wall n) (K N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Configuration n,
      (1 + ‖x‖) ^ K * |f x| * ((wallGap x w ^ 2)⁻¹) ^ N ≤ C := by
  have htriv : ∀ x : Configuration n, ∀ r : ℝ, r ≤ 1 →
      (1 + ‖x‖) ^ K * |f x| * r ≤ (1 + ‖x‖) ^ K * |f x| := fun x r hr =>
    mul_le_of_le_one_right (by positivity) hr
  obtain ⟨C₀, hC₀, h₀⟩ := exists_decay_bound f K
  match w with
  | none =>
    refine ⟨C₀, hC₀, fun x => (htriv x _ ?_).trans (h₀ x)⟩
    simp [wallGap]
  | some (a, none) =>
    obtain ⟨C, hC, h⟩ := exists_wall_bound f (timeUnit a) K N
    refine ⟨C, hC, fun x => ?_⟩
    by_cases hx : f x = 0
    · rw [hx, abs_zero, mul_zero, zero_mul]
      exact hC
    · refine h x _ (hf.time_pos hx a) fun s hs => hf.eq_zero_of_time_nonpos (a := a) ?_
      have hs' : time (point x a) ≤ s := hs
      rw [time_point_sub_timeUnit, if_pos rfl]
      linarith
  | some (a, some b) =>
    rcases lt_trichotomy a b with hab | rfl | hab
    · obtain ⟨C, hC, h⟩ := exists_order_bound hf hab K N
      refine ⟨C, hC, fun x => ?_⟩
      have hsq : wallGap x (some (a, some b)) ^ 2 =
          (time (point x b) - time (point x a)) ^ 2 := by
        simp only [wallGap]
        ring
      rw [hsq]
      exact h x
    · refine ⟨C₀, hC₀, fun x => (htriv x _ ?_).trans (h₀ x)⟩
      have hz : wallGap x (some (a, some a)) = 0 := by simp only [wallGap, sub_self]
      rw [hz]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    · obtain ⟨C, hC, h⟩ := exists_order_bound hf hab K N
      exact ⟨C, hC, fun x => h x⟩

theorem exists_singular_bound {f : Test n} (hf : PositiveTimeOrdered f) (K N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Configuration n,
      (1 + ‖x‖) ^ K * |f x| * singular x ^ N ≤ C := by
  choose C hC h using fun w => exists_gap_bound hf w K N
  refine ⟨(Fintype.card (Wall n) : ℝ) ^ N * ∑ w, C w,
    mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => hC w), fun x => ?_⟩
  obtain ⟨w, _, hw⟩ := Finset.exists_max_image (univ : Finset (Wall n))
    (fun w => (wallGap x w ^ 2)⁻¹) ⟨none, Finset.mem_univ _⟩
  have h1 : singular x ≤ (Fintype.card (Wall n) : ℝ) * (wallGap x w ^ 2)⁻¹ := by
    have h2 := Finset.sum_le_card_nsmul (univ : Finset (Wall n))
      (fun w => (wallGap x w ^ 2)⁻¹) _ hw
    rwa [nsmul_eq_mul, Finset.card_univ] at h2
  have h0 : 0 ≤ singular x := zero_le_one.trans (one_le_singular x)
  calc (1 + ‖x‖) ^ K * |f x| * singular x ^ N
      ≤ (1 + ‖x‖) ^ K * |f x| * ((Fintype.card (Wall n) : ℝ) * (wallGap x w ^ 2)⁻¹) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 N) (by positivity)
    _ = (Fintype.card (Wall n) : ℝ) ^ N *
          ((1 + ‖x‖) ^ K * |f x| * ((wallGap x w ^ 2)⁻¹) ^ N) := by
        rw [mul_pow]
        ring
    _ ≤ (Fintype.card (Wall n) : ℝ) ^ N * ∑ w, C w :=
        mul_le_mul_of_nonneg_left ((h w x).trans
          (Finset.single_le_sum (f := C) (fun w _ => hC w) (Finset.mem_univ w))) (by positivity)

theorem integrable_mul_singular {f : Test n} (hf : PositiveTimeOrdered f) (N : ℕ) :
    Integrable fun x : Configuration n => |f x| * singular x ^ N := by
  obtain ⟨C, hC, h⟩ := exists_singular_bound hf (4 * n + 1) N
  have hdom : Integrable fun x : Configuration n => C * (1 + ‖x‖) ^ (-((4 * n + 1 : ℕ) : ℝ)) :=
    (integrable_one_add_norm (by
      rw [finrank_euclideanSpace_fin]
      push_cast
      linarith)).const_mul C
  refine hdom.mono' ((f.continuous.measurable.abs).mul
    (measurable_singular.pow_const N)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have h0 : 0 ≤ singular x := zero_le_one.trans (one_le_singular x)
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc |f x| * singular x ^ N * (1 + ‖x‖) ^ (4 * n + 1)
      = (1 + ‖x‖) ^ (4 * n + 1) * |f x| * singular x ^ N := by ring
    _ ≤ C := h x

end walls

section kernels

theorem abs_time_le (u : Spacetime) : |time u| ≤ ‖u‖ := PiLp.norm_apply_le (p := 2) u 0

theorem time_sub (u v : Spacetime) : time (u - v) = time u - time v := rfl

theorem time_add (u v : Spacetime) : time (u + v) = time u + time v := rfl

theorem propagator_le {u w : Spacetime} {v t : ℝ} (hv : 0 < v) (ht : 0 ≤ t)
    (h : v + t ≤ |time u - time w|) :
    propagator m u w ≤ Real.exp (-(m * t)) * (v ^ 2)⁻¹ := by
  have h1 : v + t ≤ ‖u - w‖ := h.trans (abs_time_le (u - w))
  have h2 : v ^ 2 + t ^ 2 ≤ ‖u - w‖ ^ 2 := by
    nlinarith [mul_nonneg hv.le ht, norm_nonneg (u - w)]
  refine (green_le (m := m) hv h2).trans ?_
  rw [← div_eq_mul_inv]
  refine div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) ?_
  have hpi : 1 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  exact le_mul_of_one_le_left (by positivity) hpi

theorem pointKernel_le_singular {f : Test n} (hf : PositiveTimeOrdered f)
    {x : Configuration n} (hx : f x ≠ 0) {a b : Fin n} (hab : a ≠ b) :
    pointKernel m (point x) a b ≤ singular x := by
  have hne : time (point x a) - time (point x b) ≠ 0 := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact (sub_neg.mpr (hf.2 x hx a b h)).ne
    · exact (sub_pos.mpr (hf.2 x hx b a h)).ne'
  have h := propagator_le (m := m) (abs_pos.mpr hne) le_rfl
    (add_zero |time (point x a) - time (point x b)|).le
  rw [mul_zero, neg_zero, Real.exp_zero, one_mul, sq_abs] at h
  exact h.trans (le_singular x (some (a, some b)))

def joinKernel {j k : ℕ} (m : ℝ) (d : Spacetime) (x : Configuration j) (y : Configuration k)
    (a : Fin j) (b : Fin k) : ℝ :=
  propagator m (reflectPoint (point x a)) (point y b + d)

theorem joinKernel_nonneg {j k : ℕ} (d : Spacetime) (x : Configuration j) (y : Configuration k)
    (a : Fin j) (b : Fin k) : 0 ≤ joinKernel m d x y a b := propagator_nonneg _ _

theorem joinKernel_le {j k : ℕ} {d : Spacetime} (hd : 0 ≤ time d)
    {x : Configuration j} {y : Configuration k} {a : Fin j} {b : Fin k}
    (hx : 0 < time (point x a)) (hy : 0 < time (point y b)) :
    joinKernel m d x y a b ≤ Real.exp (-(m * time d)) * singular x := by
  have h : time (point x a) + time d ≤
      |time (reflectPoint (point x a)) - time (point y b + d)| := by
    rw [time_reflectPoint, time_add]
    refine le_trans ?_ (neg_le_abs _)
    linarith
  refine (propagator_le (m := m) hx hd h).trans ?_
  exact mul_le_mul_of_nonneg_left (le_singular x (some (a, none))) (Real.exp_pos _).le

end kernels

end PhysProof.FreeSchwinger
