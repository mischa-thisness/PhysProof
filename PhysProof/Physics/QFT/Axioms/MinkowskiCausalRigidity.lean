import PhysProof.Physics.QFT.Axioms.MinkowskiLightRay
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import PhysProof.Util.AssertPureKernel

/-! Causal Order Fixes Minkowski Space — With three space dimensions, its order isomorphisms are exactly the orthochronous Lorentz maps with a positive dilation and a translation. With one space dimension there are others. -/

namespace PhysProof

namespace LCQFT

theorem lorentzInner_symm (v w : MinkowskiSpace) : lorentzInner v w = lorentzInner w v := by
  simp only [lorentzInner_apply]; ring

theorem lorentzInner_add_left (u v w : MinkowskiSpace) :
    lorentzInner (u + v) w = lorentzInner u w + lorentzInner v w := by
  simp only [lorentzInner_apply, Pi.add_apply]; ring

theorem lorentzInner_sub_left (u v w : MinkowskiSpace) :
    lorentzInner (u - v) w = lorentzInner u w - lorentzInner v w := by
  simp only [lorentzInner_apply, Pi.sub_apply]; ring

theorem lorentzInner_smul_left (c : ℝ) (v w : MinkowskiSpace) :
    lorentzInner (c • v) w = c * lorentzInner v w := by
  simp only [lorentzInner_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem lorentzInner_add_right (u v w : MinkowskiSpace) :
    lorentzInner u (v + w) = lorentzInner u v + lorentzInner u w := by
  simp only [lorentzInner_apply, Pi.add_apply]; ring

theorem lorentzInner_sub_right (u v w : MinkowskiSpace) :
    lorentzInner u (v - w) = lorentzInner u v - lorentzInner u w := by
  simp only [lorentzInner_apply, Pi.sub_apply]; ring

theorem lorentzInner_smul_right (c : ℝ) (v w : MinkowskiSpace) :
    lorentzInner v (c • w) = c * lorentzInner v w := by
  simp only [lorentzInner_apply, Pi.smul_apply, smul_eq_mul]; ring

def IsFutureNull (n : MinkowskiSpace) : Prop := 0 < n 0 ∧ lorentzInner n n = 0

theorem isNullPair_iff_isFutureNull {x y : MinkowskiSpace} :
    IsNullPair x y ↔ IsFutureNull (y - x) := by
  rw [isNullPair_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨sub_pos.2 (lt_of_minkowskiPrecedes_of_ne h1 h2), h3⟩
  · rintro ⟨h1, h2⟩
    have h0 : x 0 < y 0 := sub_pos.1 h1
    exact ⟨⟨h0.le, h2.le⟩, fun h => h0.ne (congrFun h 0), h2⟩

theorem IsFutureNull.smul {n : MinkowskiSpace} (hn : IsFutureNull n) {t : ℝ} (ht : 0 < t) :
    IsFutureNull (t • n) :=
  ⟨mul_pos ht hn.1, by rw [lorentzInner_smul_left, lorentzInner_smul_right, hn.2]; simp⟩

theorem sum_sq_of_orthogonal {n w : MinkowskiSpace} (hn : IsFutureNull n)
    (h : lorentzInner w n = 0) :
    lorentzInner w w = (w 1 - w 0 / n 0 * n 1) ^ 2 + (w 2 - w 0 / n 0 * n 2) ^ 2 +
      (w 3 - w 0 / n 0 * n 3) ^ 2 := by
  obtain ⟨t, ht⟩ : ∃ t, t = w 0 / n 0 := ⟨_, rfl⟩
  have hw : w 0 = t * n 0 := by rw [ht, div_mul_cancel₀ _ hn.1.ne']
  have h2 := hn.2
  rw [lorentzInner_apply] at h h2
  rw [lorentzInner_apply, ← ht]
  rw [hw] at h ⊢
  linear_combination (2 * t) * h - t ^ 2 * h2

theorem lorentzInner_self_nonneg_of_orthogonal {n w : MinkowskiSpace} (hn : IsFutureNull n)
    (h : lorentzInner w n = 0) : 0 ≤ lorentzInner w w := by
  rw [sum_sq_of_orthogonal hn h]
  positivity

theorem eq_smul_of_orthogonal {n w : MinkowskiSpace} (hn : IsFutureNull n)
    (h : lorentzInner w n = 0) (hw : lorentzInner w w = 0) : w = (w 0 / n 0) • n := by
  rw [sum_sq_of_orthogonal hn h] at hw
  have a1 := sq_nonneg (w 1 - w 0 / n 0 * n 1)
  have a2 := sq_nonneg (w 2 - w 0 / n 0 * n 2)
  have a3 := sq_nonneg (w 3 - w 0 / n 0 * n 3)
  have h1 : w 1 - w 0 / n 0 * n 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have h2 : w 2 - w 0 / n 0 * n 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have h3 : w 3 - w 0 / n 0 * n 3 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  funext i
  fin_cases i
  · exact (div_mul_cancel₀ _ hn.1.ne').symm
  · exact sub_eq_zero.1 h1
  · exact sub_eq_zero.1 h2
  · exact sub_eq_zero.1 h3

theorem orthogonal_iff_not_chronological {n : MinkowskiSpace} (hn : IsFutureNull n)
    (x p : MinkowskiSpace) : lorentzInner (p - x) n = 0 ↔
      ∀ s : ℝ, ¬ MinkowskiChronological (x + s • n) p ∧ ¬ MinkowskiChronological p (x + s • n) := by
  have hQ : ∀ s : ℝ, lorentzInner (p - (x + s • n)) (p - (x + s • n)) =
      lorentzInner (p - x) (p - x) - 2 * s * lorentzInner (p - x) n := fun s => by
    rw [← sub_sub, lorentzInner_sub_left _ (s • n), lorentzInner_sub_right _ _ (s • n),
      lorentzInner_sub_right (s • n) _ (s • n), lorentzInner_smul_left, lorentzInner_smul_left,
      lorentzInner_smul_right, lorentzInner_smul_right, hn.2, lorentzInner_symm n (p - x)]
    ring
  have hneg : ∀ a b : MinkowskiSpace, lorentzInner (a - b) (a - b) =
      lorentzInner (b - a) (b - a) := fun a b => by
    simp only [lorentzInner_apply, Pi.sub_apply]; ring
  constructor
  · intro h s
    have h1 : 0 ≤ lorentzInner (p - (x + s • n)) (p - (x + s • n)) := by
      rw [hQ, h, mul_zero, sub_zero]
      exact lorentzInner_self_nonneg_of_orthogonal hn h
    exact ⟨fun h2 => absurd h2.2 (not_lt.2 h1), fun h2 => absurd h2.2 (not_lt.2 (hneg _ _ ▸ h1))⟩
  · intro h
    by_contra hc
    have h1 := hQ ((lorentzInner (p - x) (p - x) + 1) / (2 * lorentzInner (p - x) n))
    have h2 := h ((lorentzInner (p - x) (p - x) + 1) / (2 * lorentzInner (p - x) n))
    have h3 : 2 * ((lorentzInner (p - x) (p - x) + 1) / (2 * lorentzInner (p - x) n)) *
        lorentzInner (p - x) n = lorentzInner (p - x) (p - x) + 1 := by field_simp
    rw [h3, sub_add_cancel_left] at h1
    generalize x + ((lorentzInner (p - x) (p - x) + 1) / (2 * lorentzInner (p - x) n)) • n = z
      at h1 h2
    rcases lt_trichotomy (z 0) (p 0) with h4 | h4 | h4
    · exact h2.1 ⟨h4, by rw [h1]; norm_num⟩
    · rw [lorentzInner_apply] at h1
      simp only [Pi.sub_apply, h4, sub_self] at h1
      nlinarith [mul_self_nonneg (p 1 - z 1), mul_self_nonneg (p 2 - z 2),
        mul_self_nonneg (p 3 - z 3)]
    · exact h2.2 ⟨h4, by rw [hneg, h1]; norm_num⟩

section CausalIso

variable (f : MinkowskiSpace ≃ MinkowskiSpace)

def IsCausalIso : Prop := ∀ x y, MinkowskiPrecedes (f x) (f y) ↔ MinkowskiPrecedes x y

variable {f}

theorem IsCausalIso.symm (hf : IsCausalIso f) : IsCausalIso f.symm := fun x y => by
  rw [← hf, f.apply_symm_apply, f.apply_symm_apply]

theorem IsCausalIso.isNullPair (hf : IsCausalIso f) {x y : MinkowskiSpace} (h : IsNullPair x y) :
    IsNullPair (f x) (f y) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨(hf _ _).2 h1, fun h => h2 (f.injective h), fun z w a b c d => ?_⟩
  obtain ⟨z, rfl⟩ := f.surjective z
  obtain ⟨w, rfl⟩ := f.surjective w
  exact (h3 z w ((hf _ _).1 a) ((hf _ _).1 b) ((hf _ _).1 c) ((hf _ _).1 d)).imp
    (hf _ _).2 (hf _ _).2

theorem IsCausalIso.isNullPair_iff (hf : IsCausalIso f) {x y : MinkowskiSpace} :
    IsNullPair (f x) (f y) ↔ IsNullPair x y :=
  ⟨fun h => by simpa using hf.symm.isNullPair h, hf.isNullPair⟩

theorem IsCausalIso.chronological_iff (hf : IsCausalIso f) {x y : MinkowskiSpace} :
    MinkowskiChronological (f x) (f y) ↔ MinkowskiChronological x y := by
  rw [minkowskiChronological_iff, minkowskiChronological_iff, hf x y, hf.isNullPair_iff,
    f.injective.ne_iff]

theorem IsCausalIso.step (hf : IsCausalIso f) {n : MinkowskiSpace} (hn : IsFutureNull n)
    (x : MinkowskiSpace) : IsFutureNull (f (x + n) - f x) :=
  isNullPair_iff_isFutureNull.1 (hf.isNullPair (isNullPair_iff_isFutureNull.2 (by simpa using hn)))

theorem IsCausalIso.null_on_line (hf : IsCausalIso f) {n : MinkowskiSpace} (hn : IsFutureNull n)
    (x : MinkowskiSpace) (s t : ℝ) :
    lorentzInner (f (x + t • n) - f (x + s • n)) (f (x + t • n) - f (x + s • n)) = 0 := by
  have key : ∀ s t : ℝ, s < t →
      lorentzInner (f (x + t • n) - f (x + s • n)) (f (x + t • n) - f (x + s • n)) = 0 := by
    intro s t hst
    have h := (hf.step (hn.smul (sub_pos.2 hst)) (x + s • n)).2
    rwa [add_assoc, ← add_smul, add_sub_cancel] at h
  rcases lt_trichotomy s t with h | rfl | h
  · exact key s t h
  · simp [lorentzInner_apply]
  · have h1 := key t s h
    rw [← neg_sub, ← neg_one_smul ℝ, lorentzInner_smul_left, lorentzInner_smul_right, h1]
    simp

theorem IsCausalIso.line (hf : IsCausalIso f) {n : MinkowskiSpace} (hn : IsFutureNull n)
    (x : MinkowskiSpace) (s : ℝ) : ∃ t : ℝ, f (x + s • n) = f x + t • (f (x + n) - f x) := by
  have h1 := hf.null_on_line hn x 0 s
  have h2 := hf.null_on_line hn x 1 s
  rw [zero_smul, add_zero] at h1
  have h3 := (hf.step hn x).2
  rw [one_smul, ← sub_sub_sub_cancel_right _ _ (f x)] at h2
  refine ⟨_, sub_eq_iff_eq_add'.1 (eq_smul_of_orthogonal (hf.step hn x) ?_ h1)⟩
  generalize f (x + n) - f x = u at h2 h3 ⊢
  generalize f (x + s • n) - f x = w at h1 h2 ⊢
  rw [lorentzInner_sub_left, lorentzInner_sub_right, lorentzInner_sub_right, h1, h3,
    lorentzInner_symm u w] at h2
  linarith

theorem IsCausalIso.line_surjective (hf : IsCausalIso f) {n : MinkowskiSpace} (hn : IsFutureNull n)
    (x : MinkowskiSpace) (t : ℝ) : ∃ s : ℝ, f (x + s • n) = f x + t • (f (x + n) - f x) := by
  obtain ⟨s, hs⟩ := hf.symm.line (hf.step hn x) (f x) t
  rw [add_sub_cancel, f.symm_apply_apply, f.symm_apply_apply, add_sub_cancel_left] at hs
  exact ⟨s, by rw [← hs, f.apply_symm_apply]⟩

theorem IsCausalIso.orthogonal_iff (hf : IsCausalIso f) {n : MinkowskiSpace} (hn : IsFutureNull n)
    (x p : MinkowskiSpace) :
    lorentzInner (f p - f x) (f (x + n) - f x) = 0 ↔ lorentzInner (p - x) n = 0 := by
  rw [orthogonal_iff_not_chronological hn, orthogonal_iff_not_chronological (hf.step hn x)]
  constructor
  · intro h s
    obtain ⟨t, ht⟩ := hf.line hn x s
    have := h t
    rwa [← ht, hf.chronological_iff, hf.chronological_iff] at this
  · intro h t
    obtain ⟨s, hs⟩ := hf.line_surjective hn x t
    rw [← hs, hf.chronological_iff, hf.chronological_iff]
    exact h s

theorem IsCausalIso.parallel (hf : IsCausalIso f) {n : MinkowskiSpace} (hn : IsFutureNull n)
    (x y : MinkowskiSpace) : ∃ c : ℝ, f (y + n) - f y = c • (f (x + n) - f x) := by
  have hu := hf.step hn x
  have hv := hf.step hn y
  have hx := hf.orthogonal_iff hn x
  have hy := hf.orthogonal_iff hn y
  generalize f (x + n) - f x = u at hu hx ⊢
  generalize f (y + n) - f y = v at hv hy ⊢
  suffices h : lorentzInner v u = 0 from ⟨_, eq_smul_of_orthogonal hu h hv.2⟩
  by_contra hk
  have hq : ∀ a : ℝ, ∃ p, lorentzInner (f p - f x) u = 0 ∧ lorentzInner (f p - f y) v = a := by
    intro a
    refine ⟨f.symm (((lorentzInner (f y) v + a) / lorentzInner v u) • u +
      (lorentzInner (f x) u / lorentzInner v u) • v), ?_, ?_⟩ <;>
    · rw [f.apply_symm_apply, lorentzInner_sub_left, lorentzInner_add_left,
        lorentzInner_smul_left, lorentzInner_smul_left]
      simp only [hu.2, hv.2, lorentzInner_symm u v]
      field_simp
      ring
  obtain ⟨p, h1, h2⟩ := hq 0
  obtain ⟨q, h3, h4⟩ := hq 1
  rw [hx] at h1 h3
  rw [hy] at h2
  have h5 : lorentzInner (q - y) n = 0 := by
    simp only [lorentzInner_sub_left] at h1 h2 h3 ⊢
    linarith
  rw [← hy, h4] at h5
  exact one_ne_zero h5

theorem IsCausalIso.step_add (hf : IsCausalIso f) {n m : MinkowskiSpace} (hn : IsFutureNull n)
    (hm : IsFutureNull m) (hnm : lorentzInner m n ≠ 0) (x : MinkowskiSpace) :
    f (x + m + n) - f (x + m) = f (x + n) - f x := by
  obtain ⟨c, hc⟩ := hf.parallel hn x (x + m)
  obtain ⟨d, hd⟩ := hf.parallel hm (x + n) x
  have h1 : lorentzInner (f (x + n + m) - f (x + n)) (f (x + n) - f x) ≠ 0 := by
    intro h
    have h2 := (hf.orthogonal_iff hn x (x + n + m)).1 (by
      rw [← sub_add_sub_cancel _ (f (x + n)), lorentzInner_add_left, h, (hf.step hn x).2, add_zero])
    rw [add_assoc, add_sub_cancel_left, lorentzInner_add_left, hn.2, zero_add] at h2
    exact hnm h2
  have h2 : (f (x + n + m) - f (x + n)) + (f (x + n) - f x) =
      (f (x + m + n) - f (x + m)) + (f (x + m) - f x) := by
    rw [add_right_comm x m n]; abel
  rw [hc, hd] at h2
  have h3 := congrArg (lorentzInner (f (x + n + m) - f (x + n))) h2
  simp only [lorentzInner_add_right, lorentzInner_smul_right, (hf.step hm (x + n)).2, mul_zero,
    add_zero, zero_add] at h3
  have h4 : c = 1 := (mul_right_cancel₀ h1 (by rw [one_mul]; exact h3)).symm
  rw [hc, h4, one_smul]

end CausalIso

def nullVec (i : Fin 4) (σ : ℝ) : MinkowskiSpace := Pi.single 0 1 + σ • Pi.single i 1

theorem isFutureNull_nullVec {i : Fin 4} (hi : i ≠ 0) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    IsFutureNull (nullVec i σ) := by
  constructor
  · simp [nullVec, hi.symm]
  · rw [lorentzInner_apply]
    fin_cases i
    · exact (hi rfl).elim
    all_goals
      simp [nullVec]
      nlinarith

theorem addSubgroup_eq_top (S : AddSubgroup MinkowskiSpace)
    (h : ∀ t : ℝ, 0 < t → ∀ i : Fin 4, i ≠ 0 → t • nullVec i 1 ∈ S ∧ t • nullVec i (-1) ∈ S) :
    S = ⊤ := by
  have h1 : ∀ (t : ℝ) (i : Fin 4), i ≠ 0 → t • nullVec i 1 ∈ S ∧ t • nullVec i (-1) ∈ S := by
    intro t i hi
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have := h (-t) (neg_pos.2 ht) i hi
      rw [neg_smul, neg_smul, S.neg_mem_iff, S.neg_mem_iff] at this
      exact this
    · simp [S.zero_mem]
    · exact h t ht i hi
  refine eq_top_iff.2 fun v _ => ?_
  have e : v = ((v 0 + v 1) / 2) • nullVec 1 1 + ((v 0 - v 1) / 2) • nullVec 1 (-1) +
      ((v 2 / 2) • nullVec 2 1 + (-(v 2 / 2)) • nullVec 2 (-1)) +
      ((v 3 / 2) • nullVec 3 1 + (-(v 3 / 2)) • nullVec 3 (-1)) := by
    funext i
    fin_cases i <;> simp [nullVec] <;> ring
  rw [e]
  exact S.add_mem (S.add_mem (S.add_mem (h1 _ 1 (by decide)).1 (h1 _ 1 (by decide)).2)
    (S.add_mem (h1 _ 2 (by decide)).1 (h1 _ 2 (by decide)).2))
    (S.add_mem (h1 _ 3 (by decide)).1 (h1 _ 3 (by decide)).2)

section Affine

variable {f : MinkowskiSpace ≃ MinkowskiSpace}

theorem lorentzInner_nullVec {i : Fin 4} (hi : i ≠ 0) (σ : ℝ) (n : MinkowskiSpace) :
    lorentzInner (nullVec i σ) n = -n 0 + σ * n i := by
  rw [lorentzInner_apply]
  fin_cases i
  · exact (hi rfl).elim
  all_goals simp [nullVec]

theorem eq_zero_of_null {n : MinkowskiSpace} (hn : IsFutureNull n) {i j : Fin 4} (hi : i ≠ 0)
    (hj : j ≠ 0) (hij : i ≠ j) {σ : ℝ} (hσ : σ ^ 2 = 1) (h : -n 0 + σ * n i = 0) : n j = 0 := by
  have h1 := hn.2
  rw [lorentzInner_apply] at h1
  have h2 : n i ^ 2 = n 0 ^ 2 := by
    have : n 0 = σ * n i := by linarith
    rw [this, mul_pow, hσ, one_mul]
  refine pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _))
  fin_cases i <;> fin_cases j <;> simp_all <;>
    nlinarith [sq_nonneg (n 1), sq_nonneg (n 2), sq_nonneg (n 3)]

theorem IsCausalIso.step_const (hf : IsCausalIso f) {n : MinkowskiSpace} (hn : IsFutureNull n)
    (x y : MinkowskiSpace) : f (x + n) - f x = f (y + n) - f y := by
  let S : AddSubgroup MinkowskiSpace :=
    { carrier := {v | ∀ x, f (x + v + n) - f (x + v) = f (x + n) - f x}
      zero_mem' := fun x => by simp
      add_mem' := fun {a b} ha hb x => by
        rw [← add_assoc, hb (x + a), ha x]
      neg_mem' := fun {a} ha x => by
        have := ha (x + -a)
        rw [neg_add_cancel_right] at this
        exact this.symm }
  have good : ∀ t : ℝ, 0 < t → ∀ i : Fin 4, i ≠ 0 → ∀ σ : ℝ, σ ^ 2 = 1 → -n 0 + σ * n i ≠ 0 →
      t • nullVec i σ ∈ S := by
    intro t ht i hi σ hσ h x
    refine hf.step_add hn ((isFutureNull_nullVec hi hσ).smul ht) ?_ x
    rw [lorentzInner_smul_left, lorentzInner_nullVec hi]
    exact mul_ne_zero ht.ne' h
  have hpos := hn.1
  have all : ∀ t : ℝ, 0 < t → ∀ i : Fin 4, i ≠ 0 → ∀ σ : ℝ, σ ^ 2 = 1 → t • nullVec i σ ∈ S := by
    intro t ht i hi σ hσ
    by_cases h : -n 0 + σ * n i = 0
    · obtain ⟨j, hj, hij⟩ : ∃ j : Fin 4, j ≠ 0 ∧ i ≠ j := by
        fin_cases i
        · exact (hi rfl).elim
        · exact ⟨2, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
      have h0 := eq_zero_of_null hn hi hj hij hσ h
      have e : t • nullVec i σ = t • nullVec j 1 + t • nullVec j (-1) - t • nullVec i (-σ) := by
        simp only [nullVec]
        module
      rw [e]
      refine S.sub_mem (S.add_mem (good t ht j hj 1 (by norm_num) ?_)
        (good t ht j hj (-1) (by norm_num) ?_)) (good t ht i hi (-σ) (by rw [neg_sq, hσ]) ?_)
      · rw [h0]; linarith
      · rw [h0]; linarith
      · intro h1; linarith
    · exact good t ht i hi σ hσ h
  have htop := addSubgroup_eq_top S fun t ht i hi =>
    ⟨all t ht i hi 1 (by norm_num), all t ht i hi (-1) (by norm_num)⟩
  have hmem : y - x ∈ S := htop ▸ AddSubgroup.mem_top _
  have h := hmem x
  rw [add_sub_cancel] at h
  exact h.symm

theorem IsCausalIso.map_add_sub (hf : IsCausalIso f) (v x : MinkowskiSpace) :
    f (x + v) - f x = f v - f 0 := by
  let S : AddSubgroup MinkowskiSpace :=
    { carrier := {v | ∀ x, f (x + v) - f x = f v - f 0}
      zero_mem' := fun x => by simp
      add_mem' := fun {a b} ha hb x => by
        have h1 := hb (x + a)
        have h2 := hb a
        have h3 := ha x
        rw [← add_assoc, ← sub_add_sub_cancel _ (f (x + a)), h1, h3,
          ← sub_add_sub_cancel (f (a + b)) (f a), h2]
      neg_mem' := fun {a} ha x => by
        have h1 := ha (x + -a)
        have h2 := ha (-a)
        rw [neg_add_cancel_right] at h1
        rw [neg_add_cancel] at h2
        rw [← neg_sub, h1, ← h2, neg_sub] }
  have h : ∀ t : ℝ, 0 < t → ∀ i : Fin 4, i ≠ 0 → ∀ σ : ℝ, σ ^ 2 = 1 → t • nullVec i σ ∈ S := by
    intro t ht i hi σ hσ x
    have := hf.step_const ((isFutureNull_nullVec hi hσ).smul ht) x 0
    rwa [zero_add] at this
  have htop := addSubgroup_eq_top S fun t ht i hi =>
    ⟨h t ht i hi 1 (by norm_num), h t ht i hi (-1) (by norm_num)⟩
  exact (htop ▸ AddSubgroup.mem_top v : v ∈ S) x

theorem IsCausalIso.continuous (hf : IsCausalIso f) : Continuous f :=
  continuous_of_order_iso (fun _ _ => (hf _ _).2) (fun _ _ => (hf.symm _ _).2)
    f.symm_apply_apply f.apply_symm_apply

theorem IsCausalIso.exists_linear (hf : IsCausalIso f) :
    ∃ F : MinkowskiSpace →ₗ[ℝ] MinkowskiSpace, ∀ x, f x = F x + f 0 := by
  let F : MinkowskiSpace →+ MinkowskiSpace :=
    { toFun := fun v => f v - f 0
      map_zero' := sub_self _
      map_add' := fun a b => by
        rw [← hf.map_add_sub b a, add_comm (f a - f 0), sub_add_sub_cancel] }
  have hF : Continuous F := hf.continuous.sub continuous_const
  exact ⟨(F.toRealLinearMap hF).toLinearMap, fun x => (sub_add_cancel (f x) (f 0)).symm⟩

end Affine

theorem conformal_of_null {F : MinkowskiSpace →ₗ[ℝ] MinkowskiSpace}
    (h : ∀ n, IsFutureNull n → lorentzInner (F n) (F n) = 0) (v w : MinkowskiSpace) :
    lorentzInner (F v) (F w) =
      -lorentzInner (F (Pi.single 0 1)) (F (Pi.single 0 1)) * lorentzInner v w := by
  have hdec : ∀ v : MinkowskiSpace, F v = v 0 • F (Pi.single 0 1) + v 1 • F (Pi.single 1 1) +
      v 2 • F (Pi.single 2 1) + v 3 • F (Pi.single 3 1) := by
    intro v
    simp only [← map_smul, ← map_add]
    congr 1
    funext i
    fin_cases i <;> simp
  have hn : ∀ a b c d : ℝ, 0 < a → a ^ 2 = b ^ 2 + c ^ 2 + d ^ 2 →
      lorentzInner (F ![a, b, c, d]) (F ![a, b, c, d]) = 0 := fun a b c d ha he =>
    h _ ⟨ha, by rw [lorentzInner_apply]; simp; linarith⟩
  have p1 := hn 1 1 0 0 one_pos (by norm_num)
  have m1 := hn 1 (-1) 0 0 one_pos (by norm_num)
  have p2 := hn 1 0 1 0 one_pos (by norm_num)
  have m2 := hn 1 0 (-1) 0 one_pos (by norm_num)
  have p3 := hn 1 0 0 1 one_pos (by norm_num)
  have m3 := hn 1 0 0 (-1) one_pos (by norm_num)
  have q12 := hn 5 3 4 0 (by norm_num) (by norm_num)
  have q13 := hn 5 3 0 4 (by norm_num) (by norm_num)
  have q23 := hn 5 0 3 4 (by norm_num) (by norm_num)
  rw [hdec v, hdec w]
  rw [hdec] at p1 m1 p2 m2 p3 m3 q12 q13 q23
  generalize F (Pi.single 0 1) = e0 at *
  generalize F (Pi.single 1 1) = e1 at *
  generalize F (Pi.single 2 1) = e2 at *
  generalize F (Pi.single 3 1) = e3 at *
  simp only [lorentzInner_add_left, lorentzInner_add_right, lorentzInner_smul_left,
    lorentzInner_smul_right, lorentzInner_symm e1 e0, lorentzInner_symm e2 e0,
    lorentzInner_symm e3 e0, lorentzInner_symm e2 e1, lorentzInner_symm e3 e1,
    lorentzInner_symm e3 e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
  rw [lorentzInner_apply v w]
  have a1 : lorentzInner e0 e1 = 0 := by linarith
  have a2 : lorentzInner e0 e2 = 0 := by linarith
  have a3 : lorentzInner e0 e3 = 0 := by linarith
  have b1 : lorentzInner e1 e1 = -lorentzInner e0 e0 := by linarith
  have b2 : lorentzInner e2 e2 = -lorentzInner e0 e0 := by linarith
  have b3 : lorentzInner e3 e3 = -lorentzInner e0 e0 := by linarith
  have c12 : lorentzInner e1 e2 = 0 := by rw [a1, a2, a3, b1, b2] at q12; linarith
  have c13 : lorentzInner e1 e3 = 0 := by rw [a1, a2, a3, b1, b3] at q13; linarith
  have c23 : lorentzInner e2 e3 = 0 := by rw [a1, a2, a3, b2, b3] at q23; linarith
  rw [a1, a2, a3, b1, b2, b3, c12, c13, c23]
  ring

def IsOrthochronousLorentz (L : MinkowskiSpace →ₗ[ℝ] MinkowskiSpace) : Prop :=
  (∀ v w, lorentzInner (L v) (L w) = lorentzInner v w) ∧ 0 < L (Pi.single 0 1) 0

theorem IsOrthochronousLorentz.time_nonneg {L : MinkowskiSpace →ₗ[ℝ] MinkowskiSpace}
    (hL : IsOrthochronousLorentz L) {v : MinkowskiSpace} (h0 : 0 ≤ v 0)
    (hv : lorentzInner v v ≤ 0) : 0 ≤ L v 0 := by
  by_contra hneg
  have hneg' : 0 ≤ (-L v) 0 := by simpa using (not_le.1 hneg).le
  have he : lorentzInner (Pi.single 0 1 : MinkowskiSpace) (Pi.single 0 1) = -1 := by
    simp [lorentzInner_apply]
  have h1 : lorentzInner (L (Pi.single 0 1)) (-L v) ≤ 0 :=
    lorentzInner_nonpos_of_futureCausal ⟨hL.2.le, by rw [hL.1, he]; norm_num⟩
      ⟨hneg', by
        rw [← neg_one_smul ℝ, lorentzInner_smul_left, lorentzInner_smul_right, hL.1]
        linarith⟩
  have h2 : lorentzInner (Pi.single 0 1 : MinkowskiSpace) v = -v 0 := by
    simp [lorentzInner_apply]
  rw [← neg_one_smul ℝ, lorentzInner_smul_right, hL.1, h2] at h1
  have h3 : v 0 = 0 := by linarith
  have h4 : v = 0 := by
    refine minkowskiPrecedes_antisymm (x := v) (y := 0) ⟨by simp [h3], ?_⟩
      ⟨by simp [h3], by simpa using hv⟩
    rw [zero_sub, ← neg_one_smul ℝ, lorentzInner_smul_left, lorentzInner_smul_right]
    linarith
  rw [h4, map_zero] at hneg
  exact hneg le_rfl

theorem isCausalIso_of_lorentz {f : MinkowskiSpace ≃ MinkowskiSpace} {c : ℝ} (hc : 0 < c)
    {L : MinkowskiSpace →ₗ[ℝ] MinkowskiSpace} (hL : IsOrthochronousLorentz L)
    {a : MinkowskiSpace} (hf : ∀ x, f x = c • L x + a) : IsCausalIso f := by
  intro x y
  have hsub : f y - f x = c • L (y - x) := by
    rw [hf, hf, add_sub_add_right_eq_sub, ← smul_sub, map_sub]
  have h0 : f x 0 ≤ f y 0 ↔ 0 ≤ L (y - x) 0 := by
    rw [← sub_nonneg, ← Pi.sub_apply, hsub, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg_iff_of_pos_left hc
  have h1 : lorentzInner (f y - f x) (f y - f x) ≤ 0 ↔ lorentzInner (y - x) (y - x) ≤ 0 := by
    rw [hsub, lorentzInner_smul_left, lorentzInner_smul_right, hL.1, ← mul_assoc]
    refine ⟨fun h => ?_, mul_nonpos_of_nonneg_of_nonpos (mul_pos hc hc).le⟩
    by_contra h'
    exact absurd h (not_le.2 (mul_pos (mul_pos hc hc) (not_le.1 h')))
  unfold MinkowskiPrecedes
  rw [h0, h1]
  refine and_congr_left fun hv => ⟨fun h => ?_, fun h => hL.time_nonneg (sub_nonneg.2 h) hv⟩
  by_contra hlt
  have h2 : 0 ≤ (x - y) 0 := sub_nonneg.2 (not_le.1 hlt).le
  have h3 : lorentzInner (x - y) (x - y) ≤ 0 := by
    rw [← neg_sub, ← neg_one_smul ℝ, lorentzInner_smul_left, lorentzInner_smul_right]
    linarith
  have h4 := hL.time_nonneg h2 h3
  have h5 : L (y - x) 0 = 0 := by
    refine le_antisymm ?_ h
    rw [← neg_sub x y, map_neg, Pi.neg_apply]
    linarith
  have h6 : f x = f y := by
    refine minkowskiPrecedes_antisymm ⟨h0.2 h, h1.2 hv⟩ ⟨?_, ?_⟩
    · have := congrFun hsub 0
      rw [Pi.smul_apply, h5, smul_zero, Pi.sub_apply] at this
      linarith
    · rw [← neg_sub, ← neg_one_smul ℝ, lorentzInner_smul_left, lorentzInner_smul_right]
      linarith [h1.2 hv]
  exact hlt (f.injective h6 ▸ le_rfl)

theorem isCausalIso_iff (f : MinkowskiSpace ≃ MinkowskiSpace) :
    IsCausalIso f ↔ ∃ c : ℝ, 0 < c ∧ ∃ L : MinkowskiSpace →ₗ[ℝ] MinkowskiSpace,
      IsOrthochronousLorentz L ∧ ∃ a, ∀ x, f x = c • L x + a := by
  refine ⟨fun hf => ?_, fun ⟨c, hc, L, hL, a, h⟩ => isCausalIso_of_lorentz hc hL h⟩
  obtain ⟨F, hF⟩ := hf.exists_linear
  have hsub : ∀ x, f x - f 0 = F x := fun x => by rw [hF x, add_sub_cancel_right]
  have hconf := conformal_of_null (F := F) fun n hn => by
    have := (hf.step hn 0).2
    rwa [zero_add, hsub] at this
  have ht : MinkowskiChronological (f 0) (f (Pi.single 0 1)) :=
    hf.chronological_iff.2 ⟨by simp, by simp [lorentzInner_apply]⟩
  obtain ⟨h0, h1⟩ := ht
  rw [hsub] at h1
  obtain ⟨k, hk⟩ : ∃ k, k = -lorentzInner (F (Pi.single 0 1)) (F (Pi.single 0 1)) := ⟨_, rfl⟩
  have hk0 : 0 < k := by linarith
  have hs : 0 < √k := Real.sqrt_pos.2 hk0
  refine ⟨√k, hs, (√k)⁻¹ • F, ⟨fun v w => ?_, ?_⟩, f 0, fun x => ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, lorentzInner_smul_left,
      lorentzInner_smul_right, hconf, ← hk]
    have : √k * √k = k := Real.mul_self_sqrt hk0.le
    field_simp
    rw [sq, this]
  · rw [LinearMap.smul_apply, ← hsub]
    exact mul_pos (inv_pos.2 hs) (sub_pos.2 h0)
  · rw [LinearMap.smul_apply, smul_inv_smul₀ hs.ne', hF]

theorem chronological_of_precedes_of_chronological {x y z : MinkowskiSpace}
    (hxy : MinkowskiPrecedes x y) (hyz : MinkowskiChronological y z) :
    MinkowskiChronological x z := by
  have hyz' := (minkowskiChronological_iff.1 hyz).1
  have h0 : x 0 < z 0 := hxy.1.trans_lt hyz.1
  have hne : x ≠ z := fun h => h0.ne (congrFun h 0)
  refine minkowskiChronological_iff.2 ⟨minkowskiPrecedes_trans hxy hyz', hne, fun hnull => ?_⟩
  have hn := (isNullPair_iff.1 hnull).2.2
  obtain ⟨t, rfl⟩ := exists_rayPoint_of_between hxy hyz' hne hn
  have h1 := hyz.2
  nth_rewrite 1 3 [← rayPoint_one x z] at h1
  rw [lorentzInner_rayPoint, hn, mul_zero] at h1
  exact lt_irrefl _ h1

theorem precedes_iff_chronological {x y : MinkowskiSpace} : MinkowskiPrecedes x y ↔
    ∀ z, MinkowskiChronological y z → MinkowskiChronological x z := by
  refine ⟨fun h z => chronological_of_precedes_of_chronological h, fun h => ?_⟩
  have key : ∀ s : ℝ, 0 < s → 0 < y 0 - x 0 + s ∧
      lorentzInner (y - x) (y - x) < s * (2 * (y 0 - x 0) + s) := by
    intro s hs
    have h1 := h (y + s • Pi.single 0 1)
      ⟨by simpa using hs, by simp [lorentzInner_apply]; positivity⟩
    refine ⟨by have := h1.1; simp at this; linarith, ?_⟩
    have h2 := h1.2
    rw [lorentzInner_apply] at h2 ⊢
    simp at h2 ⊢
    linarith
  have h0 : x 0 ≤ y 0 := le_of_forall_pos_le_add fun s hs => by linarith [(key s hs).1]
  refine ⟨h0, le_of_not_gt fun hQ => ?_⟩
  have hd : 0 < 2 * (y 0 - x 0) + 1 := by linarith
  obtain ⟨s, hs, hs1, hs2⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧
      s * (2 * (y 0 - x 0) + 1) ≤ lorentzInner (y - x) (y - x) :=
    ⟨min 1 (lorentzInner (y - x) (y - x) / (2 * (y 0 - x 0) + 1)),
      lt_min one_pos (div_pos hQ hd), min_le_left _ _,
      (le_div_iff₀ hd).1 (min_le_right _ _)⟩
  have := (key s hs).2
  nlinarith

theorem isCausalIso_iff_chronological (f : MinkowskiSpace ≃ MinkowskiSpace) :
    IsCausalIso f ↔
      ∀ x y, MinkowskiChronological (f x) (f y) ↔ MinkowskiChronological x y := by
  refine ⟨fun hf x y => hf.chronological_iff, fun h x y => ?_⟩
  rw [precedes_iff_chronological, precedes_iff_chronological]
  refine ⟨fun h1 z hz => (h x z).1 (h1 _ ((h y z).2 hz)), fun h1 z hz => ?_⟩
  obtain ⟨z, rfl⟩ := f.surjective z
  exact (h x z).2 (h1 _ ((h y z).1 hz))

def PlanePrecedes (x y : ℝ × ℝ) : Prop := x.1 ≤ y.1 ∧ (y.2 - x.2) ^ 2 ≤ (y.1 - x.1) ^ 2

theorem planePrecedes_iff (x y : ℝ × ℝ) :
    PlanePrecedes x y ↔ x.1 + x.2 ≤ y.1 + y.2 ∧ x.1 - x.2 ≤ y.1 - y.2 := by
  constructor
  · rintro ⟨h0, h1⟩
    have := abs_le.1 (abs_le_of_sq_le_sq h1 (sub_nonneg.2 h0))
    constructor <;> linarith
  · rintro ⟨h0, h1⟩
    exact ⟨by linarith, by nlinarith⟩

theorem planePrecedes_iff_minkowski (x y : ℝ × ℝ) :
    PlanePrecedes x y ↔ MinkowskiPrecedes ![x.1, x.2, 0, 0] ![y.1, y.2, 0, 0] := by
  unfold PlanePrecedes MinkowskiPrecedes
  rw [lorentzInner_apply]
  simp
  intro _
  constructor <;> intro h <;> nlinarith

def PlaneChronological (x y : ℝ × ℝ) : Prop := x.1 < y.1 ∧ (y.2 - x.2) ^ 2 < (y.1 - x.1) ^ 2

theorem planeChronological_iff (x y : ℝ × ℝ) :
    PlaneChronological x y ↔ x.1 + x.2 < y.1 + y.2 ∧ x.1 - x.2 < y.1 - y.2 := by
  constructor
  · rintro ⟨h0, h1⟩
    have := abs_lt.1 (abs_lt_of_sq_lt_sq h1 (sub_nonneg.2 h0.le))
    constructor <;> linarith
  · rintro ⟨h0, h1⟩
    exact ⟨by linarith, by nlinarith⟩

noncomputable def lightConeEquiv (e : ℝ ≃o ℝ) : ℝ × ℝ ≃ ℝ × ℝ where
  toFun x := ((e (x.1 + x.2) + (x.1 - x.2)) / 2, (e (x.1 + x.2) - (x.1 - x.2)) / 2)
  invFun x := ((e.symm (x.1 + x.2) + (x.1 - x.2)) / 2, (e.symm (x.1 + x.2) - (x.1 - x.2)) / 2)
  left_inv x := by
    have h1 : (e (x.1 + x.2) + (x.1 - x.2)) / 2 + (e (x.1 + x.2) - (x.1 - x.2)) / 2 =
        e (x.1 + x.2) := by ring
    ext <;> simp only [h1, OrderIso.symm_apply_apply] <;> ring
  right_inv x := by
    have h1 : (e.symm (x.1 + x.2) + (x.1 - x.2)) / 2 +
        (e.symm (x.1 + x.2) - (x.1 - x.2)) / 2 = e.symm (x.1 + x.2) := by ring
    ext <;> simp only [h1, OrderIso.apply_symm_apply] <;> ring

theorem lightConeEquiv_precedes (e : ℝ ≃o ℝ) (x y : ℝ × ℝ) :
    PlanePrecedes (lightConeEquiv e x) (lightConeEquiv e y) ↔ PlanePrecedes x y := by
  rw [planePrecedes_iff, planePrecedes_iff, ← e.le_iff_le (x := x.1 + x.2)]
  simp only [lightConeEquiv, Equiv.coe_fn_mk]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem lightConeEquiv_chronological (e : ℝ ≃o ℝ) (x y : ℝ × ℝ) :
    PlaneChronological (lightConeEquiv e x) (lightConeEquiv e y) ↔ PlaneChronological x y := by
  rw [planeChronological_iff, planeChronological_iff, ← e.lt_iff_lt (x := x.1 + x.2)]
  simp only [lightConeEquiv, Equiv.coe_fn_mk]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem exists_plane_causalIso_not_affine : ∃ f : ℝ × ℝ ≃ ℝ × ℝ,
    (∀ x y, PlanePrecedes (f x) (f y) ↔ PlanePrecedes x y) ∧
      (∀ x y, PlaneChronological (f x) (f y) ↔ PlaneChronological x y) ∧
      ¬ ∃ (F : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (a : ℝ × ℝ), ∀ x, f x = F x + a := by
  refine ⟨lightConeEquiv Real.sinhOrderIso, lightConeEquiv_precedes _,
    lightConeEquiv_chronological _, ?_⟩
  rintro ⟨F, a, h⟩
  have h0 := congrArg Prod.fst (h 0)
  have h1 := congrArg Prod.fst (h (1, 0))
  have h2 := congrArg Prod.fst (h ((2 : ℝ) • (1, 0)))
  rw [F.map_smul] at h2
  simp [lightConeEquiv] at h0 h1 h2
  have h3 := Real.sinh_two_mul 1
  rw [mul_one] at h3
  have h4 : 0 < Real.sinh 1 := Real.sinh_pos_iff.2 one_pos
  have h5 : 1 < Real.cosh 1 := Real.one_lt_cosh.2 one_ne_zero
  nlinarith

end LCQFT

end PhysProof

assert_pure_kernel PhysProof.LCQFT.isCausalIso_iff
assert_pure_kernel PhysProof.LCQFT.exists_plane_causalIso_not_affine
assert_pure_kernel PhysProof.LCQFT.isCausalIso_iff_chronological
