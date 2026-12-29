import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Util.AssertNoSorry

/-! Alexandrov-Zeeman Theorem — Order bijections of Minkowski space in d ≥ 3 are affine Lorentz. -/

noncomputable section

namespace PhysProof.Pregeometry.AlexandrovZeeman

open Set Filter Topology
open scoped ContDiff

section Geometry

variable {d : ℕ} [NeZero d]

def minkowskiInner (u v : Fin d → ℝ) : ℝ :=
  -(u 0 * v 0) + ∑ i ∈ Finset.univ.erase (0 : Fin d), u i * v i

def minkowskiQuad (v : Fin d → ℝ) : ℝ :=
  minkowskiInner v v

def CausalPrecedes (x y : Fin d → ℝ) : Prop :=
  x 0 ≤ y 0 ∧ minkowskiQuad (y - x) ≤ 0

def Chronological (x y : Fin d → ℝ) : Prop :=
  x 0 < y 0 ∧ minkowskiQuad (y - x) < 0

def IsFutureNull (n : Fin d → ℝ) : Prop :=
  0 < n 0 ∧ minkowskiQuad n = 0

def IsNullPair (x y : Fin d → ℝ) : Prop :=
  CausalPrecedes x y ∧ x ≠ y ∧
    ∀ z w, CausalPrecedes x z → CausalPrecedes z y →
      CausalPrecedes x w → CausalPrecedes w y →
      CausalPrecedes z w ∨ CausalPrecedes w z

def IsOrthochronousLorentz (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) : Prop :=
  (∀ v w, minkowskiInner (L v) (L w) = minkowskiInner v w) ∧ 0 < L (Pi.single 0 1) 0

theorem minkowskiInner_symm (u v : Fin d → ℝ) :
    minkowskiInner u v = minkowskiInner v u := by
  unfold minkowskiInner
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem minkowskiInner_add_left (u v w : Fin d → ℝ) :
    minkowskiInner (u + v) w = minkowskiInner u w + minkowskiInner v w := by
  unfold minkowskiInner
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem minkowskiInner_sub_left (u v w : Fin d → ℝ) :
    minkowskiInner (u - v) w = minkowskiInner u w - minkowskiInner v w := by
  unfold minkowskiInner
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

theorem minkowskiInner_smul_left (c : ℝ) (u v : Fin d → ℝ) :
    minkowskiInner (c • u) v = c * minkowskiInner u v := by
  unfold minkowskiInner
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

theorem minkowskiInner_add_right (u v w : Fin d → ℝ) :
    minkowskiInner u (v + w) = minkowskiInner u v + minkowskiInner u w := by
  rw [minkowskiInner_symm, minkowskiInner_add_left, minkowskiInner_symm v, minkowskiInner_symm w]

theorem minkowskiInner_sub_right (u v w : Fin d → ℝ) :
    minkowskiInner u (v - w) = minkowskiInner u v - minkowskiInner u w := by
  rw [minkowskiInner_symm, minkowskiInner_sub_left, minkowskiInner_symm v, minkowskiInner_symm w]

theorem minkowskiInner_smul_right (c : ℝ) (u v : Fin d → ℝ) :
    minkowskiInner u (c • v) = c * minkowskiInner u v := by
  rw [minkowskiInner_symm, minkowskiInner_smul_left, minkowskiInner_symm]

theorem minkowskiInner_zero_left (v : Fin d → ℝ) : minkowskiInner 0 v = 0 := by
  simp [minkowskiInner]

theorem minkowskiInner_zero_right (u : Fin d → ℝ) : minkowskiInner u 0 = 0 := by
  simp [minkowskiInner]

theorem minkowskiInner_neg_left (u v : Fin d → ℝ) :
    minkowskiInner (-u) v = -minkowskiInner u v := by
  have h := minkowskiInner_smul_left (-1) u v
  simpa using h

theorem minkowskiInner_neg_right (u v : Fin d → ℝ) :
    minkowskiInner u (-v) = -minkowskiInner u v := by
  have h := minkowskiInner_smul_right (-1) u v
  simpa using h

theorem minkowskiQuad_neg (v : Fin d → ℝ) : minkowskiQuad (-v) = minkowskiQuad v := by
  unfold minkowskiQuad
  rw [minkowskiInner_neg_left, minkowskiInner_neg_right, neg_neg]

theorem minkowskiQuad_smul (c : ℝ) (v : Fin d → ℝ) :
    minkowskiQuad (c • v) = c ^ 2 * minkowskiQuad v := by
  unfold minkowskiQuad
  rw [minkowskiInner_smul_left, minkowskiInner_smul_right]
  ring

theorem minkowskiQuad_add (u v : Fin d → ℝ) :
    minkowskiQuad (u + v) = minkowskiQuad u + 2 * minkowskiInner u v + minkowskiQuad v := by
  unfold minkowskiQuad
  rw [minkowskiInner_add_left, minkowskiInner_add_right, minkowskiInner_add_right,
    minkowskiInner_symm v u]
  ring

theorem minkowskiQuad_sub (u v : Fin d → ℝ) :
    minkowskiQuad (u - v) = minkowskiQuad u - 2 * minkowskiInner u v + minkowskiQuad v := by
  unfold minkowskiQuad
  rw [minkowskiInner_sub_left, minkowskiInner_sub_right, minkowskiInner_sub_right,
    minkowskiInner_symm v u]
  ring

theorem minkowskiQuad_eq (v : Fin d → ℝ) :
    minkowskiQuad v = -(v 0) ^ 2 + ∑ i ∈ Finset.univ.erase (0 : Fin d), (v i) ^ 2 := by
  unfold minkowskiQuad minkowskiInner
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => (sq (v i)).symm

theorem spatialSq_nonneg (v : Fin d → ℝ) :
    0 ≤ ∑ i ∈ Finset.univ.erase (0 : Fin d), (v i) ^ 2 :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem minkowskiInner_single_zero (v : Fin d → ℝ) :
    minkowskiInner (Pi.single 0 1) v = -v 0 := by
  unfold minkowskiInner
  have h0 : ∑ i ∈ Finset.univ.erase (0 : Fin d),
      (Pi.single (0 : Fin d) (1 : ℝ) : Fin d → ℝ) i * v i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp [Pi.single_eq_of_ne (Finset.mem_erase.1 hi).1]
  rw [h0]
  simp

theorem minkowskiInner_single_spatial {i : Fin d} (hi : i ≠ 0) (v : Fin d → ℝ) :
    minkowskiInner (Pi.single i 1) v = v i := by
  unfold minkowskiInner
  have h0 : (Pi.single i (1 : ℝ) : Fin d → ℝ) 0 = 0 := by simp [Pi.single_eq_of_ne hi.symm]
  have hs : ∑ j ∈ Finset.univ.erase (0 : Fin d),
      (Pi.single i (1 : ℝ) : Fin d → ℝ) j * v j = v i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro h
      exact (h (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)).elim
  rw [h0, zero_mul, neg_zero, zero_add, hs]

theorem minkowskiInner_nonpos_of_futureCausal {u v : Fin d → ℝ}
    (hu0 : 0 ≤ u 0) (hu : minkowskiQuad u ≤ 0) (hv0 : 0 ≤ v 0) (hv : minkowskiQuad v ≤ 0) :
    minkowskiInner u v ≤ 0 := by
  rw [minkowskiQuad_eq] at hu hv
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase (0 : Fin d)) u v
  have hsu : ∑ i ∈ Finset.univ.erase (0 : Fin d), (u i) ^ 2 ≤ (u 0) ^ 2 := by linarith
  have hsv : ∑ i ∈ Finset.univ.erase (0 : Fin d), (v i) ^ 2 ≤ (v 0) ^ 2 := by linarith
  have hprod : (∑ i ∈ Finset.univ.erase (0 : Fin d), u i * v i) ^ 2 ≤ (u 0 * v 0) ^ 2 := by
    calc (∑ i ∈ Finset.univ.erase (0 : Fin d), u i * v i) ^ 2
        ≤ (∑ i ∈ Finset.univ.erase (0 : Fin d), (u i) ^ 2) *
            (∑ i ∈ Finset.univ.erase (0 : Fin d), (v i) ^ 2) := hcs
      _ ≤ (u 0) ^ 2 * (v 0) ^ 2 :=
          mul_le_mul hsu hsv (spatialSq_nonneg v) (sq_nonneg (u 0))
      _ = (u 0 * v 0) ^ 2 := by ring
  have hle : ∑ i ∈ Finset.univ.erase (0 : Fin d), u i * v i ≤ u 0 * v 0 :=
    (abs_le.1 (abs_le_of_sq_le_sq hprod (mul_nonneg hu0 hv0))).2
  unfold minkowskiInner
  linarith

theorem sum_sq_of_orthogonal {n w : Fin d → ℝ} (hn : IsFutureNull n)
    (h : minkowskiInner w n = 0) {t : ℝ} (hw : w 0 = t * n 0) :
    minkowskiQuad w = ∑ i ∈ Finset.univ.erase (0 : Fin d), (w i - t * n i) ^ 2 := by
  have hwn : ∑ i ∈ Finset.univ.erase (0 : Fin d), w i * n i = w 0 * n 0 := by
    unfold minkowskiInner at h
    linarith
  have hnn : ∑ i ∈ Finset.univ.erase (0 : Fin d), (n i) ^ 2 = (n 0) ^ 2 := by
    have hq := hn.2
    rw [minkowskiQuad_eq] at hq
    linarith
  have hexp : ∑ i ∈ Finset.univ.erase (0 : Fin d), (w i - t * n i) ^ 2 =
      (∑ i ∈ Finset.univ.erase (0 : Fin d), (w i) ^ 2) -
        2 * t * (∑ i ∈ Finset.univ.erase (0 : Fin d), w i * n i) +
        t ^ 2 * (∑ i ∈ Finset.univ.erase (0 : Fin d), (n i) ^ 2) := by
    have h1 : ∀ i : Fin d, (w i - t * n i) ^ 2 =
        (w i) ^ 2 - (2 * t) * (w i * n i) + t ^ 2 * (n i) ^ 2 := fun i => by ring
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexp, hwn, hnn, minkowskiQuad_eq, hw]
  ring

theorem minkowskiQuad_nonneg_of_orthogonal {n w : Fin d → ℝ} (hn : IsFutureNull n)
    (h : minkowskiInner w n = 0) : 0 ≤ minkowskiQuad w := by
  rw [sum_sq_of_orthogonal hn h (div_mul_cancel₀ _ hn.1.ne').symm]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem eq_smul_of_orthogonal {n w : Fin d → ℝ} (hn : IsFutureNull n)
    (h : minkowskiInner w n = 0) (hw : minkowskiQuad w = 0) : w = (w 0 / n 0) • n := by
  rw [sum_sq_of_orthogonal hn h (div_mul_cancel₀ _ hn.1.ne').symm] at hw
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 hw
  funext i
  by_cases hi : i = 0
  · subst hi
    simp [div_mul_cancel₀ _ hn.1.ne']
  · have hsq := hzero i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
    have hsub : w i - w 0 / n 0 * n i = 0 := pow_eq_zero_iff two_ne_zero |>.1 hsq
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith

theorem IsFutureNull.smul {n : Fin d → ℝ} (hn : IsFutureNull n) {t : ℝ} (ht : 0 < t) :
    IsFutureNull (t • n) :=
  ⟨mul_pos ht hn.1, by rw [minkowskiQuad_smul, hn.2, mul_zero]⟩

theorem causalPrecedes_refl (x : Fin d → ℝ) : CausalPrecedes x x := by
  refine ⟨le_rfl, ?_⟩
  rw [sub_self]
  simp [minkowskiQuad, minkowskiInner]

theorem causalPrecedes_trans {x y z : Fin d → ℝ} (hxy : CausalPrecedes x y)
    (hyz : CausalPrecedes y z) : CausalPrecedes x z := by
  refine ⟨hxy.1.trans hyz.1, ?_⟩
  have heq : z - x = (y - x) + (z - y) := by abel
  rw [heq, minkowskiQuad_add]
  have hdot := minkowskiInner_nonpos_of_futureCausal (sub_nonneg.2 hxy.1) hxy.2
    (sub_nonneg.2 hyz.1) hyz.2
  linarith [hxy.2, hyz.2]

theorem abs_sub_le_of_causalPrecedes {x y : Fin d → ℝ} (h : CausalPrecedes x y) (i : Fin d) :
    |y i - x i| ≤ y 0 - x 0 := by
  by_cases hi : i = 0
  · subst hi
    rw [abs_of_nonneg (sub_nonneg.2 h.1)]
  · have hq := h.2
    rw [minkowskiQuad_eq] at hq
    have hterm : (y i - x i) ^ 2 ≤ ∑ j ∈ Finset.univ.erase (0 : Fin d), (y j - x j) ^ 2 :=
      Finset.single_le_sum (f := fun j => (y j - x j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
    have hsq : (y i - x i) ^ 2 ≤ (y 0 - x 0) ^ 2 := by
      simp only [Pi.sub_apply] at hq
      linarith
    exact abs_le_of_sq_le_sq hsq (sub_nonneg.2 h.1)

theorem causalPrecedes_antisymm {x y : Fin d → ℝ} (hxy : CausalPrecedes x y)
    (hyx : CausalPrecedes y x) : x = y := by
  have h0 : x 0 = y 0 := le_antisymm hxy.1 hyx.1
  funext i
  have hi := abs_sub_le_of_causalPrecedes hxy i
  rw [h0, sub_self] at hi
  exact (sub_eq_zero.1 (abs_nonpos_iff.1 hi)).symm

theorem lt_of_causalPrecedes_of_ne {x y : Fin d → ℝ} (h : CausalPrecedes x y) (hne : x ≠ y) :
    x 0 < y 0 := by
  refine lt_of_le_of_ne h.1 fun h0 => hne (funext fun i => ?_)
  have hi := abs_sub_le_of_causalPrecedes h i
  rw [h0, sub_self] at hi
  exact (sub_eq_zero.1 (abs_nonpos_iff.1 hi)).symm

theorem exists_rayPoint_of_between {x y z : Fin d → ℝ} (hxz : CausalPrecedes x z)
    (hzy : CausalPrecedes z y) (hne : x ≠ y) (h0 : minkowskiQuad (y - x) = 0) :
    ∃ t : ℝ, z = x + t • (y - x) := by
  have hxy := causalPrecedes_trans hxz hzy
  have hd : 0 < y 0 - x 0 := sub_pos.2 (lt_of_causalPrecedes_of_ne hxy hne)
  by_cases hzx : z = x
  · exact ⟨0, by simp [hzx]⟩
  have ha0 : 0 < (z - x) 0 := sub_pos.2 (lt_of_causalPrecedes_of_ne hxz (Ne.symm hzx))
  have heq : y - x = (z - x) + (y - z) := by abel
  rw [heq, minkowskiQuad_add] at h0
  have hdot := minkowskiInner_nonpos_of_futureCausal (sub_nonneg.2 hxz.1) hxz.2
    (sub_nonneg.2 hzy.1) hzy.2
  have hqa : minkowskiQuad (z - x) = 0 := by linarith [hxz.2, hzy.2, hdot]
  have hqb : minkowskiQuad (y - z) = 0 := by linarith [hxz.2, hzy.2, hdot]
  have hinner : minkowskiInner (y - z) (z - x) = 0 := by
    rw [minkowskiInner_symm]
    linarith [hxz.2, hzy.2, hdot]
  have hnull_a : IsFutureNull (z - x) := ⟨ha0, hqa⟩
  have hb := eq_smul_of_orthogonal hnull_a hinner hqb
  refine ⟨(z 0 - x 0) / (y 0 - x 0), ?_⟩
  have hsum : y - x = ((y 0 - x 0) / (z 0 - x 0)) • (z - x) := by
    rw [heq, hb]
    have hc : 1 + (y - z) 0 / (z - x) 0 = (y 0 - x 0) / (z 0 - x 0) := by
      simp only [Pi.sub_apply]
      have ha0' : z 0 - x 0 ≠ 0 := ha0.ne'
      field_simp
      ring
    rw [← hc, add_smul, one_smul]
  rw [hsum, smul_smul]
  have h1 : (z 0 - x 0) / (y 0 - x 0) * ((y 0 - x 0) / (z 0 - x 0)) = 1 := by
    have ha0' : z 0 - x 0 ≠ 0 := ha0.ne'
    have hd' : y 0 - x 0 ≠ 0 := hd.ne'
    field_simp
  rw [h1, one_smul]
  abel

theorem isNullPair_of_isFutureNull {x y : Fin d → ℝ} (h : IsFutureNull (y - x)) :
    IsNullPair x y := by
  have hxy : CausalPrecedes x y := ⟨sub_nonneg.1 h.1.le, h.2.le⟩
  have hne : x ≠ y := fun he => by
    have := h.1
    rw [he, sub_self, Pi.zero_apply] at this
    exact lt_irrefl _ this
  refine ⟨hxy, hne, fun z w hxz hzy hxw hwy => ?_⟩
  obtain ⟨s, rfl⟩ := exists_rayPoint_of_between hxz hzy hne h.2
  obtain ⟨t, rfl⟩ := exists_rayPoint_of_between hxw hwy hne h.2
  have step : ∀ a b : ℝ, a ≤ b → CausalPrecedes (x + a • (y - x)) (x + b • (y - x)) := by
    intro a b hab
    have hdiff : (x + b • (y - x)) - (x + a • (y - x)) = (b - a) • (y - x) := by
      rw [add_sub_add_left_eq_sub, ← sub_smul]
    refine ⟨?_, ?_⟩
    · have : 0 ≤ (b - a) * (y - x) 0 := mul_nonneg (sub_nonneg.2 hab) h.1.le
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at this ⊢
      linarith
    · rw [hdiff, minkowskiQuad_smul, h.2, mul_zero]
  exact (le_total s t).imp (step s t) (step t s)

theorem isFutureNull_of_isNullPair (hd : 2 ≤ d) {x y : Fin d → ℝ} (h : IsNullPair x y) :
    IsFutureNull (y - x) := by
  obtain ⟨hxy, hne, hchain⟩ := h
  have hd0 : 0 < y 0 - x 0 := sub_pos.2 (lt_of_causalPrecedes_of_ne hxy hne)
  refine ⟨hd0, ?_⟩
  by_contra hqne
  have hneg : minkowskiQuad (y - x) < 0 := lt_of_le_of_ne hxy.2 hqne
  let i1 : Fin d := ⟨1, by omega⟩
  have hi1 : i1 ≠ 0 := by
    intro he
    have := congrArg Fin.val he
    simp [i1] at this
  have h1 := abs_le.1 (abs_sub_le_of_causalPrecedes hxy i1)
  set Q := -minkowskiQuad (y - x) with hQ
  have hQpos : 0 < Q := neg_pos.2 hneg
  have hQle : Q ≤ (y 0 - x 0) ^ 2 := by
    rw [hQ, minkowskiQuad_eq]
    have hss := spatialSq_nonneg (y - x)
    simp only [Pi.sub_apply] at hss ⊢
    linarith
  set ε := Q / (8 * (y 0 - x 0)) with hεdef
  have hεpos : 0 < ε := div_pos hQpos (by positivity)
  have hεle : ε ≤ y 0 - x 0 := by
    rw [hεdef, div_le_iff₀ (by positivity)]
    nlinarith
  have hεbound : ε * (y 0 - x 0) + ε ^ 2 ≤ Q / 4 := by
    have hk : ε * (y 0 - x 0) = Q / 8 := by
      rw [hεdef]
      have : y 0 - x 0 ≠ 0 := hd0.ne'
      field_simp
    have hsq : ε ^ 2 ≤ ε * (y 0 - x 0) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left hεle hεpos.le
    linarith
  let e1 : Fin d → ℝ := Pi.single i1 1
  have he1_0 : e1 0 = 0 := by simp [e1, hi1.symm]
  have he1_q : minkowskiQuad e1 = 1 := by
    unfold minkowskiQuad
    rw [minkowskiInner_single_spatial hi1]
    simp [e1]
  let p : ℝ → (Fin d → ℝ) := fun s => x + (1 / 2 : ℝ) • (y - x) + s • e1
  have hp_sub_x : ∀ s, p s - x = (1 / 2 : ℝ) • (y - x) + s • e1 := fun s => by
    simp only [p]
    abel
  have hy_sub_p : ∀ s, y - p s = (1 / 2 : ℝ) • (y - x) - s • e1 := fun s => by
    simp only [p]
    ext j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have key : ∀ s, |s| = ε → CausalPrecedes x (p s) ∧ CausalPrecedes (p s) y := by
    intro s hs
    have hs2 : s ^ 2 = ε ^ 2 := by rw [← hs, sq_abs]
    have hsd : |s * (y i1 - x i1)| ≤ ε * (y 0 - x 0) := by
      rw [abs_mul, hs]
      exact mul_le_mul_of_nonneg_left (abs_le.2 h1) hεpos.le
    have hsd' := abs_le.1 hsd
    have hdot : minkowskiInner (y - x) e1 = y i1 - x i1 := by
      rw [minkowskiInner_symm, minkowskiInner_single_spatial hi1]
      rfl
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, he1_0, mul_zero,
        add_zero]
      linarith
    · rw [hp_sub_x, minkowskiQuad_add, minkowskiQuad_smul, minkowskiQuad_smul,
        minkowskiInner_smul_left, minkowskiInner_smul_right, hdot, he1_q, hs2]
      linarith
    · simp only [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, he1_0, mul_zero,
        add_zero]
      linarith
    · rw [hy_sub_p, minkowskiQuad_sub, minkowskiQuad_smul, minkowskiQuad_smul,
        minkowskiInner_smul_left, minkowskiInner_smul_right, hdot, he1_q, hs2]
      linarith
  obtain ⟨a1, a2⟩ := key ε (abs_of_pos hεpos)
  obtain ⟨b1, b2⟩ := key (-ε) (by rw [abs_neg, abs_of_pos hεpos])
  rcases hchain _ _ a1 a2 b1 b2 with hc | hc
  · have hle := abs_sub_le_of_causalPrecedes hc i1
    simp only [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul, he1_0, e1, Pi.single_eq_same] at hle
    have h0 : |(-ε) - ε| ≤ 0 := by
      have hL : x i1 + 1 / 2 * (y - x) i1 + -ε * 1 - (x i1 + 1 / 2 * (y - x) i1 + ε * 1) =
          (-ε) - ε := by ring
      have hR : x 0 + 1 / 2 * (y - x) 0 + -ε * 0 - (x 0 + 1 / 2 * (y - x) 0 + ε * 0) = 0 := by ring
      rw [hL, hR] at hle
      exact hle
    have := abs_nonpos_iff.1 h0
    linarith
  · have hle := abs_sub_le_of_causalPrecedes hc i1
    simp only [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul, he1_0, e1, Pi.single_eq_same] at hle
    have h0 : |ε - (-ε)| ≤ 0 := by
      have hL : x i1 + 1 / 2 * (y - x) i1 + ε * 1 - (x i1 + 1 / 2 * (y - x) i1 + -ε * 1) =
          ε - (-ε) := by ring
      have hR : x 0 + 1 / 2 * (y - x) 0 + ε * 0 - (x 0 + 1 / 2 * (y - x) 0 + -ε * 0) = 0 := by ring
      rw [hL, hR] at hle
      exact hle
    have := abs_nonpos_iff.1 h0
    linarith

theorem isNullPair_iff_isFutureNull (hd : 2 ≤ d) {x y : Fin d → ℝ} :
    IsNullPair x y ↔ IsFutureNull (y - x) :=
  ⟨isFutureNull_of_isNullPair hd, isNullPair_of_isFutureNull⟩

theorem chronological_iff_causal (hd : 2 ≤ d) {x y : Fin d → ℝ} :
    Chronological x y ↔ CausalPrecedes x y ∧ x ≠ y ∧ ¬ IsNullPair x y := by
  rw [isNullPair_iff_isFutureNull hd]
  constructor
  · rintro ⟨h0, hq⟩
    refine ⟨⟨h0.le, hq.le⟩, fun h => ?_, fun hn => ?_⟩
    · rw [h] at h0
      exact lt_irrefl _ h0
    · rw [hn.2] at hq
      exact lt_irrefl _ hq
  · rintro ⟨hxy, hne, hn⟩
    have h0 := lt_of_causalPrecedes_of_ne hxy hne
    refine ⟨h0, lt_of_le_of_ne hxy.2 fun hq => hn ⟨sub_pos.2 h0, hq⟩⟩

theorem chronological_of_causal_of_chronological {x y z : Fin d → ℝ}
    (hxy : CausalPrecedes x y) (hyz : Chronological y z) : Chronological x z := by
  refine ⟨hxy.1.trans_lt hyz.1, ?_⟩
  have heq : z - x = (y - x) + (z - y) := by abel
  rw [heq, minkowskiQuad_add]
  have hdot := minkowskiInner_nonpos_of_futureCausal (sub_nonneg.2 hxy.1) hxy.2
    (sub_nonneg.2 hyz.1.le) hyz.2.le
  linarith [hxy.2, hyz.2]

theorem causal_iff_forall_chronological {x y : Fin d → ℝ} :
    CausalPrecedes x y ↔ ∀ z, Chronological y z → Chronological x z := by
  refine ⟨fun h z => chronological_of_causal_of_chronological h, fun h => ?_⟩
  have key : ∀ s : ℝ, 0 < s → 0 < y 0 - x 0 + s ∧
      minkowskiQuad (y - x) < s * (2 * (y 0 - x 0) + s) := by
    intro s hs
    have h1 := h (y + s • Pi.single 0 1) ⟨by simpa using hs, ?_⟩
    · have hdiff : y + s • Pi.single 0 1 - x = (y - x) + s • Pi.single 0 1 := by abel
      have hq := h1.2
      rw [hdiff, minkowskiQuad_add, minkowskiQuad_smul, minkowskiInner_smul_right,
        minkowskiInner_symm (y - x), minkowskiInner_single_zero] at hq
      have hq0 : minkowskiQuad (Pi.single (0 : Fin d) (1 : ℝ)) = -1 := by
        unfold minkowskiQuad
        rw [minkowskiInner_single_zero]
        simp
      rw [hq0] at hq
      have h10 := h1.1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at h10
      simp only [Pi.sub_apply] at hq
      exact ⟨by linarith, by linarith⟩
    · rw [add_sub_cancel_left, minkowskiQuad_smul]
      have hq0 : minkowskiQuad (Pi.single (0 : Fin d) (1 : ℝ)) = -1 := by
        unfold minkowskiQuad
        rw [minkowskiInner_single_zero]
        simp
      rw [hq0]
      nlinarith
  have h0 : x 0 ≤ y 0 := le_of_forall_pos_le_add fun s hs => by linarith [(key s hs).1]
  refine ⟨h0, le_of_not_gt fun hQ => ?_⟩
  have hdenom : 0 < 2 * (y 0 - x 0) + 1 := by linarith
  set s := min 1 (minkowskiQuad (y - x) / (2 * (y 0 - x 0) + 1))
  have hspos : 0 < s := lt_min one_pos (div_pos hQ hdenom)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hs2 : s * (2 * (y 0 - x 0) + 1) ≤ minkowskiQuad (y - x) :=
    (le_div_iff₀ hdenom).1 (min_le_right _ _)
  have hk := (key s hspos).2
  nlinarith

theorem orthogonal_iff_not_chronological {n : Fin d → ℝ} (hn : IsFutureNull n)
    (x p : Fin d → ℝ) : minkowskiInner (p - x) n = 0 ↔
      ∀ s : ℝ, ¬ Chronological (x + s • n) p ∧ ¬ Chronological p (x + s • n) := by
  have hQ : ∀ s : ℝ, minkowskiQuad (p - (x + s • n)) =
      minkowskiQuad (p - x) - 2 * s * minkowskiInner (p - x) n := fun s => by
    have heq : p - (x + s • n) = (p - x) - s • n := by abel
    rw [heq, minkowskiQuad_sub, minkowskiQuad_smul, minkowskiInner_smul_right, hn.2]
    ring
  constructor
  · intro h s
    have hnn : 0 ≤ minkowskiQuad (p - (x + s • n)) := by
      rw [hQ, h, mul_zero, sub_zero]
      exact minkowskiQuad_nonneg_of_orthogonal hn h
    have hnn' : 0 ≤ minkowskiQuad ((x + s • n) - p) := by
      rwa [← neg_sub (x + s • n) p, minkowskiQuad_neg] at hnn
    exact ⟨fun hc => absurd hc.2 (not_lt.2 hnn), fun hc => absurd hc.2 (not_lt.2 hnn')⟩
  · intro h
    by_contra hc
    set s := (minkowskiQuad (p - x) + 1) / (2 * minkowskiInner (p - x) n)
    have h1 := hQ s
    have hmul : 2 * s * minkowskiInner (p - x) n = minkowskiQuad (p - x) + 1 := by
      dsimp only [s]
      field_simp
    rw [hmul] at h1
    have hneg : minkowskiQuad (p - (x + s • n)) = -1 := by linarith
    have h2 := h s
    rcases lt_trichotomy ((x + s • n) 0) (p 0) with hlt | heq | hgt
    · exact h2.1 ⟨hlt, by linarith⟩
    · rw [minkowskiQuad_eq] at hneg
      have hss := spatialSq_nonneg (p - (x + s • n))
      simp only [Pi.sub_apply, heq, sub_self] at hneg hss
      linarith
    · have hneg' : minkowskiQuad ((x + s • n) - p) = -1 := by
        rw [← neg_sub p (x + s • n), minkowskiQuad_neg]
        exact hneg
      exact h2.2 ⟨hgt, by linarith⟩

theorem isOpen_chronological_future (x : Fin d → ℝ) :
    IsOpen {z : Fin d → ℝ | Chronological x z} := by
  have h1 : IsOpen {z : Fin d → ℝ | x 0 < z 0} := isOpen_lt continuous_const (continuous_apply 0)
  have h2 : IsOpen {z : Fin d → ℝ | minkowskiQuad (z - x) < 0} := by
    have hcont : Continuous fun z : Fin d → ℝ => minkowskiQuad (z - x) := by
      unfold minkowskiQuad minkowskiInner
      fun_prop
    exact isOpen_lt hcont continuous_const
  exact h1.inter h2

theorem isOpen_chronological_past (y : Fin d → ℝ) :
    IsOpen {z : Fin d → ℝ | Chronological z y} := by
  have h1 : IsOpen {z : Fin d → ℝ | z 0 < y 0} := isOpen_lt (continuous_apply 0) continuous_const
  have h2 : IsOpen {z : Fin d → ℝ | minkowskiQuad (y - z) < 0} := by
    have hcont : Continuous fun z : Fin d → ℝ => minkowskiQuad (y - z) := by
      unfold minkowskiQuad minkowskiInner
      fun_prop
    exact isOpen_lt hcont continuous_const
  exact h1.inter h2

end Geometry

section CausalIso

variable {d : ℕ} [NeZero d]

def IsCausalIso (f : (Fin d → ℝ) ≃ (Fin d → ℝ)) : Prop :=
  ∀ x y, CausalPrecedes x y ↔ CausalPrecedes (f x) (f y)

theorem IsCausalIso.symm {f : (Fin d → ℝ) ≃ (Fin d → ℝ)} (hf : IsCausalIso f) :
    IsCausalIso f.symm := fun x y => by
  rw [hf (f.symm x) (f.symm y), f.apply_symm_apply, f.apply_symm_apply]

theorem IsCausalIso.isNullPair {f : (Fin d → ℝ) ≃ (Fin d → ℝ)} (hf : IsCausalIso f)
    {x y : Fin d → ℝ} (h : IsNullPair x y) : IsNullPair (f x) (f y) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨(hf x y).1 h1, fun he => h2 (f.injective he), fun z w a b c d' => ?_⟩
  obtain ⟨z, rfl⟩ := f.surjective z
  obtain ⟨w, rfl⟩ := f.surjective w
  exact (h3 z w ((hf _ _).2 a) ((hf _ _).2 b) ((hf _ _).2 c) ((hf _ _).2 d')).imp
    (hf _ _).1 (hf _ _).1

theorem IsCausalIso.isNullPair_iff {f : (Fin d → ℝ) ≃ (Fin d → ℝ)} (hf : IsCausalIso f)
    {x y : Fin d → ℝ} : IsNullPair (f x) (f y) ↔ IsNullPair x y :=
  ⟨fun h => by simpa using hf.symm.isNullPair h, hf.isNullPair⟩

theorem IsCausalIso.chronological_iff (hd : 2 ≤ d) {f : (Fin d → ℝ) ≃ (Fin d → ℝ)}
    (hf : IsCausalIso f) {x y : Fin d → ℝ} :
    Chronological (f x) (f y) ↔ Chronological x y := by
  rw [chronological_iff_causal hd, chronological_iff_causal hd, hf x y, hf.isNullPair_iff,
    f.injective.ne_iff]

theorem isCausalIso_iff_chronological (hd : 2 ≤ d) (f : (Fin d → ℝ) ≃ (Fin d → ℝ)) :
    IsCausalIso f ↔ ∀ x y, Chronological x y ↔ Chronological (f x) (f y) := by
  refine ⟨fun hf x y => (hf.chronological_iff hd).symm, fun h x y => ?_⟩
  rw [causal_iff_forall_chronological, causal_iff_forall_chronological]
  refine ⟨fun h1 z hz => ?_, fun h1 z hz => (h x z).2 (h1 (f z) ((h y z).1 hz))⟩
  obtain ⟨z, rfl⟩ := f.surjective z
  exact (h x z).1 (h1 z ((h y z).2 hz))

theorem IsCausalIso.continuous (hd : 2 ≤ d) {f : (Fin d → ℝ) ≃ (Fin d → ℝ)}
    (hf : IsCausalIso f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hq0 : minkowskiQuad (Pi.single (0 : Fin d) (1 : ℝ)) = -1 := by
    unfold minkowskiQuad
    rw [minkowskiInner_single_zero]
    simp
  have hvert : ∀ s : ℝ, 0 < s →
      Chronological (f p) (f p + s • Pi.single 0 1) ∧
      Chronological (f p - s • Pi.single 0 1) (f p) := by
    intro s hs
    refine ⟨⟨by simpa using hs, ?_⟩, ⟨by simpa using hs, ?_⟩⟩
    · rw [add_sub_cancel_left, minkowskiQuad_smul, hq0]
      nlinarith
    · rw [sub_sub_cancel, minkowskiQuad_smul, hq0]
      nlinarith
  obtain ⟨h1, h2⟩ := hvert (ε / 4) (by linarith)
  set a := f.symm (f p - (ε / 4) • Pi.single 0 1)
  set b := f.symm (f p + (ε / 4) • Pi.single 0 1)
  have hmem : p ∈ {z | Chronological a z ∧ Chronological z b} := by
    refine ⟨?_, ?_⟩
    · rw [← hf.chronological_iff hd, f.apply_symm_apply]
      exact h2
    · rw [← hf.chronological_iff hd, f.apply_symm_apply]
      exact h1
  filter_upwards [((isOpen_chronological_future a).inter
      (isOpen_chronological_past b)).mem_nhds hmem] with z hz
  have ha : CausalPrecedes (f p - (ε / 4) • Pi.single 0 1) (f z) := by
    have := (hf a z).1 (chronological_iff_causal hd |>.1 hz.1).1
    rwa [f.apply_symm_apply] at this
  have hb : CausalPrecedes (f z) (f p + (ε / 4) • Pi.single 0 1) := by
    have := (hf z b).1 (chronological_iff_causal hd |>.1 hz.2).1
    rwa [f.apply_symm_apply] at this
  rw [dist_pi_lt_iff hε]
  intro i
  have hi := abs_le.1 (abs_sub_le_of_causalPrecedes ha i)
  have hj := abs_le.1 (abs_sub_le_of_causalPrecedes hb i)
  rw [Real.dist_eq, abs_lt]
  by_cases h0 : i = 0
  · subst h0
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      mul_one] at hi hj
    constructor <;> linarith
  · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_of_ne h0, Pi.single_eq_same, mul_zero, mul_one, sub_zero, add_zero] at hi hj
    constructor <;> linarith

theorem isHomeomorph_of_causal_bijection (hd : 2 ≤ d) {f : (Fin d → ℝ) → (Fin d → ℝ)}
    (hb : Function.Bijective f) (hf : ∀ x y, CausalPrecedes x y ↔ CausalPrecedes (f x) (f y)) :
    IsHomeomorph f := by
  let e := Equiv.ofBijective f hb
  have he : IsCausalIso e := hf
  exact (Homeomorph.mk e (he.continuous hd) (he.symm.continuous hd)).isHomeomorph

theorem isHomeomorph_of_chronological_bijection (hd : 2 ≤ d) {f : (Fin d → ℝ) → (Fin d → ℝ)}
    (hb : Function.Bijective f) (hf : ∀ x y, Chronological x y ↔ Chronological (f x) (f y)) :
    IsHomeomorph f := by
  let e := Equiv.ofBijective f hb
  have he : IsCausalIso e := (isCausalIso_iff_chronological hd e).2 hf
  exact isHomeomorph_of_causal_bijection hd hb he

theorem IsCausalIso.step (hd : 2 ≤ d) {f : (Fin d → ℝ) ≃ (Fin d → ℝ)} (hf : IsCausalIso f)
    {n : Fin d → ℝ} (hn : IsFutureNull n) (x : Fin d → ℝ) :
    IsFutureNull (f (x + n) - f x) :=
  (isNullPair_iff_isFutureNull hd).1
    (hf.isNullPair ((isNullPair_iff_isFutureNull hd).2 (by simpa using hn)))

theorem IsCausalIso.null_on_line (hd : 2 ≤ d) {f : (Fin d → ℝ) ≃ (Fin d → ℝ)}
    (hf : IsCausalIso f) {n : Fin d → ℝ} (hn : IsFutureNull n) (x : Fin d → ℝ) (s t : ℝ) :
    minkowskiQuad (f (x + t • n) - f (x + s • n)) = 0 := by
  have key : ∀ a b : ℝ, a < b → minkowskiQuad (f (x + b • n) - f (x + a • n)) = 0 := by
    intro a b hab
    have h := (hf.step hd (hn.smul (sub_pos.2 hab)) (x + a • n)).2
    rwa [add_assoc, ← add_smul, add_sub_cancel] at h
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · exact key s t hlt
  · simp [minkowskiQuad, minkowskiInner]
  · rw [← neg_sub, minkowskiQuad_neg]
    exact key t s hgt

theorem IsCausalIso.line (hd : 2 ≤ d) {f : (Fin d → ℝ) ≃ (Fin d → ℝ)} (hf : IsCausalIso f)
    {n : Fin d → ℝ} (hn : IsFutureNull n) (x : Fin d → ℝ) (s : ℝ) :
    ∃ t : ℝ, f (x + s • n) = f x + t • (f (x + n) - f x) := by
  have h1 := hf.null_on_line hd hn x 0 s
  have h2 := hf.null_on_line hd hn x 1 s
  rw [zero_smul, add_zero] at h1
  have h3 := (hf.step hd hn x).2
  rw [one_smul, ← sub_sub_sub_cancel_right _ _ (f x)] at h2
  refine ⟨_, sub_eq_iff_eq_add'.1 (eq_smul_of_orthogonal (hf.step hd hn x) ?_ h1)⟩
  generalize f (x + n) - f x = u at h2 h3 ⊢
  generalize f (x + s • n) - f x = w at h1 h2 ⊢
  rw [minkowskiQuad_sub, h1, h3] at h2
  linarith

theorem IsCausalIso.line_surjective (hd : 2 ≤ d) {f : (Fin d → ℝ) ≃ (Fin d → ℝ)}
    (hf : IsCausalIso f) {n : Fin d → ℝ} (hn : IsFutureNull n) (x : Fin d → ℝ) (t : ℝ) :
    ∃ s : ℝ, f (x + s • n) = f x + t • (f (x + n) - f x) := by
  obtain ⟨s, hs⟩ := hf.symm.line hd (hf.step hd hn x) (f x) t
  rw [add_sub_cancel, f.symm_apply_apply, f.symm_apply_apply, add_sub_cancel_left] at hs
  exact ⟨s, by rw [← hs, f.apply_symm_apply]⟩

theorem IsCausalIso.orthogonal_iff (hd : 2 ≤ d) {f : (Fin d → ℝ) ≃ (Fin d → ℝ)}
    (hf : IsCausalIso f) {n : Fin d → ℝ} (hn : IsFutureNull n) (x p : Fin d → ℝ) :
    minkowskiInner (f p - f x) (f (x + n) - f x) = 0 ↔ minkowskiInner (p - x) n = 0 := by
  rw [orthogonal_iff_not_chronological hn, orthogonal_iff_not_chronological (hf.step hd hn x)]
  constructor
  · intro h s
    obtain ⟨t, ht⟩ := hf.line hd hn x s
    have h' := h t
    rwa [← ht, hf.chronological_iff hd, hf.chronological_iff hd] at h'
  · intro h t
    obtain ⟨s, hs⟩ := hf.line_surjective hd hn x t
    rw [← hs, hf.chronological_iff hd, hf.chronological_iff hd]
    exact h s

theorem IsCausalIso.parallel (hd : 2 ≤ d) {f : (Fin d → ℝ) ≃ (Fin d → ℝ)} (hf : IsCausalIso f)
    {n : Fin d → ℝ} (hn : IsFutureNull n) (x y : Fin d → ℝ) :
    ∃ c : ℝ, f (y + n) - f y = c • (f (x + n) - f x) := by
  have hu := hf.step hd hn x
  have hv := hf.step hd hn y
  have hx := hf.orthogonal_iff hd hn x
  have hy := hf.orthogonal_iff hd hn y
  generalize f (x + n) - f x = u at hu hx ⊢
  generalize f (y + n) - f y = v at hv hy ⊢
  suffices h : minkowskiInner v u = 0 from ⟨_, eq_smul_of_orthogonal hu h hv.2⟩
  by_contra hk
  have hq : ∀ a : ℝ, ∃ p, minkowskiInner (f p - f x) u = 0 ∧
      minkowskiInner (f p - f y) v = a := by
    intro a
    refine ⟨f.symm (((minkowskiInner (f y) v + a) / minkowskiInner v u) • u +
      (minkowskiInner (f x) u / minkowskiInner v u) • v), ?_, ?_⟩ <;>
    · rw [f.apply_symm_apply, minkowskiInner_sub_left, minkowskiInner_add_left,
        minkowskiInner_smul_left, minkowskiInner_smul_left]
      have hu2 : minkowskiInner u u = 0 := hu.2
      have hv2 : minkowskiInner v v = 0 := hv.2
      simp only [hu2, hv2, minkowskiInner_symm u v]
      field_simp
      ring
  obtain ⟨p, h1, h2⟩ := hq 0
  obtain ⟨q, h3, h4⟩ := hq 1
  rw [hx] at h1 h3
  rw [hy] at h2
  have h5 : minkowskiInner (q - y) n = 0 := by
    simp only [minkowskiInner_sub_left] at h1 h2 h3 ⊢
    linarith
  rw [← hy, h4] at h5
  exact one_ne_zero h5

theorem IsCausalIso.step_add (hd : 2 ≤ d) {f : (Fin d → ℝ) ≃ (Fin d → ℝ)} (hf : IsCausalIso f)
    {n m : Fin d → ℝ} (hn : IsFutureNull n) (hm : IsFutureNull m)
    (hnm : minkowskiInner m n ≠ 0) (x : Fin d → ℝ) :
    f (x + m + n) - f (x + m) = f (x + n) - f x := by
  obtain ⟨c, hc⟩ := hf.parallel hd hn x (x + m)
  obtain ⟨c', hc'⟩ := hf.parallel hd hm (x + n) x
  have h1 : minkowskiInner (f (x + n + m) - f (x + n)) (f (x + n) - f x) ≠ 0 := by
    intro h
    have h2 := (hf.orthogonal_iff hd hn x (x + n + m)).1 (by
      have hsub : f (x + n + m) - f x =
          (f (x + n + m) - f (x + n)) + (f (x + n) - f x) := by abel
      have hu2 : minkowskiInner (f (x + n) - f x) (f (x + n) - f x) = 0 := (hf.step hd hn x).2
      rw [hsub, minkowskiInner_add_left, h, hu2, add_zero])
    have hsub2 : x + n + m - x = m + n := by abel
    have hn2 : minkowskiInner n n = 0 := hn.2
    rw [hsub2, minkowskiInner_add_left, hn2, add_zero] at h2
    exact hnm h2
  have h2 : (f (x + n + m) - f (x + n)) + (f (x + n) - f x) =
      (f (x + m + n) - f (x + m)) + (f (x + m) - f x) := by
    rw [add_right_comm x m n]
    abel
  rw [hc, hc'] at h2
  have h3 := congrArg (minkowskiInner (f (x + n + m) - f (x + n))) h2
  have hm2 : minkowskiInner (f (x + n + m) - f (x + n)) (f (x + n + m) - f (x + n)) = 0 :=
    (hf.step hd hm (x + n)).2
  simp only [minkowskiInner_add_right, minkowskiInner_smul_right, hm2, mul_zero,
    add_zero, zero_add] at h3
  have h4 : c = 1 := (mul_right_cancel₀ h1 (by rw [one_mul]; exact h3)).symm
  rw [hc, h4, one_smul]

end CausalIso

section Affine

variable {d : ℕ} [NeZero d]

def nullVec (i : Fin d) (σ : ℝ) : Fin d → ℝ :=
  Pi.single 0 1 + σ • Pi.single i 1

theorem isFutureNull_nullVec {i : Fin d} (hi : i ≠ 0) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    IsFutureNull (nullVec i σ) := by
  refine ⟨by simp [nullVec, hi.symm], ?_⟩
  unfold nullVec
  rw [minkowskiQuad_add, minkowskiQuad_smul, minkowskiInner_smul_right]
  have h0 : minkowskiQuad (Pi.single (0 : Fin d) (1 : ℝ)) = -1 := by
    unfold minkowskiQuad
    rw [minkowskiInner_single_zero]
    simp
  have hi_q : minkowskiQuad (Pi.single i (1 : ℝ)) = 1 := by
    unfold minkowskiQuad
    rw [minkowskiInner_single_spatial hi]
    simp
  have h0i : minkowskiInner (Pi.single 0 1) (Pi.single i 1) = 0 := by
    rw [minkowskiInner_single_zero]
    simp [hi.symm]
  rw [h0, hi_q, h0i, hσ]
  ring

theorem minkowskiInner_nullVec {i : Fin d} (hi : i ≠ 0) (σ : ℝ) (n : Fin d → ℝ) :
    minkowskiInner (nullVec i σ) n = -n 0 + σ * n i := by
  unfold nullVec
  rw [minkowskiInner_add_left, minkowskiInner_smul_left, minkowskiInner_single_zero,
    minkowskiInner_single_spatial hi]

theorem addSubgroup_eq_top (hd : 2 ≤ d) (S : AddSubgroup (Fin d → ℝ))
    (h : ∀ t : ℝ, 0 < t → ∀ i : Fin d, i ≠ 0 →
      t • nullVec i 1 ∈ S ∧ t • nullVec i (-1) ∈ S) : S = ⊤ := by
  have hall : ∀ (t : ℝ) (i : Fin d), i ≠ 0 →
      t • nullVec i 1 ∈ S ∧ t • nullVec i (-1) ∈ S := by
    intro t i hi
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hneg := h (-t) (neg_pos.2 ht) i hi
      rw [neg_smul, neg_smul, S.neg_mem_iff, S.neg_mem_iff] at hneg
      exact hneg
    · simp [S.zero_mem]
    · exact h t ht i hi
  let i1 : Fin d := ⟨1, by omega⟩
  have hi1 : i1 ≠ 0 := by
    intro he
    have := congrArg Fin.val he
    simp [i1] at this
  have hbasis : ∀ (c : ℝ) (j : Fin d), c • Pi.single j 1 ∈ S := by
    intro c j
    by_cases hj : j = 0
    · subst hj
      have heq : c • (Pi.single 0 1 : Fin d → ℝ) =
          (c / 2) • nullVec i1 1 + (c / 2) • nullVec i1 (-1) := by
        unfold nullVec
        ext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [heq]
      exact S.add_mem (hall (c / 2) i1 hi1).1 (hall (c / 2) i1 hi1).2
    · have heq : c • (Pi.single j 1 : Fin d → ℝ) =
          (c / 2) • nullVec j 1 + (-(c / 2)) • nullVec j (-1) := by
        unfold nullVec
        ext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [heq]
      exact S.add_mem (hall (c / 2) j hj).1 (hall (-(c / 2)) j hj).2
  refine eq_top_iff.2 fun v _ => ?_
  have hdecomp : v = ∑ j : Fin d, v j • Pi.single j 1 := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hdecomp]
  exact S.sum_mem fun j _ => hbasis (v j) j

theorem eq_zero_of_null_coord {n : Fin d → ℝ} (hn : IsFutureNull n) {i j : Fin d} (hi : i ≠ 0)
    (hj : j ≠ 0) (hij : i ≠ j) {σ : ℝ} (hσ : σ ^ 2 = 1) (h : -n 0 + σ * n i = 0) : n j = 0 := by
  have hq := hn.2
  rw [minkowskiQuad_eq] at hq
  have hni : (n i) ^ 2 = (n 0) ^ 2 := by
    have : n 0 = σ * n i := by linarith
    rw [this, mul_pow, hσ, one_mul]
  have hsplit : ∑ k ∈ Finset.univ.erase (0 : Fin d), (n k) ^ 2 =
      (n i) ^ 2 + ∑ k ∈ (Finset.univ.erase (0 : Fin d)).erase i, (n k) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)]
  rw [hsplit, hni] at hq
  have hrem : ∑ k ∈ (Finset.univ.erase (0 : Fin d)).erase i, (n k) ^ 2 = 0 := by linarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 hrem
  have hjmem : j ∈ (Finset.univ.erase (0 : Fin d)).erase i :=
    Finset.mem_erase.2 ⟨hij.symm, Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩⟩
  exact pow_eq_zero_iff two_ne_zero |>.1 (hzero j hjmem)

theorem exists_other_spatial (hd : 3 ≤ d) (i : Fin d) :
    ∃ j : Fin d, j ≠ 0 ∧ i ≠ j := by
  let j1 : Fin d := ⟨1, by omega⟩
  let j2 : Fin d := ⟨2, by omega⟩
  have hj1 : j1 ≠ 0 := fun h => by have := congrArg Fin.val h; simp [j1] at this
  have hj2 : j2 ≠ 0 := fun h => by have := congrArg Fin.val h; simp [j2] at this
  by_cases hi : i = j1
  · refine ⟨j2, hj2, ?_⟩
    rw [hi]
    intro h
    have := congrArg Fin.val h
    simp [j1, j2] at this
  · exact ⟨j1, hj1, hi⟩

theorem IsCausalIso.step_const (hd : 3 ≤ d) {f : (Fin d → ℝ) ≃ (Fin d → ℝ)}
    (hf : IsCausalIso f) {n : Fin d → ℝ} (hn : IsFutureNull n) (x y : Fin d → ℝ) :
    f (x + n) - f x = f (y + n) - f y := by
  have hd2 : 2 ≤ d := by omega
  let S : AddSubgroup (Fin d → ℝ) :=
    { carrier := {v | ∀ x, f (x + v + n) - f (x + v) = f (x + n) - f x}
      zero_mem' := fun x => by simp
      add_mem' := fun {a b} ha hb x => by
        rw [← add_assoc, hb (x + a), ha x]
      neg_mem' := fun {a} ha x => by
        have h1 := ha (x + -a)
        rw [neg_add_cancel_right] at h1
        exact h1.symm }
  have good : ∀ t : ℝ, 0 < t → ∀ i : Fin d, i ≠ 0 → ∀ σ : ℝ, σ ^ 2 = 1 →
      -n 0 + σ * n i ≠ 0 → t • nullVec i σ ∈ S := by
    intro t ht i hi σ hσ hne x
    refine hf.step_add hd2 hn ((isFutureNull_nullVec hi hσ).smul ht) ?_ x
    rw [minkowskiInner_smul_left, minkowskiInner_nullVec hi]
    exact mul_ne_zero ht.ne' hne
  have hpos := hn.1
  have all : ∀ t : ℝ, 0 < t → ∀ i : Fin d, i ≠ 0 → ∀ σ : ℝ, σ ^ 2 = 1 →
      t • nullVec i σ ∈ S := by
    intro t ht i hi σ hσ
    by_cases h : -n 0 + σ * n i = 0
    · obtain ⟨j, hj, hij⟩ := exists_other_spatial hd i
      have h0 := eq_zero_of_null_coord hn hi hj hij hσ h
      have heq : t • nullVec i σ =
          t • nullVec j 1 + t • nullVec j (-1) - t • nullVec i (-σ) := by
        unfold nullVec
        ext k
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [heq]
      refine S.sub_mem (S.add_mem (good t ht j hj 1 (by norm_num) ?_)
        (good t ht j hj (-1) (by norm_num) ?_))
        (good t ht i hi (-σ) (by rw [neg_sq, hσ]) ?_)
      · rw [h0]; linarith
      · rw [h0]; linarith
      · intro h1; linarith
    · exact good t ht i hi σ hσ h
  have htop := addSubgroup_eq_top hd2 S fun t ht i hi =>
    ⟨all t ht i hi 1 (by norm_num), all t ht i hi (-1) (by norm_num)⟩
  have hmem : y - x ∈ S := htop ▸ AddSubgroup.mem_top _
  have h1 := hmem x
  rw [add_sub_cancel] at h1
  exact h1.symm

theorem IsCausalIso.map_add_sub (hd : 3 ≤ d) {f : (Fin d → ℝ) ≃ (Fin d → ℝ)}
    (hf : IsCausalIso f) (v x : Fin d → ℝ) : f (x + v) - f x = f v - f 0 := by
  have hd2 : 2 ≤ d := by omega
  let S : AddSubgroup (Fin d → ℝ) :=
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
  have h : ∀ t : ℝ, 0 < t → ∀ i : Fin d, i ≠ 0 → ∀ σ : ℝ, σ ^ 2 = 1 →
      t • nullVec i σ ∈ S := by
    intro t ht i hi σ hσ x
    have h1 := hf.step_const hd ((isFutureNull_nullVec hi hσ).smul ht) x 0
    rwa [zero_add] at h1
  have htop := addSubgroup_eq_top hd2 S fun t ht i hi =>
    ⟨h t ht i hi 1 (by norm_num), h t ht i hi (-1) (by norm_num)⟩
  exact (htop ▸ AddSubgroup.mem_top v : v ∈ S) x

theorem IsCausalIso.exists_linear (hd : 3 ≤ d) {f : (Fin d → ℝ) ≃ (Fin d → ℝ)}
    (hf : IsCausalIso f) :
    ∃ F : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ), ∀ x, f x = F x + f 0 := by
  have hd2 : 2 ≤ d := by omega
  let F : (Fin d → ℝ) →+ (Fin d → ℝ) :=
    { toFun := fun v => f v - f 0
      map_zero' := sub_self _
      map_add' := fun a b => by
        rw [← hf.map_add_sub hd b a, add_comm (f a - f 0), sub_add_sub_cancel] }
  have hF : Continuous F := (hf.continuous hd2).sub continuous_const
  exact ⟨(F.toRealLinearMap hF).toLinearMap, fun x => (sub_add_cancel (f x) (f 0)).symm⟩

theorem conformal_of_null {F : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)}
    (h : ∀ n, IsFutureNull n → minkowskiQuad (F n) = 0) (v w : Fin d → ℝ) :
    minkowskiInner (F v) (F w) =
      -minkowskiQuad (F (Pi.single 0 1)) * minkowskiInner v w := by
  let e : Fin d → (Fin d → ℝ) := fun i => Pi.single i 1
  set k := -minkowskiQuad (F (e 0)) with hk
  have h0i : ∀ i : Fin d, i ≠ 0 →
      minkowskiInner (F (e 0)) (F (e i)) = 0 ∧ minkowskiQuad (F (e i)) = k := by
    intro i hi
    have hp := h (nullVec i 1) (isFutureNull_nullVec hi (by norm_num))
    have hm := h (nullVec i (-1)) (isFutureNull_nullVec hi (by norm_num))
    have hnp : nullVec i 1 = e 0 + e i := by simp [nullVec, e]
    have hnm : nullVec i (-1) = e 0 - e i := by
      simp [nullVec, e, sub_eq_add_neg]
    rw [hnp, map_add, minkowskiQuad_add] at hp
    rw [hnm, map_sub, minkowskiQuad_sub] at hm
    exact ⟨by linarith, by linarith⟩
  have hij : ∀ i j : Fin d, i ≠ 0 → j ≠ 0 → i ≠ j →
      minkowskiInner (F (e i)) (F (e j)) = 0 := by
    intro i j hi hj hne
    let n : Fin d → ℝ := (5 : ℝ) • e 0 + (3 : ℝ) • e i + (4 : ℝ) • e j
    have hn0 : 0 < n 0 := by
      simp [n, e, hi.symm, hj.symm]
    have hnq : minkowskiQuad n = 0 := by
      have h0e : minkowskiQuad (e 0) = -1 := by
        unfold minkowskiQuad
        rw [minkowskiInner_single_zero]
        simp [e]
      have hie : minkowskiQuad (e i) = 1 := by
        unfold minkowskiQuad
        rw [minkowskiInner_single_spatial hi]
        simp [e]
      have hje : minkowskiQuad (e j) = 1 := by
        unfold minkowskiQuad
        rw [minkowskiInner_single_spatial hj]
        simp [e]
      have h0i' : minkowskiInner (e 0) (e i) = 0 := by
        rw [minkowskiInner_single_zero]; simp [e, hi.symm]
      have h0j' : minkowskiInner (e 0) (e j) = 0 := by
        rw [minkowskiInner_single_zero]; simp [e, hj.symm]
      have hij' : minkowskiInner (e i) (e j) = 0 := by
        rw [minkowskiInner_single_spatial hi]; simp [e, hne]
      dsimp only [n]
      rw [minkowskiQuad_add, minkowskiQuad_add, minkowskiQuad_smul, minkowskiQuad_smul,
        minkowskiQuad_smul, minkowskiInner_add_left, minkowskiInner_smul_left,
        minkowskiInner_smul_left, minkowskiInner_smul_left, minkowskiInner_smul_right,
        minkowskiInner_smul_right, minkowskiInner_smul_right, h0e, hie, hje, h0i', h0j', hij']
      ring
    have hFn := h n ⟨hn0, hnq⟩
    have hFexp : F n = (5 : ℝ) • F (e 0) + (3 : ℝ) • F (e i) + (4 : ℝ) • F (e j) := by
      simp [n, map_add, map_smul]
    rw [hFexp, minkowskiQuad_add, minkowskiQuad_add, minkowskiQuad_smul, minkowskiQuad_smul,
      minkowskiQuad_smul, minkowskiInner_add_left, minkowskiInner_smul_left,
      minkowskiInner_smul_left, minkowskiInner_smul_left, minkowskiInner_smul_right,
      minkowskiInner_smul_right, minkowskiInner_smul_right, (h0i i hi).1, (h0i j hj).1,
      (h0i i hi).2, (h0i j hj).2] at hFn
    have hq0 : minkowskiQuad (F (e 0)) = -k := by linarith
    rw [hq0] at hFn
    linarith
  have hbasis : ∀ i j : Fin d,
      minkowskiInner (F (e i)) (F (e j)) = k * minkowskiInner (e i) (e j) := by
    intro i j
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 0
      · subst hj
        have h0e : minkowskiInner (e 0) (e 0) = -1 := by
          rw [minkowskiInner_single_zero]; simp [e]
        rw [h0e]
        change minkowskiQuad (F (e 0)) = k * -1
        linarith
      · have h0j' : minkowskiInner (e 0) (e j) = 0 := by
          rw [minkowskiInner_single_zero]; simp [e, Ne.symm hj]
        rw [h0j', mul_zero, (h0i j hj).1]
    · by_cases hj : j = 0
      · subst hj
        have hi0' : minkowskiInner (e i) (e 0) = 0 := by
          rw [minkowskiInner_symm, minkowskiInner_single_zero]; simp [e, Ne.symm hi]
        rw [hi0', mul_zero, minkowskiInner_symm, (h0i i hi).1]
      · by_cases hne : i = j
        · subst hne
          have hie : minkowskiInner (e i) (e i) = 1 := by
            rw [minkowskiInner_single_spatial hi]; simp [e]
          rw [hie, mul_one]
          exact (h0i i hi).2
        · have hij' : minkowskiInner (e i) (e j) = 0 := by
            rw [minkowskiInner_single_spatial hi]; simp [e, hne]
          rw [hij', mul_zero, hij i j hi hj hne]
  have hdecomp : ∀ u : Fin d → ℝ, u = ∑ i : Fin d, u i • e i := fun u => by
    ext j
    simp [e, Finset.sum_apply, Pi.single_apply]
  have hlin_l : ∀ (s : Finset (Fin d)) (g : Fin d → Fin d → ℝ) (y : Fin d → ℝ),
      minkowskiInner (∑ i ∈ s, g i) y = ∑ i ∈ s, minkowskiInner (g i) y := by
    intro s g y
    classical
    induction s using Finset.induction_on with
    | empty => simp [minkowskiInner_zero_left]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, minkowskiInner_add_left, ih, Finset.sum_insert ha]
  have hlin_r : ∀ (s : Finset (Fin d)) (x : Fin d → ℝ) (g : Fin d → Fin d → ℝ),
      minkowskiInner x (∑ j ∈ s, g j) = ∑ j ∈ s, minkowskiInner x (g j) := by
    intro s x g
    rw [minkowskiInner_symm, hlin_l]
    exact Finset.sum_congr rfl fun j _ => minkowskiInner_symm _ _
  conv_lhs => rw [hdecomp v, hdecomp w, map_sum, map_sum]
  rw [hlin_l]
  conv_rhs => rw [hdecomp v, hdecomp w]
  rw [hlin_l, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hlin_r, hlin_r, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, minkowskiInner_smul_left, minkowskiInner_smul_right,
    minkowskiInner_smul_left, minkowskiInner_smul_right, hbasis i j]
  ring

theorem IsOrthochronousLorentz.injective {L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)}
    (hL : IsOrthochronousLorentz L) : Function.Injective L := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  have hLv : L v = 0 := LinearMap.mem_ker.1 hv
  funext i
  have h0 : minkowskiInner (Pi.single i 1) v = 0 := by
    rw [← hL.1, hLv, minkowskiInner_zero_right]
  by_cases hi : i = 0
  · subst hi
    rw [minkowskiInner_single_zero] at h0
    simp only [Pi.zero_apply]
    linarith
  · rwa [minkowskiInner_single_spatial hi] at h0

def IsOrthochronousLorentz.toLinearEquiv {L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)}
    (hL : IsOrthochronousLorentz L) : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
  LinearEquiv.ofBijective L
    ⟨hL.injective, LinearMap.injective_iff_surjective.1 hL.injective⟩

theorem IsOrthochronousLorentz.time_nonneg {L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)}
    (hL : IsOrthochronousLorentz L) {v : Fin d → ℝ} (h0 : 0 ≤ v 0) (hv : minkowskiQuad v ≤ 0) :
    0 ≤ L v 0 := by
  by_contra hneg
  have hneg' : 0 ≤ (-L v) 0 := by simpa using (not_le.1 hneg).le
  have he : minkowskiQuad (Pi.single (0 : Fin d) (1 : ℝ)) = -1 := by
    unfold minkowskiQuad
    rw [minkowskiInner_single_zero]
    simp
  have hq1 : minkowskiQuad (L (Pi.single 0 1)) ≤ 0 := by
    unfold minkowskiQuad
    rw [hL.1, show minkowskiInner (Pi.single (0 : Fin d) 1) (Pi.single 0 1) = -1 from he]
    norm_num
  have hq2 : minkowskiQuad (-L v) ≤ 0 := by
    rw [minkowskiQuad_neg]
    unfold minkowskiQuad
    rw [hL.1]
    exact hv
  have h1 : minkowskiInner (L (Pi.single 0 1)) (-L v) ≤ 0 :=
    minkowskiInner_nonpos_of_futureCausal hL.2.le hq1 hneg' hq2
  rw [minkowskiInner_neg_right, hL.1, minkowskiInner_single_zero] at h1
  have hv0 : v 0 = 0 := by linarith
  have hveq : v = 0 :=
    causalPrecedes_antisymm (x := v) (y := 0)
      ⟨by simp [hv0], by rw [zero_sub, minkowskiQuad_neg]; exact hv⟩
      ⟨by simp [hv0], by simpa using hv⟩
  rw [hveq, map_zero, Pi.zero_apply] at hneg
  exact hneg le_rfl

theorem isCausalIso_of_lorentz_dilation {f : (Fin d → ℝ) → (Fin d → ℝ)} {lam : ℝ}
    (hlam : 0 < lam) {Λ : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)}
    (hΛ : IsOrthochronousLorentz Λ.toLinearMap) {a : Fin d → ℝ}
    (hf : ∀ x, f x = lam • Λ x + a) :
    Function.Bijective f ∧ ∀ x y, CausalPrecedes x y ↔ CausalPrecedes (f x) (f y) := by
  have hbij : Function.Bijective f := by
    let inv : (Fin d → ℝ) → (Fin d → ℝ) := fun y => Λ.symm (lam⁻¹ • (y - a))
    refine Function.bijective_iff_has_inverse.2 ⟨inv, fun x => ?_, fun y => ?_⟩
    · simp only [inv, hf x, add_sub_cancel_right, inv_smul_smul₀ hlam.ne',
        LinearEquiv.symm_apply_apply]
    · simp only [inv, hf, LinearEquiv.apply_symm_apply, smul_inv_smul₀ hlam.ne', sub_add_cancel]
  refine ⟨hbij, fun x y => ?_⟩
  have hsub : f y - f x = lam • Λ (y - x) := by
    rw [hf, hf, add_sub_add_right_eq_sub, ← smul_sub, map_sub]
  have h0 : f x 0 ≤ f y 0 ↔ 0 ≤ Λ (y - x) 0 := by
    rw [← sub_nonneg, ← Pi.sub_apply, hsub, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg_iff_of_pos_left hlam
  have hq : minkowskiQuad (f y - f x) ≤ 0 ↔ minkowskiQuad (y - x) ≤ 0 := by
    rw [hsub, minkowskiQuad_smul]
    have hL : minkowskiQuad (Λ (y - x)) = minkowskiQuad (y - x) := hΛ.1 _ _
    rw [hL]
    refine ⟨fun h => ?_, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg lam)⟩
    by_contra h'
    exact absurd h (not_le.2 (mul_pos (sq_pos_of_pos hlam) (not_le.1 h')))
  unfold CausalPrecedes
  rw [h0, hq]
  refine and_congr_left fun hv =>
    ⟨fun h => hΛ.time_nonneg (show 0 ≤ (y - x) 0 from sub_nonneg.2 h) hv, fun h => ?_⟩
  by_contra hlt
  have h2 : 0 ≤ (x - y) 0 := sub_nonneg.2 (not_le.1 hlt).le
  have h3 : minkowskiQuad (x - y) ≤ 0 := by
    rw [← neg_sub, minkowskiQuad_neg]
    exact hv
  have h4 := hΛ.time_nonneg h2 h3
  have h5 : Λ (y - x) 0 = 0 := by
    refine le_antisymm ?_ h
    have hneg : Λ.toLinearMap (x - y) = -Λ.toLinearMap (y - x) := by
      rw [← neg_sub y x, map_neg]
    rw [hneg, Pi.neg_apply] at h4
    change Λ (y - x) 0 ≤ 0
    have h4' : 0 ≤ -(Λ (y - x) 0) := h4
    linarith
  have h6 : f x = f y := by
    refine causalPrecedes_antisymm ⟨h0.2 h, hq.2 hv⟩ ⟨?_, ?_⟩
    · have := congrFun hsub 0
      rw [Pi.smul_apply, h5, smul_zero, Pi.sub_apply] at this
      linarith
    · rw [← neg_sub, minkowskiQuad_neg]
      exact hq.2 hv
  exact hlt (hbij.1 h6 ▸ le_rfl)

theorem alexandrov_zeeman_causal (hd : 3 ≤ d) (f : (Fin d → ℝ) → (Fin d → ℝ)) :
    (Function.Bijective f ∧ ∀ x y, CausalPrecedes x y ↔ CausalPrecedes (f x) (f y)) ↔
      ∃ lam : ℝ, 0 < lam ∧ ∃ Λ : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ),
        IsOrthochronousLorentz Λ.toLinearMap ∧ ∃ a : Fin d → ℝ, ∀ x, f x = lam • Λ x + a := by
  refine ⟨?_, fun ⟨lam, hlam, Λ, hΛ, a, hf⟩ => isCausalIso_of_lorentz_dilation hlam hΛ hf⟩
  rintro ⟨hbij, hord⟩
  have hd2 : 2 ≤ d := by omega
  let e : (Fin d → ℝ) ≃ (Fin d → ℝ) := Equiv.ofBijective f hbij
  have he : IsCausalIso e := hord
  obtain ⟨F, hF⟩ := he.exists_linear hd
  have hsub : ∀ x, e x - e 0 = F x := fun x => by rw [hF x, add_sub_cancel_right]
  have hconf := conformal_of_null (F := F) fun n hn => by
    have h1 := (he.step hd2 hn 0).2
    rwa [zero_add, hsub] at h1
  have ht : Chronological (e 0) (e (Pi.single 0 1)) := by
    refine (he.chronological_iff hd2).2 ⟨by simp, ?_⟩
    rw [sub_zero]
    unfold minkowskiQuad
    rw [minkowskiInner_single_zero]
    simp
  obtain ⟨h0, h1⟩ := ht
  rw [hsub] at h1
  set k := -minkowskiQuad (F (Pi.single 0 1)) with hk
  have hkpos : 0 < k := by linarith
  have hs : 0 < √k := Real.sqrt_pos.2 hkpos
  let L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := (√k)⁻¹ • F
  have hL : IsOrthochronousLorentz L := by
    refine ⟨fun v w => ?_, ?_⟩
    · simp only [L, LinearMap.smul_apply, minkowskiInner_smul_left, minkowskiInner_smul_right,
        hconf]
      have hsq : √k * √k = k := Real.mul_self_sqrt hkpos.le
      field_simp
      rw [sq, hsq]
    · simp only [L, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, ← hsub, Pi.sub_apply]
      exact mul_pos (inv_pos.2 hs) (sub_pos.2 h0)
  refine ⟨√k, hs, hL.toLinearEquiv, hL, f 0, fun x => ?_⟩
  change e x = √k • L x + e 0
  dsimp only [L]
  rw [LinearMap.smul_apply, smul_inv_smul₀ hs.ne', hF]

theorem alexandrov_zeeman_chronological (hd : 3 ≤ d) (f : (Fin d → ℝ) → (Fin d → ℝ)) :
    (Function.Bijective f ∧ ∀ x y, Chronological x y ↔ Chronological (f x) (f y)) ↔
      ∃ lam : ℝ, 0 < lam ∧ ∃ Λ : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ),
        IsOrthochronousLorentz Λ.toLinearMap ∧ ∃ a : Fin d → ℝ, ∀ x, f x = lam • Λ x + a := by
  have hd2 : 2 ≤ d := by omega
  rw [← alexandrov_zeeman_causal hd f]
  constructor
  · rintro ⟨hb, hchr⟩
    exact ⟨hb, (isCausalIso_iff_chronological hd2 (Equiv.ofBijective f hb)).2 hchr⟩
  · rintro ⟨hb, hcau⟩
    exact ⟨hb, (isCausalIso_iff_chronological hd2 (Equiv.ofBijective f hb)).1 hcau⟩

end Affine

section FourDimAndWitness

theorem alexandrov_zeeman_4d (f : (Fin 4 → ℝ) → (Fin 4 → ℝ)) :
    (Function.Bijective f ∧ ∀ x y, Chronological x y ↔ Chronological (f x) (f y)) ↔
      ∃ lam : ℝ, 0 < lam ∧ ∃ Λ : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ),
        IsOrthochronousLorentz Λ.toLinearMap ∧ ∃ a : Fin 4 → ℝ, ∀ x, f x = lam • Λ x + a :=
  alexandrov_zeeman_chronological (d := 4) (by omega) f

def boost01 (β : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := ![Real.cosh β * x 0 + Real.sinh β * x 1,
    Real.sinh β * x 0 + Real.cosh β * x 1, x 2, x 3]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

theorem boost01_isOrthochronousLorentz (β : ℝ) :
    IsOrthochronousLorentz (boost01 β) := by
  have hcs : (Real.cosh β) ^ 2 - (Real.sinh β) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq β
  refine ⟨fun v w => ?_, ?_⟩
  · unfold minkowskiInner
    have hs : ∀ u z : Fin 4 → ℝ,
        ∑ i ∈ Finset.univ.erase (0 : Fin 4), u i * z i = u 1 * z 1 + u 2 * z 2 + u 3 * z 3 := by
      intro u z
      have hset : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
      rw [hset]
      simp [add_assoc]
    rw [hs, hs]
    simp only [boost01, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linear_combination -(v 0 * w 0 - v 1 * w 1) * hcs
  · have h10 : (1 : Fin 4) ≠ 0 := by decide
    simp only [boost01, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Pi.single_eq_same,
      Pi.single_eq_of_ne h10, mul_one, mul_zero, add_zero]
    exact Real.cosh_pos β

theorem boost01_dilation_nonvacuous :
    let f : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun x => (2 : ℝ) • boost01 1 x + ![1, 2, 3, 4]
    Function.Bijective f ∧
      (∀ x y, Chronological x y ↔ Chronological (f x) (f y)) ∧
      f 0 ≠ 0 := by
  intro f
  have hL := boost01_isOrthochronousLorentz 1
  have hc := isCausalIso_of_lorentz_dilation (f := f) (lam := 2) (by norm_num)
    (Λ := hL.toLinearEquiv) hL (a := ![1, 2, 3, 4]) (fun x => rfl)
  refine ⟨hc.1, (isCausalIso_iff_chronological (by omega) (Equiv.ofBijective f hc.1)).1 hc.2, ?_⟩
  intro h0
  have h00 := congrFun h0 0
  simp [f] at h00

end FourDimAndWitness

section DimTwoCounterexample

def realCbrt (r : ℝ) : ℝ :=
  if 0 ≤ r then r ^ ((1 : ℝ) / 3) else -((-r) ^ ((1 : ℝ) / 3))

theorem realCbrt_cube (r : ℝ) : (realCbrt r) ^ 3 = r := by
  unfold realCbrt
  split_ifs with h
  · rw [← Real.rpow_natCast, ← Real.rpow_mul h]
    norm_num
  · have hpos : 0 ≤ -r := by linarith
    have hneg : (-((-r) ^ ((1 : ℝ) / 3))) ^ 3 = -(((-r) ^ ((1 : ℝ) / 3)) ^ 3) := by ring
    rw [hneg, ← Real.rpow_natCast, ← Real.rpow_mul hpos]
    norm_num

theorem cube_realCbrt (r : ℝ) : realCbrt (r ^ 3) = r := by
  have h := realCbrt_cube (r ^ 3)
  have hmono : StrictMono fun x : ℝ => x ^ 3 := Odd.strictMono_pow (by decide)
  exact hmono.injective h

def cubicNullMap (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![((x 0 + x 1) ^ 3 + (x 0 - x 1) ^ 3) / 2,
    ((x 0 + x 1) ^ 3 - (x 0 - x 1) ^ 3) / 2]

def cubicNullMapInv (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(realCbrt (y 0 + y 1) + realCbrt (y 0 - y 1)) / 2,
    (realCbrt (y 0 + y 1) - realCbrt (y 0 - y 1)) / 2]

theorem causalPrecedes_2d_iff (x y : Fin 2 → ℝ) :
    CausalPrecedes x y ↔ x 0 + x 1 ≤ y 0 + y 1 ∧ x 0 - x 1 ≤ y 0 - y 1 := by
  unfold CausalPrecedes minkowskiQuad minkowskiInner
  have hset : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  rw [hset, Finset.sum_singleton]
  simp only [Pi.sub_apply]
  constructor
  · rintro ⟨h0, hq⟩
    have hsq : (y 1 - x 1) ^ 2 ≤ (y 0 - x 0) ^ 2 := by nlinarith
    have habs := abs_le.1 (abs_le_of_sq_le_sq hsq (sub_nonneg.2 h0))
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by nlinarith⟩

theorem chronological_2d_iff (x y : Fin 2 → ℝ) :
    Chronological x y ↔ x 0 + x 1 < y 0 + y 1 ∧ x 0 - x 1 < y 0 - y 1 := by
  unfold Chronological minkowskiQuad minkowskiInner
  have hset : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  rw [hset, Finset.sum_singleton]
  simp only [Pi.sub_apply]
  constructor
  · rintro ⟨h0, hq⟩
    have hsq : (y 1 - x 1) ^ 2 < (y 0 - x 0) ^ 2 := by nlinarith
    have habs := abs_lt.1 (abs_lt_of_sq_lt_sq hsq (sub_nonneg.2 h0.le))
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by nlinarith⟩

theorem cubicNullMap_bijective : Function.Bijective cubicNullMap := by
  refine Function.bijective_iff_has_inverse.2 ⟨cubicNullMapInv, fun x => ?_, fun y => ?_⟩
  · ext i
    have h1 : cubicNullMap x 0 + cubicNullMap x 1 = (x 0 + x 1) ^ 3 := by
      simp [cubicNullMap]; ring
    have h2 : cubicNullMap x 0 - cubicNullMap x 1 = (x 0 - x 1) ^ 3 := by
      simp [cubicNullMap]; ring
    fin_cases i
    · simp [cubicNullMapInv, h1, h2, cube_realCbrt]
    · simp [cubicNullMapInv, h1, h2, cube_realCbrt]
  · ext i
    have h1 : cubicNullMapInv y 0 + cubicNullMapInv y 1 = realCbrt (y 0 + y 1) := by
      simp [cubicNullMapInv]; ring
    have h2 : cubicNullMapInv y 0 - cubicNullMapInv y 1 = realCbrt (y 0 - y 1) := by
      simp [cubicNullMapInv]; ring
    fin_cases i
    · simp [cubicNullMap, h1, h2, realCbrt_cube]
    · simp [cubicNullMap, h1, h2, realCbrt_cube]

theorem exists_nonlinear_causal_chronological_bijection_2d :
    ∃ f : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      Function.Bijective f ∧
      (∀ x y, CausalPrecedes x y ↔ CausalPrecedes (f x) (f y)) ∧
      (∀ x y, Chronological x y ↔ Chronological (f x) (f y)) ∧
      ¬ ∃ (L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (a : Fin 2 → ℝ), ∀ x, f x = L x + a := by
  have hmono : StrictMono fun r : ℝ => r ^ 3 := Odd.strictMono_pow (by decide)
  refine ⟨cubicNullMap, cubicNullMap_bijective, ?_, ?_, ?_⟩
  · intro x y
    rw [causalPrecedes_2d_iff, causalPrecedes_2d_iff]
    have hx1 : cubicNullMap x 0 + cubicNullMap x 1 = (x 0 + x 1) ^ 3 := by
      simp [cubicNullMap]; ring
    have hx2 : cubicNullMap x 0 - cubicNullMap x 1 = (x 0 - x 1) ^ 3 := by
      simp [cubicNullMap]; ring
    have hy1 : cubicNullMap y 0 + cubicNullMap y 1 = (y 0 + y 1) ^ 3 := by
      simp [cubicNullMap]; ring
    have hy2 : cubicNullMap y 0 - cubicNullMap y 1 = (y 0 - y 1) ^ 3 := by
      simp [cubicNullMap]; ring
    rw [hx1, hx2, hy1, hy2, hmono.le_iff_le, hmono.le_iff_le]
  · intro x y
    rw [chronological_2d_iff, chronological_2d_iff]
    have hx1 : cubicNullMap x 0 + cubicNullMap x 1 = (x 0 + x 1) ^ 3 := by
      simp [cubicNullMap]; ring
    have hx2 : cubicNullMap x 0 - cubicNullMap x 1 = (x 0 - x 1) ^ 3 := by
      simp [cubicNullMap]; ring
    have hy1 : cubicNullMap y 0 + cubicNullMap y 1 = (y 0 + y 1) ^ 3 := by
      simp [cubicNullMap]; ring
    have hy2 : cubicNullMap y 0 - cubicNullMap y 1 = (y 0 - y 1) ^ 3 := by
      simp [cubicNullMap]; ring
    rw [hx1, hx2, hy1, hy2, hmono.lt_iff_lt, hmono.lt_iff_lt]
  · rintro ⟨L, a, h⟩
    have h0 := congrFun (h 0) 0
    have h1 := congrFun (h ![1, 0]) 0
    have h2 := congrFun (h ((2 : ℝ) • ![1, 0])) 0
    rw [map_smul] at h2
    have h2eq : ((2 : ℝ) • (![1, 0] : Fin 2 → ℝ)) = ![2, 0] := by
      ext i; fin_cases i <;> simp
    rw [h2eq] at h2
    simp only [cubicNullMap, Pi.zero_apply, map_zero, zero_add, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2
    norm_num at h0 h1 h2
    linarith

end DimTwoCounterexample

section ConformallyFlatMalament

variable {d : ℕ} [NeZero d]

def TimelikeCurveSegment (g : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (x y : Fin d → ℝ) : Prop :=
  ∃ (γ γ' : ℝ → Fin d → ℝ),
    γ 0 = x ∧ γ 1 = y ∧ ContinuousOn γ (Icc 0 1) ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt γ (γ' t) (Icc 0 1) t ∧ 0 < γ' t 0 ∧ g (γ t) (γ' t) (γ' t) < 0

def CurvedChronological (g : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (x y : Fin d → ℝ) : Prop :=
  Relation.TransGen (TimelikeCurveSegment g) x y

theorem timelikeCurveSegment_implies_chronological {Ω : (Fin d → ℝ) → ℝ}
    (hΩ : ∀ x, 0 < Ω x) {x y : Fin d → ℝ}
    (h : TimelikeCurveSegment (fun z u v => Ω z * minkowskiInner u v) x y) :
    Chronological x y := by
  obtain ⟨γ, γ', hγ0, hγ1, hcont, hstep⟩ := h
  have hcoord : ∀ i : Fin d, ContinuousOn (fun t => γ t i) (Icc 0 1) := fun i =>
    (continuous_apply i).comp_continuousOn hcont
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ i : Fin d, HasDerivAt (fun s => γ s i) (γ' t i) t := by
    intro t ht i
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hdt : HasDerivAt γ (γ' t) t := (hstep t (Ioo_subset_Icc_self ht)).1.hasDerivAt hnhds
    exact (ContinuousLinearMap.proj (R := ℝ) i : (Fin d → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      t hdt
  have htime : x 0 < y 0 := by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => γ s 0) (fun s => γ' s 0)
      zero_lt_one (hcoord 0) (fun t ht => hderiv t ht 0)
    have hpos := (hstep c (Ioo_subset_Icc_self hc)).2.1
    rw [hγ0, hγ1, sub_zero, div_one] at hslope
    linarith
  refine ⟨htime, ?_⟩
  set v : Fin d → ℝ := y - x
  set S := ∑ i ∈ Finset.univ.erase (0 : Fin d), (v i) ^ 2
  have hSnn : 0 ≤ S := spatialSq_nonneg v
  rcases hSnn.eq_or_lt with hS0 | hSpos
  · rw [minkowskiQuad_eq]
    change -(v 0) ^ 2 + S < 0
    rw [← hS0, add_zero]
    have hv0 : 0 < v 0 := sub_pos.2 htime
    nlinarith
  · set r := √S
    have hrpos : 0 < r := Real.sqrt_pos.2 hSpos
    have hrsq : r ^ 2 = S := Real.sq_sqrt hSnn
    let φ : ℝ → ℝ := fun t =>
      r * γ t 0 - ∑ i ∈ Finset.univ.erase (0 : Fin d), v i * γ t i
    let φ' : ℝ → ℝ := fun t =>
      r * γ' t 0 - ∑ i ∈ Finset.univ.erase (0 : Fin d), v i * γ' t i
    have hsum_cont : ContinuousOn
        (fun t => ∑ i ∈ Finset.univ.erase (0 : Fin d), v i * γ t i) (Icc 0 1) := by
      classical
      induction (Finset.univ.erase (0 : Fin d)) using Finset.induction_on with
      | empty => simp [continuousOn_const]
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (continuousOn_const.mul (hcoord a)).add ih
    have hφcont : ContinuousOn φ (Icc 0 1) :=
      (continuousOn_const.mul (hcoord 0)).sub hsum_cont
    have hφderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
      intro t ht
      have h1 : HasDerivAt (fun s => r * γ s 0) (r * γ' t 0) t :=
        (hderiv t ht 0).const_mul r
      have h2 : HasDerivAt (fun s => ∑ i ∈ Finset.univ.erase (0 : Fin d), v i * γ s i)
          (∑ i ∈ Finset.univ.erase (0 : Fin d), v i * γ' t i) t :=
        HasDerivAt.fun_sum fun i _ => (hderiv t ht i).const_mul (v i)
      exact h1.sub h2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one hφcont hφderiv
    have hsc := hstep c (Ioo_subset_Icc_self hc)
    have hq_neg : minkowskiQuad (γ' c) < 0 :=
      neg_of_mul_neg_right hsc.2.2 (hΩ (γ c)).le
    rw [minkowskiQuad_eq] at hq_neg
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase (0 : Fin d)) v (γ' c)
    have hlt_sq : (∑ i ∈ Finset.univ.erase (0 : Fin d), v i * γ' c i) ^ 2 <
        (r * γ' c 0) ^ 2 := by
      calc (∑ i ∈ Finset.univ.erase (0 : Fin d), v i * γ' c i) ^ 2
          ≤ S * (∑ i ∈ Finset.univ.erase (0 : Fin d), (γ' c i) ^ 2) := hcs
        _ < S * (γ' c 0) ^ 2 := mul_lt_mul_of_pos_left (by linarith) hSpos
        _ = (r * γ' c 0) ^ 2 := by rw [mul_pow, hrsq]
    have hlt_dot : ∑ i ∈ Finset.univ.erase (0 : Fin d), v i * γ' c i < r * γ' c 0 :=
      (abs_lt.1 (abs_lt_of_sq_lt_sq hlt_sq (mul_pos hrpos hsc.2.1).le)).2
    have hφ'pos : 0 < φ' c := sub_pos.2 hlt_dot
    have hφdiff : φ 1 - φ 0 = r * v 0 - S := by
      dsimp only [φ, v, S]
      rw [hγ0, hγ1]
      simp only [Pi.sub_apply]
      have hsum : ∑ i ∈ Finset.univ.erase (0 : Fin d), (y i - x i) ^ 2 =
          (∑ i ∈ Finset.univ.erase (0 : Fin d), (y i - x i) * y i) -
            (∑ i ∈ Finset.univ.erase (0 : Fin d), (y i - x i) * x i) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum]
      ring
    rw [hφdiff, sub_zero, div_one] at hslope
    have hrv : S < r * v 0 := by linarith
    have hrlt : r < v 0 := by
      rw [← hrsq, sq] at hrv
      exact lt_of_mul_lt_mul_left hrv hrpos.le
    rw [minkowskiQuad_eq]
    change -(v 0) ^ 2 + S < 0
    rw [← hrsq]
    nlinarith

theorem curvedChronological_conformallyFlat_iff {Ω : (Fin d → ℝ) → ℝ} (hΩ : ∀ x, 0 < Ω x)
    (x y : Fin d → ℝ) :
    CurvedChronological (fun z u v => Ω z * minkowskiInner u v) x y ↔ Chronological x y := by
  constructor
  · intro h
    induction h with
    | single hseg => exact timelikeCurveSegment_implies_chronological hΩ hseg
    | tail _ hseg ih =>
      have hyz := timelikeCurveSegment_implies_chronological hΩ hseg
      exact chronological_of_causal_of_chronological ⟨ih.1.le, ih.2.le⟩ hyz
  · intro hxy
    refine Relation.TransGen.single ⟨fun t => x + t • (y - x), fun _ => y - x,
      by simp, by simp, by fun_prop, fun t _ => ?_⟩
    refine ⟨?_, sub_pos.2 hxy.1, mul_neg_of_pos_of_neg (hΩ _) hxy.2⟩
    have hd : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    exact hd.hasDerivWithinAt

theorem conformally_flat_malament_no_smoothness (hd : 3 ≤ d)
    {Ω₁ Ω₂ : (Fin d → ℝ) → ℝ} (hΩ₁ : ∀ x, 0 < Ω₁ x) (hΩ₂ : ∀ y, 0 < Ω₂ y)
    {f : (Fin d → ℝ) → (Fin d → ℝ)} (hb : Function.Bijective f)
    (hchr : ∀ x y,
      CurvedChronological (fun z u v => Ω₁ z * minkowskiInner u v) x y ↔
      CurvedChronological (fun z u v => Ω₂ z * minkowskiInner u v) (f x) (f y)) :
    ContDiff ℝ ∞ f ∧ IsHomeomorph f ∧
      (∀ x, 0 < fderiv ℝ f x (Pi.single 0 1) 0) ∧
      ∃ Φ : (Fin d → ℝ) → ℝ,
        (∀ x, 0 < Φ x) ∧
        (∀ x u v, Ω₂ (f x) * minkowskiInner (fderiv ℝ f x u) (fderiv ℝ f x v) =
          Φ x * (Ω₁ x * minkowskiInner u v)) ∧
        (ContDiff ℝ ∞ Ω₁ → ContDiff ℝ ∞ Ω₂ → ContDiff ℝ ∞ Φ) := by
  have hmink : ∀ x y, Chronological x y ↔ Chronological (f x) (f y) := by
    intro x y
    rw [← curvedChronological_conformallyFlat_iff hΩ₁,
      ← curvedChronological_conformallyFlat_iff hΩ₂]
    exact hchr x y
  obtain ⟨lam, hlam, Λ, hΛ, a, hf⟩ := (alexandrov_zeeman_chronological hd f).1 ⟨hb, hmink⟩
  let A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := (lam • Λ.toLinearMap).toContinuousLinearMap
  have hf_eq : f = fun x => A x + a := funext fun x => hf x
  have hfderiv : ∀ x, fderiv ℝ f x = A := fun x => by
    have h1 : HasFDerivAt (fun z => A z + a) A x := A.hasFDerivAt.add_const a
    rw [hf_eq]
    exact h1.fderiv
  have hsmooth : ContDiff ℝ ∞ f := by
    rw [hf_eq]
    exact A.contDiff.add contDiff_const
  have hhomeo : IsHomeomorph f := isHomeomorph_of_chronological_bijection (by omega) hb hmink
  refine ⟨hsmooth, hhomeo, fun x => ?_, fun x => lam ^ 2 * Ω₂ (f x) / Ω₁ x, ?_, ?_, ?_⟩
  · rw [hfderiv x]
    change 0 < (lam • Λ.toLinearMap) (Pi.single 0 1) 0
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    exact mul_pos hlam hΛ.2
  · intro x
    exact div_pos (mul_pos (sq_pos_of_pos hlam) (hΩ₂ (f x))) (hΩ₁ x)
  · intro x u v
    rw [hfderiv x]
    change Ω₂ (f x) * minkowskiInner (lam • Λ.toLinearMap u) (lam • Λ.toLinearMap v) =
      lam ^ 2 * Ω₂ (f x) / Ω₁ x * (Ω₁ x * minkowskiInner u v)
    rw [minkowskiInner_smul_left, minkowskiInner_smul_right, hΛ.1]
    have h1 : Ω₁ x ≠ 0 := (hΩ₁ x).ne'
    field_simp
  · intro h1 h2
    exact (contDiff_const.mul (h2.comp hsmooth)).div h1 fun x => (hΩ₁ x).ne'

theorem conformally_flat_witness_4d :
    let Ω : (Fin 4 → ℝ) → ℝ := fun x => 1 + ∑ i : Fin 4, (x i) ^ 2
    (∀ x, 0 < Ω x) ∧ ContDiff ℝ ∞ Ω ∧ Ω 0 ≠ Ω (Pi.single 0 1) := by
  intro Ω
  refine ⟨fun x => ?_, ?_, ?_⟩
  · have hnn : 0 ≤ ∑ i : Fin 4, (x i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  · exact contDiff_const.add
      (ContDiff.sum fun i _ =>
        ((ContinuousLinearMap.proj (R := ℝ) i : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff).pow 2)
  · simp [Ω, Fin.sum_univ_four]

end ConformallyFlatMalament

end PhysProof.Pregeometry.AlexandrovZeeman

namespace PhysProof.Pregeometry.AlexandrovZeeman
assert_no_sorry isHomeomorph_of_causal_bijection
assert_no_sorry isHomeomorph_of_chronological_bijection
assert_no_sorry alexandrov_zeeman_causal
assert_no_sorry alexandrov_zeeman_chronological
assert_no_sorry alexandrov_zeeman_4d
assert_no_sorry boost01_dilation_nonvacuous
assert_no_sorry exists_nonlinear_causal_chronological_bijection_2d
assert_no_sorry curvedChronological_conformallyFlat_iff
assert_no_sorry conformally_flat_malament_no_smoothness
assert_no_sorry conformally_flat_witness_4d
assert_pure_kernel isHomeomorph_of_causal_bijection
assert_pure_kernel isHomeomorph_of_chronological_bijection
assert_pure_kernel alexandrov_zeeman_causal
assert_pure_kernel alexandrov_zeeman_chronological
assert_pure_kernel alexandrov_zeeman_4d
assert_pure_kernel boost01_dilation_nonvacuous
assert_pure_kernel exists_nonlinear_causal_chronological_bijection_2d
assert_pure_kernel curvedChronological_conformallyFlat_iff
assert_pure_kernel conformally_flat_malament_no_smoothness
assert_pure_kernel conformally_flat_witness_4d
end PhysProof.Pregeometry.AlexandrovZeeman
