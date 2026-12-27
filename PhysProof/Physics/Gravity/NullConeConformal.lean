import PhysProof.Linter
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Null Cones Fix a Lorentzian Form up to Scale — A symmetric bilinear form that vanishes on the null vectors of a Lorentzian form is a multiple of it, and the multiple is positive when timelike vectors are respected. -/

namespace PhysProof

namespace NullCone

open Filter Topology

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def IsLorentzForm (g : LinearMap.BilinForm ℝ V) : Prop :=
  (∀ v w, g v w = g w v) ∧ ∃ t, g t t < 0 ∧ ∀ v, g t v = 0 → v ≠ 0 → 0 < g v v

theorem form_combination {g : LinearMap.BilinForm ℝ V} (hs : ∀ v w, g v w = g w v) (a b : ℝ)
    (v w : V) : g (a • v + b • w) (a • v + b • w) =
      a ^ 2 * g v v + 2 * (a * b) * g v w + b ^ 2 * g w w := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hs w v]
  ring

theorem exists_orthogonal_decomposition {g : LinearMap.BilinForm ℝ V} {t : V} (ht : g t t < 0)
    (v : V) : ∃ (a : ℝ) (s : V), v = a • t + s ∧ g t s = 0 := by
  refine ⟨g t v / g t t, v - (g t v / g t t) • t, by abel, ?_⟩
  rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ ht.ne, sub_self]

theorem form_ext {g h : LinearMap.BilinForm ℝ V} (hg : ∀ v w, g v w = g w v)
    (hh : ∀ v w, h v w = h w v) (hq : ∀ v, g v v = h v v) : g = h := by
  refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
  have h1 := hq (v + w)
  simp only [map_add, LinearMap.add_apply, hg w v, hh w v] at h1
  linarith [hq v, hq w]

theorem exists_eq_smul_of_null {g h : LinearMap.BilinForm ℝ V} (hg : IsLorentzForm g)
    (hh : ∀ v w, h v w = h w v) (hn : ∀ v, g v v = 0 → h v v = 0) : ∃ c : ℝ, h = c • g := by
  obtain ⟨hs, t, ht, hpos⟩ := hg
  have key : ∀ s, g t s = 0 → h t s = 0 ∧ h s s = h t t / g t t * g s s := by
    intro s hts
    rcases eq_or_ne s 0 with rfl | h0
    · simp
    have hss := hpos s hts h0
    have ha := Real.sq_sqrt hss.le
    have hb := Real.sq_sqrt (neg_nonneg.2 ht.le)
    have ha' := Real.sqrt_pos.2 hss
    have hb' := Real.sqrt_pos.2 (neg_pos.2 ht)
    generalize √(g s s) = α at ha ha'
    generalize √(-g t t) = β at hb hb'
    have e1 := hn (α • t + β • s) (by rw [form_combination hs, hts, ha, hb]; ring)
    have e2 := hn (α • t + (-β) • s) (by rw [form_combination hs, hts, ha, neg_sq, hb]; ring)
    rw [form_combination hh] at e1 e2
    rw [neg_sq] at e2
    have e3 : α * β * h t s = 0 := by linear_combination (e1 - e2) / 4
    refine ⟨(mul_eq_zero.1 e3).resolve_left (mul_pos ha' hb').ne', ?_⟩
    rw [ha, hb] at e1 e2
    have h3 := ht.ne
    field_simp
    linear_combination -(e1 + e2) / 2
  refine ⟨h t t / g t t, form_ext hh (fun v w => ?_) fun v => ?_⟩
  · simp [hs v w]
  · obtain ⟨a, s, rfl, hts⟩ := exists_orthogonal_decomposition ht v
    obtain ⟨k1, k2⟩ := key s hts
    have c1 := form_combination hh a 1 t s
    have c2 := form_combination hs a 1 t s
    rw [one_smul] at c1 c2
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, c1, c2, k1, k2, hts]
    have h3 := ht.ne
    field_simp
    ring

theorem null_iff_exists_eq_smul {g h : LinearMap.BilinForm ℝ V} (hg : IsLorentzForm g)
    (hh : ∀ v w, h v w = h w v) : (∀ v, g v v = 0 → h v v = 0) ↔ ∃ c : ℝ, h = c • g := by
  refine ⟨exists_eq_smul_of_null hg hh, ?_⟩
  rintro ⟨c, rfl⟩ v hv
  simp [hv]

theorem scale_pos_of_timelike {g h : LinearMap.BilinForm ℝ V} {c : ℝ} (hc : h = c • g) {t : V}
    (ht : g t t < 0) (ht' : h t t < 0) : 0 < c := by
  rw [hc, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul] at ht'
  exact pos_of_mul_neg_left ht' ht.le

theorem scale_unique {g : LinearMap.BilinForm ℝ V} (hg : IsLorentzForm g) {c d : ℝ}
    (h : c • g = d • g) : c = d := by
  obtain ⟨-, t, ht, -⟩ := hg
  have h1 := LinearMap.congr_fun (LinearMap.congr_fun h t) t
  simp only [LinearMap.smul_apply, smul_eq_mul] at h1
  exact mul_right_cancel₀ ht.ne h1

theorem IsLorentzForm.pos_of_orthogonal {g : LinearMap.BilinForm ℝ V} (hg : IsLorentzForm g)
    {u v : V} (hu : g u u < 0) (huv : g u v = 0) (hv : v ≠ 0) : 0 < g v v := by
  obtain ⟨hs, t, ht, hpos⟩ := hg
  have hnn : ∀ r, g t r = 0 → 0 ≤ g r r := fun r hr => by
    rcases eq_or_ne r 0 with rfl | h0
    · simp
    · exact (hpos r hr h0).le
  obtain ⟨a, s, rfl, hts⟩ := exists_orthogonal_decomposition ht u
  obtain ⟨b, r, rfl, htr⟩ := exists_orthogonal_decomposition ht v
  have cu := form_combination hs a 1 t s
  have cv := form_combination hs b 1 t r
  rw [one_smul] at cu cv
  rw [cu, hts] at hu
  rw [cv, htr]
  have huv' : a * b * g t t + g s r = 0 := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hs s t,
      hts, htr] at huv
    linear_combination huv
  have h1 := hnn s hts
  rcases eq_or_ne b 0 with rfl | hb
  · have : r ≠ 0 := by
      rintro rfl
      simp at hv
    have := hpos r htr this
    linarith
  have ha : a ≠ 0 := by
    rintro rfl
    linarith
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [map_zero, add_zero] at huv'
    exact mul_ne_zero (mul_ne_zero ha hb) ht.ne huv'
  have h2 := hpos r htr hr0
  have h3 := hnn (g r r • s + (-g s r) • r) (by simp [hts, htr])
  rw [form_combination hs] at h3
  have h4 : 0 ≤ g s s * g r r - g s r ^ 2 := by
    refine nonneg_of_mul_nonneg_right (a := g r r) ?_ h2
    linarith
  have h5 : g s r = -(a * b * g t t) := by linarith
  have h6 : g s s * g r r < -(a ^ 2 * g t t) * g r r :=
    mul_lt_mul_of_pos_right (by linarith) h2
  have h7 : 0 < -(a ^ 2 * g t t) * (b ^ 2 * g t t + g r r) := by
    rw [h5] at h4
    linarith
  have h9 : 0 < a ^ 2 := by positivity
  have h8 := (mul_pos_iff_of_pos_left (neg_pos.2 (mul_neg_of_pos_of_neg h9 ht))).1 h7
  linarith

theorem IsLorentzForm.neg_of_future {g : LinearMap.BilinForm ℝ V} (hg : IsLorentzForm g)
    {T u v : V} (hT : g T T < 0) (hu : g u u < 0) (hTu : g T u < 0) (hv : g v v ≤ 0)
    (hTv : g T v < 0) : g u v < 0 := by
  by_contra hc
  have hc := not_lt.1 hc
  have h1 : g (g u v • T + (-g T v) • u) v = 0 := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have h2 : g (g u v • T + (-g T v) • u) (g u v • T + (-g T v) • u) < 0 := by
    rw [form_combination hg.1]
    have a1 : g u v ^ 2 * g T T ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hT.le
    have a2 : 2 * (g u v * -g T v) * g T u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg two_pos.le (mul_nonneg hc (neg_pos.2 hTv).le)) hTu.le
    have a3 : (-g T v) ^ 2 * g u u < 0 := mul_neg_of_pos_of_neg (pow_pos (neg_pos.2 hTv) 2) hu
    linarith
  have h3 : v ≠ 0 := by
    rintro rfl
    simp at hTv
  exact absurd (hg.pos_of_orthogonal h2 h1 h3) (not_lt.2 hv)

theorem IsLorentzForm.causal_of_forall_future {g : LinearMap.BilinForm ℝ V}
    (hg : IsLorentzForm g) {T w : V} (hT : g T T < 0)
    (hw : ∀ u, g u u < 0 → g T u < 0 → g u w ≤ 0) : g w w ≤ 0 := by
  by_contra hc
  have hc := not_le.1 hc
  have h0 := hw T hT hT
  obtain ⟨l, s, rfl, hTs⟩ := exists_orthogonal_decomposition hT w
  have cw := form_combination hg.1 l 1 T s
  rw [one_smul] at cw
  rw [cw, hTs] at hc
  have hl : 0 ≤ l := by
    rw [map_add, map_smul, hTs, smul_eq_mul, add_zero] at h0
    exact nonneg_of_mul_nonpos_left h0 hT
  have hS : 0 < g s s := by nlinarith [mul_nonneg (sq_nonneg l) (neg_pos.2 hT).le]
  have hK := Real.sq_sqrt hS.le
  have hM := Real.sq_sqrt (neg_pos.2 hT).le
  have hK' := Real.sqrt_pos.2 hS
  have hM' := Real.sqrt_pos.2 (neg_pos.2 hT)
  generalize √(g s s) = K at hK hK'
  generalize √(-g T T) = M at hM hM'
  have hTT : g T T = -M ^ 2 := by linarith
  have hlt : l * M < K := by
    refine lt_of_pow_lt_pow_left₀ 2 hK'.le ?_
    rw [hTT, ← hK] at hc
    linarith
  have hlM := mul_nonneg hl hM'.le
  have h1 := hw ((2 * K ^ 2) • T + ((l * M + K) * M) • s) ?_ ?_
  · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hTs,
      hg.1 s T, hTT, ← hK] at h1
    have h2 : 0 < K ^ 2 * M * (K - l * M) := by
      have := sub_pos.2 hlt
      positivity
    linarith
  · rw [form_combination hg.1, hTs, hTT, ← hK]
    have h2 : 0 < K ^ 2 * M ^ 2 * ((K - l * M) * (3 * K + l * M)) := by
      have := sub_pos.2 hlt
      positivity
    linarith
  · rw [map_add, map_smul, map_smul, hTs, hTT, smul_eq_mul, smul_zero, add_zero]
    have : 0 < K ^ 2 * M ^ 2 := by positivity
    linarith

theorem tendsto_form_line (h : LinearMap.BilinForm ℝ V) (v e : V) (σ : ℝ) :
    Tendsto (fun x : ℝ => h (v + (x * σ) • e) (v + (x * σ) • e)) (𝓝[>] 0) (𝓝 (h v v)) := by
  have h1 : (fun x : ℝ => h (v + (x * σ) • e) (v + (x * σ) • e)) =
      fun x => h v v + (x * σ) * (h v e + h e v) + (x * σ) ^ 2 * h e e := by
    funext x
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [h1]
  have h2 : Continuous fun x : ℝ => h v v + (x * σ) * (h v e + h e v) + (x * σ) ^ 2 * h e e := by
    fun_prop
  have h3 := h2.tendsto 0
  simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h3
  exact h3.mono_left nhdsWithin_le_nhds

theorem null_of_timelike_causal {g h : LinearMap.BilinForm ℝ V} (hg : IsLorentzForm g)
    (h1 : ∀ v, g v v < 0 → h v v ≤ 0) (h2 : ∀ v, h v v < 0 → g v v ≤ 0) (v : V)
    (hv : g v v = 0) : h v v = 0 := by
  rcases eq_or_ne v 0 with rfl | h0
  · simp
  have hs := hg.1
  obtain ⟨t, ht, hpos⟩ := hg.2
  have hne : g t v ≠ 0 := fun h => (hpos v h h0).ne' hv
  have hexp : ∀ σ x : ℝ, g (v + (x * σ) • t) (v + (x * σ) • t) =
      x * (2 * σ * g t v + x * (σ ^ 2 * g t t)) := fun σ x => by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hs v t,
      hv]
    ring
  have hlim : ∀ σ : ℝ, Tendsto (fun x : ℝ => 2 * σ * g t v + x * (σ ^ 2 * g t t)) (𝓝[>] 0)
      (𝓝 (2 * σ * g t v)) := fun σ => by
    have h3 : Continuous fun x : ℝ => 2 * σ * g t v + x * (σ ^ 2 * g t t) := by fun_prop
    have h4 := h3.tendsto 0
    rw [zero_mul, add_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  have hsq : 0 < g t v ^ 2 := by positivity
  apply le_antisymm
  · refine le_of_tendsto (tendsto_form_line h v t (-g t v)) ?_
    filter_upwards [(hlim (-g t v)).eventually (gt_mem_nhds (show 2 * -g t v * g t v < 0 by
      linarith)), self_mem_nhdsWithin] with x hx hx0
    exact h1 _ (by rw [hexp]; exact mul_neg_of_pos_of_neg hx0 hx)
  · refine ge_of_tendsto (tendsto_form_line h v t (g t v)) ?_
    filter_upwards [(hlim (g t v)).eventually (lt_mem_nhds (show 0 < 2 * g t v * g t v by
      linarith)), self_mem_nhdsWithin] with x hx hx0
    by_contra hc
    have h5 := h2 _ (not_le.1 hc)
    rw [hexp] at h5
    exact absurd (mul_pos hx0 hx) (not_lt.2 h5)

theorem scale_pos_of_finrank [FiniteDimensional ℝ V] (hd : 3 ≤ Module.finrank ℝ V)
    {g h : LinearMap.BilinForm ℝ V} (hg : IsLorentzForm g) (hh : IsLorentzForm h) {c : ℝ}
    (hc : h = c • g) : 0 < c := by
  obtain ⟨-, t, ht, hpos⟩ := hg
  obtain ⟨-, r, hr, hpos'⟩ := hh
  obtain ⟨v, hv, h0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt
    (f := (g t).prod (h r)) (by rw [Module.finrank_prod, Module.finrank_self]; omega))
  have h1 := hpos v (congrArg Prod.fst (LinearMap.mem_ker.1 hv)) h0
  have h2 := hpos' v (congrArg Prod.snd (LinearMap.mem_ker.1 hv)) h0
  rw [hc, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul] at h2
  exact pos_of_mul_pos_left h2 h1.le

theorem exists_pos_scale_of_null [FiniteDimensional ℝ V] (hd : 3 ≤ Module.finrank ℝ V)
    {g h : LinearMap.BilinForm ℝ V} (hg : IsLorentzForm g) (hh : IsLorentzForm h) :
    (∀ v, g v v = 0 → h v v = 0) ↔ ∃ c : ℝ, 0 < c ∧ h = c • g := by
  rw [null_iff_exists_eq_smul hg hh.1]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, scale_pos_of_finrank hd hg hh hc, hc⟩, fun ⟨c, _, hc⟩ => ⟨c, hc⟩⟩

end NullCone

end PhysProof

assert_no_sorry PhysProof.NullCone.null_iff_exists_eq_smul
assert_no_sorry PhysProof.NullCone.exists_pos_scale_of_null
assert_no_sorry PhysProof.NullCone.null_of_timelike_causal
assert_pure_kernel PhysProof.NullCone.null_iff_exists_eq_smul
assert_pure_kernel PhysProof.NullCone.exists_pos_scale_of_null
assert_pure_kernel PhysProof.NullCone.null_of_timelike_causal
