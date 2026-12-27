import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.HauptvermutungMinkowskiDenseLimit
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Data.Set.Card
import Mathlib.Topology.Bases
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Dense Point Families in Minkowski Space, Order plus One Volume — In flat 4D the same causal order and the same volume, or assumed density, in one diamond fix the family up to a unique Poincaré map. The Hauptvermutung stays open. -/

namespace PhysProof

namespace LCQFT

open Filter Topology MeasureTheory

variable {ι : Type*} {x y : ι → MinkowskiSpace}

def causalDiamond (p q : MinkowskiSpace) : Set MinkowskiSpace :=
  {z | MinkowskiPrecedes p z ∧ MinkowskiPrecedes z q}

theorem volume_causalDiamond_lt_top (p q : MinkowskiSpace) : volume (causalDiamond p q) < ⊤ :=
  (isCompact_causal_diamond p q).measure_lt_top

theorem volume_causalDiamond_pos {p q : MinkowskiSpace} (h : MinkowskiChronological p q) :
    0 < volume (causalDiamond p q) := by
  have hU := (isOpen_chronological_future p).inter (isOpen_chronological_past q)
  exact (hU.measure_pos volume (exists_chronological_between h)).trans_le
    (measure_mono fun z hz => ⟨MinkowskiChronological.precedes hz.1,
      MinkowskiChronological.precedes hz.2⟩)

theorem IsCausalIso.image_causalDiamond {F : MinkowskiSpace ≃ MinkowskiSpace}
    (hF : IsCausalIso F) (p q : MinkowskiSpace) :
    F '' causalDiamond p q = causalDiamond (F p) (F q) := by
  ext z
  obtain ⟨z, rfl⟩ := F.surjective z
  rw [F.injective.mem_set_image]
  exact and_congr (hF p z).symm (hF z q).symm

theorem IsOrthochronousLorentz.abs_det {L : MinkowskiSpace →ₗ[ℝ] MinkowskiSpace}
    (hL : IsOrthochronousLorentz L) : |LinearMap.det L| = 1 := by
  have h1 : (LinearMap.toMatrix' L).transpose * minkowskiMetric * LinearMap.toMatrix' L =
      minkowskiMetric := by
    ext i j
    have h2 := hL.1 (Pi.single i 1) (Pi.single j 1)
    rw [lorentzInner_apply, lorentzInner_apply] at h2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, minkowskiMetric, Matrix.diagonal_apply,
      Fin.sum_univ_four, LinearMap.toMatrix'_apply]
    fin_cases i <;> fin_cases j <;> simp at h2 ⊢ <;> linarith
  have h2 := congrArg Matrix.det h1
  have h3 : minkowskiMetric.det * minkowskiMetric.det = 1 := by
    rw [← Matrix.det_mul, minkowskiMetric_sq_eq_one, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix'] at h2
  have h4 : LinearMap.det L ^ 2 = 1 := by
    linear_combination minkowskiMetric.det * h2 + (1 - LinearMap.det L ^ 2) * h3
  rw [← sq_abs] at h4
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 h4

theorem volume_causalDiamond_lorentz_dilation {F : MinkowskiSpace ≃ MinkowskiSpace}
    (hF : IsCausalIso F) {c : ℝ} (hc : 0 < c) {L : MinkowskiSpace →ₗ[ℝ] MinkowskiSpace}
    (hL : IsOrthochronousLorentz L) {a : MinkowskiSpace} (h : ∀ v, F v = c • L v + a)
    (p q : MinkowskiSpace) : volume (causalDiamond (F p) (F q)) =
      ENNReal.ofReal (c ^ 4) * volume (causalDiamond p q) := by
  have h1 : F '' causalDiamond p q =
      (fun v => v + -a) ⁻¹' ((c • L : MinkowskiSpace →ₗ[ℝ] MinkowskiSpace) ''
        causalDiamond p q) := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, by simp [h]⟩
    · rintro ⟨v, hv, hw⟩
      refine ⟨v, hv, ?_⟩
      have hw : c • L v = w + -a := hw
      rw [h, hw, neg_add_cancel_right]
  rw [← hF.image_causalDiamond, h1, measure_preimage_add_right, Measure.addHaar_image_linearMap,
    LinearMap.det_smul, abs_mul, hL.abs_det, mul_one, abs_of_pos (pow_pos hc _)]
  simp

def IsPoincareMap (F : MinkowskiSpace ≃ MinkowskiSpace) : Prop :=
  ∃ L : MinkowskiSpace →ₗ[ℝ] MinkowskiSpace, IsOrthochronousLorentz L ∧ ∃ a, ∀ v, F v = L v + a

theorem IsPoincareMap.isCausalIso {F : MinkowskiSpace ≃ MinkowskiSpace} (hF : IsPoincareMap F) :
    IsCausalIso F := by
  obtain ⟨L, hL, a, h⟩ := hF
  exact isCausalIso_of_lorentz one_pos hL fun v => by rw [h, one_smul]

theorem IsPoincareMap.lorentzInner_sub {F : MinkowskiSpace ≃ MinkowskiSpace}
    (hF : IsPoincareMap F) (v w : MinkowskiSpace) :
    lorentzInner (F v - F w) (F v - F w) = lorentzInner (v - w) (v - w) := by
  obtain ⟨L, hL, a, h⟩ := hF
  rw [h, h, add_sub_add_right_eq_sub, ← map_sub, hL.1]

theorem IsPoincareMap.volume_causalDiamond {F : MinkowskiSpace ≃ MinkowskiSpace}
    (hF : IsPoincareMap F) (p q : MinkowskiSpace) :
    volume (causalDiamond (F p) (F q)) = volume (causalDiamond p q) := by
  have hF' := hF.isCausalIso
  obtain ⟨L, hL, a, h⟩ := hF
  rw [volume_causalDiamond_lorentz_dilation hF' one_pos hL (a := a)
    (fun v => by rw [h, one_smul])]
  simp

theorem dense_same_order_unique_poincare_minkowski_of_diamond_volume (hx : DenseRange x)
    (hy : DenseRange y)
    (hxy : ∀ i j, MinkowskiPrecedes (x i) (x j) ↔ MinkowskiPrecedes (y i) (y j))
    {i j : ι} (hij : MinkowskiChronological (x i) (x j))
    (hvol : volume (causalDiamond (x i) (x j)) = volume (causalDiamond (y i) (y j))) :
    ∃! F : MinkowskiSpace ≃ MinkowskiSpace, IsPoincareMap F ∧ ∀ k, F (x k) = y k := by
  obtain ⟨F, ⟨hF, hFx⟩, huniq⟩ := dense_same_order_unique_causal_iso_minkowski hx hy hxy
  refine ⟨F, ⟨?_, hFx⟩, fun G hG => huniq G ⟨hG.1.isCausalIso, hG.2⟩⟩
  obtain ⟨c, hc, L, hL, a, h⟩ := (isCausalIso_iff F).1 hF
  have h1 := volume_causalDiamond_lorentz_dilation hF hc hL h (x i) (x j)
  rw [hFx, hFx, ← hvol] at h1
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_pos hc 4).le] at h2
  have h3 : 0 < (volume (causalDiamond (x i) (x j))).toReal :=
    ENNReal.toReal_pos (volume_causalDiamond_pos hij).ne' (volume_causalDiamond_lt_top _ _).ne
  have h4 : c ^ 4 = 1 := mul_right_cancel₀ h3.ne' (by rw [← h2, one_mul])
  have h5 : c = 1 := (pow_eq_one_iff_of_nonneg hc.le (by norm_num)).1 h4
  exact ⟨L, hL, a, fun v => by rw [h, h5, one_smul]⟩

noncomputable def diamondCount (x : ι → MinkowskiSpace) (S : Finset ι) (i j : ι) : ℕ :=
  {k | k ∈ S ∧ x k ∈ causalDiamond (x i) (x j)}.ncard

theorem diamondCount_eq_of_same_order
    (hxy : ∀ i j, MinkowskiPrecedes (x i) (x j) ↔ MinkowskiPrecedes (y i) (y j))
    (S : Finset ι) (i j : ι) : diamondCount x S i j = diamondCount y S i j := by
  simp only [diamondCount, causalDiamond, Set.mem_setOf_eq, hxy]

def HasDensityInDiamond (x : ι → MinkowskiSpace) (S : ℕ → Finset ι) (ρ : ℕ → ℝ) (i j : ι) : Prop :=
  Tendsto (fun N => (diamondCount x (S N) i j : ℝ) / ρ N) atTop
    (𝓝 (volume (causalDiamond (x i) (x j))).toReal)

theorem dense_same_order_unique_poincare_minkowski_of_diamond_density (hx : DenseRange x)
    (hy : DenseRange y)
    (hxy : ∀ i j, MinkowskiPrecedes (x i) (x j) ↔ MinkowskiPrecedes (y i) (y j))
    {S : ℕ → Finset ι} {ρ : ℕ → ℝ} {i j : ι} (hij : MinkowskiChronological (x i) (x j))
    (hdx : HasDensityInDiamond x S ρ i j) (hdy : HasDensityInDiamond y S ρ i j) :
    ∃! F : MinkowskiSpace ≃ MinkowskiSpace, IsPoincareMap F ∧ ∀ k, F (x k) = y k := by
  refine dense_same_order_unique_poincare_minkowski_of_diamond_volume hx hy hxy hij ?_
  unfold HasDensityInDiamond at hdx hdy
  simp only [← diamondCount_eq_of_same_order hxy] at hdy
  exact (ENNReal.toReal_eq_toReal_iff' (volume_causalDiamond_lt_top _ _).ne
    (volume_causalDiamond_lt_top _ _).ne).1 (tendsto_nhds_unique hdx hdy)

theorem exists_hasDensityInDiamond {x : ℕ → MinkowskiSpace} {i j : ℕ}
    (hij : MinkowskiChronological (x i) (x j)) :
    ∃ ρ : ℕ → ℝ, HasDensityInDiamond x Finset.range ρ i j := by
  have hv : 0 < (volume (causalDiamond (x i) (x j))).toReal :=
    ENNReal.toReal_pos (volume_causalDiamond_pos hij).ne' (volume_causalDiamond_lt_top _ _).ne
  refine ⟨fun N => (diamondCount x (Finset.range N) i j : ℝ) /
    (volume (causalDiamond (x i) (x j))).toReal, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop i] with N hN
  have hfin : {k | k ∈ Finset.range N ∧ x k ∈ causalDiamond (x i) (x j)}.Finite :=
    (Finset.range N).finite_toSet.subset fun _ hk => And.left hk
  have h1 : 0 < diamondCount x (Finset.range N) i j :=
    (Set.ncard_pos hfin).2 ⟨i, Finset.mem_range.2 hN, minkowskiPrecedes_refl _, hij.precedes⟩
  have h2 : (diamondCount x (Finset.range N) i j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h1.ne'
  field_simp

theorem exists_dense_limit_hypotheses : ∃ (x y : ℕ → MinkowskiSpace) (ρ : ℕ → ℝ) (i j : ℕ),
    DenseRange x ∧ DenseRange y ∧ x ≠ y ∧
      (∀ k l, MinkowskiPrecedes (x k) (x l) ↔ MinkowskiPrecedes (y k) (y l)) ∧
      MinkowskiChronological (x i) (x j) ∧
      HasDensityInDiamond x Finset.range ρ i j ∧ HasDensityInDiamond y Finset.range ρ i j := by
  let x : ℕ → MinkowskiSpace := TopologicalSpace.denseSeq MinkowskiSpace
  have hx : DenseRange x := TopologicalSpace.denseRange_denseSeq MinkowskiSpace
  let e : MinkowskiSpace := Pi.single 0 1
  let F : MinkowskiSpace ≃ MinkowskiSpace := Equiv.addRight e
  have hF : IsPoincareMap F :=
    ⟨LinearMap.id, ⟨fun _ _ => rfl, by simp⟩, e, fun _ => rfl⟩
  have hxy : ∀ k l, MinkowskiPrecedes (x k) (x l) ↔ MinkowskiPrecedes (F (x k)) (F (x l)) :=
    fun k l => (hF.isCausalIso _ _).symm
  obtain ⟨j, hj⟩ := hx.exists_mem_open (isOpen_chronological_future (x 0))
    ⟨_, chronological_add_time (x 0) one_pos⟩
  obtain ⟨ρ, hρ⟩ := exists_hasDensityInDiamond hj
  refine ⟨x, fun k => F (x k), ρ, 0, j, hx,
    F.surjective.denseRange.comp hx hF.isCausalIso.continuous, fun h => ?_, hxy, hj, hρ, ?_⟩
  · have := congrFun (congrFun h 0) 0
    simp [F, e] at this
  · unfold HasDensityInDiamond at hρ ⊢
    simp only [diamondCount_eq_of_same_order hxy, ← hF.volume_causalDiamond (x 0) (x j)] at hρ
    exact hρ

end LCQFT

end PhysProof

assert_no_sorry PhysProof.LCQFT.dense_same_order_unique_poincare_minkowski_of_diamond_volume
assert_no_sorry PhysProof.LCQFT.dense_same_order_unique_poincare_minkowski_of_diamond_density
assert_no_sorry PhysProof.LCQFT.exists_dense_limit_hypotheses
assert_pure_kernel PhysProof.LCQFT.dense_same_order_unique_poincare_minkowski_of_diamond_volume
assert_pure_kernel PhysProof.LCQFT.dense_same_order_unique_poincare_minkowski_of_diamond_density
assert_pure_kernel PhysProof.LCQFT.exists_dense_limit_hypotheses
