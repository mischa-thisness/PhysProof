import PhysProof.Linter
import PhysProof.Physics.QFT.Axioms.MinkowskiCausalRigidity
import Mathlib.Topology.Ultrafilter
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Causal Order of Dense Point Families in Minkowski Space — In flat 4D the same causal order fixes a dense family up to a unique Lorentz map, dilation and shift. It is no causal set, so the Hauptvermutung stays open. -/

namespace PhysProof

namespace LCQFT

open Filter Topology

variable {ι : Type*} {x y : ι → MinkowskiSpace}

theorem isClosed_minkowskiPrecedes :
    IsClosed {p : MinkowskiSpace × MinkowskiSpace | MinkowskiPrecedes p.1 p.2} := by
  have h1 : IsClosed {p : MinkowskiSpace × MinkowskiSpace | p.1 0 ≤ p.2 0} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have h2 : IsClosed {p : MinkowskiSpace × MinkowskiSpace |
      lorentzInner (p.2 - p.1) (p.2 - p.1) ≤ 0} := by
    simp only [lorentzInner_apply, Pi.sub_apply]
    exact isClosed_le (by fun_prop) (by fun_prop)
  exact h1.inter h2

theorem isClosed_causal_future (a : MinkowskiSpace) : IsClosed {z | MinkowskiPrecedes a z} :=
  isClosed_minkowskiPrecedes.preimage (Continuous.prodMk_right a)

theorem isClosed_causal_past (a : MinkowskiSpace) : IsClosed {z | MinkowskiPrecedes z a} :=
  isClosed_minkowskiPrecedes.preimage (Continuous.prodMk_left a)

theorem chronological_add_time (p : MinkowskiSpace) {s : ℝ} (hs : 0 < s) :
    MinkowskiChronological p (p + s • Pi.single 0 1) :=
  ⟨by simpa using hs, by simp [lorentzInner_apply]; positivity⟩

theorem chronological_sub_time (p : MinkowskiSpace) {s : ℝ} (hs : 0 < s) :
    MinkowskiChronological (p - s • Pi.single 0 1) p :=
  ⟨by simpa using hs, by simp [lorentzInner_apply]; positivity⟩

theorem MinkowskiChronological.precedes {p q : MinkowskiSpace} (h : MinkowskiChronological p q) :
    MinkowskiPrecedes p q := ⟨h.1.le, h.2.le⟩

theorem exists_chronological_between {p q : MinkowskiSpace} (h : MinkowskiChronological p q) :
    ∃ z, MinkowskiChronological p z ∧ MinkowskiChronological z q := by
  have key : ∀ s t : ℝ, s < t →
      MinkowskiChronological (rayPoint p q s) (rayPoint p q t) := fun s t hst => by
    refine ⟨?_, ?_⟩
    · have := mul_lt_mul_of_pos_right hst (sub_pos.2 h.1)
      simp only [rayPoint]
      linarith
    · rw [lorentzInner_rayPoint]
      exact mul_neg_of_pos_of_neg (pow_pos (sub_pos.2 hst) 2) h.2
  refine ⟨rayPoint p q (1 / 2), ?_, ?_⟩
  · simpa only [rayPoint_zero] using key 0 (1 / 2) (by norm_num)
  · simpa only [rayPoint_one] using key (1 / 2) 1 (by norm_num)

theorem exists_dense_between (hx : DenseRange x) {p q : MinkowskiSpace}
    (h : MinkowskiChronological p q) :
    ∃ k, MinkowskiChronological p (x k) ∧ MinkowskiChronological (x k) q :=
  hx.exists_mem_open ((isOpen_chronological_future p).inter (isOpen_chronological_past q))
    (exists_chronological_between h)

theorem precedes_of_dense_future (hx : DenseRange x) {a p : MinkowskiSpace}
    (h : ∀ j, MinkowskiChronological p (x j) → MinkowskiPrecedes a (x j)) :
    MinkowskiPrecedes a p := by
  rw [precedes_iff_chronological]
  intro z hz
  obtain ⟨k, h1, h2⟩ := exists_dense_between hx hz
  exact chronological_of_precedes_of_chronological (h k h1) h2

theorem precedes_of_dense_past (hx : DenseRange x) {a p : MinkowskiSpace}
    (h : ∀ j, MinkowskiChronological (x j) p → MinkowskiPrecedes (x j) a) :
    MinkowskiPrecedes p a := by
  have h1 : {z | MinkowskiChronological z p} ⊆ {z | MinkowskiPrecedes z a} := by
    refine (hx.open_subset_closure_inter (isOpen_chronological_past p)).trans
      (closure_minimal ?_ (isClosed_causal_past a))
    rintro _ ⟨hz, j, rfl⟩
    exact h j hz
  have hc : Continuous fun s : ℝ => p - s • (Pi.single 0 1 : MinkowskiSpace) := by fun_prop
  have h2 : Tendsto (fun s : ℝ => p - s • (Pi.single 0 1 : MinkowskiSpace)) (𝓝[>] 0) (𝓝 p) := by
    have := hc.tendsto 0
    simp only [zero_smul, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine (isClosed_causal_past a).mem_of_tendsto h2 ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact h1 (chronological_sub_time p hs)

theorem exists_dense_incomparable (hx : DenseRange x) {p q : MinkowskiSpace}
    (h : MinkowskiChronological p q) : ∃ k l,
      (MinkowskiPrecedes p (x k) ∧ MinkowskiPrecedes (x k) q) ∧
      (MinkowskiPrecedes p (x l) ∧ MinkowskiPrecedes (x l) q) ∧
      ¬ MinkowskiPrecedes (x k) (x l) ∧ ¬ MinkowskiPrecedes (x l) (x k) := by
  obtain ⟨m, hm1, hm2⟩ := exists_chronological_between h
  let U : Set MinkowskiSpace := {z | MinkowskiChronological p z} ∩ {z | MinkowskiChronological z q}
  have hU : IsOpen U := (isOpen_chronological_future p).inter (isOpen_chronological_past q)
  have hc : Continuous fun s : ℝ => m + s • (Pi.single 1 1 : MinkowskiSpace) := by fun_prop
  have h1 : ∀ᶠ s : ℝ in 𝓝[>] 0, m + s • (Pi.single 1 1 : MinkowskiSpace) ∈ U :=
    nhdsWithin_le_nhds (hc.continuousAt.eventually_mem
      (hU.mem_nhds (by simpa using ⟨hm1, hm2⟩)))
  obtain ⟨s, hsU, hs⟩ := (h1.and self_mem_nhdsWithin).exists
  have hs : 0 < s := hs
  let W : Set (MinkowskiSpace × MinkowskiSpace) :=
    (U ×ˢ U) ∩ ({w | MinkowskiPrecedes w.1 w.2}ᶜ ∩ {w | MinkowskiPrecedes w.2 w.1}ᶜ)
  have hW : IsOpen W := (hU.prod hU).inter (isClosed_minkowskiPrecedes.isOpen_compl.inter
    (isClosed_minkowskiPrecedes.preimage continuous_swap).isOpen_compl)
  have hne : W.Nonempty := by
    refine ⟨(m, m + s • Pi.single 1 1), ⟨⟨hm1, hm2⟩, hsU⟩, fun hp => ?_, fun hp => ?_⟩
    · have := abs_sub_le_of_minkowskiPrecedes hp 1
      simp at this
      exact hs.ne' this
    · have := abs_sub_le_of_minkowskiPrecedes hp 1
      simp at this
      exact hs.ne' this
  obtain ⟨⟨k, l⟩, ⟨hk, hl⟩, h2, h3⟩ := (hx.prodMap hx).exists_mem_open hW hne
  exact ⟨k, l, ⟨hk.1.precedes, hk.2.precedes⟩, ⟨hl.1.precedes, hl.2.precedes⟩, h2, h3⟩

theorem chronological_iff_dense_incomparable (hx : DenseRange x) (i j : ι) :
    MinkowskiChronological (x i) (x j) ↔ ∃ k l,
      (MinkowskiPrecedes (x i) (x k) ∧ MinkowskiPrecedes (x k) (x j)) ∧
      (MinkowskiPrecedes (x i) (x l) ∧ MinkowskiPrecedes (x l) (x j)) ∧
      ¬ MinkowskiPrecedes (x k) (x l) ∧ ¬ MinkowskiPrecedes (x l) (x k) := by
  refine ⟨exists_dense_incomparable hx, ?_⟩
  rintro ⟨k, l, ⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
  refine minkowskiChronological_iff.2 ⟨minkowskiPrecedes_trans h1 h2, fun he => ?_, fun hn => ?_⟩
  · have e1 := minkowskiPrecedes_antisymm h1 (he ▸ h2)
    have e2 := minkowskiPrecedes_antisymm h3 (he ▸ h4)
    exact h5 (e1 ▸ e2 ▸ minkowskiPrecedes_refl _)
  · exact (hn.2.2 _ _ h1 h2 h3 h4).elim h5 h6

theorem chronological_iff_of_same_order (hx : DenseRange x) (hy : DenseRange y)
    (hxy : ∀ i j, MinkowskiPrecedes (x i) (x j) ↔ MinkowskiPrecedes (y i) (y j)) (i j : ι) :
    MinkowskiChronological (x i) (x j) ↔ MinkowskiChronological (y i) (y j) := by
  rw [chronological_iff_dense_incomparable hx, chronological_iff_dense_incomparable hy]
  simp only [hxy]

theorem isCompact_causal_diamond (a b : MinkowskiSpace) :
    IsCompact {z | MinkowskiPrecedes a z ∧ MinkowskiPrecedes z b} := by
  refine Metric.isCompact_of_isClosed_isBounded
    ((isClosed_causal_future a).inter (isClosed_causal_past b)) ?_
  refine (Metric.isBounded_closedBall (x := a) (r := |b 0 - a 0|)).subset ?_
  rintro z ⟨h1, h2⟩
  rw [Metric.mem_closedBall, dist_pi_le_iff (abs_nonneg _)]
  intro i
  rw [Real.dist_eq]
  have h3 := abs_sub_le_of_minkowskiPrecedes h1 i
  have h4 := h2.1
  exact h3.trans ((by linarith : z 0 - a 0 ≤ b 0 - a 0).trans (le_abs_self _))

def SameDenseFuture (x y : ι → MinkowskiSpace) (p q : MinkowskiSpace) : Prop :=
  ∀ i, MinkowskiChronological p (x i) ↔ MinkowskiChronological q (y i)

theorem SameDenseFuture.symm {p q : MinkowskiSpace} (h : SameDenseFuture x y p q) :
    SameDenseFuture y x q p := fun i => (h i).symm

theorem SameDenseFuture.precedes (hy : DenseRange y) {p p' q q' : MinkowskiSpace}
    (h : SameDenseFuture x y p q) (h' : SameDenseFuture x y p' q')
    (hp : MinkowskiPrecedes p p') : MinkowskiPrecedes q q' :=
  precedes_of_dense_future hy fun j hj =>
    ((h j).1 (chronological_of_precedes_of_chronological hp ((h' j).2 hj))).precedes

theorem SameDenseFuture.unique (hy : DenseRange y) {p q q' : MinkowskiSpace}
    (h : SameDenseFuture x y p q) (h' : SameDenseFuture x y p q') : q = q' :=
  minkowskiPrecedes_antisymm (h.precedes hy h' (minkowskiPrecedes_refl p))
    (h'.precedes hy h (minkowskiPrecedes_refl p))

theorem exists_sameDenseFuture (hx : DenseRange x) (hy : DenseRange y)
    (hxy : ∀ i j, MinkowskiPrecedes (x i) (x j) ↔ MinkowskiPrecedes (y i) (y j))
    (p : MinkowskiSpace) : ∃ q, SameDenseFuture x y p q := by
  have hchr := chronological_iff_of_same_order hx hy hxy
  obtain ⟨a, -, ha⟩ := exists_dense_between hx (chronological_sub_time p one_pos)
  obtain ⟨b, hb, -⟩ := exists_dense_between hx (chronological_add_time p one_pos)
  have hne : (comap x (𝓝 p)).NeBot := by
    rw [comap_neBot_iff]
    intro t ht
    obtain ⟨i, hi⟩ := hx.exists_mem_open isOpen_interior ⟨p, mem_interior_iff_mem_nhds.2 ht⟩
    exact ⟨i, interior_subset hi⟩
  let U : Ultrafilter ι := Ultrafilter.of (comap x (𝓝 p))
  have hU : Tendsto x U (𝓝 p) := tendsto_comap.mono_left (Ultrafilter.of_le _)
  have hlow : ∀ i, MinkowskiChronological (x i) p → ∀ᶠ k in (U : Filter ι),
      MinkowskiPrecedes (y i) (y k) := fun i hi =>
    (hU.eventually ((isOpen_chronological_future (x i)).mem_nhds hi)).mono
      fun k hk => (hxy i k).1 (MinkowskiChronological.precedes hk)
  have hupp : ∀ i, MinkowskiChronological p (x i) → ∀ᶠ k in (U : Filter ι),
      MinkowskiPrecedes (y k) (y i) := fun i hi =>
    (hU.eventually ((isOpen_chronological_past (x i)).mem_nhds hi)).mono
      fun k hk => (hxy k i).1 (MinkowskiChronological.precedes hk)
  obtain ⟨q, -, hq⟩ := (isCompact_causal_diamond (y a) (y b)).ultrafilter_le_nhds (U.map y)
    (le_principal_iff.2 ((hlow a ha).and (hupp b hb)))
  have hq : Tendsto y U (𝓝 q) := hq
  have h1 : ∀ i, MinkowskiChronological (x i) p → MinkowskiPrecedes (y i) q := fun i hi =>
    (isClosed_causal_future (y i)).mem_of_tendsto hq (hlow i hi)
  have h2 : ∀ i, MinkowskiChronological p (x i) → MinkowskiPrecedes q (y i) := fun i hi =>
    (isClosed_causal_past (y i)).mem_of_tendsto hq (hupp i hi)
  refine ⟨q, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · obtain ⟨k, hk1, hk2⟩ := exists_dense_between hx hi
    exact chronological_of_precedes_of_chronological (h2 k hk1) ((hchr k i).1 hk2)
  · obtain ⟨k, hk1, hk2⟩ := exists_dense_between hy hi
    refine chronological_of_precedes_of_chronological ?_ ((hchr k i).2 hk2)
    exact precedes_of_dense_past hx fun j hj => ((hchr j k).2
      (chronological_of_precedes_of_chronological (h1 j hj) hk1)).precedes

theorem exists_causalIso_of_dense (hx : DenseRange x) (hy : DenseRange y)
    (hxy : ∀ i j, MinkowskiPrecedes (x i) (x j) ↔ MinkowskiPrecedes (y i) (y j)) :
    ∃ F : MinkowskiSpace ≃ MinkowskiSpace, IsCausalIso F ∧ ∀ i, F (x i) = y i := by
  choose f hf using exists_sameDenseFuture hx hy hxy
  choose g hg using exists_sameDenseFuture hy hx fun i j => (hxy i j).symm
  let F : MinkowskiSpace ≃ MinkowskiSpace :=
    { toFun := f
      invFun := g
      left_inv := fun p => (hg (f p)).unique hx (hf p).symm
      right_inv := fun q => (hf (g q)).unique hy (hg q).symm }
  exact ⟨F, fun p q => ⟨(hf p).symm.precedes hx (hf q).symm, (hf p).precedes hy (hf q)⟩,
    fun i => (hf (x i)).unique hy (chronological_iff_of_same_order hx hy hxy i)⟩

theorem dense_same_order_unique_causal_iso_minkowski (hx : DenseRange x) (hy : DenseRange y)
    (hxy : ∀ i j, MinkowskiPrecedes (x i) (x j) ↔ MinkowskiPrecedes (y i) (y j)) :
    ∃! F : MinkowskiSpace ≃ MinkowskiSpace, IsCausalIso F ∧ ∀ i, F (x i) = y i := by
  obtain ⟨F, hF, hFx⟩ := exists_causalIso_of_dense hx hy hxy
  refine ⟨F, ⟨hF, hFx⟩, fun G ⟨hG, hGx⟩ => DFunLike.coe_injective ?_⟩
  exact hx.equalizer hG.continuous hF.continuous (funext fun i => (hGx i).trans (hFx i).symm)

theorem dense_same_order_iff_lorentz_dilation_minkowski (hx : DenseRange x)
    (hy : DenseRange y) :
    (∀ i j, MinkowskiPrecedes (x i) (x j) ↔ MinkowskiPrecedes (y i) (y j)) ↔
      ∃ c : ℝ, 0 < c ∧ ∃ L : MinkowskiSpace →ₗ[ℝ] MinkowskiSpace,
        IsOrthochronousLorentz L ∧ ∃ a, ∀ i, y i = c • L (x i) + a := by
  constructor
  · intro hxy
    obtain ⟨F, hF, hFx⟩ := exists_causalIso_of_dense hx hy hxy
    obtain ⟨c, hc, L, hL, a, h⟩ := (isCausalIso_iff F).1 hF
    exact ⟨c, hc, L, hL, a, fun i => by rw [← hFx, h]⟩
  · rintro ⟨c, hc, L, hL, a, h⟩ i j
    have hinj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have h1 : ∀ w, lorentzInner v w = 0 := fun w => by
        rw [← hL.1, hv]; simp [lorentzInner_apply]
      funext k
      have h2 := h1 (Pi.single k 1)
      rw [lorentzInner_apply] at h2
      fin_cases k <;> simpa using h2
    let e : MinkowskiSpace ≃ MinkowskiSpace := Equiv.ofBijective (fun v => c • L v + a) <| by
      have hs := LinearMap.injective_iff_surjective.1 hinj
      refine ⟨fun v w hvw => hinj (smul_right_injective _ hc.ne' (add_right_cancel hvw)),
        fun w => ?_⟩
      obtain ⟨v, hv⟩ := hs (c⁻¹ • (w - a))
      exact ⟨v, by simp [hv, hc.ne']⟩
    have he : IsCausalIso e := isCausalIso_of_lorentz hc hL (a := a) fun _ => rfl
    have := he (x i) (x j)
    rw [h i, h j]
    exact this.symm

end LCQFT

end PhysProof

assert_no_sorry PhysProof.LCQFT.dense_same_order_unique_causal_iso_minkowski
assert_no_sorry PhysProof.LCQFT.dense_same_order_iff_lorentz_dilation_minkowski
assert_pure_kernel PhysProof.LCQFT.dense_same_order_unique_causal_iso_minkowski
assert_pure_kernel PhysProof.LCQFT.dense_same_order_iff_lorentz_dilation_minkowski
