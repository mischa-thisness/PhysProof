import PhysProof.Physics.QFT.LCQFTFreeScalar.ConformalRegion

/-! Isometric embeddings between conformally flat 1+1D regions: null-diagonal differential, covariance of the curved wave operator and of the curved volume, push-forward of test functions and pull-back of smooth functions. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace PhysProof.LCQFT.FreeScalar.Minkowski2

theorem conformal_linear_null_diag (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) {J : ℝ} (hJ : 0 < J)
    (hconf : ∀ v w : ℝ × ℝ, mink2Inner (L v) (L w) = J * mink2Inner v w)
    (hdet : 0 < L.det) (htime : 0 < (L (1, 0)).1) :
    ∃ a d : ℝ, 0 < a ∧ 0 < d ∧ a * d = J ∧ L.det = J ∧
      ∀ v, toNull (L v) = (a * (toNull v).1, d * (toNull v).2) := by
  let c : ℝ := (Real.sqrt J)⁻¹
  have hs : 0 < Real.sqrt J := Real.sqrt_pos.2 hJ
  have hc : 0 < c := inv_pos.2 hs
  have hcJ : c * c * J = 1 := by
    have h := Real.mul_self_sqrt hJ.le
    calc c * c * J = c * c * (Real.sqrt J * Real.sqrt J) := by rw [h]
      _ = (c * Real.sqrt J) * (c * Real.sqrt J) := by ring
      _ = 1 := by
        have h1 : c * Real.sqrt J = 1 := inv_mul_cancel₀ hs.ne'
        rw [h1, one_mul]
  have hiso' : ∀ v w : ℝ × ℝ, mink2Inner ((c • L) v) ((c • L) w) = mink2Inner v w := by
    intro v w
    have h1 : mink2Inner ((c • L) v) ((c • L) w) = c * c * mink2Inner (L v) (L w) := by
      change -((c * (L v).1) * (c * (L w).1)) + (c * (L v).2) * (c * (L w).2) =
        c * c * (-((L v).1 * (L w).1) + (L v).2 * (L w).2)
      ring
    rw [h1, hconf, ← mul_assoc, hcJ, one_mul]
  have hdet_smul : (c • L).det = c * c * L.det := by
    rw [det_prod_real, det_prod_real]
    change (c * (L (1, 0)).1) * (c * (L (0, 1)).2) - (c * (L (1, 0)).2) * (c * (L (0, 1)).1) = _
    ring
  have hdet' : 0 < (c • L).det := by rw [hdet_smul]; positivity
  have htime' : 0 < ((c • L) (1, 0)).1 := by
    change 0 < c * (L (1, 0)).1
    positivity
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := iso_linear_null_diag (c • L) hiso' hdet' htime'
  have e : ∀ q, toNull ((c • L) (fromNull q)) = c • toNull (L (fromNull q)) :=
    fun q => map_smul toNull c (L (fromNull q))
  set p := toNull (L (fromNull (1, 0)))
  set q := toNull (L (fromNull (0, 1)))
  have k1 : c * p.2 = 0 := by
    change (toNull ((c • L) (fromNull (1, 0)))).2 = 0 at h1
    rw [e] at h1
    exact h1
  have k2 : c * q.1 = 0 := by
    change (toNull ((c • L) (fromNull (0, 1)))).1 = 0 at h2
    rw [e] at h2
    exact h2
  have k3 : 0 < c * p.1 := by
    change 0 < (toNull ((c • L) (fromNull (1, 0)))).1 at h3
    rw [e] at h3
    exact h3
  have k4 : 0 < c * q.2 := by
    change 0 < (toNull ((c • L) (fromNull (0, 1)))).2 at h4
    rw [e] at h4
    exact h4
  have k5 : (c * p.1) * (c * q.2) = 1 := by
    change (toNull ((c • L) (fromNull (1, 0)))).1 * (toNull ((c • L) (fromNull (0, 1)))).2 = 1 at h5
    rw [e, e] at h5
    exact h5
  have hp2 : p.2 = 0 := (mul_eq_zero.1 k1).resolve_left hc.ne'
  have hq1 : q.1 = 0 := (mul_eq_zero.1 k2).resolve_left hc.ne'
  have hcc : c * c ≠ 0 := (mul_pos hc hc).ne'
  refine ⟨p.1, q.2, pos_of_mul_pos_of_pos_left k3 hc.le, pos_of_mul_pos_of_pos_left k4 hc.le,
    ?_, ?_, ?_⟩
  · refine mul_left_cancel₀ hcc ?_
    rw [hcJ, ← k5]
    ring
  · refine mul_left_cancel₀ hcc ?_
    rw [hcJ, ← hdet_smul, h6]
  · intro v
    have hv : v = (toNull v).1 • fromNull (1, 0) + (toNull v).2 • fromNull (0, 1) := by
      apply toNull.injective
      rw [map_add, map_smul, map_smul, toNull_fromNull, toNull_fromNull]
      ext <;> simp
    have hLv : toNull (L v) = (toNull v).1 • p + (toNull v).2 • q := by
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
    rw [hLv]
    ext
    · change (toNull v).1 * p.1 + (toNull v).2 * q.1 = p.1 * (toNull v).1
      rw [hq1]; ring
    · change (toNull v).1 * p.2 + (toNull v).2 * q.2 = q.2 * (toNull v).2
      rw [hp2]; ring

namespace ConformalIsoMorphism

variable {A B C : ConformalRegion}

def jac (ψ : ConformalIsoMorphism A B) (x : ℝ × ℝ) : ℝ :=
  A.factor x / B.factor (ψ.map x)

theorem jac_pos (ψ : ConformalIsoMorphism A B) {x : ℝ × ℝ} (hx : x ∈ A.region.carrier) :
    0 < ψ.jac x :=
  div_pos (A.factor_pos x hx) (B.factor_pos _ (ψ.mapsTo hx))

theorem jac_mul_factor (ψ : ConformalIsoMorphism A B) {x : ℝ × ℝ} (hx : x ∈ A.region.carrier) :
    ψ.jac x * B.factor (ψ.map x) = A.factor x :=
  div_mul_cancel₀ _ (B.factor_pos _ (ψ.mapsTo hx)).ne'

theorem fderiv_conformal (ψ : ConformalIsoMorphism A B) {x : ℝ × ℝ}
    (hx : x ∈ A.region.carrier) (v w : ℝ × ℝ) :
    mink2Inner (fderiv ℝ ψ.map x v) (fderiv ℝ ψ.map x w) = ψ.jac x * mink2Inner v w := by
  have h := ψ.isometric x hx v w
  have hB := (B.factor_pos _ (ψ.mapsTo hx)).ne'
  change B.factor (ψ.map x) * mink2Inner (fderiv ℝ ψ.map x v) (fderiv ℝ ψ.map x w) =
    A.factor x * mink2Inner v w at h
  refine mul_left_cancel₀ hB ?_
  rw [h, ← ψ.jac_mul_factor hx]
  ring

theorem fderiv_null_diag (ψ : ConformalIsoMorphism A B) {x : ℝ × ℝ}
    (hx : x ∈ A.region.carrier) :
    ∃ a d : ℝ, 0 < a ∧ 0 < d ∧ a * d = ψ.jac x ∧ (fderiv ℝ ψ.map x).det = ψ.jac x ∧
      ∀ v, toNull (fderiv ℝ ψ.map x v) = (a * (toNull v).1, d * (toNull v).2) :=
  conformal_linear_null_diag _ (ψ.jac_pos hx) (ψ.fderiv_conformal hx)
    (ψ.orientPreserving x hx) (ψ.timeOrientPreserving x hx)

theorem det_fderiv (ψ : ConformalIsoMorphism A B) {x : ℝ × ℝ} (hx : x ∈ A.region.carrier) :
    (fderiv ℝ ψ.map x).det = ψ.jac x := by
  obtain ⟨-, -, -, -, -, h, -⟩ := ψ.fderiv_null_diag hx
  exact h

theorem factor_eq_factor_mul_det (ψ : ConformalIsoMorphism A B) {x : ℝ × ℝ}
    (hx : x ∈ A.region.carrier) :
    A.factor x = B.factor (ψ.map x) * (fderiv ℝ ψ.map x).det := by
  rw [ψ.det_fderiv hx, mul_comm, ψ.jac_mul_factor hx]

theorem contDiffAt_map (ψ : ConformalIsoMorphism A B) {x : ℝ × ℝ}
    (hx : x ∈ A.region.carrier) : ContDiffAt ℝ ∞ ψ.map x :=
  ψ.contDiffOn.contDiffAt (A.region.isOpen.mem_nhds hx)

theorem differentiableAt_map (ψ : ConformalIsoMorphism A B) {x : ℝ × ℝ}
    (hx : x ∈ A.region.carrier) : DifferentiableAt ℝ ψ.map x :=
  (ψ.contDiffAt_map hx).differentiableAt (by simp)

def fderivEquiv (ψ : ConformalIsoMorphism A B) {x : ℝ × ℝ} (hx : x ∈ A.region.carrier) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  (fderiv ℝ ψ.map x).toContinuousLinearEquivOfDetNeZero (ψ.orientPreserving x hx).ne'

theorem hasFDerivAt_fderivEquiv (ψ : ConformalIsoMorphism A B) {x : ℝ × ℝ}
    (hx : x ∈ A.region.carrier) :
    HasFDerivAt ψ.map (ψ.fderivEquiv hx : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) x := by
  rw [fderivEquiv, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
  exact (ψ.differentiableAt_map hx).hasFDerivAt

theorem hasStrictFDerivAt_fderivEquiv (ψ : ConformalIsoMorphism A B) {x : ℝ × ℝ}
    (hx : x ∈ A.region.carrier) :
    HasStrictFDerivAt ψ.map (ψ.fderivEquiv hx : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) x :=
  (ψ.contDiffAt_map hx).hasStrictFDerivAt' (ψ.hasFDerivAt_fderivEquiv hx) (by simp)

theorem image_mem_nhds (ψ : ConformalIsoMorphism A B) {x : ℝ × ℝ}
    (hx : x ∈ A.region.carrier) {s : Set (ℝ × ℝ)} (hs : s ∈ 𝓝 x) :
    ψ.map '' s ∈ 𝓝 (ψ.map x) := by
  rw [← (ψ.hasStrictFDerivAt_fderivEquiv hx).map_nhds_eq_of_equiv]
  exact Filter.image_mem_map hs

theorem isOpen_image_of_subset (ψ : ConformalIsoMorphism A B) {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hOA : O ⊆ A.region.carrier) : IsOpen (ψ.map '' O) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  exact ψ.image_mem_nhds (hOA hx) (hO.mem_nhds hx)

theorem isOpen_image (ψ : ConformalIsoMorphism A B) : IsOpen (ψ.map '' A.region.carrier) :=
  ψ.isOpen_image_of_subset A.region.isOpen Subset.rfl

theorem invFunOn_map (ψ : ConformalIsoMorphism A B) {x : ℝ × ℝ} (hx : x ∈ A.region.carrier) :
    Function.invFunOn ψ.map A.region.carrier (ψ.map x) = x :=
  ψ.injOn (Function.invFunOn_mem ⟨x, hx, rfl⟩) hx (Function.invFunOn_eq ⟨x, hx, rfl⟩)

theorem contDiffOn_invFun (ψ : ConformalIsoMorphism A B) :
    ContDiffOn ℝ ∞ (Function.invFunOn ψ.map A.region.carrier) (ψ.map '' A.region.carrier) := by
  rintro _ ⟨x, hx, rfl⟩
  have hcd := ψ.contDiffAt_map hx
  have hf' := ψ.hasFDerivAt_fderivEquiv hx
  have hstr := hcd.hasStrictFDerivAt' hf' (by simp)
  have hloc_cd : ContDiffAt ℝ ∞ (hcd.localInverse hf' (by simp)) (ψ.map x) :=
    hcd.to_localInverse hf' (by simp)
  have hev : Function.invFunOn ψ.map A.region.carrier =ᶠ[𝓝 (ψ.map x)]
      hcd.localInverse hf' (by simp) := by
    refine hstr.localInverse_unique ?_
    filter_upwards [A.region.isOpen.mem_nhds hx] with z hz
    exact ψ.invFunOn_map hz
  exact (hloc_cd.congr_of_eventuallyEq hev).contDiffWithinAt

def toLocMorphism (ψ : ConformalIsoMorphism A B) :
    LocMorphism A.region.toGlobHypSpacetime B.region.toGlobHypSpacetime where
  map x := ⟨ψ.map x.val, ψ.mapsTo x.property⟩
  isOpenEmbedding := by
    have hcont : Continuous (fun x : A.region.carrier =>
        (⟨ψ.map x.val, ψ.mapsTo x.property⟩ : B.region.carrier)) :=
      (ψ.contDiffOn.continuousOn.comp_continuous continuous_subtypeVal
        fun x => x.property).subtype_mk _
    have hinj : Function.Injective (fun x : A.region.carrier =>
        (⟨ψ.map x.val, ψ.mapsTo x.property⟩ : B.region.carrier)) :=
      fun x y h => Subtype.ext (ψ.injOn x.property y.property (congrArg Subtype.val h))
    have hopen : IsOpenMap (fun x : A.region.carrier =>
        (⟨ψ.map x.val, ψ.mapsTo x.property⟩ : B.region.carrier)) := by
      intro O hO
      have hO' : IsOpen (Subtype.val '' O) := A.region.isOpen.isOpenMap_subtypeVal O hO
      have him_open : IsOpen (ψ.map '' (Subtype.val '' O)) :=
        ψ.isOpen_image_of_subset hO' (by rintro _ ⟨x, -, rfl⟩; exact x.property)
      have heq : (fun x : A.region.carrier =>
          (⟨ψ.map x.val, ψ.mapsTo x.property⟩ : B.region.carrier)) '' O =
          Subtype.val ⁻¹' (ψ.map '' (Subtype.val '' O)) := by
        ext y
        constructor
        · rintro ⟨x, hxO, rfl⟩
          exact ⟨x.val, ⟨x, hxO, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨x, hxO, rfl⟩, hy⟩
          exact ⟨x, hxO, Subtype.ext hy⟩
      rw [heq]
      exact him_open.preimage continuous_subtypeVal
    exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen
  causallyConvex x y z hxz hzy := by
    obtain ⟨w, hwU, hwz⟩ :=
      ψ.causallyConvex x.val x.property y.val y.property z.val z.property hxz hzy
    exact ⟨⟨w, hwU⟩, Subtype.ext hwz⟩
  preservesCausalOrder x y := ψ.preservesCausalOrder x.val x.property y.val y.property

def id (A : ConformalRegion) : ConformalIsoMorphism A A where
  map := _root_.id
  mapsTo _ hx := hx
  contDiffOn := contDiffOn_id
  injOn := injOn_id _
  isometric _ _ _ _ := by simp [fderiv_id]
  orientPreserving _ _ := by
    rw [fderiv_id, det_prod_real]
    norm_num
  timeOrientPreserving _ _ := by simp [fderiv_id]
  causallyConvex _ _ _ _ z hz _ _ := ⟨z, hz, rfl⟩
  preservesCausalOrder _ _ _ _ := Iff.rfl

def comp (ψ₂ : ConformalIsoMorphism B C) (ψ₁ : ConformalIsoMorphism A B) :
    ConformalIsoMorphism A C where
  map := ψ₂.map ∘ ψ₁.map
  mapsTo := ψ₂.mapsTo.comp ψ₁.mapsTo
  contDiffOn := ψ₂.contDiffOn.comp ψ₁.contDiffOn ψ₁.mapsTo
  injOn := ψ₂.injOn.comp ψ₁.injOn ψ₁.mapsTo
  isometric x hx v w := by
    rw [fderiv_comp x (ψ₂.differentiableAt_map (ψ₁.mapsTo hx)) (ψ₁.differentiableAt_map hx),
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
      ψ₂.isometric _ (ψ₁.mapsTo hx), ψ₁.isometric x hx]
  orientPreserving x hx := by
    rw [fderiv_comp x (ψ₂.differentiableAt_map (ψ₁.mapsTo hx)) (ψ₁.differentiableAt_map hx),
      det_comp_prod_real]
    exact mul_pos (ψ₂.orientPreserving _ (ψ₁.mapsTo hx)) (ψ₁.orientPreserving x hx)
  timeOrientPreserving x hx := by
    rw [fderiv_comp x (ψ₂.differentiableAt_map (ψ₁.mapsTo hx)) (ψ₁.differentiableAt_map hx),
      ContinuousLinearMap.comp_apply]
    obtain ⟨a₁, d₁, ha₁, hd₁, -, -, h₁⟩ := ψ₁.fderiv_null_diag hx
    obtain ⟨a₂, d₂, ha₂, hd₂, -, -, h₂⟩ := ψ₂.fderiv_null_diag (ψ₁.mapsTo hx)
    set w := fderiv ℝ ψ₂.map (ψ₁.map x) (fderiv ℝ ψ₁.map x (1, 0))
    have hw : toNull w = (a₂ * (a₁ * 1), d₂ * (d₁ * 1)) := by
      rw [h₂, h₁]
      ext <;> simp
    have h1 : w.1 + w.2 = a₂ * (a₁ * 1) := congrArg Prod.fst hw
    have h2 : w.1 - w.2 = d₂ * (d₁ * 1) := congrArg Prod.snd hw
    have hp1 : 0 < a₂ * (a₁ * 1) := by positivity
    have hp2 : 0 < d₂ * (d₁ * 1) := by positivity
    linarith
  causallyConvex x hx y hy z hz hxz hzy := by
    obtain ⟨w, hwV, hwz⟩ := ψ₂.causallyConvex (ψ₁.map x) (ψ₁.mapsTo hx) (ψ₁.map y) (ψ₁.mapsTo hy)
      z hz hxz hzy
    subst hwz
    obtain ⟨u, huU, huw⟩ := ψ₁.causallyConvex x hx y hy w hwV
      ((ψ₂.preservesCausalOrder _ (ψ₁.mapsTo hx) _ hwV).1 hxz)
      ((ψ₂.preservesCausalOrder _ hwV _ (ψ₁.mapsTo hy)).1 hzy)
    exact ⟨u, huU, by simp [huw]⟩
  preservesCausalOrder x hx y hy :=
    (ψ₂.preservesCausalOrder _ (ψ₁.mapsTo hx) _ (ψ₁.mapsTo hy)).trans
      (ψ₁.preservesCausalOrder x hx y hy)

theorem box2_comp (ψ : ConformalIsoMorphism A B) {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ u B.region.carrier) {x : ℝ × ℝ} (hx : x ∈ A.region.carrier) :
    box2 (u ∘ ψ.map) x = ψ.jac x * box2 u (ψ.map x) := by
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun q => toNull (ψ.map (fromNull q))
  have hΨ_sm : ContDiffOn ℝ ∞ Ψ (toNull '' A.region.carrier) :=
    toNull.contDiff.contDiffOn.comp
      (ψ.contDiffOn.comp fromNull.contDiff.contDiffOn (by
        rintro _ ⟨y, hy, rfl⟩; simpa using hy)) (mapsTo_univ _ _)
  have hmaps : MapsTo Ψ (toNull '' A.region.carrier) (toNull '' B.region.carrier) := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨ψ.map y, ψ.mapsTo hy, ?_⟩
    change toNull (ψ.map y) = toNull (ψ.map (fromNull (toNull y)))
    rw [fromNull_toNull]
  have hΨ_fderiv : ∀ y ∈ A.region.carrier, HasFDerivAt Ψ
      (toNull.toContinuousLinearMap.comp
        ((fderiv ℝ ψ.map y).comp fromNull.toContinuousLinearMap)) (toNull y) := by
    intro y hy
    have hdψ : HasFDerivAt ψ.map (fderiv ℝ ψ.map y) (fromNull (toNull y)) := by
      rw [fromNull_toNull]
      exact (ψ.differentiableAt_map hy).hasFDerivAt
    have hinner : HasFDerivAt (fun q => ψ.map (fromNull q))
        ((fderiv ℝ ψ.map y).comp fromNull.toContinuousLinearMap) (toNull y) :=
      hdψ.comp (toNull y) fromNull.hasFDerivAt
    exact toNull.hasFDerivAt.comp (toNull y) hinner
  have hdiag : ∀ q ∈ toNull '' A.region.carrier,
      dSecond (fun r => (Ψ r).1) q = 0 ∧ dFirst (fun r => (Ψ r).2) q = 0 := by
    rintro _ ⟨y, hy, rfl⟩
    have hdΨ := hΨ_fderiv y hy
    obtain ⟨a, d, -, -, -, -, hform⟩ := ψ.fderiv_null_diag hy
    have h1 : dSecond (fun r => (Ψ r).1) (toNull y) =
        (toNull (fderiv ℝ ψ.map y (fromNull (0, 1)))).1 := by
      have hc := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp (toNull y) hdΨ).fderiv
      change fderiv ℝ ((ContinuousLinearMap.fst ℝ ℝ ℝ) ∘ Ψ) (toNull y) (0, 1) = _
      rw [hc]; rfl
    have h2 : dFirst (fun r => (Ψ r).2) (toNull y) =
        (toNull (fderiv ℝ ψ.map y (fromNull (1, 0)))).2 := by
      have hc := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp (toNull y) hdΨ).fderiv
      change fderiv ℝ ((ContinuousLinearMap.snd ℝ ℝ ℝ) ∘ Ψ) (toNull y) (1, 0) = _
      rw [hc]; rfl
    rw [h1, h2, hform, hform, toNull_fromNull, toNull_fromNull]
    exact ⟨mul_zero _, mul_zero _⟩
  have h := box2_comp_of_nullDiag A.region.isOpen B.region.isOpen hmaps hΨ_sm hdiag hu
    (fun y _ => by
      change (u ∘ ψ.map) y = u (fromNull (toNull (ψ.map (fromNull (toNull y)))))
      rw [fromNull_toNull, fromNull_toNull]; rfl) hx
  have hdet1 : (fderiv ℝ Ψ (toNull x)).det = ψ.jac x := by
    rw [(hΨ_fderiv x hx).fderiv, det_comp_prod_real, det_comp_prod_real, ψ.det_fderiv hx,
      det_toNull, det_fromNull]
    ring
  rw [hdet1] at h
  change box2 (u ∘ ψ.map) x =
    ψ.jac x * box2 u (fromNull (toNull (ψ.map (fromNull (toNull x))))) at h
  rwa [fromNull_toNull, fromNull_toNull] at h

theorem box_comp (ψ : ConformalIsoMorphism A B) {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ u B.region.carrier) {x : ℝ × ℝ} (hx : x ∈ A.region.carrier) :
    A.box (u ∘ ψ.map) x = B.box u (ψ.map x) := by
  have hA := (A.factor_pos x hx).ne'
  have hB := (B.factor_pos _ (ψ.mapsTo hx)).ne'
  change (A.factor x)⁻¹ * box2 (u ∘ ψ.map) x = (B.factor (ψ.map x))⁻¹ * box2 u (ψ.map x)
  rw [ψ.box2_comp hu hx, jac]
  field_simp

def pullSmooth (ψ : ConformalIsoMorphism A B) :
    regionSmoothSubmodule B.region →ₗ[ℝ] regionSmoothSubmodule A.region where
  toFun u :=
    ⟨fun x => u.val ⟨ψ.map x.val, ψ.mapsTo x.property⟩, by
      change ContDiffOn ℝ ∞ (extendZero A.region
        (fun x => u.val ⟨ψ.map x.val, ψ.mapsTo x.property⟩)) A.region.carrier
      refine ((smooth_contDiffOn u).comp ψ.contDiffOn ψ.mapsTo).congr fun x hx => ?_
      rw [extendZero_val A.region _ ⟨x, hx⟩, Function.comp_apply,
        extendZero_val B.region _ ⟨ψ.map x, ψ.mapsTo hx⟩]⟩
  map_add' _ _ := Subtype.ext (funext fun _ => rfl)
  map_smul' _ _ := Subtype.ext (funext fun _ => rfl)

theorem pullSmooth_apply (ψ : ConformalIsoMorphism A B) (u : regionSmoothSubmodule B.region)
    (x : A.region.carrier) :
    (ψ.pullSmooth u).val x = u.val ⟨ψ.map x.val, ψ.mapsTo x.property⟩ := rfl

theorem extendZero_pullSmooth (ψ : ConformalIsoMorphism A B)
    (u : regionSmoothSubmodule B.region) {x : ℝ × ℝ} (hx : x ∈ A.region.carrier) :
    extendZero A.region (ψ.pullSmooth u).val x = extendZero B.region u.val (ψ.map x) := by
  rw [extendZero_val A.region _ ⟨x, hx⟩, extendZero_val B.region _ ⟨ψ.map x, ψ.mapsTo hx⟩]
  rfl

theorem box2_pullSmooth (ψ : ConformalIsoMorphism A B)
    (u : regionSmoothSubmodule B.region) {x : ℝ × ℝ} (hx : x ∈ A.region.carrier) :
    box2 (extendZero A.region (ψ.pullSmooth u).val) x =
      ψ.jac x * box2 (extendZero B.region u.val) (ψ.map x) := by
  rw [box2_local A.region.isOpen (ψ := extendZero B.region u.val ∘ ψ.map)
    (fun z hz => ψ.extendZero_pullSmooth u hz) x hx]
  exact ψ.box2_comp (smooth_contDiffOn u) hx

theorem box_pullSmooth (ψ : ConformalIsoMorphism A B)
    (u : regionSmoothSubmodule B.region) {x : ℝ × ℝ} (hx : x ∈ A.region.carrier) :
    A.box (extendZero A.region (ψ.pullSmooth u).val) x =
      B.box (extendZero B.region u.val) (ψ.map x) := by
  have hA := (A.factor_pos x hx).ne'
  have hB := (B.factor_pos _ (ψ.mapsTo hx)).ne'
  change (A.factor x)⁻¹ * _ = (B.factor (ψ.map x))⁻¹ * _
  rw [ψ.box2_pullSmooth u hx, jac]
  field_simp

def pushFun (ψ : ConformalIsoMorphism A B) (f : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ :=
  @ite _ (y ∈ ψ.map '' A.region.carrier) (Classical.propDecidable _)
    (f (Function.invFunOn ψ.map A.region.carrier y)) 0

theorem pushFun_map (ψ : ConformalIsoMorphism A B) (f : ℝ × ℝ → ℝ) {x : ℝ × ℝ}
    (hx : x ∈ A.region.carrier) : ψ.pushFun f (ψ.map x) = f x := by
  rw [pushFun, if_pos ⟨x, hx, rfl⟩, ψ.invFunOn_map hx]

theorem pushFun_notMem (ψ : ConformalIsoMorphism A B) (f : ℝ × ℝ → ℝ) {y : ℝ × ℝ}
    (hy : y ∉ ψ.map '' A.region.carrier) : ψ.pushFun f y = 0 := by
  rw [pushFun, if_neg hy]

theorem isCompact_image_tsupport (ψ : ConformalIsoMorphism A B)
    (f : regionTestSubmodule A.region) : IsCompact (ψ.map '' tsupport f.val) :=
  (test_hasCompactSupport f).image_of_continuousOn
    (ψ.contDiffOn.continuousOn.mono (test_tsupport f))

theorem tsupport_pushFun (ψ : ConformalIsoMorphism A B) (f : regionTestSubmodule A.region) :
    tsupport (ψ.pushFun f.val) ⊆ ψ.map '' tsupport f.val := by
  refine closure_minimal (fun y hy => ?_) (ψ.isCompact_image_tsupport f).isClosed
  by_cases hyim : y ∈ ψ.map '' A.region.carrier
  · obtain ⟨x, hxU, rfl⟩ := hyim
    refine ⟨x, subset_tsupport f.val fun hf0 => hy ?_, rfl⟩
    rw [ψ.pushFun_map _ hxU, hf0]
  · exact (hy (ψ.pushFun_notMem _ hyim)).elim

theorem contDiff_pushFun (ψ : ConformalIsoMorphism A B) (f : regionTestSubmodule A.region) :
    ContDiff ℝ ∞ (ψ.pushFun f.val) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hyim : y ∈ ψ.map '' A.region.carrier
  · have hev : ψ.pushFun f.val =ᶠ[𝓝 y]
        fun z => f.val (Function.invFunOn ψ.map A.region.carrier z) := by
      filter_upwards [ψ.isOpen_image.mem_nhds hyim] with z hz
      rw [pushFun, if_pos hz]
    exact ((test_contDiff f).contDiffAt.comp y
      (ψ.contDiffOn_invFun.contDiffAt (ψ.isOpen_image.mem_nhds hyim))).congr_of_eventuallyEq hev
  · have hyK : y ∉ ψ.map '' tsupport f.val :=
      fun h => hyim (image_mono (test_tsupport f) h)
    refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [(ψ.isCompact_image_tsupport f).isClosed.isOpen_compl.mem_nhds hyK] with z hz
    exact image_eq_zero_of_notMem_tsupport fun h => hz (ψ.tsupport_pushFun f h)

def pushTest (ψ : ConformalIsoMorphism A B) :
    regionTestSubmodule A.region →ₗ[ℝ] regionTestSubmodule B.region where
  toFun f := mkTest B.region (ψ.pushFun f.val) (ψ.contDiff_pushFun f)
    ((ψ.isCompact_image_tsupport f).of_isClosed_subset isClosed_closure (ψ.tsupport_pushFun f))
    ((ψ.tsupport_pushFun f).trans
      ((image_mono (test_tsupport f)).trans (image_subset_iff.2 ψ.mapsTo)))
  map_add' f g := by
    apply Subtype.ext
    funext y
    change ψ.pushFun (f.val + g.val) y = ψ.pushFun f.val y + ψ.pushFun g.val y
    by_cases hy : y ∈ ψ.map '' A.region.carrier
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [ψ.pushFun_map _ hx, ψ.pushFun_map _ hx, ψ.pushFun_map _ hx, Pi.add_apply]
    · rw [ψ.pushFun_notMem _ hy, ψ.pushFun_notMem _ hy, ψ.pushFun_notMem _ hy, add_zero]
  map_smul' c f := by
    apply Subtype.ext
    funext y
    change ψ.pushFun (c • f.val) y = c * ψ.pushFun f.val y
    by_cases hy : y ∈ ψ.map '' A.region.carrier
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [ψ.pushFun_map _ hx, ψ.pushFun_map _ hx, Pi.smul_apply, smul_eq_mul]
    · rw [ψ.pushFun_notMem _ hy, ψ.pushFun_notMem _ hy, mul_zero]

theorem pushTest_val (ψ : ConformalIsoMorphism A B) (f : regionTestSubmodule A.region) :
    (ψ.pushTest f).val = ψ.pushFun f.val := rfl

theorem pushTest_map (ψ : ConformalIsoMorphism A B) (f : regionTestSubmodule A.region)
    {x : ℝ × ℝ} (hx : x ∈ A.region.carrier) : (ψ.pushTest f).val (ψ.map x) = f.val x :=
  ψ.pushFun_map _ hx

theorem pushTest_notMem (ψ : ConformalIsoMorphism A B) (f : regionTestSubmodule A.region)
    {y : ℝ × ℝ} (hy : y ∉ ψ.map '' A.region.carrier) : (ψ.pushTest f).val y = 0 :=
  ψ.pushFun_notMem _ hy

theorem tsupport_pushTest_restrict (ψ : ConformalIsoMorphism A B)
    (f : regionTestSubmodule A.region) :
    tsupport (fun z : B.region.carrier => (ψ.pushTest f).val z.val) ⊆
      ψ.toLocMorphism.map '' tsupport (fun z : A.region.carrier => f.val z.val) := by
  intro y hy
  have h1 : y.val ∈ tsupport (ψ.pushTest f).val := by
    rw [← tsupport_restrict_val_eq B.region (ψ.pushTest f).val (test_tsupport _)]
    exact ⟨y, hy, rfl⟩
  obtain ⟨x, hx, hxy⟩ := ψ.tsupport_pushFun f h1
  rw [← tsupport_restrict_val_eq A.region f.val (test_tsupport f)] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  exact ⟨z, hz, Subtype.ext hxy⟩

theorem integral_pushTest (ψ : ConformalIsoMorphism A B) (f : regionTestSubmodule A.region)
    (u : regionSmoothSubmodule B.region) :
    ∫ y : ℝ × ℝ, (B.factor y * (ψ.pushTest f).val y) * extendZero B.region u.val y =
      ∫ x : ℝ × ℝ, (A.factor x * f.val x) *
        extendZero A.region (ψ.pullSmooth u).val x := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := volume_prod_real_isAddHaarMeasure
  have hL : (∫ y : ℝ × ℝ, (B.factor y * (ψ.pushTest f).val y) * extendZero B.region u.val y) =
      ∫ y in ψ.map '' A.region.carrier,
        (B.factor y * (ψ.pushTest f).val y) * extendZero B.region u.val y := by
    rw [← setIntegral_univ]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := ψ.map '' A.region.carrier)
      MeasurableSet.univ (subset_univ _) (fun y hy => by
        rw [ψ.pushTest_notMem f hy.2, mul_zero, zero_mul])
  have hR : (∫ x : ℝ × ℝ, (A.factor x * f.val x) *
        extendZero A.region (ψ.pullSmooth u).val x) =
      ∫ x in A.region.carrier, (A.factor x * f.val x) *
        extendZero A.region (ψ.pullSmooth u).val x := by
    rw [← setIntegral_univ]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := A.region.carrier)
      MeasurableSet.univ (subset_univ _) (fun x hx => by
        rw [extendZero_notMem A.region _ hx.2, mul_zero])
  rw [hL, hR, integral_image_eq_integral_abs_det_fderiv_smul volume A.region.isOpen.measurableSet
    (fun x hx => (ψ.differentiableAt_map hx).hasFDerivAt.hasFDerivWithinAt) ψ.injOn]
  refine setIntegral_congr_fun A.region.isOpen.measurableSet fun x hx => ?_
  dsimp only
  rw [ψ.pushTest_map f hx, ψ.extendZero_pullSmooth u hx, ψ.det_fderiv hx,
    abs_of_pos (ψ.jac_pos hx), smul_eq_mul, ← ψ.jac_mul_factor hx]
  ring

theorem exists_pushTest_eq (ψ : ConformalIsoMorphism A B) (h : regionTestSubmodule B.region)
    (hts : tsupport h.val ⊆ ψ.map '' A.region.carrier) :
    ∃ g : regionTestSubmodule A.region, ψ.pushTest g = h := by
  classical
  let gfun : ℝ × ℝ → ℝ := fun u => if u ∈ A.region.carrier then h.val (ψ.map u) else 0
  let K : Set (ℝ × ℝ) := Function.invFunOn ψ.map A.region.carrier '' tsupport h.val
  have hK : IsCompact K :=
    (test_hasCompactSupport h).image_of_continuousOn (ψ.contDiffOn_invFun.continuousOn.mono hts)
  have hKU : K ⊆ A.region.carrier := by
    rintro _ ⟨y, hy, rfl⟩
    exact Function.invFunOn_mem (hts hy)
  have hts_g : tsupport gfun ⊆ K := by
    refine closure_minimal (fun u hu => ?_) hK.isClosed
    by_cases huU : u ∈ A.region.carrier
    · have hne : h.val (ψ.map u) ≠ 0 := by simpa [gfun, huU] using hu
      exact ⟨ψ.map u, subset_tsupport _ hne, ψ.invFunOn_map huU⟩
    · exact (hu (by simp [gfun, huU])).elim
  have hg_sm : ContDiff ℝ ∞ gfun := by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases huU : u ∈ A.region.carrier
    · have hev : gfun =ᶠ[𝓝 u] fun z => h.val (ψ.map z) := by
        filter_upwards [A.region.isOpen.mem_nhds huU] with z hz
        simp [gfun, hz]
      exact ((test_contDiff h).contDiffAt.comp u
        (ψ.contDiffAt_map huU)).congr_of_eventuallyEq hev
    · have huK : u ∉ K := fun hm => huU (hKU hm)
      refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds huK] with z hz
      exact image_eq_zero_of_notMem_tsupport fun hm => hz (hts_g hm)
  refine ⟨mkTest A.region gfun hg_sm (hK.of_isClosed_subset isClosed_closure hts_g)
    (hts_g.trans hKU), ?_⟩
  apply Subtype.ext
  funext y
  by_cases hy : y ∈ ψ.map '' A.region.carrier
  · obtain ⟨u, huU, rfl⟩ := hy
    rw [ψ.pushTest_map _ huU]
    change (if u ∈ A.region.carrier then h.val (ψ.map u) else 0) = h.val (ψ.map u)
    rw [if_pos huU]
  · rw [ψ.pushTest_notMem _ hy]
    exact (image_eq_zero_of_notMem_tsupport fun hm => hy (hts hm)).symm

theorem pushTest_id (f : regionTestSubmodule A.region) : (id A).pushTest f = f := by
  apply Subtype.ext
  funext y
  by_cases hy : y ∈ A.region.carrier
  · exact (id A).pushTest_map f hy
  · have hnot : y ∉ (id A).map '' A.region.carrier := by
      rintro ⟨z, hz, rfl⟩
      exact hy hz
    rw [(id A).pushTest_notMem f hnot]
    exact (image_eq_zero_of_notMem_tsupport fun h => hy (test_tsupport f h)).symm

theorem pushTest_comp (ψ₂ : ConformalIsoMorphism B C) (ψ₁ : ConformalIsoMorphism A B)
    (f : regionTestSubmodule A.region) :
    (ψ₂.comp ψ₁).pushTest f = ψ₂.pushTest (ψ₁.pushTest f) := by
  apply Subtype.ext
  funext z
  by_cases hz : z ∈ (ψ₂.comp ψ₁).map '' A.region.carrier
  · obtain ⟨u, hu, rfl⟩ := hz
    rw [(ψ₂.comp ψ₁).pushTest_map f hu]
    change f.val u = (ψ₂.pushTest (ψ₁.pushTest f)).val (ψ₂.map (ψ₁.map u))
    rw [ψ₂.pushTest_map _ (ψ₁.mapsTo hu), ψ₁.pushTest_map f hu]
  · rw [(ψ₂.comp ψ₁).pushTest_notMem f hz]
    by_cases hz2 : z ∈ ψ₂.map '' B.region.carrier
    · obtain ⟨v, hv, rfl⟩ := hz2
      have hnot : v ∉ ψ₁.map '' A.region.carrier := by
        rintro ⟨u, hu, rfl⟩
        exact hz ⟨u, hu, rfl⟩
      rw [ψ₂.pushTest_map _ hv, ψ₁.pushTest_notMem f hnot]
    · rw [ψ₂.pushTest_notMem _ hz2]

end ConformalIsoMorphism

end PhysProof.LCQFT.FreeScalar.Minkowski2

assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.ConformalIsoMorphism.box_comp
assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.ConformalIsoMorphism.integral_pushTest
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.ConformalIsoMorphism.box_comp
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.ConformalIsoMorphism.integral_pushTest
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.ConformalIsoMorphism.exists_pushTest_eq
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.ConformalIsoMorphism.pushTest_comp
