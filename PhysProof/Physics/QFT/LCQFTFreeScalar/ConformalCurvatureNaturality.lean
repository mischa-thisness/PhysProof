import PhysProof.Physics.QFT.LCQFTFreeScalar.ConformalCurvature

/-! Isometric embeddings between conformally flat 1+1D regions preserve scalar curvature, so neither the de Sitter patch nor the Gaussian plane has such an embedding into a flat region. -/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace PhysProof.LCQFT.FreeScalar.Minkowski2

private def nullConj (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  toNull.toContinuousLinearMap.comp (L.comp fromNull.toContinuousLinearMap)

private theorem nullConj_smul (c : ℝ) (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (q : ℝ × ℝ) :
    nullConj (c • L) q = c • nullConj L q := by
  change toNull (c • L (fromNull q)) = c • toNull (L (fromNull q))
  exact map_smul toNull c _

theorem conformal_linear_null_diag_scalar (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) {c : ℝ} (hc : 0 < c)
    (hiso : ∀ v w : ℝ × ℝ, mink2Inner (L v) (L w) = c * mink2Inner v w)
    (hdet : 0 < L.det) (htime : 0 < (L (1, 0)).1) :
    (toNull (L (fromNull (1, 0)))).2 = 0 ∧ (toNull (L (fromNull (0, 1)))).1 = 0 ∧
      0 < (toNull (L (fromNull (1, 0)))).1 ∧ 0 < (toNull (L (fromNull (0, 1)))).2 ∧
      (toNull (L (fromNull (1, 0)))).1 * (toNull (L (fromNull (0, 1)))).2 = c := by
  set e : ℝ := (Real.sqrt c)⁻¹ with he
  have hsq : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have he0 : 0 < e := inv_pos.2 hsq
  have hee : e * e * c = 1 := by
    have h := Real.mul_self_sqrt hc.le
    rw [he]
    field_simp
    linarith [sq (Real.sqrt c)]
  have hiso' : ∀ v w : ℝ × ℝ, mink2Inner ((e • L) v) ((e • L) w) = mink2Inner v w := by
    intro v w
    have h1 : mink2Inner ((e • L) v) ((e • L) w) = e * e * mink2Inner (L v) (L w) := by
      change -(e * (L v).1 * (e * (L w).1)) + e * (L v).2 * (e * (L w).2) =
        e * e * (-((L v).1 * (L w).1) + (L v).2 * (L w).2)
      ring
    rw [h1, hiso, ← mul_assoc, hee, one_mul]
  have hdet' : 0 < (e • L).det := by
    have h1 : (e • L).det = e * e * L.det := by
      rw [det_prod_real, det_prod_real]
      change e * (L (1, 0)).1 * (e * (L (0, 1)).2) - e * (L (1, 0)).2 * (e * (L (0, 1)).1) =
        e * e * ((L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1)
      ring
    rw [h1]
    exact mul_pos (mul_pos he0 he0) hdet
  have htime' : 0 < ((e • L) (1, 0)).1 := mul_pos he0 htime
  have h : (nullConj (e • L) (1, 0)).2 = 0 ∧ (nullConj (e • L) (0, 1)).1 = 0 ∧
      0 < (nullConj (e • L) (1, 0)).1 ∧ 0 < (nullConj (e • L) (0, 1)).2 ∧
      (nullConj (e • L) (1, 0)).1 * (nullConj (e • L) (0, 1)).2 = 1 ∧ (e • L).det = 1 :=
    iso_linear_null_diag (e • L) hiso' hdet' htime'
  rw [nullConj_smul, nullConj_smul] at h
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  change e * (toNull (L (fromNull (1, 0)))).2 = 0 at h1
  change e * (toNull (L (fromNull (0, 1)))).1 = 0 at h2
  change 0 < e * (toNull (L (fromNull (1, 0)))).1 at h3
  change 0 < e * (toNull (L (fromNull (0, 1)))).2 at h4
  change e * (toNull (L (fromNull (1, 0)))).1 * (e * (toNull (L (fromNull (0, 1)))).2) = 1 at h5
  refine ⟨(mul_eq_zero.1 h1).resolve_left he0.ne', (mul_eq_zero.1 h2).resolve_left he0.ne',
    (mul_pos_iff_of_pos_left he0).1 h3, (mul_pos_iff_of_pos_left he0).1 h4, ?_⟩
  apply mul_left_cancel₀ (mul_pos he0 he0).ne'
  linear_combination h5 - hee

theorem box2_log_of_dSecond_eq_zero {U : Set (ℝ × ℝ)} (hU : IsOpen U) {a : ℝ × ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a (toNull '' U)) (hne : ∀ q ∈ toNull '' U, a q ≠ 0)
    (h0 : ∀ q ∈ toNull '' U, dSecond a q = 0) {x : ℝ × ℝ} (hx : x ∈ U) :
    box2 (fun y => Real.log (a (toNull y))) x = 0 := by
  have hΩ : IsOpen (toNull '' U) := toNull.toHomeomorph.isOpenMap U hU
  have hq : toNull x ∈ toNull '' U := ⟨x, hx, rfl⟩
  have hlog : ContDiffOn ℝ ∞ (fun q => Real.log (a q)) (toNull '' U) := ha.log hne
  have hsm : ContDiffOn ℝ ∞ (fun y => Real.log (a (toNull y))) U :=
    hlog.comp toNull.contDiff.contDiffOn fun y hy => ⟨y, hy, rfl⟩
  have hcomp : (fun y => Real.log (a (toNull y))) ∘ fromNull = fun q => Real.log (a q) := by
    ext q
    change Real.log (a (toNull (fromNull q))) = Real.log (a q)
    rw [toNull_fromNull]
  have hz : ∀ q ∈ toNull '' U,
      dSecond (fun q => Real.log (a q)) q = (fun _ : ℝ × ℝ => (0 : ℝ)) q := by
    intro q hq
    have hd : DifferentiableAt ℝ a q :=
      (ha.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp)
    rw [dSecond, (hd.hasFDerivAt.log (hne q hq)).fderiv]
    change (a q)⁻¹ * dSecond a q = 0
    rw [h0 q hq, mul_zero]
  rw [box2_apply_eq_four_dSecond_dFirst_on hU hsm hx, hcomp,
    ← dFirst_dSecond_eq_dSecond_dFirst_on hΩ hlog hq, dFirst,
    fderiv_eval_local hΩ hz (1, 0) (toNull x) hq, fderiv_fun_const]
  exact mul_zero _

theorem box2_log_of_dFirst_eq_zero {U : Set (ℝ × ℝ)} (hU : IsOpen U) {a : ℝ × ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a (toNull '' U)) (hne : ∀ q ∈ toNull '' U, a q ≠ 0)
    (h0 : ∀ q ∈ toNull '' U, dFirst a q = 0) {x : ℝ × ℝ} (hx : x ∈ U) :
    box2 (fun y => Real.log (a (toNull y))) x = 0 := by
  have hΩ : IsOpen (toNull '' U) := toNull.toHomeomorph.isOpenMap U hU
  have hq : toNull x ∈ toNull '' U := ⟨x, hx, rfl⟩
  have hlog : ContDiffOn ℝ ∞ (fun q => Real.log (a q)) (toNull '' U) := ha.log hne
  have hsm : ContDiffOn ℝ ∞ (fun y => Real.log (a (toNull y))) U :=
    hlog.comp toNull.contDiff.contDiffOn fun y hy => ⟨y, hy, rfl⟩
  have hcomp : (fun y => Real.log (a (toNull y))) ∘ fromNull = fun q => Real.log (a q) := by
    ext q
    change Real.log (a (toNull (fromNull q))) = Real.log (a q)
    rw [toNull_fromNull]
  have hz : ∀ q ∈ toNull '' U,
      dFirst (fun q => Real.log (a q)) q = (fun _ : ℝ × ℝ => (0 : ℝ)) q := by
    intro q hq
    have hd : DifferentiableAt ℝ a q :=
      (ha.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp)
    rw [dFirst, (hd.hasFDerivAt.log (hne q hq)).fderiv]
    change (a q)⁻¹ * dFirst a q = 0
    rw [h0 q hq, mul_zero]
  rw [box2_apply_eq_four_dSecond_dFirst_on hU hsm hx, hcomp, dSecond,
    fderiv_eval_local hΩ hz (0, 1) (toNull x) hq, fderiv_fun_const]
  exact mul_zero _

private theorem contDiffOn_partial {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) (v : ℝ × ℝ) : ContDiffOn ℝ ∞ (fun q => fderiv ℝ f q v) Ω :=
  (hf.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const

theorem ConformalIsoMorphism.scalarCurvature_map {A B : ConformalRegion}
    (ψ : ConformalIsoMorphism A B) {x : ℝ × ℝ} (hx : x ∈ A.region.carrier) :
    B.scalarCurvature (ψ.map x) = A.scalarCurvature x := by
  set U := A.region.carrier with hUdef
  have hU : IsOpen U := A.region.isOpen
  let Ω := toNull '' U
  have hΩ : IsOpen Ω := toNull.toHomeomorph.isOpenMap U hU
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun q => toNull (ψ.map (fromNull q))
  have hback : MapsTo fromNull Ω U := by
    rintro _ ⟨y, hy, rfl⟩
    rwa [fromNull_toNull]
  have hΨ_sm : ContDiffOn ℝ ∞ Ψ Ω :=
    toNull.contDiff.contDiffOn.comp
      (ψ.contDiffOn.comp fromNull.contDiff.contDiffOn hback) (mapsTo_univ _ _)
  have hmaps : MapsTo Ψ Ω (toNull '' B.region.carrier) := fun q hq =>
    ⟨ψ.map (fromNull q), ψ.mapsTo (hback hq), rfl⟩
  have hdψ : ∀ y ∈ U, DifferentiableAt ℝ ψ.map y := fun y hy =>
    (ψ.contDiffOn.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have hΨ_fd : ∀ y ∈ U, HasFDerivAt Ψ
      (toNull.toContinuousLinearMap.comp
        ((fderiv ℝ ψ.map y).comp fromNull.toContinuousLinearMap)) (toNull y) := by
    intro y hy
    have h0 : HasFDerivAt ψ.map (fderiv ℝ ψ.map y) (fromNull (toNull y)) := by
      rw [fromNull_toNull]
      exact (hdψ y hy).hasFDerivAt
    exact toNull.hasFDerivAt.comp (toNull y) (h0.comp (toNull y) fromNull.hasFDerivAt)
  let F : ℝ × ℝ → ℝ := fun r => (Ψ r).1
  let G : ℝ × ℝ → ℝ := fun r => (Ψ r).2
  have hF_sm : ContDiffOn ℝ ∞ F Ω := contDiff_fst.comp_contDiffOn hΨ_sm
  have hG_sm : ContDiffOn ℝ ∞ G Ω := contDiff_snd.comp_contDiffOn hΨ_sm
  have hFv : ∀ y ∈ U, ∀ v, fderiv ℝ F (toNull y) v =
      (toNull (fderiv ℝ ψ.map y (fromNull v))).1 := by
    intro y hy v
    have h := (hasFDerivAt_fst.comp (toNull y) (hΨ_fd y hy)).fderiv
    change fderiv ℝ (Prod.fst ∘ Ψ) (toNull y) v = _
    rw [h]
    rfl
  have hGv : ∀ y ∈ U, ∀ v, fderiv ℝ G (toNull y) v =
      (toNull (fderiv ℝ ψ.map y (fromNull v))).2 := by
    intro y hy v
    have h := (hasFDerivAt_snd.comp (toNull y) (hΨ_fd y hy)).fderiv
    change fderiv ℝ (Prod.snd ∘ Ψ) (toNull y) v = _
    rw [h]
    rfl
  have hfacB : ∀ y ∈ U, 0 < B.factor (ψ.map y) := fun y hy => B.factor_pos _ (ψ.mapsTo hy)
  have hdiag : ∀ y ∈ U, dFirst G (toNull y) = 0 ∧ dSecond F (toNull y) = 0 ∧
      0 < dFirst F (toNull y) ∧ 0 < dSecond G (toNull y) ∧
      dFirst F (toNull y) * dSecond G (toNull y) = A.factor y / B.factor (ψ.map y) := by
    intro y hy
    have h := conformal_linear_null_diag_scalar (fderiv ℝ ψ.map y)
      (div_pos (A.factor_pos y hy) (hfacB y hy)) (fun v w => by
        have h1 : B.factor (ψ.map y) *
            mink2Inner (fderiv ℝ ψ.map y v) (fderiv ℝ ψ.map y w) =
            A.factor y * mink2Inner v w := ψ.isometric y hy v w
        rw [div_mul_eq_mul_div, eq_div_iff (hfacB y hy).ne', ← h1, mul_comm])
      (ψ.orientPreserving y hy) (ψ.timeOrientPreserving y hy)
    rw [dFirst, dSecond, dFirst, dSecond, hFv y hy, hFv y hy, hGv y hy, hGv y hy]
    exact h
  have hF1_sm : ContDiffOn ℝ ∞ (dFirst F) Ω := contDiffOn_partial hΩ hF_sm (1, 0)
  have hG2_sm : ContDiffOn ℝ ∞ (dSecond G) Ω := contDiffOn_partial hΩ hG_sm (0, 1)
  have hF1_ne : ∀ q ∈ Ω, dFirst F q ≠ 0 := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hdiag y hy).2.2.1.ne'
  have hG2_ne : ∀ q ∈ Ω, dSecond G q ≠ 0 := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hdiag y hy).2.2.2.1.ne'
  have hF12 : ∀ q ∈ Ω, dSecond (dFirst F) q = 0 := by
    intro q hq
    have hz : ∀ r ∈ Ω, dSecond F r = (fun _ : ℝ × ℝ => (0 : ℝ)) r := by
      rintro _ ⟨y, hy, rfl⟩
      exact (hdiag y hy).2.1
    rw [← dFirst_dSecond_eq_dSecond_dFirst_on hΩ hF_sm hq, dFirst,
      fderiv_eval_local hΩ hz (1, 0) q hq, fderiv_fun_const]
    rfl
  have hG21 : ∀ q ∈ Ω, dFirst (dSecond G) q = 0 := by
    intro q hq
    have hz : ∀ r ∈ Ω, dFirst G r = (fun _ : ℝ × ℝ => (0 : ℝ)) r := by
      rintro _ ⟨y, hy, rfl⟩
      exact (hdiag y hy).1
    rw [dFirst_dSecond_eq_dSecond_dFirst_on hΩ hG_sm hq, dSecond,
      fderiv_eval_local hΩ hz (0, 1) q hq, fderiv_fun_const]
    rfl
  let ℓB : ℝ × ℝ → ℝ := fun y => Real.log (B.factor y)
  have hℓB : ContDiffOn ℝ ∞ ℓB B.region.carrier :=
    B.factor_smooth.log fun y hy => (B.factor_pos y hy).ne'
  let f₁ : ℝ × ℝ → ℝ := fun y => ℓB (ψ.map y)
  let f₂ : ℝ × ℝ → ℝ := fun y => Real.log (dFirst F (toNull y))
  let f₃ : ℝ × ℝ → ℝ := fun y => Real.log (dSecond G (toNull y))
  have hto : MapsTo toNull U Ω := fun y hy => ⟨y, hy, rfl⟩
  have hf₁ : ContDiffOn ℝ ∞ f₁ U := hℓB.comp ψ.contDiffOn ψ.mapsTo
  have hf₂ : ContDiffOn ℝ ∞ f₂ U :=
    (hF1_sm.log hF1_ne).comp toNull.contDiff.contDiffOn hto
  have hf₃ : ContDiffOn ℝ ∞ f₃ U :=
    (hG2_sm.log hG2_ne).comp toNull.contDiff.contDiffOn hto
  have hf₂₃ : ContDiffOn ℝ ∞ (f₂ + f₃) U := hf₂.add hf₃
  have hsum : ∀ y ∈ U, Real.log (A.factor y) = (f₁ + (f₂ + f₃)) y := by
    intro y hy
    obtain ⟨-, -, hp1, hp2, hprod⟩ := hdiag y hy
    have hA : A.factor y =
        B.factor (ψ.map y) * (dFirst F (toNull y) * dSecond G (toNull y)) := by
      rw [hprod, mul_div_cancel₀ _ (hfacB y hy).ne']
    change _ = Real.log (B.factor (ψ.map y)) +
      (Real.log (dFirst F (toNull y)) + Real.log (dSecond G (toNull y)))
    rw [hA, Real.log_mul (hfacB y hy).ne' (mul_pos hp1 hp2).ne', Real.log_mul hp1.ne' hp2.ne']
  have hboxA : box2 (fun y => Real.log (A.factor y)) x = box2 f₁ x := by
    rw [box2_local hU hsum x hx, box2_add_on hU hf₁ hf₂₃ hx,
      box2_add_on hU hf₂ hf₃ hx, box2_log_of_dSecond_eq_zero hU hF1_sm hF1_ne hF12 hx,
      box2_log_of_dFirst_eq_zero hU hG2_sm hG2_ne hG21 hx, add_zero, add_zero]
  have hcov := box2_comp_of_nullDiag hU B.region.isOpen hmaps hΨ_sm (by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨(hdiag y hy).2.1, (hdiag y hy).1⟩) hℓB (ψ := f₁) (fun y _ => by
      change ℓB (ψ.map y) = ℓB (fromNull (toNull (ψ.map (fromNull (toNull y)))))
      rw [fromNull_toNull, fromNull_toNull]) hx
  have hpt : fromNull (Ψ (toNull x)) = ψ.map x := by
    change fromNull (toNull (ψ.map (fromNull (toNull x)))) = ψ.map x
    rw [fromNull_toNull, fromNull_toNull]
  have hdet : (fderiv ℝ Ψ (toNull x)).det = A.factor x / B.factor (ψ.map x) := by
    obtain ⟨hd1, hd2, -, -, hprod⟩ := hdiag x hx
    rw [det_prod_real, (hΨ_fd x hx).fderiv]
    rw [dFirst, hGv x hx] at hd1
    rw [dFirst, dSecond, hFv x hx, hGv x hx] at hprod
    change (toNull (fderiv ℝ ψ.map x (fromNull (1, 0)))).1 *
        (toNull (fderiv ℝ ψ.map x (fromNull (0, 1)))).2 -
      (toNull (fderiv ℝ ψ.map x (fromNull (1, 0)))).2 *
        (toNull (fderiv ℝ ψ.map x (fromNull (0, 1)))).1 = _
    rw [hd1, zero_mul, sub_zero, hprod]
  rw [hpt, hdet] at hcov
  rw [A.scalarCurvature_eq_box hx, B.scalarCurvature_eq_box (ψ.mapsTo hx),
    ConformalRegion.box, ConformalRegion.box, hboxA, hcov, ← mul_assoc, ← mul_div_assoc,
    inv_mul_cancel₀ (A.factor_pos x hx).ne', one_div]

theorem not_nonempty_iso_flat_of_curved {A : ConformalRegion} (U : Minkowski2Region)
    {x : ℝ × ℝ} (hx : x ∈ A.region.carrier) (hcurv : A.scalarCurvature x ≠ 0) :
    IsEmpty (ConformalIsoMorphism A (flatRegion U)) :=
  ⟨fun ψ => hcurv ((ψ.scalarCurvature_map hx).symm.trans
    (flatRegion_scalarCurvature U (ψ.mapsTo hx)))⟩

theorem deSitterPatch_not_flat (U : Minkowski2Region) :
    IsEmpty (ConformalIsoMorphism deSitterPatch (flatRegion U)) := by
  have hx : ((-1 : ℝ), (0 : ℝ)) ∈ deSitterPatch.region.carrier := by
    change (-1 : ℝ) < 0
    norm_num
  exact not_nonempty_iso_flat_of_curved U hx (deSitterPatch_curved hx)

theorem gaussianPatch_not_flat (U : Minkowski2Region) :
    IsEmpty (ConformalIsoMorphism gaussianPatch (flatRegion U)) :=
  not_nonempty_iso_flat_of_curved U (mem_univ ((0 : ℝ), (0 : ℝ))) (gaussianPatch_curved _)

end PhysProof.LCQFT.FreeScalar.Minkowski2

assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.ConformalIsoMorphism.scalarCurvature_map
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.deSitterPatch_not_flat
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.gaussianPatch_not_flat
