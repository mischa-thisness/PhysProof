import PhysProof.Physics.QFT.HKClustering.WightmanFredenhagen
import PhysProof.Physics.QFT.HKClustering.Relations

/-! A real tie between a net and a Wightman theory — `WightmanRealization hk qft` says what the two opaque Borchers axioms never say: `hk`'s global algebra acts on `qft`'s Hilbert. -/

noncomputable section
open Set Filter
open scoped Topology

namespace PhysProof.WightmanTie
open Fredenhagen FreeScalarLocalityBoundaryMatching Commutation FreeScalarLorentzFrameClustering

universe w x

variable {FI : Type*} [Fintype FI] [DecidableEq FI]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {Δ : ℝ}

structure WightmanRealization (hk : HKTheory.{w, x}) (qft : WightmanTheory FI H) where
  rep : hk.net.globalAlgebra →⋆ₐ[ℂ] (H →L[ℂ] H)
  state_eq : ∀ a : hk.net.globalAlgebra,
    hk.vacuum a = inner ℂ qft.vacuum (rep a qft.vacuum)
  covariant : ∀ (g : PoincareCover) (a : hk.net.globalAlgebra),
    rep (hk.poincareAction g a) = (qft.poincareRep g).comp ((rep a).comp (qft.poincareRep g⁻¹))

def WightmanRealization.IsCyclic {hk : HKTheory.{w, x}} {qft : WightmanTheory FI H}
    (R : WightmanRealization hk qft) : Prop :=
  Dense (Set.range fun a : hk.net.globalAlgebra => R.rep a qft.vacuum)

def stateLegs (hk : HKTheory.{w, x}) (a b : hk.net.globalAlgebra) : ℝ :=
  (hk.vacuum (a * star a)).re * (hk.vacuum (star b * b)).re *
    (hk.vacuum (star a * a)).re * (hk.vacuum (b * star b)).re

omit [CompleteSpace H] in
theorem conj_commute {V W X Y : H →L[ℂ] H} (hWV : ∀ x : H, W (V x) = x) (h : Commute X Y) :
    Commute (V.comp (X.comp W)) (V.comp (Y.comp W)) := by
  apply ContinuousLinearMap.ext
  intro Ψ
  change V (X (W (V (Y (W Ψ))))) = V (Y (W (V (X (W Ψ)))))
  rw [hWV, hWV]
  have := congrArg (fun T : H →L[ℂ] H => T (W Ψ)) h.eq
  simp only [mul_apply_eq_comp] at this
  rw [this]

theorem stateLegs_pullback (hk : HKTheory.{w, x}) (g : PoincareCover) (a b : hk.net.globalAlgebra) :
    stateLegs hk (hk.poincareAction g a) (hk.poincareAction g b) = stateLegs hk a b := by
  simp only [stateLegs, ← map_star, ← map_mul, hk.vacuum_invariant]

namespace WightmanRealization

variable {hk : HKTheory.{w, x}} {qft : WightmanTheory FI H} (R : WightmanRealization hk qft)
include R

theorem norm_rep_le (a : hk.net.globalAlgebra) : ‖R.rep a‖ ≤ ‖a‖ :=
  NonUnitalStarAlgHom.norm_apply_le R.rep a

theorem rep_action_vacuum (g : PoincareCover) (a : hk.net.globalAlgebra) :
    R.rep (hk.poincareAction g a) qft.vacuum = qft.poincareRep g (R.rep a qft.vacuum) := by
  rw [R.covariant]
  simp only [ContinuousLinearMap.comp_apply, qft.vacuum_invariant]

theorem rep_action_mul (g k : PoincareCover) (a : hk.net.globalAlgebra) :
    R.rep (hk.poincareAction (g * k) a) = R.rep (hk.poincareAction g (hk.poincareAction k a)) := by
  rw [R.covariant, R.covariant, R.covariant]
  apply ContinuousLinearMap.ext
  intro Ψ
  simp only [ContinuousLinearMap.comp_apply, mul_inv_rev, qft.poincareRep_mul,
    mul_apply_eq_comp]

theorem covariance_eq (a b : hk.net.globalAlgebra) :
    hk.vacuum (a * b) - hk.vacuum a * hk.vacuum b =
      covariance qft.vacuum (R.rep a) (R.rep b) := by
  rw [R.state_eq, R.state_eq, R.state_eq, map_mul]
  rfl

theorem commutesOnCollar {r : ℝ} {a b : hk.net.globalAlgebra}
    (hc : ∀ t : ℝ, |t| < r → Commute (hk.poincareAction (timeElement t) a) b) :
    CommutesOnCollar qft.spectralMeasureH.pvm r (R.rep a) (R.rep b) := by
  apply commutesOnCollar_of_rep
  intro t ht
  have hm := (hc t ht).map R.rep
  rw [R.covariant, timeElement_inv'] at hm
  exact hm

theorem rep_time_action (t : ℝ) (a : hk.net.globalAlgebra) :
    R.rep (hk.poincareAction (timeElement t) a) =
      (qft.spectralMeasureH.pvm.expOp t).comp ((R.rep a).comp (qft.spectralMeasureH.pvm.expOp (-t))) := by
  rw [R.covariant, timeElement_inv', time_eq_expOp, time_eq_expOp]

theorem norm_rep_vacuum_sq (a : hk.net.globalAlgebra) :
    ‖R.rep a qft.vacuum‖ ^ 2 = (hk.vacuum (star a * a)).re := by
  rw [R.state_eq, map_mul, map_star]
  have : inner ℂ qft.vacuum ((star (R.rep a) * R.rep a) qft.vacuum) =
      inner ℂ (R.rep a qft.vacuum) (R.rep a qft.vacuum) := by
    rw [ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
      ContinuousLinearMap.adjoint_inner_right]
  rw [this, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem norm_adjoint_vacuum_sq (a : hk.net.globalAlgebra) :
    ‖(R.rep a).adjoint qft.vacuum‖ ^ 2 = (hk.vacuum (a * star a)).re := by
  have h := R.norm_rep_vacuum_sq (star a)
  rw [star_star, map_star, ContinuousLinearMap.star_eq_adjoint] at h
  exact h

theorem sqrt_legs_eq (a b : hk.net.globalAlgebra) :
    Real.sqrt (‖(R.rep a).adjoint qft.vacuum‖ * ‖R.rep b qft.vacuum‖ * ‖R.rep a qft.vacuum‖ *
        ‖(R.rep b).adjoint qft.vacuum‖) = stateLegs hk a b ^ (1 / 4 : ℝ) := by
  set l₁ := ‖(R.rep a).adjoint qft.vacuum‖ with h₁
  set l₂ := ‖R.rep b qft.vacuum‖ with h₂
  set l₃ := ‖R.rep a qft.vacuum‖ with h₃
  set l₄ := ‖(R.rep b).adjoint qft.vacuum‖ with h₄
  have hl : stateLegs hk a b = (l₁ * l₂ * l₃ * l₄) ^ 2 := by
    rw [stateLegs, ← R.norm_adjoint_vacuum_sq, ← R.norm_rep_vacuum_sq, ← R.norm_rep_vacuum_sq,
      ← R.norm_adjoint_vacuum_sq]
    ring
  have hnn : 0 ≤ l₁ * l₂ * l₃ * l₄ := by positivity
  rw [hl, Real.sqrt_eq_rpow, ← Real.rpow_natCast (l₁ * l₂ * l₃ * l₄) 2, ← Real.rpow_mul hnn]
  norm_num

theorem covariance_le (hgap : qft.hasMassGap Δ) (hnd : ZeroEnergyNondegenerate qft) {r : ℝ}
    (hr : 0 < r) {a b : hk.net.globalAlgebra}
    (hc : ∀ t : ℝ, |t| < r → Commute (hk.poincareAction (timeElement t) a) b) :
    ‖hk.vacuum (a * b) - hk.vacuum a * hk.vacuum b‖ ≤
      Real.exp (-Δ * r) * stateLegs hk a b ^ (1 / 4 : ℝ) := by
  rw [R.covariance_eq, ← R.sqrt_legs_eq]
  exact fredenhagen_open (gappedVacuum_of_hasMassGap qft hgap hnd) hr (R.commutesOnCollar hc)

theorem covariance_le_norms (hgap : qft.hasMassGap Δ) (hnd : ZeroEnergyNondegenerate qft) {r : ℝ}
    (hr : 0 < r) {a b : hk.net.globalAlgebra}
    (hc : ∀ t : ℝ, |t| < r → Commute (hk.poincareAction (timeElement t) a) b) :
    ‖hk.vacuum (a * b) - hk.vacuum a * hk.vacuum b‖ ≤ 1 * ‖a‖ * ‖b‖ * Real.exp (-Δ * r) := by
  rw [R.covariance_eq]
  refine (fredenhagen_norms (gappedVacuum_of_hasMassGap qft hgap hnd) hr
    (R.commutesOnCollar hc)).trans ?_
  have h1 := R.norm_rep_le a
  have h2 := R.norm_rep_le b
  rw [one_mul]
  gcongr

theorem hasCommutationClustering (hgap : qft.hasMassGap Δ) (hnd : ZeroEnergyNondegenerate qft) :
    HasCommutationClustering hk Δ :=
  ⟨hgap.1, 1, one_pos, fun _ _ _ hr hc => R.covariance_le_norms hgap hnd hr hc⟩

theorem hasCollarClustering (hgap : qft.hasMassGap Δ) (hnd : ZeroEnergyNondegenerate qft) :
    HKCollarClustering.HasCollarClustering hk Δ :=
  hasCollarClustering_of_hasCommutationClustering hk (R.hasCommutationClustering hgap hnd)

theorem lab_translate_pullback (g : PoincareCover) (t : ℝ) (a : hk.net.globalAlgebra) :
    (qft.poincareRep (timeElement t)).comp
      ((R.rep (hk.poincareAction g⁻¹ a)).comp (qft.poincareRep (timeElement (-t)))) =
      (qft.poincareRep g⁻¹).comp
        ((R.rep (hk.poincareAction (dirElement (frameTime g) t) a)).comp (qft.poincareRep g⁻¹⁻¹)) := by
  have hmul : ∀ (u v : PoincareCover) (x : H),
      qft.poincareRep (u * v) x = qft.poincareRep u (qft.poincareRep v x) := fun u v x => by
    rw [qft.poincareRep_mul]; rfl
  apply ContinuousLinearMap.ext
  intro Ψ
  rw [R.covariant, R.covariant]
  simp only [ContinuousLinearMap.comp_apply]
  rw [← hmul (timeElement t) g⁻¹, ← hmul g⁻¹ (dirElement (frameTime g) t),
    ← hmul g⁻¹⁻¹ (timeElement (-t)), ← hmul (dirElement (frameTime g) t)⁻¹ g⁻¹⁻¹]
  have hinv : (dirElement (frameTime g) t)⁻¹ * g⁻¹⁻¹ = g⁻¹⁻¹ * timeElement (-t) := by
    rw [← mul_inv_rev, ← time_mul_inv, mul_inv_rev, timeElement_inv']
  rw [hinv, time_mul_inv]

theorem commutesOnCollar_frame (g : PoincareCover) {r : ℝ} {a b : hk.net.globalAlgebra}
    (hc : ∀ t : ℝ, |t| < r → Commute (hk.poincareAction (dirElement (frameTime g) t) a) b) :
    CommutesOnCollar qft.spectralMeasureH.pvm r
      (R.rep (hk.poincareAction g⁻¹ a)) (R.rep (hk.poincareAction g⁻¹ b)) := by
  apply commutesOnCollar_of_rep
  intro t ht
  rw [R.lab_translate_pullback, R.covariant g⁻¹ b]
  exact conj_commute (fun x => rep_inv_apply qft g⁻¹ x) ((hc t ht).map R.rep)

theorem covariance_pullback (g : PoincareCover) (a b : hk.net.globalAlgebra) :
    covariance qft.vacuum (R.rep (hk.poincareAction g a)) (R.rep (hk.poincareAction g b)) =
      hk.vacuum (a * b) - hk.vacuum a * hk.vacuum b := by
  rw [← R.covariance_eq, ← map_mul, hk.vacuum_invariant, hk.vacuum_invariant, hk.vacuum_invariant]

theorem covariance_le_frame (hgap : qft.hasMassGap Δ) (hnd : ZeroEnergyNondegenerate qft)
    (g : PoincareCover) {r : ℝ} (hr : 0 < r) {a b : hk.net.globalAlgebra}
    (hc : ∀ t : ℝ, |t| < r → Commute (hk.poincareAction (dirElement (frameTime g) t) a) b) :
    ‖hk.vacuum (a * b) - hk.vacuum a * hk.vacuum b‖ ≤
      Real.exp (-Δ * r) * stateLegs hk a b ^ (1 / 4 : ℝ) := by
  rw [← R.covariance_pullback g⁻¹, ← stateLegs_pullback hk g⁻¹, ← R.sqrt_legs_eq]
  exact fredenhagen_open (gappedVacuum_of_hasMassGap qft hgap hnd) hr (R.commutesOnCollar_frame g hc)

theorem hasDirectionalCommutationClustering (hgap : qft.hasMassGap Δ)
    (hnd : ZeroEnergyNondegenerate qft) : HasDirectionalCommutationClustering hk Δ := by
  refine ⟨hgap.1, 1, one_pos, ?_⟩
  have key : ∀ g : PoincareCover, ∀ (a b : hk.net.globalAlgebra) (r : ℝ), 0 < r →
      (∀ t : ℝ, |t| < r → Commute (hk.poincareAction (dirElement (frameTime g) t) a) b) →
      ‖hk.vacuum (a * b) - hk.vacuum a * hk.vacuum b‖ ≤
        1 * ‖a‖ * ‖b‖ * Real.exp (-Δ * r) := by
    intro g a b r hr hc
    rw [← R.covariance_pullback g⁻¹]
    refine (fredenhagen_norms (gappedVacuum_of_hasMassGap qft hgap hnd) hr
      (R.commutesOnCollar_frame g hc)).trans ?_
    have h1 : ‖R.rep (hk.poincareAction g⁻¹ a)‖ ≤ ‖a‖ :=
      (R.norm_rep_le _).trans (NonUnitalStarAlgHom.norm_apply_le _ _)
    have h2 : ‖R.rep (hk.poincareAction g⁻¹ b)‖ ≤ ‖b‖ :=
      (R.norm_rep_le _).trans (NonUnitalStarAlgHom.norm_apply_le _ _)
    rw [one_mul]
    gcongr
  intro u hu a b r hr hc
  have hu0 : u 0 ≠ 0 := by
    intro h0
    rw [lorentzInner_apply, h0] at hu
    nlinarith [sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
  rcases lt_or_gt_of_ne hu0 with hneg | hpos
  · have hu' : lorentzInner (-u) (-u) = -1 := by
      rw [← hu]; simp only [lorentzInner_apply, Pi.neg_apply]; ring
    obtain ⟨g, hgu⟩ := CommFrames.frameTime_surjective hu' (by simpa using hneg)
    refine key g a b r hr fun t ht => ?_
    rw [hgu, dirElement_neg]
    exact hc (-t) (by rwa [abs_neg])
  · obtain ⟨g, hgu⟩ := CommFrames.frameTime_surjective hu hpos
    exact key g a b r hr fun t ht => by rw [hgu]; exact hc t ht

end WightmanRealization

theorem twoConst_no_realization (qft : WightmanTheory FI H) {Δ : ℝ} (hgap : qft.hasMassGap Δ)
    (hnd : ZeroEnergyNondegenerate qft) (R : WightmanRealization twoConstHK qft) : False :=
  twoConst_not_clustering Δ (R.hasCommutationClustering hgap hnd)

def onePointRealization (qft : WightmanTheory FI H) : WightmanRealization onePointHK qft where
  rep := (StarAlgHom.ofId ℂ (H →L[ℂ] H)).comp (ContinuousMap.evalStarAlgHom ℂ ℂ PUnit.unit)
  state_eq := fun a => by
    change (show Pt from a) PUnit.unit = inner ℂ qft.vacuum (((show Pt from a) PUnit.unit • (1 : H →L[ℂ] H)) qft.vacuum)
    rw [smul_apply, one_apply_eq_self, inner_smul_right,
      inner_vacuum_self, mul_one]
  covariant := fun g a => by
    apply ContinuousLinearMap.ext
    intro Ψ
    change ((show Pt from a) PUnit.unit • (1 : H →L[ℂ] H)) Ψ =
      qft.poincareRep g (((show Pt from a) PUnit.unit • (1 : H →L[ℂ] H)) (qft.poincareRep g⁻¹ Ψ))
    simp only [smul_apply, one_apply_eq_self, map_smul,
      rep_apply_inv]

theorem onePoint_rep_apply (qft : WightmanTheory FI H) (a : onePointHK.net.globalAlgebra) (x : H) :
    (onePointRealization qft).rep a x = (show Pt from a) PUnit.unit • x := rfl

theorem onePoint_isCyclic_iff (qft : WightmanTheory FI H) :
    (onePointRealization qft).IsCyclic ↔ ∀ ψ : H, ∃ c : ℂ, ψ = c • qft.vacuum := by
  constructor
  · intro hd ψ
    have hclosed : IsClosed ((Submodule.span ℂ {qft.vacuum} : Submodule ℂ H) : Set H) :=
      Submodule.closed_of_finiteDimensional _
    have hsub : Set.range (fun a : onePointHK.net.globalAlgebra =>
        (onePointRealization qft).rep a qft.vacuum) ⊆
        ((Submodule.span ℂ {qft.vacuum} : Submodule ℂ H) : Set H) := by
      rintro _ ⟨a, rfl⟩
      change (show Pt from a) PUnit.unit • qft.vacuum ∈ Submodule.span ℂ {qft.vacuum}
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hmem : ψ ∈ ((Submodule.span ℂ {qft.vacuum} : Submodule ℂ H) : Set H) :=
      closure_minimal hsub hclosed (hd ψ)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨c, hc.symm⟩
  · intro h
    have huniv : Set.range (fun a : onePointHK.net.globalAlgebra =>
        (onePointRealization qft).rep a qft.vacuum) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro ψ
      obtain ⟨c, hc⟩ := h ψ
      refine ⟨ContinuousMap.const _ c, ?_⟩
      change c • qft.vacuum = ψ
      exact hc.symm
    rw [WightmanRealization.IsCyclic, huniv]
    exact dense_univ

theorem onePoint_isCyclic_iff_finrank (qft : WightmanTheory FI H) :
    (onePointRealization qft).IsCyclic ↔ Module.finrank ℂ H = 1 := by
  rw [onePoint_isCyclic_iff]
  have hne : qft.vacuum ≠ 0 := by
    intro h
    have hn := qft.vacuum_norm
    rw [h, norm_zero] at hn
    exact zero_ne_one hn
  constructor
  · intro h
    exact (finrank_eq_one_iff_of_ne_zero' qft.vacuum hne).mpr fun w => by
      obtain ⟨c, hc⟩ := h w
      exact ⟨c, hc.symm⟩
  · intro h ψ
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' qft.vacuum hne).mp h ψ
    exact ⟨c, hc.symm⟩

theorem not_line_of_hasMassGap (qft : WightmanTheory FI H) {Δ : ℝ} (hgap : qft.hasMassGap Δ) :
    ¬ ∀ ψ : H, ∃ c : ℂ, ψ = c • qft.vacuum := by
  intro hline
  obtain ⟨hΔ, -, hne⟩ := hgap
  let E := qft.spectralMeasureH.pvm
  apply hne
  apply OrthogonalProjection.ext_toClm
  apply ContinuousLinearMap.ext
  intro ψ
  obtain ⟨c, rfl⟩ := hline ψ
  have hd : Ici Δ ∩ ({0} : Set ℝ) = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_Ici, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
    intro hx h0
    rw [h0] at hx
    exact absurd hx (not_le.mpr hΔ)
  have hzero : (E.proj (Ici Δ) measurableSet_Ici).toClm qft.vacuum = 0 := by
    have hi := E.proj_inter (Ici Δ) {0} measurableSet_Ici (measurableSet_singleton 0)
    have hempty : E.proj (Ici Δ ∩ {0}) (measurableSet_Ici.inter (measurableSet_singleton 0)) =
        OrthogonalProjection.zero :=
      (E.proj_congr hd _ MeasurableSet.empty).trans E.proj_empty
    rw [hempty] at hi
    have := congrArg (fun T : H →L[ℂ] H => T qft.vacuum) hi
    simp only [ContinuousLinearMap.comp_apply] at this
    rw [vacuum_mem_zero qft] at this
    exact this.symm
  change (E.proj (Ici Δ) measurableSet_Ici).toClm (c • qft.vacuum) = _
  rw [map_smul, hzero, smul_zero]
  rfl

theorem onePoint_not_cyclic (qft : WightmanTheory FI H) {Δ : ℝ} (hgap : qft.hasMassGap Δ) :
    ¬ (onePointRealization qft).IsCyclic :=
  fun h => not_line_of_hasMassGap qft hgap ((onePoint_isCyclic_iff qft).mp h)

end PhysProof.WightmanTie
