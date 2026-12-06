import PhysProof.Physics.QFT.FreeField.FreeScalarCPTWitness
import PhysProof.Physics.QFT.HKClustering.WightmanFreeRealization
import PhysProof.Physics.QFT.FreeField.FreeScalarTranslationSpectrum
import PhysProof.Analysis.SpectralTheory.BoundedBorelIntegration
import PhysProof.Util.AssertPureKernel

/-! The CPT conclusion for the repo's own free scalar Wightman theory — `cpt_theorem` (`Axioms/CPTTheorem.lean`) is stated in conditional form: it takes a `CPTOperator` with vacuum. -/

noncomputable section

namespace PhysProof.FreeScalarCPTWightman

open BoseFockSpace

variable (m : ℝ) (hm : 0 < m)

theorem poincareRep_eq (g : PoincareCover) :
    (freeScalarField m hm).poincareRep g = FockAntiunitary.poincare m hm g :=
  WightmanTie.freeWightman_rep_eq m hm g

theorem poincareRep_apply (g : PoincareCover) (x : ScalarFockSpace m hm) :
    (freeScalarField m hm).poincareRep g x = FockAntiunitary.poincare m hm g x :=
  congrArg (fun T => T x) (poincareRep_eq m hm g)

theorem cpt_vacuum :
    (FreeScalarCPT.operator m hm).toFun (freeScalarField m hm).vacuum =
      (freeScalarField m hm).vacuum :=
  FreeScalarCPT.vacuum_fixed m hm

theorem cpt_domain :
    ∀ (v : ScalarFockSpace m hm), v ∈ (freeScalarField m hm).commonDomain →
      (FreeScalarCPT.operator m hm).toFun v ∈ (freeScalarField m hm).commonDomain :=
  fun v hv => (FreeScalarCPT.domain_iff m hm v).mpr hv

theorem cpt_poincare (g : PoincareCover) (v : ScalarFockSpace m hm) :
    (FreeScalarCPT.operator m hm).toFun ((freeScalarField m hm).poincareRep g v) =
      (freeScalarField m hm).poincareRep (-g.1, g.2) ((FreeScalarCPT.operator m hm).toFun v) :=
  (congrArg (FreeScalarCPT.operator m hm).toFun (poincareRep_apply m hm g v)).trans
    ((FreeScalarCPT.poincare_reversal m hm g v).trans
      (poincareRep_apply m hm (-g.1, g.2) _).symm)

theorem cpt_intertwine :
    ∀ (a : MinkowskiSpace) (v : ScalarFockSpace m hm), v ∈ (freeScalarField m hm).commonDomain →
      (FreeScalarCPT.operator m hm).toFun ((freeScalarField m hm).poincareRep (a, 1) v) =
      (freeScalarField m hm).poincareRep ((-a : MinkowskiSpace), 1)
        ((FreeScalarCPT.operator m hm).toFun v) :=
  fun a v _ => cpt_poincare m hm (a, 1) v

theorem cpt_field (f : SchwartzSpace4) (x : (freeScalarField m hm).commonDomain) :
    (FreeScalarCPT.operator m hm).toFun
        ((freeScalarField m hm).fieldMap () f x : ScalarFockSpace m hm) =
      ((freeScalarField m hm).fieldMap () (PauliJordan.reflect f)
        ⟨(FreeScalarCPT.operator m hm).toFun x, cpt_domain m hm x x.2⟩ : ScalarFockSpace m hm) :=
  FreeScalarCPT.field_reflection m hm f x.2

theorem cpt_conclusion_freeScalarField :
    ∃ (Θ : CPTOperator (ScalarFockSpace m hm)),
      Θ.toFun (freeScalarField m hm).vacuum = (freeScalarField m hm).vacuum ∧
      (∀ (v : ScalarFockSpace m hm), v ∈ (freeScalarField m hm).commonDomain →
        Θ.toFun v ∈ (freeScalarField m hm).commonDomain) ∧
      (∀ (a : MinkowskiSpace) (v : ScalarFockSpace m hm),
        v ∈ (freeScalarField m hm).commonDomain →
        Θ.toFun ((freeScalarField m hm).poincareRep (a, 1) v) =
        (freeScalarField m hm).poincareRep ((-a : MinkowskiSpace), 1) (Θ.toFun v)) :=
  cpt_theorem (freeScalarField m hm) (FreeScalarCPT.operator m hm)
    (cpt_vacuum m hm) (cpt_domain m hm) (cpt_intertwine m hm)

example : type_of% (cpt_conclusion_freeScalarField m hm) =
    type_of% (cpt_theorem (freeScalarField m hm) (FreeScalarCPT.operator m hm)
      (cpt_vacuum m hm) (cpt_domain m hm) (cpt_intertwine m hm)) := rfl

theorem cpt_translation_intertwining_freeScalarField :
    ∃ (Θ : CPTOperator (ScalarFockSpace m hm)),
      ∀ (a : MinkowskiSpace) (v : ScalarFockSpace m hm),
        v ∈ (freeScalarField m hm).commonDomain →
        Θ.toFun ((freeScalarField m hm).poincareRep (a, 1) v) =
        (freeScalarField m hm).poincareRep ((-a : MinkowskiSpace), 1) (Θ.toFun v) :=
  cpt_implies_equal_masses (freeScalarField m hm) (FreeScalarCPT.operator m hm)
    (cpt_intertwine m hm)

theorem poincare_translation_comp (x y : MinkowskiSpace) (Ψ : ScalarFockSpace m hm) :
    FockAntiunitary.poincare m hm (x, 1) (FockAntiunitary.poincare m hm (y, 1) Ψ) =
      FockAntiunitary.poincare m hm (x + y, 1) Ψ := by
  have he : (⟨x, (1 : SL2C)⟩ * ⟨y, 1⟩ : PoincareCover) = (x + y, 1) := by
    change (⟨x + lorentzAction (sl2c_to_lorentz 1) y, (1 : SL2C) * 1⟩ : PoincareCover) = _
    simp [lorentzAction, map_one, RestrictedLorentzGroup.one_val, Matrix.one_mulVec]
  have h := FockAntiunitary.poincare_mul m hm (x, 1) (y, 1)
  rw [he] at h
  rw [h]
  rfl

theorem cpt_theorem_hypotheses_satisfiable_freeScalarField :
    (freeScalarField m hm).isNontrivial ∧
    (freeScalarField m hm).hasMassGap (2 * Real.pi * m) ∧
    (∃ (a : MinkowskiSpace) (v : ScalarFockSpace m hm),
      v ≠ 0 ∧ v ∈ (freeScalarField m hm).commonDomain ∧
        (freeScalarField m hm).poincareRep (a, 1) v ≠ v) ∧
    (FreeScalarCPT.operator m hm).toFun (freeScalarField m hm).vacuum =
      (freeScalarField m hm).vacuum ∧
    (∀ (v : ScalarFockSpace m hm), v ∈ (freeScalarField m hm).commonDomain →
      (FreeScalarCPT.operator m hm).toFun v ∈ (freeScalarField m hm).commonDomain) ∧
    (∀ (a : MinkowskiSpace) (v : ScalarFockSpace m hm),
      v ∈ (freeScalarField m hm).commonDomain →
      (FreeScalarCPT.operator m hm).toFun ((freeScalarField m hm).poincareRep (a, 1) v) =
      (freeScalarField m hm).poincareRep ((-a : MinkowskiSpace), 1)
        ((FreeScalarCPT.operator m hm).toFun v)) := by
  obtain ⟨_, Ψ, hΨ0, hΨD, hmove, _⟩ := FreeScalarTranslationSpectrum.temporal_motion_control m hm
  refine ⟨WightmanTie.freeWightman_isNontrivial m hm, WightmanTie.freeWightman_hasMassGap m hm,
    ⟨Pi.single 0 (1 / (2 * m)), Ψ, hΨ0, hΨD, ?_⟩, cpt_vacuum m hm, cpt_domain m hm,
    cpt_intertwine m hm⟩
  exact fun h => hmove ((poincareRep_apply m hm _ Ψ).symm.trans h)

theorem naive_intertwine_false :
    ¬ ∀ (a : MinkowskiSpace) (v : ScalarFockSpace m hm),
      v ∈ (freeScalarField m hm).commonDomain →
      (FreeScalarCPT.operator m hm).toFun ((freeScalarField m hm).poincareRep (a, 1) v) =
      (freeScalarField m hm).poincareRep (a, 1) ((FreeScalarCPT.operator m hm).toFun v) := by
  intro hnaive
  obtain ⟨_, Ψ, _, hΨD, hmove, _⟩ := FreeScalarTranslationSpectrum.temporal_motion_control m hm
  set Θ := FreeScalarCPT.operator m hm with hΘ
  set a : MinkowskiSpace := Pi.single 0 (1 / (2 * m) / 2) with ha
  have hvD : Θ.toFun Ψ ∈ (freeScalarField m hm).commonDomain := cpt_domain m hm Ψ hΨD
  have hn := hnaive a (Θ.toFun Ψ) hvD
  rw [cpt_intertwine m hm a _ hvD, Θ.involution Ψ] at hn
  have hn' : FockAntiunitary.poincare m hm (-a, 1) Ψ = FockAntiunitary.poincare m hm (a, 1) Ψ :=
    (poincareRep_apply m hm _ Ψ).symm.trans (hn.trans (poincareRep_apply m hm _ Ψ))
  have h2 := congrArg (FockAntiunitary.poincare m hm (a, 1)) hn'
  rw [poincare_translation_comp, poincare_translation_comp, add_neg_cancel] at h2
  have hz : FockAntiunitary.poincare m hm ((0 : MinkowskiSpace), (1 : SL2C)) Ψ = Ψ :=
    congrArg (fun T => T Ψ) (FockAntiunitary.poincare_one m hm)
  have haa : a + a = Pi.single 0 (1 / (2 * m)) := by
    rw [ha, ← Pi.single_add, add_halves]
  rw [hz, haa] at h2
  exact hmove h2.symm

theorem pvm_eq :
    (freeScalarField m hm).spectralMeasureH.pvm = FredenhagenFreeNet.energyPVM m hm :=
  WightmanTie.freeWightman_pvm_eq m hm

theorem pvm_hasGap :
    (freeScalarField m hm).spectralMeasureH.pvm.HasGap (2 * Real.pi * m) :=
  WightmanTie.freeWightman_hasMassGap m hm

theorem proj_union_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (E : BorelPVM H) {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : Disjoint S T)
    (h0S : E.proj S hS = OrthogonalProjection.zero)
    (h0T : E.proj T hT = OrthogonalProjection.zero) :
    E.proj (S ∪ T) (hS.union hT) = OrthogonalProjection.zero := by
  apply DirectSumBorelPVM.projection_ext
  ext x
  rw [E.proj_pair_add hS hT hST x, h0S, h0T]
  simp [OrthogonalProjection.zero]

theorem window_proj_ne_zero {ε : ℝ} (hε : 0 < ε) :
    (freeScalarField m hm).spectralMeasureH.pvm.proj
      (Set.Icc (2 * Real.pi * m) (2 * Real.pi * m + ε)) measurableSet_Icc ≠
      OrthogonalProjection.zero := by
  intro hW
  set E := (freeScalarField m hm).spectralMeasureH.pvm with hE
  set M := 2 * Real.pi * m with hMdef
  have hM : 0 < M := by positivity
  obtain ⟨_, hlow, hhigh⟩ := pvm_hasGap m hm
  have hgap' : E.HasGap (M + ε) := by
    refine ⟨by linarith, ?_, ?_⟩
    · intro S hS hsub
      have hA : E.proj (S ∩ Set.Iio M) (hS.inter measurableSet_Iio) =
          OrthogonalProjection.zero :=
        hlow _ _ (fun x hx => ⟨(hsub hx.1).1, hx.2⟩)
      have hB : E.proj (S ∩ Set.Ici M) (hS.inter measurableSet_Ici) =
          OrthogonalProjection.zero :=
        BorelPVM.proj_subset_zero E _ measurableSet_Icc
          (fun x hx => ⟨hx.2, (hsub hx.1).2.le⟩) hW
      have hdisj : Disjoint (S ∩ Set.Iio M) (S ∩ Set.Ici M) :=
        Set.disjoint_left.mpr (fun x hx hx' =>
          (not_le.mpr (Set.mem_Iio.mp hx.2)) (Set.mem_Ici.mp hx'.2))
      have hU := proj_union_zero E _ _ hdisj hA hB
      have hSU : S ∩ Set.Iio M ∪ S ∩ Set.Ici M = S := by
        rw [← Set.inter_union_distrib_left, Set.Iio_union_Ici, Set.inter_univ]
      rwa [E.proj_congr hSU _ hS] at hU
    · intro hzero
      apply hhigh
      have hIoi : E.proj (Set.Ioi (M + ε)) measurableSet_Ioi = OrthogonalProjection.zero :=
        BorelPVM.proj_subset_zero E _ measurableSet_Ici Set.Ioi_subset_Ici_self hzero
      have hdisj : Disjoint (Set.Icc M (M + ε)) (Set.Ioi (M + ε)) :=
        Set.disjoint_left.mpr (fun x hx hx' => (not_lt.mpr hx.2) hx')
      have hU := proj_union_zero E _ _ hdisj hW hIoi
      rwa [E.proj_congr (Set.Icc_union_Ioi_eq_Ici (by linarith)) _ measurableSet_Ici] at hU
  have := (WightmanTie.freeWightman_hasMassGap_iff m hm).mp hgap'
  linarith [this.2]

theorem energyPVM_mem_domain (S : Set ℝ) (hS : MeasurableSet S)
    {w : ScalarFockSpace m hm} (hw : w ∈ scalarFPDomain m hm) :
    ((FredenhagenFreeNet.energyPVM m hm).proj S hS).toClm w ∈ scalarFPDomain m hm := by
  obtain ⟨N, hN⟩ := hw
  refine ⟨N, fun n hn => ?_⟩
  change (((ScalarJointSpectralConstruction.sectorPVM m n).marginalPVMB 0).proj S hS).toClm
    (w.1 n) = 0
  rw [hN n hn]
  exact map_zero _

theorem window_vector_exists {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ScalarFockSpace m hm, v ≠ 0 ∧ v ∈ (freeScalarField m hm).commonDomain ∧
      ((freeScalarField m hm).spectralMeasureH.pvm.proj
        (Set.Icc (2 * Real.pi * m) (2 * Real.pi * m + ε)) measurableSet_Icc).toClm v = v := by
  have hne := window_proj_ne_zero m hm hε
  rw [pvm_eq] at hne ⊢
  set P := (FredenhagenFreeNet.energyPVM m hm).proj
    (Set.Icc (2 * Real.pi * m) (2 * Real.pi * m + ε)) measurableSet_Icc with hP
  have hex : ∃ w ∈ scalarFPDomain m hm, P.toClm w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hne
    apply DirectSumBorelPVM.projection_ext
    have hfun : (P.toClm : ScalarFockSpace m hm → ScalarFockSpace m hm) = fun _ => 0 :=
      Continuous.ext_on (BoseFockSpace.finiteParticle_dense (OneParticleSpace m hm))
        P.toClm.continuous continuous_const (fun w hw => hcon w hw)
    ext w
    exact congrFun hfun w
  obtain ⟨w, hw, hPw⟩ := hex
  exact ⟨P.toClm w, hPw, energyPVM_mem_domain m hm _ _ hw, P.apply_apply w⟩

theorem cpt_window_freeScalarField {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ScalarFockSpace m hm, v ≠ 0 ∧ v ∈ (freeScalarField m hm).commonDomain ∧
      ((freeScalarField m hm).spectralMeasureH.pvm.proj
        (Set.Icc (2 * Real.pi * m) (2 * Real.pi * m + ε)) measurableSet_Icc).toClm v = v ∧
      (FreeScalarCPT.operator m hm).toFun v ∈ (freeScalarField m hm).commonDomain ∧
      ‖(FreeScalarCPT.operator m hm).toFun v‖ = ‖v‖ ∧
      ((freeScalarField m hm).spectralMeasureH.pvm.proj
        (Set.Icc (2 * Real.pi * m) (2 * Real.pi * m + ε)) measurableSet_Icc).toClm
          ((FreeScalarCPT.operator m hm).toFun v) = (FreeScalarCPT.operator m hm).toFun v := by
  obtain ⟨v, hv0, hvD, hvs⟩ := window_vector_exists m hm hε
  exact ⟨v, hv0, hvD, hvs, cpt_preserves_mass_gap (freeScalarField m hm) (2 * Real.pi * m)
    (pvm_hasGap m hm) (FreeScalarCPT.operator m hm) (cpt_intertwine m hm) (cpt_domain m hm)
    ε hε v hvD hvs⟩

theorem hasMassGap_mass_parameter : (freeScalarField m hm).hasMassGap m :=
  (WightmanTie.freeWightman_hasMassGap_iff m hm).mpr ⟨hm, by nlinarith [Real.pi_gt_three]⟩

theorem window_at_mass_parameter_empty {ε : ℝ} (hsmall : m + ε < 2 * Real.pi * m) :
    (freeScalarField m hm).spectralMeasureH.pvm.proj (Set.Icc m (m + ε)) measurableSet_Icc =
      OrthogonalProjection.zero :=
  (pvm_hasGap m hm).2.1 _ _ (fun _ hx => ⟨lt_of_lt_of_le hm hx.1, lt_of_le_of_lt hx.2 hsmall⟩)

theorem window_at_mass_parameter_zero {ε : ℝ} (hsmall : m + ε < 2 * Real.pi * m)
    (v : ScalarFockSpace m hm)
    (hv : ((freeScalarField m hm).spectralMeasureH.pvm.proj (Set.Icc m (m + ε))
      measurableSet_Icc).toClm v = v) : v = 0 := by
  rw [window_at_mass_parameter_empty m hm hsmall] at hv
  exact hv.symm

example : ∃ (Θ : CPTOperator (ScalarFockSpace 1 one_pos)),
    Θ.toFun (freeScalarField 1 one_pos).vacuum = (freeScalarField 1 one_pos).vacuum ∧
    (∀ (v : ScalarFockSpace 1 one_pos), v ∈ (freeScalarField 1 one_pos).commonDomain →
      Θ.toFun v ∈ (freeScalarField 1 one_pos).commonDomain) ∧
    (∀ (a : MinkowskiSpace) (v : ScalarFockSpace 1 one_pos),
      v ∈ (freeScalarField 1 one_pos).commonDomain →
      Θ.toFun ((freeScalarField 1 one_pos).poincareRep (a, 1) v) =
      (freeScalarField 1 one_pos).poincareRep ((-a : MinkowskiSpace), 1) (Θ.toFun v)) :=
  cpt_conclusion_freeScalarField 1 one_pos

example : ∃ v : ScalarFockSpace 1 one_pos, v ≠ 0 ∧
    ((freeScalarField 1 one_pos).spectralMeasureH.pvm.proj
      (Set.Icc (2 * Real.pi * 1) (2 * Real.pi * 1 + 1)) measurableSet_Icc).toClm
        ((FreeScalarCPT.operator 1 one_pos).toFun v) =
      (FreeScalarCPT.operator 1 one_pos).toFun v := by
  obtain ⟨v, hv0, _, _, _, _, hw⟩ := cpt_window_freeScalarField 1 one_pos one_pos
  exact ⟨v, hv0, hw⟩

example : (freeScalarField 1 one_pos).spectralMeasureH.pvm.proj (Set.Icc 1 (1 + 1))
    measurableSet_Icc = OrthogonalProjection.zero :=
  window_at_mass_parameter_empty 1 one_pos (by nlinarith [Real.pi_gt_three])

assert_pure_kernel poincareRep_eq
assert_pure_kernel poincareRep_apply
assert_pure_kernel cpt_vacuum
assert_pure_kernel cpt_domain
assert_pure_kernel cpt_poincare
assert_pure_kernel cpt_intertwine
assert_pure_kernel cpt_field
assert_pure_kernel cpt_conclusion_freeScalarField
assert_pure_kernel cpt_translation_intertwining_freeScalarField
assert_pure_kernel poincare_translation_comp
assert_pure_kernel cpt_theorem_hypotheses_satisfiable_freeScalarField
assert_pure_kernel naive_intertwine_false
assert_pure_kernel pvm_eq
assert_pure_kernel pvm_hasGap
assert_pure_kernel proj_union_zero
assert_pure_kernel window_proj_ne_zero
assert_pure_kernel energyPVM_mem_domain
assert_pure_kernel window_vector_exists
assert_pure_kernel cpt_window_freeScalarField
assert_pure_kernel hasMassGap_mass_parameter
assert_pure_kernel window_at_mass_parameter_empty
assert_pure_kernel window_at_mass_parameter_zero

end PhysProof.FreeScalarCPTWightman
