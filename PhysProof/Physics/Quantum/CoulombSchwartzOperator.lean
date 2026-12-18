import PhysProof.Physics.Quantum.CoulombDomain

/-! A densely defined Coulomb operator on the Schwartz domain — The domain is the image of Schwartz functions in L²(ℝ³). -/

noncomputable section
namespace PhysProof.HydrogenForm
open MeasureTheory CoulombAtom LineDeriv
open scoped LineDeriv ContDiff

theorem second_lineDeriv_eq (f : SchwartzMap Space ℂ) (v x : Space) :
    lineDeriv ℝ (fun y => lineDeriv ℝ f y v) x v = (∂_{v} (∂_{v} f)) x := by
  have he : (fun y => lineDeriv ℝ f y v) =
      (fun y => (∂_{v} f : SchwartzMap Space ℂ) y) := by
    funext y
    exact (SchwartzMap.lineDerivOp_apply v f y).symm
  rw [he]
  exact (SchwartzMap.lineDerivOp_apply v (∂_{v} f) x).symm

def coulombActionLinear (Z : ℝ) : SchwartzMap Space ℂ →ₗ[ℂ] (Space → ℂ) where
  toFun := coulombAction Z
  map_add' f g := by
    funext x
    simp only [coulombAction, second_lineDeriv_eq, lineDerivOp_add,
      SchwartzMap.add_apply, Finset.sum_add_distrib, Pi.add_apply]
    simp only [Complex.real_smul]
    ring
  map_smul' c f := by
    simp only [RingHom.id_apply]
    funext x
    simp only [coulombAction, second_lineDeriv_eq, lineDerivOp_smul,
      SchwartzMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      ← Finset.mul_sum, Complex.real_smul]
    ring

def coulombTestAction (Z : ℝ) : SchwartzMap Space ℂ →ₗ[ℂ] CoulombHilbert where
  toFun f := (coulombAction_memLp Z f).toLp (coulombAction Z f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(coulombAction_memLp Z (f + g)).coeFn_toLp,
      (coulombAction_memLp Z f).coeFn_toLp, (coulombAction_memLp Z g).coeFn_toLp,
      Lp.coeFn_add ((coulombAction_memLp Z f).toLp _) ((coulombAction_memLp Z g).toLp _)]
      with x hfg hf hg ha
    rw [hfg, ha, Pi.add_apply, hf, hg]
    exact congrFun ((coulombActionLinear Z).map_add f g) x
  map_smul' c f := by
    simp only [RingHom.id_apply]
    apply Lp.ext
    filter_upwards [(coulombAction_memLp Z (c • f)).coeFn_toLp,
      (coulombAction_memLp Z f).coeFn_toLp,
      Lp.coeFn_smul c ((coulombAction_memLp Z f).toLp _)] with x hcf hf hs
    rw [hcf, hs, Pi.smul_apply, hf]
    exact congrFun ((coulombActionLinear Z).map_smul c f) x

theorem coulombTestAction_ae (Z : ℝ) (f : SchwartzMap Space ℂ) :
    (coulombTestAction Z f : Space → ℂ) =ᵐ[volume] coulombAction Z f :=
  (coulombAction_memLp Z f).coeFn_toLp

def schwartzEmbedding : SchwartzMap Space ℂ →ₗ[ℂ] CoulombHilbert :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Space)).toLinearMap

def schwartzDomainEquiv : SchwartzMap Space ℂ ≃ₗ[ℂ] schwartzEmbedding.range :=
  LinearEquiv.ofInjective schwartzEmbedding (SchwartzMap.injective_toLp (p := 2) (by norm_num) volume)

def coulombSchwartzOperator (Z : ℝ) : UnboundedOperator CoulombHilbert where
  domain := schwartzEmbedding.range
  domain_dense := by
    exact SchwartzMap.denseRange_toLpCLM (F := ℂ) (μ := (volume : Measure Space))
      (p := 2) (by norm_num)
  toFun := (coulombTestAction Z).comp schwartzDomainEquiv.symm.toLinearMap

theorem coulombSchwartzOperator_apply (Z : ℝ) (f : SchwartzMap Space ℂ) :
    (coulombSchwartzOperator Z).toFun (schwartzDomainEquiv f) = coulombTestAction Z f := by
  change coulombTestAction Z (schwartzDomainEquiv.symm (schwartzDomainEquiv f)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem coulombSchwartzOperator_realizes (Z : ℝ) :
    RealizesCoulomb Z (coulombSchwartzOperator Z) := by
  intro f
  refine ⟨LinearMap.mem_range_self schwartzEmbedding f, ?_⟩
  change ((coulombSchwartzOperator Z).toFun (schwartzDomainEquiv f) : Space → ℂ)
    =ᵐ[volume] coulombAction Z f
  rw [coulombSchwartzOperator_apply]
  exact coulombTestAction_ae Z f

theorem RealizesCoulomb.extends_schwartz {Z : ℝ} {T : UnboundedOperator CoulombHilbert}
    (hT : RealizesCoulomb Z T) : T.IsExtensionOf (coulombSchwartzOperator Z) := by
  rintro p ⟨x, rfl⟩
  obtain ⟨f, rfl⟩ := schwartzDomainEquiv.surjective x
  obtain ⟨hf, hv⟩ := hT f
  refine ⟨⟨schwartzEmbedding f, hf⟩, ?_⟩
  apply Prod.ext
  · rfl
  · rw [coulombSchwartzOperator_apply]
    exact Lp.ext (hv.trans (coulombTestAction_ae Z f).symm)

theorem realizesCoulomb_iff_extends_schwartz (Z : ℝ) (T : UnboundedOperator CoulombHilbert) :
    RealizesCoulomb Z T ↔ T.IsExtensionOf (coulombSchwartzOperator Z) := by
  refine ⟨RealizesCoulomb.extends_schwartz, ?_⟩
  intro hT f
  have hp : (schwartzEmbedding f, coulombTestAction Z f) ∈
      (coulombSchwartzOperator Z).graph := by
    refine ⟨schwartzDomainEquiv f, ?_⟩
    apply Prod.ext
    · rfl
    · exact coulombSchwartzOperator_apply Z f
  obtain ⟨y, hy⟩ := hT hp
  have he : (y : CoulombHilbert) = schwartzEmbedding f := congrArg Prod.fst hy
  have hf : schwartzEmbedding f ∈ T.domain := he ▸ y.property
  refine ⟨hf, ?_⟩
  have he' : y = ⟨schwartzEmbedding f, hf⟩ := Subtype.ext he
  rw [he'] at hy
  have hv := congrArg Prod.snd hy
  change T.toFun ⟨schwartzEmbedding f, hf⟩ = coulombTestAction Z f at hv
  change (T.toFun ⟨schwartzEmbedding f, hf⟩ : Space → ℂ) =ᵐ[volume] _
  rw [hv]
  exact coulombTestAction_ae Z f

def coulombControlBump : ContDiffBump (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def coulombControl : SchwartzMap Space ℂ :=
  (coulombControlBump.hasCompactSupport.comp_left (g := Complex.ofReal) (by rfl)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp coulombControlBump.contDiff)

theorem coulombControl_center :
    coulombControl (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 1 := by
  have h : coulombControlBump (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 1 :=
    coulombControlBump.one_of_mem_closedBall (by simp [coulombControlBump])
  change (coulombControlBump _ : ℂ) = 1
  rw [h, Complex.ofReal_one]

theorem coulombControl_nonzero : schwartzEmbedding coulombControl ≠ 0 := by
  intro h
  have hf : coulombControl = 0 := (SchwartzMap.injective_toLp (p := 2) (by norm_num) volume)
    (h.trans (map_zero schwartzEmbedding).symm)
  have hc := coulombControl_center
  rw [hf] at hc
  simp at hc

theorem coulomb_charge_control :
    coulombAction 2 coulombControl (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ≠
      coulombAction 1 coulombControl (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
  simp only [coulombAction, coulombControl_center]
  norm_num [PiLp.norm_single, Complex.real_smul]

theorem coulombAction_continuousOn (Z : ℝ) (f : SchwartzMap Space ℂ) :
    ContinuousOn (coulombAction Z f) ({0}ᶜ : Set Space) := by
  intro x hx
  have hx0 : x ≠ 0 := by simpa using hx
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  have hd (a : Fin 3) : Continuous (fun y =>
      (∂_{EuclideanSpace.single a (1 : ℝ)}
        (∂_{EuclideanSpace.single a (1 : ℝ)} f) : SchwartzMap Space ℂ) y) :=
    SchwartzMap.continuous _
  have hf := f.continuous.continuousAt (x := x)
  change ContinuousWithinAt (fun y => coulombAction Z f y) _ x
  simp only [coulombAction, second_lineDeriv_eq, Complex.real_smul]
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := assumption)

theorem coulombTestAction_charge_control :
    coulombTestAction 2 coulombControl ≠ coulombTestAction 1 coulombControl := by
  intro h
  have ha : coulombAction 2 coulombControl =ᵐ[volume] coulombAction 1 coulombControl :=
    (coulombTestAction_ae 2 coulombControl).symm.trans
      ((show (coulombTestAction 2 coulombControl : Space → ℂ) =ᵐ[volume]
          (coulombTestAction 1 coulombControl : Space → ℂ) from by rw [h]).trans
        (coulombTestAction_ae 1 coulombControl))
  have he := Measure.eqOn_open_of_ae_eq (μ := volume) (ae_restrict_of_ae ha)
    isClosed_singleton.isOpen_compl
    (coulombAction_continuousOn 2 coulombControl)
    (coulombAction_continuousOn 1 coulombControl)
  apply coulomb_charge_control
  apply he
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  intro hz
  have := congrArg (fun x : Space => x 0) hz
  norm_num [EuclideanSpace.single] at this

example : RealizesCoulomb 1 (coulombSchwartzOperator 1) :=
  coulombSchwartzOperator_realizes 1
assert_pure_kernel second_lineDeriv_eq
assert_pure_kernel coulombActionLinear
assert_pure_kernel coulombTestAction
assert_pure_kernel schwartzDomainEquiv
assert_pure_kernel coulombSchwartzOperator
assert_pure_kernel coulombSchwartzOperator_apply
assert_pure_kernel coulombSchwartzOperator_realizes
assert_pure_kernel RealizesCoulomb.extends_schwartz
assert_pure_kernel realizesCoulomb_iff_extends_schwartz
assert_pure_kernel coulombControl_center
assert_pure_kernel coulombControl_nonzero
assert_pure_kernel coulomb_charge_control
assert_pure_kernel coulombAction_continuousOn
assert_pure_kernel coulombTestAction_charge_control
end PhysProof.HydrogenForm
