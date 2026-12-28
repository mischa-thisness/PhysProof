import PhysProof.Physics.QFT.Antiparticles.ChargedTheory
import PhysProof.Physics.QFT.FreeField.FockJointSpectralMeasure

/-! Free Charged Particles — Waves with a measurable energy and charge give a charged theory on Fock space, and its speed limit holds if two overlaps of waves cancel wherever light can't connect the devices. -/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate

namespace PhysProof.Antiparticles
open BoseFockSpace SymmetricL2Realization FockJointSpectralMeasure

section operators

variable {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]

def create (f : h) : finiteParticle h →ₗ[ℂ] finiteParticle h where
  toFun x := ⟨creation h f x, creation_mem_finiteParticle h f x.2⟩
  map_add' x y := Subtype.ext (creation_add_of_finite h f x.2 y.2)
  map_smul' c x := Subtype.ext (BoseFockSpace.creation_smul_of_finite f c x.2)

def destroy (f : h) : finiteParticle h →ₗ[ℂ] finiteParticle h where
  toFun x := ⟨annihilation h f x, annihilation_mem_finiteParticle h f x.2⟩
  map_add' x y := Subtype.ext (annihilation_add_of_finite h f x.2 y.2)
  map_smul' c x := Subtype.ext (annihilation_smul_of_finite f c x.2)

theorem create_comm (f g : h) : create f ∘ₗ create g = create g ∘ₗ create f :=
  LinearMap.ext fun x => Subtype.ext (creation_comm f g x.2)

theorem destroy_comm (f g : h) : destroy f ∘ₗ destroy g = destroy g ∘ₗ destroy f :=
  LinearMap.ext fun x => Subtype.ext (annihilation_comm f g x.2)

theorem destroy_create (f g : h) :
    destroy f ∘ₗ create g = create g ∘ₗ destroy f + (inner ℂ f g : ℂ) • LinearMap.id := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  have := ccr h f g x x.2
  rw [sub_eq_iff_eq_add'] at this
  exact this

theorem field_commutator (u v u' v' : h) :
    (destroy u + create v) ∘ₗ (create u' + destroy v') =
      (create u' + destroy v') ∘ₗ (destroy u + create v) +
        (inner ℂ u u' - inner ℂ v' v : ℂ) • LinearMap.id := by
  simp only [LinearMap.add_comp, LinearMap.comp_add, destroy_create, create_comm v u',
    destroy_comm u v', sub_smul]
  abel

theorem field_comm {u v u' v' : h} (h1 : inner ℂ u v' = inner ℂ u' v) :
    (destroy u + create v) ∘ₗ (destroy u' + create v') =
      (destroy u' + create v') ∘ₗ (destroy u + create v) := by
  simp only [LinearMap.add_comp, LinearMap.comp_add, destroy_create, create_comm v v',
    destroy_comm u u', h1]
  abel

end operators

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure FreeCharge (X Dev : Type*) [PseudoMetricSpace X] {α : Type*} [MeasurableSpace α]
    (ν : Measure α) where
  freq : α → ℝ
  unit : α → ℝ
  measurable_freq : Measurable freq
  measurable_unit : Measurable unit
  place : Dev → Set X
  particle : Dev → Lp ℂ 2 ν
  antiparticle : Dev → Lp ℂ 2 ν
  particle_unit (d : Dev) : ∀ᵐ p ∂ν, particle d p = 0 ∨ unit p = 1
  antiparticle_unit (d : Dev) : ∀ᵐ p ∂ν, antiparticle d p = 0 ∨ unit p = -1

namespace FreeCharge

variable {X Dev : Type*} [PseudoMetricSpace X] {α : Type*} [MeasurableSpace α]
  {ν : Measure α} [SigmaFinite ν] (F : FreeCharge X Dev ν)

def observables : Fin 4 → α → ℝ := ![F.freq, F.unit, 0, 0]

omit [SigmaFinite ν] in
theorem measurable_observables (i : Fin 4) : Measurable (F.observables i) := by
  fin_cases i
  · exact F.measurable_freq
  · exact F.measurable_unit
  · exact measurable_const
  · exact measurable_const

def spectrum : BorelPVM4 (BoseFockSpace (Lp ℂ 2 ν)) :=
  pvm ν F.observables F.measurable_observables

def wave (t : ℝ) : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ν := phaseIsometry ν F.freq F.measurable_freq t

def turn (s : ℝ) : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ν := phaseIsometry ν F.unit F.measurable_unit s

theorem energy_expOp (t : ℝ) :
    (F.spectrum.marginalPVMB 0).expOp t = secondQuantization (Lp ℂ 2 ν) (F.wave t) :=
  expOp_eq_secondQuantization ν F.observables F.measurable_observables 0 t

theorem charge_expOp (s : ℝ) :
    (F.spectrum.marginalPVMB 1).expOp s = secondQuantization (Lp ℂ 2 ν) (F.turn s) :=
  expOp_eq_secondQuantization ν F.observables F.measurable_observables 1 s

omit [SigmaFinite ν] in
theorem wave_turn (t s : ℝ) : (F.wave t).comp (F.turn s) = (F.turn s).comp (F.wave t) := by
  refine LinearIsometry.ext fun f => Lp.ext ?_
  filter_upwards [UnboundedOperator.phaseL2_coeFn F.freq F.measurable_freq t (F.turn s f),
    UnboundedOperator.phaseL2_coeFn F.unit F.measurable_unit s f,
    UnboundedOperator.phaseL2_coeFn F.unit F.measurable_unit s (F.wave t f),
    UnboundedOperator.phaseL2_coeFn F.freq F.measurable_freq t f] with p h1 h2 h3 h4
  refine h1.trans (Eq.trans ?_ h3.symm)
  refine (congrArg (_ * ·) h2).trans (Eq.trans ?_ (congrArg (_ * ·) h4).symm)
  ring

omit [SigmaFinite ν] in
theorem turn_particle (d : Dev) (s : ℝ) :
    F.turn s (F.particle d) = Complex.exp (Complex.I * s) • F.particle d := by
  refine Lp.ext ?_
  filter_upwards [UnboundedOperator.phaseL2_coeFn F.unit F.measurable_unit s (F.particle d),
    Lp.coeFn_smul (Complex.exp (Complex.I * s)) (F.particle d), F.particle_unit d] with p h1 h2 h3
  refine h1.trans (Eq.trans ?_ h2.symm)
  rcases h3 with h | h
  · simp [h]
  · simp [UnboundedOperator.phaseSymbol, h]

omit [SigmaFinite ν] in
theorem turn_antiparticle (d : Dev) (s : ℝ) :
    F.turn s (F.antiparticle d) = Complex.exp (-(Complex.I * s)) • F.antiparticle d := by
  refine Lp.ext ?_
  filter_upwards [UnboundedOperator.phaseL2_coeFn F.unit F.measurable_unit s (F.antiparticle d),
    Lp.coeFn_smul (Complex.exp (-(Complex.I * s))) (F.antiparticle d),
    F.antiparticle_unit d] with p h1 h2 h3
  refine h1.trans (Eq.trans ?_ h2.symm)
  rcases h3 with h | h
  · simp [h]
  · simp [UnboundedOperator.phaseSymbol, h]

def theory : ChargedTheory X Dev (BoseFockSpace (Lp ℂ 2 ν)) where
  energy := F.spectrum.marginalPVMB 0
  charge := F.spectrum.marginalPVMB 1
  vacuum := vacuum (Lp ℂ 2 ν)
  domain := finiteParticle (Lp ℂ 2 ν)
  place := F.place
  emit d := create (F.particle d) + destroy (F.antiparticle d)
  absorb d := destroy (F.particle d) + create (F.antiparticle d)
  norm_vacuum := vacuum_norm _
  vacuum_mem := vacuum_mem_finiteParticle _
  dense_domain := finiteParticle_dense _
  energy_vacuum t := by rw [energy_expOp, secondQuantization_vacuum]
  charge_vacuum s := by rw [charge_expOp, secondQuantization_vacuum]
  energy_charge t s x := by
    rw [energy_expOp, charge_expOp, ← ContinuousLinearMap.comp_apply,
      ← secondQuantization_comp, wave_turn, secondQuantization_comp]
    rfl
  energy_mem t x hx := by
    rw [energy_expOp]
    exact secondQuantization_mem_finiteParticle _ _ hx
  charge_mem s x hx := by
    rw [charge_expOp]
    exact secondQuantization_mem_finiteParticle _ _ hx
  emit_adjoint d x y := by
    change inner ℂ (creation _ (F.particle d) (x : BoseFockSpace (Lp ℂ 2 ν)) +
        annihilation _ (F.antiparticle d) (x : BoseFockSpace (Lp ℂ 2 ν))) _ =
      inner ℂ _ (annihilation _ (F.particle d) (y : BoseFockSpace (Lp ℂ 2 ν)) +
        creation _ (F.antiparticle d) (y : BoseFockSpace (Lp ℂ 2 ν)))
    rw [inner_add_left, inner_add_right, creation_adjoint_of_finite _ x.2 y.2,
      annihilation_adjoint_of_finite _ x.2 y.2]
  emit_charge d s x := by
    have hx := secondQuantization_mem_finiteParticle (Lp ℂ 2 ν) (F.turn s) x.2
    have hc : (starRingEnd ℂ) (Complex.exp (-(Complex.I * s))) = Complex.exp (Complex.I * s) := by
      rw [← Complex.exp_conj]
      simp
    change (F.spectrum.marginalPVMB 1).expOp s
        (creation _ (F.particle d) (x : BoseFockSpace (Lp ℂ 2 ν)) +
          annihilation _ (F.antiparticle d) (x : BoseFockSpace (Lp ℂ 2 ν))) =
      Complex.exp (Complex.I * s) •
        (creation _ (F.particle d) ((F.spectrum.marginalPVMB 1).expOp s x) +
          annihilation _ (F.antiparticle d) ((F.spectrum.marginalPVMB 1).expOp s x))
    rw [charge_expOp, map_add, secondQuantization_creation _ _ _ x.2,
      secondQuantization_annihilation _ _ _ x.2, turn_particle, turn_antiparticle,
      creation_smul_left _ _ hx, annihilation_smul_left _ _ hx, hc, smul_add]

theorem absorbAt_eq (t : ℝ) (d : Dev) :
    F.theory.absorbAt t d =
      destroy (F.wave t (F.particle d)) + create (F.wave t (F.antiparticle d)) := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  have hx := F.theory.energy_mem (-t) x.2
  have he := ChargedTheory.expOp_neg_cancel F.theory.energy t x
  have hE : F.theory.energy.expOp t = secondQuantization (Lp ℂ 2 ν) (F.wave t) := F.energy_expOp t
  change F.theory.energy.expOp t
      (annihilation _ (F.particle d) (F.theory.energy.expOp (-t) x) +
        creation _ (F.antiparticle d) (F.theory.energy.expOp (-t) x)) =
    annihilation _ (F.wave t (F.particle d)) (x : BoseFockSpace (Lp ℂ 2 ν)) +
      creation _ (F.wave t (F.antiparticle d)) (x : BoseFockSpace (Lp ℂ 2 ν))
  rw [hE] at he ⊢
  rw [map_add, secondQuantization_annihilation _ _ _ hx, secondQuantization_creation _ _ _ hx, he]

omit [SigmaFinite ν] in
theorem inner_particle_antiparticle (t : ℝ) (a b : Dev) :
    inner ℂ (F.wave t (F.particle b)) (F.antiparticle a) = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [UnboundedOperator.phaseL2_coeFn F.freq F.measurable_freq t (F.particle b),
    F.particle_unit b, F.antiparticle_unit a] with p h1 h2 h3
  have h1' : F.wave t (F.particle b) p =
      UnboundedOperator.phaseSymbol F.freq t p * F.particle b p := h1
  change inner ℂ (F.wave t (F.particle b) p) (F.antiparticle a p) = 0
  rcases h2 with h | h
  · rw [h1', h, mul_zero, inner_zero_left]
  · rcases h3 with h' | h'
    · rw [h', inner_zero_right]
    · rw [h] at h'
      norm_num at h'

omit [SigmaFinite ν] in
theorem inner_antiparticle_particle (t : ℝ) (a b : Dev) :
    inner ℂ (F.particle a) (F.wave t (F.antiparticle b)) = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [UnboundedOperator.phaseL2_coeFn F.freq F.measurable_freq t (F.antiparticle b),
    F.particle_unit a, F.antiparticle_unit b] with p h1 h2 h3
  have h1' : F.wave t (F.antiparticle b) p =
      UnboundedOperator.phaseSymbol F.freq t p * F.antiparticle b p := h1
  change inner ℂ (F.particle a p) (F.wave t (F.antiparticle b) p) = 0
  rcases h2 with h | h
  · rw [h, inner_zero_left]
  · rcases h3 with h' | h'
    · rw [h1', h', mul_zero, inner_zero_right]
    · rw [h] at h'
      norm_num at h'

def response (t : ℝ) (a b : Dev) : ℂ :=
  inner ℂ (F.wave t (F.particle b)) (F.particle a) -
    inner ℂ (F.antiparticle a) (F.wave t (F.antiparticle b))

theorem absorbAt_emit (t : ℝ) (a b : Dev) :
    F.theory.absorbAt t b ∘ₗ F.theory.emit a =
      F.theory.emit a ∘ₗ F.theory.absorbAt t b + F.response t a b • LinearMap.id := by
  rw [absorbAt_eq]
  exact field_commutator _ _ _ _

theorem absorbAt_absorb (t : ℝ) (a b : Dev) :
    F.theory.absorbAt t b ∘ₗ F.theory.absorb a = F.theory.absorb a ∘ₗ F.theory.absorbAt t b := by
  rw [absorbAt_eq]
  exact field_comm ((F.inner_particle_antiparticle t a b).trans
    (F.inner_antiparticle_particle t a b).symm)

theorem speedLimit_of_response_eq_zero
    (h : ∀ a b t, F.theory.OutOfReach a b t → F.response t a b = 0) :
    F.theory.SpeedLimit := fun a b t hab =>
  ⟨1, by rw [absorbAt_emit, h a b t hab, zero_smul, add_zero, one_smul],
    by rw [absorbAt_absorb, one_smul]⟩

theorem lowestEnergy (h : ∀ p, 0 ≤ F.freq p) : F.theory.LowestEnergy := by
  refine ⟨0, ?_⟩
  refine pvm_eq_zero ν F.observables F.measurable_observables _
    (measurable_pi_apply (0 : Fin 4) measurableSet_Iio) fun n p hp => ?_
  have h0 : totalFrequency n F.freq p < 0 := hp
  exact absurd h0 (not_lt.mpr (Finset.sum_nonneg fun i _ => h (p i)))

omit [SigmaFinite ν] in
theorem secondQuantizationSector_turn (h : ∀ p, F.unit p = 1) (s : ℝ) (n : ℕ)
    (y : BosonNParticleSpace (Lp ℂ 2 ν) n) :
    secondQuantizationSector (Lp ℂ 2 ν) (F.turn s) n y = Complex.exp (Complex.I * s) ^ n • y := by
  have ht : ∀ f, F.turn s f = Complex.exp (Complex.I * s) • f := fun f => by
    refine Lp.ext ?_
    filter_upwards [UnboundedOperator.phaseL2_coeFn F.unit F.measurable_unit s f,
      Lp.coeFn_smul (Complex.exp (Complex.I * s)) f] with p h1 h2
    refine h1.trans (Eq.trans ?_ h2.symm)
    simp [UnboundedOperator.phaseSymbol, h p]
  have he : secondQuantizationSector (Lp ℂ 2 ν) (F.turn s) n =
      Complex.exp (Complex.I * s) ^ n • ContinuousLinearMap.id ℂ _ := by
    apply continuousLinearMap_ext_pureTensor
    intro v
    rw [secondQuantizationSector_pureTensor]
    simp only [ht]
    rw [(pureTensor (Lp ℂ 2 ν) n).map_smul_univ (fun _ => Complex.exp (Complex.I * s)) v,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  rw [he]
  rfl

theorem no_opposite (h : ∀ p, F.unit p = 1) : ¬ F.theory.OppositeChargeExists := by
  rintro ⟨x, hx, hs⟩
  refine hx (lp.ext (funext fun n => ?_))
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h1 := congrArg (fun y : BoseFockSpace (Lp ℂ 2 ν) => y.1 n) (hs (Real.pi / (n + 1)))
  have h2 : (F.theory.charge.expOp (Real.pi / (n + 1)) x).1 n =
      Complex.exp (Complex.I * ((Real.pi / (n + 1) : ℝ) : ℂ)) ^ n • x.1 n := by
    have hC : F.theory.charge.expOp (Real.pi / (n + 1)) =
      secondQuantization (Lp ℂ 2 ν) (F.turn (Real.pi / (n + 1))) := F.charge_expOp _
    rw [hC, secondQuantization_apply, F.secondQuantizationSector_turn h]
  have h3 : Complex.exp (Complex.I * ((Real.pi / (n + 1) : ℝ) : ℂ)) ^ n • x.1 n =
      Complex.exp (-(Complex.I * ((Real.pi / (n + 1) : ℝ) : ℂ))) • x.1 n := h2.symm.trans h1
  have h4 : Complex.exp (Complex.I * ((Real.pi / (n + 1) : ℝ) : ℂ)) ^ (n + 1) = -1 := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast hn
    field_simp
  have h5 := congrArg (Complex.exp (Complex.I * ((Real.pi / (n + 1) : ℝ) : ℂ)) • ·) h3
  simp only [smul_smul] at h5
  rw [← pow_succ', h4, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul,
    neg_one_smul] at h5
  have h6 : (2 : ℂ) • x.1 n = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h5]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h6).resolve_left two_ne_zero

theorem inner_vacuum_absorbAt (t : ℝ) (a b : Dev) :
    inner ℂ (vacuum (Lp ℂ 2 ν)) (F.theory.absorbAt t b (F.theory.emit a F.theory.empty) :
      BoseFockSpace (Lp ℂ 2 ν)) = inner ℂ (F.wave t (F.particle b)) (F.particle a) := by
  have hv := vacuum_mem_finiteParticle (Lp ℂ 2 ν)
  have hc := creation_mem_finiteParticle (Lp ℂ 2 ν) (F.particle a) hv
  have h1 : (F.theory.absorbAt t b (F.theory.emit a F.theory.empty) :
      BoseFockSpace (Lp ℂ 2 ν)) =
      annihilation _ (F.wave t (F.particle b)) (creation _ (F.particle a) (vacuum _)) +
        creation _ (F.wave t (F.antiparticle b)) (creation _ (F.particle a) (vacuum _)) := by
    rw [absorbAt_eq]
    change annihilation _ (F.wave t (F.particle b)) (creation _ (F.particle a) (vacuum _) +
        annihilation _ (F.antiparticle a) (vacuum _)) +
      creation _ (F.wave t (F.antiparticle b)) (creation _ (F.particle a) (vacuum _) +
        annihilation _ (F.antiparticle a) (vacuum _)) = _
    rw [vacuum_annihilation, add_zero]
  rw [h1, inner_add_right, ← annihilation_adjoint_of_finite _ hv hc, vacuum_annihilation,
    inner_zero_left, add_zero, annihilation_creation_vacuum, inner_smul_right,
    vacuum_inner_self, mul_one]

theorem influence_eq (t : ℝ) (a b : Dev) :
    F.theory.influence t a b = (conj (F.response t a b) *
      inner ℂ (F.wave t (F.particle b)) (F.particle a)).re := by
  rw [F.theory.influence_of_commutator (F.absorbAt_emit t a b) (F.absorbAt_absorb t a b)]
  exact congrArg (fun z : ℂ => (conj (F.response t a b) * z).re) (F.inner_vacuum_absorbAt t a b)

theorem influence_of_no_antiparticle (t : ℝ) {a : Dev} (h : F.antiparticle a = 0) (b : Dev) :
    F.theory.influence t a b = ‖inner ℂ (F.wave t (F.particle b)) (F.particle a)‖ ^ 2 := by
  rw [influence_eq, response, h, inner_zero_left, sub_zero, Complex.conj_mul']
  norm_cast

end FreeCharge

assert_pure_kernel field_commutator
assert_pure_kernel FreeCharge.theory
assert_pure_kernel FreeCharge.speedLimit_of_response_eq_zero
assert_pure_kernel FreeCharge.lowestEnergy
assert_pure_kernel FreeCharge.no_opposite
assert_pure_kernel FreeCharge.influence_eq

end PhysProof.Antiparticles
