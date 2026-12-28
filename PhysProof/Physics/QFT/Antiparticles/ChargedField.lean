import PhysProof.Physics.QFT.Antiparticles.EqualMass
import PhysProof.Physics.QFT.FreeField.ChargedScalarField

/-! Free Charged Field — The free charged scalar field in four dimensions carries a charge, and its particle and antiparticle have the same mass. -/

noncomputable section
open MeasureTheory Set

namespace PhysProof.Antiparticles
open BoseFockSpace TwoSheetedL2 ChargedScalarField

attribute [local instance] sigmaFinite_doubled

namespace ChargedField

variable (m : ℝ) (hm : 0 < m)

def side : Bool → ℝ
  | true => 1
  | false => -1

theorem side_not (b : Bool) : side (!b) = -side b := by
  cases b <;> simp [side]

def rotated (s : ℝ) (F : OneParticle m hm) : OneParticle m hm :=
  glue (massShellMeasure m hm) fun b => (Real.cos s : ℂ) • slice (massShellMeasure m hm) b F +
    ((side b * Real.sin s : ℝ) : ℂ) • slice (massShellMeasure m hm) (!b) F

theorem slice_rotated (s : ℝ) (b : Bool) (F : OneParticle m hm) :
    slice (massShellMeasure m hm) b (rotated m hm s F) =
      (Real.cos s : ℂ) • slice (massShellMeasure m hm) b F +
        ((side b * Real.sin s : ℝ) : ℂ) • slice (massShellMeasure m hm) (!b) F :=
  slice_glue _ b _

def rotate (s : ℝ) : OneParticle m hm →ₗᵢ[ℂ] OneParticle m hm :=
  LinearMap.isometryOfInner
    { toFun := rotated m hm s
      map_add' := fun F G => ext_slice (massShellMeasure m hm) fun b => by
        rw [slice_add, slice_rotated, slice_rotated, slice_rotated, slice_add, slice_add]
        module
      map_smul' := fun c F => ext_slice (massShellMeasure m hm) fun b => by
        rw [RingHom.id_apply, slice_smul, slice_rotated, slice_rotated, slice_smul, slice_smul]
        module }
    fun F G => by
      change inner ℂ (rotated m hm s F) (rotated m hm s G) = _
      rw [inner_eq, inner_eq, Fintype.sum_bool, Fintype.sum_bool]
      simp only [slice_rotated, side, Bool.not_true, Bool.not_false, inner_add_left,
        inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      have h := Complex.sin_sq_add_cos_sq (s : ℂ)
      push_cast
      linear_combination (inner ℂ (slice (massShellMeasure m hm) true F)
        (slice (massShellMeasure m hm) true G) + inner ℂ (slice (massShellMeasure m hm) false F)
        (slice (massShellMeasure m hm) false G)) * h

theorem rotate_single (s : ℝ) (b : Bool) (u : Shell m hm) :
    rotate m hm s (single (massShellMeasure m hm) b u) =
      (Real.cos s : ℂ) • single (massShellMeasure m hm) b u +
        ((-(side b * Real.sin s) : ℝ) : ℂ) • single (massShellMeasure m hm) (!b) u := by
  refine ext_slice (massShellMeasure m hm) fun c => ?_
  refine (slice_rotated m hm s c _).trans ?_
  rw [slice_add, slice_smul, slice_smul]
  by_cases h : c = b
  · subst h
    have h1 : (!c) ≠ c := Bool.not_ne_self c
    rw [slice_single_self, slice_single_of_ne _ h1, slice_single_of_ne _ h1.symm, smul_zero,
      smul_zero]
  · have hc : c = !b := Bool.eq_not_of_ne h
    subst hc
    rw [Bool.not_not, slice_single_self, slice_single_self, side_not,
      slice_single_of_ne _ (Bool.not_ne_self b)]
    simp only [neg_mul]

def turn (s : ℝ) : Fock m hm →L[ℂ] Fock m hm :=
  secondQuantization (OneParticle m hm) (rotate m hm s)

theorem turn_segalField (s : ℝ) (b : Bool) (f : SchwartzSpace4) {x : Fock m hm}
    (hx : x ∈ domain m hm) :
    turn m hm s (segalField (label m hm b f) x) =
      (Real.cos s : ℂ) • segalField (label m hm b f) (turn m hm s x) +
        ((-(side b * Real.sin s) : ℝ) : ℂ) •
          segalField (label m hm (!b) f) (turn m hm s x) := by
  have hy : turn m hm s x ∈ domain m hm := secondQuantization_mem_finiteParticle _ _ hx
  refine (secondQuantization_segalField (OneParticle m hm) (rotate m hm s) _ hx).trans ?_
  have h : rotate m hm s (label m hm b f) = (Real.cos s : ℂ) • label m hm b f +
      ((-(side b * Real.sin s) : ℝ) : ℂ) • label m hm (!b) f := rotate_single m hm s b _
  rw [h]
  refine (segalField_add_left _ _ hy).trans ?_
  exact congrArg₂ (· + ·) (segalField_smul_real _ _ hy) (segalField_smul_real _ _ hy)

theorem chargePhase_side (s : ℝ) (b : Bool) :
    chargePhase s (side b) = (Real.cos s : ℂ) + chargeCoeff b * (Real.sin s : ℂ) := by
  have h : Complex.I * ((s * side b : ℝ) : ℂ) = ((s * side b : ℝ) : ℂ) * Complex.I := mul_comm _ _
  rw [chargePhase, h, Complex.exp_mul_I]
  cases b
  · simp [side, chargeCoeff, mul_comm]
  · simp [side, chargeCoeff, mul_comm]

theorem combine {V : Type*} [AddCommGroup V] [Module ℂ V] (s : ℝ) (b : Bool) (A B : V) :
    ((Real.cos s : ℂ) • A + ((-(side true * Real.sin s) : ℝ) : ℂ) • B) +
      chargeCoeff b • ((Real.cos s : ℂ) • B + ((-(side false * Real.sin s) : ℝ) : ℂ) • A) =
        chargePhase s (side b) • (A + chargeCoeff b • B) := by
  have h := chargeCoeff_mul_self b
  rw [chargePhase_side]
  simp only [side, one_mul, neg_one_mul, neg_neg, Complex.ofReal_neg, smul_add, smul_smul,
    add_smul, neg_smul]
  have h1 : ((Real.cos s : ℂ) + chargeCoeff b * (Real.sin s : ℂ)) * chargeCoeff b =
      chargeCoeff b * (Real.cos s : ℂ) - (Real.sin s : ℂ) := by
    linear_combination (Real.sin s : ℂ) * h
  rw [h1, sub_smul]
  abel

theorem turn_field (s : ℝ) (b : Bool) (f : SchwartzSpace4) (x : domain m hm) :
    turn m hm s (field m hm b f x) = chargePhase s (side b) •
      (field m hm b f ⟨turn m hm s x, secondQuantization_mem_finiteParticle _ _ x.2⟩ :
        Fock m hm) := by
  rw [field_apply, field_apply]
  refine ((turn m hm s).map_add _ _).trans ?_
  refine Eq.trans ?_ (combine s b _ _)
  refine congrArg₂ (· + ·) (turn_segalField m hm s true f x.2) ?_
  exact ((turn m hm s).map_smul _ _).trans
    (congrArg (chargeCoeff b • ·) (turn_segalField m hm s false f x.2))

def charge : FieldCharge (fields m hm) where
  unit := side
  turn := turn m hm
  turn_vacuum s := secondQuantization_vacuum _ _
  turn_mem s _ hx := secondQuantization_mem_finiteParticle _ _ hx
  turn_field := turn_field m hm
  unit_star := side_not
  unit_spin A a b h := by
    by_contra hne
    exact h (ite_eq_right fun hab => hne (congrArg side hab))

def wavePacket (b : Bool) (u : Shell m hm) : OneParticle m hm :=
  single (massShellMeasure m hm) true u + chargeCoeff b • single (massShellMeasure m hm) false u

theorem rotate_wavePacket (s : ℝ) (b : Bool) (u : Shell m hm) :
    rotate m hm s (wavePacket m hm b u) = chargePhase s (side b) • wavePacket m hm b u := by
  rw [wavePacket, map_add, map_smul, rotate_single, rotate_single]
  exact combine s b _ _

def quantum (b : Bool) (u : Shell m hm) : Fock m hm :=
  creation (OneParticle m hm) (wavePacket m hm b u) (vacuum (OneParticle m hm))

theorem quantum_mem_sector (b : Bool) (u : Shell m hm) :
    quantum m hm b u ∈ (charge m hm).sector (side b) := fun s => by
  have hv := vacuum_mem_finiteParticle (OneParticle m hm)
  refine (secondQuantization_creation (OneParticle m hm) (rotate m hm s) _ hv).trans ?_
  rw [rotate_wavePacket, secondQuantization_vacuum]
  exact creation_smul_left _ _ hv

theorem wavePacket_ne_zero (b : Bool) {u : Shell m hm} (hu : u ≠ 0) :
    wavePacket m hm b u ≠ 0 := by
  intro h
  have h1 := congrArg (slice (massShellMeasure m hm) true) h
  rw [wavePacket, slice_add, slice_smul, slice_single_self,
    slice_single_of_ne _ (by simp : true ≠ false), smul_zero, add_zero] at h1
  refine hu (h1.trans ?_)
  have h2 := slice_smul (massShellMeasure m hm) true (0 : ℂ) (0 : OneParticle m hm)
  rwa [zero_smul, zero_smul] at h2

theorem total_mem_massShell (p : Fin 1 → EuclideanSpace ℝ (Fin 3) × Bool) :
    FockJointSpectralMeasure.total (momentumMap m hm) 1 p ∈ massShell (2 * Real.pi * m) := by
  have h : ∀ i, FockJointSpectralMeasure.total (momentumMap m hm) 1 p i =
      2 * Real.pi * MassShellLorentz.shell m (p 0).1 i := fun i => by
    change ∑ j : Fin 1, momentumMap m hm i (p j) = _
    rw [Fin.sum_univ_one]
    change 2 * Real.pi * massShellEmbed m hm (p 0).1 i = _
    rw [FreeScalarTranslationSpectrum.massShellEmbed_eq]
  have he := MassShellLorentz.energy_sq hm (p 0).1
  have hn := EuclideanSpace.norm_sq_eq (p 0).1
  rw [Fin.sum_univ_three] at hn
  simp only [Real.norm_eq_abs, sq_abs] at hn
  constructor
  · rw [h]
    exact mul_pos (by positivity) (MassShellLorentz.energy_pos hm _)
  · rw [lorentzInner_self_eq, h, h, h, h]
    have h0 : MassShellLorentz.shell m (p 0).1 0 = MassShellLorentz.energy m (p 0).1 := rfl
    have h1 : MassShellLorentz.shell m (p 0).1 1 = (p 0).1 0 := rfl
    have h2 : MassShellLorentz.shell m (p 0).1 2 = (p 0).1 1 := rfl
    have h3 : MassShellLorentz.shell m (p 0).1 3 = (p 0).1 2 := rfl
    rw [h0, h1, h2, h3]
    linear_combination (-(2 * Real.pi) ^ 2) * he - (2 * Real.pi) ^ 2 * hn

theorem proj_quantum (b : Bool) (u : Shell m hm) :
    ((theory m hm).jointSpectralMeasure.pvm.proj (massShell (2 * Real.pi * m))
      (measurableSet_massShell _)).toClm (quantum m hm b u) = quantum m hm b u := by
  refine lp.ext (funext fun n => ?_)
  change ((FockJointSpectralMeasure.sectorPVM (doubled (massShellMeasure m hm)) (momentumMap m hm)
    (measurable_momentumMap m hm) n).proj _ (measurableSet_massShell _)).toClm
      ((quantum m hm b u).1 n) = (quantum m hm b u).1 n
  by_cases hn : n = 1
  · subst hn
    have h := FockJointSpectralMeasure.sectorPVM_eq_zero (doubled (massShellMeasure m hm))
      (momentumMap m hm) (measurable_momentumMap m hm) 1 _
      (measurableSet_massShell (2 * Real.pi * m)).compl
      fun p hp => hp (total_mem_massShell m hm p)
    have h1 := BorelPVM4.proj_compl (FockJointSpectralMeasure.sectorPVM
      (doubled (massShellMeasure m hm)) (momentumMap m hm) (measurable_momentumMap m hm) 1)
      (measurableSet_massShell (2 * Real.pi * m)) ((quantum m hm b u).1 1)
    rw [h] at h1
    exact (sub_eq_zero.mp h1.symm).symm
  · have h : (quantum m hm b u).1 n = 0 := by
      refine (creation_vacuum_component (OneParticle m hm) _ n).trans ?_
      match n, hn with
      | 0, _ => rfl
      | 1, h => exact absurd rfl h
      | _ + 2, _ => rfl
    rw [h, map_zero]

theorem hasParticle (b : Bool) : (charge m hm).HasParticle (side b) (2 * Real.pi * m) := by
  obtain ⟨f, -, -, hf, -⟩ := FreeScalarCompactSmearingApproximation.actual_mode_control m hm
  exact ⟨by positivity, quantum m hm b (shellVector m hm f), quantum_mem_sector m hm b _,
    DomainEscaper.creation_vacuum_ne_zero _ (wavePacket_ne_zero m hm b hf), proj_quantum m hm b _⟩

end ChargedField

assert_pure_kernel ChargedField.charge
assert_pure_kernel ChargedField.hasParticle

end PhysProof.Antiparticles
