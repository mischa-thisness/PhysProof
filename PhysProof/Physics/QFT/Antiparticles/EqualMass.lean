import PhysProof.Physics.QFT.PCT.Theorem

/-! Equal Masses — In a Wightman theory with finitely many Bose fields that carry the charge, every state of charge q has a mirror state of charge -q with the same distribution of energy, momentum and mass. -/

noncomputable section
open scoped ComplexConjugate InnerProductSpace Topology
open Set MeasureTheory Filter

namespace PhysProof.Antiparticles
open CommutingGroups

variable {FI : Type*} [Fintype FI] [DecidableEq FI] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {qft : WightmanTheory FI H}

def chargePhase (s q : ℝ) : ℂ := Complex.exp (Complex.I * ((s * q : ℝ) : ℂ))

theorem conj_chargePhase (s q : ℝ) : conj (chargePhase s q) = chargePhase s (-q) := by
  rw [chargePhase, chargePhase, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  push_cast
  ring

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure FieldCharge (hF : HermitianCyclicFields qft) where
  unit : FI → ℝ
  turn : ℝ → H →L[ℂ] H
  turn_vacuum (s : ℝ) : turn s qft.vacuum = qft.vacuum
  turn_mem (s : ℝ) {x : H} (hx : x ∈ qft.commonDomain) : turn s x ∈ qft.commonDomain
  turn_field (s : ℝ) (α : FI) (f : SchwartzSpace4) (x : qft.commonDomain) :
    turn s (qft.fieldMap α f x) =
      chargePhase s (unit α) • (qft.fieldMap α f ⟨turn s x, turn_mem s x.2⟩ : H)
  unit_star (α : FI) : unit (hF.starIndex α) = -unit α
  unit_spin (A : SL2C) (α β : FI) : qft.spinRep A α β ≠ 0 → unit α = unit β

namespace FieldCharge

variable {hF : HermitianCyclicFields qft} (C : FieldCharge hF)

def sector (q : ℝ) : Submodule ℂ H where
  carrier := {x | ∀ s, C.turn s x = chargePhase s q • x}
  add_mem' hx hy s := by rw [map_add, hx s, hy s, smul_add]
  zero_mem' s := by rw [map_zero, smul_zero]
  smul_mem' c x hx s := by rw [map_smul, hx s, smul_comm]

theorem complexBoost_unit {α β : FI} {z : ℂ} (h : hF.complexBoost z α β ≠ 0) :
    C.unit α = C.unit β := by
  by_contra hne
  have hseq : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h0 := (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [Complex.ofReal_zero] at h0
      exact h0
    · exact Complex.ofReal_ne_zero.mpr Nat.one_div_pos_of_nat.ne'
  have hz : (fun w => hF.complexBoost w α β) = fun _ => 0 := by
    refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0)
      (fun w _ => (hF.complexBoost_differentiable α β).analyticAt w)
      (fun _ _ => analyticAt_const) ?_
    refine hseq.frequently (Frequently.of_forall fun n => ?_)
    rw [hF.complexBoost_ofReal]
    by_contra h1
    exact hne (C.unit_spin _ α β h1)
  exact h (congrFun hz z)

theorem pctMatrix_unit {α β : FI} (h : hF.pctMatrix α β ≠ 0) : C.unit α = C.unit β := by
  obtain ⟨γ, _, hγ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (C.unit_spin _ α γ (left_ne_zero_of_mul hγ)).trans
    (C.complexBoost_unit (right_ne_zero_of_mul hγ))

theorem turn_mem_vacuumDomain (s : ℝ) {x : H} (hx : x ∈ qft.vacuumDomain) :
    C.turn s x ∈ qft.vacuumDomain := by
  have hle : qft.vacuumDomain ≤ qft.vacuumDomain.comap (C.turn s).toLinearMap := by
    refine qft.vacuumDomain_le _ ?_ fun α f x hx => ?_
    · change C.turn s qft.vacuum ∈ qft.vacuumDomain
      rw [C.turn_vacuum]
      exact qft.vacuum_mem_vacuumDomain
    · change C.turn s (qft.fieldMap α f x) ∈ qft.vacuumDomain
      rw [C.turn_field]
      exact Submodule.smul_mem _ _ (qft.fieldMap_mem_vacuumDomain α f _ hx)
  exact hle hx

theorem mirror_turn {Θ : H →ₛₗᵢ[starRingEnd ℂ] H} (hΩ : Θ qft.vacuum = qft.vacuum)
    (hΘ : ∀ x : qft.commonDomain, (x : H) ∈ qft.vacuumDomain →
      ∃ y : qft.commonDomain, (y : H) ∈ qft.vacuumDomain ∧ (y : H) = Θ x ∧ ∀ α f,
        Θ (qft.fieldMap α f x) =
          ∑ β, hF.pctMatrix (hF.starIndex α) β • (qft.fieldMap β (totalReflect f) y : H))
    (s : ℝ) (x : H) : Θ (C.turn s x) = C.turn s (Θ x) := by
  let K : Submodule ℂ H :=
    { carrier := {x | x ∈ qft.vacuumDomain ∧ ∀ s, Θ (C.turn s x) = C.turn s (Θ x)}
      add_mem' := fun hx hy => ⟨Submodule.add_mem _ hx.1 hy.1, fun s => by
        rw [map_add, map_add, map_add, map_add, hx.2, hy.2]⟩
      zero_mem' := ⟨Submodule.zero_mem _, fun s => by rw [map_zero, map_zero, map_zero]⟩
      smul_mem' := fun c x hx => ⟨Submodule.smul_mem _ c hx.1, fun s => by
        rw [map_smul, Θ.map_smulₛₗ, Θ.map_smulₛₗ, map_smul, hx.2]⟩ }
  have hK : qft.vacuumDomain ≤ K := by
    refine qft.vacuumDomain_le K ⟨qft.vacuum_mem_vacuumDomain, fun s => by
      rw [C.turn_vacuum, hΩ, C.turn_vacuum]⟩ fun α f x hx => ?_
    refine ⟨qft.fieldMap_mem_vacuumDomain α f x hx.1, fun s => ?_⟩
    obtain ⟨y, hy, hyx, hyf⟩ := hΘ x hx.1
    obtain ⟨y', hy', hyx', hyf'⟩ := hΘ ⟨C.turn s x, C.turn_mem s x.2⟩
      (C.turn_mem_vacuumDomain s hx.1)
    have he : y' = ⟨C.turn s y, C.turn_mem s y.2⟩ := Subtype.ext (by
      rw [hyx', hx.2 s, ← hyx])
    rw [C.turn_field, Θ.map_smulₛₗ, hyf', hyf, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_smul, C.turn_field, ← he]
    by_cases hM : hF.pctMatrix (hF.starIndex α) β = 0
    · rw [hM, zero_smul, zero_smul, smul_zero]
    · rw [← C.pctMatrix_unit hM, C.unit_star, conj_chargePhase, smul_comm]
  exact congrFun (Continuous.ext_on hF.cyclic (Θ.continuous.comp (C.turn s).continuous)
    ((C.turn s).continuous.comp Θ.continuous) fun x hx => (hK hx).2 s) x

theorem mirror_sector {Θ : H →ₛₗᵢ[starRingEnd ℂ] H}
    (hΘ : ∀ s x, Θ (C.turn s x) = C.turn s (Θ x)) {q : ℝ} {x : H} (hx : x ∈ C.sector q) :
    Θ x ∈ C.sector (-q) := fun s => by
  rw [← hΘ, hx s, Θ.map_smulₛₗ, conj_chargePhase]

end FieldCharge

theorem shift_mul (a b : GNS.Pt) : GNS.shift a * GNS.shift b = GNS.shift (a + b) :=
  (GNS.WightmanData.translation_add a b).symm

def lorentz (A : SL2C) : PoincareCover := (0, A)

theorem inner_translation (a : Fin 4 → ℝ) (x : H) :
    ⟪x, qft.poincareRep (GNS.shift a) x⟫_ℂ =
      ∫ p, phase a p ∂(qft.jointSpectralMeasure.pvm.scalarMeasure x) := by
  choose G hG h1 h2 using qft.translations_generated
  have hgen : qft.energyMomentumOp = fun μ => (G μ).generator :=
    funext fun μ => UnboundedOperator.ext (Subset.antisymm (h1 μ) (h2 μ))
  obtain ⟨J, hJ⟩ := PCT.joint_congr hgen qft.momentum_selfAdjoint
    (fun μ => stones_theorem_reverse (G μ)) qft.jointSpectralMeasure
  have hadd : ∀ a b : GNS.Pt, qft.poincareRep (GNS.shift (a + b)) =
      qft.poincareRep (GNS.shift a) * qft.poincareRep (GNS.shift b) := fun a b => by
    rw [← qft.poincareRep_mul, shift_mul]
  have ht : translate G a = qft.poincareRep (GNS.shift a) := by
    have h : ∀ μ, ((G μ).U (a μ)).toClm = qft.poincareRep (GNS.shift (Pi.single μ (a μ))) :=
      fun μ => hG μ (a μ)
    rw [translate, h, h, h, h, ← hadd, ← hadd, ← hadd]
    congr 2
    conv_rhs => rw [← Finset.univ_sum_single a, Fin.sum_univ_four]
  have h := inner_translate (G := G) J a x
  rw [ht, hJ] at h
  exact h

theorem mirror_scalarMeasure {Θ : H →ₛₗᵢ[starRingEnd ℂ] H} (hi : ∀ x y, ⟪Θ x, Θ y⟫_ℂ = ⟪y, x⟫_ℂ)
    (hU : ∀ (g : PoincareCover) (v : H), Θ (qft.poincareRep g v) =
      qft.poincareRep ((-g.1 : MinkowskiSpace), g.2) (Θ v)) (x : H) :
    qft.jointSpectralMeasure.pvm.scalarMeasure (Θ x) =
      qft.jointSpectralMeasure.pvm.scalarMeasure x := by
  refine measure_ext _ _ fun a => ?_
  rw [← inner_translation, ← inner_translation]
  have h1 : qft.poincareRep (GNS.shift a) (Θ x) = Θ (qft.poincareRep (GNS.shift (-a)) x) := by
    refine Eq.trans ?_ (hU (GNS.shift (-a)) x).symm
    change _ = qft.poincareRep ((- -a : MinkowskiSpace), 1) (Θ x)
    rw [neg_neg]
    rfl
  have h2 := qft.poincareRep_unitary (GNS.shift a) (qft.poincareRep (GNS.shift (-a)) x) x
  have h3 : qft.poincareRep (GNS.shift a) (qft.poincareRep (GNS.shift (-a)) x) = x := by
    have h := congrArg (fun T : H →L[ℂ] H => T x)
      (qft.poincareRep_mul (GNS.shift a) (GNS.shift (-a)))
    rw [shift_mul, add_neg_cancel] at h
    exact h.symm.trans (congrArg (fun T : H →L[ℂ] H => T x) qft.poincareRep_one)
  rw [h1, hi, ← h2, h3]

theorem mirror_proj {Θ : H →ₛₗᵢ[starRingEnd ℂ] H} (hi : ∀ x y, ⟪Θ x, Θ y⟫_ℂ = ⟪y, x⟫_ℂ)
    (hU : ∀ (g : PoincareCover) (v : H), Θ (qft.poincareRep g v) =
      qft.poincareRep ((-g.1 : MinkowskiSpace), g.2) (Θ v))
    (S : Set (Fin 4 → ℝ)) (hS : MeasurableSet S) (x : H) :
    ‖(qft.jointSpectralMeasure.pvm.proj S hS).toClm (Θ x)‖ =
      ‖(qft.jointSpectralMeasure.pvm.proj S hS).toClm x‖ := by
  have h := congrArg (fun μ : Measure (Fin 4 → ℝ) => μ S) (mirror_scalarMeasure hi hU x)
  simp only [BorelPVM4.scalarMeasure_apply _ _ _ hS] at h
  rw [ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

def massShell (m : ℝ) : Set (Fin 4 → ℝ) := {p | 0 < p 0 ∧ lorentzInner p p = -m ^ 2}

theorem measurableSet_massShell (m : ℝ) : MeasurableSet (massShell m) := by
  have hc : Continuous fun p : Fin 4 → ℝ => lorentzInner p p :=
    (continuous_const.matrix_mulVec continuous_id).dotProduct continuous_id
  have h0 : IsOpen {p : Fin 4 → ℝ | 0 < p 0} := isOpen_lt continuous_const (continuous_apply 0)
  exact h0.measurableSet.inter (isClosed_eq hc continuous_const).measurableSet

def FieldCharge.HasParticle {hF : HermitianCyclicFields qft} (C : FieldCharge hF) (q m : ℝ) :
    Prop :=
  0 ≤ m ∧ ∃ x ∈ C.sector q, x ≠ 0 ∧
    (qft.jointSpectralMeasure.pvm.proj (massShell m) (measurableSet_massShell m)).toClm x = x

theorem FieldCharge.exists_mirror {hF : HermitianCyclicFields qft} (C : FieldCharge hF) :
    ∃ Θ : H →ₛₗᵢ[starRingEnd ℂ] H, (∀ x, Θ (Θ x) = x) ∧
      (∀ q, ∀ x ∈ C.sector q, Θ x ∈ C.sector (-q)) ∧
      (∀ A x, Θ (qft.poincareRep (lorentz A) x) = qft.poincareRep (lorentz A) (Θ x)) ∧
      ∀ S hS x, ‖(qft.jointSpectralMeasure.pvm.proj S hS).toClm (Θ x)‖ =
        ‖(qft.jointSpectralMeasure.pvm.proj S hS).toClm x‖ := by
  obtain ⟨Θ, hi, hinv, hΩ, hU, hf⟩ := PCT.exists_reflection hF
  refine ⟨Θ, hinv, fun q x hx => C.mirror_sector (C.mirror_turn hΩ hf) hx, fun A x => ?_,
    mirror_proj hi hU⟩
  refine (hU (lorentz A) x).trans ?_
  change qft.poincareRep ((-0 : MinkowskiSpace), A) (Θ x) = _
  rw [neg_zero]
  rfl

theorem FieldCharge.antiparticle_same_mass_of_finite_bose_fields {hF : HermitianCyclicFields qft}
    (C : FieldCharge hF) (q m : ℝ) : C.HasParticle q m ↔ C.HasParticle (-q) m := by
  obtain ⟨Θ, hinv, hs, _, hp⟩ := C.exists_mirror
  have h : ∀ q, C.HasParticle q m → C.HasParticle (-q) m := by
    rintro q ⟨hm, x, hx, hx0, hxm⟩
    refine ⟨hm, Θ x, hs q x hx, fun h0 => hx0 ?_, ?_⟩
    · rw [← hinv x, h0, map_zero]
    · refine proj_fixed_of_norm _ _ ?_
      rw [hp, hxm, Θ.norm_map]
  exact ⟨h q, fun h' => by simpa using h (-q) h'⟩

assert_pure_kernel FieldCharge.mirror_turn
assert_pure_kernel FieldCharge.exists_mirror
assert_pure_kernel FieldCharge.antiparticle_same_mass_of_finite_bose_fields

end PhysProof.Antiparticles
