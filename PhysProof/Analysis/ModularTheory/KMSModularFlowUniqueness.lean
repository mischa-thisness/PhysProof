import PhysProof.Analysis.ModularTheory.StoneBridge
import PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar

/-! KMS Modular Flow Uniqueness — Uniqueness of β-KMS unitary flows for cyclic states and the 4D m > 0 free-scalar wedge boost; requires vector invariance and (for unbounded modular spectrum) algebra invariance. -/

namespace PhysProof.Analysis.ModularTheory.KMSModularFlowUniqueness

open Filter MeasureTheory Set Topology
open PhysProof.BoseFockSpace PhysProof.FockAntiunitary PhysProof.FreeScalarLocalAlgebras
open PhysProof.FreeScalarVacuumAlgebraNet
open PhysProof.ModularTheory.BoundedRecovery
open PhysProof.Analysis.ModularTheory.FiniteGNSBridge
open PhysProof.Analysis.ModularTheory.BorelSpectralBridge
open PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar
open scoped BigOperators Matrix ComplexConjugate NNReal

noncomputable section

section Definitions

def SatisfiesKMSStrip {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (xi : H)
    (U : ℝ → UnitaryOp H) (β : ℝ) : Prop :=
  ∀ {a b : H →L[ℂ] H}, a ∈ M → b ∈ M →
    ∃ F : ℂ → ℂ,
      ContinuousOn F {z : ℂ | 0 ≤ z.im ∧ z.im ≤ β} ∧
      (∀ z : ℂ, 0 < z.im → z.im < β → DifferentiableAt ℂ F z) ∧
      (∀ s : ℝ, F (s : ℂ) =
        inner ℂ xi ((a * ((U s).toClm * b * (U (-s)).toClm)) xi)) ∧
      (∀ s : ℝ, F ((s : ℂ) + (β : ℂ) * Complex.I) =
        inner ℂ xi ((((U s).toClm * b * (U (-s)).toClm) * a) xi))

def SatisfiesBoundedKMSStrip {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (xi : H)
    (U : ℝ → UnitaryOp H) (β : ℝ) : Prop :=
  ∀ {a b : H →L[ℂ] H}, a ∈ M → b ∈ M →
    ∃ F : ℂ → ℂ,
      ContinuousOn F {z : ℂ | 0 ≤ z.im ∧ z.im ≤ β} ∧
      (∀ z : ℂ, 0 < z.im → z.im < β → DifferentiableAt ℂ F z) ∧
      (∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ β → ‖F z‖ ≤ C) ∧
      (∀ s : ℝ, F (s : ℂ) =
        inner ℂ xi ((a * ((U s).toClm * b * (U (-s)).toClm)) xi)) ∧
      (∀ s : ℝ, F ((s : ℂ) + (β : ℂ) * Complex.I) =
        inner ℂ xi ((((U s).toClm * b * (U (-s)).toClm) * a) xi))

theorem SatisfiesBoundedKMSStrip.toKMSStrip {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} {xi : H}
    {U : ℝ → UnitaryOp H} {β : ℝ} (h : SatisfiesBoundedKMSStrip M xi U β) :
    SatisfiesKMSStrip M xi U β := by
  intro a b ha hb
  obtain ⟨F, hcont, hdiff, _, hbot, htop⟩ := h ha hb
  exact ⟨F, hcont, hdiff, hbot, htop⟩

def scaledModularGroup {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : StandardModularData H) (β : ℝ) :
    StronglyContUnitaryGroup H where
  U s := S.D.unitaryOp (-s / β)
  map_zero := by
    apply UnitaryOp.ext'
    change S.D.unitary (-(0 : ℝ) / β) = 1
    simp
  map_add s t := by
    change S.D.unitary (-(s + t) / β) = S.D.unitary (-s / β) * S.D.unitary (-t / β)
    rw [show -(s + t) / β = -s / β + -t / β by ring, S.D.unitary_add]
  strong_continuity x :=
    (S.D.continuous_unitary_apply x).comp (continuous_neg.div_const β)

def tracialTwoLevelModularData : StandardModularData (HS (Fin 2)) :=
  finiteModularData (n := Fin 2) ![1 / 2, 1 / 2] (by intro i; fin_cases i <;> norm_num)
    (by rw [Fin.sum_univ_two]; norm_num)

end Definitions

section AutomaticProperties

theorem separating_of_cyclic_kms {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (xi : H)
    (hcyc : Dense {h : H | ∃ a : H →L[ℂ] H, a ∈ M ∧ a xi = h})
    (U : ℝ → UnitaryOp H) (hU0 : U 0 = UnitaryOp.one)
    {β : ℝ} (hβ : 0 < β) (hkms : SatisfiesKMSStrip M xi U β) :
    ∀ b : H →L[ℂ] H, b ∈ M → b xi = 0 → b = 0 := by
  sorry

theorem stronglyContinuous_of_unitaryGroup_kms {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) (xi : H)
    (hcyc : Dense {h : H | ∃ a : H →L[ℂ] H, a ∈ M ∧ a xi = h})
    (U : ℝ → UnitaryOp H)
    (hU0 : U 0 = UnitaryOp.one)
    (hUadd : ∀ s t : ℝ, (U (s + t)).toClm = (U s).toClm.comp (U t).toClm)
    (hfix : ∀ s : ℝ, (U s).toClm xi = xi)
    {β : ℝ} (hβ : 0 ≤ β) (hkms : SatisfiesKMSStrip M xi U β) :
    ∀ x : H, Continuous (fun s : ℝ => (U s).toClm x) := by
  sorry

end AutomaticProperties

section MainUniqueness

theorem kms_flow_eq_modular {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : StandardModularData H)
    (G : StronglyContUnitaryGroup H) {β : ℝ} (hβ : 0 < β)
    (hfix : ∀ s : ℝ, (G.U s).toClm S.xi = S.xi)
    (hpres : ∀ (s : ℝ) (a : H →L[ℂ] H), a ∈ S.M →
      (G.U s).toClm * a * (G.U (-s)).toClm ∈ S.M)
    (hkms : SatisfiesKMSStrip S.M S.xi G.U β) :
    ∀ s : ℝ, (G.U s).toClm = S.D.unitary (-s / β) := by
  sorry

theorem standardModularData_satisfiesBoundedKMSStrip {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : StandardModularData H)
    {β : ℝ} (hβ : 0 < β) :
    SatisfiesBoundedKMSStrip S.M S.xi (scaledModularGroup S β).U β := by
  sorry

theorem kms_flow_iff_modular {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : StandardModularData H)
    (G : StronglyContUnitaryGroup H) {β : ℝ} (hβ : 0 < β)
    (hfix : ∀ s : ℝ, (G.U s).toClm S.xi = S.xi)
    (hpres : ∀ (s : ℝ) (a : H →L[ℂ] H), a ∈ S.M →
      (G.U s).toClm * a * (G.U (-s)).toClm ∈ S.M) :
    SatisfiesBoundedKMSStrip S.M S.xi G.U β ↔
      ∀ s : ℝ, (G.U s).toClm = S.D.unitary (-s / β) := by
  sorry

theorem kms_2pi_flow_iff_modular {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : StandardModularData H)
    (G : StronglyContUnitaryGroup H)
    (hfix : ∀ s : ℝ, (G.U s).toClm S.xi = S.xi)
    (hpres : ∀ (s : ℝ) (a : H →L[ℂ] H), a ∈ S.M →
      (G.U s).toClm * a * (G.U (-s)).toClm ∈ S.M) :
    SatisfiesBoundedKMSStrip S.M S.xi G.U (2 * Real.pi) ↔
      ∀ s : ℝ, (G.U s).toClm = S.D.unitary (-s / (2 * Real.pi)) := by
  sorry

theorem bounded_kms_strip_of_kms_strip {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : StandardModularData H)
    (G : StronglyContUnitaryGroup H) {β : ℝ} (hβ : 0 < β)
    (hfix : ∀ s : ℝ, (G.U s).toClm S.xi = S.xi)
    (hpres : ∀ (s : ℝ) (a : H →L[ℂ] H), a ∈ S.M →
      (G.U s).toClm * a * (G.U (-s)).toClm ∈ S.M)
    (hkms : SatisfiesKMSStrip S.M S.xi G.U β) :
    SatisfiesBoundedKMSStrip S.M S.xi G.U β := by
  sorry

theorem kms_flow_eq_modular_of_cyclic {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (xi : H) (hnorm : ‖xi‖ = 1)
    (hcyc : Dense {h : H | ∃ a : H →L[ℂ] H, a ∈ M ∧ a xi = h})
    (U : ℝ → UnitaryOp H)
    (hU0 : U 0 = UnitaryOp.one)
    (hUadd : ∀ s t : ℝ, (U (s + t)).toClm = (U s).toClm.comp (U t).toClm)
    {β : ℝ} (hβ : 0 < β)
    (hfix : ∀ s : ℝ, (U s).toClm xi = xi)
    (hpres : ∀ (s : ℝ) (a : H →L[ℂ] H), a ∈ M →
      (U s).toClm * a * (U (-s)).toClm ∈ M)
    (hkms : SatisfiesKMSStrip M xi U β) :
    ∃ hsep : ∀ a : H →L[ℂ] H, a ∈ M → a xi = 0 → a = 0,
      let C : CyclicSeparatingData H := ⟨M, xi, hnorm, hcyc, hsep⟩
      ∀ s : ℝ, (U s).toClm = C.toStandardModularData.D.unitary (-s / β) := by
  sorry

theorem standardModularData_unitary_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S₁ S₂ : StandardModularData H)
    (hM : S₁.M = S₂.M) (hxi : S₁.xi = S₂.xi) :
    ∀ t : ℝ, S₁.D.unitary t = S₂.D.unitary t := by
  sorry

theorem kms_flow_eq_modular_of_bounded_spectrum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : StandardModularData H)
    (R : ℝ) (hR : ∀ x : H, S.D.HasSpectralSupport (Icc (-R) R) x)
    (G : StronglyContUnitaryGroup H) {β : ℝ} (hβ : 0 < β)
    (hfix : ∀ s : ℝ, (G.U s).toClm S.xi = S.xi)
    (hkms : SatisfiesBoundedKMSStrip S.M S.xi G.U β) :
    (∀ s : ℝ, (G.U s).toClm = S.D.unitary (-s / β)) ∧
    (∀ (s : ℝ) (a : H →L[ℂ] H), a ∈ S.M →
      (G.U s).toClm * a * (G.U (-s)).toClm ∈ S.M) := by
  sorry

end MainUniqueness

section WedgeCorollaries

theorem wedge_kms_2pi_flow_eq_boost (m : ℝ) (hm : 0 < m)
    (G : StronglyContUnitaryGroup (ScalarFockSpace m hm))
    (hfix : ∀ s : ℝ, (G.U s).toClm (vacuum (OneParticleSpace m hm)) =
      vacuum (OneParticleSpace m hm))
    (hpres : ∀ (s : ℝ) (a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm),
      a ∈ wedgeVN m hm → (G.U s).toClm * a * (G.U (-s)).toClm ∈ wedgeVN m hm)
    (hkms : SatisfiesKMSStrip (wedgeVN m hm) (vacuum (OneParticleSpace m hm))
      G.U (2 * Real.pi)) :
    ∀ (s : ℝ) (x : ScalarFockSpace m hm),
      (G.U s).toClm x = poincare m hm (0, xBoost s) x := by
  sorry

theorem wedge_kms_2pi_flow_iff_boost (m : ℝ) (hm : 0 < m)
    (G : StronglyContUnitaryGroup (ScalarFockSpace m hm))
    (hfix : ∀ s : ℝ, (G.U s).toClm (vacuum (OneParticleSpace m hm)) =
      vacuum (OneParticleSpace m hm))
    (hpres : ∀ (s : ℝ) (a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm),
      a ∈ wedgeVN m hm → (G.U s).toClm * a * (G.U (-s)).toClm ∈ wedgeVN m hm) :
    SatisfiesBoundedKMSStrip (wedgeVN m hm) (vacuum (OneParticleSpace m hm))
        G.U (2 * Real.pi) ↔
      ∀ (s : ℝ) (x : ScalarFockSpace m hm),
        (G.U s).toClm x = poincare m hm (0, xBoost s) x := by
  sorry

theorem wedge_kms_unruh_flow_iff_boost (m : ℝ) (hm : 0 < m)
    {κ : ℝ} (hκ : 0 < κ)
    (G : StronglyContUnitaryGroup (ScalarFockSpace m hm))
    (hfix : ∀ τ : ℝ, (G.U τ).toClm (vacuum (OneParticleSpace m hm)) =
      vacuum (OneParticleSpace m hm))
    (hpres : ∀ (τ : ℝ) (a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm),
      a ∈ wedgeVN m hm → (G.U τ).toClm * a * (G.U (-τ)).toClm ∈ wedgeVN m hm) :
    SatisfiesBoundedKMSStrip (wedgeVN m hm) (vacuum (OneParticleSpace m hm))
        G.U (2 * Real.pi / κ) ↔
      ∀ (τ : ℝ) (x : ScalarFockSpace m hm),
        (G.U τ).toClm x = poincare m hm (0, xBoost (κ * τ)) x := by
  sorry

end WedgeCorollaries

section PositiveWitnesses

theorem twoLevel_modular_flow_positive_witness :
    let S := twoLevelModularData
    let G := scaledModularGroup S (2 * Real.pi)
    (∀ s : ℝ, (G.U s).toClm S.xi = S.xi) ∧
    (∀ (s : ℝ) (a : HS (Fin 2) →L[ℂ] HS (Fin 2)), a ∈ S.M →
      (G.U s).toClm * a * (G.U (-s)).toClm ∈ S.M) ∧
    SatisfiesBoundedKMSStrip S.M S.xi G.U (2 * Real.pi) ∧
    (∀ x : HS (Fin 2), S.D.HasSpectralSupport (Icc (-Real.log 3) (Real.log 3)) x) ∧
    (∃ s : ℝ, (G.U s).toClm ≠ 1) := by
  sorry

theorem wedge_boost_positive_witness :
    let S := wedgeStandardModularData 1 one_pos
    let G := scaledModularGroup S (2 * Real.pi)
    (∀ s : ℝ, (G.U s).toClm (vacuum (OneParticleSpace 1 one_pos)) =
      vacuum (OneParticleSpace 1 one_pos)) ∧
    (∀ (s : ℝ) (a : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos),
      a ∈ wedgeVN 1 one_pos → (G.U s).toClm * a * (G.U (-s)).toClm ∈ wedgeVN 1 one_pos) ∧
    SatisfiesBoundedKMSStrip (wedgeVN 1 one_pos) (vacuum (OneParticleSpace 1 one_pos))
      G.U (2 * Real.pi) ∧
    (∀ (s : ℝ) (x : ScalarFockSpace 1 one_pos),
      (G.U s).toClm x = poincare 1 one_pos (0, xBoost s) x) ∧
    (∃ s : ℝ, (G.U s).toClm ≠ 1) := by
  sorry

end PositiveWitnesses

section HypothesisCounterexamples

theorem drop_vector_invariance_counterexample :
    let S := twoLevelModularData
    ∃ G : StronglyContUnitaryGroup (HS (Fin 2)),
      (∀ (s : ℝ) (a : HS (Fin 2) →L[ℂ] HS (Fin 2)), a ∈ S.M →
        (G.U s).toClm * a * (G.U (-s)).toClm = S.sigma (-s / (2 * Real.pi)) a) ∧
      (∀ (s : ℝ) (a : HS (Fin 2) →L[ℂ] HS (Fin 2)), a ∈ S.M →
        (G.U s).toClm * a * (G.U (-s)).toClm ∈ S.M) ∧
      SatisfiesBoundedKMSStrip S.M S.xi G.U (2 * Real.pi) ∧
      (∃ s : ℝ, (G.U s).toClm S.xi ≠ S.xi) ∧
      (∃ s : ℝ, (G.U s).toClm ≠ S.D.unitary (-s / (2 * Real.pi))) := by
  sorry

theorem wedge_drop_vector_invariance_counterexample :
    ∃ G : StronglyContUnitaryGroup (ScalarFockSpace 1 one_pos),
      (∀ (s : ℝ) (a : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos),
        a ∈ wedgeVN 1 one_pos →
          (G.U s).toClm * a * (G.U (-s)).toClm =
            poincare 1 one_pos (0, xBoost s) * a * poincare 1 one_pos (0, xBoost (-s))) ∧
      (∀ (s : ℝ) (a : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos),
        a ∈ wedgeVN 1 one_pos → (G.U s).toClm * a * (G.U (-s)).toClm ∈ wedgeVN 1 one_pos) ∧
      SatisfiesBoundedKMSStrip (wedgeVN 1 one_pos) (vacuum (OneParticleSpace 1 one_pos))
        G.U (2 * Real.pi) ∧
      (∃ s : ℝ, (G.U s).toClm (vacuum (OneParticleSpace 1 one_pos)) ≠
        vacuum (OneParticleSpace 1 one_pos)) ∧
      (∃ (s : ℝ) (x : ScalarFockSpace 1 one_pos),
        (G.U s).toClm x ≠ poincare 1 one_pos (0, xBoost s) x) := by
  sorry

theorem drop_kms_trivial_flow_counterexample :
    let S := twoLevelModularData
    ∃ G : StronglyContUnitaryGroup (HS (Fin 2)),
      (∀ s : ℝ, (G.U s).toClm = 1) ∧
      (∀ s : ℝ, (G.U s).toClm S.xi = S.xi) ∧
      (∀ (s : ℝ) (a : HS (Fin 2) →L[ℂ] HS (Fin 2)), a ∈ S.M →
        (G.U s).toClm * a * (G.U (-s)).toClm ∈ S.M) ∧
      ¬ SatisfiesKMSStrip S.M S.xi G.U (2 * Real.pi) ∧
      (∃ s : ℝ, (G.U s).toClm ≠ S.D.unitary (-s / (2 * Real.pi))) := by
  sorry

theorem drop_kms_wrong_temperature_counterexample :
    let S := twoLevelModularData
    ∃ G : StronglyContUnitaryGroup (HS (Fin 2)),
      (∀ s : ℝ, (G.U s).toClm S.xi = S.xi) ∧
      (∀ (s : ℝ) (a : HS (Fin 2) →L[ℂ] HS (Fin 2)), a ∈ S.M →
        (G.U s).toClm * a * (G.U (-s)).toClm ∈ S.M) ∧
      SatisfiesBoundedKMSStrip S.M S.xi G.U Real.pi ∧
      ¬ SatisfiesKMSStrip S.M S.xi G.U (2 * Real.pi) ∧
      (∃ s : ℝ, (G.U s).toClm ≠ S.D.unitary (-s / (2 * Real.pi))) := by
  sorry

theorem drop_kms_reversed_time_counterexample :
    let S := twoLevelModularData
    ∃ G : StronglyContUnitaryGroup (HS (Fin 2)),
      (∀ s : ℝ, (G.U s).toClm = S.D.unitary (s / (2 * Real.pi))) ∧
      (∀ s : ℝ, (G.U s).toClm S.xi = S.xi) ∧
      (∀ (s : ℝ) (a : HS (Fin 2) →L[ℂ] HS (Fin 2)), a ∈ S.M →
        (G.U s).toClm * a * (G.U (-s)).toClm ∈ S.M) ∧
      SatisfiesBoundedKMSStrip S.M S.xi (fun s => G.U (-s)) (2 * Real.pi) ∧
      ¬ SatisfiesKMSStrip S.M S.xi G.U (2 * Real.pi) ∧
      (∃ s : ℝ, (G.U s).toClm ≠ S.D.unitary (-s / (2 * Real.pi))) := by
  sorry

theorem wedge_drop_kms_trivial_flow_counterexample :
    ∃ G : StronglyContUnitaryGroup (ScalarFockSpace 1 one_pos),
      (∀ s : ℝ, (G.U s).toClm = 1) ∧
      (∀ s : ℝ, (G.U s).toClm (vacuum (OneParticleSpace 1 one_pos)) =
        vacuum (OneParticleSpace 1 one_pos)) ∧
      (∀ (s : ℝ) (a : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos),
        a ∈ wedgeVN 1 one_pos → (G.U s).toClm * a * (G.U (-s)).toClm ∈ wedgeVN 1 one_pos) ∧
      ¬ SatisfiesKMSStrip (wedgeVN 1 one_pos) (vacuum (OneParticleSpace 1 one_pos))
        G.U (2 * Real.pi) ∧
      (∃ (s : ℝ) (x : ScalarFockSpace 1 one_pos),
        (G.U s).toClm x ≠ poincare 1 one_pos (0, xBoost s) x) := by
  sorry

theorem drop_cyclic_counterexample :
    ∃ (M : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) (xi : EuclideanSpace ℂ (Fin 2))
      (G₁ G₂ : StronglyContUnitaryGroup (EuclideanSpace ℂ (Fin 2))),
      ‖xi‖ = 1 ∧
      (∀ a : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2), a ∈ M → a xi = 0 → a = 0) ∧
      ¬ Dense {h : EuclideanSpace ℂ (Fin 2) |
        ∃ a : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2), a ∈ M ∧ a xi = h} ∧
      (∀ s : ℝ, (G₁.U s).toClm xi = xi) ∧
      (∀ s : ℝ, (G₂.U s).toClm xi = xi) ∧
      (∀ (s : ℝ) (a : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)), a ∈ M →
        (G₁.U s).toClm * a * (G₁.U (-s)).toClm ∈ M) ∧
      (∀ (s : ℝ) (a : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)), a ∈ M →
        (G₂.U s).toClm * a * (G₂.U (-s)).toClm ∈ M) ∧
      SatisfiesBoundedKMSStrip M xi G₁.U (2 * Real.pi) ∧
      SatisfiesBoundedKMSStrip M xi G₂.U (2 * Real.pi) ∧
      (∃ s : ℝ, (G₁.U s).toClm ≠ (G₂.U s).toClm) := by
  sorry

theorem nonseparating_cyclic_no_kms_control :
    ∃ (M : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) (xi : EuclideanSpace ℂ (Fin 2)),
      ‖xi‖ = 1 ∧
      Dense {h : EuclideanSpace ℂ (Fin 2) |
        ∃ a : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2), a ∈ M ∧ a xi = h} ∧
      (∃ b : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
        b ∈ M ∧ b xi = 0 ∧ b ≠ 0) ∧
      (∀ (G : StronglyContUnitaryGroup (EuclideanSpace ℂ (Fin 2))) (β : ℝ),
        0 < β → ¬ SatisfiesKMSStrip M xi G.U β) := by
  sorry

theorem drop_beta_pos_counterexample :
    let S := tracialTwoLevelModularData
    ∃ G : StronglyContUnitaryGroup (HS (Fin 2)),
      (∀ s : ℝ, (G.U s).toClm S.xi = S.xi) ∧
      (∀ (s : ℝ) (a : HS (Fin 2) →L[ℂ] HS (Fin 2)), a ∈ S.M →
        (G.U s).toClm * a * (G.U (-s)).toClm ∈ S.M) ∧
      SatisfiesBoundedKMSStrip S.M S.xi G.U 0 ∧
      (∀ t : ℝ, S.D.unitary t = 1) ∧
      (∃ s : ℝ, (G.U s).toClm ≠ 1) := by
  sorry

theorem drop_group_law_counterexample :
    let S := tracialTwoLevelModularData
    ∃ U : ℝ → UnitaryOp (HS (Fin 2)),
      U 0 = UnitaryOp.one ∧
      (∀ s : ℝ, star (U s).toClm = (U (-s)).toClm) ∧
      (∀ x : HS (Fin 2), Continuous (fun s : ℝ => (U s).toClm x)) ∧
      (∀ s : ℝ, (U s).toClm S.xi = S.xi) ∧
      (∀ (s : ℝ) (a : HS (Fin 2) →L[ℂ] HS (Fin 2)), a ∈ S.M →
        (U s).toClm * a * (U (-s)).toClm ∈ S.M) ∧
      SatisfiesKMSStrip S.M S.xi U (2 * Real.pi) ∧
      ¬ (∀ s t : ℝ, (U (s + t)).toClm = (U s).toClm.comp (U t).toClm) ∧
      (∃ s : ℝ, (U s).toClm ≠ S.D.unitary (-s / (2 * Real.pi))) ∧
      ¬ SatisfiesBoundedKMSStrip S.M S.xi U (2 * Real.pi) := by
  sorry

end HypothesisCounterexamples

assert_pure_kernel SatisfiesKMSStrip
assert_pure_kernel SatisfiesBoundedKMSStrip
assert_pure_kernel SatisfiesBoundedKMSStrip.toKMSStrip
assert_pure_kernel scaledModularGroup
assert_pure_kernel tracialTwoLevelModularData

end

end PhysProof.Analysis.ModularTheory.KMSModularFlowUniqueness
