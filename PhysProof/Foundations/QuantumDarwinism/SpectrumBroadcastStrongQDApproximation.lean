import PhysProof.Foundations.QuantumDarwinism.SpectrumBroadcastGeneralStateApproximation
import PhysProof.Foundations.QuantumDarwinism.FiniteQuantumPGMDecoding

/-! Spectrum Broadcast Strong QD Approximation — Establishes that for any finite joint density matrix `ρ: MState (ι × (a × b × c))`, without assuming a specified pointer basis, local pointer fixedness, local information saturation, full. -/

noncomputable section
open scoped BigOperators RealInnerProductSpace Matrix ComplexOrder MatrixOrder Kronecker

namespace PhysProof.QuantumDarwinism.SpectrumBroadcastStrongQDApproximation
open HermitianMat
open SpectrumBroadcastGeneralStateApproximation SpectrumBroadcastIsometricApproximation
open FiniteQuantumPGMDecoding FiniteQuantumPOVMOrthogonalization FiniteQuantumPOVMDecoding
open FiniteQuantumPOVMInformation SpectrumBroadcastPointerAlgebra SpectrumBroadcastCommonPointer
open FiniteQuantumProjectiveDiscord SpectrumBroadcastConditionalIndependence
open SpectrumBroadcastInformationLoss SpectrumBroadcastPointerDephasing
open FiniteQuantumHolevoSaturation SpectrumBroadcastQuantumApproximation
open SpectrumBroadcastQuantumCriterion FiniteQuantumPerfectRecords
open FiniteQuantumRecordDiscrimination
open FiniteQuantumRecordNondisturbance (cqState)
open SpectrumBroadcastDiagonalCriterion
  (totalCorrelation FixedPointerSBS3 fairWeights fairWeights_apply)

variable {ι d e a b c X Y Z : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

def weakQDDeficit (ρ : MState (ι × (a × b × c))) : ℝ :=
  (Sᵥₙ ρ.traceRight - qMutualInfo (firstFragment ρ)) +
  (Sᵥₙ ρ.traceRight - qMutualInfo (secondFragment ρ)) +
  (Sᵥₙ ρ.traceRight - qMutualInfo (thirdFragment ρ))

def localHolevoDeficit (ρ : MState (ι × (a × b × c))) (U : Matrix.unitaryGroup ι ℂ) : ℝ :=
  let ρU := rotated ρ U
  let p := pointerPrior ρU
  let τ := pointerConditional ρU
  (Hₛ p - holevoInformation p (fun i => (τ i).traceRight)) +
  (Hₛ p - holevoInformation p (fun i => (τ i).traceLeft.traceRight)) +
  (Hₛ p - holevoInformation p (fun i => (τ i).traceLeft.traceLeft))

theorem admissible_pointerPrior_entropy (ρ : MState (ι × d))
    (U : Matrix.unitaryGroup ι ℂ) (hU : AdmissiblePointer ρ U) :
    Hₛ (pointerPrior (rotated ρ U)) = Sᵥₙ ρ.traceRight := by
  have h := congrArg Sᵥₙ hU
  rw [dephase_traceRight, Sᵥₙ_ofClassical, rotated_traceRight] at h
  simpa only [Sᵥₙ, MState.U_conj_spectrum_eq] using h

theorem admissible_coherence_correlation_sum (ρ : MState (ι × (a × b × c)))
    (U : Matrix.unitaryGroup ι ℂ) (hU : AdmissiblePointer ρ U) :
    dephasingGap (rotated ρ U) +
      quantumConditionalCorrelation (pointerPrior (rotated ρ U))
        (pointerConditional (rotated ρ U)) =
      conditionalTotalCorrelation ρ + localLossSum ρ U := by
  let ρU := rotated ρ U
  have hstat := fragment_stationary ρU hU
  have hmc : pointerMarginalCost ρU = 0 := (pointerMarginalCost_zero_iff ρU).mpr hU
  have h1 : dephasingGap (firstFragment ρU) = informationLoss (firstFragment ρU) :=
    (informationLoss_of_stationary_pointer _ hstat.1).symm
  have h2 : dephasingGap (secondFragment ρU) = informationLoss (secondFragment ρU) :=
    (informationLoss_of_stationary_pointer _ hstat.2.1).symm
  have h3 : dephasingGap (thirdFragment ρU) = informationLoss (thirdFragment ρU) :=
    (informationLoss_of_stationary_pointer _ hstat.2.2).symm
  have hid := conditionalTotalCorrelation_identity ρU
  rw [conditionalTotalCorrelation_dephase, hmc, h1, h2, h3] at hid
  have hrot : conditionalTotalCorrelation ρU = conditionalTotalCorrelation ρ :=
    conditionalTotalCorrelation_rotated ρ U
  have hloss := localLossSum_eq_information_losses ρ U
  change localLossSum ρ U = informationLoss (firstFragment ρU) +
    informationLoss (secondFragment ρU) + informationLoss (thirdFragment ρU) at hloss
  linarith

theorem rotated_fragment_holevo (ρ : MState (ι × (a × b × c)))
    (U : Matrix.unitaryGroup ι ℂ) :
    holevoInformation (pointerPrior (rotated ρ U))
        (fun i => (pointerConditional (rotated ρ U) i).traceRight) =
      projectiveInformation (firstFragment ρ) U ∧
    holevoInformation (pointerPrior (rotated ρ U))
        (fun i => (pointerConditional (rotated ρ U) i).traceLeft.traceRight) =
      projectiveInformation (secondFragment ρ) U ∧
    holevoInformation (pointerPrior (rotated ρ U))
        (fun i => (pointerConditional (rotated ρ U) i).traceLeft.traceLeft) =
      projectiveInformation (thirdFragment ρ) U := by
  let ρU := rotated ρ U
  have h1 : cqState (pointerPrior ρU) (fun i => (pointerConditional ρU i).traceRight) =
      pointerDephase (rotated (firstFragment ρ) U) := by
    rw [← (cq_fragments _ _).1, ← pointerDephase_eq_cq, (fragment_dephase ρU).1,
      (fragment_rotated ρ U).1]
  have h2 : cqState (pointerPrior ρU)
      (fun i => (pointerConditional ρU i).traceLeft.traceRight) =
      pointerDephase (rotated (secondFragment ρ) U) := by
    rw [← (cq_fragments _ _).2.1, ← pointerDephase_eq_cq, (fragment_dephase ρU).2.2.1,
      (fragment_rotated ρ U).2.2.1]
  have h3 : cqState (pointerPrior ρU)
      (fun i => (pointerConditional ρU i).traceLeft.traceLeft) =
      pointerDephase (rotated (thirdFragment ρ) U) := by
    rw [← (cq_fragments _ _).2.2, ← pointerDephase_eq_cq, (fragment_dephase ρU).2.2.2,
      (fragment_rotated ρ U).2.2.2]
  exact ⟨by rw [← cq_mutualInfo_eq_holevo, h1]; rfl,
    by rw [← cq_mutualInfo_eq_holevo, h2]; rfl,
    by rw [← cq_mutualInfo_eq_holevo, h3]; rfl⟩

theorem localHolevoDeficit_eq (ρ : MState (ι × (a × b × c)))
    (U : Matrix.unitaryGroup ι ℂ) (hU : AdmissiblePointer ρ U) :
    localHolevoDeficit ρ U = weakQDDeficit ρ + localLossSum ρ U := by
  have hp := admissible_pointerPrior_entropy ρ U hU
  have hf := rotated_fragment_holevo ρ U
  simp only [localHolevoDeficit, hf.1, hf.2.1, hf.2.2, hp, weakQDDeficit,
    localLossSum, projectiveLoss]
  ring

theorem localHolevoDeficit_nonneg (ρ : MState (ι × (a × b × c)))
    (U : Matrix.unitaryGroup ι ℂ) : 0 ≤ localHolevoDeficit ρ U := by
  let ρU := rotated ρ U
  let p := pointerPrior ρU
  let τ := pointerConditional ρU
  have h1 : holevoInformation p (fun i => (τ i).traceRight) ≤ Hₛ p := by
    rw [← cq_mutualInfo_eq_holevo]; exact cq_mutualInfo_le_pointerEntropy _ _
  have h2 : holevoInformation p (fun i => (τ i).traceLeft.traceRight) ≤ Hₛ p := by
    rw [← cq_mutualInfo_eq_holevo]; exact cq_mutualInfo_le_pointerEntropy _ _
  have h3 : holevoInformation p (fun i => (τ i).traceLeft.traceLeft) ≤ Hₛ p := by
    rw [← cq_mutualInfo_eq_holevo]; exact cq_mutualInfo_le_pointerEntropy _ _
  unfold localHolevoDeficit
  dsimp only
  linarith

theorem localHolevoDeficit_zero_iff (ρ : MState (ι × (a × b × c)))
    (U : Matrix.unitaryGroup ι ℂ) :
    localHolevoDeficit ρ U = 0 ↔
      LocalInformationSaturation (pointerPrior (rotated ρ U))
        (pointerConditional (rotated ρ U)) := by
  let ρU := rotated ρ U
  let p := pointerPrior ρU
  let τ := pointerConditional ρU
  have h1 : qMutualInfo (cqState p (fun i => (τ i).traceRight)) ≤ Hₛ p :=
    cq_mutualInfo_le_pointerEntropy _ _
  have h2 : qMutualInfo (cqState p (fun i => (τ i).traceLeft.traceRight)) ≤ Hₛ p :=
    cq_mutualInfo_le_pointerEntropy _ _
  have h3 : qMutualInfo (cqState p (fun i => (τ i).traceLeft.traceLeft)) ≤ Hₛ p :=
    cq_mutualInfo_le_pointerEntropy _ _
  unfold localHolevoDeficit LocalInformationSaturation
  dsimp only
  simp only [← cq_mutualInfo_eq_holevo]
  constructor
  · intro h
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨e1, e2, e3⟩
    linarith

theorem weak_monotonicity (ρ : MState (ι × (a × b))) :
    Sᵥₙ ρ.traceLeft.traceRight + Sᵥₙ ρ.traceLeft.traceLeft ≤
      Sᵥₙ ρ.assoc'.traceRight +
      Sᵥₙ ((ρ.relabel ((Equiv.refl ι).prodCongr (Equiv.prodComm b a))).assoc'.traceRight) := by
  let E := ι × (a × b)
  let Ψ : MState (E × E) := MState.pure ρ.purify
  let e1 : (b × (ι × (a × E))) ≃ (E × E) :=
    { toFun := fun z => ((z.2.1, (z.2.2.1, z.1)), z.2.2.2)
      invFun := fun w => (w.1.2.2, (w.1.1, (w.1.2.1, w.2)))
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
  let Φ : MState (b × (ι × (a × E))) := Ψ.relabel e1
  let η : MState (ι × (a × E)) := Φ.traceLeft
  obtain ⟨φ, hφ⟩ := MState.relabel_pure_exists ρ.purify e1
  have hΦ_pure : Φ = MState.pure φ := hφ
  have hη_ent : Sᵥₙ η = Sᵥₙ ρ.traceLeft.traceLeft := by
    have htr : Φ.traceRight = ρ.traceLeft.traceLeft := by
      apply MState.ext_m
      ext x y
      change (∑ z : ι × (a × E), Ψ.m ((z.1, (z.2.1, x)), z.2.2) ((z.1, (z.2.1, y)), z.2.2)) =
        ∑ u : a, ∑ s : ι, ρ.m (s, (u, x)) (s, (u, y))
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro s _
      have hspec := congrArg (fun σ : MState E => σ.m (s, (u, x)) (s, (u, y)))
        (MState.purify_spec ρ)
      exact hspec
    rw [← htr]
    change Sᵥₙ Φ.traceLeft = Sᵥₙ Φ.traceRight
    rw [hΦ_pure]
    exact Sᵥₙ_of_partial_eq φ
  have hη_a : η.traceLeft.traceRight = ρ.traceLeft.traceRight := by
    apply MState.ext_m
    ext x y
    change (∑ r : E, ∑ s : ι, ∑ z : b, Ψ.m ((s, (x, z)), r) ((s, (y, z)), r)) =
      ∑ z : b, ∑ s : ι, ρ.m (s, (x, z)) (s, (y, z))
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    have hspec := congrArg (fun σ : MState E => σ.m (s, (x, z)) (s, (y, z)))
      (MState.purify_spec ρ)
    exact hspec
  have hη_sa : η.assoc'.traceRight = ρ.assoc'.traceRight := by
    apply MState.ext_m
    ext ⟨s, x⟩ ⟨t, y⟩
    change (∑ r : E, ∑ z : b, Ψ.m ((s, (x, z)), r) ((t, (y, z)), r)) =
      ∑ z : b, ρ.m (s, (x, z)) (t, (y, z))
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    have hspec := congrArg (fun σ : MState E => σ.m (s, (x, z)) (t, (y, z)))
      (MState.purify_spec ρ)
    exact hspec
  have hη_sb : Sᵥₙ η.traceLeft =
      Sᵥₙ ((ρ.relabel ((Equiv.refl ι).prodCongr (Equiv.prodComm b a))).assoc'.traceRight) := by
    let e2 : ((ι × b) × (a × E)) ≃ (E × E) :=
      { toFun := fun z => ((z.1.1, (z.2.1, z.1.2)), z.2.2)
        invFun := fun w => ((w.1.1, w.1.2.2), (w.1.2.1, w.2))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
    let Ω : MState ((ι × b) × (a × E)) := Ψ.relabel e2
    obtain ⟨ω, hω⟩ := MState.relabel_pure_exists ρ.purify e2
    have hL : Ω.traceLeft = η.traceLeft := by
      apply MState.ext_m
      ext ⟨x, r⟩ ⟨y, r'⟩
      change (∑ z : ι × b, Ψ.m ((z.1, (x, z.2)), r) ((z.1, (y, z.2)), r')) =
        ∑ s : ι, ∑ z : b, Ψ.m ((s, (x, z)), r) ((s, (y, z)), r')
      rw [Fintype.sum_prod_type]
    have hR : Ω.traceRight =
        (ρ.relabel ((Equiv.refl ι).prodCongr (Equiv.prodComm b a))).assoc'.traceRight := by
      apply MState.ext_m
      ext ⟨s, x⟩ ⟨t, y⟩
      change (∑ z : a × E, Ψ.m ((s, (z.1, x)), z.2) ((t, (z.1, y)), z.2)) =
        ∑ u : a, ρ.m (s, (u, x)) (t, (u, y))
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro u _
      have hspec := congrArg (fun σ : MState E => σ.m (s, (u, x)) (t, (u, y)))
        (MState.purify_spec ρ)
      exact hspec
    have hΩ : Ω = MState.pure ω := hω
    rw [← hL, ← hR, hΩ]
    exact Sᵥₙ_of_partial_eq ω
  have hssa := Sᵥₙ_strong_subadditivity η
  rw [hη_ent, hη_a, hη_sa, hη_sb] at hssa
  linarith

theorem pairwise_weakQD_nonneg (ρ : MState (ι × (a × b))) :
    0 ≤ (Sᵥₙ ρ.traceRight - qMutualInfo ρ.assoc'.traceRight) +
      (Sᵥₙ ρ.traceRight -
        qMutualInfo
          ((ρ.relabel ((Equiv.refl ι).prodCongr (Equiv.prodComm b a))).assoc'.traceRight)) := by
  have hm := weak_monotonicity ρ
  have hr1 : ρ.assoc'.traceRight.traceRight = ρ.traceRight := MState.traceRight_right_assoc' ρ
  have hr2 :
      ((ρ.relabel ((Equiv.refl ι).prodCongr (Equiv.prodComm b a))).assoc'.traceRight).traceRight =
        ρ.traceRight := other_pointer_marginal ρ
  have hl1 : ρ.assoc'.traceRight.traceLeft = ρ.traceLeft.traceRight :=
    MState.traceRight_left_assoc' ρ
  have hl2 :
      ((ρ.relabel ((Equiv.refl ι).prodCongr (Equiv.prodComm b a))).assoc'.traceRight).traceLeft =
        ρ.traceLeft.traceLeft := by
    apply MState.ext_m
    ext x y
    change (∑ s : ι, ∑ u : a, ρ.m (s, (u, x)) (s, (u, y))) =
      ∑ u : a, ∑ s : ι, ρ.m (s, (u, x)) (s, (u, y))
    exact Finset.sum_comm
  unfold qMutualInfo
  rw [hr1, hr2, hl1, hl2]
  linarith

theorem weakQD_pair12_nonneg (ρ : MState (ι × (a × b × c))) :
    0 ≤ (Sᵥₙ ρ.traceRight - qMutualInfo (firstFragment ρ)) +
      (Sᵥₙ ρ.traceRight - qMutualInfo (secondFragment ρ)) := by
  let ρ12 : MState (ι × (a × b)) :=
    (ρ.relabel ((Equiv.refl ι).prodCongr (Equiv.prodAssoc a b c))).assoc'.traceRight
  have htr : ρ12.traceRight = ρ.traceRight := by
    apply MState.ext_m
    ext s t
    change (∑ z : a × b, ∑ w : c, ρ.m (s, (z.1, (z.2, w))) (t, (z.1, (z.2, w)))) =
      ∑ z : a × (b × c), ρ.m (s, z) (t, z)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    rw [Fintype.sum_prod_type]
  have hf1 : ρ12.assoc'.traceRight = firstFragment ρ := by
    apply MState.ext_m
    ext ⟨s, x⟩ ⟨t, y⟩
    change (∑ u : b, ∑ w : c, ρ.m (s, (x, (u, w))) (t, (y, (u, w)))) =
      ∑ z : b × c, ρ.m (s, (x, z)) (t, (y, z))
    rw [Fintype.sum_prod_type]
  have hf2 : (ρ12.relabel ((Equiv.refl ι).prodCongr (Equiv.prodComm b a))).assoc'.traceRight =
      secondFragment ρ := by
    apply MState.ext_m
    ext ⟨s, x⟩ ⟨t, y⟩
    change (∑ u : a, ∑ w : c, ρ.m (s, (u, (x, w))) (t, (u, (y, w)))) =
      ∑ w : c, ∑ u : a, ρ.m (s, (u, (x, w))) (t, (u, (y, w)))
    exact Finset.sum_comm
  simpa only [htr, hf1, hf2] using pairwise_weakQD_nonneg ρ12

theorem weakQD_pair23_nonneg (ρ : MState (ι × (a × b × c))) :
    0 ≤ (Sᵥₙ ρ.traceRight - qMutualInfo (secondFragment ρ)) +
      (Sᵥₙ ρ.traceRight - qMutualInfo (thirdFragment ρ)) := by
  simpa only [(fragment_pointer_marginals ρ).2.1, secondFragment, thirdFragment] using
    pairwise_weakQD_nonneg (lastTwoFragments ρ)

theorem weakQD_pair13_nonneg (ρ : MState (ι × (a × b × c))) :
    0 ≤ (Sᵥₙ ρ.traceRight - qMutualInfo (firstFragment ρ)) +
      (Sᵥₙ ρ.traceRight - qMutualInfo (thirdFragment ρ)) := by
  let e : (ι × ((a × c) × b)) ≃ (ι × (a × b × c)) :=
    { toFun := fun z => (z.1, (z.2.1.1, (z.2.2, z.2.1.2)))
      invFun := fun w => (w.1, ((w.2.1, w.2.2.2), w.2.2.1))
      left_inv := fun ⟨_, ⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  let ρ13 : MState (ι × (a × c)) := (ρ.relabel e).assoc'.traceRight
  have htr : ρ13.traceRight = ρ.traceRight := by
    apply MState.ext_m
    ext s t
    change (∑ z : a × c, ∑ u : b, ρ.m (s, (z.1, (u, z.2))) (t, (z.1, (u, z.2)))) =
      ∑ z : a × (b × c), ρ.m (s, z) (t, z)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hf1 : ρ13.assoc'.traceRight = firstFragment ρ := by
    apply MState.ext_m
    ext ⟨s, x⟩ ⟨t, y⟩
    change (∑ w : c, ∑ u : b, ρ.m (s, (x, (u, w))) (t, (y, (u, w)))) =
      ∑ z : b × c, ρ.m (s, (x, z)) (t, (y, z))
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hf3 : (ρ13.relabel ((Equiv.refl ι).prodCongr (Equiv.prodComm c a))).assoc'.traceRight =
      thirdFragment ρ := by
    apply MState.ext_m
    ext ⟨s, x⟩ ⟨t, y⟩
    change (∑ u : a, ∑ v : b, ρ.m (s, (u, (v, x))) (t, (u, (v, y)))) =
      ∑ v : b, ∑ u : a, ρ.m (s, (u, (v, x))) (t, (u, (v, y)))
    exact Finset.sum_comm
  simpa only [htr, hf1, hf3] using pairwise_weakQD_nonneg ρ13

theorem weakQDDeficit_nonneg (ρ : MState (ι × (a × b × c))) : 0 ≤ weakQDDeficit ρ := by
  have h12 := weakQD_pair12_nonneg ρ
  have h23 := weakQD_pair23_nonneg ρ
  have h13 := weakQD_pair13_nonneg ρ
  unfold weakQDDeficit
  linarith

theorem weakQDDeficit_zero_iff_originalLocalSaturation (ρ : MState (ι × (a × b × c))) :
    weakQDDeficit ρ = 0 ↔ OriginalLocalSaturation ρ := by
  constructor
  · intro hz
    have h12 := weakQD_pair12_nonneg ρ
    have h23 := weakQD_pair23_nonneg ρ
    have h13 := weakQD_pair13_nonneg ρ
    unfold weakQDDeficit at hz
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    simp only [weakQDDeficit, h1, h2, h3, sub_self, add_zero]

theorem strongQD_zero_defects_iff (ρ : MState (ι × (a × b × c))) :
    (∃ U, FixedPointerSBS3 (pointerPrior (rotated ρ U)) (rotated ρ U)) ↔
      commonPointerLoss ρ = 0 ∧ conditionalTotalCorrelation ρ = 0 ∧ weakQDDeficit ρ = 0 := by
  constructor
  · rintro ⟨U, hU⟩
    have hf : LocalPointerFixed (rotated ρ U) := sbs_local_fixed _ hU
    have hAdm : AdmissiblePointer ρ U := local_fixed_pointer_stationary _ hf
    have hlossU : localLossSum ρ U = 0 := (local_loss_zero_iff ρ U hAdm).mpr hf
    have hloss : commonPointerLoss ρ = 0 := (common_loss_zero_iff ρ).mpr ⟨U, hf⟩
    obtain ⟨hgap, hsat, hcorr⟩ := (arbitrary_state_sbs_iff (rotated ρ U)).mp hU
    have hcc := admissible_coherence_correlation_sum ρ U hAdm
    have hhol := localHolevoDeficit_eq ρ U hAdm
    have hhol0 : localHolevoDeficit ρ U = 0 := (localHolevoDeficit_zero_iff ρ U).mpr hsat
    exact ⟨hloss, by linarith, by linarith⟩
  · rintro ⟨hloss, hcc, hwqd⟩
    obtain ⟨U, hAdm, hmin⟩ := common_loss_attained ρ
    have hlossU : localLossSum ρ U = 0 := by linarith
    have hsum := admissible_coherence_correlation_sum ρ U hAdm
    have hgap0 : dephasingGap (rotated ρ U) = 0 := by
      have hg := dephasingGap_nonneg (rotated ρ U)
      have hc := quantumConditionalCorrelation_nonneg
        (pointerPrior (rotated ρ U)) (pointerConditional (rotated ρ U))
      linarith
    have hcorr0 : quantumConditionalCorrelation (pointerPrior (rotated ρ U))
        (pointerConditional (rotated ρ U)) = 0 := by
      have hg := dephasingGap_nonneg (rotated ρ U)
      have hc := quantumConditionalCorrelation_nonneg
        (pointerPrior (rotated ρ U)) (pointerConditional (rotated ρ U))
      linarith
    have hsat : LocalInformationSaturation (pointerPrior (rotated ρ U))
        (pointerConditional (rotated ρ U)) := by
      apply (localHolevoDeficit_zero_iff ρ U).mp
      rw [localHolevoDeficit_eq ρ U hAdm, hwqd, hlossU, add_zero]
    exact ⟨U, (arbitrary_state_sbs_iff (rotated ρ U)).mpr ⟨hgap0, hsat, hcorr0⟩⟩

theorem strongQD_zero_defects_iff_blocks_commute (ρ : MState (ι × (a × b × c))) :
    (∃ U, FixedPointerSBS3 (pointerPrior (rotated ρ U)) (rotated ρ U)) ↔
      BlocksCommute ρ ∧ conditionalTotalCorrelation ρ = 0 ∧ weakQDDeficit ρ = 0 := by
  rw [strongQD_zero_defects_iff, common_loss_zero_iff_blocks_commute]

theorem rotated_star_rotated (σ : MState (ι × d)) (U : Matrix.unitaryGroup ι ℂ) :
    rotated (rotated σ (star U)) U = σ := by
  apply MState.ext_m
  change (U.val ⊗ₖ (1 : Matrix d d ℂ)) *
    (((star U).val ⊗ₖ (1 : Matrix d d ℂ)) * σ.m * ((star U).val ⊗ₖ (1 : Matrix d d ℂ))ᴴ) *
    (U.val ⊗ₖ (1 : Matrix d d ℂ))ᴴ = σ.m
  have hL : (U.val ⊗ₖ (1 : Matrix d d ℂ)) * ((star U).val ⊗ₖ (1 : Matrix d d ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one,
      show U.val * (star U).val = 1 from U.property.2, Matrix.one_kronecker_one]
  have hR : ((star U).val ⊗ₖ (1 : Matrix d d ℂ))ᴴ * (U.val ⊗ₖ (1 : Matrix d d ℂ))ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hL, Matrix.conjTranspose_one]
  calc
    _ = ((U.val ⊗ₖ (1 : Matrix d d ℂ)) * ((star U).val ⊗ₖ (1 : Matrix d d ℂ))) * σ.m *
        (((star U).val ⊗ₖ (1 : Matrix d d ℂ))ᴴ * (U.val ⊗ₖ (1 : Matrix d d ℂ))ᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = σ.m := by rw [hL, hR, Matrix.one_mul, Matrix.mul_one]

theorem traceDistance_rotated (ρ σ : MState (ι × d)) (U : Matrix.unitaryGroup ι ℂ) :
    TrDistance (rotated ρ U) (rotated σ U) = TrDistance ρ σ :=
  traceDistance_embedState (liftedUnitary U).val (liftedUnitary U).property.1 ρ σ

theorem rotated_pointerEmbedding (V : Matrix e d ℂ) (hV : Vᴴ * V = 1)
    (ρ : MState (ι × d)) (U : Matrix.unitaryGroup ι ℂ) :
    rotated (pointerEmbedding V hV ρ) U = pointerEmbedding V hV (rotated ρ U) := by
  apply MState.ext_m
  change (U.val ⊗ₖ (1 : Matrix e e ℂ)) *
    (((1 : Matrix ι ι ℂ) ⊗ₖ V) * ρ.m * ((1 : Matrix ι ι ℂ) ⊗ₖ V)ᴴ) *
    (U.val ⊗ₖ (1 : Matrix e e ℂ))ᴴ =
    ((1 : Matrix ι ι ℂ) ⊗ₖ V) *
    ((U.val ⊗ₖ (1 : Matrix d d ℂ)) * ρ.m * (U.val ⊗ₖ (1 : Matrix d d ℂ))ᴴ) *
    ((1 : Matrix ι ι ℂ) ⊗ₖ V)ᴴ
  have hL : (U.val ⊗ₖ (1 : Matrix e e ℂ)) * ((1 : Matrix ι ι ℂ) ⊗ₖ V) =
      ((1 : Matrix ι ι ℂ) ⊗ₖ V) * (U.val ⊗ₖ (1 : Matrix d d ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
  have hR : ((1 : Matrix ι ι ℂ) ⊗ₖ V)ᴴ * (U.val ⊗ₖ (1 : Matrix e e ℂ))ᴴ =
      (U.val ⊗ₖ (1 : Matrix d d ℂ))ᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ V)ᴴ := by
    rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, hL]
  calc
    _ = ((U.val ⊗ₖ (1 : Matrix e e ℂ)) * ((1 : Matrix ι ι ℂ) ⊗ₖ V)) * ρ.m *
        (((1 : Matrix ι ι ℂ) ⊗ₖ V)ᴴ * (U.val ⊗ₖ (1 : Matrix e e ℂ))ᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = (((1 : Matrix ι ι ℂ) ⊗ₖ V) * (U.val ⊗ₖ (1 : Matrix d d ℂ))) * ρ.m *
        ((U.val ⊗ₖ (1 : Matrix d d ℂ))ᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ V)ᴴ) := by rw [hL, hR]
    _ = _ := by simp only [Matrix.mul_assoc]

omit [Fintype ι] [Fintype a] [Fintype b] [Fintype c] in
local instance threeSpaceDecidableEq :
    DecidableEq ((ι × (a × ι)) × (ι × (b × ι)) × (ι × (c × ι))) := inferInstance

omit [Fintype ι] [Fintype a] [Fintype b] [Fintype c] in
local instance cqThreeSpaceDecidableEq :
    DecidableEq (ι × ((ι × (a × ι)) × (ι × (b × ι)) × (ι × (c × ι)))) := inferInstance

def pgmLocalDilation (ρ : MState (ι × (a × b × c))) (U : Matrix.unitaryGroup ι ℂ) :
    Matrix ((ι × (a × ι)) × (ι × (b × ι)) × (ι × (c × ι))) (a × b × c) ℂ :=
  let ρU := rotated ρ U
  let p := pointerPrior ρU
  let τ := pointerConditional ρU
  threeDilation
    (pgmPOVM p (fun i => (τ i).traceRight))
    (pgmPOVM p (fun i => (τ i).traceLeft.traceRight))
    (pgmPOVM p (fun i => (τ i).traceLeft.traceLeft))

theorem pgmLocalDilation_isometry (ρ : MState (ι × (a × b × c)))
    (U : Matrix.unitaryGroup ι ℂ) :
    (pgmLocalDilation ρ U)ᴴ * pgmLocalDilation ρ U = 1 :=
  threeDilation_isometry _ _ _

def pgmReference (ρ : MState (ι × (a × b × c))) (U : Matrix.unitaryGroup ι ℂ) :
    MState (ι × ((ι × (a × ι)) × (ι × (b × ι)) × (ι × (c × ι)))) :=
  let ρU := rotated ρ U
  let p := pointerPrior ρU
  let τ := pointerConditional ρU
  threeReference p τ
    (pgmPOVM p (fun i => (τ i).traceRight))
    (pgmPOVM p (fun i => (τ i).traceLeft.traceRight))
    (pgmPOVM p (fun i => (τ i).traceLeft.traceLeft))

theorem pgmReference_sbs (ρ : MState (ι × (a × b × c))) (U : Matrix.unitaryGroup ι ℂ) :
    FixedPointerSBS3 (pointerPrior (rotated ρ U)) (pgmReference ρ U) :=
  threeReference_sbs _ _ _ _ _

private theorem sqrt_add_sqrt_le_sqrt_two_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt x + Real.sqrt y ≤ Real.sqrt (2 * (x + y)) := by
  have hxs := Real.sq_sqrt hx
  have hys := Real.sq_sqrt hy
  have hsum := Real.sq_sqrt (show 0 ≤ 2 * (x + y) by linarith)
  have hdiff := sq_nonneg (Real.sqrt x - Real.sqrt y)
  nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y, Real.sqrt_nonneg (2 * (x + y))]

theorem strongQD_isometricSBS_approximation_in_basis (ρ : MState (ι × (a × b × c)))
    (U : Matrix.unitaryGroup ι ℂ) (hU : AdmissiblePointer ρ U) :
    let ρU := rotated ρ U
    let p := pointerPrior ρU
    let σ := rotated (pgmReference ρ U) (star U)
    FixedPointerSBS3 p (rotated σ U) ∧
    TrDistance
      (pointerEmbedding (pgmLocalDilation ρ U) (pgmLocalDilation_isometry ρ U) ρ) σ ≤
      Real.sqrt (2 * (conditionalTotalCorrelation ρ + localLossSum ρ U)) +
      Real.sqrt (weakQDDeficit ρ + localLossSum ρ U) := by
  intro ρU p σ
  let τ := pointerConditional ρU
  let ΓA := pgmPOVM p (fun i => (τ i).traceRight)
  let ΓB := pgmPOVM p (fun i => (τ i).traceLeft.traceRight)
  let ΓC := pgmPOVM p (fun i => (τ i).traceLeft.traceLeft)
  let V := pgmLocalDilation ρ U
  let hV := pgmLocalDilation_isometry ρ U
  have hσU : rotated σ U = pgmReference ρ U := rotated_star_rotated (pgmReference ρ U) U
  constructor
  · rw [hσU]
    exact pgmReference_sbs ρ U
  · change TrDistance (pointerEmbedding V hV ρ) σ ≤ _
    rw [← traceDistance_rotated _ σ U, rotated_pointerEmbedding V hV ρ U, hσU]
    have htri := state_traceDistance_triangle
      (pointerEmbedding V hV ρU)
      (pointerEmbedding V hV (pointerDephase ρU))
      (pgmReference ρ U)
    have hleg1 : TrDistance (pointerEmbedding V hV ρU) (pointerEmbedding V hV (pointerDephase ρU)) ≤
        Real.sqrt (dephasingGap ρU) := by
      rw [← pointerDephase_embedding V hV ρU, dephasingDistance_embedding V hV ρU]
      exact traceDistance_dephase_le ρU
    have hdep_emb : pointerEmbedding V hV (pointerDephase ρU) =
        cqState p (fun i => threeEmbedding ΓA ΓB ΓC (τ i)) := by
      rw [pointerDephase_eq_cq]
      exact threeEmbedding_cq p τ ΓA ΓB ΓC
    have hleg2 : TrDistance (pointerEmbedding V hV (pointerDephase ρU)) (pgmReference ρ U) ≤
        Real.sqrt (quantumConditionalCorrelation p τ) +
        Real.sqrt (localHolevoDeficit ρ U) := by
      rw [hdep_emb]
      change TrDistance (cqState p (fun i => threeEmbedding ΓA ΓB ΓC (τ i)))
        (threeReference p τ ΓA ΓB ΓC) ≤ _
      refine (threeReference_distance p τ ΓA ΓB ΓC).trans (add_le_add le_rfl ?_)
      apply Real.sqrt_le_sqrt
      exact add_le_add
        (add_le_add (pgm_error_le_holevoDeficit p (fun i => (τ i).traceRight))
          (pgm_error_le_holevoDeficit p (fun i => (τ i).traceLeft.traceRight)))
        (pgm_error_le_holevoDeficit p (fun i => (τ i).traceLeft.traceLeft))
    have hcombine : Real.sqrt (dephasingGap ρU) + Real.sqrt (quantumConditionalCorrelation p τ) ≤
        Real.sqrt (2 * (conditionalTotalCorrelation ρ + localLossSum ρ U)) := by
      rw [← admissible_coherence_correlation_sum ρ U hU]
      exact sqrt_add_sqrt_le_sqrt_two_mul _ _
        (dephasingGap_nonneg ρU) (quantumConditionalCorrelation_nonneg p τ)
    have hhol := localHolevoDeficit_eq ρ U hU
    rw [hhol] at hleg2
    linarith

theorem strongQD_isometricSBS_approximation.{u} {ι a b c : Type u}
    [Fintype ι] [DecidableEq ι] [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    (ρ : MState (ι × (a × b × c))) :
    ∃ U : Matrix.unitaryGroup ι ℂ,
      AdmissiblePointer ρ U ∧
      localLossSum ρ U = commonPointerLoss ρ ∧
      let ρU := rotated ρ U
      let p := pointerPrior ρU
      let σ := rotated (pgmReference ρ U) (star U)
      FixedPointerSBS3 p (rotated σ U) ∧
      TrDistance
        (pointerEmbedding (pgmLocalDilation ρ U) (pgmLocalDilation_isometry ρ U) ρ) σ ≤
        Real.sqrt (2 * (conditionalTotalCorrelation ρ + commonPointerLoss ρ)) +
        Real.sqrt (weakQDDeficit ρ + commonPointerLoss ρ) := by
  obtain ⟨U, hU, hmin⟩ := common_loss_attained ρ
  obtain ⟨hsbs, hdist⟩ := strongQD_isometricSBS_approximation_in_basis ρ U hU
  exact ⟨U, hU, hmin.symm, hsbs, by rwa [← hmin] at hdist⟩

theorem localHolevoDeficit_le_measurementDeficit (ρ : MState (ι × (a × b × c)))
    (U : Matrix.unitaryGroup ι ℂ) (ΛA : POVM X a) (ΛB : POVM Y b) (ΛC : POVM Z c) :
    localHolevoDeficit ρ U ≤
      measurementDeficit (pointerPrior (rotated ρ U)) (pointerConditional (rotated ρ U))
        ΛA ΛB ΛC := by
  let ρU := rotated ρ U
  let p := pointerPrior ρU
  let τ := pointerConditional ρU
  have hA := measuredInformation_le_holevo p (fun i => (τ i).traceRight) ΛA
  have hB := measuredInformation_le_holevo p (fun i => (τ i).traceLeft.traceRight) ΛB
  have hC := measuredInformation_le_holevo p (fun i => (τ i).traceLeft.traceLeft) ΛC
  unfold localHolevoDeficit measurementDeficit
  dsimp only
  linarith

theorem strongQD_original_dim_approximation (ρ : MState (ι × (a × b × c)))
    (U : Matrix.unitaryGroup ι ℂ) (hU : AdmissiblePointer ρ U)
    (hH : localHolevoDeficit ρ U = 0) :
    let ρU := rotated ρ U
    let pU := pointerPrior ρU
    let τU := pointerConditional ρU
    let σ := rotated (quantumProductReference pU τU) (star U)
    FixedPointerSBS3 pU (rotated σ U) ∧
    TrDistance ρ σ ≤ Real.sqrt (2 * (conditionalTotalCorrelation ρ + localLossSum ρ U)) := by
  intro ρU pU τU σ
  have hsat : LocalInformationSaturation pU τU := (localHolevoDeficit_zero_iff ρ U).mp hH
  obtain ⟨hsbs, hdist⟩ := arbitrary_state_sbs_approximation ρU hsat
  have hσU : rotated σ U = quantumProductReference pU τU :=
    rotated_star_rotated (quantumProductReference pU τU) U
  constructor
  · rw [hσU]
    exact hsbs
  · rw [← traceDistance_rotated ρ σ U, hσU]
    refine hdist.trans ?_
    rw [← admissible_coherence_correlation_sum ρ U hU]
    exact sqrt_add_sqrt_le_sqrt_two_mul _ _
      (dephasingGap_nonneg ρU) (quantumConditionalCorrelation_nonneg pU τU)

theorem mixedTriple_strongQD_control :
    let ρ := cqState (ProbDistribution.uniform : ProbDistribution (Fin 3)) mixedTriple
    commonPointerLoss ρ = 0 ∧
    conditionalTotalCorrelation ρ = 0 ∧
    weakQDDeficit ρ = 0 ∧
    (∀ i, (blockRecord i).m * (blockRecord i).m ≠ (blockRecord i).m) ∧
    ∃ U : Matrix.unitaryGroup (Fin 3) ℂ,
      AdmissiblePointer ρ U ∧
      FixedPointerSBS3 (pointerPrior (rotated ρ U))
        (rotated (rotated (pgmReference ρ U) (star U)) U) ∧
      TrDistance
        (pointerEmbedding (pgmLocalDilation ρ U) (pgmLocalDilation_isometry ρ U) ρ)
        (rotated (pgmReference ρ U) (star U)) = 0 := by
  dsimp only
  let ρ := cqState (ProbDistribution.uniform : ProbDistribution (Fin 3)) mixedTriple
  have hdef := (strongQD_zero_defects_iff ρ).mp ⟨1, by
    rw [rotated_one, pointerPrior_cq]
    exact three_mixed_sbs_control.1⟩
  obtain ⟨U, hU, _, hsbs, hdist⟩ := strongQD_isometricSBS_approximation ρ
  have hzero : TrDistance
      (pointerEmbedding (pgmLocalDilation ρ U) (pgmLocalDilation_isometry ρ U) ρ)
      (rotated (pgmReference ρ U) (star U)) = 0 := by
    rw [hdef.1, hdef.2.1, hdef.2.2] at hdist
    norm_num at hdist
    exact le_antisymm hdist (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (Matrix.traceNorm_nonneg _))
  exact ⟨hdef.1, hdef.2.1, hdef.2.2, blockRecord_mixed, U, hU, hsbs, hzero⟩

theorem inactiveQuantumBlocks_strongQD_control :
    let ρ := cqState (ProbDistribution.constant (0 : Fin 2)) inactiveQuantumBlocks
    commonPointerLoss ρ = 0 ∧
    conditionalTotalCorrelation ρ = 0 ∧
    weakQDDeficit ρ = 0 ∧
    principalBlock ρ 1 = 0 ∧
    0 < totalCorrelation (inactiveQuantumBlocks 1) ∧
    (inactiveQuantumBlocks 0).traceRight.m * (inactiveQuantumBlocks 1).traceRight.m ≠ 0 ∧
    ∃ U : Matrix.unitaryGroup (Fin 2) ℂ,
      AdmissiblePointer ρ U ∧
      FixedPointerSBS3 (pointerPrior (rotated ρ U))
        (rotated (rotated (pgmReference ρ U) (star U)) U) ∧
      TrDistance
        (pointerEmbedding (pgmLocalDilation ρ U) (pgmLocalDilation_isometry ρ U) ρ)
        (rotated (pgmReference ρ U) (star U)) = 0 := by
  dsimp only
  let ρ := cqState (ProbDistribution.constant (0 : Fin 2)) inactiveQuantumBlocks
  have hdef := (strongQD_zero_defects_iff ρ).mp ⟨1, by
    rw [rotated_one, pointerPrior_cq]
    exact inactive_entangled_control.1⟩
  obtain ⟨U, hU, _, hsbs, hdist⟩ := strongQD_isometricSBS_approximation ρ
  have hzero : TrDistance
      (pointerEmbedding (pgmLocalDilation ρ U) (pgmLocalDilation_isometry ρ U) ρ)
      (rotated (pgmReference ρ U) (star U)) = 0 := by
    rw [hdef.1, hdef.2.1, hdef.2.2] at hdist
    norm_num at hdist
    exact le_antisymm hdist (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (Matrix.traceNorm_nonneg _))
  exact ⟨hdef.1, hdef.2.1, hdef.2.2,
    inactive_common_pointer_control.2.2.1,
    inactive_common_pointer_control.2.2.2.1,
    inactive_common_pointer_control.2.2.2.2,
    U, hU, hsbs, hzero⟩

theorem coherentProductTriple_strongQD_control :
    ¬ LocalPointerFixed coherentProductTriple ∧
    0 < dephasingGap coherentProductTriple ∧
    commonPointerLoss coherentProductTriple = 0 ∧
    conditionalTotalCorrelation coherentProductTriple = 0 ∧
    weakQDDeficit coherentProductTriple = 0 ∧
    ∃ U : Matrix.unitaryGroup (Fin 2) ℂ,
      AdmissiblePointer coherentProductTriple U ∧
      localLossSum coherentProductTriple U = 0 ∧
      FixedPointerSBS3 (pointerPrior (rotated coherentProductTriple U))
        (rotated (rotated (pgmReference coherentProductTriple U) (star U)) U) ∧
      TrDistance
        (pointerEmbedding (pgmLocalDilation coherentProductTriple U)
          (pgmLocalDilation_isometry coherentProductTriple U) coherentProductTriple)
        (rotated (pgmReference coherentProductTriple U) (star U)) = 0 := by
  obtain ⟨hl, hc, hgap, hnl, hex⟩ := coherent_product_basis_control
  have hdef := (strongQD_zero_defects_iff coherentProductTriple).mp hex
  obtain ⟨U, hU, hmin, hsbs, hdist⟩ := strongQD_isometricSBS_approximation coherentProductTriple
  have hzero : TrDistance
      (pointerEmbedding (pgmLocalDilation coherentProductTriple U)
        (pgmLocalDilation_isometry coherentProductTriple U) coherentProductTriple)
      (rotated (pgmReference coherentProductTriple U) (star U)) = 0 := by
    rw [hdef.1, hdef.2.1, hdef.2.2] at hdist
    norm_num at hdist
    exact le_antisymm hdist (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (Matrix.traceNorm_nonneg _))
  exact ⟨hnl, hgap, hl, hc, hdef.2.2, U, hU, hmin.trans hl, hsbs, hzero⟩

theorem zxState_strongQD_control :
    projectiveDiscord (firstFragment zxState) = 0 ∧
    projectiveDiscord (secondFragment zxState) = 0 ∧
    projectiveDiscord (thirdFragment zxState) = 0 ∧
    0 < commonPointerLoss zxState ∧
    0 < weakQDDeficit zxState + commonPointerLoss zxState ∧
    ¬ ∃ U, FixedPointerSBS3 (pointerPrior (rotated zxState U)) (rotated zxState U) := by
  obtain ⟨hd1, hd2, hd3, hcl, _, _, _⟩ := zx_incompatible_record_control
  have hw : 0 ≤ weakQDDeficit zxState := weakQDDeficit_nonneg zxState
  have hno : ¬ ∃ U, FixedPointerSBS3 (pointerPrior (rotated zxState U)) (rotated zxState U) := by
    intro h
    exact hcl.ne' ((strongQD_zero_defects_iff zxState).mp h).1
  exact ⟨hd1, hd2, hd3, hcl, by linarith, hno⟩

theorem bellSpectators_strongQD_control :
    Sᵥₙ bellSpectators.traceRight - qMutualInfo (firstFragment bellSpectators) = -Real.log 2 ∧
    Sᵥₙ bellSpectators.traceRight - qMutualInfo (firstFragment bellSpectators) < 0 ∧
    weakQDDeficit bellSpectators = Real.log 2 ∧
    commonPointerLoss bellSpectators = Real.log 2 ∧
    0 < weakQDDeficit bellSpectators + commonPointerLoss bellSpectators ∧
    conditionalTotalCorrelation bellSpectators = 0 ∧
    ¬ ∃ U, FixedPointerSBS3 (pointerPrior (rotated bellSpectators U))
      (rotated bellSpectators U) := by
  have hS : Sᵥₙ bellSpectators.traceRight = Real.log 2 := by
    rw [bellSpectators, MState.traceRight_assoc, MState.traceRight_prod_eq,
      bellDensity, traceRight_pure_MES, MState.uniform, Sᵥₙ_ofClassical, Hₛ_uniform]
    norm_num
  have hI1 : qMutualInfo (firstFragment bellSpectators) = 2 * Real.log 2 := by
    rw [bell_spectator_fragments.1]
    exact bell_exact_mutualInfo_control
  have hI2 : qMutualInfo (secondFragment bellSpectators) = 0 := by
    rw [bell_spectator_fragments.2.1]
    exact (mutualInfo_zero_iff_product _).mpr (by simp)
  have hI3 : qMutualInfo (thirdFragment bellSpectators) = 0 := by
    rw [bell_spectator_fragments.2.2]
    exact (mutualInfo_zero_iff_product _).mpr (by simp)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hf1 : Sᵥₙ bellSpectators.traceRight - qMutualInfo (firstFragment bellSpectators) =
      -Real.log 2 := by
    rw [hS, hI1]; ring
  have hwqd : weakQDDeficit bellSpectators = Real.log 2 := by
    rw [weakQDDeficit, hS, hI1, hI2, hI3]; ring
  obtain ⟨hcl, hcl_pos, hcc, _⟩ := bell_spectator_positive_control
  have hno : ¬ ∃ U, FixedPointerSBS3 (pointerPrior (rotated bellSpectators U))
      (rotated bellSpectators U) := by
    intro h
    exact hcl_pos.ne' ((strongQD_zero_defects_iff bellSpectators).mp h).1
  exact ⟨hf1, by linarith, hwqd, hcl, by linarith, hcc, hno⟩

def smallPairKet : Ket (Fin 2 × Fin 2) where
  vec ij := if ij.1 = ij.2 then
    (if ij.1 = 0 then (Real.sqrt 255 : ℂ) else 1) / 16 else 0
  normalized' := by
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_div, Complex.normSq_ofReal,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 255)]

def smallPairDensity : MState (Fin 2 × Fin 2) := MState.pure smallPairKet

def smallPairCoin : ProbDistribution (Fin 2) :=
  ProbDistribution.coin ⟨255 / 256, by constructor <;> norm_num⟩

theorem smallPairDensity_matrix (i j k l : Fin 2) :
    smallPairDensity.m (i, j) (k, l) =
      if i = j ∧ k = l then
        ((if i = 0 then (Real.sqrt 255 : ℂ) else 1) *
         (if k = 0 then (Real.sqrt 255 : ℂ) else 1)) / 256 else 0 := by
  simp only [smallPairDensity, MState.pure_apply, smallPairKet, Ket.apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [Complex.conj_ofReal, map_ofNat] <;> ring

theorem smallPairDensity_marginals :
    smallPairDensity.traceRight = MState.ofClassical smallPairCoin ∧
    smallPairDensity.traceLeft = MState.ofClassical smallPairCoin := by
  have hsq : (Real.sqrt 255 : ℂ) * (Real.sqrt 255 : ℂ) = 255 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  constructor
  · apply MState.ext_m
    ext i j
    change (∑ k, smallPairDensity.m (i, k) (j, k)) = (MState.ofClassical smallPairCoin).m i j
    simp_rw [smallPairDensity_matrix]
    rw [SpectrumBroadcastIndependenceBoundary.classical_apply]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, smallPairCoin, ProbDistribution.coin, hsq]
    norm_num
  · apply MState.ext_m
    ext i j
    change (∑ k, smallPairDensity.m (k, i) (k, j)) = (MState.ofClassical smallPairCoin).m i j
    simp_rw [smallPairDensity_matrix]
    rw [SpectrumBroadcastIndependenceBoundary.classical_apply]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, smallPairCoin, ProbDistribution.coin, hsq]
    norm_num

theorem smallPairDensity_dephase :
    pointerDephase smallPairDensity = cqState smallPairCoin basisRecord := by
  have hsq : (Real.sqrt 255 : ℂ) * (Real.sqrt 255 : ℂ) = 255 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  apply MState.ext_m
  ext ⟨s, x⟩ ⟨t, y⟩
  rw [pointerDephase_apply, smallPairDensity_matrix, quantum_cq_blocks]
  simp only [basisRecord, SpectrumBroadcastIndependenceBoundary.classical_apply]
  fin_cases s <;> fin_cases t <;> fin_cases x <;> fin_cases y <;>
    simp [smallPairCoin, ProbDistribution.coin, ProbDistribution.constant, hsq]
  norm_num

theorem smallPairCoin_entropy : Hₛ smallPairCoin = Real.binEntropy (1 / 256 : ℝ) := by
  rw [smallPairCoin, Hₛ_coin]
  change Real.binEntropy (255 / 256 : ℝ) = Real.binEntropy (1 / 256 : ℝ)
  rw [show (255 / 256 : ℝ) = 1 - 1 / 256 by norm_num, Real.binEntropy_one_sub]

theorem smallPairDensity_info_and_loss :
    Sᵥₙ smallPairDensity.traceRight = Real.binEntropy (1 / 256 : ℝ) ∧
    qMutualInfo smallPairDensity = 2 * Real.binEntropy (1 / 256 : ℝ) ∧
    projectiveLoss smallPairDensity 1 = Real.binEntropy (1 / 256 : ℝ) := by
  have hS : Sᵥₙ smallPairDensity.traceRight = Real.binEntropy (1 / 256 : ℝ) := by
    rw [smallPairDensity_marginals.1, Sᵥₙ_ofClassical, smallPairCoin_entropy]
  have hSL : Sᵥₙ smallPairDensity.traceLeft = Real.binEntropy (1 / 256 : ℝ) := by
    rw [smallPairDensity_marginals.2, Sᵥₙ_ofClassical, smallPairCoin_entropy]
  have hI : qMutualInfo smallPairDensity = 2 * Real.binEntropy (1 / 256 : ℝ) := by
    rw [qMutualInfo, hS, hSL, smallPairDensity, Sᵥₙ_of_pure_zero]
    ring
  have hJ : projectiveInformation smallPairDensity 1 = Real.binEntropy (1 / 256 : ℝ) := by
    rw [projectiveInformation, rotated_one, smallPairDensity_dephase]
    rw [(cq_mutualInfo_eq_pointerEntropy_iff smallPairCoin basisRecord).mpr
      (fun i j hij _ _ => basisRecord_orthogonal i j hij), smallPairCoin_entropy]
  exact ⟨hS, hI, by rw [projectiveLoss, hI, hJ]; ring⟩

def twoPairState : MState (Fin 2 × (Fin 2 × Fin 2 × Fin 2)) :=
  (smallPairDensity.prod smallPairDensity).assoc

theorem twoPairState_fragments :
    firstFragment twoPairState = smallPairDensity ∧
    secondFragment twoPairState = smallPairDensity.traceRight.prod smallPairDensity.traceRight ∧
    thirdFragment twoPairState = smallPairDensity.traceRight.prod smallPairDensity.traceLeft := by
  have hl : lastTwoFragments twoPairState = smallPairDensity.traceRight.prod smallPairDensity :=
    lastTwo_assoc_product _ _
  refine ⟨by simp [twoPairState, firstFragment], ?_, ?_⟩
  · simp only [secondFragment, hl, first_reduction_product]
  · simp only [thirdFragment, hl, other_reduction_product]

theorem twoPairState_admissible_one : AdmissiblePointer twoPairState 1 := by
  rw [AdmissiblePointer, rotated_one, dephase_traceRight]
  have htr : twoPairState.traceRight = MState.ofClassical smallPairCoin := by
    rw [twoPairState, MState.traceRight_assoc, MState.traceRight_prod_eq,
      smallPairDensity_marginals.1]
  rw [htr]
  apply MState.ext_m
  ext i j
  rw [SpectrumBroadcastIndependenceBoundary.classical_apply,
    SpectrumBroadcastIndependenceBoundary.classical_apply]
  by_cases hij : i = j
  · subst j
    simp only [↓reduceIte]
    have hdiag := pointerPrior_diagonal twoPairState i
    rw [htr, SpectrumBroadcastIndependenceBoundary.classical_apply] at hdiag
    simp only [↓reduceIte] at hdiag
    exact hdiag.symm
  · simp [hij]

theorem twoPairState_not_blocks_commute : ¬ BlocksCommute twoPairState := by
  intro h
  have hc := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1)
    (h (.inl (0, 0)) (.inl (0, 1))).eq
  simp only [localSystemBlock, Sum.elim_inl, systemBlock, twoPairState_fragments.1,
    Matrix.mul_apply, Fin.sum_univ_two, smallPairDensity_matrix] at hc
  have hsq : (Real.sqrt 255 : ℂ) * (Real.sqrt 255 : ℂ) = 255 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hsqrt0 : (Real.sqrt 255 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 255)).ne'
  simp only [Fin.isValue, and_self, ↓reduceIte, zero_ne_one, and_false, one_ne_zero, false_and,
    mul_zero, add_zero, mul_one] at hc
  rw [hsq] at hc
  have h255 : (255 / 256 : ℂ) * ((Real.sqrt 255 : ℂ) / 256) ≠ 0 :=
    mul_ne_zero (by norm_num) (div_ne_zero hsqrt0 (by norm_num))
  exact h255 hc

theorem twoPairState_strongQD_control :
    0 < commonPointerLoss twoPairState ∧
    0 < conditionalTotalCorrelation twoPairState ∧
    0 < weakQDDeficit twoPairState ∧
    Real.sqrt (2 * (conditionalTotalCorrelation twoPairState + commonPointerLoss twoPairState)) +
      Real.sqrt (weakQDDeficit twoPairState + commonPointerLoss twoPairState) < 1 := by
  have hS : Sᵥₙ twoPairState.traceRight = Real.binEntropy (1 / 256 : ℝ) := by
    rw [twoPairState, MState.traceRight_assoc, MState.traceRight_prod_eq]
    exact smallPairDensity_info_and_loss.1
  have hpos_bin : 0 < Real.binEntropy (1 / 256 : ℝ) :=
    Real.binEntropy_pos (by norm_num) (by norm_num)
  have hcl_pos : 0 < commonPointerLoss twoPairState := by
    apply lt_of_le_of_ne (common_loss_nonneg twoPairState)
    intro h
    exact twoPairState_not_blocks_commute
      ((common_loss_zero_iff_blocks_commute twoPairState).mp h.symm)
  have hcl_le : commonPointerLoss twoPairState ≤ Real.binEntropy (1 / 256 : ℝ) := by
    refine (common_loss_le twoPairState 1 twoPairState_admissible_one).trans_eq ?_
    rw [localLossSum, twoPairState_fragments.1, twoPairState_fragments.2.1,
      twoPairState_fragments.2.2, smallPairDensity_info_and_loss.2.2,
      projectiveLoss_product, projectiveLoss_product, add_zero, add_zero]
  have hcc : conditionalTotalCorrelation twoPairState = 2 * Real.binEntropy (1 / 256 : ℝ) := by
    rw [conditionalTotalCorrelation, twoPairState_fragments.1, twoPairState_fragments.2.1,
      twoPairState_fragments.2.2]
    simp only [twoPairState, MState.traceRight_assoc, MState.traceRight_prod_eq,
      Sᵥₙ_of_assoc_eq, entropy_product]
    have hI := smallPairDensity_info_and_loss.2.1
    unfold qMutualInfo at hI
    linarith
  have hwqd : weakQDDeficit twoPairState = Real.binEntropy (1 / 256 : ℝ) := by
    have hI2 : qMutualInfo (secondFragment twoPairState) = 0 := by
      rw [twoPairState_fragments.2.1]
      exact (mutualInfo_zero_iff_product _).mpr (by simp)
    have hI3 : qMutualInfo (thirdFragment twoPairState) = 0 := by
      rw [twoPairState_fragments.2.2]
      exact (mutualInfo_zero_iff_product _).mpr (by simp)
    rw [weakQDDeficit, hS, twoPairState_fragments.1, smallPairDensity_info_and_loss.2.1, hI2, hI3]
    ring
  have hbin_lt : Real.binEntropy (1 / 256 : ℝ) < 9 / 256 := by
    have hlog2 : Real.log (2 : ℝ) < 1 := by
      have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
      linarith
    have h1 : Real.log ((1 / 256 : ℝ)⁻¹) < 8 := by
      rw [show (1 / 256 : ℝ)⁻¹ = (2 : ℝ) ^ 8 by norm_num, Real.log_pow]
      norm_num
      linarith
    have h2 : Real.log ((255 / 256 : ℝ)⁻¹) ≤ 1 / 255 := by
      rw [show (255 / 256 : ℝ)⁻¹ = 256 / 255 by norm_num]
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 256 / 255)
      linarith
    rw [Real.binEntropy, show (1 : ℝ) - 1 / 256 = 255 / 256 by norm_num]
    nlinarith
  have hsq1 : Real.sqrt (2 * (conditionalTotalCorrelation twoPairState +
      commonPointerLoss twoPairState)) < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hsq2 : Real.sqrt (weakQDDeficit twoPairState +
      commonPointerLoss twoPairState) < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  exact ⟨hcl_pos, by linarith, by linarith, by linarith⟩

assert_pure_kernel weakQDDeficit
assert_pure_kernel localHolevoDeficit
assert_pure_kernel admissible_pointerPrior_entropy
assert_pure_kernel admissible_coherence_correlation_sum
assert_pure_kernel rotated_fragment_holevo
assert_pure_kernel localHolevoDeficit_eq
assert_pure_kernel localHolevoDeficit_nonneg
assert_pure_kernel localHolevoDeficit_zero_iff
assert_pure_kernel weak_monotonicity
assert_pure_kernel pairwise_weakQD_nonneg
assert_pure_kernel weakQD_pair12_nonneg
assert_pure_kernel weakQD_pair23_nonneg
assert_pure_kernel weakQD_pair13_nonneg
assert_pure_kernel weakQDDeficit_nonneg
assert_pure_kernel weakQDDeficit_zero_iff_originalLocalSaturation
assert_pure_kernel strongQD_zero_defects_iff
assert_pure_kernel strongQD_zero_defects_iff_blocks_commute
assert_pure_kernel rotated_star_rotated
assert_pure_kernel traceDistance_rotated
assert_pure_kernel rotated_pointerEmbedding
assert_pure_kernel threeSpaceDecidableEq
assert_pure_kernel cqThreeSpaceDecidableEq
assert_pure_kernel pgmLocalDilation
assert_pure_kernel pgmLocalDilation_isometry
assert_pure_kernel pgmReference
assert_pure_kernel pgmReference_sbs
assert_pure_kernel strongQD_isometricSBS_approximation_in_basis
assert_pure_kernel strongQD_isometricSBS_approximation
assert_pure_kernel localHolevoDeficit_le_measurementDeficit
assert_pure_kernel strongQD_original_dim_approximation
assert_pure_kernel mixedTriple_strongQD_control
assert_pure_kernel inactiveQuantumBlocks_strongQD_control
assert_pure_kernel coherentProductTriple_strongQD_control
assert_pure_kernel zxState_strongQD_control
assert_pure_kernel bellSpectators_strongQD_control
assert_pure_kernel smallPairKet
assert_pure_kernel smallPairDensity
assert_pure_kernel smallPairCoin
assert_pure_kernel smallPairDensity_matrix
assert_pure_kernel smallPairDensity_marginals
assert_pure_kernel smallPairDensity_dephase
assert_pure_kernel smallPairCoin_entropy
assert_pure_kernel smallPairDensity_info_and_loss
assert_pure_kernel twoPairState
assert_pure_kernel twoPairState_fragments
assert_pure_kernel twoPairState_admissible_one
assert_pure_kernel twoPairState_not_blocks_commute
assert_pure_kernel twoPairState_strongQD_control

end PhysProof.QuantumDarwinism.SpectrumBroadcastStrongQDApproximation
