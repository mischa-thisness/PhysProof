import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Util.AssertNoSorry

/-! Hilbert Space QM — States as vectors, observables as self-adjoint operators, Born rule for measurement. -/

namespace PhysProof

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def QuantumState (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :=
  { ψ : H // ‖ψ‖ = 1 }

def isVacuumState (Ω : H) (H_op : H →L[ℂ] H) : Prop :=
  ‖Ω‖ = 1 ∧ H_op Ω = 0

structure Observable (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  op : H →L[ℂ] H
  isSelfAdj : IsSelfAdjoint op

noncomputable def Observable.spectrum' (A : Observable H) : Set ℂ :=
  spectrum ℂ A.op

theorem Observable.spectrum_real (A : Observable H) :
    A.spectrum' ⊆ {z : ℂ | z.im = 0} := by
  intro z hz
  exact A.isSelfAdj.im_eq_zero_of_mem_spectrum hz

noncomputable def identityObservable : Observable H where
  op := 1
  isSelfAdj := IsSelfAdjoint.one (H →L[ℂ] H)

noncomputable def expectationValue (A : Observable H) (ψ : QuantumState H) : ℝ :=
  (inner (𝕜 := ℂ) ψ.1 (A.op ψ.1)).re

theorem expectationValue_real (A : Observable H) (ψ : QuantumState H) :
    (inner (𝕜 := ℂ) ψ.1 (A.op ψ.1)).im = 0 := by
  have h_adj : ContinuousLinearMap.adjoint A.op = A.op := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact A.isSelfAdj
  apply (RCLike.conj_eq_iff_im (K := ℂ)).mp
  calc (starRingEnd ℂ) (inner (𝕜 := ℂ) ψ.1 (A.op ψ.1))
      = inner (𝕜 := ℂ) (A.op ψ.1) ψ.1 := inner_conj_symm _ _
    _ = inner (𝕜 := ℂ) ((ContinuousLinearMap.adjoint A.op) ψ.1) ψ.1 := by rw [h_adj]
    _ = inner (𝕜 := ℂ) ψ.1 (A.op ψ.1) := ContinuousLinearMap.adjoint_inner_left A.op ψ.1 ψ.1

theorem identityObservable_expectation (ψ : QuantumState H) :
    expectationValue identityObservable ψ = 1 := by
  unfold expectationValue identityObservable
  simp only [ContinuousLinearMap.one_apply]
  show RCLike.re (inner (𝕜 := ℂ) ψ.1 ψ.1) = 1
  rw [inner_self_eq_norm_sq]
  simp [ψ.2]

noncomputable def variance (A : Observable H) (ψ : QuantumState H) : ℝ :=
  expectationValue ⟨A.op * A.op, A.isSelfAdj.pow 2⟩ ψ -
  (expectationValue A ψ)^2

noncomputable def stdDev (A : Observable H) (ψ : QuantumState H) : ℝ :=
  Real.sqrt (variance A ψ)

def commutator (A B : H →L[ℂ] H) : H →L[ℂ] H :=
  A * B - B * A

def isCompatible (A B : Observable H) : Prop :=
  commutator A.op B.op = 0

private lemma inner_eq_ofReal_re (A : Observable H) (ψ : QuantumState H) :
    inner (𝕜 := ℂ) ψ.1 (A.op ψ.1) = ↑((inner (𝕜 := ℂ) ψ.1 (A.op ψ.1)).re) :=
  Complex.ext (by simp) (by simp [expectationValue_real A ψ])

private lemma norm_sq_shifted (A : Observable H) (ψ : QuantumState H) :
    ‖A.op ψ.1 - (↑(expectationValue A ψ) : ℂ) • ψ.1‖^2 = variance A ψ := by
  have h_unit := ψ.2
  have h_adj : ContinuousLinearMap.adjoint A.op = A.op := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact A.isSelfAdj
  unfold variance expectationValue
  simp only [ContinuousLinearMap.mul_apply]
  rw [sq, ← @inner_self_eq_norm_mul_norm ℂ H]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right]
  rw [show inner (𝕜 := ℂ) ψ.1 ψ.1 = (1 : ℂ) from by
    rw [inner_self_eq_norm_sq_to_K]; simp [h_unit]]
  rw [show inner (𝕜 := ℂ) (A.op ψ.1) ψ.1 =
    starRingEnd ℂ (inner (𝕜 := ℂ) ψ.1 (A.op ψ.1)) from by rw [inner_conj_symm]]
  rw [show inner (𝕜 := ℂ) (A.op ψ.1) (A.op ψ.1) =
    inner (𝕜 := ℂ) ψ.1 (A.op (A.op ψ.1)) from by
    rw [← ContinuousLinearMap.adjoint_inner_right A.op ψ.1 (A.op ψ.1), h_adj]]
  rw [inner_eq_ofReal_re A ψ]
  simp [Complex.conj_ofReal, mul_one]
  ring

private lemma stdDev_eq_norm_shifted (A : Observable H) (ψ : QuantumState H) :
    stdDev A ψ = ‖A.op ψ.1 - (↑(expectationValue A ψ) : ℂ) • ψ.1‖ := by
  unfold stdDev
  rw [← norm_sq_shifted]
  exact Real.sqrt_sq (norm_nonneg _)

private lemma commutator_inner_selfAdj (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (x : H) :
    inner (𝕜 := ℂ) x ((A * B - B * A) x) =
    inner (𝕜 := ℂ) (A x) (B x) - inner (𝕜 := ℂ) (B x) (A x) := by
  have hA_adj : ContinuousLinearMap.adjoint A = A := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact hA
  have hB_adj : ContinuousLinearMap.adjoint B = B := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact hB
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, inner_sub_right]
  congr 1
  · rw [← ContinuousLinearMap.adjoint_inner_right A, hA_adj]
  · rw [← ContinuousLinearMap.adjoint_inner_right B, hB_adj]

private lemma commutator_inner_eq (A B : Observable H) (ψ : QuantumState H) :
    inner (𝕜 := ℂ) ψ.1 (commutator A.op B.op ψ.1) =
    inner (𝕜 := ℂ) (A.op ψ.1 - (↑(expectationValue A ψ) : ℂ) • ψ.1)
      (B.op ψ.1 - (↑(expectationValue B ψ) : ℂ) • ψ.1) -
    starRingEnd ℂ (inner (𝕜 := ℂ) (A.op ψ.1 - (↑(expectationValue A ψ) : ℂ) • ψ.1)
      (B.op ψ.1 - (↑(expectationValue B ψ) : ℂ) • ψ.1)) := by
  set A' := A.op - (↑(expectationValue A ψ) : ℂ) • (1 : H →L[ℂ] H)
  set B' := B.op - (↑(expectationValue B ψ) : ℂ) • (1 : H →L[ℂ] H)
  have hA' : IsSelfAdjoint A' := by
    apply IsSelfAdjoint.sub A.isSelfAdj
    rw [IsSelfAdjoint, star_smul, star_one]; congr 1
  have hB' : IsSelfAdjoint B' := by
    apply IsSelfAdjoint.sub B.isSelfAdj
    rw [IsSelfAdjoint, star_smul, star_one]; congr 1
  have h_comm : A' * B' - B' * A' = A.op * B.op - B.op * A.op := by
    ext x
    simp only [A', B', ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
      map_sub, map_smul]
    module
  unfold commutator
  rw [← h_comm, commutator_inner_selfAdj A' B' hA' hB' ψ.1]
  rw [show A' ψ.1 = A.op ψ.1 - (↑(expectationValue A ψ) : ℂ) • ψ.1 from rfl]
  rw [show B' ψ.1 = B.op ψ.1 - (↑(expectationValue B ψ) : ℂ) • ψ.1 from rfl]
  congr 1
  rw [inner_conj_symm]

theorem uncertainty_principle (A B : Observable H) (ψ : QuantumState H) :
    stdDev A ψ * stdDev B ψ ≥
    (1 / 2) * ‖(inner (𝕜 := ℂ) ψ.1 (commutator A.op B.op ψ.1) : ℂ)‖ := by
  rw [stdDev_eq_norm_shifted A ψ, stdDev_eq_norm_shifted B ψ]
  set u := A.op ψ.1 - (↑(expectationValue A ψ) : ℂ) • ψ.1
  set v := B.op ψ.1 - (↑(expectationValue B ψ) : ℂ) • ψ.1
  have h_comm := commutator_inner_eq A B ψ
  have h_bound : ‖(inner (𝕜 := ℂ) ψ.1 (commutator A.op B.op ψ.1) : ℂ)‖ ≤
      2 * ‖(inner (𝕜 := ℂ) u v : ℂ)‖ := by
    rw [h_comm]
    calc ‖(inner (𝕜 := ℂ) u v : ℂ) - starRingEnd ℂ (inner (𝕜 := ℂ) u v)‖
        ≤ ‖(inner (𝕜 := ℂ) u v : ℂ)‖ + ‖starRingEnd ℂ (inner (𝕜 := ℂ) u v)‖ := norm_sub_le _ _
      _ = 2 * ‖(inner (𝕜 := ℂ) u v : ℂ)‖ := by rw [RCLike.norm_conj]; ring
  have h_cs := norm_inner_le_norm (𝕜 := ℂ) u v
  linarith

noncomputable def timeEvolution (H_op : Observable H) (t : ℝ) : H →L[ℂ] H :=
  NormedSpace.exp ((-Complex.I * ↑t) • H_op.op)

private lemma timeEvolution_arg_skewAdj (H_op : Observable H) (t : ℝ) :
    ((-Complex.I * ↑t) • H_op.op) ∈ skewAdjoint (H →L[ℂ] H) := by
  rw [skewAdjoint.mem_iff, star_smul, H_op.isSelfAdj.star_eq]
  simp [Complex.conj_ofReal, Complex.conj_I]

private noncomputable instance : NormedAlgebra ℚ (H →L[ℂ] H) :=
  NormedAlgebra.restrictScalars ℚ ℂ (H →L[ℂ] H)

theorem timeEvolution_unitary (H_op : Observable H) (t : ℝ) :
    (timeEvolution H_op t).adjoint * timeEvolution H_op t = 1 := by
  have hmem := NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    (timeEvolution_arg_skewAdj H_op t)
  rw [Unitary.mem_iff] at hmem
  simp only [ContinuousLinearMap.star_eq_adjoint] at hmem
  exact hmem.1

private lemma commutator_skewAdj (A B : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    star (commutator A B) = -commutator A B := by
  unfold commutator
  simp only [star_sub, star_mul, hA.star_eq, hB.star_eq, neg_sub]

private lemma eq_zero_of_selfAdj_and_skewAdj (T : H →L[ℂ] H)
    (hsa : IsSelfAdjoint T) (hskew : star T = -T) : T = 0 := by
  have heq : T = -T := by rw [← hskew]; exact hsa.star_eq.symm
  have h1 : T + T = 0 := by
    nth_rw 1 [heq]
    exact neg_add_cancel T
  have h2 : (2 : ℂ) • T = 0 := by rw [two_smul]; exact h1
  rwa [smul_eq_zero, or_iff_right (two_ne_zero' ℂ)] at h2

private lemma commutator_eq_zero_of_selfAdj (A H_op : Observable H)
    (hcomm : IsSelfAdjoint (commutator A.op H_op.op)) :
    commutator A.op H_op.op = 0 :=
  eq_zero_of_selfAdj_and_skewAdj _ hcomm
    (commutator_skewAdj A.op H_op.op A.isSelfAdj H_op.isSelfAdj)

private lemma commute_timeEvolution_of_commutator_zero (A H_op : Observable H) (t : ℝ)
    (hzero : commutator A.op H_op.op = 0) :
    Commute A.op (timeEvolution H_op t) := by
  unfold timeEvolution
  have hcomm : Commute A.op H_op.op := by
    unfold commutator at hzero
    rwa [sub_eq_zero] at hzero
  exact (hcomm.smul_right _).exp_right

private lemma expectationValue_const_of_commutator_zero (A H_op : Observable H)
    (ψ : QuantumState H) (hevo : ∀ t, ‖timeEvolution H_op t ψ.1‖ = 1)
    (hzero : commutator A.op H_op.op = 0) (t : ℝ) :
    expectationValue A ⟨timeEvolution H_op t ψ.1, hevo t⟩ =
    expectationValue A ψ := by
  unfold expectationValue
  have hc := commute_timeEvolution_of_commutator_zero A H_op t hzero
  have hAU : A.op (timeEvolution H_op t ψ.1) = timeEvolution H_op t (A.op ψ.1) := by
    have := hc.eq
    exact congr_fun (congr_arg DFunLike.coe this) ψ.1
  rw [hAU]
  have hunit := timeEvolution_unitary H_op t
  rw [show (inner (𝕜 := ℂ) (timeEvolution H_op t ψ.1) (timeEvolution H_op t (A.op ψ.1))) =
      (inner (𝕜 := ℂ) ψ.1 (A.op ψ.1)) from by
    rw [← ContinuousLinearMap.adjoint_inner_left (timeEvolution H_op t)]
    simp only [← ContinuousLinearMap.comp_apply]
    rw [show (timeEvolution H_op t).adjoint ∘L timeEvolution H_op t =
      (timeEvolution H_op t).adjoint * timeEvolution H_op t from rfl]
    rw [hunit]
    simp]

theorem ehrenfest (A H_op : Observable H) (ψ : QuantumState H)
    (hevo : ∀ t, ‖timeEvolution H_op t ψ.1‖ = 1)
    (hcomm : IsSelfAdjoint (commutator A.op H_op.op)) :
    HasDerivAt (fun t =>
      expectationValue A ⟨timeEvolution H_op t ψ.1, hevo t⟩) 0 0 ↔
    expectationValue ⟨commutator A.op H_op.op, hcomm⟩ ψ = 0 := by
  have hzero := commutator_eq_zero_of_selfAdj A H_op hcomm
  constructor
  ·
    intro _
    unfold expectationValue
    simp [hzero]
  ·
    intro _
    have hconst : (fun t => expectationValue A ⟨timeEvolution H_op t ψ.1, hevo t⟩) =
        fun _ => expectationValue A ψ := by
      ext t
      exact expectationValue_const_of_commutator_zero A H_op ψ hevo hzero t
    rw [hconst]
    exact hasDerivAt_const _ _

private instance : IsScalarTower ℝ ℂ H := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
private instance : IsScalarTower ℝ ℂ (H →L[ℂ] H) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

theorem timeEvolution_hasDerivAt (H_op : Observable H) (t : ℝ) :
    HasDerivAt (fun s : ℝ => timeEvolution H_op s)
      ((-Complex.I) • (timeEvolution H_op t * H_op.op)) t := by
  have hsmul : ∀ s : ℝ,
      (-Complex.I * (↑s : ℂ)) • H_op.op = s • ((-Complex.I) • H_op.op) := fun s => by
    rw [← smul_assoc, Complex.real_smul, mul_comm]
  have hexp : NormedSpace.exp (t • ((-Complex.I) • H_op.op)) = timeEvolution H_op t := by
    rw [timeEvolution, hsmul t]
  have key : (fun s : ℝ => timeEvolution H_op s)
      = fun s : ℝ => NormedSpace.exp (s • ((-Complex.I) • H_op.op)) := by
    funext s; rw [timeEvolution, hsmul s]
  rw [key, show ((-Complex.I) • (timeEvolution H_op t * H_op.op))
      = NormedSpace.exp (t • ((-Complex.I) • H_op.op)) * ((-Complex.I) • H_op.op) from by
        rw [hexp, mul_smul_comm]]
  exact hasDerivAt_exp_smul_const ((-Complex.I) • H_op.op) t

private theorem hasDerivAt_clm_comp {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]
    (L : F →L[ℂ] G) {g : ℝ → F} {g' : F} {t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => L (g s)) (L g') t := by
  have h := (hasDerivAt_const t (L.restrictScalars ℝ)).clm_apply hg
  simpa using h

theorem timeEvolution_hasDerivAt_apply (H_op : Observable H) (ψ : QuantumState H) (t : ℝ) :
    HasDerivAt (fun s : ℝ => timeEvolution H_op s ψ.1)
      ((-Complex.I) • (H_op.op (timeEvolution H_op t ψ.1))) t := by
  have hC : Commute (timeEvolution H_op t) H_op.op := by
    change Commute (NormedSpace.exp ((-Complex.I * (↑t : ℂ)) • H_op.op)) H_op.op
    exact ((Commute.refl H_op.op).smul_left (-Complex.I * (↑t : ℂ))).exp_left
  have hcomm_U : timeEvolution H_op t (H_op.op ψ.1) = H_op.op (timeEvolution H_op t ψ.1) := by
    simpa [ContinuousLinearMap.mul_apply] using congr_fun (congr_arg DFunLike.coe hC.eq) ψ.1
  have h0 := hasDerivAt_clm_comp (ContinuousLinearMap.apply ℂ H ψ.1)
    (timeEvolution_hasDerivAt H_op t)
  simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply] at h0
  rwa [hcomm_U] at h0

theorem ehrenfest_general (A H_op : Observable H) (ψ : QuantumState H) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ => inner (𝕜 := ℂ) (timeEvolution H_op s ψ.1) (A.op (timeEvolution H_op s ψ.1)))
      (Complex.I * inner (𝕜 := ℂ) (timeEvolution H_op t ψ.1)
        (commutator H_op.op A.op (timeEvolution H_op t ψ.1))) t := by
  have h_adjH : ContinuousLinearMap.adjoint H_op.op = H_op.op := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact H_op.isSelfAdj
  have hf : HasDerivAt (fun s : ℝ => timeEvolution H_op s ψ.1)
      ((-Complex.I) • (H_op.op (timeEvolution H_op t ψ.1))) t :=
    timeEvolution_hasDerivAt_apply H_op ψ t
  have hAf : HasDerivAt (fun s : ℝ => A.op (timeEvolution H_op s ψ.1))
      (A.op ((-Complex.I) • (H_op.op (timeEvolution H_op t ψ.1)))) t :=
    hasDerivAt_clm_comp A.op hf
  have key : Complex.I * inner (𝕜 := ℂ) (timeEvolution H_op t ψ.1)
        (commutator H_op.op A.op (timeEvolution H_op t ψ.1))
      = inner (𝕜 := ℂ) (timeEvolution H_op t ψ.1)
          (A.op ((-Complex.I) • (H_op.op (timeEvolution H_op t ψ.1))))
        + inner (𝕜 := ℂ) ((-Complex.I) • (H_op.op (timeEvolution H_op t ψ.1)))
          (A.op (timeEvolution H_op t ψ.1)) := by
    set U := timeEvolution H_op t ψ.1
    have hcomm_apply : commutator H_op.op A.op U = H_op.op (A.op U) - A.op (H_op.op U) := by
      simp only [commutator, ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply]
    have hHA : inner (𝕜 := ℂ) (H_op.op U) (A.op U) = inner (𝕜 := ℂ) U (H_op.op (A.op U)) := by
      have h := ContinuousLinearMap.adjoint_inner_left H_op.op (A.op U) U
      rwa [h_adjH] at h
    rw [hcomm_apply, inner_sub_right, map_smul, inner_smul_right, inner_smul_left, hHA]
    simp only [map_neg, Complex.conj_I, neg_neg]
    ring
  rw [key]
  exact hf.inner ℂ hAf

theorem ehrenfest_general_expectation (A H_op : Observable H) (ψ : QuantumState H)
    (hevo : ∀ s, ‖timeEvolution H_op s ψ.1‖ = 1) (t : ℝ) :
    HasDerivAt (fun s : ℝ => expectationValue A ⟨timeEvolution H_op s ψ.1, hevo s⟩)
      (Complex.I * inner (𝕜 := ℂ) (timeEvolution H_op t ψ.1)
        (commutator H_op.op A.op (timeEvolution H_op t ψ.1))).re t := by
  have h := (hasDerivAt_const t Complex.reCLM).clm_apply (ehrenfest_general A H_op ψ t)
  simpa [expectationValue, Complex.reCLM_apply] using h

noncomputable def survivalAmplitude (H_op : Observable H) (ψ : QuantumState H) (t : ℝ) : ℂ :=
  inner (𝕜 := ℂ) ψ.1 (timeEvolution H_op t ψ.1)

private lemma timeEvolution_zero (H_op : Observable H) : timeEvolution H_op 0 = 1 := by
  unfold timeEvolution
  simp [NormedSpace.exp_zero]

theorem survivalAmplitude_zero (H_op : Observable H) (ψ : QuantumState H) :
    survivalAmplitude H_op ψ 0 = 1 := by
  unfold survivalAmplitude
  rw [timeEvolution_zero, ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K, ψ.2]
  norm_num

theorem survivalAmplitude_hasDerivAt (H_op : Observable H) (ψ : QuantumState H) (t : ℝ) :
    HasDerivAt (survivalAmplitude H_op ψ)
      (-Complex.I * inner (𝕜 := ℂ) ψ.1 (H_op.op (timeEvolution H_op t ψ.1))) t := by
  have hf : HasDerivAt (fun _ : ℝ => ψ.1) 0 t := hasDerivAt_const t ψ.1
  have hg : HasDerivAt (fun s : ℝ => timeEvolution H_op s ψ.1)
      ((-Complex.I) • (H_op.op (timeEvolution H_op t ψ.1))) t :=
    timeEvolution_hasDerivAt_apply H_op ψ t
  have h := hf.inner ℂ hg
  convert h using 1 <;>
    first | rfl | simp only [survivalAmplitude, inner_smul_right, inner_zero_left, add_zero]

theorem survivalAmplitude_hasDerivAt_zero (H_op : Observable H) (ψ : QuantumState H) :
    HasDerivAt (survivalAmplitude H_op ψ)
      (-Complex.I * (expectationValue H_op ψ : ℂ)) 0 := by
  have h := survivalAmplitude_hasDerivAt H_op ψ 0
  rw [timeEvolution_zero] at h
  simp only [ContinuousLinearMap.one_apply] at h
  have hreal : inner (𝕜 := ℂ) ψ.1 (H_op.op ψ.1) = (expectationValue H_op ψ : ℂ) := by
    apply Complex.ext
    · simp [expectationValue]
    · simp [expectationValue_real H_op ψ]
  rwa [hreal] at h

theorem timeEvolution_inner_map (H_op : Observable H) (t : ℝ) (x y : H) :
    inner (𝕜 := ℂ) (timeEvolution H_op t x) (timeEvolution H_op t y)
      = inner (𝕜 := ℂ) x y := by
  have hkey : (timeEvolution H_op t).adjoint (timeEvolution H_op t x) = x := by
    have h := congr_fun (congr_arg DFunLike.coe (timeEvolution_unitary H_op t)) x
    simpa [ContinuousLinearMap.mul_apply] using h
  rw [← ContinuousLinearMap.adjoint_inner_left (timeEvolution H_op t) y
        (timeEvolution H_op t x), hkey]

theorem timeEvolution_isometry (H_op : Observable H) (t : ℝ) (x : H) :
    ‖timeEvolution H_op t x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (timeEvolution H_op t x),
      norm_eq_sqrt_re_inner (𝕜 := ℂ) x, timeEvolution_inner_map]

theorem timeEvolution_speed (H_op : Observable H) (x : H) (t : ℝ) :
    ‖(-Complex.I) • (H_op.op (timeEvolution H_op t x))‖ = ‖H_op.op x‖ := by
  have hcomm : H_op.op (timeEvolution H_op t x)
      = timeEvolution H_op t (H_op.op x) := by
    have hC : Commute (timeEvolution H_op t) H_op.op := by
      change Commute (NormedSpace.exp ((-Complex.I * (↑t : ℂ)) • H_op.op)) H_op.op
      exact ((Commute.refl H_op.op).smul_left (-Complex.I * (↑t : ℂ))).exp_left
    simpa [ContinuousLinearMap.mul_apply] using
      (congr_fun (congr_arg DFunLike.coe hC.eq) x).symm
  rw [hcomm, norm_smul, timeEvolution_isometry]
  simp [Complex.norm_I]

theorem timeEvolution_projective_speed (H_op : Observable H) (ψ : QuantumState H) (t : ℝ) :
    ‖H_op.op (timeEvolution H_op t ψ.1)
        - (↑(expectationValue H_op ψ) : ℂ) • timeEvolution H_op t ψ.1‖
      = stdDev H_op ψ := by
  have hcomm : H_op.op (timeEvolution H_op t ψ.1)
      = timeEvolution H_op t (H_op.op ψ.1) := by
    have hC : Commute (timeEvolution H_op t) H_op.op := by
      change Commute (NormedSpace.exp ((-Complex.I * (↑t : ℂ)) • H_op.op)) H_op.op
      exact ((Commute.refl H_op.op).smul_left (-Complex.I * (↑t : ℂ))).exp_left
    simpa [ContinuousLinearMap.mul_apply] using
      (congr_fun (congr_arg DFunLike.coe hC.eq) ψ.1).symm
  have hshift : H_op.op (timeEvolution H_op t ψ.1)
        - (↑(expectationValue H_op ψ) : ℂ) • timeEvolution H_op t ψ.1
      = timeEvolution H_op t
          (H_op.op ψ.1 - (↑(expectationValue H_op ψ) : ℂ) • ψ.1) := by
    rw [map_sub, map_smul, hcomm]
  rw [hshift, timeEvolution_isometry]
  exact (stdDev_eq_norm_shifted H_op ψ).symm

theorem survivalAmplitude_norm_le_one (H_op : Observable H) (ψ : QuantumState H) (t : ℝ) :
    ‖survivalAmplitude H_op ψ t‖ ≤ 1 := by
  unfold survivalAmplitude
  calc ‖inner (𝕜 := ℂ) ψ.1 (timeEvolution H_op t ψ.1)‖
      ≤ ‖ψ.1‖ * ‖timeEvolution H_op t ψ.1‖ := norm_inner_le_norm _ _
    _ = 1 := by rw [timeEvolution_isometry, ψ.2]; ring

noncomputable def survivalProbability (H_op : Observable H) (ψ : QuantumState H) (t : ℝ) : ℝ :=
  ‖survivalAmplitude H_op ψ t‖ ^ 2

theorem survivalProbability_zero (H_op : Observable H) (ψ : QuantumState H) :
    survivalProbability H_op ψ 0 = 1 := by
  unfold survivalProbability
  rw [survivalAmplitude_zero]
  simp

theorem survivalProbability_nonneg (H_op : Observable H) (ψ : QuantumState H) (t : ℝ) :
    0 ≤ survivalProbability H_op ψ t := by
  unfold survivalProbability
  positivity

theorem survivalProbability_le_one (H_op : Observable H) (ψ : QuantumState H) (t : ℝ) :
    survivalProbability H_op ψ t ≤ 1 := by
  unfold survivalProbability
  exact pow_le_one₀ (norm_nonneg _) (survivalAmplitude_norm_le_one H_op ψ t)

theorem cosSq_le_of_arccos_le {r θ : ℝ} (hr1 : -1 ≤ r) (hr2 : r ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ Real.pi / 2) (hang : Real.arccos r ≤ θ) :
    Real.cos θ ^ 2 ≤ r ^ 2 := by
  have hθπ : θ ≤ Real.pi := by have := Real.pi_pos; linarith
  have hmono : Real.cos θ ≤ Real.cos (Real.arccos r) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg r) hθπ hang
  rw [Real.cos_arccos hr1 hr2] at hmono
  have hcos0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ⟩
  nlinarith [hmono, hcos0]

theorem survivalAmplitude_orthogonal_norm (H_op : Observable H) (ψ : QuantumState H) (t : ℝ) :
    ‖timeEvolution H_op t ψ.1 - (survivalAmplitude H_op ψ t) • ψ.1‖ ^ 2
      = 1 - ‖survivalAmplitude H_op ψ t‖ ^ 2 := by
  have hiso : ‖timeEvolution H_op t ψ.1‖ = 1 := by rw [timeEvolution_isometry, ψ.2]
  have hcross_re : RCLike.re (inner (𝕜 := ℂ) (timeEvolution H_op t ψ.1)
        (survivalAmplitude H_op ψ t • ψ.1)) = ‖survivalAmplitude H_op ψ t‖ ^ 2 := by
    rw [inner_smul_right,
        show inner (𝕜 := ℂ) (timeEvolution H_op t ψ.1) ψ.1
          = starRingEnd ℂ (survivalAmplitude H_op ψ t) from by
          rw [survivalAmplitude, ← inner_conj_symm],
        RCLike.mul_conj]
    norm_cast
  rw [@norm_sub_sq ℂ, hcross_re, hiso, norm_smul, ψ.2]
  ring

theorem shifted_velocity_orthogonal (H_op : Observable H) (ψ : QuantumState H) :
    inner (𝕜 := ℂ) (H_op.op ψ.1 - (↑(expectationValue H_op ψ) : ℂ) • ψ.1) ψ.1 = 0 := by
  have hreal : inner (𝕜 := ℂ) ψ.1 (H_op.op ψ.1) = (↑(expectationValue H_op ψ) : ℂ) := by
    apply Complex.ext
    · simp [expectationValue]
    · simp [expectationValue_real H_op ψ]
  have h1 : inner (𝕜 := ℂ) (H_op.op ψ.1) ψ.1 = (↑(expectationValue H_op ψ) : ℂ) := by
    rw [← inner_conj_symm, hreal, Complex.conj_ofReal]
  have h2 : inner (𝕜 := ℂ) ψ.1 ψ.1 = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, ψ.2]; norm_num
  rw [inner_sub_left, inner_smul_left, h1, h2, Complex.conj_ofReal]
  ring

theorem survivalProbability_hasDerivAt (H_op : Observable H) (ψ : QuantumState H) (t : ℝ) :
    HasDerivAt (survivalProbability H_op ψ)
      (2 * inner (𝕜 := ℝ) (survivalAmplitude H_op ψ t)
        (-Complex.I * inner (𝕜 := ℂ) ψ.1 (H_op.op (timeEvolution H_op t ψ.1)))) t := by
  have h := (survivalAmplitude_hasDerivAt H_op ψ t).norm_sq
  convert h using 1 <;> rfl

theorem survivalProbability_deriv_abs_le (H_op : Observable H) (ψ : QuantumState H) (t : ℝ) :
    |2 * inner (𝕜 := ℝ) (survivalAmplitude H_op ψ t)
        (-Complex.I * inner (𝕜 := ℂ) ψ.1 (H_op.op (timeEvolution H_op t ψ.1)))|
      ≤ 2 * stdDev H_op ψ
          * Real.sqrt (survivalProbability H_op ψ t * (1 - survivalProbability H_op ψ t)) := by
  have core : |inner (𝕜 := ℝ) (survivalAmplitude H_op ψ t)
        (-Complex.I * inner (𝕜 := ℂ) ψ.1 (H_op.op (timeEvolution H_op t ψ.1)))|
      ≤ stdDev H_op ψ
          * Real.sqrt (survivalProbability H_op ψ t * (1 - survivalProbability H_op ψ t)) := by
    set Ut := timeEvolution H_op t ψ.1 with hUt
    set A := survivalAmplitude H_op ψ t with hA
    set e := (↑(expectationValue H_op ψ) : ℂ) with he
    set s := H_op.op ψ.1 - e • ψ.1 with hs
    set r := Ut - A • ψ.1 with hr
    set P := survivalProbability H_op ψ t with hP
    have hPA : P = ‖A‖ ^ 2 := by rw [hP, hA]; rfl
    have hPnn : 0 ≤ P := by rw [hP]; exact survivalProbability_nonneg H_op ψ t
    have hsnorm : ‖s‖ = stdDev H_op ψ := (stdDev_eq_norm_shifted H_op ψ).symm
    have hrnorm : ‖r‖ = Real.sqrt (1 - P) := by
      have h := survivalAmplitude_orthogonal_norm H_op ψ t
      rw [hPA, ← h, Real.sqrt_sq (norm_nonneg _)]
    have hAnorm : ‖A‖ = Real.sqrt P := by rw [hPA, Real.sqrt_sq (norm_nonneg _)]
    have hsψ : inner (𝕜 := ℂ) s ψ.1 = 0 := by rw [hs]; exact shifted_velocity_orthogonal H_op ψ
    have hAeq : A = inner (𝕜 := ℂ) ψ.1 Ut := by rw [hA, hUt, survivalAmplitude]
    have hsUt : inner (𝕜 := ℂ) s Ut = inner (𝕜 := ℂ) s r := by
      rw [hr, inner_sub_right, inner_smul_right, hsψ, mul_zero, sub_zero]
    have hHUt : inner (𝕜 := ℂ) ψ.1 (H_op.op Ut) = inner (𝕜 := ℂ) s Ut + e * A := by
      have hadj : ContinuousLinearMap.adjoint H_op.op = H_op.op := by
        rw [← ContinuousLinearMap.star_eq_adjoint]; exact H_op.isSelfAdj
      have hHself : inner (𝕜 := ℂ) (H_op.op ψ.1) Ut = inner (𝕜 := ℂ) ψ.1 (H_op.op Ut) := by
        rw [← ContinuousLinearMap.adjoint_inner_left H_op.op Ut ψ.1, hadj]
      rw [hs, inner_sub_left, inner_smul_left, hHself, hAeq,
          show (starRingEnd ℂ) e = e from by rw [he]; exact Complex.conj_ofReal _]
      ring
    have hbridge : inner (𝕜 := ℝ) A (-Complex.I * inner (𝕜 := ℂ) ψ.1 (H_op.op Ut))
        = ((-Complex.I * inner (𝕜 := ℂ) ψ.1 (H_op.op Ut)) * starRingEnd ℂ A).re := by
      rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply]; rfl
    have hD : (-Complex.I * inner (𝕜 := ℂ) ψ.1 (H_op.op Ut)) * starRingEnd ℂ A
        = -Complex.I * inner (𝕜 := ℂ) s r * starRingEnd ℂ A
          + (-Complex.I * e * (A * starRingEnd ℂ A)) := by
      rw [hHUt, hsUt]; ring
    have h2 : (-Complex.I * e * (A * starRingEnd ℂ A)).re = 0 := by
      rw [Complex.mul_conj, he]; simp
    have hreD : ((-Complex.I * inner (𝕜 := ℂ) ψ.1 (H_op.op Ut)) * starRingEnd ℂ A).re
        = (-Complex.I * inner (𝕜 := ℂ) s r * starRingEnd ℂ A).re := by
      rw [hD, Complex.add_re, h2, add_zero]
    rw [hbridge, hreD]
    calc |(-Complex.I * inner (𝕜 := ℂ) s r * starRingEnd ℂ A).re|
        ≤ ‖-Complex.I * inner (𝕜 := ℂ) s r * starRingEnd ℂ A‖ := Complex.abs_re_le_norm _
      _ = ‖inner (𝕜 := ℂ) s r‖ * ‖A‖ := by
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, RCLike.norm_conj]
      _ ≤ (stdDev H_op ψ * Real.sqrt (1 - P)) * Real.sqrt P := by
          apply mul_le_mul _ (le_of_eq hAnorm) (norm_nonneg _)
            (by rw [← hsnorm, ← hrnorm]; positivity)
          rw [← hsnorm, ← hrnorm]; exact norm_inner_le_norm _ _
      _ = stdDev H_op ψ * Real.sqrt (P * (1 - P)) := by rw [Real.sqrt_mul hPnn]; ring
  rw [abs_mul, abs_two, mul_assoc]
  exact mul_le_mul_of_nonneg_left core (by norm_num)

open Filter Topology Set in
theorem stdDev_nonneg (A : Observable H) (ψ : QuantumState H) : 0 ≤ stdDev A ψ :=
  Real.sqrt_nonneg _

open Filter Topology Set in
theorem survivalProbability_continuous (H_op : Observable H) (ψ : QuantumState H) :
    Continuous (survivalProbability H_op ψ) :=
  continuous_iff_continuousAt.2 fun t => (survivalProbability_hasDerivAt H_op ψ t).continuousAt

open Filter Topology Set in
theorem survivalAngle_hasDerivAt_lobe (H_op : Observable H) (ψ : QuantumState H) (t : ℝ)
    (hpos : 0 < survivalProbability H_op ψ t) (hlt : survivalProbability H_op ψ t < 1) :
    ∃ d : ℝ, HasDerivAt (fun s => Real.arccos (Real.sqrt (survivalProbability H_op ψ s))) d t
      ∧ |d| ≤ stdDev H_op ψ := by
  set P := survivalProbability H_op ψ with hPdef
  set D := 2 * inner (𝕜 := ℝ) (survivalAmplitude H_op ψ t)
        (-Complex.I * inner (𝕜 := ℂ) ψ.1 (H_op.op (timeEvolution H_op t ψ.1))) with hDdef
  have hP : HasDerivAt P D t := survivalProbability_hasDerivAt H_op ψ t
  have hPt_ne : P t ≠ 0 := ne_of_gt hpos
  have hsqrt : HasDerivAt (fun s => Real.sqrt (P s)) (D / (2 * Real.sqrt (P t))) t :=
    hP.sqrt hPt_ne
  have hsPt_pos : 0 < Real.sqrt (P t) := Real.sqrt_pos.mpr hpos
  have hsPt_ne1 : Real.sqrt (P t) ≠ 1 := by
    intro h
    have : P t = 1 := by
      have := Real.sq_sqrt hpos.le
      rw [h] at this; simpa using this.symm
    linarith
  have hsPt_ne_neg1 : Real.sqrt (P t) ≠ -1 := by
    have := hsPt_pos; intro h; rw [h] at this; linarith
  have harccos : HasDerivAt Real.arccos
      (-(1 / Real.sqrt (1 - (Real.sqrt (P t)) ^ 2))) (Real.sqrt (P t)) :=
    Real.hasDerivAt_arccos hsPt_ne_neg1 hsPt_ne1
  have hcomp := harccos.comp t hsqrt
  have hsq : (Real.sqrt (P t)) ^ 2 = P t := Real.sq_sqrt hpos.le
  have h1mP_pos : 0 < 1 - P t := by linarith
  have hs1mP_pos : 0 < Real.sqrt (1 - P t) := Real.sqrt_pos.mpr h1mP_pos
  refine ⟨-(1 / Real.sqrt (1 - (Real.sqrt (P t)) ^ 2)) * (D / (2 * Real.sqrt (P t))), ?_, ?_⟩
  · convert hcomp using 1 <;> rfl
  · rw [hsq]
    have hbound : |D| ≤ 2 * stdDev H_op ψ * Real.sqrt (P t * (1 - P t)) := by
      have := survivalProbability_deriv_abs_le H_op ψ t
      simpa [hDdef, hPdef] using this
    have hsplit : Real.sqrt (P t * (1 - P t)) = Real.sqrt (P t) * Real.sqrt (1 - P t) :=
      Real.sqrt_mul hpos.le _
    have habs : |(-(1 / Real.sqrt (1 - P t)) * (D / (2 * Real.sqrt (P t))))|
        = |D| / (2 * Real.sqrt (P t) * Real.sqrt (1 - P t)) := by
      rw [abs_mul, abs_neg, abs_div, abs_div]
      rw [abs_of_pos hs1mP_pos, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.sqrt (P t))]
      rw [abs_one]
      field_simp
    rw [habs]
    rw [div_le_iff₀ (by positivity)]
    calc |D| ≤ 2 * stdDev H_op ψ * Real.sqrt (P t * (1 - P t)) := hbound
      _ = stdDev H_op ψ * (2 * Real.sqrt (P t) * Real.sqrt (1 - P t)) := by
          rw [hsplit]; ring

open Filter Topology Set in
theorem sqrt_one_sub_survivalProbability_le (H_op : Observable H) (ψ : QuantumState H) {x z : ℝ}
    (hP1 : survivalProbability H_op ψ x = 1) (hxz : x ≤ z) :
    Real.sqrt (1 - survivalProbability H_op ψ z) ≤ stdDev H_op ψ * (z - x) := by
  set P := survivalProbability H_op ψ with hPdef
  set ΔE := stdDev H_op ψ with hΔE
  have hΔE0 : 0 ≤ ΔE := stdDev_nonneg H_op ψ
  set g : ℝ → ℝ := fun s => Real.sqrt (1 - P s) with hg_def
  have hP_cont : Continuous P := survivalProbability_continuous H_op ψ
  have hg_cont : Continuous g := Real.continuous_sqrt.comp (continuous_const.sub hP_cont)
  have hg_brick : ∀ s, P s < 1 → ∃ d, HasDerivAt g d s ∧ |d| ≤ ΔE := by
    intro s hs
    have hPs_nn : 0 ≤ P s := survivalProbability_nonneg H_op ψ s
    have h1mP_pos : 0 < 1 - P s := by linarith
    have hP_d : HasDerivAt P
        (2 * inner (𝕜 := ℝ) (survivalAmplitude H_op ψ s)
          (-Complex.I * inner (𝕜 := ℂ) ψ.1 (H_op.op (timeEvolution H_op s ψ.1)))) s :=
      survivalProbability_hasDerivAt H_op ψ s
    set D := 2 * inner (𝕜 := ℝ) (survivalAmplitude H_op ψ s)
          (-Complex.I * inner (𝕜 := ℂ) ψ.1 (H_op.op (timeEvolution H_op s ψ.1))) with hD
    have hbound : |D| ≤ 2 * ΔE * Real.sqrt (P s * (1 - P s)) :=
      survivalProbability_deriv_abs_le H_op ψ s
    have h1mP_d : HasDerivAt (fun u => 1 - P u) (-D) s := by
      convert (hasDerivAt_const s (1:ℝ)).sub hP_d using 1 <;> first | rfl | simp
    have hg_d : HasDerivAt g (-D / (2 * Real.sqrt (1 - P s))) s :=
      h1mP_d.sqrt (ne_of_gt h1mP_pos)
    refine ⟨-D / (2 * Real.sqrt (1 - P s)), hg_d, ?_⟩
    have hs1mP_pos : 0 < Real.sqrt (1 - P s) := Real.sqrt_pos.mpr h1mP_pos
    have hsplit : Real.sqrt (P s * (1 - P s)) = Real.sqrt (P s) * Real.sqrt (1 - P s) :=
      Real.sqrt_mul hPs_nn _
    have hsqrtPs_le : Real.sqrt (P s) ≤ 1 := by
      rw [show (1:ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt (survivalProbability_le_one H_op ψ s)
    rw [abs_div, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.sqrt (1 - P s))]
    rw [div_le_iff₀ (by positivity)]
    calc |D| ≤ 2 * ΔE * Real.sqrt (P s * (1 - P s)) := hbound
      _ = 2 * ΔE * (Real.sqrt (P s) * Real.sqrt (1 - P s)) := by rw [hsplit]
      _ ≤ 2 * ΔE * (1 * Real.sqrt (1 - P s)) := by gcongr
      _ = ΔE * (2 * Real.sqrt (1 - P s)) := by ring
  rcases eq_or_lt_of_le hxz with rfl | hxz'
  · rw [hP1]; simp
  · set S := Icc x z ∩ {s | P s = 1} with hS_def
    have hSne : S.Nonempty := ⟨x, ⟨left_mem_Icc.mpr hxz, hP1⟩⟩
    have hSclosed : IsClosed S := isClosed_Icc.inter (isClosed_eq hP_cont continuous_const)
    have hSbdd : BddAbove S := bddAbove_Icc.mono inter_subset_left
    set m := sSup S with hm_def
    have hmS : m ∈ S := hSclosed.csSup_mem hSne hSbdd
    have hxm : x ≤ m := hmS.1.1
    have hmz : m ≤ z := hmS.1.2
    have hPm : P m = 1 := hmS.2
    have hgm : g m = 0 := by show Real.sqrt (1 - P m) = 0; rw [hPm, sub_self, Real.sqrt_zero]
    have hPlt_on : ∀ s, m < s → s ≤ z → P s < 1 := by
      intro s hms hsz
      rcases lt_or_eq_of_le (survivalProbability_le_one H_op ψ s) with h | h
      · exact h
      · exact absurd (le_csSup hSbdd ⟨⟨le_trans hxm hms.le, hsz⟩, h⟩) (by linarith)
    rcases eq_or_lt_of_le hmz with hmeqz | hmz'
    · show Real.sqrt (1 - P z) ≤ ΔE * (z - x)
      have hPz1 : P z = 1 := by rw [← hmeqz]; exact hPm
      rw [hPz1, sub_self, Real.sqrt_zero]
      exact mul_nonneg hΔE0 (by linarith)
    · have hbound_eps : ∀ ε, 0 < ε → ε < z - m →
          g z ≤ g (m + ε) + ΔE * (z - (m + ε)) := by
        intro ε hε hεz
        have hmε_z : m + ε ≤ z := by linarith
        have hmε_lt_z : m + ε < z := by linarith
        have huniq : UniqueDiffOn ℝ (Icc (m + ε) z) := uniqueDiffOn_Icc hmε_lt_z
        have hPlt_seg : ∀ s ∈ Icc (m + ε) z, P s < 1 := fun s hs =>
          hPlt_on s (by linarith [hs.1]) hs.2
        have hDiff : DifferentiableOn ℝ g (Icc (m + ε) z) := by
          intro s hs
          obtain ⟨d, hd, _⟩ := hg_brick s (hPlt_seg s hs)
          exact hd.differentiableAt.differentiableWithinAt
        have hbd : ∀ s ∈ Ico (m + ε) z, ‖derivWithin g (Icc (m + ε) z) s‖ ≤ ΔE := by
          intro s hs
          obtain ⟨d, hd, hdle⟩ := hg_brick s (hPlt_seg s (Ico_subset_Icc_self hs))
          rw [(hd.hasDerivWithinAt).derivWithin (huniq s (Ico_subset_Icc_self hs)),
            Real.norm_eq_abs]
          exact hdle
        have hmvt := norm_image_sub_le_of_norm_deriv_le_segment hDiff hbd z
          (right_mem_Icc.mpr hmε_z)
        rw [Real.norm_eq_abs] at hmvt
        have : g z - g (m + ε) ≤ ΔE * (z - (m + ε)) := (le_abs_self _).trans hmvt
        linarith
      have hlim : Tendsto (fun ε => g (m + ε) + ΔE * (z - (m + ε))) (𝓝[>] 0)
          (𝓝 (ΔE * (z - m))) := by
        have h1 : Tendsto (fun ε => g (m + ε)) (𝓝[>] (0:ℝ)) (𝓝 (g m)) := by
          have hc : Continuous (fun ε => g (m + ε)) :=
            hg_cont.comp (continuous_const.add continuous_id)
          have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
          simpa using this
        have h2 : Tendsto (fun ε => ΔE * (z - (m + ε))) (𝓝[>] (0:ℝ))
            (𝓝 (ΔE * (z - m))) := by
          have hc : Continuous (fun ε : ℝ => ΔE * (z - (m + ε))) := by fun_prop
          have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
          simpa using this
        rw [hgm] at h1
        have := h1.add h2
        rwa [zero_add] at this
      have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), g z ≤ g (m + ε) + ΔE * (z - (m + ε)) := by
        have hzm : (0:ℝ) < z - m := by linarith
        have hp : ∀ᶠ ε in 𝓝[>] (0:ℝ), (0:ℝ) < ε := eventually_mem_nhdsWithin
        have hq : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < z - m :=
          (eventually_of_mem (Iio_mem_nhds hzm) fun ε h => h).filter_mono nhdsWithin_le_nhds
        filter_upwards [hp, hq] with ε hε hεz using hbound_eps ε hε hεz
      have hgz_le : g z ≤ ΔE * (z - m) := ge_of_tendsto hlim hev
      show Real.sqrt (1 - P z) ≤ ΔE * (z - x)
      calc Real.sqrt (1 - P z) = g z := rfl
        _ ≤ ΔE * (z - m) := hgz_le
        _ ≤ ΔE * (z - x) := by apply mul_le_mul_of_nonneg_left (by linarith) hΔE0

open Filter Topology Set in
theorem survivalAngle_right_slope_le_at_one (H_op : Observable H) (ψ : QuantumState H) (x : ℝ)
    (hP1 : survivalProbability H_op ψ x = 1) (r : ℝ) (hr : stdDev H_op ψ < r) :
    ∃ᶠ z in 𝓝[>] x,
      slope (fun s => Real.arccos (Real.sqrt (survivalProbability H_op ψ s))) x z < r := by
  set P := survivalProbability H_op ψ with hPdef
  set ΔE := stdDev H_op ψ with hΔE
  have hr0 : 0 < r := lt_of_le_of_lt (stdDev_nonneg H_op ψ) hr
  have hsqrtP_cont : Continuous (fun s => Real.sqrt (P s)) :=
    Real.continuous_sqrt.comp (survivalProbability_continuous H_op ψ)
  have htend : Tendsto (fun s => Real.sqrt (P s)) (𝓝 x) (𝓝 1) := by
    have hval : Real.sqrt (P x) = 1 := by rw [hP1, Real.sqrt_one]
    have hc := hsqrtP_cont.continuousAt (x := x)
    rw [← hval]
    exact hc.tendsto
  have hΔEr : ΔE / r < 1 := by rw [div_lt_one hr0]; exact hr
  have hev1 : ∀ᶠ s in 𝓝 x, ΔE / r < Real.sqrt (P s) := htend.eventually_const_lt hΔEr
  have hev2 : ∀ᶠ s in 𝓝 x, (0 : ℝ) < Real.sqrt (P s) :=
    htend.eventually_const_lt (by positivity)
  apply Filter.Eventually.frequently
  have hev1' := hev1.filter_mono (nhdsWithin_le_nhds (s := Ioi x))
  have hev2' := hev2.filter_mono (nhdsWithin_le_nhds (s := Ioi x))
  have hevz : ∀ᶠ z in 𝓝[>] x, x < z := eventually_mem_nhdsWithin
  filter_upwards [hev1', hev2', hevz] with z hz1 hz2 hzx
  have hzx0 : 0 < z - x := by linarith
  have hsPz_pos : 0 < Real.sqrt (P z) := hz2
  have hfz_lt : Real.arccos (Real.sqrt (P z)) < Real.pi / 2 := by
    rw [Real.arccos_lt_pi_div_two]; exact hsPz_pos
  have hfz_nonneg : 0 ≤ Real.arccos (Real.sqrt (P z)) := Real.arccos_nonneg _
  have htan : Real.arccos (Real.sqrt (P z)) ≤ Real.sqrt (1 - P z) / Real.sqrt (P z) := by
    have h := Real.le_tan hfz_nonneg hfz_lt
    rw [Real.tan_arccos] at h
    rwa [Real.sq_sqrt (survivalProbability_nonneg H_op ψ z)] at h
  have hfx0 : Real.arccos (Real.sqrt (P x)) = 0 := by
    rw [hP1, Real.sqrt_one, Real.arccos_one]
  have hgron : Real.sqrt (1 - P z) ≤ ΔE * (z - x) :=
    sqrt_one_sub_survivalProbability_le H_op ψ hP1 hzx.le
  rw [slope_def_field]
  simp only [hfx0, sub_zero]
  rw [div_lt_iff₀ hzx0]
  have hstep : Real.arccos (Real.sqrt (P z)) * Real.sqrt (P z) ≤ ΔE * (z - x) := by
    calc Real.arccos (Real.sqrt (P z)) * Real.sqrt (P z)
        ≤ (Real.sqrt (1 - P z) / Real.sqrt (P z)) * Real.sqrt (P z) :=
          mul_le_mul_of_nonneg_right htan hsPz_pos.le
      _ = Real.sqrt (1 - P z) := by field_simp
      _ ≤ ΔE * (z - x) := hgron
  have hΔE_lt : ΔE < r * Real.sqrt (P z) := by
    have h := (div_lt_iff₀ hr0).mp hz1
    linarith
  have hchain : Real.arccos (Real.sqrt (P z)) * Real.sqrt (P z)
      < (r * (z - x)) * Real.sqrt (P z) := by
    calc Real.arccos (Real.sqrt (P z)) * Real.sqrt (P z)
        ≤ ΔE * (z - x) := hstep
      _ < (r * Real.sqrt (P z)) * (z - x) := mul_lt_mul_of_pos_right hΔE_lt hzx0
      _ = (r * (z - x)) * Real.sqrt (P z) := by ring
  exact lt_of_mul_lt_mul_right hchain hsPz_pos.le

open Filter Topology Set in
theorem arccos_survivalProbability_le (H_op : Observable H) (ψ : QuantumState H) {t : ℝ}
    (ht : 0 ≤ t) :
    Real.arccos (Real.sqrt (survivalProbability H_op ψ t)) ≤ stdDev H_op ψ * t := by
  set f : ℝ → ℝ := fun s => Real.arccos (Real.sqrt (survivalProbability H_op ψ s)) with hf_def
  set ΔE := stdDev H_op ψ with hΔE
  have key : ∀ ⦃x⦄, x ∈ Icc 0 t → f x ≤ ΔE * x := by
    apply image_le_of_liminf_slope_right_le_deriv_boundary
        (f := f) (B := fun s => ΔE * s) (B' := fun _ => ΔE)
    · exact (Real.continuous_arccos.comp
        (Real.continuous_sqrt.comp (survivalProbability_continuous H_op ψ))).continuousOn
    · simp only [hf_def, survivalProbability_zero, Real.sqrt_one, Real.arccos_one, mul_zero,
        le_refl]
    · exact (continuous_const.mul continuous_id).continuousOn
    · intro x _
      simpa using (((hasDerivAt_id x).const_mul ΔE).hasDerivWithinAt :
        HasDerivWithinAt _ _ (Ici x) x)
    · intro x _ r hr
      rcases eq_or_lt_of_le (survivalProbability_nonneg H_op ψ x) with hP0 | hPpos
      · apply Filter.Eventually.frequently
        apply eventually_nhdsWithin_of_forall
        intro z hz
        have hzx : x < z := hz
        rw [slope_def_field]
        have hfx : f x = Real.pi / 2 := by
          simp only [hf_def, ← hP0, Real.sqrt_zero, Real.arccos_zero]
        have hfz_le : f z ≤ Real.pi / 2 := by
          simp only [hf_def]
          rw [show Real.pi / 2 = Real.arccos 0 from (Real.arccos_zero).symm]
          exact Real.arccos_le_arccos (Real.sqrt_nonneg _)
        have hnum : f z - f x ≤ 0 := by rw [hfx]; linarith
        have hden : 0 < z - x := by linarith
        have hquot : (f z - f x) / (z - x) ≤ 0 := div_nonpos_iff.mpr (Or.inr ⟨hnum, hden.le⟩)
        have hr0 : 0 ≤ ΔE := stdDev_nonneg H_op ψ
        linarith [hr, hquot]
      · rcases eq_or_lt_of_le (survivalProbability_le_one H_op ψ x) with hP1 | hPlt
        · exact survivalAngle_right_slope_le_at_one H_op ψ x hP1 r hr
        · obtain ⟨d, hd, hdle⟩ := survivalAngle_hasDerivAt_lobe H_op ψ x hPpos hPlt
          have hdr : d < r := lt_of_le_of_lt ((le_abs_self d).trans hdle) hr
          exact (hd.hasDerivWithinAt).liminf_right_slope_le hdr
  have := key (Set.right_mem_Icc.mpr ht)
  simpa [hf_def] using this

open Filter Topology Set in
theorem survivalProbability_ge_cosSq (H_op : Observable H) (ψ : QuantumState H) {t : ℝ}
    (ht : 0 ≤ t) (htπ : stdDev H_op ψ * t ≤ Real.pi / 2) :
    Real.cos (stdDev H_op ψ * t) ^ 2 ≤ survivalProbability H_op ψ t := by
  have hgeo := arccos_survivalProbability_le H_op ψ ht
  have hPnn := survivalProbability_nonneg H_op ψ t
  have hr2 : Real.sqrt (survivalProbability H_op ψ t) ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (survivalProbability_le_one H_op ψ t)
  have h0θ : 0 ≤ stdDev H_op ψ * t := mul_nonneg (stdDev_nonneg H_op ψ) ht
  have hcs := cosSq_le_of_arccos_le (r := Real.sqrt (survivalProbability H_op ψ t))
    (θ := stdDev H_op ψ * t)
    (by have := Real.sqrt_nonneg (survivalProbability H_op ψ t); linarith) hr2 h0θ htπ hgeo
  rwa [Real.sq_sqrt hPnn] at hcs

open Filter Topology Set in
theorem orthogonalization_time_bound (H_op : Observable H) (ψ : QuantumState H) {τ : ℝ}
    (hτ : 0 ≤ τ) (horth : survivalProbability H_op ψ τ = 0) :
    Real.pi / 2 ≤ stdDev H_op ψ * τ := by
  have hgeo := arccos_survivalProbability_le H_op ψ hτ
  rwa [horth, Real.sqrt_zero, Real.arccos_zero] at hgeo

end PhysProof

namespace PhysProof
assert_no_sorry timeEvolution_unitary
assert_no_sorry uncertainty_principle
assert_no_sorry ehrenfest
assert_no_sorry timeEvolution_hasDerivAt
assert_no_sorry identityObservable_expectation
assert_no_sorry timeEvolution_hasDerivAt_apply
assert_no_sorry ehrenfest_general
assert_no_sorry ehrenfest_general_expectation
assert_no_sorry survivalAmplitude_zero
assert_no_sorry survivalAmplitude_hasDerivAt
assert_no_sorry survivalAmplitude_hasDerivAt_zero
assert_no_sorry timeEvolution_inner_map
assert_no_sorry timeEvolution_isometry
assert_no_sorry timeEvolution_speed
assert_no_sorry timeEvolution_projective_speed
assert_no_sorry survivalAmplitude_norm_le_one
assert_no_sorry survivalProbability_zero
assert_no_sorry survivalProbability_nonneg
assert_no_sorry survivalProbability_le_one
assert_no_sorry cosSq_le_of_arccos_le
assert_no_sorry survivalAmplitude_orthogonal_norm
assert_no_sorry shifted_velocity_orthogonal
assert_no_sorry survivalProbability_hasDerivAt
assert_no_sorry survivalProbability_deriv_abs_le
assert_no_sorry stdDev_nonneg
assert_no_sorry survivalProbability_continuous
assert_no_sorry survivalAngle_hasDerivAt_lobe
assert_no_sorry sqrt_one_sub_survivalProbability_le
assert_no_sorry survivalAngle_right_slope_le_at_one
assert_no_sorry arccos_survivalProbability_le
assert_no_sorry survivalProbability_ge_cosSq
assert_no_sorry orthogonalization_time_bound
end PhysProof
