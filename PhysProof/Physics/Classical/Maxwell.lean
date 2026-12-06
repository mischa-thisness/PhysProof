import Mathlib.Analysis.Complex.Circle
import PhysProof.Physics.Classical.YangMillsClassical
import PhysProof.Foundations.Convention
import Mathlib.Util.AssertNoSorry

/-! Maxwell / U(1) Gauge — Maxwell's equations as U(1) Yang-Mills theory -- the simplest gauge theory. -/

namespace PhysProof

abbrev U1 := Circle

abbrev u1LieAlgebra := ℝ

def ElectromagneticPotential :=
  GaugeField u1LieAlgebra

noncomputable def electromagneticTensor (A : ElectromagneticPotential) :
    (Fin 4 → ℝ) → (Fin 4 → Fin 4 → ℝ) :=
  fun x μ ν =>
    fderiv ℝ (fun y => A.toFun y ν) x (Pi.single μ 1) -
    fderiv ℝ (fun y => A.toFun y μ) x (Pi.single ν 1)

def u1Bracket : ℝ → ℝ → ℝ := fun a b => ⁅a, b⁆

theorem u1Bracket_eq_zero (a b : ℝ) : u1Bracket a b = 0 := by
  simp [u1Bracket, Bracket.bracket]
  ring

theorem electromagneticTensor_eq_fieldStrength (A : ElectromagneticPotential) :
    electromagneticTensor A = fieldStrength u1Bracket A := by
  ext x mu nu
  simp only [electromagneticTensor, fieldStrength]
  rw [u1Bracket_eq_zero, add_zero]

noncomputable def maxwellAction (A : ElectromagneticPotential) : ℝ :=
  -(1 / 4) * ∫ x : Fin 4 → ℝ,
    ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      minkowskiMetric μ α * minkowskiMetric ν β *
      electromagneticTensor A x α β * electromagneticTensor A x μ ν

theorem maxwellAction_eq_yangMills (A : ElectromagneticPotential) :
    let u1Killing : u1LieAlgebra →ₗ[ℝ] u1LieAlgebra →ₗ[ℝ] ℝ :=
      (1 / 2 : ℝ) • LinearMap.lsmul ℝ ℝ
    maxwellAction A =
      yangMillsAction u1Bracket u1Killing 1 one_pos A := by
  intro u1Killing
  have hFS : ∀ x μ ν, fieldStrength u1Bracket A x μ ν =
      electromagneticTensor A x μ ν :=
    fun x μ ν => by rw [← electromagneticTensor_eq_fieldStrength]
  have hkill : ∀ (a b : ℝ), u1Killing a b = 1 / 2 * (a * b) := by
    intro a b
    change ((1 / 2 : ℝ) • LinearMap.lsmul ℝ ℝ) a b = _
    simp [LinearMap.smul_apply, LinearMap.lsmul_apply, smul_eq_mul]
  unfold maxwellAction yangMillsAction
  simp_rw [hFS, hkill]
  conv_rhs =>
    arg 2; arg 2; ext x
    rw [show (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          minkowskiMetric μ α * minkowskiMetric ν β *
            (1 / 2 * (electromagneticTensor A x α β *
              electromagneticTensor A x μ ν))) =
        1 / 2 * (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          minkowskiMetric μ α * minkowskiMetric ν β *
            (electromagneticTensor A x α β *
              electromagneticTensor A x μ ν)) from by
      rw [Finset.mul_sum]; congr 1; ext μ
      rw [Finset.mul_sum]; congr 1; ext ν
      rw [Finset.mul_sum]; congr 1; ext α
      rw [Finset.mul_sum]; congr 1; ext β
      ring]
  rw [MeasureTheory.integral_const_mul]
  ring_nf

def FourCurrent :=
  (Fin 4 → ℝ) → (Fin 4 → ℝ)

def isMaxwellSolution (A : ElectromagneticPotential)
    (J : FourCurrent) : Prop :=
  ∀ x : Fin 4 → ℝ, ∀ ν : Fin 4,
    ∑ μ : Fin 4, ∑ α : Fin 4, minkowskiMetric μ α *
      fderiv ℝ (fun y => electromagneticTensor A y ν α) x (Pi.single μ 1) =
    ∑ β : Fin 4, minkowskiMetric ν β * J x β

theorem maxwellBianchi (A : ElectromagneticPotential)
    (_hA : ContDiff ℝ 2 (fun x => (A.toFun x : Fin 4 → ℝ)))
    (x : Fin 4 → ℝ) (μ ν ρ : Fin 4) :
    fderiv ℝ (fun y => electromagneticTensor A y ν ρ) x (Pi.single μ 1) +
    fderiv ℝ (fun y => electromagneticTensor A y ρ μ) x (Pi.single ν 1) +
    fderiv ℝ (fun y => electromagneticTensor A y μ ν) x (Pi.single ρ 1) = 0 := by
  have hAcomp : ∀ α : Fin 4, ContDiff ℝ ⊤ (fun y => A.toFun y α) :=
    fun α => (contDiff_pi.mp A.smooth) α
  have hfderiv_diff : ∀ α : Fin 4, Differentiable ℝ (fderiv ℝ (fun y => A.toFun y α)) :=
    fun α => ((hAcomp α).fderiv_right le_top).differentiable one_ne_zero
  have hcomp_diffAt : ∀ (α : Fin 4) (v : Fin 4 → ℝ),
      DifferentiableAt ℝ (fun y => fderiv ℝ (fun z => A.toFun z α) y v) x :=
    fun α v => ((hfderiv_diff α).clm_apply (differentiable_const v)).differentiableAt
  have clm_key : ∀ (α : Fin 4) (v w : Fin 4 → ℝ),
      fderiv ℝ (fun z => fderiv ℝ (fun u => A.toFun u α) z v) x w =
      fderiv ℝ (fderiv ℝ (fun u => A.toFun u α)) x w v := by
    intro α v w
    have hc := (hfderiv_diff α).differentiableAt (x := x)
    have hu := differentiableAt_const v (x := x) (𝕜 := ℝ)
    have h := congrFun (congrArg DFunLike.coe (fderiv_clm_apply hc hu)) w
    rw [h]
    have hconst : HasFDerivAt (fun _ : Fin 4 → ℝ => v)
        (0 : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) x := hasFDerivAt_const v x
    rw [hconst.fderiv]
    simp [ContinuousLinearMap.flip_apply]
  have schwarz : ∀ (α : Fin 4) (v w : Fin 4 → ℝ),
      fderiv ℝ (fun z => fderiv ℝ (fun u => A.toFun u α) z v) x w =
      fderiv ℝ (fun z => fderiv ℝ (fun u => A.toFun u α) z w) x v := by
    intro α v w
    rw [clm_key, clm_key]
    exact ((hAcomp α).contDiffAt.isSymmSndFDerivAt (by decide)).eq w v
  have expand : ∀ (a b : Fin 4) (dir : Fin 4 → ℝ),
      fderiv ℝ (fun y => electromagneticTensor A y a b) x dir =
      fderiv ℝ (fun z => fderiv ℝ (fun u => A.toFun u b) z (Pi.single a 1)) x dir -
      fderiv ℝ (fun z => fderiv ℝ (fun u => A.toFun u a) z (Pi.single b 1)) x dir := by
    intro a b dir
    show (fderiv ℝ (fun y => fderiv ℝ (fun u => A.toFun u b) y (Pi.single a 1) -
                             fderiv ℝ (fun u => A.toFun u a) y (Pi.single b 1)) x) dir = _
    rw [fderiv_fun_sub (hcomp_diffAt b _) (hcomp_diffAt a _)]
    rfl
  rw [expand ν ρ, expand ρ μ, expand μ ν]
  linarith [schwarz ρ (Pi.single ν 1) (Pi.single μ 1),
            schwarz ν (Pi.single ρ 1) (Pi.single μ 1),
            schwarz μ (Pi.single ν 1) (Pi.single ρ 1)]

noncomputable def electricField (A : ElectromagneticPotential)
    (x : Fin 4 → ℝ) : Fin 3 → ℝ :=
  fun i => electromagneticTensor A x (Fin.succ i) 0

noncomputable def magneticField (A : ElectromagneticPotential)
    (x : Fin 4 → ℝ) : Fin 3 → ℝ :=
  fun i => match i.val with
    | 0 => electromagneticTensor A x 2 3
    | 1 => electromagneticTensor A x 3 1
    | _ => electromagneticTensor A x 1 2

def gaussLaw (A : ElectromagneticPotential) (J : FourCurrent)
    (x : Fin 4 → ℝ) : Prop :=
  ∑ i : Fin 3, fderiv ℝ (fun y => electricField A y i) x
    (Pi.single (Fin.succ i) 1) = J x 0

def ampereLaw (A : ElectromagneticPotential) (J : FourCurrent)
    (x : Fin 4 → ℝ) (k : Fin 3) : Prop :=
  (∑ i : Fin 3, fderiv ℝ
      (fun y => electromagneticTensor A y (Fin.succ k) (Fin.succ i)) x
      (Pi.single (Fin.succ i) 1)) -
    fderiv ℝ (fun y => electromagneticTensor A y (Fin.succ k) 0) x
      (Pi.single 0 1) =
  J x (Fin.succ k)

theorem maxwell_3plus1 (A : ElectromagneticPotential) (J : FourCurrent) :
    isMaxwellSolution A J ↔
      (∀ x, gaussLaw A J x) ∧ (∀ x, ∀ k : Fin 3, ampereLaw A J x k) := by
  have hF00 : (fun y => electromagneticTensor A y 0 0) = 0 := by
    ext y; simp [electromagneticTensor, sub_self]
  have hderiv_F00 : ∀ x v,
      fderiv ℝ (fun y => electromagneticTensor A y 0 0) x v = 0 := by
    intro x v; rw [hF00]; simp
  have hanti0 : ∀ (b : Fin 4) (x v : Fin 4 → ℝ),
      fderiv ℝ (fun y => electromagneticTensor A y 0 b) x v =
      -fderiv ℝ (fun y => electromagneticTensor A y b 0) x v := by
    intro b x v
    have hfun : (fun y => electromagneticTensor A y 0 b) =
        (fun y => -electromagneticTensor A y b 0) := by
      funext y
      simp only [electromagneticTensor]
      ring
    rw [hfun]
    simp
  have hcontract : ∀ (g : Fin 4 → ℝ) (μ : Fin 4),
      ∑ α : Fin 4, minkowskiMetric μ α * g α = minkowskiMetric μ μ * g μ := by
    intro g μ
    refine Finset.sum_eq_single μ (fun β _ hβ => ?_)
      (fun h => absurd (Finset.mem_univ μ) h)
    have hzero : minkowskiMetric μ β = 0 := by
      simp only [minkowskiMetric]
      exact Matrix.diagonal_apply_ne _ (Ne.symm hβ)
    rw [hzero, zero_mul]
  have h00 : minkowskiMetric 0 0 = -1 := minkowskiMetric_signature.1
  have hii : ∀ i : Fin 3, minkowskiMetric i.succ i.succ = 1 :=
    minkowskiMetric_signature.2
  constructor
  ·
    intro hMax
    refine ⟨fun x => ?_, fun x k => ?_⟩
    ·
      have h0 := hMax x 0
      simp only [hcontract] at h0
      rw [Fin.sum_univ_succ] at h0
      rw [hderiv_F00] at h0
      simp only [h00, hii, one_mul, mul_zero, zero_add, neg_one_mul] at h0
      simp only [hanti0] at h0
      rw [Finset.sum_neg_distrib] at h0
      unfold gaussLaw electricField
      linarith
    ·
      have hk := hMax x (Fin.succ k)
      simp only [hcontract] at hk
      rw [Fin.sum_univ_succ] at hk
      simp only [h00, hii, one_mul, neg_one_mul] at hk
      unfold ampereLaw
      linarith
  ·
    intro ⟨hGauss, hAmpere⟩ x ν
    simp only [hcontract]
    rw [Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun k => ?_) ν
    ·
      have hG := hGauss x
      unfold gaussLaw electricField at hG
      rw [hderiv_F00]
      simp only [h00, hii, one_mul, mul_zero, zero_add, neg_one_mul]
      simp only [hanti0]
      rw [Finset.sum_neg_distrib]
      linarith
    ·
      have hA' := hAmpere x k
      unfold ampereLaw at hA'
      simp only [h00, hii, one_mul, neg_one_mul]
      linarith

theorem maxwell_gauge_invariance (A : ElectromagneticPotential)
    (χ : (Fin 4 → ℝ) → ℝ) (hχ : ContDiff ℝ ⊤ χ) :
    electromagneticTensor
      (⟨fun x μ => A.toFun x μ + fderiv ℝ χ x (Pi.single μ 1), by
        apply contDiff_pi.mpr; intro μ
        apply ContDiff.add ((contDiff_pi.mp A.smooth) μ)
        exact (hχ.fderiv_right le_top).clm_apply contDiff_const⟩) =
    electromagneticTensor A := by
  ext x μ ν
  simp only [electromagneticTensor]
  have hAcomp : ∀ α : Fin 4, ContDiff ℝ ⊤ (fun y => A.toFun y α) :=
    fun α => (contDiff_pi.mp A.smooth) α
  have hχ_fderiv : ContDiff ℝ ⊤ (fderiv ℝ χ) := hχ.fderiv_right le_top
  have hg_diff : ∀ α : Fin 4, Differentiable ℝ
      (fun y => fderiv ℝ χ y (Pi.single α 1)) :=
    fun α => (hχ_fderiv.differentiable (by decide)).clm_apply (differentiable_const _)
  have key_ν : fderiv ℝ (fun y => A.toFun y ν + fderiv ℝ χ y (Pi.single ν 1)) x =
      fderiv ℝ (fun y => A.toFun y ν) x +
      fderiv ℝ (fun y => fderiv ℝ χ y (Pi.single ν 1)) x :=
    fderiv_add ((hAcomp ν).differentiable (by decide) |>.differentiableAt)
      (hg_diff ν).differentiableAt
  have key_μ : fderiv ℝ (fun y => A.toFun y μ + fderiv ℝ χ y (Pi.single μ 1)) x =
      fderiv ℝ (fun y => A.toFun y μ) x +
      fderiv ℝ (fun y => fderiv ℝ χ y (Pi.single μ 1)) x :=
    fderiv_add ((hAcomp μ).differentiable (by decide) |>.differentiableAt)
      (hg_diff μ).differentiableAt
  rw [key_ν, key_μ]
  simp only [ContinuousLinearMap.add_apply]
  have clm_key : ∀ (v w : Fin 4 → ℝ),
      fderiv ℝ (fun z => fderiv ℝ χ z v) x w =
      fderiv ℝ (fderiv ℝ χ) x w v := by
    intro v w
    have hc := (hχ_fderiv.differentiable (by decide)).differentiableAt (x := x)
    have hu := differentiableAt_const v (x := x) (𝕜 := ℝ)
    have h := congrFun (congrArg DFunLike.coe (fderiv_clm_apply hc hu)) w
    rw [h, (hasFDerivAt_const v x).fderiv]
    simp [ContinuousLinearMap.flip_apply]
  have schwarz : ∀ (v w : Fin 4 → ℝ),
      fderiv ℝ (fun z => fderiv ℝ χ z v) x w =
      fderiv ℝ (fun z => fderiv ℝ χ z w) x v := by
    intro v w
    rw [clm_key, clm_key]
    exact (hχ.contDiffAt.isSymmSndFDerivAt (by decide)).eq w v
  linarith [schwarz (Pi.single ν 1) (Pi.single μ 1)]

end PhysProof

namespace PhysProof
assert_no_sorry maxwellAction
assert_no_sorry maxwellAction_eq_yangMills
assert_no_sorry maxwellBianchi
assert_no_sorry maxwell_3plus1
assert_no_sorry maxwell_gauge_invariance
end PhysProof
