import PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
import PhysProof.Physics.QFT.FreeField.RelativeEntropyContinuity
import PhysProof.Physics.QFT.FreeField.ClassicalWaveModularEnergy
import PhysProof.Physics.QFT.FreeField.PauliJordanFinitePropagation
import PhysProof.Physics.Gravity.CurvedFieldConservation
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Cut-Wedge Coherent Araki Relative Entropy — Exact half-space boost energy for every Schwartz wave and shifted wedge; restricted to flat 4D free massive scalar coherent states. -/

namespace PhysProof.Physics.QFT.FreeField.CutWedgeRelativeEntropy

open Filter MeasureTheory Set Topology
open PhysProof.BoseFockSpace PhysProof.FockAntiunitary PhysProof.FreeScalarLocalAlgebras
open PhysProof.FreeScalarVacuumAlgebraNet
open PhysProof.ModularTheory.BoundedRecovery
open PhysProof.Analysis.ModularTheory.ArakiRelativeEntropy
open PhysProof.Analysis.ModularTheory.BorelSpectralBridge
open PhysProof.Physics.QFT.FreeField.CoherentStatesWeyl
open PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar
open PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
open PhysProof.Physics.QFT.Axioms.ModularRelativeEntropy
open PhysProof.CurvedFieldConservation PhysProof.CurvedNullToTensor
open scoped BigOperators ComplexConjugate NNReal

noncomputable section

open PauliJordan (Position Momentum)

section ClassicalWaveAndEnergy

def spacetimePoint (t : ℝ) (x : Momentum) : MinkowskiSpace :=
  Fin.cons t (WithLp.ofLp x)

def canonicalWaveScale : ℝ :=
  1 / Real.sqrt (2 * Real.pi)

def classicalWaveFourier (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (z : MinkowskiSpace) : ℂ :=
  ∫ p : Momentum,
    Complex.exp
      ((2 * Real.pi * inner ℝ (WithLp.toLp 2 z) (massShellEmbed m hm p) : ℝ) * Complex.I) *
      starRingEnd ℂ (massShellRestrictionFn m hm f p)
    ∂(massShellMeasure m hm)

def classicalWave (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (z : MinkowskiSpace) : ℝ :=
  canonicalWaveScale * (2 * (classicalWaveFourier m hm f z).im)

def classicalMassPotential (m : ℝ) (u : ℝ) : ℝ :=
  (2 * Real.pi * m) ^ 2 * u ^ 2 / 2

def classicalWaveStressEnergy (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (z : MinkowskiSpace) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  scalarStressEnergy
    (fun _ : MinkowskiSpace => minkowskiMat (d := 4))
    (classicalWave m hm f)
    (classicalMassPotential m)
    z

def rightHalfSpace (v : MinkowskiSpace) : Set Momentum :=
  {x : Momentum | v 1 < x 0}

def leftHalfSpace (v : MinkowskiSpace) : Set Momentum :=
  {x : Momentum | x 0 < v 1}

def cutWedgeModularEnergy (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) (f : SchwartzSpace4) : ℝ :=
  2 * Real.pi *
    ∫ x : Momentum in rightHalfSpace v,
      (x 0 - v 1) * classicalWaveStressEnergy m hm f (spacetimePoint (v 0) x) 0 0

def cutLeftWedgeModularEnergy (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) (f : SchwartzSpace4) :
    ℝ :=
  2 * Real.pi *
    ∫ x : Momentum in leftHalfSpace v,
      (v 1 - x 0) * classicalWaveStressEnergy m hm f (spacetimePoint (v 0) x) 0 0

end ClassicalWaveAndEnergy

section CutWedgeRelativeData

private theorem dense_span_expVec {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [CompleteSpace h] :
    Dense ((Submodule.span ℂ (Set.range (expVec (h := h))) : Submodule ℂ (BoseFockSpace h)) :
      Set (BoseFockSpace h)) := by
  let C : Submodule ℂ (BoseFockSpace h) :=
    (Submodule.span ℂ (Set.range (expVec (h := h)))).topologicalClosure
  let InvAlg : StarSubalgebra ℂ (BoseFockSpace h →L[ℂ] BoseFockSpace h) :=
    { carrier := {A | (∀ x ∈ C, A x ∈ C) ∧ (∀ x ∈ C, (star A) x ∈ C)}
      mul_mem' := fun {a b} ha hb =>
        ⟨fun x hx => ha.1 _ (hb.1 x hx), fun x hx => by
          rw [star_mul]; exact hb.2 _ (ha.2 x hx)⟩
      one_mem' := ⟨fun _ hx => hx, fun _ hx => by rw [star_one]; exact hx⟩
      add_mem' := fun {a b} ha hb =>
        ⟨fun x hx => C.add_mem (ha.1 x hx) (hb.1 x hx),
         fun x hx => by rw [star_add]; exact C.add_mem (ha.2 x hx) (hb.2 x hx)⟩
      zero_mem' := ⟨fun _ _ => C.zero_mem, fun _ _ => by rw [star_zero]; exact C.zero_mem⟩
      algebraMap_mem' := fun c =>
        ⟨fun x hx => C.smul_mem c hx, fun x hx => by
          rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one]
          exact C.smul_mem (star c) hx⟩
      star_mem' := fun {a} ha => ⟨ha.2, by simpa only [star_star] using ha.1⟩ }
  have hInv_cl : IsClosed (InvAlg : Set (BoseFockSpace h →L[ℂ] BoseFockSpace h)) := by
    have h1 : IsClosed {A : BoseFockSpace h →L[ℂ] BoseFockSpace h | ∀ x ∈ C, A x ∈ C} := by
      have heq : {A : BoseFockSpace h →L[ℂ] BoseFockSpace h | ∀ x ∈ C, A x ∈ C} =
          ⋂ x : C, {A : BoseFockSpace h →L[ℂ] BoseFockSpace h | A x.val ∈ (C : Set _)} := by
        ext A; simp
      rw [heq]
      refine isClosed_iInter fun x => isClosed_closure.preimage
        (ContinuousLinearMap.apply ℂ (BoseFockSpace h) x.val).continuous
    have h2 : IsClosed {A : BoseFockSpace h →L[ℂ] BoseFockSpace h | ∀ x ∈ C, (star A) x ∈ C} :=
      h1.preimage continuous_star
    exact h1.inter h2
  have hgen_inv (f : h) (t : ℝ) (x : BoseFockSpace h) (hx : x ∈ C) :
      ((segalUnitaryGroup f).U t).toClm x ∈ C := by
    have hcl : IsClosed {z : BoseFockSpace h | ((segalUnitaryGroup f).U t).toClm z ∈ (C : Set _)} :=
      isClosed_closure.preimage ((segalUnitaryGroup f).U t).toClm.continuous
    refine closure_minimal ?_ hcl hx
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      change ((segalUnitaryGroup f).U t).toClm (expVec w) ∈ C
      rw [segalUnitaryGroup_expVec]
      exact C.smul_mem _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, rfl⟩))
    | zero =>
      change ((segalUnitaryGroup f).U t).toClm 0 ∈ C
      rw [map_zero]; exact C.zero_mem
    | add a b _ _ iha ihb =>
      change ((segalUnitaryGroup f).U t).toClm (a + b) ∈ C
      rw [map_add]; exact C.add_mem iha ihb
    | smul c a _ ih =>
      change ((segalUnitaryGroup f).U t).toClm (c • a) ∈ C
      rw [map_smul]; exact C.smul_mem c ih
  have hsub : segalLocalAlgebra (Set.univ : Set h) ≤ InvAlg := by
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_) hInv_cl
    rintro _ ⟨f, _, t, rfl⟩
    refine ⟨hgen_inv f t, fun x hx => ?_⟩
    rw [segalUnitaryGroup_star]
    exact hgen_inv f (-t) x hx
  have hd := segalLocalAlgebra_denseRange_vacuum (Set.univ : Set h) (by simp)
  have horb : VacuumAlgebraCyclicity.closedOrbit (segalLocalAlgebra (Set.univ : Set h)) (vacuum h) ≤
      C := by
    refine Submodule.topologicalClosure_minimal _ ?_ isClosed_closure
    rintro _ ⟨A, rfl⟩
    exact (hsub A.property).1 (vacuum h)
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, expVec_zero⟩))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  intro x _
  exact horb (hd x)

private theorem clm_ext_expVec {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [CompleteSpace h] {A B : BoseFockSpace h →L[ℂ] BoseFockSpace h}
    (hab : ∀ w : h, A (expVec w) = B (expVec w)) : A = B := by
  apply ContinuousLinearMap.ext
  intro x
  refine dense_span_expVec.induction ?_ (isClosed_eq A.continuous B.continuous) x
  intro z hz
  induction hz using Submodule.span_induction with
  | mem y hy => obtain ⟨w, rfl⟩ := hy; exact hab w
  | zero => simp
  | add a b _ _ iha ihb => rw [map_add, map_add, iha, ihb]
  | smul c a _ ih => rw [map_smul, map_smul, ih]

private theorem segalUnitaryGroup_neg_vec {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h] (u : h) (t : ℝ) :
    ((segalUnitaryGroup (-u)).U t).toClm = ((segalUnitaryGroup u).U (-t)).toClm := by
  apply clm_ext_expVec
  intro w
  rw [segalUnitaryGroup_expVec, segalUnitaryGroup_expVec]
  simp only [norm_neg, inner_neg_left, smul_neg, neg_smul, Complex.ofReal_neg, mul_neg, neg_mul,
    neg_sq]

private theorem segalUnitaryGroup_mul_weyl_phase {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h] (u v : h) (s t : ℝ) :
    ((segalUnitaryGroup u).U s).toClm * ((segalUnitaryGroup v).U t).toClm =
      Complex.exp (Complex.I * ((-2 * s * t * (inner ℂ u v).im : ℝ) : ℂ)) •
        (((segalUnitaryGroup v).U t).toClm * ((segalUnitaryGroup u).U s).toClm) := by
  apply clm_ext_expVec
  intro w
  change ((segalUnitaryGroup u).U s).toClm (((segalUnitaryGroup v).U t).toClm (expVec w)) =
    Complex.exp (Complex.I * ((-2 * s * t * (inner ℂ u v).im : ℝ) : ℂ)) •
      ((segalUnitaryGroup v).U t).toClm (((segalUnitaryGroup u).U s).toClm (expVec w))
  rw [segalUnitaryGroup_expVec v w t, map_smul, segalUnitaryGroup_expVec u _ s,
    segalUnitaryGroup_expVec u w s, map_smul, segalUnitaryGroup_expVec v _ t,
    smul_smul, smul_smul, smul_smul]
  have hvec : w + (Complex.I * (t : ℂ)) • v + (Complex.I * (s : ℂ)) • u =
      w + (Complex.I * (s : ℂ)) • u + (Complex.I * (t : ℂ)) • v := by abel
  rw [hvec]
  congr 1
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [inner_add_right, inner_smul_right, inner_add_right, inner_smul_right]
  have hsub : inner ℂ u v - inner ℂ v u = 2 * Complex.I * ((inner ℂ u v).im : ℂ) := by
    rw [← inner_conj_symm v u]
    have hc := Complex.sub_conj (inner ℂ u v)
    push_cast at hc
    linear_combination hc
  push_cast
  linear_combination (s : ℂ) * (t : ℂ) * (inner ℂ u v - inner ℂ v u) * Complex.I_sq -
    (s : ℂ) * (t : ℂ) * hsub

private theorem segalUnitaryGroup_conj_weyl {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h] (u v : h) (s t : ℝ) :
    ((segalUnitaryGroup u).U s).toClm * ((segalUnitaryGroup v).U t).toClm *
        star ((segalUnitaryGroup u).U s).toClm =
      Complex.exp (Complex.I * ((-2 * s * t * (inner ℂ u v).im : ℝ) : ℂ)) •
        ((segalUnitaryGroup v).U t).toClm := by
  rw [segalUnitaryGroup_mul_weyl_phase u v s t, smul_mul_assoc]
  have hunit : ((segalUnitaryGroup u).U s).toClm * star ((segalUnitaryGroup u).U s).toClm = 1 := by
    rw [segalUnitaryGroup_star]
    ext Ψ
    change ((segalUnitaryGroup u).U s).toClm (((segalUnitaryGroup u).U (-s)).toClm Ψ) = Ψ
    rw [← segalUnitaryGroup_add, add_neg_cancel, segalUnitaryGroup_zero]
  congr 1
  rw [mul_assoc, hunit, mul_one]

private def wedgeWeylEquiv (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    ScalarFockSpace m hm ≃ₗᵢ[ℂ] ScalarFockSpace m hm where
  toFun := wedgeWeylUnitary m hm f
  map_add' := (wedgeWeylUnitary m hm f).map_add
  map_smul' := (wedgeWeylUnitary m hm f).map_smul
  invFun := (star (wedgeWeylUnitary m hm f) : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
  left_inv x := by
    change (star (wedgeWeylUnitary m hm f) * wedgeWeylUnitary m hm f) x = x
    rw [wedgeWeylUnitary_star_mul]
    rfl
  right_inv x := by
    change (wedgeWeylUnitary m hm f * star (wedgeWeylUnitary m hm f)) x = x
    rw [wedgeWeylUnitary_mul_star]
    rfl
  norm_map' x := by
    change ‖((segalUnitaryGroup (massShellRestriction m hm f)).U 1).toClm x‖ = ‖x‖
    exact segalUnitaryGroup_norm _ 1 x

private theorem wedgeWeylEquiv_conj_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) :
    (wedgeWeylEquiv m hm f).conjStarAlgEquiv A =
      wedgeWeylUnitary m hm f * A * star (wedgeWeylUnitary m hm f) := by
  ext x
  change wedgeWeylEquiv m hm f (A ((wedgeWeylEquiv m hm f).symm x)) =
    wedgeWeylUnitary m hm f (A ((star (wedgeWeylUnitary m hm f)) x))
  rfl

private theorem star_wedgeWeylUnitary (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    star (wedgeWeylUnitary m hm f) = wedgeWeylUnitary m hm (-f) := by
  change star ((segalUnitaryGroup (massShellRestriction m hm f)).U 1).toClm =
    ((segalUnitaryGroup (massShellRestriction m hm (-f))).U 1).toClm
  rw [segalUnitaryGroup_star, massShellRestriction_neg, segalUnitaryGroup_neg_vec]

def shiftedLeftRindlerWedge (v : MinkowskiSpace) : Set MinkowskiSpace :=
  {x | |x 0 - v 0| < -(x 1 - v 1)}

def shiftedLeftWedgeVN (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) :
    VonNeumannAlgebra (ScalarFockSpace m hm) :=
  bicommutantVN (regionAlgebra m hm (shiftedLeftRindlerWedge v))

def poincareWedgeVN (m : ℝ) (hm : 0 < m) (g : PoincareCover) :
    VonNeumannAlgebra (ScalarFockSpace m hm) :=
  bicommutantVN (regionAlgebra m hm (poincareActOnRegion g rightRindlerWedge))

private theorem poincareWedgeVN_eq_conj (m : ℝ) (hm : 0 < m) (g : PoincareCover) :
    poincareWedgeVN m hm g =
      conjVonNeumannAlgebra (poincareFockEquiv m hm g) (wedgeVN m hm) := by
  let V := poincareFockEquiv m hm g
  have hreg : (regionAlgebra m hm (poincareActOnRegion g rightRindlerWedge) :
      Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) =
      V.conjStarAlgEquiv '' (regionAlgebra m hm rightRindlerWedge :
        Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) := by
    have hcov := FreeScalarLocalAlgebras.covariance m hm g (WithLp.ofLp ⁻¹' rightRindlerWedge)
    rw [poincareRegion_preimage] at hcov
    exact (congrArg (fun S : StarSubalgebra ℂ (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) =>
      (S : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm))) hcov).symm
  have hcent (S : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) :
      V.conjStarAlgEquiv '' Set.centralizer S = Set.centralizer (V.conjStarAlgEquiv '' S) := by
    ext T
    constructor
    · rintro ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [← map_mul, ← map_mul, ha b hb]
    · intro hT
      refine ⟨V.conjStarAlgEquiv.symm T, ?_, V.conjStarAlgEquiv.apply_symm_apply T⟩
      intro b hb
      have h1 := hT (V.conjStarAlgEquiv b) ⟨b, hb, rfl⟩
      have h2 := congrArg V.conjStarAlgEquiv.symm h1
      simpa only [map_mul, StarAlgEquiv.symm_apply_apply] using h2
  ext A
  change A ∈ Set.centralizer (Set.centralizer
      (regionAlgebra m hm (poincareActOnRegion g rightRindlerWedge) : Set _)) ↔
    A ∈ V.conjStarAlgEquiv '' Set.centralizer (Set.centralizer
      (regionAlgebra m hm rightRindlerWedge : Set _))
  rw [hreg, ← hcent, ← hcent]

private theorem shiftedLeftRindlerWedge_eq_poincareAct (v : MinkowskiSpace) :
    shiftedLeftRindlerWedge v = poincareActOnRegion (v, 1) leftRindlerWedge := by
  ext x
  constructor
  · intro hx
    refine ⟨x - v, hx, ?_⟩
    change (sl2c_to_lorentz (1 : SL2C)).val.mulVec (x - v) + v = x
    rw [map_one, RestrictedLorentzGroup.one_val, Matrix.one_mulVec, sub_add_cancel]
  · rintro ⟨y, hy, rfl⟩
    change |((sl2c_to_lorentz (1 : SL2C)).val.mulVec y + v) 0 - v 0| <
      -(((sl2c_to_lorentz (1 : SL2C)).val.mulVec y + v) 1 - v 1)
    rw [map_one, RestrictedLorentzGroup.one_val, Matrix.one_mulVec]
    simpa [leftRindlerWedge] using hy

private theorem shiftedLeftWedgeVN_eq_conj (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) :
    shiftedLeftWedgeVN m hm v =
      conjVonNeumannAlgebra (poincareFockEquiv m hm (v, 1)) (leftWedgeVN m hm) := by
  let g : PoincareCover := (v, 1)
  let V := poincareFockEquiv m hm g
  have hreg : (regionAlgebra m hm (shiftedLeftRindlerWedge v) :
      Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) =
      V.conjStarAlgEquiv '' (regionAlgebra m hm leftRindlerWedge :
        Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) := by
    rw [shiftedLeftRindlerWedge_eq_poincareAct]
    have hcov := FreeScalarLocalAlgebras.covariance m hm g
      (WithLp.ofLp ⁻¹' leftRindlerWedge)
    rw [poincareRegion_preimage] at hcov
    exact (congrArg (fun S : StarSubalgebra ℂ (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) =>
      (S : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm))) hcov).symm
  have hcent (S : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) :
      V.conjStarAlgEquiv '' Set.centralizer S = Set.centralizer (V.conjStarAlgEquiv '' S) := by
    ext T
    constructor
    · rintro ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [← map_mul, ← map_mul, ha b hb]
    · intro hT
      refine ⟨V.conjStarAlgEquiv.symm T, ?_, V.conjStarAlgEquiv.apply_symm_apply T⟩
      intro b hb
      have h1 := hT (V.conjStarAlgEquiv b) ⟨b, hb, rfl⟩
      have h2 := congrArg V.conjStarAlgEquiv.symm h1
      simpa only [map_mul, StarAlgEquiv.symm_apply_apply] using h2
  ext A
  change A ∈ Set.centralizer (Set.centralizer
      (regionAlgebra m hm (shiftedLeftRindlerWedge v) : Set _)) ↔
    A ∈ V.conjStarAlgEquiv '' Set.centralizer (Set.centralizer
      (regionAlgebra m hm leftRindlerWedge : Set _))
  rw [hreg, ← hcent, ← hcent]

private theorem leftWedgeVN_vacuum_cyclic (m : ℝ) (hm : 0 < m) :
    Dense {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ leftWedgeVN m hm ∧ a (vacuum (OneParticleSpace m hm)) = h} := by
  have hd := PhysProof.FreeScalarJointAnalyticity.local_reeh_schlieder m hm
    isOpen_leftRindlerWedge leftRindlerWedge_nonempty
  refine hd.mono ?_
  rintro _ ⟨A, rfl⟩
  exact ⟨A.val, le_bicommutantVN _ A.property, rfl⟩

private theorem leftWedgeVN_vacuum_separating (m : ℝ) (hm : 0 < m) :
    ∀ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ leftWedgeVN m hm → a (vacuum (OneParticleSpace m hm)) = 0 → a = 0 := by
  intro a ha h0
  have hd := PhysProof.FreeScalarJointAnalyticity.local_reeh_schlieder m hm
    isOpen_rightRindlerWedge rightRindlerWedge_nonempty
  have hcomm_R : ∀ b ∈ regionAlgebra m hm rightRindlerWedge, b * a = a * b := by
    intro b hb
    have hbc : b ∈ Set.centralizer (regionAlgebra m hm leftRindlerWedge : Set _) := by
      intro c hc
      have hloc := FreeScalarVacuumAlgebraNet.locality m hm rightRindlerWedge leftRindlerWedge
        leftRindlerWedge_subset_causalComplement ⟨b, hb⟩ ⟨c, hc⟩
      have heq := congrArg (fun X : globalAlgebra m hm =>
        (X : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) hloc.eq
      simpa [embed_coe] using heq.symm
    exact ha b hbc
  apply ContinuousLinearMap.ext
  intro ψ
  refine congrFun (hd.equalizer a.continuous continuous_const ?_) ψ
  funext B
  change a ((B : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (vacuum (OneParticleSpace m hm))) = 0
  have hmul : a ((B : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
      (vacuum (OneParticleSpace m hm))) =
      ((B : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) * a)
        (vacuum (OneParticleSpace m hm)) := by
    rw [hcomm_R B.val B.property]
    rfl
  rw [hmul]
  change (B : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (a (vacuum (OneParticleSpace m hm))) = 0
  rw [h0, map_zero]

private theorem conjVonNeumannAlgebra_vacuum_cyclic (m : ℝ) (hm : 0 < m) (g : PoincareCover)
    (M : VonNeumannAlgebra (ScalarFockSpace m hm))
    (hcyc : Dense {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ M ∧ a (vacuum (OneParticleSpace m hm)) = h}) :
    Dense {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ conjVonNeumannAlgebra (poincareFockEquiv m hm g) M ∧
          a (vacuum (OneParticleSpace m hm)) = h} := by
  let V := poincareFockEquiv m hm g
  let Ω : ScalarFockSpace m hm := vacuum (OneParticleSpace m hm)
  have hvac : V Ω = Ω := secondQuantization_vacuum _ _
  have hset : {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ conjVonNeumannAlgebra V M ∧ a Ω = h} =
      V '' {h : ScalarFockSpace m hm |
        ∃ b : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
          b ∈ M ∧ b Ω = h} := by
    ext h
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [mem_conjVonNeumannAlgebra_iff] at ha
      refine ⟨V.conjStarAlgEquiv.symm a Ω,
        ⟨V.conjStarAlgEquiv.symm a, ha, rfl⟩, ?_⟩
      change V (V.symm (a (V Ω))) = a Ω
      rw [hvac, V.apply_symm_apply]
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      refine ⟨V.conjStarAlgEquiv b,
        (mem_conjVonNeumannAlgebra_iff V M _).mpr
          (by simpa only [StarAlgEquiv.symm_apply_apply] using hb), ?_⟩
      change V (b (V.symm Ω)) = V (b Ω)
      have hvac_symm : V.symm Ω = Ω := by
        calc V.symm Ω = V.symm (V Ω) := by rw [hvac]
          _ = Ω := V.symm_apply_apply Ω
      rw [hvac_symm]
  rw [hset]
  exact V.surjective.denseRange.dense_image V.continuous hcyc

private theorem conjVonNeumannAlgebra_vacuum_separating (m : ℝ) (hm : 0 < m) (g : PoincareCover)
    (M : VonNeumannAlgebra (ScalarFockSpace m hm))
    (hsep : ∀ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ M → a (vacuum (OneParticleSpace m hm)) = 0 → a = 0) :
    ∀ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ conjVonNeumannAlgebra (poincareFockEquiv m hm g) M →
        a (vacuum (OneParticleSpace m hm)) = 0 → a = 0 := by
  let V := poincareFockEquiv m hm g
  have hvac : V (vacuum (OneParticleSpace m hm)) = vacuum (OneParticleSpace m hm) :=
    secondQuantization_vacuum _ _
  intro a ha h0
  rw [mem_conjVonNeumannAlgebra_iff] at ha
  have hb0 : V.conjStarAlgEquiv.symm a (vacuum (OneParticleSpace m hm)) = 0 := by
    change V.symm (a (V (vacuum (OneParticleSpace m hm)))) = 0
    rw [hvac, h0, map_zero]
  have hbeq : V.conjStarAlgEquiv.symm a = 0 := hsep _ ha hb0
  simpa only [StarAlgEquiv.apply_symm_apply, map_zero] using congrArg V.conjStarAlgEquiv hbeq

theorem wedgeWeylUnitary_normalizes_regionAlgebra (m : ℝ) (hm : 0 < m)
    (O : Set MinkowskiSpace) (f : SchwartzSpace4)
    (A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (hA : A ∈ regionAlgebra m hm O) :
    wedgeWeylUnitary m hm f * A * star (wedgeWeylUnitary m hm f) ∈ regionAlgebra m hm O := by
  let U := wedgeWeylUnitary m hm f
  have hUL : star U * U = 1 := wedgeWeylUnitary_star_mul m hm f
  have hUR : U * star U = 1 := wedgeWeylUnitary_mul_star m hm f
  let S : StarSubalgebra ℂ (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) :=
    { carrier := {X | U * X * star U ∈ regionAlgebra m hm O}
      mul_mem' := fun {a b} ha hb => by
        change U * (a * b) * star U ∈ regionAlgebra m hm O
        have heq : U * (a * b) * star U = (U * a * star U) * (U * b * star U) := by
          calc U * (a * b) * star U = U * a * 1 * b * star U := by noncomm_ring
            _ = U * a * (star U * U) * b * star U := by rw [hUL]
            _ = (U * a * star U) * (U * b * star U) := by noncomm_ring
        rw [heq]
        exact mul_mem ha hb
      one_mem' := by
        change U * 1 * star U ∈ regionAlgebra m hm O
        rw [mul_one, hUR]
        exact one_mem _
      add_mem' := fun {a b} ha hb => by
        change U * (a + b) * star U ∈ regionAlgebra m hm O
        rw [mul_add, add_mul]
        exact add_mem ha hb
      zero_mem' := by
        change U * 0 * star U ∈ regionAlgebra m hm O
        rw [mul_zero, zero_mul]
        exact zero_mem _
      algebraMap_mem' := fun c => by
        change U * algebraMap ℂ _ c * star U ∈ regionAlgebra m hm O
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, hUR,
          ← Algebra.algebraMap_eq_smul_one]
        exact (regionAlgebra m hm O).algebraMap_mem c
      star_mem' := fun {a} ha => by
        change U * star a * star U ∈ regionAlgebra m hm O
        have heq : U * star a * star U = star (U * a * star U) := by
          rw [star_mul, star_mul, star_star, mul_assoc]
        rw [heq]
        exact star_mem ha }
  have hS_closed : IsClosed (S : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) :=
    (regionAlgebra_closed m hm O).preimage
      ((continuous_const.mul continuous_id).mul continuous_const)
  have hle : regionAlgebra m hm O ≤ S := by
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_) hS_closed
    rintro X ⟨v, hv, t, rfl⟩
    change ((segalUnitaryGroup (massShellRestriction m hm f)).U 1).toClm *
        ((segalUnitaryGroup v).U t).toClm *
        star ((segalUnitaryGroup (massShellRestriction m hm f)).U 1).toClm ∈
      regionAlgebra m hm O
    rw [segalUnitaryGroup_conj_weyl]
    exact (regionAlgebra m hm O).smul_mem (segalLocalAlgebra_generator_mem v hv t) _
  exact hle hA

private theorem wedgeWeylEquiv_image_regionAlgebra (m : ℝ) (hm : 0 < m)
    (O : Set MinkowskiSpace) (f : SchwartzSpace4) :
    (wedgeWeylEquiv m hm f).conjStarAlgEquiv ''
        (regionAlgebra m hm O : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) =
      (regionAlgebra m hm O : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) := by
  ext A
  constructor
  · rintro ⟨B, hB, rfl⟩
    rw [wedgeWeylEquiv_conj_apply]
    exact wedgeWeylUnitary_normalizes_regionAlgebra m hm O f B hB
  · intro hA
    let B := star (wedgeWeylUnitary m hm f) * A * wedgeWeylUnitary m hm f
    have hB : B ∈ regionAlgebra m hm O := by
      have hneg := wedgeWeylUnitary_normalizes_regionAlgebra m hm O (-f) A hA
      rwa [← star_wedgeWeylUnitary m hm f, star_star] at hneg
    refine ⟨B, hB, ?_⟩
    rw [wedgeWeylEquiv_conj_apply]
    calc wedgeWeylUnitary m hm f * B * star (wedgeWeylUnitary m hm f)
        = (wedgeWeylUnitary m hm f * star (wedgeWeylUnitary m hm f)) * A *
            (wedgeWeylUnitary m hm f * star (wedgeWeylUnitary m hm f)) := by
          dsimp only [B]; noncomm_ring
      _ = A := by rw [wedgeWeylUnitary_mul_star, one_mul, mul_one]

private theorem wedgeWeylEquiv_image_bicommutant (m : ℝ) (hm : 0 < m)
    (O : Set MinkowskiSpace) (f : SchwartzSpace4) :
    (wedgeWeylEquiv m hm f).conjStarAlgEquiv ''
        (bicommutantVN (regionAlgebra m hm O) :
          Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) =
      (bicommutantVN (regionAlgebra m hm O) :
        Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) := by
  let V := wedgeWeylEquiv m hm f
  have hcent (S : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) :
      V.conjStarAlgEquiv '' Set.centralizer S = Set.centralizer (V.conjStarAlgEquiv '' S) := by
    ext T
    constructor
    · rintro ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [← map_mul, ← map_mul, ha b hb]
    · intro hT
      refine ⟨V.conjStarAlgEquiv.symm T, ?_, V.conjStarAlgEquiv.apply_symm_apply T⟩
      intro b hb
      have h1 := hT (V.conjStarAlgEquiv b) ⟨b, hb, rfl⟩
      have h2 := congrArg V.conjStarAlgEquiv.symm h1
      simpa only [map_mul, StarAlgEquiv.symm_apply_apply] using h2
  change V.conjStarAlgEquiv '' Set.centralizer (Set.centralizer (regionAlgebra m hm O : Set _)) =
    Set.centralizer (Set.centralizer (regionAlgebra m hm O : Set _))
  rw [hcent, hcent, wedgeWeylEquiv_image_regionAlgebra m hm O f]

theorem wedgeWeylUnitary_normalizes_bicommutant (m : ℝ) (hm : 0 < m)
    (O : Set MinkowskiSpace) (f : SchwartzSpace4)
    (A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (hA : A ∈ bicommutantVN (regionAlgebra m hm O)) :
    wedgeWeylUnitary m hm f * A * star (wedgeWeylUnitary m hm f) ∈
      bicommutantVN (regionAlgebra m hm O) := by
  have him := wedgeWeylEquiv_image_bicommutant m hm O f
  have hmem : (wedgeWeylEquiv m hm f).conjStarAlgEquiv A ∈
      (wedgeWeylEquiv m hm f).conjStarAlgEquiv ''
        (bicommutantVN (regionAlgebra m hm O) : Set _) := ⟨A, hA, rfl⟩
  rw [him, wedgeWeylEquiv_conj_apply] at hmem
  exact hmem

theorem poincareWedgeVN_vacuum_cyclic (m : ℝ) (hm : 0 < m) (g : PoincareCover) :
    Dense {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ poincareWedgeVN m hm g ∧ a (vacuum (OneParticleSpace m hm)) = h} := by
  rw [poincareWedgeVN_eq_conj m hm g]
  exact conjVonNeumannAlgebra_vacuum_cyclic m hm g (wedgeVN m hm) (wedge_vacuum_cyclic m hm)

theorem poincareWedgeVN_vacuum_separating (m : ℝ) (hm : 0 < m) (g : PoincareCover) :
    ∀ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ poincareWedgeVN m hm g → a (vacuum (OneParticleSpace m hm)) = 0 → a = 0 := by
  rw [poincareWedgeVN_eq_conj m hm g]
  exact conjVonNeumannAlgebra_vacuum_separating m hm g (wedgeVN m hm)
    (wedge_vacuum_separating m hm)

theorem shiftedWedgeVN_vacuum_cyclic (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) :
    Dense {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ shiftedWedgeVN m hm v ∧ a (vacuum (OneParticleSpace m hm)) = h} := by
  rw [shiftedWedgeVN_eq_conj m hm v]
  exact conjVonNeumannAlgebra_vacuum_cyclic m hm ((v, 1) : PoincareCover) (wedgeVN m hm)
    (wedge_vacuum_cyclic m hm)

theorem shiftedWedgeVN_vacuum_separating (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) :
    ∀ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ shiftedWedgeVN m hm v → a (vacuum (OneParticleSpace m hm)) = 0 → a = 0 := by
  rw [shiftedWedgeVN_eq_conj m hm v]
  exact conjVonNeumannAlgebra_vacuum_separating m hm ((v, 1) : PoincareCover) (wedgeVN m hm)
    (wedge_vacuum_separating m hm)

theorem shiftedLeftWedgeVN_vacuum_cyclic (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) :
    Dense {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ shiftedLeftWedgeVN m hm v ∧ a (vacuum (OneParticleSpace m hm)) = h} := by
  rw [shiftedLeftWedgeVN_eq_conj m hm v]
  exact conjVonNeumannAlgebra_vacuum_cyclic m hm ((v, 1) : PoincareCover) (leftWedgeVN m hm)
    (leftWedgeVN_vacuum_cyclic m hm)

theorem shiftedLeftWedgeVN_vacuum_separating (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) :
    ∀ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ shiftedLeftWedgeVN m hm v → a (vacuum (OneParticleSpace m hm)) = 0 → a = 0 := by
  rw [shiftedLeftWedgeVN_eq_conj m hm v]
  exact conjVonNeumannAlgebra_vacuum_separating m hm ((v, 1) : PoincareCover) (leftWedgeVN m hm)
    (leftWedgeVN_vacuum_separating m hm)

theorem regionBicommutant_wedgeWeylState_cyclic (m : ℝ) (hm : 0 < m)
    (O : Set MinkowskiSpace) (f : SchwartzSpace4)
    (hcyc : Dense {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ bicommutantVN (regionAlgebra m hm O) ∧ a (vacuum (OneParticleSpace m hm)) = h}) :
    Dense {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ bicommutantVN (regionAlgebra m hm O) ∧ a (wedgeWeylState m hm f) = h} := by
  let V := wedgeWeylEquiv m hm f
  let Ω : ScalarFockSpace m hm := vacuum (OneParticleSpace m hm)
  have hM : conjVonNeumannAlgebra V (bicommutantVN (regionAlgebra m hm O)) =
      bicommutantVN (regionAlgebra m hm O) := by
    ext A
    change A ∈ V.conjStarAlgEquiv '' (bicommutantVN (regionAlgebra m hm O) : Set _) ↔ _
    rw [wedgeWeylEquiv_image_bicommutant m hm O f]
    exact Iff.rfl
  have hset : {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ bicommutantVN (regionAlgebra m hm O) ∧ a (wedgeWeylState m hm f) = h} =
      V '' {h : ScalarFockSpace m hm |
        ∃ b : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
          b ∈ bicommutantVN (regionAlgebra m hm O) ∧ b Ω = h} := by
    ext h
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [← hM, mem_conjVonNeumannAlgebra_iff] at ha
      refine ⟨V.conjStarAlgEquiv.symm a Ω,
        ⟨V.conjStarAlgEquiv.symm a, ha, rfl⟩, ?_⟩
      change V (V.symm (a (V Ω))) = a (wedgeWeylState m hm f)
      rw [V.apply_symm_apply]
      rfl
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      refine ⟨V.conjStarAlgEquiv b, ?_, ?_⟩
      · rw [← hM, mem_conjVonNeumannAlgebra_iff]
        simpa only [StarAlgEquiv.symm_apply_apply] using hb
      · change V (b (V.symm (V Ω))) = V (b Ω)
        rw [V.symm_apply_apply]
  rw [hset]
  exact V.surjective.denseRange.dense_image V.continuous hcyc

theorem regionBicommutant_wedgeWeylState_separating (m : ℝ) (hm : 0 < m)
    (O : Set MinkowskiSpace) (f : SchwartzSpace4)
    (hsep : ∀ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ bicommutantVN (regionAlgebra m hm O) → a (vacuum (OneParticleSpace m hm)) = 0 → a = 0) :
    ∀ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ bicommutantVN (regionAlgebra m hm O) → a (wedgeWeylState m hm f) = 0 → a = 0 := by
  let V := wedgeWeylEquiv m hm f
  have hM : conjVonNeumannAlgebra V (bicommutantVN (regionAlgebra m hm O)) =
      bicommutantVN (regionAlgebra m hm O) := by
    ext A
    change A ∈ V.conjStarAlgEquiv '' (bicommutantVN (regionAlgebra m hm O) : Set _) ↔ _
    rw [wedgeWeylEquiv_image_bicommutant m hm O f]
    exact Iff.rfl
  intro a ha h0
  rw [← hM, mem_conjVonNeumannAlgebra_iff] at ha
  have hb0 : V.conjStarAlgEquiv.symm a (vacuum (OneParticleSpace m hm)) = 0 := by
    change V.symm (a (wedgeWeylState m hm f)) = 0
    rw [h0, map_zero]
  have hbeq : V.conjStarAlgEquiv.symm a = 0 := hsep _ ha hb0
  simpa only [StarAlgEquiv.apply_symm_apply, map_zero] using congrArg V.conjStarAlgEquiv hbeq

def shiftedWedgeCutRelativeData (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) :
    RelativeCyclicSeparatingData (ScalarFockSpace m hm) where
  M := shiftedWedgeVN m hm v
  phi := vacuum (OneParticleSpace m hm)
  psi := wedgeWeylState m hm f
  norm_phi := vacuum_norm _
  norm_psi := wedgeWeylState_norm m hm f
  cyclic_phi := shiftedWedgeVN_vacuum_cyclic m hm v
  separating_phi := shiftedWedgeVN_vacuum_separating m hm v
  cyclic_psi :=
    regionBicommutant_wedgeWeylState_cyclic m hm (shiftedRindlerWedge v) f
      (shiftedWedgeVN_vacuum_cyclic m hm v)
  separating_psi :=
    regionBicommutant_wedgeWeylState_separating m hm (shiftedRindlerWedge v) f
      (shiftedWedgeVN_vacuum_separating m hm v)

def shiftedLeftWedgeCutRelativeData (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) :
    RelativeCyclicSeparatingData (ScalarFockSpace m hm) where
  M := shiftedLeftWedgeVN m hm v
  phi := vacuum (OneParticleSpace m hm)
  psi := wedgeWeylState m hm f
  norm_phi := vacuum_norm _
  norm_psi := wedgeWeylState_norm m hm f
  cyclic_phi := shiftedLeftWedgeVN_vacuum_cyclic m hm v
  separating_phi := shiftedLeftWedgeVN_vacuum_separating m hm v
  cyclic_psi :=
    regionBicommutant_wedgeWeylState_cyclic m hm (shiftedLeftRindlerWedge v) f
      (shiftedLeftWedgeVN_vacuum_cyclic m hm v)
  separating_psi :=
    regionBicommutant_wedgeWeylState_separating m hm (shiftedLeftRindlerWedge v) f
      (shiftedLeftWedgeVN_vacuum_separating m hm v)

def poincareWedgeCutRelativeData (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (f : SchwartzSpace4) :
    RelativeCyclicSeparatingData (ScalarFockSpace m hm) where
  M := poincareWedgeVN m hm g
  phi := vacuum (OneParticleSpace m hm)
  psi := wedgeWeylState m hm f
  norm_phi := vacuum_norm _
  norm_psi := wedgeWeylState_norm m hm f
  cyclic_phi := poincareWedgeVN_vacuum_cyclic m hm g
  separating_phi := poincareWedgeVN_vacuum_separating m hm g
  cyclic_psi :=
    regionBicommutant_wedgeWeylState_cyclic m hm (poincareActOnRegion g rightRindlerWedge) f
      (poincareWedgeVN_vacuum_cyclic m hm g)
  separating_psi :=
    regionBicommutant_wedgeWeylState_separating m hm (poincareActOnRegion g rightRindlerWedge) f
      (poincareWedgeVN_vacuum_separating m hm g)

end CutWedgeRelativeData

section RouteASpectralReductions

private def realToComplexUnitMap : C(UnitInterval, ℝ) →ₐ[ℝ] C(UnitInterval, ℂ) where
  toFun f := ⟨fun r => (f r : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  map_one' := by ext r; simp
  map_mul' f g := by ext r; simp
  map_zero' := by ext r; simp
  map_add' f g := by ext r; simp
  commutes' r := by ext t; simp

private theorem realToComplexUnitMap_continuous : Continuous realToComplexUnitMap :=
  ContinuousMap.continuous_postcomp ⟨Complex.ofReal, Complex.continuous_ofReal⟩

private theorem norm_unitary_apply_aux {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {u : H →L[ℂ] H} (huL : star u * u = 1) (x : H) :
    ‖u x‖ = ‖x‖ := by
  have he : inner ℂ (u x) (u x) = inner ℂ x x := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ x ((star u * u) x) = inner ℂ x x
    rw [huL]
    rfl
  have he2 : ‖u x‖ ^ 2 = ‖x‖ ^ 2 := by
    simpa only [← norm_sq_eq_re_inner] using congrArg (@RCLike.re ℂ _) he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he2

private theorem inner_unitary_apply_aux {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {u : H →L[ℂ] H} (huL : star u * u = 1) (x y : H) :
    inner ℂ (u x) (u y) = inner ℂ x y := by
  rw [← ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ x ((star u * u) y) = inner ℂ x y
  rw [huL]
  rfl

private theorem unitary_star_apply_aux {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {u : H →L[ℂ] H} (huL : star u * u = 1) (x : H) :
    (star u) (u x) = x := by
  change (star u * u) x = x
  rw [huL]
  rfl

private theorem unitary_apply_star_aux {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {u : H →L[ℂ] H} (huR : u * star u = 1) (x : H) :
    u ((star u) x) = x := by
  change (u * star u) x = x
  rw [huR]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem commutant_split_D_calculus {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S₀ : StandardModularData H)
    (uM uC : H →L[ℂ] H)
    (huM : uM ∈ S₀.M) (huML : star uM * uM = 1) (huMR : uM * star uM = 1)
    (huC : uC ∈ S₀.M.commutant) (huCL : star uC * uC = 1) (huCR : uC * star uC = 1)
    (S : RelativeCyclicSeparatingData H)
    (hM : S.M = S₀.M) (hphi : S.phi = S₀.xi) (hpsi : S.psi = uC (uM S₀.xi))
    (F : BoundedContinuousFunction ℝ ℂ) :
    S.D.calculus F = uC * S₀.D.calculus F * star uC := by
  let S_M := unitaryExcitationRelativeData S₀ uM huM huML huMR
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let : S.graph.HasOrthogonalProjection := S.graph_hasProjection
  let : S_M.graph.HasOrthogonalProjection := S_M.graph_hasProjection
  have hgraph_iff (x y : H) :
      HilbertPair.pair x y ∈ S.graph ↔ HilbertPair.pair ((star uC) x) y ∈ S_M.graph := by
    rw [S.graph_iff_closure, S_M.graph_iff_closure]
    let T : H × H ≃ₜ H × H :=
      { toFun := fun p => (uC p.1, p.2)
        invFun := fun p => ((star uC) p.1, p.2)
        left_inv := fun ⟨a, b⟩ => Prod.ext (unitary_star_apply_aux huCL a) rfl
        right_inv := fun ⟨a, b⟩ => Prod.ext (unitary_apply_star_aux huCR a) rfl
        continuous_toFun := (uC.continuous.comp continuous_fst).prodMk continuous_snd
        continuous_invFun := ((star uC).continuous.comp continuous_fst).prodMk continuous_snd }
    let CoreM := {p : H × H | ∃ a : H →L[ℂ] H, a ∈ S_M.M ∧ p = (a S_M.psi, (star a) S_M.phi)}
    let CoreS := {p : H × H | ∃ a : H →L[ℂ] H, a ∈ S.M ∧ p = (a S.psi, (star a) S.phi)}
    have hcore : CoreS = T '' CoreM := by
      ext ⟨x', y'⟩
      constructor
      · rintro ⟨a, ha, hxy⟩
        have ha₀ : a ∈ S₀.M := hM ▸ ha
        have hcomm := (VonNeumannAlgebra.mem_commutant_iff.mp huC) a ha₀
        refine ⟨(a S_M.psi, (star a) S_M.phi), ⟨a, ha₀, rfl⟩, ?_⟩
        apply Prod.ext
        · have hx : x' = a S.psi := congrArg Prod.fst hxy
          rw [hx, hpsi]
          change uC (a (uM S₀.xi)) = a (uC (uM S₀.xi))
          exact (congrArg (fun X : H →L[ℂ] H => X (uM S₀.xi)) hcomm).symm
        · have hy : y' = (star a) S.phi := congrArg Prod.snd hxy
          rw [hy, hphi]
          change (star a) ((1 : H →L[ℂ] H) S₀.xi) = (star a) S₀.xi
          rfl
      · rintro ⟨_, ⟨a, ha₀, rfl⟩, hxy⟩
        have hcomm := (VonNeumannAlgebra.mem_commutant_iff.mp huC) a ha₀
        refine ⟨a, hM.symm ▸ ha₀, ?_⟩
        apply Prod.ext
        · have hx : uC (a S_M.psi) = x' := congrArg Prod.fst hxy
          rw [← hx, hpsi]
          exact (congrArg (fun X : H →L[ℂ] H => X (uM S₀.xi)) hcomm).symm
        · have hy : (star a) S_M.phi = y' := congrArg Prod.snd hxy
          rw [← hy, hphi]
          rfl
    change (x, y) ∈ closure CoreS ↔ ((star uC) x, y) ∈ closure CoreM
    rw [hcore, ← T.image_closure]
    constructor
    · rintro ⟨⟨a, b⟩, hab, hxy⟩
      have hx : uC a = x := congrArg Prod.fst hxy
      have hy : b = y := congrArg Prod.snd hxy
      rw [← hx, ← hy, unitary_star_apply_aux huCL]
      exact hab
    · intro h
      exact ⟨((star uC) x, y), h, Prod.ext (unitary_apply_star_aux huCR x) rfl⟩
  have hA : S.A = uC * S_M.A * star uC := by
    apply ContinuousLinearMap.ext
    intro x
    let ax : H := uC (S_M.A ((star uC) x))
    let cx : H := S_M.blockC ((star uC) x)
    have hmem : HilbertPair.pair ax cx ∈ S.graph := by
      rw [hgraph_iff]
      dsimp only [ax, cx]
      rw [unitary_star_apply_aux huCL]
      have hp := Submodule.starProjection_apply_mem S_M.graph (HilbertPair.pair ((star uC) x) 0)
      rw [S_M.projection_inl] at hp
      exact hp
    have horth : HilbertPair.pair (x - ax) (-cx) ∈ S.graphᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro ⟨x', y'⟩ hp
      have hp' : HilbertPair.pair ((star uC) x') y' ∈ S_M.graph := (hgraph_iff x' y').mp hp
      have hsub := Submodule.sub_starProjection_mem_orthogonal (K := S_M.graph)
        (HilbertPair.pair ((star uC) x) 0)
      rw [S_M.projection_inl] at hsub
      have h0 := (Submodule.mem_orthogonal S_M.graph _).mp hsub _ hp'
      change inner ℝ ((star uC) x') ((star uC) x - S_M.A ((star uC) x)) +
        inner ℝ y' (0 - S_M.blockC ((star uC) x)) = 0 at h0
      change inner ℝ x' (x - ax) + inner ℝ y' (-cx) = 0
      have h1 : inner ℂ x' (x - ax) =
          inner ℂ ((star uC) x') ((star uC) x - S_M.A ((star uC) x)) := by
        have hxa : x - ax = uC ((star uC) x - S_M.A ((star uC) x)) := by
          rw [map_sub]
          change x - uC (S_M.A ((star uC) x)) = uC ((star uC) x) - uC (S_M.A ((star uC) x))
          rw [unitary_apply_star_aux huCR]
        rw [hxa, ← inner_unitary_apply_aux huCL ((star uC) x') ((star uC) x - S_M.A ((star uC) x)),
          unitary_apply_star_aux huCR]
      have h2 : inner ℝ y' (-cx) = inner ℝ y' (0 - S_M.blockC ((star uC) x)) := by
        simp [cx]
      change (inner ℂ x' (x - ax)).re + inner ℝ y' (-cx) = 0
      rw [h1, h2]
      exact h0
    have hsplit : HilbertPair.pair x 0 =
        HilbertPair.pair ax cx + HilbertPair.pair (x - ax) (-cx) := by
      apply WithLp.ofLp_injective 2
      ext1
      · change x = ax + (x - ax); abel
      · change (0 : H) = cx + -cx; simp
    have hproj : S.graph.starProjection (HilbertPair.pair x 0) = HilbertPair.pair ax cx := by
      rw [hsplit, map_add, S.graph.starProjection_eq_self_iff.mpr hmem,
        S.graph.starProjection_apply_eq_zero_iff.mpr horth, add_zero]
    exact congrArg (WithLp.fstL 2 ℝ H H) hproj
  have hconj_mul (T₁ T₂ : H →L[ℂ] H) :
      (uC * T₁ * star uC) * (uC * T₂ * star uC) = uC * (T₁ * T₂) * star uC := by
    calc (uC * T₁ * star uC) * (uC * T₂ * star uC)
        = uC * T₁ * (star uC * uC) * T₂ * star uC := by noncomm_ring
      _ = uC * (T₁ * T₂) * star uC := by rw [huCL]; noncomm_ring
  have hreal : ∀ g : C(UnitInterval, ℝ),
      S.intervalCalculus (realToComplexUnitMap g) =
        uC * S_M.intervalCalculus (realToComplexUnitMap g) * star uC := by
    have hcontR : Continuous (fun g : C(UnitInterval, ℝ) =>
        uC * S_M.intervalCalculus (realToComplexUnitMap g) * star uC) :=
      (continuous_const.mul (S_M.intervalCalculus_continuous.comp
        realToComplexUnitMap_continuous)).mul continuous_const
    have hcl : IsClosed {g : C(UnitInterval, ℝ) |
        S.intervalCalculus (realToComplexUnitMap g) =
          uC * S_M.intervalCalculus (realToComplexUnitMap g) * star uC} :=
      isClosed_eq (S.intervalCalculus_continuous.comp realToComplexUnitMap_continuous) hcontR
    intro g
    induction g using ContinuousMap.induction_on_of_compact with
    | const c =>
      have hconst : realToComplexUnitMap (ContinuousMap.const _ c) =
          (c : ℂ) • (1 : C(UnitInterval, ℂ)) := by ext t; simp [realToComplexUnitMap]
      rw [hconst, map_smul, map_one, map_smul, map_one]
      calc (c : ℂ) • (1 : H →L[ℂ] H) = (c : ℂ) • (uC * star uC) := by rw [huCR]
        _ = uC * ((c : ℂ) • (1 : H →L[ℂ] H)) * star uC := by
            rw [mul_smul_comm, smul_mul_assoc, mul_one]
    | id =>
      have hid : realToComplexUnitMap (ContinuousMap.restrict UnitInterval (ContinuousMap.id ℝ)) =
          intervalCoordinate := by ext t; rfl
      rw [hid, S.intervalCalculus_coordinate, S_M.intervalCalculus_coordinate, hA]
    | star_id =>
      simp only [star_trivial]
      have hid : realToComplexUnitMap (ContinuousMap.restrict UnitInterval (ContinuousMap.id ℝ)) =
          intervalCoordinate := by ext t; rfl
      rw [hid, S.intervalCalculus_coordinate, S_M.intervalCalculus_coordinate, hA]
    | add g₁ g₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, h₁, h₂, mul_add, add_mul]
    | mul g₁ g₂ h₁ h₂ =>
      rw [map_mul, map_mul, map_mul, h₁, h₂, hconj_mul]
    | frequently g hg =>
      have hmem : g ∈ closure {f : C(UnitInterval, ℝ) |
          S.intervalCalculus (realToComplexUnitMap f) =
            uC * S_M.intervalCalculus (realToComplexUnitMap f) * star uC} :=
        mem_closure_of_frequently_of_tendsto hg tendsto_id
      rwa [hcl.closure_eq] at hmem
  have hint (g : C(UnitInterval, ℂ)) :
      S.intervalCalculus g = uC * S_M.intervalCalculus g * star uC := by
    let gre : C(UnitInterval, ℝ) := ⟨fun r => (g r).re, Complex.continuous_re.comp g.continuous⟩
    let gim : C(UnitInterval, ℝ) := ⟨fun r => (g r).im, Complex.continuous_im.comp g.continuous⟩
    have hsplit : g = realToComplexUnitMap gre + Complex.I • realToComplexUnitMap gim := by
      ext r
      change g r = ((g r).re : ℂ) + Complex.I * ((g r).im : ℂ)
      rw [mul_comm, Complex.re_add_im]
    rw [hsplit, map_add, map_smul, map_add, map_smul, hreal gre, hreal gim,
      mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have hDM : S.D.calculus F = uC * S_M.D.calculus F * star uC := by
    apply S.ext_of_mul_K
    change S.logCalculusOp F * S.K = (uC * S_M.D.calculus F * star uC) * S.K
    rw [S.logCalculusOp_mul_K]
    have hKS : S.K = uC * S_M.K * star uC := by
      rw [← S.intervalCalculus_weight, ← S_M.intervalCalculus_weight, hint]
    rw [hKS, hconj_mul]
    change S.intervalCalculus (weightedPullback F) = uC * (S_M.logCalculusOp F * S_M.K) * star uC
    rw [S_M.logCalculusOp_mul_K, hint]
    rfl
  rw [hDM, unitaryExcitationRelativeData_D_calculus]

private theorem commutant_split_inner_calculus {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S₀ : StandardModularData H)
    (uM uC : H →L[ℂ] H)
    (huM : uM ∈ S₀.M) (huML : star uM * uM = 1) (huMR : uM * star uM = 1)
    (huC : uC ∈ S₀.M.commutant) (huCL : star uC * uC = 1) (huCR : uC * star uC = 1)
    (S : RelativeCyclicSeparatingData H)
    (hM : S.M = S₀.M) (hphi : S.phi = S₀.xi) (hpsi : S.psi = uC (uM S₀.xi))
    (F : BoundedContinuousFunction ℝ ℂ) :
    inner ℂ S.psi (S.D.calculus F S.psi) =
      inner ℂ (uM S₀.xi) (S₀.D.calculus F (uM S₀.xi)) := by
  rw [commutant_split_D_calculus S₀ uM uC huM huML huMR huC huCL huCR S hM hphi hpsi F, hpsi]
  change inner ℂ (uC (uM S₀.xi)) (uC (S₀.D.calculus F ((star uC) (uC (uM S₀.xi))))) = _
  rw [unitary_star_apply_aux huCL, inner_unitary_apply_aux huCL]

private theorem commutant_split_arakiRelativeEntropy {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S₀ : StandardModularData H)
    (uM uC : H →L[ℂ] H)
    (huM : uM ∈ S₀.M) (huML : star uM * uM = 1) (huMR : uM * star uM = 1)
    (huC : uC ∈ S₀.M.commutant) (huCL : star uC * uC = 1) (huCR : uC * star uC = 1)
    (S : RelativeCyclicSeparatingData H)
    (hM : S.M = S₀.M) (hphi : S.phi = S₀.xi) (hpsi : S.psi = uC (uM S₀.xi)) :
    arakiRelativeEntropy S =
      arakiRelativeEntropy (unitaryExcitationRelativeData S₀ uM huM huML huMR) := by
  unfold arakiRelativeEntropy
  refine iSup_congr fun M => congrArg ENNReal.ofReal ?_
  unfold arakiApprox
  rw [commutant_split_inner_calculus S₀ uM uC huM huML huMR huC huCL huCR S hM hphi hpsi,
    unitaryExcitationRelativeData_D_calculus]
  rfl

private theorem segalUnitaryGroup_mul_of_im_zero {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h] {u v : h}
    (him : (inner ℂ u v).im = 0) :
    ((segalUnitaryGroup u).U 1).toClm * ((segalUnitaryGroup v).U 1).toClm =
      ((segalUnitaryGroup (u + v)).U 1).toClm := by
  apply clm_ext_expVec
  intro w
  change ((segalUnitaryGroup u).U 1).toClm (((segalUnitaryGroup v).U 1).toClm (expVec w)) =
    ((segalUnitaryGroup (u + v)).U 1).toClm (expVec w)
  rw [segalUnitaryGroup_expVec v w 1, map_smul, segalUnitaryGroup_expVec u _ 1,
    segalUnitaryGroup_expVec (u + v) w 1, smul_smul]
  have hvec : w + (Complex.I * (1 : ℝ)) • v + (Complex.I * (1 : ℝ)) • u =
      w + (Complex.I * (1 : ℝ)) • (u + v) := by
    rw [smul_add]; abel
  rw [hvec]
  congr 1
  rw [← Complex.exp_add]
  congr 1
  rw [inner_add_right, inner_smul_right, inner_add_left]
  have hnorm : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (inner ℂ u v).re := by
    rw [norm_add_sq (𝕜 := ℂ)]
    simp only [RCLike.re_to_complex]
    ring
  have hre_eq : inner ℂ u v = ((inner ℂ u v).re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa using him
  rw [hnorm]
  push_cast
  linear_combination (inner ℂ u v) * Complex.I_sq - hre_eq

private theorem split_wedge_cut_properties (m : ℝ) (hm : 0 < m)
    (gPlus gMinus : SchwartzSpace4)
    (hPlus : Function.support (gPlus : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge)
    (hMinus : Function.support (gMinus : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' leftRindlerWedge) :
    (∀ F : BoundedContinuousFunction ℝ ℂ,
      inner ℂ (shiftedWedgeCutRelativeData m hm 0 (gPlus + gMinus)).psi
        ((shiftedWedgeCutRelativeData m hm 0 (gPlus + gMinus)).D.calculus F
          (shiftedWedgeCutRelativeData m hm 0 (gPlus + gMinus)).psi) =
        inner ℂ (wedgeWeylState m hm gPlus)
          ((wedgeStandardModularData m hm).D.calculus F (wedgeWeylState m hm gPlus))) ∧
    arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm 0 (gPlus + gMinus)) =
      ENNReal.ofReal (wedgeCoherentModularEnergy m hm gPlus) := by
  have him : (inner ℂ (massShellRestriction m hm gMinus)
      (massShellRestriction m hm gPlus)).im = 0 := by
    apply PauliJordan.im_massShell_inner_eq_zero_of_spacelike m hm gMinus gPlus
    intro x y hx hy
    exact leftRindlerWedge_subset_causalComplement (hMinus hx) (WithLp.ofLp y) (hPlus hy)
  have hW_eq : wedgeWeylUnitary m hm gMinus * wedgeWeylUnitary m hm gPlus =
      wedgeWeylUnitary m hm (gPlus + gMinus) := by
    change ((segalUnitaryGroup (massShellRestriction m hm gMinus)).U 1).toClm *
        ((segalUnitaryGroup (massShellRestriction m hm gPlus)).U 1).toClm =
      ((segalUnitaryGroup (massShellRestriction m hm (gPlus + gMinus))).U 1).toClm
    rw [segalUnitaryGroup_mul_of_im_zero him, add_comm, ← massShellRestriction_add]
  have hpsi : (shiftedWedgeCutRelativeData m hm 0 (gPlus + gMinus)).psi =
      wedgeWeylUnitary m hm gMinus (wedgeWeylUnitary m hm gPlus
        (wedgeStandardModularData m hm).xi) := by
    change wedgeWeylUnitary m hm (gPlus + gMinus) (vacuum (OneParticleSpace m hm)) =
      (wedgeWeylUnitary m hm gMinus * wedgeWeylUnitary m hm gPlus) (vacuum (OneParticleSpace m hm))
    rw [hW_eq]
  have hM : (shiftedWedgeCutRelativeData m hm 0 (gPlus + gMinus)).M =
      (wedgeStandardModularData m hm).M := by
    change shiftedWedgeVN m hm 0 = wedgeVN m hm
    rw [shiftedWedgeVN, shiftedRindlerWedge_zero, wedgeVN]
  have huM : wedgeWeylUnitary m hm gPlus ∈ (wedgeStandardModularData m hm).M :=
    wedgeWeylUnitary_mem_wedgeVN m hm gPlus hPlus
  have huC : wedgeWeylUnitary m hm gMinus ∈ (wedgeStandardModularData m hm).M.commutant := by
    have hmemL : wedgeWeylUnitary m hm gMinus ∈ leftWedgeVN m hm :=
      le_bicommutantVN _ (FreeScalarLocalAlgebras.generator_mem m hm
        (WithLp.ofLp ⁻¹' leftRindlerWedge) gMinus hMinus 1)
    exact Set.mem_of_mem_of_subset hmemL
      (bisognano_wichmann_wedge_haag_duality m hm).symm.subset
  refine ⟨fun F => commutant_split_inner_calculus (wedgeStandardModularData m hm)
      (wedgeWeylUnitary m hm gPlus) (wedgeWeylUnitary m hm gMinus)
      huM (wedgeWeylUnitary_star_mul m hm gPlus) (wedgeWeylUnitary_mul_star m hm gPlus)
      huC (wedgeWeylUnitary_star_mul m hm gMinus) (wedgeWeylUnitary_mul_star m hm gMinus)
      (shiftedWedgeCutRelativeData m hm 0 (gPlus + gMinus)) hM rfl hpsi F, ?_⟩
  rw [commutant_split_arakiRelativeEntropy (wedgeStandardModularData m hm)
    (wedgeWeylUnitary m hm gPlus) (wedgeWeylUnitary m hm gMinus)
    huM (wedgeWeylUnitary_star_mul m hm gPlus) (wedgeWeylUnitary_mul_star m hm gPlus)
    huC (wedgeWeylUnitary_star_mul m hm gMinus) (wedgeWeylUnitary_mul_star m hm gMinus)
    (shiftedWedgeCutRelativeData m hm 0 (gPlus + gMinus)) hM rfl hpsi]
  exact (wedge_coherent_arakiRelativeEntropy m hm gPlus hPlus).2.2.1

private def lowerBoundBCF (n : ℕ) : BoundedContinuousFunction ℝ ℂ :=
  halfExponentialCutoff n * halfExponentialCutoff n - 1 - clampedLog (n : ℝ)

private def lowerBoundVal (n : ℕ) (u : ℝ) : ℝ :=
  Real.exp (min (n : ℝ) u) - 1 - max (-(n : ℝ)) (min (n : ℝ) u)

private theorem lowerBoundBCF_apply (n : ℕ) (u : ℝ) :
    lowerBoundBCF n u = ((lowerBoundVal n u : ℝ) : ℂ) := by
  change (Real.exp (min (n : ℝ) u / 2) : ℂ) * (Real.exp (min (n : ℝ) u / 2) : ℂ) - 1 -
      ((max (-(n : ℝ)) (min (n : ℝ) u) : ℝ) : ℂ) = _
  rw [← Complex.ofReal_mul, ← Real.exp_add, add_halves]
  unfold lowerBoundVal
  push_cast
  ring

private theorem lowerBoundVal_le_arakiCutoff {n M : ℕ}
    (hM : Real.exp (n : ℝ) + (n : ℝ) ≤ (M : ℝ)) (u : ℝ) :
    lowerBoundVal n u ≤ min (M : ℝ) (kleinFn u) := by
  unfold lowerBoundVal kleinFn
  apply le_min
  · have hexp : Real.exp (min (n : ℝ) u) ≤ Real.exp (n : ℝ) :=
      Real.exp_le_exp.mpr (min_le_left _ _)
    have hmax : -(n : ℝ) ≤ max (-(n : ℝ)) (min (n : ℝ) u) := le_max_left _ _
    linarith
  · by_cases hu_hi : u ≤ (n : ℝ)
    · rw [min_eq_right hu_hi]
      have hle : u ≤ max (-(n : ℝ)) u := le_max_right _ _
      linarith
    · push Not at hu_hi
      rw [min_eq_left hu_hi.le]
      have hn0 : -(n : ℝ) ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [max_eq_right hn0]
      have hexp_n : 1 ≤ Real.exp (n : ℝ) := Real.one_le_exp (Nat.cast_nonneg n)
      have hdiff : 0 ≤ u - (n : ℝ) := by linarith
      have hexp_sub : u - (n : ℝ) ≤ Real.exp (u - (n : ℝ)) - 1 := by
        linarith [Real.add_one_le_exp (u - (n : ℝ))]
      have hmul : Real.exp u - Real.exp (n : ℝ) =
          Real.exp (n : ℝ) * (Real.exp (u - (n : ℝ)) - 1) := by
        rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
      nlinarith

private def lowerBoundDiffRoot (n M : ℕ) : BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u : ℝ =>
      ((Real.sqrt (max 0 (min (M : ℝ) (kleinFn u) - lowerBoundVal n u)) : ℝ) : ℂ))
    (by unfold kleinFn lowerBoundVal; fun_prop)
    (Real.sqrt ((M : ℝ) + 1 + (n : ℝ)))
    (fun u => by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      apply Real.sqrt_le_sqrt
      apply max_le (by positivity)
      have hminM : min (M : ℝ) (kleinFn u) ≤ (M : ℝ) := min_le_left _ _
      have hlb : -(1 + (n : ℝ)) ≤ lowerBoundVal n u := by
        unfold lowerBoundVal
        have hexp : 0 ≤ Real.exp (min (n : ℝ) u) := (Real.exp_pos _).le
        have hmax : max (-(n : ℝ)) (min (n : ℝ) u) ≤ (n : ℝ) :=
          max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)
        linarith
      linarith)

private theorem arakiCutoff_sub_lowerBoundBCF_eq {n M : ℕ}
    (hM : Real.exp (n : ℝ) + (n : ℝ) ≤ (M : ℝ)) :
    arakiCutoff M - lowerBoundBCF n =
      star (lowerBoundDiffRoot n M) * lowerBoundDiffRoot n M := by
  ext u
  have hle := lowerBoundVal_le_arakiCutoff hM u
  have hsub : 0 ≤ min (M : ℝ) (kleinFn u) - lowerBoundVal n u := sub_nonneg.mpr hle
  change ((min (M : ℝ) (kleinFn u) : ℝ) : ℂ) - lowerBoundBCF n u =
    star ((Real.sqrt (max 0 (min (M : ℝ) (kleinFn u) - lowerBoundVal n u)) : ℝ) : ℂ) *
      ((Real.sqrt (max 0 (min (M : ℝ) (kleinFn u) - lowerBoundVal n u)) : ℝ) : ℂ)
  rw [lowerBoundBCF_apply, max_eq_right hsub, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, Real.mul_self_sqrt hsub, Complex.ofReal_sub]

private theorem lowerBoundBCF_le_arakiRelativeEntropy {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : RelativeCyclicSeparatingData H) (n : ℕ) :
    ENNReal.ofReal
        (‖S.D.calculus (halfExponentialCutoff n) S.psi‖ ^ 2 - 1 -
          (inner ℂ S.psi (S.D.calculus (clampedLog (n : ℝ)) S.psi)).re) ≤
      arakiRelativeEntropy S := by
  obtain ⟨M, hM⟩ := exists_nat_ge (Real.exp (n : ℝ) + (n : ℝ))
  refine (ENNReal.ofReal_le_ofReal ?_).trans
    (le_iSup (fun k : ℕ => ENNReal.ofReal (arakiApprox S k)) M)
  have hdiff : arakiApprox S M - (inner ℂ S.psi (S.D.calculus (lowerBoundBCF n) S.psi)).re =
      ‖S.D.calculus (lowerBoundDiffRoot n M) S.psi‖ ^ 2 := by
    unfold arakiApprox
    rw [← Complex.sub_re, ← inner_sub_right, ← _root_.sub_apply, ← map_sub,
      arakiCutoff_sub_lowerBoundBCF_eq hM, map_mul, map_star]
    change (inner ℂ S.psi ((ContinuousLinearMap.adjoint (S.D.calculus (lowerBoundDiffRoot n M)))
      (S.D.calculus (lowerBoundDiffRoot n M) S.psi))).re = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hlb_eq : (inner ℂ S.psi (S.D.calculus (lowerBoundBCF n) S.psi)).re =
      ‖S.D.calculus (halfExponentialCutoff n) S.psi‖ ^ 2 - 1 -
        (inner ℂ S.psi (S.D.calculus (clampedLog (n : ℝ)) S.psi)).re := by
    unfold lowerBoundBCF
    rw [map_sub, map_sub, map_one, map_mul, _root_.sub_apply, _root_.sub_apply,
      _root_.one_apply_eq_self, inner_sub_right, inner_sub_right, Complex.sub_re, Complex.sub_re]
    have hsa : star (halfExponentialCutoff n) = halfExponentialCutoff n := by
      ext u
      change star (Real.exp (min (n : ℝ) u / 2) : ℂ) = (Real.exp (min (n : ℝ) u / 2) : ℂ)
      exact Complex.conj_ofReal _
    have hnorm_half : (inner ℂ S.psi
        ((S.D.calculus (halfExponentialCutoff n) * S.D.calculus (halfExponentialCutoff n))
          S.psi)).re = ‖S.D.calculus (halfExponentialCutoff n) S.psi‖ ^ 2 := by
      nth_rw 1 [← hsa]
      rw [map_star]
      change (inner ℂ S.psi
        (ContinuousLinearMap.adjoint (S.D.calculus (halfExponentialCutoff n))
          (S.D.calculus (halfExponentialCutoff n) S.psi))).re = _
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) _
    have hpsi_re : (inner ℂ S.psi S.psi).re = 1 := by
      change RCLike.re (inner ℂ S.psi S.psi) = 1
      rw [inner_self_eq_norm_sq (𝕜 := ℂ), S.norm_psi]
      norm_num
    rw [hnorm_half, hpsi_re]
  linarith [sq_nonneg ‖S.D.calculus (lowerBoundDiffRoot n M) S.psi‖]

private theorem arakiRelativeEntropy_eq_of_approx_and_second_moment {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : RelativeCyclicSeparatingData H)
    (Sn : ℕ → RelativeCyclicSeparatingData H)
    (E : ℕ → ℝ) (E₀ : ℝ)
    (hE_nn : ∀ k : ℕ, 0 ≤ E k)
    (hE_lim : Tendsto E atTop (𝓝 E₀))
    (hSn : ∀ k : ℕ, arakiRelativeEntropy (Sn k) = ENNReal.ofReal (E k))
    (hlsc : arakiRelativeEntropy S ≤ Filter.liminf (fun k => arakiRelativeEntropy (Sn k)) atTop)
    (hlim_clamped : ∀ R : ℝ, 0 < R →
      Tendsto (fun k => inner ℂ (Sn k).psi ((Sn k).D.calculus (clampedLog R) (Sn k).psi))
        atTop (𝓝 (inner ℂ S.psi (S.D.calculus (clampedLog R) S.psi))))
    (htail : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ R : ℝ, 1 ≤ R →
      R * |-(inner ℂ (Sn k).psi ((Sn k).D.calculus (clampedLog R) (Sn k).psi)).re - E k| ≤ C) :
    0 ≤ E₀ ∧
    arakiRelativeEntropy S = ENNReal.ofReal E₀ ∧
    arakiRelativeEntropy S < ⊤ := by
  have hE₀_nn : 0 ≤ E₀ := ge_of_tendsto hE_lim (Eventually.of_forall hE_nn)
  have hupper : arakiRelativeEntropy S ≤ ENNReal.ofReal E₀ := by
    have hlimE : Tendsto (fun k => arakiRelativeEntropy (Sn k)) atTop (𝓝 (ENNReal.ofReal E₀)) := by
      have h1 := (ENNReal.continuous_ofReal.tendsto E₀).comp hE_lim
      exact h1.congr fun k => (hSn k).symm
    exact hlsc.trans hlimE.liminf_eq.le
  obtain ⟨C, hC0, hC⟩ := htail
  have hlower_n (n : ℕ) (hn : 1 ≤ n) :
      ENNReal.ofReal
          (‖S.D.calculus (halfExponentialCutoff n) S.psi‖ ^ 2 - 1 + E₀ - C / (n : ℝ)) ≤
        arakiRelativeEntropy S := by
    have hnR : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hnR
    have hstep_k (k : ℕ) :
        (n : ℝ) * E k - C ≤
          (n : ℝ) * (-(inner ℂ (Sn k).psi
            ((Sn k).D.calculus (clampedLog (n : ℝ)) (Sn k).psi)).re) := by
      have hck := hC k (n : ℝ) hnR
      have habs : -( -(inner ℂ (Sn k).psi ((Sn k).D.calculus (clampedLog (n : ℝ)) (Sn k).psi)).re -
          E k) ≤ |-(inner ℂ (Sn k).psi ((Sn k).D.calculus (clampedLog (n : ℝ)) (Sn k).psi)).re -
          E k| := neg_le_abs _
      have hmul := mul_le_mul_of_nonneg_left habs hn_pos.le
      linarith
    have hlim_L : Tendsto (fun k => (n : ℝ) * E k - C) atTop (𝓝 ((n : ℝ) * E₀ - C)) :=
      (hE_lim.const_mul (n : ℝ)).sub_const C
    have hlim_R : Tendsto (fun k => (n : ℝ) *
        (-(inner ℂ (Sn k).psi ((Sn k).D.calculus (clampedLog (n : ℝ)) (Sn k).psi)).re))
        atTop (𝓝 ((n : ℝ) *
          (-(inner ℂ S.psi (S.D.calculus (clampedLog (n : ℝ)) S.psi)).re))) :=
      (((Complex.continuous_re.tendsto _).comp (hlim_clamped (n : ℝ) hn_pos)).neg).const_mul (n : ℝ)
    have hlim_le := le_of_tendsto_of_tendsto hlim_L hlim_R (Eventually.of_forall hstep_k)
    have hdiv_le : E₀ - C / (n : ℝ) ≤
        -(inner ℂ S.psi (S.D.calculus (clampedLog (n : ℝ)) S.psi)).re := by
      have hmul_div : (n : ℝ) * (E₀ - C / (n : ℝ)) = (n : ℝ) * E₀ - C := by
        field_simp [hn_pos.ne']
      nlinarith
    refine (ENNReal.ofReal_le_ofReal ?_).trans (lowerBoundBCF_le_arakiRelativeEntropy S n)
    linarith
  have hlower : ENNReal.ofReal E₀ ≤ arakiRelativeEntropy S := by
    have hhalf_lim : Tendsto (fun n : ℕ => ‖S.D.calculus (halfExponentialCutoff n) S.psi‖ ^ 2)
        atTop (𝓝 (1 : ℝ)) := by
      have h1 : Tendsto (fun n : ℕ => ‖S.D.calculus (halfExponentialCutoff n) S.psi‖ ^ 2)
          atTop (𝓝 (‖S.J.symm S.phi‖ ^ 2)) :=
        (S.psi_mem_halfGraph.norm).pow 2
      have hnorm : ‖S.J.symm S.phi‖ ^ 2 = 1 := by
        rw [S.J.symm.norm_map, S.norm_phi, one_pow]
      rwa [hnorm] at h1
    have hseq_lim : Tendsto (fun n : ℕ =>
        ENNReal.ofReal
          (‖S.D.calculus (halfExponentialCutoff n) S.psi‖ ^ 2 - 1 + E₀ - C / (n : ℝ)))
        atTop (𝓝 (ENNReal.ofReal E₀)) := by
      have hr : Tendsto (fun n : ℕ =>
          ‖S.D.calculus (halfExponentialCutoff n) S.psi‖ ^ 2 - 1 + E₀ - C / (n : ℝ))
          atTop (𝓝 (1 - 1 + E₀ - 0)) :=
        (((hhalf_lim.sub_const 1).add_const E₀).sub (tendsto_const_div_atTop_nhds_zero_nat C))
      have heq : (1 : ℝ) - 1 + E₀ - 0 = E₀ := by ring
      rw [heq] at hr
      exact (ENNReal.continuous_ofReal.tendsto E₀).comp hr
    exact le_of_tendsto hseq_lim (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact hlower_n n hn)
  have heq := le_antisymm hupper hlower
  exact ⟨hE₀_nn, heq, heq.symm ▸ ENNReal.ofReal_lt_top⟩

private def poincBoostAux (σ : ℝ) : PoincareCover := (0, xBoost σ)

private theorem poincBoost_mul_aux (σ s : ℝ) :
    poincBoostAux σ * poincBoostAux s = poincBoostAux (σ + s) := by
  apply Prod.ext
  · change (0 : MinkowskiSpace) + lorentzAction (sl2c_to_lorentz (xBoost σ)) 0 = 0
    simp [lorentzAction]
  · change xBoost σ * xBoost s = xBoost (σ + s)
    exact (xBoost_add σ s).symm

private theorem poincBoost_zero_aux : poincBoostAux 0 = 1 := by
  apply Prod.ext
  · rfl
  · exact xBoost_zero

private theorem lintegral_sq_le_of_cos_diff_tendsto
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ1 : μ.real Set.univ = 1)
    {φ : ℝ → ℂ} {L : ℝ} (hL : 0 ≤ L)
    (hφ_re : ∀ t : ℝ, (φ t).re = ∫ s : ℝ, Real.cos (t * s) ∂μ)
    (hlim : Tendsto (fun t : ℝ => (2 - 2 * (φ t).re) / t ^ 2) (𝓝[≠] 0) (𝓝 L)) :
    Integrable (fun s : ℝ => s ^ 2) μ ∧ (∫ s : ℝ, s ^ 2 ∂μ) ≤ L := by
  let F : ℝ → ℝ := fun t => 2 - 2 * (φ t).re
  have hF_int (t : ℝ) : F t = ∫ s : ℝ, (2 - 2 * Real.cos (t * s)) ∂μ := by
    have hint_cos : Integrable (fun s : ℝ => Real.cos (t * s)) μ :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun s => by
        simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (t * s))
    rw [integral_sub (integrable_const (2 : ℝ)) (hint_cos.const_mul 2), integral_const,
      integral_const_mul, smul_eq_mul, hμ1, one_mul, ← hφ_re t]
  let tk : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have htk_pos (k : ℕ) : 0 < tk k := by dsimp [tk]; positivity
  have htk_lim : Tendsto tk atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun k => (htk_pos k).ne'⟩
  have hpt_lim (s : ℝ) :
      Tendsto (fun k : ℕ => ENNReal.ofReal ((2 - 2 * Real.cos (tk k * s)) / tk k ^ 2))
        atTop (𝓝 (ENNReal.ofReal (s ^ 2))) := by
    have hsin_deriv : HasDerivAt (fun t : ℝ => Real.sin (t * s / 2)) (s / 2) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => t * s / 2) (s / 2) 0 := by
        simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const s).div_const 2
      have h := hlin.sin
      refine h.congr_deriv ?_
      simp
    have hslope := hasDerivAt_iff_tendsto_slope.mp hsin_deriv
    have hslope' : Tendsto (fun t : ℝ => Real.sin (t * s / 2) / t) (𝓝[≠] 0) (𝓝 (s / 2)) := by
      refine hslope.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp [slope_def_field]
    have hsq : Tendsto (fun t : ℝ => 4 * (Real.sin (t * s / 2) / t) ^ 2) (𝓝[≠] 0) (𝓝 (s ^ 2)) := by
      have h := (hslope'.pow 2).const_mul 4
      have heq : 4 * (s / 2) ^ 2 = s ^ 2 := by ring
      rwa [heq] at h
    have hreal : Tendsto (fun k : ℕ => (2 - 2 * Real.cos (tk k * s)) / tk k ^ 2)
        atTop (𝓝 (s ^ 2)) := by
      refine (hsq.comp htk_lim).congr fun k => ?_
      have hcos : 2 - 2 * Real.cos (tk k * s) = 4 * Real.sin (tk k * s / 2) ^ 2 := by
        have h1 := Real.cos_two_mul' (tk k * s / 2)
        rw [show 2 * (tk k * s / 2) = tk k * s by ring] at h1
        linarith [Real.sin_sq_add_cos_sq (tk k * s / 2)]
      rw [Function.comp_apply, hcos]
      ring
    exact (ENNReal.continuous_ofReal.tendsto (s ^ 2)).comp hreal
  have hlint_k (k : ℕ) :
      ∫⁻ s : ℝ, ENNReal.ofReal ((2 - 2 * Real.cos (tk k * s)) / tk k ^ 2) ∂μ =
        ENNReal.ofReal (F (tk k) / tk k ^ 2) := by
    have hnn (s : ℝ) : 0 ≤ (2 - 2 * Real.cos (tk k * s)) / tk k ^ 2 := by
      have h1 : Real.cos (tk k * s) ≤ 1 := Real.cos_le_one _
      exact div_nonneg (by linarith) (sq_nonneg _)
    have hint_k : Integrable (fun s : ℝ => (2 - 2 * Real.cos (tk k * s)) / tk k ^ 2) μ := by
      refine (integrable_const (4 / tk k ^ 2)).mono' (by fun_prop) (ae_of_all _ fun s => ?_)
      rw [Real.norm_of_nonneg (hnn s)]
      have h1 : -1 ≤ Real.cos (tk k * s) := Real.neg_one_le_cos _
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k (ae_of_all _ hnn),
      integral_div, hF_int (tk k)]
  have hfatou : ∫⁻ s : ℝ, ENNReal.ofReal (s ^ 2) ∂μ ≤ ENNReal.ofReal L := by
    have hliminf_eq : (fun s : ℝ => ENNReal.ofReal (s ^ 2)) =
        fun s => Filter.liminf
          (fun k : ℕ => ENNReal.ofReal ((2 - 2 * Real.cos (tk k * s)) / tk k ^ 2)) atTop := by
      funext s
      exact (hpt_lim s).liminf_eq.symm
    rw [hliminf_eq]
    refine (MeasureTheory.lintegral_liminf_le fun k => by fun_prop).trans ?_
    have hlim_val : Tendsto (fun k : ℕ =>
        ∫⁻ s : ℝ, ENNReal.ofReal ((2 - 2 * Real.cos (tk k * s)) / tk k ^ 2) ∂μ)
        atTop (𝓝 (ENNReal.ofReal L)) := by
      simp_rw [hlint_k]
      exact (ENNReal.continuous_ofReal.tendsto L).comp (hlim.comp htk_lim)
    exact hlim_val.liminf_eq.le
  have hint_sq : Integrable (fun s : ℝ => s ^ 2) μ := by
    refine ⟨(continuous_pow 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun s : ℝ => ‖s ^ 2‖ₑ) = fun s => ENNReal.ofReal (s ^ 2) := by
      funext s
      rw [Real.eNorm_eq_ofReal (sq_nonneg s)]
    rw [heq]
    exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top
  refine ⟨hint_sq, ?_⟩
  have hof : ENNReal.ofReal (∫ s : ℝ, s ^ 2 ∂μ) ≤ ENNReal.ofReal L := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun s => sq_nonneg s)]
    exact hfatou
  exact (ENNReal.ofReal_le_ofReal_iff hL).mp hof

private def secondDiffQuot (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  F t / t ^ 2

private theorem second_diff_tendsto_of_deriv_twice {F G : ℝ → ℝ} {L : ℝ}
    (hF0 : F 0 = 0) (hG0 : G 0 = 0) (hFG : ∀ t : ℝ, HasDerivAt F (G t) t)
    (hG_diff : HasDerivAt G (2 * L) 0) :
    Tendsto (secondDiffQuot F) (𝓝[≠] 0) (𝓝 L) := by
  unfold secondDiffQuot
  have hslope : Tendsto (fun c : ℝ => (G c / c) / 2) (𝓝[≠] 0) (𝓝 L) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hG_diff
    have hs' : Tendsto (fun c : ℝ => G c / c) (𝓝[≠] 0) (𝓝 (2 * L)) := by
      refine hs.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with c _
      simp [slope_def_field, hG0]
    have hd := hs'.div_const 2
    have hdiv : 2 * L / 2 = L := by ring
    rwa [hdiv] at hd
  rw [Metric.tendsto_nhdsWithin_nhds] at hslope ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ_spec⟩ := hslope ε hε
  refine ⟨δ, hδ, fun {t} htne htdist => ?_⟩
  have htab : |t| < δ := by simpa [Real.dist_eq] using htdist
  rcases lt_or_gt_of_ne htne with hneg | hpos
  · obtain ⟨c, hc, hrat⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
      (f := F) (f' := G) (g := fun s : ℝ => s ^ 2) (g' := fun s : ℝ => 2 * s)
      hneg
      (fun s _ => (hFG s).continuousAt.continuousWithinAt)
      (fun s _ => hFG s)
      (fun s _ => (continuous_pow 2).continuousAt.continuousWithinAt)
      (fun s _ => (hasDerivAt_pow 2 s).congr_deriv (by norm_num))
    have hc_ne : c ≠ 0 := hc.2.ne
    have hcdist : dist c 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_neg hc.2]
      have hab : -t < δ := by rwa [abs_of_neg hneg] at htab
      linarith [hc.1]
    have heq : F t / t ^ 2 = (G c / c) / 2 := by
      rw [hF0, zero_pow (by decide : 2 ≠ 0), zero_sub, zero_sub] at hrat
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 htne
      rw [div_div, div_eq_div_iff ht2 (mul_ne_zero hc_ne two_ne_zero)]
      linarith
    rw [heq]
    exact hδ_spec hc_ne hcdist
  · obtain ⟨c, hc, hrat⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
      (f := F) (f' := G) (g := fun s : ℝ => s ^ 2) (g' := fun s : ℝ => 2 * s)
      hpos
      (fun s _ => (hFG s).continuousAt.continuousWithinAt)
      (fun s _ => hFG s)
      (fun s _ => (continuous_pow 2).continuousAt.continuousWithinAt)
      (fun s _ => (hasDerivAt_pow 2 s).congr_deriv (by norm_num))
    have hc_ne : c ≠ 0 := hc.1.ne'
    have hcdist : dist c 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
      have hab : t < δ := by rwa [abs_of_pos hpos] at htab
      linarith [hc.2]
    have heq : F t / t ^ 2 = (G c / c) / 2 := by
      rw [hF0, zero_pow (by decide : 2 ≠ 0), sub_zero, sub_zero] at hrat
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 htne
      rw [div_div, div_eq_div_iff ht2 (mul_ne_zero hc_ne two_ne_zero)]
      linarith
    rw [heq]
    exact hδ_spec hc_ne hcdist

private theorem wedgeWeylState_boost_second_moment_le (m : ℝ) (hm : 0 < m)
    (g : SchwartzSpace4) :
    let μ := BorelPVM.scalarPVMMeasureB (fockBoostPVM m hm) (wedgeWeylState m hm g)
    let E := wedgeCoherentModularEnergy m hm g
    let v := massShellRestriction m hm (boostDerivTestFn g)
    Integrable (fun s : ℝ => s ^ 2) μ ∧
    (∫ s : ℝ, s ^ 2 ∂μ) ≤ E ^ 2 + 4 * Real.pi ^ 2 * ‖v‖ ^ 2 := by
  intro μ E v
  let u : OneParticleSpace m hm := massShellRestriction m hm g
  let vNeg : OneParticleSpace m hm := -v
  let U1 : ℝ → OneParticleSpace m hm →ₗᵢ[ℂ] OneParticleSpace m hm :=
    fun σ => poincareOneParticle m hm (poincBoostAux σ)
  have hU1_mul (σ s : ℝ) (x : OneParticleSpace m hm) : U1 (σ + s) x = U1 σ (U1 s x) := by
    dsimp only [U1]
    rw [← poincBoost_mul_aux σ s, poincareOneParticle_mul]
    rfl
  have hU1_zero (x : OneParticleSpace m hm) : U1 0 x = x := by
    dsimp only [U1]
    rw [poincBoost_zero_aux, poincareOneParticle_one]
    rfl
  have hU1_deriv (σ : ℝ) : HasDerivAt (fun s : ℝ => U1 s u) (U1 σ vNeg) σ := by
    have h0 : HasDerivAt (fun s : ℝ => U1 s u) vNeg 0 :=
      hasDerivAt_poincareOneParticle_xBoost m hm g
    have hcomp : HasDerivAt (fun s : ℝ => U1 σ (U1 (s - σ) u)) (U1 σ vNeg) σ := by
      have hlin : HasDerivAt (fun s : ℝ => s - σ) 1 σ := (hasDerivAt_id σ).sub_const σ
      have h0' : HasDerivAt (fun s : ℝ => U1 s u) vNeg (σ - σ) := by
        simpa only [sub_self] using h0
      have h1 : HasDerivAt (fun s : ℝ => U1 (s - σ) u) vNeg σ := by
        have hs := HasDerivAt.scomp (h := fun s : ℝ => s - σ) σ h0' hlin
        change HasDerivAt (fun s : ℝ => U1 (s - σ) u) ((1 : ℝ) • vNeg) σ at hs
        rwa [one_smul] at hs
      exact ((U1 σ).toContinuousLinearMap.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt σ h1
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    dsimp only
    rw [← hU1_mul, add_sub_cancel]
  let α : ℝ → ℂ := fun σ => inner ℂ u (U1 σ u)
  let α' : ℝ → ℂ := fun σ => inner ℂ u (U1 σ vNeg)
  have hα_deriv (σ : ℝ) : HasDerivAt α (α' σ) σ :=
    ((innerSL ℂ u).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt σ (hU1_deriv σ)
  have hα'_eq (σ : ℝ) : α' σ = inner ℂ (U1 (-σ) u) vNeg := by
    dsimp only [α']
    rw [← (U1 (-σ)).inner_map_map u (U1 σ vNeg), ← hU1_mul, neg_add_cancel, hU1_zero]
  have hα'_deriv0 : HasDerivAt α' (inner ℂ (-vNeg) vNeg) 0 := by
    have hfun : α' = fun σ => (starRingEnd ℂ) (inner ℂ vNeg (U1 (-σ) u)) := by
      funext σ
      rw [hα'_eq σ, inner_conj_symm]
    rw [hfun]
    have hneg : HasDerivAt (fun s : ℝ => U1 (-s) u) (-vNeg) 0 := by
      have h0' : HasDerivAt (fun s : ℝ => U1 s u) (U1 0 vNeg) (-0) := by
        simpa only [neg_zero] using hU1_deriv 0
      have h1 := h0'.scomp 0 (hasDerivAt_neg (0 : ℝ))
      change HasDerivAt (fun s : ℝ => U1 (-s) u) ((-1 : ℝ) • U1 0 vNeg) 0 at h1
      rwa [hU1_zero, neg_one_smul] at h1
    have hinner := ((innerSL ℂ vNeg).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 hneg
    have hconj := (Complex.conjCLE.hasFDerivAt).comp_hasDerivAt 0 hinner
    refine hconj.congr_deriv ?_
    change (starRingEnd ℂ) (inner ℂ vNeg (-vNeg)) = inner ℂ (-vNeg) vNeg
    exact inner_conj_symm (-vNeg) vNeg
  have hre_uv0 : (inner ℂ u vNeg).re = 0 := by
    have hconst : HasDerivAt (fun σ : ℝ => (inner ℂ (U1 σ u) (U1 σ u)).re) 0 0 := by
      have heq : (fun σ : ℝ => (inner ℂ (U1 σ u) (U1 σ u)).re) = fun _ => ‖u‖ ^ 2 := by
        funext σ
        change RCLike.re (inner ℂ (U1 σ u) (U1 σ u)) = ‖u‖ ^ 2
        rw [inner_self_eq_norm_sq, (U1 σ).norm_map]
      rw [heq]
      exact hasDerivAt_const 0 (‖u‖ ^ 2)
    have hprod : HasDerivAt (fun σ : ℝ => (inner ℂ (U1 σ u) (U1 σ u)).re)
        (2 * (inner ℂ u vNeg).re) 0 := by
      let : InnerProductSpace ℝ (OneParticleSpace m hm) := InnerProductSpace.complexToReal
      have h1 : HasDerivAt (fun σ : ℝ => inner ℝ (U1 σ u) (U1 σ u))
          (inner ℝ (U1 0 u) (U1 0 vNeg) + inner ℝ (U1 0 vNeg) (U1 0 u)) 0 :=
        (hU1_deriv 0).inner ℝ (hU1_deriv 0)
      refine h1.congr_deriv ?_
      change (inner ℂ (U1 0 u) (U1 0 vNeg)).re + (inner ℂ (U1 0 vNeg) (U1 0 u)).re =
        2 * (inner ℂ u vNeg).re
      rw [hU1_zero, hU1_zero]
      have hsym : (inner ℂ vNeg u).re = (inner ℂ u vNeg).re := inner_re_symm (𝕜 := ℂ) vNeg u
      linarith
    linarith [hconst.unique hprod]
  let φ : ℝ → ℂ := fun t => Complex.exp (α (-2 * Real.pi * t) - ((‖u‖ ^ 2 : ℝ) : ℂ))
  let φ' : ℝ → ℂ := fun t => φ t * (((-2 * Real.pi : ℝ) : ℂ) * α' (-2 * Real.pi * t))
  have hφ_eq (t : ℝ) :
      inner ℂ (wedgeWeylState m hm g)
          (((BorelPVM.stoneGroupB (fockBoostPVM m hm)).U t).toClm (wedgeWeylState m hm g)) =
        φ t :=
    wedgeWeylState_boost_characteristic m hm g t
  have hφ_deriv (t : ℝ) : HasDerivAt φ (φ' t) t := by
    have hlin : HasDerivAt (fun s : ℝ => -2 * Real.pi * s) (-2 * Real.pi) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-2 * Real.pi)
    have hαt : HasDerivAt (fun s : ℝ => α (-2 * Real.pi * s))
        (((-2 * Real.pi : ℝ) : ℂ) * α' (-2 * Real.pi * t)) t := by
      have h := (hα_deriv (-2 * Real.pi * t)).scomp t hlin
      change HasDerivAt (fun s : ℝ => α (-2 * Real.pi * s))
        ((-2 * Real.pi) • α' (-2 * Real.pi * t)) t at h
      rwa [Complex.real_smul] at h
    exact (hαt.sub_const ((‖u‖ ^ 2 : ℝ) : ℂ)).cexp
  have hφ0 : φ 0 = 1 := by
    dsimp only [φ, α]
    rw [mul_zero, hU1_zero, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    change Complex.exp (((‖u‖ : ℂ) ^ 2) - ((‖u‖ : ℂ) ^ 2)) = 1
    rw [sub_self, Complex.exp_zero]
  have hφ'0 : φ' 0 = (-(E : ℂ)) * Complex.I := by
    dsimp only [φ', α']
    rw [hφ0, one_mul, mul_zero, hU1_zero]
    have huv : inner ℂ u vNeg = ((inner ℂ u vNeg).im : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [hre_uv0]
      · simp
    rw [huv]
    have hE_eq : E = 2 * Real.pi * (inner ℂ u vNeg).im := by
      dsimp only [E, vNeg, v, u]
      unfold wedgeCoherentModularEnergy
      rw [inner_neg_right, Complex.neg_im]
      ring
    rw [hE_eq]
    push_cast
    ring
  have hφ'0_re : (φ' 0).re = 0 := by
    rw [hφ'0]
    simp
  have hφ''0 : HasDerivAt φ' ((-(E ^ 2 + 4 * Real.pi ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ)) 0 := by
    have hlin : HasDerivAt (fun s : ℝ => -2 * Real.pi * s) (-2 * Real.pi) 0 := by
      simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul (-2 * Real.pi)
    have hα't : HasDerivAt (fun s : ℝ => α' (-2 * Real.pi * s))
        (((-2 * Real.pi : ℝ) : ℂ) * inner ℂ (-vNeg) vNeg) 0 := by
      have h0' : HasDerivAt α' (inner ℂ (-vNeg) vNeg) (-2 * Real.pi * 0) := by
        simpa only [mul_zero] using hα'_deriv0
      have h := h0'.scomp 0 hlin
      change HasDerivAt (fun s : ℝ => α' (-2 * Real.pi * s))
        ((-2 * Real.pi) • inner ℂ (-vNeg) vNeg) 0 at h
      rwa [Complex.real_smul] at h
    have hprod := (hφ_deriv 0).mul (hα't.const_mul ((-2 * Real.pi : ℝ) : ℂ))
    refine hprod.congr_deriv ?_
    have ha0 : ((-2 * Real.pi : ℝ) : ℂ) * α' (-2 * Real.pi * 0) = φ' 0 := by
      dsimp only [φ']
      rw [hφ0, one_mul]
    have hvv : inner ℂ (-vNeg) vNeg = -((‖v‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [vNeg]
      rw [neg_neg, inner_neg_right, inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    rw [ha0, hφ'0, hφ0, hvv]
    push_cast
    linear_combination (E : ℂ) ^ 2 * Complex.I_sq
  let F : ℝ → ℝ := fun t => 2 - 2 * (φ t).re
  let G : ℝ → ℝ := fun t => -2 * (φ' t).re
  have hF0 : F 0 = 0 := by simp [F, hφ0]
  have hG0 : G 0 = 0 := by simp [G, hφ'0_re]
  have hFG (t : ℝ) : HasDerivAt F (G t) t := by
    have hre : HasDerivAt (fun s : ℝ => (φ s).re) ((φ' t).re) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hφ_deriv t)
    have h := (hasDerivAt_const t (2 : ℝ)).sub (hre.const_mul 2)
    refine h.congr_deriv ?_
    dsimp only [G]
    ring
  have hG_diff : HasDerivAt G (2 * (E ^ 2 + 4 * Real.pi ^ 2 * ‖v‖ ^ 2)) 0 := by
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hφ''0
    have h := hre.const_mul (-2 : ℝ)
    refine h.congr_deriv ?_
    simp only [Complex.reCLM_apply, Complex.neg_re, Complex.ofReal_re]
    ring
  have hF_lim : Tendsto (fun t : ℝ => F t / t ^ 2) (𝓝[≠] 0)
      (𝓝 (E ^ 2 + 4 * Real.pi ^ 2 * ‖v‖ ^ 2)) :=
    second_diff_tendsto_of_deriv_twice hF0 hG0 hFG hG_diff
  have hμ_univ : μ.real Set.univ = 1 := by
    rw [Measure.real, BorelPVM.scalarPVMMeasureB_univ, wedgeWeylState_norm, mul_one,
      ENNReal.toReal_ofReal zero_le_one]
  have hφ_re (t : ℝ) : (φ t).re = ∫ s : ℝ, Real.cos (t * s) ∂μ := by
    rw [← hφ_eq t, BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB, BorelPVM.offDiagOpB_inner,
      BorelPVM.offDiagIntegralB_self]
    have hint_e : Integrable (fun s : ℝ => PhysProof.expFun t s) μ := by
      refine (integrable_const (1 : ℝ)).mono' (by unfold PhysProof.expFun; fun_prop)
        (ae_of_all _ fun s => ?_)
      unfold PhysProof.expFun
      have h : Complex.I * (t : ℂ) * (s : ℂ) = ((t * s : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h, Complex.norm_exp_ofReal_mul_I]
    have hre_int := Complex.reCLM.integral_comp_comm hint_e
    change (∫ s : ℝ, PhysProof.expFun t s ∂μ).re = _
    rw [← Complex.reCLM_apply, ← hre_int]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    change (PhysProof.expFun t s).re = Real.cos (t * s)
    unfold PhysProof.expFun
    have h : Complex.I * (t : ℂ) * (s : ℂ) = ((t * s : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.exp_ofReal_mul_I_re]
  exact lintegral_sq_le_of_cos_diff_tendsto μ hμ_univ (by positivity) hφ_re hF_lim

private theorem generator_toFun_eq_of_group_eq_aux {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {G₁ G₂ : StronglyContUnitaryGroup H} (hG : G₁ = G₂) {x : H}
    (h1 : x ∈ G₁.generator.domain) (h2 : x ∈ G₂.generator.domain) :
    G₁.generator.toFun ⟨x, h1⟩ = G₂.generator.toFun ⟨x, h2⟩ := by
  subst hG; rfl

private theorem wedgeWeylState_clampedLog_tail_bound (m : ℝ) (hm : 0 < m)
    (g : SchwartzSpace4) {R : ℝ} (hR : 0 < R) :
    R * |-(inner ℂ (wedgeWeylState m hm g)
        ((wedgeStandardModularData m hm).D.calculus (clampedLog R)
          (wedgeWeylState m hm g))).re - wedgeCoherentModularEnergy m hm g| ≤
      wedgeCoherentModularEnergy m hm g ^ 2 +
        4 * Real.pi ^ 2 * ‖massShellRestriction m hm (boostDerivTestFn g)‖ ^ 2 := by
  let μ := BorelPVM.scalarPVMMeasureB (fockBoostPVM m hm) (wedgeWeylState m hm g)
  let E := wedgeCoherentModularEnergy m hm g
  obtain ⟨hdom, hint1, hgen_eq⟩ := wedgeWeylState_mem_boostGenerator_domain m hm g
  obtain ⟨hint2, hmom2⟩ := wedgeWeylState_boost_second_moment_le m hm g
  have hE_eq : -E = ∫ s : ℝ, s ∂μ := by
    have hgroup : BorelPVM.stoneGroupB (fockBoostPVM m hm) = fockBoostGroup m hm :=
      stoneGroupB_fockBoostPVM m hm
    have hdomB : wedgeWeylState m hm g ∈
        (BorelPVM.stoneGroupB (fockBoostPVM m hm)).generator.domain := by
      rwa [hgroup]
    have hsq : Integrable (fun t : ℝ => t ^ 2) μ :=
      (BorelPVM.generator_stoneGroupB_domain (fockBoostPVM m hm) (wedgeWeylState m hm g)).mp hdomB
    have hunb : wedgeWeylState m hm g ∈ BorelPVM.unbDomainB (fockBoostPVM m hm) PhysProof.idℂ :=
      (BorelPVM.mem_unbDomainB_idℂ_iff (fockBoostPVM m hm) (wedgeWeylState m hm g)).mpr hsq
    have hgen : (BorelPVM.stoneGroupB (fockBoostPVM m hm)).generator.toFun
        ⟨wedgeWeylState m hm g, hdomB⟩ =
        BorelPVM.unbOpB (fockBoostPVM m hm) PhysProof.idℂ PhysProof.idℂ_measurable
          (wedgeWeylState m hm g) :=
      BorelPVM.generator_stoneGroupB_apply (fockBoostPVM m hm) hdomB hunb
    have hinner : (inner ℂ (wedgeWeylState m hm g)
        ((BorelPVM.stoneGroupB (fockBoostPVM m hm)).generator.toFun
          ⟨wedgeWeylState m hm g, hdomB⟩)).re = ∫ s : ℝ, s ∂μ := by
      rw [hgen, BorelPVM.inner_unbOpB_self (fockBoostPVM m hm) PhysProof.idℂ
        PhysProof.idℂ_measurable hunb]
      change (∫ s : ℝ, (s : ℂ) ∂μ).re = _
      rw [integral_complex_ofReal, Complex.ofReal_re]
    have hgen_fun : (fockBoostGroup m hm).generator.toFun ⟨wedgeWeylState m hm g, hdom⟩ =
        (BorelPVM.stoneGroupB (fockBoostPVM m hm)).generator.toFun
          ⟨wedgeWeylState m hm g, hdomB⟩ :=
      generator_toFun_eq_of_group_eq_aux hgroup.symm hdom hdomB
    dsimp only [E]
    rw [← hgen_eq, hgen_fun, hinner, neg_neg]
  have hcl_eq : (inner ℂ (wedgeWeylState m hm g)
      ((wedgeStandardModularData m hm).D.calculus (clampedLog R)
        (wedgeWeylState m hm g))).re = ∫ s : ℝ, max (-R) (min R s) ∂μ := by
    change (inner ℂ (wedgeWeylState m hm g)
      (BorelPVM.offDiagOpB (fockBoostPVM m hm) (clampedLog R)
        (clampedLog R).continuous.measurable (clampedLog R).norm_coe_le_norm
        (wedgeWeylState m hm g))).re = _
    rw [BorelPVM.offDiagOpB_inner, BorelPVM.offDiagIntegralB_self]
    have hfun : (fun s : ℝ => (clampedLog R s : ℂ)) =
        fun s => ((max (-R) (min R s) : ℝ) : ℂ) := funext fun s => rfl
    rw [hfun, integral_complex_ofReal, Complex.ofReal_re]
  have hint_cl : Integrable (fun s : ℝ => max (-R) (min R s)) μ :=
    (integrable_const R).mono' (by fun_prop) (ae_of_all _ fun s => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
  have hdiff_eq : -(inner ℂ (wedgeWeylState m hm g)
      ((wedgeStandardModularData m hm).D.calculus (clampedLog R)
        (wedgeWeylState m hm g))).re - E =
      ∫ s : ℝ, (s - max (-R) (min R s)) ∂μ := by
    rw [hcl_eq, integral_sub hint1 hint_cl, ← hE_eq]
    ring
  rw [hdiff_eq]
  have hpt (s : ℝ) : R * |s - max (-R) (min R s)| ≤ s ^ 2 := by
    by_cases hhi : R < s
    · rw [min_eq_left hhi.le, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
      nlinarith
    · by_cases hlo : s < -R
      · rw [min_eq_right (by linarith), max_eq_left hlo.le, abs_of_neg (by linarith)]
        nlinarith
      · push Not at hhi hlo
        rw [min_eq_right hhi, max_eq_right hlo, sub_self, abs_zero, mul_zero]
        exact sq_nonneg s
  have h1 : R * |∫ s : ℝ, (s - max (-R) (min R s)) ∂μ| ≤
      R * ∫ s : ℝ, |s - max (-R) (min R s)| ∂μ := by
    refine mul_le_mul_of_nonneg_left ?_ hR.le
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun s : ℝ => s - max (-R) (min R s))
  have h2 : R * ∫ s : ℝ, |s - max (-R) (min R s)| ∂μ ≤ ∫ s : ℝ, s ^ 2 ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono ((hint1.sub hint_cl).norm.const_mul R) hint2 hpt
  exact (h1.trans h2).trans hmom2

private def poincTransAux (v : MinkowskiSpace) : PoincareCover := (v, 1)

private def expVecS_aux (m : ℝ) (hm : 0 < m) (w : OneParticleSpace m hm) : ScalarFockSpace m hm :=
  expVec w

private theorem poincareFockEquiv_wedgeWeylState (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (f : SchwartzSpace4) :
    poincareFockEquiv m hm g (wedgeWeylState m hm (poincareActTestFn g⁻¹ f)) =
      wedgeWeylState m hm f := by
  change poincare m hm g (wedgeWeylState m hm (poincareActTestFn g⁻¹ f)) = wedgeWeylState m hm f
  have h1 : wedgeWeylState m hm (poincareActTestFn g⁻¹ f) =
      Complex.exp ((-(‖massShellRestriction m hm (poincareActTestFn g⁻¹ f)‖ ^ 2 / 2) : ℝ)) •
        expVecS_aux m hm (Complex.I • massShellRestriction m hm (poincareActTestFn g⁻¹ f)) :=
    wedgeWeylState_eq_expVec m hm (poincareActTestFn g⁻¹ f)
  have h2 : wedgeWeylState m hm f =
      Complex.exp ((-(‖massShellRestriction m hm f‖ ^ 2 / 2) : ℝ)) •
        expVecS_aux m hm (Complex.I • massShellRestriction m hm f) :=
    wedgeWeylState_eq_expVec m hm f
  rw [h1, h2, map_smul]
  change Complex.exp
      ((-(‖massShellRestriction m hm (poincareActTestFn g⁻¹ f)‖ ^ 2 / 2) : ℝ)) •
    secondQuantization (OneParticleSpace m hm) (poincareOneParticle m hm g)
      (expVec (Complex.I • massShellRestriction m hm (poincareActTestFn g⁻¹ f))) = _
  have hR : poincareOneParticle m hm g (massShellRestriction m hm (poincareActTestFn g⁻¹ f)) =
      massShellRestriction m hm f := by
    rw [← poincareOneParticle_restriction m hm g⁻¹ f]
    change (poincareOneParticle m hm g).comp (poincareOneParticle m hm g⁻¹)
      (massShellRestriction m hm f) = _
    rw [← poincareOneParticle_mul, mul_inv_cancel, poincareOneParticle_one]
    rfl
  have hnorm : ‖massShellRestriction m hm (poincareActTestFn g⁻¹ f)‖ =
      ‖massShellRestriction m hm f‖ := by
    rw [← poincareOneParticle_restriction m hm g⁻¹ f, (poincareOneParticle m hm g⁻¹).norm_map]
  rw [secondQuantization_expVec, map_smul, hR, hnorm]
  rfl

private theorem arakiRelativeEntropy_poincareWedge_eq_zero (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (f : SchwartzSpace4) :
    arakiRelativeEntropy (poincareWedgeCutRelativeData m hm g f) =
      arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm 0 (poincareActTestFn g⁻¹ f)) := by
  let V := poincareFockEquiv m hm g
  let S0 := conjRelativeData V (shiftedWedgeCutRelativeData m hm 0 (poincareActTestFn g⁻¹ f))
  have hM : (poincareWedgeCutRelativeData m hm g f).M = S0.M := by
    change poincareWedgeVN m hm g = conjVonNeumannAlgebra V (shiftedWedgeVN m hm 0)
    rw [shiftedWedgeVN, shiftedRindlerWedge_zero, ← wedgeVN, poincareWedgeVN_eq_conj m hm g]
  have hphi : (poincareWedgeCutRelativeData m hm g f).phi = S0.phi :=
    (secondQuantization_vacuum _ _).symm
  have hpsi : (poincareWedgeCutRelativeData m hm g f).psi = S0.psi :=
    (poincareFockEquiv_wedgeWeylState m hm g f).symm
  rw [arakiRelativeEntropy_eq_of_same_data hM hphi hpsi, arakiRelativeEntropy_conjRelativeData]

private theorem arakiRelativeEntropy_shiftedWedge_eq_zero (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) :
    arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v f) =
      arakiRelativeEntropy
        (shiftedWedgeCutRelativeData m hm 0 (poincareActTestFn (poincTransAux (-v)) f)) := by
  let g : PoincareCover := poincTransAux v
  have hginv : g⁻¹ = poincTransAux (-v) := by
    apply inv_eq_of_mul_eq_one_right
    apply Prod.ext
    · change v + lorentzAction (sl2c_to_lorentz (1 : SL2C)) (-v) = 0
      rw [map_one, lorentzAction, RestrictedLorentzGroup.one_val, Matrix.one_mulVec, add_neg_cancel]
    · exact mul_one (1 : SL2C)
  have hM : (shiftedWedgeCutRelativeData m hm v f).M =
      (poincareWedgeCutRelativeData m hm g f).M := by
    change shiftedWedgeVN m hm v = poincareWedgeVN m hm g
    rw [shiftedWedgeVN, poincareWedgeVN, shiftedRindlerWedge_eq_poincareAct]
    rfl
  rw [arakiRelativeEntropy_eq_of_same_data hM rfl rfl,
    arakiRelativeEntropy_poincareWedge_eq_zero m hm g f, hginv]

set_option backward.isDefEq.respectTransparency false in
private theorem antiunitary_A_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (Θ : AntiunitaryInvolution H)
    (S₁ S₂ : RelativeCyclicSeparatingData H)
    (hM : (S₂.M : Set (H →L[ℂ] H)) = antiunitaryConj Θ '' (S₁.M : Set (H →L[ℂ] H)))
    (hphi : S₂.phi = Θ.toFun S₁.phi)
    (hpsi : S₂.psi = Θ.toFun S₁.psi) :
    S₂.A = antiunitaryConj Θ S₁.A := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let : S₁.graph.HasOrthogonalProjection := S₁.graph_hasProjection
  let : S₂.graph.HasOrthogonalProjection := S₂.graph_hasProjection
  have hgraph_iff (x y : H) :
      HilbertPair.pair x y ∈ S₂.graph ↔
        HilbertPair.pair (Θ.toFun x) (Θ.toFun y) ∈ S₁.graph := by
    rw [S₂.graph_iff_closure, S₁.graph_iff_closure]
    let T : H × H ≃ₜ H × H :=
      { toFun := fun p => (Θ.toFun p.1, Θ.toFun p.2)
        invFun := fun p => (Θ.toFun p.1, Θ.toFun p.2)
        left_inv := fun ⟨a, b⟩ => Prod.ext (Θ.involution a) (Θ.involution b)
        right_inv := fun ⟨a, b⟩ => Prod.ext (Θ.involution a) (Θ.involution b)
        continuous_toFun :=
          (Θ.continuous.comp continuous_fst).prodMk (Θ.continuous.comp continuous_snd)
        continuous_invFun :=
          (Θ.continuous.comp continuous_fst).prodMk (Θ.continuous.comp continuous_snd) }
    let Core₁ := {p : H × H | ∃ b : H →L[ℂ] H, b ∈ S₁.M ∧ p = (b S₁.psi, (star b) S₁.phi)}
    let Core₂ := {p : H × H | ∃ a : H →L[ℂ] H, a ∈ S₂.M ∧ p = (a S₂.psi, (star a) S₂.phi)}
    have hcore : Core₂ = T '' Core₁ := by
      ext ⟨x', y'⟩
      constructor
      · rintro ⟨a, ha, hxy⟩
        have ha' : a ∈ antiunitaryConj Θ '' (S₁.M : Set (H →L[ℂ] H)) := hM ▸ ha
        rcases ha' with ⟨b, hb, rfl⟩
        refine ⟨(b S₁.psi, (star b) S₁.phi), ⟨b, hb, rfl⟩, ?_⟩
        apply Prod.ext
        · change Θ.toFun (b S₁.psi) = x'
          have hx : x' = antiunitaryConj Θ b S₂.psi := congrArg Prod.fst hxy
          rw [hx, hpsi, antiunitaryConj_apply, Θ.involution]
        · change Θ.toFun ((star b) S₁.phi) = y'
          have hy : y' = (star (antiunitaryConj Θ b)) S₂.phi := congrArg Prod.snd hxy
          rw [hy, hphi, ← antiunitaryConj_star, antiunitaryConj_apply, Θ.involution]
      · rintro ⟨_, ⟨b, hb, rfl⟩, hxy⟩
        have ha : antiunitaryConj Θ b ∈ S₂.M := by
          change antiunitaryConj Θ b ∈ (S₂.M : Set (H →L[ℂ] H))
          rw [hM]
          exact ⟨b, hb, rfl⟩
        refine ⟨antiunitaryConj Θ b, ha, ?_⟩
        apply Prod.ext
        · change x' = antiunitaryConj Θ b S₂.psi
          have hx : Θ.toFun (b S₁.psi) = x' := congrArg Prod.fst hxy
          rw [← hx, hpsi, antiunitaryConj_apply, Θ.involution]
        · change y' = (star (antiunitaryConj Θ b)) S₂.phi
          have hy : Θ.toFun ((star b) S₁.phi) = y' := congrArg Prod.snd hxy
          rw [← hy, hphi, ← antiunitaryConj_star, antiunitaryConj_apply, Θ.involution]
    change (x, y) ∈ closure Core₂ ↔ (Θ.toFun x, Θ.toFun y) ∈ closure Core₁
    rw [hcore, ← T.image_closure]
    constructor
    · rintro ⟨⟨a, b⟩, hab, hxy⟩
      have hx : Θ.toFun a = x := congrArg Prod.fst hxy
      have hy : Θ.toFun b = y := congrArg Prod.snd hxy
      rw [← hx, ← hy, Θ.involution, Θ.involution]
      exact hab
    · intro h
      exact ⟨(Θ.toFun x, Θ.toFun y), h, Prod.ext (Θ.involution x) (Θ.involution y)⟩
  apply ContinuousLinearMap.ext
  intro x
  let ax : H := Θ.toFun (S₁.A (Θ.toFun x))
  let cx : H := Θ.toFun (S₁.blockC (Θ.toFun x))
  have hmem : HilbertPair.pair ax cx ∈ S₂.graph := by
    rw [hgraph_iff]
    dsimp only [ax, cx]
    rw [Θ.involution, Θ.involution]
    have hp := Submodule.starProjection_apply_mem S₁.graph (HilbertPair.pair (Θ.toFun x) 0)
    rw [S₁.projection_inl] at hp
    exact hp
  have horth : HilbertPair.pair (x - ax) (-cx) ∈ S₂.graphᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro ⟨x', y'⟩ hp
    have hp' : HilbertPair.pair (Θ.toFun x') (Θ.toFun y') ∈ S₁.graph := (hgraph_iff x' y').mp hp
    have hsub := Submodule.sub_starProjection_mem_orthogonal (K := S₁.graph)
      (HilbertPair.pair (Θ.toFun x) 0)
    rw [S₁.projection_inl] at hsub
    have h0 := (Submodule.mem_orthogonal S₁.graph _).mp hsub _ hp'
    change inner ℝ (Θ.toFun x') (Θ.toFun x - S₁.A (Θ.toFun x)) +
      inner ℝ (Θ.toFun y') (0 - S₁.blockC (Θ.toFun x)) = 0 at h0
    change inner ℝ x' (x - ax) + inner ℝ y' (-cx) = 0
    have h1 : inner ℝ x' (x - ax) = inner ℝ (Θ.toFun x') (Θ.toFun x - S₁.A (Θ.toFun x)) := by
      have hxa : Θ.toFun (x - ax) = Θ.toFun x - S₁.A (Θ.toFun x) := by
        change (antiunitaryEquiv Θ) (x - ax) = _
        rw [map_sub]
        dsimp only [ax]
        change Θ.toFun x - Θ.toFun (Θ.toFun (S₁.A (Θ.toFun x))) = _
        rw [Θ.involution]
      have ha := Θ.antiunitary x' (x - ax)
      rw [hxa] at ha
      have hs1 : (inner ℂ (x - ax) x').re = (inner ℂ x' (x - ax)).re :=
        inner_re_symm (𝕜 := ℂ) (x - ax) x'
      have hs2 : (inner ℂ (Θ.toFun x') (Θ.toFun x - S₁.A (Θ.toFun x))).re =
          (inner ℂ (x - ax) x').re := congrArg Complex.re ha
      change (inner ℂ x' (x - ax)).re = (inner ℂ (Θ.toFun x') (Θ.toFun x - S₁.A (Θ.toFun x))).re
      rw [hs2, hs1]
    have h2 : inner ℝ y' (-cx) = inner ℝ (Θ.toFun y') (0 - S₁.blockC (Θ.toFun x)) := by
      have hcy : Θ.toFun (-cx) = 0 - S₁.blockC (Θ.toFun x) := by
        change (antiunitaryEquiv Θ) (-cx) = _
        rw [map_neg]
        dsimp only [cx]
        change -Θ.toFun (Θ.toFun (S₁.blockC (Θ.toFun x))) = _
        rw [Θ.involution, zero_sub]
      have ha := Θ.antiunitary y' (-cx)
      rw [hcy] at ha
      have hs1 : (inner ℂ (-cx) y').re = (inner ℂ y' (-cx)).re :=
        inner_re_symm (𝕜 := ℂ) (-cx) y'
      have hs2 : (inner ℂ (Θ.toFun y') (0 - S₁.blockC (Θ.toFun x))).re =
          (inner ℂ (-cx) y').re := congrArg Complex.re ha
      change (inner ℂ y' (-cx)).re = (inner ℂ (Θ.toFun y') (0 - S₁.blockC (Θ.toFun x))).re
      rw [hs2, hs1]
    rw [h1, h2]
    exact h0
  have hsplit : HilbertPair.pair x 0 =
      HilbertPair.pair ax cx + HilbertPair.pair (x - ax) (-cx) := by
    apply WithLp.ofLp_injective 2
    ext1
    · change x = ax + (x - ax); abel
    · change (0 : H) = cx + -cx; simp
  have hproj : S₂.graph.starProjection (HilbertPair.pair x 0) = HilbertPair.pair ax cx := by
    rw [hsplit, map_add, S₂.graph.starProjection_eq_self_iff.mpr hmem,
      S₂.graph.starProjection_apply_eq_zero_iff.mpr horth, add_zero]
  exact congrArg (WithLp.fstL 2 ℝ H H) hproj

private theorem arakiRelativeEntropy_antiunitary_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (Θ : AntiunitaryInvolution H)
    (S₁ S₂ : RelativeCyclicSeparatingData H)
    (hM : (S₂.M : Set (H →L[ℂ] H)) = antiunitaryConj Θ '' (S₁.M : Set (H →L[ℂ] H)))
    (hphi : S₂.phi = Θ.toFun S₁.phi)
    (hpsi : S₂.psi = Θ.toFun S₁.psi) :
    arakiRelativeEntropy S₂ = arakiRelativeEntropy S₁ := by
  have hA : S₂.A = antiunitaryConj Θ S₁.A := antiunitary_A_eq Θ S₁ S₂ hM hphi hpsi
  have hreal : ∀ g : C(UnitInterval, ℝ),
      S₂.intervalCalculus (realToComplexUnitMap g) =
        antiunitaryConj Θ (S₁.intervalCalculus (realToComplexUnitMap g)) := by
    have hcl : IsClosed {g : C(UnitInterval, ℝ) |
        S₂.intervalCalculus (realToComplexUnitMap g) =
          antiunitaryConj Θ (S₁.intervalCalculus (realToComplexUnitMap g))} :=
      isClosed_eq (S₂.intervalCalculus_continuous.comp realToComplexUnitMap_continuous)
        ((antiunitaryConj_continuous Θ).comp
          (S₁.intervalCalculus_continuous.comp realToComplexUnitMap_continuous))
    intro g
    induction g using ContinuousMap.induction_on_of_compact with
    | const c =>
      have hconst : realToComplexUnitMap (ContinuousMap.const _ c) =
          (c : ℂ) • (1 : C(UnitInterval, ℂ)) := by ext t; simp [realToComplexUnitMap]
      rw [hconst, map_smul, map_one, map_smul, map_one]
      ext x
      rw [antiunitaryConj_apply]
      change (c : ℂ) • x = (antiunitaryEquiv Θ) ((c : ℂ) • Θ.toFun x)
      rw [map_smulₛₗ, Complex.conj_ofReal]
      change (c : ℂ) • x = (c : ℂ) • Θ.toFun (Θ.toFun x)
      rw [Θ.involution]
    | id =>
      have hid : realToComplexUnitMap (ContinuousMap.restrict UnitInterval (ContinuousMap.id ℝ)) =
          intervalCoordinate := by ext t; rfl
      rw [hid, S₂.intervalCalculus_coordinate, S₁.intervalCalculus_coordinate, hA]
    | star_id =>
      simp only [star_trivial]
      have hid : realToComplexUnitMap (ContinuousMap.restrict UnitInterval (ContinuousMap.id ℝ)) =
          intervalCoordinate := by ext t; rfl
      rw [hid, S₂.intervalCalculus_coordinate, S₁.intervalCalculus_coordinate, hA]
    | add g₁ g₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, h₁, h₂]
      ext x
      simp only [_root_.add_apply, antiunitaryConj_apply]
      exact ((antiunitaryEquiv Θ).map_add _ _).symm
    | mul g₁ g₂ h₁ h₂ =>
      rw [map_mul, map_mul, map_mul, h₁, h₂, antiunitaryConj_mul]
    | frequently g hg =>
      have hmem : g ∈ closure {f : C(UnitInterval, ℝ) |
          S₂.intervalCalculus (realToComplexUnitMap f) =
            antiunitaryConj Θ (S₁.intervalCalculus (realToComplexUnitMap f))} :=
        mem_closure_of_frequently_of_tendsto hg tendsto_id
      rwa [hcl.closure_eq] at hmem
  have hD_real (M : ℕ) :
      S₂.D.calculus (arakiCutoff M) = antiunitaryConj Θ (S₁.D.calculus (arakiCutoff M)) := by
    let gM : C(UnitInterval, ℝ) :=
      ⟨fun r => (weightedPullback (arakiCutoff M) r).re,
        Complex.continuous_re.comp (weightedPullback (arakiCutoff M)).continuous⟩
    have hgM : weightedPullback (arakiCutoff M) = realToComplexUnitMap gM := by
      ext r
      change weightedPullback (arakiCutoff M) r = ((weightedPullback (arakiCutoff M) r).re : ℂ)
      rw [weightedPullback_apply, arakiCutoff_apply]
      have hw : intervalWeight r = ((r.val * (1 - r.val) : ℝ) : ℂ) := by
        simp only [intervalWeight, _root_.mul_apply, _root_.sub_apply, _root_.one_apply,
          intervalCoordinate, ContinuousMap.coe_mk]
        push_cast; ring
      rw [hw, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hK2 : S₂.K = antiunitaryConj Θ S₁.K := by
      have hw : intervalWeight = realToComplexUnitMap
          ⟨fun r => r.val * (1 - r.val), by fun_prop⟩ := by
        ext r
        change (r.val : ℂ) * (1 - (r.val : ℂ)) = ((r.val * (1 - r.val) : ℝ) : ℂ)
        push_cast; ring
      rw [← S₂.intervalCalculus_weight, ← S₁.intervalCalculus_weight, hw, hreal]
    apply S₂.ext_of_mul_K
    change S₂.logCalculusOp (arakiCutoff M) * S₂.K =
      antiunitaryConj Θ (S₁.D.calculus (arakiCutoff M)) * S₂.K
    rw [S₂.logCalculusOp_mul_K, hK2, ← antiunitaryConj_mul]
    change S₂.intervalCalculus (weightedPullback (arakiCutoff M)) =
      antiunitaryConj Θ (S₁.logCalculusOp (arakiCutoff M) * S₁.K)
    rw [S₁.logCalculusOp_mul_K, hgM, hreal gM, ← hgM]
    rfl
  unfold arakiRelativeEntropy
  refine iSup_congr fun M => congrArg ENNReal.ofReal ?_
  unfold arakiApprox
  rw [hD_real M, hpsi, antiunitaryConj_apply, Θ.involution]
  have ha := Θ.antiunitary S₁.psi (S₁.D.calculus (arakiCutoff M) S₁.psi)
  rw [ha]
  exact inner_re_symm (𝕜 := ℂ) (S₁.D.calculus (arakiCutoff M) S₁.psi) S₁.psi

private theorem wedgeFockConj_wedgeWeylState (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    (wedgeFockConj m hm).toFun (wedgeWeylState m hm f) =
      wedgeWeylState m hm
        (-(PauliJordan.reflect (poincareActTestFn ((0, xRotPi) : PoincareCover) f))) := by
  change FockAntiunitary.lift (OneParticleSpace m hm) (wedgeOneParticleConj m hm)
      (((segalUnitaryGroup (massShellRestriction m hm f)).U 1).toClm
        (vacuum (OneParticleSpace m hm))) =
    ((segalUnitaryGroup (massShellRestriction m hm
      (-(PauliJordan.reflect (poincareActTestFn ((0, xRotPi) : PoincareCover) f))))).U 1).toClm
      (vacuum (OneParticleSpace m hm))
  rw [lift_segalUnitaryGroup, FockAntiunitary.lift_vacuum, wedgeOneParticleConj_restriction,
    massShellRestriction_neg, segalUnitaryGroup_neg_vec]

private theorem arakiRelativeEntropy_shiftedLeftWedge_eq_right (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) :
    arakiRelativeEntropy (shiftedLeftWedgeCutRelativeData m hm v f) =
      arakiRelativeEntropy
        (shiftedWedgeCutRelativeData m hm 0
          (-(PauliJordan.reflect
            (poincareActTestFn ((0, xRotPi) : PoincareCover)
              (poincareActTestFn ((-v, 1) : PoincareCover) f))))) := by
  let g : PoincareCover := (v, 1)
  have hginv : g⁻¹ = ((-v, 1) : PoincareCover) := by
    apply inv_eq_of_mul_eq_one_right
    apply Prod.ext
    · change v + lorentzAction (sl2c_to_lorentz (1 : SL2C)) (-v) = 0
      rw [map_one, lorentzAction, RestrictedLorentzGroup.one_val, Matrix.one_mulVec, add_neg_cancel]
    · exact mul_one (1 : SL2C)
  let f₀ : SchwartzSpace4 := poincareActTestFn ((-v, 1) : PoincareCover) f
  let V := poincareFockEquiv m hm g
  let S0 := conjRelativeData V (shiftedLeftWedgeCutRelativeData m hm 0 f₀)
  have hM0 : (shiftedLeftWedgeCutRelativeData m hm v f).M = S0.M := by
    change shiftedLeftWedgeVN m hm v = conjVonNeumannAlgebra V (shiftedLeftWedgeVN m hm 0)
    have h0L : shiftedLeftRindlerWedge 0 = leftRindlerWedge := by
      ext x; simp [shiftedLeftRindlerWedge, leftRindlerWedge]
    rw [shiftedLeftWedgeVN_eq_conj m hm v, shiftedLeftWedgeVN, h0L, ← leftWedgeVN]
  have hphi0 : (shiftedLeftWedgeCutRelativeData m hm v f).phi = S0.phi :=
    (secondQuantization_vacuum _ _).symm
  have hpsi0 : (shiftedLeftWedgeCutRelativeData m hm v f).psi = S0.psi := by
    change wedgeWeylState m hm f = V (wedgeWeylState m hm f₀)
    dsimp only [f₀, V]
    rw [← hginv, poincareFockEquiv_wedgeWeylState m hm g f]
  rw [arakiRelativeEntropy_eq_of_same_data hM0 hphi0 hpsi0, arakiRelativeEntropy_conjRelativeData]
  let fRefl : SchwartzSpace4 :=
    -(PauliJordan.reflect (poincareActTestFn ((0, xRotPi) : PoincareCover) f₀))
  have hM1 : ((shiftedLeftWedgeCutRelativeData m hm 0 f₀).M : Set _) =
      antiunitaryConj (wedgeFockConj m hm) ''
        ((shiftedWedgeCutRelativeData m hm 0 fRefl).M : Set _) := by
    have h0L : shiftedLeftRindlerWedge 0 = leftRindlerWedge := by
      ext x; simp [shiftedLeftRindlerWedge, leftRindlerWedge]
    change (shiftedLeftWedgeVN m hm 0 : Set _) =
      antiunitaryConj (wedgeFockConj m hm) '' (shiftedWedgeVN m hm 0 : Set _)
    rw [shiftedLeftWedgeVN, h0L, ← leftWedgeVN, shiftedWedgeVN, shiftedRindlerWedge_zero, ← wedgeVN,
      wedgeFockConj_wedgeVN m hm]
  have hphi1 : (shiftedLeftWedgeCutRelativeData m hm 0 f₀).phi =
      (wedgeFockConj m hm).toFun (shiftedWedgeCutRelativeData m hm 0 fRefl).phi :=
    (wedgeFockConj_vacuum m hm).symm
  have hpsi1 : (shiftedLeftWedgeCutRelativeData m hm 0 f₀).psi =
      (wedgeFockConj m hm).toFun (shiftedWedgeCutRelativeData m hm 0 fRefl).psi := by
    have hw := wedgeFockConj_wedgeWeylState m hm f₀
    have hinv := congrArg (wedgeFockConj m hm).toFun hw
    rw [(wedgeFockConj m hm).involution] at hinv
    exact hinv
  exact arakiRelativeEntropy_antiunitary_eq (wedgeFockConj m hm)
    (shiftedWedgeCutRelativeData m hm 0 fRefl)
    (shiftedLeftWedgeCutRelativeData m hm 0 f₀) hM1 hphi1 hpsi1

private theorem arakiRelativeEntropy_shiftedWedgeCut_eq_zero_of_left (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4)
    (hfLv : Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' shiftedLeftRindlerWedge v) :
    arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v f) = 0 := by
  rw [arakiRelativeEntropy_shiftedWedge_eq_zero m hm v f]
  let f₀ : SchwartzSpace4 := poincareActTestFn (poincTransAux (-v)) f
  have hfL0 : Function.support (f₀ : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' leftRindlerWedge := by
    intro x hx
    rw [Function.mem_support] at hx
    have hval : f₀ x = f (x + WithLp.toLp 2 v) := by
      dsimp only [f₀]
      rw [poincareActTestFn_eq_inverse]
      congr 1
      apply WithLp.ofLp_injective 2
      change ((sl2c_to_lorentz (1 : SL2C))⁻¹).val.mulVec (WithLp.ofLp x - (-v)) =
        WithLp.ofLp x + v
      rw [map_one, inv_one, RestrictedLorentzGroup.one_val, Matrix.one_mulVec, sub_neg_eq_add]
    rw [hval] at hx
    have hmem := hfLv hx
    change |(x + WithLp.toLp 2 v) 0 - v 0| < -((x + WithLp.toLp 2 v) 1 - v 1) at hmem
    change |x 0| < -x 1
    have h0 : (x + WithLp.toLp 2 v) 0 - v 0 = x 0 := by
      change x 0 + v 0 - v 0 = x 0; ring
    have h1 : (x + WithLp.toLp 2 v) 1 - v 1 = x 1 := by
      change x 1 + v 1 - v 1 = x 1; ring
    rwa [h0, h1] at hmem
  have h00 : Function.support ((0 : SchwartzSpace4) : Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' rightRindlerWedge := by
    intro x hx; exact False.elim (hx rfl)
  have hsp := (split_wedge_cut_properties m hm 0 f₀ h00 hfL0).2
  rw [zero_add] at hsp
  rw [hsp]
  have hE0 : wedgeCoherentModularEnergy m hm 0 = 0 := by
    unfold wedgeCoherentModularEnergy
    rw [map_zero, massShellRestriction_zero, inner_zero_left, Complex.zero_im, mul_zero]
  rw [hE0, ENNReal.ofReal_zero]

end RouteASpectralReductions

section RouteACauchyRealization

open FourierTransform LineDeriv
open scoped ContDiff

private def invTwoOmega (m : ℝ) (hm : 0 < m) (p : Momentum) : ℝ :=
  1 / (2 * onShellEnergy m hm p)

private theorem invTwoOnShellEnergy_hasTemperateGrowth (m : ℝ) (hm : 0 < m) :
    Function.HasTemperateGrowth (invTwoOmega m hm) := by
  unfold invTwoOmega
  suffices heq : (fun p : Momentum => 1 / (2 * onShellEnergy m hm p)) =
      fun p : Momentum =>
        (1 / (2 * m)) *
          ((fun x : Momentum => (1 + ‖x‖ ^ 2) ^ ((-1 / 2 : ℝ))) (m⁻¹ • p)) by
    rw [heq]
    have hpow : Function.HasTemperateGrowth
        (fun x : Momentum => (1 + ‖x‖ ^ 2) ^ ((-1 / 2 : ℝ))) :=
      Function.hasTemperateGrowth_one_add_norm_sq_rpow Momentum (-1 / 2 : ℝ)
    have hlin : Function.HasTemperateGrowth (fun p : Momentum => m⁻¹ • p) :=
      (m⁻¹ • ContinuousLinearMap.id ℝ Momentum).hasTemperateGrowth
    have htg : Function.HasTemperateGrowth
        ((fun x : Momentum => (1 + ‖x‖ ^ 2) ^ ((-1 / 2 : ℝ))) ∘
          (fun p : Momentum => m⁻¹ • p)) :=
      hpow.comp hlin
    exact (Function.HasTemperateGrowth.const (1 / (2 * m))).mul htg
  funext p
  have h1 : 0 < 1 + (m⁻¹ * ‖p‖) ^ 2 := by positivity
  have hsq : ‖p‖ ^ 2 + m ^ 2 = m ^ 2 * (1 + (m⁻¹ * ‖p‖) ^ 2) := by
    rw [mul_pow, inv_pow]
    field_simp
    ring
  have hω : onShellEnergy m hm p = m * (1 + (m⁻¹ * ‖p‖) ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [onShellEnergy, hsq, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ m ^ 2),
      Real.sqrt_sq hm.le, Real.sqrt_eq_rpow]
  have hnorm : ‖m⁻¹ • p‖ = m⁻¹ * ‖p‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le)]
  dsimp only
  rw [hnorm, hω, show (-1 / 2 : ℝ) = -((1 : ℝ) / 2) by ring, Real.rpow_neg h1.le]
  have hr : (1 + (m⁻¹ * ‖p‖) ^ 2) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h1 _).ne'
  field_simp [hm.ne', hr]

private def tensorSchwartz (a : SchwartzMap ℝ ℂ) (g : SchwartzMap Momentum ℂ) :
    SchwartzMap (ℝ × Momentum) ℂ where
  toFun z := a z.1 * g z.2
  smooth' := ((a.smooth _).comp contDiff_fst).mul ((g.smooth _).comp contDiff_snd)
  decay' k n := by
    refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
      (SchwartzMap.seminorm ℝ k i a * SchwartzMap.seminorm ℝ 0 (n - i) g +
        SchwartzMap.seminorm ℝ 0 i a * SchwartzMap.seminorm ℝ k (n - i) g), fun z => ?_⟩
    have hf1 : ContDiff ℝ ∞ (fun w : ℝ × Momentum => a w.1) := (a.smooth _).comp contDiff_fst
    have hf2 : ContDiff ℝ ∞ (fun w : ℝ × Momentum => g w.2) := (g.smooth _).comp contDiff_snd
    have hmul := norm_iteratedFDeriv_mul_le hf1 hf2 z (n := n) (by simp)
    have hD1 (i : ℕ) :
        ‖iteratedFDeriv ℝ i (fun w : ℝ × Momentum => a w.1) z‖ ≤ ‖iteratedFDeriv ℝ i a z.1‖ := by
      let L := ContinuousLinearMap.fst ℝ ℝ Momentum
      have heq : (fun w : ℝ × Momentum => a w.1) = (a : ℝ → ℂ) ∘ L := rfl
      rw [heq, L.iteratedFDeriv_comp_right (a.smooth _) z
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl i)]
      have hle := (iteratedFDeriv ℝ i a z.1).norm_compContinuousLinearMap_le (fun _ => L)
      have hL : ‖L‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound L zero_le_one fun w => by
          rw [one_mul]
          exact le_max_left ‖w.1‖ ‖w.2‖
      have hprod : (∏ _ : Fin i, ‖L‖) ≤ 1 := by
        calc (∏ _ : Fin i, ‖L‖) = ‖L‖ ^ i := by simp
          _ ≤ 1 ^ i := pow_le_pow_left₀ (norm_nonneg _) hL i
          _ = 1 := one_pow i
      exact hle.trans (mul_le_of_le_one_right (norm_nonneg _) hprod)
    have hD2 (j : ℕ) :
        ‖iteratedFDeriv ℝ j (fun w : ℝ × Momentum => g w.2) z‖ ≤ ‖iteratedFDeriv ℝ j g z.2‖ := by
      let L := ContinuousLinearMap.snd ℝ ℝ Momentum
      have heq : (fun w : ℝ × Momentum => g w.2) = (g : Momentum → ℂ) ∘ L := rfl
      rw [heq, L.iteratedFDeriv_comp_right (g.smooth _) z
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)]
      have hle := (iteratedFDeriv ℝ j g z.2).norm_compContinuousLinearMap_le (fun _ => L)
      have hL : ‖L‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound L zero_le_one fun w => by
          rw [one_mul]
          exact le_max_right ‖w.1‖ ‖w.2‖
      have hprod : (∏ _ : Fin j, ‖L‖) ≤ 1 := by
        calc (∏ _ : Fin j, ‖L‖) = ‖L‖ ^ j := by simp
          _ ≤ 1 ^ j := pow_le_pow_left₀ (norm_nonneg _) hL j
          _ = 1 := one_pow j
      exact hle.trans (mul_le_of_le_one_right (norm_nonneg _) hprod)
    have hzk : ‖z‖ ^ k ≤ ‖z.1‖ ^ k + ‖z.2‖ ^ k := by
      rw [Prod.norm_def]
      rcases le_total ‖z.1‖ ‖z.2‖ with h | h
      · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg z.1) k]
      · rw [max_eq_left h]; linarith [pow_nonneg (norm_nonneg z.2) k]
    calc ‖z‖ ^ k * ‖iteratedFDeriv ℝ n (fun w : ℝ × Momentum => a w.1 * g w.2) z‖
        ≤ ‖z‖ ^ k * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun w : ℝ × Momentum => a w.1) z‖ *
            ‖iteratedFDeriv ℝ (n - i) (fun w : ℝ × Momentum => g w.2) z‖ :=
          mul_le_mul_of_nonneg_left hmul (pow_nonneg (norm_nonneg z) k)
      _ = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            (‖z‖ ^ k * (‖iteratedFDeriv ℝ i (fun w : ℝ × Momentum => a w.1) z‖ *
              ‖iteratedFDeriv ℝ (n - i) (fun w : ℝ × Momentum => g w.2) z‖)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_; ring
      _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            (SchwartzMap.seminorm ℝ k i a * SchwartzMap.seminorm ℝ 0 (n - i) g +
              SchwartzMap.seminorm ℝ 0 i a * SchwartzMap.seminorm ℝ k (n - i) g) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have h12 : ‖iteratedFDeriv ℝ i (fun w : ℝ × Momentum => a w.1) z‖ *
              ‖iteratedFDeriv ℝ (n - i) (fun w : ℝ × Momentum => g w.2) z‖ ≤
              ‖iteratedFDeriv ℝ i a z.1‖ * ‖iteratedFDeriv ℝ (n - i) g z.2‖ :=
            mul_le_mul (hD1 i) (hD2 (n - i)) (norm_nonneg _) (norm_nonneg _)
          have hstep1 : ‖z‖ ^ k * (‖iteratedFDeriv ℝ i (fun w : ℝ × Momentum => a w.1) z‖ *
              ‖iteratedFDeriv ℝ (n - i) (fun w : ℝ × Momentum => g w.2) z‖) ≤
              (‖z.1‖ ^ k + ‖z.2‖ ^ k) *
                (‖iteratedFDeriv ℝ i a z.1‖ * ‖iteratedFDeriv ℝ (n - i) g z.2‖) :=
            mul_le_mul hzk h12 (by positivity) (by positivity)
          have ha_k := SchwartzMap.le_seminorm ℝ k i a z.1
          have ha_0 : ‖iteratedFDeriv ℝ i a z.1‖ ≤ SchwartzMap.seminorm ℝ 0 i a := by
            simpa only [pow_zero, one_mul] using SchwartzMap.le_seminorm ℝ 0 i a z.1
          have hg_k := SchwartzMap.le_seminorm ℝ k (n - i) g z.2
          have hg_0 : ‖iteratedFDeriv ℝ (n - i) g z.2‖ ≤ SchwartzMap.seminorm ℝ 0 (n - i) g := by
            simpa only [pow_zero, one_mul] using SchwartzMap.le_seminorm ℝ 0 (n - i) g z.2
          have hterm1 : (‖z.1‖ ^ k * ‖iteratedFDeriv ℝ i a z.1‖) *
              ‖iteratedFDeriv ℝ (n - i) g z.2‖ ≤
              SchwartzMap.seminorm ℝ k i a * SchwartzMap.seminorm ℝ 0 (n - i) g :=
            mul_le_mul ha_k hg_0 (norm_nonneg _) (apply_nonneg _ _)
          have hterm2 : ‖iteratedFDeriv ℝ i a z.1‖ *
              (‖z.2‖ ^ k * ‖iteratedFDeriv ℝ (n - i) g z.2‖) ≤
              SchwartzMap.seminorm ℝ 0 i a * SchwartzMap.seminorm ℝ k (n - i) g :=
            mul_le_mul ha_0 hg_k (by positivity) (apply_nonneg _ _)
          linarith

private theorem tensorSchwartz_apply (a : SchwartzMap ℝ ℂ) (g : SchwartzMap Momentum ℂ)
    (z : ℝ × Momentum) : tensorSchwartz a g z = a z.1 * g z.2 := rfl

private def massShellShear (m : ℝ) (hm : 0 < m) (z : ℝ × Momentum) : ℝ × Momentum :=
  (z.1 - onShellEnergy m hm z.2, z.2)

private theorem massShellShear_hasTemperateGrowth (m : ℝ) (hm : 0 < m) :
    Function.HasTemperateGrowth (massShellShear m hm) := by
  have h1 : Function.HasTemperateGrowth (fun z : ℝ × Momentum => z.1 - onShellEnergy m hm z.2) :=
    (ContinuousLinearMap.fst ℝ ℝ Momentum).hasTemperateGrowth.sub
      ((onShellEnergy_hasTemperateGrowth m hm).comp
        (ContinuousLinearMap.snd ℝ ℝ Momentum).hasTemperateGrowth)
  have h2 := (ContinuousLinearMap.inl ℝ ℝ Momentum).hasTemperateGrowth.comp h1
  have h3 := (ContinuousLinearMap.inr ℝ ℝ Momentum).hasTemperateGrowth.comp
    (ContinuousLinearMap.snd ℝ ℝ Momentum).hasTemperateGrowth
  have hadd : Function.HasTemperateGrowth
      (fun z : ℝ × Momentum =>
        (ContinuousLinearMap.inl ℝ ℝ Momentum) (z.1 - onShellEnergy m hm z.2) +
          (ContinuousLinearMap.inr ℝ ℝ Momentum) z.2) := h2.add h3
  have heq : (fun z : ℝ × Momentum =>
      (ContinuousLinearMap.inl ℝ ℝ Momentum) (z.1 - onShellEnergy m hm z.2) +
        (ContinuousLinearMap.inr ℝ ℝ Momentum) z.2) = massShellShear m hm := by
    funext ⟨τ, p⟩
    ext
    · simp [massShellShear]
    · simp [massShellShear]
  rwa [heq] at hadd

private theorem massShellShear_growth (m : ℝ) (hm : 0 < m) :
    ∃ k : ℕ, ∃ C : ℝ, ∀ z : ℝ × Momentum, ‖z‖ ≤ C * (1 + ‖massShellShear m hm z‖) ^ k := by
  refine ⟨1, m + 2, fun z => ?_⟩
  rw [pow_one, Prod.norm_def]
  set w := massShellShear m hm z
  have hw2 : ‖z.2‖ ≤ ‖w‖ := le_max_right _ _
  have hw1 : |z.1 - onShellEnergy m hm z.2| ≤ ‖w‖ := by
    change ‖w.1‖ ≤ ‖w‖
    exact le_max_left ‖w.1‖ ‖w.2‖
  have hω_le : onShellEnergy m hm z.2 ≤ ‖z.2‖ + m := by
    have hsq := onShellEnergy_sq m hm z.2
    have hnonneg : 0 ≤ ‖z.2‖ + m := by positivity
    nlinarith [sq_nonneg (onShellEnergy m hm z.2), onShellEnergy_pos m hm z.2,
      mul_nonneg (norm_nonneg z.2) hm.le]
  have hz1 : ‖z.1‖ ≤ (m + 2) * (1 + ‖w‖) := by
    rw [Real.norm_eq_abs]
    have htri : |z.1| ≤ |z.1 - onShellEnergy m hm z.2| + |onShellEnergy m hm z.2| := by
      have h := abs_add_le (z.1 - onShellEnergy m hm z.2) (onShellEnergy m hm z.2)
      rwa [sub_add_cancel] at h
    rw [abs_of_pos (onShellEnergy_pos m hm z.2)] at htri
    nlinarith [norm_nonneg w, hm.le]
  have hz2 : ‖z.2‖ ≤ (m + 2) * (1 + ‖w‖) := by
    nlinarith [norm_nonneg w, hm.le]
  exact max_le hz1 hz2

private def shearedTensorSchwartz (m : ℝ) (hm : 0 < m)
    (a : SchwartzMap ℝ ℂ) (g : SchwartzMap Momentum ℂ) : SchwartzMap Position ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ massShellCoordinates
    (SchwartzMap.compCLM ℂ (massShellShear_hasTemperateGrowth m hm)
      (massShellShear_growth m hm) (tensorSchwartz a g))

private theorem shearedTensorSchwartz_apply (m : ℝ) (hm : 0 < m)
    (a : SchwartzMap ℝ ℂ) (g : SchwartzMap Momentum ℂ) (τ : ℝ) (p : Momentum) :
    shearedTensorSchwartz m hm a g (massShellCoordinates.symm (τ, p)) =
      a (τ - onShellEnergy m hm p) * g p := by
  simp only [shearedTensorSchwartz, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    ContinuousLinearEquiv.apply_symm_apply, Function.comp_apply,
    SchwartzMap.compCLM_apply, massShellShear, tensorSchwartz_apply]

private theorem inner_massShellCoordinates_symm (t τ : ℝ) (x p : Momentum) :
    inner ℝ (massShellCoordinates.symm (t, x)) (massShellCoordinates.symm (τ, p)) =
      t * τ + inner ℝ x p := by
  change inner ℝ (WithLp.toLp 2 (Fin.cons t (WithLp.ofLp x) : Fin 4 → ℝ))
    (WithLp.toLp 2 (Fin.cons τ (WithLp.ofLp p) : Fin 4 → ℝ)) = t * τ + inner ℝ x p
  simp [PiLp.inner_apply, Fin.sum_univ_succ]
  ring

private theorem fourierInv_shearedTensorSchwartz (m : ℝ) (hm : 0 < m)
    (c : SchwartzMap ℝ ℝ) (g : SchwartzMap Momentum ℂ) (t : ℝ) (x : Momentum) :
    (fourierInvCLM ℂ (SchwartzMap Position ℂ)
      (shearedTensorSchwartz m hm
        (fourierCLM ℂ (SchwartzMap ℝ ℂ) (SchwartzMap.postcompCLM Complex.ofRealCLM c)) g))
      (massShellCoordinates.symm (t, x)) =
      (c t : ℂ) * ∫ p : Momentum,
        PauliJordan.timePhase m hm t p * ((Real.fourierChar (inner ℝ x p) : ℂ) * g p) := by
  let cHat : SchwartzMap ℝ ℂ :=
    fourierCLM ℂ (SchwartzMap ℝ ℂ) (SchwartzMap.postcompCLM Complex.ofRealCLM c)
  let Φ : SchwartzMap Position ℂ := shearedTensorSchwartz m hm cHat g
  have h1 : (fourierInvCLM ℂ (SchwartzMap Position ℂ) Φ) (massShellCoordinates.symm (t, x)) =
      ∫ q : Position,
        Complex.exp ((2 * Real.pi * inner ℝ q (massShellCoordinates.symm (t, x)) : ℝ) * Complex.I) *
          Φ q := by
    change fourierInv Φ (massShellCoordinates.symm (t, x)) = _
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    rfl
  rw [h1]
  rw [← PauliJordan.massShellCoordinates_symm_measurePreserving.integral_comp
    massShellCoordinates.symm.toHomeomorph.measurableEmbedding]
  let H : ℝ × Momentum → ℂ := fun z =>
    Complex.exp ((2 * Real.pi * (t * z.1 + inner ℝ x z.2) : ℝ) * Complex.I) *
      (cHat (z.1 - onShellEnergy m hm z.2) * g z.2)
  have hH_eq : (fun z : ℝ × Momentum =>
      Complex.exp ((2 * Real.pi *
        inner ℝ (massShellCoordinates.symm z) (massShellCoordinates.symm (t, x)) : ℝ) * Complex.I) *
        Φ (massShellCoordinates.symm z)) = H := by
    funext ⟨τ, p⟩
    dsimp only [H, Φ]
    rw [shearedTensorSchwartz_apply, real_inner_comm, inner_massShellCoordinates_symm]
  rw [hH_eq]
  have hΦ_comp : Integrable (fun z : ℝ × Momentum => Φ (massShellCoordinates.symm z)) :=
    PauliJordan.massShellCoordinates_symm_measurePreserving.integrable_comp_of_integrable
      Φ.integrable
  have hH_int : Integrable H := by
    have hphase : Continuous (fun z : ℝ × Momentum =>
        Complex.exp ((2 * Real.pi * (t * z.1 + inner ℝ x z.2) : ℝ) * Complex.I)) := by fun_prop
    refine (hΦ_comp.congr (Filter.Eventually.of_forall fun z => ?_)).bdd_mul
      hphase.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        simpa only [Complex.norm_exp_ofReal_mul_I] using (le_refl (1 : ℝ)))
    rcases z with ⟨τ, p⟩
    exact shearedTensorSchwartz_apply m hm cHat g τ p
  rw [Measure.volume_eq_prod] at hH_int ⊢
  rw [integral_prod_symm H hH_int]
  have hinner (p : Momentum) :
      (∫ τ : ℝ, H (τ, p)) =
        (c t : ℂ) * (PauliJordan.timePhase m hm t p *
          ((Real.fourierChar (inner ℝ x p) : ℂ) * g p)) := by
    have hshift : (∫ τ : ℝ, H (τ, p)) =
        ∫ τ : ℝ, Complex.exp ((2 * Real.pi * (t * (τ + onShellEnergy m hm p) +
          inner ℝ x p) : ℝ) * Complex.I) * (cHat τ * g p) := by
      have hsub := integral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun τ : ℝ => H (τ, p)) (onShellEnergy m hm p)
      rw [← hsub]
      refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
      dsimp only [H]
      rw [add_sub_cancel_right]
    rw [hshift]
    have hfact : (fun τ : ℝ =>
        Complex.exp ((2 * Real.pi * (t * (τ + onShellEnergy m hm p) +
          inner ℝ x p) : ℝ) * Complex.I) * (cHat τ * g p)) =
        fun τ : ℝ =>
          (PauliJordan.timePhase m hm t p * ((Real.fourierChar (inner ℝ x p) : ℂ) * g p)) *
            (Complex.exp ((2 * Real.pi * (τ * t) : ℝ) * Complex.I) * cHat τ) := by
      funext τ
      rw [PauliJordan.timePhase, Real.fourierChar_apply]
      have hexp :
          Complex.exp ((2 * Real.pi * (t * (τ + onShellEnergy m hm p) +
            inner ℝ x p) : ℝ) * Complex.I) =
          Complex.exp ((2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I) *
            Complex.exp ((2 * Real.pi * inner ℝ x p : ℝ) * Complex.I) *
            Complex.exp ((2 * Real.pi * (τ * t) : ℝ) * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp]
      ring
    rw [hfact, integral_const_mul]
    have hinv : (∫ τ : ℝ, Complex.exp ((2 * Real.pi * (τ * t) : ℝ) * Complex.I) * cHat τ) =
        (c t : ℂ) := by
      have hi := congrArg (fun u : SchwartzMap ℝ ℂ => u t)
        (FourierTransform.fourierInv_fourier_eq (E := SchwartzMap ℝ ℂ) (F := SchwartzMap ℝ ℂ)
          (SchwartzMap.postcompCLM Complex.ofRealCLM c))
      change fourierInv cHat t = (c t : ℂ) at hi
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at hi
      rw [← hi]
      refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
      dsimp only
      rw [RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm t τ]
    rw [hinv]
    ring
  simp_rw [hinner]
  rw [integral_const_mul]

private def realWaveTestFn (Φ : SchwartzMap Position ℂ) : SchwartzSpace4 :=
  SchwartzMap.postcompCLM ((2 : ℝ) • Complex.imCLM)
    (fourierInvCLM ℂ (SchwartzMap Position ℂ) Φ)

private theorem realWaveTestFn_apply (Φ : SchwartzMap Position ℂ) (z : Position) :
    realWaveTestFn Φ z = 2 * ((fourierInvCLM ℂ (SchwartzMap Position ℂ) Φ) z).im := rfl

private theorem massShellRestrictionFn_realWaveTestFn (m : ℝ) (hm : 0 < m)
    (Φ : SchwartzMap Position ℂ) (p : Momentum) :
    massShellRestrictionFn m hm (realWaveTestFn Φ) p =
      (-Complex.I) * (Φ (-massShellEmbed m hm p) - conj (Φ (massShellEmbed m hm p))) := by
  let q : Position := massShellEmbed m hm p
  let ψ : SchwartzMap Position ℂ := fourierInvCLM ℂ (SchwartzMap Position ℂ) Φ
  have h1 : massShellRestrictionFn m hm (realWaveTestFn Φ) p =
      ∫ z : Position,
        Complex.exp ((2 * Real.pi * inner ℝ z q : ℝ) * Complex.I) *
          ((-Complex.I) * (ψ z - conj (ψ z))) := by
    unfold massShellRestrictionFn
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    change _ * ((2 * (ψ z).im : ℝ) : ℂ) = _
    congr 1
    apply Complex.ext
    · simp; ring
    · simp
  rw [h1]
  have hphase : Continuous (fun z : Position =>
      Complex.exp ((2 * Real.pi * inner ℝ z q : ℝ) * Complex.I)) := by fun_prop
  have hint1 : Integrable (fun z : Position =>
      Complex.exp ((2 * Real.pi * inner ℝ z q : ℝ) * Complex.I) * ψ z) :=
    ψ.integrable.bdd_mul hphase.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => by
        simpa only [Complex.norm_exp_ofReal_mul_I] using (le_refl (1 : ℝ)))
  have hint2 : Integrable (fun z : Position =>
      Complex.exp ((2 * Real.pi * inner ℝ z q : ℝ) * Complex.I) * conj (ψ z)) :=
    (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap ψ).integrable.bdd_mul
      hphase.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => by
        simpa only [Complex.norm_exp_ofReal_mul_I] using (le_refl (1 : ℝ)))
  have hsplit : (fun z : Position =>
      Complex.exp ((2 * Real.pi * inner ℝ z q : ℝ) * Complex.I) *
        ((-Complex.I) * (ψ z - conj (ψ z)))) =
      fun z : Position =>
        (-Complex.I) *
          (Complex.exp ((2 * Real.pi * inner ℝ z q : ℝ) * Complex.I) * ψ z -
            Complex.exp ((2 * Real.pi * inner ℝ z q : ℝ) * Complex.I) * conj (ψ z)) := by
    funext z; ring
  rw [hsplit, integral_const_mul, integral_sub hint1 hint2]
  have hI1 : (∫ z : Position,
      Complex.exp ((2 * Real.pi * inner ℝ z q : ℝ) * Complex.I) * ψ z) = Φ (-q) := by
    have hi := congrArg (fun u : SchwartzMap Position ℂ => u (-q))
      (FourierTransform.fourier_fourierInv_eq (F := SchwartzMap Position ℂ) Φ)
    change fourier ψ (-q) = Φ (-q) at hi
    rw [SchwartzMap.fourier_coe, Real.fourier_eq'] at hi
    rw [← hi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [inner_neg_right, smul_eq_mul]
    congr 3
    push_cast
    ring
  have hI2 : (∫ z : Position,
      Complex.exp ((2 * Real.pi * inner ℝ z q : ℝ) * Complex.I) * conj (ψ z)) = conj (Φ q) := by
    have hi := congrArg (fun u : SchwartzMap Position ℂ => conj (u q))
      (FourierTransform.fourier_fourierInv_eq (F := SchwartzMap Position ℂ) Φ)
    change conj (fourier ψ q) = conj (Φ q) at hi
    rw [SchwartzMap.fourier_coe, Real.fourier_eq'] at hi
    rw [← hi, ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [smul_eq_mul, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 2
    push_cast
    ring
  rw [hI1, hI2]

private def classicalAmp0 (m : ℝ) (hm : 0 < m) (h : PauliJordan.SpatialSchwartz) :
    SchwartzMap Momentum ℂ :=
  SchwartzMap.smulLeftCLM ℂ
    (fun p : Momentum => ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ))
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := Momentum)).toContinuousLinearEquiv
      (PauliJordan.spatialInverseFourier h))

private theorem classicalAmp0_apply (m : ℝ) (hm : 0 < m)
    (h : PauliJordan.SpatialSchwartz) (p : Momentum) :
    classicalAmp0 m hm h p =
      (invTwoOmega m hm p : ℂ) * PauliJordan.spatialInverseFourier h (-p) := by
  have htg : Function.HasTemperateGrowth
      (fun p : Momentum => (invTwoOmega m hm p : ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp (invTwoOnShellEnergy_hasTemperateGrowth m hm)
  unfold classicalAmp0
  change SchwartzMap.smulLeftCLM ℂ (fun p : Momentum => (invTwoOmega m hm p : ℂ))
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := Momentum)).toContinuousLinearEquiv
      (PauliJordan.spatialInverseFourier h)) p = _
  rw [SchwartzMap.smulLeftCLM_apply_apply htg]
  rfl

private def classicalAmp1 (h : PauliJordan.SpatialSchwartz) : SchwartzMap Momentum ℂ :=
  ((Real.pi : ℂ) * Complex.I) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := Momentum)).toContinuousLinearEquiv
      (PauliJordan.spatialInverseFourier h)

private theorem classicalAmp1_apply (h : PauliJordan.SpatialSchwartz) (p : Momentum) :
    classicalAmp1 h p =
      ((Real.pi : ℂ) * Complex.I) * PauliJordan.spatialInverseFourier h (-p) := rfl

private theorem integral_classicalAmp0 (m : ℝ) (hm : 0 < m)
    (h : PauliJordan.SpatialSchwartz) (t : ℝ) (x : Momentum) :
    2 * (∫ p : Momentum,
      PauliJordan.timePhase m hm t p *
        ((Real.fourierChar (inner ℝ x p) : ℂ) * classicalAmp0 m hm h p)).im =
      PauliJordan.classicalSolution m hm h t x := by
  rw [PauliJordan.classicalSolution, PauliJordan.classicalFourier_apply,
    PauliJordan.integral_massShell_eq_density]
  refine congrArg (fun z : ℂ => 2 * z.im) ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [classicalAmp0_apply, Complex.real_smul]
  unfold invTwoOmega
  ring

private theorem integral_classicalAmp1 (m : ℝ) (hm : 0 < m)
    (h : PauliJordan.SpatialSchwartz) (t : ℝ) (x : Momentum) :
    2 * (∫ p : Momentum,
      PauliJordan.timePhase m hm t p *
        ((Real.fourierChar (inner ℝ x p) : ℂ) * classicalAmp1 h p)).im =
      deriv (fun s => PauliJordan.classicalSolution m hm h s x) t := by
  have hfun : (fun s => PauliJordan.classicalSolution m hm h s x) =
      fun s => PauliJordan.timeKernel m hm s (PauliJordan.reflectedTranslation x h) :=
    funext fun s => PauliJordan.classicalSolution_eq_timeKernel m hm h s x
  rw [hfun, (PauliJordan.hasDerivAt_timeKernel m hm (PauliJordan.reflectedTranslation x h) t).deriv]
  change 2 * (∫ p : Momentum,
      PauliJordan.timePhase m hm t p *
        ((Real.fourierChar (inner ℝ x p) : ℂ) * classicalAmp1 h p)).im =
    2 * (∫ p : Momentum,
      PauliJordan.timePhase m hm t p *
        PauliJordan.timeMultiplier m hm
          (PauliJordan.spatialInverseFourier (PauliJordan.reflectedTranslation x h)) p
        ∂massShellMeasure m hm).im
  rw [PauliJordan.integral_massShell_eq_density]
  refine congrArg (fun z : ℂ => 2 * z.im) ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [classicalAmp1_apply, PauliJordan.timeMultiplier_apply,
    PauliJordan.spatialInverseFourier_reflectedTranslation, Complex.real_smul]
  have hω : (onShellEnergy m hm p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm p).ne'
  push_cast
  field_simp [hω]

private theorem classicalAmp0_spatialGenerator (m : ℝ) (hm : 0 < m)
    (h : PauliJordan.SpatialSchwartz) (p : Momentum) :
    classicalAmp0 m hm (PauliJordan.spatialGenerator m h) p =
      (2 * (Real.pi : ℂ) * Complex.I * (onShellEnergy m hm p : ℂ)) * classicalAmp1 h p := by
  rw [classicalAmp0_apply, classicalAmp1_apply,
    ← PauliJordan.timeMultiplier_twice_spatialInverseFourier m hm h]
  unfold invTwoOmega
  simp only [PauliJordan.timeMultiplier_apply]
  have hωneg : onShellEnergy m hm (-p) = onShellEnergy m hm p := by
    simp only [onShellEnergy, norm_neg]
  rw [hωneg]
  have hω : (onShellEnergy m hm p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm p).ne'
  push_cast
  field_simp [hω]

private def cauchyMomentumAmp (m : ℝ) (hm : 0 < m) (ρ : SchwartzMap ℝ ℝ)
    (φ π : PauliJordan.SpatialSchwartz) : SchwartzMap Position ℂ :=
  let ρ' : SchwartzMap ℝ ℝ := lineDerivOpCLM ℝ (SchwartzMap ℝ ℝ) (1 : ℝ) ρ
  let ρHat : SchwartzMap ℝ ℂ :=
    fourierCLM ℂ (SchwartzMap ℝ ℂ) (SchwartzMap.postcompCLM Complex.ofRealCLM ρ)
  let ρ'Hat : SchwartzMap ℝ ℂ :=
    fourierCLM ℂ (SchwartzMap ℝ ℂ) (SchwartzMap.postcompCLM Complex.ofRealCLM ρ')
  let gu : SchwartzMap Momentum ℂ :=
    ((1 / (2 * Real.pi) : ℝ) : ℂ) • (classicalAmp1 φ + classicalAmp0 m hm π)
  let gv : SchwartzMap Momentum ℂ :=
    ((1 / (2 * Real.pi) : ℝ) : ℂ) •
      (classicalAmp0 m hm (PauliJordan.spatialGenerator m φ) + classicalAmp1 π)
  (canonicalWaveScale : ℂ) •
    (shearedTensorSchwartz m hm ρ'Hat gu + (2 : ℂ) • shearedTensorSchwartz m hm ρHat gv)

private def cauchyTestFn (m : ℝ) (hm : 0 < m) (ρ : SchwartzMap ℝ ℝ)
    (φ π : PauliJordan.SpatialSchwartz) : SchwartzSpace4 :=
  realWaveTestFn (cauchyMomentumAmp m hm ρ φ π)

private theorem cauchyTestFn_apply (m : ℝ) (hm : 0 < m) (ρ : SchwartzMap ℝ ℝ)
    (φ π : PauliJordan.SpatialSchwartz) (t : ℝ) (x : Momentum) :
    cauchyTestFn m hm ρ φ π (massShellCoordinates.symm (t, x)) =
      canonicalWaveScale *
        (((lineDerivOpCLM ℝ (SchwartzMap ℝ ℝ) (1 : ℝ) ρ) t) *
          ((1 / (2 * Real.pi)) *
            (deriv (fun s => PauliJordan.classicalSolution m hm φ s x) t +
              PauliJordan.classicalSolution m hm π t x)) +
          2 * ρ t *
            ((1 / (2 * Real.pi)) *
              (PauliJordan.classicalSolution m hm (PauliJordan.spatialGenerator m φ) t x +
                deriv (fun s => PauliJordan.classicalSolution m hm π s x) t))) := by
  let ρ' : SchwartzMap ℝ ℝ := lineDerivOpCLM ℝ (SchwartzMap ℝ ℝ) (1 : ℝ) ρ
  let ρHat : SchwartzMap ℝ ℂ :=
    fourierCLM ℂ (SchwartzMap ℝ ℂ) (SchwartzMap.postcompCLM Complex.ofRealCLM ρ)
  let ρ'Hat : SchwartzMap ℝ ℂ :=
    fourierCLM ℂ (SchwartzMap ℝ ℂ) (SchwartzMap.postcompCLM Complex.ofRealCLM ρ')
  let gu : SchwartzMap Momentum ℂ :=
    ((1 / (2 * Real.pi) : ℝ) : ℂ) • (classicalAmp1 φ + classicalAmp0 m hm π)
  let gv : SchwartzMap Momentum ℂ :=
    ((1 / (2 * Real.pi) : ℝ) : ℂ) •
      (classicalAmp0 m hm (PauliJordan.spatialGenerator m φ) + classicalAmp1 π)
  rw [cauchyTestFn, realWaveTestFn_apply, cauchyMomentumAmp]
  change 2 * ((fourierInvCLM ℂ (SchwartzMap Position ℂ)
      ((canonicalWaveScale : ℂ) •
        (shearedTensorSchwartz m hm ρ'Hat gu + (2 : ℂ) • shearedTensorSchwartz m hm ρHat gv)))
      (massShellCoordinates.symm (t, x))).im = _
  rw [map_smul, map_add, map_smul, smul_apply, add_apply, smul_apply]
  have hf1 := fourierInv_shearedTensorSchwartz m hm ρ' gu t x
  have hf2 := fourierInv_shearedTensorSchwartz m hm ρ gv t x
  rw [hf1, hf2]
  have hgu_int : 2 * (∫ p : Momentum,
      PauliJordan.timePhase m hm t p * ((Real.fourierChar (inner ℝ x p) : ℂ) * gu p)).im =
      (1 / (2 * Real.pi)) *
        (deriv (fun s => PauliJordan.classicalSolution m hm φ s x) t +
          PauliJordan.classicalSolution m hm π t x) := by
    have hsplit : (fun p : Momentum =>
        PauliJordan.timePhase m hm t p * ((Real.fourierChar (inner ℝ x p) : ℂ) * gu p)) =
        fun p : Momentum =>
          ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            (PauliJordan.timePhase m hm t p *
              ((Real.fourierChar (inner ℝ x p) : ℂ) * classicalAmp1 φ p) +
             PauliJordan.timePhase m hm t p *
              ((Real.fourierChar (inner ℝ x p) : ℂ) * classicalAmp0 m hm π p)) := by
      funext p
      change PauliJordan.timePhase m hm t p *
        ((Real.fourierChar (inner ℝ x p) : ℂ) *
          (((1 / (2 * Real.pi) : ℝ) : ℂ) * (classicalAmp1 φ p + classicalAmp0 m hm π p))) = _
      ring
    have hphase_c : Continuous (fun p : Momentum =>
        PauliJordan.timePhase m hm t p * (Real.fourierChar (inner ℝ x p) : ℂ)) :=
      (PauliJordan.continuous_timePhase m hm t).mul
        (Continuous.comp continuous_subtypeVal
          (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id)))
    have hint_a1 : Integrable (fun p : Momentum =>
        PauliJordan.timePhase m hm t p *
          ((Real.fourierChar (inner ℝ x p) : ℂ) * classicalAmp1 φ p)) := by
      have := ((classicalAmp1 φ).integrable (μ := volume)).bdd_mul hphase_c.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
          rw [norm_mul, PauliJordan.norm_timePhase, one_mul, Circle.norm_coe])
      exact this.congr (Filter.Eventually.of_forall fun p => by ring)
    have hint_a0 : Integrable (fun p : Momentum =>
        PauliJordan.timePhase m hm t p *
          ((Real.fourierChar (inner ℝ x p) : ℂ) * classicalAmp0 m hm π p)) := by
      have := ((classicalAmp0 m hm π).integrable (μ := volume)).bdd_mul
        hphase_c.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
          rw [norm_mul, PauliJordan.norm_timePhase, one_mul, Circle.norm_coe])
      exact this.congr (Filter.Eventually.of_forall fun p => by ring)
    rw [hsplit, integral_const_mul, integral_add hint_a1 hint_a0,
      Complex.im_ofReal_mul, Complex.add_im]
    rw [← integral_classicalAmp1 m hm φ t x, ← integral_classicalAmp0 m hm π t x]
    ring
  have hgv_int : 2 * (∫ p : Momentum,
      PauliJordan.timePhase m hm t p * ((Real.fourierChar (inner ℝ x p) : ℂ) * gv p)).im =
      (1 / (2 * Real.pi)) *
        (PauliJordan.classicalSolution m hm (PauliJordan.spatialGenerator m φ) t x +
          deriv (fun s => PauliJordan.classicalSolution m hm π s x) t) := by
    have hsplit : (fun p : Momentum =>
        PauliJordan.timePhase m hm t p * ((Real.fourierChar (inner ℝ x p) : ℂ) * gv p)) =
        fun p : Momentum =>
          ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            (PauliJordan.timePhase m hm t p *
              ((Real.fourierChar (inner ℝ x p) : ℂ) *
                classicalAmp0 m hm (PauliJordan.spatialGenerator m φ) p) +
             PauliJordan.timePhase m hm t p *
              ((Real.fourierChar (inner ℝ x p) : ℂ) * classicalAmp1 π p)) := by
      funext p
      change PauliJordan.timePhase m hm t p *
        ((Real.fourierChar (inner ℝ x p) : ℂ) *
          (((1 / (2 * Real.pi) : ℝ) : ℂ) *
            (classicalAmp0 m hm (PauliJordan.spatialGenerator m φ) p + classicalAmp1 π p))) = _
      ring
    have hphase_c : Continuous (fun p : Momentum =>
        PauliJordan.timePhase m hm t p * (Real.fourierChar (inner ℝ x p) : ℂ)) :=
      (PauliJordan.continuous_timePhase m hm t).mul
        (Continuous.comp continuous_subtypeVal
          (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id)))
    have hint_a0 : Integrable (fun p : Momentum =>
        PauliJordan.timePhase m hm t p *
          ((Real.fourierChar (inner ℝ x p) : ℂ) *
            classicalAmp0 m hm (PauliJordan.spatialGenerator m φ) p)) := by
      have h0i := (classicalAmp0 m hm (PauliJordan.spatialGenerator m φ)).integrable (μ := volume)
      have := h0i.bdd_mul hphase_c.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
          rw [norm_mul, PauliJordan.norm_timePhase, one_mul, Circle.norm_coe])
      exact this.congr (Filter.Eventually.of_forall fun p => by ring)
    have hint_a1 : Integrable (fun p : Momentum =>
        PauliJordan.timePhase m hm t p *
          ((Real.fourierChar (inner ℝ x p) : ℂ) * classicalAmp1 π p)) := by
      have := ((classicalAmp1 π).integrable (μ := volume)).bdd_mul hphase_c.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
          rw [norm_mul, PauliJordan.norm_timePhase, one_mul, Circle.norm_coe])
      exact this.congr (Filter.Eventually.of_forall fun p => by ring)
    rw [hsplit, integral_const_mul, integral_add hint_a0 hint_a1,
      Complex.im_ofReal_mul, Complex.add_im]
    rw [← integral_classicalAmp0 m hm (PauliJordan.spatialGenerator m φ) t x,
      ← integral_classicalAmp1 m hm π t x]
    ring
  simp only [smul_eq_mul, Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rw [← hgu_int, ← hgv_int]
  ring

private theorem spatialGenerator_eq_zero_of_open_zero (m : ℝ)
    (h : PauliJordan.SpatialSchwartz) (U : Set Momentum) (hU : IsOpen U)
    (hzero : ∀ y ∈ U, h y = 0) {x : Momentum} (hx : x ∈ U) :
    PauliJordan.spatialGenerator m h x = 0 := by
  have hcoord (i : Fin 3) (y : Momentum) (hy : y ∈ U) :
      PauliJordan.spatialCoordinateDeriv i h y = 0 := by
    have hev : (h : Momentum → ℝ) =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hy) fun z hz => hzero z hz
    change fderiv ℝ (h : Momentum → ℝ) y (EuclideanSpace.single i (1 : ℝ)) = 0
    rw [hev.fderiv_eq, fderiv_const_apply, _root_.zero_apply]
  have hcoord2 (i : Fin 3) :
      PauliJordan.spatialCoordinateDeriv i (PauliJordan.spatialCoordinateDeriv i h) x = 0 := by
    have hev : (PauliJordan.spatialCoordinateDeriv i h : Momentum → ℝ) =ᶠ[𝓝 x]
        fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun z hz => hcoord i z hz
    change fderiv ℝ (PauliJordan.spatialCoordinateDeriv i h : Momentum → ℝ) x
      (EuclideanSpace.single i (1 : ℝ)) = 0
    rw [hev.fderiv_eq, fderiv_const_apply, _root_.zero_apply]
  change PauliJordan.spatialLaplacian h x - (2 * Real.pi * m) ^ 2 * h x = 0
  rw [PauliJordan.spatialLaplacian_eq_sum, hzero x hx, mul_zero, sub_zero]
  simp only [sum_apply]
  exact Finset.sum_eq_zero fun i _ => hcoord2 i

private theorem lineDeriv_eq_zero_of_eventually_zero (ρ : SchwartzMap ℝ ℝ) (t : ℝ)
    (hzero : (ρ : ℝ → ℝ) =ᶠ[𝓝 t] 0) :
    (lineDerivOpCLM ℝ (SchwartzMap ℝ ℝ) (1 : ℝ) ρ) t = 0 := by
  have hzero' : (ρ : ℝ → ℝ) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := hzero
  change fderiv ℝ (ρ : ℝ → ℝ) t (1 : ℝ) = 0
  rw [hzero'.fderiv_eq, fderiv_const_apply, _root_.zero_apply]

private theorem cauchyTestFn_support_right (m : ℝ) (hm : 0 < m) (ε : ℝ) (hε : 0 < ε)
    (ρ : SchwartzMap ℝ ℝ) (φ π : PauliJordan.SpatialSchwartz)
    (hρ : ∀ t : ℝ, ε / 2 ≤ |t| → ρ t = 0)
    (hdata : ∀ y : Momentum, y 0 ≤ 2 * ε → φ y = 0 ∧ π y = 0) :
    Function.support (cauchyTestFn m hm ρ φ π : Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' rightRindlerWedge := by
  intro z hz
  rw [Function.mem_support] at hz
  set t : ℝ := z 0
  set x : Momentum := WithLp.toLp 2 (fun i : Fin 3 => z i.succ)
  have hz_eq : z = massShellCoordinates.symm (t, x) := by
    ext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  have hval := cauchyTestFn_apply m hm ρ φ π t x
  rw [← hz_eq] at hval
  have ht_lt : |t| < ε := by
    by_contra hge
    push Not at hge
    have hρt : ρ t = 0 := hρ t (by linarith)
    have hρ't : (lineDerivOpCLM ℝ (SchwartzMap ℝ ℝ) (1 : ℝ) ρ) t = 0 := by
      apply lineDeriv_eq_zero_of_eventually_zero
      have hopen : IsOpen {s : ℝ | ε / 2 < |s|} :=
        isOpen_lt continuous_const continuous_abs
      exact Filter.eventuallyEq_of_mem (hopen.mem_nhds (by linarith : ε / 2 < |t|))
        fun s hs => hρ s hs.le
    rw [hρt, hρ't] at hval
    simp only [zero_mul, mul_zero, add_zero] at hval
    exact hz hval
  have hx_gt : ε < x 0 := by
    by_contra hle
    push Not at hle
    have hU : IsOpen {y : Momentum | y 0 < 2 * ε} :=
      isOpen_lt (EuclideanSpace.proj (0 : Fin 3)).continuous continuous_const
    have hball (s : ℝ) (hs : |s| < ε) (y : Momentum) (hy : y ∈ Metric.closedBall x |s|) :
        y 0 < 2 * ε := by
      have hd : |y 0 - x 0| ≤ ‖y - x‖ := by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le (y - x) (0 : Fin 3)
      have hdist : ‖y - x‖ ≤ |s| := by
        simpa only [Metric.mem_closedBall, dist_eq_norm] using hy
      have hsub : y 0 - x 0 ≤ |y 0 - x 0| := le_abs_self _
      linarith
    have hφ_ev : (fun s => PauliJordan.classicalSolution m hm φ s x) =ᶠ[𝓝 t] 0 := by
      have ho : IsOpen {s : ℝ | |s| < ε} := isOpen_lt continuous_abs continuous_const
      exact Filter.eventuallyEq_of_mem (ho.mem_nhds ht_lt) fun s hs =>
        PauliJordan.classicalSolution_eq_zero_of_initial_closedBall m hm φ s x
          fun y hy => (hdata y (hball s hs y hy).le).1
    have hπ_ev : (fun s => PauliJordan.classicalSolution m hm π s x) =ᶠ[𝓝 t] 0 := by
      have ho : IsOpen {s : ℝ | |s| < ε} := isOpen_lt continuous_abs continuous_const
      exact Filter.eventuallyEq_of_mem (ho.mem_nhds ht_lt) fun s hs =>
        PauliJordan.classicalSolution_eq_zero_of_initial_closedBall m hm π s x
          fun y hy => (hdata y (hball s hs y hy).le).2
    have hφ_d : deriv (fun s => PauliJordan.classicalSolution m hm φ s x) t = 0 := by
      rw [hφ_ev.deriv_eq]; exact deriv_const t (0 : ℝ)
    have hπ_d : deriv (fun s => PauliJordan.classicalSolution m hm π s x) t = 0 := by
      rw [hπ_ev.deriv_eq]; exact deriv_const t (0 : ℝ)
    have hπ_v : PauliJordan.classicalSolution m hm π t x = 0 := hπ_ev.eq_of_nhds
    have hgen_v : PauliJordan.classicalSolution m hm (PauliJordan.spatialGenerator m φ) t x = 0 :=
      PauliJordan.classicalSolution_eq_zero_of_initial_closedBall m hm _ t x fun y hy =>
        spatialGenerator_eq_zero_of_open_zero m φ {w : Momentum | w 0 < 2 * ε} hU
          (fun w hw => (hdata w hw.le).1) (hball t ht_lt y hy)
    rw [hφ_d, hπ_d, hπ_v, hgen_v] at hval
    simp only [add_zero, mul_zero] at hval
    exact hz hval
  change |z 0| < z 1
  exact ht_lt.trans hx_gt

private theorem cauchyTestFn_support_left (m : ℝ) (hm : 0 < m) (ε : ℝ) (hε : 0 < ε)
    (ρ : SchwartzMap ℝ ℝ) (φ π : PauliJordan.SpatialSchwartz)
    (hρ : ∀ t : ℝ, ε / 2 ≤ |t| → ρ t = 0)
    (hdata : ∀ y : Momentum, -(2 * ε) ≤ y 0 → φ y = 0 ∧ π y = 0) :
    Function.support (cauchyTestFn m hm ρ φ π : Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' leftRindlerWedge := by
  intro z hz
  rw [Function.mem_support] at hz
  set t : ℝ := z 0
  set x : Momentum := WithLp.toLp 2 (fun i : Fin 3 => z i.succ)
  have hz_eq : z = massShellCoordinates.symm (t, x) := by
    ext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  have hval := cauchyTestFn_apply m hm ρ φ π t x
  rw [← hz_eq] at hval
  have ht_lt : |t| < ε := by
    by_contra hge
    push Not at hge
    have hρt : ρ t = 0 := hρ t (by linarith)
    have hρ't : (lineDerivOpCLM ℝ (SchwartzMap ℝ ℝ) (1 : ℝ) ρ) t = 0 := by
      apply lineDeriv_eq_zero_of_eventually_zero
      have hopen : IsOpen {s : ℝ | ε / 2 < |s|} :=
        isOpen_lt continuous_const continuous_abs
      exact Filter.eventuallyEq_of_mem (hopen.mem_nhds (by linarith : ε / 2 < |t|))
        fun s hs => hρ s hs.le
    rw [hρt, hρ't] at hval
    simp only [zero_mul, mul_zero, add_zero] at hval
    exact hz hval
  have hx_lt : x 0 < -ε := by
    by_contra hge
    push Not at hge
    have hU : IsOpen {y : Momentum | -(2 * ε) < y 0} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 3)).continuous
    have hball (s : ℝ) (hs : |s| < ε) (y : Momentum) (hy : y ∈ Metric.closedBall x |s|) :
        -(2 * ε) < y 0 := by
      have hd : |y 0 - x 0| ≤ ‖y - x‖ := by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le (y - x) (0 : Fin 3)
      have hdist : ‖y - x‖ ≤ |s| := by
        simpa only [Metric.mem_closedBall, dist_eq_norm] using hy
      have hsub : -(y 0 - x 0) ≤ |y 0 - x 0| := neg_le_abs _
      linarith
    have hφ_ev : (fun s => PauliJordan.classicalSolution m hm φ s x) =ᶠ[𝓝 t] 0 := by
      have ho : IsOpen {s : ℝ | |s| < ε} := isOpen_lt continuous_abs continuous_const
      exact Filter.eventuallyEq_of_mem (ho.mem_nhds ht_lt) fun s hs =>
        PauliJordan.classicalSolution_eq_zero_of_initial_closedBall m hm φ s x
          fun y hy => (hdata y (hball s hs y hy).le).1
    have hπ_ev : (fun s => PauliJordan.classicalSolution m hm π s x) =ᶠ[𝓝 t] 0 := by
      have ho : IsOpen {s : ℝ | |s| < ε} := isOpen_lt continuous_abs continuous_const
      exact Filter.eventuallyEq_of_mem (ho.mem_nhds ht_lt) fun s hs =>
        PauliJordan.classicalSolution_eq_zero_of_initial_closedBall m hm π s x
          fun y hy => (hdata y (hball s hs y hy).le).2
    have hφ_d : deriv (fun s => PauliJordan.classicalSolution m hm φ s x) t = 0 := by
      rw [hφ_ev.deriv_eq]; exact deriv_const t (0 : ℝ)
    have hπ_d : deriv (fun s => PauliJordan.classicalSolution m hm π s x) t = 0 := by
      rw [hπ_ev.deriv_eq]; exact deriv_const t (0 : ℝ)
    have hπ_v : PauliJordan.classicalSolution m hm π t x = 0 := hπ_ev.eq_of_nhds
    have hgen_v : PauliJordan.classicalSolution m hm (PauliJordan.spatialGenerator m φ) t x = 0 :=
      PauliJordan.classicalSolution_eq_zero_of_initial_closedBall m hm _ t x fun y hy =>
        spatialGenerator_eq_zero_of_open_zero m φ {w : Momentum | -(2 * ε) < w 0} hU
          (fun w hw => (hdata w hw.le).1) (hball t ht_lt y hy)
    rw [hφ_d, hπ_d, hπ_v, hgen_v] at hval
    simp only [add_zero, mul_zero] at hval
    exact hz hval
  change |z 0| < -z 1
  have : ε < -x 0 := by linarith
  exact ht_lt.trans this

private theorem massShellRestrictionFn_cauchyTestFn (m : ℝ) (hm : 0 < m)
    (ρ : SchwartzMap ℝ ℝ) (hρ_int : ∫ t : ℝ, ρ t = 1)
    (φ π : PauliJordan.SpatialSchwartz) (p : Momentum) :
    massShellRestrictionFn m hm (cauchyTestFn m hm ρ φ π) p =
      (canonicalWaveScale : ℂ) * PauliJordan.spatialInverseFourier π p -
        Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) * (onShellEnergy m hm p : ℂ) *
          PauliJordan.spatialInverseFourier φ p := by
  let ρ' : SchwartzMap ℝ ℝ := lineDerivOpCLM ℝ (SchwartzMap ℝ ℝ) (1 : ℝ) ρ
  let ρHat : SchwartzMap ℝ ℂ :=
    fourierCLM ℂ (SchwartzMap ℝ ℂ) (SchwartzMap.postcompCLM Complex.ofRealCLM ρ)
  let ρ'Hat : SchwartzMap ℝ ℂ :=
    fourierCLM ℂ (SchwartzMap ℝ ℂ) (SchwartzMap.postcompCLM Complex.ofRealCLM ρ')
  let gu : SchwartzMap Momentum ℂ :=
    ((1 / (2 * Real.pi) : ℝ) : ℂ) • (classicalAmp1 φ + classicalAmp0 m hm π)
  let gv : SchwartzMap Momentum ℂ :=
    ((1 / (2 * Real.pi) : ℝ) : ℂ) •
      (classicalAmp0 m hm (PauliJordan.spatialGenerator m φ) + classicalAmp1 π)
  have hρ'_hat (ξ : ℝ) : ρ'Hat ξ = (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) * ρHat ξ := by
    have hcomp : SchwartzMap.postcompCLM Complex.ofRealCLM ρ' =
        ∂_{(1 : ℝ)} (SchwartzMap.postcompCLM Complex.ofRealCLM ρ) := by
      ext t
      change Complex.ofRealCLM (fderiv ℝ (ρ : ℝ → ℝ) t 1) =
        fderiv ℝ (Complex.ofRealCLM ∘ (ρ : ℝ → ℝ)) t 1
      rw [(Complex.ofRealCLM.hasFDerivAt.comp t (ρ.hasFDerivAt t)).fderiv]
      rfl
    have htg : (fun x : ℝ => inner ℝ x (1 : ℝ)).HasTemperateGrowth :=
      ((innerSL ℝ).flip (1 : ℝ)).hasTemperateGrowth
    change (fourier (SchwartzMap.postcompCLM Complex.ofRealCLM ρ') : SchwartzMap ℝ ℂ) ξ = _
    rw [hcomp, SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply htg]
    simp only [RCLike.inner_apply, conj_trivial, one_mul, smul_eq_mul, Complex.real_smul]
    change (2 * (Real.pi : ℂ) * Complex.I) * ((ξ : ℂ) * ρHat ξ) = _
    ring
  have hρ_zero : ρHat 0 = 1 := by
    change fourier (SchwartzMap.postcompCLM Complex.ofRealCLM ρ) (0 : ℝ) = 1
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, one_smul]
    change (∫ t : ℝ, Complex.ofRealCLM (ρ t)) = 1
    rw [Complex.ofRealCLM.integral_comp_comm (ρ.integrable (μ := volume)), hρ_int]
    exact Complex.ofReal_one
  have hgv_eq (q : Momentum) :
      gv q = (2 * (Real.pi : ℂ) * Complex.I * (onShellEnergy m hm q : ℂ)) * gu q := by
    change (((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (classicalAmp0 m hm (PauliJordan.spatialGenerator m φ) q + classicalAmp1 π q)) =
      (2 * (Real.pi : ℂ) * Complex.I * (onShellEnergy m hm q : ℂ)) *
        (((1 / (2 * Real.pi) : ℝ) : ℂ) * (classicalAmp1 φ q + classicalAmp0 m hm π q))
    rw [classicalAmp0_spatialGenerator m hm φ q, classicalAmp1_apply π q,
      classicalAmp0_apply m hm π q]
    unfold invTwoOmega
    have hω : (onShellEnergy m hm q : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm q).ne'
    push_cast
    field_simp [hω]
  have hpos_coord : massShellEmbed m hm p =
      massShellCoordinates.symm (onShellEnergy m hm p, p) := by
    ext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  have hneg_coord : -massShellEmbed m hm p =
      massShellCoordinates.symm (-onShellEnergy m hm p, -p) := by
    ext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  have hω_neg : onShellEnergy m hm (-p) = onShellEnergy m hm p := by
    simp only [onShellEnergy, norm_neg]
  rw [cauchyTestFn, massShellRestrictionFn_realWaveTestFn]
  have hΦ_neg : cauchyMomentumAmp m hm ρ φ π (-massShellEmbed m hm p) = 0 := by
    rw [hneg_coord]
    change (canonicalWaveScale : ℂ) *
      (shearedTensorSchwartz m hm ρ'Hat gu (massShellCoordinates.symm (-onShellEnergy m hm p, -p)) +
        2 * shearedTensorSchwartz m hm ρHat gv
          (massShellCoordinates.symm (-onShellEnergy m hm p, -p))) = 0
    rw [shearedTensorSchwartz_apply, shearedTensorSchwartz_apply, hω_neg,
      hρ'_hat (-onShellEnergy m hm p - onShellEnergy m hm p), hgv_eq (-p), hω_neg]
    push_cast
    ring
  have hΦ_pos : cauchyMomentumAmp m hm ρ φ π (massShellEmbed m hm p) =
      (canonicalWaveScale : ℂ) *
        (-(2 * (Real.pi : ℂ) * (onShellEnergy m hm p : ℂ)) *
            PauliJordan.spatialInverseFourier φ (-p) +
          Complex.I * PauliJordan.spatialInverseFourier π (-p)) := by
    rw [hpos_coord]
    change (canonicalWaveScale : ℂ) *
      (shearedTensorSchwartz m hm ρ'Hat gu (massShellCoordinates.symm (onShellEnergy m hm p, p)) +
        2 * shearedTensorSchwartz m hm ρHat gv
          (massShellCoordinates.symm (onShellEnergy m hm p, p))) = _
    rw [shearedTensorSchwartz_apply, shearedTensorSchwartz_apply, sub_self,
      hρ'_hat 0, hρ_zero, hgv_eq p]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_add, one_mul]
    change (canonicalWaveScale : ℂ) *
      (2 * ((2 * (Real.pi : ℂ) * Complex.I * (onShellEnergy m hm p : ℂ)) *
        (((1 / (2 * Real.pi) : ℝ) : ℂ) * (classicalAmp1 φ p + classicalAmp0 m hm π p)))) = _
    rw [classicalAmp1_apply φ p, classicalAmp0_apply m hm π p]
    unfold invTwoOmega
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hω : (onShellEnergy m hm p : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm p).ne'
    push_cast
    field_simp [hpi, hω]
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [hΦ_neg, hΦ_pos, zero_sub]
  simp only [map_mul, map_add, map_neg, Complex.conj_ofReal, Complex.conj_ofNat, Complex.conj_I,
    PauliJordan.spatialInverseFourier_neg, starRingEnd_self_apply]
  have hsqrt_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsqrt_sq : (Real.sqrt (2 * Real.pi) : ℂ) ^ 2 = 2 * (Real.pi : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast; ring
  have hcscale : (canonicalWaveScale : ℂ) * (2 * (Real.pi : ℂ)) =
      (Real.sqrt (2 * Real.pi) : ℂ) := by
    rw [canonicalWaveScale, Complex.ofReal_div, Complex.ofReal_one, ← hsqrt_sq]
    field_simp [hsqrt_ne]
  have h1 : (-Complex.I) * -((canonicalWaveScale : ℂ) *
      (-(2 * (Real.pi : ℂ) * (onShellEnergy m hm p : ℂ)) *
          PauliJordan.spatialInverseFourier φ p +
        -Complex.I * PauliJordan.spatialInverseFourier π p)) =
      (canonicalWaveScale : ℂ) * PauliJordan.spatialInverseFourier π p -
        Complex.I * ((canonicalWaveScale : ℂ) * (2 * (Real.pi : ℂ))) *
          (onShellEnergy m hm p : ℂ) * PauliJordan.spatialInverseFourier φ p := by
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [h1, hcscale]

private theorem exists_normalizedTimeBump (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ : SchwartzMap ℝ ℝ, (∀ t : ℝ, ε / 2 ≤ |t| → ρ t = 0) ∧ ∫ t : ℝ, ρ t = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
  let bs : SchwartzMap ℝ ℝ := b.hasCompactSupport.toSchwartzMap b.contDiff
  have hb_int_pos : 0 < ∫ t : ℝ, bs t := by
    apply integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ))
      bs.continuous bs.integrable (fun t => b.nonneg)
    have h0 : bs 0 = 1 := b.one_of_mem_closedBall (by simp [b, Metric.mem_closedBall]; linarith)
    rw [h0]
    exact one_ne_zero
  refine ⟨(∫ t : ℝ, bs t)⁻¹ • bs, fun t ht => ?_, ?_⟩
  · change (∫ s : ℝ, bs s)⁻¹ * b t = 0
    have hz : b t = 0 :=
      b.zero_of_le_dist (by simpa only [b, dist_zero_right, Real.norm_eq_abs] using ht)
    rw [hz, mul_zero]
  · change (∫ t : ℝ, (∫ s : ℝ, bs s)⁻¹ * bs t) = 1
    rw [integral_const_mul, inv_mul_cancel₀ hb_int_pos.ne']

private def waveSliceZero (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    PauliJordan.SpatialSchwartz :=
  let F : SchwartzMap Momentum ℂ := massShellRestrictionSchwartz m hm f
  let Fconj : SchwartzMap Momentum ℂ :=
    SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap F
  let Fneg : SchwartzMap Momentum ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := Momentum)).toContinuousLinearEquiv F
  let phiHat : SchwartzMap Momentum ℂ :=
    (-Complex.I * (canonicalWaveScale : ℂ)) •
      SchwartzMap.smulLeftCLM ℂ
        (fun p : Momentum => ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ)) (Fconj - Fneg)
  SchwartzMap.postcompCLM Complex.reCLM
    (fourierInvCLM ℂ (SchwartzMap Momentum ℂ) phiHat)

private def waveTimeDerivSliceZero (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    PauliJordan.SpatialSchwartz :=
  let F : SchwartzMap Momentum ℂ := massShellRestrictionSchwartz m hm f
  let Fconj : SchwartzMap Momentum ℂ :=
    SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap F
  let Fneg : SchwartzMap Momentum ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := Momentum)).toContinuousLinearEquiv F
  let piHat : SchwartzMap Momentum ℂ :=
    ((canonicalWaveScale * Real.pi : ℝ) : ℂ) • (Fconj + Fneg)
  SchwartzMap.postcompCLM Complex.reCLM
    (fourierInvCLM ℂ (SchwartzMap Momentum ℂ) piHat)

private theorem fourierInv_conj_symm_isReal (g : SchwartzMap Momentum ℂ)
    (hsym : ∀ p : Momentum, g (-p) = conj (g p)) (x : Momentum) :
    ((fourierInvCLM ℂ (SchwartzMap Momentum ℂ) g) x).im = 0 := by
  have hconj : conj ((fourierInvCLM ℂ (SchwartzMap Momentum ℂ) g) x) =
      (fourierInvCLM ℂ (SchwartzMap Momentum ℂ) g) x := by
    change conj (fourierInv g x) = fourierInv g x
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', ← integral_conj]
    calc (∫ p : Momentum, conj (Complex.exp ((2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) * g p))
        = ∫ p : Momentum,
            Complex.exp ((2 * Real.pi * inner ℝ (-p) x : ℝ) * Complex.I) * g (-p) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
          dsimp only
          rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
            inner_neg_left, hsym p]
          congr 2
          push_cast
          ring
      _ = ∫ p : Momentum,
            Complex.exp ((2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) * g p :=
          integral_neg_eq_self
            (fun p : Momentum =>
              Complex.exp ((2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) * g p) volume
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

private theorem spatialInverseFourier_waveSliceZero (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (p : Momentum) :
    PauliJordan.spatialInverseFourier (waveSliceZero m hm f) p =
      Complex.I * (canonicalWaveScale : ℂ) *
        (invTwoOmega m hm p : ℂ) *
        (massShellRestrictionFn m hm f p - conj (massShellRestrictionFn m hm f (-p))) := by
  let F : SchwartzMap Momentum ℂ := massShellRestrictionSchwartz m hm f
  let Fconj : SchwartzMap Momentum ℂ :=
    SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap F
  let Fneg : SchwartzMap Momentum ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := Momentum)).toContinuousLinearEquiv F
  let phiHat : SchwartzMap Momentum ℂ :=
    (-Complex.I * (canonicalWaveScale : ℂ)) •
      SchwartzMap.smulLeftCLM ℂ
        (fun q : Momentum => (invTwoOmega m hm q : ℂ)) (Fconj - Fneg)
  have htg : Function.HasTemperateGrowth
      (fun q : Momentum => (invTwoOmega m hm q : ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp (invTwoOnShellEnergy_hasTemperateGrowth m hm)
  have hphiHat_apply (q : Momentum) :
      phiHat q = (-Complex.I * (canonicalWaveScale : ℂ)) *
        ((invTwoOmega m hm q : ℂ) * (conj (F q) - F (-q))) := by
    change (-Complex.I * (canonicalWaveScale : ℂ)) *
      (SchwartzMap.smulLeftCLM ℂ
        (fun r : Momentum => (invTwoOmega m hm r : ℂ)) (Fconj - Fneg) q) = _
    rw [SchwartzMap.smulLeftCLM_apply_apply htg]
    simp only [sub_apply, smul_eq_mul, Fconj, Fneg, SchwartzMap.postcompCLM_apply,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.coe_neg]
    rfl
  have hsym (q : Momentum) : phiHat (-q) = conj (phiHat q) := by
    rw [hphiHat_apply (-q), hphiHat_apply q]
    have hω : invTwoOmega m hm (-q) = invTwoOmega m hm q := by
      simp only [invTwoOmega, onShellEnergy, norm_neg]
    have hci : conj (-Complex.I) = Complex.I := by simp
    rw [hω, neg_neg]
    simp only [map_mul, map_sub, hci, Complex.conj_ofReal, starRingEnd_self_apply]
    ring
  have hpost : SchwartzMap.postcompCLM Complex.ofRealCLM (waveSliceZero m hm f) =
      fourierInvCLM ℂ (SchwartzMap Momentum ℂ) phiHat := by
    ext x
    change (((fourierInvCLM ℂ (SchwartzMap Momentum ℂ) phiHat x).re : ℝ) : ℂ) = _
    apply Complex.ext
    · simp
    · simp only [Complex.ofReal_im]
      exact (fourierInv_conj_symm_isReal phiHat hsym x).symm
  change fourierInv (SchwartzMap.postcompCLM Complex.ofRealCLM (waveSliceZero m hm f)) p = _
  rw [hpost]
  have hff : fourierInv (fourierInvCLM ℂ (SchwartzMap Momentum ℂ) phiHat) p = phiHat (-p) := by
    have hi := congrArg (fun u : SchwartzMap Momentum ℂ => u (-p))
      (FourierTransform.fourier_fourierInv_eq (F := SchwartzMap Momentum ℂ) phiHat)
    change fourier (fourierInvCLM ℂ (SchwartzMap Momentum ℂ) phiHat) (-p) = phiHat (-p) at hi
    rw [← hi, SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe,
      Real.fourierInv_eq', Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [inner_neg_right, smul_eq_mul]
    congr 3
    push_cast
    ring
  rw [hff, hphiHat_apply (-p)]
  have hω : invTwoOmega m hm (-p) = invTwoOmega m hm p := by
    simp only [invTwoOmega, onShellEnergy, norm_neg]
  rw [hω, neg_neg]
  change (-Complex.I * (canonicalWaveScale : ℂ)) *
    ((invTwoOmega m hm p : ℂ) *
      (conj (massShellRestrictionFn m hm f (-p)) - massShellRestrictionFn m hm f p)) = _
  ring

private theorem spatialInverseFourier_waveTimeDerivSliceZero (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (p : Momentum) :
    PauliJordan.spatialInverseFourier (waveTimeDerivSliceZero m hm f) p =
      ((canonicalWaveScale * Real.pi : ℝ) : ℂ) *
        (conj (massShellRestrictionFn m hm f (-p)) + massShellRestrictionFn m hm f p) := by
  let F : SchwartzMap Momentum ℂ := massShellRestrictionSchwartz m hm f
  let Fconj : SchwartzMap Momentum ℂ :=
    SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap F
  let Fneg : SchwartzMap Momentum ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := Momentum)).toContinuousLinearEquiv F
  let piHat : SchwartzMap Momentum ℂ :=
    ((canonicalWaveScale * Real.pi : ℝ) : ℂ) • (Fconj + Fneg)
  have hpiHat_apply (q : Momentum) :
      piHat q = ((canonicalWaveScale * Real.pi : ℝ) : ℂ) * (conj (F q) + F (-q)) := by
    simp only [piHat, smul_apply, add_apply, smul_eq_mul, Fconj, Fneg,
      SchwartzMap.postcompCLM_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
      Function.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.coe_neg]
    rfl
  have hsym (q : Momentum) : piHat (-q) = conj (piHat q) := by
    rw [hpiHat_apply (-q), hpiHat_apply q, neg_neg, map_mul, map_add,
      Complex.conj_ofReal, starRingEnd_self_apply]
    ring
  have hpost : SchwartzMap.postcompCLM Complex.ofRealCLM (waveTimeDerivSliceZero m hm f) =
      fourierInvCLM ℂ (SchwartzMap Momentum ℂ) piHat := by
    ext x
    change (((fourierInvCLM ℂ (SchwartzMap Momentum ℂ) piHat x).re : ℝ) : ℂ) = _
    apply Complex.ext
    · simp
    · simp only [Complex.ofReal_im]
      exact (fourierInv_conj_symm_isReal piHat hsym x).symm
  change fourierInv
      (SchwartzMap.postcompCLM Complex.ofRealCLM (waveTimeDerivSliceZero m hm f)) p = _
  rw [hpost]
  have hff : fourierInv (fourierInvCLM ℂ (SchwartzMap Momentum ℂ) piHat) p = piHat (-p) := by
    have hi := congrArg (fun u : SchwartzMap Momentum ℂ => u (-p))
      (FourierTransform.fourier_fourierInv_eq (F := SchwartzMap Momentum ℂ) piHat)
    change fourier (fourierInvCLM ℂ (SchwartzMap Momentum ℂ) piHat) (-p) = piHat (-p) at hi
    rw [← hi, SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe,
      Real.fourierInv_eq', Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [inner_neg_right, smul_eq_mul]
    congr 3
    push_cast
    ring
  rw [hff, hpiHat_apply (-p), neg_neg]
  rfl

private theorem massShellRestrictionFn_eq_of_waveSlices (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (p : Momentum) :
    massShellRestrictionFn m hm f p =
      (canonicalWaveScale : ℂ) *
          PauliJordan.spatialInverseFourier (waveTimeDerivSliceZero m hm f) p -
        Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) * (onShellEnergy m hm p : ℂ) *
          PauliJordan.spatialInverseFourier (waveSliceZero m hm f) p := by
  rw [spatialInverseFourier_waveTimeDerivSliceZero, spatialInverseFourier_waveSliceZero]
  unfold invTwoOmega
  have hsqrt_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsqrt_sq : (Real.sqrt (2 * Real.pi) : ℂ) ^ 2 = 2 * (Real.pi : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast; ring
  have hω : (onShellEnergy m hm p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm p).ne'
  have hc1 : (canonicalWaveScale : ℂ) * ((canonicalWaveScale * Real.pi : ℝ) : ℂ) = 1 / 2 := by
    rw [canonicalWaveScale]
    push_cast
    rw [show (1 / (Real.sqrt (2 * Real.pi) : ℂ)) *
        ((1 / (Real.sqrt (2 * Real.pi) : ℂ)) * (Real.pi : ℂ)) =
      (Real.pi : ℂ) / (Real.sqrt (2 * Real.pi) : ℂ) ^ 2 by ring, hsqrt_sq]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    field_simp [hpi]
  have hc2 : -(Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) * (onShellEnergy m hm p : ℂ) *
      (Complex.I * (canonicalWaveScale : ℂ) * ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ))) =
      1 / 2 := by
    rw [canonicalWaveScale]
    push_cast
    field_simp [hsqrt_ne, hω]
    ring_nf
    simp only [Complex.I_sq]
    ring
  set A : ℂ := conj (massShellRestrictionFn m hm f (-p)) + massShellRestrictionFn m hm f p
  set B : ℂ := massShellRestrictionFn m hm f p - conj (massShellRestrictionFn m hm f (-p))
  have hrhs :
      (canonicalWaveScale : ℂ) * (((canonicalWaveScale * Real.pi : ℝ) : ℂ) * A) -
        Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) * (onShellEnergy m hm p : ℂ) *
          (Complex.I * (canonicalWaveScale : ℂ) *
            ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) * B) =
      ((canonicalWaveScale : ℂ) * ((canonicalWaveScale * Real.pi : ℝ) : ℂ)) * A +
        (-(Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) * (onShellEnergy m hm p : ℂ) *
          (Complex.I * (canonicalWaveScale : ℂ) *
            ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ)))) * B := by ring
  rw [hrhs, hc1, hc2]
  dsimp only [A, B]
  ring

end RouteACauchyRealization

section RouteALogCutoffAndSlobodeckij

open FourierTransform LineDeriv
open scoped ENNReal ContDiff

private theorem eventuallyEq_iteratedFDeriv_eq {f g : ℝ → ℝ} {x : ℝ} (n : ℕ)
    (h : f =ᶠ[𝓝 x] g) : iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
  have h1 : ∀ k : ℕ, iteratedFDeriv ℝ k f =ᶠ[𝓝 x] iteratedFDeriv ℝ k g := by
    intro k
    induction k with
    | zero =>
      filter_upwards [h] with y hy
      ext; simp [iteratedFDeriv_zero_apply, hy]
    | succ k ih =>
      filter_upwards [eventually_eventually_nhds.mpr ih] with y hy
      have hy' : iteratedFDeriv ℝ k f =ᶠ[𝓝 y] iteratedFDeriv ℝ k g := hy
      ext
      rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left, hy'.fderiv_eq]
  exact (h1 n).self_of_nhds

private theorem hasTemperateGrowth_of_contDiff_const_outside (g : ℝ → ℝ)
    (hg : ContDiff ℝ ∞ g) (a b c₁ c₂ : ℝ)
    (ha : ∀ x : ℝ, x ≤ a → g x = c₁) (hb : ∀ x : ℝ, b ≤ x → g x = c₂) :
    Function.HasTemperateGrowth g := by
  refine ⟨hg, fun n => ?_⟩
  let lo : ℝ := min a b
  let hi : ℝ := max a b
  have hcont : ContinuousOn (fun x : ℝ => ‖iteratedFDeriv ℝ n g x‖) (Set.Icc lo hi) :=
    ((hg.continuous_iteratedFDeriv (by simp)).norm).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let C : ℝ := max (max M 0) (max ‖c₁‖ ‖c₂‖)
  refine ⟨0, C, fun x => ?_⟩
  rw [pow_zero, mul_one]
  by_cases hlt : x < lo
  · have hev : g =ᶠ[𝓝 x] fun _ : ℝ => c₁ :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun y hy =>
        ha y ((le_of_lt hy).trans (min_le_left a b))
    rw [eventuallyEq_iteratedFDeriv_eq n hev]
    cases n with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact (le_max_left ‖c₁‖ ‖c₂‖).trans (le_max_right _ _)
    | succ k =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]
      exact (le_max_right M 0).trans (le_max_left _ _)
  · by_cases hgt : hi < x
    · have hev : g =ᶠ[𝓝 x] fun _ : ℝ => c₂ :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun y hy =>
          hb y ((le_max_right a b).trans (le_of_lt hy))
      rw [eventuallyEq_iteratedFDeriv_eq n hev]
      cases n with
      | zero =>
        rw [norm_iteratedFDeriv_zero]
        exact (le_max_right ‖c₁‖ ‖c₂‖).trans (le_max_right _ _)
      | succ k =>
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]
        exact (le_max_right M 0).trans (le_max_left _ _)
    · push Not at hlt hgt
      have hmx := hM x ⟨hlt, hgt⟩
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hmx
      exact hmx.trans ((le_max_left M 0).trans (le_max_left _ _))

private def psiCut (s : ℝ) : ℝ := 1 - Real.smoothTransition s

private theorem psiCut_contDiff : ContDiff ℝ ∞ psiCut :=
  contDiff_const.sub Real.smoothTransition.contDiff

private theorem psiCut_eq_one_of_nonpos {s : ℝ} (hs : s ≤ 0) : psiCut s = 1 := by
  simp only [psiCut, Real.smoothTransition.zero_of_nonpos hs, sub_zero]

private theorem psiCut_eq_zero_of_one_le {s : ℝ} (hs : 1 ≤ s) : psiCut s = 0 := by
  simp only [psiCut, Real.smoothTransition.one_of_one_le hs, sub_self]

private theorem psiCut_nonneg (s : ℝ) : 0 ≤ psiCut s :=
  sub_nonneg.mpr (Real.smoothTransition.le_one s)

private theorem psiCut_le_one (s : ℝ) : psiCut s ≤ 1 :=
  sub_le_self 1 (Real.smoothTransition.nonneg s)

private theorem deriv_smoothTransition_eq_zero_of_nonpos {s : ℝ} (hs : s ≤ 0) :
    deriv Real.smoothTransition s = 0 := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).continuous_deriv le_rfl
  have hlt : ∀ t : ℝ, t < 0 → deriv Real.smoothTransition t = 0 := fun t ht => by
    have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ : ℝ => (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds ht) fun y hy =>
        Real.smoothTransition.zero_of_nonpos hy.le
    rw [hev.deriv_eq, deriv_const]
  rcases hs.lt_or_eq with h | rfl
  · exact hlt s h
  · have hmem : (0 : ℝ) ∈ closure (Set.Iio (0 : ℝ)) := by
      have hcl : closure (Set.Iio (0 : ℝ)) = Set.Iic (0 : ℝ) := closure_Iio (0 : ℝ)
      rw [hcl]; exact Set.mem_Iic.mpr le_rfl
    exact hcont.continuousAt.continuousWithinAt.eq_const_of_mem_closure hmem hlt

private theorem deriv_smoothTransition_eq_zero_of_one_le {s : ℝ} (hs : 1 ≤ s) :
    deriv Real.smoothTransition s = 0 := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).continuous_deriv le_rfl
  have hgt : ∀ t : ℝ, 1 < t → deriv Real.smoothTransition t = 0 := fun t ht => by
    have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ : ℝ => (1 : ℝ) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun y hy =>
        Real.smoothTransition.one_of_one_le hy.le
    rw [hev.deriv_eq, deriv_const]
  rcases hs.lt_or_eq with h | rfl
  · exact hgt s h
  · have hmem : (1 : ℝ) ∈ closure (Set.Ioi (1 : ℝ)) := by
      have hcl : closure (Set.Ioi (1 : ℝ)) = Set.Ici (1 : ℝ) := closure_Ioi (1 : ℝ)
      rw [hcl]; exact Set.mem_Ici.mpr le_rfl
    exact hcont.continuousAt.continuousWithinAt.eq_const_of_mem_closure hmem hgt

private theorem exists_smoothTransition_deriv_bounds :
    ∃ L₁ L₂ : ℝ, 0 ≤ L₁ ∧ 0 ≤ L₂ ∧
      (∀ s : ℝ, |deriv Real.smoothTransition s| ≤ L₁) ∧
      (∀ s : ℝ, |deriv (deriv Real.smoothTransition) s| ≤ L₂) ∧
      (∀ a b : ℝ, |psiCut b - psiCut a| ≤ L₁ * |b - a|) ∧
      (∀ a b : ℝ,
        |deriv Real.smoothTransition b - deriv Real.smoothTransition a| ≤ L₂ * |b - a|) := by
  have hc1 : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
    (contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).2
  have hc2 : ContDiff ℝ ∞ (deriv (deriv Real.smoothTransition)) :=
    (contDiff_infty_iff_deriv.mp hc1).2
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc1.continuous.norm.continuousOn (s := Set.Icc (0 : ℝ) 1))
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc2.continuous.norm.continuousOn (s := Set.Icc (0 : ℝ) 1))
  let L₁ : ℝ := max M₁ 0
  let L₂ : ℝ := max M₂ 0
  have hb1 (s : ℝ) : |deriv Real.smoothTransition s| ≤ L₁ := by
    by_cases h0 : s ≤ 0
    · rw [deriv_smoothTransition_eq_zero_of_nonpos h0, abs_zero]; exact le_max_right _ _
    · by_cases h1 : 1 ≤ s
      · rw [deriv_smoothTransition_eq_zero_of_one_le h1, abs_zero]; exact le_max_right _ _
      · push Not at h0 h1
        have hm := hM₁ s ⟨h0.le, h1.le⟩
        rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs] at hm
        exact hm.trans (le_max_left _ _)
  have hb2 (s : ℝ) : |deriv (deriv Real.smoothTransition) s| ≤ L₂ := by
    by_cases h0 : s < 0
    · have hev : deriv Real.smoothTransition =ᶠ[𝓝 s] fun _ : ℝ => (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds h0) fun y hy =>
          deriv_smoothTransition_eq_zero_of_nonpos hy.le
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _
    · by_cases h1 : 1 < s
      · have hev : deriv Real.smoothTransition =ᶠ[𝓝 s] fun _ : ℝ => (0 : ℝ) :=
          Filter.eventuallyEq_of_mem (Ioi_mem_nhds h1) fun y hy =>
            deriv_smoothTransition_eq_zero_of_one_le hy.le
        rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _
      · push Not at h0 h1
        have hm := hM₂ s ⟨h0, h1⟩
        rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs] at hm
        exact hm.trans (le_max_left _ _)
  refine ⟨L₁, L₂, le_max_right _ _, le_max_right _ _, hb1, hb2, ?_, ?_⟩
  · intro a b
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (psiCut_contDiff.differentiable (by simp) x))
      (fun x _ => by
        have hd : deriv psiCut x = -deriv Real.smoothTransition x := by
          have h1 : HasDerivAt psiCut (0 - deriv Real.smoothTransition x) x :=
            (hasDerivAt_const x (1 : ℝ)).sub
              (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable
                (by simp) x).hasDerivAt)
          simpa only [zero_sub] using h1.deriv
        rw [hd, Real.norm_eq_abs, abs_neg]
        exact hb1 x)
      convex_univ (mem_univ a) (mem_univ b)
    simpa only [Real.norm_eq_abs] using hmv
  · intro a b
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (hc1.differentiable (by simp) x))
      (fun x _ => by simpa only [Real.norm_eq_abs] using hb2 x)
      convex_univ (mem_univ a) (mem_univ b)
    simpa only [Real.norm_eq_abs] using hmv

private def cutScale (n : ℕ) : ℝ := (n : ℝ) + 2

private def invCutScale (n : ℕ) : ℝ := (cutScale n)⁻¹

private def cutLogArg (n : ℕ) (x : ℝ) : ℝ := Real.log x / cutScale n + 2

private theorem cutScale_ge_two (n : ℕ) : 2 ≤ cutScale n := by
  unfold cutScale; linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem cutScale_pos (n : ℕ) : 0 < cutScale n := by
  linarith [cutScale_ge_two n]

private theorem invCutScale_nonneg (n : ℕ) : 0 ≤ invCutScale n :=
  inv_nonneg.mpr (cutScale_pos n).le

private def rightCut (n : ℕ) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else Real.smoothTransition (cutLogArg n x)

private def leftCut (n : ℕ) (x : ℝ) : ℝ := rightCut n (-x)

private def edgeCut (n : ℕ) (x : ℝ) : ℝ := 1 - rightCut n x - leftCut n x

private def xDerivRightCut (n : ℕ) (x : ℝ) : ℝ := x * deriv (rightCut n) x

private theorem rightCut_eq_zero_of_le (n : ℕ) {x : ℝ}
    (hx : x ≤ Real.exp (-2 * cutScale n)) : rightCut n x = 0 := by
  unfold rightCut
  split_ifs with h0
  · rfl
  · push Not at h0
    apply Real.smoothTransition.zero_of_nonpos
    have hlog : Real.log x ≤ -2 * cutScale n := by
      rw [← Real.log_exp (-2 * cutScale n)]
      exact Real.log_le_log h0 hx
    have hN := cutScale_pos n
    have heq : cutLogArg n x = (Real.log x + 2 * cutScale n) / cutScale n := by
      unfold cutLogArg; field_simp [hN.ne']
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hN.le

private theorem rightCut_eq_one_of_ge (n : ℕ) {x : ℝ}
    (hx : Real.exp (-cutScale n) ≤ x) : rightCut n x = 1 := by
  have hpos : 0 < x := (Real.exp_pos _).trans_le hx
  unfold rightCut
  simp only [not_le.mpr hpos, ↓reduceIte]
  apply Real.smoothTransition.one_of_one_le
  have hlog : -cutScale n ≤ Real.log x := by
    rw [← Real.log_exp (-cutScale n)]
    exact Real.log_le_log (Real.exp_pos _) hx
  have hN := cutScale_pos n
  apply sub_nonneg.mp
  have heq : cutLogArg n x - 1 = (Real.log x + cutScale n) / cutScale n := by
    unfold cutLogArg; field_simp [hN.ne']; ring
  rw [heq]
  exact div_nonneg (by linarith) hN.le

private theorem rightCut_nonneg (n : ℕ) (x : ℝ) : 0 ≤ rightCut n x := by
  unfold rightCut
  split_ifs
  · exact le_rfl
  · exact Real.smoothTransition.nonneg _

private theorem rightCut_le_one (n : ℕ) (x : ℝ) : rightCut n x ≤ 1 := by
  unfold rightCut
  split_ifs
  · exact zero_le_one
  · exact Real.smoothTransition.le_one _

private theorem rightCut_contDiff (n : ℕ) : ContDiff ℝ ∞ (rightCut n) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hlt : x < Real.exp (-2 * cutScale n)
  · have hev : rightCut n =ᶠ[𝓝 x] fun _ : ℝ => (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun y hy =>
        rightCut_eq_zero_of_le n hy.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push Not at hlt
    have hpos : 0 < x := (Real.exp_pos _).trans_le hlt
    have hev : rightCut n =ᶠ[𝓝 x] fun y : ℝ => Real.smoothTransition (cutLogArg n y) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hpos) fun y hy => by
        simp only [rightCut, not_le.mpr hy.out, ↓reduceIte]
    have hc : ContDiffAt ℝ ∞ (fun y : ℝ => Real.smoothTransition (cutLogArg n y)) x :=
      Real.smoothTransition.contDiff.contDiffAt.comp x
        (((Real.contDiffAt_log.mpr hpos.ne').div_const (cutScale n)).add contDiffAt_const)
    exact hc.congr_of_eventuallyEq hev

private theorem rightCut_hasTemperateGrowth (n : ℕ) :
    Function.HasTemperateGrowth (rightCut n) :=
  hasTemperateGrowth_of_contDiff_const_outside (rightCut n) (rightCut_contDiff n)
    (Real.exp (-2 * cutScale n)) (Real.exp (-cutScale n)) 0 1
    (fun _ hx => rightCut_eq_zero_of_le n hx)
    (fun _ hx => rightCut_eq_one_of_ge n hx)

private theorem leftCut_contDiff (n : ℕ) : ContDiff ℝ ∞ (leftCut n) :=
  (rightCut_contDiff n).comp contDiff_neg

private theorem leftCut_hasTemperateGrowth (n : ℕ) :
    Function.HasTemperateGrowth (leftCut n) :=
  (rightCut_hasTemperateGrowth n).comp (-ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth

private theorem leftCut_eq_zero_of_ge (n : ℕ) {x : ℝ}
    (hx : -Real.exp (-2 * cutScale n) ≤ x) : leftCut n x = 0 :=
  rightCut_eq_zero_of_le n (by linarith)

private theorem edgeCut_contDiff (n : ℕ) : ContDiff ℝ ∞ (edgeCut n) :=
  (contDiff_const.sub (rightCut_contDiff n)).sub (leftCut_contDiff n)

private theorem edgeCut_hasTemperateGrowth (n : ℕ) :
    Function.HasTemperateGrowth (edgeCut n) :=
  ((Function.HasTemperateGrowth.const 1).sub (rightCut_hasTemperateGrowth n)).sub
    (leftCut_hasTemperateGrowth n)

private theorem edgeCut_even (n : ℕ) (x : ℝ) : edgeCut n (-x) = edgeCut n x := by
  simp only [edgeCut, leftCut, neg_neg]
  ring

private theorem edgeCut_eq_psiCut_of_pos (n : ℕ) {x : ℝ} (hx : 0 < x) :
    edgeCut n x = psiCut (cutLogArg n x) := by
  have hl : leftCut n x = 0 := by
    apply leftCut_eq_zero_of_ge n
    linarith [Real.exp_pos (-2 * cutScale n)]
  simp only [edgeCut, hl, sub_zero, rightCut, not_le.mpr hx, ↓reduceIte, psiCut]

private theorem edgeCut_eq_zero_of_ge (n : ℕ) {x : ℝ} (hx : Real.exp (-cutScale n) ≤ |x|) :
    edgeCut n x = 0 := by
  rcases le_or_gt 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at hx
    have hr : rightCut n x = 1 := rightCut_eq_one_of_ge n hx
    have hl : leftCut n x = 0 :=
      leftCut_eq_zero_of_ge n (by linarith [Real.exp_pos (-2 * cutScale n)])
    simp only [edgeCut, hr, hl, sub_self]
  · rw [abs_of_neg h0] at hx
    rw [← edgeCut_even n x]
    have hr : rightCut n (-x) = 1 := rightCut_eq_one_of_ge n hx
    have hl : leftCut n (-x) = 0 :=
      leftCut_eq_zero_of_ge n (by linarith [Real.exp_pos (-2 * cutScale n)])
    simp only [edgeCut, hr, hl, sub_self]

private theorem edgeCut_abs_le_one (n : ℕ) (x : ℝ) : |edgeCut n x| ≤ 1 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [← edgeCut_even n x, edgeCut_eq_psiCut_of_pos n (neg_pos.mpr h),
      abs_of_nonneg (psiCut_nonneg _)]
    exact psiCut_le_one _
  · have hr : rightCut n 0 = 0 := rightCut_eq_zero_of_le n (Real.exp_pos _).le
    have hl : leftCut n 0 = 0 := by simpa only [leftCut, neg_zero] using hr
    simp only [edgeCut, hr, hl, sub_zero, abs_one, le_rfl]
  · rw [edgeCut_eq_psiCut_of_pos n h, abs_of_nonneg (psiCut_nonneg _)]
    exact psiCut_le_one _

private theorem edgeCut_tendsto_zero (x : ℝ) (hx : x ≠ 0) :
    Tendsto (fun n : ℕ => edgeCut n x) atTop (𝓝 0) := by
  have habs : 0 < |x| := abs_pos.mpr hx
  have hlim : Tendsto (fun n : ℕ => Real.exp (-cutScale n)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun n : ℕ => -cutScale n) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact Real.tendsto_exp_atBot.comp hneg
  have hev : ∀ᶠ n : ℕ in atTop, edgeCut n x = 0 := by
    filter_upwards [hlim.eventually (gt_mem_nhds habs)] with n hn
    exact edgeCut_eq_zero_of_ge n hn.le
  exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)

private theorem deriv_rightCut_eq (n : ℕ) (x : ℝ) :
    deriv (rightCut n) x =
      if x ≤ 0 then 0 else deriv Real.smoothTransition (cutLogArg n x) * invCutScale n / x := by
  split_ifs with h0
  · have hev : rightCut n =ᶠ[𝓝 x] fun _ : ℝ => (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds (h0.trans_lt (Real.exp_pos _))) fun y hy =>
        rightCut_eq_zero_of_le n hy.le
    rw [hev.deriv_eq, deriv_const]
  · push Not at h0
    have hev : rightCut n =ᶠ[𝓝 x] fun y : ℝ => Real.smoothTransition (cutLogArg n y) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds h0) fun y hy => by
        simp only [rightCut, not_le.mpr hy.out, ↓reduceIte]
    rw [hev.deriv_eq]
    have hd1 : HasDerivAt (cutLogArg n) (x⁻¹ / cutScale n) x := by
      change HasDerivAt (fun y : ℝ => Real.log y / cutScale n + 2) (x⁻¹ / cutScale n) x
      exact ((Real.hasDerivAt_log h0.ne').div_const (cutScale n)).add_const 2
    have hd2 : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition (cutLogArg n x)) (cutLogArg n x) :=
      ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable
        (by simp) _).hasDerivAt
    change deriv (Real.smoothTransition ∘ cutLogArg n) x = _
    rw [(hd2.comp x hd1).deriv]
    unfold invCutScale
    field_simp [h0.ne', (cutScale_pos n).ne']

private theorem xDerivRightCut_eq (n : ℕ) (x : ℝ) :
    xDerivRightCut n x =
      if x ≤ 0 then 0 else deriv Real.smoothTransition (cutLogArg n x) * invCutScale n := by
  unfold xDerivRightCut
  rw [deriv_rightCut_eq]
  split_ifs with h0
  · simp
  · push Not at h0
    field_simp [h0.ne']

private theorem xDerivRightCut_contDiff (n : ℕ) : ContDiff ℝ ∞ (xDerivRightCut n) :=
  contDiff_id.mul (contDiff_infty_iff_deriv.mp (rightCut_contDiff n)).2

private theorem xDerivRightCut_eq_zero_of_le (n : ℕ) {x : ℝ}
    (hx : x ≤ Real.exp (-2 * cutScale n)) : xDerivRightCut n x = 0 := by
  rw [xDerivRightCut_eq]
  split_ifs with h0
  · rfl
  · push Not at h0
    have hlog : Real.log x ≤ -2 * cutScale n := by
      rw [← Real.log_exp (-2 * cutScale n)]
      exact Real.log_le_log h0 hx
    have hN := cutScale_pos n
    have harg : cutLogArg n x ≤ 0 := by
      have heq : cutLogArg n x = (Real.log x + 2 * cutScale n) / cutScale n := by
        unfold cutLogArg; field_simp [hN.ne']
      rw [heq]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hN.le
    rw [deriv_smoothTransition_eq_zero_of_nonpos harg, zero_mul]

private theorem xDerivRightCut_eq_zero_of_ge (n : ℕ) {x : ℝ}
    (hx : Real.exp (-cutScale n) ≤ x) : xDerivRightCut n x = 0 := by
  have hpos : 0 < x := (Real.exp_pos _).trans_le hx
  rw [xDerivRightCut_eq]
  simp only [not_le.mpr hpos, ↓reduceIte]
  have hlog : -cutScale n ≤ Real.log x := by
    rw [← Real.log_exp (-cutScale n)]
    exact Real.log_le_log (Real.exp_pos _) hx
  have hN := cutScale_pos n
  have harg : 1 ≤ cutLogArg n x := by
    apply sub_nonneg.mp
    have heq : cutLogArg n x - 1 = (Real.log x + cutScale n) / cutScale n := by
      unfold cutLogArg; field_simp [hN.ne']; ring
    rw [heq]
    exact div_nonneg (by linarith) hN.le
  rw [deriv_smoothTransition_eq_zero_of_one_le harg, zero_mul]

private theorem xDerivRightCut_hasTemperateGrowth (n : ℕ) :
    Function.HasTemperateGrowth (xDerivRightCut n) :=
  hasTemperateGrowth_of_contDiff_const_outside (xDerivRightCut n) (xDerivRightCut_contDiff n)
    (Real.exp (-2 * cutScale n)) (Real.exp (-cutScale n)) 0 0
    (fun _ hx => xDerivRightCut_eq_zero_of_le n hx)
    (fun _ hx => xDerivRightCut_eq_zero_of_ge n hx)

private def invMulSqrt (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 / (t * Real.sqrt t))

private def invAddSq (s a : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 / (s + a) ^ 2)

private theorem setLIntegral_Ioi_eq_iSup_Ioc (a : ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ t in Set.Ioi a, f t) = ⨆ k : ℕ, ∫⁻ t in Set.Ioc a (a + (k : ℝ) + 1), f t := by
  have hmono : Monotone (fun k : ℕ => Set.indicator (Set.Ioc a (a + (k : ℝ) + 1)) f) :=
    fun i j hij t => Set.indicator_le_indicator_of_subset
      (Set.Ioc_subset_Ioc_right (by have : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij; linarith))
      (fun _ => bot_le) t
  have hsup : Set.indicator (Set.Ioi a) f =
      ⨆ k : ℕ, Set.indicator (Set.Ioc a (a + (k : ℝ) + 1)) f := by
    funext t
    rw [iSup_apply]
    by_cases ht : a < t
    · rw [Set.indicator_of_mem ht]
      obtain ⟨k₀, hk₀⟩ := exists_nat_gt (t - a)
      refine le_antisymm (le_iSup_of_le k₀ ?_) (iSup_le fun k => ?_)
      · rw [Set.indicator_of_mem (show t ∈ Set.Ioc a (a + (k₀ : ℝ) + 1) from ⟨ht, by linarith⟩)]
      · by_cases hk : t ∈ Set.Ioc a (a + (k : ℝ) + 1)
        · rw [Set.indicator_of_mem hk]
        · rw [Set.indicator_of_notMem hk]; exact bot_le
    · rw [Set.indicator_of_notMem ht]
      symm
      change (⨆ k : ℕ, Set.indicator (Set.Ioc a (a + (k : ℝ) + 1)) f t) = ⊥
      rw [iSup_eq_bot]
      intro k
      rw [Set.indicator_of_notMem (fun h : t ∈ Set.Ioc a (a + (k : ℝ) + 1) => ht h.1)]
      rfl
  rw [← lintegral_indicator measurableSet_Ioi, hsup]
  simp_rw [iSup_apply]
  rw [lintegral_iSup (fun k => hf.indicator measurableSet_Ioc) hmono]
  refine iSup_congr fun k => lintegral_indicator measurableSet_Ioc f

private theorem lintegral_invMulSqrt_le (a : ℝ) (ha : 0 < a) :
    ENNReal.ofReal (Real.sqrt a) * (∫⁻ t in Set.Ioi a, invMulSqrt t) ≤ ENNReal.ofReal 2 := by
  have hmeas : Measurable invMulSqrt := ENNReal.measurable_ofReal.comp
    (measurable_const.div (measurable_id.mul Real.continuous_sqrt.measurable))
  rw [setLIntegral_Ioi_eq_iSup_Ioc a invMulSqrt hmeas, ENNReal.mul_iSup]
  refine iSup_le fun k => ?_
  let b : ℝ := a + (k : ℝ) + 1
  have hab : a ≤ b := by dsimp only [b]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hcont : ContinuousOn (fun t : ℝ => 1 / (t * Real.sqrt t)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine continuousOn_const.div (continuousOn_id.mul Real.continuous_sqrt.continuousOn) ?_
    intro t ht
    have htpos : 0 < t := ha.trans_le ht.1
    exact (mul_pos htpos (Real.sqrt_pos.mpr htpos)).ne'
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ => -(2 / Real.sqrt s)) (1 / (t * Real.sqrt t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have htpos : 0 < t := ha.trans_le ht.1
    have hsq : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr htpos).ne'
    have hd1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := by
      simpa only [one_div] using Real.hasDerivAt_sqrt htpos.ne'
    have hd3 := (hd1.inv hsq).const_mul (-(2 : ℝ))
    change HasDerivAt (fun s : ℝ => -(2 : ℝ) * (Real.sqrt s)⁻¹) _ t at hd3
    have heq : (fun s : ℝ => -(2 : ℝ) * (Real.sqrt s)⁻¹) = fun s => -(2 / Real.sqrt s) := by
      funext s; ring
    rw [heq] at hd3
    refine hd3.congr_deriv ?_
    rw [Real.sq_sqrt htpos.le]
    field_simp [htpos.ne', hsq]
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hIntOn : IntegrableOn (fun t : ℝ => 1 / (t * Real.sqrt t)) (Set.Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hcont.intervalIntegrable
  change ENNReal.ofReal (Real.sqrt a) *
      (∫⁻ t in Set.Ioc a b, ENNReal.ofReal (1 / (t * Real.sqrt t))) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hIntOn
    (Filter.Eventually.of_forall fun t => by
      change 0 ≤ 1 / (t * Real.sqrt t)
      by_cases ht : 0 < t
      · positivity
      · push Not at ht; rw [Real.sqrt_eq_zero_of_nonpos ht, mul_zero, div_zero]),
    ← intervalIntegral.integral_of_le hab, hint,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg a)]
  apply ENNReal.ofReal_le_ofReal
  have hbpos : 0 < Real.sqrt b := Real.sqrt_pos.mpr (ha.trans_le hab)
  have hapos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have h1 : -(2 / Real.sqrt b) - -(2 / Real.sqrt a) ≤ 2 / Real.sqrt a := by
    have : 0 < 2 / Real.sqrt b := by positivity
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hapos.le
  rw [mul_div_cancel₀ _ hapos.ne'] at h2
  exact h2

private theorem lintegral_invAddSq_le (s : ℝ) (hs : 0 < s) :
    ∫⁻ a in Set.Ioi (0 : ℝ), invAddSq s a ≤ ENNReal.ofReal (1 / s) := by
  have hmeas : Measurable (invAddSq s) := ENNReal.measurable_ofReal.comp
    (measurable_const.div ((measurable_const.add measurable_id).pow_const 2))
  rw [setLIntegral_Ioi_eq_iSup_Ioc 0 (invAddSq s) hmeas]
  refine iSup_le fun k => ?_
  let b : ℝ := 0 + (k : ℝ) + 1
  have hb0 : (0 : ℝ) ≤ b := by dsimp only [b]; positivity
  have hcont : ContinuousOn (fun a : ℝ => 1 / (s + a) ^ 2) (Set.uIcc 0 b) := by
    rw [Set.uIcc_of_le hb0]
    refine continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2) ?_
    intro a ha
    have ha1 : 0 ≤ a := ha.1
    have hpos : 0 < s + a := by linarith
    exact pow_ne_zero 2 hpos.ne'
  have hderiv : ∀ a ∈ Set.uIcc 0 b,
      HasDerivAt (fun x : ℝ => -(1 / (s + x))) (1 / (s + a) ^ 2) a := by
    intro a ha
    rw [Set.uIcc_of_le hb0] at ha
    have ha1 : 0 ≤ a := ha.1
    have hpos : 0 < s + a := by linarith
    have hd3 := (((hasDerivAt_id a).const_add s).inv hpos.ne').neg
    change HasDerivAt (fun x : ℝ => -((s + x)⁻¹)) _ a at hd3
    have heq : (fun x : ℝ => -((s + x)⁻¹)) = fun x => -(1 / (s + x)) := by
      funext x; simp only [one_div]
    rw [heq] at hd3
    refine hd3.congr_deriv ?_
    dsimp only [id_eq]
    field_simp [hpos.ne']
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hIntOn : IntegrableOn (fun a : ℝ => 1 / (s + a) ^ 2) (Set.Ioc 0 b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb0).mp hcont.intervalIntegrable
  change (∫⁻ a in Set.Ioc 0 b, ENNReal.ofReal (1 / (s + a) ^ 2)) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hIntOn
    (Filter.Eventually.of_forall fun _ => by positivity),
    ← intervalIntegral.integral_of_le hb0, hint]
  apply ENNReal.ofReal_le_ofReal
  have hsb : 0 < 1 / (s + b) := by positivity
  rw [add_zero]
  linarith

private theorem log_one_add_le_four_fourth_root {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ 4 * Real.sqrt (Real.sqrt (1 + t)) := by
  let s : ℝ := Real.sqrt (Real.sqrt (1 + t))
  have h1t : 0 < 1 + t := by linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h1t)
  have hs4 : s ^ 4 = 1 + t := by
    have h2 : s ^ 2 = Real.sqrt (1 + t) := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = Real.sqrt (1 + t) ^ 2 := by rw [h2]
      _ = 1 + t := Real.sq_sqrt h1t.le
  have hlog_le : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs_pos).trans (by linarith)
  calc Real.log (1 + t) = Real.log (s ^ 4) := by rw [hs4]
    _ = 4 * Real.log s := by rw [Real.log_pow]; norm_num
    _ ≤ 4 * s := by linarith

private def slobodeckijIntegrand (k : ℝ → ℝ) (r h : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((k (r + h) - k r) ^ 2 / h ^ 2)

private def slobodeckijPos (k : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ h in Set.Ioi (0 : ℝ), slobodeckijIntegrand k r h

private def slobodeckijFull (k : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ h in Set.Ioi (0 : ℝ), ∫⁻ r : ℝ, slobodeckijIntegrand k r h

private def logScaledIntegrand (q : ℝ → ℝ) (N u t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((q ((u + Real.log (1 + t)) / N + 2) - q (u / N + 2)) ^ 2 / t ^ 2)

private def logScaledFn (q : ℝ → ℝ) (N x : ℝ) : ℝ :=
  q (Real.log x / N + 2)

private theorem slobodeckijPos_logScaled_eq_swap (q : ℝ → ℝ) (hq_cont : Continuous q)
    (N : ℝ) :
    slobodeckijPos (logScaledFn q N) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ u : ℝ, logScaledIntegrand q N u t := by
  unfold slobodeckijPos slobodeckijIntegrand logScaledFn
  have hstep1 :
      (∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ h in Set.Ioi (0 : ℝ),
        ENNReal.ofReal
          ((q (Real.log (r + h) / N + 2) - q (Real.log r / N + 2)) ^ 2 / h ^ 2)) =
      ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r⁻¹ *
          ((q ((Real.log r + Real.log (1 + t)) / N + 2) -
            q (Real.log r / N + 2)) ^ 2 / t ^ 2)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hrpos : 0 < r := hr
    have himg : (fun t : ℝ => r * t) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext y; simp only [Set.mem_image, Set.mem_Ioi]
      exact ⟨fun ⟨t, ht, h⟩ => h ▸ mul_pos hrpos ht,
        fun hy => ⟨y / r, div_pos hy hrpos, mul_div_cancel₀ y hrpos.ne'⟩⟩
    have hcov := lintegral_image_eq_lintegral_abs_deriv_mul
      (measurableSet_Ioi (a := (0 : ℝ)))
      (f := fun t : ℝ => r * t) (f' := fun _ => r)
      (fun t _ => ((hasDerivAt_id t).const_mul r).hasDerivWithinAt.congr_deriv (by ring))
      (fun _ _ _ _ heq => mul_left_cancel₀ hrpos.ne' heq)
      (fun h => ENNReal.ofReal
        ((q (Real.log (r + h) / N + 2) - q (Real.log r / N + 2)) ^ 2 / h ^ 2))
    rw [himg] at hcov
    rw [hcov]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have htpos : 0 < t := ht
    rw [abs_of_pos hrpos, ← ENNReal.ofReal_mul hrpos.le]
    congr 1
    have hlog : Real.log (r + r * t) = Real.log r + Real.log (1 + t) := by
      rw [show r + r * t = r * (1 + t) by ring, Real.log_mul hrpos.ne' (by linarith)]
    rw [hlog]
    field_simp [hrpos.ne', htpos.ne']
  rw [hstep1]
  have hstep2 :
      (∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r⁻¹ *
          ((q ((Real.log r + Real.log (1 + t)) / N + 2) -
            q (Real.log r / N + 2)) ^ 2 / t ^ 2))) =
      ∫⁻ u : ℝ, ∫⁻ t in Set.Ioi (0 : ℝ), logScaledIntegrand q N u t := by
    have himg : Real.exp '' (Set.univ : Set ℝ) = Set.Ioi (0 : ℝ) := by
      ext y; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi]
      exact ⟨fun ⟨u, hu⟩ => hu ▸ Real.exp_pos u, fun hy => ⟨Real.log y, Real.exp_log hy⟩⟩
    have hcov := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
      (f := Real.exp) (f' := Real.exp)
      (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt)
      (fun _ _ _ _ h => Real.exp_injective h)
      (fun r => ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r⁻¹ *
          ((q ((Real.log r + Real.log (1 + t)) / N + 2) -
            q (Real.log r / N + 2)) ^ 2 / t ^ 2)))
    rw [himg, Measure.restrict_univ] at hcov
    rw [hcov]
    refine lintegral_congr fun u => ?_
    rw [abs_of_pos (Real.exp_pos u), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos u).le, Real.log_exp]
    dsimp only [logScaledIntegrand]
    congr 1
    field_simp [(Real.exp_pos u).ne']
  rw [hstep2]
  have hmeas : AEMeasurable (fun p : ℝ × ℝ => logScaledIntegrand q N p.1 p.2)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))) := by
    refine Measurable.aemeasurable (ENNReal.measurable_ofReal.comp ?_)
    have h1 : Measurable (fun p : ℝ × ℝ => q ((p.1 + Real.log (1 + p.2)) / N + 2)) :=
      hq_cont.measurable.comp
        (((measurable_fst.add
          (Real.measurable_log.comp (measurable_const.add measurable_snd))).div_const N).add
          measurable_const)
    have h2 : Measurable (fun p : ℝ × ℝ => q (p.1 / N + 2)) :=
      hq_cont.measurable.comp ((measurable_fst.div_const N).add measurable_const)
    exact ((h1.sub h2).pow_const 2).div (measurable_snd.pow_const 2)
  exact lintegral_lintegral_swap hmeas

private theorem logScaledIntegrand_inner_bound (q : ℝ → ℝ)
    (M L : ℝ)
    (hbdd : ∀ s : ℝ, |q s| ≤ M)
    (hlo : ∀ s : ℝ, s ≤ 0 → q s = q 0)
    (hhi : ∀ s : ℝ, 1 ≤ s → q s = q 1)
    (hlip : ∀ a b : ℝ, |q b - q a| ≤ L * |b - a|)
    (N : ℝ) (hN : 2 ≤ N) (t : ℝ) (ht : 0 < t) :
    (∫⁻ u : ℝ, logScaledIntegrand q N u t) ≤
      (if t ≤ Real.exp N - 1
       then ENNReal.ofReal ((2 * L ^ 2 / N) * (Real.log (1 + t) ^ 2 / t ^ 2))
       else ENNReal.ofReal (32 * Real.sqrt 2 * M ^ 2) * invMulSqrt t) := by
  have hNpos : 0 < N := by linarith
  let a : ℝ := Real.log (1 + t)
  have ha_pos : 0 < a := Real.log_pos (by linarith)
  let S : Set ℝ := Set.Icc (-2 * N - a) (-N)
  have hsupp : ∀ u : ℝ, u ∉ S → logScaledIntegrand q N u t = 0 := by
    intro u hu
    dsimp only [logScaledIntegrand]
    have hdiff : q ((u + a) / N + 2) - q (u / N + 2) = 0 := by
      simp only [S, Set.mem_Icc, not_and_or, not_le] at hu
      rcases hu with hlt | hgt
      · have h1 : (u + a) / N + 2 ≤ 0 := by
          rw [show (u + a) / N + 2 = (u + a + 2 * N) / N by field_simp [hNpos.ne']]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) hNpos.le
        have h2 : u / N + 2 ≤ 0 := by
          rw [show u / N + 2 = (u + 2 * N) / N by field_simp [hNpos.ne']]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) hNpos.le
        rw [hlo _ h1, hlo _ h2, sub_self]
      · have h1 : 1 ≤ u / N + 2 := by
          apply sub_nonneg.mp
          rw [show u / N + 2 - 1 = (u + N) / N by field_simp [hNpos.ne']; ring]
          exact div_nonneg (by linarith) hNpos.le
        have h2 : 1 ≤ (u + a) / N + 2 := by
          apply sub_nonneg.mp
          rw [show (u + a) / N + 2 - 1 = (u + a + N) / N by field_simp [hNpos.ne']; ring]
          exact div_nonneg (by linarith) hNpos.le
        rw [hhi _ h2, hhi _ h1, sub_self]
    change ENNReal.ofReal ((q ((u + a) / N + 2) - q (u / N + 2)) ^ 2 / t ^ 2) = 0
    rw [hdiff, zero_pow (by decide), zero_div, ENNReal.ofReal_zero]
  have hvol : volume S = ENNReal.ofReal (N + a) := by
    dsimp only [S]; rw [Real.volume_Icc]; congr 1; ring
  have hrestrict : (∫⁻ u : ℝ, logScaledIntegrand q N u t) =
      ∫⁻ u in S, logScaledIntegrand q N u t := by
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun u => ?_
    by_cases hu : u ∈ S
    · rw [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu, hsupp u hu]
  rw [hrestrict]
  split_ifs with hcase
  · have ha_le_N : a ≤ N := by
      dsimp only [a]; rw [← Real.log_exp N]
      exact Real.log_le_log (by linarith) (by linarith)
    have hpt : ∀ u : ℝ, logScaledIntegrand q N u t ≤
        ENNReal.ofReal ((L * a / N) ^ 2 / t ^ 2) := fun u => by
      apply ENNReal.ofReal_le_ofReal
      apply div_le_div_of_nonneg_right _ (sq_nonneg t)
      have hsub : |q ((u + a) / N + 2) - q (u / N + 2)| ≤ L * a / N := by
        have hl := hlip (u / N + 2) ((u + a) / N + 2)
        have harg : (u + a) / N + 2 - (u / N + 2) = a / N := by ring
        rw [harg, abs_of_pos (div_pos ha_pos hNpos), ← mul_div_assoc] at hl
        exact hl
      calc (q ((u + a) / N + 2) - q (u / N + 2)) ^ 2
          = |q ((u + a) / N + 2) - q (u / N + 2)| ^ 2 := (sq_abs _).symm
        _ ≤ (L * a / N) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsub 2
    calc (∫⁻ u in S, logScaledIntegrand q N u t)
        ≤ ∫⁻ _ in S, ENNReal.ofReal ((L * a / N) ^ 2 / t ^ 2) :=
          setLIntegral_mono' measurableSet_Icc fun u _ => hpt u
      _ = ENNReal.ofReal ((L * a / N) ^ 2 / t ^ 2) * volume S := setLIntegral_const _ _
      _ = ENNReal.ofReal (((L * a / N) ^ 2 / t ^ 2) * (N + a)) := by
          rw [hvol, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ((2 * L ^ 2 / N) * (a ^ 2 / t ^ 2)) := by
          apply ENNReal.ofReal_le_ofReal
          have heq : (2 * L ^ 2 / N) * (a ^ 2 / t ^ 2) =
              ((L * a / N) ^ 2 / t ^ 2) * (2 * N) := by
            field_simp [hNpos.ne', ht.ne']
          rw [heq]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · push Not at hcase
    have hN_lt_a : N < a := by
      dsimp only [a]; rw [← Real.log_exp N]
      exact Real.log_lt_log (Real.exp_pos N) (by linarith)
    have h1_le_t : 1 ≤ t := by linarith [Real.add_one_le_exp N]
    have hpt : ∀ u : ℝ, logScaledIntegrand q N u t ≤ ENNReal.ofReal ((4 * M ^ 2) / t ^ 2) :=
      fun u => by
        apply ENNReal.ofReal_le_ofReal
        apply div_le_div_of_nonneg_right _ (sq_nonneg t)
        have htri : |q ((u + a) / N + 2) - q (u / N + 2)| ≤ 2 * M := by
          have := abs_sub (q ((u + a) / N + 2)) (q (u / N + 2))
          linarith [hbdd ((u + a) / N + 2), hbdd (u / N + 2)]
        calc (q ((u + a) / N + 2) - q (u / N + 2)) ^ 2
            = |q ((u + a) / N + 2) - q (u / N + 2)| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) htri 2
          _ = 4 * M ^ 2 := by ring
    have ha_le : a ≤ 4 * Real.sqrt 2 * Real.sqrt t := by
      have h4 := log_one_add_le_four_fourth_root ht.le
      have h1t_ge : 1 ≤ Real.sqrt (1 + t) := by
        rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
      have hsq_le : Real.sqrt (Real.sqrt (1 + t)) ≤ Real.sqrt (1 + t) := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      have h2t : Real.sqrt (1 + t) ≤ Real.sqrt 2 * Real.sqrt t := by
        rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith
    calc (∫⁻ u in S, logScaledIntegrand q N u t)
        ≤ ∫⁻ _ in S, ENNReal.ofReal ((4 * M ^ 2) / t ^ 2) :=
          setLIntegral_mono' measurableSet_Icc fun u _ => hpt u
      _ = ENNReal.ofReal ((4 * M ^ 2) / t ^ 2) * volume S := setLIntegral_const _ _
      _ = ENNReal.ofReal (((4 * M ^ 2) / t ^ 2) * (N + a)) := by
          rw [hvol, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (32 * Real.sqrt 2 * M ^ 2) * invMulSqrt t := by
          unfold invMulSqrt
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hNa : N + a ≤ 8 * Real.sqrt 2 * Real.sqrt t := by linarith
          calc ((4 * M ^ 2) / t ^ 2) * (N + a)
              ≤ ((4 * M ^ 2) / t ^ 2) * (8 * Real.sqrt 2 * Real.sqrt t) :=
                mul_le_mul_of_nonneg_left hNa (by positivity)
            _ = (32 * Real.sqrt 2 * M ^ 2) * (1 / (t * Real.sqrt t)) := by
                have htsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
                have hrt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
                field_simp [ht.ne', hrt]; rw [htsq]; ring

private theorem slobodeckijPos_logScaled_bound (q : ℝ → ℝ) (hq_cont : Continuous q)
    (M L : ℝ)
    (hbdd : ∀ s : ℝ, |q s| ≤ M)
    (hlo : ∀ s : ℝ, s ≤ 0 → q s = q 0)
    (hhi : ∀ s : ℝ, 1 ≤ s → q s = q 1)
    (hlip : ∀ a b : ℝ, |q b - q a| ≤ L * |b - a|)
    (N : ℝ) (hN : 2 ≤ N) :
    slobodeckijPos (logScaledFn q N) ≤
      ENNReal.ofReal ((100 * L ^ 2 + 256 * M ^ 2) / N) := by
  have hNpos : 0 < N := by linarith
  rw [slobodeckijPos_logScaled_eq_swap q hq_cont N]
  let fA : ℝ → ℝ≥0∞ := fun t =>
    if t ≤ 1 then ENNReal.ofReal (2 * L ^ 2 / N)
    else ENNReal.ofReal (32 * Real.sqrt 2 * L ^ 2 / N) * invMulSqrt t
  let fB : ℝ → ℝ≥0∞ := fun t =>
    if Real.exp N / 2 < t then ENNReal.ofReal (32 * Real.sqrt 2 * M ^ 2) * invMulSqrt t else 0
  have hpt_sum : ∀ t ∈ Set.Ioi (0 : ℝ),
      (∫⁻ u : ℝ, logScaledIntegrand q N u t) ≤ fA t + fB t := fun t ht => by
    have htpos : 0 < t := ht
    refine (logScaledIntegrand_inner_bound q M L hbdd hlo hhi hlip N hN t htpos).trans ?_
    split_ifs with hcase
    · refine le_trans ?_ le_self_add
      dsimp only [fA]
      split_ifs with ht1
      · apply ENNReal.ofReal_le_ofReal
        have hlog : Real.log (1 + t) ≤ t := by
          linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + t)]
        have hdiv : Real.log (1 + t) ^ 2 / t ^ 2 ≤ 1 := by
          rw [div_le_one (sq_pos_of_pos htpos)]
          exact pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog 2
        nlinarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg L)) hNpos.le]
      · push Not at ht1
        unfold invMulSqrt
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have h4 := log_one_add_le_four_fourth_root htpos.le
        have hsq : Real.log (1 + t) ^ 2 ≤ 16 * Real.sqrt (1 + t) := by
          have h1 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) h4 2
          have h2 : (4 * Real.sqrt (Real.sqrt (1 + t))) ^ 2 = 16 * Real.sqrt (1 + t) := by
            rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]; ring
          linarith
        have h2t : Real.sqrt (1 + t) ≤ Real.sqrt 2 * Real.sqrt t := by
          rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_le_sqrt (by linarith)
        have hlog2 : Real.log (1 + t) ^ 2 / t ^ 2 ≤
            16 * Real.sqrt 2 * (1 / (t * Real.sqrt t)) := by
          have hrt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr htpos).ne'
          have htsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt htpos.le
          calc Real.log (1 + t) ^ 2 / t ^ 2
              ≤ (16 * Real.sqrt 2 * Real.sqrt t) / t ^ 2 :=
                div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)
            _ = 16 * Real.sqrt 2 * (1 / (t * Real.sqrt t)) := by
                field_simp [htpos.ne', hrt]; rw [htsq]
        have hfac : 0 ≤ 2 * L ^ 2 / N := by positivity
        calc (2 * L ^ 2 / N) * (Real.log (1 + t) ^ 2 / t ^ 2)
            ≤ (2 * L ^ 2 / N) * (16 * Real.sqrt 2 * (1 / (t * Real.sqrt t))) :=
              mul_le_mul_of_nonneg_left hlog2 hfac
          _ = (32 * Real.sqrt 2 * L ^ 2 / N) * (1 / (t * Real.sqrt t)) := by ring
    · push Not at hcase
      have hgt : Real.exp N / 2 < t := by linarith [Real.add_one_le_exp N]
      refine le_trans ?_ le_add_self
      dsimp only [fB]; simp only [hgt, ↓reduceIte]; exact le_rfl
  have hmeas_inv : Measurable invMulSqrt := ENNReal.measurable_ofReal.comp
    (measurable_const.div (measurable_id.mul Real.continuous_sqrt.measurable))
  have hA_meas : Measurable fA :=
    Measurable.ite measurableSet_Iic measurable_const (measurable_const.mul hmeas_inv)
  have hsum : (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ u : ℝ, logScaledIntegrand q N u t) ≤
      (∫⁻ t in Set.Ioi (0 : ℝ), fA t) + (∫⁻ t in Set.Ioi (0 : ℝ), fB t) :=
    (setLIntegral_mono' measurableSet_Ioi hpt_sum).trans_eq (lintegral_add_left hA_meas fB)
  have hA_eq : (∫⁻ t in Set.Ioi (0 : ℝ), fA t) =
      ENNReal.ofReal (2 * L ^ 2 / N) +
      ENNReal.ofReal (32 * Real.sqrt 2 * L ^ 2 / N) *
        ∫⁻ t in Set.Ioi (1 : ℝ), invMulSqrt t := by
    have hu : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
      (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have hd : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
    rw [hu, lintegral_union measurableSet_Ioi hd]
    congr 1
    · calc (∫⁻ t in Set.Ioc (0 : ℝ) 1, fA t)
          = ∫⁻ _ in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (2 * L ^ 2 / N) :=
            setLIntegral_congr_fun measurableSet_Ioc fun _ ht => by
              dsimp only [fA]; simp only [ht.2, ↓reduceIte]
        _ = ENNReal.ofReal (2 * L ^ 2 / N) := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun _ ht => by
        dsimp only [fA]; simp only [not_le.mpr ht.out, ↓reduceIte]
  have hB_eq : (∫⁻ t in Set.Ioi (0 : ℝ), fB t) =
      ENNReal.ofReal (32 * Real.sqrt 2 * M ^ 2) *
        ∫⁻ t in Set.Ioi (Real.exp N / 2), invMulSqrt t := by
    have hsub : Set.Ioi (Real.exp N / 2) ⊆ Set.Ioi (0 : ℝ) :=
      Set.Ioi_subset_Ioi (by positivity)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun t => ?_
    by_cases h1 : Real.exp N / 2 < t
    · rw [Set.indicator_of_mem (hsub h1), Set.indicator_of_mem h1]
      dsimp only [fB]; simp only [h1, ↓reduceIte]
    · rw [Set.indicator_of_notMem (s := Set.Ioi (Real.exp N / 2)) h1]
      by_cases h0 : (0 : ℝ) < t
      · rw [Set.indicator_of_mem h0]; dsimp only [fB]; simp only [h1, ↓reduceIte]
      · rw [Set.indicator_of_notMem h0]
  have hT2 : ENNReal.ofReal (32 * Real.sqrt 2 * L ^ 2 / N) *
      ∫⁻ t in Set.Ioi (1 : ℝ), invMulSqrt t ≤
      ENNReal.ofReal (64 * Real.sqrt 2 * L ^ 2 / N) := by
    have h1 := lintegral_invMulSqrt_le 1 one_pos
    rw [Real.sqrt_one, ENNReal.ofReal_one, one_mul] at h1
    calc _ ≤ ENNReal.ofReal (32 * Real.sqrt 2 * L ^ 2 / N) * ENNReal.ofReal 2 := by gcongr
      _ = ENNReal.ofReal (64 * Real.sqrt 2 * L ^ 2 / N) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hT3 : ENNReal.ofReal (32 * Real.sqrt 2 * M ^ 2) *
      ∫⁻ t in Set.Ioi (Real.exp N / 2), invMulSqrt t ≤
      ENNReal.ofReal (256 * M ^ 2 / N) := by
    have ha_pos : 0 < Real.exp N / 2 := by positivity
    have hsq_pos : 0 < Real.sqrt (Real.exp N / 2) := Real.sqrt_pos.mpr ha_pos
    have hmul := lintegral_invMulSqrt_le (Real.exp N / 2) ha_pos
    have hinv_le : (∫⁻ t in Set.Ioi (Real.exp N / 2), invMulSqrt t) ≤
        ENNReal.ofReal (2 / Real.sqrt (Real.exp N / 2)) := by
      have h1 : ENNReal.ofReal (Real.sqrt (Real.exp N / 2))⁻¹ *
          (ENNReal.ofReal (Real.sqrt (Real.exp N / 2)) *
            ∫⁻ t in Set.Ioi (Real.exp N / 2), invMulSqrt t) ≤
          ENNReal.ofReal (Real.sqrt (Real.exp N / 2))⁻¹ * ENNReal.ofReal 2 := by gcongr
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hsq_pos.le),
        inv_mul_cancel₀ hsq_pos.ne', ENNReal.ofReal_one, one_mul,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hsq_pos.le), inv_mul_eq_div] at h1
      exact h1
    calc _ ≤ ENNReal.ofReal (32 * Real.sqrt 2 * M ^ 2) *
          ENNReal.ofReal (2 / Real.sqrt (Real.exp N / 2)) := by gcongr
      _ = ENNReal.ofReal ((32 * Real.sqrt 2 * M ^ 2) *
            (2 / Real.sqrt (Real.exp N / 2))) := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (256 * M ^ 2 / N) := by
          apply ENNReal.ofReal_le_ofReal
          have hsq2 : Real.sqrt (Real.exp N / 2) = Real.exp (N / 2) / Real.sqrt 2 := by
            rw [Real.sqrt_div (Real.exp_pos N).le]
            congr 1
            have hexp2 : Real.exp N = (Real.exp (N / 2)) ^ 2 := by
              rw [sq, ← Real.exp_add]; congr 1; ring
            rw [hexp2, Real.sqrt_sq (Real.exp_pos _).le]
          rw [hsq2]
          have hrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          have hexp_ge : N / 2 ≤ Real.exp (N / 2) := by linarith [Real.add_one_le_exp (N / 2)]
          have heq : (32 * Real.sqrt 2 * M ^ 2) * (2 / (Real.exp (N / 2) / Real.sqrt 2)) =
              128 * M ^ 2 / Real.exp (N / 2) := by
            field_simp [hrt2_ne, (Real.exp_pos (N / 2)).ne']
            linear_combination 64 * M ^ 2 * hrt2
          rw [heq]
          calc 128 * M ^ 2 / Real.exp (N / 2)
              ≤ 128 * M ^ 2 / (N / 2) :=
                div_le_div_of_nonneg_left (by positivity) (by linarith) hexp_ge
            _ = 256 * M ^ 2 / N := by field_simp [hNpos.ne']; ring
  rw [hA_eq, hB_eq] at hsum
  refine hsum.trans ?_
  calc _ ≤ ENNReal.ofReal (2 * L ^ 2 / N) + ENNReal.ofReal (64 * Real.sqrt 2 * L ^ 2 / N) +
        ENNReal.ofReal (256 * M ^ 2 / N) := by gcongr
    _ ≤ ENNReal.ofReal ((100 * L ^ 2 + 256 * M ^ 2) / N) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hrt2 : Real.sqrt 2 ≤ 3 / 2 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have h1 : 2 * L ^ 2 / N + 64 * Real.sqrt 2 * L ^ 2 / N ≤ 100 * L ^ 2 / N := by
          rw [← add_div]; apply div_le_div_of_nonneg_right _ hNpos.le
          nlinarith [sq_nonneg L]
        linarith [add_div (100 * L ^ 2) (256 * M ^ 2) N]

private theorem ae_union_Ioi_Iio_univ :
    (Set.Ioi (0 : ℝ) ∪ Set.Iio (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.univ := by
  have hcompl : (Set.Ioi (0 : ℝ) ∪ Set.Iio (0 : ℝ))ᶜ = ({0} : Set ℝ) := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_Ioi, Set.mem_Iio,
      Set.mem_singleton_iff, not_or, not_lt]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => by rw [h]; exact ⟨le_rfl, le_rfl⟩⟩
  exact ae_eq_univ.mpr (by rw [hcompl, Real.volume_singleton])

private theorem ae_union_Ioo_Ioi_eq_Ioi {a : ℝ} (ha : 0 < a) :
    (Set.Ioo (0 : ℝ) a ∪ Set.Ioi a : Set ℝ) =ᵐ[volume] Set.Ioi (0 : ℝ) := by
  rw [MeasureTheory.ae_eq_set]
  constructor
  · have h1 : (Set.Ioo (0 : ℝ) a ∪ Set.Ioi a) \ Set.Ioi (0 : ℝ) = ∅ := by
      ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Ioo, Set.mem_Ioi,
        Set.mem_empty_iff_false, iff_false, not_and, not_not]
      rintro (⟨h0, _⟩ | hgt)
      · exact h0
      · exact ha.trans hgt
    rw [h1, measure_empty]
  · have h2 : Set.Ioi (0 : ℝ) \ (Set.Ioo (0 : ℝ) a ∪ Set.Ioi a) = ({a} : Set ℝ) := by
      ext x; simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_union, Set.mem_Ioo,
        Set.mem_singleton_iff, not_or, not_and, not_lt]
      constructor
      · rintro ⟨h0, h1, h2⟩; exact le_antisymm h2 (h1 h0)
      · rintro rfl; exact ⟨ha, fun _ => le_rfl, le_rfl⟩
    rw [h2, Real.volume_singleton]

private theorem slobodeckij_even_inner_eq_pos (k : ℝ → ℝ) (hk_cont : Continuous k)
    (heven : ∀ x : ℝ, k (-x) = k x) :
    (∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ h in Set.Ioo (0 : ℝ) a, slobodeckijIntegrand k (-a) h) =
      slobodeckijPos k := by
  have h1 : (∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ h in Set.Ioo (0 : ℝ) a, slobodeckijIntegrand k (-a) h) =
      ∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ r in Set.Ioo (0 : ℝ) a, slobodeckijIntegrand k r (a - r) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
    have himg1 : (fun r : ℝ => a - r) '' Set.Ioo (0 : ℝ) a = Set.Ioo (0 : ℝ) a := by
      ext h; simp only [Set.mem_image, Set.mem_Ioo]
      exact ⟨fun ⟨r, hr, hh⟩ => ⟨by linarith, by linarith⟩,
        fun hh => ⟨a - h, ⟨by linarith, by linarith⟩, by ring⟩⟩
    have hcov1 := lintegral_image_eq_lintegral_abs_deriv_mul
      (measurableSet_Ioo (a := (0 : ℝ)) (b := a))
      (f := fun r : ℝ => a - r) (f' := fun _ => -1)
      (fun r _ => ((hasDerivAt_id r).const_sub a).hasDerivWithinAt)
      (fun _ _ _ _ h => by linarith) (fun h => slobodeckijIntegrand k (-a) h)
    rw [himg1] at hcov1
    rw [hcov1]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
    rw [abs_neg, abs_one, ENNReal.ofReal_one, one_mul]
    dsimp only [slobodeckijIntegrand]
    congr 1
    rw [show -a + (a - r) = -r by ring, heven r, heven a, show r + (a - r) = a by ring]
    ring
  rw [h1]
  have h2 : (∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ r in Set.Ioo (0 : ℝ) a, slobodeckijIntegrand k r (a - r)) =
      ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ a in Set.Ioi r, slobodeckijIntegrand k r (a - r) := by
    have hL : (∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ r in Set.Ioo (0 : ℝ) a,
          slobodeckijIntegrand k r (a - r)) =
        ∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ r in Set.Ioi (0 : ℝ),
          Set.indicator {p : ℝ × ℝ | p.2 < p.1}
            (fun p => slobodeckijIntegrand k p.2 (p.1 - p.2)) (a, r) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun r => ?_
      by_cases h0 : 0 < r
      · by_cases hra : r < a
        · rw [Set.indicator_of_mem (show r ∈ Set.Ioo 0 a from ⟨h0, hra⟩),
            Set.indicator_of_mem (show r ∈ Set.Ioi 0 from h0),
            Set.indicator_of_mem (show (a, r) ∈ {p : ℝ × ℝ | p.2 < p.1} from hra)]
        · rw [Set.indicator_of_notMem (fun h : r ∈ Set.Ioo 0 a => hra h.2),
            Set.indicator_of_mem (show r ∈ Set.Ioi 0 from h0),
            Set.indicator_of_notMem (show (a, r) ∉ {p : ℝ × ℝ | p.2 < p.1} from hra)]
      · rw [Set.indicator_of_notMem (fun h : r ∈ Set.Ioo 0 a => h0 h.1),
          Set.indicator_of_notMem (show r ∉ Set.Ioi 0 from h0)]
    have hR : (∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ a in Set.Ioi r, slobodeckijIntegrand k r (a - r)) =
        ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ a in Set.Ioi (0 : ℝ),
          Set.indicator {p : ℝ × ℝ | p.2 < p.1}
            (fun p => slobodeckijIntegrand k p.2 (p.1 - p.2)) (a, r) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun a => ?_
      by_cases hra : r < a
      · rw [Set.indicator_of_mem hra, Set.indicator_of_mem (hr.out.trans hra),
          Set.indicator_of_mem hra]
      · rw [Set.indicator_of_notMem hra]
        by_cases h0 : 0 < a
        · rw [Set.indicator_of_mem h0, Set.indicator_of_notMem hra]
        · rw [Set.indicator_of_notMem h0]
    rw [hL, hR]
    refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
    refine Measurable.indicator ?_ (measurableSet_lt measurable_snd measurable_fst)
    exact ENNReal.measurable_ofReal.comp
      ((((hk_cont.measurable.comp (measurable_snd.add (measurable_fst.sub measurable_snd))).sub
        (hk_cont.measurable.comp measurable_snd)).pow_const 2).div
        ((measurable_fst.sub measurable_snd).pow_const 2))
  rw [h2]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  have himg2 : (fun h : ℝ => r + h) '' Set.Ioi (0 : ℝ) = Set.Ioi r := by
    ext a; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨h, hh, ha⟩ => by linarith, fun ha => ⟨a - r, by linarith, by ring⟩⟩
  have hcov2 := lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_Ioi (a := (0 : ℝ)))
    (f := fun h : ℝ => r + h) (f' := fun _ => 1)
    (fun h _ => ((hasDerivAt_id h).const_add r).hasDerivWithinAt)
    (fun _ _ _ _ h => by linarith) (fun a => slobodeckijIntegrand k r (a - r))
  rw [himg2] at hcov2
  rw [hcov2]
  refine setLIntegral_congr_fun measurableSet_Ioi fun h _ => ?_
  rw [abs_one, ENNReal.ofReal_one, one_mul, add_sub_cancel_left]

private theorem slobodeckij_even_outer_le_two_pos (k : ℝ → ℝ) (hk_cont : Continuous k)
    (heven : ∀ x : ℝ, k (-x) = k x) :
    (∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ h in Set.Ioi a, slobodeckijIntegrand k (-a) h) ≤
      2 * slobodeckijPos k := by
  have h1 : (∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ h in Set.Ioi a, slobodeckijIntegrand k (-a) h) =
      ∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((k s - k a) ^ 2 / (a + s) ^ 2) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
    have himg2 : (fun s : ℝ => a + s) '' Set.Ioi (0 : ℝ) = Set.Ioi a := by
      ext h; simp only [Set.mem_image, Set.mem_Ioi]
      exact ⟨fun ⟨s, hs, hh⟩ => by linarith, fun hh => ⟨h - a, by linarith, by ring⟩⟩
    have hcov2 := lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_Ioi (a := (0 : ℝ)))
      (f := fun s : ℝ => a + s) (f' := fun _ => 1)
      (fun s _ => ((hasDerivAt_id s).const_add a).hasDerivWithinAt)
      (fun _ _ _ _ h => by linarith) (fun h => slobodeckijIntegrand k (-a) h)
    rw [himg2] at hcov2
    rw [hcov2]
    refine setLIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) fun s _ => ?_
    rw [abs_one, ENNReal.ofReal_one, one_mul]
    dsimp only [slobodeckijIntegrand]
    congr 1; rw [neg_add_cancel_left, heven a]
  rw [h1]
  have hterm1 : (∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioi a,
      ENNReal.ofReal ((k s - k a) ^ 2 / (s - a) ^ 2)) = slobodeckijPos k := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    have himg2 : (fun h : ℝ => r + h) '' Set.Ioi (0 : ℝ) = Set.Ioi r := by
      ext s; simp only [Set.mem_image, Set.mem_Ioi]
      exact ⟨fun ⟨h, hh, hs⟩ => by linarith, fun hs => ⟨s - r, by linarith, by ring⟩⟩
    have hcov2 := lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_Ioi (a := (0 : ℝ)))
      (f := fun h : ℝ => r + h) (f' := fun _ => 1)
      (fun h _ => ((hasDerivAt_id h).const_add r).hasDerivWithinAt)
      (fun _ _ _ _ h => by linarith) (fun s => ENNReal.ofReal ((k s - k r) ^ 2 / (s - r) ^ 2))
    rw [himg2] at hcov2
    rw [hcov2]
    refine setLIntegral_congr_fun measurableSet_Ioi fun h _ => ?_
    rw [abs_one, ENNReal.ofReal_one, one_mul, add_sub_cancel_left]; rfl
  have hterm2 : (∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioo (0 : ℝ) a,
      ENNReal.ofReal ((k a - k s) ^ 2 / (a - s) ^ 2)) = slobodeckijPos k := by
    have hL : (∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioo (0 : ℝ) a,
        ENNReal.ofReal ((k a - k s) ^ 2 / (a - s) ^ 2)) =
        ∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioi (0 : ℝ),
          Set.indicator {p : ℝ × ℝ | p.2 < p.1}
            (fun p => ENNReal.ofReal ((k p.1 - k p.2) ^ 2 / (p.1 - p.2) ^ 2)) (a, s) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun s => ?_
      by_cases h0 : 0 < s
      · by_cases hsa : s < a
        · rw [Set.indicator_of_mem (show s ∈ Set.Ioo 0 a from ⟨h0, hsa⟩),
            Set.indicator_of_mem (show s ∈ Set.Ioi 0 from h0),
            Set.indicator_of_mem (show (a, s) ∈ {p : ℝ × ℝ | p.2 < p.1} from hsa)]
        · rw [Set.indicator_of_notMem (fun h : s ∈ Set.Ioo 0 a => hsa h.2),
            Set.indicator_of_mem (show s ∈ Set.Ioi 0 from h0),
            Set.indicator_of_notMem (show (a, s) ∉ {p : ℝ × ℝ | p.2 < p.1} from hsa)]
      · rw [Set.indicator_of_notMem (fun h : s ∈ Set.Ioo 0 a => h0 h.1),
          Set.indicator_of_notMem (show s ∉ Set.Ioi 0 from h0)]
    have hR : (∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ a in Set.Ioi s,
        ENNReal.ofReal ((k a - k s) ^ 2 / (a - s) ^ 2)) =
        ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ a in Set.Ioi (0 : ℝ),
          Set.indicator {p : ℝ × ℝ | p.2 < p.1}
            (fun p => ENNReal.ofReal ((k p.1 - k p.2) ^ 2 / (p.1 - p.2) ^ 2)) (a, s) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun a => ?_
      by_cases hsa : s < a
      · rw [Set.indicator_of_mem hsa, Set.indicator_of_mem (hs.out.trans hsa),
          Set.indicator_of_mem hsa]
      · rw [Set.indicator_of_notMem hsa]
        by_cases h0 : 0 < a
        · rw [Set.indicator_of_mem h0, Set.indicator_of_notMem hsa]
        · rw [Set.indicator_of_notMem h0]
    rw [hL, ← hterm1, hR]
    refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
    refine Measurable.indicator ?_ (measurableSet_lt measurable_snd measurable_fst)
    exact ENNReal.measurable_ofReal.comp
      ((((hk_cont.measurable.comp measurable_fst).sub
        (hk_cont.measurable.comp measurable_snd)).pow_const 2).div
        ((measurable_fst.sub measurable_snd).pow_const 2))
  have hm1 : AEMeasurable (fun a : ℝ =>
      ∫⁻ s in Set.Ioi a, ENNReal.ofReal ((k s - k a) ^ 2 / (s - a) ^ 2))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hr1 : (fun a : ℝ => ∫⁻ s in Set.Ioi a, ENNReal.ofReal ((k s - k a) ^ 2 / (s - a) ^ 2)) =
        fun a => ∫⁻ s : ℝ, Set.indicator {p : ℝ × ℝ | p.1 < p.2}
          (fun p => ENNReal.ofReal ((k p.2 - k p.1) ^ 2 / (p.2 - p.1) ^ 2)) (a, s) := by
      funext a; rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun s => ?_
      by_cases h : a < s
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    rw [hr1]
    refine Measurable.aemeasurable (Measurable.lintegral_prod_right' ?_)
    refine Measurable.indicator ?_ (measurableSet_lt measurable_fst measurable_snd)
    exact ENNReal.measurable_ofReal.comp
      ((((hk_cont.measurable.comp measurable_snd).sub
        (hk_cont.measurable.comp measurable_fst)).pow_const 2).div
        ((measurable_snd.sub measurable_fst).pow_const 2))
  rw [two_mul]
  nth_rw 1 [← hterm1]
  rw [← hterm2, ← lintegral_add_left' hm1]
  refine setLIntegral_mono' measurableSet_Ioi fun a ha => ?_
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) a) (Set.Ioi a) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_gt h1.2 h2.out
  rw [← setLIntegral_congr (ae_union_Ioo_Ioi_eq_Ioi ha.out),
    lintegral_union measurableSet_Ioi hdisj, add_comm]
  refine add_le_add ?_ ?_
  · refine setLIntegral_mono' measurableSet_Ioi fun s hs => ENNReal.ofReal_le_ofReal ?_
    apply div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos (by linarith [hs.out]))
    nlinarith [ha.out, hs.out]
  · refine setLIntegral_mono' measurableSet_Ioo fun s hs => ENNReal.ofReal_le_ofReal ?_
    rw [show (k s - k a) ^ 2 = (k a - k s) ^ 2 by ring]
    apply div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos (by linarith [hs.2]))
    nlinarith [hs.1, hs.2]

private theorem slobodeckijFull_even_le_four_pos (k : ℝ → ℝ) (hk_cont : Continuous k)
    (heven : ∀ x : ℝ, k (-x) = k x) :
    slobodeckijFull k ≤ 4 * slobodeckijPos k := by
  unfold slobodeckijFull
  have hmeasF : AEMeasurable (fun p : ℝ × ℝ => slobodeckijIntegrand k p.2 p.1)
      (((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)) := by
    refine Measurable.aemeasurable (ENNReal.measurable_ofReal.comp ?_)
    exact (((hk_cont.measurable.comp (measurable_snd.add measurable_fst)).sub
      (hk_cont.measurable.comp measurable_snd)).pow_const 2).div (measurable_fst.pow_const 2)
  rw [lintegral_lintegral_swap hmeasF]
  have hdisj0 : Disjoint (Set.Ioi (0 : ℝ)) (Set.Iio (0 : ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_gt h1.out h2.out
  have hsplit_r : (∫⁻ r : ℝ, ∫⁻ h in Set.Ioi (0 : ℝ), slobodeckijIntegrand k r h) =
      slobodeckijPos k + ∫⁻ r in Set.Iio (0 : ℝ), ∫⁻ h in Set.Ioi (0 : ℝ),
        slobodeckijIntegrand k r h := by
    rw [← setLIntegral_univ, ← setLIntegral_congr ae_union_Ioi_Iio_univ,
      lintegral_union measurableSet_Iio hdisj0]; rfl
  rw [hsplit_r]
  have hneg_part : (∫⁻ r in Set.Iio (0 : ℝ), ∫⁻ h in Set.Ioi (0 : ℝ),
      slobodeckijIntegrand k r h) ≤ 3 * slobodeckijPos k := by
    have himg : Neg.neg '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext y; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
      exact ⟨fun ⟨a, ha, h⟩ => by linarith, fun hy => ⟨-y, by linarith, neg_neg y⟩⟩
    have hcov := lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_Ioi (a := (0 : ℝ)))
      (f := fun a : ℝ => -a) (f' := fun _ => -1)
      (fun a _ => (hasDerivAt_id a).neg.hasDerivWithinAt)
      (fun _ _ _ _ h => neg_injective h)
      (fun r => ∫⁻ h in Set.Ioi (0 : ℝ), slobodeckijIntegrand k r h)
    rw [himg] at hcov
    rw [hcov]
    have hsimpl : (∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal |-1| *
        ∫⁻ h in Set.Ioi (0 : ℝ), slobodeckijIntegrand k (-a) h) =
        ∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ h in Set.Ioi (0 : ℝ), slobodeckijIntegrand k (-a) h :=
      setLIntegral_congr_fun measurableSet_Ioi fun _ _ => by
        rw [abs_neg, abs_one, ENNReal.ofReal_one, one_mul]
    rw [hsimpl]
    have hm1 : AEMeasurable (fun a : ℝ =>
        ∫⁻ h in Set.Ioo (0 : ℝ) a, slobodeckijIntegrand k (-a) h)
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      have hrew1 : (fun a : ℝ => ∫⁻ h in Set.Ioo (0 : ℝ) a, slobodeckijIntegrand k (-a) h) =
          fun a => ∫⁻ h : ℝ, Set.indicator {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}
            (fun p => slobodeckijIntegrand k (-p.1) p.2) (a, h) := by
        funext a; rw [← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun h => ?_
        by_cases hh : 0 < h ∧ h < a
        · rw [Set.indicator_of_mem hh, Set.indicator_of_mem hh]
        · rw [Set.indicator_of_notMem hh, Set.indicator_of_notMem hh]
      rw [hrew1]
      refine Measurable.aemeasurable (Measurable.lintegral_prod_right' ?_)
      have hset : {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} =
          {p : ℝ × ℝ | (0 : ℝ) < p.2} ∩ {p : ℝ × ℝ | p.2 < p.1} := rfl
      rw [hset]
      refine Measurable.indicator ?_ ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst))
      exact ENNReal.measurable_ofReal.comp
        ((((hk_cont.measurable.comp (measurable_fst.neg.add measurable_snd)).sub
          (hk_cont.measurable.comp measurable_fst.neg)).pow_const 2).div
          (measurable_snd.pow_const 2))
    have hrew : (∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ h in Set.Ioi (0 : ℝ),
          slobodeckijIntegrand k (-a) h) =
        (∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ h in Set.Ioo (0 : ℝ) a, slobodeckijIntegrand k (-a) h) +
        (∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ h in Set.Ioi a, slobodeckijIntegrand k (-a) h) := by
      rw [← lintegral_add_left' hm1]
      refine setLIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
      have hdisj : Disjoint (Set.Ioo (0 : ℝ) a) (Set.Ioi a) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_gt h1.2 h2.out
      rw [← setLIntegral_congr (ae_union_Ioo_Ioi_eq_Ioi ha.out),
        lintegral_union measurableSet_Ioi hdisj]
    rw [hrew, slobodeckij_even_inner_eq_pos k hk_cont heven]
    have hP2 := slobodeckij_even_outer_le_two_pos k hk_cont heven
    calc slobodeckijPos k + _ ≤ slobodeckijPos k + 2 * slobodeckijPos k := by gcongr
      _ = 3 * slobodeckijPos k := by ring
  calc slobodeckijPos k + _ ≤ slobodeckijPos k + 3 * slobodeckijPos k := by gcongr
    _ = 4 * slobodeckijPos k := by ring

private theorem slobodeckijFull_edgeCut_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      slobodeckijFull (edgeCut n) ≤ ENNReal.ofReal (C * invCutScale n) := by
  obtain ⟨L₁, _, _, _, _, _, hlip, _⟩ := exists_smoothTransition_deriv_bounds
  refine ⟨4 * (100 * L₁ ^ 2 + 256), by positivity, fun n => ?_⟩
  have h4 := slobodeckijFull_even_le_four_pos (edgeCut n) (edgeCut_contDiff n).continuous
    (edgeCut_even n)
  have hpos_eq : slobodeckijPos (edgeCut n) =
      slobodeckijPos (logScaledFn psiCut (cutScale n)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    refine setLIntegral_congr_fun measurableSet_Ioi fun h hh => ?_
    have hrp : 0 < r := hr.out
    have hrh : 0 < r + h := by linarith [hh.out]
    dsimp only [slobodeckijIntegrand, logScaledFn]
    rw [edgeCut_eq_psiCut_of_pos n hrp, edgeCut_eq_psiCut_of_pos n hrh]
    rfl
  have hbd := slobodeckijPos_logScaled_bound psiCut psiCut_contDiff.continuous 1 L₁
    (fun s => by rw [abs_of_nonneg (psiCut_nonneg s)]; exact psiCut_le_one s)
    (fun s hs => by rw [psiCut_eq_one_of_nonpos hs, psiCut_eq_one_of_nonpos le_rfl])
    (fun s hs => by rw [psiCut_eq_zero_of_one_le hs, psiCut_eq_zero_of_one_le le_rfl])
    hlip (cutScale n) (cutScale_ge_two n)
  calc slobodeckijFull (edgeCut n)
      ≤ 4 * slobodeckijPos (edgeCut n) := h4
    _ ≤ 4 * ENNReal.ofReal ((100 * L₁ ^ 2 + 256 * 1 ^ 2) / cutScale n) := by
        rw [hpos_eq]; gcongr
    _ = ENNReal.ofReal (4 * (100 * L₁ ^ 2 + 256) * invCutScale n) := by
        rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; unfold invCutScale; ring

private theorem slobodeckij_xDerivRightCut_neg_bound (L₁ : ℝ)
    (hb1 : ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ L₁) (n : ℕ) :
    (∫⁻ r in Set.Iio (0 : ℝ), ∫⁻ h in Set.Ioi (0 : ℝ),
      slobodeckijIntegrand (xDerivRightCut n) r h) ≤
      ENNReal.ofReal (L₁ ^ 2 * invCutScale n) := by
  let w := xDerivRightCut n
  let N := cutScale n
  have hNpos : 0 < N := cutScale_pos n
  have himg : Neg.neg '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
    ext y; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
    exact ⟨fun ⟨a, ha, h⟩ => by linarith, fun hy => ⟨-y, by linarith, neg_neg y⟩⟩
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_Ioi (a := (0 : ℝ)))
    (f := fun a : ℝ => -a) (f' := fun _ => -1)
    (fun a _ => (hasDerivAt_id a).neg.hasDerivWithinAt)
    (fun _ _ _ _ h => neg_injective h)
    (fun r => ∫⁻ h in Set.Ioi (0 : ℝ), slobodeckijIntegrand w r h)
  rw [himg] at hcov
  rw [hcov]
  have hstep1 :
      (∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal |-1| *
        ∫⁻ h in Set.Ioi (0 : ℝ), slobodeckijIntegrand w (-a) h) =
      ∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (w s ^ 2 / (s + a) ^ 2) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
    rw [abs_neg, abs_one, ENNReal.ofReal_one, one_mul]
    have hwa : w (-a) = 0 := by
      dsimp only [w]
      rw [xDerivRightCut_eq]
      simp only [show -a ≤ 0 by linarith [ha.out], ↓reduceIte]
    have hzero_lo : ∀ h ∈ Set.Ioc (0 : ℝ) a, slobodeckijIntegrand w (-a) h = 0 := fun h hh => by
      have h1 : w (-a + h) = 0 := by
        dsimp only [w]; rw [xDerivRightCut_eq]
        simp only [show -a + h ≤ 0 by linarith [hh.2], ↓reduceIte]
      dsimp only [slobodeckijIntegrand]
      rw [h1, hwa, sub_self, zero_pow (by decide), zero_div, ENNReal.ofReal_zero]
    have hu : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) a ∪ Set.Ioi a :=
      (Set.Ioc_union_Ioi_eq_Ioi ha.out.le).symm
    have hd : Disjoint (Set.Ioc (0 : ℝ) a) (Set.Ioi a) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2.out
    nth_rw 1 [hu]
    rw [lintegral_union measurableSet_Ioi hd,
      setLIntegral_eq_zero (measurableSet_Ioc (a := (0 : ℝ)) (b := a)) hzero_lo, zero_add]
    have himg2 : (fun s : ℝ => a + s) '' Set.Ioi (0 : ℝ) = Set.Ioi a := by
      ext h; simp only [Set.mem_image, Set.mem_Ioi]
      exact ⟨fun ⟨s, hs, hh⟩ => by linarith, fun hh => ⟨h - a, by linarith, by ring⟩⟩
    have hcov2 := lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_Ioi (a := (0 : ℝ)))
      (f := fun s : ℝ => a + s) (f' := fun _ => 1)
      (fun s _ => ((hasDerivAt_id s).const_add a).hasDerivWithinAt)
      (fun _ _ _ _ h => by linarith) (fun h => slobodeckijIntegrand w (-a) h)
    rw [himg2] at hcov2
    rw [hcov2]
    refine setLIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) fun s _ => ?_
    rw [abs_one, ENNReal.ofReal_one, one_mul]
    dsimp only [slobodeckijIntegrand]
    rw [hwa, sub_zero, neg_add_cancel_left, add_comm a s]
  rw [hstep1]
  have hmeas2 : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (w p.2 ^ 2 / (p.2 + p.1) ^ 2))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    refine Measurable.aemeasurable (ENNReal.measurable_ofReal.comp ?_)
    have hwc : Continuous w := (xDerivRightCut_contDiff n).continuous
    exact ((hwc.measurable.comp measurable_snd).pow_const 2).div
      ((measurable_snd.add measurable_fst).pow_const 2)
  rw [lintegral_lintegral_swap hmeas2]
  have hinner_s : ∀ s ∈ Set.Ioi (0 : ℝ),
      (∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal (w s ^ 2 / (s + a) ^ 2)) ≤
        ENNReal.ofReal (w s ^ 2 / s) := fun s hs => by
    have hrew : (∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal (w s ^ 2 / (s + a) ^ 2)) =
        ENNReal.ofReal (w s ^ 2) * ∫⁻ a in Set.Ioi (0 : ℝ), invAddSq s a := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
      dsimp only [invAddSq]
      rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_one_div]
    rw [hrew]
    have hle := lintegral_invAddSq_le s hs.out
    calc ENNReal.ofReal (w s ^ 2) * ∫⁻ a in Set.Ioi (0 : ℝ), invAddSq s a
        ≤ ENNReal.ofReal (w s ^ 2) * ENNReal.ofReal (1 / s) := by gcongr
      _ = ENNReal.ofReal (w s ^ 2 / s) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_one_div]
  refine (setLIntegral_mono' measurableSet_Ioi hinner_s).trans ?_
  have himgE : Real.exp '' (Set.univ : Set ℝ) = Set.Ioi (0 : ℝ) := by
    ext y; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi]
    exact ⟨fun ⟨u, hu⟩ => hu ▸ Real.exp_pos u, fun hy => ⟨Real.log y, Real.exp_log hy⟩⟩
  have hcovE := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (f := Real.exp) (f' := Real.exp)
    (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt)
    (fun _ _ _ _ h => Real.exp_injective h) (fun s => ENNReal.ofReal (w s ^ 2 / s))
  rw [himgE, Measure.restrict_univ] at hcovE
  rw [hcovE]
  have hsimpE : (∫⁻ u : ℝ, ENNReal.ofReal |Real.exp u| *
      ENNReal.ofReal (w (Real.exp u) ^ 2 / Real.exp u)) =
      ∫⁻ u : ℝ, ENNReal.ofReal (w (Real.exp u) ^ 2) :=
    lintegral_congr fun u => by
      rw [abs_of_pos (Real.exp_pos u), ← ENNReal.ofReal_mul (Real.exp_pos u).le,
        mul_div_cancel₀ _ (Real.exp_pos u).ne']
  rw [hsimpE]
  let I : Set ℝ := Set.Icc (-2 * N) (-N)
  have hresI : (∫⁻ u : ℝ, ENNReal.ofReal (w (Real.exp u) ^ 2)) =
      ∫⁻ u in I, ENNReal.ofReal (w (Real.exp u) ^ 2) := by
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun u => ?_
    by_cases hu : u ∈ I
    · rw [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu]
      simp only [I, Set.mem_Icc, not_and_or, not_le] at hu
      have hw0 : w (Real.exp u) = 0 := hu.elim
        (fun hlt => xDerivRightCut_eq_zero_of_le n (Real.exp_le_exp.mpr hlt.le))
        (fun hgt => xDerivRightCut_eq_zero_of_ge n (Real.exp_le_exp.mpr hgt.le))
      rw [hw0, zero_pow (by decide), ENNReal.ofReal_zero]
  rw [hresI]
  calc (∫⁻ u in I, ENNReal.ofReal (w (Real.exp u) ^ 2))
      ≤ ∫⁻ _ in I, ENNReal.ofReal (L₁ ^ 2 / N ^ 2) := by
        refine setLIntegral_mono' measurableSet_Icc fun u _ => ENNReal.ofReal_le_ofReal ?_
        dsimp only [w, N]
        rw [xDerivRightCut_eq]
        simp only [not_le.mpr (Real.exp_pos u), ↓reduceIte, cutLogArg, Real.log_exp,
          invCutScale, ← div_eq_mul_inv, div_pow]
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb1 _) 2
    _ = ENNReal.ofReal (L₁ ^ 2 / N ^ 2) * volume I := setLIntegral_const _ _
    _ = ENNReal.ofReal (L₁ ^ 2 * invCutScale n) := by
        dsimp only [I]
        rw [Real.volume_Icc, show -N - -2 * N = N by ring, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; unfold invCutScale; dsimp only [N]; field_simp [hNpos.ne']

private theorem slobodeckijFull_xDerivRightCut_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      slobodeckijFull (xDerivRightCut n) ≤ ENNReal.ofReal (C * invCutScale n) := by
  obtain ⟨L₁, L₂, _, _, hb1, _, _, hlip2⟩ := exists_smoothTransition_deriv_bounds
  let q : ℝ → ℝ := deriv Real.smoothTransition
  have hq_cont : Continuous q :=
    (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).continuous_deriv le_rfl
  refine ⟨100 * L₂ ^ 2 + 257 * L₁ ^ 2, by positivity, fun n => ?_⟩
  let w := xDerivRightCut n
  let N := cutScale n
  have hN : 2 ≤ N := cutScale_ge_two n
  have hNpos : 0 < N := cutScale_pos n
  unfold slobodeckijFull
  have hmeasW : AEMeasurable (fun p : ℝ × ℝ => slobodeckijIntegrand w p.2 p.1)
      (((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)) := by
    refine Measurable.aemeasurable (ENNReal.measurable_ofReal.comp ?_)
    have hwc : Continuous w := (xDerivRightCut_contDiff n).continuous
    exact (((hwc.measurable.comp (measurable_snd.add measurable_fst)).sub
      (hwc.measurable.comp measurable_snd)).pow_const 2).div (measurable_fst.pow_const 2)
  rw [lintegral_lintegral_swap hmeasW]
  have hdisj : Disjoint (Set.Ioi (0 : ℝ)) (Set.Iio (0 : ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_gt h1.out h2.out
  rw [← setLIntegral_univ, ← setLIntegral_congr ae_union_Ioi_Iio_univ,
    lintegral_union measurableSet_Iio hdisj]
  have hpos_part : slobodeckijPos w ≤ ENNReal.ofReal ((100 * L₂ ^ 2 + 256 * L₁ ^ 2) / N) := by
    have hrew : slobodeckijPos w =
        ENNReal.ofReal (1 / N ^ 2) * slobodeckijPos (logScaledFn q N) := by
      unfold slobodeckijPos
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun h hh => ?_
      dsimp only [slobodeckijIntegrand, logScaledFn]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hrp : 0 < r := hr.out
      have hrh : 0 < r + h := by linarith [hh.out]
      dsimp only [w, q, N]
      rw [xDerivRightCut_eq, xDerivRightCut_eq]
      simp only [not_le.mpr hrh, not_le.mpr hrp, ↓reduceIte]
      unfold cutLogArg invCutScale
      ring
    rw [hrew]
    have hbd := slobodeckijPos_logScaled_bound q hq_cont L₁ L₂ hb1
      (fun s hs => by
        dsimp only [q]
        rw [deriv_smoothTransition_eq_zero_of_nonpos hs,
          deriv_smoothTransition_eq_zero_of_nonpos le_rfl])
      (fun s hs => by
        dsimp only [q]
        rw [deriv_smoothTransition_eq_zero_of_one_le hs,
          deriv_smoothTransition_eq_zero_of_one_le le_rfl])
      hlip2 N hN
    calc ENNReal.ofReal (1 / N ^ 2) * _
        ≤ ENNReal.ofReal (1 / N ^ 2) * ENNReal.ofReal ((100 * L₂ ^ 2 + 256 * L₁ ^ 2) / N) := by
          gcongr
      _ = ENNReal.ofReal ((1 / N ^ 2) * ((100 * L₂ ^ 2 + 256 * L₁ ^ 2) / N)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal ((100 * L₂ ^ 2 + 256 * L₁ ^ 2) / N) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : 1 / N ^ 2 ≤ 1 := by rw [div_le_one (sq_pos_of_pos hNpos)]; nlinarith
          nlinarith [div_nonneg (add_nonneg
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 100) (sq_nonneg L₂))
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 256) (sq_nonneg L₁))) hNpos.le]
  have hneg_part := slobodeckij_xDerivRightCut_neg_bound L₁ hb1 n
  calc _ ≤ ENNReal.ofReal ((100 * L₂ ^ 2 + 256 * L₁ ^ 2) / N) +
        ENNReal.ofReal (L₁ ^ 2 * invCutScale n) := add_le_add hpos_part hneg_part
    _ = ENNReal.ofReal ((100 * L₂ ^ 2 + 257 * L₁ ^ 2) * invCutScale n) := by
        rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg (sq_nonneg L₁) (invCutScale_nonneg n))]
        congr 1; unfold invCutScale; dsimp only [N]; ring

private def halfSobolevDiffRhs (u : PauliJordan.SpatialSchwartz) : ℝ≥0∞ :=
  ∫⁻ h in Set.Ioi (0 : ℝ), ENNReal.ofReal (h ^ 2)⁻¹ *
    ∫⁻ x : Momentum,
      ENNReal.ofReal ((u (x + h • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) - u x) ^ 2)

private theorem halfSobolev_spatialInverseFourier_le (u : PauliJordan.SpatialSchwartz) :
    (∫⁻ p : Momentum, ENNReal.ofReal (|p 0| * ‖PauliJordan.spatialInverseFourier u p‖ ^ 2)) ≤
      halfSobolevDiffRhs u := by
  let e₀ : Momentum := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hplanch (h : ℝ) :
      (∫⁻ p : Momentum,
        ENNReal.ofReal (‖(Real.fourierChar (-h * p 0) : ℂ) - 1‖ ^ 2 *
          ‖PauliJordan.spatialInverseFourier u p‖ ^ 2)) =
      ∫⁻ x : Momentum, ENNReal.ofReal ((u (x + h • e₀) - u x) ^ 2) := by
    let uShift : PauliJordan.SpatialSchwartz := SchwartzMap.compSubConstCLM ℝ (-(h • e₀)) u
    let diff : PauliJordan.SpatialSchwartz := uShift - u
    have hdiff_apply (x : Momentum) : diff x = u (x + h • e₀) - u x := by
      change u (x - -(h • e₀)) - u x = _; rw [sub_neg_eq_add]
    have hF_shift (p : Momentum) :
        PauliJordan.spatialInverseFourier uShift p =
          (Real.fourierChar (-h * p 0) : ℂ) * PauliJordan.spatialInverseFourier u p := by
      let f : Momentum → ℂ := fun y => (u y : ℂ)
      have ht := congrFun (VectorFourier.fourierIntegral_comp_add_right
        Real.fourierChar volume (-innerₗ Momentum) f (h • e₀)) p
      change fourierInv (fun y => f (y + h • e₀)) p =
        Real.fourierChar ((-innerₗ Momentum) (h • e₀) p) • fourierInv f p at ht
      have hinner : (-innerₗ Momentum) (h • e₀) p = -h * p 0 := by
        simp only [LinearMap.neg_apply, innerₗ_apply_apply, inner_smul_left, RCLike.conj_to_real]
        have he : inner ℝ e₀ p = p 0 := by
          simpa only [e₀, one_mul, conj_trivial] using
            EuclideanSpace.inner_single_left (0 : Fin 3) (1 : ℝ) p
        rw [he]; ring
      rw [hinner, Circle.smul_def, smul_eq_mul] at ht
      change fourierInv (SchwartzMap.postcompCLM Complex.ofRealCLM uShift) p = _
      rw [SchwartzMap.fourierInv_coe]
      have hfun : (fun y : Momentum => (SchwartzMap.postcompCLM Complex.ofRealCLM uShift) y) =
          fun y => f (y + h • e₀) := by
        funext y; change (u (y - -(h • e₀)) : ℂ) = (u (y + h • e₀) : ℂ); rw [sub_neg_eq_add]
      change fourierInv (fun y => (SchwartzMap.postcompCLM Complex.ofRealCLM uShift) y) p = _
      rw [hfun, ht]
      change _ = (Real.fourierChar (-h * p 0) : ℂ) *
        fourierInv (SchwartzMap.postcompCLM Complex.ofRealCLM u) p
      rw [SchwartzMap.fourierInv_coe]; rfl
    have hF_diff (p : Momentum) :
        PauliJordan.spatialInverseFourier diff p =
          ((Real.fourierChar (-h * p 0) : ℂ) - 1) * PauliJordan.spatialInverseFourier u p := by
      change PauliJordan.spatialInverseFourier (uShift - u) p = _
      rw [map_sub, sub_apply, hF_shift p]; ring
    have hP := SchwartzMap.integral_norm_sq_fourierInv
      (SchwartzMap.postcompCLM Complex.ofRealCLM diff)
    have hL_eq : (∫ p : Momentum, ‖PauliJordan.spatialInverseFourier diff p‖ ^ 2) =
        ∫ p : Momentum,
          ‖(Real.fourierChar (-h * p 0) : ℂ) - 1‖ ^ 2 *
            ‖PauliJordan.spatialInverseFourier u p‖ ^ 2 := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      change ‖PauliJordan.spatialInverseFourier diff p‖ ^ 2 = _
      rw [hF_diff p, norm_mul, mul_pow]
    have hR_eq : (∫ x : Momentum, ‖(SchwartzMap.postcompCLM Complex.ofRealCLM diff) x‖ ^ 2) =
        ∫ x : Momentum, (u (x + h • e₀) - u x) ^ 2 := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      change ‖(diff x : ℂ)‖ ^ 2 = _
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hdiff_apply x]
    have hintL : Integrable (fun p : Momentum =>
        ‖(Real.fourierChar (-h * p 0) : ℂ) - 1‖ ^ 2 *
          ‖PauliJordan.spatialInverseFourier u p‖ ^ 2) := by
      have hsq_int : Integrable (fun p : Momentum =>
          ‖PauliJordan.spatialInverseFourier diff p‖ ^ 2) := by
        have hmem : MemLp (PauliJordan.spatialInverseFourier diff) 2 volume :=
          (PauliJordan.spatialInverseFourier diff).memLp 2 (by norm_num) volume
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          hmem.integrable_norm_rpow (by norm_num) (by norm_num)
      refine hsq_int.congr (Filter.Eventually.of_forall fun p => ?_)
      change ‖PauliJordan.spatialInverseFourier diff p‖ ^ 2 = _
      rw [hF_diff p, norm_mul, mul_pow]
    have hintR : Integrable (fun x : Momentum => (u (x + h • e₀) - u x) ^ 2) := by
      have hsq_int : Integrable (fun x : Momentum => ‖diff x‖ ^ 2) := by
        have hmem : MemLp diff 2 volume := diff.memLp 2 (by norm_num) volume
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          hmem.integrable_norm_rpow (by norm_num) (by norm_num)
      refine hsq_int.congr (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Real.norm_eq_abs, sq_abs, hdiff_apply x]
    rw [← ofReal_integral_eq_lintegral_ofReal hintL
        (Filter.Eventually.of_forall fun _ => by positivity),
      ← ofReal_integral_eq_lintegral_ofReal hintR
        (Filter.Eventually.of_forall fun _ => by positivity)]
    congr 1; rw [← hL_eq, ← hR_eq]; exact hP
  have hrew_rhs : halfSobolevDiffRhs u =
      ∫⁻ p : Momentum,
        (∫⁻ h in Set.Ioi (0 : ℝ),
          ENNReal.ofReal ((h ^ 2)⁻¹ * ‖(Real.fourierChar (-h * p 0) : ℂ) - 1‖ ^ 2)) *
          ENNReal.ofReal (‖PauliJordan.spatialInverseFourier u p‖ ^ 2) := by
    unfold halfSobolevDiffRhs
    have h1 : (∫⁻ h in Set.Ioi (0 : ℝ), ENNReal.ofReal (h ^ 2)⁻¹ *
        ∫⁻ x : Momentum, ENNReal.ofReal ((u (x + h • e₀) - u x) ^ 2)) =
        ∫⁻ h in Set.Ioi (0 : ℝ), ∫⁻ p : Momentum,
          ENNReal.ofReal ((h ^ 2)⁻¹ * ‖(Real.fourierChar (-h * p 0) : ℂ) - 1‖ ^ 2) *
            ENNReal.ofReal (‖PauliJordan.spatialInverseFourier u p‖ ^ 2) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun h _ => ?_
      rw [← hplanch h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun p => ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_assoc]
    rw [h1]
    have hm1 : Measurable (fun q : ℝ × Momentum =>
        ENNReal.ofReal ((q.1 ^ 2)⁻¹ * ‖(Real.fourierChar (-q.1 * q.2 0) : ℂ) - 1‖ ^ 2)) := by
      refine ENNReal.measurable_ofReal.comp ((measurable_fst.pow_const 2).inv.mul ?_)
      have hproj : Continuous (fun q : ℝ × Momentum => -q.1 * q.2 0) :=
        continuous_fst.neg.mul ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_snd)
      exact (((continuous_subtypeVal.comp (Real.continuous_fourierChar.comp hproj)).sub
        continuous_const).norm.pow 2).measurable
    have hm2 : Measurable (fun q : ℝ × Momentum =>
        ENNReal.ofReal (‖PauliJordan.spatialInverseFourier u q.2‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp
        (((PauliJordan.spatialInverseFourier u).continuous.comp
          continuous_snd).norm.pow 2).measurable
    rw [lintegral_lintegral_swap (hm1.mul hm2).aemeasurable]
    refine lintegral_congr fun p => lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
  rw [hrew_rhs]
  refine lintegral_mono fun p => ?_
  by_cases hp0 : p 0 = 0
  · rw [hp0, abs_zero, zero_mul, ENNReal.ofReal_zero]; exact bot_le
  · have ha_pos : 0 < |p 0| := abs_pos.mpr hp0
    let lo : ℝ := 1 / (6 * |p 0|)
    let hi : ℝ := 1 / (3 * |p 0|)
    have hlo_pos : 0 < lo := by positivity
    have hsub : Set.Icc lo hi ⊆ Set.Ioi (0 : ℝ) := fun h hh => hlo_pos.trans_le hh.1
    have hlower : ENNReal.ofReal |p 0| ≤
        ∫⁻ h in Set.Ioi (0 : ℝ),
          ENNReal.ofReal ((h ^ 2)⁻¹ * ‖(Real.fourierChar (-h * p 0) : ℂ) - 1‖ ^ 2) := by
      refine le_trans ?_ (MeasureTheory.lintegral_mono_set hsub)
      have hpt : ∀ h ∈ Set.Icc lo hi,
          ENNReal.ofReal (9 * |p 0| ^ 2) ≤
            ENNReal.ofReal ((h ^ 2)⁻¹ * ‖(Real.fourierChar (-h * p 0) : ℂ) - 1‖ ^ 2) := by
        intro h hh
        apply ENNReal.ofReal_le_ofReal
        have hpos : 0 < h := hlo_pos.trans_le hh.1
        have hinv : 9 * |p 0| ^ 2 ≤ (h ^ 2)⁻¹ := by
          rw [le_inv_comm₀ (by positivity) (sq_pos_of_pos hpos)]
          have h1 : h ^ 2 ≤ hi ^ 2 := pow_le_pow_left₀ hpos.le hh.2 2
          have h2 : hi ^ 2 = (9 * |p 0| ^ 2)⁻¹ := by dsimp only [hi]; field_simp [ha_pos.ne']; ring
          linarith
        have hnorm1 : 1 ≤ ‖(Real.fourierChar (-h * p 0) : ℂ) - 1‖ ^ 2 := by
          rw [Real.fourierChar_apply]
          set θ : ℝ := 2 * Real.pi * (-h * p 0)
          have hnorm_sq : ‖Complex.exp ((θ : ℝ) * Complex.I) - 1‖ ^ 2 =
              2 - 2 * Real.cos θ := by
            rw [Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq]
            have hre : (Complex.cos θ + Complex.sin θ * Complex.I - 1).re =
                Real.cos θ - 1 := by
              simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
            have him : (Complex.cos θ + Complex.sin θ * Complex.I - 1).im = Real.sin θ := by
              simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
            rw [Complex.normSq_apply, hre, him]
            nlinarith [Real.sin_sq_add_cos_sq θ]
          rw [hnorm_sq]
          have hcos_abs : Real.cos θ = Real.cos (2 * Real.pi * (h * |p 0|)) := by
            dsimp only [θ]
            rcases lt_or_gt_of_ne hp0 with hlt | hgt
            · rw [abs_of_neg hlt]; congr 1; ring
            · rw [abs_of_pos hgt, ← Real.cos_neg]; congr 1; ring
          rw [hcos_abs]
          have harg1 : Real.pi / 3 ≤ 2 * Real.pi * (h * |p 0|) := by
            have := mul_le_mul_of_nonneg_right hh.1 ha_pos.le
            rw [show lo * |p 0| = 1 / 6 by dsimp only [lo]; field_simp [ha_pos.ne']] at this
            nlinarith [Real.pi_pos]
          have harg2 : 2 * Real.pi * (h * |p 0|) ≤ Real.pi := by
            have := mul_le_mul_of_nonneg_right hh.2 ha_pos.le
            rw [show hi * |p 0| = 1 / 3 by dsimp only [hi]; field_simp [ha_pos.ne']] at this
            nlinarith [Real.pi_pos]
          have hcos_le : Real.cos (2 * Real.pi * (h * |p 0|)) ≤ 1 / 2 := by
            rw [← Real.cos_pi_div_three]
            exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) harg2 harg1
          linarith
        nlinarith [sq_nonneg |p 0|]
      calc ENNReal.ofReal |p 0|
          ≤ ENNReal.ofReal (9 * |p 0| ^ 2 * (hi - lo)) := by
            apply ENNReal.ofReal_le_ofReal
            have hlen : hi - lo = 1 / (6 * |p 0|) := by
              dsimp only [hi, lo]; field_simp [ha_pos.ne']; ring
            rw [hlen, show 9 * |p 0| ^ 2 * (1 / (6 * |p 0|)) = (3 / 2) * |p 0| by
              field_simp [ha_pos.ne']; ring]
            linarith
        _ = ENNReal.ofReal (9 * |p 0| ^ 2) * volume (Set.Icc lo hi) := by
            rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        _ = ∫⁻ _ in Set.Icc lo hi, ENNReal.ofReal (9 * |p 0| ^ 2) := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ h in Set.Icc lo hi,
            ENNReal.ofReal ((h ^ 2)⁻¹ * ‖(Real.fourierChar (-h * p 0) : ℂ) - 1‖ ^ 2) :=
          setLIntegral_mono' measurableSet_Icc hpt
    rw [ENNReal.ofReal_mul (abs_nonneg _)]
    gcongr

private def splitSpatialMeasEquiv : Momentum ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)

private theorem splitSpatialMeasEquiv_measurePreserving :
    MeasurePreserving splitSpatialMeasEquiv :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
    (PiLp.volume_preserving_ofLp (Fin 3))

private theorem splitSpatialMeasEquiv_symm_apply (r : ℝ) (y : Fin 2 → ℝ) :
    splitSpatialMeasEquiv.symm (r, y) = WithLp.toLp 2 (Fin.cons r y) := by
  ext i
  cases i using Fin.cases with
  | zero => simp [splitSpatialMeasEquiv]
  | succ j => simp [splitSpatialMeasEquiv]

private theorem continuous_splitSpatialMeasEquiv_symm :
    Continuous (splitSpatialMeasEquiv.symm : ℝ × (Fin 2 → ℝ) → Momentum) := by
  have heq : (splitSpatialMeasEquiv.symm : ℝ × (Fin 2 → ℝ) → Momentum) =
      fun z => WithLp.toLp 2 (Fin.cons z.1 z.2) := by
    funext ⟨r, y⟩; exact splitSpatialMeasEquiv_symm_apply r y
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (continuous_pi fun i =>
      Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i)

private theorem single_zero_add_cons (r h : ℝ) (y : Fin 2 → ℝ) :
    WithLp.toLp 2 (Fin.cons r y) + h • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) =
      WithLp.toLp 2 (Fin.cons (r + h) y) := by
  ext i
  cases i using Fin.cases with
  | zero => simp [PiLp.add_apply, PiLp.smul_apply]
  | succ j => simp [PiLp.add_apply, PiLp.smul_apply]

private theorem spatialSlice_perp_sq_bound (φ : PauliJordan.SpatialSchwartz) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ,
      (∫⁻ y : Fin 2 → ℝ,
        ENNReal.ofReal (φ (WithLp.toLp 2 (Fin.cons s y)) ^ 2)) ≤ ENNReal.ofReal M := by
  let S₀ : ℝ := SchwartzMap.seminorm ℝ 0 0 φ
  let S₄ : ℝ := SchwartzMap.seminorm ℝ 4 0 φ
  let A : ℝ := 2 * S₀ + 2 * S₄
  have hA : 0 ≤ A := by
    dsimp only [A, S₀, S₄]; linarith [apply_nonneg (SchwartzMap.seminorm ℝ 0 0) φ,
      apply_nonneg (SchwartzMap.seminorm ℝ 4 0) φ]
  have hpt (x : Momentum) : (1 + ‖x‖ ^ 2) ^ 2 * |φ x| ≤ A := by
    have h0 : |φ x| ≤ S₀ := by
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
        SchwartzMap.le_seminorm ℝ 0 0 φ x
    have h4 : ‖x‖ ^ 4 * |φ x| ≤ S₄ := by
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
        SchwartzMap.le_seminorm ℝ 4 0 φ x
    have h1 : (1 + ‖x‖ ^ 2) ^ 2 ≤ 2 + 2 * ‖x‖ ^ 4 := by nlinarith [sq_nonneg (‖x‖ ^ 2 - 1)]
    have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (φ x))
    dsimp only [A]; linarith
  have hpi : (∫⁻ t : ℝ, ENNReal.ofReal (1 + t ^ 2)⁻¹) = ENNReal.ofReal Real.pi := by
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_inv_one_add_sq
      (Filter.Eventually.of_forall fun _ => by positivity), integral_univ_inv_one_add_sq]
  refine ⟨A ^ 2 * Real.pi ^ 2, by positivity, fun s => ?_⟩
  have hbound_y (y : Fin 2 → ℝ) :
      φ (WithLp.toLp 2 (Fin.cons s y)) ^ 2 ≤
        A ^ 2 * ((1 + (y 0) ^ 2)⁻¹ * (1 + (y 1) ^ 2)⁻¹) := by
    set x : Momentum := WithLp.toLp 2 (Fin.cons s y)
    have hnorm : ‖x‖ ^ 2 = s ^ 2 + (y 0) ^ 2 + (y 1) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, x, Fin.cons_zero]
      rfl
    have hprod : (1 + (y 0) ^ 2) * (1 + (y 1) ^ 2) ≤ (1 + ‖x‖ ^ 2) ^ 2 := by
      rw [hnorm]
      nlinarith [sq_nonneg s, sq_nonneg (y 0), sq_nonneg (y 1),
        sq_nonneg ((y 0) ^ 2 - (y 1) ^ 2)]
    have hpos : 0 < (1 + (y 0) ^ 2) * (1 + (y 1) ^ 2) := by positivity
    have hfx : |φ x| ≤ A / (1 + ‖x‖ ^ 2) ^ 2 := by
      rw [le_div_iff₀ (by positivity), mul_comm]; exact hpt x
    have h1 : |φ x| ≤ A / ((1 + (y 0) ^ 2) * (1 + (y 1) ^ 2)) :=
      hfx.trans (div_le_div_of_nonneg_left hA hpos hprod)
    have h2 : φ x ^ 2 ≤ A ^ 2 / ((1 + (y 0) ^ 2) * (1 + (y 1) ^ 2)) ^ 2 := by
      rw [← sq_abs, ← div_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hge1 : 1 ≤ (1 + (y 0) ^ 2) * (1 + (y 1) ^ 2) := by
      nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    have h3 : A ^ 2 / ((1 + (y 0) ^ 2) * (1 + (y 1) ^ 2)) ^ 2 ≤
        A ^ 2 / ((1 + (y 0) ^ 2) * (1 + (y 1) ^ 2)) :=
      div_le_div_of_nonneg_left (sq_nonneg A) hpos (by nlinarith)
    calc φ x ^ 2 ≤ A ^ 2 / ((1 + (y 0) ^ 2) * (1 + (y 1) ^ 2)) := h2.trans h3
      _ = A ^ 2 * ((1 + (y 0) ^ 2)⁻¹ * (1 + (y 1) ^ 2)⁻¹) := by rw [div_eq_mul_inv, mul_inv]
  calc (∫⁻ y : Fin 2 → ℝ, ENNReal.ofReal (φ (WithLp.toLp 2 (Fin.cons s y)) ^ 2))
      ≤ ∫⁻ y : Fin 2 → ℝ,
          ENNReal.ofReal (A ^ 2 * ((1 + (y 0) ^ 2)⁻¹ * (1 + (y 1) ^ 2)⁻¹)) :=
        lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hbound_y y)
    _ = ENNReal.ofReal (A ^ 2) *
        ∫⁻ y : Fin 2 → ℝ, ENNReal.ofReal (1 + (y 0) ^ 2)⁻¹ *
          ENNReal.ofReal (1 + (y 1) ^ 2)⁻¹ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y => ?_
        rw [ENNReal.ofReal_mul (sq_nonneg A), ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (A ^ 2) * (ENNReal.ofReal Real.pi * ENNReal.ofReal Real.pi) := by
        congr 1
        have hcomp := (volume_preserving_finTwoArrow ℝ).lintegral_comp_emb
          (MeasurableEquiv.finTwoArrow).measurableEmbedding
          (fun p : ℝ × ℝ => ENNReal.ofReal (1 + p.1 ^ 2)⁻¹ * ENNReal.ofReal (1 + p.2 ^ 2)⁻¹)
        change (∫⁻ y : Fin 2 → ℝ,
            (fun p : ℝ × ℝ => ENNReal.ofReal (1 + p.1 ^ 2)⁻¹ * ENNReal.ofReal (1 + p.2 ^ 2)⁻¹)
              (MeasurableEquiv.finTwoArrow y)) = _
        rw [hcomp, Measure.volume_eq_prod, lintegral_prod]
        · simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hpi,
            lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hpi]
        · have hm1 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (1 + p.1 ^ 2)⁻¹) :=
            ENNReal.measurable_ofReal.comp (measurable_const.add (measurable_fst.pow_const 2)).inv
          have hm2 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (1 + p.2 ^ 2)⁻¹) :=
            ENNReal.measurable_ofReal.comp (measurable_const.add (measurable_snd.pow_const 2)).inv
          exact (hm1.mul hm2).aemeasurable
    _ = ENNReal.ofReal (A ^ 2 * Real.pi ^ 2) := by
        rw [← ENNReal.ofReal_mul Real.pi_pos.le, ← ENNReal.ofReal_mul (sq_nonneg A)]
        congr 1; ring

private theorem sq_intervalIntegral_le (g : ℝ → ℝ) (hg : Continuous g) {h : ℝ} (hh : 0 < h) :
    (∫ t in (0 : ℝ)..h, g t) ^ 2 ≤ h * ∫ t in (0 : ℝ)..h, g t ^ 2 := by
  rw [intervalIntegral.integral_of_le hh.le, intervalIntegral.integral_of_le hh.le]
  have hg1 : IntegrableOn g (Set.Ioc 0 h) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le).mp (hg.intervalIntegrable 0 h)
  have hg2 : IntegrableOn (fun t : ℝ => g t ^ 2) (Set.Ioc 0 h) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le).mp ((hg.pow 2).intervalIntegrable 0 h)
  have hc1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc 0 h) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le).mp
      (continuous_const.intervalIntegrable 0 h)
  let c : ℝ := (∫ t in Set.Ioc (0 : ℝ) h, g t) / h
  have h0 : 0 ≤ ∫ t in Set.Ioc (0 : ℝ) h, (g t - c) ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hfun : (fun t : ℝ => (g t - c) ^ 2) =
      fun t => g t ^ 2 - 2 * c * g t + c ^ 2 * 1 := by funext t; ring
  have h1val : (∫ _ in Set.Ioc (0 : ℝ) h, (1 : ℝ)) = h := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hh.le]
  rw [hfun] at h0
  have hsub_int : IntegrableOn (fun t : ℝ => g t ^ 2 - 2 * c * g t) (Set.Ioc 0 h) :=
    hg2.sub (hg1.const_mul (2 * c))
  have hconst_int : IntegrableOn (fun _ : ℝ => c ^ 2 * (1 : ℝ)) (Set.Ioc 0 h) :=
    hc1.const_mul (c ^ 2)
  have hadd_eq : (∫ t in Set.Ioc (0 : ℝ) h, g t ^ 2 - 2 * c * g t + c ^ 2 * 1) =
      (∫ t in Set.Ioc (0 : ℝ) h, g t ^ 2) - 2 * c * (∫ t in Set.Ioc (0 : ℝ) h, g t) +
        c ^ 2 * h := by
    rw [integral_add hsub_int hconst_int, integral_sub hg2 (hg1.const_mul (2 * c)),
      integral_const_mul, integral_const_mul, h1val]
  rw [hadd_eq] at h0
  have hmul := mul_nonneg h0 hh.le
  have halg : ((∫ t in Set.Ioc (0 : ℝ) h, g t ^ 2) - 2 * c * (∫ t in Set.Ioc (0 : ℝ) h, g t) +
      c ^ 2 * h) * h =
      h * (∫ t in Set.Ioc (0 : ℝ) h, g t ^ 2) - (∫ t in Set.Ioc (0 : ℝ) h, g t) ^ 2 := by
    dsimp only [c]; field_simp [hh.ne']; ring
  linarith

private theorem halfSobolev_mul_second_small (φ : PauliJordan.SpatialSchwartz)
    (Mdφ : ℝ) (hMdφ : 0 ≤ Mdφ)
    (hbd_dφ : ∀ s : ℝ, (∫⁻ y : Fin 2 → ℝ,
      ENNReal.ofReal (PauliJordan.spatialCoordinateDeriv 0 φ
        (WithLp.toLp 2 (Fin.cons s y)) ^ 2)) ≤ ENNReal.ofReal Mdφ)
    (k : ℝ → ℝ) (hk : Function.HasTemperateGrowth k) (K R h : ℝ)
    (hR : 0 ≤ R) (hh : 0 < h)
    (hkK : ∀ r : ℝ, |k r| ≤ K) (hkR : ∀ r : ℝ, R ≤ |r| → k r = 0) :
    (∫⁻ x : Momentum, ENNReal.ofReal
      (2 * k (x 0) ^ 2 *
        (φ (x + h • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) - φ x) ^ 2)) ≤
      ENNReal.ofReal (4 * Mdφ * K ^ 2 * R * h ^ 2) := by
  let e₀ : Momentum := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let dφ : PauliJordan.SpatialSchwartz := PauliJordan.spatialCoordinateDeriv 0 φ
  have hmp := splitSpatialMeasEquiv_measurePreserving.symm
  rw [← hmp.lintegral_comp_emb splitSpatialMeasEquiv.symm.measurableEmbedding]
  rw [Measure.volume_eq_prod, lintegral_prod]
  · have hinner_le (r : ℝ) :
        (∫⁻ y : Fin 2 → ℝ, ENNReal.ofReal
          (2 * k ((splitSpatialMeasEquiv.symm (r, y)) 0) ^ 2 *
            (φ (splitSpatialMeasEquiv.symm (r, y) + h • e₀) -
              φ (splitSpatialMeasEquiv.symm (r, y))) ^ 2)) ≤
        Set.indicator (Set.Icc (-R) R) (fun _ => ENNReal.ofReal (2 * Mdφ * K ^ 2 * h ^ 2)) r := by
      by_cases hr : r ∈ Set.Icc (-R) R
      · rw [Set.indicator_of_mem hr]
        have hftc (y : Fin 2 → ℝ) :
            (φ (WithLp.toLp 2 (Fin.cons (r + h) y)) - φ (WithLp.toLp 2 (Fin.cons r y))) ^ 2 ≤
              h * ∫ t in (0 : ℝ)..h, dφ (WithLp.toLp 2 (Fin.cons (r + t) y)) ^ 2 := by
          let x₀ : Momentum := WithLp.toLp 2 (Fin.cons r y)
          let γ : ℝ → Momentum := fun t => x₀ + t • e₀
          have hγ_eq (t : ℝ) : γ t = WithLp.toLp 2 (Fin.cons (r + t) y) :=
            single_zero_add_cons r t y
          have hγ (t : ℝ) : HasDerivAt γ e₀ t :=
            (((hasDerivAt_id t).smul_const e₀).const_add x₀).congr_deriv (one_smul ℝ e₀)
          have hcomp (t : ℝ) : HasDerivAt (fun s : ℝ => φ (γ s)) (dφ (γ t)) t :=
            (φ.hasFDerivAt (γ t)).comp_hasDerivAt t (hγ t)
          have hcont_g : Continuous (fun t : ℝ => dφ (γ t)) :=
            dφ.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
          have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t _ => hcomp t) (hcont_g.intervalIntegrable 0 h)
          have hcs := sq_intervalIntegral_le (fun t => dφ (γ t)) hcont_g hh
          rw [hsub, show γ 0 = x₀ by simp [γ], hγ_eq h] at hcs
          simpa only [hγ_eq] using hcs
        have hstep_y :
            (∫⁻ y : Fin 2 → ℝ, ENNReal.ofReal
              (2 * k ((splitSpatialMeasEquiv.symm (r, y)) 0) ^ 2 *
                (φ (splitSpatialMeasEquiv.symm (r, y) + h • e₀) -
                  φ (splitSpatialMeasEquiv.symm (r, y))) ^ 2)) ≤
            ENNReal.ofReal (2 * K ^ 2 * h) *
              ∫⁻ y : Fin 2 → ℝ, ∫⁻ t in Set.Ioc (0 : ℝ) h,
                ENNReal.ofReal (dφ (WithLp.toLp 2 (Fin.cons (r + t) y)) ^ 2) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono fun y => ?_
          rw [splitSpatialMeasEquiv_symm_apply, single_zero_add_cons]
          have h0 : (WithLp.toLp 2 (Fin.cons r y) : Momentum) 0 = r := rfl
          rw [h0]
          have hkr : k r ^ 2 ≤ K ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hkK r) 2
          have hc : Continuous (fun t : ℝ => dφ (WithLp.toLp 2 (Fin.cons (r + t) y)) ^ 2) :=
            (dφ.continuous.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
              (continuous_pi fun i => Fin.cases (continuous_const.add continuous_id)
                (fun _ => continuous_const) i))).pow 2
          have hint_t : IntegrableOn
              (fun t : ℝ => dφ (WithLp.toLp 2 (Fin.cons (r + t) y)) ^ 2) (Set.Ioc 0 h) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le).mp (hc.intervalIntegrable 0 h)
          rw [← ofReal_integral_eq_lintegral_ofReal hint_t
            (Filter.Eventually.of_forall fun _ => sq_nonneg _),
            ← ENNReal.ofReal_mul (by positivity), ← intervalIntegral.integral_of_le hh.le]
          apply ENNReal.ofReal_le_ofReal
          have h1 := mul_le_mul_of_nonneg_left (hftc y) (by positivity : 0 ≤ 2 * k r ^ 2)
          have h2 : 0 ≤ h * ∫ t in (0 : ℝ)..h, dφ (WithLp.toLp 2 (Fin.cons (r + t) y)) ^ 2 :=
            mul_nonneg hh.le (intervalIntegral.integral_nonneg hh.le fun _ _ => sq_nonneg _)
          nlinarith
        refine hstep_y.trans ?_
        have hmeas_yt : AEMeasurable (fun p : (Fin 2 → ℝ) × ℝ =>
            ENNReal.ofReal (dφ (WithLp.toLp 2 (Fin.cons (r + p.2) p.1)) ^ 2))
            ((volume : Measure (Fin 2 → ℝ)).prod (volume.restrict (Set.Ioc (0 : ℝ) h))) := by
          refine Measurable.aemeasurable (ENNReal.measurable_ofReal.comp ?_)
          have hc : Continuous (fun p : (Fin 2 → ℝ) × ℝ =>
              dφ (WithLp.toLp 2 (Fin.cons (r + p.2) p.1)) ^ 2) :=
            (dφ.continuous.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
              (continuous_pi fun i => Fin.cases (continuous_const.add continuous_snd)
                (fun j => (continuous_apply j).comp continuous_fst) i))).pow 2
          exact hc.measurable
        rw [lintegral_lintegral_swap hmeas_yt]
        have hinner_t : (∫⁻ t in Set.Ioc (0 : ℝ) h, ∫⁻ y : Fin 2 → ℝ,
            ENNReal.ofReal (dφ (WithLp.toLp 2 (Fin.cons (r + t) y)) ^ 2)) ≤
            ∫⁻ _ in Set.Ioc (0 : ℝ) h, ENNReal.ofReal Mdφ :=
          setLIntegral_mono' measurableSet_Ioc fun t _ => hbd_dφ (r + t)
        calc ENNReal.ofReal (2 * K ^ 2 * h) * _
            ≤ ENNReal.ofReal (2 * K ^ 2 * h) *
                ∫⁻ _ in Set.Ioc (0 : ℝ) h, ENNReal.ofReal Mdφ := by gcongr
          _ = ENNReal.ofReal (2 * Mdφ * K ^ 2 * h ^ 2) := by
              rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
                ← ENNReal.ofReal_mul hMdφ, ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
      · rw [Set.indicator_of_notMem hr]
        have hkr : k r = 0 := by
          apply hkR r
          simp only [Set.mem_Icc, not_and_or, not_le] at hr
          rcases hr with hlt | hgt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hzero : (fun y : Fin 2 → ℝ => ENNReal.ofReal
            (2 * k ((splitSpatialMeasEquiv.symm (r, y)) 0) ^ 2 *
              (φ (splitSpatialMeasEquiv.symm (r, y) + h • e₀) -
                φ (splitSpatialMeasEquiv.symm (r, y))) ^ 2)) = fun _ => 0 := by
          funext y
          rw [splitSpatialMeasEquiv_symm_apply]
          change ENNReal.ofReal (2 * k r ^ 2 * _) = 0
          rw [hkr, zero_pow (by decide), mul_zero, zero_mul, ENNReal.ofReal_zero]
        rw [hzero, lintegral_zero]
    calc _ ≤ ∫⁻ r : ℝ, Set.indicator (Set.Icc (-R) R)
          (fun _ => ENNReal.ofReal (2 * Mdφ * K ^ 2 * h ^ 2)) r := lintegral_mono hinner_le
      _ = ENNReal.ofReal (2 * Mdφ * K ^ 2 * h ^ 2) * volume (Set.Icc (-R) R) := by
          rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
      _ = ENNReal.ofReal (4 * Mdφ * K ^ 2 * R * h ^ 2) := by
          rw [Real.volume_Icc, show R - -R = 2 * R by ring,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  · refine Measurable.aemeasurable (ENNReal.measurable_ofReal.comp ?_)
    have hsym := continuous_splitSpatialMeasEquiv_symm
    have hp0 := (EuclideanSpace.proj (0 : Fin 3)).continuous.comp hsym
    exact ((continuous_const.mul ((hk.1.continuous.comp hp0).pow 2)).mul
      (((φ.continuous.comp (hsym.add continuous_const)).sub
        (φ.continuous.comp hsym)).pow 2)).measurable

private theorem halfSobolev_mul_second_large (φ : PauliJordan.SpatialSchwartz)
    (Mφ : ℝ) (hMφ : 0 ≤ Mφ)
    (hbd_φ : ∀ s : ℝ, (∫⁻ y : Fin 2 → ℝ,
      ENNReal.ofReal (φ (WithLp.toLp 2 (Fin.cons s y)) ^ 2)) ≤ ENNReal.ofReal Mφ)
    (k : ℝ → ℝ) (hk : Function.HasTemperateGrowth k) (K R h : ℝ)
    (hR : 0 ≤ R)
    (hkK : ∀ r : ℝ, |k r| ≤ K) (hkR : ∀ r : ℝ, R ≤ |r| → k r = 0) :
    (∫⁻ x : Momentum, ENNReal.ofReal
      (2 * k (x 0) ^ 2 *
        (φ (x + h • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) - φ x) ^ 2)) ≤
      ENNReal.ofReal (16 * Mφ * K ^ 2 * R) := by
  let e₀ : Momentum := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hmp := splitSpatialMeasEquiv_measurePreserving.symm
  rw [← hmp.lintegral_comp_emb splitSpatialMeasEquiv.symm.measurableEmbedding]
  rw [Measure.volume_eq_prod, lintegral_prod]
  · have hinner_le (r : ℝ) :
        (∫⁻ y : Fin 2 → ℝ, ENNReal.ofReal
          (2 * k ((splitSpatialMeasEquiv.symm (r, y)) 0) ^ 2 *
            (φ (splitSpatialMeasEquiv.symm (r, y) + h • e₀) -
              φ (splitSpatialMeasEquiv.symm (r, y))) ^ 2)) ≤
        Set.indicator (Set.Icc (-R) R) (fun _ => ENNReal.ofReal (8 * Mφ * K ^ 2)) r := by
      by_cases hr : r ∈ Set.Icc (-R) R
      · rw [Set.indicator_of_mem hr]
        have hkr : k r ^ 2 ≤ K ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hkK r) 2
        have hpt_y (y : Fin 2 → ℝ) :
            ENNReal.ofReal
              (2 * k ((splitSpatialMeasEquiv.symm (r, y)) 0) ^ 2 *
                (φ (splitSpatialMeasEquiv.symm (r, y) + h • e₀) -
                  φ (splitSpatialMeasEquiv.symm (r, y))) ^ 2) ≤
            ENNReal.ofReal (4 * K ^ 2) *
              (ENNReal.ofReal (φ (WithLp.toLp 2 (Fin.cons (r + h) y)) ^ 2) +
               ENNReal.ofReal (φ (WithLp.toLp 2 (Fin.cons r y)) ^ 2)) := by
          rw [splitSpatialMeasEquiv_symm_apply, single_zero_add_cons]
          have h0 : (WithLp.toLp 2 (Fin.cons r y) : Momentum) 0 = r := rfl
          rw [h0, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
            ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hsq2 : (φ (WithLp.toLp 2 (Fin.cons (r + h) y)) -
              φ (WithLp.toLp 2 (Fin.cons r y))) ^ 2 ≤
              2 * (φ (WithLp.toLp 2 (Fin.cons (r + h) y)) ^ 2 +
                φ (WithLp.toLp 2 (Fin.cons r y)) ^ 2) := by
            nlinarith [sq_nonneg (φ (WithLp.toLp 2 (Fin.cons (r + h) y)) +
              φ (WithLp.toLp 2 (Fin.cons r y)))]
          nlinarith [sq_nonneg (φ (WithLp.toLp 2 (Fin.cons (r + h) y))),
            sq_nonneg (φ (WithLp.toLp 2 (Fin.cons r y)))]
        have hm_y1 : Measurable (fun y : Fin 2 → ℝ =>
            ENNReal.ofReal (φ (WithLp.toLp 2 (Fin.cons (r + h) y)) ^ 2)) :=
          ENNReal.measurable_ofReal.comp
            ((φ.continuous.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
              (continuous_pi fun i => Fin.cases continuous_const
                (fun j => continuous_apply j) i))).pow 2).measurable
        have hsum_bd :
            (∫⁻ y : Fin 2 → ℝ, ENNReal.ofReal (φ (WithLp.toLp 2 (Fin.cons (r + h) y)) ^ 2)) +
            (∫⁻ y : Fin 2 → ℝ, ENNReal.ofReal (φ (WithLp.toLp 2 (Fin.cons r y)) ^ 2)) ≤
            ENNReal.ofReal Mφ + ENNReal.ofReal Mφ := add_le_add (hbd_φ (r + h)) (hbd_φ r)
        calc _ ≤ ∫⁻ y : Fin 2 → ℝ, ENNReal.ofReal (4 * K ^ 2) *
              (ENNReal.ofReal (φ (WithLp.toLp 2 (Fin.cons (r + h) y)) ^ 2) +
               ENNReal.ofReal (φ (WithLp.toLp 2 (Fin.cons r y)) ^ 2)) := lintegral_mono hpt_y
          _ = ENNReal.ofReal (4 * K ^ 2) *
              ((∫⁻ y : Fin 2 → ℝ, ENNReal.ofReal (φ (WithLp.toLp 2 (Fin.cons (r + h) y)) ^ 2)) +
               (∫⁻ y : Fin 2 → ℝ, ENNReal.ofReal (φ (WithLp.toLp 2 (Fin.cons r y)) ^ 2))) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm_y1]
          _ ≤ ENNReal.ofReal (4 * K ^ 2) * (ENNReal.ofReal Mφ + ENNReal.ofReal Mφ) := by gcongr
          _ = ENNReal.ofReal (8 * Mφ * K ^ 2) := by
            rw [← ENNReal.ofReal_add hMφ hMφ, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
      · rw [Set.indicator_of_notMem hr]
        have hkr : k r = 0 := by
          apply hkR r
          simp only [Set.mem_Icc, not_and_or, not_le] at hr
          rcases hr with hlt | hgt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hzero : (fun y : Fin 2 → ℝ => ENNReal.ofReal
            (2 * k ((splitSpatialMeasEquiv.symm (r, y)) 0) ^ 2 *
              (φ (splitSpatialMeasEquiv.symm (r, y) + h • e₀) -
                φ (splitSpatialMeasEquiv.symm (r, y))) ^ 2)) = fun _ => 0 := by
          funext y
          rw [splitSpatialMeasEquiv_symm_apply]
          change ENNReal.ofReal (2 * k r ^ 2 * _) = 0
          rw [hkr, zero_pow (by decide), mul_zero, zero_mul, ENNReal.ofReal_zero]
        rw [hzero, lintegral_zero]
    calc _ ≤ ∫⁻ r : ℝ, Set.indicator (Set.Icc (-R) R)
          (fun _ => ENNReal.ofReal (8 * Mφ * K ^ 2)) r := lintegral_mono hinner_le
      _ = ENNReal.ofReal (8 * Mφ * K ^ 2) * volume (Set.Icc (-R) R) := by
          rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
      _ = ENNReal.ofReal (16 * Mφ * K ^ 2 * R) := by
          rw [Real.volume_Icc, show R - -R = 2 * R by ring,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  · refine Measurable.aemeasurable (ENNReal.measurable_ofReal.comp ?_)
    have hsym := continuous_splitSpatialMeasEquiv_symm
    have hp0 := (EuclideanSpace.proj (0 : Fin 3)).continuous.comp hsym
    exact ((continuous_const.mul ((hk.1.continuous.comp hp0).pow 2)).mul
      (((φ.continuous.comp (hsym.add continuous_const)).sub
        (φ.continuous.comp hsym)).pow 2)).measurable

private def invSqEnn (h : ℝ) : ℝ≥0∞ := ENNReal.ofReal (h ^ 2)⁻¹

private theorem halfSobolev_mul_g2_le (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (∫⁻ h in Set.Ioi (0 : ℝ),
      if h ≤ 1 then ENNReal.ofReal A
      else ENNReal.ofReal B * invSqEnn h) ≤
    ENNReal.ofReal (A + B) := by
  let g2 : ℝ → ℝ≥0∞ := fun h =>
    if h ≤ 1 then ENNReal.ofReal A
    else ENNReal.ofReal B * invSqEnn h
  have hu : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hd : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2.out
  change (∫⁻ h in Set.Ioi (0 : ℝ), g2 h) ≤ ENNReal.ofReal (A + B)
  rw [hu, lintegral_union measurableSet_Ioi hd]
  have h2a : (∫⁻ h in Set.Ioc (0 : ℝ) 1, g2 h) = ENNReal.ofReal A := by
    have hc : (∫⁻ h in Set.Ioc (0 : ℝ) 1, g2 h) =
        ∫⁻ _ in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal A :=
      setLIntegral_congr_fun measurableSet_Ioc fun _ hh => by
        dsimp only [g2]; simp only [hh.2, ↓reduceIte]
    rw [hc, setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
  have h2b : (∫⁻ h in Set.Ioi (1 : ℝ), g2 h) ≤ ENNReal.ofReal B := by
    have hc : (∫⁻ h in Set.Ioi (1 : ℝ), g2 h) =
        ENNReal.ofReal B * ∫⁻ h in Set.Ioi (1 : ℝ), invAddSq 1 (h - 1) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun h hh => ?_
      dsimp only [g2, invAddSq, invSqEnn]
      simp only [not_le.mpr hh.out, ↓reduceIte, show 1 + (h - 1) = h by ring, one_div]
    rw [hc]
    have hshift : (∫⁻ h in Set.Ioi (1 : ℝ), invAddSq 1 (h - 1)) =
        ∫⁻ a in Set.Ioi (0 : ℝ), invAddSq 1 a := by
      have himg : (fun a : ℝ => 1 + a) '' Set.Ioi (0 : ℝ) = Set.Ioi (1 : ℝ) := by
        ext h; simp only [Set.mem_image, Set.mem_Ioi]
        exact ⟨fun ⟨a, ha, hh⟩ => by linarith, fun hh => ⟨h - 1, by linarith, by ring⟩⟩
      have hcov := lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_Ioi (a := (0 : ℝ)))
        (f := fun a : ℝ => 1 + a) (f' := fun _ => 1)
        (fun a _ => ((hasDerivAt_id a).const_add 1).hasDerivWithinAt)
        (fun _ _ _ _ h => by linarith) (fun h => invAddSq 1 (h - 1))
      rw [himg] at hcov
      rw [hcov]
      refine setLIntegral_congr_fun measurableSet_Ioi fun a _ => by
        rw [abs_one, ENNReal.ofReal_one, one_mul, add_sub_cancel_left]
    rw [hshift]
    have hle := lintegral_invAddSq_le 1 one_pos
    calc ENNReal.ofReal B * _
        ≤ ENNReal.ofReal B * ENNReal.ofReal (1 / 1) := by gcongr
      _ = ENNReal.ofReal B := by rw [div_one, ENNReal.ofReal_one, mul_one]
  rw [h2a]
  calc ENNReal.ofReal A + ∫⁻ h in Set.Ioi (1 : ℝ), g2 h
      ≤ ENNReal.ofReal A + ENNReal.ofReal B := by gcongr
    _ = ENNReal.ofReal (A + B) := (ENNReal.ofReal_add hA hB).symm

private theorem halfSobolev_mul_le (φ : PauliJordan.SpatialSchwartz) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (k : ℝ → ℝ), Function.HasTemperateGrowth k → ∀ (K R : ℝ),
        0 ≤ K → 0 ≤ R →
        (∀ r : ℝ, |k r| ≤ K) →
        (∀ r : ℝ, R ≤ |r| → k r = 0) →
        (∫⁻ p : Momentum, ENNReal.ofReal
          (|p 0| * ‖PauliJordan.spatialInverseFourier
            (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => k (x 0)) φ) p‖ ^ 2)) ≤
        ENNReal.ofReal C * (slobodeckijFull k + ENNReal.ofReal (K ^ 2 * R)) := by
  let dφ : PauliJordan.SpatialSchwartz := PauliJordan.spatialCoordinateDeriv 0 φ
  obtain ⟨Mφ, hMφ, hbd_φ⟩ := spatialSlice_perp_sq_bound φ
  obtain ⟨Mdφ, hMdφ, hbd_dφ⟩ := spatialSlice_perp_sq_bound dφ
  let C : ℝ := 2 * Mφ + 4 * Mdφ + 16 * Mφ
  refine ⟨C, by positivity, fun k hk K R hK hR hkK hkR => ?_⟩
  let e₀ : Momentum := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hktg : Function.HasTemperateGrowth (fun x : Momentum => k (x 0)) :=
    hk.comp (EuclideanSpace.proj (0 : Fin 3)).hasTemperateGrowth
  let u : PauliJordan.SpatialSchwartz :=
    SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => k (x 0)) φ
  have hu_apply (x : Momentum) : u x = k (x 0) * φ x := by
    dsimp only [u]; rw [SchwartzMap.smulLeftCLM_apply_apply hktg]; rfl
  refine (halfSobolev_spatialInverseFourier_le u).trans ?_
  unfold halfSobolevDiffRhs
  have hx_split (h : ℝ) (hh : 0 < h) :
      (∫⁻ x : Momentum, ENNReal.ofReal ((u (x + h • e₀) - u x) ^ 2)) ≤
        ENNReal.ofReal (2 * Mφ) * (∫⁻ r : ℝ, ENNReal.ofReal ((k (r + h) - k r) ^ 2)) +
        (if h ≤ 1 then ENNReal.ofReal (4 * Mdφ * K ^ 2 * R * h ^ 2)
         else ENNReal.ofReal (16 * Mφ * K ^ 2 * R)) := by
    have hpt (x : Momentum) :
        (u (x + h • e₀) - u x) ^ 2 ≤
          2 * (k (x 0 + h) - k (x 0)) ^ 2 * φ (x + h • e₀) ^ 2 +
          2 * k (x 0) ^ 2 * (φ (x + h • e₀) - φ x) ^ 2 := by
      have hc0 : (x + h • e₀) 0 = x 0 + h := by simp [e₀, PiLp.add_apply, PiLp.smul_apply]
      rw [hu_apply, hu_apply, hc0]
      have hid : k (x 0 + h) * φ (x + h • e₀) - k (x 0) * φ x =
          (k (x 0 + h) - k (x 0)) * φ (x + h • e₀) + k (x 0) * (φ (x + h • e₀) - φ x) := by ring
      rw [hid]
      nlinarith [sq_nonneg ((k (x 0 + h) - k (x 0)) * φ (x + h • e₀) -
        k (x 0) * (φ (x + h • e₀) - φ x))]
    have hm1 : Measurable (fun x : Momentum =>
        ENNReal.ofReal (2 * (k (x 0 + h) - k (x 0)) ^ 2 * φ (x + h • e₀) ^ 2)) := by
      have hp0 : Continuous (fun x : Momentum => x 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
      exact ENNReal.measurable_ofReal.comp
        (((continuous_const.mul (((hk.1.continuous.comp (hp0.add continuous_const)).sub
          (hk.1.continuous.comp hp0)).pow 2)).mul
          ((φ.continuous.comp (continuous_id.add continuous_const)).pow 2)).measurable)
    have h1 : (∫⁻ x : Momentum, ENNReal.ofReal ((u (x + h • e₀) - u x) ^ 2)) ≤
        (∫⁻ x : Momentum, ENNReal.ofReal (2 * (k (x 0 + h) - k (x 0)) ^ 2 * φ (x + h • e₀) ^ 2)) +
        (∫⁻ x : Momentum, ENNReal.ofReal (2 * k (x 0) ^ 2 * (φ (x + h • e₀) - φ x) ^ 2)) := by
      rw [← lintegral_add_left hm1]
      refine lintegral_mono fun x => ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hpt x)
    refine h1.trans (add_le_add ?_ ?_)
    · have hmp := splitSpatialMeasEquiv_measurePreserving.symm
      rw [← hmp.lintegral_comp_emb splitSpatialMeasEquiv.symm.measurableEmbedding]
      rw [Measure.volume_eq_prod, lintegral_prod]
      · have hinner (r : ℝ) :
            (∫⁻ y : Fin 2 → ℝ, ENNReal.ofReal
              (2 * (k ((splitSpatialMeasEquiv.symm (r, y)) 0 + h) -
                k ((splitSpatialMeasEquiv.symm (r, y)) 0)) ^ 2 *
                φ (splitSpatialMeasEquiv.symm (r, y) + h • e₀) ^ 2)) ≤
            ENNReal.ofReal (2 * Mφ) * ENNReal.ofReal ((k (r + h) - k r) ^ 2) := by
          have hrew : (∫⁻ y : Fin 2 → ℝ, ENNReal.ofReal
              (2 * (k ((splitSpatialMeasEquiv.symm (r, y)) 0 + h) -
                k ((splitSpatialMeasEquiv.symm (r, y)) 0)) ^ 2 *
                φ (splitSpatialMeasEquiv.symm (r, y) + h • e₀) ^ 2)) =
              ENNReal.ofReal (2 * (k (r + h) - k r) ^ 2) *
                ∫⁻ y : Fin 2 → ℝ, ENNReal.ofReal (φ (WithLp.toLp 2 (Fin.cons (r + h) y)) ^ 2) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_congr fun y => ?_
            rw [splitSpatialMeasEquiv_symm_apply, single_zero_add_cons]
            have h0 : (WithLp.toLp 2 (Fin.cons r y) : Momentum) 0 = r := rfl
            rw [h0, ENNReal.ofReal_mul (by positivity)]
          rw [hrew]
          have hbd := hbd_φ (r + h)
          calc ENNReal.ofReal (2 * (k (r + h) - k r) ^ 2) * _
              ≤ ENNReal.ofReal (2 * (k (r + h) - k r) ^ 2) * ENNReal.ofReal Mφ := by gcongr
            _ = ENNReal.ofReal (2 * Mφ) * ENNReal.ofReal ((k (r + h) - k r) ^ 2) := by
                rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
                congr 1; ring
        calc _ ≤ ∫⁻ r : ℝ, ENNReal.ofReal (2 * Mφ) * ENNReal.ofReal ((k (r + h) - k r) ^ 2) :=
              lintegral_mono hinner
          _ = ENNReal.ofReal (2 * Mφ) * ∫⁻ r : ℝ, ENNReal.ofReal ((k (r + h) - k r) ^ 2) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      · refine Measurable.aemeasurable (ENNReal.measurable_ofReal.comp ?_)
        have hsym := continuous_splitSpatialMeasEquiv_symm
        have hp0 := (EuclideanSpace.proj (0 : Fin 3)).continuous.comp hsym
        exact ((continuous_const.mul
          (((hk.1.continuous.comp (hp0.add continuous_const)).sub
            (hk.1.continuous.comp hp0)).pow 2)).mul
          ((φ.continuous.comp (hsym.add continuous_const)).pow 2)).measurable
    · split_ifs
      · exact halfSobolev_mul_second_small φ Mdφ hMdφ hbd_dφ k hk K R h hR hh hkK hkR
      · exact halfSobolev_mul_second_large φ Mφ hMφ hbd_φ k hk K R h hR hkK hkR
  let g1 : ℝ → ℝ≥0∞ := fun h =>
    ENNReal.ofReal (2 * Mφ) * ∫⁻ r : ℝ, slobodeckijIntegrand k r h
  let g2 : ℝ → ℝ≥0∞ := fun h =>
    if h ≤ 1 then ENNReal.ofReal (4 * Mdφ * K ^ 2 * R)
    else ENNReal.ofReal (16 * Mφ * K ^ 2 * R) * ENNReal.ofReal (h ^ 2)⁻¹
  have hmeas_g1 : Measurable g1 := by
    have hprod : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal ((k (p.2 + p.1) - k p.2) ^ 2 / p.1 ^ 2)) :=
      ENNReal.measurable_ofReal.comp
        ((((hk.1.continuous.measurable.comp (measurable_snd.add measurable_fst)).sub
          (hk.1.continuous.measurable.comp measurable_snd)).pow_const 2).div
          (measurable_fst.pow_const 2))
    exact hprod.lintegral_prod_right'.const_mul (ENNReal.ofReal (2 * Mφ))
  have hpt_h : ∀ h ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (h ^ 2)⁻¹ *
        (∫⁻ x : Momentum, ENNReal.ofReal ((u (x + h • e₀) - u x) ^ 2)) ≤ g1 h + g2 h := by
    intro h hh
    have hhpos : 0 < h := hh.out
    have hxs := hx_split h hhpos
    have hmul : ENNReal.ofReal (h ^ 2)⁻¹ *
        (∫⁻ x : Momentum, ENNReal.ofReal ((u (x + h • e₀) - u x) ^ 2)) ≤
        ENNReal.ofReal (h ^ 2)⁻¹ *
          (ENNReal.ofReal (2 * Mφ) * (∫⁻ r : ℝ, ENNReal.ofReal ((k (r + h) - k r) ^ 2)) +
           (if h ≤ 1 then ENNReal.ofReal (4 * Mdφ * K ^ 2 * R * h ^ 2)
            else ENNReal.ofReal (16 * Mφ * K ^ 2 * R))) := by gcongr
    refine hmul.trans ?_
    rw [mul_add]
    refine add_le_add ?_ ?_
    · dsimp only [g1]
      rw [← mul_assoc, mul_comm (ENNReal.ofReal (h ^ 2)⁻¹), mul_assoc]
      have hlin : ENNReal.ofReal (h ^ 2)⁻¹ *
          (∫⁻ r : ℝ, ENNReal.ofReal ((k (r + h) - k r) ^ 2)) ≤
          ∫⁻ r : ℝ, slobodeckijIntegrand k r h := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun r => ?_
        dsimp only [slobodeckijIntegrand]
        rw [← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div]
      gcongr
    · dsimp only [g2]
      split_ifs with hh1
      · rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [show (h ^ 2)⁻¹ * (4 * Mdφ * K ^ 2 * R * h ^ 2) = 4 * Mdφ * K ^ 2 * R by
          field_simp [hhpos.ne']]
      · rw [mul_comm]
  have hsum : (∫⁻ h in Set.Ioi (0 : ℝ), ENNReal.ofReal (h ^ 2)⁻¹ *
      ∫⁻ x : Momentum, ENNReal.ofReal ((u (x + h • e₀) - u x) ^ 2)) ≤
      (∫⁻ h in Set.Ioi (0 : ℝ), g1 h) + (∫⁻ h in Set.Ioi (0 : ℝ), g2 h) :=
    (setLIntegral_mono' measurableSet_Ioi hpt_h).trans_eq (lintegral_add_left hmeas_g1 g2)
  have hg1_eq : (∫⁻ h in Set.Ioi (0 : ℝ), g1 h) = ENNReal.ofReal (2 * Mφ) * slobodeckijFull k :=
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hg2_le : (∫⁻ h in Set.Ioi (0 : ℝ), g2 h) ≤
      ENNReal.ofReal ((4 * Mdφ + 16 * Mφ) * (K ^ 2 * R)) := by
    have h := halfSobolev_mul_g2_le (4 * Mdφ * K ^ 2 * R) (16 * Mφ * K ^ 2 * R)
      (by positivity) (by positivity)
    refine h.trans_eq ?_
    congr 1; ring
  rw [hg1_eq] at hsum
  refine hsum.trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · have hC2 : ENNReal.ofReal (2 * Mφ) ≤ ENNReal.ofReal C :=
      ENNReal.ofReal_le_ofReal (by dsimp only [C]; linarith)
    gcongr
  · refine hg2_le.trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [C]
    have hKR : 0 ≤ K ^ 2 * R := by positivity
    nlinarith

private theorem splitCut_integral_edgeCut_norm_sq_tendsto (φ : PauliJordan.SpatialSchwartz) :
    Tendsto (fun n : ℕ =>
      ∫ p : Momentum, ‖PauliJordan.spatialInverseFourier
        (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => edgeCut n (x 0)) φ) p‖ ^ 2)
      atTop (𝓝 0) := by
  have heq (n : ℕ) :
      (∫ p : Momentum, ‖PauliJordan.spatialInverseFourier
        (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => edgeCut n (x 0)) φ) p‖ ^ 2) =
      ∫ x : Momentum, edgeCut n (x 0) ^ 2 * φ x ^ 2 := by
    let u : PauliJordan.SpatialSchwartz :=
      SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => edgeCut n (x 0)) φ
    have hktg : Function.HasTemperateGrowth (fun x : Momentum => edgeCut n (x 0)) :=
      (edgeCut_hasTemperateGrowth n).comp (EuclideanSpace.proj (0 : Fin 3)).hasTemperateGrowth
    have hP := SchwartzMap.integral_norm_sq_fourierInv
      (SchwartzMap.postcompCLM Complex.ofRealCLM u)
    change (∫ p : Momentum, ‖(fourierInv (SchwartzMap.postcompCLM Complex.ofRealCLM u)) p‖ ^ 2) = _
    rw [hP]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change ‖(u x : ℂ)‖ ^ 2 = _
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    dsimp only [u]
    rw [SchwartzMap.smulLeftCLM_apply_apply hktg]
    change (edgeCut n (x 0) * φ x) ^ 2 = _
    ring
  simp_rw [heq]
  have hbound_int : Integrable (fun x : Momentum => φ x ^ 2) := by
    have hmem : MemLp φ 2 volume := φ.memLp 2 (by norm_num) volume
    have hsq := hmem.integrable_norm_rpow (by norm_num) (by norm_num)
    refine hsq.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [← integral_zero Momentum ℝ]
  refine tendsto_integral_of_dominated_convergence (fun x => φ x ^ 2) ?_ hbound_int ?_ ?_
  · intro n
    exact ((((edgeCut_contDiff n).continuous.comp
      (EuclideanSpace.proj (0 : Fin 3)).continuous).pow 2).mul
      (φ.continuous.pow 2)).aestronglyMeasurable
  · intro n
    filter_upwards [] with x
    rw [Real.norm_of_nonneg (by positivity)]
    have hle : edgeCut n (x 0) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (edgeCut_abs_le_one n (x 0)) 2).trans (by norm_num)
    nlinarith [sq_nonneg (φ x)]
  · have hae : ∀ᵐ x : Momentum ∂volume, x 0 ≠ 0 := by
      have hmp := splitSpatialMeasEquiv_measurePreserving
      have hset : {x : Momentum | x 0 = 0} =
          splitSpatialMeasEquiv ⁻¹' ({0} ×ˢ (Set.univ : Set (Fin 2 → ℝ))) := by
        ext x; simp [splitSpatialMeasEquiv]
      rw [ae_iff]
      simp only [not_not]
      rw [hset, hmp.measure_preimage
        (MeasurableSet.prod (measurableSet_singleton 0) MeasurableSet.univ).nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    filter_upwards [hae] with x hx
    have ht := ((edgeCut_tendsto_zero (x 0) hx).pow 2).mul_const (φ x ^ 2)
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul] using ht

private theorem spatialCoordinateDeriv_mul_x0_comm (j : Fin 3) (hj : j ≠ 0)
    (k : ℝ → ℝ) (hk : Function.HasTemperateGrowth k) (φ : PauliJordan.SpatialSchwartz) :
    PauliJordan.spatialCoordinateDeriv j
      (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => k (x 0)) φ) =
    SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => k (x 0))
      (PauliJordan.spatialCoordinateDeriv j φ) := by
  have hktg : Function.HasTemperateGrowth (fun x : Momentum => k (x 0)) :=
    hk.comp (EuclideanSpace.proj (0 : Fin 3)).hasTemperateGrowth
  ext x
  change fderiv ℝ
      (⇑(SchwartzMap.smulLeftCLM ℝ (fun y : Momentum => k (y 0)) φ) : Momentum → ℝ) x
      (EuclideanSpace.single j (1 : ℝ)) =
    (SchwartzMap.smulLeftCLM ℝ (fun y : Momentum => k (y 0))
      (PauliJordan.spatialCoordinateDeriv j φ)) x
  rw [SchwartzMap.smulLeftCLM_apply_apply hktg]
  have hfun : (⇑(SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => k (x 0)) φ) : Momentum → ℝ) =
      fun y => k (y 0) * φ y := funext fun y => by
    rw [SchwartzMap.smulLeftCLM_apply_apply hktg]; rfl
  rw [hfun]
  change fderiv ℝ (fun y : Momentum => k (y 0) * φ y) x (EuclideanSpace.single j (1 : ℝ)) =
    k (x 0) * fderiv ℝ (φ : Momentum → ℝ) x (EuclideanSpace.single j (1 : ℝ))
  have hd1 : HasFDerivAt (fun y : Momentum => k (y 0))
      ((deriv k (x 0)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) x := by
    have hde : HasDerivAt k (deriv k (x 0)) (x 0) :=
      (hk.1.differentiable (by simp) (x 0)).hasDerivAt
    have hcomp := hde.hasFDerivAt.comp x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext v; simp [smul_eq_mul, mul_comm]
  have hmuld := (hd1.fun_mul (φ.hasFDerivAt x)).fderiv
  have happ := congrArg (fun L : Momentum →L[ℝ] ℝ => L (EuclideanSpace.single j (1 : ℝ))) hmuld
  simpa [hj.symm] using happ

private theorem splitCut_energy_edgeCut_tendsto (m : ℝ) (hm : 0 < m)
    (φ : PauliJordan.SpatialSchwartz) :
    Tendsto (fun n : ℕ =>
      ∫ p : Momentum, onShellEnergy m hm p *
        ‖PauliJordan.spatialInverseFourier
          (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => edgeCut n (x 0)) φ) p‖ ^ 2)
      atTop (𝓝 0) := by
  obtain ⟨C₁, hC₁, hmul⟩ := halfSobolev_mul_le φ
  obtain ⟨C₂, hC₂, hslob⟩ := slobodeckijFull_edgeCut_bound
  have ht0 : Tendsto (fun n : ℕ =>
      ∫ p : Momentum, |p 0| *
        ‖PauliJordan.spatialInverseFourier
          (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => edgeCut n (x 0)) φ) p‖ ^ 2)
      atTop (𝓝 0) := by
    have hupper (n : ℕ) :
        (∫ p : Momentum, |p 0| *
          ‖PauliJordan.spatialInverseFourier
            (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => edgeCut n (x 0)) φ) p‖ ^ 2) ≤
        C₁ * (C₂ * invCutScale n + Real.exp (-cutScale n)) := by
      let u := SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => edgeCut n (x 0)) φ
      have hint : Integrable (fun p : Momentum =>
          |p 0| * ‖PauliJordan.spatialInverseFourier u p‖ ^ 2) := by
        have hS : Integrable (fun p : Momentum =>
            ‖(SchwartzMap.smulLeftCLM ℂ (fun q : Momentum => (onShellEnergy m hm q : ℂ))
              (PauliJordan.spatialInverseFourier u)) p‖ ^ 2) := by
          have hmem : MemLp (SchwartzMap.smulLeftCLM ℂ
              (fun q : Momentum => (onShellEnergy m hm q : ℂ))
              (PauliJordan.spatialInverseFourier u)) 2 volume :=
            (SchwartzMap.smulLeftCLM ℂ (fun q : Momentum => (onShellEnergy m hm q : ℂ))
              (PauliJordan.spatialInverseFourier u)).memLp 2 (by norm_num) volume
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
            hmem.integrable_norm_rpow (by norm_num) (by norm_num)
        have htg : Function.HasTemperateGrowth (fun q : Momentum => (onShellEnergy m hm q : ℂ)) :=
          Complex.ofRealCLM.hasTemperateGrowth.comp (onShellEnergy_hasTemperateGrowth m hm)
        refine (hS.const_mul (1 / m)).mono'
          (((EuclideanSpace.proj (0 : Fin 3)).continuous.abs.mul
            ((PauliJordan.spatialInverseFourier u).continuous.norm.pow 2)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun p => ?_)
        rw [Real.norm_of_nonneg (by positivity), SchwartzMap.smulLeftCLM_apply_apply htg,
          smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (onShellEnergy_pos m hm p), mul_pow]
        have hp0 : |p 0| ≤ ‖p‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le p (0 : Fin 3)
        have hp_le : ‖p‖ ≤ onShellEnergy m hm p := by
          nlinarith [onShellEnergy_sq m hm p, sq_nonneg m, norm_nonneg p, onShellEnergy_pos m hm p]
        have hm_le : m ≤ onShellEnergy m hm p := onShellEnergy_ge_mass m hm p
        have h1' : |p 0| ≤ (1 / m) * onShellEnergy m hm p ^ 2 := by
          rw [one_div_mul_eq_div, le_div_iff₀ hm]
          nlinarith [onShellEnergy_pos m hm p]
        nlinarith [sq_nonneg ‖PauliJordan.spatialInverseFourier u p‖]
      have hle_enn : ENNReal.ofReal
          (∫ p : Momentum, |p 0| * ‖PauliJordan.spatialInverseFourier u p‖ ^ 2) ≤
          ENNReal.ofReal (C₁ * (C₂ * invCutScale n + Real.exp (-cutScale n))) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun _ => by positivity)]
        have hb := hmul (edgeCut n) (edgeCut_hasTemperateGrowth n) 1 (Real.exp (-cutScale n))
          zero_le_one (Real.exp_pos _).le (edgeCut_abs_le_one n)
          (fun r hr => edgeCut_eq_zero_of_ge n hr)
        refine hb.trans ?_
        have h2 : slobodeckijFull (edgeCut n) + ENNReal.ofReal (1 ^ 2 * Real.exp (-cutScale n)) ≤
            ENNReal.ofReal (C₂ * invCutScale n + Real.exp (-cutScale n)) := by
          rw [one_pow, one_mul, ENNReal.ofReal_add (mul_nonneg hC₂ (invCutScale_nonneg n))
            (Real.exp_pos _).le]
          have hsn := hslob n
          gcongr
        calc ENNReal.ofReal C₁ * _
            ≤ ENNReal.ofReal C₁ *
                ENNReal.ofReal (C₂ * invCutScale n + Real.exp (-cutScale n)) := by gcongr
          _ = ENNReal.ofReal (C₁ * (C₂ * invCutScale n + Real.exp (-cutScale n))) :=
              (ENNReal.ofReal_mul hC₁).symm
      exact (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg hC₁ (add_nonneg (mul_nonneg hC₂ (invCutScale_nonneg n))
          (Real.exp_pos _).le))).mp hle_enn
    refine squeeze_zero (fun n => integral_nonneg fun _ => by positivity) hupper ?_
    have hN_top : Tendsto cutScale atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h1 : Tendsto (fun n : ℕ => C₂ * invCutScale n) atTop (𝓝 0) := by
      unfold invCutScale
      have hdiv : Tendsto (fun n : ℕ => C₂ / cutScale n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hN_top
      simpa only [div_eq_mul_inv] using hdiv
    have h2 : Tendsto (fun n : ℕ => Real.exp (-cutScale n)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hN_top)
    simpa only [add_zero, mul_zero] using (h1.add h2).const_mul C₁
  have ht_perp (j : Fin 3) (hj : j ≠ 0) : Tendsto (fun n : ℕ =>
      ∫ p : Momentum, (p j) ^ 2 *
        ‖PauliJordan.spatialInverseFourier
          (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => edgeCut n (x 0)) φ) p‖ ^ 2)
      atTop (𝓝 0) := by
    have heq (n : ℕ) :
        (∫ p : Momentum, (p j) ^ 2 *
          ‖PauliJordan.spatialInverseFourier
            (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => edgeCut n (x 0)) φ) p‖ ^ 2) =
        (1 / (4 * Real.pi ^ 2)) *
          ∫ p : Momentum,
            ‖PauliJordan.spatialInverseFourier
              (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => edgeCut n (x 0))
                (PauliJordan.spatialCoordinateDeriv j φ)) p‖ ^ 2 := by
      rw [← spatialCoordinateDeriv_mul_x0_comm j hj (edgeCut n) (edgeCut_hasTemperateGrowth n) φ,
        ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      rw [PauliJordan.spatialInverseFourier_coordinateDeriv, norm_mul, norm_mul, norm_neg,
        norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, sq_abs]
      field_simp [Real.pi_pos.ne']
      ring
    simp_rw [heq]
    simpa only [mul_zero] using
      (splitCut_integral_edgeCut_norm_sq_tendsto (PauliJordan.spatialCoordinateDeriv j φ)).const_mul
        (1 / (4 * Real.pi ^ 2))
  have hupper (n : ℕ) :
      (∫ p : Momentum, onShellEnergy m hm p *
        ‖PauliJordan.spatialInverseFourier
          (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => edgeCut n (x 0)) φ) p‖ ^ 2) ≤
      (∫ p : Momentum, |p 0| *
        ‖PauliJordan.spatialInverseFourier
          (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => edgeCut n (x 0)) φ) p‖ ^ 2) +
      (∫ p : Momentum, (p 1) ^ 2 *
        ‖PauliJordan.spatialInverseFourier
          (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => edgeCut n (x 0)) φ) p‖ ^ 2) +
      (∫ p : Momentum, (p 2) ^ 2 *
        ‖PauliJordan.spatialInverseFourier
          (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => edgeCut n (x 0)) φ) p‖ ^ 2) +
      (m + 2) * (∫ p : Momentum,
        ‖PauliJordan.spatialInverseFourier
          (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => edgeCut n (x 0)) φ) p‖ ^ 2) := by
    let u := SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => edgeCut n (x 0)) φ
    have hpt (p : Momentum) :
        onShellEnergy m hm p ≤ |p 0| + (p 1) ^ 2 + (p 2) ^ 2 + (m + 2) := by
      have hsq := onShellEnergy_sq m hm p
      have hnorm : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_three]
      have h1 : |p 1| ≤ (p 1) ^ 2 + 1 := by nlinarith [sq_abs (p 1), sq_nonneg (|p 1| - 1)]
      have h2 : |p 2| ≤ (p 2) ^ 2 + 1 := by nlinarith [sq_abs (p 2), sq_nonneg (|p 2| - 1)]
      have hsum : onShellEnergy m hm p ≤ |p 0| + |p 1| + |p 2| + m := by
        have hpos : 0 ≤ |p 0| + |p 1| + |p 2| + m := by positivity
        nlinarith [onShellEnergy_pos m hm p, sq_abs (p 0), sq_abs (p 1), sq_abs (p 2),
          abs_nonneg (p 0), abs_nonneg (p 1), abs_nonneg (p 2), hm.le]
      linarith
    have hint_f (g : Momentum → ℝ) (hg : Function.HasTemperateGrowth g) :
        Integrable (fun p : Momentum =>
          |g p| * ‖PauliJordan.spatialInverseFourier u p‖ ^ 2) := by
      have htg : Function.HasTemperateGrowth (fun p : Momentum => (g p : ℂ)) :=
        Complex.ofRealCLM.hasTemperateGrowth.comp hg
      have ha : MemLp (SchwartzMap.smulLeftCLM ℂ (fun q => (g q : ℂ))
          (PauliJordan.spatialInverseFourier u)) 2 volume :=
        (SchwartzMap.smulLeftCLM ℂ (fun q => (g q : ℂ))
          (PauliJordan.spatialInverseFourier u)).memLp 2 (by norm_num) volume
      have hb : MemLp (PauliJordan.spatialInverseFourier u) 2 volume :=
        (PauliJordan.spatialInverseFourier u).memLp 2 (by norm_num) volume
      refine (ha.norm.integrable_mul hb.norm).congr (Filter.Eventually.of_forall fun p => ?_)
      change ‖(SchwartzMap.smulLeftCLM ℂ (fun q => (g q : ℂ))
        (PauliJordan.spatialInverseFourier u)) p‖ *
        ‖PauliJordan.spatialInverseFourier u p‖ = _
      rw [SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]; ring
    have hIω : Integrable (fun p : Momentum =>
        onShellEnergy m hm p * ‖PauliJordan.spatialInverseFourier u p‖ ^ 2) :=
      (hint_f (onShellEnergy m hm) (onShellEnergy_hasTemperateGrowth m hm)).congr
        (Filter.Eventually.of_forall fun p => by
          dsimp only; rw [abs_of_pos (onShellEnergy_pos m hm p)])
    have hI0 : Integrable (fun p : Momentum =>
        |p 0| * ‖PauliJordan.spatialInverseFourier u p‖ ^ 2) :=
      hint_f (fun p => p 0) (EuclideanSpace.proj (0 : Fin 3)).hasTemperateGrowth
    have hI1 : Integrable (fun p : Momentum =>
        (p 1) ^ 2 * ‖PauliJordan.spatialInverseFourier u p‖ ^ 2) :=
      (hint_f (fun p => (p 1) ^ 2)
        ((EuclideanSpace.proj (1 : Fin 3)).hasTemperateGrowth.pow 2)).congr
        (Filter.Eventually.of_forall fun p => by dsimp only; rw [abs_of_nonneg (sq_nonneg _)])
    have hI2 : Integrable (fun p : Momentum =>
        (p 2) ^ 2 * ‖PauliJordan.spatialInverseFourier u p‖ ^ 2) :=
      (hint_f (fun p => (p 2) ^ 2)
        ((EuclideanSpace.proj (2 : Fin 3)).hasTemperateGrowth.pow 2)).congr
        (Filter.Eventually.of_forall fun p => by dsimp only; rw [abs_of_nonneg (sq_nonneg _)])
    have hIc : Integrable (fun p : Momentum =>
        (m + 2) * ‖PauliJordan.spatialInverseFourier u p‖ ^ 2) :=
      ((hint_f (fun _ => 1) (Function.HasTemperateGrowth.const 1)).congr
        (Filter.Eventually.of_forall fun p => by simp)).const_mul (m + 2)
    have hI01 : Integrable (fun p : Momentum =>
        |p 0| * ‖PauliJordan.spatialInverseFourier u p‖ ^ 2 +
        (p 1) ^ 2 * ‖PauliJordan.spatialInverseFourier u p‖ ^ 2) := hI0.add hI1
    have hI012 : Integrable (fun p : Momentum =>
        (|p 0| * ‖PauliJordan.spatialInverseFourier u p‖ ^ 2 +
        (p 1) ^ 2 * ‖PauliJordan.spatialInverseFourier u p‖ ^ 2) +
        (p 2) ^ 2 * ‖PauliJordan.spatialInverseFourier u p‖ ^ 2) := hI01.add hI2
    rw [← integral_const_mul, ← integral_add hI0 hI1, ← integral_add hI01 hI2,
      ← integral_add hI012 hIc]
    refine integral_mono hIω (hI012.add hIc) fun p => ?_
    dsimp only [Pi.add_apply]
    nlinarith [hpt p, sq_nonneg ‖PauliJordan.spatialInverseFourier u p‖]
  refine squeeze_zero (fun n => integral_nonneg fun p =>
    mul_nonneg (onShellEnergy_pos m hm p).le (sq_nonneg _)) hupper ?_
  have htot := ((ht0.add (ht_perp 1 (by decide))).add (ht_perp 2 (by decide))).add
    ((splitCut_integral_edgeCut_norm_sq_tendsto φ).const_mul (m + 2))
  simpa only [add_zero, mul_zero] using htot

private def splitTimeBump (n : ℕ) : SchwartzMap ℝ ℝ :=
  Classical.choose (exists_normalizedTimeBump (Real.exp (-2 * cutScale n) / 3) (by positivity))

private theorem splitTimeBump_spec (n : ℕ) :
    (∀ t : ℝ, (Real.exp (-2 * cutScale n) / 3) / 2 ≤ |t| → splitTimeBump n t = 0) ∧
    ∫ t : ℝ, splitTimeBump n t = 1 :=
  Classical.choose_spec
    (exists_normalizedTimeBump (Real.exp (-2 * cutScale n) / 3) (by positivity))

private def splitPhiPlus (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (n : ℕ) :
    PauliJordan.SpatialSchwartz :=
  SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => rightCut n (x 0)) (waveSliceZero m hm f)

private def splitPiPlus (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (n : ℕ) :
    PauliJordan.SpatialSchwartz :=
  SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => rightCut n (x 0)) (waveTimeDerivSliceZero m hm f)

private def splitPhiMinus (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (n : ℕ) :
    PauliJordan.SpatialSchwartz :=
  SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => leftCut n (x 0)) (waveSliceZero m hm f)

private def splitPiMinus (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (n : ℕ) :
    PauliJordan.SpatialSchwartz :=
  SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => leftCut n (x 0)) (waveTimeDerivSliceZero m hm f)

private def splitApproxPlus (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (n : ℕ) : SchwartzSpace4 :=
  cauchyTestFn m hm (splitTimeBump n) (splitPhiPlus m hm f n) (splitPiPlus m hm f n)

private def splitApproxMinus (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (n : ℕ) : SchwartzSpace4 :=
  cauchyTestFn m hm (splitTimeBump n) (splitPhiMinus m hm f n) (splitPiMinus m hm f n)

private theorem splitApproxPlus_support (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (n : ℕ) :
    Function.support (splitApproxPlus m hm f n : Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' rightRindlerWedge := by
  have hrtg : Function.HasTemperateGrowth (fun x : Momentum => rightCut n (x 0)) :=
    (rightCut_hasTemperateGrowth n).comp (EuclideanSpace.proj (0 : Fin 3)).hasTemperateGrowth
  refine cauchyTestFn_support_right m hm (Real.exp (-2 * cutScale n) / 3) (by positivity)
    (splitTimeBump n) (splitPhiPlus m hm f n) (splitPiPlus m hm f n)
    (splitTimeBump_spec n).1 fun y hy => ?_
  have hz : rightCut n (y 0) = 0 :=
    rightCut_eq_zero_of_le n (by linarith [Real.exp_pos (-2 * cutScale n)])
  constructor
  · change (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => rightCut n (x 0))
      (waveSliceZero m hm f)) y = 0
    rw [SchwartzMap.smulLeftCLM_apply_apply hrtg, hz, zero_smul]
  · change (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => rightCut n (x 0))
      (waveTimeDerivSliceZero m hm f)) y = 0
    rw [SchwartzMap.smulLeftCLM_apply_apply hrtg, hz, zero_smul]

private theorem splitApproxMinus_support (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (n : ℕ) :
    Function.support (splitApproxMinus m hm f n : Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' leftRindlerWedge := by
  have hltg : Function.HasTemperateGrowth (fun x : Momentum => leftCut n (x 0)) :=
    (leftCut_hasTemperateGrowth n).comp (EuclideanSpace.proj (0 : Fin 3)).hasTemperateGrowth
  refine cauchyTestFn_support_left m hm (Real.exp (-2 * cutScale n) / 3) (by positivity)
    (splitTimeBump n) (splitPhiMinus m hm f n) (splitPiMinus m hm f n)
    (splitTimeBump_spec n).1 fun y hy => ?_
  have hz : leftCut n (y 0) = 0 :=
    leftCut_eq_zero_of_ge n (by linarith [Real.exp_pos (-2 * cutScale n)])
  constructor
  · change (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => leftCut n (x 0))
      (waveSliceZero m hm f)) y = 0
    rw [SchwartzMap.smulLeftCLM_apply_apply hltg, hz, zero_smul]
  · change (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => leftCut n (x 0))
      (waveTimeDerivSliceZero m hm f)) y = 0
    rw [SchwartzMap.smulLeftCLM_apply_apply hltg, hz, zero_smul]

private theorem oneParticle_norm_sq_integrable (m : ℝ) (hm : 0 < m) (r : SchwartzSpace4) :
    Integrable (fun p : Momentum =>
      invTwoOmega m hm p * ‖massShellRestrictionFn m hm r p‖ ^ 2) := by
  have h0 := PauliJordan.restriction_product_integrable m hm r r
  have hwd : massShellMeasure m hm =
      volume.withDensity (fun p =>
        ((Real.toNNReal (1 / (2 * onShellEnergy m hm p)) : ℝ≥0) : ℝ≥0∞)) := rfl
  have hm_dens : Measurable (fun p : Momentum =>
      Real.toNNReal (1 / (2 * onShellEnergy m hm p))) :=
    (measurable_const.div
      (measurable_const.mul (onShellEnergy_contDiff m hm).continuous.measurable)).real_toNNReal
  rw [hwd, integrable_withDensity_iff_integrable_smul hm_dens] at h0
  refine (Complex.reCLM.integrable_comp h0).congr (Filter.Eventually.of_forall fun p => ?_)
  change (((Real.toNNReal (1 / (2 * onShellEnergy m hm p))) •
    ((starRingEnd ℂ) (massShellRestrictionFn m hm r p) *
      massShellRestrictionFn m hm r p)).re) = _
  rw [NNReal.smul_def, Real.coe_toNNReal _ (massShellDensity_pos m hm p).le, Complex.real_smul,
    Complex.re_ofReal_mul, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rfl

private theorem oneParticle_norm_sq_eq_integral (m : ℝ) (hm : 0 < m) (r : SchwartzSpace4) :
    ‖massShellRestriction m hm r‖ ^ 2 =
      ∫ p : Momentum, invTwoOmega m hm p * ‖massShellRestrictionFn m hm r p‖ ^ 2 := by
  have hin := PauliJordan.restriction_inner_eq_integral m hm r r
  have hre : ‖massShellRestriction m hm r‖ ^ 2 =
      (inner ℂ (massShellRestriction m hm r) (massShellRestriction m hm r)).re :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) (massShellRestriction m hm r)).symm
  rw [hre, hin, PauliJordan.integral_massShell_eq_density]
  have hfun : (fun p : Momentum =>
      (1 / (2 * onShellEnergy m hm p) : ℝ) •
        ((starRingEnd ℂ) (massShellRestrictionFn m hm r p) *
          massShellRestrictionFn m hm r p)) =
      fun p => ((invTwoOmega m hm p * ‖massShellRestrictionFn m hm r p‖ ^ 2 : ℝ) : ℂ) := by
    funext p
    rw [Complex.real_smul, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
    unfold invTwoOmega
    rfl
  rw [hfun, integral_complex_ofReal, Complex.ofReal_re]

private theorem splitApprox_oneParticle_norm_sq_le (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (n : ℕ) :
    ‖massShellRestriction m hm (splitApproxPlus m hm f n + splitApproxMinus m hm f n) -
      massShellRestriction m hm f‖ ^ 2 ≤
    (1 / (2 * Real.pi * m)) *
      (∫ p : Momentum, ‖PauliJordan.spatialInverseFourier
        (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => edgeCut n (x 0))
          (waveTimeDerivSliceZero m hm f)) p‖ ^ 2) +
    (2 * Real.pi) *
      (∫ p : Momentum, onShellEnergy m hm p *
        ‖PauliJordan.spatialInverseFourier
          (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => edgeCut n (x 0))
            (waveSliceZero m hm f)) p‖ ^ 2) := by
  let r : SchwartzSpace4 := f - (splitApproxPlus m hm f n + splitApproxMinus m hm f n)
  have hdiff_eq :
      massShellRestriction m hm (splitApproxPlus m hm f n + splitApproxMinus m hm f n) -
        massShellRestriction m hm f = -massShellRestriction m hm r := by
    dsimp only [r]; rw [massShellRestriction_sub, neg_sub]
  rw [hdiff_eq, norm_neg, oneParticle_norm_sq_eq_integral m hm r]
  let ePi := SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => edgeCut n (x 0))
    (waveTimeDerivSliceZero m hm f)
  let ePhi := SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => edgeCut n (x 0))
    (waveSliceZero m hm f)
  have hFn_r (p : Momentum) :
      massShellRestrictionFn m hm r p =
        (canonicalWaveScale : ℂ) * PauliJordan.spatialInverseFourier ePi p -
          Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) * (onShellEnergy m hm p : ℂ) *
            PauliJordan.spatialInverseFourier ePhi p := by
    have hr_lin : massShellRestrictionFn m hm r p =
        massShellRestrictionFn m hm f p -
          (massShellRestrictionFn m hm (splitApproxPlus m hm f n) p +
            massShellRestrictionFn m hm (splitApproxMinus m hm f n) p) := by
      dsimp only [r]; rw [massShellRestrictionFn_sub, massShellRestrictionFn_add]; rfl
    rw [hr_lin, massShellRestrictionFn_eq_of_waveSlices m hm f p,
      splitApproxPlus, massShellRestrictionFn_cauchyTestFn m hm _ (splitTimeBump_spec n).2,
      splitApproxMinus, massShellRestrictionFn_cauchyTestFn m hm _ (splitTimeBump_spec n).2]
    have hsum_cut (g : PauliJordan.SpatialSchwartz) :
        SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => rightCut n (x 0)) g +
        SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => leftCut n (x 0)) g +
        SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => edgeCut n (x 0)) g = g := by
      have hr_tg : Function.HasTemperateGrowth (fun x : Momentum => rightCut n (x 0)) :=
        (rightCut_hasTemperateGrowth n).comp (EuclideanSpace.proj (0 : Fin 3)).hasTemperateGrowth
      have hl_tg : Function.HasTemperateGrowth (fun x : Momentum => leftCut n (x 0)) :=
        (leftCut_hasTemperateGrowth n).comp (EuclideanSpace.proj (0 : Fin 3)).hasTemperateGrowth
      have he_tg : Function.HasTemperateGrowth (fun x : Momentum => edgeCut n (x 0)) :=
        (edgeCut_hasTemperateGrowth n).comp (EuclideanSpace.proj (0 : Fin 3)).hasTemperateGrowth
      ext x
      change (SchwartzMap.smulLeftCLM ℝ _ g) x + (SchwartzMap.smulLeftCLM ℝ _ g) x +
        (SchwartzMap.smulLeftCLM ℝ _ g) x = g x
      rw [SchwartzMap.smulLeftCLM_apply_apply hr_tg, SchwartzMap.smulLeftCLM_apply_apply hl_tg,
        SchwartzMap.smulLeftCLM_apply_apply he_tg]
      simp only [smul_eq_mul, edgeCut]; ring
    have hF_phi : PauliJordan.spatialInverseFourier (waveSliceZero m hm f) p =
        PauliJordan.spatialInverseFourier (splitPhiPlus m hm f n) p +
          PauliJordan.spatialInverseFourier (splitPhiMinus m hm f n) p +
          PauliJordan.spatialInverseFourier ePhi p := by
      rw [← hsum_cut (waveSliceZero m hm f), map_add, map_add, add_apply, add_apply]; rfl
    have hF_pi : PauliJordan.spatialInverseFourier (waveTimeDerivSliceZero m hm f) p =
        PauliJordan.spatialInverseFourier (splitPiPlus m hm f n) p +
          PauliJordan.spatialInverseFourier (splitPiMinus m hm f n) p +
          PauliJordan.spatialInverseFourier ePi p := by
      rw [← hsum_cut (waveTimeDerivSliceZero m hm f), map_add, map_add, add_apply, add_apply]; rfl
    rw [hF_phi, hF_pi]; ring
  have hpt (p : Momentum) :
      invTwoOmega m hm p * ‖massShellRestrictionFn m hm r p‖ ^ 2 ≤
        (1 / (2 * Real.pi * m)) * ‖PauliJordan.spatialInverseFourier ePi p‖ ^ 2 +
        (2 * Real.pi) *
          (onShellEnergy m hm p * ‖PauliJordan.spatialInverseFourier ePhi p‖ ^ 2) := by
    rw [hFn_r p]
    set a : ℂ := (canonicalWaveScale : ℂ) * PauliJordan.spatialInverseFourier ePi p
    set b : ℂ := Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) * (onShellEnergy m hm p : ℂ) *
      PauliJordan.spatialInverseFourier ePhi p
    have htri : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
      have h2 : ‖a - b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
      nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    have ha_sq : ‖a‖ ^ 2 = (1 / (2 * Real.pi)) * ‖PauliJordan.spatialInverseFourier ePi p‖ ^ 2 := by
      dsimp only [a]
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by unfold canonicalWaveScale; positivity),
        mul_pow, canonicalWaveScale, div_pow, one_pow, Real.sq_sqrt (by positivity)]
    have hb_sq : ‖b‖ ^ 2 =
        (2 * Real.pi) * onShellEnergy m hm p ^ 2 *
          ‖PauliJordan.spatialInverseFourier ePhi p‖ ^ 2 := by
      dsimp only [b]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (onShellEnergy_pos m hm p).le, mul_pow, mul_pow,
        Real.sq_sqrt (by positivity)]
    have hω_pos : 0 < onShellEnergy m hm p := onShellEnergy_pos m hm p
    have hω_ge : m ≤ onShellEnergy m hm p := onShellEnergy_ge_mass m hm p
    have hdens : invTwoOmega m hm p * (2 * (1 / (2 * Real.pi))) ≤ 1 / (2 * Real.pi * m) := by
      have heq : invTwoOmega m hm p * (2 * (1 / (2 * Real.pi))) =
          1 / (2 * Real.pi * onShellEnergy m hm p) := by
        unfold invTwoOmega; field_simp [hω_pos.ne', Real.pi_pos.ne']
      rw [heq]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.pi_pos])
    have hdens2 : invTwoOmega m hm p * (2 * ((2 * Real.pi) * onShellEnergy m hm p ^ 2)) =
        2 * Real.pi * onShellEnergy m hm p := by
      unfold invTwoOmega; field_simp [hω_pos.ne']
    have hmul_tri := mul_le_mul_of_nonneg_left htri (massShellDensity_pos m hm p).le
    change invTwoOmega m hm p * ‖a - b‖ ^ 2 ≤ invTwoOmega m hm p * (2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2)
      at hmul_tri
    rw [ha_sq, hb_sq] at hmul_tri
    calc invTwoOmega m hm p * ‖a - b‖ ^ 2
        ≤ (invTwoOmega m hm p * (2 * (1 / (2 * Real.pi)))) *
            ‖PauliJordan.spatialInverseFourier ePi p‖ ^ 2 +
          (invTwoOmega m hm p * (2 * ((2 * Real.pi) * onShellEnergy m hm p ^ 2))) *
            ‖PauliJordan.spatialInverseFourier ePhi p‖ ^ 2 := by linarith
      _ ≤ (1 / (2 * Real.pi * m)) * ‖PauliJordan.spatialInverseFourier ePi p‖ ^ 2 +
          (2 * Real.pi) *
            (onShellEnergy m hm p * ‖PauliJordan.spatialInverseFourier ePhi p‖ ^ 2) := by
          rw [hdens2]; nlinarith [sq_nonneg ‖PauliJordan.spatialInverseFourier ePi p‖]
  have hint_R1 : Integrable (fun p : Momentum =>
      (1 / (2 * Real.pi * m)) * ‖PauliJordan.spatialInverseFourier ePi p‖ ^ 2) := by
    have hmem : MemLp (PauliJordan.spatialInverseFourier ePi) 2 volume :=
      (PauliJordan.spatialInverseFourier ePi).memLp 2 (by norm_num) volume
    exact ((hmem.integrable_norm_rpow (by norm_num) (by norm_num)).congr
      (Filter.Eventually.of_forall fun p => by
        dsimp only; rw [ENNReal.toReal_ofNat, Real.rpow_two])).const_mul _
  have hint_R2 : Integrable (fun p : Momentum =>
      (2 * Real.pi) * (onShellEnergy m hm p * ‖PauliJordan.spatialInverseFourier ePhi p‖ ^ 2)) := by
    have htg : Function.HasTemperateGrowth (fun q : Momentum => (onShellEnergy m hm q : ℂ)) :=
      Complex.ofRealCLM.hasTemperateGrowth.comp (onShellEnergy_hasTemperateGrowth m hm)
    have ha : MemLp (SchwartzMap.smulLeftCLM ℂ (fun q : Momentum => (onShellEnergy m hm q : ℂ))
        (PauliJordan.spatialInverseFourier ePhi)) 2 volume :=
      (SchwartzMap.smulLeftCLM ℂ (fun q : Momentum => (onShellEnergy m hm q : ℂ))
        (PauliJordan.spatialInverseFourier ePhi)).memLp 2 (by norm_num) volume
    have hb : MemLp (PauliJordan.spatialInverseFourier ePhi) 2 volume :=
      (PauliJordan.spatialInverseFourier ePhi).memLp 2 (by norm_num) volume
    refine ((ha.norm.integrable_mul hb.norm).congr
      (Filter.Eventually.of_forall fun p => ?_)).const_mul _
    change ‖(SchwartzMap.smulLeftCLM ℂ (fun q : Momentum => (onShellEnergy m hm q : ℂ))
      (PauliJordan.spatialInverseFourier ePhi)) p‖ *
      ‖PauliJordan.spatialInverseFourier ePhi p‖ = _
    rw [SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (onShellEnergy_pos m hm p).le]; ring
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hint_R1 hint_R2]
  exact integral_mono (oneParticle_norm_sq_integrable m hm r) (hint_R1.add hint_R2) hpt

private theorem splitApprox_oneParticle_tendsto (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    Tendsto (fun n : ℕ =>
      massShellRestriction m hm (splitApproxPlus m hm f n + splitApproxMinus m hm f n))
      atTop (𝓝 (massShellRestriction m hm f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_sq : Tendsto (fun n : ℕ =>
      ‖massShellRestriction m hm (splitApproxPlus m hm f n + splitApproxMinus m hm f n) -
        massShellRestriction m hm f‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => sq_nonneg _) (splitApprox_oneParticle_norm_sq_le m hm f) ?_
    have h1 := (splitCut_integral_edgeCut_norm_sq_tendsto
      (waveTimeDerivSliceZero m hm f)).const_mul (1 / (2 * Real.pi * m))
    have h2 := (splitCut_energy_edgeCut_tendsto m hm (waveSliceZero m hm f)).const_mul (2 * Real.pi)
    simpa only [mul_zero, add_zero] using h1.add h2
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n => Real.sqrt_sq (norm_nonneg _)

private theorem splitApprox_wedgeWeylState_tendsto (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    Tendsto (fun n : ℕ =>
      wedgeWeylState m hm (splitApproxPlus m hm f n + splitApproxMinus m hm f n))
      atTop (𝓝 (wedgeWeylState m hm f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let v : ℕ → OneParticleSpace m hm := fun n =>
    massShellRestriction m hm (splitApproxPlus m hm f n + splitApproxMinus m hm f n)
  let v₀ : OneParticleSpace m hm := massShellRestriction m hm f
  have hv_lim : Tendsto v atTop (𝓝 v₀) := splitApprox_oneParticle_tendsto m hm f
  have hinner (n : ℕ) :
      inner ℂ (wedgeWeylState m hm (splitApproxPlus m hm f n + splitApproxMinus m hm f n))
        (wedgeWeylState m hm f) =
      Complex.exp (((-(1 / 2 * ‖v n‖ ^ 2) : ℝ) : ℂ) +
        ((-(1 / 2 * ‖v₀‖ ^ 2) : ℝ) : ℂ) + inner ℂ (v n) v₀) := by
    rw [wedgeWeylState_eq_expVec, wedgeWeylState_eq_expVec]
    change inner ℂ
      (Complex.exp ((-(‖v n‖ ^ 2 / 2) : ℝ)) • expVec (Complex.I • v n))
      (Complex.exp ((-(‖v₀‖ ^ 2 / 2) : ℝ)) • expVec (Complex.I • v₀)) = _
    rw [inner_smul_left, inner_smul_right, inner_expVec, inner_smul_left, inner_smul_right]
    have hci : (starRingEnd ℂ) Complex.I * Complex.I = 1 := by simp
    have hcr : (starRingEnd ℂ) (Complex.exp ((-(‖v n‖ ^ 2 / 2) : ℝ))) =
        Complex.exp ((-(‖v n‖ ^ 2 / 2) : ℝ)) := by
      rw [← Complex.exp_conj, Complex.conj_ofReal]
    change (starRingEnd ℂ) (Complex.exp ((-(‖v n‖ ^ 2 / 2) : ℝ))) *
      (Complex.exp ((-(‖v₀‖ ^ 2 / 2) : ℝ)) *
        Complex.exp ((starRingEnd ℂ) Complex.I * (Complex.I * inner ℂ (v n) v₀))) = _
    rw [hcr, ← mul_assoc (starRingEnd ℂ Complex.I), hci, one_mul,
      ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hnorm_sq_eq (n : ℕ) :
      ‖wedgeWeylState m hm (splitApproxPlus m hm f n + splitApproxMinus m hm f n) -
        wedgeWeylState m hm f‖ ^ 2 =
      2 - 2 * (inner ℂ
        (wedgeWeylState m hm (splitApproxPlus m hm f n + splitApproxMinus m hm f n))
        (wedgeWeylState m hm f)).re := by
    have hunit1 :
        ‖wedgeWeylState m hm (splitApproxPlus m hm f n + splitApproxMinus m hm f n)‖ = 1 :=
      wedgeWeylState_norm m hm _
    have hunit2 : ‖wedgeWeylState m hm f‖ = 1 := wedgeWeylState_norm m hm f
    have hexp := norm_sub_sq (𝕜 := ℂ)
      (wedgeWeylState m hm (splitApproxPlus m hm f n + splitApproxMinus m hm f n))
      (wedgeWeylState m hm f)
    rw [hunit1, hunit2] at hexp
    change _ = 2 - 2 * RCLike.re (inner ℂ _ _)
    linarith
  have hinner_lim : Tendsto (fun n : ℕ =>
      inner ℂ (wedgeWeylState m hm (splitApproxPlus m hm f n + splitApproxMinus m hm f n))
        (wedgeWeylState m hm f)) atTop (𝓝 1) := by
    simp_rw [hinner]
    have h1 : Tendsto (fun n : ℕ => ((-(1 / 2 * ‖v n‖ ^ 2) : ℝ) : ℂ)) atTop
        (𝓝 (((-(1 / 2 * ‖v₀‖ ^ 2) : ℝ) : ℂ))) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (((hv_lim.norm.pow 2).const_mul (1 / 2 : ℝ)).neg)
    have h2 : Tendsto (fun n : ℕ => inner ℂ (v n) v₀) atTop (𝓝 (inner ℂ v₀ v₀)) :=
      (Continuous.inner continuous_id continuous_const).continuousAt.tendsto.comp hv_lim
    have hsum := (h1.add (tendsto_const_nhds (x := ((-(1 / 2 * ‖v₀‖ ^ 2) : ℝ) : ℂ)))).add h2
    have hzero : (((-(1 / 2 * ‖v₀‖ ^ 2) : ℝ) : ℂ) +
        ((-(1 / 2 * ‖v₀‖ ^ 2) : ℝ) : ℂ) + inner ℂ v₀ v₀) = 0 := by
      rw [inner_self_eq_norm_sq_to_K]
      change (((-(1 / 2 * ‖v₀‖ ^ 2) : ℝ) : ℂ) +
        ((-(1 / 2 * ‖v₀‖ ^ 2) : ℝ) : ℂ) + ((‖v₀‖ : ℂ) ^ 2)) = 0
      push_cast; ring
    rw [hzero] at hsum
    simpa only [Complex.exp_zero, Function.comp_def] using
      (Complex.continuous_exp.tendsto 0).comp hsum
  have hsq_lim : Tendsto (fun n : ℕ =>
      ‖wedgeWeylState m hm (splitApproxPlus m hm f n + splitApproxMinus m hm f n) -
        wedgeWeylState m hm f‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hnorm_sq_eq]
    have hre : Tendsto (fun n : ℕ =>
        (inner ℂ (wedgeWeylState m hm (splitApproxPlus m hm f n + splitApproxMinus m hm f n))
          (wedgeWeylState m hm f)).re) atTop (𝓝 (1 : ℝ)) :=
      (Complex.continuous_re.tendsto 1).comp hinner_lim
    have hsub : Tendsto (fun n : ℕ => 2 - 2 *
        (inner ℂ (wedgeWeylState m hm (splitApproxPlus m hm f n + splitApproxMinus m hm f n))
          (wedgeWeylState m hm f)).re) atTop (𝓝 (2 - 2 * 1)) :=
      tendsto_const_nhds.sub (hre.const_mul 2)
    simpa only [mul_one, sub_self] using hsub
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n => Real.sqrt_sq (norm_nonneg _)

end RouteALogCutoffAndSlobodeckij

section RouteAEnergyAndSecondMoment

open FourierTransform
open scoped LineDeriv ENNReal ContDiff

private theorem classicalWave_eq_cwm (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (z : MinkowskiSpace) :
    classicalWave m hm f z = ClassicalWaveModularEnergy.classicalWave m hm f z := rfl

private theorem classicalWave_fun_eq_cwm (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    classicalWave m hm f = ClassicalWaveModularEnergy.classicalWave m hm f := rfl

private theorem classicalWaveStressEnergy_eq_cwm (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (z : MinkowskiSpace) :
    classicalWaveStressEnergy m hm f z =
      ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f z := rfl

private theorem spacetimePoint_eq_cwm (t : ℝ) (x : Momentum) :
    spacetimePoint t x = ClassicalWaveModularEnergy.spacetimePoint t x := rfl

private theorem classicalWaveSlice_zero_eq_waveSliceZero (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) :
    ClassicalWaveModularEnergy.classicalWaveSlice m hm f 0 = waveSliceZero m hm f := by
  unfold ClassicalWaveModularEnergy.classicalWaveSlice
  have h1 : ((Pi.single (0 : Fin 4) (-(0 : ℝ)) : MinkowskiSpace), (1 : SL2C)) =
      (1 : PoincareCover) := Prod.ext (by simp; rfl) rfl
  rw [h1, poincareActTestFn_one]
  rfl

private theorem classicalWaveTimeDerivSlice_zero_eq (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) :
    ClassicalWaveModularEnergy.classicalWaveTimeDerivSlice m hm f 0 =
      waveTimeDerivSliceZero m hm f := by
  unfold ClassicalWaveModularEnergy.classicalWaveTimeDerivSlice
  have h1 : ((Pi.single (0 : Fin 4) (-(0 : ℝ)) : MinkowskiSpace), (1 : SL2C)) =
      (1 : PoincareCover) := Prod.ext (by simp; rfl) rfl
  rw [h1, poincareActTestFn_one]
  rfl

private theorem classicalWaveStressEnergy_zero_zero_slices (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x : Momentum) :
    classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0 =
      (waveTimeDerivSliceZero m hm f x ^ 2 +
        (∑ i : Fin 3, PauliJordan.spatialCoordinateDeriv i (waveSliceZero m hm f) x ^ 2) +
        (2 * Real.pi * m) ^ 2 * waveSliceZero m hm f x ^ 2) / 2 := by
  change ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
      (ClassicalWaveModularEnergy.spacetimePoint 0 x) 0 0 = _
  rw [ClassicalWaveModularEnergy.classicalWaveStressEnergy_zero_zero,
    ← ClassicalWaveModularEnergy.classicalWaveSlice_apply m hm f 0 x,
    ← ClassicalWaveModularEnergy.classicalWaveTimeDerivSlice_apply m hm f 0 x,
    classicalWaveSlice_zero_eq_waveSliceZero, classicalWaveTimeDerivSlice_zero_eq]
  congr 1; congr 1; congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ClassicalWaveModularEnergy.classicalWaveDerivSlice_apply m hm f 0 i.succ x]
  change PauliJordan.spatialCoordinateDeriv i
      (ClassicalWaveModularEnergy.classicalWaveSlice m hm f 0) x ^ 2 = _
  rw [classicalWaveSlice_zero_eq_waveSliceZero]

private theorem spatialSchwartz_ext_of_spatialInverseFourier
    {u v : PauliJordan.SpatialSchwartz}
    (h : ∀ p : Momentum,
      PauliJordan.spatialInverseFourier u p = PauliJordan.spatialInverseFourier v p) :
    u = v := by
  have hhat : PauliJordan.spatialInverseFourier u = PauliJordan.spatialInverseFourier v := by
    ext p; exact h p
  have hinv := congrArg (fun q : SchwartzMap Momentum ℂ => fourier q) hhat
  change fourier (fourierInv (SchwartzMap.postcompCLM Complex.ofRealCLM u)) =
    fourier (fourierInv (SchwartzMap.postcompCLM Complex.ofRealCLM v)) at hinv
  rw [FourierTransform.fourier_fourierInv_eq, FourierTransform.fourier_fourierInv_eq] at hinv
  ext x
  have hx := congrArg (fun w : SchwartzMap Momentum ℂ => (w x).re) hinv
  simpa only [SchwartzMap.postcompCLM_apply, Function.comp_apply, Complex.ofRealCLM_apply,
    Complex.ofReal_re] using hx

private theorem waveSlices_eq_of_massShellRestrictionFn (m : ℝ) (hm : 0 < m)
    (g : SchwartzSpace4) (φ π : PauliJordan.SpatialSchwartz)
    (hF : ∀ p : Momentum,
      massShellRestrictionFn m hm g p =
        (canonicalWaveScale : ℂ) * PauliJordan.spatialInverseFourier π p -
          Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) * (onShellEnergy m hm p : ℂ) *
            PauliJordan.spatialInverseFourier φ p) :
    waveSliceZero m hm g = φ ∧ waveTimeDerivSliceZero m hm g = π := by
  have hsqrt_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsqrt_sq : (Real.sqrt (2 * Real.pi) : ℂ) ^ 2 = 2 * (Real.pi : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  have hcscale : (canonicalWaveScale : ℂ) = 1 / (Real.sqrt (2 * Real.pi) : ℂ) := by
    rw [canonicalWaveScale, Complex.ofReal_div, Complex.ofReal_one]
  constructor
  · apply spatialSchwartz_ext_of_spatialInverseFourier
    intro p
    rw [spatialInverseFourier_waveSliceZero, hF p, hF (-p)]
    unfold invTwoOmega
    have hωneg : onShellEnergy m hm (-p) = onShellEnergy m hm p := by
      simp only [onShellEnergy, norm_neg]
    have hω : (onShellEnergy m hm p : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm p).ne'
    rw [hωneg]
    simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I,
      PauliJordan.spatialInverseFourier_neg, starRingEnd_self_apply]
    rw [hcscale]
    push_cast
    field_simp [hsqrt_ne, hω]
    ring_nf
    simp only [Complex.I_sq]
    ring
  · apply spatialSchwartz_ext_of_spatialInverseFourier
    intro p
    rw [spatialInverseFourier_waveTimeDerivSliceZero, hF p, hF (-p)]
    have hωneg : onShellEnergy m hm (-p) = onShellEnergy m hm p := by
      simp only [onShellEnergy, norm_neg]
    rw [hωneg]
    simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I,
      PauliJordan.spatialInverseFourier_neg, starRingEnd_self_apply]
    push_cast
    rw [hcscale]
    field_simp [hsqrt_ne]
    rw [hsqrt_sq]
    ring

private theorem waveSlices_splitApproxPlus (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (n : ℕ) :
    waveSliceZero m hm (splitApproxPlus m hm f n) = splitPhiPlus m hm f n ∧
    waveTimeDerivSliceZero m hm (splitApproxPlus m hm f n) = splitPiPlus m hm f n :=
  waveSlices_eq_of_massShellRestrictionFn m hm (splitApproxPlus m hm f n)
    (splitPhiPlus m hm f n) (splitPiPlus m hm f n)
    (fun p => massShellRestrictionFn_cauchyTestFn m hm (splitTimeBump n)
      (splitTimeBump_spec n).2 (splitPhiPlus m hm f n) (splitPiPlus m hm f n) p)

private theorem spatialCoordinateDeriv_zero_mul_x0
    (k : ℝ → ℝ) (hk : Function.HasTemperateGrowth k)
    (φ : PauliJordan.SpatialSchwartz) (x : Momentum) :
    PauliJordan.spatialCoordinateDeriv 0
        (SchwartzMap.smulLeftCLM ℝ (fun y : Momentum => k (y 0)) φ) x =
      deriv k (x 0) * φ x + k (x 0) * PauliJordan.spatialCoordinateDeriv 0 φ x := by
  have hktg : Function.HasTemperateGrowth (fun y : Momentum => k (y 0)) :=
    hk.comp (EuclideanSpace.proj (0 : Fin 3)).hasTemperateGrowth
  change fderiv ℝ
      (⇑(SchwartzMap.smulLeftCLM ℝ (fun y : Momentum => k (y 0)) φ) : Momentum → ℝ) x
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = _
  have hfun : (⇑(SchwartzMap.smulLeftCLM ℝ (fun y : Momentum => k (y 0)) φ) : Momentum → ℝ) =
      fun y => k (y 0) * φ y := funext fun y => by
    rw [SchwartzMap.smulLeftCLM_apply_apply hktg]; rfl
  rw [hfun]
  have hd1 : HasFDerivAt (fun y : Momentum => k (y 0))
      ((deriv k (x 0)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) x := by
    have hde : HasDerivAt k (deriv k (x 0)) (x 0) :=
      (hk.1.differentiable (by simp) (x 0)).hasDerivAt
    have hcomp := hde.hasFDerivAt.comp x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext v; simp [smul_eq_mul, mul_comm]
  have hmuld := (hd1.fun_mul (φ.hasFDerivAt x)).fderiv
  have happ := congrArg (fun L : Momentum →L[ℝ] ℝ => L (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
    hmuld
  change fderiv ℝ (fun y : Momentum => k (y 0) * φ y) x (EuclideanSpace.single 0 1) =
    deriv k (x 0) * φ x + k (x 0) * fderiv ℝ (φ : Momentum → ℝ) x (EuclideanSpace.single 0 1)
  simpa [add_comm, mul_comm] using happ

private def xDerivRightCutSqTerm (n : ℕ) (r : ℝ) : ℝ :=
  r * deriv (rightCut n) r ^ 2

private theorem xDerivRightCutSqTerm_nonneg (n : ℕ) (r : ℝ) :
    0 ≤ xDerivRightCutSqTerm n r := by
  unfold xDerivRightCutSqTerm
  by_cases hr : r ≤ 0
  · rw [deriv_rightCut_eq]; simp only [hr, ↓reduceIte, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact le_rfl
  · push Not at hr; positivity

private theorem lintegral_xDerivRightCutSqTerm_le (n : ℕ) (L₁ : ℝ)
    (hb1 : ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ L₁) :
    (∫⁻ r : ℝ, ENNReal.ofReal (xDerivRightCutSqTerm n r)) ≤
      ENNReal.ofReal (L₁ ^ 2 * invCutScale n) := by
  let w := xDerivRightCut n
  let N := cutScale n
  have hNpos : 0 < N := cutScale_pos n
  have hres : (∫⁻ r : ℝ, ENNReal.ofReal (xDerivRightCutSqTerm n r)) =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (w r ^ 2 / r) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r => ?_
    by_cases hr : (0 : ℝ) < r
    · rw [Set.indicator_of_mem hr]
      congr 1
      unfold xDerivRightCutSqTerm
      dsimp only [w]
      rw [xDerivRightCut_eq, deriv_rightCut_eq]
      simp only [not_le.mpr hr, ↓reduceIte]
      field_simp [hr.ne']
    · rw [Set.indicator_of_notMem hr]
      have hle : r ≤ 0 := not_lt.mp hr
      unfold xDerivRightCutSqTerm
      rw [deriv_rightCut_eq]
      simp only [hle, ↓reduceIte, zero_pow (by decide : 2 ≠ 0), mul_zero, ENNReal.ofReal_zero]
  rw [hres]
  have himg : Real.exp '' Set.univ = Set.Ioi (0 : ℝ) := by
    ext r; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi]
    exact ⟨fun ⟨u, hu⟩ => hu ▸ Real.exp_pos u, fun hr => ⟨Real.log r, Real.exp_log hr⟩⟩
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (f := Real.exp) (f' := Real.exp)
    (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt)
    (fun _ _ _ _ h => Real.exp_injective h)
    (fun r => ENNReal.ofReal (w r ^ 2 / r))
  rw [himg, Measure.restrict_univ] at hcov
  rw [hcov]
  have hsimp : (∫⁻ u : ℝ, ENNReal.ofReal |Real.exp u| *
      ENNReal.ofReal (w (Real.exp u) ^ 2 / Real.exp u)) =
      ∫⁻ u : ℝ, ENNReal.ofReal (w (Real.exp u) ^ 2) :=
    lintegral_congr fun u => by
      rw [abs_of_pos (Real.exp_pos u), ← ENNReal.ofReal_mul (Real.exp_pos u).le,
        mul_div_cancel₀ _ (Real.exp_pos u).ne']
  rw [hsimp]
  let I : Set ℝ := Set.Icc (-2 * N) (-N)
  have hresI : (∫⁻ u : ℝ, ENNReal.ofReal (w (Real.exp u) ^ 2)) =
      ∫⁻ u in I, ENNReal.ofReal (w (Real.exp u) ^ 2) := by
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun u => ?_
    by_cases hu : u ∈ I
    · rw [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu]
      simp only [I, Set.mem_Icc, not_and_or, not_le] at hu
      have hw0 : w (Real.exp u) = 0 := hu.elim
        (fun hlt => xDerivRightCut_eq_zero_of_le n (Real.exp_le_exp.mpr hlt.le))
        (fun hgt => xDerivRightCut_eq_zero_of_ge n (Real.exp_le_exp.mpr hgt.le))
      rw [hw0, zero_pow (by decide), ENNReal.ofReal_zero]
  rw [hresI]
  calc (∫⁻ u in I, ENNReal.ofReal (w (Real.exp u) ^ 2))
      ≤ ∫⁻ _ in I, ENNReal.ofReal (L₁ ^ 2 / N ^ 2) := by
        refine setLIntegral_mono' measurableSet_Icc fun u _ => ENNReal.ofReal_le_ofReal ?_
        dsimp only [w, N]
        rw [xDerivRightCut_eq]
        simp only [not_le.mpr (Real.exp_pos u), ↓reduceIte, cutLogArg, Real.log_exp,
          invCutScale, ← div_eq_mul_inv, div_pow]
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb1 _) 2
    _ = ENNReal.ofReal (L₁ ^ 2 / N ^ 2) * volume I := by rw [setLIntegral_const]
    _ = ENNReal.ofReal (L₁ ^ 2 * invCutScale n) := by
        rw [Real.volume_Icc, show -N - -2 * N = N by ring, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; unfold invCutScale; dsimp only [N]; field_simp [hNpos.ne']

private theorem integral_xDerivRightCutSqTerm_mul_sq_tendsto
    (φ : PauliJordan.SpatialSchwartz) :
    Tendsto (fun n : ℕ =>
      ∫ x : Momentum, xDerivRightCutSqTerm n (x 0) * φ x ^ 2) atTop (𝓝 0) := by
  obtain ⟨Mφ, hMφ, hbd_φ⟩ := spatialSlice_perp_sq_bound φ
  obtain ⟨L₁, _, _, _, hb1, _, _, _⟩ := exists_smoothTransition_deriv_bounds
  have hle (n : ℕ) :
      (∫ x : Momentum, xDerivRightCutSqTerm n (x 0) * φ x ^ 2) ≤
        Mφ * L₁ ^ 2 * invCutScale n := by
    have hnn : ∀ x : Momentum, 0 ≤ xDerivRightCutSqTerm n (x 0) * φ x ^ 2 := fun x =>
      mul_nonneg (xDerivRightCutSqTerm_nonneg n (x 0)) (sq_nonneg _)
    have hc_prod : Continuous (fun x : Momentum => xDerivRightCutSqTerm n (x 0) * φ x ^ 2) := by
      have hc : Continuous (fun r : ℝ => xDerivRightCutSqTerm n r) :=
        continuous_id.mul (((rightCut_contDiff n).continuous_deriv (by simp)).pow 2)
      exact (hc.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).mul (φ.continuous.pow 2)
    have hmeas : Measurable (fun x : Momentum =>
        ENNReal.ofReal (xDerivRightCutSqTerm n (x 0) * φ x ^ 2)) :=
      ENNReal.measurable_ofReal.comp hc_prod.measurable
    have hlin : (∫⁻ x : Momentum, ENNReal.ofReal (xDerivRightCutSqTerm n (x 0) * φ x ^ 2)) ≤
        ENNReal.ofReal (Mφ * L₁ ^ 2 * invCutScale n) := by
      have hmp := splitSpatialMeasEquiv_measurePreserving.symm
      rw [← hmp.lintegral_comp_emb splitSpatialMeasEquiv.symm.measurableEmbedding]
      rw [Measure.volume_eq_prod, lintegral_prod]
      · have hinner (r : ℝ) :
            (∫⁻ y : Fin 2 → ℝ, ENNReal.ofReal
              (xDerivRightCutSqTerm n ((splitSpatialMeasEquiv.symm (r, y)) 0) *
                φ (splitSpatialMeasEquiv.symm (r, y)) ^ 2)) ≤
            ENNReal.ofReal Mφ * ENNReal.ofReal (xDerivRightCutSqTerm n r) := by
          have hrew : (∫⁻ y : Fin 2 → ℝ, ENNReal.ofReal
              (xDerivRightCutSqTerm n ((splitSpatialMeasEquiv.symm (r, y)) 0) *
                φ (splitSpatialMeasEquiv.symm (r, y)) ^ 2)) =
              ENNReal.ofReal (xDerivRightCutSqTerm n r) *
                ∫⁻ y : Fin 2 → ℝ, ENNReal.ofReal (φ (WithLp.toLp 2 (Fin.cons r y)) ^ 2) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_congr fun y => ?_
            rw [splitSpatialMeasEquiv_symm_apply]
            have h0 : (WithLp.toLp 2 (Fin.cons r y) : Momentum) 0 = r := rfl
            rw [h0, ENNReal.ofReal_mul (xDerivRightCutSqTerm_nonneg n r)]
          rw [hrew, mul_comm (ENNReal.ofReal Mφ)]
          have hbd := hbd_φ r
          gcongr
        calc _ ≤ ∫⁻ r : ℝ, ENNReal.ofReal Mφ * ENNReal.ofReal (xDerivRightCutSqTerm n r) :=
              lintegral_mono hinner
          _ = ENNReal.ofReal Mφ * ∫⁻ r : ℝ, ENNReal.ofReal (xDerivRightCutSqTerm n r) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal Mφ * ENNReal.ofReal (L₁ ^ 2 * invCutScale n) := by
              have h1 := lintegral_xDerivRightCutSqTerm_le n L₁ hb1; gcongr
          _ = ENNReal.ofReal (Mφ * L₁ ^ 2 * invCutScale n) := by
              rw [← ENNReal.ofReal_mul hMφ]; congr 1; ring
      · exact (hmeas.comp splitSpatialMeasEquiv.symm.measurable).aemeasurable
    have hlt_top : (∫⁻ x : Momentum, ENNReal.ofReal (xDerivRightCutSqTerm n (x 0) * φ x ^ 2)) <
        ⊤ := lt_of_le_of_lt hlin ENNReal.ofReal_lt_top
    have hint : Integrable (fun x : Momentum => xDerivRightCutSqTerm n (x 0) * φ x ^ 2) := by
      refine ⟨hc_prod.aestronglyMeasurable, ?_⟩
      refine lt_of_le_of_lt ?_ hlt_top
      refine lintegral_mono fun x => ?_
      rw [Real.eNorm_eq_ofReal (hnn x)]
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hMφ (sq_nonneg L₁))
      (invCutScale_nonneg n))]
    rwa [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)]
  have hlim : Tendsto (fun n : ℕ => Mφ * L₁ ^ 2 * invCutScale n) atTop (𝓝 0) := by
    have hinv : Tendsto invCutScale atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
        fun n => by
          dsimp only [Function.comp_def]
          unfold invCutScale cutScale
          rw [one_div]; push_cast; ring
    simpa only [mul_zero] using hinv.const_mul (Mφ * L₁ ^ 2)
  exact squeeze_zero (fun n => integral_nonneg fun x =>
    mul_nonneg (xDerivRightCutSqTerm_nonneg n (x 0)) (sq_nonneg _)) hle hlim

private theorem splitApproxPlus_boost_stressEnergy_decomp (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (n : ℕ) (x : Momentum) :
    x 0 * classicalWaveStressEnergy m hm (splitApproxPlus m hm f n) (spacetimePoint 0 x) 0 0 =
      rightCut n (x 0) ^ 2 *
          (x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0) +
        rightCut n (x 0) * xDerivRightCut n (x 0) *
          (waveSliceZero m hm f x * PauliJordan.spatialCoordinateDeriv 0 (waveSliceZero m hm f) x) +
        (1 / 2 : ℝ) * (xDerivRightCutSqTerm n (x 0) * waveSliceZero m hm f x ^ 2) := by
  let φ₀ := waveSliceZero m hm f
  let π₀ := waveTimeDerivSliceZero m hm f
  let dφ₀ := PauliJordan.spatialCoordinateDeriv 0 φ₀
  rw [classicalWaveStressEnergy_zero_zero_slices, classicalWaveStressEnergy_zero_zero_slices,
    (waveSlices_splitApproxPlus m hm f n).1, (waveSlices_splitApproxPlus m hm f n).2]
  have hktg : Function.HasTemperateGrowth (fun y : Momentum => rightCut n (y 0)) :=
    (rightCut_hasTemperateGrowth n).comp (EuclideanSpace.proj (0 : Fin 3)).hasTemperateGrowth
  have hphi : splitPhiPlus m hm f n x = rightCut n (x 0) * φ₀ x := by
    change (SchwartzMap.smulLeftCLM ℝ (fun y : Momentum => rightCut n (y 0)) φ₀) x = _
    rw [SchwartzMap.smulLeftCLM_apply_apply hktg]; rfl
  have hpi : splitPiPlus m hm f n x = rightCut n (x 0) * π₀ x := by
    change (SchwartzMap.smulLeftCLM ℝ (fun y : Momentum => rightCut n (y 0)) π₀) x = _
    rw [SchwartzMap.smulLeftCLM_apply_apply hktg]; rfl
  have hd0 : PauliJordan.spatialCoordinateDeriv 0 (splitPhiPlus m hm f n) x =
      deriv (rightCut n) (x 0) * φ₀ x + rightCut n (x 0) * dφ₀ x :=
    spatialCoordinateDeriv_zero_mul_x0 (rightCut n) (rightCut_hasTemperateGrowth n) φ₀ x
  have hd1 : PauliJordan.spatialCoordinateDeriv 1 (splitPhiPlus m hm f n) x =
      rightCut n (x 0) * PauliJordan.spatialCoordinateDeriv 1 φ₀ x := by
    change PauliJordan.spatialCoordinateDeriv 1
      (SchwartzMap.smulLeftCLM ℝ (fun y : Momentum => rightCut n (y 0)) φ₀) x = _
    rw [spatialCoordinateDeriv_mul_x0_comm 1 (by decide) (rightCut n)
      (rightCut_hasTemperateGrowth n) φ₀, SchwartzMap.smulLeftCLM_apply_apply hktg]; rfl
  have hd2 : PauliJordan.spatialCoordinateDeriv 2 (splitPhiPlus m hm f n) x =
      rightCut n (x 0) * PauliJordan.spatialCoordinateDeriv 2 φ₀ x := by
    change PauliJordan.spatialCoordinateDeriv 2
      (SchwartzMap.smulLeftCLM ℝ (fun y : Momentum => rightCut n (y 0)) φ₀) x = _
    rw [spatialCoordinateDeriv_mul_x0_comm 2 (by decide) (rightCut n)
      (rightCut_hasTemperateGrowth n) φ₀, SchwartzMap.smulLeftCLM_apply_apply hktg]; rfl
  rw [Fin.sum_univ_three, Fin.sum_univ_three, hphi, hpi, hd0, hd1, hd2]
  unfold xDerivRightCut xDerivRightCutSqTerm
  ring

private theorem splitApprox_modularEnergy_tendsto (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    Tendsto (fun n : ℕ => wedgeCoherentModularEnergy m hm (splitApproxPlus m hm f n))
      atTop (𝓝 (cutWedgeModularEnergy m hm 0 f)) := by
  let φ₀ := waveSliceZero m hm f
  let dφ₀ := PauliJordan.spatialCoordinateDeriv 0 φ₀
  obtain ⟨L₁, _, hL₁, _, hb1, _, _, _⟩ := exists_smoothTransition_deriv_bounds
  have hdecomp (n : ℕ) (x : Momentum) :
      x 0 * classicalWaveStressEnergy m hm (splitApproxPlus m hm f n) (spacetimePoint 0 x) 0 0 =
        rightCut n (x 0) ^ 2 *
            (x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0) +
          rightCut n (x 0) * xDerivRightCut n (x 0) * (φ₀ x * dφ₀ x) +
          (1 / 2 : ℝ) * (xDerivRightCutSqTerm n (x 0) * φ₀ x ^ 2) :=
    splitApproxPlus_boost_stressEnergy_decomp m hm f n x
  have hint_full : Integrable (fun x : Momentum =>
      x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0) :=
    ClassicalWaveModularEnergy.integrable_boost_classicalWaveStressEnergy m hm f
  have hint_A (n : ℕ) : Integrable (fun x : Momentum =>
      rightCut n (x 0) ^ 2 *
        (x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0)) := by
    refine hint_full.bdd_mul (c := (1 : ℝ))
      ((((rightCut_contDiff n).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).pow 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := rightCut_le_one n (x 0)
    have h0 := rightCut_nonneg n (x 0)
    nlinarith
  have hint_prod : Integrable (fun x : Momentum => φ₀ x * dφ₀ x) := by
    have h1 : MemLp φ₀ 2 volume := φ₀.memLp 2 (by norm_num) volume
    have h2 : MemLp dφ₀ 2 volume := dφ₀.memLp 2 (by norm_num) volume
    exact h1.integrable_mul h2
  have hxderiv_bd (n : ℕ) (r : ℝ) : |xDerivRightCut n r| ≤ L₁ * invCutScale n := by
    rw [xDerivRightCut_eq]
    split_ifs
    · rw [abs_zero]; exact mul_nonneg hL₁ (invCutScale_nonneg n)
    · rw [abs_mul, abs_of_nonneg (invCutScale_nonneg n)]
      exact mul_le_mul_of_nonneg_right (hb1 _) (invCutScale_nonneg n)
  have hint_B (n : ℕ) : Integrable (fun x : Momentum =>
      rightCut n (x 0) * xDerivRightCut n (x 0) * (φ₀ x * dφ₀ x)) := by
    refine hint_prod.bdd_mul (c := L₁)
      ((((rightCut_contDiff n).continuous.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).mul
        ((xDerivRightCut_contDiff n).continuous.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rightCut_nonneg n (x 0))]
    have hle1 : invCutScale n ≤ 1 := by
      unfold invCutScale; exact inv_le_one_of_one_le₀ (by linarith [cutScale_ge_two n])
    calc rightCut n (x 0) * |xDerivRightCut n (x 0)|
        ≤ 1 * (L₁ * invCutScale n) :=
          mul_le_mul (rightCut_le_one n (x 0)) (hxderiv_bd n (x 0)) (abs_nonneg _) zero_le_one
      _ ≤ L₁ := by nlinarith
  have hint_C (n : ℕ) : Integrable (fun x : Momentum =>
      (1 / 2 : ℝ) * (xDerivRightCutSqTerm n (x 0) * φ₀ x ^ 2)) := by
    have hfull_n : Integrable (fun x : Momentum =>
        x 0 * classicalWaveStressEnergy m hm (splitApproxPlus m hm f n) (spacetimePoint 0 x) 0 0) :=
      ClassicalWaveModularEnergy.integrable_boost_classicalWaveStressEnergy
        m hm (splitApproxPlus m hm f n)
    refine ((hfull_n.sub (hint_A n)).sub (hint_B n)).congr (Filter.Eventually.of_forall fun x => ?_)
    change x 0 * classicalWaveStressEnergy m hm (splitApproxPlus m hm f n)
          (spacetimePoint 0 x) 0 0 -
      rightCut n (x 0) ^ 2 *
        (x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0) -
      rightCut n (x 0) * xDerivRightCut n (x 0) * (φ₀ x * dφ₀ x) =
      (1 / 2 : ℝ) * (xDerivRightCutSqTerm n (x 0) * φ₀ x ^ 2)
    linarith [hdecomp n x]
  have hsplit_eq (n : ℕ) :
      wedgeCoherentModularEnergy m hm (splitApproxPlus m hm f n) =
        2 * Real.pi *
          ((∫ x : Momentum, rightCut n (x 0) ^ 2 *
              (x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0)) +
            (∫ x : Momentum, rightCut n (x 0) * xDerivRightCut n (x 0) * (φ₀ x * dφ₀ x)) +
            (1 / 2 : ℝ) * (∫ x : Momentum, xDerivRightCutSqTerm n (x 0) * φ₀ x ^ 2)) := by
    rw [ClassicalWaveModularEnergy.wedgeCoherentModularEnergy_eq_boost_stressEnergy_integral]
    apply congrArg ((2 * Real.pi) * ·)
    have hf : (fun x : Momentum =>
        x 0 * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm (splitApproxPlus m hm f n)
          (ClassicalWaveModularEnergy.spacetimePoint 0 x) 0 0) =
        fun x =>
          (rightCut n (x 0) ^ 2 *
              (x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0) +
            rightCut n (x 0) * xDerivRightCut n (x 0) * (φ₀ x * dφ₀ x)) +
          (1 / 2 : ℝ) * (xDerivRightCutSqTerm n (x 0) * φ₀ x ^ 2) := funext fun x => by
      rw [← spacetimePoint_eq_cwm, ← classicalWaveStressEnergy_eq_cwm]; exact hdecomp n x
    have hint_AB : Integrable (fun x : Momentum =>
        rightCut n (x 0) ^ 2 *
            (x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0) +
          rightCut n (x 0) * xDerivRightCut n (x 0) * (φ₀ x * dφ₀ x)) :=
      (hint_A n).add (hint_B n)
    rw [hf, integral_add hint_AB (hint_C n), integral_add (hint_A n) (hint_B n),
      integral_const_mul]
  simp_rw [hsplit_eq]
  have hae_ne : ∀ᵐ x : Momentum ∂volume, x 0 ≠ 0 := by
    have hmp := splitSpatialMeasEquiv_measurePreserving
    have hset : {x : Momentum | x 0 = 0} =
        splitSpatialMeasEquiv ⁻¹' ({0} ×ˢ (Set.univ : Set (Fin 2 → ℝ))) := by
      ext x; simp [splitSpatialMeasEquiv]
    rw [ae_iff]; simp only [not_not]
    rw [hset, hmp.measure_preimage
      (MeasurableSet.prod (measurableSet_singleton 0) MeasurableSet.univ).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hlim_A : Tendsto (fun n : ℕ =>
      ∫ x : Momentum, rightCut n (x 0) ^ 2 *
        (x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0)) atTop
      (𝓝 (∫ x : Momentum in rightHalfSpace 0,
        (x 0 - (0 : MinkowskiSpace) 1) *
          classicalWaveStressEnergy m hm f (spacetimePoint ((0 : MinkowskiSpace) 0) x) 0 0)) := by
    have hmeas_R : MeasurableSet (rightHalfSpace 0) :=
      (isOpen_lt continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).measurableSet
    have hrhs : (∫ x : Momentum in rightHalfSpace 0,
        (x 0 - (0 : MinkowskiSpace) 1) *
          classicalWaveStressEnergy m hm f (spacetimePoint ((0 : MinkowskiSpace) 0) x) 0 0) =
        ∫ x : Momentum, Set.indicator (rightHalfSpace 0)
          (fun x => x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0) x := by
      rw [integral_indicator hmeas_R]
      refine setIntegral_congr_fun hmeas_R fun x _ => ?_
      simp
    rw [hrhs]
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0‖)
      (fun n => (hint_A n).aestronglyMeasurable) hint_full.norm ?_ ?_
    · intro n
      filter_upwards [] with x
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : rightCut n (x 0) ^ 2 ≤ 1 := by
        nlinarith [rightCut_nonneg n (x 0), rightCut_le_one n (x 0)]
      nlinarith [norm_nonneg (x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0)]
    · filter_upwards [hae_ne] with x hx
      by_cases hpos : 0 < x 0
      · have hmem : x ∈ rightHalfSpace 0 := by simpa [rightHalfSpace] using hpos
        rw [Set.indicator_of_mem hmem]
        have hev : ∀ᶠ n : ℕ in atTop, rightCut n (x 0) = 1 := by
          have hlim_e : Tendsto (fun n : ℕ => Real.exp (-cutScale n)) atTop (𝓝 0) := by
            have hneg : Tendsto (fun n : ℕ => -cutScale n) atTop atBot :=
              tendsto_neg_atTop_atBot.comp
                ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
            exact Real.tendsto_exp_atBot.comp hneg
          filter_upwards [(tendsto_order.mp hlim_e).2 (x 0) hpos] with n hn
          exact rightCut_eq_one_of_ge n hn.le
        have h1 : Tendsto (fun n : ℕ => rightCut n (x 0) ^ 2) atTop (𝓝 1) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev] with n hn; rw [hn, one_pow]
        simpa only [one_mul] using h1.mul_const _
      · have hneg : x 0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hx
        have hnotmem : x ∉ rightHalfSpace 0 := by simpa [rightHalfSpace] using not_lt.mpr hneg.le
        rw [Set.indicator_of_notMem hnotmem]
        refine tendsto_const_nhds.congr fun n => ?_
        have h0 : rightCut n (x 0) = 0 := rightCut_eq_zero_of_le n
          (le_trans hneg.le (Real.exp_pos _).le)
        rw [h0, zero_pow (by decide : 2 ≠ 0), zero_mul]
  have hlim_B : Tendsto (fun n : ℕ =>
      ∫ x : Momentum, rightCut n (x 0) * xDerivRightCut n (x 0) * (φ₀ x * dφ₀ x))
      atTop (𝓝 0) := by
    rw [← integral_zero Momentum ℝ]
    refine tendsto_integral_of_dominated_convergence
      (fun x => L₁ * ‖φ₀ x * dφ₀ x‖)
      (fun n => (hint_B n).aestronglyMeasurable) (hint_prod.norm.const_mul L₁) ?_ ?_
    · intro n
      filter_upwards [] with x
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (rightCut_nonneg n (x 0)), Real.norm_eq_abs]
      have hle1 : invCutScale n ≤ 1 := by
        unfold invCutScale; exact inv_le_one_of_one_le₀ (by linarith [cutScale_ge_two n])
      have h1 : rightCut n (x 0) * |xDerivRightCut n (x 0)| ≤ L₁ := by
        calc rightCut n (x 0) * |xDerivRightCut n (x 0)|
            ≤ 1 * (L₁ * invCutScale n) :=
              mul_le_mul (rightCut_le_one n (x 0)) (hxderiv_bd n (x 0)) (abs_nonneg _) zero_le_one
          _ ≤ L₁ := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    · filter_upwards [] with x
      have hinv : Tendsto invCutScale atTop (𝓝 0) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
          fun n => by
            dsimp only [Function.comp_def]
            unfold invCutScale cutScale
            rw [one_div]; push_cast; ring
      have hsq : Tendsto (fun n : ℕ =>
          |rightCut n (x 0) * xDerivRightCut n (x 0) * (φ₀ x * dφ₀ x)|) atTop (𝓝 0) := by
        refine squeeze_zero (fun n => abs_nonneg _) (fun n => ?_)
          (by simpa only [mul_zero, zero_mul] using (hinv.const_mul L₁).mul_const |φ₀ x * dφ₀ x|)
        rw [abs_mul, abs_mul, abs_of_nonneg (rightCut_nonneg n (x 0))]
        have h1 : rightCut n (x 0) * |xDerivRightCut n (x 0)| ≤ L₁ * invCutScale n := by
          calc rightCut n (x 0) * |xDerivRightCut n (x 0)|
              ≤ 1 * (L₁ * invCutScale n) :=
                mul_le_mul (rightCut_le_one n (x 0)) (hxderiv_bd n (x 0)) (abs_nonneg _) zero_le_one
            _ = L₁ * invCutScale n := one_mul _
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hsq
  have hlim_C : Tendsto (fun n : ℕ =>
      (1 / 2 : ℝ) * (∫ x : Momentum, xDerivRightCutSqTerm n (x 0) * φ₀ x ^ 2)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (integral_xDerivRightCutSqTerm_mul_sq_tendsto φ₀).const_mul (1 / 2 : ℝ)
  have hsum := ((hlim_A.add hlim_B).add hlim_C).const_mul (2 * Real.pi)
  simpa only [add_zero, cutWedgeModularEnergy] using hsum

private theorem fourierInv_fourierInv_schwartz_local (h : SchwartzMap Position ℂ) (x : Position) :
    fourierInv (fourierInv h) x = h (-x) := by
  have h1 : fourierInv (fourierInv h) x = fourier (fourierInv h) (-x) := by
    simp only [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq',
      Real.fourier_eq']
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [inner_neg_right]
    have heq : (-2 * Real.pi * -inner ℝ y x) = 2 * Real.pi * inner ℝ y x := by ring
    rw [heq]
  rw [h1]
  exact congrFun (congrArg DFunLike.coe (FourierTransform.fourier_fourierInv_eq h)) (-x)

private theorem fourier_neg_eq_fourierInv_local (h : SchwartzMap Position ℂ) (ξ : Position) :
    fourier (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (LinearIsometryEquiv.neg ℝ (E := Position)).toContinuousLinearEquiv h) ξ =
      fourierInv h ξ := by
  have hfun : (⇑(SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := Position)).toContinuousLinearEquiv h) : Position → ℂ) =
      (⇑h) ∘ (LinearIsometryEquiv.neg ℝ (E := Position)) := by funext x; simp
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, hfun, Real.fourier_comp_linearIsometry]
  simp only [Real.fourier_eq', Real.fourierInv_eq', LinearIsometryEquiv.coe_neg, inner_neg_right]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  have heq : (-2 * Real.pi * -inner ℝ v ξ) = 2 * Real.pi * inner ℝ v ξ := by ring
  rw [heq]

private theorem lineDeriv_fourierInv_local (μ : Fin 4) (f : SchwartzSpace4) (ξ : Position) :
    fderiv ℝ (fourierInv (toComplexSchwartz f) : Position → ℂ) ξ
        (EuclideanSpace.single μ (1 : ℝ)) =
      (2 * (Real.pi : ℂ) * Complex.I) *
        fourierInv (toComplexSchwartz (coordMul μ f)) ξ := by
  let g : SchwartzMap Position ℂ := fourierInv (toComplexSchwartz f)
  let e : Position := EuclideanSpace.single μ (1 : ℝ)
  have hg_tg : (fun x : Position => inner ℝ x e).HasTemperateGrowth :=
    ((innerSL ℝ).flip e).hasTemperateGrowth
  let negEquiv : Position ≃L[ℝ] Position :=
    (LinearIsometryEquiv.neg ℝ (E := Position)).toContinuousLinearEquiv
  let hNeg : SchwartzMap Position ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ negEquiv (toComplexSchwartz (coordMul μ f))
  have hinv_eq : fourierInv (∂_{e} g) = (2 * (Real.pi : ℂ) * Complex.I) • hNeg := by
    ext x
    rw [SchwartzMap.fourierInv_lineDerivOp_eq]
    simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg_tg, smul_eq_mul]
    have hinner : inner ℝ x e = x μ := by
      simpa only [e, one_mul, conj_trivial] using EuclideanSpace.inner_single_right μ (1 : ℝ) x
    have hgg : fourierInv g x = toComplexSchwartz f (-x) :=
      fourierInv_fourierInv_schwartz_local (toComplexSchwartz f) x
    have hneg_val : hNeg x = ((coordMul μ f (-x) : ℝ) : ℂ) := rfl
    rw [hinner, hgg, hneg_val, coordMul_apply, Complex.real_smul]
    change -(2 * (Real.pi : ℂ) * Complex.I) * ((x μ : ℂ) * (f (-x) : ℂ)) =
      (2 * (Real.pi : ℂ) * Complex.I) * ((((-x) μ * f (-x) : ℝ) : ℂ))
    simp only [PiLp.neg_apply, Complex.ofReal_mul, Complex.ofReal_neg]; ring
  have hf_eq := congrArg (fun q : SchwartzMap Position ℂ => fourier q ξ) hinv_eq
  rw [FourierTransform.fourier_fourierInv_eq, FourierTransform.fourier_smul, smul_apply,
    fourier_neg_eq_fourierInv_local] at hf_eq
  simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul] using hf_eq

private theorem fourierInv_coordMul_coordDeriv_local (μ ν : Fin 4) (hμν : μ ≠ ν)
    (f : SchwartzSpace4) (ξ : Position) :
    fourierInv (toComplexSchwartz (coordMul μ (PauliJordan.coordinateDeriv ν f))) ξ =
      -(ξ ν : ℂ) *
        fderiv ℝ (fourierInv (toComplexSchwartz f) : Position → ℂ) ξ
          (EuclideanSpace.single μ (1 : ℝ)) := by
  let eμ : Position := EuclideanSpace.single μ (1 : ℝ)
  let eν : Position := EuclideanSpace.single ν (1 : ℝ)
  have hlin := lineDeriv_fourierInv_local μ (PauliJordan.coordinateDeriv ν f) ξ
  have hfun : (fourierInv (toComplexSchwartz (PauliJordan.coordinateDeriv ν f)) : Position → ℂ) =
      fun ζ => (-(2 * (Real.pi : ℂ) * Complex.I) * (ζ ν : ℂ)) *
        fourierInv (toComplexSchwartz f) ζ := by
    funext ζ
    have hg : (fun x : Position => inner ℝ x eν).HasTemperateGrowth :=
      ((innerSL ℝ).flip eν).hasTemperateGrowth
    change fourierInv (toComplexSchwartz (∂_{eν} f)) ζ = _
    rw [PauliJordan.toComplex_lineDeriv, SchwartzMap.fourierInv_lineDerivOp_eq]
    simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul]
    have hinner : inner ℝ ζ eν = ζ ν := by
      simpa only [eν, one_mul, conj_trivial] using EuclideanSpace.inner_single_right ν (1 : ℝ) ζ
    rw [hinner, Complex.real_smul, ← mul_assoc]
  have hfd : fderiv ℝ
      (fourierInv (toComplexSchwartz (PauliJordan.coordinateDeriv ν f)) : Position → ℂ) ξ eμ =
      (-(2 * (Real.pi : ℂ) * Complex.I) * (ξ ν : ℂ)) *
        fderiv ℝ (fourierInv (toComplexSchwartz f) : Position → ℂ) ξ eμ := by
    rw [hfun]
    have h1 : HasFDerivAt (fun ζ : Position => -(2 * (Real.pi : ℂ) * Complex.I) * (ζ ν : ℂ))
        ((-(2 * (Real.pi : ℂ) * Complex.I)) •
          (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) ν))) ξ :=
      ((Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) ν)).hasFDerivAt).const_mul _
    have h2 : HasFDerivAt (fourierInv (toComplexSchwartz f) : Position → ℂ)
        (fderiv ℝ (fourierInv (toComplexSchwartz f) : Position → ℂ) ξ) ξ :=
      ((fourierInv (toComplexSchwartz f)).smooth'.differentiable (by simp) ξ).hasFDerivAt
    have hm := (h1.fun_mul h2).fderiv
    have happ := congrArg (fun L : Position →L[ℝ] ℂ => L eμ) hm
    have heμ : eμ ν = 0 := by simp [eμ, hμν.symm]
    change fderiv ℝ (fun ζ : Position => -(2 * (Real.pi : ℂ) * Complex.I) * (ζ ν : ℂ) *
        fourierInv (toComplexSchwartz f) ζ) ξ eμ = _ at happ
    simpa [heμ] using happ
  rw [hfd] at hlin
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  apply mul_left_cancel₀ hc
  linear_combination -hlin

private theorem restriction_boostDerivTestFn_eq (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (p : Momentum) :
    massShellRestrictionFn m hm (boostDerivTestFn f) p =
      -((onShellEnergy m hm p : ℝ) : ℂ) *
        fderiv ℝ (massShellRestrictionSchwartz m hm f : Momentum → ℂ) p
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
  let ξ : Position := massShellEmbed m hm p
  let e₀ : Momentum := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have htoC : toComplexSchwartz (boostDerivTestFn f) =
      toComplexSchwartz (coordMul 1 (PauliJordan.coordinateDeriv 0 f)) +
        toComplexSchwartz (coordMul 0 (PauliJordan.coordinateDeriv 1 f)) := by
    ext x
    change ((coordMul 1 (PauliJordan.coordinateDeriv 0 f) x +
      coordMul 0 (PauliJordan.coordinateDeriv 1 f) x : ℝ) : ℂ) = _
    rw [Complex.ofReal_add]; rfl
  have hboost : massShellRestrictionFn m hm (boostDerivTestFn f) p =
      -(fderiv ℝ (fourierInv (toComplexSchwartz f) : Position → ℂ) ξ
          (WithLp.toLp 2 ![ξ 1, ξ 0, 0, 0])) := by
    unfold massShellRestrictionFn
    rw [htoC, FourierTransform.fourierInv_add, add_apply,
      fourierInv_coordMul_coordDeriv_local 1 0 (by decide) f ξ,
      fourierInv_coordMul_coordDeriv_local 0 1 (by decide) f ξ]
    have hv : (WithLp.toLp 2 ![ξ 1, ξ 0, 0, 0] : Position) =
        ξ 1 • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
          ξ 0 • EuclideanSpace.single (1 : Fin 4) (1 : ℝ) := by
      ext i; fin_cases i <;> simp
    rw [hv, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]; ring
  have hω_deriv : fderiv ℝ (onShellEnergy m hm) p e₀ = p 0 / onShellEnergy m hm p := by
    have hnorm : HasFDerivAt (fun q : Momentum => ‖q‖ ^ 2 + m ^ 2)
        ((2 : ℕ) • innerSL ℝ p) p := by
      simpa only [add_zero] using
        (hasStrictFDerivAt_norm_sq p).hasFDerivAt.fun_add (hasFDerivAt_const (m ^ 2) p)
    have hsq := (Real.hasDerivAt_sqrt (by positivity : ‖p‖ ^ 2 + m ^ 2 ≠ 0)).comp_hasFDerivAt
      p hnorm
    have happ := congrArg (fun L : Momentum →L[ℝ] ℝ => L e₀) hsq.fderiv
    change fderiv ℝ (onShellEnergy m hm) p e₀ =
      (1 / (2 * onShellEnergy m hm p)) * ((2 : ℕ) • inner ℝ p e₀) at happ
    have hi : inner ℝ p e₀ = p 0 := by
      simpa only [e₀, one_mul, conj_trivial] using EuclideanSpace.inner_single_right 0 (1 : ℝ) p
    rw [happ, hi, nsmul_eq_mul, Nat.cast_ofNat]
    have hω : onShellEnergy m hm p ≠ 0 := (onShellEnergy_pos m hm p).ne'
    field_simp [hω]
  have hembed_diff : DifferentiableAt ℝ (massShellEmbed m hm) p :=
    (massShellEmbed_contDiff m hm).differentiable (by simp) p
  have hembed_deriv : fderiv ℝ (massShellEmbed m hm) p e₀ =
      (onShellEnergy m hm p)⁻¹ • WithLp.toLp 2 ![ξ 1, ξ 0, 0, 0] := by
    have hpi : HasFDerivAt (fun q : Momentum => WithLp.ofLp (massShellEmbed m hm q))
        (ContinuousLinearMap.pi fun i : Fin 4 =>
          Fin.cases (fderiv ℝ (onShellEnergy m hm) p)
            (fun j : Fin 3 => EuclideanSpace.proj (𝕜 := ℝ) j) i) p := by
      rw [hasFDerivAt_pi]
      intro i
      refine Fin.cases ?_ ?_ i
      · exact ((onShellEnergy_contDiff m hm).differentiable (by simp) p).hasFDerivAt
      · intro j; exact (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
    have hcomp :=
      ((WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt).comp p hpi
    have hval := congrArg (fun L : Momentum →L[ℝ] Position => L e₀) hcomp.fderiv
    change fderiv ℝ (massShellEmbed m hm) p e₀ = _ at hval
    rw [hval]
    apply WithLp.ofLp_injective 2
    ext i
    have hω : onShellEnergy m hm p ≠ 0 := (onShellEnergy_pos m hm p).ne'
    fin_cases i
    · change fderiv ℝ (onShellEnergy m hm) p e₀ = (onShellEnergy m hm p)⁻¹ * p 0
      rw [hω_deriv, div_eq_inv_mul]
    · change (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) e₀ =
        (onShellEnergy m hm p)⁻¹ * onShellEnergy m hm p
      simp [e₀, inv_mul_cancel₀ hω]
    · change (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) e₀ = (onShellEnergy m hm p)⁻¹ * 0
      simp [e₀]
    · change (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) e₀ = (onShellEnergy m hm p)⁻¹ * 0
      simp [e₀]
  have hfun : (massShellRestrictionSchwartz m hm f : Momentum → ℂ) =
      (fourierInv (toComplexSchwartz f) : Position → ℂ) ∘ massShellEmbed m hm := by
    funext q; exact massShellRestrictionSchwartz_eq m hm f q
  have hchain : fderiv ℝ (massShellRestrictionSchwartz m hm f : Momentum → ℂ) p e₀ =
      fderiv ℝ (fourierInv (toComplexSchwartz f) : Position → ℂ) ξ
        (fderiv ℝ (massShellEmbed m hm) p e₀) := by
    rw [hfun]
    have hd1 : DifferentiableAt ℝ (fourierInv (toComplexSchwartz f) : Position → ℂ) ξ :=
      (fourierInv (toComplexSchwartz f)).smooth'.differentiable (by simp) ξ
    rw [fderiv_comp p hd1 hembed_diff, ContinuousLinearMap.comp_apply]
  rw [hboost, hchain, hembed_deriv, map_smul, Complex.real_smul]
  have hω : (onShellEnergy m hm p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm p).ne'
  push_cast
  field_simp [hω]

private theorem fderiv_spatialInverseFourier_zero (u : PauliJordan.SpatialSchwartz)
    (p : Momentum) :
    fderiv ℝ (PauliJordan.spatialInverseFourier u : Momentum → ℂ) p
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
      (2 * (Real.pi : ℂ) * Complex.I) *
        PauliJordan.spatialInverseFourier
          (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => x 0) u) p := by
  let uC : SchwartzMap Momentum ℂ := SchwartzMap.postcompCLM Complex.ofRealCLM u
  let g : SchwartzMap Momentum ℂ := fourierInv uC
  let e : Momentum := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hg_tg : (fun x : Momentum => inner ℝ x e).HasTemperateGrowth :=
    ((innerSL ℝ).flip e).hasTemperateGrowth
  have hx0_tg : (fun x : Momentum => x 0).HasTemperateGrowth :=
    (EuclideanSpace.proj (0 : Fin 3)).hasTemperateGrowth
  let negEquiv : Momentum ≃L[ℝ] Momentum :=
    (LinearIsometryEquiv.neg ℝ (E := Momentum)).toContinuousLinearEquiv
  let uX : PauliJordan.SpatialSchwartz := SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => x 0) u
  let uXC : SchwartzMap Momentum ℂ := SchwartzMap.postcompCLM Complex.ofRealCLM uX
  let hNeg : SchwartzMap Momentum ℂ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ negEquiv uXC
  have hff (q : Momentum) : fourierInv g q = uC (-q) := by
    have h1 : fourierInv g q = fourier g (-q) := by
      simp only [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq',
        Real.fourier_eq']
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [inner_neg_right]
      have heq : (-2 * Real.pi * -inner ℝ y q) = 2 * Real.pi * inner ℝ y q := by ring
      rw [heq]
    rw [h1]
    exact congrFun (congrArg DFunLike.coe (FourierTransform.fourier_fourierInv_eq uC)) (-q)
  have hneg_eq : fourier hNeg p = fourierInv uXC p := by
    have hfun : (⇑hNeg : Momentum → ℂ) = (⇑uXC) ∘ (LinearIsometryEquiv.neg ℝ (E := Momentum)) := by
      funext x; simp [hNeg, negEquiv]
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, hfun,
      Real.fourier_comp_linearIsometry]
    simp only [Real.fourier_eq', Real.fourierInv_eq', LinearIsometryEquiv.coe_neg, inner_neg_right]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp only
    have heq : (-2 * Real.pi * -inner ℝ v p) = 2 * Real.pi * inner ℝ v p := by ring
    rw [heq]
  have hinv_eq : fourierInv (∂_{e} g) = (2 * (Real.pi : ℂ) * Complex.I) • hNeg := by
    ext x
    rw [SchwartzMap.fourierInv_lineDerivOp_eq]
    simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg_tg, smul_eq_mul]
    have hinner : inner ℝ x e = x 0 := by
      simpa only [e, one_mul, conj_trivial] using EuclideanSpace.inner_single_right 0 (1 : ℝ) x
    have hneg_val : hNeg x = ((uX (-x) : ℝ) : ℂ) := rfl
    have huX : uX (-x) = (-x) 0 * u (-x) := by
      dsimp only [uX]; rw [SchwartzMap.smulLeftCLM_apply_apply hx0_tg]; rfl
    rw [hinner, hff x, hneg_val, huX, Complex.real_smul]
    change -(2 * (Real.pi : ℂ) * Complex.I) * ((x 0 : ℂ) * (u (-x) : ℂ)) =
      (2 * (Real.pi : ℂ) * Complex.I) * ((((-x) 0 * u (-x) : ℝ) : ℂ))
    simp only [PiLp.neg_apply, Complex.ofReal_mul, Complex.ofReal_neg]; ring
  have hf_eq := congrArg (fun q : SchwartzMap Momentum ℂ => fourier q p) hinv_eq
  rw [FourierTransform.fourier_fourierInv_eq, FourierTransform.fourier_smul, smul_apply,
    hneg_eq] at hf_eq
  have hf_eq' : fderiv ℝ (g : Momentum → ℂ) p e =
      (2 * (Real.pi : ℂ) * Complex.I) * fourierInv uXC p := by
    simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul] using hf_eq
  exact hf_eq'

private theorem spatialInverseFourier_x0_deriv_identity (u : PauliJordan.SpatialSchwartz)
    (p : Momentum) :
    PauliJordan.spatialInverseFourier u p +
      (2 * (Real.pi : ℂ) * Complex.I * (p 0 : ℂ)) *
        PauliJordan.spatialInverseFourier
          (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => x 0) u) p =
      -(PauliJordan.spatialInverseFourier
        (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => x 0)
          (PauliJordan.spatialCoordinateDeriv 0 u)) p) := by
  have hx0_tg : (fun x : Momentum => x 0).HasTemperateGrowth :=
    (EuclideanSpace.proj (0 : Fin 3)).hasTemperateGrowth
  have hprod : PauliJordan.spatialCoordinateDeriv 0
        (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => x 0) u) =
      u + SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => x 0)
        (PauliJordan.spatialCoordinateDeriv 0 u) := by
    ext x
    change PauliJordan.spatialCoordinateDeriv 0
      (SchwartzMap.smulLeftCLM ℝ (fun y : Momentum => id (y 0)) u) x = _
    rw [spatialCoordinateDeriv_zero_mul_x0 id
      (ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth u x, deriv_id (x 0), one_mul]
    simp only [add_apply, SchwartzMap.smulLeftCLM_apply_apply hx0_tg, smul_eq_mul, id_eq]
  have h1 := PauliJordan.spatialInverseFourier_coordinateDeriv 0
    (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => x 0) u) p
  rw [hprod, map_add, add_apply] at h1
  linear_combination h1

private theorem omega_mul_fderiv_omega_spatialInverseFourier (m : ℝ) (hm : 0 < m)
    (u : PauliJordan.SpatialSchwartz) (p : Momentum) :
    ((onShellEnergy m hm p : ℝ) : ℂ) *
      fderiv ℝ (fun q : Momentum =>
        (onShellEnergy m hm q : ℂ) * PauliJordan.spatialInverseFourier u q) p
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
      -((p 0 : ℝ) : ℂ) *
        PauliJordan.spatialInverseFourier
          (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => x 0)
            (PauliJordan.spatialCoordinateDeriv 0 u)) p +
      (2 * (Real.pi : ℂ) * Complex.I) *
        (((p 1 ^ 2 + p 2 ^ 2 + m ^ 2 : ℝ) : ℂ) *
          PauliJordan.spatialInverseFourier
            (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => x 0) u) p) := by
  let e₀ : Momentum := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hω_deriv : fderiv ℝ (onShellEnergy m hm) p e₀ = p 0 / onShellEnergy m hm p := by
    have hnorm : HasFDerivAt (fun q : Momentum => ‖q‖ ^ 2 + m ^ 2)
        ((2 : ℕ) • innerSL ℝ p) p := by
      simpa only [add_zero] using
        (hasStrictFDerivAt_norm_sq p).hasFDerivAt.fun_add (hasFDerivAt_const (m ^ 2) p)
    have hsq := (Real.hasDerivAt_sqrt (by positivity : ‖p‖ ^ 2 + m ^ 2 ≠ 0)).comp_hasFDerivAt
      p hnorm
    have happ := congrArg (fun L : Momentum →L[ℝ] ℝ => L e₀) hsq.fderiv
    change fderiv ℝ (onShellEnergy m hm) p e₀ =
      (1 / (2 * onShellEnergy m hm p)) * ((2 : ℕ) • inner ℝ p e₀) at happ
    have hi : inner ℝ p e₀ = p 0 := by
      simpa only [e₀, one_mul, conj_trivial] using EuclideanSpace.inner_single_right 0 (1 : ℝ) p
    rw [happ, hi, nsmul_eq_mul, Nat.cast_ofNat]
    have hω : onShellEnergy m hm p ≠ 0 := (onShellEnergy_pos m hm p).ne'
    field_simp [hω]
  have hdω : HasFDerivAt (fun q : Momentum => (onShellEnergy m hm q : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (onShellEnergy m hm) p)) p :=
    Complex.ofRealCLM.hasFDerivAt.comp p
      ((onShellEnergy_contDiff m hm).differentiable (by simp) p).hasFDerivAt
  have hdu : HasFDerivAt (PauliJordan.spatialInverseFourier u : Momentum → ℂ)
      (fderiv ℝ (PauliJordan.spatialInverseFourier u : Momentum → ℂ) p) p :=
    ((PauliJordan.spatialInverseFourier u).smooth'.differentiable (by simp) p).hasFDerivAt
  have hprod := congrArg (fun L : Momentum →L[ℝ] ℂ => L e₀) (hdω.fun_mul hdu).fderiv
  have hprod' : fderiv ℝ (fun q : Momentum =>
      (onShellEnergy m hm q : ℂ) * PauliJordan.spatialInverseFourier u q) p e₀ =
    (onShellEnergy m hm p : ℂ) *
        fderiv ℝ (PauliJordan.spatialInverseFourier u : Momentum → ℂ) p e₀ +
      ((fderiv ℝ (onShellEnergy m hm) p e₀ : ℝ) : ℂ) *
        PauliJordan.spatialInverseFourier u p := by
    simpa [mul_comm] using hprod
  rw [hprod', hω_deriv, fderiv_spatialInverseFourier_zero u p]
  have hω_sq : (onShellEnergy m hm p : ℂ) ^ 2 =
      ((p 0 : ℂ) ^ 2 + ((p 1 ^ 2 + p 2 ^ 2 + m ^ 2 : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_pow, onShellEnergy, Real.sq_sqrt (by positivity),
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    push_cast; ring
  have hω_ne : (onShellEnergy m hm p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm p).ne'
  have hid := spatialInverseFourier_x0_deriv_identity u p
  have hmul : ((onShellEnergy m hm p : ℝ) : ℂ) *
      ((onShellEnergy m hm p : ℂ) *
        ((2 * (Real.pi : ℂ) * Complex.I) *
          PauliJordan.spatialInverseFourier
            (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => x 0) u) p) +
        ((p 0 / onShellEnergy m hm p : ℝ) : ℂ) * PauliJordan.spatialInverseFourier u p) =
      (p 0 : ℂ) * (PauliJordan.spatialInverseFourier u p +
        (2 * (Real.pi : ℂ) * Complex.I * (p 0 : ℂ)) *
          PauliJordan.spatialInverseFourier
            (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => x 0) u) p) +
      (2 * (Real.pi : ℂ) * Complex.I) *
        (((p 1 ^ 2 + p 2 ^ 2 + m ^ 2 : ℝ) : ℂ) *
          PauliJordan.spatialInverseFourier
            (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => x 0) u) p) := by
    rw [Complex.ofReal_div]
    have hc1 : ((onShellEnergy m hm p : ℝ) : ℂ) * ((p 0 : ℂ) / (onShellEnergy m hm p : ℂ)) =
        (p 0 : ℂ) := mul_div_cancel₀ _ hω_ne
    linear_combination ((2 * (Real.pi : ℂ) * Complex.I) *
      PauliJordan.spatialInverseFourier
        (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => x 0) u) p) * hω_sq +
      PauliJordan.spatialInverseFourier u p * hc1
  rw [hmul, hid]; ring

private theorem l2_spatialInverseFourier_eq (u : PauliJordan.SpatialSchwartz) :
    (∫ p : Momentum, ‖PauliJordan.spatialInverseFourier u p‖ ^ 2) =
      ∫ x : Momentum, u x ^ 2 := by
  have hP := SchwartzMap.integral_norm_sq_fourierInv
    (SchwartzMap.postcompCLM Complex.ofRealCLM u)
  have heq : ∀ p : Momentum, PauliJordan.spatialInverseFourier u p =
      fourierInv (SchwartzMap.postcompCLM Complex.ofRealCLM u) p := fun _ => rfl
  simp_rw [heq]
  rw [hP]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change ‖(u x : ℂ)‖ ^ 2 = u x ^ 2
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem l2_coord_spatialInverseFourier_eq (j : Fin 3) (u : PauliJordan.SpatialSchwartz) :
    (∫ p : Momentum, (p j) ^ 2 * ‖PauliJordan.spatialInverseFourier u p‖ ^ 2) =
      (1 / (4 * Real.pi ^ 2)) *
        ∫ x : Momentum, PauliJordan.spatialCoordinateDeriv j u x ^ 2 := by
  rw [← l2_spatialInverseFourier_eq (PauliJordan.spatialCoordinateDeriv j u), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [PauliJordan.spatialInverseFourier_coordinateDeriv j u p, norm_mul, norm_mul,
    norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, mul_pow, mul_pow,
    mul_pow, sq_abs]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  ring

private theorem x0RightCut_energy_bdd (m : ℝ) (hm : 0 < m)
    (ψ : PauliJordan.SpatialSchwartz) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (∫ p : Momentum, onShellEnergy m hm p *
        ‖PauliJordan.spatialInverseFourier
          (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => x 0 * rightCut n (x 0)) ψ) p‖ ^ 2) ≤
      C := by
  obtain ⟨L₁, _, hL₁, _, hb1, _, _, _⟩ := exists_smoothTransition_deriv_bounds
  have hx0_tg : (fun x : Momentum => x 0).HasTemperateGrowth :=
    (EuclideanSpace.proj (0 : Fin 3)).hasTemperateGrowth
  let xψ : PauliJordan.SpatialSchwartz := SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => x 0) ψ
  let xd0ψ : PauliJordan.SpatialSchwartz :=
    SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => x 0) (PauliJordan.spatialCoordinateDeriv 0 ψ)
  let xd1ψ : PauliJordan.SpatialSchwartz :=
    SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => x 0) (PauliJordan.spatialCoordinateDeriv 1 ψ)
  let xd2ψ : PauliJordan.SpatialSchwartz :=
    SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => x 0) (PauliJordan.spatialCoordinateDeriv 2 ψ)
  have hsq_int (h : PauliJordan.SpatialSchwartz) : Integrable (fun x : Momentum => h x ^ 2) := by
    have hm2 : MemLp h 2 volume := h.memLp 2 (by norm_num) volume
    refine (hm2.integrable_norm_rpow (by norm_num) (by norm_num)).congr
      (Filter.Eventually.of_forall fun x => ?_)
    dsimp only; rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  let C : ℝ :=
    (1 + m ^ 2) * (∫ x : Momentum, xψ x ^ 2) +
    (1 / (4 * Real.pi ^ 2)) *
      (2 * (1 + L₁) ^ 2 * (∫ x : Momentum, ψ x ^ 2) +
        2 * (∫ x : Momentum, xd0ψ x ^ 2) +
        (∫ x : Momentum, xd1ψ x ^ 2) +
        (∫ x : Momentum, xd2ψ x ^ 2))
  refine ⟨C, by
    have hnn (h : PauliJordan.SpatialSchwartz) : 0 ≤ ∫ x : Momentum, h x ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have h0 := hnn xψ; have h1 := hnn ψ; have h2 := hnn xd0ψ
    have h3 := hnn xd1ψ; have h4 := hnn xd2ψ
    dsimp only [C]; positivity, fun n => ?_⟩
  let kn : ℝ → ℝ := fun r => r * rightCut n r
  have hkn_tg : Function.HasTemperateGrowth kn :=
    (ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth.mul (rightCut_hasTemperateGrowth n)
  have hkn_tg3 : Function.HasTemperateGrowth (fun x : Momentum => kn (x 0)) :=
    hkn_tg.comp (EuclideanSpace.proj (0 : Fin 3)).hasTemperateGrowth
  let un : PauliJordan.SpatialSchwartz :=
    SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => kn (x 0)) ψ
  have hint_g (g : Momentum → ℝ) (hg : Function.HasTemperateGrowth g) :
      Integrable (fun p : Momentum => |g p| * ‖PauliJordan.spatialInverseFourier un p‖ ^ 2) := by
    have htg : Function.HasTemperateGrowth (fun q : Momentum => (g q : ℂ)) :=
      Complex.ofRealCLM.hasTemperateGrowth.comp hg
    have ha : MemLp (SchwartzMap.smulLeftCLM ℂ (fun q => (g q : ℂ))
        (PauliJordan.spatialInverseFourier un)) 2 volume :=
      (SchwartzMap.smulLeftCLM ℂ (fun q => (g q : ℂ))
        (PauliJordan.spatialInverseFourier un)).memLp 2 (by norm_num) volume
    have hb : MemLp (PauliJordan.spatialInverseFourier un) 2 volume :=
      (PauliJordan.spatialInverseFourier un).memLp 2 (by norm_num) volume
    refine (ha.norm.integrable_mul hb.norm).congr (Filter.Eventually.of_forall fun p => ?_)
    change ‖(SchwartzMap.smulLeftCLM ℂ (fun q => (g q : ℂ))
      (PauliJordan.spatialInverseFourier un)) p‖ *
      ‖PauliJordan.spatialInverseFourier un p‖ = _
    rw [SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]; ring
  have hIω : Integrable (fun p : Momentum =>
      onShellEnergy m hm p * ‖PauliJordan.spatialInverseFourier un p‖ ^ 2) :=
    (hint_g (onShellEnergy m hm) (onShellEnergy_hasTemperateGrowth m hm)).congr
      (Filter.Eventually.of_forall fun p => by
        dsimp only; rw [abs_of_pos (onShellEnergy_pos m hm p)])
  have hIc : Integrable (fun p : Momentum =>
      (1 + m ^ 2) * ‖PauliJordan.spatialInverseFourier un p‖ ^ 2) :=
    ((hint_g (fun _ => 1) (Function.HasTemperateGrowth.const 1)).congr
      (Filter.Eventually.of_forall fun _ => by simp)).const_mul (1 + m ^ 2)
  have hIj (j : Fin 3) : Integrable (fun p : Momentum =>
      (p j) ^ 2 * ‖PauliJordan.spatialInverseFourier un p‖ ^ 2) :=
    (hint_g (fun p => (p j) ^ 2)
      ((EuclideanSpace.proj j).hasTemperateGrowth.pow 2)).congr
      (Filter.Eventually.of_forall fun _ => by dsimp only; rw [abs_of_nonneg (sq_nonneg _)])
  have hω_le (p : Momentum) :
      onShellEnergy m hm p ≤ (1 + m ^ 2) + (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 := by
    have hsq : onShellEnergy m hm p ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 + m ^ 2 := by
      rw [onShellEnergy, Real.sq_sqrt (by positivity), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [onShellEnergy_pos m hm p, sq_nonneg (onShellEnergy m hm p - 1)]
  have hdom :
      (∫ p : Momentum, onShellEnergy m hm p * ‖PauliJordan.spatialInverseFourier un p‖ ^ 2) ≤
      (1 + m ^ 2) * (∫ p : Momentum, ‖PauliJordan.spatialInverseFourier un p‖ ^ 2) +
      (∫ p : Momentum, (p 0) ^ 2 * ‖PauliJordan.spatialInverseFourier un p‖ ^ 2) +
      (∫ p : Momentum, (p 1) ^ 2 * ‖PauliJordan.spatialInverseFourier un p‖ ^ 2) +
      (∫ p : Momentum, (p 2) ^ 2 * ‖PauliJordan.spatialInverseFourier un p‖ ^ 2) := by
    have hI01 : Integrable (fun p : Momentum =>
        (1 + m ^ 2) * ‖PauliJordan.spatialInverseFourier un p‖ ^ 2 +
          (p 0) ^ 2 * ‖PauliJordan.spatialInverseFourier un p‖ ^ 2) := hIc.add (hIj 0)
    have hI012 : Integrable (fun p : Momentum =>
        (1 + m ^ 2) * ‖PauliJordan.spatialInverseFourier un p‖ ^ 2 +
          (p 0) ^ 2 * ‖PauliJordan.spatialInverseFourier un p‖ ^ 2 +
          (p 1) ^ 2 * ‖PauliJordan.spatialInverseFourier un p‖ ^ 2) := hI01.add (hIj 1)
    have hIall : Integrable (fun p : Momentum =>
        (1 + m ^ 2) * ‖PauliJordan.spatialInverseFourier un p‖ ^ 2 +
          (p 0) ^ 2 * ‖PauliJordan.spatialInverseFourier un p‖ ^ 2 +
          (p 1) ^ 2 * ‖PauliJordan.spatialInverseFourier un p‖ ^ 2 +
          (p 2) ^ 2 * ‖PauliJordan.spatialInverseFourier un p‖ ^ 2) := hI012.add (hIj 2)
    have hsum_eq :
        (∫ p : Momentum,
          ((1 + m ^ 2) * ‖PauliJordan.spatialInverseFourier un p‖ ^ 2 +
            (p 0) ^ 2 * ‖PauliJordan.spatialInverseFourier un p‖ ^ 2 +
            (p 1) ^ 2 * ‖PauliJordan.spatialInverseFourier un p‖ ^ 2 +
            (p 2) ^ 2 * ‖PauliJordan.spatialInverseFourier un p‖ ^ 2)) =
        (1 + m ^ 2) * (∫ p : Momentum, ‖PauliJordan.spatialInverseFourier un p‖ ^ 2) +
        (∫ p : Momentum, (p 0) ^ 2 * ‖PauliJordan.spatialInverseFourier un p‖ ^ 2) +
        (∫ p : Momentum, (p 1) ^ 2 * ‖PauliJordan.spatialInverseFourier un p‖ ^ 2) +
        (∫ p : Momentum, (p 2) ^ 2 * ‖PauliJordan.spatialInverseFourier un p‖ ^ 2) := by
      rw [integral_add hI012 (hIj 2), integral_add hI01 (hIj 1), integral_add hIc (hIj 0),
        integral_const_mul]
    rw [← hsum_eq]
    refine integral_mono hIω hIall fun p => ?_
    have h0 := hω_le p
    nlinarith [sq_nonneg ‖PauliJordan.spatialInverseFourier un p‖]
  have hL2_0 : (∫ x : Momentum, un x ^ 2) ≤ ∫ x : Momentum, xψ x ^ 2 := by
    refine integral_mono (hsq_int un) (hsq_int xψ) fun x => ?_
    have hu : un x = x 0 * rightCut n (x 0) * ψ x := by
      dsimp only [un, kn]; rw [SchwartzMap.smulLeftCLM_apply_apply hkn_tg3]; rfl
    have hx : xψ x = x 0 * ψ x := by
      dsimp only [xψ]; rw [SchwartzMap.smulLeftCLM_apply_apply hx0_tg]; rfl
    rw [hu, hx]
    have hr : rightCut n (x 0) ^ 2 ≤ 1 := by
      nlinarith [rightCut_nonneg n (x 0), rightCut_le_one n (x 0)]
    have heq : (x 0 * rightCut n (x 0) * ψ x) ^ 2 = rightCut n (x 0) ^ 2 * (x 0 * ψ x) ^ 2 := by
      ring
    rw [heq]; nlinarith [sq_nonneg (x 0 * ψ x)]
  have hL2_d0 : (∫ x : Momentum, PauliJordan.spatialCoordinateDeriv 0 un x ^ 2) ≤
      2 * (1 + L₁) ^ 2 * (∫ x : Momentum, ψ x ^ 2) + 2 * (∫ x : Momentum, xd0ψ x ^ 2) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hsq_int ψ).const_mul _) ((hsq_int xd0ψ).const_mul _)]
    refine integral_mono (hsq_int _) (((hsq_int ψ).const_mul _).add ((hsq_int xd0ψ).const_mul _))
      fun x => ?_
    rw [spatialCoordinateDeriv_zero_mul_x0 kn hkn_tg ψ x]
    have hdk : deriv kn (x 0) = rightCut n (x 0) + xDerivRightCut n (x 0) := by
      have hd1 : HasDerivAt (fun r : ℝ => r) 1 (x 0) := hasDerivAt_id (x 0)
      have hd2 : HasDerivAt (rightCut n) (deriv (rightCut n) (x 0)) (x 0) :=
        ((rightCut_contDiff n).differentiable (by simp) (x 0)).hasDerivAt
      have hmul := (hd1.mul hd2).deriv
      change deriv kn (x 0) = 1 * rightCut n (x 0) + x 0 * deriv (rightCut n) (x 0) at hmul
      rw [hmul, one_mul]; rfl
    have habs_dk : |deriv kn (x 0)| ≤ 1 + L₁ := by
      rw [hdk]
      have h1 : |rightCut n (x 0)| ≤ 1 := by
        rw [abs_of_nonneg (rightCut_nonneg n (x 0))]; exact rightCut_le_one n (x 0)
      have h2 : |xDerivRightCut n (x 0)| ≤ L₁ := by
        rw [xDerivRightCut_eq]
        split_ifs
        · rw [abs_zero]; exact hL₁
        · rw [abs_mul, abs_of_nonneg (invCutScale_nonneg n)]
          have hle1 : invCutScale n ≤ 1 := by
            unfold invCutScale; exact inv_le_one_of_one_le₀ (by linarith [cutScale_ge_two n])
          calc |deriv Real.smoothTransition (cutLogArg n (x 0))| * invCutScale n
              ≤ L₁ * 1 := mul_le_mul (hb1 _) hle1 (invCutScale_nonneg n) hL₁
            _ = L₁ := mul_one _
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    have hxd : xd0ψ x = x 0 * PauliJordan.spatialCoordinateDeriv 0 ψ x := by
      dsimp only [xd0ψ]; rw [SchwartzMap.smulLeftCLM_apply_apply hx0_tg]; rfl
    have hsq1 : (deriv kn (x 0) * ψ x + kn (x 0) * PauliJordan.spatialCoordinateDeriv 0 ψ x) ^ 2 ≤
        2 * (deriv kn (x 0) * ψ x) ^ 2 +
          2 * (kn (x 0) * PauliJordan.spatialCoordinateDeriv 0 ψ x) ^ 2 := by
      nlinarith [sq_nonneg (deriv kn (x 0) * ψ x -
        kn (x 0) * PauliJordan.spatialCoordinateDeriv 0 ψ x)]
    have hdk_sq : deriv kn (x 0) ^ 2 ≤ (1 + L₁) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs_dk 2
    have hr_sq : rightCut n (x 0) ^ 2 ≤ 1 := by
      nlinarith [rightCut_nonneg n (x 0), rightCut_le_one n (x 0)]
    have hkn_eq : (kn (x 0) * PauliJordan.spatialCoordinateDeriv 0 ψ x) ^ 2 =
        rightCut n (x 0) ^ 2 * xd0ψ x ^ 2 := by
      rw [hxd]; dsimp only [kn]; ring
    rw [hkn_eq] at hsq1
    nlinarith [sq_nonneg (ψ x), sq_nonneg (xd0ψ x)]
  have hL2_dj (j : Fin 3) (hj : j ≠ 0) :
      (∫ x : Momentum, PauliJordan.spatialCoordinateDeriv j un x ^ 2) ≤
        ∫ x : Momentum,
          (SchwartzMap.smulLeftCLM ℝ (fun y : Momentum => y 0)
            (PauliJordan.spatialCoordinateDeriv j ψ)) x ^ 2 := by
    refine integral_mono (hsq_int _) (hsq_int _) fun x => ?_
    dsimp only [un]
    rw [spatialCoordinateDeriv_mul_x0_comm j hj kn hkn_tg ψ,
      SchwartzMap.smulLeftCLM_apply_apply hkn_tg3, SchwartzMap.smulLeftCLM_apply_apply hx0_tg]
    change (x 0 * rightCut n (x 0) * PauliJordan.spatialCoordinateDeriv j ψ x) ^ 2 ≤
      (x 0 * PauliJordan.spatialCoordinateDeriv j ψ x) ^ 2
    have hr_sq : rightCut n (x 0) ^ 2 ≤ 1 := by
      nlinarith [rightCut_nonneg n (x 0), rightCut_le_one n (x 0)]
    have heq : (x 0 * rightCut n (x 0) * PauliJordan.spatialCoordinateDeriv j ψ x) ^ 2 =
        rightCut n (x 0) ^ 2 * (x 0 * PauliJordan.spatialCoordinateDeriv j ψ x) ^ 2 := by ring
    rw [heq]; nlinarith [sq_nonneg (x 0 * PauliJordan.spatialCoordinateDeriv j ψ x)]
  have h1 := hL2_dj 1 (by decide)
  have h2 := hL2_dj 2 (by decide)
  rw [l2_spatialInverseFourier_eq, l2_coord_spatialInverseFourier_eq 0,
    l2_coord_spatialInverseFourier_eq 1, l2_coord_spatialInverseFourier_eq 2] at hdom
  have hpi_nn : 0 ≤ 1 / (4 * Real.pi ^ 2) := by positivity
  have hm_nn : 0 ≤ 1 + m ^ 2 := by positivity
  dsimp only [C]
  nlinarith

private theorem x0RightCut_perpLaplacian_bdd (m : ℝ) (φ : PauliJordan.SpatialSchwartz) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (∫ p : Momentum, (p 1 ^ 2 + p 2 ^ 2 + m ^ 2) ^ 2 *
        ‖PauliJordan.spatialInverseFourier
          (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => x 0 * rightCut n (x 0)) φ) p‖ ^ 2) ≤
      C := by
  let c : ℝ := -(1 / (4 * Real.pi ^ 2))
  let Lφ : PauliJordan.SpatialSchwartz :=
    c • PauliJordan.spatialCoordinateDeriv 1 (PauliJordan.spatialCoordinateDeriv 1 φ) +
      c • PauliJordan.spatialCoordinateDeriv 2 (PauliJordan.spatialCoordinateDeriv 2 φ) +
      (m ^ 2) • φ
  let xLφ : PauliJordan.SpatialSchwartz :=
    SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => x 0) Lφ
  have hx0_tg : (fun x : Momentum => x 0).HasTemperateGrowth :=
    (EuclideanSpace.proj (0 : Fin 3)).hasTemperateGrowth
  have hsq_int (h : PauliJordan.SpatialSchwartz) : Integrable (fun x : Momentum => h x ^ 2) := by
    have hm2 : MemLp h 2 volume := h.memLp 2 (by norm_num) volume
    refine (hm2.integrable_norm_rpow (by norm_num) (by norm_num)).congr
      (Filter.Eventually.of_forall fun x => ?_)
    dsimp only; rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  refine ⟨∫ x : Momentum, xLφ x ^ 2, integral_nonneg fun _ => sq_nonneg _, fun n => ?_⟩
  let kn : ℝ → ℝ := fun r => r * rightCut n r
  have hkn_tg : Function.HasTemperateGrowth kn :=
    (ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth.mul (rightCut_hasTemperateGrowth n)
  have hkn_tg3 : Function.HasTemperateGrowth (fun x : Momentum => kn (x 0)) :=
    hkn_tg.comp (EuclideanSpace.proj (0 : Fin 3)).hasTemperateGrowth
  let un : PauliJordan.SpatialSchwartz :=
    SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => kn (x 0)) φ
  let Lun : PauliJordan.SpatialSchwartz :=
    SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => kn (x 0)) Lφ
  have hLun_eq : Lun =
      c • PauliJordan.spatialCoordinateDeriv 1 (PauliJordan.spatialCoordinateDeriv 1 un) +
      c • PauliJordan.spatialCoordinateDeriv 2 (PauliJordan.spatialCoordinateDeriv 2 un) +
      (m ^ 2) • un := by
    dsimp only [Lun, Lφ, un]
    rw [map_add, map_add, map_smul, map_smul, map_smul,
      ← spatialCoordinateDeriv_mul_x0_comm 1 (by decide) kn hkn_tg,
      ← spatialCoordinateDeriv_mul_x0_comm 1 (by decide) kn hkn_tg,
      ← spatialCoordinateDeriv_mul_x0_comm 2 (by decide) kn hkn_tg,
      ← spatialCoordinateDeriv_mul_x0_comm 2 (by decide) kn hkn_tg]
  have hF_Lun (p : Momentum) :
      PauliJordan.spatialInverseFourier Lun p =
        ((p 1 ^ 2 + p 2 ^ 2 + m ^ 2 : ℝ) : ℂ) * PauliJordan.spatialInverseFourier un p := by
    rw [hLun_eq, map_add, map_add, map_smul, map_smul, map_smul, add_apply, add_apply,
      smul_apply, smul_apply, smul_apply,
      PauliJordan.spatialInverseFourier_coordinateDeriv 1,
      PauliJordan.spatialInverseFourier_coordinateDeriv 1,
      PauliJordan.spatialInverseFourier_coordinateDeriv 2,
      PauliJordan.spatialInverseFourier_coordinateDeriv 2]
    change (c : ℂ) * _ + (c : ℂ) * _ + ((m ^ 2 : ℝ) : ℂ) * _ = _
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    dsimp only [c]
    push_cast
    field_simp [hpi]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hpl : (∫ p : Momentum, (p 1 ^ 2 + p 2 ^ 2 + m ^ 2) ^ 2 *
      ‖PauliJordan.spatialInverseFourier un p‖ ^ 2) = ∫ x : Momentum, Lun x ^ 2 := by
    rw [← l2_spatialInverseFourier_eq Lun]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [hF_Lun p, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
  rw [hpl]
  refine integral_mono (hsq_int Lun) (hsq_int xLφ) fun x => ?_
  dsimp only [Lun, xLφ, kn]
  rw [SchwartzMap.smulLeftCLM_apply_apply hkn_tg3, SchwartzMap.smulLeftCLM_apply_apply hx0_tg]
  change (x 0 * rightCut n (x 0) * Lφ x) ^ 2 ≤ (x 0 * Lφ x) ^ 2
  have hr_sq : rightCut n (x 0) ^ 2 ≤ 1 := by
    nlinarith [rightCut_nonneg n (x 0), rightCut_le_one n (x 0)]
  have heq : (x 0 * rightCut n (x 0) * Lφ x) ^ 2 = rightCut n (x 0) ^ 2 * (x 0 * Lφ x) ^ 2 := by
    ring
  rw [heq]; nlinarith [sq_nonneg (x 0 * Lφ x)]

private theorem xDerivRightCut_halfSobolev_bdd (φ : PauliJordan.SpatialSchwartz) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (∫ p : Momentum, |p 0| *
        ‖PauliJordan.spatialInverseFourier
          (SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => xDerivRightCut n (x 0)) φ) p‖ ^ 2) ≤
      C := by
  obtain ⟨C₁, hC₁, hmul⟩ := halfSobolev_mul_le φ
  obtain ⟨C₂, hC₂, hslob⟩ := slobodeckijFull_xDerivRightCut_bound
  obtain ⟨L₁, _, hL₁, _, hb1, _, _, _⟩ := exists_smoothTransition_deriv_bounds
  refine ⟨C₁ * (C₂ + L₁ ^ 2), by positivity, fun n => ?_⟩
  let u := SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => xDerivRightCut n (x 0)) φ
  have hint : Integrable (fun p : Momentum =>
      |p 0| * ‖PauliJordan.spatialInverseFourier u p‖ ^ 2) := by
    have htg : Function.HasTemperateGrowth (fun q : Momentum => ((q 0 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.hasTemperateGrowth.comp (EuclideanSpace.proj (0 : Fin 3)).hasTemperateGrowth
    have ha : MemLp (SchwartzMap.smulLeftCLM ℂ (fun q : Momentum => ((q 0 : ℝ) : ℂ))
        (PauliJordan.spatialInverseFourier u)) 2 volume :=
      (SchwartzMap.smulLeftCLM ℂ (fun q : Momentum => ((q 0 : ℝ) : ℂ))
        (PauliJordan.spatialInverseFourier u)).memLp 2 (by norm_num) volume
    have hb : MemLp (PauliJordan.spatialInverseFourier u) 2 volume :=
      (PauliJordan.spatialInverseFourier u).memLp 2 (by norm_num) volume
    refine (ha.norm.integrable_mul hb.norm).congr (Filter.Eventually.of_forall fun p => ?_)
    change ‖(SchwartzMap.smulLeftCLM ℂ (fun q : Momentum => ((q 0 : ℝ) : ℂ))
      (PauliJordan.spatialInverseFourier u)) p‖ * ‖PauliJordan.spatialInverseFourier u p‖ = _
    rw [SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]; ring
  have hle1 : invCutScale n ≤ 1 := by
    unfold invCutScale; exact inv_le_one_of_one_le₀ (by linarith [cutScale_ge_two n])
  have hbd := hmul (xDerivRightCut n) (xDerivRightCut_hasTemperateGrowth n) L₁ 1 hL₁ zero_le_one
    (fun r => by
      rw [xDerivRightCut_eq]; split_ifs
      · rw [abs_zero]; exact hL₁
      · rw [abs_mul, abs_of_nonneg (invCutScale_nonneg n)]
        calc |deriv Real.smoothTransition (cutLogArg n r)| * invCutScale n
            ≤ L₁ * 1 := mul_le_mul (hb1 _) hle1 (invCutScale_nonneg n) hL₁
          _ = L₁ := mul_one _)
    (fun r hr => by
      by_cases h0 : r ≤ 0
      · exact xDerivRightCut_eq_zero_of_le n (le_trans h0 (Real.exp_pos _).le)
      · push Not at h0
        rw [abs_of_pos h0] at hr
        exact xDerivRightCut_eq_zero_of_ge n
          (le_trans (Real.exp_le_one_iff.mpr (by linarith [cutScale_pos n])) hr))
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => by positivity)]
  calc _ ≤ ENNReal.ofReal C₁ * (slobodeckijFull (xDerivRightCut n) + ENNReal.ofReal (L₁ ^ 2 * 1)) :=
        hbd
    _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal (C₂ * invCutScale n) + ENNReal.ofReal (L₁ ^ 2)) := by
        rw [mul_one]; have h1 := hslob n; gcongr
    _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal C₂ + ENNReal.ofReal (L₁ ^ 2)) := by
        have h2 : C₂ * invCutScale n ≤ C₂ := by nlinarith
        gcongr
    _ = ENNReal.ofReal (C₁ * (C₂ + L₁ ^ 2)) := by
        rw [← ENNReal.ofReal_add hC₂ (sq_nonneg L₁), ← ENNReal.ofReal_mul hC₁]

private theorem splitApprox_boostDeriv_pt_bound (m : ℝ) (hm : 0 < m)
    (p : Momentum) (w1 w2 w3a w3b : ℂ) :
    invTwoOmega m hm p *
        ‖-((canonicalWaveScale : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) *
            (onShellEnergy m hm p : ℂ) * w1) +
          Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) *
            (-((p 0 : ℝ) : ℂ) * (w3a + w3b) +
              (2 * (Real.pi : ℂ) * Complex.I) *
                (((p 1 ^ 2 + p 2 ^ 2 + m ^ 2 : ℝ) : ℂ) * w2))‖ ^ 2 ≤
      (3 * Real.pi) * (onShellEnergy m hm p * ‖w1‖ ^ 2) +
      (12 * Real.pi ^ 3 / m) * ((p 1 ^ 2 + p 2 ^ 2 + m ^ 2) ^ 2 * ‖w2‖ ^ 2) +
      (6 * Real.pi) * (onShellEnergy m hm p * ‖w3a‖ ^ 2) +
      (6 * Real.pi) * (|p 0| * ‖w3b‖ ^ 2) := by
  set z1 : ℂ := -((canonicalWaveScale : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) *
    (onShellEnergy m hm p : ℂ) * w1)
  set z2 : ℂ := Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) *
    ((2 * (Real.pi : ℂ) * Complex.I) * (((p 1 ^ 2 + p 2 ^ 2 + m ^ 2 : ℝ) : ℂ) * w2))
  set z3 : ℂ := Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) * (-((p 0 : ℝ) : ℂ) * (w3a + w3b))
  have hrew : z1 + Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) *
      (-((p 0 : ℝ) : ℂ) * (w3a + w3b) +
        (2 * (Real.pi : ℂ) * Complex.I) * (((p 1 ^ 2 + p 2 ^ 2 + m ^ 2 : ℝ) : ℂ) * w2)) =
      z1 + z2 + z3 := by dsimp only [z1, z2, z3]; ring
  rw [hrew]
  have htri3 : ‖z1 + z2 + z3‖ ^ 2 ≤ 3 * ‖z1‖ ^ 2 + 3 * ‖z2‖ ^ 2 + 3 * ‖z3‖ ^ 2 := by
    have h1 : ‖z1 + z2 + z3‖ ≤ ‖z1‖ + ‖z2‖ + ‖z3‖ := by
      linarith [norm_add_le (z1 + z2) z3, norm_add_le z1 z2]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖z1‖ - ‖z2‖), sq_nonneg (‖z2‖ - ‖z3‖), sq_nonneg (‖z3‖ - ‖z1‖)]
  have hz1 : ‖z1‖ ^ 2 = (2 * Real.pi) * onShellEnergy m hm p ^ 2 * ‖w1‖ ^ 2 := by
    dsimp only [z1]
    rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (by unfold canonicalWaveScale; positivity),
      Real.norm_of_nonneg Real.pi_pos.le,
      Real.norm_of_nonneg (onShellEnergy_pos m hm p).le,
      mul_pow, mul_pow, mul_pow, mul_pow,
      canonicalWaveScale, div_pow, one_pow, Real.sq_sqrt (by positivity)]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
  have hz2 : ‖z2‖ ^ 2 = (8 * Real.pi ^ 3) * (p 1 ^ 2 + p 2 ^ 2 + m ^ 2) ^ 2 * ‖w2‖ ^ 2 := by
    dsimp only [z2]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_I, one_mul, mul_one, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg Real.pi_pos.le,
      Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity)]
    ring
  have hz3 : ‖z3‖ ^ 2 ≤ (4 * Real.pi) * (p 0) ^ 2 * (‖w3a‖ ^ 2 + ‖w3b‖ ^ 2) := by
    dsimp only [z3]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_neg, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs,
      mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq_abs]
    have h2 : ‖w3a + w3b‖ ^ 2 ≤ 2 * ‖w3a‖ ^ 2 + 2 * ‖w3b‖ ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le w3a w3b) 2
      nlinarith [sq_nonneg (‖w3a‖ - ‖w3b‖)]
    calc 2 * Real.pi * (p 0 ^ 2 * ‖w3a + w3b‖ ^ 2)
        ≤ 2 * Real.pi * (p 0 ^ 2 * (2 * ‖w3a‖ ^ 2 + 2 * ‖w3b‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)) (by positivity)
      _ = 4 * Real.pi * p 0 ^ 2 * (‖w3a‖ ^ 2 + ‖w3b‖ ^ 2) := by ring
  have hω_pos : 0 < onShellEnergy m hm p := onShellEnergy_pos m hm p
  have hω_ge_m : m ≤ onShellEnergy m hm p := onShellEnergy_ge_mass m hm p
  have hω_ge_p0 : |p 0| ≤ onShellEnergy m hm p := by
    have h1 : |p 0| ≤ ‖p‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p := (2 : ENNReal)) p (0 : Fin 3)
    have h2 : ‖p‖ ≤ onShellEnergy m hm p := by
      nth_rw 1 [← Real.sqrt_sq (norm_nonneg p)]
      rw [onShellEnergy]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg m])
    exact h1.trans h2
  have hmul : invTwoOmega m hm p * ‖z1 + z2 + z3‖ ^ 2 ≤
      invTwoOmega m hm p * (3 * ‖z1‖ ^ 2) + invTwoOmega m hm p * (3 * ‖z2‖ ^ 2) +
        invTwoOmega m hm p * (3 * ‖z3‖ ^ 2) := by
    have h := mul_le_mul_of_nonneg_left htri3 (massShellDensity_pos m hm p).le
    change invTwoOmega m hm p * ‖z1 + z2 + z3‖ ^ 2 ≤
      invTwoOmega m hm p * (3 * ‖z1‖ ^ 2 + 3 * ‖z2‖ ^ 2 + 3 * ‖z3‖ ^ 2) at h
    linarith
  have hterm1 : invTwoOmega m hm p * (3 * ‖z1‖ ^ 2) =
      (3 * Real.pi) * (onShellEnergy m hm p * ‖w1‖ ^ 2) := by
    rw [hz1]; unfold invTwoOmega; field_simp [hω_pos.ne']
  have hterm2 : invTwoOmega m hm p * (3 * ‖z2‖ ^ 2) ≤
      (12 * Real.pi ^ 3 / m) * ((p 1 ^ 2 + p 2 ^ 2 + m ^ 2) ^ 2 * ‖w2‖ ^ 2) := by
    rw [hz2]; unfold invTwoOmega
    have hdiv :
        1 / (2 * onShellEnergy m hm p) * (3 * (8 * Real.pi ^ 3)) ≤ 12 * Real.pi ^ 3 / m := by
      have heq : 1 / (2 * onShellEnergy m hm p) * (3 * (8 * Real.pi ^ 3)) =
          12 * Real.pi ^ 3 / onShellEnergy m hm p := by field_simp [hω_pos.ne']; ring
      rw [heq]; exact div_le_div_of_nonneg_left (by positivity) hm hω_ge_m
    have hrew2 : 1 / (2 * onShellEnergy m hm p) *
        (3 * (8 * Real.pi ^ 3 * (p 1 ^ 2 + p 2 ^ 2 + m ^ 2) ^ 2 * ‖w2‖ ^ 2)) =
        (1 / (2 * onShellEnergy m hm p) * (3 * (8 * Real.pi ^ 3))) *
          ((p 1 ^ 2 + p 2 ^ 2 + m ^ 2) ^ 2 * ‖w2‖ ^ 2) := by ring
    rw [hrew2]; exact mul_le_mul_of_nonneg_right hdiv (by positivity)
  have hterm3 : invTwoOmega m hm p * (3 * ‖z3‖ ^ 2) ≤
      (6 * Real.pi) * (onShellEnergy m hm p * ‖w3a‖ ^ 2) +
      (6 * Real.pi) * (|p 0| * ‖w3b‖ ^ 2) := by
    have hp0_div :
        invTwoOmega m hm p * (3 * ((4 * Real.pi) * (p 0) ^ 2)) ≤ 6 * Real.pi * |p 0| := by
      unfold invTwoOmega
      have heq : 1 / (2 * onShellEnergy m hm p) * (3 * (4 * Real.pi * p 0 ^ 2)) =
          6 * Real.pi * (|p 0| ^ 2 / onShellEnergy m hm p) := by
        rw [sq_abs]; field_simp [hω_pos.ne']; ring
      rw [heq]
      have hq : |p 0| ^ 2 / onShellEnergy m hm p ≤ |p 0| := by
        rw [div_le_iff₀ hω_pos]; nlinarith [abs_nonneg (p 0)]
      nlinarith [Real.pi_pos]
    have hpos_d : 0 ≤ invTwoOmega m hm p := massShellDensity_pos m hm p |>.le
    calc invTwoOmega m hm p * (3 * ‖z3‖ ^ 2)
        ≤ invTwoOmega m hm p * (3 * ((4 * Real.pi) * (p 0) ^ 2 * (‖w3a‖ ^ 2 + ‖w3b‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz3 (by norm_num)) hpos_d
      _ = (invTwoOmega m hm p * (3 * ((4 * Real.pi) * (p 0) ^ 2))) * (‖w3a‖ ^ 2 + ‖w3b‖ ^ 2) := by
          ring
      _ ≤ (6 * Real.pi * |p 0|) * (‖w3a‖ ^ 2 + ‖w3b‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hp0_div (by positivity)
      _ ≤ (6 * Real.pi) * (onShellEnergy m hm p * ‖w3a‖ ^ 2) +
          (6 * Real.pi) * (|p 0| * ‖w3b‖ ^ 2) := by
          have hw3a : 6 * Real.pi * |p 0| * ‖w3a‖ ^ 2 ≤
              6 * Real.pi * (onShellEnergy m hm p * ‖w3a‖ ^ 2) := by
            have h := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hω_ge_p0 (by positivity : (0 : ℝ) ≤ 6 * Real.pi))
              (sq_nonneg ‖w3a‖)
            linarith
          linarith
  linarith

private theorem spatialInverseFourier_temperate_norm_sq_integrable
    (u : PauliJordan.SpatialSchwartz) (g : Momentum → ℝ) (hg : Function.HasTemperateGrowth g) :
    Integrable (fun p : Momentum => |g p| * ‖PauliJordan.spatialInverseFourier u p‖ ^ 2) := by
  have htg : Function.HasTemperateGrowth (fun q : Momentum => (g q : ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp hg
  have ha : MemLp (SchwartzMap.smulLeftCLM ℂ (fun q => (g q : ℂ))
      (PauliJordan.spatialInverseFourier u)) 2 volume :=
    (SchwartzMap.smulLeftCLM ℂ (fun q => (g q : ℂ))
      (PauliJordan.spatialInverseFourier u)).memLp 2 (by norm_num) volume
  have hb : MemLp (PauliJordan.spatialInverseFourier u) 2 volume :=
    (PauliJordan.spatialInverseFourier u).memLp 2 (by norm_num) volume
  refine (ha.norm.integrable_mul hb.norm).congr (Filter.Eventually.of_forall fun p => ?_)
  change ‖(SchwartzMap.smulLeftCLM ℂ (fun q => (g q : ℂ))
    (PauliJordan.spatialInverseFourier u)) p‖ * ‖PauliJordan.spatialInverseFourier u p‖ = _
  rw [SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs]; ring

private theorem splitApprox_boostDeriv_bdd (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖massShellRestriction m hm (boostDerivTestFn (splitApproxPlus m hm f n))‖ ^ 2 ≤ C := by
  let φ₀ := waveSliceZero m hm f
  let π₀ := waveTimeDerivSliceZero m hm f
  let dφ₀ := PauliJordan.spatialCoordinateDeriv 0 φ₀
  obtain ⟨C1, hC1, hbd1⟩ := x0RightCut_energy_bdd m hm π₀
  obtain ⟨C2, hC2, hbd2⟩ := x0RightCut_perpLaplacian_bdd m φ₀
  obtain ⟨C3a, hC3a, hbd3a⟩ := x0RightCut_energy_bdd m hm dφ₀
  obtain ⟨C3b, hC3b, hbd3b⟩ := xDerivRightCut_halfSobolev_bdd φ₀
  let C : ℝ := 3 * Real.pi * C1 + (12 * Real.pi ^ 3 / m) * C2 + 6 * Real.pi * (C3a + C3b)
  refine ⟨C, by dsimp only [C]; positivity, fun n => ?_⟩
  let gn := splitApproxPlus m hm f n
  let φn := splitPhiPlus m hm f n
  let πn := splitPiPlus m hm f n
  rw [oneParticle_norm_sq_eq_integral m hm (boostDerivTestFn gn)]
  let u1 : PauliJordan.SpatialSchwartz :=
    SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => x 0 * rightCut n (x 0)) π₀
  let u2 : PauliJordan.SpatialSchwartz :=
    SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => x 0 * rightCut n (x 0)) φ₀
  let u3a : PauliJordan.SpatialSchwartz :=
    SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => x 0 * rightCut n (x 0)) dφ₀
  let u3b : PauliJordan.SpatialSchwartz :=
    SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => xDerivRightCut n (x 0)) φ₀
  have hx0_tg : (fun x : Momentum => x 0).HasTemperateGrowth :=
    (EuclideanSpace.proj (0 : Fin 3)).hasTemperateGrowth
  have hrc_tg : (fun x : Momentum => rightCut n (x 0)).HasTemperateGrowth :=
    (rightCut_hasTemperateGrowth n).comp (EuclideanSpace.proj (0 : Fin 3)).hasTemperateGrowth
  have hkn_tg : (fun x : Momentum => x 0 * rightCut n (x 0)).HasTemperateGrowth :=
    hx0_tg.mul hrc_tg
  have hxdr_tg : (fun x : Momentum => xDerivRightCut n (x 0)).HasTemperateGrowth :=
    (xDerivRightCut_hasTemperateGrowth n).comp (EuclideanSpace.proj (0 : Fin 3)).hasTemperateGrowth
  have hu1_eq : SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => x 0) πn = u1 := by
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply hx0_tg]
    dsimp only [πn, splitPiPlus, u1]
    rw [SchwartzMap.smulLeftCLM_apply_apply hrc_tg, SchwartzMap.smulLeftCLM_apply_apply hkn_tg]
    change x 0 * (rightCut n (x 0) * π₀ x) = x 0 * rightCut n (x 0) * π₀ x; ring
  have hu2_eq : SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => x 0) φn = u2 := by
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply hx0_tg]
    dsimp only [φn, splitPhiPlus, u2]
    rw [SchwartzMap.smulLeftCLM_apply_apply hrc_tg, SchwartzMap.smulLeftCLM_apply_apply hkn_tg]
    change x 0 * (rightCut n (x 0) * φ₀ x) = x 0 * rightCut n (x 0) * φ₀ x; ring
  have hu3_eq : SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => x 0)
      (PauliJordan.spatialCoordinateDeriv 0 φn) = u3a + u3b := by
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply hx0_tg]
    dsimp only [φn, splitPhiPlus, u3a, u3b]
    rw [spatialCoordinateDeriv_zero_mul_x0 (rightCut n) (rightCut_hasTemperateGrowth n) φ₀ x,
      add_apply, SchwartzMap.smulLeftCLM_apply_apply hkn_tg,
      SchwartzMap.smulLeftCLM_apply_apply hxdr_tg]
    change x 0 * (deriv (rightCut n) (x 0) * φ₀ x + rightCut n (x 0) * dφ₀ x) =
      x 0 * rightCut n (x 0) * dφ₀ x + xDerivRightCut n (x 0) * φ₀ x
    unfold xDerivRightCut; ring
  have hF_boost (p : Momentum) :
      massShellRestrictionFn m hm (boostDerivTestFn gn) p =
        -((canonicalWaveScale : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) *
            (onShellEnergy m hm p : ℂ) * PauliJordan.spatialInverseFourier u1 p) +
        Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) *
          (-((p 0 : ℝ) : ℂ) *
              (PauliJordan.spatialInverseFourier u3a p + PauliJordan.spatialInverseFourier u3b p) +
            (2 * (Real.pi : ℂ) * Complex.I) *
              (((p 1 ^ 2 + p 2 ^ 2 + m ^ 2 : ℝ) : ℂ) *
                PauliJordan.spatialInverseFourier u2 p)) := by
    rw [restriction_boostDerivTestFn_eq m hm gn p]
    have hFn : (massShellRestrictionSchwartz m hm gn : Momentum → ℂ) =
        fun q => (canonicalWaveScale : ℂ) * PauliJordan.spatialInverseFourier πn q -
          (Complex.I * (Real.sqrt (2 * Real.pi) : ℂ)) *
            ((onShellEnergy m hm q : ℂ) * PauliJordan.spatialInverseFourier φn q) := by
      funext q
      rw [massShellRestrictionSchwartz_eq]
      dsimp only [gn, splitApproxPlus]
      rw [massShellRestrictionFn_cauchyTestFn m hm (splitTimeBump n) (splitTimeBump_spec n).2
        φn πn q]
      ring
    rw [hFn]
    have hdA : HasFDerivAt (fun q : Momentum =>
        (canonicalWaveScale : ℂ) * PauliJordan.spatialInverseFourier πn q)
        ((canonicalWaveScale : ℂ) •
          fderiv ℝ (PauliJordan.spatialInverseFourier πn : Momentum → ℂ) p) p :=
      (((PauliJordan.spatialInverseFourier πn).smooth'.differentiable
        (by simp) p).hasFDerivAt).const_mul _
    have hdB0 : DifferentiableAt ℝ (fun q : Momentum =>
        (onShellEnergy m hm q : ℂ) * PauliJordan.spatialInverseFourier φn q) p :=
      (Complex.ofRealCLM.differentiableAt.comp p
        ((onShellEnergy_contDiff m hm).differentiable (by simp) p)).mul
        ((PauliJordan.spatialInverseFourier φn).smooth'.differentiable (by simp) p)
    have hdB : HasFDerivAt (fun q : Momentum =>
        (Complex.I * (Real.sqrt (2 * Real.pi) : ℂ)) *
          ((onShellEnergy m hm q : ℂ) * PauliJordan.spatialInverseFourier φn q))
        ((Complex.I * (Real.sqrt (2 * Real.pi) : ℂ)) •
          fderiv ℝ (fun q : Momentum =>
            (onShellEnergy m hm q : ℂ) * PauliJordan.spatialInverseFourier φn q) p) p :=
      hdB0.hasFDerivAt.const_mul _
    have hsub := congrArg (fun L : Momentum →L[ℝ] ℂ => L (EuclideanSpace.single (0 : Fin 3) 1))
      (hdA.sub hdB).fderiv
    change fderiv ℝ (fun q : Momentum =>
        (canonicalWaveScale : ℂ) * PauliJordan.spatialInverseFourier πn q -
        Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) *
          ((onShellEnergy m hm q : ℂ) * PauliJordan.spatialInverseFourier φn q)) p
        (EuclideanSpace.single 0 1) =
      (canonicalWaveScale : ℂ) *
          fderiv ℝ (PauliJordan.spatialInverseFourier πn : Momentum → ℂ) p
            (EuclideanSpace.single 0 1) -
        Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) *
          fderiv ℝ (fun q : Momentum =>
            (onShellEnergy m hm q : ℂ) * PauliJordan.spatialInverseFourier φn q) p
            (EuclideanSpace.single 0 1) at hsub
    rw [hsub, fderiv_spatialInverseFourier_zero πn p, hu1_eq]
    have hmul_sub : -((onShellEnergy m hm p : ℝ) : ℂ) *
        ((canonicalWaveScale : ℂ) *
            ((2 * (Real.pi : ℂ) * Complex.I) * PauliJordan.spatialInverseFourier u1 p) -
          Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) *
            fderiv ℝ (fun q : Momentum =>
              (onShellEnergy m hm q : ℂ) * PauliJordan.spatialInverseFourier φn q) p
              (EuclideanSpace.single 0 1)) =
        -((canonicalWaveScale : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) *
            (onShellEnergy m hm p : ℂ) * PauliJordan.spatialInverseFourier u1 p) +
        Complex.I * (Real.sqrt (2 * Real.pi) : ℂ) *
          (((onShellEnergy m hm p : ℝ) : ℂ) *
            fderiv ℝ (fun q : Momentum =>
              (onShellEnergy m hm q : ℂ) * PauliJordan.spatialInverseFourier φn q) p
              (EuclideanSpace.single 0 1)) := by ring
    rw [hmul_sub, omega_mul_fderiv_omega_spatialInverseFourier m hm φn p, hu2_eq, hu3_eq,
      map_add, add_apply]
  have hpt (p : Momentum) :
      invTwoOmega m hm p * ‖massShellRestrictionFn m hm (boostDerivTestFn gn) p‖ ^ 2 ≤
        (3 * Real.pi) * (onShellEnergy m hm p * ‖PauliJordan.spatialInverseFourier u1 p‖ ^ 2) +
        (12 * Real.pi ^ 3 / m) *
          ((p 1 ^ 2 + p 2 ^ 2 + m ^ 2) ^ 2 * ‖PauliJordan.spatialInverseFourier u2 p‖ ^ 2) +
        (6 * Real.pi) * (onShellEnergy m hm p * ‖PauliJordan.spatialInverseFourier u3a p‖ ^ 2) +
        (6 * Real.pi) * (|p 0| * ‖PauliJordan.spatialInverseFourier u3b p‖ ^ 2) := by
    rw [hF_boost p]
    exact splitApprox_boostDeriv_pt_bound m hm p
      (PauliJordan.spatialInverseFourier u1 p) (PauliJordan.spatialInverseFourier u2 p)
      (PauliJordan.spatialInverseFourier u3a p) (PauliJordan.spatialInverseFourier u3b p)
  have hI1 : Integrable (fun p : Momentum =>
      (3 * Real.pi) * (onShellEnergy m hm p * ‖PauliJordan.spatialInverseFourier u1 p‖ ^ 2)) :=
    ((spatialInverseFourier_temperate_norm_sq_integrable u1 (onShellEnergy m hm)
      (onShellEnergy_hasTemperateGrowth m hm)).congr
      (Filter.Eventually.of_forall fun p => by
        dsimp only; rw [abs_of_pos (onShellEnergy_pos m hm p)])).const_mul _
  have hI2 : Integrable (fun p : Momentum =>
      (12 * Real.pi ^ 3 / m) *
        ((p 1 ^ 2 + p 2 ^ 2 + m ^ 2) ^ 2 * ‖PauliJordan.spatialInverseFourier u2 p‖ ^ 2)) := by
    have htg2 : Function.HasTemperateGrowth (fun p : Momentum => (p 1 ^ 2 + p 2 ^ 2 + m ^ 2) ^ 2) :=
      ((((EuclideanSpace.proj (1 : Fin 3)).hasTemperateGrowth.pow 2).add
        ((EuclideanSpace.proj (2 : Fin 3)).hasTemperateGrowth.pow 2)).add
        (Function.HasTemperateGrowth.const (m ^ 2))).pow 2
    exact ((spatialInverseFourier_temperate_norm_sq_integrable u2 _ htg2).congr
      (Filter.Eventually.of_forall fun p => by
        dsimp only; rw [abs_of_nonneg (sq_nonneg _)])).const_mul _
  have hI3a : Integrable (fun p : Momentum =>
      (6 * Real.pi) * (onShellEnergy m hm p * ‖PauliJordan.spatialInverseFourier u3a p‖ ^ 2)) :=
    ((spatialInverseFourier_temperate_norm_sq_integrable u3a (onShellEnergy m hm)
      (onShellEnergy_hasTemperateGrowth m hm)).congr
      (Filter.Eventually.of_forall fun p => by
        dsimp only; rw [abs_of_pos (onShellEnergy_pos m hm p)])).const_mul _
  have hI3b : Integrable (fun p : Momentum =>
      (6 * Real.pi) * (|p 0| * ‖PauliJordan.spatialInverseFourier u3b p‖ ^ 2)) :=
    (spatialInverseFourier_temperate_norm_sq_integrable u3b (fun p => p 0)
      (EuclideanSpace.proj (0 : Fin 3)).hasTemperateGrowth).const_mul _
  have hI12 : Integrable (fun p : Momentum =>
      (3 * Real.pi) * (onShellEnergy m hm p * ‖PauliJordan.spatialInverseFourier u1 p‖ ^ 2) +
      (12 * Real.pi ^ 3 / m) *
        ((p 1 ^ 2 + p 2 ^ 2 + m ^ 2) ^ 2 * ‖PauliJordan.spatialInverseFourier u2 p‖ ^ 2)) :=
    hI1.add hI2
  have hI123 : Integrable (fun p : Momentum =>
      (3 * Real.pi) * (onShellEnergy m hm p * ‖PauliJordan.spatialInverseFourier u1 p‖ ^ 2) +
      (12 * Real.pi ^ 3 / m) *
        ((p 1 ^ 2 + p 2 ^ 2 + m ^ 2) ^ 2 * ‖PauliJordan.spatialInverseFourier u2 p‖ ^ 2) +
      (6 * Real.pi) * (onShellEnergy m hm p * ‖PauliJordan.spatialInverseFourier u3a p‖ ^ 2)) :=
    hI12.add hI3a
  have hint_all : Integrable (fun p : Momentum =>
      (3 * Real.pi) * (onShellEnergy m hm p * ‖PauliJordan.spatialInverseFourier u1 p‖ ^ 2) +
      (12 * Real.pi ^ 3 / m) *
        ((p 1 ^ 2 + p 2 ^ 2 + m ^ 2) ^ 2 * ‖PauliJordan.spatialInverseFourier u2 p‖ ^ 2) +
      (6 * Real.pi) * (onShellEnergy m hm p * ‖PauliJordan.spatialInverseFourier u3a p‖ ^ 2) +
      (6 * Real.pi) * (|p 0| * ‖PauliJordan.spatialInverseFourier u3b p‖ ^ 2)) :=
    hI123.add hI3b
  have hmono := integral_mono (oneParticle_norm_sq_integrable m hm (boostDerivTestFn gn))
    hint_all hpt
  rw [integral_add hI123 hI3b, integral_add hI12 hI3a, integral_add hI1 hI2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hmono
  have h1 := hbd1 n; have h2 := hbd2 n; have h3a := hbd3a n; have h3b := hbd3b n
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpm : 0 ≤ 12 * Real.pi ^ 3 / m := by positivity
  dsimp only [C]
  nlinarith

private theorem bounded_sq_of_tendsto {E : ℕ → ℝ} {L : ℝ} (hE : Tendsto E atTop (𝓝 L)) :
    ∃ ME : ℝ, 0 ≤ ME ∧ ∀ n : ℕ, E n ^ 2 ≤ ME := by
  obtain ⟨CE, hCE⟩ := (hE.pow 2).isBoundedUnder_le
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hCE
  by_cases hN : N₀ = 0
  · refine ⟨max CE 0, le_max_right _ _, fun n => (hN₀ n (by omega)).trans (le_max_left _ _)⟩
  · have hne : (Finset.range N₀).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hN)⟩
    let M₀ : ℝ := (Finset.range N₀).sup' hne (fun k => E k ^ 2)
    refine ⟨max (max CE M₀) 0, le_max_right _ _, fun n => ?_⟩
    by_cases hn : N₀ ≤ n
    · exact ((hN₀ n hn).trans (le_max_left _ _)).trans (le_max_left _ _)
    · push Not at hn
      have hmem : n ∈ Finset.range N₀ := Finset.mem_range.mpr hn
      have hle : E n ^ 2 ≤ M₀ := Finset.le_sup' (fun k => E k ^ 2) hmem
      exact (hle.trans (le_max_right _ _)).trans (le_max_left _ _)

private noncomputable def splitApproxData (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (n : ℕ) :
    RelativeCyclicSeparatingData (ScalarFockSpace m hm) :=
  shiftedWedgeCutRelativeData m hm 0 (splitApproxPlus m hm f n + splitApproxMinus m hm f n)

private theorem splitApprox_arakiRelativeEntropy_lsc (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm 0 f) ≤
      Filter.liminf (fun n => arakiRelativeEntropy (splitApproxData m hm f n)) atTop :=
  RelativeEntropyContinuity.arakiRelativeEntropy_le_liminf_seq
    (splitApproxData m hm f) (shiftedWedgeCutRelativeData m hm 0 f)
    (fun _ => rfl) (fun _ => rfl) (splitApprox_wedgeWeylState_tendsto m hm f)

private theorem splitApprox_clampedLog_inner_tendsto (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (R : ℝ) :
    Tendsto
      (fun k => inner ℂ (splitApproxData m hm f k).psi
        ((splitApproxData m hm f k).D.calculus (clampedLog R) (splitApproxData m hm f k).psi))
      atTop
      (𝓝 (inner ℂ (shiftedWedgeCutRelativeData m hm 0 f).psi
        ((shiftedWedgeCutRelativeData m hm 0 f).D.calculus (clampedLog R)
          (shiftedWedgeCutRelativeData m hm 0 f).psi))) :=
  RelativeEntropyContinuity.relative_modular_calculus_inner_tendsto_seq
    (splitApproxData m hm f) (shiftedWedgeCutRelativeData m hm 0 f)
    (fun _ => rfl) (fun _ => rfl) (splitApprox_wedgeWeylState_tendsto m hm f) (clampedLog R)

private theorem splitApprox_clampedLog_tail_bound (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ R : ℝ, 1 ≤ R →
      R * |-(inner ℂ (splitApproxData m hm f k).psi
        ((splitApproxData m hm f k).D.calculus (clampedLog R)
          (splitApproxData m hm f k).psi)).re -
        wedgeCoherentModularEnergy m hm (splitApproxPlus m hm f k)| ≤ C := by
  obtain ⟨CB, hCB, hbd_B⟩ := splitApprox_boostDeriv_bdd m hm f
  obtain ⟨ME, hME, hbd_E⟩ := bounded_sq_of_tendsto (splitApprox_modularEnergy_tendsto m hm f)
  refine ⟨ME + 4 * Real.pi ^ 2 * CB, by positivity, fun k R hR => ?_⟩
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hsp : inner ℂ (splitApproxData m hm f k).psi
      ((splitApproxData m hm f k).D.calculus (clampedLog R) (splitApproxData m hm f k).psi) =
      inner ℂ (wedgeWeylState m hm (splitApproxPlus m hm f k))
        ((wedgeStandardModularData m hm).D.calculus (clampedLog R)
          (wedgeWeylState m hm (splitApproxPlus m hm f k))) :=
    (split_wedge_cut_properties m hm (splitApproxPlus m hm f k) (splitApproxMinus m hm f k)
      (splitApproxPlus_support m hm f k) (splitApproxMinus_support m hm f k)).1 (clampedLog R)
  have hrew : R * |-(inner ℂ (splitApproxData m hm f k).psi
        ((splitApproxData m hm f k).D.calculus (clampedLog R)
          (splitApproxData m hm f k).psi)).re -
        wedgeCoherentModularEnergy m hm (splitApproxPlus m hm f k)| =
      R * |-(inner ℂ (wedgeWeylState m hm (splitApproxPlus m hm f k))
        ((wedgeStandardModularData m hm).D.calculus (clampedLog R)
          (wedgeWeylState m hm (splitApproxPlus m hm f k)))).re -
        wedgeCoherentModularEnergy m hm (splitApproxPlus m hm f k)| :=
    congrArg (fun z : ℂ =>
      R * |-z.re - wedgeCoherentModularEnergy m hm (splitApproxPlus m hm f k)|) hsp
  rw [hrew]
  have htail := wedgeWeylState_clampedLog_tail_bound m hm (splitApproxPlus m hm f k) hRpos
  exact htail.trans (add_le_add (hbd_E k) (mul_le_mul_of_nonneg_left (hbd_B k) (by positivity)))

private theorem shifted_wedge_cut_coherent_arakiRelativeEntropy_zero (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) :
    0 ≤ cutWedgeModularEnergy m hm 0 f ∧
    arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm 0 f) =
      ENNReal.ofReal (cutWedgeModularEnergy m hm 0 f) ∧
    arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm 0 f) < ⊤ :=
  arakiRelativeEntropy_eq_of_approx_and_second_moment
    (shiftedWedgeCutRelativeData m hm 0 f)
    (splitApproxData m hm f)
    (fun n => wedgeCoherentModularEnergy m hm (splitApproxPlus m hm f n))
    (cutWedgeModularEnergy m hm 0 f)
    (fun n => (wedge_coherent_arakiRelativeEntropy m hm (splitApproxPlus m hm f n)
      (splitApproxPlus_support m hm f n)).2.1)
    (splitApprox_modularEnergy_tendsto m hm f)
    (fun n => (split_wedge_cut_properties m hm (splitApproxPlus m hm f n)
      (splitApproxMinus m hm f n) (splitApproxPlus_support m hm f n)
      (splitApproxMinus_support m hm f n)).2)
    (splitApprox_arakiRelativeEntropy_lsc m hm f)
    (fun R _ => splitApprox_clampedLog_inner_tendsto m hm f R)
    (splitApprox_clampedLog_tail_bound m hm f)

private theorem poincTransAux_inv (v : MinkowskiSpace) :
    (poincTransAux v)⁻¹ = poincTransAux (-v) := by
  apply inv_eq_of_mul_eq_one_right
  apply Prod.ext
  · change v + lorentzAction (sl2c_to_lorentz (1 : SL2C)) (-v) = 0
    rw [map_one, lorentzAction, RestrictedLorentzGroup.one_val, Matrix.one_mulVec, add_neg_cancel]
  · exact mul_one (1 : SL2C)

private theorem cutWedgeModularEnergy_eq_translate (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) :
    cutWedgeModularEnergy m hm v f =
      cutWedgeModularEnergy m hm 0 (poincareActTestFn (poincTransAux (-v)) f) := by
  unfold cutWedgeModularEnergy
  apply congrArg ((2 * Real.pi) * ·)
  let w : Momentum := WithLp.toLp 2 (fun i : Fin 3 => v i.succ)
  have hmp := measurePreserving_add_right (volume : Measure Momentum) w
  have hpre : (fun x : Momentum => x + w) ⁻¹' rightHalfSpace v = rightHalfSpace 0 := by
    ext x
    simp only [Set.mem_preimage, rightHalfSpace, Set.mem_ofPred_eq]
    have h0 : (x + w) 0 = x 0 + v 1 := rfl
    have hv0 : (0 : MinkowskiSpace) 1 = 0 := rfl
    rw [h0, hv0]
    constructor <;> intro h <;> linarith
  have hcov := hmp.setIntegral_preimage_emb (measurableEmbedding_addRight w)
    (fun y : Momentum =>
      (y 0 - v 1) * classicalWaveStressEnergy m hm f (spacetimePoint (v 0) y) 0 0)
    (rightHalfSpace v)
  rw [hpre] at hcov
  rw [← hcov]
  refine setIntegral_congr_fun
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).measurableSet
    fun x _ => ?_
  have hcoord : (x + w) 0 - v 1 = x 0 - (0 : MinkowskiSpace) 1 := by
    have h0 : (x + w) 0 = x 0 + v 1 := rfl
    have hv0 : (0 : MinkowskiSpace) 1 = 0 := rfl
    rw [h0, hv0]; ring
  have hpt : spacetimePoint (v 0) (x + w) =
      (sl2c_to_lorentz (poincTransAux v).2).val.mulVec (spacetimePoint 0 x) +
        (poincTransAux v).1 := by
    change spacetimePoint (v 0) (x + w) =
      (sl2c_to_lorentz (1 : SL2C)).val.mulVec (spacetimePoint 0 x) + v
    rw [map_one, RestrictedLorentzGroup.one_val, Matrix.one_mulVec]
    ext i
    refine Fin.cases ?_ ?_ i
    · change v 0 = 0 + v 0; ring
    · intro j; rfl
  have hT_mat := ClassicalWaveModularEnergy.classicalWaveStressEnergy_poincareActTestFn_inv
    m hm (poincTransAux v) f (spacetimePoint 0 x)
  have h1 : (sl2c_to_lorentz (poincTransAux v).2).val = 1 := by
    change (sl2c_to_lorentz (1 : SL2C)).val = 1
    rw [map_one, RestrictedLorentzGroup.one_val]
  rw [poincTransAux_inv, ← hpt, h1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at hT_mat
  have hT := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) hT_mat
  have hz0 : (0 : MinkowskiSpace) 0 = 0 := rfl
  rw [hcoord, hz0, classicalWaveStressEnergy_eq_cwm, classicalWaveStressEnergy_eq_cwm, hT]

private theorem cutLeftWedgeModularEnergy_eq_translate (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) :
    cutLeftWedgeModularEnergy m hm v f =
      cutLeftWedgeModularEnergy m hm 0 (poincareActTestFn (poincTransAux (-v)) f) := by
  unfold cutLeftWedgeModularEnergy
  apply congrArg ((2 * Real.pi) * ·)
  let w : Momentum := WithLp.toLp 2 (fun i : Fin 3 => v i.succ)
  have hmp := measurePreserving_add_right (volume : Measure Momentum) w
  have hpre : (fun x : Momentum => x + w) ⁻¹' leftHalfSpace v = leftHalfSpace 0 := by
    ext x
    simp only [Set.mem_preimage, leftHalfSpace, Set.mem_ofPred_eq]
    have h0 : (x + w) 0 = x 0 + v 1 := rfl
    have hv0 : (0 : MinkowskiSpace) 1 = 0 := rfl
    rw [h0, hv0]
    constructor <;> intro h <;> linarith
  have hcov := hmp.setIntegral_preimage_emb (measurableEmbedding_addRight w)
    (fun y : Momentum =>
      (v 1 - y 0) * classicalWaveStressEnergy m hm f (spacetimePoint (v 0) y) 0 0)
    (leftHalfSpace v)
  rw [hpre] at hcov
  rw [← hcov]
  refine setIntegral_congr_fun
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const).measurableSet
    fun x _ => ?_
  have hcoord : v 1 - (x + w) 0 = (0 : MinkowskiSpace) 1 - x 0 := by
    have h0 : (x + w) 0 = x 0 + v 1 := rfl
    have hv0 : (0 : MinkowskiSpace) 1 = 0 := rfl
    rw [h0, hv0]; ring
  have hpt : spacetimePoint (v 0) (x + w) =
      (sl2c_to_lorentz (poincTransAux v).2).val.mulVec (spacetimePoint 0 x) +
        (poincTransAux v).1 := by
    change spacetimePoint (v 0) (x + w) =
      (sl2c_to_lorentz (1 : SL2C)).val.mulVec (spacetimePoint 0 x) + v
    rw [map_one, RestrictedLorentzGroup.one_val, Matrix.one_mulVec]
    ext i
    refine Fin.cases ?_ ?_ i
    · change v 0 = 0 + v 0; ring
    · intro j; rfl
  have hT_mat := ClassicalWaveModularEnergy.classicalWaveStressEnergy_poincareActTestFn_inv
    m hm (poincTransAux v) f (spacetimePoint 0 x)
  have h1 : (sl2c_to_lorentz (poincTransAux v).2).val = 1 := by
    change (sl2c_to_lorentz (1 : SL2C)).val = 1
    rw [map_one, RestrictedLorentzGroup.one_val]
  rw [poincTransAux_inv, ← hpt, h1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at hT_mat
  have hT := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) hT_mat
  have hz0 : (0 : MinkowskiSpace) 0 = 0 := rfl
  rw [hcoord, hz0, classicalWaveStressEnergy_eq_cwm, classicalWaveStressEnergy_eq_cwm, hT]

private theorem massShellRestrictionFn_reflect (m : ℝ) (hm : 0 < m)
    (h : SchwartzSpace4) (p : Momentum) :
    massShellRestrictionFn m hm (PauliJordan.reflect h) p =
      starRingEnd ℂ (massShellRestrictionFn m hm h p) := by
  unfold massShellRestrictionFn
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq',
    Real.fourierInv_eq', ← integral_conj]
  rw [← integral_neg_eq_self _ volume]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  have hval : toComplexSchwartz (PauliJordan.reflect h) (-x) = ((h x : ℝ) : ℂ) := by
    change ((PauliJordan.reflect h (-x) : ℝ) : ℂ) = ((h x : ℝ) : ℂ)
    rw [PauliJordan.reflect_apply, neg_neg]
  rw [hval, inner_neg_left, smul_eq_mul, smul_eq_mul, map_mul, ← Complex.exp_conj]
  change Complex.exp (((2 * Real.pi * -inner ℝ x (massShellEmbed m hm p) : ℝ) : ℂ) * Complex.I) *
      ((h x : ℝ) : ℂ) =
    Complex.exp ((starRingEnd ℂ)
      (((2 * Real.pi * inner ℝ x (massShellEmbed m hm p) : ℝ) : ℂ) * Complex.I)) *
      (starRingEnd ℂ) ((h x : ℝ) : ℂ)
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  congr 1; congr 1; push_cast; ring

private theorem classicalWave_neg_reflect (m : ℝ) (hm : 0 < m)
    (h : SchwartzSpace4) (z : MinkowskiSpace) :
    classicalWave m hm (-(PauliJordan.reflect h)) z = classicalWave m hm h (-z) := by
  unfold classicalWave
  have hF : classicalWaveFourier m hm (-(PauliJordan.reflect h)) z =
      -starRingEnd ℂ (classicalWaveFourier m hm h (-z)) := by
    unfold classicalWaveFourier
    rw [← integral_conj, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    have hneg : massShellRestrictionFn m hm (-(PauliJordan.reflect h)) p =
        -massShellRestrictionFn m hm (PauliJordan.reflect h) p := by
      unfold massShellRestrictionFn
      have h1 : toComplexSchwartz (-(PauliJordan.reflect h)) =
          -(toComplexSchwartz (PauliJordan.reflect h)) := by
        ext x
        change (((-(PauliJordan.reflect h)) x : ℝ) : ℂ) =
          -((PauliJordan.reflect h x : ℝ) : ℂ)
        simp
      rw [h1, FourierTransform.fourierInv_neg, neg_apply]
    rw [hneg, massShellRestrictionFn_reflect, map_neg, map_mul, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, WithLp.toLp_neg, inner_neg_left,
      mul_neg, starRingEnd_self_apply]
    congr 1; congr 1; congr 1; push_cast; ring
  rw [hF, Complex.neg_im, Complex.conj_im, neg_neg]

private theorem classicalWave_neg_reflect_xRotPi (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (z : MinkowskiSpace) :
    classicalWave m hm
        (-(PauliJordan.reflect (poincareActTestFn ((0, xRotPi) : PoincareCover) f))) z =
      classicalWave m hm f (wedgeReflection z) := by
  rw [classicalWave_neg_reflect, classicalWave_eq_cwm, classicalWave_eq_cwm,
    ClassicalWaveModularEnergy.classicalWave_poincareActTestFn m hm ((0, xRotPi) : PoincareCover)
      f (-z)]
  congr 1
  have hinv : (sl2c_to_lorentz xRotPi)⁻¹ = sl2c_to_lorentz xRotPi :=
    inv_eq_of_mul_eq_one_right sl2c_to_lorentz_xRotPi_sq
  rw [hinv, sub_zero, sl2c_to_lorentz_xRotPi_val]
  ext i
  fin_cases i <;> simp [wedgeReflection, Matrix.mulVec_diagonal]

private theorem classicalWaveStressEnergy_neg_reflect_xRotPi (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x : Momentum) :
    classicalWaveStressEnergy m hm
        (-(PauliJordan.reflect (poincareActTestFn ((0, xRotPi) : PoincareCover) f)))
        (spacetimePoint 0 x) 0 0 =
      classicalWaveStressEnergy m hm f
        (spacetimePoint 0 (WithLp.toLp 2 ![-x 0, x 1, x 2])) 0 0 := by
  let g : SchwartzSpace4 :=
    -(PauliJordan.reflect (poincareActTestFn ((0, xRotPi) : PoincareCover) f))
  let W : MinkowskiSpace →L[ℝ] MinkowskiSpace :=
    (Matrix.diagonal (![-1, -1, 1, 1] : Fin 4 → ℝ)).mulVecLin.toContinuousLinearMap
  have hW_eq (z : MinkowskiSpace) : W z = wedgeReflection z := by
    ext i; fin_cases i <;> simp [W, wedgeReflection, Matrix.mulVec_diagonal]
  have hfun : classicalWave m hm g = fun z => classicalWave m hm f (W z) :=
    funext fun z => by rw [hW_eq z]; exact classicalWave_neg_reflect_xRotPi m hm f z
  have hpd (a : Fin 4) (z : MinkowskiSpace) :
      CoordinateCurvature.pd a (classicalWave m hm g) z =
        (![-1, -1, 1, 1] : Fin 4 → ℝ) a *
          CoordinateCurvature.pd a (classicalWave m hm f) (W z) := by
    rw [CoordinateCurvature.pd, CoordinateCurvature.pd, hfun]
    have hd : HasFDerivAt (classicalWave m hm f ∘ W)
        ((fderiv ℝ (classicalWave m hm f) (W z)).comp W) z :=
      ((ClassicalWaveModularEnergy.contDiff_classicalWave m hm f).differentiable
        (by simp) (W z)).hasFDerivAt.comp z W.hasFDerivAt
    change fderiv ℝ (classicalWave m hm f ∘ W) z (Pi.single a 1) = _
    rw [hd.fderiv, ContinuousLinearMap.comp_apply]
    have hWa :
        W (Pi.single a (1 : ℝ)) = ((![-1, -1, 1, 1] : Fin 4 → ℝ) a) • Pi.single a (1 : ℝ) := by
      ext i
      change ((Matrix.diagonal (![-1, -1, 1, 1] : Fin 4 → ℝ)).mulVec (Pi.single a 1)) i = _
      rw [Matrix.mulVec_diagonal]
      by_cases hi : i = a
      · subst hi; simp
      · simp [hi]
    rw [hWa, map_smul, smul_eq_mul]
  have hW0 : W (spacetimePoint 0 x) = spacetimePoint 0 (WithLp.toLp 2 ![-x 0, x 1, x 2]) := by
    rw [hW_eq]; ext i; fin_cases i <;> simp [spacetimePoint, wedgeReflection]
  rw [classicalWaveStressEnergy_eq_cwm, classicalWaveStressEnergy_eq_cwm,
    spacetimePoint_eq_cwm, spacetimePoint_eq_cwm,
    ClassicalWaveModularEnergy.classicalWaveStressEnergy_zero_zero,
    ClassicalWaveModularEnergy.classicalWaveStressEnergy_zero_zero,
    Fin.sum_univ_three, Fin.sum_univ_three]
  have h0 := hpd 0 (spacetimePoint 0 x)
  have h1 := hpd (0 : Fin 3).succ (spacetimePoint 0 x)
  have h2 := hpd (1 : Fin 3).succ (spacetimePoint 0 x)
  have h3 := hpd (2 : Fin 3).succ (spacetimePoint 0 x)
  have hφ : classicalWave m hm g (spacetimePoint 0 x) =
      classicalWave m hm f (spacetimePoint 0 (WithLp.toLp 2 ![-x 0, x 1, x 2])) := by
    rw [hfun]; dsimp only; rw [hW0]
  simp only [← spacetimePoint_eq_cwm, ← classicalWave_fun_eq_cwm]
  have hv0 : (![-1, -1, 1, 1] : Fin 4 → ℝ) 0 = -1 := rfl
  have hv1 : (![-1, -1, 1, 1] : Fin 4 → ℝ) (0 : Fin 3).succ = -1 := rfl
  have hv2 : (![-1, -1, 1, 1] : Fin 4 → ℝ) (1 : Fin 3).succ = 1 := rfl
  have hv3 : (![-1, -1, 1, 1] : Fin 4 → ℝ) (2 : Fin 3).succ = 1 := rfl
  rw [h0, h1, h2, h3, hφ, hW0, hv0, hv1, hv2, hv3]
  ring

private def x0FlipEquiv : Momentum ≃ₗᵢ[ℝ] Momentum :=
  { toFun := fun x => WithLp.toLp 2 ![-x 0, x 1, x 2]
    invFun := fun x => WithLp.toLp 2 ![-x 0, x 1, x 2]
    map_add' := fun x y => by
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i
      · change -(x 0 + y 0) = -x 0 + -y 0; ring
      · rfl
      · rfl
    map_smul' := fun r x => by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [mul_neg]
    left_inv := fun x => by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp
    right_inv := fun x => by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp
    norm_map' := fun x => by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs] }

private theorem cutLeftWedgeModularEnergy_eq_right_refl (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) :
    cutLeftWedgeModularEnergy m hm v f =
      cutWedgeModularEnergy m hm 0
        (-(PauliJordan.reflect
          (poincareActTestFn ((0, xRotPi) : PoincareCover)
            (poincareActTestFn ((-v, 1) : PoincareCover) f)))) := by
  rw [cutLeftWedgeModularEnergy_eq_translate m hm v f]
  let f₀ : SchwartzSpace4 := poincareActTestFn ((-v, 1) : PoincareCover) f
  have hf0_eq : poincareActTestFn (poincTransAux (-v)) f = f₀ := rfl
  rw [hf0_eq]
  unfold cutLeftWedgeModularEnergy cutWedgeModularEnergy
  apply congrArg ((2 * Real.pi) * ·)
  have hpre : x0FlipEquiv ⁻¹' leftHalfSpace 0 = rightHalfSpace 0 := by
    ext x
    simp only [Set.mem_preimage, leftHalfSpace, rightHalfSpace, Set.mem_ofPred_eq]
    have h0 : (x0FlipEquiv x) 0 = -x 0 := rfl
    have hz : (0 : MinkowskiSpace) 1 = 0 := rfl
    rw [h0, hz]
    constructor <;> intro h <;> linarith
  have hcov := x0FlipEquiv.measurePreserving.setIntegral_preimage_emb
    x0FlipEquiv.toHomeomorph.measurableEmbedding
    (fun y : Momentum =>
      ((0 : MinkowskiSpace) 1 - y 0) *
        classicalWaveStressEnergy m hm f₀ (spacetimePoint ((0 : MinkowskiSpace) 0) y) 0 0)
    (leftHalfSpace 0)
  rw [hpre] at hcov
  rw [← hcov]
  refine setIntegral_congr_fun
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).measurableSet
    fun x _ => ?_
  have h0 : (x0FlipEquiv x) 0 = -x 0 := rfl
  have hz1 : (0 : MinkowskiSpace) 1 = 0 := rfl
  have hz0 : (0 : MinkowskiSpace) 0 = 0 := rfl
  rw [h0, hz1, hz0, sub_neg_eq_add, zero_add, sub_zero,
    classicalWaveStressEnergy_neg_reflect_xRotPi m hm f₀ x]
  rfl

private theorem cutWedge_sub_cutLeft_zero (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    cutWedgeModularEnergy m hm 0 f - cutLeftWedgeModularEnergy m hm 0 f =
      wedgeCoherentModularEnergy m hm f := by
  rw [ClassicalWaveModularEnergy.wedgeCoherentModularEnergy_eq_boost_stressEnergy_integral]
  unfold cutWedgeModularEnergy cutLeftWedgeModularEnergy
  rw [← mul_sub]
  apply congrArg ((2 * Real.pi) * ·)
  have hR : MeasurableSet (rightHalfSpace 0) :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).measurableSet
  have hL : MeasurableSet (leftHalfSpace 0) :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const).measurableSet
  have hdisj : Disjoint (rightHalfSpace 0) (leftHalfSpace 0) :=
    Set.disjoint_left.mpr fun x h1 h2 => by
      change (0 : MinkowskiSpace) 1 < x 0 at h1
      change x 0 < (0 : MinkowskiSpace) 1 at h2
      exact lt_asymm h1 h2
  have hae_union : rightHalfSpace 0 ∪ leftHalfSpace 0 =ᵐ[volume] (Set.univ : Set Momentum) := by
    have hmp := splitSpatialMeasEquiv_measurePreserving
    have hzero : volume ({x : Momentum | x 0 = 0}) = 0 := by
      have hset : {x : Momentum | x 0 = 0} =
          splitSpatialMeasEquiv ⁻¹' ({0} ×ˢ (Set.univ : Set (Fin 2 → ℝ))) := by
        ext x; simp [splitSpatialMeasEquiv]
      rw [hset, hmp.measure_preimage
        (MeasurableSet.prod (measurableSet_singleton 0) MeasurableSet.univ).nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    rw [MeasureTheory.ae_eq_set]
    constructor
    · simp
    · refine measure_mono_null (fun x hx => ?_) hzero
      simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_union, not_or, true_and,
        rightHalfSpace, leftHalfSpace, Set.mem_ofPred_eq, not_lt] at hx
      have h0 : (0 : MinkowskiSpace) 1 = 0 := rfl
      rw [h0] at hx
      exact le_antisymm hx.1 hx.2
  let g : Momentum → ℝ := fun x =>
    x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0
  have hg_int : Integrable g :=
    ClassicalWaveModularEnergy.integrable_boost_classicalWaveStressEnergy m hm f
  have h1 : (∫ x in rightHalfSpace 0,
      (x 0 - (0 : MinkowskiSpace) 1) *
        classicalWaveStressEnergy m hm f (spacetimePoint ((0 : MinkowskiSpace) 0) x) 0 0) =
      ∫ x in rightHalfSpace 0, g x := by
    refine setIntegral_congr_fun hR fun x _ => ?_; simp [g]
  have h2 : (∫ x in leftHalfSpace 0,
      ((0 : MinkowskiSpace) 1 - x 0) *
        classicalWaveStressEnergy m hm f (spacetimePoint ((0 : MinkowskiSpace) 0) x) 0 0) =
      -(∫ x in leftHalfSpace 0, g x) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun hL fun x _ => ?_; simp [g]
  rw [h1, h2, sub_neg_eq_add, ← setIntegral_union hdisj hL hg_int.integrableOn hg_int.integrableOn,
    setIntegral_congr_set hae_union, setIntegral_univ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only [g]
  rw [classicalWaveStressEnergy_eq_cwm, spacetimePoint_eq_cwm]

end RouteAEnergyAndSecondMoment

section CutWedgeEntropyMain

theorem shifted_wedge_cut_coherent_arakiRelativeEntropy (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) :
    0 ≤ cutWedgeModularEnergy m hm v f ∧
    arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v f) =
      ENNReal.ofReal (cutWedgeModularEnergy m hm v f) ∧
    arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v f) < ⊤ := by
  rw [arakiRelativeEntropy_shiftedWedge_eq_zero m hm v f,
    cutWedgeModularEnergy_eq_translate m hm v f]
  exact shifted_wedge_cut_coherent_arakiRelativeEntropy_zero m hm
    (poincareActTestFn (poincTransAux (-v)) f)

theorem shifted_left_wedge_cut_coherent_arakiRelativeEntropy (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) :
    0 ≤ cutLeftWedgeModularEnergy m hm v f ∧
    arakiRelativeEntropy (shiftedLeftWedgeCutRelativeData m hm v f) =
      ENNReal.ofReal (cutLeftWedgeModularEnergy m hm v f) ∧
    arakiRelativeEntropy (shiftedLeftWedgeCutRelativeData m hm v f) < ⊤ := by
  rw [arakiRelativeEntropy_shiftedLeftWedge_eq_right m hm v f,
    cutLeftWedgeModularEnergy_eq_right_refl m hm v f]
  exact shifted_wedge_cut_coherent_arakiRelativeEntropy_zero m hm
    (-(PauliJordan.reflect
      (poincareActTestFn ((0, xRotPi) : PoincareCover)
        (poincareActTestFn ((-v, 1) : PoincareCover) f))))

theorem poincare_wedge_cut_coherent_arakiRelativeEntropy (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (f : SchwartzSpace4) :
    0 ≤ cutWedgeModularEnergy m hm 0 (poincareActTestFn g⁻¹ f) ∧
    arakiRelativeEntropy (poincareWedgeCutRelativeData m hm g f) =
      ENNReal.ofReal (cutWedgeModularEnergy m hm 0 (poincareActTestFn g⁻¹ f)) ∧
    arakiRelativeEntropy (poincareWedgeCutRelativeData m hm g f) < ⊤ := by
  rw [arakiRelativeEntropy_poincareWedge_eq_zero m hm g f]
  exact shifted_wedge_cut_coherent_arakiRelativeEntropy_zero m hm (poincareActTestFn g⁻¹ f)

theorem poincare_null_shifted_wedge_cut_arakiRelativeEntropy (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (s : ℝ) (f : SchwartzSpace4) :
    let ts : PoincareCover := (![s, s, 0, 0], 1)
    let gs : PoincareCover := g * ts
    0 ≤ cutWedgeModularEnergy m hm ![s, s, 0, 0] (poincareActTestFn g⁻¹ f) ∧
    arakiRelativeEntropy (poincareWedgeCutRelativeData m hm gs f) =
      ENNReal.ofReal (cutWedgeModularEnergy m hm ![s, s, 0, 0] (poincareActTestFn g⁻¹ f)) ∧
    arakiRelativeEntropy (poincareWedgeCutRelativeData m hm gs f) < ⊤ := by
  let ts : PoincareCover := poincTransAux ![s, s, 0, 0]
  have hts : ts⁻¹ = poincTransAux (-![s, s, 0, 0]) := poincTransAux_inv ![s, s, 0, 0]
  have hact : poincareActTestFn (g * ts)⁻¹ f =
      poincareActTestFn (poincTransAux (-![s, s, 0, 0])) (poincareActTestFn g⁻¹ f) := by
    rw [mul_inv_rev, hts, poincareActTestFn_mul]
  change 0 ≤ cutWedgeModularEnergy m hm ![s, s, 0, 0] (poincareActTestFn g⁻¹ f) ∧
    arakiRelativeEntropy (poincareWedgeCutRelativeData m hm (g * ts) f) =
      ENNReal.ofReal (cutWedgeModularEnergy m hm ![s, s, 0, 0] (poincareActTestFn g⁻¹ f)) ∧
    arakiRelativeEntropy (poincareWedgeCutRelativeData m hm (g * ts) f) < ⊤
  rw [cutWedgeModularEnergy_eq_translate m hm ![s, s, 0, 0] (poincareActTestFn g⁻¹ f), ← hact]
  exact poincare_wedge_cut_coherent_arakiRelativeEntropy m hm (g * ts) f

end CutWedgeEntropyMain

section MandatoryControlsAndWitnesses

open scoped ContDiff

theorem cut_wedge_supp_right_recovers_shifted_coherent (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4)
    (hfWv : Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' shiftedRindlerWedge v) :
    arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v f) =
      arakiRelativeEntropy (shiftedWedgeWeylRelativeData m hm v f hfWv) ∧
    cutWedgeModularEnergy m hm v f =
      wedgeCoherentModularEnergy m hm f - wedgeShiftEnergyFlux m hm v f ∧
    arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v f) =
      ENNReal.ofReal (wedgeCoherentModularEnergy m hm f - wedgeShiftEnergyFlux m hm v f) := by
  have hsame : arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v f) =
      arakiRelativeEntropy (shiftedWedgeWeylRelativeData m hm v f hfWv) :=
    arakiRelativeEntropy_eq_of_same_data rfl rfl rfl
  obtain ⟨hnn1, heq1, _⟩ := shifted_wedge_cut_coherent_arakiRelativeEntropy m hm v f
  obtain ⟨hnn2, heq2, _⟩ := shifted_wedge_coherent_arakiRelativeEntropy m hm v f hfWv
  have hof : ENNReal.ofReal (cutWedgeModularEnergy m hm v f) =
      ENNReal.ofReal (wedgeCoherentModularEnergy m hm f - wedgeShiftEnergyFlux m hm v f) := by
    rw [← heq1, hsame, heq2]
  have hE : cutWedgeModularEnergy m hm v f =
      wedgeCoherentModularEnergy m hm f - wedgeShiftEnergyFlux m hm v f :=
    (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp hof
  exact ⟨hsame, hE, by rw [hsame, heq2]⟩

theorem cut_wedge_supp_left_eq_zero (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4)
    (hfLv : Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' shiftedLeftRindlerWedge v) :
    arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v f) = 0 ∧
    cutWedgeModularEnergy m hm v f = 0 := by
  have h0 : arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v f) = 0 :=
    arakiRelativeEntropy_shiftedWedgeCut_eq_zero_of_left m hm v f hfLv
  obtain ⟨hnn, heq, _⟩ := shifted_wedge_cut_coherent_arakiRelativeEntropy m hm v f
  have hle : cutWedgeModularEnergy m hm v f ≤ 0 :=
    ENNReal.ofReal_eq_zero.mp (heq.symm.trans h0)
  exact ⟨h0, le_antisymm hle hnn⟩

theorem cut_wedge_sub_opposite_eq_full_boost_energy (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) :
    (arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v f)).toReal -
      (arakiRelativeEntropy (shiftedLeftWedgeCutRelativeData m hm v f)).toReal =
      wedgeCoherentModularEnergy m hm f - wedgeShiftEnergyFlux m hm v f ∧
    cutWedgeModularEnergy m hm v f - cutLeftWedgeModularEnergy m hm v f =
      wedgeCoherentModularEnergy m hm f - wedgeShiftEnergyFlux m hm v f := by
  have hE : cutWedgeModularEnergy m hm v f - cutLeftWedgeModularEnergy m hm v f =
      wedgeCoherentModularEnergy m hm f - wedgeShiftEnergyFlux m hm v f := by
    rw [cutWedgeModularEnergy_eq_translate m hm v f,
      cutLeftWedgeModularEnergy_eq_translate m hm v f,
      cutWedge_sub_cutLeft_zero m hm (poincareActTestFn (poincTransAux (-v)) f)]
    exact wedgeCoherentModularEnergy_shift_formula m hm v f
  obtain ⟨hnnR, heqR, _⟩ := shifted_wedge_cut_coherent_arakiRelativeEntropy m hm v f
  obtain ⟨hnnL, heqL, _⟩ := shifted_left_wedge_cut_coherent_arakiRelativeEntropy m hm v f
  rw [heqR, heqL, ENNReal.toReal_ofReal hnnR, ENNReal.toReal_ofReal hnnL]
  exact ⟨hE, hE⟩

theorem cut_wedge_sub_opposite_zero_eq_boost_generator (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) :
    ∃ hdom : wedgeWeylState m hm f ∈ (fockBoostGroup m hm).generator.domain,
      (arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm 0 f)).toReal -
        (arakiRelativeEntropy (shiftedLeftWedgeCutRelativeData m hm 0 f)).toReal =
        -(inner ℂ (wedgeWeylState m hm f)
          ((fockBoostGroup m hm).generator.toFun ⟨wedgeWeylState m hm f, hdom⟩)).re := by
  obtain ⟨hdom, _, hgen⟩ := wedgeWeylState_mem_boostGenerator_domain m hm f
  refine ⟨hdom, ?_⟩
  rw [(cut_wedge_sub_opposite_eq_full_boost_energy m hm 0 f).1]
  have hflux0 : wedgeShiftEnergyFlux m hm 0 f = 0 := by
    unfold wedgeShiftEnergyFlux; simp
  rw [hflux0, sub_zero, hgen]

private def originRadialCutBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩

private def originRadialCutFun (x : Position) : ℝ :=
  originRadialCutBump (x 0) * originRadialCutBump (x 1) *
    originRadialCutBump (x 2) * originRadialCutBump (x 3)

private theorem originRadialCutFun_smooth : ContDiff ℝ ∞ originRadialCutFun :=
  (((originRadialCutBump.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).mul
    (originRadialCutBump.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff)).mul
    (originRadialCutBump.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff)).mul
    (originRadialCutBump.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff)

private theorem originRadialCutFun_hasCompactSupport : HasCompactSupport originRadialCutFun := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Position) 1) ?_
  intro x hx
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hcoord (i : Fin 4) : |x i| < 1 / 8 := by
    have hbi : originRadialCutBump (x i) ≠ 0 := by
      intro hz
      apply hx
      dsimp only [originRadialCutFun]
      fin_cases i
      · change originRadialCutBump (x 0) = 0 at hz; simp [hz]
      · change originRadialCutBump (x 1) = 0 at hz; simp [hz]
      · change originRadialCutBump (x 2) = 0 at hz; simp [hz]
      · change originRadialCutBump (x 3) = 0 at hz; simp [hz]
    have hmem : x i ∈ Function.support originRadialCutBump := hbi
    rw [originRadialCutBump.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
    exact hmem
  have hsq : ‖x‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2; have h3 := hcoord 3
    have h0s : x 0 ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0.le 2
    have h1s : x 1 ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1.le 2
    have h2s : x 2 ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2.le 2
    have h3s : x 3 ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3.le 2
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg x) zero_le_one).mp hsq

private def originRadialCutTestFn : SchwartzSpace4 :=
  originRadialCutFun_hasCompactSupport.toSchwartzMap originRadialCutFun_smooth

private theorem originRadialCutTestFn_zero : originRadialCutTestFn 0 = 1 := by
  have hb0 : originRadialCutBump 0 = 1 :=
    originRadialCutBump.one_of_mem_closedBall
      (by simp [originRadialCutBump, Metric.mem_closedBall])
  change originRadialCutBump (0 : ℝ) * originRadialCutBump (0 : ℝ) *
    originRadialCutBump (0 : ℝ) * originRadialCutBump (0 : ℝ) = 1
  simp [hb0]

private theorem originRadialCutTestFn_sym :
    -(PauliJordan.reflect
        (poincareActTestFn ((0, xRotPi) : PoincareCover) originRadialCutTestFn)) =
      -originRadialCutTestFn := by
  congr 1
  ext x
  let gRot : PoincareCover := (0, xRotPi)
  change PauliJordan.reflect (poincareActTestFn gRot originRadialCutTestFn) x =
    originRadialCutTestFn x
  rw [PauliJordan.reflect_apply, poincareActTestFn_eq_inverse]
  have hinv : (sl2c_to_lorentz xRotPi)⁻¹ = sl2c_to_lorentz xRotPi :=
    inv_eq_of_mul_eq_one_right sl2c_to_lorentz_xRotPi_sq
  have hvec : (WithLp.toLp 2 (((sl2c_to_lorentz gRot.2)⁻¹).val.mulVec
      (WithLp.ofLp (-x) - gRot.1)) : Position) = WithLp.toLp 2 ![-x 0, -x 1, x 2, x 3] := by
    apply WithLp.ofLp_injective 2
    change ((sl2c_to_lorentz xRotPi)⁻¹).val.mulVec (WithLp.ofLp (-x) - 0) =
      ![-x 0, -x 1, x 2, x 3]
    rw [hinv, sub_zero, sl2c_to_lorentz_xRotPi_val]
    ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
  change originRadialCutTestFn (WithLp.toLp 2 (((sl2c_to_lorentz gRot.2)⁻¹).val.mulVec
    (WithLp.ofLp (-x) - gRot.1))) = originRadialCutTestFn x
  rw [hvec]
  change originRadialCutFun (WithLp.toLp 2 ![-x 0, -x 1, x 2, x 3]) = originRadialCutFun x
  unfold originRadialCutFun
  simp [originRadialCutBump.neg]

private theorem originRadialCutTestFn_re_pos :
    0 < (massShellRestrictionFn 1 one_pos originRadialCutTestFn 0).re := by
  let f := originRadialCutTestFn
  have hre_eq : (massShellRestrictionFn 1 one_pos f 0).re =
      ∫ x : Position, Real.cos (2 * Real.pi * x 0) * f x := by
    unfold massShellRestrictionFn
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    have hint : Integrable (fun x : Position =>
        Complex.exp ((2 * Real.pi * inner ℝ x (massShellEmbed 1 one_pos 0) : ℝ) * Complex.I) *
          (f x : ℂ)) :=
      (toComplexSchwartz f).integrable.bdd_mul
        (by fun_prop : Continuous fun x : Position =>
          Complex.exp ((2 * Real.pi * inner ℝ x (massShellEmbed 1 one_pos 0) : ℝ) *
            Complex.I)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ => by
          simpa only [Complex.norm_exp_ofReal_mul_I] using (le_refl (1 : ℝ)))
    have hcomm := (Complex.reCLM.integral_comp_comm hint).symm
    refine hcomm.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
    dsimp only
    have hinner : inner ℝ x (massShellEmbed 1 one_pos 0) = x 0 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_four, massShellEmbed, WithLp.equiv_symm_apply,
        WithLp.equiv_apply, onShellEnergy_zero, PiLp.zero_apply, RCLike.inner_apply,
        conj_trivial, zero_mul, add_zero, one_mul]
    rw [hinner]
    change (Complex.exp (((2 * Real.pi * x 0 : ℝ) : ℂ) * Complex.I) * (f x : ℂ)).re = _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  rw [hre_eq]
  have hcont : Continuous (fun x : Position => Real.cos (2 * Real.pi * x 0) * f x) :=
    (Real.continuous_cos.comp
      (continuous_const.mul (PiLp.continuous_apply 2 _ 0))).mul f.continuous
  have hint : Integrable (fun x : Position => Real.cos (2 * Real.pi * x 0) * f x) :=
    f.integrable.bdd_mul
      (Real.continuous_cos.comp
        (continuous_const.mul (PiLp.continuous_apply 2 _ 0))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (2 * Real.pi * x 0))
  have hnn : ∀ x : Position, 0 ≤ Real.cos (2 * Real.pi * x 0) * f x := fun x => by
    by_cases hx : f x = 0
    · rw [hx, mul_zero]
    · have hbi : originRadialCutBump (x 0) ≠ 0 := by
        intro hz
        apply hx
        change originRadialCutBump (x 0) * originRadialCutBump (x 1) *
          originRadialCutBump (x 2) * originRadialCutBump (x 3) = 0
        rw [hz]; ring
      have hmem : x 0 ∈ Function.support originRadialCutBump := hbi
      rw [originRadialCutBump.support_eq, Metric.mem_ball, dist_zero_right,
        Real.norm_eq_abs] at hmem
      have hcos : 0 ≤ Real.cos (2 * Real.pi * x 0) := by
        apply Real.cos_nonneg_of_mem_Icc
        have hb := abs_lt.mp hmem
        have hrout : originRadialCutBump.rOut = 1 / 8 := rfl
        rw [hrout] at hb
        constructor <;> nlinarith [Real.pi_pos]
      have hfnn : 0 ≤ f x := by
        change 0 ≤ originRadialCutBump (x 0) * originRadialCutBump (x 1) *
          originRadialCutBump (x 2) * originRadialCutBump (x 3)
        exact mul_nonneg (mul_nonneg (mul_nonneg (originRadialCutBump.nonneg' _)
          (originRadialCutBump.nonneg' _)) (originRadialCutBump.nonneg' _))
          (originRadialCutBump.nonneg' _)
      exact mul_nonneg hcos hfnn
  exact integral_pos_of_integrable_nonneg_ne_zero (x := (0 : Position))
    hcont hint hnn (by simp [f, originRadialCutTestFn_zero])

theorem cut_wave_origin_strictly_positive_both_wedges_witness :
    ∃ f : SchwartzSpace4,
      f 0 ≠ 0 ∧
      ¬ (Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge) ∧
      ¬ (Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' leftRindlerWedge) ∧
      0 < cutWedgeModularEnergy 1 one_pos 0 f ∧
      0 < cutLeftWedgeModularEnergy 1 one_pos 0 f ∧
      0 < arakiRelativeEntropy (shiftedWedgeCutRelativeData 1 one_pos 0 f) ∧
      arakiRelativeEntropy (shiftedWedgeCutRelativeData 1 one_pos 0 f) < ⊤ ∧
      0 < arakiRelativeEntropy (shiftedLeftWedgeCutRelativeData 1 one_pos 0 f) ∧
      arakiRelativeEntropy (shiftedLeftWedgeCutRelativeData 1 one_pos 0 f) < ⊤ := by
  let f : SchwartzSpace4 := originRadialCutTestFn
  have hf0_ne : f 0 ≠ 0 := by rw [show f 0 = 1 from originRadialCutTestFn_zero]; exact one_ne_zero
  have hnotR : ¬ (Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge) := by
    intro hsub
    have h0 : WithLp.ofLp (0 : Position) ∈ rightRindlerWedge := hsub hf0_ne
    change |(0 : ℝ)| < 0 at h0; simp at h0
  have hnotL : ¬ (Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' leftRindlerWedge) := by
    intro hsub
    have h0 : WithLp.ofLp (0 : Position) ∈ leftRindlerWedge := hsub hf0_ne
    change |(0 : ℝ)| < -0 at h0; simp at h0
  have hsym_f : -(PauliJordan.reflect (poincareActTestFn ((0, xRotPi) : PoincareCover) f)) = -f :=
    originRadialCutTestFn_sym
  have hT_neg (z : MinkowskiSpace) :
      classicalWaveStressEnergy 1 one_pos (-f) z 0 0 =
        classicalWaveStressEnergy 1 one_pos f z 0 0 := by
    have hwf : classicalWave 1 one_pos (-f) = fun y => -(classicalWave 1 one_pos f y) := by
      funext y
      rw [classicalWave_eq_cwm, classicalWave_eq_cwm]
      have h1 := ClassicalWaveModularEnergy.classicalWave_smul 1 one_pos (-1) f y
      simpa only [neg_one_smul, neg_one_mul] using h1
    rw [classicalWaveStressEnergy_eq_cwm, classicalWaveStressEnergy_eq_cwm,
      ClassicalWaveModularEnergy.classicalWaveStressEnergy_zero_zero,
      ClassicalWaveModularEnergy.classicalWaveStressEnergy_zero_zero]
    have hpd (a : Fin 4) : CoordinateCurvature.pd a (classicalWave 1 one_pos (-f)) z =
        -CoordinateCurvature.pd a (classicalWave 1 one_pos f) z := by
      rw [CoordinateCurvature.pd, CoordinateCurvature.pd, hwf]
      have hdiff : DifferentiableAt ℝ (classicalWave 1 one_pos f) z :=
        (ClassicalWaveModularEnergy.contDiff_classicalWave 1 one_pos f).differentiable (by simp) z
      have hd := hdiff.hasFDerivAt.fun_neg
      change fderiv ℝ (fun y => -classicalWave 1 one_pos f y) z (Pi.single a 1) = _
      rw [hd.fderiv]; rfl
    simp only [← classicalWave_fun_eq_cwm]
    simp_rw [hpd]
    rw [hwf]
    simp only [neg_sq]
  have hT_even (x : Momentum) :
      classicalWaveStressEnergy 1 one_pos f (spacetimePoint 0 (x0FlipEquiv x)) 0 0 =
        classicalWaveStressEnergy 1 one_pos f (spacetimePoint 0 x) 0 0 := by
    have h1 := classicalWaveStressEnergy_neg_reflect_xRotPi 1 one_pos f x
    rw [hsym_f, hT_neg] at h1
    exact h1.symm
  have hL_eq_R : cutLeftWedgeModularEnergy 1 one_pos 0 f =
      cutWedgeModularEnergy 1 one_pos 0 f := by
    rw [cutLeftWedgeModularEnergy_eq_right_refl 1 one_pos 0 f]
    have h0 : ((-(0 : MinkowskiSpace), (1 : SL2C)) : PoincareCover) = (1 : PoincareCover) := by
      change (-(0 : MinkowskiSpace), (1 : SL2C)) = ((0 : MinkowskiSpace), (1 : SL2C))
      exact congrArg (·, (1 : SL2C)) neg_zero
    have hact1 : poincareActTestFn ((-(0 : MinkowskiSpace), (1 : SL2C)) : PoincareCover) f = f := by
      rw [h0]; exact poincareActTestFn_one f
    rw [hact1, hsym_f]
    unfold cutWedgeModularEnergy
    apply congrArg ((2 * Real.pi) * ·)
    refine setIntegral_congr_fun
      (isOpen_lt continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).measurableSet
      fun x _ => by rw [hT_neg]
  have hre_pos : 0 < (massShellRestrictionFn 1 one_pos f 0).re := originRadialCutTestFn_re_pos
  have hfn_ne : massShellRestrictionFn 1 one_pos f 0 ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
  have hE_tot_pos :
      0 < ∫ x : Momentum, classicalWaveStressEnergy 1 one_pos f (spacetimePoint 0 x) 0 0 := by
    simp_rw [classicalWaveStressEnergy_eq_cwm, spacetimePoint_eq_cwm]
    rw [ClassicalWaveModularEnergy.classicalWave_totalEnergy_eq_massShell]
    apply mul_pos Real.pi_pos
    have hint : Integrable (fun p : Momentum => ‖massShellRestrictionFn 1 one_pos f p‖ ^ 2) := by
      have h := (massShellRestrictionSchwartz 1 one_pos f).memLp 2 (by norm_num) volume
      have h2 := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
      refine h2.congr (Filter.Eventually.of_forall fun p => ?_)
      dsimp only; rw [massShellRestrictionSchwartz_eq]
    exact integral_pos_of_integrable_nonneg_ne_zero (x := (0 : Momentum))
      ((massShellRestrictionFn_continuous 1 one_pos f).norm.pow 2) hint
      (fun _ => sq_nonneg _) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hfn_ne))
  have hex_pos :
      ∃ x : Momentum, 0 < classicalWaveStressEnergy 1 one_pos f (spacetimePoint 0 x) 0 0 := by
    by_contra hall
    push Not at hall
    have hzero :
        ∫ x : Momentum, classicalWaveStressEnergy 1 one_pos f (spacetimePoint 0 x) 0 0 = 0 :=
      integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x =>
        le_antisymm (hall x)
          (ClassicalWaveModularEnergy.classicalWaveStressEnergy_zero_zero_nonneg 1 one_pos f _))
    linarith
  obtain ⟨x₀, hx₀⟩ := hex_pos
  have hT_cont : Continuous (fun x : Momentum =>
      classicalWaveStressEnergy 1 one_pos f (spacetimePoint 0 x) 0 0) := by
    have hs : Continuous (fun z : MinkowskiSpace =>
        ClassicalWaveModularEnergy.classicalWaveStressEnergy 1 one_pos f z 0 0) :=
      continuousOn_univ.mp
        (ClassicalWaveModularEnergy.classicalWaveStressEnergy_smooth 1 one_pos f 0 0).continuousOn
    refine hs.comp ?_
    exact continuous_pi fun i => Fin.cases continuous_const
      (fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).continuous) i
  have hex_right : ∃ x : Momentum, x ∈ rightHalfSpace 0 ∧
      0 < classicalWaveStressEnergy 1 one_pos f (spacetimePoint 0 x) 0 0 := by
    by_cases hpos : 0 < x₀ 0
    · exact ⟨x₀, hpos, hx₀⟩
    · by_cases hneg : x₀ 0 < 0
      · refine ⟨x0FlipEquiv x₀, ?_, ?_⟩
        · change (0 : MinkowskiSpace) 1 < -x₀ 0; simp; linarith
        · rw [hT_even]; exact hx₀
      · have hopen : IsOpen {x : Momentum |
            0 < classicalWaveStressEnergy 1 one_pos f (spacetimePoint 0 x) 0 0} :=
          isOpen_lt continuous_const hT_cont
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
        let y : Momentum := x₀ + (δ / 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
        have hns : ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Momentum)‖ = 1 := by
          rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
          simp
        have hy_mem : y ∈ Metric.ball x₀ δ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (by positivity), hns, mul_one]
          linarith
        have hy0 : 0 < y 0 := by
          have hx0_eq : x₀ 0 = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
          change x₀ 0 + (δ / 2) * (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Momentum) 0 > 0
          simp [hx0_eq]; linarith
        exact ⟨y, hy0, hball hy_mem⟩
  obtain ⟨xR, hxR_mem, hxR_pos⟩ := hex_right
  have hcutR_pos : 0 < cutWedgeModularEnergy 1 one_pos 0 f := by
    unfold cutWedgeModularEnergy
    apply mul_pos (by positivity)
    have hmeasR : MeasurableSet (rightHalfSpace 0) :=
      (isOpen_lt continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).measurableSet
    have hint_g : IntegrableOn (fun x : Momentum =>
        (x 0 - (0 : MinkowskiSpace) 1) *
          classicalWaveStressEnergy 1 one_pos f (spacetimePoint ((0 : MinkowskiSpace) 0) x) 0 0)
        (rightHalfSpace 0) := by
      have h := (ClassicalWaveModularEnergy.integrable_boost_classicalWaveStressEnergy
        1 one_pos f).integrableOn (s := rightHalfSpace 0)
      refine h.congr_fun (fun x _ => ?_) hmeasR
      dsimp only
      rw [← classicalWaveStressEnergy_eq_cwm, ← spacetimePoint_eq_cwm]
      have hz0 : (0 : MinkowskiSpace) 0 = 0 := rfl
      have hz1 : (0 : MinkowskiSpace) 1 = 0 := rfl
      rw [hz0, hz1, sub_zero]
    have hnn_g : ∀ᵐ x : Momentum ∂(volume.restrict (rightHalfSpace 0)),
        0 ≤ (x 0 - (0 : MinkowskiSpace) 1) *
          classicalWaveStressEnergy 1 one_pos f
            (spacetimePoint ((0 : MinkowskiSpace) 0) x) 0 0 := by
      rw [ae_restrict_iff' hmeasR]
      refine Filter.Eventually.of_forall fun x hx => ?_
      have hx0 : 0 < x 0 := hx
      have hsub : 0 ≤ x 0 - (0 : MinkowskiSpace) 1 := by simp; linarith
      exact mul_nonneg hsub
        (ClassicalWaveModularEnergy.classicalWaveStressEnergy_zero_zero_nonneg 1 one_pos f _)
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn_g hint_g]
    let U : Set Momentum := {x : Momentum | 0 < x 0 ∧
      0 < classicalWaveStressEnergy 1 one_pos f (spacetimePoint 0 x) 0 0}
    have hU_open : IsOpen U := by
      have hU_eq : U = {x : Momentum | (0 : ℝ) < (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x} ∩
          {x : Momentum | 0 < classicalWaveStressEnergy 1 one_pos f (spacetimePoint 0 x) 0 0} := rfl
      rw [hU_eq]
      exact (isOpen_lt continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
        (isOpen_lt continuous_const hT_cont)
    have hU_sub : U ⊆ Function.support (fun x : Momentum =>
        (x 0 - (0 : MinkowskiSpace) 1) *
          classicalWaveStressEnergy 1 one_pos f (spacetimePoint ((0 : MinkowskiSpace) 0) x) 0 0) ∩
        rightHalfSpace 0 := by
      intro x hx
      refine ⟨?_, hx.1⟩
      rw [Function.mem_support]
      have hsub : x 0 - (0 : MinkowskiSpace) 1 = x 0 := by simp
      have hz0 : (0 : MinkowskiSpace) 0 = 0 := rfl
      rw [hsub, hz0]
      exact (mul_pos hx.1 hx.2).ne'
    exact lt_of_lt_of_le (hU_open.measure_pos volume ⟨xR, hxR_mem, hxR_pos⟩) (measure_mono hU_sub)
  have hcutL_pos : 0 < cutLeftWedgeModularEnergy 1 one_pos 0 f := by rwa [hL_eq_R]
  obtain ⟨_, hSR_eq, hSR_lt⟩ := shifted_wedge_cut_coherent_arakiRelativeEntropy 1 one_pos 0 f
  obtain ⟨_, hSL_eq, hSL_lt⟩ := shifted_left_wedge_cut_coherent_arakiRelativeEntropy 1 one_pos 0 f
  refine ⟨f, hf0_ne, hnotR, hnotL, hcutR_pos, hcutL_pos, ?_, hSR_lt, ?_, hSL_lt⟩
  · rw [hSR_eq, ENNReal.ofReal_pos]; exact hcutR_pos
  · rw [hSL_eq, ENNReal.ofReal_pos]; exact hcutL_pos

theorem cut_wedge_supp_right_nonzero_witness :
    ∃ (f : SchwartzSpace4)
      (hfW1 : Function.support (f : Position → ℝ) ⊆
        WithLp.ofLp ⁻¹' shiftedRindlerWedge ![0, 1, 0, 0]),
      massShellRestriction 1 one_pos f ≠ 0 ∧
      0 < cutWedgeModularEnergy 1 one_pos ![0, 1, 0, 0] f ∧
      arakiRelativeEntropy (shiftedWedgeCutRelativeData 1 one_pos ![0, 1, 0, 0] f) =
        arakiRelativeEntropy (shiftedWedgeWeylRelativeData 1 one_pos ![0, 1, 0, 0] f hfW1) := by
  obtain ⟨f, hfW1, _, hfne, _, _, _, _⟩ := wedge_coherent_araki_nonzero_finite_witness
  obtain ⟨hsame, hE, _⟩ :=
    cut_wedge_supp_right_recovers_shifted_coherent 1 one_pos ![0, 1, 0, 0] f hfW1
  have hf_shift_ne :
      massShellRestriction 1 one_pos
        (poincareActTestFn (poincTransAux (-![0, 1, 0, 0])) f) ≠ 0 := by
    rw [← poincareOneParticle_restriction]
    intro h0
    apply hfne
    apply (poincareOneParticle 1 one_pos (poincTransAux (-![0, 1, 0, 0]))).injective
    simpa only [map_zero] using h0
  have hf_shift_supp : Function.support
      ((poincareActTestFn (poincTransAux (-![0, 1, 0, 0])) f : SchwartzSpace4) : Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' rightRindlerWedge := by
    intro x hx
    rw [Function.mem_support, poincareActTestFn_eq_inverse] at hx
    change f (WithLp.toLp 2 (((sl2c_to_lorentz (1 : SL2C))⁻¹).val.mulVec
        (WithLp.ofLp x - (-![0, 1, 0, 0])))) ≠ 0 at hx
    let shift : Position := WithLp.toLp 2 (![0, 1, 0, 0] : Fin 4 → ℝ)
    have hval : WithLp.toLp 2 (((sl2c_to_lorentz (1 : SL2C))⁻¹).val.mulVec
        (WithLp.ofLp x - (-![0, 1, 0, 0]))) = x + shift := by
      apply WithLp.ofLp_injective 2
      rw [map_one, inv_one, RestrictedLorentzGroup.one_val, Matrix.one_mulVec, sub_neg_eq_add]
      rfl
    rw [hval] at hx
    have hmem := hfW1 hx
    change |(x + shift) 0 - 0| < (x + shift) 1 - 1 at hmem
    change |x 0| < x 1
    have h0 : (x + shift) 0 - 0 = x 0 := by
      change x 0 + 0 - 0 = x 0; ring
    have h1 : (x + shift) 1 - 1 = x 1 := by
      change x 1 + 1 - 1 = x 1; ring
    rwa [h0, h1] at hmem
  obtain ⟨_, hnn0, hval0, _, hzero0, _⟩ :=
    wedge_coherent_arakiRelativeEntropy 1 one_pos
      (poincareActTestFn (poincTransAux (-![0, 1, 0, 0])) f) hf_shift_supp
  have hS_pos : 0 < arakiRelativeEntropy
      (wedgeWeylRelativeData 1 one_pos
        (poincareActTestFn (poincTransAux (-![0, 1, 0, 0])) f) hf_shift_supp) := by
    rw [pos_iff_ne_zero]
    intro hz
    exact hf_shift_ne (hzero0.mp hz)
  have hK_pos : 0 < wedgeCoherentModularEnergy 1 one_pos
      (poincareActTestFn (poincTransAux (-![0, 1, 0, 0])) f) := by
    by_contra hle
    push Not at hle
    have h0 : wedgeCoherentModularEnergy 1 one_pos
        (poincareActTestFn (poincTransAux (-![0, 1, 0, 0])) f) = 0 := le_antisymm hle hnn0
    rw [h0, ENNReal.ofReal_zero] at hval0
    exact hS_pos.ne' hval0
  have hcut_pos : 0 < cutWedgeModularEnergy 1 one_pos ![0, 1, 0, 0] f := by
    rw [hE, ← wedgeCoherentModularEnergy_shift_formula 1 one_pos ![0, 1, 0, 0] f]
    exact hK_pos
  exact ⟨f, hfW1, hfne, hcut_pos, hsame⟩

theorem cut_wedge_supp_left_nonzero_state_witness :
    ∃ (g : SchwartzSpace4),
      Function.support (g : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' shiftedLeftRindlerWedge 0 ∧
      massShellRestriction 1 one_pos g ≠ 0 ∧
      arakiRelativeEntropy (shiftedWedgeCutRelativeData 1 one_pos 0 g) = 0 ∧
      cutWedgeModularEnergy 1 one_pos 0 g = 0 ∧
      0 < arakiRelativeEntropy (shiftedLeftWedgeCutRelativeData 1 one_pos 0 g) := by
  obtain ⟨g, _, _, hgL, _, _, _, _, _, hneg_boost⟩ :=
    left_wedge_excitation_zero_right_araki_neg_boost_energy
  have hgL0 : Function.support (g : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' shiftedLeftRindlerWedge 0 := by
    have h0 : shiftedLeftRindlerWedge 0 = leftRindlerWedge := by
      ext x; simp [shiftedLeftRindlerWedge, leftRindlerWedge]
    rwa [h0]
  obtain ⟨hS0, hE0⟩ := cut_wedge_supp_left_eq_zero 1 one_pos 0 g hgL0
  obtain ⟨_, hsub⟩ := cut_wedge_sub_opposite_zero_eq_boost_generator 1 one_pos g
  have hsub_neg :
      (arakiRelativeEntropy (shiftedWedgeCutRelativeData 1 one_pos 0 g)).toReal -
        (arakiRelativeEntropy (shiftedLeftWedgeCutRelativeData 1 one_pos 0 g)).toReal < 0 := by
    rw [hsub]
    exact hneg_boost
  rw [hS0, ENNReal.toReal_zero, zero_sub, neg_lt_zero] at hsub_neg
  have hSL_pos : 0 < arakiRelativeEntropy (shiftedLeftWedgeCutRelativeData 1 one_pos 0 g) := by
    rw [pos_iff_ne_zero]
    intro hz
    rw [hz, ENNReal.toReal_zero] at hsub_neg
    exact lt_irrefl 0 hsub_neg
  have hg_ne : massShellRestriction 1 one_pos g ≠ 0 := by
    intro h0
    have hpsi : wedgeWeylState 1 one_pos g = vacuum (OneParticleSpace 1 one_pos) := by
      rw [wedgeWeylState_eq_expVec, h0, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div,
        neg_zero, Complex.ofReal_zero, Complex.exp_zero, one_smul, smul_zero, expVec_zero]
    have hSL0 : arakiRelativeEntropy (shiftedLeftWedgeCutRelativeData 1 one_pos 0 g) = 0 := by
      have hsame := arakiRelativeEntropy_eq_of_same_data
        (S₁ := shiftedLeftWedgeCutRelativeData 1 one_pos 0 g)
        (S₂ := shiftedLeftWedgeCutRelativeData 1 one_pos 0 0) rfl rfl (by
          change wedgeWeylState 1 one_pos g = wedgeWeylState 1 one_pos 0
          rw [hpsi, wedgeWeylState_eq_expVec, massShellRestriction_zero, norm_zero,
            zero_pow (by decide : 2 ≠ 0), zero_div, neg_zero, Complex.ofReal_zero,
            Complex.exp_zero, one_smul, smul_zero, expVec_zero])
      rw [hsame]
      obtain ⟨_, heq, _⟩ := shifted_left_wedge_cut_coherent_arakiRelativeEntropy 1 one_pos 0 0
      rw [heq]
      have hzero_cut : cutLeftWedgeModularEnergy 1 one_pos 0 0 = 0 := by
        unfold cutLeftWedgeModularEnergy
        have hT0 (x : Momentum) :
            classicalWaveStressEnergy 1 one_pos 0 (spacetimePoint 0 x) 0 0 = 0 := by
          have hw0 : classicalWave 1 one_pos 0 = fun _ => 0 := by
            funext z
            rw [classicalWave_eq_cwm]
            have h1 := ClassicalWaveModularEnergy.classicalWave_smul 1 one_pos 0 0 z
            simpa only [zero_smul, zero_mul] using h1
          rw [classicalWaveStressEnergy_eq_cwm,
            ClassicalWaveModularEnergy.classicalWaveStressEnergy_zero_zero]
          simp only [← classicalWave_fun_eq_cwm, hw0, CoordinateCurvature.pd]
          simp
        simp [hT0]
      rw [hzero_cut, ENNReal.ofReal_zero]
    exact hSL_pos.ne' hSL0
  exact ⟨g, hgL0, hg_ne, hS0, hE0, hSL_pos⟩

end MandatoryControlsAndWitnesses

assert_no_sorry wedgeWeylUnitary_normalizes_regionAlgebra
assert_no_sorry wedgeWeylUnitary_normalizes_bicommutant
assert_no_sorry poincareWedgeVN_vacuum_cyclic
assert_no_sorry poincareWedgeVN_vacuum_separating
assert_no_sorry shiftedWedgeVN_vacuum_cyclic
assert_no_sorry shiftedWedgeVN_vacuum_separating
assert_no_sorry shiftedLeftWedgeVN_vacuum_cyclic
assert_no_sorry shiftedLeftWedgeVN_vacuum_separating
assert_no_sorry regionBicommutant_wedgeWeylState_cyclic
assert_no_sorry regionBicommutant_wedgeWeylState_separating
assert_no_sorry shifted_wedge_cut_coherent_arakiRelativeEntropy
assert_no_sorry shifted_left_wedge_cut_coherent_arakiRelativeEntropy
assert_no_sorry poincare_wedge_cut_coherent_arakiRelativeEntropy
assert_no_sorry poincare_null_shifted_wedge_cut_arakiRelativeEntropy
assert_no_sorry cut_wedge_supp_right_recovers_shifted_coherent
assert_no_sorry cut_wedge_supp_left_eq_zero
assert_no_sorry cut_wedge_sub_opposite_eq_full_boost_energy
assert_no_sorry cut_wedge_sub_opposite_zero_eq_boost_generator
assert_no_sorry cut_wave_origin_strictly_positive_both_wedges_witness
assert_no_sorry cut_wedge_supp_right_nonzero_witness
assert_no_sorry cut_wedge_supp_left_nonzero_state_witness

assert_pure_kernel spacetimePoint
assert_pure_kernel canonicalWaveScale
assert_pure_kernel classicalWaveFourier
assert_pure_kernel classicalWave
assert_pure_kernel classicalMassPotential
assert_pure_kernel classicalWaveStressEnergy
assert_pure_kernel rightHalfSpace
assert_pure_kernel leftHalfSpace
assert_pure_kernel cutWedgeModularEnergy
assert_pure_kernel cutLeftWedgeModularEnergy
assert_pure_kernel shiftedLeftRindlerWedge
assert_pure_kernel shiftedLeftWedgeVN
assert_pure_kernel poincareWedgeVN
assert_pure_kernel wedgeWeylUnitary_normalizes_regionAlgebra
assert_pure_kernel wedgeWeylUnitary_normalizes_bicommutant
assert_pure_kernel poincareWedgeVN_vacuum_cyclic
assert_pure_kernel poincareWedgeVN_vacuum_separating
assert_pure_kernel shiftedWedgeVN_vacuum_cyclic
assert_pure_kernel shiftedWedgeVN_vacuum_separating
assert_pure_kernel shiftedLeftWedgeVN_vacuum_cyclic
assert_pure_kernel shiftedLeftWedgeVN_vacuum_separating
assert_pure_kernel regionBicommutant_wedgeWeylState_cyclic
assert_pure_kernel regionBicommutant_wedgeWeylState_separating
assert_pure_kernel shiftedWedgeCutRelativeData
assert_pure_kernel shiftedLeftWedgeCutRelativeData
assert_pure_kernel poincareWedgeCutRelativeData
assert_pure_kernel shifted_wedge_cut_coherent_arakiRelativeEntropy
assert_pure_kernel shifted_left_wedge_cut_coherent_arakiRelativeEntropy
assert_pure_kernel poincare_wedge_cut_coherent_arakiRelativeEntropy
assert_pure_kernel poincare_null_shifted_wedge_cut_arakiRelativeEntropy
assert_pure_kernel cut_wedge_supp_right_recovers_shifted_coherent
assert_pure_kernel cut_wedge_supp_left_eq_zero
assert_pure_kernel cut_wedge_sub_opposite_eq_full_boost_energy
assert_pure_kernel cut_wedge_sub_opposite_zero_eq_boost_generator
assert_pure_kernel cut_wave_origin_strictly_positive_both_wedges_witness
assert_pure_kernel cut_wedge_supp_right_nonzero_witness
assert_pure_kernel cut_wedge_supp_left_nonzero_state_witness

assert_statement_coupled shifted_wedge_cut_coherent_arakiRelativeEntropy
  [arakiRelativeEntropy, shiftedWedgeCutRelativeData, cutWedgeModularEnergy]
assert_statement_coupled shifted_left_wedge_cut_coherent_arakiRelativeEntropy
  [arakiRelativeEntropy, shiftedLeftWedgeCutRelativeData, cutLeftWedgeModularEnergy]
assert_statement_coupled poincare_wedge_cut_coherent_arakiRelativeEntropy
  [arakiRelativeEntropy, poincareWedgeCutRelativeData, cutWedgeModularEnergy, poincareActTestFn]
assert_statement_coupled poincare_null_shifted_wedge_cut_arakiRelativeEntropy
  [arakiRelativeEntropy, poincareWedgeCutRelativeData, cutWedgeModularEnergy, poincareActTestFn]
assert_statement_coupled cut_wedge_supp_right_recovers_shifted_coherent
  [arakiRelativeEntropy, shiftedWedgeCutRelativeData, shiftedWedgeWeylRelativeData,
    cutWedgeModularEnergy, wedgeCoherentModularEnergy, wedgeShiftEnergyFlux]
assert_statement_coupled cut_wedge_supp_left_eq_zero
  [arakiRelativeEntropy, shiftedWedgeCutRelativeData, cutWedgeModularEnergy,
    shiftedLeftRindlerWedge]
assert_statement_coupled cut_wedge_sub_opposite_eq_full_boost_energy
  [arakiRelativeEntropy, shiftedWedgeCutRelativeData, shiftedLeftWedgeCutRelativeData,
    cutWedgeModularEnergy, cutLeftWedgeModularEnergy, wedgeCoherentModularEnergy,
    wedgeShiftEnergyFlux]
assert_statement_coupled cut_wedge_sub_opposite_zero_eq_boost_generator
  [arakiRelativeEntropy, shiftedWedgeCutRelativeData, shiftedLeftWedgeCutRelativeData,
    wedgeWeylState, fockBoostGroup]
assert_statement_coupled cut_wave_origin_strictly_positive_both_wedges_witness
  [cutWedgeModularEnergy, cutLeftWedgeModularEnergy, arakiRelativeEntropy,
    shiftedWedgeCutRelativeData, shiftedLeftWedgeCutRelativeData]
assert_statement_coupled cut_wedge_supp_right_nonzero_witness
  [massShellRestriction, cutWedgeModularEnergy, arakiRelativeEntropy,
    shiftedWedgeCutRelativeData, shiftedWedgeWeylRelativeData]
assert_statement_coupled cut_wedge_supp_left_nonzero_state_witness
  [shiftedLeftRindlerWedge, massShellRestriction, arakiRelativeEntropy,
    shiftedWedgeCutRelativeData, cutWedgeModularEnergy, shiftedLeftWedgeCutRelativeData]

end

end PhysProof.Physics.QFT.FreeField.CutWedgeRelativeEntropy
