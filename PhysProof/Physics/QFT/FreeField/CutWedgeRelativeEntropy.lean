import PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
import PhysProof.Physics.QFT.FreeField.PauliJordanFinitePropagation
import PhysProof.Physics.Gravity.CurvedFieldConservation
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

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

private theorem second_diff_tendsto_of_deriv_twice {F G : ℝ → ℝ} {L : ℝ}
    (hF0 : F 0 = 0) (hG0 : G 0 = 0) (hFG : ∀ t : ℝ, HasDerivAt F (G t) t)
    (hG_diff : HasDerivAt G (2 * L) 0) :
    Tendsto (fun t : ℝ => F t / t ^ 2) (𝓝[≠] 0) (𝓝 L) := by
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

private theorem invTwoOnShellEnergy_hasTemperateGrowth (m : ℝ) (hm : 0 < m) :
    Function.HasTemperateGrowth (fun p : Momentum => 1 / (2 * onShellEnergy m hm p)) := by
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
      ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) * PauliJordan.spatialInverseFourier h (-p) := by
  have htg : Function.HasTemperateGrowth
      (fun p : Momentum => ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp (invTwoOnShellEnergy_hasTemperateGrowth m hm)
  unfold classicalAmp0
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
        ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) *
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
        (fun q : Momentum => ((1 / (2 * onShellEnergy m hm q) : ℝ) : ℂ)) (Fconj - Fneg)
  have htg : Function.HasTemperateGrowth
      (fun q : Momentum => ((1 / (2 * onShellEnergy m hm q) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp (invTwoOnShellEnergy_hasTemperateGrowth m hm)
  have hphiHat_apply (q : Momentum) :
      phiHat q = (-Complex.I * (canonicalWaveScale : ℂ)) *
        (((1 / (2 * onShellEnergy m hm q) : ℝ) : ℂ) * (conj (F q) - F (-q))) := by
    change (-Complex.I * (canonicalWaveScale : ℂ)) *
      (SchwartzMap.smulLeftCLM ℂ
        (fun r : Momentum => ((1 / (2 * onShellEnergy m hm r) : ℝ) : ℂ)) (Fconj - Fneg) q) = _
    rw [SchwartzMap.smulLeftCLM_apply_apply htg]
    simp only [sub_apply, smul_eq_mul, Fconj, Fneg, SchwartzMap.postcompCLM_apply,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.coe_neg]
    rfl
  have hsym (q : Momentum) : phiHat (-q) = conj (phiHat q) := by
    rw [hphiHat_apply (-q), hphiHat_apply q]
    have hω : onShellEnergy m hm (-q) = onShellEnergy m hm q := by
      simp only [onShellEnergy, norm_neg]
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
    ring
  rw [hff, hphiHat_apply (-p)]
  have hω : onShellEnergy m hm (-p) = onShellEnergy m hm p := by
    simp only [onShellEnergy, norm_neg]
  rw [hω, neg_neg]
  change (-Complex.I * (canonicalWaveScale : ℂ)) *
    (((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) *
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

section CutWedgeEntropyMain

theorem shifted_wedge_cut_coherent_arakiRelativeEntropy (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) :
    0 ≤ cutWedgeModularEnergy m hm v f ∧
    arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v f) =
      ENNReal.ofReal (cutWedgeModularEnergy m hm v f) ∧
    arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v f) < ⊤ := by
  sorry

theorem shifted_left_wedge_cut_coherent_arakiRelativeEntropy (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) :
    0 ≤ cutLeftWedgeModularEnergy m hm v f ∧
    arakiRelativeEntropy (shiftedLeftWedgeCutRelativeData m hm v f) =
      ENNReal.ofReal (cutLeftWedgeModularEnergy m hm v f) ∧
    arakiRelativeEntropy (shiftedLeftWedgeCutRelativeData m hm v f) < ⊤ := by
  sorry

theorem poincare_wedge_cut_coherent_arakiRelativeEntropy (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (f : SchwartzSpace4) :
    0 ≤ cutWedgeModularEnergy m hm 0 (poincareActTestFn g⁻¹ f) ∧
    arakiRelativeEntropy (poincareWedgeCutRelativeData m hm g f) =
      ENNReal.ofReal (cutWedgeModularEnergy m hm 0 (poincareActTestFn g⁻¹ f)) ∧
    arakiRelativeEntropy (poincareWedgeCutRelativeData m hm g f) < ⊤ := by
  sorry

theorem poincare_null_shifted_wedge_cut_arakiRelativeEntropy (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (s : ℝ) (f : SchwartzSpace4) :
    let ts : PoincareCover := (![s, s, 0, 0], 1)
    let gs : PoincareCover := g * ts
    0 ≤ cutWedgeModularEnergy m hm ![s, s, 0, 0] (poincareActTestFn g⁻¹ f) ∧
    arakiRelativeEntropy (poincareWedgeCutRelativeData m hm gs f) =
      ENNReal.ofReal (cutWedgeModularEnergy m hm ![s, s, 0, 0] (poincareActTestFn g⁻¹ f)) ∧
    arakiRelativeEntropy (poincareWedgeCutRelativeData m hm gs f) < ⊤ := by
  sorry

end CutWedgeEntropyMain

section MandatoryControlsAndWitnesses

theorem cut_wedge_supp_right_recovers_shifted_coherent (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4)
    (hfWv : Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' shiftedRindlerWedge v) :
    arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v f) =
      arakiRelativeEntropy (shiftedWedgeWeylRelativeData m hm v f hfWv) ∧
    cutWedgeModularEnergy m hm v f =
      wedgeCoherentModularEnergy m hm f - wedgeShiftEnergyFlux m hm v f ∧
    arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v f) =
      ENNReal.ofReal (wedgeCoherentModularEnergy m hm f - wedgeShiftEnergyFlux m hm v f) := by
  sorry

theorem cut_wedge_supp_left_eq_zero (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4)
    (hfLv : Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' shiftedLeftRindlerWedge v) :
    arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v f) = 0 ∧
    cutWedgeModularEnergy m hm v f = 0 := by
  sorry

theorem cut_wedge_sub_opposite_eq_full_boost_energy (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) :
    (arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v f)).toReal -
      (arakiRelativeEntropy (shiftedLeftWedgeCutRelativeData m hm v f)).toReal =
      wedgeCoherentModularEnergy m hm f - wedgeShiftEnergyFlux m hm v f ∧
    cutWedgeModularEnergy m hm v f - cutLeftWedgeModularEnergy m hm v f =
      wedgeCoherentModularEnergy m hm f - wedgeShiftEnergyFlux m hm v f := by
  sorry

theorem cut_wedge_sub_opposite_zero_eq_boost_generator (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) :
    ∃ hdom : wedgeWeylState m hm f ∈ (fockBoostGroup m hm).generator.domain,
      (arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm 0 f)).toReal -
        (arakiRelativeEntropy (shiftedLeftWedgeCutRelativeData m hm 0 f)).toReal =
        -(inner ℂ (wedgeWeylState m hm f)
          ((fockBoostGroup m hm).generator.toFun ⟨wedgeWeylState m hm f, hdom⟩)).re := by
  sorry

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
  sorry

theorem cut_wedge_supp_right_nonzero_witness :
    ∃ (f : SchwartzSpace4)
      (hfW1 : Function.support (f : Position → ℝ) ⊆
        WithLp.ofLp ⁻¹' shiftedRindlerWedge ![0, 1, 0, 0]),
      massShellRestriction 1 one_pos f ≠ 0 ∧
      0 < cutWedgeModularEnergy 1 one_pos ![0, 1, 0, 0] f ∧
      arakiRelativeEntropy (shiftedWedgeCutRelativeData 1 one_pos ![0, 1, 0, 0] f) =
        arakiRelativeEntropy (shiftedWedgeWeylRelativeData 1 one_pos ![0, 1, 0, 0] f hfW1) := by
  sorry

theorem cut_wedge_supp_left_nonzero_state_witness :
    ∃ (g : SchwartzSpace4),
      Function.support (g : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' shiftedLeftRindlerWedge 0 ∧
      massShellRestriction 1 one_pos g ≠ 0 ∧
      arakiRelativeEntropy (shiftedWedgeCutRelativeData 1 one_pos 0 g) = 0 ∧
      cutWedgeModularEnergy 1 one_pos 0 g = 0 ∧
      0 < arakiRelativeEntropy (shiftedLeftWedgeCutRelativeData 1 one_pos 0 g) := by
  sorry

end MandatoryControlsAndWitnesses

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

end

end PhysProof.Physics.QFT.FreeField.CutWedgeRelativeEntropy
