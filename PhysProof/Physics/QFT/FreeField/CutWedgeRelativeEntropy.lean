import PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
import PhysProof.Physics.Gravity.CurvedFieldConservation
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel

/-! Cut-Wedge Coherent Araki Relative Entropy — Exact half-space boost energy for every Schwartz wave and shifted wedge; restricted to flat 4D free massive scalar coherent states. -/

namespace PhysProof.Physics.QFT.FreeField.CutWedgeRelativeEntropy

open Filter MeasureTheory Set Topology
open PhysProof.BoseFockSpace PhysProof.FockAntiunitary PhysProof.FreeScalarLocalAlgebras
open PhysProof.FreeScalarVacuumAlgebraNet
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

def shiftedLeftRindlerWedge (v : MinkowskiSpace) : Set MinkowskiSpace :=
  {x | |x 0 - v 0| < -(x 1 - v 1)}

def shiftedLeftWedgeVN (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) :
    VonNeumannAlgebra (ScalarFockSpace m hm) :=
  bicommutantVN (regionAlgebra m hm (shiftedLeftRindlerWedge v))

def poincareWedgeVN (m : ℝ) (hm : 0 < m) (g : PoincareCover) :
    VonNeumannAlgebra (ScalarFockSpace m hm) :=
  bicommutantVN (regionAlgebra m hm (poincareActOnRegion g rightRindlerWedge))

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

private theorem segalUnitaryGroup_mul_eq {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h] (u v : h) (t s : ℝ) :
    ((segalUnitaryGroup u).U t).toClm * ((segalUnitaryGroup v).U s).toClm =
      Complex.exp (-Complex.I * ((t * s * (inner ℂ u v).im : ℝ) : ℂ)) •
        ((segalUnitaryGroup (t • u + s • v)).U 1).toClm := by
  apply clm_ext_expVec
  intro w
  change ((segalUnitaryGroup u).U t).toClm (((segalUnitaryGroup v).U s).toClm (expVec w)) =
    Complex.exp (-Complex.I * ((t * s * (inner ℂ u v).im : ℝ) : ℂ)) •
      ((segalUnitaryGroup (t • u + s • v)).U 1).toClm (expVec w)
  rw [segalUnitaryGroup_expVec, map_smul, segalUnitaryGroup_expVec, segalUnitaryGroup_expVec,
    smul_smul, smul_smul, ← Complex.exp_add, ← Complex.exp_add]
  have hvec : w + (Complex.I * (s : ℂ)) • v + (Complex.I * (t : ℂ)) • u =
      w + (Complex.I * ((1 : ℝ) : ℂ)) • (t • u + s • v) := by
    rw [← Complex.coe_smul t u, ← Complex.coe_smul s v]
    simp only [Complex.ofReal_one, mul_one, smul_add, smul_smul]
    module
  rw [hvec]
  congr 2
  have hnorm : ‖t • u + s • v‖ ^ 2 =
      t ^ 2 * ‖u‖ ^ 2 + 2 * t * s * (inner ℂ u v).re + s ^ 2 * ‖v‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← Complex.coe_smul t u, ← Complex.coe_smul s v,
      inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_smul_right, Complex.conj_ofReal, Complex.conj_ofReal,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    have hvu : (inner ℂ v u).re = (inner ℂ u v).re := inner_re_symm (𝕜 := ℂ) v u
    change ((t : ℂ) * ((t : ℂ) * (‖u‖ : ℂ) ^ 2) + (t : ℂ) * ((s : ℂ) * inner ℂ u v) +
      ((s : ℂ) * ((t : ℂ) * inner ℂ v u) + (s : ℂ) * ((s : ℂ) * (‖v‖ : ℂ) ^ 2))).re = _
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hvu]
    ring
  rw [← Complex.coe_smul t u, ← Complex.coe_smul s v,
    inner_add_right, inner_smul_right, inner_add_left, inner_smul_left, inner_smul_left,
    Complex.coe_smul t u, Complex.coe_smul s v, hnorm]
  simp only [Complex.ofReal_one, one_pow, Complex.conj_ofReal]
  have him : inner ℂ u v = ((inner ℂ u v).re : ℂ) + ((inner ℂ u v).im : ℂ) * Complex.I :=
    (Complex.re_add_im (inner ℂ u v)).symm
  push_cast
  linear_combination (t : ℂ) * (s : ℂ) * inner ℂ u v * Complex.I_sq +
    (-(t : ℂ) * (s : ℂ)) * him

private theorem segalUnitaryGroup_conj_eq {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h] (u v : h) (t s : ℝ) :
    ((segalUnitaryGroup v).U s).toClm * ((segalUnitaryGroup u).U t).toClm *
        star ((segalUnitaryGroup v).U s).toClm =
      Complex.exp (((2 * t * s * (inner ℂ u v).im : ℝ) : ℂ) * Complex.I) •
        ((segalUnitaryGroup u).U t).toClm := by
  rw [segalUnitaryGroup_star]
  apply clm_ext_expVec
  intro w
  change ((segalUnitaryGroup v).U s).toClm
      (((segalUnitaryGroup u).U t).toClm (((segalUnitaryGroup v).U (-s)).toClm (expVec w))) =
    Complex.exp (((2 * t * s * (inner ℂ u v).im : ℝ) : ℂ) * Complex.I) •
      ((segalUnitaryGroup u).U t).toClm (expVec w)
  rw [segalUnitaryGroup_expVec, map_smul, segalUnitaryGroup_expVec, map_smul, map_smul,
    segalUnitaryGroup_expVec, segalUnitaryGroup_expVec, smul_smul, smul_smul, smul_smul,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  have hvec : w + (Complex.I * ((-s : ℝ) : ℂ)) • v + (Complex.I * (t : ℂ)) • u +
      (Complex.I * (s : ℂ)) • v = w + (Complex.I * (t : ℂ)) • u := by
    push_cast; module
  rw [hvec]
  congr 2
  rw [inner_add_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_right, inner_self_eq_norm_sq_to_K]
  have hdiff : inner ℂ u v - inner ℂ v u =
      ((2 * (inner ℂ u v).im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · have hvu : (inner ℂ v u).re = (inner ℂ u v).re := inner_re_symm (𝕜 := ℂ) v u
      rw [Complex.sub_re, hvu, sub_self]
      simp
    · rw [Complex.sub_im, ← inner_conj_symm (𝕜 := ℂ) u v, Complex.conj_im]
      simp
      ring
  push_cast at hdiff ⊢
  linear_combination (t : ℂ) * (s : ℂ) * (inner ℂ v u - inner ℂ u v) * Complex.I_sq +
    ((t : ℂ) * (s : ℂ)) * hdiff - (s : ℂ) ^ 2 * ((‖v‖ : ℂ) ^ 2) * Complex.I_sq

private def unitaryClmEquiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u : H →L[ℂ] H) (huL : star u * u = 1) (huR : u * star u = 1) :
    H ≃ₗᵢ[ℂ] H where
  toFun := u
  invFun := (star u : H →L[ℂ] H)
  map_add' := map_add u
  map_smul' := map_smul u
  left_inv x := by change (star u * u) x = x; rw [huL]; rfl
  right_inv x := by change (u * star u) x = x; rw [huR]; rfl
  norm_map' x := by
    have he : inner ℂ (u x) (u x) = inner ℂ x x := by
      rw [← ContinuousLinearMap.adjoint_inner_right]
      change inner ℂ x ((star u * u) x) = inner ℂ x x
      rw [huL]; rfl
    have h2 : ‖u x‖ ^ 2 = ‖x‖ ^ 2 := by
      simpa only [← norm_sq_eq_re_inner] using congrArg (@RCLike.re ℂ _) he
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

private theorem unitaryClmEquiv_conj_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u : H →L[ℂ] H) (huL : star u * u = 1) (huR : u * star u = 1)
    (A : H →L[ℂ] H) :
    (unitaryClmEquiv u huL huR).conjStarAlgEquiv A = u * A * star u := by
  ext x
  rfl

private theorem wedgeWeylUnitary_neg (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    wedgeWeylUnitary m hm (-f) = star (wedgeWeylUnitary m hm f) := by
  unfold wedgeWeylUnitary
  change ((segalUnitaryGroup (massShellRestriction m hm (-f))).U 1).toClm =
    star ((segalUnitaryGroup (massShellRestriction m hm f)).U 1).toClm
  rw [massShellRestriction_neg, segalUnitaryGroup_star]
  apply clm_ext_expVec
  intro w
  rw [segalUnitaryGroup_expVec, segalUnitaryGroup_expVec, norm_neg, inner_neg_left]
  simp only [Complex.ofReal_one, Complex.ofReal_neg, mul_one, mul_neg, neg_smul, smul_neg,
    one_pow, neg_sq, neg_mul]

private theorem wedgeWeylUnitary_normalizes_regionAlgebra_set (m : ℝ) (hm : 0 < m)
    (O : Set MinkowskiSpace) (f : SchwartzSpace4) :
    (unitaryClmEquiv (wedgeWeylUnitary m hm f) (wedgeWeylUnitary_star_mul m hm f)
      (wedgeWeylUnitary_mul_star m hm f)).conjStarAlgEquiv ''
      (regionAlgebra m hm O : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) =
      (regionAlgebra m hm O : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) := by
  let W := wedgeWeylUnitary m hm f
  let V := unitaryClmEquiv W (wedgeWeylUnitary_star_mul m hm f) (wedgeWeylUnitary_mul_star m hm f)
  have hmem_fwd (g : SchwartzSpace4) (A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
      (hA : A ∈ regionAlgebra m hm O) :
      wedgeWeylUnitary m hm g * A * star (wedgeWeylUnitary m hm g) ∈ regionAlgebra m hm O := by
    let Wg := wedgeWeylUnitary m hm g
    let Vg := unitaryClmEquiv Wg (wedgeWeylUnitary_star_mul m hm g)
      (wedgeWeylUnitary_mul_star m hm g)
    let S : StarSubalgebra ℂ (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) :=
      (regionAlgebra m hm O).comap (Vg.conjStarAlgEquiv : _ →⋆ₐ[ℂ] _)
    have hcont : Continuous (Vg.conjStarAlgEquiv : _ → _) := by
      have hfun : (Vg.conjStarAlgEquiv : _ → _) =
          fun T : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm => Wg * T * star Wg :=
        funext fun T => unitaryClmEquiv_conj_eq Wg _ _ T
      rw [hfun]
      exact (continuous_const.mul continuous_id).mul continuous_const
    have hScl : IsClosed (S : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) :=
      (FreeScalarVacuumAlgebraNet.regionAlgebra_closed m hm O).preimage hcont
    have hle : regionAlgebra m hm O ≤ S := by
      refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_) hScl
      rintro _ ⟨u, hu, t, rfl⟩
      let Ut : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm := ((segalUnitaryGroup u).U t).toClm
      change Vg.conjStarAlgEquiv Ut ∈ regionAlgebra m hm O
      rw [unitaryClmEquiv_conj_eq]
      have hconj : Wg * Ut * star Wg =
          Complex.exp (((2 * t * 1 *
            (inner ℂ u (massShellRestriction m hm g)).im : ℝ) : ℂ) * Complex.I) • Ut :=
        segalUnitaryGroup_conj_eq u (massShellRestriction m hm g) t 1
      rw [hconj]
      exact (regionAlgebra m hm O).smul_mem (segalLocalAlgebra_generator_mem u hu t) _
    have hmemS : Vg.conjStarAlgEquiv A ∈ regionAlgebra m hm O := hle hA
    rwa [unitaryClmEquiv_conj_eq] at hmemS
  ext B
  constructor
  · rintro ⟨A, hA, rfl⟩
    rw [unitaryClmEquiv_conj_eq]
    exact hmem_fwd f A hA
  · intro hB
    refine ⟨star W * B * W, ?_, ?_⟩
    · have h := hmem_fwd (-f) B hB
      rwa [wedgeWeylUnitary_neg, star_star] at h
    · rw [unitaryClmEquiv_conj_eq]
      calc W * (star W * B * W) * star W
          = (W * star W) * B * (W * star W) := by noncomm_ring
        _ = B := by rw [wedgeWeylUnitary_mul_star m hm f, one_mul, mul_one]

theorem wedgeWeylUnitary_normalizes_regionAlgebra (m : ℝ) (hm : 0 < m)
    (O : Set MinkowskiSpace) (f : SchwartzSpace4)
    (A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (hA : A ∈ regionAlgebra m hm O) :
    wedgeWeylUnitary m hm f * A * star (wedgeWeylUnitary m hm f) ∈ regionAlgebra m hm O := by
  have h := wedgeWeylUnitary_normalizes_regionAlgebra_set m hm O f
  have hmem : (unitaryClmEquiv (wedgeWeylUnitary m hm f) (wedgeWeylUnitary_star_mul m hm f)
      (wedgeWeylUnitary_mul_star m hm f)).conjStarAlgEquiv A ∈
      (regionAlgebra m hm O : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) := by
    rw [← h]
    exact ⟨A, hA, rfl⟩
  rwa [unitaryClmEquiv_conj_eq] at hmem

theorem wedgeWeylUnitary_normalizes_bicommutant (m : ℝ) (hm : 0 < m)
    (O : Set MinkowskiSpace) (f : SchwartzSpace4)
    (A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (hA : A ∈ bicommutantVN (regionAlgebra m hm O)) :
    wedgeWeylUnitary m hm f * A * star (wedgeWeylUnitary m hm f) ∈
      bicommutantVN (regionAlgebra m hm O) := by
  let V := unitaryClmEquiv (wedgeWeylUnitary m hm f)
    (wedgeWeylUnitary_star_mul m hm f) (wedgeWeylUnitary_mul_star m hm f)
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
  have hset : V.conjStarAlgEquiv ''
      (bicommutantVN (regionAlgebra m hm O) :
        Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) =
      (bicommutantVN (regionAlgebra m hm O) :
        Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) := by
    change V.conjStarAlgEquiv ''
      Set.centralizer (Set.centralizer (regionAlgebra m hm O : Set _)) =
      Set.centralizer (Set.centralizer (regionAlgebra m hm O : Set _))
    rw [hcent, hcent, wedgeWeylUnitary_normalizes_regionAlgebra_set m hm O f]
  have hmem : V.conjStarAlgEquiv A ∈
      (bicommutantVN (regionAlgebra m hm O) :
        Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) := by
    rw [← hset]
    exact ⟨A, hA, rfl⟩
  rwa [unitaryClmEquiv_conj_eq] at hmem

private theorem poincareWedgeVN_eq_conj (m : ℝ) (hm : 0 < m) (g : PoincareCover) :
    poincareWedgeVN m hm g =
      conjVonNeumannAlgebra (poincareFockEquiv m hm g) (wedgeVN m hm) := by
  let V := poincareFockEquiv m hm g
  have hreg : (regionAlgebra m hm (poincareActOnRegion g rightRindlerWedge) :
      Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) =
      V.conjStarAlgEquiv '' (regionAlgebra m hm rightRindlerWedge :
        Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) := by
    have hcov := FreeScalarLocalAlgebras.covariance m hm g
      (WithLp.ofLp ⁻¹' rightRindlerWedge)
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
    A ∈ V.conjStarAlgEquiv ''
      Set.centralizer (Set.centralizer (regionAlgebra m hm rightRindlerWedge : Set _))
  rw [hreg, ← hcent, ← hcent]

theorem poincareWedgeVN_vacuum_cyclic (m : ℝ) (hm : 0 < m) (g : PoincareCover) :
    Dense {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ poincareWedgeVN m hm g ∧ a (vacuum (OneParticleSpace m hm)) = h} := by
  let V := poincareFockEquiv m hm g
  let S0 := conjRelativeData V
    (RelativeCyclicSeparatingData.ofCyclicSeparating
      { M := wedgeVN m hm
        xi := vacuum (OneParticleSpace m hm)
        norm_xi := vacuum_norm _
        cyclic := wedge_vacuum_cyclic m hm
        separating := wedge_vacuum_separating m hm })
  have hphi : S0.phi = vacuum (OneParticleSpace m hm) := secondQuantization_vacuum _ _
  rw [poincareWedgeVN_eq_conj m hm g, ← hphi]
  exact S0.cyclic_phi

theorem poincareWedgeVN_vacuum_separating (m : ℝ) (hm : 0 < m) (g : PoincareCover) :
    ∀ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ poincareWedgeVN m hm g → a (vacuum (OneParticleSpace m hm)) = 0 → a = 0 := by
  let V := poincareFockEquiv m hm g
  let S0 := conjRelativeData V
    (RelativeCyclicSeparatingData.ofCyclicSeparating
      { M := wedgeVN m hm
        xi := vacuum (OneParticleSpace m hm)
        norm_xi := vacuum_norm _
        cyclic := wedge_vacuum_cyclic m hm
        separating := wedge_vacuum_separating m hm })
  have hphi : S0.phi = vacuum (OneParticleSpace m hm) := secondQuantization_vacuum _ _
  rw [poincareWedgeVN_eq_conj m hm g, ← hphi]
  exact S0.separating_phi

theorem shiftedWedgeVN_vacuum_cyclic (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) :
    Dense {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ shiftedWedgeVN m hm v ∧ a (vacuum (OneParticleSpace m hm)) = h} := by
  have hM : shiftedWedgeVN m hm v = poincareWedgeVN m hm (v, 1) := by
    unfold shiftedWedgeVN poincareWedgeVN
    rw [shiftedRindlerWedge_eq_poincareAct]
  rw [hM]
  exact poincareWedgeVN_vacuum_cyclic m hm (v, 1)

theorem shiftedWedgeVN_vacuum_separating (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) :
    ∀ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ shiftedWedgeVN m hm v → a (vacuum (OneParticleSpace m hm)) = 0 → a = 0 := by
  have hM : shiftedWedgeVN m hm v = poincareWedgeVN m hm (v, 1) := by
    unfold shiftedWedgeVN poincareWedgeVN
    rw [shiftedRindlerWedge_eq_poincareAct]
  rw [hM]
  exact poincareWedgeVN_vacuum_separating m hm (v, 1)

private def zRotPi : SL2C :=
  ⟨!![Complex.I, 0; 0, -Complex.I], by
    norm_num [Matrix.det_fin_two]⟩

private theorem sl2c_to_lorentz_zRotPi_val :
    (sl2c_to_lorentz zRotPi).val = Matrix.diagonal ![1, -1, -1, 1] := by
  change sl2cToLorentzMatrix zRotPi = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [zRotPi, sl2cToLorentzMatrix, fromHermitian2, sl2cAct, toHermitian2,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Fin.ext_iff]

private theorem lorentzAction_zRotPi (x : MinkowskiSpace) :
    lorentzAction (sl2c_to_lorentz zRotPi) x = ![x 0, -x 1, -x 2, x 3] := by
  ext i
  change ((sl2c_to_lorentz zRotPi).val.mulVec x) i = _
  rw [sl2c_to_lorentz_zRotPi_val, Matrix.mulVec_diagonal]
  fin_cases i <;> simp

private theorem sl2c_to_lorentz_zRotPi_sq :
    sl2c_to_lorentz zRotPi * sl2c_to_lorentz zRotPi = 1 := by
  apply Subtype.ext
  change (sl2c_to_lorentz zRotPi).val * (sl2c_to_lorentz zRotPi).val = 1
  rw [sl2c_to_lorentz_zRotPi_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

private theorem shiftedLeftRindlerWedge_eq_poincareAct (v : MinkowskiSpace) :
    shiftedLeftRindlerWedge v = poincareActOnRegion (v, zRotPi) rightRindlerWedge := by
  ext x
  constructor
  · intro hx
    let y : MinkowskiSpace := ![x 0 - v 0, -(x 1 - v 1), -(x 2 - v 2), x 3 - v 3]
    refine ⟨y, ?_, ?_⟩
    · change |y 0| < y 1
      simpa [y, shiftedLeftRindlerWedge] using hx
    · change lorentzAction (sl2c_to_lorentz zRotPi) y + v = x
      rw [lorentzAction_zRotPi]
      ext i
      fin_cases i <;> simp [y]
  · rintro ⟨y, hy, rfl⟩
    change |(lorentzAction (sl2c_to_lorentz zRotPi) y + v) 0 - v 0| <
      -((lorentzAction (sl2c_to_lorentz zRotPi) y + v) 1 - v 1)
    rw [lorentzAction_zRotPi]
    simpa [rightRindlerWedge] using hy

private theorem shiftedLeftWedgeVN_eq_poincare (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) :
    shiftedLeftWedgeVN m hm v = poincareWedgeVN m hm (v, zRotPi) := by
  unfold shiftedLeftWedgeVN poincareWedgeVN
  rw [shiftedLeftRindlerWedge_eq_poincareAct]

theorem shiftedLeftWedgeVN_vacuum_cyclic (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) :
    Dense {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ shiftedLeftWedgeVN m hm v ∧ a (vacuum (OneParticleSpace m hm)) = h} := by
  rw [shiftedLeftWedgeVN_eq_poincare m hm v]
  exact poincareWedgeVN_vacuum_cyclic m hm (v, zRotPi)

theorem shiftedLeftWedgeVN_vacuum_separating (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) :
    ∀ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ shiftedLeftWedgeVN m hm v → a (vacuum (OneParticleSpace m hm)) = 0 → a = 0 := by
  rw [shiftedLeftWedgeVN_eq_poincare m hm v]
  exact poincareWedgeVN_vacuum_separating m hm (v, zRotPi)

theorem regionBicommutant_wedgeWeylState_cyclic (m : ℝ) (hm : 0 < m)
    (O : Set MinkowskiSpace) (f : SchwartzSpace4)
    (hcyc : Dense {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ bicommutantVN (regionAlgebra m hm O) ∧ a (vacuum (OneParticleSpace m hm)) = h}) :
    Dense {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ bicommutantVN (regionAlgebra m hm O) ∧ a (wedgeWeylState m hm f) = h} := by
  let W := wedgeWeylUnitary m hm f
  let V := unitaryClmEquiv W (wedgeWeylUnitary_star_mul m hm f) (wedgeWeylUnitary_mul_star m hm f)
  have hset : {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ bicommutantVN (regionAlgebra m hm O) ∧ a (wedgeWeylState m hm f) = h} =
      V '' {h : ScalarFockSpace m hm |
        ∃ b : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
          b ∈ bicommutantVN (regionAlgebra m hm O) ∧ b (vacuum (OneParticleSpace m hm)) = h} := by
    ext h
    constructor
    · rintro ⟨a, ha, rfl⟩
      have hb : star W * a * W ∈ bicommutantVN (regionAlgebra m hm O) := by
        have h1 := wedgeWeylUnitary_normalizes_bicommutant m hm O (-f) a ha
        rwa [wedgeWeylUnitary_neg, star_star] at h1
      refine ⟨(star W * a * W) (vacuum (OneParticleSpace m hm)), ⟨star W * a * W, hb, rfl⟩, ?_⟩
      change (W * (star W * a * W)) (vacuum (OneParticleSpace m hm)) = a (W (vacuum _))
      have hmul : W * (star W * a * W) = a * W := by
        rw [← mul_assoc, ← mul_assoc, wedgeWeylUnitary_mul_star m hm f, one_mul]
      rw [hmul]
      rfl
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      have ha : W * b * star W ∈ bicommutantVN (regionAlgebra m hm O) :=
        wedgeWeylUnitary_normalizes_bicommutant m hm O f b hb
      refine ⟨W * b * star W, ha, ?_⟩
      change (W * b * star W * W) (vacuum (OneParticleSpace m hm)) =
        W (b (vacuum (OneParticleSpace m hm)))
      have hmul : W * b * star W * W = W * b := by
        rw [mul_assoc (W * b), wedgeWeylUnitary_star_mul m hm f, mul_one]
      rw [hmul]
      rfl
  rw [hset]
  exact V.surjective.denseRange.dense_image V.continuous hcyc

theorem regionBicommutant_wedgeWeylState_separating (m : ℝ) (hm : 0 < m)
    (O : Set MinkowskiSpace) (f : SchwartzSpace4)
    (hsep : ∀ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ bicommutantVN (regionAlgebra m hm O) → a (vacuum (OneParticleSpace m hm)) = 0 → a = 0) :
    ∀ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ bicommutantVN (regionAlgebra m hm O) → a (wedgeWeylState m hm f) = 0 → a = 0 := by
  intro a ha h0
  let W := wedgeWeylUnitary m hm f
  have hb : star W * a * W ∈ bicommutantVN (regionAlgebra m hm O) := by
    have h1 := wedgeWeylUnitary_normalizes_bicommutant m hm O (-f) a ha
    rwa [wedgeWeylUnitary_neg, star_star] at h1
  have hb0 : (star W * a * W) (vacuum (OneParticleSpace m hm)) = 0 := by
    change (star W) (a (wedgeWeylState m hm f)) = 0
    rw [h0, map_zero]
  have hbeq : star W * a * W = 0 := hsep (star W * a * W) hb hb0
  calc a = (W * star W) * a * (W * star W) := by
        rw [wedgeWeylUnitary_mul_star m hm f, one_mul, mul_one]
    _ = W * (star W * a * W) * star W := by noncomm_ring
    _ = 0 := by rw [hbeq, mul_zero, zero_mul]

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

section RouteBModularEngine

private def realSpecUnitaryOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (D : PhysProof.ModularTheory.BoundedRecovery.RealSpectralCalculus H)
    (t : ℝ) : UnitaryOp H where
  toClm := D.unitary t
  inner_preserving x y := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ x ((star (D.unitary t) * D.unitary t) y) = _
    rw [D.unitary_star, D.unitary_neg_mul]
    rfl
  surjective y := by
    refine ⟨D.unitary (-t) y, ?_⟩
    change (D.unitary t * D.unitary (-t)) y = y
    rw [D.unitary_mul_neg]
    rfl

private def realSpecToUnitaryGroup {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (D : PhysProof.ModularTheory.BoundedRecovery.RealSpectralCalculus H) :
    StronglyContUnitaryGroup H where
  U := realSpecUnitaryOp D
  map_zero := UnitaryOp.ext' D.unitary_zero
  map_add s t := D.unitary_add s t
  strong_continuity := D.continuous_unitary_apply

private def shiftedGaussBCF (r : ℝ) (v : ℝ≥0) : BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u : ℝ => ((Real.exp (-(v : ℝ) / 2 * (u - r) ^ 2) : ℝ) : ℂ))
    (by fun_prop) 1 (fun u => by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by
        have hv : 0 ≤ (v : ℝ) := v.coe_nonneg
        nlinarith [sq_nonneg (u - r)]))

private theorem shiftedGaussBCF_apply (r : ℝ) (v : ℝ≥0) (u : ℝ) :
    shiftedGaussBCF r v u = ((Real.exp (-(v : ℝ) / 2 * (u - r) ^ 2) : ℝ) : ℂ) := rfl

private theorem continuous_shiftedGaussBCF (v : ℝ≥0) :
    Continuous (fun r : ℝ => shiftedGaussBCF r v) := by
  let φ : ℝ → ℝ := fun x => Real.exp (-(v : ℝ) / 2 * x ^ 2)
  have hderiv (x : ℝ) : HasDerivAt φ (-(v : ℝ) * x * Real.exp (-(v : ℝ) / 2 * x ^ 2)) x := by
    have h1 : HasDerivAt (fun y : ℝ => -(v : ℝ) / 2 * y ^ 2) (-(v : ℝ) * x) x := by
      have h := ((hasDerivAt_pow 2 x).const_mul (-(v : ℝ) / 2))
      refine h.congr_deriv ?_
      ring
    have h2 := h1.exp
    refine h2.congr_deriv ?_
    ring
  have hbound (x : ℝ) : ‖-(v : ℝ) * x * Real.exp (-(v : ℝ) / 2 * x ^ 2)‖ ≤ (v : ℝ) + 2 := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg v.coe_nonneg,
      abs_of_pos (Real.exp_pos _)]
    have hexp_le1 : Real.exp (-(v : ℝ) / 2 * x ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [v.coe_nonneg, sq_nonneg x])
    by_cases hx : |x| ≤ 1
    · have h1 : (v : ℝ) * |x| ≤ (v : ℝ) := by nlinarith [v.coe_nonneg]
      have h2 : (v : ℝ) * |x| * Real.exp (-(v : ℝ) / 2 * x ^ 2) ≤ (v : ℝ) * |x| :=
        mul_le_of_le_one_right (mul_nonneg v.coe_nonneg (abs_nonneg x)) hexp_le1
      linarith
    · push Not at hx
      have hxsq : |x| ≤ x ^ 2 := by
        have h := sq_abs x
        nlinarith [abs_nonneg x]
      have hy : 0 ≤ (v : ℝ) / 2 * x ^ 2 := by positivity
      have he : (v : ℝ) / 2 * x ^ 2 ≤ Real.exp ((v : ℝ) / 2 * x ^ 2) := by
        linarith [Real.add_one_le_exp ((v : ℝ) / 2 * x ^ 2)]
      have hprod : ((v : ℝ) / 2 * x ^ 2) * Real.exp (-(v : ℝ) / 2 * x ^ 2) ≤ 1 := by
        have hmul : Real.exp ((v : ℝ) / 2 * x ^ 2) * Real.exp (-(v : ℝ) / 2 * x ^ 2) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        calc ((v : ℝ) / 2 * x ^ 2) * Real.exp (-(v : ℝ) / 2 * x ^ 2)
            ≤ Real.exp ((v : ℝ) / 2 * x ^ 2) * Real.exp (-(v : ℝ) / 2 * x ^ 2) :=
              mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
          _ = 1 := hmul
      have hle2 : (v : ℝ) * |x| * Real.exp (-(v : ℝ) / 2 * x ^ 2) ≤ 2 := by
        calc (v : ℝ) * |x| * Real.exp (-(v : ℝ) / 2 * x ^ 2)
            ≤ (v : ℝ) * x ^ 2 * Real.exp (-(v : ℝ) / 2 * x ^ 2) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hxsq v.coe_nonneg) (Real.exp_pos _).le
          _ = 2 * (((v : ℝ) / 2 * x ^ 2) * Real.exp (-(v : ℝ) / 2 * x ^ 2)) := by ring
          _ ≤ 2 * 1 := by linarith
          _ = 2 := mul_one 2
      linarith [v.coe_nonneg]
  have hlip : LipschitzWith ⟨(v : ℝ) + 2, by positivity⟩ (fun r : ℝ => shiftedGaussBCF r v) := by
    apply LipschitzWith.of_dist_le_mul
    intro r₁ r₂
    rw [dist_eq_norm]
    apply (BoundedContinuousFunction.norm_le
      (mul_nonneg (by linarith [v.coe_nonneg]) dist_nonneg)).mpr
    intro u
    change ‖((φ (u - r₁) : ℝ) : ℂ) - ((φ (u - r₂) : ℝ) : ℂ)‖ ≤ ((v : ℝ) + 2) * dist r₁ r₂
    rw [← Complex.ofReal_sub, Complex.norm_real]
    have hmv := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hderiv x).hasDerivWithinAt) (fun x _ => hbound x)
      (mem_univ (u - r₂)) (mem_univ (u - r₁))
    have hsub : (u - r₁) - (u - r₂) = r₂ - r₁ := by ring
    rw [hsub] at hmv
    simpa only [Real.norm_eq_abs, Real.dist_eq, abs_sub_comm] using hmv
  exact hlip.continuous

private theorem realSpec_calculus_shiftedGauss {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : PhysProof.ModularTheory.BoundedRecovery.RealSpectralCalculus H)
    (r : ℝ) (v : ℝ≥0) (x : H) :
    D.calculus (shiftedGaussBCF r v) x =
      ∫ t : ℝ, Complex.exp (-(r : ℂ) * (t : ℂ) * Complex.I) • D.unitary t x
        ∂(ProbabilityTheory.gaussianReal 0 v) := by
  let μ := ProbabilityTheory.gaussianReal 0 v
  let phase : ℝ → ℂ := fun t => Complex.exp (-(r : ℂ) * (t : ℂ) * Complex.I)
  have hphase_cont : Continuous phase := by
    unfold phase; fun_prop
  have hphase_norm (t : ℝ) : ‖phase t‖ = 1 := by
    have h : -(r : ℂ) * (t : ℂ) * Complex.I = (((-r * t : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    change ‖Complex.exp (-(r : ℂ) * (t : ℂ) * Complex.I)‖ = 1
    rw [h, Complex.norm_exp_ofReal_mul_I]
  have hint_vec (y : H) : Integrable (fun t : ℝ => phase t • D.unitary t y) μ := by
    refine (integrable_const ‖y‖).mono'
      (hphase_cont.smul (D.continuous_unitary_apply y)).aestronglyMeasurable
      (ae_of_all _ fun t => by rw [norm_smul, hphase_norm, one_mul, D.norm_unitary_apply])
  let T : H →L[ℂ] H :=
    LinearMap.mkContinuous
      { toFun := fun y => ∫ t : ℝ, phase t • D.unitary t y ∂μ
        map_add' := fun y₁ y₂ => by
          simp only [map_add, smul_add]
          exact integral_add (hint_vec y₁) (hint_vec y₂)
        map_smul' := fun c y => by
          simp only [map_smul, smul_comm (phase _) c, RingHom.id_apply]
          exact integral_smul c _ }
      1 (fun y => by
        rw [one_mul]
        calc ‖∫ t : ℝ, phase t • D.unitary t y ∂μ‖
            ≤ ∫ t : ℝ, ‖phase t • D.unitary t y‖ ∂μ := norm_integral_le_integral_norm _
          _ = ∫ _t : ℝ, ‖y‖ ∂μ := integral_congr_ae (ae_of_all _ fun t => by
              dsimp only
              rw [norm_smul, hphase_norm, one_mul, D.norm_unitary_apply])
          _ = ‖y‖ := by simp [μ])
  change D.calculus (shiftedGaussBCF r v) x = T x
  refine D.nondegenerate.induction ?_ (isClosed_eq (D.calculus _).continuous T.continuous) x
  rintro _ ⟨h, hh, k, rfl⟩
  let g : ℝ → BoundedContinuousFunction ℝ ℂ :=
    fun t => phase t • (PhysProof.ModularTheory.BoundedRecovery.spectralCharacter t * h)
  have hg_cont : Continuous g :=
    hphase_cont.smul (PhysProof.ModularTheory.BoundedRecovery.RealSpectralCalculus.continuous_character_mul h hh)
  have hg_int : Integrable g μ := by
    refine (integrable_const ‖h‖).mono' hg_cont.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    dsimp only [g]
    rw [norm_smul, hphase_norm, one_mul]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg h)).mpr fun u => by
      change ‖PhysProof.ModularTheory.BoundedRecovery.spectralCharacter t u * h u‖ ≤ ‖h‖
      rw [norm_mul, PhysProof.ModularTheory.BoundedRecovery.spectralCharacter_norm, one_mul]
      exact h.norm_coe_le_norm u
  let L : BoundedContinuousFunction ℝ ℂ →L[ℂ] H :=
    (ContinuousLinearMap.apply ℂ H k).comp D.calculusCLM
  have hL := ContinuousLinearMap.integral_comp_comm L hg_int
  have hT_eq : T (D.calculus h k) = D.calculus (∫ t : ℝ, g t ∂μ) k := by
    change (∫ t : ℝ, phase t • D.unitary t (D.calculus h k) ∂μ) = L (∫ t : ℝ, g t ∂μ)
    rw [← hL]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    change phase t • D.unitary t (D.calculus h k) =
      D.calculus (phase t • (PhysProof.ModularTheory.BoundedRecovery.spectralCharacter t * h)) k
    rw [map_smul, map_mul]
    rfl
  have hint_eq : (∫ t : ℝ, g t ∂μ) = shiftedGaussBCF r v * h := by
    ext u
    have hev := ContinuousLinearMap.integral_comp_comm
      (BoundedContinuousFunction.evalCLM ℂ u) hg_int
    change (BoundedContinuousFunction.evalCLM ℂ u) (∫ t : ℝ, g t ∂μ) = _
    rw [← hev]
    have hfun : (fun t : ℝ =>
        (BoundedContinuousFunction.evalCLM ℂ u) (g t)) =
        fun t : ℝ => (Complex.exp (Complex.I * ((u - r : ℝ) : ℂ) * (t : ℂ))) * h u := by
      funext t
      change phase t * (PhysProof.ModularTheory.BoundedRecovery.spectralCharacter t u * h u) = _
      rw [← mul_assoc]
      congr 1
      change Complex.exp (-(r : ℂ) * (t : ℂ) * Complex.I) *
        Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) = _
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hfun, integral_mul_const]
    have hcf : ∫ t : ℝ, Complex.exp (Complex.I * ((u - r : ℝ) : ℂ) * (t : ℂ)) ∂μ =
        MeasureTheory.charFun μ (u - r) := by
      rw [MeasureTheory.charFun_apply_real]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      exact congrArg Complex.exp (by push_cast; ring)
    rw [hcf]
    dsimp only [μ]
    rw [ProbabilityTheory.charFun_gaussianReal]
    refine congrArg (· * h u) ?_
    change Complex.exp _ = ((Real.exp (-(v : ℝ) / 2 * (u - r) ^ 2) : ℝ) : ℂ)
    rw [Complex.ofReal_exp]
    exact congrArg Complex.exp (by
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
      push_cast
      ring)
  rw [hT_eq, hint_eq, map_mul]
  rfl

private theorem realSpectralCalculus_eq_of_unitary_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {D₁ D₂ : PhysProof.ModularTheory.BoundedRecovery.RealSpectralCalculus H}
    (hU : ∀ t : ℝ, D₁.unitary t = D₂.unitary t) :
    D₁ = D₂ := by
  have hgauss (r : ℝ) (v : ℝ≥0) :
      D₁.calculus (shiftedGaussBCF r v) = D₂.calculus (shiftedGaussBCF r v) := by
    ext x
    rw [realSpec_calculus_shiftedGauss D₁ r v x, realSpec_calculus_shiftedGauss D₂ r v x]
    refine integral_congr_ae (ae_of_all _ fun t => by dsimp only; rw [hU t])
  have hcompact (f : BoundedContinuousFunction ℝ ℂ) (hf : HasCompactSupport (f : ℝ → ℂ)) :
      D₁.calculus f = D₂.calculus f := by
    let eps : ℕ → ℝ≥0 := fun n => ⟨1 / ((n : ℝ) + 1), by positivity⟩
    have heps_pos (n : ℕ) : 0 < (eps n : ℝ) := by
      change 0 < 1 / ((n : ℝ) + 1); positivity
    have heps_ne (n : ℕ) : eps n ≠ 0 := by
      intro hz
      have h0 : (eps n : ℝ) = 0 := congrArg NNReal.toReal hz
      exact (heps_pos n).ne' h0
    let invEps (n : ℕ) : ℝ≥0 := (eps n)⁻¹
    let coeff (n : ℕ) (r : ℝ) : ℂ := ((Real.sqrt (2 * Real.pi * (eps n : ℝ)) : ℝ) : ℂ)⁻¹ * f r
    let G (n : ℕ) (r : ℝ) : BoundedContinuousFunction ℝ ℂ :=
      coeff n r • shiftedGaussBCF r (invEps n)
    have hG_cont (n : ℕ) : Continuous (G n) :=
      (continuous_const.mul f.continuous).smul (continuous_shiftedGaussBCF (invEps n))
    have hG_supp (n : ℕ) : HasCompactSupport (G n) := by
      refine hf.mono fun r hr => ?_
      intro h0
      apply hr
      change coeff n r • shiftedGaussBCF r (invEps n) = 0
      simp only [coeff, h0, mul_zero, zero_smul]
    have hG_int (n : ℕ) : Integrable (G n) :=
      (hG_cont n).integrable_of_hasCompactSupport (hG_supp n)
    let fn (n : ℕ) : BoundedContinuousFunction ℝ ℂ := ∫ r : ℝ, G n r
    have hfn_eq (n : ℕ) (u : ℝ) :
        fn n u = ∫ y : ℝ, f (u - y) ∂(ProbabilityTheory.gaussianReal 0 (eps n)) := by
      have hev := ContinuousLinearMap.integral_comp_comm
        (BoundedContinuousFunction.evalCLM ℂ u) (hG_int n)
      change (BoundedContinuousFunction.evalCLM ℂ u) (∫ r : ℝ, G n r) = _
      rw [← hev, ProbabilityTheory.integral_gaussianReal_eq_integral_smul (heps_ne n)]
      have hsub := MeasureTheory.integral_sub_left_eq_self
        (fun y : ℝ => ProbabilityTheory.gaussianPDFReal 0 (eps n) y • f (u - y)) volume u
      rw [← hsub]
      refine integral_congr_ae (ae_of_all _ fun r => ?_)
      change coeff n r * shiftedGaussBCF r (invEps n) u =
        ProbabilityTheory.gaussianPDFReal 0 (eps n) (u - r) • f (u - (u - r))
      rw [sub_sub_cancel, ProbabilityTheory.gaussianPDFReal_def, Complex.real_smul,
        shiftedGaussBCF_apply]
      dsimp only [coeff, invEps]
      rw [NNReal.coe_inv]
      have hsq_pos : 0 < Real.sqrt (2 * Real.pi * (eps n : ℝ)) := by
        have hp := heps_pos n
        exact Real.sqrt_pos.mpr (by positivity)
      have hexp_eq : -(eps n : ℝ)⁻¹ / 2 * (u - r) ^ 2 = -(u - r - 0) ^ 2 / (2 * (eps n : ℝ)) := by
        have hne := (heps_pos n).ne'
        rw [sub_zero]
        field_simp [hne]
      rw [hexp_eq]
      push_cast
      ring
    have hD_fn (n : ℕ) : D₁.calculus (fn n) = D₂.calculus (fn n) := by
      have h1 := ContinuousLinearMap.integral_comp_comm D₁.calculusCLM (hG_int n)
      have h2 := ContinuousLinearMap.integral_comp_comm D₂.calculusCLM (hG_int n)
      change D₁.calculusCLM (∫ r : ℝ, G n r) = D₂.calculusCLM (∫ r : ℝ, G n r)
      rw [← h1, ← h2]
      refine integral_congr_ae (ae_of_all _ fun r => ?_)
      change D₁.calculus (coeff n r • shiftedGaussBCF r (invEps n)) =
        D₂.calculus (coeff n r • shiftedGaussBCF r (invEps n))
      rw [map_smul, map_smul, hgauss r (invEps n)]
    have htend : Tendsto fn atTop (𝓝 f) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      have huc : UniformContinuous (f : ℝ → ℂ) := hf.uniformContinuous_of_continuous f.continuous
      obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuous_iff.mp huc (η / 2) (half_pos hη)
      let C : ℝ := 2 * ‖f‖ / δ ^ 2
      have hC_nn : 0 ≤ C := by positivity
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / η)
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_eq_norm]
      have hle_bd : ‖fn n - f‖ ≤ η / 2 + C * (eps n : ℝ) := by
        apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
        intro u
        change ‖fn n u - f u‖ ≤ η / 2 + C * (eps n : ℝ)
        rw [hfn_eq n u]
        have hconst : f u = ∫ _y : ℝ, f u ∂(ProbabilityTheory.gaussianReal 0 (eps n)) := by
          simp
        have hint_diff : Integrable (fun y : ℝ => f (u - y) - f u)
            (ProbabilityTheory.gaussianReal 0 (eps n)) := by
          refine (integrable_const (2 * ‖f‖)).mono'
            ((f.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const).aestronglyMeasurable
            (ae_of_all _ fun y => (norm_sub_le _ _).trans (by
              linarith [f.norm_coe_le_norm (u - y), f.norm_coe_le_norm u]))
        have hsub_int : (∫ y : ℝ, f (u - y) ∂(ProbabilityTheory.gaussianReal 0 (eps n))) - f u =
            ∫ y : ℝ, (f (u - y) - f u) ∂(ProbabilityTheory.gaussianReal 0 (eps n)) := by
          have hint1 : Integrable (fun y : ℝ => f (u - y))
              (ProbabilityTheory.gaussianReal 0 (eps n)) :=
            (integrable_const ‖f‖).mono'
              (f.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
              (ae_of_all _ fun y => f.norm_coe_le_norm (u - y))
          have hsub := integral_sub hint1 (integrable_const (f u))
          rw [← hconst] at hsub
          exact hsub.symm
        rw [hsub_int]
        have hsq_int : Integrable (fun y : ℝ => y ^ 2)
            (ProbabilityTheory.gaussianReal 0 (eps n)) :=
          (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
        have hsq_val : ∫ y : ℝ, y ^ 2 ∂(ProbabilityTheory.gaussianReal 0 (eps n)) = (eps n : ℝ) := by
          have h := ProbabilityTheory.variance_of_integral_eq_zero
            (X := fun y : ℝ => y) (μ := ProbabilityTheory.gaussianReal 0 (eps n))
            aemeasurable_id' (by simp)
          rw [ProbabilityTheory.variance_fun_id_gaussianReal] at h
          exact h.symm
        have hpw (y : ℝ) : ‖f (u - y) - f u‖ ≤ η / 2 + C * y ^ 2 := by
          by_cases hy : |y| < δ
          · have hd : dist (u - y) u < δ := by simpa [Real.dist_eq] using hy
            have hfu := (hδ_spec hd).le
            rw [dist_eq_norm] at hfu
            linarith [mul_nonneg hC_nn (sq_nonneg y)]
          · push Not at hy
            have h1 : 1 ≤ y ^ 2 / δ ^ 2 := by
              rw [one_le_div (sq_pos_of_pos hδ), ← sq_abs y]
              exact pow_le_pow_left₀ hδ.le hy 2
            have hfnorm : ‖f (u - y) - f u‖ ≤ 2 * ‖f‖ :=
              (norm_sub_le _ _).trans (by
                linarith [f.norm_coe_le_norm (u - y), f.norm_coe_le_norm u])
            have hcy : 2 * ‖f‖ ≤ C * y ^ 2 := by
              dsimp only [C]
              have hmul : 2 * ‖f‖ / δ ^ 2 * y ^ 2 = (2 * ‖f‖) * (y ^ 2 / δ ^ 2) := by ring
              rw [hmul]
              exact le_mul_of_one_le_right (by positivity) h1
            linarith
        calc ‖∫ y : ℝ, (f (u - y) - f u) ∂(ProbabilityTheory.gaussianReal 0 (eps n))‖
            ≤ ∫ y : ℝ, ‖f (u - y) - f u‖ ∂(ProbabilityTheory.gaussianReal 0 (eps n)) :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ y : ℝ, (η / 2 + C * y ^ 2) ∂(ProbabilityTheory.gaussianReal 0 (eps n)) :=
              integral_mono hint_diff.norm ((integrable_const (η / 2)).add (hsq_int.const_mul C)) hpw
          _ = η / 2 + C * (eps n : ℝ) := by
              rw [integral_add (integrable_const _) (hsq_int.const_mul C), integral_const_mul,
                hsq_val]
              simp
      have hC_eps : C * (eps n : ℝ) < η / 2 := by
        have hn1 : (2 * C / η : ℝ) < (n : ℝ) + 1 := by
          have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have h1 : 2 * C < ((n : ℝ) + 1) * η := (div_lt_iff₀ hη).mp hn1
        change C * (1 / ((n : ℝ) + 1)) < η / 2
        rw [mul_one_div, div_lt_iff₀ hpos]
        linarith
      linarith
    have h1 := ((D₁.calculusCLM.continuous.tendsto f).comp htend).congr fun n => hD_fn n
    have h2 := (D₂.calculusCLM.continuous.tendsto f).comp htend
    exact tendsto_nhds_unique h1 h2
  have hcalc_eq : D₁.calculus = D₂.calculus := by
    ext F x
    refine D₁.nondegenerate.induction ?_
      (isClosed_eq (D₁.calculus F).continuous (D₂.calculus F).continuous) x
    rintro _ ⟨h, hh, k, rfl⟩
    have hFh : HasCompactSupport ((F * h : BoundedContinuousFunction ℝ ℂ) : ℝ → ℂ) := by
      refine hh.mono fun u hu h0 => hu ?_
      change F u * h u = 0
      rw [h0, mul_zero]
    have hstep1 : D₁.calculus F (D₁.calculus h k) = D₁.calculus (F * h) k := by
      rw [map_mul]; rfl
    have hstep2 : D₂.calculus F (D₁.calculus h k) = D₂.calculus (F * h) k := by
      rw [hcompact h hh, map_mul]; rfl
    rw [hstep1, hstep2, hcompact (F * h) hFh]
  cases D₁; cases D₂
  simp only at hcalc_eq
  subst hcalc_eq
  rfl

private theorem relative_D_eq_borelRealSpectralCalculus {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : RelativeCyclicSeparatingData H) :
    ∃ E : BorelPVM H, S.D = borelRealSpectralCalculus E := by
  have : Nontrivial H := S.nontrivial
  let G : StronglyContUnitaryGroup H := realSpecToUnitaryGroup S.D
  let E : BorelPVM H := stoneSpectralPVMB ⟨G.generator, stones_theorem_reverse G⟩
  have hG : BorelPVM.stoneGroupB E = G := stonesEquivB.right_inv G
  refine ⟨E, realSpectralCalculus_eq_of_unitary_eq fun t => ?_⟩
  rw [borelRealSpectralCalculus_unitary_eq, hG]
  rfl

private theorem hasDerivAt_relative_unitary_of_arakiRelativeEntropy_lt_top {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : RelativeCyclicSeparatingData H) (hfin : arakiRelativeEntropy S < ⊤) :
    HasDerivAt (fun t : ℝ => inner ℂ S.psi (S.D.unitary t S.psi))
      (Complex.I * ((-(arakiRelativeEntropy S).toReal : ℝ) : ℂ)) 0 := by
  obtain ⟨E, hSD⟩ := relative_D_eq_borelRealSpectralCalculus S
  let μ := BorelPVM.scalarPVMMeasureB E S.psi
  have hhg : (S.psi, S.J.symm S.phi) ∈ (borelRealSpectralCalculus E).halfGraph := by
    rw [← hSD]
    exact S.psi_mem_halfGraph
  obtain ⟨hexp_int, hexp_val⟩ := halfGraph_integrable_and_integral_exp E hhg
  have hnorm_y : ‖S.J.symm S.phi‖ ^ 2 = 1 := by
    rw [S.J.symm.norm_map, S.norm_phi]; norm_num
  rw [hnorm_y] at hexp_val
  have hconst_val : ∫ _u : ℝ, (1 : ℝ) ∂μ = 1 := by
    rw [integral_const, smul_eq_mul, mul_one, Measure.real, BorelPVM.scalarPVMMeasureB_univ,
      S.norm_psi, mul_one, ENNReal.toReal_ofReal zero_le_one]
  have happrox (M : ℕ) : arakiApprox S M = ∫ u : ℝ, min (M : ℝ) (kleinFn u) ∂μ := by
    unfold arakiApprox
    rw [hSD]
    change (inner ℂ S.psi (BorelPVM.offDiagOpB E (arakiCutoff M)
      (arakiCutoff M).continuous.measurable (arakiCutoff M).norm_coe_le_norm S.psi)).re = _
    rw [BorelPVM.offDiagOpB_inner, BorelPVM.offDiagIntegralB_self]
    have hfun : (fun u : ℝ => (arakiCutoff M u : ℂ)) =
        fun u => ((min (M : ℝ) (kleinFn u) : ℝ) : ℂ) := rfl
    rw [hfun, integral_complex_ofReal, Complex.ofReal_re]
  have hmeas_min (M : ℕ) : Measurable (fun u : ℝ => ENNReal.ofReal (min (M : ℝ) (kleinFn u))) :=
    ENNReal.measurable_ofReal.comp (continuous_const.min (by unfold kleinFn; fun_prop)).measurable
  have hmono_min :
      Monotone (fun M : ℕ => fun u : ℝ => ENNReal.ofReal (min (M : ℝ) (kleinFn u))) := by
    intro M N hMN u
    exact ENNReal.ofReal_le_ofReal (min_le_min_right (kleinFn u) (Nat.cast_le.mpr hMN))
  have hsup_klein : (fun u : ℝ => ENNReal.ofReal (kleinFn u)) =
      fun u => ⨆ M : ℕ, ENNReal.ofReal (min (M : ℝ) (kleinFn u)) := by
    funext u
    apply le_antisymm
    · obtain ⟨N, hN⟩ := exists_nat_ge (kleinFn u)
      refine le_trans ?_ (le_iSup (fun M : ℕ => ENNReal.ofReal (min (M : ℝ) (kleinFn u))) N)
      rw [min_eq_right hN]
    · exact iSup_le fun M => ENNReal.ofReal_le_ofReal (min_le_right _ _)
  have hint_min (M : ℕ) : Integrable (fun u : ℝ => min (M : ℝ) (kleinFn u)) μ :=
    (integrable_const (M : ℝ)).mono'
      (continuous_const.min (by unfold kleinFn; fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun u => by
        rw [Real.norm_of_nonneg (le_min (Nat.cast_nonneg M) (kleinFn_nonneg u))]
        exact min_le_left _ _)
  have hlint_klein : ∫⁻ u, ENNReal.ofReal (kleinFn u) ∂μ = arakiRelativeEntropy S := by
    rw [hsup_klein, lintegral_iSup hmeas_min hmono_min]
    unfold arakiRelativeEntropy
    refine iSup_congr fun M => ?_
    rw [happrox M, ← ofReal_integral_eq_lintegral_ofReal (hint_min M)
      (ae_of_all _ fun u => le_min (Nat.cast_nonneg M) (kleinFn_nonneg u))]
  have hklein_int : Integrable kleinFn μ := by
    refine ⟨(by unfold kleinFn; fun_prop : Continuous kleinFn).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hfun : (fun u : ℝ => ‖kleinFn u‖ₑ) = fun u => ENNReal.ofReal (kleinFn u) := by
      funext u
      rw [Real.eNorm_eq_ofReal (kleinFn_nonneg u)]
    rw [hfun, hlint_klein]
    exact hfin
  have hklein_val : ∫ u : ℝ, kleinFn u ∂μ = (arakiRelativeEntropy S).toReal := by
    have heq := ofReal_integral_eq_lintegral_ofReal hklein_int
      (ae_of_all _ fun u => kleinFn_nonneg u)
    rw [hlint_klein] at heq
    have hto := congrArg ENNReal.toReal heq
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun u => kleinFn_nonneg u)] at hto
  have hid_eq : (fun u : ℝ => u) = fun u => (Real.exp u - 1) - kleinFn u := by
    funext u; unfold kleinFn; ring
  have hid_int : Integrable (fun u : ℝ => u) μ := by
    rw [hid_eq]
    exact (hexp_int.sub (integrable_const (1 : ℝ))).sub hklein_int
  have hid_val : ∫ u : ℝ, u ∂μ = -(arakiRelativeEntropy S).toReal := by
    have hcongr : ∫ u : ℝ, u ∂μ = ∫ u : ℝ, ((Real.exp u - 1) - kleinFn u) ∂μ :=
      integral_congr_ae (ae_of_all _ fun u => by unfold kleinFn; ring)
    have h1 : Integrable (fun u : ℝ => Real.exp u - 1) μ :=
      hexp_int.sub (integrable_const (1 : ℝ))
    have hs1 : ∫ u : ℝ, ((Real.exp u - 1) - kleinFn u) ∂μ =
        (∫ u : ℝ, (Real.exp u - 1) ∂μ) - ∫ u : ℝ, kleinFn u ∂μ :=
      integral_sub h1 hklein_int
    have hs2 : ∫ u : ℝ, (Real.exp u - 1) ∂μ =
        (∫ u : ℝ, Real.exp u ∂μ) - ∫ _u : ℝ, (1 : ℝ) ∂μ :=
      integral_sub hexp_int (integrable_const (1 : ℝ))
    rw [hcongr, hs1, hs2, hexp_val, hconst_val, hklein_val]
    ring
  have hinner_eq (t : ℝ) :
      inner ℂ S.psi (S.D.unitary t S.psi) = ∫ u : ℝ, expFun t u ∂μ := by
    rw [hSD, borelRealSpectralCalculus_unitary_eq, BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB,
      BorelPVM.offDiagOpB_inner, BorelPVM.offDiagIntegralB_self]
  have hderiv_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun t u => expFun t u)
    (F' := fun t u => Complex.I * (u : ℂ) * expFun t u)
    (x₀ := (0 : ℝ)) (s := Set.univ) (bound := fun u => ‖u‖)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun t =>
      (by unfold expFun; fun_prop : Continuous (expFun t)).aestronglyMeasurable)
    ((integrable_const (1 : ℝ)).mono'
      (by unfold expFun; fun_prop : Continuous (expFun 0)).aestronglyMeasurable
      (ae_of_all _ fun u => by simp [expFun]))
    ((continuous_const.mul Complex.continuous_ofReal).mul
      (by unfold expFun; fun_prop : Continuous (expFun 0))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u t _ => by
      have h1 : Complex.I * (t : ℂ) * (u : ℂ) = ((t * u : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      change ‖Complex.I * (u : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))‖ ≤ ‖u‖
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        h1, Complex.norm_exp_ofReal_mul_I, mul_one])
    hid_int.norm
    (Filter.Eventually.of_forall fun u t _ => by
      have h1 : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ) * (u : ℂ))
          (Complex.I * (u : ℂ)) t := by
        have h := (((hasDerivAt_id t).ofReal_comp).const_mul Complex.I).mul_const (u : ℂ)
        refine h.congr_deriv ?_
        simp
      have h2 := h1.cexp
      refine h2.congr_deriv ?_
      unfold expFun
      ring)
  have hfun_eq : (fun t : ℝ => inner ℂ S.psi (S.D.unitary t S.psi)) =
      fun t => ∫ u : ℝ, expFun t u ∂μ := funext hinner_eq
  rw [hfun_eq]
  refine hderiv_int.2.congr_deriv ?_
  have h0 : (fun u : ℝ => Complex.I * (u : ℂ) * expFun 0 u) = fun u : ℝ => Complex.I * (u : ℂ) := by
    funext u; simp [expFun]
  rw [h0, integral_const_mul, integral_complex_ofReal, hid_val]

private def leftUnitaryShiftRelativeData {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : RelativeCyclicSeparatingData H) (u : H →L[ℂ] H)
    (huM : u ∈ S.M) (huL : star u * u = 1) (huR : u * star u = 1) :
    RelativeCyclicSeparatingData H where
  M := S.M
  phi := S.phi
  psi := (star u) S.psi
  norm_phi := S.norm_phi
  norm_psi := by
    have h := (unitaryClmEquiv (star u) (by rwa [star_star]) (by rwa [star_star])).norm_map S.psi
    exact h.trans S.norm_psi
  cyclic_phi := S.cyclic_phi
  separating_phi := S.separating_phi
  cyclic_psi := by
    refine S.cyclic_psi.mono ?_
    rintro h ⟨b, hb, rfl⟩
    refine ⟨b * u, mul_mem hb huM, ?_⟩
    change b ((u * star u) S.psi) = b S.psi
    rw [huR]
    rfl
  separating_psi := by
    intro a ha h0
    have hau : a * star u = 0 := S.separating_psi (a * star u) (mul_mem ha (star_mem huM)) h0
    calc a = a * (star u * u) := by rw [huL, mul_one]
      _ = (a * star u) * u := (mul_assoc _ _ _).symm
      _ = 0 := by rw [hau, zero_mul]

set_option backward.isDefEq.respectTransparency false in
private theorem leftUnitaryShiftRelativeData_D_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : RelativeCyclicSeparatingData H) (u : H →L[ℂ] H)
    (huM : u ∈ S.M) (huL : star u * u = 1) (huR : u * star u = 1) :
    (leftUnitaryShiftRelativeData S u huM huL huR).D = S.D := by
  let Su := leftUnitaryShiftRelativeData S u huM huL huR
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let : S.graph.HasOrthogonalProjection := S.graph_hasProjection
  let : Su.graph.HasOrthogonalProjection := Su.graph_hasProjection
  have huStar_apply (x : H) : (star u) (u x) = x := by
    change (star u * u) x = x; rw [huL]; rfl
  have hu_apply_star (x : H) : u ((star u) x) = x := by
    change (u * star u) x = x; rw [huR]; rfl
  have hgraph_iff (x y : H) :
      PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair x y ∈ Su.graph ↔
        PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair x (u y) ∈ S.graph := by
    rw [Su.graph_iff_closure, S.graph_iff_closure]
    let T : H × H ≃ₜ H × H :=
      { toFun := fun p => (p.1, (star u) p.2)
        invFun := fun p => (p.1, u p.2)
        left_inv := fun ⟨a, b⟩ => Prod.ext rfl (hu_apply_star b)
        right_inv := fun ⟨a, b⟩ => Prod.ext rfl (huStar_apply b)
        continuous_toFun := continuous_fst.prodMk ((star u).continuous.comp continuous_snd)
        continuous_invFun := continuous_fst.prodMk (u.continuous.comp continuous_snd) }
    let Core := {p : H × H | ∃ b : H →L[ℂ] H, b ∈ S.M ∧ p = (b S.psi, (star b) S.phi)}
    let CoreU := {p : H × H | ∃ a : H →L[ℂ] H, a ∈ S.M ∧ p = (a ((star u) S.psi), (star a) S.phi)}
    have hcore : CoreU = T '' Core := by
      ext ⟨x', y'⟩
      constructor
      · rintro ⟨a, ha, hxy⟩
        have hx' : a ((star u) S.psi) = x' := (congrArg Prod.fst hxy).symm
        have hy' : (star a) S.phi = y' := (congrArg Prod.snd hxy).symm
        let b : H →L[ℂ] H := a * star u
        have hb : b ∈ S.M := mul_mem ha (star_mem huM)
        refine ⟨(b S.psi, (star b) S.phi), ⟨b, hb, rfl⟩, ?_⟩
        apply Prod.ext
        · exact hx'
        · change (star u) ((star (a * star u)) S.phi) = y'
          rw [star_mul, star_star]
          change (star u * u) ((star a) S.phi) = y'
          rw [huL, _root_.one_apply_eq_self, hy']
      · rintro ⟨_, ⟨b, hb, rfl⟩, hxy⟩
        have hx' : b S.psi = x' := congrArg Prod.fst hxy
        have hy' : (star u) ((star b) S.phi) = y' := congrArg Prod.snd hxy
        let a : H →L[ℂ] H := b * u
        have ha : a ∈ S.M := mul_mem hb huM
        refine ⟨a, ha, ?_⟩
        apply Prod.ext
        · rw [← hx']
          change b S.psi = b (u ((star u) S.psi))
          rw [hu_apply_star]
        · rw [← hy']
          change (star u) ((star b) S.phi) = (star (b * u)) S.phi
          rw [star_mul]; rfl
    change (x, y) ∈ closure CoreU ↔ (x, u y) ∈ closure Core
    rw [hcore, ← T.image_closure]
    constructor
    · rintro ⟨⟨a, b⟩, hab, hxy⟩
      have hx : a = x := congrArg Prod.fst hxy
      have hy : (star u) b = y := congrArg Prod.snd hxy
      rw [← hx, ← hy, hu_apply_star]
      exact hab
    · intro h
      exact ⟨(x, u y), h, Prod.ext rfl (huStar_apply y)⟩
  have hA : Su.A = S.A := by
    apply ContinuousLinearMap.ext
    intro x
    let ax : H := S.A x
    let cx : H := (star u) (S.blockC x)
    have hmem : PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair ax cx ∈ Su.graph := by
      rw [hgraph_iff]
      dsimp only [ax, cx]
      rw [hu_apply_star]
      have hp := Submodule.starProjection_apply_mem S.graph
        (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair x 0)
      rw [S.projection_inl] at hp
      exact hp
    have horth : PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair (x - ax) (-cx) ∈
        Su.graphᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro ⟨x', y'⟩ hp
      have hp' : PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair x' (u y') ∈ S.graph :=
        (hgraph_iff x' y').mp hp
      have hsub := Submodule.sub_starProjection_mem_orthogonal (K := S.graph)
        (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair x 0)
      rw [S.projection_inl] at hsub
      have h0 := (Submodule.mem_orthogonal S.graph _).mp hsub _ hp'
      change (inner ℂ x' (x - S.A x)).re + (inner ℂ (u y') (0 - S.blockC x)).re = 0 at h0
      change (inner ℂ x' (x - ax)).re + (inner ℂ y' (-cx)).re = 0
      have h2 : inner ℂ y' (-cx) = inner ℂ (u y') (0 - S.blockC x) := by
        rw [zero_sub, inner_neg_right, inner_neg_right]
        congr 1
        dsimp only [cx]
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      rw [h2]
      exact h0
    have hsplit : PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair x 0 =
        PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair ax cx +
        PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair (x - ax) (-cx) := by
      apply WithLp.ofLp_injective 2
      ext1
      · change x = ax + (x - ax); abel
      · change (0 : H) = cx + -cx; simp
    have hproj : Su.graph.starProjection
        (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair x 0) =
        PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair ax cx := by
      rw [hsplit, map_add, Su.graph.starProjection_eq_self_iff.mpr hmem,
        Su.graph.starProjection_apply_eq_zero_iff.mpr horth, add_zero]
    have hfst := congrArg (WithLp.fstL 2 ℝ H H) hproj
    exact hfst
  have hint_eq (g : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℂ)) :
      Su.intervalCalculus g = S.intervalCalculus g := by
    let rToC : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℝ) →ₐ[ℝ]
        C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℂ) :=
      { toFun := fun f => ⟨fun r => (f r : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
        map_one' := by ext r; simp
        map_mul' := fun f₁ f₂ => by ext r; simp
        map_zero' := by ext r; simp
        map_add' := fun f₁ f₂ => by ext r; simp
        commutes' := fun r => by ext t; simp }
    have hrToC_cont : Continuous rToC :=
      ContinuousMap.continuous_postcomp ⟨Complex.ofReal, Complex.continuous_ofReal⟩
    have hreal : ∀ f : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℝ),
        Su.intervalCalculus (rToC f) = S.intervalCalculus (rToC f) := by
      have hcl : IsClosed {f : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℝ) |
          Su.intervalCalculus (rToC f) = S.intervalCalculus (rToC f)} :=
        isClosed_eq (Su.intervalCalculus_continuous.comp hrToC_cont)
          (S.intervalCalculus_continuous.comp hrToC_cont)
      intro f
      induction f using ContinuousMap.induction_on_of_compact with
      | const c =>
        have hc : rToC (ContinuousMap.const _ c) = (c : ℂ) • 1 := by ext t; simp [rToC]
        rw [hc, map_smul, map_one, map_smul, map_one]
      | id =>
        have hid : rToC (ContinuousMap.restrict _ (ContinuousMap.id ℝ)) =
            PhysProof.ModularTheory.BoundedRecovery.intervalCoordinate := by ext t; rfl
        rw [hid, Su.intervalCalculus_coordinate, S.intervalCalculus_coordinate, hA]
      | star_id =>
        simp only [star_trivial]
        have hid : rToC (ContinuousMap.restrict _ (ContinuousMap.id ℝ)) =
            PhysProof.ModularTheory.BoundedRecovery.intervalCoordinate := by ext t; rfl
        rw [hid, Su.intervalCalculus_coordinate, S.intervalCalculus_coordinate, hA]
      | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
      | mul f₁ f₂ h₁ h₂ => rw [map_mul, map_mul, map_mul, h₁, h₂]
      | frequently f hf =>
        have hmem : f ∈ closure {g : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℝ) |
            Su.intervalCalculus (rToC g) = S.intervalCalculus (rToC g)} :=
          mem_closure_of_frequently_of_tendsto hf tendsto_id
        rwa [hcl.closure_eq] at hmem
    let gre : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℝ) :=
      ⟨fun r => (g r).re, Complex.continuous_re.comp g.continuous⟩
    let gim : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℝ) :=
      ⟨fun r => (g r).im, Complex.continuous_im.comp g.continuous⟩
    have hsplit : g = rToC gre + Complex.I • rToC gim := by
      ext r
      change g r = ((g r).re : ℂ) + Complex.I * ((g r).im : ℂ)
      rw [mul_comm, Complex.re_add_im]
    rw [hsplit, map_add, map_smul, map_add, map_smul, hreal gre, hreal gim]
  have hK : Su.K = S.K := by
    rw [← Su.intervalCalculus_weight, ← S.intervalCalculus_weight, hint_eq]
  have hcalc_eq : Su.D.calculus = S.D.calculus := by
    ext F x
    apply congrArg (fun T : H →L[ℂ] H => T x)
    apply Su.ext_of_mul_K
    change Su.logCalculusOp F * Su.K = S.logCalculusOp F * Su.K
    rw [Su.logCalculusOp_mul_K, hK, S.logCalculusOp_mul_K]
    exact hint_eq (PhysProof.ModularTheory.BoundedRecovery.weightedPullback F)
  change Su.D = S.D
  rcases h1 : Su.D with ⟨c1, nd1⟩
  rcases h2 : S.D with ⟨c2, nd2⟩
  rw [h1, h2] at hcalc_eq
  simp only at hcalc_eq
  subst hcalc_eq
  rfl

private theorem arakiRelativeEntropy_sub_unitary_shift {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : RelativeCyclicSeparatingData H) (u : H →L[ℂ] H)
    (huM : u ∈ S.M) (huL : star u * u = 1) (huR : u * star u = 1)
    (hfin : arakiRelativeEntropy S < ⊤)
    (hfin_u : arakiRelativeEntropy (leftUnitaryShiftRelativeData S u huM huL huR) < ⊤)
    (u_flow : ℝ → H →L[ℂ] H)
    (hu0 : u_flow 0 = u)
    (hinter : ∀ t : ℝ, S.D.unitary t * star u * S.D.unitary (-t) = star (u_flow t))
    {η : H} (hd : HasDerivAt (fun t : ℝ => u_flow t ((star u) S.psi)) η 0) :
    (arakiRelativeEntropy S).toReal -
        (arakiRelativeEntropy (leftUnitaryShiftRelativeData S u huM huL huR)).toReal =
      (inner ℂ η S.psi).im := by
  let Su := leftUnitaryShiftRelativeData S u huM huL huR
  have h1 := hasDerivAt_relative_unitary_of_arakiRelativeEntropy_lt_top S hfin
  have h2 := hasDerivAt_relative_unitary_of_arakiRelativeEntropy_lt_top Su hfin_u
  rw [leftUnitaryShiftRelativeData_D_eq S u huM huL huR] at h2
  have hdiff : HasDerivAt
      (fun t : ℝ => inner ℂ ((star u) S.psi) (S.D.unitary t ((star u) S.psi)) -
        inner ℂ S.psi (S.D.unitary t S.psi))
      (Complex.I * ((-(arakiRelativeEntropy Su).toReal : ℝ) : ℂ) -
        Complex.I * ((-(arakiRelativeEntropy S).toReal : ℝ) : ℂ)) 0 :=
    h2.sub h1
  have hslope1 := hasDerivAt_iff_tendsto_slope_zero.mp hdiff
  have hgamma0 : u_flow 0 ((star u) S.psi) = S.psi := by
    rw [hu0]
    change (u * star u) S.psi = S.psi
    rw [huR]
    rfl
  have hdiff_eq (t : ℝ) :
      (inner ℂ ((star u) S.psi) (S.D.unitary t ((star u) S.psi)) -
        inner ℂ S.psi (S.D.unitary t S.psi)) =
      inner ℂ (u_flow t ((star u) S.psi) - S.psi) (S.D.unitary t S.psi) := by
    have hstep : S.D.unitary t ((star u) S.psi) = (star (u_flow t)) (S.D.unitary t S.psi) := by
      have hmul := congrArg (fun T : H →L[ℂ] H => (T * S.D.unitary t) S.psi) (hinter t)
      have hassoc : S.D.unitary t * star u =
          (S.D.unitary t * star u * S.D.unitary (-t)) * S.D.unitary t := by
        rw [mul_assoc, mul_assoc, S.D.unitary_neg_mul, mul_one]
      calc S.D.unitary t ((star u) S.psi)
          = (S.D.unitary t * star u) S.psi := rfl
        _ = ((S.D.unitary t * star u * S.D.unitary (-t)) * S.D.unitary t) S.psi :=
              congrArg (fun T : H →L[ℂ] H => T S.psi) hassoc
        _ = (star (u_flow t)) (S.D.unitary t S.psi) := hmul
    rw [hstep, ContinuousLinearMap.star_eq_adjoint (u_flow t),
      ContinuousLinearMap.adjoint_inner_right, inner_sub_left]
  have hd_slope := hasDerivAt_iff_tendsto_slope_zero.mp hd
  have hU_cont : Tendsto (fun t : ℝ => S.D.unitary t S.psi) (𝓝[≠] 0) (𝓝 S.psi) := by
    have h : Tendsto (fun t : ℝ => S.D.unitary t S.psi)
        (𝓝[≠] (0 : ℝ)) (𝓝 (S.D.unitary 0 S.psi)) :=
      ((S.D.continuous_unitary_apply S.psi).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa only [S.D.unitary_zero, _root_.one_apply_eq_self] using h
  have hslope2 :
      Tendsto (fun t : ℝ => t⁻¹ •
        ((inner ℂ ((star u) S.psi) (S.D.unitary t ((star u) S.psi)) -
            inner ℂ S.psi (S.D.unitary t S.psi)) -
          (inner ℂ ((star u) S.psi) (S.D.unitary 0 ((star u) S.psi)) -
            inner ℂ S.psi (S.D.unitary 0 S.psi))))
        (𝓝[≠] 0) (𝓝 (inner ℂ η S.psi)) := by
    have hin := hd_slope.inner (𝕜 := ℂ) hU_cont
    refine hin.congr fun t => ?_
    simp only [zero_add, hgamma0, S.D.unitary_zero, _root_.one_apply_eq_self]
    have h0 : inner ℂ ((star u) S.psi) ((star u) S.psi) = inner ℂ S.psi S.psi := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        star_star]
      change inner ℂ S.psi ((u * star u) S.psi) = inner ℂ S.psi S.psi
      rw [huR]; rfl
    rw [h0, sub_self, sub_zero, hdiff_eq t, ← Complex.coe_smul t⁻¹, inner_smul_left,
      Complex.conj_ofReal, ← Complex.real_smul]
  simp only [zero_add] at hslope1
  have heq_lim := tendsto_nhds_unique hslope1 hslope2
  have him := congrArg Complex.im heq_lim
  simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul] at him
  linarith

set_option backward.isDefEq.respectTransparency false in
private theorem commutant_unitary_shift_D_calculus {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S₁ S₂ : RelativeCyclicSeparatingData H)
    (u' : H →L[ℂ] H)
    (hu'M : u' ∈ S₁.M.commutant) (hu'L : star u' * u' = 1) (hu'R : u' * star u' = 1)
    (hM : S₂.M = S₁.M) (hphi : S₂.phi = S₁.phi) (hpsi : S₂.psi = u' S₁.psi)
    (F : BoundedContinuousFunction ℝ ℂ) :
    S₂.D.calculus F = u' * S₁.D.calculus F * star u' := by
  let V : H ≃ₗᵢ[ℂ] H := unitaryClmEquiv u' hu'L hu'R
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let : S₂.graph.HasOrthogonalProjection := S₂.graph_hasProjection
  let : S₁.graph.HasOrthogonalProjection := S₁.graph_hasProjection
  have hgraph_iff (x y : H) :
      PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair x y ∈ S₂.graph ↔
        PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair ((star u') x) y ∈ S₁.graph := by
    rw [S₂.graph_iff_closure, S₁.graph_iff_closure]
    let T : H × H ≃ₜ H × H :=
      { toFun := fun p => (u' p.1, p.2)
        invFun := fun p => ((star u') p.1, p.2)
        left_inv := fun ⟨a, b⟩ => Prod.ext (by change (star u' * u') a = a; rw [hu'L]; rfl) rfl
        right_inv := fun ⟨a, b⟩ => Prod.ext (by change (u' * star u') a = a; rw [hu'R]; rfl) rfl
        continuous_toFun := (u'.continuous.comp continuous_fst).prodMk continuous_snd
        continuous_invFun := ((star u').continuous.comp continuous_fst).prodMk continuous_snd }
    let Core1 := {p : H × H | ∃ a : H →L[ℂ] H, a ∈ S₁.M ∧ p = (a S₁.psi, (star a) S₁.phi)}
    let Core2 := {p : H × H | ∃ a : H →L[ℂ] H, a ∈ S₂.M ∧ p = (a S₂.psi, (star a) S₂.phi)}
    have hcore : Core2 = T '' Core1 := by
      ext ⟨x', y'⟩
      constructor
      · rintro ⟨a, ha, hxy⟩
        have ha1 : a ∈ S₁.M := hM ▸ ha
        have hcomm := VonNeumannAlgebra.mem_commutant_iff.mp hu'M a ha1
        refine ⟨(a S₁.psi, (star a) S₁.phi), ⟨a, ha1, rfl⟩, ?_⟩
        apply Prod.ext
        · change u' (a S₁.psi) = x'
          have hx' : a (u' S₁.psi) = x' := by rw [← hpsi]; exact (congrArg Prod.fst hxy).symm
          rw [← hx']
          exact congrArg (fun C : H →L[ℂ] H => C S₁.psi) hcomm.symm
        · rw [← hphi]
          exact (congrArg Prod.snd hxy).symm
      · rintro ⟨_, ⟨a, ha1, rfl⟩, hxy⟩
        have hcomm := VonNeumannAlgebra.mem_commutant_iff.mp hu'M a ha1
        refine ⟨a, hM.symm ▸ ha1, ?_⟩
        apply Prod.ext
        · rw [hpsi, ← congrArg Prod.fst hxy]
          exact congrArg (fun C : H →L[ℂ] H => C S₁.psi) hcomm.symm
        · rw [hphi]
          exact (congrArg Prod.snd hxy).symm
    change (x, y) ∈ closure Core2 ↔ ((star u') x, y) ∈ closure Core1
    rw [hcore, ← T.image_closure]
    constructor
    · rintro ⟨⟨a, b⟩, hab, hxy⟩
      have hx : u' a = x := congrArg Prod.fst hxy
      have hy : b = y := congrArg Prod.snd hxy
      rw [← hx, ← hy]
      have h1 : (star u') (u' a) = a := by change (star u' * u') a = a; rw [hu'L]; rfl
      rwa [h1]
    · intro h
      refine ⟨((star u') x, y), h, Prod.ext ?_ rfl⟩
      change (u' * star u') x = x; rw [hu'R]; rfl
  have hA : S₂.A = u' * S₁.A * star u' := by
    apply ContinuousLinearMap.ext
    intro x
    let ax : H := u' (S₁.A ((star u') x))
    let cx : H := S₁.blockC ((star u') x)
    have hmem : PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair ax cx ∈ S₂.graph := by
      rw [hgraph_iff]
      have h1 : (star u') ax = S₁.A ((star u') x) := by
        change (star u' * u') (S₁.A ((star u') x)) = _; rw [hu'L]; rfl
      rw [h1]
      have hp := Submodule.starProjection_apply_mem S₁.graph
        (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair ((star u') x) 0)
      rw [S₁.projection_inl] at hp
      exact hp
    have horth : PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair (x - ax) (-cx) ∈
        S₂.graphᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro ⟨x', y'⟩ hp
      have hp' := (hgraph_iff x' y').mp hp
      have hsub := Submodule.sub_starProjection_mem_orthogonal (K := S₁.graph)
        (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair ((star u') x) 0)
      rw [S₁.projection_inl] at hsub
      have h0 := (Submodule.mem_orthogonal S₁.graph _).mp hsub _ hp'
      change (inner ℂ ((star u') x') ((star u') x - S₁.A ((star u') x))).re +
        (inner ℂ y' (0 - S₁.blockC ((star u') x))).re = 0 at h0
      change (inner ℂ x' (x - ax)).re + (inner ℂ y' (-cx)).re = 0
      have h1 : inner ℂ x' (x - ax) =
          inner ℂ ((star u') x') ((star u') x - S₁.A ((star u') x)) := by
        rw [← V.symm.inner_map_map, map_sub]
        change inner ℂ ((star u') x') ((star u') x - (star u' * u') (S₁.A ((star u') x))) = _
        rw [hu'L]; rfl
      rw [h1, show -cx = 0 - S₁.blockC ((star u') x) by simp [cx]]
      exact h0
    have hsplit : PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair x 0 =
        PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair ax cx +
        PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair (x - ax) (-cx) := by
      apply WithLp.ofLp_injective 2
      ext1
      · change x = ax + (x - ax); abel
      · change (0 : H) = cx + -cx; simp
    have hproj : S₂.graph.starProjection
        (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair x 0) =
        PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair ax cx := by
      rw [hsplit, map_add, S₂.graph.starProjection_eq_self_iff.mpr hmem,
        S₂.graph.starProjection_apply_eq_zero_iff.mpr horth, add_zero]
    exact congrArg (WithLp.fstL 2 ℝ H H) hproj
  have hconj_mul (T₁ T₂ : H →L[ℂ] H) :
      (u' * T₁ * star u') * (u' * T₂ * star u') = u' * (T₁ * T₂) * star u' := by
    calc (u' * T₁ * star u') * (u' * T₂ * star u')
        = u' * T₁ * (star u' * u') * T₂ * star u' := by noncomm_ring
      _ = u' * (T₁ * T₂) * star u' := by rw [hu'L]; noncomm_ring
  have hint_eq (g : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℂ)) :
      S₂.intervalCalculus g = u' * S₁.intervalCalculus g * star u' := by
    let rToC : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℝ) →ₐ[ℝ]
        C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℂ) :=
      { toFun := fun f => ⟨fun r => (f r : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
        map_one' := by ext r; simp
        map_mul' := fun f₁ f₂ => by ext r; simp
        map_zero' := by ext r; simp
        map_add' := fun f₁ f₂ => by ext r; simp
        commutes' := fun r => by ext t; simp }
    have hrToC_cont : Continuous rToC :=
      ContinuousMap.continuous_postcomp ⟨Complex.ofReal, Complex.continuous_ofReal⟩
    have hcontR : Continuous (fun f : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℝ) =>
        u' * S₁.intervalCalculus (rToC f) * star u') :=
      (continuous_const.mul (S₁.intervalCalculus_continuous.comp hrToC_cont)).mul continuous_const
    have hreal : ∀ f : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℝ),
        S₂.intervalCalculus (rToC f) = u' * S₁.intervalCalculus (rToC f) * star u' := by
      have hcl : IsClosed {f : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℝ) |
          S₂.intervalCalculus (rToC f) = u' * S₁.intervalCalculus (rToC f) * star u'} :=
        isClosed_eq (S₂.intervalCalculus_continuous.comp hrToC_cont) hcontR
      intro f
      induction f using ContinuousMap.induction_on_of_compact with
      | const c =>
        have hc : rToC (ContinuousMap.const _ c) = (c : ℂ) • 1 := by ext t; simp [rToC]
        rw [hc, map_smul, map_one, map_smul, map_one]
        calc (c : ℂ) • (1 : H →L[ℂ] H) = (c : ℂ) • (u' * star u') := by rw [hu'R]
          _ = u' * ((c : ℂ) • (1 : H →L[ℂ] H)) * star u' := by
              rw [mul_smul_comm, smul_mul_assoc, mul_one]
      | id =>
        have hid : rToC (ContinuousMap.restrict _ (ContinuousMap.id ℝ)) =
            PhysProof.ModularTheory.BoundedRecovery.intervalCoordinate := by ext t; rfl
        rw [hid, S₂.intervalCalculus_coordinate, S₁.intervalCalculus_coordinate, hA]
      | star_id =>
        simp only [star_trivial]
        have hid : rToC (ContinuousMap.restrict _ (ContinuousMap.id ℝ)) =
            PhysProof.ModularTheory.BoundedRecovery.intervalCoordinate := by ext t; rfl
        rw [hid, S₂.intervalCalculus_coordinate, S₁.intervalCalculus_coordinate, hA]
      | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, mul_add, add_mul]
      | mul f₁ f₂ h₁ h₂ => rw [map_mul, map_mul, map_mul, h₁, h₂, hconj_mul]
      | frequently f hf =>
        have hmem : f ∈ closure {g : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℝ) |
            S₂.intervalCalculus (rToC g) = u' * S₁.intervalCalculus (rToC g) * star u'} :=
          mem_closure_of_frequently_of_tendsto hf tendsto_id
        rwa [hcl.closure_eq] at hmem
    let gre : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℝ) :=
      ⟨fun r => (g r).re, Complex.continuous_re.comp g.continuous⟩
    let gim : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℝ) :=
      ⟨fun r => (g r).im, Complex.continuous_im.comp g.continuous⟩
    have hsplit : g = rToC gre + Complex.I • rToC gim := by
      ext r
      change g r = ((g r).re : ℂ) + Complex.I * ((g r).im : ℂ)
      rw [mul_comm, Complex.re_add_im]
    rw [hsplit, map_add, map_smul, map_add, map_smul, hreal gre, hreal gim,
      mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have hK : S₂.K = u' * S₁.K * star u' := by
    rw [← S₂.intervalCalculus_weight, ← S₁.intervalCalculus_weight, hint_eq]
  apply S₂.ext_of_mul_K
  change S₂.logCalculusOp F * S₂.K = (u' * S₁.logCalculusOp F * star u') * S₂.K
  rw [S₂.logCalculusOp_mul_K, hK, hconj_mul, S₁.logCalculusOp_mul_K]
  exact hint_eq (PhysProof.ModularTheory.BoundedRecovery.weightedPullback F)

private theorem commutant_unitary_shift_entropy_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S₁ S₂ : RelativeCyclicSeparatingData H)
    (u' : H →L[ℂ] H)
    (hu'M : u' ∈ S₁.M.commutant) (hu'L : star u' * u' = 1) (hu'R : u' * star u' = 1)
    (hM : S₂.M = S₁.M) (hphi : S₂.phi = S₁.phi) (hpsi : S₂.psi = u' S₁.psi) :
    arakiRelativeEntropy S₂ = arakiRelativeEntropy S₁ := by
  unfold arakiRelativeEntropy
  refine iSup_congr fun M => congrArg ENNReal.ofReal ?_
  unfold arakiApprox
  rw [commutant_unitary_shift_D_calculus S₁ S₂ u' hu'M hu'L hu'R hM hphi hpsi, hpsi]
  change (inner ℂ (u' S₁.psi)
      (u' (S₁.D.calculus (arakiCutoff M) ((star u' * u') S₁.psi)))).re = _
  rw [hu'L, _root_.one_apply_eq_self, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint]
  change (inner ℂ S₁.psi ((star u' * u') (S₁.D.calculus (arakiCutoff M) S₁.psi))).re = _
  rw [hu'L]
  rfl

private theorem arakiRelativeEntropy_smul_phase {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S₁ S₂ : RelativeCyclicSeparatingData H) (c : ℂ) (hc : ‖c‖ = 1)
    (hM : S₂.M = S₁.M) (hphi : S₂.phi = S₁.phi) (hpsi : S₂.psi = c • S₁.psi) :
    arakiRelativeEntropy S₂ = arakiRelativeEntropy S₁ := by
  have hmul : star c * c = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hc]
    norm_num
  have hmul' : c * star c = 1 := by rw [mul_comm, hmul]
  let u' : H →L[ℂ] H := c • (1 : H →L[ℂ] H)
  have hu'M : u' ∈ S₁.M.commutant := by
    rw [VonNeumannAlgebra.mem_commutant_iff]
    intro a _
    dsimp only [u']
    rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have hu'L : star u' * u' = 1 := by
    dsimp only [u']
    rw [star_smul, star_one, smul_mul_smul_comm, one_mul, hmul, one_smul]
  have hu'R : u' * star u' = 1 := by
    dsimp only [u']
    rw [star_smul, star_one, smul_mul_smul_comm, one_mul, hmul', one_smul]
  exact commutant_unitary_shift_entropy_eq S₁ S₂ u' hu'M hu'L hu'R hM hphi hpsi

private theorem split_wave_D_calculus {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S₀ : PhysProof.ModularTheory.BoundedRecovery.StandardModularData H)
    (u' u : H →L[ℂ] H)
    (hu'M : u' ∈ S₀.M.commutant) (hu'L : star u' * u' = 1) (hu'R : u' * star u' = 1)
    (huM : u ∈ S₀.M) (huL : star u * u = 1) (huR : u * star u = 1)
    (S : RelativeCyclicSeparatingData H)
    (hM : S.M = S₀.M) (hphi : S.phi = S₀.xi) (hpsi : S.psi = u' (u S₀.xi))
    (F : BoundedContinuousFunction ℝ ℂ) :
    S.D.calculus F = u' * S₀.D.calculus F * star u' := by
  let S_inner := unitaryExcitationRelativeData S₀ u huM huL huR
  rw [commutant_unitary_shift_D_calculus S_inner S u' hu'M hu'L hu'R hM hphi hpsi F,
    unitaryExcitationRelativeData_D_calculus]

private theorem split_wave_entropy_and_flow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S₀ : PhysProof.ModularTheory.BoundedRecovery.StandardModularData H)
    (u' u : H →L[ℂ] H)
    (hu'M : u' ∈ S₀.M.commutant) (hu'L : star u' * u' = 1) (hu'R : u' * star u' = 1)
    (huM : u ∈ S₀.M) (huL : star u * u = 1) (huR : u * star u = 1)
    (S : RelativeCyclicSeparatingData H)
    (hM : S.M = S₀.M) (hphi : S.phi = S₀.xi) (hpsi : S.psi = u' (u S₀.xi)) :
    arakiRelativeEntropy S = arakiRelativeEntropy (unitaryExcitationRelativeData S₀ u huM huL huR) ∧
    (∀ (t : ℝ) (a : H →L[ℂ] H), a ∈ S₀.M →
      S.D.unitary t * a * S.D.unitary (-t) = S₀.sigma t a) := by
  constructor
  · unfold arakiRelativeEntropy
    refine iSup_congr fun M => congrArg ENNReal.ofReal ?_
    unfold arakiApprox
    rw [split_wave_D_calculus S₀ u' u hu'M hu'L hu'R huM huL huR S hM hphi hpsi,
      unitaryExcitationRelativeData_D_calculus, hpsi]
    change (inner ℂ (u' (u S₀.xi))
        (u' (S₀.D.calculus (arakiCutoff M) ((star u' * u') (u S₀.xi))))).re = _
    rw [hu'L, _root_.one_apply_eq_self, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint]
    change (inner ℂ (u S₀.xi) ((star u' * u') (S₀.D.calculus (arakiCutoff M) (u S₀.xi)))).re = _
    rw [hu'L]
    rfl
  · intro t a ha
    have h1 := split_wave_D_calculus S₀ u' u hu'M hu'L hu'R huM huL huR S hM hphi hpsi
      (PhysProof.ModularTheory.BoundedRecovery.spectralCharacter t)
    have h2 := split_wave_D_calculus S₀ u' u hu'M hu'L hu'R huM huL huR S hM hphi hpsi
      (PhysProof.ModularTheory.BoundedRecovery.spectralCharacter (-t))
    change (S.D.calculus (PhysProof.ModularTheory.BoundedRecovery.spectralCharacter t)) * a *
      (S.D.calculus (PhysProof.ModularTheory.BoundedRecovery.spectralCharacter (-t))) = _
    rw [h1, h2]
    have hca := VonNeumannAlgebra.mem_commutant_iff.mp hu'M a ha
    have hcsig := VonNeumannAlgebra.mem_commutant_iff.mp hu'M (S₀.sigma t a)
      (S₀.modular_covariance t a ha)
    have hmid : star u' * a * u' = a := by
      rw [mul_assoc, hca, ← mul_assoc, hu'L, one_mul]
    calc (u' * S₀.D.unitary t * star u') * a * (u' * S₀.D.unitary (-t) * star u')
        = u' * S₀.D.unitary t * (star u' * a * u') * S₀.D.unitary (-t) * star u' := by noncomm_ring
      _ = u' * (S₀.D.unitary t * a * S₀.D.unitary (-t)) * star u' := by rw [hmid]; noncomm_ring
      _ = u' * S₀.sigma t a * star u' := rfl
      _ = S₀.sigma t a * (u' * star u') := by rw [← hcsig, mul_assoc]
      _ = S₀.sigma t a := by rw [hu'R, mul_one]

private theorem exists_hasDerivAt_smul_expVec {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h]
    {c : ℝ → ℂ} {c' : ℂ} {w : ℝ → h} {w' : h}
    (hc : HasDerivAt c c' 0) (hw : HasDerivAt w w' 0) :
    ∃ η : BoseFockSpace h, HasDerivAt (fun t : ℝ => c t • expVec (w t)) η 0 := by
  let γ : ℝ → BoseFockSpace h := fun t => c t • expVec (w t)
  let d : ℝ → BoseFockSpace h := fun t => t⁻¹ • (γ t - γ 0)
  let a : ℝ → ℂ := fun t => c t * Complex.exp (inner ℂ (w 0) (w t - w 0))
  have ha0 : a 0 = c 0 := by simp [a]
  have ha_deriv : HasDerivAt a (c' + c 0 * inner ℂ (w 0) w') 0 := by
    have hw_sub : HasDerivAt (fun t : ℝ => w t - w 0) w' 0 := hw.sub_const (w 0)
    have hin : HasDerivAt (fun t : ℝ => inner ℂ (w 0) (w t - w 0)) (inner ℂ (w 0) w') 0 :=
      ((innerSL ℂ (w 0)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 hw_sub
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (inner ℂ (w 0) (w t - w 0)))
        (inner ℂ (w 0) w') 0 := by
      simpa only [sub_self, inner_zero_right, Complex.exp_zero, one_mul] using hin.cexp
    have hmul := hc.mul hexp
    refine hmul.congr_deriv ?_
    simp only [sub_self, inner_zero_right, Complex.exp_zero, mul_one]
  let a' : ℂ := c' + c 0 * inner ℂ (w 0) w'
  let z : ℝ → h := fun t => t⁻¹ • (w t - w 0)
  have hz_lim : Tendsto z (𝓝[≠] 0) (𝓝 w') := by
    simpa only [z, zero_add] using hasDerivAt_iff_tendsto_slope_zero.mp hw
  have ha_slope : Tendsto (fun t : ℝ => (t⁻¹ : ℝ) • (a t - a 0)) (𝓝[≠] 0) (𝓝 a') := by
    simpa only [zero_add] using hasDerivAt_iff_tendsto_slope_zero.mp ha_deriv
  have ha_cont : Tendsto a (𝓝[≠] 0) (𝓝 (a 0)) :=
    ha_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  let φ : ℂ → ℂ := fun ζ => if ζ = 0 then 1 else (Complex.exp ζ - 1) / ζ
  have hφ_cont : ContinuousAt φ 0 := by
    have hexp : HasDerivAt Complex.exp 1 (0 : ℂ) := by simpa using Complex.hasDerivAt_exp (0 : ℂ)
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hexp
    have hlim : Tendsto (fun ζ : ℂ => (Complex.exp ζ - 1) / ζ) (𝓝[≠] (0 : ℂ)) (𝓝 (1 : ℂ)) := by
      refine hslope.congr fun ζ => ?_
      simp only [zero_add, Complex.exp_zero, smul_eq_mul, inv_mul_eq_div]
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
    refine ⟨δ, hδ, fun ζ hζ => ?_⟩
    by_cases hz : ζ = 0
    · simp only [φ, hz, ↓reduceIte, dist_self, hε]
    · simpa only [φ, hz, ↓reduceIte] using hδ_spec hz hζ
  let C0 : ℂ := Complex.exp (inner ℂ (w 0) (w 0))
  have hinner_γ (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) :
      inner ℂ (γ s) (γ t) =
        C0 * starRingEnd ℂ (a s) * a t *
          Complex.exp (((s * t : ℝ) : ℂ) * inner ℂ (z s) (z t)) := by
    dsimp only [γ, C0, a]
    rw [inner_smul_left, inner_smul_right, inner_expVec]
    have hw_split : inner ℂ (w s) (w t) =
        inner ℂ (w 0) (w 0) + inner ℂ (w s - w 0) (w 0) + inner ℂ (w 0) (w t - w 0) +
          ((s * t : ℝ) : ℂ) * inner ℂ (z s) (z t) := by
      have hws : w s = w 0 + (w s - w 0) := by abel
      have hwt : w t = w 0 + (w t - w 0) := by abel
      have hzs : w s - w 0 = s • z s := by dsimp only [z]; rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
      have hzt : w t - w 0 = t • z t := by dsimp only [z]; rw [smul_smul, mul_inv_cancel₀ ht, one_smul]
      nth_rw 1 [hws, hwt]
      rw [inner_add_left, inner_add_right, inner_add_right]
      have hcross : inner ℂ (w s - w 0) (w t - w 0) = ((s * t : ℝ) : ℂ) * inner ℂ (z s) (z t) := by
        rw [hzs, hzt, ← Complex.coe_smul s, ← Complex.coe_smul t, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul]
      rw [hcross]
      ring
    rw [hw_split, Complex.exp_add, Complex.exp_add, Complex.exp_add, map_mul, ← Complex.exp_conj,
      inner_conj_symm]
    ring
  have hinner_γ_zero_left (t : ℝ) :
      inner ℂ (γ 0) (γ t) = C0 * starRingEnd ℂ (a 0) * a t := by
    rw [ha0]
    dsimp only [γ, C0, a]
    rw [inner_smul_left, inner_smul_right, inner_expVec]
    have hwt : w t = w 0 + (w t - w 0) := by abel
    nth_rw 1 [hwt]
    rw [inner_add_right, Complex.exp_add]
    ring
  have hinner_γ_zero_right (s : ℝ) :
      inner ℂ (γ s) (γ 0) = C0 * starRingEnd ℂ (a s) * a 0 := by
    rw [ha0]
    dsimp only [γ, C0, a]
    rw [inner_smul_left, inner_smul_right, inner_expVec]
    have hws : w s = w 0 + (w s - w 0) := by abel
    nth_rw 1 [hws]
    rw [inner_add_left, Complex.exp_add, map_mul, ← Complex.exp_conj, inner_conj_symm]
    ring
  have hinner_d (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) :
      inner ℂ (d s) (d t) =
        C0 * (starRingEnd ℂ (a s) * a t * (inner ℂ (z s) (z t) *
            φ (((s * t : ℝ) : ℂ) * inner ℂ (z s) (z t))) +
          starRingEnd ℂ ((s⁻¹ : ℝ) • (a s - a 0)) * ((t⁻¹ : ℝ) • (a t - a 0))) := by
    dsimp only [d]
    rw [← Complex.coe_smul s⁻¹, ← Complex.coe_smul t⁻¹, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, inner_sub_left, inner_sub_right, inner_sub_right,
      hinner_γ s t hs ht, hinner_γ_zero_left t, hinner_γ_zero_right s, hinner_γ_zero_left 0]
    have hst : ((s * t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hs ht)
    have hφ_id : (Complex.exp (((s * t : ℝ) : ℂ) * inner ℂ (z s) (z t)) - 1) =
        ((s * t : ℝ) : ℂ) * (inner ℂ (z s) (z t) * φ (((s * t : ℝ) : ℂ) * inner ℂ (z s) (z t))) := by
      dsimp only [φ]
      by_cases hζ : ((s * t : ℝ) : ℂ) * inner ℂ (z s) (z t) = 0
      · rw [hζ, Complex.exp_zero, sub_self]
        rcases mul_eq_zero.mp hζ with h1 | h2
        · exact absurd h1 hst
        · simp [h2]
      · simp only [hζ, ↓reduceIte]
        have hmul : ((s * t : ℝ) : ℂ) * (inner ℂ (z s) (z t) *
            ((Complex.exp (((s * t : ℝ) : ℂ) * inner ℂ (z s) (z t)) - 1) /
              (((s * t : ℝ) : ℂ) * inner ℂ (z s) (z t)))) =
            (((s * t : ℝ) : ℂ) * inner ℂ (z s) (z t)) *
            ((Complex.exp (((s * t : ℝ) : ℂ) * inner ℂ (z s) (z t)) - 1) /
              (((s * t : ℝ) : ℂ) * inner ℂ (z s) (z t))) := by ring
        rw [hmul, mul_div_cancel₀ _ hζ]
    have h1 : (s⁻¹ : ℂ) * ((t⁻¹ : ℂ) *
        (C0 * starRingEnd ℂ (a s) * a t *
            Complex.exp (((s * t : ℝ) : ℂ) * inner ℂ (z s) (z t)) -
          C0 * starRingEnd ℂ (a s) * a 0 -
          (C0 * starRingEnd ℂ (a 0) * a t - C0 * starRingEnd ℂ (a 0) * a 0))) =
        C0 * (starRingEnd ℂ (a s) * a t *
            (((s⁻¹ : ℂ) * (t⁻¹ : ℂ)) *
              (Complex.exp (((s * t : ℝ) : ℂ) * inner ℂ (z s) (z t)) - 1)) +
          ((s⁻¹ : ℂ) * starRingEnd ℂ (a s - a 0)) * ((t⁻¹ : ℂ) * (a t - a 0))) := by
      rw [map_sub]
      ring
    rw [Complex.ofReal_inv, Complex.ofReal_inv, h1, hφ_id]
    have hinv : (s⁻¹ : ℂ) * (t⁻¹ : ℂ) * ((s * t : ℝ) : ℂ) = 1 := by
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hs, Complex.ofReal_ne_zero.mpr ht]
    rw [← mul_assoc ((s⁻¹ : ℂ) * (t⁻¹ : ℂ)), hinv, one_mul]
    simp only [Complex.real_smul, map_mul, map_inv₀, Complex.conj_ofReal, Complex.ofReal_inv]
  let L : ℂ := C0 * (starRingEnd ℂ (a 0) * a 0 * (inner ℂ w' w' * 1) +
      starRingEnd ℂ a' * a')
  have hlim_prod :
      Tendsto (fun p : ℝ × ℝ => inner ℂ (d p.1) (d p.2))
        ((𝓝[≠] (0 : ℝ)) ×ˢ (𝓝[≠] (0 : ℝ))) (𝓝 L) := by
    let F : ℝ × ℝ → ℂ := fun p =>
      C0 * (starRingEnd ℂ (a p.1) * a p.2 *
          (inner ℂ (z p.1) (z p.2) *
            φ (((p.1 * p.2 : ℝ) : ℂ) * inner ℂ (z p.1) (z p.2))) +
        starRingEnd ℂ ((p.1⁻¹ : ℝ) • (a p.1 - a 0)) * ((p.2⁻¹ : ℝ) • (a p.2 - a 0)))
    have hF_lim : Tendsto F ((𝓝[≠] (0 : ℝ)) ×ˢ (𝓝[≠] (0 : ℝ))) (𝓝 L) := by
      have ha1 : Tendsto (fun p : ℝ × ℝ => a p.1)
          ((𝓝[≠] (0 : ℝ)) ×ˢ (𝓝[≠] (0 : ℝ))) (𝓝 (a 0)) := ha_cont.comp tendsto_fst
      have ha2 : Tendsto (fun p : ℝ × ℝ => a p.2)
          ((𝓝[≠] (0 : ℝ)) ×ˢ (𝓝[≠] (0 : ℝ))) (𝓝 (a 0)) := ha_cont.comp tendsto_snd
      have hz1 : Tendsto (fun p : ℝ × ℝ => z p.1)
          ((𝓝[≠] (0 : ℝ)) ×ˢ (𝓝[≠] (0 : ℝ))) (𝓝 w') := hz_lim.comp tendsto_fst
      have hz2 : Tendsto (fun p : ℝ × ℝ => z p.2)
          ((𝓝[≠] (0 : ℝ)) ×ˢ (𝓝[≠] (0 : ℝ))) (𝓝 w') := hz_lim.comp tendsto_snd
      have hzin : Tendsto (fun p : ℝ × ℝ => inner ℂ (z p.1) (z p.2))
          ((𝓝[≠] (0 : ℝ)) ×ˢ (𝓝[≠] (0 : ℝ))) (𝓝 (inner ℂ w' w')) := hz1.inner hz2
      have hp1 : Tendsto (fun p : ℝ × ℝ => p.1) ((𝓝[≠] (0 : ℝ)) ×ˢ (𝓝[≠] (0 : ℝ))) (𝓝 0) :=
        (tendsto_fst (f := 𝓝[≠] (0 : ℝ)) (g := 𝓝[≠] (0 : ℝ))).mono_right nhdsWithin_le_nhds
      have hp2 : Tendsto (fun p : ℝ × ℝ => p.2) ((𝓝[≠] (0 : ℝ)) ×ˢ (𝓝[≠] (0 : ℝ))) (𝓝 0) :=
        (tendsto_snd (f := 𝓝[≠] (0 : ℝ)) (g := 𝓝[≠] (0 : ℝ))).mono_right nhdsWithin_le_nhds
      have harg0 : Tendsto (fun p : ℝ × ℝ => ((p.1 * p.2 : ℝ) : ℂ) * inner ℂ (z p.1) (z p.2))
          ((𝓝[≠] (0 : ℝ)) ×ˢ (𝓝[≠] (0 : ℝ))) (𝓝 0) := by
        have hmul := (Complex.continuous_ofReal.tendsto 0).comp
          (by simpa only [mul_zero] using hp1.mul hp2)
        simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul] using hmul.mul hzin
      have hφ_lim : Tendsto (fun p : ℝ × ℝ => φ (((p.1 * p.2 : ℝ) : ℂ) * inner ℂ (z p.1) (z p.2)))
          ((𝓝[≠] (0 : ℝ)) ×ˢ (𝓝[≠] (0 : ℝ))) (𝓝 1) := by
        have hφ0 : φ 0 = 1 := by simp [φ]
        rw [← hφ0]
        exact hφ_cont.tendsto.comp harg0
      have hsl1 : Tendsto (fun p : ℝ × ℝ => starRingEnd ℂ ((p.1⁻¹ : ℝ) • (a p.1 - a 0)))
          ((𝓝[≠] (0 : ℝ)) ×ˢ (𝓝[≠] (0 : ℝ))) (𝓝 (starRingEnd ℂ a')) :=
        (Complex.conjCLE.continuous.tendsto _).comp (ha_slope.comp tendsto_fst)
      have hsl2 : Tendsto (fun p : ℝ × ℝ => (p.2⁻¹ : ℝ) • (a p.2 - a 0))
          ((𝓝[≠] (0 : ℝ)) ×ˢ (𝓝[≠] (0 : ℝ))) (𝓝 a') :=
        ha_slope.comp tendsto_snd
      have hconj_a1 := (Complex.conjCLE.continuous.tendsto _).comp ha1
      exact tendsto_const_nhds.mul (((hconj_a1.mul ha2).mul (hzin.mul hφ_lim)).add (hsl1.mul hsl2))
    refine hF_lim.congr' ?_
    filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
    exact (hinner_d p.1 p.2 hp.1 hp.2).symm
  have hcauchy : Cauchy (Filter.map d (𝓝[≠] 0)) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.NeBot.map inferInstance d, fun ε hε => ?_⟩
    have hδ : 0 < ε ^ 2 / 4 := by positivity
    have hev := Metric.tendsto_nhds.mp hlim_prod (ε ^ 2 / 4) hδ
    rw [Filter.eventually_prod_iff] at hev
    obtain ⟨p₁, hp₁, p₂, hp₂, hpair⟩ := hev
    let s : Set ℝ := {x | p₁ x ∧ p₂ x}
    have hs : s ∈ 𝓝[≠] (0 : ℝ) := Filter.inter_mem hp₁ hp₂
    refine ⟨d '' s, Filter.image_mem_map hs, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [dist_eq_norm]
    have hxx : ‖inner ℂ (d x) (d x) - L‖ < ε ^ 2 / 4 := by
      simpa only [dist_eq_norm] using hpair hx.1 hx.2
    have hxy : ‖inner ℂ (d x) (d y) - L‖ < ε ^ 2 / 4 := by
      simpa only [dist_eq_norm] using hpair hx.1 hy.2
    have hyx : ‖inner ℂ (d y) (d x) - L‖ < ε ^ 2 / 4 := by
      simpa only [dist_eq_norm] using hpair hy.1 hx.2
    have hyy : ‖inner ℂ (d y) (d y) - L‖ < ε ^ 2 / 4 := by
      simpa only [dist_eq_norm] using hpair hy.1 hy.2
    have hre_le (z : ℂ) : z.re ≤ ‖z‖ := (le_abs_self z.re).trans (Complex.abs_re_le_norm z)
    have hre_neg_le (z : ℂ) : -z.re ≤ ‖z‖ := (neg_le_abs z.re).trans (Complex.abs_re_le_norm z)
    have hsq_eq : ‖d x - d y‖ ^ 2 =
        (inner ℂ (d x) (d x) - L).re - (inner ℂ (d x) (d y) - L).re -
          (inner ℂ (d y) (d x) - L).re + (inner ℂ (d y) (d y) - L).re := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right]
      change (inner ℂ (d x) (d x) - inner ℂ (d x) (d y) -
        (inner ℂ (d y) (d x) - inner ℂ (d y) (d y))).re = _
      simp only [Complex.sub_re]
      ring
    have hsq : ‖d x - d y‖ ^ 2 < ε ^ 2 := by
      rw [hsq_eq]
      linarith [hre_le (inner ℂ (d x) (d x) - L), hre_neg_le (inner ℂ (d x) (d y) - L),
        hre_neg_le (inner ℂ (d y) (d x) - L), hre_le (inner ℂ (d y) (d y) - L)]
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq
  obtain ⟨η, hη⟩ := CompleteSpace.complete hcauchy
  have hη' : Tendsto d (𝓝[≠] (0 : ℝ)) (𝓝 η) := hη
  refine ⟨η, hasDerivAt_iff_tendsto_slope_zero.mpr ?_⟩
  refine hη'.congr fun t => ?_
  simp only [d, γ, zero_add]

private theorem wedgeStandardModularData_sigma_weyl (m : ℝ) (hm : 0 < m)
    (h : SchwartzSpace4) (t : ℝ) :
    (wedgeStandardModularData m hm).sigma t (wedgeWeylUnitary m hm h) =
      ((segalUnitaryGroup
        (poincareOneParticle m hm ((0, xBoost (-2 * Real.pi * t)) : PoincareCover)
          (massShellRestriction m hm h))).U 1).toClm := by
  let g : PoincareCover := (0, xBoost (-2 * Real.pi * t))
  let g' : PoincareCover := (0, xBoost (2 * Real.pi * t))
  have hinv : g⁻¹ = g' := by
    have hmul : g * g' = 1 := by
      apply Prod.ext
      · change (0 : MinkowskiSpace) +
            lorentzAction (sl2c_to_lorentz (xBoost (-2 * Real.pi * t))) 0 = 0
        simp [lorentzAction]
      · change xBoost (-2 * Real.pi * t) * xBoost (2 * Real.pi * t) = 1
        rw [← xBoost_add, show -2 * Real.pi * t + 2 * Real.pi * t = 0 by ring, xBoost_zero]
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  have h1 := secondQuantizationEquiv_conj_segalUnitaryGroup (h := OneParticleSpace m hm)
    (poincareOneParticleEquiv m hm g) (massShellRestriction m hm h) 1
  change (wedgeStandardModularData m hm).sigma t (wedgeWeylUnitary m hm h) =
    ((segalUnitaryGroup (poincareOneParticleEquiv m hm g (massShellRestriction m hm h))).U 1).toClm
  rw [← h1]
  ext Ψ
  change (wedgeStandardModularData m hm).D.unitary t
      (wedgeWeylUnitary m hm h ((wedgeStandardModularData m hm).D.unitary (-t) Ψ)) =
    poincare m hm g (wedgeWeylUnitary m hm h (poincare m hm g⁻¹ Ψ))
  rw [bisognano_wichmann_modular_flow, bisognano_wichmann_modular_flow, hinv]
  have hneg : -2 * Real.pi * -t = 2 * Real.pi * t := by ring
  rw [hneg]

private theorem hasDerivAt_boost_weyl_shift (m : ℝ) (hm : 0 < m)
    (f h : SchwartzSpace4) :
    ∃ η : ScalarFockSpace m hm,
      HasDerivAt
        (fun t : ℝ => (wedgeStandardModularData m hm).sigma t (wedgeWeylUnitary m hm h)
          ((star (wedgeWeylUnitary m hm h)) (wedgeWeylState m hm f)))
        η 0 ∧
      (inner ℂ η (wedgeWeylState m hm f)).im =
        wedgeCoherentModularEnergy m hm f - wedgeCoherentModularEnergy m hm (f - h) := by
  let uf : OneParticleSpace m hm := massShellRestriction m hm f
  let uh : OneParticleSpace m hm := massShellRestriction m hm h
  let ubh : OneParticleSpace m hm := massShellRestriction m hm (boostDerivTestFn h)
  let bElem : ℝ → PoincareCover := fun σ => (0, xBoost σ)
  have hb0 : bElem 0 = (1 : PoincareCover) := Prod.ext rfl xBoost_zero
  let ut : ℝ → OneParticleSpace m hm := fun t =>
    poincareOneParticle m hm (bElem (-2 * Real.pi * t)) uh
  have hut0 : ut 0 = uh := by
    dsimp only [ut]
    rw [mul_zero, hb0, poincareOneParticle_one]
    rfl
  have hut_norm (t : ℝ) : ‖ut t‖ = ‖uh‖ :=
    (poincareOneParticle m hm (bElem (-2 * Real.pi * t))).norm_map uh
  have hut_deriv : HasDerivAt ut ((2 * Real.pi : ℝ) • ubh) 0 := by
    have h0 : HasDerivAt (fun σ : ℝ => poincareOneParticle m hm (bElem σ) uh) (-ubh) 0 :=
      hasDerivAt_poincareOneParticle_xBoost m hm h
    have hlin : HasDerivAt (fun t : ℝ => -2 * Real.pi * t) (-2 * Real.pi) 0 := by
      simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul (-2 * Real.pi)
    have h0' : HasDerivAt (fun σ : ℝ => poincareOneParticle m hm (bElem σ) uh)
        (-ubh) (-2 * Real.pi * 0) := by
      simpa only [mul_zero] using h0
    have hs := h0'.scomp 0 hlin
    refine hs.congr_deriv ?_
    simp only [smul_neg, neg_mul, neg_smul, neg_neg]
  let c : ℝ → ℂ := fun t =>
    Complex.exp
      ((-(‖uf‖ ^ 2 / 2) : ℝ) - ((‖uh‖ ^ 2 : ℝ) : ℂ) + inner ℂ uh uf - inner ℂ (ut t) uf +
        inner ℂ (ut t) uh)
  let w : ℝ → OneParticleSpace m hm := fun t => Complex.I • (uf - uh + ut t)
  have hγ_eq (t : ℝ) :
      (wedgeStandardModularData m hm).sigma t (wedgeWeylUnitary m hm h)
          ((star (wedgeWeylUnitary m hm h)) (wedgeWeylState m hm f)) =
        c t • expVec (w t) := by
    rw [wedgeStandardModularData_sigma_weyl, wedgeWeylState_eq_expVec]
    unfold wedgeWeylUnitary
    change ((segalUnitaryGroup (ut t)).U 1).toClm
        ((star ((segalUnitaryGroup uh).U 1).toClm)
          (Complex.exp ((-(‖uf‖ ^ 2 / 2) : ℝ)) • expVec (Complex.I • uf))) = _
    rw [map_smul, map_smul, segalUnitaryGroup_star, segalUnitaryGroup_expVec, map_smul,
      segalUnitaryGroup_expVec, smul_smul, smul_smul, ← Complex.exp_add, ← Complex.exp_add]
    have hvec : Complex.I • uf + (Complex.I * ((-1 : ℝ) : ℂ)) • uh +
        (Complex.I * ((1 : ℝ) : ℂ)) • ut t = w t := by
      dsimp only [w]
      push_cast
      module
    rw [hvec]
    congr 2
    rw [hut_norm t, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right]
    have h1 : Complex.I * ((-1 : ℝ) : ℂ) * (Complex.I * inner ℂ uh uf) = inner ℂ uh uf := by
      push_cast
      linear_combination -inner ℂ uh uf * Complex.I_sq
    have h2 : Complex.I * ((1 : ℝ) : ℂ) * (Complex.I * inner ℂ (ut t) uf) = -inner ℂ (ut t) uf := by
      push_cast
      linear_combination inner ℂ (ut t) uf * Complex.I_sq
    have h3 : Complex.I * ((1 : ℝ) : ℂ) * (Complex.I * ((-1 : ℝ) : ℂ) * inner ℂ (ut t) uh) =
        inner ℂ (ut t) uh := by
      push_cast
      linear_combination -inner ℂ (ut t) uh * Complex.I_sq
    rw [mul_add, h1, h2, h3]
    push_cast
    ring
  have hinner_conj_deriv (v : OneParticleSpace m hm) :
      HasDerivAt (fun t : ℝ => inner ℂ (ut t) v)
        (((2 * Real.pi : ℝ) : ℂ) * inner ℂ ubh v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => inner ℂ v (ut t))
        (inner ℂ v ((2 * Real.pi : ℝ) • ubh)) 0 :=
      ((innerSL ℂ v).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 hut_deriv
    have h2 := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 h1
    have h3 : HasDerivAt (fun t : ℝ => inner ℂ (ut t) v)
        ((starRingEnd ℂ) (inner ℂ v ((2 * Real.pi : ℝ) • ubh))) 0 :=
      h2.congr_of_eventuallyEq (Eventually.of_forall fun t => (inner_conj_symm _ _).symm)
    refine h3.congr_deriv ?_
    rw [← Complex.coe_smul (2 * Real.pi), inner_smul_right, map_mul, Complex.conj_ofReal,
      inner_conj_symm]
  have hc_deriv : ∃ c' : ℂ, HasDerivAt c c' 0 := by
    have hE : HasDerivAt
        (fun t : ℝ => ((-(‖uf‖ ^ 2 / 2) : ℝ) - ((‖uh‖ ^ 2 : ℝ) : ℂ) + inner ℂ uh uf) -
          inner ℂ (ut t) uf + inner ℂ (ut t) uh)
        (0 - ((2 * Real.pi : ℝ) : ℂ) * inner ℂ ubh uf + ((2 * Real.pi : ℝ) : ℂ) * inner ℂ ubh uh)
        0 :=
      ((hasDerivAt_const 0 _).sub (hinner_conj_deriv uf)).add (hinner_conj_deriv uh)
    exact ⟨_, hE.cexp⟩
  have hw_deriv : HasDerivAt w (Complex.I • ((2 * Real.pi : ℝ) • ubh)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => uf - uh + ut t) ((2 * Real.pi : ℝ) • ubh) 0 := by
      have h := (hasDerivAt_const 0 (uf - uh)).add hut_deriv
      rw [zero_add] at h
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    exact ((Complex.I • ContinuousLinearMap.id ℂ (OneParticleSpace m hm)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 h1
  obtain ⟨c', hc'⟩ := hc_deriv
  obtain ⟨η0, hη0⟩ := exists_hasDerivAt_smul_expVec hc' hw_deriv
  let η : ScalarFockSpace m hm := η0
  have hη : HasDerivAt (fun t : ℝ => (c t • expVec (w t) : ScalarFockSpace m hm)) η 0 := hη0
  have hη' : HasDerivAt
      (fun t : ℝ => (wedgeStandardModularData m hm).sigma t (wedgeWeylUnitary m hm h)
        ((star (wedgeWeylUnitary m hm h)) (wedgeWeylState m hm f))) η 0 :=
    hη.congr_of_eventuallyEq (Eventually.of_forall hγ_eq)
  refine ⟨η, hη', ?_⟩
  let E : ℝ → ℂ := fun t =>
    (-(‖uh‖ ^ 2 : ℝ) : ℂ) + inner ℂ uh (ut t) +
      ((2 * (inner ℂ uf uh).im : ℝ) : ℂ) * Complex.I -
      ((2 * (inner ℂ uf (ut t)).im : ℝ) : ℂ) * Complex.I
  have hinner_val (t : ℝ) :
      inner ℂ (c t • expVec (w t)) (wedgeWeylState m hm f) = Complex.exp (E t) := by
    rw [wedgeWeylState_eq_expVec, inner_smul_left, inner_smul_right, inner_expVec]
    dsimp only [c, w, E]
    rw [inner_smul_left, inner_smul_right, Complex.conj_I, neg_mul, ← mul_assoc Complex.I Complex.I,
      Complex.I_mul_I, neg_mul, one_mul, neg_neg, ← Complex.exp_conj, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    rw [inner_add_left, inner_sub_left, inner_self_eq_norm_sq_to_K, map_add, map_sub, map_add,
      map_sub, Complex.conj_ofReal, Complex.conj_ofReal, inner_conj_symm, inner_conj_symm,
      inner_conj_symm]
    have hdiff (a b : OneParticleSpace m hm) :
        inner ℂ a b - inner ℂ b a = ((2 * (inner ℂ a b).im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · have hre : (inner ℂ b a).re = (inner ℂ a b).re := inner_re_symm (𝕜 := ℂ) b a
        rw [Complex.sub_re, hre, sub_self]
        simp
      · rw [Complex.sub_im, ← inner_conj_symm (𝕜 := ℂ) a b, Complex.conj_im]
        simp
        ring
    have hd1 := hdiff uf uh
    have hd2 := hdiff uf (ut t)
    push_cast at hd1 hd2 ⊢
    linear_combination hd1 - hd2
  have hE0 : E 0 = 0 := by
    dsimp only [E]
    rw [hut0, inner_self_eq_norm_sq_to_K]
    change (-(‖uh‖ ^ 2 : ℝ) : ℂ) + (‖uh‖ : ℂ) ^ 2 +
      ((2 * (inner ℂ uf uh).im : ℝ) : ℂ) * Complex.I -
      ((2 * (inner ℂ uf uh).im : ℝ) : ℂ) * Complex.I = 0
    push_cast
    ring
  have hE_deriv : HasDerivAt E
      (((2 * Real.pi : ℝ) : ℂ) * inner ℂ uh ubh -
        ((4 * Real.pi * (inner ℂ uf ubh).im : ℝ) : ℂ) * Complex.I) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => inner ℂ uh (ut t))
        (inner ℂ uh ((2 * Real.pi : ℝ) • ubh)) 0 :=
      ((innerSL ℂ uh).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 hut_deriv
    have h2 : HasDerivAt (fun t : ℝ => inner ℂ uf (ut t))
        (inner ℂ uf ((2 * Real.pi : ℝ) • ubh)) 0 :=
      ((innerSL ℂ uf).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 hut_deriv
    have h2im : HasDerivAt (fun t : ℝ => (inner ℂ uf (ut t)).im)
        ((inner ℂ uf ((2 * Real.pi : ℝ) • ubh)).im) 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h2
    have h2c : HasDerivAt (fun t : ℝ => ((2 * (inner ℂ uf (ut t)).im : ℝ) : ℂ) * Complex.I)
        (((2 * (inner ℂ uf ((2 * Real.pi : ℝ) • ubh)).im : ℝ) : ℂ) * Complex.I) 0 :=
      ((h2im.const_mul 2).ofReal_comp).mul_const Complex.I
    have hsum := (((hasDerivAt_const 0 ((-(‖uh‖ ^ 2 : ℝ) : ℂ))).add h1).add
      (hasDerivAt_const 0 (((2 * (inner ℂ uf uh).im : ℝ) : ℂ) * Complex.I))).sub h2c
    refine hsum.congr_deriv ?_
    rw [← Complex.coe_smul (2 * Real.pi), inner_smul_right, inner_smul_right,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    push_cast
    ring
  have hexp_deriv : HasDerivAt (fun t : ℝ => Complex.exp (E t))
      (((2 * Real.pi : ℝ) : ℂ) * inner ℂ uh ubh -
        ((4 * Real.pi * (inner ℂ uf ubh).im : ℝ) : ℂ) * Complex.I) 0 := by
    simpa only [hE0, Complex.exp_zero, one_mul] using hE_deriv.cexp
  have hinner_deriv : HasDerivAt
      (fun t : ℝ => inner ℂ (c t • expVec (w t)) (wedgeWeylState m hm f))
      (inner ℂ η (wedgeWeylState m hm f)) 0 := by
    have hd_in := hη.inner ℂ (hasDerivAt_const (0 : ℝ) (wedgeWeylState m hm f))
    refine hd_in.congr_deriv ?_
    exact (congrArg (· + inner ℂ η (wedgeWeylState m hm f))
      (inner_zero_right (𝕜 := ℂ) (c 0 • expVec (w 0) : BoseFockSpace (OneParticleSpace m hm)))).trans
      (zero_add _)
  have hval_eq := hinner_deriv.unique (hexp_deriv.congr_of_eventuallyEq
    (Eventually.of_forall fun t => hinner_val t))
  have hskew : (inner ℂ uh (massShellRestriction m hm (boostDerivTestFn f))).im =
      (inner ℂ uf ubh).im := by
    let U1 : ℝ → OneParticleSpace m hm →ₗᵢ[ℂ] OneParticleSpace m hm :=
      fun σ => poincareOneParticle m hm (bElem σ)
    have hU1_0 (x : OneParticleSpace m hm) : U1 0 x = x := by
      dsimp only [U1]
      rw [hb0, poincareOneParticle_one]; rfl
    have hd_f : HasDerivAt (fun σ : ℝ => U1 σ uf)
        (-(massShellRestriction m hm (boostDerivTestFn f))) 0 :=
      hasDerivAt_poincareOneParticle_xBoost m hm f
    have hd_h : HasDerivAt (fun σ : ℝ => U1 σ uh) (-ubh) 0 :=
      hasDerivAt_poincareOneParticle_xBoost m hm h
    have hconst : HasDerivAt (fun σ : ℝ => inner ℂ (U1 σ uh) (U1 σ uf)) 0 0 := by
      have hfun : (fun σ : ℝ => inner ℂ (U1 σ uh) (U1 σ uf)) = fun _ => inner ℂ uh uf :=
        funext fun σ => (U1 σ).inner_map_map uh uf
      rw [hfun]
      exact hasDerivAt_const 0 _
    have hprod := hd_h.inner ℂ hd_f
    rw [hU1_0, hU1_0] at hprod
    have h0 := hprod.unique hconst
    rw [inner_neg_right, inner_neg_left] at h0
    have h1 : inner ℂ uh (massShellRestriction m hm (boostDerivTestFn f)) =
        -(inner ℂ ubh uf) := by
      linear_combination -h0
    have h2 : (inner ℂ ubh uf).im = -(inner ℂ uf ubh).im := by
      rw [← inner_conj_symm (𝕜 := ℂ) ubh uf, Complex.conj_im]
    rw [h1, Complex.neg_im, h2, neg_neg]
  have him := congrArg Complex.im hval_eq
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, add_zero, mul_one, mul_zero] at him
  unfold wedgeCoherentModularEnergy
  rw [map_sub, massShellRestriction_sub, massShellRestriction_sub,
    inner_sub_left, inner_sub_right, inner_sub_right, Complex.sub_im, Complex.sub_im,
    Complex.sub_im]
  dsimp only [uf, uh, ubh] at him hskew
  rw [him, hskew]
  ring

end RouteBModularEngine

section RelativeEntropyContinuityLocal

private abbrev HP4 (H : Type*) :=
  PhysProof.ModularTheory.BoundedRecovery.HilbertPair
    (PhysProof.ModularTheory.BoundedRecovery.HilbertPair H)

private def hp4Mk {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x₁₁ x₁₂ x₂₁ x₂₂ : H) : HP4 H :=
  PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair
    (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair x₁₁ x₁₂)
    (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair x₂₁ x₂₂)

private def hp4P11 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] : HP4 H →L[ℂ] H :=
  (WithLp.fstL 2 ℂ H H).comp (WithLp.fstL 2 ℂ _ _)

private def hp4P12 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] : HP4 H →L[ℂ] H :=
  (WithLp.sndL 2 ℂ H H).comp (WithLp.fstL 2 ℂ _ _)

private def hp4P21 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] : HP4 H →L[ℂ] H :=
  (WithLp.fstL 2 ℂ H H).comp (WithLp.sndL 2 ℂ _ _)

private def hp4P22 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] : HP4 H →L[ℂ] H :=
  (WithLp.sndL 2 ℂ H H).comp (WithLp.sndL 2 ℂ _ _)

private def hp4I11 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] : H →L[ℂ] HP4 H :=
  PhysProof.ModularTheory.BoundedRecovery.HilbertPair.inl.comp
    PhysProof.ModularTheory.BoundedRecovery.HilbertPair.inl

private def hp4I12 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] : H →L[ℂ] HP4 H :=
  PhysProof.ModularTheory.BoundedRecovery.HilbertPair.inl.comp
    PhysProof.ModularTheory.BoundedRecovery.HilbertPair.inr

private def hp4I21 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] : H →L[ℂ] HP4 H :=
  PhysProof.ModularTheory.BoundedRecovery.HilbertPair.inr.comp
    PhysProof.ModularTheory.BoundedRecovery.HilbertPair.inl

private def hp4I22 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] : H →L[ℂ] HP4 H :=
  PhysProof.ModularTheory.BoundedRecovery.HilbertPair.inr.comp
    PhysProof.ModularTheory.BoundedRecovery.HilbertPair.inr

private theorem hp4P11_mk {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x₁₁ x₁₂ x₂₁ x₂₂ : H) : hp4P11 (hp4Mk x₁₁ x₁₂ x₂₁ x₂₂) = x₁₁ := rfl

private theorem hp4P12_mk {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x₁₁ x₁₂ x₂₁ x₂₂ : H) : hp4P12 (hp4Mk x₁₁ x₁₂ x₂₁ x₂₂) = x₁₂ := rfl

private theorem hp4P21_mk {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x₁₁ x₁₂ x₂₁ x₂₂ : H) : hp4P21 (hp4Mk x₁₁ x₁₂ x₂₁ x₂₂) = x₂₁ := rfl

private theorem hp4P22_mk {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x₁₁ x₁₂ x₂₁ x₂₂ : H) : hp4P22 (hp4Mk x₁₁ x₁₂ x₂₁ x₂₂) = x₂₂ := rfl

private theorem hp4I11_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : H) : hp4I11 x = hp4Mk x 0 0 0 := rfl

private theorem hp4I12_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : H) : hp4I12 x = hp4Mk 0 x 0 0 := rfl

private theorem hp4I21_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : H) : hp4I21 x = hp4Mk 0 0 x 0 := rfl

private theorem hp4I22_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : H) : hp4I22 x = hp4Mk 0 0 0 x := rfl

private theorem hp4Mk_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ : H) :
    hp4Mk a₁₁ a₁₂ a₂₁ a₂₂ + hp4Mk b₁₁ b₁₂ b₂₁ b₂₂ =
      hp4Mk (a₁₁ + b₁₁) (a₁₂ + b₁₂) (a₂₁ + b₂₁) (a₂₂ + b₂₂) := rfl

private theorem hp4Mk_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ : H) :
    hp4Mk a₁₁ a₁₂ a₂₁ a₂₂ - hp4Mk b₁₁ b₁₂ b₂₁ b₂₂ =
      hp4Mk (a₁₁ - b₁₁) (a₁₂ - b₁₂) (a₂₁ - b₂₁) (a₂₂ - b₂₂) := rfl

private theorem hp4Mk_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (c : ℂ) (x₁₁ x₁₂ x₂₁ x₂₂ : H) :
    c • hp4Mk x₁₁ x₁₂ x₂₁ x₂₂ = hp4Mk (c • x₁₁) (c • x₁₂) (c • x₂₁) (c • x₂₂) := rfl

private theorem hp4Mk_ext {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (W : HP4 H) :
    W = hp4Mk (hp4P11 W) (hp4P12 W) (hp4P21 W) (hp4P22 W) := by
  rcases W with ⟨⟨x₁₁, x₁₂⟩, ⟨x₂₁, x₂₂⟩⟩
  rfl

private theorem hp4Mk_eq_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ : H} :
    hp4Mk a₁₁ a₁₂ a₂₁ a₂₂ = hp4Mk b₁₁ b₁₂ b₂₁ b₂₂ ↔
      a₁₁ = b₁₁ ∧ a₁₂ = b₁₂ ∧ a₂₁ = b₂₁ ∧ a₂₂ = b₂₂ := by
  constructor
  · intro h
    exact ⟨congrArg hp4P11 h, congrArg hp4P12 h, congrArg hp4P21 h, congrArg hp4P22 h⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

private theorem hp4_inner_mk {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x₁₁ x₁₂ x₂₁ x₂₂ y₁₁ y₁₂ y₂₁ y₂₂ : H) :
    inner ℂ (hp4Mk x₁₁ x₁₂ x₂₁ x₂₂) (hp4Mk y₁₁ y₁₂ y₂₁ y₂₂) =
      inner ℂ x₁₁ y₁₁ + inner ℂ x₁₂ y₁₂ + (inner ℂ x₂₁ y₂₁ + inner ℂ x₂₂ y₂₂) := by
  unfold hp4Mk
  rw [PhysProof.ModularTheory.BoundedRecovery.HilbertPair.inner_pair,
    PhysProof.ModularTheory.BoundedRecovery.HilbertPair.inner_pair,
    PhysProof.ModularTheory.BoundedRecovery.HilbertPair.inner_pair]

private theorem hp4_norm_mk_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x₁₁ x₁₂ x₂₁ x₂₂ : H) :
    ‖hp4Mk x₁₁ x₁₂ x₂₁ x₂₂‖ ≤ ‖x₁₁‖ + ‖x₁₂‖ + (‖x₂₁‖ + ‖x₂₂‖) := by
  unfold hp4Mk
  have h0 := PhysProof.ModularTheory.BoundedRecovery.HilbertPair.norm_pair_le
    (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair x₁₁ x₁₂)
    (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair x₂₁ x₂₂)
  have h1 := PhysProof.ModularTheory.BoundedRecovery.HilbertPair.norm_pair_le x₁₁ x₁₂
  have h2 := PhysProof.ModularTheory.BoundedRecovery.HilbertPair.norm_pair_le x₂₁ x₂₂
  linarith

private def hp4MatL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a₁₁ a₁₂ a₂₁ a₂₂ : H →L[ℂ] H) : HP4 H →L[ℂ] HP4 H :=
  hp4I11.comp (a₁₁.comp hp4P11 + a₁₂.comp hp4P21) +
    hp4I12.comp (a₁₁.comp hp4P12 + a₁₂.comp hp4P22) +
    hp4I21.comp (a₂₁.comp hp4P11 + a₂₂.comp hp4P21) +
    hp4I22.comp (a₂₁.comp hp4P12 + a₂₂.comp hp4P22)

private theorem hp4MatL_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a₁₁ a₁₂ a₂₁ a₂₂ : H →L[ℂ] H) (x₁₁ x₁₂ x₂₁ x₂₂ : H) :
    hp4MatL a₁₁ a₁₂ a₂₁ a₂₂ (hp4Mk x₁₁ x₁₂ x₂₁ x₂₂) =
      hp4Mk (a₁₁ x₁₁ + a₁₂ x₂₁) (a₁₁ x₁₂ + a₁₂ x₂₂)
        (a₂₁ x₁₁ + a₂₂ x₂₁) (a₂₁ x₁₂ + a₂₂ x₂₂) := by
  simp only [hp4MatL, _root_.add_apply, ContinuousLinearMap.comp_apply,
    hp4P11_mk, hp4P12_mk, hp4P21_mk, hp4P22_mk,
    hp4I11_apply, hp4I12_apply, hp4I21_apply, hp4I22_apply,
    hp4Mk_add, add_zero, zero_add]

private theorem hp4MatL_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ : H →L[ℂ] H) :
    hp4MatL a₁₁ a₁₂ a₂₁ a₂₂ * hp4MatL b₁₁ b₁₂ b₂₁ b₂₂ =
      hp4MatL (a₁₁ * b₁₁ + a₁₂ * b₂₁) (a₁₁ * b₁₂ + a₁₂ * b₂₂)
        (a₂₁ * b₁₁ + a₂₂ * b₂₁) (a₂₁ * b₁₂ + a₂₂ * b₂₂) := by
  ext1 W
  rw [hp4Mk_ext W]
  change hp4MatL a₁₁ a₁₂ a₂₁ a₂₂ (hp4MatL b₁₁ b₁₂ b₂₁ b₂₂ (hp4Mk _ _ _ _)) = _
  rw [hp4MatL_apply, hp4MatL_apply, hp4MatL_apply, hp4Mk_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [map_add, _root_.add_apply, _root_.mul_apply_eq_comp]
      abel

private theorem hp4MatL_star {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (a₁₁ a₁₂ a₂₁ a₂₂ : H →L[ℂ] H) :
    star (hp4MatL a₁₁ a₁₂ a₂₁ a₂₂) =
      hp4MatL (star a₁₁) (star a₂₁) (star a₁₂) (star a₂₂) := by
  ext1 W
  apply ext_inner_left ℂ
  intro V
  rw [hp4Mk_ext W, hp4Mk_ext V, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, hp4MatL_apply, hp4MatL_apply,
    hp4_inner_mk, hp4_inner_mk]
  simp only [inner_add_left, inner_add_right, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  ring

private def hp4LeftMatVN {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) : VonNeumannAlgebra (HP4 H) where
  carrier := {T | ∃ a₁₁ a₁₂ a₂₁ a₂₂ : H →L[ℂ] H,
    a₁₁ ∈ M ∧ a₁₂ ∈ M ∧ a₂₁ ∈ M ∧ a₂₂ ∈ M ∧ T = hp4MatL a₁₁ a₁₂ a₂₁ a₂₂}
  mul_mem' := by
    rintro _ _ ⟨a₁₁, a₁₂, a₂₁, a₂₂, ha11, ha12, ha21, ha22, rfl⟩
      ⟨b₁₁, b₁₂, b₂₁, b₂₂, hb11, hb12, hb21, hb22, rfl⟩
    refine ⟨a₁₁ * b₁₁ + a₁₂ * b₂₁, a₁₁ * b₁₂ + a₁₂ * b₂₂,
      a₂₁ * b₁₁ + a₂₂ * b₂₁, a₂₁ * b₁₂ + a₂₂ * b₂₂,
      add_mem (mul_mem ha11 hb11) (mul_mem ha12 hb21),
      add_mem (mul_mem ha11 hb12) (mul_mem ha12 hb22),
      add_mem (mul_mem ha21 hb11) (mul_mem ha22 hb21),
      add_mem (mul_mem ha21 hb12) (mul_mem ha22 hb22), hp4MatL_mul _ _ _ _ _ _ _ _⟩
  one_mem' := by
    refine ⟨1, 0, 0, 1, one_mem M, zero_mem M, zero_mem M, one_mem M, ?_⟩
    ext1 W
    rw [hp4Mk_ext W]
    change hp4Mk _ _ _ _ = hp4MatL 1 0 0 1 (hp4Mk _ _ _ _)
    rw [hp4MatL_apply, hp4Mk_eq_iff]
    simp
  add_mem' := by
    rintro _ _ ⟨a₁₁, a₁₂, a₂₁, a₂₂, ha11, ha12, ha21, ha22, rfl⟩
      ⟨b₁₁, b₁₂, b₂₁, b₂₂, hb11, hb12, hb21, hb22, rfl⟩
    refine ⟨a₁₁ + b₁₁, a₁₂ + b₁₂, a₂₁ + b₂₁, a₂₂ + b₂₂,
      add_mem ha11 hb11, add_mem ha12 hb12, add_mem ha21 hb21, add_mem ha22 hb22, ?_⟩
    ext1 W
    rw [hp4Mk_ext W]
    change hp4MatL a₁₁ a₁₂ a₂₁ a₂₂ (hp4Mk _ _ _ _) +
      hp4MatL b₁₁ b₁₂ b₂₁ b₂₂ (hp4Mk _ _ _ _) = _
    rw [hp4MatL_apply, hp4MatL_apply, hp4MatL_apply, hp4Mk_add, hp4Mk_eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [_root_.add_apply] <;> abel
  zero_mem' := by
    refine ⟨0, 0, 0, 0, zero_mem M, zero_mem M, zero_mem M, zero_mem M, ?_⟩
    ext1 W
    rw [hp4Mk_ext W]
    change (0 : HP4 H) = hp4MatL 0 0 0 0 (hp4Mk _ _ _ _)
    rw [hp4MatL_apply]
    change hp4Mk 0 0 0 0 = _
    rw [hp4Mk_eq_iff]
    simp
  algebraMap_mem' c := by
    refine ⟨c • 1, 0, 0, c • 1,
      M.toStarSubalgebra.smul_mem (one_mem M) c, zero_mem M, zero_mem M,
      M.toStarSubalgebra.smul_mem (one_mem M) c, ?_⟩
    ext1 W
    rw [hp4Mk_ext W, Algebra.algebraMap_eq_smul_one, _root_.smul_apply, _root_.one_apply_eq_self]
    change c • hp4Mk _ _ _ _ = hp4MatL (c • 1) 0 0 (c • 1) (hp4Mk _ _ _ _)
    rw [hp4MatL_apply, hp4Mk_smul, hp4Mk_eq_iff]
    simp
  star_mem' := by
    rintro _ ⟨a₁₁, a₁₂, a₂₁, a₂₂, ha11, ha12, ha21, ha22, rfl⟩
    exact ⟨star a₁₁, star a₂₁, star a₁₂, star a₂₂,
      star_mem ha11, star_mem ha21, star_mem ha12, star_mem ha22,
      hp4MatL_star _ _ _ _⟩
  centralizer_centralizer' := by
    let Sset : Set (HP4 H →L[ℂ] HP4 H) := {T | ∃ a₁₁ a₁₂ a₂₁ a₂₂ : H →L[ℂ] H,
      a₁₁ ∈ M ∧ a₁₂ ∈ M ∧ a₂₁ ∈ M ∧ a₂₂ ∈ M ∧ T = hp4MatL a₁₁ a₁₂ a₂₁ a₂₂}
    apply Set.Subset.antisymm _ Set.subset_centralizer_centralizer
    intro T hT
    let rP1 : HP4 H →L[ℂ] HP4 H :=
      (hp4I11 (H := H)).comp hp4P11 + (hp4I21 (H := H)).comp hp4P21
    let rSwap : HP4 H →L[ℂ] HP4 H :=
      (hp4I11 (H := H)).comp hp4P12 + (hp4I12 (H := H)).comp hp4P11 +
        (hp4I21 (H := H)).comp hp4P22 + (hp4I22 (H := H)).comp hp4P21
    let rDiag : (H →L[ℂ] H) → (HP4 H →L[ℂ] HP4 H) := fun c =>
      (hp4I11 (H := H)).comp (c.comp hp4P11) + (hp4I12 (H := H)).comp (c.comp hp4P12) +
        (hp4I21 (H := H)).comp (c.comp hp4P21) + (hp4I22 (H := H)).comp (c.comp hp4P22)
    have hrP1_apply (x₁₁ x₁₂ x₂₁ x₂₂ : H) :
        rP1 (hp4Mk x₁₁ x₁₂ x₂₁ x₂₂) = hp4Mk x₁₁ 0 x₂₁ 0 := by
      simp only [rP1, _root_.add_apply, ContinuousLinearMap.comp_apply,
        hp4P11_mk, hp4P21_mk, hp4I11_apply, hp4I21_apply, hp4Mk_add, add_zero, zero_add]
    have hrSwap_apply (x₁₁ x₁₂ x₂₁ x₂₂ : H) :
        rSwap (hp4Mk x₁₁ x₁₂ x₂₁ x₂₂) = hp4Mk x₁₂ x₁₁ x₂₂ x₂₁ := by
      simp only [rSwap, _root_.add_apply, ContinuousLinearMap.comp_apply,
        hp4P11_mk, hp4P12_mk, hp4P21_mk, hp4P22_mk,
        hp4I11_apply, hp4I12_apply, hp4I21_apply, hp4I22_apply, hp4Mk_add, add_zero, zero_add]
    have hrDiag_apply (c : H →L[ℂ] H) (x₁₁ x₁₂ x₂₁ x₂₂ : H) :
        rDiag c (hp4Mk x₁₁ x₁₂ x₂₁ x₂₂) = hp4Mk (c x₁₁) (c x₁₂) (c x₂₁) (c x₂₂) := by
      simp only [rDiag, _root_.add_apply, ContinuousLinearMap.comp_apply,
        hp4P11_mk, hp4P12_mk, hp4P21_mk, hp4P22_mk,
        hp4I11_apply, hp4I12_apply, hp4I21_apply, hp4I22_apply, hp4Mk_add, add_zero, zero_add]
    have hrP1_cent : rP1 ∈ Set.centralizer Sset := by
      rintro _ ⟨a₁₁, a₁₂, a₂₁, a₂₂, _, _, _, _, rfl⟩
      ext1 W
      rw [hp4Mk_ext W]
      change hp4MatL a₁₁ a₁₂ a₂₁ a₂₂ (rP1 (hp4Mk _ _ _ _)) =
        rP1 (hp4MatL a₁₁ a₁₂ a₂₁ a₂₂ (hp4Mk _ _ _ _))
      rw [hrP1_apply, hp4MatL_apply, hp4MatL_apply, hrP1_apply, hp4Mk_eq_iff]
      simp
    have hrSwap_cent : rSwap ∈ Set.centralizer Sset := by
      rintro _ ⟨a₁₁, a₁₂, a₂₁, a₂₂, _, _, _, _, rfl⟩
      ext1 W
      rw [hp4Mk_ext W]
      change hp4MatL a₁₁ a₁₂ a₂₁ a₂₂ (rSwap (hp4Mk _ _ _ _)) =
        rSwap (hp4MatL a₁₁ a₁₂ a₂₁ a₂₂ (hp4Mk _ _ _ _))
      rw [hrSwap_apply, hp4MatL_apply, hp4MatL_apply, hrSwap_apply]
    have hrDiag_cent (c : H →L[ℂ] H) (hc : c ∈ M.commutant) :
        rDiag c ∈ Set.centralizer Sset := by
      rintro _ ⟨a₁₁, a₁₂, a₂₁, a₂₂, ha11, ha12, ha21, ha22, rfl⟩
      have h11 := VonNeumannAlgebra.mem_commutant_iff.mp hc a₁₁ ha11
      have h12 := VonNeumannAlgebra.mem_commutant_iff.mp hc a₁₂ ha12
      have h21 := VonNeumannAlgebra.mem_commutant_iff.mp hc a₂₁ ha21
      have h22 := VonNeumannAlgebra.mem_commutant_iff.mp hc a₂₂ ha22
      ext1 W
      rw [hp4Mk_ext W]
      change hp4MatL a₁₁ a₁₂ a₂₁ a₂₂ (rDiag c (hp4Mk _ _ _ _)) =
        rDiag c (hp4MatL a₁₁ a₁₂ a₂₁ a₂₂ (hp4Mk _ _ _ _))
      rw [hrDiag_apply, hp4MatL_apply, hp4MatL_apply, hrDiag_apply, hp4Mk_eq_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [map_add]; exact congrArg₂ (· + ·) (congrArg (fun C : H →L[ℂ] H => C _) h11)
          (congrArg (fun C : H →L[ℂ] H => C _) h12)
      · rw [map_add]; exact congrArg₂ (· + ·) (congrArg (fun C : H →L[ℂ] H => C _) h11)
          (congrArg (fun C : H →L[ℂ] H => C _) h12)
      · rw [map_add]; exact congrArg₂ (· + ·) (congrArg (fun C : H →L[ℂ] H => C _) h21)
          (congrArg (fun C : H →L[ℂ] H => C _) h22)
      · rw [map_add]; exact congrArg₂ (· + ·) (congrArg (fun C : H →L[ℂ] H => C _) h21)
          (congrArg (fun C : H →L[ℂ] H => C _) h22)
    have hT_rP1 : rP1 * T = T * rP1 := hT rP1 hrP1_cent
    have hT_rSwap : rSwap * T = T * rSwap := hT rSwap hrSwap_cent
    let t₁₁ : H →L[ℂ] H := hp4P11.comp (T.comp hp4I11)
    let t₁₂ : H →L[ℂ] H := hp4P11.comp (T.comp hp4I21)
    let t₂₁ : H →L[ℂ] H := hp4P21.comp (T.comp hp4I11)
    let t₂₂ : H →L[ℂ] H := hp4P21.comp (T.comp hp4I21)
    have hT_col1 (x y : H) :
        T (hp4Mk x 0 y 0) = hp4Mk (t₁₁ x + t₁₂ y) 0 (t₂₁ x + t₂₂ y) 0 := by
      have hfix : rP1 (T (hp4Mk x 0 y 0)) = T (hp4Mk x 0 y 0) := by
        have h1 := congrArg (fun C : HP4 H →L[ℂ] HP4 H => C (hp4Mk x 0 y 0)) hT_rP1
        change rP1 (T (hp4Mk x 0 y 0)) = T (rP1 (hp4Mk x 0 y 0)) at h1
        rwa [hrP1_apply] at h1
      have hdec : hp4Mk x 0 y 0 = hp4I11 x + hp4I21 y := by
        simp only [hp4I11_apply, hp4I21_apply, hp4Mk_add, add_zero, zero_add]
      rw [hp4Mk_ext (T (hp4Mk x 0 y 0))] at hfix ⊢
      rw [hrP1_apply, hp4Mk_eq_iff] at hfix
      rw [hp4Mk_eq_iff]
      refine ⟨?_, hfix.2.1.symm, ?_, hfix.2.2.2.symm⟩
      · rw [hdec, map_add, map_add]; rfl
      · rw [hdec, map_add, map_add]; rfl
    have hT_col2 (x y : H) :
        T (hp4Mk 0 x 0 y) = hp4Mk 0 (t₁₁ x + t₁₂ y) 0 (t₂₁ x + t₂₂ y) := by
      have h1 := congrArg (fun C : HP4 H →L[ℂ] HP4 H => C (hp4Mk x 0 y 0)) hT_rSwap
      change rSwap (T (hp4Mk x 0 y 0)) = T (rSwap (hp4Mk x 0 y 0)) at h1
      rw [hT_col1, hrSwap_apply, hrSwap_apply] at h1
      exact h1.symm
    have hT_eq : T = hp4MatL t₁₁ t₁₂ t₂₁ t₂₂ := by
      ext1 W
      rw [hp4Mk_ext W]
      have hsplit : hp4Mk (hp4P11 W) (hp4P12 W) (hp4P21 W) (hp4P22 W) =
          hp4Mk (hp4P11 W) 0 (hp4P21 W) 0 + hp4Mk 0 (hp4P12 W) 0 (hp4P22 W) := by
        simp only [hp4Mk_add, add_zero, zero_add]
      rw [hsplit, map_add, hT_col1, hT_col2, ← hsplit, hp4MatL_apply, hp4Mk_add]
      simp only [add_zero, zero_add]
    have ht_mem (c : H →L[ℂ] H) (hc : c ∈ M.commutant) :
        c * t₁₁ = t₁₁ * c ∧ c * t₁₂ = t₁₂ * c ∧ c * t₂₁ = t₂₁ * c ∧ c * t₂₂ = t₂₂ * c := by
      have hTc : rDiag c * T = T * rDiag c := hT (rDiag c) (hrDiag_cent c hc)
      refine ⟨?_, ?_, ?_, ?_⟩
      · ext1 x
        have h := congrArg (fun C : HP4 H →L[ℂ] HP4 H => hp4P11 (C (hp4Mk x 0 0 0))) hTc
        change hp4P11 (rDiag c (T (hp4Mk x 0 0 0))) = hp4P11 (T (rDiag c (hp4Mk x 0 0 0))) at h
        rw [hrDiag_apply, map_zero, hT_col1, hT_col1, hrDiag_apply] at h
        simp only [hp4P11_mk, map_zero, add_zero] at h
        exact h
      · ext1 y
        have h := congrArg (fun C : HP4 H →L[ℂ] HP4 H => hp4P11 (C (hp4Mk 0 0 y 0))) hTc
        change hp4P11 (rDiag c (T (hp4Mk 0 0 y 0))) = hp4P11 (T (rDiag c (hp4Mk 0 0 y 0))) at h
        rw [hrDiag_apply, map_zero, hT_col1, hT_col1, hrDiag_apply] at h
        simp only [hp4P11_mk, map_zero, zero_add] at h
        exact h
      · ext1 x
        have h := congrArg (fun C : HP4 H →L[ℂ] HP4 H => hp4P21 (C (hp4Mk x 0 0 0))) hTc
        change hp4P21 (rDiag c (T (hp4Mk x 0 0 0))) = hp4P21 (T (rDiag c (hp4Mk x 0 0 0))) at h
        rw [hrDiag_apply, map_zero, hT_col1, hT_col1, hrDiag_apply] at h
        simp only [hp4P21_mk, map_zero, add_zero] at h
        exact h
      · ext1 y
        have h := congrArg (fun C : HP4 H →L[ℂ] HP4 H => hp4P21 (C (hp4Mk 0 0 y 0))) hTc
        change hp4P21 (rDiag c (T (hp4Mk 0 0 y 0))) = hp4P21 (T (rDiag c (hp4Mk 0 0 y 0))) at h
        rw [hrDiag_apply, map_zero, hT_col1, hT_col1, hrDiag_apply] at h
        simp only [hp4P21_mk, map_zero, zero_add] at h
        exact h
    have hmem_of_comm (t : H →L[ℂ] H)
        (hcomm : ∀ c : H →L[ℂ] H, c ∈ M.commutant → c * t = t * c) : t ∈ M := by
      change t ∈ (M : Set (H →L[ℂ] H))
      rw [← M.centralizer_centralizer]
      intro c hc
      exact hcomm c (VonNeumannAlgebra.mem_commutant_iff.mpr hc)
    exact ⟨t₁₁, t₁₂, t₂₁, t₂₂,
      hmem_of_comm t₁₁ fun c hc => (ht_mem c hc).1,
      hmem_of_comm t₁₂ fun c hc => (ht_mem c hc).2.1,
      hmem_of_comm t₂₁ fun c hc => (ht_mem c hc).2.2.1,
      hmem_of_comm t₂₂ fun c hc => (ht_mem c hc).2.2.2, hT_eq⟩

set_option backward.isDefEq.respectTransparency false in
private theorem relative_graph_orth_mem_commutant_closure {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : RelativeCyclicSeparatingData H) {u v : H}
    (huv : letI : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
      PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair u v ∈ S.graphᗮ) :
    (u, v) ∈ closure {p : H × H | ∃ b : H →L[ℂ] H,
      b ∈ S.M.commutant ∧ p = (b S.phi, -((star b) S.psi))} := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  have horth_c (a : H →L[ℂ] H) (ha : a ∈ S.M) :
      inner ℂ u (a S.psi) = -inner ℂ S.phi (a v) ∧
      inner ℂ S.psi (a u) = -inner ℂ v (a S.phi) := by
    have hbase (c : H →L[ℂ] H) (hc : c ∈ S.M) :
        inner ℂ u (c S.psi) = -inner ℂ S.phi (c v) := by
      have h1 := (Submodule.mem_orthogonal S.graph _).mp huv _ (S.core_mem_graph c hc)
      have h2 := (Submodule.mem_orthogonal S.graph _).mp huv _
        (S.core_mem_graph (Complex.I • c) (S.M.toStarSubalgebra.smul_mem hc Complex.I))
      change (inner ℂ (c S.psi) u).re + (inner ℂ ((star c) S.phi) v).re = 0 at h1
      change (inner ℂ ((Complex.I • c) S.psi) u).re +
        (inner ℂ ((star (Complex.I • c)) S.phi) v).re = 0 at h2
      rw [_root_.smul_apply, star_smul, Complex.star_def, Complex.conj_I, _root_.smul_apply,
        inner_smul_left, inner_smul_left, map_neg, Complex.conj_I, neg_neg,
        neg_mul, Complex.neg_re, Complex.I_mul_re, Complex.I_mul_re] at h2
      have h3 : inner ℂ (c S.psi) u = -(starRingEnd ℂ) (inner ℂ ((star c) S.phi) v) := by
        apply Complex.ext
        · simp only [Complex.neg_re, Complex.conj_re]; linarith
        · simp only [Complex.neg_im, Complex.conj_im, neg_neg]; linarith
      have h4 := congrArg (starRingEnd ℂ) h3
      rw [map_neg, Complex.conj_conj, inner_conj_symm,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left] at h4
      exact h4
    refine ⟨hbase a ha, ?_⟩
    have hst := hbase (star a) (star_mem ha)
    have hconj := congrArg (starRingEnd ℂ) hst
    rw [map_neg, inner_conj_symm, inner_conj_symm, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left] at hconj
    exact hconj
  let M₄ : VonNeumannAlgebra (HP4 H) := hp4LeftMatVN S.M
  let Ξ : HP4 H := hp4Mk S.phi 0 0 S.psi
  let Z : HP4 H := hp4Mk 0 u (-v) 0
  have hcyc : Dense {W : HP4 H | ∃ A : HP4 H →L[ℂ] HP4 H, A ∈ M₄ ∧ A Ξ = W} := by
    rw [Metric.dense_iff]
    intro W ε hε
    have h4 : 0 < ε / 4 := by positivity
    obtain ⟨w₁₁, ⟨a₁₁, ha11, rfl⟩, h11⟩ := S.cyclic_phi.exists_dist_lt (hp4P11 W) h4
    obtain ⟨w₁₂, ⟨a₁₂, ha12, rfl⟩, h12⟩ := S.cyclic_psi.exists_dist_lt (hp4P12 W) h4
    obtain ⟨w₂₁, ⟨a₂₁, ha21, rfl⟩, h21⟩ := S.cyclic_phi.exists_dist_lt (hp4P21 W) h4
    obtain ⟨w₂₂, ⟨a₂₂, ha22, rfl⟩, h22⟩ := S.cyclic_psi.exists_dist_lt (hp4P22 W) h4
    let A : HP4 H →L[ℂ] HP4 H := hp4MatL a₁₁ a₁₂ a₂₁ a₂₂
    have hAM : A ∈ M₄ := ⟨a₁₁, a₁₂, a₂₁, a₂₂, ha11, ha12, ha21, ha22, rfl⟩
    refine ⟨A Ξ, ?_, ⟨A, hAM, rfl⟩⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hAΞ : A Ξ = hp4Mk (a₁₁ S.phi) (a₁₂ S.psi) (a₂₁ S.phi) (a₂₂ S.psi) := by
      dsimp only [A, Ξ]
      rw [hp4MatL_apply, map_zero, map_zero, map_zero, map_zero, add_zero, zero_add, add_zero,
        zero_add]
    rw [hAΞ, hp4Mk_ext W, hp4Mk_sub]
    have hle := hp4_norm_mk_le (a₁₁ S.phi - hp4P11 W) (a₁₂ S.psi - hp4P12 W)
      (a₂₁ S.phi - hp4P21 W) (a₂₂ S.psi - hp4P22 W)
    rw [dist_eq_norm, norm_sub_rev] at h11 h12 h21 h22
    linarith
  have hsym (A : HP4 H →L[ℂ] HP4 H) (hA : A ∈ M₄) :
      inner ℂ Ξ (A Z) = inner ℂ Z (A Ξ) := by
    rcases hA with ⟨a₁₁, a₁₂, a₂₁, a₂₂, _, ha12, ha21, _, rfl⟩
    dsimp only [Ξ, Z]
    rw [hp4MatL_apply, hp4MatL_apply, hp4_inner_mk, hp4_inner_mk]
    simp only [map_zero, map_neg, add_zero, zero_add, inner_zero_left,
      inner_neg_left, inner_neg_right]
    rw [(horth_c a₁₂ ha12).1, (horth_c a₂₁ ha21).2]
    ring
  have hmemZ := PhysProof.ModularTheory.BoundedRecovery.real_commutation M₄ Ξ Z hcyc hsym
  let π : HP4 H → H × H := fun W => (hp4P12 W, -hp4P21 W)
  have hπ_cont : Continuous π := hp4P12.continuous.prodMk hp4P21.continuous.neg
  have hπZ : π Z = (u, v) := by
    change (hp4P12 (hp4Mk 0 u (-v) 0), -hp4P21 (hp4Mk 0 u (-v) 0)) = (u, v)
    simp only [hp4P12_mk, hp4P21_mk, neg_neg]
  rw [← hπZ]
  have himg := image_closure_subset_closure_image hπ_cont ⟨Z, hmemZ, rfl⟩
  refine closure_mono ?_ himg
  rintro _ ⟨_, ⟨B, hBM, hBsa, rfl⟩, rfl⟩
  let b : H →L[ℂ] H := hp4P12.comp (B.comp hp4I11)
  have hbM : b ∈ S.M.commutant := by
    rw [VonNeumannAlgebra.mem_commutant_iff]
    intro a ha
    let A : HP4 H →L[ℂ] HP4 H := hp4MatL a 0 0 0
    have hAM : A ∈ M₄ := ⟨a, 0, 0, 0, ha, zero_mem S.M, zero_mem S.M, zero_mem S.M, rfl⟩
    have hcomm := VonNeumannAlgebra.mem_commutant_iff.mp hBM A hAM
    ext1 x
    have h1 := congrArg (fun C : HP4 H →L[ℂ] HP4 H => hp4P12 (C (hp4I11 x))) hcomm
    change hp4P12 (A (B (hp4I11 x))) = hp4P12 (B (A (hp4I11 x))) at h1
    have hAi : A (hp4I11 x) = hp4I11 (a x) := by
      dsimp only [A]
      rw [hp4I11_apply, hp4I11_apply, hp4MatL_apply]
      simp only [_root_.zero_apply, add_zero, map_zero]
    have hp12A (W : HP4 H) : hp4P12 (A W) = a (hp4P12 W) := by
      nth_rw 1 [hp4Mk_ext W]
      dsimp only [A]
      rw [hp4MatL_apply, hp4P12_mk]
      simp only [_root_.zero_apply, add_zero]
    rw [hp12A, hAi] at h1
    exact h1
  have hΞ_split : Ξ = hp4I11 S.phi + hp4I22 S.psi := by
    simp only [Ξ, hp4I11_apply, hp4I22_apply, hp4Mk_add, add_zero, zero_add]
  have hp12_B : hp4P12 (B Ξ) = b S.phi := by
    let P1 : HP4 H →L[ℂ] HP4 H := hp4MatL 1 0 0 0
    have hP1M : P1 ∈ M₄ := ⟨1, 0, 0, 0, one_mem S.M, zero_mem S.M, zero_mem S.M, zero_mem S.M, rfl⟩
    have hcomm := VonNeumannAlgebra.mem_commutant_iff.mp hBM P1 hP1M
    have hp12P1 (W : HP4 H) : hp4P12 (P1 W) = hp4P12 W := by
      nth_rw 1 [hp4Mk_ext W]; dsimp only [P1]; rw [hp4MatL_apply, hp4P12_mk]
      simp only [_root_.one_apply_eq_self, _root_.zero_apply, add_zero]
    have hP1_i22 (x : H) : P1 (hp4I22 x) = 0 := by
      dsimp only [P1]
      change hp4MatL 1 0 0 0 (hp4Mk 0 0 0 x) = hp4Mk 0 0 0 0
      rw [hp4MatL_apply, hp4Mk_eq_iff]; simp
    have hzero : hp4P12 (B (hp4I22 S.psi)) = 0 := by
      rw [← hp12P1]
      have h1 := congrArg (fun C : HP4 H →L[ℂ] HP4 H => hp4P12 (C (hp4I22 S.psi))) hcomm
      change hp4P12 (P1 (B (hp4I22 S.psi))) = hp4P12 (B (P1 (hp4I22 S.psi))) at h1
      rw [h1, hP1_i22, map_zero, map_zero]
    rw [hΞ_split, map_add, map_add, hzero, add_zero]
    rfl
  have hp21_B : hp4P21 (B Ξ) = (star b) S.psi := by
    let P2 : HP4 H →L[ℂ] HP4 H := hp4MatL 0 0 0 1
    have hP2M : P2 ∈ M₄ := ⟨0, 0, 0, 1, zero_mem S.M, zero_mem S.M, zero_mem S.M, one_mem S.M, rfl⟩
    have hcomm2 := VonNeumannAlgebra.mem_commutant_iff.mp hBM P2 hP2M
    have hp21P2 (W : HP4 H) : hp4P21 (P2 W) = hp4P21 W := by
      nth_rw 1 [hp4Mk_ext W]; dsimp only [P2]; rw [hp4MatL_apply, hp4P21_mk]
      simp only [_root_.one_apply_eq_self, _root_.zero_apply, zero_add]
    have hP2_i11 (x : H) : P2 (hp4I11 x) = 0 := by
      dsimp only [P2]
      change hp4MatL 0 0 0 1 (hp4Mk x 0 0 0) = hp4Mk 0 0 0 0
      rw [hp4MatL_apply, hp4Mk_eq_iff]; simp
    have hzero : hp4P21 (B (hp4I11 S.phi)) = 0 := by
      rw [← hp21P2]
      have h1 := congrArg (fun C : HP4 H →L[ℂ] HP4 H => hp4P21 (C (hp4I11 S.phi))) hcomm2
      change hp4P21 (P2 (B (hp4I11 S.phi))) = hp4P21 (B (P2 (hp4I11 S.phi))) at h1
      rw [h1, hP2_i11, map_zero, map_zero]
    rw [hΞ_split, map_add, map_add, hzero, zero_add]
    let E21 : HP4 H →L[ℂ] HP4 H := hp4MatL 0 0 1 0
    have hE21M : E21 ∈ M₄ := ⟨0, 0, 1, 0, zero_mem S.M, zero_mem S.M, one_mem S.M, zero_mem S.M, rfl⟩
    have hcommE := VonNeumannAlgebra.mem_commutant_iff.mp hBM E21 hE21M
    have hE21_i11 (y : H) : E21 (hp4I11 y) = hp4I21 y := by
      dsimp only [E21]
      change hp4MatL 0 0 1 0 (hp4Mk y 0 0 0) = hp4Mk 0 0 y 0
      rw [hp4MatL_apply, hp4Mk_eq_iff]; simp
    have hE21_star_i22 (x : H) : (star E21) (hp4I22 x) = hp4I12 x := by
      dsimp only [E21]
      rw [hp4MatL_star, star_zero, star_one]
      change hp4MatL 0 1 0 0 (hp4Mk 0 0 0 x) = hp4Mk 0 x 0 0
      rw [hp4MatL_apply, hp4Mk_eq_iff]; simp
    apply ext_inner_left ℂ
    intro y
    have hin21 (W : HP4 H) : inner ℂ y (hp4P21 W) = inner ℂ (hp4I21 y) W := by
      rw [hp4Mk_ext W]
      change inner ℂ y (hp4P21 (hp4Mk _ _ _ _)) = inner ℂ (hp4Mk 0 0 y 0) (hp4Mk _ _ _ _)
      rw [hp4_inner_mk, hp4P21_mk]
      simp only [inner_zero_left, add_zero, zero_add]
    have hin12 (W : HP4 H) : inner ℂ W (hp4I12 S.psi) = inner ℂ (hp4P12 W) S.psi := by
      rw [hp4Mk_ext W]
      change inner ℂ (hp4Mk _ _ _ _) (hp4Mk 0 S.psi 0 0) =
        inner ℂ (hp4P12 (hp4Mk _ _ _ _)) S.psi
      rw [hp4_inner_mk, hp4P12_mk]
      simp only [inner_zero_right, add_zero, zero_add]
    rw [hin21, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hBsa.star_eq, ← hE21_i11 y]
    have hBE := congrArg (fun C : HP4 H →L[ℂ] HP4 H => C (hp4I11 y)) hcommE
    change E21 (B (hp4I11 y)) = B (E21 (hp4I11 y)) at hBE
    rw [← hBE, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      hE21_star_i22, hin12, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    rfl
  exact ⟨b, hbM, Prod.ext hp12_B (congrArg Neg.neg hp21_B)⟩

private theorem real_projection_distance_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (G : Submodule ℝ E) [G.HasOrthogonalProjection]
    (x y : E) (hy : y ∈ G) :
    ‖x - G.starProjection x‖ ≤ ‖x - y‖ := by
  have horth : inner ℝ (x - G.starProjection x) (G.starProjection x - y) = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal G _).mp (Submodule.sub_starProjection_mem_orthogonal x) _
      (G.sub_mem (Submodule.starProjection_apply_mem G x) hy)
  have hsplit : x - y = (x - G.starProjection x) + (G.starProjection x - y) := by abel
  have hsq : ‖x - y‖ ^ 2 = ‖x - G.starProjection x‖ ^ 2 + ‖G.starProjection x - y‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
  have hle : ‖x - G.starProjection x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    nlinarith [sq_nonneg ‖G.starProjection x - y‖]
  nlinarith [norm_nonneg (x - G.starProjection x), norm_nonneg (x - y)]

set_option backward.isDefEq.respectTransparency false in
private theorem relative_graphProjection_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S₀ : RelativeCyclicSeparatingData H)
    (Sn : ℕ → RelativeCyclicSeparatingData H)
    (hM : ∀ n, (Sn n).M = S₀.M)
    (hphi : Tendsto (fun n => (Sn n).phi) atTop (𝓝 S₀.phi))
    (hpsi : Tendsto (fun n => (Sn n).psi) atTop (𝓝 S₀.psi))
    (p : PhysProof.ModularTheory.BoundedRecovery.HilbertPair H) :
    letI : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
    letI : S₀.graph.HasOrthogonalProjection := S₀.graph_hasProjection
    letI : ∀ n, (Sn n).graph.HasOrthogonalProjection := fun n => (Sn n).graph_hasProjection
    Tendsto (fun n => (Sn n).graph.starProjection p) atTop (𝓝 (S₀.graph.starProjection p)) := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let : S₀.graph.HasOrthogonalProjection := S₀.graph_hasProjection
  let : ∀ n, (Sn n).graph.HasOrthogonalProjection := fun n => (Sn n).graph_hasProjection
  let q := S₀.graph.starProjection p
  let r := p - q
  have hq_mem : q ∈ S₀.graph := Submodule.starProjection_apply_mem S₀.graph p
  have hr_orth : r ∈ S₀.graphᗮ := Submodule.sub_starProjection_mem_orthogonal p
  have hq_lim : Tendsto (fun n => (Sn n).graph.starProjection q) atTop (𝓝 q) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨w, ⟨⟨a, ha⟩, rfl⟩, hw⟩ :=
      Metric.mem_closure_iff.mp hq_mem (ε / 2) (half_pos hε)
    have hqn_lim :
        Tendsto (fun n => PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair
            (a (Sn n).psi) ((star a) (Sn n).phi))
          atTop
          (𝓝 (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair
            (a S₀.psi) ((star a) S₀.phi))) := by
      have h1 := (a.continuous.tendsto S₀.psi).comp hpsi
      have h2 := ((star a).continuous.tendsto S₀.phi).comp hphi
      exact ((WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.continuous.tendsto _).comp
        (h1.prodMk_nhds h2)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hqn_lim (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hmem_n : PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair
        (a (Sn n).psi) ((star a) (Sn n).phi) ∈ (Sn n).graph :=
      (Sn n).core_mem_graph a (by rw [hM n]; exact ha)
    have hmin : ‖q - (Sn n).graph.starProjection q‖ ≤
        ‖q - PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair
          (a (Sn n).psi) ((star a) (Sn n).phi)‖ :=
      real_projection_distance_le (Sn n).graph q _ hmem_n
    have htri : ‖q - PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair
          (a (Sn n).psi) ((star a) (Sn n).phi)‖ ≤
        ‖q - PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair (a S₀.psi) ((star a) S₀.phi)‖ +
        ‖PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair (a S₀.psi) ((star a) S₀.phi) -
          PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair
            (a (Sn n).psi) ((star a) (Sn n).phi)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h1 : ‖q - PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair
        (a S₀.psi) ((star a) S₀.phi)‖ < ε / 2 := by
      rw [dist_eq_norm] at hw
      exact hw
    have h2 : ‖PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair (a S₀.psi) ((star a) S₀.phi) -
        PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair
          (a (Sn n).psi) ((star a) (Sn n).phi)‖ < ε / 2 := by
      simpa only [dist_eq_norm, norm_sub_rev] using hN n hn
    linarith
  have hr_lim : Tendsto (fun n => (Sn n).graph.starProjection r) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases r with ⟨r₁, r₂⟩
    have hr_cl := relative_graph_orth_mem_commutant_closure S₀ hr_orth
    obtain ⟨w, ⟨b, hb, rfl⟩, hw⟩ :=
      Metric.mem_closure_iff.mp hr_cl (ε / 4) (by positivity)
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hw
    have hdist1 : ‖r₁ - b S₀.phi‖ < ε / 4 :=
      lt_of_le_of_lt (le_max_left _ _) hw
    have hdist2 : ‖r₂ - (-((star b) S₀.psi))‖ < ε / 4 :=
      lt_of_le_of_lt (le_max_right _ _) hw
    have hr0_dist :
        ‖PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair r₁ r₂ -
          PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair
            (b S₀.phi) (-((star b) S₀.psi))‖ < ε / 2 := by
      have hsub : PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair r₁ r₂ -
          PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair
            (b S₀.phi) (-((star b) S₀.psi)) =
          PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair
            (r₁ - b S₀.phi) (r₂ - (-((star b) S₀.psi))) := rfl
      rw [hsub]
      have hle := PhysProof.ModularTheory.BoundedRecovery.HilbertPair.norm_pair_le
        (r₁ - b S₀.phi) (r₂ - (-((star b) S₀.psi)))
      linarith
    have hrn_lim :
        Tendsto (fun n => PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair
            (b (Sn n).phi) (-((star b) (Sn n).psi)))
          atTop
          (𝓝 (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair
            (b S₀.phi) (-((star b) S₀.psi)))) := by
      have h1 := (b.continuous.tendsto S₀.phi).comp hphi
      have h2 := ((star b).continuous.neg.tendsto S₀.psi).comp hpsi
      exact ((WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.continuous.tendsto _).comp
        (h1.prodMk_nhds h2)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hrn_lim (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_zero_right]
    have hrn_orth : PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair
        (b (Sn n).phi) (-((star b) (Sn n).psi)) ∈ (Sn n).graphᗮ := by
      rw [Submodule.mem_orthogonal]
      intro z hz
      have hcl : ((Sn n).graph : Set (PhysProof.ModularTheory.BoundedRecovery.HilbertPair H)) ⊆
          {x | inner ℝ x (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair
            (b (Sn n).phi) (-((star b) (Sn n).psi))) = 0} := by
        apply closure_minimal
        · rintro _ ⟨⟨a, ha⟩, rfl⟩
          change (inner ℂ (a (Sn n).psi) (b (Sn n).phi)).re +
            (inner ℂ ((star a) (Sn n).phi) (-((star b) (Sn n).psi))).re = 0
          rw [inner_neg_right, Complex.neg_re, ContinuousLinearMap.star_eq_adjoint b,
            ContinuousLinearMap.adjoint_inner_right]
          have hba : star a * b = b * star a :=
            VonNeumannAlgebra.mem_commutant_iff.mp (by rw [hM n]; exact hb) (star a) (star_mem ha)
          have hstep : b ((star a) (Sn n).phi) = (star a) (b (Sn n).phi) :=
            congrArg (fun C : H →L[ℂ] H => C (Sn n).phi) hba.symm
          rw [hstep, ContinuousLinearMap.star_eq_adjoint a, ContinuousLinearMap.adjoint_inner_left,
            ← inner_conj_symm (𝕜 := ℂ) (a (Sn n).psi) (b (Sn n).phi), Complex.conj_re]
          ring
        · exact isClosed_eq (by fun_prop) continuous_const
      exact hcl hz
    have hproj0 : (Sn n).graph.starProjection
        (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair
          (b (Sn n).phi) (-((star b) (Sn n).psi))) = 0 :=
      (Sn n).graph.starProjection_apply_eq_zero_iff.mpr hrn_orth
    have hsub_proj : (Sn n).graph.starProjection
          (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair r₁ r₂) =
        (Sn n).graph.starProjection
          (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair r₁ r₂ -
            PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair
              (b (Sn n).phi) (-((star b) (Sn n).psi))) := by
      rw [map_sub, hproj0, sub_zero]
    change ‖(Sn n).graph.starProjection
      (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair r₁ r₂)‖ < ε
    rw [hsub_proj]
    have hnorm_p := (Sn n).graph.norm_starProjection_apply_le
      (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair r₁ r₂ -
        PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair
          (b (Sn n).phi) (-((star b) (Sn n).psi)))
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair r₁ r₂)
      (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair (b S₀.phi) (-((star b) S₀.psi)))
      (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair
        (b (Sn n).phi) (-((star b) (Sn n).psi)))
    have h2 : ‖PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair (b S₀.phi) (-((star b) S₀.psi)) -
        PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair
          (b (Sn n).phi) (-((star b) (Sn n).psi))‖ < ε / 2 := by
      simpa only [dist_eq_norm, norm_sub_rev] using hN n hn
    linarith
  have hp_eq : p = q + r := by dsimp only [r]; abel
  have hsum := hq_lim.add hr_lim
  rw [add_zero] at hsum
  refine hsum.congr fun n => ?_
  rw [← map_add, ← hp_eq]

private theorem relative_A_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S₀ : RelativeCyclicSeparatingData H)
    (Sn : ℕ → RelativeCyclicSeparatingData H)
    (hM : ∀ n, (Sn n).M = S₀.M)
    (hphi : Tendsto (fun n => (Sn n).phi) atTop (𝓝 S₀.phi))
    (hpsi : Tendsto (fun n => (Sn n).psi) atTop (𝓝 S₀.psi))
    (x : H) :
    Tendsto (fun n => (Sn n).A x) atTop (𝓝 (S₀.A x)) := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  have h := relative_graphProjection_tendsto S₀ Sn hM hphi hpsi
    (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair x 0)
  exact ((WithLp.fstL 2 ℝ H H).continuous.tendsto _).comp h

private theorem relative_intervalCalculus_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S₀ : RelativeCyclicSeparatingData H)
    (Sn : ℕ → RelativeCyclicSeparatingData H)
    (hM : ∀ n, (Sn n).M = S₀.M)
    (hphi : Tendsto (fun n => (Sn n).phi) atTop (𝓝 S₀.phi))
    (hpsi : Tendsto (fun n => (Sn n).psi) atTop (𝓝 S₀.psi))
    (g : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℂ)) (x : H) :
    Tendsto (fun n => (Sn n).intervalCalculus g x) atTop (𝓝 (S₀.intervalCalculus g x)) := by
  let rToC : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℝ) →ₐ[ℝ]
      C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℂ) :=
    { toFun := fun f => ⟨fun r => (f r : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
      map_one' := by ext r; simp
      map_mul' := fun f₁ f₂ => by ext r; simp
      map_zero' := by ext r; simp
      map_add' := fun f₁ f₂ => by ext r; simp
      commutes' := fun r => by ext t; simp }
  have hrToC_norm (f : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℝ)) :
      ‖rToC f‖ ≤ ‖f‖ := by
    rw [ContinuousMap.norm_le _ (norm_nonneg f)]
    intro t
    change ‖(f t : ℂ)‖ ≤ ‖f‖
    rw [Complex.norm_real]
    exact ContinuousMap.norm_coe_le_norm f t
  let Good : Set C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℝ) :=
    {f | ∀ y : H, Tendsto (fun n => (Sn n).intervalCalculus (rToC f) y) atTop
      (𝓝 (S₀.intervalCalculus (rToC f) y))}
  have hGood_closed : IsClosed Good := by
    rw [← closure_subset_iff_isClosed]
    intro f hf y
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := ε / (3 * (‖y‖ + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨f₁, hf₁, hdist⟩ := Metric.mem_closure_iff.mp hf δ hδ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hf₁ y) (ε / 3) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have hdiff_norm : ‖rToC f - rToC f₁‖ ≤ δ := by
      rw [← map_sub]
      exact (hrToC_norm (f - f₁)).trans (by simpa only [dist_eq_norm] using hdist.le)
    have h1 : ‖(Sn n).intervalCalculus (rToC f) y - (Sn n).intervalCalculus (rToC f₁) y‖ ≤
        δ * ‖y‖ := by
      rw [← _root_.sub_apply, ← map_sub]
      exact ((Sn n).intervalCalculus (rToC f - rToC f₁)).le_opNorm y |>.trans
        (mul_le_mul_of_nonneg_right (((Sn n).intervalCalculus_norm_le _).trans hdiff_norm)
          (norm_nonneg y))
    have h2 : ‖(Sn n).intervalCalculus (rToC f₁) y - S₀.intervalCalculus (rToC f₁) y‖ < ε / 3 := by
      simpa only [dist_eq_norm] using hN n hn
    have h3 : ‖S₀.intervalCalculus (rToC f₁) y - S₀.intervalCalculus (rToC f) y‖ ≤ δ * ‖y‖ := by
      rw [norm_sub_rev, ← _root_.sub_apply, ← map_sub]
      exact (S₀.intervalCalculus (rToC f - rToC f₁)).le_opNorm y |>.trans
        (mul_le_mul_of_nonneg_right ((S₀.intervalCalculus_norm_le _).trans hdiff_norm)
          (norm_nonneg y))
    have hδy : δ * ‖y‖ < ε / 3 := by
      dsimp only [δ]
      have hpos : (0 : ℝ) < 3 * (‖y‖ + 1) := by positivity
      rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
      nlinarith [norm_nonneg y]
    have htri := norm_sub_le_norm_sub_add_norm_sub
      ((Sn n).intervalCalculus (rToC f) y) ((Sn n).intervalCalculus (rToC f₁) y)
      (S₀.intervalCalculus (rToC f) y)
    have htri2 := norm_sub_le_norm_sub_add_norm_sub
      ((Sn n).intervalCalculus (rToC f₁) y) (S₀.intervalCalculus (rToC f₁) y)
      (S₀.intervalCalculus (rToC f) y)
    linarith
  have hreal : ∀ f : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℝ), f ∈ Good := by
    intro f
    induction f using ContinuousMap.induction_on_of_compact with
    | const c =>
      intro y
      have hc : rToC (ContinuousMap.const _ c) = (c : ℂ) • 1 := by ext t; simp [rToC]
      rw [hc]
      simp only [map_smul, map_one]
      exact tendsto_const_nhds
    | id =>
      intro y
      have hid : rToC (ContinuousMap.restrict _ (ContinuousMap.id ℝ)) =
          PhysProof.ModularTheory.BoundedRecovery.intervalCoordinate := by ext t; rfl
      rw [hid]
      simpa only [RelativeCyclicSeparatingData.intervalCalculus_coordinate] using
        relative_A_tendsto S₀ Sn hM hphi hpsi y
    | star_id =>
      intro y
      simp only [star_trivial]
      have hid : rToC (ContinuousMap.restrict _ (ContinuousMap.id ℝ)) =
          PhysProof.ModularTheory.BoundedRecovery.intervalCoordinate := by ext t; rfl
      rw [hid]
      simpa only [RelativeCyclicSeparatingData.intervalCalculus_coordinate] using
        relative_A_tendsto S₀ Sn hM hphi hpsi y
    | add f₁ f₂ h₁ h₂ =>
      intro y
      simp only [map_add, _root_.add_apply]
      exact (h₁ y).add (h₂ y)
    | mul f₁ f₂ h₁ h₂ =>
      intro y
      rw [Metric.tendsto_atTop]
      intro ε hε
      let C : ℝ := ‖rToC f₁‖ + 1
      have hC : 0 < C := by positivity
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
        (h₁ (S₀.intervalCalculus (rToC f₂) y)) (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (h₂ y) (ε / (2 * C)) (by positivity)
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      rw [dist_eq_norm, map_mul, map_mul, map_mul]
      change ‖(Sn n).intervalCalculus (rToC f₁) ((Sn n).intervalCalculus (rToC f₂) y) -
        S₀.intervalCalculus (rToC f₁) (S₀.intervalCalculus (rToC f₂) y)‖ < ε
      have htri := norm_sub_le_norm_sub_add_norm_sub
        ((Sn n).intervalCalculus (rToC f₁) ((Sn n).intervalCalculus (rToC f₂) y))
        ((Sn n).intervalCalculus (rToC f₁) (S₀.intervalCalculus (rToC f₂) y))
        (S₀.intervalCalculus (rToC f₁) (S₀.intervalCalculus (rToC f₂) y))
      have hstep1 :
          ‖(Sn n).intervalCalculus (rToC f₁) ((Sn n).intervalCalculus (rToC f₂) y) -
            (Sn n).intervalCalculus (rToC f₁) (S₀.intervalCalculus (rToC f₂) y)‖ ≤
          ‖rToC f₁‖ * ‖(Sn n).intervalCalculus (rToC f₂) y - S₀.intervalCalculus (rToC f₂) y‖ := by
        rw [← map_sub]
        exact ((Sn n).intervalCalculus (rToC f₁)).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_right ((Sn n).intervalCalculus_norm_le _) (norm_nonneg _))
      have h1 : ‖(Sn n).intervalCalculus (rToC f₁) (S₀.intervalCalculus (rToC f₂) y) -
          S₀.intervalCalculus (rToC f₁) (S₀.intervalCalculus (rToC f₂) y)‖ < ε / 2 := by
        simpa only [dist_eq_norm] using hN₁ n (le_of_max_le_left hn)
      have h2 : ‖(Sn n).intervalCalculus (rToC f₂) y - S₀.intervalCalculus (rToC f₂) y‖ <
          ε / (2 * C) := by
        simpa only [dist_eq_norm] using hN₂ n (le_of_max_le_right hn)
      have hprod : ‖rToC f₁‖ * ‖(Sn n).intervalCalculus (rToC f₂) y -
          S₀.intervalCalculus (rToC f₂) y‖ < ε / 2 := by
        have hlt : ‖rToC f₁‖ * ‖(Sn n).intervalCalculus (rToC f₂) y -
            S₀.intervalCalculus (rToC f₂) y‖ < C * (ε / (2 * C)) := by
          by_cases hz : ‖rToC f₁‖ = 0
          · rw [hz, zero_mul]; positivity
          · have hpos : 0 < ‖rToC f₁‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
            have hCge : ‖rToC f₁‖ ≤ C := by dsimp only [C]; linarith
            exact lt_of_lt_of_le (mul_lt_mul_of_pos_left h2 hpos)
              (mul_le_mul_of_nonneg_right hCge (by positivity))
        have hsimp : C * (ε / (2 * C)) = ε / 2 := by field_simp [hC.ne']
        rwa [hsimp] at hlt
      linarith
    | frequently f hf =>
      have hmem := mem_closure_of_frequently_of_tendsto hf tendsto_id
      rwa [hGood_closed.closure_eq] at hmem
  let gre : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℝ) :=
    ⟨fun r => (g r).re, Complex.continuous_re.comp g.continuous⟩
  let gim : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℝ) :=
    ⟨fun r => (g r).im, Complex.continuous_im.comp g.continuous⟩
  have hsplit : g = rToC gre + Complex.I • rToC gim := by
    ext r
    change g r = ((g r).re : ℂ) + Complex.I * ((g r).im : ℂ)
    rw [mul_comm, Complex.re_add_im]
  rw [hsplit]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply]
  exact (hreal gre x).add ((hreal gim x).const_smul Complex.I)

private theorem relative_modular_calculus_strong_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S₀ : RelativeCyclicSeparatingData H)
    (Sn : ℕ → RelativeCyclicSeparatingData H)
    (hM : ∀ n, (Sn n).M = S₀.M)
    (hphi : Tendsto (fun n => (Sn n).phi) atTop (𝓝 S₀.phi))
    (hpsi : Tendsto (fun n => (Sn n).psi) atTop (𝓝 S₀.psi))
    (F : BoundedContinuousFunction ℝ ℂ) (x : H) :
    Tendsto (fun n => (Sn n).D.calculus F x) atTop (𝓝 (S₀.D.calculus F x)) := by
  have hrange (z : H) :
      Tendsto (fun n => (Sn n).D.calculus F (S₀.K z)) atTop (𝓝 (S₀.D.calculus F (S₀.K z))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let C : ℝ := ‖F‖ + 1
    have hC : 0 < C := by positivity
    have hK_lim : Tendsto (fun n => (Sn n).K z) atTop (𝓝 (S₀.K z)) := by
      simpa only [RelativeCyclicSeparatingData.intervalCalculus_weight] using
        relative_intervalCalculus_tendsto S₀ Sn hM hphi hpsi
          PhysProof.ModularTheory.BoundedRecovery.intervalWeight z
    have hW_lim :
        Tendsto (fun n => (Sn n).intervalCalculus
            (PhysProof.ModularTheory.BoundedRecovery.weightedPullback F) z)
          atTop
          (𝓝 (S₀.intervalCalculus
            (PhysProof.ModularTheory.BoundedRecovery.weightedPullback F) z)) :=
      relative_intervalCalculus_tendsto S₀ Sn hM hphi hpsi
        (PhysProof.ModularTheory.BoundedRecovery.weightedPullback F) z
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hK_lim (ε / (2 * C)) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hW_lim (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have htri := norm_sub_le_norm_sub_add_norm_sub
      ((Sn n).D.calculus F (S₀.K z))
      ((Sn n).D.calculus F ((Sn n).K z))
      (S₀.D.calculus F (S₀.K z))
    have h1 : ‖(Sn n).D.calculus F (S₀.K z) - (Sn n).D.calculus F ((Sn n).K z)‖ ≤
        ‖F‖ * ‖S₀.K z - (Sn n).K z‖ := by
      rw [← map_sub]
      exact ((Sn n).D.calculus F).le_opNorm _ |>.trans
        (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le _ F) (norm_nonneg _))
    have hK_small : ‖S₀.K z - (Sn n).K z‖ < ε / (2 * C) := by
      simpa only [dist_eq_norm, norm_sub_rev] using hN₁ n (le_of_max_le_left hn)
    have h1_lt : ‖(Sn n).D.calculus F (S₀.K z) - (Sn n).D.calculus F ((Sn n).K z)‖ < ε / 2 := by
      have hCge : ‖F‖ ≤ C := by dsimp only [C]; linarith
      have hprod : ‖F‖ * ‖S₀.K z - (Sn n).K z‖ < C * (ε / (2 * C)) := by
        by_cases hz : ‖F‖ = 0
        · rw [hz, zero_mul]; positivity
        · have hpos : 0 < ‖F‖ := lt_of_le_of_ne (norm_nonneg F) (Ne.symm hz)
          exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hK_small hpos)
            (mul_le_mul_of_nonneg_right hCge (by positivity))
      have hsimp : C * (ε / (2 * C)) = ε / 2 := by field_simp [hC.ne']
      linarith
    have h2 : ‖(Sn n).D.calculus F ((Sn n).K z) - S₀.D.calculus F (S₀.K z)‖ < ε / 2 := by
      have he1 : (Sn n).D.calculus F ((Sn n).K z) =
          (Sn n).intervalCalculus (PhysProof.ModularTheory.BoundedRecovery.weightedPullback F) z :=
        (Sn n).logCalculus_weighted F z
      have he2 : S₀.D.calculus F (S₀.K z) =
          S₀.intervalCalculus (PhysProof.ModularTheory.BoundedRecovery.weightedPullback F) z :=
        S₀.logCalculus_weighted F z
      rw [he1, he2]
      simpa only [dist_eq_norm] using hN₂ n (le_of_max_le_right hn)
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C : ℝ := ‖F‖ + 1
  have hC : 0 < C := by positivity
  obtain ⟨y, ⟨z, rfl⟩, hy⟩ :=
    Metric.mem_closure_iff.mp (S₀.K_dense x) (ε / (3 * C)) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hrange z) (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have htri1 := norm_sub_le_norm_sub_add_norm_sub
    ((Sn n).D.calculus F x) ((Sn n).D.calculus F (S₀.K z)) (S₀.D.calculus F x)
  have htri2 := norm_sub_le_norm_sub_add_norm_sub
    ((Sn n).D.calculus F (S₀.K z)) (S₀.D.calculus F (S₀.K z)) (S₀.D.calculus F x)
  have hxz : ‖x - S₀.K z‖ < ε / (3 * C) := by
    simpa only [dist_eq_norm] using hy
  have hbound_mul : ‖F‖ * ‖x - S₀.K z‖ < ε / 3 := by
    have hCge : ‖F‖ ≤ C := by dsimp only [C]; linarith
    have hprod : ‖F‖ * ‖x - S₀.K z‖ < C * (ε / (3 * C)) := by
      by_cases hz : ‖F‖ = 0
      · rw [hz, zero_mul]; positivity
      · have hpos : 0 < ‖F‖ := lt_of_le_of_ne (norm_nonneg F) (Ne.symm hz)
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hxz hpos)
          (mul_le_mul_of_nonneg_right hCge (by positivity))
    have hsimp : C * (ε / (3 * C)) = ε / 3 := by field_simp [hC.ne']
    rwa [hsimp] at hprod
  have h1 : ‖(Sn n).D.calculus F x - (Sn n).D.calculus F (S₀.K z)‖ ≤ ‖F‖ * ‖x - S₀.K z‖ := by
    rw [← map_sub]
    exact ((Sn n).D.calculus F).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le _ F) (norm_nonneg _))
  have h2 : ‖(Sn n).D.calculus F (S₀.K z) - S₀.D.calculus F (S₀.K z)‖ < ε / 3 := by
    simpa only [dist_eq_norm] using hN n hn
  have h3 : ‖S₀.D.calculus F (S₀.K z) - S₀.D.calculus F x‖ ≤ ‖F‖ * ‖x - S₀.K z‖ := by
    rw [norm_sub_rev, ← map_sub]
    exact (S₀.D.calculus F).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le _ F) (norm_nonneg _))
  linarith

private theorem arakiRelativeEntropy_le_of_seq_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S₀ : RelativeCyclicSeparatingData H)
    (Sn : ℕ → RelativeCyclicSeparatingData H)
    (hM : ∀ n, (Sn n).M = S₀.M)
    (hphi : Tendsto (fun n => (Sn n).phi) atTop (𝓝 S₀.phi))
    (hpsi : Tendsto (fun n => (Sn n).psi) atTop (𝓝 S₀.psi))
    (En : ℕ → ℝ) (E₀ : ℝ)
    (hE : Tendsto En atTop (𝓝 E₀))
    (hbound : ∀ n, arakiRelativeEntropy (Sn n) ≤ ENNReal.ofReal (En n)) :
    arakiRelativeEntropy S₀ ≤ ENNReal.ofReal E₀ := by
  unfold arakiRelativeEntropy
  refine iSup_le fun M => ?_
  have hvec_lim :
      Tendsto (fun n => (Sn n).D.calculus (arakiCutoff M) (Sn n).psi)
        atTop (𝓝 (S₀.D.calculus (arakiCutoff M) S₀.psi)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let C : ℝ := ‖arakiCutoff M‖ + 1
    have hC : 0 < C := by positivity
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hpsi (ε / (2 * C)) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
      (relative_modular_calculus_strong_tendsto S₀ Sn hM hphi hpsi (arakiCutoff M) S₀.psi)
      (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have htri := norm_sub_le_norm_sub_add_norm_sub
      ((Sn n).D.calculus (arakiCutoff M) (Sn n).psi)
      ((Sn n).D.calculus (arakiCutoff M) S₀.psi)
      (S₀.D.calculus (arakiCutoff M) S₀.psi)
    have h1 : ‖(Sn n).D.calculus (arakiCutoff M) (Sn n).psi -
        (Sn n).D.calculus (arakiCutoff M) S₀.psi‖ ≤
        ‖arakiCutoff M‖ * ‖(Sn n).psi - S₀.psi‖ := by
      rw [← map_sub]
      exact ((Sn n).D.calculus (arakiCutoff M)).le_opNorm _ |>.trans
        (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le _ _) (norm_nonneg _))
    have hpsi_sm : ‖(Sn n).psi - S₀.psi‖ < ε / (2 * C) := by
      simpa only [dist_eq_norm] using hN₁ n (le_of_max_le_left hn)
    have h1_lt : ‖(Sn n).D.calculus (arakiCutoff M) (Sn n).psi -
        (Sn n).D.calculus (arakiCutoff M) S₀.psi‖ < ε / 2 := by
      have hCge : ‖arakiCutoff M‖ ≤ C := by dsimp only [C]; linarith
      have hprod : ‖arakiCutoff M‖ * ‖(Sn n).psi - S₀.psi‖ < C * (ε / (2 * C)) := by
        by_cases hz : ‖arakiCutoff M‖ = 0
        · rw [hz, zero_mul]; positivity
        · have hpos : 0 < ‖arakiCutoff M‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
          exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hpsi_sm hpos)
            (mul_le_mul_of_nonneg_right hCge (by positivity))
      have hsimp : C * (ε / (2 * C)) = ε / 2 := by field_simp [hC.ne']
      linarith
    have h2 : ‖(Sn n).D.calculus (arakiCutoff M) S₀.psi -
        S₀.D.calculus (arakiCutoff M) S₀.psi‖ < ε / 2 := by
      simpa only [dist_eq_norm] using hN₂ n (le_of_max_le_right hn)
    linarith
  have happrox_lim : Tendsto (fun n => arakiApprox (Sn n) M) atTop (𝓝 (arakiApprox S₀ M)) :=
    (Complex.continuous_re.tendsto _).comp (hpsi.inner hvec_lim)
  exact le_of_tendsto_of_tendsto
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp happrox_lim)
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hE)
    (Eventually.of_forall fun n =>
      (le_iSup (fun K : ℕ => ENNReal.ofReal (arakiApprox (Sn n) K)) M).trans (hbound n))

end RelativeEntropyContinuityLocal

section ClassicalWaveCauchyAndEnergy

open PhysProof.CoordinateCurvature (pd)
open scoped ContDiff

private theorem schwartz_plancherel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f g : SchwartzMap E ℂ) :
    ∫ p : E, starRingEnd ℂ (FourierTransform.fourierInv f p) *
        FourierTransform.fourierInv g p =
      ∫ x : E, starRingEnd ℂ (f x) * g x := by
  let F : E × E → ℂ := fun z =>
    Complex.exp ((2 * Real.pi * inner ℝ z.2 z.1 : ℝ) * Complex.I) *
      (starRingEnd ℂ (FourierTransform.fourierInv f z.1) * g z.2)
  have hF_int : Integrable F := by
    have hprod : Integrable (fun z : E × E =>
        starRingEnd ℂ (FourierTransform.fourierInv f z.1) * g z.2) :=
      (Complex.conjCLE.toContinuousLinearMap.integrable_comp
        (FourierTransform.fourierInv f).integrable).mul_prod g.integrable
    have hcont : Continuous (fun z : E × E =>
        Complex.exp ((2 * Real.pi * inner ℝ z.2 z.1 : ℝ) * Complex.I)) := by fun_prop
    exact hprod.bdd_mul (c := 1) hcont.aestronglyMeasurable
      (ae_of_all _ fun z => le_of_eq (Complex.norm_exp_ofReal_mul_I _))
  rw [Measure.volume_eq_prod] at hF_int
  have hswap := MeasureTheory.integral_integral_swap (f := fun p x => F (p, x)) hF_int
  have hL : (∫ p : E, ∫ x : E, F (p, x)) =
      ∫ p : E, starRingEnd ℂ (FourierTransform.fourierInv f p) *
        FourierTransform.fourierInv g p := by
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    have h1 : (fun x : E => F (p, x)) = fun x =>
        starRingEnd ℂ (FourierTransform.fourierInv f p) *
          (Complex.exp ((2 * Real.pi * inner ℝ x p : ℝ) * Complex.I) * g x) := by
      funext x; dsimp only [F]; ring
    rw [h1, integral_const_mul]
    apply congrArg (starRingEnd ℂ (FourierTransform.fourierInv f p) * ·)
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    rfl
  have hR : (∫ x : E, ∫ p : E, F (p, x)) = ∫ x : E, starRingEnd ℂ (f x) * g x := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    have h1 : (fun p : E => F (p, x)) = fun p =>
        (Complex.exp ((2 * Real.pi * inner ℝ x p : ℝ) * Complex.I) *
          starRingEnd ℂ (FourierTransform.fourierInv f p)) * g x := by
      funext p; dsimp only [F]; ring
    rw [h1, integral_mul_const]
    apply congrArg (· * g x)
    have h2 : (fun p : E => Complex.exp ((2 * Real.pi * inner ℝ x p : ℝ) * Complex.I) *
        starRingEnd ℂ (FourierTransform.fourierInv f p)) =
        fun p => starRingEnd ℂ
          (Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
            FourierTransform.fourierInv f p) := by
      funext p
      rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        real_inner_comm x p]
      congr 2
      push_cast
      ring
    rw [h2, integral_conj]
    apply congrArg (starRingEnd ℂ)
    have hinv := congrFun (congrArg DFunLike.coe
      (FourierTransform.fourier_fourierInv_eq (F := SchwartzMap E ℂ) f)) x
    rw [SchwartzMap.fourier_coe, Real.fourier_eq'] at hinv
    exact hinv
  rw [← hL, ← hR, hswap]

private theorem schwartz_plancherel_spatial (a b : PauliJordan.SpatialSchwartz) :
    ∫ p : Momentum, starRingEnd ℂ (PauliJordan.spatialInverseFourier a p) *
        PauliJordan.spatialInverseFourier b p =
      ((∫ x : Momentum, a x * b x : ℝ) : ℂ) := by
  have h := schwartz_plancherel
    (SchwartzMap.postcompCLM Complex.ofRealCLM a)
    (SchwartzMap.postcompCLM Complex.ofRealCLM b)
  change (∫ p : Momentum, starRingEnd ℂ (PauliJordan.spatialInverseFourier a p) *
      PauliJordan.spatialInverseFourier b p) =
    ∫ x : Momentum, starRingEnd ℂ ((a x : ℝ) : ℂ) * ((b x : ℝ) : ℂ) at h
  rw [h, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [Complex.conj_ofReal, Complex.ofReal_mul]

private theorem schwartz_plancherel_spatial_norm_sq (a : PauliJordan.SpatialSchwartz) :
    ∫ p : Momentum, ‖PauliJordan.spatialInverseFourier a p‖ ^ 2 =
      ∫ x : Momentum, (a x) ^ 2 := by
  have h := congrArg Complex.re (schwartz_plancherel_spatial a a)
  rw [Complex.ofReal_re] at h
  have hL : (∫ p : Momentum, starRingEnd ℂ (PauliJordan.spatialInverseFourier a p) *
      PauliJordan.spatialInverseFourier a p).re =
      ∫ p : Momentum, ‖PauliJordan.spatialInverseFourier a p‖ ^ 2 := by
    have hfun : (fun p : Momentum =>
        starRingEnd ℂ (PauliJordan.spatialInverseFourier a p) *
          PauliJordan.spatialInverseFourier a p) =
        fun p => ((‖PauliJordan.spatialInverseFourier a p‖ ^ 2 : ℝ) : ℂ) := by
      funext p
      rw [Complex.conj_mul', Complex.ofReal_pow]
    rw [hfun, integral_complex_ofReal, Complex.ofReal_re]
  rw [hL] at h
  simpa only [sq] using h

private theorem onShellEnergy_inv_hasTemperateGrowth (m : ℝ) (hm : 0 < m) :
    Function.HasTemperateGrowth (fun p : Momentum => (onShellEnergy m hm p)⁻¹) := by
  suffices heq : (fun p : Momentum => (onShellEnergy m hm p)⁻¹) =
      fun p : Momentum =>
        m⁻¹ * ((fun x : Momentum => (1 + ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2)) (m⁻¹ • p)) by
    rw [heq]
    have htg : Function.HasTemperateGrowth
        (fun p : Momentum =>
          ((fun x : Momentum => (1 + ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2)) (m⁻¹ • p))) :=
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow _ (-(1 : ℝ) / 2)).comp
        ((m⁻¹ • ContinuousLinearMap.id ℝ Momentum).hasTemperateGrowth)
    exact (Function.HasTemperateGrowth.const m⁻¹).mul htg
  ext p
  simp only [onShellEnergy, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le)]
  have hpos : 0 < 1 + (m⁻¹ * ‖p‖) ^ 2 := by positivity
  rw [show ‖p‖ ^ 2 + m ^ 2 = m ^ 2 * (1 + (m⁻¹ * ‖p‖) ^ 2) by
    rw [mul_pow, inv_pow]; field_simp; ring]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hm.le, mul_inv, Real.sqrt_eq_rpow,
    ← Real.rpow_neg hpos.le, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring]

private def mkP (v : MinkowskiSpace) (A : SL2C) : PoincareCover := (v, A)

private def pTrans (v : MinkowskiSpace) : PoincareCover := mkP v 1

private def pZRot (v : MinkowskiSpace) : PoincareCover := mkP v zRotPi

private theorem pTrans_inv (v : MinkowskiSpace) : (pTrans v)⁻¹ = pTrans (-v) := by
  refine (eq_inv_of_mul_eq_one_right ?_).symm
  apply Prod.ext
  · change v + lorentzAction (sl2c_to_lorentz (1 : SL2C)) (-v) = 0
    simp [lorentzAction]
  · change (1 : SL2C) * (1 : SL2C) = 1
    simp

private theorem sl2c_to_lorentz_zRotPi_inv :
    sl2c_to_lorentz zRotPi⁻¹ = sl2c_to_lorentz zRotPi := by
  rw [map_inv]
  exact (eq_inv_of_mul_eq_one_right sl2c_to_lorentz_zRotPi_sq).symm

private theorem poincareActTestFn_eq_of_lorentz_eq (v : MinkowskiSpace) {A B : SL2C}
    (h2 : sl2c_to_lorentz A = sl2c_to_lorentz B) (f : SchwartzSpace4) :
    poincareActTestFn (mkP v A) f = poincareActTestFn (mkP v B) f := by
  ext x
  rw [poincareActTestFn_apply, poincareActTestFn_apply]
  unfold poincareInverseCoordinate mkP
  rw [h2]

private theorem poincareActTestFn_sub (g : PoincareCover) (f h : SchwartzSpace4) :
    poincareActTestFn g (f - h) = poincareActTestFn g f - poincareActTestFn g h := by
  ext x; rfl

private theorem poincareActTestFn_pZRot_inv (v : MinkowskiSpace) (f : SchwartzSpace4) :
    poincareActTestFn (pZRot v)⁻¹ f =
      poincareActTestFn (pZRot (-(lorentzAction (sl2c_to_lorentz zRotPi) v))) f := by
  have hmul :
      pZRot v * mkP (-(lorentzAction (sl2c_to_lorentz zRotPi) v)) zRotPi⁻¹ = 1 := by
    apply Prod.ext
    · change v + lorentzAction (sl2c_to_lorentz zRotPi)
        (-(lorentzAction (sl2c_to_lorentz zRotPi) v)) = 0
      rw [lorentzAction_zRotPi, lorentzAction_zRotPi]
      ext j
      fin_cases j <;> simp
    · change zRotPi * zRotPi⁻¹ = 1
      exact mul_inv_cancel zRotPi
  have hinv :
      (pZRot v)⁻¹ = mkP (-(lorentzAction (sl2c_to_lorentz zRotPi) v)) zRotPi⁻¹ :=
    (eq_inv_of_mul_eq_one_right hmul).symm
  rw [hinv]
  exact poincareActTestFn_eq_of_lorentz_eq _ sl2c_to_lorentz_zRotPi_inv f

private theorem poincareActTestFn_pZRot_zero_inv_comp (v : MinkowskiSpace) (f : SchwartzSpace4) :
    poincareActTestFn (pZRot 0)⁻¹ (poincareActTestFn (pZRot v)⁻¹ f) =
      poincareActTestFn (pTrans v)⁻¹ f := by
  rw [← poincareActTestFn_mul, ← mul_inv_rev, pTrans_inv]
  have hprod : pZRot v * pZRot 0 = mkP v (zRotPi * zRotPi) := by
    apply Prod.ext
    · change v + lorentzAction (sl2c_to_lorentz zRotPi) 0 = v
      rw [lorentzAction_zRotPi]
      ext j
      fin_cases j <;> simp
    · rfl
  have hmul : (pZRot v * pZRot 0) * mkP (-v) (zRotPi * zRotPi)⁻¹ = 1 := by
    rw [hprod]
    apply Prod.ext
    · change v + lorentzAction (sl2c_to_lorentz (zRotPi * zRotPi)) (-v) = 0
      rw [map_mul, sl2c_to_lorentz_zRotPi_sq]
      simp [lorentzAction]
    · change (zRotPi * zRotPi) * (zRotPi * zRotPi)⁻¹ = 1
      exact mul_inv_cancel _
  have hinv : (pZRot v * pZRot 0)⁻¹ = mkP (-v) (zRotPi * zRotPi)⁻¹ :=
    (eq_inv_of_mul_eq_one_right hmul).symm
  rw [hinv]
  refine poincareActTestFn_eq_of_lorentz_eq (-v) ?_ f
  rw [map_inv, map_mul, sl2c_to_lorentz_zRotPi_sq, inv_one, map_one]

private theorem massShellRestrictionFn_pTrans (m : ℝ) (hm : 0 < m)
    (a : MinkowskiSpace) (f : SchwartzSpace4) (p : Momentum) :
    massShellRestrictionFn m hm (poincareActTestFn (pTrans a) f) p =
      Complex.exp ((2 * Real.pi * inner ℝ (WithLp.toLp 2 a) (massShellEmbed m hm p) : ℝ) *
          Complex.I) * massShellRestrictionFn m hm f p := by
  unfold massShellRestrictionFn pTrans
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe]
  exact PoincareFourierAction.fourierInv_translation a f (massShellEmbed m hm p)

private theorem inner_spacetimePoint_zero_massShellEmbed (m : ℝ) (hm : 0 < m)
    (x p : Momentum) :
    inner ℝ (WithLp.toLp 2 (spacetimePoint 0 x)) (massShellEmbed m hm p) =
      inner ℝ p x := by
  simp only [spacetimePoint, massShellEmbed, PiLp.inner_apply, Fin.sum_univ_four,
    Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp
  ring

private theorem classicalWaveFourier_eq_conj_positiveFrequency (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (z : MinkowskiSpace) :
    classicalWaveFourier m hm f z =
      starRingEnd ℂ (PauliJordan.positiveFrequency m hm
        (poincareActTestFn (pTrans (-z)) f)) := by
  rw [classicalWaveFourier, PauliJordan.positiveFrequency_apply, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [massShellRestrictionFn_pTrans, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  congr 2
  have hneg : WithLp.toLp 2 (-z) = -(WithLp.toLp 2 z) := rfl
  rw [hneg, inner_neg_left]
  push_cast
  ring

private theorem classicalWave_eq_neg_scale_distribution (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (z : MinkowskiSpace) :
    classicalWave m hm f z =
      -canonicalWaveScale * PauliJordan.distribution m hm
        (poincareActTestFn (pTrans (-z)) f) := by
  rw [classicalWave, classicalWaveFourier_eq_conj_positiveFrequency, Complex.conj_im]
  change canonicalWaveScale * (2 * -(PauliJordan.positiveFrequency m hm _).im) =
    -canonicalWaveScale * (2 * (PauliJordan.positiveFrequency m hm _).im)
  ring

private def wavePairing4 : Position →L[ℝ] MinkowskiSpace →L[ℝ] ℝ :=
  -(((innerSL ℝ (E := Position)).flip.comp
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap).flip)

private theorem wavePairing4_apply (ξ : Position) (z : MinkowskiSpace) :
    wavePairing4 ξ z = -inner ℝ (WithLp.toLp 2 z) ξ := by
  unfold wavePairing4
  simp
  rfl

private theorem contDiff_classicalWaveFourier (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    ContDiff ℝ ∞ (classicalWaveFourier m hm f) := by
  let μ4 : Measure Position := Measure.map (massShellEmbed m hm) (massShellMeasure m hm)
  let A : Position → ℂ := fun ξ => starRingEnd ℂ (FourierTransform.fourierInv (toComplexSchwartz f) ξ)
  have hA_cont : Continuous A :=
    Complex.conjCLE.continuous.comp (FourierTransform.fourierInv (toComplexSchwartz f)).continuous
  have hmom (n : ℕ) : Integrable (fun ξ : Position => ‖ξ‖ ^ n * ‖A ξ‖) μ4 := by
    have hcont : Continuous (fun ξ : Position => ‖ξ‖ ^ n * ‖A ξ‖) :=
      (continuous_norm.pow n).mul hA_cont.norm
    rw [integrable_map_measure hcont.aestronglyMeasurable
      (massShellEmbed_continuous m hm).aemeasurable]
    have htg : Function.HasTemperateGrowth (fun p : Momentum => (onShellEnergy m hm p : ℂ) ^ n) :=
      (Complex.ofRealCLM.hasTemperateGrowth.comp (onShellEnergy_hasTemperateGrowth m hm)).pow n
    have hi := ((SchwartzMap.smulLeftCLM ℂ (fun p : Momentum => (onShellEnergy m hm p : ℂ) ^ n)
      (massShellRestrictionSchwartz m hm f)).integrable (μ := massShellMeasure m hm)).norm.const_mul
      ((2 : ℝ) ^ n)
    refine hi.mono' (hcont.comp (massShellEmbed_continuous m hm)).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    dsimp only [Function.comp_apply]
    have hnorm_le : ‖massShellEmbed m hm p‖ ≤ 2 * onShellEnergy m hm p := by
      have hsq : ‖massShellEmbed m hm p‖ ^ 2 ≤ (2 * onShellEnergy m hm p) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp only [Fin.sum_univ_succ, massShellEmbed, Real.norm_eq_abs, sq_abs]
        have hp_sq : (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 = ‖p‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_three]
        have hsum3 : ∑ x : Fin 3, (p x) ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 := by
          simp [Fin.sum_univ_three]
        have hw_sq := onShellEnergy_sq m hm p
        change onShellEnergy m hm p ^ 2 + ∑ x : Fin 3, (p x) ^ 2 ≤ _
        rw [hsum3, hp_sq]
        nlinarith [sq_nonneg m, norm_nonneg p]
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (by norm_num) (onShellEnergy_pos m hm p).le)).mp hsq
    have hpow : ‖massShellEmbed m hm p‖ ^ n ≤ (2 : ℝ) ^ n * (onShellEnergy m hm p) ^ n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le n
    have hA_eq : ‖A (massShellEmbed m hm p)‖ = ‖massShellRestrictionSchwartz m hm f p‖ := by
      rw [massShellRestrictionSchwartz_eq]
      exact Complex.norm_conj _
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) n) (norm_nonneg _)), hA_eq,
      SchwartzMap.smulLeftCLM_apply_apply htg, norm_smul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (onShellEnergy_pos m hm p).le]
    calc ‖massShellEmbed m hm p‖ ^ n * ‖massShellRestrictionSchwartz m hm f p‖
        ≤ ((2 : ℝ) ^ n * onShellEnergy m hm p ^ n) * ‖massShellRestrictionSchwartz m hm f p‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = (2 : ℝ) ^ n * (onShellEnergy m hm p ^ n * ‖massShellRestrictionSchwartz m hm f p‖) := by
          ring
  have hvf : ContDiff ℝ ∞
      (VectorFourier.fourierIntegral Real.fourierChar μ4 wavePairing4.toLinearMap₁₂ A) :=
    VectorFourier.contDiff_fourierIntegral wavePairing4 (fun n _ => hmom n)
  have heq : VectorFourier.fourierIntegral Real.fourierChar μ4 wavePairing4.toLinearMap₁₂ A =
      classicalWaveFourier m hm f := by
    funext z
    unfold VectorFourier.fourierIntegral μ4 classicalWaveFourier
    rw [integral_map (massShellEmbed_continuous m hm).aemeasurable]
    · refine integral_congr_ae (ae_of_all _ fun p => ?_)
      dsimp only [A, massShellRestrictionFn]
      change Real.fourierChar (-(wavePairing4 (massShellEmbed m hm p) z)) • _ = _
      rw [wavePairing4_apply, neg_neg, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
    · exact (Real.continuous_fourierChar.comp (wavePairing4.flip z).continuous.neg).smul hA_cont
        |>.aestronglyMeasurable
  rwa [heq] at hvf

private theorem contDiff_classicalWave (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    ContDiff ℝ ∞ (classicalWave m hm f) := by
  have h : classicalWave m hm f =
      ((2 * canonicalWaveScale : ℝ) • Complex.imCLM) ∘ classicalWaveFourier m hm f := by
    funext z
    change classicalWave m hm f z = (2 * canonicalWaveScale) * (classicalWaveFourier m hm f z).im
    unfold classicalWave
    ring
  rw [h]
  exact ((2 * canonicalWaveScale : ℝ) • Complex.imCLM).contDiff.comp
    (contDiff_classicalWaveFourier m hm f)

private theorem pd_classicalWave_eq (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (μ : Fin 4) (z : MinkowskiSpace) :
    pd μ (classicalWave m hm f) z =
      canonicalWaveScale * (2 * (∫ p : Momentum,
        ((2 * Real.pi * massShellEmbed m hm p μ : ℝ) : ℂ) * Complex.I *
          Complex.exp ((2 * Real.pi * inner ℝ (WithLp.toLp 2 z) (massShellEmbed m hm p) : ℝ) *
            Complex.I) *
          starRingEnd ℂ (massShellRestrictionFn m hm f p)
        ∂(massShellMeasure m hm)).im) := by
  let U : Momentum → ℂ := massShellRestrictionFn m hm f
  let F : ℝ → Momentum → ℂ := fun s p =>
    Complex.exp ((2 * Real.pi * inner ℝ (WithLp.toLp 2 (z + s • Pi.single μ 1))
        (massShellEmbed m hm p) : ℝ) * Complex.I) * starRingEnd ℂ (U p)
  let F' : ℝ → Momentum → ℂ := fun s p =>
    ((2 * Real.pi * massShellEmbed m hm p μ : ℝ) : ℂ) * Complex.I *
      Complex.exp ((2 * Real.pi * inner ℝ (WithLp.toLp 2 (z + s • Pi.single μ 1))
        (massShellEmbed m hm p) : ℝ) * Complex.I) * starRingEnd ℂ (U p)
  have hlin (s : ℝ) (p : Momentum) :
      inner ℝ (WithLp.toLp 2 (z + s • Pi.single μ 1)) (massShellEmbed m hm p) =
        inner ℝ (WithLp.toLp 2 z) (massShellEmbed m hm p) + s * massShellEmbed m hm p μ := by
    have hsplit : WithLp.toLp 2 (z + s • Pi.single μ 1) =
        WithLp.toLp 2 z + s • EuclideanSpace.single μ (1 : ℝ) := by
      apply WithLp.ofLp_injective 2
      ext i
      by_cases hi : i = μ
      · subst hi; simp [Pi.single_eq_same]
      · simp [hi]
    rw [hsplit, inner_add_left, inner_smul_left,
      real_inner_comm (massShellEmbed m hm p) (EuclideanSpace.single μ (1 : ℝ))]
    have hs : inner ℝ (massShellEmbed m hm p) (EuclideanSpace.single μ (1 : ℝ)) =
        massShellEmbed m hm p μ := by
      simpa only [one_mul, conj_trivial] using
        EuclideanSpace.inner_single_right μ (1 : ℝ) (massShellEmbed m hm p)
    rw [hs]
    simp
  have hU_int : Integrable (fun p => starRingEnd ℂ (U p)) (massShellMeasure m hm) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (PauliJordan.restriction_integrable m hm f)
  have hF_int (s : ℝ) : Integrable (F s) (massShellMeasure m hm) := by
    have hc : Continuous (fun p => Complex.exp ((2 * Real.pi *
        inner ℝ (WithLp.toLp 2 (z + s • Pi.single μ 1)) (massShellEmbed m hm p) : ℝ) *
        Complex.I)) := by
      have h1 : Continuous (fun p => inner ℝ (WithLp.toLp 2 (z + s • Pi.single μ 1))
          (massShellEmbed m hm p)) :=
        continuous_const.inner (massShellEmbed_continuous m hm)
      fun_prop
    exact hU_int.bdd_mul (c := 1) hc.aestronglyMeasurable
      (ae_of_all _ fun p => le_of_eq (Complex.norm_exp_ofReal_mul_I _))
  have hF'_meas : AEStronglyMeasurable (F' 0) (massShellMeasure m hm) := by
    have hc1 : Continuous (fun p => massShellEmbed m hm p μ) :=
      (PiLp.continuous_apply 2 _ μ).comp (massShellEmbed_continuous m hm)
    have hc2 : Continuous (fun p => inner ℝ (WithLp.toLp 2 (z + (0 : ℝ) • Pi.single μ 1))
        (massShellEmbed m hm p)) :=
      continuous_const.inner (massShellEmbed_continuous m hm)
    have hc3 : Continuous (fun p => starRingEnd ℂ (U p)) :=
      Complex.conjCLE.continuous.comp (massShellRestrictionFn_continuous m hm f)
    have hcont : Continuous (F' 0) :=
      (((Complex.continuous_ofReal.comp (continuous_const.mul hc1)).mul continuous_const).mul
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul hc2)).mul continuous_const))).mul
        hc3
    exact hcont.aestronglyMeasurable
  have hcoord_le (p : Momentum) : |massShellEmbed m hm p μ| ≤ onShellEnergy m hm p := by
    fin_cases μ
    · change |onShellEnergy m hm p| ≤ onShellEnergy m hm p
      rw [abs_of_pos (onShellEnergy_pos m hm p)]
    · have h1 : |p 0| ≤ ‖p‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p := (2 : ENNReal)) p 0
      have h2 : ‖p‖ ≤ onShellEnergy m hm p := by
        have hw := onShellEnergy_sq m hm p
        nlinarith [onShellEnergy_pos m hm p, norm_nonneg p, sq_nonneg m]
      exact h1.trans h2
    · have h1 : |p 1| ≤ ‖p‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p := (2 : ENNReal)) p 1
      have h2 : ‖p‖ ≤ onShellEnergy m hm p := by
        have hw := onShellEnergy_sq m hm p
        nlinarith [onShellEnergy_pos m hm p, norm_nonneg p, sq_nonneg m]
      exact h1.trans h2
    · have h1 : |p 2| ≤ ‖p‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p := (2 : ENNReal)) p 2
      have h2 : ‖p‖ ≤ onShellEnergy m hm p := by
        have hw := onShellEnergy_sq m hm p
        nlinarith [onShellEnergy_pos m hm p, norm_nonneg p, sq_nonneg m]
      exact h1.trans h2
  have hbound_int : Integrable (fun p : Momentum => 2 * Real.pi * (onShellEnergy m hm p * ‖U p‖))
      (massShellMeasure m hm) := by
    have h := (PauliJordan.energy_norm_mul_integrable m hm
      (massShellRestrictionSchwartz m hm f)).const_mul (2 * Real.pi)
    refine h.congr (ae_of_all _ fun p => ?_)
    dsimp only
    rw [massShellRestrictionSchwartz_eq]
  have hderiv_pt (p : Momentum) (s : ℝ) : HasDerivAt (fun t => F t p) (F' s p) s := by
    have harg : HasDerivAt
        (fun t => ((2 * Real.pi * (inner ℝ (WithLp.toLp 2 z) (massShellEmbed m hm p) +
          t * massShellEmbed m hm p μ) : ℝ) : ℂ) * Complex.I)
        (((2 * Real.pi * massShellEmbed m hm p μ : ℝ) : ℂ) * Complex.I) s := by
      have h1 : HasDerivAt (fun t => 2 * Real.pi *
          (inner ℝ (WithLp.toLp 2 z) (massShellEmbed m hm p) + t * massShellEmbed m hm p μ))
          (2 * Real.pi * massShellEmbed m hm p μ) s := by
        have hd := (((hasDerivAt_id' s).mul_const (massShellEmbed m hm p μ)).const_add
          (inner ℝ (WithLp.toLp 2 z) (massShellEmbed m hm p))).const_mul (2 * Real.pi)
        refine hd.congr_deriv ?_; ring
      exact (h1.ofReal_comp).mul_const Complex.I
    have hexp := (harg.cexp.mul_const (starRingEnd ℂ (U p)))
    refine (hexp.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · dsimp only [F]; rw [hlin t p]
    · dsimp only [F']; rw [hlin s p]; ring
  have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := massShellMeasure m hm) (F := F) (F' := F') (x₀ := (0 : ℝ)) (s := Set.univ)
    (bound := fun p => 2 * Real.pi * (onShellEnergy m hm p * ‖U p‖))
    Filter.univ_mem
    (Eventually.of_forall fun s => (hF_int s).1)
    (hF_int 0) hF'_meas
    (ae_of_all _ fun p s _ => by
      dsimp only [F']
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity),
        Complex.norm_conj]
      calc 2 * Real.pi * |massShellEmbed m hm p μ| * ‖U p‖
          ≤ 2 * Real.pi * onShellEnergy m hm p * ‖U p‖ := by
            gcongr; exact hcoord_le p
        _ = 2 * Real.pi * (onShellEnergy m hm p * ‖U p‖) := by ring)
    hbound_int
    (ae_of_all _ fun p s _ => hderiv_pt p s)
  have hder_w : HasDerivAt (fun s : ℝ => classicalWave m hm f (z + s • Pi.single μ 1))
      (canonicalWaveScale * (2 * (∫ p : Momentum, F' 0 p ∂(massShellMeasure m hm)).im)) 0 := by
    have h1 := ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hder.2).const_mul 2).const_mul
      canonicalWaveScale
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun s => rfl)
  have hder_fderiv : HasDerivAt (fun s : ℝ => classicalWave m hm f (z + s • Pi.single μ 1))
      (pd μ (classicalWave m hm f) z) 0 := by
    have hdiff := ((contDiff_classicalWave m hm f).differentiable (by simp) z).hasFDerivAt
    have h0 : z + (0 : ℝ) • Pi.single μ (1 : ℝ) = z := by simp
    rw [← h0] at hdiff
    have hray : HasDerivAt (fun s : ℝ => z + s • Pi.single μ (1 : ℝ)) (Pi.single μ (1 : ℝ)) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single μ (1 : ℝ))).const_add z).congr_deriv
        (one_smul ℝ _)
    have hc := hdiff.comp_hasDerivAt 0 hray
    rw [h0] at hc
    exact hc
  have heq := hder_fderiv.unique hder_w
  rw [heq]
  simp only [F', zero_smul, add_zero]
  rfl

private theorem classicalWaveStressEnergy_zero_zero_eq (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (z : MinkowskiSpace) :
    classicalWaveStressEnergy m hm f z 0 0 =
      ((pd 0 (classicalWave m hm f) z) ^ 2 +
        (pd 1 (classicalWave m hm f) z) ^ 2 +
        (pd 2 (classicalWave m hm f) z) ^ 2 +
        (pd 3 (classicalWave m hm f) z) ^ 2 +
        (2 * Real.pi * m) ^ 2 * (classicalWave m hm f z) ^ 2) / 2 := by
  have hinv : (minkowskiMat (d := 4))⁻¹ = minkowskiMat (d := 4) :=
    Matrix.inv_eq_right_inv minkowskiMat_mul_self
  unfold classicalWaveStressEnergy scalarStressEnergy scalarKinetic classicalMassPotential
  simp only [Matrix.of_apply, hinv, Fin.sum_univ_four]
  simp only [minkowskiMat, Matrix.of_apply, minkowskiDiag]
  norm_num
  ring

private theorem classicalWaveStressEnergy_zero_zero_nonneg (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (z : MinkowskiSpace) :
    0 ≤ classicalWaveStressEnergy m hm f z 0 0 := by
  rw [classicalWaveStressEnergy_zero_zero_eq]
  positivity

private def cauchyFieldFourier (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    SchwartzMap Momentum ℂ :=
  let U := massShellRestrictionSchwartz m hm f
  let negE : Momentum ≃L[ℝ] Momentum :=
    (LinearIsometryEquiv.neg ℝ (E := Momentum)).toContinuousLinearEquiv
  let UnegConj : SchwartzMap Momentum ℂ :=
    SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ negE U)
  SchwartzMap.smulLeftCLM ℂ
    (fun p : Momentum =>
      (((canonicalWaveScale / 2 : ℝ) * (onShellEnergy m hm p)⁻¹ : ℝ) : ℂ) * (-Complex.I))
    (UnegConj - U)

private theorem cauchyFieldFourier_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (p : Momentum) :
    cauchyFieldFourier m hm f p =
      (((canonicalWaveScale / 2 : ℝ) * (onShellEnergy m hm p)⁻¹ : ℝ) : ℂ) * (-Complex.I) *
        (starRingEnd ℂ (massShellRestrictionFn m hm f (-p)) - massShellRestrictionFn m hm f p) := by
  have htg : Function.HasTemperateGrowth (fun q : Momentum =>
      (((canonicalWaveScale / 2 : ℝ) * (onShellEnergy m hm q)⁻¹ : ℝ) : ℂ) * (-Complex.I)) :=
    (Complex.ofRealCLM.hasTemperateGrowth.comp
      ((Function.HasTemperateGrowth.const (canonicalWaveScale / 2)).mul
        (onShellEnergy_inv_hasTemperateGrowth m hm))).mul
      (Function.HasTemperateGrowth.const (-Complex.I))
  unfold cauchyFieldFourier
  rw [SchwartzMap.smulLeftCLM_apply_apply htg]
  change _ * (starRingEnd ℂ (massShellRestrictionSchwartz m hm f (-p)) -
    massShellRestrictionSchwartz m hm f p) = _
  rw [massShellRestrictionSchwartz_eq, massShellRestrictionSchwartz_eq]

private def cauchyMomFourier (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    SchwartzMap Momentum ℂ :=
  let U := massShellRestrictionSchwartz m hm f
  let negE : Momentum ≃L[ℝ] Momentum :=
    (LinearIsometryEquiv.neg ℝ (E := Momentum)).toContinuousLinearEquiv
  let UnegConj : SchwartzMap Momentum ℂ :=
    SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ negE U)
  (((canonicalWaveScale * Real.pi : ℝ) : ℂ)) • (UnegConj + U)

private theorem cauchyMomFourier_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (p : Momentum) :
    cauchyMomFourier m hm f p =
      ((canonicalWaveScale * Real.pi : ℝ) : ℂ) *
        (starRingEnd ℂ (massShellRestrictionFn m hm f (-p)) + massShellRestrictionFn m hm f p) := by
  unfold cauchyMomFourier
  change ((canonicalWaveScale * Real.pi : ℝ) : ℂ) *
      (starRingEnd ℂ (massShellRestrictionSchwartz m hm f (-p)) +
        massShellRestrictionSchwartz m hm f p) = _
  rw [massShellRestrictionSchwartz_eq, massShellRestrictionSchwartz_eq]

private def cauchyField (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    PauliJordan.SpatialSchwartz :=
  SchwartzMap.postcompCLM Complex.reCLM (FourierTransform.fourier (cauchyFieldFourier m hm f))

private def cauchyMom (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    PauliJordan.SpatialSchwartz :=
  SchwartzMap.postcompCLM Complex.reCLM (FourierTransform.fourier (cauchyMomFourier m hm f))

private theorem fourier_cauchyFieldFourier_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : Momentum) :
    FourierTransform.fourier (cauchyFieldFourier m hm f) x =
      ((classicalWave m hm f (spacetimePoint 0 x) : ℝ) : ℂ) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  let U := massShellRestrictionFn m hm f
  have h1_int : Integrable (fun p : Momentum =>
      Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
        ((((canonicalWaveScale / 2 : ℝ) * (onShellEnergy m hm p)⁻¹ : ℝ) : ℂ) * (-Complex.I) *
          starRingEnd ℂ (U (-p)))) := by
    let negE : Momentum ≃L[ℝ] Momentum :=
      (LinearIsometryEquiv.neg ℝ (E := Momentum)).toContinuousLinearEquiv
    let S1 : SchwartzMap Momentum ℂ :=
      SchwartzMap.smulLeftCLM ℂ
        (fun p : Momentum =>
          (((canonicalWaveScale / 2 : ℝ) * (onShellEnergy m hm p)⁻¹ : ℝ) : ℂ) * (-Complex.I))
        (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ negE (massShellRestrictionSchwartz m hm f)))
    have htg : Function.HasTemperateGrowth (fun q : Momentum =>
        (((canonicalWaveScale / 2 : ℝ) * (onShellEnergy m hm q)⁻¹ : ℝ) : ℂ) * (-Complex.I)) :=
      (Complex.ofRealCLM.hasTemperateGrowth.comp
        ((Function.HasTemperateGrowth.const (canonicalWaveScale / 2)).mul
          (onShellEnergy_inv_hasTemperateGrowth m hm))).mul
        (Function.HasTemperateGrowth.const (-Complex.I))
    have hi := (S1.integrable (μ := volume)).bdd_mul (c := 1)
      (by fun_prop : Continuous (fun p : Momentum =>
        Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I))).aestronglyMeasurable
      (ae_of_all _ fun p => le_of_eq (Complex.norm_exp_ofReal_mul_I _))
    refine hi.congr (ae_of_all _ fun p => ?_)
    dsimp only [S1]
    rw [SchwartzMap.smulLeftCLM_apply_apply htg]
    change _ * (_ * starRingEnd ℂ (massShellRestrictionSchwartz m hm f (-p))) = _
    rw [massShellRestrictionSchwartz_eq]
  have h2_int : Integrable (fun p : Momentum =>
      Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
        ((((canonicalWaveScale / 2 : ℝ) * (onShellEnergy m hm p)⁻¹ : ℝ) : ℂ) * (-Complex.I) *
          U p)) := by
    let S2 : SchwartzMap Momentum ℂ :=
      SchwartzMap.smulLeftCLM ℂ
        (fun p : Momentum =>
          (((canonicalWaveScale / 2 : ℝ) * (onShellEnergy m hm p)⁻¹ : ℝ) : ℂ) * (-Complex.I))
        (massShellRestrictionSchwartz m hm f)
    have htg : Function.HasTemperateGrowth (fun q : Momentum =>
        (((canonicalWaveScale / 2 : ℝ) * (onShellEnergy m hm q)⁻¹ : ℝ) : ℂ) * (-Complex.I)) :=
      (Complex.ofRealCLM.hasTemperateGrowth.comp
        ((Function.HasTemperateGrowth.const (canonicalWaveScale / 2)).mul
          (onShellEnergy_inv_hasTemperateGrowth m hm))).mul
        (Function.HasTemperateGrowth.const (-Complex.I))
    have hi := (S2.integrable (μ := volume)).bdd_mul (c := 1)
      (by fun_prop : Continuous (fun p : Momentum =>
        Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I))).aestronglyMeasurable
      (ae_of_all _ fun p => le_of_eq (Complex.norm_exp_ofReal_mul_I _))
    refine hi.congr (ae_of_all _ fun p => ?_)
    dsimp only [S2]
    rw [SchwartzMap.smulLeftCLM_apply_apply htg]
    change _ * (_ * massShellRestrictionSchwartz m hm f p) = _
    rw [massShellRestrictionSchwartz_eq]
  have hsplit : (fun p : Momentum =>
      Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) • cauchyFieldFourier m hm f p) =
      fun p =>
        Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
          ((((canonicalWaveScale / 2 : ℝ) * (onShellEnergy m hm p)⁻¹ : ℝ) : ℂ) * (-Complex.I) *
            starRingEnd ℂ (U (-p))) -
        Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
          ((((canonicalWaveScale / 2 : ℝ) * (onShellEnergy m hm p)⁻¹ : ℝ) : ℂ) * (-Complex.I) *
            U p) := by
    funext p
    rw [smul_eq_mul, cauchyFieldFourier_apply]
    ring
  rw [hsplit, integral_sub h1_int h2_int]
  have hI1 : (∫ p : Momentum,
      Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
        ((((canonicalWaveScale / 2 : ℝ) * (onShellEnergy m hm p)⁻¹ : ℝ) : ℂ) * (-Complex.I) *
          starRingEnd ℂ (U (-p)))) =
      (canonicalWaveScale : ℂ) * (-Complex.I) * classicalWaveFourier m hm f (spacetimePoint 0 x) := by
    rw [← MeasureTheory.integral_neg_eq_self _ volume, classicalWaveFourier,
      PauliJordan.integral_massShell_eq_density, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    have hw : onShellEnergy m hm (-p) = onShellEnergy m hm p := by simp [onShellEnergy]
    have hin := inner_spacetimePoint_zero_massShellEmbed m hm x p
    rw [hw, neg_neg, inner_neg_left, hin, Complex.real_smul]
    have hphase : ((-2 * Real.pi * -inner ℝ p x : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * inner ℝ p x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hphase]
    push_cast
    ring
  have hI2 : (∫ p : Momentum,
      Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
        ((((canonicalWaveScale / 2 : ℝ) * (onShellEnergy m hm p)⁻¹ : ℝ) : ℂ) * (-Complex.I) *
          U p)) =
      (canonicalWaveScale : ℂ) * (-Complex.I) *
        starRingEnd ℂ (classicalWaveFourier m hm f (spacetimePoint 0 x)) := by
    rw [classicalWaveFourier, PauliJordan.integral_massShell_eq_density, ← integral_conj,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    have hin := inner_spacetimePoint_zero_massShellEmbed m hm x p
    rw [hin, Complex.real_smul, map_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_conj]
    have hphase : ((-2 * Real.pi * inner ℝ p x : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * inner ℝ p x : ℝ) : ℂ) * -Complex.I := by push_cast; ring
    rw [hphase]
    push_cast
    ring
  rw [hI1, hI2, classicalWave]
  let z := classicalWaveFourier m hm f (spacetimePoint 0 x)
  change (canonicalWaveScale : ℂ) * (-Complex.I) * z -
      (canonicalWaveScale : ℂ) * (-Complex.I) * starRingEnd ℂ z =
    ((canonicalWaveScale * (2 * z.im) : ℝ) : ℂ)
  have hsub : z - starRingEnd ℂ z = ((2 * z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [z] <;> ring
  have hmul : (canonicalWaveScale : ℂ) * (-Complex.I) * z -
      (canonicalWaveScale : ℂ) * (-Complex.I) * starRingEnd ℂ z =
      (canonicalWaveScale : ℂ) * (-Complex.I) * (z - starRingEnd ℂ z) := by ring
  rw [hmul, hsub]
  push_cast
  linear_combination -(canonicalWaveScale : ℂ) * (2 : ℂ) * (z.im : ℂ) * Complex.I_sq

private theorem fourier_cauchyMomFourier_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : Momentum) :
    FourierTransform.fourier (cauchyMomFourier m hm f) x =
      ((pd 0 (classicalWave m hm f) (spacetimePoint 0 x) : ℝ) : ℂ) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  let U := massShellRestrictionFn m hm f
  have h1_int : Integrable (fun p : Momentum =>
      Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
        (((canonicalWaveScale * Real.pi : ℝ) : ℂ) * starRingEnd ℂ (U (-p)))) := by
    let negE : Momentum ≃L[ℝ] Momentum :=
      (LinearIsometryEquiv.neg ℝ (E := Momentum)).toContinuousLinearEquiv
    let S1 : SchwartzMap Momentum ℂ :=
      ((canonicalWaveScale * Real.pi : ℝ) : ℂ) •
        (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ negE (massShellRestrictionSchwartz m hm f)))
    have hi := (S1.integrable (μ := volume)).bdd_mul (c := 1)
      (by fun_prop : Continuous (fun p : Momentum =>
        Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I))).aestronglyMeasurable
      (ae_of_all _ fun p => le_of_eq (Complex.norm_exp_ofReal_mul_I _))
    refine hi.congr (ae_of_all _ fun p => ?_)
    change _ * (_ * starRingEnd ℂ (massShellRestrictionSchwartz m hm f (-p))) = _
    rw [massShellRestrictionSchwartz_eq]
  have h2_int : Integrable (fun p : Momentum =>
      Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
        (((canonicalWaveScale * Real.pi : ℝ) : ℂ) * U p)) := by
    let S2 : SchwartzMap Momentum ℂ :=
      ((canonicalWaveScale * Real.pi : ℝ) : ℂ) • massShellRestrictionSchwartz m hm f
    have hi := (S2.integrable (μ := volume)).bdd_mul (c := 1)
      (by fun_prop : Continuous (fun p : Momentum =>
        Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I))).aestronglyMeasurable
      (ae_of_all _ fun p => le_of_eq (Complex.norm_exp_ofReal_mul_I _))
    refine hi.congr (ae_of_all _ fun p => ?_)
    change _ * (_ * massShellRestrictionSchwartz m hm f p) = _
    rw [massShellRestrictionSchwartz_eq]
  have hsplit : (fun p : Momentum =>
      Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) • cauchyMomFourier m hm f p) =
      fun p =>
        Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
          (((canonicalWaveScale * Real.pi : ℝ) : ℂ) * starRingEnd ℂ (U (-p))) +
        Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
          (((canonicalWaveScale * Real.pi : ℝ) : ℂ) * U p) := by
    funext p
    rw [smul_eq_mul, cauchyMomFourier_apply]
    ring
  rw [hsplit, integral_add h1_int h2_int]
  let W : ℂ := ∫ p : Momentum,
    ((2 * Real.pi * massShellEmbed m hm p 0 : ℝ) : ℂ) *
      Complex.exp ((2 * Real.pi * inner ℝ (WithLp.toLp 2 (spacetimePoint 0 x))
        (massShellEmbed m hm p) : ℝ) * Complex.I) *
      starRingEnd ℂ (U p)
    ∂(massShellMeasure m hm)
  have hI1 : (∫ p : Momentum,
      Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
        (((canonicalWaveScale * Real.pi : ℝ) : ℂ) * starRingEnd ℂ (U (-p)))) =
      (canonicalWaveScale : ℂ) * W := by
    rw [← MeasureTheory.integral_neg_eq_self _ volume]
    dsimp only [W]
    rw [PauliJordan.integral_massShell_eq_density, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    have hw_ne : (onShellEnergy m hm p : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm p).ne'
    have hin := inner_spacetimePoint_zero_massShellEmbed m hm x p
    rw [neg_neg, inner_neg_left, hin, Complex.real_smul]
    have hphase : ((-2 * Real.pi * -inner ℝ p x : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * inner ℝ p x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hphase]
    change Complex.exp _ * (((canonicalWaveScale * Real.pi : ℝ) : ℂ) * starRingEnd ℂ (U p)) =
      (canonicalWaveScale : ℂ) *
        (((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) *
          (((2 * Real.pi * onShellEnergy m hm p : ℝ) : ℂ) * Complex.exp _ * starRingEnd ℂ (U p)))
    push_cast
    field_simp [hw_ne]
  have hI2 : (∫ p : Momentum,
      Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
        (((canonicalWaveScale * Real.pi : ℝ) : ℂ) * U p)) =
      (canonicalWaveScale : ℂ) * starRingEnd ℂ W := by
    dsimp only [W]
    rw [PauliJordan.integral_massShell_eq_density, ← integral_conj, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    have hw_ne : (onShellEnergy m hm p : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm p).ne'
    have hin := inner_spacetimePoint_zero_massShellEmbed m hm x p
    rw [hin, Complex.real_smul, map_mul, map_mul, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_conj]
    have hphase : ((-2 * Real.pi * inner ℝ p x : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * inner ℝ p x : ℝ) : ℂ) * -Complex.I := by push_cast; ring
    rw [hphase]
    change Complex.exp _ * (((canonicalWaveScale * Real.pi : ℝ) : ℂ) * U p) =
      (canonicalWaveScale : ℂ) *
        (((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) *
          (((2 * Real.pi * onShellEnergy m hm p : ℝ) : ℂ) * Complex.exp _ * U p))
    push_cast
    field_simp [hw_ne]
  have hpd0 : pd 0 (classicalWave m hm f) (spacetimePoint 0 x) =
      canonicalWaveScale * (2 * W.re) := by
    rw [pd_classicalWave_eq]
    have hint_eq : (∫ p : Momentum,
        ((2 * Real.pi * massShellEmbed m hm p 0 : ℝ) : ℂ) * Complex.I *
          Complex.exp ((2 * Real.pi * inner ℝ (WithLp.toLp 2 (spacetimePoint 0 x))
            (massShellEmbed m hm p) : ℝ) * Complex.I) *
          starRingEnd ℂ (U p) ∂(massShellMeasure m hm)) = Complex.I * W := by
      dsimp only [W]
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      ring
    rw [hint_eq, Complex.I_mul_im]
  rw [hI1, hI2, hpd0]
  have hadd : W + starRingEnd ℂ W = ((2 * W.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp <;> ring
  rw [← mul_add, hadd]
  push_cast
  ring

private theorem cauchyField_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (x : Momentum) :
    cauchyField m hm f x = classicalWave m hm f (spacetimePoint 0 x) := by
  change (FourierTransform.fourier (cauchyFieldFourier m hm f) x).re = _
  rw [fourier_cauchyFieldFourier_apply, Complex.ofReal_re]

private theorem cauchyMom_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (x : Momentum) :
    cauchyMom m hm f x = pd 0 (classicalWave m hm f) (spacetimePoint 0 x) := by
  change (FourierTransform.fourier (cauchyMomFourier m hm f) x).re = _
  rw [fourier_cauchyMomFourier_apply, Complex.ofReal_re]

private theorem spatialInverseFourier_cauchyField (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    PauliJordan.spatialInverseFourier (cauchyField m hm f) = cauchyFieldFourier m hm f := by
  have hpost : SchwartzMap.postcompCLM Complex.ofRealCLM (cauchyField m hm f) =
      FourierTransform.fourier (cauchyFieldFourier m hm f) := by
    ext x
    change ((cauchyField m hm f x : ℝ) : ℂ) = _
    rw [cauchyField_apply, fourier_cauchyFieldFourier_apply]
  change FourierTransform.fourierInv
      (SchwartzMap.postcompCLM Complex.ofRealCLM (cauchyField m hm f)) = _
  rw [hpost, FourierTransform.fourierInv_fourier_eq]

private theorem spatialInverseFourier_cauchyMom (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    PauliJordan.spatialInverseFourier (cauchyMom m hm f) = cauchyMomFourier m hm f := by
  have hpost : SchwartzMap.postcompCLM Complex.ofRealCLM (cauchyMom m hm f) =
      FourierTransform.fourier (cauchyMomFourier m hm f) := by
    ext x
    change ((cauchyMom m hm f x : ℝ) : ℂ) = _
    rw [cauchyMom_apply, fourier_cauchyMomFourier_apply]
  change FourierTransform.fourierInv
      (SchwartzMap.postcompCLM Complex.ofRealCLM (cauchyMom m hm f)) = _
  rw [hpost, FourierTransform.fourierInv_fourier_eq]

private theorem spatialCoordinateDeriv_cauchyField (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (i : Fin 3) (x : Momentum) :
    PauliJordan.spatialCoordinateDeriv i (cauchyField m hm f) x =
      pd i.succ (classicalWave m hm f) (spacetimePoint 0 x) := by
  have hfun : (cauchyField m hm f : Momentum → ℝ) =
      fun y => classicalWave m hm f (spacetimePoint 0 y) :=
    funext (cauchyField_apply m hm f)
  have hdiff := ((contDiff_classicalWave m hm f).differentiable (by simp)
    (spacetimePoint 0 x)).hasFDerivAt
  let emb : Momentum →L[ℝ] MinkowskiSpace :=
    { toFun := fun y => Fin.cons 0 (WithLp.ofLp y)
      map_add' := fun a b => by ext j; refine Fin.cases ?_ (fun k => rfl) j; simp
      map_smul' := fun r a => by ext j; refine Fin.cases ?_ (fun k => rfl) j; simp
      cont := continuous_pi fun j => Fin.cases continuous_const
        (fun k => PiLp.continuous_apply 2 _ k) j }
  have hcomp := hdiff.comp x emb.hasFDerivAt
  have hfderiv : fderiv ℝ (cauchyField m hm f : Momentum → ℝ) x =
      (fderiv ℝ (classicalWave m hm f) (spacetimePoint 0 x)).comp emb := by
    rw [hfun]
    change fderiv ℝ (classicalWave m hm f ∘ spacetimePoint 0) x = _
    rw [hcomp.fderiv]
  change fderiv ℝ (cauchyField m hm f : Momentum → ℝ) x (EuclideanSpace.single i (1 : ℝ)) = _
  rw [hfderiv, ContinuousLinearMap.comp_apply, pd]
  congr 1
  ext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [emb]
  · by_cases hki : k = i
    · subst hki; simp [emb, Pi.single_eq_same]
    · simp [emb, hki, Pi.single_eq_of_ne ((Fin.succ_injective _).ne hki)]

private theorem massShellRestrictionFn_eq_of_cauchy (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (p : Momentum) :
    massShellRestrictionFn m hm f p =
      (canonicalWaveScale : ℂ) *
        (PauliJordan.spatialInverseFourier (cauchyMom m hm f) p -
          2 * (Real.pi : ℂ) * Complex.I * (onShellEnergy m hm p : ℂ) *
            PauliJordan.spatialInverseFourier (cauchyField m hm f) p) := by
  rw [spatialInverseFourier_cauchyMom, spatialInverseFourier_cauchyField,
    cauchyMomFourier_apply, cauchyFieldFourier_apply]
  have hw_ne : (onShellEnergy m hm p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm p).ne'
  have hsc_sq : (canonicalWaveScale : ℂ) * (canonicalWaveScale : ℂ) * (2 * (Real.pi : ℂ)) = 1 := by
    unfold canonicalWaveScale
    have hpi : 0 < 2 * Real.pi := by positivity
    have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt hpi.le
    have hne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpi).ne'
    have hsqC : (Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) = 2 * (Real.pi : ℂ) := by
      exact_mod_cast hsq
    push_cast
    rw [← hsqC]
    field_simp [hne]
  have hterm : 2 * (Real.pi : ℂ) * Complex.I * (onShellEnergy m hm p : ℂ) *
      ((((canonicalWaveScale / 2 : ℝ) * (onShellEnergy m hm p)⁻¹ : ℝ) : ℂ) * (-Complex.I) *
        (starRingEnd ℂ (massShellRestrictionFn m hm f (-p)) -
          massShellRestrictionFn m hm f p)) =
      (canonicalWaveScale : ℂ) * (Real.pi : ℂ) *
        (starRingEnd ℂ (massShellRestrictionFn m hm f (-p)) -
          massShellRestrictionFn m hm f p) := by
    push_cast
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (onShellEnergy m hm p : ℂ) *
        (((canonicalWaveScale : ℂ) / 2) * (onShellEnergy m hm p : ℂ)⁻¹ * (-Complex.I) *
          (starRingEnd ℂ (massShellRestrictionFn m hm f (-p)) -
            massShellRestrictionFn m hm f p)) =
        (canonicalWaveScale : ℂ) * (Real.pi : ℂ) * (-(Complex.I ^ 2)) *
          ((onShellEnergy m hm p : ℂ) * (onShellEnergy m hm p : ℂ)⁻¹) *
          (starRingEnd ℂ (massShellRestrictionFn m hm f (-p)) -
            massShellRestrictionFn m hm f p) by ring]
    rw [Complex.I_sq, mul_inv_cancel₀ hw_ne]
    ring
  have hcalc : (canonicalWaveScale : ℂ) *
      (((canonicalWaveScale * Real.pi : ℝ) : ℂ) *
          (starRingEnd ℂ (massShellRestrictionFn m hm f (-p)) + massShellRestrictionFn m hm f p) -
        2 * (Real.pi : ℂ) * Complex.I * (onShellEnergy m hm p : ℂ) *
          ((((canonicalWaveScale / 2 : ℝ) * (onShellEnergy m hm p)⁻¹ : ℝ) : ℂ) * (-Complex.I) *
            (starRingEnd ℂ (massShellRestrictionFn m hm f (-p)) -
              massShellRestrictionFn m hm f p))) =
      ((canonicalWaveScale : ℂ) * (canonicalWaveScale : ℂ) * (2 * (Real.pi : ℂ))) *
        massShellRestrictionFn m hm f p := by
    rw [hterm]
    push_cast
    ring
  rw [hcalc, hsc_sq, one_mul]

private theorem norm_massShellRestriction_sq_eq_cauchy (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    ‖massShellRestriction m hm f‖ ^ 2 =
      (1 / (4 * Real.pi)) *
        (∫ p : Momentum, ‖PauliJordan.spatialInverseFourier (cauchyMom m hm f) p‖ ^ 2 /
          onShellEnergy m hm p) +
      Real.pi *
        (∫ p : Momentum, onShellEnergy m hm p *
          ‖PauliJordan.spatialInverseFourier (cauchyField m hm f) p‖ ^ 2) := by
  let momH := PauliJordan.spatialInverseFourier (cauchyMom m hm f)
  let fldH := PauliJordan.spatialInverseFourier (cauchyField m hm f)
  have hnorm_lhs : ‖massShellRestriction m hm f‖ ^ 2 =
      ∫ p : Momentum, (1 / (2 * onShellEnergy m hm p)) * ‖massShellRestrictionFn m hm f p‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    let u : Lp ℂ 2 (massShellMeasure m hm) := massShellRestriction m hm f
    have hinner : inner ℂ (massShellRestriction m hm f) (massShellRestriction m hm f) =
        ∫ p : Momentum, inner ℂ (u p) (u p) ∂(massShellMeasure m hm) :=
      MeasureTheory.L2.inner_def (𝕜 := ℂ) u u
    rw [hinner]
    have hfun : (fun p : Momentum => inner ℂ (u p) (u p)) =ᵐ[massShellMeasure m hm]
        fun p : Momentum => ((‖massShellRestrictionFn m hm f p‖ ^ 2 : ℝ) : ℂ) := by
      filter_upwards [(massShellRestrictionFn_memLp m hm f).coeFn_toLp] with p hp
      have hpu : u p = massShellRestrictionFn m hm f p := hp
      rw [hpu, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    rw [integral_congr_ae hfun, PauliJordan.integral_massShell_eq_density]
    have hreal : (fun p : Momentum => (1 / (2 * onShellEnergy m hm p) : ℝ) •
        ((‖massShellRestrictionFn m hm f p‖ ^ 2 : ℝ) : ℂ)) =
        fun p => (((1 / (2 * onShellEnergy m hm p)) *
          ‖massShellRestrictionFn m hm f p‖ ^ 2 : ℝ) : ℂ) := by
      funext p; rw [Complex.real_smul, Complex.ofReal_mul]
    rw [hreal, integral_complex_ofReal]
    exact Complex.ofReal_re _
  have hsc_sq : canonicalWaveScale ^ 2 = 1 / (2 * Real.pi) := by
    unfold canonicalWaveScale
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hpt (p : Momentum) :
      (1 / (2 * onShellEnergy m hm p)) * ‖massShellRestrictionFn m hm f p‖ ^ 2 =
        (1 / (4 * Real.pi)) * (‖momH p‖ ^ 2 / onShellEnergy m hm p) +
        Real.pi * (onShellEnergy m hm p * ‖fldH p‖ ^ 2) -
        (momH p * starRingEnd ℂ (fldH p)).im := by
    rw [massShellRestrictionFn_eq_of_cauchy]
    change (1 / (2 * onShellEnergy m hm p)) *
        ‖(canonicalWaveScale : ℂ) *
          (momH p - 2 * (Real.pi : ℂ) * Complex.I * (onShellEnergy m hm p : ℂ) * fldH p)‖ ^ 2 = _
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hsc_sq]
    have hdiff_sq :
        ‖momH p - 2 * (Real.pi : ℂ) * Complex.I * (onShellEnergy m hm p : ℂ) * fldH p‖ ^ 2 =
          ‖momH p‖ ^ 2 + (2 * Real.pi * onShellEnergy m hm p) ^ 2 * ‖fldH p‖ ^ 2 -
            4 * Real.pi * onShellEnergy m hm p * (momH p * starRingEnd ℂ (fldH p)).im := by
      have hsq_eq (a b : ℂ) : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (a * starRingEnd ℂ b).re := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.conj_re, Complex.conj_im]
        ring
      rw [hsq_eq]
      have hbnorm : ‖2 * (Real.pi : ℂ) * Complex.I * (onShellEnergy m hm p : ℂ) * fldH p‖ ^ 2 =
          (2 * Real.pi * onShellEnergy m hm p) ^ 2 * ‖fldH p‖ ^ 2 := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          Real.norm_of_nonneg (onShellEnergy_pos m hm p).le]
        ring
      have hcross : (momH p * starRingEnd ℂ
            (2 * (Real.pi : ℂ) * Complex.I * (onShellEnergy m hm p : ℂ) * fldH p)).re =
          2 * Real.pi * onShellEnergy m hm p * (momH p * starRingEnd ℂ (fldH p)).im := by
        rw [map_mul, map_mul, map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
          Complex.conj_ofReal]
        have hre : momH p * (2 * (Real.pi : ℂ) * -Complex.I * (onShellEnergy m hm p : ℂ) *
              starRingEnd ℂ (fldH p)) =
            ((2 * Real.pi * onShellEnergy m hm p : ℝ) : ℂ) *
              (-Complex.I * (momH p * starRingEnd ℂ (fldH p))) := by push_cast; ring
        rw [hre, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
      rw [hbnorm, hcross]
      ring
    rw [hdiff_sq]
    have hw_ne : onShellEnergy m hm p ≠ 0 := (onShellEnergy_pos m hm p).ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hw_ne, hpi_ne]
    ring
  have hInt1 : Integrable (fun p : Momentum => ‖momH p‖ ^ 2 / onShellEnergy m hm p) := by
    have hsq : Integrable (fun p : Momentum => ‖momH p‖ ^ 2) := by
      have hp := (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
        (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap momH) momH).integrable
          (μ := volume)
      exact (Complex.reCLM.integrable_comp hp).congr (ae_of_all _ fun p => by
        change (starRingEnd ℂ (momH p) * momH p).re = ‖momH p‖ ^ 2
        rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re])
    refine (hsq.const_mul m⁻¹).mono'
      ((momH.continuous.norm.pow 2).div (onShellEnergy_contDiff m hm).continuous
        (fun p => (onShellEnergy_pos m hm p).ne')).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (onShellEnergy_pos m hm p).le),
      div_eq_inv_mul]
    have hle : m ≤ onShellEnergy m hm p := by
      unfold onShellEnergy
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg ‖p‖))
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hm hle) (sq_nonneg _)
  have hInt2 : Integrable (fun p : Momentum => onShellEnergy m hm p * ‖fldH p‖ ^ 2) := by
    have hp := (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
      (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap
        (PauliJordan.energyMultiplier m hm fldH))
      fldH).integrable (μ := volume)
    exact (Complex.reCLM.integrable_comp hp).congr (ae_of_all _ fun p => by
      change (starRingEnd ℂ (PauliJordan.energyMultiplier m hm fldH p) * fldH p).re =
        onShellEnergy m hm p * ‖fldH p‖ ^ 2
      rw [PauliJordan.energyMultiplier_apply, map_mul, Complex.conj_ofReal, mul_assoc,
        Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re])
  have hInt3 : Integrable (fun p : Momentum => (momH p * starRingEnd ℂ (fldH p)).im) := by
    have hp := (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
      momH (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap fldH)).integrable
        (μ := volume)
    exact (Complex.imCLM.integrable_comp hp).congr (ae_of_all _ fun _ => rfl)
  have hodd : ∫ p : Momentum, (momH p * starRingEnd ℂ (fldH p)).im = 0 := by
    have hneg (p : Momentum) :
        (momH (-p) * starRingEnd ℂ (fldH (-p))).im = -(momH p * starRingEnd ℂ (fldH p)).im := by
      dsimp only [momH, fldH]
      rw [PauliJordan.spatialInverseFourier_neg, PauliJordan.spatialInverseFourier_neg,
        Complex.conj_conj, ← Complex.conj_im, map_mul, Complex.conj_conj]
    have heq : ∫ p : Momentum, (momH p * starRingEnd ℂ (fldH p)).im =
        -(∫ p : Momentum, (momH p * starRingEnd ℂ (fldH p)).im) := by
      calc ∫ p : Momentum, (momH p * starRingEnd ℂ (fldH p)).im
          = ∫ p : Momentum, (momH (-p) * starRingEnd ℂ (fldH (-p))).im :=
            (MeasureTheory.integral_neg_eq_self _ volume).symm
        _ = ∫ p : Momentum, -((momH p * starRingEnd ℂ (fldH p)).im) :=
            integral_congr_ae (ae_of_all _ hneg)
        _ = -(∫ p : Momentum, (momH p * starRingEnd ℂ (fldH p)).im) := integral_neg _
    linarith
  rw [hnorm_lhs]
  have hfun : (fun p : Momentum =>
      (1 / (2 * onShellEnergy m hm p)) * ‖massShellRestrictionFn m hm f p‖ ^ 2) =
      fun p =>
        ((1 / (4 * Real.pi)) * (‖momH p‖ ^ 2 / onShellEnergy m hm p) +
          Real.pi * (onShellEnergy m hm p * ‖fldH p‖ ^ 2)) -
        (momH p * starRingEnd ℂ (fldH p)).im := funext hpt
  have hInt1' : Integrable (fun p : Momentum =>
      (1 / (4 * Real.pi)) * (‖momH p‖ ^ 2 / onShellEnergy m hm p)) := hInt1.const_mul _
  have hInt2' : Integrable (fun p : Momentum =>
      Real.pi * (onShellEnergy m hm p * ‖fldH p‖ ^ 2)) := hInt2.const_mul _
  have hInt12 : Integrable (fun p : Momentum =>
      (1 / (4 * Real.pi)) * (‖momH p‖ ^ 2 / onShellEnergy m hm p) +
        Real.pi * (onShellEnergy m hm p * ‖fldH p‖ ^ 2)) := hInt1'.add hInt2'
  rw [hfun, integral_sub hInt12 hInt3, hodd, sub_zero, integral_add hInt1' hInt2',
    integral_const_mul, integral_const_mul]

private def spatialCoordMul (i : Fin 3) :
    PauliJordan.SpatialSchwartz →L[ℝ] PauliJordan.SpatialSchwartz :=
  SchwartzMap.smulLeftCLM ℝ (fun x : Momentum => x i)

private theorem spatialCoordMul_apply (i : Fin 3) (h : PauliJordan.SpatialSchwartz) (x : Momentum) :
    spatialCoordMul i h x = x i * h x := by
  have htg : (fun y : Momentum => y i).HasTemperateGrowth :=
    (EuclideanSpace.proj i).hasTemperateGrowth
  simp only [spatialCoordMul, SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul]

private theorem lineDeriv_spatialInverseFourier (i : Fin 3) (h : PauliJordan.SpatialSchwartz)
    (p : Momentum) :
    fderiv ℝ (PauliJordan.spatialInverseFourier h : Momentum → ℂ) p
        (EuclideanSpace.single i (1 : ℝ)) =
      (2 * (Real.pi : ℂ) * Complex.I) *
        PauliJordan.spatialInverseFourier (spatialCoordMul i h) p := by
  let g : SchwartzMap Momentum ℂ := PauliJordan.spatialInverseFourier h
  let e : Momentum := EuclideanSpace.single i (1 : ℝ)
  have hg_tg : (fun x : Momentum => inner ℝ x e).HasTemperateGrowth :=
    ((innerSL ℝ).flip e).hasTemperateGrowth
  let negE : Momentum ≃L[ℝ] Momentum :=
    (LinearIsometryEquiv.neg ℝ (E := Momentum)).toContinuousLinearEquiv
  let hNeg : SchwartzMap Momentum ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ negE
      (SchwartzMap.postcompCLM Complex.ofRealCLM (spatialCoordMul i h))
  have hinv_g (x : Momentum) :
      FourierTransform.fourierInv g x =
        SchwartzMap.postcompCLM Complex.ofRealCLM h (-x) := by
    have h1 : FourierTransform.fourierInv g x = FourierTransform.fourier g (-x) := by
      simp only [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq',
        Real.fourier_eq']
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      simp only [inner_neg_right]
      have heq : (-2 * Real.pi * -inner ℝ y x) = 2 * Real.pi * inner ℝ y x := by ring
      rw [heq]
    rw [h1]
    change FourierTransform.fourier
      (FourierTransform.fourierInv (SchwartzMap.postcompCLM Complex.ofRealCLM h)) (-x) = _
    rw [FourierTransform.fourier_fourierInv_eq]
  have hinv_eq : FourierTransform.fourierInv (LineDeriv.lineDerivOp e g) =
      (2 * (Real.pi : ℂ) * Complex.I) • hNeg := by
    ext x
    rw [SchwartzMap.fourierInv_lineDerivOp_eq]
    simp only [SchwartzMap.smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg_tg, smul_eq_mul]
    have hinner : inner ℝ x e = x i := by
      simpa only [e, one_mul, conj_trivial] using EuclideanSpace.inner_single_right i (1 : ℝ) x
    have hneg_val : hNeg x = ((spatialCoordMul i h (-x) : ℝ) : ℂ) := rfl
    rw [hinner, hinv_g, hneg_val, spatialCoordMul_apply, Complex.real_smul]
    change -(2 * (Real.pi : ℂ) * Complex.I) * ((x i : ℂ) * (h (-x) : ℂ)) =
      (2 * (Real.pi : ℂ) * Complex.I) * ((((-x) i * h (-x) : ℝ) : ℂ))
    simp only [PiLp.neg_apply, Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  have hf_eq := congrArg (fun q : SchwartzMap Momentum ℂ => FourierTransform.fourier q p) hinv_eq
  rw [FourierTransform.fourier_fourierInv_eq, FourierTransform.fourier_smul,
    SchwartzMap.smul_apply] at hf_eq
  have hfn : FourierTransform.fourier hNeg p =
      PauliJordan.spatialInverseFourier (spatialCoordMul i h) p := by
    have hfun : (hNeg : Momentum → ℂ) =
        (SchwartzMap.postcompCLM Complex.ofRealCLM (spatialCoordMul i h)) ∘
          (LinearIsometryEquiv.neg ℝ (E := Momentum)) := by funext x; rfl
    rw [SchwartzMap.fourier_coe]
    change _ = FourierTransform.fourierInv
      (SchwartzMap.postcompCLM Complex.ofRealCLM (spatialCoordMul i h)) p
    rw [SchwartzMap.fourierInv_coe, hfun, Real.fourier_comp_linearIsometry]
    simp only [Real.fourier_eq', Real.fourierInv_eq', LinearIsometryEquiv.coe_neg, inner_neg_right]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp only
    have heq : (-2 * Real.pi * -inner ℝ v p) = 2 * Real.pi * inner ℝ v p := by ring
    rw [heq]
  rw [hfn] at hf_eq
  simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul] using hf_eq

private theorem spatial_boost_moment_plancherel (h : PauliJordan.SpatialSchwartz) :
    Real.pi * ∫ x : Momentum, x 0 * (h x) ^ 2 =
      (1 / 2 : ℝ) * (∫ p : Momentum,
        starRingEnd ℂ (PauliJordan.spatialInverseFourier h p) *
          fderiv ℝ (PauliJordan.spatialInverseFourier h : Momentum → ℂ) p
            (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).im := by
  have hfun : (fun p : Momentum =>
      starRingEnd ℂ (PauliJordan.spatialInverseFourier h p) *
        fderiv ℝ (PauliJordan.spatialInverseFourier h : Momentum → ℂ) p
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) =
      fun p => (2 * (Real.pi : ℂ) * Complex.I) *
        (starRingEnd ℂ (PauliJordan.spatialInverseFourier h p) *
          PauliJordan.spatialInverseFourier (spatialCoordMul 0 h) p) := by
    funext p
    rw [lineDeriv_spatialInverseFourier]
    ring
  rw [hfun, integral_const_mul, schwartz_plancherel_spatial]
  have hreal : (∫ x : Momentum, h x * spatialCoordMul 0 h x) =
      ∫ x : Momentum, x 0 * (h x) ^ 2 := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [spatialCoordMul_apply]; ring
  rw [hreal]
  have him : ((2 * (Real.pi : ℂ) * Complex.I) *
      ((∫ x : Momentum, x 0 * (h x) ^ 2 : ℝ) : ℂ)).im =
      2 * Real.pi * ∫ x : Momentum, x 0 * (h x) ^ 2 := by
    have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := rfl
    rw [h2]
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, zero_add, mul_one]
  rw [him]
  ring

private theorem integrable_x0_mul_schwartz_sq (h : PauliJordan.SpatialSchwartz) :
    Integrable (fun x : Momentum => x 0 * (h x) ^ 2) := by
  have hp := (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) (spatialCoordMul 0 h) h).integrable
    (μ := volume)
  refine hp.congr (ae_of_all _ fun x => ?_)
  change spatialCoordMul 0 h x * h x = x 0 * (h x) ^ 2
  rw [spatialCoordMul_apply]; ring

private theorem integrable_classicalWaveStressEnergy_x0 (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) :
    Integrable (fun x : Momentum =>
      x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0) := by
  have hfun : (fun x : Momentum =>
      x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0) =
      fun x => (1 / 2 : ℝ) *
        (x 0 * (cauchyMom m hm f x) ^ 2 +
          x 0 * (PauliJordan.spatialCoordinateDeriv 0 (cauchyField m hm f) x) ^ 2 +
          x 0 * (PauliJordan.spatialCoordinateDeriv 1 (cauchyField m hm f) x) ^ 2 +
          x 0 * (PauliJordan.spatialCoordinateDeriv 2 (cauchyField m hm f) x) ^ 2 +
          (2 * Real.pi * m) ^ 2 * (x 0 * (cauchyField m hm f x) ^ 2)) := by
    funext x
    have hpd1 : pd 1 (classicalWave m hm f) (spacetimePoint 0 x) =
        PauliJordan.spatialCoordinateDeriv 0 (cauchyField m hm f) x :=
      (spatialCoordinateDeriv_cauchyField m hm f 0 x).symm
    have hpd2 : pd 2 (classicalWave m hm f) (spacetimePoint 0 x) =
        PauliJordan.spatialCoordinateDeriv 1 (cauchyField m hm f) x :=
      (spatialCoordinateDeriv_cauchyField m hm f 1 x).symm
    have hpd3 : pd 3 (classicalWave m hm f) (spacetimePoint 0 x) =
        PauliJordan.spatialCoordinateDeriv 2 (cauchyField m hm f) x :=
      (spatialCoordinateDeriv_cauchyField m hm f 2 x).symm
    rw [classicalWaveStressEnergy_zero_zero_eq, ← cauchyMom_apply, ← cauchyField_apply,
      hpd1, hpd2, hpd3]
    ring
  rw [hfun]
  exact (((((integrable_x0_mul_schwartz_sq (cauchyMom m hm f)).add
    (integrable_x0_mul_schwartz_sq (PauliJordan.spatialCoordinateDeriv 0 (cauchyField m hm f)))).add
    (integrable_x0_mul_schwartz_sq (PauliJordan.spatialCoordinateDeriv 1 (cauchyField m hm f)))).add
    (integrable_x0_mul_schwartz_sq (PauliJordan.spatialCoordinateDeriv 2 (cauchyField m hm f)))).add
    ((integrable_x0_mul_schwartz_sq (cauchyField m hm f)).const_mul _)).const_mul _

private theorem hasDerivAt_onShellEnergy_x0 (m : ℝ) (hm : 0 < m) (p : Momentum) :
    HasDerivAt (fun s : ℝ => onShellEnergy m hm (p + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
      (p 0 / onShellEnergy m hm p) 0 := by
  have hsq_fn : (fun s : ℝ => ‖p + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ^ 2 + m ^ 2) =
      fun s => (p 0 + s) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 + m ^ 2 := by
    funext s
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, sq_abs]
    simp
  have hd_sq : HasDerivAt (fun s : ℝ => (p 0 + s) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 + m ^ 2)
      (2 * p 0) 0 := by
    have h1 := (((hasDerivAt_id' (0 : ℝ)).const_add (p 0)).pow 2).add_const
      ((p 1) ^ 2 + (p 2) ^ 2 + m ^ 2)
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun s => by
      dsimp only [Pi.pow_apply]; ring)).congr_deriv ?_
    ring
  have hpos : (p 0 + 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 + m ^ 2 ≠ 0 := by positivity
  have hsqrt := hd_sq.sqrt hpos
  have hsq0 : Real.sqrt ((p 0 + 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 + m ^ 2) =
      onShellEnergy m hm p := by
    unfold onShellEnergy
    congr 1
    simpa only [zero_smul, add_zero] using (congrFun hsq_fn 0).symm
  rw [hsq0] at hsqrt
  refine (hsqrt.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · change Real.sqrt (‖p + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ^ 2 + m ^ 2) = _
    rw [congrFun hsq_fn s]
  · field_simp [(onShellEnergy_pos m hm p).ne']

private theorem massShellRestrictionFn_boostDerivTestFn_eq (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (p : Momentum) :
    massShellRestrictionFn m hm (boostDerivTestFn f) p =
      -((onShellEnergy m hm p : ℝ) : ℂ) *
        fderiv ℝ (massShellRestrictionSchwartz m hm f : Momentum → ℂ) p
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
  have hboost_eq : massShellRestrictionFn m hm (boostDerivTestFn f) p =
      -(fderiv ℝ (FourierTransform.fourierInv (toComplexSchwartz f) : Position → ℂ)
        (massShellEmbed m hm p) (WithLp.toLp 2 ![p 0, onShellEnergy m hm p, 0, 0])) := by
    have hchain (μ ν : Fin 4) (hμν : μ ≠ ν) (ξ : Position) :
        FourierTransform.fourierInv (toComplexSchwartz (coordMul μ (PauliJordan.coordinateDeriv ν f))) ξ =
          -(ξ ν : ℂ) * fderiv ℝ (FourierTransform.fourierInv (toComplexSchwartz f) : Position → ℂ) ξ
            (EuclideanSpace.single μ (1 : ℝ)) := by
      let g : SchwartzMap Position ℂ := FourierTransform.fourierInv (toComplexSchwartz f)
      let eμ : Position := EuclideanSpace.single μ (1 : ℝ)
      let eν : Position := EuclideanSpace.single ν (1 : ℝ)
      have hg_tg : (fun x : Position => inner ℝ x eμ).HasTemperateGrowth :=
        ((innerSL ℝ).flip eμ).hasTemperateGrowth
      have hg_tgν : (fun x : Position => inner ℝ x eν).HasTemperateGrowth :=
        ((innerSL ℝ).flip eν).hasTemperateGrowth
      have hlin (q : SchwartzSpace4) :
          fderiv ℝ (FourierTransform.fourierInv (toComplexSchwartz q) : Position → ℂ) ξ eμ =
            (2 * (Real.pi : ℂ) * Complex.I) *
              FourierTransform.fourierInv (toComplexSchwartz (coordMul μ q)) ξ := by
        let negE : Position ≃L[ℝ] Position :=
          (LinearIsometryEquiv.neg ℝ (E := Position)).toContinuousLinearEquiv
        let hNeg : SchwartzMap Position ℂ :=
          SchwartzMap.compCLMOfContinuousLinearEquiv ℂ negE (toComplexSchwartz (coordMul μ q))
        have hinv_q (x : Position) :
            FourierTransform.fourierInv (FourierTransform.fourierInv (toComplexSchwartz q)) x =
              toComplexSchwartz q (-x) := by
          have h1 : FourierTransform.fourierInv (FourierTransform.fourierInv (toComplexSchwartz q)) x =
              FourierTransform.fourier (FourierTransform.fourierInv (toComplexSchwartz q)) (-x) := by
            simp only [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq',
              Real.fourier_eq']
            refine integral_congr_ae (ae_of_all _ fun y => ?_)
            dsimp only
            simp only [inner_neg_right]
            have heq : (-2 * Real.pi * -inner ℝ y x) = 2 * Real.pi * inner ℝ y x := by ring
            rw [heq]
          rw [h1, FourierTransform.fourier_fourierInv_eq]
        have hinv_eq : FourierTransform.fourierInv
              (LineDeriv.lineDerivOp eμ (FourierTransform.fourierInv (toComplexSchwartz q))) =
            (2 * (Real.pi : ℂ) * Complex.I) • hNeg := by
          ext x
          rw [SchwartzMap.fourierInv_lineDerivOp_eq]
          simp only [SchwartzMap.smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg_tg, smul_eq_mul]
          have hinner : inner ℝ x eμ = x μ := by
            simpa only [eμ, one_mul, conj_trivial] using EuclideanSpace.inner_single_right μ (1 : ℝ) x
          have hneg_val : hNeg x = ((coordMul μ q (-x) : ℝ) : ℂ) := rfl
          rw [hinner, hinv_q, hneg_val, coordMul_apply, Complex.real_smul]
          change -(2 * (Real.pi : ℂ) * Complex.I) * ((x μ : ℂ) * (q (-x) : ℂ)) =
            (2 * (Real.pi : ℂ) * Complex.I) * ((((-x) μ * q (-x) : ℝ) : ℂ))
          simp only [PiLp.neg_apply, Complex.ofReal_mul, Complex.ofReal_neg]
          ring
        have hf_eq := congrArg (fun r : SchwartzMap Position ℂ => FourierTransform.fourier r ξ) hinv_eq
        rw [FourierTransform.fourier_fourierInv_eq, FourierTransform.fourier_smul,
          SchwartzMap.smul_apply] at hf_eq
        have hfn : FourierTransform.fourier hNeg ξ =
            FourierTransform.fourierInv (toComplexSchwartz (coordMul μ q)) ξ := by
          have hfun : (hNeg : Position → ℂ) =
              (toComplexSchwartz (coordMul μ q)) ∘ (LinearIsometryEquiv.neg ℝ (E := Position)) := by
            funext x; rfl
          rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, hfun,
            Real.fourier_comp_linearIsometry]
          simp only [Real.fourier_eq', Real.fourierInv_eq', LinearIsometryEquiv.coe_neg, inner_neg_right]
          refine integral_congr_ae (ae_of_all _ fun v => ?_)
          dsimp only
          have heq : (-2 * Real.pi * -inner ℝ v ξ) = 2 * Real.pi * inner ℝ v ξ := by ring
          rw [heq]
        rw [hfn] at hf_eq
        simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul] using hf_eq
      have hlin' := hlin (PauliJordan.coordinateDeriv ν f)
      have hfun : (FourierTransform.fourierInv (toComplexSchwartz (PauliJordan.coordinateDeriv ν f)) :
            Position → ℂ) =
          fun ζ => (-(2 * (Real.pi : ℂ) * Complex.I) * (ζ ν : ℂ)) * g ζ := by
        funext ζ
        change FourierTransform.fourierInv (toComplexSchwartz (LineDeriv.lineDerivOp eν f)) ζ = _
        rw [PauliJordan.toComplex_lineDeriv, SchwartzMap.fourierInv_lineDerivOp_eq]
        simp only [SchwartzMap.smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg_tgν, smul_eq_mul]
        have hinner : inner ℝ ζ eν = ζ ν := by
          simpa only [eν, one_mul, conj_trivial] using EuclideanSpace.inner_single_right ν (1 : ℝ) ζ
        rw [hinner, Complex.real_smul, ← mul_assoc]
      have hfd : fderiv ℝ (FourierTransform.fourierInv
            (toComplexSchwartz (PauliJordan.coordinateDeriv ν f)) : Position → ℂ) ξ eμ =
          (-(2 * (Real.pi : ℂ) * Complex.I) * (ξ ν : ℂ)) * fderiv ℝ (g : Position → ℂ) ξ eμ := by
        rw [hfun]
        have hd1 : HasFDerivAt (fun ζ : Position => -(2 * (Real.pi : ℂ) * Complex.I) * (ζ ν : ℂ))
            ((-(2 * (Real.pi : ℂ) * Complex.I)) •
              (Complex.ofRealCLM.comp (EuclideanSpace.proj ν))) ξ :=
          ((Complex.ofRealCLM.comp (EuclideanSpace.proj ν)).hasFDerivAt).const_mul _
        have hd2 : HasFDerivAt (g : Position → ℂ) (fderiv ℝ (g : Position → ℂ) ξ) ξ :=
          (g.smooth'.differentiable (by simp) ξ).hasFDerivAt
        have hm' := congrArg (fun L : Position →L[ℝ] ℂ => L eμ) (hd1.mul hd2).fderiv
        change fderiv ℝ (fun ζ : Position => -(2 * (Real.pi : ℂ) * Complex.I) * (ζ ν : ℂ) * g ζ)
            ξ eμ =
          (-(2 * (Real.pi : ℂ) * Complex.I) * (ξ ν : ℂ)) * fderiv ℝ (g : Position → ℂ) ξ eμ +
          g ξ * ((-(2 * (Real.pi : ℂ) * Complex.I)) * ((eμ ν : ℝ) : ℂ)) at hm'
        have heμ : eμ ν = 0 := by simp [eμ, hμν.symm]
        rw [heμ] at hm'
        simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hm'
      rw [hfd] at hlin'
      have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
          Complex.I_ne_zero
      apply mul_left_cancel₀ hc
      linear_combination -hlin'
    have htoC : toComplexSchwartz (boostDerivTestFn f) =
        toComplexSchwartz (coordMul 1 (PauliJordan.coordinateDeriv 0 f)) +
          toComplexSchwartz (coordMul 0 (PauliJordan.coordinateDeriv 1 f)) := by
      ext x
      change ((coordMul 1 (PauliJordan.coordinateDeriv 0 f) x +
        coordMul 0 (PauliJordan.coordinateDeriv 1 f) x : ℝ) : ℂ) = _
      rw [Complex.ofReal_add]; rfl
    unfold massShellRestrictionFn
    rw [htoC, FourierTransform.fourierInv_add, SchwartzMap.add_apply,
      hchain 1 0 (by decide), hchain 0 1 (by decide)]
    have hv : (WithLp.toLp 2 ![p 0, onShellEnergy m hm p, 0, 0] : Position) =
        (massShellEmbed m hm p 1) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
          (massShellEmbed m hm p 0) • EuclideanSpace.single (1 : Fin 4) (1 : ℝ) := by
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;> simp [massShellEmbed]
    rw [hv, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    ring
  have hω_deriv := hasDerivAt_onShellEnergy_x0 m hm p
  have hemb_deriv : HasDerivAt
      (fun s : ℝ => massShellEmbed m hm (p + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
      ((onShellEnergy m hm p)⁻¹ • WithLp.toLp 2 ![p 0, onShellEnergy m hm p, 0, 0]) 0 := by
    have hpi : HasDerivAt
        (fun s : ℝ => WithLp.ofLp (massShellEmbed m hm
          (p + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))))
        ![p 0 / onShellEnergy m hm p, 1, 0, 0] 0 := by
      rw [hasDerivAt_pi]
      intro j
      fin_cases j
      · exact hω_deriv
      · change HasDerivAt (fun s : ℝ => p 0 + s * 1) 1 0
        simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_add (p 0)
      · change HasDerivAt (fun s : ℝ => p 1 + s * 0) 0 0
        simpa only [mul_zero, add_zero] using hasDerivAt_const (0 : ℝ) (p 1)
      · change HasDerivAt (fun s : ℝ => p 2 + s * 0) 0 0
        simpa only [mul_zero, add_zero] using hasDerivAt_const (0 : ℝ) (p 2)
    have hcomp := ((WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt).comp_hasDerivAt 0 hpi
    refine hcomp.congr_deriv ?_
    apply WithLp.ofLp_injective 2
    ext j
    fin_cases j <;> simp [div_eq_inv_mul, (onShellEnergy_pos m hm p).ne']
  have hcomp_deriv : HasDerivAt
      (fun s : ℝ => massShellRestrictionSchwartz m hm f
        (p + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
      (fderiv ℝ (FourierTransform.fourierInv (toComplexSchwartz f) : Position → ℂ)
        (massShellEmbed m hm p)
        ((onShellEnergy m hm p)⁻¹ • WithLp.toLp 2 ![p 0, onShellEnergy m hm p, 0, 0])) 0 := by
    have hf := ((FourierTransform.fourierInv (toComplexSchwartz f)).smooth'.differentiable
      (by simp) (massShellEmbed m hm p)).hasFDerivAt
    have h0 : massShellEmbed m hm (p + (0 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
        massShellEmbed m hm p := by simp
    rw [← h0] at hf
    have hc := hf.comp_hasDerivAt 0 hemb_deriv
    rw [h0] at hc
    refine hc.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    dsimp only [Function.comp_apply]
    rw [massShellRestrictionSchwartz_eq]; rfl
  have hsch_deriv : HasDerivAt
      (fun s : ℝ => massShellRestrictionSchwartz m hm f
        (p + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
      (fderiv ℝ (massShellRestrictionSchwartz m hm f : Momentum → ℂ) p
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) 0 := by
    have hf := ((massShellRestrictionSchwartz m hm f).smooth'.differentiable (by simp) p).hasFDerivAt
    have h0 : p + (0 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) = p := by simp
    rw [← h0] at hf
    have hr : HasDerivAt (fun s : ℝ => p + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add p).congr_deriv
        (one_smul ℝ _)
    have hc := hf.comp_hasDerivAt 0 hr
    rw [h0] at hc
    exact hc
  have hfd_eq := hsch_deriv.unique hcomp_deriv
  rw [map_smul, Complex.real_smul] at hfd_eq
  rw [hboost_eq, hfd_eq]
  have hw_ne : (onShellEnergy m hm p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm p).ne'
  push_cast
  field_simp [hw_ne]

private theorem cutWedge_sub_cutLeftWedge_zero_eq_boost (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) :
    cutWedgeModularEnergy m hm 0 f - cutLeftWedgeModularEnergy m hm 0 f =
      wedgeCoherentModularEnergy m hm f := by
  have hfull_eq : cutWedgeModularEnergy m hm 0 f - cutLeftWedgeModularEnergy m hm 0 f =
      2 * Real.pi * ∫ x : Momentum,
        x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0 := by
    unfold cutWedgeModularEnergy cutLeftWedgeModularEnergy rightHalfSpace leftHalfSpace
    simp only [Pi.zero_apply, sub_zero, zero_sub]
    have hdisj : Disjoint {x : Momentum | (0 : ℝ) < x 0} {x : Momentum | x 0 < (0 : ℝ)} :=
      Set.disjoint_left.mpr fun x h1 h2 => by
        change 0 < x 0 at h1
        change x 0 < 0 at h2
        linarith
    have hmeas1 : MeasurableSet {x : Momentum | (0 : ℝ) < x 0} :=
      isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0) |>.measurableSet
    have hmeas2 : MeasurableSet {x : Momentum | x 0 < (0 : ℝ)} :=
      isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const |>.measurableSet
    have hnull : volume {x : Momentum | x 0 = (0 : ℝ)} = 0 := by
      let L : Momentum →ₗ[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 3)).toLinearMap
      have hne : LinearMap.ker L ≠ ⊤ := by
        intro htop
        have h1 : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ LinearMap.ker L := by
          rw [htop]; trivial
        change (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = 0 at h1
        simp at h1
      have hker : {x : Momentum | x 0 = (0 : ℝ)} = (LinearMap.ker L : Set Momentum) := rfl
      rw [hker]
      exact MeasureTheory.Measure.addHaar_submodule volume (LinearMap.ker L) hne
    have hae_union : ({x : Momentum | (0 : ℝ) < x 0} ∪ {x : Momentum | x 0 < (0 : ℝ)} :
        Set Momentum) =ᵐ[volume] Set.univ := by
      rw [MeasureTheory.ae_eq_univ]
      refine measure_mono_null (fun x hx => ?_) hnull
      have h1 : ¬ (0 < x 0) := fun h => hx (Or.inl h)
      have h2 : ¬ (x 0 < 0) := fun h => hx (Or.inr h)
      change x 0 = 0
      linarith
    have hint := integrable_classicalWaveStressEnergy_x0 m hm f
    have hneg_l : (∫ x in {x : Momentum | x 0 < (0 : ℝ)},
        -x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0) =
        -(∫ x in {x : Momentum | x 0 < (0 : ℝ)},
          x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun hmeas2 fun x _ => by ring
    rw [hneg_l, ← mul_sub, sub_neg_eq_add,
      ← setIntegral_union hdisj hmeas2 hint.integrableOn hint.integrableOn,
      setIntegral_congr_set hae_union, setIntegral_univ]
  rw [hfull_eq]
  let mom0 := cauchyMom m hm f
  let fld0 := cauchyField m hm f
  let momH := PauliJordan.spatialInverseFourier mom0
  let fldH := PauliJordan.spatialInverseFourier fld0
  let e0 : Momentum := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hlhs_sum : 2 * Real.pi * ∫ x : Momentum,
        x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0 =
      (Real.pi * ∫ x : Momentum, x 0 * (mom0 x) ^ 2) +
      (Real.pi * ∫ x : Momentum, x 0 * (PauliJordan.spatialCoordinateDeriv 0 fld0 x) ^ 2) +
      (Real.pi * ∫ x : Momentum, x 0 * (PauliJordan.spatialCoordinateDeriv 1 fld0 x) ^ 2) +
      (Real.pi * ∫ x : Momentum, x 0 * (PauliJordan.spatialCoordinateDeriv 2 fld0 x) ^ 2) +
      (2 * Real.pi * m) ^ 2 * (Real.pi * ∫ x : Momentum, x 0 * (fld0 x) ^ 2) := by
    have hfun : (fun x : Momentum =>
        x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0) =
        fun x => (1 / 2 : ℝ) *
          (x 0 * (mom0 x) ^ 2 +
            x 0 * (PauliJordan.spatialCoordinateDeriv 0 fld0 x) ^ 2 +
            x 0 * (PauliJordan.spatialCoordinateDeriv 1 fld0 x) ^ 2 +
            x 0 * (PauliJordan.spatialCoordinateDeriv 2 fld0 x) ^ 2 +
            (2 * Real.pi * m) ^ 2 * (x 0 * (fld0 x) ^ 2)) := by
      funext x
      have hpd1 : pd 1 (classicalWave m hm f) (spacetimePoint 0 x) =
          PauliJordan.spatialCoordinateDeriv 0 fld0 x :=
        (spatialCoordinateDeriv_cauchyField m hm f 0 x).symm
      have hpd2 : pd 2 (classicalWave m hm f) (spacetimePoint 0 x) =
          PauliJordan.spatialCoordinateDeriv 1 fld0 x :=
        (spatialCoordinateDeriv_cauchyField m hm f 1 x).symm
      have hpd3 : pd 3 (classicalWave m hm f) (spacetimePoint 0 x) =
          PauliJordan.spatialCoordinateDeriv 2 fld0 x :=
        (spatialCoordinateDeriv_cauchyField m hm f 2 x).symm
      rw [classicalWaveStressEnergy_zero_zero_eq, ← cauchyMom_apply, ← cauchyField_apply,
        hpd1, hpd2, hpd3]
      ring
    have hI0 := integrable_x0_mul_schwartz_sq mom0
    have hI1 := integrable_x0_mul_schwartz_sq (PauliJordan.spatialCoordinateDeriv 0 fld0)
    have hI2 := integrable_x0_mul_schwartz_sq (PauliJordan.spatialCoordinateDeriv 1 fld0)
    have hI3 := integrable_x0_mul_schwartz_sq (PauliJordan.spatialCoordinateDeriv 2 fld0)
    have hIm : Integrable (fun x : Momentum => (2 * Real.pi * m) ^ 2 * (x 0 * (fld0 x) ^ 2)) :=
      (integrable_x0_mul_schwartz_sq fld0).const_mul _
    have hI01 : Integrable (fun x : Momentum =>
        x 0 * (mom0 x) ^ 2 + x 0 * (PauliJordan.spatialCoordinateDeriv 0 fld0 x) ^ 2) := hI0.add hI1
    have hI012 : Integrable (fun x : Momentum =>
        x 0 * (mom0 x) ^ 2 + x 0 * (PauliJordan.spatialCoordinateDeriv 0 fld0 x) ^ 2 +
          x 0 * (PauliJordan.spatialCoordinateDeriv 1 fld0 x) ^ 2) := hI01.add hI2
    have hI0123 : Integrable (fun x : Momentum =>
        x 0 * (mom0 x) ^ 2 + x 0 * (PauliJordan.spatialCoordinateDeriv 0 fld0 x) ^ 2 +
          x 0 * (PauliJordan.spatialCoordinateDeriv 1 fld0 x) ^ 2 +
          x 0 * (PauliJordan.spatialCoordinateDeriv 2 fld0 x) ^ 2) := hI012.add hI3
    rw [hfun, integral_const_mul, integral_add hI0123 hIm, integral_add hI012 hI3,
      integral_add hI01 hI2, integral_add hI0 hI1, integral_const_mul]
    ring
  have hderiv_coord (j : Fin 3) (p : Momentum) :
      fderiv ℝ (PauliJordan.spatialInverseFourier (PauliJordan.spatialCoordinateDeriv j fld0) :
          Momentum → ℂ) p e0 =
        -(2 * (Real.pi : ℂ) * Complex.I) *
          ((if j = 0 then (1 : ℂ) else 0) * fldH p +
            (p j : ℂ) * fderiv ℝ (fldH : Momentum → ℂ) p e0) := by
    have hfun : (PauliJordan.spatialInverseFourier (PauliJordan.spatialCoordinateDeriv j fld0) :
          Momentum → ℂ) =
        fun q => (-(2 * (Real.pi : ℂ) * Complex.I) * (q j : ℂ)) * fldH q := by
      funext q
      exact PauliJordan.spatialInverseFourier_coordinateDeriv j fld0 q
    rw [hfun]
    have hd1 : HasFDerivAt (fun q : Momentum => -(2 * (Real.pi : ℂ) * Complex.I) * (q j : ℂ))
        ((-(2 * (Real.pi : ℂ) * Complex.I)) •
          (Complex.ofRealCLM.comp (EuclideanSpace.proj j))) p :=
      ((Complex.ofRealCLM.comp (EuclideanSpace.proj j)).hasFDerivAt).const_mul _
    have hd2 : HasFDerivAt (fldH : Momentum → ℂ) (fderiv ℝ (fldH : Momentum → ℂ) p) p :=
      (fldH.smooth'.differentiable (by simp) p).hasFDerivAt
    have hm' := congrArg (fun L : Momentum →L[ℝ] ℂ => L e0) (hd1.mul hd2).fderiv
    change fderiv ℝ (fun q : Momentum => -(2 * (Real.pi : ℂ) * Complex.I) * (q j : ℂ) * fldH q)
        p e0 =
      (-(2 * (Real.pi : ℂ) * Complex.I) * (p j : ℂ)) * fderiv ℝ (fldH : Momentum → ℂ) p e0 +
      fldH p * ((-(2 * (Real.pi : ℂ) * Complex.I)) * ((e0 j : ℝ) : ℂ)) at hm'
    rw [hm']
    have hej : ((e0 j : ℝ) : ℂ) = if j = 0 then 1 else 0 := by
      dsimp only [e0]; fin_cases j <;> simp
    rw [hej]
    ring
  have hterm_int (h : PauliJordan.SpatialSchwartz) :
      Integrable (fun p : Momentum =>
        starRingEnd ℂ (PauliJordan.spatialInverseFourier h p) *
          fderiv ℝ (PauliJordan.spatialInverseFourier h : Momentum → ℂ) p e0) := by
    have hfun : (fun p : Momentum =>
        starRingEnd ℂ (PauliJordan.spatialInverseFourier h p) *
          fderiv ℝ (PauliJordan.spatialInverseFourier h : Momentum → ℂ) p e0) =
        fun p => (2 * (Real.pi : ℂ) * Complex.I) *
          (starRingEnd ℂ (PauliJordan.spatialInverseFourier h p) *
            PauliJordan.spatialInverseFourier (spatialCoordMul 0 h) p) := by
      funext p; rw [lineDeriv_spatialInverseFourier]; ring
    rw [hfun]
    exact ((SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
      (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap
        (PauliJordan.spatialInverseFourier h))
      (PauliJordan.spatialInverseFourier (spatialCoordMul 0 h))).integrable
        (μ := volume)).const_mul _
  have hlhs_mom : 2 * Real.pi * ∫ x : Momentum,
        x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0 =
      (1 / 2 : ℝ) * (∫ p : Momentum,
        starRingEnd ℂ (momH p) * fderiv ℝ (momH : Momentum → ℂ) p e0 +
        ((4 * Real.pi ^ 2 * onShellEnergy m hm p ^ 2 : ℝ) : ℂ) *
          (starRingEnd ℂ (fldH p) * fderiv ℝ (fldH : Momentum → ℂ) p e0)).im := by
    rw [hlhs_sum, spatial_boost_moment_plancherel mom0,
      spatial_boost_moment_plancherel (PauliJordan.spatialCoordinateDeriv 0 fld0),
      spatial_boost_moment_plancherel (PauliJordan.spatialCoordinateDeriv 1 fld0),
      spatial_boost_moment_plancherel (PauliJordan.spatialCoordinateDeriv 2 fld0),
      spatial_boost_moment_plancherel fld0]
    have hI0 := hterm_int mom0
    have hId0 := hterm_int (PauliJordan.spatialCoordinateDeriv 0 fld0)
    have hId1 := hterm_int (PauliJordan.spatialCoordinateDeriv 1 fld0)
    have hId2 := hterm_int (PauliJordan.spatialCoordinateDeriv 2 fld0)
    have hIm := (hterm_int fld0).const_mul (((2 * Real.pi * m) ^ 2 : ℝ) : ℂ)
    have hreal_im (c : ℝ) (z : ℂ) : c * z.im = (((c : ℂ) * z).im) := by simp
    rw [show (2 * Real.pi * m) ^ 2 * ((1 / 2 : ℝ) *
          (∫ p, starRingEnd ℂ (fldH p) * fderiv ℝ (fldH : Momentum → ℂ) p e0).im) =
        (1 / 2 : ℝ) * (∫ p, (((2 * Real.pi * m) ^ 2 : ℝ) : ℂ) *
          (starRingEnd ℂ (fldH p) * fderiv ℝ (fldH : Momentum → ℂ) p e0)).im by
      rw [integral_const_mul, ← hreal_im]; ring]
    have hI01 : Integrable (fun p : Momentum =>
        starRingEnd ℂ (momH p) * fderiv ℝ (momH : Momentum → ℂ) p e0 +
          starRingEnd ℂ (PauliJordan.spatialInverseFourier
            (PauliJordan.spatialCoordinateDeriv 0 fld0) p) *
            fderiv ℝ (PauliJordan.spatialInverseFourier
              (PauliJordan.spatialCoordinateDeriv 0 fld0) : Momentum → ℂ) p e0) := hI0.add hId0
    have hI012 : Integrable (fun p : Momentum =>
        starRingEnd ℂ (momH p) * fderiv ℝ (momH : Momentum → ℂ) p e0 +
          starRingEnd ℂ (PauliJordan.spatialInverseFourier
            (PauliJordan.spatialCoordinateDeriv 0 fld0) p) *
            fderiv ℝ (PauliJordan.spatialInverseFourier
              (PauliJordan.spatialCoordinateDeriv 0 fld0) : Momentum → ℂ) p e0 +
          starRingEnd ℂ (PauliJordan.spatialInverseFourier
            (PauliJordan.spatialCoordinateDeriv 1 fld0) p) *
            fderiv ℝ (PauliJordan.spatialInverseFourier
              (PauliJordan.spatialCoordinateDeriv 1 fld0) : Momentum → ℂ) p e0) := hI01.add hId1
    have hI0123 : Integrable (fun p : Momentum =>
        starRingEnd ℂ (momH p) * fderiv ℝ (momH : Momentum → ℂ) p e0 +
          starRingEnd ℂ (PauliJordan.spatialInverseFourier
            (PauliJordan.spatialCoordinateDeriv 0 fld0) p) *
            fderiv ℝ (PauliJordan.spatialInverseFourier
              (PauliJordan.spatialCoordinateDeriv 0 fld0) : Momentum → ℂ) p e0 +
          starRingEnd ℂ (PauliJordan.spatialInverseFourier
            (PauliJordan.spatialCoordinateDeriv 1 fld0) p) *
            fderiv ℝ (PauliJordan.spatialInverseFourier
              (PauliJordan.spatialCoordinateDeriv 1 fld0) : Momentum → ℂ) p e0 +
          starRingEnd ℂ (PauliJordan.spatialInverseFourier
            (PauliJordan.spatialCoordinateDeriv 2 fld0) p) *
            fderiv ℝ (PauliJordan.spatialInverseFourier
              (PauliJordan.spatialCoordinateDeriv 2 fld0) : Momentum → ℂ) p e0) := hI012.add hId2
    have htot : Integrable (fun p : Momentum =>
        starRingEnd ℂ (momH p) * fderiv ℝ (momH : Momentum → ℂ) p e0 +
          starRingEnd ℂ (PauliJordan.spatialInverseFourier
            (PauliJordan.spatialCoordinateDeriv 0 fld0) p) *
            fderiv ℝ (PauliJordan.spatialInverseFourier
              (PauliJordan.spatialCoordinateDeriv 0 fld0) : Momentum → ℂ) p e0 +
          starRingEnd ℂ (PauliJordan.spatialInverseFourier
            (PauliJordan.spatialCoordinateDeriv 1 fld0) p) *
            fderiv ℝ (PauliJordan.spatialInverseFourier
              (PauliJordan.spatialCoordinateDeriv 1 fld0) : Momentum → ℂ) p e0 +
          starRingEnd ℂ (PauliJordan.spatialInverseFourier
            (PauliJordan.spatialCoordinateDeriv 2 fld0) p) *
            fderiv ℝ (PauliJordan.spatialInverseFourier
              (PauliJordan.spatialCoordinateDeriv 2 fld0) : Momentum → ℂ) p e0 +
          (((2 * Real.pi * m) ^ 2 : ℝ) : ℂ) *
            (starRingEnd ℂ (fldH p) * fderiv ℝ (fldH : Momentum → ℂ) p e0)) := hI0123.add hIm
    have hcomb :
        (1 / 2 : ℝ) * (∫ p, starRingEnd ℂ (momH p) * fderiv ℝ (momH : Momentum → ℂ) p e0).im +
        (1 / 2 : ℝ) * (∫ p, starRingEnd ℂ (PauliJordan.spatialInverseFourier
          (PauliJordan.spatialCoordinateDeriv 0 fld0) p) *
          fderiv ℝ (PauliJordan.spatialInverseFourier
            (PauliJordan.spatialCoordinateDeriv 0 fld0) : Momentum → ℂ) p e0).im +
        (1 / 2 : ℝ) * (∫ p, starRingEnd ℂ (PauliJordan.spatialInverseFourier
          (PauliJordan.spatialCoordinateDeriv 1 fld0) p) *
          fderiv ℝ (PauliJordan.spatialInverseFourier
            (PauliJordan.spatialCoordinateDeriv 1 fld0) : Momentum → ℂ) p e0).im +
        (1 / 2 : ℝ) * (∫ p, starRingEnd ℂ (PauliJordan.spatialInverseFourier
          (PauliJordan.spatialCoordinateDeriv 2 fld0) p) *
          fderiv ℝ (PauliJordan.spatialInverseFourier
            (PauliJordan.spatialCoordinateDeriv 2 fld0) : Momentum → ℂ) p e0).im +
        (1 / 2 : ℝ) * (∫ p, (((2 * Real.pi * m) ^ 2 : ℝ) : ℂ) *
          (starRingEnd ℂ (fldH p) * fderiv ℝ (fldH : Momentum → ℂ) p e0)).im =
        (1 / 2 : ℝ) * (∫ p : Momentum,
          (starRingEnd ℂ (momH p) * fderiv ℝ (momH : Momentum → ℂ) p e0 +
            starRingEnd ℂ (PauliJordan.spatialInverseFourier
              (PauliJordan.spatialCoordinateDeriv 0 fld0) p) *
              fderiv ℝ (PauliJordan.spatialInverseFourier
                (PauliJordan.spatialCoordinateDeriv 0 fld0) : Momentum → ℂ) p e0 +
            starRingEnd ℂ (PauliJordan.spatialInverseFourier
              (PauliJordan.spatialCoordinateDeriv 1 fld0) p) *
              fderiv ℝ (PauliJordan.spatialInverseFourier
                (PauliJordan.spatialCoordinateDeriv 1 fld0) : Momentum → ℂ) p e0 +
            starRingEnd ℂ (PauliJordan.spatialInverseFourier
              (PauliJordan.spatialCoordinateDeriv 2 fld0) p) *
              fderiv ℝ (PauliJordan.spatialInverseFourier
                (PauliJordan.spatialCoordinateDeriv 2 fld0) : Momentum → ℂ) p e0 +
            (((2 * Real.pi * m) ^ 2 : ℝ) : ℂ) *
              (starRingEnd ℂ (fldH p) * fderiv ℝ (fldH : Momentum → ℂ) p e0))).im := by
      rw [integral_add hI0123 hIm, integral_add hI012 hId2, integral_add hI01 hId1,
        integral_add hI0 hId0]
      simp only [Complex.add_im]
      ring
    rw [hcomb]
    apply congrArg (fun r => (1 / 2 : ℝ) * r)
    have hpt_sum (p : Momentum) :
        starRingEnd ℂ (momH p) * fderiv ℝ (momH : Momentum → ℂ) p e0 +
          starRingEnd ℂ (PauliJordan.spatialInverseFourier
            (PauliJordan.spatialCoordinateDeriv 0 fld0) p) *
            fderiv ℝ (PauliJordan.spatialInverseFourier
              (PauliJordan.spatialCoordinateDeriv 0 fld0) : Momentum → ℂ) p e0 +
          starRingEnd ℂ (PauliJordan.spatialInverseFourier
            (PauliJordan.spatialCoordinateDeriv 1 fld0) p) *
            fderiv ℝ (PauliJordan.spatialInverseFourier
              (PauliJordan.spatialCoordinateDeriv 1 fld0) : Momentum → ℂ) p e0 +
          starRingEnd ℂ (PauliJordan.spatialInverseFourier
            (PauliJordan.spatialCoordinateDeriv 2 fld0) p) *
            fderiv ℝ (PauliJordan.spatialInverseFourier
              (PauliJordan.spatialCoordinateDeriv 2 fld0) : Momentum → ℂ) p e0 +
          (((2 * Real.pi * m) ^ 2 : ℝ) : ℂ) *
            (starRingEnd ℂ (fldH p) * fderiv ℝ (fldH : Momentum → ℂ) p e0) =
        (starRingEnd ℂ (momH p) * fderiv ℝ (momH : Momentum → ℂ) p e0 +
          ((4 * Real.pi ^ 2 * onShellEnergy m hm p ^ 2 : ℝ) : ℂ) *
            (starRingEnd ℂ (fldH p) * fderiv ℝ (fldH : Momentum → ℂ) p e0)) +
        ((4 * Real.pi ^ 2 * p 0 * ‖fldH p‖ ^ 2 : ℝ) : ℂ) := by
      rw [PauliJordan.spatialInverseFourier_coordinateDeriv 0 fld0 p,
        PauliJordan.spatialInverseFourier_coordinateDeriv 1 fld0 p,
        PauliJordan.spatialInverseFourier_coordinateDeriv 2 fld0 p,
        hderiv_coord 0 p, hderiv_coord 1 p, hderiv_coord 2 p]
      simp only [↓reduceIte, Fin.one_eq_zero_iff, Fin.reduceEq]
      have hconj_m (x : ℝ) : starRingEnd ℂ (-(2 * (Real.pi : ℂ) * Complex.I) * (x : ℂ) * fldH p) =
          (2 * (Real.pi : ℂ) * Complex.I) * (x : ℂ) * starRingEnd ℂ (fldH p) := by
        rw [map_mul, map_mul, map_neg, map_mul, map_mul, map_ofNat, Complex.conj_ofReal,
          Complex.conj_I, Complex.conj_ofReal]
        ring
      rw [hconj_m (p 0), hconj_m (p 1), hconj_m (p 2)]
      have hωsq : onShellEnergy m hm p ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 + m ^ 2 := by
        rw [onShellEnergy_sq, PiLp.norm_sq_eq_of_L2]
        simp [Fin.sum_univ_three]
      have hnormΦ : starRingEnd ℂ (fldH p) * fldH p = ((‖fldH p‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul', Complex.ofReal_pow]
      rw [hωsq]
      push_cast at hnormΦ ⊢
      rw [← hnormΦ]
      ring_nf
      rw [Complex.I_sq]
      ring
    have hint_real : Integrable (fun p : Momentum =>
        ((4 * Real.pi ^ 2 * p 0 * ‖fldH p‖ ^ 2 : ℝ) : ℂ)) := by
      have htg : (fun q : Momentum => ((4 * Real.pi ^ 2 * q 0 : ℝ) : ℂ)).HasTemperateGrowth :=
        Complex.ofRealCLM.hasTemperateGrowth.comp
          ((Function.HasTemperateGrowth.const (4 * Real.pi ^ 2)).mul
            (EuclideanSpace.proj (0 : Fin 3)).hasTemperateGrowth)
      have hp := (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
        (SchwartzMap.smulLeftCLM ℂ (fun q : Momentum => ((4 * Real.pi ^ 2 * q 0 : ℝ) : ℂ))
          (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap fldH)) fldH).integrable
            (μ := volume)
      refine hp.congr (ae_of_all _ fun p => ?_)
      change (SchwartzMap.smulLeftCLM ℂ (fun q : Momentum => ((4 * Real.pi ^ 2 * q 0 : ℝ) : ℂ))
          (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap fldH) p) * fldH p = _
      rw [SchwartzMap.smulLeftCLM_apply_apply htg]
      change (((4 * Real.pi ^ 2 * p 0 : ℝ) : ℂ) * starRingEnd ℂ (fldH p)) * fldH p = _
      rw [mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    have hint_main : Integrable (fun p : Momentum =>
        starRingEnd ℂ (momH p) * fderiv ℝ (momH : Momentum → ℂ) p e0 +
          ((4 * Real.pi ^ 2 * onShellEnergy m hm p ^ 2 : ℝ) : ℂ) *
            (starRingEnd ℂ (fldH p) * fderiv ℝ (fldH : Momentum → ℂ) p e0)) := by
      refine (htot.sub hint_real).congr (ae_of_all _ fun p => ?_)
      dsimp only [Pi.sub_apply]
      rw [hpt_sum p]; ring
    have hfun' : (fun p : Momentum =>
        starRingEnd ℂ (momH p) * fderiv ℝ (momH : Momentum → ℂ) p e0 +
          starRingEnd ℂ (PauliJordan.spatialInverseFourier
            (PauliJordan.spatialCoordinateDeriv 0 fld0) p) *
            fderiv ℝ (PauliJordan.spatialInverseFourier
              (PauliJordan.spatialCoordinateDeriv 0 fld0) : Momentum → ℂ) p e0 +
          starRingEnd ℂ (PauliJordan.spatialInverseFourier
            (PauliJordan.spatialCoordinateDeriv 1 fld0) p) *
            fderiv ℝ (PauliJordan.spatialInverseFourier
              (PauliJordan.spatialCoordinateDeriv 1 fld0) : Momentum → ℂ) p e0 +
          starRingEnd ℂ (PauliJordan.spatialInverseFourier
            (PauliJordan.spatialCoordinateDeriv 2 fld0) p) *
            fderiv ℝ (PauliJordan.spatialInverseFourier
              (PauliJordan.spatialCoordinateDeriv 2 fld0) : Momentum → ℂ) p e0 +
          (((2 * Real.pi * m) ^ 2 : ℝ) : ℂ) *
            (starRingEnd ℂ (fldH p) * fderiv ℝ (fldH : Momentum → ℂ) p e0)) =
        fun p =>
          (starRingEnd ℂ (momH p) * fderiv ℝ (momH : Momentum → ℂ) p e0 +
            ((4 * Real.pi ^ 2 * onShellEnergy m hm p ^ 2 : ℝ) : ℂ) *
              (starRingEnd ℂ (fldH p) * fderiv ℝ (fldH : Momentum → ℂ) p e0)) +
          ((4 * Real.pi ^ 2 * p 0 * ‖fldH p‖ ^ 2 : ℝ) : ℂ) := funext hpt_sum
    rw [hfun', integral_add hint_main hint_real, integral_complex_ofReal, Complex.add_im,
      Complex.ofReal_im, add_zero]
  rw [hlhs_mom]
  have hrhs_mom : wedgeCoherentModularEnergy m hm f =
      Real.pi * (∫ p : Momentum,
        starRingEnd ℂ (massShellRestrictionFn m hm f p) *
          fderiv ℝ (massShellRestrictionSchwartz m hm f : Momentum → ℂ) p e0).im := by
    unfold wedgeCoherentModularEnergy
    let u : Lp ℂ 2 (massShellMeasure m hm) := massShellRestriction m hm f
    let v : Lp ℂ 2 (massShellMeasure m hm) := massShellRestriction m hm (boostDerivTestFn f)
    have hinner : inner ℂ (massShellRestriction m hm f) (massShellRestriction m hm (boostDerivTestFn f)) =
        ∫ p : Momentum, inner ℂ (u p) (v p) ∂(massShellMeasure m hm) :=
      MeasureTheory.L2.inner_def (𝕜 := ℂ) u v
    rw [hinner]
    have hae : (fun p : Momentum => inner ℂ (u p) (v p)) =ᵐ[massShellMeasure m hm]
        fun p : Momentum =>
          starRingEnd ℂ (massShellRestrictionFn m hm f p) *
            massShellRestrictionFn m hm (boostDerivTestFn f) p := by
      filter_upwards [(massShellRestrictionFn_memLp m hm f).coeFn_toLp,
        (massShellRestrictionFn_memLp m hm (boostDerivTestFn f)).coeFn_toLp] with p hp1 hp2
      have hpu : u p = massShellRestrictionFn m hm f p := hp1
      have hpv : v p = massShellRestrictionFn m hm (boostDerivTestFn f) p := hp2
      rw [hpu, hpv, RCLike.inner_apply]
      ring
    rw [integral_congr_ae hae, PauliJordan.integral_massShell_eq_density]
    have hfun : (fun p : Momentum =>
        (1 / (2 * onShellEnergy m hm p) : ℝ) •
          (starRingEnd ℂ (massShellRestrictionFn m hm f p) *
            massShellRestrictionFn m hm (boostDerivTestFn f) p)) =
        fun p => (-(1 / 2 : ℝ) : ℂ) *
          (starRingEnd ℂ (massShellRestrictionFn m hm f p) *
            fderiv ℝ (massShellRestrictionSchwartz m hm f : Momentum → ℂ) p e0) := by
      funext p
      rw [massShellRestrictionFn_boostDerivTestFn_eq, Complex.real_smul]
      have hw_ne : (onShellEnergy m hm p : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm p).ne'
      dsimp only [e0]
      push_cast
      field_simp [hw_ne]
    rw [hfun, integral_const_mul]
    have h2 : (-(1 / 2 : ℝ) : ℂ) = (((-(1 / 2 : ℝ) : ℝ)) : ℂ) := by push_cast; rfl
    rw [h2, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    ring
  rw [hrhs_mom]
  have hdU (p : Momentum) :
      fderiv ℝ (massShellRestrictionSchwartz m hm f : Momentum → ℂ) p e0 =
        (canonicalWaveScale : ℂ) *
          (fderiv ℝ (momH : Momentum → ℂ) p e0 -
            2 * (Real.pi : ℂ) * Complex.I * ((p 0 / onShellEnergy m hm p : ℝ) : ℂ) * fldH p -
            2 * (Real.pi : ℂ) * Complex.I * (onShellEnergy m hm p : ℂ) *
              fderiv ℝ (fldH : Momentum → ℂ) p e0) := by
    have hfun : (massShellRestrictionSchwartz m hm f : Momentum → ℂ) =
        fun q => (canonicalWaveScale : ℂ) *
          (momH q - 2 * (Real.pi : ℂ) * Complex.I * (onShellEnergy m hm q : ℂ) * fldH q) := by
      funext q
      rw [massShellRestrictionSchwartz_eq]
      exact massShellRestrictionFn_eq_of_cauchy m hm f q
    have hω_d : HasDerivAt (fun s : ℝ => onShellEnergy m hm (p + s • e0))
        (p 0 / onShellEnergy m hm p) 0 := hasDerivAt_onShellEnergy_x0 m hm p
    have hray : HasDerivAt (fun s : ℝ => p + s • e0) e0 0 :=
      (((hasDerivAt_id' (0 : ℝ)).smul_const e0).const_add p).congr_deriv (one_smul ℝ e0)
    have h0 : p + (0 : ℝ) • e0 = p := by simp
    have hU_ray : HasDerivAt (fun s : ℝ => massShellRestrictionSchwartz m hm f (p + s • e0))
        (fderiv ℝ (massShellRestrictionSchwartz m hm f : Momentum → ℂ) p e0) 0 := by
      have hf := ((massShellRestrictionSchwartz m hm f).smooth'.differentiable (by simp) p).hasFDerivAt
      rw [← h0] at hf
      have hc := hf.comp_hasDerivAt 0 hray
      rw [h0] at hc
      exact hc
    have hmom_ray : HasDerivAt (fun s : ℝ => momH (p + s • e0))
        (fderiv ℝ (momH : Momentum → ℂ) p e0) 0 := by
      have hf := (momH.smooth'.differentiable (by simp) p).hasFDerivAt
      rw [← h0] at hf
      have hc := hf.comp_hasDerivAt 0 hray
      rw [h0] at hc
      exact hc
    have hfld_ray : HasDerivAt (fun s : ℝ => fldH (p + s • e0))
        (fderiv ℝ (fldH : Momentum → ℂ) p e0) 0 := by
      have hf := (fldH.smooth'.differentiable (by simp) p).hasFDerivAt
      rw [← h0] at hf
      have hc := hf.comp_hasDerivAt 0 hray
      rw [h0] at hc
      exact hc
    have hprod := (hω_d.ofReal_comp.const_mul (2 * (Real.pi : ℂ) * Complex.I)).mul hfld_ray
    have hcomb := (hmom_ray.sub hprod).const_mul (canonicalWaveScale : ℂ)
    have hcomb' : HasDerivAt (fun s : ℝ => massShellRestrictionSchwartz m hm f (p + s • e0)) _ 0 :=
      hcomb.congr_of_eventuallyEq (Eventually.of_forall fun s => by
        dsimp only [Pi.sub_apply, Pi.mul_apply]
        rw [hfun])
    rw [hU_ray.unique hcomb']
    simp only [zero_smul, add_zero]
    ring
  have hsc_sq : (canonicalWaveScale : ℂ) * (canonicalWaveScale : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
    have h : canonicalWaveScale * canonicalWaveScale = 1 / (2 * Real.pi) := by
      unfold canonicalWaveScale
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity)]
    exact_mod_cast h
  let Z : Momentum → ℂ := fun p =>
    2 * (Real.pi : ℂ) * Complex.I *
      ((onShellEnergy m hm p : ℂ) * starRingEnd ℂ (fldH p) * fderiv ℝ (momH : Momentum → ℂ) p e0 -
       (onShellEnergy m hm p : ℂ) * starRingEnd ℂ (momH p) * fderiv ℝ (fldH : Momentum → ℂ) p e0 -
       ((p 0 / onShellEnergy m hm p : ℝ) : ℂ) * starRingEnd ℂ (momH p) * fldH p)
  have hpt_U (p : Momentum) :
      starRingEnd ℂ (massShellRestrictionFn m hm f p) *
        fderiv ℝ (massShellRestrictionSchwartz m hm f : Momentum → ℂ) p e0 =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ((starRingEnd ℂ (momH p) * fderiv ℝ (momH : Momentum → ℂ) p e0 +
          ((4 * Real.pi ^ 2 * onShellEnergy m hm p ^ 2 : ℝ) : ℂ) *
            (starRingEnd ℂ (fldH p) * fderiv ℝ (fldH : Momentum → ℂ) p e0)) +
         ((4 * Real.pi ^ 2 * p 0 * ‖fldH p‖ ^ 2 : ℝ) : ℂ) +
         Z p) := by
    rw [massShellRestrictionFn_eq_of_cauchy, hdU]
    rw [map_mul, map_sub, map_mul, map_mul, map_mul, map_mul, map_ofNat, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    have hnormΦ : starRingEnd ℂ (fldH p) * fldH p = ((‖fldH p‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    have hω_cancel : (onShellEnergy m hm p : ℂ) * ((p 0 / onShellEnergy m hm p : ℝ) : ℂ) =
        (p 0 : ℂ) := by
      have hw_ne : (onShellEnergy m hm p : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm p).ne'
      push_cast; field_simp [hw_ne]
    dsimp only [Z]
    have hfact : (canonicalWaveScale : ℂ) *
        (starRingEnd ℂ (momH p) -
          2 * (Real.pi : ℂ) * -Complex.I * (onShellEnergy m hm p : ℂ) * starRingEnd ℂ (fldH p)) *
        ((canonicalWaveScale : ℂ) *
          (fderiv ℝ (momH : Momentum → ℂ) p e0 -
            2 * (Real.pi : ℂ) * Complex.I * ((p 0 / onShellEnergy m hm p : ℝ) : ℂ) * fldH p -
            2 * (Real.pi : ℂ) * Complex.I * (onShellEnergy m hm p : ℂ) *
              fderiv ℝ (fldH : Momentum → ℂ) p e0)) =
        ((canonicalWaveScale : ℂ) * (canonicalWaveScale : ℂ)) *
          ((starRingEnd ℂ (momH p) -
            2 * (Real.pi : ℂ) * -Complex.I * (onShellEnergy m hm p : ℂ) * starRingEnd ℂ (fldH p)) *
          (fderiv ℝ (momH : Momentum → ℂ) p e0 -
            2 * (Real.pi : ℂ) * Complex.I * ((p 0 / onShellEnergy m hm p : ℝ) : ℂ) * fldH p -
            2 * (Real.pi : ℂ) * Complex.I * (onShellEnergy m hm p : ℂ) *
              fderiv ℝ (fldH : Momentum → ℂ) p e0)) := by ring
    rw [hfact, hsc_sq]
    apply congrArg (((1 / (2 * Real.pi) : ℝ) : ℂ) * ·)
    have hw_ne : (onShellEnergy m hm p : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm p).ne'
    push_cast at hnormΦ ⊢
    rw [← hnormΦ]
    field_simp [hw_ne]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hInt_main : Integrable (fun p : Momentum =>
      starRingEnd ℂ (momH p) * fderiv ℝ (momH : Momentum → ℂ) p e0 +
        ((4 * Real.pi ^ 2 * onShellEnergy m hm p ^ 2 : ℝ) : ℂ) *
          (starRingEnd ℂ (fldH p) * fderiv ℝ (fldH : Momentum → ℂ) p e0)) := by
    have h1 := hterm_int mom0
    have h2 : Integrable (fun p : Momentum =>
        ((4 * Real.pi ^ 2 * onShellEnergy m hm p ^ 2 : ℝ) : ℂ) *
          (starRingEnd ℂ (fldH p) * fderiv ℝ (fldH : Momentum → ℂ) p e0)) := by
      have htg : (fun q : Momentum =>
          ((4 * Real.pi ^ 2 * onShellEnergy m hm q ^ 2 : ℝ) : ℂ)).HasTemperateGrowth :=
        Complex.ofRealCLM.hasTemperateGrowth.comp
          ((Function.HasTemperateGrowth.const (4 * Real.pi ^ 2)).mul
            ((onShellEnergy_hasTemperateGrowth m hm).pow 2))
      have hp := ((SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
        (SchwartzMap.smulLeftCLM ℂ (fun q : Momentum =>
            ((4 * Real.pi ^ 2 * onShellEnergy m hm q ^ 2 : ℝ) : ℂ))
          (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap fldH))
        (PauliJordan.spatialInverseFourier (spatialCoordMul 0 fld0))).integrable
          (μ := volume)).const_mul (2 * (Real.pi : ℂ) * Complex.I)
      refine hp.congr (ae_of_all _ fun p => ?_)
      change (2 * (Real.pi : ℂ) * Complex.I) *
          ((SchwartzMap.smulLeftCLM ℂ (fun q : Momentum =>
              ((4 * Real.pi ^ 2 * onShellEnergy m hm q ^ 2 : ℝ) : ℂ))
            (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap fldH) p) *
            PauliJordan.spatialInverseFourier (spatialCoordMul 0 fld0) p) = _
      rw [SchwartzMap.smulLeftCLM_apply_apply htg]
      change (2 * (Real.pi : ℂ) * Complex.I) *
          ((((4 * Real.pi ^ 2 * onShellEnergy m hm p ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (fldH p)) *
            PauliJordan.spatialInverseFourier (spatialCoordMul 0 fld0) p) =
        ((4 * Real.pi ^ 2 * onShellEnergy m hm p ^ 2 : ℝ) : ℂ) *
          (starRingEnd ℂ (fldH p) * fderiv ℝ (PauliJordan.spatialInverseFourier fld0 : Momentum → ℂ) p
            (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
      rw [lineDeriv_spatialInverseFourier]; ring
    exact h1.add h2
  have hInt_real : Integrable (fun p : Momentum =>
      ((4 * Real.pi ^ 2 * p 0 * ‖fldH p‖ ^ 2 : ℝ) : ℂ)) := by
    have htg : (fun q : Momentum => ((4 * Real.pi ^ 2 * q 0 : ℝ) : ℂ)).HasTemperateGrowth :=
      Complex.ofRealCLM.hasTemperateGrowth.comp
        ((Function.HasTemperateGrowth.const (4 * Real.pi ^ 2)).mul
          (EuclideanSpace.proj (0 : Fin 3)).hasTemperateGrowth)
    have hp := (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
      (SchwartzMap.smulLeftCLM ℂ (fun q : Momentum => ((4 * Real.pi ^ 2 * q 0 : ℝ) : ℂ))
        (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap fldH)) fldH).integrable
          (μ := volume)
    refine hp.congr (ae_of_all _ fun p => ?_)
    change (SchwartzMap.smulLeftCLM ℂ (fun q : Momentum => ((4 * Real.pi ^ 2 * q 0 : ℝ) : ℂ))
        (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap fldH) p) * fldH p = _
    rw [SchwartzMap.smulLeftCLM_apply_apply htg]
    change (((4 * Real.pi ^ 2 * p 0 : ℝ) : ℂ) * starRingEnd ℂ (fldH p)) * fldH p = _
    rw [mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  have hInt_Z : Integrable Z := by
    have h1 : Integrable (fun p : Momentum =>
        (onShellEnergy m hm p : ℂ) * starRingEnd ℂ (fldH p) * fderiv ℝ (momH : Momentum → ℂ) p e0) := by
      have hp := ((SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
        (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap
          (PauliJordan.energyMultiplier m hm fldH))
        (PauliJordan.spatialInverseFourier (spatialCoordMul 0 mom0))).integrable
          (μ := volume)).const_mul (2 * (Real.pi : ℂ) * Complex.I)
      refine hp.congr (ae_of_all _ fun p => ?_)
      change (2 * (Real.pi : ℂ) * Complex.I) *
          (starRingEnd ℂ (PauliJordan.energyMultiplier m hm fldH p) *
            PauliJordan.spatialInverseFourier (spatialCoordMul 0 mom0) p) =
        (onShellEnergy m hm p : ℂ) * starRingEnd ℂ (fldH p) *
          fderiv ℝ (PauliJordan.spatialInverseFourier mom0 : Momentum → ℂ) p
            (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      rw [PauliJordan.energyMultiplier_apply, map_mul, Complex.conj_ofReal,
        lineDeriv_spatialInverseFourier]; ring
    have h2 : Integrable (fun p : Momentum =>
        (onShellEnergy m hm p : ℂ) * starRingEnd ℂ (momH p) * fderiv ℝ (fldH : Momentum → ℂ) p e0) := by
      have hp := ((SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
        (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap
          (PauliJordan.energyMultiplier m hm momH))
        (PauliJordan.spatialInverseFourier (spatialCoordMul 0 fld0))).integrable
          (μ := volume)).const_mul (2 * (Real.pi : ℂ) * Complex.I)
      refine hp.congr (ae_of_all _ fun p => ?_)
      change (2 * (Real.pi : ℂ) * Complex.I) *
          (starRingEnd ℂ (PauliJordan.energyMultiplier m hm momH p) *
            PauliJordan.spatialInverseFourier (spatialCoordMul 0 fld0) p) =
        (onShellEnergy m hm p : ℂ) * starRingEnd ℂ (momH p) *
          fderiv ℝ (PauliJordan.spatialInverseFourier fld0 : Momentum → ℂ) p
            (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      rw [PauliJordan.energyMultiplier_apply, map_mul, Complex.conj_ofReal,
        lineDeriv_spatialInverseFourier]; ring
    have h3 : Integrable (fun p : Momentum =>
        ((p 0 / onShellEnergy m hm p : ℝ) : ℂ) * starRingEnd ℂ (momH p) * fldH p) := by
      have hp := (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
        (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap momH) fldH).integrable
          (μ := volume)
      refine (hp.bdd_mul (c := 1)
        (Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ 0).div
          (onShellEnergy_contDiff m hm).continuous
          (fun p => (onShellEnergy_pos m hm p).ne'))).aestronglyMeasurable
        (ae_of_all _ fun p => ?_)).congr (ae_of_all _ fun p => by
          change ((p 0 / onShellEnergy m hm p : ℝ) : ℂ) * (starRingEnd ℂ (momH p) * fldH p) = _
          ring)
      change ‖((p 0 / onShellEnergy m hm p : ℝ) : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (onShellEnergy_pos m hm p),
        div_le_one (onShellEnergy_pos m hm p)]
      have h1 : |p 0| ≤ ‖p‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p := (2 : ENNReal)) p 0
      have h2 : ‖p‖ ≤ onShellEnergy m hm p := by
        have hw := onShellEnergy_sq m hm p
        nlinarith [onShellEnergy_pos m hm p, norm_nonneg p, sq_nonneg m]
      exact h1.trans h2
    exact ((h1.sub h2).sub h3).const_mul _
  have hZ_im : (∫ p : Momentum, Z p).im = 0 := by
    have hfderiv_neg (h : PauliJordan.SpatialSchwartz) (p : Momentum) :
        fderiv ℝ (PauliJordan.spatialInverseFourier h : Momentum → ℂ) (-p) e0 =
          -starRingEnd ℂ (fderiv ℝ (PauliJordan.spatialInverseFourier h : Momentum → ℂ) p e0) := by
      rw [lineDeriv_spatialInverseFourier, lineDeriv_spatialInverseFourier,
        PauliJordan.spatialInverseFourier_neg]
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hZ_neg (p : Momentum) : Z (-p) = starRingEnd ℂ (Z p) := by
      have hw : onShellEnergy m hm (-p) = onShellEnergy m hm p := by simp [onShellEnergy]
      dsimp only [Z, momH, fldH]
      rw [hw, PauliJordan.spatialInverseFourier_neg, PauliJordan.spatialInverseFourier_neg,
        hfderiv_neg mom0 p, hfderiv_neg fld0 p, PiLp.neg_apply, neg_div, Complex.ofReal_neg]
      simp only [map_mul, map_sub, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_conj]
      ring
    have hc : ∫ p : Momentum, Z p = starRingEnd ℂ (∫ p : Momentum, Z p) := by
      calc ∫ p : Momentum, Z p
          = ∫ p : Momentum, Z (-p) := (MeasureTheory.integral_neg_eq_self Z volume).symm
        _ = ∫ p : Momentum, starRingEnd ℂ (Z p) := integral_congr_ae (ae_of_all _ hZ_neg)
        _ = starRingEnd ℂ (∫ p : Momentum, Z p) := integral_conj
    have hi := congrArg Complex.im hc
    rw [Complex.conj_im] at hi
    linarith
  have hfunU : (fun p : Momentum =>
      starRingEnd ℂ (massShellRestrictionFn m hm f p) *
        fderiv ℝ (massShellRestrictionSchwartz m hm f : Momentum → ℂ) p e0) =
      fun p => ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ((starRingEnd ℂ (momH p) * fderiv ℝ (momH : Momentum → ℂ) p e0 +
          ((4 * Real.pi ^ 2 * onShellEnergy m hm p ^ 2 : ℝ) : ℂ) *
            (starRingEnd ℂ (fldH p) * fderiv ℝ (fldH : Momentum → ℂ) p e0)) +
         ((4 * Real.pi ^ 2 * p 0 * ‖fldH p‖ ^ 2 : ℝ) : ℂ) +
         Z p) := funext hpt_U
  have hInt_mr : Integrable (fun p : Momentum =>
      (starRingEnd ℂ (momH p) * fderiv ℝ (momH : Momentum → ℂ) p e0 +
        ((4 * Real.pi ^ 2 * onShellEnergy m hm p ^ 2 : ℝ) : ℂ) *
          (starRingEnd ℂ (fldH p) * fderiv ℝ (fldH : Momentum → ℂ) p e0)) +
      ((4 * Real.pi ^ 2 * p 0 * ‖fldH p‖ ^ 2 : ℝ) : ℂ)) := hInt_main.add hInt_real
  rw [hfunU, integral_const_mul, integral_add hInt_mr hInt_Z,
    integral_add hInt_main hInt_real, integral_complex_ofReal]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.add_im, hZ_im]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi_ne]

private theorem classicalWave_translate (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) (z : MinkowskiSpace) :
    classicalWave m hm (poincareActTestFn (pTrans v)⁻¹ f) z =
      classicalWave m hm f (z + v) := by
  suffices hF : classicalWaveFourier m hm (poincareActTestFn (pTrans v)⁻¹ f) z =
      classicalWaveFourier m hm f (z + v) by
    rw [classicalWave, classicalWave, hF]
  rw [pTrans_inv]
  unfold classicalWaveFourier
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [massShellRestrictionFn_pTrans, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, ← mul_assoc, ← Complex.exp_add]
  congr 2
  have hadd : WithLp.toLp 2 (z + v) = WithLp.toLp 2 z + WithLp.toLp 2 v := rfl
  have hneg : WithLp.toLp 2 (-v) = -(WithLp.toLp 2 v) := rfl
  rw [hadd, hneg, inner_add_left, inner_neg_left]
  push_cast
  ring

private theorem pd_classicalWave_translate (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) (μ : Fin 4) (z : MinkowskiSpace) :
    pd μ (classicalWave m hm (poincareActTestFn (pTrans v)⁻¹ f)) z =
      pd μ (classicalWave m hm f) (z + v) := by
  have hfun : classicalWave m hm (poincareActTestFn (pTrans v)⁻¹ f) =
      fun w => classicalWave m hm f (w + v) := funext (classicalWave_translate m hm v f)
  rw [hfun, pd, pd]
  have h1 := ((contDiff_classicalWave m hm f).differentiable (by simp) (z + v)).hasFDerivAt
  have h2 : HasFDerivAt (fun w : MinkowskiSpace => w + v) (ContinuousLinearMap.id ℝ _) z :=
    (hasFDerivAt_id z).add_const v
  have hcomp := h1.comp z h2
  change fderiv ℝ (classicalWave m hm f ∘ fun w : MinkowskiSpace => w + v) z (Pi.single μ 1) = _
  rw [hcomp.fderiv]
  rfl

private theorem cutWedgeModularEnergy_translate (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) :
    cutWedgeModularEnergy m hm 0 (poincareActTestFn (pTrans v)⁻¹ f) =
      cutWedgeModularEnergy m hm v f := by
  let vsp : Momentum := WithLp.toLp 2 ![v 1, v 2, v 3]
  have hst (x : Momentum) : spacetimePoint 0 x + v = spacetimePoint (v 0) (x + vsp) := by
    ext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [spacetimePoint]
    · change (spacetimePoint 0 x) k.succ + v k.succ = (x + vsp) k
      fin_cases k <;> rfl
  have hT (x : Momentum) :
      classicalWaveStressEnergy m hm
          (poincareActTestFn (pTrans v)⁻¹ f) (spacetimePoint 0 x) 0 0 =
        classicalWaveStressEnergy m hm f (spacetimePoint (v 0) (x + vsp)) 0 0 := by
    rw [classicalWaveStressEnergy_zero_zero_eq, classicalWaveStressEnergy_zero_zero_eq,
      pd_classicalWave_translate, pd_classicalWave_translate, pd_classicalWave_translate,
      pd_classicalWave_translate, classicalWave_translate, hst]
  unfold cutWedgeModularEnergy
  simp only [Pi.zero_apply]
  apply congrArg (fun r => 2 * Real.pi * r)
  have hmp : MeasurePreserving (fun x : Momentum => x + vsp) volume volume :=
    MeasureTheory.measurePreserving_add_right volume vsp
  have hpre : (fun x : Momentum => x + vsp) ⁻¹' rightHalfSpace v = rightHalfSpace 0 := by
    ext x
    change v 1 < (x + vsp) 0 ↔ (0 : ℝ) < x 0
    have hx : (x + vsp) 0 = x 0 + v 1 := rfl
    rw [hx]; constructor <;> intro h <;> linarith
  rw [← hmp.setIntegral_preimage_emb (Homeomorph.addRight vsp).measurableEmbedding
    (fun y => (y 0 - v 1) * classicalWaveStressEnergy m hm f (spacetimePoint (v 0) y) 0 0)
    (rightHalfSpace v), hpre]
  refine setIntegral_congr_fun
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).measurableSet fun x _ => ?_
  rw [hT x]
  have hx : (x + vsp) 0 = x 0 + v 1 := rfl
  rw [hx]; simp

private def zRotPiSp : Momentum ≃ₗᵢ[ℝ] Momentum where
  toFun p := WithLp.toLp 2 ![-p 0, -p 1, p 2]
  invFun p := WithLp.toLp 2 ![-p 0, -p 1, p 2]
  left_inv p := by apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp
  right_inv p := by apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp
  map_add' p q := by apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp <;> ring
  map_smul' r p := by apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp
  norm_map' p := by
    change ‖WithLp.toLp 2 ![-p 0, -p 1, p 2]‖ = ‖p‖
    have hsq : ‖WithLp.toLp 2 ![-p 0, -p 1, p 2]‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp [Fin.sum_univ_three]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![-p 0, -p 1, p 2]), norm_nonneg p]

private theorem classicalWave_zRotPi (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) (z : MinkowskiSpace) :
    classicalWave m hm (poincareActTestFn (pZRot v)⁻¹ f) z =
      classicalWave m hm f (lorentzAction (sl2c_to_lorentz zRotPi) z + v) := by
  suffices hF : classicalWaveFourier m hm (poincareActTestFn (pZRot v)⁻¹ f) z =
      classicalWaveFourier m hm f (lorentzAction (sl2c_to_lorentz zRotPi) z + v) by
    rw [classicalWave, classicalWave, hF]
  rw [poincareActTestFn_pZRot_inv]
  unfold classicalWaveFourier
  rw [PauliJordan.integral_massShell_eq_density, PauliJordan.integral_massShell_eq_density]
  have hmp : MeasurePreserving zRotPiSp volume volume :=
    zRotPiSp.measurePreserving
  rw [← hmp.integral_comp zRotPiSp.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  have hw : onShellEnergy m hm (zRotPiSp p) = onShellEnergy m hm p := by
    unfold onShellEnergy; rw [zRotPiSp.norm_map]
  have hmat : Matrix.mulVec (sl2c_to_lorentz zRotPi).val.transpose
        (WithLp.ofLp (massShellEmbed m hm (zRotPiSp p))) =
      WithLp.ofLp (massShellEmbed m hm p) := by
    ext j
    fin_cases j
    · simp only [sl2c_to_lorentz_zRotPi_val, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        massShellEmbed]
      simp [hw]
    · simp [sl2c_to_lorentz_zRotPi_val, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        massShellEmbed, zRotPiSp]
    · simp [sl2c_to_lorentz_zRotPi_val, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        massShellEmbed, zRotPiSp]
    · simp [sl2c_to_lorentz_zRotPi_val, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        massShellEmbed, zRotPiSp]
  have htr : massShellRestrictionFn m hm
        (poincareActTestFn (pZRot (-(lorentzAction (sl2c_to_lorentz zRotPi) v))) f) (zRotPiSp p) =
      Complex.exp ((2 * Real.pi * inner ℝ
          (WithLp.toLp 2 (-(lorentzAction (sl2c_to_lorentz zRotPi) v)))
          (massShellEmbed m hm (zRotPiSp p)) : ℝ) * Complex.I) *
        massShellRestrictionFn m hm f p := by
    unfold massShellRestrictionFn
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe]
    have hact := PoincareFourierAction.fourierInv_poincareActTestFn
      (pZRot (-(lorentzAction (sl2c_to_lorentz zRotPi) v))) f (massShellEmbed m hm (zRotPiSp p))
    change FourierTransform.fourierInv (fun x =>
        (poincareActTestFn (pZRot (-(lorentzAction (sl2c_to_lorentz zRotPi) v))) f x : ℂ))
        (massShellEmbed m hm (zRotPiSp p)) =
      _ * FourierTransform.fourierInv (fun x => (f x : ℂ)) (massShellEmbed m hm p)
    rw [hact]
    apply congrArg (fun q =>
      Complex.exp ((2 * Real.pi * inner ℝ
          (WithLp.toLp 2 (-(lorentzAction (sl2c_to_lorentz zRotPi) v)))
          (massShellEmbed m hm (zRotPiSp p)) : ℝ) * Complex.I) *
        FourierTransform.fourierInv (fun x => (f x : ℂ)) q)
    change WithLp.toLp 2 (Matrix.mulVec (sl2c_to_lorentz zRotPi).val.transpose
      (WithLp.ofLp (massShellEmbed m hm (zRotPiSp p)))) = _
    rw [hmat, WithLp.toLp_ofLp]
  rw [hw, htr, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.real_smul, Complex.real_smul]
  apply congrArg (fun w => ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) * w)
  rw [← mul_assoc, ← Complex.exp_add]
  apply congrArg (fun w => w * starRingEnd ℂ (massShellRestrictionFn m hm f p))
  apply congrArg Complex.exp
  have hinner4 (a : MinkowskiSpace) (b : Momentum) :
      inner ℝ (WithLp.toLp 2 a) (massShellEmbed m hm b) =
        a 0 * onShellEnergy m hm b + a 1 * b 0 + a 2 * b 1 + a 3 * b 2 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_four, massShellEmbed, RCLike.inner_apply,
      conj_trivial]
    change onShellEnergy m hm b * a 0 + b 0 * a 1 + b 1 * a 2 + b 2 * a 3 = _
    ring
  have hzsp0 : (zRotPiSp p) 0 = -p 0 := rfl
  have hzsp1 : (zRotPiSp p) 1 = -p 1 := rfl
  have hzsp2 : (zRotPiSp p) 2 = p 2 := rfl
  have hin : inner ℝ (WithLp.toLp 2 z) (massShellEmbed m hm (zRotPiSp p)) -
      inner ℝ (WithLp.toLp 2 (-(lorentzAction (sl2c_to_lorentz zRotPi) v)))
        (massShellEmbed m hm (zRotPiSp p)) =
      inner ℝ (WithLp.toLp 2 (lorentzAction (sl2c_to_lorentz zRotPi) z + v))
        (massShellEmbed m hm p) := by
    rw [hinner4, hinner4, hinner4, hw, hzsp0, hzsp1, hzsp2, lorentzAction_zRotPi,
      lorentzAction_zRotPi]
    simp only [Pi.add_apply, Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hcast : ((2 * Real.pi * inner ℝ (WithLp.toLp 2 z) (massShellEmbed m hm (zRotPiSp p)) : ℝ) : ℂ) *
        Complex.I +
      ((2 * Real.pi * inner ℝ (WithLp.toLp 2 (-(lorentzAction (sl2c_to_lorentz zRotPi) v)))
          (massShellEmbed m hm (zRotPiSp p)) : ℝ) : ℂ) * (-Complex.I) =
      ((2 * Real.pi * inner ℝ (WithLp.toLp 2 (lorentzAction (sl2c_to_lorentz zRotPi) z + v))
          (massShellEmbed m hm p) : ℝ) : ℂ) * Complex.I := by
    rw [← hin]; push_cast; ring
  rw [hcast]

private theorem cutWedgeModularEnergy_zRotPi (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) :
    cutWedgeModularEnergy m hm 0 (poincareActTestFn (pZRot v)⁻¹ f) =
      cutLeftWedgeModularEnergy m hm v f := by
  let R4 : MinkowskiSpace →L[ℝ] MinkowskiSpace :=
    { toFun := fun w => lorentzAction (sl2c_to_lorentz zRotPi) w
      map_add' := fun a b => by
        ext j; fin_cases j <;> simp [lorentzAction_zRotPi] <;> ring
      map_smul' := fun r a => by
        ext j; fin_cases j <;> simp [lorentzAction_zRotPi]
      cont := continuous_pi fun j => by
        fin_cases j
        · exact (continuous_apply (0 : Fin 4)).congr fun a => by simp [lorentzAction_zRotPi]
        · exact (continuous_apply (1 : Fin 4)).neg.congr fun a => by simp [lorentzAction_zRotPi]
        · exact (continuous_apply (2 : Fin 4)).neg.congr fun a => by simp [lorentzAction_zRotPi]
        · exact (continuous_apply (3 : Fin 4)).congr fun a => by simp [lorentzAction_zRotPi] }
  have hpd (μ : Fin 4) (z : MinkowskiSpace) :
      pd μ (classicalWave m hm (poincareActTestFn (pZRot v)⁻¹ f)) z =
        (if μ = 1 ∨ μ = 2 then (-1 : ℝ) else 1) *
          pd μ (classicalWave m hm f) (R4 z + v) := by
    have hfun : classicalWave m hm (poincareActTestFn (pZRot v)⁻¹ f) =
        fun w => classicalWave m hm f (R4 w + v) := funext (classicalWave_zRotPi m hm v f)
    rw [hfun, pd, pd]
    have h1 := ((contDiff_classicalWave m hm f).differentiable (by simp) (R4 z + v)).hasFDerivAt
    have h2 : HasFDerivAt (fun w : MinkowskiSpace => R4 w + v) R4 z := R4.hasFDerivAt.add_const v
    have hcomp := h1.comp z h2
    change fderiv ℝ (classicalWave m hm f ∘ fun w : MinkowskiSpace => R4 w + v) z
      (Pi.single μ 1) = _
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    have hv : R4 (Pi.single μ 1) = (if μ = 1 ∨ μ = 2 then (-1 : ℝ) else 1) • Pi.single μ 1 := by
      ext j
      fin_cases μ <;> fin_cases j <;> simp [R4, lorentzAction_zRotPi]
    rw [hv, map_smul, smul_eq_mul]
  let vsp : Momentum := WithLp.toLp 2 ![v 1, v 2, v 3]
  have hst (x : Momentum) :
      R4 (spacetimePoint 0 x) + v = spacetimePoint (v 0) (zRotPiSp x + vsp) := by
    ext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [R4, lorentzAction_zRotPi, spacetimePoint]
    · change (R4 (spacetimePoint 0 x)) k.succ + v k.succ = (zRotPiSp x + vsp) k
      fin_cases k <;> simp [R4, lorentzAction_zRotPi, spacetimePoint, zRotPiSp, vsp]
  have hT (x : Momentum) :
      classicalWaveStressEnergy m hm
          (poincareActTestFn (pZRot v)⁻¹ f) (spacetimePoint 0 x) 0 0 =
        classicalWaveStressEnergy m hm f (spacetimePoint (v 0) (zRotPiSp x + vsp)) 0 0 := by
    rw [classicalWaveStressEnergy_zero_zero_eq, classicalWaveStressEnergy_zero_zero_eq,
      hpd 0, hpd 1, hpd 2, hpd 3, classicalWave_zRotPi]
    rw [show lorentzAction (sl2c_to_lorentz zRotPi) (spacetimePoint 0 x) + v =
      R4 (spacetimePoint 0 x) + v from rfl, hst]
    norm_num
  unfold cutWedgeModularEnergy cutLeftWedgeModularEnergy
  simp only [Pi.zero_apply]
  apply congrArg (fun r => 2 * Real.pi * r)
  let φ : Momentum ≃ₜ Momentum := zRotPiSp.toHomeomorph.trans (Homeomorph.addRight vsp)
  have hmp : MeasurePreserving φ volume volume :=
    (MeasureTheory.measurePreserving_add_right volume vsp).comp zRotPiSp.measurePreserving
  have hpre : φ ⁻¹' leftHalfSpace v = rightHalfSpace 0 := by
    ext x
    change (zRotPiSp x + vsp) 0 < v 1 ↔ (0 : ℝ) < x 0
    have hx : (zRotPiSp x + vsp) 0 = -x 0 + v 1 := rfl
    rw [hx]; constructor <;> intro h <;> linarith
  rw [← hmp.setIntegral_preimage_emb φ.measurableEmbedding
    (fun y => (v 1 - y 0) * classicalWaveStressEnergy m hm f (spacetimePoint (v 0) y) 0 0)
    (leftHalfSpace v), hpre]
  refine setIntegral_congr_fun
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).measurableSet fun x _ => ?_
  rw [hT x]
  have hx : φ x = zRotPiSp x + vsp := rfl
  have hx0 : (zRotPiSp x + vsp) 0 = -x 0 + v 1 := rfl
  rw [hx, hx0]
  simp

private theorem cutWedgeModularEnergy_nonneg (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) :
    0 ≤ cutWedgeModularEnergy m hm v f := by
  unfold cutWedgeModularEnergy
  exact mul_nonneg (by positivity) (setIntegral_nonneg
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).measurableSet fun x hx =>
      mul_nonneg (sub_nonneg.mpr (le_of_lt hx))
        (classicalWaveStressEnergy_zero_zero_nonneg m hm f _))

private theorem cutLeftWedgeModularEnergy_nonneg (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) :
    0 ≤ cutLeftWedgeModularEnergy m hm v f := by
  rw [← cutWedgeModularEnergy_zRotPi]
  exact cutWedgeModularEnergy_nonneg m hm 0 _

private theorem cutWedgeModularEnergy_sub_cutLeftWedgeModularEnergy_eq (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) :
    cutWedgeModularEnergy m hm v f - cutLeftWedgeModularEnergy m hm v f =
      wedgeCoherentModularEnergy m hm f - wedgeShiftEnergyFlux m hm v f := by
  have hsh := wedgeCoherentModularEnergy_shift_formula m hm v f
  have hleft_tr : cutLeftWedgeModularEnergy m hm 0
        (poincareActTestFn (pTrans v)⁻¹ f) =
      cutLeftWedgeModularEnergy m hm v f := by
    rw [← cutWedgeModularEnergy_zRotPi, ← cutWedgeModularEnergy_zRotPi]
    have hmul : (pZRot v)⁻¹ = (pZRot 0)⁻¹ * (pTrans v)⁻¹ := by
      rw [← mul_inv_rev]
      congr 1
      apply Prod.ext
      · change v = v + lorentzAction (sl2c_to_lorentz (1 : SL2C)) 0; simp [lorentzAction]
      · change zRotPi = 1 * zRotPi; simp
    rw [hmul, poincareActTestFn_mul]
  rw [← cutWedgeModularEnergy_translate m hm v f, ← hleft_tr,
    cutWedge_sub_cutLeftWedge_zero_eq_boost, pTrans_inv]
  exact hsh

private theorem classicalWave_eq_zero_on_leftRindlerWedge_of_supp_right (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4)
    (hfW : Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge)
    {z : MinkowskiSpace} (hz : z ∈ leftRindlerWedge) :
    classicalWave m hm f z = 0 := by
  rw [classicalWave_eq_neg_scale_distribution]
  suffices h0 : PauliJordan.distribution m hm
      (poincareActTestFn (pTrans (-z)) f) = 0 by
    rw [h0, mul_zero]
  apply PauliJordan.distribution_eq_zero_of_spacelike
  intro y hy
  have hyf : f (y + WithLp.toLp 2 z) ≠ 0 := by
    have hval : poincareActTestFn (pTrans (-z)) f y = f (y + WithLp.toLp 2 z) := by
      unfold pTrans mkP
      rw [poincareActTestFn_translation_apply]
      congr 1
      apply WithLp.ofLp_injective 2
      ext j
      simp [sub_neg_eq_add]
    rwa [hval] at hy
  have hmem : WithLp.ofLp (y + WithLp.toLp 2 z) ∈ rightRindlerWedge := hfW hyf
  change |y 0 + z 0| < y 1 + z 1 at hmem
  change |z 0| < -z 1 at hz
  have hy0 : |y 0| < y 1 := by
    have htri : |y 0| ≤ |y 0 + z 0| + |z 0| := by
      have h := abs_sub (y 0 + z 0) (z 0)
      simpa only [add_sub_cancel_right] using h
    linarith
  rw [PauliJordan.lorentzSquare_coordinates]
  have hy1_pos : 0 < y 1 := lt_of_le_of_lt (abs_nonneg _) hy0
  have hsq : (y 0) ^ 2 < (y 1) ^ 2 := by
    simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg (y 0)) hy1_pos.le).mpr hy0
  nlinarith [sq_nonneg (y 2), sq_nonneg (y 3)]

private theorem pd_classicalWave_eq_zero_on_leftHalf_of_supp_right (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4)
    (hfW : Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge)
    {x : Momentum} (hx : x ∈ leftHalfSpace 0) :
    classicalWave m hm f (spacetimePoint 0 x) = 0 ∧
      ∀ μ : Fin 4, pd μ (classicalWave m hm f) (spacetimePoint 0 x) = 0 := by
  have hzL : spacetimePoint 0 x ∈ leftRindlerWedge := by
    change |(0 : ℝ)| < -x 0
    rw [abs_zero]
    change x 0 < 0 at hx
    linarith
  have hopen : IsOpen leftRindlerWedge :=
    isOpen_lt (continuous_abs.comp (continuous_apply (0 : Fin 4)))
      (continuous_apply (1 : Fin 4)).neg
  have hev : classicalWave m hm f =ᶠ[𝓝 (spacetimePoint 0 x)] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (hopen.mem_nhds hzL) fun w hw =>
      classicalWave_eq_zero_on_leftRindlerWedge_of_supp_right m hm f hfW hw
  refine ⟨classicalWave_eq_zero_on_leftRindlerWedge_of_supp_right m hm f hfW hzL, fun μ => ?_⟩
  rw [pd, hev.fderiv_eq, fderiv_const_apply, _root_.zero_apply]

private theorem cutLeftWedgeModularEnergy_eq_zero_of_supp_right (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4)
    (hfW : Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge) :
    cutLeftWedgeModularEnergy m hm 0 f = 0 := by
  unfold cutLeftWedgeModularEnergy
  simp only [Pi.zero_apply]
  suffices h0 : ∫ x : Momentum in leftHalfSpace 0,
      (0 - x 0) * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0 = 0 by
    rw [h0, mul_zero]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
  obtain ⟨h0, hpd⟩ := pd_classicalWave_eq_zero_on_leftHalf_of_supp_right m hm f hfW hx
  rw [classicalWaveStressEnergy_zero_zero_eq, h0, hpd 0, hpd 1, hpd 2, hpd 3]
  ring

private theorem classicalWave_sub (m : ℝ) (hm : 0 < m) (f g : SchwartzSpace4)
    (z : MinkowskiSpace) :
    classicalWave m hm (f - g) z = classicalWave m hm f z - classicalWave m hm g z := by
  rw [classicalWave_eq_neg_scale_distribution, classicalWave_eq_neg_scale_distribution,
    classicalWave_eq_neg_scale_distribution, poincareActTestFn_sub, map_sub]
  ring

private theorem cutLeftWedgeModularEnergy_sub_eq_of_supp_right (m : ℝ) (hm : 0 < m)
    (f h : SchwartzSpace4)
    (hhW : Function.support (h : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge) :
    cutLeftWedgeModularEnergy m hm 0 (f - h) = cutLeftWedgeModularEnergy m hm 0 f := by
  unfold cutLeftWedgeModularEnergy
  simp only [Pi.zero_apply]
  apply congrArg (fun r => 2 * Real.pi * r)
  refine setIntegral_congr_fun
    (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).measurableSet fun x hx => ?_
  obtain ⟨hh0, hhpd⟩ := pd_classicalWave_eq_zero_on_leftHalf_of_supp_right m hm h hhW hx
  have hpd_sub (μ : Fin 4) :
      pd μ (classicalWave m hm (f - h)) (spacetimePoint 0 x) =
        pd μ (classicalWave m hm f) (spacetimePoint 0 x) := by
    have hfun : classicalWave m hm (f - h) = classicalWave m hm f - classicalWave m hm h :=
      funext (classicalWave_sub m hm f h)
    rw [hfun, pd, fderiv_sub
      ((contDiff_classicalWave m hm f).differentiable (by simp) _)
      ((contDiff_classicalWave m hm h).differentiable (by simp) _)]
    change pd μ (classicalWave m hm f) (spacetimePoint 0 x) -
        pd μ (classicalWave m hm h) (spacetimePoint 0 x) = _
    rw [hhpd μ, sub_zero]
  rw [classicalWaveStressEnergy_zero_zero_eq, classicalWaveStressEnergy_zero_zero_eq,
    classicalWave_sub, hh0, sub_zero, hpd_sub 0, hpd_sub 1, hpd_sub 2, hpd_sub 3]

private theorem ofLp_equiv_symm (w : Fin 4 → ℝ) :
    WithLp.ofLp ((WithLp.equiv 2 (Fin 4 → ℝ)).symm w) = w := rfl

private theorem cutWedgeModularEnergy_eq_zero_of_supp_left (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4)
    (hfLv : Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' shiftedLeftRindlerWedge v) :
    cutWedgeModularEnergy m hm v f = 0 := by
  have hsuppR : Function.support ((poincareActTestFn (pZRot v)⁻¹ f :
      SchwartzSpace4) : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge := by
    intro x hx
    rw [Function.mem_support] at hx
    rw [poincareActTestFn_pZRot_inv, poincareActTestFn_apply] at hx
    have hcoord :
        poincareInverseCoordinate (pZRot (-(lorentzAction (sl2c_to_lorentz zRotPi) v)))
            ((WithLp.equiv 2 (Fin 4 → ℝ)) x) =
          lorentzAction (sl2c_to_lorentz zRotPi) (WithLp.ofLp x) + v := by
      unfold poincareInverseCoordinate pZRot mkP
      have hinvL : (sl2c_to_lorentz zRotPi)⁻¹ = sl2c_to_lorentz zRotPi :=
        (eq_inv_of_mul_eq_one_right sl2c_to_lorentz_zRotPi_sq).symm
      rw [hinvL]
      change lorentzAction (sl2c_to_lorentz zRotPi)
        (WithLp.ofLp x - (-(lorentzAction (sl2c_to_lorentz zRotPi) v))) = _
      rw [lorentzAction_zRotPi, lorentzAction_zRotPi, lorentzAction_zRotPi]
      ext j
      fin_cases j <;> simp <;> ring
    have hmem := hfLv hx
    rw [Set.mem_preimage, ofLp_equiv_symm, hcoord] at hmem
    change |(lorentzAction (sl2c_to_lorentz zRotPi) (WithLp.ofLp x) + v) 0 - v 0| <
      -((lorentzAction (sl2c_to_lorentz zRotPi) (WithLp.ofLp x) + v) 1 - v 1) at hmem
    rw [lorentzAction_zRotPi] at hmem
    change |x 0| < x 1
    simpa using hmem
  have hback : cutWedgeModularEnergy m hm v f =
      cutLeftWedgeModularEnergy m hm 0 (poincareActTestFn (pZRot v)⁻¹ f) := by
    rw [← cutWedgeModularEnergy_zRotPi, poincareActTestFn_pZRot_zero_inv_comp,
      cutWedgeModularEnergy_translate]
  rw [hback]
  exact cutLeftWedgeModularEnergy_eq_zero_of_supp_right m hm _ hsuppR

end ClassicalWaveCauchyAndEnergy

section CauchyToTestAndSplitApprox

open PhysProof.CoordinateCurvature (pd)
open scoped ContDiff

private def sinOverOmega (m : ℝ) (hm : 0 < m) (t : ℝ) (p : Momentum) : ℝ :=
  Real.sin (2 * Real.pi * t * onShellEnergy m hm p) / onShellEnergy m hm p

private def cosTwoPiOmega (m : ℝ) (hm : 0 < m) (t : ℝ) (p : Momentum) : ℝ :=
  2 * Real.pi * Real.cos (2 * Real.pi * t * onShellEnergy m hm p)

private theorem classicalSolution_eq_fourier (m : ℝ) (hm : 0 < m)
    (h : PauliJordan.SpatialSchwartz) (t : ℝ) (x : Momentum) :
    (PauliJordan.classicalSolution m hm h t x : ℂ) =
      FourierTransform.fourier
        (fun p : Momentum => (sinOverOmega m hm t p : ℂ) * PauliJordan.spatialInverseFourier h p)
        x := by
  have hcf : PauliJordan.classicalFourier m hm h (t, x) =
      ∫ p : Momentum,
        ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) *
          (Complex.exp ((2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I) *
            (Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
              PauliJordan.spatialInverseFourier h p)) := by
    rw [PauliJordan.classicalFourier_apply, PauliJordan.integral_massShell_eq_density]
    calc ∫ p : Momentum,
          (1 / (2 * onShellEnergy m hm p) : ℝ) •
            (PauliJordan.timePhase m hm t p *
              ((Real.fourierChar (inner ℝ x p) : ℂ) * PauliJordan.spatialInverseFourier h (-p)))
        = ∫ p : Momentum,
            (1 / (2 * onShellEnergy m hm (-p)) : ℝ) •
              (PauliJordan.timePhase m hm t (-p) *
                ((Real.fourierChar (inner ℝ x (-p)) : ℂ) *
                  PauliJordan.spatialInverseFourier h (-(-p)))) :=
          (MeasureTheory.integral_neg_eq_self _ volume).symm
      _ = _ := by
          refine integral_congr_ae (ae_of_all _ fun p => ?_)
          dsimp only
          have hw : onShellEnergy m hm (-p) = onShellEnergy m hm p := by simp [onShellEnergy]
          rw [hw, neg_neg, Complex.real_smul]
          apply congrArg (fun w => ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) * w)
          rw [PauliJordan.timePhase, hw]
          apply congrArg (fun w =>
            Complex.exp ((2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I) * w)
          rw [Real.fourierChar_apply, inner_neg_right, real_inner_comm x p]
          apply congrArg (· * PauliJordan.spatialInverseFourier h p)
          apply congrArg Complex.exp
          push_cast
          ring
  have hcf_conj : starRingEnd ℂ (PauliJordan.classicalFourier m hm h (t, x)) =
      ∫ p : Momentum,
        ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) *
          (Complex.exp ((-2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I) *
            (Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
              PauliJordan.spatialInverseFourier h p)) := by
    rw [hcf, ← integral_conj]
    calc ∫ p : Momentum,
          starRingEnd ℂ (((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) *
            (Complex.exp ((2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I) *
              (Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
                PauliJordan.spatialInverseFourier h p)))
        = ∫ p : Momentum,
            starRingEnd ℂ (((1 / (2 * onShellEnergy m hm (-p)) : ℝ) : ℂ) *
              (Complex.exp ((2 * Real.pi * t * onShellEnergy m hm (-p) : ℝ) * Complex.I) *
                (Complex.exp ((-2 * Real.pi * inner ℝ (-p) x : ℝ) * Complex.I) *
                  PauliJordan.spatialInverseFourier h (-p)))) :=
          (MeasureTheory.integral_neg_eq_self _ volume).symm
      _ = _ := by
          refine integral_congr_ae (ae_of_all _ fun p => ?_)
          dsimp only
          have hw : onShellEnergy m hm (-p) = onShellEnergy m hm p := by simp [onShellEnergy]
          rw [hw, map_mul, Complex.conj_ofReal, map_mul, map_mul,
            ← Complex.exp_conj, ← Complex.exp_conj, map_mul, map_mul,
            Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
            PauliJordan.spatialInverseFourier_neg, Complex.conj_conj, inner_neg_left]
          apply congrArg (fun w => ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) * w)
          apply congrArg₂ (· * ·)
          · apply congrArg Complex.exp; push_cast; ring
          · apply congrArg (· * PauliJordan.spatialInverseFourier h p)
            apply congrArg Complex.exp; push_cast; ring
  have hint_fn (s : ℝ) : Integrable (fun p : Momentum =>
      ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) *
        (Complex.exp ((2 * Real.pi * s * onShellEnergy m hm p : ℝ) * Complex.I) *
          (Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
            PauliJordan.spatialInverseFourier h p))) := by
    have hnorm_int : Integrable (fun p : Momentum => ‖PauliJordan.spatialInverseFourier h p‖) :=
      (PauliJordan.spatialInverseFourier h).integrable.norm
    have hcont : Continuous (fun p : Momentum =>
        ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) *
          (Complex.exp ((2 * Real.pi * s * onShellEnergy m hm p : ℝ) * Complex.I) *
            (Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
              PauliJordan.spatialInverseFourier h p))) := by
      have hw : Continuous (onShellEnergy m hm) := (onShellEnergy_contDiff m hm).continuous
      have h1 : Continuous (fun p : Momentum => ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (continuous_const.div (continuous_const.mul hw) fun p =>
            mul_ne_zero two_ne_zero (onShellEnergy_pos m hm p).ne')
      have h2 : Continuous (fun p : Momentum =>
          Complex.exp ((2 * Real.pi * s * onShellEnergy m hm p : ℝ) * Complex.I)) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul hw)).mul continuous_const)
      have h3 : Continuous (fun p : Momentum =>
          Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I)) := by fun_prop
      exact h1.mul (h2.mul (h3.mul (PauliJordan.spatialInverseFourier h).continuous))
    refine (hnorm_int.const_mul (1 / (2 * m))).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul, one_mul,
      Real.norm_of_nonneg
        (one_div_nonneg.mpr (mul_nonneg two_pos.le (onShellEnergy_pos m hm p).le))]
    have hle : m ≤ onShellEnergy m hm p := by
      unfold onShellEnergy
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg ‖p‖))
    exact mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by positivity) (by linarith)) (norm_nonneg _)
  have him : (PauliJordan.classicalSolution m hm h t x : ℂ) =
      (-Complex.I) * (PauliJordan.classicalFourier m hm h (t, x) -
        starRingEnd ℂ (PauliJordan.classicalFourier m hm h (t, x))) := by
    rw [PauliJordan.classicalSolution, Complex.sub_conj]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [him, hcf_conj, hcf]
  have hint_neg : Integrable (fun p : Momentum =>
      ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) *
        (Complex.exp ((-2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I) *
          (Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
            PauliJordan.spatialInverseFourier h p))) := by
    simpa only [mul_neg, neg_mul] using hint_fn (-t)
  rw [← integral_sub (hint_fn t) hint_neg, ← integral_const_mul, Real.fourier_eq']
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only [sinOverOmega]
  have hsin : Complex.exp ((2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I) -
      Complex.exp ((-2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I) =
      2 * Complex.I * (Real.sin (2 * Real.pi * t * onShellEnergy m hm p) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : (-((2 * Real.pi * t * onShellEnergy m hm p : ℝ) : ℂ)) * Complex.I =
        ((-2 * Real.pi * t * onShellEnergy m hm p : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1]
    have hne : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    field_simp [hne]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hsub :
      ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) *
          (Complex.exp ((2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I) *
            (Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
              PauliJordan.spatialInverseFourier h p)) -
        ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) *
          (Complex.exp ((-2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I) *
            (Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
              PauliJordan.spatialInverseFourier h p)) =
      ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) *
        ((Complex.exp ((2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I) -
          Complex.exp ((-2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I)) *
          (Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
            PauliJordan.spatialInverseFourier h p)) := by ring
  rw [hsub, hsin]
  have hw_ne : (onShellEnergy m hm p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm p).ne'
  have hexp_eq : Complex.exp (((-2 * Real.pi * inner ℝ p x : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-(2 * (Real.pi : ℂ) * (inner ℝ p x : ℂ) * Complex.I)) := by
    apply congrArg Complex.exp; push_cast; ring
  have hexp_rhs : Complex.exp (((-2 * Real.pi * inner ℝ p x : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((-2 * (Real.pi : ℂ) * (inner ℝ p x : ℂ)) * Complex.I) := by
    apply congrArg Complex.exp; push_cast; ring
  change -Complex.I *
      (((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) *
        (2 * Complex.I * (Real.sin (2 * Real.pi * t * onShellEnergy m hm p) : ℂ) *
          (Complex.exp (((-2 * Real.pi * inner ℝ p x : ℝ) : ℂ) * Complex.I) *
            PauliJordan.spatialInverseFourier h p))) =
    Complex.exp (((-2 * Real.pi * inner ℝ p x : ℝ) : ℂ) * Complex.I) *
      (((Real.sin (2 * Real.pi * t * onShellEnergy m hm p) / onShellEnergy m hm p : ℝ) : ℂ) *
        PauliJordan.spatialInverseFourier h p)
  push_cast
  field_simp [hw_ne]
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem fieldJet_time_eq_fourier (m : ℝ) (hm : 0 < m)
    (h : PauliJordan.SpatialSchwartz) (t : ℝ) (x : Momentum) :
    (PauliJordan.fieldJet m hm h PauliJordan.timeDirection (t, x) : ℂ) =
      FourierTransform.fourier
        (fun p : Momentum => (cosTwoPiOmega m hm t p : ℂ) * PauliJordan.spatialInverseFourier h p)
        x := by
  have hfj_eq : PauliJordan.fieldJet m hm h PauliJordan.timeDirection (t, x) =
      PauliJordan.timeVelocity m hm t (PauliJordan.reflectedTranslation x h) := by
    have hd1 : HasDerivAt (fun s : ℝ => PauliJordan.classicalSolution m hm h s x)
        (PauliJordan.fieldJet m hm h PauliJordan.timeDirection (t, x)) t := by
      have hf := ((PauliJordan.contDiff_energyField m hm h).differentiable (by simp)
        (t, x)).hasFDerivAt
      have hpath : HasDerivAt (fun s : ℝ => (s, x)) PauliJordan.timeDirection t :=
        (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
      exact hf.comp_hasDerivAt t hpath
    have hd2 : HasDerivAt (fun s : ℝ => PauliJordan.classicalSolution m hm h s x)
        (PauliJordan.timeVelocity m hm t (PauliJordan.reflectedTranslation x h)) t := by
      simpa only [PauliJordan.classicalSolution_eq_timeKernel] using
        PauliJordan.hasDerivAt_timeKernel m hm (PauliJordan.reflectedTranslation x h) t
    exact hd1.unique hd2
  let J : ℂ := PauliJordan.timePhaseIntegral m hm t
    (PauliJordan.timeMultiplier m hm
      (PauliJordan.spatialInverseFourier (PauliJordan.reflectedTranslation x h)))
  have hvel : PauliJordan.timeVelocity m hm t (PauliJordan.reflectedTranslation x h) = 2 * J.im :=
    rfl
  have hJ : J = ∫ p : Momentum,
      ((Real.pi : ℂ) * Complex.I) *
        (Complex.exp ((2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I) *
          (Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
            PauliJordan.spatialInverseFourier h p)) := by
    change (∫ p : Momentum,
        PauliJordan.timePhase m hm t p *
          PauliJordan.timeMultiplier m hm
            (PauliJordan.spatialInverseFourier (PauliJordan.reflectedTranslation x h)) p
        ∂(massShellMeasure m hm)) = _
    rw [PauliJordan.integral_massShell_eq_density]
    calc ∫ p : Momentum,
          (1 / (2 * onShellEnergy m hm p) : ℝ) •
            (PauliJordan.timePhase m hm t p *
              PauliJordan.timeMultiplier m hm
                (PauliJordan.spatialInverseFourier (PauliJordan.reflectedTranslation x h)) p)
        = ∫ p : Momentum,
            (1 / (2 * onShellEnergy m hm (-p)) : ℝ) •
              (PauliJordan.timePhase m hm t (-p) *
                PauliJordan.timeMultiplier m hm
                  (PauliJordan.spatialInverseFourier (PauliJordan.reflectedTranslation x h)) (-p)) :=
          (MeasureTheory.integral_neg_eq_self _ volume).symm
      _ = _ := by
          refine integral_congr_ae (ae_of_all _ fun p => ?_)
          dsimp only
          have hw : onShellEnergy m hm (-p) = onShellEnergy m hm p := by simp [onShellEnergy]
          have hw_ne : (onShellEnergy m hm p : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm p).ne'
          rw [PauliJordan.timeMultiplier_apply, hw,
            PauliJordan.spatialInverseFourier_reflectedTranslation, neg_neg,
            PauliJordan.timePhase, hw, Real.fourierChar_apply, inner_neg_right,
            real_inner_comm x p, Complex.real_smul]
          have hexp : Complex.exp (((2 * Real.pi * -(inner ℝ x p) : ℝ) : ℂ) * Complex.I) =
              Complex.exp (((-2 * Real.pi * inner ℝ x p : ℝ) : ℂ) * Complex.I) := by
            apply congrArg Complex.exp; push_cast; ring
          rw [hexp]
          push_cast
          field_simp [hw_ne]
  have hJ_conj : starRingEnd ℂ J = ∫ p : Momentum,
      (-((Real.pi : ℂ) * Complex.I)) *
        (Complex.exp ((-2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I) *
          (Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
            PauliJordan.spatialInverseFourier h p)) := by
    rw [hJ, ← integral_conj]
    calc ∫ p : Momentum,
          starRingEnd ℂ (((Real.pi : ℂ) * Complex.I) *
            (Complex.exp ((2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I) *
              (Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
                PauliJordan.spatialInverseFourier h p)))
        = ∫ p : Momentum,
            starRingEnd ℂ (((Real.pi : ℂ) * Complex.I) *
              (Complex.exp ((2 * Real.pi * t * onShellEnergy m hm (-p) : ℝ) * Complex.I) *
                (Complex.exp ((-2 * Real.pi * inner ℝ (-p) x : ℝ) * Complex.I) *
                  PauliJordan.spatialInverseFourier h (-p)))) :=
          (MeasureTheory.integral_neg_eq_self _ volume).symm
      _ = _ := by
          refine integral_congr_ae (ae_of_all _ fun p => ?_)
          dsimp only
          have hw : onShellEnergy m hm (-p) = onShellEnergy m hm p := by simp [onShellEnergy]
          rw [hw, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I,
            map_mul, map_mul, ← Complex.exp_conj, ← Complex.exp_conj,
            map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
            PauliJordan.spatialInverseFourier_neg, Complex.conj_conj, inner_neg_left]
          have h1 : (Real.pi : ℂ) * -Complex.I = -((Real.pi : ℂ) * Complex.I) := by ring
          rw [h1]
          apply congrArg (fun w => -((Real.pi : ℂ) * Complex.I) * w)
          apply congrArg₂ (· * ·)
          · apply congrArg Complex.exp; push_cast; ring
          · apply congrArg (· * PauliJordan.spatialInverseFourier h p)
            apply congrArg Complex.exp; push_cast; ring
  have hint_fn (c : ℂ) (s : ℝ) : Integrable (fun p : Momentum =>
      c * (Complex.exp ((2 * Real.pi * s * onShellEnergy m hm p : ℝ) * Complex.I) *
        (Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
          PauliJordan.spatialInverseFourier h p))) := by
    have hnorm_int : Integrable (fun p : Momentum => ‖PauliJordan.spatialInverseFourier h p‖) :=
      (PauliJordan.spatialInverseFourier h).integrable.norm
    have hcont : Continuous (fun p : Momentum =>
        c * (Complex.exp ((2 * Real.pi * s * onShellEnergy m hm p : ℝ) * Complex.I) *
          (Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
            PauliJordan.spatialInverseFourier h p))) := by
      have hw : Continuous (onShellEnergy m hm) := (onShellEnergy_contDiff m hm).continuous
      have h2 : Continuous (fun p : Momentum =>
          Complex.exp ((2 * Real.pi * s * onShellEnergy m hm p : ℝ) * Complex.I)) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul hw)).mul continuous_const)
      have h3 : Continuous (fun p : Momentum =>
          Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I)) := by fun_prop
      exact continuous_const.mul (h2.mul (h3.mul (PauliJordan.spatialInverseFourier h).continuous))
    refine (hnorm_int.const_mul ‖c‖).mono' hcont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_exp_ofReal_mul_I, one_mul, one_mul]
  have him : (PauliJordan.fieldJet m hm h PauliJordan.timeDirection (t, x) : ℂ) =
      (-Complex.I) * (J - starRingEnd ℂ J) := by
    rw [hfj_eq, hvel, Complex.sub_conj]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [him, hJ_conj, hJ]
  have hint_neg : Integrable (fun p : Momentum =>
      (-((Real.pi : ℂ) * Complex.I)) *
        (Complex.exp ((-2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I) *
          (Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
            PauliJordan.spatialInverseFourier h p))) := by
    simpa only [mul_neg, neg_mul] using hint_fn (-((Real.pi : ℂ) * Complex.I)) (-t)
  rw [← integral_sub (hint_fn ((Real.pi : ℂ) * Complex.I) t) hint_neg,
    ← integral_const_mul, Real.fourier_eq']
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only [cosTwoPiOmega]
  have hcos : Complex.exp ((2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I) +
      Complex.exp ((-2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I) =
      2 * (Real.cos (2 * Real.pi * t * onShellEnergy m hm p) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : (-((2 * Real.pi * t * onShellEnergy m hm p : ℝ) : ℂ)) * Complex.I =
        ((-2 * Real.pi * t * onShellEnergy m hm p : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1]
    ring
  have hadd :
      ((Real.pi : ℂ) * Complex.I) *
          (Complex.exp ((2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I) *
            (Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
              PauliJordan.spatialInverseFourier h p)) -
        (-((Real.pi : ℂ) * Complex.I)) *
          (Complex.exp ((-2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I) *
            (Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
              PauliJordan.spatialInverseFourier h p)) =
      ((Real.pi : ℂ) * Complex.I) *
        ((Complex.exp ((2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I) +
          Complex.exp ((-2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I)) *
          (Complex.exp ((-2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
            PauliJordan.spatialInverseFourier h p)) := by ring
  rw [hadd, hcos]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem fieldJet_time_eq_zero_of_initial_ball (m : ℝ) (hm : 0 < m)
    (h : PauliJordan.SpatialSchwartz) (t : ℝ) (x₀ : Momentum) {δ : ℝ} (hδ : 0 < δ)
    (hzero : ∀ y ∈ Metric.closedBall x₀ (|t| + δ), h y = 0) :
    PauliJordan.fieldJet m hm h PauliJordan.timeDirection (t, x₀) = 0 := by
  have hd : HasDerivAt (fun s : ℝ => PauliJordan.classicalSolution m hm h s x₀)
      (PauliJordan.fieldJet m hm h PauliJordan.timeDirection (t, x₀)) t := by
    have hf := ((PauliJordan.contDiff_energyField m hm h).differentiable (by simp)
      (t, x₀)).hasFDerivAt
    have hpath : HasDerivAt (fun s : ℝ => (s, x₀)) PauliJordan.timeDirection t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t x₀)
    exact hf.comp_hasDerivAt t hpath
  have hev : (fun s : ℝ => PauliJordan.classicalSolution m hm h s x₀) =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    refine PauliJordan.classicalSolution_eq_zero_of_initial_closedBall m hm h s x₀ fun y hy => ?_
    apply hzero y
    refine Metric.closedBall_subset_closedBall ?_ hy
    have habs : |s| - |t| ≤ |s - t| := abs_sub_abs_le_abs_sub s t
    linarith
  exact hd.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)

private theorem spatialGenerator_eq_zero_of_ball (m : ℝ) (h : PauliJordan.SpatialSchwartz)
    (x₀ : Momentum) {δ : ℝ} (hδ : 0 < δ) (hzero : ∀ y ∈ Metric.closedBall x₀ δ, h y = 0) :
    PauliJordan.spatialGenerator m h x₀ = 0 := by
  have hev : (h : Momentum → ℝ) =ᶠ[𝓝 x₀] fun _ => 0 :=
    Filter.eventually_of_mem (Metric.closedBall_mem_nhds x₀ hδ) hzero
  have hcoord (i : Fin 3) :
      PauliJordan.spatialCoordinateDeriv i (PauliJordan.spatialCoordinateDeriv i h) x₀ = 0 := by
    have hev1 : (PauliJordan.spatialCoordinateDeriv i h : Momentum → ℝ) =ᶠ[𝓝 x₀] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds x₀ hδ] with y hy
      have hevy : (h : Momentum → ℝ) =ᶠ[𝓝 y] fun _ => 0 :=
        Filter.eventually_of_mem
          (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hy) Metric.ball_subset_closedBall)
          hzero
      change fderiv ℝ (h : Momentum → ℝ) y (EuclideanSpace.single i (1 : ℝ)) = 0
      rw [hevy.fderiv_eq, fderiv_const_apply, _root_.zero_apply]
    change fderiv ℝ (PauliJordan.spatialCoordinateDeriv i h : Momentum → ℝ) x₀
      (EuclideanSpace.single i (1 : ℝ)) = 0
    rw [hev1.fderiv_eq, fderiv_const_apply, _root_.zero_apply]
  have h0 : h x₀ = 0 := hzero x₀ (Metric.mem_closedBall_self hδ.le)
  change (PauliJordan.spatialLaplacian h) x₀ - (2 * Real.pi * m) ^ 2 * h x₀ = 0
  rw [PauliJordan.spatialLaplacian_eq_sum]
  simp only [Fin.sum_univ_three, add_apply, hcoord, h0]
  ring

private theorem fourierInv_classicalSolution_of_compact (m : ℝ) (hm : 0 < m)
    (h : PauliJordan.SpatialSchwartz) (hcomp : HasCompactSupport (h : Momentum → ℝ))
    (t : ℝ) (p : Momentum) :
    FourierTransform.fourierInv
        (fun x : Momentum => (PauliJordan.classicalSolution m hm h t x : ℂ)) p =
      (sinOverOmega m hm t p : ℂ) * PauliJordan.spatialInverseFourier h p := by
  let K : Momentum → ℂ := fun q =>
    (sinOverOmega m hm t q : ℂ) * PauliJordan.spatialInverseFourier h q
  have hK_cont : Continuous K := by
    have hw : Continuous (onShellEnergy m hm) := (onShellEnergy_contDiff m hm).continuous
    have hs : Continuous (sinOverOmega m hm t) :=
      (Real.continuous_sin.comp (continuous_const.mul hw)).div hw
        fun q => (onShellEnergy_pos m hm q).ne'
    exact (Complex.continuous_ofReal.comp hs).mul (PauliJordan.spatialInverseFourier h).continuous
  have hK_int : Integrable K := by
    refine ((PauliJordan.spatialInverseFourier h).integrable.norm.const_mul m⁻¹).mono'
      hK_cont.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    dsimp only [K, sinOverOmega]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (onShellEnergy_pos m hm q)]
    have hle : m ≤ onShellEnergy m hm q := by
      unfold onShellEnergy
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg ‖q‖))
    have hsin : |Real.sin (2 * Real.pi * t * onShellEnergy m hm q)| ≤ 1 := Real.abs_sin_le_one _
    have hdiv : |Real.sin (2 * Real.pi * t * onShellEnergy m hm q)| / onShellEnergy m hm q ≤ m⁻¹ := by
      rw [div_eq_mul_inv]
      calc |Real.sin (2 * Real.pi * t * onShellEnergy m hm q)| * (onShellEnergy m hm q)⁻¹
          ≤ 1 * (onShellEnergy m hm q)⁻¹ :=
            mul_le_mul_of_nonneg_right hsin (inv_nonneg.mpr (onShellEnergy_pos m hm q).le)
        _ = (onShellEnergy m hm q)⁻¹ := one_mul _
        _ ≤ m⁻¹ := inv_anti₀ hm hle
    exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
  have hFK : FourierTransform.fourier K =
      fun x : Momentum => (PauliJordan.classicalSolution m hm h t x : ℂ) := by
    funext x
    exact (classicalSolution_eq_fourier m hm h t x).symm
  have hFK_comp : HasCompactSupport (FourierTransform.fourier K) := by
    obtain ⟨R, hR⟩ := hcomp.isCompact.isBounded.subset_closedBall (0 : Momentum)
    let R0 : ℝ := max R 0
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Momentum) (R0 + |t|)) fun x hx => ?_
    rw [hFK, Function.mem_support] at hx
    by_contra hnot
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    have hzero : PauliJordan.classicalSolution m hm h t x = 0 := by
      refine PauliJordan.classicalSolution_eq_zero_of_initial_closedBall m hm h t x fun y hy => ?_
      by_contra hne
      have hyR : dist y 0 ≤ R := hR (subset_tsupport _ hne)
      rw [dist_zero_right] at hyR
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      have htri : ‖x‖ ≤ ‖y‖ + ‖y - x‖ := by
        calc ‖x‖ = ‖y - (y - x)‖ := by abel_nf
          _ ≤ ‖y‖ + ‖y - x‖ := norm_sub_le _ _
      have hR0 : R ≤ R0 := le_max_left R 0
      linarith
    exact hx (by rw [hzero]; rfl)
  have hFK_cont : Continuous (FourierTransform.fourier K) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hK_int
  have hFK_int : Integrable (FourierTransform.fourier K) :=
    hFK_cont.integrable_of_hasCompactSupport hFK_comp
  have hinv := congrFun (hK_cont.fourierInv_fourier_eq hK_int hFK_int) p
  rw [hFK] at hinv
  exact hinv

private theorem integrable_classicalSolution_of_compact (m : ℝ) (hm : 0 < m)
    (h : PauliJordan.SpatialSchwartz) (hcomp : HasCompactSupport (h : Momentum → ℝ)) (t : ℝ) :
    Integrable (fun x : Momentum => (PauliJordan.classicalSolution m hm h t x : ℂ)) := by
  let K : Momentum → ℂ := fun q =>
    (sinOverOmega m hm t q : ℂ) * PauliJordan.spatialInverseFourier h q
  have hK_cont : Continuous K := by
    have hw : Continuous (onShellEnergy m hm) := (onShellEnergy_contDiff m hm).continuous
    have hs : Continuous (sinOverOmega m hm t) :=
      (Real.continuous_sin.comp (continuous_const.mul hw)).div hw
        fun q => (onShellEnergy_pos m hm q).ne'
    exact (Complex.continuous_ofReal.comp hs).mul (PauliJordan.spatialInverseFourier h).continuous
  have hK_int : Integrable K := by
    refine ((PauliJordan.spatialInverseFourier h).integrable.norm.const_mul m⁻¹).mono'
      hK_cont.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    dsimp only [K, sinOverOmega]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (onShellEnergy_pos m hm q)]
    have hle : m ≤ onShellEnergy m hm q := by
      unfold onShellEnergy
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg ‖q‖))
    have hdiv : |Real.sin (2 * Real.pi * t * onShellEnergy m hm q)| / onShellEnergy m hm q ≤ m⁻¹ := by
      rw [div_eq_mul_inv]
      calc |Real.sin (2 * Real.pi * t * onShellEnergy m hm q)| * (onShellEnergy m hm q)⁻¹
          ≤ 1 * (onShellEnergy m hm q)⁻¹ :=
            mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _)
              (inv_nonneg.mpr (onShellEnergy_pos m hm q).le)
        _ = (onShellEnergy m hm q)⁻¹ := one_mul _
        _ ≤ m⁻¹ := inv_anti₀ hm hle
    exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
  have hFK : FourierTransform.fourier K =
      fun x : Momentum => (PauliJordan.classicalSolution m hm h t x : ℂ) := by
    funext x
    exact (classicalSolution_eq_fourier m hm h t x).symm
  have hFK_cont : Continuous (fun x : Momentum => (PauliJordan.classicalSolution m hm h t x : ℂ)) := by
    rw [← hFK]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hK_int
  obtain ⟨R, hR⟩ := hcomp.isCompact.isBounded.subset_closedBall (0 : Momentum)
  let R0 : ℝ := max R 0
  refine hFK_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Momentum) (R0 + |t|)) fun x hx => ?_)
  rw [Function.mem_support] at hx
  by_contra hnot
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
  have hzero : PauliJordan.classicalSolution m hm h t x = 0 := by
    refine PauliJordan.classicalSolution_eq_zero_of_initial_closedBall m hm h t x fun y hy => ?_
    by_contra hne
    have hyR : dist y 0 ≤ R := hR (subset_tsupport _ hne)
    rw [Metric.mem_closedBall] at hy
    have htri := dist_triangle x y 0
    rw [dist_comm x y, dist_zero_right] at htri
    have hR0 : R ≤ R0 := le_max_left R 0
    linarith
  exact hx (by rw [hzero, Complex.ofReal_zero])

private theorem integrable_fieldJet_time_of_compact (m : ℝ) (hm : 0 < m)
    (h : PauliJordan.SpatialSchwartz) (hcomp : HasCompactSupport (h : Momentum → ℝ)) (t : ℝ) :
    Integrable (fun x : Momentum =>
      (PauliJordan.fieldJet m hm h PauliJordan.timeDirection (t, x) : ℂ)) := by
  let K : Momentum → ℂ := fun q =>
    (cosTwoPiOmega m hm t q : ℂ) * PauliJordan.spatialInverseFourier h q
  have hK_cont : Continuous K := by
    have hw : Continuous (onShellEnergy m hm) := (onShellEnergy_contDiff m hm).continuous
    have hc : Continuous (cosTwoPiOmega m hm t) :=
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul hw))
    exact (Complex.continuous_ofReal.comp hc).mul (PauliJordan.spatialInverseFourier h).continuous
  have hK_int : Integrable K := by
    refine ((PauliJordan.spatialInverseFourier h).integrable.norm.const_mul (2 * Real.pi)).mono'
      hK_cont.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    dsimp only [K, cosTwoPiOmega]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have hcos : |Real.cos (2 * Real.pi * t * onShellEnergy m hm q)| ≤ 1 := Real.abs_cos_le_one _
    exact mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_pos]) (norm_nonneg _)
  have hFK : FourierTransform.fourier K =
      fun x : Momentum => (PauliJordan.fieldJet m hm h PauliJordan.timeDirection (t, x) : ℂ) := by
    funext x
    exact (fieldJet_time_eq_fourier m hm h t x).symm
  have hFK_cont : Continuous (fun x : Momentum =>
      (PauliJordan.fieldJet m hm h PauliJordan.timeDirection (t, x) : ℂ)) := by
    rw [← hFK]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hK_int
  obtain ⟨R, hR⟩ := hcomp.isCompact.isBounded.subset_closedBall (0 : Momentum)
  let R0 : ℝ := max R 0
  refine hFK_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Momentum) (R0 + |t| + 1)) fun x hx => ?_)
  rw [Function.mem_support] at hx
  by_contra hnot
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
  have hzero : PauliJordan.fieldJet m hm h PauliJordan.timeDirection (t, x) = 0 := by
    refine fieldJet_time_eq_zero_of_initial_ball m hm h t x (δ := 1 / 2) (by norm_num) fun y hy => ?_
    by_contra hne
    have hyR : dist y 0 ≤ R := hR (subset_tsupport _ hne)
    rw [Metric.mem_closedBall] at hy
    have htri := dist_triangle x y 0
    rw [dist_comm x y, dist_zero_right] at htri
    have hR0 : R ≤ R0 := le_max_left R 0
    linarith
  exact hx (by rw [hzero, Complex.ofReal_zero])

private theorem fourierInv_fieldJet_time_of_compact (m : ℝ) (hm : 0 < m)
    (h : PauliJordan.SpatialSchwartz) (hcomp : HasCompactSupport (h : Momentum → ℝ))
    (t : ℝ) (p : Momentum) :
    FourierTransform.fourierInv
        (fun x : Momentum => (PauliJordan.fieldJet m hm h PauliJordan.timeDirection (t, x) : ℂ)) p =
      (cosTwoPiOmega m hm t p : ℂ) * PauliJordan.spatialInverseFourier h p := by
  let K : Momentum → ℂ := fun q =>
    (cosTwoPiOmega m hm t q : ℂ) * PauliJordan.spatialInverseFourier h q
  have hK_cont : Continuous K := by
    have hw : Continuous (onShellEnergy m hm) := (onShellEnergy_contDiff m hm).continuous
    have hc : Continuous (cosTwoPiOmega m hm t) :=
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul hw))
    exact (Complex.continuous_ofReal.comp hc).mul (PauliJordan.spatialInverseFourier h).continuous
  have hK_int : Integrable K := by
    refine ((PauliJordan.spatialInverseFourier h).integrable.norm.const_mul (2 * Real.pi)).mono'
      hK_cont.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    dsimp only [K, cosTwoPiOmega]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have hcos : |Real.cos (2 * Real.pi * t * onShellEnergy m hm q)| ≤ 1 := Real.abs_cos_le_one _
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [Real.pi_pos]) (norm_nonneg _)
  have hFK : FourierTransform.fourier K =
      fun x : Momentum => (PauliJordan.fieldJet m hm h PauliJordan.timeDirection (t, x) : ℂ) := by
    funext x
    exact (fieldJet_time_eq_fourier m hm h t x).symm
  have hFK_comp : HasCompactSupport (FourierTransform.fourier K) := by
    obtain ⟨R, hR⟩ := hcomp.isCompact.isBounded.subset_closedBall (0 : Momentum)
    let R0 : ℝ := max R 0
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Momentum) (R0 + |t| + 1)) fun x hx => ?_
    rw [hFK, Function.mem_support] at hx
    by_contra hnot
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    have hzero : PauliJordan.fieldJet m hm h PauliJordan.timeDirection (t, x) = 0 := by
      refine fieldJet_time_eq_zero_of_initial_ball m hm h t x (δ := 1 / 2) (by norm_num) fun y hy => ?_
      by_contra hne
      have hyR : dist y 0 ≤ R := hR (subset_tsupport _ hne)
      rw [dist_zero_right] at hyR
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      have htri : ‖x‖ ≤ ‖y‖ + ‖y - x‖ := by
        calc ‖x‖ = ‖y - (y - x)‖ := by abel_nf
          _ ≤ ‖y‖ + ‖y - x‖ := norm_sub_le _ _
      have hR0 : R ≤ R0 := le_max_left R 0
      linarith
    exact hx (by rw [hzero]; rfl)
  have hFK_cont : Continuous (FourierTransform.fourier K) := by
    rw [hFK]
    exact Complex.continuous_ofReal.comp
      ((PauliJordan.contDiff_fieldJet m hm h PauliJordan.timeDirection).continuous.comp
        (continuous_const.prodMk continuous_id))
  have hFK_int : Integrable (FourierTransform.fourier K) :=
    hFK_cont.integrable_of_hasCompactSupport hFK_comp
  have hinv := congrFun (hK_cont.fourierInv_fourier_eq hK_int hFK_int) p
  rw [hFK] at hinv
  exact hinv

private theorem exists_testFn_of_compact_cauchy (m : ℝ) (hm : 0 < m)
    (fld mom : PauliJordan.SpatialSchwartz) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hfldR : Function.support (fld : Momentum → ℝ) ⊆ Metric.closedBall 0 R)
    (hmomR : Function.support (mom : Momentum → ℝ) ⊆ Metric.closedBall 0 R) :
    ∃ g : SchwartzSpace4,
      (∀ z : Position, g z ≠ 0 →
        |z 0| ≤ ε / 2 ∧
          ∃ y ∈ Metric.closedBall (massShellCoordinates z).2 ε,
            fld y ≠ 0 ∨ mom y ≠ 0) ∧
      cauchyField m hm g = fld ∧
      cauchyMom m hm g = mom := by
  have hfld_comp : HasCompactSupport (fld : Momentum → ℝ) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) hfldR
  have hmom_comp : HasCompactSupport (mom : Momentum → ℝ) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) hmomR
  have hgen_comp : HasCompactSupport (PauliJordan.spatialGenerator m fld : Momentum → ℝ) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Momentum) (R + 1)) fun x hx => ?_
    rw [Function.mem_support] at hx
    by_contra hnot
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    have hz : PauliJordan.spatialGenerator m fld x = 0 := by
      refine spatialGenerator_eq_zero_of_ball m fld x (δ := 1 / 2) (by norm_num) fun y hy => ?_
      by_contra hne
      have hyR : ‖y‖ ≤ R := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hfldR hne
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      have htri : ‖x‖ ≤ ‖y‖ + ‖y - x‖ := by
        calc ‖x‖ = ‖y - (y - x)‖ := by abel_nf
          _ ≤ ‖y‖ + ‖y - x‖ := norm_sub_le _ _
      linarith
    exact hx hz
  let chi : ℝ → ℝ := fun t => Real.smoothTransition ((t + ε / 2) / ε)
  have hchi_smooth : ContDiff ℝ ∞ chi := by
    have hlin : ContDiff ℝ ∞ (fun t : ℝ => (t + ε / 2) / ε) :=
      (contDiff_id.add contDiff_const).div_const ε
    exact Real.smoothTransition.contDiff.comp hlin
  have hchi'_smooth : ContDiff ℝ ∞ (deriv chi) :=
    (contDiff_infty_iff_deriv.mp hchi_smooth).2
  have hchi''_smooth : ContDiff ℝ ∞ (deriv (deriv chi)) :=
    (contDiff_infty_iff_deriv.mp hchi'_smooth).2
  have hchi_zero : ∀ t : ℝ, t ≤ -(ε / 2) → chi t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
  have hchi_one : ∀ t : ℝ, ε / 2 ≤ t → chi t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le ((one_le_div hε).mpr (by linarith))
  have hchi'_zero_of_abs : ∀ t : ℝ, ε / 2 < |t| → deriv chi t = 0 := by
    intro t ht
    rcases lt_or_gt_of_ne (show t ≠ 0 by intro h0; rw [h0, abs_zero] at ht; linarith) with hlt | hgt
    · have ht' : t < -(ε / 2) := by rwa [abs_of_neg hlt, lt_neg] at ht
      have hev : chi =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds ht'] with s hs
        exact hchi_zero s hs.le
      rw [hev.deriv_eq, deriv_const]
    · have ht' : ε / 2 < t := by rwa [abs_of_pos hgt] at ht
      have hev : chi =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds ht'] with s hs
        exact hchi_one s hs.le
      rw [hev.deriv_eq, deriv_const]
  have hchi''_zero_of_abs : ∀ t : ℝ, ε / 2 < |t| → deriv (deriv chi) t = 0 := by
    intro t ht
    have hopen : IsOpen {s : ℝ | ε / 2 < |s|} := isOpen_lt continuous_const continuous_abs
    have hev : deriv chi =ᶠ[𝓝 t] fun _ => 0 :=
      Filter.eventually_of_mem (hopen.mem_nhds ht) hchi'_zero_of_abs
    rw [hev.deriv_eq, deriv_const]
  let u : ℝ × Momentum → ℝ := fun q =>
    (1 / (2 * Real.pi)) *
      (PauliJordan.fieldJet m hm fld PauliJordan.timeDirection q +
        PauliJordan.classicalSolution m hm mom q.1 q.2)
  let v : ℝ × Momentum → ℝ := fun q =>
    (1 / (2 * Real.pi)) *
      (PauliJordan.classicalSolution m hm (PauliJordan.spatialGenerator m fld) q.1 q.2 +
        PauliJordan.fieldJet m hm mom PauliJordan.timeDirection q)
  have hu_smooth : ContDiff ℝ ∞ u :=
    contDiff_const.mul ((PauliJordan.contDiff_fieldJet m hm fld PauliJordan.timeDirection).add
      (PauliJordan.contDiff_classicalSolution m hm mom))
  have hv_smooth : ContDiff ℝ ∞ v :=
    contDiff_const.mul ((PauliJordan.contDiff_classicalSolution m hm
      (PauliJordan.spatialGenerator m fld)).add
      (PauliJordan.contDiff_fieldJet m hm mom PauliJordan.timeDirection))
  let gRaw : Position → ℝ := fun z =>
    let q := massShellCoordinates z
    canonicalWaveScale * (deriv (deriv chi) q.1 * u q + 2 * deriv chi q.1 * v q)
  have hg_smooth : ContDiff ℝ ∞ gRaw := by
    have hmc : ContDiff ℝ ∞ (massShellCoordinates : Position → ℝ × Momentum) :=
      massShellCoordinates.contDiff
    have hq1 : ContDiff ℝ ∞ (fun z : Position => (massShellCoordinates z).1) :=
      contDiff_fst.comp hmc
    exact contDiff_const.mul
      (((hchi''_smooth.comp hq1).mul (hu_smooth.comp hmc)).add
        ((contDiff_const.mul (hchi'_smooth.comp hq1)).mul (hv_smooth.comp hmc)))
  have hg_prop : ∀ z : Position, gRaw z ≠ 0 →
      |z 0| ≤ ε / 2 ∧
        ∃ y ∈ Metric.closedBall (massShellCoordinates z).2 ε,
          fld y ≠ 0 ∨ mom y ≠ 0 := by
    intro z hz
    have hq1_eq : (massShellCoordinates z).1 = z 0 := rfl
    have ht_le : |z 0| ≤ ε / 2 := by
      by_contra hnot
      rw [not_le] at hnot
      have h1 : deriv chi (massShellCoordinates z).1 = 0 :=
        hchi'_zero_of_abs _ (by rwa [hq1_eq])
      have h2 : deriv (deriv chi) (massShellCoordinates z).1 = 0 :=
        hchi''_zero_of_abs _ (by rwa [hq1_eq])
      apply hz
      dsimp only [gRaw]
      rw [h1, h2]
      ring
    refine ⟨ht_le, ?_⟩
    by_contra hno
    push Not at hno
    let t0 : ℝ := (massShellCoordinates z).1
    let x0 : Momentum := (massShellCoordinates z).2
    have ht0 : |t0| ≤ ε / 2 := by dsimp only [t0]; rwa [hq1_eq]
    have hzero_fld : ∀ y ∈ Metric.closedBall x0 (|t0| + ε / 4), fld y = 0 := fun y hy =>
      (hno y (Metric.closedBall_subset_closedBall (by linarith) hy)).1
    have hzero_mom : ∀ y ∈ Metric.closedBall x0 (|t0| + ε / 4), mom y = 0 := fun y hy =>
      (hno y (Metric.closedBall_subset_closedBall (by linarith) hy)).2
    have h1 : PauliJordan.fieldJet m hm fld PauliJordan.timeDirection (t0, x0) = 0 :=
      fieldJet_time_eq_zero_of_initial_ball m hm fld t0 x0 (by positivity) hzero_fld
    have h2 : PauliJordan.classicalSolution m hm mom t0 x0 = 0 :=
      PauliJordan.classicalSolution_eq_zero_of_initial_closedBall m hm mom t0 x0 fun y hy =>
        hzero_mom y (Metric.closedBall_subset_closedBall (by linarith) hy)
    have h3 : PauliJordan.fieldJet m hm mom PauliJordan.timeDirection (t0, x0) = 0 :=
      fieldJet_time_eq_zero_of_initial_ball m hm mom t0 x0 (by positivity) hzero_mom
    have h4 : PauliJordan.classicalSolution m hm (PauliJordan.spatialGenerator m fld) t0 x0 = 0 := by
      refine PauliJordan.classicalSolution_eq_zero_of_initial_closedBall m hm _ t0 x0 fun y hy => ?_
      refine spatialGenerator_eq_zero_of_ball m fld y (δ := ε / 4) (by positivity) fun w hw => ?_
      apply (hno w ?_).1
      rw [Metric.mem_closedBall] at hy hw ⊢
      exact (dist_triangle w y x0).trans (by linarith)
    apply hz
    dsimp only [gRaw, u, v]
    change canonicalWaveScale *
        (deriv (deriv chi) t0 * ((1 / (2 * Real.pi)) *
            (PauliJordan.fieldJet m hm fld PauliJordan.timeDirection (t0, x0) +
              PauliJordan.classicalSolution m hm mom t0 x0)) +
          2 * deriv chi t0 * ((1 / (2 * Real.pi)) *
            (PauliJordan.classicalSolution m hm (PauliJordan.spatialGenerator m fld) t0 x0 +
              PauliJordan.fieldJet m hm mom PauliJordan.timeDirection (t0, x0)))) = 0
    rw [h1, h2, h3, h4]
    ring
  have hg_comp : HasCompactSupport gRaw := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Position) (R + 2 * ε)) fun z hz => ?_
    obtain ⟨ht, y, hy, hne⟩ := hg_prop z hz
    have hyR : ‖y‖ ≤ R := by
      rcases hne with hne | hne
      · simpa only [Metric.mem_closedBall, dist_zero_right] using hfldR hne
      · simpa only [Metric.mem_closedBall, dist_zero_right] using hmomR hne
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have hx_le : ‖(massShellCoordinates z).2‖ ≤ R + ε := by
      calc ‖(massShellCoordinates z).2‖
          = ‖y - (y - (massShellCoordinates z).2)‖ := by abel_nf
        _ ≤ ‖y‖ + ‖y - (massShellCoordinates z).2‖ := norm_sub_le _ _
        _ ≤ R + ε := by linarith
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z‖ ^ 2 ≤ (R + 2 * ε) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
      have hxsq : ‖(massShellCoordinates z).2‖ ^ 2 =
          |z 1| ^ 2 + |z 2| ^ 2 + |z 3| ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs]
        rfl
      have h1 : |z 1| ^ 2 + |z 2| ^ 2 + |z 3| ^ 2 ≤ (R + ε) ^ 2 := by
        rw [← hxsq]
        exact pow_le_pow_left₀ (norm_nonneg _) hx_le 2
      have h0 : |z 0| ^ 2 ≤ (ε / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht 2
      simp only [Real.norm_eq_abs]
      nlinarith
    exact le_of_sq_le_sq hsq (by positivity)
  let g : SchwartzSpace4 := hg_comp.toSchwartzMap hg_smooth
  have hg_coe (z : Position) : g z = gRaw z := rfl
  have hmsr (p : Momentum) : massShellRestrictionFn m hm g p =
      (canonicalWaveScale : ℂ) *
        (PauliJordan.spatialInverseFourier mom p -
          2 * (Real.pi : ℂ) * Complex.I * (onShellEnergy m hm p : ℂ) *
            PauliJordan.spatialInverseFourier fld p) := by
    rw [PauliJordan.restriction_eq_integral_oscillatorySlice]
    let om : ℝ := onShellEnergy m hm p
    let fldH : ℂ := PauliJordan.spatialInverseFourier fld p
    let momH : ℂ := PauliJordan.spatialInverseFourier mom p
    let uHat : ℝ → ℂ := fun t =>
      (Real.cos (2 * Real.pi * t * om) : ℂ) * fldH +
        ((Real.sin (2 * Real.pi * t * om) / (2 * Real.pi * om) : ℝ) : ℂ) * momH
    let vHat : ℝ → ℂ := fun t =>
      ((-2 * Real.pi * om * Real.sin (2 * Real.pi * t * om) : ℝ) : ℂ) * fldH +
        (Real.cos (2 * Real.pi * t * om) : ℂ) * momH
    have huHat_eq (t : ℝ) :
        FourierTransform.fourierInv (fun x : Momentum => (u (t, x) : ℂ)) p = uHat t := by
      have h1_int : Integrable (fun x : Momentum =>
          (PauliJordan.fieldJet m hm fld PauliJordan.timeDirection (t, x) : ℂ)) :=
        integrable_fieldJet_time_of_compact m hm fld hfld_comp t
      have h2_int : Integrable (fun x : Momentum =>
          (PauliJordan.classicalSolution m hm mom t x : ℂ)) :=
        integrable_classicalSolution_of_compact m hm mom hmom_comp t
      have hfun : (fun x : Momentum => (u (t, x) : ℂ)) =
          fun x => ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ((PauliJordan.fieldJet m hm fld PauliJordan.timeDirection (t, x) : ℂ) +
              (PauliJordan.classicalSolution m hm mom t x : ℂ)) := by
        funext x; dsimp only [u]; push_cast; rfl
      rw [hfun, Real.fourierInv_eq']
      simp_rw [smul_eq_mul]
      have hlin_int :
          (∫ x : Momentum,
              Complex.exp ((2 * Real.pi * inner ℝ x p : ℝ) * Complex.I) *
                (((1 / (2 * Real.pi) : ℝ) : ℂ) *
                  ((PauliJordan.fieldJet m hm fld PauliJordan.timeDirection (t, x) : ℂ) +
                    (PauliJordan.classicalSolution m hm mom t x : ℂ)))) =
            ((1 / (2 * Real.pi) : ℝ) : ℂ) *
              (FourierTransform.fourierInv
                  (fun x : Momentum =>
                    (PauliJordan.fieldJet m hm fld PauliJordan.timeDirection (t, x) : ℂ)) p +
                FourierTransform.fourierInv
                  (fun x : Momentum =>
                    (PauliJordan.classicalSolution m hm mom t x : ℂ)) p) := by
        have hph : Continuous (fun x : Momentum =>
            Complex.exp ((2 * Real.pi * inner ℝ x p : ℝ) * Complex.I)) := by fun_prop
        have hi1 := h1_int.bdd_mul (c := 1) hph.aestronglyMeasurable
          (ae_of_all _ fun _ => le_of_eq (Complex.norm_exp_ofReal_mul_I _))
        have hi2 := h2_int.bdd_mul (c := 1) hph.aestronglyMeasurable
          (ae_of_all _ fun _ => le_of_eq (Complex.norm_exp_ofReal_mul_I _))
        rw [Real.fourierInv_eq', Real.fourierInv_eq']
        simp_rw [smul_eq_mul]
        rw [← integral_add hi1 hi2, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        ring
      rw [hlin_int, fourierInv_fieldJet_time_of_compact m hm fld hfld_comp,
        fourierInv_classicalSolution_of_compact m hm mom hmom_comp]
      dsimp only [uHat, cosTwoPiOmega, sinOverOmega, om, fldH, momH]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hw_ne : (onShellEnergy m hm p : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm p).ne'
      push_cast
      field_simp [hpi, hw_ne]
    have hvHat_eq (t : ℝ) :
        FourierTransform.fourierInv (fun x : Momentum => (v (t, x) : ℂ)) p = vHat t := by
      have h1_int : Integrable (fun x : Momentum =>
          (PauliJordan.classicalSolution m hm (PauliJordan.spatialGenerator m fld) t x : ℂ)) :=
        integrable_classicalSolution_of_compact m hm (PauliJordan.spatialGenerator m fld) hgen_comp t
      have h2_int : Integrable (fun x : Momentum =>
          (PauliJordan.fieldJet m hm mom PauliJordan.timeDirection (t, x) : ℂ)) :=
        integrable_fieldJet_time_of_compact m hm mom hmom_comp t
      have hfun : (fun x : Momentum => (v (t, x) : ℂ)) =
          fun x => ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ((PauliJordan.classicalSolution m hm (PauliJordan.spatialGenerator m fld) t x : ℂ) +
              (PauliJordan.fieldJet m hm mom PauliJordan.timeDirection (t, x) : ℂ)) := by
        funext x; dsimp only [v]; push_cast; rfl
      rw [hfun, Real.fourierInv_eq']
      simp_rw [smul_eq_mul]
      have hlin_int :
          (∫ x : Momentum,
              Complex.exp ((2 * Real.pi * inner ℝ x p : ℝ) * Complex.I) *
                (((1 / (2 * Real.pi) : ℝ) : ℂ) *
                  ((PauliJordan.classicalSolution m hm (PauliJordan.spatialGenerator m fld) t x : ℂ) +
                    (PauliJordan.fieldJet m hm mom PauliJordan.timeDirection (t, x) : ℂ)))) =
            ((1 / (2 * Real.pi) : ℝ) : ℂ) *
              (FourierTransform.fourierInv
                  (fun x : Momentum =>
                    (PauliJordan.classicalSolution m hm
                      (PauliJordan.spatialGenerator m fld) t x : ℂ)) p +
                FourierTransform.fourierInv
                  (fun x : Momentum =>
                    (PauliJordan.fieldJet m hm mom PauliJordan.timeDirection (t, x) : ℂ)) p) := by
        have hph : Continuous (fun x : Momentum =>
            Complex.exp ((2 * Real.pi * inner ℝ x p : ℝ) * Complex.I)) := by fun_prop
        have hi1 := h1_int.bdd_mul (c := 1) hph.aestronglyMeasurable
          (ae_of_all _ fun _ => le_of_eq (Complex.norm_exp_ofReal_mul_I _))
        have hi2 := h2_int.bdd_mul (c := 1) hph.aestronglyMeasurable
          (ae_of_all _ fun _ => le_of_eq (Complex.norm_exp_ofReal_mul_I _))
        rw [Real.fourierInv_eq', Real.fourierInv_eq']
        simp_rw [smul_eq_mul]
        rw [← integral_add hi1 hi2, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        ring
      rw [hlin_int, fourierInv_classicalSolution_of_compact m hm _ hgen_comp,
        fourierInv_fieldJet_time_of_compact m hm mom hmom_comp]
      have hgen_four : PauliJordan.spatialInverseFourier (PauliJordan.spatialGenerator m fld) p =
          -((2 * (Real.pi : ℂ) * (om : ℂ)) ^ 2) * fldH := by
        have htm := congrFun (congrArg DFunLike.coe
          (PauliJordan.timeMultiplier_twice_spatialInverseFourier m hm fld)) p
        rw [← htm, PauliJordan.timeMultiplier_apply, PauliJordan.timeMultiplier_apply]
        dsimp only [om, fldH]
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [hgen_four]
      dsimp only [vHat, cosTwoPiOmega, sinOverOmega, om, fldH, momH]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hw_ne : (onShellEnergy m hm p : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm p).ne'
      push_cast
      field_simp [hpi, hw_ne]
    have hosc (t : ℝ) : PauliJordan.oscillatorySlice m hm (PauliJordan.splitTest g) (t, p) =
        (canonicalWaveScale : ℂ) *
          (PauliJordan.timePhase m hm t p *
            (((deriv (deriv chi) t : ℝ) : ℂ) * uHat t + 2 * ((deriv chi t : ℝ) : ℂ) * vHat t)) := by
      rw [PauliJordan.oscillatorySlice, PauliJordan.partialInverseFourier_eq_integral]
      have hslice (x : Momentum) :
          (PauliJordan.splitTest g (t, x) : ℂ) =
            (canonicalWaveScale : ℂ) *
              (((deriv (deriv chi) t : ℝ) : ℂ) * (u (t, x) : ℂ) +
                2 * ((deriv chi t : ℝ) : ℂ) * (v (t, x) : ℂ)) := by
        rw [PauliJordan.splitTest_apply, hg_coe]
        dsimp only [gRaw]
        rw [massShellCoordinates.apply_symm_apply]
        push_cast
        rfl
      have hu_int : Integrable (fun x : Momentum => (u (t, x) : ℂ)) := by
        have h1 := integrable_fieldJet_time_of_compact m hm fld hfld_comp t
        have h2 := integrable_classicalSolution_of_compact m hm mom hmom_comp t
        refine ((h1.add h2).const_mul ((1 / (2 * Real.pi) : ℝ) : ℂ)).congr
          (ae_of_all _ fun x => ?_)
        dsimp only [u, Pi.add_apply]
        push_cast
        rfl
      have hv_int : Integrable (fun x : Momentum => (v (t, x) : ℂ)) := by
        have h1 := integrable_classicalSolution_of_compact m hm
          (PauliJordan.spatialGenerator m fld) hgen_comp t
        have h2 := integrable_fieldJet_time_of_compact m hm mom hmom_comp t
        refine ((h1.add h2).const_mul ((1 / (2 * Real.pi) : ℝ) : ℂ)).congr
          (ae_of_all _ fun x => ?_)
        dsimp only [v, Pi.add_apply]
        push_cast
        rfl
      have hph : Continuous (fun x : Momentum =>
          Complex.exp ((2 * Real.pi * inner ℝ x p : ℝ) * Complex.I)) := by fun_prop
      have hiu := hu_int.bdd_mul (c := 1) hph.aestronglyMeasurable
        (ae_of_all _ fun _ => le_of_eq (Complex.norm_exp_ofReal_mul_I _))
      have hiv := hv_int.bdd_mul (c := 1) hph.aestronglyMeasurable
        (ae_of_all _ fun _ => le_of_eq (Complex.norm_exp_ofReal_mul_I _))
      have hint_eq :
          (∫ x : Momentum,
              Complex.exp ((2 * Real.pi * inner ℝ x p : ℝ) * Complex.I) *
                (PauliJordan.splitTest g (t, x) : ℂ)) =
            (canonicalWaveScale : ℂ) *
              (((deriv (deriv chi) t : ℝ) : ℂ) * uHat t + 2 * ((deriv chi t : ℝ) : ℂ) * vHat t) := by
        rw [← huHat_eq t, ← hvHat_eq t, Real.fourierInv_eq', Real.fourierInv_eq']
        simp_rw [smul_eq_mul]
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add (hiu.const_mul _) (hiv.const_mul _), ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        rw [hslice x]
        ring
      rw [hint_eq]
      ring
    simp_rw [hosc]
    rw [integral_const_mul]
    apply congrArg ((canonicalWaveScale : ℂ) * ·)
    let F : ℝ → ℂ := fun t =>
      PauliJordan.timePhase m hm t p * (((deriv chi t : ℝ) : ℂ) * uHat t) +
        (chi t : ℂ) * (momH - 2 * (Real.pi : ℂ) * Complex.I * (om : ℂ) * fldH)
    have hconst_comb (t : ℝ) :
        PauliJordan.timePhase m hm t p * (vHat t - 2 * (Real.pi : ℂ) * Complex.I * (om : ℂ) * uHat t) =
          momH - 2 * (Real.pi : ℂ) * Complex.I * (om : ℂ) * fldH := by
      let c : ℂ := (Real.cos (2 * Real.pi * t * onShellEnergy m hm p) : ℂ)
      let s : ℂ := (Real.sin (2 * Real.pi * t * onShellEnergy m hm p) : ℂ)
      have hphase : PauliJordan.timePhase m hm t p = c + s * Complex.I := by
        unfold PauliJordan.timePhase
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hcs : c ^ 2 + s ^ 2 = 1 := by
        dsimp only [c, s]
        exact_mod_cast Real.cos_sq_add_sin_sq (2 * Real.pi * t * onShellEnergy m hm p)
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hw_ne : (onShellEnergy m hm p : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm p).ne'
      have hu : uHat t = c * fldH + (s / (2 * (Real.pi : ℂ) * (onShellEnergy m hm p : ℂ))) * momH := by
        dsimp only [uHat, om, c, s]
        rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
      have hv : vHat t = -(2 * (Real.pi : ℂ) * (onShellEnergy m hm p : ℂ) * s) * fldH + c * momH := by
        dsimp only [vHat, om, c, s]
        rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_neg,
          Complex.ofReal_ofNat]
        ring
      have hfact : vHat t - 2 * (Real.pi : ℂ) * Complex.I * (om : ℂ) * uHat t =
          (c - s * Complex.I) * (momH - 2 * (Real.pi : ℂ) * Complex.I * (om : ℂ) * fldH) := by
        rw [hu, hv]
        dsimp only [om]
        field_simp [hpi, hw_ne]
        ring_nf
        rw [Complex.I_sq]
        ring
      have hprod : (c + s * Complex.I) * (c - s * Complex.I) = 1 := by
        calc (c + s * Complex.I) * (c - s * Complex.I)
            = c ^ 2 - s ^ 2 * Complex.I ^ 2 := by ring
          _ = c ^ 2 + s ^ 2 := by rw [Complex.I_sq]; ring
          _ = 1 := hcs
      rw [hphase, hfact, ← mul_assoc, hprod, one_mul]
    have hF_deriv (t : ℝ) :
        HasDerivAt F (PauliJordan.timePhase m hm t p *
          (((deriv (deriv chi) t : ℝ) : ℂ) * uHat t + 2 * ((deriv chi t : ℝ) : ℂ) * vHat t)) t := by
      have hd_chi : HasDerivAt (fun s : ℝ => (chi s : ℂ)) ((deriv chi t : ℝ) : ℂ) t :=
        ((hchi_smooth.differentiable (by simp) t).hasDerivAt).ofReal_comp
      have hd_chi' : HasDerivAt (fun s : ℝ => ((deriv chi s : ℝ) : ℂ)) ((deriv (deriv chi) t : ℝ) : ℂ) t :=
        ((hchi'_smooth.differentiable (by simp) t).hasDerivAt).ofReal_comp
      have hd_tp : HasDerivAt (fun s : ℝ => PauliJordan.timePhase m hm s p)
          ((2 * (Real.pi : ℂ) * Complex.I) * (om : ℂ) * PauliJordan.timePhase m hm t p) t :=
        PauliJordan.hasDerivAt_timePhase m hm t p
      have hd_uHat : HasDerivAt uHat (vHat t) t := by
        have hlin : HasDerivAt (fun s : ℝ => 2 * Real.pi * s * om) (2 * Real.pi * om) t := by
          have := ((hasDerivAt_id' t).const_mul (2 * Real.pi)).mul_const om
          exact this.congr_deriv (by ring)
        have hcos : HasDerivAt (fun s : ℝ => (Real.cos (2 * Real.pi * s * om) : ℂ))
            ((-(Real.sin (2 * Real.pi * t * om) * (2 * Real.pi * om)) : ℝ) : ℂ) t :=
          ((Real.hasDerivAt_cos _).comp t hlin).congr_deriv (by ring) |>.ofReal_comp
        have hsin : HasDerivAt (fun s : ℝ =>
              ((Real.sin (2 * Real.pi * s * om) / (2 * Real.pi * om) : ℝ) : ℂ))
            ((Real.cos (2 * Real.pi * t * om) : ℝ) : ℂ) t := by
          have h1 := ((Real.hasDerivAt_sin _).comp t hlin).div_const (2 * Real.pi * om)
          have hne : 2 * Real.pi * om ≠ 0 :=
            mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (onShellEnergy_pos m hm p).ne'
          exact (h1.congr_deriv (mul_div_cancel_right₀ _ hne)).ofReal_comp
        exact ((hcos.mul_const fldH).add (hsin.mul_const momH)).congr_deriv (by
          dsimp only [vHat]; push_cast; ring)
      have hd_term1 := hd_tp.mul (hd_chi'.mul hd_uHat)
      have hd_term2 := hd_chi.mul_const (momH - 2 * (Real.pi : ℂ) * Complex.I * (om : ℂ) * fldH)
      refine (hd_term1.add hd_term2).congr_deriv ?_
      dsimp only [Pi.mul_apply]
      rw [← hconst_comb t]
      ring
    have hsupp_zero : ∀ t : ℝ, t ∉ Set.Ioc (-ε) ε →
        PauliJordan.timePhase m hm t p *
          (((deriv (deriv chi) t : ℝ) : ℂ) * uHat t + 2 * ((deriv chi t : ℝ) : ℂ) * vHat t) = 0 := by
      intro t ht
      have habs : ε / 2 < |t| := by
        by_contra hle
        rw [not_lt] at hle
        have hbounds := abs_le.mp hle
        exact ht ⟨by linarith, by linarith⟩
      rw [hchi'_zero_of_abs t habs, hchi''_zero_of_abs t habs]
      simp
    have hint_eq_Ioc :
        (∫ t : ℝ, PauliJordan.timePhase m hm t p *
            (((deriv (deriv chi) t : ℝ) : ℂ) * uHat t + 2 * ((deriv chi t : ℝ) : ℂ) * vHat t)) =
          ∫ t in (-ε)..ε, PauliJordan.timePhase m hm t p *
            (((deriv (deriv chi) t : ℝ) : ℂ) * uHat t + 2 * ((deriv chi t : ℝ) : ℂ) * vHat t) := by
      rw [intervalIntegral.integral_of_le (by linarith : -ε ≤ ε)]
      exact (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_zero).symm
    have hint_cont : Continuous (fun t : ℝ =>
        PauliJordan.timePhase m hm t p *
          (((deriv (deriv chi) t : ℝ) : ℂ) * uHat t + 2 * ((deriv chi t : ℝ) : ℂ) * vHat t)) := by
      have h1 : Continuous (fun t : ℝ => PauliJordan.timePhase m hm t p) := by
        unfold PauliJordan.timePhase; fun_prop
      have h2 : Continuous (fun t : ℝ => ((deriv (deriv chi) t : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp hchi''_smooth.continuous
      have h3 : Continuous (fun t : ℝ => ((deriv chi t : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp hchi'_smooth.continuous
      have h4 : Continuous uHat := by dsimp only [uHat]; fun_prop
      have h5 : Continuous vHat := by dsimp only [vHat]; fun_prop
      exact h1.mul ((h2.mul h4).add ((continuous_const.mul h3).mul h5))
    rw [hint_eq_Ioc, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hF_deriv t) (hint_cont.intervalIntegrable (-ε) ε)]
    have hFeps : F ε = momH - 2 * (Real.pi : ℂ) * Complex.I * (om : ℂ) * fldH := by
      dsimp only [F]
      rw [hchi_one ε (by linarith), hchi'_zero_of_abs ε (by rw [abs_of_pos hε]; linarith)]
      simp
    have hFnegeps : F (-ε) = 0 := by
      dsimp only [F]
      rw [hchi_zero (-ε) (by linarith),
        hchi'_zero_of_abs (-ε) (by rw [abs_neg, abs_of_pos hε]; linarith)]
      simp
    rw [hFeps, hFnegeps, sub_zero]
  have hsc_sq : (canonicalWaveScale : ℂ) * (canonicalWaveScale : ℂ) * (2 * (Real.pi : ℂ)) = 1 := by
    unfold canonicalWaveScale
    have hpi : 0 < 2 * Real.pi := by positivity
    have hsqC : (Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) = 2 * (Real.pi : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hpi.le
    have hne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpi).ne'
    push_cast
    rw [← hsqC]
    field_simp [hne]
  have hfld_eq : cauchyField m hm g = fld := by
    have hfour : PauliJordan.spatialInverseFourier (cauchyField m hm g) =
        PauliJordan.spatialInverseFourier fld := by
      ext p
      rw [spatialInverseFourier_cauchyField, cauchyFieldFourier_apply, hmsr (-p), hmsr p]
      have hw : onShellEnergy m hm (-p) = onShellEnergy m hm p := by simp [onShellEnergy]
      have hw_ne : (onShellEnergy m hm p : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm p).ne'
      rw [hw, map_mul, Complex.conj_ofReal, map_sub, PauliJordan.spatialInverseFourier_neg,
        Complex.conj_conj, map_mul, map_mul, map_mul, map_mul, map_ofNat,
        Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal,
        PauliJordan.spatialInverseFourier_neg, Complex.conj_conj]
      push_cast
      have hcalc :
          (canonicalWaveScale : ℂ) / 2 * (onShellEnergy m hm p : ℂ)⁻¹ * -Complex.I *
              ((canonicalWaveScale : ℂ) *
                  (PauliJordan.spatialInverseFourier mom p -
                    2 * (Real.pi : ℂ) * -Complex.I * (onShellEnergy m hm p : ℂ) *
                      PauliJordan.spatialInverseFourier fld p) -
                (canonicalWaveScale : ℂ) *
                  (PauliJordan.spatialInverseFourier mom p -
                    2 * (Real.pi : ℂ) * Complex.I * (onShellEnergy m hm p : ℂ) *
                      PauliJordan.spatialInverseFourier fld p)) =
            ((canonicalWaveScale : ℂ) * (canonicalWaveScale : ℂ) * (2 * (Real.pi : ℂ))) *
              (-(Complex.I ^ 2)) * ((onShellEnergy m hm p : ℂ)⁻¹ * (onShellEnergy m hm p : ℂ)) *
              PauliJordan.spatialInverseFourier fld p := by ring
      rw [hcalc, hsc_sq, Complex.I_sq, inv_mul_cancel₀ hw_ne]
      ring
    have hinv1 := congrArg FourierTransform.fourier hfour
    ext x
    have hx1 := congrFun (congrArg DFunLike.coe
      (FourierTransform.fourier_fourierInv_eq (F := SchwartzMap Momentum ℂ)
        (SchwartzMap.postcompCLM Complex.ofRealCLM (cauchyField m hm g)))) x
    have hx2 := congrFun (congrArg DFunLike.coe
      (FourierTransform.fourier_fourierInv_eq (F := SchwartzMap Momentum ℂ)
        (SchwartzMap.postcompCLM Complex.ofRealCLM fld))) x
    have hx3 := congrFun (congrArg DFunLike.coe hinv1) x
    change _ = ((cauchyField m hm g x : ℝ) : ℂ) at hx1
    change _ = ((fld x : ℝ) : ℂ) at hx2
    exact Complex.ofReal_injective (hx1.symm.trans (hx3.trans hx2))
  have hmom_eq : cauchyMom m hm g = mom := by
    have hfour : PauliJordan.spatialInverseFourier (cauchyMom m hm g) =
        PauliJordan.spatialInverseFourier mom := by
      ext p
      rw [spatialInverseFourier_cauchyMom, cauchyMomFourier_apply, hmsr (-p), hmsr p]
      have hw : onShellEnergy m hm (-p) = onShellEnergy m hm p := by simp [onShellEnergy]
      rw [hw, map_mul, Complex.conj_ofReal, map_sub, PauliJordan.spatialInverseFourier_neg,
        Complex.conj_conj, map_mul, map_mul, map_mul, map_mul, map_ofNat,
        Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal,
        PauliJordan.spatialInverseFourier_neg, Complex.conj_conj]
      push_cast
      have hcalc :
          (canonicalWaveScale : ℂ) * (Real.pi : ℂ) *
              ((canonicalWaveScale : ℂ) *
                  (PauliJordan.spatialInverseFourier mom p -
                    2 * (Real.pi : ℂ) * -Complex.I * (onShellEnergy m hm p : ℂ) *
                      PauliJordan.spatialInverseFourier fld p) +
                (canonicalWaveScale : ℂ) *
                  (PauliJordan.spatialInverseFourier mom p -
                    2 * (Real.pi : ℂ) * Complex.I * (onShellEnergy m hm p : ℂ) *
                      PauliJordan.spatialInverseFourier fld p)) =
            ((canonicalWaveScale : ℂ) * (canonicalWaveScale : ℂ) * (2 * (Real.pi : ℂ))) *
              PauliJordan.spatialInverseFourier mom p := by ring
      rw [hcalc, hsc_sq, one_mul]
    have hinv1 := congrArg FourierTransform.fourier hfour
    ext x
    have hx1 := congrFun (congrArg DFunLike.coe
      (FourierTransform.fourier_fourierInv_eq (F := SchwartzMap Momentum ℂ)
        (SchwartzMap.postcompCLM Complex.ofRealCLM (cauchyMom m hm g)))) x
    have hx2 := congrFun (congrArg DFunLike.coe
      (FourierTransform.fourier_fourierInv_eq (F := SchwartzMap Momentum ℂ)
        (SchwartzMap.postcompCLM Complex.ofRealCLM mom))) x
    have hx3 := congrFun (congrArg DFunLike.coe hinv1) x
    change _ = ((cauchyMom m hm g x : ℝ) : ℂ) at hx1
    change _ = ((mom x : ℝ) : ℂ) at hx2
    exact Complex.ofReal_injective (hx1.symm.trans (hx3.trans hx2))
  exact ⟨g, hg_prop, hfld_eq, hmom_eq⟩

private def cauchyHalfEnergy (m : ℝ) (fld mom : PauliJordan.SpatialSchwartz) : ℝ :=
  Real.pi * ∫ x : Momentum in rightHalfSpace 0,
    x 0 * (mom x ^ 2 +
      PauliJordan.spatialCoordinateDeriv 0 fld x ^ 2 +
      PauliJordan.spatialCoordinateDeriv 1 fld x ^ 2 +
      PauliJordan.spatialCoordinateDeriv 2 fld x ^ 2 +
      (2 * Real.pi * m) ^ 2 * fld x ^ 2)

private theorem integrableOn_cauchyHalfEnergy (m : ℝ) (fld mom : PauliJordan.SpatialSchwartz) :
    IntegrableOn (fun x : Momentum =>
      x 0 * (mom x ^ 2 +
        PauliJordan.spatialCoordinateDeriv 0 fld x ^ 2 +
        PauliJordan.spatialCoordinateDeriv 1 fld x ^ 2 +
        PauliJordan.spatialCoordinateDeriv 2 fld x ^ 2 +
        (2 * Real.pi * m) ^ 2 * fld x ^ 2)) (rightHalfSpace 0) := by
  have h0 := integrable_x0_mul_schwartz_sq mom
  have h1 := integrable_x0_mul_schwartz_sq (PauliJordan.spatialCoordinateDeriv 0 fld)
  have h2 := integrable_x0_mul_schwartz_sq (PauliJordan.spatialCoordinateDeriv 1 fld)
  have h3 := integrable_x0_mul_schwartz_sq (PauliJordan.spatialCoordinateDeriv 2 fld)
  have h4 := (integrable_x0_mul_schwartz_sq fld).const_mul ((2 * Real.pi * m) ^ 2)
  have htot := (((h0.add h1).add h2).add h3).add h4
  refine (htot.integrableOn).congr_fun (fun x _ => ?_)
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).measurableSet
  dsimp only [Pi.add_apply]
  ring

private theorem cutWedgeModularEnergy_zero_eq_cauchyHalfEnergy (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) :
    cutWedgeModularEnergy m hm 0 f = cauchyHalfEnergy m (cauchyField m hm f) (cauchyMom m hm f) := by
  unfold cutWedgeModularEnergy cauchyHalfEnergy
  simp only [Pi.zero_apply, sub_zero]
  have hfun : (fun x : Momentum =>
      x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0) =
      fun x => (1 / 2 : ℝ) * (x 0 * (cauchyMom m hm f x ^ 2 +
        PauliJordan.spatialCoordinateDeriv 0 (cauchyField m hm f) x ^ 2 +
        PauliJordan.spatialCoordinateDeriv 1 (cauchyField m hm f) x ^ 2 +
        PauliJordan.spatialCoordinateDeriv 2 (cauchyField m hm f) x ^ 2 +
        (2 * Real.pi * m) ^ 2 * cauchyField m hm f x ^ 2)) := by
    funext x
    have hs0 : pd 1 (classicalWave m hm f) (spacetimePoint 0 x) =
        PauliJordan.spatialCoordinateDeriv 0 (cauchyField m hm f) x :=
      (spatialCoordinateDeriv_cauchyField m hm f 0 x).symm
    have hs1 : pd 2 (classicalWave m hm f) (spacetimePoint 0 x) =
        PauliJordan.spatialCoordinateDeriv 1 (cauchyField m hm f) x :=
      (spatialCoordinateDeriv_cauchyField m hm f 1 x).symm
    have hs2 : pd 3 (classicalWave m hm f) (spacetimePoint 0 x) =
        PauliJordan.spatialCoordinateDeriv 2 (cauchyField m hm f) x :=
      (spatialCoordinateDeriv_cauchyField m hm f 2 x).symm
    rw [classicalWaveStressEnergy_zero_zero_eq, ← cauchyField_apply, ← cauchyMom_apply,
      hs0, hs1, hs2]
    ring
  rw [hfun, integral_const_mul]
  ring

private theorem cauchyHalfEnergy_nonneg (m : ℝ) (fld mom : PauliJordan.SpatialSchwartz) :
    0 ≤ cauchyHalfEnergy m fld mom := by
  unfold cauchyHalfEnergy
  refine mul_nonneg Real.pi_pos.le (setIntegral_nonneg
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).measurableSet fun x hx => ?_)
  have hx0 : 0 ≤ x 0 := le_of_lt hx
  positivity

private theorem cauchyHalfEnergy_add_le (m : ℝ)
    (fld1 mom1 fld2 mom2 : PauliJordan.SpatialSchwartz) :
    cauchyHalfEnergy m (fld1 + fld2) (mom1 + mom2) ≤
      2 * cauchyHalfEnergy m fld1 mom1 + 2 * cauchyHalfEnergy m fld2 mom2 := by
  unfold cauchyHalfEnergy
  have h1 := integrableOn_cauchyHalfEnergy m (fld1 + fld2) (mom1 + mom2)
  have h2 := ((integrableOn_cauchyHalfEnergy m fld1 mom1).const_mul 2).add
    ((integrableOn_cauchyHalfEnergy m fld2 mom2).const_mul 2)
  have hle : ∫ x : Momentum in rightHalfSpace 0,
      x 0 * ((mom1 + mom2) x ^ 2 +
        PauliJordan.spatialCoordinateDeriv 0 (fld1 + fld2) x ^ 2 +
        PauliJordan.spatialCoordinateDeriv 1 (fld1 + fld2) x ^ 2 +
        PauliJordan.spatialCoordinateDeriv 2 (fld1 + fld2) x ^ 2 +
        (2 * Real.pi * m) ^ 2 * (fld1 + fld2) x ^ 2) ≤
      ∫ x : Momentum in rightHalfSpace 0,
        (2 * (x 0 * (mom1 x ^ 2 +
            PauliJordan.spatialCoordinateDeriv 0 fld1 x ^ 2 +
            PauliJordan.spatialCoordinateDeriv 1 fld1 x ^ 2 +
            PauliJordan.spatialCoordinateDeriv 2 fld1 x ^ 2 +
            (2 * Real.pi * m) ^ 2 * fld1 x ^ 2)) +
          2 * (x 0 * (mom2 x ^ 2 +
            PauliJordan.spatialCoordinateDeriv 0 fld2 x ^ 2 +
            PauliJordan.spatialCoordinateDeriv 1 fld2 x ^ 2 +
            PauliJordan.spatialCoordinateDeriv 2 fld2 x ^ 2 +
            (2 * Real.pi * m) ^ 2 * fld2 x ^ 2))) := by
    refine setIntegral_mono_on h1 h2
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).measurableSet fun x hx => ?_
    have hx0 : 0 ≤ x 0 := le_of_lt hx
    simp only [map_add, add_apply]
    have hsq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have hm2 : 0 ≤ (2 * Real.pi * m) ^ 2 := sq_nonneg _
    have hsum : (mom1 x + mom2 x) ^ 2 +
        (PauliJordan.spatialCoordinateDeriv 0 fld1 x +
          PauliJordan.spatialCoordinateDeriv 0 fld2 x) ^ 2 +
        (PauliJordan.spatialCoordinateDeriv 1 fld1 x +
          PauliJordan.spatialCoordinateDeriv 1 fld2 x) ^ 2 +
        (PauliJordan.spatialCoordinateDeriv 2 fld1 x +
          PauliJordan.spatialCoordinateDeriv 2 fld2 x) ^ 2 +
        (2 * Real.pi * m) ^ 2 * (fld1 x + fld2 x) ^ 2 ≤
      2 * (mom1 x ^ 2 +
          PauliJordan.spatialCoordinateDeriv 0 fld1 x ^ 2 +
          PauliJordan.spatialCoordinateDeriv 1 fld1 x ^ 2 +
          PauliJordan.spatialCoordinateDeriv 2 fld1 x ^ 2 +
          (2 * Real.pi * m) ^ 2 * fld1 x ^ 2) +
        2 * (mom2 x ^ 2 +
          PauliJordan.spatialCoordinateDeriv 0 fld2 x ^ 2 +
          PauliJordan.spatialCoordinateDeriv 1 fld2 x ^ 2 +
          PauliJordan.spatialCoordinateDeriv 2 fld2 x ^ 2 +
          (2 * Real.pi * m) ^ 2 * fld2 x ^ 2) := by
      have s0 := hsq (mom1 x) (mom2 x)
      have s1 := hsq (PauliJordan.spatialCoordinateDeriv 0 fld1 x)
        (PauliJordan.spatialCoordinateDeriv 0 fld2 x)
      have s2 := hsq (PauliJordan.spatialCoordinateDeriv 1 fld1 x)
        (PauliJordan.spatialCoordinateDeriv 1 fld2 x)
      have s3 := hsq (PauliJordan.spatialCoordinateDeriv 2 fld1 x)
        (PauliJordan.spatialCoordinateDeriv 2 fld2 x)
      have s4 := mul_le_mul_of_nonneg_left (hsq (fld1 x) (fld2 x)) hm2
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum hx0
    linarith
  rw [integral_add ((integrableOn_cauchyHalfEnergy m fld1 mom1).const_mul 2)
    ((integrableOn_cauchyHalfEnergy m fld2 mom2).const_mul 2),
    integral_const_mul, integral_const_mul] at hle
  nlinarith [Real.pi_pos]

private theorem abs_cauchyHalfEnergy_sub_le (m : ℝ)
    (fld1 mom1 fld2 mom2 : PauliJordan.SpatialSchwartz) {t : ℝ} (ht : 0 < t) :
    |cauchyHalfEnergy m fld1 mom1 - cauchyHalfEnergy m fld2 mom2| ≤
      (1 + t) * cauchyHalfEnergy m (fld1 - fld2) (mom1 - mom2) +
        t⁻¹ * cauchyHalfEnergy m fld2 mom2 := by
  unfold cauchyHalfEnergy
  rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos,
    ← integral_sub (integrableOn_cauchyHalfEnergy m fld1 mom1)
      (integrableOn_cauchyHalfEnergy m fld2 mom2)]
  have hbound :
      |∫ x : Momentum in rightHalfSpace 0,
        (x 0 * (mom1 x ^ 2 +
            PauliJordan.spatialCoordinateDeriv 0 fld1 x ^ 2 +
            PauliJordan.spatialCoordinateDeriv 1 fld1 x ^ 2 +
            PauliJordan.spatialCoordinateDeriv 2 fld1 x ^ 2 +
            (2 * Real.pi * m) ^ 2 * fld1 x ^ 2) -
          x 0 * (mom2 x ^ 2 +
            PauliJordan.spatialCoordinateDeriv 0 fld2 x ^ 2 +
            PauliJordan.spatialCoordinateDeriv 1 fld2 x ^ 2 +
            PauliJordan.spatialCoordinateDeriv 2 fld2 x ^ 2 +
            (2 * Real.pi * m) ^ 2 * fld2 x ^ 2))| ≤
      ∫ x : Momentum in rightHalfSpace 0,
        ((1 + t) * (x 0 * ((mom1 - mom2) x ^ 2 +
            PauliJordan.spatialCoordinateDeriv 0 (fld1 - fld2) x ^ 2 +
            PauliJordan.spatialCoordinateDeriv 1 (fld1 - fld2) x ^ 2 +
            PauliJordan.spatialCoordinateDeriv 2 (fld1 - fld2) x ^ 2 +
            (2 * Real.pi * m) ^ 2 * (fld1 - fld2) x ^ 2)) +
          t⁻¹ * (x 0 * (mom2 x ^ 2 +
            PauliJordan.spatialCoordinateDeriv 0 fld2 x ^ 2 +
            PauliJordan.spatialCoordinateDeriv 1 fld2 x ^ 2 +
            PauliJordan.spatialCoordinateDeriv 2 fld2 x ^ 2 +
            (2 * Real.pi * m) ^ 2 * fld2 x ^ 2))) := by
    refine (abs_integral_le_integral_abs).trans ?_
    refine setIntegral_mono_on
      ((integrableOn_cauchyHalfEnergy m fld1 mom1).sub
        (integrableOn_cauchyHalfEnergy m fld2 mom2)).abs
      (((integrableOn_cauchyHalfEnergy m (fld1 - fld2) (mom1 - mom2)).const_mul (1 + t)).add
        ((integrableOn_cauchyHalfEnergy m fld2 mom2).const_mul t⁻¹))
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).measurableSet fun x hx => ?_
    have hx0 : 0 ≤ x 0 := le_of_lt hx
    have hpt (a b : ℝ) : |a ^ 2 - b ^ 2| ≤ (1 + t) * (a - b) ^ 2 + t⁻¹ * b ^ 2 := by
      have h1 : a ^ 2 - b ^ 2 = (a - b) ^ 2 + 2 * (a - b) * b := by ring
      have h2 : |a ^ 2 - b ^ 2| ≤ (a - b) ^ 2 + 2 * |a - b| * |b| := by
        rw [h1]
        calc |(a - b) ^ 2 + 2 * (a - b) * b|
            ≤ |(a - b) ^ 2| + |2 * (a - b) * b| := abs_add_le _ _
          _ = (a - b) ^ 2 + 2 * |a - b| * |b| := by
              rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul, abs_of_pos two_pos]
      have h3 : 2 * |a - b| * |b| ≤ t * (a - b) ^ 2 + t⁻¹ * b ^ 2 := by
        have hsq : 0 ≤ (t * |a - b| - |b|) ^ 2 := sq_nonneg _
        have hmul : 2 * t * |a - b| * |b| ≤ t ^ 2 * (a - b) ^ 2 + b ^ 2 := by
          have ha : |a - b| ^ 2 = (a - b) ^ 2 := sq_abs _
          have hb : |b| ^ 2 = b ^ 2 := sq_abs _
          nlinarith
        have hdiv := (div_le_div_iff_of_pos_right ht).mpr hmul
        have hl : 2 * t * |a - b| * |b| / t = 2 * |a - b| * |b| := by field_simp [ht.ne']
        have hr : (t ^ 2 * (a - b) ^ 2 + b ^ 2) / t = t * (a - b) ^ 2 + t⁻¹ * b ^ 2 := by
          field_simp [ht.ne']
        linarith
      linarith
    simp only [map_sub, sub_apply]
    have hfactor :
        x 0 * (mom1 x ^ 2 +
            PauliJordan.spatialCoordinateDeriv 0 fld1 x ^ 2 +
            PauliJordan.spatialCoordinateDeriv 1 fld1 x ^ 2 +
            PauliJordan.spatialCoordinateDeriv 2 fld1 x ^ 2 +
            (2 * Real.pi * m) ^ 2 * fld1 x ^ 2) -
          x 0 * (mom2 x ^ 2 +
            PauliJordan.spatialCoordinateDeriv 0 fld2 x ^ 2 +
            PauliJordan.spatialCoordinateDeriv 1 fld2 x ^ 2 +
            PauliJordan.spatialCoordinateDeriv 2 fld2 x ^ 2 +
            (2 * Real.pi * m) ^ 2 * fld2 x ^ 2) =
        x 0 * ((mom1 x ^ 2 - mom2 x ^ 2) +
          (PauliJordan.spatialCoordinateDeriv 0 fld1 x ^ 2 -
            PauliJordan.spatialCoordinateDeriv 0 fld2 x ^ 2) +
          (PauliJordan.spatialCoordinateDeriv 1 fld1 x ^ 2 -
            PauliJordan.spatialCoordinateDeriv 1 fld2 x ^ 2) +
          (PauliJordan.spatialCoordinateDeriv 2 fld1 x ^ 2 -
            PauliJordan.spatialCoordinateDeriv 2 fld2 x ^ 2) +
          (2 * Real.pi * m) ^ 2 * (fld1 x ^ 2 - fld2 x ^ 2)) := by ring
    rw [hfactor, abs_mul, abs_of_nonneg hx0]
    have htri :
        |(mom1 x ^ 2 - mom2 x ^ 2) +
          (PauliJordan.spatialCoordinateDeriv 0 fld1 x ^ 2 -
            PauliJordan.spatialCoordinateDeriv 0 fld2 x ^ 2) +
          (PauliJordan.spatialCoordinateDeriv 1 fld1 x ^ 2 -
            PauliJordan.spatialCoordinateDeriv 1 fld2 x ^ 2) +
          (PauliJordan.spatialCoordinateDeriv 2 fld1 x ^ 2 -
            PauliJordan.spatialCoordinateDeriv 2 fld2 x ^ 2) +
          (2 * Real.pi * m) ^ 2 * (fld1 x ^ 2 - fld2 x ^ 2)| ≤
        |mom1 x ^ 2 - mom2 x ^ 2| +
          |PauliJordan.spatialCoordinateDeriv 0 fld1 x ^ 2 -
            PauliJordan.spatialCoordinateDeriv 0 fld2 x ^ 2| +
          |PauliJordan.spatialCoordinateDeriv 1 fld1 x ^ 2 -
            PauliJordan.spatialCoordinateDeriv 1 fld2 x ^ 2| +
          |PauliJordan.spatialCoordinateDeriv 2 fld1 x ^ 2 -
            PauliJordan.spatialCoordinateDeriv 2 fld2 x ^ 2| +
          (2 * Real.pi * m) ^ 2 * |fld1 x ^ 2 - fld2 x ^ 2| := by
      have hm2 : 0 ≤ (2 * Real.pi * m) ^ 2 := sq_nonneg _
      have a4 := abs_add_le
        ((mom1 x ^ 2 - mom2 x ^ 2) +
          (PauliJordan.spatialCoordinateDeriv 0 fld1 x ^ 2 -
            PauliJordan.spatialCoordinateDeriv 0 fld2 x ^ 2) +
          (PauliJordan.spatialCoordinateDeriv 1 fld1 x ^ 2 -
            PauliJordan.spatialCoordinateDeriv 1 fld2 x ^ 2) +
          (PauliJordan.spatialCoordinateDeriv 2 fld1 x ^ 2 -
            PauliJordan.spatialCoordinateDeriv 2 fld2 x ^ 2))
        ((2 * Real.pi * m) ^ 2 * (fld1 x ^ 2 - fld2 x ^ 2))
      have a3 := abs_add_le
        ((mom1 x ^ 2 - mom2 x ^ 2) +
          (PauliJordan.spatialCoordinateDeriv 0 fld1 x ^ 2 -
            PauliJordan.spatialCoordinateDeriv 0 fld2 x ^ 2) +
          (PauliJordan.spatialCoordinateDeriv 1 fld1 x ^ 2 -
            PauliJordan.spatialCoordinateDeriv 1 fld2 x ^ 2))
        (PauliJordan.spatialCoordinateDeriv 2 fld1 x ^ 2 -
          PauliJordan.spatialCoordinateDeriv 2 fld2 x ^ 2)
      have a2 := abs_add_le
        ((mom1 x ^ 2 - mom2 x ^ 2) +
          (PauliJordan.spatialCoordinateDeriv 0 fld1 x ^ 2 -
            PauliJordan.spatialCoordinateDeriv 0 fld2 x ^ 2))
        (PauliJordan.spatialCoordinateDeriv 1 fld1 x ^ 2 -
          PauliJordan.spatialCoordinateDeriv 1 fld2 x ^ 2)
      have a1 := abs_add_le
        (mom1 x ^ 2 - mom2 x ^ 2)
        (PauliJordan.spatialCoordinateDeriv 0 fld1 x ^ 2 -
          PauliJordan.spatialCoordinateDeriv 0 fld2 x ^ 2)
      rw [abs_mul, abs_of_nonneg hm2] at a4
      linarith
    have s0 := hpt (mom1 x) (mom2 x)
    have s1 := hpt (PauliJordan.spatialCoordinateDeriv 0 fld1 x)
      (PauliJordan.spatialCoordinateDeriv 0 fld2 x)
    have s2 := hpt (PauliJordan.spatialCoordinateDeriv 1 fld1 x)
      (PauliJordan.spatialCoordinateDeriv 1 fld2 x)
    have s3 := hpt (PauliJordan.spatialCoordinateDeriv 2 fld1 x)
      (PauliJordan.spatialCoordinateDeriv 2 fld2 x)
    have s4 := mul_le_mul_of_nonneg_left (hpt (fld1 x) (fld2 x)) (sq_nonneg (2 * Real.pi * m))
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
        |(mom1 x ^ 2 - mom2 x ^ 2) +
          (PauliJordan.spatialCoordinateDeriv 0 fld1 x ^ 2 -
            PauliJordan.spatialCoordinateDeriv 0 fld2 x ^ 2) +
          (PauliJordan.spatialCoordinateDeriv 1 fld1 x ^ 2 -
            PauliJordan.spatialCoordinateDeriv 1 fld2 x ^ 2) +
          (PauliJordan.spatialCoordinateDeriv 2 fld1 x ^ 2 -
            PauliJordan.spatialCoordinateDeriv 2 fld2 x ^ 2) +
          (2 * Real.pi * m) ^ 2 * (fld1 x ^ 2 - fld2 x ^ 2)| ≤
        (1 + t) * ((mom1 x - mom2 x) ^ 2 +
            (PauliJordan.spatialCoordinateDeriv 0 fld1 x -
              PauliJordan.spatialCoordinateDeriv 0 fld2 x) ^ 2 +
            (PauliJordan.spatialCoordinateDeriv 1 fld1 x -
              PauliJordan.spatialCoordinateDeriv 1 fld2 x) ^ 2 +
            (PauliJordan.spatialCoordinateDeriv 2 fld1 x -
              PauliJordan.spatialCoordinateDeriv 2 fld2 x) ^ 2 +
            (2 * Real.pi * m) ^ 2 * (fld1 x - fld2 x) ^ 2) +
          t⁻¹ * (mom2 x ^ 2 +
            PauliJordan.spatialCoordinateDeriv 0 fld2 x ^ 2 +
            PauliJordan.spatialCoordinateDeriv 1 fld2 x ^ 2 +
            PauliJordan.spatialCoordinateDeriv 2 fld2 x ^ 2 +
            (2 * Real.pi * m) ^ 2 * fld2 x ^ 2)) hx0
    linarith
  rw [integral_add
      ((integrableOn_cauchyHalfEnergy m (fld1 - fld2) (mom1 - mom2)).const_mul (1 + t))
      ((integrableOn_cauchyHalfEnergy m fld2 mom2).const_mul t⁻¹),
    integral_const_mul, integral_const_mul] at hbound
  nlinarith [Real.pi_pos]

end CauchyToTestAndSplitApprox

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

end

end PhysProof.Physics.QFT.FreeField.CutWedgeRelativeEntropy
