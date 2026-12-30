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
