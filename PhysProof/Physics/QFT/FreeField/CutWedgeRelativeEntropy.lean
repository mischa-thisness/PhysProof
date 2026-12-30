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

private def cutVacS (m : ℝ) (hm : 0 < m) : ScalarFockSpace m hm :=
  vacuum (OneParticleSpace m hm)

private def cutExpVecS (m : ℝ) (hm : 0 < m) (w : OneParticleSpace m hm) : ScalarFockSpace m hm :=
  expVec w

private theorem cutExpVecS_zero (m : ℝ) (hm : 0 < m) : cutExpVecS m hm 0 = cutVacS m hm :=
  expVec_zero

private def cutSegalWeyl (m : ℝ) (hm : 0 < m) (u : OneParticleSpace m hm) (t : ℝ) :
    ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm :=
  ((segalUnitaryGroup u).U t).toClm

private theorem cutSegalWeyl_star (m : ℝ) (hm : 0 < m) (u : OneParticleSpace m hm) (t : ℝ) :
    star (cutSegalWeyl m hm u t) = cutSegalWeyl m hm u (-t) :=
  segalUnitaryGroup_star (h := OneParticleSpace m hm) u t

private theorem cutSegalWeyl_expVecS (m : ℝ) (hm : 0 < m)
    (u w : OneParticleSpace m hm) (t : ℝ) :
    cutSegalWeyl m hm u t (cutExpVecS m hm w) =
      Complex.exp ((-(t ^ 2 / 2 * ‖u‖ ^ 2) : ℝ) + Complex.I * (t : ℂ) * inner ℂ u w) •
        cutExpVecS m hm (w + (Complex.I * (t : ℂ)) • u) :=
  segalUnitaryGroup_expVec u w t

private theorem cutSegalWeyl_norm (m : ℝ) (hm : 0 < m) (u : OneParticleSpace m hm) (t : ℝ)
    (Ψ : ScalarFockSpace m hm) : ‖cutSegalWeyl m hm u t Ψ‖ = ‖Ψ‖ :=
  segalUnitaryGroup_norm u t Ψ

private theorem dense_span_expVec_oneParticle (m : ℝ) (hm : 0 < m) :
    Dense ((Submodule.span ℂ (Set.range (cutExpVecS m hm)) :
      Submodule ℂ (ScalarFockSpace m hm)) : Set (ScalarFockSpace m hm)) := by
  let C : Submodule ℂ (ScalarFockSpace m hm) :=
    (Submodule.span ℂ (Set.range (cutExpVecS m hm))).topologicalClosure
  have hgen_inv (f : OneParticleSpace m hm) (t : ℝ) :
      C ∈ Module.End.invtSubmodule (cutSegalWeyl m hm f t) := by
    intro x hx
    have hcl : IsClosed {z : ScalarFockSpace m hm |
        cutSegalWeyl m hm f t z ∈ (C : Set (ScalarFockSpace m hm))} :=
      isClosed_closure.preimage (cutSegalWeyl m hm f t).continuous
    refine closure_minimal ?_ hcl hx
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      change cutSegalWeyl m hm f t (cutExpVecS m hm w) ∈ C
      rw [cutSegalWeyl_expVecS]
      exact C.smul_mem _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, rfl⟩))
    | zero =>
      change cutSegalWeyl m hm f t 0 ∈ C
      rw [map_zero]
      exact C.zero_mem
    | add a b _ _ iha ihb =>
      change cutSegalWeyl m hm f t (a + b) ∈ C
      rw [map_add]
      exact C.add_mem iha ihb
    | smul c a _ ih =>
      change cutSegalWeyl m hm f t (c • a) ∈ C
      rw [map_smul]
      exact C.smul_mem c ih
  let P : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm := C.starProjection
  have hP_sa : star P = P := (isSelfAdjoint_starProjection C).star_eq
  let CommP : StarSubalgebra ℂ (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) :=
    { carrier := {A | Commute P A}
      mul_mem' := fun {a b} ha hb => ha.mul_right hb
      one_mem' := Commute.one_right P
      add_mem' := fun {a b} ha hb => ha.add_right hb
      zero_mem' := Commute.zero_right P
      algebraMap_mem' := fun c => by
        change Commute P (algebraMap ℂ _ c)
        rw [Algebra.algebraMap_eq_smul_one]
        exact (Commute.one_right P).smul_right c
      star_mem' := fun {a} ha => by
        have hs := congrArg star ha.eq
        simp only [star_mul, hP_sa] at hs
        exact hs.symm }
  have hCommP_closed : IsClosed (CommP : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) :=
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  have hreg_comm : regionAlgebra m hm rightRindlerWedge ≤ CommP := by
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_) hCommP_closed
    rintro _ ⟨f, _, t, rfl⟩
    change Commute P (cutSegalWeyl m hm f t)
    refine PhysProof.ModularTheory.BoundedRecovery.projection_commute_of_invariant C
      (cutSegalWeyl m hm f t) (hgen_inv f t) ?_
    rw [cutSegalWeyl_star]
    exact hgen_inv f (-t)
  have hP_cent : P ∈ Set.centralizer
      (regionAlgebra m hm rightRindlerWedge :
        Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) := fun a ha =>
    (hreg_comm ha).eq.symm
  have hvac_mem : cutVacS m hm ∈ C :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, cutExpVecS_zero m hm⟩)
  have hP_vac : P (cutVacS m hm) = cutVacS m hm :=
    C.starProjection_eq_self_iff.mpr hvac_mem
  have horb_sub : {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ wedgeVN m hm ∧ a (cutVacS m hm) = h} ⊆
      (C : Set (ScalarFockSpace m hm)) := by
    rintro _ ⟨a, ha, rfl⟩
    have hcomm : P * a = a * P := ha P hP_cent
    have he := congrArg (fun T : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm =>
      T (cutVacS m hm)) hcomm
    change P (a (cutVacS m hm)) = a (P (cutVacS m hm)) at he
    rw [hP_vac] at he
    exact C.starProjection_eq_self_iff.mp he
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  intro x _
  have hcl : closure {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ wedgeVN m hm ∧ a (vacuum (OneParticleSpace m hm)) = h} ⊆
      (C : Set (ScalarFockSpace m hm)) :=
    closure_minimal horb_sub isClosed_closure
  rw [(wedge_vacuum_cyclic m hm).closure_eq] at hcl
  exact hcl (Set.mem_univ x)

private theorem clm_ext_expVec_oneParticle (m : ℝ) (hm : 0 < m)
    {A B : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm}
    (hab : ∀ w : OneParticleSpace m hm, A (cutExpVecS m hm w) = B (cutExpVecS m hm w)) : A = B := by
  apply ContinuousLinearMap.ext
  intro x
  refine (dense_span_expVec_oneParticle m hm).induction ?_
    (isClosed_eq A.continuous B.continuous) x
  intro z hz
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl⟩ := hy
    exact hab w
  | zero => simp only [map_zero]
  | add a b _ _ iha ihb => rw [map_add, map_add, iha, ihb]
  | smul c a _ ih => rw [map_smul, map_smul, ih]

private theorem cutSegalWeyl_conj_apply (m : ℝ) (hm : 0 < m)
    (u v : OneParticleSpace m hm) (t : ℝ) :
    cutSegalWeyl m hm u 1 * cutSegalWeyl m hm v t * star (cutSegalWeyl m hm u 1) =
      Complex.exp (-(2 * (t : ℂ) * Complex.I * ((inner ℂ u v).im : ℂ))) •
        cutSegalWeyl m hm v t := by
  apply clm_ext_expVec_oneParticle m hm
  intro w
  rw [cutSegalWeyl_star]
  change cutSegalWeyl m hm u 1
      (cutSegalWeyl m hm v t (cutSegalWeyl m hm u (-1) (cutExpVecS m hm w))) =
    Complex.exp (-(2 * (t : ℂ) * Complex.I * ((inner ℂ u v).im : ℂ))) •
      cutSegalWeyl m hm v t (cutExpVecS m hm w)
  rw [cutSegalWeyl_expVecS, map_smul, cutSegalWeyl_expVecS, map_smul, map_smul,
    cutSegalWeyl_expVecS, cutSegalWeyl_expVecS]
  rw [smul_smul, smul_smul, smul_smul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  have hvec : w + (Complex.I * ((-1 : ℝ) : ℂ)) • u + (Complex.I * (t : ℂ)) • v +
      (Complex.I * ((1 : ℝ) : ℂ)) • u = w + (Complex.I * (t : ℂ)) • v := by
    have h1 : (Complex.I * ((-1 : ℝ) : ℂ)) • u = -(Complex.I • u) := by
      simp only [Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one, neg_smul]
    have h2 : (Complex.I * ((1 : ℝ) : ℂ)) • u = Complex.I • u := by
      simp only [Complex.ofReal_one, mul_one]
    rw [h1, h2]
    abel
  rw [hvec]
  congr 2
  have hre : (inner ℂ v u).re = (inner ℂ u v).re := inner_re_symm (𝕜 := ℂ) v u
  have him : (inner ℂ v u).im = -(inner ℂ u v).im := by
    rw [← inner_conj_symm, Complex.conj_im]
  have hinner_vu : inner ℂ v u - inner ℂ u v =
      -(2 * Complex.I * ((inner ℂ u v).im : ℂ)) := by
    apply Complex.ext
    · simp [hre]
    · simp [him]; ring
  rw [inner_add_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_right, inner_self_eq_norm_sq_to_K]
  push_cast
  linear_combination (t : ℂ) * hinner_vu -
    (‖u‖ : ℂ) ^ 2 * Complex.I_sq + (t : ℂ) * inner ℂ u v * Complex.I_sq -
    (t : ℂ) * inner ℂ v u * Complex.I_sq

private theorem cutSegalWeyl_neg_one (m : ℝ) (hm : 0 < m)
    (u : OneParticleSpace m hm) :
    cutSegalWeyl m hm (-u) 1 = star (cutSegalWeyl m hm u 1) := by
  apply clm_ext_expVec_oneParticle m hm
  intro w
  rw [cutSegalWeyl_star, cutSegalWeyl_expVecS, cutSegalWeyl_expVecS]
  congr 1
  · congr 1
    rw [norm_neg, inner_neg_left]
    push_cast
    ring
  · congr 1
    simp only [Complex.ofReal_one, Complex.ofReal_neg, mul_one, mul_neg, smul_neg, neg_smul]

private def wedgeWeylEquiv (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    ScalarFockSpace m hm ≃ₗᵢ[ℂ] ScalarFockSpace m hm where
  toLinearMap := (wedgeWeylUnitary m hm f).toLinearMap
  invFun := fun Ψ => (star (wedgeWeylUnitary m hm f)) Ψ
  left_inv := fun Ψ => by
    change (star (wedgeWeylUnitary m hm f) * wedgeWeylUnitary m hm f) Ψ = Ψ
    rw [wedgeWeylUnitary_star_mul]
    rfl
  right_inv := fun Ψ => by
    change (wedgeWeylUnitary m hm f * star (wedgeWeylUnitary m hm f)) Ψ = Ψ
    rw [wedgeWeylUnitary_mul_star]
    rfl
  norm_map' := fun Ψ => cutSegalWeyl_norm m hm (massShellRestriction m hm f) 1 Ψ

private theorem wedgeWeylEquiv_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (Ψ : ScalarFockSpace m hm) :
    wedgeWeylEquiv m hm f Ψ = wedgeWeylUnitary m hm f Ψ := rfl

private theorem wedgeWeylEquiv_symm_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (Ψ : ScalarFockSpace m hm) :
    (wedgeWeylEquiv m hm f).symm Ψ = (star (wedgeWeylUnitary m hm f)) Ψ := rfl

private theorem wedgeWeylEquiv_conj_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) :
    (wedgeWeylEquiv m hm f).conjStarAlgEquiv A =
      wedgeWeylUnitary m hm f * A * star (wedgeWeylUnitary m hm f) := by
  ext Ψ
  rfl

theorem wedgeWeylUnitary_normalizes_regionAlgebra (m : ℝ) (hm : 0 < m)
    (O : Set MinkowskiSpace) (f : SchwartzSpace4)
    (A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (hA : A ∈ regionAlgebra m hm O) :
    wedgeWeylUnitary m hm f * A * star (wedgeWeylUnitary m hm f) ∈ regionAlgebra m hm O := by
  let Φ := (wedgeWeylEquiv m hm f).conjStarAlgEquiv
  let Pre : StarSubalgebra ℂ (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) :=
    (regionAlgebra m hm O).comap (Φ : _ →⋆ₐ[ℂ] _)
  have hΦ_cont : Continuous (Φ : (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) →
      (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) := by
    have hfun : (Φ : (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) → _) =
        fun X => wedgeWeylUnitary m hm f * X * star (wedgeWeylUnitary m hm f) :=
      funext (wedgeWeylEquiv_conj_apply m hm f)
    rw [hfun]
    exact (continuous_const.mul continuous_id).mul continuous_const
  have hPre_closed : IsClosed (Pre : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) :=
    (regionAlgebra_closed m hm O).preimage hΦ_cont
  have hsub : regionAlgebra m hm O ≤ Pre := by
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_) hPre_closed
    rintro _ ⟨v, hv, t, rfl⟩
    change (wedgeWeylEquiv m hm f).conjStarAlgEquiv (cutSegalWeyl m hm v t) ∈ regionAlgebra m hm O
    rw [wedgeWeylEquiv_conj_apply]
    change cutSegalWeyl m hm (massShellRestriction m hm f) 1 *
        cutSegalWeyl m hm v t *
        star (cutSegalWeyl m hm (massShellRestriction m hm f) 1) ∈ regionAlgebra m hm O
    rw [cutSegalWeyl_conj_apply]
    exact (regionAlgebra m hm O).smul_mem
      (segalLocalAlgebra_generator_mem v hv t) _
  rw [← wedgeWeylEquiv_conj_apply]
  exact hsub hA

private theorem wedgeWeylUnitary_neg_eq_star (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    wedgeWeylUnitary m hm (-f) = star (wedgeWeylUnitary m hm f) := by
  change cutSegalWeyl m hm (massShellRestriction m hm (-f)) 1 =
    star (cutSegalWeyl m hm (massShellRestriction m hm f) 1)
  rw [massShellRestriction_neg]
  exact cutSegalWeyl_neg_one m hm (massShellRestriction m hm f)

theorem wedgeWeylUnitary_normalizes_bicommutant (m : ℝ) (hm : 0 < m)
    (O : Set MinkowskiSpace) (f : SchwartzSpace4)
    (A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (hA : A ∈ bicommutantVN (regionAlgebra m hm O)) :
    wedgeWeylUnitary m hm f * A * star (wedgeWeylUnitary m hm f) ∈
      bicommutantVN (regionAlgebra m hm O) := by
  let U := wedgeWeylUnitary m hm f
  have hUL : star U * U = 1 := wedgeWeylUnitary_star_mul m hm f
  have hUR : U * star U = 1 := wedgeWeylUnitary_mul_star m hm f
  change U * A * star U ∈
    Set.centralizer (Set.centralizer (regionAlgebra m hm O : Set _))
  intro B hB
  have hB' : star U * B * U ∈ Set.centralizer (regionAlgebra m hm O : Set _) := by
    intro X hX
    have hUXU := wedgeWeylUnitary_normalizes_regionAlgebra m hm O f X hX
    have hcomm := hB (U * X * star U) hUXU
    calc
      X * (star U * B * U)
          = star U * (U * X * star U * B) * U := by
            have h2 : star U * (U * X * star U * B) * U =
                (star U * U) * X * (star U * B * U) := by simp only [mul_assoc]
            rw [h2, hUL, one_mul]
      _ = star U * (B * (U * X * star U)) * U := by rw [hcomm]
      _ = (star U * B * U) * X := by
            have h2 : star U * (B * (U * X * star U)) * U =
                (star U * B * U) * X * (star U * U) := by simp only [mul_assoc]
            rw [h2, hUL, mul_one]
  have hcommA := hA (star U * B * U) hB'
  calc
    B * (U * A * star U)
        = U * ((star U * B * U) * A) * star U := by
          have h1 : U * ((star U * B * U) * A) * star U =
              (U * star U) * B * (U * A * star U) := by simp only [mul_assoc]
          rw [h1, hUR, one_mul]
    _ = U * (A * (star U * B * U)) * star U := by rw [hcommA]
    _ = (U * A * star U) * B := by
          have h1 : U * (A * (star U * B * U)) * star U =
              (U * A * star U) * B * (U * star U) := by simp only [mul_assoc]
          rw [h1, hUR, mul_one]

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
  change A ∈
      Set.centralizer (Set.centralizer
        (regionAlgebra m hm (poincareActOnRegion g rightRindlerWedge) : Set _)) ↔
    A ∈ V.conjStarAlgEquiv ''
      Set.centralizer (Set.centralizer (regionAlgebra m hm rightRindlerWedge : Set _))
  rw [hreg, ← hcent, ← hcent]

private def zRotPi : SL2C :=
  ⟨!![Complex.I, (0 : ℂ); (0 : ℂ), -Complex.I], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring_nf
    simp [Complex.I_sq]⟩

private theorem sl2c_to_lorentz_zRotPi_val :
    (sl2c_to_lorentz zRotPi).val = Matrix.diagonal ![1, -1, -1, 1] := by
  have h00 : zRotPi.val 0 0 = Complex.I := rfl
  have h01 : zRotPi.val 0 1 = 0 := rfl
  have h10 : zRotPi.val 1 0 = 0 := rfl
  have h11 : zRotPi.val 1 1 = -Complex.I := rfl
  have hentry (X : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
      sl2cAct zRotPi X i j =
        (zRotPi.val i 0 * X 0 0 + zRotPi.val i 1 * X 1 0) * star (zRotPi.val j 0) +
        (zRotPi.val i 0 * X 0 1 + zRotPi.val i 1 * X 1 1) * star (zRotPi.val j 1) := by
    simp only [sl2cAct, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  ext μ ν
  change (fromHermitian2 (sl2cAct zRotPi
    (toHermitian2 (fun j => if j = ν then 1 else 0)))) μ =
    Matrix.diagonal ![1, -1, -1, 1] μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp only [fromHermitian2, toHermitian2, hentry, h00, h01, h10, h11,
      Matrix.of_apply, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue, Complex.star_def] <;>
    norm_num [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.conj_I]

private theorem lorentzAction_zRotPi (x : MinkowskiSpace) :
    lorentzAction (sl2c_to_lorentz zRotPi) x = ![x 0, -x 1, -x 2, x 3] := by
  ext i
  change ((sl2c_to_lorentz zRotPi).val.mulVec x) i = _
  rw [sl2c_to_lorentz_zRotPi_val]
  fin_cases i <;>
    simp [Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem shiftedLeftRindlerWedge_eq_poincareAct (v : MinkowskiSpace) :
    shiftedLeftRindlerWedge v = poincareActOnRegion (v, zRotPi) rightRindlerWedge := by
  ext x
  constructor
  · intro hx
    have hx' : |x 0 - v 0| < -(x 1 - v 1) := hx
    let y : MinkowskiSpace := ![x 0 - v 0, -(x 1 - v 1), -(x 2 - v 2), x 3 - v 3]
    refine ⟨y, ?_, ?_⟩
    · change |y 0| < y 1
      dsimp only [y]
      simpa using hx'
    · change lorentzAction (sl2c_to_lorentz zRotPi) y + v = x
      rw [lorentzAction_zRotPi]
      ext i
      fin_cases i <;> simp [y]
  · rintro ⟨y, hy, rfl⟩
    change |(lorentzAction (sl2c_to_lorentz zRotPi) y + v) 0 - v 0| <
      -((lorentzAction (sl2c_to_lorentz zRotPi) y + v) 1 - v 1)
    rw [lorentzAction_zRotPi]
    simpa [rightRindlerWedge] using hy

private theorem shiftedLeftWedgeVN_eq_poincareWedgeVN (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) :
    shiftedLeftWedgeVN m hm v = poincareWedgeVN m hm (v, zRotPi) := by
  unfold shiftedLeftWedgeVN poincareWedgeVN
  rw [shiftedLeftRindlerWedge_eq_poincareAct]

private theorem shiftedWedgeVN_eq_poincareWedgeVN (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) :
    shiftedWedgeVN m hm v = poincareWedgeVN m hm (v, 1) := by
  unfold shiftedWedgeVN poincareWedgeVN
  rw [shiftedRindlerWedge_eq_poincareAct]

theorem poincareWedgeVN_vacuum_cyclic (m : ℝ) (hm : 0 < m) (g : PoincareCover) :
    Dense {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ poincareWedgeVN m hm g ∧ a (vacuum (OneParticleSpace m hm)) = h} := by
  let V := poincareFockEquiv m hm g
  have hvac : V (cutVacS m hm) = cutVacS m hm := poincareFockEquiv_vacuum m hm g
  have hvac_symm : V.symm (cutVacS m hm) = cutVacS m hm := by
    apply V.injective
    rw [V.apply_symm_apply, hvac]
  have hset : {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ poincareWedgeVN m hm g ∧ a (cutVacS m hm) = h} =
      V '' {h : ScalarFockSpace m hm |
        ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
          a ∈ wedgeVN m hm ∧ a (cutVacS m hm) = h} := by
    rw [poincareWedgeVN_eq_conj]
    ext h
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨a (cutVacS m hm), ⟨a, ha, rfl⟩, ?_⟩
      change V (a (cutVacS m hm)) = V (a (V.symm (cutVacS m hm)))
      rw [hvac_symm]
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨V.conjStarAlgEquiv a, ⟨a, ha, rfl⟩, ?_⟩
      change V (a (V.symm (cutVacS m hm))) = V (a (cutVacS m hm))
      rw [hvac_symm]
  change Dense {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ poincareWedgeVN m hm g ∧ a (cutVacS m hm) = h}
  rw [hset]
  exact V.surjective.denseRange.dense_image V.continuous (wedge_vacuum_cyclic m hm)

theorem poincareWedgeVN_vacuum_separating (m : ℝ) (hm : 0 < m) (g : PoincareCover) :
    ∀ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ poincareWedgeVN m hm g → a (vacuum (OneParticleSpace m hm)) = 0 → a = 0 := by
  let V := poincareFockEquiv m hm g
  have hvac : V (cutVacS m hm) = cutVacS m hm := poincareFockEquiv_vacuum m hm g
  have hvac_symm : V.symm (cutVacS m hm) = cutVacS m hm := by
    apply V.injective
    rw [V.apply_symm_apply, hvac]
  intro a ha h0
  rw [poincareWedgeVN_eq_conj] at ha
  rcases ha with ⟨b, hb, rfl⟩
  have hb0 : b (cutVacS m hm) = 0 := by
    apply V.injective
    rw [map_zero]
    change V (b (V.symm (cutVacS m hm))) = 0 at h0
    rwa [hvac_symm] at h0
  have hb_zero : b = 0 := wedge_vacuum_separating m hm b hb hb0
  rw [hb_zero, map_zero]

theorem shiftedWedgeVN_vacuum_cyclic (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) :
    Dense {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ shiftedWedgeVN m hm v ∧ a (vacuum (OneParticleSpace m hm)) = h} := by
  rw [shiftedWedgeVN_eq_poincareWedgeVN]
  exact poincareWedgeVN_vacuum_cyclic m hm (v, 1)

theorem shiftedWedgeVN_vacuum_separating (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) :
    ∀ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ shiftedWedgeVN m hm v → a (vacuum (OneParticleSpace m hm)) = 0 → a = 0 := by
  rw [shiftedWedgeVN_eq_poincareWedgeVN]
  exact poincareWedgeVN_vacuum_separating m hm (v, 1)

theorem shiftedLeftWedgeVN_vacuum_cyclic (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) :
    Dense {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ shiftedLeftWedgeVN m hm v ∧ a (vacuum (OneParticleSpace m hm)) = h} := by
  rw [shiftedLeftWedgeVN_eq_poincareWedgeVN]
  exact poincareWedgeVN_vacuum_cyclic m hm (v, zRotPi)

theorem shiftedLeftWedgeVN_vacuum_separating (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) :
    ∀ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ shiftedLeftWedgeVN m hm v → a (vacuum (OneParticleSpace m hm)) = 0 → a = 0 := by
  rw [shiftedLeftWedgeVN_eq_poincareWedgeVN]
  exact poincareWedgeVN_vacuum_separating m hm (v, zRotPi)

theorem regionBicommutant_wedgeWeylState_cyclic (m : ℝ) (hm : 0 < m)
    (O : Set MinkowskiSpace) (f : SchwartzSpace4)
    (hcyc : Dense {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ bicommutantVN (regionAlgebra m hm O) ∧ a (vacuum (OneParticleSpace m hm)) = h}) :
    Dense {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ bicommutantVN (regionAlgebra m hm O) ∧ a (wedgeWeylState m hm f) = h} := by
  let U := wedgeWeylUnitary m hm f
  let V := wedgeWeylEquiv m hm f
  have hUL : star U * U = 1 := wedgeWeylUnitary_star_mul m hm f
  have hUR : U * star U = 1 := wedgeWeylUnitary_mul_star m hm f
  have hset : {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ bicommutantVN (regionAlgebra m hm O) ∧ a (wedgeWeylState m hm f) = h} =
      V '' {h : ScalarFockSpace m hm |
        ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
          a ∈ bicommutantVN (regionAlgebra m hm O) ∧ a (vacuum (OneParticleSpace m hm)) = h} := by
    ext h
    constructor
    · rintro ⟨a, ha, rfl⟩
      have hb : star U * a * U ∈ bicommutantVN (regionAlgebra m hm O) := by
        have h1 := wedgeWeylUnitary_normalizes_bicommutant m hm O (-f) a ha
        rwa [wedgeWeylUnitary_neg_eq_star, star_star] at h1
      refine ⟨(star U * a * U) (cutVacS m hm), ⟨star U * a * U, hb, rfl⟩, ?_⟩
      rw [wedgeWeylEquiv_apply]
      change (U * star U * a * U) (cutVacS m hm) = a (U (cutVacS m hm))
      rw [hUR, one_mul]
      rfl
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      have ha : U * b * star U ∈ bicommutantVN (regionAlgebra m hm O) :=
        wedgeWeylUnitary_normalizes_bicommutant m hm O f b hb
      refine ⟨U * b * star U, ha, ?_⟩
      rw [wedgeWeylEquiv_apply]
      change ((U * b * star U) * U) (cutVacS m hm) = (U * b) (cutVacS m hm)
      have hmul : (U * b * star U) * U = U * b := by
        rw [mul_assoc, mul_assoc, hUL, mul_one]
      rw [hmul]
  rw [hset]
  exact V.surjective.denseRange.dense_image V.continuous hcyc

theorem regionBicommutant_wedgeWeylState_separating (m : ℝ) (hm : 0 < m)
    (O : Set MinkowskiSpace) (f : SchwartzSpace4)
    (hsep : ∀ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ bicommutantVN (regionAlgebra m hm O) → a (vacuum (OneParticleSpace m hm)) = 0 → a = 0) :
    ∀ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ bicommutantVN (regionAlgebra m hm O) → a (wedgeWeylState m hm f) = 0 → a = 0 := by
  let U := wedgeWeylUnitary m hm f
  have hUL : star U * U = 1 := wedgeWeylUnitary_star_mul m hm f
  have hUR : U * star U = 1 := wedgeWeylUnitary_mul_star m hm f
  intro a ha h0
  have hb : star U * a * U ∈ bicommutantVN (regionAlgebra m hm O) := by
    have h1 := wedgeWeylUnitary_normalizes_bicommutant m hm O (-f) a ha
    rwa [wedgeWeylUnitary_neg_eq_star, star_star] at h1
  have hb0 : (star U * a * U) (vacuum (OneParticleSpace m hm)) = 0 := by
    change star U (a (wedgeWeylState m hm f)) = 0
    rw [h0, map_zero]
  have hbz : star U * a * U = 0 := hsep (star U * a * U) hb hb0
  calc
    a = U * (star U * a * U) * star U := by
      have h1 : U * (star U * a * U) * star U = (U * star U) * a * (U * star U) := by
        simp only [mul_assoc]
      rw [h1, hUR, one_mul, mul_one]
    _ = 0 := by rw [hbz, mul_zero, zero_mul]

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

section CutWedgeEntropyMain

private theorem poincare_wedgeWeylState_general (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (f : SchwartzSpace4) :
    poincareFockEquiv m hm g (wedgeWeylState m hm (poincareActTestFn g⁻¹ f)) =
      wedgeWeylState m hm f := by
  have hstate (h : SchwartzSpace4) :
      wedgeWeylState m hm h =
        Complex.exp ((-(‖massShellRestriction m hm h‖ ^ 2 / 2) : ℝ)) •
          cutExpVecS m hm (Complex.I • massShellRestriction m hm h) :=
    wedgeWeylState_eq_expVec m hm h
  change poincare m hm g (wedgeWeylState m hm (poincareActTestFn g⁻¹ f)) =
    wedgeWeylState m hm f
  rw [hstate, hstate, map_smul]
  have hsq : poincare m hm g
      (cutExpVecS m hm (Complex.I • massShellRestriction m hm (poincareActTestFn g⁻¹ f))) =
      cutExpVecS m hm (Complex.I • massShellRestriction m hm f) := by
    change secondQuantization (OneParticleSpace m hm) (poincareOneParticle m hm g)
        (expVec (Complex.I • massShellRestriction m hm (poincareActTestFn g⁻¹ f))) =
      expVec (Complex.I • massShellRestriction m hm f)
    rw [secondQuantization_expVec, map_smul, poincareOneParticle_restriction,
      ← poincareActTestFn_mul, mul_inv_cancel, poincareActTestFn_one]
  rw [hsq]
  have hnorm : ‖massShellRestriction m hm (poincareActTestFn g⁻¹ f)‖ =
      ‖massShellRestriction m hm f‖ := by
    rw [← poincareOneParticle_restriction, (poincareOneParticle m hm g⁻¹).norm_map]
  rw [hnorm]

private theorem shiftedWedgeVN_zero_eq_wedgeVN (m : ℝ) (hm : 0 < m) :
    shiftedWedgeVN m hm 0 = wedgeVN m hm := by
  unfold shiftedWedgeVN wedgeVN
  congr 2
  ext x
  simp [shiftedRindlerWedge, rightRindlerWedge]

private theorem arakiRelativeEntropy_poincareWedgeCut_eq_zero (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (f : SchwartzSpace4) :
    arakiRelativeEntropy (poincareWedgeCutRelativeData m hm g f) =
      arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm 0 (poincareActTestFn g⁻¹ f)) := by
  let V := poincareFockEquiv m hm g
  let S0 := conjRelativeData V (shiftedWedgeCutRelativeData m hm 0 (poincareActTestFn g⁻¹ f))
  have hM : poincareWedgeVN m hm g = S0.M := by
    change poincareWedgeVN m hm g = conjVonNeumannAlgebra V (shiftedWedgeVN m hm 0)
    rw [shiftedWedgeVN_zero_eq_wedgeVN]
    exact poincareWedgeVN_eq_conj m hm g
  have hphi : vacuum (OneParticleSpace m hm) = S0.phi :=
    (poincareFockEquiv_vacuum m hm g).symm
  have hpsi : wedgeWeylState m hm f = S0.psi :=
    (poincare_wedgeWeylState_general m hm g f).symm
  exact (arakiRelativeEntropy_eq_of_same_data hM hphi hpsi).trans
    (arakiRelativeEntropy_conjRelativeData V _)

private theorem lorentzShellMap_left_inv (m : ℝ) (hm : 0 < m)
    (Λ : RestrictedLorentzGroup) (p : Momentum) :
    lorentzShellMap m Λ⁻¹ (lorentzShellMap m Λ p) = p := by
  have hemb := embed_lorentzShellMap m hm Λ⁻¹ (lorentzShellMap m Λ p)
  have hemb2 := embed_lorentzShellMap m hm Λ p
  have hmul : (Λ⁻¹).val.transpose * Λ.val.transpose = 1 := by
    rw [← Matrix.transpose_mul, ← RestrictedLorentzGroup.mul_val, mul_inv_cancel,
      RestrictedLorentzGroup.one_val, Matrix.transpose_one]
  have heq : massShellEmbed m hm (lorentzShellMap m Λ⁻¹ (lorentzShellMap m Λ p)) =
      massShellEmbed m hm p := by
    rw [hemb, hemb2, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec,
      WithLp.toLp_ofLp]
  ext i
  exact congrArg (fun z : Position => z (Fin.succ i)) heq

private theorem lorentzShellMap_right_inv (m : ℝ) (hm : 0 < m)
    (Λ : RestrictedLorentzGroup) (p : Momentum) :
    lorentzShellMap m Λ (lorentzShellMap m Λ⁻¹ p) = p := by
  simpa only [inv_inv] using lorentzShellMap_left_inv m hm Λ⁻¹ p

private theorem inner_lorentzAction_inv_embed (m : ℝ) (hm : 0 < m)
    (Λ : RestrictedLorentzGroup) (u : MinkowskiSpace) (p : Momentum) :
    inner ℝ (WithLp.toLp 2 (lorentzAction Λ⁻¹ u)) (massShellEmbed m hm (lorentzShellMap m Λ p)) =
      inner ℝ (WithLp.toLp 2 u) (massShellEmbed m hm p) := by
  rw [embed_lorentzShellMap]
  change ∑ i : Fin 4,
      (Λ.val.transpose.mulVec (WithLp.ofLp (massShellEmbed m hm p))) i *
        ((Λ⁻¹).val.mulVec u) i =
    ∑ k : Fin 4, (WithLp.ofLp (massShellEmbed m hm p)) k * u k
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  calc
    ∑ i : Fin 4,
        (∑ k : Fin 4, Λ.val k i * WithLp.ofLp (massShellEmbed m hm p) k) *
          ∑ j : Fin 4, (Λ⁻¹).val i j * u j
        = ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4,
            WithLp.ofLp (massShellEmbed m hm p) k * Λ.val k i * (Λ⁻¹).val i j * u j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
    _ = ∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
          WithLp.ofLp (massShellEmbed m hm p) k * Λ.val k i * (Λ⁻¹).val i j * u j :=
          Finset.sum_comm
    _ = ∑ k : Fin 4, ∑ j : Fin 4, ∑ i : Fin 4,
          WithLp.ofLp (massShellEmbed m hm p) k * Λ.val k i * (Λ⁻¹).val i j * u j :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k : Fin 4, WithLp.ofLp (massShellEmbed m hm p) k *
          ((Λ.val * (Λ⁻¹).val).mulVec u k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
    _ = ∑ k : Fin 4, (WithLp.ofLp (massShellEmbed m hm p)) k * u k := by
          rw [← RestrictedLorentzGroup.mul_val, mul_inv_cancel,
            RestrictedLorentzGroup.one_val, Matrix.one_mulVec]

private theorem massShellRestrictionFn_poincareActTestFn (m : ℝ) (hm : 0 < m)
    (h : PoincareCover) (f : SchwartzSpace4) (p : Momentum) :
    massShellRestrictionFn m hm (poincareActTestFn h f) p =
      Complex.exp ((2 * Real.pi * inner ℝ (WithLp.toLp 2 h.1) (massShellEmbed m hm p) : ℝ) *
        Complex.I) *
      massShellRestrictionFn m hm f (lorentzShellMap m (sl2c_to_lorentz h.2) p) := by
  have hFourier (q : SchwartzSpace4) (z : Position) :
      FourierTransform.fourierInv (toComplexSchwartz q) z =
        FourierTransform.fourierInv (fun x => (q x : ℂ)) z :=
    congrFun (SchwartzMap.fourierInv_coe (toComplexSchwartz q)) z
  unfold massShellRestrictionFn
  rw [hFourier, PoincareFourierAction.fourierInv_poincareActTestFn, hFourier,
    embed_lorentzShellMap]

private theorem classicalWaveFourier_poincareActTestFn (m : ℝ) (hm : 0 < m)
    (h : PoincareCover) (f : SchwartzSpace4) (w : MinkowskiSpace) :
    classicalWaveFourier m hm (poincareActTestFn h f) w =
      classicalWaveFourier m hm f (lorentzAction (sl2c_to_lorentz h.2)⁻¹ (w - h.1)) := by
  let Λ := sl2c_to_lorentz h.2
  have hφ := lorentzShellMap_measurePreserving m hm Λ
  have hψ := lorentzShellMap_measurePreserving m hm Λ⁻¹
  let e : Momentum ≃ᵐ Momentum :=
    { toFun := lorentzShellMap m Λ
      invFun := lorentzShellMap m Λ⁻¹
      left_inv := lorentzShellMap_left_inv m hm Λ
      right_inv := lorentzShellMap_right_inv m hm Λ
      measurable_toFun := hφ.measurable
      measurable_invFun := hψ.measurable }
  have hmp : MeasurePreserving e (massShellMeasure m hm) (massShellMeasure m hm) := hφ
  unfold classicalWaveFourier
  have hint : (fun p : Momentum =>
      Complex.exp ((2 * Real.pi * inner ℝ (WithLp.toLp 2 w) (massShellEmbed m hm p) : ℝ) *
        Complex.I) *
      starRingEnd ℂ (massShellRestrictionFn m hm (poincareActTestFn h f) p)) =
    fun p =>
      Complex.exp
        ((2 * Real.pi * inner ℝ (WithLp.toLp 2 (lorentzAction Λ⁻¹ (w - h.1)))
          (massShellEmbed m hm (e p)) : ℝ) * Complex.I) *
      starRingEnd ℂ (massShellRestrictionFn m hm f (e p)) := by
    funext p
    rw [massShellRestrictionFn_poincareActTestFn, map_mul, ← Complex.exp_conj,
      map_mul, Complex.conj_ofReal, Complex.conj_I, ← mul_assoc, ← Complex.exp_add]
    congr 2
    have hin := inner_lorentzAction_inv_embed m hm Λ (w - h.1) p
    change ((2 * Real.pi * inner ℝ (WithLp.toLp 2 w) (massShellEmbed m hm p) : ℝ) : ℂ) * Complex.I +
        ((2 * Real.pi * inner ℝ (WithLp.toLp 2 h.1) (massShellEmbed m hm p) : ℝ) : ℂ) * -Complex.I =
      ((2 * Real.pi * inner ℝ (WithLp.toLp 2 (lorentzAction Λ⁻¹ (w - h.1)))
        (massShellEmbed m hm (lorentzShellMap m Λ p)) : ℝ) : ℂ) * Complex.I
    rw [hin]
    have hsub : inner ℝ (WithLp.toLp 2 (w - h.1)) (massShellEmbed m hm p) =
        inner ℝ (WithLp.toLp 2 w) (massShellEmbed m hm p) -
        inner ℝ (WithLp.toLp 2 h.1) (massShellEmbed m hm p) := by
      have hw : WithLp.toLp 2 (w - h.1) = WithLp.toLp 2 w - WithLp.toLp 2 h.1 := rfl
      rw [hw, inner_sub_left]
    rw [hsub]
    push_cast
    ring
  rw [hint]
  exact hmp.integral_comp' (g := fun q : Momentum =>
    Complex.exp
      ((2 * Real.pi * inner ℝ (WithLp.toLp 2 (lorentzAction Λ⁻¹ (w - h.1)))
        (massShellEmbed m hm q) : ℝ) * Complex.I) *
    starRingEnd ℂ (massShellRestrictionFn m hm f q))

private theorem poincareCover_inv_fst (g : PoincareCover) :
    (g⁻¹).1 = -lorentzAction (sl2c_to_lorentz g.2⁻¹) g.1 := by
  cases g
  rfl

private theorem poincareCover_inv_snd (g : PoincareCover) :
    (g⁻¹).2 = g.2⁻¹ := by
  cases g
  rfl

private theorem classicalWave_poincareActTestFn_inv (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (f : SchwartzSpace4) (z : MinkowskiSpace) :
    classicalWave m hm (poincareActTestFn g⁻¹ f) z =
      classicalWave m hm f (lorentzAction (sl2c_to_lorentz g.2) z + g.1) := by
  have hpt : lorentzAction (sl2c_to_lorentz (g⁻¹).2)⁻¹ (z - (g⁻¹).1) =
      lorentzAction (sl2c_to_lorentz g.2) z + g.1 := by
    rw [poincareCover_inv_fst, poincareCover_inv_snd, map_inv, inv_inv]
    unfold lorentzAction
    rw [sub_neg_eq_add, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      ← RestrictedLorentzGroup.mul_val, mul_inv_cancel,
      RestrictedLorentzGroup.one_val, Matrix.one_mulVec]
  unfold classicalWave
  rw [classicalWaveFourier_poincareActTestFn m hm g⁻¹ f z, hpt]

private theorem pd_comp_linearEquiv_add (φ : MinkowskiSpace → ℝ)
    (L : MinkowskiSpace ≃L[ℝ] MinkowskiSpace) (v z : MinkowskiSpace) (c : Fin 4) :
    PhysProof.CoordinateCurvature.pd c (fun y => φ (L y + v)) z =
      fderiv ℝ φ (L z + v) (L (Pi.single c 1)) := by
  have haff : HasFDerivAt (fun y : MinkowskiSpace => L y + v) L.toContinuousLinearMap z :=
    L.hasFDerivAt.add_const v
  by_cases hd : DifferentiableAt ℝ φ (L z + v)
  · have hcomp : HasFDerivAt (fun y : MinkowskiSpace => φ (L y + v))
        ((fderiv ℝ φ (L z + v)).comp L.toContinuousLinearMap) z :=
      hd.hasFDerivAt.comp z haff
    rw [PhysProof.CoordinateCurvature.pd, hcomp.fderiv]
    rfl
  · have hnd : ¬ DifferentiableAt ℝ (fun y => φ (L y + v)) z := by
      intro hc
      apply hd
      have hinv : DifferentiableAt ℝ (fun y : MinkowskiSpace => L.symm y - L.symm v) (L z + v) :=
        L.symm.differentiableAt.sub_const (L.symm v)
      have heq : L.symm (L z + v) - L.symm v = z := by
        rw [map_add, add_sub_cancel_right, L.symm_apply_apply]
      have hcomp := DifferentiableAt.comp (g := fun y => φ (L y + v))
        (f := fun y => L.symm y - L.symm v) (L z + v) (heq.symm ▸ hc) hinv
      have hback :
          ((fun y => φ (L y + v)) ∘ fun y : MinkowskiSpace => L.symm y - L.symm v) = φ := by
        funext y
        change φ (L (L.symm y - L.symm v) + v) = φ y
        rw [map_sub, L.apply_symm_apply, L.apply_symm_apply, sub_add_cancel]
      rwa [hback] at hcomp
    rw [PhysProof.CoordinateCurvature.pd, fderiv_zero_of_not_differentiableAt hd,
      fderiv_zero_of_not_differentiableAt hnd]
    rfl

private theorem scalarStressEnergy_zero_zero_comp_diag (φ : MinkowskiSpace → ℝ) (V : ℝ → ℝ)
    (L : MinkowskiSpace ≃L[ℝ] MinkowskiSpace) (s : Fin 4 → ℝ)
    (hs : ∀ c : Fin 4, s c = 1 ∨ s c = -1)
    (hL : ∀ c : Fin 4, L (Pi.single c 1) = s c • Pi.single c 1)
    (v z : MinkowskiSpace) :
    scalarStressEnergy (fun _ : MinkowskiSpace => minkowskiMat (d := 4))
        (fun y => φ (L y + v)) V z 0 0 =
      scalarStressEnergy (fun _ : MinkowskiSpace => minkowskiMat (d := 4)) φ V (L z + v) 0 0 := by
  have hpd (c : Fin 4) :
      PhysProof.CoordinateCurvature.pd c (fun y => φ (L y + v)) z =
        s c * PhysProof.CoordinateCurvature.pd c φ (L z + v) := by
    rw [pd_comp_linearEquiv_add, hL, map_smul, smul_eq_mul]
    rfl
  have hsq (c : Fin 4) : s c * s c = 1 := by
    rcases hs c with h | h <;> rw [h] <;> norm_num
  have hmink_inv : (minkowskiMat (d := 4))⁻¹ = minkowskiMat (d := 4) :=
    Matrix.inv_eq_right_inv (minkowskiMat_mul_self (d := 4))
  have hkin : scalarKinetic (fun _ : MinkowskiSpace => minkowskiMat (d := 4))
        (fun y => φ (L y + v)) z =
      scalarKinetic (fun _ : MinkowskiSpace => minkowskiMat (d := 4)) φ (L z + v) := by
    unfold scalarKinetic
    rw [hmink_inv]
    congr 1
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    by_cases hcd : c = d
    · subst hcd
      rw [hpd c]
      linear_combination
        minkowskiMat (d := 4) c c * (PhysProof.CoordinateCurvature.pd c φ (L z + v) ^ 2) * hsq c
    · have h0 : minkowskiMat (d := 4) c d = 0 := by
        simp [minkowskiMat, minkowskiDiag, hcd]
      rw [h0, zero_mul, zero_mul]
  unfold scalarStressEnergy
  simp only [Matrix.of_apply, hkin, hpd 0]
  linear_combination (PhysProof.CoordinateCurvature.pd 0 φ (L z + v) ^ 2) * hsq 0

private theorem cutWedgeModularEnergy_eq_zero_shift (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) :
    cutWedgeModularEnergy m hm v f =
      cutWedgeModularEnergy m hm 0 (poincareActTestFn ((v, (1 : SL2C)) : PoincareCover)⁻¹ f) := by
  let g : PoincareCover := (v, (1 : SL2C))
  let vsp : Momentum := WithLp.toLp 2 (fun i : Fin 3 => v (Fin.succ i))
  have hwave : classicalWave m hm (poincareActTestFn g⁻¹ f) =
      fun y => classicalWave m hm f (ContinuousLinearEquiv.refl ℝ MinkowskiSpace y + v) := by
    funext y
    rw [classicalWave_poincareActTestFn_inv]
    simp [g, lorentzAction, map_one, RestrictedLorentzGroup.one_val, Matrix.one_mulVec]
  have hT (x : Momentum) :
      classicalWaveStressEnergy m hm (poincareActTestFn g⁻¹ f) (spacetimePoint 0 x) 0 0 =
        classicalWaveStressEnergy m hm f (spacetimePoint (v 0) (x + vsp)) 0 0 := by
    unfold classicalWaveStressEnergy
    rw [hwave]
    have he := scalarStressEnergy_zero_zero_comp_diag
      (classicalWave m hm f) (classicalMassPotential m)
      (ContinuousLinearEquiv.refl ℝ MinkowskiSpace) (fun _ => 1)
      (fun _ => Or.inl rfl) (fun c => by simp) v (spacetimePoint 0 x)
    have hpt : ContinuousLinearEquiv.refl ℝ MinkowskiSpace (spacetimePoint 0 x) + v =
        spacetimePoint (v 0) (x + vsp) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [spacetimePoint]
      · simp [spacetimePoint, vsp]
    rwa [hpt] at he
  unfold cutWedgeModularEnergy
  apply congrArg (2 * Real.pi * ·)
  have hmeasR (w : MinkowskiSpace) : MeasurableSet (rightHalfSpace w) :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0) |>.measurableSet
  rw [← integral_indicator (hmeasR v), ← integral_indicator (hmeasR 0)]
  have hmp : MeasurePreserving (MeasurableEquiv.addRight vsp) volume volume :=
    MeasureTheory.measurePreserving_add_right volume vsp
  rw [← hmp.integral_comp' (g := (rightHalfSpace v).indicator (fun y : Momentum =>
    (y 0 - v 1) * classicalWaveStressEnergy m hm f (spacetimePoint (v 0) y) 0 0))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  have hadd : (MeasurableEquiv.addRight vsp) x = x + vsp := rfl
  rw [hadd]
  have hmem : x + vsp ∈ rightHalfSpace v ↔ x ∈ rightHalfSpace 0 := by
    change v 1 < x 0 + v 1 ↔ (0 : MinkowskiSpace) 1 < x 0
    have h0 : (0 : MinkowskiSpace) 1 = 0 := rfl
    rw [h0]
    constructor <;> intro h <;> linarith
  by_cases hx : x ∈ rightHalfSpace 0
  · have hx' : x + vsp ∈ rightHalfSpace v := hmem.mpr hx
    rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx]
    have hTx : classicalWaveStressEnergy m hm (poincareActTestFn ((v, (1 : SL2C)) : PoincareCover)⁻¹ f)
        (spacetimePoint ((0 : MinkowskiSpace) 0) x) 0 0 =
        classicalWaveStressEnergy m hm f (spacetimePoint (v 0) (x + vsp)) 0 0 := hT x
    rw [hTx]
    have h1 : (x + vsp) 0 - v 1 = x 0 - (0 : MinkowskiSpace) 1 := by
      change x 0 + v 1 - v 1 = x 0 - 0
      ring
    rw [h1]
  · have hx' : x + vsp ∉ rightHalfSpace v := fun h => hx (hmem.mp h)
    rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]

private theorem cutLeftWedgeModularEnergy_eq_zero_zRotPi (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) :
    cutLeftWedgeModularEnergy m hm v f =
      cutWedgeModularEnergy m hm 0 (poincareActTestFn ((v, zRotPi) : PoincareCover)⁻¹ f) := by
  let g : PoincareCover := (v, zRotPi)
  let L4 : MinkowskiSpace ≃L[ℝ] MinkowskiSpace :=
    { toFun := fun x => ![x 0, -x 1, -x 2, x 3]
      invFun := fun x => ![x 0, -x 1, -x 2, x 3]
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun x => by ext i; fin_cases i <;> simp
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp
      continuous_toFun := continuous_pi fun i => by
        fin_cases i
        · exact continuous_apply 0
        · exact (continuous_apply 1).neg
        · exact (continuous_apply 2).neg
        · exact continuous_apply 3
      continuous_invFun := continuous_pi fun i => by
        fin_cases i
        · exact continuous_apply 0
        · exact (continuous_apply 1).neg
        · exact (continuous_apply 2).neg
        · exact continuous_apply 3 }
  have hwave : classicalWave m hm (poincareActTestFn g⁻¹ f) =
      fun y => classicalWave m hm f (L4 y + v) := by
    funext y
    rw [classicalWave_poincareActTestFn_inv, lorentzAction_zRotPi]
    rfl
  let L3 : Momentum ≃ₗᵢ[ℝ] Momentum :=
    { toFun := fun x => WithLp.toLp 2 ![-x 0, -x 1, x 2]
      invFun := fun x => WithLp.toLp 2 ![-x 0, -x 1, x 2]
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun x => by ext i; fin_cases i <;> simp
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp
      norm_map' := fun x => by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        simp [Fin.sum_univ_three] }
  let vsp : Momentum := WithLp.toLp 2 (fun i : Fin 3 => v (Fin.succ i))
  have hT (x : Momentum) :
      classicalWaveStressEnergy m hm (poincareActTestFn g⁻¹ f) (spacetimePoint 0 x) 0 0 =
        classicalWaveStressEnergy m hm f (spacetimePoint (v 0) (L3 x + vsp)) 0 0 := by
    unfold classicalWaveStressEnergy
    rw [hwave]
    let s : Fin 4 → ℝ := ![1, -1, -1, 1]
    have hs : ∀ c : Fin 4, s c = 1 ∨ s c = -1 := fun c => by
      fin_cases c <;> simp [s]
    have hL : ∀ c : Fin 4, L4 (Pi.single c 1) = s c • Pi.single c 1 := fun c => by
      fin_cases c <;> ext i <;> fin_cases i <;> simp [L4, s]
    have he := scalarStressEnergy_zero_zero_comp_diag
      (classicalWave m hm f) (classicalMassPotential m) L4 s hs hL v (spacetimePoint 0 x)
    have hpt : L4 (spacetimePoint 0 x) + v = spacetimePoint (v 0) (L3 x + vsp) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [L4, spacetimePoint]
      · fin_cases j <;> rfl
    rwa [hpt] at he
  unfold cutLeftWedgeModularEnergy cutWedgeModularEnergy
  apply congrArg (2 * Real.pi * ·)
  have hmeasL : MeasurableSet (leftHalfSpace v) :=
    isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0) continuous_const |>.measurableSet
  have hmeasR : MeasurableSet (rightHalfSpace 0) :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0) |>.measurableSet
  rw [← integral_indicator hmeasL, ← integral_indicator hmeasR]
  let e : Momentum ≃ᵐ Momentum :=
    L3.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.addRight vsp)
  have hmp : MeasurePreserving e volume volume :=
    (MeasureTheory.measurePreserving_add_right volume vsp).comp L3.measurePreserving
  rw [← hmp.integral_comp' (g := (leftHalfSpace v).indicator (fun y : Momentum =>
    (v 1 - y 0) * classicalWaveStressEnergy m hm f (spacetimePoint (v 0) y) 0 0))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  have he_apply : e x = L3 x + vsp := rfl
  rw [he_apply]
  have hmem : L3 x + vsp ∈ leftHalfSpace v ↔ x ∈ rightHalfSpace 0 := by
    change -x 0 + v 1 < v 1 ↔ (0 : MinkowskiSpace) 1 < x 0
    have h0 : (0 : MinkowskiSpace) 1 = 0 := rfl
    rw [h0]
    constructor <;> intro h <;> linarith
  by_cases hx : x ∈ rightHalfSpace 0
  · have hx' : L3 x + vsp ∈ leftHalfSpace v := hmem.mpr hx
    rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx]
    have hTx : classicalWaveStressEnergy m hm (poincareActTestFn ((v, zRotPi) : PoincareCover)⁻¹ f)
        (spacetimePoint ((0 : MinkowskiSpace) 0) x) 0 0 =
        classicalWaveStressEnergy m hm f (spacetimePoint (v 0) (L3 x + vsp)) 0 0 := hT x
    rw [hTx]
    have h1 : v 1 - (L3 x + vsp) 0 = x 0 - (0 : MinkowskiSpace) 1 := by
      change v 1 - (-x 0 + v 1) = x 0 - 0
      ring
    rw [h1]
  · have hx' : L3 x + vsp ∉ leftHalfSpace v := fun h => hx (hmem.mp h)
    rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]

section RelativeContinuityAndSplit

private theorem relative_graph_orth_mem_of_commutant {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : RelativeCyclicSeparatingData H)
    {b : H →L[ℂ] H} (hb : b ∈ S.M.commutant) :
    let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
    PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair (-(star b) S.phi) (b S.psi) ∈
      S.graphᗮ := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  rw [Submodule.mem_orthogonal]
  intro p hp
  have hcl : IsClosed {q : PhysProof.ModularTheory.BoundedRecovery.HilbertPair H |
      inner ℝ q
        (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair (-(star b) S.phi) (b S.psi)) =
        0} :=
    isClosed_eq (by fun_prop) continuous_const
  have hdense : ∀ a : H →L[ℂ] H, a ∈ S.M →
      inner ℝ
        (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair (a S.psi) ((star a) S.phi))
        (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair (-(star b) S.phi) (b S.psi)) =
        0 := by
    intro a ha
    have hcomm := VonNeumannAlgebra.mem_commutant_iff.mp hb a ha
    change (inner ℂ (a S.psi) (-(star b) S.phi)).re + (inner ℂ ((star a) S.phi) (b S.psi)).re = 0
    rw [inner_neg_right, Complex.neg_re]
    have h1 : inner ℂ (a S.psi) ((star b) S.phi) = inner ℂ (b (a S.psi)) S.phi := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have h2 : b (a S.psi) = a (b S.psi) :=
      (congrArg (fun T : H →L[ℂ] H => T S.psi) hcomm).symm
    have h3 : inner ℂ (a (b S.psi)) S.phi = inner ℂ (b S.psi) ((star a) S.phi) := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have hsym : (inner ℂ (b S.psi) ((star a) S.phi)).re =
        (inner ℂ ((star a) S.phi) (b S.psi)).re :=
      inner_re_symm (𝕜 := ℂ) (b S.psi) ((star a) S.phi)
    rw [h1, h2, h3, hsym]
    ring
  have hsub : (S.coreMap.range : Set (PhysProof.ModularTheory.BoundedRecovery.HilbertPair H)) ⊆
      {q : PhysProof.ModularTheory.BoundedRecovery.HilbertPair H |
        inner ℝ q
          (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair (-(star b) S.phi) (b S.psi)) =
          0} := by
    rintro _ ⟨a, rfl⟩
    exact hdense a.val a.property
  have hmem : p ∈ closure
      (S.coreMap.range : Set (PhysProof.ModularTheory.BoundedRecovery.HilbertPair H)) := hp
  have hres := closure_minimal hsub hcl hmem
  simpa only [Set.mem_ofPred_eq, real_inner_comm] using hres

private theorem relative_graph_orth_mem_closure_commutant {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : RelativeCyclicSeparatingData H)
    {x y : H}
    (hxy : let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
      PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair x y ∈ S.graphᗮ) :
    PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair x y ∈
      closure {p : PhysProof.ModularTheory.BoundedRecovery.HilbertPair H |
        ∃ b : H →L[ℂ] H, b ∈ S.M.commutant ∧
          p = PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair
            (-(star b) S.phi) (b S.psi)} := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  have hpair_zero (c : H →L[ℂ] H) (hc : c ∈ S.M) :
      inner ℂ x (c S.psi) + inner ℂ S.phi (c y) = 0 := by
    have hr1 : (inner ℂ (c S.psi) x).re + (inner ℂ ((star c) S.phi) y).re = 0 := by
      have h := (Submodule.mem_orthogonal S.graph _).mp hxy _ (S.core_mem_graph c hc)
      change inner ℝ (c S.psi) x + inner ℝ ((star c) S.phi) y = 0 at h
      exact h
    have hr2 : (inner ℂ ((Complex.I • c) S.psi) x).re +
        (inner ℂ ((star (Complex.I • c)) S.phi) y).re = 0 := by
      have hcI : Complex.I • c ∈ S.M := S.M.toStarSubalgebra.smul_mem hc Complex.I
      have h := (Submodule.mem_orthogonal S.graph _).mp hxy _ (S.core_mem_graph _ hcI)
      change inner ℝ ((Complex.I • c) S.psi) x +
        inner ℝ ((star (Complex.I • c)) S.phi) y = 0 at h
      exact h
    have hI1 : (inner ℂ ((Complex.I • c) S.psi) x).re = (inner ℂ (c S.psi) x).im := by
      change (inner ℂ (Complex.I • c S.psi) x).re = _
      rw [inner_smul_left, Complex.conj_I]
      simp
    have hI2 : (inner ℂ ((star (Complex.I • c)) S.phi) y).re = -(inner ℂ ((star c) S.phi) y).im := by
      rw [star_smul, Complex.star_def, Complex.conj_I]
      change (inner ℂ ((-Complex.I) • (star c) S.phi) y).re = _
      rw [inner_smul_left, map_neg, Complex.conj_I, neg_neg]
      simp
    rw [hI1, hI2] at hr2
    have hadj : inner ℂ S.phi (c y) = inner ℂ ((star c) S.phi) y := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    have hre1 : (inner ℂ x (c S.psi)).re = (inner ℂ (c S.psi) x).re :=
      inner_re_symm (𝕜 := ℂ) x (c S.psi)
    have him1 : (inner ℂ x (c S.psi)).im = -(inner ℂ (c S.psi) x).im := by
      rw [← inner_conj_symm, Complex.conj_im]
    apply Complex.ext
    · rw [Complex.add_re, Complex.zero_re, hre1, hadj]
      exact hr1
    · rw [Complex.add_im, Complex.zero_im, him1, hadj]
      linarith
  have horth_rot (eps : ℝ) (a : H →L[ℂ] H) (ha : a ∈ S.M) :
      PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair ((eps : ℂ) • a y) (a S.psi) ∈
        (PhysProof.ModularTheory.BoundedRecovery.orbitGraph S.M S.phi x eps)ᗮ := by
    rw [PhysProof.ModularTheory.BoundedRecovery.orbitGraph, Submodule.orthogonal_closure]
    rintro p ⟨b, rfl⟩
    change inner ℂ
      (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair
        ((b : H →L[ℂ] H) S.phi) ((eps : ℂ) • (b : H →L[ℂ] H) x))
      (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair ((eps : ℂ) • a y) (a S.psi)) = 0
    rw [PhysProof.ModularTheory.BoundedRecovery.HilbertPair.inner_pair,
      inner_smul_right, inner_smul_left, Complex.conj_ofReal]
    have h1 : inner ℂ ((b : H →L[ℂ] H) S.phi) (a y) =
        inner ℂ S.phi ((star (b : H →L[ℂ] H) * a) y) := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
      rfl
    have h2 : inner ℂ ((b : H →L[ℂ] H) x) (a S.psi) =
        inner ℂ x ((star (b : H →L[ℂ] H) * a) S.psi) := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
      rfl
    rw [h1, h2, ← mul_add, add_comm, hpair_zero _ (mul_mem (star_mem b.property) ha), mul_zero]
  let eps : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have heps : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hinl : Tendsto (fun n =>
      PhysProof.ModularTheory.BoundedRecovery.graphBlock S.M S.phi x (eps n) false false y)
      atTop (𝓝 y) :=
    ((WithLp.fstL 2 ℂ H H).continuous.tendsto _).comp
      (PhysProof.ModularTheory.BoundedRecovery.orbitGraph_projection_inl_tendsto
        S.M S.phi x S.cyclic_phi eps heps y)
  have hinr_proj : Tendsto (fun n =>
      (PhysProof.ModularTheory.BoundedRecovery.orbitGraph S.M S.phi x (eps n)).starProjection
        (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.inr x))
      atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro d hd
    obtain ⟨v, ⟨a, ha, rfl⟩, hv⟩ := S.cyclic_psi.exists_dist_lt x (show 0 < d / 2 by positivity)
    have ht : Tendsto (fun n => ‖(eps n : ℂ) • a y‖) atTop (𝓝 0) := by
      have hh := (Complex.continuous_ofReal.tendsto _ |>.comp heps).smul_const (a y)
      convert hh.norm using 1 <;> simp
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 (d / 2) (by positivity))
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_zero_right]
    have hb := PhysProof.ModularTheory.BoundedRecovery.projection_norm_le_distance_orthogonal
      (PhysProof.ModularTheory.BoundedRecovery.orbitGraph S.M S.phi x (eps n))
      (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.inr x)
      (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair ((eps n : ℂ) • a y) (a S.psi))
      (horth_rot (eps n) a ha)
    have he : PhysProof.ModularTheory.BoundedRecovery.HilbertPair.inr x -
        PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair ((eps n : ℂ) • a y) (a S.psi) =
        PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair
          (-((eps n : ℂ) • a y)) (x - a S.psi) := by
      change PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair
        (0 - (eps n : ℂ) • a y) (x - a S.psi) = _
      rw [zero_sub]
    rw [he] at hb
    have hl := hb.trans (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.norm_pair_le _ _)
    rw [norm_neg] at hl
    rw [dist_eq_norm] at hv
    linarith [hN n hn]
  have hinr : Tendsto (fun n =>
      PhysProof.ModularTheory.BoundedRecovery.graphBlock S.M S.phi x (eps n) true true x)
      atTop (𝓝 0) := by
    convert ((WithLp.sndL 2 ℂ H H).continuous.tendsto _).comp hinr_proj using 1 <;>
      simp [PhysProof.ModularTheory.BoundedRecovery.graphBlock, Function.comp_def]
  let bn : ℕ → H →L[ℂ] H := fun n =>
    -((((n : ℝ) + 1 : ℝ) : ℂ)) •
      PhysProof.ModularTheory.BoundedRecovery.graphBlock S.M S.phi x (eps n) false true
  have hbn_mem (n : ℕ) : bn n ∈ S.M.commutant :=
    S.M.commutant.toStarSubalgebra.smul_mem
      (PhysProof.ModularTheory.BoundedRecovery.graphBlock_mem S.M S.phi x (eps n) false true) _
  have hbn_psi (n : ℕ) :
      bn n S.psi =
        PhysProof.ModularTheory.BoundedRecovery.graphBlock S.M S.phi x (eps n) false false y := by
    let G := PhysProof.ModularTheory.BoundedRecovery.orbitGraph S.M S.phi x (eps n)
    have ho : PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair ((eps n : ℂ) • y) S.psi ∈
        Gᗮ := by
      simpa only [_root_.one_apply_eq_self] using horth_rot (eps n) 1 (one_mem S.M)
    have ho' := congrArg (WithLp.fstL 2 ℂ H H) (G.starProjection_apply_eq_zero_iff.mpr ho)
    rw [PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair_eq_inl_add_inr] at ho'
    simp only [map_add, map_smul, map_zero] at ho'
    have hsum : (eps n : ℂ) •
        PhysProof.ModularTheory.BoundedRecovery.graphBlock S.M S.phi x (eps n) false false y +
        PhysProof.ModularTheory.BoundedRecovery.graphBlock S.M S.phi x (eps n) false true S.psi =
        0 := ho'
    have hneg : PhysProof.ModularTheory.BoundedRecovery.graphBlock
        S.M S.phi x (eps n) false true S.psi =
        -((eps n : ℂ) •
          PhysProof.ModularTheory.BoundedRecovery.graphBlock S.M S.phi x (eps n) false false y) :=
      eq_neg_of_add_eq_zero_right hsum
    change (-((((n : ℝ) + 1 : ℝ) : ℂ))) •
      PhysProof.ModularTheory.BoundedRecovery.graphBlock S.M S.phi x (eps n) false true S.psi = _
    rw [hneg, smul_neg, neg_smul, neg_neg, smul_smul]
    have hc : (((n : ℝ) + 1 : ℝ) : ℂ) * (eps n : ℂ) = 1 := by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      dsimp only [eps]
      exact_mod_cast (mul_one_div_cancel hpos.ne')
    rw [hc, one_smul]
  have hbn_phi (n : ℕ) :
      -(star (bn n)) S.phi =
        x - PhysProof.ModularTheory.BoundedRecovery.graphBlock S.M S.phi x (eps n) true true x := by
    let G := PhysProof.ModularTheory.BoundedRecovery.orbitGraph S.M S.phi x (eps n)
    have hc : PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair S.phi ((eps n : ℂ) • x) ∈
        G := by
      simpa only [_root_.one_apply_eq_self] using
        PhysProof.ModularTheory.BoundedRecovery.orbitGraph_core_mem S.M S.phi x (eps n) 1
          (one_mem S.M)
    have hc' := congrArg (WithLp.sndL 2 ℂ H H) (G.starProjection_eq_self_iff.mpr hc)
    rw [PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair_eq_inl_add_inr] at hc'
    simp only [map_add, map_smul, PhysProof.ModularTheory.BoundedRecovery.HilbertPair.snd_inl,
      PhysProof.ModularTheory.BoundedRecovery.HilbertPair.snd_inr, zero_add] at hc'
    have hsum : PhysProof.ModularTheory.BoundedRecovery.graphBlock
        S.M S.phi x (eps n) true false S.phi +
        (eps n : ℂ) •
          PhysProof.ModularTheory.BoundedRecovery.graphBlock S.M S.phi x (eps n) true true x =
        (eps n : ℂ) • x := hc'
    have h10 : PhysProof.ModularTheory.BoundedRecovery.graphBlock
        S.M S.phi x (eps n) true false S.phi =
        (eps n : ℂ) • (x -
          PhysProof.ModularTheory.BoundedRecovery.graphBlock S.M S.phi x (eps n) true true x) := by
      rw [smul_sub]
      exact eq_sub_iff_add_eq.mpr hsum
    have hstar : star (bn n) = -((((n : ℝ) + 1 : ℝ) : ℂ)) •
        PhysProof.ModularTheory.BoundedRecovery.graphBlock S.M S.phi x (eps n) true false := by
      dsimp only [bn]
      rw [star_smul, PhysProof.ModularTheory.BoundedRecovery.graphBlock_star]
      simp only [Complex.star_def, map_neg, Complex.conj_ofReal]
    rw [hstar]
    change -((-((((n : ℝ) + 1 : ℝ) : ℂ))) •
      PhysProof.ModularTheory.BoundedRecovery.graphBlock S.M S.phi x (eps n) true false S.phi) = _
    rw [h10, neg_smul, neg_neg, smul_smul]
    have hc1 : (((n : ℝ) + 1 : ℝ) : ℂ) * (eps n : ℂ) = 1 := by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      dsimp only [eps]
      exact_mod_cast (mul_one_div_cancel hpos.ne')
    rw [hc1, one_smul]
  have ht1 : Tendsto (fun n => -(star (bn n)) S.phi) atTop (𝓝 x) := by
    simp_rw [hbn_phi]
    simpa only [sub_zero] using tendsto_const_nhds.sub hinr
  have ht2 : Tendsto (fun n => bn n S.psi) atTop (𝓝 y) := by
    simp_rw [hbn_psi]
    exact hinl
  have hpair_t : Tendsto (fun n =>
      PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair (-(star (bn n)) S.phi) (bn n S.psi))
      atTop (𝓝 (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair x y)) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.continuous.tendsto _).comp
      (ht1.prodMk_nhds ht2)
  exact mem_closure_of_tendsto hpair_t (Eventually.of_forall fun n => ⟨bn n, hbn_mem n, rfl⟩)

private theorem relative_A_tendsto_of_psi_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : ℕ → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hM : ∀ n, (S n).M = S₀.M) (hphi : ∀ n, (S n).phi = S₀.phi)
    (hpsi : Tendsto (fun n => (S n).psi) atTop (𝓝 S₀.psi)) (x : H) :
    Tendsto (fun n => (S n).A x) atTop (𝓝 (S₀.A x)) := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let : ∀ n, (S n).graph.HasOrthogonalProjection := fun n => (S n).graph_hasProjection
  let : S₀.graph.HasOrthogonalProjection := S₀.graph_hasProjection
  have hP_in (p : PhysProof.ModularTheory.BoundedRecovery.HilbertPair H) (hp : p ∈ S₀.graph) :
      Tendsto (fun n => (S n).graph.starProjection p) atTop (𝓝 p) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hp_cl : p ∈ closure
        (S₀.coreMap.range : Set (PhysProof.ModularTheory.BoundedRecovery.HilbertPair H)) := hp
    obtain ⟨q, ⟨⟨a, ha⟩, rfl⟩, hq⟩ :=
      Metric.mem_closure_iff.mp hp_cl (ε / 4) (by positivity)
    let qn : ℕ → PhysProof.ModularTheory.BoundedRecovery.HilbertPair H := fun n =>
      PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair (a (S n).psi) ((star a) S₀.phi)
    have hqn_mem (n : ℕ) : qn n ∈ (S n).graph := by
      have ha' : a ∈ (S n).M := (hM n).symm ▸ ha
      simpa only [qn, hphi n] using (S n).core_mem_graph a ha'
    have hqn_t : Tendsto qn atTop
        (𝓝 (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair (a S₀.psi) ((star a) S₀.phi))) :=
      ((WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.continuous.tendsto _).comp
        (((a.continuous.tendsto _).comp hpsi).prodMk_nhds tendsto_const_nhds)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hqn_t (ε / 4) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have hdist : ‖(S n).graph.starProjection p - p‖ ≤ 2 * ‖p - qn n‖ := by
      have hfix : (S n).graph.starProjection (qn n) = qn n :=
        (S n).graph.starProjection_eq_self_iff.mpr (hqn_mem n)
      have hdecomp : (S n).graph.starProjection p - p =
          (S n).graph.starProjection (p - qn n) + (qn n - p) := by
        rw [map_sub, hfix]
        abel
      rw [hdecomp]
      have h1 : ‖(S n).graph.starProjection (p - qn n)‖ ≤ ‖p - qn n‖ :=
        (S n).graph.norm_starProjection_apply_le (p - qn n)
      have h2 : ‖qn n - p‖ = ‖p - qn n‖ := norm_sub_rev _ _
      linarith [norm_add_le ((S n).graph.starProjection (p - qn n)) (qn n - p)]
    have htri : ‖p - qn n‖ ≤
        dist p (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair (a S₀.psi) ((star a) S₀.phi)) +
        dist (qn n) (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair (a S₀.psi) ((star a) S₀.phi)) := by
      rw [← dist_eq_norm]
      exact dist_triangle_right _ _ _
    have hq' : dist p (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair (a S₀.psi) ((star a) S₀.phi)) < ε / 4 := hq
    linarith [hN n hn]
  have hP_orth (p : PhysProof.ModularTheory.BoundedRecovery.HilbertPair H) (hp : p ∈ S₀.graphᗮ) :
      Tendsto (fun n => (S n).graph.starProjection p) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hp_pair : PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair
        (WithLp.fstL 2 ℝ H H p) (WithLp.sndL 2 ℝ H H p) = p := rfl
    have hp_cl := relative_graph_orth_mem_closure_commutant S₀ (hp_pair.symm ▸ hp)
    rw [hp_pair] at hp_cl
    obtain ⟨q, ⟨b, hb, rfl⟩, hq⟩ :=
      Metric.mem_closure_iff.mp hp_cl (ε / 2) (by positivity)
    let qn : ℕ → PhysProof.ModularTheory.BoundedRecovery.HilbertPair H := fun n =>
      PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair (-(star b) S₀.phi) (b (S n).psi)
    have hqn_orth (n : ℕ) : qn n ∈ (S n).graphᗮ := by
      have hb' : b ∈ (S n).M.commutant := by rw [hM n]; exact hb
      simpa only [qn, hphi n] using relative_graph_orth_mem_of_commutant (S n) hb'
    have hqn_t : Tendsto qn atTop
        (𝓝 (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair (-(star b) S₀.phi) (b S₀.psi))) :=
      ((WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.continuous.tendsto _).comp
        (tendsto_const_nhds.prodMk_nhds ((b.continuous.tendsto _).comp hpsi))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hqn_t (ε / 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_zero_right]
    have hdist : ‖(S n).graph.starProjection p‖ ≤ ‖p - qn n‖ := by
      have hzero : (S n).graph.starProjection (qn n) = 0 :=
        (S n).graph.starProjection_apply_eq_zero_iff.mpr (hqn_orth n)
      have heq : (S n).graph.starProjection p = (S n).graph.starProjection (p - qn n) := by
        rw [map_sub, hzero, sub_zero]
      rw [heq]
      exact (S n).graph.norm_starProjection_apply_le (p - qn n)
    have htri : ‖p - qn n‖ ≤
        dist p (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair (-(star b) S₀.phi) (b S₀.psi)) +
        dist (qn n) (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair (-(star b) S₀.phi) (b S₀.psi)) := by
      rw [← dist_eq_norm]
      exact dist_triangle_right _ _ _
    linarith [hN n hn]
  let v : PhysProof.ModularTheory.BoundedRecovery.HilbertPair H :=
    PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair x 0
  have hv_split : v = S₀.graph.starProjection v + (v - S₀.graph.starProjection v) := by abel
  have ht_proj : Tendsto (fun n => (S n).graph.starProjection v) atTop
      (𝓝 (S₀.graph.starProjection v)) := by
    have h1 := hP_in (S₀.graph.starProjection v) (Submodule.starProjection_apply_mem S₀.graph v)
    have h2 := hP_orth (v - S₀.graph.starProjection v)
      (Submodule.sub_starProjection_mem_orthogonal v)
    have hsum := h1.add h2
    rw [add_zero] at hsum
    refine hsum.congr fun n => ?_
    rw [← map_add, ← hv_split]
  have hfst := ((WithLp.fstL 2 ℝ H H).continuous.tendsto _).comp ht_proj
  refine hfst.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_def, v]
  rw [(S n).projection_inl]
  rfl

private def realToComplexCM' :
    C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℝ) →ₐ[ℝ]
      C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℂ) where
  toFun f := ⟨fun r => (f r : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  map_one' := by ext r; simp
  map_mul' f g := by ext r; simp
  map_zero' := by ext r; simp
  map_add' f g := by ext r; simp
  commutes' r := by ext t; simp

private theorem relative_D_calculus_tendsto_of_psi_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : ℕ → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hM : ∀ n, (S n).M = S₀.M) (hphi : ∀ n, (S n).phi = S₀.phi)
    (hpsi : Tendsto (fun n => (S n).psi) atTop (𝓝 S₀.psi))
    (f : BoundedContinuousFunction ℝ ℂ) (x : H) :
    Tendsto (fun n => (S n).D.calculus f x) atTop (𝓝 (S₀.D.calculus f x)) := by
  have hint_real : ∀ g : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℝ), ∀ y : H,
      Tendsto (fun n => (S n).intervalCalculus (realToComplexCM' g) y) atTop
        (𝓝 (S₀.intervalCalculus (realToComplexCM' g) y)) := by
    let P : Set C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℝ) :=
      {g | ∀ y : H, Tendsto (fun n => (S n).intervalCalculus (realToComplexCM' g) y) atTop
        (𝓝 (S₀.intervalCalculus (realToComplexCM' g) y))}
    have hP_closed : IsClosed P := by
      rw [← closure_subset_iff_isClosed]
      intro g hg y
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hδ : 0 < ε / (3 * (‖y‖ + 1)) := by positivity
      obtain ⟨h, hhP, hgh⟩ := Metric.mem_closure_iff.mp hg (ε / (3 * (‖y‖ + 1))) hδ
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hhP y) (ε / 3) (by positivity)
      refine ⟨N, fun n hn => ?_⟩
      have hnorm_diff : ‖realToComplexCM' g - realToComplexCM' h‖ ≤ ‖g - h‖ := by
        rw [ContinuousMap.norm_le _ (norm_nonneg _)]
        intro r
        change ‖((g r : ℂ) - (h r : ℂ))‖ ≤ ‖g - h‖
        rw [← Complex.ofReal_sub, Complex.norm_real]
        exact ContinuousMap.norm_coe_le_norm (g - h) r
      have h1 : ‖(S n).intervalCalculus (realToComplexCM' g) y -
          (S n).intervalCalculus (realToComplexCM' h) y‖ ≤ ‖g - h‖ * ‖y‖ := by
        rw [← _root_.sub_apply, ← map_sub]
        exact ((S n).intervalCalculus _).le_opNorm y |>.trans
          (mul_le_mul_of_nonneg_right (((S n).intervalCalculus_norm_le _).trans hnorm_diff)
            (norm_nonneg y))
      have h2 : ‖S₀.intervalCalculus (realToComplexCM' g) y -
          S₀.intervalCalculus (realToComplexCM' h) y‖ ≤ ‖g - h‖ * ‖y‖ := by
        rw [← _root_.sub_apply, ← map_sub]
        exact (S₀.intervalCalculus _).le_opNorm y |>.trans
          (mul_le_mul_of_nonneg_right ((S₀.intervalCalculus_norm_le _).trans hnorm_diff)
            (norm_nonneg y))
      have hsmall : ‖g - h‖ * ‖y‖ < ε / 3 := by
        rw [dist_eq_norm] at hgh
        have hpos : (0 : ℝ) < ‖y‖ + 1 := by positivity
        have h1' : ‖g - h‖ * (‖y‖ + 1) < ε / 3 := by
          have := mul_lt_mul_of_pos_right hgh hpos
          have heq : ε / (3 * (‖y‖ + 1)) * (‖y‖ + 1) = ε / 3 := by field_simp [hpos.ne']
          linarith
        nlinarith [norm_nonneg (g - h)]
      rw [dist_eq_norm]
      have htri : ‖(S n).intervalCalculus (realToComplexCM' g) y -
          S₀.intervalCalculus (realToComplexCM' g) y‖ ≤
          ‖(S n).intervalCalculus (realToComplexCM' g) y -
            (S n).intervalCalculus (realToComplexCM' h) y‖ +
          ‖(S n).intervalCalculus (realToComplexCM' h) y -
            S₀.intervalCalculus (realToComplexCM' h) y‖ +
          ‖S₀.intervalCalculus (realToComplexCM' h) y -
            S₀.intervalCalculus (realToComplexCM' g) y‖ := by
        have hstep := norm_sub_le_norm_sub_add_norm_sub
          ((S n).intervalCalculus (realToComplexCM' g) y)
          ((S n).intervalCalculus (realToComplexCM' h) y)
          (S₀.intervalCalculus (realToComplexCM' g) y)
        have hstep2 := norm_sub_le_norm_sub_add_norm_sub
          ((S n).intervalCalculus (realToComplexCM' h) y)
          (S₀.intervalCalculus (realToComplexCM' h) y)
          (S₀.intervalCalculus (realToComplexCM' g) y)
        linarith
      have hmid : ‖(S n).intervalCalculus (realToComplexCM' h) y -
          S₀.intervalCalculus (realToComplexCM' h) y‖ < ε / 3 := by
        simpa [dist_eq_norm] using hN n hn
      rw [norm_sub_rev (S₀.intervalCalculus (realToComplexCM' h) y)] at htri
      linarith
    intro g
    change g ∈ P
    induction g using ContinuousMap.induction_on_of_compact with
    | const c =>
      intro y
      have hconst : realToComplexCM' (ContinuousMap.const _ c) =
          (c : ℂ) • (1 : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℂ)) := by
        ext t; simp [realToComplexCM']
      simp only [hconst, map_smul, map_one]
      exact tendsto_const_nhds
    | id =>
      intro y
      have hid : realToComplexCM'
          (ContinuousMap.restrict PhysProof.ModularTheory.BoundedRecovery.UnitInterval
            (ContinuousMap.id ℝ)) =
          PhysProof.ModularTheory.BoundedRecovery.intervalCoordinate := by ext t; rfl
      simp only [hid, RelativeCyclicSeparatingData.intervalCalculus_coordinate]
      exact relative_A_tendsto_of_psi_tendsto S S₀ hM hphi hpsi y
    | star_id =>
      intro y
      simp only [star_trivial]
      have hid : realToComplexCM'
          (ContinuousMap.restrict PhysProof.ModularTheory.BoundedRecovery.UnitInterval
            (ContinuousMap.id ℝ)) =
          PhysProof.ModularTheory.BoundedRecovery.intervalCoordinate := by ext t; rfl
      simp only [hid, RelativeCyclicSeparatingData.intervalCalculus_coordinate]
      exact relative_A_tendsto_of_psi_tendsto S S₀ hM hphi hpsi y
    | add g₁ g₂ h₁ h₂ =>
      intro y
      simp only [map_add, _root_.add_apply]
      exact (h₁ y).add (h₂ y)
    | mul g₁ g₂ h₁ h₂ =>
      intro y
      simp only [map_mul, _root_.mul_apply_eq_comp]
      rw [Metric.tendsto_atTop]
      intro ε hε
      let M1 : ℝ := ‖realToComplexCM' g₁‖ + 1
      have hM1 : 0 < M1 := by positivity
      obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp
        (h₁ (S₀.intervalCalculus (realToComplexCM' g₂) y)) (ε / 2) (by positivity)
      obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp (h₂ y) (ε / (2 * M1)) (by positivity)
      refine ⟨max N1 N2, fun n hn => ?_⟩
      rw [dist_eq_norm]
      have htri : ‖(S n).intervalCalculus (realToComplexCM' g₁)
            ((S n).intervalCalculus (realToComplexCM' g₂) y) -
          S₀.intervalCalculus (realToComplexCM' g₁)
            (S₀.intervalCalculus (realToComplexCM' g₂) y)‖ ≤
          ‖(S n).intervalCalculus (realToComplexCM' g₁)
            ((S n).intervalCalculus (realToComplexCM' g₂) y -
              S₀.intervalCalculus (realToComplexCM' g₂) y)‖ +
          ‖(S n).intervalCalculus (realToComplexCM' g₁)
              (S₀.intervalCalculus (realToComplexCM' g₂) y) -
            S₀.intervalCalculus (realToComplexCM' g₁)
              (S₀.intervalCalculus (realToComplexCM' g₂) y)‖ := by
        rw [map_sub]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      have hterm1 : ‖(S n).intervalCalculus (realToComplexCM' g₁)
            ((S n).intervalCalculus (realToComplexCM' g₂) y -
              S₀.intervalCalculus (realToComplexCM' g₂) y)‖ < ε / 2 := by
        have hb := ((S n).intervalCalculus (realToComplexCM' g₁)).le_opNorm
          ((S n).intervalCalculus (realToComplexCM' g₂) y -
            S₀.intervalCalculus (realToComplexCM' g₂) y)
        have hbn := (S n).intervalCalculus_norm_le (realToComplexCM' g₁)
        have h2' : ‖(S n).intervalCalculus (realToComplexCM' g₂) y -
            S₀.intervalCalculus (realToComplexCM' g₂) y‖ < ε / (2 * M1) := by
          simpa [dist_eq_norm] using hN2 n ((le_max_right N1 N2).trans hn)
        have hmul : M1 * (ε / (2 * M1)) = ε / 2 := by field_simp [hM1.ne']
        have hle1 : ‖(S n).intervalCalculus (realToComplexCM' g₁)‖ ≤ M1 := by linarith
        nlinarith [norm_nonneg ((S n).intervalCalculus (realToComplexCM' g₂) y -
          S₀.intervalCalculus (realToComplexCM' g₂) y)]
      have hterm2 : ‖(S n).intervalCalculus (realToComplexCM' g₁)
            (S₀.intervalCalculus (realToComplexCM' g₂) y) -
          S₀.intervalCalculus (realToComplexCM' g₁)
            (S₀.intervalCalculus (realToComplexCM' g₂) y)‖ < ε / 2 := by
        simpa [dist_eq_norm] using hN1 n ((le_max_left N1 N2).trans hn)
      linarith
    | frequently g hg =>
      have hmem : g ∈ closure P := mem_closure_of_frequently_of_tendsto hg tendsto_id
      rwa [hP_closed.closure_eq] at hmem
  have hint_complex (g : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℂ)) (y : H) :
      Tendsto (fun n => (S n).intervalCalculus g y) atTop (𝓝 (S₀.intervalCalculus g y)) := by
    let gre : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℝ) :=
      ⟨fun r => (g r).re, Complex.continuous_re.comp g.continuous⟩
    let gim : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℝ) :=
      ⟨fun r => (g r).im, Complex.continuous_im.comp g.continuous⟩
    have hsplit : g = realToComplexCM' gre + Complex.I • realToComplexCM' gim := by
      ext r
      change g r = ((g r).re : ℂ) + Complex.I * ((g r).im : ℂ)
      rw [mul_comm, Complex.re_add_im]
    rw [hsplit]
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply]
    exact (hint_real gre y).add ((hint_real gim y).const_smul Complex.I)
  have hK_tend (y : H) : Tendsto (fun n => (S n).K y) atTop (𝓝 (S₀.K y)) := by
    simpa only [RelativeCyclicSeparatingData.intervalCalculus_weight] using
      hint_complex PhysProof.ModularTheory.BoundedRecovery.intervalWeight y
  have hon_K (y : H) :
      Tendsto (fun n => (S n).D.calculus f (S₀.K y)) atTop (𝓝 (S₀.D.calculus f (S₀.K y))) := by
    have hdiff : Tendsto (fun n => (S n).D.calculus f (S₀.K y - (S n).K y)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hle (n : ℕ) : ‖(S n).D.calculus f (S₀.K y - (S n).K y)‖ ≤
          ‖f‖ * ‖S₀.K y - (S n).K y‖ :=
        ((S n).D.calculus f).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le (S n).D.calculus f)
            (norm_nonneg _))
      refine squeeze_zero (fun _ => norm_nonneg _) hle ?_
      have ht : Tendsto (fun n => ‖S₀.K y - (S n).K y‖) atTop (𝓝 0) := by
        simpa [sub_self] using (tendsto_const_nhds (x := S₀.K y) |>.sub (hK_tend y)).norm
      simpa only [mul_zero] using ht.const_mul ‖f‖
    have hmain : Tendsto (fun n => (S n).D.calculus f ((S n).K y)) atTop
        (𝓝 (S₀.D.calculus f (S₀.K y))) := by
      have heq (S' : RelativeCyclicSeparatingData H) :
          S'.D.calculus f (S'.K y) =
            S'.intervalCalculus (PhysProof.ModularTheory.BoundedRecovery.weightedPullback f) y :=
        S'.logCalculus_weighted f y
      simp_rw [heq]
      exact hint_complex (PhysProof.ModularTheory.BoundedRecovery.weightedPullback f) y
    have hsum := hdiff.add hmain
    rw [zero_add] at hsum
    refine hsum.congr fun n => ?_
    rw [← map_add, sub_add_cancel]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let Mf : ℝ := ‖f‖ + 1
  have hMf : 0 < Mf := by positivity
  obtain ⟨y, hy⟩ := S₀.K_dense.exists_dist_lt x (show 0 < ε / (3 * Mf) by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hon_K y) (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have htri : ‖(S n).D.calculus f x - S₀.D.calculus f x‖ ≤
      ‖(S n).D.calculus f (x - S₀.K y)‖ +
      ‖(S n).D.calculus f (S₀.K y) - S₀.D.calculus f (S₀.K y)‖ +
      ‖S₀.D.calculus f (S₀.K y - x)‖ := by
    rw [map_sub, map_sub]
    have h1 := norm_sub_le_norm_sub_add_norm_sub
      ((S n).D.calculus f x) ((S n).D.calculus f (S₀.K y)) (S₀.D.calculus f x)
    have h2 := norm_sub_le_norm_sub_add_norm_sub
      ((S n).D.calculus f (S₀.K y)) (S₀.D.calculus f (S₀.K y)) (S₀.D.calculus f x)
    linarith
  have hxy_norm : ‖x - S₀.K y‖ < ε / (3 * Mf) := by
    rw [dist_eq_norm] at hy
    exact hy
  have h1 : ‖(S n).D.calculus f (x - S₀.K y)‖ < ε / 3 := by
    have hb := ((S n).D.calculus f).le_opNorm (x - S₀.K y)
    have hbn := NonUnitalStarAlgHom.norm_apply_le (S n).D.calculus f
    have hmul : Mf * (ε / (3 * Mf)) = ε / 3 := by field_simp [hMf.ne']
    nlinarith [norm_nonneg (x - S₀.K y)]
  have h3 : ‖S₀.D.calculus f (S₀.K y - x)‖ < ε / 3 := by
    have hb := (S₀.D.calculus f).le_opNorm (S₀.K y - x)
    have hbn := NonUnitalStarAlgHom.norm_apply_le S₀.D.calculus f
    have hmul : Mf * (ε / (3 * Mf)) = ε / 3 := by field_simp [hMf.ne']
    rw [norm_sub_rev] at hb
    nlinarith [norm_nonneg (x - S₀.K y)]
  have h2 : ‖(S n).D.calculus f (S₀.K y) - S₀.D.calculus f (S₀.K y)‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN n hn
  linarith

private theorem relative_D_calculus_inner_tendsto_of_psi_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : ℕ → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hM : ∀ n, (S n).M = S₀.M) (hphi : ∀ n, (S n).phi = S₀.phi)
    (hpsi : Tendsto (fun n => (S n).psi) atTop (𝓝 S₀.psi))
    (f : BoundedContinuousFunction ℝ ℂ) :
    Tendsto (fun n => inner ℂ (S n).psi ((S n).D.calculus f (S n).psi)) atTop
      (𝓝 (inner ℂ S₀.psi (S₀.D.calculus f S₀.psi))) := by
  have ht_vec : Tendsto (fun n => (S n).D.calculus f (S n).psi) atTop
      (𝓝 (S₀.D.calculus f S₀.psi)) := by
    have hdiff : Tendsto (fun n => (S n).D.calculus f ((S n).psi - S₀.psi)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hle (n : ℕ) : ‖(S n).D.calculus f ((S n).psi - S₀.psi)‖ ≤
          ‖f‖ * ‖(S n).psi - S₀.psi‖ :=
        ((S n).D.calculus f).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le (S n).D.calculus f)
            (norm_nonneg _))
      refine squeeze_zero (fun _ => norm_nonneg _) hle ?_
      have ht : Tendsto (fun n => ‖(S n).psi - S₀.psi‖) atTop (𝓝 0) := by
        simpa [sub_self] using (hpsi.sub (tendsto_const_nhds (x := S₀.psi))).norm
      simpa only [mul_zero] using ht.const_mul ‖f‖
    have hmain := relative_D_calculus_tendsto_of_psi_tendsto S S₀ hM hphi hpsi f S₀.psi
    have hsum := hdiff.add hmain
    rw [zero_add] at hsum
    refine hsum.congr fun n => ?_
    rw [← map_add, sub_add_cancel]
  exact hpsi.inner ht_vec

private theorem arakiRelativeEntropy_le_of_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : ℕ → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hM : ∀ n, (S n).M = S₀.M) (hphi : ∀ n, (S n).phi = S₀.phi)
    (hpsi : Tendsto (fun n => (S n).psi) atTop (𝓝 S₀.psi))
    {E : ℕ → ℝ} {E₀ : ℝ}
    (hE_le : ∀ n, arakiRelativeEntropy (S n) ≤ ENNReal.ofReal (E n))
    (hE_lim : Tendsto E atTop (𝓝 E₀)) :
    arakiRelativeEntropy S₀ ≤ ENNReal.ofReal E₀ := by
  unfold arakiRelativeEntropy
  refine iSup_le fun M => ?_
  have happrox_t : Tendsto (fun n => ENNReal.ofReal (arakiApprox (S n) M)) atTop
      (𝓝 (ENNReal.ofReal (arakiApprox S₀ M))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      ((Complex.continuous_re.tendsto _).comp
        (relative_D_calculus_inner_tendsto_of_psi_tendsto S S₀ hM hphi hpsi (arakiCutoff M)))
  have hE_t : Tendsto (fun n => ENNReal.ofReal (E n)) atTop (𝓝 (ENNReal.ofReal E₀)) :=
    (ENNReal.continuous_ofReal.tendsto _).comp hE_lim
  exact le_of_tendsto_of_tendsto happrox_t hE_t (Eventually.of_forall fun n =>
    (le_iSup (fun k : ℕ => ENNReal.ofReal (arakiApprox (S n) k)) M).trans (hE_le n))

private def lowerBoundBCF (N : ℕ) : BoundedContinuousFunction ℝ ℂ :=
  PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff N *
    PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff N -
    1 - clampedLog (N : ℝ)

private theorem lowerBoundBCF_le_arakiCutoff (N M : ℕ) (hNM : Real.exp (N : ℝ) + (N : ℝ) ≤ (M : ℝ))
    (u : ℝ) :
    ((lowerBoundBCF N u).re) ≤ (arakiCutoff M u).re := by
  have hlb : (lowerBoundBCF N u).re =
      Real.exp (min (N : ℝ) u) - 1 - max (-(N : ℝ)) (min (N : ℝ) u) := by
    change (((Real.exp (min (N : ℝ) u / 2) : ℂ) * (Real.exp (min (N : ℝ) u / 2) : ℂ) - 1 -
      ((max (-(N : ℝ)) (min (N : ℝ) u) : ℝ) : ℂ))).re = _
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_halves]
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
  have hac : (arakiCutoff M u).re = min (M : ℝ) (kleinFn u) := by
    change (((min (M : ℝ) (kleinFn u) : ℝ) : ℂ)).re = _
    exact Complex.ofReal_re _
  rw [hlb, hac]
  refine le_min ?_ ?_
  · have h1 : Real.exp (min (N : ℝ) u) ≤ Real.exp (N : ℝ) :=
      Real.exp_le_exp.mpr (min_le_left _ _)
    have h2 : -(N : ℝ) ≤ max (-(N : ℝ)) (min (N : ℝ) u) := le_max_left _ _
    linarith
  · unfold kleinFn
    by_cases huN : u ≤ (N : ℝ)
    · rw [min_eq_right huN]
      have hmax : u ≤ max (-(N : ℝ)) u := le_max_right _ _
      linarith
    · push Not at huN
      rw [min_eq_left huN.le, max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) N])]
      have hpos : 0 ≤ u - (N : ℝ) := by linarith
      have hexp1 : 1 ≤ Real.exp (N : ℝ) := Real.one_le_exp (Nat.cast_nonneg N)
      have hexp2 : u - (N : ℝ) ≤ Real.exp (u - (N : ℝ)) - 1 := by
        linarith [Real.add_one_le_exp (u - (N : ℝ))]
      have hmul : Real.exp u - Real.exp (N : ℝ) =
          Real.exp (N : ℝ) * (Real.exp (u - (N : ℝ)) - 1) := by
        rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
      nlinarith

private theorem arakiRelativeEntropy_ge_of_lowerBoundBCF {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : RelativeCyclicSeparatingData H)
    {E : ℝ} {C : ℝ}
    (hlog : ∀ N : ℕ, 1 ≤ N →
      E - C / (N : ℝ) ≤ -(inner ℂ S.psi (S.D.calculus (clampedLog (N : ℝ)) S.psi)).re) :
    ENNReal.ofReal E ≤ arakiRelativeEntropy S := by
  have hstep (N : ℕ) (hN : 1 ≤ N) :
      ENNReal.ofReal (‖S.D.calculus (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff N)
          S.psi‖ ^ 2 - 1 + (E - C / (N : ℝ))) ≤ arakiRelativeEntropy S := by
    obtain ⟨M, hM⟩ := exists_nat_ge (Real.exp (N : ℝ) + (N : ℝ))
    have hdiff_le : (inner ℂ S.psi (S.D.calculus (lowerBoundBCF N) S.psi)).re ≤
        arakiApprox S M := by
      let d : BoundedContinuousFunction ℝ ℂ := arakiCutoff M - lowerBoundBCF N
      have hreal (u : ℝ) : (d u).im = 0 ∧ 0 ≤ (d u).re := by
        have h1 : (arakiCutoff M u).im = 0 := Complex.ofReal_im _
        have h2 : (lowerBoundBCF N u).im = 0 := by
          change (((Real.exp (min (N : ℝ) u / 2) : ℂ) * (Real.exp (min (N : ℝ) u / 2) : ℂ) - 1 -
            ((max (-(N : ℝ)) (min (N : ℝ) u) : ℝ) : ℂ))).im = 0
          rw [← Complex.ofReal_mul]
          simp only [Complex.sub_im, Complex.one_im, Complex.ofReal_im, sub_zero]
        refine ⟨by change (arakiCutoff M u - lowerBoundBCF N u).im = 0; rw [Complex.sub_im, h1, h2, sub_zero],
          sub_nonneg.mpr (lowerBoundBCF_le_arakiCutoff N M hM u)⟩
      let r : BoundedContinuousFunction ℝ ℂ :=
        BoundedContinuousFunction.ofNormedAddCommGroup
          (fun u => ((Real.sqrt (d u).re : ℝ) : ℂ))
          (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (Complex.continuous_re.comp d.continuous)))
          (Real.sqrt ‖d‖) (fun u => by
            rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
            exact Real.sqrt_le_sqrt ((Complex.re_le_norm (d u)).trans (d.norm_coe_le_norm u)))
      have hd_eq : d = star r * r := by
        ext u
        change d u = star ((Real.sqrt (d u).re : ℝ) : ℂ) * ((Real.sqrt (d u).re : ℝ) : ℂ)
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (hreal u).2]
        exact Complex.ext (by simp) (by simp [(hreal u).1])
      have hsub_nn : 0 ≤ arakiApprox S M -
          (inner ℂ S.psi (S.D.calculus (lowerBoundBCF N) S.psi)).re := by
        unfold arakiApprox
        rw [← Complex.sub_re, ← inner_sub_right, ← _root_.sub_apply, ← map_sub]
        change 0 ≤ (inner ℂ S.psi (S.D.calculus d S.psi)).re
        rw [hd_eq, map_mul, map_star]
        change 0 ≤ (inner ℂ S.psi
          (ContinuousLinearMap.adjoint (S.D.calculus r) (S.D.calculus r S.psi))).re
        rw [ContinuousLinearMap.adjoint_inner_right]
        change 0 ≤ RCLike.re (inner ℂ (S.D.calculus r S.psi) (S.D.calculus r S.psi))
        rw [inner_self_eq_norm_sq (𝕜 := ℂ)]
        exact sq_nonneg _
      linarith
    have hlb_eq : (inner ℂ S.psi (S.D.calculus (lowerBoundBCF N) S.psi)).re =
        ‖S.D.calculus (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff N) S.psi‖ ^ 2 -
          1 - (inner ℂ S.psi (S.D.calculus (clampedLog (N : ℝ)) S.psi)).re := by
      unfold lowerBoundBCF
      rw [map_sub, map_sub, map_mul, map_one, _root_.sub_apply, _root_.sub_apply,
        _root_.one_apply_eq_self, inner_sub_right, inner_sub_right, Complex.sub_re, Complex.sub_re]
      have hsa : star (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff N) =
          PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff N := by
        ext u
        change star (Real.exp (min (N : ℝ) u / 2) : ℂ) = (Real.exp (min (N : ℝ) u / 2) : ℂ)
        exact Complex.conj_ofReal _
      have hnorm_sq : (inner ℂ S.psi
          ((S.D.calculus (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff N) *
            S.D.calculus (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff N))
            S.psi)).re =
          ‖S.D.calculus (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff N) S.psi‖ ^ 2 := by
        nth_rw 1 [← hsa]
        rw [map_star]
        change (inner ℂ S.psi
          (ContinuousLinearMap.adjoint
            (S.D.calculus (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff N))
            (S.D.calculus (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff N) S.psi))).re = _
        rw [ContinuousLinearMap.adjoint_inner_right]
        exact inner_self_eq_norm_sq (𝕜 := ℂ) _
      have hpsi1 : (inner ℂ S.psi S.psi).re = 1 := by
        change RCLike.re (inner ℂ S.psi S.psi) = 1
        rw [inner_self_eq_norm_sq (𝕜 := ℂ), S.norm_psi]
        norm_num
      rw [hnorm_sq, hpsi1]
    have hval_le : ‖S.D.calculus (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff N)
          S.psi‖ ^ 2 - 1 + (E - C / (N : ℝ)) ≤ arakiApprox S M := by
      linarith [hlog N hN]
    exact (ENNReal.ofReal_le_ofReal hval_le).trans
      (le_iSup (fun k : ℕ => ENNReal.ofReal (arakiApprox S k)) M)
  have ht_norm : Tendsto (fun N : ℕ =>
      ‖S.D.calculus (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff N) S.psi‖ ^ 2)
      atTop (𝓝 1) := by
    have h1 := ((S.psi_mem_halfGraph).norm).pow 2
    rwa [S.J.symm.norm_map, S.norm_phi, one_pow] at h1
  have ht_div : Tendsto (fun N : ℕ => C / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht_all : Tendsto (fun N : ℕ =>
      ENNReal.ofReal (‖S.D.calculus (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff N)
        S.psi‖ ^ 2 - 1 + (E - C / (N : ℝ)))) atTop (𝓝 (ENNReal.ofReal E)) := by
    have hR := (ht_norm.sub (tendsto_const_nhds (x := (1 : ℝ)))).add
      ((tendsto_const_nhds (x := E)).sub ht_div)
    have hEq : (1 : ℝ) - 1 + (E - 0) = E := by ring
    rw [hEq] at hR
    exact (ENNReal.continuous_ofReal.tendsto _).comp hR
  exact le_of_tendsto ht_all (eventually_ge_atTop 1 |>.mono fun N hN => hstep N hN)

private theorem split_unitary_relative_D_calculus {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S₀ : PhysProof.ModularTheory.BoundedRecovery.StandardModularData H)
    (u v : H →L[ℂ] H)
    (huM : u ∈ S₀.M) (huL : star u * u = 1) (huR : u * star u = 1)
    (hvM' : v ∈ S₀.M.commutant) (hvL : star v * v = 1) (hvR : v * star v = 1)
    (S : RelativeCyclicSeparatingData H)
    (hM : S.M = S₀.M) (hphi : S.phi = S₀.xi) (hpsi : S.psi = v (u S₀.xi))
    (f : BoundedContinuousFunction ℝ ℂ) :
    inner ℂ S.psi (S.D.calculus f S.psi) =
      inner ℂ (u S₀.xi) (S₀.D.calculus f (u S₀.xi)) := by
  let Su := unitaryExcitationRelativeData S₀ u huM huL huR
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let : Su.graph.HasOrthogonalProjection := Su.graph_hasProjection
  let : S.graph.HasOrthogonalProjection := S.graph_hasProjection
  have hv_star (x : H) : (star v) (v x) = x := by
    change (star v * v) x = x; rw [hvL]; rfl
  have hv_apply_star (x : H) : v ((star v) x) = x := by
    change (v * star v) x = x; rw [hvR]; rfl
  have hv_inner (x y : H) : inner ℂ (v x) (v y) = inner ℂ x y := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    change inner ℂ x ((star v * v) y) = inner ℂ x y
    rw [hvL]; rfl
  have hgraph_iff (x y : H) :
      PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair x y ∈ S.graph ↔
        PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair ((star v) x) y ∈ Su.graph := by
    rw [S.graph_iff_closure, Su.graph_iff_closure]
    let T : H × H ≃ₜ H × H :=
      { toFun := fun p => (v p.1, p.2)
        invFun := fun p => ((star v) p.1, p.2)
        left_inv := fun ⟨a, b⟩ => Prod.ext (hv_star a) rfl
        right_inv := fun ⟨a, b⟩ => Prod.ext (hv_apply_star a) rfl
        continuous_toFun := (v.continuous.comp continuous_fst).prodMk continuous_snd
        continuous_invFun := ((star v).continuous.comp continuous_fst).prodMk continuous_snd }
    let CoreS : Set (H × H) := {p | ∃ a : H →L[ℂ] H, a ∈ S.M ∧ p = (a S.psi, (star a) S.phi)}
    let CoreU : Set (H × H) := {p | ∃ a : H →L[ℂ] H, a ∈ S₀.M ∧ p = (a (u S₀.xi), (star a) S₀.xi)}
    have hcore : CoreS = T '' CoreU := by
      ext ⟨a, b⟩
      constructor
      · rintro ⟨c, hc, hcab⟩
        have hc0 : c ∈ S₀.M := hM ▸ hc
        have hcomm := VonNeumannAlgebra.mem_commutant_iff.mp hvM' c hc0
        refine ⟨(c (u S₀.xi), (star c) S₀.xi), ⟨c, hc0, rfl⟩, ?_⟩
        apply Prod.ext
        · have ha : a = c S.psi := congrArg Prod.fst hcab
          rw [ha, hpsi]
          exact (congrArg (fun L : H →L[ℂ] H => L (u S₀.xi)) hcomm).symm
        · have hb : b = (star c) S.phi := congrArg Prod.snd hcab
          rw [hb, hphi]
          rfl
      · rintro ⟨_, ⟨c, hc0, rfl⟩, hxy⟩
        have hcomm := VonNeumannAlgebra.mem_commutant_iff.mp hvM' c hc0
        refine ⟨c, hM.symm ▸ hc0, ?_⟩
        apply Prod.ext
        · have ha : v (c (u S₀.xi)) = a := congrArg Prod.fst hxy
          rw [← ha, hpsi]
          exact (congrArg (fun L : H →L[ℂ] H => L (u S₀.xi)) hcomm).symm
        · have hb : (star c) S₀.xi = b := congrArg Prod.snd hxy
          rw [← hb, hphi]
    change (x, y) ∈ closure CoreS ↔ ((star v) x, y) ∈ closure CoreU
    rw [hcore, ← T.image_closure]
    constructor
    · rintro ⟨⟨a, b⟩, hab, hxy⟩
      have hx : v a = x := congrArg Prod.fst hxy
      have hy : b = y := congrArg Prod.snd hxy
      rw [← hx, ← hy, hv_star]
      exact hab
    · intro h
      exact ⟨((star v) x, y), h, Prod.ext (hv_apply_star x) rfl⟩
  have hA : S.A = v * Su.A * star v := by
    apply ContinuousLinearMap.ext
    intro x
    let ax : H := v (Su.A ((star v) x))
    let cx : H := Su.blockC ((star v) x)
    have hmem : PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair ax cx ∈ S.graph := by
      rw [hgraph_iff]
      dsimp only [ax, cx]
      rw [hv_star]
      have hp := Submodule.starProjection_apply_mem Su.graph
        (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair ((star v) x) 0)
      rw [Su.projection_inl] at hp
      exact hp
    have horth : PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair (x - ax) (-cx) ∈
        S.graphᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro ⟨x', y'⟩ hp
      have hp' := (hgraph_iff x' y').mp hp
      have hsub := Submodule.sub_starProjection_mem_orthogonal (K := Su.graph)
        (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair ((star v) x) 0)
      rw [Su.projection_inl] at hsub
      have h0 := (Submodule.mem_orthogonal Su.graph _).mp hsub _ hp'
      change (inner ℂ ((star v) x') ((star v) x - Su.A ((star v) x))).re +
        (inner ℂ y' (0 - Su.blockC ((star v) x))).re = 0 at h0
      change (inner ℂ x' (x - ax)).re + (inner ℂ y' (-cx)).re = 0
      have h1 : inner ℂ x' (x - ax) = inner ℂ ((star v) x') ((star v) x - Su.A ((star v) x)) := by
        have hxa : x - ax = v ((star v) x - Su.A ((star v) x)) := by
          rw [map_sub]
          change x - v (Su.A ((star v) x)) = v ((star v) x) - v (Su.A ((star v) x))
          rw [hv_apply_star]
        rw [hxa, ← hv_inner ((star v) x') ((star v) x - Su.A ((star v) x)), hv_apply_star]
      rw [h1]
      simpa only [zero_sub, cx] using h0
    have hsplit : PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair x 0 =
        PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair ax cx +
        PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair (x - ax) (-cx) := by
      apply WithLp.ofLp_injective 2
      ext1
      · change x = ax + (x - ax); abel
      · change (0 : H) = cx + -cx; simp
    have hproj : S.graph.starProjection
        (PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair x 0) =
        PhysProof.ModularTheory.BoundedRecovery.HilbertPair.pair ax cx := by
      rw [hsplit, map_add, S.graph.starProjection_eq_self_iff.mpr hmem,
        S.graph.starProjection_apply_eq_zero_iff.mpr horth, add_zero]
    exact congrArg (WithLp.fstL 2 ℝ H H) hproj
  have hconj_mul (T₁ T₂ : H →L[ℂ] H) :
      (v * T₁ * star v) * (v * T₂ * star v) = v * (T₁ * T₂) * star v := by
    calc (v * T₁ * star v) * (v * T₂ * star v)
        = v * T₁ * (star v * v) * T₂ * star v := by noncomm_ring
      _ = v * (T₁ * T₂) * star v := by rw [hvL]; noncomm_ring
  have hreal : ∀ g : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℝ),
      S.intervalCalculus (realToComplexCM' g) =
        v * Su.intervalCalculus (realToComplexCM' g) * star v := by
    have hcontR : Continuous (fun g : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℝ) =>
        v * Su.intervalCalculus (realToComplexCM' g) * star v) :=
      (continuous_const.mul (Su.intervalCalculus_continuous.comp
        (ContinuousMap.continuous_postcomp ⟨Complex.ofReal, Complex.continuous_ofReal⟩))).mul
        continuous_const
    have hcl : IsClosed {g : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℝ) |
        S.intervalCalculus (realToComplexCM' g) =
          v * Su.intervalCalculus (realToComplexCM' g) * star v} :=
      isClosed_eq (S.intervalCalculus_continuous.comp
        (ContinuousMap.continuous_postcomp ⟨Complex.ofReal, Complex.continuous_ofReal⟩)) hcontR
    intro g
    induction g using ContinuousMap.induction_on_of_compact with
    | const c =>
      have hconst : realToComplexCM' (ContinuousMap.const _ c) =
          (c : ℂ) • (1 : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℂ)) := by
        ext t; simp [realToComplexCM']
      rw [hconst, map_smul, map_one, map_smul, map_one]
      calc (c : ℂ) • (1 : H →L[ℂ] H) = (c : ℂ) • (v * star v) := by rw [hvR]
        _ = v * ((c : ℂ) • (1 : H →L[ℂ] H)) * star v := by
            rw [mul_smul_comm, smul_mul_assoc, mul_one]
    | id =>
      have hid : realToComplexCM'
          (ContinuousMap.restrict PhysProof.ModularTheory.BoundedRecovery.UnitInterval
            (ContinuousMap.id ℝ)) =
          PhysProof.ModularTheory.BoundedRecovery.intervalCoordinate := by ext t; rfl
      rw [hid, S.intervalCalculus_coordinate, Su.intervalCalculus_coordinate, hA]
    | star_id =>
      simp only [star_trivial]
      have hid : realToComplexCM'
          (ContinuousMap.restrict PhysProof.ModularTheory.BoundedRecovery.UnitInterval
            (ContinuousMap.id ℝ)) =
          PhysProof.ModularTheory.BoundedRecovery.intervalCoordinate := by ext t; rfl
      rw [hid, S.intervalCalculus_coordinate, Su.intervalCalculus_coordinate, hA]
    | add g₁ g₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, h₁, h₂, mul_add, add_mul]
    | mul g₁ g₂ h₁ h₂ =>
      rw [map_mul, map_mul, map_mul, h₁, h₂, hconj_mul]
    | frequently g hg =>
      have hmem : g ∈ closure {f : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℝ) |
          S.intervalCalculus (realToComplexCM' f) =
            v * Su.intervalCalculus (realToComplexCM' f) * star v} :=
        mem_closure_of_frequently_of_tendsto hg tendsto_id
      rwa [hcl.closure_eq] at hmem
  have hint (g : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℂ)) :
      S.intervalCalculus g = v * Su.intervalCalculus g * star v := by
    let gre : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℝ) :=
      ⟨fun r => (g r).re, Complex.continuous_re.comp g.continuous⟩
    let gim : C(PhysProof.ModularTheory.BoundedRecovery.UnitInterval, ℝ) :=
      ⟨fun r => (g r).im, Complex.continuous_im.comp g.continuous⟩
    have hsplit : g = realToComplexCM' gre + Complex.I • realToComplexCM' gim := by
      ext r
      change g r = ((g r).re : ℂ) + Complex.I * ((g r).im : ℂ)
      rw [mul_comm, Complex.re_add_im]
    rw [hsplit, map_add, map_smul, map_add, map_smul, hreal gre, hreal gim,
      mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have hD : S.D.calculus f = v * Su.D.calculus f * star v := by
    apply S.ext_of_mul_K
    change S.logCalculusOp f * S.K = (v * Su.D.calculus f * star v) * S.K
    rw [S.logCalculusOp_mul_K]
    have hK : S.K = v * Su.K * star v := by
      rw [← S.intervalCalculus_weight, ← Su.intervalCalculus_weight, hint]
    rw [hK, hconj_mul]
    change S.intervalCalculus (PhysProof.ModularTheory.BoundedRecovery.weightedPullback f) =
      v * (Su.logCalculusOp f * Su.K) * star v
    rw [Su.logCalculusOp_mul_K, hint]
    rfl
  rw [hD, unitaryExcitationRelativeData_D_calculus, hpsi]
  change inner ℂ (v (u S₀.xi)) (v (S₀.D.calculus f ((star v) (v (u S₀.xi))))) = _
  rw [hv_star, hv_inner]

private theorem split_unitary_arakiRelativeEntropy_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S₀ : PhysProof.ModularTheory.BoundedRecovery.StandardModularData H)
    (u v : H →L[ℂ] H)
    (huM : u ∈ S₀.M) (huL : star u * u = 1) (huR : u * star u = 1)
    (hvM' : v ∈ S₀.M.commutant) (hvL : star v * v = 1) (hvR : v * star v = 1)
    (S : RelativeCyclicSeparatingData H)
    (hM : S.M = S₀.M) (hphi : S.phi = S₀.xi) (hpsi : S.psi = v (u S₀.xi)) :
    arakiRelativeEntropy S =
      arakiRelativeEntropy (unitaryExcitationRelativeData S₀ u huM huL huR) := by
  unfold arakiRelativeEntropy
  refine iSup_congr fun M => congrArg ENNReal.ofReal ?_
  unfold arakiApprox
  rw [split_unitary_relative_D_calculus S₀ u v huM huL huR hvM' hvL hvR S hM hphi hpsi,
    unitaryExcitationRelativeData_D_calculus]
  rfl

end RelativeContinuityAndSplit

section RouteCOneParticleCutting

private theorem cutExpFun_norm_le_one (t u : ℝ) : ‖expFun t u‖ ≤ 1 := by
  unfold expFun
  have h : Complex.I * (t : ℂ) * (u : ℂ) = ((t * u : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private theorem cut_norm_unitary_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {u : H →L[ℂ] H} (huL : star u * u = 1) (x : H) : ‖u x‖ = ‖x‖ := by
  have hsq : ‖u x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    change RCLike.re (inner ℂ x ((star u * u) x)) = RCLike.re (inner ℂ x x)
    rw [huL]; rfl
  nlinarith [norm_nonneg (u x), norm_nonneg x]

private theorem cut_generator_toFun_eq_of_group_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {G₁ G₂ : StronglyContUnitaryGroup H} (h : G₁ = G₂) {x : H}
    (hx₁ : x ∈ G₁.generator.domain) (hx₂ : x ∈ G₂.generator.domain) :
    G₁.generator.toFun ⟨x, hx₁⟩ = G₂.generator.toFun ⟨x, hx₂⟩ := by
  subst h; rfl

private theorem cutInner_expVecS (m : ℝ) (hm : 0 < m)
    (u v : OneParticleSpace m hm) :
    inner ℂ (cutExpVecS m hm u) (cutExpVecS m hm v) = Complex.exp (inner ℂ u v) :=
  inner_expVec u v

private theorem cutOneParticle_nontrivial (m : ℝ) (hm : 0 < m) :
    Nontrivial (OneParticleSpace m hm) := by
  obtain ⟨f, hf⟩ := massShellRestriction_nonzero m hm
  exact ⟨⟨massShellRestriction m hm f, 0, hf⟩⟩

private def cutBoostPoinc (σ : ℝ) : PoincareCover := (0, xBoost σ)

private theorem cutBoostPoinc_zero : cutBoostPoinc 0 = 1 := by
  apply Prod.ext
  · rfl
  · exact xBoost_zero

private theorem cutBoostPoinc_mul (σ τ : ℝ) :
    cutBoostPoinc σ * cutBoostPoinc τ = cutBoostPoinc (σ + τ) := by
  apply Prod.ext
  · change (0 : MinkowskiSpace) + lorentzAction (sl2c_to_lorentz (xBoost σ)) 0 = 0
    simp [lorentzAction]
  · exact (xBoost_add σ τ).symm

private def cutOneParticleBoostGroup (m : ℝ) (hm : 0 < m) :
    StronglyContUnitaryGroup (OneParticleSpace m hm) where
  U t :=
    { toClm := (poincareOneParticle m hm (cutBoostPoinc (-2 * Real.pi * t))).toContinuousLinearMap
      inner_preserving := fun x y =>
        (poincareOneParticle m hm (cutBoostPoinc (-2 * Real.pi * t))).inner_map_map x y
      surjective := fun y => by
        refine ⟨poincareOneParticle m hm (cutBoostPoinc (2 * Real.pi * t)) y, ?_⟩
        have hmul : cutBoostPoinc (-2 * Real.pi * t) * cutBoostPoinc (2 * Real.pi * t) = 1 := by
          rw [cutBoostPoinc_mul]
          have h0 : -2 * Real.pi * t + 2 * Real.pi * t = 0 := by ring
          rw [h0, cutBoostPoinc_zero]
        have hm1 := congrArg (fun L : OneParticleSpace m hm →ₗᵢ[ℂ] OneParticleSpace m hm => L y)
          (poincareOneParticle_mul m hm (cutBoostPoinc (-2 * Real.pi * t))
            (cutBoostPoinc (2 * Real.pi * t))).symm
        rw [hmul, poincareOneParticle_one] at hm1
        exact hm1 }
  map_zero := by
    apply UnitaryOp.ext'
    ext x
    change poincareOneParticle m hm (cutBoostPoinc (-2 * Real.pi * 0)) x = x
    rw [mul_zero, cutBoostPoinc_zero, poincareOneParticle_one]
    rfl
  map_add s t := by
    ext x
    have hmul : cutBoostPoinc (-2 * Real.pi * s) * cutBoostPoinc (-2 * Real.pi * t) =
        cutBoostPoinc (-2 * Real.pi * (s + t)) := by
      rw [cutBoostPoinc_mul]
      congr 1
      ring
    have hm1 := congrArg (fun L : OneParticleSpace m hm →ₗᵢ[ℂ] OneParticleSpace m hm => L x)
      (poincareOneParticle_mul m hm (cutBoostPoinc (-2 * Real.pi * s))
        (cutBoostPoinc (-2 * Real.pi * t)))
    rw [hmul] at hm1
    exact hm1
  strong_continuity x :=
    (PhysProof.FockAntiunitary.continuous_poincareOneParticle m hm x).comp
      (continuous_const.prodMk (continuous_xBoost.comp (continuous_const.mul continuous_id)))

private def cutOneParticleBoostPVM (m : ℝ) (hm : 0 < m) : BorelPVM (OneParticleSpace m hm) :=
  letI : Nontrivial (OneParticleSpace m hm) := cutOneParticle_nontrivial m hm
  stoneSpectralPVMB (stonesEquivB.symm (cutOneParticleBoostGroup m hm))

private theorem stoneGroupB_cutOneParticleBoostPVM (m : ℝ) (hm : 0 < m) :
    BorelPVM.stoneGroupB (cutOneParticleBoostPVM m hm) = cutOneParticleBoostGroup m hm := by
  let : Nontrivial (OneParticleSpace m hm) := cutOneParticle_nontrivial m hm
  change stonesEquivB (stonesEquivB.symm (cutOneParticleBoostGroup m hm)) =
    cutOneParticleBoostGroup m hm
  exact stonesEquivB.apply_symm_apply (cutOneParticleBoostGroup m hm)

private theorem cutOneParticleBoostCalculus_unitary (m : ℝ) (hm : 0 < m) (t : ℝ)
    (x : OneParticleSpace m hm) :
    (borelRealSpectralCalculus (cutOneParticleBoostPVM m hm)).unitary t x =
      poincareOneParticle m hm (0, xBoost (-2 * Real.pi * t)) x := by
  rw [borelRealSpectralCalculus_unitary_eq, stoneGroupB_cutOneParticleBoostPVM]
  rfl

private theorem wedgeOneParticleConj_comm_cutBoost (m : ℝ) (hm : 0 < m) (t : ℝ)
    (x : OneParticleSpace m hm) :
    (wedgeOneParticleConj m hm).toFun
        (((BorelPVM.stoneGroupB (cutOneParticleBoostPVM m hm)).U t).toClm x) =
      ((BorelPVM.stoneGroupB (cutOneParticleBoostPVM m hm)).U t).toClm
        ((wedgeOneParticleConj m hm).toFun x) := by
  rw [stoneGroupB_cutOneParticleBoostPVM]
  exact wedgeOneParticleConj_comm_xBoost m hm (-2 * Real.pi * t) x

private def cutWedgeCoreSubmodule (m : ℝ) (hm : 0 < m) :
    Submodule ℝ (OneParticleSpace m hm) where
  carrier := {u | ∃ f : SchwartzSpace4,
    HasCompactSupport (f : Position → ℝ) ∧
    tsupport (f : Position → ℝ) ⊆ WithLp.toLp 2 '' rightRindlerWedge ∧
    u = massShellRestriction m hm f}
  zero_mem' := ⟨0, HasCompactSupport.zero, by simp [tsupport_zero],
    (massShellRestriction_zero m hm).symm⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, hfW, rfl⟩ ⟨g, hg, hgW, rfl⟩
    refine ⟨f + g, hf.add hg, ?_, (massShellRestriction_add m hm f g).symm⟩
    exact (tsupport_add _ _).trans (union_subset hfW hgW)
  smul_mem' := by
    rintro r _ ⟨f, hf, hfW, rfl⟩
    refine ⟨r • f, hf.smul_left, ?_, (massShellRestriction_smul m hm r f).symm⟩
    have hfun : ((r • f : SchwartzSpace4) : Position → ℝ) = (fun _ : Position => r) • (f : Position → ℝ) := rfl
    rw [hfun]
    exact (tsupport_smul_subset_right (fun _ : Position => r) (f : Position → ℝ)).trans hfW

private def cutWedgeSubspace (m : ℝ) (hm : 0 < m) : Submodule ℝ (OneParticleSpace m hm) :=
  (cutWedgeCoreSubmodule m hm).topologicalClosure

private theorem mem_cutWedgeSubspace_halfGraph (m : ℝ) (hm : 0 < m) {u : OneParticleSpace m hm}
    (hu : u ∈ cutWedgeSubspace m hm) :
    (u, (wedgeOneParticleConj m hm).toFun u) ∈
      (borelRealSpectralCalculus (cutOneParticleBoostPVM m hm)).halfGraph := by
  let D := borelRealSpectralCalculus (cutOneParticleBoostPVM m hm)
  let S : Set (OneParticleSpace m hm) :=
    {x | (x, (wedgeOneParticleConj m hm).toFun x) ∈ D.halfGraph}
  have hS_closed : IsClosed S :=
    (PhysProof.ModularTheory.BoundedRecovery.RealSpectralCalculus.halfGraph_isClosed D).preimage
      (continuous_id.prodMk (wedgeOneParticleConj m hm).continuous)
  refine closure_minimal ?_ hS_closed hu
  rintro _ ⟨f, hsupp, hW, rfl⟩
  refine halfGraph_of_weak_strip (cutOneParticleBoostPVM m hm)
    (F := oneParticleWedgeStrip m hm f hsupp hW) ?_ ?_ ?_ ?_
  · intro v
    exact continuousOn_const.inner (continuousOn_oneParticleWedgeStrip m hm f hsupp hW)
  · intro v z hz0 hzpi
    exact ((innerSL ℂ v).hasFDerivAt.comp z
      (differentiableAt_oneParticleWedgeStrip m hm f hsupp hW hz0 hzpi).hasFDerivAt).differentiableAt
  · intro σ
    rw [oneParticleWedgeStrip_real, cutOneParticleBoostCalculus_unitary]
    have harg : -2 * Real.pi * (-σ / (2 * Real.pi)) = σ := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi]
    rw [harg]
  · exact oneParticleWedgeStrip_pi m hm f hsupp hW

private theorem cutWedgeSubspace_boost_invariant (m : ℝ) (hm : 0 < m) (t : ℝ)
    {u : OneParticleSpace m hm} (hu : u ∈ cutWedgeSubspace m hm) :
    (borelRealSpectralCalculus (cutOneParticleBoostPVM m hm)).unitary t u ∈
      cutWedgeSubspace m hm := by
  let σ : ℝ := -2 * Real.pi * t
  let U := (poincareOneParticle m hm (0, xBoost σ)).toContinuousLinearMap
  have heq : (borelRealSpectralCalculus (cutOneParticleBoostPVM m hm)).unitary t u = U u :=
    cutOneParticleBoostCalculus_unitary m hm t u
  rw [heq]
  have hcl : IsClosed {x : OneParticleSpace m hm | U x ∈ (cutWedgeSubspace m hm : Set _)} :=
    (Submodule.isClosed_topologicalClosure _).preimage U.continuous
  refine closure_minimal ?_ hcl hu
  rintro _ ⟨f, hsupp, hW, rfl⟩
  apply Submodule.le_topologicalClosure
  let g : PoincareCover := (0, xBoost σ)
  refine ⟨poincareActTestFn g f, ?_, ?_, ?_⟩
  · have hcont_mul (s : ℝ) :
        Continuous (fun x : MinkowskiSpace => lorentzAction (sl2c_to_lorentz (xBoost s)) x) :=
      (Matrix.mulVecLin (sl2c_to_lorentz (xBoost s)).val).continuous_of_finiteDimensional
    let T : Position ≃ₜ Position :=
      (PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ)).trans
        ((Homeomorph.mk
          { toFun := fun x => lorentzAction (sl2c_to_lorentz (xBoost σ)) x
            invFun := fun x => lorentzAction (sl2c_to_lorentz (xBoost (-σ))) x
            left_inv := fun x => by
              change (sl2c_to_lorentz (xBoost (-σ))).val.mulVec
                ((sl2c_to_lorentz (xBoost σ)).val.mulVec x) = x
              rw [Matrix.mulVec_mulVec, ← RestrictedLorentzGroup.mul_val, ← map_mul,
                ← xBoost_add, neg_add_cancel, xBoost_zero, map_one,
                RestrictedLorentzGroup.one_val, Matrix.one_mulVec]
            right_inv := fun x => by
              change (sl2c_to_lorentz (xBoost σ)).val.mulVec
                ((sl2c_to_lorentz (xBoost (-σ))).val.mulVec x) = x
              rw [Matrix.mulVec_mulVec, ← RestrictedLorentzGroup.mul_val, ← map_mul,
                ← xBoost_add, add_neg_cancel, xBoost_zero, map_one,
                RestrictedLorentzGroup.one_val, Matrix.one_mulVec] }
          (hcont_mul σ) (hcont_mul (-σ))).trans
          (PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ)).symm)
    have hfun : (poincareActTestFn g f : Position → ℝ) = (f : Position → ℝ) ∘ T.symm := by
      funext x
      rw [poincareActTestFn_eq_inverse]
      change f (WithLp.toLp 2 (lorentzAction (sl2c_to_lorentz (xBoost σ))⁻¹ (WithLp.ofLp x - 0))) =
        f (WithLp.toLp 2 (lorentzAction (sl2c_to_lorentz (xBoost (-σ))) (WithLp.ofLp x)))
      rw [sub_zero, ← map_inv, xBoost_inv]
    rw [hfun]
    exact hsupp.comp_homeomorph T.symm
  · intro x hx
    have hact := poincareActOnRegion_xBoost_rightRindlerWedge σ
    have hmem_inv : WithLp.toLp 2 (lorentzAction (sl2c_to_lorentz (xBoost (-σ))) (WithLp.ofLp x)) ∈
        tsupport (f : Position → ℝ) := by
      let Tinv : Position → Position := fun y =>
        WithLp.toLp 2 (lorentzAction (sl2c_to_lorentz (xBoost (-σ))) (WithLp.ofLp y))
      have hTcont : Continuous Tinv :=
        (PiLp.continuous_toLp 2 _).comp
          ((Matrix.mulVecLin (sl2c_to_lorentz (xBoost (-σ))).val).continuous_of_finiteDimensional.comp
            (PiLp.continuous_ofLp 2 _))
      have hfun : (poincareActTestFn g f : Position → ℝ) = (f : Position → ℝ) ∘ Tinv := by
        funext y
        rw [poincareActTestFn_eq_inverse]
        change f (WithLp.toLp 2
            (lorentzAction (sl2c_to_lorentz (xBoost σ))⁻¹ (WithLp.ofLp y - 0))) =
          f (WithLp.toLp 2 (lorentzAction (sl2c_to_lorentz (xBoost (-σ))) (WithLp.ofLp y)))
        rw [sub_zero, ← map_inv, xBoost_inv]
      rw [hfun] at hx
      exact tsupport_comp_subset_preimage _ hTcont hx
    obtain ⟨w, hwW, hweq⟩ := hW hmem_inv
    have hweq' : w = lorentzAction (sl2c_to_lorentz (xBoost (-σ))) (WithLp.ofLp x) :=
      congrArg WithLp.ofLp hweq
    have hxW : WithLp.ofLp x ∈ rightRindlerWedge := by
      have hact_w : lorentzAction (sl2c_to_lorentz (xBoost σ)) w + (0 : MinkowskiSpace) ∈
          rightRindlerWedge := by
        rw [← hact]
        exact ⟨w, hwW, rfl⟩
      have heqw : lorentzAction (sl2c_to_lorentz (xBoost σ)) w + (0 : MinkowskiSpace) =
          WithLp.ofLp x := by
        rw [add_zero, hweq']
        change (sl2c_to_lorentz (xBoost σ)).val.mulVec
          ((sl2c_to_lorentz (xBoost (-σ))).val.mulVec (WithLp.ofLp x)) = WithLp.ofLp x
        rw [Matrix.mulVec_mulVec, ← RestrictedLorentzGroup.mul_val, ← map_mul,
          ← xBoost_add, add_neg_cancel, xBoost_zero, map_one,
          RestrictedLorentzGroup.one_val, Matrix.one_mulVec]
      rwa [heqw] at hact_w
    exact ⟨WithLp.ofLp x, hxW, rfl⟩
  · exact poincareOneParticle_restriction m hm g f

private theorem cutWedgeSubspace_complex_dense (m : ℝ) (hm : 0 < m) :
    Dense {z : OneParticleSpace m hm |
      ∃ a ∈ cutWedgeSubspace m hm, ∃ b ∈ cutWedgeSubspace m hm, z = a + Complex.I • b} := by
  let Z : Submodule ℂ (OneParticleSpace m hm) :=
    { carrier := {z | ∃ a ∈ cutWedgeSubspace m hm, ∃ b ∈ cutWedgeSubspace m hm,
        z = a + Complex.I • b}
      zero_mem' := ⟨0, (cutWedgeSubspace m hm).zero_mem, 0, (cutWedgeSubspace m hm).zero_mem,
        by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ + a₂, (cutWedgeSubspace m hm).add_mem ha₁ ha₂,
          b₁ + b₂, (cutWedgeSubspace m hm).add_mem hb₁ hb₂, ?_⟩
        rw [smul_add]; abel
      smul_mem' := by
        rintro c _ ⟨a, ha, b, hb, rfl⟩
        refine ⟨c.re • a - c.im • b,
          (cutWedgeSubspace m hm).sub_mem ((cutWedgeSubspace m hm).smul_mem c.re ha)
            ((cutWedgeSubspace m hm).smul_mem c.im hb),
          c.re • b + c.im • a,
          (cutWedgeSubspace m hm).add_mem ((cutWedgeSubspace m hm).smul_mem c.re hb)
            ((cutWedgeSubspace m hm).smul_mem c.im ha), ?_⟩
        let xr : ℝ := c.re
        let xi : ℝ := c.im
        have hc : c = (xr : ℂ) + (xi : ℂ) * Complex.I := (Complex.re_add_im c).symm
        have hsmul (r : ℝ) (x : OneParticleSpace m hm) : r • x = (r : ℂ) • x :=
          (algebraMap_smul ℂ r x).symm
        change c • (a + Complex.I • b) = xr • a - xi • b + Complex.I • (xr • b + xi • a)
        rw [hc, add_smul, smul_add, smul_add, hsmul xr a, hsmul xi b, hsmul xr b, hsmul xi a,
          smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        have h1 : (xi : ℂ) * Complex.I * Complex.I = -((xi : ℂ)) := by
          rw [mul_assoc, Complex.I_mul_I, mul_neg_one]
        have h2 : Complex.I * (xr : ℂ) = (xr : ℂ) * Complex.I := mul_comm _ _
        have h3 : Complex.I * (xi : ℂ) = (xi : ℂ) * Complex.I := mul_comm _ _
        rw [h1, h2, h3, neg_smul, sub_eq_add_neg]
        abel }
  change Dense (Z : Set (OneParticleSpace m hm))
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    ← Submodule.orthogonal_orthogonal_eq_closure]
  suffices hbot : Zᗮ = ⊥ by rw [hbot, Submodule.bot_orthogonal_eq_top]
  rw [eq_bot_iff]
  intro v hv
  have hv_orth (u : OneParticleSpace m hm) (hu : u ∈ cutWedgeSubspace m hm) : inner ℂ u v = 0 := by
    have hmem : u ∈ Z := ⟨u, hu, 0, (cutWedgeSubspace m hm).zero_mem, by simp⟩
    exact (Submodule.mem_orthogonal Z v).mp hv u hmem
  let V : Submodule ℂ (ScalarFockSpace m hm) :=
    (Submodule.span ℂ {Ψ : ScalarFockSpace m hm |
      ∃ u ∈ cutWedgeSubspace m hm, Ψ = cutExpVecS m hm (Complex.I • u)}).topologicalClosure
  let Φ : ScalarFockSpace m hm := cutExpVecS m hm v - cutVacS m hm
  have hΦ_orth : Φ ∈ Vᗮ := by
    rw [Submodule.mem_orthogonal]
    intro Ψ hΨ
    have hcl : IsClosed {x : ScalarFockSpace m hm | inner ℂ x Φ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    refine closure_minimal ?_ hcl hΨ
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u, hu, rfl⟩ := hy
      change inner ℂ (cutExpVecS m hm (Complex.I • u)) (cutExpVecS m hm v - cutVacS m hm) = 0
      rw [← cutExpVecS_zero m hm, inner_sub_right, cutInner_expVecS, cutInner_expVecS,
        inner_smul_left, hv_orth u hu, mul_zero, inner_zero_right, sub_self]
    | zero => exact inner_zero_left _
    | add a b _ _ iha ihb =>
      change inner ℂ (a + b) Φ = 0
      rw [inner_add_left, iha, ihb, add_zero]
    | smul c a _ ih =>
      change inner ℂ (c • a) Φ = 0
      rw [inner_smul_left, ih, mul_zero]
  let x₀ : MinkowskiSpace := ![0, 2, 0, 0]
  let B : Set MinkowskiSpace := Metric.ball x₀ (1 / 2)
  have hBopen : IsOpen B := Metric.isOpen_ball
  have hBne : B.Nonempty := ⟨x₀, Metric.mem_ball_self (by norm_num)⟩
  have hBsub : Metric.closedBall x₀ (1 / 2) ⊆ rightRindlerWedge := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have h0 : |y 0| ≤ 1 / 2 := by
      have h := (norm_le_pi_norm (y - x₀) 0).trans hy
      simpa [x₀, Real.norm_eq_abs] using h
    have h1 : |y 1 - 2| ≤ 1 / 2 := by
      have h := (norm_le_pi_norm (y - x₀) 1).trans hy
      simpa [x₀, Real.norm_eq_abs] using h
    change |y 0| < y 1
    linarith [(abs_le.mp h1).1]
  have hgen_inv (f : SchwartzSpace4)
      (hf : Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' B) (t : ℝ) :
      ∀ Ψ ∈ V, cutSegalWeyl m hm (massShellRestriction m hm f) t Ψ ∈ V := by
    have hts_sub : tsupport (f : Position → ℝ) ⊆
        WithLp.ofLp ⁻¹' (Metric.closedBall x₀ (1 / 2)) :=
      closure_minimal (hf.trans (Set.preimage_mono Metric.ball_subset_closedBall))
        (Metric.isClosed_closedBall.preimage (PiLp.continuous_ofLp 2 (fun _ : Fin 4 => ℝ)))
    have hcomp_cb : IsCompact (WithLp.ofLp ⁻¹' (Metric.closedBall x₀ (1 / 2)) : Set Position) := by
      have heq : (WithLp.ofLp ⁻¹' (Metric.closedBall x₀ (1 / 2)) : Set Position) =
          WithLp.toLp 2 '' Metric.closedBall x₀ (1 / 2) := by
        ext p
        constructor
        · intro hp; exact ⟨WithLp.ofLp p, hp, rfl⟩
        · rintro ⟨q, hq, rfl⟩; exact hq
      rw [heq]
      exact (isCompact_closedBall x₀ (1 / 2)).image (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ))
    have hsupp : HasCompactSupport (f : Position → ℝ) :=
      HasCompactSupport.of_support_subset_isCompact hcomp_cb ((subset_tsupport _).trans hts_sub)
    have hW : tsupport (f : Position → ℝ) ⊆ WithLp.toLp 2 '' rightRindlerWedge := fun p hp =>
      ⟨WithLp.ofLp p, hBsub (hts_sub hp), rfl⟩
    have huf_mem : massShellRestriction m hm f ∈ cutWedgeSubspace m hm :=
      Submodule.le_topologicalClosure _ ⟨f, hsupp, hW, rfl⟩
    intro Ψ hΨ
    have hcl : IsClosed {x : ScalarFockSpace m hm |
        cutSegalWeyl m hm (massShellRestriction m hm f) t x ∈ (V : Set _)} :=
      (Submodule.isClosed_topologicalClosure _).preimage
        (cutSegalWeyl m hm (massShellRestriction m hm f) t).continuous
    refine closure_minimal ?_ hcl hΨ
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u, hu, rfl⟩ := hy
      change cutSegalWeyl m hm (massShellRestriction m hm f) t
        (cutExpVecS m hm (Complex.I • u)) ∈ V
      rw [cutSegalWeyl_expVecS]
      refine V.smul_mem _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ?_))
      refine ⟨u + t • massShellRestriction m hm f,
        (cutWedgeSubspace m hm).add_mem hu ((cutWedgeSubspace m hm).smul_mem t huf_mem), ?_⟩
      congr 1
      rw [smul_add]
      congr 1
      rw [← algebraMap_smul ℂ t (massShellRestriction m hm f), Complex.coe_algebraMap, smul_smul]
    | zero =>
      change cutSegalWeyl m hm (massShellRestriction m hm f) t 0 ∈ V
      rw [map_zero]; exact V.zero_mem
    | add a b _ _ iha ihb =>
      change cutSegalWeyl m hm (massShellRestriction m hm f) t (a + b) ∈ V
      rw [map_add]; exact V.add_mem iha ihb
    | smul c a _ ih =>
      change cutSegalWeyl m hm (massShellRestriction m hm f) t (c • a) ∈ V
      rw [map_smul]; exact V.smul_mem c ih
  let InvV : StarSubalgebra ℂ (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) :=
    { carrier := {A | (∀ Ψ ∈ V, A Ψ ∈ V) ∧ (∀ Ψ ∈ V, (star A) Ψ ∈ V)}
      mul_mem' := fun {a b} ha hb => ⟨fun Ψ hΨ => ha.1 _ (hb.1 Ψ hΨ),
        fun Ψ hΨ => by rw [star_mul]; exact hb.2 _ (ha.2 Ψ hΨ)⟩
      one_mem' := ⟨fun Ψ hΨ => hΨ, fun Ψ hΨ => by rw [star_one]; exact hΨ⟩
      add_mem' := fun {a b} ha hb => ⟨fun Ψ hΨ => V.add_mem (ha.1 Ψ hΨ) (hb.1 Ψ hΨ),
        fun Ψ hΨ => by rw [star_add]; exact V.add_mem (ha.2 Ψ hΨ) (hb.2 Ψ hΨ)⟩
      zero_mem' := ⟨fun _ _ => V.zero_mem, fun _ _ => by rw [star_zero]; exact V.zero_mem⟩
      algebraMap_mem' := fun c =>
        ⟨fun Ψ hΨ => by rw [Algebra.algebraMap_eq_smul_one]; exact V.smul_mem c hΨ,
         fun Ψ hΨ => by
           rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one]
           exact V.smul_mem _ hΨ⟩
      star_mem' := fun {a} ha => ⟨ha.2, by simpa only [star_star] using ha.1⟩ }
  have hInvV_closed : IsClosed (InvV : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) := by
    have h1 : IsClosed {A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm | ∀ Ψ ∈ V, A Ψ ∈ V} := by
      have heq : {A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm | ∀ Ψ ∈ V, A Ψ ∈ V} =
          ⋂ Ψ ∈ (V : Set _), {A | A Ψ ∈ (V : Set _)} := by ext A; simp
      rw [heq]
      exact isClosed_biInter fun Ψ _ => (Submodule.isClosed_topologicalClosure _).preimage
        (ContinuousLinearMap.apply ℂ (ScalarFockSpace m hm) Ψ).continuous
    have h2 : IsClosed {A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm |
        ∀ Ψ ∈ V, (star A) Ψ ∈ V} := h1.preimage continuous_star
    exact h1.inter h2
  have hB_le : regionAlgebra m hm B ≤ InvV := by
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_) hInvV_closed
    rintro _ ⟨_, ⟨f, hf, rfl⟩, t, rfl⟩
    refine ⟨hgen_inv f hf t, ?_⟩
    change ∀ Ψ ∈ V, (star (cutSegalWeyl m hm (massShellRestriction m hm f) t)) Ψ ∈ V
    rw [cutSegalWeyl_star]
    exact hgen_inv f hf (-t)
  have hvac_V : cutVacS m hm ∈ V := by
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
    exact ⟨0, (cutWedgeSubspace m hm).zero_mem, by rw [smul_zero, cutExpVecS_zero]⟩
  have horb_V : Set.range (VacuumAlgebraCyclicity.evaluation (regionAlgebra m hm B)
      (vacuum (OneParticleSpace m hm))) ⊆ (V : Set (ScalarFockSpace m hm)) := by
    rintro _ ⟨a, rfl⟩
    exact (hB_le a.property).1 (cutVacS m hm) hvac_V
  have hV_top : V = ⊤ := by
    rw [eq_top_iff]
    intro Ψ _
    have hcl := closure_minimal horb_V (Submodule.isClosed_topologicalClosure _)
    rw [(PhysProof.FreeScalarJointAnalyticity.local_reeh_schlieder (m := m) (hm := hm)
      hBopen hBne).closure_eq] at hcl
    exact hcl (Set.mem_univ Ψ)
  have hΦ0 : Φ = 0 := by
    have hmem : Φ ∈ (⊤ : Submodule ℂ (ScalarFockSpace m hm))ᗮ := hV_top ▸ hΦ_orth
    exact (Submodule.mem_orthogonal _ _).mp hmem Φ trivial |> inner_self_eq_zero.mp
  have hexp_eq : cutExpVecS m hm v = cutVacS m hm := sub_eq_zero.mp hΦ0
  have hnorm_eq : Real.exp (‖v‖ ^ 2) = 1 := by
    have h1 := congrArg (fun Ψ : ScalarFockSpace m hm => (inner ℂ Ψ Ψ).re) hexp_eq
    have hv_in : inner ℂ v v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      simp
    rw [← cutExpVecS_zero m hm, cutInner_expVecS, cutInner_expVecS, hv_in,
      inner_zero_left, Complex.exp_zero, Complex.one_re,
      ← Complex.ofReal_exp, Complex.ofReal_re] at h1
    exact h1
  have hv_sq : ‖v‖ ^ 2 = 0 := Real.exp_injective (hnorm_eq.trans Real.exp_zero.symm)
  change v = 0
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hv_sq)

private theorem mem_cutWedgeSubspace_iff_halfGraph (m : ℝ) (hm : 0 < m)
    (u : OneParticleSpace m hm) :
    u ∈ cutWedgeSubspace m hm ↔
      (u, (wedgeOneParticleConj m hm).toFun u) ∈
        (borelRealSpectralCalculus (cutOneParticleBoostPVM m hm)).halfGraph := by
  let : Nontrivial (OneParticleSpace m hm) := cutOneParticle_nontrivial m hm
  exact ⟨mem_cutWedgeSubspace_halfGraph m hm,
    longo_borchers_standard_subspace_eq (cutOneParticleBoostPVM m hm)
      (wedgeOneParticleConj m hm) (wedgeOneParticleConj_comm_cutBoost m hm)
      (cutWedgeSubspace m hm) (Submodule.isClosed_topologicalClosure _)
      (fun x hx => mem_cutWedgeSubspace_halfGraph m hm hx)
      (fun t x hx => cutWedgeSubspace_boost_invariant m hm t hx)
      (cutWedgeSubspace_complex_dense m hm) u⟩

private theorem cutWedgeSubspace_commutant_inner_im_zero (m : ℝ) (hm : 0 < m)
    {x z : OneParticleSpace m hm} (hx : x ∈ cutWedgeSubspace m hm)
    (hz : z ∈ cutWedgeSubspace m hm) :
    (inner ℂ ((wedgeOneParticleConj m hm).toFun z) x).im = 0 := by
  let : Nontrivial (OneParticleSpace m hm) := cutOneParticle_nontrivial m hm
  let E := cutOneParticleBoostPVM m hm
  let D := borelRealSpectralCalculus E
  let J := wedgeOneParticleConj m hm
  have hcomm := wedgeOneParticleConj_comm_cutBoost m hm
  have hhg_x := mem_cutWedgeSubspace_halfGraph m hm hx
  have hhg_z := mem_cutWedgeSubspace_halfGraph m hm hz
  have hreal_n (n : ℕ) :
      inner ℂ ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm (J.toFun z))
          ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm x) =
        starRingEnd ℂ (inner ℂ ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm (J.toFun z))
          ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm x)) := by
    let P := (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
    have hPsa (a b : OneParticleSpace m hm) : inner ℂ (P a) b = inner ℂ a (P b) :=
      (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).self_adjoint a b
    have hPid (a : OneParticleSpace m hm) : P (P a) = P a :=
      congrArg (fun T : OneParticleSpace m hm →L[ℂ] OneParticleSpace m hm => T a)
        (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).idempotent
    have hHsa : IsSelfAdjoint
        (D.calculus (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff n)) := by
      change IsSelfAdjoint (BorelPVM.offDiagOpB E
        (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff n)
        (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff n).continuous.measurable
        (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff n).norm_coe_le_norm)
      refine BorelPVM.offDiagOpB_isSelfAdjoint E _ _ _ fun r => ?_
      change starRingEnd ℂ ((Real.exp (min (n : ℝ) r / 2) : ℝ) : ℂ) = _
      exact Complex.conj_ofReal _
    have hHinner (a b : OneParticleSpace m hm) :
        inner ℂ (D.calculus (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff n) a) b =
          inner ℂ a
            (D.calculus (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff n) b) := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        hHsa.star_eq]
    have hcommP (a : OneParticleSpace m hm) :
        P (D.calculus (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff n) a) =
          D.calculus (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff n) (P a) := by
      let hen := PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff n
      change (P.comp (BorelPVM.offDiagOpB E hen hen.continuous.measurable hen.norm_coe_le_norm)) a =
        ((BorelPVM.offDiagOpB E hen hen.continuous.measurable hen.norm_coe_le_norm).comp P) a
      exact congrArg (fun T : OneParticleSpace m hm →L[ℂ] OneParticleSpace m hm => T a)
        (BorelPVM.offDiagOpB_commutes_proj E hen hen.continuous.measurable hen.norm_coe_le_norm
          (measurableSet_Icc (a := -(n : ℝ)) (b := (n : ℝ))))
    calc inner ℂ (P (J.toFun z)) (P x)
        = inner ℂ (P (D.calculus
            (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff n) z)) (P x) := by
            rw [halfGraph_proj_Icc_eq E hhg_z n]
      _ = inner ℂ (D.calculus
            (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff n) (P z)) (P x) := by
            rw [hcommP]
      _ = inner ℂ (P z) (D.calculus
            (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff n) (P x)) := hHinner _ _
      _ = inner ℂ (P z) (P (D.calculus
            (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff n) x)) := by
            rw [hcommP]
      _ = inner ℂ (P z) (P (J.toFun x)) := by rw [← halfGraph_proj_Icc_eq E hhg_x n]
      _ = inner ℂ (J.toFun (P (J.toFun x))) (J.toFun (P z)) :=
            (J.antiunitary (P (J.toFun x)) (P z)).symm
      _ = inner ℂ (P x) (P (J.toFun z)) := by
            rw [borel_antiunitary_proj_Icc E J hcomm n, J.involution,
              borel_antiunitary_proj_Icc E J hcomm n]
      _ = starRingEnd ℂ (inner ℂ (P (J.toFun z)) (P x)) := (inner_conj_symm _ _).symm
  have hproj_t (y : OneParticleSpace m hm) :
      Tendsto (fun n : ℕ => (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm y)
        atTop (𝓝 y) := by
    have h := BorelPVM.offDiagOpB_tendsto_strong E
      (g := fun n u => (Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) u)
      (G := fun _ => (1 : ℂ)) (C := 1)
      (fun n => measurable_const.indicator measurableSet_Icc)
      (fun n u => by
        by_cases hu : u ∈ Icc (-(n : ℝ)) n
        · simp [indicator_of_mem hu]
        · simp [indicator_of_notMem hu])
      measurable_const (fun _ => by simp)
      (fun u => by
        obtain ⟨N, hN⟩ := exists_nat_ge |u|
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        have hu : u ∈ Icc (-(n : ℝ)) n := abs_le.mp (hN.trans (Nat.cast_le.mpr hn))
        exact (indicator_of_mem hu (fun _ => (1 : ℂ))).symm) y
    rw [BorelPVM.offDiagOpB_one, _root_.one_apply_eq_self] at h
    refine h.congr fun n => ?_
    exact congrArg (fun T : OneParticleSpace m hm →L[ℂ] OneParticleSpace m hm => T y)
      (BorelPVM.offDiagOpB_indicator E measurableSet_Icc (C := 1) _ _)
  have ht1 : Tendsto (fun n : ℕ =>
      inner ℂ ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm (J.toFun z))
        ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm x))
      atTop (𝓝 (inner ℂ (J.toFun z) x)) := (hproj_t (J.toFun z)).inner (hproj_t x)
  have ht2 : Tendsto (fun n : ℕ =>
      starRingEnd ℂ (inner ℂ ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm (J.toFun z))
        ((E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm x)))
      atTop (𝓝 (starRingEnd ℂ (inner ℂ (J.toFun z) x))) :=
    (Complex.continuous_conj.tendsto _).comp ht1
  have hconj : inner ℂ (J.toFun z) x = starRingEnd ℂ (inner ℂ (J.toFun z) x) :=
    tendsto_nhds_unique ht1 (ht2.congr fun n => (hreal_n n).symm)
  have him := congrArg Complex.im hconj
  rw [Complex.conj_im] at him
  linarith

private theorem cutSegalWeyl_continuous_apply (m : ℝ) (hm : 0 < m)
    (Ψ : ScalarFockSpace m hm) :
    Continuous (fun u : OneParticleSpace m hm => cutSegalWeyl m hm u 1 Ψ) := by
  have hspan (Φ : ScalarFockSpace m hm)
      (hΦ : Φ ∈ Submodule.span ℂ (Set.range (cutExpVecS m hm))) :
      Continuous (fun u : OneParticleSpace m hm => cutSegalWeyl m hm u 1 Φ) := by
    induction hΦ using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      have hfun : (fun u : OneParticleSpace m hm => cutSegalWeyl m hm u 1 (cutExpVecS m hm w)) =
          fun u => Complex.exp ((-(1 ^ 2 / 2 * ‖u‖ ^ 2) : ℝ) +
            Complex.I * (1 : ℂ) * inner ℂ u w) •
            cutExpVecS m hm (w + (Complex.I * (1 : ℂ)) • u) :=
        funext fun u => cutSegalWeyl_expVecS m hm u w 1
      rw [hfun]
      have hphase : Continuous (fun u : OneParticleSpace m hm =>
          Complex.exp ((-(1 ^ 2 / 2 * ‖u‖ ^ 2) : ℝ) + Complex.I * (1 : ℂ) * inner ℂ u w)) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            (continuous_const.mul (continuous_norm.pow 2)).neg).add
            (continuous_const.mul (continuous_id.inner continuous_const)))
      have hexp : Continuous (fun u : OneParticleSpace m hm =>
          cutExpVecS m hm (w + (Complex.I * (1 : ℂ)) • u)) :=
        (continuous_expVec (h := OneParticleSpace m hm)).comp
          (continuous_const.add (continuous_id.const_smul (Complex.I * (1 : ℂ))))
      exact hphase.smul hexp
    | zero =>
      simp_rw [map_zero]
      exact continuous_const
    | add a b _ _ iha ihb =>
      simp_rw [map_add]
      exact iha.add ihb
    | smul c a _ ih =>
      simp_rw [map_smul]
      exact ih.const_smul c
  rw [Metric.continuous_iff]
  intro u₀ ε hε
  obtain ⟨Φ, hΦ, hdist⟩ := Metric.mem_closure_iff.mp
    ((dense_span_expVec_oneParticle m hm) Ψ) (ε / 3) (by positivity)
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuous_iff.mp (hspan Φ hΦ) u₀ (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun u hu => ?_⟩
  rw [dist_eq_norm] at hdist
  have h1 : dist (cutSegalWeyl m hm u 1 Ψ) (cutSegalWeyl m hm u 1 Φ) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub, cutSegalWeyl_norm]
    exact hdist
  have h2 : dist (cutSegalWeyl m hm u 1 Φ) (cutSegalWeyl m hm u₀ 1 Φ) < ε / 3 :=
    hδ_spec u hu
  have h3 : dist (cutSegalWeyl m hm u₀ 1 Φ) (cutSegalWeyl m hm u₀ 1 Ψ) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub, cutSegalWeyl_norm, norm_sub_rev]
    exact hdist
  have htri := dist_triangle4 (cutSegalWeyl m hm u 1 Ψ) (cutSegalWeyl m hm u 1 Φ)
    (cutSegalWeyl m hm u₀ 1 Φ) (cutSegalWeyl m hm u₀ 1 Ψ)
  linarith

private theorem cutSegalWeyl_mem_wedgeVN_of_mem (m : ℝ) (hm : 0 < m)
    {v : OneParticleSpace m hm} (hv : v ∈ cutWedgeSubspace m hm) :
    cutSegalWeyl m hm v 1 ∈ wedgeVN m hm := by
  have hcl : IsClosed {u : OneParticleSpace m hm | cutSegalWeyl m hm u 1 ∈ wedgeVN m hm} := by
    have heq : {u : OneParticleSpace m hm | cutSegalWeyl m hm u 1 ∈ wedgeVN m hm} =
        ⋂ (B : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
          (_ : B ∈ Set.centralizer (regionAlgebra m hm rightRindlerWedge : Set _)),
          ⋂ (Ψ : ScalarFockSpace m hm),
            {u | B (cutSegalWeyl m hm u 1 Ψ) = cutSegalWeyl m hm u 1 (B Ψ)} := by
      ext u
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro hu B hB Ψ
        exact congrArg (fun T : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm => T Ψ) (hu B hB)
      · intro h B hB
        ext Ψ
        exact h B hB Ψ
    rw [heq]
    exact isClosed_biInter fun B _ => isClosed_iInter fun Ψ =>
      isClosed_eq (B.continuous.comp (cutSegalWeyl_continuous_apply m hm Ψ))
        (cutSegalWeyl_continuous_apply m hm (B Ψ))
  refine closure_minimal ?_ hcl hv
  rintro _ ⟨f, _, hfW, rfl⟩
  have hsuppW : Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge := by
    intro x hx
    obtain ⟨w, hwW, hweq⟩ := hfW (subset_tsupport _ hx)
    have : WithLp.ofLp x = w := (congrArg WithLp.ofLp hweq).symm
    rwa [Set.mem_preimage, this]
  exact wedgeWeylUnitary_mem_wedgeVN m hm f hsuppW

private theorem cutSegalWeyl_mem_wedgeVN_commutant_of_mem (m : ℝ) (hm : 0 < m)
    {z : OneParticleSpace m hm} (hz : z ∈ cutWedgeSubspace m hm) :
    cutSegalWeyl m hm ((wedgeOneParticleConj m hm).toFun z) 1 ∈ (wedgeVN m hm).commutant := by
  have hconj : cutSegalWeyl m hm ((wedgeOneParticleConj m hm).toFun z) 1 =
      antiunitaryConj (wedgeFockConj m hm) (star (cutSegalWeyl m hm z 1)) := by
    ext Ψ
    rw [antiunitaryConj_apply, cutSegalWeyl_star]
    change ((segalUnitaryGroup ((wedgeOneParticleConj m hm).toFun z)).U 1).toClm Ψ =
      FockAntiunitary.lift (OneParticleSpace m hm) (wedgeOneParticleConj m hm)
        (((segalUnitaryGroup z).U (-1)).toClm
          (FockAntiunitary.lift (OneParticleSpace m hm) (wedgeOneParticleConj m hm) Ψ))
    rw [lift_segalUnitaryGroup, neg_neg]
    exact congrArg (((segalUnitaryGroup ((wedgeOneParticleConj m hm).toFun z)).U 1).toClm)
      ((wedgeFockConj m hm).involution Ψ).symm
  rw [hconj]
  have h1 := PhysProof.Analysis.ModularTheory.FiniteGNSBridge.jConjugate_image_eq_commutant
    (wedgeStandardModularData m hm)
  have h2 : (wedgeStandardModularData m hm).jConjugate = antiunitaryConj (wedgeFockConj m hm) := by
    funext a; ext x; rfl
  rw [h2] at h1
  have hmem : antiunitaryConj (wedgeFockConj m hm) (star (cutSegalWeyl m hm z 1)) ∈
      antiunitaryConj (wedgeFockConj m hm) '' ((wedgeStandardModularData m hm).M : Set _) :=
    ⟨star (cutSegalWeyl m hm z 1),
      StarMemClass.star_mem (cutSegalWeyl_mem_wedgeVN_of_mem m hm hz), rfl⟩
  rw [h1] at hmem
  exact hmem

private theorem cutSegalWeyl_add_of_im_zero (m : ℝ) (hm : 0 < m)
    {u v : OneParticleSpace m hm} (huv : (inner ℂ u v).im = 0) :
    cutSegalWeyl m hm (u + v) 1 = cutSegalWeyl m hm u 1 * cutSegalWeyl m hm v 1 := by
  apply clm_ext_expVec_oneParticle m hm
  intro w
  change cutSegalWeyl m hm (u + v) 1 (cutExpVecS m hm w) =
    cutSegalWeyl m hm u 1 (cutSegalWeyl m hm v 1 (cutExpVecS m hm w))
  rw [cutSegalWeyl_expVecS, cutSegalWeyl_expVecS, map_smul, cutSegalWeyl_expVecS, smul_smul,
    ← Complex.exp_add]
  have hvec : w + (Complex.I * ((1 : ℝ) : ℂ)) • (u + v) =
      w + (Complex.I * ((1 : ℝ) : ℂ)) • v + (Complex.I * ((1 : ℝ) : ℂ)) • u := by
    rw [smul_add]; abel
  rw [hvec]
  congr 1
  congr 1
  have hnorm : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * (inner ℂ u v).re + ‖v‖ ^ 2 := by
    simpa only [RCLike.re_to_complex] using norm_add_sq (𝕜 := ℂ) u v
  have hinner_real : inner ℂ u v = ((inner ℂ u v).re : ℂ) :=
    Complex.ext rfl (by simpa only [Complex.ofReal_im] using huv)
  rw [inner_add_left, inner_add_right, inner_smul_right, hnorm, hinner_real]
  simp only [one_pow, one_div, Complex.ofReal_one, mul_one, mul_add, Complex.ofReal_neg,
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.ofReal_add,
    Complex.ofReal_pow, Complex.ofReal_re]
  have hIi : Complex.I * (Complex.I * ((inner ℂ u v).re : ℂ)) = -((inner ℂ u v).re : ℂ) := by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  rw [hIi]
  ring

private theorem cut_antiunitary_offDiagOpB (m : ℝ) (hm : 0 < m)
    (g : ℝ → ℂ) (hg : Measurable g) {C : ℝ} (hC : ∀ r, ‖g r‖ ≤ C)
    (x : OneParticleSpace m hm) :
    (wedgeOneParticleConj m hm).toFun
        (BorelPVM.offDiagOpB (cutOneParticleBoostPVM m hm) g hg hC x) =
      BorelPVM.offDiagOpB (cutOneParticleBoostPVM m hm) (fun r => starRingEnd ℂ (g (-r)))
        (Complex.continuous_conj.measurable.comp (hg.comp measurable_neg))
        (C := C) (fun r => by rw [Complex.norm_conj]; exact hC (-r))
        ((wedgeOneParticleConj m hm).toFun x) := by
  let : Nontrivial (OneParticleSpace m hm) := cutOneParticle_nontrivial m hm
  let E := cutOneParticleBoostPVM m hm
  let Θ := wedgeOneParticleConj m hm
  have hflip : Θ.conjBorelPVM (flipBorelPVM E) = E :=
    borel_antiunitary_flip E Θ (wedgeOneParticleConj_comm_cutBoost m hm)
  apply ext_inner_left ℂ
  intro w
  have hL : inner ℂ w (Θ.toFun (BorelPVM.offDiagOpB E g hg hC x)) =
      starRingEnd ℂ (inner ℂ (Θ.toFun w) (BorelPVM.offDiagOpB E g hg hC x)) := by
    have h := Θ.antiunitary (Θ.toFun w) (BorelPVM.offDiagOpB E g hg hC x)
    rw [Θ.involution] at h
    rw [h, inner_conj_symm]
  rw [hL, BorelPVM.offDiagOpB_inner, BorelPVM.offDiagOpB_inner]
  have hmeas_conj : Measurable (fun r => starRingEnd ℂ (g r)) :=
    Complex.continuous_conj.measurable.comp hg
  have hmeas_flip : Measurable (fun r => starRingEnd ℂ (g (-r))) :=
    Complex.continuous_conj.measurable.comp (hg.comp measurable_neg)
  have hsc (y : OneParticleSpace m hm) :
      starRingEnd ℂ (∫ r : ℝ, g r ∂(BorelPVM.scalarPVMMeasureB E y)) =
        ∫ r : ℝ, starRingEnd ℂ (g (-r)) ∂(BorelPVM.scalarPVMMeasureB E (Θ.toFun y)) := by
    have hmeas_eq : BorelPVM.scalarPVMMeasureB E y =
        Measure.map Neg.neg (BorelPVM.scalarPVMMeasureB E (Θ.toFun y)) := by
      have h0 : BorelPVM.scalarPVMMeasureB (Θ.conjBorelPVM (flipBorelPVM E)) y =
          BorelPVM.scalarPVMMeasureB E y := by rw [hflip]
      rw [← h0]
      ext S hS
      rw [BorelPVM.scalarPVMMeasureB_apply _ y S hS, Measure.map_apply measurable_neg hS,
        BorelPVM.scalarPVMMeasureB_apply E (Θ.toFun y) (Neg.neg ⁻¹' S) (measurable_neg hS)]
      change ENNReal.ofReal (‖Θ.toFun (((flipBorelPVM E).proj S hS).toClm (Θ.toFun y))‖ *
          ‖Θ.toFun (((flipBorelPVM E).proj S hS).toClm (Θ.toFun y))‖) = _
      rw [Θ.norm_map]
      rfl
    have h1 : starRingEnd ℂ (∫ r : ℝ, g r ∂(BorelPVM.scalarPVMMeasureB E y)) =
        ∫ r : ℝ, starRingEnd ℂ (g r) ∂(BorelPVM.scalarPVMMeasureB E y) :=
      (integral_conj (μ := BorelPVM.scalarPVMMeasureB E y) (f := g)).symm
    rw [h1, hmeas_eq, integral_map measurable_neg.aemeasurable hmeas_conj.aestronglyMeasurable]
  unfold BorelPVM.offDiagIntegralB
  rw [map_div₀, map_add, map_sub, map_mul, map_sub, Complex.conj_I,
    show (starRingEnd ℂ) (4 : ℂ) = 4 from map_ofNat _ 4,
    hsc, hsc, hsc, hsc]
  have hadd : Θ.toFun (Θ.toFun w + x) = w + Θ.toFun x := by
    rw [Θ.map_add, Θ.involution]
  have hsub : Θ.toFun (Θ.toFun w - x) = w - Θ.toFun x := by
    rw [Θ.map_sub, Θ.involution]
  have hsubI : Θ.toFun (Θ.toFun w - Complex.I • x) = w + Complex.I • Θ.toFun x := by
    rw [Θ.map_sub, Θ.map_smulc, Θ.involution, Complex.conj_I, neg_smul, sub_neg_eq_add]
  have haddI : Θ.toFun (Θ.toFun w + Complex.I • x) = w - Complex.I • Θ.toFun x := by
    rw [Θ.map_add, Θ.map_smulc, Θ.involution, Complex.conj_I, neg_smul, sub_eq_add_neg]
  rw [hadd, hsub, hsubI, haddI]
  ring

private theorem cut_antiunitary_proj_symm (m : ℝ) (hm : 0 < m)
    {S : Set ℝ} (hS : MeasurableSet S) (hSymm : Neg.neg ⁻¹' S = S)
    (x : OneParticleSpace m hm) :
    (wedgeOneParticleConj m hm).toFun (((cutOneParticleBoostPVM m hm).proj S hS).toClm x) =
      ((cutOneParticleBoostPVM m hm).proj S hS).toClm ((wedgeOneParticleConj m hm).toFun x) := by
  let E := cutOneParticleBoostPVM m hm
  have hind := BorelPVM.offDiagOpB_indicator E hS (C := 1) (measurable_const.indicator hS)
    (fun r => by by_cases hr : r ∈ S <;> simp [indicator_of_mem, indicator_of_notMem, hr])
  have h1 := cut_antiunitary_offDiagOpB m hm (S.indicator (fun _ => (1 : ℂ)))
    (measurable_const.indicator hS)
    (C := 1) (fun r => by
      by_cases hr : r ∈ S
      · simp [indicator_of_mem hr]
      · simp [indicator_of_notMem hr]) x
  rw [hind] at h1
  rw [h1]
  have hfun : (fun r : ℝ => starRingEnd ℂ (S.indicator (fun _ => (1 : ℂ)) (-r))) =
      S.indicator (fun _ => (1 : ℂ)) := by
    funext r
    have hiff : -r ∈ S ↔ r ∈ S := by
      change r ∈ Neg.neg ⁻¹' S ↔ r ∈ S
      rw [hSymm]
    by_cases hr : r ∈ S
    · rw [indicator_of_mem (hiff.mpr hr), indicator_of_mem hr, map_one]
    · rw [indicator_of_notMem (mt hiff.mp hr), indicator_of_notMem hr, map_zero]
  rw [BorelPVM.offDiagOpB_congr E hfun _ _ (measurable_const.indicator hS)
    (C₂ := 1) (fun r => by
      by_cases hr : r ∈ S
      · simp [indicator_of_mem hr]
      · simp [indicator_of_notMem hr]), hind]

private theorem cutOneParticle_eq_zero_of_xBoost_fixed (m : ℝ) (hm : 0 < m)
    (u : OneParticleSpace m hm)
    (hfix : ∀ σ : ℝ, poincareOneParticle m hm (0, xBoost σ) u = u) :
    u = 0 := by
  let μ := massShellMeasure m hm
  let D : ℤ → Set Momentum := fun k =>
    {p : Momentum | Real.exp (k : ℝ) ≤ onShellEnergy m hm p + p 0 ∧
      onShellEnergy m hm p + p 0 < Real.exp ((k : ℝ) + 1)}
  have hcont_sum : Continuous (fun p : Momentum => onShellEnergy m hm p + p 0) :=
    (onShellEnergy_contDiff m hm).continuous.add (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)
  have hD_meas (k : ℤ) : MeasurableSet (D k) :=
    (measurableSet_le measurable_const hcont_sum.measurable).inter
      (measurableSet_lt hcont_sum.measurable measurable_const)
  have hsum_pos (p : Momentum) : 0 < onShellEnergy m hm p + p 0 := by
    have hp0 : |p 0| < onShellEnergy m hm p := by
      have h1 : |p 0| ^ 2 ≤ ‖p‖ ^ 2 := by
        have := PiLp.norm_apply_le (p := (2 : ENNReal)) p 0
        simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2
      have h2 : ‖p‖ ^ 2 < onShellEnergy m hm p ^ 2 := by
        rw [onShellEnergy_sq]; linarith [sq_pos_of_pos hm]
      exact (sq_lt_sq₀ (abs_nonneg _) (onShellEnergy_pos m hm p).le).mp (h1.trans_lt h2)
    linarith [(abs_lt.mp hp0).1]
  have hboost_sum (σ : ℝ) (p : Momentum) :
      let q := lorentzShellMap m (sl2c_to_lorentz (xBoost σ)) p
      onShellEnergy m hm q + q 0 = Real.exp σ * (onShellEnergy m hm p + p 0) := by
    intro q
    have hemb : massShellEmbed m hm q =
        WithLp.toLp 2 (lorentzAction (sl2c_to_lorentz (xBoost σ))
          (WithLp.ofLp (massShellEmbed m hm p))) := by
      have hT : (sl2c_to_lorentz (xBoost σ)).val.transpose = (sl2c_to_lorentz (xBoost σ)).val :=
        sl2c_to_lorentz_xBoost_transpose σ
      have htrans : MassShellLorentz.transposeLorentz (sl2c_to_lorentz (xBoost σ)) =
          sl2c_to_lorentz (xBoost σ) := Subtype.ext hT
      have h1 : massShellEmbed m hm (lorentzShellMap m (sl2c_to_lorentz (xBoost σ)) p) =
          WithLp.toLp 2 (lorentzAction (sl2c_to_lorentz (xBoost σ))
            (WithLp.ofLp (massShellEmbed m hm p))) := by
        rw [PauliJordan.massShellEmbed_eq_shell m hm]
        change MassShellLorentz.shell m
            (MassShellLorentz.shellMap m (MassShellLorentz.transposeLorentz
              (sl2c_to_lorentz (xBoost σ))) p) = _
        rw [htrans, MassShellLorentz.shell_shellMap m hm (sl2c_to_lorentz (xBoost σ)) p]
        rfl
      exact h1
    have hact := lorentzAction_xBoost σ (WithLp.ofLp (massShellEmbed m hm p))
    have h0 := congrArg (fun v : Position => v 0) hemb
    have h1 := congrArg (fun v : Position => v 1) hemb
    rw [hact] at h0 h1
    change onShellEnergy m hm q =
      Real.cosh σ * onShellEnergy m hm p + Real.sinh σ * p 0 at h0
    change q 0 = Real.sinh σ * onShellEnergy m hm p + Real.cosh σ * p 0 at h1
    rw [h0, h1, Real.cosh_eq, Real.sinh_eq]
    ring
  have hpre (k : ℤ) :
      lorentzShellMap m (sl2c_to_lorentz (xBoost (k : ℝ))) ⁻¹' (D k) = D 0 := by
    ext p
    simp only [Set.mem_preimage, D, Set.mem_ofPred_eq, Int.cast_zero, Real.exp_zero, zero_add]
    rw [hboost_sum (k : ℝ) p]
    have hpos : 0 < Real.exp (k : ℝ) := Real.exp_pos _
    rw [Real.exp_add, mul_comm (Real.exp (k : ℝ)) (Real.exp 1)]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(mul_le_mul_iff_right₀ hpos).mp (by linarith),
        (mul_lt_mul_iff_right₀ hpos).mp (by linarith)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
  let uLp : Lp ℂ 2 μ := u
  have hband_eq (k : ℤ) :
      ∫⁻ p in D k, ‖uLp p‖ₑ ^ 2 ∂μ =
        ∫⁻ p in D 0, ‖uLp p‖ₑ ^ 2 ∂μ := by
    let φ := lorentzShellMap m (sl2c_to_lorentz (xBoost (k : ℝ)))
    have hφ := lorentzShellMap_measurePreserving m hm (sl2c_to_lorentz (xBoost (k : ℝ)))
    have hpoinc : poincareOneParticle m hm (0, xBoost (k : ℝ)) u =
        Lp.compMeasurePreserving φ hφ uLp := by
      unfold poincareOneParticle
      change (oneParticleTranslation m hm 0)
        (lorentzPullback m hm (sl2c_to_lorentz (xBoost (k : ℝ))) u) = _
      rw [oneParticleTranslation_zero]
      rfl
    have hae : (fun p : Momentum => uLp (φ p)) =ᵐ[μ] (uLp : Momentum → ℂ) := by
      have h1 := Lp.coeFn_compMeasurePreserving uLp hφ
      have h2 := Lp.ext_iff.mp (hpoinc.symm.trans (hfix (k : ℝ)))
      filter_upwards [h1, h2] with p hp1 hp2
      exact hp1.symm.trans hp2
    have h1 := hφ.setLIntegral_comp_preimage_emb
      (MassShellLorentz.shellHomeomorph m hm
        (MassShellLorentz.transposeLorentz (sl2c_to_lorentz (xBoost (k : ℝ))))).measurableEmbedding
      (fun p : Momentum => ‖uLp p‖ₑ ^ 2) (D k)
    rw [hpre k] at h1
    rw [← h1]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hae] with p hp
    exact congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) hp
  have hdisj : Pairwise (Function.onFun Disjoint D) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro p hi hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      have hexp : Real.exp ((i : ℝ) + 1) ≤ Real.exp (j : ℝ) := Real.exp_le_exp.mpr hle
      linarith [hi.2, hj.1]
    · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      have hexp : Real.exp ((j : ℝ) + 1) ≤ Real.exp (i : ℝ) := Real.exp_le_exp.mpr hle
      linarith [hj.2, hi.1]
  have hcover : (⋃ k : ℤ, D k) = Set.univ := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨Int.floor (Real.log (onShellEnergy m hm p + p 0)), ?_, ?_⟩
    · calc Real.exp (Int.floor (Real.log (onShellEnergy m hm p + p 0)) : ℝ)
          ≤ Real.exp (Real.log (onShellEnergy m hm p + p 0)) :=
            Real.exp_le_exp.mpr (Int.floor_le _)
        _ = onShellEnergy m hm p + p 0 := Real.exp_log (hsum_pos p)
    · calc onShellEnergy m hm p + p 0
          = Real.exp (Real.log (onShellEnergy m hm p + p 0)) :=
            (Real.exp_log (hsum_pos p)).symm
        _ < Real.exp ((Int.floor (Real.log (onShellEnergy m hm p + p 0)) : ℝ) + 1) :=
            Real.exp_lt_exp.mpr (Int.lt_floor_add_one _)
  have hfin : ∫⁻ p : Momentum, ‖uLp p‖ₑ ^ 2 ∂μ < ⊤ := by
    have hint_sq : Integrable (fun p : Momentum => ‖uLp p‖ ^ 2) μ := by
      have h := Complex.reCLM.integrable_comp (L2.integrable_inner uLp uLp)
      refine h.congr (ae_of_all _ fun p => ?_)
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) (uLp p)).symm
    have hlin : ∫⁻ p : Momentum, ‖uLp p‖ₑ ^ 2 ∂μ =
        ENNReal.ofReal (∫ p : Momentum, ‖uLp p‖ ^ 2 ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ => sq_nonneg _)]
      exact lintegral_congr fun p => by simp
    rw [hlin]
    exact ENNReal.ofReal_lt_top
  have hsum_eq : ∑' k : ℤ, ∫⁻ p in D k, ‖uLp p‖ₑ ^ 2 ∂μ =
      ∫⁻ p : Momentum, ‖uLp p‖ₑ ^ 2 ∂μ := by
    rw [← lintegral_iUnion hD_meas hdisj, hcover, Measure.restrict_univ]
  have hD0_zero : ∫⁻ p in D 0, ‖uLp p‖ₑ ^ 2 ∂μ = 0 := by
    by_contra hne
    have hle_fin : ∀ N : ℕ, (N : ENNReal) * (∫⁻ p in D 0, ‖uLp p‖ₑ ^ 2 ∂μ) ≤
        ∫⁻ p : Momentum, ‖uLp p‖ₑ ^ 2 ∂μ := by
      intro N
      let s : Finset ℤ := (Finset.range N).map ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩
      have hcard : (s.card : ENNReal) = (N : ENNReal) := by
        simp [s]
      calc (N : ENNReal) * (∫⁻ p in D 0, ‖uLp p‖ₑ ^ 2 ∂μ)
          = ∑ k ∈ s, ∫⁻ p in D k, ‖uLp p‖ₑ ^ 2 ∂μ := by
              simp_rw [hband_eq]
              rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ ≤ ∑' k : ℤ, ∫⁻ p in D k, ‖uLp p‖ₑ ^ 2 ∂μ := sum_le_tsum s
        _ = ∫⁻ p : Momentum, ‖uLp p‖ₑ ^ 2 ∂μ := hsum_eq
    have htop_le : ⊤ ≤ ∫⁻ p : Momentum, ‖uLp p‖ₑ ^ 2 ∂μ := by
      have hsup : ⨆ N : ℕ, (N : ENNReal) * (∫⁻ p in D 0, ‖uLp p‖ₑ ^ 2 ∂μ) = ⊤ := by
        rw [← ENNReal.iSup_mul]
        have hnat : (⨆ N : ℕ, (N : ENNReal)) = ⊤ := ENNReal.iSup_natCast
        rw [hnat, ENNReal.top_mul hne]
      rw [← hsup]
      exact iSup_le hle_fin
    exact hfin.not_ge htop_le
  have hall_zero : ∫⁻ p : Momentum, ‖uLp p‖ₑ ^ 2 ∂μ = 0 := by
    rw [← hsum_eq]
    simp [hband_eq, hD0_zero]
  have hae0 : (fun p : Momentum => ‖uLp p‖ₑ ^ 2) =ᵐ[μ] 0 :=
    (lintegral_eq_zero_iff' ((Lp.stronglyMeasurable uLp).eNorm.pow_const 2).aemeasurable).mp hall_zero
  apply Lp.ext
  filter_upwards [hae0, Lp.coeFn_zero ℂ 2 μ] with p hp h0
  change uLp p = (0 : Lp ℂ 2 μ) p
  rw [h0]
  have hp0 : ‖uLp p‖ₑ = 0 := by
    have : ‖uLp p‖ₑ ^ 2 = 0 := hp
    simpa [pow_two] using this
  exact enorm_eq_zero.mp hp0

private theorem cutOneParticleBoostPVM_proj_zero (m : ℝ) (hm : 0 < m)
    (u : OneParticleSpace m hm) :
    ((cutOneParticleBoostPVM m hm).proj ({0} : Set ℝ) (measurableSet_singleton 0)).toClm u = 0 := by
  let E := cutOneParticleBoostPVM m hm
  let P0 := (E.proj ({0} : Set ℝ) (measurableSet_singleton 0)).toClm
  apply cutOneParticle_eq_zero_of_xBoost_fixed m hm (P0 u)
  intro σ
  let t : ℝ := -σ / (2 * Real.pi)
  have harg : -2 * Real.pi * t = σ := by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    dsimp [t]
    field_simp [hpi]
  have hU : poincareOneParticle m hm (0, xBoost σ) (P0 u) =
      ((BorelPVM.stoneGroupB E).U t).toClm (P0 u) := by
    rw [← harg, ← cutOneParticleBoostCalculus_unitary m hm t, borelRealSpectralCalculus_unitary_eq]
  rw [hU, BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB]
  have hmul := BorelPVM.offDiagOpB_proj_right_of E (expFun t)
    (expFun_measurable t) (C := 1) (cutExpFun_norm_le_one t) (measurableSet_singleton 0)
    ((measurable_const.indicator (measurableSet_singleton 0)).mul (expFun_measurable t))
    (fun r => by
      by_cases hr : r ∈ ({0} : Set ℝ)
      · rw [indicator_of_mem hr, one_mul]; exact cutExpFun_norm_le_one t r
      · rw [indicator_of_notMem hr, zero_mul, norm_zero]; exact zero_le_one)
  have hfun : (fun r : ℝ => ({0} : Set ℝ).indicator (fun _ => (1 : ℂ)) r * expFun t r) =
      ({0} : Set ℝ).indicator (fun _ => (1 : ℂ)) := by
    funext r
    by_cases hr : r ∈ ({0} : Set ℝ)
    · rw [Set.mem_singleton_iff] at hr
      subst hr
      simp [expFun]
    · rw [indicator_of_notMem hr, zero_mul]
  have hcomp := hmul.trans ((BorelPVM.offDiagOpB_congr E hfun _ _
    (measurable_const.indicator (measurableSet_singleton 0))
    (C₂ := 1) (fun r => by
      by_cases hr : r ∈ ({0} : Set ℝ)
      · simp [indicator_of_mem hr]
      · simp [indicator_of_notMem hr])).trans
    (BorelPVM.offDiagOpB_indicator E (measurableSet_singleton 0) (C := 1) _ _))
  exact congrArg (fun T : OneParticleSpace m hm →L[ℂ] OneParticleSpace m hm => T u) hcomp

private def cutSpecBand (n : ℕ) : Set ℝ :=
  Icc (-((n : ℝ) + 1)) (-(1 / ((n : ℝ) + 1))) ∪ Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)

private theorem cutSpecBand_measurable (n : ℕ) : MeasurableSet (cutSpecBand n) :=
  measurableSet_Icc.union measurableSet_Icc

private theorem cutSpecBand_symm (n : ℕ) : Neg.neg ⁻¹' cutSpecBand n = cutSpecBand n := by
  ext r
  simp only [Set.mem_preimage, cutSpecBand, Set.mem_union, Set.mem_Icc]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · right; constructor <;> linarith
    · left; constructor <;> linarith
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · right; constructor <;> linarith
    · left; constructor <;> linarith

private theorem cutSpecBand_bounds {n : ℕ} {r : ℝ} (hr : r ∈ cutSpecBand n) :
    1 / ((n : ℝ) + 1) ≤ |r| ∧ |r| ≤ (n : ℝ) + 1 := by
  rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [abs_of_neg (by linarith)]
    exact ⟨by linarith, by linarith⟩
  · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [abs_of_pos (by linarith)]
    exact ⟨h1, h2⟩

private theorem cutSpecBand_proj_tendsto (m : ℝ) (hm : 0 < m)
    (x : OneParticleSpace m hm) :
    Tendsto (fun n : ℕ =>
        ((cutOneParticleBoostPVM m hm).proj (cutSpecBand n) (cutSpecBand_measurable n)).toClm x)
      atTop (𝓝 x) := by
  let E := cutOneParticleBoostPVM m hm
  have h := BorelPVM.offDiagOpB_tendsto_strong E
    (g := fun n r => (cutSpecBand n).indicator (fun _ => (1 : ℂ)) r)
    (G := fun r => ({0} : Set ℝ)ᶜ.indicator (fun _ => (1 : ℂ)) r)
    (C := 1)
    (fun n => measurable_const.indicator (cutSpecBand_measurable n))
    (fun n r => by
      by_cases hr : r ∈ cutSpecBand n
      · simp [indicator_of_mem hr]
      · simp [indicator_of_notMem hr])
    (measurable_const.indicator (measurableSet_singleton 0).compl)
    (fun r => by
      by_cases hr : r ∈ ({0} : Set ℝ)ᶜ
      · simp [indicator_of_mem hr]
      · simp [indicator_of_notMem hr])
    (fun r => by
      by_cases hr0 : r = 0
      · subst hr0
        refine tendsto_const_nhds.congr fun n => ?_
        have hnot : (0 : ℝ) ∉ cutSpecBand n := by
          intro hmem
          have hb := (cutSpecBand_bounds hmem).1
          rw [abs_zero] at hb
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
        simp [indicator_of_notMem hnot]
      · have habs : 0 < |r| := abs_pos.mpr hr0
        obtain ⟨N₁, hN₁⟩ := exists_nat_ge |r|
        obtain ⟨N₂, hN₂⟩ := exists_nat_ge (|r|⁻¹)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (max N₁ N₂)] with n hn
        have hn1 : |r| ≤ (n : ℝ) + 1 := by
          have : (N₁ : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_left _ _).trans hn)
          linarith
        have hn2 : 1 / ((n : ℝ) + 1) ≤ |r| := by
          have h1 : |r|⁻¹ ≤ (n : ℝ) + 1 := by
            have : (N₂ : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_right _ _).trans hn)
            linarith
          rw [div_le_iff₀ (by positivity)]
          have h2 := mul_le_mul_of_nonneg_left h1 habs.le
          rwa [mul_inv_cancel₀ habs.ne'] at h2
        have hmem : r ∈ cutSpecBand n := by
          rcases lt_or_gt_of_ne hr0 with hneg | hpos
          · left
            rw [abs_of_neg hneg] at hn1 hn2
            exact ⟨by linarith, by linarith⟩
          · right
            rw [abs_of_pos hpos] at hn1 hn2
            exact ⟨hn2, hn1⟩
        have hcompl : r ∈ ({0} : Set ℝ)ᶜ := hr0
        rw [indicator_of_mem hmem, indicator_of_mem hcompl]) x
  have hcompl_eq : BorelPVM.offDiagOpB E (({0} : Set ℝ)ᶜ.indicator (fun _ => (1 : ℂ)))
      (measurable_const.indicator (measurableSet_singleton 0).compl)
      (C := 1) (fun r => by
        by_cases hr : r ∈ ({0} : Set ℝ)ᶜ
        · simp [indicator_of_mem hr]
        · simp [indicator_of_notMem hr]) x = x := by
    have hsum : (fun r : ℝ => ({0} : Set ℝ)ᶜ.indicator (fun _ => (1 : ℂ)) r +
        ({0} : Set ℝ).indicator (fun _ => (1 : ℂ)) r) = fun _ => (1 : ℂ) := by
      funext r
      by_cases hr : r ∈ ({0} : Set ℝ)
      · have hnot : r ∉ ({0} : Set ℝ)ᶜ := by simpa using hr
        rw [indicator_of_notMem hnot, indicator_of_mem hr, zero_add]
      · have hmem : r ∈ ({0} : Set ℝ)ᶜ := hr
        rw [indicator_of_mem hmem, indicator_of_notMem hr, add_zero]
    have hadd := BorelPVM.offDiagOpB_add E
      (({0} : Set ℝ)ᶜ.indicator (fun _ => (1 : ℂ)))
      (({0} : Set ℝ).indicator (fun _ => (1 : ℂ)))
      (Cf := 1) (Cg := 1) (Cs := 2)
      (measurable_const.indicator (measurableSet_singleton 0).compl)
      (fun r => by
        by_cases hr : r ∈ ({0} : Set ℝ)ᶜ
        · simp [indicator_of_mem hr]
        · simp [indicator_of_notMem hr])
      (measurable_const.indicator (measurableSet_singleton 0))
      (fun r => by
        by_cases hr : r ∈ ({0} : Set ℝ)
        · simp [indicator_of_mem hr]
        · simp [indicator_of_notMem hr])
      ((measurable_const.indicator (measurableSet_singleton 0).compl).add
        (measurable_const.indicator (measurableSet_singleton 0)))
      (fun r => by
        rw [show _ = (1 : ℂ) from congrFun hsum r]
        norm_num)
    have hcongr := BorelPVM.offDiagOpB_congr E hsum
      ((measurable_const.indicator (measurableSet_singleton 0).compl).add
        (measurable_const.indicator (measurableSet_singleton 0)))
      (C₁ := 2) (fun r => by
        rw [show _ = (1 : ℂ) from congrFun hsum r]; norm_num)
      measurable_const (C₂ := 1) (fun _ => by norm_num)
    have heq := congrArg (fun T : OneParticleSpace m hm →L[ℂ] OneParticleSpace m hm => T x)
      (hadd.symm.trans (hcongr.trans (BorelPVM.offDiagOpB_one E (C := 1) measurable_const
        (fun _ => by norm_num))))
    change BorelPVM.offDiagOpB E _ _ _ x +
      BorelPVM.offDiagOpB E (({0} : Set ℝ).indicator (fun _ => (1 : ℂ))) _ _ x = x at heq
    rw [BorelPVM.offDiagOpB_indicator E (measurableSet_singleton 0) (C := 1) _ _,
      cutOneParticleBoostPVM_proj_zero m hm x, add_zero] at heq
    exact heq
  rw [hcompl_eq] at h
  refine h.congr fun n => ?_
  exact congrArg (fun T : OneParticleSpace m hm →L[ℂ] OneParticleSpace m hm => T x)
    (BorelPVM.offDiagOpB_indicator E (cutSpecBand_measurable n) (C := 1) _ _)

private theorem norm_cexp_I_sub_one_sub_I_le (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - 1 - Complex.I * (x : ℂ)‖ ≤ x ^ 2 := by
  have h1 (u : ℝ) : ‖Complex.exp (Complex.I * (u : ℂ)) - 1‖ ≤ |u| := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) u,
        HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ)))
          (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := fun t _ => by
      have hlin : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) Complex.I t := by
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
          (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
      simpa only [mul_comm] using hlin.cexp
    have hbd : ∀ t ∈ Set.uIcc (0 : ℝ) u,
        ‖Complex.I * Complex.exp (Complex.I * (t : ℂ))‖ ≤ 1 := fun t _ => by
      rw [norm_mul, Complex.norm_I, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s : ℝ => Complex.exp (Complex.I * (s : ℂ)))
      (f' := fun s : ℝ => Complex.I * Complex.exp (Complex.I * (s : ℂ)))
      (s := Set.uIcc 0 u) (C := 1)
      (fun t ht => (hd t ht).hasDerivWithinAt) hbd (convex_uIcc 0 u)
      Set.left_mem_uIcc Set.right_mem_uIcc
    simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, sub_zero,
      Real.norm_eq_abs] using hmv
  have hd2 : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ)) - 1 - Complex.I * (s : ℂ))
        (Complex.I * (Complex.exp (Complex.I * (t : ℂ)) - 1)) t := fun t _ => by
    have hlin : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) Complex.I t := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
        (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
    have hexp : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ)))
        (Complex.exp (Complex.I * (t : ℂ)) * Complex.I) t := hlin.cexp
    have hsub := (hexp.sub_const 1).sub hlin
    refine hsub.congr_deriv ?_
    ring
  have hbd2 : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      ‖Complex.I * (Complex.exp (Complex.I * (t : ℂ)) - 1)‖ ≤ |x| := fun t ht => by
    rw [norm_mul, Complex.norm_I, one_mul]
    refine (h1 t).trans ?_
    rcases le_total 0 x with hx | hx
    · rw [Set.uIcc_of_le hx] at ht
      rw [abs_of_nonneg ht.1, abs_of_nonneg hx]
      exact ht.2
    · rw [Set.uIcc_of_ge hx] at ht
      rw [abs_of_nonpos ht.2, abs_of_nonpos hx]
      linarith [ht.1]
  have hmv2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => Complex.exp (Complex.I * (s : ℂ)) - 1 - Complex.I * (s : ℂ))
    (f' := fun s : ℝ => Complex.I * (Complex.exp (Complex.I * (s : ℂ)) - 1))
    (s := Set.uIcc 0 x) (C := |x|)
    (fun t ht => (hd2 t ht).hasDerivWithinAt) hbd2 (convex_uIcc 0 x)
    Set.left_mem_uIcc Set.right_mem_uIcc
  simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, sub_zero,
    Real.norm_eq_abs, ← sq, sq_abs] using hmv2

private theorem cutSpecBand_hasDerivAt_boost {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (E : BorelPVM H) (n : ℕ)
    {x : H}
    (hx : (E.proj (cutSpecBand n) (cutSpecBand_measurable n)).toClm x = x) :
    let kFn : ℝ → ℂ := fun r =>
      (cutSpecBand n).indicator (fun r => Complex.I * (r : ℂ)) r
    have hmk : Measurable kFn :=
      (measurable_const.mul Complex.continuous_ofReal.measurable).indicator
        (cutSpecBand_measurable n)
    have hbk : ∀ r, ‖kFn r‖ ≤ (n : ℝ) + 1 := fun r => by
      by_cases hr : r ∈ cutSpecBand n
      · simp only [kFn, indicator_of_mem hr, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs]
        exact (cutSpecBand_bounds hr).2
      · simp only [kFn, indicator_of_notMem hr, norm_zero]
        positivity
    HasDerivAt (fun t : ℝ => ((BorelPVM.stoneGroupB E).U t).toClm x)
      (BorelPVM.offDiagOpB E kFn hmk hbk x) 0 := by
  intro kFn hmk hbk
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hzero : ((BorelPVM.stoneGroupB E).U 0).toClm x = x := by
    rw [(BorelPVM.stoneGroupB E).map_zero]; rfl
  let B : ℝ := (n : ℝ) + 1
  have hBpos : 0 < B := by dsimp [B]; positivity
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨ε / (B ^ 2 * (‖x‖ + 1)), by positivity, fun {t} htne htdist => ?_⟩
  have htab : |t| < ε / (B ^ 2 * (‖x‖ + 1)) := by simpa [Real.dist_eq] using htdist
  rw [dist_eq_norm, zero_add, hzero]
  let g : ℝ → ℂ := fun r =>
    (cutSpecBand n).indicator
      (fun r => ((t : ℂ)⁻¹ * (expFun t r - 1) - Complex.I * (r : ℂ))) r
  have hmg : Measurable g :=
    ((measurable_const.mul ((expFun_measurable t).sub measurable_const)).sub
      (measurable_const.mul Complex.continuous_ofReal.measurable)).indicator
      (cutSpecBand_measurable n)
  have hbg : ∀ r, ‖g r‖ ≤ |t| * B ^ 2 := fun r => by
    by_cases hr : r ∈ cutSpecBand n
    · simp only [g, indicator_of_mem hr]
      have hrewrite : (t : ℂ)⁻¹ * (expFun t r - 1) - Complex.I * (r : ℂ) =
          (t : ℂ)⁻¹ * (Complex.exp (Complex.I * ((t * r : ℝ) : ℂ)) - 1 -
            Complex.I * ((t * r : ℝ) : ℂ)) := by
        have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htne
        unfold expFun
        push_cast
        field_simp [htC]
      rw [hrewrite, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      have hle := norm_cexp_I_sub_one_sub_I_le (t * r)
      have hrB : |r| ≤ B := (cutSpecBand_bounds hr).2
      have hr2 : r ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs r]
        exact pow_le_pow_left₀ (abs_nonneg r) hrB 2
      calc |t|⁻¹ * ‖Complex.exp (Complex.I * ((t * r : ℝ) : ℂ)) - 1 -
              Complex.I * ((t * r : ℝ) : ℂ)‖
          ≤ |t|⁻¹ * (t * r) ^ 2 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (abs_nonneg t))
        _ = |t| * r ^ 2 := by
            have habs : |t| ≠ 0 := abs_ne_zero.mpr htne
            rw [mul_pow, ← sq_abs t]
            field_simp [habs]
        _ ≤ |t| * B ^ 2 := mul_le_mul_of_nonneg_left hr2 (abs_nonneg t)
    · simp only [g, indicator_of_notMem hr, norm_zero]
      positivity
  have hdiff_eq : t⁻¹ • (((BorelPVM.stoneGroupB E).U t).toClm x - x) -
      BorelPVM.offDiagOpB E kFn hmk hbk x = BorelPVM.offDiagOpB E g hmg hbg x := by
    have h1 : ((BorelPVM.stoneGroupB E).U t).toClm x =
        BorelPVM.offDiagOpB E (fun r => (cutSpecBand n).indicator (fun _ => (1 : ℂ)) r * expFun t r)
          ((measurable_const.indicator (cutSpecBand_measurable n)).mul (expFun_measurable t))
          (C := 1) (fun r => by
            by_cases hr : r ∈ cutSpecBand n
            · rw [indicator_of_mem hr, one_mul]; exact cutExpFun_norm_le_one t r
            · rw [indicator_of_notMem hr, zero_mul, norm_zero]; exact zero_le_one) x := by
      conv_lhs => rw [← hx]
      rw [BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB]
      exact congrArg (fun T : H →L[ℂ] H => T x)
        (BorelPVM.offDiagOpB_proj_right_of E (expFun t) (expFun_measurable t)
          (C := 1) (cutExpFun_norm_le_one t) (cutSpecBand_measurable n) _ _)
    have h2 : x = BorelPVM.offDiagOpB E ((cutSpecBand n).indicator (fun _ => (1 : ℂ)))
        (measurable_const.indicator (cutSpecBand_measurable n))
        (C := 1) (fun r => by
          by_cases hr : r ∈ cutSpecBand n
          · simp [indicator_of_mem hr]
          · simp [indicator_of_notMem hr]) x := by
      rw [BorelPVM.offDiagOpB_indicator E (cutSpecBand_measurable n) (C := 1) _ _]
      exact hx.symm
    have hsub1 : ((BorelPVM.stoneGroupB E).U t).toClm x - x =
        BorelPVM.offDiagOpB E
          (fun r => (cutSpecBand n).indicator (fun _ => (1 : ℂ)) r * expFun t r -
            (cutSpecBand n).indicator (fun _ => (1 : ℂ)) r)
          (((measurable_const.indicator (cutSpecBand_measurable n)).mul (expFun_measurable t)).sub
            (measurable_const.indicator (cutSpecBand_measurable n)))
          (C := 2) (fun r => by
            by_cases hr : r ∈ cutSpecBand n
            · rw [indicator_of_mem hr, one_mul]
              exact (norm_sub_le _ _).trans
                (by linarith [cutExpFun_norm_le_one t r, norm_one (α := ℂ)])
            · simp [indicator_of_notMem hr]) x := by
      have h12 := congrArg₂ (· - ·) h1 h2
      rw [h12]
      exact (congrArg (fun T : H →L[ℂ] H => T x)
        (BorelPVM.offDiagOpB_sub E _ _ _ _ _ _ _ _)).symm
    let f1 : ℝ → ℂ := fun r => (t : ℂ)⁻¹ *
      ((cutSpecBand n).indicator (fun _ => (1 : ℂ)) r * expFun t r -
        (cutSpecBand n).indicator (fun _ => (1 : ℂ)) r)
    have hmf1 : Measurable f1 := measurable_const.mul
      (((measurable_const.indicator (cutSpecBand_measurable n)).mul (expFun_measurable t)).sub
        (measurable_const.indicator (cutSpecBand_measurable n)))
    have hbf1 : ∀ r, ‖f1 r‖ ≤ |t|⁻¹ * 2 := fun r => by
      dsimp only [f1]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg t))
      by_cases hr : r ∈ cutSpecBand n
      · rw [indicator_of_mem hr, one_mul]
        exact (norm_sub_le _ _).trans
          (by linarith [cutExpFun_norm_le_one t r, norm_one (α := ℂ)])
      · simp [indicator_of_notMem hr]
    have hsmul : t⁻¹ • (((BorelPVM.stoneGroupB E).U t).toClm x - x) =
        BorelPVM.offDiagOpB E f1 hmf1 hbf1 x := by
      rw [hsub1, ← algebraMap_smul ℂ t⁻¹, Complex.coe_algebraMap, Complex.ofReal_inv]
      exact (congrArg (fun T : H →L[ℂ] H => T x)
        (BorelPVM.offDiagOpB_const_smul E (t : ℂ)⁻¹ _ _ _ _ _)).symm
    rw [hsmul]
    have hsub2 := BorelPVM.offDiagOpB_sub E f1 kFn hmf1 hbf1 hmk hbk
      (hmf1.sub hmk) (Cs := |t|⁻¹ * 2 + B) (fun r =>
        (norm_sub_le _ _).trans (add_le_add (hbf1 r) (hbk r)))
    have hfun : (fun r => (t : ℂ)⁻¹ *
          ((cutSpecBand n).indicator (fun _ => (1 : ℂ)) r * expFun t r -
            (cutSpecBand n).indicator (fun _ => (1 : ℂ)) r) - kFn r) = g := by
      funext r
      by_cases hr : r ∈ cutSpecBand n
      · simp [g, kFn, indicator_of_mem hr]
      · simp [g, kFn, indicator_of_notMem hr]
    exact (congrArg (fun T : H →L[ℂ] H => T x)
      (hsub2.symm.trans (BorelPVM.offDiagOpB_congr E hfun _ _ hmg hbg)))
  rw [hdiff_eq]
  have hnorm_le := BorelPVM.norm_offDiagOpB_apply_le_sharp E g hmg hbg x
  calc ‖BorelPVM.offDiagOpB E g hmg hbg x‖
      ≤ |t| * B ^ 2 * ‖x‖ := hnorm_le
    _ ≤ |t| * B ^ 2 * (‖x‖ + 1) := by
        have : 0 ≤ |t| * B ^ 2 := by positivity
        nlinarith
    _ = |t| * (B ^ 2 * (‖x‖ + 1)) := by ring
    _ < ε := (lt_div_iff₀ (by positivity)).mp htab

private theorem cutSpecBand_mem_cutWedgeSubspace_proj (m : ℝ) (hm : 0 < m) (n : ℕ)
    {w : OneParticleSpace m hm} (hw : w ∈ cutWedgeSubspace m hm) :
    ((cutOneParticleBoostPVM m hm).proj (cutSpecBand n) (cutSpecBand_measurable n)).toClm w ∈
      cutWedgeSubspace m hm := by
  let E := cutOneParticleBoostPVM m hm
  let D := borelRealSpectralCalculus E
  let J := wedgeOneParticleConj m hm
  let R := (E.proj (cutSpecBand n) (cutSpecBand_measurable n)).toClm
  rw [mem_cutWedgeSubspace_iff_halfGraph]
  apply halfGraph_of_proj_Icc_eq E
  intro k
  rw [cut_antiunitary_proj_symm m hm (cutSpecBand_measurable n) (cutSpecBand_symm n)]
  have hcommR (a : OneParticleSpace m hm) :
      (E.proj (Icc (-(k : ℝ)) k) measurableSet_Icc).toClm (R a) =
        R ((E.proj (Icc (-(k : ℝ)) k) measurableSet_Icc).toClm a) := by
    have h1 := BorelPVM.offDiagOpB_comm E
      ((Icc (-(k : ℝ)) k).indicator (fun _ => (1 : ℂ)))
      ((cutSpecBand n).indicator (fun _ => (1 : ℂ)))
      (measurable_const.indicator measurableSet_Icc)
      (Cf := 1) (fun r => by by_cases hr : r ∈ Icc (-(k : ℝ)) k <;> simp [indicator_of_mem, indicator_of_notMem, hr])
      (measurable_const.indicator (cutSpecBand_measurable n))
      (Cg := 1) (fun r => by by_cases hr : r ∈ cutSpecBand n <;> simp [indicator_of_mem, indicator_of_notMem, hr])
    rw [BorelPVM.offDiagOpB_indicator E measurableSet_Icc (C := 1) _ _,
      BorelPVM.offDiagOpB_indicator E (cutSpecBand_measurable n) (C := 1) _ _] at h1
    exact congrArg (fun T : OneParticleSpace m hm →L[ℂ] OneParticleSpace m hm => T a) h1
  have hcommH : R (D.calculus
        (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff k) w) =
      D.calculus (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff k) (R w) :=
    congrArg (fun T : OneParticleSpace m hm →L[ℂ] OneParticleSpace m hm => T w)
      (BorelPVM.offDiagOpB_commutes_proj E
        (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff k)
        (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff k).continuous.measurable
        (PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff k).norm_coe_le_norm
        (cutSpecBand_measurable n))
  rw [hcommR (J.toFun w), halfGraph_proj_Icc_eq E (mem_cutWedgeSubspace_halfGraph m hm hw) k,
    ← hcommR, hcommH]

private theorem cutSpecBand_longo_cutting (m : ℝ) (hm : 0 < m) (n : ℕ)
    (u wPos zNeg : OneParticleSpace m hm)
    (hwPos : wPos ∈ cutWedgeSubspace m hm)
    (hzNeg : zNeg ∈ cutWedgeSubspace m hm)
    (hderiv : HasDerivAt
      (fun t : ℝ => ((BorelPVM.stoneGroupB (cutOneParticleBoostPVM m hm)).U t).toClm u)
      (wPos + (wedgeOneParticleConj m hm).toFun zNeg) 0) :
    let E := cutOneParticleBoostPVM m hm
    let R := (E.proj (cutSpecBand n) (cutSpecBand_measurable n)).toClm
    ∃ vPos yNeg : OneParticleSpace m hm,
      vPos ∈ cutWedgeSubspace m hm ∧
      yNeg ∈ cutWedgeSubspace m hm ∧
      vPos + (wedgeOneParticleConj m hm).toFun yNeg = R u ∧
      HasDerivAt (fun t : ℝ => ((BorelPVM.stoneGroupB E).U t).toClm vPos) (R wPos) 0 := by
  intro E R
  let D := borelRealSpectralCalculus E
  let J := wedgeOneParticleConj m hm
  let S := cutSpecBand n
  have hS : MeasurableSet S := cutSpecBand_measurable n
  have hSymm : Neg.neg ⁻¹' S = S := cutSpecBand_symm n
  let a : ℝ := 1 / ((n : ℝ) + 1)
  let B : ℝ := (n : ℝ) + 1
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hsinh_pos : 0 < Real.exp (a / 2) - Real.exp (-(a / 2)) := by
    have hlt : -(a / 2) < a / 2 := by linarith
    exact sub_pos.mpr (Real.exp_lt_exp.mpr hlt)
  have hdenom_ge {r : ℝ} (hr : r ∈ S) :
      Real.exp (a / 2) - Real.exp (-(a / 2)) ≤ |Real.exp (r / 2) - Real.exp (-r / 2)| := by
    have hab := (cutSpecBand_bounds hr).1
    rcases le_or_gt 0 r with hpos | hneg
    · have har : a ≤ r := by rwa [abs_of_nonneg hpos] at hab
      have h1 : Real.exp (a / 2) ≤ Real.exp (r / 2) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-r / 2) ≤ Real.exp (-(a / 2)) := Real.exp_le_exp.mpr (by linarith)
      have hdiff_pos : 0 < Real.exp (r / 2) - Real.exp (-r / 2) := by linarith
      rw [abs_of_pos hdiff_pos]
      linarith
    · have har : a ≤ -r := by rwa [abs_of_neg hneg] at hab
      have h1 : Real.exp (a / 2) ≤ Real.exp (-r / 2) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (r / 2) ≤ Real.exp (-(a / 2)) := Real.exp_le_exp.mpr (by linarith)
      have hdiff_neg : Real.exp (r / 2) - Real.exp (-r / 2) < 0 := by linarith
      rw [abs_of_neg hdiff_neg]
      linarith
  have hdenom_ne {r : ℝ} (hr : r ∈ S) : Real.exp (r / 2) - Real.exp (-r / 2) ≠ 0 := by
    have h := hdenom_ge hr
    intro h0
    rw [h0, abs_zero] at h
    linarith
  let C1 : ℝ := (Real.exp (a / 2) - Real.exp (-(a / 2)))⁻¹
  let C2 : ℝ := Real.exp (B / 2) * C1
  let f1 : ℝ → ℂ := S.indicator (fun r => (((Real.exp (r / 2) - Real.exp (-r / 2))⁻¹ : ℝ) : ℂ))
  let f2 : ℝ → ℂ := S.indicator (fun r =>
    ((-(Real.exp (-r / 2)) * (Real.exp (r / 2) - Real.exp (-r / 2))⁻¹ : ℝ) : ℂ))
  have hmf1 : Measurable f1 :=
    (Complex.continuous_ofReal.measurable.comp
      (((Real.continuous_exp.comp (continuous_id.div_const 2)).sub
        (Real.continuous_exp.comp (continuous_neg.div_const 2))).measurable.inv)).indicator hS
  have hmf2 : Measurable f2 :=
    (Complex.continuous_ofReal.measurable.comp
      (((Real.continuous_exp.comp (continuous_neg.div_const 2)).neg.measurable).mul
        (((Real.continuous_exp.comp (continuous_id.div_const 2)).sub
          (Real.continuous_exp.comp (continuous_neg.div_const 2))).measurable.inv))).indicator hS
  have hbf1 : ∀ r, ‖f1 r‖ ≤ C1 := fun r => by
    by_cases hr : r ∈ S
    · simp only [f1, indicator_of_mem hr, Complex.norm_real, Real.norm_eq_abs, abs_inv]
      exact inv_anti₀ hsinh_pos (hdenom_ge hr)
    · simp only [f1, indicator_of_notMem hr, norm_zero]
      exact inv_nonneg.mpr hsinh_pos.le
  have hbf2 : ∀ r, ‖f2 r‖ ≤ C2 := fun r => by
    by_cases hr : r ∈ S
    · simp only [f2, indicator_of_mem hr, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos (Real.exp_pos _), abs_inv]
      have h1 : Real.exp (-r / 2) ≤ Real.exp (B / 2) := by
        apply Real.exp_le_exp.mpr
        have hle := (abs_le.mp (cutSpecBand_bounds hr).2).1
        linarith
      exact mul_le_mul h1 (inv_anti₀ hsinh_pos (hdenom_ge hr))
        (inv_nonneg.mpr (abs_nonneg _)) (Real.exp_pos _).le
    · simp only [f2, indicator_of_notMem hr, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr hsinh_pos.le)
  let F1 := BorelPVM.offDiagOpB E f1 hmf1 hbf1
  let F2 := BorelPVM.offDiagOpB E f2 hmf2 hbf2
  let cutP : OneParticleSpace m hm → OneParticleSpace m hm := fun x => F1 (J.toFun x) + F2 x
  let vPos : OneParticleSpace m hm := cutP u
  let yNeg : OneParticleSpace m hm := cutP (J.toFun u)
  have hR_offDiag (g : ℝ → ℂ) (hmg : Measurable g) {Cg : ℝ} (hCg : ∀ r, ‖g r‖ ≤ Cg)
      (hsupp : ∀ r, r ∉ S → g r = 0) (x : OneParticleSpace m hm) :
      R (BorelPVM.offDiagOpB E g hmg hCg x) = BorelPVM.offDiagOpB E g hmg hCg x := by
    have h1 := BorelPVM.offDiagOpB_proj_left_of E g hmg hCg hS
      ((measurable_const.indicator hS).mul hmg)
      (fun r => by
        by_cases hr : r ∈ S
        · rw [indicator_of_mem hr, one_mul]; exact hCg r
        · rw [indicator_of_notMem hr, zero_mul, norm_zero]; exact (norm_nonneg _).trans (hCg r))
    have hfun : (fun r => S.indicator (fun _ => (1 : ℂ)) r * g r) = g := by
      funext r
      by_cases hr : r ∈ S
      · rw [indicator_of_mem hr, one_mul]
      · rw [indicator_of_notMem hr, zero_mul, hsupp r hr]
    exact congrArg (fun T : OneParticleSpace m hm →L[ℂ] OneParticleSpace m hm => T x)
      (h1.trans (BorelPVM.offDiagOpB_congr E hfun _ _ hmg hCg))
  have hR_cutP (x : OneParticleSpace m hm) : R (cutP x) = cutP x := by
    dsimp only [cutP]
    rw [map_add,
      hR_offDiag f1 hmf1 hbf1 (fun r hr => indicator_of_notMem hr _),
      hR_offDiag f2 hmf2 hbf2 (fun r hr => indicator_of_notMem hr _)]
  have hRvPos : R vPos = vPos := hR_cutP u
  have hRyNeg : R yNeg = yNeg := hR_cutP (J.toFun u)
  have hRJyNeg : R (J.toFun yNeg) = J.toFun yNeg := by
    rw [← cut_antiunitary_proj_symm m hm hS hSymm, hRyNeg]
  have hcutP_mem (x : OneParticleSpace m hm) : cutP x ∈ cutWedgeSubspace m hm := by
    rw [mem_cutWedgeSubspace_iff_halfGraph]
    apply halfGraph_of_proj_Icc_eq E
    intro k
    let Pk := (E.proj (Icc (-(k : ℝ)) k) measurableSet_Icc).toClm
    let hek := PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff k
    have hterm (g g' : ℝ → ℂ) (hmg : Measurable g) (hmg' : Measurable g')
        {Cg Cg' : ℝ} (hbg : ∀ r, ‖g r‖ ≤ Cg) (hbg' : ∀ r, ‖g' r‖ ≤ Cg')
        (hsg : ∀ r, r ∉ S → g r = 0) (hsg' : ∀ r, r ∉ S → g' r = 0)
        (heq : ∀ r ∈ S, (Real.exp (r / 2) : ℂ) * g r = starRingEnd ℂ (g' (-r)))
        (y : OneParticleSpace m hm) :
        Pk (D.calculus hek (BorelPVM.offDiagOpB E g hmg hbg y)) =
          Pk (J.toFun (BorelPVM.offDiagOpB E g' hmg' hbg' (J.toFun y))) := by
      have hL1 := BorelPVM.offDiagOpB_mul E hek g
        hek.continuous.measurable hek.norm_coe_le_norm
        hmg hbg (hmg.mul hek.continuous.measurable)
        (Cp := Cg * ‖hek‖)
        (fun r => by
          rw [norm_mul]
          exact mul_le_mul (hbg r) (hek.norm_coe_le_norm r)
            (norm_nonneg _) ((norm_nonneg _).trans (hbg r)))
      have hmg_hek : Measurable (fun r => (Icc (-(k : ℝ)) k).indicator (fun _ => (1 : ℂ)) r *
          (g r * hek r)) :=
        (measurable_const.indicator measurableSet_Icc).mul (hmg.mul hek.continuous.measurable)
      have hbg_hek : ∀ r, ‖(Icc (-(k : ℝ)) k).indicator (fun _ => (1 : ℂ)) r * (g r * hek r)‖ ≤
          Cg * ‖hek‖ := fun r => by
        by_cases hr : r ∈ Icc (-(k : ℝ)) k
        · rw [indicator_of_mem hr, one_mul, norm_mul]
          exact mul_le_mul (hbg r) (hek.norm_coe_le_norm r)
            (norm_nonneg _) ((norm_nonneg _).trans (hbg r))
        · rw [indicator_of_notMem hr, zero_mul, norm_zero]
          exact mul_nonneg ((norm_nonneg _).trans (hbg r)) (norm_nonneg _)
      have hL2 := BorelPVM.offDiagOpB_proj_left_of E
        (fun r => g r * hek r)
        (hmg.mul hek.continuous.measurable)
        (C := Cg * ‖hek‖)
        (fun r => by
          rw [norm_mul]
          exact mul_le_mul (hbg r) (hek.norm_coe_le_norm r)
            (norm_nonneg _) ((norm_nonneg _).trans (hbg r)))
        measurableSet_Icc hmg_hek hbg_hek
      have hL : Pk (D.calculus hek (BorelPVM.offDiagOpB E g hmg hbg y)) =
          BorelPVM.offDiagOpB E
            (fun r => (Icc (-(k : ℝ)) k).indicator (fun _ => (1 : ℂ)) r *
              (g r * hek r)) hmg_hek hbg_hek y := by
        change (((E.proj (Icc (-(k : ℝ)) k) measurableSet_Icc).toClm).comp
          ((BorelPVM.offDiagOpB E hek hek.continuous.measurable hek.norm_coe_le_norm).comp
            (BorelPVM.offDiagOpB E g hmg hbg))) y = _
        rw [hL1, hL2]
      rw [hL, cut_antiunitary_offDiagOpB, J.involution]
      have hmg'_conj : Measurable (fun r => starRingEnd ℂ (g' (-r))) :=
        Complex.continuous_conj.measurable.comp (hmg'.comp measurable_neg)
      have hbg'_conj : ∀ r, ‖starRingEnd ℂ (g' (-r))‖ ≤ Cg' := fun r => by
        rw [Complex.norm_conj]; exact hbg' (-r)
      have hmg'_ind : Measurable (fun r => (Icc (-(k : ℝ)) k).indicator (fun _ => (1 : ℂ)) r *
          starRingEnd ℂ (g' (-r))) :=
        (measurable_const.indicator measurableSet_Icc).mul hmg'_conj
      have hbg'_ind : ∀ r, ‖(Icc (-(k : ℝ)) k).indicator (fun _ => (1 : ℂ)) r *
          starRingEnd ℂ (g' (-r))‖ ≤ Cg' := fun r => by
        by_cases hr : r ∈ Icc (-(k : ℝ)) k
        · rw [indicator_of_mem hr, one_mul]; exact hbg'_conj r
        · rw [indicator_of_notMem hr, zero_mul, norm_zero]
          exact (norm_nonneg _).trans (hbg' (-r))
      have hR := BorelPVM.offDiagOpB_proj_left_of E
        (fun r => starRingEnd ℂ (g' (-r))) hmg'_conj (C := Cg') hbg'_conj
        measurableSet_Icc hmg'_ind hbg'_ind
      change _ = (((E.proj (Icc (-(k : ℝ)) k) measurableSet_Icc).toClm).comp
        (BorelPVM.offDiagOpB E (fun r => starRingEnd ℂ (g' (-r))) hmg'_conj hbg'_conj)) y
      rw [hR]
      refine congrArg (fun T : OneParticleSpace m hm →L[ℂ] OneParticleSpace m hm => T y)
        (BorelPVM.offDiagOpB_congr E (funext fun r => ?_) hmg_hek hbg_hek hmg'_ind hbg'_ind)
      by_cases hrk : r ∈ Icc (-(k : ℝ)) k
      · simp only [indicator_of_mem hrk, one_mul]
        by_cases hrS : r ∈ S
        · change g r * (Real.exp (min (k : ℝ) r / 2) : ℂ) = starRingEnd ℂ (g' (-r))
          rw [min_eq_right hrk.2, mul_comm]
          exact heq r hrS
        · have hnegS : -r ∉ S := fun h => hrS (by rw [← hSymm]; exact h)
          rw [hsg r hrS, zero_mul, hsg' (-r) hnegS, map_zero]
      · simp only [indicator_of_notMem hrk, zero_mul]
    have heq12 : ∀ r ∈ S, (Real.exp (r / 2) : ℂ) * f1 r = starRingEnd ℂ (f2 (-r)) := by
      intro r hr
      have hneg : -r ∈ S := by rw [← hSymm] at hr; exact hr
      simp only [f1, f2, indicator_of_mem hr, indicator_of_mem hneg, Complex.conj_ofReal,
        ← Complex.ofReal_mul]
      congr 1
      have hneg_r : -(-r) / 2 = r / 2 := by ring
      have hneg_r2 : (-r) / 2 = -r / 2 := by ring
      rw [hneg_r, hneg_r2]
      have hswap : Real.exp (-r / 2) - Real.exp (r / 2) =
          -(Real.exp (r / 2) - Real.exp (-r / 2)) := by ring
      rw [hswap, inv_neg]
      ring
    have heq21 : ∀ r ∈ S, (Real.exp (r / 2) : ℂ) * f2 r = starRingEnd ℂ (f1 (-r)) := by
      intro r hr
      have hneg : -r ∈ S := by rw [← hSymm] at hr; exact hr
      simp only [f1, f2, indicator_of_mem hr, indicator_of_mem hneg, Complex.conj_ofReal,
        ← Complex.ofReal_mul]
      congr 1
      have hneg_r : -(-r) / 2 = r / 2 := by ring
      have hneg_r2 : (-r) / 2 = -r / 2 := by ring
      rw [hneg_r, hneg_r2]
      have hswap : Real.exp (-r / 2) - Real.exp (r / 2) =
          -(Real.exp (r / 2) - Real.exp (-r / 2)) := by ring
      rw [hswap, inv_neg]
      have hexp : Real.exp (r / 2) * Real.exp (-r / 2) = 1 := by
        rw [← Real.exp_add, show r / 2 + -r / 2 = 0 by ring, Real.exp_zero]
      calc Real.exp (r / 2) * (-(Real.exp (-r / 2)) * (Real.exp (r / 2) - Real.exp (-r / 2))⁻¹)
          = -((Real.exp (r / 2) * Real.exp (-r / 2)) *
              (Real.exp (r / 2) - Real.exp (-r / 2))⁻¹) := by ring
        _ = -((Real.exp (r / 2) - Real.exp (-r / 2))⁻¹) := by rw [hexp, one_mul]
    dsimp only [cutP]
    rw [map_add, map_add, J.map_add, map_add]
    have ht1 := hterm f1 f2 hmf1 hmf2 hbf1 hbf2
      (fun r hr => indicator_of_notMem hr _) (fun r hr => indicator_of_notMem hr _)
      heq12 (J.toFun x)
    rw [J.involution] at ht1
    have ht2 := hterm f2 f1 hmf2 hmf1 hbf2 hbf1
      (fun r hr => indicator_of_notMem hr _) (fun r hr => indicator_of_notMem hr _)
      heq21 x
    rw [ht1, ht2, add_comm]
  have hvPos_mem : vPos ∈ cutWedgeSubspace m hm := hcutP_mem u
  have hyNeg_mem : yNeg ∈ cutWedgeSubspace m hm := hcutP_mem (J.toFun u)
  have hsum_eq : vPos + J.toFun yNeg = R u := by
    dsimp only [vPos, yNeg, cutP]
    rw [J.involution, J.map_add, cut_antiunitary_offDiagOpB, cut_antiunitary_offDiagOpB,
      J.involution]
    have hmf1' : Measurable (fun r => starRingEnd ℂ (f1 (-r))) :=
      Complex.continuous_conj.measurable.comp (hmf1.comp measurable_neg)
    have hbf1' : ∀ r, ‖starRingEnd ℂ (f1 (-r))‖ ≤ C1 := fun r => by
      rw [Complex.norm_conj]; exact hbf1 (-r)
    have hadd1 := BorelPVM.offDiagOpB_add E f1 (fun r => starRingEnd ℂ (f1 (-r)))
      (Cf := C1) (Cg := C1) (Cs := C1 + C1) hmf1 hbf1 hmf1' hbf1'
      (hmf1.add hmf1')
      (fun r => (norm_add_le _ _).trans (add_le_add (hbf1 r) (hbf1' r)))
    have hf1_odd : (fun r => f1 r + starRingEnd ℂ (f1 (-r))) = fun _ => (0 : ℂ) := by
      funext r
      by_cases hr : r ∈ S
      · have hneg : -r ∈ S := by rw [← hSymm] at hr; exact hr
        simp only [f1, indicator_of_mem hr, indicator_of_mem hneg, Complex.conj_ofReal,
          ← Complex.ofReal_add]
        have hneg_r : -(-r) / 2 = r / 2 := by ring
        have hneg_r2 : (-r) / 2 = -r / 2 := by ring
        rw [hneg_r, hneg_r2]
        have hswap : Real.exp (-r / 2) - Real.exp (r / 2) =
            -(Real.exp (r / 2) - Real.exp (-r / 2)) := by ring
        rw [hswap, inv_neg, add_neg_cancel, Complex.ofReal_zero]
      · have hneg : -r ∉ S := fun h => hr (by rw [← hSymm]; exact h)
        simp [f1, indicator_of_notMem hr, indicator_of_notMem hneg]
    have hzero1 : F1 (J.toFun u) +
        BorelPVM.offDiagOpB E (fun r => starRingEnd ℂ (f1 (-r))) hmf1' hbf1' (J.toFun u) = 0 := by
      have heq := congrArg (fun T : OneParticleSpace m hm →L[ℂ] OneParticleSpace m hm => T (J.toFun u))
        (hadd1.symm.trans ((BorelPVM.offDiagOpB_congr E hf1_odd _ _ measurable_const
          (C₂ := 0) (fun _ => by simp)).trans
          (BorelPVM.offDiagOpB_zero E (C := 0) measurable_const (fun _ => by simp))))
      exact heq
    have hmf2' : Measurable (fun r => starRingEnd ℂ (f2 (-r))) :=
      Complex.continuous_conj.measurable.comp (hmf2.comp measurable_neg)
    have hbf2' : ∀ r, ‖starRingEnd ℂ (f2 (-r))‖ ≤ C2 := fun r => by
      rw [Complex.norm_conj]; exact hbf2 (-r)
    have hadd2 := BorelPVM.offDiagOpB_add E f2 (fun r => starRingEnd ℂ (f2 (-r)))
      (Cf := C2) (Cg := C2) (Cs := C2 + C2) hmf2 hbf2 hmf2' hbf2'
      (hmf2.add hmf2')
      (fun r => (norm_add_le _ _).trans (add_le_add (hbf2 r) (hbf2' r)))
    have hf2_sum : (fun r => f2 r + starRingEnd ℂ (f2 (-r))) = S.indicator (fun _ => (1 : ℂ)) := by
      funext r
      by_cases hr : r ∈ S
      · have hneg : -r ∈ S := by rw [← hSymm] at hr; exact hr
        simp only [f2, indicator_of_mem hr, indicator_of_mem hneg, Complex.conj_ofReal,
          ← Complex.ofReal_add]
        have hneg_r : -(-r) / 2 = r / 2 := by ring
        have hneg_r2 : (-r) / 2 = -r / 2 := by ring
        rw [hneg_r, hneg_r2]
        have hswap : Real.exp (-r / 2) - Real.exp (r / 2) =
            -(Real.exp (r / 2) - Real.exp (-r / 2)) := by ring
        rw [hswap, inv_neg]
        have hd : Real.exp (r / 2) - Real.exp (-r / 2) ≠ 0 := hdenom_ne hr
        have h1 : -(Real.exp (-r / 2)) * (Real.exp (r / 2) - Real.exp (-r / 2))⁻¹ +
            -(Real.exp (r / 2)) * -(Real.exp (r / 2) - Real.exp (-r / 2))⁻¹ = 1 := by
          calc -(Real.exp (-r / 2)) * (Real.exp (r / 2) - Real.exp (-r / 2))⁻¹ +
                -(Real.exp (r / 2)) * -(Real.exp (r / 2) - Real.exp (-r / 2))⁻¹
              = (Real.exp (r / 2) - Real.exp (-r / 2)) *
                  (Real.exp (r / 2) - Real.exp (-r / 2))⁻¹ := by ring
            _ = 1 := mul_inv_cancel₀ hd
        rw [h1, Complex.ofReal_one]
      · have hneg : -r ∉ S := fun h => hr (by rw [← hSymm]; exact h)
        simp [f2, indicator_of_notMem hr, indicator_of_notMem hneg]
    have hone2 : F2 u +
        BorelPVM.offDiagOpB E (fun r => starRingEnd ℂ (f2 (-r))) hmf2' hbf2' u = R u := by
      have heq := congrArg (fun T : OneParticleSpace m hm →L[ℂ] OneParticleSpace m hm => T u)
        (hadd2.symm.trans ((BorelPVM.offDiagOpB_congr E hf2_sum _ _ (measurable_const.indicator hS)
          (C₂ := 1) (fun r => by by_cases hr : r ∈ S <;> simp [indicator_of_mem, indicator_of_notMem, hr])).trans
          (BorelPVM.offDiagOpB_indicator E hS (C := 1) _ _)))
      exact heq
    calc F1 (J.toFun u) + F2 u +
          (BorelPVM.offDiagOpB E (fun r => starRingEnd ℂ (f1 (-r))) hmf1' hbf1' (J.toFun u) +
            BorelPVM.offDiagOpB E (fun r => starRingEnd ℂ (f2 (-r))) hmf2' hbf2' u)
        = (F1 (J.toFun u) +
            BorelPVM.offDiagOpB E (fun r => starRingEnd ℂ (f1 (-r))) hmf1' hbf1' (J.toFun u)) +
          (F2 u +
            BorelPVM.offDiagOpB E (fun r => starRingEnd ℂ (f2 (-r))) hmf2' hbf2' u) := by abel
      _ = 0 + R u := by rw [hzero1, hone2]
      _ = R u := zero_add _
  let kFn : ℝ → ℂ := S.indicator (fun r => Complex.I * (r : ℂ))
  have hmk : Measurable kFn :=
    (measurable_const.mul Complex.continuous_ofReal.measurable).indicator hS
  have hbk : ∀ r, ‖kFn r‖ ≤ B := fun r => by
    by_cases hr : r ∈ S
    · simp only [kFn, indicator_of_mem hr, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      exact (cutSpecBand_bounds hr).2
    · simp only [kFn, indicator_of_notMem hr, norm_zero]
      dsimp [B]; positivity
  let KS := BorelPVM.offDiagOpB E kFn hmk hbk
  have hKS_J (x : OneParticleSpace m hm) : J.toFun (KS x) = KS (J.toFun x) := by
    dsimp only [KS]
    rw [cut_antiunitary_offDiagOpB]
    have hfun : (fun r => starRingEnd ℂ (kFn (-r))) = kFn := by
      funext r
      by_cases hr : r ∈ S
      · have hneg : -r ∈ S := by rw [← hSymm] at hr; exact hr
        simp only [kFn, indicator_of_mem hr, indicator_of_mem hneg, map_mul, Complex.conj_I,
          Complex.ofReal_neg, map_neg, Complex.conj_ofReal, neg_mul, mul_neg, neg_neg]
      · have hneg : -r ∉ S := fun h => hr (by rw [← hSymm]; exact h)
        simp [kFn, indicator_of_notMem hr, indicator_of_notMem hneg]
    exact congrArg (fun T : OneParticleSpace m hm →L[ℂ] OneParticleSpace m hm => T (J.toFun x))
      (BorelPVM.offDiagOpB_congr E hfun _ _ hmk hbk)
  have hKS_mem {x : OneParticleSpace m hm} (hx : x ∈ cutWedgeSubspace m hm) :
      KS x ∈ cutWedgeSubspace m hm := by
    rw [mem_cutWedgeSubspace_iff_halfGraph]
    apply halfGraph_of_proj_Icc_eq E
    intro k
    let hek := PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff k
    rw [hKS_J]
    have hcommP (y : OneParticleSpace m hm) :
        (E.proj (Icc (-(k : ℝ)) k) measurableSet_Icc).toClm (KS y) =
          KS ((E.proj (Icc (-(k : ℝ)) k) measurableSet_Icc).toClm y) := by
      change (((E.proj (Icc (-(k : ℝ)) k) measurableSet_Icc).toClm).comp
        (BorelPVM.offDiagOpB E kFn hmk hbk)) y =
        ((BorelPVM.offDiagOpB E kFn hmk hbk).comp
          (E.proj (Icc (-(k : ℝ)) k) measurableSet_Icc).toClm) y
      exact congrArg (fun T : OneParticleSpace m hm →L[ℂ] OneParticleSpace m hm => T y)
        (BorelPVM.offDiagOpB_commutes_proj E kFn hmk hbk
          (measurableSet_Icc (a := -(k : ℝ)) (b := (k : ℝ))))
    have hcommH : KS (D.calculus hek x) = D.calculus hek (KS x) := by
      change ((BorelPVM.offDiagOpB E kFn hmk hbk).comp
        (BorelPVM.offDiagOpB E hek hek.continuous.measurable hek.norm_coe_le_norm)) x =
        ((BorelPVM.offDiagOpB E hek hek.continuous.measurable hek.norm_coe_le_norm).comp
          (BorelPVM.offDiagOpB E kFn hmk hbk)) x
      exact congrArg (fun T : OneParticleSpace m hm →L[ℂ] OneParticleSpace m hm => T x)
        (BorelPVM.offDiagOpB_comm E kFn hek hmk hbk hek.continuous.measurable hek.norm_coe_le_norm)
    rw [hcommP (J.toFun x), halfGraph_proj_Icc_eq E (mem_cutWedgeSubspace_halfGraph m hm hx) k,
      ← hcommP, hcommH]
  have hd_vPos : HasDerivAt (fun t : ℝ => ((BorelPVM.stoneGroupB E).U t).toClm vPos) (KS vPos) 0 :=
    cutSpecBand_hasDerivAt_boost E n hRvPos
  have hd_vNeg : HasDerivAt (fun t : ℝ => ((BorelPVM.stoneGroupB E).U t).toClm (J.toFun yNeg))
      (KS (J.toFun yNeg)) 0 :=
    cutSpecBand_hasDerivAt_boost E n hRJyNeg
  have hd_sum1 : HasDerivAt (fun t : ℝ => ((BorelPVM.stoneGroupB E).U t).toClm (R u))
      (KS vPos + KS (J.toFun yNeg)) 0 := by
    have h := hd_vPos.add hd_vNeg
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    dsimp only [Pi.add_apply]
    rw [← map_add, hsum_eq]
  have hd_sum2 : HasDerivAt (fun t : ℝ => ((BorelPVM.stoneGroupB E).U t).toClm (R u))
      (R wPos + J.toFun (R zNeg)) 0 := by
    have h := (R.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 hderiv
    change HasDerivAt (fun t : ℝ => R (((BorelPVM.stoneGroupB E).U t).toClm u))
      (R (wPos + J.toFun zNeg)) 0 at h
    have hfun : (fun t : ℝ => R (((BorelPVM.stoneGroupB E).U t).toClm u)) =
        fun t => ((BorelPVM.stoneGroupB E).U t).toClm (R u) := by
      funext t
      rw [BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB]
      exact congrArg (fun T : OneParticleSpace m hm →L[ℂ] OneParticleSpace m hm => T u)
        (BorelPVM.offDiagOpB_commutes_proj E (expFun t) (expFun_measurable t)
          (C := 1) (cutExpFun_norm_le_one t) hS)
    rw [hfun, map_add, ← cut_antiunitary_proj_symm m hm hS hSymm] at h
    exact h
  have huniq : KS vPos + KS (J.toFun yNeg) = R wPos + J.toFun (R zNeg) := hd_sum1.unique hd_sum2
  let d : OneParticleSpace m hm := KS vPos - R wPos
  have hd_eq2 : d = J.toFun (R zNeg - KS yNeg) := by
    dsimp only [d]
    rw [J.map_sub, hKS_J]
    exact sub_eq_iff_eq_add.mpr (by
      calc KS vPos = (KS vPos + KS (J.toFun yNeg)) - KS (J.toFun yNeg) := by abel
        _ = (R wPos + J.toFun (R zNeg)) - KS (J.toFun yNeg) := by rw [huniq]
        _ = J.toFun (R zNeg) - KS (J.toFun yNeg) + R wPos := by abel)
  have hd_mem : d ∈ cutWedgeSubspace m hm :=
    (cutWedgeSubspace m hm).sub_mem (hKS_mem hvPos_mem)
      (cutSpecBand_mem_cutWedgeSubspace_proj m hm n hwPos)
  have hJd_mem : J.toFun d ∈ cutWedgeSubspace m hm := by
    rw [hd_eq2, J.involution]
    exact (cutWedgeSubspace m hm).sub_mem
      (cutSpecBand_mem_cutWedgeSubspace_proj m hm n hzNeg) (hKS_mem hyNeg_mem)
  have hRd : R d = d := by
    dsimp only [d]
    have hRR : R (R wPos) = R wPos :=
      congrArg (fun T : OneParticleSpace m hm →L[ℂ] OneParticleSpace m hm => T wPos)
        (E.proj S hS).idempotent
    rw [map_sub, hR_offDiag kFn hmk hbk (fun r hr => indicator_of_notMem hr _), hRR]
  have hRJd : R (J.toFun d) = J.toFun d := by
    rw [← cut_antiunitary_proj_symm m hm hS hSymm, hRd]
  have hd_zero : d = 0 := by
    let M : ℕ := n + 1
    let heM := PhysProof.ModularTheory.BoundedRecovery.halfExponentialCutoff M
    have hsub : S ⊆ Icc (-(M : ℝ)) M := fun r hr => by
      have hab := (cutSpecBand_bounds hr).2
      have hMB : B = (M : ℝ) := by dsimp [B, M]; push_cast; rfl
      rw [← hMB]
      exact abs_le.mp hab
    have hPM_R (x : OneParticleSpace m hm) :
        (E.proj (Icc (-(M : ℝ)) M) measurableSet_Icc).toClm (R x) = R x := by
      have h1 := BorelPVM.offDiagOpB_proj_left_of E (S.indicator (fun _ => (1 : ℂ)))
        (measurable_const.indicator hS)
        (C := 1) (fun r => by by_cases hr : r ∈ S <;> simp [indicator_of_mem, indicator_of_notMem, hr])
        measurableSet_Icc
        ((measurable_const.indicator measurableSet_Icc).mul (measurable_const.indicator hS))
        (fun r => by
          by_cases hr : r ∈ Icc (-(M : ℝ)) M
          · rw [indicator_of_mem hr, one_mul]
            by_cases hrS : r ∈ S <;> simp [indicator_of_mem, indicator_of_notMem, hrS]
          · rw [indicator_of_notMem hr, zero_mul, norm_zero]; exact zero_le_one)
      have hfun : (fun r => (Icc (-(M : ℝ)) M).indicator (fun _ => (1 : ℂ)) r *
            S.indicator (fun _ => (1 : ℂ)) r) = S.indicator (fun _ => (1 : ℂ)) := by
        funext r
        by_cases hr : r ∈ S
        · rw [indicator_of_mem hr, indicator_of_mem (hsub hr), one_mul]
        · rw [indicator_of_notMem hr, mul_zero]
      have hcomp := h1.trans ((BorelPVM.offDiagOpB_congr E hfun _ _ (measurable_const.indicator hS)
        (C₂ := 1) (fun r => by by_cases hr : r ∈ S <;> simp [indicator_of_mem, indicator_of_notMem, hr])).trans
        (BorelPVM.offDiagOpB_indicator E hS (C := 1) _ _))
      rw [BorelPVM.offDiagOpB_indicator E hS (C := 1) _ _] at hcomp
      exact congrArg (fun T : OneParticleSpace m hm →L[ℂ] OneParticleSpace m hm => T x) hcomp
    let eHalf : ℝ → ℂ := S.indicator (fun r => (Real.exp (r / 2) : ℂ))
    have hmeH : Measurable eHalf :=
      (Complex.continuous_ofReal.measurable.comp
        (Real.continuous_exp.comp (continuous_id.div_const 2)).measurable).indicator hS
    have hbeH : ∀ r, ‖eHalf r‖ ≤ Real.exp (B / 2) := fun r => by
      by_cases hr : r ∈ S
      · simp only [eHalf, indicator_of_mem hr, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (cutSpecBand_bounds hr).2).2])
      · simp only [eHalf, indicator_of_notMem hr, norm_zero]
        exact (Real.exp_pos _).le
    have hhalf_act {x : OneParticleSpace m hm} (hx : x ∈ cutWedgeSubspace m hm) (hRx : R x = x) :
        J.toFun x = BorelPVM.offDiagOpB E eHalf hmeH hbeH x := by
      have hRJx : R (J.toFun x) = J.toFun x := by
        rw [← cut_antiunitary_proj_symm m hm hS hSymm, hRx]
      have h1 : J.toFun x = (E.proj (Icc (-(M : ℝ)) M) measurableSet_Icc).toClm (J.toFun x) := by
        rw [← hRJx, hPM_R]
      rw [h1, halfGraph_proj_Icc_eq E (mem_cutWedgeSubspace_halfGraph m hm hx) M, ← hRx]
      have h2 := BorelPVM.offDiagOpB_proj_right_of E heM
        heM.continuous.measurable heM.norm_coe_le_norm hS
        ((measurable_const.indicator hS).mul heM.continuous.measurable)
        (fun r => by
          by_cases hr : r ∈ S
          · rw [indicator_of_mem hr, one_mul]; exact heM.norm_coe_le_norm r
          · rw [indicator_of_notMem hr, zero_mul, norm_zero]; exact norm_nonneg _)
      have h3 : (D.calculus heM) (R x) = BorelPVM.offDiagOpB E eHalf hmeH hbeH x := by
        change ((BorelPVM.offDiagOpB E heM heM.continuous.measurable heM.norm_coe_le_norm).comp
          (E.proj S hS).toClm) x = _
        rw [h2]
        refine congrArg (fun T : OneParticleSpace m hm →L[ℂ] OneParticleSpace m hm => T x)
          (BorelPVM.offDiagOpB_congr E (funext fun r => ?_) _ _ hmeH hbeH)
        by_cases hr : r ∈ S
        · simp only [eHalf, indicator_of_mem hr, one_mul]
          change (Real.exp (min (M : ℝ) r / 2) : ℂ) = (Real.exp (r / 2) : ℂ)
          have hle : r ≤ (M : ℝ) := (hsub hr).2
          rw [min_eq_right hle]
        · simp [eHalf, indicator_of_notMem hr]
      rw [h3, ← hR_offDiag eHalf hmeH hbeH (fun r hr => indicator_of_notMem hr _), hPM_R,
        hR_offDiag eHalf hmeH hbeH (fun r hr => indicator_of_notMem hr _), hRx]
    have hJd_eq := hhalf_act hd_mem hRd
    have hd_eq_e : d = BorelPVM.offDiagOpB E eHalf hmeH hbeH (J.toFun d) := by
      have h := hhalf_act hJd_mem hRJd
      rwa [J.involution] at h
    rw [hJd_eq] at hd_eq_e
    have hmeH2 : Measurable (fun r => eHalf r * eHalf r) := hmeH.mul hmeH
    have hbeH2 : ∀ r, ‖eHalf r * eHalf r‖ ≤ Real.exp (B / 2) * Real.exp (B / 2) := fun r => by
      rw [norm_mul]
      exact mul_le_mul (hbeH r) (hbeH r) (norm_nonneg _) (Real.exp_pos _).le
    have hmul_e := BorelPVM.offDiagOpB_mul E eHalf eHalf hmeH hbeH hmeH hbeH hmeH2
      (Cp := Real.exp (B / 2) * Real.exp (B / 2)) hbeH2
    let eFull : ℝ → ℂ := S.indicator (fun r => ((Real.exp r - 1 : ℝ) : ℂ))
    have hmeF : Measurable eFull :=
      (Complex.continuous_ofReal.measurable.comp
        (Real.continuous_exp.sub continuous_const).measurable).indicator hS
    have hbeF : ∀ r, ‖eFull r‖ ≤ Real.exp B + 1 := fun r => by
      by_cases hr : r ∈ S
      · simp only [eFull, indicator_of_mem hr, Complex.norm_real, Real.norm_eq_abs]
        have hle : Real.exp r ≤ Real.exp B :=
          Real.exp_le_exp.mpr (abs_le.mp (cutSpecBand_bounds hr).2).2
        have hpos : 0 < Real.exp r := Real.exp_pos r
        have h1 : |Real.exp r - 1| ≤ Real.exp r + 1 := by
          rw [abs_le]; constructor <;> linarith
        linarith
      · simp only [eFull, indicator_of_notMem hr, norm_zero]
        positivity
    have heFull_zero : BorelPVM.offDiagOpB E eFull hmeF hbeF d = 0 := by
      have hsq : BorelPVM.offDiagOpB E (fun r => eHalf r * eHalf r) hmeH2 hbeH2 d = d := by
        have h1 := congrArg (fun T : OneParticleSpace m hm →L[ℂ] OneParticleSpace m hm => T d) hmul_e
        change (BorelPVM.offDiagOpB E eHalf hmeH hbeH)
            ((BorelPVM.offDiagOpB E eHalf hmeH hbeH) d) =
          BorelPVM.offDiagOpB E (fun r => eHalf r * eHalf r) hmeH2 hbeH2 d at h1
        exact h1.symm.trans hd_eq_e.symm
      have hsub_op := BorelPVM.offDiagOpB_sub E (fun r => eHalf r * eHalf r)
        (S.indicator (fun _ => (1 : ℂ)))
        (Cf := Real.exp (B / 2) * Real.exp (B / 2)) (Cg := 1)
        (Cs := Real.exp (B / 2) * Real.exp (B / 2) + 1) hmeH2 hbeH2
        (measurable_const.indicator hS)
        (fun r => by by_cases hr : r ∈ S <;> simp [indicator_of_mem, indicator_of_notMem, hr])
        (hmeH2.sub (measurable_const.indicator hS))
        (fun r => (norm_sub_le _ _).trans (add_le_add (hbeH2 r)
          (by by_cases hr : r ∈ S <;> simp [indicator_of_mem, indicator_of_notMem, hr])))
      have hfun : (fun r => eHalf r * eHalf r - S.indicator (fun _ => (1 : ℂ)) r) = eFull := by
        funext r
        by_cases hr : r ∈ S
        · simp only [eHalf, eFull, indicator_of_mem hr, ← Complex.ofReal_mul, ← Real.exp_add,
            add_halves, ← Complex.ofReal_one, ← Complex.ofReal_sub]
        · simp [eHalf, eFull, indicator_of_notMem hr]
      have h1 := congrArg (fun T : OneParticleSpace m hm →L[ℂ] OneParticleSpace m hm => T d)
        (hsub_op.symm.trans (BorelPVM.offDiagOpB_congr E hfun _ _ hmeF hbeF))
      change BorelPVM.offDiagOpB E (fun r => eHalf r * eHalf r) hmeH2 hbeH2 d -
          BorelPVM.offDiagOpB E (S.indicator (fun _ => (1 : ℂ))) _ _ d =
        BorelPVM.offDiagOpB E eFull hmeF hbeF d at h1
      rw [BorelPVM.offDiagOpB_indicator E hS (C := 1) _ _, hsq, hRd, sub_self] at h1
      exact h1.symm
    let eGap : ℝ := min (Real.exp a - 1) (1 - Real.exp (-a))
    have heGap_pos : 0 < eGap := by
      dsimp [eGap]
      exact lt_min (sub_pos.mpr (Real.one_lt_exp_iff.mpr ha_pos))
        (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha_pos)))
    have hexp_sub_ge {r : ℝ} (hr : r ∈ S) : eGap ≤ |Real.exp r - 1| := by
      have hab := (cutSpecBand_bounds hr).1
      rcases le_or_gt 0 r with hpos | hneg
      · have har : a ≤ r := by rwa [abs_of_nonneg hpos] at hab
        have h1 : Real.exp a ≤ Real.exp r := Real.exp_le_exp.mpr har
        have h2 : 1 < Real.exp a := Real.one_lt_exp_iff.mpr ha_pos
        rw [abs_of_pos (by linarith)]
        exact (min_le_left _ _).trans (by linarith)
      · have har : a ≤ -r := by rwa [abs_of_neg hneg] at hab
        have h1 : Real.exp r ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha_pos)
        rw [abs_of_neg (by linarith)]
        exact (min_le_right _ _).trans (by linarith)
    let eInv : ℝ → ℂ := S.indicator (fun r => (((Real.exp r - 1)⁻¹ : ℝ) : ℂ))
    have hmeI : Measurable eInv :=
      (Complex.continuous_ofReal.measurable.comp
        ((Real.continuous_exp.sub continuous_const).measurable.inv)).indicator hS
    have hbeI : ∀ r, ‖eInv r‖ ≤ eGap⁻¹ := fun r => by
      by_cases hr : r ∈ S
      · simp only [eInv, indicator_of_mem hr, Complex.norm_real, Real.norm_eq_abs, abs_inv]
        exact inv_anti₀ heGap_pos (hexp_sub_ge hr)
      · simp only [eInv, indicator_of_notMem hr, norm_zero]
        exact inv_nonneg.mpr heGap_pos.le
    have hmul_inv := BorelPVM.offDiagOpB_mul E eInv eFull hmeI hbeI hmeF hbeF (hmeF.mul hmeI)
      (Cp := (Real.exp B + 1) * eGap⁻¹)
      (fun r => by
        rw [norm_mul]
        exact mul_le_mul (hbeF r) (hbeI r) (norm_nonneg _) (by positivity))
    have hfun_inv : (fun r => eFull r * eInv r) = S.indicator (fun _ => (1 : ℂ)) := by
      funext r
      by_cases hr : r ∈ S
      · simp only [eFull, eInv, indicator_of_mem hr, ← Complex.ofReal_mul]
        have hne : Real.exp r - 1 ≠ 0 := by
          intro h0; have := hexp_sub_ge hr; rw [h0, abs_zero] at this; linarith
        rw [mul_inv_cancel₀ hne, Complex.ofReal_one]
      · simp [eFull, eInv, indicator_of_notMem hr]
    have hRd0 : R d = 0 := by
      have h1 := congrArg (fun T : OneParticleSpace m hm →L[ℂ] OneParticleSpace m hm => T d)
        (hmul_inv.trans ((BorelPVM.offDiagOpB_congr E hfun_inv _ _ (measurable_const.indicator hS)
          (C₂ := 1) (fun r => by by_cases hr : r ∈ S <;> simp [indicator_of_mem, indicator_of_notMem, hr])).trans
          (BorelPVM.offDiagOpB_indicator E hS (C := 1) _ _)))
      change (BorelPVM.offDiagOpB E eInv hmeI hbeI) (BorelPVM.offDiagOpB E eFull hmeF hbeF d) = R d at h1
      rw [heFull_zero, map_zero] at h1
      exact h1.symm
    exact hRd.symm.trans hRd0
  have hKS_eq : KS vPos = R wPos := sub_eq_zero.mp hd_zero
  refine ⟨vPos, yNeg, hvPos_mem, hyNeg_mem, hsum_eq, ?_⟩
  rwa [hKS_eq] at hd_vPos

private theorem cutSegalWeyl_boost_characteristic (m : ℝ) (hm : 0 < m)
    (v : OneParticleSpace m hm) (t : ℝ) :
    let ψ := cutSegalWeyl m hm v 1 (cutVacS m hm)
    inner ℂ ψ (((BorelPVM.stoneGroupB (fockBoostPVM m hm)).U t).toClm ψ) =
      Complex.exp
        (inner ℂ v (((BorelPVM.stoneGroupB (cutOneParticleBoostPVM m hm)).U t).toClm v) -
          ((‖v‖ ^ 2 : ℝ) : ℂ)) := by
  intro ψ
  rw [stoneGroupB_fockBoostPVM, stoneGroupB_cutOneParticleBoostPVM]
  have hψ : ψ = Complex.exp ((-(‖v‖ ^ 2 / 2) : ℝ)) • cutExpVecS m hm (Complex.I • v) := by
    change cutSegalWeyl m hm v 1 (cutVacS m hm) = _
    rw [← cutExpVecS_zero m hm, cutSegalWeyl_expVecS]
    simp only [one_pow, one_div, Complex.ofReal_one, mul_one, inner_zero_right, mul_zero,
      add_zero, zero_add]
    congr 1
    congr 1
    congr 1
    ring
  change inner ℂ ψ (poincare m hm (cutBoostPoinc (-2 * Real.pi * t)) ψ) = _
  rw [hψ, map_smul, inner_smul_left, inner_smul_right]
  change (starRingEnd ℂ) (Complex.exp ((-(‖v‖ ^ 2 / 2) : ℝ))) *
      (Complex.exp ((-(‖v‖ ^ 2 / 2) : ℝ)) *
        inner ℂ (cutExpVecS m hm (Complex.I • v))
          (secondQuantization _ (poincareOneParticle m hm (cutBoostPoinc (-2 * Real.pi * t)))
            (cutExpVecS m hm (Complex.I • v)))) = _
  have h2q : secondQuantization _ (poincareOneParticle m hm (cutBoostPoinc (-2 * Real.pi * t)))
      (cutExpVecS m hm (Complex.I • v)) =
      cutExpVecS m hm (Complex.I • poincareOneParticle m hm (cutBoostPoinc (-2 * Real.pi * t)) v) := by
    change secondQuantization _ (poincareOneParticle m hm (cutBoostPoinc (-2 * Real.pi * t)))
      (expVec (Complex.I • v)) = _
    rw [secondQuantization_expVec, map_smul]
    rfl
  rw [h2q, cutInner_expVecS, inner_smul_left,
    inner_smul_right, Complex.conj_I, ← Complex.exp_conj, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hIi : (-Complex.I) * (Complex.I * inner ℂ v
      (poincareOneParticle m hm (cutBoostPoinc (-2 * Real.pi * t)) v)) =
      inner ℂ v (poincareOneParticle m hm (cutBoostPoinc (-2 * Real.pi * t)) v) := by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  rw [hIi]
  change ((-(‖v‖ ^ 2 / 2) : ℝ) : ℂ) + ((-(‖v‖ ^ 2 / 2) : ℝ) : ℂ) +
      inner ℂ v (poincareOneParticle m hm (cutBoostPoinc (-2 * Real.pi * t)) v) =
    inner ℂ v (poincareOneParticle m hm (cutBoostPoinc (-2 * Real.pi * t)) v) -
      ((‖v‖ ^ 2 : ℝ) : ℂ)
  push_cast
  ring

private theorem cutSegalWeyl_boost_moments (m : ℝ) (hm : 0 < m)
    {v dv : OneParticleSpace m hm}
    (hdv : HasDerivAt
      (fun t : ℝ => ((BorelPVM.stoneGroupB (cutOneParticleBoostPVM m hm)).U t).toClm v) dv 0) :
    let ψ := cutSegalWeyl m hm v 1 (cutVacS m hm)
    let μ := BorelPVM.scalarPVMMeasureB (fockBoostPVM m hm) ψ
    ∃ hdom : ψ ∈ (fockBoostGroup m hm).generator.domain,
      Integrable (fun s : ℝ => s) μ ∧
      Integrable (fun s : ℝ => s ^ 2) μ ∧
      -(inner ℂ ψ ((fockBoostGroup m hm).generator.toFun ⟨ψ, hdom⟩)).re = -(inner ℂ v dv).im ∧
      (∫ s : ℝ, s ∂μ) = (inner ℂ v dv).im ∧
      (∫ s : ℝ, s ^ 2 ∂μ) ≤ ‖dv‖ ^ 2 + (inner ℂ v dv).im ^ 2 := by
  intro ψ μ
  let E1 := cutOneParticleBoostPVM m hm
  let U1 : ℝ → OneParticleSpace m hm →L[ℂ] OneParticleSpace m hm :=
    fun t => ((BorelPVM.stoneGroupB E1).U t).toClm
  have hU1_mul (s t : ℝ) (x : OneParticleSpace m hm) : U1 (s + t) x = U1 s (U1 t x) := by
    dsimp only [U1]
    rw [(BorelPVM.stoneGroupB E1).map_add]
    rfl
  have hU1_zero (x : OneParticleSpace m hm) : U1 0 x = x := by
    dsimp only [U1]
    rw [(BorelPVM.stoneGroupB E1).map_zero]
    rfl
  have hU1_inner (s : ℝ) (x y : OneParticleSpace m hm) : inner ℂ (U1 s x) (U1 s y) = inner ℂ x y :=
    ((BorelPVM.stoneGroupB E1).U s).inner_preserving x y
  have hU1_norm (s : ℝ) (x : OneParticleSpace m hm) : ‖U1 s x‖ = ‖x‖ :=
    ((BorelPVM.stoneGroupB E1).U s).norm_apply x
  have hU1_deriv (t : ℝ) : HasDerivAt (fun s : ℝ => U1 s v) (U1 t dv) t := by
    have hlin : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
    have h0' : HasDerivAt (fun s : ℝ => U1 s v) dv (t - t) := by
      simpa only [sub_self] using hdv
    have h1 : HasDerivAt (fun s : ℝ => U1 (s - t) v) dv t := by
      have hs := HasDerivAt.scomp (h := fun s : ℝ => s - t) t h0' hlin
      change HasDerivAt (fun s : ℝ => U1 (s - t) v) ((1 : ℝ) • dv) t at hs
      rwa [one_smul] at hs
    have hcomp := ((U1 t).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h1
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    dsimp only [Function.comp_def]
    rw [← hU1_mul, add_sub_cancel]
  let α : ℝ → ℂ := fun t => inner ℂ v (U1 t v)
  let α' : ℝ → ℂ := fun t => inner ℂ v (U1 t dv)
  have hα_deriv (t : ℝ) : HasDerivAt α (α' t) t :=
    ((innerSL ℂ v).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hU1_deriv t)
  have hα'_eq (t : ℝ) : α' t = inner ℂ (U1 (-t) v) dv := by
    dsimp only [α']
    rw [← hU1_inner (-t) v (U1 t dv), ← hU1_mul, neg_add_cancel, hU1_zero]
  have hα'_deriv0 : HasDerivAt α' (inner ℂ (-dv) dv) 0 := by
    have hfun : α' = fun t => (starRingEnd ℂ) (inner ℂ dv (U1 (-t) v)) := by
      funext t
      rw [hα'_eq t, inner_conj_symm]
    rw [hfun]
    have hneg : HasDerivAt (fun s : ℝ => U1 (-s) v) (-dv) 0 := by
      have h0' : HasDerivAt (fun s : ℝ => U1 s v) (U1 0 dv) (-0) := by
        simpa only [neg_zero] using hU1_deriv 0
      have h1 := h0'.scomp 0 (hasDerivAt_neg (0 : ℝ))
      change HasDerivAt (fun s : ℝ => U1 (-s) v) ((-1 : ℝ) • U1 0 dv) 0 at h1
      rwa [hU1_zero, neg_one_smul] at h1
    have hinner := ((innerSL ℂ dv).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 hneg
    have hconj := (Complex.conjCLE.hasFDerivAt).comp_hasDerivAt 0 hinner
    refine hconj.congr_deriv ?_
    change (starRingEnd ℂ) (inner ℂ dv (-dv)) = inner ℂ (-dv) dv
    exact inner_conj_symm (-dv) dv
  have hre_vdv : (inner ℂ v dv).re = 0 := by
    have hconst : HasDerivAt (fun t : ℝ => (inner ℂ (U1 t v) (U1 t v)).re) 0 0 := by
      have heq : (fun t : ℝ => (inner ℂ (U1 t v) (U1 t v)).re) = fun _ => ‖v‖ ^ 2 := by
        funext t
        change RCLike.re (inner ℂ (U1 t v) (U1 t v)) = ‖v‖ ^ 2
        rw [inner_self_eq_norm_sq, hU1_norm]
      rw [heq]
      exact hasDerivAt_const 0 (‖v‖ ^ 2)
    have hprod : HasDerivAt (fun t : ℝ => (inner ℂ (U1 t v) (U1 t v)).re)
        (2 * (inner ℂ v dv).re) 0 := by
      let : InnerProductSpace ℝ (OneParticleSpace m hm) := InnerProductSpace.complexToReal
      have h1 : HasDerivAt (fun t : ℝ => inner ℝ (U1 t v) (U1 t v))
          (inner ℝ (U1 0 v) (U1 0 dv) + inner ℝ (U1 0 dv) (U1 0 v)) 0 :=
        (hU1_deriv 0).inner ℝ (hU1_deriv 0)
      refine h1.congr_deriv ?_
      change (inner ℂ (U1 0 v) (U1 0 dv)).re + (inner ℂ (U1 0 dv) (U1 0 v)).re =
        2 * (inner ℂ v dv).re
      rw [hU1_zero, hU1_zero]
      have hsym : (inner ℂ dv v).re = (inner ℂ v dv).re := inner_re_symm (𝕜 := ℂ) dv v
      linarith
    linarith [hconst.unique hprod]
  let φ : ℝ → ℂ := fun t => Complex.exp (α t - ((‖v‖ ^ 2 : ℝ) : ℂ))
  let φ' : ℝ → ℂ := fun t => φ t * α' t
  have hφ_eq (t : ℝ) :
      inner ℂ ψ (((BorelPVM.stoneGroupB (fockBoostPVM m hm)).U t).toClm ψ) = φ t :=
    cutSegalWeyl_boost_characteristic m hm v t
  have hφ_deriv (t : ℝ) : HasDerivAt φ (φ' t) t :=
    ((hα_deriv t).sub_const ((‖v‖ ^ 2 : ℝ) : ℂ)).cexp
  have hφ0 : φ 0 = 1 := by
    dsimp only [φ, α]
    rw [hU1_zero, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    change Complex.exp (((‖v‖ : ℂ) ^ 2) - ((‖v‖ : ℂ) ^ 2)) = 1
    rw [sub_self, Complex.exp_zero]
  have hφ'0 : φ' 0 = inner ℂ v dv := by
    dsimp only [φ', α']
    rw [hφ0, one_mul, hU1_zero]
  have hφ'0_re : (φ' 0).re = 0 := by rw [hφ'0]; exact hre_vdv
  have hφ'_deriv0 : HasDerivAt φ' (inner ℂ v dv * inner ℂ v dv + inner ℂ (-dv) dv) 0 := by
    have h := (hφ_deriv 0).mul hα'_deriv0
    refine h.congr_deriv ?_
    dsimp only [α']
    rw [hφ'0, hφ0, hU1_zero, one_mul]
  let L : ℝ := ‖dv‖ ^ 2 + (inner ℂ v dv).im ^ 2
  let F : ℝ → ℝ := fun t => 2 - 2 * (φ t).re
  let G : ℝ → ℝ := fun t => -2 * (φ' t).re
  have hF0 : F 0 = 0 := by simp [F, hφ0]
  have hG0 : G 0 = 0 := by simp [G, hφ'0_re]
  have hFG (t : ℝ) : HasDerivAt F (G t) t := by
    have hre : HasDerivAt (fun s : ℝ => (φ s).re) ((φ' t).re) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hφ_deriv t)
    have h := (hasDerivAt_const t (2 : ℝ)).sub (hre.const_mul 2)
    refine h.congr_deriv ?_
    dsimp only [G]; ring
  have hG_deriv0 : HasDerivAt G (2 * L) 0 := by
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hφ'_deriv0
    have h := hre.const_mul (-2)
    refine h.congr_deriv ?_
    change -2 * (inner ℂ v dv * inner ℂ v dv + inner ℂ (-dv) dv).re =
      2 * (‖dv‖ ^ 2 + (inner ℂ v dv).im ^ 2)
    rw [Complex.add_re, Complex.mul_re, hre_vdv, zero_mul, zero_sub, inner_neg_left,
      Complex.neg_re]
    change -2 * (-((inner ℂ v dv).im * (inner ℂ v dv).im) + -RCLike.re (inner ℂ dv dv)) = _
    rw [inner_self_eq_norm_sq (𝕜 := ℂ)]
    ring
  have h2_lim : Tendsto (fun t : ℝ =>
      (2 - 2 * (inner ℂ ψ (((BorelPVM.stoneGroupB (fockBoostPVM m hm)).U t).toClm ψ)).re) /
        t ^ 2) (𝓝[≠] 0) (𝓝 L) := by
    have ht : Tendsto (fun t : ℝ => F t / t ^ 2) (𝓝[≠] 0) (𝓝 L) := by
      have hslope : Tendsto (fun c : ℝ => (G c / c) / 2) (𝓝[≠] 0) (𝓝 L) := by
        have hs := hasDerivAt_iff_tendsto_slope.mp hG_deriv0
        have hs' : Tendsto (fun c : ℝ => G c / c) (𝓝[≠] 0) (𝓝 (2 * L)) := by
          refine hs.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with c _
          simp [slope_def_field, hG0]
        simpa only [mul_div_cancel_left₀ L two_ne_zero] using hs'.div_const 2
      rw [Metric.tendsto_nhdsWithin_nhds] at hslope ⊢
      intro ε hε
      obtain ⟨δ, hδ, hδ_spec⟩ := hslope ε hε
      refine ⟨δ, hδ, fun {t} htne htdist => ?_⟩
      have htab : |t| < δ := by simpa [Real.dist_eq] using htdist
      rcases lt_or_gt_of_ne htne with hneg | hpos
      · obtain ⟨c, hc, hrat⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
          (f := F) (f' := G) (g := fun s : ℝ => s ^ 2) (g' := fun s : ℝ => 2 * s)
          hneg (fun s _ => (hFG s).continuousAt.continuousWithinAt) (fun s _ => hFG s)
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
        rw [heq]; exact hδ_spec hc_ne hcdist
      · obtain ⟨c, hc, hrat⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
          (f := F) (f' := G) (g := fun s : ℝ => s ^ 2) (g' := fun s : ℝ => 2 * s)
          hpos (fun s _ => (hFG s).continuousAt.continuousWithinAt) (fun s _ => hFG s)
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
        rw [heq]; exact hδ_spec hc_ne hcdist
    refine ht.congr fun t => ?_
    rw [hφ_eq t]
  have hd_char : HasDerivAt (fun t : ℝ =>
      inner ℂ ψ (((BorelPVM.stoneGroupB (fockBoostPVM m hm)).U t).toClm ψ))
      (inner ℂ v dv) 0 := by
    have hfun : (fun t : ℝ => inner ℂ ψ
        (((BorelPVM.stoneGroupB (fockBoostPVM m hm)).U t).toClm ψ)) = φ := funext hφ_eq
    rw [hfun, ← hφ'0]
    exact hφ_deriv 0
  have hψ1 : ‖ψ‖ = 1 := by
    change ‖cutSegalWeyl m hm v 1 (cutVacS m hm)‖ = 1
    rw [cutSegalWeyl_norm]
    exact vacuum_norm (OneParticleSpace m hm)
  obtain ⟨hdomB, hintR, hgen_inner, hmom⟩ :=
    mem_generator_domain_and_moment_of_second_diff_tendsto
      (fockBoostPVM m hm) hψ1 h2_lim hd_char
  have hgroup : BorelPVM.stoneGroupB (fockBoostPVM m hm) = fockBoostGroup m hm :=
    stoneGroupB_fockBoostPVM m hm
  have hdom : ψ ∈ (fockBoostGroup m hm).generator.domain := by rwa [← hgroup]
  have hsq_int : Integrable (fun s : ℝ => s ^ 2) μ :=
    (BorelPVM.generator_stoneGroupB_domain (fockBoostPVM m hm) ψ).mp hdomB
  have hsq_le : ∫ s : ℝ, s ^ 2 ∂μ ≤ L := by
    let tn : ℕ → ℝ := fun k => (1 : ℝ) / ((k : ℝ) + 1)
    have htn : Tendsto tn atTop (𝓝[≠] 0) := BorelPVM.tendsto_one_div_add_one_nhdsWithin
    have hnorm_eq (t : ℝ) (ht : t ≠ 0) :
        ∫ s : ℝ, ‖PhysProof.stoneQuotFun t s‖ ^ 2 ∂μ =
          (2 - 2 * (inner ℂ ψ (((BorelPVM.stoneGroupB (fockBoostPVM m hm)).U t).toClm ψ)).re) /
            t ^ 2 := by
      rw [← BorelPVM.norm_offDiagOpB_apply_sq (fockBoostPVM m hm) (PhysProof.stoneQuotFun t)
        (BorelPVM.stoneQuotFun_measurable t) (BorelPVM.stoneQuotFun_norm_le_two_mul t) ψ,
        ← BorelPVM.stoneGroupB_diffQuot_eq_offDiagOpB]
      rw [norm_smul, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
        mul_one, mul_pow, inv_pow, sq_abs, ← div_eq_inv_mul]
      congr 1
      rw [norm_sub_sq (𝕜 := ℂ), ((BorelPVM.stoneGroupB (fockBoostPVM m hm)).U t).norm_apply, hψ1]
      have hsym : (inner ℂ (((BorelPVM.stoneGroupB (fockBoostPVM m hm)).U t).toClm ψ) ψ).re =
          (inner ℂ ψ (((BorelPVM.stoneGroupB (fockBoostPVM m hm)).U t).toClm ψ)).re :=
        inner_re_symm (𝕜 := ℂ) _ _
      simp only [RCLike.re_to_complex, hsym]
      ring
    have hseq : Tendsto (fun k : ℕ => ∫ s : ℝ, ‖PhysProof.stoneQuotFun (tn k) s‖ ^ 2 ∂μ)
        atTop (𝓝 L) :=
      (h2_lim.comp htn).congr fun k => (hnorm_eq (tn k) (by dsimp [tn]; positivity)).symm
    have hGint (k : ℕ) : Integrable (fun s : ℝ => ‖PhysProof.stoneQuotFun (tn k) s‖ ^ 2) μ :=
      BorelPVM.mem_unbDomainB_of_bounded (fockBoostPVM m hm)
        (BorelPVM.stoneQuotFun_measurable (tn k))
        (BorelPVM.stoneQuotFun_norm_le_two_mul (tn k)) ψ
    have hfatou := MeasureTheory.lintegral_liminf_le (u := Filter.atTop) (μ := μ)
      (f := fun k s => ENNReal.ofReal (‖PhysProof.stoneQuotFun (tn k) s‖ ^ 2))
      (fun k => ENNReal.measurable_ofReal.comp
        ((BorelPVM.stoneQuotFun_measurable (tn k)).norm.pow_const 2))
    have hpt (s : ℝ) :
        liminf (fun k : ℕ => ENNReal.ofReal (‖PhysProof.stoneQuotFun (tn k) s‖ ^ 2)) atTop =
          ENNReal.ofReal (s ^ 2) := by
      have h := ((ENNReal.continuous_ofReal.tendsto _).comp
        (((PhysProof.stoneQuotFun_tendsto s).comp htn).norm.pow 2))
      have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (‖PhysProof.stoneQuotFun (tn k) s‖ ^ 2))
          atTop (𝓝 (ENNReal.ofReal (s ^ 2))) := by
        have hsq : ‖(s : ℂ)‖ ^ 2 = s ^ 2 := by
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        simpa only [Function.comp_def, PhysProof.idℂ, hsq] using h
      exact hlim.liminf_eq
    simp_rw [hpt] at hfatou
    have hlin_k (k : ℕ) :
        ∫⁻ s, ENNReal.ofReal (‖PhysProof.stoneQuotFun (tn k) s‖ ^ 2) ∂μ =
          ENNReal.ofReal (∫ s : ℝ, ‖PhysProof.stoneQuotFun (tn k) s‖ ^ 2 ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hGint k) (ae_of_all _ fun _ => sq_nonneg _)).symm
    simp_rw [hlin_k] at hfatou
    have hlim_rhs :
        liminf (fun k : ℕ => ENNReal.ofReal (∫ s : ℝ, ‖PhysProof.stoneQuotFun (tn k) s‖ ^ 2 ∂μ))
          atTop = ENNReal.ofReal L :=
      ((ENNReal.continuous_ofReal.tendsto L).comp hseq).liminf_eq
    rw [hlim_rhs, ← ofReal_integral_eq_lintegral_ofReal hsq_int
      (ae_of_all _ fun _ => sq_nonneg _)] at hfatou
    exact (ENNReal.ofReal_le_ofReal_iff (by dsimp [L]; positivity)).mp hfatou
  have hre_gen : -(inner ℂ ψ ((fockBoostGroup m hm).generator.toFun ⟨ψ, hdom⟩)).re =
      -(inner ℂ v dv).im := by
    have heq_gen : (fockBoostGroup m hm).generator.toFun ⟨ψ, hdom⟩ =
        (BorelPVM.stoneGroupB (fockBoostPVM m hm)).generator.toFun ⟨ψ, hdomB⟩ :=
      cut_generator_toFun_eq_of_group_eq hgroup.symm hdom hdomB
    rw [heq_gen, hgen_inner, Complex.ofReal_re, hmom]
  exact ⟨hdom, hintR, hsq_int, hre_gen, by linarith, hsq_le⟩

private def splitUnitaryRelativeData {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S₀ : PhysProof.ModularTheory.BoundedRecovery.StandardModularData H)
    (u v : H →L[ℂ] H)
    (huM : u ∈ S₀.M) (huL : star u * u = 1) (huR : u * star u = 1)
    (hvM' : v ∈ S₀.M.commutant) (hvL : star v * v = 1) (hvR : v * star v = 1) :
    RelativeCyclicSeparatingData H where
  M := S₀.M
  phi := S₀.xi
  psi := v (u S₀.xi)
  norm_phi := S₀.norm_xi
  norm_psi := by
    rw [cut_norm_unitary_apply hvL, cut_norm_unitary_apply huL, S₀.norm_xi]
  cyclic_phi := S₀.cyclic
  separating_phi := S₀.separating
  cyclic_psi := by
    let V : H ≃ₗᵢ[ℂ] H :=
      { toFun := fun x => v x
        invFun := fun x => (star v) x
        map_add' := map_add v
        map_smul' := map_smul v
        left_inv := fun x => by change (star v * v) x = x; rw [hvL]; rfl
        right_inv := fun x => by change (v * star v) x = x; rw [hvR]; rfl
        norm_map' := fun x => cut_norm_unitary_apply hvL x }
    have hset : {h : H | ∃ a : H →L[ℂ] H, a ∈ S₀.M ∧ a (v (u S₀.xi)) = h} =
        V '' {h : H | ∃ b : H →L[ℂ] H, b ∈ S₀.M ∧ b S₀.xi = h} := by
      ext h
      constructor
      · rintro ⟨a, ha, rfl⟩
        have hcomm := VonNeumannAlgebra.mem_commutant_iff.mp hvM' a ha
        refine ⟨(a * u) S₀.xi, ⟨a * u, S₀.M.mul_mem ha huM, rfl⟩, ?_⟩
        exact (congrArg (fun T : H →L[ℂ] H => T (u S₀.xi)) hcomm).symm
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        have hstar : star u ∈ S₀.M := StarMemClass.star_mem huM
        have ha : b * star u ∈ S₀.M := S₀.M.mul_mem hb hstar
        have hcomm := VonNeumannAlgebra.mem_commutant_iff.mp hvM' (b * star u) ha
        refine ⟨b * star u, ha, ?_⟩
        have h1 : (b * star u) (v (u S₀.xi)) = v ((b * star u) (u S₀.xi)) :=
          congrArg (fun T : H →L[ℂ] H => T (u S₀.xi)) hcomm
        rw [h1]
        change v (b ((star u * u) S₀.xi)) = v (b S₀.xi)
        rw [huL]; rfl
    rw [hset]
    exact V.surjective.denseRange.dense_image V.continuous S₀.cyclic
  separating_psi := by
    intro a ha h0
    have hcomm := VonNeumannAlgebra.mem_commutant_iff.mp hvM' a ha
    have h1 : v ((a * u) S₀.xi) = 0 := by
      have := (congrArg (fun T : H →L[ℂ] H => T (u S₀.xi)) hcomm).symm
      exact this.trans h0
    have h2 : (a * u) S₀.xi = 0 := by
      have := congrArg (fun x => (star v) x) h1
      rw [map_zero] at this
      change (star v * v) ((a * u) S₀.xi) = 0 at this
      rwa [hvL] at this
    have h3 : a * u = 0 := S₀.separating (a * u) (S₀.M.mul_mem ha huM) h2
    calc a = a * (u * star u) := by rw [huR, mul_one]
      _ = (a * u) * star u := by rw [mul_assoc]
      _ = 0 := by rw [h3, zero_mul]

private theorem wedgeStandardModularData_calculus_clampedLog_re (m : ℝ) (hm : 0 < m)
    (N : ℕ) (Ψ : ScalarFockSpace m hm) :
    (inner ℂ Ψ ((wedgeStandardModularData m hm).D.calculus (clampedLog (N : ℝ)) Ψ)).re =
      ∫ s : ℝ, max (-(N : ℝ)) (min (N : ℝ) s)
        ∂(BorelPVM.scalarPVMMeasureB (fockBoostPVM m hm) Ψ) := by
  change (inner ℂ Ψ
    (BorelPVM.offDiagOpB (fockBoostPVM m hm) (clampedLog (N : ℝ))
      (clampedLog (N : ℝ)).continuous.measurable (clampedLog (N : ℝ)).norm_coe_le_norm Ψ)).re = _
  rw [BorelPVM.offDiagOpB_inner, BorelPVM.offDiagIntegralB_self]
  have hfun : (fun s : ℝ => (clampedLog (N : ℝ) s : ℂ)) =
      fun s => ((max (-(N : ℝ)) (min (N : ℝ) s) : ℝ) : ℂ) := rfl
  rw [hfun, integral_complex_ofReal, Complex.ofReal_re]

private theorem cut_wedge_split_step (m : ℝ) (hm : 0 < m)
    (vPos yNeg dvPos : OneParticleSpace m hm)
    (hvPos : vPos ∈ cutWedgeSubspace m hm)
    (hyNeg : yNeg ∈ cutWedgeSubspace m hm)
    (hdPos : HasDerivAt
      (fun t : ℝ => ((BorelPVM.stoneGroupB (cutOneParticleBoostPVM m hm)).U t).toClm vPos) dvPos 0)
    (E C : ℝ)
    (hE : -(inner ℂ vPos dvPos).im = E)
    (hC : ‖dvPos‖ ^ 2 + (inner ℂ vPos dvPos).im ^ 2 ≤ C) :
    ∃ S : RelativeCyclicSeparatingData (ScalarFockSpace m hm),
      S.M = wedgeVN m hm ∧
      S.phi = cutVacS m hm ∧
      S.psi = cutSegalWeyl m hm (vPos + (wedgeOneParticleConj m hm).toFun yNeg) 1 (cutVacS m hm) ∧
      0 ≤ E ∧
      arakiRelativeEntropy S = ENNReal.ofReal E ∧
      ∀ N : ℕ, 1 ≤ N →
        E - C / (N : ℝ) ≤
          -(inner ℂ S.psi (S.D.calculus (clampedLog (N : ℝ)) S.psi)).re := by
  let J1 := wedgeOneParticleConj m hm
  let uOp : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm := cutSegalWeyl m hm vPos 1
  let vOp : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm := cutSegalWeyl m hm (J1.toFun yNeg) 1
  have huM : uOp ∈ (wedgeStandardModularData m hm).M :=
    cutSegalWeyl_mem_wedgeVN_of_mem m hm hvPos
  have huL : star uOp * uOp = 1 := by
    ext Ψ; dsimp only [uOp]; rw [cutSegalWeyl_star]
    let Φ : BoseFockSpace (OneParticleSpace m hm) := Ψ
    change ((segalUnitaryGroup vPos).U (-1)).toClm (((segalUnitaryGroup vPos).U 1).toClm Φ) = Φ
    rw [← segalUnitaryGroup_add, neg_add_cancel, segalUnitaryGroup_zero]
  have huR : uOp * star uOp = 1 := by
    ext Ψ; dsimp only [uOp]; rw [cutSegalWeyl_star]
    let Φ : BoseFockSpace (OneParticleSpace m hm) := Ψ
    change ((segalUnitaryGroup vPos).U 1).toClm (((segalUnitaryGroup vPos).U (-1)).toClm Φ) = Φ
    rw [← segalUnitaryGroup_add, add_neg_cancel, segalUnitaryGroup_zero]
  have hvM' : vOp ∈ (wedgeStandardModularData m hm).M.commutant :=
    cutSegalWeyl_mem_wedgeVN_commutant_of_mem m hm hyNeg
  have hvL : star vOp * vOp = 1 := by
    ext Ψ; dsimp only [vOp]; rw [cutSegalWeyl_star]
    let Φ : BoseFockSpace (OneParticleSpace m hm) := Ψ
    change ((segalUnitaryGroup (J1.toFun yNeg)).U (-1)).toClm
      (((segalUnitaryGroup (J1.toFun yNeg)).U 1).toClm Φ) = Φ
    rw [← segalUnitaryGroup_add, neg_add_cancel, segalUnitaryGroup_zero]
  have hvR : vOp * star vOp = 1 := by
    ext Ψ; dsimp only [vOp]; rw [cutSegalWeyl_star]
    let Φ : BoseFockSpace (OneParticleSpace m hm) := Ψ
    change ((segalUnitaryGroup (J1.toFun yNeg)).U 1).toClm
      (((segalUnitaryGroup (J1.toFun yNeg)).U (-1)).toClm Φ) = Φ
    rw [← segalUnitaryGroup_add, add_neg_cancel, segalUnitaryGroup_zero]
  let S : RelativeCyclicSeparatingData (ScalarFockSpace m hm) :=
    splitUnitaryRelativeData (wedgeStandardModularData m hm) uOp vOp huM huL huR hvM' hvL hvR
  have hpsi : S.psi = cutSegalWeyl m hm (vPos + J1.toFun yNeg) 1 (cutVacS m hm) := by
    change vOp (uOp (cutVacS m hm)) = cutSegalWeyl m hm (vPos + J1.toFun yNeg) 1 (cutVacS m hm)
    have him0 : (inner ℂ (J1.toFun yNeg) vPos).im = 0 :=
      cutWedgeSubspace_commutant_inner_im_zero m hm hvPos hyNeg
    have hfac := cutSegalWeyl_add_of_im_zero m hm him0
    rw [add_comm] at hfac
    exact (congrArg (fun T : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm => T (cutVacS m hm))
      hfac).symm
  obtain ⟨hdom, hint1, hint2, hgen, hmom1, hmom2⟩ := cutSegalWeyl_boost_moments m hm hdPos
  have hS_eq := split_unitary_arakiRelativeEntropy_eq (wedgeStandardModularData m hm)
    uOp vOp huM huL huR hvM' hvL hvR S rfl rfl rfl
  obtain ⟨hnn, hent, _⟩ := wedge_unitary_arakiRelativeEntropy_eq_boost_energy m hm
    uOp huM huL huR hdom
  have hgen' : -(inner ℂ (uOp (vacuum (OneParticleSpace m hm)))
      ((fockBoostGroup m hm).generator.toFun ⟨uOp (vacuum (OneParticleSpace m hm)), hdom⟩)).re =
      E := hgen.trans hE
  rw [hgen'] at hnn hent
  refine ⟨S, rfl, rfl, hpsi, hnn, hS_eq.trans hent, fun N hN => ?_⟩
  have hcalc := split_unitary_relative_D_calculus (wedgeStandardModularData m hm)
    uOp vOp huM huL huR hvM' hvL hvR S rfl rfl rfl (clampedLog (N : ℝ))
  rw [hcalc]
  let μn := BorelPVM.scalarPVMMeasureB (fockBoostPVM m hm) (uOp (cutVacS m hm))
  have hxi : (wedgeStandardModularData m hm).xi = cutVacS m hm := rfl
  rw [hxi, wedgeStandardModularData_calculus_clampedLog_re m hm N (uOp (cutVacS m hm))]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpt_le (s : ℝ) : max (-(N : ℝ)) (min (N : ℝ) s) ≤ s + s ^ 2 / (N : ℝ) := by
    by_cases h1 : s ≤ (N : ℝ)
    · rw [min_eq_right h1]
      by_cases h2 : -(N : ℝ) ≤ s
      · rw [max_eq_right h2]
        have hsqnn : 0 ≤ s ^ 2 / (N : ℝ) := by positivity
        linarith only [hsqnn]
      · push Not at h2
        rw [max_eq_left h2.le]
        have hq : 0 ≤ (s + (N : ℝ) / 2) ^ 2 + 3 * (N : ℝ) ^ 2 / 4 := by positivity
        have hmul : 0 ≤ s ^ 2 + (N : ℝ) * s + (N : ℝ) ^ 2 := by nlinarith only [hq]
        have hdiv : 0 ≤ (s ^ 2 + (N : ℝ) * s + (N : ℝ) ^ 2) / (N : ℝ) :=
          div_nonneg hmul hNpos.le
        have halg : (s ^ 2 + (N : ℝ) * s + (N : ℝ) ^ 2) / (N : ℝ) =
            s + s ^ 2 / (N : ℝ) - (-(N : ℝ)) := by
          field_simp [hNpos.ne']
          ring
        linarith only [hdiv, halg]
    · push Not at h1
      rw [min_eq_left h1.le, max_eq_right (by linarith only [hNpos])]
      have hsqnn : 0 ≤ s ^ 2 / (N : ℝ) := by positivity
      linarith only [hsqnn, h1]
  have hint_cl : Integrable (fun s : ℝ => max (-(N : ℝ)) (min (N : ℝ) s)) μn := by
    refine (integrable_const (N : ℝ)).mono'
      (continuous_const.max (continuous_const.min continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith only [hNpos]) (min_le_left _ _)⟩
  have hint_rhs : Integrable (fun s : ℝ => s + s ^ 2 / (N : ℝ)) μn :=
    hint1.add (hint2.div_const (N : ℝ))
  have hint_le : ∫ s : ℝ, max (-(N : ℝ)) (min (N : ℝ) s) ∂μn ≤
      (∫ s : ℝ, s ∂μn) + (∫ s : ℝ, s ^ 2 ∂μn) / (N : ℝ) := by
    calc ∫ s : ℝ, max (-(N : ℝ)) (min (N : ℝ) s) ∂μn
        ≤ ∫ s : ℝ, (s + s ^ 2 / (N : ℝ)) ∂μn := integral_mono hint_cl hint_rhs hpt_le
      _ = (∫ s : ℝ, s ∂μn) + (∫ s : ℝ, s ^ 2 ∂μn) / (N : ℝ) := by
          rw [integral_add hint1 (hint2.div_const _), integral_div]
  have h2_le : ∫ s : ℝ, s ^ 2 ∂μn ≤ C := hmom2.trans hC
  have hdiv_le : (∫ s : ℝ, s ^ 2 ∂μn) / (N : ℝ) ≤ C / (N : ℝ) :=
    div_le_div_of_nonneg_right h2_le hNpos.le
  have hmom1' : ∫ s : ℝ, s ∂μn = -E := by linarith only [hmom1, hE]
  linarith only [hint_le, hdiv_le, hmom1']

private theorem cut_wedge_zero_of_boost_split (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (wPos zNeg : OneParticleSpace m hm)
    (hwPos : wPos ∈ cutWedgeSubspace m hm)
    (hzNeg : zNeg ∈ cutWedgeSubspace m hm)
    (hsplit : (2 * Real.pi : ℝ) • massShellRestriction m hm (boostDerivTestFn f) =
      wPos + (wedgeOneParticleConj m hm).toFun zNeg) :
    let Eval := -(inner ℂ (massShellRestriction m hm f) wPos).im
    0 ≤ Eval ∧
    arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm 0 f) = ENNReal.ofReal Eval ∧
    arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm 0 f) < ⊤ := by
  intro Eval
  let E1 := cutOneParticleBoostPVM m hm
  let J1 := wedgeOneParticleConj m hm
  let uf := massShellRestriction m hm f
  let R : ℕ → OneParticleSpace m hm →L[ℂ] OneParticleSpace m hm :=
    fun n => (E1.proj (cutSpecBand n) (cutSpecBand_measurable n)).toClm
  have hderiv_uf : HasDerivAt
      (fun t : ℝ => ((BorelPVM.stoneGroupB E1).U t).toClm uf)
      (wPos + J1.toFun zNeg) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => -2 * Real.pi * t) (-2 * Real.pi) 0 := by
      simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul (-2 * Real.pi)
    have h0' : HasDerivAt
        (fun σ : ℝ => poincareOneParticle m hm (0, xBoost σ) uf)
        (-(massShellRestriction m hm (boostDerivTestFn f))) (-2 * Real.pi * 0) := by
      simpa only [mul_zero] using hasDerivAt_poincareOneParticle_xBoost m hm f
    have hcomp := h0'.scomp 0 hlin
    have hfun : (fun t : ℝ => ((BorelPVM.stoneGroupB E1).U t).toClm uf) =
        fun t => poincareOneParticle m hm (0, xBoost (-2 * Real.pi * t)) uf := by
      funext t
      rw [stoneGroupB_cutOneParticleBoostPVM]; rfl
    rw [hfun]
    refine hcomp.congr_deriv ?_
    rw [smul_neg, ← neg_smul, show -(-2 * Real.pi) = 2 * Real.pi by ring, hsplit]
  have hR_norm_le (n : ℕ) (x : OneParticleSpace m hm) : ‖R n x‖ ≤ ‖x‖ := by
    have hsq : ‖R n x‖ ^ 2 ≤ ‖x‖ * ‖R n x‖ := by
      have hid := congrArg (fun T : OneParticleSpace m hm →L[ℂ] OneParticleSpace m hm => T x)
        (E1.proj (cutSpecBand n) (cutSpecBand_measurable n)).idempotent
      have h1 : inner ℂ (R n x) (R n x) = inner ℂ x (R n x) := by
        rw [(E1.proj (cutSpecBand n) (cutSpecBand_measurable n)).self_adjoint]
        change inner ℂ x (((E1.proj (cutSpecBand n) (cutSpecBand_measurable n)).toClm.comp
          (E1.proj (cutSpecBand n) (cutSpecBand_measurable n)).toClm) x) = _
        rw [hid]
      have h2 : ‖R n x‖ ^ 2 = (inner ℂ x (R n x)).re := by
        rw [← h1]
        exact (inner_self_eq_norm_sq (𝕜 := ℂ) (R n x)).symm
      rw [h2]
      exact (Complex.re_le_norm _).trans (norm_inner_le_norm x (R n x))
    by_cases h0 : ‖R n x‖ = 0
    · rw [h0]; exact norm_nonneg x
    · have hpos : 0 < ‖R n x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  let En : ℕ → ℝ := fun n => -(inner ℂ uf (R n wPos)).im
  let C : ℝ := ‖wPos‖ ^ 2 + (‖uf‖ * ‖wPos‖) ^ 2
  have hexists (n : ℕ) :
      ∃ S : RelativeCyclicSeparatingData (ScalarFockSpace m hm),
        S.M = wedgeVN m hm ∧
        S.phi = cutVacS m hm ∧
        S.psi = cutSegalWeyl m hm (R n uf) 1 (cutVacS m hm) ∧
        0 ≤ En n ∧
        arakiRelativeEntropy S = ENNReal.ofReal (En n) ∧
        ∀ N : ℕ, 1 ≤ N →
          En n - C / (N : ℝ) ≤
            -(inner ℂ S.psi (S.D.calculus (clampedLog (N : ℝ)) S.psi)).re := by
    obtain ⟨vPos, yNeg, hvPos, hyNeg, hsum, hdPos⟩ :=
      cutSpecBand_longo_cutting m hm n uf wPos zNeg hwPos hzNeg hderiv_uf
    have hEn_eq : -(inner ℂ vPos (R n wPos)).im = En n := by
      have hRw : R n wPos ∈ cutWedgeSubspace m hm :=
        cutSpecBand_mem_cutWedgeSubspace_proj m hm n hwPos
      have him_neg : (inner ℂ (J1.toFun yNeg) (R n wPos)).im = 0 :=
        cutWedgeSubspace_commutant_inner_im_zero m hm hRw hyNeg
      have hRsa : inner ℂ (R n uf) (R n wPos) = inner ℂ uf (R n wPos) := by
        rw [(E1.proj (cutSpecBand n) (cutSpecBand_measurable n)).self_adjoint]
        have hid := congrArg (fun T : OneParticleSpace m hm →L[ℂ] OneParticleSpace m hm => T wPos)
          (E1.proj (cutSpecBand n) (cutSpecBand_measurable n)).idempotent
        change inner ℂ uf (((E1.proj (cutSpecBand n) (cutSpecBand_measurable n)).toClm.comp
          (E1.proj (cutSpecBand n) (cutSpecBand_measurable n)).toClm) wPos) = inner ℂ uf (R n wPos)
        rw [hid]
      have h1 : inner ℂ (R n uf) (R n wPos) =
          inner ℂ vPos (R n wPos) + inner ℂ (J1.toFun yNeg) (R n wPos) := by
        rw [← hsum, inner_add_left]
      dsimp only [En]
      rw [← hRsa, h1, Complex.add_im, him_neg, add_zero]
    have hC_le : ‖R n wPos‖ ^ 2 + (inner ℂ vPos (R n wPos)).im ^ 2 ≤ C := by
      have h1 : ‖R n wPos‖ ^ 2 ≤ ‖wPos‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hR_norm_le n wPos) 2
      have h2 : |(inner ℂ vPos (R n wPos)).im| ≤ ‖uf‖ * ‖wPos‖ := by
        have heq_im : (inner ℂ vPos (R n wPos)).im = (inner ℂ uf (R n wPos)).im := by
          linarith only [hEn_eq]
        rw [heq_im]
        calc |(inner ℂ uf (R n wPos)).im|
            ≤ ‖inner ℂ uf (R n wPos)‖ := Complex.abs_im_le_norm _
          _ ≤ ‖uf‖ * ‖R n wPos‖ := norm_inner_le_norm _ _
          _ ≤ ‖uf‖ * ‖wPos‖ := mul_le_mul_of_nonneg_left (hR_norm_le n wPos) (norm_nonneg _)
      have h3 : (inner ℂ vPos (R n wPos)).im ^ 2 ≤ (‖uf‖ * ‖wPos‖) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      dsimp only [C]
      linarith only [h1, h3]
    obtain ⟨S, hM, hphi, hpsi, hnn, hent, hlb⟩ :=
      cut_wedge_split_step m hm vPos yNeg (R n wPos) hvPos hyNeg hdPos (En n) C hEn_eq hC_le
    rw [hsum] at hpsi
    exact ⟨S, hM, hphi, hpsi, hnn, hent, hlb⟩
  choose Sn hM hphi hpsi hnn hent hlb using hexists
  let S₀ : RelativeCyclicSeparatingData (ScalarFockSpace m hm) :=
    shiftedWedgeCutRelativeData m hm 0 f
  have hS0_M : S₀.M = wedgeVN m hm := by
    change shiftedWedgeVN m hm 0 = wedgeVN m hm
    rw [shiftedWedgeVN, shiftedRindlerWedge_zero, wedgeVN]
  have hpsi_tendsto : Tendsto (fun n : ℕ => (Sn n).psi) atTop (𝓝 S₀.psi) := by
    simp_rw [hpsi]
    exact ((cutSegalWeyl_continuous_apply m hm (cutVacS m hm)).tendsto uf).comp
      (cutSpecBand_proj_tendsto m hm uf)
  have hEn_tendsto : Tendsto En atTop (𝓝 Eval) := by
    have h1 := ((Complex.continuous_im.tendsto _).comp
      ((innerSL ℂ uf).continuous.tendsto wPos)).comp
      (cutSpecBand_proj_tendsto m hm wPos)
    exact h1.neg
  have hnn_E : 0 ≤ Eval := ge_of_tendsto hEn_tendsto (Eventually.of_forall hnn)
  have hle : arakiRelativeEntropy S₀ ≤ ENNReal.ofReal Eval :=
    arakiRelativeEntropy_le_of_tendsto Sn S₀ (fun n => (hM n).trans hS0_M.symm)
      (fun n => hphi n) hpsi_tendsto (fun n => (hent n).le) hEn_tendsto
  have hge : ENNReal.ofReal Eval ≤ arakiRelativeEntropy S₀ := by
    refine arakiRelativeEntropy_ge_of_lowerBoundBCF S₀ (C := C) fun N hN => ?_
    have ht_lhs : Tendsto (fun n : ℕ => En n - C / (N : ℝ)) atTop (𝓝 (Eval - C / (N : ℝ))) :=
      hEn_tendsto.sub (tendsto_const_nhds (x := C / (N : ℝ)))
    have ht_rhs : Tendsto (fun n : ℕ =>
        -(inner ℂ (Sn n).psi ((Sn n).D.calculus (clampedLog (N : ℝ)) (Sn n).psi)).re)
        atTop (𝓝 (-(inner ℂ S₀.psi (S₀.D.calculus (clampedLog (N : ℝ)) S₀.psi)).re)) :=
      ((Complex.continuous_re.tendsto _).comp
        (relative_D_calculus_inner_tendsto_of_psi_tendsto Sn S₀
          (fun n => (hM n).trans hS0_M.symm) (fun n => hphi n) hpsi_tendsto
          (clampedLog (N : ℝ)))).neg
    exact le_of_tendsto_of_tendsto ht_lhs ht_rhs
      (Eventually.of_forall fun n => hlb n N hN)
  have heq : arakiRelativeEntropy S₀ = ENNReal.ofReal Eval := le_antisymm hle hge
  exact ⟨hnn_E, heq, heq.symm ▸ ENNReal.ofReal_lt_top⟩

end RouteCOneParticleCutting

section RouteCCauchyDataAndIBP

private theorem cut_fourierInv_fourierInv_mom (g : SchwartzMap Momentum ℂ) (x : Momentum) :
    FourierTransform.fourierInv (FourierTransform.fourierInv g) x = g (-x) := by
  have h1 : FourierTransform.fourierInv (FourierTransform.fourierInv g) x =
      FourierTransform.fourier (FourierTransform.fourierInv g) (-x) := by
    simp only [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq',
      Real.fourier_eq']
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [inner_neg_right]
    have heq : -2 * Real.pi * -inner ℝ y x = 2 * Real.pi * inner ℝ y x := by ring
    rw [heq]
  rw [h1]
  exact congrFun (congrArg DFunLike.coe (FourierTransform.fourier_fourierInv_eq g)) (-x)

private theorem cut_schwartz_plancherel (g h : SchwartzMap Momentum ℂ) :
    ∫ p : Momentum, starRingEnd ℂ (FourierTransform.fourierInv g p) *
        FourierTransform.fourierInv h p =
      ∫ x : Momentum, starRingEnd ℂ (g x) * h x := by
  let K : Momentum → Momentum → ℂ := fun p x =>
    starRingEnd ℂ (FourierTransform.fourierInv g p) *
      (Complex.exp ((2 * Real.pi * inner ℝ x p : ℝ) * Complex.I) * h x)
  have hK_int : Integrable (Function.uncurry K) (volume.prod volume) := by
    have hdom : Integrable (fun z : Momentum × Momentum =>
        ‖FourierTransform.fourierInv g z.1‖ * ‖h z.2‖) (volume.prod volume) :=
      (FourierTransform.fourierInv g).integrable.norm.mul_prod h.integrable.norm
    have hcont : Continuous (Function.uncurry K) := by
      unfold Function.uncurry K
      exact (Complex.continuous_conj.comp
          ((FourierTransform.fourierInv g).continuous.comp continuous_fst)).mul
        ((Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            (continuous_const.mul (continuous_snd.inner continuous_fst))).mul continuous_const)).mul
          (h.continuous.comp continuous_snd))
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    change ‖starRingEnd ℂ (FourierTransform.fourierInv g z.1) *
        (Complex.exp ((2 * Real.pi * inner ℝ z.2 z.1 : ℝ) * Complex.I) * h z.2)‖ ≤ _
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hL : ∫ p : Momentum, starRingEnd ℂ (FourierTransform.fourierInv g p) *
        FourierTransform.fourierInv h p =
      ∫ p : Momentum, ∫ x : Momentum, K p x := by
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    rw [SchwartzMap.fourierInv_coe h, Real.fourierInv_eq']
    dsimp only [K]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    simp only [smul_eq_mul]
  have hR : ∫ x : Momentum, ∫ p : Momentum, K p x =
      ∫ x : Momentum, starRingEnd ℂ (g x) * h x := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    have hinner : ∫ p : Momentum, K p x =
        h x * ∫ p : Momentum, starRingEnd ℂ (FourierTransform.fourierInv g p) *
          Complex.exp ((2 * Real.pi * inner ℝ x p : ℝ) * Complex.I) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      dsimp only [K]
      ring
    rw [hinner]
    have hconj_int : ∫ p : Momentum, starRingEnd ℂ (FourierTransform.fourierInv g p) *
          Complex.exp ((2 * Real.pi * inner ℝ x p : ℝ) * Complex.I) =
        starRingEnd ℂ (FourierTransform.fourier (FourierTransform.fourierInv g) x) := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_conj (𝕜 := ℂ)]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
      rw [mul_comm]
      congr 2
      rw [real_inner_comm]
      push_cast
      ring
    rw [hconj_int, FourierTransform.fourier_fourierInv_eq, mul_comm]
  rw [hL, integral_integral_swap hK_int, hR]

private theorem spatialInverseFourier_plancherel (g h : PauliJordan.SpatialSchwartz) :
    ∫ p : Momentum, starRingEnd ℂ (PauliJordan.spatialInverseFourier g p) *
        PauliJordan.spatialInverseFourier h p =
      ((∫ x : Momentum, g x * h x : ℝ) : ℂ) := by
  change ∫ p : Momentum,
      starRingEnd ℂ (FourierTransform.fourierInv (SchwartzMap.postcompCLM Complex.ofRealCLM g) p) *
        FourierTransform.fourierInv (SchwartzMap.postcompCLM Complex.ofRealCLM h) p = _
  rw [cut_schwartz_plancherel, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change starRingEnd ℂ (g x : ℂ) * (h x : ℂ) = ((g x * h x : ℝ) : ℂ)
  rw [Complex.conj_ofReal, Complex.ofReal_mul]

private theorem spatialInverseFourier_norm_sq_integral (g : PauliJordan.SpatialSchwartz) :
    ∫ p : Momentum, ‖PauliJordan.spatialInverseFourier g p‖ ^ 2 =
      ∫ x : Momentum, (g x) ^ 2 := by
  have h := congrArg Complex.re (spatialInverseFourier_plancherel g g)
  rw [Complex.ofReal_re] at h
  have hL : (∫ p : Momentum, starRingEnd ℂ (PauliJordan.spatialInverseFourier g p) *
      PauliJordan.spatialInverseFourier g p).re =
      ∫ p : Momentum, ‖PauliJordan.spatialInverseFourier g p‖ ^ 2 := by
    have hfun : (fun p : Momentum => starRingEnd ℂ (PauliJordan.spatialInverseFourier g p) *
        PauliJordan.spatialInverseFourier g p) =
        fun p => ((‖PauliJordan.spatialInverseFourier g p‖ ^ 2 : ℝ) : ℂ) := by
      funext p
      rw [Complex.conj_mul', Complex.ofReal_pow]
    rw [hfun, integral_complex_ofReal, Complex.ofReal_re]
  rw [hL] at h
  exact h.trans (integral_congr_ae (ae_of_all _ fun x => by ring))

private theorem spatialInverseFourier_coordDeriv_norm_sq (i : Fin 3)
    (g : PauliJordan.SpatialSchwartz) :
    (2 * Real.pi) ^ 2 *
        ∫ p : Momentum, (p i) ^ 2 * ‖PauliJordan.spatialInverseFourier g p‖ ^ 2 =
      ∫ x : Momentum, (PauliJordan.spatialCoordinateDeriv i g x) ^ 2 := by
  rw [← spatialInverseFourier_norm_sq_integral (PauliJordan.spatialCoordinateDeriv i g),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [PauliJordan.spatialInverseFourier_coordinateDeriv, norm_mul, norm_mul, norm_neg,
    norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  simp only [mul_pow, sq_abs]
  ring

private def invOnShellEnergy (m : ℝ) (hm : 0 < m) (p : Momentum) : ℝ :=
  (onShellEnergy m hm p)⁻¹

private theorem invOnShellEnergy_mul_self (m : ℝ) (hm : 0 < m) (p : Momentum) :
    invOnShellEnergy m hm p * onShellEnergy m hm p = 1 :=
  inv_mul_cancel₀ (onShellEnergy_pos m hm p).ne'

private theorem invOnShellEnergy_hasTemperateGrowth (m : ℝ) (hm : 0 < m) :
    Function.HasTemperateGrowth (invOnShellEnergy m hm) := by
  suffices heq : invOnShellEnergy m hm =
      fun p : Momentum =>
        m⁻¹ * ((fun x : Momentum => (1 + ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2)) (m⁻¹ • p)) by
    rw [heq]
    have htg : Function.HasTemperateGrowth
        ((fun x : Momentum => (1 + ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2)) ∘
          (fun p : Momentum => m⁻¹ • p)) :=
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow _ (-(1 : ℝ) / 2)).comp
        ((m⁻¹ • ContinuousLinearMap.id ℝ Momentum).hasTemperateGrowth)
    exact (Function.HasTemperateGrowth.const m⁻¹).mul htg
  funext p
  dsimp only [invOnShellEnergy]
  have hsq : ‖p‖ ^ 2 + m ^ 2 = m ^ 2 * (1 + ‖m⁻¹ • p‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le), mul_pow, inv_pow]
    have hmne : m ≠ 0 := hm.ne'
    field_simp [hmne]
    ring
  rw [onShellEnergy, hsq, Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.le, mul_inv,
    Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + ‖m⁻¹ • p‖ ^ 2),
    neg_div]

private def invEnergyMultiplier (m : ℝ) (hm : 0 < m) :
    SchwartzMap Momentum ℂ →L[ℂ] SchwartzMap Momentum ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun p => (invOnShellEnergy m hm p : ℂ))

private theorem invEnergyMultiplier_apply (m : ℝ) (hm : 0 < m)
    (g : SchwartzMap Momentum ℂ) (p : Momentum) :
    invEnergyMultiplier m hm g p = (invOnShellEnergy m hm p : ℂ) * g p := by
  have hg : Function.HasTemperateGrowth (fun p => (invOnShellEnergy m hm p : ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp (invOnShellEnergy_hasTemperateGrowth m hm)
  rw [invEnergyMultiplier, SchwartzMap.smulLeftCLM_apply_apply hg]
  rfl

private def complexNegSchwartz : SchwartzMap Momentum ℂ →L[ℂ] SchwartzMap Momentum ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ (E := Momentum)).toContinuousLinearEquiv

private def complexConjSchwartz : SchwartzMap Momentum ℂ →L[ℝ] SchwartzMap Momentum ℂ :=
  SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap

private def minkToPosCLM : MinkowskiSpace →L[ℝ] Position where
  toFun := WithLp.toLp 2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)

private def classicalWavePhaseForm (m : ℝ) (hm : 0 < m) (p : Momentum) :
    MinkowskiSpace →L[ℝ] ℂ :=
  ((2 * Real.pi : ℝ) : ℂ) •
    (Complex.I • (Complex.ofRealCLM.comp (((innerSL ℝ).flip (massShellEmbed m hm p)).comp minkToPosCLM)))

private def classicalWaveFourierDeriv (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (z : MinkowskiSpace) : MinkowskiSpace →L[ℝ] ℂ :=
  ∫ p : Momentum,
    (Complex.exp
      ((2 * Real.pi * inner ℝ (WithLp.toLp 2 z) (massShellEmbed m hm p) : ℝ) * Complex.I) *
      starRingEnd ℂ (massShellRestrictionFn m hm f p)) •
      classicalWavePhaseForm m hm p
    ∂(massShellMeasure m hm)

private theorem norm_classicalWavePhaseForm_le (m : ℝ) (hm : 0 < m) (p : Momentum) :
    ‖classicalWavePhaseForm m hm p‖ ≤
      (6 * Real.pi * ‖minkToPosCLM‖) * onShellEnergy m hm p := by
  have hemb : ‖massShellEmbed m hm p‖ ≤ 3 * onShellEnergy m hm p := by
    have h1 := massShellEmbed_norm_le m hm p
    have h2 : ‖p‖ ≤ onShellEnergy m hm p := by
      rw [onShellEnergy]
      simpa [Real.sqrt_sq (norm_nonneg p)] using
        Real.sqrt_le_sqrt (show ‖p‖ ^ 2 ≤ ‖p‖ ^ 2 + m ^ 2 by linarith [sq_nonneg m])
    have h3 : m ≤ onShellEnergy m hm p := onShellEnergy_ge_mass m hm p
    linarith
  have hnn : 0 ≤ (6 * Real.pi * ‖minkToPosCLM‖) * onShellEnergy m hm p :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (norm_nonneg _))
      (onShellEnergy_pos m hm p).le
  apply ContinuousLinearMap.opNorm_le_bound _ hnn
  intro v
  change ‖((2 * Real.pi : ℝ) : ℂ) * (Complex.I *
    ((inner ℝ (minkToPosCLM v) (massShellEmbed m hm p) : ℝ) : ℂ))‖ ≤ _
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  calc 2 * Real.pi * |inner ℝ (minkToPosCLM v) (massShellEmbed m hm p)|
      ≤ 2 * Real.pi * (‖minkToPosCLM v‖ * ‖massShellEmbed m hm p‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
    _ ≤ 2 * Real.pi * ((‖minkToPosCLM‖ * ‖v‖) * (3 * onShellEnergy m hm p)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul (minkToPosCLM.le_opNorm v) hemb (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (6 * Real.pi * ‖minkToPosCLM‖) * onShellEnergy m hm p * ‖v‖ := by ring

private theorem hasFDerivAt_classicalWaveFourier (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (z : MinkowskiSpace) :
    HasFDerivAt (classicalWaveFourier m hm f) (classicalWaveFourierDeriv m hm f z) z := by
  let F : MinkowskiSpace → Momentum → ℂ := fun w p =>
    Complex.exp
      ((2 * Real.pi * inner ℝ (WithLp.toLp 2 w) (massShellEmbed m hm p) : ℝ) * Complex.I) *
      starRingEnd ℂ (massShellRestrictionFn m hm f p)
  let F' : MinkowskiSpace → Momentum → MinkowskiSpace →L[ℝ] ℂ := fun w p =>
    (F w p) • classicalWavePhaseForm m hm p
  have hphase_cont (w : MinkowskiSpace) : Continuous (fun p : Momentum => F w p) := by
    refine (Complex.continuous_exp.comp ?_).mul
      (Complex.continuous_conj.comp (massShellRestrictionFn_continuous m hm f))
    exact (Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_const.inner (massShellEmbed_continuous m hm)))).mul
      continuous_const
  have hF_int (w : MinkowskiSpace) : Integrable (F w) (massShellMeasure m hm) := by
    have hS : Integrable (fun p : Momentum => ‖massShellRestrictionSchwartz m hm f p‖)
        (massShellMeasure m hm) :=
      ((massShellRestrictionSchwartz m hm f).integrable (μ := massShellMeasure m hm)).norm
    refine hS.mono' (hphase_cont w).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    dsimp only [F]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj,
      massShellRestrictionSchwartz_eq]
  have hF'_cont (w : MinkowskiSpace) : Continuous (F' w) := by
    refine (hphase_cont w).smul ?_
    unfold classicalWavePhaseForm
    have hlin : Continuous (fun p : Momentum => ((innerSL ℝ).flip (massShellEmbed m hm p)).comp minkToPosCLM) := by
      have hflip : Continuous (fun p : Momentum => (innerSL ℝ).flip (massShellEmbed m hm p)) :=
        (innerSL ℝ).flip.continuous.comp (massShellEmbed_continuous m hm)
      exact ((ContinuousLinearMap.compL ℝ MinkowskiSpace Position ℝ).flip minkToPosCLM).continuous.comp hflip
    have h1 : Continuous (fun p : Momentum =>
        Complex.ofRealCLM.comp (((innerSL ℝ).flip (massShellEmbed m hm p)).comp minkToPosCLM)) :=
      (ContinuousLinearMap.compL ℝ MinkowskiSpace ℝ ℂ Complex.ofRealCLM).continuous.comp hlin
    have h2 : Continuous (fun p : Momentum =>
        Complex.I • (Complex.ofRealCLM.comp (((innerSL ℝ).flip (massShellEmbed m hm p)).comp minkToPosCLM))) :=
      (continuous_const (y := Complex.I)).smul h1
    exact (continuous_const (y := ((2 * Real.pi : ℝ) : ℂ))).smul h2
  have hbound_int : Integrable (fun p : Momentum =>
      (6 * Real.pi * ‖minkToPosCLM‖) *
        (onShellEnergy m hm p * ‖massShellRestrictionSchwartz m hm f p‖))
      (massShellMeasure m hm) :=
    (PauliJordan.energy_norm_mul_integrable m hm (massShellRestrictionSchwartz m hm f)).const_mul _
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := F) (F' := F')
    (bound := fun p => (6 * Real.pi * ‖minkToPosCLM‖) *
      (onShellEnergy m hm p * ‖massShellRestrictionSchwartz m hm f p‖))
    Filter.univ_mem
    (Eventually.of_forall fun w => (hphase_cont w).aestronglyMeasurable)
    (hF_int z)
    (hF'_cont z).aestronglyMeasurable
    (ae_of_all _ fun p w _ => by
      dsimp only [F']
      rw [norm_smul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj]
      rw [← massShellRestrictionSchwartz_eq m hm f p]
      calc ‖massShellRestrictionSchwartz m hm f p‖ * ‖classicalWavePhaseForm m hm p‖
          ≤ ‖massShellRestrictionSchwartz m hm f p‖ *
              ((6 * Real.pi * ‖minkToPosCLM‖) * onShellEnergy m hm p) :=
            mul_le_mul_of_nonneg_left (norm_classicalWavePhaseForm_le m hm p) (norm_nonneg _)
        _ = (6 * Real.pi * ‖minkToPosCLM‖) *
              (onShellEnergy m hm p * ‖massShellRestrictionSchwartz m hm f p‖) := by ring)
    hbound_int
    (ae_of_all _ fun p w _ => by
      have harg : HasFDerivAt
          (fun y : MinkowskiSpace =>
            (2 * Real.pi * inner ℝ (WithLp.toLp 2 y) (massShellEmbed m hm p) : ℝ) * Complex.I)
          (classicalWavePhaseForm m hm p) w := by
        have hlin : (fun y : MinkowskiSpace =>
            (2 * Real.pi * inner ℝ (WithLp.toLp 2 y) (massShellEmbed m hm p) : ℝ) * Complex.I) =
            (classicalWavePhaseForm m hm p : MinkowskiSpace → ℂ) := by
          funext y
          change ((2 * Real.pi * inner ℝ (WithLp.toLp 2 y) (massShellEmbed m hm p) : ℝ) : ℂ) *
              Complex.I =
            ((2 * Real.pi : ℝ) : ℂ) * (Complex.I *
              ((inner ℝ (WithLp.toLp 2 y) (massShellEmbed m hm p) : ℝ) : ℂ))
          push_cast
          ring
        rw [hlin]
        exact (classicalWavePhaseForm m hm p).hasFDerivAt
      have hexp : HasFDerivAt
          (fun y : MinkowskiSpace =>
            Complex.exp
              ((2 * Real.pi * inner ℝ (WithLp.toLp 2 y) (massShellEmbed m hm p) : ℝ) * Complex.I))
          (Complex.exp
            ((2 * Real.pi * inner ℝ (WithLp.toLp 2 w) (massShellEmbed m hm p) : ℝ) * Complex.I) •
            classicalWavePhaseForm m hm p) w :=
        harg.cexp
      have hmul := hexp.mul_const (starRingEnd ℂ (massShellRestrictionFn m hm f p))
      refine hmul.congr_fderiv ?_
      ext v
      simp only [F', smul_apply, smul_eq_mul]
      ring)

private theorem classicalWaveFourierDeriv_apply (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (z v : MinkowskiSpace) :
    classicalWaveFourierDeriv m hm f z v =
      ∫ p : Momentum,
        Complex.exp
          ((2 * Real.pi * inner ℝ (WithLp.toLp 2 z) (massShellEmbed m hm p) : ℝ) * Complex.I) *
        starRingEnd ℂ (massShellRestrictionFn m hm f p) *
        ((2 * Real.pi * inner ℝ (WithLp.toLp 2 v) (massShellEmbed m hm p) : ℝ) * Complex.I)
        ∂(massShellMeasure m hm) := by
  unfold classicalWaveFourierDeriv
  have hint : Integrable (fun p : Momentum =>
      (Complex.exp
        ((2 * Real.pi * inner ℝ (WithLp.toLp 2 z) (massShellEmbed m hm p) : ℝ) * Complex.I) *
        starRingEnd ℂ (massShellRestrictionFn m hm f p)) •
        classicalWavePhaseForm m hm p) (massShellMeasure m hm) := by
    have hbd : Integrable (fun p : Momentum =>
        (6 * Real.pi * ‖minkToPosCLM‖) *
          (onShellEnergy m hm p * ‖massShellRestrictionSchwartz m hm f p‖))
        (massShellMeasure m hm) :=
      (PauliJordan.energy_norm_mul_integrable m hm (massShellRestrictionSchwartz m hm f)).const_mul _
    refine hbd.mono' ?_ (ae_of_all _ fun p => ?_)
    · have hF : Continuous (fun p : Momentum =>
          (Complex.exp
            ((2 * Real.pi * inner ℝ (WithLp.toLp 2 z) (massShellEmbed m hm p) : ℝ) * Complex.I) *
            starRingEnd ℂ (massShellRestrictionFn m hm f p)) •
            classicalWavePhaseForm m hm p) := by
        refine ((Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            (continuous_const.mul (continuous_const.inner (massShellEmbed_continuous m hm)))).mul
            continuous_const)).mul
          (Complex.continuous_conj.comp (massShellRestrictionFn_continuous m hm f))).smul ?_
        have hflip : Continuous (fun p : Momentum => (innerSL ℝ).flip (massShellEmbed m hm p)) :=
          (innerSL ℝ).flip.continuous.comp (massShellEmbed_continuous m hm)
        have hlin : Continuous (fun p : Momentum =>
            ((innerSL ℝ).flip (massShellEmbed m hm p)).comp minkToPosCLM) :=
          ((ContinuousLinearMap.compL ℝ MinkowskiSpace Position ℝ).flip minkToPosCLM).continuous.comp hflip
        have h1 : Continuous (fun p : Momentum =>
            Complex.ofRealCLM.comp (((innerSL ℝ).flip (massShellEmbed m hm p)).comp minkToPosCLM)) :=
          (ContinuousLinearMap.compL ℝ MinkowskiSpace ℝ ℂ Complex.ofRealCLM).continuous.comp hlin
        have h2 : Continuous (fun p : Momentum =>
            Complex.I • (Complex.ofRealCLM.comp (((innerSL ℝ).flip (massShellEmbed m hm p)).comp minkToPosCLM))) :=
          (continuous_const (y := Complex.I)).smul h1
        exact (continuous_const (y := ((2 * Real.pi : ℝ) : ℂ))).smul h2
      exact hF.aestronglyMeasurable
    · rw [norm_smul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj,
        ← massShellRestrictionSchwartz_eq m hm f p]
      calc ‖massShellRestrictionSchwartz m hm f p‖ * ‖classicalWavePhaseForm m hm p‖
          ≤ ‖massShellRestrictionSchwartz m hm f p‖ *
              ((6 * Real.pi * ‖minkToPosCLM‖) * onShellEnergy m hm p) :=
            mul_le_mul_of_nonneg_left (norm_classicalWavePhaseForm_le m hm p) (norm_nonneg _)
        _ = (6 * Real.pi * ‖minkToPosCLM‖) *
              (onShellEnergy m hm p * ‖massShellRestrictionSchwartz m hm f p‖) := by ring
  rw [ContinuousLinearMap.integral_apply hint v]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  change (Complex.exp ((2 * Real.pi * inner ℝ (WithLp.toLp 2 z) (massShellEmbed m hm p) : ℝ) * Complex.I) *
      starRingEnd ℂ (massShellRestrictionFn m hm f p)) *
      (((2 * Real.pi : ℝ) : ℂ) * (Complex.I *
        ((inner ℝ (WithLp.toLp 2 v) (massShellEmbed m hm p) : ℝ) : ℂ))) =
    Complex.exp ((2 * Real.pi * inner ℝ (WithLp.toLp 2 z) (massShellEmbed m hm p) : ℝ) * Complex.I) *
      starRingEnd ℂ (massShellRestrictionFn m hm f p) *
      (((2 * Real.pi * inner ℝ (WithLp.toLp 2 v) (massShellEmbed m hm p) : ℝ) : ℂ) * Complex.I)
  push_cast
  ring

private theorem differentiableAt_classicalWave (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (z : MinkowskiSpace) :
    DifferentiableAt ℝ (classicalWave m hm f) z := by
  have hd := ((Complex.imCLM.hasFDerivAt.comp z (hasFDerivAt_classicalWaveFourier m hm f z)).const_mul 2).const_mul canonicalWaveScale
  exact hd.differentiableAt

private theorem pd_classicalWave_eq (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (c : Fin 4) (z : MinkowskiSpace) :
    PhysProof.CoordinateCurvature.pd c (classicalWave m hm f) z =
      canonicalWaveScale * (2 * (classicalWaveFourierDeriv m hm f z (Pi.single c 1)).im) := by
  have hd := ((Complex.imCLM.hasFDerivAt.comp z (hasFDerivAt_classicalWaveFourier m hm f z)).const_mul 2).const_mul canonicalWaveScale
  change HasFDerivAt (classicalWave m hm f) _ z at hd
  rw [PhysProof.CoordinateCurvature.pd, hd.fderiv]
  rfl

private def cauchyPhiHat (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    SchwartzMap Momentum ℂ :=
  (((canonicalWaveScale : ℂ) * (-Complex.I)) / 2) •
    invEnergyMultiplier m hm
      (complexConjSchwartz (massShellRestrictionSchwartz m hm f) -
        complexNegSchwartz (massShellRestrictionSchwartz m hm f))

private def cauchyPiHat (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    SchwartzMap Momentum ℂ :=
  ((canonicalWaveScale * Real.pi : ℝ) : ℂ) •
    (complexConjSchwartz (massShellRestrictionSchwartz m hm f) +
      complexNegSchwartz (massShellRestrictionSchwartz m hm f))

private def cauchyPhi0 (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    PauliJordan.SpatialSchwartz :=
  SchwartzMap.postcompCLM Complex.reCLM (FourierTransform.fourierInv (cauchyPhiHat m hm f))

private def cauchyPi0 (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    PauliJordan.SpatialSchwartz :=
  SchwartzMap.postcompCLM Complex.reCLM (FourierTransform.fourierInv (cauchyPiHat m hm f))

private theorem inner_spacetimePoint_zero_embed (m : ℝ) (hm : 0 < m) (x p : Momentum) :
    inner ℝ (WithLp.toLp 2 (spacetimePoint 0 x)) (massShellEmbed m hm p) = inner ℝ x p := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Fin.sum_univ_four, Fin.sum_univ_three]
  change onShellEnergy m hm p * 0 + p 0 * x 0 + p 1 * x 1 + p 2 * x 2 =
    p 0 * x 0 + p 1 * x 1 + p 2 * x 2
  ring

private theorem fourierInv_cauchyPhiHat_eq (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x : Momentum) :
    FourierTransform.fourierInv (cauchyPhiHat m hm f) x =
      ((classicalWave m hm f (spacetimePoint 0 x) : ℝ) : ℂ) := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  let F := massShellRestrictionSchwartz m hm f
  let c : ℂ := (canonicalWaveScale : ℂ) * (-Complex.I)
  have hphase_cont : Continuous (fun p : Momentum =>
      Complex.exp ((2 * Real.pi * inner ℝ p x : ℝ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
  have h1_int : Integrable (fun p : Momentum =>
      Complex.exp ((2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
        (c * ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) * starRingEnd ℂ (F p))) volume := by
    have hF : Integrable (fun p : Momentum => (invEnergyMultiplier m hm (complexConjSchwartz F)) p)
        volume := (invEnergyMultiplier m hm (complexConjSchwartz F)).integrable
    have hsm := (hF.const_mul (c / 2)).bdd_mul hphase_cont.aestronglyMeasurable
      (ae_of_all _ fun p => le_of_eq (Complex.norm_exp_ofReal_mul_I _))
    refine hsm.congr (ae_of_all _ fun p => ?_)
    dsimp only
    rw [invEnergyMultiplier_apply]
    change Complex.exp _ * (c / 2 * ((invOnShellEnergy m hm p : ℂ) * starRingEnd ℂ (F p))) = _
    dsimp only [invOnShellEnergy]
    push_cast
    ring
  have h2_int : Integrable (fun p : Momentum =>
      Complex.exp ((2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
        (c * ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) * F (-p))) volume := by
    have hF : Integrable (fun p : Momentum => (invEnergyMultiplier m hm (complexNegSchwartz F)) p)
        volume := (invEnergyMultiplier m hm (complexNegSchwartz F)).integrable
    have hsm := (hF.const_mul (c / 2)).bdd_mul hphase_cont.aestronglyMeasurable
      (ae_of_all _ fun p => le_of_eq (Complex.norm_exp_ofReal_mul_I _))
    refine hsm.congr (ae_of_all _ fun p => ?_)
    dsimp only
    rw [invEnergyMultiplier_apply]
    change Complex.exp _ * (c / 2 * ((invOnShellEnergy m hm p : ℂ) * F (-p))) = _
    dsimp only [invOnShellEnergy]
    push_cast
    ring
  have hsplit : (fun p : Momentum =>
      Complex.exp ((2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) • cauchyPhiHat m hm f p) =
      fun p =>
        Complex.exp ((2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
          (c * ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) * starRingEnd ℂ (F p)) -
        Complex.exp ((2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
          (c * ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) * F (-p)) := by
    funext p
    simp only [smul_eq_mul, cauchyPhiHat, smul_apply, invEnergyMultiplier_apply, sub_apply]
    change Complex.exp _ *
        ((c / 2) * ((invOnShellEnergy m hm p : ℂ) * (starRingEnd ℂ (F p) - F (-p)))) = _
    dsimp only [invOnShellEnergy]
    push_cast
    ring
  rw [hsplit, integral_sub h1_int h2_int]
  have hterm1 : ∫ p : Momentum,
      Complex.exp ((2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
        (c * ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) * starRingEnd ℂ (F p)) =
      c * classicalWaveFourier m hm f (spacetimePoint 0 x) := by
    unfold classicalWaveFourier
    rw [PauliJordan.integral_massShell_eq_density, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    rw [inner_spacetimePoint_zero_embed, real_inner_comm x p, Complex.real_smul,
      ← massShellRestrictionSchwartz_eq m hm f p]
    ring
  have hterm2 : ∫ p : Momentum,
      Complex.exp ((2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
        (c * ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) * F (-p)) =
      c * starRingEnd ℂ (classicalWaveFourier m hm f (spacetimePoint 0 x)) := by
    have hmp : MeasurePreserving (MeasurableEquiv.neg Momentum) volume volume :=
      Measure.measurePreserving_neg volume
    have hneg := hmp.integral_comp'
      (g := fun p : Momentum =>
        Complex.exp ((2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) *
          (c * ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) * F (-p)))
    rw [← hneg]
    unfold classicalWaveFourier
    rw [PauliJordan.integral_massShell_eq_density, ← integral_conj (𝕜 := ℂ), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have hneg_w : onShellEnergy m hm (-p) = onShellEnergy m hm p := by
      simp [onShellEnergy]
    change Complex.exp ((2 * Real.pi * inner ℝ (-p) x : ℝ) * Complex.I) *
        (c * ((1 / (2 * onShellEnergy m hm (-p)) : ℝ) : ℂ) * F (-(-p))) =
      c * starRingEnd ℂ ((1 / (2 * onShellEnergy m hm p) : ℝ) •
        (Complex.exp ((2 * Real.pi * inner ℝ (WithLp.toLp 2 (spacetimePoint 0 x))
          (massShellEmbed m hm p) : ℝ) * Complex.I) *
          starRingEnd ℂ (massShellRestrictionFn m hm f p)))
    rw [hneg_w, neg_neg, inner_neg_left, inner_spacetimePoint_zero_embed, real_inner_comm x p,
      Complex.real_smul, map_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I, starRingEnd_self_apply,
      ← massShellRestrictionSchwartz_eq m hm f p]
    have hexp : ((2 * Real.pi * -inner ℝ x p : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * inner ℝ x p : ℝ) : ℂ) * -Complex.I := by
      push_cast; ring
    rw [hexp]
    ring
  rw [hterm1, hterm2]
  set Z := classicalWaveFourier m hm f (spacetimePoint 0 x)
  have hsub : Z - starRingEnd ℂ Z = 2 * (Z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.sub_re, Complex.sub_im] <;> ring
  unfold classicalWave
  dsimp only [c]
  rw [← mul_sub, hsub]
  push_cast
  have hIi : (-Complex.I) * (2 * (Z.im : ℂ) * Complex.I) = 2 * (Z.im : ℂ) := by
    calc (-Complex.I) * (2 * (Z.im : ℂ) * Complex.I)
        = -(2 * (Z.im : ℂ)) * (Complex.I * Complex.I) := by ring
      _ = -(2 * (Z.im : ℂ)) * (-1) := by rw [Complex.I_mul_I]
      _ = 2 * (Z.im : ℂ) := by ring
  rw [mul_assoc, hIi]

private theorem fourierInv_cauchyPiHat_eq (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x : Momentum) :
    FourierTransform.fourierInv (cauchyPiHat m hm f) x =
      ((PhysProof.CoordinateCurvature.pd 0 (classicalWave m hm f) (spacetimePoint 0 x) : ℝ) : ℂ) := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  let F := massShellRestrictionSchwartz m hm f
  let c : ℂ := ((canonicalWaveScale * Real.pi : ℝ) : ℂ)
  have h1_int : Integrable (fun p : Momentum =>
      Complex.exp ((2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) * (c * starRingEnd ℂ (F p))) volume := by
    have hF : Integrable (fun p : Momentum => complexConjSchwartz F p) volume :=
      (complexConjSchwartz F).integrable
    exact (hF.const_mul c).bdd_mul
      ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)).aestronglyMeasurable)
      (ae_of_all _ fun p => le_of_eq (Complex.norm_exp_ofReal_mul_I _))
  have h2_int : Integrable (fun p : Momentum =>
      Complex.exp ((2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) * (c * F (-p))) volume := by
    have hF : Integrable (fun p : Momentum => complexNegSchwartz F p) volume :=
      (complexNegSchwartz F).integrable
    exact (hF.const_mul c).bdd_mul
      ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)).aestronglyMeasurable)
      (ae_of_all _ fun p => le_of_eq (Complex.norm_exp_ofReal_mul_I _))
  have hsplit : (fun p : Momentum =>
      Complex.exp ((2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) • cauchyPiHat m hm f p) =
      fun p =>
        Complex.exp ((2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) * (c * starRingEnd ℂ (F p)) +
        Complex.exp ((2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) * (c * F (-p)) := by
    funext p
    simp only [smul_eq_mul, cauchyPiHat, smul_apply, add_apply]
    change Complex.exp _ * (c * (starRingEnd ℂ (F p) + F (-p))) = _
    ring
  rw [hsplit, integral_add h1_int h2_int]
  set D0 := classicalWaveFourierDeriv m hm f (spacetimePoint 0 x) (Pi.single 0 1)
  have hinner0 (p : Momentum) :
      inner ℝ (WithLp.toLp 2 (Pi.single (0 : Fin 4) (1 : ℝ) : MinkowskiSpace))
        (massShellEmbed m hm p) = onShellEnergy m hm p := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Fin.sum_univ_four]
    change onShellEnergy m hm p * 1 + p 0 * 0 + p 1 * 0 + p 2 * 0 = onShellEnergy m hm p
    ring
  have hterm1 : ∫ p : Momentum,
      Complex.exp ((2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) * (c * starRingEnd ℂ (F p)) =
      ((canonicalWaveScale : ℂ) * (-Complex.I)) * D0 := by
    dsimp only [D0]
    rw [classicalWaveFourierDeriv_apply, PauliJordan.integral_massShell_eq_density,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    rw [inner_spacetimePoint_zero_embed, real_inner_comm x p, hinner0, Complex.real_smul,
      ← massShellRestrictionSchwartz_eq m hm f p]
    have hω : (onShellEnergy m hm p : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm p).ne'
    dsimp only [c]
    set E := Complex.exp ((2 * Real.pi * inner ℝ x p : ℝ) * Complex.I)
    push_cast
    field_simp [hω]
    rw [Complex.I_sq]
    ring
  have hterm2 : ∫ p : Momentum,
      Complex.exp ((2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) * (c * F (-p)) =
      -((canonicalWaveScale : ℂ) * (-Complex.I)) * starRingEnd ℂ D0 := by
    have hmp : MeasurePreserving (MeasurableEquiv.neg Momentum) volume volume :=
      Measure.measurePreserving_neg volume
    have hneg := hmp.integral_comp'
      (g := fun p : Momentum =>
        Complex.exp ((2 * Real.pi * inner ℝ p x : ℝ) * Complex.I) * (c * F (-p)))
    rw [← hneg]
    dsimp only [D0]
    rw [classicalWaveFourierDeriv_apply, PauliJordan.integral_massShell_eq_density,
      ← integral_conj (𝕜 := ℂ), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    change Complex.exp ((2 * Real.pi * inner ℝ (-p) x : ℝ) * Complex.I) * (c * F (-(-p))) =
      -((canonicalWaveScale : ℂ) * (-Complex.I)) *
        starRingEnd ℂ ((1 / (2 * onShellEnergy m hm p) : ℝ) •
          (Complex.exp ((2 * Real.pi * inner ℝ (WithLp.toLp 2 (spacetimePoint 0 x))
            (massShellEmbed m hm p) : ℝ) * Complex.I) *
            starRingEnd ℂ (massShellRestrictionFn m hm f p) *
            ((2 * Real.pi * inner ℝ (WithLp.toLp 2 (Pi.single 0 1)) (massShellEmbed m hm p) : ℝ) *
              Complex.I)))
    rw [neg_neg, inner_neg_left, inner_spacetimePoint_zero_embed, real_inner_comm x p, hinner0]
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      Complex.conj_I, starRingEnd_self_apply, ← massShellRestrictionSchwartz_eq m hm f p]
    have hexp : ((2 * Real.pi * -inner ℝ x p : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * inner ℝ x p : ℝ) : ℂ) * -Complex.I := by
      push_cast; ring
    rw [hexp]
    have hω : (onShellEnergy m hm p : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm p).ne'
    dsimp only [c]
    set E := Complex.exp ((2 * Real.pi * inner ℝ x p : ℝ) * -Complex.I)
    push_cast
    field_simp [hω]
    rw [Complex.I_sq]
    ring
  rw [hterm1, hterm2, pd_classicalWave_eq]
  have hsub : D0 - starRingEnd ℂ D0 = 2 * (D0.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.sub_re, Complex.sub_im] <;> ring
  calc ((canonicalWaveScale : ℂ) * (-Complex.I)) * D0 +
        -((canonicalWaveScale : ℂ) * (-Complex.I)) * starRingEnd ℂ D0
      = ((canonicalWaveScale : ℂ) * (-Complex.I)) * (D0 - starRingEnd ℂ D0) := by ring
    _ = ((canonicalWaveScale : ℂ) * (-Complex.I)) * (2 * (D0.im : ℂ) * Complex.I) := by rw [hsub]
    _ = ((canonicalWaveScale * (2 * D0.im) : ℝ) : ℂ) := by
        push_cast
        have hIi : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
        linear_combination (2 * (canonicalWaveScale : ℂ) * (D0.im : ℂ)) * hIi

private theorem cauchyPhi0_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (x : Momentum) :
    cauchyPhi0 m hm f x = classicalWave m hm f (spacetimePoint 0 x) := by
  change (FourierTransform.fourierInv (cauchyPhiHat m hm f) x).re = _
  rw [fourierInv_cauchyPhiHat_eq, Complex.ofReal_re]

private theorem cauchyPi0_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (x : Momentum) :
    cauchyPi0 m hm f x =
      PhysProof.CoordinateCurvature.pd 0 (classicalWave m hm f) (spacetimePoint 0 x) := by
  change (FourierTransform.fourierInv (cauchyPiHat m hm f) x).re = _
  rw [fourierInv_cauchyPiHat_eq, Complex.ofReal_re]

private theorem spatialCoordinateDeriv_cauchyPhi0_apply (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (i : Fin 3) (x : Momentum) :
    PauliJordan.spatialCoordinateDeriv i (cauchyPhi0 m hm f) x =
      PhysProof.CoordinateCurvature.pd (Fin.succ i) (classicalWave m hm f) (spacetimePoint 0 x) := by
  let emb : Momentum →L[ℝ] MinkowskiSpace :=
    { toFun := spacetimePoint 0
      map_add' := fun a b => by
        ext j
        refine Fin.cases ?_ (fun k => ?_) j
        · simp [spacetimePoint]
        · simp [spacetimePoint]
      map_smul' := fun r a => by
        ext j
        refine Fin.cases ?_ (fun k => ?_) j
        · simp [spacetimePoint]
        · simp [spacetimePoint]
      cont := continuous_pi fun j => Fin.cases continuous_const
        (fun k => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k) j }
  have hfun : (cauchyPhi0 m hm f : Momentum → ℝ) = (classicalWave m hm f) ∘ emb :=
    funext fun y => cauchyPhi0_apply m hm f y
  change fderiv ℝ (cauchyPhi0 m hm f : Momentum → ℝ) x (EuclideanSpace.single i (1 : ℝ)) = _
  rw [hfun, ((differentiableAt_classicalWave m hm f (emb x)).hasFDerivAt.comp x emb.hasFDerivAt).fderiv]
  have hemb : emb (EuclideanSpace.single i (1 : ℝ)) = Pi.single (Fin.succ i) 1 := by
    ext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [emb, spacetimePoint]
    · by_cases hki : k = i
      · subst hki; simp [emb, spacetimePoint]
      · simp [emb, spacetimePoint, Pi.single_apply, Fin.succ_inj, hki]
  change fderiv ℝ (classicalWave m hm f) (spacetimePoint 0 x) (emb (EuclideanSpace.single i (1 : ℝ))) = _
  rw [hemb]
  rfl

private theorem classicalWaveStressEnergy_zero_eq (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x : Momentum) :
    classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0 =
      (1 / 2) * (cauchyPi0 m hm f x) ^ 2 +
      (1 / 2) * ∑ i : Fin 3, (PauliJordan.spatialCoordinateDeriv i (cauchyPhi0 m hm f) x) ^ 2 +
      (2 * Real.pi * m) ^ 2 * (cauchyPhi0 m hm f x) ^ 2 / 2 := by
  unfold classicalWaveStressEnergy scalarStressEnergy scalarKinetic classicalMassPotential
  have hmink_inv : (minkowskiMat (d := 4))⁻¹ = minkowskiMat (d := 4) :=
    Matrix.inv_eq_right_inv (minkowskiMat_mul_self (d := 4))
  rw [hmink_inv]
  simp only [Matrix.of_apply, Fin.sum_univ_four, Fin.sum_univ_three, minkowskiMat,
    Matrix.diagonal_apply, minkowskiDiag]
  have hd1 : PauliJordan.spatialCoordinateDeriv 0 (cauchyPhi0 m hm f) x =
      PhysProof.CoordinateCurvature.pd 1 (classicalWave m hm f) (spacetimePoint 0 x) :=
    spatialCoordinateDeriv_cauchyPhi0_apply m hm f 0 x
  have hd2 : PauliJordan.spatialCoordinateDeriv 1 (cauchyPhi0 m hm f) x =
      PhysProof.CoordinateCurvature.pd 2 (classicalWave m hm f) (spacetimePoint 0 x) :=
    spatialCoordinateDeriv_cauchyPhi0_apply m hm f 1 x
  have hd3 : PauliJordan.spatialCoordinateDeriv 2 (cauchyPhi0 m hm f) x =
      PhysProof.CoordinateCurvature.pd 3 (classicalWave m hm f) (spacetimePoint 0 x) :=
    spatialCoordinateDeriv_cauchyPhi0_apply m hm f 2 x
  rw [← cauchyPhi0_apply m hm f x, ← cauchyPi0_apply m hm f x, ← hd1, ← hd2, ← hd3]
  norm_num
  ring

private def cauchyToOneParticleSchwartz (m : ℝ) (hm : 0 < m)
    (φ π : PauliJordan.SpatialSchwartz) : SchwartzMap Momentum ℂ :=
  (canonicalWaveScale : ℂ) • PauliJordan.spatialInverseFourier π -
    (Complex.I * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) •
      PauliJordan.energyMultiplier m hm (PauliJordan.spatialInverseFourier φ)

private def cauchyToOneParticle (m : ℝ) (hm : 0 < m)
    (φ π : PauliJordan.SpatialSchwartz) : OneParticleSpace m hm :=
  (cauchyToOneParticleSchwartz m hm φ π).toLp 2 (massShellMeasure m hm)

private theorem cauchyToOneParticle_add (m : ℝ) (hm : 0 < m)
    (φ₁ π₁ φ₂ π₂ : PauliJordan.SpatialSchwartz) :
    cauchyToOneParticle m hm (φ₁ + φ₂) (π₁ + π₂) =
      cauchyToOneParticle m hm φ₁ π₁ + cauchyToOneParticle m hm φ₂ π₂ := by
  unfold cauchyToOneParticle
  have hsch : cauchyToOneParticleSchwartz m hm (φ₁ + φ₂) (π₁ + π₂) =
      cauchyToOneParticleSchwartz m hm φ₁ π₁ + cauchyToOneParticleSchwartz m hm φ₂ π₂ := by
    ext p
    simp only [cauchyToOneParticleSchwartz, sub_apply, smul_apply, add_apply, map_add, smul_eq_mul]
    ring
  rw [hsch]
  exact (SchwartzMap.toLpCLM ℂ ℂ 2 (massShellMeasure m hm)).map_add _ _

private theorem cauchyToOneParticle_sub (m : ℝ) (hm : 0 < m)
    (φ₁ π₁ φ₂ π₂ : PauliJordan.SpatialSchwartz) :
    cauchyToOneParticle m hm (φ₁ - φ₂) (π₁ - π₂) =
      cauchyToOneParticle m hm φ₁ π₁ - cauchyToOneParticle m hm φ₂ π₂ := by
  unfold cauchyToOneParticle
  have hsch : cauchyToOneParticleSchwartz m hm (φ₁ - φ₂) (π₁ - π₂) =
      cauchyToOneParticleSchwartz m hm φ₁ π₁ - cauchyToOneParticleSchwartz m hm φ₂ π₂ := by
    ext p
    simp only [cauchyToOneParticleSchwartz, sub_apply, smul_apply, map_sub, smul_eq_mul]
    ring
  rw [hsch]
  exact (SchwartzMap.toLpCLM ℂ ℂ 2 (massShellMeasure m hm)).map_sub _ _

private theorem cauchyToOneParticle_smul (m : ℝ) (hm : 0 < m) (r : ℝ)
    (φ π : PauliJordan.SpatialSchwartz) :
    cauchyToOneParticle m hm (r • φ) (r • π) = r • cauchyToOneParticle m hm φ π := by
  unfold cauchyToOneParticle
  have hsch : cauchyToOneParticleSchwartz m hm (r • φ) (r • π) =
      (r : ℂ) • cauchyToOneParticleSchwartz m hm φ π := by
    ext p
    simp only [cauchyToOneParticleSchwartz, sub_apply, smul_apply,
      PauliJordan.energyMultiplier_apply, map_smul, Complex.real_smul, smul_eq_mul]
    ring
  rw [hsch]
  change (SchwartzMap.toLpCLM ℂ ℂ 2 (massShellMeasure m hm))
      ((r : ℂ) • cauchyToOneParticleSchwartz m hm φ π) =
    r • (SchwartzMap.toLpCLM ℂ ℂ 2 (massShellMeasure m hm))
      (cauchyToOneParticleSchwartz m hm φ π)
  rw [map_smul]
  exact algebraMap_smul ℂ r _

private theorem cauchyToOneParticle_inner_eq (m : ℝ) (hm : 0 < m)
    (φ₁ π₁ φ₂ π₂ : PauliJordan.SpatialSchwartz) :
    inner ℂ (cauchyToOneParticle m hm φ₁ π₁) (cauchyToOneParticle m hm φ₂ π₂) =
      ∫ p : Momentum,
        starRingEnd ℂ (cauchyToOneParticleSchwartz m hm φ₁ π₁ p) *
          cauchyToOneParticleSchwartz m hm φ₂ π₂ p
        ∂(massShellMeasure m hm) := by
  change inner ℂ ((cauchyToOneParticleSchwartz m hm φ₁ π₁).toLp 2 (massShellMeasure m hm))
      ((cauchyToOneParticleSchwartz m hm φ₂ π₂).toLp 2 (massShellMeasure m hm)) = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [SchwartzMap.coeFn_toLp (cauchyToOneParticleSchwartz m hm φ₁ π₁) (p := 2) (by norm_num)
      (massShellMeasure m hm),
    SchwartzMap.coeFn_toLp (cauchyToOneParticleSchwartz m hm φ₂ π₂) (p := 2) (by norm_num)
      (massShellMeasure m hm)] with p hp1 hp2
  rw [hp1, hp2]
  simp only [RCLike.inner_apply]
  ring

private theorem cauchyToOneParticle_norm_sq_le (m : ℝ) (hm : 0 < m)
    (φ π : PauliJordan.SpatialSchwartz) :
    (2 * Real.pi * m) * ‖cauchyToOneParticle m hm φ π‖ ^ 2 ≤
      (∫ x : Momentum, (π x) ^ 2) +
      (∑ i : Fin 3, ∫ x : Momentum, (PauliJordan.spatialCoordinateDeriv i φ x) ^ 2) +
      (2 * Real.pi * m) ^ 2 * (∫ x : Momentum, (φ x) ^ 2) := by
  have hnorm_eq : ‖cauchyToOneParticle m hm φ π‖ ^ 2 =
      ∫ p : Momentum, ‖cauchyToOneParticleSchwartz m hm φ π p‖ ^ 2 ∂(massShellMeasure m hm) := by
    have h1 := cauchyToOneParticle_inner_eq m hm φ π φ π
    have hre := congrArg Complex.re h1
    change RCLike.re (inner ℂ (cauchyToOneParticle m hm φ π) (cauchyToOneParticle m hm φ π)) = _ at hre
    rw [inner_self_eq_norm_sq (𝕜 := ℂ)] at hre
    rw [hre]
    have hfun : (fun p : Momentum =>
        starRingEnd ℂ (cauchyToOneParticleSchwartz m hm φ π p) *
          cauchyToOneParticleSchwartz m hm φ π p) =
        fun p => ((‖cauchyToOneParticleSchwartz m hm φ π p‖ ^ 2 : ℝ) : ℂ) := by
      funext p
      rw [Complex.conj_mul', Complex.ofReal_pow]
    rw [hfun, integral_complex_ofReal, Complex.ofReal_re]
  rw [hnorm_eq]
  have hdens : ∫ p : Momentum, ‖cauchyToOneParticleSchwartz m hm φ π p‖ ^ 2
        ∂(massShellMeasure m hm) =
      ∫ p : Momentum, (1 / (2 * onShellEnergy m hm p)) *
        ‖cauchyToOneParticleSchwartz m hm φ π p‖ ^ 2 := by
    have hc := congrArg Complex.re (PauliJordan.integral_massShell_eq_density m hm
      (fun p => ((‖cauchyToOneParticleSchwartz m hm φ π p‖ ^ 2 : ℝ) : ℂ)))
    rw [integral_complex_ofReal, Complex.ofReal_re] at hc
    rw [hc]
    have hfun : (fun p : Momentum =>
        (1 / (2 * onShellEnergy m hm p) : ℝ) •
          ((‖cauchyToOneParticleSchwartz m hm φ π p‖ ^ 2 : ℝ) : ℂ)) =
        fun p => (((1 / (2 * onShellEnergy m hm p)) *
          ‖cauchyToOneParticleSchwartz m hm φ π p‖ ^ 2 : ℝ) : ℂ) := by
      funext p
      rw [Complex.real_smul, Complex.ofReal_mul]
    rw [hfun, integral_complex_ofReal, Complex.ofReal_re]
  rw [hdens, ← integral_const_mul]
  let gπ : Momentum → ℝ := fun p => ‖PauliJordan.spatialInverseFourier π p‖ ^ 2
  let gφ : Momentum → ℝ := fun p => ‖PauliJordan.spatialInverseFourier φ p‖ ^ 2
  let ggrad : Momentum → ℝ := fun p =>
    ∑ i : Fin 3, (2 * Real.pi) ^ 2 * ((p i) ^ 2 * ‖PauliJordan.spatialInverseFourier φ p‖ ^ 2)
  have hgπ_int : Integrable gπ volume := by
    have h := L2.integrable_inner (𝕜 := ℂ) ((PauliJordan.spatialInverseFourier π).toLp 2 volume)
      ((PauliJordan.spatialInverseFourier π).toLp 2 volume)
    refine (Complex.reCLM.integrable_comp h).congr ?_
    filter_upwards [SchwartzMap.coeFn_toLp (PauliJordan.spatialInverseFourier π) (p := 2) (by norm_num) volume] with p hp
    change RCLike.re (inner ℂ _ _) = ‖PauliJordan.spatialInverseFourier π p‖ ^ 2
    rw [hp]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  have hgφ_int : Integrable gφ volume := by
    have h := L2.integrable_inner (𝕜 := ℂ) ((PauliJordan.spatialInverseFourier φ).toLp 2 volume)
      ((PauliJordan.spatialInverseFourier φ).toLp 2 volume)
    refine (Complex.reCLM.integrable_comp h).congr ?_
    filter_upwards [SchwartzMap.coeFn_toLp (PauliJordan.spatialInverseFourier φ) (p := 2) (by norm_num) volume] with p hp
    change RCLike.re (inner ℂ _ _) = ‖PauliJordan.spatialInverseFourier φ p‖ ^ 2
    rw [hp]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  have hggrad_term_int (i : Fin 3) : Integrable (fun p : Momentum =>
      (2 * Real.pi) ^ 2 * ((p i) ^ 2 * ‖PauliJordan.spatialInverseFourier φ p‖ ^ 2)) volume := by
    have h := L2.integrable_inner (𝕜 := ℂ)
      ((PauliJordan.spatialInverseFourier (PauliJordan.spatialCoordinateDeriv i φ)).toLp 2 volume)
      ((PauliJordan.spatialInverseFourier (PauliJordan.spatialCoordinateDeriv i φ)).toLp 2 volume)
    refine (Complex.reCLM.integrable_comp h).congr ?_
    filter_upwards [SchwartzMap.coeFn_toLp
      (PauliJordan.spatialInverseFourier (PauliJordan.spatialCoordinateDeriv i φ)) (p := 2) (by norm_num) volume] with p hp
    change RCLike.re (inner ℂ _ _) = _
    rw [hp, ← norm_sq_eq_re_inner (𝕜 := ℂ), PauliJordan.spatialInverseFourier_coordinateDeriv,
      norm_mul, norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    simp only [mul_pow, sq_abs]
    ring
  have hggrad_int : Integrable ggrad volume := by
    have hfun : ggrad = fun p =>
        ((2 * Real.pi) ^ 2 * ((p 0) ^ 2 * ‖PauliJordan.spatialInverseFourier φ p‖ ^ 2) +
          (2 * Real.pi) ^ 2 * ((p 1) ^ 2 * ‖PauliJordan.spatialInverseFourier φ p‖ ^ 2)) +
        (2 * Real.pi) ^ 2 * ((p 2) ^ 2 * ‖PauliJordan.spatialInverseFourier φ p‖ ^ 2) := by
      funext p; dsimp only [ggrad]; rw [Fin.sum_univ_three]
    rw [hfun]
    exact ((hggrad_term_int 0).add (hggrad_term_int 1)).add (hggrad_term_int 2)
  have hRHS_int : Integrable (fun p : Momentum => gπ p + ggrad p + (2 * Real.pi * m) ^ 2 * gφ p)
      volume := (hgπ_int.add hggrad_int).add (hgφ_int.const_mul _)
  have hpt (p : Momentum) :
      (2 * Real.pi * m) * ((1 / (2 * onShellEnergy m hm p)) *
        ‖cauchyToOneParticleSchwartz m hm φ π p‖ ^ 2) ≤
      gπ p + ggrad p + (2 * Real.pi * m) ^ 2 * gφ p := by
    let a : ℂ := (canonicalWaveScale : ℂ) * PauliJordan.spatialInverseFourier π p
    let b : ℂ := (Complex.I * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
      ((onShellEnergy m hm p : ℂ) * PauliJordan.spatialInverseFourier φ p)
    have hsub_sq : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
      have h1 : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
      have h2 : ‖a - b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    have hna : ‖a‖ ^ 2 = (1 / (2 * Real.pi)) * gπ p := by
      dsimp only [a, gπ, canonicalWaveScale]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
        one_div, inv_pow, Real.sq_sqrt (by positivity), ← one_div]
    have hnb : ‖b‖ ^ 2 = (2 * Real.pi) * (onShellEnergy m hm p) ^ 2 * gφ p := by
      dsimp only [b, gφ]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_real,
        Real.norm_of_nonneg (onShellEnergy_pos m hm p).le, mul_pow, mul_pow,
        Real.sq_sqrt (by positivity)]
      ring
    have hωpos : 0 < onShellEnergy m hm p := onShellEnergy_pos m hm p
    have hmle : m ≤ onShellEnergy m hm p := onShellEnergy_ge_mass m hm p
    have hdiv_le : m / onShellEnergy m hm p ≤ 1 := (div_le_one hωpos).mpr hmle
    have hsum_sq : (onShellEnergy m hm p) ^ 2 = (∑ i : Fin 3, (p i) ^ 2) + m ^ 2 := by
      rw [onShellEnergy_sq, PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs]
    have hLHS_eq : cauchyToOneParticleSchwartz m hm φ π p = a - b := by
      simp only [cauchyToOneParticleSchwartz, sub_apply, smul_apply,
        PauliJordan.energyMultiplier_apply, smul_eq_mul, a, b]
    rw [hLHS_eq]
    have hstep1 : (2 * Real.pi * m) * ((1 / (2 * onShellEnergy m hm p)) * ‖a - b‖ ^ 2) ≤
        (2 * Real.pi * m) * ((1 / (2 * onShellEnergy m hm p)) * (2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub_sq (by positivity)) (by positivity)
    have halg : (2 * Real.pi * m) * ((1 / (2 * onShellEnergy m hm p)) *
          (2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2)) =
        (m / onShellEnergy m hm p) * (gπ p + (2 * Real.pi) ^ 2 * (onShellEnergy m hm p) ^ 2 * gφ p) := by
      rw [hna, hnb]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hωne : onShellEnergy m hm p ≠ 0 := hωpos.ne'
      field_simp [hpi, hωne]
    have hstep2 : (m / onShellEnergy m hm p) *
          (gπ p + (2 * Real.pi) ^ 2 * (onShellEnergy m hm p) ^ 2 * gφ p) ≤
        1 * (gπ p + (2 * Real.pi) ^ 2 * (onShellEnergy m hm p) ^ 2 * gφ p) :=
      mul_le_mul_of_nonneg_right hdiv_le (by dsimp only [gπ, gφ]; positivity)
    have hRHS_eq : 1 * (gπ p + (2 * Real.pi) ^ 2 * (onShellEnergy m hm p) ^ 2 * gφ p) =
        gπ p + ggrad p + (2 * Real.pi * m) ^ 2 * gφ p := by
      rw [one_mul, hsum_sq]
      dsimp only [ggrad, gφ]
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      ring
    linarith [hstep1, halg, hstep2, hRHS_eq]
  have hLHS_int : Integrable (fun p : Momentum =>
      (2 * Real.pi * m) * ((1 / (2 * onShellEnergy m hm p)) *
        ‖cauchyToOneParticleSchwartz m hm φ π p‖ ^ 2)) volume := by
    refine hRHS_int.mono' ?_ (ae_of_all _ fun p => ?_)
    · exact (continuous_const.mul ((continuous_const.div
        (continuous_const.mul (onShellEnergy_contDiff m hm).continuous)
        (fun q => (mul_pos two_pos (onShellEnergy_pos m hm q)).ne')).mul
        ((cauchyToOneParticleSchwartz m hm φ π).continuous.norm.pow 2))).aestronglyMeasurable
    · have hnn : 0 ≤ (2 * Real.pi * m) * ((1 / (2 * onShellEnergy m hm p)) *
          ‖cauchyToOneParticleSchwartz m hm φ π p‖ ^ 2) :=
        mul_nonneg (by positivity)
          (mul_nonneg (div_nonneg zero_le_one (mul_pos two_pos (onShellEnergy_pos m hm p)).le)
            (sq_nonneg _))
      rw [Real.norm_of_nonneg hnn]
      exact hpt p
  have hgg_int : Integrable (fun p : Momentum => gπ p + ggrad p) volume :=
    hgπ_int.add hggrad_int
  calc ∫ p : Momentum, (2 * Real.pi * m) * ((1 / (2 * onShellEnergy m hm p)) *
          ‖cauchyToOneParticleSchwartz m hm φ π p‖ ^ 2)
      ≤ ∫ p : Momentum, (gπ p + ggrad p + (2 * Real.pi * m) ^ 2 * gφ p) :=
        integral_mono hLHS_int hRHS_int hpt
    _ = (∫ p : Momentum, gπ p) + (∫ p : Momentum, ggrad p) +
          (2 * Real.pi * m) ^ 2 * (∫ p : Momentum, gφ p) := by
        rw [integral_add hgg_int (hgφ_int.const_mul _),
          integral_add hgπ_int hggrad_int, integral_const_mul]
    _ = (∫ x : Momentum, (π x) ^ 2) +
          (∑ i : Fin 3, ∫ x : Momentum, (PauliJordan.spatialCoordinateDeriv i φ x) ^ 2) +
          (2 * Real.pi * m) ^ 2 * (∫ x : Momentum, (φ x) ^ 2) := by
        rw [spatialInverseFourier_norm_sq_integral π, spatialInverseFourier_norm_sq_integral φ]
        congr 2
        have hg_sum : ∫ p : Momentum, ggrad p =
            (∫ p : Momentum, (2 * Real.pi) ^ 2 * ((p 0) ^ 2 * ‖PauliJordan.spatialInverseFourier φ p‖ ^ 2)) +
            (∫ p : Momentum, (2 * Real.pi) ^ 2 * ((p 1) ^ 2 * ‖PauliJordan.spatialInverseFourier φ p‖ ^ 2)) +
            (∫ p : Momentum, (2 * Real.pi) ^ 2 * ((p 2) ^ 2 * ‖PauliJordan.spatialInverseFourier φ p‖ ^ 2)) := by
          have hfun (p : Momentum) : ggrad p =
              ((2 * Real.pi) ^ 2 * ((p 0) ^ 2 * ‖PauliJordan.spatialInverseFourier φ p‖ ^ 2) +
                (2 * Real.pi) ^ 2 * ((p 1) ^ 2 * ‖PauliJordan.spatialInverseFourier φ p‖ ^ 2)) +
              (2 * Real.pi) ^ 2 * ((p 2) ^ 2 * ‖PauliJordan.spatialInverseFourier φ p‖ ^ 2) := by
            dsimp only [ggrad]; rw [Fin.sum_univ_three]
          simp_rw [hfun]
          have h01 : Integrable (fun p : Momentum =>
              (2 * Real.pi) ^ 2 * ((p 0) ^ 2 * ‖PauliJordan.spatialInverseFourier φ p‖ ^ 2) +
              (2 * Real.pi) ^ 2 * ((p 1) ^ 2 * ‖PauliJordan.spatialInverseFourier φ p‖ ^ 2)) volume :=
            (hggrad_term_int 0).add (hggrad_term_int 1)
          rw [integral_add h01 (hggrad_term_int 2),
            integral_add (hggrad_term_int 0) (hggrad_term_int 1)]
        rw [hg_sum, Fin.sum_univ_three, integral_const_mul, integral_const_mul, integral_const_mul,
          spatialInverseFourier_coordDeriv_norm_sq 0 φ,
          spatialInverseFourier_coordDeriv_norm_sq 1 φ,
          spatialInverseFourier_coordDeriv_norm_sq 2 φ]

private theorem cauchyToOneParticle_cauchyData_eq (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    cauchyToOneParticle m hm (cauchyPhi0 m hm f) (cauchyPi0 m hm f) =
      massShellRestriction m hm f := by
  have hphi_hat (p : Momentum) :
      PauliJordan.spatialInverseFourier (cauchyPhi0 m hm f) p = cauchyPhiHat m hm f (-p) := by
    have hcomp : SchwartzMap.postcompCLM Complex.ofRealCLM (cauchyPhi0 m hm f) =
        FourierTransform.fourierInv (cauchyPhiHat m hm f) := by
      ext x
      change ((cauchyPhi0 m hm f x : ℝ) : ℂ) = _
      rw [cauchyPhi0_apply, fourierInv_cauchyPhiHat_eq]
    change FourierTransform.fourierInv (SchwartzMap.postcompCLM Complex.ofRealCLM (cauchyPhi0 m hm f)) p = _
    rw [hcomp, cut_fourierInv_fourierInv_mom]
  have hpi_hat (p : Momentum) :
      PauliJordan.spatialInverseFourier (cauchyPi0 m hm f) p = cauchyPiHat m hm f (-p) := by
    have hcomp : SchwartzMap.postcompCLM Complex.ofRealCLM (cauchyPi0 m hm f) =
        FourierTransform.fourierInv (cauchyPiHat m hm f) := by
      ext x
      change ((cauchyPi0 m hm f x : ℝ) : ℂ) = _
      rw [cauchyPi0_apply, fourierInv_cauchyPiHat_eq]
    change FourierTransform.fourierInv (SchwartzMap.postcompCLM Complex.ofRealCLM (cauchyPi0 m hm f)) p = _
    rw [hcomp, cut_fourierInv_fourierInv_mom]
  have hsch : cauchyToOneParticleSchwartz m hm (cauchyPhi0 m hm f) (cauchyPi0 m hm f) =
      massShellRestrictionSchwartz m hm f := by
    ext p
    simp only [cauchyToOneParticleSchwartz, SchwartzMap.sub_apply, SchwartzMap.smul_apply,
      PauliJordan.energyMultiplier_apply, hphi_hat, hpi_hat, smul_eq_mul]
    simp only [cauchyPiHat, cauchyPhiHat, SchwartzMap.smul_apply, invEnergyMultiplier_apply,
      SchwartzMap.add_apply, SchwartzMap.sub_apply, smul_eq_mul]
    change (canonicalWaveScale : ℂ) * (((canonicalWaveScale * Real.pi : ℝ) : ℂ) *
          (starRingEnd ℂ (massShellRestrictionSchwartz m hm f (-p)) +
            massShellRestrictionSchwartz m hm f (-(-p)))) -
        (Complex.I * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
          ((onShellEnergy m hm p : ℂ) *
            ((((canonicalWaveScale : ℂ) * (-Complex.I)) / 2) *
              ((invOnShellEnergy m hm (-p) : ℂ) *
                (starRingEnd ℂ (massShellRestrictionSchwartz m hm f (-p)) -
                  massShellRestrictionSchwartz m hm f (-(-p)))))) =
      massShellRestrictionSchwartz m hm f p
    have hneg_w : invOnShellEnergy m hm (-p) = invOnShellEnergy m hm p := by
      simp [invOnShellEnergy, onShellEnergy]
    have hω_inv : (onShellEnergy m hm p : ℂ) * (invOnShellEnergy m hm p : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_comm, invOnShellEnergy_mul_self, Complex.ofReal_one]
    have hc1 : (canonicalWaveScale : ℂ) * ((canonicalWaveScale * Real.pi : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul]
      have hr : canonicalWaveScale * (canonicalWaveScale * Real.pi) = 1 / 2 := by
        unfold canonicalWaveScale
        have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hrt : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hrt, hpi]
        linarith
      rw [hr]
      push_cast; rfl
    have hc2 : (Complex.I * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
        (((canonicalWaveScale : ℂ) * (-Complex.I)) / 2) = 1 / 2 := by
      have hr : Real.sqrt (2 * Real.pi) * canonicalWaveScale = 1 := by
        unfold canonicalWaveScale
        exact mul_one_div_cancel (Real.sqrt_pos.mpr (by positivity)).ne'
      have hrC : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (canonicalWaveScale : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, hr, Complex.ofReal_one]
      have hIi : Complex.I * (-Complex.I) = 1 := by
        rw [mul_neg, Complex.I_mul_I, neg_neg]
      calc (Complex.I * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
            (((canonicalWaveScale : ℂ) * (-Complex.I)) / 2)
          = ((Complex.I * (-Complex.I)) *
              (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (canonicalWaveScale : ℂ))) / 2 := by ring
        _ = 1 / 2 := by rw [hIi, hrC, mul_one]
    rw [neg_neg, hneg_w]
    set A := starRingEnd ℂ (massShellRestrictionSchwartz m hm f (-p))
    set B := massShellRestrictionSchwartz m hm f p
    calc (canonicalWaveScale : ℂ) * (((canonicalWaveScale * Real.pi : ℝ) : ℂ) * (A + B)) -
          (Complex.I * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
            ((onShellEnergy m hm p : ℂ) *
              ((((canonicalWaveScale : ℂ) * (-Complex.I)) / 2) *
                ((invOnShellEnergy m hm p : ℂ) * (A - B))))
        = ((canonicalWaveScale : ℂ) * ((canonicalWaveScale * Real.pi : ℝ) : ℂ)) * (A + B) -
          (((Complex.I * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
              (((canonicalWaveScale : ℂ) * (-Complex.I)) / 2)) *
            ((onShellEnergy m hm p : ℂ) * (invOnShellEnergy m hm p : ℂ))) * (A - B) := by ring
      _ = (1 / 2) * (A + B) - ((1 / 2) * 1) * (A - B) := by rw [hc1, hc2, hω_inv]
      _ = B := by ring
  unfold cauchyToOneParticle massShellRestriction
  rw [hsch]
  apply Lp.ext
  filter_upwards [SchwartzMap.coeFn_toLp (massShellRestrictionSchwartz m hm f) (p := 2) (by norm_num)
      (massShellMeasure m hm),
    MemLp.coeFn_toLp (massShellRestrictionFn_memLp m hm f)] with p hp1 hp2
  rw [hp1, hp2, massShellRestrictionSchwartz_eq]

private theorem cauchyToOneParticle_symplectic (m : ℝ) (hm : 0 < m)
    (φ₁ π₁ φ₂ π₂ : PauliJordan.SpatialSchwartz) :
    -(inner ℂ (cauchyToOneParticle m hm φ₁ π₁) (cauchyToOneParticle m hm φ₂ π₂)).im =
      (1 / 2) * ∫ x : Momentum, (π₁ x * φ₂ x - φ₁ x * π₂ x) := by
  rw [cauchyToOneParticle_inner_eq, PauliJordan.integral_massShell_eq_density]
  let φh₁ := PauliJordan.spatialInverseFourier φ₁
  let πh₁ := PauliJordan.spatialInverseFourier π₁
  let φh₂ := PauliJordan.spatialInverseFourier φ₂
  let πh₂ := PauliJordan.spatialInverseFourier π₂
  let t1 : Momentum → ℂ := fun p =>
    ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ) *
      (((canonicalWaveScale : ℂ) * (canonicalWaveScale : ℂ)) * (starRingEnd ℂ (πh₁ p) * πh₂ p))
  let t2 : Momentum → ℂ := fun p =>
    ((Real.pi * onShellEnergy m hm p : ℝ) : ℂ) * (starRingEnd ℂ (φh₁ p) * φh₂ p)
  let t3 : Momentum → ℂ := fun p => (Complex.I / 2) * (starRingEnd ℂ (φh₁ p) * πh₂ p)
  let t4 : Momentum → ℂ := fun p => (-(Complex.I / 2)) * (starRingEnd ℂ (πh₁ p) * φh₂ p)
  have ht_int_prod (a b : SchwartzMap Momentum ℂ) :
      Integrable (fun p : Momentum => starRingEnd ℂ (a p) * b p) volume := by
    have h := L2.integrable_inner (𝕜 := ℂ) (a.toLp 2 volume) (b.toLp 2 volume)
    refine h.congr ?_
    filter_upwards [SchwartzMap.coeFn_toLp a (p := 2) (by norm_num) volume,
      SchwartzMap.coeFn_toLp b (p := 2) (by norm_num) volume] with p ha hb
    rw [ha, hb]
    simp only [RCLike.inner_apply]
    ring
  have ht1_int : Integrable t1 volume := by
    have h := (ht_int_prod πh₁ (invEnergyMultiplier m hm πh₂)).const_mul
      (((canonicalWaveScale : ℂ) * (canonicalWaveScale : ℂ)) / 2)
    refine h.congr (ae_of_all _ fun p => ?_)
    dsimp only [t1]
    rw [invEnergyMultiplier_apply]
    dsimp only [invOnShellEnergy]
    push_cast
    ring
  have ht2_int : Integrable t2 volume := by
    have h := (ht_int_prod φh₁ (PauliJordan.energyMultiplier m hm φh₂)).const_mul (Real.pi : ℂ)
    refine h.congr (ae_of_all _ fun p => ?_)
    dsimp only [t2]
    rw [PauliJordan.energyMultiplier_apply]
    push_cast
    ring
  have ht3_int : Integrable t3 volume := (ht_int_prod φh₁ πh₂).const_mul _
  have ht4_int : Integrable t4 volume := (ht_int_prod πh₁ φh₂).const_mul _
  have hfun : (fun p : Momentum =>
      (1 / (2 * onShellEnergy m hm p) : ℝ) •
        (starRingEnd ℂ (cauchyToOneParticleSchwartz m hm φ₁ π₁ p) *
          cauchyToOneParticleSchwartz m hm φ₂ π₂ p)) =
      fun p => t1 p + t2 p + t3 p + t4 p := by
    funext p
    simp only [cauchyToOneParticleSchwartz, sub_apply, smul_apply,
      PauliJordan.energyMultiplier_apply, smul_eq_mul, Complex.real_smul, map_sub, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    dsimp only [t1, t2, t3, t4, φh₁, πh₁, φh₂, πh₂]
    have hω : (onShellEnergy m hm p : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm p).ne'
    have hrt : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (canonicalWaveScale : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]
      unfold canonicalWaveScale
      rw [mul_one_div_cancel (Real.sqrt_pos.mpr (by positivity)).ne', Complex.ofReal_one]
    have hrt2 : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ^ 2 = (2 * Real.pi : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
      push_cast; rfl
    have hIi : Complex.I * Complex.I = -1 := Complex.I_mul_I
    push_cast
    field_simp [hω]
    linear_combination
      -(starRingEnd ℂ (φh₁ p) * φh₂ p * (onShellEnergy m hm p : ℂ) ^ 2) *
        (Complex.I ^ 2 * hrt2 + (2 * (Real.pi : ℂ)) * hIi) +
      (starRingEnd ℂ (φh₁ p) * πh₂ p * (onShellEnergy m hm p : ℂ) * Complex.I) * hrt -
      (starRingEnd ℂ (πh₁ p) * φh₂ p * (onShellEnergy m hm p : ℂ) * Complex.I) * hrt
  have ht12_int : Integrable (fun p => t1 p + t2 p) volume := ht1_int.add ht2_int
  have ht123_int : Integrable (fun p => t1 p + t2 p + t3 p) volume := ht12_int.add ht3_int
  rw [hfun, integral_add ht123_int ht4_int, integral_add ht12_int ht3_int, integral_add ht1_int ht2_int]
  have him_zero_of_conj_neg (g : Momentum → ℂ) (hgn : ∀ p, g (-p) = starRingEnd ℂ (g p)) :
      (∫ p : Momentum, g p).im = 0 := by
    have h1 : ∫ p : Momentum, g p = starRingEnd ℂ (∫ p : Momentum, g p) := by
      have hmp : MeasurePreserving (MeasurableEquiv.neg Momentum) volume volume :=
        Measure.measurePreserving_neg volume
      have hneg := hmp.integral_comp' (g := g)
      calc ∫ p : Momentum, g p
          = ∫ p : Momentum, g (-p) := hneg.symm
        _ = ∫ p : Momentum, starRingEnd ℂ (g p) := integral_congr_ae (ae_of_all _ hgn)
        _ = starRingEnd ℂ (∫ p : Momentum, g p) := integral_conj (𝕜 := ℂ)
    have him := congrArg Complex.im h1
    rw [Complex.conj_im] at him
    linarith
  have ht1_im : (∫ p : Momentum, t1 p).im = 0 := by
    refine him_zero_of_conj_neg t1 fun p => ?_
    dsimp only [t1, πh₁, πh₂]
    have hneg_w : onShellEnergy m hm (-p) = onShellEnergy m hm p := by simp [onShellEnergy]
    rw [hneg_w, PauliJordan.spatialInverseFourier_neg, PauliJordan.spatialInverseFourier_neg]
    simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  have ht2_im : (∫ p : Momentum, t2 p).im = 0 := by
    refine him_zero_of_conj_neg t2 fun p => ?_
    dsimp only [t2, φh₁, φh₂]
    have hneg_w : onShellEnergy m hm (-p) = onShellEnergy m hm p := by simp [onShellEnergy]
    rw [hneg_w, PauliJordan.spatialInverseFourier_neg, PauliJordan.spatialInverseFourier_neg]
    simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  have ht3_val : ∫ p : Momentum, t3 p = (Complex.I / 2) * ((∫ x : Momentum, φ₁ x * π₂ x : ℝ) : ℂ) := by
    dsimp only [t3]
    rw [integral_const_mul, spatialInverseFourier_plancherel]
  have ht4_val : ∫ p : Momentum, t4 p = (-(Complex.I / 2)) * ((∫ x : Momentum, π₁ x * φ₂ x : ℝ) : ℂ) := by
    dsimp only [t4]
    rw [integral_const_mul, spatialInverseFourier_plancherel]
  rw [Complex.add_im, Complex.add_im, Complex.add_im, ht1_im, ht2_im, zero_add, zero_add,
    ht3_val, ht4_val]
  have hre3 : ((Complex.I / 2) * ((∫ x : Momentum, φ₁ x * π₂ x : ℝ) : ℂ)).im =
      (1 / 2) * ∫ x : Momentum, φ₁ x * π₂ x := by
    simp [Complex.mul_im]
  have hre4 : ((-(Complex.I / 2)) * ((∫ x : Momentum, π₁ x * φ₂ x : ℝ) : ℂ)).im =
      -(1 / 2) * ∫ x : Momentum, π₁ x * φ₂ x := by
    simp [Complex.mul_im]
  rw [hre3, hre4]
  have hint_prod (a b : PauliJordan.SpatialSchwartz) : Integrable (fun x : Momentum => a x * b x) volume := by
    have h := L2.integrable_inner (𝕜 := ℝ) (a.toLp 2 volume) (b.toLp 2 volume)
    refine h.congr ?_
    filter_upwards [SchwartzMap.coeFn_toLp a (p := 2) (by norm_num) volume,
      SchwartzMap.coeFn_toLp b (p := 2) (by norm_num) volume] with x ha hb
    rw [ha, hb]
    simp [RCLike.inner_apply, mul_comm]
  rw [integral_sub (hint_prod π₁ φ₂) (hint_prod φ₁ π₂)]
  ring

private theorem massShellRestrictionFn_productTest (m : ℝ) (hm : 0 < m)
    (a : SchwartzMap ℝ ℝ) (b : PauliJordan.SpatialSchwartz)
    (ha : HasCompactSupport (a : ℝ → ℝ)) (hb : HasCompactSupport (b : Momentum → ℝ))
    (p : Momentum) :
    massShellRestrictionFn m hm
        (PhysProof.FreeScalarTimelikeNoncommutation.productTest a b ha hb) p =
      FourierTransform.fourierInv (SchwartzMap.postcompCLM Complex.ofRealCLM a)
          (onShellEnergy m hm p) *
        PauliJordan.spatialInverseFourier b p := by
  unfold massShellRestrictionFn
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  rw [← PauliJordan.massShellCoordinates_symm_measurePreserving.integral_comp
    massShellCoordinates.symm.toHomeomorph.measurableEmbedding]
  rw [Measure.volume_eq_prod]
  have hfun : (fun z : ℝ × Momentum =>
      Complex.exp ((2 * Real.pi * inner ℝ (massShellCoordinates.symm z) (massShellEmbed m hm p) : ℝ) *
        Complex.I) •
        toComplexSchwartz
          (PhysProof.FreeScalarTimelikeNoncommutation.productTest a b ha hb)
          (massShellCoordinates.symm z)) =
      fun z =>
        (Complex.exp ((2 * Real.pi * (z.1 * onShellEnergy m hm p) : ℝ) * Complex.I) * (a z.1 : ℂ)) *
        (Complex.exp ((2 * Real.pi * inner ℝ z.2 p : ℝ) * Complex.I) * (b z.2 : ℂ)) := by
    funext ⟨t, x⟩
    have hin : inner ℝ (massShellCoordinates.symm (t, x)) (massShellEmbed m hm p) =
        t * onShellEnergy m hm p + inner ℝ x p := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, Fin.sum_univ_four, Fin.sum_univ_three]
      change onShellEnergy m hm p * t + p 0 * x 0 + p 1 * x 1 + p 2 * x 2 =
        t * onShellEnergy m hm p + (p 0 * x 0 + p 1 * x 1 + p 2 * x 2)
      ring
    have hval : toComplexSchwartz
        (PhysProof.FreeScalarTimelikeNoncommutation.productTest a b ha hb)
        (massShellCoordinates.symm (t, x)) = (a t : ℂ) * (b x : ℂ) := by
      change ((PhysProof.FreeScalarTimelikeNoncommutation.productFn a b
        (massShellCoordinates.symm (t, x)) : ℝ) : ℂ) = _
      rw [PhysProof.FreeScalarTimelikeNoncommutation.productFn_symm, Complex.ofReal_mul]
    rw [hin, smul_eq_mul, hval, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
    ring
  rw [hfun]
  rw [integral_prod_mul (f := fun t : ℝ =>
        Complex.exp ((2 * Real.pi * (t * onShellEnergy m hm p) : ℝ) * Complex.I) * (a t : ℂ))
      (g := fun x : Momentum =>
        Complex.exp ((2 * Real.pi * inner ℝ x p : ℝ) * Complex.I) * (b x : ℂ))]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [mul_comm (onShellEnergy m hm p) t]
    rfl
  · change _ = FourierTransform.fourierInv (SchwartzMap.postcompCLM Complex.ofRealCLM b) p
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    simp only [smul_eq_mul]
    rfl

private def cutTimeBump0 : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

private theorem cutTimeBump0_integral_pos : 0 < ∫ s : ℝ, (cutTimeBump0 : ℝ → ℝ) s := by
  exact cutTimeBump0.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    cutTimeBump0.hasCompactSupport (fun _ => cutTimeBump0.nonneg)
    (x := 0) (by rw [cutTimeBump0.one_of_mem_closedBall (by simp [cutTimeBump0])]; exact one_ne_zero)

private def cutTimeDeltaFn (δ : ℝ) (t : ℝ) : ℝ :=
  (canonicalWaveScale / (δ * ∫ s : ℝ, (cutTimeBump0 : ℝ → ℝ) s)) * cutTimeBump0 (δ⁻¹ * t)

private theorem cutTimeDeltaFn_hasCompactSupport {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (cutTimeDeltaFn δ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -δ) (b := δ)) ?_
  intro t ht
  have hb : cutTimeBump0 (δ⁻¹ * t) ≠ 0 := (mul_ne_zero_iff.mp ht).2
  have hmem : δ⁻¹ * t ∈ Metric.ball (0 : ℝ) 1 := by
    change δ⁻¹ * t ∈ Metric.ball (0 : ℝ) cutTimeBump0.rOut
    rw [← cutTimeBump0.support_eq]
    exact hb
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_inv, abs_of_pos hδ] at hmem
  have hlt : |t| < δ := by
    have h1 := mul_lt_mul_of_pos_left hmem hδ
    rwa [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul, mul_one] at h1
  exact abs_le.mp hlt.le

private theorem cutTimeDeltaFn_tsupport_subset {δ : ℝ} (hδ : 0 < δ) :
    tsupport (cutTimeDeltaFn δ) ⊆ Icc (-δ) δ := by
  refine closure_minimal ?_ isClosed_Icc
  intro t ht
  have hb : cutTimeBump0 (δ⁻¹ * t) ≠ 0 := (mul_ne_zero_iff.mp ht).2
  have hmem : δ⁻¹ * t ∈ Metric.ball (0 : ℝ) 1 := by
    change δ⁻¹ * t ∈ Metric.ball (0 : ℝ) cutTimeBump0.rOut
    rw [← cutTimeBump0.support_eq]
    exact hb
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_inv, abs_of_pos hδ] at hmem
  have hlt : |t| < δ := by
    have h1 := mul_lt_mul_of_pos_left hmem hδ
    rwa [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul, mul_one] at h1
  exact abs_le.mp hlt.le

private def cutTimeDelta {δ : ℝ} (hδ : 0 < δ) : SchwartzMap ℝ ℝ :=
  (cutTimeDeltaFn_hasCompactSupport hδ).toSchwartzMap
    (contDiff_const.mul (cutTimeBump0.contDiff.comp (contDiff_const.mul contDiff_id)))

private def cutTimeDeltaDeriv {δ : ℝ} (hδ : 0 < δ) : SchwartzMap ℝ ℝ :=
  LineDeriv.lineDerivOpCLM ℝ (SchwartzMap ℝ ℝ) (1 : ℝ) (cutTimeDelta hδ)

private theorem cutTimeDeltaDeriv_hasCompactSupport {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (cutTimeDeltaDeriv hδ : ℝ → ℝ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -δ) (b := δ)) ?_
  intro t ht
  have hnot : t ∈ tsupport (cutTimeDelta hδ : ℝ → ℝ) := by
    by_contra hnt
    have h0 : (cutTimeDelta hδ : ℝ → ℝ) =ᶠ[𝓝 t] Function.const ℝ (0 : ℝ) :=
      notMem_tsupport_iff_eventuallyEq.mp hnt
    have hd : fderiv ℝ (cutTimeDelta hδ : ℝ → ℝ) t = fderiv ℝ (Function.const ℝ (0 : ℝ)) t :=
      h0.fderiv_eq
    have hval : cutTimeDeltaDeriv hδ t = 0 := by
      change fderiv ℝ (cutTimeDelta hδ : ℝ → ℝ) t (1 : ℝ) = 0
      rw [hd, fderiv_const]
      rfl
    exact ht hval
  exact cutTimeDeltaFn_tsupport_subset hδ hnot

private theorem cutTimeDeltaDeriv_tsupport_subset {δ : ℝ} (hδ : 0 < δ) :
    tsupport (cutTimeDeltaDeriv hδ : ℝ → ℝ) ⊆ Icc (-δ) δ := by
  refine closure_minimal ?_ isClosed_Icc
  intro t ht
  have hmem : t ∈ tsupport (cutTimeDelta hδ : ℝ → ℝ) := by
    by_contra hnt
    have h0 : (cutTimeDelta hδ : ℝ → ℝ) =ᶠ[𝓝 t] Function.const ℝ (0 : ℝ) :=
      notMem_tsupport_iff_eventuallyEq.mp hnt
    have hd : fderiv ℝ (cutTimeDelta hδ : ℝ → ℝ) t = fderiv ℝ (Function.const ℝ (0 : ℝ)) t :=
      h0.fderiv_eq
    have hval : cutTimeDeltaDeriv hδ t = 0 := by
      change fderiv ℝ (cutTimeDelta hδ : ℝ → ℝ) t (1 : ℝ) = 0
      rw [hd, fderiv_const]
      rfl
    exact ht hval
  exact cutTimeDeltaFn_tsupport_subset hδ hmem

private theorem fourierInv_cutTimeDelta_norm_le {δ : ℝ} (hδ : 0 < δ) (ω : ℝ) :
    ‖FourierTransform.fourierInv (SchwartzMap.postcompCLM Complex.ofRealCLM (cutTimeDelta hδ)) ω‖ ≤
      canonicalWaveScale := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  have hIpos : 0 < ∫ s : ℝ, (cutTimeBump0 : ℝ → ℝ) s := cutTimeBump0_integral_pos
  have hnn (t : ℝ) : 0 ≤ cutTimeDeltaFn δ t := by
    unfold cutTimeDeltaFn canonicalWaveScale
    exact mul_nonneg (by positivity) (cutTimeBump0.nonneg)
  have hint : ∫ t : ℝ, cutTimeDeltaFn δ t = canonicalWaveScale := by
    unfold cutTimeDeltaFn
    rw [integral_const_mul, Measure.integral_comp_mul_left (g := (cutTimeBump0 : ℝ → ℝ)) δ⁻¹]
    simp only [smul_eq_mul, abs_of_pos hδ, inv_inv]
    have hne : δ * ∫ s : ℝ, (cutTimeBump0 : ℝ → ℝ) s ≠ 0 := (mul_pos hδ hIpos).ne'
    field_simp [hne]
  calc ‖∫ t : ℝ, Complex.exp ((2 * Real.pi * inner ℝ t ω : ℝ) * Complex.I) •
          ((cutTimeDeltaFn δ t : ℝ) : ℂ)‖
      ≤ ∫ t : ℝ, ‖Complex.exp ((2 * Real.pi * inner ℝ t ω : ℝ) * Complex.I) •
          ((cutTimeDeltaFn δ t : ℝ) : ℂ)‖ := norm_integral_le_integral_norm _
    _ = ∫ t : ℝ, cutTimeDeltaFn δ t := by
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        dsimp only
        rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (hnn t)]
    _ = canonicalWaveScale := hint

private theorem fourierInv_cutTimeDelta_tendsto (c : ℝ) (hc : 0 < c) (ω : ℝ) :
    Tendsto (fun n : ℕ =>
      FourierTransform.fourierInv
        (SchwartzMap.postcompCLM Complex.ofRealCLM
          (cutTimeDelta (show 0 < c / ((n : ℝ) + 2) by positivity))) ω)
      atTop (𝓝 (canonicalWaveScale : ℂ)) := by
  let I0 : ℝ := ∫ s : ℝ, (cutTimeBump0 : ℝ → ℝ) s
  have hIpos : 0 < I0 := cutTimeBump0_integral_pos
  have heq (n : ℕ) :
      FourierTransform.fourierInv
        (SchwartzMap.postcompCLM Complex.ofRealCLM
          (cutTimeDelta (show 0 < c / ((n : ℝ) + 2) by positivity))) ω =
      ∫ s : ℝ, Complex.exp ((2 * Real.pi * ((c / ((n : ℝ) + 2)) * s * ω) : ℝ) * Complex.I) *
        (((canonicalWaveScale / I0) * cutTimeBump0 s : ℝ) : ℂ) := by
    let δ : ℝ := c / ((n : ℝ) + 2)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    have hchg := Measure.integral_comp_mul_left (F := ℂ)
      (g := fun s : ℝ =>
        Complex.exp ((2 * Real.pi * (δ * s * ω) : ℝ) * Complex.I) *
          (((canonicalWaveScale / (δ * I0)) * cutTimeBump0 s : ℝ) : ℂ)) δ⁻¹
    have hval : ∫ v : ℝ, Complex.exp ((2 * Real.pi * inner ℝ v ω : ℝ) * Complex.I) •
        (SchwartzMap.postcompCLM Complex.ofRealCLM
          (cutTimeDelta (show 0 < c / ((n : ℝ) + 2) by positivity)) v) =
        ∫ t : ℝ, Complex.exp ((2 * Real.pi * (δ * (δ⁻¹ * t) * ω) : ℝ) * Complex.I) *
          (((canonicalWaveScale / (δ * I0)) * cutTimeBump0 (δ⁻¹ * t) : ℝ) : ℂ) := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only
      change Complex.exp ((2 * Real.pi * inner ℝ t ω : ℝ) * Complex.I) *
          ((cutTimeDeltaFn δ t : ℝ) : ℂ) = _
      have hdt : δ * (δ⁻¹ * t) = t := by field_simp [hδ.ne']
      have hin : inner ℝ t ω = ω * t := by simp [RCLike.inner_apply]
      rw [hdt, hin, mul_comm ω t]
      rfl
    rw [hval, hchg]
    simp only [abs_of_pos hδ, inv_inv, Complex.real_smul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    dsimp only
    have hcoeff : (δ : ℂ) * (((canonicalWaveScale / (δ * I0)) * cutTimeBump0 s : ℝ) : ℂ) =
        (((canonicalWaveScale / I0) * cutTimeBump0 s : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      have hδne : δ ≠ 0 := hδ.ne'
      have hIne : I0 ≠ 0 := hIpos.ne'
      field_simp [hδne, hIne]
    calc (δ : ℂ) * (Complex.exp ((2 * Real.pi * (δ * s * ω) : ℝ) * Complex.I) *
            (((canonicalWaveScale / (δ * I0)) * cutTimeBump0 s : ℝ) : ℂ))
        = Complex.exp ((2 * Real.pi * (δ * s * ω) : ℝ) * Complex.I) *
            ((δ : ℂ) * (((canonicalWaveScale / (δ * I0)) * cutTimeBump0 s : ℝ) : ℂ)) := by ring
      _ = Complex.exp ((2 * Real.pi * ((c / ((n : ℝ) + 2)) * s * ω) : ℝ) * Complex.I) *
            (((canonicalWaveScale / I0) * cutTimeBump0 s : ℝ) : ℂ) := by rw [hcoeff]
  simp_rw [heq]
  have hlim : ∫ s : ℝ, (((canonicalWaveScale / I0) * cutTimeBump0 s : ℝ) : ℂ) =
      (canonicalWaveScale : ℂ) := by
    rw [integral_complex_ofReal, integral_const_mul]
    change (((canonicalWaveScale / I0) * I0 : ℝ) : ℂ) = _
    rw [div_mul_cancel₀ _ hIpos.ne']
  rw [← hlim]
  refine tendsto_integral_of_dominated_convergence
    (fun s : ℝ => (canonicalWaveScale / I0) * cutTimeBump0 s) ?_ ?_ ?_ ?_
  · intro n
    exact ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul ((continuous_const.mul continuous_id).mul continuous_const))).mul
        continuous_const)).mul
      (Complex.continuous_ofReal.comp (continuous_const.mul cutTimeBump0.continuous))).aestronglyMeasurable
  · exact (cutTimeBump0.continuous.integrable_of_hasCompactSupport
      cutTimeBump0.hasCompactSupport).const_mul _
  · intro n
    refine ae_of_all _ fun s => ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (div_nonneg (by unfold canonicalWaveScale; positivity) hIpos.le)
        cutTimeBump0.nonneg)]
  · refine ae_of_all _ fun s => ?_
    have hδ0 : Tendsto (fun n : ℕ => c / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have harg : Tendsto (fun n : ℕ =>
        ((2 * Real.pi * ((c / ((n : ℝ) + 2)) * s * ω) : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => 2 * Real.pi * ((c / ((n : ℝ) + 2)) * s * ω)) atTop (𝓝 0) := by
        simpa only [zero_mul, mul_zero] using ((hδ0.mul_const s).mul_const ω).const_mul (2 * Real.pi)
      simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul] using
        ((Complex.continuous_ofReal.tendsto 0).comp h1).mul_const Complex.I
    have hexp := (Complex.continuous_exp.tendsto 0).comp harg
    rw [Complex.exp_zero] at hexp
    simpa only [Function.comp_def, one_mul] using
      hexp.mul_const (((canonicalWaveScale / I0) * cutTimeBump0 s : ℝ) : ℂ)

private theorem fourierInv_cutTimeDeltaDeriv_eq {δ : ℝ} (hδ : 0 < δ) (ω : ℝ) :
    FourierTransform.fourierInv
        (SchwartzMap.postcompCLM Complex.ofRealCLM (cutTimeDeltaDeriv hδ)) ω =
      -(2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) *
        FourierTransform.fourierInv
          (SchwartzMap.postcompCLM Complex.ofRealCLM (cutTimeDelta hδ)) ω := by
  have hline : SchwartzMap.postcompCLM Complex.ofRealCLM (cutTimeDeltaDeriv hδ) =
      LineDeriv.lineDerivOpCLM ℝ (SchwartzMap ℝ ℂ) (1 : ℝ)
        (SchwartzMap.postcompCLM Complex.ofRealCLM (cutTimeDelta hδ)) := by
    ext t
    change Complex.ofRealCLM (fderiv ℝ (cutTimeDelta hδ : ℝ → ℝ) t 1) =
      fderiv ℝ (Complex.ofRealCLM ∘ (cutTimeDelta hδ : ℝ → ℝ)) t 1
    rw [(Complex.ofRealCLM.hasFDerivAt.comp t ((cutTimeDelta hδ).hasFDerivAt t)).fderiv]
    rfl
  rw [hline]
  have hg : Function.HasTemperateGrowth (fun x : ℝ => inner ℝ x (1 : ℝ)) :=
    ((innerSL ℝ).flip (1 : ℝ)).hasTemperateGrowth
  change FourierTransform.fourierInv
      (LineDeriv.lineDerivOp (1 : ℝ) (SchwartzMap.postcompCLM Complex.ofRealCLM (cutTimeDelta hδ))) ω = _
  rw [SchwartzMap.fourierInv_lineDerivOp_eq]
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg]
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, one_mul, Complex.real_smul]
  ring

private theorem cauchyToOneParticle_zero_pi_tendsto (m : ℝ) (hm : 0 < m)
    (c : ℝ) (hc : 0 < c) (π : PauliJordan.SpatialSchwartz)
    (hπ : HasCompactSupport (π : Momentum → ℝ)) :
    Tendsto (fun n : ℕ =>
      massShellRestriction m hm
        (PhysProof.FreeScalarTimelikeNoncommutation.productTest
          (cutTimeDelta (show 0 < c / ((n : ℝ) + 2) by positivity)) π
          (cutTimeDeltaFn_hasCompactSupport (by positivity)) hπ))
      atTop (𝓝 (cauchyToOneParticle m hm 0 π)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun n : ℕ =>
      ‖massShellRestriction m hm
          (PhysProof.FreeScalarTimelikeNoncommutation.productTest
            (cutTimeDelta (show 0 < c / ((n : ℝ) + 2) by positivity)) π
            (cutTimeDeltaFn_hasCompactSupport (by positivity)) hπ) -
        cauchyToOneParticle m hm 0 π‖ ^ 2) atTop (𝓝 0) := by
    have hnorm_eq (n : ℕ) :
        ‖massShellRestriction m hm
            (PhysProof.FreeScalarTimelikeNoncommutation.productTest
              (cutTimeDelta (show 0 < c / ((n : ℝ) + 2) by positivity)) π
              (cutTimeDeltaFn_hasCompactSupport (by positivity)) hπ) -
          cauchyToOneParticle m hm 0 π‖ ^ 2 =
        ∫ p : Momentum,
          ‖(FourierTransform.fourierInv (SchwartzMap.postcompCLM Complex.ofRealCLM
              (cutTimeDelta (show 0 < c / ((n : ℝ) + 2) by positivity))) (onShellEnergy m hm p) -
            (canonicalWaveScale : ℂ)) * PauliJordan.spatialInverseFourier π p‖ ^ 2
          ∂(massShellMeasure m hm) := by
      let u : Lp ℂ 2 (massShellMeasure m hm) := massShellRestriction m hm
        (PhysProof.FreeScalarTimelikeNoncommutation.productTest
          (cutTimeDelta (show 0 < c / ((n : ℝ) + 2) by positivity)) π
          (cutTimeDeltaFn_hasCompactSupport (by positivity)) hπ)
      let v : Lp ℂ 2 (massShellMeasure m hm) := cauchyToOneParticle m hm 0 π
      have hre : ‖u - v‖ ^ 2 = (inner ℂ (u - v) (u - v)).re :=
        (inner_self_eq_norm_sq (𝕜 := ℂ) (u - v)).symm
      change ‖u - v‖ ^ 2 = _
      rw [hre, L2.inner_def]
      have hdiff : (fun p : Momentum => inner ℂ ((u - v : Lp ℂ 2 (massShellMeasure m hm)) p)
          ((u - v : Lp ℂ 2 (massShellMeasure m hm)) p)) =ᵐ[massShellMeasure m hm]
          fun p => ((‖(FourierTransform.fourierInv (SchwartzMap.postcompCLM Complex.ofRealCLM
              (cutTimeDelta (show 0 < c / ((n : ℝ) + 2) by positivity))) (onShellEnergy m hm p) -
            (canonicalWaveScale : ℂ)) * PauliJordan.spatialInverseFourier π p‖ ^ 2 : ℝ) : ℂ) := by
        filter_upwards [Lp.coeFn_sub u v,
          MemLp.coeFn_toLp (massShellRestrictionFn_memLp m hm _),
          SchwartzMap.coeFn_toLp (cauchyToOneParticleSchwartz m hm 0 π) (p := 2) (by norm_num)
            (massShellMeasure m hm)] with p hsub hu hv
        rw [hsub, Pi.sub_apply]
        have hu' : (u : Momentum → ℂ) p = massShellRestrictionFn m hm
            (PhysProof.FreeScalarTimelikeNoncommutation.productTest
              (cutTimeDelta (show 0 < c / ((n : ℝ) + 2) by positivity)) π
              (cutTimeDeltaFn_hasCompactSupport (by positivity)) hπ) p := hu
        have hv' : (v : Momentum → ℂ) p = cauchyToOneParticleSchwartz m hm 0 π p := hv
        have hprod := massShellRestrictionFn_productTest m hm
          (cutTimeDelta (show 0 < c / ((n : ℝ) + 2) by positivity)) π
          (cutTimeDeltaFn_hasCompactSupport (by positivity)) hπ
        rw [hu', hv', hprod]
        have hv0 : cauchyToOneParticleSchwartz m hm 0 π p =
            (canonicalWaveScale : ℂ) * PauliJordan.spatialInverseFourier π p := by
          simp [cauchyToOneParticleSchwartz]
        rw [hv0, ← sub_mul, inner_self_eq_norm_sq_to_K]
        simp
      rw [integral_congr_ae hdiff, integral_complex_ofReal, Complex.ofReal_re]
    simp_rw [hnorm_eq]
    have hdom_int : Integrable (fun p : Momentum =>
        (4 * canonicalWaveScale ^ 2) * ‖PauliJordan.spatialInverseFourier π p‖ ^ 2)
        (massShellMeasure m hm) := by
      have h := L2.integrable_inner (𝕜 := ℂ)
        ((PauliJordan.spatialInverseFourier π).toLp 2 (massShellMeasure m hm))
        ((PauliJordan.spatialInverseFourier π).toLp 2 (massShellMeasure m hm))
      have h2 := (Complex.reCLM.integrable_comp h).const_mul (4 * canonicalWaveScale ^ 2)
      refine h2.congr ?_
      filter_upwards [SchwartzMap.coeFn_toLp (PauliJordan.spatialInverseFourier π) (p := 2) (by norm_num)
        (massShellMeasure m hm)] with p hp
      change (4 * canonicalWaveScale ^ 2) * RCLike.re (inner ℂ _ _) = _
      rw [hp, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
    have hlim := tendsto_integral_of_dominated_convergence
        (F := fun n p =>
          ‖(FourierTransform.fourierInv (SchwartzMap.postcompCLM Complex.ofRealCLM
            (cutTimeDelta (show 0 < c / ((n : ℝ) + 2) by positivity))) (onShellEnergy m hm p) -
            (canonicalWaveScale : ℂ)) * PauliJordan.spatialInverseFourier π p‖ ^ 2)
        (fun p => (4 * canonicalWaveScale ^ 2) * ‖PauliJordan.spatialInverseFourier π p‖ ^ 2)
        (fun n => ((((FourierTransform.fourierInv (SchwartzMap.postcompCLM Complex.ofRealCLM
          (cutTimeDelta (show 0 < c / ((n : ℝ) + 2) by positivity)))).continuous.comp
          (onShellEnergy_contDiff m hm).continuous).sub continuous_const).mul
          (PauliJordan.spatialInverseFourier π).continuous).norm.pow 2 |>.aestronglyMeasurable)
        hdom_int
        (fun n => ae_of_all _ fun p => by
          rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
          have hle : ‖FourierTransform.fourierInv (SchwartzMap.postcompCLM Complex.ofRealCLM
                (cutTimeDelta (show 0 < c / ((n : ℝ) + 2) by positivity))) (onShellEnergy m hm p) -
              (canonicalWaveScale : ℂ)‖ ≤ 2 * canonicalWaveScale := by
            have h1 := norm_sub_le
              (FourierTransform.fourierInv (SchwartzMap.postcompCLM Complex.ofRealCLM
                (cutTimeDelta (show 0 < c / ((n : ℝ) + 2) by positivity))) (onShellEnergy m hm p))
              (canonicalWaveScale : ℂ)
            have h2 := fourierInv_cutTimeDelta_norm_le (show 0 < c / ((n : ℝ) + 2) by positivity)
              (onShellEnergy m hm p)
            have h3 : ‖(canonicalWaveScale : ℂ)‖ = canonicalWaveScale := by
              rw [Complex.norm_real, Real.norm_of_nonneg (by unfold canonicalWaveScale; positivity)]
            linarith
          have hsq_le : ‖FourierTransform.fourierInv (SchwartzMap.postcompCLM Complex.ofRealCLM
                (cutTimeDelta (show 0 < c / ((n : ℝ) + 2) by positivity))) (onShellEnergy m hm p) -
              (canonicalWaveScale : ℂ)‖ ^ 2 ≤ 4 * canonicalWaveScale ^ 2 := by
            have h := pow_le_pow_left₀ (norm_nonneg _) hle 2
            linarith [show (2 * canonicalWaveScale) ^ 2 = 4 * canonicalWaveScale ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _))
        (ae_of_all _ fun p => by
          have ht := (fourierInv_cutTimeDelta_tendsto c hc (onShellEnergy m hm p)).sub_const
            (canonicalWaveScale : ℂ)
          rw [sub_self] at ht
          simpa only [zero_mul, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
            (ht.mul_const (PauliJordan.spatialInverseFourier π p)).norm.pow 2)
    rwa [integral_zero] at hlim
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

private theorem cauchyToOneParticle_phi_zero_tendsto (m : ℝ) (hm : 0 < m)
    (c : ℝ) (hc : 0 < c) (φ : PauliJordan.SpatialSchwartz)
    (hφ : HasCompactSupport (φ : Momentum → ℝ)) :
    Tendsto (fun n : ℕ =>
      massShellRestriction m hm
        (PhysProof.FreeScalarTimelikeNoncommutation.productTest
          (cutTimeDeltaDeriv (show 0 < c / ((n : ℝ) + 2) by positivity)) φ
          (cutTimeDeltaDeriv_hasCompactSupport (by positivity)) hφ))
      atTop (𝓝 (cauchyToOneParticle m hm φ 0)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun n : ℕ =>
      ‖massShellRestriction m hm
          (PhysProof.FreeScalarTimelikeNoncommutation.productTest
            (cutTimeDeltaDeriv (show 0 < c / ((n : ℝ) + 2) by positivity)) φ
            (cutTimeDeltaDeriv_hasCompactSupport (by positivity)) hφ) -
        cauchyToOneParticle m hm φ 0‖ ^ 2) atTop (𝓝 0) := by
    have hcoeff : -(2 * (Real.pi : ℂ) * Complex.I) * (canonicalWaveScale : ℂ) =
        -(Complex.I * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) := by
      have hr : (2 * Real.pi) * canonicalWaveScale = Real.sqrt (2 * Real.pi) := by
        unfold canonicalWaveScale
        have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
        rw [mul_one_div, div_eq_iff hpos.ne', Real.mul_self_sqrt (by positivity)]
      have hrC : (2 * (Real.pi : ℂ)) * (canonicalWaveScale : ℂ) =
          ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
        have := congrArg (fun r : ℝ => (r : ℂ)) hr
        simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using this
      linear_combination -Complex.I * hrC
    have hnorm_eq (n : ℕ) :
        ‖massShellRestriction m hm
            (PhysProof.FreeScalarTimelikeNoncommutation.productTest
              (cutTimeDeltaDeriv (show 0 < c / ((n : ℝ) + 2) by positivity)) φ
              (cutTimeDeltaDeriv_hasCompactSupport (by positivity)) hφ) -
          cauchyToOneParticle m hm φ 0‖ ^ 2 =
        ∫ p : Momentum,
          ‖(-(2 * (Real.pi : ℂ) * Complex.I)) *
            (FourierTransform.fourierInv (SchwartzMap.postcompCLM Complex.ofRealCLM
              (cutTimeDelta (show 0 < c / ((n : ℝ) + 2) by positivity))) (onShellEnergy m hm p) -
              (canonicalWaveScale : ℂ)) *
            PauliJordan.energyMultiplier m hm (PauliJordan.spatialInverseFourier φ) p‖ ^ 2
          ∂(massShellMeasure m hm) := by
      let u : Lp ℂ 2 (massShellMeasure m hm) := massShellRestriction m hm
        (PhysProof.FreeScalarTimelikeNoncommutation.productTest
          (cutTimeDeltaDeriv (show 0 < c / ((n : ℝ) + 2) by positivity)) φ
          (cutTimeDeltaDeriv_hasCompactSupport (by positivity)) hφ)
      let v : Lp ℂ 2 (massShellMeasure m hm) := cauchyToOneParticle m hm φ 0
      have hre : ‖u - v‖ ^ 2 = (inner ℂ (u - v) (u - v)).re :=
        (inner_self_eq_norm_sq (𝕜 := ℂ) (u - v)).symm
      change ‖u - v‖ ^ 2 = _
      rw [hre, L2.inner_def]
      have hdiff : (fun p : Momentum => inner ℂ ((u - v : Lp ℂ 2 (massShellMeasure m hm)) p)
          ((u - v : Lp ℂ 2 (massShellMeasure m hm)) p)) =ᵐ[massShellMeasure m hm]
          fun p => ((‖(-(2 * (Real.pi : ℂ) * Complex.I)) *
            (FourierTransform.fourierInv (SchwartzMap.postcompCLM Complex.ofRealCLM
              (cutTimeDelta (show 0 < c / ((n : ℝ) + 2) by positivity))) (onShellEnergy m hm p) -
              (canonicalWaveScale : ℂ)) *
            PauliJordan.energyMultiplier m hm (PauliJordan.spatialInverseFourier φ) p‖ ^ 2 : ℝ) : ℂ) := by
        filter_upwards [Lp.coeFn_sub u v,
          MemLp.coeFn_toLp (massShellRestrictionFn_memLp m hm _),
          SchwartzMap.coeFn_toLp (cauchyToOneParticleSchwartz m hm φ 0) (p := 2) (by norm_num)
            (massShellMeasure m hm)] with p hsub hu hv
        rw [hsub, Pi.sub_apply]
        have hu' : (u : Momentum → ℂ) p = massShellRestrictionFn m hm
            (PhysProof.FreeScalarTimelikeNoncommutation.productTest
              (cutTimeDeltaDeriv (show 0 < c / ((n : ℝ) + 2) by positivity)) φ
              (cutTimeDeltaDeriv_hasCompactSupport (by positivity)) hφ) p := hu
        have hv' : (v : Momentum → ℂ) p = cauchyToOneParticleSchwartz m hm φ 0 p := hv
        rw [hu', hv', massShellRestrictionFn_productTest,
          fourierInv_cutTimeDeltaDeriv_eq]
        have hv0 : cauchyToOneParticleSchwartz m hm φ 0 p =
            -(Complex.I * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
              PauliJordan.energyMultiplier m hm (PauliJordan.spatialInverseFourier φ) p := by
          simp [cauchyToOneParticleSchwartz]
        rw [hv0, ← hcoeff, PauliJordan.energyMultiplier_apply]
        have hfac : -(2 * (Real.pi : ℂ) * Complex.I * (onShellEnergy m hm p : ℂ)) *
              FourierTransform.fourierInv (SchwartzMap.postcompCLM Complex.ofRealCLM
                (cutTimeDelta (show 0 < c / ((n : ℝ) + 2) by positivity))) (onShellEnergy m hm p) *
              PauliJordan.spatialInverseFourier φ p -
            -(2 * (Real.pi : ℂ) * Complex.I) * (canonicalWaveScale : ℂ) *
              ((onShellEnergy m hm p : ℂ) * PauliJordan.spatialInverseFourier φ p) =
            -(2 * (Real.pi : ℂ) * Complex.I) *
              (FourierTransform.fourierInv (SchwartzMap.postcompCLM Complex.ofRealCLM
                (cutTimeDelta (show 0 < c / ((n : ℝ) + 2) by positivity))) (onShellEnergy m hm p) -
                (canonicalWaveScale : ℂ)) *
              ((onShellEnergy m hm p : ℂ) * PauliJordan.spatialInverseFourier φ p) := by ring
        rw [hfac, inner_self_eq_norm_sq_to_K]
        simp
      rw [integral_congr_ae hdiff, integral_complex_ofReal, Complex.ofReal_re]
    simp_rw [hnorm_eq]
    let Eφ := PauliJordan.energyMultiplier m hm (PauliJordan.spatialInverseFourier φ)
    have hdom_int : Integrable (fun p : Momentum =>
        (16 * Real.pi ^ 2 * canonicalWaveScale ^ 2) * ‖Eφ p‖ ^ 2) (massShellMeasure m hm) := by
      have h := L2.integrable_inner (𝕜 := ℂ) (Eφ.toLp 2 (massShellMeasure m hm))
        (Eφ.toLp 2 (massShellMeasure m hm))
      have h2 := (Complex.reCLM.integrable_comp h).const_mul (16 * Real.pi ^ 2 * canonicalWaveScale ^ 2)
      refine h2.congr ?_
      filter_upwards [SchwartzMap.coeFn_toLp Eφ (p := 2) (by norm_num) (massShellMeasure m hm)] with p hp
      change (16 * Real.pi ^ 2 * canonicalWaveScale ^ 2) * RCLike.re (inner ℂ _ _) = _
      rw [hp, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
    have hlim := tendsto_integral_of_dominated_convergence
        (F := fun n p =>
          ‖(-(2 * (Real.pi : ℂ) * Complex.I)) *
            (FourierTransform.fourierInv (SchwartzMap.postcompCLM Complex.ofRealCLM
              (cutTimeDelta (show 0 < c / ((n : ℝ) + 2) by positivity))) (onShellEnergy m hm p) -
              (canonicalWaveScale : ℂ)) * Eφ p‖ ^ 2)
        (fun p => (16 * Real.pi ^ 2 * canonicalWaveScale ^ 2) * ‖Eφ p‖ ^ 2)
        (fun n => ((continuous_const.mul
          (((FourierTransform.fourierInv (SchwartzMap.postcompCLM Complex.ofRealCLM
            (cutTimeDelta (show 0 < c / ((n : ℝ) + 2) by positivity)))).continuous.comp
            (onShellEnergy_contDiff m hm).continuous).sub continuous_const)).mul
          Eφ.continuous).norm.pow 2 |>.aestronglyMeasurable)
        hdom_int
        (fun n => ae_of_all _ fun p => by
          rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_mul, norm_neg, norm_mul, norm_mul,
            Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
            mul_one, mul_pow, mul_pow]
          have hle : ‖FourierTransform.fourierInv (SchwartzMap.postcompCLM Complex.ofRealCLM
                (cutTimeDelta (show 0 < c / ((n : ℝ) + 2) by positivity))) (onShellEnergy m hm p) -
              (canonicalWaveScale : ℂ)‖ ≤ 2 * canonicalWaveScale := by
            have h1 := norm_sub_le
              (FourierTransform.fourierInv (SchwartzMap.postcompCLM Complex.ofRealCLM
                (cutTimeDelta (show 0 < c / ((n : ℝ) + 2) by positivity))) (onShellEnergy m hm p))
              (canonicalWaveScale : ℂ)
            have h2 := fourierInv_cutTimeDelta_norm_le (show 0 < c / ((n : ℝ) + 2) by positivity)
              (onShellEnergy m hm p)
            have h3 : ‖(canonicalWaveScale : ℂ)‖ = canonicalWaveScale := by
              rw [Complex.norm_real, Real.norm_of_nonneg (by unfold canonicalWaveScale; positivity)]
            linarith
          have hsq_le : ‖FourierTransform.fourierInv (SchwartzMap.postcompCLM Complex.ofRealCLM
                (cutTimeDelta (show 0 < c / ((n : ℝ) + 2) by positivity))) (onShellEnergy m hm p) -
              (canonicalWaveScale : ℂ)‖ ^ 2 ≤ 4 * canonicalWaveScale ^ 2 := by
            have h := pow_le_pow_left₀ (norm_nonneg _) hle 2
            linarith [show (2 * canonicalWaveScale) ^ 2 = 4 * canonicalWaveScale ^ 2 by ring]
          have h1 : (2 * Real.pi) ^ 2 *
              ‖FourierTransform.fourierInv (SchwartzMap.postcompCLM Complex.ofRealCLM
                (cutTimeDelta (show 0 < c / ((n : ℝ) + 2) by positivity))) (onShellEnergy m hm p) -
              (canonicalWaveScale : ℂ)‖ ^ 2 ≤ 16 * Real.pi ^ 2 * canonicalWaveScale ^ 2 := by
            nlinarith [sq_nonneg Real.pi]
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
        (ae_of_all _ fun p => by
          have ht := (fourierInv_cutTimeDelta_tendsto c hc (onShellEnergy m hm p)).sub_const
            (canonicalWaveScale : ℂ)
          rw [sub_self] at ht
          simpa only [mul_zero, zero_mul, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
            ((ht.const_mul (-(2 * (Real.pi : ℂ) * Complex.I))).mul_const (Eφ p)).norm.pow 2)
    rwa [integral_zero] at hlim
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

private theorem cauchyToOneParticle_mem_cutWedgeSubspace_of_pos (m : ℝ) (hm : 0 < m)
    (φ π : PauliJordan.SpatialSchwartz)
    (hφc : HasCompactSupport (φ : Momentum → ℝ)) (hπc : HasCompactSupport (π : Momentum → ℝ))
    (hφpos : tsupport (φ : Momentum → ℝ) ⊆ {x : Momentum | 0 < x 0})
    (hπpos : tsupport (π : Momentum → ℝ) ⊆ {x : Momentum | 0 < x 0}) :
    cauchyToOneParticle m hm φ π ∈ cutWedgeSubspace m hm := by
  have hhalf : ∀ (g : PauliJordan.SpatialSchwartz),
      HasCompactSupport (g : Momentum → ℝ) →
      tsupport (g : Momentum → ℝ) ⊆ {x : Momentum | 0 < x 0} →
      cauchyToOneParticle m hm 0 g ∈ cutWedgeSubspace m hm ∧
      cauchyToOneParticle m hm g 0 ∈ cutWedgeSubspace m hm := by
    intro g hgc hgpos
    by_cases hne : (tsupport (g : Momentum → ℝ)).Nonempty
    · obtain ⟨x₀, hx₀, hmin⟩ := hgc.exists_isMinOn hne
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).continuousOn
      let c : ℝ := x₀ 0
      have hc : 0 < c := hgpos hx₀
      have hmem_prod (a : SchwartzMap ℝ ℝ) (ha : HasCompactSupport (a : ℝ → ℝ))
          (hasub : tsupport (a : ℝ → ℝ) ⊆ Ioo (-c) c) :
          massShellRestriction m hm
            (PhysProof.FreeScalarTimelikeNoncommutation.productTest a g ha hgc) ∈
            cutWedgeSubspace m hm := by
        refine Submodule.le_topologicalClosure _
          ⟨PhysProof.FreeScalarTimelikeNoncommutation.productTest a g ha hgc,
           PhysProof.FreeScalarTimelikeNoncommutation.hasCompactSupport_productFn ha hgc,
           ?_, rfl⟩
        intro y hy
        have hsub1 : (massShellCoordinates y).1 ∈ tsupport (a : ℝ → ℝ) :=
          PhysProof.FreeScalarTimelikeNoncommutation.tsupport_productFn_subset
            (a : ℝ → ℝ) (g : Momentum → ℝ) hy
        have hsub2 : (massShellCoordinates y).2 ∈ tsupport (g : Momentum → ℝ) :=
          closure_minimal
            (t := (Prod.snd ∘ massShellCoordinates) ⁻¹' tsupport (g : Momentum → ℝ))
            (fun z hz => subset_tsupport (g : Momentum → ℝ) (right_ne_zero_of_mul hz))
            ((isClosed_tsupport (g : Momentum → ℝ)).preimage
              (continuous_snd.comp massShellCoordinates.continuous)) hy
        refine ⟨WithLp.ofLp y, ?_, rfl⟩
        have ht : (massShellCoordinates y).1 ∈ Ioo (-c) c := hasub hsub1
        have hx : c ≤ (massShellCoordinates y).2 0 := hmin hsub2
        change |y 0| < y 1
        have hy0 : y 0 = (massShellCoordinates y).1 := rfl
        have hy1 : y 1 = (massShellCoordinates y).2 0 := rfl
        rw [hy0, hy1, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hsub_n (n : ℕ) : Icc (-(c / ((n : ℝ) + 2))) (c / ((n : ℝ) + 2)) ⊆ Ioo (-c) c := by
        intro t ht
        have hlt : c / ((n : ℝ) + 2) < c := by
          rw [div_lt_iff₀ (by positivity)]
          have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      constructor
      · exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
          (cauchyToOneParticle_zero_pi_tendsto m hm c hc g hgc)
          (Eventually.of_forall fun n => hmem_prod _
            (cutTimeDeltaFn_hasCompactSupport (by positivity))
            ((cutTimeDeltaFn_tsupport_subset (by positivity)).trans (hsub_n n)))
      · exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
          (cauchyToOneParticle_phi_zero_tendsto m hm c hc g hgc)
          (Eventually.of_forall fun n => hmem_prod _
            (cutTimeDeltaDeriv_hasCompactSupport (by positivity))
            ((cutTimeDeltaDeriv_tsupport_subset (by positivity)).trans (hsub_n n)))
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have hg0 : g = 0 := by
        ext x
        have hnot : x ∉ tsupport (g : Momentum → ℝ) := by rw [hne]; exact Set.notMem_empty x
        exact image_eq_zero_of_notMem_tsupport hnot
      subst hg0
      have hz : cauchyToOneParticle m hm 0 0 = 0 := by
        unfold cauchyToOneParticle
        have hs : cauchyToOneParticleSchwartz m hm 0 0 = 0 := by
          ext p; simp [cauchyToOneParticleSchwartz]
        rw [hs]
        exact (SchwartzMap.toLpCLM ℂ ℂ 2 (massShellMeasure m hm)).map_zero
      rw [hz]
      exact ⟨(cutWedgeSubspace m hm).zero_mem, (cutWedgeSubspace m hm).zero_mem⟩
  have hsum : cauchyToOneParticle m hm φ π =
      cauchyToOneParticle m hm φ 0 + cauchyToOneParticle m hm 0 π := by
    rw [← cauchyToOneParticle_add, add_zero, zero_add]
  rw [hsum]
  exact (cutWedgeSubspace m hm).add_mem (hhalf φ hφc hφpos).2 (hhalf π hπc hπpos).1

private theorem cauchyToOneParticle_conj_mem_cutWedgeSubspace_of_neg (m : ℝ) (hm : 0 < m)
    (φ π : PauliJordan.SpatialSchwartz)
    (hφc : HasCompactSupport (φ : Momentum → ℝ)) (hπc : HasCompactSupport (π : Momentum → ℝ))
    (hφneg : tsupport (φ : Momentum → ℝ) ⊆ {x : Momentum | x 0 < 0})
    (hπneg : tsupport (π : Momentum → ℝ) ⊆ {x : Momentum | x 0 < 0}) :
    (wedgeOneParticleConj m hm).toFun (cauchyToOneParticle m hm φ π) ∈ cutWedgeSubspace m hm := by
  let J1 := wedgeOneParticleConj m hm
  have hhalf : ∀ (g : PauliJordan.SpatialSchwartz),
      HasCompactSupport (g : Momentum → ℝ) →
      tsupport (g : Momentum → ℝ) ⊆ {x : Momentum | x 0 < 0} →
      J1.toFun (cauchyToOneParticle m hm 0 g) ∈ cutWedgeSubspace m hm ∧
      J1.toFun (cauchyToOneParticle m hm g 0) ∈ cutWedgeSubspace m hm := by
    intro g hgc hgneg
    by_cases hne : (tsupport (g : Momentum → ℝ)).Nonempty
    · obtain ⟨x₀, hx₀, hmax⟩ := hgc.exists_isMaxOn hne
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).continuousOn
      let c : ℝ := -(x₀ 0)
      have hc : 0 < c := neg_pos.mpr (hgneg hx₀)
      have hmem_prod (a : SchwartzMap ℝ ℝ) (ha : HasCompactSupport (a : ℝ → ℝ))
          (hasub : tsupport (a : ℝ → ℝ) ⊆ Ioo (-c) c) :
          J1.toFun (massShellRestriction m hm
            (PhysProof.FreeScalarTimelikeNoncommutation.productTest a g ha hgc)) ∈
            cutWedgeSubspace m hm := by
        let f0 := PhysProof.FreeScalarTimelikeNoncommutation.productTest a g ha hgc
        let fR := PauliJordan.reflect (poincareActTestFn ((0, xRotPi) : PoincareCover) f0)
        have hJeq : J1.toFun (massShellRestriction m hm f0) = massShellRestriction m hm fR :=
          wedgeOneParticleConj_restriction m hm f0
        rw [hJeq]
        have hf0c : HasCompactSupport (f0 : Position → ℝ) :=
          PhysProof.FreeScalarTimelikeNoncommutation.hasCompactSupport_productFn ha hgc
        let reflEquiv : Position ≃ₜ Position :=
          { toFun := fun y => WithLp.toLp 2 (wedgeReflection (WithLp.ofLp y))
            invFun := fun y => WithLp.toLp 2 (wedgeReflection (WithLp.ofLp y))
            left_inv := fun y => WithLp.ofLp_injective 2 (wedgeReflection_involutive _)
            right_inv := fun y => WithLp.ofLp_injective 2 (wedgeReflection_involutive _)
            continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
              fin_cases i
              · exact (PiLp.continuous_apply 2 _ 0).neg
              · exact (PiLp.continuous_apply 2 _ 1).neg
              · exact PiLp.continuous_apply 2 _ 2
              · exact PiLp.continuous_apply 2 _ 3)
            continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
              fin_cases i
              · exact (PiLp.continuous_apply 2 _ 0).neg
              · exact (PiLp.continuous_apply 2 _ 1).neg
              · exact PiLp.continuous_apply 2 _ 2
              · exact PiLp.continuous_apply 2 _ 3) }
        have hfR_fun : (fR : Position → ℝ) = (f0 : Position → ℝ) ∘ reflEquiv :=
          funext (reflect_xRotPi_apply f0)
        have hfRc : HasCompactSupport (fR : Position → ℝ) := by
          rw [hfR_fun]
          exact hf0c.comp_homeomorph reflEquiv
        refine Submodule.le_topologicalClosure _ ⟨fR, hfRc, ?_, rfl⟩
        intro y hy
        have hy' : reflEquiv y ∈ tsupport (f0 : Position → ℝ) := by
          rw [hfR_fun] at hy
          exact closure_minimal
            (t := reflEquiv ⁻¹' tsupport (f0 : Position → ℝ))
            (fun z hz => subset_tsupport (f0 : Position → ℝ) hz)
            ((isClosed_tsupport (f0 : Position → ℝ)).preimage reflEquiv.continuous) hy
        have hsub1 : (massShellCoordinates (reflEquiv y)).1 ∈ tsupport (a : ℝ → ℝ) :=
          PhysProof.FreeScalarTimelikeNoncommutation.tsupport_productFn_subset
            (a : ℝ → ℝ) (g : Momentum → ℝ) hy'
        have hsub2 : (massShellCoordinates (reflEquiv y)).2 ∈ tsupport (g : Momentum → ℝ) :=
          closure_minimal
            (t := (Prod.snd ∘ massShellCoordinates) ⁻¹' tsupport (g : Momentum → ℝ))
            (fun z hz => subset_tsupport (g : Momentum → ℝ) (right_ne_zero_of_mul hz))
            ((isClosed_tsupport (g : Momentum → ℝ)).preimage
              (continuous_snd.comp massShellCoordinates.continuous)) hy'
        refine ⟨WithLp.ofLp y, ?_, rfl⟩
        have ht : (massShellCoordinates (reflEquiv y)).1 ∈ Ioo (-c) c := hasub hsub1
        have hx : (massShellCoordinates (reflEquiv y)).2 0 ≤ -c := by
          have hle : (massShellCoordinates (reflEquiv y)).2 0 ≤ x₀ 0 := hmax hsub2
          linarith [show c = -(x₀ 0) from rfl]
        change |y 0| < y 1
        have hy0 : (massShellCoordinates (reflEquiv y)).1 = -y 0 := rfl
        have hy1 : (massShellCoordinates (reflEquiv y)).2 0 = -y 1 := rfl
        rw [hy0] at ht
        rw [hy1] at hx
        rw [abs_lt]
        exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hsub_n (n : ℕ) : Icc (-(c / ((n : ℝ) + 2))) (c / ((n : ℝ) + 2)) ⊆ Ioo (-c) c := by
        intro t ht
        have hlt : c / ((n : ℝ) + 2) < c := by
          rw [div_lt_iff₀ (by positivity)]
          have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hJcont : Continuous J1.toFun :=
        (antiunitaryEquiv J1).isometry.continuous
      constructor
      · exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
          ((hJcont.tendsto _).comp (cauchyToOneParticle_zero_pi_tendsto m hm c hc g hgc))
          (Eventually.of_forall fun n => hmem_prod _
            (cutTimeDeltaFn_hasCompactSupport (by positivity))
            ((cutTimeDeltaFn_tsupport_subset (by positivity)).trans (hsub_n n)))
      · exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
          ((hJcont.tendsto _).comp (cauchyToOneParticle_phi_zero_tendsto m hm c hc g hgc))
          (Eventually.of_forall fun n => hmem_prod _
            (cutTimeDeltaDeriv_hasCompactSupport (by positivity))
            ((cutTimeDeltaDeriv_tsupport_subset (by positivity)).trans (hsub_n n)))
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have hg0 : g = 0 := by
        ext x
        have hnot : x ∉ tsupport (g : Momentum → ℝ) := by rw [hne]; exact Set.notMem_empty x
        exact image_eq_zero_of_notMem_tsupport hnot
      subst hg0
      have hz : cauchyToOneParticle m hm 0 0 = 0 := by
        unfold cauchyToOneParticle
        have hs : cauchyToOneParticleSchwartz m hm 0 0 = 0 := by
          ext p; simp [cauchyToOneParticleSchwartz]
        rw [hs]
        exact (SchwartzMap.toLpCLM ℂ ℂ 2 (massShellMeasure m hm)).map_zero
      rw [hz, J1.map_zero]
      exact ⟨(cutWedgeSubspace m hm).zero_mem, (cutWedgeSubspace m hm).zero_mem⟩
  have hsum : cauchyToOneParticle m hm φ π =
      cauchyToOneParticle m hm φ 0 + cauchyToOneParticle m hm 0 π := by
    rw [← cauchyToOneParticle_add, add_zero, zero_add]
  rw [hsum, J1.map_add]
  exact (cutWedgeSubspace m hm).add_mem (hhalf φ hφc hφneg).2 (hhalf π hπc hπneg).1

end RouteCCauchyDataAndIBP

private theorem cut_wedge_zero_arakiRelativeEntropy (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    0 ≤ cutWedgeModularEnergy m hm 0 f ∧
    arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm 0 f) =
      ENNReal.ofReal (cutWedgeModularEnergy m hm 0 f) ∧
    arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm 0 f) < ⊤ := by
  sorry

theorem poincare_wedge_cut_coherent_arakiRelativeEntropy (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (f : SchwartzSpace4) :
    0 ≤ cutWedgeModularEnergy m hm 0 (poincareActTestFn g⁻¹ f) ∧
    arakiRelativeEntropy (poincareWedgeCutRelativeData m hm g f) =
      ENNReal.ofReal (cutWedgeModularEnergy m hm 0 (poincareActTestFn g⁻¹ f)) ∧
    arakiRelativeEntropy (poincareWedgeCutRelativeData m hm g f) < ⊤ := by
  rw [arakiRelativeEntropy_poincareWedgeCut_eq_zero]
  exact cut_wedge_zero_arakiRelativeEntropy m hm (poincareActTestFn g⁻¹ f)

theorem shifted_wedge_cut_coherent_arakiRelativeEntropy (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) :
    0 ≤ cutWedgeModularEnergy m hm v f ∧
    arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v f) =
      ENNReal.ofReal (cutWedgeModularEnergy m hm v f) ∧
    arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v f) < ⊤ := by
  let g : PoincareCover := (v, (1 : SL2C))
  have heq : arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v f) =
      arakiRelativeEntropy (poincareWedgeCutRelativeData m hm g f) :=
    arakiRelativeEntropy_eq_of_same_data (shiftedWedgeVN_eq_poincareWedgeVN m hm v) rfl rfl
  rw [heq, cutWedgeModularEnergy_eq_zero_shift m hm v f]
  exact poincare_wedge_cut_coherent_arakiRelativeEntropy m hm g f

theorem shifted_left_wedge_cut_coherent_arakiRelativeEntropy (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) :
    0 ≤ cutLeftWedgeModularEnergy m hm v f ∧
    arakiRelativeEntropy (shiftedLeftWedgeCutRelativeData m hm v f) =
      ENNReal.ofReal (cutLeftWedgeModularEnergy m hm v f) ∧
    arakiRelativeEntropy (shiftedLeftWedgeCutRelativeData m hm v f) < ⊤ := by
  let g : PoincareCover := (v, zRotPi)
  have heq : arakiRelativeEntropy (shiftedLeftWedgeCutRelativeData m hm v f) =
      arakiRelativeEntropy (poincareWedgeCutRelativeData m hm g f) :=
    arakiRelativeEntropy_eq_of_same_data (shiftedLeftWedgeVN_eq_poincareWedgeVN m hm v) rfl rfl
  rw [heq, cutLeftWedgeModularEnergy_eq_zero_zRotPi m hm v f]
  exact poincare_wedge_cut_coherent_arakiRelativeEntropy m hm g f

theorem poincare_null_shifted_wedge_cut_arakiRelativeEntropy (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (s : ℝ) (f : SchwartzSpace4) :
    let ts : PoincareCover := (![s, s, 0, 0], 1)
    let gs : PoincareCover := g * ts
    0 ≤ cutWedgeModularEnergy m hm ![s, s, 0, 0] (poincareActTestFn g⁻¹ f) ∧
    arakiRelativeEntropy (poincareWedgeCutRelativeData m hm gs f) =
      ENNReal.ofReal (cutWedgeModularEnergy m hm ![s, s, 0, 0] (poincareActTestFn g⁻¹ f)) ∧
    arakiRelativeEntropy (poincareWedgeCutRelativeData m hm gs f) < ⊤ := by
  intro ts gs
  have hact : poincareActTestFn gs⁻¹ f =
      poincareActTestFn ts⁻¹ (poincareActTestFn g⁻¹ f) := by
    change poincareActTestFn (g * ts)⁻¹ f = _
    rw [mul_inv_rev, poincareActTestFn_mul]
  have he := poincare_wedge_cut_coherent_arakiRelativeEntropy m hm gs f
  have hsh := cutWedgeModularEnergy_eq_zero_shift m hm ![s, s, 0, 0] (poincareActTestFn g⁻¹ f)
  rw [hact] at he
  rwa [← hsh] at he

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
