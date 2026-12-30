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
