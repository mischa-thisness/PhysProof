import PhysProof.Physics.Gravity.CoherentEntropyAreaEinsteinEquiv
import PhysProof.Physics.Gravity.LinearizedEinsteinExistence
import PhysProof.Physics.Gravity.LinearizedAreaIdentity
import PhysProof.Physics.Gravity.PlanesToLinearizedEinstein
import PhysProof.Physics.QFT.FreeField.CutWedgeRelativeEntropy
import PhysProof.Physics.QFT.FreeField.ClassicalWaveModularEnergy
import PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Two-Coherent-Wave Relative Entropy — Cut-wedge Araki entropy for coherent pairs and area-balance obstruction; assumes 1/(4G), flat 4D background, admissible linearized h, free massive scalar coherent states. -/

namespace PhysProof.Physics.QFT.FreeField.TwoCoherentWaveRelativeEntropy

open Filter MeasureTheory Matrix Set Topology
open PhysProof.BoseFockSpace PhysProof.FockAntiunitary PhysProof.FreeScalarLocalAlgebras
open PhysProof.FreeScalarVacuumAlgebraNet
open PhysProof.ModularTheory.BoundedRecovery
open PhysProof.Analysis.ModularTheory.ArakiRelativeEntropy
open PhysProof.Analysis.ModularTheory.BorelSpectralBridge
open PhysProof.Physics.QFT.FreeField.CoherentStatesWeyl
open PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar
open PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
open PhysProof.Physics.QFT.FreeField.CutWedgeRelativeEntropy
open PhysProof.Physics.QFT.Axioms.ModularRelativeEntropy
open PhysProof.CoordinateCurvature
open PhysProof.CurvedNullToTensor
open PhysProof.EinsteinFromClausius
open PhysProof.LinearizedGravitationalWaves
open PhysProof.LinearizedAreaIdentity
open PhysProof.PlanesToLinearizedEinstein
open PhysProof.LinearizedEinsteinExistence
open PhysProof.CoherentEntropyAreaEinsteinEquiv
open scoped BigOperators ContDiff

noncomputable section

universe u

open PauliJordan (Position Momentum)

section GeneralUnitaryCovariance

private def realToComplexUnitMap : C(UnitInterval, ℝ) →ₐ[ℝ] C(UnitInterval, ℂ) where
  toFun f := ⟨fun r => (f r : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  map_one' := by ext r; simp
  map_mul' f g := by ext r; simp
  map_zero' := by ext r; simp
  map_add' f g := by ext r; simp
  commutes' r := by ext t; simp

private theorem realToComplexUnitMap_continuous : Continuous realToComplexUnitMap :=
  ContinuousMap.continuous_postcomp ⟨Complex.ofReal, Complex.continuous_ofReal⟩

private theorem norm_unitary_apply {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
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

private theorem inner_unitary_apply {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {u : H →L[ℂ] H} (huL : star u * u = 1) (x y : H) :
    inner ℂ (u x) (u y) = inner ℂ x y := by
  rw [← ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ x ((star u * u) y) = inner ℂ x y
  rw [huL]
  rfl

private theorem unitary_star_apply {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {u : H →L[ℂ] H} (huL : star u * u = 1) (x : H) :
    (star u) (u x) = x := by
  change (star u * u) x = x
  rw [huL]
  rfl

private theorem unitary_apply_star {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {u : H →L[ℂ] H} (huR : u * star u = 1) (x : H) :
    u ((star u) x) = x := by
  change (u * star u) x = x
  rw [huR]
  rfl

private def unitaryToLinearIsometryEquiv {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (u : H →L[ℂ] H) (huL : star u * u = 1) (huR : u * star u = 1) :
    H ≃ₗᵢ[ℂ] H where
  toFun := u
  map_add' := u.map_add
  map_smul' := u.map_smul
  invFun := fun x => (star u) x
  left_inv := unitary_star_apply huL
  right_inv := unitary_apply_star huR
  norm_map' := norm_unitary_apply huL

private theorem unitaryToLinearIsometryEquiv_conj_apply {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (u : H →L[ℂ] H) (huL : star u * u = 1) (huR : u * star u = 1) (a : H →L[ℂ] H) :
    (unitaryToLinearIsometryEquiv u huL huR).conjStarAlgEquiv a = u * a * star u := by
  ext x
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  rfl

private theorem smul_one_mem_commutant {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (c : ℂ) :
    c • (1 : H →L[ℂ] H) ∈ M.commutant := by
  rw [VonNeumannAlgebra.mem_commutant_iff]
  intro a _
  rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

private theorem smul_one_star_mul {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : ℂ} (hc : ‖c‖ = 1) :
    star (c • (1 : H →L[ℂ] H)) * (c • (1 : H →L[ℂ] H)) = 1 := by
  rw [star_smul, star_one, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul,
    Complex.star_def, Complex.conj_mul', hc, Complex.ofReal_one, one_pow, one_smul]

private theorem smul_one_mul_star {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : ℂ} (hc : ‖c‖ = 1) :
    (c • (1 : H →L[ℂ] H)) * star (c • (1 : H →L[ℂ] H)) = 1 := by
  rw [star_smul, star_one, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul,
    Complex.star_def, Complex.mul_conj', hc, Complex.ofReal_one, one_pow, one_smul]

set_option backward.isDefEq.respectTransparency false in
theorem arakiRelativeEntropy_commutant_unitary_invariant
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S₁ S₂ : RelativeCyclicSeparatingData H)
    (uC vC : H →L[ℂ] H)
    (huC : uC ∈ S₁.M.commutant) (huCL : star uC * uC = 1) (huCR : uC * star uC = 1)
    (hvC : vC ∈ S₁.M.commutant) (hvCL : star vC * vC = 1) (hvCR : vC * star vC = 1)
    (hM : S₂.M = S₁.M) (hphi : S₂.phi = vC S₁.phi) (hpsi : S₂.psi = uC S₁.psi) :
    (∀ F : BoundedContinuousFunction ℝ ℂ, S₂.D.calculus F = uC * S₁.D.calculus F * star uC) ∧
    arakiRelativeEntropy S₂ = arakiRelativeEntropy S₁ := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let : S₁.graph.HasOrthogonalProjection := S₁.graph_hasProjection
  let : S₂.graph.HasOrthogonalProjection := S₂.graph_hasProjection
  have hgraph_iff (x y : H) :
      HilbertPair.pair x y ∈ S₂.graph ↔
        HilbertPair.pair ((star uC) x) ((star vC) y) ∈ S₁.graph := by
    rw [S₂.graph_iff_closure, S₁.graph_iff_closure]
    let T : H × H ≃ₜ H × H :=
      { toFun := fun p => (uC p.1, vC p.2)
        invFun := fun p => ((star uC) p.1, (star vC) p.2)
        left_inv := fun ⟨a, b⟩ => Prod.ext (unitary_star_apply huCL a) (unitary_star_apply hvCL b)
        right_inv := fun ⟨a, b⟩ => Prod.ext (unitary_apply_star huCR a) (unitary_apply_star hvCR b)
        continuous_toFun :=
          (uC.continuous.comp continuous_fst).prodMk (vC.continuous.comp continuous_snd)
        continuous_invFun :=
          ((star uC).continuous.comp continuous_fst).prodMk
            ((star vC).continuous.comp continuous_snd) }
    let Core₁ := {p : H × H | ∃ a : H →L[ℂ] H, a ∈ S₁.M ∧ p = (a S₁.psi, (star a) S₁.phi)}
    let Core₂ := {p : H × H | ∃ a : H →L[ℂ] H, a ∈ S₂.M ∧ p = (a S₂.psi, (star a) S₂.phi)}
    have hcore : Core₂ = T '' Core₁ := by
      ext ⟨x', y'⟩
      constructor
      · rintro ⟨a, ha, hxy⟩
        have ha₁ : a ∈ S₁.M := hM ▸ ha
        have hcu := (VonNeumannAlgebra.mem_commutant_iff.mp huC) a ha₁
        have hcv := (VonNeumannAlgebra.mem_commutant_iff.mp hvC) (star a) (star_mem ha₁)
        refine ⟨(a S₁.psi, (star a) S₁.phi), ⟨a, ha₁, rfl⟩, ?_⟩
        apply Prod.ext
        · have hx : x' = a S₂.psi := congrArg Prod.fst hxy
          rw [hx, hpsi]
          exact (congrArg (fun X : H →L[ℂ] H => X S₁.psi) hcu).symm
        · have hy : y' = (star a) S₂.phi := congrArg Prod.snd hxy
          rw [hy, hphi]
          exact (congrArg (fun X : H →L[ℂ] H => X S₁.phi) hcv).symm
      · rintro ⟨_, ⟨a, ha₁, rfl⟩, hxy⟩
        have hcu := (VonNeumannAlgebra.mem_commutant_iff.mp huC) a ha₁
        have hcv := (VonNeumannAlgebra.mem_commutant_iff.mp hvC) (star a) (star_mem ha₁)
        refine ⟨a, hM.symm ▸ ha₁, ?_⟩
        apply Prod.ext
        · have hx : uC (a S₁.psi) = x' := congrArg Prod.fst hxy
          rw [← hx, hpsi]
          exact (congrArg (fun X : H →L[ℂ] H => X S₁.psi) hcu).symm
        · have hy : vC ((star a) S₁.phi) = y' := congrArg Prod.snd hxy
          rw [← hy, hphi]
          exact (congrArg (fun X : H →L[ℂ] H => X S₁.phi) hcv).symm
    change (x, y) ∈ closure Core₂ ↔ ((star uC) x, (star vC) y) ∈ closure Core₁
    rw [hcore, ← T.image_closure]
    constructor
    · rintro ⟨⟨a, b⟩, hab, hxy⟩
      have hx : uC a = x := congrArg Prod.fst hxy
      have hy : vC b = y := congrArg Prod.snd hxy
      rw [← hx, ← hy, unitary_star_apply huCL, unitary_star_apply hvCL]
      exact hab
    · intro h
      exact ⟨((star uC) x, (star vC) y), h,
        Prod.ext (unitary_apply_star huCR x) (unitary_apply_star hvCR y)⟩
  have hA : S₂.A = uC * S₁.A * star uC := by
    apply ContinuousLinearMap.ext
    intro x
    let ax : H := uC (S₁.A ((star uC) x))
    let cx : H := vC (S₁.blockC ((star uC) x))
    have hmem : HilbertPair.pair ax cx ∈ S₂.graph := by
      rw [hgraph_iff]
      dsimp only [ax, cx]
      rw [unitary_star_apply huCL, unitary_star_apply hvCL]
      have hp := Submodule.starProjection_apply_mem S₁.graph (HilbertPair.pair ((star uC) x) 0)
      rw [S₁.projection_inl] at hp
      exact hp
    have horth : HilbertPair.pair (x - ax) (-cx) ∈ S₂.graphᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro ⟨x', y'⟩ hp
      have hp' : HilbertPair.pair ((star uC) x') ((star vC) y') ∈ S₁.graph :=
        (hgraph_iff x' y').mp hp
      have hsub := Submodule.sub_starProjection_mem_orthogonal (K := S₁.graph)
        (HilbertPair.pair ((star uC) x) 0)
      rw [S₁.projection_inl] at hsub
      have h0 := (Submodule.mem_orthogonal S₁.graph _).mp hsub _ hp'
      change inner ℝ ((star uC) x') ((star uC) x - S₁.A ((star uC) x)) +
        inner ℝ ((star vC) y') (0 - S₁.blockC ((star uC) x)) = 0 at h0
      change inner ℝ x' (x - ax) + inner ℝ y' (-cx) = 0
      have h1 : inner ℂ x' (x - ax) =
          inner ℂ ((star uC) x') ((star uC) x - S₁.A ((star uC) x)) := by
        have hxa : x - ax = uC ((star uC) x - S₁.A ((star uC) x)) := by
          rw [map_sub]
          change x - uC (S₁.A ((star uC) x)) = uC ((star uC) x) - uC (S₁.A ((star uC) x))
          rw [unitary_apply_star huCR]
        rw [hxa, ← inner_unitary_apply huCL ((star uC) x') ((star uC) x - S₁.A ((star uC) x)),
          unitary_apply_star huCR]
      have h2 : inner ℂ y' (-cx) =
          inner ℂ ((star vC) y') (0 - S₁.blockC ((star uC) x)) := by
        have hcy : -cx = vC (0 - S₁.blockC ((star uC) x)) := by
          simp only [cx, zero_sub, map_neg]
        rw [hcy, ← inner_unitary_apply hvCL ((star vC) y') (0 - S₁.blockC ((star uC) x)),
          unitary_apply_star hvCR]
      change (inner ℂ x' (x - ax)).re + (inner ℂ y' (-cx)).re = 0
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
  have hconj_mul (T₁ T₂ : H →L[ℂ] H) :
      (uC * T₁ * star uC) * (uC * T₂ * star uC) = uC * (T₁ * T₂) * star uC := by
    calc (uC * T₁ * star uC) * (uC * T₂ * star uC)
        = uC * T₁ * (star uC * uC) * T₂ * star uC := by noncomm_ring
      _ = uC * (T₁ * T₂) * star uC := by rw [huCL]; noncomm_ring
  have hreal : ∀ g : C(UnitInterval, ℝ),
      S₂.intervalCalculus (realToComplexUnitMap g) =
        uC * S₁.intervalCalculus (realToComplexUnitMap g) * star uC := by
    have hcontR : Continuous (fun g : C(UnitInterval, ℝ) =>
        uC * S₁.intervalCalculus (realToComplexUnitMap g) * star uC) :=
      (continuous_const.mul (S₁.intervalCalculus_continuous.comp
        realToComplexUnitMap_continuous)).mul continuous_const
    have hcl : IsClosed {g : C(UnitInterval, ℝ) |
        S₂.intervalCalculus (realToComplexUnitMap g) =
          uC * S₁.intervalCalculus (realToComplexUnitMap g) * star uC} :=
      isClosed_eq (S₂.intervalCalculus_continuous.comp realToComplexUnitMap_continuous) hcontR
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
      rw [hid, S₂.intervalCalculus_coordinate, S₁.intervalCalculus_coordinate, hA]
    | star_id =>
      simp only [star_trivial]
      have hid : realToComplexUnitMap (ContinuousMap.restrict UnitInterval (ContinuousMap.id ℝ)) =
          intervalCoordinate := by ext t; rfl
      rw [hid, S₂.intervalCalculus_coordinate, S₁.intervalCalculus_coordinate, hA]
    | add g₁ g₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, h₁, h₂, mul_add, add_mul]
    | mul g₁ g₂ h₁ h₂ =>
      rw [map_mul, map_mul, map_mul, h₁, h₂, hconj_mul]
    | frequently g hg =>
      have hmem : g ∈ closure {f : C(UnitInterval, ℝ) |
          S₂.intervalCalculus (realToComplexUnitMap f) =
            uC * S₁.intervalCalculus (realToComplexUnitMap f) * star uC} :=
        mem_closure_of_frequently_of_tendsto hg tendsto_id
      rwa [hcl.closure_eq] at hmem
  have hint (g : C(UnitInterval, ℂ)) :
      S₂.intervalCalculus g = uC * S₁.intervalCalculus g * star uC := by
    let gre : C(UnitInterval, ℝ) := ⟨fun r => (g r).re, Complex.continuous_re.comp g.continuous⟩
    let gim : C(UnitInterval, ℝ) := ⟨fun r => (g r).im, Complex.continuous_im.comp g.continuous⟩
    have hsplit : g = realToComplexUnitMap gre + Complex.I • realToComplexUnitMap gim := by
      ext r
      change g r = ((g r).re : ℂ) + Complex.I * ((g r).im : ℂ)
      rw [mul_comm, Complex.re_add_im]
    rw [hsplit, map_add, map_smul, map_add, map_smul, hreal gre, hreal gim,
      mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have hD (F : BoundedContinuousFunction ℝ ℂ) :
      S₂.D.calculus F = uC * S₁.D.calculus F * star uC := by
    apply S₂.ext_of_mul_K
    change S₂.logCalculusOp F * S₂.K = (uC * S₁.D.calculus F * star uC) * S₂.K
    rw [S₂.logCalculusOp_mul_K]
    have hKS : S₂.K = uC * S₁.K * star uC := by
      rw [← S₂.intervalCalculus_weight, ← S₁.intervalCalculus_weight, hint]
    rw [hKS, hconj_mul]
    change S₂.intervalCalculus (weightedPullback F) = uC * (S₁.logCalculusOp F * S₁.K) * star uC
    rw [S₁.logCalculusOp_mul_K, hint]
    rfl
  refine ⟨hD, ?_⟩
  unfold arakiRelativeEntropy
  refine iSup_congr fun M => congrArg ENNReal.ofReal ?_
  unfold arakiApprox
  rw [hD, hpsi]
  change (inner ℂ (uC S₁.psi) (uC (S₁.D.calculus (arakiCutoff M) ((star uC) (uC S₁.psi))))).re = _
  rw [unitary_star_apply huCL, inner_unitary_apply huCL]

theorem arakiRelativeEntropy_unitaryNormalizer
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S₁ S₂ : RelativeCyclicSeparatingData H)
    (V : H ≃ₗᵢ[ℂ] H)
    (hV : conjVonNeumannAlgebra V S₁.M = S₁.M)
    (hM : S₂.M = S₁.M) (hphi : S₂.phi = V S₁.phi) (hpsi : S₂.psi = V S₁.psi) :
    arakiRelativeEntropy S₂ = arakiRelativeEntropy S₁ := by
  rw [arakiRelativeEntropy_eq_of_same_data (S₂ := conjRelativeData V S₁)
    (hM.trans hV.symm) hphi hpsi, arakiRelativeEntropy_conjRelativeData]

theorem arakiRelativeEntropy_unitaryNormalizer_invariant
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S₁ S₂ : RelativeCyclicSeparatingData H)
    (u : H →L[ℂ] H)
    (huL : star u * u = 1) (huR : u * star u = 1)
    (hnorm_fwd : ∀ a : H →L[ℂ] H, a ∈ S₁.M → u * a * star u ∈ S₁.M)
    (hnorm_bwd : ∀ a : H →L[ℂ] H, a ∈ S₁.M → star u * a * u ∈ S₁.M)
    (c₁ c₂ : ℂ) (hc₁ : ‖c₁‖ = 1) (hc₂ : ‖c₂‖ = 1)
    (hM : S₂.M = S₁.M) (hphi : S₂.phi = c₁ • u S₁.phi) (hpsi : S₂.psi = c₂ • u S₁.psi) :
    arakiRelativeEntropy S₂ = arakiRelativeEntropy S₁ := by
  let V : H ≃ₗᵢ[ℂ] H := unitaryToLinearIsometryEquiv u huL huR
  have hV : conjVonNeumannAlgebra V S₁.M = S₁.M := by
    ext a
    change a ∈ V.conjStarAlgEquiv '' (S₁.M : Set (H →L[ℂ] H)) ↔ a ∈ S₁.M
    constructor
    · rintro ⟨b, hb, rfl⟩
      rw [unitaryToLinearIsometryEquiv_conj_apply]
      exact hnorm_fwd b hb
    · intro ha
      refine ⟨star u * a * u, hnorm_bwd a ha, ?_⟩
      rw [unitaryToLinearIsometryEquiv_conj_apply]
      calc u * (star u * a * u) * star u
          = (u * star u) * a * (u * star u) := by noncomm_ring
        _ = a := by rw [huR, one_mul, mul_one]
  let SV := conjRelativeData V S₁
  have hSV_M : SV.M = S₁.M := hV
  have hS₂_M : S₂.M = SV.M := hM.trans hSV_M.symm
  have hphi' : S₂.phi = (c₁ • (1 : H →L[ℂ] H)) SV.phi := by
    change S₂.phi = c₁ • u S₁.phi
    exact hphi
  have hpsi' : S₂.psi = (c₂ • (1 : H →L[ℂ] H)) SV.psi := by
    change S₂.psi = c₂ • u S₁.psi
    exact hpsi
  have hinv := (arakiRelativeEntropy_commutant_unitary_invariant SV S₂
    (c₂ • (1 : H →L[ℂ] H)) (c₁ • (1 : H →L[ℂ] H))
    (smul_one_mem_commutant SV.M c₂) (smul_one_star_mul hc₂) (smul_one_mul_star hc₂)
    (smul_one_mem_commutant SV.M c₁) (smul_one_star_mul hc₁) (smul_one_mul_star hc₁)
    hS₂_M hphi' hpsi').2
  exact hinv.trans (arakiRelativeEntropy_conjRelativeData V S₁)

end GeneralUnitaryCovariance

section TwoCoherentWedgeData

def twoCoherentWedgeData (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f₁ f₂ : SchwartzSpace4) :
    RelativeCyclicSeparatingData (ScalarFockSpace m hm) where
  M := shiftedWedgeVN m hm v
  phi := wedgeWeylState m hm f₁
  psi := wedgeWeylState m hm f₂
  norm_phi := wedgeWeylState_norm m hm f₁
  norm_psi := wedgeWeylState_norm m hm f₂
  cyclic_phi :=
    regionBicommutant_wedgeWeylState_cyclic m hm (shiftedRindlerWedge v) f₁
      (shiftedWedgeVN_vacuum_cyclic m hm v)
  separating_phi :=
    regionBicommutant_wedgeWeylState_separating m hm (shiftedRindlerWedge v) f₁
      (shiftedWedgeVN_vacuum_separating m hm v)
  cyclic_psi :=
    regionBicommutant_wedgeWeylState_cyclic m hm (shiftedRindlerWedge v) f₂
      (shiftedWedgeVN_vacuum_cyclic m hm v)
  separating_psi :=
    regionBicommutant_wedgeWeylState_separating m hm (shiftedRindlerWedge v) f₂
      (shiftedWedgeVN_vacuum_separating m hm v)

def twoCoherentLeftWedgeData (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f₁ f₂ : SchwartzSpace4) :
    RelativeCyclicSeparatingData (ScalarFockSpace m hm) where
  M := shiftedLeftWedgeVN m hm v
  phi := wedgeWeylState m hm f₁
  psi := wedgeWeylState m hm f₂
  norm_phi := wedgeWeylState_norm m hm f₁
  norm_psi := wedgeWeylState_norm m hm f₂
  cyclic_phi :=
    regionBicommutant_wedgeWeylState_cyclic m hm (shiftedLeftRindlerWedge v) f₁
      (shiftedLeftWedgeVN_vacuum_cyclic m hm v)
  separating_phi :=
    regionBicommutant_wedgeWeylState_separating m hm (shiftedLeftRindlerWedge v) f₁
      (shiftedLeftWedgeVN_vacuum_separating m hm v)
  cyclic_psi :=
    regionBicommutant_wedgeWeylState_cyclic m hm (shiftedLeftRindlerWedge v) f₂
      (shiftedLeftWedgeVN_vacuum_cyclic m hm v)
  separating_psi :=
    regionBicommutant_wedgeWeylState_separating m hm (shiftedLeftRindlerWedge v) f₂
      (shiftedLeftWedgeVN_vacuum_separating m hm v)

def twoCoherentPoincareWedgeData (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (f₁ f₂ : SchwartzSpace4) :
    RelativeCyclicSeparatingData (ScalarFockSpace m hm) where
  M := poincareWedgeVN m hm g
  phi := wedgeWeylState m hm f₁
  psi := wedgeWeylState m hm f₂
  norm_phi := wedgeWeylState_norm m hm f₁
  norm_psi := wedgeWeylState_norm m hm f₂
  cyclic_phi :=
    regionBicommutant_wedgeWeylState_cyclic m hm (poincareActOnRegion g rightRindlerWedge) f₁
      (poincareWedgeVN_vacuum_cyclic m hm g)
  separating_phi :=
    regionBicommutant_wedgeWeylState_separating m hm (poincareActOnRegion g rightRindlerWedge) f₁
      (poincareWedgeVN_vacuum_separating m hm g)
  cyclic_psi :=
    regionBicommutant_wedgeWeylState_cyclic m hm (poincareActOnRegion g rightRindlerWedge) f₂
      (poincareWedgeVN_vacuum_cyclic m hm g)
  separating_psi :=
    regionBicommutant_wedgeWeylState_separating m hm (poincareActOnRegion g rightRindlerWedge) f₂
      (poincareWedgeVN_vacuum_separating m hm g)

def twoCoherentWedgeArakiEntropy (m : ℝ) (hm : 0 < m) (f₁ f₂ : SchwartzSpace4)
    (g : PoincareCover) (s : ℝ) : ℝ :=
  let ts : PoincareCover := (![s, s, 0, 0], 1)
  (arakiRelativeEntropy
    (twoCoherentPoincareWedgeData m hm (g * ts) f₁ f₂)).toReal

end TwoCoherentWedgeData

section TwoCoherentWedgeEntropy

private theorem dense_span_expVec_aux {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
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

private theorem clm_ext_expVec_aux {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [CompleteSpace h] {A B : BoseFockSpace h →L[ℂ] BoseFockSpace h}
    (hab : ∀ w : h, A (expVec w) = B (expVec w)) : A = B := by
  apply ContinuousLinearMap.ext
  intro x
  refine dense_span_expVec_aux.induction ?_ (isClosed_eq A.continuous B.continuous) x
  intro z hz
  induction hz using Submodule.span_induction with
  | mem y hy => obtain ⟨w, rfl⟩ := hy; exact hab w
  | zero => simp
  | add a b _ _ iha ihb => rw [map_add, map_add, iha, ihb]
  | smul c a _ ih => rw [map_smul, map_smul, ih]

private theorem star_wedgeWeylUnitary_eq_neg (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    star (wedgeWeylUnitary m hm f) = wedgeWeylUnitary m hm (-f) := by
  change star ((segalUnitaryGroup (massShellRestriction m hm f)).U 1).toClm =
    ((segalUnitaryGroup (massShellRestriction m hm (-f))).U 1).toClm
  rw [segalUnitaryGroup_star, massShellRestriction_neg]
  apply clm_ext_expVec_aux
  intro w
  rw [segalUnitaryGroup_expVec, segalUnitaryGroup_expVec]
  simp only [norm_neg, inner_neg_left, smul_neg, neg_smul, Complex.ofReal_neg, mul_neg, neg_mul,
    neg_sq]

private theorem wedgeWeylUnitary_normalizes_bicommutant_bwd (m : ℝ) (hm : 0 < m)
    (O : Set MinkowskiSpace) (f : SchwartzSpace4)
    (a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (ha : a ∈ bicommutantVN (regionAlgebra m hm O)) :
    star (wedgeWeylUnitary m hm f) * a * wedgeWeylUnitary m hm f ∈
      bicommutantVN (regionAlgebra m hm O) := by
  have hneg := wedgeWeylUnitary_normalizes_bicommutant m hm O (-f) a ha
  rwa [← star_wedgeWeylUnitary_eq_neg m hm f, star_star] at hneg

private theorem wedgeWeylUnitary_apply_state (m : ℝ) (hm : 0 < m)
    (f₁ f₂ : SchwartzSpace4) :
    wedgeWeylUnitary m hm f₁ (wedgeWeylState m hm f₂) =
      Complex.exp (Complex.I * (-((inner ℂ (massShellRestriction m hm f₁)
        (massShellRestriction m hm f₂)).im : ℝ) : ℂ)) •
        wedgeWeylState m hm (f₁ + f₂) := by
  change ((segalUnitaryGroup (massShellRestriction m hm f₁)).U 1).toClm (wedgeWeylState m hm f₂) = _
  rw [wedgeWeylState_eq_expVec m hm f₂, map_smul]
  rw [segalUnitaryGroup_expVec, wedgeWeylState_eq_expVec m hm (f₁ + f₂)]
  change Complex.exp _ • (Complex.exp _ • expVec _) =
    Complex.exp _ • (Complex.exp _ • expVec _)
  rw [smul_smul, smul_smul, massShellRestriction_add]
  have hvec : Complex.I • massShellRestriction m hm f₂ +
      (Complex.I * ((1 : ℝ) : ℂ)) • massShellRestriction m hm f₁ =
      Complex.I • (massShellRestriction m hm f₁ + massShellRestriction m hm f₂) := by
    rw [Complex.ofReal_one, mul_one, smul_add, add_comm]
  rw [hvec]
  congr 1
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hnorm_add : ‖massShellRestriction m hm f₁ + massShellRestriction m hm f₂‖ ^ 2 =
      ‖massShellRestriction m hm f₁‖ ^ 2 + ‖massShellRestriction m hm f₂‖ ^ 2 +
        2 * (inner ℂ (massShellRestriction m hm f₁) (massShellRestriction m hm f₂)).re := by
    rw [norm_add_sq (𝕜 := ℂ)]
    simp only [RCLike.re_to_complex]
    ring
  rw [hnorm_add, inner_smul_right]
  have hdec := Complex.re_add_im
    (inner ℂ (massShellRestriction m hm f₁) (massShellRestriction m hm f₂))
  have hIi : Complex.I * ((1 : ℝ) : ℂ) * (Complex.I *
      inner ℂ (massShellRestriction m hm f₁) (massShellRestriction m hm f₂)) =
      -inner ℂ (massShellRestriction m hm f₁) (massShellRestriction m hm f₂) := by
    push_cast
    linear_combination inner ℂ (massShellRestriction m hm f₁) (massShellRestriction m hm f₂) *
      Complex.I_sq
  rw [hIi]
  push_cast
  linear_combination hdec

private theorem wedgeWeylUnitary_apply_diff_state (m : ℝ) (hm : 0 < m)
    (f₁ f₂ : SchwartzSpace4) :
    wedgeWeylState m hm f₂ =
      Complex.exp (Complex.I * ((inner ℂ (massShellRestriction m hm f₁)
        (massShellRestriction m hm (f₂ - f₁))).im : ℂ)) •
        wedgeWeylUnitary m hm f₁ (wedgeWeylState m hm (f₂ - f₁)) := by
  rw [wedgeWeylUnitary_apply_state m hm f₁ (f₂ - f₁), add_sub_cancel, smul_smul, ← Complex.exp_add]
  have hz : Complex.I * ((inner ℂ (massShellRestriction m hm f₁)
      (massShellRestriction m hm (f₂ - f₁))).im : ℂ) +
      Complex.I * (-((inner ℂ (massShellRestriction m hm f₁)
        (massShellRestriction m hm (f₂ - f₁))).im : ℝ) : ℂ) = 0 := by
    ring
  rw [hz, Complex.exp_zero, one_smul]

private theorem norm_exp_I_mul_real (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private theorem regionBicommutant_twoCoherent_arakiRelativeEntropy_eq (m : ℝ) (hm : 0 < m)
    (O : Set MinkowskiSpace) (f₁ f₂ : SchwartzSpace4)
    (S_vac S_two : RelativeCyclicSeparatingData (ScalarFockSpace m hm))
    (hM1 : S_vac.M = bicommutantVN (regionAlgebra m hm O))
    (hphi1 : S_vac.phi = vacuum (OneParticleSpace m hm))
    (hpsi1 : S_vac.psi = wedgeWeylState m hm (f₂ - f₁))
    (hM2 : S_two.M = bicommutantVN (regionAlgebra m hm O))
    (hphi2 : S_two.phi = wedgeWeylState m hm f₁)
    (hpsi2 : S_two.psi = wedgeWeylState m hm f₂) :
    arakiRelativeEntropy S_two = arakiRelativeEntropy S_vac := by
  let c₂ : ℂ := Complex.exp (Complex.I * ((inner ℂ (massShellRestriction m hm f₁)
    (massShellRestriction m hm (f₂ - f₁))).im : ℂ))
  exact arakiRelativeEntropy_unitaryNormalizer_invariant S_vac S_two
    (wedgeWeylUnitary m hm f₁)
    (wedgeWeylUnitary_star_mul m hm f₁)
    (wedgeWeylUnitary_mul_star m hm f₁)
    (fun a ha => hM1 ▸ wedgeWeylUnitary_normalizes_bicommutant m hm O f₁ a (hM1 ▸ ha))
    (fun a ha => hM1 ▸ wedgeWeylUnitary_normalizes_bicommutant_bwd m hm O f₁ a (hM1 ▸ ha))
    1 c₂ norm_one (norm_exp_I_mul_real _)
    (hM2.trans hM1.symm)
    (by rw [hphi2, hphi1, one_smul]; rfl)
    (by rw [hpsi2, hpsi1]; exact wedgeWeylUnitary_apply_diff_state m hm f₁ f₂)

private theorem classicalWaveStressEnergy_smul (m : ℝ) (hm : 0 < m)
    (r : ℝ) (f : SchwartzSpace4) (x : MinkowskiSpace) :
    ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm (r • f) x =
      r ^ 2 • ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x := by
  have hwf : ClassicalWaveModularEnergy.classicalWave m hm (r • f) =
      fun y => r * ClassicalWaveModularEnergy.classicalWave m hm f y :=
    funext (ClassicalWaveModularEnergy.classicalWave_smul m hm r f)
  have hpd (a : Fin 4) : pd a (ClassicalWaveModularEnergy.classicalWave m hm (r • f)) x =
      r * pd a (ClassicalWaveModularEnergy.classicalWave m hm f) x := by
    rw [hwf]
    exact pd_const_mul r
      ((ClassicalWaveModularEnergy.contDiff_classicalWave m hm f).differentiable (by simp) x) a
  ext a b
  unfold ClassicalWaveModularEnergy.classicalWaveStressEnergy
    CurvedFieldConservation.scalarStressEnergy
    CurvedFieldConservation.scalarKinetic ClassicalWaveModularEnergy.classicalMassPotential
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hpd]
  rw [ClassicalWaveModularEnergy.classicalWave_smul]
  have hsum :
      (∑ c : Fin 4, ∑ d : Fin 4, (minkowskiMat (d := 4))⁻¹ c d *
        ((r * pd c (ClassicalWaveModularEnergy.classicalWave m hm f) x) *
          (r * pd d (ClassicalWaveModularEnergy.classicalWave m hm f) x))) =
      r ^ 2 * ∑ c : Fin 4, ∑ d : Fin 4, (minkowskiMat (d := 4))⁻¹ c d *
        (pd c (ClassicalWaveModularEnergy.classicalWave m hm f) x *
          pd d (ClassicalWaveModularEnergy.classicalWave m hm f) x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [hsum]
  ring

private theorem classicalWaveStressEnergy_neg (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x : MinkowskiSpace) :
    ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm (-f) x =
      ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x := by
  have hneg : (-f : SchwartzSpace4) = (-1 : ℝ) • f := by rw [neg_one_smul]
  rw [hneg, classicalWaveStressEnergy_smul]
  norm_num

private theorem cutWedgeModularEnergy_neg (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) :
    cutWedgeModularEnergy m hm v (-f) = cutWedgeModularEnergy m hm v f := by
  unfold cutWedgeModularEnergy
  have hint :
      (∫ x : Momentum in rightHalfSpace v,
        (x 0 - v 1) * CutWedgeRelativeEntropy.classicalWaveStressEnergy m hm (-f)
          (CutWedgeRelativeEntropy.spacetimePoint (v 0) x) 0 0) =
      (∫ x : Momentum in rightHalfSpace v,
        (x 0 - v 1) * CutWedgeRelativeEntropy.classicalWaveStressEnergy m hm f
          (CutWedgeRelativeEntropy.spacetimePoint (v 0) x) 0 0) := by
    refine setIntegral_congr_fun
      (isOpen_lt continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).measurableSet
      fun x _ => ?_
    change (x 0 - v 1) * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm (-f) _ 0 0 =
      (x 0 - v 1) * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f _ 0 0
    rw [classicalWaveStressEnergy_neg]
  rw [hint]

private theorem cutWedgeModularEnergy_zero (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) :
    cutWedgeModularEnergy m hm v 0 = 0 := by
  have h0 : (0 : SchwartzSpace4) = (0 : ℝ) • (0 : SchwartzSpace4) := by simp
  have hT0 : ∀ z : MinkowskiSpace,
      ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm 0 z = 0 := fun z => by
    conv_lhs => rw [h0]
    rw [classicalWaveStressEnergy_smul]
    simp
  unfold cutWedgeModularEnergy
  have hz : (fun x : Momentum =>
      (x 0 - v 1) * CutWedgeRelativeEntropy.classicalWaveStressEnergy m hm 0
        (CutWedgeRelativeEntropy.spacetimePoint (v 0) x) 0 0) = fun _ => 0 := by
    funext x
    change (x 0 - v 1) * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm 0 _ 0 0 = 0
    rw [hT0]
    simp
  rw [hz, integral_zero, mul_zero]

theorem two_coherent_wedge_arakiRelativeEntropy (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f₁ f₂ : SchwartzSpace4) :
    0 ≤ cutWedgeModularEnergy m hm v (f₂ - f₁) ∧
    arakiRelativeEntropy (twoCoherentWedgeData m hm v f₁ f₂) =
      arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v (f₂ - f₁)) ∧
    arakiRelativeEntropy (twoCoherentWedgeData m hm v f₁ f₂) =
      ENNReal.ofReal (cutWedgeModularEnergy m hm v (f₂ - f₁)) ∧
    arakiRelativeEntropy (twoCoherentWedgeData m hm v f₁ f₂) < ⊤ := by
  have hred : arakiRelativeEntropy (twoCoherentWedgeData m hm v f₁ f₂) =
      arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v (f₂ - f₁)) :=
    regionBicommutant_twoCoherent_arakiRelativeEntropy_eq m hm (shiftedRindlerWedge v) f₁ f₂
      (shiftedWedgeCutRelativeData m hm v (f₂ - f₁)) (twoCoherentWedgeData m hm v f₁ f₂)
      rfl rfl rfl rfl rfl rfl
  obtain ⟨hnn, heq, hfin⟩ := shifted_wedge_cut_coherent_arakiRelativeEntropy m hm v (f₂ - f₁)
  exact ⟨hnn, hred, hred.trans heq, by rwa [hred]⟩

theorem two_coherent_left_wedge_arakiRelativeEntropy (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f₁ f₂ : SchwartzSpace4) :
    0 ≤ cutLeftWedgeModularEnergy m hm v (f₂ - f₁) ∧
    arakiRelativeEntropy (twoCoherentLeftWedgeData m hm v f₁ f₂) =
      arakiRelativeEntropy (shiftedLeftWedgeCutRelativeData m hm v (f₂ - f₁)) ∧
    arakiRelativeEntropy (twoCoherentLeftWedgeData m hm v f₁ f₂) =
      ENNReal.ofReal (cutLeftWedgeModularEnergy m hm v (f₂ - f₁)) ∧
    arakiRelativeEntropy (twoCoherentLeftWedgeData m hm v f₁ f₂) < ⊤ := by
  have hred : arakiRelativeEntropy (twoCoherentLeftWedgeData m hm v f₁ f₂) =
      arakiRelativeEntropy (shiftedLeftWedgeCutRelativeData m hm v (f₂ - f₁)) :=
    regionBicommutant_twoCoherent_arakiRelativeEntropy_eq m hm (shiftedLeftRindlerWedge v) f₁ f₂
      (shiftedLeftWedgeCutRelativeData m hm v (f₂ - f₁)) (twoCoherentLeftWedgeData m hm v f₁ f₂)
      rfl rfl rfl rfl rfl rfl
  obtain ⟨hnn, heq, hfin⟩ := shifted_left_wedge_cut_coherent_arakiRelativeEntropy m hm v (f₂ - f₁)
  exact ⟨hnn, hred, hred.trans heq, by rwa [hred]⟩

theorem two_coherent_poincare_wedge_arakiRelativeEntropy (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (f₁ f₂ : SchwartzSpace4) :
    0 ≤ cutWedgeModularEnergy m hm 0 (poincareActTestFn g⁻¹ (f₂ - f₁)) ∧
    arakiRelativeEntropy (twoCoherentPoincareWedgeData m hm g f₁ f₂) =
      arakiRelativeEntropy (poincareWedgeCutRelativeData m hm g (f₂ - f₁)) ∧
    arakiRelativeEntropy (twoCoherentPoincareWedgeData m hm g f₁ f₂) =
      ENNReal.ofReal (cutWedgeModularEnergy m hm 0 (poincareActTestFn g⁻¹ (f₂ - f₁))) ∧
    arakiRelativeEntropy (twoCoherentPoincareWedgeData m hm g f₁ f₂) < ⊤ := by
  have hred : arakiRelativeEntropy (twoCoherentPoincareWedgeData m hm g f₁ f₂) =
      arakiRelativeEntropy (poincareWedgeCutRelativeData m hm g (f₂ - f₁)) :=
    regionBicommutant_twoCoherent_arakiRelativeEntropy_eq m hm
      (poincareActOnRegion g rightRindlerWedge) f₁ f₂
      (poincareWedgeCutRelativeData m hm g (f₂ - f₁)) (twoCoherentPoincareWedgeData m hm g f₁ f₂)
      rfl rfl rfl rfl rfl rfl
  obtain ⟨hnn, heq, hfin⟩ := poincare_wedge_cut_coherent_arakiRelativeEntropy m hm g (f₂ - f₁)
  exact ⟨hnn, hred, hred.trans heq, by rwa [hred]⟩

theorem two_coherent_poincare_null_shifted_wedge_arakiRelativeEntropy (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (s : ℝ) (f₁ f₂ : SchwartzSpace4) :
    let ts : PoincareCover := (![s, s, 0, 0], 1)
    let gs : PoincareCover := g * ts
    0 ≤ cutWedgeModularEnergy m hm ![s, s, 0, 0] (poincareActTestFn g⁻¹ (f₂ - f₁)) ∧
    arakiRelativeEntropy (twoCoherentPoincareWedgeData m hm gs f₁ f₂) =
      ENNReal.ofReal
        (cutWedgeModularEnergy m hm ![s, s, 0, 0] (poincareActTestFn g⁻¹ (f₂ - f₁))) ∧
    arakiRelativeEntropy (twoCoherentPoincareWedgeData m hm gs f₁ f₂) < ⊤ ∧
    twoCoherentWedgeArakiEntropy m hm f₁ f₂ g s =
      CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm (f₂ - f₁) g s := by
  intro ts gs
  have hred := (two_coherent_poincare_wedge_arakiRelativeEntropy m hm gs f₁ f₂).2.1
  obtain ⟨hnn, heq, hfin⟩ :=
    poincare_null_shifted_wedge_cut_arakiRelativeEntropy m hm g s (f₂ - f₁)
  refine ⟨hnn, hred.trans heq, by rwa [hred], ?_⟩
  unfold twoCoherentWedgeArakiEntropy CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy
  dsimp only
  rw [hred]

theorem two_coherent_wedge_arakiRelativeEntropy_symm (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (g : PoincareCover) (s : ℝ) (f₁ f₂ : SchwartzSpace4) :
    arakiRelativeEntropy (twoCoherentWedgeData m hm v f₁ f₂) =
      arakiRelativeEntropy (twoCoherentWedgeData m hm v f₂ f₁) ∧
    arakiRelativeEntropy (twoCoherentPoincareWedgeData m hm g f₁ f₂) =
      arakiRelativeEntropy (twoCoherentPoincareWedgeData m hm g f₂ f₁) ∧
    twoCoherentWedgeArakiEntropy m hm f₁ f₂ g s =
      twoCoherentWedgeArakiEntropy m hm f₂ f₁ g s := by
  have hsub : (f₁ - f₂ : SchwartzSpace4) = -(f₂ - f₁) := (neg_sub f₂ f₁).symm
  have hpoinc_neg (h : PoincareCover) :
      poincareActTestFn h⁻¹ (f₁ - f₂) = -(poincareActTestFn h⁻¹ (f₂ - f₁)) := by
    rw [hsub]
    ext x
    change poincareActTestFn h⁻¹ (-(f₂ - f₁)) x = -(poincareActTestFn h⁻¹ (f₂ - f₁) x)
    rw [poincareActTestFn_eq_inverse, poincareActTestFn_eq_inverse]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [(two_coherent_wedge_arakiRelativeEntropy m hm v f₁ f₂).2.2.1,
      (two_coherent_wedge_arakiRelativeEntropy m hm v f₂ f₁).2.2.1, hsub,
      cutWedgeModularEnergy_neg]
  · rw [(two_coherent_poincare_wedge_arakiRelativeEntropy m hm g f₁ f₂).2.2.1,
      (two_coherent_poincare_wedge_arakiRelativeEntropy m hm g f₂ f₁).2.2.1,
      hpoinc_neg g, cutWedgeModularEnergy_neg]
  · let ts : PoincareCover := (![s, s, 0, 0], 1)
    unfold twoCoherentWedgeArakiEntropy
    dsimp only
    rw [(two_coherent_poincare_wedge_arakiRelativeEntropy m hm (g * ts) f₁ f₂).2.2.1,
      (two_coherent_poincare_wedge_arakiRelativeEntropy m hm (g * ts) f₂ f₁).2.2.1,
      hpoinc_neg (g * ts), cutWedgeModularEnergy_neg]

theorem two_coherent_wedge_arakiRelativeEntropy_self_and_vacuum_controls (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (g : PoincareCover) (s : ℝ) (f : SchwartzSpace4) :
    arakiRelativeEntropy (twoCoherentWedgeData m hm v f f) = 0 ∧
    arakiRelativeEntropy (twoCoherentPoincareWedgeData m hm g f f) = 0 ∧
    twoCoherentWedgeArakiEntropy m hm f f g s = 0 ∧
    arakiRelativeEntropy (twoCoherentWedgeData m hm v 0 f) =
      arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v f) ∧
    arakiRelativeEntropy (twoCoherentWedgeData m hm v f 0) =
      arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v f) ∧
    arakiRelativeEntropy (twoCoherentPoincareWedgeData m hm g 0 f) =
      arakiRelativeEntropy (poincareWedgeCutRelativeData m hm g f) ∧
    twoCoherentWedgeArakiEntropy m hm 0 f g s =
      CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g s ∧
    twoCoherentWedgeArakiEntropy m hm f 0 g s =
      CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g s := by
  have hpoinc0 (h : PoincareCover) : poincareActTestFn h⁻¹ (0 : SchwartzSpace4) = 0 := by
    ext x
    rw [poincareActTestFn_eq_inverse]
    rfl
  have hself1 : arakiRelativeEntropy (twoCoherentWedgeData m hm v f f) = 0 := by
    rw [(two_coherent_wedge_arakiRelativeEntropy m hm v f f).2.2.1, sub_self,
      cutWedgeModularEnergy_zero, ENNReal.ofReal_zero]
  have hself2 : arakiRelativeEntropy (twoCoherentPoincareWedgeData m hm g f f) = 0 := by
    rw [(two_coherent_poincare_wedge_arakiRelativeEntropy m hm g f f).2.2.1, sub_self,
      hpoinc0 g, cutWedgeModularEnergy_zero, ENNReal.ofReal_zero]
  have hself3 : twoCoherentWedgeArakiEntropy m hm f f g s = 0 := by
    unfold twoCoherentWedgeArakiEntropy
    dsimp only
    let ts : PoincareCover := (![s, s, 0, 0], 1)
    rw [(two_coherent_poincare_wedge_arakiRelativeEntropy m hm (g * ts) f f).2.2.1, sub_self,
      hpoinc0 (g * ts), cutWedgeModularEnergy_zero, ENNReal.ofReal_zero, ENNReal.toReal_zero]
  have h0f : arakiRelativeEntropy (twoCoherentWedgeData m hm v 0 f) =
      arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v f) := by
    simpa only [sub_zero] using (two_coherent_wedge_arakiRelativeEntropy m hm v 0 f).2.1
  have hf0 : arakiRelativeEntropy (twoCoherentWedgeData m hm v f 0) =
      arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v f) :=
    ((two_coherent_wedge_arakiRelativeEntropy_symm m hm v g s 0 f).1.symm).trans h0f
  have hg0f : arakiRelativeEntropy (twoCoherentPoincareWedgeData m hm g 0 f) =
      arakiRelativeEntropy (poincareWedgeCutRelativeData m hm g f) := by
    simpa only [sub_zero] using (two_coherent_poincare_wedge_arakiRelativeEntropy m hm g 0 f).2.1
  have hw0f : twoCoherentWedgeArakiEntropy m hm 0 f g s =
      CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g s := by
    simpa only [sub_zero] using
      (two_coherent_poincare_null_shifted_wedge_arakiRelativeEntropy m hm g s 0 f).2.2.2
  have hwf0 : twoCoherentWedgeArakiEntropy m hm f 0 g s =
      CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g s :=
    ((two_coherent_wedge_arakiRelativeEntropy_symm m hm v g s 0 f).2.2.symm).trans hw0f
  exact ⟨hself1, hself2, hself3, h0f, hf0, hg0f, hw0f, hwf0⟩

theorem two_coherent_wedge_diff_supp_left_eq_zero (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f₁ f₂ : SchwartzSpace4)
    (hdiffL : Function.support ((f₂ - f₁ : SchwartzSpace4) : Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' shiftedLeftRindlerWedge v) :
    arakiRelativeEntropy (twoCoherentWedgeData m hm v f₁ f₂) = 0 ∧
    cutWedgeModularEnergy m hm v (f₂ - f₁) = 0 := by
  obtain ⟨hS0, hE0⟩ := cut_wedge_supp_left_eq_zero m hm v (f₂ - f₁) hdiffL
  exact ⟨(two_coherent_wedge_arakiRelativeEntropy m hm v f₁ f₂).2.1.trans hS0, hE0⟩

theorem two_coherent_wedge_supp_right_recovers_pair (m : ℝ) (hm : 0 < m)
    (f₁ f₂ : SchwartzSpace4)
    (hf₁ : Function.support (f₁ : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge)
    (hf₂ : Function.support (f₂ : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge) :
    arakiRelativeEntropy (twoCoherentWedgeData m hm 0 f₁ f₂) =
      arakiRelativeEntropy (wedgeWeylPairRelativeData m hm f₂ f₁ hf₂ hf₁) ∧
    cutWedgeModularEnergy m hm 0 (f₂ - f₁) =
      wedgeCoherentModularEnergy m hm (f₂ - f₁) := by
  have hM : (twoCoherentWedgeData m hm 0 f₁ f₂).M =
      (wedgeWeylPairRelativeData m hm f₂ f₁ hf₂ hf₁).M := by
    change shiftedWedgeVN m hm 0 = wedgeVN m hm
    unfold shiftedWedgeVN wedgeVN
    rw [shiftedRindlerWedge_zero]
  have hsame : arakiRelativeEntropy (twoCoherentWedgeData m hm 0 f₁ f₂) =
      arakiRelativeEntropy (wedgeWeylPairRelativeData m hm f₂ f₁ hf₂ hf₁) :=
    arakiRelativeEntropy_eq_of_same_data hM rfl rfl
  have hsubR : Function.support ((f₂ - f₁ : SchwartzSpace4) : Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' shiftedRindlerWedge 0 := by
    rw [shiftedRindlerWedge_zero]
    intro x hx
    rw [Function.mem_support] at hx
    change f₂ x - f₁ x ≠ 0 at hx
    by_cases h2 : f₂ x ≠ 0
    · exact hf₂ h2
    · push Not at h2
      exact hf₁ fun h1 => hx (by simp [h1, h2])
  have hrec := (cut_wedge_supp_right_recovers_shifted_coherent m hm 0 (f₂ - f₁) hsubR).2.1
  have hflux0 : wedgeShiftEnergyFlux m hm 0 (f₂ - f₁) = 0 := by
    unfold wedgeShiftEnergyFlux; simp
  rw [hflux0, sub_zero] at hrec
  exact ⟨hsame, hrec⟩

theorem two_coherent_wedgeArakiEntropy_hasDerivAt_second
    {m : ℝ} (hm : 0 < m) (f₁ f₂ : SchwartzSpace4) (g : PoincareCover) (s : ℝ) :
    Antitone (twoCoherentWedgeArakiEntropy m hm f₁ f₂ g) ∧
    DifferentiableAt ℝ (twoCoherentWedgeArakiEntropy m hm f₁ f₂ g) s ∧
    deriv (twoCoherentWedgeArakiEntropy m hm f₁ f₂ g) s ≤ 0 ∧
    HasDerivAt (deriv (twoCoherentWedgeArakiEntropy m hm f₁ f₂ g))
      (2 * Real.pi * ∫ y : Fin 2 → ℝ,
        quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm (f₂ - f₁)
            (LinearizedAreaIdentity.poincareEdgeParam g s y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) s ∧
    deriv (deriv (twoCoherentWedgeArakiEntropy m hm f₁ f₂ g)) s =
      2 * Real.pi * ∫ y : Fin 2 → ℝ,
        quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm (f₂ - f₁)
            (LinearizedAreaIdentity.poincareEdgeParam g s y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g) ∧
    0 ≤ deriv (deriv (twoCoherentWedgeArakiEntropy m hm f₁ f₂ g)) s := by
  have hfun : twoCoherentWedgeArakiEntropy m hm f₁ f₂ g =
      CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm (f₂ - f₁) g :=
    funext fun τ =>
      (two_coherent_poincare_null_shifted_wedge_arakiRelativeEntropy m hm g τ f₁ f₂).2.2.2
  rw [hfun]
  exact ⟨CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy_antitone hm (f₂ - f₁) g,
    CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy_hasDerivAt_second hm (f₂ - f₁) g s⟩

end TwoCoherentWedgeEntropy

section AreaBalanceAndVacuumAnchoringObstruction

private theorem admissible_of_existence_aux
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedEinsteinExistence.AdmissiblePerturbation h) :
    LinearizedAreaIdentity.AdmissiblePerturbation h :=
  ⟨hh.smooth, hh.symm, hh.plane_deriv_decay, hh.ricci_null_hyperplane_integrable⟩

private theorem linRiemann_add_aux {h₁ h₂ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh₁ : Smooth Set.univ h₁) (hh₂ : Smooth Set.univ h₂) (a b c d : Fin 4) (x : Fin 4 → ℝ) :
    linRiemann (fun y => h₁ y + h₂ y) a b c d x =
      linRiemann h₁ a b c d x + linRiemann h₂ a b c d x := by
  rw [linRiemann_formula isOpen_univ (hh₁.add hh₂) (mem_univ x),
    linRiemann_formula isOpen_univ hh₁ (mem_univ x),
    linRiemann_formula isOpen_univ hh₂ (mem_univ x)]
  have hpd2 : ∀ u v i j : Fin 4,
      pd u (pd v (fun y => (h₁ y + h₂ y) i j)) x =
        pd u (pd v (fun y => h₁ y i j)) x + pd u (pd v (fun y => h₂ y i j)) x := by
    intro u v i j
    have h1 : pd v (fun y => (h₁ y + h₂ y) i j) =
        fun y => pd v (fun z => h₁ z i j) y + pd v (fun z => h₂ z i j) y := by
      ext y
      exact pd_add (hh₁.apply_differentiableAt isOpen_univ (mem_univ y) i j)
        (hh₂.apply_differentiableAt isOpen_univ (mem_univ y) i j) v
    rw [h1, pd_add
      (differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ (hh₁ i j) v) (mem_univ x))
      (differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ (hh₂ i j) v) (mem_univ x))]
  simp only [hpd2]
  ring

private theorem linRiemann_smul_aux (r : ℝ) {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (a b c d : Fin 4) (x : Fin 4 → ℝ) :
    linRiemann (fun y => r • h y) a b c d x = r * linRiemann h a b c d x := by
  have hr : Smooth Set.univ (fun y => r • h y) := fun i j => contDiffOn_const.mul (hh i j)
  rw [linRiemann_formula isOpen_univ hr (mem_univ x),
    linRiemann_formula isOpen_univ hh (mem_univ x)]
  have hpd2 : ∀ u v i j : Fin 4,
      pd u (pd v (fun y => (r • h y) i j)) x = r * pd u (pd v (fun y => h y i j)) x := by
    intro u v i j
    have h1 : pd v (fun y => (r • h y) i j) = fun y => r * pd v (fun z => h z i j) y := by
      ext y
      exact pd_const_mul r (hh.apply_differentiableAt isOpen_univ (mem_univ y) i j) v
    rw [h1, pd_const_mul r
      (differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ (hh i j) v) (mem_univ x))]
  simp only [hpd2]
  ring

private theorem linRicci_add_aux {h₁ h₂ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh₁ : Smooth Set.univ h₁) (hh₂ : Smooth Set.univ h₂) (b d : Fin 4) (x : Fin 4 → ℝ) :
    linRicci (fun y => h₁ y + h₂ y) b d x = linRicci h₁ b d x + linRicci h₂ b d x := by
  unfold linRicci
  simp only [linRiemann_add_aux hh₁ hh₂, Finset.sum_add_distrib]

private theorem linRicci_smul_aux (r : ℝ) {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (b d : Fin 4) (x : Fin 4 → ℝ) :
    linRicci (fun y => r • h y) b d x = r * linRicci h b d x := by
  unfold linRicci
  simp only [linRiemann_smul_aux r hh, Finset.mul_sum]

private theorem linEinstein_zero_aux (b d : Fin 4) (x : Fin 4 → ℝ) :
    linEinstein (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) b d x = 0 := by
  have hz : (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) =
      fun y => (0 : ℝ) • (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) y := by
    ext y a b'; simp
  have hzero : Smooth Set.univ (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) :=
    fun _ _ => contDiffOn_const
  unfold linEinstein linScalarCurvature
  have hric : ∀ i j,
      linRicci (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) i j x = 0 := fun i j => by
    conv_lhs => rw [hz]
    rw [linRicci_smul_aux 0 hzero, zero_mul]
  simp [hric]

private theorem admissible_zero_aux :
    LinearizedAreaIdentity.AdmissiblePerturbation
      (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) := by
  refine ⟨fun _ _ => contDiffOn_const, fun _ => Matrix.transpose_zero, fun _ _ => ⟨0, ?_⟩, ?_⟩
  · intro y a b c d
    have h0 : pd d (fun _ : Fin 4 → ℝ => (0 : ℝ)) = fun _ => 0 := funext fun _ => pd_const 0 d
    change |pd c (fun _ => (0 : ℝ)) _| ≤ _ ∧ |pd c (pd d (fun _ => (0 : ℝ))) _| ≤ _
    rw [h0, pd_const, abs_zero, zero_div, zero_div]
    exact ⟨le_rfl, le_rfl⟩
  · intro g
    have h0 : (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (LinearizedAreaIdentity.linRicciMatrix 0
            (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) = fun _ => 0 := by
      funext z
      have hrm : LinearizedAreaIdentity.linRicciMatrix 0
          (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2) = 0 := by
        ext a b
        have hz : (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) =
            fun y => (0 : ℝ) • (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) y := by
          ext y i j; simp
        have hzero : Smooth Set.univ (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) :=
          fun _ _ => contDiffOn_const
        change linRicci (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) a b _ = 0
        rw [hz, linRicci_smul_aux 0 hzero, zero_mul]
      rw [hrm]
      simp [quad]
    rw [h0]
    exact integrable_zero _ _ _

private theorem admissible_add_aux {h₁ h₂ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh₁ : LinearizedAreaIdentity.AdmissiblePerturbation h₁)
    (hh₂ : LinearizedAreaIdentity.AdmissiblePerturbation h₂) :
    LinearizedAreaIdentity.AdmissiblePerturbation (fun x => h₁ x + h₂ x) := by
  refine ⟨hh₁.smooth.add hh₂.smooth, fun x => by simp [Matrix.transpose_add, hh₁.symm, hh₂.symm],
    fun g s => ?_, fun g => ?_⟩
  · obtain ⟨C₁, hC₁⟩ := hh₁.plane_deriv_decay g s
    obtain ⟨C₂, hC₂⟩ := hh₂.plane_deriv_decay g s
    refine ⟨C₁ + C₂, fun y a b c d => ?_⟩
    have hpd1 : pd c (fun z => (h₁ z + h₂ z) a b) (LinearizedAreaIdentity.poincareEdgeParam g s y) =
        pd c (fun z => h₁ z a b) (LinearizedAreaIdentity.poincareEdgeParam g s y) +
          pd c (fun z => h₂ z a b) (LinearizedAreaIdentity.poincareEdgeParam g s y) :=
      pd_add (hh₁.smooth.apply_differentiableAt isOpen_univ (mem_univ _) a b)
        (hh₂.smooth.apply_differentiableAt isOpen_univ (mem_univ _) a b) c
    have hpd2 : pd c (pd d (fun z => (h₁ z + h₂ z) a b))
          (LinearizedAreaIdentity.poincareEdgeParam g s y) =
        pd c (pd d (fun z => h₁ z a b)) (LinearizedAreaIdentity.poincareEdgeParam g s y) +
          pd c (pd d (fun z => h₂ z a b)) (LinearizedAreaIdentity.poincareEdgeParam g s y) := by
      have h1 : pd d (fun z => (h₁ z + h₂ z) a b) =
          fun z => pd d (fun w => h₁ w a b) z + pd d (fun w => h₂ w a b) z := by
        ext z
        exact pd_add (hh₁.smooth.apply_differentiableAt isOpen_univ (mem_univ z) a b)
          (hh₂.smooth.apply_differentiableAt isOpen_univ (mem_univ z) a b) d
      rw [h1, pd_add
        (differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ (hh₁.smooth a b) d)
          (mem_univ _))
        (differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ (hh₂.smooth a b) d)
          (mem_univ _))]
    constructor
    · rw [hpd1, add_div]
      exact (abs_add_le _ _).trans (add_le_add (hC₁ y a b c d).1 (hC₂ y a b c d).1)
    · rw [hpd2, add_div]
      exact (abs_add_le _ _).trans (add_le_add (hC₁ y a b c d).2 (hC₂ y a b c d).2)
  · have hfun : (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (LinearizedAreaIdentity.linRicciMatrix (fun w => h₁ w + h₂ w)
            (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) =
        fun z =>
          quad (LinearizedAreaIdentity.linRicciMatrix h₁
              (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
            (LinearizedAreaIdentity.poincareNullDir g)
            (LinearizedAreaIdentity.poincareNullDir g) +
          quad (LinearizedAreaIdentity.linRicciMatrix h₂
              (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
            (LinearizedAreaIdentity.poincareNullDir g)
            (LinearizedAreaIdentity.poincareNullDir g) := by
      funext z
      have hmat : LinearizedAreaIdentity.linRicciMatrix (fun w => h₁ w + h₂ w)
            (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2) =
          LinearizedAreaIdentity.linRicciMatrix h₁
            (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2) +
          LinearizedAreaIdentity.linRicciMatrix h₂
            (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2) := by
        ext a b; exact linRicci_add_aux hh₁.smooth hh₂.smooth a b _
      rw [hmat]; simp [quad, Matrix.add_mulVec, dotProduct_add]
    rw [hfun]
    exact (hh₁.ricci_null_hyperplane_integrable g).add (hh₂.ricci_null_hyperplane_integrable g)

private theorem admissible_smul_aux (r : ℝ) {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedAreaIdentity.AdmissiblePerturbation h) :
    LinearizedAreaIdentity.AdmissiblePerturbation (fun x => r • h x) := by
  refine ⟨fun a b => contDiffOn_const.mul (hh.smooth a b),
    fun x => by simp [Matrix.transpose_smul, hh.symm], fun g s => ?_, fun g => ?_⟩
  · obtain ⟨C, hC⟩ := hh.plane_deriv_decay g s
    refine ⟨|r| * C, fun y a b c d => ?_⟩
    have hpd1 : pd c (fun z => (r • h z) a b) (LinearizedAreaIdentity.poincareEdgeParam g s y) =
        r * pd c (fun z => h z a b) (LinearizedAreaIdentity.poincareEdgeParam g s y) :=
      pd_const_mul r (hh.smooth.apply_differentiableAt isOpen_univ (mem_univ _) a b) c
    have hpd2 : pd c (pd d (fun z => (r • h z) a b))
          (LinearizedAreaIdentity.poincareEdgeParam g s y) =
        r * pd c (pd d (fun z => h z a b)) (LinearizedAreaIdentity.poincareEdgeParam g s y) := by
      have h1 : pd d (fun z => (r • h z) a b) = fun z => r * pd d (fun w => h w a b) z := by
        ext z
        exact pd_const_mul r (hh.smooth.apply_differentiableAt isOpen_univ (mem_univ z) a b) d
      rw [h1, pd_const_mul r
        (differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ (hh.smooth a b) d)
          (mem_univ _))]
    constructor
    · rw [hpd1, abs_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hC y a b c d).1 (abs_nonneg r)
    · rw [hpd2, abs_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hC y a b c d).2 (abs_nonneg r)
  · have hfun : (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (LinearizedAreaIdentity.linRicciMatrix (fun w => r • h w)
            (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) =
        fun z => r *
          quad (LinearizedAreaIdentity.linRicciMatrix h
              (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
            (LinearizedAreaIdentity.poincareNullDir g)
            (LinearizedAreaIdentity.poincareNullDir g) := by
      funext z
      have hmat : LinearizedAreaIdentity.linRicciMatrix (fun w => r • h w)
            (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2) =
          r • LinearizedAreaIdentity.linRicciMatrix h
            (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2) := by
        ext a b; exact linRicci_smul_aux r hh.smooth a b _
      rw [hmat]; simp [quad, Matrix.smul_mulVec, dotProduct_smul]
    rw [hfun]
    exact (hh.ricci_null_hyperplane_integrable g).const_mul r

private theorem admissible_sub_aux {h₁ h₂ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh₁ : LinearizedAreaIdentity.AdmissiblePerturbation h₁)
    (hh₂ : LinearizedAreaIdentity.AdmissiblePerturbation h₂) :
    LinearizedAreaIdentity.AdmissiblePerturbation (fun x => h₁ x - h₂ x) := by
  have heq : (fun x => h₁ x - h₂ x) = fun x => h₁ x + (-1 : ℝ) • h₂ x := by
    ext x a b; simp [sub_eq_add_neg]
  rw [heq]
  exact admissible_add_aux hh₁ (admissible_smul_aux (-1) hh₂)

private theorem linRicci_plane_integrable_aux
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedAreaIdentity.AdmissiblePerturbation h) (g : PoincareCover) (s : ℝ) :
    Integrable (fun y : Fin 2 → ℝ =>
      quad (LinearizedAreaIdentity.linRicciMatrix h
          (LinearizedAreaIdentity.poincareEdgeParam g s y))
        (LinearizedAreaIdentity.poincareNullDir g)
        (LinearizedAreaIdentity.poincareNullDir g)) := by
  obtain ⟨C, hC⟩ := hh.plane_deriv_decay g s
  let C₁ : ℝ := max C 0
  let k := LinearizedAreaIdentity.poincareNullDir g
  have haff : Continuous (fun y : Fin 2 → ℝ => LinearizedAreaIdentity.poincareEdgeParam g s y) := by
    have hstd : Continuous (fun y : Fin 2 → ℝ => LinearizedAreaIdentity.stdEdgeParam s y) :=
      continuous_pi fun i => by
        fin_cases i
        · exact continuous_const
        · exact continuous_const
        · exact continuous_apply 0
        · exact continuous_apply 1
    exact ((sl2c_to_lorentz g.2).val.mulVecLin.toContinuousLinearMap.continuous.comp hstd).add
      continuous_const
  have hric_cont : Continuous (LinearizedAreaIdentity.linRicciMatrix h) :=
    continuous_pi fun b => continuous_pi fun d =>
      continuousOn_univ.mp
        (PlanesToLinearizedEinstein.smooth_linRicciMatrix isOpen_univ hh.smooth b d).continuousOn
  have hcont : Continuous (fun y : Fin 2 → ℝ =>
      quad (LinearizedAreaIdentity.linRicciMatrix h
          (LinearizedAreaIdentity.poincareEdgeParam g s y)) k k) := by
    have heq : (fun y : Fin 2 → ℝ =>
        quad (LinearizedAreaIdentity.linRicciMatrix h
            (LinearizedAreaIdentity.poincareEdgeParam g s y)) k k) =
        fun y => ∑ a : Fin 4, ∑ b : Fin 4,
          k a * (LinearizedAreaIdentity.linRicciMatrix h
            (LinearizedAreaIdentity.poincareEdgeParam g s y) a b * k b) := by
      funext y; simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [heq]
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
    exact continuous_const.mul
      (((continuous_apply b).comp ((continuous_apply a).comp (hric_cont.comp haff))).mul
        continuous_const)
  have hcube : Integrable (fun y : Fin 2 → ℝ => 1 / (1 + ‖y‖) ^ 3) := by
    have h0 := integrable_one_add_norm (E := Fin 2 → ℝ) (μ := volume) (r := 3)
      (by simp; norm_num)
    refine h0.congr (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    have hpos : 0 < 1 + ‖y‖ := by positivity
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le,
      Real.rpow_natCast, one_div]
  refine (hcube.const_mul (128 * ‖k‖ ^ 2 * C₁)).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  let x := LinearizedAreaIdentity.poincareEdgeParam g s y
  have hpos : 0 < (1 + ‖y‖) ^ 3 := by positivity
  have hpd2 : ∀ a b c d : Fin 4, |pd c (pd d (fun z => h z a b)) x| ≤ C₁ / (1 + ‖y‖) ^ 3 :=
    fun a b c d => (hC y a b c d).2.trans (div_le_div_of_nonneg_right (le_max_left C 0) hpos.le)
  have hmink (a : Fin 4) : |minkowskiMat (d := 4) a a| = 1 := by
    fin_cases a <;> simp [minkowskiMat, minkowskiDiag]
  have hric_bd : ∀ b d : Fin 4, |linRicci h b d x| ≤ 8 * (C₁ / (1 + ‖y‖) ^ 3) := fun b d => by
    unfold linRicci
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a : Fin 4, |linRiemann h a b a d x|
        ≤ ∑ _a : Fin 4, 2 * (C₁ / (1 + ‖y‖) ^ 3) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [linRiemann_formula isOpen_univ hh.smooth (mem_univ x) a b a d,
            abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hmink a, mul_one]
          have t1 := abs_add_le
            (pd a (pd b (fun z => h z d a)) x - pd a (pd a (fun z => h z d b)) x -
              pd d (pd b (fun z => h z a a)) x)
            (pd d (pd a (fun z => h z a b)) x)
          have t2 := abs_sub
            (pd a (pd b (fun z => h z d a)) x - pd a (pd a (fun z => h z d b)) x)
            (pd d (pd b (fun z => h z a a)) x)
          have t3 := abs_sub
            (pd a (pd b (fun z => h z d a)) x) (pd a (pd a (fun z => h z d b)) x)
          have b1 := hpd2 d a a b; have b2 := hpd2 d b a a
          have b3 := hpd2 a a d b; have b4 := hpd2 a b d a
          linarith
      _ = 8 * (C₁ / (1 + ‖y‖) ^ 3) := by simp; ring
  have hk_bd (a : Fin 4) : |k a| ≤ ‖k‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm k a
  rw [Real.norm_eq_abs]
  have hq_exp : quad (LinearizedAreaIdentity.linRicciMatrix h x) k k =
      ∑ a : Fin 4, ∑ b : Fin 4, k a * (linRicci h a b x * k b) := by
    simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum,
      LinearizedAreaIdentity.linRicciMatrix, Matrix.of_apply]
  rw [hq_exp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a : Fin 4, |∑ b : Fin 4, k a * (linRicci h a b x * k b)|
      ≤ ∑ a : Fin 4, ∑ b : Fin 4, |k a * (linRicci h a b x * k b)| :=
        Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin 4, ∑ _b : Fin 4, ‖k‖ * (8 * (C₁ / (1 + ‖y‖) ^ 3) * ‖k‖) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul (hk_bd a)
          (mul_le_mul (hric_bd a b) (hk_bd b) (abs_nonneg _) (by positivity))
          (by positivity) (norm_nonneg k)
    _ = 128 * ‖k‖ ^ 2 * C₁ * (1 / (1 + ‖y‖) ^ 3) := by simp; ring

private theorem areaAccel_add_aux {h₁ h₂ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh₁ : LinearizedAreaIdentity.AdmissiblePerturbation h₁)
    (hh₂ : LinearizedAreaIdentity.AdmissiblePerturbation h₂)
    (g : PoincareCover) (s : ℝ) :
    LinearizedAreaIdentity.areaAccel (fun x => h₁ x + h₂ x) g s =
      LinearizedAreaIdentity.areaAccel h₁ g s + LinearizedAreaIdentity.areaAccel h₂ g s := by
  have hsum := admissible_add_aux hh₁ hh₂
  have h1 := LinearizedAreaIdentity.integral_linRicci_poincare_eq_neg_areaAccel hh₁ g s
  have h2 := LinearizedAreaIdentity.integral_linRicci_poincare_eq_neg_areaAccel hh₂ g s
  have h3 := LinearizedAreaIdentity.integral_linRicci_poincare_eq_neg_areaAccel hsum g s
  have hpt : (fun y : Fin 2 → ℝ =>
      quad (LinearizedAreaIdentity.linRicciMatrix (fun x => h₁ x + h₂ x)
          (LinearizedAreaIdentity.poincareEdgeParam g s y))
        (LinearizedAreaIdentity.poincareNullDir g)
        (LinearizedAreaIdentity.poincareNullDir g)) =
      fun y =>
        quad (LinearizedAreaIdentity.linRicciMatrix h₁
            (LinearizedAreaIdentity.poincareEdgeParam g s y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g) +
        quad (LinearizedAreaIdentity.linRicciMatrix h₂
            (LinearizedAreaIdentity.poincareEdgeParam g s y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g) := by
    funext y
    have hmat : LinearizedAreaIdentity.linRicciMatrix (fun x => h₁ x + h₂ x)
          (LinearizedAreaIdentity.poincareEdgeParam g s y) =
        LinearizedAreaIdentity.linRicciMatrix h₁
          (LinearizedAreaIdentity.poincareEdgeParam g s y) +
        LinearizedAreaIdentity.linRicciMatrix h₂
          (LinearizedAreaIdentity.poincareEdgeParam g s y) := by
      ext a b; exact linRicci_add_aux hh₁.smooth hh₂.smooth a b _
    rw [hmat]; simp [quad, Matrix.add_mulVec, dotProduct_add]
  rw [hpt, integral_add (linRicci_plane_integrable_aux hh₁ g s)
    (linRicci_plane_integrable_aux hh₂ g s), h1, h2] at h3
  linarith

private theorem areaAccel_sub_aux {h₁ h₂ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh₁ : LinearizedAreaIdentity.AdmissiblePerturbation h₁)
    (hh₂ : LinearizedAreaIdentity.AdmissiblePerturbation h₂)
    (g : PoincareCover) (s : ℝ) :
    LinearizedAreaIdentity.areaAccel (fun x => h₁ x - h₂ x) g s =
      LinearizedAreaIdentity.areaAccel h₁ g s - LinearizedAreaIdentity.areaAccel h₂ g s := by
  have h1 : h₁ = fun x => (h₁ x - h₂ x) + h₂ x := by ext x a b; simp
  have hadd := areaAccel_add_aux (admissible_sub_aux hh₁ hh₂) hh₂ g s
  rw [← h1] at hadd
  linarith

private theorem areaAccel_zero_aux (g : PoincareCover) (s : ℝ) :
    LinearizedAreaIdentity.areaAccel
      (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) g s = 0 := by
  have h := LinearizedAreaIdentity.integral_linRicci_poincare_eq_neg_areaAccel
    admissible_zero_aux g s
  have hz : (fun y : Fin 2 → ℝ =>
      quad (LinearizedAreaIdentity.linRicciMatrix 0
          (LinearizedAreaIdentity.poincareEdgeParam g s y))
        (LinearizedAreaIdentity.poincareNullDir g)
        (LinearizedAreaIdentity.poincareNullDir g)) = fun _ => 0 := by
    funext y
    have hrm : LinearizedAreaIdentity.linRicciMatrix 0
        (LinearizedAreaIdentity.poincareEdgeParam g s y) = 0 := by
      ext a b
      have h0 : (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) =
          fun z => (0 : ℝ) • (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) z := by
        ext z i j; simp
      have hzero : Smooth Set.univ (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) :=
        fun _ _ => contDiffOn_const
      change linRicci (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) a b _ = 0
      rw [h0, linRicci_smul_aux 0 hzero, zero_mul]
    rw [hrm]; simp [quad]
  rw [hz, integral_zero] at h
  linarith

private theorem classicalWaveStressEnergy_existence_eq
    (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    LinearizedEinsteinExistence.classicalWaveStressEnergy m hm f =
      ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f := rfl

private theorem classicalWaveStressEnergy_cut_eq
    (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    CutWedgeRelativeEntropy.classicalWaveStressEnergy m hm f =
      ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f := rfl

private theorem spacetimePoint_cut_eq (t : ℝ) (x : Momentum) :
    CutWedgeRelativeEntropy.spacetimePoint t x =
      ClassicalWaveModularEnergy.spacetimePoint t x := rfl

private theorem quad_classicalWaveStressEnergy_eq_div_linRicci
    (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (g : PoincareCover) (x : MinkowskiSpace) :
    quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x)
        (LinearizedAreaIdentity.poincareNullDir g)
        (LinearizedAreaIdentity.poincareNullDir g) =
      (1 / (8 * Real.pi)) *
        quad (LinearizedAreaIdentity.linRicciMatrix
            (LinearizedEinsteinExistence.gravitySolution m hm 1 f) x)
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g) := by
  let h₀ := LinearizedEinsteinExistence.gravitySolution m hm 1 f
  let k := LinearizedAreaIdentity.poincareNullDir g
  have hnull : lorentzInner k k = 0 :=
    (PlanesToLinearizedEinstein.poincareEdgeParam_tangent_orthonormal g).1
  have hquad_η : quad (minkowskiMat (d := 4)) k k = 0 := by
    rw [PlanesToLinearizedEinstein.quad_minkowskiMat_eq_lorentzInner]
    exact hnull
  have hmat : LinearizedAreaIdentity.linEinsteinMatrix h₀ x =
      LinearizedAreaIdentity.linRicciMatrix h₀ x -
        (linScalarCurvature h₀ x / 2) • minkowskiMat (d := 4) := by
    ext a b
    simp [LinearizedAreaIdentity.linEinsteinMatrix, LinearizedAreaIdentity.linRicciMatrix,
      linEinstein]
  have hmat2 : LinearizedAreaIdentity.linEinsteinMatrix h₀ x =
      (8 * Real.pi) • ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x := by
    ext a b
    have h1 := LinearizedEinsteinExistence.gravitySolution_linearized_einstein m hm 1 f x a b
    rw [classicalWaveStressEnergy_existence_eq] at h1
    simpa only [LinearizedAreaIdentity.linEinsteinMatrix, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, mul_one] using h1
  have hq1 : quad (LinearizedAreaIdentity.linEinsteinMatrix h₀ x) k k =
      quad (LinearizedAreaIdentity.linRicciMatrix h₀ x) k k := by
    rw [hmat]
    simp only [quad, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
    rw [← quad, ← quad, hquad_η, mul_zero, sub_zero]
  have hq2 : quad (LinearizedAreaIdentity.linEinsteinMatrix h₀ x) k k =
      8 * Real.pi *
        quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x) k k := by
    rw [hmat2]
    simp only [quad, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hq_eq : quad (LinearizedAreaIdentity.linRicciMatrix h₀ x) k k =
      8 * Real.pi *
        quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x) k k := by
    linarith
  change quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x) k k =
    (1 / (8 * Real.pi)) * quad (LinearizedAreaIdentity.linRicciMatrix h₀ x) k k
  rw [hq_eq]
  field_simp [Real.pi_ne_zero]

private theorem classicalWaveStressEnergy_plane_integrable_aux
    (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (g : PoincareCover) (s : ℝ) :
    Integrable (fun y : Fin 2 → ℝ =>
      quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
          (LinearizedAreaIdentity.poincareEdgeParam g s y))
        (LinearizedAreaIdentity.poincareNullDir g)
        (LinearizedAreaIdentity.poincareNullDir g)) := by
  have hfun : (fun y : Fin 2 → ℝ =>
      quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
          (LinearizedAreaIdentity.poincareEdgeParam g s y))
        (LinearizedAreaIdentity.poincareNullDir g)
        (LinearizedAreaIdentity.poincareNullDir g)) =
      fun y => (1 / (8 * Real.pi)) *
        quad (LinearizedAreaIdentity.linRicciMatrix
            (LinearizedEinsteinExistence.gravitySolution m hm 1 f)
            (LinearizedAreaIdentity.poincareEdgeParam g s y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g) :=
    funext fun y => quad_classicalWaveStressEnergy_eq_div_linRicci m hm f g _
  rw [hfun]
  exact (linRicci_plane_integrable_aux
    (admissible_of_existence_aux (LinearizedEinsteinExistence.gravitySolution_admissible m hm 1 f))
    g s).const_mul (1 / (8 * Real.pi))

private theorem classicalWaveStressEnergy_null_hyperplane_integrable_aux
    (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (g : PoincareCover) :
    Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
      quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
          (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
        (LinearizedAreaIdentity.poincareNullDir g)
        (LinearizedAreaIdentity.poincareNullDir g)) := by
  have hfun : (fun z : ℝ × (Fin 2 → ℝ) =>
      quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
          (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
        (LinearizedAreaIdentity.poincareNullDir g)
        (LinearizedAreaIdentity.poincareNullDir g)) =
      fun z => (1 / (8 * Real.pi)) *
        quad (LinearizedAreaIdentity.linRicciMatrix
            (LinearizedEinsteinExistence.gravitySolution m hm 1 f)
            (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g) :=
    funext fun z => quad_classicalWaveStressEnergy_eq_div_linRicci m hm f g _
  rw [hfun]
  have hadm := LinearizedEinsteinExistence.gravitySolution_admissible m hm 1 f
  exact (hadm.ricci_null_hyperplane_integrable g).const_mul (1 / (8 * Real.pi))

private theorem tendsto_linEinstein_stdSeq
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedAreaIdentity.AdmissiblePerturbation h) :
    Tendsto
      (fun n : ℕ => linEinstein h 0 0 (PlanesToLinearizedEinstein.stdEdgeParam 0 ![(n : ℝ), 0]))
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hh.plane_deriv_decay 1 0
  have hpoinc1 : ∀ y : Fin 2 → ℝ,
      LinearizedAreaIdentity.poincareEdgeParam 1 0 y =
        PlanesToLinearizedEinstein.stdEdgeParam 0 y := fun y => by
    change lorentzAction (sl2c_to_lorentz 1) (LinearizedAreaIdentity.stdEdgeParam 0 y) + 0 =
      PlanesToLinearizedEinstein.stdEdgeParam 0 y
    simp [lorentzAction, map_one, RestrictedLorentzGroup.one_val,
      LinearizedAreaIdentity.stdEdgeParam, PlanesToLinearizedEinstein.stdEdgeParam]
  exact PlanesToLinearizedEinstein.tendsto_linEinstein_of_second_deriv_decay hh.smooth
    (C := C) fun y a b c d => by simpa only [hpoinc1 y] using (hC y a b c d).2

private theorem tendsto_classicalWaveStressEnergy_stdSeq
    (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    Tendsto (fun n : ℕ =>
      ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
        (PlanesToLinearizedEinstein.stdEdgeParam 0 ![(n : ℝ), 0]) 0 0) atTop (𝓝 0) := by
  have hlim := tendsto_linEinstein_stdSeq
    (admissible_of_existence_aux (LinearizedEinsteinExistence.gravitySolution_admissible m hm 1 f))
  have hfun : (fun n : ℕ =>
      ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
        (PlanesToLinearizedEinstein.stdEdgeParam 0 ![(n : ℝ), 0]) 0 0) =
      fun n : ℕ => (1 / (8 * Real.pi)) *
        linEinstein (LinearizedEinsteinExistence.gravitySolution m hm 1 f) 0 0
          (PlanesToLinearizedEinstein.stdEdgeParam 0 ![(n : ℝ), 0]) := by
    funext n
    have h1 := LinearizedEinsteinExistence.gravitySolution_linearized_einstein m hm 1 f
      (PlanesToLinearizedEinstein.stdEdgeParam 0 ![(n : ℝ), 0]) 0 0
    rw [classicalWaveStressEnergy_existence_eq] at h1
    rw [h1]
    field_simp [Real.pi_ne_zero]
  rw [hfun]
  simpa only [mul_zero] using hlim.const_mul (1 / (8 * Real.pi))

private theorem wedgeArakiEntropy_secondDeriv_smul
    {m : ℝ} (hm : 0 < m) (r : ℝ) (f : SchwartzSpace4) (g : PoincareCover) (s : ℝ) :
    deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm (r • f) g)) s =
      r ^ 2 * deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s := by
  rw [(CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy_hasDerivAt_second hm (r • f) g s).2.2.2.1,
    (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy_hasDerivAt_second hm f g s).2.2.2.1]
  have hpt : (fun y : Fin 2 → ℝ =>
      quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm (r • f)
          (LinearizedAreaIdentity.poincareEdgeParam g s y))
        (LinearizedAreaIdentity.poincareNullDir g)
        (LinearizedAreaIdentity.poincareNullDir g)) =
      fun y => r ^ 2 *
        quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
            (LinearizedAreaIdentity.poincareEdgeParam g s y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g) := by
    funext y
    rw [classicalWaveStressEnergy_smul]
    simp [quad, Matrix.smul_mulVec, dotProduct_smul]
  rw [hpt, integral_const_mul]
  ring

theorem two_coherent_entropy_areaAccel_iff_linearized_einstein_diff
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedAreaIdentity.AdmissiblePerturbation h)
    (f₁ f₂ : SchwartzSpace4) :
    (∀ (g : PoincareCover) (s : ℝ),
      deriv (deriv (twoCoherentWedgeArakiEntropy m hm f₁ f₂ g)) s +
        LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0) ↔
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x =
        8 * Real.pi * G *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm (f₂ - f₁) x a b) := by
  have hfun (g : PoincareCover) : twoCoherentWedgeArakiEntropy m hm f₁ f₂ g =
      CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm (f₂ - f₁) g :=
    funext fun τ =>
      (two_coherent_poincare_null_shifted_wedge_arakiRelativeEntropy m hm g τ f₁ f₂).2.2.2
  simp_rw [hfun]
  exact coherent_araki_entropy_areaAccel_secondDeriv_iff_linearized_einstein
    hm hG hh (f₂ - f₁)

theorem two_coherent_entropy_convergent_area_iff_linearized_einstein_diff
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : CoherentEntropyAreaEinsteinEquiv.ConvergentAreaPerturbation h)
    (f₁ f₂ : SchwartzSpace4) :
    (∀ (g : PoincareCover) (s : ℝ),
      let ts : PoincareCover := (![s, s, 0, 0], 1)
      arakiRelativeEntropy
          (twoCoherentPoincareWedgeData m hm (g * ts) f₁ f₂) < ⊤ ∧
      HasDerivAt (deriv (twoCoherentWedgeArakiEntropy m hm f₁ f₂ g))
        (-(deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g)) s /
          (4 * G))) s ∧
      HasDerivAt (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g))
        (LinearizedAreaIdentity.areaAccel h g s) s ∧
      deriv (deriv (twoCoherentWedgeArakiEntropy m hm f₁ f₂ g)) s +
        deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g)) s /
          (4 * G) = 0) ↔
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x =
        8 * Real.pi * G *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm (f₂ - f₁) x a b) := by
  have hfun (g : PoincareCover) : twoCoherentWedgeArakiEntropy m hm f₁ f₂ g =
      CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm (f₂ - f₁) g :=
    funext fun τ =>
      (two_coherent_poincare_null_shifted_wedge_arakiRelativeEntropy m hm g τ f₁ f₂).2.2.2
  have hred (g : PoincareCover) (s : ℝ) :
      let ts : PoincareCover := (![s, s, 0, 0], 1)
      arakiRelativeEntropy (twoCoherentPoincareWedgeData m hm (g * ts) f₁ f₂) =
        arakiRelativeEntropy (poincareWedgeCutRelativeData m hm (g * ts) (f₂ - f₁)) := by
    intro ts
    exact (two_coherent_poincare_wedge_arakiRelativeEntropy m hm (g * ts) f₁ f₂).2.1
  have hbase :=
    CoherentEntropyAreaEinsteinEquiv.coherent_araki_entropy_convergent_area_iff_linearized_einstein
      hm hG hh (f₂ - f₁)
  refine (forall₂_congr fun g s => ?_).trans hbase
  dsimp only
  rw [hfun g, hred g s]

private theorem stressEnergy_diff_regularity_aux
    (m : ℝ) (hm : 0 < m) (f₁ f₂ : SchwartzSpace4) :
    let ΔT : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := fun x =>
      ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f₂ x -
        ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f₁ x
    Smooth Set.univ ΔT ∧
    (∀ x, (ΔT x)ᵀ = ΔT x) ∧
    (∀ (x : MinkowskiSpace) (ν : Fin 4), PlanesToLinearizedEinstein.flatDiv ΔT ν x = 0) ∧
    (∀ g : PoincareCover, Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
      quad (ΔT (PlanesToLinearizedEinstein.poincareEdgeParam g z.1 z.2))
        (PlanesToLinearizedEinstein.poincareNullDir g)
        (PlanesToLinearizedEinstein.poincareNullDir g))) ∧
    (∀ g : PoincareCover, Integrable (fun y : Fin 2 → ℝ =>
      quad (ΔT (PlanesToLinearizedEinstein.poincareEdgeParam g 0 y))
        (PlanesToLinearizedEinstein.poincareNullDir g)
        (PlanesToLinearizedEinstein.poincareNullDir g))) ∧
    Tendsto (fun n : ℕ =>
      ΔT (PlanesToLinearizedEinstein.stdEdgeParam 0 ![(n : ℝ), 0]) 0 0) atTop (𝓝 0) := by
  let T₁ := ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f₁
  let T₂ := ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f₂
  let ΔT : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := fun x => T₂ x - T₁ x
  have hT₁_smooth : Smooth Set.univ T₁ :=
    ClassicalWaveModularEnergy.classicalWaveStressEnergy_smooth m hm f₁
  have hT₂_smooth : Smooth Set.univ T₂ :=
    ClassicalWaveModularEnergy.classicalWaveStressEnergy_smooth m hm f₂
  refine ⟨fun a b => (hT₂_smooth a b).sub (hT₁_smooth a b), fun x => ?_, fun x ν => ?_,
    fun g => ?_, fun g => ?_, ?_⟩
  · simp only [Matrix.transpose_sub]
    rw [ClassicalWaveModularEnergy.classicalWaveStressEnergy_symm,
      ClassicalWaveModularEnergy.classicalWaveStressEnergy_symm]
  · have h1 : PlanesToLinearizedEinstein.flatDiv T₁ ν x = 0 := by
      rw [PlanesToLinearizedEinstein.flatDiv_eq_minkowski_divergence
        isOpen_univ hT₁_smooth (mem_univ x) ν]
      exact ClassicalWaveModularEnergy.classicalWaveStressEnergy_conserved m hm f₁ x ν
    have h2 : PlanesToLinearizedEinstein.flatDiv T₂ ν x = 0 := by
      rw [PlanesToLinearizedEinstein.flatDiv_eq_minkowski_divergence
        isOpen_univ hT₂_smooth (mem_univ x) ν]
      exact ClassicalWaveModularEnergy.classicalWaveStressEnergy_conserved m hm f₂ x ν
    unfold PlanesToLinearizedEinstein.flatDiv at h1 h2 ⊢
    have hpd (μ : Fin 4) : pd μ (fun y => ΔT y μ ν) x =
        pd μ (fun y => T₂ y μ ν) x - pd μ (fun y => T₁ y μ ν) x :=
      pd_sub (hT₂_smooth.apply_differentiableAt isOpen_univ (mem_univ x) μ ν)
        (hT₁_smooth.apply_differentiableAt isOpen_univ (mem_univ x) μ ν) μ
    have hsplit : (∑ μ : Fin 4, minkowskiMat (d := 4) μ μ * pd μ (fun y => ΔT y μ ν) x) =
        (∑ μ : Fin 4, minkowskiMat (d := 4) μ μ * pd μ (fun y => T₂ y μ ν) x) -
        (∑ μ : Fin 4, minkowskiMat (d := 4) μ μ * pd μ (fun y => T₁ y μ ν) x) := by
      simp_rw [hpd, mul_sub, Finset.sum_sub_distrib]
    rw [hsplit, h2, h1, sub_self]
  · have hfun : (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (ΔT (PlanesToLinearizedEinstein.poincareEdgeParam g z.1 z.2))
          (PlanesToLinearizedEinstein.poincareNullDir g)
          (PlanesToLinearizedEinstein.poincareNullDir g)) =
        fun z =>
          quad (T₂ (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
            (LinearizedAreaIdentity.poincareNullDir g)
            (LinearizedAreaIdentity.poincareNullDir g) -
          quad (T₁ (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
            (LinearizedAreaIdentity.poincareNullDir g)
            (LinearizedAreaIdentity.poincareNullDir g) := by
      funext z; simp only [ΔT, quad, Matrix.sub_mulVec, dotProduct_sub]; rfl
    rw [hfun]
    exact (classicalWaveStressEnergy_null_hyperplane_integrable_aux m hm f₂ g).sub
      (classicalWaveStressEnergy_null_hyperplane_integrable_aux m hm f₁ g)
  · have hfun : (fun y : Fin 2 → ℝ =>
        quad (ΔT (PlanesToLinearizedEinstein.poincareEdgeParam g 0 y))
          (PlanesToLinearizedEinstein.poincareNullDir g)
          (PlanesToLinearizedEinstein.poincareNullDir g)) =
        fun y =>
          quad (T₂ (LinearizedAreaIdentity.poincareEdgeParam g 0 y))
            (LinearizedAreaIdentity.poincareNullDir g)
            (LinearizedAreaIdentity.poincareNullDir g) -
          quad (T₁ (LinearizedAreaIdentity.poincareEdgeParam g 0 y))
            (LinearizedAreaIdentity.poincareNullDir g)
            (LinearizedAreaIdentity.poincareNullDir g) := by
      funext y; simp only [ΔT, quad, Matrix.sub_mulVec, dotProduct_sub]; rfl
    rw [hfun]
    exact (classicalWaveStressEnergy_plane_integrable_aux m hm f₂ g 0).sub
      (classicalWaveStressEnergy_plane_integrable_aux m hm f₁ g 0)
  · have hsub :=
      (tendsto_classicalWaveStressEnergy_stdSeq m hm f₂).sub
        (tendsto_classicalWaveStressEnergy_stdSeq m hm f₁)
    rw [sub_self] at hsub
    exact hsub

theorem vacuum_anchored_entropy_diff_areaAccel_iff_linearized_einstein_diff
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedAreaIdentity.AdmissiblePerturbation h)
    (f₁ f₂ : SchwartzSpace4) :
    (∀ (g : PoincareCover) (s : ℝ),
      (deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₂ g)) s -
        deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₁ g)) s) +
        LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0) ↔
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x =
        8 * Real.pi * G *
          (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f₂ x a b -
            ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f₁ x a b)) := by
  let T₁ := ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f₁
  let T₂ := ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f₂
  let ΔT : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := fun x => T₂ x - T₁ x
  obtain ⟨hΔT_smooth, hΔT_symm, hΔT_cons, hΔT_hyp, hΔT_plane, hΔT_tend⟩ :=
    stressEnergy_diff_regularity_aux m hm f₁ f₂
  have hdecay : ∃ seq : ℕ → MinkowskiSpace,
      Tendsto (fun n => linEinstein h 0 0 (seq n)) atTop (𝓝 0) ∧
      Tendsto (fun n => ΔT (seq n) 0 0) atTop (𝓝 0) :=
    ⟨fun n => PlanesToLinearizedEinstein.stdEdgeParam 0 ![(n : ℝ), 0],
      tendsto_linEinstein_stdSeq hh, hΔT_tend⟩
  have hEq := PlanesToLinearizedEinstein.linearized_einstein_iff_poincare_edge_integral_eq
    hh.smooth hh.symm hΔT_smooth hΔT_symm hΔT_cons (8 * Real.pi * G)
    hh.ricci_null_hyperplane_integrable hΔT_hyp
    (fun g => linRicci_plane_integrable_aux hh g 0) hΔT_plane hdecay
  have h4G : (4 * G : ℝ) ≠ 0 := by positivity
  have hstep1 :
      (∀ (g : PoincareCover) (s : ℝ),
        (deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₂ g)) s -
          deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₁ g)) s) +
          LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0) ↔
      (∀ (g : PoincareCover) (s : ℝ),
        ∫ y : Fin 2 → ℝ,
          quad (PlanesToLinearizedEinstein.linRicciMatrix h
              (PlanesToLinearizedEinstein.poincareEdgeParam g s y))
            (PlanesToLinearizedEinstein.poincareNullDir g)
            (PlanesToLinearizedEinstein.poincareNullDir g) =
          (8 * Real.pi * G) *
            ∫ y : Fin 2 → ℝ,
              quad (ΔT (PlanesToLinearizedEinstein.poincareEdgeParam g s y))
                (PlanesToLinearizedEinstein.poincareNullDir g)
                (PlanesToLinearizedEinstein.poincareNullDir g)) := by
    refine forall₂_congr fun g s => ?_
    have hS₂ := (wedgeArakiEntropy_hasDerivAt_second hm f₂ g s).2.2.2.1
    have hS₁ := (wedgeArakiEntropy_hasDerivAt_second hm f₁ g s).2.2.2.1
    have hA := LinearizedAreaIdentity.integral_linRicci_poincare_eq_neg_areaAccel hh g s
    have hΔint :
        (∫ y : Fin 2 → ℝ,
          quad (ΔT (LinearizedAreaIdentity.poincareEdgeParam g s y))
            (LinearizedAreaIdentity.poincareNullDir g)
            (LinearizedAreaIdentity.poincareNullDir g)) =
        (∫ y : Fin 2 → ℝ,
          quad (T₂ (LinearizedAreaIdentity.poincareEdgeParam g s y))
            (LinearizedAreaIdentity.poincareNullDir g)
            (LinearizedAreaIdentity.poincareNullDir g)) -
        (∫ y : Fin 2 → ℝ,
          quad (T₁ (LinearizedAreaIdentity.poincareEdgeParam g s y))
            (LinearizedAreaIdentity.poincareNullDir g)
            (LinearizedAreaIdentity.poincareNullDir g)) := by
      have hfun : (fun y : Fin 2 → ℝ =>
          quad (ΔT (LinearizedAreaIdentity.poincareEdgeParam g s y))
            (LinearizedAreaIdentity.poincareNullDir g)
            (LinearizedAreaIdentity.poincareNullDir g)) =
          fun y =>
            quad (T₂ (LinearizedAreaIdentity.poincareEdgeParam g s y))
              (LinearizedAreaIdentity.poincareNullDir g)
              (LinearizedAreaIdentity.poincareNullDir g) -
            quad (T₁ (LinearizedAreaIdentity.poincareEdgeParam g s y))
              (LinearizedAreaIdentity.poincareNullDir g)
              (LinearizedAreaIdentity.poincareNullDir g) := by
        funext y; simp only [ΔT, quad, Matrix.sub_mulVec, dotProduct_sub]
      rw [hfun, integral_sub (classicalWaveStressEnergy_plane_integrable_aux m hm f₂ g s)
        (classicalWaveStressEnergy_plane_integrable_aux m hm f₁ g s)]
    change (deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₂ g)) s -
        deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₁ g)) s) +
        LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0 ↔
      (∫ y : Fin 2 → ℝ,
        quad (LinearizedAreaIdentity.linRicciMatrix h
            (LinearizedAreaIdentity.poincareEdgeParam g s y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) =
        (8 * Real.pi * G) *
          ∫ y : Fin 2 → ℝ,
            quad (ΔT (LinearizedAreaIdentity.poincareEdgeParam g s y))
              (LinearizedAreaIdentity.poincareNullDir g)
              (LinearizedAreaIdentity.poincareNullDir g)
    rw [hS₂, hS₁, hA, hΔint]
    constructor
    · intro h0
      have h1 : LinearizedAreaIdentity.areaAccel h g s / (4 * G) =
          -(2 * Real.pi *
            ((∫ y : Fin 2 → ℝ,
                quad (T₂ (LinearizedAreaIdentity.poincareEdgeParam g s y))
                  (LinearizedAreaIdentity.poincareNullDir g)
                  (LinearizedAreaIdentity.poincareNullDir g)) -
              (∫ y : Fin 2 → ℝ,
                quad (T₁ (LinearizedAreaIdentity.poincareEdgeParam g s y))
                  (LinearizedAreaIdentity.poincareNullDir g)
                  (LinearizedAreaIdentity.poincareNullDir g)))) := by linarith
      have h2 := congrArg (fun u => -(4 * G) * u) h1
      field_simp [h4G] at h2
      linarith
    · intro h1
      have h2 : LinearizedAreaIdentity.areaAccel h g s =
          -(8 * Real.pi * G *
            ((∫ y : Fin 2 → ℝ,
                quad (T₂ (LinearizedAreaIdentity.poincareEdgeParam g s y))
                  (LinearizedAreaIdentity.poincareNullDir g)
                  (LinearizedAreaIdentity.poincareNullDir g)) -
              (∫ y : Fin 2 → ℝ,
                quad (T₁ (LinearizedAreaIdentity.poincareEdgeParam g s y))
                  (LinearizedAreaIdentity.poincareNullDir g)
                  (LinearizedAreaIdentity.poincareNullDir g)))) := by linarith
      rw [h2]
      field_simp [h4G]
      ring
  have hstep2 :
      (∀ x : MinkowskiSpace,
        PlanesToLinearizedEinstein.linEinsteinMatrix h x = (8 * Real.pi * G) • ΔT x) ↔
      (∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein h a b x = 8 * Real.pi * G * (T₂ x a b - T₁ x a b)) := by
    constructor
    · intro hE x a b
      have hx := congrFun (congrFun (hE x) a) b
      simpa [PlanesToLinearizedEinstein.linEinsteinMatrix, ΔT] using hx
    · intro hE x
      ext a b
      simpa [PlanesToLinearizedEinstein.linEinsteinMatrix, ΔT] using hE x a b
  exact hstep1.trans (hEq.symm.trans hstep2)

theorem metric_diff_balanced_by_vacuum_anchored_entropy_diff
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G)
    {h₁ h₂ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh₁ : LinearizedAreaIdentity.AdmissiblePerturbation h₁)
    (hh₂ : LinearizedAreaIdentity.AdmissiblePerturbation h₂)
    (f₁ f₂ : SchwartzSpace4)
    (hEin₁ : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h₁ a b x =
        8 * Real.pi * G *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f₁ x a b)
    (hEin₂ : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h₂ a b x =
        8 * Real.pi * G *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f₂ x a b) :
    LinearizedAreaIdentity.AdmissiblePerturbation (fun x => h₂ x - h₁ x) ∧
    (∀ (g : PoincareCover) (s : ℝ),
      (deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₂ g)) s -
        deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₁ g)) s) +
        LinearizedAreaIdentity.areaAccel (fun x => h₂ x - h₁ x) g s / (4 * G) = 0) ∧
    (∀ (g : PoincareCover) (s : ℝ),
      deriv (deriv (twoCoherentWedgeArakiEntropy m hm f₁ f₂ g)) s +
        LinearizedAreaIdentity.areaAccel (fun x => h₂ x - h₁ x) g s / (4 * G) =
        deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm (f₂ - f₁) g)) s +
          deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₁ g)) s -
          deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₂ g)) s) := by
  have hadm_sub := admissible_sub_aux hh₂ hh₁
  have hbal₁ :=
    (coherent_araki_entropy_areaAccel_secondDeriv_iff_linearized_einstein
      hm hG hh₁ f₁).mpr hEin₁
  have hbal₂ :=
    (coherent_araki_entropy_areaAccel_secondDeriv_iff_linearized_einstein
      hm hG hh₂ f₂).mpr hEin₂
  have hdiff_bal : ∀ (g : PoincareCover) (s : ℝ),
      (deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₂ g)) s -
        deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₁ g)) s) +
        LinearizedAreaIdentity.areaAccel (fun x => h₂ x - h₁ x) g s / (4 * G) = 0 := fun g s => by
    rw [areaAccel_sub_aux hh₂ hh₁ g s, sub_div]
    linarith [hbal₁ g s, hbal₂ g s]
  refine ⟨hadm_sub, hdiff_bal, fun g s => ?_⟩
  have hfun : twoCoherentWedgeArakiEntropy m hm f₁ f₂ g =
      CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm (f₂ - f₁) g :=
    funext fun τ =>
      (two_coherent_poincare_null_shifted_wedge_arakiRelativeEntropy m hm g τ f₁ f₂).2.2.2
  rw [hfun]
  linarith [hdiff_bal g s]

theorem naive_metric_diff_balance_discrepancy_scaled
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G) (c : ℝ)
    {h₁ h₂ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh₁ : LinearizedAreaIdentity.AdmissiblePerturbation h₁)
    (hh₂ : LinearizedAreaIdentity.AdmissiblePerturbation h₂)
    (f₁ : SchwartzSpace4)
    (hEin₁ : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h₁ a b x =
        8 * Real.pi * G *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f₁ x a b)
    (hEin₂ : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h₂ a b x =
        8 * Real.pi * G *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm (c • f₁) x a b) :
    (∀ (g : PoincareCover) (s : ℝ),
      deriv (deriv (twoCoherentWedgeArakiEntropy m hm f₁ (c • f₁) g)) s +
        LinearizedAreaIdentity.areaAccel (fun x => h₂ x - h₁ x) g s / (4 * G) =
        2 * (1 - c) *
          deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₁ g)) s) ∧
    (c ≠ 1 →
      (∃ x₀ : MinkowskiSpace,
        ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f₁ x₀ ≠ 0) →
      ∃ (g : PoincareCover) (s : ℝ),
        0 < deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₁ g)) s ∧
        deriv (deriv (twoCoherentWedgeArakiEntropy m hm f₁ (c • f₁) g)) s +
          LinearizedAreaIdentity.areaAccel (fun x => h₂ x - h₁ x) g s / (4 * G) =
          2 * (1 - c) *
            deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₁ g)) s ∧
        deriv (deriv (twoCoherentWedgeArakiEntropy m hm f₁ (c • f₁) g)) s +
          LinearizedAreaIdentity.areaAccel (fun x => h₂ x - h₁ x) g s / (4 * G) ≠ 0) := by
  have hdisc_gen :=
    (metric_diff_balanced_by_vacuum_anchored_entropy_diff hm hG hh₁ hh₂ f₁ (c • f₁) hEin₁ hEin₂).2.2
  have hsub_smul : c • f₁ - f₁ = (c - 1) • f₁ := by
    rw [sub_smul, one_smul]
  have hdisc (g : PoincareCover) (s : ℝ) :
      deriv (deriv (twoCoherentWedgeArakiEntropy m hm f₁ (c • f₁) g)) s +
        LinearizedAreaIdentity.areaAccel (fun x => h₂ x - h₁ x) g s / (4 * G) =
      2 * (1 - c) *
        deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₁ g)) s := by
    rw [hdisc_gen g s, hsub_smul,
      wedgeArakiEntropy_secondDeriv_smul hm (c - 1) f₁ g s,
      wedgeArakiEntropy_secondDeriv_smul hm c f₁ g s]
    ring
  refine ⟨hdisc, fun hc ⟨x₀, hx₀⟩ => ?_⟩
  have hex_pos : ∃ (g : PoincareCover) (s : ℝ),
      0 < deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₁ g)) s := by
    by_contra hnone
    push Not at hnone
    have hall0 : ∀ (g : PoincareCover) (s : ℝ),
        deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₁ g)) s +
          LinearizedAreaIdentity.areaAccel
            (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) g s / (4 * G) = 0 := fun g s => by
      have hnn :=
        (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy_hasDerivAt_second hm f₁ g s).2.2.2.2
      rw [le_antisymm (hnone g s) hnn, areaAccel_zero_aux g s, zero_div, add_zero]
    have hE0 :=
      (coherent_araki_entropy_areaAccel_secondDeriv_iff_linearized_einstein
        hm hG admissible_zero_aux f₁).mp hall0
    apply hx₀
    ext a b
    have h1 := hE0 x₀ a b
    rw [linEinstein_zero_aux] at h1
    have h8piG : (8 * Real.pi * G : ℝ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp h1.symm).resolve_left h8piG
  obtain ⟨g, s, hpos⟩ := hex_pos
  refine ⟨g, s, hpos, hdisc g s, ?_⟩
  rw [hdisc g s]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hc.symm)) hpos.ne'

theorem naive_metric_diff_balance_fails_vacuum_second_unconditional
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
    ∃ (f₁ : SchwartzSpace4)
      (h₁ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ),
      f₁ ≠ 0 ∧
      (∃ x, ClassicalWaveModularEnergy.classicalWave m hm f₁ x ≠ 0) ∧
      (∃ x, 0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f₁ x 0 0) ∧
      LinearizedAreaIdentity.AdmissiblePerturbation h₁ ∧
      (∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein h₁ a b x =
          8 * Real.pi * G *
            ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f₁ x a b) ∧
      (∀ (g : PoincareCover) (s : ℝ),
        (deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm 0 g)) s -
          deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₁ g)) s) +
          LinearizedAreaIdentity.areaAccel (fun x => -h₁ x) g s / (4 * G) = 0) ∧
      (∃ (g : PoincareCover) (s : ℝ),
        0 < deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₁ g)) s ∧
        0 < LinearizedAreaIdentity.areaAccel (fun x => -h₁ x) g s / (4 * G) ∧
        deriv (deriv (twoCoherentWedgeArakiEntropy m hm f₁ 0 g)) s +
          LinearizedAreaIdentity.areaAccel (fun x => -h₁ x) g s / (4 * G) =
          2 * deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₁ g)) s ∧
        0 < deriv (deriv (twoCoherentWedgeArakiEntropy m hm f₁ 0 g)) s +
          LinearizedAreaIdentity.areaAccel (fun x => -h₁ x) g s / (4 * G)) := by
  obtain ⟨f₁, h₁, hf₁_ne, hwave, hT00, hadm_ex, _, hEin₁, _, _⟩ :=
    LinearizedEinsteinExistence.exists_nonzero_wave_admissible_einstein_solution m hm G hG
  have hh₁ := admissible_of_existence_aux hadm_ex
  have hEin₀ : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) a b x =
        8 * Real.pi * G *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm ((0 : ℝ) • f₁) x a b := by
    intro x a b
    rw [linEinstein_zero_aux, classicalWaveStressEnergy_smul]
    simp
  have hsub_neg : (fun x => (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) x - h₁ x) =
      fun x => -h₁ x := by
    ext x a b; simp
  have h0f : ((0 : ℝ) • f₁ : SchwartzSpace4) = 0 := zero_smul ℝ f₁
  have hvac_bal :=
    (metric_diff_balanced_by_vacuum_anchored_entropy_diff hm hG hh₁ admissible_zero_aux f₁ 0
      hEin₁ (by simpa only [h0f] using hEin₀)).2.1
  rw [hsub_neg] at hvac_bal
  have hTne : ∃ x₀ : MinkowskiSpace,
      ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f₁ x₀ ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := hT00
    refine ⟨x₀, fun h0 => ?_⟩
    have h00 := congrFun (congrFun h0 0) 0
    simp only [Matrix.zero_apply] at h00
    rw [classicalWaveStressEnergy_existence_eq] at hx₀
    linarith
  obtain ⟨g, s, hpos, hdisc, _⟩ :=
    (naive_metric_diff_balance_discrepancy_scaled hm hG 0 hh₁ admissible_zero_aux f₁ hEin₁ hEin₀).2
      zero_ne_one hTne
  rw [hsub_neg, h0f] at hdisc
  have hdisc2 : deriv (deriv (twoCoherentWedgeArakiEntropy m hm f₁ 0 g)) s +
      LinearizedAreaIdentity.areaAccel (fun x => -h₁ x) g s / (4 * G) =
      2 * deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₁ g)) s := by
    linarith
  have harea_pos : 0 < LinearizedAreaIdentity.areaAccel (fun x => -h₁ x) g s / (4 * G) := by
    have hS0 :
        deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm 0 g)) s = 0 := by
      have h := wedgeArakiEntropy_secondDeriv_smul hm 0 f₁ g s
      simpa only [zero_smul, zero_pow (by decide : 2 ≠ 0), zero_mul] using h
    have hb := hvac_bal g s
    rw [hS0, zero_sub] at hb
    linarith
  refine ⟨f₁, h₁, hf₁_ne, hwave, hT00, hh₁, hEin₁, hvac_bal, g, s, hpos, harea_pos, hdisc2, ?_⟩
  linarith

end AreaBalanceAndVacuumAnchoringObstruction

section WitnessesAndControls

private def originCutBump (m : ℝ) (hm : 0 < m) : ContDiffBump (0 : ℝ) where
  rIn := 1 / (16 * m)
  rOut := 1 / (8 * m)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith

private def originCutFun (m : ℝ) (hm : 0 < m) (x : Position) : ℝ :=
  originCutBump m hm (x 0) * originCutBump m hm (x 1) *
    originCutBump m hm (x 2) * originCutBump m hm (x 3)

private theorem originCutFun_smooth (m : ℝ) (hm : 0 < m) :
    ContDiff ℝ ∞ (originCutFun m hm) :=
  ((((originCutBump m hm).contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).mul
    ((originCutBump m hm).contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff)).mul
    ((originCutBump m hm).contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff)).mul
    ((originCutBump m hm).contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff)

private theorem originCutFun_coord_lt (m : ℝ) (hm : 0 < m) {x : Position}
    (hx : originCutFun m hm x ≠ 0) (i : Fin 4) :
    |x i| < 1 / (8 * m) := by
  have hbi : originCutBump m hm (x i) ≠ 0 := by
    intro hz
    apply hx
    dsimp only [originCutFun]
    fin_cases i
    · change originCutBump m hm (x 0) = 0 at hz; simp [hz]
    · change originCutBump m hm (x 1) = 0 at hz; simp [hz]
    · change originCutBump m hm (x 2) = 0 at hz; simp [hz]
    · change originCutBump m hm (x 3) = 0 at hz; simp [hz]
  have hmem : x i ∈ Function.support (originCutBump m hm) := hbi
  rw [(originCutBump m hm).support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
  exact hmem

private theorem originCutFun_hasCompactSupport (m : ℝ) (hm : 0 < m) :
    HasCompactSupport (originCutFun m hm) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Position) (1 / m)) ?_
  intro x hx
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (1 / m) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    have hc (i : Fin 4) : x i ^ 2 ≤ (1 / (8 * m)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (originCutFun_coord_lt m hm hx i).le 2
    have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
    have h4 : 4 * (1 / (8 * m)) ^ 2 ≤ (1 / m) ^ 2 := by
      have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
      have hcalc : (1 / m) ^ 2 - 4 * (1 / (8 * m)) ^ 2 = 15 / (16 * m ^ 2) := by
        field_simp [hm.ne']; ring
      have hpos : 0 ≤ 15 / (16 * m ^ 2) := by positivity
      linarith
    linarith
  exact (sq_le_sq₀ (norm_nonneg x) (by positivity)).mp hsq

private def originCutTestFn (m : ℝ) (hm : 0 < m) : SchwartzSpace4 :=
  (originCutFun_hasCompactSupport m hm).toSchwartzMap (originCutFun_smooth m hm)

private theorem originCutTestFn_zero (m : ℝ) (hm : 0 < m) :
    originCutTestFn m hm 0 = 1 := by
  have hb0 : originCutBump m hm 0 = 1 :=
    (originCutBump m hm).one_of_mem_closedBall (by
      simp only [Metric.mem_closedBall, dist_self]
      change 0 ≤ 1 / (16 * m)
      positivity)
  change originCutBump m hm (0 : ℝ) * originCutBump m hm (0 : ℝ) *
    originCutBump m hm (0 : ℝ) * originCutBump m hm (0 : ℝ) = 1
  simp [hb0]

private theorem originCutTestFn_re_pos (m : ℝ) (hm : 0 < m) :
    0 < (massShellRestrictionFn m hm (originCutTestFn m hm) 0).re := by
  let f := originCutTestFn m hm
  have hre_eq : (massShellRestrictionFn m hm f 0).re =
      ∫ x : Position, Real.cos (2 * Real.pi * m * x 0) * f x := by
    unfold massShellRestrictionFn
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    have hint : Integrable (fun x : Position =>
        Complex.exp ((2 * Real.pi * inner ℝ x (massShellEmbed m hm 0) : ℝ) * Complex.I) *
          (f x : ℂ)) :=
      (toComplexSchwartz f).integrable.bdd_mul
        (by fun_prop : Continuous fun x : Position =>
          Complex.exp ((2 * Real.pi * inner ℝ x (massShellEmbed m hm 0) : ℝ) *
            Complex.I)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ => by
          simpa only [Complex.norm_exp_ofReal_mul_I] using (le_refl (1 : ℝ)))
    have hcomm := (Complex.reCLM.integral_comp_comm hint).symm
    refine hcomm.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
    dsimp only
    have hinner : inner ℝ x (massShellEmbed m hm 0) = m * x 0 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_four, massShellEmbed, WithLp.equiv_symm_apply,
        WithLp.equiv_apply, onShellEnergy_zero, PiLp.zero_apply, RCLike.inner_apply,
        conj_trivial, zero_mul, add_zero]
    rw [hinner]
    change (Complex.exp (((2 * Real.pi * (m * x 0) : ℝ) : ℂ) * Complex.I) * (f x : ℂ)).re = _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.exp_ofReal_mul_I_re]
    ring_nf
  rw [hre_eq]
  have hcont : Continuous (fun x : Position => Real.cos (2 * Real.pi * m * x 0) * f x) :=
    (Real.continuous_cos.comp
      (continuous_const.mul (PiLp.continuous_apply 2 _ 0))).mul f.continuous
  have hint : Integrable (fun x : Position => Real.cos (2 * Real.pi * m * x 0) * f x) :=
    f.integrable.bdd_mul
      (Real.continuous_cos.comp
        (continuous_const.mul (PiLp.continuous_apply 2 _ 0))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (2 * Real.pi * m * x 0))
  have hnn : ∀ x : Position, 0 ≤ Real.cos (2 * Real.pi * m * x 0) * f x := fun x => by
    by_cases hx : f x = 0
    · rw [hx, mul_zero]
    · have hlt : |x 0| < 1 / (8 * m) := originCutFun_coord_lt m hm hx 0
      have hcos : 0 ≤ Real.cos (2 * Real.pi * m * x 0) := by
        apply Real.cos_nonneg_of_mem_Icc
        have hmx : |m * x 0| < 1 / 8 := by
          rw [abs_mul, abs_of_pos hm]
          have h1 := mul_lt_mul_of_pos_left hlt hm
          have h2 : m * (1 / (8 * m)) = 1 / 8 := by field_simp [hm.ne']
          linarith
        have hab := abs_lt.mp hmx
        constructor <;> nlinarith [Real.pi_pos]
      have hfnn : 0 ≤ f x := by
        change 0 ≤ originCutBump m hm (x 0) * originCutBump m hm (x 1) *
          originCutBump m hm (x 2) * originCutBump m hm (x 3)
        exact mul_nonneg (mul_nonneg (mul_nonneg ((originCutBump m hm).nonneg' _)
          ((originCutBump m hm).nonneg' _)) ((originCutBump m hm).nonneg' _))
          ((originCutBump m hm).nonneg' _)
      exact mul_nonneg hcos hfnn
  exact integral_pos_of_integrable_nonneg_ne_zero (x := (0 : Position))
    hcont hint hnn (by simp [f, originCutTestFn_zero])

private def zRotPi : SL2C :=
  ⟨!![Complex.I, 0; 0, -Complex.I], by
    simp [Matrix.det_fin_two]⟩

private theorem sl2c_to_lorentz_apply_aux (A : SL2C) (μ ν : Fin 4) :
    (sl2c_to_lorentz A).val μ ν =
      (fromHermitian2 (sl2cAct A (toHermitian2 (fun j => if j = ν then 1 else 0)))) μ := rfl

private theorem sl2cAct_entry_aux (A : SL2C) (X : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    sl2cAct A X i j =
      (A.val i 0 * X 0 0 + A.val i 1 * X 1 0) * star (A.val j 0) +
      (A.val i 0 * X 0 1 + A.val i 1 * X 1 1) * star (A.val j 1) := by
  simp only [sl2cAct, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

private theorem sl2c_to_lorentz_zRotPi_val :
    (sl2c_to_lorentz zRotPi).val = Matrix.diagonal ![1, -1, -1, 1] := by
  have h00 : zRotPi.val 0 0 = Complex.I := rfl
  have h01 : zRotPi.val 0 1 = 0 := rfl
  have h10 : zRotPi.val 1 0 = 0 := rfl
  have h11 : zRotPi.val 1 1 = -Complex.I := rfl
  ext μ ν
  rw [sl2c_to_lorentz_apply_aux]
  fin_cases μ <;> fin_cases ν <;>
    simp only [fromHermitian2, toHermitian2, sl2cAct_entry_aux, h00, h01, h10, h11,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.diagonal_apply, Fin.isValue, Complex.star_def, Complex.conj_I, map_neg, map_zero,
      ite_true] <;>
    norm_num [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]

private theorem sl2c_to_lorentz_zRotPi_sq :
    sl2c_to_lorentz zRotPi * sl2c_to_lorentz zRotPi = 1 := by
  apply Subtype.ext
  change (sl2c_to_lorentz zRotPi).val * (sl2c_to_lorentz zRotPi).val = 1
  rw [sl2c_to_lorentz_zRotPi_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

private theorem originCutTestFn_zRotPi_inv (m : ℝ) (hm : 0 < m) :
    poincareActTestFn (((0, zRotPi) : PoincareCover)⁻¹) (originCutTestFn m hm) =
      originCutTestFn m hm := by
  let gRot : PoincareCover := (0, zRotPi)
  ext x
  change poincareActTestFn gRot⁻¹ (originCutTestFn m hm) x = originCutTestFn m hm x
  rw [poincareActTestFn_eq_inverse]
  have hvec : (WithLp.toLp 2 ((sl2c_to_lorentz gRot.2).val.mulVec
      (WithLp.ofLp x - gRot.1)) : Position) = WithLp.toLp 2 ![x 0, -x 1, -x 2, x 3] := by
    apply WithLp.ofLp_injective 2
    change (sl2c_to_lorentz zRotPi).val.mulVec (WithLp.ofLp x - 0) = ![x 0, -x 1, -x 2, x 3]
    rw [sub_zero, sl2c_to_lorentz_zRotPi_val]
    ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
  have hginv : gRot⁻¹.1 = 0 ∧ (sl2c_to_lorentz gRot⁻¹.2)⁻¹ = sl2c_to_lorentz zRotPi := by
    refine ⟨?_, ?_⟩
    · change -(lorentzAction (sl2c_to_lorentz zRotPi⁻¹) 0) = 0
      simp [lorentzAction]
    · change (sl2c_to_lorentz zRotPi⁻¹)⁻¹ = sl2c_to_lorentz zRotPi
      rw [map_inv, inv_inv]
  change originCutTestFn m hm (WithLp.toLp 2 (((sl2c_to_lorentz gRot⁻¹.2)⁻¹).val.mulVec
      (WithLp.ofLp x - gRot⁻¹.1))) = originCutTestFn m hm x
  rw [hginv.1, hginv.2]
  change originCutTestFn m hm (WithLp.toLp 2 ((sl2c_to_lorentz gRot.2).val.mulVec
      (WithLp.ofLp x - gRot.1))) = originCutTestFn m hm x
  rw [hvec]
  change originCutFun m hm (WithLp.toLp 2 ![x 0, -x 1, -x 2, x 3]) = originCutFun m hm x
  unfold originCutFun
  simp [(originCutBump m hm).neg]

private theorem originCutTestFn_T00_zRotPi (m : ℝ) (hm : 0 < m) (x : Momentum) :
    ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm (originCutTestFn m hm)
        (ClassicalWaveModularEnergy.spacetimePoint 0 (WithLp.toLp 2 ![-x 0, -x 1, x 2])) 0 0 =
      ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm (originCutTestFn m hm)
        (ClassicalWaveModularEnergy.spacetimePoint 0 x) 0 0 := by
  let gRot : PoincareCover := (0, zRotPi)
  have hcov := ClassicalWaveModularEnergy.classicalWaveStressEnergy_poincareActTestFn_inv m hm gRot
    (originCutTestFn m hm) (ClassicalWaveModularEnergy.spacetimePoint 0 x)
  rw [originCutTestFn_zRotPi_inv m hm] at hcov
  have h00 := congrFun (congrFun hcov 0) 0
  have hpt : (sl2c_to_lorentz gRot.2).val.mulVec (ClassicalWaveModularEnergy.spacetimePoint 0 x) +
      gRot.1 = ClassicalWaveModularEnergy.spacetimePoint 0 (WithLp.toLp 2 ![-x 0, -x 1, x 2]) := by
    change (sl2c_to_lorentz zRotPi).val.mulVec
        (ClassicalWaveModularEnergy.spacetimePoint 0 x) + 0 = _
    rw [add_zero, sl2c_to_lorentz_zRotPi_val]
    ext i
    fin_cases i <;> simp [ClassicalWaveModularEnergy.spacetimePoint, Matrix.mulVec_diagonal]
  rw [hpt] at h00
  have hdiag : (sl2c_to_lorentz gRot.2).val = Matrix.diagonal ![1, -1, -1, 1] :=
    sl2c_to_lorentz_zRotPi_val
  rw [hdiag] at h00
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] using h00.symm

private theorem cutWedgeModularEnergy_pos_of_point (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (xR : Momentum) (hxR_mem : xR ∈ rightHalfSpace 0)
    (hxR_pos : 0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
      (ClassicalWaveModularEnergy.spacetimePoint 0 xR) 0 0) :
    0 < cutWedgeModularEnergy m hm 0 f := by
  unfold cutWedgeModularEnergy
  apply mul_pos (by positivity)
  have hmeasR : MeasurableSet (rightHalfSpace 0) :=
    (isOpen_lt (continuous_const (y := (0 : ℝ)))
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).measurableSet
  have hT_cont : Continuous (fun x : Momentum =>
      ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
        (ClassicalWaveModularEnergy.spacetimePoint 0 x) 0 0) := by
    have hs : Continuous (fun z : MinkowskiSpace =>
        ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f z 0 0) :=
      continuousOn_univ.mp
        (ClassicalWaveModularEnergy.classicalWaveStressEnergy_smooth m hm f 0 0).continuousOn
    refine hs.comp ?_
    exact continuous_pi fun i => Fin.cases continuous_const
      (fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).continuous) i
  have hint_g : IntegrableOn (fun x : Momentum =>
      (x 0 - (0 : MinkowskiSpace) 1) *
        CutWedgeRelativeEntropy.classicalWaveStressEnergy m hm f
          (CutWedgeRelativeEntropy.spacetimePoint ((0 : MinkowskiSpace) 0) x) 0 0)
      (rightHalfSpace 0) := by
    have h := (ClassicalWaveModularEnergy.integrable_boost_classicalWaveStressEnergy
      m hm f).integrableOn (s := rightHalfSpace 0)
    refine h.congr_fun (fun x _ => ?_) hmeasR
    rw [classicalWaveStressEnergy_cut_eq, spacetimePoint_cut_eq]
    have h00 : (0 : MinkowskiSpace) 0 = 0 := rfl
    have h01 : (0 : MinkowskiSpace) 1 = 0 := rfl
    simp only [h00, h01, sub_zero]
  have hnn_g : ∀ᵐ x : Momentum ∂(volume.restrict (rightHalfSpace 0)),
      0 ≤ (x 0 - (0 : MinkowskiSpace) 1) *
        CutWedgeRelativeEntropy.classicalWaveStressEnergy m hm f
          (CutWedgeRelativeEntropy.spacetimePoint ((0 : MinkowskiSpace) 0) x) 0 0 := by
    rw [ae_restrict_iff' hmeasR]
    refine Filter.Eventually.of_forall fun x hx => ?_
    have hx0 : 0 < x 0 := hx
    have hsub : 0 ≤ x 0 - (0 : MinkowskiSpace) 1 := by simp; linarith
    exact mul_nonneg hsub
      (ClassicalWaveModularEnergy.classicalWaveStressEnergy_zero_zero_nonneg m hm f _)
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn_g hint_g]
  let U : Set Momentum := {x : Momentum | 0 < x 0 ∧
    0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
      (ClassicalWaveModularEnergy.spacetimePoint 0 x) 0 0}
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_const (y := (0 : ℝ)))
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
      (isOpen_lt (continuous_const (y := (0 : ℝ))) hT_cont)
  have hU_sub : U ⊆ Function.support (fun x : Momentum =>
      (x 0 - (0 : MinkowskiSpace) 1) *
        CutWedgeRelativeEntropy.classicalWaveStressEnergy m hm f
          (CutWedgeRelativeEntropy.spacetimePoint ((0 : MinkowskiSpace) 0) x) 0 0) ∩
      rightHalfSpace 0 := fun x hx => by
    refine ⟨?_, hx.1⟩
    rw [Function.mem_support]
    change (x 0 - (0 : MinkowskiSpace) 1) *
      ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
        (ClassicalWaveModularEnergy.spacetimePoint 0 x) 0 0 ≠ 0
    have hsub : x 0 - (0 : MinkowskiSpace) 1 = x 0 := by simp
    rw [hsub]
    exact (mul_pos hx.1 hx.2).ne'
  exact lt_of_lt_of_le (hU_open.measure_pos volume ⟨xR, hxR_mem, hxR_pos⟩) (measure_mono hU_sub)

private theorem cutLeftWedgeModularEnergy_pos_of_point (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (xL : Momentum) (hxL_mem : xL ∈ leftHalfSpace 0)
    (hxL_pos : 0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
      (ClassicalWaveModularEnergy.spacetimePoint 0 xL) 0 0) :
    0 < cutLeftWedgeModularEnergy m hm 0 f := by
  unfold cutLeftWedgeModularEnergy
  apply mul_pos (by positivity)
  have hmeasL : MeasurableSet (leftHalfSpace 0) :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
      (continuous_const (y := (0 : ℝ)))).measurableSet
  have hT_cont : Continuous (fun x : Momentum =>
      ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
        (ClassicalWaveModularEnergy.spacetimePoint 0 x) 0 0) := by
    have hs : Continuous (fun z : MinkowskiSpace =>
        ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f z 0 0) :=
      continuousOn_univ.mp
        (ClassicalWaveModularEnergy.classicalWaveStressEnergy_smooth m hm f 0 0).continuousOn
    refine hs.comp ?_
    exact continuous_pi fun i => Fin.cases continuous_const
      (fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).continuous) i
  have hint_g : IntegrableOn (fun x : Momentum =>
      ((0 : MinkowskiSpace) 1 - x 0) *
        CutWedgeRelativeEntropy.classicalWaveStressEnergy m hm f
          (CutWedgeRelativeEntropy.spacetimePoint ((0 : MinkowskiSpace) 0) x) 0 0)
      (leftHalfSpace 0) := by
    have h := (ClassicalWaveModularEnergy.integrable_boost_classicalWaveStressEnergy
      m hm f).neg.integrableOn (s := leftHalfSpace 0)
    refine h.congr_fun (fun x _ => ?_) hmeasL
    rw [classicalWaveStressEnergy_cut_eq, spacetimePoint_cut_eq]
    have h00 : (0 : MinkowskiSpace) 0 = 0 := rfl
    have h01 : (0 : MinkowskiSpace) 1 = 0 := rfl
    change -(x 0 * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
      (ClassicalWaveModularEnergy.spacetimePoint 0 x) 0 0) = _
    simp only [h00, h01, zero_sub, neg_mul]
  have hnn_g : ∀ᵐ x : Momentum ∂(volume.restrict (leftHalfSpace 0)),
      0 ≤ ((0 : MinkowskiSpace) 1 - x 0) *
        CutWedgeRelativeEntropy.classicalWaveStressEnergy m hm f
          (CutWedgeRelativeEntropy.spacetimePoint ((0 : MinkowskiSpace) 0) x) 0 0 := by
    rw [ae_restrict_iff' hmeasL]
    refine Filter.Eventually.of_forall fun x hx => ?_
    have hx0 : x 0 < 0 := hx
    have hsub : 0 ≤ (0 : MinkowskiSpace) 1 - x 0 := by simp; linarith
    exact mul_nonneg hsub
      (ClassicalWaveModularEnergy.classicalWaveStressEnergy_zero_zero_nonneg m hm f _)
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn_g hint_g]
  let U : Set Momentum := {x : Momentum | x 0 < 0 ∧
    0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
      (ClassicalWaveModularEnergy.spacetimePoint 0 x) 0 0}
  have hU_open : IsOpen U :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
      (continuous_const (y := (0 : ℝ)))).inter
      (isOpen_lt (continuous_const (y := (0 : ℝ))) hT_cont)
  have hU_sub : U ⊆ Function.support (fun x : Momentum =>
      ((0 : MinkowskiSpace) 1 - x 0) *
        CutWedgeRelativeEntropy.classicalWaveStressEnergy m hm f
          (CutWedgeRelativeEntropy.spacetimePoint ((0 : MinkowskiSpace) 0) x) 0 0) ∩
      leftHalfSpace 0 := fun x hx => by
    refine ⟨?_, hx.1⟩
    rw [Function.mem_support]
    change ((0 : MinkowskiSpace) 1 - x 0) *
      ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
        (ClassicalWaveModularEnergy.spacetimePoint 0 x) 0 0 ≠ 0
    have hsub : 0 < (0 : MinkowskiSpace) 1 - x 0 := by simp; linarith [hx.1]
    exact (mul_pos hsub hx.2).ne'
  exact lt_of_lt_of_le (hU_open.measure_pos volume ⟨xL, hxL_mem, hxL_pos⟩) (measure_mono hU_sub)

private theorem originCutTestFn_strict_pos_energies (m : ℝ) (hm : 0 < m) :
    massShellRestrictionFn m hm (originCutTestFn m hm) ≠ 0 ∧
    (∃ xR : Momentum, xR ∈ rightHalfSpace 0 ∧
      0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm (originCutTestFn m hm)
        (ClassicalWaveModularEnergy.spacetimePoint 0 xR) 0 0) ∧
    (∃ xL : Momentum, xL ∈ leftHalfSpace 0 ∧
      0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm (originCutTestFn m hm)
        (ClassicalWaveModularEnergy.spacetimePoint 0 xL) 0 0) ∧
    0 < cutWedgeModularEnergy m hm 0 (originCutTestFn m hm) ∧
    0 < cutLeftWedgeModularEnergy m hm 0 (originCutTestFn m hm) := by
  let f := originCutTestFn m hm
  have hre_pos := originCutTestFn_re_pos m hm
  have hfn_ne0 : massShellRestrictionFn m hm f 0 ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
  have hfn_ne : massShellRestrictionFn m hm f ≠ 0 := fun h0 => hfn_ne0 (congrFun h0 0)
  have hE_tot_pos :
      0 < ∫ x : Momentum, ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
        (ClassicalWaveModularEnergy.spacetimePoint 0 x) 0 0 := by
    rw [ClassicalWaveModularEnergy.classicalWave_totalEnergy_eq_massShell]
    apply mul_pos Real.pi_pos
    have hint : Integrable (fun p : Momentum => ‖massShellRestrictionFn m hm f p‖ ^ 2) := by
      have h := (massShellRestrictionSchwartz m hm f).memLp 2 (by norm_num) volume
      have h2 := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
      refine h2.congr (Filter.Eventually.of_forall fun p => ?_)
      dsimp only; rw [massShellRestrictionSchwartz_eq]
    exact integral_pos_of_integrable_nonneg_ne_zero (x := (0 : Momentum))
      ((massShellRestrictionFn_continuous m hm f).norm.pow 2) hint
      (fun _ => sq_nonneg _) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hfn_ne0))
  have hex_pos :
      ∃ x : Momentum, 0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
        (ClassicalWaveModularEnergy.spacetimePoint 0 x) 0 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∫ x : Momentum, ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
        (ClassicalWaveModularEnergy.spacetimePoint 0 x) 0 0 = 0 :=
      integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x =>
        le_antisymm (hall x)
          (ClassicalWaveModularEnergy.classicalWaveStressEnergy_zero_zero_nonneg m hm f _))
    linarith
  obtain ⟨x₀, hx₀⟩ := hex_pos
  have hT_cont : Continuous (fun x : Momentum =>
      ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
        (ClassicalWaveModularEnergy.spacetimePoint 0 x) 0 0) := by
    have hs : Continuous (fun z : MinkowskiSpace =>
        ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f z 0 0) :=
      continuousOn_univ.mp
        (ClassicalWaveModularEnergy.classicalWaveStressEnergy_smooth m hm f 0 0).continuousOn
    refine hs.comp ?_
    exact continuous_pi fun i => Fin.cases continuous_const
      (fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).continuous) i
  have hex_right : ∃ x : Momentum, x ∈ rightHalfSpace 0 ∧
      0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
        (ClassicalWaveModularEnergy.spacetimePoint 0 x) 0 0 := by
    by_cases hpos : 0 < x₀ 0
    · exact ⟨x₀, hpos, hx₀⟩
    · by_cases hneg : x₀ 0 < 0
      · refine ⟨WithLp.toLp 2 ![-x₀ 0, -x₀ 1, x₀ 2], ?_, ?_⟩
        · change (0 : MinkowskiSpace) 1 < -x₀ 0; simp; linarith
        · rw [originCutTestFn_T00_zRotPi]; exact hx₀
      · have hopen : IsOpen {x : Momentum |
            0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
              (ClassicalWaveModularEnergy.spacetimePoint 0 x) 0 0} :=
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
  let xL : Momentum := WithLp.toLp 2 ![-xR 0, -xR 1, xR 2]
  have hxL_mem : xL ∈ leftHalfSpace 0 := by
    have hxR0 : 0 < xR 0 := hxR_mem
    change -xR 0 < (0 : MinkowskiSpace) 1; simp; linarith
  have hxL_pos : 0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
      (ClassicalWaveModularEnergy.spacetimePoint 0 xL) 0 0 := by
    dsimp only [xL]; rw [originCutTestFn_T00_zRotPi]; exact hxR_pos
  exact ⟨hfn_ne, ⟨xR, hxR_mem, hxR_pos⟩, ⟨xL, hxL_mem, hxL_pos⟩,
    cutWedgeModularEnergy_pos_of_point m hm f xR hxR_mem hxR_pos,
    cutLeftWedgeModularEnergy_pos_of_point m hm f xL hxL_mem hxL_pos⟩

theorem two_nonzero_cut_waves_balance_and_obstruction_witness
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
    ∃ (f₁ f₂ : SchwartzSpace4)
      (h₁ h₂ hDiff : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ),
      f₁ ≠ 0 ∧
      f₂ ≠ 0 ∧
      f₁ ≠ f₂ ∧
      f₂ = (2 : ℝ) • f₁ ∧
      f₁ 0 ≠ 0 ∧
      f₂ 0 ≠ 0 ∧
      (f₂ - f₁) 0 ≠ 0 ∧
      ¬ (Function.support (f₁ : Position → ℝ) ⊆
          WithLp.ofLp ⁻¹' rightRindlerWedge) ∧
      ¬ (Function.support (f₁ : Position → ℝ) ⊆
          WithLp.ofLp ⁻¹' leftRindlerWedge) ∧
      ¬ (Function.support (f₂ : Position → ℝ) ⊆
          WithLp.ofLp ⁻¹' rightRindlerWedge) ∧
      ¬ (Function.support (f₂ : Position → ℝ) ⊆
          WithLp.ofLp ⁻¹' leftRindlerWedge) ∧
      ¬ (Function.support ((f₂ - f₁ : SchwartzSpace4) : Position → ℝ) ⊆
          WithLp.ofLp ⁻¹' rightRindlerWedge) ∧
      ¬ (Function.support ((f₂ - f₁ : SchwartzSpace4) : Position → ℝ) ⊆
          WithLp.ofLp ⁻¹' leftRindlerWedge) ∧
      0 < arakiRelativeEntropy (twoCoherentWedgeData m hm 0 f₁ f₂) ∧
      arakiRelativeEntropy (twoCoherentWedgeData m hm 0 f₁ f₂) < ⊤ ∧
      0 < arakiRelativeEntropy (twoCoherentLeftWedgeData m hm 0 f₁ f₂) ∧
      arakiRelativeEntropy (twoCoherentLeftWedgeData m hm 0 f₁ f₂) < ⊤ ∧
      LinearizedAreaIdentity.AdmissiblePerturbation h₁ ∧
      LinearizedAreaIdentity.AdmissiblePerturbation h₂ ∧
      LinearizedAreaIdentity.AdmissiblePerturbation hDiff ∧
      (∃ x, h₁ x ≠ 0) ∧
      (∃ x, h₂ x ≠ 0) ∧
      (∃ x, hDiff x ≠ 0) ∧
      (∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein h₁ a b x =
          8 * Real.pi * G *
            ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f₁ x a b) ∧
      (∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein h₂ a b x =
          8 * Real.pi * G *
            ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f₂ x a b) ∧
      (∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein hDiff a b x =
          8 * Real.pi * G *
            ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm (f₂ - f₁) x a b) ∧
      (∀ (g : PoincareCover) (s : ℝ),
        deriv (deriv (twoCoherentWedgeArakiEntropy m hm f₁ f₂ g)) s +
          LinearizedAreaIdentity.areaAccel hDiff g s / (4 * G) = 0) ∧
      (∀ (g : PoincareCover) (s : ℝ),
        (deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₂ g)) s -
          deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₁ g)) s) +
          LinearizedAreaIdentity.areaAccel (fun x => h₂ x - h₁ x) g s / (4 * G) = 0) ∧
      (∃ (g : PoincareCover) (s : ℝ),
        0 < deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₁ g)) s ∧
        deriv (deriv (twoCoherentWedgeArakiEntropy m hm f₁ f₂ g)) s +
          LinearizedAreaIdentity.areaAccel (fun x => h₂ x - h₁ x) g s / (4 * G) =
          -(2 * deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₁ g)) s) ∧
        deriv (deriv (twoCoherentWedgeArakiEntropy m hm f₁ f₂ g)) s +
          LinearizedAreaIdentity.areaAccel (fun x => h₂ x - h₁ x) g s / (4 * G) < 0) := by
  let f₁ : SchwartzSpace4 := originCutTestFn m hm
  let f₂ : SchwartzSpace4 := (2 : ℝ) • f₁
  have hdiff_eq : f₂ - f₁ = f₁ := by
    dsimp only [f₂]
    rw [show (2 : ℝ) • f₁ - f₁ = ((2 : ℝ) - 1) • f₁ by rw [sub_smul, one_smul]]
    norm_num
  have hf₁_0 : f₁ 0 = 1 := originCutTestFn_zero m hm
  have hf₁_0_ne : f₁ 0 ≠ 0 := by rw [hf₁_0]; exact one_ne_zero
  have hf₂_0_ne : f₂ 0 ≠ 0 := by
    change (2 : ℝ) * f₁ 0 ≠ 0; rw [hf₁_0]; norm_num
  have hf₁_ne : f₁ ≠ 0 := fun h0 => by
    have h := congrArg (fun q : SchwartzSpace4 => q 0) h0
    change f₁ 0 = 0 at h; linarith
  have hf₂_ne : f₂ ≠ 0 := fun h0 => by
    have h := congrArg (fun q : SchwartzSpace4 => q 0) h0
    change (2 : ℝ) * f₁ 0 = 0 at h; linarith
  have hf12_ne : f₁ ≠ f₂ := fun h0 => by
    have h := congrArg (fun q : SchwartzSpace4 => q 0) h0
    change f₁ 0 = (2 : ℝ) * f₁ 0 at h; linarith
  have hdiff0 : (f₂ - f₁) 0 ≠ 0 := by rw [hdiff_eq]; exact hf₁_0_ne
  have hnotR_of (q : SchwartzSpace4) (hq0 : q 0 ≠ 0) :
      ¬ (Function.support (q : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge) := fun hsub => by
    have h0 : WithLp.ofLp (0 : Position) ∈ rightRindlerWedge := hsub hq0
    change |(0 : ℝ)| < 0 at h0; simp at h0
  have hnotL_of (q : SchwartzSpace4) (hq0 : q 0 ≠ 0) :
      ¬ (Function.support (q : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' leftRindlerWedge) := fun hsub => by
    have h0 : WithLp.ofLp (0 : Position) ∈ leftRindlerWedge := hsub hq0
    change |(0 : ℝ)| < -0 at h0; simp at h0
  obtain ⟨hfn1_ne, _, _, hcutR_pos, hcutL_pos⟩ := originCutTestFn_strict_pos_energies m hm
  have hfn2_ne : massShellRestrictionFn m hm f₂ ≠ 0 := by
    intro h0
    apply hfn1_ne
    funext p
    have hp := congrFun h0 p
    dsimp only [f₂] at hp
    rw [massShellRestrictionFn_smul] at hp
    change ((2 : ℝ) : ℂ) * massShellRestrictionFn m hm f₁ p = 0 at hp
    exact (mul_eq_zero.mp hp).resolve_left (by norm_num)
  obtain ⟨_, ⟨xT, hT00_pos⟩, _, hh₁_ne⟩ :=
    LinearizedEinsteinExistence.gravitySolution_nonzero_of_onshell_nonzero m hm G hG f₁ hfn1_ne
  obtain ⟨_, _, _, hh₂_ne⟩ :=
    LinearizedEinsteinExistence.gravitySolution_nonzero_of_onshell_nonzero m hm G hG f₂ hfn2_ne
  let h₁ := LinearizedEinsteinExistence.gravitySolution m hm G f₁
  let h₂ := LinearizedEinsteinExistence.gravitySolution m hm G f₂
  have hh₁ : LinearizedAreaIdentity.AdmissiblePerturbation h₁ :=
    admissible_of_existence_aux (LinearizedEinsteinExistence.gravitySolution_admissible m hm G f₁)
  have hh₂ : LinearizedAreaIdentity.AdmissiblePerturbation h₂ :=
    admissible_of_existence_aux (LinearizedEinsteinExistence.gravitySolution_admissible m hm G f₂)
  have hEin₁ : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h₁ a b x =
        8 * Real.pi * G *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f₁ x a b :=
    LinearizedEinsteinExistence.gravitySolution_linearized_einstein m hm G f₁
  have hEin₂ : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h₂ a b x =
        8 * Real.pi * G *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f₂ x a b :=
    LinearizedEinsteinExistence.gravitySolution_linearized_einstein m hm G f₂
  have hEinDiff : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h₁ a b x =
        8 * Real.pi * G *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm (f₂ - f₁) x a b := by
    rw [hdiff_eq]; exact hEin₁
  obtain ⟨_, _, hSR_eq, hSR_lt⟩ := two_coherent_wedge_arakiRelativeEntropy m hm 0 f₁ f₂
  obtain ⟨_, _, hSL_eq, hSL_lt⟩ := two_coherent_left_wedge_arakiRelativeEntropy m hm 0 f₁ f₂
  have hSR_pos : 0 < arakiRelativeEntropy (twoCoherentWedgeData m hm 0 f₁ f₂) := by
    rw [hSR_eq, hdiff_eq, ENNReal.ofReal_pos]; exact hcutR_pos
  have hSL_pos : 0 < arakiRelativeEntropy (twoCoherentLeftWedgeData m hm 0 f₁ f₂) := by
    rw [hSL_eq, hdiff_eq, ENNReal.ofReal_pos]; exact hcutL_pos
  have hbal_diff :=
    (two_coherent_entropy_areaAccel_iff_linearized_einstein_diff hm hG hh₁ f₁ f₂).mpr hEinDiff
  have hbal_vac :=
    (metric_diff_balanced_by_vacuum_anchored_entropy_diff hm hG hh₁ hh₂ f₁ f₂ hEin₁ hEin₂).2.1
  have hTne : ∃ x₀ : MinkowskiSpace,
      ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f₁ x₀ ≠ 0 := by
    refine ⟨xT, fun h0 => ?_⟩
    have h00 := congrFun (congrFun h0 0) 0
    simp only [Matrix.zero_apply] at h00
    change 0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f₁ xT 0 0 at hT00_pos
    linarith
  obtain ⟨g, s, hpos, hdisc, _⟩ :=
    (naive_metric_diff_balance_discrepancy_scaled hm hG 2 hh₁ hh₂ f₁ hEin₁ hEin₂).2
      (by norm_num) hTne
  have hdisc_neg2 : deriv (deriv (twoCoherentWedgeArakiEntropy m hm f₁ f₂ g)) s +
      LinearizedAreaIdentity.areaAccel (fun x => h₂ x - h₁ x) g s / (4 * G) =
      -(2 * deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₁ g)) s) := by
    change deriv (deriv (twoCoherentWedgeArakiEntropy m hm f₁ ((2 : ℝ) • f₁) g)) s + _ = _
    linarith
  refine ⟨f₁, f₂, h₁, h₂, h₁, hf₁_ne, hf₂_ne, hf12_ne, rfl, hf₁_0_ne, hf₂_0_ne, hdiff0,
    hnotR_of f₁ hf₁_0_ne, hnotL_of f₁ hf₁_0_ne, hnotR_of f₂ hf₂_0_ne, hnotL_of f₂ hf₂_0_ne,
    hnotR_of (f₂ - f₁) hdiff0, hnotL_of (f₂ - f₁) hdiff0,
    hSR_pos, hSR_lt, hSL_pos, hSL_lt, hh₁, hh₂, hh₁, hh₁_ne, hh₂_ne, hh₁_ne,
    hEin₁, hEin₂, hEinDiff, hbal_diff, hbal_vac, g, s, hpos, hdisc_neg2, ?_⟩
  linarith

private theorem massShellRestriction_ne_zero_of_fn_ne_zero (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (hfn_ne : massShellRestrictionFn m hm f ≠ 0) :
    massShellRestriction m hm f ≠ 0 := by
  intro h0
  apply hfn_ne
  funext p
  have hae := (massShellRestrictionFn_memLp m hm f).coeFn_toLp.symm.trans
    ((Lp.ext_iff.mp h0).trans (Lp.coeFn_zero ℂ 2 (massShellMeasure m hm)))
  have hcont : Continuous (massShellRestrictionFn m hm f) :=
    massShellRestrictionFn_continuous m hm f
  by_contra hp
  let U := {q : Momentum | massShellRestrictionFn m hm f q ≠ 0}
  have hUopen : IsOpen U := isOpen_ne_fun hcont continuous_const
  have hUvol : 0 < volume U := hUopen.measure_pos volume ⟨p, hp⟩
  have hUzero : massShellMeasure m hm U = 0 := by
    change ∀ᵐ q ∂(massShellMeasure m hm), massShellRestrictionFn m hm f q = 0 at hae
    rwa [ae_iff] at hae
  have hmeas : Measurable (fun q : Momentum =>
      ENNReal.ofReal (1 / (2 * onShellEnergy m hm q))) :=
    ENNReal.measurable_ofReal.comp
      (continuous_const.div (continuous_const.mul (onShellEnergy_contDiff m hm).continuous)
        (fun q => (mul_pos two_pos (onShellEnergy_pos m hm q)).ne')).measurable
  unfold massShellMeasure at hUzero
  rw [MeasureTheory.withDensity_apply _ hUopen.measurableSet] at hUzero
  have hae0 := (lintegral_eq_zero_iff hmeas).mp hUzero
  have hfalse : ∀ᵐ q ∂(volume.restrict U), False := by
    filter_upwards [hae0] with q hq
    exact (ENNReal.ofReal_pos.mpr
      (one_div_pos.mpr (mul_pos two_pos (onShellEnergy_pos m hm q)))).ne' hq
  rw [ae_iff] at hfalse
  simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hfalse
  exact hUvol.ne' hfalse

theorem two_nonzero_cut_waves_opposite_wedge_diff_witness
    {m : ℝ} (hm : 0 < m) :
    ∃ (f₁ f₂ : SchwartzSpace4),
      f₁ ≠ 0 ∧
      f₂ ≠ 0 ∧
      f₁ ≠ f₂ ∧
      f₁ 0 ≠ 0 ∧
      f₂ 0 ≠ 0 ∧
      massShellRestriction m hm (f₂ - f₁) ≠ 0 ∧
      Function.support ((f₂ - f₁ : SchwartzSpace4) : Position → ℝ) ⊆
        WithLp.ofLp ⁻¹' shiftedLeftRindlerWedge 0 ∧
      arakiRelativeEntropy (twoCoherentWedgeData m hm 0 f₁ f₂) = 0 ∧
      0 < arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm 0 f₁) ∧
      0 < arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm 0 f₂) ∧
      0 < arakiRelativeEntropy (twoCoherentLeftWedgeData m hm 0 f₁ f₂) := by
  let f₁ : SchwartzSpace4 := originCutTestFn m hm
  let gShift : PoincareCover := (![0, -(1 / m), 0, 0], 1)
  let gL : SchwartzSpace4 := poincareActTestFn gShift f₁
  let f₂ : SchwartzSpace4 := f₁ + gL
  have hdiff : f₂ - f₁ = gL := by dsimp only [f₂]; abel
  have hgL_apply (x : Position) :
      gL x = f₁ (WithLp.toLp 2 ![x 0, x 1 + 1 / m, x 2, x 3]) := by
    dsimp only [gL]
    rw [poincareActTestFn_eq_inverse]
    congr 1
    apply WithLp.ofLp_injective 2
    change ((sl2c_to_lorentz (1 : SL2C))⁻¹).val.mulVec
      (WithLp.ofLp x - ![0, -(1 / m), 0, 0]) = ![x 0, x 1 + 1 / m, x 2, x 3]
    rw [map_one, inv_one, RestrictedLorentzGroup.one_val, Matrix.one_mulVec]
    ext i; fin_cases i <;> simp [sub_neg_eq_add]
  have hf₁_0 : f₁ 0 = 1 := originCutTestFn_zero m hm
  have hgL_0 : gL 0 = 0 := by
    rw [hgL_apply]
    by_contra hne
    have hlt := originCutFun_coord_lt m hm hne 1
    change |0 + 1 / m| < 1 / (8 * m) at hlt
    rw [zero_add, abs_of_pos (by positivity)] at hlt
    have hpos : 0 < 1 / (8 * m) := by positivity
    have hle : 1 / (8 * m) < 1 / m := by
      rw [div_lt_div_iff₀ (by positivity) hm]; linarith
    linarith
  have hf₂_0 : f₂ 0 = 1 := by
    change f₁ 0 + gL 0 = 1; rw [hf₁_0, hgL_0, add_zero]
  have hf₁_ne : f₁ ≠ 0 := fun h0 => by
    have h := congrArg (fun q : SchwartzSpace4 => q 0) h0
    change f₁ 0 = 0 at h; linarith
  have hf₂_ne : f₂ ≠ 0 := fun h0 => by
    have h := congrArg (fun q : SchwartzSpace4 => q 0) h0
    change f₂ 0 = 0 at h; linarith
  have hgL_ne : gL ≠ 0 := fun h0 => by
    have h := congrArg (fun q : SchwartzSpace4 => q (WithLp.toLp 2 ![0, -(1 / m), 0, 0])) h0
    rw [hgL_apply] at h
    have hz : (WithLp.toLp 2 ![0, -(1 / m) + 1 / m, 0, 0] : Position) = 0 := by
      apply WithLp.ofLp_injective 2
      ext i; fin_cases i <;> simp
    change f₁ (WithLp.toLp 2 ![0, -(1 / m) + 1 / m, 0, 0]) = 0 at h
    rw [hz, hf₁_0] at h
    exact one_ne_zero h
  have hf12_ne : f₁ ≠ f₂ := fun h0 => hgL_ne (by rw [← hdiff, h0, sub_self])
  obtain ⟨hfn1_ne, _, ⟨xL, hxL_mem, hxL_pos⟩, hcutR1_pos, _⟩ :=
    originCutTestFn_strict_pos_energies m hm
  have hmR1_ne : massShellRestriction m hm f₁ ≠ 0 :=
    massShellRestriction_ne_zero_of_fn_ne_zero m hm f₁ hfn1_ne
  have hmR_diff_ne : massShellRestriction m hm (f₂ - f₁) ≠ 0 := by
    rw [hdiff]
    dsimp only [gL]
    rw [← poincareOneParticle_restriction]
    intro h0
    apply hmR1_ne
    apply (poincareOneParticle m hm gShift).injective
    simpa only [map_zero] using h0
  have hsupp_diff : Function.support ((f₂ - f₁ : SchwartzSpace4) : Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' shiftedLeftRindlerWedge 0 := by
    rw [hdiff]
    intro x hx
    rw [Function.mem_support, hgL_apply] at hx
    have h0 := originCutFun_coord_lt m hm hx 0
    have h1 := originCutFun_coord_lt m hm hx 1
    change |x 0| < 1 / (8 * m) at h0
    change |x 1 + 1 / m| < 1 / (8 * m) at h1
    change |x 0 - (0 : MinkowskiSpace) 0| < -(x 1 - (0 : MinkowskiSpace) 1)
    have h1hi := (abs_lt.mp h1).2
    have h00 : (0 : MinkowskiSpace) 0 = 0 := rfl
    have h01 : (0 : MinkowskiSpace) 1 = 0 := rfl
    rw [h00, h01, sub_zero, sub_zero]
    have h6 : 1 / (8 * m) + 1 / (8 * m) < 1 / m := by
      have hcalc : 1 / m - (1 / (8 * m) + 1 / (8 * m)) = 3 / (4 * m) := by
        field_simp [hm.ne']; ring
      have hpos : 0 < 3 / (4 * m) := by positivity
      linarith
    linarith
  have hS_two_0 : arakiRelativeEntropy (twoCoherentWedgeData m hm 0 f₁ f₂) = 0 :=
    (two_coherent_wedge_diff_supp_left_eq_zero m hm 0 f₁ f₂ hsupp_diff).1
  have hS1_pos : 0 < arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm 0 f₁) := by
    rw [(shifted_wedge_cut_coherent_arakiRelativeEntropy m hm 0 f₁).2.1, ENNReal.ofReal_pos]
    exact hcutR1_pos
  have hS2_eq_S1 : arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm 0 f₂) =
      arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm 0 f₁) := by
    have hgL_left : Function.support (gL : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' leftRindlerWedge := by
      have h0 : shiftedLeftRindlerWedge 0 = leftRindlerWedge := by
        ext z; simp [shiftedLeftRindlerWedge, leftRindlerWedge]
      rwa [← h0, ← hdiff]
    have huL_mem : wedgeWeylUnitary m hm gL ∈ (shiftedWedgeVN m hm 0).commutant := by
      have hw0 : shiftedWedgeVN m hm 0 = wedgeVN m hm := by
        unfold shiftedWedgeVN wedgeVN; rw [shiftedRindlerWedge_zero]
      rw [hw0]
      have hmemL : wedgeWeylUnitary m hm gL ∈ leftWedgeVN m hm :=
        le_bicommutantVN _ (FreeScalarLocalAlgebras.generator_mem m hm
          (WithLp.ofLp ⁻¹' leftRindlerWedge) gL hgL_left 1)
      exact Set.mem_of_mem_of_subset hmemL (bisognano_wichmann_wedge_haag_duality m hm).symm.subset
    let c : ℂ := Complex.exp (Complex.I * ((inner ℂ (massShellRestriction m hm gL)
      (massShellRestriction m hm f₁)).im : ℂ))
    let uC := c • wedgeWeylUnitary m hm gL
    have huC_mem : uC ∈ (shiftedWedgeVN m hm 0).commutant :=
      (shiftedWedgeVN m hm 0).commutant.toStarSubalgebra.smul_mem huL_mem c
    have huC_L : star uC * uC = 1 := by
      dsimp only [uC]
      rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
        Complex.star_def, Complex.conj_mul', norm_exp_I_mul_real, Complex.ofReal_one, one_pow,
        one_smul, wedgeWeylUnitary_star_mul]
    have huC_R : uC * star uC = 1 := by
      dsimp only [uC]
      rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
        Complex.star_def, Complex.mul_conj', norm_exp_I_mul_real, Complex.ofReal_one, one_pow,
        one_smul, wedgeWeylUnitary_mul_star]
    have hpsi2 : (shiftedWedgeCutRelativeData m hm 0 f₂).psi =
        uC (shiftedWedgeCutRelativeData m hm 0 f₁).psi := by
      change wedgeWeylState m hm (f₁ + gL) = c • wedgeWeylUnitary m hm gL (wedgeWeylState m hm f₁)
      rw [wedgeWeylUnitary_apply_state m hm gL f₁, add_comm gL f₁, smul_smul, ← Complex.exp_add]
      have hz : Complex.I * ((inner ℂ (massShellRestriction m hm gL)
          (massShellRestriction m hm f₁)).im : ℂ) +
          Complex.I * (-((inner ℂ (massShellRestriction m hm gL)
            (massShellRestriction m hm f₁)).im : ℝ) : ℂ) = 0 := by
        ring
      rw [hz, Complex.exp_zero, one_smul]
    exact (arakiRelativeEntropy_commutant_unitary_invariant
      (shiftedWedgeCutRelativeData m hm 0 f₁) (shiftedWedgeCutRelativeData m hm 0 f₂)
      uC 1 huC_mem huC_L huC_R (one_mem _) (by simp) (by simp) rfl rfl hpsi2).2
  have hS2_pos : 0 < arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm 0 f₂) := by
    rw [hS2_eq_S1]; exact hS1_pos
  let yL : Momentum := WithLp.toLp 2 ![xL 0 - 1 / m, xL 1, xL 2]
  have hyL_mem : yL ∈ leftHalfSpace 0 := by
    have hxL0 : xL 0 < 0 := hxL_mem
    change xL 0 - 1 / m < (0 : MinkowskiSpace) 1
    have h01 : (0 : MinkowskiSpace) 1 = 0 := rfl
    have hm1 : 0 < 1 / m := by positivity
    linarith
  have hyL_pos : 0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm gL
      (ClassicalWaveModularEnergy.spacetimePoint 0 yL) 0 0 := by
    have hcov := ClassicalWaveModularEnergy.classicalWaveStressEnergy_poincareActTestFn_inv m hm
      gShift⁻¹ f₁ (ClassicalWaveModularEnergy.spacetimePoint 0 yL)
    rw [inv_inv] at hcov
    have h00 := congrFun (congrFun hcov 0) 0
    have hinv_g : gShift⁻¹ = (![0, 1 / m, 0, 0], 1) := by
      apply Prod.ext
      · change -(lorentzAction (sl2c_to_lorentz (1 : SL2C)⁻¹) ![0, -(1 / m), 0, 0]) =
          ![0, 1 / m, 0, 0]
        rw [inv_one, map_one, lorentzAction, RestrictedLorentzGroup.one_val, Matrix.one_mulVec]
        ext i; fin_cases i <;> simp
      · exact inv_one
    rw [hinv_g] at h00
    have hpt : (sl2c_to_lorentz (1 : SL2C)).val.mulVec
        (ClassicalWaveModularEnergy.spacetimePoint 0 yL) + ![0, 1 / m, 0, 0] =
        ClassicalWaveModularEnergy.spacetimePoint 0 xL := by
      rw [map_one, RestrictedLorentzGroup.one_val, Matrix.one_mulVec]
      ext i
      fin_cases i <;> simp [ClassicalWaveModularEnergy.spacetimePoint, yL]
    rw [hpt, map_one, RestrictedLorentzGroup.one_val, Matrix.transpose_one, Matrix.one_mul,
      Matrix.mul_one] at h00
    change 0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm gL
      (ClassicalWaveModularEnergy.spacetimePoint 0 yL) 0 0
    dsimp only [gL]
    rw [h00]
    exact hxL_pos
  have hSL_pos : 0 < arakiRelativeEntropy (twoCoherentLeftWedgeData m hm 0 f₁ f₂) := by
    rw [(two_coherent_left_wedge_arakiRelativeEntropy m hm 0 f₁ f₂).2.2.1,
      hdiff, ENNReal.ofReal_pos]
    exact cutLeftWedgeModularEnergy_pos_of_point m hm gL yL hyL_mem hyL_pos
  exact ⟨f₁, f₂, hf₁_ne, hf₂_ne, hf12_ne, by rw [hf₁_0]; exact one_ne_zero,
    by rw [hf₂_0]; exact one_ne_zero, hmR_diff_ne, hsupp_diff, hS_two_0, hS1_pos, hS2_pos, hSL_pos⟩

theorem two_coherent_convergentArea_nonzero_pureGauge_witness :
    ∃ (ξ : (Fin 4 → ℝ) → Fin 4 → ℝ) (f : SchwartzSpace4),
      (∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a)) ∧
      HasCompactSupport ξ ∧
      LinearizedAreaIdentity.pureGauge ξ 0 2 2 ≠ 0 ∧
      f 0 ≠ 0 ∧
      massShellRestriction 1 one_pos f ≠ 0 ∧
      CoherentEntropyAreaEinsteinEquiv.ConvergentAreaPerturbation
        (LinearizedAreaIdentity.pureGauge ξ) ∧
      (∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein (LinearizedAreaIdentity.pureGauge ξ) a b x =
          8 * Real.pi * 1 *
            ClassicalWaveModularEnergy.classicalWaveStressEnergy 1 one_pos (f - f) x a b) ∧
      (∀ (g : PoincareCover) (s : ℝ),
        let ts : PoincareCover := (![s, s, 0, 0], 1)
        arakiRelativeEntropy
            (twoCoherentPoincareWedgeData 1 one_pos (g * ts) f f) < ⊤ ∧
        HasDerivAt (deriv (twoCoherentWedgeArakiEntropy 1 one_pos f f g))
          (-(deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea
            (LinearizedAreaIdentity.pureGauge ξ) g)) s / (4 * 1))) s ∧
        HasDerivAt (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea
            (LinearizedAreaIdentity.pureGauge ξ) g))
          (LinearizedAreaIdentity.areaAccel (LinearizedAreaIdentity.pureGauge ξ) g s) s ∧
        deriv (deriv (twoCoherentWedgeArakiEntropy 1 one_pos f f g)) s +
          deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea
            (LinearizedAreaIdentity.pureGauge ξ) g)) s / (4 * 1) = 0) := by
  obtain ⟨ξ, hξ, hsupp, hne, hconv, hEin0, _⟩ :=
    CoherentEntropyAreaEinsteinEquiv.convergentArea_nonzero_pureGauge_true_instance_witness
  let f : SchwartzSpace4 := originCutTestFn 1 one_pos
  have hf0 : f 0 ≠ 0 := by rw [originCutTestFn_zero]; exact one_ne_zero
  have hmR_ne : massShellRestriction 1 one_pos f ≠ 0 := by
    obtain ⟨_, _, _, hcutR_pos, _⟩ := originCutTestFn_strict_pos_energies 1 one_pos
    intro h0
    have hpsi0 : wedgeWeylState 1 one_pos f = vacuum (OneParticleSpace 1 one_pos) := by
      rw [wedgeWeylState_eq_expVec, h0, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div,
        neg_zero, Complex.ofReal_zero, Complex.exp_zero, one_smul, smul_zero, expVec_zero]
    have hS0 : arakiRelativeEntropy (shiftedWedgeCutRelativeData 1 one_pos 0 f) = 0 :=
      (arakiRelativeEntropy_eq_zero_iff _).mpr fun a _ =>
        congrArg (fun v : ScalarFockSpace 1 one_pos => inner ℂ v (a v)) hpsi0
    rw [(shifted_wedge_cut_coherent_arakiRelativeEntropy 1 one_pos 0 f).2.1] at hS0
    exact (ENNReal.ofReal_pos.mpr hcutR_pos).ne' hS0
  have hEin : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein (LinearizedAreaIdentity.pureGauge ξ) a b x =
        8 * Real.pi * 1 *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy 1 one_pos (f - f) x a b := by
    rw [sub_self]; exact hEin0
  have haraki :=
    (two_coherent_entropy_convergent_area_iff_linearized_einstein_diff
      one_pos one_pos hconv f f).mpr hEin
  exact ⟨ξ, f, hξ, hsupp, hne, hf0, hmR_ne, hconv, hEin, haraki⟩

private def commutantUnitaryRelativeData {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : RelativeCyclicSeparatingData H)
    (uC vC : H →L[ℂ] H)
    (huC : uC ∈ S.M.commutant) (huCL : star uC * uC = 1) (huCR : uC * star uC = 1)
    (hvC : vC ∈ S.M.commutant) (hvCL : star vC * vC = 1) (hvCR : vC * star vC = 1) :
    RelativeCyclicSeparatingData H where
  M := S.M
  phi := vC S.phi
  psi := uC S.psi
  norm_phi := (norm_unitary_apply hvCL S.phi).trans S.norm_phi
  norm_psi := (norm_unitary_apply huCL S.psi).trans S.norm_psi
  cyclic_phi := by
    let V := unitaryToLinearIsometryEquiv vC hvCL hvCR
    have hset : {h : H | ∃ a : H →L[ℂ] H, a ∈ S.M ∧ a (vC S.phi) = h} =
        V '' {h : H | ∃ a : H →L[ℂ] H, a ∈ S.M ∧ a S.phi = h} := by
      ext h
      constructor
      · rintro ⟨a, ha, rfl⟩
        have hcv := (VonNeumannAlgebra.mem_commutant_iff.mp hvC) a ha
        exact ⟨a S.phi, ⟨a, ha, rfl⟩,
          (congrArg (fun X : H →L[ℂ] H => X S.phi) hcv).symm⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        have hcv := (VonNeumannAlgebra.mem_commutant_iff.mp hvC) a ha
        exact ⟨a, ha, congrArg (fun X : H →L[ℂ] H => X S.phi) hcv⟩
    rw [hset]
    exact V.surjective.denseRange.dense_image V.continuous S.cyclic_phi
  separating_phi := by
    intro a ha h0
    have hcv := (VonNeumannAlgebra.mem_commutant_iff.mp hvC) a ha
    have h1 : vC (a S.phi) = 0 := by
      have := congrArg (fun X : H →L[ℂ] H => X S.phi) hcv
      exact this.symm.trans h0
    have h2 : a S.phi = 0 := by
      calc a S.phi = (star vC) (vC (a S.phi)) := (unitary_star_apply hvCL _).symm
        _ = (star vC) 0 := by rw [h1]
        _ = 0 := map_zero _
    exact S.separating_phi a ha h2
  cyclic_psi := by
    let U := unitaryToLinearIsometryEquiv uC huCL huCR
    have hset : {h : H | ∃ a : H →L[ℂ] H, a ∈ S.M ∧ a (uC S.psi) = h} =
        U '' {h : H | ∃ a : H →L[ℂ] H, a ∈ S.M ∧ a S.psi = h} := by
      ext h
      constructor
      · rintro ⟨a, ha, rfl⟩
        have hcu := (VonNeumannAlgebra.mem_commutant_iff.mp huC) a ha
        exact ⟨a S.psi, ⟨a, ha, rfl⟩,
          (congrArg (fun X : H →L[ℂ] H => X S.psi) hcu).symm⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        have hcu := (VonNeumannAlgebra.mem_commutant_iff.mp huC) a ha
        exact ⟨a, ha, congrArg (fun X : H →L[ℂ] H => X S.psi) hcu⟩
    rw [hset]
    exact U.surjective.denseRange.dense_image U.continuous S.cyclic_psi
  separating_psi := by
    intro a ha h0
    have hcu := (VonNeumannAlgebra.mem_commutant_iff.mp huC) a ha
    have h1 : uC (a S.psi) = 0 := by
      have := congrArg (fun X : H →L[ℂ] H => X S.psi) hcu
      exact this.symm.trans h0
    have h2 : a S.psi = 0 := by
      calc a S.psi = (star uC) (uC (a S.psi)) := (unitary_star_apply huCL _).symm
        _ = (star uC) 0 := by rw [h1]
        _ = 0 := map_zero _
    exact S.separating_psi a ha h2

theorem two_coherent_unitaryNormalizer_and_commutant_witness :
    ∃ (S₁ S₂ S₃ : RelativeCyclicSeparatingData (ScalarFockSpace 1 one_pos))
      (u uC vC : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos),
      u ≠ 1 ∧
      uC ≠ 1 ∧
      vC ≠ 1 ∧
      star u * u = 1 ∧
      u * star u = 1 ∧
      (∀ a ∈ S₁.M, u * a * star u ∈ S₁.M) ∧
      (∀ a ∈ S₁.M, star u * a * u ∈ S₁.M) ∧
      uC ∈ S₁.M.commutant ∧ star uC * uC = 1 ∧ uC * star uC = 1 ∧
      vC ∈ S₁.M.commutant ∧ star vC * vC = 1 ∧ vC * star vC = 1 ∧
      S₂.M = S₁.M ∧ S₂.phi = vC S₁.phi ∧ S₂.psi = uC S₁.psi ∧
      S₃.M = S₁.M ∧ S₃.phi = u S₁.phi ∧ S₃.psi = Complex.I • u S₁.psi ∧
      0 < arakiRelativeEntropy S₁ ∧
      arakiRelativeEntropy S₁ < ⊤ ∧
      arakiRelativeEntropy S₂ = arakiRelativeEntropy S₁ ∧
      arakiRelativeEntropy S₃ = arakiRelativeEntropy S₁ := by
  let f : SchwartzSpace4 := originCutTestFn 1 one_pos
  let S₁ : RelativeCyclicSeparatingData (ScalarFockSpace 1 one_pos) :=
    shiftedWedgeCutRelativeData 1 one_pos 0 f
  let u := wedgeWeylUnitary 1 one_pos f
  let uC : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos := Complex.I • 1
  let vC : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos := (-Complex.I) • 1
  have huL : star u * u = 1 := wedgeWeylUnitary_star_mul 1 one_pos f
  have huR : u * star u = 1 := wedgeWeylUnitary_mul_star 1 one_pos f
  have hnorm_fwd : ∀ a ∈ S₁.M, u * a * star u ∈ S₁.M := fun a ha =>
    wedgeWeylUnitary_normalizes_bicommutant 1 one_pos (shiftedRindlerWedge 0) f a ha
  have hnorm_bwd : ∀ a ∈ S₁.M, star u * a * u ∈ S₁.M := fun a ha =>
    wedgeWeylUnitary_normalizes_bicommutant_bwd 1 one_pos (shiftedRindlerWedge 0) f a ha
  have hI_norm : ‖Complex.I‖ = 1 := Complex.norm_I
  have hnI_norm : ‖(-Complex.I : ℂ)‖ = 1 := by rw [norm_neg, Complex.norm_I]
  have huC_mem : uC ∈ S₁.M.commutant := smul_one_mem_commutant S₁.M Complex.I
  have huCL : star uC * uC = 1 := smul_one_star_mul hI_norm
  have huCR : uC * star uC = 1 := smul_one_mul_star hI_norm
  have hvC_mem : vC ∈ S₁.M.commutant := smul_one_mem_commutant S₁.M (-Complex.I)
  have hvCL : star vC * vC = 1 := smul_one_star_mul hnI_norm
  have hvCR : vC * star vC = 1 := smul_one_mul_star hnI_norm
  let S₂ := commutantUnitaryRelativeData S₁ uC vC huC_mem huCL huCR hvC_mem hvCL hvCR
  let V := unitaryToLinearIsometryEquiv u huL huR
  have hV : conjVonNeumannAlgebra V S₁.M = S₁.M := by
    ext a
    change a ∈ V.conjStarAlgEquiv '' (S₁.M : Set _) ↔ a ∈ S₁.M
    constructor
    · rintro ⟨b, hb, rfl⟩
      rw [unitaryToLinearIsometryEquiv_conj_apply]
      exact hnorm_fwd b hb
    · intro ha
      refine ⟨star u * a * u, hnorm_bwd a ha, ?_⟩
      rw [unitaryToLinearIsometryEquiv_conj_apply]
      calc u * (star u * a * u) * star u = (u * star u) * a * (u * star u) := by noncomm_ring
        _ = a := by rw [huR, one_mul, mul_one]
  let SV := conjRelativeData V S₁
  let S₃base : RelativeCyclicSeparatingData (ScalarFockSpace 1 one_pos) :=
    { M := S₁.M
      phi := u S₁.phi
      psi := u S₁.psi
      norm_phi := SV.norm_phi
      norm_psi := SV.norm_psi
      cyclic_phi := hV ▸ SV.cyclic_phi
      separating_phi := hV ▸ SV.separating_phi
      cyclic_psi := hV ▸ SV.cyclic_psi
      separating_psi := hV ▸ SV.separating_psi }
  let S₃ := commutantUnitaryRelativeData S₃base uC 1 huC_mem huCL huCR (one_mem _)
    (by simp) (by simp)
  obtain ⟨_, _, _, hcutR_pos, _⟩ := originCutTestFn_strict_pos_energies 1 one_pos
  obtain ⟨_, hS1_eq, hS1_lt⟩ := shifted_wedge_cut_coherent_arakiRelativeEntropy 1 one_pos 0 f
  have hS1_pos : 0 < arakiRelativeEntropy S₁ := by
    change 0 < arakiRelativeEntropy (shiftedWedgeCutRelativeData 1 one_pos 0 f)
    rw [hS1_eq, ENNReal.ofReal_pos]
    exact hcutR_pos
  have hu_ne : u ≠ 1 := fun h1 => by
    have hpsi_eq : S₁.psi = S₁.phi := by
      change u (vacuum (OneParticleSpace 1 one_pos)) = vacuum (OneParticleSpace 1 one_pos)
      rw [h1]; rfl
    have hS1_0 : arakiRelativeEntropy S₁ = 0 :=
      (arakiRelativeEntropy_eq_zero_iff S₁).mpr fun a _ => by rw [hpsi_eq]
    exact hS1_pos.ne' hS1_0
  have hvac_ne0 : vacuum (OneParticleSpace 1 one_pos) ≠ 0 := fun h0 => by
    have hn := vacuum_norm (OneParticleSpace 1 one_pos)
    rw [h0, norm_zero] at hn
    norm_num at hn
  have huC_ne : uC ≠ 1 := fun h1 => by
    have hv := congrArg (fun T : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos =>
      T (vacuum (OneParticleSpace 1 one_pos))) h1
    change Complex.I • vacuum (OneParticleSpace 1 one_pos) =
      vacuum (OneParticleSpace 1 one_pos) at hv
    have hsub : (Complex.I - 1) • vacuum (OneParticleSpace 1 one_pos) = 0 := by
      rw [sub_smul, one_smul, hv, sub_self]
    have hI1 : Complex.I - 1 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
    exact hvac_ne0 ((smul_eq_zero.mp hsub).resolve_left hI1)
  have hvC_ne : vC ≠ 1 := fun h1 => by
    have hv := congrArg (fun T : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos =>
      T (vacuum (OneParticleSpace 1 one_pos))) h1
    change (-Complex.I) • vacuum (OneParticleSpace 1 one_pos) =
      vacuum (OneParticleSpace 1 one_pos) at hv
    have hsub : (-Complex.I - 1) • vacuum (OneParticleSpace 1 one_pos) = 0 := by
      rw [sub_smul, one_smul, hv, sub_self]
    have hI1 : -Complex.I - 1 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
    exact hvac_ne0 ((smul_eq_zero.mp hsub).resolve_left hI1)
  have hS2_eq : arakiRelativeEntropy S₂ = arakiRelativeEntropy S₁ :=
    (arakiRelativeEntropy_commutant_unitary_invariant S₁ S₂ uC vC
      huC_mem huCL huCR hvC_mem hvCL hvCR rfl rfl rfl).2
  have hS3_phi : S₃.phi = u S₁.phi := by
    change (1 : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos) (u S₁.phi) = u S₁.phi
    rfl
  have hS3_psi : S₃.psi = Complex.I • u S₁.psi := by
    change (Complex.I • (1 : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos))
      (u S₁.psi) = Complex.I • u S₁.psi
    simp
  have hS3_eq : arakiRelativeEntropy S₃ = arakiRelativeEntropy S₁ :=
    arakiRelativeEntropy_unitaryNormalizer_invariant S₁ S₃ u huL huR hnorm_fwd hnorm_bwd
      1 Complex.I norm_one hI_norm rfl (by rw [one_smul]; exact hS3_phi) hS3_psi
  exact ⟨S₁, S₂, S₃, u, uC, vC, hu_ne, huC_ne, hvC_ne, huL, huR, hnorm_fwd, hnorm_bwd,
    huC_mem, huCL, huCR, hvC_mem, hvCL, hvCR, rfl, rfl, rfl, rfl, hS3_phi, hS3_psi,
    hS1_pos, hS1_lt, hS2_eq, hS3_eq⟩

end WitnessesAndControls

assert_no_sorry arakiRelativeEntropy_commutant_unitary_invariant
assert_no_sorry arakiRelativeEntropy_unitaryNormalizer
assert_no_sorry arakiRelativeEntropy_unitaryNormalizer_invariant
assert_no_sorry two_coherent_wedge_arakiRelativeEntropy
assert_no_sorry two_coherent_left_wedge_arakiRelativeEntropy
assert_no_sorry two_coherent_poincare_wedge_arakiRelativeEntropy
assert_no_sorry two_coherent_poincare_null_shifted_wedge_arakiRelativeEntropy
assert_no_sorry two_coherent_wedge_arakiRelativeEntropy_symm
assert_no_sorry two_coherent_wedge_arakiRelativeEntropy_self_and_vacuum_controls
assert_no_sorry two_coherent_wedge_diff_supp_left_eq_zero
assert_no_sorry two_coherent_wedge_supp_right_recovers_pair
assert_no_sorry two_coherent_wedgeArakiEntropy_hasDerivAt_second
assert_no_sorry two_coherent_entropy_areaAccel_iff_linearized_einstein_diff
assert_no_sorry two_coherent_entropy_convergent_area_iff_linearized_einstein_diff
assert_no_sorry vacuum_anchored_entropy_diff_areaAccel_iff_linearized_einstein_diff
assert_no_sorry metric_diff_balanced_by_vacuum_anchored_entropy_diff
assert_no_sorry naive_metric_diff_balance_discrepancy_scaled
assert_no_sorry naive_metric_diff_balance_fails_vacuum_second_unconditional
assert_no_sorry two_nonzero_cut_waves_balance_and_obstruction_witness
assert_no_sorry two_nonzero_cut_waves_opposite_wedge_diff_witness
assert_no_sorry two_coherent_convergentArea_nonzero_pureGauge_witness
assert_no_sorry two_coherent_unitaryNormalizer_and_commutant_witness

assert_pure_kernel twoCoherentWedgeData
assert_pure_kernel twoCoherentLeftWedgeData
assert_pure_kernel twoCoherentPoincareWedgeData
assert_pure_kernel twoCoherentWedgeArakiEntropy
assert_pure_kernel arakiRelativeEntropy_commutant_unitary_invariant
assert_pure_kernel arakiRelativeEntropy_unitaryNormalizer
assert_pure_kernel arakiRelativeEntropy_unitaryNormalizer_invariant
assert_pure_kernel two_coherent_wedge_arakiRelativeEntropy
assert_pure_kernel two_coherent_left_wedge_arakiRelativeEntropy
assert_pure_kernel two_coherent_poincare_wedge_arakiRelativeEntropy
assert_pure_kernel two_coherent_poincare_null_shifted_wedge_arakiRelativeEntropy
assert_pure_kernel two_coherent_wedge_arakiRelativeEntropy_symm
assert_pure_kernel two_coherent_wedge_arakiRelativeEntropy_self_and_vacuum_controls
assert_pure_kernel two_coherent_wedge_diff_supp_left_eq_zero
assert_pure_kernel two_coherent_wedge_supp_right_recovers_pair
assert_pure_kernel two_coherent_wedgeArakiEntropy_hasDerivAt_second
assert_pure_kernel two_coherent_entropy_areaAccel_iff_linearized_einstein_diff
assert_pure_kernel two_coherent_entropy_convergent_area_iff_linearized_einstein_diff
assert_pure_kernel vacuum_anchored_entropy_diff_areaAccel_iff_linearized_einstein_diff
assert_pure_kernel metric_diff_balanced_by_vacuum_anchored_entropy_diff
assert_pure_kernel naive_metric_diff_balance_discrepancy_scaled
assert_pure_kernel naive_metric_diff_balance_fails_vacuum_second_unconditional
assert_pure_kernel two_nonzero_cut_waves_balance_and_obstruction_witness
assert_pure_kernel two_nonzero_cut_waves_opposite_wedge_diff_witness
assert_pure_kernel two_coherent_convergentArea_nonzero_pureGauge_witness
assert_pure_kernel two_coherent_unitaryNormalizer_and_commutant_witness

assert_statement_coupled arakiRelativeEntropy_commutant_unitary_invariant
  [RelativeCyclicSeparatingData, arakiRelativeEntropy]
assert_statement_coupled arakiRelativeEntropy_unitaryNormalizer
  [RelativeCyclicSeparatingData, conjVonNeumannAlgebra, arakiRelativeEntropy]
assert_statement_coupled arakiRelativeEntropy_unitaryNormalizer_invariant
  [RelativeCyclicSeparatingData, arakiRelativeEntropy]
assert_statement_coupled two_coherent_wedge_arakiRelativeEntropy
  [arakiRelativeEntropy, twoCoherentWedgeData, shiftedWedgeCutRelativeData, cutWedgeModularEnergy]
assert_statement_coupled two_coherent_left_wedge_arakiRelativeEntropy
  [arakiRelativeEntropy, twoCoherentLeftWedgeData, shiftedLeftWedgeCutRelativeData,
    cutLeftWedgeModularEnergy]
assert_statement_coupled two_coherent_poincare_wedge_arakiRelativeEntropy
  [arakiRelativeEntropy, twoCoherentPoincareWedgeData, poincareWedgeCutRelativeData,
    cutWedgeModularEnergy, poincareActTestFn]
assert_statement_coupled two_coherent_poincare_null_shifted_wedge_arakiRelativeEntropy
  [arakiRelativeEntropy, twoCoherentPoincareWedgeData, cutWedgeModularEnergy, poincareActTestFn,
    twoCoherentWedgeArakiEntropy, CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy]
assert_statement_coupled two_coherent_wedge_arakiRelativeEntropy_symm
  [arakiRelativeEntropy, twoCoherentWedgeData, twoCoherentPoincareWedgeData,
    twoCoherentWedgeArakiEntropy]
assert_statement_coupled two_coherent_wedge_arakiRelativeEntropy_self_and_vacuum_controls
  [arakiRelativeEntropy, twoCoherentWedgeData, twoCoherentPoincareWedgeData,
    shiftedWedgeCutRelativeData, poincareWedgeCutRelativeData,
    twoCoherentWedgeArakiEntropy, CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy]
assert_statement_coupled two_coherent_wedge_diff_supp_left_eq_zero
  [arakiRelativeEntropy, twoCoherentWedgeData, cutWedgeModularEnergy, shiftedLeftRindlerWedge]
assert_statement_coupled two_coherent_wedge_supp_right_recovers_pair
  [arakiRelativeEntropy, twoCoherentWedgeData, wedgeWeylPairRelativeData,
    cutWedgeModularEnergy, wedgeCoherentModularEnergy]
assert_statement_coupled two_coherent_wedgeArakiEntropy_hasDerivAt_second
  [twoCoherentWedgeArakiEntropy, ClassicalWaveModularEnergy.classicalWaveStressEnergy,
    LinearizedAreaIdentity.poincareEdgeParam, LinearizedAreaIdentity.poincareNullDir, quad]
assert_statement_coupled two_coherent_entropy_areaAccel_iff_linearized_einstein_diff
  [LinearizedAreaIdentity.AdmissiblePerturbation, twoCoherentWedgeArakiEntropy,
    LinearizedAreaIdentity.areaAccel, linEinstein,
    ClassicalWaveModularEnergy.classicalWaveStressEnergy]
assert_statement_coupled two_coherent_entropy_convergent_area_iff_linearized_einstein_diff
  [CoherentEntropyAreaEinsteinEquiv.ConvergentAreaPerturbation, arakiRelativeEntropy,
    twoCoherentPoincareWedgeData, twoCoherentWedgeArakiEntropy,
    CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea, LinearizedAreaIdentity.areaAccel,
    linEinstein, ClassicalWaveModularEnergy.classicalWaveStressEnergy]
assert_statement_coupled vacuum_anchored_entropy_diff_areaAccel_iff_linearized_einstein_diff
  [LinearizedAreaIdentity.AdmissiblePerturbation,
    CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy, LinearizedAreaIdentity.areaAccel,
    linEinstein, ClassicalWaveModularEnergy.classicalWaveStressEnergy]
assert_statement_coupled metric_diff_balanced_by_vacuum_anchored_entropy_diff
  [LinearizedAreaIdentity.AdmissiblePerturbation,
    CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy, twoCoherentWedgeArakiEntropy,
    LinearizedAreaIdentity.areaAccel, linEinstein,
    ClassicalWaveModularEnergy.classicalWaveStressEnergy]
assert_statement_coupled naive_metric_diff_balance_discrepancy_scaled
  [LinearizedAreaIdentity.AdmissiblePerturbation,
    CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy, twoCoherentWedgeArakiEntropy,
    LinearizedAreaIdentity.areaAccel, linEinstein,
    ClassicalWaveModularEnergy.classicalWaveStressEnergy]
assert_statement_coupled naive_metric_diff_balance_fails_vacuum_second_unconditional
  [LinearizedAreaIdentity.AdmissiblePerturbation,
    CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy, twoCoherentWedgeArakiEntropy,
    LinearizedAreaIdentity.areaAccel, linEinstein,
    ClassicalWaveModularEnergy.classicalWave, ClassicalWaveModularEnergy.classicalWaveStressEnergy]
assert_statement_coupled two_nonzero_cut_waves_balance_and_obstruction_witness
  [arakiRelativeEntropy, twoCoherentWedgeData, twoCoherentLeftWedgeData,
    LinearizedAreaIdentity.AdmissiblePerturbation, twoCoherentWedgeArakiEntropy,
    CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy, LinearizedAreaIdentity.areaAccel,
    linEinstein, ClassicalWaveModularEnergy.classicalWaveStressEnergy]
assert_statement_coupled two_nonzero_cut_waves_opposite_wedge_diff_witness
  [massShellRestriction, shiftedLeftRindlerWedge, arakiRelativeEntropy, twoCoherentWedgeData,
    shiftedWedgeCutRelativeData, twoCoherentLeftWedgeData]
assert_statement_coupled two_coherent_convergentArea_nonzero_pureGauge_witness
  [LinearizedAreaIdentity.pureGauge, massShellRestriction,
    CoherentEntropyAreaEinsteinEquiv.ConvergentAreaPerturbation, linEinstein,
    ClassicalWaveModularEnergy.classicalWaveStressEnergy, arakiRelativeEntropy,
    twoCoherentPoincareWedgeData, twoCoherentWedgeArakiEntropy,
    CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea, LinearizedAreaIdentity.areaAccel]
assert_statement_coupled two_coherent_unitaryNormalizer_and_commutant_witness
  [RelativeCyclicSeparatingData, arakiRelativeEntropy]

end

end PhysProof.Physics.QFT.FreeField.TwoCoherentWaveRelativeEntropy
