import PhysProof.Analysis.ModularTheory.ArakiRelativeEntropy
import PhysProof.Analysis.ModularTheory.BorelSpectralBridge
import PhysProof.Analysis.UnboundedOperator.UnitaryBorelConjugation
import PhysProof.Foundations.InformationThermodynamics.EntanglementFirstLaw
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel

/-! Modular Relative Entropy — Unitary excitations and algebraic first law: conditional general first law assumes S_rel = ΔK - ΔS (hrel), kept separate from unconditional coherent-state formulas. -/

namespace PhysProof.Physics.QFT.Axioms.ModularRelativeEntropy

open Filter MeasureTheory Set Topology
open PhysProof.ModularTheory.BoundedRecovery
open PhysProof.Analysis.ModularTheory.ArakiRelativeEntropy
open PhysProof.Analysis.ModularTheory.BorelSpectralBridge
open PhysProof.Analysis.ModularTheory.FiniteGNSBridge
open PhysProof.UnitaryBorelConjugation
open scoped BigOperators ComplexConjugate ComplexOrder RealInnerProductSpace

noncomputable section

universe u

section UnitaryExcitations

set_option backward.isDefEq.respectTransparency false

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem norm_unitary_apply {u : H →L[ℂ] H} (huL : star u * u = 1) (x : H) :
    ‖u x‖ = ‖x‖ := by
  have he : inner ℂ (u x) (u x) = inner ℂ x x := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ x ((star u * u) x) = inner ℂ x x
    rw [huL]
    rfl
  have he2 : ‖u x‖ ^ 2 = ‖x‖ ^ 2 := by
    simpa only [← norm_sq_eq_re_inner] using congrArg (@RCLike.re ℂ _) he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he2

private theorem inner_unitary_apply {u : H →L[ℂ] H} (huL : star u * u = 1) (x y : H) :
    inner ℂ (u x) (u y) = inner ℂ x y := by
  rw [← ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ x ((star u * u) y) = inner ℂ x y
  rw [huL]
  rfl

private theorem unitary_star_apply {u : H →L[ℂ] H} (huL : star u * u = 1) (x : H) :
    (star u) (u x) = x := by
  change (star u * u) x = x
  rw [huL]
  rfl

private theorem unitary_apply_star {u : H →L[ℂ] H} (huR : u * star u = 1) (x : H) :
    u ((star u) x) = x := by
  change (u * star u) x = x
  rw [huR]
  rfl

def unitaryPairRelativeData (S₀ : StandardModularData H) (u v : H →L[ℂ] H)
    (huM : u ∈ S₀.M) (huL : star u * u = 1) (huR : u * star u = 1)
    (hvM : v ∈ S₀.M) (hvL : star v * v = 1) (hvR : v * star v = 1) :
    RelativeCyclicSeparatingData H where
  M := S₀.M
  phi := v S₀.xi
  psi := u S₀.xi
  norm_phi := (norm_unitary_apply hvL S₀.xi).trans S₀.norm_xi
  norm_psi := (norm_unitary_apply huL S₀.xi).trans S₀.norm_xi
  cyclic_phi := by
    refine S₀.cyclic.mono ?_
    rintro h ⟨b, hb, rfl⟩
    refine ⟨b * star v, mul_mem hb (star_mem hvM), ?_⟩
    change b ((star v) (v S₀.xi)) = b S₀.xi
    rw [unitary_star_apply hvL]
  separating_phi := by
    intro a ha h0
    have hav : a * v = 0 := S₀.separating (a * v) (mul_mem ha hvM) h0
    calc a = a * (v * star v) := by rw [hvR, mul_one]
      _ = (a * v) * star v := (mul_assoc _ _ _).symm
      _ = 0 := by rw [hav, zero_mul]
  cyclic_psi := by
    refine S₀.cyclic.mono ?_
    rintro h ⟨b, hb, rfl⟩
    refine ⟨b * star u, mul_mem hb (star_mem huM), ?_⟩
    change b ((star u) (u S₀.xi)) = b S₀.xi
    rw [unitary_star_apply huL]
  separating_psi := by
    intro a ha h0
    have hau : a * u = 0 := S₀.separating (a * u) (mul_mem ha huM) h0
    calc a = a * (u * star u) := by rw [huR, mul_one]
      _ = (a * u) * star u := (mul_assoc _ _ _).symm
      _ = 0 := by rw [hau, zero_mul]

def unitaryExcitationRelativeData (S₀ : StandardModularData H) (u : H →L[ℂ] H)
    (huM : u ∈ S₀.M) (huL : star u * u = 1) (huR : u * star u = 1) :
    RelativeCyclicSeparatingData H :=
  unitaryPairRelativeData S₀ u 1 huM huL huR (one_mem S₀.M) (by simp) (by simp)

private def logitInvBCF : BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u : ℝ => ((1 / (1 + Real.exp u) : ℝ) : ℂ))
    (by
      apply Complex.continuous_ofReal.comp
      exact continuous_const.div (continuous_const.add Real.continuous_exp)
        (fun u => (add_pos zero_lt_one (Real.exp_pos u)).ne'))
    1 (fun u => by
      have hp : 0 < 1 + Real.exp u := add_pos zero_lt_one (Real.exp_pos u)
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg zero_le_one hp.le)]
      exact (div_le_one hp).mpr (by linarith [Real.exp_pos u]))

private def logitRootWeightBCF : BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u : ℝ => ((Real.exp (u / 2) / (1 + Real.exp u) : ℝ) : ℂ))
    (by
      apply Complex.continuous_ofReal.comp
      exact (Real.continuous_exp.comp (continuous_id.div_const 2)).div
        (continuous_const.add Real.continuous_exp)
        (fun u => (add_pos zero_lt_one (Real.exp_pos u)).ne'))
    1 (fun u => by
      have hp : 0 < 1 + Real.exp u := add_pos zero_lt_one (Real.exp_pos u)
      have hsq : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
        rw [← Real.exp_add, add_halves]
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hp.le)]
      exact (div_le_one hp).mpr (by nlinarith [sq_nonneg (Real.exp (u / 2) - 1), hsq]))

private theorem halfResolvent_mul_logitInv_add_root :
    halfResolvent * (logitInvBCF + logitRootWeightBCF) = logitInvBCF := by
  ext u
  change (((Real.exp (u / 2) + 1)⁻¹ : ℝ) : ℂ) *
      (((1 / (1 + Real.exp u) : ℝ) : ℂ) + ((Real.exp (u / 2) / (1 + Real.exp u) : ℝ) : ℂ)) =
    ((1 / (1 + Real.exp u) : ℝ) : ℂ)
  have h1 : Real.exp (u / 2) + 1 ≠ 0 := (add_pos (Real.exp_pos _) zero_lt_one).ne'
  have h2 : 1 + Real.exp u ≠ 0 := (add_pos zero_lt_one (Real.exp_pos _)).ne'
  exact_mod_cast (show (Real.exp (u / 2) + 1)⁻¹ *
      (1 / (1 + Real.exp u) + Real.exp (u / 2) / (1 + Real.exp u)) = 1 / (1 + Real.exp u) by
    field_simp [h1, h2]
    ring)

private theorem halfResolvent_mul_logitRoot_add_one_sub :
    halfResolvent * (logitRootWeightBCF + (1 - logitInvBCF)) = logitRootWeightBCF := by
  ext u
  change (((Real.exp (u / 2) + 1)⁻¹ : ℝ) : ℂ) *
      (((Real.exp (u / 2) / (1 + Real.exp u) : ℝ) : ℂ) +
        (1 - ((1 / (1 + Real.exp u) : ℝ) : ℂ))) =
    ((Real.exp (u / 2) / (1 + Real.exp u) : ℝ) : ℂ)
  have h1 : Real.exp (u / 2) + 1 ≠ 0 := (add_pos (Real.exp_pos _) zero_lt_one).ne'
  have h2 : 1 + Real.exp u ≠ 0 := (add_pos zero_lt_one (Real.exp_pos _)).ne'
  have hsq : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
    rw [← Real.exp_add, add_halves]
  exact_mod_cast (show (Real.exp (u / 2) + 1)⁻¹ *
      (Real.exp (u / 2) / (1 + Real.exp u) + (1 - 1 / (1 + Real.exp u))) =
      Real.exp (u / 2) / (1 + Real.exp u) by
    field_simp [h1, h2]
    nlinarith [hsq])

private def logitUnitMap : C(ℝ, UnitInterval) :=
  ⟨fun u => ⟨1 / (1 + Real.exp u),
    div_nonneg zero_le_one (add_pos zero_lt_one (Real.exp_pos u)).le,
    (div_le_one (add_pos zero_lt_one (Real.exp_pos u))).mpr (by linarith [Real.exp_pos u])⟩,
    Continuous.subtype_mk
      (continuous_const.div (continuous_const.add Real.continuous_exp)
        (fun u => (add_pos zero_lt_one (Real.exp_pos u)).ne')) _⟩

private def pullbackToBCF : C(UnitInterval, ℂ) →⋆ₐ[ℂ] BoundedContinuousFunction ℝ ℂ where
  toFun g := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u => g (logitUnitMap u)) (g.continuous.comp logitUnitMap.continuous) ‖g‖
    (fun u => ContinuousMap.norm_coe_le_norm g (logitUnitMap u))
  map_one' := by ext u; rfl
  map_mul' g₁ g₂ := by ext u; rfl
  map_zero' := by ext u; rfl
  map_add' g₁ g₂ := by ext u; rfl
  commutes' c := by ext u; rfl
  map_star' g := by ext u; rfl

private theorem pullbackToBCF_continuous : Continuous pullbackToBCF := by
  have hnorm : ∀ g : C(UnitInterval, ℂ), ‖pullbackToBCF g‖ ≤ 1 * ‖g‖ := fun g => by
    rw [one_mul]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg g)).mpr fun u =>
      ContinuousMap.norm_coe_le_norm g (logitUnitMap u)
  exact (pullbackToBCF.toAlgHom.toLinearMap.mkContinuous 1 hnorm).continuous

private theorem pullbackToBCF_coordinate :
    pullbackToBCF intervalCoordinate = logitInvBCF := by
  ext u; rfl

private theorem pullbackToBCF_weightedPullback (f : BoundedContinuousFunction ℝ ℂ) :
    pullbackToBCF (weightedPullback f) = f * (logitInvBCF * (1 - logitInvBCF)) := by
  ext u
  have hp : 0 < 1 + Real.exp u := add_pos zero_lt_one (Real.exp_pos u)
  have hr0 : 0 < 1 / (1 + Real.exp u) := div_pos zero_lt_one hp
  have hr1 : 1 / (1 + Real.exp u) < 1 := (div_lt_one hp).mpr (by linarith [Real.exp_pos u])
  have hratio : (1 - 1 / (1 + Real.exp u)) / (1 / (1 + Real.exp u)) = Real.exp u := by
    field_simp [hp.ne']
    ring
  change weightedPullback f (logitUnitMap u) =
    f u * (((1 / (1 + Real.exp u) : ℝ) : ℂ) * (1 - ((1 / (1 + Real.exp u) : ℝ) : ℂ)))
  rw [weightedPullback_apply]
  change (((1 / (1 + Real.exp u) : ℝ) : ℂ) * (1 - ((1 / (1 + Real.exp u) : ℝ) : ℂ))) *
      f (intervalLogit (1 / (1 + Real.exp u))) = _
  unfold intervalLogit
  rw [hratio, Real.log_exp, mul_comm]

private def realToComplexCM : C(UnitInterval, ℝ) →ₐ[ℝ] C(UnitInterval, ℂ) where
  toFun f := ⟨fun r => (f r : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  map_one' := by ext r; simp
  map_mul' f g := by ext r; simp
  map_zero' := by ext r; simp
  map_add' f g := by ext r; simp
  commutes' r := by ext t; simp

private theorem realToComplexCM_continuous : Continuous realToComplexCM :=
  ContinuousMap.continuous_postcomp ⟨Complex.ofReal, Complex.continuous_ofReal⟩

private theorem unitaryPairRelativeData_graph_iff (S₀ : StandardModularData H)
    (u v : H →L[ℂ] H)
    (huM : u ∈ S₀.M) (huL : star u * u = 1) (huR : u * star u = 1)
    (hvM : v ∈ S₀.M) (hvL : star v * v = 1) (hvR : v * star v = 1) (x y : H) :
    HilbertPair.pair x y ∈
        (unitaryPairRelativeData S₀ u v huM huL huR hvM hvL hvR).graph ↔
      ∃ q : H, ((star v) x, q) ∈ S₀.D.halfGraph ∧ y = u (S₀.J q) := by
  let S := unitaryPairRelativeData S₀ u v huM huL huR hvM hvL hvR
  rw [S.graph_iff_closure]
  let T : H × H ≃ₜ H × H :=
    { toFun := fun p => (v p.1, u p.2)
      invFun := fun p => ((star v) p.1, (star u) p.2)
      left_inv := fun ⟨a, b⟩ => Prod.ext (unitary_star_apply hvL a) (unitary_star_apply huL b)
      right_inv := fun ⟨a, b⟩ => Prod.ext (unitary_apply_star hvR a) (unitary_apply_star huR b)
      continuous_toFun :=
        (v.continuous.comp continuous_fst).prodMk (u.continuous.comp continuous_snd)
      continuous_invFun :=
        ((star v).continuous.comp continuous_fst).prodMk ((star u).continuous.comp continuous_snd) }
  let Core₀ : Set (H × H) := {p | ∃ b : H →L[ℂ] H, b ∈ S₀.M ∧ p = (b S₀.xi, (star b) S₀.xi)}
  let Core : Set (H × H) := {p | ∃ a : H →L[ℂ] H, a ∈ S₀.M ∧ p = (a (u S₀.xi), (star a) (v S₀.xi))}
  have hcore : Core = T '' Core₀ := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨c, hc, hcab⟩
      have ha : a = c (u S₀.xi) := congrArg Prod.fst hcab
      have hb : b = (star c) (v S₀.xi) := congrArg Prod.snd hcab
      let d : H →L[ℂ] H := star v * c * u
      have hd : d ∈ S₀.M := mul_mem (mul_mem (star_mem hvM) hc) huM
      refine ⟨(d S₀.xi, (star d) S₀.xi), ⟨d, hd, rfl⟩, ?_⟩
      apply Prod.ext
      · change v ((star v * c * u) S₀.xi) = a
        rw [ha]
        change (v * star v) (c (u S₀.xi)) = c (u S₀.xi)
        rw [hvR]
        rfl
      · change u ((star (star v * c * u)) S₀.xi) = b
        rw [hb, star_mul, star_mul, star_star]
        change (u * star u) ((star c) (v S₀.xi)) = (star c) (v S₀.xi)
        rw [huR]
        rfl
    · rintro ⟨_, ⟨d, hd, rfl⟩, hxy⟩
      have ha : v (d S₀.xi) = a := congrArg Prod.fst hxy
      have hb : u ((star d) S₀.xi) = b := congrArg Prod.snd hxy
      let c : H →L[ℂ] H := v * d * star u
      have hc : c ∈ S₀.M := mul_mem (mul_mem hvM hd) (star_mem huM)
      refine ⟨c, hc, ?_⟩
      apply Prod.ext
      · rw [← ha]
        change v (d S₀.xi) = v (d ((star u * u) S₀.xi))
        rw [huL]
        rfl
      · rw [← hb]
        change u ((star d) S₀.xi) = (star (v * d * star u)) (v S₀.xi)
        rw [star_mul, star_mul, star_star]
        change u ((star d) S₀.xi) = u ((star d) ((star v * v) S₀.xi))
        rw [hvL]
        rfl
  change (x, y) ∈ closure Core ↔ _
  rw [hcore, ← T.image_closure]
  constructor
  · rintro ⟨⟨x', y'⟩, hmem, hxy⟩
    rw [S₀.tomita_graph] at hmem
    rcases hmem with ⟨q, hq, rfl⟩
    have hx : v x' = x := congrArg Prod.fst hxy
    have hy : u (S₀.J q) = y := congrArg Prod.snd hxy
    refine ⟨q, ?_, hy.symm⟩
    rw [← hx, unitary_star_apply hvL]
    exact hq
  · rintro ⟨q, hq, rfl⟩
    refine ⟨((star v) x, S₀.J q), ?_, ?_⟩
    · rw [S₀.tomita_graph]
      exact ⟨q, hq, rfl⟩
    · exact Prod.ext (unitary_apply_star hvR x) rfl

private theorem unitaryPairRelativeData_A_eq (S₀ : StandardModularData H)
    (u v : H →L[ℂ] H)
    (huM : u ∈ S₀.M) (huL : star u * u = 1) (huR : u * star u = 1)
    (hvM : v ∈ S₀.M) (hvL : star v * v = 1) (hvR : v * star v = 1) :
    (unitaryPairRelativeData S₀ u v huM huL huR hvM hvL hvR).A =
      v * S₀.D.calculus logitInvBCF * star v := by
  let S := unitaryPairRelativeData S₀ u v huM huL huR hvM hvL hvR
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let : S.graph.HasOrthogonalProjection := S.graph_hasProjection
  apply ContinuousLinearMap.ext
  intro x
  let y : H := (star v) x
  let a₀ : H := S₀.D.calculus logitInvBCF y
  let q : H := S₀.D.calculus logitRootWeightBCF y
  let a : H := v a₀
  let c : H := u (S₀.J q)
  have haq_hg : (a₀, q) ∈ S₀.D.halfGraph := by
    rw [S₀.D.halfGraph_iff_resolvent]
    change S₀.D.calculus halfResolvent
        (S₀.D.calculus logitInvBCF y + S₀.D.calculus logitRootWeightBCF y) =
      S₀.D.calculus logitInvBCF y
    rw [← _root_.add_apply, ← map_add, ← _root_.mul_apply_eq_comp, ← map_mul,
      halfResolvent_mul_logitInv_add_root]
  have hmem : HilbertPair.pair a c ∈ S.graph := by
    rw [unitaryPairRelativeData_graph_iff]
    refine ⟨q, ?_, rfl⟩
    dsimp only [a]
    rw [unitary_star_apply hvL]
    exact haq_hg
  have hqsub_hg : (q, y - a₀) ∈ S₀.D.halfGraph := by
    rw [S₀.D.halfGraph_iff_resolvent]
    have hsub : y - a₀ = S₀.D.calculus (1 - logitInvBCF) y := by
      simp [a₀]
    rw [hsub]
    change S₀.D.calculus halfResolvent
        (S₀.D.calculus logitRootWeightBCF y + S₀.D.calculus (1 - logitInvBCF) y) =
      S₀.D.calculus logitRootWeightBCF y
    rw [← _root_.add_apply, ← map_add, ← _root_.mul_apply_eq_comp, ← map_mul,
      halfResolvent_mul_logitRoot_add_one_sub]
  have horth : HilbertPair.pair (x - a) (-c) ∈ S.graphᗮ := by
    rw [Submodule.mem_orthogonal]
    intro p hp
    rcases p with ⟨x', y'⟩
    have hp' : HilbertPair.pair x' y' ∈ S.graph := hp
    rw [unitaryPairRelativeData_graph_iff] at hp'
    rcases hp' with ⟨q', hq', rfl⟩
    change inner ℝ x' (x - a) + inner ℝ (u (S₀.J q')) (-u (S₀.J q)) = 0
    rw [inner_neg_right]
    change (inner ℂ x' (x - a)).re + -(inner ℂ (u (S₀.J q')) (u (S₀.J q))).re = 0
    have h1 : inner ℂ x' (x - a) = inner ℂ ((star v) x') (y - a₀) := by
      have hxa : x - a = v (y - a₀) := by
        rw [map_sub]
        change x - v a₀ = v ((star v) x) - v a₀
        rw [unitary_apply_star hvR]
      rw [hxa, ← inner_unitary_apply hvL ((star v) x') (y - a₀), unitary_apply_star hvR]
    have h2 : (inner ℂ (u (S₀.J q')) (u (S₀.J q))).re = (inner ℂ q' q).re := by
      rw [inner_unitary_apply huL, antiunitary_inner, Complex.star_def, Complex.conj_re]
    have h3 : inner ℂ q' q = inner ℂ ((star v) x') (y - a₀) :=
      S₀.D.halfGraph_symmetric hq' hqsub_hg
    rw [h1, h2, h3, add_neg_cancel]
  have hsplit : HilbertPair.pair x 0 =
      HilbertPair.pair a c + HilbertPair.pair (x - a) (-c) := by
    apply WithLp.ofLp_injective 2
    ext1
    · change x = a + (x - a); abel
    · change (0 : H) = c + -c; simp
  have hproj : S.graph.starProjection (HilbertPair.pair x 0) = HilbertPair.pair a c := by
    rw [hsplit, map_add, S.graph.starProjection_eq_self_iff.mpr hmem,
      S.graph.starProjection_apply_eq_zero_iff.mpr horth, add_zero]
  exact congrArg (WithLp.fstL 2 ℝ H H) hproj

theorem unitaryPairRelativeData_D_calculus (S₀ : StandardModularData H)
    (u v : H →L[ℂ] H)
    (huM : u ∈ S₀.M) (huL : star u * u = 1) (huR : u * star u = 1)
    (hvM : v ∈ S₀.M) (hvL : star v * v = 1) (hvR : v * star v = 1)
    (f : BoundedContinuousFunction ℝ ℂ) :
    (unitaryPairRelativeData S₀ u v huM huL huR hvM hvL hvR).D.calculus f =
      v * S₀.D.calculus f * star v := by
  let S := unitaryPairRelativeData S₀ u v huM huL huR hvM hvL hvR
  have hA : S.A = v * S₀.D.calculus logitInvBCF * star v :=
    unitaryPairRelativeData_A_eq S₀ u v huM huL huR hvM hvL hvR
  have hconj_mul (T₁ T₂ : H →L[ℂ] H) :
      (v * T₁ * star v) * (v * T₂ * star v) = v * (T₁ * T₂) * star v := by
    calc (v * T₁ * star v) * (v * T₂ * star v)
        = v * T₁ * (star v * v) * T₂ * star v := by noncomm_ring
      _ = v * (T₁ * T₂) * star v := by rw [hvL]; noncomm_ring
  have hreal : ∀ g : C(UnitInterval, ℝ),
      S.intervalCalculus (realToComplexCM g) =
        v * S₀.D.calculus (pullbackToBCF (realToComplexCM g)) * star v := by
    have hcontR : Continuous (fun g : C(UnitInterval, ℝ) =>
        v * S₀.D.calculus (pullbackToBCF (realToComplexCM g)) * star v) :=
      (continuous_const.mul ((S₀.D.calculusCLM.continuous.comp
        (pullbackToBCF_continuous.comp realToComplexCM_continuous)))).mul continuous_const
    have hcl : IsClosed {g : C(UnitInterval, ℝ) |
        S.intervalCalculus (realToComplexCM g) =
          v * S₀.D.calculus (pullbackToBCF (realToComplexCM g)) * star v} :=
      isClosed_eq (S.intervalCalculus_continuous.comp realToComplexCM_continuous) hcontR
    intro g
    induction g using ContinuousMap.induction_on_of_compact with
    | const c =>
      have hconst : realToComplexCM (ContinuousMap.const _ c) =
          (c : ℂ) • (1 : C(UnitInterval, ℂ)) := by
        ext t; simp [realToComplexCM]
      rw [hconst, map_smul, map_one, map_smul, map_one, map_smul, map_one]
      calc (c : ℂ) • (1 : H →L[ℂ] H) = (c : ℂ) • (v * star v) := by rw [hvR]
        _ = v * ((c : ℂ) • (1 : H →L[ℂ] H)) * star v := by
            rw [mul_smul_comm, smul_mul_assoc, mul_one]
    | id =>
      have hid : realToComplexCM (ContinuousMap.restrict UnitInterval (ContinuousMap.id ℝ)) =
          intervalCoordinate := by ext t; rfl
      rw [hid, S.intervalCalculus_coordinate, pullbackToBCF_coordinate, hA]
    | star_id =>
      simp only [star_trivial]
      have hid : realToComplexCM (ContinuousMap.restrict UnitInterval (ContinuousMap.id ℝ)) =
          intervalCoordinate := by ext t; rfl
      rw [hid, S.intervalCalculus_coordinate, pullbackToBCF_coordinate, hA]
    | add g₁ g₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, map_add, h₁, h₂, mul_add, add_mul]
    | mul g₁ g₂ h₁ h₂ =>
      rw [map_mul, map_mul, map_mul, map_mul, h₁, h₂, hconj_mul]
    | frequently g hg =>
      have hmem : g ∈ closure {f : C(UnitInterval, ℝ) |
          S.intervalCalculus (realToComplexCM f) =
            v * S₀.D.calculus (pullbackToBCF (realToComplexCM f)) * star v} :=
        mem_closure_of_frequently_of_tendsto hg tendsto_id
      rwa [hcl.closure_eq] at hmem
  have hint (g : C(UnitInterval, ℂ)) :
      S.intervalCalculus g = v * S₀.D.calculus (pullbackToBCF g) * star v := by
    let gre : C(UnitInterval, ℝ) := ⟨fun r => (g r).re, Complex.continuous_re.comp g.continuous⟩
    let gim : C(UnitInterval, ℝ) := ⟨fun r => (g r).im, Complex.continuous_im.comp g.continuous⟩
    have hsplit : g = realToComplexCM gre + Complex.I • realToComplexCM gim := by
      ext r
      change g r = ((g r).re : ℂ) + Complex.I * ((g r).im : ℂ)
      rw [mul_comm, Complex.re_add_im]
    rw [hsplit, map_add, map_smul, map_add, map_smul, map_add, map_smul,
      hreal gre, hreal gim, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  apply S.ext_of_mul_K
  change S.logCalculusOp f * S.K = (v * S₀.D.calculus f * star v) * S.K
  rw [S.logCalculusOp_mul_K]
  change S.intervalCalculus (weightedPullback f) = _
  rw [hint (weightedPullback f), pullbackToBCF_weightedPullback f, map_mul, ← hconj_mul]
  congr 1
  rw [S.K_eq_mul, hA, map_mul, map_sub, map_one, ← hconj_mul]
  congr 1
  rw [mul_sub, sub_mul, mul_one, hvR]

theorem unitaryExcitationRelativeData_D_calculus (S₀ : StandardModularData H)
    (u : H →L[ℂ] H)
    (huM : u ∈ S₀.M) (huL : star u * u = 1) (huR : u * star u = 1)
    (f : BoundedContinuousFunction ℝ ℂ) :
    (unitaryExcitationRelativeData S₀ u huM huL huR).D.calculus f = S₀.D.calculus f := by
  simpa only [unitaryExcitationRelativeData, star_one, one_mul, mul_one] using
    unitaryPairRelativeData_D_calculus S₀ u 1 huM huL huR (one_mem S₀.M) (by simp) (by simp) f

theorem arakiRelativeEntropy_unitaryPair_eq (S₀ : StandardModularData H)
    (u v : H →L[ℂ] H)
    (huM : u ∈ S₀.M) (huL : star u * u = 1) (huR : u * star u = 1)
    (hvM : v ∈ S₀.M) (hvL : star v * v = 1) (hvR : v * star v = 1) :
    arakiRelativeEntropy (unitaryPairRelativeData S₀ u v huM huL huR hvM hvL hvR) =
      arakiRelativeEntropy (unitaryExcitationRelativeData S₀ (star v * u)
        (mul_mem (star_mem hvM) huM)
        (by
          rw [star_mul, star_star]
          calc star u * v * (star v * u) = star u * (v * star v) * u := by noncomm_ring
            _ = 1 := by rw [hvR, mul_one, huL])
        (by
          rw [star_mul, star_star]
          calc star v * u * (star u * v) = star v * (u * star u) * v := by noncomm_ring
            _ = 1 := by rw [huR, mul_one, hvL])) := by
  unfold arakiRelativeEntropy
  refine iSup_congr fun M => congrArg ENNReal.ofReal ?_
  unfold arakiApprox
  rw [unitaryPairRelativeData_D_calculus, unitaryExcitationRelativeData_D_calculus]
  change (inner ℂ (u S₀.xi) ((v * S₀.D.calculus (arakiCutoff M) * star v) (u S₀.xi))).re =
    (inner ℂ ((star v * u) S₀.xi) (S₀.D.calculus (arakiCutoff M) ((star v * u) S₀.xi))).re
  congr 1
  change inner ℂ (u S₀.xi) (v (S₀.D.calculus (arakiCutoff M) ((star v) (u S₀.xi)))) = _
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
  rfl

end UnitaryExcitations

section UnitaryEquivInvariance

set_option backward.isDefEq.respectTransparency false

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def conjVonNeumannAlgebra (V : H ≃ₗᵢ[ℂ] H) (M : VonNeumannAlgebra H) :
    VonNeumannAlgebra H where
  carrier := V.conjStarAlgEquiv '' (M : Set (H →L[ℂ] H))
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, mul_mem ha hb, map_mul _ _ _⟩
  one_mem' := ⟨1, one_mem M, map_one _⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, add_mem ha hb, map_add _ _ _⟩
  zero_mem' := ⟨0, zero_mem M, map_zero _⟩
  algebraMap_mem' c :=
    ⟨algebraMap ℂ _ c, M.toStarSubalgebra.algebraMap_mem c, V.conjStarAlgEquiv.commutes c⟩
  star_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨star a, star_mem ha, map_star _ a⟩
  centralizer_centralizer' := by
    have hcent (S : Set (H →L[ℂ] H)) :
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
    change Set.centralizer (Set.centralizer (V.conjStarAlgEquiv '' (M : Set (H →L[ℂ] H)))) = _
    rw [← hcent, ← hcent]
    congr 1
    exact M.centralizer_centralizer

theorem mem_conjVonNeumannAlgebra_iff (V : H ≃ₗᵢ[ℂ] H) (M : VonNeumannAlgebra H)
    (a : H →L[ℂ] H) :
    a ∈ conjVonNeumannAlgebra V M ↔ V.conjStarAlgEquiv.symm a ∈ M := by
  change a ∈ V.conjStarAlgEquiv '' (M : Set (H →L[ℂ] H)) ↔ _
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [StarAlgEquiv.symm_apply_apply]
    exact hb
  · intro ha
    exact ⟨V.conjStarAlgEquiv.symm a, ha, V.conjStarAlgEquiv.apply_symm_apply a⟩

def conjRelativeData (V : H ≃ₗᵢ[ℂ] H) (S : RelativeCyclicSeparatingData H) :
    RelativeCyclicSeparatingData H where
  M := conjVonNeumannAlgebra V S.M
  phi := V S.phi
  psi := V S.psi
  norm_phi := (V.norm_map S.phi).trans S.norm_phi
  norm_psi := (V.norm_map S.psi).trans S.norm_psi
  cyclic_phi := by
    have hset : {h : H | ∃ a : H →L[ℂ] H, a ∈ conjVonNeumannAlgebra V S.M ∧ a (V S.phi) = h} =
        V '' {h : H | ∃ b : H →L[ℂ] H, b ∈ S.M ∧ b S.phi = h} := by
      ext h
      constructor
      · rintro ⟨a, ha, rfl⟩
        rw [mem_conjVonNeumannAlgebra_iff] at ha
        refine ⟨V.conjStarAlgEquiv.symm a S.phi, ⟨V.conjStarAlgEquiv.symm a, ha, rfl⟩, ?_⟩
        change V (V.symm (a (V S.phi))) = a (V S.phi)
        rw [V.apply_symm_apply]
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        refine ⟨V.conjStarAlgEquiv b,
          (mem_conjVonNeumannAlgebra_iff V S.M _).mpr
            (by simpa only [StarAlgEquiv.symm_apply_apply] using hb), ?_⟩
        change V (b (V.symm (V S.phi))) = V (b S.phi)
        rw [V.symm_apply_apply]
    rw [hset]
    exact V.surjective.denseRange.dense_image V.continuous S.cyclic_phi
  separating_phi := by
    intro a ha h0
    rw [mem_conjVonNeumannAlgebra_iff] at ha
    have hb0 : V.conjStarAlgEquiv.symm a S.phi = 0 := by
      change V.symm (a (V S.phi)) = 0
      rw [h0, map_zero]
    have hb := S.separating_phi (V.conjStarAlgEquiv.symm a) ha hb0
    have := congrArg V.conjStarAlgEquiv hb
    simpa only [StarAlgEquiv.apply_symm_apply, map_zero] using this
  cyclic_psi := by
    have hset : {h : H | ∃ a : H →L[ℂ] H, a ∈ conjVonNeumannAlgebra V S.M ∧ a (V S.psi) = h} =
        V '' {h : H | ∃ b : H →L[ℂ] H, b ∈ S.M ∧ b S.psi = h} := by
      ext h
      constructor
      · rintro ⟨a, ha, rfl⟩
        rw [mem_conjVonNeumannAlgebra_iff] at ha
        refine ⟨V.conjStarAlgEquiv.symm a S.psi, ⟨V.conjStarAlgEquiv.symm a, ha, rfl⟩, ?_⟩
        change V (V.symm (a (V S.psi))) = a (V S.psi)
        rw [V.apply_symm_apply]
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        refine ⟨V.conjStarAlgEquiv b,
          (mem_conjVonNeumannAlgebra_iff V S.M _).mpr
            (by simpa only [StarAlgEquiv.symm_apply_apply] using hb), ?_⟩
        change V (b (V.symm (V S.psi))) = V (b S.psi)
        rw [V.symm_apply_apply]
    rw [hset]
    exact V.surjective.denseRange.dense_image V.continuous S.cyclic_psi
  separating_psi := by
    intro a ha h0
    rw [mem_conjVonNeumannAlgebra_iff] at ha
    have hb0 : V.conjStarAlgEquiv.symm a S.psi = 0 := by
      change V.symm (a (V S.psi)) = 0
      rw [h0, map_zero]
    have hb := S.separating_psi (V.conjStarAlgEquiv.symm a) ha hb0
    have := congrArg V.conjStarAlgEquiv hb
    simpa only [StarAlgEquiv.apply_symm_apply, map_zero] using this

theorem conjRelativeData_D_calculus (V : H ≃ₗᵢ[ℂ] H) (S : RelativeCyclicSeparatingData H)
    (f : BoundedContinuousFunction ℝ ℂ) :
    (conjRelativeData V S).D.calculus f = V.conjStarAlgEquiv (S.D.calculus f) := by
  let SV := conjRelativeData V S
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let : SV.graph.HasOrthogonalProjection := SV.graph_hasProjection
  let : S.graph.HasOrthogonalProjection := S.graph_hasProjection
  have hgraph_iff (x y : H) :
      HilbertPair.pair x y ∈ SV.graph ↔ HilbertPair.pair (V.symm x) (V.symm y) ∈ S.graph := by
    rw [SV.graph_iff_closure, S.graph_iff_closure]
    let T : H × H ≃ₜ H × H := V.toHomeomorph.prodCongr V.toHomeomorph
    let Core := {p : H × H | ∃ b : H →L[ℂ] H, b ∈ S.M ∧ p = (b S.psi, (star b) S.phi)}
    let CoreV := {p : H × H | ∃ a : H →L[ℂ] H, a ∈ SV.M ∧ p = (a (V S.psi), (star a) (V S.phi))}
    have hcore : CoreV = T '' Core := by
      ext ⟨x', y'⟩
      constructor
      · rintro ⟨a, ha, hxy⟩
        have ha' : V.conjStarAlgEquiv.symm a ∈ S.M :=
          (mem_conjVonNeumannAlgebra_iff V S.M a).mp ha
        let b := V.conjStarAlgEquiv.symm a
        refine ⟨(b S.psi, (star b) S.phi), ⟨b, ha', rfl⟩, ?_⟩
        apply Prod.ext
        · change V (V.symm (a (V S.psi))) = x'
          rw [V.apply_symm_apply]
          exact (congrArg Prod.fst hxy).symm
        · change V ((star (V.conjStarAlgEquiv.symm a)) S.phi) = y'
          rw [← map_star]
          change V (V.symm ((star a) (V S.phi))) = y'
          rw [V.apply_symm_apply]
          exact (congrArg Prod.snd hxy).symm
      · rintro ⟨_, ⟨b, hb, rfl⟩, hxy⟩
        have hx' : V (b S.psi) = x' := congrArg Prod.fst hxy
        have hy' : V ((star b) S.phi) = y' := congrArg Prod.snd hxy
        refine ⟨V.conjStarAlgEquiv b,
          (mem_conjVonNeumannAlgebra_iff V S.M _).mpr
            (by simpa only [StarAlgEquiv.symm_apply_apply] using hb), ?_⟩
        apply Prod.ext
        · rw [← hx']
          change V (b S.psi) = V (b (V.symm (V S.psi)))
          rw [V.symm_apply_apply]
        · rw [← hy']
          change V ((star b) S.phi) = (star (V.conjStarAlgEquiv b)) (V S.phi)
          rw [← map_star]
          change V ((star b) S.phi) = V ((star b) (V.symm (V S.phi)))
          rw [V.symm_apply_apply]
    change (x, y) ∈ closure CoreV ↔ (V.symm x, V.symm y) ∈ closure Core
    rw [hcore, ← T.image_closure]
    constructor
    · rintro ⟨⟨a, b⟩, hab, hxy⟩
      have hx : V a = x := congrArg Prod.fst hxy
      have hy : V b = y := congrArg Prod.snd hxy
      rw [← hx, ← hy, V.symm_apply_apply, V.symm_apply_apply]
      exact hab
    · intro h
      exact ⟨(V.symm x, V.symm y), h, Prod.ext (V.apply_symm_apply x) (V.apply_symm_apply y)⟩
  have hA : SV.A = V.conjStarAlgEquiv S.A := by
    apply ContinuousLinearMap.ext
    intro x
    let ax : H := V (S.A (V.symm x))
    let cx : H := V (S.blockC (V.symm x))
    have hmem : HilbertPair.pair ax cx ∈ SV.graph := by
      rw [hgraph_iff]
      dsimp only [ax, cx]
      rw [V.symm_apply_apply, V.symm_apply_apply]
      have hp := Submodule.starProjection_apply_mem S.graph (HilbertPair.pair (V.symm x) 0)
      rw [S.projection_inl] at hp
      exact hp
    have horth : HilbertPair.pair (x - ax) (-cx) ∈ SV.graphᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro ⟨x', y'⟩ hp
      have hp' : HilbertPair.pair (V.symm x') (V.symm y') ∈ S.graph := (hgraph_iff x' y').mp hp
      have hsub := Submodule.sub_starProjection_mem_orthogonal (K := S.graph)
        (HilbertPair.pair (V.symm x) 0)
      rw [S.projection_inl] at hsub
      have h0 := (Submodule.mem_orthogonal S.graph _).mp hsub _ hp'
      change inner ℝ (V.symm x') (V.symm x - S.A (V.symm x)) +
        inner ℝ (V.symm y') (0 - S.blockC (V.symm x)) = 0 at h0
      change inner ℝ x' (x - ax) + inner ℝ y' (-cx) = 0
      have h1 : inner ℂ x' (x - ax) = inner ℂ (V.symm x') (V.symm x - S.A (V.symm x)) := by
        rw [← V.symm.inner_map_map, map_sub]
        dsimp only [ax]
        rw [V.symm_apply_apply]
      have h2 : inner ℂ y' (-cx) = inner ℂ (V.symm y') (0 - S.blockC (V.symm x)) := by
        rw [← V.symm.inner_map_map, map_neg, zero_sub]
        dsimp only [cx]
        rw [V.symm_apply_apply]
      change (inner ℂ x' (x - ax)).re + (inner ℂ y' (-cx)).re = 0
      rw [h1, h2]
      exact h0
    have hsplit : HilbertPair.pair x 0 =
        HilbertPair.pair ax cx + HilbertPair.pair (x - ax) (-cx) := by
      apply WithLp.ofLp_injective 2
      ext1
      · change x = ax + (x - ax); abel
      · change (0 : H) = cx + -cx; simp
    have hproj : SV.graph.starProjection (HilbertPair.pair x 0) = HilbertPair.pair ax cx := by
      rw [hsplit, map_add, SV.graph.starProjection_eq_self_iff.mpr hmem,
        SV.graph.starProjection_apply_eq_zero_iff.mpr horth, add_zero]
    exact congrArg (WithLp.fstL 2 ℝ H H) hproj
  have hcontV : Continuous (V.conjStarAlgEquiv : (H →L[ℂ] H) → (H →L[ℂ] H)) := by
    change Continuous (fun T : H →L[ℂ] H => (V : H →L[ℂ] H) * T * (V.symm : H →L[ℂ] H))
    exact (continuous_const.mul continuous_id).mul continuous_const
  have hreal : ∀ g : C(UnitInterval, ℝ),
      SV.intervalCalculus (realToComplexCM g) =
        V.conjStarAlgEquiv (S.intervalCalculus (realToComplexCM g)) := by
    have hcl : IsClosed {g : C(UnitInterval, ℝ) |
        SV.intervalCalculus (realToComplexCM g) =
          V.conjStarAlgEquiv (S.intervalCalculus (realToComplexCM g))} :=
      isClosed_eq (SV.intervalCalculus_continuous.comp realToComplexCM_continuous)
        (hcontV.comp (S.intervalCalculus_continuous.comp realToComplexCM_continuous))
    intro g
    induction g using ContinuousMap.induction_on_of_compact with
    | const c =>
      have hconst : realToComplexCM (ContinuousMap.const _ c) =
          (c : ℂ) • (1 : C(UnitInterval, ℂ)) := by ext t; simp [realToComplexCM]
      rw [hconst, map_smul, map_one, map_smul, map_one, map_smul, map_one]
    | id =>
      have hid : realToComplexCM (ContinuousMap.restrict UnitInterval (ContinuousMap.id ℝ)) =
          intervalCoordinate := by ext t; rfl
      rw [hid, SV.intervalCalculus_coordinate, S.intervalCalculus_coordinate, hA]
    | star_id =>
      simp only [star_trivial]
      have hid : realToComplexCM (ContinuousMap.restrict UnitInterval (ContinuousMap.id ℝ)) =
          intervalCoordinate := by ext t; rfl
      rw [hid, SV.intervalCalculus_coordinate, S.intervalCalculus_coordinate, hA]
    | add g₁ g₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, map_add, h₁, h₂]
    | mul g₁ g₂ h₁ h₂ =>
      rw [map_mul, map_mul, map_mul, map_mul, h₁, h₂]
    | frequently g hg =>
      have hmem : g ∈ closure {f : C(UnitInterval, ℝ) |
          SV.intervalCalculus (realToComplexCM f) =
            V.conjStarAlgEquiv (S.intervalCalculus (realToComplexCM f))} :=
        mem_closure_of_frequently_of_tendsto hg tendsto_id
      rwa [hcl.closure_eq] at hmem
  have hint (g : C(UnitInterval, ℂ)) :
      SV.intervalCalculus g = V.conjStarAlgEquiv (S.intervalCalculus g) := by
    let gre : C(UnitInterval, ℝ) := ⟨fun r => (g r).re, Complex.continuous_re.comp g.continuous⟩
    let gim : C(UnitInterval, ℝ) := ⟨fun r => (g r).im, Complex.continuous_im.comp g.continuous⟩
    have hsplit : g = realToComplexCM gre + Complex.I • realToComplexCM gim := by
      ext r
      change g r = ((g r).re : ℂ) + Complex.I * ((g r).im : ℂ)
      rw [mul_comm, Complex.re_add_im]
    rw [hsplit, map_add, map_smul, map_add, map_smul, map_add, map_smul, hreal gre, hreal gim]
  apply SV.ext_of_mul_K
  change SV.logCalculusOp f * SV.K = V.conjStarAlgEquiv (S.D.calculus f) * SV.K
  rw [SV.logCalculusOp_mul_K]
  have hKV : SV.K = V.conjStarAlgEquiv S.K := by
    rw [← SV.intervalCalculus_weight, ← S.intervalCalculus_weight, hint]
  rw [hKV, ← map_mul]
  change SV.intervalCalculus (weightedPullback f) = V.conjStarAlgEquiv (S.logCalculusOp f * S.K)
  rw [S.logCalculusOp_mul_K, hint]
  rfl

theorem arakiRelativeEntropy_conjRelativeData (V : H ≃ₗᵢ[ℂ] H)
    (S : RelativeCyclicSeparatingData H) :
    arakiRelativeEntropy (conjRelativeData V S) = arakiRelativeEntropy S := by
  unfold arakiRelativeEntropy
  refine iSup_congr fun M => congrArg ENNReal.ofReal ?_
  unfold arakiApprox
  rw [conjRelativeData_D_calculus]
  change (inner ℂ (V S.psi) (V (S.D.calculus (arakiCutoff M) (V.symm (V S.psi))))).re = _
  rw [V.symm_apply_apply, V.inner_map_map]

theorem arakiRelativeEntropy_eq_of_same_data {S₁ S₂ : RelativeCyclicSeparatingData H}
    (hM : S₁.M = S₂.M) (hphi : S₁.phi = S₂.phi) (hpsi : S₁.psi = S₂.psi) :
    arakiRelativeEntropy S₁ = arakiRelativeEntropy S₂ := by
  cases S₁; cases S₂; simp only at hM hphi hpsi; subst hM hphi hpsi; rfl

end UnitaryEquivInvariance

section BorelGeneratorFormula

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem proj_Icc_tendsto_self (E : BorelPVM H) (x : H) :
    Tendsto (fun n : ℕ => (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm x)
      atTop (𝓝 x) := by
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
      exact (indicator_of_mem hu (fun _ => (1 : ℂ))).symm) x
  rw [BorelPVM.offDiagOpB_one, _root_.one_apply_eq_self] at h
  refine h.congr fun n => ?_
  have hp := BorelPVM.offDiagOpB_proj_left_of E (fun _ => (1 : ℂ)) measurable_const
    (C := 1) (fun _ => by simp) (S := Icc (-(n : ℝ)) n) measurableSet_Icc
    ((measurable_const.indicator measurableSet_Icc).mul measurable_const)
    (fun u => by
      by_cases hu : u ∈ Icc (-(n : ℝ)) n
      · simp [indicator_of_mem hu]
      · simp [indicator_of_notMem hu])
  have heq : (fun u => (Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) u * 1) =
      fun u => (Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) u := by
    funext u; rw [mul_one]
  have hcongr := BorelPVM.offDiagOpB_congr E heq (C₁ := 1) (C₂ := 1)
    ((measurable_const.indicator measurableSet_Icc).mul measurable_const)
    (fun u => by
      by_cases hu : u ∈ Icc (-(n : ℝ)) n
      · simp [indicator_of_mem hu]
      · simp [indicator_of_notMem hu])
    (measurable_const.indicator measurableSet_Icc)
    (fun u => by
      by_cases hu : u ∈ Icc (-(n : ℝ)) n
      · simp [indicator_of_mem hu]
      · simp [indicator_of_notMem hu])
  have hp' := congrArg (fun T : H →L[ℂ] H => T x) (hcongr.symm.trans hp.symm)
  simpa only [BorelPVM.offDiagOpB_one, ContinuousLinearMap.comp_apply,
    _root_.one_apply_eq_self] using hp'

theorem halfGraph_integrable_and_integral_exp (E : BorelPVM H) {x y : H}
    (hxy : (x, y) ∈ (borelRealSpectralCalculus E).halfGraph) :
    Integrable (fun u : ℝ => Real.exp u) (BorelPVM.scalarPVMMeasureB E x) ∧
    (∫ u : ℝ, Real.exp u ∂(BorelPVM.scalarPVMMeasureB E x)) = ‖y‖ ^ 2 := by
  let μ := BorelPVM.scalarPVMMeasureB E x
  let D := borelRealSpectralCalculus E
  have hIcc (n : ℕ) :
      ∫ u : ℝ, (Icc (-(n : ℝ)) n).indicator (fun u => Real.exp u) u ∂μ =
        ‖(E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm y‖ ^ 2 := by
    have hpeq := halfGraph_proj_Icc_eq E hxy n
    let g : ℝ → ℂ := fun u =>
      (Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)) u * halfExponentialCutoff n u
    have hmg : Measurable g :=
      (measurable_const.indicator measurableSet_Icc).mul
        (halfExponentialCutoff n).continuous.measurable
    have hbg : ∀ u, ‖g u‖ ≤ ‖halfExponentialCutoff n‖ := fun u => by
      by_cases hu : u ∈ Icc (-(n : ℝ)) n
      · simp only [g, indicator_of_mem hu, one_mul]
        exact (halfExponentialCutoff n).norm_coe_le_norm u
      · simp only [g, indicator_of_notMem hu, zero_mul, norm_zero]
        exact norm_nonneg _
    have hop : (E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm
          (D.calculus (halfExponentialCutoff n) x) = BorelPVM.offDiagOpB E g hmg hbg x :=
      congrArg (fun T : H →L[ℂ] H => T x) (BorelPVM.offDiagOpB_proj_left_of E
        (halfExponentialCutoff n) (halfExponentialCutoff n).continuous.measurable
        (halfExponentialCutoff n).norm_coe_le_norm measurableSet_Icc hmg hbg)
    have hsq := BorelPVM.norm_offDiagOpB_apply_sq E g hmg hbg x
    rw [← hop, ← hpeq] at hsq
    have hfun : (fun u => ‖g u‖ ^ 2) =
        fun u => (Icc (-(n : ℝ)) n).indicator (fun u => Real.exp u) u := by
      funext u
      by_cases hu : u ∈ Icc (-(n : ℝ)) n
      · simp only [g, indicator_of_mem hu, one_mul]
        change ‖(Real.exp (min (n : ℝ) u / 2) : ℂ)‖ ^ 2 = Real.exp u
        rw [min_eq_right hu.2, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          sq, ← Real.exp_add, add_halves]
      · simp [g, indicator_of_notMem hu]
    rw [hfun] at hsq
    exact hsq.symm
  have hmono : Monotone (fun n : ℕ => fun u : ℝ =>
      ENNReal.ofReal ((Icc (-(n : ℝ)) n).indicator (fun u => Real.exp u) u)) := by
    intro m n hmn u
    apply ENNReal.ofReal_le_ofReal
    by_cases hm : u ∈ Icc (-(m : ℝ)) m
    · have hn : u ∈ Icc (-(n : ℝ)) n :=
        ⟨by linarith [Nat.cast_le (α := ℝ).mpr hmn, hm.1],
         hm.2.trans (Nat.cast_le.mpr hmn)⟩
      rw [indicator_of_mem hm, indicator_of_mem hn]
    · rw [indicator_of_notMem hm]
      by_cases hn : u ∈ Icc (-(n : ℝ)) n
      · rw [indicator_of_mem hn]; exact (Real.exp_pos u).le
      · rw [indicator_of_notMem hn]
  have hmeas : ∀ n : ℕ, Measurable (fun u : ℝ =>
      ENNReal.ofReal ((Icc (-(n : ℝ)) n).indicator (fun u => Real.exp u) u)) := fun n =>
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.indicator measurableSet_Icc)
  have hsup : (fun u : ℝ => ENNReal.ofReal (Real.exp u)) =
      fun u => ⨆ n : ℕ, ENNReal.ofReal ((Icc (-(n : ℝ)) n).indicator (fun u => Real.exp u) u) := by
    funext u
    apply le_antisymm
    · obtain ⟨N, hN⟩ := exists_nat_ge |u|
      have hu : u ∈ Icc (-(N : ℝ)) N := abs_le.mp hN
      refine le_trans ?_ (le_iSup (fun n : ℕ =>
        ENNReal.ofReal ((Icc (-(n : ℝ)) n).indicator (fun u => Real.exp u) u)) N)
      rw [indicator_of_mem hu]
    · refine iSup_le fun n => ENNReal.ofReal_le_ofReal ?_
      by_cases hu : u ∈ Icc (-(n : ℝ)) n
      · rw [indicator_of_mem hu]
      · rw [indicator_of_notMem hu]; exact (Real.exp_pos u).le
  have hint_n (n : ℕ) :
      Integrable (fun u : ℝ => (Icc (-(n : ℝ)) n).indicator (fun u => Real.exp u) u) μ := by
    refine (integrable_const (Real.exp (n : ℝ))).mono'
      (Real.continuous_exp.measurable.indicator measurableSet_Icc).aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    by_cases hu : u ∈ Icc (-(n : ℝ)) n
    · rw [indicator_of_mem hu, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr hu.2
    · rw [indicator_of_notMem hu, norm_zero]
      exact (Real.exp_pos _).le
  have hl_n (n : ℕ) :
      ∫⁻ u, ENNReal.ofReal ((Icc (-(n : ℝ)) n).indicator (fun u => Real.exp u) u) ∂μ =
        ENNReal.ofReal (‖(E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm y‖ ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_n n) (ae_of_all _ fun u => by
      dsimp only
      by_cases hu : u ∈ Icc (-(n : ℝ)) n
      · simp [indicator_of_mem hu, (Real.exp_pos u).le]
      · simp [indicator_of_notMem hu]), hIcc n]
  have hlin : ∫⁻ u, ENNReal.ofReal (Real.exp u) ∂μ = ENNReal.ofReal (‖y‖ ^ 2) := by
    rw [hsup, lintegral_iSup hmeas hmono]
    simp_rw [hl_n]
    have ht : Tendsto (fun n : ℕ =>
        ENNReal.ofReal (‖(E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm y‖ ^ 2))
        atTop (𝓝 (ENNReal.ofReal (‖y‖ ^ 2))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (((proj_Icc_tendsto_self E y).norm).pow 2)
    have hmon_val : Monotone (fun n : ℕ =>
        ENNReal.ofReal (‖(E.proj (Icc (-(n : ℝ)) n) measurableSet_Icc).toClm y‖ ^ 2)) := by
      intro m n hmn
      dsimp only
      rw [← hl_n m, ← hl_n n]
      exact lintegral_mono (hmono hmn)
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmon_val) ht
  have hint : Integrable (fun u : ℝ => Real.exp u) μ := by
    refine ⟨Real.continuous_exp.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hfun : (fun u : ℝ => ‖Real.exp u‖ₑ) = fun u => ENNReal.ofReal (Real.exp u) := by
      funext u
      rw [Real.eNorm_eq_ofReal (Real.exp_pos u).le]
    rw [hfun, hlin]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have heq := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun u => (Real.exp_pos u).le)
  rw [hlin] at heq
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun u => (Real.exp_pos u).le) (sq_nonneg ‖y‖)).mp heq

theorem arakiRelativeEntropy_unitary_eq_neg_integral
    (S₀ : StandardModularData H) (E : BorelPVM H)
    (hSD : S₀.D = borelRealSpectralCalculus E)
    (u : H →L[ℂ] H) (huM : u ∈ S₀.M) (huL : star u * u = 1) (huR : u * star u = 1)
    (hint : Integrable (fun t : ℝ => t) (BorelPVM.scalarPVMMeasureB E (u S₀.xi))) :
    0 ≤ -(∫ t : ℝ, t ∂(BorelPVM.scalarPVMMeasureB E (u S₀.xi))) ∧
    arakiRelativeEntropy (unitaryExcitationRelativeData S₀ u huM huL huR) =
      ENNReal.ofReal (-(∫ t : ℝ, t ∂(BorelPVM.scalarPVMMeasureB E (u S₀.xi)))) ∧
    arakiRelativeEntropy (unitaryExcitationRelativeData S₀ u huM huL huR) < ⊤ := by
  let S := unitaryExcitationRelativeData S₀ u huM huL huR
  let ψ : H := u S₀.xi
  let μ := BorelPVM.scalarPVMMeasureB E ψ
  have hhg : (ψ, S₀.J ((star u) S₀.xi)) ∈ (borelRealSpectralCalculus E).halfGraph := by
    rw [← hSD]
    exact S₀.core_halfGraph u huM
  obtain ⟨hexp_int, hexp_val⟩ := halfGraph_integrable_and_integral_exp E hhg
  have hnorm_y : ‖S₀.J ((star u) S₀.xi)‖ ^ 2 = 1 := by
    rw [S₀.J.norm_map, norm_unitary_apply (u := star u) (by rwa [star_star]), S₀.norm_xi]
    norm_num
  rw [hnorm_y] at hexp_val
  have hconst_val : ∫ _t : ℝ, (1 : ℝ) ∂μ = 1 := by
    rw [integral_const, smul_eq_mul, mul_one, Measure.real, BorelPVM.scalarPVMMeasureB_univ,
      norm_unitary_apply huL, S₀.norm_xi, mul_one, ENNReal.toReal_ofReal zero_le_one]
  have hsub1 : Integrable (fun t : ℝ => Real.exp t - 1) μ :=
    hexp_int.sub (integrable_const (1 : ℝ))
  have hklein_int : Integrable kleinFn μ := hsub1.sub hint
  have hklein_val : ∫ t : ℝ, kleinFn t ∂μ = -(∫ t : ℝ, t ∂μ) := by
    unfold kleinFn
    rw [integral_sub hsub1 hint, integral_sub hexp_int (integrable_const 1),
      hexp_val, hconst_val, sub_self, zero_sub]
  have happrox (M : ℕ) : arakiApprox S M = ∫ t : ℝ, min (M : ℝ) (kleinFn t) ∂μ := by
    unfold arakiApprox
    change (inner ℂ ψ (S.D.calculus (arakiCutoff M) ψ)).re = _
    rw [unitaryExcitationRelativeData_D_calculus, hSD]
    change (inner ℂ ψ (BorelPVM.offDiagOpB E (arakiCutoff M)
      (arakiCutoff M).continuous.measurable (arakiCutoff M).norm_coe_le_norm ψ)).re = _
    rw [BorelPVM.offDiagOpB_inner, BorelPVM.offDiagIntegralB_self]
    have hfun : (fun t : ℝ => (arakiCutoff M t : ℂ)) =
        fun t => ((min (M : ℝ) (kleinFn t) : ℝ) : ℂ) := rfl
    rw [hfun, integral_complex_ofReal, Complex.ofReal_re]
  have htend : Tendsto (fun M : ℕ => arakiApprox S M) atTop (𝓝 (-(∫ t : ℝ, t ∂μ))) := by
    rw [← hklein_val]
    simp_rw [happrox]
    refine tendsto_integral_of_dominated_convergence kleinFn
      (fun M => (continuous_const.min (by unfold kleinFn; fun_prop)).aestronglyMeasurable)
      hklein_int
      (fun M => ae_of_all _ fun t => by
        rw [Real.norm_of_nonneg (le_min (Nat.cast_nonneg M) (kleinFn_nonneg t))]
        exact min_le_right _ _)
      (ae_of_all _ fun t => by
        obtain ⟨N, hN⟩ := exists_nat_ge (kleinFn t)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with M hM
        exact (min_eq_right (hN.trans (Nat.cast_le.mpr hM))).symm)
  have hnn : 0 ≤ -(∫ t : ℝ, t ∂μ) :=
    ge_of_tendsto htend (Eventually.of_forall (arakiApprox_nonneg S))
  have hsup : arakiRelativeEntropy S = ENNReal.ofReal (-(∫ t : ℝ, t ∂μ)) := by
    have hmon : Monotone (fun M : ℕ => ENNReal.ofReal (arakiApprox S M)) := fun M N hMN =>
      ENNReal.ofReal_le_ofReal (arakiApprox_mono S hMN)
    have htE : Tendsto (fun M : ℕ => ENNReal.ofReal (arakiApprox S M)) atTop
        (𝓝 (ENNReal.ofReal (-(∫ t : ℝ, t ∂μ)))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp htend
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmon) htE
  exact ⟨hnn, hsup, hsup.symm ▸ ENNReal.ofReal_lt_top⟩

theorem arakiRelativeEntropy_unitary_eq_neg_generator_inner
    (S₀ : StandardModularData H) (E : BorelPVM H)
    (hSD : S₀.D = borelRealSpectralCalculus E)
    (u : H →L[ℂ] H) (huM : u ∈ S₀.M) (huL : star u * u = 1) (huR : u * star u = 1)
    (hdom : u S₀.xi ∈ (BorelPVM.stoneGroupB E).generator.domain) :
    0 ≤ -(inner ℂ (u S₀.xi) ((BorelPVM.stoneGroupB E).generator.toFun ⟨u S₀.xi, hdom⟩)).re ∧
    arakiRelativeEntropy (unitaryExcitationRelativeData S₀ u huM huL huR) =
      ENNReal.ofReal
        (-(inner ℂ (u S₀.xi) ((BorelPVM.stoneGroupB E).generator.toFun ⟨u S₀.xi, hdom⟩)).re) ∧
    arakiRelativeEntropy (unitaryExcitationRelativeData S₀ u huM huL huR) < ⊤ := by
  let ψ : H := u S₀.xi
  have hsq : Integrable (fun t : ℝ => t ^ 2) (BorelPVM.scalarPVMMeasureB E ψ) :=
    (BorelPVM.generator_stoneGroupB_domain E ψ).mp hdom
  have hunb : ψ ∈ BorelPVM.unbDomainB E PhysProof.idℂ :=
    (BorelPVM.mem_unbDomainB_idℂ_iff E ψ).mpr hsq
  have hintC : Integrable PhysProof.idℂ (BorelPVM.scalarPVMMeasureB E ψ) :=
    BorelPVM.integrable_of_mem_unbDomainB E PhysProof.idℂ PhysProof.idℂ_measurable hunb
  have hintR : Integrable (fun t : ℝ => t) (BorelPVM.scalarPVMMeasureB E ψ) := by
    have := Complex.reCLM.integrable_comp hintC
    simpa [Function.comp_def, PhysProof.idℂ] using this
  have hgen : (BorelPVM.stoneGroupB E).generator.toFun ⟨ψ, hdom⟩ =
      BorelPVM.unbOpB E PhysProof.idℂ PhysProof.idℂ_measurable ψ :=
    BorelPVM.generator_stoneGroupB_apply E hdom hunb
  have hinner : (inner ℂ ψ ((BorelPVM.stoneGroupB E).generator.toFun ⟨ψ, hdom⟩)).re =
      ∫ t : ℝ, t ∂(BorelPVM.scalarPVMMeasureB E ψ) := by
    rw [hgen, BorelPVM.inner_unbOpB_self E PhysProof.idℂ PhysProof.idℂ_measurable hunb]
    change (∫ t : ℝ, (t : ℂ) ∂(BorelPVM.scalarPVMMeasureB E ψ)).re = _
    rw [integral_complex_ofReal, Complex.ofReal_re]
  rw [hinner]
  exact arakiRelativeEntropy_unitary_eq_neg_integral S₀ E hSD u huM huL huR hintR

theorem mem_generator_domain_and_moment_of_second_diff_tendsto
    (E : BorelPVM H) {x : H} (hx1 : ‖x‖ = 1) {L : ℝ} {d0 : ℂ}
    (h2 : Tendsto (fun t : ℝ =>
        (2 - 2 * (inner ℂ x (((BorelPVM.stoneGroupB E).U t).toClm x)).re) / t ^ 2)
      (𝓝[≠] 0) (𝓝 L))
    (hd : HasDerivAt (fun t : ℝ => inner ℂ x (((BorelPVM.stoneGroupB E).U t).toClm x)) d0 0) :
    ∃ hdom : x ∈ (BorelPVM.stoneGroupB E).generator.domain,
      Integrable (fun s : ℝ => s) (BorelPVM.scalarPVMMeasureB E x) ∧
      inner ℂ x ((BorelPVM.stoneGroupB E).generator.toFun ⟨x, hdom⟩) =
        ((∫ s : ℝ, s ∂(BorelPVM.scalarPVMMeasureB E x) : ℝ) : ℂ) ∧
      -(∫ s : ℝ, s ∂(BorelPVM.scalarPVMMeasureB E x)) = -d0.im := by
  let μ := BorelPVM.scalarPVMMeasureB E x
  let tn : ℕ → ℝ := fun n => (1 : ℝ) / ((n : ℝ) + 1)
  have htn : Tendsto tn atTop (𝓝[≠] 0) := BorelPVM.tendsto_one_div_add_one_nhdsWithin
  have hnorm_eq (t : ℝ) (ht : t ≠ 0) :
      ∫ s : ℝ, ‖PhysProof.stoneQuotFun t s‖ ^ 2 ∂μ =
        (2 - 2 * (inner ℂ x (((BorelPVM.stoneGroupB E).U t).toClm x)).re) / t ^ 2 := by
    rw [← BorelPVM.norm_offDiagOpB_apply_sq E (PhysProof.stoneQuotFun t)
      (BorelPVM.stoneQuotFun_measurable t) (BorelPVM.stoneQuotFun_norm_le_two_mul t) x,
      ← BorelPVM.stoneGroupB_diffQuot_eq_offDiagOpB]
    rw [norm_smul, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
      mul_one, mul_pow, inv_pow, sq_abs, ← div_eq_inv_mul]
    congr 1
    rw [norm_sub_sq (𝕜 := ℂ), ((BorelPVM.stoneGroupB E).U t).norm_apply, hx1]
    have hsym : (inner ℂ (((BorelPVM.stoneGroupB E).U t).toClm x) x).re =
        (inner ℂ x (((BorelPVM.stoneGroupB E).U t).toClm x)).re :=
      inner_re_symm (𝕜 := ℂ) _ _
    simp only [RCLike.re_to_complex, hsym]
    ring
  have hseq : Tendsto (fun n : ℕ => ∫ s : ℝ, ‖PhysProof.stoneQuotFun (tn n) s‖ ^ 2 ∂μ)
      atTop (𝓝 L) := by
    refine (h2.comp htn).congr fun n => ?_
    exact (hnorm_eq (tn n) (by dsimp [tn]; positivity)).symm
  have hGint (n : ℕ) : Integrable (fun s : ℝ => ‖PhysProof.stoneQuotFun (tn n) s‖ ^ 2) μ :=
    BorelPVM.mem_unbDomainB_of_bounded E (BorelPVM.stoneQuotFun_measurable (tn n))
      (BorelPVM.stoneQuotFun_norm_le_two_mul (tn n)) x
  have hev : ∀ᶠ n : ℕ in atTop,
      ∫ s : ℝ, ‖PhysProof.stoneQuotFun (tn n) s‖ ^ 2 ∂μ ≤ L + 1 :=
    hseq.eventually (eventually_le_nhds (lt_add_one L))
  have hsq : Integrable (fun s : ℝ => s ^ 2) μ := by
    refine integrable_of_tendsto (G := fun n s => ‖PhysProof.stoneQuotFun (tn n) s‖ ^ 2) ?_
      (fun n => (hGint n).aestronglyMeasurable) ?_
    · exact Eventually.of_forall fun s => by
        have h := ((PhysProof.stoneQuotFun_tendsto s).comp htn).norm.pow 2
        simpa [PhysProof.idℂ, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h
    · have hle : ∀ᶠ n : ℕ in atTop,
          ∫⁻ s, ‖‖PhysProof.stoneQuotFun (tn n) s‖ ^ 2‖ₑ ∂μ ≤ ENNReal.ofReal (L + 1) := by
        filter_upwards [hev] with n hn
        rw [← ofReal_integral_norm_eq_lintegral_eNorm (hGint n)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hfun : (fun s => ‖‖PhysProof.stoneQuotFun (tn n) s‖ ^ 2‖) =
            fun s => ‖PhysProof.stoneQuotFun (tn n) s‖ ^ 2 := by
          funext s; rw [Real.norm_of_nonneg (sq_nonneg _)]
        rw [hfun]
        exact hn
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (Filter.liminf_le_of_frequently_le' hle.frequently)
  have hdom : x ∈ (BorelPVM.stoneGroupB E).generator.domain :=
    (BorelPVM.generator_stoneGroupB_domain E x).mpr hsq
  have hunb : x ∈ BorelPVM.unbDomainB E PhysProof.idℂ :=
    (BorelPVM.mem_unbDomainB_idℂ_iff E x).mpr hsq
  have hintC : Integrable PhysProof.idℂ μ :=
    BorelPVM.integrable_of_mem_unbDomainB E PhysProof.idℂ PhysProof.idℂ_measurable hunb
  have hintR : Integrable (fun s : ℝ => s) μ := by
    have := Complex.reCLM.integrable_comp hintC
    simpa [Function.comp_def, PhysProof.idℂ] using this
  have hgen_inner : inner ℂ x ((BorelPVM.stoneGroupB E).generator.toFun ⟨x, hdom⟩) =
      ((∫ s : ℝ, s ∂μ : ℝ) : ℂ) := by
    rw [BorelPVM.generator_stoneGroupB_apply E hdom hunb,
      BorelPVM.inner_unbOpB_self E PhysProof.idℂ PhysProof.idℂ_measurable hunb]
    exact integral_complex_ofReal
  have horb := ((BorelPVM.stoneGroupB E).hasDerivAt_orbit ⟨x, hdom⟩ 0)
  have horb' : HasDerivAt (fun t : ℝ => ((BorelPVM.stoneGroupB E).U t).toClm x)
      (Complex.I • (BorelPVM.stoneGroupB E).generator.toFun ⟨x, hdom⟩) 0 := by
    rw [(BorelPVM.stoneGroupB E).map_zero] at horb
    exact horb
  have hinner_d : HasDerivAt
      (fun t : ℝ => inner ℂ x (((BorelPVM.stoneGroupB E).U t).toClm x))
      (Complex.I * ((∫ s : ℝ, s ∂μ : ℝ) : ℂ)) 0 := by
    have h1 := ((innerSL ℂ x).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 horb'
    refine h1.congr_deriv ?_
    change inner ℂ x (Complex.I • (BorelPVM.stoneGroupB E).generator.toFun ⟨x, hdom⟩) = _
    rw [inner_smul_right, hgen_inner]
  have hd_eq : d0 = Complex.I * ((∫ s : ℝ, s ∂μ : ℝ) : ℂ) := hd.unique hinner_d
  have him : d0.im = ∫ s : ℝ, s ∂μ := by
    rw [hd_eq]
    simp
  exact ⟨hdom, hintR, hgen_inner, by linarith⟩

end BorelGeneratorFormula

section AlgebraicFirstLaw

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem first_law_of_arakiRelativeEntropy
    (S : ℝ → RelativeCyclicSeparatingData H) {d' : ℝ}
    (h0 : ∀ a : H →L[ℂ] H, a ∈ (S 0).M →
      inner ℂ (S 0).psi (a (S 0).psi) = inner ℂ (S 0).phi (a (S 0).phi))
    (hd : HasDerivAt (fun ε : ℝ => (arakiRelativeEntropy (S ε)).toReal) d' 0) :
    (arakiRelativeEntropy (S 0)).toReal = 0 ∧ d' = 0 := by
  have hz : arakiRelativeEntropy (S 0) = 0 := (arakiRelativeEntropy_eq_zero_iff (S 0)).mpr h0
  have hzR : (arakiRelativeEntropy (S 0)).toReal = 0 := by rw [hz, ENNReal.toReal_zero]
  have hmin : IsLocalMin (fun ε : ℝ => (arakiRelativeEntropy (S ε)).toReal) 0 := by
    refine Filter.Eventually.of_forall fun ε => ?_
    dsimp only
    rw [hzR]
    exact ENNReal.toReal_nonneg
  exact ⟨hzR, hmin.hasDerivAt_eq_zero hd⟩

theorem modular_casini_bekenstein_and_first_law
    (S : ℝ → RelativeCyclicSeparatingData H) (ΔK ΔS : ℝ → ℝ) {K' S' : ℝ}
    (hfin : ∀ ε : ℝ, arakiRelativeEntropy (S ε) < ⊤)
    (hrel : ∀ ε : ℝ, (arakiRelativeEntropy (S ε)).toReal = ΔK ε - ΔS ε)
    (h0 : ∀ a : H →L[ℂ] H, a ∈ (S 0).M →
      inner ℂ (S 0).psi (a (S 0).psi) = inner ℂ (S 0).phi (a (S 0).phi))
    (hK : HasDerivAt ΔK K' 0) (hS : HasDerivAt ΔS S' 0) :
    (∀ ε : ℝ, ΔS ε ≤ ΔK ε) ∧
    (∀ ε : ℝ, ΔS ε = ΔK ε ↔
      ∀ a : H →L[ℂ] H, a ∈ (S ε).M →
        inner ℂ (S ε).psi (a (S ε).psi) = inner ℂ (S ε).phi (a (S ε).phi)) ∧
    S' = K' := by
  have hle : ∀ ε : ℝ, ΔS ε ≤ ΔK ε := fun ε => by
    have hnn : 0 ≤ (arakiRelativeEntropy (S ε)).toReal := ENNReal.toReal_nonneg
    linarith [hrel ε]
  have heq : ∀ ε : ℝ, ΔS ε = ΔK ε ↔
      ∀ a : H →L[ℂ] H, a ∈ (S ε).M →
        inner ℂ (S ε).psi (a (S ε).psi) = inner ℂ (S ε).phi (a (S ε).phi) := fun ε => by
    rw [← arakiRelativeEntropy_eq_zero_iff (S ε)]
    constructor
    · intro h
      have h0r : (arakiRelativeEntropy (S ε)).toReal = 0 := by linarith [hrel ε]
      exact (ENNReal.toReal_eq_zero_iff (arakiRelativeEntropy (S ε))).mp h0r |>.resolve_right
        (hfin ε).ne
    · intro h
      have h0r : (arakiRelativeEntropy (S ε)).toReal = 0 := by rw [h, ENNReal.toReal_zero]
      linarith [hrel ε]
  have hd : HasDerivAt (fun ε : ℝ => (arakiRelativeEntropy (S ε)).toReal) (K' - S') 0 := by
    have hfun : (fun ε : ℝ => (arakiRelativeEntropy (S ε)).toReal) = fun ε => ΔK ε - ΔS ε :=
      funext hrel
    rw [hfun]
    exact hK.sub hS
  have hd0 := (first_law_of_arakiRelativeEntropy S h0 hd).2
  exact ⟨hle, heq, by linarith⟩

theorem gibbsState_posDef {d : Type u} [Fintype d] [DecidableEq d] [Nonempty d]
    (β : ℝ) (H : HermitianMat d ℂ) :
    (QuantumLandauerErasure.gibbsState β H).M.mat.PosDef := by
  change (((QuantumLandauerErasure.partitionFunction β H)⁻¹ : ℝ) •
    ((-β) • H).exp).mat.PosDef
  rw [HermitianMat.mat_smul, HermitianMat.exp, HermitianMat.cfc_mat_eq]
  have hdiag : (Matrix.diagonal (fun i : d =>
      ((Real.exp (((-β) • H).H.eigenvalues i) : ℝ) : ℂ))).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    exact Complex.zero_lt_real.mpr (Real.exp_pos _)
  have hexp := posDef_conj_unitary hdiag ((-β) • H).H.eigenvectorUnitary
  simpa only [Complex.real_smul] using
    posDef_smul hexp (inv_pos.mpr (QuantumLandauerErasure.partitionFunction_pos β H))

theorem finite_gibbs_araki_first_law_bridge {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (β : ℝ) (H : HermitianMat d ℂ) (ρ : ℝ → MState d)
    (hpos : ∀ ε : ℝ, (ρ ε).M.mat.PosDef)
    (h0 : ρ 0 = QuantumLandauerErasure.gibbsState β H)
    {S' E' : ℝ}
    (hS : HasDerivAt (fun ε : ℝ => Sᵥₙ (ρ ε)) S' 0)
    (hE : HasDerivAt (fun ε : ℝ => (ρ ε).exp_val H) E' 0) :
    let σ := QuantumLandauerErasure.gibbsState β H
    let hσ : σ.M.mat.PosDef := gibbsState_posDef β H
    let S : ℝ → RelativeCyclicSeparatingData (HS d) :=
      fun ε => finiteRelativeData (ρ ε) σ (hpos ε) hσ
    (∀ ε : ℝ, arakiRelativeEntropy (S ε) < ⊤) ∧
    (∀ ε : ℝ, (arakiRelativeEntropy (S ε)).toReal =
      β * ((ρ ε).exp_val H - σ.exp_val H) - (Sᵥₙ (ρ ε) - Sᵥₙ σ)) ∧
    S' = β * E' := by
  intro σ hσ S
  have hval (ε : ℝ) : arakiRelativeEntropy (S ε) =
      ENNReal.ofReal (β * ((ρ ε).exp_val H - σ.exp_val H) - (Sᵥₙ (ρ ε) - Sᵥₙ σ)) := by
    rw [arakiRelativeEntropy_eq_qRelativeEnt (ρ ε) σ (hpos ε) hσ]
    have hker : σ.M.ker ≤ (ρ ε).M.ker := by
      rw [QuantumLandauerErasure.gibbsState_ker β H]
      exact bot_le
    unfold qRelativeEnt
    rw [ite_eq_left hker]
    exact congrArg ENNReal.ofReal
      (HolographicEntropy.casini_bekenstein_from_relative_entropy β H (ρ ε)).1
  have hfin (ε : ℝ) : arakiRelativeEntropy (S ε) < ⊤ := by
    rw [hval ε]
    exact ENNReal.ofReal_lt_top
  have hreal (ε : ℝ) : (arakiRelativeEntropy (S ε)).toReal =
      β * ((ρ ε).exp_val H - σ.exp_val H) - (Sᵥₙ (ρ ε) - Sᵥₙ σ) := by
    rw [hval ε, ENNReal.toReal_ofReal]
    have hcb := (HolographicEntropy.casini_bekenstein_from_relative_entropy β H (ρ ε)).2.1
    linarith
  have hsame : ∀ a : HS d →L[ℂ] HS d, a ∈ (S 0).M →
      inner ℂ (S 0).psi (a (S 0).psi) = inner ℂ (S 0).phi (a (S 0).phi) := by
    intro a _
    change inner ℂ (ofMat (ρ 0).M.sqrt.mat) (a (ofMat (ρ 0).M.sqrt.mat)) =
      inner ℂ (ofMat σ.M.sqrt.mat) (a (ofMat σ.M.sqrt.mat))
    rw [h0]
  have hK : HasDerivAt (fun ε : ℝ => β * ((ρ ε).exp_val H - σ.exp_val H)) (β * E') 0 :=
    (hE.sub_const (σ.exp_val H)).const_mul β
  have hΔS : HasDerivAt (fun ε : ℝ => Sᵥₙ (ρ ε) - Sᵥₙ σ) S' 0 := hS.sub_const (Sᵥₙ σ)
  have hfl := (modular_casini_bekenstein_and_first_law S
    (fun ε => β * ((ρ ε).exp_val H - σ.exp_val H))
    (fun ε => Sᵥₙ (ρ ε) - Sᵥₙ σ) hfin hreal hsame hK hΔS).2.2
  exact ⟨hfin, hreal, hfl⟩

end AlgebraicFirstLaw

assert_pure_kernel unitaryPairRelativeData
assert_pure_kernel unitaryExcitationRelativeData
assert_pure_kernel unitaryPairRelativeData_D_calculus
assert_pure_kernel unitaryExcitationRelativeData_D_calculus
assert_pure_kernel arakiRelativeEntropy_unitaryPair_eq
assert_pure_kernel conjVonNeumannAlgebra
assert_pure_kernel conjRelativeData
assert_pure_kernel conjRelativeData_D_calculus
assert_pure_kernel arakiRelativeEntropy_conjRelativeData
assert_pure_kernel halfGraph_integrable_and_integral_exp
assert_pure_kernel arakiRelativeEntropy_unitary_eq_neg_integral
assert_pure_kernel arakiRelativeEntropy_unitary_eq_neg_generator_inner
assert_pure_kernel mem_generator_domain_and_moment_of_second_diff_tendsto
assert_pure_kernel first_law_of_arakiRelativeEntropy
assert_pure_kernel modular_casini_bekenstein_and_first_law
assert_pure_kernel gibbsState_posDef
assert_pure_kernel finite_gibbs_araki_first_law_bridge

assert_statement_coupled unitaryPairRelativeData_D_calculus
  [unitaryPairRelativeData, StandardModularData]
assert_statement_coupled arakiRelativeEntropy_unitaryPair_eq
  [arakiRelativeEntropy, unitaryPairRelativeData, unitaryExcitationRelativeData]
assert_statement_coupled arakiRelativeEntropy_conjRelativeData
  [arakiRelativeEntropy, conjRelativeData]
assert_statement_coupled arakiRelativeEntropy_unitary_eq_neg_integral
  [arakiRelativeEntropy, unitaryExcitationRelativeData, borelRealSpectralCalculus]
assert_statement_coupled arakiRelativeEntropy_unitary_eq_neg_generator_inner
  [arakiRelativeEntropy, unitaryExcitationRelativeData, BorelPVM.stoneGroupB]
assert_statement_coupled first_law_of_arakiRelativeEntropy
  [arakiRelativeEntropy, RelativeCyclicSeparatingData]
assert_statement_coupled modular_casini_bekenstein_and_first_law
  [arakiRelativeEntropy, RelativeCyclicSeparatingData]
assert_statement_coupled finite_gibbs_araki_first_law_bridge
  [arakiRelativeEntropy, finiteRelativeData, QuantumLandauerErasure.gibbsState]

end

end PhysProof.Physics.QFT.Axioms.ModularRelativeEntropy
