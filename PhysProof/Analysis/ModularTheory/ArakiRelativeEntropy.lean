import PhysProof.Analysis.ModularTheory.CanonicalTomita
import PhysProof.Analysis.ModularTheory.FiniteGNSBridge
import PhysProof.QuantumInfo.Relative
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel

/-! Araki Relative Entropy — Faithful states: relative Tomita graph, Klein bound, zero iff equal; -⟨ψ, log Δ ψ⟩ for bounded spectral support and invertible finite-dim matrices; finiteness not proved; positive witnesses finite-dim. -/

namespace PhysProof.Analysis.ModularTheory.ArakiRelativeEntropy

open Filter MeasureTheory Set Topology
open PhysProof.ModularTheory.BoundedRecovery
open PhysProof.Analysis.ModularTheory.FiniteGNSBridge
open scoped BigOperators Matrix ComplexConjugate ComplexOrder RealInnerProductSpace

noncomputable section

universe u

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure RelativeCyclicSeparatingData (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  M : VonNeumannAlgebra H
  phi : H
  psi : H
  norm_phi : ‖phi‖ = 1
  norm_psi : ‖psi‖ = 1
  cyclic_phi : Dense {h : H | ∃ a : H →L[ℂ] H, a ∈ M ∧ a phi = h}
  separating_phi : ∀ a : H →L[ℂ] H, a ∈ M → a phi = 0 → a = 0
  cyclic_psi : Dense {h : H | ∃ a : H →L[ℂ] H, a ∈ M ∧ a psi = h}
  separating_psi : ∀ a : H →L[ℂ] H, a ∈ M → a psi = 0 → a = 0

section RelativeTomita

set_option backward.isDefEq.respectTransparency false

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def RelativeCyclicSeparatingData.ofCyclicSeparating (S : CyclicSeparatingData H) :
    RelativeCyclicSeparatingData H where
  M := S.M
  phi := S.xi
  psi := S.xi
  norm_phi := S.norm_xi
  norm_psi := S.norm_xi
  cyclic_phi := S.cyclic
  separating_phi := S.separating
  cyclic_psi := S.cyclic
  separating_psi := S.separating

namespace RelativeCyclicSeparatingData

local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

theorem nontrivial (S : RelativeCyclicSeparatingData H) : Nontrivial H :=
  ⟨⟨S.psi, 0, fun h => by simpa [h] using S.norm_psi⟩⟩

def coreMap (S : RelativeCyclicSeparatingData H) : S.M.toStarSubalgebra →ₗ[ℝ] HilbertPair H where
  toFun a := HilbertPair.pair ((a : H →L[ℂ] H) S.psi) ((star (a : H →L[ℂ] H)) S.phi)
  map_add' a b := by
    change HilbertPair.pair (((a : H →L[ℂ] H) + (b : H →L[ℂ] H)) S.psi)
      ((star ((a : H →L[ℂ] H) + (b : H →L[ℂ] H))) S.phi) = _
    simp only [star_add, _root_.add_apply]
    rfl
  map_smul' r a := by
    change HilbertPair.pair ((r • (a : H →L[ℂ] H)) S.psi)
      ((star (r • (a : H →L[ℂ] H))) S.phi) = _
    simp only [star_smul, star_trivial, _root_.smul_apply]
    rfl

def graph (S : RelativeCyclicSeparatingData H) : Submodule ℝ (HilbertPair H) :=
  S.coreMap.range.topologicalClosure

theorem core_mem_graph (S : RelativeCyclicSeparatingData H) (a : H →L[ℂ] H) (ha : a ∈ S.M) :
    HilbertPair.pair (a S.psi) ((star a) S.phi) ∈ S.graph :=
  Submodule.le_topologicalClosure _ ⟨⟨a, ha⟩, rfl⟩

theorem graph_isClosed (S : RelativeCyclicSeparatingData H) :
    IsClosed (S.graph : Set (HilbertPair H)) :=
  Submodule.isClosed_topologicalClosure _

local instance graph_hasProjection (S : RelativeCyclicSeparatingData H) :
    S.graph.HasOrthogonalProjection := by
  unfold graph
  infer_instance

theorem graph_inner_commutant (S : RelativeCyclicSeparatingData H) {x y : H}
    (hxy : HilbertPair.pair x y ∈ S.graph) (b : H →L[ℂ] H) (hb : b ∈ S.M.commutant) :
    inner ℂ (b S.psi) y = inner ℂ x ((star b) S.phi) := by
  have he : (S.graph : Set (HilbertPair H)) ⊆
      {p | inner ℂ (b S.psi) (WithLp.sndL 2 ℂ H H p) =
        inner ℂ (WithLp.fstL 2 ℂ H H p) ((star b) S.phi)} := by
    apply closure_minimal
    · rintro p ⟨a, rfl⟩
      change inner ℂ (b S.psi) ((star (a : H →L[ℂ] H)) S.phi) =
        inner ℂ ((a : H →L[ℂ] H) S.psi) ((star b) S.phi)
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      exact congrArg (fun c : H →L[ℂ] H => inner ℂ (c S.psi) S.phi)
        (VonNeumannAlgebra.mem_commutant_iff.mp hb a a.property)
    · exact isClosed_eq (by fun_prop) (by fun_prop)
  exact he hxy

theorem graph_vertical (S : RelativeCyclicSeparatingData H) {y : H}
    (hy : HilbertPair.pair 0 y ∈ S.graph) : y = 0 := by
  apply ext_inner_left ℂ
  intro z
  refine (commutant_cyclic S.M S.psi S.separating_psi).induction ?_ ?_ z
  · rintro _ ⟨b, hb, rfl⟩
    simpa only [inner_zero_left, inner_zero_right] using S.graph_inner_commutant hy b hb
  · exact isClosed_eq (by fun_prop) (by fun_prop)

theorem graph_horizontal (S : RelativeCyclicSeparatingData H) {x : H}
    (hx : HilbertPair.pair x 0 ∈ S.graph) : x = 0 := by
  apply ext_inner_right ℂ
  intro z
  refine (commutant_cyclic S.M S.phi S.separating_phi).induction ?_ ?_ z
  · rintro _ ⟨c, hc, rfl⟩
    have h := S.graph_inner_commutant hx (star c) (star_mem hc)
    simpa only [star_star, inner_zero_left, inner_zero_right] using h.symm
  · exact isClosed_eq (by fun_prop) (by fun_prop)

theorem graph_twist (S : RelativeCyclicSeparatingData H) {x y : H}
    (hxy : HilbertPair.pair x y ∈ S.graph) :
    HilbertPair.pair (Complex.I • x) (-Complex.I • y) ∈ S.graph := by
  have he : (S.graph : Set (HilbertPair H)) ⊆
      {p | HilbertPair.pair (Complex.I • WithLp.fstL 2 ℂ H H p)
        (-Complex.I • WithLp.sndL 2 ℂ H H p) ∈ S.graph} := by
    apply closure_minimal
    · rintro p ⟨a, rfl⟩
      change HilbertPair.pair (Complex.I • (a : H →L[ℂ] H) S.psi)
        (-Complex.I • (star (a : H →L[ℂ] H)) S.phi) ∈ S.graph
      simpa only [star_smul, Complex.star_def, Complex.conj_I, _root_.smul_apply] using
        S.core_mem_graph (Complex.I • (a : H →L[ℂ] H))
          (S.M.toStarSubalgebra.smul_mem a.property Complex.I)
    · apply S.graph_isClosed.preimage
      exact (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.continuous.comp
        (((WithLp.fstL 2 ℂ H H).continuous.const_smul Complex.I).prodMk
          ((WithLp.sndL 2 ℂ H H).continuous.const_smul (-Complex.I)))
  exact he hxy

theorem projection_twist (S : RelativeCyclicSeparatingData H) :
    Commute S.graph.starProjection HilbertPair.twistR := by
  apply projection_commute_real
  · rintro ⟨x, y⟩ hxy
    exact S.graph_twist hxy
  · rw [HilbertPair.star_twistR]
    rintro ⟨x, y⟩ hxy
    exact S.graph.neg_mem (S.graph_twist hxy)

def blockA (S : RelativeCyclicSeparatingData H) : H →L[ℝ] H :=
  (WithLp.fstL 2 ℝ H H).comp (S.graph.starProjection.comp (HilbertPair.inl.restrictScalars ℝ))

def blockC (S : RelativeCyclicSeparatingData H) : H →L[ℝ] H :=
  (WithLp.sndL 2 ℝ H H).comp (S.graph.starProjection.comp (HilbertPair.inl.restrictScalars ℝ))

def blockB (S : RelativeCyclicSeparatingData H) : H →L[ℝ] H :=
  (WithLp.fstL 2 ℝ H H).comp (S.graph.starProjection.comp (HilbertPair.inr.restrictScalars ℝ))

def blockD (S : RelativeCyclicSeparatingData H) : H →L[ℝ] H :=
  (WithLp.sndL 2 ℝ H H).comp (S.graph.starProjection.comp (HilbertPair.inr.restrictScalars ℝ))

theorem projection_inl (S : RelativeCyclicSeparatingData H) (x : H) :
    S.graph.starProjection (HilbertPair.pair x 0) =
      HilbertPair.pair (S.blockA x) (S.blockC x) := rfl

theorem projection_inr (S : RelativeCyclicSeparatingData H) (y : H) :
    S.graph.starProjection (HilbertPair.pair 0 y) =
      HilbertPair.pair (S.blockB y) (S.blockD y) := rfl

theorem projection_pair (S : RelativeCyclicSeparatingData H) (x y : H) :
    S.graph.starProjection (HilbertPair.pair x y) =
      HilbertPair.pair (S.blockA x + S.blockB y) (S.blockC x + S.blockD y) := by
  rw [HilbertPair.pair_eq_inl_add_inr, map_add, HilbertPair.inl_apply, HilbertPair.inr_apply,
    S.projection_inl, S.projection_inr, ← HilbertPair.pair_add]

theorem blocks_I_inl (S : RelativeCyclicSeparatingData H) (x : H) :
    S.blockA (Complex.I • x) = Complex.I • S.blockA x ∧
    S.blockC (Complex.I • x) = -Complex.I • S.blockC x := by
  have he := congrArg (fun f : HilbertPair H →L[ℝ] HilbertPair H => f (HilbertPair.pair x 0))
    S.projection_twist.eq
  change S.graph.starProjection (HilbertPair.pair (Complex.I • x) (-Complex.I • (0 : H))) =
    HilbertPair.twistR (S.graph.starProjection (HilbertPair.pair x 0)) at he
  rw [smul_zero, S.projection_inl, S.projection_inl, HilbertPair.twistR_pair] at he
  exact ⟨congrArg (WithLp.fstL 2 ℝ H H) he, congrArg (WithLp.sndL 2 ℝ H H) he⟩

theorem blocks_I_inr (S : RelativeCyclicSeparatingData H) (y : H) :
    S.blockB (Complex.I • y) = -Complex.I • S.blockB y ∧
    S.blockD (Complex.I • y) = Complex.I • S.blockD y := by
  have he := congrArg (fun f : HilbertPair H →L[ℝ] HilbertPair H => f (HilbertPair.pair 0 y))
    S.projection_twist.eq
  change S.graph.starProjection (HilbertPair.pair (Complex.I • (0 : H)) (-Complex.I • y)) =
    HilbertPair.twistR (S.graph.starProjection (HilbertPair.pair 0 y)) at he
  rw [smul_zero, S.projection_inr, S.projection_inr, HilbertPair.twistR_pair] at he
  have hb : S.blockB (-Complex.I • y) = Complex.I • S.blockB y :=
    congrArg (WithLp.fstL 2 ℝ H H) he
  have hd : S.blockD (-Complex.I • y) = -Complex.I • S.blockD y :=
    congrArg (WithLp.sndL 2 ℝ H H) he
  rw [neg_smul, map_neg, neg_eq_iff_eq_neg] at hb hd
  rw [neg_smul, neg_neg] at hd
  exact ⟨by rwa [neg_smul], hd⟩

def A (S : RelativeCyclicSeparatingData H) : H →L[ℂ] H where
  toFun := S.blockA
  map_add' := S.blockA.map_add
  map_smul' := realLinear_smul_complex S.blockA (fun x => (S.blocks_I_inl x).1)
  cont := S.blockA.continuous

def Dblock (S : RelativeCyclicSeparatingData H) : H →L[ℂ] H where
  toFun := S.blockD
  map_add' := S.blockD.map_add
  map_smul' := realLinear_smul_complex S.blockD (fun y => (S.blocks_I_inr y).2)
  cont := S.blockD.continuous

def Canti (S : RelativeCyclicSeparatingData H) : H →L⋆[ℂ] H where
  toFun := S.blockC
  map_add' := S.blockC.map_add
  map_smul' := realLinear_smul_conj S.blockC (fun x => (S.blocks_I_inl x).2)
  cont := S.blockC.continuous

def Banti (S : RelativeCyclicSeparatingData H) : H →L⋆[ℂ] H where
  toFun := S.blockB
  map_add' := S.blockB.map_add
  map_smul' := realLinear_smul_conj S.blockB (fun y => (S.blocks_I_inr y).1)
  cont := S.blockB.continuous

theorem A_apply (S : RelativeCyclicSeparatingData H) (x : H) : S.A x = S.blockA x := rfl
theorem Dblock_apply (S : RelativeCyclicSeparatingData H) (y : H) :
    S.Dblock y = S.blockD y := rfl
theorem Canti_apply (S : RelativeCyclicSeparatingData H) (x : H) :
    S.Canti x = S.blockC x := rfl
theorem Banti_apply (S : RelativeCyclicSeparatingData H) (y : H) :
    S.Banti y = S.blockB y := rfl

theorem A_symmetric_real (S : RelativeCyclicSeparatingData H) (x y : H) :
    inner ℝ (S.A x) y = inner ℝ x (S.A y) := by
  change inner ℝ (S.blockA x) y = inner ℝ x (S.blockA y)
  have he := S.graph.inner_starProjection_left_eq_right
    (HilbertPair.pair x 0) (HilbertPair.pair y 0)
  rw [S.projection_inl, S.projection_inl] at he
  simpa only [WithLp.prod_inner_apply, HilbertPair.pair, WithLp.ofLp_toLp, inner_zero_left,
    inner_zero_right, add_zero] using he

theorem Dblock_symmetric_real (S : RelativeCyclicSeparatingData H) (x y : H) :
    inner ℝ (S.Dblock x) y = inner ℝ x (S.Dblock y) := by
  change inner ℝ (S.blockD x) y = inner ℝ x (S.blockD y)
  have he := S.graph.inner_starProjection_left_eq_right
    (HilbertPair.pair 0 x) (HilbertPair.pair 0 y)
  rw [S.projection_inr, S.projection_inr] at he
  simpa only [WithLp.prod_inner_apply, HilbertPair.pair, WithLp.ofLp_toLp, inner_zero_left,
    inner_zero_right, zero_add] using he

theorem C_adjoint_B (S : RelativeCyclicSeparatingData H) (x y : H) :
    inner ℝ (S.blockC x) y = inner ℝ x (S.blockB y) := by
  have he := S.graph.inner_starProjection_left_eq_right
    (HilbertPair.pair x 0) (HilbertPair.pair 0 y)
  rw [S.projection_inl, S.projection_inr] at he
  simpa only [WithLp.prod_inner_apply, HilbertPair.pair, WithLp.ofLp_toLp, inner_zero_left,
    inner_zero_right, add_zero, zero_add] using he

theorem A_selfAdjoint (S : RelativeCyclicSeparatingData H) : IsSelfAdjoint S.A := by
  apply LinearMap.IsSymmetric.isSelfAdjoint
  intro x y
  apply Complex.ext
  · exact S.A_symmetric_real x y
  · have he := S.A_symmetric_real x (Complex.I • y)
    change (inner ℂ (S.A x) (Complex.I • y)).re = (inner ℂ x (S.A (Complex.I • y))).re at he
    simpa [inner_smul_right] using he

theorem Dblock_selfAdjoint (S : RelativeCyclicSeparatingData H) : IsSelfAdjoint S.Dblock := by
  apply LinearMap.IsSymmetric.isSelfAdjoint
  intro x y
  apply Complex.ext
  · exact S.Dblock_symmetric_real x y
  · have he := S.Dblock_symmetric_real x (Complex.I • y)
    change (inner ℂ (S.Dblock x) (Complex.I • y)).re =
      (inner ℂ x (S.Dblock (Complex.I • y))).re at he
    simpa [inner_smul_right] using he

theorem A_positive (S : RelativeCyclicSeparatingData H) : 0 ≤ S.A := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  apply ContinuousLinearMap.isPositive_def'.mpr
  refine ⟨S.A_selfAdjoint, fun x => ?_⟩
  change 0 ≤ inner ℝ (S.blockA x) x
  have he := S.graph.re_inner_starProjection_nonneg (HilbertPair.pair x 0)
  rw [S.projection_inl] at he
  change 0 ≤ inner ℝ (S.blockA x) x + inner ℝ (S.blockC x) 0 at he
  simpa only [inner_zero_right, add_zero] using he

theorem Dblock_positive (S : RelativeCyclicSeparatingData H) : 0 ≤ S.Dblock := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  apply ContinuousLinearMap.isPositive_def'.mpr
  refine ⟨S.Dblock_selfAdjoint, fun y => ?_⟩
  change 0 ≤ inner ℝ (S.blockD y) y
  have he := S.graph.re_inner_starProjection_nonneg (HilbertPair.pair 0 y)
  rw [S.projection_inr] at he
  change 0 ≤ inner ℝ (S.blockB y) 0 + inner ℝ (S.blockD y) y at he
  simpa only [inner_zero_right, zero_add] using he

theorem A_norm_le (S : RelativeCyclicSeparatingData H) : ‖S.A‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  have he := S.graph.norm_starProjection_apply_le (HilbertPair.pair x 0)
  rw [S.projection_inl] at he
  have hf := WithLp.norm_fst_le (p := (2 : ENNReal)) H
    (HilbertPair.pair (S.blockA x) (S.blockC x))
  change ‖S.blockA x‖ ≤ ‖HilbertPair.pair (S.blockA x) (S.blockC x)‖ at hf
  simpa only [one_mul, S.A_apply] using hf.trans (by simpa [HilbertPair.pair] using he)

theorem Dblock_norm_le (S : RelativeCyclicSeparatingData H) : ‖S.Dblock‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  have he := S.graph.norm_starProjection_apply_le (HilbertPair.pair 0 y)
  rw [S.projection_inr] at he
  have hf := WithLp.norm_snd_le (p := (2 : ENNReal)) H
    (HilbertPair.pair (S.blockB y) (S.blockD y))
  change ‖S.blockD y‖ ≤ ‖HilbertPair.pair (S.blockB y) (S.blockD y)‖ at hf
  simpa only [one_mul, S.Dblock_apply] using hf.trans (by simpa [HilbertPair.pair] using he)

theorem A_le_one (S : RelativeCyclicSeparatingData H) : S.A ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg S.A S.A_positive).mp S.A_norm_le

theorem Dblock_le_one (S : RelativeCyclicSeparatingData H) : S.Dblock ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg S.Dblock S.Dblock_positive).mp S.Dblock_norm_le

theorem blocks_idempotent_inl (S : RelativeCyclicSeparatingData H) (x : H) :
    S.A (S.A x) + S.blockB (S.blockC x) = S.A x ∧
    S.blockC (S.A x) + S.Dblock (S.blockC x) = S.blockC x := by
  have he := congrArg (fun f : HilbertPair H →L[ℝ] HilbertPair H => f (HilbertPair.pair x 0))
    S.graph.isIdempotentElem_starProjection.eq
  change S.graph.starProjection (S.graph.starProjection (HilbertPair.pair x 0)) = _ at he
  rw [S.projection_inl, S.projection_pair] at he
  exact ⟨congrArg (WithLp.fstL 2 ℝ H H) he, congrArg (WithLp.sndL 2 ℝ H H) he⟩

theorem blocks_idempotent_inr (S : RelativeCyclicSeparatingData H) (y : H) :
    S.A (S.blockB y) + S.blockB (S.Dblock y) = S.blockB y ∧
    S.blockC (S.blockB y) + S.Dblock (S.Dblock y) = S.Dblock y := by
  have he := congrArg (fun f : HilbertPair H →L[ℝ] HilbertPair H => f (HilbertPair.pair 0 y))
    S.graph.isIdempotentElem_starProjection.eq
  change S.graph.starProjection (S.graph.starProjection (HilbertPair.pair 0 y)) = _ at he
  rw [S.projection_inr, S.projection_pair] at he
  exact ⟨congrArg (WithLp.fstL 2 ℝ H H) he, congrArg (WithLp.sndL 2 ℝ H H) he⟩

theorem A_injective (S : RelativeCyclicSeparatingData H) : Function.Injective S.A := by
  apply (S.A.toLinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  change S.A x = 0 at hx
  have hmem : HilbertPair.pair (S.A x) (S.blockC x) ∈ S.graph :=
    Submodule.starProjection_apply_mem S.graph (HilbertPair.pair x 0)
  have hc : S.blockC x = 0 := S.graph_vertical (hx ▸ hmem)
  have hp : S.graph.starProjection (HilbertPair.pair x 0) = 0 := by
    rw [S.projection_inl]
    change HilbertPair.pair (S.A x) (S.blockC x) = 0
    rw [hx, hc]
    rfl
  have ho := S.graph.starProjection_apply_eq_zero_iff.mp hp
  have hz : ∀ z : H, inner ℝ z x = 0 := by
    intro z
    refine S.cyclic_psi.induction ?_ ?_ z
    · rintro _ ⟨a, ha, rfl⟩
      have hh := ho _ (S.core_mem_graph a ha)
      simpa only [WithLp.prod_inner_apply, HilbertPair.pair, WithLp.ofLp_toLp,
        inner_zero_right, add_zero] using hh
    · exact isClosed_eq (by fun_prop) continuous_const
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp (hz x)

theorem one_sub_A_injective (S : RelativeCyclicSeparatingData H) :
    Function.Injective ((1 : H →L[ℂ] H) - S.A) := by
  apply (((1 : H →L[ℂ] H) - S.A).toLinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have hAx : S.A x = x := (sub_eq_zero.mp hx).symm
  have hBC : S.blockB (S.blockC x) = 0 := by
    have h1 := (S.blocks_idempotent_inl x).1
    rw [hAx, hAx] at h1
    simpa only [add_eq_left] using h1
  have hC0 : S.blockC x = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [S.C_adjoint_B, hBC, inner_zero_right]
  have hmem : HilbertPair.pair x 0 ∈ S.graph := by
    have h := Submodule.starProjection_apply_mem S.graph (HilbertPair.pair x 0)
    rw [S.projection_inl] at h
    change HilbertPair.pair (S.A x) (S.blockC x) ∈ S.graph at h
    rwa [hAx, hC0] at h
  exact S.graph_horizontal hmem

theorem Dblock_injective (S : RelativeCyclicSeparatingData H) : Function.Injective S.Dblock := by
  apply (S.Dblock.toLinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro y hy
  change S.Dblock y = 0 at hy
  have hmem : HilbertPair.pair (S.blockB y) (S.Dblock y) ∈ S.graph :=
    Submodule.starProjection_apply_mem S.graph (HilbertPair.pair 0 y)
  have hb : S.blockB y = 0 := S.graph_horizontal (hy ▸ hmem)
  have hp : S.graph.starProjection (HilbertPair.pair 0 y) = 0 := by
    rw [S.projection_inr]
    change HilbertPair.pair (S.blockB y) (S.Dblock y) = 0
    rw [hb, hy]
    rfl
  have ho := S.graph.starProjection_apply_eq_zero_iff.mp hp
  have hz : ∀ z : H, inner ℝ z y = 0 := by
    intro z
    refine S.cyclic_phi.induction ?_ ?_ z
    · rintro _ ⟨a, ha, rfl⟩
      have hh := ho _ (S.core_mem_graph (star a) (star_mem ha))
      simpa only [star_star, WithLp.prod_inner_apply, HilbertPair.pair, WithLp.ofLp_toLp,
        inner_zero_right, zero_add] using hh
    · exact isClosed_eq (by fun_prop) continuous_const
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp (hz y)

theorem one_sub_Dblock_injective (S : RelativeCyclicSeparatingData H) :
    Function.Injective ((1 : H →L[ℂ] H) - S.Dblock) := by
  apply (((1 : H →L[ℂ] H) - S.Dblock).toLinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro y hy
  have hDy : S.Dblock y = y := (sub_eq_zero.mp hy).symm
  have hCB : S.blockC (S.blockB y) = 0 := by
    have h1 := (S.blocks_idempotent_inr y).2
    rw [hDy, hDy] at h1
    simpa only [add_eq_right] using h1
  have hB0 : S.blockB y = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [← S.C_adjoint_B, hCB, inner_zero_left]
  have hmem : HilbertPair.pair 0 y ∈ S.graph := by
    have h := Submodule.starProjection_apply_mem S.graph (HilbertPair.pair 0 y)
    rw [S.projection_inr] at h
    change HilbertPair.pair (S.blockB y) (S.Dblock y) ∈ S.graph at h
    rwa [hB0, hDy] at h
  exact S.graph_vertical hmem

def K (S : RelativeCyclicSeparatingData H) : H →L[ℂ] H := S.A - S.A * S.A
def Q (S : RelativeCyclicSeparatingData H) : H →L[ℂ] H := CFC.sqrt S.K
def KD (S : RelativeCyclicSeparatingData H) : H →L[ℂ] H := S.Dblock - S.Dblock * S.Dblock
def QD (S : RelativeCyclicSeparatingData H) : H →L[ℂ] H := CFC.sqrt S.KD

theorem K_eq_mul (S : RelativeCyclicSeparatingData H) : S.K = S.A * (1 - S.A) := by
  unfold K; noncomm_ring

theorem KD_eq_mul (S : RelativeCyclicSeparatingData H) : S.KD = S.Dblock * (1 - S.Dblock) := by
  unfold KD; noncomm_ring

theorem K_positive (S : RelativeCyclicSeparatingData H) : 0 ≤ S.K := by
  rw [S.K_eq_mul]
  exact ((Commute.one_right S.A).sub_right (Commute.refl S.A)).mul_nonneg
    S.A_positive (sub_nonneg.mpr S.A_le_one)

theorem KD_positive (S : RelativeCyclicSeparatingData H) : 0 ≤ S.KD := by
  rw [S.KD_eq_mul]
  exact ((Commute.one_right S.Dblock).sub_right (Commute.refl S.Dblock)).mul_nonneg
    S.Dblock_positive (sub_nonneg.mpr S.Dblock_le_one)

theorem K_selfAdjoint (S : RelativeCyclicSeparatingData H) : IsSelfAdjoint S.K :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp S.K_positive).isSelfAdjoint

theorem KD_selfAdjoint (S : RelativeCyclicSeparatingData H) : IsSelfAdjoint S.KD :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp S.KD_positive).isSelfAdjoint

theorem K_norm_le (S : RelativeCyclicSeparatingData H) : ‖S.K‖ ≤ 1 := by
  have h1 : S.K ≤ 1 := by
    have hsq : 0 ≤ S.A * S.A := by
      simpa only [S.A_selfAdjoint.star_eq] using star_mul_self_nonneg S.A
    calc S.K = S.A - S.A * S.A := rfl
      _ ≤ S.A := sub_le_self S.A hsq
      _ ≤ 1 := S.A_le_one
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg S.K S.K_positive).mpr h1

theorem KD_norm_le (S : RelativeCyclicSeparatingData H) : ‖S.KD‖ ≤ 1 := by
  have h1 : S.KD ≤ 1 := by
    have hsq : 0 ≤ S.Dblock * S.Dblock := by
      simpa only [S.Dblock_selfAdjoint.star_eq] using star_mul_self_nonneg S.Dblock
    calc S.KD = S.Dblock - S.Dblock * S.Dblock := rfl
      _ ≤ S.Dblock := sub_le_self S.Dblock hsq
      _ ≤ 1 := S.Dblock_le_one
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg S.KD S.KD_positive).mpr h1

theorem K_real (S : RelativeCyclicSeparatingData H) :
    realRestriction S.K = S.blockB * S.blockC := by
  ext x
  change S.A x - S.A (S.A x) = S.blockB (S.blockC x)
  exact sub_eq_iff_eq_add.mpr ((S.blocks_idempotent_inl x).1.symm.trans (add_comm _ _))

theorem KD_real (S : RelativeCyclicSeparatingData H) :
    realRestriction S.KD = S.blockC * S.blockB := by
  ext y
  change S.Dblock y - S.Dblock (S.Dblock y) = S.blockC (S.blockB y)
  exact sub_eq_iff_eq_add.mpr ((S.blocks_idempotent_inr y).2.symm)

theorem K_injective (S : RelativeCyclicSeparatingData H) : Function.Injective S.K := by
  intro x y hxy
  have hmul : S.A (((1 : H →L[ℂ] H) - S.A) x) = S.A (((1 : H →L[ℂ] H) - S.A) y) := by
    change (S.A * (1 - S.A)) x = (S.A * (1 - S.A)) y
    rwa [← S.K_eq_mul]
  exact S.one_sub_A_injective (S.A_injective hmul)

theorem KD_injective (S : RelativeCyclicSeparatingData H) : Function.Injective S.KD := by
  intro x y hxy
  have hmul : S.Dblock (((1 : H →L[ℂ] H) - S.Dblock) x) =
      S.Dblock (((1 : H →L[ℂ] H) - S.Dblock) y) := by
    change (S.Dblock * (1 - S.Dblock)) x = (S.Dblock * (1 - S.Dblock)) y
    rwa [← S.KD_eq_mul]
  exact S.one_sub_Dblock_injective (S.Dblock_injective hmul)

theorem Q_positive (S : RelativeCyclicSeparatingData H) : 0 ≤ S.Q := CFC.sqrt_nonneg _
theorem QD_positive (S : RelativeCyclicSeparatingData H) : 0 ≤ S.QD := CFC.sqrt_nonneg _

theorem Q_selfAdjoint (S : RelativeCyclicSeparatingData H) : IsSelfAdjoint S.Q :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp S.Q_positive).isSelfAdjoint

theorem QD_selfAdjoint (S : RelativeCyclicSeparatingData H) : IsSelfAdjoint S.QD :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp S.QD_positive).isSelfAdjoint

theorem Q_sq (S : RelativeCyclicSeparatingData H) : S.Q * S.Q = S.K :=
  CFC.sqrt_mul_sqrt_self _ S.K_positive

theorem QD_sq (S : RelativeCyclicSeparatingData H) : S.QD * S.QD = S.KD :=
  CFC.sqrt_mul_sqrt_self _ S.KD_positive

theorem Q_injective (S : RelativeCyclicSeparatingData H) : Function.Injective S.Q := by
  intro x y hxy
  apply S.K_injective
  have he := congrArg S.Q hxy
  change (S.Q * S.Q) x = (S.Q * S.Q) y at he
  rwa [S.Q_sq] at he

theorem QD_injective (S : RelativeCyclicSeparatingData H) : Function.Injective S.QD := by
  intro x y hxy
  apply S.KD_injective
  have he := congrArg S.QD hxy
  change (S.QD * S.QD) x = (S.QD * S.QD) y at he
  rwa [S.QD_sq] at he

theorem Q_dense (S : RelativeCyclicSeparatingData H) : DenseRange S.Q :=
  selfAdjoint_denseRange _ S.Q_selfAdjoint S.Q_injective

theorem QD_dense (S : RelativeCyclicSeparatingData H) : DenseRange S.QD :=
  selfAdjoint_denseRange _ S.QD_selfAdjoint S.QD_injective

theorem K_dense (S : RelativeCyclicSeparatingData H) : DenseRange S.K :=
  selfAdjoint_denseRange _ S.K_selfAdjoint S.K_injective

theorem KD_dense (S : RelativeCyclicSeparatingData H) : DenseRange S.KD :=
  selfAdjoint_denseRange _ S.KD_selfAdjoint S.KD_injective

theorem Q_commute_A (S : RelativeCyclicSeparatingData H) : Commute S.Q S.A := by
  change Commute (CFC.sqrt S.K) S.A
  rw [CFC.sqrt_eq_real_sqrt S.K S.K_positive, cfcₙ_eq_cfc]
  exact ((Commute.refl S.A).sub_left ((Commute.refl S.A).mul_left (Commute.refl S.A))).cfc_real
    Real.sqrt

theorem norm_C_eq_Q (S : RelativeCyclicSeparatingData H) (x : H) : ‖S.blockC x‖ = ‖S.Q x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, S.C_adjoint_B]
  have hQ := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (realRestriction_selfAdjoint S.Q_selfAdjoint)) x (S.Q x)
  change inner ℝ (S.Q x) (S.Q x) = inner ℝ x (S.Q (S.Q x)) at hQ
  rw [hQ]
  congr 1
  exact congrArg (fun f : H →L[ℝ] H => f x)
    (S.K_real.symm.trans (congrArg realRestriction S.Q_sq.symm))

theorem norm_B_eq_QD (S : RelativeCyclicSeparatingData H) (y : H) : ‖S.blockB y‖ = ‖S.QD y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← S.C_adjoint_B]
  have hQ := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (realRestriction_selfAdjoint S.QD_selfAdjoint)) y (S.QD y)
  change inner ℝ (S.QD y) (S.QD y) = inner ℝ y (S.QD (S.QD y)) at hQ
  rw [hQ, real_inner_comm]
  congr 1
  exact congrArg (fun f : H →L[ℝ] H => f y)
    (S.KD_real.symm.trans (congrArg realRestriction S.QD_sq.symm))

private theorem spectrum_unit_real {a : H →L[ℂ] H} [Nontrivial H] (ha0 : 0 ≤ a) (ha1 : ‖a‖ ≤ 1)
    {r : ℝ} (hr : r ∈ spectrum ℝ a) : r ∈ UnitInterval := by
  have hrC : (r : ℂ) ∈ spectrum ℂ a := by
    rwa [← spectrum.algebraMap_mem_iff ℂ (a := a)] at hr
  have hnorm : |r| ≤ 1 := by
    have h := (spectrum.norm_le_norm_of_mem hrC).trans ha1
    rwa [Complex.norm_real, Real.norm_eq_abs] at h
  exact ⟨(Complex.nonneg_iff.mp (spectrum_nonneg_of_nonneg ha0 hrC)).1,
    (le_abs_self r).trans hnorm⟩

private theorem realRestriction_sqrt_intertwine [Nontrivial H]
    {a₁ a₂ : H →L[ℂ] H} (ha₁ : IsSelfAdjoint a₁) (ha₂ : IsSelfAdjoint a₂)
    (h0₁ : 0 ≤ a₁) (h0₂ : 0 ≤ a₂) (hn₁ : ‖a₁‖ ≤ 1) (hn₂ : ‖a₂‖ ≤ 1)
    (b : H →L[ℝ] H) (hab : realRestriction a₂ * b = b * realRestriction a₁) :
    realRestriction (CFC.sqrt a₂) * b = b * realRestriction (CFC.sqrt a₁) := by
  let φ₁ : C(spectrum ℝ a₁, UnitInterval) :=
    ⟨fun r => ⟨r.val, spectrum_unit_real h0₁ hn₁ r.property⟩, by fun_prop⟩
  let φ₂ : C(spectrum ℝ a₂, UnitInterval) :=
    ⟨fun r => ⟨r.val, spectrum_unit_real h0₂ hn₂ r.property⟩, by fun_prop⟩
  let F₁ : C(UnitInterval, ℝ) →ₐ[ℝ] (H →L[ℝ] H) :=
    realRestriction.comp ((cfcHom ha₁).toAlgHom.comp
      (ContinuousMap.compStarAlgHom' ℝ ℝ φ₁).toAlgHom)
  let F₂ : C(UnitInterval, ℝ) →ₐ[ℝ] (H →L[ℝ] H) :=
    realRestriction.comp ((cfcHom ha₂).toAlgHom.comp
      (ContinuousMap.compStarAlgHom' ℝ ℝ φ₂).toAlgHom)
  have hF₁ : Continuous F₁ := realRestriction_continuous.comp
    ((cfcHom_continuous ha₁).comp (ContinuousMap.continuous_precomp φ₁))
  have hF₂ : Continuous F₂ := realRestriction_continuous.comp
    ((cfcHom_continuous ha₂).comp (ContinuousMap.continuous_precomp φ₂))
  have hall : ∀ f : C(UnitInterval, ℝ), F₂ f * b = b * F₁ f := by
    intro f
    induction f using ContinuousMap.induction_on_of_compact with
    | const r =>
      change F₂ (algebraMap ℝ _ r) * b = b * F₁ (algebraMap ℝ _ r)
      rw [F₂.commutes, F₁.commutes]
      exact (Algebra.commute_algebraMap_left r b).eq
    | id =>
      have hid₁ : F₁ ⟨fun r : UnitInterval => r.val, by fun_prop⟩ = realRestriction a₁ := by
        change realRestriction (cfcHom ha₁ _) = _
        convert congrArg realRestriction (cfcHom_id (R := ℝ) ha₁)
        ext r; rfl
      have hid₂ : F₂ ⟨fun r : UnitInterval => r.val, by fun_prop⟩ = realRestriction a₂ := by
        change realRestriction (cfcHom ha₂ _) = _
        convert congrArg realRestriction (cfcHom_id (R := ℝ) ha₂)
        ext r; rfl
      change F₂ ⟨fun r : UnitInterval => r.val, by fun_prop⟩ * b =
        b * F₁ ⟨fun r : UnitInterval => r.val, by fun_prop⟩
      rw [hid₁, hid₂, hab]
    | star_id =>
      simp only [star_trivial]
      have hid₁ : F₁ ⟨fun r : UnitInterval => r.val, by fun_prop⟩ = realRestriction a₁ := by
        change realRestriction (cfcHom ha₁ _) = _
        convert congrArg realRestriction (cfcHom_id (R := ℝ) ha₁)
        ext r; rfl
      have hid₂ : F₂ ⟨fun r : UnitInterval => r.val, by fun_prop⟩ = realRestriction a₂ := by
        change realRestriction (cfcHom ha₂ _) = _
        convert congrArg realRestriction (cfcHom_id (R := ℝ) ha₂)
        ext r; rfl
      change F₂ ⟨fun r : UnitInterval => r.val, by fun_prop⟩ * b =
        b * F₁ ⟨fun r : UnitInterval => r.val, by fun_prop⟩
      rw [hid₁, hid₂, hab]
    | add f g hf hg =>
      rw [map_add, map_add, add_mul, mul_add, hf, hg]
    | mul f g hf hg =>
      rw [map_mul, map_mul, mul_assoc, hg, ← mul_assoc, hf, mul_assoc]
    | frequently f hf =>
      have hcl : IsClosed {g : C(UnitInterval, ℝ) | F₂ g * b = b * F₁ g} :=
        isClosed_eq (hF₂.mul continuous_const) (continuous_const.mul hF₁)
      have hmem : f ∈ closure {g : C(UnitInterval, ℝ) | F₂ g * b = b * F₁ g} :=
        mem_closure_of_frequently_of_tendsto hf tendsto_id
      rwa [hcl.closure_eq] at hmem
  let sqF : C(UnitInterval, ℝ) := ⟨fun r => Real.sqrt r.val, by fun_prop⟩
  have hsq₁ : F₁ sqF = realRestriction (CFC.sqrt a₁) := by
    rw [CFC.sqrt_eq_real_sqrt a₁ h0₁, cfcₙ_eq_cfc, cfc_apply Real.sqrt a₁ ha₁
      (Real.continuous_sqrt.continuousOn)]
    rfl
  have hsq₂ : F₂ sqF = realRestriction (CFC.sqrt a₂) := by
    rw [CFC.sqrt_eq_real_sqrt a₂ h0₂, cfcₙ_eq_cfc, cfc_apply Real.sqrt a₂ ha₂
      (Real.continuous_sqrt.continuousOn)]
    rfl
  rw [← hsq₁, ← hsq₂]
  exact hall sqF

theorem QD_mul_blockC (S : RelativeCyclicSeparatingData H) :
    realRestriction S.QD * S.blockC = S.blockC * realRestriction S.Q := by
  have : Nontrivial H := S.nontrivial
  apply realRestriction_sqrt_intertwine S.K_selfAdjoint S.KD_selfAdjoint
    S.K_positive S.KD_positive S.K_norm_le S.KD_norm_le S.blockC
  rw [S.KD_real, S.K_real, mul_assoc]

theorem Q_mul_blockB (S : RelativeCyclicSeparatingData H) :
    realRestriction S.Q * S.blockB = S.blockB * realRestriction S.QD := by
  have : Nontrivial H := S.nontrivial
  apply realRestriction_sqrt_intertwine S.KD_selfAdjoint S.K_selfAdjoint
    S.KD_positive S.K_positive S.KD_norm_le S.K_norm_le S.blockB
  rw [S.K_real, S.KD_real, mul_assoc]

def Jcl (S : RelativeCyclicSeparatingData H) : H →L⋆[ℂ] H :=
  S.Canti.toLinearMap.extendOfNorm S.Q.toLinearMap

def JinvCl (S : RelativeCyclicSeparatingData H) : H →L⋆[ℂ] H :=
  S.Banti.toLinearMap.extendOfNorm S.QD.toLinearMap

theorem Jcl_Q (S : RelativeCyclicSeparatingData H) (x : H) : S.Jcl (S.Q x) = S.blockC x :=
  LinearMap.extendOfNorm_eq S.Q_dense ⟨1, fun y => by
    change ‖S.blockC y‖ ≤ 1 * ‖S.Q y‖
    simpa only [one_mul] using le_of_eq (S.norm_C_eq_Q y)⟩ x

theorem JinvCl_QD (S : RelativeCyclicSeparatingData H) (y : H) : S.JinvCl (S.QD y) = S.blockB y :=
  LinearMap.extendOfNorm_eq S.QD_dense ⟨1, fun z => by
    change ‖S.blockB z‖ ≤ 1 * ‖S.QD z‖
    simpa only [one_mul] using le_of_eq (S.norm_B_eq_QD z)⟩ y

theorem norm_Jcl (S : RelativeCyclicSeparatingData H) (x : H) : ‖S.Jcl x‖ = ‖x‖ := by
  refine S.Q_dense.induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) x
  rintro _ ⟨y, rfl⟩
  rw [S.Jcl_Q, S.norm_C_eq_Q]

theorem JinvCl_Jcl (S : RelativeCyclicSeparatingData H) (x : H) : S.JinvCl (S.Jcl x) = x := by
  refine S.K_dense.induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) x
  rintro _ ⟨y, rfl⟩
  rw [← S.Q_sq]
  change S.JinvCl (S.Jcl (S.Q (S.Q y))) = S.Q (S.Q y)
  rw [S.Jcl_Q]
  have h1 := congrArg (fun f : H →L[ℝ] H => f y) S.QD_mul_blockC
  change S.QD (S.blockC y) = S.blockC (S.Q y) at h1
  rw [← h1, S.JinvCl_QD]
  exact congrArg (fun f : H →L[ℝ] H => f y)
    (S.K_real.symm.trans (congrArg realRestriction S.Q_sq.symm))

theorem Jcl_JinvCl (S : RelativeCyclicSeparatingData H) (y : H) : S.Jcl (S.JinvCl y) = y := by
  refine S.KD_dense.induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) y
  rintro _ ⟨z, rfl⟩
  rw [← S.QD_sq]
  change S.Jcl (S.JinvCl (S.QD (S.QD z))) = S.QD (S.QD z)
  rw [S.JinvCl_QD]
  have h1 := congrArg (fun f : H →L[ℝ] H => f z) S.Q_mul_blockB
  change S.Q (S.blockB z) = S.blockB (S.QD z) at h1
  rw [← h1, S.Jcl_Q]
  exact congrArg (fun f : H →L[ℝ] H => f z)
    (S.KD_real.symm.trans (congrArg realRestriction S.QD_sq.symm))

def J (S : RelativeCyclicSeparatingData H) : H ≃ₗᵢ⋆[ℂ] H where
  toFun := S.Jcl
  map_add' := S.Jcl.map_add
  map_smul' := S.Jcl.map_smulₛₗ
  invFun := S.JinvCl
  left_inv := S.JinvCl_Jcl
  right_inv := S.Jcl_JinvCl
  norm_map' := S.norm_Jcl

theorem J_apply (S : RelativeCyclicSeparatingData H) (x : H) : S.J x = S.Jcl x := rfl
theorem J_symm_apply (S : RelativeCyclicSeparatingData H) (y : H) :
    S.J.symm y = S.JinvCl y := rfl

theorem blockB_eq_Q_Jsymm (S : RelativeCyclicSeparatingData H) (y : H) :
    S.blockB y = S.Q (S.J.symm y) := by
  refine S.QD_dense.induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) y
  rintro _ ⟨z, rfl⟩
  rw [S.J_symm_apply, S.JinvCl_QD]
  exact (congrArg (fun f : H →L[ℝ] H => f z) S.Q_mul_blockB).symm

theorem J_A (S : RelativeCyclicSeparatingData H) (x : H) :
    S.J (S.A x) = S.J x - S.Dblock (S.J x) := by
  refine S.Q_dense.induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) x
  rintro _ ⟨y, rfl⟩
  have hc : S.A (S.Q y) = S.Q (S.A y) :=
    (congrArg (fun f : H →L[ℂ] H => f y) S.Q_commute_A.eq).symm
  rw [S.J_apply, S.J_apply, hc, S.Jcl_Q, S.Jcl_Q]
  exact eq_sub_iff_add_eq.mpr (S.blocks_idempotent_inl y).2

theorem spectrum_A_interval (S : RelativeCyclicSeparatingData H) {z : ℂ} (hz : z ∈ spectrum ℂ S.A) :
    0 ≤ z.re ∧ z.re ≤ 1 := by
  have : Nontrivial H := S.nontrivial
  exact ⟨(Complex.nonneg_iff.mp (spectrum_nonneg_of_nonneg S.A_positive hz)).1,
    (Complex.re_le_norm z).trans ((spectrum.norm_le_norm_of_mem hz).trans S.A_norm_le)⟩

def intervalCalculus (S : RelativeCyclicSeparatingData H) : C(UnitInterval, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  (cfcHom (R := ℂ) S.A_selfAdjoint.isStarNormal).comp
    (ContinuousMap.compStarAlgHom' ℂ ℂ
      ⟨fun z => ⟨z.val.re, S.spectrum_A_interval z.property⟩, by fun_prop⟩)

theorem intervalCalculus_continuous (S : RelativeCyclicSeparatingData H) :
    Continuous S.intervalCalculus :=
  (cfcHom_continuous S.A_selfAdjoint.isStarNormal).comp (ContinuousMap.continuous_precomp _)

theorem intervalCalculus_coordinate (S : RelativeCyclicSeparatingData H) :
    S.intervalCalculus intervalCoordinate = S.A := by
  unfold intervalCalculus
  change cfcHom S.A_selfAdjoint.isStarNormal _ = _
  convert cfcHom_id (R := ℂ) S.A_selfAdjoint.isStarNormal using 2
  ext z
  exact (S.A_selfAdjoint.mem_spectrum_eq_re z.property).symm

theorem intervalCalculus_weight (S : RelativeCyclicSeparatingData H) :
    S.intervalCalculus intervalWeight = S.K := by
  simp only [intervalWeight, map_mul, map_sub, map_one, S.intervalCalculus_coordinate, S.K_eq_mul]

theorem intervalCalculus_nonneg (S : RelativeCyclicSeparatingData H) {f : C(UnitInterval, ℂ)}
    (hf : 0 ≤ f) : 0 ≤ S.intervalCalculus f := by
  simpa only [map_zero] using map_rel S.intervalCalculus hf

theorem intervalCalculus_norm_le (S : RelativeCyclicSeparatingData H) (f : C(UnitInterval, ℂ)) :
    ‖S.intervalCalculus f‖ ≤ ‖f‖ := NonUnitalStarAlgHom.norm_apply_le S.intervalCalculus f

theorem intervalCalculus_commute (S : RelativeCyclicSeparatingData H) (f g : C(UnitInterval, ℂ)) :
    Commute (S.intervalCalculus f) (S.intervalCalculus g) :=
  (Commute.all f g).map S.intervalCalculus

def weightedCalculus (S : RelativeCyclicSeparatingData H) (f : BoundedContinuousFunction ℝ ℂ) :
    H →L[ℂ] H :=
  S.intervalCalculus (weightedPullback f)

theorem norm_weightedCalculus_apply_le (S : RelativeCyclicSeparatingData H)
    (f : BoundedContinuousFunction ℝ ℂ) (x : H) :
    ‖S.weightedCalculus f x‖ ≤ ‖f‖ * ‖S.K x‖ := by
  have hh := map_rel S.intervalCalculus (weightedPullback_square_le f)
  simp only [map_mul, map_star, map_smul, S.intervalCalculus_weight] at hh
  have he := norm_apply_le_of_star_mul_self_le _ _ hh x
  change ‖S.weightedCalculus f x‖ ≤ ‖((‖f‖ : ℂ) • S.K) x‖ at he
  simpa only [_root_.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg f)] using he

def logCalculusOp (S : RelativeCyclicSeparatingData H) (f : BoundedContinuousFunction ℝ ℂ) :
    H →L[ℂ] H :=
  (S.weightedCalculus f).toLinearMap.extendOfNorm S.K.toLinearMap

theorem logCalculusOp_K (S : RelativeCyclicSeparatingData H) (f : BoundedContinuousFunction ℝ ℂ)
    (x : H) : S.logCalculusOp f (S.K x) = S.weightedCalculus f x :=
  LinearMap.extendOfNorm_eq S.K_dense ⟨‖f‖, fun y => by
    change ‖S.weightedCalculus f y‖ ≤ ‖f‖ * ‖S.K y‖
    exact S.norm_weightedCalculus_apply_le f y⟩ x

theorem logCalculusOp_mul_K (S : RelativeCyclicSeparatingData H)
    (f : BoundedContinuousFunction ℝ ℂ) : S.logCalculusOp f * S.K = S.weightedCalculus f := by
  ext x; exact S.logCalculusOp_K f x

theorem ext_of_mul_K (S : RelativeCyclicSeparatingData H) {a b : H →L[ℂ] H}
    (hab : a * S.K = b * S.K) : a = b := by
  ext x
  refine S.K_dense.induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) x
  rintro _ ⟨y, rfl⟩
  exact congrArg (fun c : H →L[ℂ] H => c y) hab

theorem logCalculusOp_commute_interval (S : RelativeCyclicSeparatingData H)
    (f : BoundedContinuousFunction ℝ ℂ) (g : C(UnitInterval, ℂ)) :
    Commute (S.logCalculusOp f) (S.intervalCalculus g) := by
  apply S.ext_of_mul_K
  have hK : Commute (S.intervalCalculus g) S.K :=
    S.intervalCalculus_weight ▸ S.intervalCalculus_commute g intervalWeight
  rw [mul_assoc, hK.eq, ← mul_assoc, S.logCalculusOp_mul_K, mul_assoc, S.logCalculusOp_mul_K]
  exact (S.intervalCalculus_commute (weightedPullback f) g).eq

theorem logCalculusOp_commute_K (S : RelativeCyclicSeparatingData H)
    (f : BoundedContinuousFunction ℝ ℂ) : Commute (S.logCalculusOp f) S.K :=
  S.intervalCalculus_weight ▸ S.logCalculusOp_commute_interval f intervalWeight

def logCalculus (S : RelativeCyclicSeparatingData H) :
    BoundedContinuousFunction ℝ ℂ →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun := S.logCalculusOp
  map_one' := by
    apply S.ext_of_mul_K
    rw [S.logCalculusOp_mul_K, one_mul]
    exact congrArg S.intervalCalculus weightedPullback_one |>.trans S.intervalCalculus_weight
  map_zero' := by
    apply S.ext_of_mul_K
    rw [S.logCalculusOp_mul_K, zero_mul]
    change S.intervalCalculus (weightedPullback 0) = 0
    rw [weightedPullback_zero, map_zero]
  map_add' f g := by
    apply S.ext_of_mul_K
    rw [S.logCalculusOp_mul_K, add_mul, S.logCalculusOp_mul_K, S.logCalculusOp_mul_K]
    exact congrArg S.intervalCalculus (weightedPullback_add f g) |>.trans (map_add _ _ _)
  map_mul' f g := by
    apply S.ext_of_mul_K
    apply S.ext_of_mul_K
    rw [S.logCalculusOp_mul_K, mul_assoc _ (S.logCalculusOp g), S.logCalculusOp_mul_K]
    change S.intervalCalculus (weightedPullback (f * g)) * S.K =
      S.logCalculusOp f * S.intervalCalculus (weightedPullback g) * S.K
    rw [(S.logCalculusOp_commute_interval f (weightedPullback g)).eq, mul_assoc,
      S.logCalculusOp_mul_K]
    change S.intervalCalculus (weightedPullback (f * g)) * S.K =
      S.intervalCalculus (weightedPullback g) * S.intervalCalculus (weightedPullback f)
    rw [← S.intervalCalculus_weight, ← map_mul, ← map_mul, weightedPullback_mul, mul_comm]
  commutes' c := by
    apply S.ext_of_mul_K
    rw [S.logCalculusOp_mul_K, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
    change S.intervalCalculus (weightedPullback (c • (1 : BoundedContinuousFunction ℝ ℂ))) =
      c • S.K
    rw [weightedPullback_smul, weightedPullback_one, map_smul, S.intervalCalculus_weight]
  map_star' f := by
    apply S.ext_of_mul_K
    rw [S.logCalculusOp_mul_K]
    change S.intervalCalculus (weightedPullback (star f)) = star (S.logCalculusOp f) * S.K
    rw [weightedPullback_star, map_star]
    change star (S.weightedCalculus f) = _
    rw [← S.logCalculusOp_mul_K, (S.logCalculusOp_commute_K f).eq, star_mul,
      S.K_selfAdjoint.star_eq]

theorem logCalculus_weighted (S : RelativeCyclicSeparatingData H)
    (f : BoundedContinuousFunction ℝ ℂ) (x : H) :
    S.logCalculus f (S.K x) = S.intervalCalculus (weightedPullback f) x := S.logCalculusOp_K f x

theorem logCalculus_eq_interval (S : RelativeCyclicSeparatingData H)
    (f : BoundedContinuousFunction ℝ ℂ) (g : C(UnitInterval, ℂ))
    (hfg : weightedPullback f = intervalWeight * g) :
    S.logCalculus f = S.intervalCalculus g := by
  apply S.ext_of_mul_K
  change S.logCalculusOp f * S.K = _
  rw [S.logCalculusOp_mul_K]
  change S.intervalCalculus (weightedPullback f) = _
  rw [hfg, map_mul, (S.intervalCalculus_commute intervalWeight g).eq, S.intervalCalculus_weight]

theorem logCalculus_nondegenerate (S : RelativeCyclicSeparatingData H) :
    Dense {h : H | ∃ f : BoundedContinuousFunction ℝ ℂ,
      HasCompactSupport (f : ℝ → ℂ) ∧ ∃ k : H, S.logCalculus f k = h} := by
  let U : Set H := {h : H | ∃ f : BoundedContinuousFunction ℝ ℂ,
    HasCompactSupport (f : ℝ → ℂ) ∧ ∃ k : H, S.logCalculus f k = h}
  have hKU : Set.range S.K ⊆ closure U := by
    rintro _ ⟨x, rfl⟩
    rw [Metric.mem_closure_iff]
    intro eps heps
    obtain ⟨f, hf, hfe⟩ := exists_compact_weight_approx (div_pos heps (by positivity : 0 < ‖x‖ + 1))
    refine ⟨S.logCalculus f (S.K x), ⟨f, hf, S.K x, rfl⟩, ?_⟩
    have hid : S.logCalculus f (S.K x) - S.K x =
        S.intervalCalculus (weightedPullback f - intervalWeight) x := by
      rw [S.logCalculus_weighted, map_sub, S.intervalCalculus_weight]
      rfl
    rw [dist_comm, dist_eq_norm, hid]
    have hbound := (S.intervalCalculus (weightedPullback f - intervalWeight)).le_opNorm x
    have hnorm := S.intervalCalculus_norm_le (weightedPullback f - intervalWeight)
    calc
      _ ≤ ‖weightedPullback f - intervalWeight‖ * ‖x‖ :=
        hbound.trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
      _ ≤ (eps / (‖x‖ + 1)) * ‖x‖ := mul_le_mul_of_nonneg_right hfe.le (norm_nonneg _)
      _ < eps := by
        have hp : 0 < ‖x‖ + 1 := by positivity
        have he : eps / (‖x‖ + 1) * (‖x‖ + 1) = eps := div_mul_cancel₀ _ hp.ne'
        have hq : 0 < eps / (‖x‖ + 1) := div_pos heps hp
        nlinarith
  apply dense_iff_closure_eq.mpr
  apply Set.eq_univ_of_univ_subset
  rw [← S.K_dense.closure_range]
  exact closure_minimal hKU isClosed_closure

def D (S : RelativeCyclicSeparatingData H) : RealSpectralCalculus H where
  calculus := S.logCalculus
  nondegenerate := S.logCalculus_nondegenerate

def rootA (S : RelativeCyclicSeparatingData H) : H →L[ℂ] H := S.intervalCalculus intervalRoot
def coRootA (S : RelativeCyclicSeparatingData H) : H →L[ℂ] H := S.intervalCalculus intervalCoRoot

theorem rootA_sq (S : RelativeCyclicSeparatingData H) : S.rootA * S.rootA = S.A := by
  change S.intervalCalculus intervalRoot * S.intervalCalculus intervalRoot = _
  rw [← map_mul, intervalRoot_sq, S.intervalCalculus_coordinate]

theorem coRootA_sq (S : RelativeCyclicSeparatingData H) : S.coRootA * S.coRootA = 1 - S.A := by
  change S.intervalCalculus intervalCoRoot * S.intervalCalculus intervalCoRoot = _
  rw [← map_mul, intervalCoRoot_sq, map_sub, map_one, S.intervalCalculus_coordinate]

theorem rootA_injective (S : RelativeCyclicSeparatingData H) : Function.Injective S.rootA := by
  intro x y h
  apply S.A_injective
  have he := congrArg S.rootA h
  change (S.rootA * S.rootA) x = (S.rootA * S.rootA) y at he
  rwa [S.rootA_sq] at he

theorem coRootA_injective (S : RelativeCyclicSeparatingData H) : Function.Injective S.coRootA := by
  intro x y h
  apply S.one_sub_A_injective
  have he := congrArg S.coRootA h
  change (S.coRootA * S.coRootA) x = (S.coRootA * S.coRootA) y at he
  rwa [S.coRootA_sq] at he

theorem rootA_mul_coRootA (S : RelativeCyclicSeparatingData H) : S.rootA * S.coRootA = S.Q := by
  symm
  apply CFC.sqrt_unique
  · change (S.intervalCalculus intervalRoot * S.intervalCalculus intervalCoRoot) *
      (S.intervalCalculus intervalRoot * S.intervalCalculus intervalCoRoot) = S.K
    rw [← map_mul, ← map_mul, ← S.intervalCalculus_weight]
    congr 1
    calc
      (intervalRoot * intervalCoRoot) * (intervalRoot * intervalCoRoot) =
        (intervalRoot * intervalRoot) * (intervalCoRoot * intervalCoRoot) := by ring
      _ = intervalWeight := by rw [intervalRoot_sq, intervalCoRoot_sq]; rfl
  · exact (S.intervalCalculus_commute intervalRoot intervalCoRoot).mul_nonneg
      (S.intervalCalculus_nonneg intervalRoot_nonneg)
      (S.intervalCalculus_nonneg intervalCoRoot_nonneg)

theorem rootSum_injective (S : RelativeCyclicSeparatingData H) :
    Function.Injective (S.rootA + S.coRootA) := by
  have hi : S.intervalCalculus intervalRootSumInv * (S.rootA + S.coRootA) = 1 := by
    change S.intervalCalculus intervalRootSumInv *
      (S.intervalCalculus intervalRoot + S.intervalCalculus intervalCoRoot) = 1
    rw [← map_add, ← map_mul, intervalRootSumInv_mul, map_one]
  intro x y h
  have he := congrArg (S.intervalCalculus intervalRootSumInv) h
  change (S.intervalCalculus intervalRootSumInv * (S.rootA + S.coRootA)) x =
    (S.intervalCalculus intervalRootSumInv * (S.rootA + S.coRootA)) y at he
  simpa only [hi, _root_.one_apply_eq_self] using he

theorem D_halfResolvent (S : RelativeCyclicSeparatingData H) :
    S.D.calculus halfResolvent = S.intervalCalculus intervalHalfRes :=
  S.logCalculus_eq_interval _ _ weightedPullback_halfResolvent

theorem halfGraph_iff_roots (S : RelativeCyclicSeparatingData H) (x y : H) :
    (x, y) ∈ S.D.halfGraph ↔ S.coRootA x = S.rootA y := by
  rw [S.D.halfGraph_iff_resolvent, S.D_halfResolvent]
  have hi : (S.rootA + S.coRootA) * S.intervalCalculus intervalHalfRes = S.rootA := by
    change (S.intervalCalculus intervalRoot + S.intervalCalculus intervalCoRoot) *
      S.intervalCalculus intervalHalfRes = _
    rw [← map_add, ← map_mul, intervalRootSum_mul_halfRes]
    rfl
  constructor
  · intro h
    have he := congrArg (S.rootA + S.coRootA) h
    change ((S.rootA + S.coRootA) * S.intervalCalculus intervalHalfRes) (x + y) =
      (S.rootA + S.coRootA) x at he
    rw [hi, map_add] at he
    change S.rootA x + S.rootA y = S.rootA x + S.coRootA x at he
    exact (add_left_cancel he).symm
  · intro h
    apply S.rootSum_injective
    change ((S.rootA + S.coRootA) * S.intervalCalculus intervalHalfRes) (x + y) =
      (S.rootA + S.coRootA) x
    rw [hi, map_add]
    change S.rootA x + S.rootA y = S.rootA x + S.coRootA x
    rw [h]

theorem graph_iff_roots (S : RelativeCyclicSeparatingData H) (x y : H) :
    HilbertPair.pair x y ∈ S.graph ↔ S.coRootA x = S.rootA (S.J.symm y) := by
  rw [← S.graph.starProjection_eq_self_iff, S.projection_pair]
  change HilbertPair.pair (S.A x + S.blockB y) (S.blockC x + S.Dblock y) =
    HilbertPair.pair x y ↔ _
  have hQcomm : S.coRootA * S.rootA = S.Q :=
    (S.intervalCalculus_commute intervalCoRoot intervalRoot).eq.trans S.rootA_mul_coRootA
  constructor
  · intro hp
    have h1 : S.A x + S.blockB y = x := congrArg (WithLp.fstL 2 ℝ H H) hp
    have hOne : (1 - S.A) x = S.Q (S.J.symm y) := by
      change x - S.A x = _
      rw [← S.blockB_eq_Q_Jsymm]
      exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact h1.symm)
    apply S.coRootA_injective
    change (S.coRootA * S.coRootA) x = (S.coRootA * S.rootA) (S.J.symm y)
    rwa [S.coRootA_sq, hQcomm]
  · intro h
    have hOne : x - S.A x = S.Q (S.J.symm y) := by
      have he := congrArg S.coRootA h
      change (S.coRootA * S.coRootA) x = (S.coRootA * S.rootA) (S.J.symm y) at he
      rwa [S.coRootA_sq, hQcomm] at he
    have hQ : S.Q x = S.A (S.J.symm y) := by
      have he := congrArg S.rootA h
      change (S.rootA * S.coRootA) x = (S.rootA * S.rootA) (S.J.symm y) at he
      rwa [S.rootA_mul_coRootA, S.rootA_sq] at he
    have h1 : S.A x + S.blockB y = x := by
      rw [S.blockB_eq_Q_Jsymm, ← hOne]
      abel
    have h2 : S.blockC x + S.Dblock y = y := by
      have hJ := congrArg S.J hQ
      rw [S.J_apply, S.Jcl_Q, S.J_A, S.J.apply_symm_apply] at hJ
      rw [hJ]
      abel
    rw [h1, h2]

theorem graph_iff_halfGraph (S : RelativeCyclicSeparatingData H) (x y : H) :
    HilbertPair.pair x y ∈ S.graph ↔ (x, S.J.symm y) ∈ S.D.halfGraph := by
  rw [S.graph_iff_roots, S.halfGraph_iff_roots]

theorem graph_iff_closure (S : RelativeCyclicSeparatingData H) (x y : H) :
    HilbertPair.pair x y ∈ S.graph ↔ (x, y) ∈ closure {p : H × H |
      ∃ a : H →L[ℂ] H, a ∈ S.M ∧ p = (a S.psi, (star a) S.phi)} := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toHomeomorph
  change (x, y) ∈ e ⁻¹' closure (S.coreMap.range : Set (HilbertPair H)) ↔ _
  rw [e.preimage_closure]
  suffices he : e ⁻¹' (S.coreMap.range : Set (HilbertPair H)) =
      {p : H × H | ∃ a : H →L[ℂ] H, a ∈ S.M ∧ p = (a S.psi, (star a) S.phi)} by rw [he]
  ext p
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, a.property, ?_⟩
    exact (congrArg (WithLp.prodContinuousLinearEquiv 2 ℂ H H) ha).symm
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

theorem relative_tomita_graph (S : RelativeCyclicSeparatingData H) :
    closure {p : H × H | ∃ a : H →L[ℂ] H,
      a ∈ S.M ∧ p = (a S.psi, (star a) S.phi)} =
    {p | ∃ q : H, (p.1, q) ∈ S.D.halfGraph ∧ p.2 = S.J q} := by
  ext p
  rw [← S.graph_iff_closure, S.graph_iff_halfGraph]
  constructor
  · intro hp
    exact ⟨S.J.symm p.2, hp, (S.J.apply_symm_apply p.2).symm⟩
  · rintro ⟨q, hq, hpq⟩
    rw [hpq, S.J.symm_apply_apply]
    exact hq

theorem psi_mem_halfGraph (S : RelativeCyclicSeparatingData H) :
    (S.psi, S.J.symm S.phi) ∈ S.D.halfGraph := by
  rw [← S.graph_iff_halfGraph]
  simpa only [_root_.one_apply_eq_self, star_one] using S.core_mem_graph 1 (one_mem S.M)

end RelativeCyclicSeparatingData

end RelativeTomita

section ArakiFunctional

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def kleinFn (u : ℝ) : ℝ := Real.exp u - 1 - u

theorem kleinFn_nonneg (u : ℝ) : 0 ≤ kleinFn u := by
  unfold kleinFn
  linarith [Real.add_one_le_exp u]

theorem kleinFn_zero : kleinFn 0 = 0 := by
  simp [kleinFn]

theorem kleinFn_pos_of_ne_zero {u : ℝ} (hu : u ≠ 0) : 0 < kleinFn u := by
  unfold kleinFn
  linarith [Real.add_one_lt_exp hu]

theorem kleinFn_ge_of_abs_ge {δ u : ℝ} (hδ : 0 < δ) (hu : δ ≤ |u|) :
    min (kleinFn δ) (kleinFn (-δ)) ≤ kleinFn u := by
  rcases le_abs.mp hu with hpos | hneg
  · refine (min_le_left _ _).trans ?_
    have hdiff : 0 ≤ u - δ := sub_nonneg.mpr hpos
    have hexp_d : 1 ≤ Real.exp δ := Real.one_le_exp hδ.le
    have hexp_sub : u - δ ≤ Real.exp (u - δ) - 1 := by linarith [Real.add_one_le_exp (u - δ)]
    have hmul : Real.exp u - Real.exp δ = Real.exp δ * (Real.exp (u - δ) - 1) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    unfold kleinFn
    nlinarith
  · refine (min_le_right _ _).trans ?_
    have hle : u ≤ -δ := by linarith
    have hexp_neg : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp_pos : 0 < Real.exp (-δ) := Real.exp_pos _
    have hsub : 1 - Real.exp (u + δ) ≤ -(u + δ) := by linarith [Real.add_one_le_exp (u + δ)]
    have hnn : 0 ≤ 1 - Real.exp (u + δ) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have hmul : Real.exp (-δ) - Real.exp u = Real.exp (-δ) * (1 - Real.exp (u + δ)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, show -δ + (u + δ) = u by ring]
    unfold kleinFn
    nlinarith

def arakiCutoff (M : ℕ) : BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u : ℝ => ((min (M : ℝ) (kleinFn u) : ℝ) : ℂ))
    (by unfold kleinFn; fun_prop) (M : ℝ) (fun u => by
      have hnn : 0 ≤ min (M : ℝ) (kleinFn u) := le_min (Nat.cast_nonneg M) (kleinFn_nonneg u)
      rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      exact min_le_left _ _)

theorem arakiCutoff_apply (M : ℕ) (u : ℝ) :
    arakiCutoff M u = ((min (M : ℝ) (kleinFn u) : ℝ) : ℂ) := rfl

def arakiCutoffRoot (M : ℕ) : BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u : ℝ => ((Real.sqrt (min (M : ℝ) (kleinFn u)) : ℝ) : ℂ))
    (by unfold kleinFn; fun_prop) (Real.sqrt (M : ℝ)) (fun u => by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (min_le_left _ _))

theorem arakiCutoffRoot_star_mul (M : ℕ) :
    star (arakiCutoffRoot M) * arakiCutoffRoot M = arakiCutoff M := by
  ext u
  change star ((Real.sqrt (min (M : ℝ) (kleinFn u)) : ℝ) : ℂ) *
    ((Real.sqrt (min (M : ℝ) (kleinFn u)) : ℝ) : ℂ) = ((min (M : ℝ) (kleinFn u) : ℝ) : ℂ)
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (le_min (Nat.cast_nonneg M) (kleinFn_nonneg u))]

def arakiCutoffDiffRoot (M N : ℕ) : BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u : ℝ =>
      ((Real.sqrt (max 0 (min (N : ℝ) (kleinFn u) - min (M : ℝ) (kleinFn u))) : ℝ) : ℂ))
    (by unfold kleinFn; fun_prop) (Real.sqrt (N : ℝ)) (fun u => by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      apply Real.sqrt_le_sqrt
      apply max_le (Nat.cast_nonneg N)
      have hM : 0 ≤ min (M : ℝ) (kleinFn u) := le_min (Nat.cast_nonneg M) (kleinFn_nonneg u)
      linarith [min_le_left (N : ℝ) (kleinFn u)])

theorem arakiCutoff_sub_eq_star_mul {M N : ℕ} (hMN : M ≤ N) :
    arakiCutoff N - arakiCutoff M = star (arakiCutoffDiffRoot M N) * arakiCutoffDiffRoot M N := by
  ext u
  have hle : min (M : ℝ) (kleinFn u) ≤ min (N : ℝ) (kleinFn u) :=
    min_le_min_right (kleinFn u) (Nat.cast_le.mpr hMN)
  have hsub : 0 ≤ min (N : ℝ) (kleinFn u) - min (M : ℝ) (kleinFn u) := sub_nonneg.mpr hle
  change ((min (N : ℝ) (kleinFn u) : ℝ) : ℂ) - ((min (M : ℝ) (kleinFn u) : ℝ) : ℂ) =
    star ((Real.sqrt (max 0 (min (N : ℝ) (kleinFn u) - min (M : ℝ) (kleinFn u))) : ℝ) : ℂ) *
      ((Real.sqrt (max 0 (min (N : ℝ) (kleinFn u) - min (M : ℝ) (kleinFn u))) : ℝ) : ℂ)
  rw [max_eq_right hsub, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hsub, Complex.ofReal_sub]

def clampedLog (R : ℝ) : BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u : ℝ => ((max (-R) (min R u) : ℝ) : ℂ))
    (by fun_prop) (|R|) (fun u => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      by_cases hR : 0 ≤ R
      · rw [abs_of_nonneg hR, abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      · push Not at hR
        rw [abs_of_neg hR, abs_le]
        have hmin : min R u ≤ R := min_le_left _ _
        have hmax : max (-R) (min R u) = -R := max_eq_left (by linarith)
        rw [hmax]
        exact ⟨by linarith, le_rfl⟩)

theorem clampedLog_apply (R u : ℝ) :
    clampedLog R u = ((max (-R) (min R u) : ℝ) : ℂ) := rfl

def arakiApprox (S : RelativeCyclicSeparatingData H) (M : ℕ) : ℝ :=
  (inner ℂ S.psi (S.D.calculus (arakiCutoff M) S.psi)).re

def arakiRelativeEntropy (S : RelativeCyclicSeparatingData H) : ENNReal :=
  ⨆ M : ℕ, ENNReal.ofReal (arakiApprox S M)

theorem arakiApprox_eq_norm_sq (S : RelativeCyclicSeparatingData H) (M : ℕ) :
    arakiApprox S M = ‖S.D.calculus (arakiCutoffRoot M) S.psi‖ ^ 2 := by
  unfold arakiApprox
  rw [← arakiCutoffRoot_star_mul M, map_mul, map_star]
  change (inner ℂ S.psi ((ContinuousLinearMap.adjoint (S.D.calculus (arakiCutoffRoot M)))
    (S.D.calculus (arakiCutoffRoot M) S.psi))).re = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem arakiApprox_nonneg (S : RelativeCyclicSeparatingData H) (M : ℕ) :
    0 ≤ arakiApprox S M := by
  rw [arakiApprox_eq_norm_sq]
  exact sq_nonneg _

theorem arakiApprox_mono (S : RelativeCyclicSeparatingData H) {M N : ℕ} (hMN : M ≤ N) :
    arakiApprox S M ≤ arakiApprox S N := by
  have hdiff : arakiApprox S N - arakiApprox S M =
      ‖S.D.calculus (arakiCutoffDiffRoot M N) S.psi‖ ^ 2 := by
    unfold arakiApprox
    rw [← Complex.sub_re, ← inner_sub_right, ← _root_.sub_apply, ← map_sub,
      arakiCutoff_sub_eq_star_mul hMN, map_mul, map_star]
    change (inner ℂ S.psi ((ContinuousLinearMap.adjoint (S.D.calculus (arakiCutoffDiffRoot M N)))
      (S.D.calculus (arakiCutoffDiffRoot M N) S.psi))).re = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  linarith [sq_nonneg ‖S.D.calculus (arakiCutoffDiffRoot M N) S.psi‖]

theorem arakiRelativeEntropy_eq_neg_inner_log (S : RelativeCyclicSeparatingData H)
    {R : ℝ} (hsupp : S.D.HasSpectralSupport (Icc (-R) R) S.psi) :
    0 ≤ -(inner ℂ S.psi (S.D.calculus (clampedLog R) S.psi)).re ∧
    arakiRelativeEntropy S =
      ENNReal.ofReal (-(inner ℂ S.psi (S.D.calculus (clampedLog R) S.psi)).re) := by
  have hhalf : S.D.calculus (RealSpectralCalculus.upperHalfExponential R) S.psi = S.J.symm S.phi :=
    tendsto_nhds_unique (hsupp.halfGraph (fun _ hu => hu.2)) S.psi_mem_halfGraph
  have hexp_inner : inner ℂ S.psi
      (S.D.calculus (RealSpectralCalculus.upperHalfExponential R *
        RealSpectralCalculus.upperHalfExponential R) S.psi) = 1 := by
    have hsa : star (RealSpectralCalculus.upperHalfExponential R) =
        RealSpectralCalculus.upperHalfExponential R := by
      ext u
      change star (Real.exp (min R u / 2) : ℂ) = (Real.exp (min R u / 2) : ℂ)
      exact Complex.conj_ofReal _
    nth_rw 1 [← hsa]
    rw [map_mul, map_star]
    change inner ℂ S.psi
      (ContinuousLinearMap.adjoint (S.D.calculus (RealSpectralCalculus.upperHalfExponential R))
        (S.D.calculus (RealSpectralCalculus.upperHalfExponential R) S.psi)) = 1
    rw [ContinuousLinearMap.adjoint_inner_right, hhalf, inner_self_eq_norm_sq_to_K,
      S.J.symm.norm_map, S.norm_phi]
    norm_num
  have hpsi_inner : inner ℂ S.psi S.psi = 1 := by
    rw [inner_self_eq_norm_sq_to_K, S.norm_psi]
    norm_num
  have hlarge : ∀ M : ℕ, Real.exp R + R ≤ (M : ℝ) →
      arakiApprox S M = -(inner ℂ S.psi (S.D.calculus (clampedLog R) S.psi)).re := by
    intro M hM
    have hcongr : S.D.calculus (arakiCutoff M) S.psi =
        S.D.calculus (RealSpectralCalculus.upperHalfExponential R *
          RealSpectralCalculus.upperHalfExponential R - 1 - clampedLog R) S.psi := by
      apply hsupp.congr
      intro u hu
      have hklein : kleinFn u ≤ (M : ℝ) := by
        unfold kleinFn
        have hexp : Real.exp u ≤ Real.exp R := Real.exp_le_exp.mpr hu.2
        linarith [hu.1]
      have hminM : min (M : ℝ) (kleinFn u) = kleinFn u := min_eq_right hklein
      have hcl : max (-R) (min R u) = u := by
        rw [min_eq_right hu.2, max_eq_right hu.1]
      have hesq : (Real.exp (min R u / 2) : ℂ) * (Real.exp (min R u / 2) : ℂ) =
          ((Real.exp u : ℝ) : ℂ) := by
        rw [min_eq_right hu.2, ← Complex.ofReal_mul, ← Real.exp_add, add_halves]
      change ((min (M : ℝ) (kleinFn u) : ℝ) : ℂ) =
        (Real.exp (min R u / 2) : ℂ) * (Real.exp (min R u / 2) : ℂ) - 1 -
          ((max (-R) (min R u) : ℝ) : ℂ)
      rw [hminM, hcl, hesq]
      unfold kleinFn
      push_cast
      ring
    unfold arakiApprox
    rw [hcongr, map_sub, map_sub, map_one, _root_.sub_apply, _root_.sub_apply,
      _root_.one_apply_eq_self, inner_sub_right, inner_sub_right, hexp_inner, hpsi_inner,
      sub_self, zero_sub, Complex.neg_re]
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge (Real.exp R + R)
  have hval := hlarge M₀ hM₀
  have hnn : 0 ≤ -(inner ℂ S.psi (S.D.calculus (clampedLog R) S.psi)).re := by
    rw [← hval]
    exact arakiApprox_nonneg S M₀
  refine ⟨hnn, le_antisymm ?_ ?_⟩
  · refine iSup_le fun M => ENNReal.ofReal_le_ofReal ?_
    rw [← hval]
    rcases le_total M M₀ with hle | hge
    · exact arakiApprox_mono S hle
    · rw [hlarge M (hM₀.trans (Nat.cast_le.mpr hge)), hval]
  · rw [← hval]
    exact le_iSup (fun M : ℕ => ENNReal.ofReal (arakiApprox S M)) M₀

private def originBump (δ : ℝ) : BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u : ℝ => ((max 0 (min 1 (2 - 2 * |u| / δ)) : ℝ) : ℂ))
    (by fun_prop) 1 (fun u => by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _))

private theorem originBump_norm_le (δ : ℝ) (u : ℝ) : ‖originBump δ u‖ ≤ 1 := by
  change ‖((max 0 (min 1 (2 - 2 * |u| / δ)) : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

private theorem originBump_eq_one {δ u : ℝ} (hδ : 0 < δ) (hu : |u| ≤ δ / 2) :
    originBump δ u = 1 := by
  change ((max 0 (min 1 (2 - 2 * |u| / δ)) : ℝ) : ℂ) = 1
  have hle : 2 * |u| / δ ≤ 1 := (div_le_one hδ).mpr (by linarith)
  rw [min_eq_left (by linarith), max_eq_right zero_le_one, Complex.ofReal_one]

private theorem originBump_eq_zero {δ u : ℝ} (hδ : 0 < δ) (hu : δ ≤ |u|) :
    originBump δ u = 0 := by
  change ((max 0 (min 1 (2 - 2 * |u| / δ)) : ℝ) : ℂ) = 0
  have hge : 2 ≤ 2 * |u| / δ := (le_div_iff₀ hδ).mpr (by linarith)
  rw [min_eq_right (by linarith), max_eq_left (by linarith), Complex.ofReal_zero]

private theorem hasSpectralSupport_zero_of_arakiCutoff_one_zero
    {D : RealSpectralCalculus H} {x : H} (hx : D.calculus (arakiCutoff 1) x = 0) :
    D.HasSpectralSupport ({0} : Set ℝ) x := by
  intro f hf
  have hf0 : f 0 = 0 := hf 0 rfl
  apply norm_le_zero_iff.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  have hε' : 0 < ε / (‖x‖ + 1) := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := 0))
    (ε / (‖x‖ + 1)) hε'
  let χ := originBump δ
  let f₁ := f * χ
  let f₂ := f * (1 - χ)
  have hf_split : f = f₁ + f₂ := by
    ext u
    change f u = f u * χ u + f u * (1 - χ u)
    ring
  have hf₁_norm : ‖f₁‖ ≤ ε / (‖x‖ + 1) := by
    apply (BoundedContinuousFunction.norm_le hε'.le).mpr
    intro u
    change ‖f u * χ u‖ ≤ _
    rw [norm_mul]
    by_cases hu : |u| < δ
    · have hfu : ‖f u‖ < ε / (‖x‖ + 1) := by
        have hb := hball (by simpa [Real.dist_eq] using hu)
        simpa only [hf0, dist_zero_right] using hb
      exact (mul_le_mul_of_nonneg_left (originBump_norm_le δ u) (norm_nonneg _)).trans
        (by simpa only [mul_one] using hfu.le)
    · rw [originBump_eq_zero hδ (not_lt.mp hu), norm_zero, mul_zero]
      exact hε'.le
  let c : ℝ := min 1 (min (kleinFn (δ / 2)) (kleinFn (-(δ / 2))))
  have hc_pos : 0 < c := lt_min zero_lt_one (lt_min
    (kleinFn_pos_of_ne_zero (by positivity))
    (kleinFn_pos_of_ne_zero (by linarith)))
  have hge_c : ∀ u : ℝ, δ / 2 ≤ |u| → c ≤ min (1 : ℝ) (kleinFn u) := fun u hu =>
    min_le_min_left 1 (kleinFn_ge_of_abs_ge (half_pos hδ) hu)
  let q : ℝ → ℂ := fun u => f₂ u / ((max c (min (1 : ℝ) (kleinFn u)) : ℝ) : ℂ)
  have hden_pos : ∀ u : ℝ, 0 < max c (min (1 : ℝ) (kleinFn u)) := fun u =>
    lt_of_lt_of_le hc_pos (le_max_left _ _)
  have hq_cont : Continuous q := by
    apply f₂.continuous.div
    · apply Complex.continuous_ofReal.comp
      unfold kleinFn
      fun_prop
    · intro u
      exact Complex.ofReal_ne_zero.mpr (hden_pos u).ne'
  let qBCF : BoundedContinuousFunction ℝ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup q hq_cont (‖f₂‖ / c) (fun u => by
      change ‖f₂ u / ((max c (min (1 : ℝ) (kleinFn u)) : ℝ) : ℂ)‖ ≤ ‖f₂‖ / c
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hden_pos u).le]
      exact div_le_div₀ (norm_nonneg f₂) (f₂.norm_coe_le_norm u) hc_pos (le_max_left _ _))
  have hf₂_eq : f₂ = qBCF * arakiCutoff 1 := by
    ext u
    change f₂ u = (f₂ u / ((max c (min (1 : ℝ) (kleinFn u)) : ℝ) : ℂ)) *
      ((min ((1 : ℕ) : ℝ) (kleinFn u) : ℝ) : ℂ)
    by_cases hu : |u| ≤ δ / 2
    · have h1 : f₂ u = 0 := by
        change f u * (1 - χ u) = 0
        rw [originBump_eq_one hδ hu, sub_self, mul_zero]
      rw [h1, zero_div, zero_mul]
    · have hge := hge_c u (le_of_not_ge hu)
      simp only [Nat.cast_one]
      rw [max_eq_right hge,
        div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hc_pos hge).ne')]
  have hf₂_zero : D.calculus f₂ x = 0 := by
    rw [hf₂_eq, map_mul]
    change D.calculus qBCF (D.calculus (arakiCutoff 1) x) = 0
    rw [hx, map_zero]
  rw [hf_split, map_add, _root_.add_apply, hf₂_zero, add_zero]
  calc ‖D.calculus f₁ x‖ ≤ ‖f₁‖ * ‖x‖ := D.norm_calculus_apply_le f₁ x
    _ ≤ (ε / (‖x‖ + 1)) * ‖x‖ := mul_le_mul_of_nonneg_right hf₁_norm (norm_nonneg x)
    _ ≤ ε := by
      have hp : 0 < ‖x‖ + 1 := by positivity
      have he : ε / (‖x‖ + 1) * (‖x‖ + 1) = ε := div_mul_cancel₀ _ hp.ne'
      have hq' : 0 < ε / (‖x‖ + 1) := div_pos hε hp
      nlinarith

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

private theorem weightedPullback_logitInv :
    weightedPullback logitInvBCF = intervalWeight * intervalCoordinate := by
  ext r
  by_cases h0 : r.val = 0
  · simp [weightedPullback_apply, intervalWeight, intervalCoordinate, h0]
  by_cases h1 : r.val = 1
  · simp [weightedPullback_apply, intervalWeight, intervalCoordinate, h1]
  have hr0 : 0 < r.val := lt_of_le_of_ne r.property.1 (Ne.symm h0)
  have hr1 : r.val < 1 := lt_of_le_of_ne r.property.2 h1
  have hq : 0 < (1 - r.val) / r.val := div_pos (by linarith) hr0
  change intervalWeight r * ((1 / (1 + Real.exp (Real.log ((1 - r.val) / r.val))) : ℝ) : ℂ) =
    intervalWeight r * (r.val : ℂ)
  rw [Real.exp_log hq]
  congr 1
  have halg : 1 / (1 + (1 - r.val) / r.val) = r.val := by
    field_simp [hr0.ne']
    ring
  rw [halg]

private theorem weightedPullback_logitRootWeight :
    weightedPullback logitRootWeightBCF = intervalWeight * (intervalRoot * intervalCoRoot) := by
  ext r
  by_cases h0 : r.val = 0
  · simp [weightedPullback_apply, intervalWeight, intervalCoordinate, h0]
  by_cases h1 : r.val = 1
  · simp [weightedPullback_apply, intervalWeight, intervalCoordinate, h1]
  have hr0 : 0 < r.val := lt_of_le_of_ne r.property.1 (Ne.symm h0)
  have hr1 : r.val < 1 := lt_of_le_of_ne r.property.2 h1
  have hq : 0 < (1 - r.val) / r.val := div_pos (by linarith) hr0
  have he : Real.exp (Real.log ((1 - r.val) / r.val) / 2) = Real.sqrt ((1 - r.val) / r.val) := by
    apply (sq_eq_sq₀ (Real.exp_pos _).le (Real.sqrt_nonneg _)).mp
    have hsq : Real.exp (Real.log ((1 - r.val) / r.val) / 2) ^ 2 =
        Real.exp (Real.log ((1 - r.val) / r.val)) := by
      rw [sq, ← Real.exp_add, add_halves]
    rw [hsq, Real.exp_log hq, Real.sq_sqrt hq.le]
  change intervalWeight r * ((Real.exp (Real.log ((1 - r.val) / r.val) / 2) /
    (1 + Real.exp (Real.log ((1 - r.val) / r.val))) : ℝ) : ℂ) =
    intervalWeight r * ((Real.sqrt r.val : ℂ) * (Real.sqrt (1 - r.val) : ℂ))
  rw [he, Real.exp_log hq, Real.sqrt_div (by linarith : 0 ≤ 1 - r.val), ← Complex.ofReal_mul]
  congr 2
  have hsr : Real.sqrt r.val * Real.sqrt r.val = r.val := Real.mul_self_sqrt hr0.le
  have hsr0 : Real.sqrt r.val ≠ 0 := (Real.sqrt_pos.mpr hr0).ne'
  field_simp [hr0.ne', hsr0]
  nlinarith [hsr]

private def realToComplexCM : C(UnitInterval, ℝ) →ₐ[ℝ] C(UnitInterval, ℂ) where
  toFun f := ⟨fun r => (f r : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  map_one' := by ext r; simp
  map_mul' f g := by ext r; simp
  map_zero' := by ext r; simp
  map_add' f g := by ext r; simp
  commutes' r := by ext t; simp

private theorem realToComplexCM_continuous : Continuous realToComplexCM :=
  ContinuousMap.continuous_postcomp ⟨Complex.ofReal, Complex.continuous_ofReal⟩

private theorem intervalCalculus_real_apply_of_eigenvalue (S : RelativeCyclicSeparatingData H)
    {x : H} {r₀ : UnitInterval} (hx : S.A x = (r₀.val : ℂ) • x) (g : C(UnitInterval, ℝ)) :
    S.intervalCalculus (realToComplexCM g) x = (g r₀ : ℂ) • x := by
  have hcl : IsClosed {f : C(UnitInterval, ℝ) |
      S.intervalCalculus (realToComplexCM f) x = (f r₀ : ℂ) • x} :=
    isClosed_eq
      ((ContinuousLinearMap.apply ℂ H x).continuous.comp
        (S.intervalCalculus_continuous.comp realToComplexCM_continuous))
      ((Complex.continuous_ofReal.comp (ContinuousMap.evalCLM ℝ r₀).continuous).smul
        continuous_const)
  induction g using ContinuousMap.induction_on_of_compact with
  | const c =>
    have hconst : realToComplexCM (ContinuousMap.const _ c) =
        (c : ℂ) • (1 : C(UnitInterval, ℂ)) := by
      ext r
      simp [realToComplexCM]
    rw [hconst, map_smul, map_one]
    simp
  | id =>
    have hid : realToComplexCM ⟨fun r : UnitInterval => r.val, by fun_prop⟩ =
        intervalCoordinate := rfl
    change S.intervalCalculus (realToComplexCM ⟨fun r : UnitInterval => r.val, by fun_prop⟩) x =
      (r₀.val : ℂ) • x
    rw [hid, S.intervalCalculus_coordinate, hx]
  | star_id =>
    simp only [star_trivial]
    have hid : realToComplexCM ⟨fun r : UnitInterval => r.val, by fun_prop⟩ =
        intervalCoordinate := rfl
    change S.intervalCalculus (realToComplexCM ⟨fun r : UnitInterval => r.val, by fun_prop⟩) x =
      (r₀.val : ℂ) • x
    rw [hid, S.intervalCalculus_coordinate, hx]
  | add f₁ f₂ h₁ h₂ =>
    rw [map_add, map_add, _root_.add_apply, h₁, h₂, _root_.add_apply,
      Complex.ofReal_add, add_smul]
  | mul f₁ f₂ h₁ h₂ =>
    rw [map_mul, map_mul]
    change S.intervalCalculus (realToComplexCM f₁) (S.intervalCalculus (realToComplexCM f₂) x) =
      ((f₁ r₀ * f₂ r₀ : ℝ) : ℂ) • x
    rw [h₂, map_smul, h₁, Complex.ofReal_mul, smul_smul, mul_comm]
  | frequently f hf =>
    have hmem : f ∈ closure {g : C(UnitInterval, ℝ) |
        S.intervalCalculus (realToComplexCM g) x = (g r₀ : ℂ) • x} :=
      mem_closure_of_frequently_of_tendsto hf tendsto_id
    rwa [hcl.closure_eq] at hmem

private theorem intervalCalculus_apply_of_eigenvalue (S : RelativeCyclicSeparatingData H)
    {x : H} {r₀ : UnitInterval} (hx : S.A x = (r₀.val : ℂ) • x) (g : C(UnitInterval, ℂ)) :
    S.intervalCalculus g x = g r₀ • x := by
  let gre : C(UnitInterval, ℝ) := ⟨fun r => (g r).re, Complex.continuous_re.comp g.continuous⟩
  let gim : C(UnitInterval, ℝ) := ⟨fun r => (g r).im, Complex.continuous_im.comp g.continuous⟩
  have hsplit : g = realToComplexCM gre + Complex.I • realToComplexCM gim := by
    ext r
    change g r = ((g r).re : ℂ) + Complex.I * ((g r).im : ℂ)
    rw [mul_comm, Complex.re_add_im]
  rw [hsplit, map_add, map_smul, _root_.add_apply, _root_.smul_apply,
    intervalCalculus_real_apply_of_eigenvalue S hx gre,
    intervalCalculus_real_apply_of_eigenvalue S hx gim]
  change ((g r₀).re : ℂ) • x + Complex.I • (((g r₀).im : ℂ) • x) =
    (((g r₀).re : ℂ) + Complex.I * ((g r₀).im : ℂ)) • x
  rw [smul_smul, add_smul]

set_option backward.isDefEq.respectTransparency false in
private theorem same_state_of_arakiRelativeEntropy_eq_zero (S : RelativeCyclicSeparatingData H)
    (hz : arakiRelativeEntropy S = 0) :
    ∀ a : H →L[ℂ] H, a ∈ S.M → inner ℂ S.psi (a S.psi) = inner ℂ S.phi (a S.phi) := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let : S.graph.HasOrthogonalProjection := S.graph_hasProjection
  have h1_le : ENNReal.ofReal (arakiApprox S 1) ≤ 0 :=
    (le_iSup (fun M : ℕ => ENNReal.ofReal (arakiApprox S M)) 1).trans hz.le
  have h1_zero : arakiApprox S 1 = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm h1_le bot_le)) (arakiApprox_nonneg S 1)
  rw [arakiApprox_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h1_zero
  have hk1 : S.D.calculus (arakiCutoff 1) S.psi = 0 := by
    rw [← arakiCutoffRoot_star_mul 1, map_mul, map_star]
    change (star (S.D.calculus (arakiCutoffRoot 1))) (S.D.calculus (arakiCutoffRoot 1) S.psi) = 0
    rw [h1_zero, map_zero]
  have hsupp : S.D.HasSpectralSupport ({0} : Set ℝ) S.psi :=
    hasSpectralSupport_zero_of_arakiCutoff_one_zero hk1
  have hA : S.A S.psi = ((1 / 2 : ℝ) : ℂ) • S.psi := by
    have hcalc : S.D.calculus logitInvBCF = S.A :=
      (S.logCalculus_eq_interval logitInvBCF intervalCoordinate weightedPullback_logitInv).trans
        S.intervalCalculus_coordinate
    have h0 : S.D.calculus (logitInvBCF -
        (((1 / 2 : ℝ) : ℂ) • (1 : BoundedContinuousFunction ℝ ℂ))) S.psi = 0 := by
      apply hsupp
      intro u hu
      rw [mem_singleton_iff.mp hu]
      change ((1 / (1 + Real.exp 0) : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * 1 = 0
      norm_num
    rw [map_sub, map_smul, map_one, hcalc, _root_.sub_apply,
      _root_.smul_apply, _root_.one_apply_eq_self, sub_eq_zero] at h0
    exact h0
  have hQ : S.Q S.psi = ((1 / 2 : ℝ) : ℂ) • S.psi := by
    have hcalc : S.D.calculus logitRootWeightBCF = S.Q := by
      rw [← S.rootA_mul_coRootA]
      exact (S.logCalculus_eq_interval logitRootWeightBCF (intervalRoot * intervalCoRoot)
        weightedPullback_logitRootWeight).trans (map_mul S.intervalCalculus _ _)
    have h0 : S.D.calculus (logitRootWeightBCF -
        (((1 / 2 : ℝ) : ℂ) • (1 : BoundedContinuousFunction ℝ ℂ))) S.psi = 0 := by
      apply hsupp
      intro u hu
      rw [mem_singleton_iff.mp hu]
      change ((Real.exp (0 / 2) / (1 + Real.exp 0) : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * 1 = 0
      norm_num
    rw [map_sub, map_smul, map_one, hcalc, _root_.sub_apply,
      _root_.smul_apply, _root_.one_apply_eq_self, sub_eq_zero] at h0
    exact h0
  have hJpsi : S.J S.psi = S.phi := by
    have hh0 : (S.psi, S.psi) ∈ S.D.halfGraph := by
      have h1 := hsupp.halfGraph (b := 0) (fun u hu => (mem_singleton_iff.mp hu).le)
      have hfix : S.D.calculus (RealSpectralCalculus.upperHalfExponential 0) S.psi = S.psi :=
        hsupp.fixed (fun u hu => by
          rw [mem_singleton_iff.mp hu]
          change ((Real.exp (min (0 : ℝ) 0 / 2) : ℝ) : ℂ) = 1
          norm_num)
      rwa [hfix] at h1
    have heq : S.psi = S.J.symm S.phi := tendsto_nhds_unique hh0 S.psi_mem_halfGraph
    rw [heq, S.J.apply_symm_apply]
  have hC : S.blockC S.psi = ((1 / 2 : ℝ) : ℂ) • S.phi := by
    rw [← S.Jcl_Q, hQ, ← S.J_apply, map_smulₛₗ, Complex.conj_ofReal, hJpsi]
  have horth : HilbertPair.pair (((1 / 2 : ℝ) : ℂ) • S.psi) (-(((1 / 2 : ℝ) : ℂ) • S.phi)) ∈
      S.graphᗮ := by
    have hp : S.graph.starProjection (HilbertPair.pair S.psi 0) =
        HilbertPair.pair (((1 / 2 : ℝ) : ℂ) • S.psi) (((1 / 2 : ℝ) : ℂ) • S.phi) := by
      rw [S.projection_inl]
      change HilbertPair.pair (S.A S.psi) (S.blockC S.psi) = _
      rw [hA, hC]
    have hsub := Submodule.sub_starProjection_mem_orthogonal (K := S.graph)
      (HilbertPair.pair S.psi 0)
    rw [hp] at hsub
    have heq : HilbertPair.pair S.psi 0 -
        HilbertPair.pair (((1 / 2 : ℝ) : ℂ) • S.psi) (((1 / 2 : ℝ) : ℂ) • S.phi) =
        HilbertPair.pair (((1 / 2 : ℝ) : ℂ) • S.psi) (-(((1 / 2 : ℝ) : ℂ) • S.phi)) := by
      apply WithLp.ofLp_injective 2
      ext1
      · change S.psi - ((1 / 2 : ℝ) : ℂ) • S.psi = ((1 / 2 : ℝ) : ℂ) • S.psi
        module
      · change (0 : H) - ((1 / 2 : ℝ) : ℂ) • S.phi = -(((1 / 2 : ℝ) : ℂ) • S.phi)
        simp
    rwa [heq] at hsub
  have hre : ∀ b : H →L[ℂ] H, b ∈ S.M →
      (inner ℂ S.psi (b S.psi)).re = (inner ℂ S.phi (b S.phi)).re := by
    intro b hb
    have h0 := (Submodule.mem_orthogonal S.graph _).mp horth _ (S.core_mem_graph b hb)
    change inner ℝ (b S.psi) (((1 / 2 : ℝ) : ℂ) • S.psi) +
      inner ℝ ((star b) S.phi) (-(((1 / 2 : ℝ) : ℂ) • S.phi)) = 0 at h0
    have h1 : inner ℝ (b S.psi) (((1 / 2 : ℝ) : ℂ) • S.psi) =
        (1 / 2 : ℝ) * (inner ℂ S.psi (b S.psi)).re := by
      rw [real_inner_comm]
      change (inner ℂ (((1 / 2 : ℝ) : ℂ) • S.psi) (b S.psi)).re = _
      rw [inner_smul_left]
      simp
    have h2 : inner ℝ ((star b) S.phi) (-(((1 / 2 : ℝ) : ℂ) • S.phi)) =
        -((1 / 2 : ℝ) * (inner ℂ S.phi (b S.phi)).re) := by
      rw [inner_neg_right, real_inner_comm]
      change -(inner ℂ (((1 / 2 : ℝ) : ℂ) • S.phi) ((star b) S.phi)).re = _
      rw [inner_smul_left, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
      have hs : (inner ℂ (b S.phi) S.phi).re = (inner ℂ S.phi (b S.phi)).re :=
        inner_re_symm (𝕜 := ℂ) (b S.phi) S.phi
      simp [hs]
    rw [h1, h2] at h0
    linarith
  intro a ha
  apply Complex.ext
  · exact hre a ha
  · have him := hre ((-Complex.I) • a) (S.M.toStarSubalgebra.smul_mem ha (-Complex.I))
    simp only [_root_.smul_apply, inner_smul_right, Complex.mul_re,
      Complex.neg_re, Complex.I_re, Complex.I_im, zero_mul,
      zero_sub, neg_mul, one_mul, neg_neg] at him
    exact him

set_option backward.isDefEq.respectTransparency false in
private theorem arakiRelativeEntropy_eq_zero_of_same_state (S : RelativeCyclicSeparatingData H)
    (heq : ∀ a : H →L[ℂ] H, a ∈ S.M → inner ℂ S.psi (a S.psi) = inner ℂ S.phi (a S.phi)) :
    arakiRelativeEntropy S = 0 := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let : S.graph.HasOrthogonalProjection := S.graph_hasProjection
  have horth : HilbertPair.pair (((1 / 2 : ℝ) : ℂ) • S.psi) (-(((1 / 2 : ℝ) : ℂ) • S.phi)) ∈
      S.graphᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    have hcl : (S.graph : Set (HilbertPair H)) ⊆
        {p : HilbertPair H | inner ℝ p
          (HilbertPair.pair (((1 / 2 : ℝ) : ℂ) • S.psi)
            (-(((1 / 2 : ℝ) : ℂ) • S.phi))) = 0} := by
      apply closure_minimal
      · rintro _ ⟨a, rfl⟩
        change inner ℝ ((a : H →L[ℂ] H) S.psi) (((1 / 2 : ℝ) : ℂ) • S.psi) +
          inner ℝ ((star (a : H →L[ℂ] H)) S.phi) (-(((1 / 2 : ℝ) : ℂ) • S.phi)) = 0
        have h1 : inner ℝ ((a : H →L[ℂ] H) S.psi) (((1 / 2 : ℝ) : ℂ) • S.psi) =
            (1 / 2 : ℝ) * (inner ℂ S.psi ((a : H →L[ℂ] H) S.psi)).re := by
          rw [real_inner_comm]
          change (inner ℂ (((1 / 2 : ℝ) : ℂ) • S.psi) ((a : H →L[ℂ] H) S.psi)).re = _
          rw [inner_smul_left]
          simp
        have h2 : inner ℝ ((star (a : H →L[ℂ] H)) S.phi) (-(((1 / 2 : ℝ) : ℂ) • S.phi)) =
            -((1 / 2 : ℝ) * (inner ℂ S.phi ((a : H →L[ℂ] H) S.phi)).re) := by
          rw [inner_neg_right, real_inner_comm]
          change -(inner ℂ (((1 / 2 : ℝ) : ℂ) • S.phi) ((star (a : H →L[ℂ] H)) S.phi)).re = _
          rw [inner_smul_left, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_right]
          have hs : (inner ℂ ((a : H →L[ℂ] H) S.phi) S.phi).re =
              (inner ℂ S.phi ((a : H →L[ℂ] H) S.phi)).re :=
            inner_re_symm (𝕜 := ℂ) ((a : H →L[ℂ] H) S.phi) S.phi
          simp [hs]
        rw [h1, h2, heq a a.property, add_neg_cancel]
      · exact isClosed_eq (by fun_prop) continuous_const
    exact hcl hv
  have hmem : HilbertPair.pair (((1 / 2 : ℝ) : ℂ) • S.psi) (((1 / 2 : ℝ) : ℂ) • S.phi) ∈
      S.graph := by
    have h1 := S.graph.smul_mem (1 / 2 : ℝ) (S.core_mem_graph 1 (one_mem S.M))
    rw [star_one, _root_.one_apply_eq_self, _root_.one_apply_eq_self] at h1
    have heq1 : (1 / 2 : ℝ) • HilbertPair.pair S.psi S.phi =
        HilbertPair.pair (((1 / 2 : ℝ) : ℂ) • S.psi) (((1 / 2 : ℝ) : ℂ) • S.phi) := by
      apply WithLp.ofLp_injective 2
      ext1
      · change (1 / 2 : ℝ) • S.psi = ((1 / 2 : ℝ) : ℂ) • S.psi
        exact (Complex.coe_smul (1 / 2 : ℝ) S.psi).symm
      · change (1 / 2 : ℝ) • S.phi = ((1 / 2 : ℝ) : ℂ) • S.phi
        exact (Complex.coe_smul (1 / 2 : ℝ) S.phi).symm
    rwa [heq1] at h1
  have hsplit : HilbertPair.pair S.psi 0 =
      HilbertPair.pair (((1 / 2 : ℝ) : ℂ) • S.psi) (((1 / 2 : ℝ) : ℂ) • S.phi) +
      HilbertPair.pair (((1 / 2 : ℝ) : ℂ) • S.psi) (-(((1 / 2 : ℝ) : ℂ) • S.phi)) := by
    apply WithLp.ofLp_injective 2
    ext1
    · change S.psi = ((1 / 2 : ℝ) : ℂ) • S.psi + ((1 / 2 : ℝ) : ℂ) • S.psi
      module
    · change (0 : H) = ((1 / 2 : ℝ) : ℂ) • S.phi + -(((1 / 2 : ℝ) : ℂ) • S.phi)
      simp
  have hproj : S.graph.starProjection (HilbertPair.pair S.psi 0) =
      HilbertPair.pair (((1 / 2 : ℝ) : ℂ) • S.psi) (((1 / 2 : ℝ) : ℂ) • S.phi) := by
    rw [hsplit, map_add, S.graph.starProjection_eq_self_iff.mpr hmem,
      S.graph.starProjection_apply_eq_zero_iff.mpr horth, add_zero]
  have hA : S.A S.psi = ((1 / 2 : ℝ) : ℂ) • S.psi :=
    congrArg (WithLp.fstL 2 ℝ H H) hproj
  let half : UnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hK : S.K S.psi = ((1 / 4 : ℝ) : ℂ) • S.psi := by
    change S.A S.psi - S.A (S.A S.psi) = _
    rw [hA, map_smul, hA, smul_smul]
    module
  have hcalc : ∀ f : BoundedContinuousFunction ℝ ℂ, S.D.calculus f S.psi = f 0 • S.psi := by
    intro f
    have hw := S.logCalculus_weighted f S.psi
    rw [hK, map_smul,
      intervalCalculus_apply_of_eigenvalue (r₀ := half) S hA (weightedPullback f)] at hw
    have hval : weightedPullback f half = ((1 / 4 : ℝ) : ℂ) * f 0 := by
      simp only [weightedPullback_apply, intervalWeight, _root_.mul_apply,
        _root_.sub_apply, _root_.one_apply, intervalCoordinate,
        ContinuousMap.coe_mk, intervalLogit, half]
      have hlog : Real.log ((1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ)) = 0 := by norm_num
      rw [hlog]
      push_cast
      ring
    rw [hval] at hw
    have h4 := congrArg (fun v : H => (4 : ℂ) • v) hw
    simp only [smul_smul] at h4
    have hc1 : (4 : ℂ) * ((1 / 4 : ℝ) : ℂ) = 1 := by norm_num
    have hc2 : (4 : ℂ) * (((1 / 4 : ℝ) : ℂ) * f 0) = f 0 := by
      rw [← mul_assoc, hc1, one_mul]
    rw [hc1, one_smul, hc2] at h4
    exact h4
  refine le_antisymm (iSup_le fun M => ?_) bot_le
  have hM0 : arakiApprox S M = 0 := by
    unfold arakiApprox
    rw [hcalc (arakiCutoff M)]
    have h0 : arakiCutoff M 0 = 0 := by
      simp [arakiCutoff_apply, kleinFn_zero]
    rw [h0, zero_smul, inner_zero_right, Complex.zero_re]
  rw [hM0, ENNReal.ofReal_zero]

theorem arakiRelativeEntropy_eq_zero_iff (S : RelativeCyclicSeparatingData H) :
    arakiRelativeEntropy S = 0 ↔
      ∀ a : H →L[ℂ] H, a ∈ S.M → inner ℂ S.psi (a S.psi) = inner ℂ S.phi (a S.phi) :=
  ⟨same_state_of_arakiRelativeEntropy_eq_zero S, arakiRelativeEntropy_eq_zero_of_same_state S⟩

theorem arakiRelativeEntropy_self (S : CyclicSeparatingData H) :
    arakiRelativeEntropy (RelativeCyclicSeparatingData.ofCyclicSeparating S) = 0 :=
  (arakiRelativeEntropy_eq_zero_iff _).mpr fun _ _ => rfl

end ArakiFunctional

section FiniteDimensionalBridge

variable {d : Type u} [Fintype d] [DecidableEq d]

private theorem posDef_eigenvalues_pos {M : Matrix d d ℂ} (hM : M.PosDef) (i : d) :
    0 < hM.isHermitian.eigenvalues i := by
  have hv : hM.isHermitian.eigenvectorBasis i ≠ 0 :=
    hM.isHermitian.eigenvectorBasis.orthonormal.ne_zero i
  have hof : (hM.isHermitian.eigenvectorBasis i).ofLp ≠ 0 := fun h =>
    hv (WithLp.ofLp_injective 2 h)
  have hpos := posDef_dot_pos hM hof
  rw [hM.isHermitian.mulVec_eigenvectorBasis i, dotProduct_smul, Complex.real_smul] at hpos
  have hnorm : star (hM.isHermitian.eigenvectorBasis i).ofLp ⬝ᵥ
      (hM.isHermitian.eigenvectorBasis i).ofLp = 1 := by
    have h1 := hM.isHermitian.eigenvectorBasis.orthonormal.1 i
    have hin : inner ℂ (hM.isHermitian.eigenvectorBasis i)
        (hM.isHermitian.eigenvectorBasis i) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, h1]
      norm_num
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hin
    exact hin
  rw [hnorm, mul_one] at hpos
  exact Complex.zero_lt_real.mp hpos

private theorem posDef_ker_eq_bot {A : HermitianMat d ℂ} (hA : A.mat.PosDef) : A.ker = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  rw [HermitianMat.ker, LinearMap.mem_ker] at hv
  by_contra hne
  have hof : v.ofLp ≠ 0 := fun h => hne (WithLp.ofLp_injective 2 h)
  have hpos := posDef_dot_pos hA hof
  have hmul : A.mat.mulVec v.ofLp = 0 := congrArg WithLp.ofLp hv
  rw [hmul, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

private def invSqrtMat (A : HermitianMat d ℂ) : Matrix d d ℂ :=
  (A.cfc (fun x => (Real.sqrt x)⁻¹)).mat

private theorem sqrtMat_mul_invSqrtMat {A : HermitianMat d ℂ} (hA : A.mat.PosDef) :
    A.sqrt.mat * invSqrtMat A = 1 := by
  unfold invSqrtMat
  rw [HermitianMat.sqrt, ← HermitianMat.mat_cfc_mul_apply]
  have h1 : A.cfc (fun x => Real.sqrt x * (Real.sqrt x)⁻¹) = 1 := by
    apply HermitianMat.ext
    rw [HermitianMat.cfc_mat_eq, HermitianMat.mat_one]
    have hdiag : Matrix.diagonal (fun i =>
        ((Real.sqrt (A.H.eigenvalues i) * (Real.sqrt (A.H.eigenvalues i))⁻¹ : ℝ) : ℂ)) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have hp : 0 < Real.sqrt (A.H.eigenvalues i) :=
          Real.sqrt_pos.mpr (posDef_eigenvalues_pos hA i)
        rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_inv_cancel₀ hp.ne',
          Complex.ofReal_one]
      · rw [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [hdiag, Matrix.mul_one, unitary_mul_conj A.H.eigenvectorUnitary]
  rw [h1, HermitianMat.mat_one]

private theorem invSqrtMat_mul_sqrtMat {A : HermitianMat d ℂ} (hA : A.mat.PosDef) :
    invSqrtMat A * A.sqrt.mat = 1 := by
  unfold invSqrtMat
  rw [HermitianMat.sqrt, ← HermitianMat.mat_cfc_mul_apply]
  have h1 : A.cfc (fun x => (Real.sqrt x)⁻¹ * Real.sqrt x) = 1 := by
    apply HermitianMat.ext
    rw [HermitianMat.cfc_mat_eq, HermitianMat.mat_one]
    have hdiag : Matrix.diagonal (fun i =>
        (((Real.sqrt (A.H.eigenvalues i))⁻¹ * Real.sqrt (A.H.eigenvalues i) : ℝ) : ℂ)) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have hp : 0 < Real.sqrt (A.H.eigenvalues i) :=
          Real.sqrt_pos.mpr (posDef_eigenvalues_pos hA i)
        rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, inv_mul_cancel₀ hp.ne',
          Complex.ofReal_one]
      · rw [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [hdiag, Matrix.mul_one, unitary_mul_conj A.H.eigenvectorUnitary]
  rw [h1, HermitianMat.mat_one]

private theorem sqrtMat_conjTranspose (A : HermitianMat d ℂ) : A.sqrt.matᴴ = A.sqrt.mat :=
  A.sqrt.H.eq

private theorem sqrtMat_mul_self (ρ : MState d) : ρ.M.sqrt.mat * ρ.M.sqrt.mat = ρ.M.mat := by
  simpa only [HermitianMat.mat_pow, sq] using
    congrArg HermitianMat.mat (HermitianMat.sqrt_sq ρ.nonneg)

private theorem norm_ofMat_sqrt (ρ : MState d) : ‖ofMat ρ.M.sqrt.mat‖ = 1 := by
  have h : inner ℂ (ofMat ρ.M.sqrt.mat) (ofMat ρ.M.sqrt.mat) = 1 := by
    rw [inner_ofMat, sqrtMat_conjTranspose, sqrtMat_mul_self]
    exact ρ.trace_m
  have h2 : ‖ofMat ρ.M.sqrt.mat‖ ^ 2 = 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), h, RCLike.one_re]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2

def finiteRelativeData (ρ σ : MState d) (hρ : ρ.M.mat.PosDef) (hσ : σ.M.mat.PosDef) :
    RelativeCyclicSeparatingData (HS d) where
  M := leftMulVN d
  phi := ofMat σ.M.sqrt.mat
  psi := ofMat ρ.M.sqrt.mat
  norm_phi := norm_ofMat_sqrt σ
  norm_psi := norm_ofMat_sqrt ρ
  cyclic_phi := by
    refine dense_univ.mono fun h _ =>
      ⟨leftMulOp (toMat h * invSqrtMat σ.M), (mem_leftMulVN_iff _).mpr ⟨_, rfl⟩, ?_⟩
    rw [leftMulOp_apply, toMat_ofMat, Matrix.mul_assoc, invSqrtMat_mul_sqrtMat hσ,
      Matrix.mul_one, ofMat_toMat]
  separating_phi := by
    intro a ha hzero
    obtain ⟨A, rfl⟩ := (mem_leftMulVN_iff a).mp ha
    have hm : A * σ.M.sqrt.mat = 0 := congrArg toMat hzero
    have hA : A = 0 := by
      calc A = A * (σ.M.sqrt.mat * invSqrtMat σ.M) := by
            rw [sqrtMat_mul_invSqrtMat hσ, Matrix.mul_one]
        _ = (A * σ.M.sqrt.mat) * invSqrtMat σ.M := (Matrix.mul_assoc _ _ _).symm
        _ = 0 := by rw [hm, Matrix.zero_mul]
    subst hA
    ext v ⟨i, j⟩
    simp [leftMulOp_apply, ofMat]
  cyclic_psi := by
    refine dense_univ.mono fun h _ =>
      ⟨leftMulOp (toMat h * invSqrtMat ρ.M), (mem_leftMulVN_iff _).mpr ⟨_, rfl⟩, ?_⟩
    rw [leftMulOp_apply, toMat_ofMat, Matrix.mul_assoc, invSqrtMat_mul_sqrtMat hρ,
      Matrix.mul_one, ofMat_toMat]
  separating_psi := by
    intro a ha hzero
    obtain ⟨A, rfl⟩ := (mem_leftMulVN_iff a).mp ha
    have hm : A * ρ.M.sqrt.mat = 0 := congrArg toMat hzero
    have hA : A = 0 := by
      calc A = A * (ρ.M.sqrt.mat * invSqrtMat ρ.M) := by
            rw [sqrtMat_mul_invSqrtMat hρ, Matrix.mul_one]
        _ = (A * ρ.M.sqrt.mat) * invSqrtMat ρ.M := (Matrix.mul_assoc _ _ _).symm
        _ = 0 := by rw [hm, Matrix.zero_mul]
    subst hA
    ext v ⟨i, j⟩
    simp [leftMulOp_apply, ofMat]

private def hsUnitaryEquiv (U V : 𝐔[d]) : HS d ≃ₗᵢ[ℂ] HS d where
  toFun x := ofMat (U.valᴴ * toMat x * V.val)
  invFun y := ofMat (U.val * toMat y * V.valᴴ)
  left_inv x := by
    change ofMat (U.val * (U.valᴴ * toMat x * V.val) * V.valᴴ) = x
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.val U.valᴴ, unitary_mul_conj U, Matrix.one_mul,
      unitary_mul_conj V, Matrix.mul_one, ofMat_toMat]
  right_inv y := by
    change ofMat (U.valᴴ * (U.val * toMat y * V.valᴴ) * V.val) = y
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.valᴴ U.val, unitary_conj_mul U, Matrix.one_mul,
      unitary_conj_mul V, Matrix.mul_one, ofMat_toMat]
  map_add' x y := by
    change ofMat (U.valᴴ * (toMat x + toMat y) * V.val) =
      ofMat (U.valᴴ * toMat x * V.val) + ofMat (U.valᴴ * toMat y * V.val)
    rw [Matrix.mul_add, Matrix.add_mul]
    rfl
  map_smul' c x := by
    change ofMat (U.valᴴ * (c • toMat x) * V.val) = c • ofMat (U.valᴴ * toMat x * V.val)
    rw [Matrix.mul_smul, Matrix.smul_mul]
    rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
    congr 1
    change inner ℂ (ofMat (U.valᴴ * toMat x * V.val)) (ofMat (U.valᴴ * toMat x * V.val)) =
      inner ℂ (ofMat (toMat x)) (ofMat (toMat x))
    rw [inner_ofMat, inner_ofMat]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm V.valᴴ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.val U.valᴴ, unitary_mul_conj U, Matrix.one_mul,
      unitary_mul_conj V, Matrix.mul_one]

private def diagConjOp (U V : 𝐔[d]) (c : d × d → ℂ) : HS d →L[ℂ] HS d :=
  (hsUnitaryEquiv U V).symm.toContinuousLinearMap.comp
    ((hsDiagOp c).comp (hsUnitaryEquiv U V).toContinuousLinearMap)

private theorem diagConjOp_apply (U V : 𝐔[d]) (c : d × d → ℂ) (x : HS d) :
    diagConjOp U V c x = (hsUnitaryEquiv U V).symm (hsDiagOp c (hsUnitaryEquiv U V x)) := rfl

private theorem diagConjOp_one (U V : 𝐔[d]) : diagConjOp U V (fun _ => 1) = 1 := by
  ext x p
  have h1 : hsDiagOp (fun _ : d × d => (1 : ℂ)) (hsUnitaryEquiv U V x) = hsUnitaryEquiv U V x := by
    ext q
    simp [hsDiagOp_apply]
  change ((hsUnitaryEquiv U V).symm (hsDiagOp (fun _ => 1) (hsUnitaryEquiv U V x))) p = x p
  rw [h1, LinearIsometryEquiv.symm_apply_apply]

private theorem diagConjOp_add (U V : 𝐔[d]) (c₁ c₂ : d × d → ℂ) :
    diagConjOp U V (fun p => c₁ p + c₂ p) = diagConjOp U V c₁ + diagConjOp U V c₂ := by
  ext x p
  have h1 : hsDiagOp (fun q => c₁ q + c₂ q) (hsUnitaryEquiv U V x) =
      hsDiagOp c₁ (hsUnitaryEquiv U V x) + hsDiagOp c₂ (hsUnitaryEquiv U V x) := by
    ext q
    simp [hsDiagOp_apply, add_mul]
  change ((hsUnitaryEquiv U V).symm (hsDiagOp (fun q => c₁ q + c₂ q) (hsUnitaryEquiv U V x))) p =
    ((hsUnitaryEquiv U V).symm (hsDiagOp c₁ (hsUnitaryEquiv U V x)) +
      (hsUnitaryEquiv U V).symm (hsDiagOp c₂ (hsUnitaryEquiv U V x))) p
  rw [h1, map_add]

private theorem diagConjOp_mul (U V : 𝐔[d]) (c₁ c₂ : d × d → ℂ) :
    diagConjOp U V (fun p => c₁ p * c₂ p) = diagConjOp U V c₁ * diagConjOp U V c₂ := by
  ext x p
  have h1 : hsDiagOp (fun q => c₁ q * c₂ q) (hsUnitaryEquiv U V x) =
      hsDiagOp c₁ (hsDiagOp c₂ (hsUnitaryEquiv U V x)) := by
    ext q
    simp [hsDiagOp_apply, mul_assoc]
  change ((hsUnitaryEquiv U V).symm (hsDiagOp (fun q => c₁ q * c₂ q) (hsUnitaryEquiv U V x))) p =
    ((hsUnitaryEquiv U V).symm (hsDiagOp c₁ (hsUnitaryEquiv U V
      ((hsUnitaryEquiv U V).symm (hsDiagOp c₂ (hsUnitaryEquiv U V x)))))) p
  rw [LinearIsometryEquiv.apply_symm_apply, h1]

private theorem diagConjOp_smul (U V : 𝐔[d]) (z : ℂ) (c : d × d → ℂ) :
    diagConjOp U V (fun p => z * c p) = z • diagConjOp U V c := by
  ext x p
  have h1 : hsDiagOp (fun q => z * c q) (hsUnitaryEquiv U V x) =
      z • hsDiagOp c (hsUnitaryEquiv U V x) := by
    ext q
    simp [hsDiagOp_apply, mul_assoc]
  change ((hsUnitaryEquiv U V).symm (hsDiagOp (fun q => z * c q) (hsUnitaryEquiv U V x))) p =
    (z • (hsUnitaryEquiv U V).symm (hsDiagOp c (hsUnitaryEquiv U V x))) p
  rw [h1, map_smul]

private def posDefSqrtRatio (ρ σ : MState d) (i j : d) : ℝ :=
  Real.sqrt (σ.M.H.eigenvalues j) / Real.sqrt (ρ.M.H.eigenvalues i)

private def posDefMixCoord (ρ σ : MState d) (p : d × d) : ℝ :=
  ρ.M.H.eigenvalues p.2 / (ρ.M.H.eigenvalues p.2 + σ.M.H.eigenvalues p.1)

private def posDefMixUnit (ρ σ : MState d) (hρ : ρ.M.mat.PosDef) (hσ : σ.M.mat.PosDef)
    (p : d × d) : UnitInterval :=
  ⟨posDefMixCoord ρ σ p,
    div_nonneg (posDef_eigenvalues_pos hρ p.2).le
      (add_pos (posDef_eigenvalues_pos hρ p.2) (posDef_eigenvalues_pos hσ p.1)).le,
    (div_le_one (add_pos (posDef_eigenvalues_pos hρ p.2) (posDef_eigenvalues_pos hσ p.1))).mpr
      (by linarith [posDef_eigenvalues_pos hσ p.1])⟩

def posDefLogRatio (ρ σ : MState d) (j i : d) : ℝ :=
  Real.log (σ.M.H.eigenvalues j) - Real.log (ρ.M.H.eigenvalues i)

private theorem hsUnitaryEquiv_relTomita (ρ σ : MState d) (w : HS d) :
    hsUnitaryEquiv ρ.M.H.eigenvectorUnitary σ.M.H.eigenvectorUnitary
        (ofMat (invSqrtMat ρ.M * (toMat w)ᴴ * σ.M.sqrt.mat)) =
      (WithLp.equiv 2 (d × d → ℂ)).symm (fun p =>
        ((posDefSqrtRatio ρ σ p.1 p.2 : ℝ) : ℂ) *
          star (hsUnitaryEquiv σ.M.H.eigenvectorUnitary
            ρ.M.H.eigenvectorUnitary w (p.2, p.1))) := by
  let Uρ := ρ.M.H.eigenvectorUnitary
  let Uσ := σ.M.H.eigenvectorUnitary
  let lam := ρ.M.H.eigenvalues
  let mu := σ.M.H.eigenvalues
  ext ⟨i, j⟩
  change (Uρ.valᴴ * (invSqrtMat ρ.M * (toMat w)ᴴ * σ.M.sqrt.mat) * Uσ.val) i j =
    ((Real.sqrt (mu j) / Real.sqrt (lam i) : ℝ) : ℂ) *
      star ((Uσ.valᴴ * toMat w * Uρ.val) j i)
  have hinv : Uρ.valᴴ * invSqrtMat ρ.M =
      Matrix.diagonal (fun k => (((Real.sqrt (lam k))⁻¹ : ℝ) : ℂ)) * Uρ.valᴴ := by
    unfold invSqrtMat
    rw [HermitianMat.cfc_mat_eq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uρ.valᴴ Uρ.val, unitary_conj_mul Uρ, Matrix.one_mul]
  have hsq : σ.M.sqrt.mat * Uσ.val =
      Uσ.val * Matrix.diagonal (fun k => ((Real.sqrt (mu k) : ℝ) : ℂ)) := by
    rw [HermitianMat.sqrt, HermitianMat.cfc_mat_eq]
    simp only [Matrix.mul_assoc]
    rw [unitary_conj_mul Uσ, Matrix.mul_one]
  have hassoc : Uρ.valᴴ * (invSqrtMat ρ.M * (toMat w)ᴴ * σ.M.sqrt.mat) * Uσ.val =
      (Uρ.valᴴ * invSqrtMat ρ.M) * (toMat w)ᴴ * (σ.M.sqrt.mat * Uσ.val) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hinv, hsq]
  have hre : Matrix.diagonal (fun k => (((Real.sqrt (lam k))⁻¹ : ℝ) : ℂ)) * Uρ.valᴴ *
      (toMat w)ᴴ * (Uσ.val * Matrix.diagonal (fun k => ((Real.sqrt (mu k) : ℝ) : ℂ))) =
      Matrix.diagonal (fun k => (((Real.sqrt (lam k))⁻¹ : ℝ) : ℂ)) *
        (Uσ.valᴴ * toMat w * Uρ.val)ᴴ *
        Matrix.diagonal (fun k => ((Real.sqrt (mu k) : ℝ) : ℂ)) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [hre, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply]
  push_cast
  ring

private theorem finiteRelativeData_A_orth_inner (ρ σ : MState d)
    (hρ : ρ.M.mat.PosDef) (hσ : σ.M.mat.PosDef) (x z : HS d) :
    let Uρ := ρ.M.H.eigenvectorUnitary
    let Uσ := σ.M.H.eigenvectorUnitary
    let c : d × d → ℂ := fun p => ((posDefMixCoord ρ σ p : ℝ) : ℂ)
    let ax : HS d := diagConjOp Uσ Uρ c x
    let cx : HS d := ofMat (invSqrtMat ρ.M * (toMat ax)ᴴ * σ.M.sqrt.mat)
    let cz : HS d := ofMat (invSqrtMat ρ.M * (toMat z)ᴴ * σ.M.sqrt.mat)
    (inner ℂ z (x - ax)).re = (inner ℂ cz cx).re := by
  intro Uρ Uσ c ax cx cz
  let lam := ρ.M.H.eigenvalues
  let mu := σ.M.H.eigenvalues
  have hlam : ∀ i, 0 < lam i := posDef_eigenvalues_pos hρ
  have hmu : ∀ j, 0 < mu j := posDef_eigenvalues_pos hσ
  let X := hsUnitaryEquiv Uσ Uρ x
  let Z := hsUnitaryEquiv Uσ Uρ z
  have hax : hsUnitaryEquiv Uσ Uρ ax = hsDiagOp c X :=
    LinearIsometryEquiv.apply_symm_apply _ _
  have h1 : inner ℂ z (x - ax) =
      ∑ p : d × d, (((mu p.1 / (lam p.2 + mu p.1) : ℝ) : ℂ) * X p) * (starRingEnd ℂ) (Z p) := by
    rw [← (hsUnitaryEquiv Uσ Uρ).inner_map_map z (x - ax), map_sub, hax]
    simp only [PiLp.inner_apply, RCLike.inner_apply, PiLp.sub_apply, hsDiagOp_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hden : lam p.2 + mu p.1 ≠ 0 := (add_pos (hlam p.2) (hmu p.1)).ne'
    have hsub : (1 : ℂ) - c p = ((mu p.1 / (lam p.2 + mu p.1) : ℝ) : ℂ) := by
      simp only [c, posDefMixCoord]
      exact_mod_cast (show 1 - lam p.2 / (lam p.2 + mu p.1) = mu p.1 / (lam p.2 + mu p.1) by
        field_simp [hden]; ring)
    have hl : X p - c p * X p = (1 - c p) * X p := by ring
    change (X p - c p * X p) * (starRingEnd ℂ) (Z p) = _
    rw [hl, hsub]
  have h2 : inner ℂ cz cx =
      ∑ p : d × d, (((mu p.1 / (lam p.2 + mu p.1) : ℝ) : ℂ) * Z p) * (starRingEnd ℂ) (X p) := by
    rw [← (hsUnitaryEquiv Uρ Uσ).inner_map_map,
      hsUnitaryEquiv_relTomita ρ σ z, hsUnitaryEquiv_relTomita ρ σ ax]
    simp only [PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    change (((Real.sqrt (mu j) / Real.sqrt (lam i) : ℝ) : ℂ) *
        star (hsUnitaryEquiv Uσ Uρ ax (j, i))) *
      (starRingEnd ℂ) (((Real.sqrt (mu j) / Real.sqrt (lam i) : ℝ) : ℂ) *
        star (hsUnitaryEquiv Uσ Uρ z (j, i))) = _
    rw [hax, hsDiagOp_apply]
    simp only [map_mul, Complex.star_def, starRingEnd_self_apply, Complex.conj_ofReal]
    have hsq1 : Real.sqrt (mu j) * Real.sqrt (mu j) = mu j := Real.mul_self_sqrt (hmu j).le
    have hsq2 : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i := Real.mul_self_sqrt (hlam i).le
    have hden : lam i + mu j ≠ 0 := (add_pos (hlam i) (hmu j)).ne'
    have hratio : (Real.sqrt (mu j) / Real.sqrt (lam i)) *
        (Real.sqrt (mu j) / Real.sqrt (lam i)) * (lam i / (lam i + mu j)) =
        mu j / (lam i + mu j) := by
      have hsr : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr (hlam i)).ne'
      field_simp [hsr, hden]
      nlinarith [hsq1, hsq2]
    have hc_eq : (starRingEnd ℂ) (c (j, i)) = ((lam i / (lam i + mu j) : ℝ) : ℂ) := by
      simp [c, posDefMixCoord, lam, mu]
    rw [hc_eq]
    have hre_mul : ((Real.sqrt (mu j) / Real.sqrt (lam i) : ℝ) : ℂ) *
        ((Real.sqrt (mu j) / Real.sqrt (lam i) : ℝ) : ℂ) *
        ((lam i / (lam i + mu j) : ℝ) : ℂ) = ((mu j / (lam i + mu j) : ℝ) : ℂ) := by
      exact_mod_cast hratio
    change ((Real.sqrt (mu j) / Real.sqrt (lam i) : ℝ) : ℂ) *
        (((lam i / (lam i + mu j) : ℝ) : ℂ) * (starRingEnd ℂ) (X (j, i))) *
        (((Real.sqrt (mu j) / Real.sqrt (lam i) : ℝ) : ℂ) * Z (j, i)) =
      ((mu j / (lam i + mu j) : ℝ) : ℂ) * Z (j, i) * (starRingEnd ℂ) (X (j, i))
    linear_combination (Z (j, i) * (starRingEnd ℂ) (X (j, i))) * hre_mul
  rw [h1, h2, Complex.re_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hconj : (starRingEnd ℂ) ((((mu p.1 / (lam p.2 + mu p.1) : ℝ) : ℂ) * X p) *
      (starRingEnd ℂ) (Z p)) =
      (((mu p.1 / (lam p.2 + mu p.1) : ℝ) : ℂ) * Z p) * (starRingEnd ℂ) (X p) := by
    simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
    ring
  have hre := congrArg Complex.re hconj
  simpa only [Complex.conj_re] using hre

set_option backward.isDefEq.respectTransparency false in
private theorem finiteRelativeData_A_eq (ρ σ : MState d)
    (hρ : ρ.M.mat.PosDef) (hσ : σ.M.mat.PosDef) :
    (finiteRelativeData ρ σ hρ hσ).A =
      diagConjOp σ.M.H.eigenvectorUnitary ρ.M.H.eigenvectorUnitary
        (fun p => ((posDefMixCoord ρ σ p : ℝ) : ℂ)) := by
  let S := finiteRelativeData ρ σ hρ hσ
  let Uρ := ρ.M.H.eigenvectorUnitary
  let Uσ := σ.M.H.eigenvectorUnitary
  let c : d × d → ℂ := fun p => ((posDefMixCoord ρ σ p : ℝ) : ℂ)
  let Afin : HS d →L[ℂ] HS d := diagConjOp Uσ Uρ c
  let : InnerProductSpace ℝ (HS d) := InnerProductSpace.complexToReal
  let : S.graph.HasOrthogonalProjection := S.graph_hasProjection
  apply ContinuousLinearMap.ext
  intro x
  let ax : HS d := Afin x
  let cx : HS d := ofMat (invSqrtMat ρ.M * (toMat ax)ᴴ * σ.M.sqrt.mat)
  have hmem : HilbertPair.pair ax cx ∈ S.graph := by
    let B : Matrix d d ℂ := toMat ax * invSqrtMat ρ.M
    have hB : leftMulOp B ∈ S.M := (mem_leftMulVN_iff _).mpr ⟨B, rfl⟩
    have h1 : leftMulOp B S.psi = ax := by
      change ofMat (toMat ax * invSqrtMat ρ.M * ρ.M.sqrt.mat) = ax
      rw [Matrix.mul_assoc, invSqrtMat_mul_sqrtMat hρ, Matrix.mul_one, ofMat_toMat]
    have h2 : (star (leftMulOp B)) S.phi = cx := by
      rw [leftMulOp_star]
      change ofMat ((toMat ax * invSqrtMat ρ.M)ᴴ * σ.M.sqrt.mat) = cx
      have hinvH : (invSqrtMat ρ.M)ᴴ = invSqrtMat ρ.M :=
        (ρ.M.cfc (fun t => (Real.sqrt t)⁻¹)).H.eq
      rw [Matrix.conjTranspose_mul, hinvH]
    rw [← h1, ← h2]
    exact S.core_mem_graph (leftMulOp B) hB
  have horth : HilbertPair.pair (x - ax) (-cx) ∈ S.graphᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    have hcl : (S.graph : Set (HilbertPair (HS d))) ⊆
        {p : HilbertPair (HS d) | inner ℝ p (HilbertPair.pair (x - ax) (-cx)) = 0} := by
      apply closure_minimal
      · rintro _ ⟨a, rfl⟩
        obtain ⟨M, hM⟩ := (mem_leftMulVN_iff (a : HS d →L[ℂ] HS d)).mp a.property
        let z : HS d := (a : HS d →L[ℂ] HS d) S.psi
        have hz_eq : toMat z = M * ρ.M.sqrt.mat := by
          change toMat ((a : HS d →L[ℂ] HS d) (ofMat ρ.M.sqrt.mat)) = _
          rw [hM, leftMulOp_apply, toMat_ofMat, toMat_ofMat]
        have hM_eq : M = toMat z * invSqrtMat ρ.M := by
          rw [hz_eq, Matrix.mul_assoc, sqrtMat_mul_invSqrtMat hρ, Matrix.mul_one]
        have hstar : (star (a : HS d →L[ℂ] HS d)) S.phi =
            ofMat (invSqrtMat ρ.M * (toMat z)ᴴ * σ.M.sqrt.mat) := by
          rw [hM, leftMulOp_star, hM_eq]
          change ofMat ((toMat z * invSqrtMat ρ.M)ᴴ * σ.M.sqrt.mat) = _
          have hinvH : (invSqrtMat ρ.M)ᴴ = invSqrtMat ρ.M :=
            (ρ.M.cfc (fun t => (Real.sqrt t)⁻¹)).H.eq
          rw [Matrix.conjTranspose_mul, hinvH]
        change inner ℝ z (x - ax) + inner ℝ ((star (a : HS d →L[ℂ] HS d)) S.phi) (-cx) = 0
        rw [hstar, inner_neg_right]
        change (inner ℂ z (x - ax)).re +
          -(inner ℂ (ofMat (invSqrtMat ρ.M * (toMat z)ᴴ * σ.M.sqrt.mat)) cx).re = 0
        rw [finiteRelativeData_A_orth_inner ρ σ hρ hσ x z, add_neg_cancel]
      · exact isClosed_eq (by fun_prop) continuous_const
    exact hcl hv
  have hsplit : HilbertPair.pair x 0 =
      HilbertPair.pair ax cx + HilbertPair.pair (x - ax) (-cx) := by
    apply WithLp.ofLp_injective 2
    ext1
    · change x = ax + (x - ax); abel
    · change (0 : HS d) = cx + -cx; simp
  have hproj : S.graph.starProjection (HilbertPair.pair x 0) = HilbertPair.pair ax cx := by
    rw [hsplit, map_add, S.graph.starProjection_eq_self_iff.mpr hmem,
      S.graph.starProjection_apply_eq_zero_iff.mpr horth, add_zero]
  exact congrArg (WithLp.fstL 2 ℝ (HS d) (HS d)) hproj

private theorem finiteRelativeData_intervalCalculus_real (ρ σ : MState d)
    (hρ : ρ.M.mat.PosDef) (hσ : σ.M.mat.PosDef) (g : C(UnitInterval, ℝ)) :
    (finiteRelativeData ρ σ hρ hσ).intervalCalculus (realToComplexCM g) =
      diagConjOp σ.M.H.eigenvectorUnitary ρ.M.H.eigenvectorUnitary
        (fun p => (g (posDefMixUnit ρ σ hρ hσ p) : ℂ)) := by
  let S := finiteRelativeData ρ σ hρ hσ
  let Uρ := ρ.M.H.eigenvectorUnitary
  let Uσ := σ.M.H.eigenvectorUnitary
  let r : d × d → UnitInterval := posDefMixUnit ρ σ hρ hσ
  have hcont : Continuous (fun f : C(UnitInterval, ℝ) =>
      diagConjOp Uσ Uρ (fun p => (f (r p) : ℂ))) := by
    have hdiag : Continuous (fun f : C(UnitInterval, ℝ) =>
        hsDiagOp (fun p => (f (r p) : ℂ))) := by
      have hlin : Continuous (fun v : d × d → ℂ => hsDiagOp v) := by
        let L : (d × d → ℂ) →ₗ[ℂ] (HS d →L[ℂ] HS d) :=
          { toFun := hsDiagOp
            map_add' := fun u v => by ext x p; simp [hsDiagOp_apply, add_mul]
            map_smul' := fun c u => by ext x p; simp [hsDiagOp_apply, mul_assoc] }
        exact L.continuous_of_finiteDimensional
      exact hlin.comp (continuous_pi fun p =>
        Complex.continuous_ofReal.comp (ContinuousMap.evalCLM ℝ (r p)).continuous)
    exact (continuous_const.mul (hdiag.mul continuous_const))
  have hcl : IsClosed {f : C(UnitInterval, ℝ) |
      S.intervalCalculus (realToComplexCM f) = diagConjOp Uσ Uρ (fun p => (f (r p) : ℂ))} :=
    isClosed_eq (S.intervalCalculus_continuous.comp realToComplexCM_continuous) hcont
  induction g using ContinuousMap.induction_on_of_compact with
  | const c =>
    have hconst : realToComplexCM (ContinuousMap.const _ c) =
        (c : ℂ) • (1 : C(UnitInterval, ℂ)) := by
      ext t
      simp [realToComplexCM]
    rw [hconst, map_smul, map_one, ← diagConjOp_one Uσ Uρ, ← diagConjOp_smul Uσ Uρ]
    simp only [mul_one]
    rfl
  | id =>
    have hid : realToComplexCM ⟨fun t : UnitInterval => t.val, by fun_prop⟩ =
        intervalCoordinate := rfl
    change S.intervalCalculus (realToComplexCM ⟨fun t : UnitInterval => t.val, by fun_prop⟩) = _
    rw [hid, S.intervalCalculus_coordinate]
    exact finiteRelativeData_A_eq ρ σ hρ hσ
  | star_id =>
    simp only [star_trivial]
    have hid : realToComplexCM ⟨fun t : UnitInterval => t.val, by fun_prop⟩ =
        intervalCoordinate := rfl
    change S.intervalCalculus (realToComplexCM ⟨fun t : UnitInterval => t.val, by fun_prop⟩) = _
    rw [hid, S.intervalCalculus_coordinate]
    exact finiteRelativeData_A_eq ρ σ hρ hσ
  | add f₁ f₂ h₁ h₂ =>
    rw [map_add, map_add, h₁, h₂, ← diagConjOp_add]
    congr 1
    funext p
    simp
  | mul f₁ f₂ h₁ h₂ =>
    rw [map_mul, map_mul, h₁, h₂, ← diagConjOp_mul]
    congr 1
    funext p
    simp
  | frequently f hf =>
    have hmem : f ∈ closure {g : C(UnitInterval, ℝ) |
        S.intervalCalculus (realToComplexCM g) =
          diagConjOp Uσ Uρ (fun p => (g (r p) : ℂ))} :=
      mem_closure_of_frequently_of_tendsto hf tendsto_id
    rwa [hcl.closure_eq] at hmem

private theorem finiteRelativeData_intervalCalculus (ρ σ : MState d)
    (hρ : ρ.M.mat.PosDef) (hσ : σ.M.mat.PosDef) (g : C(UnitInterval, ℂ)) :
    (finiteRelativeData ρ σ hρ hσ).intervalCalculus g =
      diagConjOp σ.M.H.eigenvectorUnitary ρ.M.H.eigenvectorUnitary
        (fun p => g (posDefMixUnit ρ σ hρ hσ p)) := by
  let gre : C(UnitInterval, ℝ) := ⟨fun r => (g r).re, Complex.continuous_re.comp g.continuous⟩
  let gim : C(UnitInterval, ℝ) := ⟨fun r => (g r).im, Complex.continuous_im.comp g.continuous⟩
  have hsplit : g = realToComplexCM gre + Complex.I • realToComplexCM gim := by
    ext r
    change g r = ((g r).re : ℂ) + Complex.I * ((g r).im : ℂ)
    rw [mul_comm, Complex.re_add_im]
  rw [hsplit, map_add, map_smul,
    finiteRelativeData_intervalCalculus_real ρ σ hρ hσ gre,
    finiteRelativeData_intervalCalculus_real ρ σ hρ hσ gim,
    ← diagConjOp_smul, ← diagConjOp_add]
  rfl

private theorem finiteRelativeData_D_calculus (ρ σ : MState d)
    (hρ : ρ.M.mat.PosDef) (hσ : σ.M.mat.PosDef) (f : BoundedContinuousFunction ℝ ℂ) :
    (finiteRelativeData ρ σ hρ hσ).D.calculus f =
      diagConjOp σ.M.H.eigenvectorUnitary ρ.M.H.eigenvectorUnitary
        (fun p => f (posDefLogRatio ρ σ p.1 p.2)) := by
  let S := finiteRelativeData ρ σ hρ hσ
  let Uρ := ρ.M.H.eigenvectorUnitary
  let Uσ := σ.M.H.eigenvectorUnitary
  let lam := ρ.M.H.eigenvalues
  let mu := σ.M.H.eigenvalues
  apply S.ext_of_mul_K
  change S.logCalculusOp f * S.K = _
  rw [S.logCalculusOp_mul_K]
  have hK : S.K = S.intervalCalculus intervalWeight := S.intervalCalculus_weight.symm
  change S.intervalCalculus (weightedPullback f) =
    diagConjOp Uσ Uρ (fun p => f (Real.log (mu p.1) - Real.log (lam p.2))) * S.K
  rw [hK, finiteRelativeData_intervalCalculus ρ σ hρ hσ (weightedPullback f),
    finiteRelativeData_intervalCalculus ρ σ hρ hσ intervalWeight,
    ← diagConjOp_mul]
  congr 1
  funext p
  have hl : 0 < lam p.2 := posDef_eigenvalues_pos hρ p.2
  have hm : 0 < mu p.1 := posDef_eigenvalues_pos hσ p.1
  have hd : 0 < lam p.2 + mu p.1 := add_pos hl hm
  have hlogit : intervalLogit (lam p.2 / (lam p.2 + mu p.1)) =
      Real.log (mu p.1) - Real.log (lam p.2) := by
    unfold intervalLogit
    have hq : (1 - lam p.2 / (lam p.2 + mu p.1)) / (lam p.2 / (lam p.2 + mu p.1)) =
        mu p.1 / lam p.2 := by
      field_simp [hl.ne', hd.ne']
      ring
    rw [hq, Real.log_div hm.ne' hl.ne']
  rw [weightedPullback_apply]
  change intervalWeight _ * f (intervalLogit (lam p.2 / (lam p.2 + mu p.1))) =
    f (Real.log (mu p.1) - Real.log (lam p.2)) * intervalWeight _
  rw [hlogit, mul_comm]

theorem finiteRelativeData_inner_calculus (ρ σ : MState d)
    (hρ : ρ.M.mat.PosDef) (hσ : σ.M.mat.PosDef) (f : BoundedContinuousFunction ℝ ℂ) :
    inner ℂ (finiteRelativeData ρ σ hρ hσ).psi
      ((finiteRelativeData ρ σ hρ hσ).D.calculus f (finiteRelativeData ρ σ hρ hσ).psi) =
      ∑ i : d, ∑ j : d,
        (((‖(ρ.M.H.eigenvectorUnitary.valᴴ * σ.M.H.eigenvectorUnitary.val) i j‖ ^ 2 *
          ρ.M.H.eigenvalues i : ℝ) : ℂ) *
          f (posDefLogRatio ρ σ j i)) := by
  let S := finiteRelativeData ρ σ hρ hσ
  let Uρ := ρ.M.H.eigenvectorUnitary
  let Uσ := σ.M.H.eigenvectorUnitary
  let lam := ρ.M.H.eigenvalues
  let mu := σ.M.H.eigenvalues
  rw [finiteRelativeData_D_calculus ρ σ hρ hσ f, diagConjOp_apply,
    ← (hsUnitaryEquiv Uσ Uρ).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  have hpsi : hsUnitaryEquiv Uσ Uρ S.psi =
      ofMat (Uσ.valᴴ * Uρ.val * Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ))) := by
    change ofMat (Uσ.valᴴ * ρ.M.sqrt.mat * Uρ.val) = _
    rw [HermitianMat.sqrt, HermitianMat.cfc_mat_eq]
    simp only [Matrix.mul_assoc]
    rw [unitary_conj_mul Uρ, Matrix.mul_one]
  rw [hpsi]
  simp only [PiLp.inner_apply, RCLike.inner_apply, hsDiagOp_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change f (Real.log (mu j) - Real.log (lam i)) *
      ((Uσ.valᴴ * Uρ.val * Matrix.diagonal (fun k => ((Real.sqrt (lam k) : ℝ) : ℂ))) j i) *
      (starRingEnd ℂ)
        ((Uσ.valᴴ * Uρ.val * Matrix.diagonal (fun k => ((Real.sqrt (lam k) : ℝ) : ℂ))) j i) = _
  rw [Matrix.mul_diagonal]
  have hW : (Uσ.valᴴ * Uρ.val) j i = star ((Uρ.valᴴ * Uσ.val) i j) := by
    have h1 : (Uσ.valᴴ * Uρ.val) = (Uρ.valᴴ * Uσ.val)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [h1, Matrix.conjTranspose_apply]
  rw [hW]
  have hsq : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i :=
    Real.mul_self_sqrt (posDef_eigenvalues_pos hρ i).le
  have hnorm : ((Uρ.valᴴ * Uσ.val) i j) * star ((Uρ.valᴴ * Uσ.val) i j) =
      ((‖(Uρ.valᴴ * Uσ.val) i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [map_mul, Complex.star_def, starRingEnd_self_apply, Complex.conj_ofReal]
  have hprod : ((Uρ.valᴴ * Uσ.val) i j) * (starRingEnd ℂ) ((Uρ.valᴴ * Uσ.val) i j) *
      (((Real.sqrt (lam i) : ℝ) : ℂ) * ((Real.sqrt (lam i) : ℝ) : ℂ)) =
      (((‖(Uρ.valᴴ * Uσ.val) i j‖ ^ 2 * lam i : ℝ) : ℂ)) := by
    rw [← Complex.star_def, hnorm, ← Complex.ofReal_mul, hsq, ← Complex.ofReal_mul]
  unfold posDefLogRatio
  linear_combination f (Real.log (mu j) - Real.log (lam i)) * hprod

theorem arakiRelativeEntropy_eq_qRelativeEnt (ρ σ : MState d)
    (hρ : ρ.M.mat.PosDef) (hσ : σ.M.mat.PosDef) :
    arakiRelativeEntropy (finiteRelativeData ρ σ hρ hσ) = qRelativeEnt ρ σ := by
  let S := finiteRelativeData ρ σ hρ hσ
  let lam := ρ.M.H.eigenvalues
  let mu := σ.M.H.eigenvalues
  obtain ⟨R₀, hR₀⟩ := (Set.finite_range (fun p : d × d =>
    |Real.log (mu p.1) - Real.log (lam p.2)|)).bddAbove
  let R : ℝ := max 0 R₀
  have hbound : ∀ p : d × d, |Real.log (mu p.1) - Real.log (lam p.2)| ≤ R := fun p =>
    (hR₀ ⟨p, rfl⟩).trans (le_max_right 0 R₀)
  have hsupp : S.D.HasSpectralSupport (Icc (-R) R) S.psi := by
    intro f hf
    rw [finiteRelativeData_D_calculus ρ σ hρ hσ f, diagConjOp_apply]
    have hz : hsDiagOp (fun p => f (posDefLogRatio ρ σ p.1 p.2))
        (hsUnitaryEquiv σ.M.H.eigenvectorUnitary ρ.M.H.eigenvectorUnitary S.psi) = 0 := by
      ext p
      rw [hsDiagOp_apply, posDefLogRatio, hf _ (abs_le.mp (hbound p)), zero_mul]
      rfl
    rw [hz, map_zero]
  rw [(arakiRelativeEntropy_eq_neg_inner_log S hsupp).2]
  have hker : σ.M.ker ≤ ρ.M.ker := by
    rw [posDef_ker_eq_bot hσ]
    exact bot_le
  unfold qRelativeEnt
  rw [ite_eq_left hker, relative_inner_eq_sum]
  congr 1
  rw [finiteRelativeData_inner_calculus ρ σ hρ hσ (clampedLog R)]
  rw [Complex.re_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hmem := abs_le.mp (hbound (j, i))
  have hcl : clampedLog R (posDefLogRatio ρ σ j i) =
      ((Real.log (mu j) - Real.log (lam i) : ℝ) : ℂ) := by
    rw [posDefLogRatio, clampedLog_apply, min_eq_right hmem.2, max_eq_right hmem.1]
  rw [hcl, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

end FiniteDimensionalBridge

section ConcreteWitnesses

private def qubitDiagMat : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 4 : ℂ), 0; 0, (3 / 4 : ℂ)]

private def qubitOffDiagMat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 / 2 : ℂ), (1 / 4 : ℂ); (1 / 4 : ℂ), (1 / 2 : ℂ)]

private theorem qubitDiagMat_posDef : qubitDiagMat.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [qubitDiagMat]
  · have hq : star x ⬝ᵥ qubitDiagMat.mulVec x =
        (((1 / 4 : ℝ) * ‖x 0‖ ^ 2 + (3 / 4 : ℝ) * ‖x 1‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, qubitDiagMat, Fin.sum_univ_two, Pi.star_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Complex.star_def]
      have h0 : (starRingEnd ℂ) (x 0) * x 0 = (‖x 0‖ : ℂ) ^ 2 := by
        rw [Complex.conj_mul']
      have h1 : (starRingEnd ℂ) (x 1) * x 1 = (‖x 1‖ : ℂ) ^ 2 := by
        rw [Complex.conj_mul']
      push_cast
      linear_combination (1 / 4 : ℂ) * h0 + (3 / 4 : ℂ) * h1
    rw [hq, Complex.zero_lt_real]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext fun i => by fin_cases i <;> simp [h.1, h.2])
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_pos (norm_pos_iff.mpr h0), sq_nonneg ‖x 1‖]
    · nlinarith [sq_pos_of_pos (norm_pos_iff.mpr h1), sq_nonneg ‖x 0‖]

private theorem qubitOffDiagMat_posDef : qubitOffDiagMat.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [qubitOffDiagMat]
  · have hq : star x ⬝ᵥ qubitOffDiagMat.mulVec x =
        (((1 / 4 : ℝ) * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) +
          (1 / 4 : ℝ) * ‖x 0 + x 1‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, qubitOffDiagMat, Fin.sum_univ_two, Pi.star_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Complex.star_def]
      have h0 : (starRingEnd ℂ) (x 0) * x 0 = (‖x 0‖ : ℂ) ^ 2 := by
        rw [Complex.conj_mul']
      have h1 : (starRingEnd ℂ) (x 1) * x 1 = (‖x 1‖ : ℂ) ^ 2 := by
        rw [Complex.conj_mul']
      have h01 : (starRingEnd ℂ) (x 0 + x 1) * (x 0 + x 1) = (‖x 0 + x 1‖ : ℂ) ^ 2 := by
        rw [Complex.conj_mul']
      rw [map_add] at h01
      push_cast
      linear_combination (1 / 4 : ℂ) * h0 + (1 / 4 : ℂ) * h1 + (1 / 4 : ℂ) * h01
    rw [hq, Complex.zero_lt_real]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext fun i => by fin_cases i <;> simp [h.1, h.2])
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_pos (norm_pos_iff.mpr h0), sq_nonneg ‖x 1‖, sq_nonneg ‖x 0 + x 1‖]
    · nlinarith [sq_pos_of_pos (norm_pos_iff.mpr h1), sq_nonneg ‖x 0‖, sq_nonneg ‖x 0 + x 1‖]

def qubitStateDiag : MState (Fin 2) where
  M := ⟨qubitDiagMat, qubitDiagMat_posDef.isHermitian⟩
  nonneg := HermitianMat.zero_le_iff.mpr qubitDiagMat_posDef.posSemidef
  tr := by
    simp [HermitianMat.trace, Matrix.trace, qubitDiagMat, Fin.sum_univ_two]
    norm_num

def qubitStateOffDiag : MState (Fin 2) where
  M := ⟨qubitOffDiagMat, qubitOffDiagMat_posDef.isHermitian⟩
  nonneg := HermitianMat.zero_le_iff.mpr qubitOffDiagMat_posDef.posSemidef
  tr := by
    simp [HermitianMat.trace, Matrix.trace, qubitOffDiagMat, Fin.sum_univ_two]
    norm_num

theorem noncommuting_qubit_araki_witness :
    qubitStateDiag.M.mat * qubitStateOffDiag.M.mat ≠
      qubitStateOffDiag.M.mat * qubitStateDiag.M.mat ∧
    arakiRelativeEntropy (finiteRelativeData qubitStateDiag qubitStateOffDiag
      qubitDiagMat_posDef qubitOffDiagMat_posDef) =
      qRelativeEnt qubitStateDiag qubitStateOffDiag ∧
    0 < arakiRelativeEntropy (finiteRelativeData qubitStateDiag qubitStateOffDiag
      qubitDiagMat_posDef qubitOffDiagMat_posDef) := by
  refine ⟨?_, arakiRelativeEntropy_eq_qRelativeEnt _ _ _ _, ?_⟩
  · intro hcomm
    have h01 := congrFun₂ hcomm 0 1
    simp [qubitStateDiag, qubitStateOffDiag, qubitDiagMat, qubitOffDiagMat,
      Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  · rw [pos_iff_ne_zero]
    intro hz
    have hst := (arakiRelativeEntropy_eq_zero_iff _).mp hz
    let e00 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single (0 : Fin 2) (0 : Fin 2) 1
    have he := hst (leftMulOp e00) ((mem_leftMulVN_iff _).mpr ⟨e00, rfl⟩)
    change inner ℂ (ofMat qubitStateDiag.M.sqrt.mat)
        (ofMat (e00 * qubitStateDiag.M.sqrt.mat)) =
      inner ℂ (ofMat qubitStateOffDiag.M.sqrt.mat)
        (ofMat (e00 * qubitStateOffDiag.M.sqrt.mat)) at he
    rw [inner_ofMat, inner_ofMat, sqrtMat_conjTranspose, sqrtMat_conjTranspose] at he
    rw [Matrix.trace_mul_comm qubitStateDiag.M.sqrt.mat, Matrix.mul_assoc,
      sqrtMat_mul_self] at he
    rw [Matrix.trace_mul_comm qubitStateOffDiag.M.sqrt.mat, Matrix.mul_assoc,
      sqrtMat_mul_self] at he
    simp [e00, qubitStateDiag, qubitStateOffDiag, qubitDiagMat, qubitOffDiagMat,
      Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] at he

theorem same_qubit_araki_zero_witness :
    arakiRelativeEntropy (finiteRelativeData qubitStateDiag qubitStateDiag
      qubitDiagMat_posDef qubitDiagMat_posDef) = 0 :=
  (arakiRelativeEntropy_eq_zero_iff _).mpr fun _ _ => rfl

private def qubitMaxMixedMat : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), 0; 0, (1 / 2 : ℂ)]

private theorem qubitMaxMixedMat_posDef : qubitMaxMixedMat.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [qubitMaxMixedMat]
  · have hq : star x ⬝ᵥ qubitMaxMixedMat.mulVec x =
        (((1 / 2 : ℝ) * ‖x 0‖ ^ 2 + (1 / 2 : ℝ) * ‖x 1‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, qubitMaxMixedMat, Fin.sum_univ_two, Pi.star_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Complex.star_def]
      have h0 : (starRingEnd ℂ) (x 0) * x 0 = (‖x 0‖ : ℂ) ^ 2 := by rw [Complex.conj_mul']
      have h1 : (starRingEnd ℂ) (x 1) * x 1 = (‖x 1‖ : ℂ) ^ 2 := by rw [Complex.conj_mul']
      push_cast
      linear_combination (1 / 2 : ℂ) * h0 + (1 / 2 : ℂ) * h1
    rw [hq, Complex.zero_lt_real]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext fun i => by fin_cases i <;> simp [h.1, h.2])
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_pos (norm_pos_iff.mpr h0), sq_nonneg ‖x 1‖]
    · nlinarith [sq_pos_of_pos (norm_pos_iff.mpr h1), sq_nonneg ‖x 0‖]

def qubitStateMaxMixed : MState (Fin 2) where
  M := ⟨qubitMaxMixedMat, qubitMaxMixedMat_posDef.isHermitian⟩
  nonneg := HermitianMat.zero_le_iff.mpr qubitMaxMixedMat_posDef.posSemidef
  tr := by
    simp [HermitianMat.trace, Matrix.trace, qubitMaxMixedMat, Fin.sum_univ_two]
    norm_num

private theorem qubitMaxMixed_eigenvalues (j : Fin 2) :
    qubitStateMaxMixed.M.H.eigenvalues j = 1 / 2 := by
  let v := qubitStateMaxMixed.M.H.eigenvectorBasis j
  have hv : v ≠ 0 := qubitStateMaxMixed.M.H.eigenvectorBasis.orthonormal.ne_zero j
  have hmv : qubitMaxMixedMat.mulVec v.ofLp =
      qubitStateMaxMixed.M.H.eigenvalues j • v.ofLp :=
    qubitStateMaxMixed.M.H.mulVec_eigenvectorBasis j
  have h1 : qubitMaxMixedMat.mulVec v.ofLp = (1 / 2 : ℝ) • v.ofLp := by
    ext k
    fin_cases k <;> simp [qubitMaxMixedMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Complex.real_smul]
  have heq : (qubitStateMaxMixed.M.H.eigenvalues j - 1 / 2) • v.ofLp = 0 := by
    rw [sub_smul, ← hmv, h1, sub_self]
  have hof : v.ofLp ≠ 0 := fun h => hv (WithLp.ofLp_injective 2 h)
  exact sub_eq_zero.mp ((smul_eq_zero.mp heq).resolve_right hof)

private theorem qubitDiag_eigenvalues_pair :
    (qubitStateDiag.M.H.eigenvalues 0 = 1 / 4 ∧ qubitStateDiag.M.H.eigenvalues 1 = 3 / 4) ∨
    (qubitStateDiag.M.H.eigenvalues 0 = 3 / 4 ∧ qubitStateDiag.M.H.eigenvalues 1 = 1 / 4) := by
  have hmem : ∀ i : Fin 2, qubitStateDiag.M.H.eigenvalues i = 1 / 4 ∨
      qubitStateDiag.M.H.eigenvalues i = 3 / 4 := by
    intro i
    let v := qubitStateDiag.M.H.eigenvectorBasis i
    have hv : v ≠ 0 := qubitStateDiag.M.H.eigenvectorBasis.orthonormal.ne_zero i
    have hmv : qubitDiagMat.mulVec v.ofLp = qubitStateDiag.M.H.eigenvalues i • v.ofLp :=
      qubitStateDiag.M.H.mulVec_eigenvectorBasis i
    have h0 : (1 / 4 : ℂ) * v.ofLp 0 =
        ((qubitStateDiag.M.H.eigenvalues i : ℝ) : ℂ) * v.ofLp 0 := by
      have h := congrFun hmv 0
      simpa [qubitDiagMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.real_smul] using h
    have h1 : (3 / 4 : ℂ) * v.ofLp 1 =
        ((qubitStateDiag.M.H.eigenvalues i : ℝ) : ℂ) * v.ofLp 1 := by
      have h := congrFun hmv 1
      simpa [qubitDiagMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.real_smul] using h
    by_cases hv0 : v.ofLp 0 ≠ 0
    · left
      have he : ((qubitStateDiag.M.H.eigenvalues i : ℝ) : ℂ) = ((1 / 4 : ℝ) : ℂ) := by
        apply mul_right_cancel₀ hv0
        simpa [one_div] using h0.symm
      exact Complex.ofReal_injective he
    · right
      push Not at hv0
      have hv1 : v.ofLp 1 ≠ 0 := by
        intro h1z
        exact hv (WithLp.ofLp_injective 2 (funext fun k => by fin_cases k <;> simp [hv0, h1z]))
      have he : ((qubitStateDiag.M.H.eigenvalues i : ℝ) : ℂ) = ((3 / 4 : ℝ) : ℂ) := by
        apply mul_right_cancel₀ hv1
        push_cast
        exact h1.symm
      exact Complex.ofReal_injective he
  have htr : qubitStateDiag.M.H.eigenvalues 0 + qubitStateDiag.M.H.eigenvalues 1 = 1 := by
    have ht := HermitianMat.sum_eigenvalues_eq_trace qubitStateDiag.M
    rw [Fin.sum_univ_two, qubitStateDiag.tr] at ht
    exact ht
  rcases hmem 0 with h0 | h0 <;> rcases hmem 1 with h1 | h1
  · linarith
  · exact Or.inl ⟨h0, h1⟩
  · exact Or.inr ⟨h0, h1⟩
  · linarith

private theorem unitary_row_norm_sq_sum {n : Type*} [Fintype n] [DecidableEq n]
    (U V : 𝐔[n]) (i : n) :
    ∑ j : n, ‖(U.valᴴ * V.val) i j‖ ^ 2 = 1 := by
  have hW : (U.valᴴ * V.val) * (U.valᴴ * V.val)ᴴ = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V.val V.valᴴ, unitary_mul_conj V, Matrix.one_mul,
      unitary_conj_mul U]
  have hdiag := congrFun₂ hW i i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hdiag
  have hsum : ∑ j : n, ((‖(U.valᴴ * V.val) i j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← hdiag]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact Complex.ofReal_eq_one.mp (by simpa only [← Complex.ofReal_sum] using hsum)

private theorem unitary_col_norm_sq_sum {n : Type*} [Fintype n] [DecidableEq n]
    (U V : 𝐔[n]) (j : n) :
    ∑ i : n, ‖(U.valᴴ * V.val) i j‖ ^ 2 = 1 := by
  have hW : (U.valᴴ * V.val)ᴴ * (U.valᴴ * V.val) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.val U.valᴴ, unitary_mul_conj U, Matrix.one_mul,
      unitary_conj_mul V]
  have hdiag := congrFun₂ hW j j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hdiag
  have hsum : ∑ i : n, ((‖(U.valᴴ * V.val) i j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← hdiag]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  exact Complex.ofReal_eq_one.mp (by simpa only [← Complex.ofReal_sum] using hsum)

theorem arakiRelativeEntropy_asymmetric_witness :
    arakiRelativeEntropy (finiteRelativeData qubitStateDiag qubitStateMaxMixed
      qubitDiagMat_posDef qubitMaxMixedMat_posDef) =
      ENNReal.ofReal ((3 / 4 : ℝ) * Real.log 3 - Real.log 2) ∧
    arakiRelativeEntropy (finiteRelativeData qubitStateMaxMixed qubitStateDiag
      qubitMaxMixedMat_posDef qubitDiagMat_posDef) =
      ENNReal.ofReal (Real.log 2 - (1 / 2 : ℝ) * Real.log 3) ∧
    arakiRelativeEntropy (finiteRelativeData qubitStateDiag qubitStateMaxMixed
      qubitDiagMat_posDef qubitMaxMixedMat_posDef) ≠
      arakiRelativeEntropy (finiteRelativeData qubitStateMaxMixed qubitStateDiag
        qubitMaxMixedMat_posDef qubitDiagMat_posDef) := by
  have h1 : arakiRelativeEntropy (finiteRelativeData qubitStateDiag qubitStateMaxMixed
      qubitDiagMat_posDef qubitMaxMixedMat_posDef) =
      ENNReal.ofReal ((3 / 4 : ℝ) * Real.log 3 - Real.log 2) := by
    rw [arakiRelativeEntropy_eq_qRelativeEnt qubitStateDiag qubitStateMaxMixed
      qubitDiagMat_posDef qubitMaxMixedMat_posDef]
    have hker : qubitStateMaxMixed.M.ker ≤ qubitStateDiag.M.ker := by
      rw [posDef_ker_eq_bot (A := qubitStateMaxMixed.M) qubitMaxMixedMat_posDef]; exact bot_le
    unfold qRelativeEnt
    rw [ite_eq_left hker, relative_inner_eq_sum]
    congr 1
    have hinner : ∀ i : Fin 2, ∑ j : Fin 2,
        ‖(qubitStateDiag.M.H.eigenvectorUnitary.valᴴ *
          qubitStateMaxMixed.M.H.eigenvectorUnitary.val) i j‖ ^ 2 *
          (qubitStateDiag.M.H.eigenvalues i *
            (Real.log (qubitStateDiag.M.H.eigenvalues i) -
              Real.log (qubitStateMaxMixed.M.H.eigenvalues j))) =
        qubitStateDiag.M.H.eigenvalues i *
          (Real.log (qubitStateDiag.M.H.eigenvalues i) - Real.log (1 / 2)) := by
      intro i
      simp only [qubitMaxMixed_eigenvalues, ← Finset.sum_mul]
      rw [unitary_row_norm_sq_sum, one_mul]
    rw [Finset.sum_congr rfl fun i _ => hinner i, Fin.sum_univ_two]
    have hlog14 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    have hlog34 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.log_pow]; ring
    have hlog12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    rcases qubitDiag_eigenvalues_pair with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      rw [h0, h1, hlog14, hlog34, hlog12] <;> ring
  have h2 : arakiRelativeEntropy (finiteRelativeData qubitStateMaxMixed qubitStateDiag
      qubitMaxMixedMat_posDef qubitDiagMat_posDef) =
      ENNReal.ofReal (Real.log 2 - (1 / 2 : ℝ) * Real.log 3) := by
    rw [arakiRelativeEntropy_eq_qRelativeEnt qubitStateMaxMixed qubitStateDiag
      qubitMaxMixedMat_posDef qubitDiagMat_posDef]
    have hker : qubitStateDiag.M.ker ≤ qubitStateMaxMixed.M.ker := by
      rw [posDef_ker_eq_bot (A := qubitStateDiag.M) qubitDiagMat_posDef]; exact bot_le
    unfold qRelativeEnt
    rw [ite_eq_left hker, relative_inner_eq_sum, Finset.sum_comm]
    congr 1
    have hinner : ∀ j : Fin 2, ∑ i : Fin 2,
        ‖(qubitStateMaxMixed.M.H.eigenvectorUnitary.valᴴ *
          qubitStateDiag.M.H.eigenvectorUnitary.val) i j‖ ^ 2 *
          (qubitStateMaxMixed.M.H.eigenvalues i *
            (Real.log (qubitStateMaxMixed.M.H.eigenvalues i) -
              Real.log (qubitStateDiag.M.H.eigenvalues j))) =
        (1 / 2 : ℝ) * (Real.log (1 / 2) - Real.log (qubitStateDiag.M.H.eigenvalues j)) := by
      intro j
      simp only [qubitMaxMixed_eigenvalues, ← Finset.sum_mul]
      rw [unitary_col_norm_sq_sum, one_mul]
    rw [Finset.sum_congr rfl fun j _ => hinner j, Fin.sum_univ_two]
    have hlog14 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    have hlog34 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.log_pow]; ring
    have hlog12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    rcases qubitDiag_eigenvalues_pair with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      rw [h0, h1, hlog14, hlog34, hlog12] <;> ring
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  intro heq
  have hp1 : 0 ≤ (3 / 4 : ℝ) * Real.log 3 - Real.log 2 := by
    have hexp : Real.exp (4 * Real.log 2) ≤ Real.exp (3 * Real.log 3) := by
      rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2),
        ← Real.log_rpow (by norm_num : (0 : ℝ) < 3),
        Real.exp_log (by positivity), Real.exp_log (by positivity)]
      norm_num
    have hlt := Real.exp_le_exp.mp hexp
    linarith
  have hp2 : 0 ≤ Real.log 2 - (1 / 2 : ℝ) * Real.log 3 := by
    have hexp : Real.exp (Real.log 3) ≤ Real.exp (2 * Real.log 2) := by
      rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2),
        Real.exp_log (by positivity), Real.exp_log (by positivity)]
      norm_num
    have hlt := Real.exp_le_exp.mp hexp
    linarith
  have hreal : (3 / 4 : ℝ) * Real.log 3 - Real.log 2 = Real.log 2 - (1 / 2 : ℝ) * Real.log 3 :=
    (ENNReal.ofReal_eq_ofReal_iff hp1 hp2).mp heq
  have h58 : (5 : ℝ) * Real.log 3 = (8 : ℝ) * Real.log 2 := by linarith
  have hexp := congrArg Real.exp h58
  rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 3), ← Real.log_rpow (by norm_num : (0 : ℝ) < 2),
    Real.exp_log (by positivity), Real.exp_log (by positivity)] at hexp
  norm_num at hexp

set_option backward.isDefEq.respectTransparency false in
theorem unnormalized_relative_graph_neg_control
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : CyclicSeparatingData H) {c : ℝ} (hc : 1 < c) :
    let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
    let coreMap : S.M.toStarSubalgebra →ₗ[ℝ] HilbertPair H :=
      { toFun := fun a =>
          HilbertPair.pair ((a : H →L[ℂ] H) S.xi) ((star (a : H →L[ℂ] H)) ((c : ℂ) • S.xi))
        map_add' := fun a b => by
          change HilbertPair.pair (((a : H →L[ℂ] H) + (b : H →L[ℂ] H)) S.xi)
            ((star ((a : H →L[ℂ] H) + (b : H →L[ℂ] H))) ((c : ℂ) • S.xi)) = _
          simp only [star_add, _root_.add_apply]
          rfl
        map_smul' := fun r a => by
          change HilbertPair.pair ((r • (a : H →L[ℂ] H)) S.xi)
            ((star (r • (a : H →L[ℂ] H))) ((c : ℂ) • S.xi)) = _
          simp only [star_smul, star_trivial, _root_.smul_apply]
          rfl }
    let Gc : Submodule ℝ (HilbertPair H) := coreMap.range.topologicalClosure
    let : CompleteSpace Gc := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    let : Gc.HasOrthogonalProjection :=
      Submodule.HasOrthogonalProjection.ofCompleteSpace Gc
    let r : ℝ := 1 / (1 + c ^ 2)
    Gc.starProjection (HilbertPair.pair S.xi 0) =
      HilbertPair.pair ((r : ℂ) • S.xi) (((r * c : ℝ) : ℂ) • S.xi) ∧
    -(inner ℂ S.xi (((intervalLogit r : ℝ) : ℂ) • S.xi)).re < 0 := by
  intro instR coreMap Gc instC instP r
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hden : 0 < 1 + c ^ 2 := by positivity
  have hmem : HilbertPair.pair ((r : ℂ) • S.xi) (((r * c : ℝ) : ℂ) • S.xi) ∈ Gc := by
    have h1 : HilbertPair.pair S.xi ((c : ℂ) • S.xi) ∈ Gc := by
      apply Submodule.le_topologicalClosure
      refine ⟨1, ?_⟩
      change HilbertPair.pair ((1 : H →L[ℂ] H) S.xi)
        ((star (1 : H →L[ℂ] H)) ((c : ℂ) • S.xi)) = _
      rw [star_one, _root_.one_apply_eq_self, _root_.one_apply_eq_self]
    have hsc := Gc.smul_mem r h1
    have heq : r • HilbertPair.pair S.xi ((c : ℂ) • S.xi) =
        HilbertPair.pair ((r : ℂ) • S.xi) (((r * c : ℝ) : ℂ) • S.xi) := by
      apply WithLp.ofLp_injective 2
      ext1
      · change r • S.xi = (r : ℂ) • S.xi
        exact (Complex.coe_smul r S.xi).symm
      · change r • ((c : ℂ) • S.xi) = ((r * c : ℝ) : ℂ) • S.xi
        rw [← Complex.coe_smul r, smul_smul, Complex.ofReal_mul]
    rwa [heq] at hsc
  have horth : HilbertPair.pair (((1 - r : ℝ) : ℂ) • S.xi)
      (-(((r * c : ℝ) : ℂ) • S.xi)) ∈ Gcᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    have hcl : (Gc : Set (HilbertPair H)) ⊆
        {p : HilbertPair H | inner ℝ p
          (HilbertPair.pair (((1 - r : ℝ) : ℂ) • S.xi)
            (-(((r * c : ℝ) : ℂ) • S.xi))) = 0} := by
      apply closure_minimal
      · rintro _ ⟨a, rfl⟩
        change inner ℝ ((a : H →L[ℂ] H) S.xi) (((1 - r : ℝ) : ℂ) • S.xi) +
          inner ℝ ((star (a : H →L[ℂ] H)) ((c : ℂ) • S.xi))
            (-(((r * c : ℝ) : ℂ) • S.xi)) = 0
        have h1 : inner ℝ ((a : H →L[ℂ] H) S.xi) (((1 - r : ℝ) : ℂ) • S.xi) =
            (1 - r) * (inner ℂ S.xi ((a : H →L[ℂ] H) S.xi)).re := by
          rw [real_inner_comm]
          change (inner ℂ (((1 - r : ℝ) : ℂ) • S.xi) ((a : H →L[ℂ] H) S.xi)).re = _
          rw [inner_smul_left]
          simp
        have h2 : inner ℝ ((star (a : H →L[ℂ] H)) ((c : ℂ) • S.xi))
            (-(((r * c : ℝ) : ℂ) • S.xi)) =
            -(r * c ^ 2) * (inner ℂ S.xi ((a : H →L[ℂ] H) S.xi)).re := by
          rw [inner_neg_right, real_inner_comm]
          change -(inner ℂ (((r * c : ℝ) : ℂ) • S.xi)
            ((star (a : H →L[ℂ] H)) ((c : ℂ) • S.xi))).re = _
          rw [map_smul, inner_smul_left, inner_smul_right, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_right]
          have hs : (inner ℂ ((a : H →L[ℂ] H) S.xi) S.xi).re =
              (inner ℂ S.xi ((a : H →L[ℂ] H) S.xi)).re :=
            inner_re_symm (𝕜 := ℂ) ((a : H →L[ℂ] H) S.xi) S.xi
          simp only [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, hs]
          ring
        have hbal : 1 - r = r * c ^ 2 := by
          dsimp [r]
          field_simp [hden.ne']
          ring
        rw [h1, h2, hbal]
        ring
      · exact isClosed_eq (by fun_prop) continuous_const
    exact hcl hv
  have hsplit : HilbertPair.pair S.xi 0 =
      HilbertPair.pair ((r : ℂ) • S.xi) (((r * c : ℝ) : ℂ) • S.xi) +
      HilbertPair.pair (((1 - r : ℝ) : ℂ) • S.xi) (-(((r * c : ℝ) : ℂ) • S.xi)) := by
    apply WithLp.ofLp_injective 2
    ext1
    · change S.xi = (r : ℂ) • S.xi + ((1 - r : ℝ) : ℂ) • S.xi
      rw [← add_smul, ← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one, one_smul]
    · change (0 : H) = (((r * c : ℝ) : ℂ) • S.xi) + -(((r * c : ℝ) : ℂ) • S.xi)
      simp
  refine ⟨?_, ?_⟩
  · rw [hsplit, map_add, Gc.starProjection_eq_self_iff.mpr hmem,
      Gc.starProjection_apply_eq_zero_iff.mpr horth, add_zero]
  · have hlogit : intervalLogit r = Real.log (c ^ 2) := by
      unfold intervalLogit
      have hq : (1 - r) / r = c ^ 2 := by
        dsimp [r]
        field_simp [hden.ne']
        ring
      rw [hq]
    have hnorm1 : inner ℂ S.xi S.xi = 1 := by
      rw [inner_self_eq_norm_sq_to_K, S.norm_xi]
      norm_num
    rw [hlogit, inner_smul_right, hnorm1, mul_one, Complex.ofReal_re]
    have hc2 : 1 < c ^ 2 := by nlinarith
    linarith [Real.log_pos hc2]

end ConcreteWitnesses

assert_pure_kernel RelativeCyclicSeparatingData.relative_tomita_graph
assert_pure_kernel RelativeCyclicSeparatingData.psi_mem_halfGraph
assert_pure_kernel arakiApprox_nonneg
assert_pure_kernel arakiApprox_mono
assert_pure_kernel arakiRelativeEntropy_eq_neg_inner_log
assert_pure_kernel arakiRelativeEntropy_eq_zero_iff
assert_pure_kernel arakiRelativeEntropy_self
assert_pure_kernel arakiRelativeEntropy_eq_qRelativeEnt
assert_pure_kernel noncommuting_qubit_araki_witness
assert_pure_kernel same_qubit_araki_zero_witness
assert_pure_kernel arakiRelativeEntropy_asymmetric_witness
assert_pure_kernel unnormalized_relative_graph_neg_control

assert_statement_coupled RelativeCyclicSeparatingData.relative_tomita_graph
  [RelativeCyclicSeparatingData, RealSpectralCalculus.halfGraph]
assert_statement_coupled arakiRelativeEntropy_eq_neg_inner_log
  [arakiRelativeEntropy, clampedLog, RealSpectralCalculus.HasSpectralSupport]
assert_statement_coupled arakiRelativeEntropy_eq_zero_iff
  [arakiRelativeEntropy, RelativeCyclicSeparatingData]
assert_statement_coupled arakiRelativeEntropy_eq_qRelativeEnt
  [arakiRelativeEntropy, finiteRelativeData, qRelativeEnt]
assert_statement_coupled noncommuting_qubit_araki_witness
  [arakiRelativeEntropy, finiteRelativeData, qRelativeEnt]
assert_statement_coupled same_qubit_araki_zero_witness
  [arakiRelativeEntropy, finiteRelativeData]
assert_statement_coupled arakiRelativeEntropy_asymmetric_witness
  [arakiRelativeEntropy, finiteRelativeData]
assert_statement_coupled unnormalized_relative_graph_neg_control
  [CyclicSeparatingData, intervalLogit]

end

end PhysProof.Analysis.ModularTheory.ArakiRelativeEntropy
