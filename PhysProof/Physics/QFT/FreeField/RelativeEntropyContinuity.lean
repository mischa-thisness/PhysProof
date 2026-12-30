import PhysProof.Analysis.ModularTheory.ArakiRelativeEntropy
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel

/-! Relative Entropy Continuity — Strong convergence of relative modular calculus and lower semicontinuity of Araki relative entropy for norm-convergent cyclic-separating vectors of one algebra; full continuity is not proved. -/

namespace PhysProof.Physics.QFT.FreeField.RelativeEntropyContinuity

open Filter Set Topology
open PhysProof.ModularTheory.BoundedRecovery
open PhysProof.Analysis.ModularTheory.FiniteGNSBridge
open PhysProof.Analysis.ModularTheory.ArakiRelativeEntropy
open scoped BigOperators Matrix ComplexConjugate ComplexOrder RealInnerProductSpace

noncomputable section

universe u

section ContinuityStatements

set_option backward.isDefEq.respectTransparency false

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def graphProjection (S : RelativeCyclicSeparatingData H) :
    HilbertPair H →L[ℝ] HilbertPair H :=
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let : S.graph.HasOrthogonalProjection := S.graph_hasProjection
  S.graph.starProjection

theorem graphProjection_apply_pair (S : RelativeCyclicSeparatingData H) (x y : H) :
    graphProjection S (HilbertPair.pair x y) =
      HilbertPair.pair (S.blockA x + S.blockB y) (S.blockC x + S.blockD y) := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let : S.graph.HasOrthogonalProjection := S.graph_hasProjection
  exact S.projection_pair x y

private theorem inner_eq_of_orth_graph (S : RelativeCyclicSeparatingData H) {u v : H}
    (horth : ∀ p ∈ S.graph,
      (inner ℂ (WithLp.fstL 2 ℂ H H p) u + inner ℂ (WithLp.sndL 2 ℂ H H p) v).re = 0)
    (a : H →L[ℂ] H) (ha : a ∈ S.M) :
    inner ℂ (a S.phi) (-v) = inner ℂ (a u) S.psi := by
  have hcm : ∀ c : H →L[ℂ] H, c ∈ S.M → inner ℂ (c S.psi) u = inner ℂ (-v) ((star c) S.phi) := by
    intro c hc
    have h1 := horth _ (S.core_mem_graph c hc)
    change (inner ℂ (c S.psi) u + inner ℂ ((star c) S.phi) v).re = 0 at h1
    have h2 := horth _ (S.graph_twist (S.core_mem_graph c hc))
    change (inner ℂ (Complex.I • c S.psi) u +
      inner ℂ (-Complex.I • (star c) S.phi) v).re = 0 at h2
    have hre : (inner ℂ (c S.psi) u).re = (inner ℂ (-v) ((star c) S.phi)).re := by
      have hsymm : (inner ℂ v ((star c) S.phi)).re = (inner ℂ ((star c) S.phi) v).re :=
        inner_re_symm (𝕜 := ℂ) v ((star c) S.phi)
      have hneg : (inner ℂ (-v) ((star c) S.phi)).re = -(inner ℂ ((star c) S.phi) v).re := by
        rw [inner_neg_left, Complex.neg_re, hsymm]
      rw [Complex.add_re] at h1
      linarith
    have him : (inner ℂ (c S.psi) u).im = (inner ℂ (-v) ((star c) S.phi)).im := by
      rw [Complex.add_re, inner_smul_left, inner_smul_left] at h2
      simp only [map_neg, Complex.conj_I, neg_neg, Complex.mul_re, Complex.neg_re,
        Complex.I_re, Complex.I_im, zero_mul, zero_sub, one_mul, neg_mul] at h2
      have hneg_im : (inner ℂ (-v) ((star c) S.phi)).im = (inner ℂ ((star c) S.phi) v).im := by
        rw [inner_neg_left, Complex.neg_im, ← inner_conj_symm, Complex.conj_im, neg_neg]
      linarith
    exact Complex.ext hre him
  have hs := hcm (star a) (star_mem ha)
  rw [star_star] at hs
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left] at hs
  have hconj := congrArg (starRingEnd ℂ) hs
  rw [inner_conj_symm, inner_conj_symm] at hconj
  exact hconj.symm

private theorem orbitGraph_orth_mem_of_orth_graph (S : RelativeCyclicSeparatingData H) {u v : H}
    (horth : ∀ p ∈ S.graph,
      (inner ℂ (WithLp.fstL 2 ℂ H H p) u + inner ℂ (WithLp.sndL 2 ℂ H H p) v).re = 0)
    (eps : ℝ) (c : H →L[ℂ] H) (hc : c ∈ S.M) :
    HilbertPair.pair (-(eps : ℂ) • c (-v)) (c S.psi) ∈ (orbitGraph S.M S.phi u eps)ᗮ := by
  rw [orbitGraph, Submodule.orthogonal_closure]
  rintro x ⟨a, rfl⟩
  change inner ℂ (HilbertPair.pair ((a : H →L[ℂ] H) S.phi) ((eps : ℂ) • (a : H →L[ℂ] H) u))
    (HilbertPair.pair (-(eps : ℂ) • c (-v)) (c S.psi)) = 0
  rw [HilbertPair.inner_pair, inner_smul_right, inner_smul_left]
  simp only [Complex.conj_ofReal]
  have h1 : inner ℂ ((a : H →L[ℂ] H) S.phi) (c (-v)) =
      inner ℂ ((star c * (a : H →L[ℂ] H)) S.phi) (-v) := by
    change inner ℂ ((a : H →L[ℂ] H) S.phi) (c (-v)) =
      inner ℂ ((star c) ((a : H →L[ℂ] H) S.phi)) (-v)
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have h2 : inner ℂ ((a : H →L[ℂ] H) u) (c S.psi) =
      inner ℂ ((star c * (a : H →L[ℂ] H)) u) S.psi := by
    change inner ℂ ((a : H →L[ℂ] H) u) (c S.psi) =
      inner ℂ ((star c) ((a : H →L[ℂ] H) u)) S.psi
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  rw [h1, h2, inner_eq_of_orth_graph S horth (star c * a) (mul_mem (star_mem hc) a.property)]
  ring

private theorem orbitGraph_projection_inr_tendsto_rel (S : RelativeCyclicSeparatingData H)
    {u v : H}
    (horth : ∀ p ∈ S.graph,
      (inner ℂ (WithLp.fstL 2 ℂ H H p) u + inner ℂ (WithLp.sndL 2 ℂ H H p) v).re = 0)
    (eps : ℕ → ℝ) (heps : Tendsto eps atTop (𝓝 0)) (h : H) :
    Tendsto (fun n => (orbitGraph S.M S.phi u (eps n)).starProjection (HilbertPair.inr h))
      atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro d hd
  obtain ⟨z, ⟨c, hc, rfl⟩, hz⟩ := S.cyclic_psi.exists_dist_lt h (show 0 < d / 2 by positivity)
  have ht : Tendsto (fun n => ‖(eps n : ℂ) • c (-v)‖) atTop (𝓝 0) := by
    have hh := (Complex.continuous_ofReal.tendsto _ |>.comp heps).smul_const (c (-v))
    convert hh.norm using 1 <;> simp
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 (d / 2) (by positivity))
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_zero_right]
  have hb := projection_norm_le_distance_orthogonal (orbitGraph S.M S.phi u (eps n))
    (HilbertPair.inr h) (HilbertPair.pair (-(eps n : ℂ) • c (-v)) (c S.psi))
    (orbitGraph_orth_mem_of_orth_graph S horth (eps n) c hc)
  have he : HilbertPair.inr h - HilbertPair.pair (-(eps n : ℂ) • c (-v)) (c S.psi) =
      HilbertPair.pair ((eps n : ℂ) • c (-v)) (h - c S.psi) := by
    change HilbertPair.pair (0 - (-(eps n : ℂ) • c (-v))) (h - c S.psi) = _
    simp only [neg_smul, sub_neg_eq_add, zero_add]
  rw [he] at hb
  have hl := hb.trans (HilbertPair.norm_pair_le _ _)
  rw [dist_eq_norm] at hz
  linarith [hN n hn]

theorem relative_graph_orth_iff_mem_commutant_closure
    (S : RelativeCyclicSeparatingData H) (u v : H) :
    (∀ p ∈ S.graph,
      (inner ℂ (WithLp.fstL 2 ℂ H H p) u + inner ℂ (WithLp.sndL 2 ℂ H H p) v).re = 0) ↔
    HilbertPair.pair u v ∈ closure {p : HilbertPair H |
      ∃ b : H →L[ℂ] H, b ∈ S.M.commutant ∧
        p = HilbertPair.pair (b S.phi) (-((star b) S.psi))} := by
  constructor
  · intro horth
    let eps : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have heps : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have heps_ne : ∀ n, (eps n : ℂ) ≠ 0 := fun n =>
      Complex.ofReal_ne_zero.mpr (by dsimp [eps]; positivity)
    let b : ℕ → H →L[ℂ] H := fun n =>
      ((eps n : ℝ) : ℂ)⁻¹ • graphBlock S.M S.phi u (eps n) true false
    have hb_mem : ∀ n, b n ∈ S.M.commutant := fun n =>
      S.M.commutant.toStarSubalgebra.smul_mem
        (graphBlock_mem S.M S.phi u (eps n) true false) _
    have hb_phi : ∀ n, b n S.phi = u - graphBlock S.M S.phi u (eps n) true true u := by
      intro n
      let G := orbitGraph S.M S.phi u (eps n)
      have hc : HilbertPair.pair S.phi ((eps n : ℂ) • u) ∈ G := by
        simpa only [_root_.one_apply_eq_self] using
          orbitGraph_core_mem S.M S.phi u (eps n) 1 (one_mem _)
      have hc' := congrArg (WithLp.sndL 2 ℂ H H) (G.starProjection_eq_self_iff.mpr hc)
      rw [HilbertPair.pair_eq_inl_add_inr] at hc'
      simp only [map_add, map_smul, HilbertPair.snd_inl, HilbertPair.snd_inr, zero_add] at hc'
      change graphBlock S.M S.phi u (eps n) true false S.phi +
        (eps n : ℂ) • graphBlock S.M S.phi u (eps n) true true u = (eps n : ℂ) • u at hc'
      have hsub : graphBlock S.M S.phi u (eps n) true false S.phi =
          (eps n : ℂ) • (u - graphBlock S.M S.phi u (eps n) true true u) := by
        rw [smul_sub]
        exact eq_sub_iff_add_eq.mpr hc'
      change ((eps n : ℝ) : ℂ)⁻¹ • graphBlock S.M S.phi u (eps n) true false S.phi = _
      rw [hsub, smul_smul, inv_mul_cancel₀ (heps_ne n), one_smul]
    have hb_star_psi : ∀ n,
        (star (b n)) S.psi = graphBlock S.M S.phi u (eps n) false false (-v) := by
      intro n
      let G := orbitGraph S.M S.phi u (eps n)
      have ho : HilbertPair.pair (-(eps n : ℂ) • (-v)) S.psi ∈ Gᗮ := by
        simpa only [_root_.one_apply_eq_self] using
          orbitGraph_orth_mem_of_orth_graph S horth (eps n) 1 (one_mem _)
      have ho' := congrArg (WithLp.fstL 2 ℂ H H) (G.starProjection_apply_eq_zero_iff.mpr ho)
      rw [HilbertPair.pair_eq_inl_add_inr, map_add, map_smul, map_add, map_smul, map_zero,
        neg_smul] at ho'
      change -((eps n : ℂ) • graphBlock S.M S.phi u (eps n) false false (-v)) +
        graphBlock S.M S.phi u (eps n) false true S.psi = 0 at ho'
      have hft : graphBlock S.M S.phi u (eps n) false true S.psi =
          (eps n : ℂ) • graphBlock S.M S.phi u (eps n) false false (-v) :=
        (eq_of_neg_add_eq_zero ho').symm
      have hst : star (b n) =
          ((eps n : ℝ) : ℂ)⁻¹ • graphBlock S.M S.phi u (eps n) false true := by
        dsimp [b]
        rw [star_smul, graphBlock_star]
        simp only [map_inv₀, Complex.star_def, Complex.conj_ofReal]
      rw [hst]
      change ((eps n : ℝ) : ℂ)⁻¹ • graphBlock S.M S.phi u (eps n) false true S.psi = _
      rw [hft, smul_smul, inv_mul_cancel₀ (heps_ne n), one_smul]
    have h1 : Tendsto (fun n => graphBlock S.M S.phi u (eps n) true true u) atTop (𝓝 0) := by
      convert ((WithLp.sndL 2 ℂ H H).continuous.tendsto _).comp
        (orbitGraph_projection_inr_tendsto_rel S horth eps heps u) using 1 <;>
        simp [graphBlock, Function.comp_def]
    have h2 : Tendsto (fun n => graphBlock S.M S.phi u (eps n) false false (-v))
        atTop (𝓝 (-v)) :=
      ((WithLp.fstL 2 ℂ H H).continuous.tendsto _).comp
        (orbitGraph_projection_inl_tendsto S.M S.phi u S.cyclic_phi eps heps (-v))
    have ht1 : Tendsto (fun n => b n S.phi) atTop (𝓝 u) := by
      simpa only [hb_phi, sub_zero] using tendsto_const_nhds.sub h1
    have ht2 : Tendsto (fun n => -((star (b n)) S.psi)) atTop (𝓝 v) := by
      simpa only [hb_star_psi, neg_neg] using h2.neg
    have hpair : Tendsto (fun n => HilbertPair.pair (b n S.phi) (-((star (b n)) S.psi)))
        atTop (𝓝 (HilbertPair.pair u v)) :=
      ((WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.continuous.tendsto (u, v)).comp
        (ht1.prodMk_nhds ht2)
    exact mem_closure_of_tendsto hpair (Eventually.of_forall fun n => ⟨b n, hb_mem n, rfl⟩)
  · intro hmem
    have hsub : closure {p : HilbertPair H |
        ∃ b : H →L[ℂ] H, b ∈ S.M.commutant ∧
          p = HilbertPair.pair (b S.phi) (-((star b) S.psi))} ⊆
        {q : HilbertPair H | ∀ p ∈ S.graph,
          (inner ℂ (WithLp.fstL 2 ℂ H H p) (WithLp.fstL 2 ℂ H H q) +
            inner ℂ (WithLp.sndL 2 ℂ H H p) (WithLp.sndL 2 ℂ H H q)).re = 0} := by
      apply closure_minimal
      · rintro _ ⟨b, hb, rfl⟩ p hp
        rcases p with ⟨x, y⟩
        change (inner ℂ x (b S.phi) + inner ℂ y (-((star b) S.psi))).re = 0
        have hi := S.graph_inner_commutant hp (star b) (star_mem hb)
        rw [star_star] at hi
        have hsymm : (inner ℂ ((star b) S.psi) y).re = (inner ℂ y ((star b) S.psi)).re :=
          inner_re_symm (𝕜 := ℂ) ((star b) S.psi) y
        rw [inner_neg_right, Complex.add_re, Complex.neg_re, ← hi, hsymm, add_neg_cancel]
      · have hcl : IsClosed (⋂ p ∈ (S.graph : Set (HilbertPair H)),
            {q : HilbertPair H |
              (inner ℂ (WithLp.fstL 2 ℂ H H p) (WithLp.fstL 2 ℂ H H q) +
                inner ℂ (WithLp.sndL 2 ℂ H H p) (WithLp.sndL 2 ℂ H H q)).re = 0}) :=
          isClosed_biInter fun p _ => isClosed_eq (by fun_prop) continuous_const
        have heq : {q : HilbertPair H | ∀ p ∈ S.graph,
            (inner ℂ (WithLp.fstL 2 ℂ H H p) (WithLp.fstL 2 ℂ H H q) +
              inner ℂ (WithLp.sndL 2 ℂ H H p) (WithLp.sndL 2 ℂ H H q)).re = 0} =
            ⋂ p ∈ (S.graph : Set (HilbertPair H)),
              {q : HilbertPair H |
                (inner ℂ (WithLp.fstL 2 ℂ H H p) (WithLp.fstL 2 ℂ H H q) +
                  inner ℂ (WithLp.sndL 2 ℂ H H p) (WithLp.sndL 2 ℂ H H q)).re = 0} := by
          ext q
          simp
        rw [heq]
        exact hcl
    exact hsub hmem

private theorem real_projection_distance_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (G : Submodule ℝ E) [G.HasOrthogonalProjection]
    (x y : E) (hy : y ∈ G) : ‖G.starProjection x - x‖ ≤ ‖x - y‖ := by
  rw [norm_sub_rev, Submodule.starProjection_minimal]
  exact ciInf_le (show BddBelow (range (fun v : G => ‖x - (v : E)‖)) from
    ⟨0, Set.forall_mem_range.mpr (fun _ => norm_nonneg _)⟩) (⟨y, hy⟩ : G)

private theorem real_projection_norm_le_distance_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (G : Submodule ℝ E) [G.HasOrthogonalProjection]
    (x y : E) (hy : y ∈ Gᗮ) : ‖G.starProjection x‖ ≤ ‖x - y‖ := by
  have hh := real_projection_distance_le Gᗮ x y hy
  rw [G.starProjection_orthogonal_val] at hh
  simpa only [sub_sub_cancel_left, norm_neg] using hh

private theorem graphProjection_tendsto_of_mem_graph
    {ι : Type*} {l : Filter ι}
    (S : ι → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hM : ∀ i, (S i).M = S₀.M)
    (hphi : Tendsto (fun i => (S i).phi) l (𝓝 S₀.phi))
    (hpsi : Tendsto (fun i => (S i).psi) l (𝓝 S₀.psi))
    {x : HilbertPair H} (hx : x ∈ S₀.graph) :
    Tendsto (fun i => graphProjection (S i) x) l (𝓝 x) := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, ⟨a, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
  let aOp : H →L[ℂ] H := a
  have haM : aOp ∈ S₀.M := a.property
  have hy' : ‖x - HilbertPair.pair (aOp S₀.psi) ((star aOp) S₀.phi)‖ < ε / 2 := by
    rw [dist_eq_norm] at hy
    exact hy
  have hcore : Tendsto
      (fun i => HilbertPair.pair (aOp (S i).psi) ((star aOp) (S i).phi))
      l (𝓝 (HilbertPair.pair (aOp S₀.psi) ((star aOp) S₀.phi))) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.continuous.tendsto _).comp
      (((aOp.continuous.tendsto _).comp hpsi).prodMk_nhds
        (((star aOp).continuous.tendsto _).comp hphi))
  have hev := Metric.tendsto_nhds.mp hcore (ε / 2) (half_pos hε)
  filter_upwards [hev] with i hi
  let : (S i).graph.HasOrthogonalProjection := (S i).graph_hasProjection
  rw [dist_eq_norm]
  have hmem : HilbertPair.pair (aOp (S i).psi) ((star aOp) (S i).phi) ∈ (S i).graph :=
    (S i).core_mem_graph aOp ((hM i).symm ▸ haM)
  have hproj : ‖graphProjection (S i) x - x‖ ≤
      ‖x - HilbertPair.pair (aOp (S i).psi) ((star aOp) (S i).phi)‖ :=
    real_projection_distance_le (S i).graph x _ hmem
  have htri : ‖x - HilbertPair.pair (aOp (S i).psi) ((star aOp) (S i).phi)‖ ≤
      ‖x - HilbertPair.pair (aOp S₀.psi) ((star aOp) S₀.phi)‖ +
        ‖HilbertPair.pair (aOp S₀.psi) ((star aOp) S₀.phi) -
          HilbertPair.pair (aOp (S i).psi) ((star aOp) (S i).phi)‖ := by
    have hsplit : x - HilbertPair.pair (aOp (S i).psi) ((star aOp) (S i).phi) =
        (x - HilbertPair.pair (aOp S₀.psi) ((star aOp) S₀.phi)) +
          (HilbertPair.pair (aOp S₀.psi) ((star aOp) S₀.phi) -
            HilbertPair.pair (aOp (S i).psi) ((star aOp) (S i).phi)) := by abel
    rw [hsplit]
    exact norm_add_le _ _
  rw [dist_comm, dist_eq_norm] at hi
  linarith

private theorem graphProjection_tendsto_zero_of_orth
    {ι : Type*} {l : Filter ι}
    (S : ι → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hM : ∀ i, (S i).M = S₀.M)
    (hphi : Tendsto (fun i => (S i).phi) l (𝓝 S₀.phi))
    (hpsi : Tendsto (fun i => (S i).psi) l (𝓝 S₀.psi))
    {y : HilbertPair H}
    (hy_orth : ∀ p ∈ S₀.graph,
      (inner ℂ (WithLp.fstL 2 ℂ H H p) (WithLp.fstL 2 ℂ H H y) +
        inner ℂ (WithLp.sndL 2 ℂ H H p) (WithLp.sndL 2 ℂ H H y)).re = 0) :
    Tendsto (fun i => graphProjection (S i) y) l (𝓝 0) := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases y with ⟨u, v⟩
  have hcl : HilbertPair.pair u v ∈ closure {p : HilbertPair H |
      ∃ b : H →L[ℂ] H, b ∈ S₀.M.commutant ∧
        p = HilbertPair.pair (b S₀.phi) (-((star b) S₀.psi))} :=
    (relative_graph_orth_iff_mem_commutant_closure S₀ u v).mp hy_orth
  obtain ⟨z, ⟨b, hb, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp hcl (ε / 2) (half_pos hε)
  have hz' : ‖HilbertPair.pair u v - HilbertPair.pair (b S₀.phi) (-((star b) S₀.psi))‖ < ε / 2 := by
    simpa only [dist_eq_norm] using hz
  have hcore : Tendsto
      (fun i => HilbertPair.pair (b (S i).phi) (-((star b) (S i).psi)))
      l (𝓝 (HilbertPair.pair (b S₀.phi) (-((star b) S₀.psi)))) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.continuous.tendsto _).comp
      (((b.continuous.tendsto _).comp hphi).prodMk_nhds
        ((((star b).continuous.tendsto _).comp hpsi).neg))
  have hev := Metric.tendsto_nhds.mp hcore (ε / 2) (half_pos hε)
  filter_upwards [hev] with i hi
  let : (S i).graph.HasOrthogonalProjection := (S i).graph_hasProjection
  rw [dist_zero_right]
  have hb_i : b ∈ (S i).M.commutant := (hM i).symm ▸ hb
  have horth_i : HilbertPair.pair (b (S i).phi) (-((star b) (S i).psi)) ∈ (S i).graphᗮ := by
    rw [Submodule.mem_orthogonal]
    intro p hp
    have h0 := (relative_graph_orth_iff_mem_commutant_closure (S i) (b (S i).phi)
      (-((star b) (S i).psi))).mpr (subset_closure ⟨b, hb_i, rfl⟩) p hp
    change (inner ℂ (WithLp.fstL 2 ℂ H H p) (b (S i).phi)).re +
      (inner ℂ (WithLp.sndL 2 ℂ H H p) (-((star b) (S i).psi))).re = 0
    simpa only [Complex.add_re] using h0
  have hproj : ‖graphProjection (S i) (HilbertPair.pair u v)‖ ≤
      ‖HilbertPair.pair u v - HilbertPair.pair (b (S i).phi) (-((star b) (S i).psi))‖ :=
    real_projection_norm_le_distance_orthogonal (S i).graph (HilbertPair.pair u v) _ horth_i
  have htri : ‖HilbertPair.pair u v - HilbertPair.pair (b (S i).phi) (-((star b) (S i).psi))‖ ≤
      ‖HilbertPair.pair u v - HilbertPair.pair (b S₀.phi) (-((star b) S₀.psi))‖ +
        ‖HilbertPair.pair (b S₀.phi) (-((star b) S₀.psi)) -
          HilbertPair.pair (b (S i).phi) (-((star b) (S i).psi))‖ := by
    have hsplit : HilbertPair.pair u v - HilbertPair.pair (b (S i).phi) (-((star b) (S i).psi)) =
        (HilbertPair.pair u v - HilbertPair.pair (b S₀.phi) (-((star b) S₀.psi))) +
          (HilbertPair.pair (b S₀.phi) (-((star b) S₀.psi)) -
            HilbertPair.pair (b (S i).phi) (-((star b) (S i).psi))) := by abel
    rw [hsplit]
    exact norm_add_le _ _
  rw [dist_comm, dist_eq_norm] at hi
  change ‖graphProjection (S i) (HilbertPair.pair u v)‖ < ε
  linarith

theorem graphProjection_tendsto
    {ι : Type*} {l : Filter ι}
    (S : ι → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hM : ∀ i, (S i).M = S₀.M)
    (hphi : Tendsto (fun i => (S i).phi) l (𝓝 S₀.phi))
    (hpsi : Tendsto (fun i => (S i).psi) l (𝓝 S₀.psi))
    (p : HilbertPair H) :
    Tendsto (fun i => graphProjection (S i) p) l (𝓝 (graphProjection S₀ p)) := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let : S₀.graph.HasOrthogonalProjection := S₀.graph_hasProjection
  let x : HilbertPair H := graphProjection S₀ p
  let y : HilbertPair H := p - x
  have hx : x ∈ S₀.graph := Submodule.starProjection_apply_mem S₀.graph p
  have hy_mem : y ∈ S₀.graphᗮ := Submodule.sub_starProjection_mem_orthogonal p
  have hy_orth : ∀ q ∈ S₀.graph,
      (inner ℂ (WithLp.fstL 2 ℂ H H q) (WithLp.fstL 2 ℂ H H y) +
        inner ℂ (WithLp.sndL 2 ℂ H H q) (WithLp.sndL 2 ℂ H H y)).re = 0 := by
    intro q hq
    have h0 := (Submodule.mem_orthogonal S₀.graph y).mp hy_mem q hq
    change (inner ℂ (WithLp.fstL 2 ℂ H H q) (WithLp.fstL 2 ℂ H H y)).re +
      (inner ℂ (WithLp.sndL 2 ℂ H H q) (WithLp.sndL 2 ℂ H H y)).re = 0 at h0
    rw [Complex.add_re]
    exact h0
  have htx := graphProjection_tendsto_of_mem_graph S S₀ hM hphi hpsi hx
  have hty := graphProjection_tendsto_zero_of_orth S S₀ hM hphi hpsi hy_orth
  have hsum : Tendsto (fun i => graphProjection (S i) x + graphProjection (S i) y)
      l (𝓝 (x + 0)) := htx.add hty
  have hcongr : (fun i => graphProjection (S i) x + graphProjection (S i) y) =
      fun i => graphProjection (S i) p := by
    funext i
    rw [← map_add]
    exact congrArg (graphProjection (S i)) (by dsimp [y]; abel)
  rw [hcongr, add_zero] at hsum
  exact hsum

theorem relative_blockA_tendsto
    {ι : Type*} {l : Filter ι}
    (S : ι → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hM : ∀ i, (S i).M = S₀.M)
    (hphi : Tendsto (fun i => (S i).phi) l (𝓝 S₀.phi))
    (hpsi : Tendsto (fun i => (S i).psi) l (𝓝 S₀.psi))
    (x : H) :
    Tendsto (fun i => (S i).blockA x) l (𝓝 (S₀.blockA x)) :=
  ((WithLp.fstL 2 ℝ H H).continuous.tendsto _).comp
    (graphProjection_tendsto S S₀ hM hphi hpsi (HilbertPair.pair x 0))

theorem relative_A_tendsto
    {ι : Type*} {l : Filter ι}
    (S : ι → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hM : ∀ i, (S i).M = S₀.M)
    (hphi : Tendsto (fun i => (S i).phi) l (𝓝 S₀.phi))
    (hpsi : Tendsto (fun i => (S i).psi) l (𝓝 S₀.psi))
    (x : H) :
    Tendsto (fun i => (S i).A x) l (𝓝 (S₀.A x)) :=
  relative_blockA_tendsto S S₀ hM hphi hpsi x

private def realToComplexCM : C(UnitInterval, ℝ) →ₐ[ℝ] C(UnitInterval, ℂ) where
  toFun f := ⟨fun r => (f r : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  map_one' := by ext r; simp
  map_mul' f g := by ext r; simp
  map_zero' := by ext r; simp
  map_add' f g := by ext r; simp
  commutes' r := by ext t; simp

private theorem norm_realToComplexCM_le (f : C(UnitInterval, ℝ)) :
    ‖realToComplexCM f‖ ≤ ‖f‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun r => ?_
  change ‖((f r : ℝ) : ℂ)‖ ≤ ‖f‖
  rw [Complex.norm_real]
  exact ContinuousMap.norm_coe_le_norm f r

private theorem relative_intervalCalculus_real_tendsto
    {ι : Type*} {l : Filter ι}
    (S : ι → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hM : ∀ i, (S i).M = S₀.M)
    (hphi : Tendsto (fun i => (S i).phi) l (𝓝 S₀.phi))
    (hpsi : Tendsto (fun i => (S i).psi) l (𝓝 S₀.psi))
    (g : C(UnitInterval, ℝ)) :
    ∀ x : H, Tendsto (fun i => (S i).intervalCalculus (realToComplexCM g) x)
      l (𝓝 (S₀.intervalCalculus (realToComplexCM g) x)) := by
  induction g using ContinuousMap.induction_on_of_compact with
  | const c =>
    intro x
    have hconst : realToComplexCM (ContinuousMap.const _ c) =
        (c : ℂ) • (1 : C(UnitInterval, ℂ)) := by
      ext r
      simp [realToComplexCM]
    simp only [hconst, map_smul, map_one, _root_.smul_apply, _root_.one_apply_eq_self]
    exact tendsto_const_nhds
  | id =>
    intro x
    have hid : realToComplexCM ⟨fun r : UnitInterval => r.val, by fun_prop⟩ =
        intervalCoordinate := rfl
    change Tendsto
      (fun i => (S i).intervalCalculus
        (realToComplexCM ⟨fun r : UnitInterval => r.val, by fun_prop⟩) x)
      l (𝓝 (S₀.intervalCalculus
        (realToComplexCM ⟨fun r : UnitInterval => r.val, by fun_prop⟩) x))
    simp only [hid, RelativeCyclicSeparatingData.intervalCalculus_coordinate]
    exact relative_A_tendsto S S₀ hM hphi hpsi x
  | star_id =>
    intro x
    simp only [star_trivial]
    have hid : realToComplexCM ⟨fun r : UnitInterval => r.val, by fun_prop⟩ =
        intervalCoordinate := rfl
    change Tendsto
      (fun i => (S i).intervalCalculus
        (realToComplexCM ⟨fun r : UnitInterval => r.val, by fun_prop⟩) x)
      l (𝓝 (S₀.intervalCalculus
        (realToComplexCM ⟨fun r : UnitInterval => r.val, by fun_prop⟩) x))
    simp only [hid, RelativeCyclicSeparatingData.intervalCalculus_coordinate]
    exact relative_A_tendsto S S₀ hM hphi hpsi x
  | add f₁ f₂ h₁ h₂ =>
    intro x
    simp only [map_add, _root_.add_apply]
    exact (h₁ x).add (h₂ x)
  | mul f₁ f₂ h₁ h₂ =>
    intro x
    let F₁ : C(UnitInterval, ℂ) := realToComplexCM f₁
    let F₂ : C(UnitInterval, ℂ) := realToComplexCM f₂
    have ht1 : Tendsto (fun i => (S i).intervalCalculus F₁ (S₀.intervalCalculus F₂ x) -
        S₀.intervalCalculus F₁ (S₀.intervalCalculus F₂ x)) l (𝓝 0) := by
      have hsub := (h₁ (S₀.intervalCalculus F₂ x)).sub
        (tendsto_const_nhds (x := S₀.intervalCalculus F₁ (S₀.intervalCalculus F₂ x)))
      simpa only [F₁, sub_self] using hsub
    have h2_norm : Tendsto
        (fun i => ‖(S i).intervalCalculus F₂ x - S₀.intervalCalculus F₂ x‖) l (𝓝 0) := by
      have hsub := ((h₂ x).sub (tendsto_const_nhds (x := S₀.intervalCalculus F₂ x))).norm
      simpa only [F₂, sub_self, norm_zero] using hsub
    have ht2 : Tendsto (fun i => (S i).intervalCalculus F₁
        ((S i).intervalCalculus F₂ x - S₀.intervalCalculus F₂ x)) l (𝓝 0) := by
      refine squeeze_zero_norm
        (a := fun i => ‖F₁‖ * ‖(S i).intervalCalculus F₂ x - S₀.intervalCalculus F₂ x‖)
        (fun i => ?_) ?_
      · exact ((S i).intervalCalculus F₁).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_right ((S i).intervalCalculus_norm_le F₁) (norm_nonneg _))
      · simpa only [mul_zero] using (tendsto_const_nhds (x := ‖F₁‖)).mul h2_norm
    have hsub : Tendsto (fun i => (S i).intervalCalculus (realToComplexCM (f₁ * f₂)) x -
        S₀.intervalCalculus (realToComplexCM (f₁ * f₂)) x) l (𝓝 0) := by
      have heq : (fun i => (S i).intervalCalculus (realToComplexCM (f₁ * f₂)) x -
          S₀.intervalCalculus (realToComplexCM (f₁ * f₂)) x) =
          fun i => (S i).intervalCalculus F₁
            ((S i).intervalCalculus F₂ x - S₀.intervalCalculus F₂ x) +
            ((S i).intervalCalculus F₁ (S₀.intervalCalculus F₂ x) -
              S₀.intervalCalculus F₁ (S₀.intervalCalculus F₂ x)) := by
        funext i
        simp only [map_mul, F₁, F₂, _root_.mul_apply_eq_comp, map_sub]
        abel
      rw [heq]
      simpa only [add_zero] using ht2.add ht1
    have hfinal := hsub.add
      (tendsto_const_nhds (x := S₀.intervalCalculus (realToComplexCM (f₁ * f₂)) x))
    simpa only [sub_add_cancel, zero_add] using hfinal
  | frequently f hf =>
    intro x
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hδ : 0 < ε / (3 * (‖x‖ + 1)) := by positivity
    obtain ⟨g, hg, hdist⟩ := (hf.and_eventually (Metric.ball_mem_nhds f hδ)).exists
    have hnorm_fg : ‖f - g‖ < ε / (3 * (‖x‖ + 1)) := by
      rw [dist_comm, dist_eq_norm] at hdist
      exact hdist
    have hterm : ‖f - g‖ * ‖x‖ < ε / 3 := by
      have hp : 0 < ‖x‖ + 1 := by positivity
      calc ‖f - g‖ * ‖x‖ ≤ ‖f - g‖ * (‖x‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < (ε / (3 * (‖x‖ + 1))) * (‖x‖ + 1) := mul_lt_mul_of_pos_right hnorm_fg hp
        _ = ε / 3 := by field_simp [hp.ne']
    have hev := Metric.tendsto_nhds.mp (hg x) (ε / 3) (by positivity)
    filter_upwards [hev] with i hi
    rw [dist_eq_norm] at hi ⊢
    have hsplit : (S i).intervalCalculus (realToComplexCM f) x -
        S₀.intervalCalculus (realToComplexCM f) x =
        (S i).intervalCalculus (realToComplexCM (f - g)) x +
          ((S i).intervalCalculus (realToComplexCM g) x -
            S₀.intervalCalculus (realToComplexCM g) x) -
          S₀.intervalCalculus (realToComplexCM (f - g)) x := by
      simp only [map_sub, _root_.sub_apply]
      abel
    have hb1 : ‖(S i).intervalCalculus (realToComplexCM (f - g)) x‖ ≤ ‖f - g‖ * ‖x‖ :=
      ((S i).intervalCalculus _).le_opNorm x |>.trans
        (mul_le_mul_of_nonneg_right
          (((S i).intervalCalculus_norm_le _).trans (norm_realToComplexCM_le (f - g)))
          (norm_nonneg x))
    have hb2 : ‖S₀.intervalCalculus (realToComplexCM (f - g)) x‖ ≤ ‖f - g‖ * ‖x‖ :=
      (S₀.intervalCalculus _).le_opNorm x |>.trans
        (mul_le_mul_of_nonneg_right
          ((S₀.intervalCalculus_norm_le _).trans (norm_realToComplexCM_le (f - g)))
          (norm_nonneg x))
    rw [hsplit]
    have htri : ‖(S i).intervalCalculus (realToComplexCM (f - g)) x +
        ((S i).intervalCalculus (realToComplexCM g) x -
          S₀.intervalCalculus (realToComplexCM g) x) -
        S₀.intervalCalculus (realToComplexCM (f - g)) x‖ ≤
        ‖(S i).intervalCalculus (realToComplexCM (f - g)) x‖ +
          ‖(S i).intervalCalculus (realToComplexCM g) x -
            S₀.intervalCalculus (realToComplexCM g) x‖ +
          ‖S₀.intervalCalculus (realToComplexCM (f - g)) x‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith

theorem relative_intervalCalculus_tendsto
    {ι : Type*} {l : Filter ι}
    (S : ι → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hM : ∀ i, (S i).M = S₀.M)
    (hphi : Tendsto (fun i => (S i).phi) l (𝓝 S₀.phi))
    (hpsi : Tendsto (fun i => (S i).psi) l (𝓝 S₀.psi))
    (g : C(UnitInterval, ℂ)) (x : H) :
    Tendsto (fun i => (S i).intervalCalculus g x) l (𝓝 (S₀.intervalCalculus g x)) := by
  let gre : C(UnitInterval, ℝ) := ⟨fun r => (g r).re, Complex.continuous_re.comp g.continuous⟩
  let gim : C(UnitInterval, ℝ) := ⟨fun r => (g r).im, Complex.continuous_im.comp g.continuous⟩
  have hsplit : g = realToComplexCM gre + Complex.I • realToComplexCM gim := by
    ext r
    change g r = ((g r).re : ℂ) + Complex.I * ((g r).im : ℂ)
    rw [mul_comm, Complex.re_add_im]
  rw [hsplit]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply]
  exact (relative_intervalCalculus_real_tendsto S S₀ hM hphi hpsi gre x).add
    ((relative_intervalCalculus_real_tendsto S S₀ hM hphi hpsi gim x).const_smul Complex.I)

theorem relative_modular_calculus_strong_tendsto
    {ι : Type*} {l : Filter ι}
    (S : ι → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hM : ∀ i, (S i).M = S₀.M)
    (hphi : Tendsto (fun i => (S i).phi) l (𝓝 S₀.phi))
    (hpsi : Tendsto (fun i => (S i).psi) l (𝓝 S₀.psi))
    (F : BoundedContinuousFunction ℝ ℂ) (x : H) :
    Tendsto (fun i => (S i).D.calculus F x) l (𝓝 (S₀.D.calculus F x)) := by
  have hK_tendsto : ∀ y : H, Tendsto (fun i => (S i).K y) l (𝓝 (S₀.K y)) := fun y => by
    have h := relative_intervalCalculus_tendsto S S₀ hM hphi hpsi intervalWeight y
    simpa only [RelativeCyclicSeparatingData.intervalCalculus_weight] using h
  have hdense : ∀ y : H, Tendsto (fun i => (S i).D.calculus F (S₀.K y))
      l (𝓝 (S₀.D.calculus F (S₀.K y))) := by
    intro y
    have ht1 : Tendsto (fun i => (S i).D.calculus F (S₀.K y - (S i).K y)) l (𝓝 0) := by
      refine squeeze_zero_norm (fun i => (S i).D.norm_calculus_apply_le F _) ?_
      have hsub : Tendsto (fun i => ‖S₀.K y - (S i).K y‖) l (𝓝 0) := by
        have ht := ((tendsto_const_nhds (x := S₀.K y)).sub (hK_tendsto y)).norm
        simpa only [sub_self, norm_zero] using ht
      simpa only [mul_zero] using (tendsto_const_nhds (x := ‖F‖)).mul hsub
    have ht2 : Tendsto (fun i => (S i).intervalCalculus (weightedPullback F) y -
        S₀.intervalCalculus (weightedPullback F) y) l (𝓝 0) := by
      have ht := (relative_intervalCalculus_tendsto S S₀ hM hphi hpsi (weightedPullback F) y).sub
        (tendsto_const_nhds (x := S₀.intervalCalculus (weightedPullback F) y))
      simpa only [sub_self] using ht
    have hdiff : Tendsto (fun i => (S i).D.calculus F (S₀.K y) - S₀.D.calculus F (S₀.K y))
        l (𝓝 0) := by
      have heq : (fun i => (S i).D.calculus F (S₀.K y) - S₀.D.calculus F (S₀.K y)) =
          fun i => (S i).D.calculus F (S₀.K y - (S i).K y) +
            ((S i).intervalCalculus (weightedPullback F) y -
              S₀.intervalCalculus (weightedPullback F) y) := by
        funext i
        rw [map_sub]
        have hw_i : (S i).D.calculus F ((S i).K y) =
            (S i).intervalCalculus (weightedPullback F) y :=
          (S i).logCalculus_weighted F y
        have hw_0 : S₀.D.calculus F (S₀.K y) = S₀.intervalCalculus (weightedPullback F) y :=
          S₀.logCalculus_weighted F y
        rw [← hw_i, ← hw_0]
        abel
      rw [heq]
      simpa only [add_zero] using ht1.add ht2
    have hfinal := hdiff.add (tendsto_const_nhds (x := S₀.D.calculus F (S₀.K y)))
    simpa only [sub_add_cancel, zero_add] using hfinal
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hy⟩ := S₀.K_dense.exists_dist_lt x (show 0 < ε / (3 * (‖F‖ + 1)) by positivity)
  have hy' : ‖x - S₀.K y‖ < ε / (3 * (‖F‖ + 1)) := by
    rw [dist_eq_norm] at hy
    exact hy
  have hterm : ‖F‖ * ‖x - S₀.K y‖ < ε / 3 := by
    have hp : 0 < ‖F‖ + 1 := by positivity
    calc ‖F‖ * ‖x - S₀.K y‖ ≤ (‖F‖ + 1) * ‖x - S₀.K y‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖F‖ + 1) * (ε / (3 * (‖F‖ + 1))) := mul_lt_mul_of_pos_left hy' hp
      _ = ε / 3 := by field_simp [hp.ne']
  have hev := Metric.tendsto_nhds.mp (hdense y) (ε / 3) (by positivity)
  filter_upwards [hev] with i hi
  rw [dist_eq_norm] at hi ⊢
  have hsplit : (S i).D.calculus F x - S₀.D.calculus F x =
      (S i).D.calculus F (x - S₀.K y) +
        ((S i).D.calculus F (S₀.K y) - S₀.D.calculus F (S₀.K y)) -
        S₀.D.calculus F (x - S₀.K y) := by
    simp only [map_sub]
    abel
  rw [hsplit]
  have htri : ‖(S i).D.calculus F (x - S₀.K y) +
      ((S i).D.calculus F (S₀.K y) - S₀.D.calculus F (S₀.K y)) -
      S₀.D.calculus F (x - S₀.K y)‖ ≤
      ‖(S i).D.calculus F (x - S₀.K y)‖ +
        ‖(S i).D.calculus F (S₀.K y) - S₀.D.calculus F (S₀.K y)‖ +
        ‖S₀.D.calculus F (x - S₀.K y)‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hb1 := (S i).D.norm_calculus_apply_le F (x - S₀.K y)
  have hb2 := S₀.D.norm_calculus_apply_le F (x - S₀.K y)
  linarith

theorem relative_modular_calculus_apply_tendsto
    {ι : Type*} {l : Filter ι}
    (S : ι → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hM : ∀ i, (S i).M = S₀.M)
    (hphi : Tendsto (fun i => (S i).phi) l (𝓝 S₀.phi))
    (hpsi : Tendsto (fun i => (S i).psi) l (𝓝 S₀.psi))
    (F : BoundedContinuousFunction ℝ ℂ)
    {x : ι → H} {x₀ : H} (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun i => (S i).D.calculus F (x i)) l (𝓝 (S₀.D.calculus F x₀)) := by
  have ht1 : Tendsto (fun i => (S i).D.calculus F (x i - x₀)) l (𝓝 0) := by
    refine squeeze_zero_norm (fun i => (S i).D.norm_calculus_apply_le F _) ?_
    have hsub : Tendsto (fun i => ‖x i - x₀‖) l (𝓝 0) := by
      have ht := (hx.sub (tendsto_const_nhds (x := x₀))).norm
      simpa only [sub_self, norm_zero] using ht
    simpa only [mul_zero] using (tendsto_const_nhds (x := ‖F‖)).mul hsub
  have ht2 := relative_modular_calculus_strong_tendsto S S₀ hM hphi hpsi F x₀
  have hsum : Tendsto (fun i => (S i).D.calculus F (x i - x₀) + (S i).D.calculus F x₀)
      l (𝓝 (0 + S₀.D.calculus F x₀)) := ht1.add ht2
  have heq : (fun i => (S i).D.calculus F (x i - x₀) + (S i).D.calculus F x₀) =
      fun i => (S i).D.calculus F (x i) := by
    funext i
    rw [← map_add, sub_add_cancel]
  rw [heq, zero_add] at hsum
  exact hsum

theorem relative_modular_calculus_inner_tendsto
    {ι : Type*} {l : Filter ι}
    (S : ι → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hM : ∀ i, (S i).M = S₀.M)
    (hphi : Tendsto (fun i => (S i).phi) l (𝓝 S₀.phi))
    (hpsi : Tendsto (fun i => (S i).psi) l (𝓝 S₀.psi))
    (F : BoundedContinuousFunction ℝ ℂ) :
    Tendsto (fun i => inner ℂ (S i).psi ((S i).D.calculus F (S i).psi))
      l (𝓝 (inner ℂ S₀.psi (S₀.D.calculus F S₀.psi))) :=
  Tendsto.inner hpsi (relative_modular_calculus_apply_tendsto S S₀ hM hphi hpsi F hpsi)

theorem arakiApprox_tendsto
    {ι : Type*} {l : Filter ι}
    (S : ι → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hM : ∀ i, (S i).M = S₀.M)
    (hphi : Tendsto (fun i => (S i).phi) l (𝓝 S₀.phi))
    (hpsi : Tendsto (fun i => (S i).psi) l (𝓝 S₀.psi))
    (M : ℕ) :
    Tendsto (fun i => arakiApprox (S i) M) l (𝓝 (arakiApprox S₀ M)) :=
  (Complex.continuous_re.tendsto _).comp
    (relative_modular_calculus_inner_tendsto S S₀ hM hphi hpsi (arakiCutoff M))

theorem arakiRelativeEntropy_le_liminf
    {ι : Type*} {l : Filter ι}
    (S : ι → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hM : ∀ i, (S i).M = S₀.M)
    (hphi : Tendsto (fun i => (S i).phi) l (𝓝 S₀.phi))
    (hpsi : Tendsto (fun i => (S i).psi) l (𝓝 S₀.psi)) :
    arakiRelativeEntropy S₀ ≤ Filter.liminf (fun i => arakiRelativeEntropy (S i)) l := by
  unfold arakiRelativeEntropy
  refine iSup_le fun M => ?_
  have hM_tendsto : Tendsto (fun i => ENNReal.ofReal (arakiApprox (S i) M)) l
      (𝓝 (ENNReal.ofReal (arakiApprox S₀ M))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (arakiApprox_tendsto S S₀ hM hphi hpsi M)
  refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
  have hev : ∀ᶠ i in l, a ≤ ⨆ K : ℕ, ENNReal.ofReal (arakiApprox (S i) K) := by
    filter_upwards [(tendsto_order.mp hM_tendsto).1 a ha] with i hi
    exact hi.le.trans (le_iSup (fun K : ℕ => ENNReal.ofReal (arakiApprox (S i) K)) M)
  exact Filter.le_liminf_of_le (by isBoundedDefault) hev

theorem relative_modular_calculus_inner_tendsto_seq
    (S : ℕ → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hM : ∀ n, (S n).M = S₀.M)
    (hphi : ∀ n, (S n).phi = S₀.phi)
    (hpsi : Tendsto (fun n => (S n).psi) atTop (𝓝 S₀.psi))
    (F : BoundedContinuousFunction ℝ ℂ) :
    Tendsto (fun n => inner ℂ (S n).psi ((S n).D.calculus F (S n).psi))
      atTop (𝓝 (inner ℂ S₀.psi (S₀.D.calculus F S₀.psi))) :=
  relative_modular_calculus_inner_tendsto S S₀ hM
    (tendsto_const_nhds.congr fun n => (hphi n).symm) hpsi F

theorem arakiApprox_tendsto_seq
    (S : ℕ → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hM : ∀ n, (S n).M = S₀.M)
    (hphi : ∀ n, (S n).phi = S₀.phi)
    (hpsi : Tendsto (fun n => (S n).psi) atTop (𝓝 S₀.psi))
    (M : ℕ) :
    Tendsto (fun n => arakiApprox (S n) M) atTop (𝓝 (arakiApprox S₀ M)) :=
  arakiApprox_tendsto S S₀ hM (tendsto_const_nhds.congr fun n => (hphi n).symm) hpsi M

theorem arakiRelativeEntropy_le_liminf_seq
    (S : ℕ → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hM : ∀ n, (S n).M = S₀.M)
    (hphi : ∀ n, (S n).phi = S₀.phi)
    (hpsi : Tendsto (fun n => (S n).psi) atTop (𝓝 S₀.psi)) :
    arakiRelativeEntropy S₀ ≤ Filter.liminf (fun n => arakiRelativeEntropy (S n)) atTop :=
  arakiRelativeEntropy_le_liminf S S₀ hM (tendsto_const_nhds.congr fun n => (hphi n).symm) hpsi

end ContinuityStatements

section ConcreteWitnesses

private def hadamardMat : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • !![(1 : ℂ), (1 : ℂ); (1 : ℂ), (-1 : ℂ)]

private theorem hadamardMat_conjTranspose : hadamardMatᴴ = hadamardMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hadamardMat]

private theorem hadamardMat_mul_self : hadamardMat * hadamardMat = 1 := by
  have hs : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [hadamardMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply_eq, smul_eq_mul, Fin.isValue, Fin.zero_eta]
    ring_nf
    rw [hs]
    norm_num
  · simp [hadamardMat, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [hadamardMat, Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [hadamardMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply_eq, smul_eq_mul, Fin.isValue, Fin.mk_one]
    ring_nf
    rw [hs]
    norm_num

private def hadamardUnitary : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨hadamardMat, by
    rw [Matrix.mem_unitaryGroup_iff']
    change hadamardMatᴴ * hadamardMat = 1
    rw [hadamardMat_conjTranspose, hadamardMat_mul_self]⟩

private def diagPairHerm (p : ℝ) : HermitianMat (Fin 2) ℂ :=
  HermitianMat.diagonal ℂ ![p, 1 - p]

private theorem diagPairHerm_posDef {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (diagPairHerm p).mat.PosDef := by
  rw [diagPairHerm, HermitianMat.diagonal_mat, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i
  · exact Complex.zero_lt_real.mpr hp0
  · exact Complex.zero_lt_real.mpr (sub_pos.mpr hp1)

private def qubitDiagOf (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : MState (Fin 2) where
  M := diagPairHerm p
  nonneg := HermitianMat.zero_le_iff.mpr (diagPairHerm_posDef hp0 hp1).posSemidef
  tr := by
    simp [diagPairHerm, HermitianMat.trace, HermitianMat.diagonal_mat, Matrix.trace,
      Fin.sum_univ_two]

private def qubitOffDiagOf (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) : MState (Fin 2) where
  M := (diagPairHerm q).conj hadamardUnitary.val
  nonneg := HermitianMat.zero_le_iff.mpr
    (HermitianMat.conj_posDef (diagPairHerm_posDef hq0 hq1)
      (Unitary.isUnit_coe (U := hadamardUnitary))).posSemidef
  tr := by
    rw [HermitianMat.trace, HermitianMat.conj_apply_mat, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc]
    have hu : hadamardUnitary.valᴴ * hadamardUnitary.val = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff'.mp hadamardUnitary.property)
    rw [hu, Matrix.one_mul]
    simp [diagPairHerm, HermitianMat.diagonal_mat, Matrix.trace, Fin.sum_univ_two]

private theorem qubitOffDiagOf_posDef {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (qubitOffDiagOf q hq0 hq1).M.mat.PosDef :=
  HermitianMat.conj_posDef (diagPairHerm_posDef hq0 hq1)
    (Unitary.isUnit_coe (U := hadamardUnitary))

private def diagSeqParam (n : ℕ) : ℝ := 1 / 4 + 1 / (8 * ((n : ℝ) + 1))

private def offDiagSeqParam (n : ℕ) : ℝ := 3 / 4 + 1 / (8 * ((n : ℝ) + 1))

private theorem diagSeqParam_pos (n : ℕ) : 0 < diagSeqParam n := by
  unfold diagSeqParam; positivity

private theorem diagSeqParam_lt_one (n : ℕ) : diagSeqParam n < 1 := by
  unfold diagSeqParam
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h2 : 1 / (8 * ((n : ℝ) + 1)) ≤ 1 / 8 := by
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

private theorem offDiagSeqParam_pos (n : ℕ) : 0 < offDiagSeqParam n := by
  unfold offDiagSeqParam; positivity

private theorem offDiagSeqParam_lt_one (n : ℕ) : offDiagSeqParam n < 1 := by
  unfold offDiagSeqParam
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h2 : 1 / (8 * ((n : ℝ) + 1)) ≤ 1 / 8 := by
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

private theorem diagSeqParam_tendsto :
    Tendsto diagSeqParam atTop (𝓝 (1 / 4 : ℝ)) := by
  have h0 : Tendsto (fun n : ℕ => 1 / (8 * ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
    have ht : Tendsto (fun n : ℕ => (1 / 8 : ℝ) * (1 / ((n : ℝ) + 1))) atTop
        (𝓝 ((1 / 8 : ℝ) * 0)) :=
      tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
    have h0' : Tendsto (fun n : ℕ => (1 / 8 : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero] using ht
    exact h0'.congr (fun n => by field_simp)
  have h1 : Tendsto (fun n : ℕ => (1 / 4 : ℝ) + 1 / (8 * ((n : ℝ) + 1))) atTop
      (𝓝 ((1 / 4 : ℝ) + 0)) := tendsto_const_nhds.add h0
  unfold diagSeqParam
  simpa only [add_zero] using h1

private theorem offDiagSeqParam_tendsto :
    Tendsto offDiagSeqParam atTop (𝓝 (3 / 4 : ℝ)) := by
  have h0 : Tendsto (fun n : ℕ => 1 / (8 * ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
    have ht : Tendsto (fun n : ℕ => (1 / 8 : ℝ) * (1 / ((n : ℝ) + 1))) atTop
        (𝓝 ((1 / 8 : ℝ) * 0)) :=
      tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
    have h0' : Tendsto (fun n : ℕ => (1 / 8 : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero] using ht
    exact h0'.congr (fun n => by field_simp)
  have h1 : Tendsto (fun n : ℕ => (3 / 4 : ℝ) + 1 / (8 * ((n : ℝ) + 1))) atTop
      (𝓝 ((3 / 4 : ℝ) + 0)) := tendsto_const_nhds.add h0
  unfold offDiagSeqParam
  simpa only [add_zero] using h1

def qubitPerturbedDiag (n : ℕ) : MState (Fin 2) :=
  qubitDiagOf (diagSeqParam n) (diagSeqParam_pos n) (diagSeqParam_lt_one n)

def qubitPerturbedOffDiag (n : ℕ) : MState (Fin 2) :=
  qubitOffDiagOf (offDiagSeqParam n) (offDiagSeqParam_pos n) (offDiagSeqParam_lt_one n)

private def qubitDiagLimit : MState (Fin 2) :=
  qubitDiagOf (1 / 4) (by norm_num) (by norm_num)

private def qubitOffDiagLimit : MState (Fin 2) :=
  qubitOffDiagOf (3 / 4) (by norm_num) (by norm_num)

private theorem qubitOffDiagLimit_mat :
    qubitOffDiagLimit.M.mat = !![(1 / 2 : ℂ), (1 / 4 : ℂ); (1 / 4 : ℂ), (1 / 2 : ℂ)] := by
  have hs : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  change hadamardMat * (diagPairHerm (3 / 4)).mat * hadamardMatᴴ = _
  rw [hadamardMat_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [diagPairHerm, hadamardMat, HermitianMat.diagonal_mat, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring_nf; rw [hs]; norm_num)

def qubitPsiSeqData (n : ℕ) : RelativeCyclicSeparatingData (HS (Fin 2)) :=
  finiteRelativeData (qubitPerturbedDiag n) qubitOffDiagLimit
    (diagPairHerm_posDef (diagSeqParam_pos n) (diagSeqParam_lt_one n))
    (qubitOffDiagOf_posDef (by norm_num) (by norm_num))

def qubitJointSeqData (n : ℕ) : RelativeCyclicSeparatingData (HS (Fin 2)) :=
  finiteRelativeData (qubitPerturbedDiag n) (qubitPerturbedOffDiag n)
    (diagPairHerm_posDef (diagSeqParam_pos n) (diagSeqParam_lt_one n))
    (qubitOffDiagOf_posDef (offDiagSeqParam_pos n) (offDiagSeqParam_lt_one n))

def qubitLimitData : RelativeCyclicSeparatingData (HS (Fin 2)) :=
  finiteRelativeData qubitDiagLimit qubitOffDiagLimit
    (diagPairHerm_posDef (by norm_num) (by norm_num))
    (qubitOffDiagOf_posDef (by norm_num) (by norm_num))

private theorem ofMat_continuous {d : Type*} [Fintype d] :
    Continuous (ofMat (n := d)) := by
  let L : Matrix d d ℂ →ₗ[ℂ] HS d :=
    { toFun := ofMat
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.continuous_of_finiteDimensional

private def diagSqrtMat (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![((Real.sqrt p : ℝ) : ℂ), ((Real.sqrt (1 - p) : ℝ) : ℂ)]

private theorem diagPairHerm_sqrt_mat (p : ℝ) :
    (diagPairHerm p).sqrt.mat = diagSqrtMat p := by
  rw [diagPairHerm, HermitianMat.sqrt, HermitianMat.cfc_diagonal, HermitianMat.diagonal_mat]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagSqrtMat]

private theorem qubitOffDiagOf_sqrt_mat {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (qubitOffDiagOf q hq0 hq1).M.sqrt.mat =
      hadamardMat * diagSqrtMat q * hadamardMatᴴ := by
  change ((diagPairHerm q).conj hadamardUnitary.val).sqrt.mat = _
  rw [HermitianMat.sqrt, HermitianMat.cfc_conj_unitary, HermitianMat.conj_apply_mat]
  change hadamardMat * (diagPairHerm q).sqrt.mat * hadamardMatᴴ = _
  rw [diagPairHerm_sqrt_mat]

private theorem qubitPerturbedDiag_sqrt_tendsto :
    Tendsto (fun n => ofMat (qubitPerturbedDiag n).M.sqrt.mat) atTop
      (𝓝 (ofMat qubitDiagLimit.M.sqrt.mat)) := by
  have hmat : Tendsto (fun n => (qubitPerturbedDiag n).M.sqrt.mat) atTop
      (𝓝 qubitDiagLimit.M.sqrt.mat) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have hdiag : ∀ n, (qubitPerturbedDiag n).M.sqrt.mat i j = diagSqrtMat (diagSeqParam n) i j :=
      fun n => congrFun₂ (diagPairHerm_sqrt_mat (diagSeqParam n)) i j
    have hlim : qubitDiagLimit.M.sqrt.mat i j = diagSqrtMat (1 / 4) i j :=
      congrFun₂ (diagPairHerm_sqrt_mat (1 / 4)) i j
    simp_rw [hdiag, hlim]
    fin_cases i <;> fin_cases j
    · simp only [diagSqrtMat, Matrix.diagonal_apply_eq]
      exact (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.tendsto.comp
        diagSeqParam_tendsto
    · simp [diagSqrtMat, Matrix.diagonal_apply_ne]
    · simp [diagSqrtMat, Matrix.diagonal_apply_ne]
    · simp only [diagSqrtMat, Matrix.diagonal_apply_eq]
      exact (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.tendsto.comp
        (tendsto_const_nhds.sub diagSeqParam_tendsto)
  exact (ofMat_continuous.tendsto _).comp hmat

private theorem qubitJointSeq_phi_tendsto :
    Tendsto (fun n => (qubitJointSeqData n).phi) atTop (𝓝 qubitLimitData.phi) := by
  change Tendsto (fun n => ofMat (qubitPerturbedOffDiag n).M.sqrt.mat) atTop
    (𝓝 (ofMat qubitOffDiagLimit.M.sqrt.mat))
  have hdiag_lim : Tendsto (fun n => diagSqrtMat (offDiagSeqParam n)) atTop
      (𝓝 (diagSqrtMat (3 / 4))) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    fin_cases i <;> fin_cases j
    · simp only [diagSqrtMat, Matrix.diagonal_apply_eq]
      exact (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.tendsto.comp
        offDiagSeqParam_tendsto
    · simp [diagSqrtMat, Matrix.diagonal_apply_ne]
    · simp [diagSqrtMat, Matrix.diagonal_apply_ne]
    · simp only [diagSqrtMat, Matrix.diagonal_apply_eq]
      exact (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.tendsto.comp
        (tendsto_const_nhds.sub offDiagSeqParam_tendsto)
  have hconj : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℂ => hadamardMat * A * hadamardMatᴴ) := by
    let L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
      { toFun := fun A => hadamardMat * A * hadamardMatᴴ
        map_add' := fun A B => by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c A => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
    exact L.continuous_of_finiteDimensional
  have hmat : Tendsto (fun n => (qubitPerturbedOffDiag n).M.sqrt.mat) atTop
      (𝓝 qubitOffDiagLimit.M.sqrt.mat) := by
    have hfun : (fun n => (qubitPerturbedOffDiag n).M.sqrt.mat) =
        fun n => hadamardMat * diagSqrtMat (offDiagSeqParam n) * hadamardMatᴴ :=
      funext fun n => qubitOffDiagOf_sqrt_mat (offDiagSeqParam_pos n) (offDiagSeqParam_lt_one n)
    have hlim : qubitOffDiagLimit.M.sqrt.mat = hadamardMat * diagSqrtMat (3 / 4) * hadamardMatᴴ :=
      qubitOffDiagOf_sqrt_mat (by norm_num) (by norm_num)
    rw [hfun, hlim]
    exact (hconj.tendsto _).comp hdiag_lim
  exact (ofMat_continuous.tendsto _).comp hmat

private theorem qubitPerturbedDiag_sqrt_ne (n : ℕ) :
    ofMat (qubitPerturbedDiag n).M.sqrt.mat ≠ ofMat qubitDiagLimit.M.sqrt.mat := by
  intro h
  have h00 : (diagPairHerm (diagSeqParam n)).sqrt.mat 0 0 =
      (diagPairHerm (1 / 4)).sqrt.mat 0 0 :=
    congrFun₂ (congrArg toMat h) 0 0
  rw [diagPairHerm_sqrt_mat, diagPairHerm_sqrt_mat] at h00
  simp only [diagSqrtMat, Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at h00
  have hr : Real.sqrt (diagSeqParam n) = Real.sqrt (1 / 4) := Complex.ofReal_injective h00
  have hsq : diagSeqParam n = 1 / 4 := by
    have := congrArg (fun x => x ^ 2) hr
    rw [Real.sq_sqrt (diagSeqParam_pos n).le, Real.sq_sqrt (by norm_num)] at this
    exact this
  have hpos : (0 : ℝ) < 1 / (8 * ((n : ℝ) + 1)) := by positivity
  unfold diagSeqParam at hsq
  linarith

private theorem qubitJointSeq_phi_ne (n : ℕ) :
    (qubitJointSeqData n).phi ≠ qubitLimitData.phi := by
  intro h
  have hm : (qubitPerturbedOffDiag n).M.sqrt.mat = qubitOffDiagLimit.M.sqrt.mat :=
    congrArg toMat h
  have hsq : (qubitPerturbedOffDiag n).M.mat = qubitOffDiagLimit.M.mat := by
    have h1 : (qubitPerturbedOffDiag n).M.sqrt.mat * (qubitPerturbedOffDiag n).M.sqrt.mat =
        (qubitPerturbedOffDiag n).M.mat := by
      simpa only [HermitianMat.mat_pow, sq] using
        congrArg HermitianMat.mat (HermitianMat.sqrt_sq (qubitPerturbedOffDiag n).nonneg)
    have h2 : qubitOffDiagLimit.M.sqrt.mat * qubitOffDiagLimit.M.sqrt.mat =
        qubitOffDiagLimit.M.mat := by
      simpa only [HermitianMat.mat_pow, sq] using
        congrArg HermitianMat.mat (HermitianMat.sqrt_sq qubitOffDiagLimit.nonneg)
    rw [← h1, ← h2, hm]
  have hdiag : (diagPairHerm (offDiagSeqParam n)).mat = (diagPairHerm (3 / 4)).mat := by
    have hconj := congrArg (fun A => hadamardMatᴴ * A * hadamardMat) hsq
    change hadamardMatᴴ * (hadamardMat * (diagPairHerm (offDiagSeqParam n)).mat * hadamardMatᴴ) *
        hadamardMat =
      hadamardMatᴴ * (hadamardMat * (diagPairHerm (3 / 4)).mat * hadamardMatᴴ) *
        hadamardMat at hconj
    rw [hadamardMat_conjTranspose] at hconj
    have hlhs : hadamardMat * (hadamardMat * (diagPairHerm (offDiagSeqParam n)).mat * hadamardMat) *
        hadamardMat = (diagPairHerm (offDiagSeqParam n)).mat := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc hadamardMat hadamardMat, hadamardMat_mul_self, Matrix.one_mul,
        Matrix.mul_one]
    have hrhs : hadamardMat * (hadamardMat * (diagPairHerm (3 / 4)).mat * hadamardMat) *
        hadamardMat = (diagPairHerm (3 / 4)).mat := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc hadamardMat hadamardMat, hadamardMat_mul_self, Matrix.one_mul,
        Matrix.mul_one]
    rw [hlhs, hrhs] at hconj
    exact hconj
  have h00 := congrFun₂ hdiag 0 0
  simp only [diagPairHerm, HermitianMat.diagonal_mat, Matrix.diagonal_apply_eq,
    Matrix.cons_val_zero] at h00
  have hr : offDiagSeqParam n = 3 / 4 := Complex.ofReal_injective h00
  have hpos : (0 : ℝ) < 1 / (8 * ((n : ℝ) + 1)) := by positivity
  unfold offDiagSeqParam at hr
  linarith

private theorem qubitLimit_noncomm_and_pos :
    qubitDiagLimit.M.mat * qubitOffDiagLimit.M.mat ≠
      qubitOffDiagLimit.M.mat * qubitDiagLimit.M.mat ∧
    0 < arakiRelativeEntropy qubitLimitData := by
  have hne : qubitDiagLimit.M.mat * qubitOffDiagLimit.M.mat ≠
      qubitOffDiagLimit.M.mat * qubitDiagLimit.M.mat := by
    intro hcomm
    have h01 := congrFun₂ hcomm 0 1
    rw [qubitOffDiagLimit_mat] at h01
    simp [qubitDiagLimit, qubitDiagOf, diagPairHerm, HermitianMat.diagonal_mat,
      Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  have hpos : 0 < arakiRelativeEntropy qubitLimitData := by
    rw [pos_iff_ne_zero]
    intro hz
    have hst := (arakiRelativeEntropy_eq_zero_iff _).mp hz
    let e00 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single (0 : Fin 2) (0 : Fin 2) 1
    have he := hst (leftMulOp e00) ((mem_leftMulVN_iff _).mpr ⟨e00, rfl⟩)
    change inner ℂ (ofMat qubitDiagLimit.M.sqrt.mat)
        (ofMat (e00 * qubitDiagLimit.M.sqrt.mat)) =
      inner ℂ (ofMat qubitOffDiagLimit.M.sqrt.mat)
        (ofMat (e00 * qubitOffDiagLimit.M.sqrt.mat)) at he
    have hsq1 : qubitDiagLimit.M.sqrt.mat * qubitDiagLimit.M.sqrt.mat = qubitDiagLimit.M.mat := by
      simpa only [HermitianMat.mat_pow, sq] using
        congrArg HermitianMat.mat (HermitianMat.sqrt_sq qubitDiagLimit.nonneg)
    have hsq2 : qubitOffDiagLimit.M.sqrt.mat * qubitOffDiagLimit.M.sqrt.mat =
        qubitOffDiagLimit.M.mat := by
      simpa only [HermitianMat.mat_pow, sq] using
        congrArg HermitianMat.mat (HermitianMat.sqrt_sq qubitOffDiagLimit.nonneg)
    rw [inner_ofMat, inner_ofMat, qubitDiagLimit.M.sqrt.H.eq, qubitOffDiagLimit.M.sqrt.H.eq] at he
    rw [Matrix.trace_mul_comm qubitDiagLimit.M.sqrt.mat, Matrix.mul_assoc, hsq1] at he
    rw [Matrix.trace_mul_comm qubitOffDiagLimit.M.sqrt.mat, Matrix.mul_assoc, hsq2] at he
    rw [qubitOffDiagLimit_mat] at he
    simp [e00, qubitDiagLimit, qubitDiagOf, diagPairHerm, HermitianMat.diagonal_mat,
      Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] at he
  exact ⟨hne, hpos⟩

theorem noncommuting_qubit_psi_seq_hypotheses :
    (∀ n, (qubitPsiSeqData n).M = qubitLimitData.M) ∧
    (∀ n, (qubitPsiSeqData n).phi = qubitLimitData.phi) ∧
    Tendsto (fun n => (qubitPsiSeqData n).psi) atTop (𝓝 qubitLimitData.psi) ∧
    (∀ n, (qubitPsiSeqData n).psi ≠ qubitLimitData.psi) ∧
    qubitDiagLimit.M.mat * qubitOffDiagLimit.M.mat ≠
      qubitOffDiagLimit.M.mat * qubitDiagLimit.M.mat ∧
    0 < arakiRelativeEntropy qubitLimitData := by
  refine ⟨fun _ => ?_, fun _ => ?_, ?_, ?_,
    qubitLimit_noncomm_and_pos.1, qubitLimit_noncomm_and_pos.2⟩
  · change leftMulVN (Fin 2) = leftMulVN (Fin 2); rfl
  · change ofMat qubitOffDiagLimit.M.sqrt.mat = ofMat qubitOffDiagLimit.M.sqrt.mat; rfl
  · change Tendsto (fun n => ofMat (qubitPerturbedDiag n).M.sqrt.mat) atTop
      (𝓝 (ofMat qubitDiagLimit.M.sqrt.mat))
    exact qubitPerturbedDiag_sqrt_tendsto
  · intro n
    change ofMat (qubitPerturbedDiag n).M.sqrt.mat ≠ ofMat qubitDiagLimit.M.sqrt.mat
    exact qubitPerturbedDiag_sqrt_ne n

theorem noncommuting_qubit_joint_seq_hypotheses :
    (∀ n, (qubitJointSeqData n).M = qubitLimitData.M) ∧
    Tendsto (fun n => (qubitJointSeqData n).phi) atTop (𝓝 qubitLimitData.phi) ∧
    Tendsto (fun n => (qubitJointSeqData n).psi) atTop (𝓝 qubitLimitData.psi) ∧
    (∀ n, (qubitJointSeqData n).phi ≠ qubitLimitData.phi ∧
      (qubitJointSeqData n).psi ≠ qubitLimitData.psi) ∧
    qubitDiagLimit.M.mat * qubitOffDiagLimit.M.mat ≠
      qubitOffDiagLimit.M.mat * qubitDiagLimit.M.mat ∧
    0 < arakiRelativeEntropy qubitLimitData := by
  refine ⟨fun _ => ?_, qubitJointSeq_phi_tendsto, ?_, fun n => ⟨qubitJointSeq_phi_ne n, ?_⟩,
    qubitLimit_noncomm_and_pos.1, qubitLimit_noncomm_and_pos.2⟩
  · change leftMulVN (Fin 2) = leftMulVN (Fin 2); rfl
  · change Tendsto (fun n => ofMat (qubitPerturbedDiag n).M.sqrt.mat) atTop
      (𝓝 (ofMat qubitDiagLimit.M.sqrt.mat))
    exact qubitPerturbedDiag_sqrt_tendsto
  · change ofMat (qubitPerturbedDiag n).M.sqrt.mat ≠ ofMat qubitDiagLimit.M.sqrt.mat
    exact qubitPerturbedDiag_sqrt_ne n

theorem noncommuting_qubit_psi_seq_witness :
    (∀ F : BoundedContinuousFunction ℝ ℂ,
      Tendsto (fun n => inner ℂ (qubitPsiSeqData n).psi
          ((qubitPsiSeqData n).D.calculus F (qubitPsiSeqData n).psi))
        atTop (𝓝 (inner ℂ qubitLimitData.psi (qubitLimitData.D.calculus F qubitLimitData.psi)))) ∧
    (∀ M : ℕ,
      Tendsto (fun n => arakiApprox (qubitPsiSeqData n) M) atTop
        (𝓝 (arakiApprox qubitLimitData M))) ∧
    arakiRelativeEntropy qubitLimitData ≤
      Filter.liminf (fun n => arakiRelativeEntropy (qubitPsiSeqData n)) atTop := by
  obtain ⟨hM, hphi, hpsi, _, _, _⟩ := noncommuting_qubit_psi_seq_hypotheses
  exact ⟨fun F => relative_modular_calculus_inner_tendsto_seq qubitPsiSeqData qubitLimitData
      hM hphi hpsi F,
    fun M => arakiApprox_tendsto_seq qubitPsiSeqData qubitLimitData hM hphi hpsi M,
    arakiRelativeEntropy_le_liminf_seq qubitPsiSeqData qubitLimitData hM hphi hpsi⟩

theorem noncommuting_qubit_joint_seq_witness :
    (∀ F : BoundedContinuousFunction ℝ ℂ,
      Tendsto (fun n => inner ℂ (qubitJointSeqData n).psi
          ((qubitJointSeqData n).D.calculus F (qubitJointSeqData n).psi))
        atTop (𝓝 (inner ℂ qubitLimitData.psi (qubitLimitData.D.calculus F qubitLimitData.psi)))) ∧
    (∀ M : ℕ,
      Tendsto (fun n => arakiApprox (qubitJointSeqData n) M) atTop
        (𝓝 (arakiApprox qubitLimitData M))) ∧
    arakiRelativeEntropy qubitLimitData ≤
      Filter.liminf (fun n => arakiRelativeEntropy (qubitJointSeqData n)) atTop := by
  obtain ⟨hM, hphi, hpsi, _, _, _⟩ := noncommuting_qubit_joint_seq_hypotheses
  exact ⟨fun F => relative_modular_calculus_inner_tendsto qubitJointSeqData qubitLimitData
      hM hphi hpsi F,
    fun M => arakiApprox_tendsto qubitJointSeqData qubitLimitData hM hphi hpsi M,
    arakiRelativeEntropy_le_liminf qubitJointSeqData qubitLimitData hM hphi hpsi⟩

end ConcreteWitnesses

assert_pure_kernel graphProjection_apply_pair
assert_pure_kernel relative_graph_orth_iff_mem_commutant_closure
assert_pure_kernel graphProjection_tendsto
assert_pure_kernel relative_blockA_tendsto
assert_pure_kernel relative_A_tendsto
assert_pure_kernel relative_intervalCalculus_tendsto
assert_pure_kernel relative_modular_calculus_strong_tendsto
assert_pure_kernel relative_modular_calculus_apply_tendsto
assert_pure_kernel relative_modular_calculus_inner_tendsto
assert_pure_kernel arakiApprox_tendsto
assert_pure_kernel arakiRelativeEntropy_le_liminf
assert_pure_kernel relative_modular_calculus_inner_tendsto_seq
assert_pure_kernel arakiApprox_tendsto_seq
assert_pure_kernel arakiRelativeEntropy_le_liminf_seq
assert_pure_kernel noncommuting_qubit_psi_seq_hypotheses
assert_pure_kernel noncommuting_qubit_joint_seq_hypotheses
assert_pure_kernel noncommuting_qubit_psi_seq_witness
assert_pure_kernel noncommuting_qubit_joint_seq_witness

assert_statement_coupled graphProjection_apply_pair
  [graphProjection, RelativeCyclicSeparatingData.blockA, RelativeCyclicSeparatingData.blockB,
   RelativeCyclicSeparatingData.blockC, RelativeCyclicSeparatingData.blockD]
assert_statement_coupled relative_graph_orth_iff_mem_commutant_closure
  [RelativeCyclicSeparatingData.graph, VonNeumannAlgebra.commutant]
assert_statement_coupled graphProjection_tendsto
  [graphProjection, RelativeCyclicSeparatingData]
assert_statement_coupled relative_blockA_tendsto
  [RelativeCyclicSeparatingData.blockA]
assert_statement_coupled relative_A_tendsto
  [RelativeCyclicSeparatingData.A]
assert_statement_coupled relative_intervalCalculus_tendsto
  [RelativeCyclicSeparatingData.intervalCalculus]
assert_statement_coupled relative_modular_calculus_strong_tendsto
  [RelativeCyclicSeparatingData.D, RealSpectralCalculus.calculus]
assert_statement_coupled relative_modular_calculus_apply_tendsto
  [RelativeCyclicSeparatingData.D, RealSpectralCalculus.calculus]
assert_statement_coupled relative_modular_calculus_inner_tendsto
  [RelativeCyclicSeparatingData.D, RealSpectralCalculus.calculus]
assert_statement_coupled arakiApprox_tendsto
  [arakiApprox, RelativeCyclicSeparatingData]
assert_statement_coupled arakiRelativeEntropy_le_liminf
  [arakiRelativeEntropy, RelativeCyclicSeparatingData]
assert_statement_coupled relative_modular_calculus_inner_tendsto_seq
  [RelativeCyclicSeparatingData.D, RealSpectralCalculus.calculus]
assert_statement_coupled arakiApprox_tendsto_seq
  [arakiApprox, RelativeCyclicSeparatingData]
assert_statement_coupled arakiRelativeEntropy_le_liminf_seq
  [arakiRelativeEntropy, RelativeCyclicSeparatingData]
assert_statement_coupled noncommuting_qubit_psi_seq_hypotheses
  [qubitPsiSeqData, qubitLimitData, arakiRelativeEntropy]
assert_statement_coupled noncommuting_qubit_joint_seq_hypotheses
  [qubitJointSeqData, qubitLimitData, arakiRelativeEntropy]
assert_statement_coupled noncommuting_qubit_psi_seq_witness
  [qubitPsiSeqData, qubitLimitData, arakiApprox, arakiRelativeEntropy]
assert_statement_coupled noncommuting_qubit_joint_seq_witness
  [qubitJointSeqData, qubitLimitData, arakiApprox, arakiRelativeEntropy]

end

end PhysProof.Physics.QFT.FreeField.RelativeEntropyContinuity
