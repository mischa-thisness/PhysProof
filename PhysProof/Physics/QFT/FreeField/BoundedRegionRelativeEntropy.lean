import PhysProof.Physics.QFT.FreeField.CutWedgeRelativeEntropy
import PhysProof.Physics.QFT.FreeField.RelativeEntropyMonotonicity
import PhysProof.Physics.QFT.FreeField.FreeScalarCompactSmearingApproximation
import PhysProof.Physics.QFT.FreeField.FockPoincareStrongContinuity
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel

/-! Bounded-Region Relative Entropy — Reeh-Schlieder, monotonicity, causal vanishing, and wedge-exhaustion limit for coherent waves and region unitaries in 4D free massive scalar QFT; unitary finiteness assumes boost domain. -/

namespace PhysProof.Physics.QFT.FreeField.BoundedRegionRelativeEntropy

open Filter MeasureTheory Set Topology
open PhysProof.BoseFockSpace PhysProof.FockAntiunitary PhysProof.FreeScalarLocalAlgebras
open PhysProof.FreeScalarVacuumAlgebraNet
open PhysProof.ModularTheory.BoundedRecovery
open PhysProof.Analysis.ModularTheory.ArakiRelativeEntropy
open PhysProof.Analysis.ModularTheory.BorelSpectralBridge
open PhysProof.Physics.QFT.FreeField.CoherentStatesWeyl
open PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar
open PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
open PhysProof.Physics.QFT.FreeField.CutWedgeRelativeEntropy
open PhysProof.Physics.QFT.FreeField.RelativeEntropyMonotonicity
open PhysProof.Physics.QFT.FreeField.RelativeEntropyContinuity
open PhysProof.Physics.QFT.Axioms.ModularRelativeEntropy
open scoped BigOperators ComplexConjugate ComplexOrder NNReal

noncomputable section

universe u

section IncreasingAlgebraConvergence

set_option backward.isDefEq.respectTransparency false

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def unionStarSubalgebra
    (S : ℕ → RelativeCyclicSeparatingData H)
    (hmono : Monotone (fun n => (S n).M)) :
    StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := ⋃ n : ℕ, ((S n).M : Set (H →L[ℂ] H))
  mul_mem' := by
    rintro a b ⟨_, ⟨m, rfl⟩, ha⟩ ⟨_, ⟨n, rfl⟩, hb⟩
    exact Set.mem_iUnion.mpr ⟨max m n,
      mul_mem (hmono (le_max_left m n) ha) (hmono (le_max_right m n) hb)⟩
  one_mem' := Set.mem_iUnion.mpr ⟨0, one_mem (S 0).M⟩
  add_mem' := by
    rintro a b ⟨_, ⟨m, rfl⟩, ha⟩ ⟨_, ⟨n, rfl⟩, hb⟩
    exact Set.mem_iUnion.mpr ⟨max m n,
      add_mem (hmono (le_max_left m n) ha) (hmono (le_max_right m n) hb)⟩
  zero_mem' := Set.mem_iUnion.mpr ⟨0, zero_mem (S 0).M⟩
  algebraMap_mem' c :=
    Set.mem_iUnion.mpr ⟨0, (S 0).M.toStarSubalgebra.algebraMap_mem c⟩
  star_mem' := by
    rintro a ⟨_, ⟨m, rfl⟩, ha⟩
    exact Set.mem_iUnion.mpr ⟨m, star_mem ha⟩

private def starOrbitGraphMap (A : StarSubalgebra ℂ (H →L[ℂ] H)) (xi z : H) (eps : ℝ) :
    A →ₗ[ℂ] HilbertPair H where
  toFun a := HilbertPair.pair ((a : H →L[ℂ] H) xi) ((eps : ℂ) • (a : H →L[ℂ] H) z)
  map_add' a b := by
    change HilbertPair.pair _ ((eps : ℂ) • ((a : H →L[ℂ] H) z + (b : H →L[ℂ] H) z)) = _
    rw [smul_add]
    rfl
  map_smul' c a := by
    change HilbertPair.pair (c • (a : H →L[ℂ] H) xi)
      ((eps : ℂ) • (c • (a : H →L[ℂ] H) z)) = _
    rw [smul_comm (eps : ℂ) c]
    rfl

private def starOrbitGraph (A : StarSubalgebra ℂ (H →L[ℂ] H)) (xi z : H) (eps : ℝ) :
    Submodule ℂ (HilbertPair H) :=
  (starOrbitGraphMap A xi z eps).range.topologicalClosure

private theorem starOrbitGraph_core_mem (A : StarSubalgebra ℂ (H →L[ℂ] H))
    (xi z : H) (eps : ℝ) (a : H →L[ℂ] H) (ha : a ∈ A) :
    HilbertPair.pair (a xi) ((eps : ℂ) • a z) ∈ starOrbitGraph A xi z eps :=
  Submodule.le_topologicalClosure _ ⟨⟨a, ha⟩, rfl⟩

private theorem starOrbitGraph_invariant (A : StarSubalgebra ℂ (H →L[ℂ] H))
    (xi z : H) (eps : ℝ) (a : H →L[ℂ] H) (ha : a ∈ A) :
    starOrbitGraph A xi z eps ∈ Module.End.invtSubmodule (HilbertPair.diag a) := by
  apply Submodule.topologicalClosure_mem_invtSubmodule
  rintro x ⟨b, rfl⟩
  refine ⟨⟨a * (b : H →L[ℂ] H), mul_mem ha b.property⟩, ?_⟩
  change HilbertPair.pair _ _ = HilbertPair.diag a (HilbertPair.pair _ _)
  simp only [HilbertPair.diag_pair, _root_.mul_apply_eq_comp, map_smul]

private theorem starOrbitGraph_hasProjection (A : StarSubalgebra ℂ (H →L[ℂ] H))
    (xi z : H) (eps : ℝ) : (starOrbitGraph A xi z eps).HasOrthogonalProjection := by
  unfold starOrbitGraph
  infer_instance

private def starGraphBlock (A : StarSubalgebra ℂ (H →L[ℂ] H)) (xi z : H) (eps : ℝ)
    (i j : Bool) : H →L[ℂ] H :=
  let : (starOrbitGraph A xi z eps).HasOrthogonalProjection :=
    starOrbitGraph_hasProjection A xi z eps
  (if i then WithLp.sndL 2 ℂ H H else WithLp.fstL 2 ℂ H H).comp
    ((starOrbitGraph A xi z eps).starProjection.comp
      (if j then HilbertPair.inr else HilbertPair.inl))

private theorem starGraphBlock_commutes (A : StarSubalgebra ℂ (H →L[ℂ] H))
    (xi z : H) (eps : ℝ) (i j : Bool) (a : H →L[ℂ] H) (ha : a ∈ A) :
    a * starGraphBlock A xi z eps i j = starGraphBlock A xi z eps i j * a := by
  let : (starOrbitGraph A xi z eps).HasOrthogonalProjection :=
    starOrbitGraph_hasProjection A xi z eps
  have hh : Commute (starOrbitGraph A xi z eps).starProjection (HilbertPair.diag a) := by
    apply projection_commute_of_invariant
    · exact starOrbitGraph_invariant A xi z eps a ha
    · rw [HilbertPair.star_diag]
      exact starOrbitGraph_invariant A xi z eps (star a) (star_mem ha)
  apply ContinuousLinearMap.ext
  intro h
  have he := congrArg (fun T : HilbertPair H →L[ℂ] HilbertPair H =>
    T ((if j then HilbertPair.inr else HilbertPair.inl) h)) hh.eq
  have he' := congrArg
    (fun x : HilbertPair H => (if i then WithLp.sndL 2 ℂ H H else WithLp.fstL 2 ℂ H H) x) he
  cases i <;> cases j <;>
    simpa only [starGraphBlock, Bool.false_eq_true, ↓reduceIte, _root_.mul_apply_eq_comp,
      ContinuousLinearMap.comp_apply, HilbertPair.inl_apply, HilbertPair.inr_apply,
      HilbertPair.diag_pair, HilbertPair.fst_diag, HilbertPair.snd_diag, map_zero] using he'.symm

private theorem starGraphBlock_star (A : StarSubalgebra ℂ (H →L[ℂ] H))
    (xi z : H) (eps : ℝ) (i j : Bool) :
    star (starGraphBlock A xi z eps i j) = starGraphBlock A xi z eps j i := by
  let : (starOrbitGraph A xi z eps).HasOrthogonalProjection :=
    starOrbitGraph_hasProjection A xi z eps
  have hp : (starOrbitGraph A xi z eps).starProjection.adjoint =
      (starOrbitGraph A xi z eps).starProjection :=
    (isSelfAdjoint_starProjection _).star_eq
  cases i <;> cases j <;>
    simp only [starGraphBlock, Bool.false_eq_true, ↓reduceIte,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      ← HilbertPair.star_inl, ← HilbertPair.star_inr, ContinuousLinearMap.adjoint_adjoint,
      hp, ContinuousLinearMap.comp_assoc]

private theorem inner_eq_of_orth_starSubalgebra (A : StarSubalgebra ℂ (H →L[ℂ] H))
    (phi psi u v : H)
    (horth : ∀ a : H →L[ℂ] H, a ∈ A →
      (inner ℂ (a psi) u + inner ℂ ((star a) phi) v).re = 0)
    (a : H →L[ℂ] H) (ha : a ∈ A) :
    inner ℂ (a phi) (-v) = inner ℂ (a u) psi := by
  have hcm : ∀ c : H →L[ℂ] H, c ∈ A → inner ℂ (c psi) u = inner ℂ (-v) ((star c) phi) := by
    intro c hc
    have h1 := horth c hc
    have h2 := horth (Complex.I • c) (A.smul_mem hc Complex.I)
    rw [star_smul, Complex.star_def, Complex.conj_I] at h2
    change (inner ℂ (Complex.I • c psi) u +
      inner ℂ (-Complex.I • (star c) phi) v).re = 0 at h2
    have hre : (inner ℂ (c psi) u).re = (inner ℂ (-v) ((star c) phi)).re := by
      have hsymm : (inner ℂ v ((star c) phi)).re = (inner ℂ ((star c) phi) v).re :=
        inner_re_symm (𝕜 := ℂ) v ((star c) phi)
      have hneg : (inner ℂ (-v) ((star c) phi)).re = -(inner ℂ ((star c) phi) v).re := by
        rw [inner_neg_left, Complex.neg_re, hsymm]
      rw [Complex.add_re] at h1
      linarith
    have him : (inner ℂ (c psi) u).im = (inner ℂ (-v) ((star c) phi)).im := by
      rw [Complex.add_re, inner_smul_left, inner_smul_left] at h2
      simp only [map_neg, Complex.conj_I, neg_neg, Complex.mul_re, Complex.neg_re,
        Complex.I_re, Complex.I_im, zero_mul, zero_sub, one_mul, neg_mul] at h2
      have hneg_im : (inner ℂ (-v) ((star c) phi)).im = (inner ℂ ((star c) phi) v).im := by
        rw [inner_neg_left, Complex.neg_im, ← inner_conj_symm, Complex.conj_im, neg_neg]
      linarith
    exact Complex.ext hre him
  have hs := hcm (star a) (star_mem ha)
  rw [star_star] at hs
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left] at hs
  have hconj := congrArg (starRingEnd ℂ) hs
  rw [inner_conj_symm, inner_conj_symm] at hconj
  exact hconj.symm

private theorem starOrbitGraph_orth_mem (A : StarSubalgebra ℂ (H →L[ℂ] H))
    (phi psi u v : H)
    (horth : ∀ a : H →L[ℂ] H, a ∈ A →
      (inner ℂ (a psi) u + inner ℂ ((star a) phi) v).re = 0)
    (eps : ℝ) (c : H →L[ℂ] H) (hc : c ∈ A) :
    HilbertPair.pair (-(eps : ℂ) • c (-v)) (c psi) ∈ (starOrbitGraph A phi u eps)ᗮ := by
  rw [starOrbitGraph, Submodule.orthogonal_closure]
  rintro x ⟨a, rfl⟩
  change inner ℂ (HilbertPair.pair ((a : H →L[ℂ] H) phi) ((eps : ℂ) • (a : H →L[ℂ] H) u))
    (HilbertPair.pair (-(eps : ℂ) • c (-v)) (c psi)) = 0
  rw [HilbertPair.inner_pair, inner_smul_right, inner_smul_left]
  simp only [Complex.conj_ofReal]
  have h1 : inner ℂ ((a : H →L[ℂ] H) phi) (c (-v)) =
      inner ℂ ((star c * (a : H →L[ℂ] H)) phi) (-v) := by
    change inner ℂ ((a : H →L[ℂ] H) phi) (c (-v)) =
      inner ℂ ((star c) ((a : H →L[ℂ] H) phi)) (-v)
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have h2 : inner ℂ ((a : H →L[ℂ] H) u) (c psi) =
      inner ℂ ((star c * (a : H →L[ℂ] H)) u) psi := by
    change inner ℂ ((a : H →L[ℂ] H) u) (c psi) =
      inner ℂ ((star c) ((a : H →L[ℂ] H) u)) psi
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  rw [h1, h2, inner_eq_of_orth_starSubalgebra A phi psi u v horth (star c * a)
    (mul_mem (star_mem hc) a.property)]
  ring

private theorem starOrbitGraph_projection_inl_tendsto (A : StarSubalgebra ℂ (H →L[ℂ] H))
    (xi z : H) (hcyc : Dense {h : H | ∃ a : H →L[ℂ] H, a ∈ A ∧ a xi = h})
    (eps : ℕ → ℝ) (heps : Tendsto eps atTop (𝓝 0)) (h : H) :
    Tendsto (fun n =>
        let : (starOrbitGraph A xi z (eps n)).HasOrthogonalProjection :=
          starOrbitGraph_hasProjection A xi z (eps n)
        (starOrbitGraph A xi z (eps n)).starProjection (HilbertPair.inl h))
      atTop (𝓝 (HilbertPair.inl h)) := by
  apply Metric.tendsto_atTop.mpr
  intro d hd
  obtain ⟨v, ⟨a, ha, rfl⟩, hv⟩ := hcyc.exists_dist_lt h (show 0 < d / 2 by positivity)
  have ht : Tendsto (fun n => ‖(eps n : ℂ) • a z‖) atTop (𝓝 0) := by
    have hh := (Complex.continuous_ofReal.tendsto _ |>.comp heps).smul_const (a z)
    convert hh.norm using 1 <;> simp
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 (d / 2) (by positivity))
  refine ⟨N, fun n hn => ?_⟩
  let : (starOrbitGraph A xi z (eps n)).HasOrthogonalProjection :=
    starOrbitGraph_hasProjection A xi z (eps n)
  rw [dist_eq_norm]
  have hb := projection_distance_le (starOrbitGraph A xi z (eps n))
    (HilbertPair.inl h) (HilbertPair.pair (a xi) ((eps n : ℂ) • a z))
    (starOrbitGraph_core_mem A xi z (eps n) a ha)
  change _ ≤ ‖HilbertPair.pair (h - a xi) (0 - ((eps n : ℂ) • a z))‖ at hb
  rw [zero_sub] at hb
  have hl := hb.trans (HilbertPair.norm_pair_le _ _)
  simp only [norm_neg] at hl
  rw [dist_eq_norm] at hv
  linarith [hN n hn]

private theorem starOrbitGraph_projection_inr_tendsto (A : StarSubalgebra ℂ (H →L[ℂ] H))
    (phi psi u v : H)
    (hcyc_psi : Dense {h : H | ∃ a : H →L[ℂ] H, a ∈ A ∧ a psi = h})
    (horth : ∀ a : H →L[ℂ] H, a ∈ A →
      (inner ℂ (a psi) u + inner ℂ ((star a) phi) v).re = 0)
    (eps : ℕ → ℝ) (heps : Tendsto eps atTop (𝓝 0)) (h : H) :
    Tendsto (fun n =>
        let : (starOrbitGraph A phi u (eps n)).HasOrthogonalProjection :=
          starOrbitGraph_hasProjection A phi u (eps n)
        (starOrbitGraph A phi u (eps n)).starProjection (HilbertPair.inr h))
      atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro d hd
  obtain ⟨z, ⟨c, hc, rfl⟩, hz⟩ := hcyc_psi.exists_dist_lt h (show 0 < d / 2 by positivity)
  have ht : Tendsto (fun n => ‖(eps n : ℂ) • c (-v)‖) atTop (𝓝 0) := by
    have hh := (Complex.continuous_ofReal.tendsto _ |>.comp heps).smul_const (c (-v))
    convert hh.norm using 1 <;> simp
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 (d / 2) (by positivity))
  refine ⟨N, fun n hn => ?_⟩
  let : (starOrbitGraph A phi u (eps n)).HasOrthogonalProjection :=
    starOrbitGraph_hasProjection A phi u (eps n)
  rw [dist_zero_right]
  have hb := projection_norm_le_distance_orthogonal (starOrbitGraph A phi u (eps n))
    (HilbertPair.inr h) (HilbertPair.pair (-(eps n : ℂ) • c (-v)) (c psi))
    (starOrbitGraph_orth_mem A phi psi u v horth (eps n) c hc)
  have he : HilbertPair.inr h - HilbertPair.pair (-(eps n : ℂ) • c (-v)) (c psi) =
      HilbertPair.pair ((eps n : ℂ) • c (-v)) (h - c psi) := by
    change HilbertPair.pair (0 - (-(eps n : ℂ) • c (-v))) (h - c psi) = _
    simp only [neg_smul, sub_neg_eq_add, zero_add]
  rw [he] at hb
  have hl := hb.trans (HilbertPair.norm_pair_le _ _)
  rw [dist_eq_norm] at hz
  linarith [hN n hn]

private theorem graph_le_of_le_same_vectors
    (S₁ S₂ : RelativeCyclicSeparatingData H)
    (hM : S₁.M ≤ S₂.M) (hphi : S₁.phi = S₂.phi) (hpsi : S₁.psi = S₂.psi) :
    S₁.graph ≤ S₂.graph := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  refine Submodule.topologicalClosure_minimal _ ?_ S₂.graph_isClosed
  rintro x ⟨a, rfl⟩
  change HilbertPair.pair ((a : H →L[ℂ] H) S₁.psi) ((star (a : H →L[ℂ] H)) S₁.phi) ∈ S₂.graph
  rw [hphi, hpsi]
  exact S₂.core_mem_graph a (hM a.property)

private theorem graph_iSup_closure_eq
    (S : ℕ → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hmono : Monotone (fun n => (S n).M))
    (hle : ∀ n, (S n).M ≤ S₀.M)
    (hcomm : ∀ b : H →L[ℂ] H, (∀ n, b ∈ (S n).M.commutant) → b ∈ S₀.M.commutant)
    (hphi : ∀ n, (S n).phi = S₀.phi)
    (hpsi : ∀ n, (S n).psi = S₀.psi) :
    (⨆ n : ℕ, (S n).graph).topologicalClosure = S₀.graph := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let Gsup : Submodule ℝ (HilbertPair H) := (⨆ n : ℕ, (S n).graph).topologicalClosure
  have hle_sup : Gsup ≤ S₀.graph :=
    Submodule.topologicalClosure_minimal _
      (iSup_le fun n => graph_le_of_le_same_vectors (S n) S₀ (hle n) (hphi n) (hpsi n))
      S₀.graph_isClosed
  have horth_le : Gsupᗮ ≤ S₀.graphᗮ := by
    intro q hq
    rcases q with ⟨u, v⟩
    let A : StarSubalgebra ℂ (H →L[ℂ] H) := unionStarSubalgebra S hmono
    have horthA : ∀ a : H →L[ℂ] H, a ∈ A →
        (inner ℂ (a S₀.psi) u + inner ℂ ((star a) S₀.phi) v).re = 0 := by
      intro a ha
      obtain ⟨n, han⟩ := Set.mem_iUnion.mp ha
      have hmem : HilbertPair.pair (a S₀.psi) ((star a) S₀.phi) ∈ Gsup := by
        refine Submodule.le_topologicalClosure _ (le_iSup (fun k => (S k).graph) n ?_)
        rw [← hphi n, ← hpsi n]
        exact (S n).core_mem_graph a han
      have h0 := (Submodule.mem_orthogonal Gsup _).mp hq _ hmem
      change (inner ℂ (a S₀.psi) u).re + (inner ℂ ((star a) S₀.phi) v).re = 0 at h0
      rw [Complex.add_re]
      exact h0
    have hcyc_phi : Dense {h : H | ∃ a : H →L[ℂ] H, a ∈ A ∧ a S₀.phi = h} := by
      rw [← hphi 0]
      exact (S 0).cyclic_phi.mono (by
        rintro h ⟨a, ha, rfl⟩
        exact ⟨a, Set.mem_iUnion.mpr ⟨0, ha⟩, rfl⟩)
    have hcyc_psi : Dense {h : H | ∃ a : H →L[ℂ] H, a ∈ A ∧ a S₀.psi = h} := by
      rw [← hpsi 0]
      exact (S 0).cyclic_psi.mono (by
        rintro h ⟨a, ha, rfl⟩
        exact ⟨a, Set.mem_iUnion.mpr ⟨0, ha⟩, rfl⟩)
    let eps : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    have heps : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have heps_ne : ∀ k, (eps k : ℂ) ≠ 0 := fun k =>
      Complex.ofReal_ne_zero.mpr (by dsimp [eps]; positivity)
    let b : ℕ → H →L[ℂ] H := fun k =>
      ((eps k : ℝ) : ℂ)⁻¹ • starGraphBlock A S₀.phi u (eps k) true false
    have hb_mem : ∀ k, b k ∈ S₀.M.commutant := fun k => by
      refine S₀.M.commutant.toStarSubalgebra.smul_mem ?_ _
      refine hcomm _ fun n => VonNeumannAlgebra.mem_commutant_iff.mpr fun a ha => ?_
      exact starGraphBlock_commutes A S₀.phi u (eps k) true false a
        (Set.mem_iUnion.mpr ⟨n, ha⟩)
    have hb_phi : ∀ k, b k S₀.phi = u - starGraphBlock A S₀.phi u (eps k) true true u := by
      intro k
      let G := starOrbitGraph A S₀.phi u (eps k)
      let : G.HasOrthogonalProjection := starOrbitGraph_hasProjection A S₀.phi u (eps k)
      have hc : HilbertPair.pair S₀.phi ((eps k : ℂ) • u) ∈ G := by
        simpa only [_root_.one_apply_eq_self] using
          starOrbitGraph_core_mem A S₀.phi u (eps k) 1 (one_mem A)
      have hc' := congrArg (WithLp.sndL 2 ℂ H H) (G.starProjection_eq_self_iff.mpr hc)
      rw [HilbertPair.pair_eq_inl_add_inr] at hc'
      simp only [map_add, map_smul, HilbertPair.snd_inl, HilbertPair.snd_inr, zero_add] at hc'
      change starGraphBlock A S₀.phi u (eps k) true false S₀.phi +
        (eps k : ℂ) • starGraphBlock A S₀.phi u (eps k) true true u = (eps k : ℂ) • u at hc'
      have hsub : starGraphBlock A S₀.phi u (eps k) true false S₀.phi =
          (eps k : ℂ) • (u - starGraphBlock A S₀.phi u (eps k) true true u) := by
        rw [smul_sub]
        exact eq_sub_iff_add_eq.mpr hc'
      change ((eps k : ℝ) : ℂ)⁻¹ • starGraphBlock A S₀.phi u (eps k) true false S₀.phi = _
      rw [hsub, smul_smul, inv_mul_cancel₀ (heps_ne k), one_smul]
    have hb_star_psi : ∀ k,
        (star (b k)) S₀.psi = starGraphBlock A S₀.phi u (eps k) false false (-v) := by
      intro k
      let G := starOrbitGraph A S₀.phi u (eps k)
      let : G.HasOrthogonalProjection := starOrbitGraph_hasProjection A S₀.phi u (eps k)
      have ho : HilbertPair.pair (-(eps k : ℂ) • (-v)) S₀.psi ∈ Gᗮ := by
        simpa only [_root_.one_apply_eq_self] using
          starOrbitGraph_orth_mem A S₀.phi S₀.psi u v horthA (eps k) 1 (one_mem A)
      have ho' := congrArg (WithLp.fstL 2 ℂ H H) (G.starProjection_apply_eq_zero_iff.mpr ho)
      rw [HilbertPair.pair_eq_inl_add_inr, map_add, map_smul, map_add, map_smul, map_zero,
        neg_smul] at ho'
      change -((eps k : ℂ) • starGraphBlock A S₀.phi u (eps k) false false (-v)) +
        starGraphBlock A S₀.phi u (eps k) false true S₀.psi = 0 at ho'
      have hft : starGraphBlock A S₀.phi u (eps k) false true S₀.psi =
          (eps k : ℂ) • starGraphBlock A S₀.phi u (eps k) false false (-v) :=
        (eq_of_neg_add_eq_zero ho').symm
      have hst : star (b k) =
          ((eps k : ℝ) : ℂ)⁻¹ • starGraphBlock A S₀.phi u (eps k) false true := by
        dsimp [b]
        rw [star_smul, starGraphBlock_star]
        simp only [map_inv₀, Complex.star_def, Complex.conj_ofReal]
      rw [hst]
      change ((eps k : ℝ) : ℂ)⁻¹ • starGraphBlock A S₀.phi u (eps k) false true S₀.psi = _
      rw [hft, smul_smul, inv_mul_cancel₀ (heps_ne k), one_smul]
    have h1 : Tendsto (fun k => starGraphBlock A S₀.phi u (eps k) true true u) atTop (𝓝 0) := by
      convert ((WithLp.sndL 2 ℂ H H).continuous.tendsto _).comp
        (starOrbitGraph_projection_inr_tendsto A S₀.phi S₀.psi u v hcyc_psi horthA eps heps u)
        using 1 <;> simp [starGraphBlock, Function.comp_def]
    have h2 : Tendsto (fun k => starGraphBlock A S₀.phi u (eps k) false false (-v))
        atTop (𝓝 (-v)) :=
      ((WithLp.fstL 2 ℂ H H).continuous.tendsto _).comp
        (starOrbitGraph_projection_inl_tendsto A S₀.phi u hcyc_phi eps heps (-v))
    have ht1 : Tendsto (fun k => b k S₀.phi) atTop (𝓝 u) := by
      simpa only [hb_phi, sub_zero] using tendsto_const_nhds.sub h1
    have ht2 : Tendsto (fun k => -((star (b k)) S₀.psi)) atTop (𝓝 v) := by
      simpa only [hb_star_psi, neg_neg] using h2.neg
    have hpair : Tendsto (fun k => HilbertPair.pair (b k S₀.phi) (-((star (b k)) S₀.psi)))
        atTop (𝓝 (HilbertPair.pair u v)) :=
      ((WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.continuous.tendsto (u, v)).comp
        (ht1.prodMk_nhds ht2)
    have hcl : HilbertPair.pair u v ∈ closure {p : HilbertPair H |
        ∃ c : H →L[ℂ] H, c ∈ S₀.M.commutant ∧
          p = HilbertPair.pair (c S₀.phi) (-((star c) S₀.psi))} :=
      mem_closure_of_tendsto hpair (Eventually.of_forall fun k => ⟨b k, hb_mem k, rfl⟩)
    rw [Submodule.mem_orthogonal]
    intro p hp
    have h0 := (relative_graph_orth_iff_mem_commutant_closure S₀ u v).mpr hcl p hp
    change (inner ℂ (WithLp.fstL 2 ℂ H H p) u).re +
      (inner ℂ (WithLp.sndL 2 ℂ H H p) v).re = 0
    simpa only [Complex.add_re] using h0
  refine le_antisymm hle_sup ?_
  change S₀.graph ≤ Gsup
  have hcl_G : Gsup.topologicalClosure = Gsup :=
    (isClosed_closure : IsClosed (Gsup : Set (HilbertPair H))).submodule_topologicalClosure_eq
  have hcl_0 : S₀.graph.topologicalClosure = S₀.graph :=
    S₀.graph_isClosed.submodule_topologicalClosure_eq
  rw [← hcl_0, ← hcl_G, ← Submodule.orthogonal_orthogonal_eq_closure,
    ← Submodule.orthogonal_orthogonal_eq_closure]
  exact Submodule.orthogonal_le horth_le

private theorem real_proj_dist_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (G : Submodule ℝ E) [G.HasOrthogonalProjection]
    (x y : E) (hy : y ∈ G) : ‖G.starProjection x - x‖ ≤ ‖x - y‖ := by
  rw [norm_sub_rev, Submodule.starProjection_minimal]
  exact ciInf_le (show BddBelow (range (fun v : G => ‖x - (v : E)‖)) from
    ⟨0, Set.forall_mem_range.mpr (fun _ => norm_nonneg _)⟩) (⟨y, hy⟩ : G)

theorem graphProjection_tendsto_of_increasing_algebras
    (S : ℕ → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hmono : Monotone (fun n => (S n).M))
    (hle : ∀ n, (S n).M ≤ S₀.M)
    (hcomm : ∀ b : H →L[ℂ] H, (∀ n, b ∈ (S n).M.commutant) → b ∈ S₀.M.commutant)
    (hphi : ∀ n, (S n).phi = S₀.phi)
    (hpsi : ∀ n, (S n).psi = S₀.psi)
    (p : HilbertPair H) :
    Tendsto (fun n => graphProjection (S n) p) atTop (𝓝 (graphProjection S₀ p)) := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let : S₀.graph.HasOrthogonalProjection := S₀.graph_hasProjection
  let x : HilbertPair H := graphProjection S₀ p
  let y : HilbertPair H := p - x
  have hx : x ∈ S₀.graph := Submodule.starProjection_apply_mem S₀.graph p
  have hy : y ∈ S₀.graphᗮ := Submodule.sub_starProjection_mem_orthogonal p
  have hGmono : Monotone (fun n => (S n).graph) := fun m n hmn =>
    graph_le_of_le_same_vectors (S m) (S n) (hmono hmn)
      ((hphi m).trans (hphi n).symm) ((hpsi m).trans (hpsi n).symm)
  have hGle : ∀ n, (S n).graph ≤ S₀.graph := fun n =>
    graph_le_of_le_same_vectors (S n) S₀ (hle n) (hphi n) (hpsi n)
  have hGeq : (⨆ n : ℕ, (S n).graph).topologicalClosure = S₀.graph :=
    graph_iSup_closure_eq S S₀ hmono hle hcomm hphi hpsi
  have hpy : ∀ n, graphProjection (S n) y = 0 := fun n => by
    let : (S n).graph.HasOrthogonalProjection := (S n).graph_hasProjection
    exact (S n).graph.starProjection_apply_eq_zero_iff.mpr
      (Submodule.orthogonal_le (hGle n) hy)
  have htx : Tendsto (fun n => graphProjection (S n) x) atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hxcl : x ∈ closure ((⨆ n : ℕ, (S n).graph : Submodule ℝ (HilbertPair H)) :
        Set (HilbertPair H)) := by
      rwa [← hGeq] at hx
    obtain ⟨z, hz, hxz⟩ := Metric.mem_closure_iff.mp hxcl ε hε
    have hdir : Directed (· ≤ ·) (fun n => (S n).graph) := hGmono.directed_le
    rw [Submodule.coe_iSup_of_directed _ hdir] at hz
    obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hz
    refine ⟨N, fun n hn => ?_⟩
    let : (S n).graph.HasOrthogonalProjection := (S n).graph_hasProjection
    rw [dist_eq_norm] at hxz ⊢
    exact (real_proj_dist_le (S n).graph x z (hGmono hn hN)).trans_lt hxz
  have hcongr : (fun n => graphProjection (S n) p) = fun n => graphProjection (S n) x := by
    funext n
    have hp : p = x + y := by dsimp [y]; abel
    conv_lhs => rw [hp]
    rw [map_add, hpy n, add_zero]
  rw [hcongr]
  exact htx

private def incRealToComplexCM : C(UnitInterval, ℝ) →ₐ[ℝ] C(UnitInterval, ℂ) where
  toFun f := ⟨fun r => (f r : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  map_one' := by ext r; simp
  map_mul' f g := by ext r; simp
  map_zero' := by ext r; simp
  map_add' f g := by ext r; simp
  commutes' r := by ext t; simp

private theorem norm_incRealToComplexCM_le (f : C(UnitInterval, ℝ)) :
    ‖incRealToComplexCM f‖ ≤ ‖f‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun r => ?_
  change ‖((f r : ℝ) : ℂ)‖ ≤ ‖f‖
  rw [Complex.norm_real]
  exact ContinuousMap.norm_coe_le_norm f r

private theorem relative_A_tendsto_of_increasing_algebras
    (S : ℕ → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hmono : Monotone (fun n => (S n).M))
    (hle : ∀ n, (S n).M ≤ S₀.M)
    (hcomm : ∀ b : H →L[ℂ] H, (∀ n, b ∈ (S n).M.commutant) → b ∈ S₀.M.commutant)
    (hphi : ∀ n, (S n).phi = S₀.phi)
    (hpsi : ∀ n, (S n).psi = S₀.psi)
    (x : H) :
    Tendsto (fun n => (S n).A x) atTop (𝓝 (S₀.A x)) :=
  ((WithLp.fstL 2 ℝ H H).continuous.tendsto _).comp
    (graphProjection_tendsto_of_increasing_algebras S S₀ hmono hle hcomm hphi hpsi
      (HilbertPair.pair x 0))

private theorem relative_intervalCalculus_real_tendsto_of_increasing_algebras
    (S : ℕ → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hmono : Monotone (fun n => (S n).M))
    (hle : ∀ n, (S n).M ≤ S₀.M)
    (hcomm : ∀ b : H →L[ℂ] H, (∀ n, b ∈ (S n).M.commutant) → b ∈ S₀.M.commutant)
    (hphi : ∀ n, (S n).phi = S₀.phi)
    (hpsi : ∀ n, (S n).psi = S₀.psi)
    (g : C(UnitInterval, ℝ)) :
    ∀ x : H, Tendsto (fun n => (S n).intervalCalculus (incRealToComplexCM g) x)
      atTop (𝓝 (S₀.intervalCalculus (incRealToComplexCM g) x)) := by
  induction g using ContinuousMap.induction_on_of_compact with
  | const c =>
    intro x
    have hconst : incRealToComplexCM (ContinuousMap.const _ c) =
        (c : ℂ) • (1 : C(UnitInterval, ℂ)) := by
      ext r; simp [incRealToComplexCM]
    simp only [hconst, map_smul, map_one, _root_.smul_apply, _root_.one_apply_eq_self]
    exact tendsto_const_nhds
  | id =>
    intro x
    have hid : incRealToComplexCM ⟨fun r : UnitInterval => r.val, by fun_prop⟩ =
        intervalCoordinate := rfl
    change Tendsto
      (fun n => (S n).intervalCalculus
        (incRealToComplexCM ⟨fun r : UnitInterval => r.val, by fun_prop⟩) x)
      atTop (𝓝 (S₀.intervalCalculus
        (incRealToComplexCM ⟨fun r : UnitInterval => r.val, by fun_prop⟩) x))
    simp only [hid, RelativeCyclicSeparatingData.intervalCalculus_coordinate]
    exact relative_A_tendsto_of_increasing_algebras S S₀ hmono hle hcomm hphi hpsi x
  | star_id =>
    intro x
    simp only [star_trivial]
    have hid : incRealToComplexCM ⟨fun r : UnitInterval => r.val, by fun_prop⟩ =
        intervalCoordinate := rfl
    change Tendsto
      (fun n => (S n).intervalCalculus
        (incRealToComplexCM ⟨fun r : UnitInterval => r.val, by fun_prop⟩) x)
      atTop (𝓝 (S₀.intervalCalculus
        (incRealToComplexCM ⟨fun r : UnitInterval => r.val, by fun_prop⟩) x))
    simp only [hid, RelativeCyclicSeparatingData.intervalCalculus_coordinate]
    exact relative_A_tendsto_of_increasing_algebras S S₀ hmono hle hcomm hphi hpsi x
  | add f₁ f₂ h₁ h₂ =>
    intro x
    simp only [map_add, _root_.add_apply]
    exact (h₁ x).add (h₂ x)
  | mul f₁ f₂ h₁ h₂ =>
    intro x
    let F₁ : C(UnitInterval, ℂ) := incRealToComplexCM f₁
    let F₂ : C(UnitInterval, ℂ) := incRealToComplexCM f₂
    have ht1 : Tendsto (fun n => (S n).intervalCalculus F₁ (S₀.intervalCalculus F₂ x) -
        S₀.intervalCalculus F₁ (S₀.intervalCalculus F₂ x)) atTop (𝓝 0) := by
      have hsub := (h₁ (S₀.intervalCalculus F₂ x)).sub
        (tendsto_const_nhds (x := S₀.intervalCalculus F₁ (S₀.intervalCalculus F₂ x)))
      simpa only [F₁, sub_self] using hsub
    have h2_norm : Tendsto
        (fun n => ‖(S n).intervalCalculus F₂ x - S₀.intervalCalculus F₂ x‖) atTop (𝓝 0) := by
      have hsub := ((h₂ x).sub (tendsto_const_nhds (x := S₀.intervalCalculus F₂ x))).norm
      simpa only [F₂, sub_self, norm_zero] using hsub
    have ht2 : Tendsto (fun n => (S n).intervalCalculus F₁
        ((S n).intervalCalculus F₂ x - S₀.intervalCalculus F₂ x)) atTop (𝓝 0) := by
      refine squeeze_zero_norm
        (a := fun n => ‖F₁‖ * ‖(S n).intervalCalculus F₂ x - S₀.intervalCalculus F₂ x‖)
        (fun n => ?_) ?_
      · exact ((S n).intervalCalculus F₁).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_right ((S n).intervalCalculus_norm_le F₁) (norm_nonneg _))
      · simpa only [mul_zero] using (tendsto_const_nhds (x := ‖F₁‖)).mul h2_norm
    have hsub : Tendsto (fun n => (S n).intervalCalculus (incRealToComplexCM (f₁ * f₂)) x -
        S₀.intervalCalculus (incRealToComplexCM (f₁ * f₂)) x) atTop (𝓝 0) := by
      have heq : (fun n => (S n).intervalCalculus (incRealToComplexCM (f₁ * f₂)) x -
          S₀.intervalCalculus (incRealToComplexCM (f₁ * f₂)) x) =
          fun n => (S n).intervalCalculus F₁
            ((S n).intervalCalculus F₂ x - S₀.intervalCalculus F₂ x) +
            ((S n).intervalCalculus F₁ (S₀.intervalCalculus F₂ x) -
              S₀.intervalCalculus F₁ (S₀.intervalCalculus F₂ x)) := by
        funext n
        simp only [map_mul, F₁, F₂, _root_.mul_apply_eq_comp, map_sub]
        abel
      rw [heq]
      simpa only [add_zero] using ht2.add ht1
    have hfinal := hsub.add
      (tendsto_const_nhds (x := S₀.intervalCalculus (incRealToComplexCM (f₁ * f₂)) x))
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
    filter_upwards [hev] with n hn
    rw [dist_eq_norm] at hn ⊢
    have hsplit : (S n).intervalCalculus (incRealToComplexCM f) x -
        S₀.intervalCalculus (incRealToComplexCM f) x =
        (S n).intervalCalculus (incRealToComplexCM (f - g)) x +
          ((S n).intervalCalculus (incRealToComplexCM g) x -
            S₀.intervalCalculus (incRealToComplexCM g) x) -
          S₀.intervalCalculus (incRealToComplexCM (f - g)) x := by
      simp only [map_sub, _root_.sub_apply]
      abel
    have hb1 : ‖(S n).intervalCalculus (incRealToComplexCM (f - g)) x‖ ≤ ‖f - g‖ * ‖x‖ :=
      ((S n).intervalCalculus _).le_opNorm x |>.trans
        (mul_le_mul_of_nonneg_right
          (((S n).intervalCalculus_norm_le _).trans (norm_incRealToComplexCM_le (f - g)))
          (norm_nonneg x))
    have hb2 : ‖S₀.intervalCalculus (incRealToComplexCM (f - g)) x‖ ≤ ‖f - g‖ * ‖x‖ :=
      (S₀.intervalCalculus _).le_opNorm x |>.trans
        (mul_le_mul_of_nonneg_right
          ((S₀.intervalCalculus_norm_le _).trans (norm_incRealToComplexCM_le (f - g)))
          (norm_nonneg x))
    rw [hsplit]
    have htri : ‖(S n).intervalCalculus (incRealToComplexCM (f - g)) x +
        ((S n).intervalCalculus (incRealToComplexCM g) x -
          S₀.intervalCalculus (incRealToComplexCM g) x) -
        S₀.intervalCalculus (incRealToComplexCM (f - g)) x‖ ≤
        ‖(S n).intervalCalculus (incRealToComplexCM (f - g)) x‖ +
          ‖(S n).intervalCalculus (incRealToComplexCM g) x -
            S₀.intervalCalculus (incRealToComplexCM g) x‖ +
          ‖S₀.intervalCalculus (incRealToComplexCM (f - g)) x‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith

private theorem relative_intervalCalculus_tendsto_of_increasing_algebras
    (S : ℕ → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hmono : Monotone (fun n => (S n).M))
    (hle : ∀ n, (S n).M ≤ S₀.M)
    (hcomm : ∀ b : H →L[ℂ] H, (∀ n, b ∈ (S n).M.commutant) → b ∈ S₀.M.commutant)
    (hphi : ∀ n, (S n).phi = S₀.phi)
    (hpsi : ∀ n, (S n).psi = S₀.psi)
    (g : C(UnitInterval, ℂ)) (x : H) :
    Tendsto (fun n => (S n).intervalCalculus g x) atTop (𝓝 (S₀.intervalCalculus g x)) := by
  let gre : C(UnitInterval, ℝ) := ⟨fun r => (g r).re, Complex.continuous_re.comp g.continuous⟩
  let gim : C(UnitInterval, ℝ) := ⟨fun r => (g r).im, Complex.continuous_im.comp g.continuous⟩
  have hsplit : g = incRealToComplexCM gre + Complex.I • incRealToComplexCM gim := by
    ext r
    change g r = ((g r).re : ℂ) + Complex.I * ((g r).im : ℂ)
    rw [mul_comm, Complex.re_add_im]
  rw [hsplit]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply]
  exact (relative_intervalCalculus_real_tendsto_of_increasing_algebras
      S S₀ hmono hle hcomm hphi hpsi gre x).add
    ((relative_intervalCalculus_real_tendsto_of_increasing_algebras
      S S₀ hmono hle hcomm hphi hpsi gim x).const_smul Complex.I)

private theorem relative_modular_calculus_strong_tendsto_of_increasing_algebras
    (S : ℕ → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hmono : Monotone (fun n => (S n).M))
    (hle : ∀ n, (S n).M ≤ S₀.M)
    (hcomm : ∀ b : H →L[ℂ] H, (∀ n, b ∈ (S n).M.commutant) → b ∈ S₀.M.commutant)
    (hphi : ∀ n, (S n).phi = S₀.phi)
    (hpsi : ∀ n, (S n).psi = S₀.psi)
    (F : BoundedContinuousFunction ℝ ℂ) (x : H) :
    Tendsto (fun n => (S n).D.calculus F x) atTop (𝓝 (S₀.D.calculus F x)) := by
  have hK_tendsto : ∀ y : H, Tendsto (fun n => (S n).K y) atTop (𝓝 (S₀.K y)) := fun y => by
    have h := relative_intervalCalculus_tendsto_of_increasing_algebras
      S S₀ hmono hle hcomm hphi hpsi intervalWeight y
    simpa only [RelativeCyclicSeparatingData.intervalCalculus_weight] using h
  have hdense : ∀ y : H, Tendsto (fun n => (S n).D.calculus F (S₀.K y))
      atTop (𝓝 (S₀.D.calculus F (S₀.K y))) := by
    intro y
    have ht1 : Tendsto (fun n => (S n).D.calculus F (S₀.K y - (S n).K y)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => (S n).D.norm_calculus_apply_le F _) ?_
      have hsub : Tendsto (fun n => ‖S₀.K y - (S n).K y‖) atTop (𝓝 0) := by
        have ht := ((tendsto_const_nhds (x := S₀.K y)).sub (hK_tendsto y)).norm
        simpa only [sub_self, norm_zero] using ht
      simpa only [mul_zero] using (tendsto_const_nhds (x := ‖F‖)).mul hsub
    have ht2 : Tendsto (fun n => (S n).intervalCalculus (weightedPullback F) y -
        S₀.intervalCalculus (weightedPullback F) y) atTop (𝓝 0) := by
      have ht := (relative_intervalCalculus_tendsto_of_increasing_algebras
          S S₀ hmono hle hcomm hphi hpsi (weightedPullback F) y).sub
        (tendsto_const_nhds (x := S₀.intervalCalculus (weightedPullback F) y))
      simpa only [sub_self] using ht
    have hdiff : Tendsto (fun n => (S n).D.calculus F (S₀.K y) - S₀.D.calculus F (S₀.K y))
        atTop (𝓝 0) := by
      have heq : (fun n => (S n).D.calculus F (S₀.K y) - S₀.D.calculus F (S₀.K y)) =
          fun n => (S n).D.calculus F (S₀.K y - (S n).K y) +
            ((S n).intervalCalculus (weightedPullback F) y -
              S₀.intervalCalculus (weightedPullback F) y) := by
        funext n
        rw [map_sub]
        have hw_n : (S n).D.calculus F ((S n).K y) =
            (S n).intervalCalculus (weightedPullback F) y :=
          (S n).logCalculus_weighted F y
        have hw_0 : S₀.D.calculus F (S₀.K y) = S₀.intervalCalculus (weightedPullback F) y :=
          S₀.logCalculus_weighted F y
        rw [← hw_n, ← hw_0]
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
  filter_upwards [hev] with n hn
  rw [dist_eq_norm] at hn ⊢
  have hsplit : (S n).D.calculus F x - S₀.D.calculus F x =
      (S n).D.calculus F (x - S₀.K y) +
        ((S n).D.calculus F (S₀.K y) - S₀.D.calculus F (S₀.K y)) -
        S₀.D.calculus F (x - S₀.K y) := by
    simp only [map_sub]
    abel
  rw [hsplit]
  have htri : ‖(S n).D.calculus F (x - S₀.K y) +
      ((S n).D.calculus F (S₀.K y) - S₀.D.calculus F (S₀.K y)) -
      S₀.D.calculus F (x - S₀.K y)‖ ≤
      ‖(S n).D.calculus F (x - S₀.K y)‖ +
        ‖(S n).D.calculus F (S₀.K y) - S₀.D.calculus F (S₀.K y)‖ +
        ‖S₀.D.calculus F (x - S₀.K y)‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hb1 := (S n).D.norm_calculus_apply_le F (x - S₀.K y)
  have hb2 := S₀.D.norm_calculus_apply_le F (x - S₀.K y)
  linarith

theorem arakiApprox_tendsto_of_increasing_algebras
    (S : ℕ → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hmono : Monotone (fun n => (S n).M))
    (hle : ∀ n, (S n).M ≤ S₀.M)
    (hcomm : ∀ b : H →L[ℂ] H, (∀ n, b ∈ (S n).M.commutant) → b ∈ S₀.M.commutant)
    (hphi : ∀ n, (S n).phi = S₀.phi)
    (hpsi : ∀ n, (S n).psi = S₀.psi)
    (M : ℕ) :
    Tendsto (fun n => arakiApprox (S n) M) atTop (𝓝 (arakiApprox S₀ M)) := by
  have hcalc := relative_modular_calculus_strong_tendsto_of_increasing_algebras
    S S₀ hmono hle hcomm hphi hpsi (arakiCutoff M) S₀.psi
  have hinner : Tendsto (fun n => inner ℂ (S n).psi ((S n).D.calculus (arakiCutoff M) (S n).psi))
      atTop (𝓝 (inner ℂ S₀.psi (S₀.D.calculus (arakiCutoff M) S₀.psi))) := by
    have hcongr : (fun n => inner ℂ (S n).psi ((S n).D.calculus (arakiCutoff M) (S n).psi)) =
        fun n => inner ℂ S₀.psi ((S n).D.calculus (arakiCutoff M) S₀.psi) := by
      funext n
      rw [hpsi n]
    rw [hcongr]
    exact tendsto_const_nhds.inner hcalc
  exact (Complex.continuous_re.tendsto _).comp hinner

theorem arakiRelativeEntropy_tendsto_of_increasing_algebras
    (S : ℕ → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hmono : Monotone (fun n => (S n).M))
    (hle : ∀ n, (S n).M ≤ S₀.M)
    (hcomm : ∀ b : H →L[ℂ] H, (∀ n, b ∈ (S n).M.commutant) → b ∈ S₀.M.commutant)
    (hphi : ∀ n, (S n).phi = S₀.phi)
    (hpsi : ∀ n, (S n).psi = S₀.psi) :
    Monotone (fun n => arakiRelativeEntropy (S n)) ∧
    (∀ n, arakiRelativeEntropy (S n) ≤ arakiRelativeEntropy S₀) ∧
    Tendsto (fun n => arakiRelativeEntropy (S n)) atTop (𝓝 (arakiRelativeEntropy S₀)) ∧
    (⨆ n : ℕ, arakiRelativeEntropy (S n)) = arakiRelativeEntropy S₀ := by
  have hmon : Monotone (fun n => arakiRelativeEntropy (S n)) := fun m n hmn =>
    arakiRelativeEntropy_mono_of_le (S m) (S n) (hmono hmn)
      ((hphi m).trans (hphi n).symm) ((hpsi m).trans (hpsi n).symm)
  have hle_val : ∀ n, arakiRelativeEntropy (S n) ≤ arakiRelativeEntropy S₀ := fun n =>
    arakiRelativeEntropy_mono_of_le (S n) S₀ (hle n) (hphi n) (hpsi n)
  have hlsc :
      arakiRelativeEntropy S₀ ≤ Filter.liminf (fun n => arakiRelativeEntropy (S n)) atTop := by
    unfold arakiRelativeEntropy
    refine iSup_le fun M => ?_
    have hM_tendsto : Tendsto (fun n => ENNReal.ofReal (arakiApprox (S n) M)) atTop
        (𝓝 (ENNReal.ofReal (arakiApprox S₀ M))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        (arakiApprox_tendsto_of_increasing_algebras S S₀ hmono hle hcomm hphi hpsi M)
    refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
    have hev : ∀ᶠ n in atTop, a ≤ ⨆ K : ℕ, ENNReal.ofReal (arakiApprox (S n) K) := by
      filter_upwards [(tendsto_order.mp hM_tendsto).1 a ha] with n hn
      exact hn.le.trans (le_iSup (fun K : ℕ => ENNReal.ofReal (arakiApprox (S n) K)) M)
    exact Filter.le_liminf_of_le (by isBoundedDefault) hev
  have ht_sup : Tendsto (fun n => arakiRelativeEntropy (S n)) atTop
      (𝓝 (⨆ n : ℕ, arakiRelativeEntropy (S n))) :=
    tendsto_atTop_iSup hmon
  have hlim_eq : Filter.liminf (fun n => arakiRelativeEntropy (S n)) atTop =
      ⨆ n : ℕ, arakiRelativeEntropy (S n) :=
    ht_sup.liminf_eq
  have hsup_eq : (⨆ n : ℕ, arakiRelativeEntropy (S n)) = arakiRelativeEntropy S₀ :=
    le_antisymm (iSup_le hle_val) (hlim_eq ▸ hlsc)
  exact ⟨hmon, hle_val, hsup_eq ▸ ht_sup, hsup_eq⟩

end IncreasingAlgebraConvergence

section BoundedRegionReehSchlieder

def regionVN (m : ℝ) (hm : 0 < m) (O : Set MinkowskiSpace) :
    VonNeumannAlgebra (ScalarFockSpace m hm) :=
  bicommutantVN (regionAlgebra m hm O)

theorem regionVN_le_commutant_of_subset_causalComplement (m : ℝ) (hm : 0 < m)
    {O V : Set MinkowskiSpace} (hVO : V ⊆ causalComplement O) :
    regionVN m hm V ≤ (regionVN m hm O).commutant := by
  intro a ha
  change a ∈ ((bicommutantVN (regionAlgebra m hm O)).commutant : Set _)
  rw [bicommutantVN_commutant]
  intro c hc
  have hsub : c ∈ Set.centralizer (regionAlgebra m hm V : Set _) := by
    intro b hb
    have hloc := FreeScalarVacuumAlgebraNet.locality m hm O V hVO ⟨c, hc⟩ ⟨b, hb⟩
    have heq := congrArg (fun X : globalAlgebra m hm =>
      (X : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) hloc.eq
    simpa [embed_coe] using heq.symm
  exact ha c hsub

theorem regionVN_vacuum_cyclic (m : ℝ) (hm : 0 < m)
    {O : Set MinkowskiSpace} (hO : IsOpen O) (hOne : O.Nonempty) :
    Dense {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ regionVN m hm O ∧ a (vacuum (OneParticleSpace m hm)) = h} := by
  have hd := PhysProof.FreeScalarJointAnalyticity.local_reeh_schlieder m hm hO hOne
  refine hd.mono ?_
  rintro _ ⟨A, rfl⟩
  exact ⟨A.val, le_bicommutantVN _ A.property, rfl⟩

theorem regionVN_vacuum_separating_of_open_causalComplement (m : ℝ) (hm : 0 < m)
    {O V : Set MinkowskiSpace} (hV : IsOpen V) (hVne : V.Nonempty)
    (hVO : V ⊆ causalComplement O) :
    ∀ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ regionVN m hm O → a (vacuum (OneParticleSpace m hm)) = 0 → a = 0 := by
  intro a ha h0
  have hd := PhysProof.FreeScalarJointAnalyticity.local_reeh_schlieder m hm hV hVne
  have hcomm_V : ∀ b ∈ regionAlgebra m hm V, b * a = a * b := by
    intro b hb
    have hbc : b ∈ Set.centralizer (regionAlgebra m hm O : Set _) := by
      intro c hc
      have hloc := FreeScalarVacuumAlgebraNet.locality m hm O V hVO ⟨c, hc⟩ ⟨b, hb⟩
      have heq := congrArg (fun X : globalAlgebra m hm =>
        (X : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) hloc.eq
      simpa [embed_coe] using heq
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
    rw [hcomm_V B.val B.property]
    rfl
  rw [hmul]
  change (B : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (a (vacuum (OneParticleSpace m hm))) = 0
  rw [h0, map_zero]

theorem regionVN_vacuum_separating_of_bounded (m : ℝ) (hm : 0 < m)
    {O : Set MinkowskiSpace} (hObdd : Bornology.IsBounded O) :
    ∀ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ regionVN m hm O → a (vacuum (OneParticleSpace m hm)) = 0 → a = 0 := by
  obtain ⟨R₀, hR₀⟩ := hObdd.subset_closedBall (0 : MinkowskiSpace)
  let R : ℝ := max R₀ 0 + 1
  have hR : 0 < R := by dsimp [R]; linarith [le_max_right R₀ 0]
  have hO_lt : ∀ x ∈ O, ‖x‖ < R := fun x hx => by
    have hx' : ‖x‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hR₀ hx
    dsimp [R]
    linarith [le_max_left R₀ 0]
  let c : MinkowskiSpace := ![0, 4 * R, 0, 0]
  have hsub : Metric.ball c R ⊆ causalComplement O := by
    intro y hy x hx
    have hx_lt := hO_lt x hx
    have hx0 : |x 0| < R := (by simpa using norm_le_pi_norm x 0 : |x 0| ≤ ‖x‖).trans_lt hx_lt
    have hx1 : |x 1| < R := (by simpa using norm_le_pi_norm x 1 : |x 1| ≤ ‖x‖).trans_lt hx_lt
    have hy_lt : ‖y - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hy0 : |y 0| < R := by
      have := (norm_le_pi_norm (y - c) 0).trans_lt hy_lt
      simpa [c] using this
    have hy1 : |y 1 - 4 * R| < R := by
      have := (norm_le_pi_norm (y - c) 1).trans_lt hy_lt
      simpa [c] using this
    have ht_lt : |y 0 - x 0| < 2 * R := by
      calc |y 0 - x 0| = |y 0 + (-x 0)| := by ring_nf
        _ ≤ |y 0| + |x 0| := by simpa [abs_neg] using abs_add_le (y 0) (-x 0)
        _ < R + R := add_lt_add hy0 hx0
        _ = 2 * R := by ring
    have ht_sq : (y 0 - x 0) ^ 2 < (2 * R) ^ 2 := by
      rw [← sq_abs (y 0 - x 0)]
      exact sq_lt_sq' (by linarith [abs_nonneg (y 0 - x 0)]) ht_lt
    have hs_gt : 2 * R < y 1 - x 1 := by
      have h1 := (abs_lt.mp hy1).1
      have h2 := (abs_lt.mp hx1).2
      linarith
    have hs_sq : (2 * R) ^ 2 < (y 1 - x 1) ^ 2 := by nlinarith
    change 0 < lorentzInner (y - x) (y - x)
    rw [lorentzInner_self_eq]
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg (y 2 - x 2), sq_nonneg (y 3 - x 3)]
  exact regionVN_vacuum_separating_of_open_causalComplement m hm
    Metric.isOpen_ball ⟨c, Metric.mem_ball_self hR⟩ hsub

def boundedRegionVacuumData (m : ℝ) (hm : 0 < m)
    (O : Set MinkowskiSpace) (hO : IsOpen O) (hOne : O.Nonempty)
    (hObdd : Bornology.IsBounded O) :
    CyclicSeparatingData (ScalarFockSpace m hm) where
  M := regionVN m hm O
  xi := vacuum (OneParticleSpace m hm)
  norm_xi := vacuum_norm (OneParticleSpace m hm)
  cyclic := regionVN_vacuum_cyclic m hm hO hOne
  separating := regionVN_vacuum_separating_of_bounded m hm hObdd

def boundedRegionStandardModularData (m : ℝ) (hm : 0 < m)
    (O : Set MinkowskiSpace) (hO : IsOpen O) (hOne : O.Nonempty)
    (hObdd : Bornology.IsBounded O) :
    StandardModularData (ScalarFockSpace m hm) :=
  (boundedRegionVacuumData m hm O hO hOne hObdd).toStandardModularData

end BoundedRegionReehSchlieder

section WedgeExhaustion

private theorem commute_generator_of_wedge_exhaustion (m : ℝ) (hm : 0 < m)
    (O : ℕ → Set MinkowskiSpace) (hO_open : ∀ n, IsOpen (O n))
    (hO_mono : Monotone O) (hO_union : (⋃ n, O n) = rightRindlerWedge)
    (T : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (hT : ∀ n, ∀ a ∈ regionAlgebra m hm (O n), a * T = T * a)
    (f : SchwartzSpace4)
    (hf : Function.support (f : PauliJordan.Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge)
    (t : ℝ) :
    FreeScalarCompactSmearingApproximation.generator m hm f t * T =
      T * FreeScalarCompactSmearingApproximation.generator m hm f t := by
  have hcl_W : closure (WithLp.ofLp ⁻¹' rightRindlerWedge : Set PauliJordan.Position) ⊆
      {x : PauliJordan.Position | |x 0| ≤ x 1} := by
    refine closure_minimal ?_
      (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ 0))
        (PiLp.continuous_apply 2 _ 1))
    intro x hx
    exact le_of_lt (show |(WithLp.ofLp x) 0| < (WithLp.ofLp x) 1 from hx)
  have hgen_cutoff_comm : ∀ k : ℕ,
      FreeScalarCompactSmearingApproximation.generator m hm
        (SchwartzCutoffApproximation.cutoff k f) t * T =
      T * FreeScalarCompactSmearingApproximation.generator m hm
        (SchwartzCutoffApproximation.cutoff k f) t := by
    intro k
    let fk : SchwartzSpace4 := SchwartzCutoffApproximation.cutoff k f
    have hfk_supp : Function.support (fk : PauliJordan.Position → ℝ) ⊆
        WithLp.ofLp ⁻¹' rightRindlerWedge :=
      (SchwartzCutoffApproximation.cutoff_support_region k f hf).trans Set.inter_subset_left
    have hfk_tsupp : tsupport (fk : PauliJordan.Position → ℝ) ⊆
        {x : PauliJordan.Position | |x 0| ≤ x 1} :=
      (closure_mono hfk_supp).trans hcl_W
    have hfk_cpt : IsCompact (tsupport (fk : PauliJordan.Position → ℝ)) :=
      SchwartzCutoffApproximation.cutoff_compact k f
    let shift : ℕ → MinkowskiSpace := fun j => ![0, 1 / ((j : ℝ) + 1), 0, 0]
    let gkj : ℕ → SchwartzSpace4 := fun j => poincareActTestFn (shift j, (1 : SL2C)) fk
    have hgkj_comm : ∀ j : ℕ,
        FreeScalarCompactSmearingApproximation.generator m hm (gkj j) t * T =
        T * FreeScalarCompactSmearingApproximation.generator m hm (gkj j) t := by
      intro j
      have hδ_pos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      let tr : PauliJordan.Position ≃ₜ PauliJordan.Position :=
        Homeomorph.addRight (WithLp.toLp 2 (shift j))
      have htsupp_eq : tsupport (gkj j : PauliJordan.Position → ℝ) =
          tr '' tsupport (fk : PauliJordan.Position → ℝ) := by
        have hsupp_eq : Function.support (gkj j : PauliJordan.Position → ℝ) =
            tr '' Function.support (fk : PauliJordan.Position → ℝ) := by
          ext x
          constructor
          · intro hx
            refine ⟨x - WithLp.toLp 2 (shift j), ?_, sub_add_cancel x _⟩
            rw [Function.mem_support] at hx ⊢
            change poincareActTestFn (shift j, (1 : SL2C)) fk x ≠ 0 at hx
            rwa [poincareActTestFn_translation_apply] at hx
          · rintro ⟨y, hy, rfl⟩
            rw [Function.mem_support] at hy ⊢
            change poincareActTestFn (shift j, (1 : SL2C)) fk (y + WithLp.toLp 2 (shift j)) ≠ 0
            rw [poincareActTestFn_translation_apply]
            have hsub : (WithLp.equiv 2 (Fin 4 → ℝ)).symm
                ((WithLp.equiv 2 (Fin 4 → ℝ)) (y + WithLp.toLp 2 (shift j)) - shift j) = y := by
              ext i
              simp
            rw [hsub]
            exact hy
        rw [tsupport, hsupp_eq, ← tr.image_closure]
        rfl
      have hcpt_j : IsCompact (tsupport (gkj j : PauliJordan.Position → ℝ)) := by
        rw [htsupp_eq]
        exact hfk_cpt.image tr.continuous
      have hsub_union : tsupport (gkj j : PauliJordan.Position → ℝ) ⊆
          ⋃ n : ℕ, (WithLp.ofLp ⁻¹' (O n) : Set PauliJordan.Position) := by
        rw [← Set.preimage_iUnion, hO_union, htsupp_eq]
        rintro _ ⟨y, hy, rfl⟩
        have hy_le : |y 0| ≤ y 1 := hfk_tsupp hy
        change |(y + WithLp.toLp 2 (shift j)) 0| < (y + WithLp.toLp 2 (shift j)) 1
        have h0 : (y + WithLp.toLp 2 (shift j)) 0 = y 0 := by simp [shift]
        have h1 : (y + WithLp.toLp 2 (shift j)) 1 = y 1 + 1 / ((j : ℝ) + 1) := by simp [shift]
        rw [h0, h1]
        linarith
      obtain ⟨s, hs⟩ := hcpt_j.elim_finite_subcover
        (fun n => (WithLp.ofLp ⁻¹' (O n) : Set PauliJordan.Position))
        (fun n => (hO_open n).preimage (PiLp.continuous_ofLp 2 (fun _ : Fin 4 => ℝ)))
        hsub_union
      let N : ℕ := s.sup id
      have hsupp_N : Function.support (gkj j : PauliJordan.Position → ℝ) ⊆
          WithLp.ofLp ⁻¹' (O N) := by
        intro x hx
        have hx' := hs (subset_tsupport _ hx)
        simp only [Set.mem_iUnion] at hx'
        obtain ⟨n, hns, hxn⟩ := hx'
        exact hO_mono (Finset.le_sup (f := id) hns) hxn
      have hmem : FreeScalarCompactSmearingApproximation.generator m hm (gkj j) t ∈
          regionAlgebra m hm (O N) :=
        FreeScalarLocalAlgebras.generator_mem m hm (WithLp.ofLp ⁻¹' (O N)) (gkj j) hsupp_N t
      exact hT N _ hmem
    have hshift_tendsto : Tendsto shift atTop (𝓝 (0 : MinkowskiSpace)) := by
      refine tendsto_pi_nhds.mpr fun i => ?_
      fin_cases i
      · simp [shift]
      · simpa [shift] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      · simp [shift]
      · simp [shift]
    have hR_tendsto : Tendsto (fun j => massShellRestriction m hm (gkj j)) atTop
        (𝓝 (massShellRestriction m hm fk)) := by
      have hcongr : (fun j => massShellRestriction m hm (gkj j)) =
          fun j => oneParticleTranslation m hm (shift j) (massShellRestriction m hm fk) := by
        funext j
        exact (oneParticleTranslation_restriction m hm (shift j) fk).symm
      rw [hcongr]
      have hcont := (continuous_oneParticleTranslation m hm
        (massShellRestriction m hm fk)).continuousAt.tendsto.comp hshift_tendsto
      simpa only [Function.comp_def, oneParticleTranslation_zero,
        LinearIsometry.id_apply] using hcont
    apply ContinuousLinearMap.ext
    intro Ψ
    have hL : Tendsto (fun j =>
        FreeScalarCompactSmearingApproximation.generator m hm (gkj j) t (T Ψ)) atTop
        (𝓝 (FreeScalarCompactSmearingApproximation.generator m hm fk t (T Ψ))) :=
      (SegalSmearingStrongContinuity.continuous_smearing t (T Ψ)).continuousAt.tendsto.comp
        hR_tendsto
    have hR : Tendsto (fun j =>
        T (FreeScalarCompactSmearingApproximation.generator m hm (gkj j) t Ψ)) atTop
        (𝓝 (T (FreeScalarCompactSmearingApproximation.generator m hm fk t Ψ))) :=
      (T.continuous.tendsto _).comp
        ((SegalSmearingStrongContinuity.continuous_smearing t Ψ).continuousAt.tendsto.comp
          hR_tendsto)
    have hL' : Tendsto (fun j =>
        T (FreeScalarCompactSmearingApproximation.generator m hm (gkj j) t Ψ)) atTop
        (𝓝 (FreeScalarCompactSmearingApproximation.generator m hm fk t (T Ψ))) :=
      hL.congr fun j => congrArg (fun X : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm => X Ψ)
        (hgkj_comm j)
    exact tendsto_nhds_unique hL' hR
  apply ContinuousLinearMap.ext
  intro Ψ
  have hL := FreeScalarCompactSmearingApproximation.generator_tendsto_cutoff m hm f t (T Ψ)
  have hR := (T.continuous.tendsto _).comp
    (FreeScalarCompactSmearingApproximation.generator_tendsto_cutoff m hm f t Ψ)
  have hL' : Tendsto (fun k =>
      T (FreeScalarCompactSmearingApproximation.generator m hm
        (SchwartzCutoffApproximation.cutoff k f) t Ψ)) atTop
      (𝓝 (FreeScalarCompactSmearingApproximation.generator m hm f t (T Ψ))) :=
    hL.congr fun k => congrArg (fun X : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm => X Ψ)
      (hgen_cutoff_comm k)
  exact tendsto_nhds_unique hL' hR

theorem wedge_exhaustion_commutant_eq (m : ℝ) (hm : 0 < m)
    (O : ℕ → Set MinkowskiSpace) (hO_open : ∀ n, IsOpen (O n))
    (hO_mono : Monotone O) (hO_union : (⋃ n, O n) = rightRindlerWedge) :
    ∀ b : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      (∀ n, b ∈ (regionVN m hm (O n)).commutant) → b ∈ (wedgeVN m hm).commutant := by
  intro b hb
  change b ∈ ((bicommutantVN (regionAlgebra m hm rightRindlerWedge)).commutant : Set _)
  rw [bicommutantVN_commutant]
  have hb_reg : ∀ n, ∀ a ∈ regionAlgebra m hm (O n), a * b = b * a := fun n a ha =>
    (VonNeumannAlgebra.mem_commutant_iff.mp (hb n)) a (le_bicommutantVN _ ha)
  have hsb_reg : ∀ n, ∀ a ∈ regionAlgebra m hm (O n), a * star b = star b * a := fun n a ha =>
    (VonNeumannAlgebra.mem_commutant_iff.mp (star_mem (hb n))) a (le_bicommutantVN _ ha)
  let C : StarSubalgebra ℂ (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) :=
    { carrier := {a | a * b = b * a ∧ a * star b = star b * a}
      mul_mem' := fun {a₁ a₂} h₁ h₂ =>
        ⟨by calc (a₁ * a₂) * b = a₁ * (a₂ * b) := mul_assoc _ _ _
              _ = a₁ * (b * a₂) := by rw [h₂.1]
              _ = (a₁ * b) * a₂ := (mul_assoc _ _ _).symm
              _ = (b * a₁) * a₂ := by rw [h₁.1]
              _ = b * (a₁ * a₂) := mul_assoc _ _ _,
         by calc (a₁ * a₂) * star b = a₁ * (a₂ * star b) := mul_assoc _ _ _
              _ = a₁ * (star b * a₂) := by rw [h₂.2]
              _ = (a₁ * star b) * a₂ := (mul_assoc _ _ _).symm
              _ = (star b * a₁) * a₂ := by rw [h₁.2]
              _ = star b * (a₁ * a₂) := mul_assoc _ _ _⟩
      one_mem' := ⟨by simp, by simp⟩
      add_mem' := fun {a₁ a₂} h₁ h₂ =>
        ⟨by rw [add_mul, mul_add, h₁.1, h₂.1], by rw [add_mul, mul_add, h₁.2, h₂.2]⟩
      zero_mem' := ⟨by simp, by simp⟩
      algebraMap_mem' := fun c =>
        ⟨by rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one],
         by rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]⟩
      star_mem' := fun {a} h =>
        ⟨by have hs := congrArg star h.2
            simp only [star_mul, star_star] at hs
            exact hs.symm,
         by have hs := congrArg star h.1
            simp only [star_mul] at hs
            exact hs.symm⟩ }
  have hC_closed : IsClosed (C : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) :=
    (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)).inter
      (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id))
  have hle : regionAlgebra m hm rightRindlerWedge ≤ C := by
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_) hC_closed
    rintro X ⟨v, ⟨f, hf, rfl⟩, t, rfl⟩
    exact ⟨commute_generator_of_wedge_exhaustion m hm O hO_open hO_mono hO_union b hb_reg f hf t,
      commute_generator_of_wedge_exhaustion m hm O hO_open hO_mono hO_union (star b) hsb_reg f hf t⟩
  intro a ha
  exact (hle ha).1

private theorem poincareActOnRegion_image_eq (g : PoincareCover) (S : Set MinkowskiSpace) :
    poincareActOnRegion g S =
      (fun x => lorentzAction (sl2c_to_lorentz g.2) x + g.1) '' S := rfl

private theorem poincareActOnRegion_mul_apply (g₁ g₂ : PoincareCover) (S : Set MinkowskiSpace) :
    poincareActOnRegion (g₁ * g₂) S = poincareActOnRegion g₁ (poincareActOnRegion g₂ S) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨lorentzAction (sl2c_to_lorentz g₂.2) y + g₂.1, ⟨y, hy, rfl⟩, ?_⟩
    change lorentzAction (sl2c_to_lorentz g₁.2)
        (lorentzAction (sl2c_to_lorentz g₂.2) y + g₂.1) + g₁.1 =
      lorentzAction (sl2c_to_lorentz (g₁.2 * g₂.2)) y +
        (g₁.1 + lorentzAction (sl2c_to_lorentz g₁.2) g₂.1)
    simp only [lorentzAction, map_mul, RestrictedLorentzGroup.mul_val, Matrix.mulVec_add,
      Matrix.mulVec_mulVec]
    abel
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨y, hy, ?_⟩
    change lorentzAction (sl2c_to_lorentz (g₁.2 * g₂.2)) y +
        (g₁.1 + lorentzAction (sl2c_to_lorentz g₁.2) g₂.1) =
      lorentzAction (sl2c_to_lorentz g₁.2)
        (lorentzAction (sl2c_to_lorentz g₂.2) y + g₂.1) + g₁.1
    simp only [lorentzAction, map_mul, RestrictedLorentzGroup.mul_val, Matrix.mulVec_add,
      Matrix.mulVec_mulVec]
    abel

private theorem poincareActOnRegion_one_apply (S : Set MinkowskiSpace) :
    poincareActOnRegion (1 : PoincareCover) S = S := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have heq : lorentzAction (sl2c_to_lorentz (1 : SL2C)) y + (0 : MinkowskiSpace) = y := by
      simp [lorentzAction]
    dsimp only
    rwa [heq]
  · intro hx
    refine ⟨x, hx, ?_⟩
    simp [lorentzAction]

private theorem regionVN_poincareActOnRegion_eq_conj (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (S : Set MinkowskiSpace) :
    regionVN m hm (poincareActOnRegion g S) =
      conjVonNeumannAlgebra (poincareFockEquiv m hm g) (regionVN m hm S) := by
  let V := poincareFockEquiv m hm g
  have hreg : (regionAlgebra m hm (poincareActOnRegion g S) :
      Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) =
      V.conjStarAlgEquiv '' (regionAlgebra m hm S :
        Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) := by
    have hcov := FreeScalarLocalAlgebras.covariance m hm g (WithLp.ofLp ⁻¹' S)
    rw [poincareRegion_preimage] at hcov
    exact (congrArg (fun A : StarSubalgebra ℂ (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) =>
      (A : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm))) hcov).symm
  have hcent (K : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) :
      V.conjStarAlgEquiv '' Set.centralizer K = Set.centralizer (V.conjStarAlgEquiv '' K) := by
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
      (regionAlgebra m hm (poincareActOnRegion g S) : Set _)) ↔
    A ∈ V.conjStarAlgEquiv '' Set.centralizer (Set.centralizer (regionAlgebra m hm S : Set _))
  rw [hreg, ← hcent, ← hcent]

theorem poincare_wedge_exhaustion_commutant_eq (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (O : ℕ → Set MinkowskiSpace)
    (hO_open : ∀ n, IsOpen (O n)) (hO_mono : Monotone O)
    (hO_union : (⋃ n, O n) = poincareActOnRegion g rightRindlerWedge) :
    ∀ b : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      (∀ n, b ∈ (regionVN m hm (O n)).commutant) →
        b ∈ (poincareWedgeVN m hm g).commutant := by
  intro b hb
  let O' : ℕ → Set MinkowskiSpace := fun n => poincareActOnRegion g⁻¹ (O n)
  have hO'_eq (n : ℕ) : poincareActOnRegion g (O' n) = O n := by
    dsimp only [O']
    rw [← poincareActOnRegion_mul_apply, mul_inv_cancel, poincareActOnRegion_one_apply]
  have hO'_open : ∀ n, IsOpen (O' n) := fun n => by
    have hpre : O' n = (fun x => lorentzAction (sl2c_to_lorentz g.2) x + g.1) ⁻¹' O n := by
      ext y
      constructor
      · intro hy
        have hmem : lorentzAction (sl2c_to_lorentz g.2) y + g.1 ∈ poincareActOnRegion g (O' n) :=
          ⟨y, hy, rfl⟩
        rwa [hO'_eq n] at hmem
      · intro hy
        have hmem : y ∈ poincareActOnRegion g⁻¹ (poincareActOnRegion g {y}) := by
          rw [← poincareActOnRegion_mul_apply, inv_mul_cancel, poincareActOnRegion_one_apply]
          exact Set.mem_singleton y
        have hsub : poincareActOnRegion g {y} ⊆ O n := by
          rintro _ ⟨z, rfl, rfl⟩
          exact hy
        exact Set.image_mono hsub hmem
    rw [hpre]
    have hcont : Continuous (fun x : MinkowskiSpace =>
        lorentzAction (sl2c_to_lorentz g.2) x + g.1) :=
      ((Matrix.mulVecLin (sl2c_to_lorentz g.2).val).continuous_of_finiteDimensional).add
        continuous_const
    exact (hO_open n).preimage hcont
  have hO'_mono : Monotone O' := fun m₁ m₂ hm₁₂ => Set.image_mono (hO_mono hm₁₂)
  have hO'_union : (⋃ n, O' n) = rightRindlerWedge := by
    simp_rw [O', poincareActOnRegion_image_eq]
    rw [← Set.image_iUnion]
    change poincareActOnRegion g⁻¹ (⋃ n, O n) = rightRindlerWedge
    rw [hO_union, ← poincareActOnRegion_mul_apply, inv_mul_cancel, poincareActOnRegion_one_apply]
  let V := poincareFockEquiv m hm g
  let b' : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm := V.conjStarAlgEquiv.symm b
  have hb' : ∀ n, b' ∈ (regionVN m hm (O' n)).commutant := fun n => by
    rw [VonNeumannAlgebra.mem_commutant_iff]
    intro a ha
    have ha_conj : V.conjStarAlgEquiv a ∈ regionVN m hm (O n) := by
      rw [← hO'_eq n, regionVN_poincareActOnRegion_eq_conj m hm g (O' n),
        mem_conjVonNeumannAlgebra_iff]
      dsimp only [V]
      simpa only [StarAlgEquiv.symm_apply_apply] using ha
    have hc := (VonNeumannAlgebra.mem_commutant_iff.mp (hb n)) (V.conjStarAlgEquiv a) ha_conj
    have hc' := congrArg V.conjStarAlgEquiv.symm hc
    simpa only [b', map_mul, StarAlgEquiv.symm_apply_apply] using hc'
  have hb'_W : b' ∈ (wedgeVN m hm).commutant :=
    wedge_exhaustion_commutant_eq m hm O' hO'_open hO'_mono hO'_union b' hb'
  rw [VonNeumannAlgebra.mem_commutant_iff]
  intro a ha
  have hW_eq : poincareWedgeVN m hm g = conjVonNeumannAlgebra V (wedgeVN m hm) :=
    regionVN_poincareActOnRegion_eq_conj m hm g rightRindlerWedge
  rw [hW_eq, mem_conjVonNeumannAlgebra_iff] at ha
  have hc := (VonNeumannAlgebra.mem_commutant_iff.mp hb'_W) (V.conjStarAlgEquiv.symm a) ha
  have hc' := congrArg V.conjStarAlgEquiv hc
  simpa only [b', map_mul, StarAlgEquiv.apply_symm_apply] using hc'

end WedgeExhaustion

section BoundedRegionCoherentEntropy

def boundedRegionCoherentRelativeData (m : ℝ) (hm : 0 < m)
    (O : Set MinkowskiSpace) (hO : IsOpen O) (hOne : O.Nonempty)
    (hObdd : Bornology.IsBounded O) (f : SchwartzSpace4) :
    RelativeCyclicSeparatingData (ScalarFockSpace m hm) where
  M := regionVN m hm O
  phi := vacuum (OneParticleSpace m hm)
  psi := wedgeWeylState m hm f
  norm_phi := vacuum_norm (OneParticleSpace m hm)
  norm_psi := wedgeWeylState_norm m hm f
  cyclic_phi := regionVN_vacuum_cyclic m hm hO hOne
  separating_phi := regionVN_vacuum_separating_of_bounded m hm hObdd
  cyclic_psi :=
    regionBicommutant_wedgeWeylState_cyclic m hm O f (regionVN_vacuum_cyclic m hm hO hOne)
  separating_psi :=
    regionBicommutant_wedgeWeylState_separating m hm O f
      (regionVN_vacuum_separating_of_bounded m hm hObdd)

theorem bounded_region_coherent_arakiRelativeEntropy_lt_top (m : ℝ) (hm : 0 < m)
    {O : Set MinkowskiSpace} (hO : IsOpen O) (hOne : O.Nonempty)
    (hObdd : Bornology.IsBounded O) (f : SchwartzSpace4) :
    arakiRelativeEntropy (boundedRegionCoherentRelativeData m hm O hO hOne hObdd f) < ⊤ := by
  obtain ⟨R₀, hR₀⟩ := hObdd.subset_closedBall (0 : MinkowskiSpace)
  let R : ℝ := max R₀ 0 + 1
  have hR : 0 < R := by dsimp [R]; linarith [le_max_right R₀ 0]
  let v : MinkowskiSpace := ![0, -(2 * R), 0, 0]
  have hO_sub : O ⊆ shiftedRindlerWedge v := by
    intro x hx
    have hx' : ‖x‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hR₀ hx
    have hx_lt : ‖x‖ < R := by dsimp [R]; linarith [le_max_left R₀ 0]
    have hx0 : |x 0| < R := (by simpa using norm_le_pi_norm x 0 : |x 0| ≤ ‖x‖).trans_lt hx_lt
    have hx1 : |x 1| < R := (by simpa using norm_le_pi_norm x 1 : |x 1| ≤ ‖x‖).trans_lt hx_lt
    change |x 0 - v 0| < x 1 - v 1
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, sub_neg_eq_add]
    linarith [(abs_lt.mp hx1).1]
  have hle : arakiRelativeEntropy (boundedRegionCoherentRelativeData m hm O hO hOne hObdd f) ≤
      arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v f) :=
    arakiRelativeEntropy_mono_of_le _ _ (bicommutantVN_regionAlgebra_mono m hm hO_sub) rfl rfl
  exact lt_of_le_of_lt hle (shifted_wedge_cut_coherent_arakiRelativeEntropy m hm v f).2.2

theorem bounded_region_coherent_arakiRelativeEntropy_mono (m : ℝ) (hm : 0 < m)
    {O₁ O₂ : Set MinkowskiSpace}
    (hO₁ : IsOpen O₁) (hO₁ne : O₁.Nonempty) (hO₁bdd : Bornology.IsBounded O₁)
    (hO₂ : IsOpen O₂) (hO₂ne : O₂.Nonempty) (hO₂bdd : Bornology.IsBounded O₂)
    (hsub : O₁ ⊆ O₂) (f : SchwartzSpace4) :
    arakiRelativeEntropy (boundedRegionCoherentRelativeData m hm O₁ hO₁ hO₁ne hO₁bdd f) ≤
      arakiRelativeEntropy (boundedRegionCoherentRelativeData m hm O₂ hO₂ hO₂ne hO₂bdd f) :=
  arakiRelativeEntropy_mono_of_le _ _ (bicommutantVN_regionAlgebra_mono m hm hsub) rfl rfl

theorem bounded_region_coherent_arakiRelativeEntropy_le_wedge (m : ℝ) (hm : 0 < m)
    {O : Set MinkowskiSpace} (hO : IsOpen O) (hOne : O.Nonempty)
    (hObdd : Bornology.IsBounded O) (hOW : O ⊆ rightRindlerWedge) (f : SchwartzSpace4) :
    arakiRelativeEntropy (boundedRegionCoherentRelativeData m hm O hO hOne hObdd f) ≤
      arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm 0 f) ∧
    arakiRelativeEntropy (boundedRegionCoherentRelativeData m hm O hO hOne hObdd f) ≤
      ENNReal.ofReal (cutWedgeModularEnergy m hm 0 f) ∧
    arakiRelativeEntropy (boundedRegionCoherentRelativeData m hm O hO hOne hObdd f) < ⊤ := by
  have hO0 : O ⊆ shiftedRindlerWedge 0 := by rwa [shiftedRindlerWedge_zero]
  have hle : arakiRelativeEntropy (boundedRegionCoherentRelativeData m hm O hO hOne hObdd f) ≤
      arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm 0 f) :=
    arakiRelativeEntropy_mono_of_le _ _ (bicommutantVN_regionAlgebra_mono m hm hO0) rfl rfl
  obtain ⟨_, hval, hfin⟩ := shifted_wedge_cut_coherent_arakiRelativeEntropy m hm 0 f
  exact ⟨hle, hval ▸ hle, lt_of_le_of_lt hle hfin⟩

theorem bounded_region_coherent_arakiRelativeEntropy_le_poincareWedge (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) {O : Set MinkowskiSpace}
    (hO : IsOpen O) (hOne : O.Nonempty) (hObdd : Bornology.IsBounded O)
    (hOW : O ⊆ poincareActOnRegion g rightRindlerWedge) (f : SchwartzSpace4) :
    arakiRelativeEntropy (boundedRegionCoherentRelativeData m hm O hO hOne hObdd f) ≤
      arakiRelativeEntropy (poincareWedgeCutRelativeData m hm g f) ∧
    arakiRelativeEntropy (boundedRegionCoherentRelativeData m hm O hO hOne hObdd f) ≤
      ENNReal.ofReal (cutWedgeModularEnergy m hm 0 (poincareActTestFn g⁻¹ f)) ∧
    arakiRelativeEntropy (boundedRegionCoherentRelativeData m hm O hO hOne hObdd f) < ⊤ := by
  have hle : arakiRelativeEntropy (boundedRegionCoherentRelativeData m hm O hO hOne hObdd f) ≤
      arakiRelativeEntropy (poincareWedgeCutRelativeData m hm g f) :=
    arakiRelativeEntropy_mono_of_le _ _ (bicommutantVN_regionAlgebra_mono m hm hOW) rfl rfl
  obtain ⟨_, hval, hfin⟩ := poincare_wedge_cut_coherent_arakiRelativeEntropy m hm g f
  exact ⟨hle, hval ▸ hle, lt_of_le_of_lt hle hfin⟩

theorem bounded_region_coherent_arakiRelativeEntropy_eq_zero_of_causalComplement
    (m : ℝ) (hm : 0 < m) {O : Set MinkowskiSpace}
    (hO : IsOpen O) (hOne : O.Nonempty) (hObdd : Bornology.IsBounded O)
    (f : SchwartzSpace4)
    (hfC : Function.support (f : PauliJordan.Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' causalComplement O) :
    arakiRelativeEntropy (boundedRegionCoherentRelativeData m hm O hO hOne hObdd f) = 0 := by
  let u : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm := wedgeWeylUnitary m hm f
  let uStar : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm := star u
  let Ω : ScalarFockSpace m hm := vacuum (OneParticleSpace m hm)
  have huL : uStar * u = 1 := wedgeWeylUnitary_star_mul m hm f
  have huV : u ∈ regionVN m hm (causalComplement O) :=
    le_bicommutantVN _ (FreeScalarLocalAlgebras.generator_mem m hm
      (WithLp.ofLp ⁻¹' causalComplement O) f hfC 1)
  have huC : u ∈ (regionVN m hm O).commutant :=
    regionVN_le_commutant_of_subset_causalComplement m hm Set.Subset.rfl huV
  rw [arakiRelativeEntropy_eq_zero_iff]
  intro a ha
  have hcomm := (VonNeumannAlgebra.mem_commutant_iff.mp huC) a ha
  change inner ℂ (u Ω) (a (u Ω)) = inner ℂ Ω (a Ω)
  have hau : a (u Ω) = u (a Ω) :=
    congrArg (fun T : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm => T Ω) hcomm
  rw [hau, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
  change inner ℂ Ω ((uStar * u) (a Ω)) = inner ℂ Ω (a Ω)
  rw [huL]
  rfl

theorem bounded_region_coherent_arakiRelativeEntropy_tendsto_wedge (m : ℝ) (hm : 0 < m)
    (O : ℕ → Set MinkowskiSpace)
    (hO_open : ∀ n, IsOpen (O n)) (hO_ne : ∀ n, (O n).Nonempty)
    (hO_bdd : ∀ n, Bornology.IsBounded (O n))
    (hO_mono : Monotone O) (hO_union : (⋃ n, O n) = rightRindlerWedge)
    (f : SchwartzSpace4) :
    Monotone (fun n => arakiRelativeEntropy
        (boundedRegionCoherentRelativeData m hm (O n) (hO_open n) (hO_ne n) (hO_bdd n) f)) ∧
    (∀ n, arakiRelativeEntropy
        (boundedRegionCoherentRelativeData m hm (O n) (hO_open n) (hO_ne n) (hO_bdd n) f) ≤
      arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm 0 f)) ∧
    Tendsto (fun n => arakiRelativeEntropy
        (boundedRegionCoherentRelativeData m hm (O n) (hO_open n) (hO_ne n) (hO_bdd n) f))
      atTop (𝓝 (arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm 0 f))) ∧
    (⨆ n : ℕ, arakiRelativeEntropy
        (boundedRegionCoherentRelativeData m hm (O n) (hO_open n) (hO_ne n) (hO_bdd n) f)) =
      arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm 0 f) := by
  have hW0 : shiftedWedgeVN m hm 0 = wedgeVN m hm := by
    rw [shiftedWedgeVN, shiftedRindlerWedge_zero, wedgeVN]
  refine arakiRelativeEntropy_tendsto_of_increasing_algebras
    (fun n => boundedRegionCoherentRelativeData m hm (O n) (hO_open n) (hO_ne n) (hO_bdd n) f)
    (shiftedWedgeCutRelativeData m hm 0 f)
    (fun _ _ h => bicommutantVN_regionAlgebra_mono m hm (hO_mono h))
    (fun n => bicommutantVN_regionAlgebra_mono m hm
      (by rw [shiftedRindlerWedge_zero, ← hO_union]; exact Set.subset_iUnion O n))
    (fun b hb => by
      change b ∈ (shiftedWedgeVN m hm 0).commutant
      rw [hW0]
      exact wedge_exhaustion_commutant_eq m hm O hO_open hO_mono hO_union b hb)
    (fun _ => rfl) (fun _ => rfl)

theorem bounded_region_coherent_arakiRelativeEntropy_tendsto_poincareWedge
    (m : ℝ) (hm : 0 < m) (g : PoincareCover)
    (O : ℕ → Set MinkowskiSpace)
    (hO_open : ∀ n, IsOpen (O n)) (hO_ne : ∀ n, (O n).Nonempty)
    (hO_bdd : ∀ n, Bornology.IsBounded (O n))
    (hO_mono : Monotone O) (hO_union : (⋃ n, O n) = poincareActOnRegion g rightRindlerWedge)
    (f : SchwartzSpace4) :
    Monotone (fun n => arakiRelativeEntropy
        (boundedRegionCoherentRelativeData m hm (O n) (hO_open n) (hO_ne n) (hO_bdd n) f)) ∧
    (∀ n, arakiRelativeEntropy
        (boundedRegionCoherentRelativeData m hm (O n) (hO_open n) (hO_ne n) (hO_bdd n) f) ≤
      arakiRelativeEntropy (poincareWedgeCutRelativeData m hm g f)) ∧
    Tendsto (fun n => arakiRelativeEntropy
        (boundedRegionCoherentRelativeData m hm (O n) (hO_open n) (hO_ne n) (hO_bdd n) f))
      atTop (𝓝 (arakiRelativeEntropy (poincareWedgeCutRelativeData m hm g f))) ∧
    (⨆ n : ℕ, arakiRelativeEntropy
        (boundedRegionCoherentRelativeData m hm (O n) (hO_open n) (hO_ne n) (hO_bdd n) f)) =
      arakiRelativeEntropy (poincareWedgeCutRelativeData m hm g f) :=
  arakiRelativeEntropy_tendsto_of_increasing_algebras
    (fun n => boundedRegionCoherentRelativeData m hm (O n) (hO_open n) (hO_ne n) (hO_bdd n) f)
    (poincareWedgeCutRelativeData m hm g f)
    (fun _ _ h => bicommutantVN_regionAlgebra_mono m hm (hO_mono h))
    (fun n => bicommutantVN_regionAlgebra_mono m hm
      (by rw [← hO_union]; exact Set.subset_iUnion O n))
    (fun b hb => poincare_wedge_exhaustion_commutant_eq m hm g O hO_open hO_mono hO_union b hb)
    (fun _ => rfl) (fun _ => rfl)

end BoundedRegionCoherentEntropy

section BoundedRegionUnitaryEntropy

def boundedRegionUnitaryRelativeData (m : ℝ) (hm : 0 < m)
    (O : Set MinkowskiSpace) (hO : IsOpen O) (hOne : O.Nonempty)
    (hObdd : Bornology.IsBounded O)
    (u : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (huO : u ∈ regionVN m hm O) (huL : star u * u = 1) (huR : u * star u = 1) :
    RelativeCyclicSeparatingData (ScalarFockSpace m hm) :=
  unitaryExcitationRelativeData
    (boundedRegionStandardModularData m hm O hO hOne hObdd) u huO huL huR

def poincareWedgeStandardModularData (m : ℝ) (hm : 0 < m) (g : PoincareCover) :
    StandardModularData (ScalarFockSpace m hm) :=
  CyclicSeparatingData.toStandardModularData
    { M := poincareWedgeVN m hm g
      xi := vacuum (OneParticleSpace m hm)
      norm_xi := vacuum_norm (OneParticleSpace m hm)
      cyclic := poincareWedgeVN_vacuum_cyclic m hm g
      separating := poincareWedgeVN_vacuum_separating m hm g }

def poincareWedgeUnitaryRelativeData (m : ℝ) (hm : 0 < m) (g : PoincareCover)
    (u : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (huW : u ∈ poincareWedgeVN m hm g) (huL : star u * u = 1) (huR : u * star u = 1) :
    RelativeCyclicSeparatingData (ScalarFockSpace m hm) :=
  unitaryExcitationRelativeData (poincareWedgeStandardModularData m hm g) u huW huL huR

private theorem commutant_unitary_norm (m : ℝ) (hm : 0 < m)
    {u : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm}
    (huL : star u * u = 1) :
    ‖u (vacuum (OneParticleSpace m hm))‖ = 1 := by
  let Ω : ScalarFockSpace m hm := vacuum (OneParticleSpace m hm)
  have he : inner ℂ (u Ω) (u Ω) = inner ℂ Ω Ω := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    change inner ℂ Ω ((star u * u) Ω) = inner ℂ Ω Ω
    rw [huL]
    rfl
  have he2 : ‖u Ω‖ ^ 2 = ‖Ω‖ ^ 2 := by
    simpa only [← norm_sq_eq_re_inner] using congrArg (@RCLike.re ℂ _) he
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he2).trans (vacuum_norm _)

private theorem commutant_unitary_cyclic (m : ℝ) (hm : 0 < m)
    {O : Set MinkowskiSpace} (hO : IsOpen O) (hOne : O.Nonempty)
    {u : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm}
    (huC : u ∈ (regionVN m hm O).commutant) (huL : star u * u = 1) (huR : u * star u = 1) :
    Dense {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ regionVN m hm O ∧ a (u (vacuum (OneParticleSpace m hm))) = h} := by
  let Ω : ScalarFockSpace m hm := vacuum (OneParticleSpace m hm)
  let uStar : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm := star u
  let U_equiv : ScalarFockSpace m hm ≃ₗᵢ[ℂ] ScalarFockSpace m hm :=
    { toFun := u
      invFun := uStar
      map_add' := map_add u
      map_smul' := map_smul u
      left_inv := fun x => by change (uStar * u) x = x; rw [huL]; rfl
      right_inv := fun x => by change (u * uStar) x = x; rw [huR]; rfl
      norm_map' := fun x => by
        have he : inner ℂ (u x) (u x) = inner ℂ x x := by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
          change inner ℂ x ((star u * u) x) = inner ℂ x x
          rw [huL]
          rfl
        have he2 : ‖u x‖ ^ 2 = ‖x‖ ^ 2 := by
          simpa only [← norm_sq_eq_re_inner] using congrArg (@RCLike.re ℂ _) he
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he2 }
  have hset : {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ regionVN m hm O ∧ a (u Ω) = h} =
      U_equiv '' {h : ScalarFockSpace m hm |
        ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
          a ∈ regionVN m hm O ∧ a Ω = h} := by
    ext h
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨a Ω, ⟨a, ha, rfl⟩, ?_⟩
      have hcomm := (VonNeumannAlgebra.mem_commutant_iff.mp huC) a ha
      exact (congrArg (fun T : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm => T Ω) hcomm).symm
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨a, ha, ?_⟩
      have hcomm := (VonNeumannAlgebra.mem_commutant_iff.mp huC) a ha
      exact congrArg (fun T : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm => T Ω) hcomm
  rw [hset]
  exact U_equiv.surjective.denseRange.dense_image U_equiv.continuous
    (regionVN_vacuum_cyclic m hm hO hOne)

private theorem commutant_unitary_separating (m : ℝ) (hm : 0 < m)
    {O : Set MinkowskiSpace} (hObdd : Bornology.IsBounded O)
    {u : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm}
    (huC : u ∈ (regionVN m hm O).commutant) (huL : star u * u = 1) :
    ∀ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ regionVN m hm O → a (u (vacuum (OneParticleSpace m hm))) = 0 → a = 0 := by
  let Ω : ScalarFockSpace m hm := vacuum (OneParticleSpace m hm)
  let uStar : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm := star u
  intro a ha h0
  have hcomm := (VonNeumannAlgebra.mem_commutant_iff.mp huC) a ha
  have h1 : u (a Ω) = 0 :=
    (congrArg (fun T : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm => T Ω) hcomm).symm.trans h0
  have h2 : a Ω = 0 := by
    have := congrArg uStar h1
    rw [map_zero] at this
    change (uStar * u) (a Ω) = 0 at this
    rwa [huL] at this
  exact regionVN_vacuum_separating_of_bounded m hm hObdd a ha h2

def boundedRegionCommutantUnitaryRelativeData (m : ℝ) (hm : 0 < m)
    (O : Set MinkowskiSpace) (hO : IsOpen O) (hOne : O.Nonempty)
    (hObdd : Bornology.IsBounded O)
    (u : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (huC : u ∈ (regionVN m hm O).commutant)
    (huL : star u * u = 1) (huR : u * star u = 1) :
    RelativeCyclicSeparatingData (ScalarFockSpace m hm) where
  M := regionVN m hm O
  phi := vacuum (OneParticleSpace m hm)
  psi := u (vacuum (OneParticleSpace m hm))
  norm_phi := vacuum_norm (OneParticleSpace m hm)
  norm_psi := commutant_unitary_norm m hm huL
  cyclic_phi := regionVN_vacuum_cyclic m hm hO hOne
  separating_phi := regionVN_vacuum_separating_of_bounded m hm hObdd
  cyclic_psi := commutant_unitary_cyclic m hm hO hOne huC huL huR
  separating_psi := commutant_unitary_separating m hm hObdd huC huL

private theorem boundedRegionUnitaryRelativeData_phi (m : ℝ) (hm : 0 < m)
    (O : Set MinkowskiSpace) (hO : IsOpen O) (hOne : O.Nonempty)
    (hObdd : Bornology.IsBounded O)
    (u : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (huO : u ∈ regionVN m hm O) (huL : star u * u = 1) (huR : u * star u = 1) :
    (boundedRegionUnitaryRelativeData m hm O hO hOne hObdd u huO huL huR).phi =
      vacuum (OneParticleSpace m hm) :=
  _root_.one_apply_eq_self _

private theorem boundedRegionUnitaryRelativeData_psi (m : ℝ) (hm : 0 < m)
    (O : Set MinkowskiSpace) (hO : IsOpen O) (hOne : O.Nonempty)
    (hObdd : Bornology.IsBounded O)
    (u : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (huO : u ∈ regionVN m hm O) (huL : star u * u = 1) (huR : u * star u = 1) :
    (boundedRegionUnitaryRelativeData m hm O hO hOne hObdd u huO huL huR).psi =
      u (vacuum (OneParticleSpace m hm)) :=
  rfl

theorem bounded_region_unitary_arakiRelativeEntropy_mono (m : ℝ) (hm : 0 < m)
    {O₁ O₂ : Set MinkowskiSpace}
    (hO₁ : IsOpen O₁) (hO₁ne : O₁.Nonempty) (hO₁bdd : Bornology.IsBounded O₁)
    (hO₂ : IsOpen O₂) (hO₂ne : O₂.Nonempty) (hO₂bdd : Bornology.IsBounded O₂)
    (hsub : O₁ ⊆ O₂)
    (u : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (huO₁ : u ∈ regionVN m hm O₁) (huL : star u * u = 1) (huR : u * star u = 1) :
    arakiRelativeEntropy
        (boundedRegionUnitaryRelativeData m hm O₁ hO₁ hO₁ne hO₁bdd u huO₁ huL huR) ≤
      arakiRelativeEntropy
        (boundedRegionUnitaryRelativeData m hm O₂ hO₂ hO₂ne hO₂bdd u
          (bicommutantVN_regionAlgebra_mono m hm hsub huO₁) huL huR) :=
  arakiRelativeEntropy_mono_of_le
    (boundedRegionUnitaryRelativeData m hm O₁ hO₁ hO₁ne hO₁bdd u huO₁ huL huR)
    (boundedRegionUnitaryRelativeData m hm O₂ hO₂ hO₂ne hO₂bdd u
      (bicommutantVN_regionAlgebra_mono m hm hsub huO₁) huL huR)
    (bicommutantVN_regionAlgebra_mono m hm hsub) rfl rfl

theorem bounded_region_unitary_arakiRelativeEntropy_le_wedge (m : ℝ) (hm : 0 < m)
    {O : Set MinkowskiSpace} (hO : IsOpen O) (hOne : O.Nonempty)
    (hObdd : Bornology.IsBounded O) (hOW : O ⊆ rightRindlerWedge)
    (u : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (huO : u ∈ regionVN m hm O) (huL : star u * u = 1) (huR : u * star u = 1) :
    arakiRelativeEntropy
        (boundedRegionUnitaryRelativeData m hm O hO hOne hObdd u huO huL huR) ≤
      arakiRelativeEntropy
        (wedgeUnitaryRelativeData m hm u
          (bicommutantVN_regionAlgebra_mono m hm hOW huO) huL huR) :=
  arakiRelativeEntropy_mono_of_le
    (boundedRegionUnitaryRelativeData m hm O hO hOne hObdd u huO huL huR)
    (wedgeUnitaryRelativeData m hm u (bicommutantVN_regionAlgebra_mono m hm hOW huO) huL huR)
    (bicommutantVN_regionAlgebra_mono m hm hOW) rfl rfl

theorem bounded_region_unitary_arakiRelativeEntropy_le_boost_energy (m : ℝ) (hm : 0 < m)
    {O : Set MinkowskiSpace} (hO : IsOpen O) (hOne : O.Nonempty)
    (hObdd : Bornology.IsBounded O) (hOW : O ⊆ rightRindlerWedge)
    (u : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (huO : u ∈ regionVN m hm O) (huL : star u * u = 1) (huR : u * star u = 1)
    (hdom : u (vacuum (OneParticleSpace m hm)) ∈ (fockBoostGroup m hm).generator.domain) :
    0 ≤ -(inner ℂ (u (vacuum (OneParticleSpace m hm)))
        ((fockBoostGroup m hm).generator.toFun
          ⟨u (vacuum (OneParticleSpace m hm)), hdom⟩)).re ∧
    arakiRelativeEntropy
        (boundedRegionUnitaryRelativeData m hm O hO hOne hObdd u huO huL huR) ≤
      arakiRelativeEntropy
        (wedgeUnitaryRelativeData m hm u
          (bicommutantVN_regionAlgebra_mono m hm hOW huO) huL huR) ∧
    arakiRelativeEntropy
        (boundedRegionUnitaryRelativeData m hm O hO hOne hObdd u huO huL huR) ≤
      ENNReal.ofReal (-(inner ℂ (u (vacuum (OneParticleSpace m hm)))
        ((fockBoostGroup m hm).generator.toFun
          ⟨u (vacuum (OneParticleSpace m hm)), hdom⟩)).re) ∧
    arakiRelativeEntropy
        (boundedRegionUnitaryRelativeData m hm O hO hOne hObdd u huO huL huR) < ⊤ := by
  have hle := bounded_region_unitary_arakiRelativeEntropy_le_wedge m hm hO hOne hObdd hOW
    u huO huL huR
  obtain ⟨hnn, hval, hfin⟩ := wedge_unitary_arakiRelativeEntropy_eq_boost_energy m hm u
    (bicommutantVN_regionAlgebra_mono m hm hOW huO) huL huR hdom
  exact ⟨hnn, hle, hle.trans_eq hval, lt_of_le_of_lt hle hfin⟩

theorem bounded_region_unitary_arakiRelativeEntropy_le_poincareWedge (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) {O : Set MinkowskiSpace}
    (hO : IsOpen O) (hOne : O.Nonempty) (hObdd : Bornology.IsBounded O)
    (hOW : O ⊆ poincareActOnRegion g rightRindlerWedge)
    (u : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (huO : u ∈ regionVN m hm O) (huL : star u * u = 1) (huR : u * star u = 1) :
    arakiRelativeEntropy
        (boundedRegionUnitaryRelativeData m hm O hO hOne hObdd u huO huL huR) ≤
      arakiRelativeEntropy
        (poincareWedgeUnitaryRelativeData m hm g u
          (bicommutantVN_regionAlgebra_mono m hm hOW huO) huL huR) :=
  arakiRelativeEntropy_mono_of_le
    (boundedRegionUnitaryRelativeData m hm O hO hOne hObdd u huO huL huR)
    (poincareWedgeUnitaryRelativeData m hm g u
      (bicommutantVN_regionAlgebra_mono m hm hOW huO) huL huR)
    (bicommutantVN_regionAlgebra_mono m hm hOW) rfl rfl

theorem bounded_region_commutant_unitary_arakiRelativeEntropy_eq_zero
    (m : ℝ) (hm : 0 < m) {O : Set MinkowskiSpace}
    (hO : IsOpen O) (hOne : O.Nonempty) (hObdd : Bornology.IsBounded O)
    (u : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (huC : u ∈ (regionVN m hm O).commutant)
    (huL : star u * u = 1) (huR : u * star u = 1) :
    arakiRelativeEntropy
      (boundedRegionCommutantUnitaryRelativeData m hm O hO hOne hObdd u huC huL huR) = 0 := by
  rw [arakiRelativeEntropy_eq_zero_iff]
  intro a ha
  let Ω : ScalarFockSpace m hm := vacuum (OneParticleSpace m hm)
  change inner ℂ (u Ω) (a (u Ω)) = inner ℂ Ω (a Ω)
  have hcomm := (VonNeumannAlgebra.mem_commutant_iff.mp huC) a ha
  have hau : a (u Ω) = u (a Ω) :=
    congrArg (fun T : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm => T Ω) hcomm
  rw [hau, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
  change inner ℂ Ω ((star u * u) (a Ω)) = inner ℂ Ω (a Ω)
  rw [huL]
  rfl

theorem bounded_region_unitary_arakiRelativeEntropy_eq_zero_of_causalComplement
    (m : ℝ) (hm : 0 < m) {O V : Set MinkowskiSpace}
    (hO : IsOpen O) (hOne : O.Nonempty) (hObdd : Bornology.IsBounded O)
    (hVO : V ⊆ causalComplement O)
    (u : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (huV : u ∈ regionVN m hm V) (huL : star u * u = 1) (huR : u * star u = 1) :
    arakiRelativeEntropy
      (boundedRegionCommutantUnitaryRelativeData m hm O hO hOne hObdd u
        (regionVN_le_commutant_of_subset_causalComplement m hm hVO huV) huL huR) = 0 :=
  bounded_region_commutant_unitary_arakiRelativeEntropy_eq_zero m hm hO hOne hObdd u
    (regionVN_le_commutant_of_subset_causalComplement m hm hVO huV) huL huR

theorem bounded_region_unitary_arakiRelativeEntropy_tendsto_wedge (m : ℝ) (hm : 0 < m)
    (O : ℕ → Set MinkowskiSpace)
    (hO_open : ∀ n, IsOpen (O n)) (hO_ne : ∀ n, (O n).Nonempty)
    (hO_bdd : ∀ n, Bornology.IsBounded (O n))
    (hO_mono : Monotone O) (hO_union : (⋃ n, O n) = rightRindlerWedge)
    (u : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (hu0 : u ∈ regionVN m hm (O 0)) (huL : star u * u = 1) (huR : u * star u = 1) :
    let hOn : ∀ n, u ∈ regionVN m hm (O n) := fun n =>
      bicommutantVN_regionAlgebra_mono m hm (hO_mono (Nat.zero_le n)) hu0
    let huW : u ∈ wedgeVN m hm :=
      bicommutantVN_regionAlgebra_mono m hm
        (hO_union ▸ Set.subset_iUnion O 0) hu0
    Monotone (fun n => arakiRelativeEntropy
        (boundedRegionUnitaryRelativeData m hm (O n) (hO_open n) (hO_ne n) (hO_bdd n)
          u (hOn n) huL huR)) ∧
    (∀ n, arakiRelativeEntropy
        (boundedRegionUnitaryRelativeData m hm (O n) (hO_open n) (hO_ne n) (hO_bdd n)
          u (hOn n) huL huR) ≤
      arakiRelativeEntropy (wedgeUnitaryRelativeData m hm u huW huL huR)) ∧
    Tendsto (fun n => arakiRelativeEntropy
        (boundedRegionUnitaryRelativeData m hm (O n) (hO_open n) (hO_ne n) (hO_bdd n)
          u (hOn n) huL huR))
      atTop (𝓝 (arakiRelativeEntropy (wedgeUnitaryRelativeData m hm u huW huL huR))) ∧
    (⨆ n : ℕ, arakiRelativeEntropy
        (boundedRegionUnitaryRelativeData m hm (O n) (hO_open n) (hO_ne n) (hO_bdd n)
          u (hOn n) huL huR)) =
      arakiRelativeEntropy (wedgeUnitaryRelativeData m hm u huW huL huR) :=
  arakiRelativeEntropy_tendsto_of_increasing_algebras
    (fun n => boundedRegionUnitaryRelativeData m hm (O n) (hO_open n) (hO_ne n) (hO_bdd n)
      u (bicommutantVN_regionAlgebra_mono m hm (hO_mono (Nat.zero_le n)) hu0) huL huR)
    (wedgeUnitaryRelativeData m hm u
      (bicommutantVN_regionAlgebra_mono m hm (hO_union ▸ Set.subset_iUnion O 0) hu0) huL huR)
    (fun _ _ hmn => bicommutantVN_regionAlgebra_mono m hm (hO_mono hmn))
    (fun n => bicommutantVN_regionAlgebra_mono m hm (hO_union ▸ Set.subset_iUnion O n))
    (fun b hb => wedge_exhaustion_commutant_eq m hm O hO_open hO_mono hO_union b hb)
    (fun _ => rfl)
    (fun _ => rfl)

theorem bounded_region_unitary_arakiRelativeEntropy_tendsto_boost_energy
    (m : ℝ) (hm : 0 < m)
    (O : ℕ → Set MinkowskiSpace)
    (hO_open : ∀ n, IsOpen (O n)) (hO_ne : ∀ n, (O n).Nonempty)
    (hO_bdd : ∀ n, Bornology.IsBounded (O n))
    (hO_mono : Monotone O) (hO_union : (⋃ n, O n) = rightRindlerWedge)
    (u : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (hu0 : u ∈ regionVN m hm (O 0)) (huL : star u * u = 1) (huR : u * star u = 1)
    (hdom : u (vacuum (OneParticleSpace m hm)) ∈ (fockBoostGroup m hm).generator.domain) :
    let hOn : ∀ n, u ∈ regionVN m hm (O n) := fun n =>
      bicommutantVN_regionAlgebra_mono m hm (hO_mono (Nat.zero_le n)) hu0
    0 ≤ -(inner ℂ (u (vacuum (OneParticleSpace m hm)))
        ((fockBoostGroup m hm).generator.toFun
          ⟨u (vacuum (OneParticleSpace m hm)), hdom⟩)).re ∧
    (∀ n, arakiRelativeEntropy
        (boundedRegionUnitaryRelativeData m hm (O n) (hO_open n) (hO_ne n) (hO_bdd n)
          u (hOn n) huL huR) < ⊤) ∧
    Tendsto (fun n => arakiRelativeEntropy
        (boundedRegionUnitaryRelativeData m hm (O n) (hO_open n) (hO_ne n) (hO_bdd n)
          u (hOn n) huL huR))
      atTop
      (𝓝 (ENNReal.ofReal (-(inner ℂ (u (vacuum (OneParticleSpace m hm)))
        ((fockBoostGroup m hm).generator.toFun
          ⟨u (vacuum (OneParticleSpace m hm)), hdom⟩)).re))) := by
  intro hOn
  let huW : u ∈ wedgeVN m hm :=
    bicommutantVN_regionAlgebra_mono m hm (hO_union ▸ Set.subset_iUnion O 0) hu0
  obtain ⟨_, hle, htend, _⟩ :=
    bounded_region_unitary_arakiRelativeEntropy_tendsto_wedge m hm O hO_open hO_ne hO_bdd
      hO_mono hO_union u hu0 huL huR
  obtain ⟨hnn, hval, hfin⟩ :=
    wedge_unitary_arakiRelativeEntropy_eq_boost_energy m hm u huW huL huR hdom
  exact ⟨hnn, fun n => lt_of_le_of_lt (hle n) hfin, hval ▸ htend⟩

theorem bounded_region_unitary_arakiRelativeEntropy_tendsto_poincareWedge
    (m : ℝ) (hm : 0 < m) (g : PoincareCover)
    (O : ℕ → Set MinkowskiSpace)
    (hO_open : ∀ n, IsOpen (O n)) (hO_ne : ∀ n, (O n).Nonempty)
    (hO_bdd : ∀ n, Bornology.IsBounded (O n))
    (hO_mono : Monotone O) (hO_union : (⋃ n, O n) = poincareActOnRegion g rightRindlerWedge)
    (u : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (hu0 : u ∈ regionVN m hm (O 0)) (huL : star u * u = 1) (huR : u * star u = 1) :
    let hOn : ∀ n, u ∈ regionVN m hm (O n) := fun n =>
      bicommutantVN_regionAlgebra_mono m hm (hO_mono (Nat.zero_le n)) hu0
    let huW : u ∈ poincareWedgeVN m hm g :=
      bicommutantVN_regionAlgebra_mono m hm
        (hO_union ▸ Set.subset_iUnion O 0) hu0
    Monotone (fun n => arakiRelativeEntropy
        (boundedRegionUnitaryRelativeData m hm (O n) (hO_open n) (hO_ne n) (hO_bdd n)
          u (hOn n) huL huR)) ∧
    Tendsto (fun n => arakiRelativeEntropy
        (boundedRegionUnitaryRelativeData m hm (O n) (hO_open n) (hO_ne n) (hO_bdd n)
          u (hOn n) huL huR))
      atTop (𝓝 (arakiRelativeEntropy (poincareWedgeUnitaryRelativeData m hm g u huW huL huR))) ∧
    (⨆ n : ℕ, arakiRelativeEntropy
        (boundedRegionUnitaryRelativeData m hm (O n) (hO_open n) (hO_ne n) (hO_bdd n)
          u (hOn n) huL huR)) =
      arakiRelativeEntropy (poincareWedgeUnitaryRelativeData m hm g u huW huL huR) := by
  have hres := arakiRelativeEntropy_tendsto_of_increasing_algebras
    (fun n => boundedRegionUnitaryRelativeData m hm (O n) (hO_open n) (hO_ne n) (hO_bdd n)
      u (bicommutantVN_regionAlgebra_mono m hm (hO_mono (Nat.zero_le n)) hu0) huL huR)
    (poincareWedgeUnitaryRelativeData m hm g u
      (bicommutantVN_regionAlgebra_mono m hm (hO_union ▸ Set.subset_iUnion O 0) hu0) huL huR)
    (fun _ _ hmn => bicommutantVN_regionAlgebra_mono m hm (hO_mono hmn))
    (fun n => bicommutantVN_regionAlgebra_mono m hm (hO_union ▸ Set.subset_iUnion O n))
    (fun b hb => poincare_wedge_exhaustion_commutant_eq m hm g O hO_open hO_mono hO_union b hb)
    (fun _ => rfl)
    (fun _ => rfl)
  exact ⟨hres.1, hres.2.2.1, hres.2.2.2⟩

theorem bounded_region_unitary_arakiRelativeEntropy_tendsto_wedge_of_compact_closure
    (m : ℝ) (hm : 0 < m)
    {O₀ : Set MinkowskiSpace} (hO₀_bdd : Bornology.IsBounded O₀)
    (hO₀_cl : closure O₀ ⊆ rightRindlerWedge)
    (O : ℕ → Set MinkowskiSpace)
    (hO_open : ∀ n, IsOpen (O n)) (hO_ne : ∀ n, (O n).Nonempty)
    (hO_bdd : ∀ n, Bornology.IsBounded (O n))
    (hO_mono : Monotone O) (hO_union : (⋃ n, O n) = rightRindlerWedge)
    (u : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (huO₀ : u ∈ regionVN m hm O₀) (huL : star u * u = 1) (huR : u * star u = 1) :
    let huW : u ∈ wedgeVN m hm :=
      bicommutantVN_regionAlgebra_mono m hm (subset_closure.trans hO₀_cl) huO₀
    ∃ N : ℕ, ∃ hsub : ∀ n : ℕ, O₀ ⊆ O (n + N),
      Tendsto (fun n => arakiRelativeEntropy
          (boundedRegionUnitaryRelativeData m hm (O (n + N))
            (hO_open (n + N)) (hO_ne (n + N)) (hO_bdd (n + N))
            u (bicommutantVN_regionAlgebra_mono m hm (hsub n) huO₀) huL huR))
        atTop (𝓝 (arakiRelativeEntropy (wedgeUnitaryRelativeData m hm u huW huL huR))) := by
  have hcpt : IsCompact (closure O₀) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hO₀_bdd.closure
  obtain ⟨s, hs⟩ := hcpt.elim_finite_subcover O hO_open (hO₀_cl.trans hO_union.symm.subset)
  let N : ℕ := s.sup id
  have hO₀_N : O₀ ⊆ O N := fun x hx => by
    have hx' := hs (subset_closure hx)
    simp only [Set.mem_iUnion] at hx'
    obtain ⟨n, hns, hxn⟩ := hx'
    exact hO_mono (Finset.le_sup (f := id) hns) hxn
  have hsub : ∀ n : ℕ, O₀ ⊆ O (n + N) := fun n =>
    hO₀_N.trans (hO_mono (Nat.le_add_left N n))
  refine ⟨N, hsub, ?_⟩
  let O' : ℕ → Set MinkowskiSpace := fun n => O (n + N)
  have hO'_mono : Monotone O' := fun a b hab => hO_mono (Nat.add_le_add_right hab N)
  have hO'_union : (⋃ n, O' n) = rightRindlerWedge := by
    rw [← hO_union]
    refine Set.Subset.antisymm ?_ ?_
    · exact Set.iUnion_subset fun n => Set.subset_iUnion O (n + N)
    · exact Set.iUnion_subset fun n =>
        (hO_mono (Nat.le_add_right n N)).trans (Set.subset_iUnion O' n)
  have hu0 : u ∈ regionVN m hm (O' 0) :=
    bicommutantVN_regionAlgebra_mono m hm (by simpa [O'] using hO₀_N) huO₀
  have hres := bounded_region_unitary_arakiRelativeEntropy_tendsto_wedge m hm O'
    (fun n => hO_open (n + N)) (fun n => hO_ne (n + N)) (fun n => hO_bdd (n + N))
    hO'_mono hO'_union u hu0 huL huR
  have hlim_eq :
      arakiRelativeEntropy (wedgeUnitaryRelativeData m hm u
        (bicommutantVN_regionAlgebra_mono m hm (hO'_union ▸ Set.subset_iUnion O' 0) hu0)
        huL huR) =
      arakiRelativeEntropy (wedgeUnitaryRelativeData m hm u
        (bicommutantVN_regionAlgebra_mono m hm (subset_closure.trans hO₀_cl) huO₀)
        huL huR) :=
    arakiRelativeEntropy_eq_of_same_data rfl rfl rfl
  exact (hlim_eq ▸ hres.2.2.1).congr fun _ => arakiRelativeEntropy_eq_of_same_data rfl rfl rfl

end BoundedRegionUnitaryEntropy

section ConcreteWitnesses

def wedgeExhaustion (n : ℕ) : Set MinkowskiSpace :=
  rightRindlerWedge ∩ Metric.ball 0 ((n : ℝ) + 2)

theorem wedgeExhaustion_open (n : ℕ) : IsOpen (wedgeExhaustion n) :=
  isOpen_rightRindlerWedge.inter Metric.isOpen_ball

theorem wedgeExhaustion_nonempty (n : ℕ) : (wedgeExhaustion n).Nonempty := by
  refine ⟨![0, 1, 0, 0], ?_, ?_⟩
  · change |(0 : ℝ)| < 1
    norm_num
  · rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by positivity)]
    intro i
    fin_cases i <;> simp <;> linarith [Nat.cast_nonneg (α := ℝ) n]

theorem wedgeExhaustion_bounded (n : ℕ) : Bornology.IsBounded (wedgeExhaustion n) :=
  Metric.isBounded_ball.subset Set.inter_subset_right

theorem wedgeExhaustion_mono : Monotone wedgeExhaustion := fun a b hab =>
  Set.inter_subset_inter_right _ (Metric.ball_subset_ball (by
    have h : (a : ℝ) ≤ b := Nat.cast_le.mpr hab
    linarith))

theorem wedgeExhaustion_iUnion : (⋃ n, wedgeExhaustion n) = rightRindlerWedge := by
  ext x
  simp only [Set.mem_iUnion, wedgeExhaustion, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right]
  constructor
  · rintro ⟨_, hx, _⟩
    exact hx
  · intro hx
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact ⟨n, hx, by linarith⟩

private def transCover (v : MinkowskiSpace) : PoincareCover := (v, 1)

private theorem trans_testFn_apply_aux (v : MinkowskiSpace) (f : SchwartzSpace4)
    (x : PauliJordan.Position) :
    poincareActTestFn (transCover v) f x = f (x - WithLp.toLp 2 v) := by
  rw [poincareActTestFn_eq_inverse]
  congr 1
  apply WithLp.ofLp_injective 2
  change ((sl2c_to_lorentz (1 : SL2C))⁻¹).val.mulVec (WithLp.ofLp x - v) = WithLp.ofLp x - v
  rw [map_one, inv_one, RestrictedLorentzGroup.one_val, Matrix.one_mulVec]

private theorem inner_wedgeWeylState_segalUnitary (m : ℝ) (hm : 0 < m)
    (f g : SchwartzSpace4) (t : ℝ) :
    inner ℂ (wedgeWeylState m hm f)
        (((segalUnitaryGroup (massShellRestriction m hm g)).U t).toClm (wedgeWeylState m hm f)) =
      Complex.exp (Complex.I * ((2 * t *
          (inner ℂ (massShellRestriction m hm f) (massShellRestriction m hm g)).im : ℝ) : ℂ)) *
        inner ℂ (vacuum (OneParticleSpace m hm))
          (((segalUnitaryGroup (massShellRestriction m hm g)).U t).toClm
            (vacuum (OneParticleSpace m hm))) := by
  let u : OneParticleSpace m hm := massShellRestriction m hm f
  let v : OneParticleSpace m hm := massShellRestriction m hm g
  have hvac : inner ℂ (vacuum (OneParticleSpace m hm))
      (((segalUnitaryGroup v).U t).toClm (vacuum (OneParticleSpace m hm))) =
      Complex.exp ((-(t ^ 2 / 2 * ‖v‖ ^ 2) : ℝ)) := by
    rw [← expVec_zero, segalUnitaryGroup_expVec, inner_smul_right, inner_expVec]
    simp only [inner_zero_left, inner_zero_right, mul_zero, add_zero, Complex.exp_zero, mul_one]
  rw [hvac, wedgeWeylState_eq_expVec m hm f]
  change inner ℂ
      (Complex.exp ((-(‖u‖ ^ 2 / 2) : ℝ)) • expVec (Complex.I • u))
      (((segalUnitaryGroup v).U t).toClm
        (Complex.exp ((-(‖u‖ ^ 2 / 2) : ℝ)) • expVec (Complex.I • u))) = _
  rw [map_smul, segalUnitaryGroup_expVec, smul_smul, inner_smul_left, inner_smul_right,
    inner_expVec, ← Complex.exp_conj, Complex.conj_ofReal, ← mul_assoc, ← mul_assoc,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have h1 : inner ℂ (Complex.I • u) (Complex.I • u + (Complex.I * (t : ℂ)) • v) =
      ((‖u‖ ^ 2 : ℝ) : ℂ) + (t : ℂ) * inner ℂ u v := by
    rw [inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    simp only [Complex.conj_I]
    linear_combination -((‖u‖ : ℂ) ^ 2 + (t : ℂ) * inner ℂ u v) * Complex.I_sq
  have h2 : Complex.I * (t : ℂ) * inner ℂ v (Complex.I • u) =
      -((t : ℂ) * (starRingEnd ℂ) (inner ℂ u v)) := by
    rw [inner_smul_right, ← inner_conj_symm v u]
    linear_combination (t : ℂ) * (starRingEnd ℂ) (inner ℂ u v) * Complex.I_sq
  have him : inner ℂ u v - (starRingEnd ℂ) (inner ℂ u v) =
      Complex.I * ((2 * (inner ℂ u v).im : ℝ) : ℂ) := by
    have hc := Complex.sub_conj (inner ℂ u v)
    push_cast at hc ⊢
    linear_combination hc
  rw [h1, h2]
  change ((-(‖u‖ ^ 2 / 2) : ℝ) : ℂ) + ((-(‖u‖ ^ 2 / 2) : ℝ) : ℂ) +
      (((-(t ^ 2 / 2 * ‖v‖ ^ 2) : ℝ) : ℂ) + -((t : ℂ) * (starRingEnd ℂ) (inner ℂ u v))) +
      (((‖u‖ ^ 2 : ℝ) : ℂ) + (t : ℂ) * inner ℂ u v) =
    Complex.I * ((2 * t * (inner ℂ u v).im : ℝ) : ℂ) + ((-(t ^ 2 / 2 * ‖v‖ ^ 2) : ℝ) : ℂ)
  push_cast at him ⊢
  linear_combination (t : ℂ) * him

private theorem coherent_araki_pos_of_noncommuting_in_region (m : ℝ) (hm : 0 < m)
    {O : Set MinkowskiSpace} (hO : IsOpen O) (hOne : O.Nonempty)
    (hObdd : Bornology.IsBounded O) (f g : SchwartzSpace4)
    (hgO : Function.support (g : PauliJordan.Position → ℝ) ⊆ WithLp.ofLp ⁻¹' O)
    (him : 0 < (inner ℂ (massShellRestriction m hm f) (massShellRestriction m hm g)).im) :
    0 < arakiRelativeEntropy (boundedRegionCoherentRelativeData m hm O hO hOne hObdd f) := by
  rw [pos_iff_ne_zero]
  intro hz
  have hst := (arakiRelativeEntropy_eq_zero_iff _).mp hz
  let t : ℝ := Real.pi / (2 * (inner ℂ (massShellRestriction m hm f)
    (massShellRestriction m hm g)).im)
  let A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm :=
    ((segalUnitaryGroup (massShellRestriction m hm g)).U t).toClm
  have hA : A ∈ regionVN m hm O :=
    le_bicommutantVN _ (FreeScalarLocalAlgebras.generator_mem m hm (WithLp.ofLp ⁻¹' O) g hgO t)
  have heq : inner ℂ (wedgeWeylState m hm f)
      (((segalUnitaryGroup (massShellRestriction m hm g)).U t).toClm (wedgeWeylState m hm f)) =
      inner ℂ (vacuum (OneParticleSpace m hm))
        (((segalUnitaryGroup (massShellRestriction m hm g)).U t).toClm
          (vacuum (OneParticleSpace m hm))) := hst A hA
  have heq' := (inner_wedgeWeylState_segalUnitary m hm f g t).symm.trans heq
  have hpi : 2 * t * (inner ℂ (massShellRestriction m hm f)
      (massShellRestriction m hm g)).im = Real.pi := by
    dsimp only [t]
    field_simp [him.ne']
  rw [hpi, show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
    Complex.exp_pi_mul_I] at heq'
  have hvac_ne : inner ℂ (vacuum (OneParticleSpace m hm))
      (((segalUnitaryGroup (massShellRestriction m hm g)).U t).toClm
        (vacuum (OneParticleSpace m hm))) ≠ 0 := by
    rw [← expVec_zero, segalUnitaryGroup_expVec, inner_smul_right, inner_expVec]
    simp only [inner_zero_left, inner_zero_right, mul_zero, add_zero, Complex.exp_zero, mul_one]
    exact Complex.exp_ne_zero _
  have h2 : (2 : ℂ) * inner ℂ (vacuum (OneParticleSpace m hm))
      (((segalUnitaryGroup (massShellRestriction m hm g)).U t).toClm
        (vacuum (OneParticleSpace m hm))) = 0 := by
    linear_combination -heq'
  exact hvac_ne ((mul_eq_zero.mp h2).resolve_left two_ne_zero)

private theorem trans_support_subset_ball (v : MinkowskiSpace) (f : SchwartzSpace4)
    {Rf R : ℝ} (hRf : tsupport (f : PauliJordan.Position → ℝ) ⊆ Metric.closedBall 0 Rf)
    (hR : Rf < R) :
    Function.support (poincareActTestFn (transCover v) f : PauliJordan.Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' Metric.ball v R := by
  intro x hx
  rw [Function.mem_support, trans_testFn_apply_aux] at hx
  have hball := hRf (subset_tsupport _ hx)
  rw [Metric.mem_closedBall, dist_zero_right] at hball
  change dist (WithLp.ofLp x) v < R
  rw [dist_eq_norm]
  have hle : ‖WithLp.ofLp x - v‖ ≤ Rf := by
    rw [pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg _) hball)]
    intro j
    have h1 := (PiLp.norm_apply_le (p := (2 : ENNReal)) (x - WithLp.toLp 2 v) j).trans hball
    change |(WithLp.ofLp x - v) j| ≤ Rf
    simpa only [Real.norm_eq_abs, WithLp.ofLp_sub, WithLp.ofLp_toLp] using h1
  exact lt_of_le_of_lt hle hR

theorem bounded_region_reeh_schlieder_witness :
    let O := wedgeExhaustion 0
    IsOpen O ∧ O.Nonempty ∧ Bornology.IsBounded O ∧
    O ⊆ rightRindlerWedge ∧ O ≠ rightRindlerWedge ∧
    Dense {h : ScalarFockSpace 1 one_pos |
      ∃ a : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos,
        a ∈ regionVN 1 one_pos O ∧ a (vacuum (OneParticleSpace 1 one_pos)) = h} ∧
    (∀ a : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos,
      a ∈ regionVN 1 one_pos O → a (vacuum (OneParticleSpace 1 one_pos)) = 0 → a = 0) := by
  have hne : wedgeExhaustion 0 ≠ rightRindlerWedge := by
    intro heq
    have hmem : (![0, 3, 0, 0] : MinkowskiSpace) ∈ rightRindlerWedge := by
      change |(![0, 3, 0, 0] : MinkowskiSpace) 0| < (![0, 3, 0, 0] : MinkowskiSpace) 1
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← heq] at hmem
    have hball : ‖(![0, 3, 0, 0] : MinkowskiSpace)‖ < (0 : ℕ) + 2 := by
      simpa [wedgeExhaustion, Metric.mem_ball, dist_zero_right] using hmem.2
    have hge : (3 : ℝ) ≤ ‖(![0, 3, 0, 0] : MinkowskiSpace)‖ := by
      have := norm_le_pi_norm (![0, 3, 0, 0] : MinkowskiSpace) 1
      simpa [Matrix.cons_val_one] using this
    norm_num at hball
    linarith
  exact ⟨wedgeExhaustion_open 0, wedgeExhaustion_nonempty 0, wedgeExhaustion_bounded 0,
    Set.inter_subset_left, hne,
    regionVN_vacuum_cyclic 1 one_pos (wedgeExhaustion_open 0) (wedgeExhaustion_nonempty 0),
    regionVN_vacuum_separating_of_bounded 1 one_pos (wedgeExhaustion_bounded 0)⟩

theorem bounded_region_coherent_nonzero_and_exhaustion_witness :
    ∃ (O : Set MinkowskiSpace) (hO : IsOpen O) (hOne : O.Nonempty)
      (hObdd : Bornology.IsBounded O) (f : SchwartzSpace4),
      O ⊆ rightRindlerWedge ∧
      Function.support (f : PauliJordan.Position → ℝ) ⊆ WithLp.ofLp ⁻¹' O ∧
      0 < arakiRelativeEntropy (boundedRegionCoherentRelativeData 1 one_pos O hO hOne hObdd f) ∧
      arakiRelativeEntropy (boundedRegionCoherentRelativeData 1 one_pos O hO hOne hObdd f) ≤
        arakiRelativeEntropy (shiftedWedgeCutRelativeData 1 one_pos 0 f) ∧
      arakiRelativeEntropy (shiftedWedgeCutRelativeData 1 one_pos 0 f) < ⊤ ∧
      Tendsto (fun n => arakiRelativeEntropy
          (boundedRegionCoherentRelativeData 1 one_pos (wedgeExhaustion n)
            (wedgeExhaustion_open n) (wedgeExhaustion_nonempty n)
            (wedgeExhaustion_bounded n) f))
        atTop (𝓝 (arakiRelativeEntropy (shiftedWedgeCutRelativeData 1 one_pos 0 f))) := by
  obtain ⟨f, g, hsf, hsg, -, -, -, him, -⟩ :=
    PhysProof.FreeScalarTimelikeNoncommutation.exists_disjoint_timelike_noncommuting 1 one_pos
  obtain ⟨Rf, hRf⟩ := hsf.isCompact.isBounded.subset_closedBall (0 : PauliJordan.Position)
  obtain ⟨Rg, hRg⟩ := hsg.isCompact.isBounded.subset_closedBall (0 : PauliJordan.Position)
  let R : ℝ := max (max Rf Rg) 0 + 2
  have hRpos : 0 < R := by dsimp [R]; positivity
  let shift : MinkowskiSpace := ![0, 4 * R, 0, 0]
  let f' : SchwartzSpace4 := poincareActTestFn (transCover shift) f
  let g' : SchwartzSpace4 := poincareActTestFn (transCover shift) g
  let O : Set MinkowskiSpace := Metric.ball shift R
  have hO : IsOpen O := Metric.isOpen_ball
  have hOne : O.Nonempty := ⟨shift, Metric.mem_ball_self hRpos⟩
  have hObdd : Bornology.IsBounded O := Metric.isBounded_ball
  have hOW : O ⊆ rightRindlerWedge := by
    intro x hx
    have hlt : ‖x - shift‖ < R := by simpa [O, Metric.mem_ball, dist_eq_norm] using hx
    have h0 : |x 0| < R := by
      have := (norm_le_pi_norm (x - shift) 0).trans_lt hlt
      simpa [shift] using this
    have h1 : |x 1 - 4 * R| < R := by
      have := (norm_le_pi_norm (x - shift) 1).trans_lt hlt
      simpa [shift] using this
    change |x 0| < x 1
    linarith [(abs_lt.mp h1).1]
  have hfO : Function.support (f' : PauliJordan.Position → ℝ) ⊆ WithLp.ofLp ⁻¹' O :=
    trans_support_subset_ball shift f hRf
      (by dsimp [R]; linarith [le_max_left Rf Rg, le_max_left (max Rf Rg) 0])
  have hgO : Function.support (g' : PauliJordan.Position → ℝ) ⊆ WithLp.ofLp ⁻¹' O :=
    trans_support_subset_ball shift g hRg
      (by dsimp [R]; linarith [le_max_right Rf Rg, le_max_left (max Rf Rg) 0])
  have him' : 0 < (inner ℂ (massShellRestriction 1 one_pos f')
      (massShellRestriction 1 one_pos g')).im := by
    dsimp only [f', g']
    rw [← poincareOneParticle_restriction, ← poincareOneParticle_restriction,
      (poincareOneParticle 1 one_pos (transCover shift)).inner_map_map]
    exact him
  have hpos := coherent_araki_pos_of_noncommuting_in_region 1 one_pos hO hOne hObdd f' g' hgO him'
  have hle :=
    (bounded_region_coherent_arakiRelativeEntropy_le_wedge 1 one_pos hO hOne hObdd hOW f').1
  have hfin := (shifted_wedge_cut_coherent_arakiRelativeEntropy 1 one_pos 0 f').2.2
  have htend := (bounded_region_coherent_arakiRelativeEntropy_tendsto_wedge 1 one_pos
    wedgeExhaustion wedgeExhaustion_open wedgeExhaustion_nonempty wedgeExhaustion_bounded
    wedgeExhaustion_mono wedgeExhaustion_iUnion f').2.2.1
  exact ⟨O, hO, hOne, hObdd, f', hOW, hfO, hpos, hle, hfin, htend⟩

theorem bounded_region_causalComplement_zero_vs_wedge_pos_witness :
    ∃ (O : Set MinkowskiSpace) (hO : IsOpen O) (hOne : O.Nonempty)
      (hObdd : Bornology.IsBounded O) (f : SchwartzSpace4),
      O ⊆ rightRindlerWedge ∧
      Function.support (f : PauliJordan.Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge ∧
      Function.support (f : PauliJordan.Position → ℝ) ⊆ WithLp.ofLp ⁻¹' causalComplement O ∧
      arakiRelativeEntropy (boundedRegionCoherentRelativeData 1 one_pos O hO hOne hObdd f) = 0 ∧
      0 < arakiRelativeEntropy (shiftedWedgeCutRelativeData 1 one_pos 0 f) ∧
      arakiRelativeEntropy (shiftedWedgeCutRelativeData 1 one_pos 0 f) < ⊤ ∧
      Tendsto (fun n => arakiRelativeEntropy
          (boundedRegionCoherentRelativeData 1 one_pos (wedgeExhaustion n)
            (wedgeExhaustion_open n) (wedgeExhaustion_nonempty n)
            (wedgeExhaustion_bounded n) f))
        atTop (𝓝 (arakiRelativeEntropy (shiftedWedgeCutRelativeData 1 one_pos 0 f))) := by
  obtain ⟨f, _, hsf, -, -, -, -, him, -⟩ :=
    PhysProof.FreeScalarTimelikeNoncommutation.exists_disjoint_timelike_noncommuting 1 one_pos
  obtain ⟨Rf, hRf⟩ := hsf.isCompact.isBounded.subset_closedBall (0 : PauliJordan.Position)
  let R : ℝ := max Rf 0 + 2
  have hRpos : 0 < R := by dsimp [R]; positivity
  let shift : MinkowskiSpace := ![0, 6 * R, 0, 0]
  let f' : SchwartzSpace4 := poincareActTestFn (transCover shift) f
  let O : Set MinkowskiSpace := Metric.ball (![0, 2 * R, 0, 0] : MinkowskiSpace) R
  have hO : IsOpen O := Metric.isOpen_ball
  have hOne : O.Nonempty := ⟨![0, 2 * R, 0, 0], Metric.mem_ball_self hRpos⟩
  have hObdd : Bornology.IsBounded O := Metric.isBounded_ball
  have hOW : O ⊆ rightRindlerWedge := by
    intro x hx
    have hlt : ‖x - ![0, 2 * R, 0, 0]‖ < R := by simpa [O, Metric.mem_ball, dist_eq_norm] using hx
    have h0 : |x 0| < R := by
      have := (norm_le_pi_norm (x - ![0, 2 * R, 0, 0]) 0).trans_lt hlt
      simpa using this
    have h1 : |x 1 - 2 * R| < R := by
      have := (norm_le_pi_norm (x - ![0, 2 * R, 0, 0]) 1).trans_lt hlt
      simpa using this
    change |x 0| < x 1
    linarith [(abs_lt.mp h1).1]
  have hfV : Function.support (f' : PauliJordan.Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' Metric.ball shift R :=
    trans_support_subset_ball shift f hRf (by dsimp [R]; linarith [le_max_left Rf 0])
  have hfW : Function.support (f' : PauliJordan.Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' rightRindlerWedge := by
    intro x hx
    have hlt : ‖WithLp.ofLp x - shift‖ < R := by
      simpa [Metric.mem_ball, dist_eq_norm] using hfV hx
    have h0 : |x 0| < R := by
      have := (norm_le_pi_norm (WithLp.ofLp x - shift) 0).trans_lt hlt
      simpa [shift] using this
    have h1 : |x 1 - 6 * R| < R := by
      have := (norm_le_pi_norm (WithLp.ofLp x - shift) 1).trans_lt hlt
      simpa [shift] using this
    change |x 0| < x 1
    linarith [(abs_lt.mp h1).1]
  have hfC : Function.support (f' : PauliJordan.Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' causalComplement O := by
    intro x hx y hy
    have hxlt : ‖WithLp.ofLp x - shift‖ < R := by
      simpa [Metric.mem_ball, dist_eq_norm] using hfV hx
    have hylt : ‖y - ![0, 2 * R, 0, 0]‖ < R := by simpa [O, Metric.mem_ball, dist_eq_norm] using hy
    have hx0 : |x 0| < R := by
      have := (norm_le_pi_norm (WithLp.ofLp x - shift) 0).trans_lt hxlt
      simpa [shift] using this
    have hx1 : |x 1 - 6 * R| < R := by
      have := (norm_le_pi_norm (WithLp.ofLp x - shift) 1).trans_lt hxlt
      simpa [shift] using this
    have hy0 : |y 0| < R := by
      have := (norm_le_pi_norm (y - ![0, 2 * R, 0, 0]) 0).trans_lt hylt
      simpa using this
    have hy1 : |y 1 - 2 * R| < R := by
      have := (norm_le_pi_norm (y - ![0, 2 * R, 0, 0]) 1).trans_lt hylt
      simpa using this
    have ht : |x 0 - y 0| < 2 * R := by
      have htri : |x 0 - y 0| ≤ |x 0| + |y 0| := abs_sub (x 0) (y 0)
      linarith
    have ht_sq : (x 0 - y 0) ^ 2 < (2 * R) ^ 2 := by
      rw [← sq_abs (x 0 - y 0)]
      exact sq_lt_sq' (by linarith [abs_nonneg (x 0 - y 0)]) ht
    have hs : 2 * R < x 1 - y 1 := by
      linarith [(abs_lt.mp hx1).1, (abs_lt.mp hy1).2]
    have hs_sq : (2 * R) ^ 2 < (x 1 - y 1) ^ 2 := by nlinarith
    change 0 < lorentzInner (WithLp.ofLp x - y) (WithLp.ofLp x - y)
    rw [lorentzInner_self_eq]
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg (x 2 - y 2), sq_nonneg (x 3 - y 3)]
  have hzero := bounded_region_coherent_arakiRelativeEntropy_eq_zero_of_causalComplement
    1 one_pos hO hOne hObdd f' hfC
  have hfne : massShellRestriction 1 one_pos f' ≠ 0 := by
    dsimp only [f']
    rw [← poincareOneParticle_restriction]
    intro h0
    have hf0 : massShellRestriction 1 one_pos f = 0 := by
      apply (poincareOneParticle 1 one_pos (transCover shift)).injective
      simpa only [map_zero] using h0
    rw [hf0, inner_zero_left, Complex.zero_im] at him
    exact lt_irrefl 0 him
  have hpos_W : 0 < arakiRelativeEntropy (shiftedWedgeCutRelativeData 1 one_pos 0 f') := by
    have hM : (shiftedWedgeCutRelativeData 1 one_pos 0 f').M =
        (wedgeWeylRelativeData 1 one_pos f' hfW).M := by
      change shiftedWedgeVN 1 one_pos 0 = wedgeVN 1 one_pos
      rw [shiftedWedgeVN, shiftedRindlerWedge_zero, wedgeVN]
    have hsame : arakiRelativeEntropy (shiftedWedgeCutRelativeData 1 one_pos 0 f') =
        arakiRelativeEntropy (wedgeWeylRelativeData 1 one_pos f' hfW) :=
      arakiRelativeEntropy_eq_of_same_data hM rfl rfl
    rw [hsame, pos_iff_ne_zero]
    intro hz
    exact hfne ((wedge_coherent_arakiRelativeEntropy 1 one_pos f' hfW).2.2.2.2.1.mp hz)
  have hfin := (shifted_wedge_cut_coherent_arakiRelativeEntropy 1 one_pos 0 f').2.2
  have htend := (bounded_region_coherent_arakiRelativeEntropy_tendsto_wedge 1 one_pos
    wedgeExhaustion wedgeExhaustion_open wedgeExhaustion_nonempty wedgeExhaustion_bounded
    wedgeExhaustion_mono wedgeExhaustion_iUnion f').2.2.1
  exact ⟨O, hO, hOne, hObdd, f', hOW, hfW, hfC, hzero, hpos_W, hfin, htend⟩

theorem bounded_region_unitary_boost_energy_witness :
    ∃ (O : Set MinkowskiSpace) (hO : IsOpen O) (hOne : O.Nonempty)
      (hObdd : Bornology.IsBounded O) (hOW : O ⊆ rightRindlerWedge)
      (u : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos)
      (huO : u ∈ regionVN 1 one_pos O) (huL : star u * u = 1) (huR : u * star u = 1)
      (hdom : u (vacuum (OneParticleSpace 1 one_pos)) ∈
        (fockBoostGroup 1 one_pos).generator.domain),
      closure O ⊆ rightRindlerWedge ∧
      u ≠ 1 ∧
      0 < arakiRelativeEntropy
        (boundedRegionUnitaryRelativeData 1 one_pos O hO hOne hObdd u huO huL huR) ∧
      arakiRelativeEntropy
        (boundedRegionUnitaryRelativeData 1 one_pos O hO hOne hObdd u huO huL huR) ≤
        ENNReal.ofReal (-(inner ℂ (u (vacuum (OneParticleSpace 1 one_pos)))
          ((fockBoostGroup 1 one_pos).generator.toFun
            ⟨u (vacuum (OneParticleSpace 1 one_pos)), hdom⟩)).re) ∧
      arakiRelativeEntropy
        (wedgeUnitaryRelativeData 1 one_pos u
          (bicommutantVN_regionAlgebra_mono 1 one_pos hOW huO) huL huR) < ⊤ := by
  obtain ⟨f, g, hsf, hsg, -, -, -, him, -⟩ :=
    PhysProof.FreeScalarTimelikeNoncommutation.exists_disjoint_timelike_noncommuting 1 one_pos
  obtain ⟨Rf, hRf⟩ := hsf.isCompact.isBounded.subset_closedBall (0 : PauliJordan.Position)
  obtain ⟨Rg, hRg⟩ := hsg.isCompact.isBounded.subset_closedBall (0 : PauliJordan.Position)
  let R : ℝ := max (max Rf Rg) 0 + 2
  have hRpos : 0 < R := by dsimp [R]; positivity
  let shift : MinkowskiSpace := ![0, 4 * R, 0, 0]
  let f' : SchwartzSpace4 := poincareActTestFn (transCover shift) f
  let g' : SchwartzSpace4 := poincareActTestFn (transCover shift) g
  let O : Set MinkowskiSpace := Metric.ball shift R
  have hO : IsOpen O := Metric.isOpen_ball
  have hOne : O.Nonempty := ⟨shift, Metric.mem_ball_self hRpos⟩
  have hObdd : Bornology.IsBounded O := Metric.isBounded_ball
  have hcl : closure O ⊆ rightRindlerWedge := by
    intro x hx
    have hle : ‖x - shift‖ ≤ R := by
      have hcb := Metric.closure_ball_subset_closedBall (x := shift) (ε := R) hx
      simpa [Metric.mem_closedBall, dist_eq_norm] using hcb
    have h0 : |x 0| ≤ R := by
      have := (norm_le_pi_norm (x - shift) 0).trans hle
      simpa [shift] using this
    have h1 : |x 1 - 4 * R| ≤ R := by
      have := (norm_le_pi_norm (x - shift) 1).trans hle
      simpa [shift] using this
    change |x 0| < x 1
    linarith [(abs_le.mp h1).1]
  have hOW : O ⊆ rightRindlerWedge := subset_closure.trans hcl
  have hfO : Function.support (f' : PauliJordan.Position → ℝ) ⊆ WithLp.ofLp ⁻¹' O :=
    trans_support_subset_ball shift f hRf
      (by dsimp [R]; linarith [le_max_left Rf Rg, le_max_left (max Rf Rg) 0])
  have hgO : Function.support (g' : PauliJordan.Position → ℝ) ⊆ WithLp.ofLp ⁻¹' O :=
    trans_support_subset_ball shift g hRg
      (by dsimp [R]; linarith [le_max_right Rf Rg, le_max_left (max Rf Rg) 0])
  have him' : 0 < (inner ℂ (massShellRestriction 1 one_pos f')
      (massShellRestriction 1 one_pos g')).im := by
    dsimp only [f', g']
    rw [← poincareOneParticle_restriction, ← poincareOneParticle_restriction,
      (poincareOneParticle 1 one_pos (transCover shift)).inner_map_map]
    exact him
  let u : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos :=
    wedgeWeylUnitary 1 one_pos f'
  have huO : u ∈ regionVN 1 one_pos O :=
    le_bicommutantVN _
      (FreeScalarLocalAlgebras.generator_mem 1 one_pos (WithLp.ofLp ⁻¹' O) f' hfO 1)
  have huL : star u * u = 1 := wedgeWeylUnitary_star_mul 1 one_pos f'
  have huR : u * star u = 1 := wedgeWeylUnitary_mul_star 1 one_pos f'
  obtain ⟨hdom, _, _⟩ := wedgeWeylState_mem_boostGenerator_domain 1 one_pos f'
  have hsame_O : arakiRelativeEntropy
      (boundedRegionUnitaryRelativeData 1 one_pos O hO hOne hObdd u huO huL huR) =
      arakiRelativeEntropy (boundedRegionCoherentRelativeData 1 one_pos O hO hOne hObdd f') :=
    arakiRelativeEntropy_eq_of_same_data rfl rfl rfl
  have hpos_O : 0 < arakiRelativeEntropy
      (boundedRegionUnitaryRelativeData 1 one_pos O hO hOne hObdd u huO huL huR) := by
    rw [hsame_O]
    exact coherent_araki_pos_of_noncommuting_in_region 1 one_pos hO hOne hObdd f' g' hgO him'
  have hune : u ≠ 1 := by
    intro h1
    have h0 : arakiRelativeEntropy
        (boundedRegionUnitaryRelativeData 1 one_pos O hO hOne hObdd u huO huL huR) = 0 := by
      rw [arakiRelativeEntropy_eq_zero_iff]
      intro a _
      change inner ℂ (u (vacuum (OneParticleSpace 1 one_pos)))
          (a (u (vacuum (OneParticleSpace 1 one_pos)))) =
        inner ℂ (vacuum (OneParticleSpace 1 one_pos)) (a (vacuum (OneParticleSpace 1 one_pos)))
      rw [h1]
      rfl
    exact hpos_O.ne' h0
  obtain ⟨_, _, hle_E, _⟩ :=
    bounded_region_unitary_arakiRelativeEntropy_le_boost_energy 1 one_pos hO hOne hObdd hOW
      u huO huL huR hdom
  obtain ⟨_, _, hfin_W⟩ :=
    wedge_unitary_arakiRelativeEntropy_eq_boost_energy 1 one_pos u
      (bicommutantVN_regionAlgebra_mono 1 one_pos hOW huO) huL huR hdom
  exact ⟨O, hO, hOne, hObdd, hOW, u, huO, huL, huR, hdom, hcl, hune, hpos_O, hle_E, hfin_W⟩

private def blaschkeCoeff (n : ℕ) : ℝ :=
  if n = 0 then -(1 / 2 : ℝ) else (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n - 1)

private theorem abs_blaschkeCoeff_le (n : ℕ) :
    |blaschkeCoeff n| ≤ 2 * (1 / 2 : ℝ) ^ n := by
  cases n with
  | zero =>
    norm_num [blaschkeCoeff]
  | succ k =>
    simp only [blaschkeCoeff, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_succ']
    rw [abs_of_nonneg (by positivity)]
    have hp : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
    nlinarith

private theorem hasSum_abs_blaschkeCoeff :
    HasSum (fun n : ℕ => |blaschkeCoeff n|) 2 := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, blaschkeCoeff, ↓reduceIte]
  have hgeom : HasSum (fun k : ℕ => (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) (3 / 2 : ℝ) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      (3 / 4 : ℝ)
    convert h using 1
    norm_num
  have hcongr : (fun k : ℕ => |if k + 1 = 0 then -(1 / 2 : ℝ)
      else (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 1 - 1)|) =
      fun k : ℕ => (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
    funext k
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    exact abs_of_nonneg (by positivity)
  rw [hcongr]
  convert hgeom using 1
  norm_num

private theorem hasSum_alt_sq_blaschkeCoeff :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n * (blaschkeCoeff n) ^ 2) (-(1 / 5 : ℝ)) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, pow_zero, one_mul, blaschkeCoeff, ↓reduceIte]
  have hgeom : HasSum (fun k : ℕ => -(9 / 16 : ℝ) * (-(1 / 4 : ℝ)) ^ k) (-(9 / 20 : ℝ)) := by
    have h := (hasSum_geometric_of_abs_lt_one
      (show |-(1 / 4 : ℝ)| < 1 by norm_num)).mul_left (-(9 / 16 : ℝ))
    convert h using 1
    norm_num
  have hcongr : (fun k : ℕ => (-1 : ℝ) ^ (k + 1) *
      (if k + 1 = 0 then -(1 / 2 : ℝ) else (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 1 - 1)) ^ 2) =
      fun k : ℕ => -(9 / 16 : ℝ) * (-(1 / 4 : ℝ)) ^ k := by
    funext k
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      pow_succ, mul_pow]
    have hpow : (-(1 / 4 : ℝ)) ^ k = (-1 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]
      congr 1
      norm_num
    rw [hpow]
    ring
  rw [hcongr]
  convert hgeom using 1
  norm_num

private theorem nat_sq_le_mul_three_halves_pow (n : ℕ) :
    (n : ℝ) ^ 2 ≤ 16 * (3 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k < 5
    · interval_cases k <;> norm_num
    · have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_not_lt hk
      have hstep : ((k : ℝ) + 1) ^ 2 ≤ (3 / 2 : ℝ) * (k : ℝ) ^ 2 := by nlinarith
      rw [Nat.cast_succ]
      calc ((k : ℝ) + 1) ^ 2 ≤ (3 / 2 : ℝ) * (k : ℝ) ^ 2 := hstep
        _ ≤ (3 / 2 : ℝ) * (16 * (3 / 2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 16 * (3 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ']; ring

private theorem complex_exp_sub_one_norm_le {w : ℂ} (hw : w.re ≤ 0) :
    ‖Complex.exp w - 1‖ ≤ ‖w‖ := by
  let g : ℝ → ℂ := fun s => Complex.exp ((s : ℂ) * w)
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt g (w * Complex.exp ((s : ℂ) * w)) (Set.Icc 0 1) s := fun s _ => by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * w) w s := by
      have h0 := (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const w
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using h0
    have h2 := h1.cexp
    exact (h2.congr_deriv (mul_comm _ _)).hasDerivWithinAt
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖w * Complex.exp ((s : ℂ) * w)‖ ≤ ‖w‖ := fun s hs => by
    rw [norm_mul, Complex.norm_exp]
    have hre : ((s : ℂ) * w).re = s * w.re := by simp
    rw [hre]
    have hexp : Real.exp (s * w.re) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs.1 hw)
    exact mul_le_of_le_one_right (norm_nonneg w) hexp
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (convex_Icc (0 : ℝ) 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa [g] using hmvt

private theorem complex_exp_sub_one_sub_norm_le {w : ℂ} (hw : w.re ≤ 0) :
    ‖Complex.exp w - 1 - w‖ ≤ ‖w‖ ^ 2 := by
  let g : ℝ → ℂ := fun s => Complex.exp ((s : ℂ) * w) - 1 - (s : ℂ) * w
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt g (w * (Complex.exp ((s : ℂ) * w) - 1)) (Set.Icc 0 1) s := fun s _ => by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * w) w s := by
      have h0 := (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const w
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using h0
    have h2 := (h1.cexp.sub_const 1).sub h1
    refine (h2.congr_deriv ?_).hasDerivWithinAt
    ring
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖w * (Complex.exp ((s : ℂ) * w) - 1)‖ ≤ ‖w‖ ^ 2 := fun s hs => by
    rw [norm_mul, sq]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
    have hre : ((s : ℂ) * w).re ≤ 0 := by
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using
        mul_nonpos_of_nonneg_of_nonpos hs.1 hw
    calc ‖Complex.exp ((s : ℂ) * w) - 1‖ ≤ ‖(s : ℂ) * w‖ := complex_exp_sub_one_norm_le hre
      _ = |s| * ‖w‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg hs.1]; exact hs.2)
          (norm_nonneg w)
      _ = ‖w‖ := one_mul _
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (convex_Icc (0 : ℝ) 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa [g] using hmvt

private theorem weyl_pow_vacuum_eq (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (n : ℕ) :
    (wedgeWeylUnitary m hm f ^ n) (vacuum (OneParticleSpace m hm)) =
      wedgeWeylState m hm ((n : ℝ) • f) := by
  have hpow_u : ∀ k : ℕ, (wedgeWeylUnitary m hm f ^ k) (vacuum (OneParticleSpace m hm)) =
      ((segalUnitaryGroup (massShellRestriction m hm f)).U (k : ℝ)).toClm
        (vacuum (OneParticleSpace m hm)) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, Nat.cast_zero]
      exact (segalUnitaryGroup_zero (massShellRestriction m hm f) _).symm
    | succ k ih =>
      rw [pow_succ']
      change wedgeWeylUnitary m hm f ((wedgeWeylUnitary m hm f ^ k)
        (vacuum (OneParticleSpace m hm))) = _
      rw [ih]
      change ((segalUnitaryGroup (massShellRestriction m hm f)).U 1).toClm
          (((segalUnitaryGroup (massShellRestriction m hm f)).U (k : ℝ)).toClm
            (vacuum (OneParticleSpace m hm))) = _
      rw [← segalUnitaryGroup_add, Nat.cast_succ, add_comm]
  rw [hpow_u n, ← expVec_zero, segalUnitaryGroup_expVec, wedgeWeylState_eq_expVec,
    massShellRestriction_smul]
  simp only [inner_zero_right, mul_zero, add_zero, zero_add, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, smul_smul]
  congr 1
  congr 1
  congr 1
  ring

private def poincBoost (σ : ℝ) : PoincareCover := (0, xBoost σ)

private theorem poincBoost_mul (s t : ℝ) :
    poincBoost s * poincBoost t = poincBoost (s + t) := by
  apply Prod.ext
  · change (0 : MinkowskiSpace) + lorentzAction (sl2c_to_lorentz (xBoost s)) 0 = 0
    simp [lorentzAction]
  · change xBoost s * xBoost t = xBoost (s + t)
    exact (xBoost_add s t).symm

private theorem poincBoost_zero : poincBoost 0 = 1 := by
  apply Prod.ext
  · rfl
  · exact xBoost_zero

private theorem oneParticle_xBoost_lipschitz (f : SchwartzSpace4) (t : ℝ) :
    ‖poincareOneParticle 1 one_pos (0, xBoost (-2 * Real.pi * t))
        (massShellRestriction 1 one_pos f) - massShellRestriction 1 one_pos f‖ ≤
      (2 * Real.pi * ‖massShellRestriction 1 one_pos (boostDerivTestFn f)‖) * |t| := by
  let u₁ : OneParticleSpace 1 one_pos := massShellRestriction 1 one_pos f
  let v₁ : OneParticleSpace 1 one_pos := -(massShellRestriction 1 one_pos (boostDerivTestFn f))
  let U1 : ℝ → OneParticleSpace 1 one_pos →ₗᵢ[ℂ] OneParticleSpace 1 one_pos :=
    fun σ => poincareOneParticle 1 one_pos (poincBoost σ)
  have hU1_mul (σ s : ℝ) (x : OneParticleSpace 1 one_pos) : U1 (σ + s) x = U1 σ (U1 s x) := by
    dsimp only [U1]
    rw [← poincBoost_mul, poincareOneParticle_mul]
    rfl
  have hU1_zero (x : OneParticleSpace 1 one_pos) : U1 0 x = x := by
    dsimp only [U1]
    rw [poincBoost_zero, poincareOneParticle_one]
    rfl
  have hU1_deriv (σ : ℝ) : HasDerivAt (fun r : ℝ => U1 r u₁) (U1 σ v₁) σ := by
    have h0 : HasDerivAt (fun r : ℝ => U1 r u₁) v₁ 0 :=
      hasDerivAt_poincareOneParticle_xBoost 1 one_pos f
    have hcomp : HasDerivAt (fun r : ℝ => U1 σ (U1 (r - σ) u₁)) (U1 σ v₁) σ := by
      have hlin : HasDerivAt (fun r : ℝ => r - σ) 1 σ := (hasDerivAt_id σ).sub_const σ
      have h0' : HasDerivAt (fun r : ℝ => U1 r u₁) v₁ (σ - σ) := by
        simpa only [sub_self] using h0
      have h1 : HasDerivAt (fun r : ℝ => U1 (r - σ) u₁) v₁ σ := by
        have hs := HasDerivAt.scomp (h := fun r : ℝ => r - σ) σ h0' hlin
        change HasDerivAt (fun r : ℝ => U1 (r - σ) u₁) ((1 : ℝ) • v₁) σ at hs
        rwa [one_smul] at hs
      exact ((U1 σ).toContinuousLinearMap.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt σ h1
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    dsimp only
    rw [← hU1_mul, add_sub_cancel]
  have hderiv : ∀ s : ℝ, HasDerivAt (fun τ : ℝ => U1 (-2 * Real.pi * τ) u₁)
      ((-2 * Real.pi : ℝ) • U1 (-2 * Real.pi * s) v₁) s := fun s => by
    have hlin2 : HasDerivAt (fun τ : ℝ => -2 * Real.pi * τ) (-2 * Real.pi) s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul (-2 * Real.pi)
    exact (hU1_deriv (-2 * Real.pi * s)).scomp s hlin2
  have hnorm_d : ∀ s : ℝ, ‖(-2 * Real.pi : ℝ) • U1 (-2 * Real.pi * s) v₁‖ =
      2 * Real.pi * ‖massShellRestriction 1 one_pos (boostDerivTestFn f)‖ := fun s => by
    have habs : |-2 * Real.pi| = 2 * Real.pi := by
      rw [show (-2 * Real.pi : ℝ) = -(2 * Real.pi) by ring, abs_neg, abs_of_pos (by positivity)]
    rw [norm_smul, Real.norm_eq_abs, habs, (U1 (-2 * Real.pi * s)).norm_map, norm_neg]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hderiv s).hasDerivWithinAt)
    (fun s _ => (hnorm_d s).le)
    (convex_univ : Convex ℝ (Set.univ : Set ℝ))
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
  rw [mul_zero, hU1_zero, sub_zero, Real.norm_eq_abs] at hmvt
  exact hmvt

private def blaschkeResolvent (f : SchwartzSpace4) :
    ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos :=
  ∑' n : ℕ, (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) • (wedgeWeylUnitary 1 one_pos f ^ n)

private def blaschkeUnitary (f : SchwartzSpace4) :
    ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos :=
  (wedgeWeylUnitary 1 one_pos f - (1 / 2 : ℂ) • 1) * blaschkeResolvent f

private theorem blaschkeResolvent_props (f : SchwartzSpace4) (O : Set MinkowskiSpace)
    (hf_supp : Function.support (f : PauliJordan.Position → ℝ) ⊆ WithLp.ofLp ⁻¹' O) :
    let W := wedgeWeylUnitary 1 one_pos f
    let Rop := blaschkeResolvent f
    Summable (fun n : ℕ => (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) • (W ^ n)) ∧
    Rop ∈ regionAlgebra 1 one_pos O ∧
    (1 - (1 / 2 : ℂ) • W) * Rop = 1 ∧
    Rop * (1 - (1 / 2 : ℂ) • W) = 1 := by
  let W : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos := wedgeWeylUnitary 1 one_pos f
  let Rop : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos := blaschkeResolvent f
  have hW_reg : W ∈ regionAlgebra 1 one_pos O :=
    FreeScalarLocalAlgebras.generator_mem 1 one_pos (WithLp.ofLp ⁻¹' O) f hf_supp 1
  have hW_norm : ‖W‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    exact (segalUnitaryGroup_norm (massShellRestriction 1 one_pos f) 1 x).le
  have hW_pow_norm (n : ℕ) : ‖W ^ n‖ ≤ 1 := by
    induction n with
    | zero =>
      rw [pow_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      rw [pow_succ]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        calc ‖W ^ k‖ * ‖W‖ ≤ 1 * 1 := mul_le_mul ih hW_norm (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1)
  have hsum_R_norm : Summable (fun n : ℕ => ‖(((1 / 2 : ℝ) ^ n : ℝ) : ℂ) • (W ^ n)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (hW_pow_norm n)
  have hsum_R : Summable (fun n : ℕ => (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) • (W ^ n)) :=
    hsum_R_norm.of_norm
  have hRop_reg : Rop ∈ regionAlgebra 1 one_pos O := by
    have ht : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) • (W ^ n))
        atTop (𝓝 Rop) := hsum_R.hasSum.tendsto_sum_nat
    have hmem : ∀ N : ℕ, (∑ n ∈ Finset.range N, (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) • (W ^ n)) ∈
        regionAlgebra 1 one_pos O := fun N =>
      sum_mem fun n _ => (regionAlgebra 1 one_pos O).smul_mem (pow_mem hW_reg n) _
    exact (regionAlgebra_closed 1 one_pos O).mem_of_tendsto ht (Eventually.of_forall hmem)
  have hRop_left : (1 - (1 / 2 : ℂ) • W) * Rop = 1 := by
    have hpart (N : ℕ) : (1 - (1 / 2 : ℂ) • W) *
        (∑ n ∈ Finset.range N, (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) • (W ^ n)) =
        1 - (((1 / 2 : ℝ) ^ N : ℝ) : ℂ) • (W ^ N) := by
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, smul_mul_assoc, mul_smul_comm,
          smul_smul, ← pow_succ']
        have hc : (1 / 2 : ℂ) * (((1 / 2 : ℝ) ^ k : ℝ) : ℂ) =
            (((1 / 2 : ℝ) ^ (k + 1) : ℝ) : ℂ) := by
          push_cast [pow_succ']
          rfl
        rw [hc]
        abel
    have ht1 : Tendsto (fun N : ℕ => (1 - (1 / 2 : ℂ) • W) *
        (∑ n ∈ Finset.range N, (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) • (W ^ n)))
        atTop (𝓝 ((1 - (1 / 2 : ℂ) • W) * Rop)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto.comp hsum_R.hasSum.tendsto_sum_nat
    have ht2 : Tendsto
        (fun N : ℕ => (1 : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos) -
          (((1 / 2 : ℝ) ^ N : ℝ) : ℂ) • (W ^ N))
        atTop (𝓝 1) := by
      have h0 : Tendsto (fun N : ℕ => (((1 / 2 : ℝ) ^ N : ℝ) : ℂ) • (W ^ N)) atTop (𝓝 0) :=
        squeeze_zero_norm (fun N => by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (hW_pow_norm N))
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    exact tendsto_nhds_unique (ht1.congr hpart) ht2
  have hRop_right : Rop * (1 - (1 / 2 : ℂ) • W) = 1 := by
    have hcomm_W : W * Rop = Rop * W := by
      have ht1 : Tendsto (fun N => W * ∑ n ∈ Finset.range N, (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) • (W ^ n))
          atTop (𝓝 (W * Rop)) :=
        (continuous_const.mul continuous_id).continuousAt.tendsto.comp hsum_R.hasSum.tendsto_sum_nat
      have ht2 : Tendsto
          (fun N => (∑ n ∈ Finset.range N, (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) • (W ^ n)) * W)
          atTop (𝓝 (Rop * W)) :=
        (continuous_id.mul continuous_const).continuousAt.tendsto.comp hsum_R.hasSum.tendsto_sum_nat
      refine tendsto_nhds_unique ht1 (ht2.congr fun N => ?_)
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, ← pow_succ, ← pow_succ']
    calc Rop * (1 - (1 / 2 : ℂ) • W) = Rop - (1 / 2 : ℂ) • (Rop * W) := by
            rw [mul_sub, mul_one, mul_smul_comm]
      _ = Rop - (1 / 2 : ℂ) • (W * Rop) := by rw [hcomm_W]
      _ = (1 - (1 / 2 : ℂ) • W) * Rop := by rw [sub_mul, one_mul, smul_mul_assoc]
      _ = 1 := hRop_left
  exact ⟨hsum_R, hRop_reg, hRop_left, hRop_right⟩

private theorem blaschkeUnitary_props (f : SchwartzSpace4) (O : Set MinkowskiSpace)
    (hf_supp : Function.support (f : PauliJordan.Position → ℝ) ⊆ WithLp.ofLp ⁻¹' O) :
    blaschkeUnitary f ∈ regionVN 1 one_pos O ∧
    star (blaschkeUnitary f) * blaschkeUnitary f = 1 ∧
    blaschkeUnitary f * star (blaschkeUnitary f) = 1 ∧
    HasSum (fun n : ℕ => (blaschkeCoeff n : ℂ) • wedgeWeylState 1 one_pos ((n : ℝ) • f))
      (blaschkeUnitary f (vacuum (OneParticleSpace 1 one_pos))) := by
  let Ω : ScalarFockSpace 1 one_pos := vacuum (OneParticleSpace 1 one_pos)
  let W : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos := wedgeWeylUnitary 1 one_pos f
  let Rop : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos := blaschkeResolvent f
  let u : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos := blaschkeUnitary f
  have hW_reg : W ∈ regionAlgebra 1 one_pos O :=
    FreeScalarLocalAlgebras.generator_mem 1 one_pos (WithLp.ofLp ⁻¹' O) f hf_supp 1
  have hWL : star W * W = 1 := wedgeWeylUnitary_star_mul 1 one_pos f
  have hWR : W * star W = 1 := wedgeWeylUnitary_mul_star 1 one_pos f
  obtain ⟨hsum_R, hRop_reg, hRop_left, hRop_right⟩ := blaschkeResolvent_props f O hf_supp
  have hu_reg : u ∈ regionAlgebra 1 one_pos O :=
    mul_mem (sub_mem hW_reg ((regionAlgebra 1 one_pos O).smul_mem (one_mem _) _)) hRop_reg
  have huO : u ∈ regionVN 1 one_pos O := le_bicommutantVN _ hu_reg
  have hstarR_left : star Rop * (1 - (1 / 2 : ℂ) • star W) = 1 := by
    have h := congrArg star hRop_left
    simp only [star_mul, star_sub, star_one, star_smul, Complex.star_def, map_div₀, map_one,
      map_ofNat] at h
    exact h
  have hstarR_right : (1 - (1 / 2 : ℂ) • star W) * star Rop = 1 := by
    have h := congrArg star hRop_right
    simp only [star_mul, star_sub, star_one, star_smul, Complex.star_def, map_div₀, map_one,
      map_ofNat] at h
    exact h
  have hcomm_starW_Rop : star W * Rop = Rop * star W := by
    have hcomm_base : star W * (1 - (1 / 2 : ℂ) • W) = (1 - (1 / 2 : ℂ) • W) * star W := by
      rw [mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, hWL, hWR]
    calc star W * Rop = (Rop * (1 - (1 / 2 : ℂ) • W)) * (star W * Rop) := by
            rw [hRop_right, one_mul]
      _ = Rop * ((1 - (1 / 2 : ℂ) • W) * star W) * Rop := by simp only [mul_assoc]
      _ = Rop * (star W * (1 - (1 / 2 : ℂ) • W)) * Rop := by rw [← hcomm_base]
      _ = Rop * star W * ((1 - (1 / 2 : ℂ) • W) * Rop) := by simp only [mul_assoc]
      _ = Rop * star W := by rw [hRop_left, mul_one]
  have hu_def : u = (W - (1 / 2 : ℂ) • 1) * Rop := rfl
  have huL : star u * u = 1 := by
    have hfac1 : W - (1 / 2 : ℂ) • 1 = (1 - (1 / 2 : ℂ) • star W) * W := by
      rw [sub_mul, one_mul, smul_mul_assoc, hWL]
    have hfac2 : star W - (1 / 2 : ℂ) • 1 = star W * (1 - (1 / 2 : ℂ) • W) := by
      rw [mul_sub, mul_one, mul_smul_comm, hWL]
    have hcomm_fac : (1 - (1 / 2 : ℂ) • W) * (1 - (1 / 2 : ℂ) • star W) =
        (1 - (1 / 2 : ℂ) • star W) * (1 - (1 / 2 : ℂ) • W) := by
      simp only [mul_sub, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub,
        hWR, hWL]
      abel
    have hstar_u : star u = star Rop * (star W - (1 / 2 : ℂ) • 1) := by
      rw [hu_def, star_mul, star_sub, star_smul, star_one]
      simp only [Complex.star_def, map_div₀, map_one, map_ofNat]
    rw [hstar_u, hu_def, hfac1, hfac2]
    have h1 : star W * (1 - (1 / 2 : ℂ) • star W) =
        (1 - (1 / 2 : ℂ) • star W) * star W := by
      rw [mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
    have h2 : (1 - (1 / 2 : ℂ) • W) * W = W * (1 - (1 / 2 : ℂ) • W) := by
      rw [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    calc star Rop * (star W * (1 - (1 / 2 : ℂ) • W)) *
            ((1 - (1 / 2 : ℂ) • star W) * W * Rop)
        = star Rop * star W * ((1 - (1 / 2 : ℂ) • W) * (1 - (1 / 2 : ℂ) • star W)) *
            (W * Rop) := by simp only [mul_assoc]
      _ = star Rop * star W * ((1 - (1 / 2 : ℂ) • star W) * (1 - (1 / 2 : ℂ) • W)) *
            (W * Rop) := by rw [hcomm_fac]
      _ = star Rop * (star W * (1 - (1 / 2 : ℂ) • star W)) *
            (((1 - (1 / 2 : ℂ) • W) * W) * Rop) := by simp only [mul_assoc]
      _ = star Rop * ((1 - (1 / 2 : ℂ) • star W) * star W) *
            ((W * (1 - (1 / 2 : ℂ) • W)) * Rop) := by rw [h1, h2]
      _ = (star Rop * (1 - (1 / 2 : ℂ) • star W)) * (star W * W) *
            ((1 - (1 / 2 : ℂ) • W) * Rop) := by simp only [mul_assoc]
      _ = 1 := by rw [hstarR_left, hWL, hRop_left, one_mul, one_mul]
  have huR : u * star u = 1 := by
    have hfac1 : W - (1 / 2 : ℂ) • 1 = W * (1 - (1 / 2 : ℂ) • star W) := by
      rw [mul_sub, mul_one, mul_smul_comm, hWR]
    have hfac2 : star W - (1 / 2 : ℂ) • 1 = (1 - (1 / 2 : ℂ) • W) * star W := by
      rw [sub_mul, one_mul, smul_mul_assoc, hWR]
    have hstar_u : star u = star Rop * (star W - (1 / 2 : ℂ) • 1) := by
      rw [hu_def, star_mul, star_sub, star_smul, star_one]
      simp only [Complex.star_def, map_div₀, map_one, map_ofNat]
    have hcomm_R_starR : Rop * star Rop = star Rop * Rop := by
      have hcomm_1 : (1 - (1 / 2 : ℂ) • star W) * Rop = Rop * (1 - (1 / 2 : ℂ) • star W) := by
        rw [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hcomm_starW_Rop]
      calc Rop * star Rop = (star Rop * (1 - (1 / 2 : ℂ) • star W)) * (Rop * star Rop) := by
              rw [hstarR_left, one_mul]
        _ = star Rop * ((1 - (1 / 2 : ℂ) • star W) * Rop) * star Rop := by simp only [mul_assoc]
        _ = star Rop * (Rop * (1 - (1 / 2 : ℂ) • star W)) * star Rop := by rw [hcomm_1]
        _ = star Rop * Rop * ((1 - (1 / 2 : ℂ) • star W) * star Rop) := by simp only [mul_assoc]
        _ = star Rop * Rop := by rw [hstarR_right, mul_one]
    rw [hstar_u, hu_def, hfac1, hfac2]
    calc W * (1 - (1 / 2 : ℂ) • star W) * Rop *
            (star Rop * ((1 - (1 / 2 : ℂ) • W) * star W))
        = W * (1 - (1 / 2 : ℂ) • star W) * (Rop * star Rop) *
            ((1 - (1 / 2 : ℂ) • W) * star W) := by simp only [mul_assoc]
      _ = W * (1 - (1 / 2 : ℂ) • star W) * (star Rop * Rop) *
            ((1 - (1 / 2 : ℂ) • W) * star W) := by rw [hcomm_R_starR]
      _ = W * ((1 - (1 / 2 : ℂ) • star W) * star Rop) *
            (Rop * (1 - (1 / 2 : ℂ) • W)) * star W := by simp only [mul_assoc]
      _ = W * star W := by rw [hstarR_right, hRop_right, mul_one, mul_one]
      _ = 1 := hWR
  have hu_expand : u = -(1 / 2 : ℂ) • 1 + (3 / 4 : ℂ) • (W * Rop) := by
    have hRop_rec : Rop = 1 + (1 / 2 : ℂ) • (W * Rop) := by
      have h := hRop_left
      rw [sub_mul, one_mul, smul_mul_assoc] at h
      exact eq_add_of_sub_eq h
    rw [hu_def, sub_mul, smul_mul_assoc, one_mul]
    conv_lhs => arg 2; rw [hRop_rec]
    rw [smul_add, smul_smul]
    have hc : (1 : ℂ) - (1 / 2 : ℂ) * (1 / 2 : ℂ) = 3 / 4 := by norm_num
    calc W * Rop -
            ((1 / 2 : ℂ) • (1 : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos) +
            ((1 / 2 : ℂ) * (1 / 2 : ℂ)) • (W * Rop))
        = -(1 / 2 : ℂ) • (1 : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos) +
            ((1 : ℂ) • (W * Rop) - ((1 / 2 : ℂ) * (1 / 2 : ℂ)) • (W * Rop)) := by
            rw [one_smul, neg_smul]; abel
      _ = -(1 / 2 : ℂ) • 1 + ((1 : ℂ) - (1 / 2 : ℂ) * (1 / 2 : ℂ)) • (W * Rop) := by
            rw [← sub_smul]
      _ = -(1 / 2 : ℂ) • 1 + (3 / 4 : ℂ) • (W * Rop) := by rw [hc]
  have hu_hasSum : HasSum (fun n : ℕ => (blaschkeCoeff n : ℂ) • (W ^ n)) u := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, pow_zero, blaschkeCoeff, ↓reduceIte]
    have hWR_sum :
        HasSum (fun k : ℕ => (3 / 4 : ℂ) • (W * ((((1 / 2 : ℝ) ^ k : ℝ) : ℂ) • (W ^ k))))
          ((3 / 4 : ℂ) • (W * Rop)) :=
      (hsum_R.hasSum.map (AddMonoidHom.mulLeft W) (continuous_const.mul continuous_id)).const_smul
        (3 / 4 : ℂ)
    have hcongr : (fun k : ℕ => ((if k + 1 = 0 then -(1 / 2 : ℝ)
        else (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 1 - 1) : ℝ) : ℂ) • (W ^ (k + 1))) =
        fun k : ℕ => (3 / 4 : ℂ) • (W * ((((1 / 2 : ℝ) ^ k : ℝ) : ℂ) • (W ^ k))) := by
      funext k
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        mul_smul_comm, smul_smul, pow_succ']
      push_cast
      rfl
    rw [hcongr, hu_expand]
    convert hWR_sum using 1
    simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    abel
  have huΩ_hasSum :
      HasSum (fun n : ℕ => (blaschkeCoeff n : ℂ) • wedgeWeylState 1 one_pos ((n : ℝ) • f))
        (u Ω) := by
    have h := hu_hasSum.map (ContinuousLinearMap.apply ℂ (ScalarFockSpace 1 one_pos) Ω)
      (ContinuousLinearMap.apply ℂ (ScalarFockSpace 1 one_pos) Ω).continuous
    refine h.congr_fun fun n => ?_
    change (blaschkeCoeff n : ℂ) • wedgeWeylState 1 one_pos ((n : ℝ) • f) =
      (blaschkeCoeff n : ℂ) • ((W ^ n) Ω)
    rw [weyl_pow_vacuum_eq 1 one_pos f n]
  exact ⟨huO, huL, huR, huΩ_hasSum⟩

private theorem blaschkeUnitary_mem_boostDomain (f : SchwartzSpace4)
    (huΩ_hasSum :
      HasSum (fun n : ℕ => (blaschkeCoeff n : ℂ) • wedgeWeylState 1 one_pos ((n : ℝ) • f))
        (blaschkeUnitary f (vacuum (OneParticleSpace 1 one_pos)))) :
    blaschkeUnitary f (vacuum (OneParticleSpace 1 one_pos)) ∈
      (fockBoostGroup 1 one_pos).generator.domain := by
  let Ω : ScalarFockSpace 1 one_pos := vacuum (OneParticleSpace 1 one_pos)
  let u₁ : OneParticleSpace 1 one_pos := massShellRestriction 1 one_pos f
  let u := blaschkeUnitary f
  let ψn : ℕ → ScalarFockSpace 1 one_pos := fun n => wedgeWeylState 1 one_pos ((n : ℝ) • f)
  let G := fockBoostGroup 1 one_pos
  let M₁ : ℝ := 2 * Real.pi * ‖massShellRestriction 1 one_pos (boostDerivTestFn f)‖
  let B : ℕ → ℝ := fun n =>
    |blaschkeCoeff n| * (M₁ * ((n : ℝ) + 2 * (n : ℝ) ^ 2 * ‖u₁‖))
  have hB_summable : Summable B := by
    let C : ℝ := 2 * M₁
    let D : ℝ := 32 * M₁ * (1 + 2 * ‖u₁‖)
    have hdom_sum : Summable (fun n : ℕ => C * (1 / 2 : ℝ) ^ n + D * (3 / 4 : ℝ) ^ n) :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left C).add
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1)).mul_left D)
    refine Summable.of_nonneg_of_le (fun n => by dsimp [B, M₁]; positivity) (fun n => ?_) hdom_sum
    have hM₁_nn : 0 ≤ M₁ := by dsimp [M₁]; positivity
    have hn_le : (n : ℝ) ≤ (n : ℝ) ^ 2 + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hsq := nat_sq_le_mul_three_halves_pow n
    have hprod : (1 / 2 : ℝ) ^ n * (3 / 2 : ℝ) ^ n = (3 / 4 : ℝ) ^ n := by
      rw [← mul_pow]; norm_num
    dsimp only [B, C, D]
    calc |blaschkeCoeff n| * (M₁ * ((n : ℝ) + 2 * (n : ℝ) ^ 2 * ‖u₁‖))
        ≤ (2 * (1 / 2 : ℝ) ^ n) * (M₁ * (1 + (1 + 2 * ‖u₁‖) * (n : ℝ) ^ 2)) := by
          refine mul_le_mul (abs_blaschkeCoeff_le n) ?_ (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ hM₁_nn
          nlinarith [norm_nonneg u₁]
      _ ≤ (2 * (1 / 2 : ℝ) ^ n) *
            (M₁ * (1 + (1 + 2 * ‖u₁‖) * (16 * (3 / 2 : ℝ) ^ n))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hM₁_nn) (by positivity)
          nlinarith [norm_nonneg u₁]
      _ = 2 * M₁ * (1 / 2 : ℝ) ^ n +
            32 * M₁ * (1 + 2 * ‖u₁‖) * ((1 / 2 : ℝ) ^ n * (3 / 2 : ℝ) ^ n) := by ring
      _ = 2 * M₁ * (1 / 2 : ℝ) ^ n + 32 * M₁ * (1 + 2 * ‖u₁‖) * (3 / 4 : ℝ) ^ n := by rw [hprod]
  have hq_bound : ∀ (n : ℕ) (t : ℝ), t ≠ 0 →
      ‖(blaschkeCoeff n : ℂ) •
        (((t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm (ψn n) - ψn n))‖ ≤ B n := by
    intro n t ht
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hsq_eq : ‖((t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm (ψn n) - ψn n)‖ ^ 2 =
        (2 - 2 * (inner ℂ (ψn n) ((G.U t).toClm (ψn n))).re) / t ^ 2 := by
      rw [norm_smul, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
        mul_one, mul_pow, inv_pow, sq_abs, ← div_eq_inv_mul]
      congr 1
      rw [norm_sub_sq (𝕜 := ℂ), (G.U t).norm_apply, wedgeWeylState_norm]
      have hsym : (inner ℂ ((G.U t).toClm (ψn n)) (ψn n)).re =
          (inner ℂ (ψn n) ((G.U t).toClm (ψn n))).re := inner_re_symm (𝕜 := ℂ) _ _
      simp only [RCLike.re_to_complex, hsym]
      ring
    have hchar : inner ℂ (ψn n) ((G.U t).toClm (ψn n)) =
        Complex.exp (((((n : ℝ) ^ 2 : ℝ) : ℂ)) *
          (inner ℂ u₁ (poincareOneParticle 1 one_pos (0, xBoost (-2 * Real.pi * t)) u₁) -
            ((‖u₁‖ ^ 2 : ℝ) : ℂ))) := by
      have h := wedgeWeylState_boost_characteristic 1 one_pos ((n : ℝ) • f) t
      rw [stoneGroupB_fockBoostPVM] at h
      change inner ℂ (ψn n) ((G.U t).toClm (ψn n)) = _ at h
      rw [h]
      congr 1
      rw [massShellRestriction_smul, map_smul, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Nat.cast_nonneg n), mul_pow]
      push_cast
      ring
    let Δu : OneParticleSpace 1 one_pos :=
      poincareOneParticle 1 one_pos (0, xBoost (-2 * Real.pi * t)) u₁ - u₁
    let z : ℂ := inner ℂ u₁ (poincareOneParticle 1 one_pos (0, xBoost (-2 * Real.pi * t)) u₁) -
      ((‖u₁‖ ^ 2 : ℝ) : ℂ)
    let w : ℂ := (((n : ℝ) ^ 2 : ℝ) : ℂ) * z
    have hz_eq : z = inner ℂ u₁ Δu := by
      dsimp only [z, Δu]
      rw [inner_sub_right, inner_self_eq_norm_sq_to_K]
      simp
    have hz_re : z.re = -(‖Δu‖ ^ 2 / 2) := by
      have hnsq : ‖Δu‖ ^ 2 = 2 * ‖u₁‖ ^ 2 -
          2 * (inner ℂ u₁
            (poincareOneParticle 1 one_pos (0, xBoost (-2 * Real.pi * t)) u₁)).re := by
        dsimp only [Δu]
        rw [norm_sub_sq (𝕜 := ℂ),
          (poincareOneParticle 1 one_pos (0, xBoost (-2 * Real.pi * t))).norm_map]
        have hsym :
            (inner ℂ (poincareOneParticle 1 one_pos (0, xBoost (-2 * Real.pi * t)) u₁) u₁).re =
            (inner ℂ u₁ (poincareOneParticle 1 one_pos (0, xBoost (-2 * Real.pi * t)) u₁)).re :=
          inner_re_symm (𝕜 := ℂ) _ _
        simp only [RCLike.re_to_complex, hsym]
        ring
      dsimp only [z]
      simp only [Complex.sub_re, Complex.ofReal_re]
      linarith
    have hw_re : w.re = -((n : ℝ) ^ 2 * ‖Δu‖ ^ 2 / 2) := by
      dsimp only [w]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hz_re]
      ring
    have hw_re_le : w.re ≤ 0 := by
      rw [hw_re]
      exact neg_nonpos.mpr (by positivity)
    have hw_norm : ‖w‖ ≤ (n : ℝ) ^ 2 * ‖u₁‖ * ‖Δu‖ := by
      dsimp only [w]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), hz_eq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_inner_le_norm u₁ Δu) (sq_nonneg _)
    have hΔu_le : ‖Δu‖ ≤ M₁ * |t| := oneParticle_xBoost_lipschitz f t
    have hdiff_le : 2 - 2 * (Complex.exp w).re ≤ 2 * (-w.re) + 2 * ‖w‖ ^ 2 := by
      have hre_split : 1 - (Complex.exp w).re = -w.re - (Complex.exp w - 1 - w).re := by
        simp only [Complex.sub_re, Complex.one_re]
        ring
      have hrem : -(Complex.exp w - 1 - w).re ≤ ‖w‖ ^ 2 :=
        (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans
          (complex_exp_sub_one_sub_norm_le hw_re_le))
      linarith
    have hM₁_nn : 0 ≤ M₁ := by dsimp [M₁]; positivity
    have hnum_le : 2 - 2 * (inner ℂ (ψn n) ((G.U t).toClm (ψn n))).re ≤
        (M₁ * ((n : ℝ) + 2 * (n : ℝ) ^ 2 * ‖u₁‖)) ^ 2 * t ^ 2 := by
      rw [hchar]
      change 2 - 2 * (Complex.exp w).re ≤ _
      have hΔu_sq : ‖Δu‖ ^ 2 ≤ M₁ ^ 2 * t ^ 2 := by
        have := sq_le_sq' (by linarith [norm_nonneg Δu, mul_nonneg hM₁_nn (abs_nonneg t)]) hΔu_le
        rwa [mul_pow, sq_abs] at this
      have hw_sq : ‖w‖ ^ 2 ≤ ((n : ℝ) ^ 2 * ‖u₁‖) ^ 2 * (M₁ ^ 2 * t ^ 2) := by
        have hnn_rhs : 0 ≤ (n : ℝ) ^ 2 * ‖u₁‖ * ‖Δu‖ := by positivity
        have h1 := sq_le_sq' (by linarith [norm_nonneg w, hnn_rhs]) hw_norm
        rw [mul_pow] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hΔu_sq (sq_nonneg _))
      have hstep1 : 2 * (-w.re) + 2 * ‖w‖ ^ 2 ≤
          ((n : ℝ) ^ 2 + 2 * ((n : ℝ) ^ 2 * ‖u₁‖) ^ 2) * (M₁ ^ 2 * t ^ 2) := by
        rw [hw_re]
        nlinarith [hw_sq, hΔu_sq, sq_nonneg (n : ℝ)]
      have hstep2 : ((n : ℝ) ^ 2 + 2 * ((n : ℝ) ^ 2 * ‖u₁‖) ^ 2) * (M₁ ^ 2 * t ^ 2) ≤
          (M₁ * ((n : ℝ) + 2 * (n : ℝ) ^ 2 * ‖u₁‖)) ^ 2 * t ^ 2 := by
        have hc : (n : ℝ) ^ 2 + 2 * ((n : ℝ) ^ 2 * ‖u₁‖) ^ 2 ≤
            ((n : ℝ) + 2 * (n : ℝ) ^ 2 * ‖u₁‖) ^ 2 := by
          have hx_nn : 0 ≤ (n : ℝ) * ((n : ℝ) ^ 2 * ‖u₁‖) := by positivity
          nlinarith [hx_nn, sq_nonneg ((n : ℝ) ^ 2 * ‖u₁‖)]
        calc ((n : ℝ) ^ 2 + 2 * ((n : ℝ) ^ 2 * ‖u₁‖) ^ 2) * (M₁ ^ 2 * t ^ 2)
            ≤ ((n : ℝ) + 2 * (n : ℝ) ^ 2 * ‖u₁‖) ^ 2 * (M₁ ^ 2 * t ^ 2) :=
              mul_le_mul_of_nonneg_right hc (by positivity)
          _ = (M₁ * ((n : ℝ) + 2 * (n : ℝ) ^ 2 * ‖u₁‖)) ^ 2 * t ^ 2 := by ring
      exact hdiff_le.trans (hstep1.trans hstep2)
    have hsq_le : ‖((t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm (ψn n) - ψn n)‖ ^ 2 ≤
        (M₁ * ((n : ℝ) + 2 * (n : ℝ) ^ 2 * ‖u₁‖)) ^ 2 := by
      rw [hsq_eq]
      exact (div_le_iff₀ (sq_pos_of_ne_zero ht)).mpr hnum_le
    nlinarith [norm_nonneg (((t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm (ψn n) - ψn n)),
      show 0 ≤ M₁ * ((n : ℝ) + 2 * (n : ℝ) ^ 2 * ‖u₁‖) by positivity]
  have hdom_n : ∀ n : ℕ, ψn n ∈ G.generator.domain := fun n =>
    (wedgeWeylState_mem_boostGenerator_domain 1 one_pos ((n : ℝ) • f)).1
  choose yn hyn using fun n => hdom_n n
  refine ⟨∑' n : ℕ, (blaschkeCoeff n : ℂ) • yn n, ?_⟩
  have htsum_eq : ∀ t : ℝ, t ≠ 0 →
      ((t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm (u Ω) - u Ω) =
        ∑' n : ℕ, (blaschkeCoeff n : ℂ) •
          (((t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm (ψn n) - ψn n)) := fun t _ => by
    let L : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos :=
      ((t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm - ContinuousLinearMap.id ℂ _)
    have hmap := huΩ_hasSum.map L L.continuous
    change L (u Ω) = _
    rw [← hmap.tsum_eq]
    refine tsum_congr fun n => ?_
    change L ((blaschkeCoeff n : ℂ) • ψn n) = _
    rw [map_smul]
    rfl
  have htend := tendsto_tsum_of_dominated_convergence
    (f := fun (t : ℝ) (n : ℕ) => (blaschkeCoeff n : ℂ) •
      (((t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm (ψn n) - ψn n)))
    (g := fun n : ℕ => (blaschkeCoeff n : ℂ) • yn n)
    hB_summable
    (fun n => (hyn n).const_smul (blaschkeCoeff n : ℂ))
    (by
      filter_upwards [self_mem_nhdsWithin] with t ht n
      exact hq_bound n t ht)
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (htsum_eq t ht).symm

private theorem blaschkeUnitary_non_weyl (f : SchwartzSpace4)
    (hu₁_norm_ge : (4 : ℝ) ≤ ‖massShellRestriction 1 one_pos f‖)
    (huL : star (blaschkeUnitary f) * blaschkeUnitary f = 1)
    (huΩ_hasSum :
      HasSum (fun n : ℕ => (blaschkeCoeff n : ℂ) • wedgeWeylState 1 one_pos ((n : ℝ) • f))
        (blaschkeUnitary f (vacuum (OneParticleSpace 1 one_pos)))) :
    (∀ (h : SchwartzSpace4) (c : ℂ),
      blaschkeUnitary f (vacuum (OneParticleSpace 1 one_pos)) ≠ c • wedgeWeylState 1 one_pos h) ∧
    (∀ (h : SchwartzSpace4) (c : ℂ), blaschkeUnitary f ≠ c • wedgeWeylUnitary 1 one_pos h) := by
  let Ω : ScalarFockSpace 1 one_pos := vacuum (OneParticleSpace 1 one_pos)
  let u₁ : OneParticleSpace 1 one_pos := massShellRestriction 1 one_pos f
  let u := blaschkeUnitary f
  let ψn : ℕ → ScalarFockSpace 1 one_pos := fun n => wedgeWeylState 1 one_pos ((n : ℝ) • f)
  let G_ip : ℝ → ℂ := fun t => inner ℂ (expVec ((Complex.I * (t : ℂ)) • u₁)) (u Ω)
  have hG_formula (t : ℝ) : G_ip t =
      (((∑' n : ℕ, blaschkeCoeff n *
        Real.exp (-((n : ℝ) ^ 2 * ‖u₁‖ ^ 2 / 2) + (n : ℝ) * t * ‖u₁‖ ^ 2) : ℝ) : ℂ)) := by
    have hterm (n : ℕ) :
        inner ℂ (expVec ((Complex.I * (t : ℂ)) • u₁)) ((blaschkeCoeff n : ℂ) • ψn n) =
        ((blaschkeCoeff n *
          Real.exp (-((n : ℝ) ^ 2 * ‖u₁‖ ^ 2 / 2) + (n : ℝ) * t * ‖u₁‖ ^ 2) : ℝ) : ℂ) := by
      dsimp only [ψn]
      rw [wedgeWeylState_eq_expVec, massShellRestriction_smul]
      change inner ℂ (expVec ((Complex.I * (t : ℂ)) • u₁))
        ((blaschkeCoeff n : ℂ) •
          (Complex.exp ((-(‖((n : ℝ) : ℂ) • u₁‖ ^ 2 / 2) : ℝ)) •
            expVec (Complex.I • (((n : ℝ) : ℂ) • u₁)))) = _
      rw [inner_smul_right, inner_smul_right, inner_expVec, smul_smul, inner_smul_left,
        inner_smul_right, map_mul, Complex.conj_I, Complex.conj_ofReal, norm_smul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), mul_pow,
        inner_self_eq_norm_sq_to_K, ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_exp]
      congr 1
      congr 1
      push_cast
      have hI2 : (-Complex.I) * (Complex.I * (n : ℂ)) = (n : ℂ) := by
        rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      calc -((n : ℂ) ^ 2 * (‖u₁‖ : ℂ) ^ 2 / 2) +
            (-Complex.I * (t : ℂ) * (Complex.I * (n : ℂ) * (‖u₁‖ : ℂ) ^ 2))
          = -((n : ℂ) ^ 2 * (‖u₁‖ : ℂ) ^ 2 / 2) +
            ((-Complex.I) * (Complex.I * (n : ℂ))) * (t : ℂ) * (‖u₁‖ : ℂ) ^ 2 := by ring
        _ = -((n : ℂ) ^ 2 * (‖u₁‖ : ℂ) ^ 2 / 2) + (n : ℂ) * (t : ℂ) * (‖u₁‖ : ℂ) ^ 2 := by
            rw [hI2]
    have hhas := huΩ_hasSum.map (innerSL ℂ (expVec ((Complex.I * (t : ℂ)) • u₁)))
      (innerSL ℂ (expVec ((Complex.I * (t : ℂ)) • u₁))).continuous
    have hhas' : HasSum (fun n : ℕ => ((blaschkeCoeff n *
        Real.exp (-((n : ℝ) ^ 2 * ‖u₁‖ ^ 2 / 2) + (n : ℝ) * t * ‖u₁‖ ^ 2) : ℝ) : ℂ))
        (G_ip t) := by
      refine hhas.congr_fun fun n => ?_
      exact (hterm n).symm
    have hre := hhas'.map Complex.reCLM Complex.reCLM.continuous
    have hre' : HasSum (fun n : ℕ => blaschkeCoeff n *
        Real.exp (-((n : ℝ) ^ 2 * ‖u₁‖ ^ 2 / 2) + (n : ℝ) * t * ‖u₁‖ ^ 2)) (G_ip t).re := by
      simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using hre
    have him := hhas'.map Complex.imCLM Complex.imCLM.continuous
    have him0 : (G_ip t).im = 0 := by
      have h0 : HasSum (fun _ : ℕ => (0 : ℝ)) (G_ip t).im := by
        simpa only [Function.comp_def, Complex.imCLM_apply, Complex.ofReal_im] using him
      exact h0.unique hasSum_zero
    apply Complex.ext
    · simp [hre'.tsum_eq]
    · simp [him0]
  let F : ℝ → ℝ := fun t => (G_ip t).re
  have hF_cont : Continuous F :=
    Complex.continuous_re.comp
      ((continuous_expVec.comp
        ((continuous_const.mul Complex.continuous_ofReal).smul continuous_const)).inner
        continuous_const)
  have hF_eq (t : ℝ) : F t = ∑' n : ℕ, blaschkeCoeff n *
      Real.exp (-((n : ℝ) ^ 2 * ‖u₁‖ ^ 2 / 2) + (n : ℝ) * t * ‖u₁‖ ^ 2) := by
    dsimp only [F]
    rw [hG_formula t, Complex.ofReal_re]
  have hF0_neg : F 0 < 0 := by
    rw [hF_eq 0]
    have hsum0 : Summable (fun n : ℕ => blaschkeCoeff n *
        Real.exp (-((n : ℝ) ^ 2 * ‖u₁‖ ^ 2 / 2) + (n : ℝ) * 0 * ‖u₁‖ ^ 2)) := by
      refine Summable.of_norm_bounded hasSum_abs_blaschkeCoeff.summable fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr ?_)
      simp only [mul_zero, zero_mul, add_zero]
      nlinarith [sq_nonneg ((n : ℝ) * ‖u₁‖)]
    rw [hsum0.tsum_eq_zero_add]
    have h0_term : blaschkeCoeff 0 *
        Real.exp (-(((0 : ℕ) : ℝ) ^ 2 * ‖u₁‖ ^ 2 / 2) + ((0 : ℕ) : ℝ) * 0 * ‖u₁‖ ^ 2) =
        -(1 / 2 : ℝ) := by
      simp [blaschkeCoeff]
    rw [h0_term]
    have hexp8 : Real.exp (-(8 : ℝ)) ≤ 1 / 4 := by
      rw [Real.exp_neg]
      have h9 : (4 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
      exact (inv_le_comm₀ (Real.exp_pos 8) (by norm_num)).mpr (by simpa using h9)
    have htail_sum : Summable (fun k : ℕ => ((3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) * (1 / 4 : ℝ)) :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
        (3 / 4 : ℝ)).mul_right (1 / 4 : ℝ)
    have htail_le : (∑' k : ℕ, blaschkeCoeff (k + 1) *
        Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * ‖u₁‖ ^ 2 / 2) +
          ((k + 1 : ℕ) : ℝ) * 0 * ‖u₁‖ ^ 2)) ≤
        ∑' k : ℕ, ((3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) * (1 / 4 : ℝ) := by
      refine (hsum0.comp_injective Nat.succ_injective).tsum_le_tsum (fun k => ?_) htail_sum
      simp only [blaschkeCoeff, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, mul_zero,
        zero_mul, add_zero]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (Real.exp_le_exp.mpr ?_).trans hexp8
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hk_sq : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      have hu_sq : (16 : ℝ) ≤ ‖u₁‖ ^ 2 := by nlinarith [hu₁_norm_ge]
      nlinarith
    have htail_val : (∑' k : ℕ, ((3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) * (1 / 4 : ℝ)) = 3 / 8 := by
      rw [tsum_mul_right, tsum_mul_left,
        tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)]
      norm_num
    linarith
  have hF1_pos : 0 < F 1 := by
    rw [hF_eq 1]
    have hsum1 : Summable (fun n : ℕ => blaschkeCoeff n *
        Real.exp (-((n : ℝ) ^ 2 * ‖u₁‖ ^ 2 / 2) + (n : ℝ) * 1 * ‖u₁‖ ^ 2)) := by
      have hdom1 : Summable (fun n : ℕ => |blaschkeCoeff n| * Real.exp (‖u₁‖ ^ 2 / 2)) :=
        hasSum_abs_blaschkeCoeff.summable.mul_right _
      refine Summable.of_norm_bounded hdom1 fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
      have hsq_nn : 0 ≤ (((n : ℝ) - 1) ^ 2) * (‖u₁‖ ^ 2 / 2) := by positivity
      nlinarith
    rw [hsum1.tsum_eq_zero_add]
    have h0_term : blaschkeCoeff 0 *
        Real.exp (-(((0 : ℕ) : ℝ) ^ 2 * ‖u₁‖ ^ 2 / 2) + ((0 : ℕ) : ℝ) * 1 * ‖u₁‖ ^ 2) =
        -(1 / 2 : ℝ) := by
      simp [blaschkeCoeff]
    rw [h0_term]
    have hsum_tail := hsum1.comp_injective Nat.succ_injective
    have hle_tail : blaschkeCoeff 1 *
        Real.exp (-(((1 : ℕ) : ℝ) ^ 2 * ‖u₁‖ ^ 2 / 2) + ((1 : ℕ) : ℝ) * 1 * ‖u₁‖ ^ 2) ≤
        ∑' k : ℕ, blaschkeCoeff (k + 1) *
          Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * ‖u₁‖ ^ 2 / 2) +
            ((k + 1 : ℕ) : ℝ) * 1 * ‖u₁‖ ^ 2) := by
      refine hsum_tail.le_tsum 0 fun k _ => ?_
      dsimp only [Function.comp_def, blaschkeCoeff]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      positivity
    have h1_ge : 3 ≤ blaschkeCoeff 1 *
        Real.exp (-(((1 : ℕ) : ℝ) ^ 2 * ‖u₁‖ ^ 2 / 2) + ((1 : ℕ) : ℝ) * 1 * ‖u₁‖ ^ 2) := by
      simp only [blaschkeCoeff, one_ne_zero, ↓reduceIte, Nat.sub_self, pow_zero, mul_one,
        Nat.cast_one, one_pow, one_mul]
      have harg : (8 : ℝ) ≤ -(‖u₁‖ ^ 2 / 2) + ‖u₁‖ ^ 2 := by nlinarith [hu₁_norm_ge]
      have hexp_ge : (9 : ℝ) ≤ Real.exp (-(‖u₁‖ ^ 2 / 2) + ‖u₁‖ ^ 2) :=
        (by linarith [Real.add_one_le_exp (8 : ℝ)] : (9 : ℝ) ≤ Real.exp 8).trans
          (Real.exp_le_exp.mpr harg)
      linarith
    linarith
  obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    hF_cont.continuousOn ⟨hF0_neg.le, hF1_pos.le⟩
  have hG_zero : G_ip t₀ = 0 := by
    have him0 : (G_ip t₀).im = 0 := by rw [hG_formula t₀, Complex.ofReal_im]
    exact Complex.ext ht₀ him0
  have hnon_weyl_state : ∀ (h : SchwartzSpace4) (c : ℂ),
      u Ω ≠ c • wedgeWeylState 1 one_pos h := by
    intro h c heq
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0, zero_smul] at heq
      have hn : ‖u Ω‖ = 1 := commutant_unitary_norm 1 one_pos huL
      rw [heq, norm_zero] at hn
      norm_num at hn
    have hne : G_ip t₀ ≠ 0 := by
      dsimp only [G_ip]
      rw [heq, wedgeWeylState_eq_expVec]
      change inner ℂ (expVec ((Complex.I * (t₀ : ℂ)) • u₁))
        (c • (Complex.exp ((-(‖massShellRestriction 1 one_pos h‖ ^ 2 / 2) : ℝ)) •
          expVec (Complex.I • massShellRestriction 1 one_pos h))) ≠ 0
      rw [inner_smul_right, inner_smul_right, inner_expVec]
      exact mul_ne_zero hc_ne (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
    exact hne hG_zero
  refine ⟨hnon_weyl_state, fun h c heq => hnon_weyl_state h c ?_⟩
  exact congrArg (fun T : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos => T Ω) heq

private theorem blaschkeUnitary_weyl_matrix_diag (f g : SchwartzSpace4)
    (him_uv : (inner ℂ (massShellRestriction 1 one_pos f)
      (massShellRestriction 1 one_pos g)).im = Real.pi / 2)
    (n : ℕ) :
    (inner ℂ (wedgeWeylState 1 one_pos ((n : ℝ) • f))
      (wedgeWeylUnitary 1 one_pos g (wedgeWeylState 1 one_pos ((n : ℝ) • f)))).re =
      (-1 : ℝ) ^ n * Real.exp (-(‖massShellRestriction 1 one_pos g‖ ^ 2 / 2)) := by
  let u₁ : OneParticleSpace 1 one_pos := massShellRestriction 1 one_pos f
  let v₁ : OneParticleSpace 1 one_pos := massShellRestriction 1 one_pos g
  rw [wedgeWeylState_eq_expVec, massShellRestriction_smul]
  change (inner ℂ (Complex.exp ((-(‖((n : ℝ) : ℂ) • u₁‖ ^ 2 / 2) : ℝ)) •
      expVec (Complex.I • (((n : ℝ) : ℂ) • u₁)))
    (((segalUnitaryGroup v₁).U 1).toClm
      (Complex.exp ((-(‖((n : ℝ) : ℂ) • u₁‖ ^ 2 / 2) : ℝ)) •
        expVec (Complex.I • (((n : ℝ) : ℂ) • u₁))))).re = _
  rw [map_smul, segalUnitaryGroup_expVec, inner_smul_left, inner_smul_right, inner_smul_right,
    inner_expVec, ← Complex.exp_conj, Complex.conj_ofReal, ← mul_assoc, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add]
  have hval : (Complex.exp (((-(‖v₁‖ ^ 2 / 2) : ℝ) : ℂ) +
      (n : ℂ) * ((Real.pi : ℂ) * Complex.I))).re =
      (-1 : ℝ) ^ n * Real.exp (-(‖v₁‖ ^ 2 / 2)) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_natCast_mul, Complex.exp_pi_mul_I,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hpow : ((-1 : ℂ) ^ n).re = (-1 : ℝ) ^ n := by
      have h1 : (-1 : ℂ) ^ n = (((-1 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, Complex.ofReal_re]
    rw [hpow, mul_comm]
  rw [← hval]
  congr 2
  simp only [inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_I,
    Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, norm_smul, Complex.norm_real,
    Complex.norm_I, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), mul_pow,
    Complex.ofReal_one, one_pow, one_mul, mul_one]
  have hsub : inner ℂ u₁ v₁ - inner ℂ v₁ u₁ = 2 * Complex.I * ((inner ℂ u₁ v₁).im : ℂ) := by
    rw [← inner_conj_symm v₁ u₁]
    have hc := Complex.sub_conj (inner ℂ u₁ v₁)
    push_cast at hc
    linear_combination hc
  rw [him_uv] at hsub
  push_cast at hsub ⊢
  ring_nf
  simp only [Complex.I_sq]
  linear_combination (n : ℂ) * hsub

private theorem blaschkeUnitary_weyl_matrix_offdiag (f g : SchwartzSpace4)
    (hu₁_norm_ge : (4 : ℝ) ≤ ‖massShellRestriction 1 one_pos f‖)
    (hv₁_norm_le : ‖massShellRestriction 1 one_pos g‖ ≤ 1 / 2)
    (n m : ℕ) (hnm : n ≠ m) :
    |(inner ℂ (wedgeWeylState 1 one_pos ((n : ℝ) • f))
      (wedgeWeylUnitary 1 one_pos g (wedgeWeylState 1 one_pos ((m : ℝ) • f)))).re| ≤ 1 / 27 := by
  let u₁ : OneParticleSpace 1 one_pos := massShellRestriction 1 one_pos f
  let v₁ : OneParticleSpace 1 one_pos := massShellRestriction 1 one_pos g
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [wedgeWeylState_eq_expVec, wedgeWeylState_eq_expVec, massShellRestriction_smul,
    massShellRestriction_smul]
  change ‖inner ℂ (Complex.exp ((-(‖((n : ℝ) : ℂ) • u₁‖ ^ 2 / 2) : ℝ)) •
      expVec (Complex.I • (((n : ℝ) : ℂ) • u₁)))
    (((segalUnitaryGroup v₁).U 1).toClm
      (Complex.exp ((-(‖((m : ℝ) : ℂ) • u₁‖ ^ 2 / 2) : ℝ)) •
        expVec (Complex.I • (((m : ℝ) : ℂ) • u₁))))‖ ≤ _
  rw [map_smul, segalUnitaryGroup_expVec, inner_smul_left, inner_smul_right, inner_smul_right,
    inner_expVec, ← Complex.exp_conj, Complex.conj_ofReal, ← mul_assoc, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add, Complex.norm_exp]
  have habs_ge : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
    have hne : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
    have h1 : (1 : ℤ) ≤ |(m : ℤ) - (n : ℤ)| := Int.one_le_abs hne
    have h2 : (1 : ℝ) ≤ ((|(m : ℤ) - (n : ℤ)| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa only [Int.cast_abs, Int.cast_sub, Int.cast_natCast] using h2
  have hvec_ge : (7 / 2 : ℝ) ≤ ‖((m : ℝ) - (n : ℝ)) • u₁ + v₁‖ := by
    have h1 := norm_sub_norm_le (((m : ℝ) - (n : ℝ)) • u₁) (-v₁)
    rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_eq_abs] at h1
    have h2 : (4 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| * ‖u₁‖ := by
      calc (4 : ℝ) = 1 * 4 := (one_mul 4).symm
        _ ≤ |(m : ℝ) - (n : ℝ)| * ‖u₁‖ := mul_le_mul habs_ge hu₁_norm_ge (by norm_num)
            (abs_nonneg _)
    linarith
  have harg_le : -(‖((m : ℝ) - (n : ℝ)) • u₁ + v₁‖ ^ 2 / 2) ≤ -(6 : ℝ) := by nlinarith
  refine (Real.exp_le_exp.mpr (le_trans (le_of_eq ?_) harg_le)).trans ?_
  · have hnsq : ‖((m : ℝ) - (n : ℝ)) • u₁ + v₁‖ ^ 2 =
        ((m : ℝ) - (n : ℝ)) ^ 2 * ‖u₁‖ ^ 2 + ‖v₁‖ ^ 2 +
          2 * ((m : ℝ) - (n : ℝ)) * (inner ℂ u₁ v₁).re := by
      rw [norm_add_sq (𝕜 := ℂ), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        ← Complex.coe_smul ((m : ℝ) - (n : ℝ)) u₁, inner_smul_left, Complex.conj_ofReal]
      simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      ring
    rw [hnsq]
    simp only [inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_I,
      Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m), mul_pow, Complex.ofReal_one, one_pow, one_mul,
      mul_one, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, zero_mul,
      zero_sub, neg_mul, neg_neg, sub_zero, add_zero, zero_add]
    have hsym : (inner ℂ v₁ u₁).re = (inner ℂ u₁ v₁).re := inner_re_symm (𝕜 := ℂ) v₁ u₁
    rw [hsym, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
    ring
  · rw [Real.exp_neg]
    have h27 : (27 : ℝ) ≤ Real.exp 6 := by
      have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have he6 : Real.exp 6 = (Real.exp 2) ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [he6]
      nlinarith [sq_nonneg (Real.exp 2)]
    exact (inv_le_comm₀ (Real.exp_pos 6) (by norm_num)).mpr (by simpa using h27)

private theorem blaschkeUnitary_expectation_neg (f g : SchwartzSpace4)
    (hu₁_norm_ge : (4 : ℝ) ≤ ‖massShellRestriction 1 one_pos f‖)
    (hv₁_norm_le : ‖massShellRestriction 1 one_pos g‖ ≤ 1 / 2)
    (him_uv : (inner ℂ (massShellRestriction 1 one_pos f)
      (massShellRestriction 1 one_pos g)).im = Real.pi / 2)
    (huΩ_hasSum :
      HasSum (fun n : ℕ => (blaschkeCoeff n : ℂ) • wedgeWeylState 1 one_pos ((n : ℝ) • f))
        (blaschkeUnitary f (vacuum (OneParticleSpace 1 one_pos)))) :
    (inner ℂ (blaschkeUnitary f (vacuum (OneParticleSpace 1 one_pos)))
      (wedgeWeylUnitary 1 one_pos g
        (blaschkeUnitary f (vacuum (OneParticleSpace 1 one_pos))))).re < 0 := by
  let Ω : ScalarFockSpace 1 one_pos := vacuum (OneParticleSpace 1 one_pos)
  let v₁ : OneParticleSpace 1 one_pos := massShellRestriction 1 one_pos g
  let u := blaschkeUnitary f
  let a := wedgeWeylUnitary 1 one_pos g
  let ψn : ℕ → ScalarFockSpace 1 one_pos := fun n => wedgeWeylState 1 one_pos ((n : ℝ) • f)
  have hexp_v_ge : (7 / 8 : ℝ) ≤ Real.exp (-(‖v₁‖ ^ 2 / 2)) := by
    have harg : -(1 / 8 : ℝ) ≤ -(‖v₁‖ ^ 2 / 2) := by nlinarith [hv₁_norm_le, norm_nonneg v₁]
    have h1 : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
    exact h1.trans (Real.exp_le_exp.mpr harg)
  have houter : HasSum (fun n : ℕ => blaschkeCoeff n * (inner ℂ (ψn n) (a (u Ω))).re)
      (inner ℂ (u Ω) (a (u Ω))).re := by
    let L : ScalarFockSpace 1 one_pos →L[ℝ] ℝ :=
      Complex.reCLM.comp ((innerSL ℂ (a (u Ω))).restrictScalars ℝ)
    have h := huΩ_hasSum.map L L.continuous
    have hsym0 : L (u Ω) = (inner ℂ (u Ω) (a (u Ω))).re :=
      inner_re_symm (𝕜 := ℂ) (a (u Ω)) (u Ω)
    rw [hsym0] at h
    refine h.congr_fun fun n => ?_
    symm
    change (inner ℂ (a (u Ω)) ((blaschkeCoeff n : ℂ) • ψn n)).re = _
    have hsym : (inner ℂ (a (u Ω)) ((blaschkeCoeff n : ℂ) • ψn n)).re =
        (inner ℂ ((blaschkeCoeff n : ℂ) • ψn n) (a (u Ω))).re :=
      inner_re_symm (𝕜 := ℂ) _ _
    rw [hsym, inner_smul_left, Complex.conj_ofReal, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hinner_n (n : ℕ) :
      HasSum (fun m : ℕ => blaschkeCoeff m * (inner ℂ (ψn n) (a (ψn m))).re)
        (inner ℂ (ψn n) (a (u Ω))).re := by
    let L : ScalarFockSpace 1 one_pos →L[ℝ] ℝ :=
      Complex.reCLM.comp (((innerSL ℂ (ψn n)).comp a).restrictScalars ℝ)
    have h := huΩ_hasSum.map L L.continuous
    refine h.congr_fun fun m => ?_
    symm
    change (inner ℂ (ψn n) (a ((blaschkeCoeff m : ℂ) • ψn m))).re = _
    rw [map_smul, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hrow_le (n : ℕ) :
      blaschkeCoeff n * (inner ℂ (ψn n) (a (u Ω))).re ≤
        (-1 : ℝ) ^ n * (blaschkeCoeff n) ^ 2 * Real.exp (-(‖v₁‖ ^ 2 / 2)) +
          |blaschkeCoeff n| * (2 / 27 : ℝ) := by
    let diagTerm : ℕ → ℝ := fun m =>
      if m = n then blaschkeCoeff n * blaschkeCoeff n *
        ((-1 : ℝ) ^ n * Real.exp (-(‖v₁‖ ^ 2 / 2))) else 0
    let errTerm : ℕ → ℝ := fun m =>
      if m = n then 0 else blaschkeCoeff n * blaschkeCoeff m * (inner ℂ (ψn n) (a (ψn m))).re
    have hdiag_sum : HasSum diagTerm
        ((-1 : ℝ) ^ n * (blaschkeCoeff n) ^ 2 * Real.exp (-(‖v₁‖ ^ 2 / 2))) := by
      have h := hasSum_ite_eq n (blaschkeCoeff n * blaschkeCoeff n *
        ((-1 : ℝ) ^ n * Real.exp (-(‖v₁‖ ^ 2 / 2))))
      convert h using 1
      ring
    have herr_bound (m : ℕ) :
        |errTerm m| ≤ |blaschkeCoeff n| * |blaschkeCoeff m| * (1 / 27) := by
      dsimp only [errTerm]
      by_cases hmn : m = n
      · simp only [hmn, ↓reduceIte, abs_zero]
        positivity
      · simp only [hmn, ↓reduceIte, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (blaschkeUnitary_weyl_matrix_offdiag f g hu₁_norm_ge hv₁_norm_le n m (Ne.symm hmn))
          (by positivity)
    have herr_dom : HasSum (fun m : ℕ => |blaschkeCoeff n| * |blaschkeCoeff m| * (1 / 27))
        (|blaschkeCoeff n| * (2 / 27 : ℝ)) := by
      have h := (hasSum_abs_blaschkeCoeff.mul_left |blaschkeCoeff n|).mul_right (1 / 27 : ℝ)
      convert h using 1
      ring
    have herr_summable : Summable errTerm :=
      Summable.of_norm_bounded herr_dom.summable fun m => by
        simpa only [Real.norm_eq_abs] using herr_bound m
    have hrow_sum : HasSum (fun m : ℕ => diagTerm m + errTerm m)
        (blaschkeCoeff n * (inner ℂ (ψn n) (a (u Ω))).re) := by
      have h := (hinner_n n).mul_left (blaschkeCoeff n)
      refine h.congr_fun fun m => ?_
      dsimp only [diagTerm, errTerm]
      by_cases hmn : m = n
      · rw [hmn]
        simp only [↓reduceIte, add_zero]
        dsimp only [ψn, a, v₁]
        rw [blaschkeUnitary_weyl_matrix_diag f g him_uv n]
        ring
      · simp only [hmn, ↓reduceIte, zero_add]
        ring
    have heq := hrow_sum.unique (hdiag_sum.add herr_summable.hasSum)
    rw [heq]
    refine add_le_add le_rfl ?_
    have hle := herr_summable.tsum_le_tsum
      (fun m => (le_abs_self _).trans (herr_bound m)) herr_dom.summable
    rwa [herr_dom.tsum_eq] at hle
  have hdom_tot : HasSum (fun n : ℕ =>
      (-1 : ℝ) ^ n * (blaschkeCoeff n) ^ 2 * Real.exp (-(‖v₁‖ ^ 2 / 2)) +
        |blaschkeCoeff n| * (2 / 27 : ℝ))
      (-(1 / 5 : ℝ) * Real.exp (-(‖v₁‖ ^ 2 / 2)) + 4 / 27) := by
    have h1 := hasSum_alt_sq_blaschkeCoeff.mul_right (Real.exp (-(‖v₁‖ ^ 2 / 2)))
    have h2 := hasSum_abs_blaschkeCoeff.mul_right (2 / 27 : ℝ)
    convert h1.add h2 using 1
    ring
  have htot_le : (inner ℂ (u Ω) (a (u Ω))).re ≤
      -(1 / 5 : ℝ) * Real.exp (-(‖v₁‖ ^ 2 / 2)) + 4 / 27 := by
    rw [← houter.tsum_eq, ← hdom_tot.tsum_eq]
    exact houter.summable.tsum_le_tsum hrow_le hdom_tot.summable
  linarith

theorem bounded_region_non_weyl_unitary_witness :
    ∃ (O : Set MinkowskiSpace) (hO : IsOpen O) (hOne : O.Nonempty)
      (hObdd : Bornology.IsBounded O) (hOW : O ⊆ rightRindlerWedge)
      (u : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos)
      (huO : u ∈ regionVN 1 one_pos O) (huL : star u * u = 1) (huR : u * star u = 1)
      (hdom : u (vacuum (OneParticleSpace 1 one_pos)) ∈
        (fockBoostGroup 1 one_pos).generator.domain),
      (∀ (g : SchwartzSpace4) (c : ℂ),
        u (vacuum (OneParticleSpace 1 one_pos)) ≠ c • wedgeWeylState 1 one_pos g) ∧
      (∀ (g : SchwartzSpace4) (c : ℂ), u ≠ c • wedgeWeylUnitary 1 one_pos g) ∧
      0 < arakiRelativeEntropy
        (boundedRegionUnitaryRelativeData 1 one_pos O hO hOne hObdd u huO huL huR) ∧
      arakiRelativeEntropy
        (boundedRegionUnitaryRelativeData 1 one_pos O hO hOne hObdd u huO huL huR) ≤
        ENNReal.ofReal (-(inner ℂ (u (vacuum (OneParticleSpace 1 one_pos)))
          ((fockBoostGroup 1 one_pos).generator.toFun
            ⟨u (vacuum (OneParticleSpace 1 one_pos)), hdom⟩)).re) ∧
      arakiRelativeEntropy
        (wedgeUnitaryRelativeData 1 one_pos u
          (bicommutantVN_regionAlgebra_mono 1 one_pos hOW huO) huL huR) < ⊤ ∧
      ∃ N : ℕ, ∃ hsub : ∀ n : ℕ, O ⊆ wedgeExhaustion (n + N),
        Tendsto (fun n => arakiRelativeEntropy
            (boundedRegionUnitaryRelativeData 1 one_pos (wedgeExhaustion (n + N))
              (wedgeExhaustion_open (n + N)) (wedgeExhaustion_nonempty (n + N))
              (wedgeExhaustion_bounded (n + N)) u
              (bicommutantVN_regionAlgebra_mono 1 one_pos (hsub n) huO) huL huR))
          atTop
          (𝓝 (arakiRelativeEntropy
            (wedgeUnitaryRelativeData 1 one_pos u
              (bicommutantVN_regionAlgebra_mono 1 one_pos hOW huO) huL huR))) := by
  obtain ⟨f₀, g₀, hf₀_cpt, hg₀_cpt, -, -, -, him₀, -⟩ :=
    PhysProof.FreeScalarTimelikeNoncommutation.exists_disjoint_timelike_noncommuting 1 one_pos
  obtain ⟨Rf, hRf⟩ := hf₀_cpt.isCompact.isBounded.subset_closedBall (0 : PauliJordan.Position)
  obtain ⟨Rg, hRg⟩ := hg₀_cpt.isCompact.isBounded.subset_closedBall (0 : PauliJordan.Position)
  let R : ℝ := max (max Rf Rg) 0 + 1
  have hR_pos : 0 < R := by dsimp [R]; linarith [le_max_right (max Rf Rg) 0]
  let shift : MinkowskiSpace := ![0, 3 * R, 0, 0]
  let O : Set MinkowskiSpace := Metric.ball shift R
  have hO_open : IsOpen O := Metric.isOpen_ball
  have hOne : O.Nonempty := ⟨shift, Metric.mem_ball_self hR_pos⟩
  have hObdd : Bornology.IsBounded O := Metric.isBounded_ball
  have hO_cl : closure O ⊆ rightRindlerWedge := by
    refine (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans ?_
    intro x hx; rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have h0 : |x 0| ≤ R := by simpa [shift] using (norm_le_pi_norm (x - shift) 0).trans hx
    have h1 : |x 1 - 3 * R| ≤ R := by simpa [shift] using (norm_le_pi_norm (x - shift) 1).trans hx
    change |x 0| < x 1; linarith [(abs_le.mp h1).1]
  have hOW : O ⊆ rightRindlerWedge := subset_closure.trans hO_cl
  let f₁ : SchwartzSpace4 := poincareActTestFn (shift, (1 : SL2C)) f₀
  let g₁ : SchwartzSpace4 := poincareActTestFn (shift, (1 : SL2C)) g₀
  have hf₁_supp : Function.support (f₁ : PauliJordan.Position → ℝ) ⊆ WithLp.ofLp ⁻¹' O := by
    intro x hx
    rw [Function.mem_support] at hx
    change poincareActTestFn (shift, (1 : SL2C)) f₀ x ≠ 0 at hx
    rw [poincareActTestFn_translation_apply] at hx
    have hb := hRf (subset_tsupport _ hx)
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    change dist (WithLp.ofLp x) shift < R
    rw [dist_eq_norm, pi_norm_lt_iff hR_pos]
    intro i
    have hi := (PiLp.norm_apply_le (p := (2 : ENNReal))
      ((WithLp.equiv 2 (Fin 4 → ℝ)).symm ((WithLp.equiv 2 (Fin 4 → ℝ)) x - shift)) i).trans hb
    have hlt : Rf < R := by
      dsimp [R]
      linarith [le_max_left Rf Rg, le_max_left (max Rf Rg) 0]
    exact hi.trans_lt hlt
  have hg₁_supp : Function.support (g₁ : PauliJordan.Position → ℝ) ⊆ WithLp.ofLp ⁻¹' O := by
    intro x hx
    rw [Function.mem_support] at hx
    change poincareActTestFn (shift, (1 : SL2C)) g₀ x ≠ 0 at hx
    rw [poincareActTestFn_translation_apply] at hx
    have hb := hRg (subset_tsupport _ hx)
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    change dist (WithLp.ofLp x) shift < R
    rw [dist_eq_norm, pi_norm_lt_iff hR_pos]
    intro i
    have hi := (PiLp.norm_apply_le (p := (2 : ENNReal))
      ((WithLp.equiv 2 (Fin 4 → ℝ)).symm ((WithLp.equiv 2 (Fin 4 → ℝ)) x - shift)) i).trans hb
    have hlt : Rg < R := by
      dsimp [R]
      linarith [le_max_right Rf Rg, le_max_left (max Rf Rg) 0]
    exact hi.trans_lt hlt
  have him₁ : 0 < (inner ℂ (massShellRestriction 1 one_pos f₁)
      (massShellRestriction 1 one_pos g₁)).im := by
    dsimp only [f₁, g₁]
    rw [← oneParticleTranslation_restriction, ← oneParticleTranslation_restriction,
      (oneParticleTranslation 1 one_pos shift).inner_map_map]
    exact him₀
  have hnf₁_pos : 0 < ‖massShellRestriction 1 one_pos f₁‖ := by
    rw [norm_pos_iff]
    intro h0
    rw [h0, inner_zero_left, Complex.zero_im] at him₁
    exact lt_irrefl 0 him₁
  let lam : ℝ := max (4 / ‖massShellRestriction 1 one_pos f₁‖)
    (Real.pi * ‖massShellRestriction 1 one_pos g₁‖ /
      (inner ℂ (massShellRestriction 1 one_pos f₁) (massShellRestriction 1 one_pos g₁)).im + 1)
  have hlam_pos : 0 < lam := lt_of_lt_of_le (div_pos (by norm_num) hnf₁_pos) (le_max_left _ _)
  let mu : ℝ := Real.pi /
    (2 * lam * (inner ℂ (massShellRestriction 1 one_pos f₁) (massShellRestriction 1 one_pos g₁)).im)
  have hmu_pos : 0 < mu := by
    dsimp only [mu]
    exact div_pos Real.pi_pos (mul_pos (mul_pos two_pos hlam_pos) him₁)
  let f : SchwartzSpace4 := lam • f₁
  let g : SchwartzSpace4 := mu • g₁
  let u₁ : OneParticleSpace 1 one_pos := massShellRestriction 1 one_pos f
  let v₁ : OneParticleSpace 1 one_pos := massShellRestriction 1 one_pos g
  have hf_supp : Function.support (f : PauliJordan.Position → ℝ) ⊆ WithLp.ofLp ⁻¹' O := by
    intro x hx
    apply hf₁_supp
    rw [Function.mem_support] at hx ⊢
    intro h0
    apply hx
    change lam * f₁ x = 0
    rw [h0, mul_zero]
  have hg_supp : Function.support (g : PauliJordan.Position → ℝ) ⊆ WithLp.ofLp ⁻¹' O := by
    intro x hx
    apply hg₁_supp
    rw [Function.mem_support] at hx ⊢
    intro h0
    apply hx
    change mu * g₁ x = 0
    rw [h0, mul_zero]
  have hu₁_norm_ge : (4 : ℝ) ≤ ‖u₁‖ := by
    dsimp only [u₁, f]
    rw [massShellRestriction_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hlam_pos]
    have h1 : 4 / ‖massShellRestriction 1 one_pos f₁‖ ≤ lam := le_max_left _ _
    exact (div_le_iff₀ hnf₁_pos).mp h1
  have hv₁_norm_le : ‖v₁‖ ≤ 1 / 2 := by
    dsimp only [v₁, g]
    rw [massShellRestriction_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hmu_pos]
    have h1 : Real.pi * ‖massShellRestriction 1 one_pos g₁‖ /
        (inner ℂ (massShellRestriction 1 one_pos f₁) (massShellRestriction 1 one_pos g₁)).im ≤
        lam := by
      have := le_max_right (4 / ‖massShellRestriction 1 one_pos f₁‖)
        (Real.pi * ‖massShellRestriction 1 one_pos g₁‖ /
          (inner ℂ (massShellRestriction 1 one_pos f₁) (massShellRestriction 1 one_pos g₁)).im + 1)
      linarith
    have h2 : Real.pi * ‖massShellRestriction 1 one_pos g₁‖ ≤
        lam * (inner ℂ (massShellRestriction 1 one_pos f₁)
          (massShellRestriction 1 one_pos g₁)).im :=
      (div_le_iff₀ him₁).mp h1
    dsimp only [mu]
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (mul_pos two_pos hlam_pos) him₁)]
    linarith
  have him_uv : (inner ℂ u₁ v₁).im = Real.pi / 2 := by
    dsimp only [u₁, v₁, f, g]
    rw [massShellRestriction_smul, massShellRestriction_smul,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    dsimp only [mu]
    field_simp [hlam_pos.ne', him₁.ne']
  let u : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos := blaschkeUnitary f
  obtain ⟨huO, huL, huR, huΩ_hasSum⟩ := blaschkeUnitary_props f O hf_supp
  have hdom : u (vacuum (OneParticleSpace 1 one_pos)) ∈
      (fockBoostGroup 1 one_pos).generator.domain :=
    blaschkeUnitary_mem_boostDomain f huΩ_hasSum
  obtain ⟨hnon_weyl_state, hnon_weyl_op⟩ :=
    blaschkeUnitary_non_weyl f hu₁_norm_ge huL huΩ_hasSum
  have hpos_O : 0 < arakiRelativeEntropy
      (boundedRegionUnitaryRelativeData 1 one_pos O hO_open hOne hObdd u huO huL huR) := by
    rw [pos_iff_ne_zero]
    intro hz
    have hsame := (arakiRelativeEntropy_eq_zero_iff _).mp hz
    let a : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos :=
      wedgeWeylUnitary 1 one_pos g
    have haO : a ∈ regionVN 1 one_pos O :=
      le_bicommutantVN _ (FreeScalarLocalAlgebras.generator_mem 1 one_pos
        (WithLp.ofLp ⁻¹' O) g hg_supp 1)
    have hst := hsame a haO
    rw [boundedRegionUnitaryRelativeData_psi, boundedRegionUnitaryRelativeData_phi] at hst
    let Ω : ScalarFockSpace 1 one_pos := vacuum (OneParticleSpace 1 one_pos)
    have hvac_re : (inner ℂ Ω (a Ω)).re = Real.exp (-(‖v₁‖ ^ 2 / 2)) := by
      change (inner ℂ (vacuum (OneParticleSpace 1 one_pos))
        (wedgeWeylState 1 one_pos g : BoseFockSpace (OneParticleSpace 1 one_pos))).re = _
      rw [wedgeWeylState_eq_expVec, inner_smul_right, ← expVec_zero, inner_expVec, inner_zero_left,
        Complex.exp_zero, mul_one, ← Complex.ofReal_exp, Complex.ofReal_re]
    have hvac_pos : (0 : ℝ) < (inner ℂ Ω (a Ω)).re := by
      rw [hvac_re]
      exact Real.exp_pos _
    have hu_re_neg : (inner ℂ (u Ω) (a (u Ω))).re < 0 :=
      blaschkeUnitary_expectation_neg f g hu₁_norm_ge hv₁_norm_le him_uv huΩ_hasSum
    have hre_eq : (inner ℂ (u Ω) (a (u Ω))).re = (inner ℂ Ω (a Ω)).re :=
      congrArg Complex.re hst
    linarith
  obtain ⟨_, _, hle_boost, _⟩ := bounded_region_unitary_arakiRelativeEntropy_le_boost_energy
    1 one_pos hO_open hOne hObdd hOW u huO huL huR hdom
  obtain ⟨_, _, hfin_W⟩ := wedge_unitary_arakiRelativeEntropy_eq_boost_energy 1 one_pos u
    (bicommutantVN_regionAlgebra_mono 1 one_pos hOW huO) huL huR hdom
  obtain ⟨N, hsub, htend⟩ :=
    bounded_region_unitary_arakiRelativeEntropy_tendsto_wedge_of_compact_closure
      1 one_pos hObdd hO_cl wedgeExhaustion wedgeExhaustion_open wedgeExhaustion_nonempty
      wedgeExhaustion_bounded wedgeExhaustion_mono wedgeExhaustion_iUnion u huO huL huR
  exact ⟨O, hO_open, hOne, hObdd, hOW, u, huO, huL, huR, hdom,
    hnon_weyl_state, hnon_weyl_op, hpos_O, hle_boost, hfin_W, N, hsub, htend⟩

theorem bounded_region_causalComplement_unitary_witness :
    ∃ (O V : Set MinkowskiSpace) (hO : IsOpen O) (hOne : O.Nonempty)
      (hObdd : Bornology.IsBounded O) (hVO : V ⊆ causalComplement O)
      (hVW : V ⊆ rightRindlerWedge)
      (u : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos)
      (huV : u ∈ regionVN 1 one_pos V) (huL : star u * u = 1) (huR : u * star u = 1),
      O ⊆ rightRindlerWedge ∧
      arakiRelativeEntropy
        (boundedRegionCommutantUnitaryRelativeData 1 one_pos O hO hOne hObdd u
          (regionVN_le_commutant_of_subset_causalComplement 1 one_pos hVO huV) huL huR) = 0 ∧
      0 < arakiRelativeEntropy
        (wedgeUnitaryRelativeData 1 one_pos u
          (bicommutantVN_regionAlgebra_mono 1 one_pos hVW huV) huL huR) ∧
      arakiRelativeEntropy
        (wedgeUnitaryRelativeData 1 one_pos u
          (bicommutantVN_regionAlgebra_mono 1 one_pos hVW huV) huL huR) < ⊤ := by
  obtain ⟨f, _, hsf, -, -, -, -, him, -⟩ :=
    PhysProof.FreeScalarTimelikeNoncommutation.exists_disjoint_timelike_noncommuting 1 one_pos
  obtain ⟨Rf, hRf⟩ := hsf.isCompact.isBounded.subset_closedBall (0 : PauliJordan.Position)
  let R : ℝ := max Rf 0 + 2
  have hRpos : 0 < R := by dsimp [R]; positivity
  let shift : MinkowskiSpace := ![0, 6 * R, 0, 0]
  let f' : SchwartzSpace4 := poincareActTestFn (transCover shift) f
  let O : Set MinkowskiSpace := Metric.ball (![0, 2 * R, 0, 0] : MinkowskiSpace) R
  let V : Set MinkowskiSpace := Metric.ball shift R
  have hO : IsOpen O := Metric.isOpen_ball
  have hOne : O.Nonempty := ⟨![0, 2 * R, 0, 0], Metric.mem_ball_self hRpos⟩
  have hObdd : Bornology.IsBounded O := Metric.isBounded_ball
  have hOW : O ⊆ rightRindlerWedge := by
    intro x hx
    have hlt : ‖x - ![0, 2 * R, 0, 0]‖ < R := by simpa [O, Metric.mem_ball, dist_eq_norm] using hx
    have h0 : |x 0| < R := by
      have := (norm_le_pi_norm (x - ![0, 2 * R, 0, 0]) 0).trans_lt hlt
      simpa using this
    have h1 : |x 1 - 2 * R| < R := by
      have := (norm_le_pi_norm (x - ![0, 2 * R, 0, 0]) 1).trans_lt hlt
      simpa using this
    change |x 0| < x 1
    linarith [(abs_lt.mp h1).1]
  have hVW : V ⊆ rightRindlerWedge := by
    intro x hx
    have hlt : ‖x - shift‖ < R := by simpa [V, Metric.mem_ball, dist_eq_norm] using hx
    have h0 : |x 0| < R := by
      have := (norm_le_pi_norm (x - shift) 0).trans_lt hlt
      simpa [shift] using this
    have h1 : |x 1 - 6 * R| < R := by
      have := (norm_le_pi_norm (x - shift) 1).trans_lt hlt
      simpa [shift] using this
    change |x 0| < x 1
    linarith [(abs_lt.mp h1).1]
  have hVO : V ⊆ causalComplement O := by
    intro x hx y hy
    have hxlt : ‖x - shift‖ < R := by simpa [V, Metric.mem_ball, dist_eq_norm] using hx
    have hylt : ‖y - ![0, 2 * R, 0, 0]‖ < R := by simpa [O, Metric.mem_ball, dist_eq_norm] using hy
    have hx0 : |x 0| < R := by
      have := (norm_le_pi_norm (x - shift) 0).trans_lt hxlt
      simpa [shift] using this
    have hx1 : |x 1 - 6 * R| < R := by
      have := (norm_le_pi_norm (x - shift) 1).trans_lt hxlt
      simpa [shift] using this
    have hy0 : |y 0| < R := by
      have := (norm_le_pi_norm (y - ![0, 2 * R, 0, 0]) 0).trans_lt hylt
      simpa using this
    have hy1 : |y 1 - 2 * R| < R := by
      have := (norm_le_pi_norm (y - ![0, 2 * R, 0, 0]) 1).trans_lt hylt
      simpa using this
    have ht : |x 0 - y 0| < 2 * R := by
      have htri : |x 0 - y 0| ≤ |x 0| + |y 0| := abs_sub (x 0) (y 0)
      linarith
    have ht_sq : (x 0 - y 0) ^ 2 < (2 * R) ^ 2 := by
      rw [← sq_abs (x 0 - y 0)]
      exact sq_lt_sq' (by linarith [abs_nonneg (x 0 - y 0)]) ht
    have hs : 2 * R < x 1 - y 1 := by
      linarith [(abs_lt.mp hx1).1, (abs_lt.mp hy1).2]
    have hs_sq : (2 * R) ^ 2 < (x 1 - y 1) ^ 2 := by nlinarith
    change 0 < lorentzInner (x - y) (x - y)
    rw [lorentzInner_self_eq]
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg (x 2 - y 2), sq_nonneg (x 3 - y 3)]
  have hfV : Function.support (f' : PauliJordan.Position → ℝ) ⊆ WithLp.ofLp ⁻¹' V :=
    trans_support_subset_ball shift f hRf (by dsimp [R]; linarith [le_max_left Rf 0])
  let u : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos :=
    wedgeWeylUnitary 1 one_pos f'
  have huV : u ∈ regionVN 1 one_pos V :=
    le_bicommutantVN _
      (FreeScalarLocalAlgebras.generator_mem 1 one_pos (WithLp.ofLp ⁻¹' V) f' hfV 1)
  have huL : star u * u = 1 := wedgeWeylUnitary_star_mul 1 one_pos f'
  have huR : u * star u = 1 := wedgeWeylUnitary_mul_star 1 one_pos f'
  have hzero := bounded_region_unitary_arakiRelativeEntropy_eq_zero_of_causalComplement
    1 one_pos hO hOne hObdd hVO u huV huL huR
  have hfW : Function.support (f' : PauliJordan.Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' rightRindlerWedge := fun x hx => hVW (hfV hx)
  have hfne : massShellRestriction 1 one_pos f' ≠ 0 := by
    dsimp only [f']
    rw [← poincareOneParticle_restriction]
    intro h0
    have hf0 : massShellRestriction 1 one_pos f = 0 := by
      apply (poincareOneParticle 1 one_pos (transCover shift)).injective
      simpa only [map_zero] using h0
    rw [hf0, inner_zero_left, Complex.zero_im] at him
    exact lt_irrefl 0 him
  have hsame_W : arakiRelativeEntropy
      (wedgeUnitaryRelativeData 1 one_pos u
        (bicommutantVN_regionAlgebra_mono 1 one_pos hVW huV) huL huR) =
      arakiRelativeEntropy (wedgeWeylRelativeData 1 one_pos f' hfW) :=
    arakiRelativeEntropy_eq_of_same_data rfl rfl rfl
  have hpos_W : 0 < arakiRelativeEntropy
      (wedgeUnitaryRelativeData 1 one_pos u
        (bicommutantVN_regionAlgebra_mono 1 one_pos hVW huV) huL huR) := by
    rw [hsame_W, pos_iff_ne_zero]
    intro hz
    exact hfne ((wedge_coherent_arakiRelativeEntropy 1 one_pos f' hfW).2.2.2.2.1.mp hz)
  have hfin_W : arakiRelativeEntropy
      (wedgeUnitaryRelativeData 1 one_pos u
        (bicommutantVN_regionAlgebra_mono 1 one_pos hVW huV) huL huR) < ⊤ := by
    rw [hsame_W]
    exact (wedge_coherent_arakiRelativeEntropy 1 one_pos f' hfW).2.2.2.1
  exact ⟨O, V, hO, hOne, hObdd, hVO, hVW, u, huV, huL, huR, hOW, hzero, hpos_W, hfin_W⟩

end ConcreteWitnesses

assert_pure_kernel regionVN
assert_pure_kernel regionVN_le_commutant_of_subset_causalComplement
assert_pure_kernel regionVN_vacuum_cyclic
assert_pure_kernel regionVN_vacuum_separating_of_open_causalComplement
assert_pure_kernel regionVN_vacuum_separating_of_bounded
assert_pure_kernel boundedRegionVacuumData
assert_pure_kernel boundedRegionStandardModularData
assert_pure_kernel boundedRegionCoherentRelativeData
assert_pure_kernel boundedRegionUnitaryRelativeData
assert_pure_kernel poincareWedgeStandardModularData
assert_pure_kernel poincareWedgeUnitaryRelativeData
assert_pure_kernel boundedRegionCommutantUnitaryRelativeData
assert_pure_kernel wedgeExhaustion
assert_pure_kernel wedgeExhaustion_open
assert_pure_kernel wedgeExhaustion_nonempty
assert_pure_kernel wedgeExhaustion_bounded
assert_pure_kernel wedgeExhaustion_mono
assert_pure_kernel wedgeExhaustion_iUnion
assert_pure_kernel graphProjection_tendsto_of_increasing_algebras
assert_pure_kernel arakiApprox_tendsto_of_increasing_algebras
assert_pure_kernel arakiRelativeEntropy_tendsto_of_increasing_algebras
assert_pure_kernel wedge_exhaustion_commutant_eq
assert_pure_kernel poincare_wedge_exhaustion_commutant_eq
assert_pure_kernel bounded_region_coherent_arakiRelativeEntropy_lt_top
assert_pure_kernel bounded_region_coherent_arakiRelativeEntropy_mono
assert_pure_kernel bounded_region_coherent_arakiRelativeEntropy_le_wedge
assert_pure_kernel bounded_region_coherent_arakiRelativeEntropy_le_poincareWedge
assert_pure_kernel bounded_region_coherent_arakiRelativeEntropy_eq_zero_of_causalComplement
assert_pure_kernel bounded_region_coherent_arakiRelativeEntropy_tendsto_wedge
assert_pure_kernel bounded_region_coherent_arakiRelativeEntropy_tendsto_poincareWedge
assert_pure_kernel bounded_region_unitary_arakiRelativeEntropy_mono
assert_pure_kernel bounded_region_unitary_arakiRelativeEntropy_le_wedge
assert_pure_kernel bounded_region_unitary_arakiRelativeEntropy_le_boost_energy
assert_pure_kernel bounded_region_unitary_arakiRelativeEntropy_le_poincareWedge
assert_pure_kernel bounded_region_commutant_unitary_arakiRelativeEntropy_eq_zero
assert_pure_kernel bounded_region_unitary_arakiRelativeEntropy_eq_zero_of_causalComplement
assert_pure_kernel bounded_region_unitary_arakiRelativeEntropy_tendsto_wedge
assert_pure_kernel bounded_region_unitary_arakiRelativeEntropy_tendsto_boost_energy
assert_pure_kernel bounded_region_unitary_arakiRelativeEntropy_tendsto_poincareWedge
assert_pure_kernel bounded_region_unitary_arakiRelativeEntropy_tendsto_wedge_of_compact_closure
assert_pure_kernel bounded_region_reeh_schlieder_witness
assert_pure_kernel bounded_region_coherent_nonzero_and_exhaustion_witness
assert_pure_kernel bounded_region_causalComplement_zero_vs_wedge_pos_witness
assert_pure_kernel bounded_region_unitary_boost_energy_witness
assert_pure_kernel bounded_region_non_weyl_unitary_witness
assert_pure_kernel bounded_region_causalComplement_unitary_witness

assert_statement_coupled graphProjection_tendsto_of_increasing_algebras
  [graphProjection, RelativeCyclicSeparatingData, VonNeumannAlgebra.commutant]
assert_statement_coupled arakiApprox_tendsto_of_increasing_algebras
  [arakiApprox, RelativeCyclicSeparatingData, VonNeumannAlgebra.commutant]
assert_statement_coupled arakiRelativeEntropy_tendsto_of_increasing_algebras
  [arakiRelativeEntropy, RelativeCyclicSeparatingData, VonNeumannAlgebra.commutant]
assert_statement_coupled regionVN_le_commutant_of_subset_causalComplement
  [regionVN, causalComplement, VonNeumannAlgebra.commutant]
assert_statement_coupled regionVN_vacuum_cyclic
  [regionVN, vacuum]
assert_statement_coupled regionVN_vacuum_separating_of_open_causalComplement
  [regionVN, causalComplement, vacuum]
assert_statement_coupled regionVN_vacuum_separating_of_bounded
  [regionVN, vacuum]
assert_statement_coupled wedge_exhaustion_commutant_eq
  [regionVN, wedgeVN, rightRindlerWedge, VonNeumannAlgebra.commutant]
assert_statement_coupled poincare_wedge_exhaustion_commutant_eq
  [regionVN, poincareWedgeVN, poincareActOnRegion, rightRindlerWedge, VonNeumannAlgebra.commutant]
assert_statement_coupled bounded_region_coherent_arakiRelativeEntropy_lt_top
  [arakiRelativeEntropy, boundedRegionCoherentRelativeData]
assert_statement_coupled bounded_region_coherent_arakiRelativeEntropy_mono
  [arakiRelativeEntropy, boundedRegionCoherentRelativeData]
assert_statement_coupled bounded_region_coherent_arakiRelativeEntropy_le_wedge
  [arakiRelativeEntropy, boundedRegionCoherentRelativeData, shiftedWedgeCutRelativeData,
   cutWedgeModularEnergy, rightRindlerWedge]
assert_statement_coupled bounded_region_coherent_arakiRelativeEntropy_le_poincareWedge
  [arakiRelativeEntropy, boundedRegionCoherentRelativeData, poincareWedgeCutRelativeData,
   cutWedgeModularEnergy, poincareActOnRegion, rightRindlerWedge]
assert_statement_coupled bounded_region_coherent_arakiRelativeEntropy_eq_zero_of_causalComplement
  [arakiRelativeEntropy, boundedRegionCoherentRelativeData, causalComplement]
assert_statement_coupled bounded_region_coherent_arakiRelativeEntropy_tendsto_wedge
  [arakiRelativeEntropy, boundedRegionCoherentRelativeData, shiftedWedgeCutRelativeData,
   rightRindlerWedge]
assert_statement_coupled bounded_region_coherent_arakiRelativeEntropy_tendsto_poincareWedge
  [arakiRelativeEntropy, boundedRegionCoherentRelativeData, poincareWedgeCutRelativeData,
   poincareActOnRegion, rightRindlerWedge]
assert_statement_coupled bounded_region_unitary_arakiRelativeEntropy_mono
  [arakiRelativeEntropy, boundedRegionUnitaryRelativeData, regionVN]
assert_statement_coupled bounded_region_unitary_arakiRelativeEntropy_le_wedge
  [arakiRelativeEntropy, boundedRegionUnitaryRelativeData, wedgeUnitaryRelativeData,
   regionVN, rightRindlerWedge]
assert_statement_coupled bounded_region_unitary_arakiRelativeEntropy_le_boost_energy
  [arakiRelativeEntropy, boundedRegionUnitaryRelativeData, wedgeUnitaryRelativeData,
   fockBoostGroup, regionVN, rightRindlerWedge]
assert_statement_coupled bounded_region_unitary_arakiRelativeEntropy_le_poincareWedge
  [arakiRelativeEntropy, boundedRegionUnitaryRelativeData, poincareWedgeUnitaryRelativeData,
   regionVN, poincareActOnRegion, rightRindlerWedge]
assert_statement_coupled bounded_region_commutant_unitary_arakiRelativeEntropy_eq_zero
  [arakiRelativeEntropy, boundedRegionCommutantUnitaryRelativeData, regionVN]
assert_statement_coupled bounded_region_unitary_arakiRelativeEntropy_eq_zero_of_causalComplement
  [arakiRelativeEntropy, boundedRegionCommutantUnitaryRelativeData, regionVN, causalComplement]
assert_statement_coupled bounded_region_unitary_arakiRelativeEntropy_tendsto_wedge
  [arakiRelativeEntropy, boundedRegionUnitaryRelativeData, wedgeUnitaryRelativeData,
   regionVN, rightRindlerWedge]
assert_statement_coupled bounded_region_unitary_arakiRelativeEntropy_tendsto_boost_energy
  [arakiRelativeEntropy, boundedRegionUnitaryRelativeData, fockBoostGroup,
   regionVN, rightRindlerWedge]
assert_statement_coupled bounded_region_unitary_arakiRelativeEntropy_tendsto_poincareWedge
  [arakiRelativeEntropy, boundedRegionUnitaryRelativeData, poincareWedgeUnitaryRelativeData,
   regionVN, poincareActOnRegion, rightRindlerWedge]
assert_statement_coupled
  bounded_region_unitary_arakiRelativeEntropy_tendsto_wedge_of_compact_closure
  [arakiRelativeEntropy, boundedRegionUnitaryRelativeData, wedgeUnitaryRelativeData,
   regionVN, rightRindlerWedge]
assert_statement_coupled bounded_region_reeh_schlieder_witness
  [regionVN, wedgeExhaustion, rightRindlerWedge, vacuum]
assert_statement_coupled bounded_region_coherent_nonzero_and_exhaustion_witness
  [arakiRelativeEntropy, boundedRegionCoherentRelativeData, shiftedWedgeCutRelativeData,
   wedgeExhaustion, rightRindlerWedge]
assert_statement_coupled bounded_region_causalComplement_zero_vs_wedge_pos_witness
  [arakiRelativeEntropy, boundedRegionCoherentRelativeData, shiftedWedgeCutRelativeData,
   wedgeExhaustion, causalComplement, rightRindlerWedge]
assert_statement_coupled bounded_region_unitary_boost_energy_witness
  [arakiRelativeEntropy, boundedRegionUnitaryRelativeData, wedgeUnitaryRelativeData,
   fockBoostGroup, regionVN, rightRindlerWedge]
assert_statement_coupled bounded_region_non_weyl_unitary_witness
  [arakiRelativeEntropy, boundedRegionUnitaryRelativeData, wedgeUnitaryRelativeData,
   wedgeWeylState, wedgeWeylUnitary, fockBoostGroup, wedgeExhaustion, regionVN, rightRindlerWedge]
assert_statement_coupled bounded_region_causalComplement_unitary_witness
  [arakiRelativeEntropy, boundedRegionCommutantUnitaryRelativeData, wedgeUnitaryRelativeData,
   regionVN, causalComplement, rightRindlerWedge]

end

end PhysProof.Physics.QFT.FreeField.BoundedRegionRelativeEntropy
