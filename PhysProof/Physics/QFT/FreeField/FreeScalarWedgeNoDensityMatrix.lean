import PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar
import PhysProof.Physics.QFT.FreeField.FockWeakMixing
import PhysProof.Analysis.HilbertSchmidt
import PhysProof.Foundations.ItFromBit.InfiniteBuschTheorem
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel

/-! Vacuum Wedge Has No Density Matrix — One right Rindler wedge of one massive flat 4D free scalar field has no density-operator trace representation on B(K); usual entropy lacks a density matrix, not claiming an infinite value. -/

namespace PhysProof.Physics.QFT.FreeField.FreeScalarWedgeNoDensityMatrix

open Filter MeasureTheory Set Topology
open PhysProof.BoseFockSpace PhysProof.FockAntiunitary PhysProof.FreeScalarLocalAlgebras
open PhysProof.FreeScalarVacuumAlgebraNet
open PhysProof.ModularTheory.BoundedRecovery
open PhysProof.Analysis.ModularTheory.FiniteGNSBridge
open PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar
open scoped BigOperators Matrix ComplexConjugate ENNReal

noncomputable section

universe u v w

section Definitions

def InStateCentralizer {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (xi : H) (a : H →L[ℂ] H) : Prop :=
  a ∈ M ∧ ∀ b : H →L[ℂ] H, b ∈ M →
    inner ℂ xi ((a * b) xi) = inner ℂ xi ((b * a) xi)

def InTomitaAdjointGraph {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (xi : H) (x y : H) : Prop :=
  ∀ a : H →L[ℂ] H, a ∈ M → inner ℂ y (a xi) = inner ℂ ((star a) xi) x

def canonicalHilbertIndex (K : Type u) [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] : Set K :=
  Classical.choose (exists_hilbertBasis ℂ K)

def canonicalHilbertBasis (K : Type u) [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] :
    HilbertBasis (canonicalHilbertIndex K) ℂ K :=
  Classical.choose (Classical.choose_spec (exists_hilbertBasis ℂ K))

def operatorTrace {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (T : K →L[ℂ] K) : ℂ :=
  ∑' i : canonicalHilbertIndex K,
    inner ℂ (canonicalHilbertBasis K i) (T (canonicalHilbertBasis K i))

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure DensityOperatorOn (K : Type u) [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] where
  op : K →L[ℂ] K
  nonneg : 0 ≤ op
  traceClass : PhysProof.Analysis.IsTraceClass op
  trace_one : operatorTrace op = 1

end Definitions

section Part1Algebra

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem inner_apply_self_eq_star (xi : H) (T : H →L[ℂ] H) :
    inner ℂ (T xi) xi = inner ℂ xi ((star T) xi) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem inStateCentralizer_star (M : VonNeumannAlgebra H) (xi : H)
    {a : H →L[ℂ] H} (ha : InStateCentralizer M xi a) :
    InStateCentralizer M xi (star a) := by
  refine ⟨star_mem ha.1, fun b hb => ?_⟩
  have h := congrArg (starRingEnd ℂ) (ha.2 (star b) (star_mem hb))
  rw [inner_conj_symm, inner_conj_symm, inner_apply_self_eq_star, inner_apply_self_eq_star,
    star_mul, star_mul, star_star] at h
  exact h.symm

theorem inTomitaAdjointGraph_iff_halfGraph (S : StandardModularData H) (x y : H) :
    InTomitaAdjointGraph S.M S.xi x y ↔ (S.J x, y) ∈ S.D.halfGraph := by
  constructor
  · intro h
    rw [S.D.halfGraph_adjoint_iff]
    intro u q huq
    have hmem : (u, S.J q) ∈ closure {p : H × H | ∃ a : H →L[ℂ] H,
        a ∈ S.M ∧ p = (a S.xi, (star a) S.xi)} := by
      rw [S.tomita_graph]
      exact ⟨q, huq, rfl⟩
    have hcl : IsClosed {p : H × H | inner ℂ y p.1 = inner ℂ p.2 x} :=
      isClosed_eq (continuous_const.inner continuous_fst) (continuous_snd.inner continuous_const)
    have heq : inner ℂ y u = inner ℂ (S.J q) x :=
      closure_minimal (by rintro _ ⟨a, ha, rfl⟩; exact h a ha) hcl hmem
    rw [heq, S.J_inner_flip]
  · intro h a ha
    have hsym := S.D.halfGraph_symmetric h (S.core_halfGraph a ha)
    rw [hsym, antiunitary_inner, Complex.star_def, inner_conj_symm]

theorem tomita_adjoint_of_inStateCentralizer (S : StandardModularData H)
    {a : H →L[ℂ] H} (ha : InStateCentralizer S.M S.xi a) :
    InTomitaAdjointGraph S.M S.xi ((star a) S.xi) (a S.xi) ∧
    InTomitaAdjointGraph S.M S.xi (a S.xi) ((star a) S.xi) ∧
    (a S.xi, a S.xi) ∈ S.D.halfGraph := by
  have hstar : InStateCentralizer S.M S.xi (star a) :=
    inStateCentralizer_star S.M S.xi ha
  have h1 : InTomitaAdjointGraph S.M S.xi ((star a) S.xi) (a S.xi) := by
    intro b hb
    have hL : inner ℂ (a S.xi) (b S.xi) = inner ℂ S.xi ((star a * b) S.xi) := by
      change inner ℂ (a S.xi) (b S.xi) = inner ℂ S.xi ((star a) (b S.xi))
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have hR : inner ℂ ((star b) S.xi) ((star a) S.xi) = inner ℂ S.xi ((b * star a) S.xi) := by
      change inner ℂ ((star b) S.xi) ((star a) S.xi) = inner ℂ S.xi (b ((star a) S.xi))
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    rw [hL, hR]
    exact hstar.2 b hb
  have h2 : InTomitaAdjointGraph S.M S.xi (a S.xi) ((star a) S.xi) := by
    intro b hb
    have hL : inner ℂ ((star a) S.xi) (b S.xi) = inner ℂ S.xi ((a * b) S.xi) := by
      change inner ℂ ((star a) S.xi) (b S.xi) = inner ℂ S.xi (a (b S.xi))
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    have hR : inner ℂ ((star b) S.xi) (a S.xi) = inner ℂ S.xi ((b * a) S.xi) := by
      change inner ℂ ((star b) S.xi) (a S.xi) = inner ℂ S.xi (b (a S.xi))
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    rw [hL, hR]
    exact ha.2 b hb
  have hA : (a S.xi, S.J ((star a) S.xi)) ∈ S.D.halfGraph :=
    S.core_halfGraph a ha.1
  have hB : (S.J ((star a) S.xi), a S.xi) ∈ S.D.halfGraph :=
    (inTomitaAdjointGraph_iff_halfGraph S ((star a) S.xi) (a S.xi)).mp h1
  have hdiff : (a S.xi - S.J ((star a) S.xi), S.J ((star a) S.xi) - a S.xi) ∈ S.D.halfGraph :=
    S.D.halfGraph_sub hA hB
  have hnn := S.D.halfGraph_nonneg hdiff
  have hneg : S.J ((star a) S.xi) - a S.xi = -(a S.xi - S.J ((star a) S.xi)) := by abel
  rw [hneg, inner_neg_right, Complex.neg_re] at hnn
  change 0 ≤ -RCLike.re (inner ℂ (a S.xi - S.J ((star a) S.xi))
    (a S.xi - S.J ((star a) S.xi))) at hnn
  rw [← norm_sq_eq_re_inner] at hnn
  have hnorm0 : ‖a S.xi - S.J ((star a) S.xi)‖ = 0 := by
    nlinarith [norm_nonneg (a S.xi - S.J ((star a) S.xi))]
  have hJeq : S.J ((star a) S.xi) = a S.xi :=
    (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
  rw [hJeq] at hA
  exact ⟨h1, h2, hA⟩

theorem modularFlow_fixes_vector_of_inStateCentralizer (S : StandardModularData H)
    {a : H →L[ℂ] H} (ha : InStateCentralizer S.M S.xi a) (t : ℝ) :
    S.D.unitary t (a S.xi) = a S.xi := by
  have hhg : (a S.xi, a S.xi) ∈ S.D.halfGraph :=
    (tomita_adjoint_of_inStateCentralizer S ha).2.2
  have hres2 := (S.D.halfGraph_iff_resolvent (a S.xi) (a S.xi)).mp hhg
  rw [map_add] at hres2
  have hres : S.D.calculus halfResolvent (a S.xi) = (1 / 2 : ℂ) • a S.xi := by
    calc S.D.calculus halfResolvent (a S.xi)
        = (1 / 2 : ℂ) • (S.D.calculus halfResolvent (a S.xi) +
            S.D.calculus halfResolvent (a S.xi)) := by
          rw [smul_add, ← add_smul]
          norm_num
      _ = (1 / 2 : ℂ) • a S.xi := by rw [hres2]
  have hsupp : S.D.HasSpectralSupport {0} (a S.xi) := by
    intro f hf
    apply S.D.kernel_of_separated_zero centeredHalfResolvent 0
      centeredHalfResolvent_separated _ f (hf 0 (mem_singleton 0))
    rw [realMultiplier_centeredHalfResolvent, map_sub, map_smul, map_one,
      _root_.sub_apply, _root_.smul_apply, _root_.one_apply_eq_self, hres, sub_self]
  have hfix := hsupp (spectralCharacter t - 1) (by
    intro u hu
    rcases mem_singleton_iff.mp hu with rfl
    simp)
  simpa only [map_sub, map_one, _root_.sub_apply, _root_.one_apply_eq_self,
    sub_eq_zero, RealSpectralCalculus.unitary] using hfix

theorem modularFlow_fixes_op_of_inStateCentralizer (S : StandardModularData H)
    {a : H →L[ℂ] H} (ha : InStateCentralizer S.M S.xi a) (t : ℝ) :
    S.sigma t a = a := by
  have hmem : S.sigma t a - a ∈ S.M :=
    sub_mem (S.modular_covariance t a ha.1) ha.1
  have hzero : (S.sigma t a - a) S.xi = 0 := by
    change S.D.unitary t (a (S.D.unitary (-t) S.xi)) - a S.xi = 0
    rw [S.fixes_xi (-t), modularFlow_fixes_vector_of_inStateCentralizer S ha t, sub_self]
  exact sub_eq_zero.mp (S.separating _ hmem hzero)

end Part1Algebra

section Part2Physics

private theorem xBoost_lorentzShellMap_zero (m : ℝ) (s : ℝ) (p : PauliJordan.Momentum) :
    lorentzShellMap m (sl2c_to_lorentz (xBoost s)) p 0 =
      Real.sinh s * MassShellLorentz.energy m p + Real.cosh s * p 0 := by
  change (MassShellLorentz.transposeLorentz (sl2c_to_lorentz (xBoost s))).val.mulVec
    (WithLp.ofLp (MassShellLorentz.shell m p)) 1 = _
  rw [MassShellLorentz.transposeLorentz_val, sl2c_to_lorentz_xBoost_transpose,
    sl2c_to_lorentz_xBoost_val]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  change Real.sinh s * MassShellLorentz.energy m p + Real.cosh s * p 0 + 0 * p 1 + 0 * p 2 = _
  ring

private theorem xBoost_lorentzShellMap_escapes_closedBall (m : ℝ) (hm : 0 < m)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ S₀ : ℝ, ∀ s : ℝ, S₀ ≤ s → ∀ p : PauliJordan.Momentum,
      p ∈ Metric.closedBall (0 : PauliJordan.Momentum) R →
      lorentzShellMap m (sl2c_to_lorentz (xBoost s)) p ∉
        Metric.closedBall (0 : PauliJordan.Momentum) R := by
  let B : ℝ := 2 * R + m
  have hB : 0 < B := by dsimp only [B]; linarith
  let S₀ : ℝ := max 0 (Real.log (2 * B * (R + B / 2 + 1) / m ^ 2))
  refine ⟨S₀, fun s hs p hp hmem => ?_⟩
  have hs0 : 0 ≤ s := le_trans (le_max_left _ _) hs
  have hslog : Real.log (2 * B * (R + B / 2 + 1) / m ^ 2) ≤ s :=
    le_trans (le_max_right _ _) hs
  have hp_norm : ‖p‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hp
  have hp0_abs : |p 0| ≤ R := by
    have h1 := (PiLp.norm_apply_le (p := (2 : ENNReal)) p (0 : Fin 3)).trans hp_norm
    simpa only [Real.norm_eq_abs] using h1
  let ω : ℝ := MassShellLorentz.energy m p
  have hω_pos : 0 < ω := MassShellLorentz.energy_pos hm p
  have hω_sq : ω ^ 2 = ‖p‖ ^ 2 + m ^ 2 := MassShellLorentz.energy_sq hm p
  have hp_sq : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hprod : m ^ 2 ≤ (ω + p 0) * (ω - p 0) := by
    have : (ω + p 0) * (ω - p 0) = ω ^ 2 - p 0 ^ 2 := by ring
    rw [this, hω_sq, hp_sq]
    nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
  have hω_le : ω ≤ R + m := by
    have hsq : ω ^ 2 ≤ (R + m) ^ 2 := by
      rw [hω_sq]
      nlinarith [norm_nonneg p]
    nlinarith
  have hminus_le : ω - p 0 ≤ B := by
    have := (abs_le.mp hp0_abs).1
    dsimp only [B]
    linarith
  have hlt_sq : p 0 ^ 2 < ω ^ 2 := by
    rw [hω_sq, hp_sq]
    nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_pos_of_pos hm]
  have hminus_pos : 0 < ω - p 0 := by nlinarith [sq_nonneg (p 0 - ω)]
  have hplus_pos : 0 < ω + p 0 := by nlinarith [sq_nonneg (p 0 + ω)]
  have hplus_ge : m ^ 2 / B ≤ ω + p 0 := by
    rw [div_le_iff₀ hB]
    calc m ^ 2 ≤ (ω + p 0) * (ω - p 0) := hprod
      _ ≤ (ω + p 0) * B := mul_le_mul_of_nonneg_left hminus_le hplus_pos.le
  have hexp_pos : 0 < 2 * B * (R + B / 2 + 1) / m ^ 2 := by positivity
  have hexp_ge : 2 * B * (R + B / 2 + 1) / m ^ 2 ≤ Real.exp s := by
    calc 2 * B * (R + B / 2 + 1) / m ^ 2
        = Real.exp (Real.log (2 * B * (R + B / 2 + 1) / m ^ 2)) :=
          (Real.exp_log hexp_pos).symm
      _ ≤ Real.exp s := Real.exp_le_exp.mpr hslog
  have hexp_neg_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hq0 : lorentzShellMap m (sl2c_to_lorentz (xBoost s)) p 0 =
      (Real.exp s / 2) * (ω + p 0) - (Real.exp (-s) / 2) * (ω - p 0) := by
    rw [xBoost_lorentzShellMap_zero, Real.sinh_eq, Real.cosh_eq]
    dsimp only [ω]
    ring
  have hterm1 : R + B / 2 + 1 ≤ (Real.exp s / 2) * (ω + p 0) := by
    have h1 : R + B / 2 + 1 = (2 * B * (R + B / 2 + 1) / m ^ 2) / 2 * (m ^ 2 / B) := by
      field_simp [hB.ne', hm.ne']
    rw [h1]
    exact mul_le_mul (div_le_div_of_nonneg_right hexp_ge zero_le_two) hplus_ge
      (by positivity) (div_nonneg (Real.exp_pos s).le zero_le_two)
  have hterm2 : (Real.exp (-s) / 2) * (ω - p 0) ≤ B / 2 := by
    calc (Real.exp (-s) / 2) * (ω - p 0)
        ≤ (1 / 2) * B := mul_le_mul (div_le_div_of_nonneg_right hexp_neg_le zero_le_two)
          hminus_le hminus_pos.le (by positivity)
      _ = B / 2 := by ring
  have hq0_gt : R < lorentzShellMap m (sl2c_to_lorentz (xBoost s)) p 0 := by linarith
  have hq_norm : ‖lorentzShellMap m (sl2c_to_lorentz (xBoost s)) p‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hmem
  have hq0_le : |lorentzShellMap m (sl2c_to_lorentz (xBoost s)) p 0| ≤ R := by
    have h1 := (PiLp.norm_apply_le (p := (2 : ENNReal))
      (lorentzShellMap m (sl2c_to_lorentz (xBoost s)) p) (0 : Fin 3)).trans hq_norm
    simpa only [Real.norm_eq_abs] using h1
  linarith [(abs_le.mp hq0_le).2]

private theorem poincareOneParticle_xBoost_eq_lorentzPullback (m : ℝ) (hm : 0 < m)
    (s : ℝ) (v : OneParticleSpace m hm) :
    poincareOneParticle m hm (0, xBoost s) v =
      lorentzPullback m hm (sl2c_to_lorentz (xBoost s)) v := by
  change oneParticleTranslation m hm 0 (lorentzPullback m hm (sl2c_to_lorentz (xBoost s)) v) = _
  rw [oneParticleTranslation_zero]
  rfl

private theorem oneParticle_xBoost_weakMixing_of_compactSupport (m : ℝ) (hm : 0 < m)
    (u v : MeasureTheory.Lp ℂ 2 (massShellMeasure m hm))
    {f g : PauliJordan.Momentum → ℂ}
    (hu : ⇑u =ᵐ[massShellMeasure m hm] f)
    (hv : ⇑v =ᵐ[massShellMeasure m hm] g)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    Filter.Tendsto
      (fun s : ℝ => inner ℂ (u : OneParticleSpace m hm)
        (poincareOneParticle m hm (0, xBoost s) (v : OneParticleSpace m hm)))
      Filter.atTop (𝓝 0) := by
  obtain ⟨Rf, hRf⟩ := hf.isCompact.isBounded.subset_closedBall (0 : PauliJordan.Momentum)
  obtain ⟨Rg, hRg⟩ := hg.isCompact.isBounded.subset_closedBall (0 : PauliJordan.Momentum)
  let R : ℝ := max (max Rf Rg) 0
  have hR : 0 ≤ R := le_max_right _ _
  have hRf' : tsupport f ⊆ Metric.closedBall (0 : PauliJordan.Momentum) R :=
    hRf.trans (Metric.closedBall_subset_closedBall
      (le_trans (le_max_left Rf Rg) (le_max_left _ 0)))
  have hRg' : tsupport g ⊆ Metric.closedBall (0 : PauliJordan.Momentum) R :=
    hRg.trans (Metric.closedBall_subset_closedBall
      (le_trans (le_max_right Rf Rg) (le_max_left _ 0)))
  obtain ⟨S₀, hS₀⟩ := xBoost_lorentzShellMap_escapes_closedBall m hm hR
  apply tendsto_const_nhds.congr'
  filter_upwards [Filter.eventually_ge_atTop S₀] with s hs
  symm
  rw [poincareOneParticle_xBoost_eq_lorentzPullback m hm s v]
  let Λ := sl2c_to_lorentz (xBoost s)
  let φ := lorentzShellMap m Λ
  have hφ := lorentzShellMap_measurePreserving m hm Λ
  change inner ℂ u (MeasureTheory.Lp.compMeasurePreserving φ hφ v) = 0
  rw [MeasureTheory.L2.inner_def]
  apply MeasureTheory.integral_eq_zero_of_ae
  have hpull := MeasureTheory.Lp.coeFn_compMeasurePreserving v hφ
  have hvφ := hφ.quasiMeasurePreserving.ae_eq_comp hv
  filter_upwards [hu, hpull, hvφ] with p hup hpp hvp
  change inner ℂ (u p) ((MeasureTheory.Lp.compMeasurePreserving φ hφ v) p) = 0
  rw [hup, hpp, hvp]
  change inner ℂ (f p) (g (φ p)) = 0
  by_cases hp : p ∈ Metric.closedBall (0 : PauliJordan.Momentum) R
  · have hnot : φ p ∉ tsupport g := fun hmem => hS₀ s hs p hp (hRg' hmem)
    rw [image_eq_zero_of_notMem_tsupport hnot, inner_zero_right]
  · have hnot : p ∉ tsupport f := fun hmem => hp (hRf' hmem)
    rw [image_eq_zero_of_notMem_tsupport hnot, inner_zero_left]

theorem oneParticle_xBoost_weakMixing (m : ℝ) (hm : 0 < m)
    (u v : OneParticleSpace m hm) :
    Filter.Tendsto
      (fun s : ℝ => inner ℂ u (poincareOneParticle m hm (0, xBoost s) v))
      Filter.atTop (𝓝 0) := by
  let D : Set (OneParticleSpace m hm) :=
    {ψ : MeasureTheory.Lp ℂ 2 (massShellMeasure m hm) |
      ∃ g : PauliJordan.Momentum → ℂ,
        ⇑ψ =ᵐ[massShellMeasure m hm] g ∧ HasCompactSupport g ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) g}
  have hD : Dense D :=
    MeasureTheory.Lp.dense_hasCompactSupport_contDiff
      (μ := massShellMeasure m hm) (F := ℂ) (p := 2) (by norm_num)
  have hD_right : ∀ w ∈ D, Filter.Tendsto
      (fun s : ℝ => inner ℂ u (poincareOneParticle m hm (0, xBoost s) w))
      Filter.atTop (𝓝 0) := by
    intro w hw
    obtain ⟨g, hwg, hg_supp, _⟩ := hw
    refine FockWeakMixing.tendsto_inner_of_dense_bounded Filter.atTop D hD
      (fun s => poincareOneParticle m hm (0, xBoost s) w) ‖w‖ (norm_nonneg w)
      (fun s => le_of_eq ((poincareOneParticle m hm (0, xBoost s)).norm_map w)) ?_ u
    intro y hy
    obtain ⟨f, hyf, hf_supp, _⟩ := hy
    exact oneParticle_xBoost_weakMixing_of_compactSupport m hm y w hyf hwg hf_supp hg_supp
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨w, hw, hvw⟩ := Metric.mem_closure_iff.mp (hD v)
    (ε / (2 * (‖u‖ + 1))) (by positivity)
  have hsmall : ‖u‖ * ‖v - w‖ < ε / 2 := by
    rw [dist_eq_norm] at hvw
    have hlt : ‖v - w‖ * (‖u‖ + 1) < ε / 2 := by
      have := (lt_div_iff₀ (show 0 < 2 * (‖u‖ + 1) by positivity)).mp hvw
      nlinarith
    nlinarith [norm_nonneg (v - w)]
  have hw' : ∀ᶠ s in Filter.atTop,
      ‖inner ℂ u (poincareOneParticle m hm (0, xBoost s) w)‖ < ε / 2 := by
    simpa only [dist_zero_right] using
      (Metric.tendsto_nhds.mp (hD_right w hw) (ε / 2) (by positivity))
  filter_upwards [hw'] with s hs
  rw [dist_zero_right]
  have he : inner ℂ u (poincareOneParticle m hm (0, xBoost s) v) =
      inner ℂ u (poincareOneParticle m hm (0, xBoost s) (v - w)) +
        inner ℂ u (poincareOneParticle m hm (0, xBoost s) w) := by
    rw [map_sub, inner_sub_right, sub_add_cancel]
  have hb : ‖inner ℂ u (poincareOneParticle m hm (0, xBoost s) (v - w))‖ ≤ ‖u‖ * ‖v - w‖ := by
    have h1 := norm_inner_le_norm (𝕜 := ℂ) u (poincareOneParticle m hm (0, xBoost s) (v - w))
    rwa [(poincareOneParticle m hm (0, xBoost s)).norm_map (v - w)] at h1
  rw [he]
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem eq_smul_vacuum_of_xBoost_invariant (m : ℝ) (hm : 0 < m)
    (ψ : ScalarFockSpace m hm)
    (hψ : ∀ s : ℝ, poincare m hm (0, xBoost s) ψ = ψ) :
    ∃ c : ℂ, ψ = c • vacuum (OneParticleSpace m hm) :=
  FockWeakMixing.eq_smul_vacuum_of_indexed_weakMixing_covariance
    (OneParticleSpace m hm) Filter.atTop (massShellRestriction m hm)
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (massShellRestriction_dense_span m hm))
    (fun s : ℝ => poincareOneParticle m hm (0, xBoost s))
    (fun s : ℝ => poincare m hm (0, xBoost s))
    (fun _ => secondQuantization_vacuum (OneParticleSpace m hm) _)
    (fun _ _ _ hx => secondQuantization_segalField (OneParticleSpace m hm) _ _ hx)
    (fun f g => oneParticle_xBoost_weakMixing m hm
      (massShellRestriction m hm f) (massShellRestriction m hm g))
    ψ hψ

theorem eq_smul_vacuum_of_wedgeModularFlow_invariant (m : ℝ) (hm : 0 < m)
    (ψ : ScalarFockSpace m hm)
    (hψ : ∀ t : ℝ, (wedgeStandardModularData m hm).D.unitary t ψ = ψ) :
    ∃ c : ℂ, ψ = c • vacuum (OneParticleSpace m hm) := by
  apply eq_smul_vacuum_of_xBoost_invariant m hm ψ
  intro s
  have harg : -2 * Real.pi * (-s / (2 * Real.pi)) = s := by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
  have hbw := bisognano_wichmann_modular_flow m hm (-s / (2 * Real.pi)) ψ
  rw [harg] at hbw
  exact hbw.symm.trans (hψ (-s / (2 * Real.pi)))

theorem eq_smul_one_of_mem_wedgeVN_modularFlow_fix_vacuum (m : ℝ) (hm : 0 < m)
    {a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm}
    (ha : a ∈ wedgeVN m hm)
    (hfix : ∀ t : ℝ,
      (wedgeStandardModularData m hm).D.unitary t (a (vacuum (OneParticleSpace m hm))) =
        a (vacuum (OneParticleSpace m hm))) :
    ∃ c : ℂ, a = c • (1 : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) := by
  obtain ⟨c, hc⟩ := eq_smul_vacuum_of_wedgeModularFlow_invariant m hm
    (a (vacuum (OneParticleSpace m hm))) hfix
  refine ⟨c, ?_⟩
  have hmem : a - c • (1 : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) ∈ wedgeVN m hm :=
    sub_mem ha ((wedgeVN m hm).smul_mem (wedgeVN m hm).one_mem c)
  have hzero : (a - c • (1 : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm))
      (vacuum (OneParticleSpace m hm)) = 0 := by
    have hsub : (a - c • (1 : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm))
        (vacuum (OneParticleSpace m hm)) =
        a (vacuum (OneParticleSpace m hm)) -
          (c • (1 : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm))
            (vacuum (OneParticleSpace m hm)) := rfl
    rw [hsub]
    exact sub_eq_zero.mpr hc
  exact sub_eq_zero.mp (wedge_vacuum_separating m hm _ hmem hzero)

theorem wedgeStandardModularData_scalarCentralizer (m : ℝ) (hm : 0 < m) :
    (wedgeStandardModularData m hm).ScalarCentralizer := by
  intro a ha hsigma
  refine eq_smul_one_of_mem_wedgeVN_modularFlow_fix_vacuum m hm ha fun t => ?_
  have hvac : (wedgeStandardModularData m hm).D.unitary (-t)
      (vacuum (OneParticleSpace m hm)) = vacuum (OneParticleSpace m hm) :=
    fockBoostCalculus_unitary_vacuum m hm (-t)
  have h1 := congrArg
    (fun T : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm =>
      T (vacuum (OneParticleSpace m hm))) (hsigma t)
  change (wedgeStandardModularData m hm).D.unitary t
    (a ((wedgeStandardModularData m hm).D.unitary (-t) (vacuum (OneParticleSpace m hm)))) =
      a (vacuum (OneParticleSpace m hm)) at h1
  rwa [hvac] at h1

theorem wedge_state_centralizer_eq_scalars (m : ℝ) (hm : 0 < m)
    {a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm}
    (ha : InStateCentralizer (wedgeVN m hm) (vacuum (OneParticleSpace m hm)) a) :
    ∃ c : ℂ, a = c • (1 : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) := by
  refine eq_smul_one_of_mem_wedgeVN_modularFlow_fix_vacuum m hm ha.1 fun t => ?_
  exact modularFlow_fixes_vector_of_inStateCentralizer (wedgeStandardModularData m hm) ha t

theorem wedgeVN_trivial_center (m : ℝ) (hm : 0 < m)
    {a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm}
    (ha : a ∈ wedgeVN m hm) (hcomm : a ∈ (wedgeVN m hm).commutant) :
    ∃ c : ℂ, a = c • (1 : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) := by
  refine wedge_state_centralizer_eq_scalars m hm ⟨ha, fun b hb => ?_⟩
  rw [(VonNeumannAlgebra.mem_commutant_iff.mp hcomm) b hb]

end Part2Physics

section Part3TraceAndNoDensityMatrix

section TraceHelpers

private theorem hasSum_norm_sq_hilbertBasis {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] {ι : Type*}
    (e : HilbertBasis ι ℂ K) (x : K) :
    HasSum (fun i => ‖inner ℂ (e i) x‖ ^ 2) (‖x‖ ^ 2) := by
  have h := Complex.hasSum_re (e.hasSum_inner_mul_inner x x)
  have hre : (inner ℂ x x).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [hre] at h
  refine h.congr_fun fun i => ?_
  rw [← inner_conj_symm (e i) x, RCLike.norm_conj, Complex.mul_conj',
    ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem hs_norm_sq_adjoint_basis_independent {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {ι : Type v} {κ : Type w}
    (e₁ : HilbertBasis ι ℂ K) (e₂ : HilbertBasis κ ℂ K)
    (A : K →L[ℂ] K) {c : ℝ} (hc : HasSum (fun i => ‖A (e₁ i)‖ ^ 2) c) :
    HasSum (fun k => ‖A.adjoint (e₂ k)‖ ^ 2) c := by
  have hnn : 0 ≤ c := ge_of_tendsto hc (Eventually.of_forall fun s =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hENN : ∑' k : κ, ENNReal.ofReal (‖A.adjoint (e₂ k)‖ ^ 2) = ENNReal.ofReal c := by
    have hrow : ∀ k : κ, ENNReal.ofReal (‖A.adjoint (e₂ k)‖ ^ 2) =
        ∑' i : ι, ENNReal.ofReal (‖inner ℂ (e₁ i) (A.adjoint (e₂ k))‖ ^ 2) := fun k => by
      have hp := hasSum_norm_sq_hilbertBasis e₁ (A.adjoint (e₂ k))
      rw [← hp.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hp.summable]
    have hcol : ∀ i : ι,
        ∑' k : κ, ENNReal.ofReal (‖inner ℂ (e₁ i) (A.adjoint (e₂ k))‖ ^ 2) =
          ENNReal.ofReal (‖A (e₁ i)‖ ^ 2) := fun i => by
      have hp := hasSum_norm_sq_hilbertBasis e₂ (A (e₁ i))
      have heq : (fun k => ENNReal.ofReal (‖inner ℂ (e₁ i) (A.adjoint (e₂ k))‖ ^ 2)) =
          fun k => ENNReal.ofReal (‖inner ℂ (e₂ k) (A (e₁ i))‖ ^ 2) := by
        funext k
        rw [ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
      rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hp.summable, hp.tsum_eq]
    calc ∑' k : κ, ENNReal.ofReal (‖A.adjoint (e₂ k)‖ ^ 2)
        = ∑' k : κ, ∑' i : ι, ENNReal.ofReal (‖inner ℂ (e₁ i) (A.adjoint (e₂ k))‖ ^ 2) :=
          tsum_congr hrow
      _ = ∑' i : ι, ∑' k : κ, ENNReal.ofReal (‖inner ℂ (e₁ i) (A.adjoint (e₂ k))‖ ^ 2) :=
          tsum_comm
      _ = ∑' i : ι, ENNReal.ofReal (‖A (e₁ i)‖ ^ 2) := tsum_congr hcol
      _ = ENNReal.ofReal c := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hc.summable, hc.tsum_eq]
  have hne : ∑' k : κ, ENNReal.ofReal (‖A.adjoint (e₂ k)‖ ^ 2) ≠ ⊤ := by
    rw [hENN]
    exact ENNReal.ofReal_ne_top
  have hsum : Summable (fun k : κ => ‖A.adjoint (e₂ k)‖ ^ 2) :=
    (ENNReal.summable_toReal hne).congr fun k => ENNReal.toReal_ofReal (sq_nonneg _)
  have htsum : ∑' k : κ, ‖A.adjoint (e₂ k)‖ ^ 2 = c := by
    have h1 := ENNReal.ofReal_tsum_of_nonneg (fun k : κ => sq_nonneg ‖A.adjoint (e₂ k)‖) hsum
    rw [hENN] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => sq_nonneg _) hnn).mp h1
  rw [← htsum]
  exact hsum.hasSum

private theorem hs_norm_sq_basis_independent {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {ι : Type v} {κ : Type w}
    (e₁ : HilbertBasis ι ℂ K) (e₂ : HilbertBasis κ ℂ K)
    (A : K →L[ℂ] K) {c : ℝ} (hc : HasSum (fun i => ‖A (e₁ i)‖ ^ 2) c) :
    HasSum (fun k => ‖A (e₂ k)‖ ^ 2) c := by
  have h1 := hs_norm_sq_adjoint_basis_independent e₁ e₂ A hc
  have h2 := hs_norm_sq_adjoint_basis_independent e₂ e₂ A.adjoint h1
  simpa only [ContinuousLinearMap.adjoint_adjoint] using h2

private theorem isHilbertSchmidt_iff_summable {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {ι : Type v}
    (e : HilbertBasis ι ℂ K) (A : K →L[ℂ] K) :
    PhysProof.Analysis.IsHilbertSchmidt A ↔ Summable (fun i => ‖A (e i)‖ ^ 2) := by
  constructor
  · rintro ⟨κ, b, hsum⟩
    exact (hs_norm_sq_basis_independent b e A hsum.hasSum).summable
  · intro hsum
    refine ⟨canonicalHilbertIndex K, canonicalHilbertBasis K, ?_⟩
    exact (hs_norm_sq_basis_independent e (canonicalHilbertBasis K) A hsum.hasSum).summable

private theorem isHilbertSchmidt_adjoint {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {A : K →L[ℂ] K}
    (hA : PhysProof.Analysis.IsHilbertSchmidt A) :
    PhysProof.Analysis.IsHilbertSchmidt A.adjoint := by
  rw [isHilbertSchmidt_iff_summable (canonicalHilbertBasis K)] at hA ⊢
  exact (hs_norm_sq_adjoint_basis_independent (canonicalHilbertBasis K)
    (canonicalHilbertBasis K) A hA.hasSum).summable

private theorem isHilbertSchmidt_mul_left {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {A : K →L[ℂ] K}
    (hA : PhysProof.Analysis.IsHilbertSchmidt A) (X : K →L[ℂ] K) :
    PhysProof.Analysis.IsHilbertSchmidt (X * A) := by
  rw [isHilbertSchmidt_iff_summable (canonicalHilbertBasis K)] at hA ⊢
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_)
    (hA.mul_left (‖X‖ ^ 2))
  have hle : ‖(X * A) (canonicalHilbertBasis K i)‖ ≤
      ‖X‖ * ‖A (canonicalHilbertBasis K i)‖ := X.le_opNorm _
  calc ‖(X * A) (canonicalHilbertBasis K i)‖ ^ 2
      ≤ (‖X‖ * ‖A (canonicalHilbertBasis K i)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = ‖X‖ ^ 2 * ‖A (canonicalHilbertBasis K i)‖ ^ 2 := mul_pow _ _ 2

private theorem isHilbertSchmidt_mul_right {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {A : K →L[ℂ] K}
    (hA : PhysProof.Analysis.IsHilbertSchmidt A) (X : K →L[ℂ] K) :
    PhysProof.Analysis.IsHilbertSchmidt (A * X) := by
  have hadj : (A * X).adjoint = X.adjoint * A.adjoint :=
    ContinuousLinearMap.adjoint_comp A X
  have h1 : PhysProof.Analysis.IsHilbertSchmidt (A * X).adjoint := by
    rw [hadj]
    exact isHilbertSchmidt_mul_left (isHilbertSchmidt_adjoint hA) X.adjoint
  simpa only [ContinuousLinearMap.adjoint_adjoint] using isHilbertSchmidt_adjoint h1

private theorem hs_prod_summable_and_comm {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {ι : Type v} {κ : Type w}
    (e₁ : HilbertBasis ι ℂ K) (e₂ : HilbertBasis κ ℂ K)
    {A B : K →L[ℂ] K} (hA : PhysProof.Analysis.IsHilbertSchmidt A)
    (hB : PhysProof.Analysis.IsHilbertSchmidt B) :
    Summable (fun i => inner ℂ (e₁ i) ((A * B) (e₁ i))) ∧
    Summable (fun k => inner ℂ (e₂ k) ((B * A) (e₂ k))) ∧
    (∑' i, inner ℂ (e₁ i) ((A * B) (e₁ i))) = ∑' k, inner ℂ (e₂ k) ((B * A) (e₂ k)) := by
  have hA2 : Summable (fun k => ‖A (e₂ k)‖ ^ 2) :=
    (isHilbertSchmidt_iff_summable e₂ A).mp hA
  have hB1 : Summable (fun i => ‖B (e₁ i)‖ ^ 2) :=
    (isHilbertSchmidt_iff_summable e₁ B).mp hB
  let fA : ι × κ → ℝ := fun p => ‖inner ℂ (e₁ p.1) (A (e₂ p.2))‖ ^ 2
  let fB : ι × κ → ℝ := fun p => ‖inner ℂ (e₂ p.2) (B (e₁ p.1))‖ ^ 2
  have hSumA : Summable fA := by
    have hENN : ∑' p : ι × κ, ENNReal.ofReal (fA p) ≠ ⊤ := by
      rw [tsum_prod', tsum_comm]
      have hcol : ∀ k : κ, ∑' i : ι, ENNReal.ofReal (fA (i, k)) =
          ENNReal.ofReal (‖A (e₂ k)‖ ^ 2) := fun k => by
        have hp := hasSum_norm_sq_hilbertBasis e₁ (A (e₂ k))
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hp.summable, hp.tsum_eq]
      simp_rw [hcol]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hA2]
      exact ENNReal.ofReal_ne_top
    exact (ENNReal.summable_toReal hENN).congr fun p => ENNReal.toReal_ofReal (sq_nonneg _)
  have hSumB : Summable fB := by
    have hENN : ∑' p : ι × κ, ENNReal.ofReal (fB p) ≠ ⊤ := by
      rw [tsum_prod']
      have hrow : ∀ i : ι, ∑' k : κ, ENNReal.ofReal (fB (i, k)) =
          ENNReal.ofReal (‖B (e₁ i)‖ ^ 2) := fun i => by
        have hp := hasSum_norm_sq_hilbertBasis e₂ (B (e₁ i))
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hp.summable, hp.tsum_eq]
      simp_rw [hrow]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hB1]
      exact ENNReal.ofReal_ne_top
    exact (ENNReal.summable_toReal hENN).congr fun p => ENNReal.toReal_ofReal (sq_nonneg _)
  let F : ι × κ → ℂ := fun p => inner ℂ (e₁ p.1) (A (e₂ p.2)) * inner ℂ (e₂ p.2) (B (e₁ p.1))
  have hSumF : Summable F := by
    refine Summable.of_norm_bounded (g := fun p => (fA p + fB p) / 2)
      ((hSumA.add hSumB).div_const 2) fun p => ?_
    dsimp only [F, fA, fB]
    rw [norm_mul]
    nlinarith [sq_nonneg (‖inner ℂ (e₁ p.1) (A (e₂ p.2))‖ - ‖inner ℂ (e₂ p.2) (B (e₁ p.1))‖)]
  have hF_swap : Summable (fun p : κ × ι => F (p.2, p.1)) :=
    (Equiv.prodComm κ ι).summable_iff.mpr hSumF
  have hrow_eq : ∀ i : ι, (∑' k : κ, F (i, k)) = inner ℂ (e₁ i) ((A * B) (e₁ i)) := by
    intro i
    have hp := e₂.hasSum_inner_mul_inner (A.adjoint (e₁ i)) (B (e₁ i))
    have hfun : (fun k : κ => inner ℂ (A.adjoint (e₁ i)) (e₂ k) * inner ℂ (e₂ k) (B (e₁ i))) =
        fun k : κ => F (i, k) := by
      funext k
      dsimp only [F]
      rw [ContinuousLinearMap.adjoint_inner_left]
    rw [hfun] at hp
    rw [hp.tsum_eq, ContinuousLinearMap.adjoint_inner_left]
    rfl
  have hcol_eq : ∀ k : κ, (∑' i : ι, F (i, k)) = inner ℂ (e₂ k) ((B * A) (e₂ k)) := by
    intro k
    have hp := e₁.hasSum_inner_mul_inner (B.adjoint (e₂ k)) (A (e₂ k))
    have hfun : (fun i : ι => inner ℂ (B.adjoint (e₂ k)) (e₁ i) * inner ℂ (e₁ i) (A (e₂ k))) =
        fun i : ι => F (i, k) := by
      funext i
      dsimp only [F]
      rw [ContinuousLinearMap.adjoint_inner_left, mul_comm]
    rw [hfun] at hp
    rw [hp.tsum_eq, ContinuousLinearMap.adjoint_inner_left]
    rfl
  have h1 : Summable (fun i => inner ℂ (e₁ i) ((A * B) (e₁ i))) := by
    have hA1 : Summable (fun i => ‖A.adjoint (e₁ i)‖ ^ 2) :=
      (isHilbertSchmidt_iff_summable e₁ A.adjoint).mp (isHilbertSchmidt_adjoint hA)
    refine Summable.of_norm_bounded (g := fun i => (‖A.adjoint (e₁ i)‖ ^ 2 + ‖B (e₁ i)‖ ^ 2) / 2)
      ((hA1.add hB1).div_const 2) fun i => ?_
    change ‖inner ℂ (e₁ i) (A (B (e₁ i)))‖ ≤ _
    rw [← ContinuousLinearMap.adjoint_inner_left]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (A.adjoint (e₁ i)) (B (e₁ i))
    nlinarith [sq_nonneg (‖A.adjoint (e₁ i)‖ - ‖B (e₁ i)‖)]
  have h2 : Summable (fun k => inner ℂ (e₂ k) ((B * A) (e₂ k))) := by
    have hB2 : Summable (fun k => ‖B.adjoint (e₂ k)‖ ^ 2) :=
      (isHilbertSchmidt_iff_summable e₂ B.adjoint).mp (isHilbertSchmidt_adjoint hB)
    refine Summable.of_norm_bounded (g := fun k => (‖B.adjoint (e₂ k)‖ ^ 2 + ‖A (e₂ k)‖ ^ 2) / 2)
      ((hB2.add hA2).div_const 2) fun k => ?_
    change ‖inner ℂ (e₂ k) (B (A (e₂ k)))‖ ≤ _
    rw [← ContinuousLinearMap.adjoint_inner_left]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (B.adjoint (e₂ k)) (A (e₂ k))
    nlinarith [sq_nonneg (‖B.adjoint (e₂ k)‖ - ‖A (e₂ k)‖)]
  have hprod1 : ∑' p : ι × κ, F p = ∑' i : ι, ∑' k : κ, F (i, k) := hSumF.tsum_prod
  have hprod2 : ∑' p : κ × ι, F (p.2, p.1) = ∑' k : κ, ∑' i : ι, F (i, k) := hF_swap.tsum_prod
  have hswap : ∑' p : κ × ι, F (p.2, p.1) = ∑' p : ι × κ, F p :=
    (Equiv.prodComm κ ι).tsum_eq F
  have heq : (∑' i : ι, ∑' k : κ, F (i, k)) = ∑' k : κ, ∑' i : ι, F (i, k) := by
    rw [← hprod1, ← hswap, hprod2]
  simp_rw [hrow_eq] at heq
  simp_rw [hcol_eq] at heq
  exact ⟨h1, h2, heq⟩

private theorem isTraceClass_of_finiteDim {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ K] (T : K →L[ℂ] K) :
    PhysProof.Analysis.IsTraceClass T := by
  let b := (stdOrthonormalBasis ℂ K).toHilbertBasis
  have hT : PhysProof.Analysis.IsHilbertSchmidt T :=
    (isHilbertSchmidt_iff_summable b T).mpr (hasSum_fintype _).summable
  have h1 : PhysProof.Analysis.IsHilbertSchmidt (1 : K →L[ℂ] K) :=
    (isHilbertSchmidt_iff_summable b (1 : K →L[ℂ] K)).mpr (hasSum_fintype _).summable
  exact ⟨T, 1, hT, h1, fun _ => rfl⟩

private def diagClm {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {κ : Type v} (u : HilbertBasis κ ℂ K) (c : κ → ℂ)
    (M : ℝ) (hM : 0 ≤ M) (hc : ∀ k, ‖c k‖ ≤ M) : K →L[ℂ] K :=
  let L : lp (fun _ : κ => ℂ) 2 →ₗ[ℂ] lp (fun _ : κ => ℂ) 2 :=
    { toFun := fun x =>
        ⟨fun k => c k * x k, by
          have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
          rw [memℓp_gen_iff h2]
          have hx := (memℓp_gen_iff h2).mp (lp.memℓp x)
          simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hx ⊢
          refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_)
            (hx.mul_left (M ^ 2))
          have hle : ‖c k * x k‖ ≤ M * ‖x k‖ := by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hc k) (norm_nonneg _)
          calc ‖c k * x k‖ ^ 2 ≤ (M * ‖x k‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hle 2
            _ = M ^ 2 * ‖x k‖ ^ 2 := mul_pow _ _ 2⟩
      map_add' := fun x y => by
        apply lp.ext
        funext k
        exact mul_add (c k) (x k) (y k)
      map_smul' := fun a x => by
        apply lp.ext
        funext k
        change c k * (a * x k) = a * (c k * x k)
        ring }
  u.repr.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((L.mkContinuous M (fun x => by
        have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
        have hy_sq : ‖L x‖ ^ 2 = ∑' k : κ, ‖L x k‖ ^ 2 := by
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum h2 (L x)
        have hx_sq : ‖x‖ ^ 2 = ∑' k : κ, ‖x k‖ ^ 2 := by
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum h2 x
        have hy_sum : Summable (fun k : κ => ‖L x k‖ ^ 2) := by
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
            (memℓp_gen_iff h2).mp (lp.memℓp (L x))
        have hx_sum : Summable (fun k : κ => ‖x k‖ ^ 2) := by
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (memℓp_gen_iff h2).mp (lp.memℓp x)
        have hle_sq : ‖L x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
          rw [mul_pow, hy_sq, hx_sq, ← tsum_mul_left]
          refine hy_sum.tsum_le_tsum (fun k => ?_) (hx_sum.mul_left (M ^ 2))
          have hle : ‖L x k‖ ≤ M * ‖x k‖ := by
            change ‖c k * x k‖ ≤ M * ‖x k‖
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hc k) (norm_nonneg _)
          calc ‖L x k‖ ^ 2 ≤ (M * ‖x k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
            _ = M ^ 2 * ‖x k‖ ^ 2 := mul_pow _ _ 2
        nlinarith [norm_nonneg (L x), mul_nonneg hM (norm_nonneg x)])).comp
      u.repr.toLinearIsometry.toContinuousLinearMap)

private theorem diagClm_apply_basis {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {κ : Type v} (u : HilbertBasis κ ℂ K) (c : κ → ℂ)
    (M : ℝ) (hM : 0 ≤ M) (hc : ∀ k, ‖c k‖ ≤ M) (k : κ) :
    diagClm u c M hM hc (u k) = c k • u k := by
  apply u.repr.injective
  have hL : u.repr (diagClm u c M hM hc (u k)) =
      (u.repr (u.repr.symm (⟨fun j => c j * u.repr (u k) j, by
        have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
        rw [memℓp_gen_iff h2]
        have hx := (memℓp_gen_iff h2).mp (lp.memℓp (u.repr (u k)))
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hx ⊢
        refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => ?_)
          (hx.mul_left (M ^ 2))
        have hle : ‖c j * u.repr (u k) j‖ ≤ M * ‖u.repr (u k) j‖ := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hc j) (norm_nonneg _)
        calc ‖c j * u.repr (u k) j‖ ^ 2 ≤ (M * ‖u.repr (u k) j‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hle 2
          _ = M ^ 2 * ‖u.repr (u k) j‖ ^ 2 := mul_pow _ _ 2⟩ : lp (fun _ : κ => ℂ) 2))) := rfl
  rw [hL, u.repr.apply_symm_apply]
  apply lp.ext
  funext j
  change c j * u.repr (u k) j = u.repr (c k • u k) j
  rw [map_smul]
  change c j * u.repr (u k) j = c k * u.repr (u k) j
  rw [u.repr_apply_apply]
  by_cases hjk : j = k
  · subst hjk; rfl
  · rw [u.orthonormal.2 hjk, mul_zero, mul_zero]

private theorem exists_nat_hilbertBasis_of_separable_infinite {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] (hinf : ¬ FiniteDimensional ℂ K) :
    Nonempty (HilbertBasis ℕ ℂ K) := by
  let w := canonicalHilbertIndex K
  let b := canonicalHilbertBasis K
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense K
  have _ : Countable D := hDc.to_subtype
  have hpick : ∀ i : w, ∃ d : D, dist (b i) (d : K) < 1 / 2 := fun i => by
    obtain ⟨d, hdD, hdist⟩ := Metric.mem_closure_iff.mp (hDd (b i)) (1 / 2) (by norm_num)
    exact ⟨⟨d, hdD⟩, hdist⟩
  choose f hf using hpick
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have htri : dist (b i) (b j) < 1 := by
      have h1 := dist_triangle (b i) (f i : K) (b j)
      have h2 : dist (f i : K) (b j) = dist (b j) (f j : K) := by
        rw [hij, dist_comm]
      linarith [hf i, hf j]
    have hnorm : ‖b i - b j‖ ^ 2 = 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), b.orthonormal.1 i, b.orthonormal.1 j,
        b.orthonormal.2 hne, map_zero]
      norm_num
    rw [dist_eq_norm] at htri
    nlinarith [norm_nonneg (b i - b j)]
  have _ : Countable w := hinj.countable
  have _ : Infinite w := by
    refine not_finite_iff_infinite.mp fun hfin => hinf ?_
    let _ : Fintype w := Fintype.ofFinite w
    let eFin : lp (fun _ : w => ℂ) 2 ≃ₗ[ℂ] (w → ℂ) :=
      { toFun := fun x i => x i
        invFun := fun g => ⟨g, (memℓp_gen_iff (by norm_num)).mpr (hasSum_fintype _).summable⟩
        left_inv := fun x => by apply lp.ext; funext i; rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact Module.Finite.equiv (b.repr.toLinearEquiv.trans eFin).symm
  let _ : Encodable w := Encodable.ofCountable w
  let _ : Denumerable w := Denumerable.ofEncodableOfInfinite w
  let eqv : ℕ ≃ w := (Denumerable.eqv w).symm
  have horth : Orthonormal ℂ (fun n : ℕ => b (eqv n)) :=
    b.orthonormal.comp eqv eqv.injective
  have hrange : Set.range (fun n : ℕ => b (eqv n)) = Set.range b := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩; exact ⟨eqv n, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨eqv.symm i, by simp⟩
  have hbot : (Submodule.span ℂ (Set.range (fun n : ℕ => b (eqv n))))ᗮ = ⊥ := by
    rw [hrange, ← Submodule.orthogonal_closure, b.dense_span, Submodule.top_orthogonal_eq_bot]
  exact ⟨HilbertBasis.mkOfOrthogonalEqBot horth hbot⟩

end TraceHelpers

theorem isTraceClass_of_nonneg_hasSum_trace {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {ι : Type v} (e : HilbertBasis ι ℂ K)
    {ρ : K →L[ℂ] K} (hρ : 0 ≤ ρ) {c : ℂ}
    (hsum : HasSum (fun i => inner ℂ (e i) (ρ (e i))) c) :
    PhysProof.Analysis.IsTraceClass ρ := by
  let S : K →L[ℂ] K := CFC.sqrt ρ
  have hS_nn : 0 ≤ S := CFC.sqrt_nonneg ρ
  have hS_sym : ∀ x y : K, inner ℂ (S x) y = inner ℂ x (S y) :=
    (IsSelfAdjoint.of_nonneg hS_nn).isSymmetric
  have hmul : S * S = ρ := CFC.sqrt_mul_sqrt_self ρ hρ
  have hre : HasSum (fun i => ‖S (e i)‖ ^ 2) c.re := by
    refine (Complex.hasSum_re hsum).congr_fun fun i => ?_
    have h1 : inner ℂ (S (e i)) (S (e i)) = inner ℂ (e i) (ρ (e i)) := by
      rw [hS_sym (e i) (S (e i))]
      change inner ℂ (e i) ((S * S) (e i)) = _
      rw [hmul]
    rw [← h1]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (S (e i))).symm
  have hhs : PhysProof.Analysis.IsHilbertSchmidt S :=
    (isHilbertSchmidt_iff_summable e S).mpr hre.summable
  refine ⟨S, S, hhs, hhs, fun x => ?_⟩
  change ρ x = (S * S) x
  rw [hmul]

theorem traceClass_hasSum_operatorTrace {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {ι : Type v} (e : HilbertBasis ι ℂ K)
    {T : K →L[ℂ] K} (hT : PhysProof.Analysis.IsTraceClass T) :
    HasSum (fun i => inner ℂ (e i) (T (e i))) (operatorTrace T) := by
  obtain ⟨A, B, hA, hB, hAB⟩ := hT
  have hTeq : T = A * B := ContinuousLinearMap.ext hAB
  subst hTeq
  obtain ⟨hsum_e, -, heq1⟩ := hs_prod_summable_and_comm e (canonicalHilbertBasis K) hA hB
  obtain ⟨-, -, heq2⟩ := hs_prod_summable_and_comm (canonicalHilbertBasis K)
    (canonicalHilbertBasis K) hA hB
  have htr : (∑' i, inner ℂ (e i) ((A * B) (e i))) = operatorTrace (A * B) :=
    heq1.trans heq2.symm
  rw [← htr]
  exact hsum_e.hasSum

theorem traceClass_mul_right {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {T : K →L[ℂ] K}
    (hT : PhysProof.Analysis.IsTraceClass T) (X : K →L[ℂ] K) :
    PhysProof.Analysis.IsTraceClass (T * X) := by
  obtain ⟨A, B, hA, hB, hAB⟩ := hT
  refine ⟨A, B * X, hA, isHilbertSchmidt_mul_right hB X, fun x => ?_⟩
  change T (X x) = A (B (X x))
  exact hAB (X x)

theorem traceClass_mul_left {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {T : K →L[ℂ] K}
    (hT : PhysProof.Analysis.IsTraceClass T) (X : K →L[ℂ] K) :
    PhysProof.Analysis.IsTraceClass (X * T) := by
  obtain ⟨A, B, hA, hB, hAB⟩ := hT
  refine ⟨X * A, B, isHilbertSchmidt_mul_left hA X, hB, fun x => ?_⟩
  change X (T x) = X (A (B x))
  rw [hAB x]

theorem operatorTrace_mul_comm {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {T : K →L[ℂ] K}
    (hT : PhysProof.Analysis.IsTraceClass T) (X : K →L[ℂ] K) :
    operatorTrace (T * X) = operatorTrace (X * T) := by
  obtain ⟨A, B, hA, hB, hAB⟩ := hT
  have hTeq : T = A * B := ContinuousLinearMap.ext hAB
  subst hTeq
  obtain ⟨-, -, h1⟩ := hs_prod_summable_and_comm (canonicalHilbertBasis K)
    (canonicalHilbertBasis K) hA (isHilbertSchmidt_mul_right hB X)
  obtain ⟨-, -, h2⟩ := hs_prod_summable_and_comm (canonicalHilbertBasis K)
    (canonicalHilbertBasis K) (isHilbertSchmidt_mul_right hB X) hA
  obtain ⟨-, -, h3⟩ := hs_prod_summable_and_comm (canonicalHilbertBasis K)
    (canonicalHilbertBasis K) hB (isHilbertSchmidt_mul_left hA X)
  have h_assoc1 : A * B * X = A * (B * X) := mul_assoc A B X
  have h_assoc2 : B * X * A = B * (X * A) := mul_assoc B X A
  have h_assoc3 : X * A * B = X * (A * B) := mul_assoc X A B
  change (∑' i, inner ℂ (canonicalHilbertBasis K i)
      (((A * B) * X) (canonicalHilbertBasis K i))) =
    ∑' i, inner ℂ (canonicalHilbertBasis K i)
      ((X * (A * B)) (canonicalHilbertBasis K i))
  rw [h_assoc1, h1, h_assoc2, h3, h_assoc3]

theorem operatorTrace_eq_linearMap_trace {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] (T : K →L[ℂ] K) :
    operatorTrace T = LinearMap.trace ℂ K T.toLinearMap := by
  let b := stdOrthonormalBasis ℂ K
  have htc : PhysProof.Analysis.IsTraceClass T := isTraceClass_of_finiteDim T
  have hs := traceClass_hasSum_operatorTrace b.toHilbertBasis htc
  have hf : HasSum (fun i => inner ℂ (b.toHilbertBasis i) (T (b.toHilbertBasis i)))
      (∑ i, inner ℂ (b i) (T (b i))) := by
    simpa only [OrthonormalBasis.coe_toHilbertBasis] using
      hasSum_fintype (fun i => inner ℂ (b i) (T (b i)))
  rw [hs.unique hf, LinearMap.trace_eq_sum_inner T.toLinearMap b]
  rfl

theorem mem_stateCentralizer_of_comm_traceClass_rep {H : Type w} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) (xi : H)
    (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : K →L[ℂ] K) (hρ : PhysProof.Analysis.IsTraceClass ρ)
    (π : M.toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K))
    (hrep : ∀ a : M.toStarSubalgebra,
      operatorTrace (ρ * π a) = inner ℂ xi ((a : H →L[ℂ] H) xi))
    (X : K →L[ℂ] K) (hX : X * ρ = ρ * X) :
    InStateCentralizer M xi (π.symm X : H →L[ℂ] H) := by
  let a : M.toStarSubalgebra := π.symm X
  refine ⟨a.property, fun b hb => ?_⟩
  let b' : M.toStarSubalgebra := ⟨b, hb⟩
  have hπa : π a = X := π.apply_symm_apply X
  have h1 : inner ℂ xi ((a.val * b) xi) = operatorTrace (ρ * (X * π b')) := by
    have hr := hrep (a * b')
    rw [map_mul, hπa] at hr
    exact hr.symm
  have h2 : inner ℂ xi ((b * a.val) xi) = operatorTrace (ρ * (π b' * X)) := by
    have hr := hrep (b' * a)
    rw [map_mul, hπa] at hr
    exact hr.symm
  rw [h1, h2, ← mul_assoc, ← hX, mul_assoc,
    ← operatorTrace_mul_comm (traceClass_mul_right hρ (π b')) X, mul_assoc]

theorem no_traceClass_representation_of_scalar_modular_fixed {H : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : StandardModularData H)
    (hfix : ∀ ψ : H, (∀ t : ℝ, S.D.unitary t ψ = ψ) → ∃ c : ℂ, ψ = c • S.xi)
    (hnonscalar : ∃ a : H →L[ℂ] H, a ∈ S.M ∧ ∀ c : ℂ, a ≠ c • (1 : H →L[ℂ] H))
    (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : K →L[ℂ] K) (hρ : PhysProof.Analysis.IsTraceClass ρ)
    (π : S.M.toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K)) :
    ¬ ∀ a : S.M.toStarSubalgebra,
        operatorTrace (ρ * π a) = inner ℂ S.xi ((a : H →L[ℂ] H) S.xi) := by
  intro hrep
  have hcomm_scalar : ∀ X : K →L[ℂ] K, X * ρ = ρ * X → ∃ c : ℂ, X = c • (1 : K →L[ℂ] K) := by
    intro X hX
    have hcent := mem_stateCentralizer_of_comm_traceClass_rep S.M S.xi K ρ hρ π hrep X hX
    obtain ⟨c, hc⟩ := hfix ((π.symm X : H →L[ℂ] H) S.xi)
      (modularFlow_fixes_vector_of_inStateCentralizer S hcent)
    have hsub0 : ((π.symm X : H →L[ℂ] H) - c • (1 : H →L[ℂ] H)) S.xi = 0 := by
      simp [hc]
    have haeq : (π.symm X : H →L[ℂ] H) = c • (1 : H →L[ℂ] H) :=
      sub_eq_zero.mp (S.separating _
        (sub_mem (π.symm X).property (S.M.toStarSubalgebra.smul_mem (one_mem _) c)) hsub0)
    have hsubeq : π.symm X = c • (1 : S.M.toStarSubalgebra) := Subtype.ext haeq
    refine ⟨c, ?_⟩
    have hπ := congrArg π hsubeq
    rw [π.apply_symm_apply, map_smul, map_one] at hπ
    exact hπ
  obtain ⟨c₀, hρc⟩ := hcomm_scalar ρ rfl
  obtain ⟨a, haM, hanon⟩ := hnonscalar
  let X : K →L[ℂ] K := π ⟨a, haM⟩
  have hXcomm : X * ρ = ρ * X := by
    rw [hρc, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  obtain ⟨c, hXc⟩ := hcomm_scalar X hXcomm
  have hback := congrArg π.symm hXc
  rw [π.symm_apply_apply, map_smul, map_one] at hback
  exact hanon c (congrArg Subtype.val hback)

theorem wedge_noncommuting_witness (m : ℝ) (hm : 0 < m) :
    ∃ a b : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ wedgeVN m hm ∧ b ∈ wedgeVN m hm ∧
      inner ℂ (vacuum (OneParticleSpace m hm))
        ((a * b) (vacuum (OneParticleSpace m hm))) ≠
      inner ℂ (vacuum (OneParticleSpace m hm))
        ((b * a) (vacuum (OneParticleSpace m hm))) ∧
      a * b ≠ b * a := by
  obtain ⟨f, g, hsf, hsg, -, -, -, him, -⟩ :=
    PhysProof.FreeScalarTimelikeNoncommutation.exists_disjoint_timelike_noncommuting m hm
  obtain ⟨Rf, hRf⟩ := hsf.isCompact.isBounded.subset_closedBall (0 : PauliJordan.Position)
  obtain ⟨Rg, hRg⟩ := hsg.isCompact.isBounded.subset_closedBall (0 : PauliJordan.Position)
  let R : ℝ := max (max Rf Rg) 0 + 1
  have hRpos : 0 < R := by dsimp [R]; positivity
  let shift : MinkowskiSpace := ![0, 3 * R, 0, 0]
  let gsh : PoincareCover := (shift, 1)
  let f' : SchwartzSpace4 := poincareActTestFn gsh f
  let g' : SchwartzSpace4 := poincareActTestFn gsh g
  have hsupp_in (h : SchwartzSpace4)
      (hRh : tsupport (h : PauliJordan.Position → ℝ) ⊆ Metric.closedBall 0 R) :
      Function.support (poincareActTestFn gsh h : PauliJordan.Position → ℝ) ⊆
        WithLp.ofLp ⁻¹' rightRindlerWedge := by
    intro x hx
    have hpre : (poincarePositionEquiv gsh).symm x ∈
        Function.support (h : PauliJordan.Position → ℝ) := hx
    have hball := hRh (subset_tsupport _ hpre)
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have hcoord (j : Fin 4) : |((poincarePositionEquiv gsh).symm x) j| ≤ R := by
      have h1 := (PiLp.norm_apply_le (p := (2 : ENNReal))
        ((poincarePositionEquiv gsh).symm x) j).trans hball
      simpa only [Real.norm_eq_abs] using h1
    have hval : WithLp.ofLp ((poincarePositionEquiv gsh).symm x) = WithLp.ofLp x - shift := by
      change ((sl2c_to_lorentz (1 : SL2C))⁻¹).val.mulVec (WithLp.ofLp x - shift) = _
      rw [map_one, inv_one, RestrictedLorentzGroup.one_val, Matrix.one_mulVec]
    have h0 : |WithLp.ofLp x 0| ≤ R := by
      have := hcoord 0
      change |WithLp.ofLp ((poincarePositionEquiv gsh).symm x) 0| ≤ R at this
      rw [hval] at this
      simpa [shift] using this
    have h1 : |WithLp.ofLp x 1 - 3 * R| ≤ R := by
      have := hcoord 1
      change |WithLp.ofLp ((poincarePositionEquiv gsh).symm x) 1| ≤ R at this
      rw [hval] at this
      simpa [shift] using this
    change |WithLp.ofLp x 0| < WithLp.ofLp x 1
    have hle := (abs_le.mp h1).1
    linarith
  have hRf' : tsupport (f : PauliJordan.Position → ℝ) ⊆
      Metric.closedBall (0 : PauliJordan.Position) R :=
    hRf.trans (Metric.closedBall_subset_closedBall (by
      dsimp [R]; linarith [le_max_left Rf Rg, le_max_left (max Rf Rg) 0]))
  have hRg' : tsupport (g : PauliJordan.Position → ℝ) ⊆
      Metric.closedBall (0 : PauliJordan.Position) R :=
    hRg.trans (Metric.closedBall_subset_closedBall (by
      dsimp [R]; linarith [le_max_right Rf Rg, le_max_left (max Rf Rg) 0]))
  let u := massShellRestriction m hm f'
  let v := massShellRestriction m hm g'
  have huv_im : 0 < (inner ℂ u v).im := by
    have hu : u = poincareOneParticle m hm gsh (massShellRestriction m hm f) :=
      (poincareOneParticle_restriction m hm gsh f).symm
    have hv : v = poincareOneParticle m hm gsh (massShellRestriction m hm g) :=
      (poincareOneParticle_restriction m hm gsh g).symm
    rw [hu, hv, (poincareOneParticle m hm gsh).inner_map_map]
    exact him
  let t : ℝ := Real.sqrt (Real.pi / (4 * (inner ℂ u v).im))
  have ht2 : t ^ 2 = Real.pi / (4 * (inner ℂ u v).im) :=
    Real.sq_sqrt (by positivity)
  let a := ((segalUnitaryGroup u).U t).toClm
  let b := ((segalUnitaryGroup v).U t).toClm
  have ha_mem : a ∈ wedgeVN m hm :=
    PhysProof.Analysis.ModularTheory.BorelSpectralBridge.le_bicommutantVN _
      (FreeScalarLocalAlgebras.generator_mem m hm
        (WithLp.ofLp ⁻¹' rightRindlerWedge) f' (hsupp_in f hRf') t)
  have hb_mem : b ∈ wedgeVN m hm :=
    PhysProof.Analysis.ModularTheory.BorelSpectralBridge.le_bicommutantVN _
      (FreeScalarLocalAlgebras.generator_mem m hm
        (WithLp.ofLp ⁻¹' rightRindlerWedge) g' (hsupp_in g hRg') t)
  have hvev (x y : OneParticleSpace m hm) :
      inner ℂ (vacuum (OneParticleSpace m hm))
        ((((segalUnitaryGroup x).U t).toClm * ((segalUnitaryGroup y).U t).toClm)
          (vacuum (OneParticleSpace m hm))) =
      Complex.exp ((-(t ^ 2 / 2 * ‖y‖ ^ 2) : ℝ) + (-(t ^ 2 / 2 * ‖x‖ ^ 2) : ℝ) -
        ((t ^ 2 : ℝ) : ℂ) * inner ℂ x y) := by
    change inner ℂ (vacuum _) (((segalUnitaryGroup x).U t).toClm
      (((segalUnitaryGroup y).U t).toClm (vacuum _))) = _
    rw [← CoherentStatesWeyl.expVec_zero, CoherentStatesWeyl.segalUnitaryGroup_expVec,
      map_smul, CoherentStatesWeyl.segalUnitaryGroup_expVec,
      inner_smul_right, inner_smul_right, CoherentStatesWeyl.inner_expVec]
    simp only [inner_zero_right, mul_zero, add_zero, zero_add, inner_zero_left, Complex.exp_zero,
      mul_one, inner_smul_right, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (t : ℂ) ^ 2 * inner ℂ x y * Complex.I_sq
  have hne_vev : inner ℂ (vacuum (OneParticleSpace m hm))
        ((a * b) (vacuum (OneParticleSpace m hm))) ≠
      inner ℂ (vacuum (OneParticleSpace m hm))
        ((b * a) (vacuum (OneParticleSpace m hm))) := by
    rw [hvev u v, hvev v u]
    intro heq
    have hratio : Complex.exp ((((t ^ 2 : ℝ) : ℂ) * (inner ℂ v u - inner ℂ u v))) = 1 := by
      have hdiv := congrArg (· * Complex.exp (-((-(t ^ 2 / 2 * ‖u‖ ^ 2) : ℝ) +
        (-(t ^ 2 / 2 * ‖v‖ ^ 2) : ℝ) - ((t ^ 2 : ℝ) : ℂ) * inner ℂ v u))) heq
      rw [← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero] at hdiv
      refine Eq.trans ?_ hdiv
      congr 1
      push_cast
      ring
    have hdiff : inner ℂ v u - inner ℂ u v = -((2 * (inner ℂ u v).im : ℝ) : ℂ) * Complex.I := by
      rw [← inner_conj_symm]
      have h1 := Complex.sub_conj (inner ℂ u v)
      push_cast at h1 ⊢
      linear_combination -h1
    rw [hdiff] at hratio
    have harg : ((t ^ 2 : ℝ) : ℂ) * (-((2 * (inner ℂ u v).im : ℝ) : ℂ) * Complex.I) =
        -((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      rw [ht2]
      have himne : ((inner ℂ u v).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr huv_im.ne'
      push_cast
      field_simp [himne]
      ring
    rw [harg, neg_mul, Complex.exp_neg, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I] at hratio
    have hne : (Complex.I)⁻¹ ≠ (1 : ℂ) := by
      intro h
      have h1 := congrArg Complex.im h
      simp at h1
    exact hne hratio
  refine ⟨a, b, ha_mem, hb_mem, hne_vev, fun hcomm => ?_⟩
  exact hne_vev (congrArg (fun T : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm =>
    inner ℂ (vacuum (OneParticleSpace m hm)) (T (vacuum (OneParticleSpace m hm)))) hcomm)

theorem wedge_exists_nonscalar (m : ℝ) (hm : 0 < m) :
    ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ wedgeVN m hm ∧
      ∀ c : ℂ, a ≠ c • (1 : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) := by
  obtain ⟨a, b, ha, -, -, hne⟩ := wedge_noncommuting_witness m hm
  refine ⟨a, ha, fun c hc => hne ?_⟩
  rw [hc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

theorem wedge_no_traceClass_representation (m : ℝ) (hm : 0 < m)
    (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : K →L[ℂ] K) (hρ : PhysProof.Analysis.IsTraceClass ρ)
    (π : (wedgeVN m hm).toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K)) :
    ¬ ∀ a : (wedgeVN m hm).toStarSubalgebra,
        operatorTrace (ρ * π a) =
          inner ℂ (vacuum (OneParticleSpace m hm))
            ((a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
              (vacuum (OneParticleSpace m hm))) :=
  no_traceClass_representation_of_scalar_modular_fixed (wedgeStandardModularData m hm)
    (eq_smul_vacuum_of_wedgeModularFlow_invariant m hm) (wedge_exists_nonscalar m hm) K ρ hρ π

theorem wedge_no_positive_trace_representation (m : ℝ) (hm : 0 < m)
    (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type v} (e : HilbertBasis ι ℂ K)
    (ρ : K →L[ℂ] K) (hρ : 0 ≤ ρ)
    (π : (wedgeVN m hm).toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K)) :
    ¬ ∀ a : (wedgeVN m hm).toStarSubalgebra,
        HasSum (fun i => inner ℂ (e i) ((ρ * π a) (e i)))
          (inner ℂ (vacuum (OneParticleSpace m hm))
            ((a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
              (vacuum (OneParticleSpace m hm)))) := by
  intro hrep
  have h1 := hrep 1
  rw [map_one, mul_one] at h1
  have htc : PhysProof.Analysis.IsTraceClass ρ :=
    isTraceClass_of_nonneg_hasSum_trace e hρ h1
  refine wedge_no_traceClass_representation m hm K ρ htc π fun a => ?_
  exact (traceClass_hasSum_operatorTrace e (traceClass_mul_right htc (π a))).unique (hrep a)

theorem freeScalar_wedge_no_density_matrix (m : ℝ) (hm : 0 < m) :
    ¬ ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
        (_ : CompleteSpace K) (ρ : DensityOperatorOn K)
        (π : (wedgeVN m hm).toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K)),
        ∀ a : (wedgeVN m hm).toStarSubalgebra,
          inner ℂ (vacuum (OneParticleSpace m hm))
            ((a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
              (vacuum (OneParticleSpace m hm))) =
            operatorTrace (ρ.op * π a) := by
  rintro ⟨K, _, _, _, ρ, π, hrep⟩
  exact wedge_no_traceClass_representation m hm K ρ.op ρ.traceClass π fun a => (hrep a).symm

theorem wedge_no_spectral_mixture_representation (m : ℝ) (hm : 0 < m)
    (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {κ : Type v} (u : HilbertBasis κ ℂ K) (lam : κ → ℝ)
    (π : (wedgeVN m hm).toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K)) :
    ¬ ∀ a : (wedgeVN m hm).toStarSubalgebra,
        HasSum (fun k => (lam k : ℂ) * inner ℂ (u k) (π a (u k)))
          (inner ℂ (vacuum (OneParticleSpace m hm))
            ((a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
              (vacuum (OneParticleSpace m hm)))) := by
  intro hrep
  have h1 := hrep 1
  have hlam_sum : Summable lam := by
    have hre := Complex.hasSum_re h1
    have hfun : (fun k => ((lam k : ℂ) * inner ℂ (u k) (π 1 (u k))).re) = lam := by
      funext k
      rw [map_one]
      change ((lam k : ℂ) * inner ℂ (u k) (u k)).re = lam k
      rw [inner_self_eq_norm_sq_to_K, u.orthonormal.1 k]
      simp
    rw [hfun] at hre
    exact hre.summable
  have habs : Summable (fun k => |lam k|) := hlam_sum.abs
  let M : ℝ := Real.sqrt (∑' k, |lam k|)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  let c₁ : κ → ℂ := fun k => (Real.sqrt |lam k| : ℂ)
  let c₂ : κ → ℂ := fun k =>
    ((if 0 ≤ lam k then Real.sqrt |lam k| else -Real.sqrt |lam k|) : ℂ)
  have hc₁ : ∀ k, ‖c₁ k‖ ≤ M := fun k => by
    dsimp only [c₁, M]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (habs.le_tsum k fun j _ => abs_nonneg _)
  have hc₂ : ∀ k, ‖c₂ k‖ ≤ M := fun k => by
    dsimp only [c₂, M]
    split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (habs.le_tsum k fun j _ => abs_nonneg _)
    · rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (habs.le_tsum k fun j _ => abs_nonneg _)
  let A : K →L[ℂ] K := diagClm u c₁ M hM hc₁
  let B : K →L[ℂ] K := diagClm u c₂ M hM hc₂
  have hA_hs : PhysProof.Analysis.IsHilbertSchmidt A := by
    rw [isHilbertSchmidt_iff_summable u]
    have hfun : (fun k => ‖A (u k)‖ ^ 2) = fun k => |lam k| := by
      funext k
      rw [diagClm_apply_basis, norm_smul, u.orthonormal.1 k, mul_one]
      dsimp only [c₁]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (abs_nonneg _)]
    rw [hfun]
    exact habs
  have hB_hs : PhysProof.Analysis.IsHilbertSchmidt B := by
    rw [isHilbertSchmidt_iff_summable u]
    have hfun : (fun k => ‖B (u k)‖ ^ 2) = fun k => |lam k| := by
      funext k
      rw [diagClm_apply_basis, norm_smul, u.orthonormal.1 k, mul_one]
      dsimp only [c₂]
      split_ifs
      · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (abs_nonneg _)]
      · rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (abs_nonneg _)]
    rw [hfun]
    exact habs
  let ρ : K →L[ℂ] K := A * B
  have hρ_tc : PhysProof.Analysis.IsTraceClass ρ := ⟨A, B, hA_hs, hB_hs, fun _ => rfl⟩
  have hρ_basis : ∀ k : κ, ρ (u k) = (lam k : ℂ) • u k := fun k => by
    change A (B (u k)) = (lam k : ℂ) • u k
    rw [diagClm_apply_basis, map_smul, diagClm_apply_basis, smul_smul]
    congr 1
    dsimp only [c₁, c₂]
    split_ifs with hnn
    · rw [← Complex.ofReal_mul, Real.mul_self_sqrt (abs_nonneg _), abs_of_nonneg hnn]
    · push Not at hnn
      rw [neg_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (abs_nonneg _), abs_of_neg hnn,
        Complex.ofReal_neg, neg_neg]
  have hρ_adj : ∀ k : κ, ρ.adjoint (u k) = (lam k : ℂ) • u k := fun k => by
    have hsym : ∀ x y : K, inner ℂ (ρ x) y = inner ℂ x (ρ y) := by
      intro x y
      have h1' := u.hasSum_inner_mul_inner (ρ x) y
      have h2' := u.hasSum_inner_mul_inner x (ρ y)
      have heq_inner : ∀ (j : κ) (z : K), inner ℂ (u j) (ρ z) = (lam j : ℂ) * inner ℂ (u j) z := by
        intro j z
        have hsub : (Submodule.span ℂ (Set.range u) : Set K) ⊆
            {w : K | inner ℂ (u j) (ρ w) = (lam j : ℂ) * inner ℂ (u j) w} := by
          intro w hw
          induction hw using Submodule.span_induction with
          | mem w hw =>
            obtain ⟨i, rfl⟩ := hw
            change inner ℂ (u j) (ρ (u i)) = (lam j : ℂ) * inner ℂ (u j) (u i)
            rw [hρ_basis i, inner_smul_right]
            by_cases hji : j = i
            · subst hji; rfl
            · rw [u.orthonormal.2 hji, mul_zero, mul_zero]
          | zero =>
            change inner ℂ (u j) (ρ 0) = (lam j : ℂ) * inner ℂ (u j) 0
            simp
          | add z₁ z₂ _ _ h₁ h₂ =>
            change inner ℂ (u j) (ρ z₁) = (lam j : ℂ) * inner ℂ (u j) z₁ at h₁
            change inner ℂ (u j) (ρ z₂) = (lam j : ℂ) * inner ℂ (u j) z₂ at h₂
            change inner ℂ (u j) (ρ (z₁ + z₂)) = (lam j : ℂ) * inner ℂ (u j) (z₁ + z₂)
            rw [map_add, inner_add_right, inner_add_right, h₁, h₂, mul_add]
          | smul d w _ hw' =>
            change inner ℂ (u j) (ρ w) = (lam j : ℂ) * inner ℂ (u j) w at hw'
            change inner ℂ (u j) (ρ (d • w)) = (lam j : ℂ) * inner ℂ (u j) (d • w)
            rw [map_smul, inner_smul_right, inner_smul_right, hw']
            ring
        have hcl : IsClosed {w : K | inner ℂ (u j) (ρ w) = (lam j : ℂ) * inner ℂ (u j) w} :=
          isClosed_eq (continuous_const.inner ρ.continuous)
            (continuous_const.mul (continuous_const.inner continuous_id))
        have hmem : z ∈ closure (Submodule.span ℂ (Set.range u) : Set K) := by
          change z ∈ (Submodule.span ℂ (Set.range u)).topologicalClosure
          rw [u.dense_span]
          trivial
        exact closure_minimal hsub hcl hmem
      have hfun : (fun j : κ => inner ℂ (ρ x) (u j) * inner ℂ (u j) y) =
          fun j : κ => inner ℂ x (u j) * inner ℂ (u j) (ρ y) := by
        funext j
        rw [← inner_conj_symm (ρ x) (u j), ← inner_conj_symm x (u j),
          heq_inner j x, heq_inner j y, map_mul, Complex.conj_ofReal]
        ring
      rw [hfun] at h1'
      exact h1'.unique h2'
    apply ext_inner_right ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left, ← hsym (u k) y, hρ_basis k]
  refine wedge_no_traceClass_representation m hm K ρ hρ_tc π fun a => ?_
  have htr := traceClass_hasSum_operatorTrace u (traceClass_mul_right hρ_tc (π a))
  have hterm : (fun k : κ => inner ℂ (u k) ((ρ * π a) (u k))) =
      fun k : κ => (lam k : ℂ) * inner ℂ (u k) (π a (u k)) := by
    funext k
    change inner ℂ (u k) (ρ (π a (u k))) = _
    rw [← ContinuousLinearMap.adjoint_inner_left, hρ_adj k, inner_smul_left,
      Complex.conj_ofReal]
  rw [hterm] at htr
  exact htr.unique (hrep a)

theorem wedge_no_finiteDim_trace_representation (m : ℝ) (hm : 0 < m)
    (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K]
    (ρ : K →L[ℂ] K)
    (π : (wedgeVN m hm).toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K)) :
    ¬ ∀ a : (wedgeVN m hm).toStarSubalgebra,
        LinearMap.trace ℂ K ((ρ * π a).toLinearMap) =
          inner ℂ (vacuum (OneParticleSpace m hm))
            ((a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
              (vacuum (OneParticleSpace m hm))) := by
  intro hrep
  refine wedge_no_traceClass_representation m hm K ρ (isTraceClass_of_finiteDim ρ) π fun a => ?_
  rw [operatorTrace_eq_linearMap_trace (ρ * π a)]
  exact hrep a

theorem wedge_no_separable_countablyAdditive_effect_representation (m : ℝ) (hm : 0 < m)
    (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K]
    (π : (wedgeVN m hm).toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K))
    (μ : PhysProof.ItFromBit.OpEffectMeasure K)
    (hμ : ∀ E : PhysProof.ItFromBit.OpEffect K,
      (μ.toFun E : ℂ) =
        inner ℂ (vacuum (OneParticleSpace m hm))
          (((π.symm E.val : (wedgeVN m hm).toStarSubalgebra) :
            ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
            (vacuum (OneParticleSpace m hm)))) :
    ¬ PhysProof.ItFromBit.IsCountablyAdditive μ := by
  intro hσ
  let ψ : (K →L[ℂ] K) →ₗ[ℂ] ℂ :=
    { toFun := fun X =>
        inner ℂ (vacuum (OneParticleSpace m hm))
          (((π.symm X : (wedgeVN m hm).toStarSubalgebra) :
            ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
            (vacuum (OneParticleSpace m hm)))
      map_add' := fun X Y => by
        let Ω : ScalarFockSpace m hm := vacuum (OneParticleSpace m hm)
        change inner ℂ Ω (((π.symm (X + Y) : (wedgeVN m hm).toStarSubalgebra) :
          ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) Ω) =
          inner ℂ Ω (((π.symm X : (wedgeVN m hm).toStarSubalgebra) :
            ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) Ω) +
          inner ℂ Ω (((π.symm Y : (wedgeVN m hm).toStarSubalgebra) :
            ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) Ω)
        rw [map_add]
        exact inner_add_right Ω _ _
      map_smul' := fun c X => by
        let Ω : ScalarFockSpace m hm := vacuum (OneParticleSpace m hm)
        change inner ℂ Ω (((π.symm (c • X) : (wedgeVN m hm).toStarSubalgebra) :
          ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) Ω) =
          c * inner ℂ Ω (((π.symm X : (wedgeVN m hm).toStarSubalgebra) :
            ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) Ω)
        rw [map_smul]
        exact inner_smul_right Ω _ c }
  have hbusch_eq : ∀ X : K →L[ℂ] K, PhysProof.ItFromBit.buschState μ X = ψ X := fun X =>
    (PhysProof.ItFromBit.buschState_unique_linear μ ψ (fun E => (hμ E).symm) X).symm
  have hbusch_a : ∀ a : (wedgeVN m hm).toStarSubalgebra,
      PhysProof.ItFromBit.buschState μ (π a) =
        inner ℂ (vacuum (OneParticleSpace m hm))
          ((a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
            (vacuum (OneParticleSpace m hm))) := fun a => by
    rw [hbusch_eq (π a)]
    change inner ℂ (vacuum _) (((π.symm (π a) : (wedgeVN m hm).toStarSubalgebra) :
      ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) (vacuum _)) = _
    rw [π.symm_apply_apply]
  by_cases hfin : FiniteDimensional ℂ K
  · let b := stdOrthonormalBasis ℂ K
    refine wedge_no_finiteDim_trace_representation m hm K
      (PhysProof.ItFromBit.buschDensityOp μ) π fun a => ?_
    rw [LinearMap.trace_eq_sum_inner _ b]
    have hterm : ∀ i : Fin (Module.finrank ℂ K),
        inner ℂ (b i) (((PhysProof.ItFromBit.buschDensityOp μ * π a).toLinearMap) (b i)) =
          PhysProof.ItFromBit.buschState μ (π a * PhysProof.ItFromBit.rankOneOp (b i) (b i)) :=
      fun i => PhysProof.ItFromBit.buschDensityOp_inner_comp μ (π a) (b i)
    simp_rw [hterm]
    rw [← map_sum, ← Finset.mul_sum]
    have hsum_id : (∑ i : Fin (Module.finrank ℂ K),
        PhysProof.ItFromBit.rankOneOp (b i) (b i)) = (1 : K →L[ℂ] K) := by
      ext x
      simp only [_root_.sum_apply, PhysProof.ItFromBit.rankOneOp_apply]
      exact b.sum_repr' x
    rw [hsum_id, mul_one, hbusch_a a]
  · obtain ⟨e⟩ := exists_nat_hilbertBasis_of_separable_infinite (K := K) hfin
    have hnorm : HasSum (fun n : ℕ =>
        μ.toFun (PhysProof.ItFromBit.rankOneProj (e.orthonormal.1 n))) 1 := by
      have h := hσ (fun n => PhysProof.ItFromBit.rankOneProj (e.orthonormal.1 n))
        PhysProof.ItFromBit.OpEffect.one (fun x => by
          have hx := e.hasSum_repr x
          refine hx.congr_fun fun n => ?_
          change inner ℂ (e n) x • e n = e.repr x n • e n
          rw [e.repr_apply_apply])
      rwa [μ.map_one] at h
    have horth' : Orthonormal ℂ (fun n : ULift.{u, 0} ℕ => e n.down) :=
      e.orthonormal.comp ULift.down ULift.down_injective
    have hrange' : Set.range (fun n : ULift.{u, 0} ℕ => e n.down) = Set.range e := by
      ext x
      constructor
      · rintro ⟨n, rfl⟩; exact ⟨n.down, rfl⟩
      · rintro ⟨n, rfl⟩; exact ⟨ULift.up n, rfl⟩
    have hbot' : (Submodule.span ℂ (Set.range (fun n : ULift.{u, 0} ℕ => e n.down)))ᗮ = ⊥ := by
      rw [hrange', ← Submodule.orthogonal_closure, e.dense_span, Submodule.top_orthogonal_eq_bot]
    let e' : HilbertBasis (ULift.{u, 0} ℕ) ℂ K := HilbertBasis.mkOfOrthogonalEqBot horth' hbot'
    have hnorm' : HasSum (fun n : ULift.{u, 0} ℕ =>
        μ.toFun (PhysProof.ItFromBit.rankOneProj (e'.orthonormal.1 n))) 1 := by
      have h1 := Equiv.ulift.{u, 0}.hasSum_iff.mpr hnorm
      refine h1.congr_fun fun n => ?_
      have he' : e' n = e n.down := by
        dsimp only [e']
        rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
      congr 1
      apply Subtype.ext
      change PhysProof.ItFromBit.rankOneOp (e' n) (e' n) =
        PhysProof.ItFromBit.rankOneOp (e n.down) (e n.down)
      rw [he']
    have htc : PhysProof.Analysis.IsTraceClass (PhysProof.ItFromBit.buschDensityOp μ) :=
      PhysProof.ItFromBit.buschDensityOp_isTraceClass μ e' hnorm'
    refine wedge_no_traceClass_representation m hm K
      (PhysProof.ItFromBit.buschDensityOp μ) htc π fun a => ?_
    have htr1 := traceClass_hasSum_operatorTrace e (traceClass_mul_right htc (π a))
    have htr2 := PhysProof.ItFromBit.buschDensityOp_hasSum_trace_of_basis_hasSum μ e hnorm (π a)
    rw [hbusch_a a] at htr2
    exact htr1.unique htr2

end Part3TraceAndNoDensityMatrix

section WitnessesAndControls

private def matToFin2Clm (A : Matrix (Fin 2) (Fin 2) ℂ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis A).toContinuousLinearMap

private def clmToFin2Mat (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis T.toLinearMap

private theorem matToFin2Clm_apply (A : Matrix (Fin 2) (Fin 2) ℂ)
    (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    matToFin2Clm A v i = ∑ j : Fin 2, A i j * v j := by
  change (Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis A v) i = _
  fin_cases i <;> simp [Matrix.toLin_apply, Matrix.mulVec, dotProduct]

private theorem matToFin2Clm_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    matToFin2Clm (A * B) = matToFin2Clm A * matToFin2Clm B := by
  ext v i
  change matToFin2Clm (A * B) v i = matToFin2Clm A (matToFin2Clm B v) i
  simp only [matToFin2Clm_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem matToFin2Clm_star (A : Matrix (Fin 2) (Fin 2) ℂ) :
    star (matToFin2Clm A) = matToFin2Clm Aᴴ := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun u v => ?_).symm
  simp only [PiLp.inner_apply, RCLike.inner_apply, matToFin2Clm_apply,
    Matrix.conjTranspose_apply, Fin.sum_univ_two, map_add, map_mul, Complex.star_def,
    Complex.conj_conj]
  ring

private theorem clmToFin2Mat_matToFin2Clm (A : Matrix (Fin 2) (Fin 2) ℂ) :
    clmToFin2Mat (matToFin2Clm A) = A := by
  unfold clmToFin2Mat matToFin2Clm
  exact LinearMap.toMatrix_toLin _ _ A

private theorem matToFin2Clm_clmToFin2Mat
    (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
    matToFin2Clm (clmToFin2Mat T) = T := by
  apply ContinuousLinearMap.ext
  intro v
  change (Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis T.toLinearMap)) v = T v
  rw [Matrix.toLin_toMatrix]
  rfl

private theorem leftMulOp_injective {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (h : leftMulOp A = leftMulOp B) : A = B := by
  have h1 := congrArg (fun T : HS (Fin 2) →L[ℂ] HS (Fin 2) => toMat (T (ofMat 1))) h
  simpa [leftMulOp_apply, toMat_ofMat] using h1

private theorem leftMulOp_mul_eq (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    leftMulOp (A * B) = leftMulOp A * leftMulOp B := by
  ext v ⟨i, j⟩
  change ((A * B) * toMat v) i j = (A * (B * toMat v)) i j
  rw [Matrix.mul_assoc]

private def twoLevelStarEquiv :
    twoLevelModularData.M.toStarSubalgebra ≃⋆ₐ[ℂ]
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) where
  toFun a := matToFin2Clm (toMat ((a : HS (Fin 2) →L[ℂ] HS (Fin 2)) (ofMat 1)))
  invFun T := ⟨leftMulOp (clmToFin2Mat T), (mem_leftMulVN_iff _).mpr ⟨_, rfl⟩⟩
  left_inv a := by
    apply Subtype.ext
    obtain ⟨A, hA⟩ := (mem_leftMulVN_iff (a : HS (Fin 2) →L[ℂ] HS (Fin 2))).mp a.property
    change leftMulOp (clmToFin2Mat (matToFin2Clm
      (toMat ((a : HS (Fin 2) →L[ℂ] HS (Fin 2)) (ofMat 1))))) =
      (a : HS (Fin 2) →L[ℂ] HS (Fin 2))
    rw [clmToFin2Mat_matToFin2Clm, hA, leftMulOp_apply, toMat_ofMat, toMat_ofMat, Matrix.mul_one]
  right_inv T := by
    change matToFin2Clm (toMat (leftMulOp (clmToFin2Mat T) (ofMat 1))) = T
    rw [leftMulOp_apply, toMat_ofMat, toMat_ofMat, Matrix.mul_one, matToFin2Clm_clmToFin2Mat]
  map_mul' a b := by
    obtain ⟨A, hA⟩ := (mem_leftMulVN_iff (a : HS (Fin 2) →L[ℂ] HS (Fin 2))).mp a.property
    obtain ⟨B, hB⟩ := (mem_leftMulVN_iff (b : HS (Fin 2) →L[ℂ] HS (Fin 2))).mp b.property
    have hAB : ((a * b : twoLevelModularData.M.toStarSubalgebra) :
        HS (Fin 2) →L[ℂ] HS (Fin 2)) = leftMulOp (A * B) := by
      change (a : HS (Fin 2) →L[ℂ] HS (Fin 2)) * (b : HS (Fin 2) →L[ℂ] HS (Fin 2)) = _
      rw [hA, hB, ← leftMulOp_mul_eq]
    change matToFin2Clm (toMat (((a * b : twoLevelModularData.M.toStarSubalgebra) :
        HS (Fin 2) →L[ℂ] HS (Fin 2)) (ofMat 1))) =
      matToFin2Clm (toMat ((a : HS (Fin 2) →L[ℂ] HS (Fin 2)) (ofMat 1))) *
      matToFin2Clm (toMat ((b : HS (Fin 2) →L[ℂ] HS (Fin 2)) (ofMat 1)))
    rw [hAB, hA, hB, leftMulOp_apply, leftMulOp_apply, leftMulOp_apply,
      toMat_ofMat, toMat_ofMat, toMat_ofMat, toMat_ofMat,
      Matrix.mul_one, Matrix.mul_one, Matrix.mul_one, matToFin2Clm_mul]
  map_add' a b := by
    ext v i
    change matToFin2Clm (toMat ((a : HS (Fin 2) →L[ℂ] HS (Fin 2)) (ofMat 1) +
      (b : HS (Fin 2) →L[ℂ] HS (Fin 2)) (ofMat 1))) v i =
      matToFin2Clm (toMat ((a : HS (Fin 2) →L[ℂ] HS (Fin 2)) (ofMat 1))) v i +
      matToFin2Clm (toMat ((b : HS (Fin 2) →L[ℂ] HS (Fin 2)) (ofMat 1))) v i
    rw [matToFin2Clm_apply, matToFin2Clm_apply, matToFin2Clm_apply]
    have hsum : ∀ j : Fin 2, toMat ((a : HS (Fin 2) →L[ℂ] HS (Fin 2)) (ofMat 1) +
        (b : HS (Fin 2) →L[ℂ] HS (Fin 2)) (ofMat 1)) i j =
        toMat ((a : HS (Fin 2) →L[ℂ] HS (Fin 2)) (ofMat 1)) i j +
        toMat ((b : HS (Fin 2) →L[ℂ] HS (Fin 2)) (ofMat 1)) i j := fun _ => rfl
    simp_rw [hsum, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    ext v i
    change matToFin2Clm (toMat (c • (a : HS (Fin 2) →L[ℂ] HS (Fin 2)) (ofMat 1))) v i =
      c * matToFin2Clm (toMat ((a : HS (Fin 2) →L[ℂ] HS (Fin 2)) (ofMat 1))) v i
    rw [matToFin2Clm_apply, matToFin2Clm_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (c * toMat ((a : HS (Fin 2) →L[ℂ] HS (Fin 2)) (ofMat 1)) i j) * v j = _
    ring
  map_star' a := by
    obtain ⟨A, hA⟩ := (mem_leftMulVN_iff (a : HS (Fin 2) →L[ℂ] HS (Fin 2))).mp a.property
    have hAs : ((star a : twoLevelModularData.M.toStarSubalgebra) :
        HS (Fin 2) →L[ℂ] HS (Fin 2)) = leftMulOp Aᴴ := by
      change star (a : HS (Fin 2) →L[ℂ] HS (Fin 2)) = leftMulOp Aᴴ
      rw [hA, leftMulOp_star]
    change matToFin2Clm (toMat (((star a : twoLevelModularData.M.toStarSubalgebra) :
        HS (Fin 2) →L[ℂ] HS (Fin 2)) (ofMat 1))) =
      star (matToFin2Clm (toMat ((a : HS (Fin 2) →L[ℂ] HS (Fin 2)) (ofMat 1))))
    rw [hAs, hA, leftMulOp_apply, leftMulOp_apply, toMat_ofMat, toMat_ofMat, toMat_ofMat,
      Matrix.mul_one, Matrix.mul_one, matToFin2Clm_star]

theorem twoLevelModularData_has_density_matrix :
    ∃ (ρ : DensityOperatorOn (EuclideanSpace ℂ (Fin 2)))
      (π : twoLevelModularData.M.toStarSubalgebra ≃⋆ₐ[ℂ]
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))),
      ∀ a : twoLevelModularData.M.toStarSubalgebra,
        inner ℂ twoLevelModularData.xi
          ((a : HS (Fin 2) →L[ℂ] HS (Fin 2)) twoLevelModularData.xi) =
          operatorTrace (ρ.op * π a) := by
  let w : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i => (w i : ℂ)
  let ρOp : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := matToFin2Clm W
  have hρ_nn : 0 ≤ ρOp := by
    let Smat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i => (Real.sqrt (w i) : ℂ)
    have hS : Smatᴴ * Smat = W := by
      dsimp only [Smat, W]
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      have hwi : 0 ≤ w i := by
        fin_cases i
        · simp only [w]; norm_num
        · simp only [w]; norm_num
      rw [Real.mul_self_sqrt hwi]
    have hfac : ρOp = star (matToFin2Clm Smat) * matToFin2Clm Smat := by
      rw [matToFin2Clm_star, ← matToFin2Clm_mul, hS]
    rw [hfac]
    exact star_mul_self_nonneg (matToFin2Clm Smat)
  have hρ_tr : operatorTrace ρOp = 1 := by
    rw [operatorTrace_eq_linearMap_trace ρOp]
    have htr := LinearMap.trace_eq_matrix_trace ℂ
      (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis ρOp.toLinearMap
    change LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 2)) ρOp.toLinearMap = 1
    rw [htr]
    change Matrix.trace (clmToFin2Mat (matToFin2Clm W)) = 1
    rw [clmToFin2Mat_matToFin2Clm, Matrix.trace_diagonal, Fin.sum_univ_two]
    dsimp only [w]
    norm_num
  let ρ : DensityOperatorOn (EuclideanSpace ℂ (Fin 2)) :=
    { op := ρOp
      nonneg := hρ_nn
      traceClass := isTraceClass_of_finiteDim ρOp
      trace_one := hρ_tr }
  refine ⟨ρ, twoLevelStarEquiv, fun a => ?_⟩
  obtain ⟨A, hA⟩ := (mem_leftMulVN_iff (a : HS (Fin 2) →L[ℂ] HS (Fin 2))).mp a.property
  have hL : inner ℂ twoLevelModularData.xi
      ((a : HS (Fin 2) →L[ℂ] HS (Fin 2)) twoLevelModularData.xi) = (A * W).trace := by
    change twoLevelModularData.state (a : HS (Fin 2) →L[ℂ] HS (Fin 2)) = (A * W).trace
    rw [hA]
    unfold twoLevelModularData
    exact finiteModularData_state w _ _ A
  have hπa : twoLevelStarEquiv a = matToFin2Clm A := by
    change matToFin2Clm (toMat ((a : HS (Fin 2) →L[ℂ] HS (Fin 2)) (ofMat 1))) = matToFin2Clm A
    rw [hA, leftMulOp_apply, toMat_ofMat, toMat_ofMat, Matrix.mul_one]
  have hR : operatorTrace (ρ.op * twoLevelStarEquiv a) = (W * A).trace := by
    change operatorTrace (matToFin2Clm W * twoLevelStarEquiv a) = (W * A).trace
    rw [hπa, ← matToFin2Clm_mul, operatorTrace_eq_linearMap_trace,
      LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis]
    change Matrix.trace (clmToFin2Mat (matToFin2Clm (W * A))) = (W * A).trace
    rw [clmToFin2Mat_matToFin2Clm]
  rw [hL, hR, Matrix.trace_mul_comm]

theorem twoLevelModularData_centralizer_witness :
    ∃ a b : HS (Fin 2) →L[ℂ] HS (Fin 2),
      InStateCentralizer twoLevelModularData.M twoLevelModularData.xi a ∧
      (∀ c : ℂ, a ≠ c • (1 : HS (Fin 2) →L[ℂ] HS (Fin 2))) ∧
      (∀ t : ℝ, twoLevelModularData.D.unitary t (a twoLevelModularData.xi) =
        a twoLevelModularData.xi) ∧
      b ∈ twoLevelModularData.M ∧
      ¬ InStateCentralizer twoLevelModularData.M twoLevelModularData.xi b ∧
      twoLevelModularData.D.unitary 1 (b twoLevelModularData.xi) ≠
        b twoLevelModularData.xi := by
  let w : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i => (w i : ℂ)
  let E00 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single (0 : Fin 2) 0 1
  let E01 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single (0 : Fin 2) 1 1
  let a : HS (Fin 2) →L[ℂ] HS (Fin 2) := leftMulOp E00
  let b : HS (Fin 2) →L[ℂ] HS (Fin 2) := leftMulOp E01
  have haM : a ∈ twoLevelModularData.M := (mem_leftMulVN_iff _).mpr ⟨E00, rfl⟩
  have hbM : b ∈ twoLevelModularData.M := (mem_leftMulVN_iff _).mpr ⟨E01, rfl⟩
  have ha_cent : InStateCentralizer twoLevelModularData.M twoLevelModularData.xi a := by
    refine ⟨haM, fun c hc => ?_⟩
    obtain ⟨C, rfl⟩ := (mem_leftMulVN_iff c).mp hc
    change twoLevelModularData.state (leftMulOp E00 * leftMulOp C) =
      twoLevelModularData.state (leftMulOp C * leftMulOp E00)
    unfold twoLevelModularData
    rw [← leftMulOp_mul_eq, ← leftMulOp_mul_eq,
      finiteModularData_state w _ _, finiteModularData_state w _ _]
    have hcommW : E00 * W = W * E00 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [E00, W, w, Matrix.mul_apply, Matrix.single_apply, Matrix.diagonal_apply]
    change ((E00 * C) * W).trace = ((C * E00) * W).trace
    calc ((E00 * C) * W).trace
        = (E00 * (C * W)).trace := by rw [Matrix.mul_assoc]
      _ = ((C * W) * E00).trace := Matrix.trace_mul_comm _ _
      _ = (C * (W * E00)).trace := by rw [Matrix.mul_assoc]
      _ = (C * (E00 * W)).trace := by rw [← hcommW]
      _ = ((C * E00) * W).trace := by rw [← Matrix.mul_assoc]
  have ha_nonscalar : ∀ c : ℂ, a ≠ c • (1 : HS (Fin 2) →L[ℂ] HS (Fin 2)) := by
    intro c hc
    have hmat := congrArg (fun T : HS (Fin 2) →L[ℂ] HS (Fin 2) => toMat (T (ofMat 1))) hc
    have hL : toMat (a (ofMat 1)) = E00 := by
      rw [show a = leftMulOp E00 from rfl, leftMulOp_apply,
        toMat_ofMat, toMat_ofMat, Matrix.mul_one]
    have hR : toMat ((c • (1 : HS (Fin 2) →L[ℂ] HS (Fin 2))) (ofMat 1)) =
        c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      change c * toMat (ofMat 1) i j = c * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
      rw [toMat_ofMat]
    rw [hL, hR] at hmat
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hmat
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hmat
    have h00' : (1 : ℂ) = c := by
      simpa only [E00, Matrix.single_apply, and_self, ite_true, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one] using h00
    have h11' : (0 : ℂ) = c := by
      simpa only [E00, Matrix.single_apply, Fin.reduceEq, and_self, ite_false, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one] using h11
    exact one_ne_zero (h00'.trans h11'.symm)
  have ha_fix : ∀ t : ℝ, twoLevelModularData.D.unitary t (a twoLevelModularData.xi) =
      a twoLevelModularData.xi :=
    modularFlow_fixes_vector_of_inStateCentralizer twoLevelModularData ha_cent
  have hb_not_cent : ¬ InStateCentralizer twoLevelModularData.M twoLevelModularData.xi b := by
    intro hcent
    have hEq := hcent.2 (star b) (star_mem hbM)
    change twoLevelModularData.state (leftMulOp E01 * star (leftMulOp E01)) =
      twoLevelModularData.state (star (leftMulOp E01) * leftMulOp E01) at hEq
    unfold twoLevelModularData at hEq
    rw [leftMulOp_star, ← leftMulOp_mul_eq, ← leftMulOp_mul_eq,
      finiteModularData_state w _ _, finiteModularData_state w _ _] at hEq
    simp [E01, w, Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Matrix.diagonal_apply] at hEq
    norm_num at hEq
  have hb_not_fix : twoLevelModularData.D.unitary 1 (b twoLevelModularData.xi) ≠
      b twoLevelModularData.xi := by
    intro hfix
    have h01 := congrArg (fun v : HS (Fin 2) => v (0, 1)) hfix
    have hxi01 : (b twoLevelModularData.xi) (0, 1) = (((3 / 4 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      change (E01 * diagRpow w (1 / 2)) 0 1 = _
      simp [E01, diagRpow, w, Matrix.mul_apply, Matrix.single_apply, Matrix.diagonal_apply]
    have hlhs : (twoLevelModularData.D.unitary 1 (b twoLevelModularData.xi)) (0, 1) =
        Complex.exp (((logRatio w (0, 1) : ℝ) : ℂ) * Complex.I) *
          (((3 / 4 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      change spectralCharacter 1 (logRatio w (0, 1)) * (b twoLevelModularData.xi) (0, 1) = _
      rw [hxi01]
      simp [spectralCharacter]
    rw [hlhs, hxi01] at h01
    have hpow_ne : (((3 / 4 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hexp1 : Complex.exp (((logRatio w (0, 1) : ℝ) : ℂ) * Complex.I) = 1 := by
      have := mul_right_cancel₀ hpow_ne (h01.trans (one_mul _).symm)
      exact this
    have hlr : logRatio w (0, 1) = -Real.log 3 := by
      unfold logRatio
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
        Real.log_one]
      ring
    rw [hlr] at hexp1
    have hneg_lt : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hlog3_lt_2pi : Real.log 3 < 2 * Real.pi := by
      have h1 : Real.log 3 < 2 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 : ℝ)]
      linarith [Real.pi_gt_three]
    rw [Complex.exp_eq_one_iff] at hexp1
    obtain ⟨n, hn⟩ := hexp1
    have hreal : (-Real.log 3 : ℝ) = (n : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hn
      have h1 : (((-Real.log 3 : ℝ) : ℂ) * Complex.I).im = -Real.log 3 := by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero]
      have h2 : ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = (n : ℝ) * (2 * Real.pi) := by
        have hrew : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
            (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [hrew, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero]
      rw [h1, h2] at him
      exact him
    have hn_lt : (n : ℝ) < 0 := by nlinarith [Real.pi_pos]
    have hn_gt : (-1 : ℝ) < (n : ℝ) := by nlinarith [Real.pi_pos]
    have hn_int_lt : n < 0 := by exact_mod_cast hn_lt
    have hn_int_gt : -1 < n := by exact_mod_cast hn_gt
    omega
  exact ⟨a, b, ha_cent, ha_nonscalar, ha_fix, hbM, hb_not_cent, hb_not_fix⟩

theorem wedge_boost_vacuum_vs_oneParticle_control (m : ℝ) (hm : 0 < m) :
    (∀ s : ℝ, poincare m hm (0, xBoost s) (vacuum (OneParticleSpace m hm)) =
      vacuum (OneParticleSpace m hm)) ∧
    ∃ ψ : ScalarFockSpace m hm,
      ψ ≠ 0 ∧
      (∀ c : ℂ, ψ ≠ c • vacuum (OneParticleSpace m hm)) ∧
      ∃ s : ℝ, poincare m hm (0, xBoost s) ψ ≠ ψ := by
  refine ⟨fun s => secondQuantization_vacuum (OneParticleSpace m hm) _, ?_⟩
  obtain ⟨f, hf⟩ := massShellRestriction_nonzero m hm
  let u : OneParticleSpace m hm := massShellRestriction m hm f
  let ψ : ScalarFockSpace m hm := segalField u (vacuum (OneParticleSpace m hm))
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have hn := segalField_vacuum_norm u
    have h0' : segalField u (vacuum (OneParticleSpace m hm)) = 0 := h0
    rw [h0', norm_zero] at hn
    exact hf (norm_eq_zero.mp hn.symm)
  have hψ_nonvac : ∀ c : ℂ, ψ ≠ c • vacuum (OneParticleSpace m hm) := by
    intro c hc
    have horth : inner ℂ (vacuum (OneParticleSpace m hm)) ψ = 0 := by
      dsimp only [ψ]
      rw [← inner_conj_symm, segalField_vacuum_inner_zero, map_zero]
    rw [hc, inner_smul_right, vacuum_inner_self, mul_one] at horth
    rw [horth, zero_smul] at hc
    exact hψ_ne hc
  refine ⟨ψ, hψ_ne, hψ_nonvac, ?_⟩
  by_contra hfix
  push Not at hfix
  obtain ⟨c, hc⟩ := eq_smul_vacuum_of_xBoost_invariant m hm ψ hfix
  exact hψ_nonvac c hc

end WitnessesAndControls

assert_pure_kernel modularFlow_fixes_vector_of_inStateCentralizer
assert_pure_kernel modularFlow_fixes_op_of_inStateCentralizer
assert_pure_kernel oneParticle_xBoost_weakMixing
assert_pure_kernel eq_smul_vacuum_of_xBoost_invariant
assert_pure_kernel eq_smul_vacuum_of_wedgeModularFlow_invariant
assert_pure_kernel eq_smul_one_of_mem_wedgeVN_modularFlow_fix_vacuum
assert_pure_kernel wedgeStandardModularData_scalarCentralizer
assert_pure_kernel wedge_state_centralizer_eq_scalars
assert_pure_kernel wedgeVN_trivial_center
assert_pure_kernel mem_stateCentralizer_of_comm_traceClass_rep
assert_pure_kernel no_traceClass_representation_of_scalar_modular_fixed
assert_pure_kernel wedge_noncommuting_witness
assert_pure_kernel wedge_no_traceClass_representation
assert_pure_kernel wedge_no_positive_trace_representation
assert_pure_kernel freeScalar_wedge_no_density_matrix
assert_pure_kernel wedge_no_spectral_mixture_representation
assert_pure_kernel wedge_no_finiteDim_trace_representation
assert_pure_kernel wedge_no_separable_countablyAdditive_effect_representation
assert_pure_kernel twoLevelModularData_has_density_matrix
assert_pure_kernel twoLevelModularData_centralizer_witness
assert_pure_kernel wedge_boost_vacuum_vs_oneParticle_control

assert_statement_coupled modularFlow_fixes_vector_of_inStateCentralizer
  [StandardModularData, InStateCentralizer]
assert_statement_coupled oneParticle_xBoost_weakMixing [poincareOneParticle, xBoost]
assert_statement_coupled eq_smul_vacuum_of_wedgeModularFlow_invariant
  [wedgeStandardModularData, vacuum]
assert_statement_coupled wedgeStandardModularData_scalarCentralizer [wedgeStandardModularData]
assert_statement_coupled wedge_no_traceClass_representation
  [wedgeVN, vacuum, PhysProof.Analysis.IsTraceClass, operatorTrace]
assert_statement_coupled freeScalar_wedge_no_density_matrix
  [wedgeVN, vacuum, DensityOperatorOn, operatorTrace]
assert_statement_coupled wedge_no_separable_countablyAdditive_effect_representation
  [wedgeVN, vacuum, PhysProof.ItFromBit.OpEffectMeasure, PhysProof.ItFromBit.IsCountablyAdditive]
assert_statement_coupled twoLevelModularData_has_density_matrix
  [twoLevelModularData, DensityOperatorOn, operatorTrace]

end

end PhysProof.Physics.QFT.FreeField.FreeScalarWedgeNoDensityMatrix
