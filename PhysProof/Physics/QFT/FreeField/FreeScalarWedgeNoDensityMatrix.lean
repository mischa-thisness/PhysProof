import PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar
import PhysProof.Physics.QFT.FreeField.FockWeakMixing
import PhysProof.Analysis.HilbertSchmidt
import PhysProof.Foundations.ItFromBit.InfiniteBuschTheorem
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel

/-! Vacuum Wedge Has No Density Matrix — One right Rindler wedge of one massive flat 4D free scalar field has no density-operator trace representation on B(K); usual entropy lacks a density matrix, not a finite value. -/

namespace PhysProof.Physics.QFT.FreeField.FreeScalarWedgeNoDensityMatrix

open Filter MeasureTheory Set Topology
open PhysProof.BoseFockSpace PhysProof.FockAntiunitary PhysProof.FreeScalarLocalAlgebras
open PhysProof.FreeScalarVacuumAlgebraNet
open PhysProof.ModularTheory.BoundedRecovery
open PhysProof.Analysis.ModularTheory.FiniteGNSBridge
open PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar
open scoped BigOperators Matrix ComplexConjugate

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

theorem inStateCentralizer_star (M : VonNeumannAlgebra H) (xi : H)
    {a : H →L[ℂ] H} (ha : InStateCentralizer M xi a) :
    InStateCentralizer M xi (star a) := by
  sorry

theorem inTomitaAdjointGraph_iff_halfGraph (S : StandardModularData H) (x y : H) :
    InTomitaAdjointGraph S.M S.xi x y ↔ (S.J x, y) ∈ S.D.halfGraph := by
  sorry

theorem tomita_adjoint_of_inStateCentralizer (S : StandardModularData H)
    {a : H →L[ℂ] H} (ha : InStateCentralizer S.M S.xi a) :
    InTomitaAdjointGraph S.M S.xi ((star a) S.xi) (a S.xi) ∧
    InTomitaAdjointGraph S.M S.xi (a S.xi) ((star a) S.xi) ∧
    (a S.xi, a S.xi) ∈ S.D.halfGraph := by
  sorry

theorem modularFlow_fixes_vector_of_inStateCentralizer (S : StandardModularData H)
    {a : H →L[ℂ] H} (ha : InStateCentralizer S.M S.xi a) (t : ℝ) :
    S.D.unitary t (a S.xi) = a S.xi := by
  sorry

theorem modularFlow_fixes_op_of_inStateCentralizer (S : StandardModularData H)
    {a : H →L[ℂ] H} (ha : InStateCentralizer S.M S.xi a) (t : ℝ) :
    S.sigma t a = a := by
  sorry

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
    ∃ c : ℂ, a = c • (1 : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) :=
  eq_smul_one_of_mem_wedgeVN_modularFlow_fix_vacuum m hm ha.1
    (modularFlow_fixes_vector_of_inStateCentralizer (wedgeStandardModularData m hm) ha)

theorem wedgeVN_trivial_center (m : ℝ) (hm : 0 < m)
    {a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm}
    (ha : a ∈ wedgeVN m hm) (hcomm : a ∈ (wedgeVN m hm).commutant) :
    ∃ c : ℂ, a = c • (1 : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) := by
  refine wedge_state_centralizer_eq_scalars m hm ⟨ha, fun b hb => ?_⟩
  rw [(VonNeumannAlgebra.mem_commutant_iff.mp hcomm) b hb]

end Part2Physics

section Part3TraceAndNoDensityMatrix

theorem isTraceClass_of_nonneg_hasSum_trace {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {ι : Type v} (e : HilbertBasis ι ℂ K)
    {ρ : K →L[ℂ] K} (hρ : 0 ≤ ρ) {c : ℂ}
    (hsum : HasSum (fun i => inner ℂ (e i) (ρ (e i))) c) :
    PhysProof.Analysis.IsTraceClass ρ := by
  sorry

theorem traceClass_hasSum_operatorTrace {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {ι : Type v} (e : HilbertBasis ι ℂ K)
    {T : K →L[ℂ] K} (hT : PhysProof.Analysis.IsTraceClass T) :
    HasSum (fun i => inner ℂ (e i) (T (e i))) (operatorTrace T) := by
  sorry

theorem traceClass_mul_right {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {T : K →L[ℂ] K}
    (hT : PhysProof.Analysis.IsTraceClass T) (X : K →L[ℂ] K) :
    PhysProof.Analysis.IsTraceClass (T * X) := by
  sorry

theorem traceClass_mul_left {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {T : K →L[ℂ] K}
    (hT : PhysProof.Analysis.IsTraceClass T) (X : K →L[ℂ] K) :
    PhysProof.Analysis.IsTraceClass (X * T) := by
  sorry

theorem operatorTrace_mul_comm {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {T : K →L[ℂ] K}
    (hT : PhysProof.Analysis.IsTraceClass T) (X : K →L[ℂ] K) :
    operatorTrace (T * X) = operatorTrace (X * T) := by
  sorry

theorem operatorTrace_eq_linearMap_trace {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] (T : K →L[ℂ] K) :
    operatorTrace T = LinearMap.trace ℂ K T.toLinearMap := by
  sorry

theorem mem_stateCentralizer_of_comm_traceClass_rep {H : Type w} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) (xi : H)
    (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : K →L[ℂ] K) (hρ : PhysProof.Analysis.IsTraceClass ρ)
    (π : M.toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K))
    (hrep : ∀ a : M.toStarSubalgebra,
      operatorTrace (ρ * π a) = inner ℂ xi ((a : H →L[ℂ] H) xi))
    (X : K →L[ℂ] K) (hX : X * ρ = ρ * X) :
    InStateCentralizer M xi (π.symm X : H →L[ℂ] H) := by
  sorry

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
  sorry

theorem wedge_noncommuting_witness (m : ℝ) (hm : 0 < m) :
    ∃ a b : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ wedgeVN m hm ∧ b ∈ wedgeVN m hm ∧
      inner ℂ (vacuum (OneParticleSpace m hm))
        ((a * b) (vacuum (OneParticleSpace m hm))) ≠
      inner ℂ (vacuum (OneParticleSpace m hm))
        ((b * a) (vacuum (OneParticleSpace m hm))) ∧
      a * b ≠ b * a := by
  sorry

theorem wedge_exists_nonscalar (m : ℝ) (hm : 0 < m) :
    ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ wedgeVN m hm ∧
      ∀ c : ℂ, a ≠ c • (1 : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) := by
  sorry

theorem wedge_no_traceClass_representation (m : ℝ) (hm : 0 < m)
    (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : K →L[ℂ] K) (hρ : PhysProof.Analysis.IsTraceClass ρ)
    (π : (wedgeVN m hm).toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K)) :
    ¬ ∀ a : (wedgeVN m hm).toStarSubalgebra,
        operatorTrace (ρ * π a) =
          inner ℂ (vacuum (OneParticleSpace m hm))
            ((a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
              (vacuum (OneParticleSpace m hm))) := by
  sorry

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
  sorry

theorem freeScalar_wedge_no_density_matrix (m : ℝ) (hm : 0 < m) :
    ¬ ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
        (_ : CompleteSpace K) (ρ : DensityOperatorOn K)
        (π : (wedgeVN m hm).toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K)),
        ∀ a : (wedgeVN m hm).toStarSubalgebra,
          inner ℂ (vacuum (OneParticleSpace m hm))
            ((a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
              (vacuum (OneParticleSpace m hm))) =
            operatorTrace (ρ.op * π a) := by
  sorry

theorem wedge_no_spectral_mixture_representation (m : ℝ) (hm : 0 < m)
    (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {κ : Type v} (u : HilbertBasis κ ℂ K) (lam : κ → ℝ)
    (π : (wedgeVN m hm).toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K)) :
    ¬ ∀ a : (wedgeVN m hm).toStarSubalgebra,
        HasSum (fun k => (lam k : ℂ) * inner ℂ (u k) (π a (u k)))
          (inner ℂ (vacuum (OneParticleSpace m hm))
            ((a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
              (vacuum (OneParticleSpace m hm)))) := by
  sorry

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
  sorry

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
  sorry

end Part3TraceAndNoDensityMatrix

section WitnessesAndControls

theorem twoLevelModularData_has_density_matrix :
    ∃ (ρ : DensityOperatorOn (EuclideanSpace ℂ (Fin 2)))
      (π : twoLevelModularData.M.toStarSubalgebra ≃⋆ₐ[ℂ]
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))),
      ∀ a : twoLevelModularData.M.toStarSubalgebra,
        inner ℂ twoLevelModularData.xi
          ((a : HS (Fin 2) →L[ℂ] HS (Fin 2)) twoLevelModularData.xi) =
          operatorTrace (ρ.op * π a) := by
  sorry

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
  sorry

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
  let ψ : ScalarFockSpace m hm := oneParticleEmbedding (OneParticleSpace m hm) u
  have hψ_ne : ψ ≠ 0 := by
    intro hz
    exact hf ((oneParticleEmbedding (OneParticleSpace m hm)).injective
      (hz.trans (map_zero _).symm))
  have hψ_not_vac : ∀ c : ℂ, ψ ≠ c • vacuum (OneParticleSpace m hm) := by
    intro c hc
    have hz : inner ℂ (vacuum (OneParticleSpace m hm)) ψ = 0 :=
      FockWeakMixing.vacuum_inner_pureFock_succ (OneParticleSpace m hm) 0 (fun _ => u)
    rw [hc, inner_smul_right, vacuum_inner_self, mul_one] at hz
    subst c
    rw [zero_smul] at hc
    exact hψ_ne hc
  refine ⟨ψ, hψ_ne, hψ_not_vac, ?_⟩
  by_contra hfix
  obtain ⟨c, hc⟩ := eq_smul_vacuum_of_xBoost_invariant m hm ψ
    (fun s => not_ne_iff.mp (not_exists.mp hfix s))
  exact hψ_not_vac c hc

end WitnessesAndControls

assert_pure_kernel InStateCentralizer
assert_pure_kernel InTomitaAdjointGraph
assert_pure_kernel canonicalHilbertIndex
assert_pure_kernel canonicalHilbertBasis
assert_pure_kernel operatorTrace
assert_pure_kernel DensityOperatorOn
assert_pure_kernel oneParticle_xBoost_weakMixing
assert_pure_kernel eq_smul_vacuum_of_xBoost_invariant
assert_pure_kernel eq_smul_vacuum_of_wedgeModularFlow_invariant
assert_pure_kernel eq_smul_one_of_mem_wedgeVN_modularFlow_fix_vacuum
assert_pure_kernel wedgeStandardModularData_scalarCentralizer
assert_pure_kernel wedge_boost_vacuum_vs_oneParticle_control

assert_statement_coupled oneParticle_xBoost_weakMixing [poincareOneParticle, xBoost]
assert_statement_coupled eq_smul_vacuum_of_xBoost_invariant [poincare, xBoost, vacuum]
assert_statement_coupled eq_smul_vacuum_of_wedgeModularFlow_invariant
  [wedgeStandardModularData, vacuum]
assert_statement_coupled eq_smul_one_of_mem_wedgeVN_modularFlow_fix_vacuum
  [wedgeVN, wedgeStandardModularData, vacuum]
assert_statement_coupled wedgeStandardModularData_scalarCentralizer [wedgeStandardModularData]

end

end PhysProof.Physics.QFT.FreeField.FreeScalarWedgeNoDensityMatrix
