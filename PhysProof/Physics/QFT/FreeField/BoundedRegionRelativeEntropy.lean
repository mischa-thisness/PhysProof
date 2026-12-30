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

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem graphProjection_tendsto_of_increasing_algebras
    (S : ℕ → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hmono : Monotone (fun n => (S n).M))
    (hle : ∀ n, (S n).M ≤ S₀.M)
    (hcomm : ∀ b : H →L[ℂ] H, (∀ n, b ∈ (S n).M.commutant) → b ∈ S₀.M.commutant)
    (hphi : ∀ n, (S n).phi = S₀.phi)
    (hpsi : ∀ n, (S n).psi = S₀.psi)
    (p : HilbertPair H) :
    Tendsto (fun n => graphProjection (S n) p) atTop (𝓝 (graphProjection S₀ p)) := by
  sorry

theorem arakiApprox_tendsto_of_increasing_algebras
    (S : ℕ → RelativeCyclicSeparatingData H) (S₀ : RelativeCyclicSeparatingData H)
    (hmono : Monotone (fun n => (S n).M))
    (hle : ∀ n, (S n).M ≤ S₀.M)
    (hcomm : ∀ b : H →L[ℂ] H, (∀ n, b ∈ (S n).M.commutant) → b ∈ S₀.M.commutant)
    (hphi : ∀ n, (S n).phi = S₀.phi)
    (hpsi : ∀ n, (S n).psi = S₀.psi)
    (M : ℕ) :
    Tendsto (fun n => arakiApprox (S n) M) atTop (𝓝 (arakiApprox S₀ M)) := by
  sorry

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
  sorry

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

theorem wedge_exhaustion_commutant_eq (m : ℝ) (hm : 0 < m)
    (O : ℕ → Set MinkowskiSpace) (hO_open : ∀ n, IsOpen (O n))
    (hO_mono : Monotone O) (hO_union : (⋃ n, O n) = rightRindlerWedge) :
    ∀ b : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      (∀ n, b ∈ (regionVN m hm (O n)).commutant) → b ∈ (wedgeVN m hm).commutant := by
  sorry

theorem poincare_wedge_exhaustion_commutant_eq (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (O : ℕ → Set MinkowskiSpace)
    (hO_open : ∀ n, IsOpen (O n)) (hO_mono : Monotone O)
    (hO_union : (⋃ n, O n) = poincareActOnRegion g rightRindlerWedge) :
    ∀ b : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      (∀ n, b ∈ (regionVN m hm (O n)).commutant) →
        b ∈ (poincareWedgeVN m hm g).commutant := by
  sorry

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
          (bicommutantVN_regionAlgebra_mono m hm hsub huO₁) huL huR) := by
  sorry

theorem bounded_region_unitary_arakiRelativeEntropy_le_wedge (m : ℝ) (hm : 0 < m)
    {O : Set MinkowskiSpace} (hO : IsOpen O) (hOne : O.Nonempty)
    (hObdd : Bornology.IsBounded O) (hOW : O ⊆ rightRindlerWedge)
    (u : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (huO : u ∈ regionVN m hm O) (huL : star u * u = 1) (huR : u * star u = 1) :
    arakiRelativeEntropy
        (boundedRegionUnitaryRelativeData m hm O hO hOne hObdd u huO huL huR) ≤
      arakiRelativeEntropy
        (wedgeUnitaryRelativeData m hm u
          (bicommutantVN_regionAlgebra_mono m hm hOW huO) huL huR) := by
  sorry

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
  sorry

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
          (bicommutantVN_regionAlgebra_mono m hm hOW huO) huL huR) := by
  sorry

theorem bounded_region_commutant_unitary_arakiRelativeEntropy_eq_zero
    (m : ℝ) (hm : 0 < m) {O : Set MinkowskiSpace}
    (hO : IsOpen O) (hOne : O.Nonempty) (hObdd : Bornology.IsBounded O)
    (u : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (huC : u ∈ (regionVN m hm O).commutant)
    (huL : star u * u = 1) (huR : u * star u = 1) :
    arakiRelativeEntropy
      (boundedRegionCommutantUnitaryRelativeData m hm O hO hOne hObdd u huC huL huR) = 0 := by
  sorry

theorem bounded_region_unitary_arakiRelativeEntropy_eq_zero_of_causalComplement
    (m : ℝ) (hm : 0 < m) {O V : Set MinkowskiSpace}
    (hO : IsOpen O) (hOne : O.Nonempty) (hObdd : Bornology.IsBounded O)
    (hVO : V ⊆ causalComplement O)
    (u : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (huV : u ∈ regionVN m hm V) (huL : star u * u = 1) (huR : u * star u = 1) :
    arakiRelativeEntropy
      (boundedRegionCommutantUnitaryRelativeData m hm O hO hOne hObdd u
        (regionVN_le_commutant_of_subset_causalComplement m hm hVO huV) huL huR) = 0 := by
  sorry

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
      arakiRelativeEntropy (wedgeUnitaryRelativeData m hm u huW huL huR) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

end BoundedRegionUnitaryEntropy

section ConcreteWitnesses

def wedgeExhaustion (n : ℕ) : Set MinkowskiSpace :=
  rightRindlerWedge ∩ Metric.ball 0 ((n : ℝ) + 2)

theorem wedgeExhaustion_open (n : ℕ) : IsOpen (wedgeExhaustion n) :=
  isOpen_rightRindlerWedge.inter Metric.isOpen_ball

theorem wedgeExhaustion_nonempty (n : ℕ) : (wedgeExhaustion n).Nonempty := by
  refine ⟨![0, 1, 0, 0], ?_, ?_⟩
  · change |(![0, 1, 0, 0] : MinkowskiSpace) 0| < (![0, 1, 0, 0] : MinkowskiSpace) 1
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [Metric.mem_ball, dist_zero_right]
    have hnorm : ‖(![0, 1, 0, 0] : MinkowskiSpace)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      fin_cases i <;> norm_num
    linarith [Nat.cast_nonneg (α := ℝ) n]

theorem wedgeExhaustion_bounded (n : ℕ) : Bornology.IsBounded (wedgeExhaustion n) :=
  Metric.isBounded_ball.subset Set.inter_subset_right

theorem wedgeExhaustion_mono : Monotone wedgeExhaustion := by
  intro i j hij x hx
  refine ⟨hx.1, ?_⟩
  have hx2 : ‖x‖ < (i : ℝ) + 2 := by simpa [Metric.mem_ball, dist_zero_right] using hx.2
  rw [Metric.mem_ball, dist_zero_right]
  have hcast : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  linarith

theorem wedgeExhaustion_iUnion : (⋃ n, wedgeExhaustion n) = rightRindlerWedge := by
  ext x
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, hx⟩
    exact hx.1
  · intro hx
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    refine Set.mem_iUnion.mpr ⟨n, hx, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    linarith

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
  sorry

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

end

end PhysProof.Physics.QFT.FreeField.BoundedRegionRelativeEntropy
