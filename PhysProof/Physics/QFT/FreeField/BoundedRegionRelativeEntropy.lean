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
  sorry

theorem bounded_region_coherent_arakiRelativeEntropy_mono (m : ℝ) (hm : 0 < m)
    {O₁ O₂ : Set MinkowskiSpace}
    (hO₁ : IsOpen O₁) (hO₁ne : O₁.Nonempty) (hO₁bdd : Bornology.IsBounded O₁)
    (hO₂ : IsOpen O₂) (hO₂ne : O₂.Nonempty) (hO₂bdd : Bornology.IsBounded O₂)
    (hsub : O₁ ⊆ O₂) (f : SchwartzSpace4) :
    arakiRelativeEntropy (boundedRegionCoherentRelativeData m hm O₁ hO₁ hO₁ne hO₁bdd f) ≤
      arakiRelativeEntropy (boundedRegionCoherentRelativeData m hm O₂ hO₂ hO₂ne hO₂bdd f) := by
  sorry

theorem bounded_region_coherent_arakiRelativeEntropy_le_wedge (m : ℝ) (hm : 0 < m)
    {O : Set MinkowskiSpace} (hO : IsOpen O) (hOne : O.Nonempty)
    (hObdd : Bornology.IsBounded O) (hOW : O ⊆ rightRindlerWedge) (f : SchwartzSpace4) :
    arakiRelativeEntropy (boundedRegionCoherentRelativeData m hm O hO hOne hObdd f) ≤
      arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm 0 f) ∧
    arakiRelativeEntropy (boundedRegionCoherentRelativeData m hm O hO hOne hObdd f) ≤
      ENNReal.ofReal (cutWedgeModularEnergy m hm 0 f) ∧
    arakiRelativeEntropy (boundedRegionCoherentRelativeData m hm O hO hOne hObdd f) < ⊤ := by
  sorry

theorem bounded_region_coherent_arakiRelativeEntropy_le_poincareWedge (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) {O : Set MinkowskiSpace}
    (hO : IsOpen O) (hOne : O.Nonempty) (hObdd : Bornology.IsBounded O)
    (hOW : O ⊆ poincareActOnRegion g rightRindlerWedge) (f : SchwartzSpace4) :
    arakiRelativeEntropy (boundedRegionCoherentRelativeData m hm O hO hOne hObdd f) ≤
      arakiRelativeEntropy (poincareWedgeCutRelativeData m hm g f) ∧
    arakiRelativeEntropy (boundedRegionCoherentRelativeData m hm O hO hOne hObdd f) ≤
      ENNReal.ofReal (cutWedgeModularEnergy m hm 0 (poincareActTestFn g⁻¹ f)) ∧
    arakiRelativeEntropy (boundedRegionCoherentRelativeData m hm O hO hOne hObdd f) < ⊤ := by
  sorry

theorem bounded_region_coherent_arakiRelativeEntropy_eq_zero_of_causalComplement
    (m : ℝ) (hm : 0 < m) {O : Set MinkowskiSpace}
    (hO : IsOpen O) (hOne : O.Nonempty) (hObdd : Bornology.IsBounded O)
    (f : SchwartzSpace4)
    (hfC : Function.support (f : PauliJordan.Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' causalComplement O) :
    arakiRelativeEntropy (boundedRegionCoherentRelativeData m hm O hO hOne hObdd f) = 0 := by
  sorry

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
  sorry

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
      arakiRelativeEntropy (poincareWedgeCutRelativeData m hm g f) := by
  sorry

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

theorem wedgeExhaustion_open (n : ℕ) : IsOpen (wedgeExhaustion n) := by
  sorry

theorem wedgeExhaustion_nonempty (n : ℕ) : (wedgeExhaustion n).Nonempty := by
  sorry

theorem wedgeExhaustion_bounded (n : ℕ) : Bornology.IsBounded (wedgeExhaustion n) := by
  sorry

theorem wedgeExhaustion_mono : Monotone wedgeExhaustion := by
  sorry

theorem wedgeExhaustion_iUnion : (⋃ n, wedgeExhaustion n) = rightRindlerWedge := by
  sorry

theorem bounded_region_reeh_schlieder_witness :
    let O := wedgeExhaustion 0
    IsOpen O ∧ O.Nonempty ∧ Bornology.IsBounded O ∧
    O ⊆ rightRindlerWedge ∧ O ≠ rightRindlerWedge ∧
    Dense {h : ScalarFockSpace 1 one_pos |
      ∃ a : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos,
        a ∈ regionVN 1 one_pos O ∧ a (vacuum (OneParticleSpace 1 one_pos)) = h} ∧
    (∀ a : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos,
      a ∈ regionVN 1 one_pos O → a (vacuum (OneParticleSpace 1 one_pos)) = 0 → a = 0) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
