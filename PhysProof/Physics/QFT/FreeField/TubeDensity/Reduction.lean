import PhysProof.Physics.QFT.FreeField.FreeScalarFiniteTubeCovarianceReduction
import PhysProof.Physics.QFT.FreeField.SegalSmearingStrongContinuity
import PhysProof.Physics.QFT.FreeField.FreeScalarLocalityDecay

/-! Reduction — Reduction of the open premise of the free-scalar tube refutation (`TubeVacuumApproximation` in `FreeScalarFiniteTubeCovarianceReduction`) to its exact one-particle core. -/

noncomputable section
open Set Filter
open scoped Topology

namespace PhysProof.TubeDensityReduction

open BoseFockSpace FreeScalarVacuumAlgebraNet FreeScalarNormControlledApproximation
open FreeScalarUniformCovarianceTransfer FreeScalarFiniteTubeGeometry
open FreeScalarFiniteTubeCovarianceReduction FreeScalarCompactLocalMode
open FreeScalarSeparatedCovarianceNonzero FreeScalarLorentzFrameClustering
open FreeScalarSubregionClustering FreeScalarLocalityBoundaryMatching
open FreeScalarMassiveJointSupport FreeScalarTubeBoundaryGluing

variable (m : ℝ) (hm : 0 < m)

def shellVectors (O : Set MinkowskiSpace) : Set (OneParticleSpace m hm) :=
  FreeScalarLocalAlgebras.localizedOneParticle m hm (WithLp.ofLp ⁻¹' O)

def OneParticleTubeDensity : Prop :=
  ∀ n : ℕ, shellVectors m hm separatedBox ⊆ closure (shellVectors m hm (tubeSequence n))

theorem mem_shellVectors {O : Set MinkowskiSpace} {f : SchwartzSpace4}
    (hf : Function.support f ⊆ WithLp.ofLp ⁻¹' O) :
    massShellRestriction m hm f ∈ shellVectors m hm O :=
  ⟨f, hf, rfl⟩

def shellSubmodule (O : Set MinkowskiSpace) : Submodule ℝ (OneParticleSpace m hm) where
  carrier := shellVectors m hm O
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    refine ⟨f + g, ?_, (massShellRestriction_add m hm f g).symm⟩
    intro x hx
    by_cases hfx : f x = 0
    · have hgx : g x ≠ 0 := by
        intro hgx
        apply hx
        simp [hfx, hgx]
      exact hg hgx
    · exact hf hfx
  zero_mem' := ⟨0, by simp, (massShellRestriction_zero m hm).symm⟩
  smul_mem' := by
    rintro c _ ⟨f, hf, rfl⟩
    refine ⟨c • f, ?_, ?_⟩
    · intro x hx
      apply hf
      intro hfx
      apply hx
      simp [hfx]
    · rw [massShellRestriction_smul]
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rfl

@[simp] theorem coe_shellSubmodule (O : Set MinkowskiSpace) :
    (shellSubmodule m hm O : Set (OneParticleSpace m hm)) = shellVectors m hm O := rfl

def weyl (v : OneParticleSpace m hm) (t : ℝ) : Op m hm := ((segalUnitaryGroup v).U t).toClm

def centeredWeyl (v : OneParticleSpace m hm) (t : ℝ) (c : ℂ) : Op m hm :=
  weyl m hm v t - c • 1

theorem weyl_norm_le (v : OneParticleSpace m hm) (t : ℝ) : ‖weyl m hm v t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Ψ => by
    rw [one_mul]
    exact (segalUnitaryGroup_norm v t Ψ).le

theorem one_op_norm_le : ‖(1 : Op m hm)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Ψ => by simp

theorem centeredWeyl_norm_le (v : OneParticleSpace m hm) (t : ℝ) (c : ℂ) :
    ‖centeredWeyl m hm v t c‖ ≤ 1 + ‖c‖ := by
  calc ‖centeredWeyl m hm v t c‖ ≤ ‖weyl m hm v t‖ + ‖c • (1 : Op m hm)‖ := norm_sub_le _ _
    _ ≤ 1 + ‖c‖ * ‖(1 : Op m hm)‖ := by
        gcongr
        · exact weyl_norm_le m hm v t
        · exact norm_smul_le _ _
    _ ≤ 1 + ‖c‖ := by
        have := one_op_norm_le m hm
        nlinarith [norm_nonneg c]

theorem centeredWeyl_mem {O : Set MinkowskiSpace} {v : OneParticleSpace m hm}
    (hv : v ∈ shellVectors m hm O) (t : ℝ) (c : ℂ) :
    centeredWeyl m hm v t c ∈ regionAlgebra m hm O := by
  obtain ⟨f, hf, rfl⟩ := hv
  apply Subalgebra.sub_mem (regionAlgebra m hm O).toSubalgebra
  · exact FreeScalarLocalAlgebras.generator_mem m hm _ f hf t
  · exact Subalgebra.smul_mem (regionAlgebra m hm O).toSubalgebra
      (Subalgebra.one_mem _) c

theorem tubeVacuumApproximation_of_mem_closure {w : OneParticleSpace m hm} (t : ℝ) (c : ℂ)
    (hw : ∀ n, w ∈ closure (shellVectors m hm (tubeSequence n))) :
    TubeVacuumApproximation m hm (centeredWeyl m hm w t c) (1 + ‖c‖) := by
  intro n ε hε
  have hcont := SegalSmearingStrongContinuity.continuous_smearing
    (h := OneParticleSpace m hm) t (vacuum (OneParticleSpace m hm))
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hcont w ε hε
  obtain ⟨v, hv, hdist⟩ := Metric.mem_closure_iff.mp (hw n) δ hδ
  refine ⟨⟨centeredWeyl m hm v t c, centeredWeyl_mem m hm hv t c⟩,
    centeredWeyl_norm_le m hm v t c, ?_⟩
  have hclose := hball v (by rwa [dist_comm])
  rw [dist_eq_norm] at hclose
  have he : centeredWeyl m hm v t c - centeredWeyl m hm w t c = weyl m hm v t - weyl m hm w t := by
    simp only [centeredWeyl]
    abel
  change ‖(centeredWeyl m hm v t c - centeredWeyl m hm w t c)
    (vacuum (OneParticleSpace m hm))‖ < ε
  rw [he]
  exact hclose

set_option allowUnsafeReducibility true in
attribute [local reducible] BoseFockSpace ScalarFockSpace

theorem conjugation_centeredWeyl (g : PoincareCover) (f : SchwartzSpace4) (t : ℝ) (c : ℂ) :
    conjugation m hm g (centeredWeyl m hm (massShellRestriction m hm f) t c) =
      centeredWeyl m hm (massShellRestriction m hm (poincareActTestFn g f)) t c := by
  have hU : conjugation m hm g (weyl m hm (massShellRestriction m hm f) t) =
      weyl m hm (massShellRestriction m hm (poincareActTestFn g f)) t := by
    have h := secondQuantizationEquiv_conj_segalUnitaryGroup
      (FreeScalarLocalAlgebras.poincareOneParticleEquiv m hm g)
      (massShellRestriction m hm f) t
    rw [FreeScalarLocalAlgebras.poincareOneParticleEquiv_apply,
      FockAntiunitary.poincareOneParticle_restriction] at h
    exact h
  simp only [centeredWeyl, map_sub, map_smul, map_one, hU]

theorem translated_test_mem {x : MinkowskiSpace} (hx : x ∈ separatedNeighborhood)
    (q : PauliJordan.Position) :
    massShellRestriction m hm (poincareActTestFn (translationElement x) (test q)) ∈
      shellVectors m hm separatedBox := by
  apply mem_shellVectors
  rw [FreeScalarLocalAlgebras.support_poincareActTestFn]
  have hsub : FreeScalarLocalAlgebras.poincareRegion (translationElement x)
      (Function.support (test q)) ⊆
      FreeScalarLocalAlgebras.poincareRegion (translationElement x) (WithLp.ofLp ⁻¹' box) :=
    Set.image_mono (test_support q)
  refine hsub.trans ?_
  rw [poincareRegion_preimage]
  exact Set.preimage_mono (shifted_box_subset hx)

theorem explicit_witness :
    ∃ (t : ℝ) (c : ℂ) (x : MinkowskiSpace),
      x ∈ separatedNeighborhood ∧ ‖c‖ ≤ 1 ∧
      ∃ (A : regionAlgebra m hm box) (D : regionAlgebra m hm separatedBox),
        (A : Op m hm) = star (centeredWeyl m hm
          (massShellRestriction m hm (test (massShellEmbed m hm 0))) t c) ∧
        (D : Op m hm) = centeredWeyl m hm
          (massShellRestriction m hm
            (poincareActTestFn (translationElement x) (test (massShellEmbed m hm 0)))) t c ∧
        vacuumCovariance m hm A D ≠ 0 := by
  let f := test (massShellEmbed m hm 0)
  let v := massShellRestriction m hm f
  let Ω := vacuum (OneParticleSpace m hm)
  obtain ⟨t, _, _, ht⟩ := segalUnitaryGroup_offDiagonal_control v (massShell_test_ne_zero m hm)
  let U : regionAlgebra m hm box := ⟨weyl m hm v t,
    FreeScalarLocalAlgebras.generator_mem m hm _ f (test_support _) t⟩
  let c := vacuumState m hm (embed m hm box U)
  let C : regionAlgebra m hm box := U - c • 1
  have hemb : embed m hm box C = embed m hm box U - c • 1 := by
    apply Subtype.ext; rfl
  have hC : vacuumState m hm (embed m hm box C) = 0 := by
    rw [hemb, map_sub, (vacuumState m hm).map_smul, vacuumState_one,
      smul_eq_mul, mul_one, sub_self]
  have h0 : inner ℂ (segalField v Ω) Ω = 0 := segalField_vacuum_inner_zero v
  have hoff : inner ℂ (segalField v Ω)
      ((C : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) Ω) ≠ 0 := by
    have he : (C : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) Ω =
        ((segalUnitaryGroup v).U t).toClm Ω - c • Ω := rfl
    rw [he, inner_sub_right, inner_smul_right, h0, mul_zero, sub_zero]
    exact ht
  have hne : (C : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) Ω ≠ 0 := by
    intro h
    exact hoff (by rw [h]; exact inner_zero_right _)
  have hp : 0 < (vacuumState m hm (star (embed m hm box C) * embed m hm box C)).re := by
    rw [vacuumState_star_mul, Complex.ofReal_re, embed_coe]
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  obtain ⟨x, hx, hcov⟩ := centered_nonzero_on_open m hm box_bounded C hC hp Metric.isOpen_ball
    separatedNeighborhood_nonempty separatedNeighborhood_subset_interior
  let g := translationElement x
  let D : regionAlgebra m hm separatedBox :=
    inclusion m hm (shifted_box_subset hx) (transform m hm g box C)
  have hD : embed m hm separatedBox D = action m hm g (embed m hm box C) := by
    dsimp only [D]
    rw [embed_inclusion, embed_transform]
  have hCval : (C : Op m hm) = centeredWeyl m hm v t c := rfl
  have hc1 : ‖c‖ ≤ 1 := by
    have hval : c = inner ℂ Ω (weyl m hm v t Ω) := rfl
    have hnU : ‖weyl m hm v t Ω‖ = ‖Ω‖ := segalUnitaryGroup_norm v t Ω
    have hnΩ : ‖Ω‖ = 1 := vacuum_norm _
    rw [hval]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hnU, hnΩ]
    norm_num
  refine ⟨t, c, x, hx, hc1, star C, D, ?_, ?_, ?_⟩
  · rfl
  · change conjugation m hm g (C : Op m hm) = _
    rw [hCval]
    exact conjugation_centeredWeyl m hm g f t c
  · have hi := vacuumState_invariant m hm g (embed m hm box C)
    intro hz
    apply hcov
    rw [vacuumCovariance_eq_public, hD, hi] at hz
    exact hz

def WitnessTubeDensity : Prop :=
  ∀ x ∈ separatedNeighborhood, ∀ n : ℕ,
    massShellRestriction m hm
        (poincareActTestFn (translationElement x) (test (massShellEmbed m hm 0))) ∈
      closure (shellVectors m hm (tubeSequence n))

theorem witnessTubeDensity_of_density (hd : OneParticleTubeDensity m hm) :
    WitnessTubeDensity m hm :=
  fun _ hx n => hd n (translated_test_mem m hm hx _)

theorem tubeApproximation_of_witnessDensity (hd : WitnessTubeDensity m hm) :
    ∃ (A : regionAlgebra m hm box) (D : regionAlgebra m hm separatedBox),
      vacuumCovariance m hm A D ≠ 0 ∧ TubeVacuumApproximation m hm D 2 := by
  obtain ⟨t, c, x, hx, hc, A, D, _, hD, hne⟩ := explicit_witness m hm
  refine ⟨A, D, hne, ?_⟩
  have happ := tubeVacuumApproximation_of_mem_closure m hm t c (hd x hx)
  rw [hD]
  intro n ε hε
  obtain ⟨Dn, hn, herr⟩ := happ n ε hε
  exact ⟨Dn, hn.trans (by linarith), herr⟩

theorem bounded_estimate_of_hasMassGap {Δ : ℝ} (h : (theory m hm).hasMassGap Δ) :
    ∃ C : ℝ, 0 < C ∧ BoundedCovarianceEstimate m hm Δ C := by
  obtain ⟨_, C, hC, hb⟩ := h
  refine ⟨C, hC, fun O V _ _ A B hl d hd hs => ?_⟩
  exact hb O V A B hl d hd hs

theorem not_hasMassGap_of_witnessTubeDensity (hd : WitnessTubeDensity m hm) (Δ : ℝ) :
    ¬ (theory m hm).hasMassGap Δ := by
  intro hgap
  obtain ⟨A, D, hne, happ⟩ := tubeApproximation_of_witnessDensity m hm hd
  obtain ⟨C, hC, hb⟩ := bounded_estimate_of_hasMassGap m hm hgap
  exact no_bounded_estimate_of_tube_approximation m hm A D hne 2 (by norm_num) happ
    Δ C hgap.1 hC.le hb

theorem not_hasMassGap_of_oneParticleTubeDensity (hd : OneParticleTubeDensity m hm) :
    ∀ Δ : ℝ, ¬ (theory m hm).hasMassGap Δ :=
  not_hasMassGap_of_witnessTubeDensity m hm (witnessTubeDensity_of_density m hm hd)

theorem exists_symplectic_separator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : Submodule ℝ H) (hK : IsClosed (K : Set H)) {f : H} (hf : f ∉ K) :
    ∃ v : H, (∀ k ∈ K, (inner ℂ v k).im = 0) ∧ (inner ℂ v f).im ≠ 0 := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  have : CompleteSpace K := hK.completeSpace_coe
  let w : H := f - K.starProjection f
  have hwperp : w ∈ Kᗮ := K.sub_starProjection_mem_orthogonal f
  have hre (x y : H) : @inner ℝ H _ x y = (inner ℂ x y).re := rfl
  have hperp : ∀ k ∈ K, (inner ℂ w k).re = 0 := by
    intro k hk
    have := (K.mem_orthogonal' w).mp hwperp k hk
    rwa [hre] at this
  have hw0 : w ≠ 0 := by
    intro h0
    apply hf
    have : f = K.starProjection f := sub_eq_zero.mp h0
    rw [this]
    exact K.starProjection_apply_mem f
  have hf_decomp : (inner ℂ w f).re = ‖w‖ ^ 2 := by
    have hsplit : f = w + K.starProjection f := by simp [w]
    have h1 := hperp _ (K.starProjection_apply_mem f)
    calc (inner ℂ w f).re = (inner ℂ w (w + K.starProjection f)).re := by rw [← hsplit]
      _ = (inner ℂ w w).re + (inner ℂ w (K.starProjection f)).re := by
          rw [inner_add_right, Complex.add_re]
      _ = ‖w‖ ^ 2 := by
          rw [h1, add_zero, inner_self_eq_norm_sq_to_K]
          norm_cast
  refine ⟨Complex.I • w, fun k hk => ?_, ?_⟩
  · rw [inner_smul_left]
    simp [hperp k hk]
  · rw [inner_smul_left]
    simp [hf_decomp]
    exact hw0

def SymplecticTubeUniqueness : Prop :=
  ∀ n : ℕ, ∀ v : OneParticleSpace m hm,
    (∀ h ∈ shellVectors m hm (tubeSequence n), (inner ℂ v h).im = 0) →
    ∀ f ∈ shellVectors m hm separatedBox, (inner ℂ v f).im = 0

theorem oneParticleTubeDensity_iff_symplecticTubeUniqueness :
    OneParticleTubeDensity m hm ↔ SymplecticTubeUniqueness m hm := by
  constructor
  · intro hd n v hv f hf
    have hc : Continuous fun w : OneParticleSpace m hm => (inner ℂ v w).im :=
      Complex.continuous_im.comp (continuous_const.inner continuous_id)
    have hclosed : IsClosed {w : OneParticleSpace m hm | (inner ℂ v w).im = 0} :=
      isClosed_eq hc continuous_const
    exact closure_minimal (fun h hh => hv h hh) hclosed (hd n hf)
  · intro hu n f hf
    by_contra hnot
    let K := (shellSubmodule m hm (tubeSequence n)).topologicalClosure
    have hKc : IsClosed (K : Set (OneParticleSpace m hm)) :=
      (shellSubmodule m hm (tubeSequence n)).isClosed_topologicalClosure
    obtain ⟨v, hv, hvf⟩ := exists_symplectic_separator K hKc (f := f) hnot
    exact hvf (hu n v (fun h hh => hv h (subset_closure hh)) f hf)

theorem symplectic_zero_of_spacelike {O V : Set MinkowskiSpace} (hVO : V ⊆ causalComplement O)
    {v w : OneParticleSpace m hm} (hv : v ∈ shellVectors m hm V)
    (hw : w ∈ closure (shellVectors m hm O)) : (inner ℂ v w).im = 0 := by
  have hc : Continuous fun u : OneParticleSpace m hm => (inner ℂ v u).im :=
    Complex.continuous_im.comp (continuous_const.inner continuous_id)
  have hclosed : IsClosed {u : OneParticleSpace m hm | (inner ℂ v u).im = 0} :=
    isClosed_eq hc continuous_const
  refine closure_minimal ?_ hclosed hw
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨f, hf, rfl⟩ := hv
  apply PauliJordan.im_massShell_inner_eq_zero_of_spacelike
  intro x y hx hy
  have hxV : WithLp.ofLp x ∈ V := hf hx
  have hyO : WithLp.ofLp y ∈ O := hg hy
  exact hVO hxV _ hyO

theorem not_mem_closure_of_symplectic_ne {O W : Set MinkowskiSpace}
    (hW : W ⊆ causalComplement O) {g f : OneParticleSpace m hm}
    (hg : g ∈ shellVectors m hm W) (hne : (inner ℂ g f).im ≠ 0) :
    f ∉ closure (shellVectors m hm O) := fun hf =>
  hne (symplectic_zero_of_spacelike m hm hW hg hf)

theorem density_necessary_condition (n : ℕ) {g f : OneParticleSpace m hm}
    (hg : g ∈ shellVectors m hm (causalComplement (tubeSequence n)))
    (hf : f ∈ shellVectors m hm separatedBox) : (inner ℂ g f).im = 0 := by
  have hn : (8 : ℝ) ≤ (n : ℝ) + 8 := by
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  exact symplectic_zero_of_spacelike m hm
    (causalComplement_tube_subset_causalComplement_separatedBox hn) hg (subset_closure hf)

theorem not_hasMassGap_of_symplecticTubeUniqueness (hu : SymplecticTubeUniqueness m hm) :
    ∀ Δ : ℝ, ¬ (theory m hm).hasMassGap Δ :=
  not_hasMassGap_of_oneParticleTubeDensity m hm
    ((oneParticleTubeDensity_iff_symplecticTubeUniqueness m hm).mpr hu)

example {T : ℝ} (hT : 8 ≤ T) {a : MinkowskiSpace} (ha : a ∈ separatedBox) :
    |a 0| + ‖spatialPart (a - tubeCenter T)‖ < T - 1 := diamond_margin hT ha

theorem tube_collar {T : ℝ} (hT : 8 ≤ T) {t : ℝ} (ht : |t| < 55 / 4) :
    poincareActOnRegion (timeElement t) (tube T) ⊆ causalComplement box := by
  rw [timeElement, translation_region]
  rintro _ ⟨q, hq, rfl⟩ a ha
  have ha0 := abs_lt.mp (ha 0)
  have ha1 := abs_lt.mp (ha 1)
  have hq0 := abs_lt.mp hq.1
  have hq1 := abs_lt.mp hq.2.1
  have ht' := abs_lt.mp ht
  let z : MinkowskiSpace := (q + (Pi.single 0 t : MinkowskiSpace)) - a
  have hz0 : z 0 = q 0 + t - a 0 := by simp [z]
  have hz1 : z 1 = q 1 - a 1 := by simp [z]
  have hb0 : (z 0) ^ 2 < (T + 59 / 4) ^ 2 := by
    rw [hz0]
    nlinarith
  have hb1 : (T + 59 / 4) ^ 2 < (z 1) ^ 2 := by
    rw [hz1]
    nlinarith
  change 0 < lorentzInner z z
  rw [lorentz_square]
  nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]

theorem tube_collar_stops_at_17 {T : ℝ} (hT : 8 ≤ T) :
    ¬ poincareActOnRegion (timeElement 17) (tube T) ⊆ causalComplement box := by
  intro h
  rw [timeElement, translation_region] at h
  have hq : (![T - 1, T + 16, 0, 0] : MinkowskiSpace) ∈ tube T :=
    vertical_segment_mem ⟨by linarith, le_refl _⟩
  have hmem : (![T - 1, T + 16, 0, 0] : MinkowskiSpace) + Pi.single 0 17 ∈
      (fun x => x + (Pi.single 0 17 : MinkowskiSpace)) '' tube T := ⟨_, hq, rfl⟩
  let z : MinkowskiSpace := ((![T - 1, T + 16, 0, 0] : MinkowskiSpace) +
    (Pi.single 0 17 : MinkowskiSpace)) - 0
  have e0 : (Pi.single 0 17 : MinkowskiSpace) 0 = 17 := Pi.single_eq_same _ _
  have e1 : (Pi.single 0 17 : MinkowskiSpace) 1 = 0 := Pi.single_eq_of_ne (by decide) _
  have e2 : (Pi.single 0 17 : MinkowskiSpace) 2 = 0 := Pi.single_eq_of_ne (by decide) _
  have e3 : (Pi.single 0 17 : MinkowskiSpace) 3 = 0 := Pi.single_eq_of_ne (by decide) _
  have h0 : z 0 = T + 16 := by
    have hv : z 0 = (T - 1) + (Pi.single 0 17 : MinkowskiSpace) 0 - 0 := rfl
    rw [hv, e0]
    ring
  have h1 : z 1 = T + 16 := by
    have hv : z 1 = (T + 16) + (Pi.single 0 17 : MinkowskiSpace) 1 - 0 := rfl
    rw [hv, e1]
    ring
  have h2 : z 2 = 0 := by
    have hv : z 2 = 0 + (Pi.single 0 17 : MinkowskiSpace) 2 - 0 := rfl
    rw [hv, e2]
    ring
  have h3 : z 3 = 0 := by
    have hv : z 3 = 0 + (Pi.single 0 17 : MinkowskiSpace) 3 - 0 := rfl
    rw [hv, e3]
    ring
  have hz : 0 < lorentzInner z z := h hmem 0 zero_mem_box
  rw [lorentz_square, h0, h1, h2, h3] at hz
  have he : -(T + 16) ^ 2 + (T + 16) ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 0 := by ring
  linarith

theorem uniform_collar_bound (n : ℕ) (A : regionAlgebra m hm box)
    (B : regionAlgebra m hm (tubeSequence n)) :
    ‖vacuumCovariance m hm A B‖ ≤
      ‖(A : Op m hm)‖ * ‖(B : Op m hm)‖ * Real.exp (-(2 * Real.pi * m) * (55 / 4)) := by
  have hn : (8 : ℝ) ≤ (n : ℝ) + 8 := by
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  exact FreeScalarLocalityDecay.vacuum_covariance_le_norms m hm box (tubeSequence n)
    (by norm_num) (fun t ht => tube_collar hn ht) A B

end PhysProof.TubeDensityReduction
