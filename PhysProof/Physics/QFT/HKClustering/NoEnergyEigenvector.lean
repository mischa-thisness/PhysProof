import PhysProof.Physics.QFT.HKClustering.WightmanConverse
import PhysProof.Physics.QFT.Axioms.SchwartzMassiveControl
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Batteries.Tactic.OpenPrivate

/-! No Energy Eigenvector — A Wightman theory has no eigenvector of the Hamiltonian with nonzero eigenvalue, so mass-gap reconstruction from two-point data without Euclidean invariance is false. -/

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped Topology

namespace PhysProof
open private sl2cToLorentzMatrix_mulVec from PhysProof.Physics.QFT.Axioms.PoincareGroup

namespace WightmanTie
open FreeScalarLocalityBoundaryMatching

theorem exists_three_close {X : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
    (F : ℝ → X) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b c : ℝ, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ dist (F a) (F b) < ε ∧ dist (F a) (F c) < ε := by
  have hX : Nonempty X := ⟨F 0⟩
  have hd : ∀ s : ℝ, ∃ n : ℕ, dist (F s) (TopologicalSpace.denseSeq X n) < ε / 2 := fun s =>
    (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt (F s) (half_pos hε)
  choose N hN using hd
  obtain ⟨n, hn⟩ := Cardinal.exists_infinite_fiber' N (by
    rw [Cardinal.mk_nat, Cardinal.mk_real]
    exact Cardinal.aleph0_lt_continuum)
  let e : ℕ ↪ N ⁻¹' {n} := Infinite.natEmbedding _
  have hclose : ∀ i j : ℕ, dist (F (e i)) (F (e j)) < ε := by
    intro i j
    have h1 := hN (e i)
    have h2 := hN (e j)
    rw [show N (e i) = n from (e i).property] at h1
    rw [show N (e j) = n from (e j).property] at h2
    calc dist (F (e i)) (F (e j))
        ≤ dist (F (e i)) (TopologicalSpace.denseSeq X n) +
            dist (F (e j)) (TopologicalSpace.denseSeq X n) := dist_triangle_right _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  have hne : ∀ i j : ℕ, i ≠ j → (e i : ℝ) ≠ (e j : ℝ) := fun i j hij h =>
    hij (e.injective (Subtype.ext h))
  exact ⟨e 0, e 1, e 2, hne 0 1 (by decide), hne 1 2 (by decide), hne 2 0 (by decide),
    hclose 0 1, hclose 0 2⟩

theorem norm_le_of_phases {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {A₁ A₂ A₃ : H →L[ℂ] H} (hA₁ : ∀ x, ‖A₁ x‖ = ‖x‖) (hA₂ : ∀ x, ‖A₂ x‖ = ‖x‖)
    (hA₃ : ∀ x, ‖A₃ x‖ = ‖x‖) {z₁ z₂ z₃ : ℂ} (hz₂ : ‖z₂‖ = 1) (hz₃ : ‖z₃‖ = 1)
    (hz : z₁ * z₂ * z₃ = -1) {ψ₁ ψ₂ ψ₃ : H} (h₁ : A₁ ψ₁ = z₁ • ψ₁) (h₂ : A₂ ψ₂ = z₂ • ψ₂)
    (h₃ : A₃ ψ₃ = z₃ • ψ₃) (hone : A₁ (A₂ (A₃ ψ₁)) = ψ₁) :
    ‖ψ₁‖ ≤ ‖ψ₁ - ψ₂‖ + ‖ψ₁ - ψ₃‖ := by
  have hr : ∀ (A : H →L[ℂ] H) (z : ℂ) (φ : H), (∀ x, ‖A x‖ = ‖x‖) → ‖z‖ = 1 → A φ = z • φ →
      ‖A ψ₁ - z • ψ₁‖ ≤ 2 * ‖ψ₁ - φ‖ := by
    intro A z φ hA hz' hφ
    have he : A ψ₁ - z • ψ₁ = A (ψ₁ - φ) - z • (ψ₁ - φ) := by
      rw [map_sub, smul_sub, hφ]
      abel
    calc ‖A ψ₁ - z • ψ₁‖ = ‖A (ψ₁ - φ) - z • (ψ₁ - φ)‖ := by rw [he]
      _ ≤ ‖A (ψ₁ - φ)‖ + ‖z • (ψ₁ - φ)‖ := norm_sub_le _ _
      _ = 2 * ‖ψ₁ - φ‖ := by
          rw [hA, norm_smul, hz']
          ring
  have hw : (2 : ℂ) • ψ₁ =
      z₃ • A₁ (A₂ ψ₁ - z₂ • ψ₁) + A₁ (A₂ (A₃ ψ₁ - z₃ • ψ₁)) := by
    have he : z₃ • A₁ (A₂ ψ₁ - z₂ • ψ₁) + A₁ (A₂ (A₃ ψ₁ - z₃ • ψ₁)) =
        A₁ (A₂ (A₃ ψ₁)) - (z₁ * z₂ * z₃) • ψ₁ := by
      simp only [map_sub, map_smul, smul_sub, h₁]
      module
    rw [he, hone, hz]
    module
  have hn : 2 * ‖ψ₁‖ ≤ 2 * ‖ψ₁ - ψ₂‖ + 2 * ‖ψ₁ - ψ₃‖ := by
    calc 2 * ‖ψ₁‖ = ‖(2 : ℂ) • ψ₁‖ := by
          rw [norm_smul]
          norm_num
      _ = ‖z₃ • A₁ (A₂ ψ₁ - z₂ • ψ₁) + A₁ (A₂ (A₃ ψ₁ - z₃ • ψ₁))‖ := by rw [hw]
      _ ≤ ‖z₃ • A₁ (A₂ ψ₁ - z₂ • ψ₁)‖ + ‖A₁ (A₂ (A₃ ψ₁ - z₃ • ψ₁))‖ := norm_add_le _ _
      _ = ‖A₂ ψ₁ - z₂ • ψ₁‖ + ‖A₃ ψ₁ - z₃ • ψ₁‖ := by
          rw [norm_smul, hz₃, one_mul, hA₁, hA₁, hA₂]
      _ ≤ 2 * ‖ψ₁ - ψ₂‖ + 2 * ‖ψ₁ - ψ₃‖ :=
          add_le_add (hr A₂ z₂ ψ₂ hA₂ hz₂ h₂) (hr A₃ z₃ ψ₃ hA₃ hz₃ h₃)
  linarith

def diagonalBoost (a b : ℝ) (h : a * b = 1) : SL2C :=
  ⟨!![(a : ℂ), 0; 0, (b : ℂ)], by
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero, ← Complex.ofReal_mul, h, Complex.ofReal_one]⟩

def boostVelocity (a b : ℝ) : MinkowskiSpace :=
  ![(a ^ 2 + b ^ 2) / 2, 0, 0, (a ^ 2 - b ^ 2) / 2]

theorem diagonalBoost_mulVec_time {a b : ℝ} (h : a * b = 1) (t : ℝ) :
    (sl2c_to_lorentz (diagonalBoost a b h)).val *ᵥ (Pi.single 0 t : MinkowskiSpace) =
      t • boostVelocity a b := by
  change sl2cToLorentzMatrix (diagonalBoost a b h) *ᵥ _ = _
  rw [sl2cToLorentzMatrix_mulVec]
  funext i
  fin_cases i <;>
    simp [fromHermitian2, sl2cAct, toHermitian2, boostVelocity, diagonalBoost, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.conjTranspose] <;>
    ring

theorem exists_boostVelocity_relation {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (h₁ : a₁ * b₁ = 1)
    (h₂ : a₂ * b₂ = 1) (h₃ : a₃ * b₃ = 1) (h₁₂ : a₁ ^ 2 ≠ a₂ ^ 2) (h₂₃ : a₂ ^ 2 ≠ a₃ ^ 2)
    (h₃₁ : a₃ ^ 2 ≠ a₁ ^ 2) :
    ∃ c₁ c₂ c₃ : ℝ, c₁ • boostVelocity a₁ b₁ + c₂ • boostVelocity a₂ b₂ +
      c₃ • boostVelocity a₃ b₃ = 0 ∧ c₁ + c₂ + c₃ ≠ 0 := by
  have e₁ : a₁ ^ 2 * b₁ ^ 2 = 1 := by rw [← mul_pow, h₁, one_pow]
  have e₂ : a₂ ^ 2 * b₂ ^ 2 = 1 := by rw [← mul_pow, h₂, one_pow]
  have e₃ : a₃ ^ 2 * b₃ ^ 2 = 1 := by rw [← mul_pow, h₃, one_pow]
  refine ⟨a₁ ^ 2 * ((a₂ ^ 2) ^ 2 - (a₃ ^ 2) ^ 2), a₂ ^ 2 * ((a₃ ^ 2) ^ 2 - (a₁ ^ 2) ^ 2),
    a₃ ^ 2 * ((a₁ ^ 2) ^ 2 - (a₂ ^ 2) ^ 2), ?_, ?_⟩
  · funext i
    fin_cases i
    · change a₁ ^ 2 * ((a₂ ^ 2) ^ 2 - (a₃ ^ 2) ^ 2) * ((a₁ ^ 2 + b₁ ^ 2) / 2) +
        a₂ ^ 2 * ((a₃ ^ 2) ^ 2 - (a₁ ^ 2) ^ 2) * ((a₂ ^ 2 + b₂ ^ 2) / 2) +
        a₃ ^ 2 * ((a₁ ^ 2) ^ 2 - (a₂ ^ 2) ^ 2) * ((a₃ ^ 2 + b₃ ^ 2) / 2) = 0
      linear_combination ((a₂ ^ 2) ^ 2 - (a₃ ^ 2) ^ 2) / 2 * e₁ +
        ((a₃ ^ 2) ^ 2 - (a₁ ^ 2) ^ 2) / 2 * e₂ + ((a₁ ^ 2) ^ 2 - (a₂ ^ 2) ^ 2) / 2 * e₃
    · change a₁ ^ 2 * ((a₂ ^ 2) ^ 2 - (a₃ ^ 2) ^ 2) * 0 +
        a₂ ^ 2 * ((a₃ ^ 2) ^ 2 - (a₁ ^ 2) ^ 2) * 0 +
        a₃ ^ 2 * ((a₁ ^ 2) ^ 2 - (a₂ ^ 2) ^ 2) * 0 = (0 : ℝ)
      ring
    · change a₁ ^ 2 * ((a₂ ^ 2) ^ 2 - (a₃ ^ 2) ^ 2) * 0 +
        a₂ ^ 2 * ((a₃ ^ 2) ^ 2 - (a₁ ^ 2) ^ 2) * 0 +
        a₃ ^ 2 * ((a₁ ^ 2) ^ 2 - (a₂ ^ 2) ^ 2) * 0 = (0 : ℝ)
      ring
    · change a₁ ^ 2 * ((a₂ ^ 2) ^ 2 - (a₃ ^ 2) ^ 2) * ((a₁ ^ 2 - b₁ ^ 2) / 2) +
        a₂ ^ 2 * ((a₃ ^ 2) ^ 2 - (a₁ ^ 2) ^ 2) * ((a₂ ^ 2 - b₂ ^ 2) / 2) +
        a₃ ^ 2 * ((a₁ ^ 2) ^ 2 - (a₂ ^ 2) ^ 2) * ((a₃ ^ 2 - b₃ ^ 2) / 2) = 0
      linear_combination -((a₂ ^ 2) ^ 2 - (a₃ ^ 2) ^ 2) / 2 * e₁ -
        ((a₃ ^ 2) ^ 2 - (a₁ ^ 2) ^ 2) / 2 * e₂ - ((a₁ ^ 2) ^ 2 - (a₂ ^ 2) ^ 2) / 2 * e₃
  · have hprod : a₁ ^ 2 * ((a₂ ^ 2) ^ 2 - (a₃ ^ 2) ^ 2) + a₂ ^ 2 * ((a₃ ^ 2) ^ 2 - (a₁ ^ 2) ^ 2) +
        a₃ ^ 2 * ((a₁ ^ 2) ^ 2 - (a₂ ^ 2) ^ 2) =
        (a₁ ^ 2 - a₂ ^ 2) * (a₂ ^ 2 - a₃ ^ 2) * (a₃ ^ 2 - a₁ ^ 2) := by ring
    rw [hprod]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h₁₂) (sub_ne_zero.mpr h₂₃))
      (sub_ne_zero.mpr h₃₁)

theorem tr_mul_lo_diagonalBoost {a b : ℝ} (h : a * b = 1) (t : ℝ) :
    tr (t • boostVelocity a b) * lo (diagonalBoost a b h) =
      lo (diagonalBoost a b h) * timeElement t := by
  apply Prod.ext
  · change t • boostVelocity a b + lorentzAction (sl2c_to_lorentz (1 : SL2C)) 0 =
      0 + lorentzAction (sl2c_to_lorentz (diagonalBoost a b h)) (Pi.single 0 t)
    simp only [lorentzAction, Matrix.mulVec_zero, add_zero, zero_add]
    exact (diagonalBoost_mulVec_time h t).symm
  · change (1 : SL2C) * diagonalBoost a b h = diagonalBoost a b h * 1
    rw [one_mul, mul_one]

variable {FI : Type*} [Fintype FI] [DecidableEq FI]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem rep_boosted_eigenvector (qft : WightmanTheory FI H) {E : ℝ} {ψ : H}
    (hψ : ∀ t : ℝ, qft.poincareRep (timeElement t) ψ = expFun t E • ψ) {a b : ℝ}
    (h : a * b = 1) (t : ℝ) :
    qft.poincareRep (tr (t • boostVelocity a b)) (qft.poincareRep (lo (diagonalBoost a b h)) ψ) =
      expFun t E • qft.poincareRep (lo (diagonalBoost a b h)) ψ := by
  rw [← rep_mul_apply, tr_mul_lo_diagonalBoost, rep_mul_apply, hψ t, map_smul]

theorem eq_zero_of_energy_eigenvector (qft : WightmanTheory FI H) {E : ℝ} (hE : E ≠ 0) {ψ : H}
    (hψ : ∀ t : ℝ, qft.poincareRep (timeElement t) ψ = expFun t E • ψ) : ψ = 0 := by
  by_contra hne
  have hsep : TopologicalSpace.SeparableSpace H := qft.separable
  have hab : ∀ s : ℝ, Real.exp s * Real.exp (-s) = 1 := fun s => by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  let F : ℝ → H := fun s =>
    qft.poincareRep (lo (diagonalBoost (Real.exp s) (Real.exp (-s)) (hab s))) ψ
  obtain ⟨s₁, s₂, s₃, h₁₂, h₂₃, h₃₁, hd₂, hd₃⟩ :=
    exists_three_close F (half_pos (norm_pos_iff.mpr hne))
  have hsq : ∀ {s r : ℝ}, s ≠ r → Real.exp s ^ 2 ≠ Real.exp r ^ 2 := fun hsr h =>
    hsr (Real.exp_injective
      ((pow_left_inj₀ (Real.exp_pos _).le (Real.exp_pos _).le two_ne_zero).mp h))
  obtain ⟨c₁, c₂, c₃, hrel, hsum⟩ := exists_boostVelocity_relation (hab s₁) (hab s₂) (hab s₃)
    (hsq h₁₂) (hsq h₂₃) (hsq h₃₁)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t * ((c₁ + c₂ + c₃) * E) = Real.pi :=
    ⟨Real.pi / ((c₁ + c₂ + c₃) * E), div_mul_cancel₀ _ (mul_ne_zero hsum hE)⟩
  have hone : ∀ x : H,
      qft.poincareRep (tr ((t * c₁) • boostVelocity (Real.exp s₁) (Real.exp (-s₁))))
        (qft.poincareRep (tr ((t * c₂) • boostVelocity (Real.exp s₂) (Real.exp (-s₂))))
          (qft.poincareRep (tr ((t * c₃) • boostVelocity (Real.exp s₃) (Real.exp (-s₃)))) x)) =
        x := by
    intro x
    rw [← rep_mul_apply, ← rep_mul_apply, tr_mul_tr, tr_mul_tr, mul_smul, mul_smul, mul_smul,
      ← smul_add, ← smul_add, hrel, smul_zero, show tr 0 = 1 from rfl, qft.poincareRep_one]
    rfl
  have hphase : expFun (t * c₁) E * expFun (t * c₂) E * expFun (t * c₃) E = -1 := by
    have h : Complex.I * ((t * c₁ : ℝ) : ℂ) * (E : ℂ) + Complex.I * ((t * c₂ : ℝ) : ℂ) * (E : ℂ) +
        Complex.I * ((t * c₃ : ℝ) : ℂ) * (E : ℂ) = Real.pi * Complex.I := by
      rw [← ht]
      push_cast
      ring
    change Complex.exp (Complex.I * ((t * c₁ : ℝ) : ℂ) * (E : ℂ)) *
      Complex.exp (Complex.I * ((t * c₂ : ℝ) : ℂ) * (E : ℂ)) *
        Complex.exp (Complex.I * ((t * c₃ : ℝ) : ℂ) * (E : ℂ)) = -1
    rw [← Complex.exp_add, ← Complex.exp_add, h, Complex.exp_pi_mul_I]
  have hle : ‖F s₁‖ ≤ ‖F s₁ - F s₂‖ + ‖F s₁ - F s₃‖ :=
    norm_le_of_phases (rep_norm qft _) (rep_norm qft _) (rep_norm qft _)
      (BorelPVM.expFun_norm _ _) (BorelPVM.expFun_norm _ _) hphase
      (rep_boosted_eigenvector qft hψ (hab s₁) (t * c₁))
      (rep_boosted_eigenvector qft hψ (hab s₂) (t * c₂))
      (rep_boosted_eigenvector qft hψ (hab s₃) (t * c₃)) (hone _)
  have hF : ‖F s₁‖ = ‖ψ‖ := rep_norm qft _ ψ
  rw [dist_eq_norm] at hd₂ hd₃
  linarith

theorem eq_zero_of_hamiltonian_eigenvector (qft : WightmanTheory FI H) {E : ℝ} (hE : E ≠ 0)
    {x : (qft.energyMomentumOp 0).domain}
    (hx : (qft.energyMomentumOp 0).toFun x = (E : ℂ) • (x : H)) : (x : H) = 0 := by
  obtain ⟨G, hG, hGP, hPG⟩ := qft.translations_generated 0
  have hgen : G.generator = qft.energyMomentumOp 0 :=
    UnboundedOperator.ext (Set.Subset.antisymm hPG hGP)
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun r : ℝ => expFun (-r) E • (G.U r).toClm (x : H)) 0 s := by
    intro s
    have h1 : HasDerivAt (fun r : ℝ => expFun (-r) E)
        (expFun (-s) E * (Complex.I * ((-1 : ℝ) : ℂ) * (E : ℂ))) s :=
      (((hasDerivAt_neg' s).ofReal_comp.const_mul Complex.I).mul_const (E : ℂ)).cexp
    refine (h1.smul (G.hasDerivAt_orbit_of_generator_eq _ hgen x s)).congr_deriv ?_
    rw [hx, map_smul]
    push_cast
    module
  refine eq_zero_of_energy_eigenvector qft hE fun t => ?_
  have h0 : expFun (-t) E • (G.U t).toClm (x : H) = (x : H) := by
    have h := is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
      (fun s => (hderiv s).deriv) t 0
    simpa only [neg_zero, expFun_zero, one_smul, G.map_zero, UnitaryOp.one,
      ContinuousLinearMap.id_apply] using h
  calc qft.poincareRep (timeElement t) (x : H) = (G.U t).toClm (x : H) :=
        congrArg (fun A : H →L[ℂ] H => A (x : H)) (hG t).symm
    _ = expFun t E • expFun (-t) E • (G.U t).toClm (x : H) := by
        rw [smul_smul, BorelPVM.expFun_mul_apply, neg_add_cancel, expFun_zero, one_smul]
    _ = expFun t E • (x : H) := by rw [h0]

theorem expOp_apply_of_ae_eq (E : BorelPVM H) {ψ : H} {c : ℝ}
    (h : ∀ᵐ lam ∂(E.scalarPVMMeasureB ψ), lam = c) (t : ℝ) :
    E.expOp t ψ = expFun t c • ψ := by
  have hb : ∀ s, ‖expFun t s - expFun t c‖ ≤ 2 := fun s => by
    calc ‖expFun t s - expFun t c‖ ≤ ‖expFun t s‖ + ‖expFun t c‖ := norm_sub_le _ _
      _ = 2 := by
          rw [BorelPVM.expFun_norm, BorelPVM.expFun_norm]
          norm_num
  have hm : Measurable fun s => expFun t s - expFun t c :=
    (expFun_measurable t).sub measurable_const
  have hop : BorelPVM.offDiagOpB E (fun s => expFun t s - expFun t c) hm hb ψ =
      E.expOp t ψ - expFun t c • ψ := by
    rw [BorelPVM.offDiagOpB_sub E (expFun t) (fun _ => expFun t c) (expFun_measurable t)
      (fun s => (BorelPVM.expFun_norm t s).le) measurable_const
      (fun _ => (BorelPVM.expFun_norm t c).le) hm hb, BorelPVM.offDiagOpB_const]
    rfl
  have hzero : ∫ s, ‖expFun t s - expFun t c‖ ^ 2 ∂(E.scalarPVMMeasureB ψ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [h] with s hs
    simp [hs]
  have hsq : ‖BorelPVM.offDiagOpB E (fun s => expFun t s - expFun t c) hm hb ψ‖ ^ 2 = 0 :=
    (BorelPVM.norm_offDiagOpB_apply_sq E _ hm hb ψ).trans hzero
  rw [hop] at hsq
  exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hsq))

theorem eq_zero_of_energy_ae_eq (qft : WightmanTheory FI H) {E : ℝ} (hE : E ≠ 0) {ψ : H}
    (h : ∀ᵐ lam ∂(qft.spectralMeasureH.pvm.scalarPVMMeasureB ψ), lam = E) : ψ = 0 :=
  eq_zero_of_energy_eigenvector qft hE fun t => by
    rw [time_eq_expOp]
    exact expOp_apply_of_ae_eq _ h t

theorem energy_nonneg_ae (qft : WightmanTheory FI H) (ψ : H) :
    ∀ᵐ lam ∂(qft.spectralMeasureH.pvm.scalarPVMMeasureB ψ), 0 ≤ lam := by
  have hz : qft.spectralMeasureH.pvm.scalarPVMMeasureB ψ (Iio 0) = 0 := by
    rw [BorelPVM.scalarPVMMeasureB_apply _ ψ _ measurableSet_Iio, neg_energy_zero]
    simp [OrthogonalProjection.zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with lam hlam
  exact not_lt.mp hlam

theorem ae_eq_of_laplace_eq_exp {μ : Measure ℝ} [IsFiniteMeasure μ] {m s : ℝ}
    (h0 : ∀ᵐ lam ∂μ, 0 ≤ lam)
    (h : ∀ τ : ℝ, 0 ≤ τ → ∫ lam, Real.exp (-(τ * lam)) ∂μ = Real.exp (-m * τ) * s) :
    ∀ᵐ lam ∂μ, lam = m := by
  have hint : ∀ τ : ℝ, 0 ≤ τ → Integrable (fun lam => Real.exp (-(τ * lam))) μ := by
    intro τ hτ
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 ?_
    filter_upwards [h0] with lam hlam
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg hτ hlam
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Real.exp (-m) := ⟨_, rfl⟩
  have hq₁ : Real.exp (-m * 1) = q := by rw [mul_one, hq]
  have hq₂ : Real.exp (-m * 2) = q ^ 2 := by
    rw [hq, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hpt : ∀ lam : ℝ, (Real.exp (-(1 * lam)) - q) ^ 2 =
      Real.exp (-(2 * lam)) - 2 * q * Real.exp (-(1 * lam)) +
        q ^ 2 * Real.exp (-(0 * lam)) := by
    intro lam
    have h2 : Real.exp (-(2 * lam)) = Real.exp (-(1 * lam)) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [h2, zero_mul, neg_zero, Real.exp_zero]
    ring
  have hsub := (hint 2 zero_le_two).sub ((hint 1 zero_le_one).const_mul (2 * q))
  have hadd := (hint 0 le_rfl).const_mul (q ^ 2)
  have hI : Integrable (fun lam => (Real.exp (-(1 * lam)) - q) ^ 2) μ :=
    (hsub.add hadd).congr (Eventually.of_forall fun lam => (hpt lam).symm)
  have hzero : ∫ lam, (Real.exp (-(1 * lam)) - q) ^ 2 ∂μ = 0 := by
    calc ∫ lam, (Real.exp (-(1 * lam)) - q) ^ 2 ∂μ
        = ∫ lam, (Real.exp (-(2 * lam)) - 2 * q * Real.exp (-(1 * lam)) +
            q ^ 2 * Real.exp (-(0 * lam))) ∂μ := integral_congr_ae (Eventually.of_forall hpt)
      _ = ∫ lam, (Real.exp (-(2 * lam)) - 2 * q * Real.exp (-(1 * lam))) ∂μ +
            ∫ lam, q ^ 2 * Real.exp (-(0 * lam)) ∂μ := integral_add hsub hadd
      _ = ∫ lam, Real.exp (-(2 * lam)) ∂μ - ∫ lam, 2 * q * Real.exp (-(1 * lam)) ∂μ +
            ∫ lam, q ^ 2 * Real.exp (-(0 * lam)) ∂μ :=
          congrArg₂ (· + ·) (integral_sub (hint 2 zero_le_two)
            ((hint 1 zero_le_one).const_mul _)) rfl
      _ = 0 := by
          rw [integral_const_mul, integral_const_mul, h 2 zero_le_two, h 1 zero_le_one,
            h 0 le_rfl, hq₁, hq₂, mul_zero, Real.exp_zero]
          ring
  have hae := (integral_eq_zero_iff_of_nonneg (fun lam => sq_nonneg _) hI).mp hzero
  filter_upwards [hae] with lam hlam
  have h1 : Real.exp (-(1 * lam)) - q = 0 := (pow_eq_zero_iff two_ne_zero).mp hlam
  have h2 : -(1 * lam) = -m := Real.exp_injective ((sub_eq_zero.mp h1).trans hq)
  linarith

theorem eq_zero_of_heat_eq_exp (qft : WightmanTheory FI H) {m s : ℝ} (hm : m ≠ 0) {ψ : H}
    (h : ∀ τ : ℝ, 0 ≤ τ → BorelPVM.offDiagIntegralB qft.spectralMeasureH.pvm
      (fun lam => ((Real.exp (-(τ * lam)) : ℝ) : ℂ)) ψ ψ =
        ((Real.exp (-m * τ) * s : ℝ) : ℂ)) : ψ = 0 := by
  refine eq_zero_of_energy_ae_eq qft hm
    (ae_eq_of_laplace_eq_exp (s := s) (energy_nonneg_ae qft ψ) fun τ hτ => ?_)
  have h' := h τ hτ
  rw [BorelPVM.offDiagIntegralB_self, integral_complex_ofReal] at h'
  exact Complex.ofReal_injective h'

example (qft : WightmanTheory FI H) : qft.vacuum ≠ 0 ∧
    ∀ t : ℝ, qft.poincareRep (timeElement t) qft.vacuum = expFun t 0 • qft.vacuum := by
  refine ⟨fun h => ?_, fun t => ?_⟩
  · have hn := qft.vacuum_norm
    rw [h, norm_zero] at hn
    exact zero_ne_one hn
  · rw [qft.vacuum_invariant]
    simp [expFun]

assert_pure_kernel exists_three_close
assert_pure_kernel norm_le_of_phases
assert_pure_kernel diagonalBoost
assert_pure_kernel boostVelocity
assert_pure_kernel diagonalBoost_mulVec_time
assert_pure_kernel exists_boostVelocity_relation
assert_pure_kernel tr_mul_lo_diagonalBoost
assert_pure_kernel rep_boosted_eigenvector
assert_pure_kernel eq_zero_of_energy_eigenvector
assert_pure_kernel eq_zero_of_hamiltonian_eigenvector
assert_pure_kernel expOp_apply_of_ae_eq
assert_pure_kernel eq_zero_of_energy_ae_eq
assert_pure_kernel energy_nonneg_ae
assert_pure_kernel ae_eq_of_laplace_eq_exp
assert_pure_kernel eq_zero_of_heat_eq_exp

end WightmanTie

end PhysProof

namespace PhysProof.Physics.QFT.Axioms

theorem not_schwartzTwoPointTie_massiveGaussian
    {FI : Type*} [Fintype FI] [DecidableEq FI]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (qft : PhysProof.WightmanTheory FI H) {m : ℝ} (hm : 0 < m) :
    ¬ SchwartzTwoPointTie (massiveGaussianSchwartzTwoPoint m hm) qft := by
  rintro ⟨R, -, -, hheat, f, hf, hne⟩
  have hR : R f = 0 := WightmanTie.eq_zero_of_heat_eq_exp qft hm.ne'
    (s := (massiveGaussianSchwartzTwoPoint m hm).S₂ (timeReflect f) f) fun τ hτ => by
      rw [hheat τ hτ f f hf hf, massiveGaussian_semigroup_law hm hf hf hτ]
  apply hne
  rw [hR, inner_zero_right, zero_smul, sub_zero]

theorem not_reconstruction_without_euclidean_invariance
    (FI : Type) [Fintype FI] [DecidableEq FI] :
    ¬ ∀ (T : SchwartzEuclideanTwoPoint) (m : ℝ),
      SchwartzOSMassGapHypotheses T m →
        ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
          (_ : CompleteSpace H) (qft : PhysProof.WightmanTheory FI H),
          qft.isNontrivial ∧ qft.hasMassGap m ∧ SchwartzTwoPointTie T qft := by
  intro h
  obtain ⟨H, _, _, _, qft, -, -, htie⟩ := h (massiveGaussianSchwartzTwoPoint 1 one_pos) 1
    (massiveGaussian_satisfies_massGapHypotheses one_pos)
  exact not_schwartzTwoPointTie_massiveGaussian qft one_pos htie

assert_pure_kernel not_schwartzTwoPointTie_massiveGaussian
assert_pure_kernel not_reconstruction_without_euclidean_invariance

end PhysProof.Physics.QFT.Axioms
