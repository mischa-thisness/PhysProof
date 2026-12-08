import PhysProof.Foundations.QuantumCrypto.CQTraceDistance
import PhysProof.Util.AssertPureKernel

/-! Authenticated PA Composition — Composable `wcMac61` + LHL trace-distance bound (arXiv:2610.30645). -/

noncomputable section

namespace PhysProof.Foundations.QuantumCrypto

open Finset BigOperators PhysProof.InformationTheory PhysProof.InformationTheory.ItsCryptoBridge
open PhysProofISA.ItsCrypto

def authMixture {α : Type*} [Fintype α] (pForge : ℝ) (h0 : 0 ≤ pForge) (h1 : pForge ≤ 1)
    (pHonest pForged : FinDist α) : FinDist α where
  prob z := (1 - pForge) * pHonest.prob z + pForge * pForged.prob z
  nonneg z := add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (pHonest.nonneg z))
    (mul_nonneg h0 (pForged.nonneg z))
  sum_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      pHonest.sum_one, pForged.sum_one]
    ring

theorem tvDist_authMixture_honest_eq {α : Type*} [Fintype α] (pForge : ℝ)
    (h0 : 0 ≤ pForge) (h1 : pForge ≤ 1) (pHonest pForged : FinDist α) :
    tvDist (authMixture pForge h0 h1 pHonest pForged) pHonest =
      pForge * tvDist pForged pHonest := by
  unfold tvDist authMixture
  have hsum :
      ∑ z : α, |(1 - pForge) * pHonest.prob z + pForge * pForged.prob z - pHonest.prob z| =
        pForge * ∑ z : α, |pForged.prob z - pHonest.prob z| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have heq : (1 - pForge) * pHonest.prob z + pForge * pForged.prob z - pHonest.prob z =
        pForge * (pForged.prob z - pHonest.prob z) := by ring
    rw [heq, abs_mul, abs_of_nonneg h0]
  rw [hsum]
  ring

theorem tvDist_authMixture_honest_le {α : Type*} [Fintype α] (pForge : ℝ)
    (h0 : 0 ≤ pForge) (h1 : pForge ≤ 1) (pHonest pForged : FinDist α) :
    tvDist (authMixture pForge h0 h1 pHonest pForged) pHonest ≤ pForge := by
  rw [tvDist_authMixture_honest_eq]
  have hle := tvDist_le_one pForged pHonest
  nlinarith

def wcMac61ForgeryProb (m₁ m₂ t₁ t₂ : Fin P61) : ℝ :=
  ((Finset.univ.filter (fun k : KeyPair61 =>
      wcMacHash P61 k m₁ = t₁ ∧ wcMacHash P61 k m₂ = t₂)).card : ℝ) /
    ((Finset.univ.filter (fun k : KeyPair61 => wcMacHash P61 k m₁ = t₁)).card : ℝ)

theorem wcMac61ForgeryProb_eq (m₁ m₂ : Fin P61) (hne : m₁ ≠ m₂) (t₁ t₂ : Fin P61) :
    wcMac61ForgeryProb m₁ m₂ t₁ t₂ = 1 / (P61 : ℝ) :=
  wcMac61_forgery_prob_eq m₁ m₂ hne t₁ t₂

theorem wcMac61ForgeryProb_nonneg (m₁ m₂ : Fin P61) (hne : m₁ ≠ m₂) (t₁ t₂ : Fin P61) :
    0 ≤ wcMac61ForgeryProb m₁ m₂ t₁ t₂ := by
  rw [wcMac61ForgeryProb_eq m₁ m₂ hne t₁ t₂]
  positivity

theorem wcMac61ForgeryProb_le_one (m₁ m₂ : Fin P61) (hne : m₁ ≠ m₂) (t₁ t₂ : Fin P61) :
    wcMac61ForgeryProb m₁ m₂ t₁ t₂ ≤ 1 := by
  rw [wcMac61ForgeryProb_eq m₁ m₂ hne t₁ t₂]
  have h1 : (1 : ℝ) ≤ (P61 : ℝ) := by
    have hnat : 1 ≤ P61 := by decide
    exact_mod_cast hnat
  exact div_le_one_of_le₀ h1 (by linarith)

def wcMac61AuthPAState {K X Y : Type*} [Fintype K] [Nonempty K] [Fintype X] [Fintype Y]
    [DecidableEq Y] (h : K → X → Y) (pX : FinDist X)
    (m₁ m₂ : Fin P61) (hne : m₁ ≠ m₂) (t₁ t₂ : Fin P61)
    (pForged : FinDist (K × Y)) : FinDist (K × Y) :=
  authMixture (wcMac61ForgeryProb m₁ m₂ t₁ t₂)
    (wcMac61ForgeryProb_nonneg m₁ m₂ hne t₁ t₂)
    (wcMac61ForgeryProb_le_one m₁ m₂ hne t₁ t₂)
    (hashJoint h pX) pForged

theorem authenticated_pa_composable_security.{u} {K X Y : Type u} [Fintype K] [Nonempty K]
    [DecidableEq K] [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {h : K → X → Y} (hu : IsTwoUniversal h) (pX : FinDist X)
    (m₁ m₂ : Fin P61) (hne : m₁ ≠ m₂) (t₁ t₂ : Fin P61)
    (pForged : FinDist (K × Y)) :
    TrDistance
      (MState.ofClassical (finDistToProbDist
        (wcMac61AuthPAState h pX m₁ m₂ hne t₁ t₂ pForged)))
      (MState.uniform : MState (K × Y)) ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card Y : ℝ) * collisionProb pX) +
        1 / (P61 : ℝ) := by
  have htri := trDistance_ofClassical_triangle
    (wcMac61AuthPAState h pX m₁ m₂ hne t₁ t₂ pForged)
    (hashJoint h pX)
    (uniformDist (K × Y))
  rw [ofClassical_finDist_uniform_eq_uniform] at htri
  have hauth :
      TrDistance
        (MState.ofClassical (finDistToProbDist
          (wcMac61AuthPAState h pX m₁ m₂ hne t₁ t₂ pForged)))
        (MState.ofClassical (finDistToProbDist (hashJoint h pX))) ≤
        1 / (P61 : ℝ) := by
    rw [trDistance_ofClassical_eq_tvDist]
    calc tvDist (wcMac61AuthPAState h pX m₁ m₂ hne t₁ t₂ pForged) (hashJoint h pX)
      _ ≤ wcMac61ForgeryProb m₁ m₂ t₁ t₂ :=
          tvDist_authMixture_honest_le _ _ _ _ _
      _ = 1 / (P61 : ℝ) := wcMac61ForgeryProb_eq m₁ m₂ hne t₁ t₂
  have hlhl := trDistance_hashJoint_uniform_le hu pX
  linarith

theorem tvDist_pointDist_uniform {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (a : α) :
    tvDist (pointDist a) (uniformDist α) = 1 - 1 / (Fintype.card α : ℝ) := by
  unfold tvDist pointDist uniformDist
  have hNpos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  have h1le : (1 : ℝ) ≤ (Fintype.card α : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := α) : 1 ≤ Fintype.card α)
  have hinv_le : 1 / (Fintype.card α : ℝ) ≤ 1 := div_le_one_of_le₀ h1le hNpos.le
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have ha : |(if a = a then (1 : ℝ) else 0) - 1 / (Fintype.card α : ℝ)| =
      1 - 1 / (Fintype.card α : ℝ) := by
    simp only [↓reduceIte]
    exact abs_of_nonneg (sub_nonneg.mpr hinv_le)
  have hrest :
      ∑ x ∈ Finset.univ.erase a,
        |(if x = a then (1 : ℝ) else 0) - 1 / (Fintype.card α : ℝ)| =
        ((Fintype.card α : ℝ) - 1) * (1 / (Fintype.card α : ℝ)) := by
    have hterm : ∀ x ∈ Finset.univ.erase a,
        |(if x = a then (1 : ℝ) else 0) - 1 / (Fintype.card α : ℝ)| =
          1 / (Fintype.card α : ℝ) := by
      intro x hx
      have hne : x ≠ a := (Finset.mem_erase.mp hx).1
      simp only [hne, ↓reduceIte, zero_sub, abs_neg]
      exact abs_of_nonneg (by positivity)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (Fintype.card_pos (α := α)), Nat.cast_one]
  rw [ha, hrest]
  field_simp [hNpos.ne']
  ring

theorem auth_key_reuse_breaks_composable_secrecy {K X Y : Type*} [Fintype K] [Nonempty K]
    [DecidableEq K] [Fintype X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (h : K → X → Y) (pX : FinDist X)
    (hN : 2 ≤ Fintype.card (K × Y)) (ky₀ : K × Y) :
    (1 / 2 : ℝ) ≤
      TrDistance
        (MState.ofClassical (finDistToProbDist
          (authMixture 1 zero_le_one le_rfl (hashJoint h pX) (pointDist ky₀))))
        (MState.uniform : MState (K × Y)) := by
  have hmix :
      authMixture 1 zero_le_one le_rfl (hashJoint h pX) (pointDist ky₀) = pointDist ky₀ := by
    refine FinDist.ext fun z => ?_
    change (1 - 1) * (hashJoint h pX).prob z + 1 * (pointDist ky₀).prob z = (pointDist ky₀).prob z
    ring
  rw [hmix, ← ofClassical_finDist_uniform_eq_uniform, trDistance_ofClassical_eq_tvDist,
    tvDist_pointDist_uniform]
  have hNreal : (2 : ℝ) ≤ (Fintype.card (K × Y) : ℝ) := by exact_mod_cast hN
  have hinv : 1 / (Fintype.card (K × Y) : ℝ) ≤ 1 / 2 := by
    rw [one_div_le_one_div (by linarith) (by norm_num)]
    exact hNreal
  linarith

assert_pure_kernel tvDist_authMixture_honest_eq
assert_pure_kernel tvDist_authMixture_honest_le
assert_pure_kernel wcMac61ForgeryProb_eq
assert_pure_kernel wcMac61ForgeryProb_nonneg
assert_pure_kernel wcMac61ForgeryProb_le_one
assert_pure_kernel authenticated_pa_composable_security
assert_pure_kernel tvDist_pointDist_uniform
assert_pure_kernel auth_key_reuse_breaks_composable_secrecy

end PhysProof.Foundations.QuantumCrypto
