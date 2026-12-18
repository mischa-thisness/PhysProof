/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (see LICENSES/Apache-2.0.txt).
Ported from google-deepmind/formal-papers at commit 642cfe616ff9cac7357068d0bb3f4043ef4a7be6
(PaperLib/RepresentationTheory/SU2/FrobeniusSchur.lean).
Modifications: rewrote `PaperLib.*` imports to `PhysProof.ThirdParty.DeepMind.PaperLib.*`.
-/

module

public import TauCeti.RepresentationTheory.Compact.Character.Basis
public import TauCeti.RepresentationTheory.Compact.FrobeniusSchur.InvariantForm
public import TauCeti.RepresentationTheory.Compact.UnitaryModel
public import TauCeti.RepresentationTheory.SU2.Weyl.Integration

import PhysProof.ThirdParty.DeepMind.PaperLib.RepresentationTheory.Invariant.Form.Pairing

/-! Frobenius Schur — Adams-Square Parity, Frobenius–Schur Dichotomy, and Peter–Weyl Skeleton of $\mathrm{SU}(2)$. -/

public section

open Finset MeasureTheory TauCeti
open LinearMap (BilinForm)
open scoped InnerProductSpace TensorProduct

namespace TauCeti.SU2

private lemma sum_range_two_mul_add_one {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ j ∈ range (2 * n + 1), f j =
      ∑ r ∈ range (n + 1), f (2 * r) + ∑ r ∈ range n, f (2 * r + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlen : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
    rw [hlen, sum_range_succ, sum_range_succ, ih, sum_range_succ (fun r ↦ f (2 * r)) (n + 1),
      sum_range_succ (fun r ↦ f (2 * r + 1)) n]
    abel

private lemma character_symPower_two_mul_add_two_torusHom (d : ℕ) (z : Circle) :
    (symPower (2 * d + 2)).character (torusHom z) =
      (symPower (d + 1)).character (torusHom z * torusHom z) +
        (symPower d).character (torusHom z * torusHom z) := by
  rw [← map_mul, character_symPower_torusHom_zpow, character_symPower_torusHom_zpow,
    character_symPower_torusHom_zpow]
  have hlen : 2 * d + 2 + 1 = 2 * (d + 1) + 1 := by omega
  rw [hlen, sum_range_two_mul_add_one (d + 1)]
  congr 1
  · refine sum_congr rfl fun r _ ↦ ?_
    rw [Circle.coe_mul, ← sq, ← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast
    ring
  · refine sum_congr rfl fun r _ ↦ ?_
    rw [Circle.coe_mul, ← sq, ← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast
    ring

theorem character_symPower_two_mul_add_two (d : ℕ) (g : SU2) :
    (symPower (2 * d + 2)).character g =
      (symPower (d + 1)).character (g * g) + (symPower d).character (g * g) := by
  have h : (fun g : SU2 ↦ (symPower (2 * d + 2)).character g) =
      fun g : SU2 ↦ (symPower (d + 1)).character (g * g) + (symPower d).character (g * g) := by
    refine eq_of_conjInvariant_of_eqOn_torus
      (fun u g ↦ Representation.char_conj _ g u)
      (fun u g ↦ ?_) fun x hx ↦ ?_
    · have hsq : (u * g * u⁻¹) * (u * g * u⁻¹) = u * (g * g) * u⁻¹ := by group
      rw [hsq, Representation.char_conj, Representation.char_conj]
    · obtain ⟨z, rfl⟩ := mem_torus_iff_exists_torusHom.mp hx
      exact character_symPower_two_mul_add_two_torusHom d z
  exact congrFun h g

theorem character_symPower_mul_self (d : ℕ) (g : SU2) :
    (symPower d).character (g * g) =
      ∑ k ∈ range (d + 1), (-1 : ℂ) ^ (d - k) * (symPower (2 * k)).character g := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hrec := character_symPower_two_mul_add_two d g
    have hsub : (symPower (d + 1)).character (g * g) =
        (symPower (2 * d + 2)).character g - (symPower d).character (g * g) :=
      eq_sub_of_add_eq hrec.symm
    rw [hsub, ih, sum_range_succ _ (d + 1)]
    have hsum :
        ∑ k ∈ range (d + 1), (-1 : ℂ) ^ (d + 1 - k) * (symPower (2 * k)).character g =
          -(∑ k ∈ range (d + 1), (-1 : ℂ) ^ (d - k) * (symPower (2 * k)).character g) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun k hk ↦ ?_
      have hsubk : d + 1 - k = (d - k) + 1 := Nat.succ_sub (Nat.lt_succ_iff.mp (mem_range.mp hk))
      rw [hsubk, pow_succ]
      ring
    rw [hsum, Nat.sub_self, pow_zero, one_mul]
    have hdeg : 2 * (d + 1) = 2 * d + 2 := by omega
    rw [hdeg]
    ring

private lemma integrable_character_symPower (d : ℕ) :
    Integrable (fun g : SU2 ↦ (symPower d).character g) (haarProb SU2) :=
  integrable_continuousMap SU2 ⟨fun g ↦ (symPower d).character g, continuous_character_symPower d⟩

@[simp, grind =]
theorem frobeniusSchurIndicator_symPowerModel (d : ℕ) :
    ContRepresentation.frobeniusSchurIndicator (symPowerModel d) (continuous_symPowerModel d) =
      (-1 : ℂ) ^ d := by
  rw [ContRepresentation.frobeniusSchurIndicator_def]
  have hfn :
      (fun g : SU2 ↦ ContRepresentation.character (symPowerModel d)
          (continuous_symPowerModel d) (g * g)) =
        fun g : SU2 ↦ ∑ k ∈ range (d + 1), (-1 : ℂ) ^ (d - k) * (symPower (2 * k)).character g := by
    funext g
    rw [character_symPowerModel, symPowerCharacter_apply, character_symPower_mul_self]
  rw [hfn, integral_finsetSum (range (d + 1)) fun k _ ↦
    (integrable_character_symPower (2 * k)).const_mul ((-1 : ℂ) ^ (d - k))]
  have hterm :
      ∀ k ∈ range (d + 1),
        ∫ g : SU2, (-1 : ℂ) ^ (d - k) * (symPower (2 * k)).character g ∂haarProb SU2 =
          if k = 0 then (-1 : ℂ) ^ d else 0 := by
    intro k _
    rw [integral_const_mul, integral_character_symPower]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have h2k : 2 * k ≠ 0 := by omega
      simp [hk, h2k]
  rw [sum_congr rfl hterm, sum_ite_eq']
  simp

section IrreducibleFrobeniusSchur

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  (π : ContRepresentation ℂ SU2 V)

theorem finrank_pos_of_isIrreducible (hπ : Continuous π)
    (hirr : Representation.IsIrreducible π.toRepresentation) :
    0 < Module.finrank ℂ V := by
  obtain ⟨d, ⟨φ⟩⟩ := exists_nonempty_equiv_symPower π hπ hirr
  rw [← φ.toLinearEquiv.finrank_eq, finrank_symPower]
  omega

variable (hπ : Continuous π)

theorem frobeniusSchurIndicator_eq_neg_one_pow_finrank_sub_one
    (hirr : Representation.IsIrreducible π.toRepresentation) :
    ContRepresentation.frobeniusSchurIndicator π hπ = (-1 : ℂ) ^ (Module.finrank ℂ V - 1) := by
  obtain ⟨d, ⟨φ⟩⟩ := exists_nonempty_equiv_symPower π hπ hirr
  have hdim : Module.finrank ℂ V = d + 1 := by
    rw [← φ.toLinearEquiv.finrank_eq, finrank_symPower]
  have heq := ContRepresentation.frobeniusSchurIndicator_eq_of_equiv π hπ
    (symPowerModel d) (continuous_symPowerModel d) (φ.symm.trans (symPowerModelEquiv d))
  rw [heq, frobeniusSchurIndicator_symPowerModel, hdim, Nat.add_sub_cancel]

theorem frobeniusSchurIndicator_eq_one_or_eq_neg_one
    (hirr : Representation.IsIrreducible π.toRepresentation) :
    ContRepresentation.frobeniusSchurIndicator π hπ = 1 ∨
      ContRepresentation.frobeniusSchurIndicator π hπ = -1 := by
  rw [frobeniusSchurIndicator_eq_neg_one_pow_finrank_sub_one π hπ hirr]
  exact neg_one_pow_eq_or ℂ (Module.finrank ℂ V - 1)

theorem frobeniusSchurIndicator_ne_zero
    (hirr : Representation.IsIrreducible π.toRepresentation) :
    ContRepresentation.frobeniusSchurIndicator π hπ ≠ 0 := by
  rw [frobeniusSchurIndicator_eq_neg_one_pow_finrank_sub_one π hπ hirr]
  exact pow_ne_zero _ (by norm_num)

theorem frobeniusSchurIndicator_eq_one_iff_odd_finrank
    (hirr : Representation.IsIrreducible π.toRepresentation) :
    ContRepresentation.frobeniusSchurIndicator π hπ = 1 ↔ Odd (Module.finrank ℂ V) := by
  have hpos := finrank_pos_of_isIrreducible π hπ hirr
  rw [frobeniusSchurIndicator_eq_neg_one_pow_finrank_sub_one π hπ hirr,
    neg_one_pow_eq_one_iff_even (by norm_num)]
  have hm : Module.finrank ℂ V = (Module.finrank ℂ V - 1) + 1 := (Nat.sub_add_cancel hpos).symm
  conv_rhs => rw [hm]
  rw [Nat.odd_add_one, Nat.not_odd_iff_even]

theorem frobeniusSchurIndicator_eq_neg_one_iff_even_finrank
    (hirr : Representation.IsIrreducible π.toRepresentation) :
    ContRepresentation.frobeniusSchurIndicator π hπ = -1 ↔ Even (Module.finrank ℂ V) := by
  have hpos := finrank_pos_of_isIrreducible π hπ hirr
  rw [frobeniusSchurIndicator_eq_neg_one_pow_finrank_sub_one π hπ hirr,
    neg_one_pow_eq_neg_one_iff_odd (by norm_num)]
  have hm : Module.finrank ℂ V = (Module.finrank ℂ V - 1) + 1 := (Nat.sub_add_cancel hpos).symm
  conv_rhs => rw [hm]
  rw [Nat.even_add_one, Nat.not_even_iff_odd]

end IrreducibleFrobeniusSchur

theorem exists_isIrreducible_frobeniusSchurIndicator_eq_one :
    ∃ (π : ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin 3))) (hπ : Continuous π),
      Representation.IsIrreducible π.toRepresentation ∧
      ContRepresentation.frobeniusSchurIndicator π hπ = 1 :=
  ⟨symPowerModel 2, continuous_symPowerModel 2, isIrreducible_symPowerModel 2, by simp⟩

theorem exists_isIrreducible_frobeniusSchurIndicator_eq_neg_one :
    ∃ (π : ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin 2))) (hπ : Continuous π),
      Representation.IsIrreducible π.toRepresentation ∧
      ContRepresentation.frobeniusSchurIndicator π hπ = -1 :=
  ⟨symPowerModel 1, continuous_symPowerModel 1, isIrreducible_symPowerModel 1, by simp⟩

noncomputable def su2IrrepModel (d : ℕ) : IrrepModel ℂ SU2 :=
  let hunit :=
    ContRepresentation.exists_isUnitary_congr (symPowerModel d) (continuous_symPowerModel d)
  { dim := d + 1
    rep := ContinuousLinearEquiv.congr hunit.choose (symPowerModel d)
    continuous_rep :=
      ContinuousLinearEquiv.continuous_congr hunit.choose (continuous_symPowerModel d)
    isUnitary := hunit.choose_spec
    isIrreducible :=
      ContinuousLinearEquiv.isIrreducible_congr hunit.choose (isIrreducible_symPowerModel d) }

theorem su2IrrepModel_def (d : ℕ) :
    su2IrrepModel d =
      let hunit :=
        ContRepresentation.exists_isUnitary_congr (symPowerModel d) (continuous_symPowerModel d)
      { dim := d + 1
        rep := ContinuousLinearEquiv.congr hunit.choose (symPowerModel d)
        continuous_rep :=
          ContinuousLinearEquiv.continuous_congr hunit.choose (continuous_symPowerModel d)
        isUnitary := hunit.choose_spec
        isIrreducible :=
          ContinuousLinearEquiv.isIrreducible_congr hunit.choose
            (isIrreducible_symPowerModel d) } := (rfl)

@[simp, grind =]
theorem su2IrrepModel_dim (d : ℕ) : (su2IrrepModel d).dim = d + 1 := (rfl)

theorem nonempty_equiv_su2IrrepModel (d : ℕ) :
    Nonempty ((symPower d).Equiv (su2IrrepModel d).rep.toRepresentation) := by
  let e := (ContRepresentation.exists_isUnitary_congr (symPowerModel d)
    (continuous_symPowerModel d)).choose
  have hrep : (su2IrrepModel d).rep = ContinuousLinearEquiv.congr e (symPowerModel d) := rfl
  obtain ⟨φ⟩ := ContRepresentation.nonempty_equiv_iff.mp ⟨(symPowerModel d).congrEquiv e⟩
  exact ⟨(symPowerModelEquiv d).trans (hrep ▸ φ)⟩

@[simp, grind =]
theorem character_su2IrrepModel (d : ℕ) :
    ContRepresentation.character (su2IrrepModel d).rep (su2IrrepModel d).continuous_rep =
      symPowerCharacter d := by
  obtain ⟨φ⟩ := nonempty_equiv_su2IrrepModel d
  ext g
  rw [symPowerCharacter_apply, ContRepresentation.coe_character, Representation.char_iso φ.symm]

@[simp, grind =]
theorem characterLp_su2IrrepModel (d : ℕ) :
    ContRepresentation.characterLp (su2IrrepModel d).rep (su2IrrepModel d).continuous_rep =
      ContinuousMap.toLp 2 (haarProb SU2) ℂ (symPowerCharacter d) := by
  rw [ContRepresentation.characterLp_def, character_su2IrrepModel]

@[simp, grind =]
theorem frobeniusSchurIndicator_su2IrrepModel (d : ℕ) :
    ContRepresentation.frobeniusSchurIndicator (su2IrrepModel d).rep
        (su2IrrepModel d).continuous_rep = (-1 : ℂ) ^ d := by
  obtain ⟨φ⟩ := nonempty_equiv_su2IrrepModel d
  rw [ContRepresentation.frobeniusSchurIndicator_eq_of_equiv (su2IrrepModel d).rep
    (su2IrrepModel d).continuous_rep (symPowerModel d) (continuous_symPowerModel d)
    (φ.symm.trans (symPowerModelEquiv d)), frobeniusSchurIndicator_symPowerModel]

theorem isIrrepSkeleton_su2IrrepModel : IsIrrepSkeleton su2IrrepModel where
  pairwise_isEmpty_equiv m n hmn :=
    ⟨fun φ ↦ hmn <| (nonempty_equiv_symPower_iff m n).mp <| by
      obtain ⟨ψm⟩ := nonempty_equiv_su2IrrepModel m
      obtain ⟨ψn⟩ := nonempty_equiv_su2IrrepModel n
      obtain ⟨φ'⟩ := ContRepresentation.nonempty_equiv_iff.mp ⟨φ⟩
      exact ⟨ψm.trans (φ'.trans ψn.symm)⟩⟩
  exists_congr_eq n π hπ hu hirr := by
    obtain ⟨d, ⟨φ⟩⟩ := exists_nonempty_equiv_symPower π hπ hirr
    obtain ⟨ψd⟩ := nonempty_equiv_su2IrrepModel d
    obtain ⟨ξ⟩ := ContRepresentation.nonempty_equiv_iff.mpr ⟨φ.symm.trans ψd⟩
    obtain ⟨e, he⟩ := ContRepresentation.exists_linearIsometryEquiv_congr_eq hu
      (su2IrrepModel d).isUnitary hirr ξ
    exact ⟨d, e, he⟩

noncomputable def su2PeterWeylBasis :
    HilbertBasis (Σ d : ℕ, Fin (su2IrrepModel d).dim × Fin (su2IrrepModel d).dim) ℂ
      (Lp ℂ 2 (haarProb SU2)) :=
  peterWeylBasis isIrrepSkeleton_su2IrrepModel

theorem su2PeterWeylBasis_def :
    su2PeterWeylBasis = peterWeylBasis isIrrepSkeleton_su2IrrepModel := (rfl)

@[simp, grind =]
theorem coe_su2PeterWeylBasis :
    ⇑su2PeterWeylBasis = peterWeylFamily su2IrrepModel := by
  rw [su2PeterWeylBasis_def, coe_peterWeylBasis]

@[simp, grind =]
theorem su2PeterWeylBasis_repr_apply (f : Lp ℂ 2 (haarProb SU2))
    (x : Σ d : ℕ, Fin (su2IrrepModel d).dim × Fin (su2IrrepModel d).dim) :
    su2PeterWeylBasis.repr f x = peterWeylCoeff su2IrrepModel f x := by
  rw [su2PeterWeylBasis_def, peterWeylBasis_repr_apply]

noncomputable def su2CharacterHilbertBasis :
    HilbertBasis ℕ ℂ (classFunctionLp ℂ ℂ 2 (haarProb SU2)) :=
  characterBasis isIrrepSkeleton_su2IrrepModel

theorem su2CharacterHilbertBasis_def :
    su2CharacterHilbertBasis = characterBasis isIrrepSkeleton_su2IrrepModel := (rfl)

@[simp, grind =]
theorem coe_su2CharacterHilbertBasis :
    ⇑su2CharacterHilbertBasis = characterFamily su2IrrepModel := by
  rw [su2CharacterHilbertBasis_def, coe_characterBasis]

@[grind =]
theorem coe_su2CharacterHilbertBasis_apply (d : ℕ) :
    (su2CharacterHilbertBasis d : Lp ℂ 2 (haarProb SU2)) =
      ContinuousMap.toLp 2 (haarProb SU2) ℂ (symPowerCharacter d) := by
  rw [coe_su2CharacterHilbertBasis, coe_characterFamily, characterLp_su2IrrepModel]

@[simp, grind =]
theorem su2CharacterHilbertBasis_repr_apply (f : classFunctionLp ℂ ℂ 2 (haarProb SU2)) (d : ℕ) :
    su2CharacterHilbertBasis.repr f d =
      ⟪ContinuousMap.toLp 2 (haarProb SU2) ℂ (symPowerCharacter d),
        (f : Lp ℂ 2 (haarProb SU2))⟫_ℂ := by
  rw [su2CharacterHilbertBasis.repr_apply_apply, Submodule.coe_inner,
    coe_su2CharacterHilbertBasis_apply]

private lemma character_symPower_sq_torusHom (d : ℕ) (z : Circle) :
    ((symPower d).character (torusHom z)) ^ 2 =
      ∑ k ∈ range (d + 1), (symPower (2 * k)).character (torusHom z) := by
  rcases eq_or_ne ((z : ℂ) ^ 2) 1 with hz | hz
  · have hsum_odd : ∀ m : ℕ, ∑ k ∈ range (m + 1), (2 * (k : ℂ) + 1) = ((m : ℂ) + 1) ^ 2 := by
      intro m
      induction m with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, ih]
        push_cast
        ring
    rw [character_symPower_torusHom_of_sq_eq_one d hz]
    have h1 : ((z : ℂ) ^ d) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
    have hterm : ∀ k ∈ range (d + 1),
        (symPower (2 * k)).character (torusHom z) = 2 * (k : ℂ) + 1 := by
      intro k _
      rw [character_symPower_torusHom_of_sq_eq_one (2 * k) hz, pow_mul, hz, one_pow, mul_one]
      push_cast
      ring
    rw [mul_pow, h1, mul_one, sum_congr rfl hterm, hsum_odd]
  · have hden : (z : ℂ) - ((z : ℂ))⁻¹ ≠ 0 := by
      intro h0
      have hmul : (z : ℂ) * ((z : ℂ) - ((z : ℂ))⁻¹) = 0 := by rw [h0, mul_zero]
      rw [mul_sub, mul_inv_cancel₀ z.coe_ne_zero, ← sq, sub_eq_zero] at hmul
      exact hz hmul
    refine mul_left_cancel₀ (pow_ne_zero 2 hden) ?_
    have hlhs : ((z : ℂ) - ((z : ℂ))⁻¹) ^ 2 * ((symPower d).character (torusHom z)) ^ 2 =
        ((z : ℂ) ^ (2 * d + 2) + (((z : ℂ))⁻¹) ^ (2 * d + 2)) - 2 := by
      have hsub := sub_inv_mul_character_symPower_torusHom d z
      have hsq : ((z : ℂ) - ((z : ℂ))⁻¹) ^ 2 * ((symPower d).character (torusHom z)) ^ 2 =
          (((z : ℂ) - ((z : ℂ))⁻¹) * (symPower d).character (torusHom z)) ^ 2 := by ring
      have hprod : (z : ℂ) ^ (d + 1) * (((z : ℂ))⁻¹) ^ (d + 1) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ z.coe_ne_zero, one_pow]
      have h2d : 2 * d + 2 = (d + 1) * 2 := by omega
      rw [hsq, hsub, h2d, pow_mul, pow_mul]
      linear_combination -2 * hprod
    have hrhs : ∀ m : ℕ,
        ((z : ℂ) - ((z : ℂ))⁻¹) ^ 2 *
            ∑ k ∈ range (m + 1), (symPower (2 * k)).character (torusHom z) =
          ((z : ℂ) ^ (2 * m + 2) + (((z : ℂ))⁻¹) ^ (2 * m + 2)) - 2 := by
      intro m
      induction m with
      | zero =>
        rw [zero_add, sum_range_one, mul_zero, character_symPower_zero, mul_one, zero_add]
        have hz0 : (z : ℂ) * ((z : ℂ))⁻¹ = 1 := mul_inv_cancel₀ z.coe_ne_zero
        linear_combination -2 * hz0
      | succ n ih =>
        rw [sum_range_succ, mul_add, ih]
        have hsub2 := sub_inv_mul_character_symPower_torusHom (2 * (n + 1)) z
        have hmul2 : ((z : ℂ) - ((z : ℂ))⁻¹) ^ 2 *
              (symPower (2 * (n + 1))).character (torusHom z) =
            ((z : ℂ) - ((z : ℂ))⁻¹) *
              (((z : ℂ) - ((z : ℂ))⁻¹) * (symPower (2 * (n + 1))).character (torusHom z)) := by ring
        rw [hmul2, hsub2]
        have hz0 : (z : ℂ) * ((z : ℂ))⁻¹ = 1 := mul_inv_cancel₀ z.coe_ne_zero
        have he1 : 2 * (n + 1) + 1 = (2 * n + 2) + 1 := by omega
        have he2 : 2 * (n + 1) + 2 = (2 * n + 2) + 2 := by omega
        rw [he1, he2]
        simp only [pow_succ]
        linear_combination (-(z : ℂ) ^ (2 * n + 2) - (((z : ℂ))⁻¹) ^ (2 * n + 2)) * hz0
    rw [hlhs, hrhs]

private lemma character_symPower_sq_eq_sum (d : ℕ) (g : SU2) :
    ((symPower d).character g) ^ 2 = ∑ k ∈ range (d + 1), (symPower (2 * k)).character g := by
  have h : (fun g : SU2 ↦ ((symPower d).character g) ^ 2) =
      fun g : SU2 ↦ ∑ k ∈ range (d + 1), (symPower (2 * k)).character g := by
    refine eq_of_conjInvariant_of_eqOn_torus
      (fun u g ↦ by rw [Representation.char_conj])
      (fun u g ↦ by simp only [Representation.char_conj])
      fun x hx ↦ ?_
    obtain ⟨z, rfl⟩ := mem_torus_iff_exists_torusHom.mp hx
    exact character_symPower_sq_torusHom d z
  exact congrFun h g

theorem character_symmetricPower_two_symPower (d : ℕ) (g : SU2) :
    ((symPower d).symmetricPower 2).character (V := Sym[ℂ]^2 (Sym[ℂ]^d (Fin 2 → ℂ))) g =
      ∑ k ∈ (range (d + 1)).filter (fun k ↦ Even (d - k)), (symPower (2 * k)).character g := by
  rw [Representation.char_symmetricSquare (symPower d) g two_ne_zero,
    character_symPower_sq_eq_sum, character_symPower_mul_self, ← sum_add_distrib, sum_filter]
  have hterm :
      ∀ k ∈ range (d + 1),
        (symPower (2 * k)).character g + (-1 : ℂ) ^ (d - k) * (symPower (2 * k)).character g =
          2 * (if Even (d - k) then (symPower (2 * k)).character g else 0) := by
    intro k _
    by_cases he : Even (d - k)
    · rw [ite_eq_left he, he.neg_one_pow]
      ring
    · rw [ite_eq_right he, (Nat.not_even_iff_odd.mp he).neg_one_pow]
      ring
  rw [sum_congr rfl hterm, ← mul_sum, mul_div_cancel_left₀ _ two_ne_zero]

theorem character_exteriorPower_two_symPower (d : ℕ) (g : SU2) :
    ((symPower d).exteriorPower 2).character g =
      ∑ k ∈ (range (d + 1)).filter (fun k ↦ Odd (d - k)), (symPower (2 * k)).character g := by
  rw [Representation.char_exteriorSquare (symPower d) g two_ne_zero,
    character_symPower_sq_eq_sum, character_symPower_mul_self, ← sum_sub_distrib, sum_filter]
  have hterm :
      ∀ k ∈ range (d + 1),
        (symPower (2 * k)).character g - (-1 : ℂ) ^ (d - k) * (symPower (2 * k)).character g =
          2 * (if Odd (d - k) then (symPower (2 * k)).character g else 0) := by
    intro k _
    by_cases ho : Odd (d - k)
    · rw [ite_eq_left ho, ho.neg_one_pow]
      ring
    · rw [ite_eq_right ho, (Nat.not_odd_iff_even.mp ho).neg_one_pow]
      ring
  rw [sum_congr rfl hterm, ← mul_sum, mul_div_cancel_left₀ _ two_ne_zero]

@[simp, grind =]
theorem integral_character_symmetricPower_two_symPower (d : ℕ) :
    ∫ g, ((symPower d).symmetricPower 2).character (V := Sym[ℂ]^2 (Sym[ℂ]^d (Fin 2 → ℂ))) g
      ∂haarProb SU2 = if Even d then 1 else 0 := by
  have hfn :
      (fun g : SU2 ↦
          ((symPower d).symmetricPower 2).character (V := Sym[ℂ]^2 (Sym[ℂ]^d (Fin 2 → ℂ))) g) =
        fun g : SU2 ↦
          ∑ k ∈ (range (d + 1)).filter (fun k ↦ Even (d - k)), (symPower (2 * k)).character g :=
    funext (character_symmetricPower_two_symPower d)
  rw [hfn, integral_finsetSum _ fun k _ ↦ integrable_character_symPower (2 * k)]
  have hterm :
      ∀ k ∈ (range (d + 1)).filter (fun k ↦ Even (d - k)),
        ∫ g : SU2, (symPower (2 * k)).character g ∂haarProb SU2 = if k = 0 then 1 else 0 := by
    intro k _
    rw [integral_character_symPower]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have h2k : 2 * k ≠ 0 := by omega
      simp [hk, h2k]
  rw [sum_congr rfl hterm, sum_ite_eq']
  simp

@[simp, grind =]
theorem integral_character_exteriorPower_two_symPower (d : ℕ) :
    ∫ g, ((symPower d).exteriorPower 2).character g ∂haarProb SU2 =
      if Even d then 0 else 1 := by
  have hfn :
      (fun g : SU2 ↦ ((symPower d).exteriorPower 2).character g) =
        fun g : SU2 ↦
          ∑ k ∈ (range (d + 1)).filter (fun k ↦ Odd (d - k)), (symPower (2 * k)).character g :=
    funext (character_exteriorPower_two_symPower d)
  rw [hfn, integral_finsetSum _ fun k _ ↦ integrable_character_symPower (2 * k)]
  have hterm :
      ∀ k ∈ (range (d + 1)).filter (fun k ↦ Odd (d - k)),
        ∫ g : SU2, (symPower (2 * k)).character g ∂haarProb SU2 = if k = 0 then 1 else 0 := by
    intro k _
    rw [integral_character_symPower]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have h2k : 2 * k ≠ 0 := by omega
      simp [hk, h2k]
  rw [sum_congr rfl hterm, sum_ite_eq']
  by_cases hd : Even d
  · simp [hd, Nat.not_odd_iff_even.mpr hd]
  · simp [hd, Nat.not_even_iff_odd.mp hd]

private lemma exists_isSymm_nondegenerate_congr_iff {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ SU2 V} {σ : Representation ℂ SU2 W}
    [ρ.IsIrreducible] [σ.IsIrreducible] (φ : ρ.Equiv σ) :
    (∃ B : BilinForm ℂ V, Representation.IsInvariantForm ρ B ∧ B.IsSymm ∧ B.Nondegenerate) ↔
      ∃ C : BilinForm ℂ W, Representation.IsInvariantForm σ C ∧ C.IsSymm ∧ C.Nondegenerate := by
  constructor
  · rintro ⟨B, hB, hsymm, hnd⟩
    let B' := PaperLib.Representation.symmetricInvariantFormsCongr φ
      ⟨B, Representation.mem_symmetricInvariantForms.mpr ⟨hB, hsymm⟩⟩
    obtain ⟨hB'inv, hB'symm⟩ := Representation.mem_symmetricInvariantForms.mp B'.2
    have hB0 : B ≠ 0 := hB.nondegenerate_iff_ne_zero.mp hnd
    have hB'0 : B'.1 ≠ 0 := fun h0 ↦ hB0 <| LinearMap.ext₂ fun v w ↦ by
      have hvw := DFunLike.congr_fun (DFunLike.congr_fun h0 (φ v)) (φ w)
      simpa [B'] using hvw
    exact ⟨B'.1, hB'inv, hB'symm, hB'inv.nondegenerate hB'0⟩
  · rintro ⟨C, hC, hsymm, hnd⟩
    let B := (PaperLib.Representation.symmetricInvariantFormsCongr φ).symm
      ⟨C, Representation.mem_symmetricInvariantForms.mpr ⟨hC, hsymm⟩⟩
    obtain ⟨hBinv, hBsymm⟩ := Representation.mem_symmetricInvariantForms.mp B.2
    have hC0 : C ≠ 0 := hC.nondegenerate_iff_ne_zero.mp hnd
    have hB0 : B.1 ≠ 0 := fun h0 ↦ hC0 <| LinearMap.ext₂ fun x y ↦ by
      have hxy := DFunLike.congr_fun (DFunLike.congr_fun h0 (φ.symm x)) (φ.symm y)
      simpa [B] using hxy
    exact ⟨B.1, hBinv, hBsymm, hBinv.nondegenerate hB0⟩

private lemma exists_isAlt_nondegenerate_congr_iff {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ SU2 V} {σ : Representation ℂ SU2 W}
    [ρ.IsIrreducible] [σ.IsIrreducible] (φ : ρ.Equiv σ) :
    (∃ B : BilinForm ℂ V, Representation.IsInvariantForm ρ B ∧ B.IsAlt ∧ B.Nondegenerate) ↔
      ∃ C : BilinForm ℂ W, Representation.IsInvariantForm σ C ∧ C.IsAlt ∧ C.Nondegenerate := by
  constructor
  · rintro ⟨B, hB, halt, hnd⟩
    let B' := PaperLib.Representation.alternatingInvariantFormsCongr φ
      ⟨B, Representation.mem_alternatingInvariantForms.mpr ⟨hB, halt⟩⟩
    obtain ⟨hB'inv, hB'alt⟩ := Representation.mem_alternatingInvariantForms.mp B'.2
    have hB0 : B ≠ 0 := hB.nondegenerate_iff_ne_zero.mp hnd
    have hB'0 : B'.1 ≠ 0 := fun h0 ↦ hB0 <| LinearMap.ext₂ fun v w ↦ by
      have hvw := DFunLike.congr_fun (DFunLike.congr_fun h0 (φ v)) (φ w)
      simpa [B'] using hvw
    exact ⟨B'.1, hB'inv, hB'alt, hB'inv.nondegenerate hB'0⟩
  · rintro ⟨C, hC, halt, hnd⟩
    let B := (PaperLib.Representation.alternatingInvariantFormsCongr φ).symm
      ⟨C, Representation.mem_alternatingInvariantForms.mpr ⟨hC, halt⟩⟩
    obtain ⟨hBinv, hBalt⟩ := Representation.mem_alternatingInvariantForms.mp B.2
    have hC0 : C ≠ 0 := hC.nondegenerate_iff_ne_zero.mp hnd
    have hB0 : B.1 ≠ 0 := fun h0 ↦ hC0 <| LinearMap.ext₂ fun x y ↦ by
      have hxy := DFunLike.congr_fun (DFunLike.congr_fun h0 (φ.symm x)) (φ.symm y)
      simpa [B] using hxy
    exact ⟨B.1, hBinv, hBalt, hBinv.nondegenerate hB0⟩

theorem exists_isInvariantForm_isSymm_nondegenerate_symPower_iff (d : ℕ) :
    (∃ B : BilinForm ℂ (Sym[ℂ]^d (Fin 2 → ℂ)),
        Representation.IsInvariantForm (symPower d) B ∧ B.IsSymm ∧ B.Nondegenerate) ↔ Even d := by
  obtain ⟨φ⟩ := nonempty_equiv_su2IrrepModel d
  have hirr_d : (symPower d).IsIrreducible := isIrreducible_symPower d
  have hirr_m : (su2IrrepModel d).rep.toRepresentation.IsIrreducible :=
    (su2IrrepModel d).isIrreducible
  rw [exists_isSymm_nondegenerate_congr_iff φ,
    ← ContRepresentation.frobeniusSchurIndicator_eq_one_iff (su2IrrepModel d).rep
      (su2IrrepModel d).continuous_rep (su2IrrepModel d).isUnitary (su2IrrepModel d).isIrreducible,
    frobeniusSchurIndicator_su2IrrepModel, neg_one_pow_eq_one_iff_even (by norm_num)]

theorem exists_isInvariantForm_isAlt_nondegenerate_symPower_iff (d : ℕ) :
    (∃ B : BilinForm ℂ (Sym[ℂ]^d (Fin 2 → ℂ)),
        Representation.IsInvariantForm (symPower d) B ∧ B.IsAlt ∧ B.Nondegenerate) ↔ Odd d := by
  obtain ⟨φ⟩ := nonempty_equiv_su2IrrepModel d
  have hirr_d : (symPower d).IsIrreducible := isIrreducible_symPower d
  have hirr_m : (su2IrrepModel d).rep.toRepresentation.IsIrreducible :=
    (su2IrrepModel d).isIrreducible
  rw [exists_isAlt_nondegenerate_congr_iff φ,
    ← ContRepresentation.frobeniusSchurIndicator_eq_neg_one_iff (su2IrrepModel d).rep
      (su2IrrepModel d).continuous_rep (su2IrrepModel d).isUnitary (su2IrrepModel d).isIrreducible,
    frobeniusSchurIndicator_su2IrrepModel, neg_one_pow_eq_neg_one_iff_odd (by norm_num)]

@[simp]
theorem finrank_invariantForms_symPower (d : ℕ) :
    Module.finrank ℂ (Representation.invariantForms (symPower d)) = 1 := by
  have hirr : (symPower d).IsIrreducible := isIrreducible_symPower d
  have hex : ∃ B : BilinForm ℂ (Sym[ℂ]^d (Fin 2 → ℂ)),
      Representation.IsInvariantForm (symPower d) B ∧ B ≠ 0 := by
    by_cases hd : Even d
    · obtain ⟨B, hB, -, hnd⟩ :=
        (exists_isInvariantForm_isSymm_nondegenerate_symPower_iff d).mpr hd
      exact ⟨B, hB, hB.nondegenerate_iff_ne_zero.mp hnd⟩
    · obtain ⟨B, hB, -, hnd⟩ :=
        (exists_isInvariantForm_isAlt_nondegenerate_symPower_iff d).mpr (Nat.not_even_iff_odd.mp hd)
      exact ⟨B, hB, hB.nondegenerate_iff_ne_zero.mp hnd⟩
  obtain ⟨B, hB, hB0⟩ := hex
  rw [hB.invariantForms_eq_span hB0, finrank_span_singleton hB0]

@[simp]
theorem finrank_symmetricInvariantForms_symPower (d : ℕ) :
    Module.finrank ℂ (Representation.symmetricInvariantForms (symPower d)) =
      if Even d then 1 else 0 := by
  have hirr : (symPower d).IsIrreducible := isIrreducible_symPower d
  have hle : Module.finrank ℂ (Representation.symmetricInvariantForms (symPower d)) ≤ 1 := by
    calc Module.finrank ℂ (Representation.symmetricInvariantForms (symPower d))
        ≤ Module.finrank ℂ (Representation.invariantForms (symPower d)) :=
          Submodule.finrank_mono (Representation.symmetricInvariantForms_le (symPower d))
      _ = 1 := finrank_invariantForms_symPower d
  by_cases hd : Even d
  · rw [ite_eq_left hd]
    obtain ⟨B, hB, hsymm, hnd⟩ :=
      (exists_isInvariantForm_isSymm_nondegenerate_symPower_iff d).mpr hd
    have hne : Representation.symmetricInvariantForms (symPower d) ≠ ⊥ := by
      intro hbot
      apply hB.nondegenerate_iff_ne_zero.mp hnd
      exact (Submodule.mem_bot ℂ).mp
        (hbot ▸ Representation.mem_symmetricInvariantForms.mpr ⟨hB, hsymm⟩)
    have hge := Submodule.one_le_finrank_iff.mpr hne
    omega
  · rw [ite_eq_right hd]
    have hbot : Representation.symmetricInvariantForms (symPower d) = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun B hBmem ↦ ?_
      obtain ⟨hB, hsymm⟩ := Representation.mem_symmetricInvariantForms.mp hBmem
      by_contra hB0
      exact hd ((exists_isInvariantForm_isSymm_nondegenerate_symPower_iff d).mp
        ⟨B, hB, hsymm, hB.nondegenerate hB0⟩)
    rw [hbot, finrank_bot]

@[simp]
theorem finrank_alternatingInvariantForms_symPower (d : ℕ) :
    Module.finrank ℂ (Representation.alternatingInvariantForms (symPower d)) =
      if Even d then 0 else 1 := by
  have hirr : (symPower d).IsIrreducible := isIrreducible_symPower d
  have hle : Module.finrank ℂ (Representation.alternatingInvariantForms (symPower d)) ≤ 1 := by
    calc Module.finrank ℂ (Representation.alternatingInvariantForms (symPower d))
        ≤ Module.finrank ℂ (Representation.invariantForms (symPower d)) :=
          Submodule.finrank_mono (Representation.alternatingInvariantForms_le (symPower d))
      _ = 1 := finrank_invariantForms_symPower d
  by_cases hd : Even d
  · rw [ite_eq_left hd]
    have hbot : Representation.alternatingInvariantForms (symPower d) = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun B hBmem ↦ ?_
      obtain ⟨hB, halt⟩ := Representation.mem_alternatingInvariantForms.mp hBmem
      by_contra hB0
      exact (Nat.not_odd_iff_even.mpr hd)
        ((exists_isInvariantForm_isAlt_nondegenerate_symPower_iff d).mp
          ⟨B, hB, halt, hB.nondegenerate hB0⟩)
    rw [hbot, finrank_bot]
  · rw [ite_eq_right hd]
    obtain ⟨B, hB, halt, hnd⟩ :=
      (exists_isInvariantForm_isAlt_nondegenerate_symPower_iff d).mpr (Nat.not_even_iff_odd.mp hd)
    have hne : Representation.alternatingInvariantForms (symPower d) ≠ ⊥ := by
      intro hbot
      apply hB.nondegenerate_iff_ne_zero.mp hnd
      exact (Submodule.mem_bot ℂ).mp
        (hbot ▸ Representation.mem_alternatingInvariantForms.mpr ⟨hB, halt⟩)
    have hge := Submodule.one_le_finrank_iff.mpr hne
    omega

end TauCeti.SU2
