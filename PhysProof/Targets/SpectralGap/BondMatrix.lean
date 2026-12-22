import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Logic.Equiv.Fin.Basic
import PhysProof.Targets.SpectralGap.BottomGap
import PhysProof.Targets.SpectralGap.GadgetSpectrum

/-! Bond Matrix — Matrices built from penalties and involutions, their spectrum and entries. -/

namespace PhysProof.SpectralGap

open Finset InnerProductSpace ComplexConjugate
open scoped ComplexOrder

section Matrix

variable {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} {Ω B : Type*}

theorem norm_sq_reindex [Fintype Ω] (enc : Ω ≃ Fin N) (v : EuclideanSpace ℂ (Fin N)) :
    ‖v‖ ^ 2 = ∑ s, ‖v (enc s)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← enc.sum_comp]

theorem inner_toEuclideanLin (v : EuclideanSpace ℂ (Fin N)) :
    ⟪v, Matrix.toEuclideanLin H v⟫_ℂ = ∑ i, conj (v i) * H.mulVec v i := by
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply, mul_comm]
  rfl

variable [DecidableEq Ω] [Fintype B] (enc : Ω ≃ Fin N) {pen : B → Ω → ℝ} {φ : B → Ω → Ω}

theorem mulVec_bonds
    (hent : ∀ s t, H (enc s) (enc t) = ∑ b, ((if s = t then (pen b s : ℂ) else 0) +
      ((if s = t then 1 else 0) - (if φ b s = t then 1 else 0)) / 2))
    (v : Fin N → ℂ) (s : Ω) :
    H.mulVec v (enc s) =
      ∑ b, ((pen b s : ℂ) * v (enc s) + (v (enc s) - v (enc (φ b s))) / 2) := by
  have : Fintype Ω := Fintype.ofEquiv _ enc.symm
  simp only [Matrix.mulVec, dotProduct]
  rw [← enc.sum_comp]
  simp_rw [hent, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp only [add_mul, sub_div, sub_mul, ite_div, zero_div, ite_mul, zero_mul, sum_add_distrib,
    sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]
  ring

theorem form_bonds [Fintype Ω]
    (hent : ∀ s t, H (enc s) (enc t) = ∑ b, ((if s = t then (pen b s : ℂ) else 0) +
      ((if s = t then 1 else 0) - (if φ b s = t then 1 else 0)) / 2))
    (hφ : ∀ b, Function.Involutive (φ b)) (v : Fin N → ℂ) :
    (∑ i, conj (v i) * H.mulVec v i).re = ∑ b, bondForm (pen b) (φ b) (fun s => v (enc s)) := by
  rw [← enc.sum_comp]
  simp_rw [mulVec_bonds enc hent, mul_sum]
  rw [sum_comm, Complex.re_sum]
  exact sum_congr rfl fun b _ => re_sum_bond_eq_bondForm (pen b) (hφ b) fun s => v (enc s)

theorem eigen_bonds
    (hent : ∀ s t, H (enc s) (enc t) = ∑ b, ((if s = t then (pen b s : ℂ) else 0) +
      ((if s = t then 1 else 0) - (if φ b s = t then 1 else 0)) / 2))
    {w : Ω → ℂ} {μ : ℝ}
    (hw : ∀ s, ∑ b, ((pen b s : ℂ) * w s + (w s - w (φ b s)) / 2) = (μ : ℂ) * w s) :
    H.mulVec (fun i => w (enc.symm i)) = (μ : ℂ) • fun i => w (enc.symm i) := by
  funext i
  obtain ⟨s, rfl⟩ := enc.surjective i
  rw [mulVec_bonds enc hent]
  simp only [Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul]
  exact hw s

theorem mem_spectrum_bonds
    (hent : ∀ s t, H (enc s) (enc t) = ∑ b, ((if s = t then (pen b s : ℂ) else 0) +
      ((if s = t then 1 else 0) - (if φ b s = t then 1 else 0)) / 2))
    {w : Ω → ℂ} (hne : w ≠ 0) {μ : ℝ}
    (hw : ∀ s, ∑ b, ((pen b s : ℂ) * w s + (w s - w (φ b s)) / 2) = (μ : ℂ) * w s) :
    μ ∈ spectrum ℝ H := by
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  have h0 : (u : Matrix (Fin N) (Fin N) ℂ).mulVec (fun i => w (enc.symm i)) = 0 := by
    rw [hu, Matrix.sub_mulVec, eigen_bonds enc hent hw, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
    rfl
  have h1 := congrArg (Matrix.mulVec (↑u⁻¹ : Matrix (Fin N) (Fin N) ℂ)) h0
  rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
  exact hne (funext fun s => by simpa using congrFun h1 (enc s))

theorem ground_bonds (hφ : ∀ b, Function.Involutive (φ b)) {ω : Ω}
    (hω : ∀ b, pen b ω = 0 ∧ φ b ω = ω) (s : Ω) :
    ∑ b, ((pen b s : ℂ) * (if s = ω then 1 else 0) +
      ((if s = ω then 1 else 0) - (if φ b s = ω then 1 else 0)) / 2) =
      ((0 : ℝ) : ℂ) * (if s = ω then 1 else 0) := by
  rw [Complex.ofReal_zero, zero_mul]
  refine sum_eq_zero fun b _ => ?_
  have h : φ b s = ω ↔ s = ω :=
    ⟨fun h => by rw [← hφ b s, h, (hω b).2], fun h => by rw [h, (hω b).2]⟩
  by_cases hs : s = ω
  · simp [hs, (hω b).1, (hω b).2]
  · simp [h, hs]

theorem posSemidef_bonds (hH : H.IsHermitian)
    (hent : ∀ s t, H (enc s) (enc t) = ∑ b, ((if s = t then (pen b s : ℂ) else 0) +
      ((if s = t then 1 else 0) - (if φ b s = t then 1 else 0)) / 2))
    (hφ : ∀ b, Function.Involutive (φ b)) (hpen : ∀ b s, 0 ≤ pen b s) : H.PosSemidef := by
  have : Fintype Ω := Fintype.ofEquiv _ enc.symm
  refine hH.posSemidef_iff_eigenvalues_nonneg.mpr fun i => ?_
  rw [hH.eigenvalues_eq]
  exact le_of_le_of_eq (sum_nonneg fun b _ => bondForm_nonneg (hpen b) (φ b) _)
    (form_bonds enc hent hφ _).symm

open scoped Matrix.Norms.L2Operator in
theorem norm_le_of_eigenvalues (hH : H.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, |hH.eigenvalues i| ≤ c) : ‖H‖ ≤ c := by
  rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal,
    pi_norm_le_iff_of_nonneg hc]
  exact fun i => (RCLike.norm_ofReal _).trans_le (h i)

open scoped Matrix.Norms.L2Operator in
theorem norm_bonds_le (hH : H.IsHermitian)
    (hent : ∀ s t, H (enc s) (enc t) = ∑ b, ((if s = t then (pen b s : ℂ) else 0) +
      ((if s = t then 1 else 0) - (if φ b s = t then 1 else 0)) / 2))
    (hφ : ∀ b, Function.Involutive (φ b)) (hpen : ∀ b s, 0 ≤ pen b s) {c : B → ℝ}
    (hc : ∀ b, 0 ≤ c b) (hle : ∀ b s, pen b s ≤ c b) : ‖H‖ ≤ ∑ b, (c b + 1) := by
  have : Fintype Ω := Fintype.ofEquiv _ enc.symm
  refine norm_le_of_eigenvalues hH (sum_nonneg fun b _ => by linarith [hc b]) fun i => ?_
  rw [abs_of_nonneg ((posSemidef_bonds enc hH hent hφ hpen).eigenvalues_nonneg i),
    hH.eigenvalues_eq]
  refine (form_bonds enc hent hφ _).trans_le ?_
  have h1 : ∑ s, ‖hH.eigenvectorBasis i (enc s)‖ ^ 2 = 1 := by
    rw [← norm_sq_reindex enc, hH.eigenvectorBasis.orthonormal.1 i, one_pow]
  refine sum_le_sum fun b _ => (bondForm_le (hle b) (hφ b) _).trans_eq ?_
  rw [h1, mul_one]

theorem isLeast_spectrum_bonds (hH : H.IsHermitian)
    (hent : ∀ s t, H (enc s) (enc t) = ∑ b, ((if s = t then (pen b s : ℂ) else 0) +
      ((if s = t then 1 else 0) - (if φ b s = t then 1 else 0)) / 2))
    (hφ : ∀ b, Function.Involutive (φ b)) (hpen : ∀ b s, 0 ≤ pen b s) {ω : Ω}
    (hω : ∀ b, pen b ω = 0 ∧ φ b ω = ω) : IsLeast (spectrum ℝ H) 0 := by
  refine ⟨mem_spectrum_bonds enc hent (fun h => ?_) (ground_bonds hφ hω), fun μ hμ => ?_⟩
  · simpa using congrFun h ω
  · rw [hH.spectrum_real_eq_range_eigenvalues] at hμ
    obtain ⟨i, rfl⟩ := hμ
    exact (posSemidef_bonds enc hH hent hφ hpen).eigenvalues_nonneg i

theorem matrix_gap_ge [Fintype Ω] (hH : H.IsHermitian)
    (hent : ∀ s t, H (enc s) (enc t) = ∑ b, ((if s = t then (pen b s : ℂ) else 0) +
      ((if s = t then 1 else 0) - (if φ b s = t then 1 else 0)) / 2))
    (hφ : ∀ b, Function.Involutive (φ b)) {ω : Ω} (hω : ∀ b, pen b ω = 0 ∧ φ b ω = ω) {δ : ℝ}
    (hδ : ∀ v : Ω → ℂ, v ω = 0 → δ * ∑ s, ‖v s‖ ^ 2 ≤ ∑ b, bondForm (pen b) (φ b) v)
    (hN : 2 ≤ N) (h₁ : N - 2 < Fintype.card (Fin N)) (h₀ : N - 1 < Fintype.card (Fin N)) :
    δ ≤ hH.eigenvalues₀ ⟨N - 2, h₁⟩ - hH.eigenvalues₀ ⟨N - 1, h₀⟩ := by
  have hker : Matrix.toEuclideanLin H
      (WithLp.toLp 2 fun i => if enc.symm i = ω then (1 : ℂ) else 0) = 0 := by
    ext i
    refine (congrFun (eigen_bonds enc hent (ground_bonds hφ hω)) i).trans ?_
    simp
  refine gap_ge_of_form (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) finrank_euclideanSpace
    (fun i => ?_) (fun h => ?_) (fun h => ?_) hker fun v hv => ?_
  · have := i.isLt
    rw [Fin.le_def]
    simp only [Fintype.card_fin] at this ⊢
    omega
  · have := congrArg Fin.val h
    simp only at this
    omega
  · have := congrFun (congrArg WithLp.ofLp h) (enc ω)
    simp at this
  · rw [inner_toEuclideanLin, form_bonds enc hent hφ, norm_sq_reindex enc]
    refine hδ _ ?_
    rw [PiLp.inner_apply, sum_eq_single (enc ω)] at hv
    · simpa using hv
    · intro i _ hi
      have : ¬ enc.symm i = ω := fun h => hi (by rw [← h, Equiv.apply_symm_apply])
      simp [this]
    · simp

end Matrix

section Entries

variable {C : Type*} {L d : ℕ}

open Classical in
noncomputable def pairEntry (w : C × C → ℚ) (f : C × C → C × C) (p p' : C × C) : ℚ :=
  (if p = p' then w p else 0) + ((if p = p' then 1 else 0) - (if f p = p' then 1 else 0)) / 2

theorem pairEntry_symm (w : C × C → ℚ) {f : C × C → C × C} (hf : Function.Involutive f)
    (p p' : C × C) : pairEntry w f p p' = pairEntry w f p' p := by
  have h : f p = p' ↔ f p' = p := hf.eq_iff.trans eq_comm
  unfold pairEntry
  by_cases hp : p = p'
  · subst hp; rfl
  · by_cases hf : f p = p'
    · simp [hp, Ne.symm hp, hf, h.mp hf]
    · simp [hp, Ne.symm hp, hf, mt h.mpr hf]

theorem pairEntry_congr {C' : Type*} {w : C × C → ℚ} {f : C × C → C × C} {w' : C' × C' → ℚ}
    {f' : C' × C' → C' × C'} {p q : C × C} {p' q' : C' × C'} (hw : w p = w' p')
    (h : p = q ↔ p' = q') (hf : f p = q ↔ f' p' = q') :
    pairEntry w f p q = pairEntry w' f' p' q' := by
  classical
  unfold pairEntry
  rw [if_congr h hw rfl, if_congr h rfl rfl, if_congr hf rfl rfl]

def onPair (f : C × C → C × C) (b : Bond L) (s : Site L → C) : Site L → C :=
  Function.update (Function.update s (bondSrc b) (f (s (bondSrc b), s (bondTgt b))).1)
    (bondTgt b) (f (s (bondSrc b), s (bondTgt b))).2

theorem onPair_other (f : C × C → C × C) {b : Bond L} (s : Site L → C) {i : Site L}
    (h₁ : i ≠ bondSrc b) (h₂ : i ≠ bondTgt b) : onPair f b s i = s i := by
  rw [onPair, Function.update_of_ne h₂, Function.update_of_ne h₁]

theorem onPair_ends (f : C × C → C × C) (hL : 2 ≤ L) (b : Bond L) (s : Site L → C) :
    (onPair f b s (bondSrc b), onPair f b s (bondTgt b)) = f (s (bondSrc b), s (bondTgt b)) := by
  rw [onPair, Function.update_of_ne (bondSrc_ne_bondTgt hL b), Function.update_self,
    Function.update_self]

theorem pair_ext {b : Bond L} {s t : Site L → C}
    (h : ∀ i, i ≠ bondSrc b → i ≠ bondTgt b → s i = t i)
    (he : (s (bondSrc b), s (bondTgt b)) = (t (bondSrc b), t (bondTgt b))) : s = t := by
  funext i
  by_cases h₁ : i = bondSrc b
  · rw [h₁]; exact congrArg Prod.fst he
  · by_cases h₂ : i = bondTgt b
    · rw [h₂]; exact congrArg Prod.snd he
    · exact h i h₁ h₂

theorem onPair_involutive {f : C × C → C × C} (hf : Function.Involutive f) (hL : 2 ≤ L)
    (b : Bond L) : Function.Involutive (onPair f b) := by
  intro s
  refine pair_ext (b := b) (fun i h₁ h₂ => ?_) ?_
  · rw [onPair_other f _ h₁ h₂, onPair_other f _ h₁ h₂]
  · rw [onPair_ends f hL, onPair_ends f hL, hf]

open Classical in
theorem pairEntry_config [DecidableEq (Site L → C)] (w : C × C → ℚ) (f : C × C → C × C)
    (hL : 2 ≤ L) (s t : Site L → C) (b : Bond L) :
    (if ∀ i, i ≠ bondSrc b → i ≠ bondTgt b → s i = t i then
      pairEntry w f (s (bondSrc b), s (bondTgt b)) (t (bondSrc b), t (bondTgt b)) else 0) =
      (if s = t then w (s (bondSrc b), s (bondTgt b)) else 0) +
        ((if s = t then 1 else 0) - (if onPair f b s = t then 1 else 0)) / 2 := by
  by_cases h : ∀ i, i ≠ bondSrc b → i ≠ bondTgt b → s i = t i
  · have h1 : (s (bondSrc b), s (bondTgt b)) = (t (bondSrc b), t (bondTgt b)) ↔ s = t :=
      ⟨pair_ext h, fun h' => by rw [h']⟩
    have h2 : f (s (bondSrc b), s (bondTgt b)) = (t (bondSrc b), t (bondTgt b)) ↔
        onPair f b s = t := by
      rw [← onPair_ends f hL b s]
      exact ⟨pair_ext fun i hi hi' => by rw [onPair_other f s hi hi', h i hi hi'],
        fun h' => by rw [h']⟩
    rw [ite_eq_left h]
    unfold pairEntry
    rw [if_congr h1 rfl rfl, if_congr h1 rfl rfl, if_congr h2 rfl rfl]
  · have h1 : ¬ s = t := fun h' => h fun i _ _ => by rw [h']
    have h2 : ¬ onPair f b s = t := fun h' => h fun i hi hi' => by
      rw [← onPair_other f s hi hi', h']
    rw [ite_eq_right h, ite_eq_right h1, ite_eq_right h1, ite_eq_right h2]
    norm_num

def siteIndex (L : ℕ) [NeZero L] : Site L ≃ Fin (L * L) :=
  ((ZMod.finEquiv L).toEquiv.symm.prodCongr (ZMod.finEquiv L).toEquiv.symm).trans finProdFinEquiv

theorem siteIndex_val [NeZero L] (p : Site L) :
    (siteIndex L p).val = p.1.val * L + p.2.val := by
  have h : ∀ x : ZMod L, ((ZMod.finEquiv L).symm x).val = x.val := by
    intro x
    cases L with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ n => rfl
  change ((ZMod.finEquiv L).symm p.2).val + L * ((ZMod.finEquiv L).symm p.1).val = _
  rw [h, h]
  ring

noncomputable def configIndex (e : C ≃ Fin d) (L : ℕ) [NeZero L] :
    (Site L → C) ≃ Fin (d ^ (L * L)) :=
  ((siteIndex L).arrowCongr e).trans finFunctionFinEquiv

theorem configIndex_digit [NeZero L] (e : C ≃ Fin d) (s : Site L → C) (i : Site L) :
    (configIndex e L s).val / d ^ (siteIndex L i).val % d = (e (s i)).val := by
  have h := congrFun (finFunctionFinEquiv.symm_apply_apply ((siteIndex L).arrowCongr e s))
    (siteIndex L i)
  have h2 : (siteIndex L).arrowCongr e s (siteIndex L i) = e (s i) := by
    simp [Equiv.arrowCongr]
  rw [h2] at h
  exact congrArg Fin.val h

theorem agree_iff [NeZero L] (e : C ≃ Fin d) (s t : Site L → C) (b : Bond L) :
    (∀ k : Fin (L * L), k ≠ siteIndex L (bondSrc b) → k ≠ siteIndex L (bondTgt b) →
      (configIndex e L s).val / d ^ k.val % d = (configIndex e L t).val / d ^ k.val % d) ↔
      ∀ i, i ≠ bondSrc b → i ≠ bondTgt b → s i = t i := by
  constructor
  · intro h i h1 h2
    have := h (siteIndex L i) (fun h => h1 ((siteIndex L).injective h))
      (fun h => h2 ((siteIndex L).injective h))
    rw [configIndex_digit, configIndex_digit] at this
    exact e.injective (Fin.ext this)
  · intro h k h1 h2
    obtain ⟨i, rfl⟩ := (siteIndex L).surjective k
    rw [configIndex_digit, configIndex_digit,
      h i (fun h => h1 (by rw [h])) (fun h => h2 (by rw [h]))]

end Entries

end PhysProof.SpectralGap

assert_pure_kernel PhysProof.SpectralGap.mem_spectrum_bonds
assert_pure_kernel PhysProof.SpectralGap.norm_bonds_le
assert_pure_kernel PhysProof.SpectralGap.isLeast_spectrum_bonds
assert_pure_kernel PhysProof.SpectralGap.matrix_gap_ge
assert_pure_kernel PhysProof.SpectralGap.pairEntry_config
