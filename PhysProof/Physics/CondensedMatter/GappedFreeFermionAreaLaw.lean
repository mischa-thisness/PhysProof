import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import PhysProof.Physics.CondensedMatter.TightBinding
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel

/-! Gapped Free-Fermion Area Law for Tr h(P_A) — Bilateral cut bounds, uniform Combes-Thomas decay, and model-dependent Tr h(P_A) <= C*|dA| (no universal 1/4; Tr h(P_A) functional only; fails without gap). -/

noncomputable section

open scoped BigOperators Matrix ComplexConjugate

namespace PhysProof.Physics.CondensedMatter.GappedFreeFermionAreaLaw

section BinaryLogFunctional

def binaryLogFun (x : ℝ) : ℝ :=
  Real.negMulLog x + Real.negMulLog (1 - x)

theorem binaryLogFun_symm (x : ℝ) : binaryLogFun (1 - x) = binaryLogFun x := by
  unfold binaryLogFun
  rw [sub_sub_cancel, add_comm]

theorem binaryLogFun_zero : binaryLogFun 0 = 0 := by
  simp [binaryLogFun]

theorem binaryLogFun_one : binaryLogFun 1 = 0 := by
  simp [binaryLogFun]

theorem binaryLogFun_half : binaryLogFun (1 / 2) = Real.log 2 := by
  unfold binaryLogFun Real.negMulLog
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, one_div, Real.log_inv]
  ring

theorem binaryLogFun_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ binaryLogFun x := by
  unfold binaryLogFun
  exact add_nonneg (Real.negMulLog_nonneg hx0 hx1)
    (Real.negMulLog_nonneg (by linarith) (by linarith))

theorem four_mul_log_two_mul_le_binaryLogFun {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    4 * Real.log 2 * (x * (1 - x)) ≤ binaryLogFun x := by
  sorry

theorem binaryLogFun_le_two_mul_log_two_mul_sqrt {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    binaryLogFun x ≤ 2 * Real.log 2 * Real.sqrt (x * (1 - x)) := by
  sorry

def IsOrthogonalProj {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℂ) : Prop :=
  P.IsHermitian ∧ P * P = P

def principalBlock {V : Type*} (P : Matrix V V ℂ) (A : Finset V) :
    Matrix A A ℂ :=
  P.submatrix Subtype.val Subtype.val

theorem principalBlock_isHermitian {V : Type*} {P : Matrix V V ℂ}
    (hP : P.IsHermitian) (A : Finset V) :
    (principalBlock P A).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, principalBlock, Matrix.submatrix_apply]
  exact congrFun₂ hP i.val j.val

def fermiTraceFunctional {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℂ) (A : Finset V) : ℝ :=
  (Matrix.trace (cfc binaryLogFun (principalBlock P A))).re

theorem fermiTraceFunctional_eq_sum_eigenvalues
    {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℂ) (hP : P.IsHermitian) (A : Finset V) :
    fermiTraceFunctional P A =
      ∑ i : A, binaryLogFun ((principalBlock_isHermitian hP A).eigenvalues i) := by
  unfold fermiTraceFunctional
  rw [(principalBlock_isHermitian hP A).trace_cfc binaryLogFun, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _

theorem principalBlock_eigenvalues_mem_Icc
    {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℂ) (hP : IsOrthogonalProj P) (A : Finset V) (i : A) :
    0 ≤ (principalBlock_isHermitian hP.1 A).eigenvalues i ∧
    (principalBlock_isHermitian hP.1 A).eigenvalues i ≤ 1 := by
  sorry

theorem fermiTraceFunctional_nonneg
    {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℂ) (hP : IsOrthogonalProj P) (A : Finset V) :
    0 ≤ fermiTraceFunctional P A := by
  rw [fermiTraceFunctional_eq_sum_eigenvalues P hP.1 A]
  exact Finset.sum_nonneg fun i _ =>
    binaryLogFun_nonneg (principalBlock_eigenvalues_mem_Icc P hP A i).1
      (principalBlock_eigenvalues_mem_Icc P hP A i).2

theorem fermiTraceFunctional_bilateral_bounds
    {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℂ) (hP : IsOrthogonalProj P) (A : Finset V) :
    4 * Real.log 2 * ∑ x ∈ A, ∑ y ∈ Aᶜ, ‖P x y‖ ^ 2 ≤ fermiTraceFunctional P A ∧
    fermiTraceFunctional P A ≤ 2 * Real.log 2 * ∑ x ∈ A, ∑ y ∈ Aᶜ, ‖P x y‖ := by
  sorry

def halfProj2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun _ _ => (1 / 2 : ℂ)

theorem bilateral_bounds_sharp_witness :
    IsOrthogonalProj halfProj2 ∧
    let A : Finset (Fin 2) := {0}
    4 * Real.log 2 * ∑ x ∈ A, ∑ y ∈ Aᶜ, ‖halfProj2 x y‖ ^ 2 = Real.log 2 ∧
    fermiTraceFunctional halfProj2 A = Real.log 2 ∧
    2 * Real.log 2 * ∑ x ∈ A, ∑ y ∈ Aᶜ, ‖halfProj2 x y‖ = Real.log 2 := by
  sorry

end BinaryLogFunctional

section CombesThomasDecay

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure SiteMetric (V : Type*) where
  dist : V → V → ℝ
  nonneg : ∀ x y : V, 0 ≤ dist x y
  self_eq_zero : ∀ x : V, dist x x = 0
  symm : ∀ x y : V, dist x y = dist y x
  triangle : ∀ x y z : V, dist x z ≤ dist x y + dist y z

def fermiProj {V : Type*} [Fintype V] [DecidableEq V]
    (H : Matrix V V ℂ) (μ : ℝ) : Matrix V V ℂ :=
  cfc ((Set.Iic μ).indicator (1 : ℝ → ℝ)) H

theorem fermiProj_isOrthogonalProj
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : Matrix V V ℂ) (hH : H.IsHermitian) (μ : ℝ) :
    IsOrthogonalProj (fermiProj H μ) := by
  sorry

def combesThomasDecayRate (R M_hop g : ℝ) : ℝ :=
  Real.log (1 + g / (4 * M_hop)) / R

theorem combesThomasDecayRate_pos {R M_hop g : ℝ}
    (hR : 0 < R) (hM : 0 < M_hop) (hg : 0 < g) :
    0 < combesThomasDecayRate R M_hop g := by
  unfold combesThomasDecayRate
  exact div_pos (Real.log_pos (lt_add_of_pos_right 1 (by positivity))) hR

theorem combesThomas_fermiProj_decay
    {V : Type*} [Fintype V] [DecidableEq V]
    (dm : SiteMetric V) (H : Matrix V V ℂ) (hH : H.IsHermitian)
    (μ g R M_hop α : ℝ)
    (hg : 0 < g) (hα : 0 ≤ α)
    (hgap : ∀ i : V, g / 2 ≤ |hH.eigenvalues i - μ|)
    (hrange : ∀ x y : V, R < dm.dist x y → H x y = 0)
    (hhop : ∀ x : V, ∑ y ∈ Finset.univ.erase x, ‖H x y‖ ≤ M_hop)
    (hα_small : (Real.exp (α * R) - 1) * M_hop ≤ g / 4)
    (x y : V) :
    ‖fermiProj H μ x y‖ ≤ (3 / 2 : ℝ) * Real.exp (-α * dm.dist x y) := by
  sorry

theorem combesThomas_fermiProj_decay_explicit
    {V : Type*} [Fintype V] [DecidableEq V]
    (dm : SiteMetric V) (H : Matrix V V ℂ) (hH : H.IsHermitian)
    (μ g R M_hop : ℝ)
    (hg : 0 < g) (hR : 0 < R) (hM : 0 < M_hop)
    (hgap : ∀ i : V, g / 2 ≤ |hH.eigenvalues i - μ|)
    (hrange : ∀ x y : V, R < dm.dist x y → H x y = 0)
    (hhop : ∀ x : V, ∑ y ∈ Finset.univ.erase x, ‖H x y‖ ≤ M_hop) :
    0 < combesThomasDecayRate R M_hop g ∧
    ∀ x y : V,
      ‖fermiProj H μ x y‖ ≤
        (3 / 2 : ℝ) * Real.exp (-(combesThomasDecayRate R M_hop g) * dm.dist x y) := by
  sorry

end CombesThomasDecay

section BoxAreaLaw

def innerBoundary {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (A : Finset V) : Finset V := by
  classical
  exact A.filter fun u => ∃ v ∈ Aᶜ, adj u v

theorem fermiTraceFunctional_area_law_of_decay
    {V : Type*} [Fintype V] [DecidableEq V]
    (dm : SiteMetric V) (adj : V → V → Prop)
    (P : Matrix V V ℂ) (hP : IsOrthogonalProj P) (A : Finset V)
    (C₀ α K : ℝ) (hC₀ : 0 ≤ C₀) (hα : 0 ≤ α)
    (hdecay : ∀ x y : V, ‖P x y‖ ≤ C₀ * Real.exp (-α * dm.dist x y))
    (hcross : ∀ x ∈ A, ∀ y ∈ Aᶜ,
      ∃ u ∈ innerBoundary adj A, dm.dist x u + dm.dist u y ≤ dm.dist x y)
    (hsum : ∀ u : V, ∑ z : V, Real.exp (-α * dm.dist u z) ≤ K) :
    fermiTraceFunctional P A ≤
      2 * Real.log 2 * C₀ * K ^ 2 * ((innerBoundary adj A).card : ℝ) := by
  sorry

abbrev Box {d : ℕ} (L : Fin d → ℕ) :=
  ∀ k : Fin d, Fin (L k)

def boxDist {d : ℕ} (L : Fin d → ℕ) : SiteMetric (Box L) where
  dist := fun x y => ∑ k : Fin d, |((x k).val : ℝ) - ((y k).val : ℝ)|
  nonneg := fun x y => Finset.sum_nonneg fun k _ => abs_nonneg _
  self_eq_zero := fun x => Finset.sum_eq_zero fun k _ => by simp
  symm := fun x y => Finset.sum_congr rfl fun k _ => abs_sub_comm _ _
  triangle := fun x y z => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => abs_sub_le _ _ _

def boxAdj {d : ℕ} (L : Fin d → ℕ) (x y : Box L) : Prop :=
  (boxDist L).dist x y = 1

def oneDimExpSumBound (α : ℝ) : ℝ :=
  (1 + Real.exp (-α)) / (1 - Real.exp (-α))

def boxAreaLawConst (d : ℕ) (R M_hop g : ℝ) : ℝ :=
  3 * Real.log 2 * (oneDimExpSumBound (combesThomasDecayRate R M_hop g)) ^ (2 * d)

theorem oneDimExpSumBound_pos {α : ℝ} (hα : 0 < α) :
    0 < oneDimExpSumBound α := by
  unfold oneDimExpSumBound
  have hlt : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  exact div_pos (by positivity) (sub_pos.mpr hlt)

theorem boxAreaLawConst_pos (d : ℕ) {R M_hop g : ℝ}
    (hR : 0 < R) (hM : 0 < M_hop) (hg : 0 < g) :
    0 < boxAreaLawConst d R M_hop g := by
  unfold boxAreaLawConst
  have hα : 0 < combesThomasDecayRate R M_hop g := combesThomasDecayRate_pos hR hM hg
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : 0 < oneDimExpSumBound (combesThomasDecayRate R M_hop g) :=
    oneDimExpSumBound_pos hα
  positivity

theorem box_boundary_crossing {d : ℕ} (L : Fin d → ℕ) (A : Finset (Box L))
    {x y : Box L} (hx : x ∈ A) (hy : y ∈ Aᶜ) :
    ∃ u ∈ innerBoundary (boxAdj L) A,
      (boxDist L).dist x u + (boxDist L).dist u y ≤ (boxDist L).dist x y := by
  sorry

theorem box_exp_sum_le {d : ℕ} (L : Fin d → ℕ) {α : ℝ} (hα : 0 < α) (u : Box L) :
    ∑ z : Box L, Real.exp (-α * (boxDist L).dist u z) ≤ oneDimExpSumBound α ^ d := by
  sorry

theorem gapped_free_fermion_box_area_law
    {d : ℕ} (L : Fin d → ℕ)
    (H : Matrix (Box L) (Box L) ℂ) (hH : H.IsHermitian)
    (μ g R M_hop : ℝ)
    (hg : 0 < g) (hR : 0 < R) (hM : 0 < M_hop)
    (hgap : ∀ i : Box L, g / 2 ≤ |hH.eigenvalues i - μ|)
    (hrange : ∀ x y : Box L, R < (boxDist L).dist x y → H x y = 0)
    (hhop : ∀ x : Box L, ∑ y ∈ Finset.univ.erase x, ‖H x y‖ ≤ M_hop)
    (A : Finset (Box L)) :
    fermiTraceFunctional (fermiProj H μ) A ≤
      boxAreaLawConst d R M_hop g * ((innerBoundary (boxAdj L) A).card : ℝ) := by
  sorry

theorem gapped_free_fermion_box_area_law_uniform
    (d : ℕ) (g R M_hop : ℝ) (hg : 0 < g) (hR : 0 < R) (hM : 0 < M_hop) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : Fin d → ℕ) (H : Matrix (Box L) (Box L) ℂ) (hH : H.IsHermitian) (μ : ℝ),
        (∀ i : Box L, g / 2 ≤ |hH.eigenvalues i - μ|) →
        (∀ x y : Box L, R < (boxDist L).dist x y → H x y = 0) →
        (∀ x : Box L, ∑ y ∈ Finset.univ.erase x, ‖H x y‖ ≤ M_hop) →
        ∀ A : Finset (Box L),
          fermiTraceFunctional (fermiProj H μ) A ≤
            C * ((innerBoundary (boxAdj L) A).card : ℝ) := by
  sorry

end BoxAreaLaw

section ConcreteGappedWitnesses

def chainDist (n : ℕ) : SiteMetric (Fin n) where
  dist := fun i j => |(i.val : ℝ) - (j.val : ℝ)|
  nonneg := fun _ _ => abs_nonneg _
  self_eq_zero := fun _ => by simp
  symm := fun _ _ => abs_sub_comm _ _
  triangle := fun _ _ _ => abs_sub_le _ _ _

def chainAdj (n : ℕ) (i j : Fin n) : Prop :=
  (chainDist n).dist i j = 1

theorem sshModel_spectral_gap (N : ℕ) (t1 t2 : ℝ) (ht : |t2| < |t1|)
    (i : Fin (2 * N)) :
    |t1| - |t2| ≤ |(PhysProof.sshModel N t1 t2).matrix_isHermitian.eigenvalues i| := by
  sorry

theorem sshModel_finite_range (N : ℕ) (t1 t2 : ℝ) (i j : Fin (2 * N))
    (h : (1 : ℝ) < (chainDist (2 * N)).dist i j) :
    (PhysProof.sshModel N t1 t2).toMatrix i j = 0 := by
  sorry

theorem sshModel_hopping_bound (N : ℕ) (t1 t2 : ℝ) (i : Fin (2 * N)) :
    ∑ j ∈ Finset.univ.erase i, ‖(PhysProof.sshModel N t1 t2).toMatrix i j‖ ≤ |t1| + |t2| := by
  sorry

theorem sshModel_uniform_area_law
    (t1 t2 : ℝ) (ht : |t2| < |t1|) (N : ℕ) (A : Finset (Fin (2 * N))) :
    fermiTraceFunctional (fermiProj (PhysProof.sshModel N t1 t2).toMatrix 0) A ≤
      boxAreaLawConst 1 1 (|t1| + |t2|) (2 * (|t1| - |t2|)) *
        ((innerBoundary (chainAdj (2 * N)) A).card : ℝ) := by
  sorry

theorem sshModel_two_one_nontrivial_witness :
    let H := (PhysProof.sshModel 2 2 1).toMatrix
    let A : Finset (Fin (2 * 2)) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    (∀ i : Fin (2 * 2), 1 ≤ |(PhysProof.sshModel 2 2 1).matrix_isHermitian.eigenvalues i|) ∧
    (innerBoundary (chainAdj (2 * 2)) A).card = 1 ∧
    0 < fermiTraceFunctional (fermiProj H 0) A ∧
    fermiTraceFunctional (fermiProj H 0) A ≤ boxAreaLawConst 1 1 3 2 * 1 := by
  sorry

open Classical in
def staggeredGridHam (L₁ L₂ : ℕ) (m t : ℝ) :
    Matrix (Box ![L₁, L₂]) (Box ![L₁, L₂]) ℂ :=
  Matrix.of fun x y =>
    (if x = y then
      ((if ((x 0).val + (x 1).val) % 2 = 0 then m else -m : ℝ) : ℂ)
    else 0) +
    (if boxAdj ![L₁, L₂] x y then (t : ℂ) else 0)

theorem staggeredGridHam_isHermitian (L₁ L₂ : ℕ) (m t : ℝ) :
    (staggeredGridHam L₁ L₂ m t).IsHermitian := by
  classical
  ext x y
  simp only [Matrix.conjTranspose_apply, staggeredGridHam, Matrix.of_apply, star_add]
  congr 1
  · by_cases hxy : y = x
    · subst hxy
      simp only [ite_true]
      split_ifs <;> simp [Complex.conj_ofReal]
    · simp [hxy, Ne.symm hxy]
  · have hsymm : boxAdj ![L₁, L₂] y x ↔ boxAdj ![L₁, L₂] x y := by
      unfold boxAdj
      rw [(boxDist ![L₁, L₂]).symm]
    by_cases hadj : boxAdj ![L₁, L₂] x y
    · simp [hadj, hsymm.mpr hadj, Complex.conj_ofReal]
    · simp [hadj, show ¬ boxAdj ![L₁, L₂] y x from fun h => hadj (hsymm.mp h)]

theorem staggeredGridHam_spectral_gap (L₁ L₂ : ℕ) (m t : ℝ)
    (hmt : 4 * |t| < m) (i : Box ![L₁, L₂]) :
    m - 4 * |t| ≤ |(staggeredGridHam_isHermitian L₁ L₂ m t).eigenvalues i| := by
  sorry

theorem staggeredGridHam_uniform_area_law
    (m t : ℝ) (ht : t ≠ 0) (hmt : 4 * |t| < m)
    (L₁ L₂ : ℕ) (A : Finset (Box ![L₁, L₂])) :
    fermiTraceFunctional (fermiProj (staggeredGridHam L₁ L₂ m t) 0) A ≤
      boxAreaLawConst 2 1 (4 * |t|) (2 * (m - 4 * |t|)) *
        ((innerBoundary (boxAdj ![L₁, L₂]) A).card : ℝ) := by
  sorry

def origin2x2 : Box ![2, 2] :=
  fun k => ⟨0, by fin_cases k <;> simp⟩

theorem staggeredGridHam_2x2_nontrivial_witness :
    let H := staggeredGridHam 2 2 5 1
    let A : Finset (Box ![2, 2]) := {origin2x2}
    (∀ i : Box ![2, 2], 1 ≤ |(staggeredGridHam_isHermitian 2 2 5 1).eigenvalues i|) ∧
    (innerBoundary (boxAdj ![2, 2]) A).card = 1 ∧
    0 < fermiTraceFunctional (fermiProj H 0) A ∧
    fermiTraceFunctional (fermiProj H 0) A ≤ boxAreaLawConst 2 1 4 2 * 1 := by
  sorry

end ConcreteGappedWitnesses

section GaplessControl

def natDiff (a b : ℕ) : ℕ :=
  if a ≤ b then b - a else a - b

def ringDistNat (N : ℕ) (i j : Fin N) : ℕ :=
  min (natDiff i.val j.val) (N - natDiff i.val j.val)

private lemma ringDistNat_self (N : ℕ) (i : Fin N) :
    ringDistNat N i i = 0 := by
  unfold ringDistNat natDiff
  split_ifs <;> omega

private lemma ringDistNat_symm (N : ℕ) (i j : Fin N) :
    ringDistNat N i j = ringDistNat N j i := by
  unfold ringDistNat natDiff
  split_ifs <;> omega

private lemma ringDistNat_triangle (N : ℕ) (i j k : Fin N) :
    ringDistNat N i k ≤ ringDistNat N i j + ringDistNat N j k := by
  unfold ringDistNat natDiff
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  split_ifs <;> omega

def ringDist (N : ℕ) : SiteMetric (Fin N) where
  dist := fun i j => (ringDistNat N i j : ℝ)
  nonneg := fun _ _ => Nat.cast_nonneg _
  self_eq_zero := fun i => by rw [ringDistNat_self, Nat.cast_zero]
  symm := fun i j => by rw [ringDistNat_symm]
  triangle := fun i j k => by
    exact_mod_cast ringDistNat_triangle N i j k

def ringAdj (N : ℕ) (i j : Fin N) : Prop :=
  (ringDist N).dist i j = 1

open Classical in
def gaplessRingHam (L : ℕ) : Matrix (Fin (4 * L + 2)) (Fin (4 * L + 2)) ℂ :=
  Matrix.of fun i j => if ringAdj (4 * L + 2) i j then (-1 : ℂ) else 0

theorem gaplessRingHam_isHermitian (L : ℕ) :
    (gaplessRingHam L).IsHermitian := by
  classical
  ext i j
  simp only [Matrix.conjTranspose_apply, gaplessRingHam, Matrix.of_apply]
  have hsymm : ringAdj (4 * L + 2) j i ↔ ringAdj (4 * L + 2) i j := by
    unfold ringAdj
    rw [(ringDist (4 * L + 2)).symm]
  by_cases hadj : ringAdj (4 * L + 2) i j
  · simp [hadj, hsymm.mpr hadj]
  · simp [hadj, show ¬ ringAdj (4 * L + 2) j i from fun h => hadj (hsymm.mp h)]

theorem gaplessRingHam_finite_range (L : ℕ) (i j : Fin (4 * L + 2))
    (h : (1 : ℝ) < (ringDist (4 * L + 2)).dist i j) :
    gaplessRingHam L i j = 0 := by
  classical
  simp only [gaplessRingHam, Matrix.of_apply, ringAdj]
  exact ite_eq_right_iff.mpr fun heq => absurd heq (ne_of_gt h)

theorem gaplessRingHam_hopping_bound (L : ℕ) (i : Fin (4 * L + 2)) :
    ∑ j ∈ Finset.univ.erase i, ‖gaplessRingHam L i j‖ ≤ 2 := by
  sorry

theorem gaplessRingHam_gap_vanishes (ε : ℝ) (hε : 0 < ε) :
    ∃ (L : ℕ) (i : Fin (4 * L + 2)),
      1 ≤ L ∧ |(gaplessRingHam_isHermitian L).eigenvalues i| < ε := by
  sorry

def ringInterval (L : ℕ) : Finset (Fin (4 * L + 2)) :=
  Finset.univ.filter fun i => i.val < L

def oddHarmonicSum (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range n, (1 : ℝ) / (2 * (m : ℝ) + 1)

theorem ringInterval_boundary_card_le_two (L : ℕ) :
    (innerBoundary (ringAdj (4 * L + 2)) (ringInterval L)).card ≤ 2 := by
  sorry

theorem gapless_ring_log_lower_bound (L : ℕ) (hL : 1 ≤ L) :
    (4 * Real.log 2 / Real.pi ^ 2) * oddHarmonicSum ((L + 1) / 2) ≤
      fermiTraceFunctional (fermiProj (gaplessRingHam L) 0) (ringInterval L) := by
  sorry

theorem gapless_ring_no_uniform_area_law :
    ¬ ∃ C : ℝ, ∀ (L : ℕ), 1 ≤ L →
      fermiTraceFunctional (fermiProj (gaplessRingHam L) 0) (ringInterval L) ≤
        C * ((innerBoundary (ringAdj (4 * L + 2)) (ringInterval L)).card : ℝ) := by
  sorry

end GaplessControl

assert_pure_kernel binaryLogFun
assert_pure_kernel binaryLogFun_symm
assert_pure_kernel binaryLogFun_zero
assert_pure_kernel binaryLogFun_one
assert_pure_kernel binaryLogFun_half
assert_pure_kernel binaryLogFun_nonneg
assert_pure_kernel IsOrthogonalProj
assert_pure_kernel principalBlock
assert_pure_kernel principalBlock_isHermitian
assert_pure_kernel fermiTraceFunctional
assert_pure_kernel fermiTraceFunctional_eq_sum_eigenvalues
assert_pure_kernel halfProj2
assert_pure_kernel SiteMetric
assert_pure_kernel fermiProj
assert_pure_kernel combesThomasDecayRate
assert_pure_kernel combesThomasDecayRate_pos
assert_pure_kernel innerBoundary
assert_pure_kernel Box
assert_pure_kernel boxDist
assert_pure_kernel boxAdj
assert_pure_kernel oneDimExpSumBound
assert_pure_kernel boxAreaLawConst
assert_pure_kernel oneDimExpSumBound_pos
assert_pure_kernel boxAreaLawConst_pos
assert_pure_kernel chainDist
assert_pure_kernel chainAdj
assert_pure_kernel staggeredGridHam
assert_pure_kernel staggeredGridHam_isHermitian
assert_pure_kernel origin2x2
assert_pure_kernel natDiff
assert_pure_kernel ringDistNat
assert_pure_kernel ringDist
assert_pure_kernel ringAdj
assert_pure_kernel gaplessRingHam
assert_pure_kernel gaplessRingHam_isHermitian
assert_pure_kernel gaplessRingHam_finite_range
assert_pure_kernel ringInterval
assert_pure_kernel oddHarmonicSum

end PhysProof.Physics.CondensedMatter.GappedFreeFermionAreaLaw
