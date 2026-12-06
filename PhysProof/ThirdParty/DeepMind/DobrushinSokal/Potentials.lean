/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (see LICENSES/Apache-2.0.txt).
Ported from google-deepmind/formal-papers-2026 at commit 18792c65c1a00793f457747d168fb4eef3dd5513
(arxiv/2606.29404/Papers/arxiv_2606_29404/Potentials.lean).
Modifications: rewrote `PaperLib.*` / `Papers.*` imports to `PhysProof.ThirdParty.DeepMind.*`
(retained Lean 4.36 `module` headers verbatim).
-/

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Philipp Neumann, "A Multi-Body
   Dobrushin-Sokal Criterion -- Part II", arXiv:2606.29404 (v1),
   https://arxiv.org/abs/2606.29404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PhysProof.ThirdParty.DeepMind.DobrushinSokal.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Interaction Potentials, Correlations, Dobrushin-Sokal Products, and Polymer Gas — This module defines multi-body interaction potentials, conditional and unconditional Mayer. -/

public section

namespace Papers.arxiv_2606_29404

open scoped ENNReal NNReal

abbrev Potential (X : Type*) : Type _ :=
  (X →₀ ℕ) → WithTop ℂ

noncomputable def expNeg : WithTop ℂ → ℂ
  | ⊤ => 0
  | (c : ℂ) => Complex.exp (-c)

@[simp]
lemma expNeg_top : expNeg ⊤ = 0 := by
  unfold expNeg; rfl

@[simp]
lemma expNeg_coe (c : ℂ) : expNeg (c : WithTop ℂ) = Complex.exp (-c) := by
  unfold expNeg; rfl

@[simp]
lemma expNeg_zero : expNeg (0 : WithTop ℂ) = 1 := by
  rw [← WithTop.coe_zero, expNeg_coe, neg_zero, Complex.exp_zero]

lemma expNeg_add (a b : WithTop ℂ) : expNeg (a + b) = expNeg a * expNeg b := by
  cases a with
  | top => simp
  | coe ca =>
    cases b with
    | top => simp
    | coe cb =>
      rw [← WithTop.coe_add, expNeg_coe, expNeg_coe, expNeg_coe, neg_add, Complex.exp_add]

lemma expNeg_nsmul (k : ℕ) (a : WithTop ℂ) : expNeg (k • a) = expNeg a ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, expNeg_add, ih, pow_succ]

lemma expNeg_sum {ι : Type*} (s : Finset ι) (f : ι → WithTop ℂ) :
    expNeg (∑ i ∈ s, f i) = ∏ i ∈ s, expNeg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, expNeg_add, ih, Finset.prod_insert hi]

noncomputable def mayerFun {X : Type*} (V : Potential X) (n : X →₀ ℕ) : ℂ :=
  expNeg (V n) - 1

lemma mayerFun_apply {X : Type*} (V : Potential X) (n : X →₀ ℕ) :
    mayerFun V n = expNeg (V n) - 1 := by
  unfold mayerFun; rfl

@[simp]
lemma one_add_mayerFun {X : Type*} (V : Potential X) (n : X →₀ ℕ) :
    1 + mayerFun V n = expNeg (V n) := by
  rw [mayerFun_apply, add_sub_cancel]

noncomputable def condPotential {X : Type*} (V : Potential X) (n b : X →₀ ℕ) : WithTop ℂ :=
  ∑ cd ∈ poissonAntidiag b, multiChoose b cd.1 • V (n + cd.1)

lemma condPotential_apply {X : Type*} (V : Potential X) (n b : X →₀ ℕ) :
    condPotential V n b = ∑ cd ∈ poissonAntidiag b, multiChoose b cd.1 • V (n + cd.1) := by
  unfold condPotential; rfl

@[simp]
lemma condPotential_zero_right {X : Type*} (V : Potential X) (n : X →₀ ℕ) :
    condPotential V n 0 = V n := by
  simp [condPotential]

noncomputable def condMayerFun {X : Type*} (V : Potential X) (n b : X →₀ ℕ) : ℂ :=
  expNeg (condPotential V n b) - 1

lemma condMayerFun_apply {X : Type*} (V : Potential X) (n b : X →₀ ℕ) :
    condMayerFun V n b = expNeg (condPotential V n b) - 1 := by
  unfold condMayerFun; rfl

@[simp]
lemma condMayerFun_zero_right {X : Type*} (V : Potential X) (n : X →₀ ℕ) :
    condMayerFun V n 0 = mayerFun V n := by
  simp [condMayerFun_apply, mayerFun_apply]

@[simp]
lemma one_add_condMayerFun {X : Type*} (V : Potential X) (n b : X →₀ ℕ) :
    1 + condMayerFun V n b = expNeg (condPotential V n b) := by
  rw [condMayerFun_apply, add_sub_cancel]

noncomputable def condBoltzmann {X : Type*} (V : Potential X) (n b : X →₀ ℕ) : ℂ :=
  expNeg (∑ kl ∈ @Finset.filter _ (fun p : (X →₀ ℕ) × (X →₀ ℕ) ↦ p.1 ≠ 0)
    (Classical.decPred _) (poissonAntidiag n), multiChoose n kl.1 • condPotential V kl.1 b)

lemma condBoltzmann_apply {X : Type*} (V : Potential X) (n b : X →₀ ℕ) :
    condBoltzmann V n b =
      expNeg (∑ kl ∈ @Finset.filter _ (fun p : (X →₀ ℕ) × (X →₀ ℕ) ↦ p.1 ≠ 0)
        (Classical.decPred _) (poissonAntidiag n),
        multiChoose n kl.1 • condPotential V kl.1 b) := by
  unfold condBoltzmann; rfl

@[simp]
lemma condBoltzmann_zero_left {X : Type*} (V : Potential X) (b : X →₀ ℕ) :
    condBoltzmann V 0 b = 1 := by
  classical
  rw [condBoltzmann_apply, poissonAntidiag_zero]
  have hemp :
      @Finset.filter _ (fun p : (X →₀ ℕ) × (X →₀ ℕ) ↦ p.1 ≠ 0)
        (Classical.decPred _) {(0, 0)} = ∅ := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq, ne_eq,
      Finset.notMem_empty, iff_false, not_and, not_not]
    exact And.left
  rw [hemp, Finset.sum_empty, expNeg_zero]

noncomputable def boltzmannFactor {X : Type*} (V : Potential X) (n : X →₀ ℕ) : ℂ :=
  condBoltzmann V n 0

lemma boltzmannFactor_def {X : Type*} (V : Potential X) (n : X →₀ ℕ) :
    boltzmannFactor V n = condBoltzmann V n 0 := by
  unfold boltzmannFactor; rfl

@[simp]
lemma boltzmannFactor_zero {X : Type*} (V : Potential X) : boltzmannFactor V 0 = 1 := by
  rw [boltzmannFactor_def, condBoltzmann_zero_left]

def IsSimplePotential {X : Type*} (V : Potential X) : Prop :=
  ∀ x : X, boltzmannFactor V (2 • diracConfig x) = 0

lemma isSimplePotential_def {X : Type*} (V : Potential X) :
    IsSimplePotential V = ∀ x : X, boltzmannFactor V (2 • diracConfig x) = 0 := by
  unfold IsSimplePotential; rfl

@[simp]
lemma isSimplePotential_iff {X : Type*} {V : Potential X} :
    IsSimplePotential V ↔ ∀ x : X, boltzmannFactor V (2 • diracConfig x) = 0 := by
  unfold IsSimplePotential; exact Iff.rfl

noncomputable def condUrsell {X : Type*} (V : Potential X) (n b : X →₀ ℕ) : ℂ :=
  convLog (fun k ↦ condBoltzmann V k b) n

lemma condUrsell_apply {X : Type*} (V : Potential X) (n b : X →₀ ℕ) :
    condUrsell V n b = convLog (fun k ↦ condBoltzmann V k b) n := by
  unfold condUrsell; rfl

noncomputable def ursellFun {X : Type*} (V : Potential X) (n : X →₀ ℕ) : ℂ :=
  condUrsell V n 0

lemma ursellFun_def {X : Type*} (V : Potential X) (n : X →₀ ℕ) :
    ursellFun V n = condUrsell V n 0 := by
  unfold ursellFun; rfl

noncomputable def convBoltzmann {X : Type*} (V : Potential X) (m n b : X →₀ ℕ) : ℂ :=
  poissonConv (convInv (fun k ↦ condBoltzmann V k b)) (shiftDeriv m (fun k ↦ condBoltzmann V k b)) n

lemma convBoltzmann_apply {X : Type*} (V : Potential X) (m n b : X →₀ ℕ) :
    convBoltzmann V m n b =
      poissonConv (convInv (fun k ↦ condBoltzmann V k b))
        (shiftDeriv m (fun k ↦ condBoltzmann V k b)) n := by
  unfold convBoltzmann; rfl

def alternatingSign {X : Type*} (n : X →₀ ℕ) : ℂ :=
  (-1 : ℂ) ^ configCard n

@[simp]
lemma alternatingSign_apply {X : Type*} (n : X →₀ ℕ) :
    alternatingSign n = (-1 : ℂ) ^ configCard n := by
  unfold alternatingSign; rfl

noncomputable def ksKernel {X : Type*} (V : Potential X) (m n b : X →₀ ℕ) : ℂ :=
  poissonConv (fun k ↦ condBoltzmann V m (k + b)) alternatingSign n

lemma ksKernel_apply {X : Type*} (V : Potential X) (m n b : X →₀ ℕ) :
    ksKernel V m n b = poissonConv (fun k ↦ condBoltzmann V m (k + b)) alternatingSign n := by
  unfold ksKernel; rfl

noncomputable def condPartitionFun {X : Type*} (V : Potential X) (m : X →₀ ℕ) (z : X → ℂ)
    (b : X →₀ ℕ) : ℂ :=
  poissonEval z (shiftDeriv m (fun k ↦ condBoltzmann V k b))

lemma condPartitionFun_def {X : Type*} (V : Potential X) (m : X →₀ ℕ) (z : X → ℂ)
    (b : X →₀ ℕ) :
    condPartitionFun V m z b = poissonEval z (shiftDeriv m (fun k ↦ condBoltzmann V k b)) := by
  unfold condPartitionFun; rfl

noncomputable def condMayerSeries {X : Type*} (V : Potential X) (m : X →₀ ℕ) (z : X → ℂ)
    (b : X →₀ ℕ) : ℂ :=
  poissonEval z (shiftDeriv m (fun k ↦ condUrsell V k b))

lemma condMayerSeries_def {X : Type*} (V : Potential X) (m : X →₀ ℕ) (z : X → ℂ)
    (b : X →₀ ℕ) :
    condMayerSeries V m z b = poissonEval z (shiftDeriv m (fun k ↦ condUrsell V k b)) := by
  unfold condMayerSeries; rfl

noncomputable def condCorrelation {X : Type*} (V : Potential X) (m : X →₀ ℕ) (z : X → ℂ)
    (b : X →₀ ℕ) : ℂ :=
  poissonEval z (fun k ↦ convBoltzmann V m k b)

lemma condCorrelation_def {X : Type*} (V : Potential X) (m : X →₀ ℕ) (z : X → ℂ)
    (b : X →₀ ℕ) :
    condCorrelation V m z b = poissonEval z (fun k ↦ convBoltzmann V m k b) := by
  unfold condCorrelation; rfl

noncomputable def partitionFun {X : Type*} (V : Potential X) (z : X → ℂ) : ℂ :=
  poissonEval z (boltzmannFactor V)

lemma partitionFun_def {X : Type*} (V : Potential X) (z : X → ℂ) :
    partitionFun V z = poissonEval z (boltzmannFactor V) := by
  unfold partitionFun; rfl

noncomputable def mayerSeries {X : Type*} (V : Potential X) (z : X → ℂ) : ℂ :=
  poissonEval z (ursellFun V)

lemma mayerSeries_def {X : Type*} (V : Potential X) (z : X → ℂ) :
    mayerSeries V z = poissonEval z (ursellFun V) := by
  unfold mayerSeries; rfl

noncomputable def correlation {X : Type*} (V : Potential X) (x : X) (z : X → ℂ) : ℂ :=
  poissonEval z (shiftDeriv (diracConfig x) (ursellFun V))

lemma correlation_def {X : Type*} (V : Potential X) (x : X) (z : X → ℂ) :
    correlation V x z = poissonEval z (shiftDeriv (diracConfig x) (ursellFun V)) := by
  unfold correlation; rfl

noncomputable def volPartitionFun {X : Type*} (V : Potential X) (z : X → ℂ) (Λ : Set X) : ℂ :=
  partitionFun V (restrictActivity Λ z)

lemma volPartitionFun_def {X : Type*} (V : Potential X) (z : X → ℂ) (Λ : Set X) :
    volPartitionFun V z Λ = partitionFun V (restrictActivity Λ z) := by
  unfold volPartitionFun; rfl

noncomputable def volMayerSeries {X : Type*} (V : Potential X) (z : X → ℂ) (Λ : Set X) : ℂ :=
  mayerSeries V (restrictActivity Λ z)

lemma volMayerSeries_def {X : Type*} (V : Potential X) (z : X → ℂ) (Λ : Set X) :
    volMayerSeries V z Λ = mayerSeries V (restrictActivity Λ z) := by
  unfold volMayerSeries; rfl

noncomputable def volCorrelation {X : Type*} (V : Potential X) (x : X) (z : X → ℂ)
    (Λ : Set X) : ℂ :=
  correlation V x (restrictActivity Λ z)

lemma volCorrelation_def {X : Type*} (V : Potential X) (x : X) (z : X → ℂ) (Λ : Set X) :
    volCorrelation V x z Λ = correlation V x (restrictActivity Λ z) := by
  unfold volCorrelation; rfl

noncomputable def effectiveActivity {X : Type*} (V : Potential X) (z : X → ℂ) (Λ : Set X)
    (x : X) : ℂ :=
  z x * volCorrelation V x z Λ

lemma effectiveActivity_def {X : Type*} (V : Potential X) (z : X → ℂ) (Λ : Set X) (x : X) :
    effectiveActivity V z Λ x = z x * volCorrelation V x z Λ := by
  unfold effectiveActivity; rfl

noncomputable def absCorrSeries {X : Type*} (V : Potential X) (z : X → ℂ) (Λ : Set X)
    (m b : X →₀ ℕ) : ℝ≥0∞ :=
  configPow (fun x ↦ ‖z x‖ₑ) m *
    poissonEvalENNReal (restrictActivity Λ fun x ↦ ‖z x‖ₑ) (fun k ↦ ‖convBoltzmann V m k b‖ₑ)

lemma absCorrSeries_def {X : Type*} (V : Potential X) (z : X → ℂ) (Λ : Set X) (m b : X →₀ ℕ) :
    absCorrSeries V z Λ m b =
      configPow (fun x ↦ ‖z x‖ₑ) m *
        poissonEvalENNReal (restrictActivity Λ fun x ↦ ‖z x‖ₑ)
          (fun k ↦ ‖convBoltzmann V m k b‖ₑ) := by
  unfold absCorrSeries; rfl

noncomputable def dobrushinR {X : Type*} (α : X → ℝ) (x : X) : ℝ :=
  α x / (1 + α x)

lemma dobrushinR_apply {X : Type*} (α : X → ℝ) (x : X) :
    dobrushinR α x = α x / (1 + α x) := by
  unfold dobrushinR; rfl

noncomputable def dobrushinAlpha {X : Type*} (r : X → ℝ) (x : X) : ℝ :=
  r x / (1 - r x)

lemma dobrushinAlpha_apply {X : Type*} (r : X → ℝ) (x : X) :
    dobrushinAlpha r x = r x / (1 - r x) := by
  unfold dobrushinAlpha; rfl

def IsDobrushinPair {X : Type*} (r α : X → ℝ) : Prop :=
  ∀ x : X, 0 ≤ α x ∧ r x = α x / (1 + α x)

lemma isDobrushinPair_def {X : Type*} (r α : X → ℝ) :
    IsDobrushinPair r α = ∀ x : X, 0 ≤ α x ∧ r x = α x / (1 + α x) := by
  unfold IsDobrushinPair; rfl

@[simp]
lemma isDobrushinPair_iff {X : Type*} {r α : X → ℝ} :
    IsDobrushinPair r α ↔ ∀ x : X, 0 ≤ α x ∧ r x = α x / (1 + α x) := by
  unfold IsDobrushinPair; exact Iff.rfl

lemma isDobrushinPair_dobrushinR {X : Type*} {α : X → ℝ} (hα : ∀ x, 0 ≤ α x) :
    IsDobrushinPair (dobrushinR α) α :=
  fun x ↦ ⟨hα x, dobrushinR_apply α x⟩

lemma IsDobrushinPair.alpha_nonneg {X : Type*} {r α : X → ℝ} (h : IsDobrushinPair r α) (x : X) :
    0 ≤ α x :=
  (isDobrushinPair_iff.mp h x).1

lemma IsDobrushinPair.r_nonneg {X : Type*} {r α : X → ℝ} (h : IsDobrushinPair r α) (x : X) :
    0 ≤ r x := by
  rcases isDobrushinPair_iff.mp h x with ⟨hα, hr⟩
  rw [hr]
  positivity

lemma IsDobrushinPair.r_lt_one {X : Type*} {r α : X → ℝ} (h : IsDobrushinPair r α) (x : X) :
    r x < 1 := by
  rcases isDobrushinPair_iff.mp h x with ⟨hα, hr⟩
  rw [hr, div_lt_one (by linarith)]
  linarith

lemma IsDobrushinPair.alpha_eq {X : Type*} {r α : X → ℝ} (h : IsDobrushinPair r α) (x : X) :
    α x = r x / (1 - r x) := by
  rcases isDobrushinPair_iff.mp h x with ⟨hα, hr⟩
  have hpos : (1 : ℝ) + α x ≠ 0 := by linarith
  rw [hr]
  field_simp
  ring

def IsWeightFinite {X : Type*} (w : X → ℝ) (Λ : Set X) : Prop :=
  (∀ x ∈ Λ, 0 ≤ w x) ∧ ∑' x : Λ, ENNReal.ofReal (w x.1) < ⊤

lemma isWeightFinite_def {X : Type*} (w : X → ℝ) (Λ : Set X) :
    IsWeightFinite w Λ = ((∀ x ∈ Λ, 0 ≤ w x) ∧ ∑' x : Λ, ENNReal.ofReal (w x.1) < ⊤) := by
  unfold IsWeightFinite; rfl

@[simp]
lemma isWeightFinite_iff {X : Type*} {w : X → ℝ} {Λ : Set X} :
    IsWeightFinite w Λ ↔ (∀ x ∈ Λ, 0 ≤ w x) ∧ ∑' x : Λ, ENNReal.ofReal (w x.1) < ⊤ := by
  unfold IsWeightFinite; exact Iff.rfl

noncomputable def condMaxFactor {X : Type*} (V : Potential X) (α : X → ℝ≥0∞) (x : X)
    (e B : Finset X) : ℝ≥0∞ :=
  let c := diracConfig x + finsetConfig e
  let subs := (@Finset.filter X (· ∉ B) (Classical.decPred _) e).powerset.filter Finset.Nonempty
  max ‖expNeg (V c)‖ₑ (subs.sup fun S ↦ 1 + ‖mayerFun V c‖ₑ * finsetPow α S)

lemma condMaxFactor_def {X : Type*} (V : Potential X) (α : X → ℝ≥0∞) (x : X) (e B : Finset X) :
    condMaxFactor V α x e B =
      max ‖expNeg (V (diracConfig x + finsetConfig e))‖ₑ
        (((@Finset.filter X (· ∉ B) (Classical.decPred _) e).powerset.filter Finset.Nonempty).sup
          fun S ↦ 1 + ‖mayerFun V (diracConfig x + finsetConfig e)‖ₑ * finsetPow α S) := by
  unfold condMaxFactor; rfl

noncomputable def dobrushinFactor {X : Type*} (V : Potential X) (α : X → ℝ) (S : Finset X)
    (x : X) : ℝ≥0∞ :=
  let subs := (@Finset.erase X (Classical.decEq X) S x).powerset.filter Finset.Nonempty
  max ‖expNeg (V (finsetConfig S))‖ₑ
    (subs.sup fun T ↦
      1 + ‖mayerFun V (finsetConfig S)‖ₑ * finsetPow (fun y ↦ ENNReal.ofReal (α y)) T)

lemma dobrushinFactor_def {X : Type*} (V : Potential X) (α : X → ℝ) (S : Finset X) (x : X) :
    dobrushinFactor V α S x =
      max ‖expNeg (V (finsetConfig S))‖ₑ
        (((@Finset.erase X (Classical.decEq X) S x).powerset.filter Finset.Nonempty).sup fun T ↦
          1 + ‖mayerFun V (finsetConfig S)‖ₑ * finsetPow (fun y ↦ ENNReal.ofReal (α y)) T) := by
  unfold dobrushinFactor; rfl

noncomputable def dobrushinProd {X : Type*} (V : Potential X) (α : X → ℝ) (x : X) : ℝ≥0∞ :=
  ∏' S : {S : Finset X // x ∈ S}, dobrushinFactor V α S.1 x

lemma dobrushinProd_def {X : Type*} (V : Potential X) (α : X → ℝ) (x : X) :
    dobrushinProd V α x = ∏' S : {S : Finset X // x ∈ S}, dobrushinFactor V α S.1 x := by
  unfold dobrushinProd; rfl

noncomputable def gammaProd {X : Type*} (V : Potential X) (A : X → ℝ) (x : X) : ℝ≥0∞ :=
  ∏' S : {S : Finset X // x ∈ S ∧ S ≠ {x}}, dobrushinFactor V A S.1 x

lemma gammaProd_def {X : Type*} (V : Potential X) (A : X → ℝ) (x : X) :
    gammaProd V A x = ∏' S : {S : Finset X // x ∈ S ∧ S ≠ {x}}, dobrushinFactor V A S.1 x := by
  unfold gammaProd; rfl

noncomputable def negRePart : WithTop ℂ → ℝ≥0∞
  | ⊤ => 0
  | (c : ℂ) => ENNReal.ofReal (max (-c.re) 0)

@[simp]
lemma negRePart_top : negRePart ⊤ = 0 := by
  unfold negRePart; rfl

@[simp]
lemma negRePart_coe (c : ℂ) : negRePart (c : WithTop ℂ) = ENNReal.ofReal (max (-c.re) 0) := by
  unfold negRePart; rfl

noncomputable def stabilityBound {X : Type*} (V : Potential X) (x : X) : ℝ≥0∞ :=
  ∑' S : {S : Finset X // x ∈ S ∧ S ≠ {x}}, negRePart (V (finsetConfig S.1))

lemma stabilityBound_def {X : Type*} (V : Potential X) (x : X) :
    stabilityBound V x =
      ∑' S : {S : Finset X // x ∈ S ∧ S ≠ {x}}, negRePart (V (finsetConfig S.1)) := by
  unfold stabilityBound; rfl

noncomputable def potentialAbs : WithTop ℂ → ℝ≥0∞
  | ⊤ => ⊤
  | (c : ℂ) => ‖c‖ₑ

@[simp]
lemma potentialAbs_top : potentialAbs ⊤ = ⊤ := by
  unfold potentialAbs; rfl

@[simp]
lemma potentialAbs_coe (c : ℂ) : potentialAbs (c : WithTop ℂ) = ‖c‖ₑ := by
  unfold potentialAbs; rfl

noncomputable def potentialNormSite {X : Type*} (V : Potential X) (A : X → ℝ) (x : X) : ℝ≥0∞ :=
  ∑' S : {S : Finset X // x ∈ S ∧ S ≠ {x}},
    potentialAbs (V (finsetConfig S.1)) * finsetPow (fun y ↦ ENNReal.ofReal (A y)) S.1

lemma potentialNormSite_def {X : Type*} (V : Potential X) (A : X → ℝ) (x : X) :
    potentialNormSite V A x =
      ∑' S : {S : Finset X // x ∈ S ∧ S ≠ {x}},
        potentialAbs (V (finsetConfig S.1)) * finsetPow (fun y ↦ ENNReal.ofReal (A y)) S.1 := by
  unfold potentialNormSite; rfl

noncomputable def expENNReal : ℝ≥0∞ → ℝ≥0∞
  | ⊤ => ⊤
  | (c : ℝ≥0) => ENNReal.ofReal (Real.exp c)

@[simp]
lemma expENNReal_top : expENNReal ⊤ = ⊤ := by
  unfold expENNReal; rfl

@[simp]
lemma expENNReal_coe (c : ℝ≥0) : expENNReal (c : ℝ≥0∞) = ENNReal.ofReal (Real.exp c) := by
  unfold expENNReal; rfl

noncomputable def expNegENNReal : ℝ≥0∞ → ℝ≥0∞
  | ⊤ => 0
  | (c : ℝ≥0) => ENNReal.ofReal (Real.exp (-(c : ℝ)))

@[simp]
lemma expNegENNReal_top : expNegENNReal ⊤ = 0 := by
  unfold expNegENNReal; rfl

@[simp]
lemma expNegENNReal_coe (c : ℝ≥0) :
    expNegENNReal (c : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-(c : ℝ))) := by
  unfold expNegENNReal; rfl

abbrev Polymer (X : Type*) : Type _ :=
  {P : Finset X // P.Nonempty}

def polymersIn {X : Type*} (Λ : Set X) : Set (Polymer X) :=
  {P : Polymer X | (P.1 : Set X) ⊆ Λ}

@[simp]
lemma mem_polymersIn {X : Type*} {Λ : Set X} {P : Polymer X} :
    P ∈ polymersIn Λ ↔ (P.1 : Set X) ⊆ Λ := by
  unfold polymersIn; exact Iff.rfl

noncomputable def polymerPotential {X : Type*} (n : Polymer X →₀ ℕ) : WithTop ℂ :=
  @ite _ (configCard n = 2 ∧
      (¬ IsSimpleConfig n ∨ ¬ (n.support : Set (Polymer X)).PairwiseDisjoint Subtype.val))
    (Classical.propDecidable _) ⊤ 0

lemma polymerPotential_apply {X : Type*} (n : Polymer X →₀ ℕ) :
    polymerPotential n =
      @ite _ (configCard n = 2 ∧
          (¬ IsSimpleConfig n ∨ ¬ (n.support : Set (Polymer X)).PairwiseDisjoint Subtype.val))
        (Classical.propDecidable _) ⊤ 0 := by
  unfold polymerPotential; rfl

noncomputable def polymerBoltzmann {X : Type*} (n : Polymer X →₀ ℕ) : ℂ :=
  boltzmannFactor polymerPotential n

lemma polymerBoltzmann_def {X : Type*} (n : Polymer X →₀ ℕ) :
    polymerBoltzmann n = boltzmannFactor polymerPotential n := by
  unfold polymerBoltzmann; rfl

noncomputable def polymerUrsell {X : Type*} (n : Polymer X →₀ ℕ) : ℂ :=
  ursellFun polymerPotential n

lemma polymerUrsell_def {X : Type*} (n : Polymer X →₀ ℕ) :
    polymerUrsell n = ursellFun polymerPotential n := by
  unfold polymerUrsell; rfl

noncomputable def polymerPartitionFun {X : Type*} (w : Polymer X → ℂ) (Λ : Set X) : ℂ :=
  volPartitionFun polymerPotential w (polymersIn Λ)

lemma polymerPartitionFun_def {X : Type*} (w : Polymer X → ℂ) (Λ : Set X) :
    polymerPartitionFun w Λ = volPartitionFun polymerPotential w (polymersIn Λ) := by
  unfold polymerPartitionFun; rfl

noncomputable def polymerMayerSeries {X : Type*} (w : Polymer X → ℂ) (Λ : Set X) : ℂ :=
  volMayerSeries polymerPotential w (polymersIn Λ)

lemma polymerMayerSeries_def {X : Type*} (w : Polymer X → ℂ) (Λ : Set X) :
    polymerMayerSeries w Λ = volMayerSeries polymerPotential w (polymersIn Λ) := by
  unfold polymerMayerSeries; rfl

noncomputable def polymerPartitionFunReal {X : Type*} (u : Polymer X → ℝ) (Λ : Set X) : ℝ :=
  (polymerPartitionFun (fun P ↦ (u P : ℂ)) Λ).re

lemma polymerPartitionFunReal_def {X : Type*} (u : Polymer X → ℝ) (Λ : Set X) :
    polymerPartitionFunReal u Λ = (polymerPartitionFun (fun P ↦ (u P : ℂ)) Λ).re := by
  unfold polymerPartitionFunReal; rfl

noncomputable def polymerMayerSeriesReal {X : Type*} (u : Polymer X → ℝ) (Λ : Set X) : ℝ :=
  (polymerMayerSeries (fun P ↦ (u P : ℂ)) Λ).re

lemma polymerMayerSeriesReal_def {X : Type*} (u : Polymer X → ℝ) (Λ : Set X) :
    polymerMayerSeriesReal u Λ = (polymerMayerSeries (fun P ↦ (u P : ℂ)) Λ).re := by
  unfold polymerMayerSeriesReal; rfl

noncomputable def inducedPolymerWeight {X : Type*} (V : Potential X) (z : X → ℂ)
    (P : Polymer X) : ℂ :=
  if 2 ≤ P.1.card then finsetPow (fun x ↦ z x / (1 + z x)) P.1 * ursellFun V (finsetConfig P.1)
  else 0

lemma inducedPolymerWeight_apply {X : Type*} (V : Potential X) (z : X → ℂ) (P : Polymer X) :
    inducedPolymerWeight V z P =
      if 2 ≤ P.1.card then
        finsetPow (fun x ↦ z x / (1 + z x)) P.1 * ursellFun V (finsetConfig P.1)
      else 0 := by
  unfold inducedPolymerWeight; rfl

end Papers.arxiv_2606_29404
