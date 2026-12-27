import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two-dimensional lattice Yang-Mills area law — Exact rectangular Wilson loops, free boundary, compact group, one nontrivial irreducible representation in both action and loop, any β > 0. Two dimensions only; no continuum limit. -/

namespace PhysProof.TwoDimensionalLatticeGauge

open MeasureTheory Matrix
open scoped BigOperators ComplexConjugate

section Representation

variable {G : Type*} [Group G] {d : ℕ}

def mat (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (g : G) : Matrix (Fin d) (Fin d) ℂ :=
  (ρ g : Matrix (Fin d) (Fin d) ℂ)

theorem mat_one (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) : mat ρ 1 = 1 := by
  simp [mat]

theorem mat_mul (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (g h : G) :
    mat ρ (g * h) = mat ρ g * mat ρ h := by
  simp [mat]

theorem mat_inv (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (g : G) :
    mat ρ g⁻¹ = (mat ρ g)ᴴ := by
  unfold mat
  rw [map_inv, Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose]

theorem mat_conjTranspose_mul_self (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (g : G) :
    (mat ρ g)ᴴ * mat ρ g = 1 := by
  rw [← mat_inv, ← mat_mul, inv_mul_cancel, mat_one]

def character (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (g : G) : ℂ :=
  (mat ρ g).trace

theorem character_one (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) : character ρ 1 = d := by
  simp [character, mat_one, Matrix.trace_one]

theorem character_inv (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (g : G) :
    character ρ g⁻¹ = conj (character ρ g) := by
  unfold character
  rw [mat_inv, Matrix.trace_conjTranspose]
  rfl

theorem character_conj (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (g h : G) :
    character ρ (h * g * h⁻¹) = character ρ g := by
  unfold character
  rw [mat_mul, Matrix.trace_mul_comm, ← mat_mul]
  congr 2
  group

theorem norm_character_le (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (g : G) :
    ‖character ρ g‖ ≤ d := by
  unfold character Matrix.trace
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ i ∈ (Finset.univ : Finset (Fin d)), ‖(mat ρ g).diag i‖ ≤ 1 := fun i _ =>
    entry_norm_bound_of_unitary (ρ g).2 i i
  refine (Finset.sum_le_sum h).trans ?_
  simp

open scoped ComplexOrder in
theorem mat_eq_one_of_character (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (g : G)
    (h : (character ρ g).re = d) : mat ρ g = 1 := by
  have h0 : ((mat ρ g - 1)ᴴ * (mat ρ g - 1)).trace = 0 := by
    have h1 : (mat ρ g - 1)ᴴ * (mat ρ g - 1) = 1 - (mat ρ g)ᴴ - mat ρ g + 1 := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
        mat_conjTranspose_mul_self, Matrix.mul_one, Matrix.one_mul]
      abel
    rw [h1, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_conjTranspose,
      Matrix.trace_one]
    change (Fintype.card (Fin d) : ℂ) - conj (character ρ g) - character ρ g
      + (Fintype.card (Fin d) : ℂ) = 0
    rw [Fintype.card_fin]
    apply Complex.ext
    · simp [h]
    · simp
  exact sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h0)

theorem character_re_lt (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (g : G) (h : ρ g ≠ 1) :
    (character ρ g).re < d := by
  refine lt_of_le_of_ne ((Complex.re_le_norm _).trans (norm_character_le ρ g)) fun he => h ?_
  apply Subtype.ext
  simpa [mat] using mat_eq_one_of_character ρ g he

def IsIrreducible (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  0 < d ∧ ∀ U : Submodule ℂ (Fin d → ℂ),
    (∀ g : G, ∀ v ∈ U, mat ρ g *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤

theorem schur {ρ : G →* Matrix.unitaryGroup (Fin d) ℂ} (hρ : IsIrreducible ρ)
    (M : Matrix (Fin d) (Fin d) ℂ) (hM : ∀ g : G, mat ρ g * M = M * mat ρ g) :
    M = ((d : ℂ)⁻¹ * M.trace) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hρ.1⟩⟩
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hρ.1.ne'
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  have hinv : ∀ g : G, ∀ v ∈ Module.End.eigenspace (Matrix.toLin' M) z,
      mat ρ g *ᵥ v ∈ Module.End.eigenspace (Matrix.toLin' M) z := by
    intro g v hv
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, ← hM g, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  rcases hρ.2 _ hinv with h | h
  · exact absurd h hz
  · have hMz : M = z • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      have hv : v ∈ Module.End.eigenspace (Matrix.toLin' M) z := by
        rw [h]
        exact Submodule.mem_top
      rw [Module.End.mem_eigenspace_iff] at hv
      rw [hv, map_smul, Matrix.toLin'_one]
      rfl
    have ht : M.trace = z * d := by
      rw [hMz, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    rw [ht, mul_comm z, inv_mul_cancel_left₀ hd]
    exact hMz

def IsClassFunction (w : G → ℝ) : Prop :=
  ∀ g h : G, w (h * g * h⁻¹) = w g

noncomputable def wilsonWeight (β : ℝ) (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (g : G) : ℝ :=
  Real.exp (β * (character ρ g).re)

theorem wilsonWeight_pos (β : ℝ) (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (g : G) :
    0 < wilsonWeight β ρ g :=
  Real.exp_pos _

theorem wilsonWeight_classFunction (β : ℝ) (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) :
    IsClassFunction (wilsonWeight β ρ) := by
  intro g h
  rw [wilsonWeight, wilsonWeight, character_conj]

theorem wilsonWeight_inv (β : ℝ) (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (g : G) :
    wilsonWeight β ρ g⁻¹ = wilsonWeight β ρ g := by
  rw [wilsonWeight, wilsonWeight, character_inv, Complex.conj_re]

end Representation

section Continuity

variable {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}

theorem continuous_mat {ρ : G →* Matrix.unitaryGroup (Fin d) ℂ} (hρ : Continuous ρ) :
    Continuous (mat ρ) :=
  continuous_subtypeVal.comp hρ

theorem continuous_character {ρ : G →* Matrix.unitaryGroup (Fin d) ℂ} (hρ : Continuous ρ) :
    Continuous (character ρ) :=
  (continuous_mat hρ).matrix_trace

theorem continuous_wilsonWeight (β : ℝ) {ρ : G →* Matrix.unitaryGroup (Fin d) ℂ}
    (hρ : Continuous ρ) : Continuous (wilsonWeight β ρ) :=
  Real.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_re.comp (continuous_character hρ)))

end Continuity

section Haar

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

theorem eq_haar_of_leftInvariant (μ ν : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν] : ν = μ := by
  have h := Measure.isMulInvariant_eq_smul_of_compactSpace ν μ
  have hu : ν Set.univ = (Measure.haarScalarFactor ν μ • μ) Set.univ := congrArg (· Set.univ) h
  rw [Measure.smul_apply, measure_univ, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one]
    at hu
  have hc : Measure.haarScalarFactor ν μ = 1 := by exact_mod_cast hu.symm
  rw [hc, one_smul] at h
  exact h

theorem haar_right_invariant (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    μ.IsMulRightInvariant := by
  constructor
  intro g
  exact eq_haar_of_leftInvariant μ (μ.map fun x => x * g)

theorem haar_inv_invariant (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    μ.IsInvInvariant := by
  have := haar_right_invariant μ
  have : IsProbabilityMeasure μ.inv :=
    inferInstanceAs (IsProbabilityMeasure (μ.map Inv.inv))
  exact ⟨eq_haar_of_leftInvariant μ μ.inv⟩

end Haar

section Fubini

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]

theorem integrable_of_continuous [OpensMeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    {E : Type*} [NormedAddCommGroup E] {f : X → E} (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem integral_fin_cons [SecondCountableTopology X] [BorelSpace X] (ν : Measure X)
    [IsFiniteMeasure ν] {n : ℕ} {f : (Fin (n + 1) → X) → ℂ} (hf : Continuous f) :
    ∫ x, f x ∂(Measure.pi fun _ => ν) =
      ∫ y, ∫ z : Fin n → X, f (Fin.cons y z) ∂(Measure.pi fun _ => ν) ∂ν ∧
    ∫ x, f x ∂(Measure.pi fun _ => ν) =
      ∫ z : Fin n → X, ∫ y, f (Fin.cons y z) ∂ν ∂(Measure.pi fun _ => ν) := by
  have hc : Continuous fun p : X × (Fin n → X) => f (Fin.cons p.1 p.2) :=
    hf.comp (Continuous.finCons continuous_fst continuous_snd)
  have hi : Integrable (fun p : X × (Fin n → X) => f (Fin.cons p.1 p.2))
      (ν.prod (Measure.pi fun _ => ν)) := integrable_of_continuous _ hc
  have h : ∫ x, f x ∂(Measure.pi fun _ => ν) =
      ∫ p : X × (Fin n → X), f (Fin.cons p.1 p.2) ∂(ν.prod (Measure.pi fun _ => ν)) := by
    rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm).integral_comp' f]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero']
  exact ⟨h.trans (integral_prod _ hi), h.trans (integral_prod_symm _ hi)⟩

end Fubini

section Segments

variable {G : Type*} [Group G]

def segment {k : ℕ} (x : Fin k → G) (a b : ℕ) : G :=
  (List.ofFn fun i : Fin k => if a ≤ (i : ℕ) ∧ (i : ℕ) < b then x i else 1).prod

theorem segment_self {k : ℕ} (x : Fin k → G) (a : ℕ) : segment x a a = 1 := by
  have h : (fun i : Fin k => if a ≤ (i : ℕ) ∧ (i : ℕ) < a then x i else 1) = fun _ => 1 := by
    funext i
    rw [ite_eq_right]
    omega
  rw [segment, h]
  simp

theorem segment_zero_succ {k : ℕ} (x : Fin (k + 1) → G) (b : ℕ) :
    segment x 0 (b + 1) = x 0 * segment (fun i => x i.succ) 0 b := by
  simp [segment, List.ofFn_succ]

theorem segment_succ_succ {k : ℕ} (x : Fin (k + 1) → G) (a b : ℕ) :
    segment x (a + 1) (b + 1) = segment (fun i => x i.succ) a b := by
  simp [segment, List.ofFn_succ]

theorem segment_telescope : ∀ {k : ℕ} (v : Fin (k + 1) → G) (x : Fin k → G)
    (a b : Fin (k + 1)), a ≤ b →
    segment (fun i => v i.castSucc * x i * (v i.succ)⁻¹) a b =
      v a * segment x a b * (v b)⁻¹ := by
  intro k
  induction k with
  | zero =>
    intro v x a b _
    have hab : a = b := Subsingleton.elim (α := Fin 1) a b
    subst hab
    rw [segment_self, segment_self]
    group
  | succ k ih =>
    intro v x a b hab
    induction b using Fin.cases with
    | zero =>
      have ha : a = 0 := le_antisymm hab (Fin.zero_le a)
      subst ha
      rw [segment_self, segment_self]
      group
    | succ b =>
      induction a using Fin.cases with
      | zero =>
        have h := ih (fun i => v i.succ) (fun i => x i.succ) 0 b (Fin.zero_le b)
        rw [Fin.val_zero] at h ⊢
        rw [Fin.val_succ, segment_zero_succ, segment_zero_succ]
        refine (congrArg (fun y => v (Fin.castSucc 0) * x 0 * (v (Fin.succ 0))⁻¹ * y) h).trans ?_
        simp only [Fin.castSucc_zero]
        group
      | succ a =>
        have h := ih (fun i => v i.succ) (fun i => x i.succ) a b (Fin.succ_le_succ_iff.mp hab)
        rw [Fin.val_succ, Fin.val_succ, segment_succ_succ, segment_succ_succ]
        exact h

theorem continuous_ofFn_prod [TopologicalSpace G] [IsTopologicalGroup G] {X : Type*}
    [TopologicalSpace X] : ∀ {k : ℕ} (f : Fin k → X → G), (∀ i, Continuous (f i)) →
    Continuous fun x => (List.ofFn fun i => f i x).prod := by
  intro k
  induction k with
  | zero =>
    intro f _
    simpa using (continuous_const : Continuous fun _ : X => (1 : G))
  | succ k ih =>
    intro f hf
    simp only [List.ofFn_succ, List.prod_cons]
    exact (hf 0).mul (ih (fun i => f i.succ) fun i => hf i.succ)

theorem continuous_segment [TopologicalSpace G] [IsTopologicalGroup G] {X : Type*}
    [TopologicalSpace X] {k : ℕ} (f : X → Fin k → G) (hf : Continuous f) (a b : ℕ) :
    Continuous fun x => segment (f x) a b := by
  refine continuous_ofFn_prod
    (fun (i : Fin k) (x : X) => if a ≤ (i : ℕ) ∧ (i : ℕ) < b then f x i else 1) fun i => ?_
  by_cases h : a ≤ (i : ℕ) ∧ (i : ℕ) < b
  · simp only [ite_eq_left h]
    exact (continuous_apply i).comp hf
  · simp only [ite_eq_right h]
    exact continuous_const

end Segments

section Lattice

variable {G : Type*} [Group G] {m n : ℕ}

abbrev HorizontalLinks (G : Type*) (m n : ℕ) := Fin (n + 1) → Fin m → G

abbrev VerticalLinks (G : Type*) (m n : ℕ) := Fin n → Fin (m + 1) → G

def plaquette (H : HorizontalLinks G m n) (V : VerticalLinks G m n) (j : Fin n) (i : Fin m) : G :=
  H j.castSucc i * V j i.succ * (H j.succ i)⁻¹ * (V j i.castSucc)⁻¹

def boltzmann (w : G → ℝ) (H : HorizontalLinks G m n) (V : VerticalLinks G m n) : ℝ :=
  ∏ j, ∏ i, w (plaquette H V j i)

def rectLoop (H : HorizontalLinks G m n) (V : VerticalLinks G m n) (a b : Fin (m + 1))
    (s t : Fin (n + 1)) : G :=
  segment (H s) a b * segment (fun j => V j b) s t * (segment (H t) a b)⁻¹ *
    (segment (fun j => V j a) s t)⁻¹

theorem plaquette_cons_zero (h : Fin m → G) (H : HorizontalLinks G m n)
    (V : VerticalLinks G m (n + 1)) (i : Fin m) :
    plaquette (n := n + 1) (Fin.cons h H) V 0 i =
      h i * (V 0 i.succ * (H 0 i)⁻¹ * (V 0 i.castSucc)⁻¹) := by
  unfold plaquette
  rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
  group

theorem plaquette_cons_succ (h : Fin m → G) (H : HorizontalLinks G m n)
    (V : VerticalLinks G m (n + 1)) (j : Fin n) (i : Fin m) :
    plaquette (n := n + 1) (Fin.cons h H) V j.succ i = plaquette H (fun k => V k.succ) j i := by
  unfold plaquette
  rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]

theorem rectLoop_self (H : HorizontalLinks G m n) (V : VerticalLinks G m n) (a b : Fin (m + 1))
    (s : Fin (n + 1)) : rectLoop H V a b s s = 1 := by
  unfold rectLoop
  rw [segment_self, segment_self]
  group

theorem rectLoop_cons_succ_succ (h : Fin m → G) (H : HorizontalLinks G m n)
    (V : VerticalLinks G m (n + 1)) (a b : Fin (m + 1)) (s t : Fin (n + 1)) :
    rectLoop (n := n + 1) (Fin.cons h H) V a b s.succ t.succ =
      rectLoop H (fun k => V k.succ) a b s t := by
  unfold rectLoop
  rw [Fin.cons_succ, Fin.cons_succ, Fin.val_succ, Fin.val_succ, segment_succ_succ,
    segment_succ_succ]

theorem rectLoop_cons_zero_succ (h : Fin m → G) (H : HorizontalLinks G m n)
    (V : VerticalLinks G m (n + 1)) (a b : Fin (m + 1)) (t : Fin (n + 1)) :
    rectLoop (n := n + 1) (Fin.cons h H) V a b 0 t.succ =
      segment h a b * (V 0 b * segment (fun k => V k.succ b) 0 t * (segment (H t) a b)⁻¹ *
        (V 0 a * segment (fun k => V k.succ a) 0 t)⁻¹) := by
  unfold rectLoop
  rw [Fin.cons_zero, Fin.cons_succ, Fin.val_succ, Fin.val_zero, segment_zero_succ,
    segment_zero_succ]
  group

end Lattice

section OneLink

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

noncomputable def plaquetteZ (μ : Measure G) (w : G → ℝ) : ℝ :=
  ∫ g, w g ∂μ

noncomputable def coefficient (μ : Measure G) (w : G → ℝ)
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) : ℂ :=
  (d : ℂ)⁻¹ * ∫ g, (w g : ℂ) * character ρ g ∂μ

noncomputable def meanMatrix (μ : Measure G) (w : G → ℝ)
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => ∫ g, (w g : ℂ) * mat ρ g i j ∂μ

omit [IsTopologicalGroup G] in
theorem integrable_entry (μ : Measure G) [IsProbabilityMeasure μ] {w : G → ℝ}
    (hw : Continuous w) {ρ : G →* Matrix.unitaryGroup (Fin d) ℂ} (hρ : Continuous ρ)
    (i j : Fin d) : Integrable (fun g => (w g : ℂ) * mat ρ g i j) μ :=
  integrable_of_continuous μ
    ((Complex.continuous_ofReal.comp hw).mul ((continuous_mat hρ).matrix_elem i j))

omit [IsTopologicalGroup G] in
theorem trace_meanMatrix_mul (μ : Measure G) [IsProbabilityMeasure μ] {w : G → ℝ}
    (hw : Continuous w) {ρ : G →* Matrix.unitaryGroup (Fin d) ℂ} (hρ : Continuous ρ)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    ∫ g, (w g : ℂ) * (mat ρ g * X).trace ∂μ = (meanMatrix μ w ρ * X).trace := by
  have h1 : ∀ g, (w g : ℂ) * (mat ρ g * X).trace =
      ∑ i, ∑ k, (w g : ℂ) * mat ρ g i k * X k i := by
    intro g
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
  simp only [h1]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
    (integrable_entry μ hw hρ i k).mul_const _]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => (integrable_entry μ hw hρ i k).mul_const _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_mul_const]
  rfl

theorem meanMatrix_commute (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] {w : G → ℝ}
    (hw : Continuous w) (hcl : IsClassFunction w)
    {ρ : G →* Matrix.unitaryGroup (Fin d) ℂ} (hρ : Continuous ρ) (h : G) :
    mat ρ h * meanMatrix μ w ρ = meanMatrix μ w ρ * mat ρ h := by
  have := haar_right_invariant μ
  ext i j
  have hl : (mat ρ h * meanMatrix μ w ρ) i j = ∫ g, (w g : ℂ) * mat ρ (h * g) i j ∂μ := by
    have h1 : ∀ g, (w g : ℂ) * mat ρ (h * g) i j =
        ∑ k, mat ρ h i k * ((w g : ℂ) * mat ρ g k j) := by
      intro g
      rw [mat_mul, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [h1]
    rw [integral_finsetSum _ fun k _ => (integrable_entry μ hw hρ k j).const_mul _,
      Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]
    rfl
  have hr : (meanMatrix μ w ρ * mat ρ h) i j = ∫ g, (w g : ℂ) * mat ρ (g * h) i j ∂μ := by
    have h1 : ∀ g, (w g : ℂ) * mat ρ (g * h) i j =
        ∑ k, (w g : ℂ) * mat ρ g i k * mat ρ h k j := by
      intro g
      rw [mat_mul, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [h1]
    rw [integral_finsetSum _ fun k _ => (integrable_entry μ hw hρ i k).mul_const _,
      Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_mul_const]
    rfl
  rw [hl, hr, ← integral_mul_left_eq_self (fun g => (w g : ℂ) * mat ρ (g * h) i j) h,
    ← integral_mul_right_eq_self (fun g => (w g : ℂ) * mat ρ (h * g) i j) h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  have hwg : w (h * g) = w (g * h) := by
    have h2 := hcl (g * h) h
    rwa [show h * (g * h) * h⁻¹ = h * g by group] at h2
  change (w (g * h) : ℂ) * mat ρ (h * (g * h)) i j = (w (h * g) : ℂ) * mat ρ (h * g * h) i j
  rw [hwg, mul_assoc]

theorem meanMatrix_eq_scalar (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {w : G → ℝ} (hw : Continuous w) (hcl : IsClassFunction w)
    {ρ : G →* Matrix.unitaryGroup (Fin d) ℂ} (hρ : Continuous ρ) (hirr : IsIrreducible ρ) :
    meanMatrix μ w ρ = coefficient μ w ρ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have h1 : (meanMatrix μ w ρ).trace = ∫ g, (w g : ℂ) * character ρ g ∂μ := by
    have h := trace_meanMatrix_mul μ hw hρ 1
    simp only [Matrix.mul_one] at h
    exact h.symm
  have h2 := schur hirr (meanMatrix μ w ρ) (meanMatrix_commute μ hw hcl hρ)
  rw [h1] at h2
  exact h2

theorem one_link_integral (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {w : G → ℝ} (hw : Continuous w) (hcl : IsClassFunction w)
    {ρ : G →* Matrix.unitaryGroup (Fin d) ℂ} (hρ : Continuous ρ) (hirr : IsIrreducible ρ)
    (b : G) (X : Matrix (Fin d) (Fin d) ℂ) :
    ∫ g, (w (g * b) : ℂ) * (mat ρ g * X).trace ∂μ =
      coefficient μ w ρ * (mat ρ b⁻¹ * X).trace := by
  have := haar_right_invariant μ
  have h1 : ∀ g, (w (g * b) : ℂ) * (mat ρ g * X).trace =
      (fun x => (w x : ℂ) * (mat ρ x * (mat ρ b⁻¹ * X)).trace) (g * b) := by
    intro g
    change _ = (w (g * b) : ℂ) * (mat ρ (g * b) * (mat ρ b⁻¹ * X)).trace
    rw [← Matrix.mul_assoc, ← mat_mul, mul_inv_cancel_right]
  simp only [h1]
  rw [integral_mul_right_eq_self (fun x => (w x : ℂ) * (mat ρ x * (mat ρ b⁻¹ * X)).trace) b,
    trace_meanMatrix_mul μ hw hρ, meanMatrix_eq_scalar μ hw hcl hρ hirr, Matrix.smul_mul,
    Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]

theorem one_link_partition (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (w : G → ℝ) (b : G) : ∫ g, (w (g * b) : ℂ) ∂μ = plaquetteZ μ w := by
  have := haar_right_invariant μ
  rw [integral_mul_right_eq_self (fun x => (w x : ℂ)) b, integral_complex_ofReal]
  rfl

end OneLink

section Rows

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}

omit [SecondCountableTopology G] in
theorem row_partition (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (w : G → ℝ) {m : ℕ} (b : Fin m → G) :
    ∫ h : Fin m → G, ∏ i, (w (h i * b i) : ℂ) ∂(Measure.pi fun _ => μ) =
      (plaquetteZ μ w : ℂ) ^ m := by
  rw [integral_fintype_prod_eq_prod (fun (i : Fin m) (g : G) => (w (g * b i) : ℂ))]
  simp only [one_link_partition]
  simp

theorem row_integral (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {w : G → ℝ} (hw : Continuous w) (hcl : IsClassFunction w)
    {ρ : G →* Matrix.unitaryGroup (Fin d) ℂ} (hρ : Continuous ρ) (hirr : IsIrreducible ρ) :
    ∀ {m : ℕ} (p : Fin m → Prop) [DecidablePred p] (b : Fin m → G)
      (X : Matrix (Fin d) (Fin d) ℂ),
      ∫ h : Fin m → G, (∏ i, (w (h i * b i) : ℂ)) *
        (mat ρ (List.ofFn fun i => if p i then h i else 1).prod * X).trace
          ∂(Measure.pi fun _ => μ) =
      (∏ i, if p i then coefficient μ w ρ else (plaquetteZ μ w : ℂ)) *
        (mat ρ (List.ofFn fun i => if p i then (b i)⁻¹ else 1).prod * X).trace := by
  intro m
  induction m with
  | zero =>
    intro p _ b X
    simp
  | succ m ih =>
    intro p _ b X
    have hcont : Continuous fun h : Fin (m + 1) → G => (∏ i, (w (h i * b i) : ℂ)) *
        (mat ρ (List.ofFn fun i => if p i then h i else 1).prod * X).trace := by
      refine Continuous.mul (continuous_finsetProd _ fun i _ => ?_) ?_
      · exact Complex.continuous_ofReal.comp
          (hw.comp ((continuous_apply i).mul continuous_const))
      · refine Continuous.matrix_trace (Continuous.matrix_mul ?_ continuous_const)
        refine (continuous_mat hρ).comp (continuous_ofFn_prod
          (fun (i : Fin (m + 1)) (h : Fin (m + 1) → G) => if p i then h i else 1) fun i => ?_)
        by_cases hp : p i
        · simp only [ite_eq_left hp]
          exact continuous_apply i
        · simp only [ite_eq_right hp]
          exact continuous_const
    rw [(integral_fin_cons μ hcont).1]
    have hinner : ∀ y : G,
        ∫ z : Fin m → G, (∏ i, (w ((Fin.cons y z : Fin (m + 1) → G) i * b i) : ℂ)) *
          (mat ρ (List.ofFn fun i => if p i then (Fin.cons y z : Fin (m + 1) → G) i
            else 1).prod * X).trace ∂(Measure.pi fun _ => μ) =
        (∏ i : Fin m, if p i.succ then coefficient μ w ρ else (plaquetteZ μ w : ℂ)) *
          ((w (y * b 0) : ℂ) * (mat ρ (if p 0 then y else 1) *
            (mat ρ (List.ofFn fun i : Fin m => if p i.succ then (b i.succ)⁻¹ else 1).prod *
              X)).trace) := by
      intro y
      have h1 : ∀ z : Fin m → G,
          (∏ i, (w ((Fin.cons y z : Fin (m + 1) → G) i * b i) : ℂ)) *
          (mat ρ (List.ofFn fun i => if p i then (Fin.cons y z : Fin (m + 1) → G) i
            else 1).prod * X).trace =
          (w (y * b 0) : ℂ) * ((∏ i : Fin m, (w (z i * b i.succ) : ℂ)) *
            (mat ρ (List.ofFn fun i : Fin m => if p i.succ then z i else 1).prod *
              (X * mat ρ (if p 0 then y else 1))).trace) := by
        intro z
        rw [Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons, mat_mul]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm (mat ρ (if p 0 then y else 1)),
          Matrix.mul_assoc]
        ring
      simp only [h1]
      rw [integral_const_mul, ih (fun i => p i.succ) (fun i => b i.succ),
        ← Matrix.mul_assoc _ X, Matrix.trace_mul_comm _ (mat ρ (if p 0 then y else 1))]
      ring
    simp only [hinner]
    rw [integral_const_mul, Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons, mat_mul,
      Matrix.mul_assoc]
    by_cases hp : p 0
    · simp only [ite_eq_left hp]
      rw [one_link_integral μ hw hcl hρ hirr]
      ring
    · simp only [ite_eq_right hp]
      rw [integral_mul_const, one_link_partition]
      ring

theorem row_factor {m : ℕ} (a b : Fin (m + 1)) (c z : ℂ) :
    (∏ i : Fin m, if (a : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < (b : ℕ) then c else z) =
      c ^ ((b : ℕ) - a) * z ^ (m - ((b : ℕ) - a)) := by
  have hb : (b : ℕ) ≤ m := Nat.le_of_lt_succ b.isLt
  have hf : (Finset.range m).filter (fun i => (a : ℕ) ≤ i ∧ i < (b : ℕ)) =
      Finset.Ico (a : ℕ) b := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  have hcard := Finset.card_filter_add_card_filter_not
    (s := Finset.range m) (fun i => (a : ℕ) ≤ i ∧ i < (b : ℕ))
  rw [hf, Nat.card_Ico, Finset.card_range] at hcard
  rw [Fin.prod_univ_eq_prod_range
    (fun i : ℕ => if (a : ℕ) ≤ i ∧ i < (b : ℕ) then c else z) m, Finset.prod_ite,
    Finset.prod_const, Finset.prod_const, hf, Nat.card_Ico]
  congr 2
  omega

end Rows

section LatticeContinuity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {d : ℕ}

theorem continuous_plaquette {m n : ℕ} (j : Fin n) (i : Fin m) :
    Continuous fun U : HorizontalLinks G m n × VerticalLinks G m n =>
      plaquette U.1 U.2 j i := by
  unfold plaquette
  fun_prop

theorem continuous_rectLoop {m n : ℕ} (a b : Fin (m + 1)) (s t : Fin (n + 1)) :
    Continuous fun U : HorizontalLinks G m n × VerticalLinks G m n =>
      rectLoop U.1 U.2 a b s t := by
  have h1 : ∀ r : Fin (n + 1), Continuous fun U : HorizontalLinks G m n × VerticalLinks G m n =>
      segment (U.1 r) a b := fun r =>
    continuous_segment (fun U : HorizontalLinks G m n × VerticalLinks G m n => U.1 r)
      ((continuous_apply r).comp continuous_fst) a b
  have h2 : ∀ r : Fin (m + 1), Continuous fun U : HorizontalLinks G m n × VerticalLinks G m n =>
      segment (fun j => U.2 j r) s t := fun r =>
    continuous_segment (fun (U : HorizontalLinks G m n × VerticalLinks G m n) j => U.2 j r)
      (continuous_pi fun j => (continuous_apply r).comp
        ((continuous_apply j).comp continuous_snd)) s t
  exact (((h1 s).mul (h2 b)).mul (h1 t).inv).mul (h2 a).inv

theorem continuous_integrand {m n : ℕ} {w : G → ℝ} (hw : Continuous w)
    {ρ : G →* Matrix.unitaryGroup (Fin d) ℂ} (hρ : Continuous ρ) (a b : Fin (m + 1))
    (s t : Fin (n + 1)) :
    Continuous fun U : HorizontalLinks G m n × VerticalLinks G m n =>
      (∏ j, ∏ i, (w (plaquette U.1 U.2 j i) : ℂ)) * character ρ (rectLoop U.1 U.2 a b s t) := by
  refine Continuous.mul (continuous_finsetProd _ fun j _ => continuous_finsetProd _ fun i _ => ?_)
    ((continuous_character hρ).comp (continuous_rectLoop a b s t))
  exact Complex.continuous_ofReal.comp (hw.comp (continuous_plaquette j i))

theorem continuous_integrand_fixed {m n : ℕ} {w : G → ℝ} (hw : Continuous w)
    {ρ : G →* Matrix.unitaryGroup (Fin d) ℂ} (hρ : Continuous ρ) (V : VerticalLinks G m n)
    (a b : Fin (m + 1)) (s t : Fin (n + 1)) :
    Continuous fun H : HorizontalLinks G m n =>
      (∏ j, ∏ i, (w (plaquette H V j i) : ℂ)) * character ρ (rectLoop H V a b s t) := by
  have h1 := continuous_integrand (m := m) (n := n) hw hρ a b s t
  have h2 : Continuous fun H : HorizontalLinks G m n =>
      ((H, V) : HorizontalLinks G m n × VerticalLinks G m n) :=
    continuous_id.prodMk continuous_const
  have h3 := h1.comp h2
  exact h3

end LatticeContinuity

section AreaLaw

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}

theorem horizontal_integral (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {w : G → ℝ} (hw : Continuous w) (hcl : IsClassFunction w)
    {ρ : G →* Matrix.unitaryGroup (Fin d) ℂ} (hρ : Continuous ρ) (hirr : IsIrreducible ρ)
    {m : ℕ} (a b : Fin (m + 1)) (hab : a ≤ b) :
    ∀ {n : ℕ} (V : VerticalLinks G m n) (s t : Fin (n + 1)), s ≤ t →
      ∫ H : HorizontalLinks G m n, (∏ j, ∏ i, (w (plaquette H V j i) : ℂ)) *
          character ρ (rectLoop H V a b s t) ∂(Measure.pi fun _ => Measure.pi fun _ => μ) =
        d * (coefficient μ w ρ ^ ((b : ℕ) - a) *
          (plaquetteZ μ w : ℂ) ^ (m - ((b : ℕ) - a))) ^ ((t : ℕ) - s) *
          ((plaquetteZ μ w : ℂ) ^ m) ^ (n - ((t : ℕ) - s)) := by
  intro n
  induction n with
  | zero =>
    intro V s t _
    have hst : s = t := Subsingleton.elim (α := Fin 1) s t
    subst hst
    simp [rectLoop_self, character_one]
  | succ n ih =>
    intro V s t hst
    have hcont : Continuous fun H : HorizontalLinks G m (n + 1) =>
        (∏ j, ∏ i, (w (plaquette H V j i) : ℂ)) * character ρ (rectLoop H V a b s t) :=
      continuous_integrand_fixed hw hρ V a b s t
    have hsplit := (integral_fin_cons (Measure.pi fun _ : Fin m => μ) hcont).2
    refine hsplit.trans ?_
    have hweight : ∀ (h : Fin m → G) (H : HorizontalLinks G m n),
        (∏ j, ∏ i, (w (plaquette (n := n + 1) (Fin.cons h H) V j i) : ℂ)) =
          (∏ i, (w (h i * (V 0 i.succ * (H 0 i)⁻¹ * (V 0 i.castSucc)⁻¹)) : ℂ)) *
            ∏ j, ∏ i, (w (plaquette H (fun k => V k.succ) j i) : ℂ) := by
      intro h H
      rw [Fin.prod_univ_succ]
      simp only [plaquette_cons_zero, plaquette_cons_succ]
    have hfree : ∀ (s' t' : Fin (n + 1)), s' ≤ t' →
        (∀ (h : Fin m → G) (H : HorizontalLinks G m n),
          rectLoop (n := n + 1) (Fin.cons h H) V a b s t =
            rectLoop H (fun k => V k.succ) a b s' t') → (t : ℕ) - s = (t' : ℕ) - s' →
        ∫ H : HorizontalLinks G m n, ∫ h : Fin m → G,
          (∏ j, ∏ i, (w (plaquette (n := n + 1) (Fin.cons h H) V j i) : ℂ)) *
            character ρ (rectLoop (n := n + 1) (Fin.cons h H) V a b s t)
            ∂(Measure.pi fun _ => μ) ∂(Measure.pi fun _ => Measure.pi fun _ => μ) =
        d * (coefficient μ w ρ ^ ((b : ℕ) - a) *
          (plaquetteZ μ w : ℂ) ^ (m - ((b : ℕ) - a))) ^ ((t : ℕ) - s) *
          ((plaquetteZ μ w : ℂ) ^ m) ^ (n + 1 - ((t : ℕ) - s)) := by
      intro s' t' hst' hloop hdiff
      have h1 : ∀ H : HorizontalLinks G m n, ∫ h : Fin m → G,
          (∏ j, ∏ i, (w (plaquette (n := n + 1) (Fin.cons h H) V j i) : ℂ)) *
            character ρ (rectLoop (n := n + 1) (Fin.cons h H) V a b s t)
            ∂(Measure.pi fun _ => μ) =
          (plaquetteZ μ w : ℂ) ^ m *
            ((∏ j, ∏ i, (w (plaquette H (fun k => V k.succ) j i) : ℂ)) *
              character ρ (rectLoop H (fun k => V k.succ) a b s' t')) := by
        intro H
        simp only [hweight, hloop, mul_assoc]
        rw [integral_mul_const]
        congr 1
        have h2 := row_partition μ w
          (fun i : Fin m => V 0 i.succ * (H 0 i)⁻¹ * (V 0 i.castSucc)⁻¹)
        simpa only [mul_assoc] using h2
      simp only [h1]
      rw [integral_const_mul, ih (fun k => V k.succ) s' t' hst', hdiff]
      have ht' : (t' : ℕ) ≤ n := Nat.le_of_lt_succ t'.isLt
      rw [show n + 1 - ((t' : ℕ) - s') = (n - ((t' : ℕ) - s')) + 1 by omega, pow_succ]
      ring
    induction t using Fin.cases with
    | zero =>
      have hs : s = 0 := le_antisymm hst (Fin.zero_le s)
      subst hs
      refine hfree 0 0 le_rfl (fun h H => ?_) (by simp)
      rw [rectLoop_self, rectLoop_self]
    | succ t =>
      induction s using Fin.cases with
      | succ s =>
        refine hfree s t (Fin.succ_le_succ_iff.mp hst) (fun h H => ?_) (by simp)
        exact rectLoop_cons_succ_succ h H V a b s t
      | zero =>
        have h1 : ∀ H : HorizontalLinks G m n, ∫ h : Fin m → G,
            (∏ j, ∏ i, (w (plaquette (n := n + 1) (Fin.cons h H) V j i) : ℂ)) *
              character ρ (rectLoop (n := n + 1) (Fin.cons h H) V a b 0 t.succ)
              ∂(Measure.pi fun _ => μ) =
            (coefficient μ w ρ ^ ((b : ℕ) - a) * (plaquetteZ μ w : ℂ) ^ (m - ((b : ℕ) - a))) *
              ((∏ j, ∏ i, (w (plaquette H (fun k => V k.succ) j i) : ℂ)) *
                character ρ (rectLoop H (fun k => V k.succ) a b 0 t)) := by
          intro H
          have h2 : ∀ h : Fin m → G,
              (∏ j, ∏ i, (w (plaquette (n := n + 1) (Fin.cons h H) V j i) : ℂ)) *
                character ρ (rectLoop (n := n + 1) (Fin.cons h H) V a b 0 t.succ) =
              (∏ j, ∏ i, (w (plaquette H (fun k => V k.succ) j i) : ℂ)) *
              ((∏ i, (w (h i * (V 0 i.succ * (H 0 i)⁻¹ * (V 0 i.castSucc)⁻¹)) : ℂ)) *
                (mat ρ (List.ofFn fun i : Fin m =>
                    if (a : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < (b : ℕ) then h i else 1).prod *
                  mat ρ (V 0 b * segment (fun k => V k.succ b) 0 t * (segment (H t) a b)⁻¹ *
                    (V 0 a * segment (fun k => V k.succ a) 0 t)⁻¹)).trace) := by
            intro h
            rw [hweight, rectLoop_cons_zero_succ, ← mat_mul]
            unfold character segment
            ring
          simp only [h2]
          rw [integral_const_mul, row_integral μ hw hcl hρ hirr
            (fun i : Fin m => (a : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < (b : ℕ))
            (fun i : Fin m => V 0 i.succ * (H 0 i)⁻¹ * (V 0 i.castSucc)⁻¹), row_factor a b]
          have h3 : (fun i : Fin m => if (a : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < (b : ℕ) then
              (V 0 i.succ * (H 0 i)⁻¹ * (V 0 i.castSucc)⁻¹)⁻¹ else 1) =
              fun i : Fin m => if (a : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < (b : ℕ) then
                V 0 i.castSucc * H 0 i * (V 0 i.succ)⁻¹ else 1 := by
            funext i
            congr 1
            group
          have h4 : (List.ofFn fun i : Fin m => if (a : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < (b : ℕ) then
              V 0 i.castSucc * H 0 i * (V 0 i.succ)⁻¹ else 1).prod =
              V 0 a * segment (H 0) a b * (V 0 b)⁻¹ :=
            segment_telescope (V 0) (H 0) a b hab
          rw [h3, h4, ← mat_mul]
          have h5 : V 0 a * segment (H 0) a b * (V 0 b)⁻¹ *
              (V 0 b * segment (fun k => V k.succ b) 0 t * (segment (H t) a b)⁻¹ *
                (V 0 a * segment (fun k => V k.succ a) 0 t)⁻¹) =
              V 0 a * rectLoop H (fun k => V k.succ) a b 0 t * (V 0 a)⁻¹ := by
            unfold rectLoop
            rw [Fin.val_zero]
            group
          rw [h5]
          have h6 := character_conj ρ (rectLoop H (fun k => V k.succ) a b 0 t) (V 0 a)
          unfold character at h6 ⊢
          rw [h6]
          ring
        simp only [h1]
        rw [integral_const_mul, ih (fun k => V k.succ) 0 t (Fin.zero_le t)]
        have ht' : (t : ℕ) ≤ n := Nat.le_of_lt_succ t.isLt
        rw [Fin.val_zero, Fin.val_succ, Fin.val_zero, Nat.sub_zero, Nat.sub_zero, pow_succ,
          show n + 1 - ((t : ℕ) + 1) = n - (t : ℕ) by omega]
        ring

noncomputable def linkMeasure (μ : Measure G) (m n : ℕ) :
    Measure (HorizontalLinks G m n × VerticalLinks G m n) :=
  (Measure.pi fun _ => Measure.pi fun _ => μ).prod (Measure.pi fun _ => Measure.pi fun _ => μ)

noncomputable def partitionFunction (μ : Measure G) (w : G → ℝ) (m n : ℕ) : ℝ :=
  ∫ U, boltzmann w U.1 U.2 ∂(linkMeasure μ m n)

noncomputable def wilsonLoop (μ : Measure G) (w : G → ℝ)
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (m n : ℕ) (a b : Fin (m + 1))
    (s t : Fin (n + 1)) : ℂ :=
  (partitionFunction μ w m n : ℂ)⁻¹ *
    ∫ U, (boltzmann w U.1 U.2 : ℂ) * ((d : ℂ)⁻¹ * character ρ (rectLoop U.1 U.2 a b s t))
      ∂(linkMeasure μ m n)

theorem link_integral (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {w : G → ℝ} (hw : Continuous w) (hcl : IsClassFunction w)
    {ρ : G →* Matrix.unitaryGroup (Fin d) ℂ} (hρ : Continuous ρ) (hirr : IsIrreducible ρ)
    {m n : ℕ} (a b : Fin (m + 1)) (hab : a ≤ b) (s t : Fin (n + 1)) (hst : s ≤ t) :
    ∫ U, (boltzmann w U.1 U.2 : ℂ) * character ρ (rectLoop U.1 U.2 a b s t)
        ∂(linkMeasure μ m n) =
      d * (coefficient μ w ρ ^ ((b : ℕ) - a) *
        (plaquetteZ μ w : ℂ) ^ (m - ((b : ℕ) - a))) ^ ((t : ℕ) - s) *
        ((plaquetteZ μ w : ℂ) ^ m) ^ (n - ((t : ℕ) - s)) := by
  have h1 : ∀ U : HorizontalLinks G m n × VerticalLinks G m n, (boltzmann w U.1 U.2 : ℂ) =
      ∏ j, ∏ i, (w (plaquette U.1 U.2 j i) : ℂ) := by
    intro U
    simp [boltzmann, Complex.ofReal_prod]
  simp only [h1]
  unfold linkMeasure
  rw [integral_prod_symm _ (integrable_of_continuous _ (continuous_integrand hw hρ a b s t))]
  simp only [horizontal_integral μ hw hcl hρ hirr a b hab _ s t hst]
  rw [integral_const, probReal_univ, one_smul]

theorem partitionFunction_eq (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {w : G → ℝ} (hw : Continuous w) (m n : ℕ) :
    partitionFunction μ w m n = plaquetteZ μ w ^ (m * n) := by
  have hcomplex : ((partitionFunction μ w m n : ℝ) : ℂ) = (plaquetteZ μ w : ℂ) ^ (m * n) := by
    unfold partitionFunction linkMeasure
    rw [← integral_complex_ofReal]
    have h1 : ∀ U : HorizontalLinks G m n × VerticalLinks G m n, (boltzmann w U.1 U.2 : ℂ) =
        ∏ j, ∏ i, (w (plaquette U.1 U.2 j i) : ℂ) := by
      intro U
      simp [boltzmann, Complex.ofReal_prod]
    have hcont : ∀ n : ℕ, Continuous fun U : HorizontalLinks G m n × VerticalLinks G m n =>
        ∏ j, ∏ i, (w (plaquette U.1 U.2 j i) : ℂ) := fun n =>
      continuous_finsetProd _ fun j _ => continuous_finsetProd _ fun i _ =>
        Complex.continuous_ofReal.comp (hw.comp (continuous_plaquette j i))
    simp only [h1]
    rw [integral_prod_symm _ (integrable_of_continuous _ (hcont n))]
    have h2 : ∀ (n : ℕ) (V : VerticalLinks G m n), ∫ H : HorizontalLinks G m n,
        ∏ j, ∏ i, (w (plaquette H V j i) : ℂ) ∂(Measure.pi fun _ => Measure.pi fun _ => μ) =
        ((plaquetteZ μ w : ℂ) ^ m) ^ n := by
      intro n
      induction n with
      | zero =>
        intro V
        simp
      | succ n ih =>
        intro V
        have hc : Continuous fun H : HorizontalLinks G m (n + 1) =>
            ∏ j, ∏ i, (w (plaquette H V j i) : ℂ) :=
          (hcont (n + 1)).comp
            (continuous_id.prodMk (continuous_const : Continuous fun _ => V))
        refine (integral_fin_cons (Measure.pi fun _ : Fin m => μ) hc).2.trans ?_
        have h3 : ∀ H : HorizontalLinks G m n, ∫ h : Fin m → G,
            ∏ j, ∏ i, (w (plaquette (n := n + 1) (Fin.cons h H) V j i) : ℂ)
              ∂(Measure.pi fun _ => μ) =
            (plaquetteZ μ w : ℂ) ^ m *
              ∏ j, ∏ i, (w (plaquette H (fun k => V k.succ) j i) : ℂ) := by
          intro H
          have h4 : ∀ h : Fin m → G,
              ∏ j, ∏ i, (w (plaquette (n := n + 1) (Fin.cons h H) V j i) : ℂ) =
              (∏ i, (w (h i * (V 0 i.succ * (H 0 i)⁻¹ * (V 0 i.castSucc)⁻¹)) : ℂ)) *
                ∏ j, ∏ i, (w (plaquette H (fun k => V k.succ) j i) : ℂ) := by
            intro h
            rw [Fin.prod_univ_succ]
            simp only [plaquette_cons_zero, plaquette_cons_succ]
          simp only [h4]
          rw [integral_mul_const, row_partition μ w]
        simp only [h3]
        rw [integral_const_mul, ih, pow_succ (_ ^ m)]
        ring
    simp only [h2]
    rw [integral_const, probReal_univ, one_smul, pow_mul]
  exact_mod_cast hcomplex

theorem wilsonLoop_eq (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {w : G → ℝ} (hw : Continuous w) (hcl : IsClassFunction w) (hZ : plaquetteZ μ w ≠ 0)
    {ρ : G →* Matrix.unitaryGroup (Fin d) ℂ} (hρ : Continuous ρ) (hirr : IsIrreducible ρ)
    {m n : ℕ} (a b : Fin (m + 1)) (hab : a ≤ b) (s t : Fin (n + 1)) (hst : s ≤ t) :
    wilsonLoop μ w ρ m n a b s t =
      (coefficient μ w ρ / plaquetteZ μ w) ^ (((b : ℕ) - a) * ((t : ℕ) - s)) := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hirr.1.ne'
  have hz : (plaquetteZ μ w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ
  have hb : (b : ℕ) - a ≤ m := (Nat.sub_le _ _).trans (Nat.le_of_lt_succ b.isLt)
  have ht : (t : ℕ) - s ≤ n := (Nat.sub_le _ _).trans (Nat.le_of_lt_succ t.isLt)
  have h1 : ∀ U : HorizontalLinks G m n × VerticalLinks G m n,
      (boltzmann w U.1 U.2 : ℂ) * ((d : ℂ)⁻¹ * character ρ (rectLoop U.1 U.2 a b s t)) =
      (d : ℂ)⁻¹ * ((boltzmann w U.1 U.2 : ℂ) * character ρ (rectLoop U.1 U.2 a b s t)) :=
    fun U => by ring
  unfold wilsonLoop
  simp only [h1]
  rw [integral_const_mul, link_integral μ hw hcl hρ hirr a b hab s t hst, partitionFunction_eq μ hw]
  generalize (b : ℕ) - a = R at hb ⊢
  generalize (t : ℕ) - s = T at ht ⊢
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Complex.ofReal_pow, div_pow,
    mul_assoc (d : ℂ), inv_mul_cancel_left₀ hd, eq_div_iff (pow_ne_zero _ hz),
    inv_mul_eq_div, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hz)]
  ring

theorem plaquette_product_expectation (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {w : G → ℝ} (hw : Continuous w) (hcl : IsClassFunction w) (hZ : plaquetteZ μ w ≠ 0)
    {ρ : G →* Matrix.unitaryGroup (Fin d) ℂ} (hρ : Continuous ρ) (hirr : IsIrreducible ρ)
    (A : ℕ) :
    ∫ g : Fin A → G, ∏ i, (w (g i) / plaquetteZ μ w) ∂(Measure.pi fun _ => μ) = 1 ∧
    ∫ g : Fin A → G, (∏ i, (w (g i) / plaquetteZ μ w : ℂ)) *
        ((d : ℂ)⁻¹ * character ρ (List.ofFn g).prod) ∂(Measure.pi fun _ => μ) =
      (coefficient μ w ρ / plaquetteZ μ w) ^ A := by
  refine ⟨?_, ?_⟩
  · rw [integral_fintype_prod_eq_prod (fun _ : Fin A => fun g : G => w g / plaquetteZ μ w)]
    have h1 : ∫ g, w g / plaquetteZ μ w ∂μ = 1 := by
      rw [integral_div]
      exact div_self hZ
    simp only [h1, Finset.prod_const_one]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hirr.1.ne'
  have h := row_integral μ hw hcl hρ hirr (fun _ : Fin A => True) (fun _ => 1) 1
  simp only [mul_one, Matrix.mul_one, if_true, inv_one, List.ofFn_const, List.prod_replicate,
    one_pow, mat_one, Matrix.trace_one, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    at h
  have h1 : ∀ g : Fin A → G, (∏ i, (w (g i) / plaquetteZ μ w : ℂ)) *
        ((d : ℂ)⁻¹ * character ρ (List.ofFn g).prod) =
      ((plaquetteZ μ w : ℂ) ^ A)⁻¹ * (d : ℂ)⁻¹ *
        ((∏ i, (w (g i) : ℂ)) * (mat ρ (List.ofFn fun i => g i).prod).trace) := by
    intro g
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    unfold character
    ring
  simp only [h1]
  rw [integral_const_mul, h, div_pow]
  calc ((plaquetteZ μ w : ℂ) ^ A)⁻¹ * (d : ℂ)⁻¹ * (coefficient μ w ρ ^ A * d) =
        coefficient μ w ρ ^ A / (plaquetteZ μ w : ℂ) ^ A * ((d : ℂ)⁻¹ * d) := by ring
    _ = coefficient μ w ρ ^ A / (plaquetteZ μ w : ℂ) ^ A := by
      rw [inv_mul_cancel₀ hd, mul_one]

end AreaLaw

section StringTension

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

omit [IsTopologicalGroup G] in
theorem norm_coefficient_le (μ : Measure G) [IsProbabilityMeasure μ]
    {w : G → ℝ} (hw : Continuous w) (hw0 : ∀ g, 0 ≤ w g)
    {ρ : G →* Matrix.unitaryGroup (Fin d) ℂ} (hd : 0 < d) :
    ‖coefficient μ w ρ‖ ≤ plaquetteZ μ w := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1 : ‖∫ g, (w g : ℂ) * character ρ g ∂μ‖ ≤ ∫ g, w g * d ∂μ := by
    refine norm_integral_le_of_norm_le
      ((integrable_of_continuous μ hw).mul_const _) (Filter.Eventually.of_forall fun g => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 g)]
    exact mul_le_mul_of_nonneg_left (norm_character_le ρ g) (hw0 g)
  rw [integral_mul_const] at h1
  unfold coefficient
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hd', mul_comm (d : ℝ)]
  exact h1

theorem norm_coefficient_lt (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {w : G → ℝ} (hw : Continuous w) (hw0 : ∀ g, 0 < w g)
    {ρ : G →* Matrix.unitaryGroup (Fin d) ℂ} (hρ : Continuous ρ) (hd : 0 < d)
    (hnt : ∃ g, ρ g ≠ 1) :
    ‖coefficient μ w ρ‖ < plaquetteZ μ w := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hdc : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hZ : 0 < plaquetteZ μ w :=
    integral_pos_of_integrable_nonneg_ne_zero (x := (1 : G)) hw (integrable_of_continuous μ hw)
      (fun g => (hw0 g).le) (hw0 1).ne'
  by_cases hc : coefficient μ w ρ = 0
  · rw [hc, norm_zero]
    exact hZ
  have hcn : 0 < ‖coefficient μ w ρ‖ := norm_pos_iff.mpr hc
  obtain ⟨u, hu, huc⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧
      u * coefficient μ w ρ = (‖coefficient μ w ρ‖ : ℂ) := by
    refine ⟨(‖coefficient μ w ρ‖ : ℂ) / coefficient μ w ρ, ?_, div_mul_cancel₀ _ hc⟩
    rw [norm_div, Complex.norm_real, norm_norm, div_self hcn.ne']
  have hbound : ∀ g, (u * character ρ g).re ≤ d := fun g => by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, hu, one_mul]
    exact norm_character_le ρ g
  have hcont : Continuous fun g => w g * (d - (u * character ρ g).re) :=
    hw.mul (continuous_const.sub
      (Complex.continuous_re.comp (continuous_const.mul (continuous_character hρ))))
  have hex : ∃ x, w x * (d - (u * character ρ x).re) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 : ∀ x, (u * character ρ x).re = d := fun x => by
      rcases mul_eq_zero.mp (hall x) with h | h
      · exact absurd h (hw0 x).ne'
      · linarith
    have h2 : u.re = 1 := by
      have h := h1 1
      rw [character_one, show (u * (d : ℂ)).re = u.re * d by simp] at h
      exact mul_right_cancel₀ hd'.ne' (h.trans (one_mul _).symm)
    have h3 : u.im = 0 := by
      have h := Complex.sq_norm u
      rw [hu, Complex.normSq_apply, h2] at h
      exact mul_self_eq_zero.mp (by linarith)
    have h4 : u = 1 := Complex.ext (by simpa using h2) (by simpa using h3)
    obtain ⟨g, hg⟩ := hnt
    have h5 := h1 g
    rw [h4, one_mul] at h5
    exact (character_re_lt ρ g hg).ne h5
  obtain ⟨x, hx⟩ := hex
  have hpos : 0 < ∫ g, w g * (d - (u * character ρ g).re) ∂μ :=
    integral_pos_of_integrable_nonneg_ne_zero hcont (integrable_of_continuous μ hcont)
      (fun g => mul_nonneg (hw0 g).le (sub_nonneg.mpr (hbound g))) hx
  have hci : Continuous fun g => u * ((w g : ℂ) * character ρ g) :=
    continuous_const.mul ((Complex.continuous_ofReal.comp hw).mul (continuous_character hρ))
  have hcr : Continuous fun g => (u * ((w g : ℂ) * character ρ g)).re :=
    Complex.continuous_re.comp hci
  have hre : ∫ g, (u * ((w g : ℂ) * character ρ g)).re ∂μ = d * ‖coefficient μ w ρ‖ := by
    have h1 : ∫ g, (u * ((w g : ℂ) * character ρ g)).re ∂μ =
        (∫ g, u * ((w g : ℂ) * character ρ g) ∂μ).re :=
      integral_re (𝕜 := ℂ) (integrable_of_continuous μ hci)
    have h2 : ∫ g, (w g : ℂ) * character ρ g ∂μ = d * coefficient μ w ρ := by
      unfold coefficient
      rw [mul_inv_cancel_left₀ hdc]
    rw [h1, integral_const_mul, h2, mul_left_comm, huc, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hsplit : ∫ g, w g * (d - (u * character ρ g).re) ∂μ =
      plaquetteZ μ w * d - d * ‖coefficient μ w ρ‖ := by
    rw [← hre, plaquetteZ, ← integral_mul_const, ← integral_sub
      ((integrable_of_continuous μ hw).mul_const _)
      (integrable_of_continuous μ hcr)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    change w g * (d - (u * character ρ g).re) = w g * d - (u * ((w g : ℂ) * character ρ g)).re
    rw [mul_left_comm u, Complex.re_ofReal_mul]
    ring
  rw [hsplit] at hpos
  nlinarith

theorem integral_character_eq_zero (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {ρ : G →* Matrix.unitaryGroup (Fin d) ℂ} (hρ : Continuous ρ) (hirr : IsIrreducible ρ)
    (hnt : ∃ g, ρ g ≠ 1) : ∫ g, character ρ g ∂μ = 0 := by
  have hdc : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hirr.1.ne'
  have hc : coefficient μ (fun _ => 1) ρ = (d : ℂ)⁻¹ * ∫ g, character ρ g ∂μ := by
    simp [coefficient]
  obtain ⟨g, hg⟩ := hnt
  have h1 := one_link_integral μ (w := fun _ => 1) continuous_const (fun _ _ => rfl) hρ hirr
    g⁻¹ 1
  have h2 := one_link_integral μ (w := fun _ => 1) continuous_const (fun _ _ => rfl) hρ hirr
    1 1
  have h3 := h1.symm.trans h2
  simp only [inv_inv, inv_one, Matrix.mul_one] at h3
  by_cases h0 : coefficient μ (fun _ => 1) ρ = 0
  · rw [hc] at h0
    exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hdc)
  · have h4 : character ρ g = d := by
      rw [← character_one ρ]
      exact mul_left_cancel₀ h0 h3
    have h5 := character_re_lt ρ g hg
    rw [h4, Complex.natCast_re] at h5
    exact absurd h5 (lt_irrefl _)

theorem coefficient_real (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {w : G → ℝ} (hinv : ∀ g, w g⁻¹ = w g) (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) :
    conj (coefficient μ w ρ) = coefficient μ w ρ := by
  have := haar_inv_invariant μ
  unfold coefficient
  rw [map_mul, map_inv₀, Complex.conj_natCast, ← integral_conj,
    ← integral_inv_eq_self (fun g => (w g : ℂ) * character ρ g) μ]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  change conj ((w g : ℂ) * character ρ g) = (w g⁻¹ : ℂ) * character ρ g⁻¹
  rw [map_mul, Complex.conj_ofReal, hinv, character_inv]

theorem wilson_coefficient_re_pos (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : 0 < β) {ρ : G →* Matrix.unitaryGroup (Fin d) ℂ} (hρ : Continuous ρ)
    (hirr : IsIrreducible ρ) (hnt : ∃ g, ρ g ≠ 1) :
    0 < (coefficient μ (wilsonWeight β ρ) ρ).re := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hirr.1
  have hχ := continuous_character hρ
  have hχr : Continuous fun g => (character ρ g).re := Complex.continuous_re.comp hχ
  have hw := continuous_wilsonWeight β hρ
  have hzero : ∫ g, (character ρ g).re ∂μ = 0 := by
    have h1 : ∫ g, (character ρ g).re ∂μ = (∫ g, character ρ g ∂μ).re :=
      integral_re (𝕜 := ℂ) (integrable_of_continuous μ hχ)
    rw [h1, integral_character_eq_zero μ hρ hirr hnt, Complex.zero_re]
  have hcont : Continuous fun g => (wilsonWeight β ρ g - 1) * (character ρ g).re :=
    (hw.sub continuous_const).mul hχr
  have hnonneg : ∀ g, 0 ≤ (wilsonWeight β ρ g - 1) * (character ρ g).re := by
    intro g
    rcases le_total 0 (character ρ g).re with h | h
    · exact mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hβ.le h))) h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ.le h))) h
  have hone : (wilsonWeight β ρ 1 - 1) * (character ρ 1).re ≠ 0 := by
    rw [wilsonWeight, character_one, Complex.natCast_re]
    exact (mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hβ hd'))) hd').ne'
  have hpos : 0 < ∫ g, (wilsonWeight β ρ g - 1) * (character ρ g).re ∂μ :=
    integral_pos_of_integrable_nonneg_ne_zero hcont (integrable_of_continuous μ hcont)
      hnonneg hone
  have hsplit : ∫ g, (wilsonWeight β ρ g - 1) * (character ρ g).re ∂μ =
      ∫ g, wilsonWeight β ρ g * (character ρ g).re ∂μ := by
    have hwχ : Continuous fun g => wilsonWeight β ρ g * (character ρ g).re := hw.mul hχr
    simp only [sub_mul, one_mul]
    rw [integral_sub (integrable_of_continuous μ hwχ) (integrable_of_continuous μ hχr), hzero,
      sub_zero]
  have hre : (∫ g, (wilsonWeight β ρ g : ℂ) * character ρ g ∂μ).re =
      ∫ g, wilsonWeight β ρ g * (character ρ g).re ∂μ := by
    have h1 : ∫ g, ((wilsonWeight β ρ g : ℂ) * character ρ g).re ∂μ =
        (∫ g, (wilsonWeight β ρ g : ℂ) * character ρ g ∂μ).re :=
      integral_re (𝕜 := ℂ)
        (integrable_of_continuous μ ((Complex.continuous_ofReal.comp hw).mul hχ))
    rw [← h1]
    simp only [Complex.re_ofReal_mul]
  have hform : (coefficient μ (wilsonWeight β ρ) ρ).re =
      (d : ℝ)⁻¹ * ∫ g, wilsonWeight β ρ g * (character ρ g).re ∂μ := by
    rw [← hre, coefficient, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      Complex.re_ofReal_mul]
  rw [hform, ← hsplit]
  exact mul_pos (inv_pos.mpr hd') hpos

noncomputable def stringTension (μ : Measure G) (w : G → ℝ)
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) : ℝ :=
  -Real.log (‖coefficient μ w ρ‖ / plaquetteZ μ w)

theorem stringTension_pos (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {w : G → ℝ} (hw : Continuous w) (hw0 : ∀ g, 0 < w g)
    {ρ : G →* Matrix.unitaryGroup (Fin d) ℂ} (hρ : Continuous ρ) (hd : 0 < d)
    (hnt : ∃ g, ρ g ≠ 1) (hc : coefficient μ w ρ ≠ 0) : 0 < stringTension μ w ρ := by
  have hlt := norm_coefficient_lt μ hw hw0 hρ hd hnt
  have hcn : 0 < ‖coefficient μ w ρ‖ := norm_pos_iff.mpr hc
  exact neg_pos.mpr (Real.log_neg (div_pos hcn (hcn.trans hlt))
    ((div_lt_one (hcn.trans hlt)).mpr hlt))

theorem norm_wilsonLoop_eq_exp [SecondCountableTopology G]
    (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {w : G → ℝ} (hw : Continuous w) (hcl : IsClassFunction w) (hw0 : ∀ g, 0 < w g)
    {ρ : G →* Matrix.unitaryGroup (Fin d) ℂ} (hρ : Continuous ρ) (hirr : IsIrreducible ρ)
    (hnt : ∃ g, ρ g ≠ 1) (hc : coefficient μ w ρ ≠ 0)
    {m n : ℕ} (a b : Fin (m + 1)) (hab : a ≤ b) (s t : Fin (n + 1)) (hst : s ≤ t) :
    ‖wilsonLoop μ w ρ m n a b s t‖ =
      Real.exp (-stringTension μ w ρ * ((((b : ℕ) - a) * ((t : ℕ) - s) : ℕ) : ℝ)) := by
  have hcn : 0 < ‖coefficient μ w ρ‖ := norm_pos_iff.mpr hc
  have hZ : 0 < plaquetteZ μ w := hcn.trans (norm_coefficient_lt μ hw hw0 hρ hirr.1 hnt)
  rw [wilsonLoop_eq μ hw hcl hZ.ne' hρ hirr a b hab s t hst, norm_pow, norm_div,
    Complex.norm_real, Real.norm_of_nonneg hZ.le, stringTension, neg_neg, mul_comm (Real.log _),
    Real.exp_natCast_mul, Real.exp_log (div_pos hcn hZ)]

theorem wilson_action_area_law [SecondCountableTopology G]
    (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : 0 < β) {ρ : G →* Matrix.unitaryGroup (Fin d) ℂ} (hρ : Continuous ρ)
    (hirr : IsIrreducible ρ) (hnt : ∃ g, ρ g ≠ 1) :
    0 < stringTension μ (wilsonWeight β ρ) ρ ∧
      ∀ {m n : ℕ} (a b : Fin (m + 1)), a ≤ b → ∀ s t : Fin (n + 1), s ≤ t →
        wilsonLoop μ (wilsonWeight β ρ) ρ m n a b s t =
          (Real.exp (-stringTension μ (wilsonWeight β ρ) ρ *
            ((((b : ℕ) - a) * ((t : ℕ) - s) : ℕ) : ℝ)) : ℂ) := by
  have hw := continuous_wilsonWeight β hρ
  have hw0 := wilsonWeight_pos β ρ
  have hre := wilson_coefficient_re_pos μ hβ hρ hirr hnt
  have hc : coefficient μ (wilsonWeight β ρ) ρ ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at hre
    exact lt_irrefl _ hre
  have hcn : 0 < ‖coefficient μ (wilsonWeight β ρ) ρ‖ := norm_pos_iff.mpr hc
  have hZ : 0 < plaquetteZ μ (wilsonWeight β ρ) :=
    hcn.trans (norm_coefficient_lt μ hw hw0 hρ hirr.1 hnt)
  refine ⟨stringTension_pos μ hw hw0 hρ hirr.1 hnt hc, fun a b hab s t hst => ?_⟩
  have hreal : ((coefficient μ (wilsonWeight β ρ) ρ).re : ℂ) =
      coefficient μ (wilsonWeight β ρ) ρ :=
    Complex.conj_eq_iff_re.mp (coefficient_real μ (wilsonWeight_inv β ρ) ρ)
  have hnorm : (‖coefficient μ (wilsonWeight β ρ) ρ‖ : ℂ) =
      coefficient μ (wilsonWeight β ρ) ρ := by
    have h1 : ‖coefficient μ (wilsonWeight β ρ) ρ‖ =
        (coefficient μ (wilsonWeight β ρ) ρ).re := by
      rw [← hreal, Complex.norm_real, Real.norm_of_nonneg hre.le, Complex.ofReal_re]
    rw [h1, hreal]
  rw [wilsonLoop_eq μ hw (wilsonWeight_classFunction β ρ) hZ.ne' hρ hirr a b hab s t hst,
    stringTension, neg_neg, mul_comm (Real.log _), Real.exp_natCast_mul,
    Real.exp_log (div_pos hcn hZ), Complex.ofReal_pow, Complex.ofReal_div, hnorm]

end StringTension

section SpecialUnitaryTwo

def su2Fundamental : Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix.unitaryGroup (Fin 2) ℂ :=
  Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup

theorem continuous_su2Fundamental : Continuous su2Fundamental :=
  continuous_induced_rng.mpr continuous_subtypeVal

noncomputable def su2Diagonal : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![Complex.I, 0; 0, -Complex.I], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.det_fin_two]⟩

noncomputable def su2Rotation : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![0, 1; -1, 0], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.det_fin_two]⟩

theorem su2_diagonal_mulVec (v : Fin 2 → ℂ) :
    mat su2Fundamental su2Diagonal *ᵥ v = ![Complex.I * v 0, -Complex.I * v 1] := by
  change !![Complex.I, 0; 0, -Complex.I] *ᵥ v = _
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem su2_rotation_mulVec (v : Fin 2 → ℂ) :
    mat su2Fundamental su2Rotation *ᵥ v = ![v 1, -v 0] := by
  change !![0, 1; -1, 0] *ᵥ v = _
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem su2_irreducible : IsIrreducible su2Fundamental := by
  refine ⟨two_pos, fun U hU => ?_⟩
  have h0 : ∀ v ∈ U, (![v 0, 0] : Fin 2 → ℂ) ∈ U := by
    intro v hv
    have h1 := hU su2Diagonal v hv
    rw [su2_diagonal_mulVec] at h1
    have h2 := U.smul_mem (1 / 2 : ℂ) (U.sub_mem hv (U.smul_mem Complex.I h1))
    convert h2 using 1
    ext i
    fin_cases i
    · change v 0 = (1 / 2 : ℂ) * (v 0 - Complex.I * (Complex.I * v 0))
      rw [← mul_assoc, Complex.I_mul_I]
      ring
    · change (0 : ℂ) = (1 / 2 : ℂ) * (v 1 - Complex.I * (-Complex.I * v 1))
      rw [← mul_assoc, mul_neg, Complex.I_mul_I]
      ring
  have hrot : ∀ v ∈ U, (![v 1, -v 0] : Fin 2 → ℂ) ∈ U := by
    intro v hv
    have h1 := hU su2Rotation v hv
    rwa [su2_rotation_mulVec] at h1
  have hfull : (![1, 0] : Fin 2 → ℂ) ∈ U → U = ⊤ := by
    intro he
    have he' := hrot _ he
    rw [Submodule.eq_top_iff']
    intro x
    have h1 := U.add_mem (U.smul_mem (x 0) he) (U.smul_mem (-x 1) he')
    convert h1 using 1
    ext i
    fin_cases i <;> simp
  by_cases hall : ∀ v ∈ U, v 0 = 0
  · left
    rw [Submodule.eq_bot_iff]
    intro v hv
    have h1 := hall _ (hrot v hv)
    ext i
    fin_cases i
    · exact hall v hv
    · simpa using h1
  · right
    push Not at hall
    obtain ⟨v, hv, hv0⟩ := hall
    apply hfull
    have h1 := U.smul_mem (v 0)⁻¹ (h0 v hv)
    convert h1 using 1
    ext i
    fin_cases i <;> simp [hv0]

theorem su2_nontrivial : ∃ g, su2Fundamental g ≠ 1 := by
  refine ⟨su2Rotation, fun h => ?_⟩
  have h1 : mat su2Fundamental su2Rotation = 1 := congrArg Subtype.val h
  have h2 : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) = 1 := h1
  have h3 := congrFun (congrFun h2 0) 1
  simp at h3

theorem su2_isTopologicalGroup :
    IsTopologicalGroup (Matrix.specialUnitaryGroup (Fin 2) ℂ) where
  continuous_inv :=
    continuous_induced_rng.mpr (continuous_star.comp continuous_subtypeVal)

theorem su2_wilson_action_area_law [MeasurableSpace (Matrix.specialUnitaryGroup (Fin 2) ℂ)]
    [BorelSpace (Matrix.specialUnitaryGroup (Fin 2) ℂ)]
    (μ : Measure (Matrix.specialUnitaryGroup (Fin 2) ℂ)) [μ.IsHaarMeasure]
    [IsProbabilityMeasure μ] {β : ℝ} (hβ : 0 < β) :
    0 < stringTension μ (wilsonWeight β su2Fundamental) su2Fundamental ∧
      ∀ {m n : ℕ} (a b : Fin (m + 1)), a ≤ b → ∀ s t : Fin (n + 1), s ≤ t →
        wilsonLoop μ (wilsonWeight β su2Fundamental) su2Fundamental m n a b s t =
          (Real.exp (-stringTension μ (wilsonWeight β su2Fundamental) su2Fundamental *
            ((((b : ℕ) - a) * ((t : ℕ) - s) : ℕ) : ℝ)) : ℂ) := by
  have := su2_isTopologicalGroup
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  have : SecondCountableTopology (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  exact wilson_action_area_law μ hβ continuous_su2Fundamental su2_irreducible su2_nontrivial

theorem trivial_representation_wilsonLoop {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] {w : G → ℝ}
    (hw : Continuous w) (hZ : plaquetteZ μ w ≠ 0) {m n : ℕ} (a b : Fin (m + 1))
    (s t : Fin (n + 1)) :
    wilsonLoop μ w (1 : G →* Matrix.unitaryGroup (Fin 1) ℂ) m n a b s t = 1 := by
  have h1 : ∀ g : G, character (1 : G →* Matrix.unitaryGroup (Fin 1) ℂ) g = 1 := by
    intro g
    simp [character, mat]
  have h2 : (partitionFunction μ w m n : ℂ) ≠ 0 := by
    rw [partitionFunction_eq μ hw]
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hZ)
  unfold wilsonLoop
  simp only [h1, Nat.cast_one, inv_one, mul_one]
  rw [integral_complex_ofReal]
  exact inv_mul_cancel₀ h2

end SpecialUnitaryTwo

assert_no_sorry schur
assert_no_sorry haar_right_invariant
assert_no_sorry meanMatrix_eq_scalar
assert_no_sorry row_integral
assert_no_sorry horizontal_integral
assert_no_sorry partitionFunction_eq
assert_no_sorry wilsonLoop_eq
assert_no_sorry plaquette_product_expectation
assert_no_sorry norm_coefficient_le
assert_no_sorry norm_coefficient_lt
assert_no_sorry norm_wilsonLoop_eq_exp
assert_no_sorry wilson_action_area_law
assert_no_sorry su2_wilson_action_area_law
assert_no_sorry trivial_representation_wilsonLoop

assert_pure_kernel schur
assert_pure_kernel haar_right_invariant
assert_pure_kernel meanMatrix_eq_scalar
assert_pure_kernel row_integral
assert_pure_kernel horizontal_integral
assert_pure_kernel partitionFunction_eq
assert_pure_kernel wilsonLoop_eq
assert_pure_kernel plaquette_product_expectation
assert_pure_kernel norm_coefficient_le
assert_pure_kernel norm_coefficient_lt
assert_pure_kernel norm_wilsonLoop_eq_exp
assert_pure_kernel wilson_action_area_law
assert_pure_kernel su2_wilson_action_area_law
assert_pure_kernel trivial_representation_wilsonLoop

end PhysProof.TwoDimensionalLatticeGauge
