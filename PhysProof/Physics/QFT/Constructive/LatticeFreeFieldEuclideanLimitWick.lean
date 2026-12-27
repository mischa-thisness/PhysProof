import PhysProof.Linter
import Mathlib.Data.Fintype.Perm
import PhysProof.Physics.QFT.Constructive.LatticeFreeFieldEuclideanLimit

/-! Lattice Free Field, Wick Functions — For m > 0 the n-point functions that Wick's formula gives for the momentum-space two-point form tend to Euclidean invariant ones; no measure on fields is constructed. -/

noncomputable section

namespace PhysProof.LatticeFreeField

open MeasureTheory Filter Topology Real
open scoped FourierTransform SchwartzMap

def pairings (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ => ∀ i, σ i ≠ i ∧ σ (σ i) = i

def wickSum {n : ℕ} (S : Fin n → Fin n → ℂ) : ℂ :=
  ∑ σ ∈ pairings n, ∏ i with i < σ i, S i (σ i)

def latticeCorrelation {d n : ℕ} (a m : ℝ) (f : Fin n → Space d → ℂ) : ℂ :=
  wickSum fun i j => latticeTwoPoint a m (f i) (f j)

def continuumCorrelation {d n : ℕ} (m : ℝ) (f : Fin n → Space d → ℂ) : ℂ :=
  wickSum fun i j => continuumTwoPoint m (f i) (f j)

def latticeGenerating {d : ℕ} (a m : ℝ) (f : Space d → ℂ) : ℂ :=
  Complex.exp (-(1 / 2) * latticeTwoPoint a m f f)

def continuumGenerating {d : ℕ} (m : ℝ) (f : Space d → ℂ) : ℂ :=
  Complex.exp (-(1 / 2) * continuumTwoPoint m f f)

variable {d n : ℕ} {a m : ℝ}

theorem wickSum_zero (S : Fin 0 → Fin 0 → ℂ) : wickSum S = 1 := by
  have h : pairings 0 = {1} := by decide
  simp [wickSum, h]

theorem wickSum_two (S : Fin 2 → Fin 2 → ℂ) : wickSum S = S 0 1 := by
  have h : pairings 2 = {Equiv.swap 0 1} := by decide
  have h2 : (Finset.univ.filter fun i : Fin 2 => i < Equiv.swap (0 : Fin 2) 1 i) = {0} := by decide
  rw [wickSum, h, Finset.sum_singleton, h2, Finset.prod_singleton, Equiv.swap_apply_left]

theorem wickSum_three (S : Fin 3 → Fin 3 → ℂ) : wickSum S = 0 := by
  have h : pairings 3 = ∅ := by decide
  simp [wickSum, h]

theorem wickSum_four (S : Fin 4 → Fin 4 → ℂ) :
    wickSum S = S 0 1 * S 2 3 + S 0 2 * S 1 3 + S 0 3 * S 1 2 := by
  have h : pairings 4 = {Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
      Equiv.swap 0 3 * Equiv.swap 1 2} := by decide
  have h1 : (Finset.univ.filter fun i : Fin 4 =>
      i < (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) i) = {0, 2} := by decide
  have h2 : (Finset.univ.filter fun i : Fin 4 =>
      i < (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) i) = {0, 1} := by decide
  have h3 : (Finset.univ.filter fun i : Fin 4 =>
      i < (Equiv.swap 0 3 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) i) = {0, 1} := by decide
  have v1 : (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 0 = 1 := by decide
  have v2 : (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 := by decide
  have v3 : (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 0 = 2 := by decide
  have v4 : (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 1 = 3 := by decide
  have v5 : (Equiv.swap 0 3 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 0 = 3 := by decide
  have v6 : (Equiv.swap 0 3 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 1 = 2 := by decide
  rw [wickSum, h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, h1, h2, h3, Finset.prod_pair (by decide), Finset.prod_pair (by decide),
    Finset.prod_pair (by decide), v1, v2, v3, v4, v5, v6, add_assoc]

theorem wickSum_tendsto {ι : Type*} {l : Filter ι} {S : ι → Fin n → Fin n → ℂ}
    {T : Fin n → Fin n → ℂ} (h : ∀ i j, Tendsto (fun a => S a i j) l (𝓝 (T i j))) :
    Tendsto (fun a => wickSum (S a)) l (𝓝 (wickSum T)) := by
  unfold wickSum
  exact tendsto_finsetSum _ fun σ _ => tendsto_finsetProd _ fun i _ => h i (σ i)

theorem latticeCorrelation_tendsto_free_field (hm : 0 < m) (f : Fin n → 𝓢(Space d, ℂ)) :
    Tendsto (fun a : ℝ => latticeCorrelation a m fun i => (f i : Space d → ℂ)) (𝓝[>] 0)
      (𝓝 (continuumCorrelation m fun i => (f i : Space d → ℂ))) :=
  wickSum_tendsto fun i j => latticeTwoPoint_tendsto_free_field hm (f i) (f j)

theorem continuumCorrelation_euclidean_invariant (m : ℝ) (E : Space d ≃ᵃⁱ[ℝ] Space d)
    (f : Fin n → Space d → ℂ) :
    continuumCorrelation m (fun i => f i ∘ E) = continuumCorrelation m f := by
  simp only [continuumCorrelation, continuumTwoPoint_euclidean_invariant]

theorem latticeCorrelation_symmetry_recovery_free_field (hm : 0 < m)
    (E : Space d ≃ᵃⁱ[ℝ] Space d) (f : Fin n → 𝓢(Space d, ℂ)) :
    Tendsto (fun a : ℝ => latticeCorrelation a m (fun i => (moveTest E (f i) : Space d → ℂ)) -
      latticeCorrelation a m fun i => (f i : Space d → ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have h := (latticeCorrelation_tendsto_free_field hm fun i => moveTest E (f i)).sub
    (latticeCorrelation_tendsto_free_field hm f)
  simp only [coe_moveTest] at h ⊢
  rwa [continuumCorrelation_euclidean_invariant, sub_self] at h

theorem latticeGenerating_tendsto_free_field (hm : 0 < m) (f : 𝓢(Space d, ℂ)) :
    Tendsto (fun a : ℝ => latticeGenerating a m f) (𝓝[>] 0) (𝓝 (continuumGenerating m f)) :=
  (Complex.continuous_exp.tendsto _).comp
    ((latticeTwoPoint_tendsto_free_field hm f f).const_mul _)

theorem continuumGenerating_euclidean_invariant (m : ℝ) (E : Space d ≃ᵃⁱ[ℝ] Space d)
    (f : Space d → ℂ) : continuumGenerating m (f ∘ E) = continuumGenerating m f := by
  rw [continuumGenerating, continuumTwoPoint_euclidean_invariant, continuumGenerating]

theorem latticeWeight_neg (a m : ℝ) (p : Space d) :
    latticeWeight a m (-p) = latticeWeight a m p := by
  have hs : latticeSymbol a (-p) = latticeSymbol a p := by simp [latticeSymbol]
  by_cases hp : p ∈ brillouinZone d a
  · have hp' : -p ∈ brillouinZone d a := by simpa [brillouinZone] using hp
    simp [latticeWeight, hp, hp', hs]
  · have hp' : -p ∉ brillouinZone d a := by simpa [brillouinZone] using hp
    simp [latticeWeight, hp, hp']

theorem latticeTwoPoint_comm (a m : ℝ) (f g : Space d → ℂ) :
    latticeTwoPoint a m f g = latticeTwoPoint a m g f := by
  unfold latticeTwoPoint
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [smul_neg, latticeWeight_neg, neg_neg]
  ring

theorem continuumTwoPoint_comm (m : ℝ) (f g : Space d → ℂ) :
    continuumTwoPoint m f g = continuumTwoPoint m g f := by
  unfold continuumTwoPoint
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [continuumWeight, smul_neg, norm_neg, neg_neg]
  ring

theorem fourier_real_neg {f : Space d → ℂ} (hf : ∀ x, star (f x) = f x) (ξ : Space d) :
    𝓕 f (-ξ) = star (𝓕 f ξ) := by
  rw [Real.fourier_eq', Real.fourier_eq', Complex.star_def, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hx : (starRingEnd ℂ) (f x) = f x := hf x
  have h2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
  simp [← Complex.exp_conj, hx, h2]

theorem latticeTwoPoint_self_eq (a m : ℝ) {f : Space d → ℂ} (hf : ∀ x, star (f x) = f x) :
    latticeTwoPoint a m f f =
      ((∫ ξ : Space d, latticeWeight a m ((2 * π) • ξ) * ‖𝓕 f ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [latticeTwoPoint, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [fourier_real_neg hf, Complex.star_def, Complex.conj_mul']
  push_cast
  ring

theorem latticeTwoPoint_self_nonneg (a m : ℝ) {f : Space d → ℂ}
    (hf : ∀ x, star (f x) = f x) :
    0 ≤ (latticeTwoPoint a m f f).re ∧ (latticeTwoPoint a m f f).im = 0 := by
  rw [latticeTwoPoint_self_eq a m hf]
  refine ⟨?_, Complex.ofReal_im _⟩
  rw [Complex.ofReal_re]
  exact integral_nonneg fun ξ => mul_nonneg (latticeWeight_nonneg a m _) (sq_nonneg _)

end PhysProof.LatticeFreeField

assert_no_sorry PhysProof.LatticeFreeField.wickSum_four
assert_no_sorry PhysProof.LatticeFreeField.latticeCorrelation_tendsto_free_field
assert_no_sorry PhysProof.LatticeFreeField.continuumCorrelation_euclidean_invariant
assert_no_sorry PhysProof.LatticeFreeField.latticeCorrelation_symmetry_recovery_free_field
assert_no_sorry PhysProof.LatticeFreeField.latticeGenerating_tendsto_free_field
assert_no_sorry PhysProof.LatticeFreeField.continuumGenerating_euclidean_invariant
assert_no_sorry PhysProof.LatticeFreeField.latticeTwoPoint_comm
assert_no_sorry PhysProof.LatticeFreeField.latticeTwoPoint_self_nonneg
assert_pure_kernel PhysProof.LatticeFreeField.wickSum_four
assert_pure_kernel PhysProof.LatticeFreeField.latticeCorrelation_tendsto_free_field
assert_pure_kernel PhysProof.LatticeFreeField.continuumCorrelation_euclidean_invariant
assert_pure_kernel PhysProof.LatticeFreeField.latticeCorrelation_symmetry_recovery_free_field
assert_pure_kernel PhysProof.LatticeFreeField.latticeGenerating_tendsto_free_field
assert_pure_kernel PhysProof.LatticeFreeField.continuumGenerating_euclidean_invariant
assert_pure_kernel PhysProof.LatticeFreeField.latticeTwoPoint_comm
assert_pure_kernel PhysProof.LatticeFreeField.latticeTwoPoint_self_nonneg
