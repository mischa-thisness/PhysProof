import Mathlib.Tactic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import PhysProof.Physics.QFT.Axioms.WightmanAxioms
import Mathlib.Util.AssertNoSorry

/-! OS Axioms — Euclidean axioms: reflection positivity, Euclidean invariance, regularity. -/

namespace PhysProof

abbrev EuclideanSpace4 := EuclideanSpace ℝ (Fin 4)

def timeReflection : EuclideanSpace4 → EuclideanSpace4 :=
  fun x =>
    let e := WithLp.equiv 2 (∀ _ : Fin 4, ℝ)
    e.symm (Function.update (e x) 0 (-(e x 0)))

def positiveHalfSpace : Set EuclideanSpace4 :=
  {x | x 0 > 0}

def SchwingerFunction (n : ℕ) : Type :=
  (EuclideanSpace ℝ (Fin (4 * n)) → ℝ) → ℝ

def euclideanTransformPoint
    (R : Matrix (Fin 4) (Fin 4) ℝ) (a : EuclideanSpace4)
    (x : EuclideanSpace4) : EuclideanSpace4 :=
  let e := WithLp.equiv 2 (∀ _ : Fin 4, ℝ)
  e.symm (fun i => (∑ j, R i j * e x j) + e a i)

def euclideanTransformTestFn (n : ℕ)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (a : EuclideanSpace4)
    (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ) :
    EuclideanSpace ℝ (Fin (4 * n)) → ℝ :=
  fun x =>
    let e := WithLp.equiv 2 (∀ _ : Fin (4 * n), ℝ)
    let ex := e x
    let invTransformed : Fin (4 * n) → ℝ := fun i =>
      let blockIdx := (i : ℕ) / 4
      let compIdx := (i : ℕ) % 4
      let ea := WithLp.equiv 2 (∀ _ : Fin 4, ℝ) a
      ∑ j : Fin 4, R j ⟨compIdx, by omega⟩ *
        (ex ⟨blockIdx * 4 + j, by omega⟩ - ea j)
    f (e.symm invTransformed)

def reflectTestFn (n : ℕ)
    (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ) :
    EuclideanSpace ℝ (Fin (4 * n)) → ℝ :=
  fun x =>
    let e := WithLp.equiv 2 (∀ _ : Fin (4 * n), ℝ)
    let ex := e x
    let reflected : Fin (4 * n) → ℝ := fun i =>
      if (i : ℕ) % 4 = 0 then -(ex i) else ex i
    f (e.symm reflected)

def supportedInPositiveTime (n : ℕ)
    (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin (4 * n))),
    (∃ (k : Fin n), (WithLp.equiv 2 (∀ _ : Fin (4 * n), ℝ) x)
      ⟨4 * (k : ℕ), by omega⟩ ≤ 0) →
    f x = 0

def permuteTestFn (n : ℕ) (σ : Equiv.Perm (Fin n))
    (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ) :
    EuclideanSpace ℝ (Fin (4 * n)) → ℝ :=
  fun x =>
    let e := WithLp.equiv 2 (∀ _ : Fin (4 * n), ℝ)
    let ex := e x
    let permuted : Fin (4 * n) → ℝ := fun i =>
      let blockIdx := (i : ℕ) / 4
      let compIdx := (i : ℕ) % 4
      let srcBlock := (σ.symm ⟨blockIdx, by omega⟩ : Fin n)
      ex ⟨4 * (srcBlock : ℕ) + compIdx, by omega⟩
    f (e.symm permuted)

def combineNPoints (n : ℕ) (points : Fin n → EuclideanSpace4) :
    EuclideanSpace ℝ (Fin (4 * n)) :=
  (WithLp.equiv 2 (Fin (4 * n) → ℝ)).symm fun i =>
    let blockIdx := (i : ℕ) / 4
    let compIdx := (i : ℕ) % 4
    WithLp.equiv 2 (Fin 4 → ℝ) (points ⟨blockIdx, by omega⟩) ⟨compIdx, by omega⟩

def translateLastBlock (n k : ℕ) (_hk : k ≤ n)
    (a : Fin 3 → ℝ)
    (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ) :
    EuclideanSpace ℝ (Fin (4 * n)) → ℝ :=
  fun x =>
    let e := WithLp.equiv 2 (∀ _ : Fin (4 * n), ℝ)
    let ex := e x
    let shifted : Fin (4 * n) → ℝ := fun i =>
      let blockIdx := (i : ℕ) / 4
      let compIdx := (i : ℕ) % 4
      if blockIdx ≥ k ∧ compIdx ≥ 1 then
        ex i - a ⟨compIdx - 1, by omega⟩
      else
        ex i
    f (e.symm shifted)

structure OSTheory where
  schwingerFn : (n : ℕ) → SchwingerFunction n
  schwinger_zero : schwingerFn 0 (fun _ => 1) = 1

  schwinger_linear :
    ∀ (n : ℕ) (a b : ℝ) (f g : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
      schwingerFn n (a • f + b • g) = a * schwingerFn n f + b * schwingerFn n g

  euclidean_covariance :
    ∀ (n : ℕ) (R : Matrix (Fin 4) (Fin 4) ℝ),
      R * R.transpose = 1 →
      ∀ (a : EuclideanSpace4) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
        schwingerFn n (euclideanTransformTestFn n R a f) = schwingerFn n f

  reflection_positivity :
    ∀ (N : ℕ) (f : Fin N → (EuclideanSpace4 → ℝ))
      (c : Fin N → ℝ),
      (∀ j, supportedInPositiveTime 1
        (fun x => f j ((WithLp.equiv 2 (Fin 4 → ℝ)).symm
          (fun k => WithLp.equiv 2 (Fin (4 * 1) → ℝ) x ⟨k, by omega⟩)))) →
      0 ≤ ∑ i : Fin N, ∑ j : Fin N,
        c i * c j *
        schwingerFn 2 (fun p =>
          let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
          let x : EuclideanSpace4 :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
          let y : EuclideanSpace4 :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
          f i (timeReflection x) * f j y)

  permutation_symmetry :
    ∀ (n : ℕ) (σ : Equiv.Perm (Fin n))
      (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
      schwingerFn n (permuteTestFn n σ f) = schwingerFn n f

  cluster_decomposition :
    ∀ (n k : ℕ) (hk : k < n)
      (f : EuclideanSpace ℝ (Fin (4 * k)) → ℝ)
      (g : EuclideanSpace ℝ (Fin (4 * (n - k))) → ℝ)
      (h : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
      (∀ x, h x = f ((WithLp.equiv 2 (Fin (4 * k) → ℝ)).symm
          (fun i => WithLp.equiv 2 (Fin (4 * n) → ℝ) x ⟨i, by omega⟩)) *
        g ((WithLp.equiv 2 (Fin (4 * (n - k)) → ℝ)).symm
          (fun i => WithLp.equiv 2 (Fin (4 * n) → ℝ) x ⟨4 * k + i, by omega⟩))) →
      ∀ (ε : ℝ), 0 < ε →
        ∃ (R : ℝ), 0 < R ∧
          ∀ (a : Fin 3 → ℝ), ∑ i, a i ^ 2 > R ^ 2 →
            |schwingerFn n (translateLastBlock n k (le_of_lt hk) a h)
              - schwingerFn k f * schwingerFn (n - k) g| < ε

  temperedness :
    ∀ (g f : EuclideanSpace ℝ (Fin 4) → ℝ),
      (∀ x, f x ≠ 0 → x ∈ positiveHalfSpace) →
      ∃ M : ℝ, ∀ (s : ℝ), 0 ≤ s →
        |schwingerFn 2 (fun p =>
          let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
          let x : EuclideanSpace ℝ (Fin 4) :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
          let y : EuclideanSpace ℝ (Fin 4) :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
          let y' : EuclideanSpace ℝ (Fin 4) :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm
              (fun k => if k = (0 : Fin 4) then
                WithLp.equiv 2 (Fin 4 → ℝ) y k - s
              else WithLp.equiv 2 (Fin 4 → ℝ) y k)
          g x * f y')| ≤ M

def isReflectionPositive
    (μ : MeasureTheory.Measure (EuclideanSpace4 → ℝ)) : Prop :=
  ∀ (F : (EuclideanSpace4 → ℝ) → ℂ),
    Measurable F →
    (∀ (φ₁ φ₂ : EuclideanSpace4 → ℝ),
      (∀ x ∈ positiveHalfSpace, φ₁ x = φ₂ x) → F φ₁ = F φ₂) →
    0 ≤ (∫ φ, starRingEnd ℂ (F (φ ∘ timeReflection)) * F φ ∂μ).re

def combinePoints (x y : EuclideanSpace4) :
    EuclideanSpace ℝ (Fin (4 * 2)) :=
  (WithLp.equiv 2 (Fin (4 * 2) → ℝ)).symm fun i =>
    if h : (i : ℕ) < 4 then
      WithLp.equiv 2 (Fin 4 → ℝ) x ⟨i, h⟩
    else
      WithLp.equiv 2 (Fin 4 → ℝ) y ⟨(i : ℕ) - 4, by omega⟩

def OSTheory.hasMassGap (os : OSTheory) (Δ : ℝ) : Prop :=
  0 < Δ ∧
  ∃ (C : ℝ) (K : EuclideanSpace ℝ (Fin (4 * 2)) → ℝ),
    (∀ f : EuclideanSpace ℝ (Fin (4 * 2)) → ℝ,
      os.schwingerFn 2 f = ∫ p, K p * f p) ∧
    ∀ (x y : EuclideanSpace4),
      |K (combinePoints x y)| ≤ C * Real.exp (-Δ * |x 0 - y 0|)

def OSTheory.hasMassGapWithConstant (os : OSTheory) (Δ C : ℝ) : Prop :=
  0 < Δ ∧ 0 < C ∧
  ∃ (K : EuclideanSpace ℝ (Fin (4 * 2)) → ℝ),
    (∀ f : EuclideanSpace ℝ (Fin (4 * 2)) → ℝ,
      os.schwingerFn 2 f = ∫ p, K p * f p) ∧
    ∀ (x y : EuclideanSpace4),
      |K (combinePoints x y)| ≤ C * Real.exp (-Δ * |x 0 - y 0|)

theorem OSTheory.hasMassGap_of_hasMassGapWithConstant
    {os : OSTheory} {Δ C : ℝ} (h : os.hasMassGapWithConstant Δ C) :
    os.hasMassGap Δ := by
  obtain ⟨hΔ, _hC, K, hrep, hdec⟩ := h
  exact ⟨hΔ, C, K, hrep, hdec⟩

noncomputable def trivialSchwingerFunction (n : ℕ) : SchwingerFunction n :=
  if n = 0 then fun f => f 0 else fun _ => 0

theorem trivialSchwingerFunction_zero
    (f : EuclideanSpace ℝ (Fin (4 * 0)) → ℝ) :
    trivialSchwingerFunction 0 f = f 0 := by
  unfold trivialSchwingerFunction; simp

theorem trivialSchwingerFunction_pos {n : ℕ} (hn : n ≠ 0)
    (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ) :
    trivialSchwingerFunction n f = 0 := by
  unfold trivialSchwingerFunction; simp [hn]

noncomputable def trivialOSTheory : OSTheory where
  schwingerFn := trivialSchwingerFunction
  schwinger_zero := by rw [trivialSchwingerFunction_zero]
  schwinger_linear := by
    intro n a b f g
    by_cases hn : n = 0
    · subst hn
      simp [trivialSchwingerFunction_zero, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
    · simp [trivialSchwingerFunction_pos hn]
  euclidean_covariance := by
    intro n R _hR a f
    by_cases hn : n = 0
    · subst hn
      rw [trivialSchwingerFunction_zero, trivialSchwingerFunction_zero]
      simp only [euclideanTransformTestFn]
      congr 1; ext ⟨i, hi⟩; exact absurd hi (by omega)
    · rw [trivialSchwingerFunction_pos hn, trivialSchwingerFunction_pos hn]
  reflection_positivity := by
    intro N f c _hsupp
    have h2 : ∀ (i j : Fin N),
        c i * c j * trivialSchwingerFunction 2 (fun p =>
          let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
          let x : EuclideanSpace4 :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
          let y : EuclideanSpace4 :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm
              (fun k => e ⟨4 + k, by omega⟩)
          f i (timeReflection x) * f j y) = 0 := by
      intro i j
      rw [trivialSchwingerFunction_pos (show (2 : ℕ) ≠ 0 by omega)]; ring
    simp_rw [h2, Finset.sum_const_zero]; norm_num
  permutation_symmetry := by
    intro n σ f
    by_cases hn : n = 0
    · subst hn
      rw [trivialSchwingerFunction_zero, trivialSchwingerFunction_zero]
      unfold permuteTestFn; congr 1
    · rw [trivialSchwingerFunction_pos hn, trivialSchwingerFunction_pos hn]
  cluster_decomposition := by
    intro n k hk f g h _hfact ε hε
    refine ⟨1, one_pos, fun a _ha => ?_⟩
    have hn : n ≠ 0 := by omega
    have hSn := trivialSchwingerFunction_pos hn
      (translateLastBlock n k (le_of_lt hk) a h)
    have hProd : trivialSchwingerFunction k f *
        trivialSchwingerFunction (n - k) g = 0 := by
      apply mul_eq_zero.mpr
      by_cases hk0 : k = 0
      · right; exact trivialSchwingerFunction_pos (show n - k ≠ 0 by omega) g
      · left; exact trivialSchwingerFunction_pos hk0 f
    rw [hSn, hProd, sub_self, abs_zero]; exact hε
  temperedness := by
    intro g f _hf
    exact ⟨0, fun s _hs => by
      rw [trivialSchwingerFunction_pos (show (2 : ℕ) ≠ 0 by omega)]; simp⟩

theorem trivialOSTheory_hasMassGap {Δ : ℝ} (hΔ : 0 < Δ) :
    trivialOSTheory.hasMassGap Δ := by
  refine ⟨hΔ, 1, fun _ => 0, ?_, ?_⟩
  · intro f
    change trivialSchwingerFunction 2 f = ∫ p, 0 * f p
    rw [trivialSchwingerFunction_pos (show (2 : ℕ) ≠ 0 by omega)]
    simp
  · intro x y
    simp only [abs_zero, one_mul]
    exact le_of_lt (Real.exp_pos _)

theorem trivialOSTheory_hasMassGapWithConstant {Δ : ℝ} (hΔ : 0 < Δ) :
    trivialOSTheory.hasMassGapWithConstant Δ 1 := by
  refine ⟨hΔ, one_pos, fun _ => 0, ?_, ?_⟩
  · intro f
    change trivialSchwingerFunction 2 f = ∫ p, 0 * f p
    rw [trivialSchwingerFunction_pos (show (2 : ℕ) ≠ 0 by omega)]
    simp
  · intro x y
    simp only [abs_zero, one_mul]
    exact le_of_lt (Real.exp_pos _)

theorem linear_functional_ne_junk_totalised_integral
    (S : (EuclideanSpace ℝ (Fin 8) → ℝ) → ℝ)
    (K : EuclideanSpace ℝ (Fin 8) → ℝ)
    (hlin : ∀ (a b : ℝ) (f g : EuclideanSpace ℝ (Fin 8) → ℝ),
      S (a • f + b • g) = a * S f + b * S g)
    (hrep : ∀ f, S f = ∫ p, K p * f p)
    (f g : EuclideanSpace ℝ (Fin 8) → ℝ)
    (hf : (∫ p, K p * f p) ≠ 0)
    (hg : ¬ MeasureTheory.Integrable (fun p => K p * g p))
    (hfg : ¬ MeasureTheory.Integrable (fun p => K p * (f + g) p)) :
    False := by
  have h1 : S g = 0 := by rw [hrep]; exact MeasureTheory.integral_undef hg
  have h2 : S (f + g) = 0 := by rw [hrep]; exact MeasureTheory.integral_undef hfg
  have h3 : S ((1:ℝ) • f + (1:ℝ) • g) = 1 * S f + 1 * S g := hlin 1 1 f g
  simp only [one_smul, one_mul] at h3
  rw [h2, h1] at h3
  rw [hrep] at h3
  rw [add_zero] at h3
  exact hf h3.symm

assert_no_sorry linear_functional_ne_junk_totalised_integral

end PhysProof

namespace PhysProof
assert_no_sorry timeReflection
end PhysProof
