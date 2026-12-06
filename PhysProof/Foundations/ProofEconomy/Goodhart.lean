import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Goodhart Divergence (proxies and goals) — Goodhart's law and Tao's goal-divergence slide, as theorems. Companion paper: Proof Indigestion, Compiled. -/

set_option linter.style.longLine false

namespace PhysProof.ProofEconomy

open Set

variable {S : Type*}

def AlignedOn (p v : S → ℝ) (A : Set S) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, (p x ≤ p y ↔ v x ≤ v y)

def FaithfulProxy {ι : Type*} (p : S → ℝ) (G : ι → S → ℝ) (A : Set S) : Prop :=
  ∀ x ∈ A, IsMaxOn p A x → ∀ i, IsMaxOn (G i) A x

theorem isMaxOn_iff_of_alignedOn {p v : S → ℝ} {A : Set S}
    (h : AlignedOn p v A) {x : S} (hx : x ∈ A) :
    IsMaxOn p A x ↔ IsMaxOn v A x := by
  rw [isMaxOn_iff, isMaxOn_iff]
  constructor
  · intro hp y hy; exact (h y hy x hx).mp (hp y hy)
  · intro hv y hy; exact (h y hy x hx).mpr (hv y hy)

theorem no_faithful_proxy_of_no_common_optimum {ι : Type*} {G : ι → S → ℝ} {A : Set S}
    (hno : ¬ ∃ z ∈ A, ∀ i, IsMaxOn (G i) A z)
    (p : S → ℝ) (hf : FaithfulProxy p G A) :
    ¬ ∃ x ∈ A, IsMaxOn p A x := by
  rintro ⟨x, hx, hmax⟩
  exact hno ⟨x, hx, hf x hx hmax⟩

theorem common_optimum_of_faithfulProxy {ι : Type*} {p : S → ℝ} {G : ι → S → ℝ} {A : Set S}
    (hf : FaithfulProxy p G A) {x : S} (hx : x ∈ A) (hmax : IsMaxOn p A x) :
    ∃ z ∈ A, ∀ i, IsMaxOn (G i) A z :=
  ⟨x, hx, hf x hx hmax⟩

def countProxy (x : ℝ) : ℝ := x

noncomputable def regimeValue (x : ℝ) : ℝ := if x ≤ 1 then x else 2 - x

def naturalRegime : Set ℝ := Icc 0 1

def extendedRegime : Set ℝ := Icc 0 2

theorem regimeValue_eq_on_natural {x : ℝ} (hx : x ∈ naturalRegime) :
    regimeValue x = countProxy x := by
  simp only [regimeValue, countProxy, if_pos hx.2]

theorem alignedOn_naturalRegime : AlignedOn countProxy regimeValue naturalRegime := by
  intro x hx y hy
  rw [regimeValue_eq_on_natural hx, regimeValue_eq_on_natural hy]

theorem regimeValue_of_one_lt {x : ℝ} (hx : 1 < x) : regimeValue x = 2 - x := by
  simp only [regimeValue, if_neg (not_le.mpr hx)]

theorem goodhart_decoupling (B : ℝ) :
    ∃ x : ℝ, B < countProxy x ∧ regimeValue x < -B := by
  refine ⟨max (B + 3) 3, ?_, ?_⟩
  · have : B + 3 ≤ max (B + 3) 3 := le_max_left _ _
    simp only [countProxy]; linarith
  · have h3 : (3 : ℝ) ≤ max (B + 3) 3 := le_max_right _ _
    have hgt : (1 : ℝ) < max (B + 3) 3 := by linarith
    have hB : B + 3 ≤ max (B + 3) 3 := le_max_left _ _
    rw [regimeValue_of_one_lt hgt]
    linarith

noncomputable def twoGoals : Bool → ℝ → ℝ
  | true => countProxy
  | false => regimeValue

theorem goals_share_max_on_regime :
    ∀ i, IsMaxOn (twoGoals i) naturalRegime 1 := by
  intro i
  rw [isMaxOn_iff]
  intro x hx
  cases i with
  | true => exact hx.2
  | false =>
      simp only [twoGoals]
      rw [regimeValue_eq_on_natural hx,
        regimeValue_eq_on_natural (by constructor <;> norm_num : (1:ℝ) ∈ naturalRegime)]
      exact hx.2

theorem goals_have_no_common_max_on_extended :
    ¬ ∃ z ∈ extendedRegime, ∀ i, IsMaxOn (twoGoals i) extendedRegime z := by
  rintro ⟨z, _hz, hmax⟩
  have h2 : (2 : ℝ) ≤ z := by
    have := (isMaxOn_iff.mp (hmax true)) 2 (by constructor <;> norm_num)
    simpa [twoGoals, countProxy] using this
  have hz1 : (1 : ℝ) < z := by linarith
  have hval : regimeValue z = 2 - z := regimeValue_of_one_lt hz1
  have h1 := (isMaxOn_iff.mp (hmax false)) 1 (by constructor <;> norm_num)
  simp only [twoGoals] at h1
  rw [regimeValue_eq_on_natural (by constructor <;> norm_num : (1:ℝ) ∈ naturalRegime),
    hval] at h1
  simp only [countProxy] at h1
  linarith

theorem tao_divergence :
    (∀ i, IsMaxOn (twoGoals i) naturalRegime 1) ∧
    (∀ p : ℝ → ℝ, FaithfulProxy p twoGoals extendedRegime →
      ¬ ∃ x ∈ extendedRegime, IsMaxOn p extendedRegime x) :=
  ⟨goals_share_max_on_regime,
   fun p hf => no_faithful_proxy_of_no_common_optimum goals_have_no_common_max_on_extended p hf⟩

example : ∃ x : ℝ, 100 < countProxy x ∧ regimeValue x < -100 := goodhart_decoupling 100

example : regimeValue 1 = 1 ∧ regimeValue 2 = 0 := by
  constructor
  · simp [regimeValue]
  · rw [regimeValue_of_one_lt (by norm_num)]; norm_num

example : ∀ x ∈ naturalRegime, ∀ y ∈ naturalRegime,
    (countProxy x ≤ countProxy y ↔ regimeValue x ≤ regimeValue y) :=
  alignedOn_naturalRegime

end PhysProof.ProofEconomy

namespace PhysProof.ProofEconomy
assert_no_sorry isMaxOn_iff_of_alignedOn
assert_no_sorry no_faithful_proxy_of_no_common_optimum
assert_no_sorry alignedOn_naturalRegime
assert_no_sorry goodhart_decoupling
assert_no_sorry goals_share_max_on_regime
assert_no_sorry goals_have_no_common_max_on_extended
assert_no_sorry tao_divergence
assert_pure_kernel isMaxOn_iff_of_alignedOn
assert_pure_kernel no_faithful_proxy_of_no_common_optimum
assert_pure_kernel goodhart_decoupling
assert_pure_kernel tao_divergence
end PhysProof.ProofEconomy
