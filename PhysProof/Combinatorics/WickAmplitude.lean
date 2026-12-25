import Mathlib.MeasureTheory.Integral.Prod
import PhysProof.Combinatorics.WickPairing

/-! Wick Amplitudes — The part of a pairing sum with a fixed number of joining pairs is an inner product of amplitudes when the joining kernel is one. -/

noncomputable section
open Finset MeasureTheory
open scoped ComplexConjugate

namespace PhysProof.WickPairing

variable {ι κ P α : Type*} [DecidableEq ι] [DecidableEq κ]

theorem measurable_pairings [MeasurableSpace α] {C : α → ι → ι → ℝ}
    (hC : ∀ a b, Measurable fun z => C z a b) (k : ℕ) :
    ∀ s : Finset ι, Measurable fun z => pairings (C z) k s := by
  induction k with
  | zero => intro s; simp only [pairings]; exact measurable_const
  | succ k ih =>
    intro s
    simp only [pairings]
    exact (Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
      (hC a b).mul (ih _)).const_mul _

theorem measurable_wick [MeasurableSpace α] {C : α → ι → ι → ℝ}
    (hC : ∀ a b, Measurable fun z => C z a b) (s : Finset ι) :
    Measurable fun z => wick (C z) s :=
  measurable_pairings hC _ s

theorem measurable_cross [MeasurableSpace α] {C₁ : α → ι → ι → ℝ} {C₂ : α → κ → κ → ℝ}
    {D : α → ι → κ → ℝ} (h₁ : ∀ a b, Measurable fun z => C₁ z a b)
    (h₂ : ∀ a b, Measurable fun z => C₂ z a b) (hD : ∀ a b, Measurable fun z => D z a b) (l : ℕ) :
    ∀ (X : Finset ι) (Y : Finset κ), Measurable fun z => cross (C₁ z) (C₂ z) (D z) l X Y := by
  induction l with
  | zero => intro X Y; exact (measurable_wick h₁ X).mul (measurable_wick h₂ Y)
  | succ l ih =>
    intro X Y
    simp only [cross_succ]
    exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
      (hD a b).mul (ih _ _)

theorem cross_mul_left {C₁ : ι → ι → ℝ} {C₂ : κ → κ → ℝ} {D : ι → κ → ℝ} (c : ℝ) (l : ℕ) :
    ∀ (X : Finset ι) (Y : Finset κ), cross C₁ C₂ (fun a b => c * D a b) l X Y =
      c ^ l * cross C₁ C₂ D l X Y := by
  induction l with
  | zero => intro X Y; rw [cross_zero, cross_zero, pow_zero, one_mul]
  | succ l ih =>
    intro X Y
    rw [cross_succ, cross_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ih]
    ring

theorem tendsto_cross {C₁ : ι → ι → ℝ} {C₂ : κ → κ → ℝ} {D : α → ι → κ → ℝ}
    {D' : ι → κ → ℝ} {F : Filter α}
    (hD : ∀ a b, Filter.Tendsto (fun z => D z a b) F (nhds (D' a b))) (l : ℕ) :
    ∀ (X : Finset ι) (Y : Finset κ), Filter.Tendsto (fun z => cross C₁ C₂ (D z) l X Y) F
      (nhds (cross C₁ C₂ D' l X Y)) := by
  induction l with
  | zero => intro X Y; exact tendsto_const_nhds
  | succ l ih =>
    intro X Y
    simp only [cross_succ]
    exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => (hD a b).mul (ih _ _)

theorem cross_zero_kernel {C₁ : ι → ι → ℝ} {C₂ : κ → κ → ℝ} (l : ℕ) (X : Finset ι)
    (Y : Finset κ) : cross C₁ C₂ (fun _ _ => 0) (l + 1) X Y = 0 := by
  rw [cross_succ]
  simp

def amp (C : ι → ι → ℝ) (E : P → ι → ℂ) : (l : ℕ) → (Fin l → P) → Finset ι → ℂ
  | 0, _, s => (wick C s : ℂ)
  | l + 1, p, s => ∑ a ∈ s, E (p 0) a * amp C E l (Fin.tail p) (s.erase a)

def absAmp (C : ι → ι → ℝ) (E : P → ι → ℂ) : (l : ℕ) → (Fin l → P) → Finset ι → ℝ
  | 0, _, s => wick C s
  | l + 1, p, s => ∑ a ∈ s, ‖E (p 0) a‖ * absAmp C E l (Fin.tail p) (s.erase a)

theorem absAmp_nonneg {C : ι → ι → ℝ} (hC : ∀ a b, 0 ≤ C a b) (E : P → ι → ℂ) (l : ℕ) :
    ∀ (p : Fin l → P) (s : Finset ι), 0 ≤ absAmp C E l p s := by
  induction l with
  | zero => intro p s; exact wick_nonneg hC s
  | succ l ih =>
    intro p s
    exact sum_nonneg fun a _ => mul_nonneg (norm_nonneg _) (ih _ _)

theorem norm_amp_le {C : ι → ι → ℝ} (hC : ∀ a b, 0 ≤ C a b) (E : P → ι → ℂ) (l : ℕ) :
    ∀ (p : Fin l → P) (s : Finset ι), ‖amp C E l p s‖ ≤ absAmp C E l p s := by
  induction l with
  | zero =>
    intro p s
    rw [amp, absAmp, Complex.norm_real, Real.norm_of_nonneg (wick_nonneg hC s)]
  | succ l ih =>
    intro p s
    rw [amp, absAmp]
    refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ih _ _) (norm_nonneg _)

theorem ofReal_absAmp (C : ι → ι → ℝ) (E : P → ι → ℂ) (l : ℕ) :
    ∀ (p : Fin l → P) (s : Finset ι),
      ((absAmp C E l p s : ℝ) : ℂ) = amp C (fun q a => ((‖E q a‖ : ℝ) : ℂ)) l p s := by
  induction l with
  | zero => intro p s; rfl
  | succ l ih =>
    intro p s
    rw [absAmp, amp, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [Complex.ofReal_mul, ih]

theorem measurable_amp [MeasurableSpace α] [MeasurableSpace P] {C : α → ι → ι → ℝ}
    {E : α → P → ι → ℂ} (hC : ∀ a b, Measurable fun z => C z a b)
    (hE : ∀ a, Measurable fun q : α × P => E q.1 q.2 a) (l : ℕ) :
    ∀ s : Finset ι, Measurable fun q : α × (Fin l → P) => amp (C q.1) (E q.1) l q.2 s := by
  induction l with
  | zero =>
    intro s
    exact Complex.measurable_ofReal.comp ((measurable_wick hC s).comp measurable_fst)
  | succ l ih =>
    intro s
    simp only [amp]
    refine Finset.measurable_sum _ fun a _ => Measurable.mul ?_ ?_
    · exact (hE a).comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
    · refine (ih (s.erase a)).comp (measurable_fst.prodMk ?_)
      exact Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp measurable_snd

variable [MeasurableSpace P] {μ : Measure P} [SigmaFinite μ]

theorem integral_split_first {l : ℕ} {F : P → ℂ} {G : (Fin l → P) → ℂ} (hF : Integrable F μ)
    (hG : Integrable G (Measure.pi fun _ => μ)) :
    Integrable (fun p : Fin (l + 1) → P => F (p 0) * G (Fin.tail p)) (Measure.pi fun _ => μ) ∧
      ∫ p : Fin (l + 1) → P, F (p 0) * G (Fin.tail p) ∂(Measure.pi fun _ => μ) =
        (∫ q, F q ∂μ) * ∫ q, G q ∂(Measure.pi fun _ => μ) := by
  have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (l + 1) => P) 0)
      (Measure.pi fun _ => μ) (μ.prod (Measure.pi fun _ : Fin l => μ)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (l + 1) => μ) 0
  have hfun : (fun p : Fin (l + 1) → P => F (p 0) * G (Fin.tail p)) =
      (fun q : P × (Fin l → P) => F q.1 * G q.2) ∘
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (l + 1) => P) 0 := by
    funext p
    rfl
  constructor
  · rw [hfun]
    exact (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr
      (Integrable.mul_prod hF hG)
  · have h1 := hmp.integral_comp (MeasurableEquiv.measurableEmbedding _)
      (fun q : P × (Fin l → P) => F q.1 * G q.2)
    have h2 := integral_prod_mul (μ := μ) (ν := Measure.pi fun _ : Fin l => μ) F G
    rw [hfun]
    exact h1.trans h2

theorem cross_eq_integral {C₁ : ι → ι → ℝ} {C₂ : κ → κ → ℝ} {D : ι → κ → ℝ} {E₁ : P → ι → ℂ}
    {E₂ : P → κ → ℂ} (hi : ∀ a b, Integrable (fun q => conj (E₁ q a) * E₂ q b) μ)
    (hD : ∀ a b, ∫ q, conj (E₁ q a) * E₂ q b ∂μ = (D a b : ℂ)) (l : ℕ) :
    ∀ (X : Finset ι) (Y : Finset κ),
      Integrable (fun p : Fin l → P => conj (amp C₁ E₁ l p X) * amp C₂ E₂ l p Y)
        (Measure.pi fun _ => μ) ∧
      ∫ p : Fin l → P, conj (amp C₁ E₁ l p X) * amp C₂ E₂ l p Y ∂(Measure.pi fun _ => μ) =
        (cross C₁ C₂ D l X Y : ℂ) := by
  induction l with
  | zero =>
    intro X Y
    simp only [amp, Complex.conj_ofReal, cross_zero, Complex.ofReal_mul]
    rw [Measure.pi_of_empty]
    exact ⟨integrable_dirac enorm_lt_top, by simp⟩
  | succ l ih =>
    intro X Y
    have hfun : (fun p : Fin (l + 1) → P =>
        conj (amp C₁ E₁ (l + 1) p X) * amp C₂ E₂ (l + 1) p Y) = fun p =>
          ∑ a ∈ X, ∑ b ∈ Y, (conj (E₁ (p 0) a) * E₂ (p 0) b) *
            (conj (amp C₁ E₁ l (Fin.tail p) (X.erase a)) *
              amp C₂ E₂ l (Fin.tail p) (Y.erase b)) := by
      funext p
      rw [amp, amp, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul]
      ring
    have hterm := fun a b => integral_split_first (hi a b) (ih (X.erase a) (Y.erase b)).1
    rw [hfun]
    constructor
    · exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hterm a b).1
    · rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hterm a b).1,
        cross_succ, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum _ fun b _ => (hterm a b).1, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [(hterm a b).2, hD, (ih _ _).2, Complex.ofReal_mul]

theorem integral_absAmp {C₁ : ι → ι → ℝ} {C₂ : κ → κ → ℝ} {D : ι → κ → ℝ} {E₁ : P → ι → ℂ}
    {E₂ : P → κ → ℂ} (hi : ∀ a b, Integrable (fun q => ‖E₁ q a‖ * ‖E₂ q b‖) μ)
    (hD : ∀ a b, ∫ q, ‖E₁ q a‖ * ‖E₂ q b‖ ∂μ = D a b) (l : ℕ) (X : Finset ι) (Y : Finset κ) :
    Integrable (fun p : Fin l → P => absAmp C₁ E₁ l p X * absAmp C₂ E₂ l p Y)
        (Measure.pi fun _ => μ) ∧
      ∫ p : Fin l → P, absAmp C₁ E₁ l p X * absAmp C₂ E₂ l p Y ∂(Measure.pi fun _ => μ) =
        cross C₁ C₂ D l X Y := by
  have h := cross_eq_integral (μ := μ) (C₁ := C₁) (C₂ := C₂) (D := D)
    (E₁ := fun q a => ((‖E₁ q a‖ : ℝ) : ℂ)) (E₂ := fun q b => ((‖E₂ q b‖ : ℝ) : ℂ))
    (fun a b => by
      simp only [Complex.conj_ofReal, ← Complex.ofReal_mul]
      exact (hi a b).ofReal)
    (fun a b => by
      simp only [Complex.conj_ofReal, ← Complex.ofReal_mul]
      rw [integral_complex_ofReal, hD]) l X Y
  simp only [← ofReal_absAmp, Complex.conj_ofReal, ← Complex.ofReal_mul] at h
  refine ⟨?_, ?_⟩
  · simpa using h.1.re
  · have h2 := h.2
    rw [integral_complex_ofReal] at h2
    exact Complex.ofReal_injective h2

end PhysProof.WickPairing
