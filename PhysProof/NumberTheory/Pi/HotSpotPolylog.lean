import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Util.AssertNoSorry
import PhysProof.NumberTheory.Pi.BaileyCrandall
import PhysProof.NumberTheory.Pi.BorelNormality
import PhysProof.NumberTheory.Pi.HypothesisABarrier

/-! Hot-Spot & BBP Polylogs — Pyateckii-Shapiro, log 2/pi^2 orbits, and Rung 3 barrier. -/

namespace PhysProof.NumberTheory.Pi

open scoped BigOperators Nat
open Filter Topology MeasureTheory

def HasBoundedCylinderDensity (b : ℕ) (α : ℝ) (C : ℝ) : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (w : Fin k → Fin b),
    Filter.limsup (fun N : ℕ => (wordCount b α w N : ℝ) / (N : ℝ)) Filter.atTop ≤
      C / (b : ℝ) ^ k

def HasBoundedIntervalDensity (b : ℕ) (α : ℝ) (C : ℝ) : Prop :=
  ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
    Filter.limsup
      (fun N : ℕ =>
        (((Finset.range N).filter fun n =>
          u ≤ Int.fract ((b : ℝ) ^ n * α) ∧ Int.fract ((b : ℝ) ^ n * α) < v).card : ℝ) / (N : ℝ))
      Filter.atTop ≤ C * (v - u)

private lemma wordCount_div_nonneg (b : ℕ) (α : ℝ) {k : ℕ} (w : Fin k → Fin b) (N : ℕ) :
    0 ≤ (wordCount b α w N : ℝ) / (N : ℝ) :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma wordCount_div_le_one (b : ℕ) (α : ℝ) {k : ℕ} (w : Fin k → Fin b) (N : ℕ) :
    (wordCount b α w N : ℝ) / (N : ℝ) ≤ 1 := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hN)]
    unfold wordCount
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range N)

private lemma isBoundedUnder_wordCount_div (b : ℕ) (α : ℝ) {k : ℕ} (w : Fin k → Fin b) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun N : ℕ => (wordCount b α w N : ℝ) / (N : ℝ)) :=
  ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall (wordCount_div_le_one b α w))⟩

private lemma isCoboundedUnder_wordCount_div (b : ℕ) (α : ℝ) {k : ℕ} (w : Fin k → Fin b) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun N : ℕ => (wordCount b α w N : ℝ) / (N : ℝ)) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop (wordCount_div_nonneg b α w)

private lemma icoFreq_nonneg (s : ℕ → ℝ) (u v : ℝ) (N : ℕ) :
    0 ≤ (((Finset.range N).filter fun n =>
      u ≤ Int.fract (s n) ∧ Int.fract (s n) < v).card : ℝ) / (N : ℝ) :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma icoFreq_le_one (s : ℕ → ℝ) (u v : ℝ) (N : ℕ) :
    (((Finset.range N).filter fun n =>
      u ≤ Int.fract (s n) ∧ Int.fract (s n) < v).card : ℝ) / (N : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hN)]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range N)

private lemma isBoundedUnder_icoFreq (s : ℕ → ℝ) (u v : ℝ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun N : ℕ => (((Finset.range N).filter fun n =>
        u ≤ Int.fract (s n) ∧ Int.fract (s n) < v).card : ℝ) / (N : ℝ)) :=
  ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall (icoFreq_le_one s u v))⟩

private lemma isCoboundedUnder_icoFreq (s : ℕ → ℝ) (u v : ℝ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun N : ℕ => (((Finset.range N).filter fun n =>
        u ≤ Int.fract (s n) ∧ Int.fract (s n) < v).card : ℝ) / (N : ℝ)) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop (icoFreq_nonneg s u v)

private lemma exists_word_of_lt_pow {b : ℕ} (hb : 0 < b) :
    ∀ (k m : ℕ), m < b ^ k → ∃ w : Fin k → Fin b, wordVal b w = m
  | 0, m, hm => ⟨Fin.elim0, by rw [wordVal_zero]; rw [pow_zero] at hm; omega⟩
  | k + 1, m, hm => by
    have hbk : 0 < b ^ k := pow_pos hb k
    have hq_lt : m / b ^ k < b := by
      rw [Nat.div_lt_iff_lt_mul hbk]
      simpa [pow_succ'] using hm
    obtain ⟨w', hw'⟩ := exists_word_of_lt_pow hb k (m % b ^ k) (Nat.mod_lt m hbk)
    let w : Fin (k + 1) → Fin b := Fin.cons ⟨m / b ^ k, hq_lt⟩ w'
    refine ⟨w, ?_⟩
    rw [wordVal_succ]
    have h0 : (w 0 : ℕ) = m / b ^ k := rfl
    have htail : (fun i : Fin k => w i.succ) = w' := by
      funext i; simp [w]
    rw [h0, htail, hw', mul_comm, Nat.div_add_mod]

private lemma wordVal_injective {b : ℕ} :
    ∀ {k : ℕ}, Function.Injective (wordVal b (k := k))
  | 0, w₁, w₂, _ => by
    funext i; exact i.elim0
  | k + 1, w₁, w₂, h => by
    rw [wordVal_succ, wordVal_succ] at h
    have h1 := wordVal_lt b (fun i : Fin k => w₁ i.succ)
    have h2 := wordVal_lt b (fun i : Fin k => w₂ i.succ)
    have h0 : (w₁ 0 : ℕ) = (w₂ 0 : ℕ) := by
      rcases lt_trichotomy (w₁ 0 : ℕ) (w₂ 0 : ℕ) with hlt | heq | hgt
      · have hle : ((w₁ 0 : ℕ) + 1) * b ^ k ≤ (w₂ 0 : ℕ) * b ^ k :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt)
        nlinarith
      · exact heq
      · have hle : ((w₂ 0 : ℕ) + 1) * b ^ k ≤ (w₁ 0 : ℕ) * b ^ k :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hgt)
        nlinarith
    have htail_val : wordVal b (fun i : Fin k => w₁ i.succ) =
        wordVal b (fun i : Fin k => w₂ i.succ) := by
      rw [h0] at h; omega
    have htail := wordVal_injective htail_val
    funext i
    refine Fin.cases ?_ (fun j => congrFun htail j) i
    exact Fin.ext h0

private lemma sum_wordVal_eq_sum_range {b : ℕ} (hb : 0 < b) (k : ℕ) {E : Type*} [AddCommMonoid E]
    (f : ℕ → E) :
    (∑ w : Fin k → Fin b, f (wordVal b w)) = ∑ m ∈ Finset.range (b ^ k), f m := by
  refine Finset.sum_bij (fun w _ => wordVal b w) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro w _
    exact Finset.mem_range.mpr (wordVal_lt b w)
  · intro w₁ _ w₂ _ h
    exact wordVal_injective h
  · intro m hm
    obtain ⟨w, hw⟩ := exists_word_of_lt_pow hb k m (Finset.mem_range.mp hm)
    exact ⟨w, Finset.mem_univ w, hw⟩

theorem hasBoundedCylinderDensity_iff_hasBoundedIntervalDensity {b : ℕ} (hb : 2 ≤ b)
    (α : ℝ) {C : ℝ} (hC : 0 ≤ C) :
    HasBoundedCylinderDensity b α C ↔ HasBoundedIntervalDensity b α C := by
  have hbpos : 0 < b := by omega
  constructor
  · intro hcyl u v hu huv hv
    rw [Filter.limsup_le_iff (isCoboundedUnder_icoFreq _ u v) (isBoundedUnder_icoFreq _ u v)]
    intro y hy
    set δ : ℝ := y - C * (v - u)
    have hδ : 0 < δ := sub_pos.mpr hy
    have hbR : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
    have hpow_top : Tendsto (fun k : ℕ => (b : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hbR
    obtain ⟨k₀, hk₀⟩ := (Filter.tendsto_atTop.mp hpow_top (4 * (C + 1) / δ + 1)).exists
    set k : ℕ := max k₀ 1
    have hk1 : 1 ≤ k := le_max_right k₀ 1
    have hbk_pos : (0 : ℝ) < (b : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hbpos) k
    have hbk_gt : 4 * (C + 1) / δ < (b : ℝ) ^ k := by
      have hmon : (b : ℝ) ^ k₀ ≤ (b : ℝ) ^ k := pow_le_pow_right₀ hbR.le (le_max_left k₀ 1)
      linarith
    set M : ℝ := (b : ℝ) ^ k
    have h2C : 2 * C / M < δ / 2 := by
      have h1 : 4 * (C + 1) < δ * M := by
        have := (div_lt_iff₀ hδ).mp hbk_gt
        linarith
      rw [div_lt_div_iff₀ hbk_pos zero_lt_two]
      linarith
    set Sout : Finset ℕ :=
      (Finset.range (b ^ k)).filter fun m => ⌊u * M⌋₊ ≤ m ∧ m < ⌈v * M⌉₊
    have hSout_card : (Sout.card : ℝ) / M ≤ (v - u) + 2 / M := by
      set lo : ℕ := ⌊u * M⌋₊
      set hi : ℕ := ⌈v * M⌉₊
      have hsub : Sout ⊆ Finset.Ico lo hi := fun m hm =>
        Finset.mem_Ico.mpr (Finset.mem_filter.mp hm).2
      have hcard_le : Sout.card ≤ hi - lo := by
        simpa only [Nat.card_Ico] using Finset.card_le_card hsub
      have hlo_le : (lo : ℝ) ≤ (hi : ℝ) :=
        (Nat.floor_le (mul_nonneg hu hbk_pos.le)).trans
          ((mul_le_mul_of_nonneg_right huv.le hbk_pos.le).trans (Nat.le_ceil (v * M)))
      have hlo_leN : lo ≤ hi := Nat.cast_le.mp hlo_le
      have hlo_gt : u * M - 1 < (lo : ℝ) := by linarith [Nat.lt_floor_add_one (u * M)]
      have hhi_lt : (hi : ℝ) < v * M + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg (by linarith) hbk_pos.le)
      have hcardR : (Sout.card : ℝ) ≤ (hi : ℝ) - (lo : ℝ) := by
        have : (Sout.card : ℝ) ≤ ((hi - lo : ℕ) : ℝ) := Nat.cast_le.mpr hcard_le
        rwa [Nat.cast_sub hlo_leN] at this
      rw [div_le_iff₀ hbk_pos]
      have : ((v - u) + 2 / M) * M = v * M - u * M + 2 := by field_simp [hbk_pos.ne']
      linarith
    have hcover : ∀ N : ℕ,
        (((Finset.range N).filter fun n =>
          u ≤ Int.fract ((b : ℝ) ^ n * α) ∧ Int.fract ((b : ℝ) ^ n * α) < v).card : ℝ) / (N : ℝ) ≤
        ∑ m ∈ Sout,
          (((Finset.range N).filter fun n =>
            (m : ℝ) / M ≤ Int.fract ((b : ℝ) ^ n * α) ∧
              Int.fract ((b : ℝ) ^ n * α) < ((m : ℝ) + 1) / M).card : ℝ) / (N : ℝ) := by
      intro N
      rw [← Finset.sum_div, ← Nat.cast_sum]
      refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
      calc
        ((Finset.range N).filter fun n =>
            u ≤ Int.fract ((b : ℝ) ^ n * α) ∧ Int.fract ((b : ℝ) ^ n * α) < v).card
          ≤ (Sout.biUnion fun m => (Finset.range N).filter fun n =>
              (m : ℝ) / M ≤ Int.fract ((b : ℝ) ^ n * α) ∧
                Int.fract ((b : ℝ) ^ n * α) < ((m : ℝ) + 1) / M).card := by
            refine Finset.card_le_card fun n hn => ?_
            rw [Finset.mem_filter] at hn
            rcases hn with ⟨hnR, hulo, hvhi⟩
            set x : ℝ := Int.fract ((b : ℝ) ^ n * α)
            set m : ℕ := ⌊x * M⌋₊
            have hx0 : 0 ≤ x := Int.fract_nonneg _
            have hx1 : x < 1 := Int.fract_lt_one _
            have hm_lt : m < b ^ k := by
              rw [Nat.floor_lt (mul_nonneg hx0 hbk_pos.le)]
              have : x * M < M := by nlinarith
              simpa [M] using this
            have hm_mem : m ∈ Sout := by
              rw [Finset.mem_filter, Finset.mem_range]
              refine ⟨hm_lt, Nat.floor_mono (by nlinarith), ?_⟩
              have hltR : (m : ℝ) < (⌈v * M⌉₊ : ℝ) :=
                (Nat.floor_le (mul_nonneg hx0 hbk_pos.le)).trans_lt
                  ((mul_lt_mul_of_pos_right hvhi hbk_pos).trans_le (Nat.le_ceil (v * M)))
              exact Nat.cast_lt.mp hltR
            rw [Finset.mem_biUnion]
            refine ⟨m, hm_mem, Finset.mem_filter.mpr ⟨hnR, ?_, ?_⟩⟩
            · rw [div_le_iff₀ hbk_pos]; exact Nat.floor_le (mul_nonneg hx0 hbk_pos.le)
            · rw [lt_div_iff₀ hbk_pos]; exact Nat.lt_floor_add_one (x * M)
        _ ≤ ∑ m ∈ Sout, ((Finset.range N).filter fun n =>
              (m : ℝ) / M ≤ Int.fract ((b : ℝ) ^ n * α) ∧
                Int.fract ((b : ℝ) ^ n * α) < ((m : ℝ) + 1) / M).card := Finset.card_biUnion_le
    rcases Sout.eq_empty_or_nonempty with hSe | hSne
    · refine Filter.Eventually.of_forall fun N => ?_
      have hle := hcover N
      rw [hSe, Finset.sum_empty] at hle
      have hCvu : 0 ≤ C * (v - u) := mul_nonneg hC (sub_nonneg.mpr huv.le)
      linarith
    · have hScard_pos : (0 : ℝ) < (Sout.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
      have heach : ∀ m ∈ Sout,
          ∀ᶠ N : ℕ in atTop,
            (((Finset.range N).filter fun n =>
              (m : ℝ) / M ≤ Int.fract ((b : ℝ) ^ n * α) ∧
                Int.fract ((b : ℝ) ^ n * α) < ((m : ℝ) + 1) / M).card : ℝ) / (N : ℝ) <
            C / M + (δ / 2) / (Sout.card : ℝ) := by
        intro m hm
        have hm_lt : m < b ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
        obtain ⟨w, hw⟩ := exists_word_of_lt_pow hbpos k m hm_lt
        have hlim := Filter.eventually_lt_add_pos_of_limsup_le
          (isBoundedUnder_wordCount_div b α w) (hcyl k hk1 w) (div_pos (half_pos hδ) hScard_pos)
        refine hlim.mono fun N hN => ?_
        have hcnt : wordCount b α w N =
            ((Finset.range N).filter fun n =>
              (m : ℝ) / M ≤ Int.fract ((b : ℝ) ^ n * α) ∧
                Int.fract ((b : ℝ) ^ n * α) < ((m : ℝ) + 1) / M).card := by
          unfold wordCount
          congr 1
          ext n
          simp only [Finset.mem_filter, wordMatches_iff_fract_mem_Ico hbpos α w n, hw, M]
        rwa [← hcnt]
      have hall := (Filter.eventually_all_finset Sout).mpr heach
      refine hall.mono fun N hN => ?_
      have hsum_lt :
          ∑ m ∈ Sout,
            (((Finset.range N).filter fun n =>
              (m : ℝ) / M ≤ Int.fract ((b : ℝ) ^ n * α) ∧
                Int.fract ((b : ℝ) ^ n * α) < ((m : ℝ) + 1) / M).card : ℝ) / (N : ℝ) <
          ∑ _ ∈ Sout, (C / M + (δ / 2) / (Sout.card : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty hSne hN
      have hconst :
          ∑ _ ∈ Sout, (C / M + (δ / 2) / (Sout.card : ℝ)) =
            C * ((Sout.card : ℝ) / M) + δ / 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_add]
        have hne : (Sout.card : ℝ) ≠ 0 := hScard_pos.ne'
        field_simp [hne]
      have hmul : C * ((Sout.card : ℝ) / M) ≤ C * ((v - u) + 2 / M) :=
        mul_le_mul_of_nonneg_left hSout_card hC
      have hle_N := hcover N
      have hC_expand : C * ((v - u) + 2 / M) = C * (v - u) + 2 * C / M := by ring
      linarith
  · intro hint k _ w
    have hbk_pos : (0 : ℝ) < (b : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hbpos) k
    set u : ℝ := (wordVal b w : ℝ) / (b : ℝ) ^ k
    set v : ℝ := ((wordVal b w : ℝ) + 1) / (b : ℝ) ^ k
    have hu : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) hbk_pos.le
    have huv : u < v := div_lt_div_of_pos_right (by linarith) hbk_pos
    have hv : v ≤ 1 := by
      rw [div_le_one hbk_pos]
      exact_mod_cast Nat.succ_le_of_lt (wordVal_lt b w)
    have hvsub : v - u = 1 / (b : ℝ) ^ k := by
      dsimp only [u, v]
      rw [← sub_div, add_sub_cancel_left]
    have hcnt : ∀ N : ℕ,
        wordCount b α w N =
          ((Finset.range N).filter fun n =>
            u ≤ Int.fract ((b : ℝ) ^ n * α) ∧ Int.fract ((b : ℝ) ^ n * α) < v).card := by
      intro N
      unfold wordCount
      congr 1
      ext n
      simp only [Finset.mem_filter, wordMatches_iff_fract_mem_Ico hbpos α w n, u, v]
    have hle := hint u v hu huv hv
    rw [hvsub, mul_one_div] at hle
    simpa only [hcnt] using hle

private lemma continuous_finset_sum' {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_stdExp_int (m : ℤ) :
    ∫ t in (0 : ℝ)..1, CircleMethod.stdExp ((m : ℝ) * t) = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm
    simp [CircleMethod.stdExp_zero]
  · set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)
    have hc : c ≠ 0 := by
      dsimp only [c]
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hm)
    let F : ℝ → ℂ := fun t => Complex.exp (c * (t : ℂ)) / c
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (CircleMethod.stdExp ((m : ℝ) * t)) t := by
      intro t _
      have hlin : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
          (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have hF : HasDerivAt F (Complex.exp (c * (t : ℂ)) * c / c) t := (hlin.cexp).div_const c
      refine hF.congr_deriv ?_
      rw [mul_div_cancel_right₀ _ hc, CircleMethod.stdExp_def]
      congr 1
      dsimp only [c]
      push_cast
      ring
    have hcont : Continuous fun t : ℝ => CircleMethod.stdExp ((m : ℝ) * t) :=
      CircleMethod.continuous_stdExp.comp (continuous_const.mul continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    dsimp only [F]
    have hexp1 : Complex.exp c = 1 := by
      have h1 : Complex.exp c = CircleMethod.stdExp (0 + (m : ℝ)) := by
        rw [CircleMethod.stdExp_def]
        congr 1
        dsimp only [c]
        push_cast
        ring
      rw [h1, CircleMethod.stdExp_add_intCast, CircleMethod.stdExp_zero]
    simp [hexp1]

private lemma integral_norm_sq_trigPoly {b h R : ℕ} (hb : 2 ≤ b) (hh : 1 ≤ h) :
    ∫ t in (0 : ℝ)..1,
      ‖∑ r ∈ Finset.range R, CircleMethod.stdExp (((h * b ^ r : ℕ) : ℝ) * t)‖ ^ 2 = (R : ℝ) := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  let Q : ℝ → ℂ := fun t => ∑ r ∈ Finset.range R, CircleMethod.stdExp (((h * b ^ r : ℕ) : ℝ) * t)
  have hexpand : ∀ t : ℝ,
      ((‖Q t‖ ^ 2 : ℝ) : ℂ) =
        ∑ r₁ ∈ Finset.range R, ∑ r₂ ∈ Finset.range R,
          CircleMethod.stdExp
            (((((h * b ^ r₁ : ℕ) : ℤ) - ((h * b ^ r₂ : ℕ) : ℤ) : ℤ) : ℝ) * t) := by
    intro t
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    dsimp only [Q]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    change CircleMethod.stdExp _ * star (CircleMethod.stdExp _) = _
    rw [CircleMethod.star_stdExp, ← CircleMethod.stdExp_add]
    congr 1
    push_cast
    ring
  simp_rw [show (fun t : ℝ => ((‖∑ r ∈ Finset.range R,
      CircleMethod.stdExp (((h * b ^ r : ℕ) : ℝ) * t)‖ ^ 2 : ℝ) : ℂ)) =
      fun t : ℝ => ∑ r₁ ∈ Finset.range R, ∑ r₂ ∈ Finset.range R,
        CircleMethod.stdExp (((((h * b ^ r₁ : ℕ) : ℤ) - ((h * b ^ r₂ : ℕ) : ℤ) : ℤ) : ℝ) * t) from
    funext hexpand]
  have hint_inner : ∀ r₁ : ℕ, IntervalIntegrable
      (fun t : ℝ => ∑ r₂ ∈ Finset.range R,
        CircleMethod.stdExp (((((h * b ^ r₁ : ℕ) : ℤ) - ((h * b ^ r₂ : ℕ) : ℤ) : ℤ) : ℝ) * t))
      volume 0 1 := fun r₁ =>
    (continuous_finset_sum' _ _ fun r₂ _ =>
      CircleMethod.continuous_stdExp.comp
        (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_finsetSum fun r₁ _ => hint_inner r₁]
  have hrow : ∀ r₁ ∈ Finset.range R,
      ∫ t in (0 : ℝ)..1,
        ∑ r₂ ∈ Finset.range R,
          CircleMethod.stdExp (((((h * b ^ r₁ : ℕ) : ℤ) - ((h * b ^ r₂ : ℕ) : ℤ) : ℤ) : ℝ) * t) =
        (1 : ℂ) := by
    intro r₁ hr₁
    have hint2 : ∀ r₂ ∈ Finset.range R,
        IntervalIntegrable
          (fun t : ℝ =>
            CircleMethod.stdExp
              (((((h * b ^ r₁ : ℕ) : ℤ) - ((h * b ^ r₂ : ℕ) : ℤ) : ℤ) : ℝ) * t))
          volume 0 1 := fun r₂ _ =>
      (CircleMethod.continuous_stdExp.comp
        (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_finsetSum hint2]
    have hterm : ∀ r₂ : ℕ,
        ∫ t in (0 : ℝ)..1,
          CircleMethod.stdExp (((((h * b ^ r₁ : ℕ) : ℤ) - ((h * b ^ r₂ : ℕ) : ℤ) : ℤ) : ℝ) * t) =
          if r₂ = r₁ then (1 : ℂ) else 0 := by
      intro r₂
      rw [integral_stdExp_int]
      have hiff : (((h * b ^ r₁ : ℕ) : ℤ) - ((h * b ^ r₂ : ℕ) : ℤ) = 0) ↔ r₂ = r₁ := by
        rw [sub_eq_zero]
        constructor
        · intro heq
          have hnat : h * b ^ r₁ = h * b ^ r₂ := by exact_mod_cast heq
          have hpow : b ^ r₁ = b ^ r₂ := Nat.eq_of_mul_eq_mul_left (by omega) hnat
          exact (Nat.pow_right_injective hb hpow).symm
        · rintro rfl; rfl
      simp only [hiff]
    simp_rw [hterm]
    simp [hr₁]
  rw [Finset.sum_congr rfl hrow]
  simp

private lemma norm_range_stdExp_shift_step_le (b h : ℕ) (α : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ‖(N : ℂ)⁻¹ * (∑ n ∈ Finset.range N, CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ (n + 1) * α))) -
      (N : ℂ)⁻¹ * (∑ n ∈ Finset.range N, CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * α)))‖ ≤
      2 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let f : ℕ → ℂ := fun n => CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * α))
  have htele : (∑ n ∈ Finset.range N, f (n + 1)) - ∑ n ∈ Finset.range N, f n = f N - f 0 := by
    have h1 := Finset.sum_range_succ f N
    have h2 := Finset.sum_range_succ' f N
    linear_combination h1 - h2
  rw [← mul_sub]
  change ‖(N : ℂ)⁻¹ * ((∑ n ∈ Finset.range N, f (n + 1)) - ∑ n ∈ Finset.range N, f n)‖ ≤ _
  rw [htele, norm_mul, norm_inv, Complex.norm_natCast]
  have hsub : ‖f N - f 0‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by simp [f, CircleMethod.norm_stdExp]; norm_num)
  calc
    (N : ℝ)⁻¹ * ‖f N - f 0‖ ≤ (N : ℝ)⁻¹ * 2 :=
      mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hNpos.le)
    _ = 2 / (N : ℝ) := by ring

private lemma norm_range_stdExp_pow_shift_le (b h : ℕ) (α : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∀ r : ℕ,
      ‖(N : ℂ)⁻¹ * (∑ n ∈ Finset.range N,
          CircleMethod.stdExp (((h * b ^ r : ℕ) : ℝ) * ((b : ℝ) ^ n * α))) -
        (N : ℂ)⁻¹ * (∑ n ∈ Finset.range N,
          CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * α)))‖ ≤
        2 * (r : ℝ) / (N : ℝ)
  | 0 => by simp
  | r + 1 => by
    have ih := norm_range_stdExp_pow_shift_le b h α hN r
    have hstep := norm_range_stdExp_shift_step_le b (h * b ^ r) α hN
    have hrew : ∀ n : ℕ,
        (((h * b ^ (r + 1) : ℕ) : ℝ) * ((b : ℝ) ^ n * α)) =
          ((h * b ^ r : ℕ) : ℝ) * ((b : ℝ) ^ (n + 1) * α) := fun n => by
      push_cast; rw [pow_succ, pow_succ]; ring
    simp_rw [hrew]
    have htri := norm_sub_le_norm_sub_add_norm_sub
      ((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
        CircleMethod.stdExp (((h * b ^ r : ℕ) : ℝ) * ((b : ℝ) ^ (n + 1) * α)))
      ((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
        CircleMethod.stdExp (((h * b ^ r : ℕ) : ℝ) * ((b : ℝ) ^ n * α)))
      ((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
        CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * α)))
    calc
      _ ≤ 2 / (N : ℝ) + 2 * (r : ℝ) / (N : ℝ) := htri.trans (add_le_add hstep ih)
      _ = 2 * ((r + 1 : ℕ) : ℝ) / (N : ℝ) := by push_cast; ring

private lemma norm_Icc_sub_range_stdExp_le (s : ℕ → ℝ) (h : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ‖(N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * s n)) -
      (N : ℂ)⁻¹ * (∑ n ∈ Finset.range N, CircleMethod.stdExp ((h : ℝ) * s n))‖ ≤
      2 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let f : ℕ → ℂ := fun n => CircleMethod.stdExp ((h : ℝ) * s n)
  have hIcc : ∑ n ∈ Finset.Icc 1 N, f n = ∑ n ∈ Finset.range N, f (n + 1) := by
    refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_Icc] at hn; exact Finset.mem_range.mpr (by omega)
    · intro n₁ hn₁ n₂ hn₂ heq; rw [Finset.mem_Icc] at hn₁ hn₂; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn; rw [Finset.mem_Icc] at hn; rw [Nat.sub_add_cancel hn.1]
  have htele : (∑ n ∈ Finset.Icc 1 N, f n) - ∑ n ∈ Finset.range N, f n = f N - f 0 := by
    rw [hIcc]
    have h1 := Finset.sum_range_succ f N
    have h2 := Finset.sum_range_succ' f N
    linear_combination h1 - h2
  rw [← mul_sub]
  change ‖(N : ℂ)⁻¹ * ((∑ n ∈ Finset.Icc 1 N, f n) - ∑ n ∈ Finset.range N, f n)‖ ≤ _
  rw [htele, norm_mul, norm_inv, Complex.norm_natCast]
  have hsub : ‖f N - f 0‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by simp [f, CircleMethod.norm_stdExp]; norm_num)
  calc
    (N : ℝ)⁻¹ * ‖f N - f 0‖ ≤ (N : ℝ)⁻¹ * 2 :=
      mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hNpos.le)
    _ = 2 / (N : ℝ) := by ring

private lemma tendsto_range_stdExp_zero_of_boundedCylinderDensity {b : ℕ} (hb : 2 ≤ b)
    {α C : ℝ} (hC : 0 < C) (hbd : HasBoundedCylinderDensity b α C) {h : ℕ} (hh : 1 ≤ h) :
    Tendsto
      (fun N : ℕ =>
        (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * α)))
      atTop (nhds 0) := by
  have hbpos : 0 < b := by omega
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt (4 * (1 + 2 * C) / ε ^ 2)
  set R : ℕ := max R₀ 1
  have hR1 : 1 ≤ R := le_max_right R₀ 1
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRgt : 4 * (1 + 2 * C) / ε ^ 2 < (R : ℝ) :=
    hR₀.trans_le (Nat.cast_le.mpr (le_max_left R₀ 1))
  have hCR_lt : 1 + 2 * C * (R : ℝ) < ((R : ℝ) * (ε / 2)) ^ 2 := by
    have h1 : 4 * (1 + 2 * C) < (R : ℝ) * ε ^ 2 := by
      have := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hRgt
      linarith
    have hRge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
    nlinarith
  let Q : ℝ → ℂ := fun x => ∑ r ∈ Finset.range R, CircleMethod.stdExp (((h * b ^ r : ℕ) : ℝ) * x)
  let g : ℝ → ℝ := fun x => ‖Q x‖ ^ 2
  have hg_cont : Continuous g := by
    dsimp only [g, Q]
    refine Continuous.pow (Continuous.norm (continuous_finset_sum' _ _ fun r _ => ?_)) 2
    exact CircleMethod.continuous_stdExp.comp (continuous_const.mul continuous_id)
  have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun x => sq_nonneg _
  have hg_fract : ∀ x : ℝ, g (Int.fract x) = g x := fun x => by
    dsimp only [g, Q]
    congr 2
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [CircleMethod.stdExp_nat_mul, CircleMethod.stdExp_fract, ← CircleMethod.stdExp_nat_mul]
  have huc : UniformContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc 1 zero_lt_one
  have hbR : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  obtain ⟨k₀, hk₀⟩ := (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hbR)
    (2 / δ + 1)).exists
  set k : ℕ := max k₀ 1
  have hk1 : 1 ≤ k := le_max_right k₀ 1
  have hbk_pos : (0 : ℝ) < (b : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hbpos) k
  have hbk_inv_lt : 1 / (b : ℝ) ^ k < δ := by
    have hmon : (b : ℝ) ^ k₀ ≤ (b : ℝ) ^ k := pow_le_pow_right₀ hbR.le (le_max_left k₀ 1)
    have h2 : 2 / δ < (b : ℝ) ^ k := by linarith
    have h3 : 2 < δ * (b : ℝ) ^ k := by
      have := (div_lt_iff₀ hδ_pos).mp h2
      linarith
    rw [div_lt_iff₀ hbk_pos]
    linarith
  have hcell_bound : ∀ (w : Fin k → Fin b) (x : ℝ),
      (wordVal b w : ℝ) / (b : ℝ) ^ k ≤ x →
        x < ((wordVal b w : ℝ) + 1) / (b : ℝ) ^ k →
      g x ≤ (b : ℝ) ^ k *
        (∫ t in ((wordVal b w : ℝ) / (b : ℝ) ^ k)..(((wordVal b w : ℝ) + 1) / (b : ℝ) ^ k),
          g t) + 1 := by
    intro w x hxlo hxhi
    set a : ℝ := (wordVal b w : ℝ) / (b : ℝ) ^ k
    set c : ℝ := ((wordVal b w : ℝ) + 1) / (b : ℝ) ^ k
    have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hbk_pos.le
    have hc1 : c ≤ 1 := by
      rw [div_le_one hbk_pos]
      exact_mod_cast Nat.succ_le_of_lt (wordVal_lt b w)
    have hac : a ≤ c := div_le_div_of_nonneg_right (by linarith) hbk_pos.le
    have hca : c - a = 1 / (b : ℝ) ^ k := by
      dsimp only [a, c]; rw [← sub_div, add_sub_cancel_left]
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.trans hxlo, hxhi.le.trans hc1⟩
    have hpt : ∀ t ∈ Set.Icc a c, g x - 1 ≤ g t := by
      intro t ht
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.trans ht.1, ht.2.trans hc1⟩
      have hdist : dist x t < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hdiff := hδ x hx_mem t ht_mem hdist
      rw [Real.dist_eq, abs_lt] at hdiff
      linarith
    have hint_le : (g x - 1) * (c - a) ≤ ∫ t in a..c, g t := by
      have hmono := intervalIntegral.integral_mono_on hac (intervalIntegrable_const (μ := volume))
        (hg_cont.intervalIntegrable a c) hpt
      simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (c - a)] using hmono
    rw [hca] at hint_le
    have hmul := mul_le_mul_of_nonneg_left hint_le hbk_pos.le
    have hcancel : (b : ℝ) ^ k * ((g x - 1) * (1 / (b : ℝ) ^ k)) = g x - 1 := by
      field_simp [hbk_pos.ne']
    linarith
  have hsum_int_eq :
      ∑ w : Fin k → Fin b,
        ∫ t in ((wordVal b w : ℝ) / (b : ℝ) ^ k)..(((wordVal b w : ℝ) + 1) / (b : ℝ) ^ k), g t =
      (R : ℝ) := by
    rw [sum_wordVal_eq_sum_range hbpos k
      (fun m => ∫ t in ((m : ℝ) / (b : ℝ) ^ k)..(((m : ℝ) + 1) / (b : ℝ) ^ k), g t)]
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun m : ℕ => (m : ℝ) / (b : ℝ) ^ k) (n := b ^ k) (f := g) (μ := volume)
      (fun m _ => hg_cont.intervalIntegrable _ _)
    have hcongr :
        ∑ m ∈ Finset.range (b ^ k),
          ∫ t in ((m : ℝ) / (b : ℝ) ^ k)..(((m : ℝ) + 1) / (b : ℝ) ^ k), g t =
        ∫ t in (0 : ℝ)..1, g t := by
      have h1 : ∀ m : ℕ, (((m + 1 : ℕ) : ℝ) / (b : ℝ) ^ k) = ((m : ℝ) + 1) / (b : ℝ) ^ k := by
        intro m; push_cast; rfl
      simp_rw [← h1]
      rw [hadj]
      have h0 : ((0 : ℕ) : ℝ) / (b : ℝ) ^ k = 0 := by simp
      have htop : ((b ^ k : ℕ) : ℝ) / (b : ℝ) ^ k = 1 := by
        push_cast; exact div_self hbk_pos.ne'
      rw [h0, htop]
    rw [hcongr]
    exact integral_norm_sq_trigPoly hb hh
  have hev_each : ∀ w : Fin k → Fin b,
      ∀ᶠ N : ℕ in atTop,
        (wordCount b α w N : ℝ) / (N : ℝ) < 2 * C / (b : ℝ) ^ k := fun w => by
    have h := Filter.eventually_lt_add_pos_of_limsup_le
      (isBoundedUnder_wordCount_div b α w) (hbd k hk1 w) (div_pos hC hbk_pos)
    refine h.mono fun N hN => hN.trans_eq (by ring)
  have hev_all := (Filter.eventually_all_finset (Finset.univ : Finset (Fin k → Fin b))).mpr
    (fun w _ => hev_each w)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev_all
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 * (R : ℝ) / ε)
  refine ⟨max (max N₁ N₂) 1, fun N hN => ?_⟩
  have hN_ge1 : 1 ≤ N := (le_max_right _ 1).trans hN
  have hN_geN1 : N₁ ≤ N := ((le_max_left N₁ N₂).trans (le_max_left _ 1)).trans hN
  have hN_geN2 : N₂ ≤ N := ((le_max_right N₁ N₂).trans (le_max_left _ 1)).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let wordOf : ℕ → (Fin k → Fin b) :=
    fun n i => ⟨baseDigit b α (n + i.1), baseDigit_lt hbpos α (n + i.1)⟩
  have hwordOf_iff : ∀ (w : Fin k → Fin b) (n : ℕ),
      wordOf n = w ↔ wordMatches b α w n := fun w n => by
    constructor
    · intro heq i
      have := congrArg (fun f : Fin k → Fin b => (f i : ℕ)) heq
      simpa [wordOf] using this
    · intro hm
      funext i
      exact Fin.ext (hm i)
  have havg_g_le : (N : ℝ)⁻¹ * (∑ n ∈ Finset.range N, g ((b : ℝ) ^ n * α)) ≤
      1 + 2 * C * (R : ℝ) := by
    have hpart :
        ∑ n ∈ Finset.range N, g ((b : ℝ) ^ n * α) =
          ∑ w ∈ (Finset.univ : Finset (Fin k → Fin b)),
            ∑ n ∈ (Finset.range N).filter (fun n => wordOf n = w), g ((b : ℝ) ^ n * α) :=
      (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
    have hpiece : ∀ w : Fin k → Fin b,
        ∑ n ∈ (Finset.range N).filter (fun n => wordOf n = w), g ((b : ℝ) ^ n * α) ≤
          (wordCount b α w N : ℝ) *
            ((b : ℝ) ^ k *
              (∫ t in ((wordVal b w : ℝ) / (b : ℝ) ^ k)..
                (((wordVal b w : ℝ) + 1) / (b : ℝ) ^ k), g t) + 1) := by
      intro w
      have hcard_eq :
          ((Finset.range N).filter (fun n => wordOf n = w)).card = wordCount b α w N := by
        unfold wordCount
        congr 1
        ext n
        simp only [Finset.mem_filter, hwordOf_iff]
      calc
        ∑ n ∈ (Finset.range N).filter (fun n => wordOf n = w), g ((b : ℝ) ^ n * α)
          ≤ ∑ _ ∈ (Finset.range N).filter (fun n => wordOf n = w),
              ((b : ℝ) ^ k *
                (∫ t in ((wordVal b w : ℝ) / (b : ℝ) ^ k)..
                  (((wordVal b w : ℝ) + 1) / (b : ℝ) ^ k), g t) + 1) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hm : wordMatches b α w n := (hwordOf_iff w n).mp (Finset.mem_filter.mp hn).2
            have hico := (wordMatches_iff_fract_mem_Ico hbpos α w n).mp hm
            rw [← hg_fract]
            exact hcell_bound w _ hico.1 hico.2
        _ = (wordCount b α w N : ℝ) *
              ((b : ℝ) ^ k *
                (∫ t in ((wordVal b w : ℝ) / (b : ℝ) ^ k)..
                  (((wordVal b w : ℝ) + 1) / (b : ℝ) ^ k), g t) + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_eq]
    have hcard_sum : ∑ w : Fin k → Fin b, (wordCount b α w N : ℝ) = (N : ℝ) := by
      have h1 : ∑ w ∈ (Finset.univ : Finset (Fin k → Fin b)),
          ((Finset.range N).filter (fun n => wordOf n = w)).card = N := by
        simpa [Finset.card_range] using
          Finset.sum_card_fiberwise_eq_card_filter (Finset.range N)
            (Finset.univ : Finset (Fin k → Fin b)) wordOf
      have h2 : ∀ w : Fin k → Fin b,
          ((Finset.range N).filter (fun n => wordOf n = w)).card = wordCount b α w N := fun w => by
        unfold wordCount; congr 1; ext n; simp [hwordOf_iff]
      simp_rw [h2] at h1
      exact_mod_cast h1
    have htot :
        (N : ℝ)⁻¹ * (∑ n ∈ Finset.range N, g ((b : ℝ) ^ n * α)) ≤
          1 + ∑ w : Fin k → Fin b,
            ((wordCount b α w N : ℝ) / (N : ℝ)) *
              ((b : ℝ) ^ k *
                (∫ t in ((wordVal b w : ℝ) / (b : ℝ) ^ k)..
                  (((wordVal b w : ℝ) + 1) / (b : ℝ) ^ k), g t)) := by
      rw [hpart]
      have hsum_le := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hpiece w
      have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hNpos.le)
      refine hmul.trans_eq ?_
      simp_rw [mul_add, mul_one]
      rw [Finset.sum_add_distrib, hcard_sum, mul_add, inv_mul_cancel₀ hNpos.ne', add_comm,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      ring
    refine htot.trans ?_
    have hterm_le : ∀ w : Fin k → Fin b,
        ((wordCount b α w N : ℝ) / (N : ℝ)) *
          ((b : ℝ) ^ k *
            (∫ t in ((wordVal b w : ℝ) / (b : ℝ) ^ k)..
              (((wordVal b w : ℝ) + 1) / (b : ℝ) ^ k), g t)) ≤
        2 * C *
          (∫ t in ((wordVal b w : ℝ) / (b : ℝ) ^ k)..
            (((wordVal b w : ℝ) + 1) / (b : ℝ) ^ k), g t) := by
      intro w
      have hint_nn :
          0 ≤ ∫ t in ((wordVal b w : ℝ) / (b : ℝ) ^ k)..
            (((wordVal b w : ℝ) + 1) / (b : ℝ) ^ k), g t :=
        intervalIntegral.integral_nonneg (div_le_div_of_nonneg_right (by linarith) hbk_pos.le)
          (fun t _ => hg_nn t)
      have hw_lt := (hN₁ N hN_geN1 w (Finset.mem_univ w)).le
      calc
        ((wordCount b α w N : ℝ) / (N : ℝ)) *
            ((b : ℝ) ^ k *
              (∫ t in ((wordVal b w : ℝ) / (b : ℝ) ^ k)..
                (((wordVal b w : ℝ) + 1) / (b : ℝ) ^ k), g t))
          ≤ (2 * C / (b : ℝ) ^ k) *
              ((b : ℝ) ^ k *
                (∫ t in ((wordVal b w : ℝ) / (b : ℝ) ^ k)..
                  (((wordVal b w : ℝ) + 1) / (b : ℝ) ^ k), g t)) :=
            mul_le_mul_of_nonneg_right hw_lt (mul_nonneg hbk_pos.le hint_nn)
        _ = 2 * C *
              (∫ t in ((wordVal b w : ℝ) / (b : ℝ) ^ k)..
                (((wordVal b w : ℝ) + 1) / (b : ℝ) ^ k), g t) := by
            field_simp [hbk_pos.ne']
    have hsum_bound := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hterm_le w
    rw [← Finset.mul_sum, hsum_int_eq] at hsum_bound
    linarith
  have hcs :
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, Q ((b : ℝ) ^ n * α)‖ ^ 2 ≤
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, g ((b : ℝ) ^ n * α) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
    have h1 : ‖∑ n ∈ Finset.range N, Q ((b : ℝ) ^ n * α)‖ ≤
        ∑ n ∈ Finset.range N, ‖Q ((b : ℝ) ^ n * α)‖ := norm_sum_le _ _
    have h2 : (∑ n ∈ Finset.range N, ‖Q ((b : ℝ) ^ n * α)‖) ^ 2 ≤
        (N : ℝ) * ∑ n ∈ Finset.range N, g ((b : ℝ) ^ n * α) := by
      simpa only [Finset.card_range, g] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.range N) (f := fun n => ‖Q ((b : ℝ) ^ n * α)‖))
    have hsq : ‖∑ n ∈ Finset.range N, Q ((b : ℝ) ^ n * α)‖ ^ 2 ≤
        (N : ℝ) * ∑ n ∈ Finset.range N, g ((b : ℝ) ^ n * α) :=
      (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    calc
      ((N : ℝ) ^ 2)⁻¹ * ‖∑ n ∈ Finset.range N, Q ((b : ℝ) ^ n * α)‖ ^ 2
        ≤ ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * ∑ n ∈ Finset.range N, g ((b : ℝ) ^ n * α)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, g ((b : ℝ) ^ n * α) := by
          set T : ℝ := ∑ n ∈ Finset.range N, g ((b : ℝ) ^ n * α)
          field_simp [hNpos.ne']
  have hQ_lt : ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, Q ((b : ℝ) ^ n * α)‖ < (R : ℝ) * (ε / 2) := by
    have hsq_lt : ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, Q ((b : ℝ) ^ n * α)‖ ^ 2 <
        ((R : ℝ) * (ε / 2)) ^ 2 := (hcs.trans havg_g_le).trans_lt hCR_lt
    nlinarith [norm_nonneg ((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, Q ((b : ℝ) ^ n * α)),
      mul_pos hRpos (half_pos hε)]
  set S : ℂ := (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * α))
  have hshift_diff :
      ‖(N : ℂ)⁻¹ * (∑ n ∈ Finset.range N, Q ((b : ℝ) ^ n * α)) - (R : ℂ) * S‖ ≤
        2 * (R : ℝ) ^ 2 / (N : ℝ) := by
    have hswap :
        (N : ℂ)⁻¹ * (∑ n ∈ Finset.range N, Q ((b : ℝ) ^ n * α)) - (R : ℂ) * S =
          ∑ r ∈ Finset.range R,
            ((N : ℂ)⁻¹ * (∑ n ∈ Finset.range N,
              CircleMethod.stdExp (((h * b ^ r : ℕ) : ℝ) * ((b : ℝ) ^ n * α))) - S) := by
      dsimp only [Q]
      rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
    rw [hswap]
    calc
      ‖∑ r ∈ Finset.range R,
          ((N : ℂ)⁻¹ * (∑ n ∈ Finset.range N,
            CircleMethod.stdExp (((h * b ^ r : ℕ) : ℝ) * ((b : ℝ) ^ n * α))) - S)‖
        ≤ ∑ r ∈ Finset.range R,
            ‖(N : ℂ)⁻¹ * (∑ n ∈ Finset.range N,
              CircleMethod.stdExp (((h * b ^ r : ℕ) : ℝ) * ((b : ℝ) ^ n * α))) - S‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.range R, (2 * (R : ℝ) / (N : ℝ)) := by
          refine Finset.sum_le_sum fun r hr => ?_
          refine (norm_range_stdExp_pow_shift_le b h α hN_ge1 r).trans ?_
          have hrle : (r : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hr).le
          gcongr
      _ = 2 * (R : ℝ) ^ 2 / (N : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  have h2R_lt : 2 * (R : ℝ) / (N : ℝ) < ε / 2 := by
    have h1 : 4 * (R : ℝ) / ε < (N : ℝ) := hN₂.trans_le (Nat.cast_le.mpr hN_geN2)
    have h2 : 4 * (R : ℝ) < (N : ℝ) * ε := by
      have := (div_lt_iff₀ hε).mp h1
      linarith
    rw [div_lt_div_iff₀ hNpos zero_lt_two]
    linarith
  have hRS_le : (R : ℝ) * ‖S‖ ≤
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, Q ((b : ℝ) ^ n * α)‖ +
        ‖(N : ℂ)⁻¹ * (∑ n ∈ Finset.range N, Q ((b : ℝ) ^ n * α)) - (R : ℂ) * S‖ := by
    have hnorm : ‖(R : ℂ) * S‖ = (R : ℝ) * ‖S‖ := by
      rw [norm_mul, Complex.norm_natCast]
    have h1 : (R : ℂ) * S =
        ((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, Q ((b : ℝ) ^ n * α)) -
          ((N : ℂ)⁻¹ * (∑ n ∈ Finset.range N, Q ((b : ℝ) ^ n * α)) - (R : ℂ) * S) := by ring
    rw [← hnorm]
    conv_lhs => rw [h1]
    exact norm_sub_le _ _
  have hRS_lt : (R : ℝ) * ‖S‖ < (R : ℝ) * ε := by
    have h2 : 2 * (R : ℝ) ^ 2 / (N : ℝ) < (R : ℝ) * (ε / 2) := by
      have := mul_lt_mul_of_pos_left h2R_lt hRpos
      linarith [show (R : ℝ) * (2 * (R : ℝ) / (N : ℝ)) = 2 * (R : ℝ) ^ 2 / (N : ℝ) by ring]
    linarith
  rw [dist_zero_right]
  exact lt_of_mul_lt_mul_left hRS_lt hRpos.le

theorem isBorelNormal_iff_exists_boundedCylinderDensity (b : ℕ) (hb : 2 ≤ b) (α : ℝ) :
    IsBorelNormal b α ↔ ∃ C : ℝ, 0 < C ∧ HasBoundedCylinderDensity b α C := by
  constructor
  · intro hnorm
    refine ⟨1, zero_lt_one, fun k hk w => ?_⟩
    rw [Filter.limsup_le_iff (isCoboundedUnder_wordCount_div b α w)
      (isBoundedUnder_wordCount_div b α w)]
    intro y hy
    have hlim := hnorm.2 k hk w
    rw [one_div] at hy
    exact (tendsto_order.mp hlim).2 y hy
  · rintro ⟨C, hC, hbd⟩
    rw [isBorelNormal_iff_isEquidistributedModOne_pow hb α,
      Real.isEquidistributedModOne_iff_tendsto_stdExp]
    intro h hh
    have hrange := tendsto_range_stdExp_zero_of_boundedCylinderDensity hb hC hbd hh
    have hdiff : Tendsto
        (fun N : ℕ =>
          (N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * α))) -
          (N : ℂ)⁻¹ * (∑ n ∈ Finset.range N, CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * α))))
        atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hupper : Tendsto (fun N : ℕ => (2 : ℝ) * (1 / (N : ℝ))) atTop (nhds 0) := by
        simpa only [mul_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_mul (2 : ℝ)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      exact (norm_Icc_sub_range_stdExp_le (fun n => (b : ℝ) ^ n * α) h hN).trans_eq (by ring)
    have hadd := hrange.add hdiff
    simp only [zero_add] at hadd
    refine hadd.congr fun N => ?_
    ring

theorem isBorelNormal_iff_exists_boundedIntervalDensity (b : ℕ) (hb : 2 ≤ b) (α : ℝ) :
    IsBorelNormal b α ↔ ∃ C : ℝ, 0 < C ∧ HasBoundedIntervalDensity b α C := by
  rw [isBorelNormal_iff_exists_boundedCylinderDensity b hb α]
  constructor
  · rintro ⟨C, hC, hcyl⟩
    exact ⟨C, hC, (hasBoundedCylinderDensity_iff_hasBoundedIntervalDensity hb α hC.le).mp hcyl⟩
  · rintro ⟨C, hC, hint⟩
    exact ⟨C, hC, (hasBoundedCylinderDensity_iff_hasBoundedIntervalDensity hb α hC.le).mpr hint⟩

noncomputable def logTwoOrbit : ℕ → ℝ
  | 0 => 0
  | n + 1 => Int.fract (2 * logTwoOrbit n + 1 / ((n + 1 : ℕ) : ℝ))

noncomputable def logTwoTail (n : ℕ) : ℝ :=
  ∑' m : ℕ, 1 / (((n + m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1))

theorem hasSum_bbp_log_two :
    HasSum (fun k : ℕ => 1 / (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1))) (Real.log 2) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := (1 / 2 : ℝ)) (by norm_num)
  have hval : -Real.log (1 - 1 / 2 : ℝ) = Real.log 2 := by
    rw [show (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  rw [hval] at h
  refine h.congr_fun fun k => ?_
  rw [one_div_pow, div_eq_mul_inv, one_div, mul_inv]
  push_cast
  ring

theorem bbp_log_two_identity :
    Real.log 2 = ∑' k : ℕ, 1 / (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1)) :=
  hasSum_bbp_log_two.tsum_eq.symm

private lemma fract_two_mul_fract_add (x y : ℝ) :
    Int.fract (2 * Int.fract x + y) = Int.fract (2 * x + y) := by
  rw [show 2 * Int.fract x + y = (2 * x + y) - (((2 * ⌊x⌋ : ℤ) : ℝ)) by
    rw [Int.fract]; push_cast; ring]
  exact Int.fract_sub_intCast _ _

theorem logTwoOrbit_eq_fract_partialSum : ∀ n : ℕ,
    logTwoOrbit n =
      Int.fract (∑ k ∈ Finset.range n, (2 : ℝ) ^ (n - 1 - k) / ((k + 1 : ℕ) : ℝ))
  | 0 => by simp [logTwoOrbit]
  | n + 1 => by
    rw [logTwoOrbit, logTwoOrbit_eq_fract_partialSum n, fract_two_mul_fract_add]
    congr 1
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hexp : n - k = (n - 1 - k) + 1 := by omega
    rw [hexp, pow_succ', mul_div_assoc]

private lemma summable_half_succ : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1)) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
    Nat.succ_injective

private lemma tsum_half_succ : (∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1)) = 1 := by
  have h : (∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1)) = (1 / 2 : ℝ) * ∑' m : ℕ, (1 / 2 : ℝ) ^ m := by
    simp_rw [pow_succ']
    exact tsum_mul_left
  rw [h, tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)]
  norm_num

private lemma summable_logTwoTail (n : ℕ) :
    Summable fun m : ℕ => 1 / (((n + m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1)) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
    (summable_half_succ.mul_left (1 / ((n + 1 : ℕ) : ℝ)))
  rw [one_div_pow, mul_one_div, div_div]
  refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
  have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + m + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n + 1 ≤ n + m + 1)
  exact mul_le_mul_of_nonneg_right hle (by positivity)

theorem logTwoTail_pos (n : ℕ) : 0 < logTwoTail n := by
  unfold logTwoTail
  have h0 : 0 < 1 / (((n + 0 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (0 + 1)) := by positivity
  exact lt_of_lt_of_le h0 ((summable_logTwoTail n).le_tsum 0 fun _ _ => by positivity)

theorem logTwoTail_lt (n : ℕ) : logTwoTail n < 1 / ((n + 1 : ℕ) : ℝ) := by
  unfold logTwoTail
  have hdom : Summable fun m : ℕ => (1 / ((n + 1 : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ (m + 1) :=
    summable_half_succ.mul_left _
  have hle : ∀ m : ℕ,
      1 / (((n + m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1)) ≤
        (1 / ((n + 1 : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ (m + 1) := fun m => by
    rw [one_div_pow, mul_one_div, div_div]
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    have h1 : ((n + 1 : ℕ) : ℝ) ≤ ((n + m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n + 1 ≤ n + m + 1)
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hlt1 :
      1 / (((n + 1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (1 + 1)) <
        (1 / ((n + 1 : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ (1 + 1) := by
    rw [one_div_pow, mul_one_div, div_div]
    refine div_lt_div_of_pos_left zero_lt_one (by positivity) ?_
    have h1 : ((n + 1 : ℕ) : ℝ) < ((n + 1 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n + 1 < n + 1 + 1)
    exact mul_lt_mul_of_pos_right h1 (by positivity)
  have htsum := (summable_logTwoTail n).tsum_lt_tsum (i := 1) hle hlt1 hdom
  rw [tsum_mul_left, tsum_half_succ, mul_one] at htsum
  exact htsum

theorem pow_two_mul_log_two_eq (n : ℕ) :
    (2 : ℝ) ^ n * Real.log 2 =
      (∑ k ∈ Finset.range n, (2 : ℝ) ^ (n - 1 - k) / ((k + 1 : ℕ) : ℝ)) + logTwoTail n := by
  have hsumm := hasSum_bbp_log_two.summable
  rw [bbp_log_two_identity, ← hsumm.sum_add_tsum_nat_add n, mul_add, Finset.mul_sum,
    ← tsum_mul_left]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1 - k) * (2 : ℝ) ^ (k + 1) := by
      rw [← pow_add, show n - 1 - k + (k + 1) = n by omega]
    rw [hpow]
    have h2ne : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    field_simp [h2ne]
  · unfold logTwoTail
    refine tsum_congr fun m => ?_
    have hidx : m + n + 1 = n + m + 1 := by omega
    rw [hidx, show n + m + 1 = n + (m + 1) by omega, pow_add]
    have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h2ne]

theorem distInt_logTwoOrbit_sub_pow_log_two_lt (n : ℕ) :
    Real.distInt (logTwoOrbit n - (2 : ℝ) ^ n * Real.log 2) < 1 / ((n + 1 : ℕ) : ℝ) := by
  set P : ℝ := ∑ k ∈ Finset.range n, (2 : ℝ) ^ (n - 1 - k) / ((k + 1 : ℕ) : ℝ)
  have horb : logTwoOrbit n = Int.fract P := logTwoOrbit_eq_fract_partialSum n
  have hlog := pow_two_mul_log_two_eq n
  have hsub : logTwoOrbit n - (2 : ℝ) ^ n * Real.log 2 = -logTwoTail n - (⌊P⌋ : ℝ) := by
    rw [horb, Int.fract, hlog]
    dsimp only [P]
    ring
  rw [hsub, Real.distInt_sub_intCast, Real.distInt_neg]
  calc
    Real.distInt (logTwoTail n) ≤ |logTwoTail n| := Real.distInt_le_abs _
    _ = logTwoTail n := abs_of_pos (logTwoTail_pos n)
    _ < 1 / ((n + 1 : ℕ) : ℝ) := logTwoTail_lt n

private lemma sum_Icc_inv_succ_le_log (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) := by
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hint_eq : ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (1 : ℝ) / t =
        Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
      rw [integral_one_div_of_pos hn_pos hn1_pos, Real.log_div hn1_pos.ne' hn_pos.ne']
    rw [← hint_eq]
    have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have hcont : ContinuousOn (fun t : ℝ => (1 : ℝ) / t) (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
      rw [Set.uIcc_of_le hle]
      exact continuousOn_const.div continuousOn_id fun t ht => by linarith [ht.1]
    have hmono := intervalIntegral.integral_mono_on hle (intervalIntegrable_const (μ := volume))
      hcont.intervalIntegrable fun t ht =>
        one_div_le_one_div_of_le (by linarith [ht.1]) ht.2
    have hsub : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
    simpa only [intervalIntegral.integral_const, smul_eq_mul, hsub, one_mul] using hmono
  have htele : ∀ M : ℕ,
      ∑ n ∈ Finset.Icc 1 M, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) =
        Real.log ((M + 1 : ℕ) : ℝ) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 M), ih]
      ring
  exact (Finset.sum_le_sum hterm).trans_eq (htele N)

private lemma distInt_nat_mul_le_mul (k : ℕ) (x : ℝ) :
    Real.distInt ((k : ℝ) * x) ≤ (k : ℝ) * Real.distInt x := by
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq x
  calc
    Real.distInt ((k : ℝ) * x)
      ≤ |(k : ℝ) * x - (((k : ℤ) * m : ℤ) : ℝ)| := Real.distInt_le_abs_sub_int _ _
    _ = |(k : ℝ) * (x - m)| := by push_cast; ring_nf
    _ = (k : ℝ) * |x - m| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    _ = (k : ℝ) * Real.distInt x := by rw [hm]

theorem logTwoOrbit_weyl_sum_diff_le (h : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ‖(N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * logTwoOrbit n)) -
      (N : ℂ)⁻¹ *
        (∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * ((2 : ℝ) ^ n * Real.log 2)))‖ ≤
      2 * Real.pi * (h : ℝ) * Real.log ((N + 1 : ℕ) : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum_le :
      ‖∑ n ∈ Finset.Icc 1 N,
        (CircleMethod.stdExp ((h : ℝ) * logTwoOrbit n) -
          CircleMethod.stdExp ((h : ℝ) * ((2 : ℝ) ^ n * Real.log 2)))‖ ≤
      2 * Real.pi * (h : ℝ) * Real.log ((N + 1 : ℕ) : ℝ) := by
    calc
      ‖∑ n ∈ Finset.Icc 1 N,
          (CircleMethod.stdExp ((h : ℝ) * logTwoOrbit n) -
            CircleMethod.stdExp ((h : ℝ) * ((2 : ℝ) ^ n * Real.log 2)))‖
        ≤ ∑ n ∈ Finset.Icc 1 N,
            ‖CircleMethod.stdExp ((h : ℝ) * logTwoOrbit n) -
              CircleMethod.stdExp ((h : ℝ) * ((2 : ℝ) ^ n * Real.log 2))‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, (2 * Real.pi * (h : ℝ)) * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun n _ => ?_
          calc
            ‖CircleMethod.stdExp ((h : ℝ) * logTwoOrbit n) -
                CircleMethod.stdExp ((h : ℝ) * ((2 : ℝ) ^ n * Real.log 2))‖
              ≤ 2 * Real.pi * Real.distInt ((h : ℝ) * logTwoOrbit n -
                  (h : ℝ) * ((2 : ℝ) ^ n * Real.log 2)) :=
                CircleMethod.norm_stdExp_sub_stdExp_le_two_pi_mul_distInt _ _
            _ = 2 * Real.pi *
                  Real.distInt ((h : ℝ) * (logTwoOrbit n - (2 : ℝ) ^ n * Real.log 2)) := by
                ring_nf
            _ ≤ 2 * Real.pi *
                  ((h : ℝ) * Real.distInt (logTwoOrbit n - (2 : ℝ) ^ n * Real.log 2)) := by
                gcongr; exact distInt_nat_mul_le_mul h _
            _ ≤ 2 * Real.pi * ((h : ℝ) * (1 / ((n + 1 : ℕ) : ℝ))) := by
                gcongr; exact (distInt_logTwoOrbit_sub_pow_log_two_lt n).le
            _ = (2 * Real.pi * (h : ℝ)) * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by ring
      _ = (2 * Real.pi * (h : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * Real.pi * (h : ℝ)) * Real.log ((N + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_succ_le_log N) (by positivity)
  calc
    (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N,
        (CircleMethod.stdExp ((h : ℝ) * logTwoOrbit n) -
          CircleMethod.stdExp ((h : ℝ) * ((2 : ℝ) ^ n * Real.log 2)))‖
      ≤ (N : ℝ)⁻¹ * (2 * Real.pi * (h : ℝ) * Real.log ((N + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hNpos.le)
    _ = 2 * Real.pi * (h : ℝ) * Real.log ((N + 1 : ℕ) : ℝ) / (N : ℝ) := by ring

private lemma tendsto_log_succ_div_nat :
    Tendsto (fun N : ℕ => Real.log ((N + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (nhds 0) := by
  have hsq : Tendsto (fun N : ℕ => (4 : ℝ) / Real.sqrt (N : ℝ)) atTop (nhds 0) := by
    have hsqrt_top : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have h0 := (tendsto_inv_atTop_zero.comp hsqrt_top).const_mul (4 : ℝ)
    rw [mul_zero] at h0
    exact h0.congr fun N => by simp [div_eq_mul_inv]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + 1)))
      (Nat.cast_nonneg N)
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_le : Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((N + 1 : ℕ) : ℝ) := by
      have h1 : Real.log (Real.sqrt ((N + 1 : ℕ) : ℝ)) ≤ Real.sqrt ((N + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hN1pos)
      have h2 : Real.log ((N + 1 : ℕ) : ℝ) = 2 * Real.log (Real.sqrt ((N + 1 : ℕ) : ℝ)) := by
        rw [Real.log_sqrt hN1pos.le]; ring
      linarith
    have hsq_le : Real.sqrt ((N + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      have hle : ((N + 1 : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by
        have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        push_cast; linarith
      calc
        Real.sqrt ((N + 1 : ℕ) : ℝ) ≤ Real.sqrt (4 * (N : ℝ)) := Real.sqrt_le_sqrt hle
        _ = Real.sqrt 4 * Real.sqrt (N : ℝ) := Real.sqrt_mul (by norm_num) _
        _ = 2 * Real.sqrt (N : ℝ) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    have hsq_mul : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
    rw [div_le_div_iff₀ hNpos hsqN_pos]
    nlinarith

theorem logTwoOrbit_equidistributed_iff_pow_log_two :
    Real.IsEquidistributedModOne logTwoOrbit ↔
      Real.IsEquidistributedModOne (fun n : ℕ => (2 : ℝ) ^ n * Real.log 2) := by
  rw [Real.isEquidistributedModOne_iff_tendsto_stdExp,
    Real.isEquidistributedModOne_iff_tendsto_stdExp]
  have hdiff : ∀ h : ℕ,
      Tendsto
        (fun N : ℕ =>
          (N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * logTwoOrbit n)) -
          (N : ℂ)⁻¹ *
            (∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * ((2 : ℝ) ^ n * Real.log 2))))
        atTop (nhds 0) := fun h => by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hupper : Tendsto
        (fun N : ℕ => (2 * Real.pi * (h : ℝ)) * (Real.log ((N + 1 : ℕ) : ℝ) / (N : ℝ)))
        atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_log_succ_div_nat.const_mul (2 * Real.pi * (h : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact (logTwoOrbit_weyl_sum_diff_le h hN).trans_eq (by ring)
  constructor
  · intro horb h hh
    have hsub := (horb h hh).sub (hdiff h)
    simp only [sub_zero] at hsub
    refine hsub.congr fun N => ?_
    ring
  · intro hlog h hh
    have hadd := (hlog h hh).add (hdiff h)
    simp only [zero_add] at hadd
    refine hadd.congr fun N => ?_
    ring

theorem logTwoOrbit_equidistributed_iff_borelNormal_2 :
    Real.IsEquidistributedModOne logTwoOrbit ↔ IsBorelNormal 2 (Real.log 2) :=
  logTwoOrbit_equidistributed_iff_pow_log_two.trans
    (isBorelNormal_iff_isEquidistributedModOne_pow (b := 2) le_rfl (Real.log 2)).symm

theorem irrational_log_two : Irrational (Real.log 2) := by
  rintro ⟨r, hr⟩
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hr_pos : (0 : ℚ) < r := by
    have : (0 : ℝ) < (r : ℝ) := hr.symm ▸ hlog_pos
    exact_mod_cast this
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
  set a : ℕ := r.num.natAbs
  set b : ℕ := r.den
  have ha_pos : 0 < a := Int.natAbs_pos.mpr hnum_pos.ne'
  have ha_cast : (a : ℤ) = r.num := Int.natAbs_of_nonneg hnum_pos.le
  have hb_pos : 0 < b := r.pos
  have ha_eq : (a : ℝ) = (b : ℝ) * Real.log 2 := by
    have hq : (r : ℝ) = (a : ℝ) / (b : ℝ) := by
      rw [Rat.cast_def, ← ha_cast]
      rfl
    have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
    have hdiv : (a : ℝ) / (b : ℝ) = Real.log 2 := hq.symm.trans hr
    have hmul : (a : ℝ) = Real.log 2 * (b : ℝ) := (div_eq_iff hb0).mp hdiv
    linarith
  have hexp_real : Real.exp (a : ℝ) = ((2 ^ b : ℕ) : ℝ) := by
    rw [ha_eq, mul_comm, Real.exp_mul, Real.exp_log zero_lt_two, Real.rpow_natCast]
    push_cast
    rfl
  have hexp_complex : Complex.exp (a : ℂ) = ((2 ^ b : ℕ) : ℂ) := by
    have h1 : Complex.exp (a : ℂ) = (Real.exp (a : ℝ) : ℂ) := by
      simp
    rw [h1, hexp_real]
    norm_cast
  let f : Polynomial ℤ := Polynomial.X - Polynomial.C (a : ℤ)
  have hf0 : f.eval 0 ≠ 0 := by
    simp only [f, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, neg_ne_zero]
    exact_mod_cast ha_pos.ne'
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf0
  set K : ℝ := max |c| 1
  have hK_ge1 : 1 ≤ K := le_max_right _ _
  have hK_pos : 0 < K := by linarith
  have hc_le_K : |c| ≤ K := le_max_left _ _
  have hlim : Tendsto (fun m : ℕ => K ^ (m + 1) / (m ! : ℝ)) atTop (nhds 0) := by
    have h0 := (FloorSemiring.tendsto_pow_div_factorial_atTop K).const_mul K
    rw [mul_zero] at h0
    refine h0.congr fun m => ?_
    rw [pow_succ', mul_div_assoc]
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max (max (a + 1) 3) (M₀ + 1))
  have hp_gt_a : (f.eval 0).natAbs < p := by
    have hev : (f.eval 0).natAbs = a := by
      simp [f]
    rw [hev]
    have : a + 1 ≤ p := ((le_max_left (a + 1) 3).trans (le_max_left _ _)).trans hp_ge
    omega
  have hp_ge3 : 3 ≤ p := ((le_max_right (a + 1) 3).trans (le_max_left _ _)).trans hp_ge
  have hp_sub_ge : M₀ ≤ p - 1 := by
    have : M₀ + 1 ≤ p := (le_max_right _ (M₀ + 1)).trans hp_ge
    omega
  obtain ⟨nₚ, hndvd, gₚ, _, happrox⟩ := hc p hp_gt_a hp_prime
  have ha_root : (a : ℂ) ∈ f.aroots ℂ := by
    rw [Polynomial.mem_aroots]
    refine ⟨Polynomial.X_sub_C_ne_zero (a : ℤ), ?_⟩
    simp [f]
  have hbound := happrox ha_root
  have haeval : Polynomial.aeval (a : ℂ) gₚ = ((gₚ.eval (a : ℤ) : ℤ) : ℂ) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
    push_cast
    rfl
  set M : ℤ := nₚ * ((2 ^ b : ℕ) : ℤ) - (p : ℤ) * gₚ.eval (a : ℤ)
  have hM_eq :
      (nₚ : ℤ) • Complex.exp (a : ℂ) - (p : ℕ) • Polynomial.aeval (a : ℂ) gₚ = (M : ℂ) := by
    rw [hexp_complex, haeval, zsmul_eq_mul, nsmul_eq_mul]
    dsimp only [M]
    push_cast
    ring
  rw [hM_eq] at hbound
  have hM_ne : M ≠ 0 := by
    intro hM0
    have hdvd_prod : (p : ℤ) ∣ nₚ * ((2 ^ b : ℕ) : ℤ) := by
      refine ⟨gₚ.eval (a : ℤ), ?_⟩
      dsimp only [M] at hM0
      linarith
    have hp_int_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
    rcases hp_int_prime.dvd_or_dvd hdvd_prod with h1 | h2
    · exact hndvd h1
    · have hp_dvd_pow : p ∣ 2 ^ b := Int.natCast_dvd_natCast.mp h2
      have hp_dvd_two : p ∣ 2 := hp_prime.dvd_of_dvd_pow hp_dvd_pow
      have hp_le2 : p ≤ 2 := Nat.le_of_dvd zero_lt_two hp_dvd_two
      omega
  have hM_norm_ge : (1 : ℝ) ≤ ‖(M : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hM_ne
  have hlt1 : c ^ p / ((p - 1)! : ℝ) < 1 := by
    have hsmall := hM₀ (p - 1) hp_sub_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
    have hsub1 : (p - 1) + 1 = p := Nat.sub_add_cancel (by omega)
    rw [hsub1] at hsmall
    have hc_pow : c ^ p ≤ K ^ p := by
      calc
        c ^ p ≤ |c ^ p| := le_abs_self _
        _ = |c| ^ p := abs_pow c p
        _ ≤ K ^ p := pow_le_pow_left₀ (abs_nonneg c) hc_le_K p
    exact (div_le_div_of_nonneg_right hc_pow (by positivity)).trans_lt hsmall
  linarith

private lemma not_tendsto_finite_set_of_distInt_close {s t : ℕ → ℝ}
    (hclose : Tendsto (fun n : ℕ => Real.distInt (s n - t n)) atTop (nhds 0))
    (F : Finset ℝ) (hF : F.Nonempty)
    (ht : ¬ Tendsto (fun n : ℕ => F.inf' hF fun c => Real.distInt (t n - c)) atTop (nhds 0)) :
    ¬ Tendsto (fun n : ℕ => F.inf' hF fun c => Real.distInt (s n - c)) atTop (nhds 0) := by
  intro hs
  apply ht
  have hsum : Tendsto
      (fun n : ℕ => Real.distInt (s n - t n) + F.inf' hF fun c => Real.distInt (s n - c))
      atTop (nhds 0) := by
    simpa only [add_zero] using hclose.add hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => Finset.le_inf' hF _ fun _ _ => Real.distInt_nonneg _) fun n => ?_
  obtain ⟨c, hcF, hceq⟩ := Finset.exists_mem_eq_inf' hF (fun c => Real.distInt (s n - c))
  rw [hceq]
  calc
    F.inf' hF (fun c => Real.distInt (t n - c))
      ≤ Real.distInt (t n - c) := Finset.inf'_le (fun c => Real.distInt (t n - c)) hcF
    _ ≤ Real.distInt (t n - s n) + Real.distInt (s n - c) := Real.distInt_sub_le (t n) (s n) c
    _ = Real.distInt (s n - t n) + Real.distInt (s n - c) := by rw [Real.distInt_sub_comm]

theorem logTwoOrbit_not_tendsto_finite_set (F : Finset ℝ) (hF : F.Nonempty) :
    ¬ Tendsto (fun n : ℕ => F.inf' hF fun c => Real.distInt (logTwoOrbit n - c))
        atTop (nhds 0) := by
  have hclose : Tendsto
      (fun n : ℕ => Real.distInt (logTwoOrbit n - (2 : ℝ) ^ n * Real.log 2))
      atTop (nhds 0) := by
    have hup : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun _ => Real.distInt_nonneg _) (fun n => (distInt_logTwoOrbit_sub_pow_log_two_lt n).le)
  exact not_tendsto_finite_set_of_distInt_close hclose F hF
    (HypothesisABarrier.not_tendsto_finite_attractor_pow_mul_irrational
      le_rfl irrational_log_two F hF)

noncomputable def piSqBbpTerm (k : ℕ) : ℝ :=
  16 / (8 * (k : ℝ) + 1) ^ 2 - 16 / (8 * (k : ℝ) + 2) ^ 2 -
    8 / (8 * (k : ℝ) + 3) ^ 2 - 16 / (8 * (k : ℝ) + 4) ^ 2 -
    4 / (8 * (k : ℝ) + 5) ^ 2 - 4 / (8 * (k : ℝ) + 6) ^ 2 +
    2 / (8 * (k : ℝ) + 7) ^ 2

noncomputable def piSqOrbit : ℕ → ℝ
  | 0 => 0
  | n + 1 => Int.fract (16 * piSqOrbit n + piSqBbpTerm n)

noncomputable def piSqTail (n : ℕ) : ℝ :=
  ∑' m : ℕ, (16 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * piSqBbpTerm (n + m)

private noncomputable def li2R (x : ℝ) : ℝ :=
  ∑' n : ℕ, x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2

private noncomputable def li2C (z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ 2

private lemma summable_inv_succ_sq :
    Summable fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 :=
  (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective

private lemma hasSum_inv_succ_sq :
    HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
  have h := hasSum_zeta_two
  rw [← hasSum_nat_add_iff' 1] at h
  simpa using h

private lemma summable_li2R {x : ℝ} (hx : |x| ≤ 1) :
    Summable fun n : ℕ => x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
  refine Summable.of_norm_bounded summable_inv_succ_sq fun n => ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2)]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg x) hx) (by positivity)

private lemma li2R_sub_eq_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    li2R b - li2R a = ∫ t in a..b, -Real.log (1 - t) / t := by
  let F : ℕ → ℝ → ℝ := fun n t => t ^ n / ((n + 1 : ℕ) : ℝ)
  let bound : ℕ → ℝ → ℝ := fun n _ => b ^ n
  have hbound_summ : Summable fun n : ℕ => b ^ n :=
    summable_geometric_of_lt_one (ha.le.trans hab) hb
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Set.uIoc a b)) := fun n =>
    (by fun_prop : Continuous (F n)).aestronglyMeasurable
  have hbound : ∀ n : ℕ, ∀ᵐ t ∂volume, t ∈ Set.uIoc a b → ‖F n t‖ ≤ bound n t := fun n =>
    Filter.Eventually.of_forall fun t ht => by
      rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
      have ht0 : 0 ≤ t := ha.le.trans ht.1.le
      dsimp only [F, bound]
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg ht0 n),
        abs_of_pos (Nat.cast_pos.mpr (Nat.succ_pos n))]
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      calc
        t ^ n / ((n + 1 : ℕ) : ℝ) ≤ t ^ n / 1 :=
          div_le_div_of_nonneg_left (pow_nonneg ht0 n) zero_lt_one h1
        _ = t ^ n := div_one _
        _ ≤ b ^ n := pow_le_pow_left₀ ht0 ht.2 n
  have hlim : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b →
      HasSum (fun n => F n t) (-Real.log (1 - t) / t) :=
    Filter.Eventually.of_forall fun t ht => by
      rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
      have ht_pos : 0 < t := ha.trans ht.1
      have ht_abs : |t| < 1 := by rw [abs_of_pos ht_pos]; exact ht.2.trans_lt hb
      have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one ht_abs).div_const t
      refine hlog.congr_fun fun n => ?_
      dsimp only [F]
      rw [pow_succ']
      push_cast
      field_simp [ht_pos.ne']
  have hbound_int : IntervalIntegrable (fun t : ℝ => ∑' n : ℕ, bound n t) volume a b := by
    simpa only [bound] using
      (intervalIntegrable_const (c := ∑' n : ℕ, b ^ n) (μ := volume) (a := a) (b := b))
  have hmain := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := a) (b := b) (F := F) (f := fun t => -Real.log (1 - t) / t) bound
    hmeas hbound (Filter.Eventually.of_forall fun _ _ => hbound_summ) hbound_int hlim
  have hpiece : ∀ n : ℕ,
      ∫ t in a..b, F n t =
        b ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2 - a ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2 := fun n => by
    dsimp only [F]
    rw [intervalIntegral.integral_div, integral_pow, div_div, sq]
    push_cast
    ring
  simp_rw [hpiece] at hmain
  have hb_sum := summable_li2R (by rw [abs_of_pos (ha.trans_le hab)]; exact hb.le)
  have ha_sum := summable_li2R (by rw [abs_of_pos ha]; exact (hab.trans_lt hb).le)
  have hsub := hb_sum.hasSum.sub ha_sum.hasSum
  exact hsub.unique hmain

private lemma tendsto_li2R_zero :
    Tendsto li2R (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hupper :
      Tendsto (fun ε : ℝ => ε * (Real.pi ^ 2 / 6)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.continuousAt (x := (0 : ℝ)))
    simpa only [zero_mul] using h0.mul_const (Real.pi ^ 2 / 6)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact tsum_nonneg fun n => div_nonneg (pow_nonneg (Set.mem_Ioi.mp hε).le _) (by positivity)
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 := hε.2
    have hdom : Summable fun n : ℕ => ε * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
      summable_inv_succ_sq.mul_left ε
    have hle : ∀ n : ℕ,
        ε ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ ε * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := fun n => by
      rw [pow_succ', mul_one_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_of_le_one_right hε0.le (pow_le_one₀ hε0.le hε1.le)
    calc
      li2R ε ≤ ∑' n : ℕ, ε * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
        (summable_li2R (by rw [abs_of_pos hε0]; exact hε1.le)).tsum_le_tsum hle hdom
      _ = ε * (Real.pi ^ 2 / 6) := by rw [tsum_mul_left, hasSum_inv_succ_sq.tsum_eq]

private lemma tendsto_li2R_one_sub :
    Tendsto (fun ε : ℝ => li2R (1 - ε)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi ^ 2 / 6)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  have htail_lim :
      Tendsto (fun M : ℕ => ∑' m : ℕ, (1 : ℝ) / ((m + M + 1 : ℕ) : ℝ) ^ 2) atTop (nhds 0) := by
    have hpart := hasSum_inv_succ_sq.tendsto_sum_nat
    have hsub := tendsto_const_nhds (x := Real.pi ^ 2 / 6) |>.sub hpart
    rw [sub_self] at hsub
    refine hsub.congr fun M => ?_
    have hsp := summable_inv_succ_sq.sum_add_tsum_nat_add M
    rw [hasSum_inv_succ_sq.tsum_eq] at hsp
    linarith
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htail_lim (δ / 3) (by positivity)
  have hM_lt : ∑' m : ℕ, (1 : ℝ) / ((m + M + 1 : ℕ) : ℝ) ^ 2 < δ / 3 := by
    have h1 := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => by positivity)] at h1
    exact h1
  let S : ℝ → ℝ := fun ε => ∑ n ∈ Finset.range M, (1 - ε) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2
  have hS_cont : Continuous S := by
    dsimp only [S]
    exact continuous_finset_sum' _ _ fun n _ =>
      ((continuous_const.sub continuous_id).pow (n + 1)).div_const _
  obtain ⟨η, hη_pos, hη⟩ :=
    Metric.continuousAt_iff.mp (hS_cont.continuousAt (x := 0)) (δ / 3) (by positivity)
  refine ⟨min η 1, lt_min hη_pos zero_lt_one, fun ε hε_pos hε_dist => ?_⟩
  have hε0 : 0 < ε := Set.mem_Ioi.mp hε_pos
  have hε_lt_η : |ε| < η := by
    rw [Real.dist_eq, sub_zero] at hε_dist
    exact hε_dist.trans_le (min_le_left _ _)
  have hε_lt1 : ε < 1 := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0] at hε_dist
    exact hε_dist.trans_le (min_le_right _ _)
  have hS_diff : |S ε - S 0| < δ / 3 := by
    have := hη (by rwa [Real.dist_eq, sub_zero])
    rwa [Real.dist_eq] at this
  have h1e_sum := summable_li2R (x := 1 - ε) (by rw [abs_of_pos (by linarith)]; linarith)
  have hsplit1 : li2R (1 - ε) = S ε + ∑' m : ℕ, (1 - ε) ^ (m + M + 1) / ((m + M + 1 : ℕ) : ℝ) ^ 2 :=
    (h1e_sum.sum_add_tsum_nat_add M).symm
  have hsplit0 : Real.pi ^ 2 / 6 = S 0 + ∑' m : ℕ, (1 : ℝ) / ((m + M + 1 : ℕ) : ℝ) ^ 2 := by
    have hsp := summable_inv_succ_sq.sum_add_tsum_nat_add M
    rw [hasSum_inv_succ_sq.tsum_eq] at hsp
    simpa [S] using hsp.symm
  have htail1_nn : 0 ≤ ∑' m : ℕ, (1 - ε) ^ (m + M + 1) / ((m + M + 1 : ℕ) : ℝ) ^ 2 :=
    tsum_nonneg fun m => div_nonneg (pow_nonneg (by linarith) _) (by positivity)
  have htail1_le :
      (∑' m : ℕ, (1 - ε) ^ (m + M + 1) / ((m + M + 1 : ℕ) : ℝ) ^ 2) ≤
        ∑' m : ℕ, (1 : ℝ) / ((m + M + 1 : ℕ) : ℝ) ^ 2 := by
    refine (h1e_sum.comp_injective (add_left_injective M)).tsum_le_tsum (fun m => ?_)
      (summable_inv_succ_sq.comp_injective (add_left_injective M))
    exact div_le_div_of_nonneg_right (pow_le_one₀ (by linarith) (by linarith)) (by positivity)
  rw [Real.dist_eq, hsplit1, hsplit0]
  have habs_sub := abs_sub_le (S ε - S 0) 0
    ((∑' m : ℕ, (1 : ℝ) / ((m + M + 1 : ℕ) : ℝ) ^ 2) -
      (∑' m : ℕ, (1 - ε) ^ (m + M + 1) / ((m + M + 1 : ℕ) : ℝ) ^ 2))
  have hrew : S ε + (∑' m : ℕ, (1 - ε) ^ (m + M + 1) / ((m + M + 1 : ℕ) : ℝ) ^ 2) -
      (S 0 + ∑' m : ℕ, (1 : ℝ) / ((m + M + 1 : ℕ) : ℝ) ^ 2) =
      (S ε - S 0) -
        ((∑' m : ℕ, (1 : ℝ) / ((m + M + 1 : ℕ) : ℝ) ^ 2) -
          (∑' m : ℕ, (1 - ε) ^ (m + M + 1) / ((m + M + 1 : ℕ) : ℝ) ^ 2)) := by ring
  rw [hrew]
  have hdiff_nn : 0 ≤ (∑' m : ℕ, (1 : ℝ) / ((m + M + 1 : ℕ) : ℝ) ^ 2) -
      (∑' m : ℕ, (1 - ε) ^ (m + M + 1) / ((m + M + 1 : ℕ) : ℝ) ^ 2) := sub_nonneg.mpr htail1_le
  have hdiff_lt : |(∑' m : ℕ, (1 : ℝ) / ((m + M + 1 : ℕ) : ℝ) ^ 2) -
      (∑' m : ℕ, (1 - ε) ^ (m + M + 1) / ((m + M + 1 : ℕ) : ℝ) ^ 2)| < δ / 3 := by
    rw [abs_of_nonneg hdiff_nn]; linarith
  calc
    |(S ε - S 0) - ((∑' m : ℕ, (1 : ℝ) / ((m + M + 1 : ℕ) : ℝ) ^ 2) -
        (∑' m : ℕ, (1 - ε) ^ (m + M + 1) / ((m + M + 1 : ℕ) : ℝ) ^ 2))|
      ≤ |S ε - S 0| + |(∑' m : ℕ, (1 : ℝ) / ((m + M + 1 : ℕ) : ℝ) ^ 2) -
        (∑' m : ℕ, (1 - ε) ^ (m + M + 1) / ((m + M + 1 : ℕ) : ℝ) ^ 2)| := abs_sub _ _
    _ < δ / 3 + δ / 3 := add_lt_add hS_diff hdiff_lt
    _ < δ := by linarith

private lemma tendsto_log_mul_log_one_sub :
    Tendsto (fun ε : ℝ => Real.log ε * Real.log (1 - ε)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlog : Tendsto (fun ε : ℝ => 2 * ‖Real.log ε * ε‖) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : Tendsto (fun ε : ℝ => Real.log ε * ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    simpa only [norm_zero, mul_zero] using h0.norm.const_mul (2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
  have hε0 : 0 < ε := hε.1
  have hε_half : ε < 1 / 2 := hε.2
  have h1e_pos : 0 < 1 - ε := by linarith
  have hlog_neg : Real.log (1 - ε) ≤ 0 := Real.log_nonpos h1e_pos.le (by linarith)
  have hneg_log_le : -Real.log (1 - ε) ≤ 2 * ε := by
    have hinv : -Real.log (1 - ε) = Real.log ((1 - ε)⁻¹) := (Real.log_inv (1 - ε)).symm
    rw [hinv]
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1e_pos)
    have h2 : (1 - ε)⁻¹ - 1 ≤ 2 * ε := by
      have hrew : (1 - ε)⁻¹ - 1 = ε / (1 - ε) := by field_simp [h1e_pos.ne']; ring
      rw [hrew, div_le_iff₀ h1e_pos]
      nlinarith
    exact h1.trans h2
  have habs_le : |Real.log (1 - ε)| ≤ 2 * ε := by
    rw [abs_of_nonpos hlog_neg]
    exact hneg_log_le
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos hε0]
  calc
    |Real.log ε| * |Real.log (1 - ε)| ≤ |Real.log ε| * (2 * ε) :=
      mul_le_mul_of_nonneg_left habs_le (abs_nonneg _)
    _ = 2 * (|Real.log ε| * ε) := by ring

private lemma li2R_half : li2R (1 / 2) = Real.pi ^ 2 / 12 - Real.log 2 ^ 2 / 2 := by
  have hrel : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      2 * li2R (1 / 2) - li2R ε - li2R (1 - ε) =
        -Real.log 2 ^ 2 + Real.log ε * Real.log (1 - ε) := by
    intro ε hε
    have hε0 : 0 < ε := hε.1
    have hε_half : ε < 1 / 2 := hε.2
    have h1 := li2R_sub_eq_integral (a := ε) (b := (1 / 2 : ℝ)) hε0 hε_half.le (by norm_num)
    have h2 := li2R_sub_eq_integral (a := (1 / 2 : ℝ)) (b := 1 - ε)
      (by norm_num) (by linarith) (by linarith)
    have h2_sub : ∫ u in (1 / 2 : ℝ)..(1 - ε), -Real.log (1 - u) / u =
        ∫ t in ε..(1 / 2 : ℝ), -Real.log t / (1 - t) := by
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ => -Real.log (1 - u) / u) (1 : ℝ) (a := ε) (b := (1 / 2 : ℝ))
      have ha : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [ha] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp
    rw [h2_sub] at h2
    have h1sub : Continuous fun t : ℝ => 1 - t := continuous_const.sub continuous_id
    have h1sub_ne : ∀ t ∈ Set.Icc ε (1 / 2 : ℝ), (1 : ℝ) - t ≠ 0 :=
      fun t ht => by linarith [ht.2]
    have hc1 : ContinuousOn (fun t : ℝ => -Real.log (1 - t) / t) (Set.uIcc ε (1 / 2)) := by
      rw [Set.uIcc_of_le hε_half.le]
      refine ContinuousOn.div ?_ continuousOn_id fun t ht => by linarith [ht.1]
      exact ContinuousOn.neg (ContinuousOn.log h1sub.continuousOn h1sub_ne)
    have hc2 : ContinuousOn (fun t : ℝ => -Real.log t / (1 - t)) (Set.uIcc ε (1 / 2)) := by
      rw [Set.uIcc_of_le hε_half.le]
      refine ContinuousOn.div ?_ h1sub.continuousOn h1sub_ne
      exact ContinuousOn.neg (ContinuousOn.log continuousOn_id fun t ht => by linarith [ht.1])
    have hdiff_eq : 2 * li2R (1 / 2) - li2R ε - li2R (1 - ε) =
        ∫ t in ε..(1 / 2 : ℝ), (-Real.log (1 - t) / t - -Real.log t / (1 - t)) := by
      rw [intervalIntegral.integral_sub hc1.intervalIntegrable hc2.intervalIntegrable, ← h1, ← h2]
      ring
    rw [hdiff_eq]
    let F : ℝ → ℝ := fun t => -Real.log t * Real.log (1 - t)
    have hderiv : ∀ t ∈ Set.uIcc ε (1 / 2 : ℝ),
        HasDerivAt F (-Real.log (1 - t) / t - -Real.log t / (1 - t)) t := by
      intro t ht
      rw [Set.uIcc_of_le hε_half.le] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have h1t0 : 1 - t ≠ 0 := by linarith [ht.2]
      have hd1 : HasDerivAt (fun x : ℝ => -Real.log x) (-t⁻¹) t :=
        (Real.hasDerivAt_log ht0).neg
      have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((-1) / (1 - t)) t := by
        have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
          simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
        exact hsub.log h1t0
      refine (hd1.mul hd2).congr_deriv ?_
      field_simp [ht0, h1t0]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc1.sub hc2).intervalIntegrable]
    dsimp only [F]
    have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h12, hlog_half]
    ring
  have hL : Tendsto (fun ε : ℝ => 2 * li2R (1 / 2) - li2R ε - li2R (1 - ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * li2R (1 / 2) - 0 - Real.pi ^ 2 / 6)) :=
    (tendsto_const_nhds.sub tendsto_li2R_zero).sub tendsto_li2R_one_sub
  have hR : Tendsto (fun ε : ℝ => -Real.log 2 ^ 2 + Real.log ε * Real.log (1 - ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-Real.log 2 ^ 2 + 0)) :=
    tendsto_const_nhds.add tendsto_log_mul_log_one_sub
  have hR' : Tendsto (fun ε : ℝ => 2 * li2R (1 / 2) - li2R ε - li2R (1 - ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-Real.log 2 ^ 2 + 0)) := by
    refine hR.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    exact (hrel ε hε).symm
  have heq := tendsto_nhds_unique hL hR'
  linarith

private noncomputable def zPath (t : ℝ) : ℂ := ((1 : ℂ) + (t : ℂ) * Complex.I) / 2

private lemma norm_zPath_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ‖zPath t‖ ≤ 4 / 5 := by
  have hsq : ‖zPath t‖ ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    have hre : (zPath t).re = 1 / 2 := by simp [zPath]
    have him : (zPath t).im = t / 2 := by simp [zPath]
    rw [Complex.normSq_apply, hre, him]
    nlinarith
  nlinarith [norm_nonneg (zPath t)]

private lemma hasDerivAt_zPath (t : ℝ) : HasDerivAt zPath (Complex.I / 2) t := by
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) Complex.I t := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
      (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
  have h2 : HasDerivAt (fun x : ℝ => (1 : ℂ) + (x : ℂ) * Complex.I) Complex.I t :=
    h1.const_add 1
  exact h2.div_const 2

private lemma integral_zPath_pow_mul (n : ℕ) (u : ℝ) :
    ∫ t in (0 : ℝ)..u, zPath t ^ n * (Complex.I / 2) =
      (zPath u ^ (n + 1) - zPath 0 ^ (n + 1)) / ((n + 1 : ℕ) : ℂ) := by
  let F : ℝ → ℂ := fun t => zPath t ^ (n + 1) / ((n + 1 : ℕ) : ℂ)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) u, HasDerivAt F (zPath t ^ n * (Complex.I / 2)) t := by
    intro t _
    have hpow := (hasDerivAt_zPath t).pow (n + 1)
    refine (hpow.div_const ((n + 1 : ℕ) : ℂ)).congr_deriv ?_
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    simp only [Nat.add_sub_cancel]
    field_simp [hne]
  have hcont : Continuous fun t : ℝ => zPath t ^ n * (Complex.I / 2) := by
    unfold zPath; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 u)]
  dsimp only [F]
  rw [sub_div]

private lemma hasSum_log_zPath {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    HasSum (fun n : ℕ => zPath u ^ (n + 1) / ((n + 1 : ℕ) : ℂ))
      (((-Real.log ((1 + u ^ 2) / 4) / 2 : ℝ) : ℂ) + ((Real.arctan u : ℝ) : ℂ) * Complex.I) := by
  let F : ℕ → ℝ → ℂ := fun n t => zPath t ^ n * (Complex.I / 2)
  let bound : ℕ → ℝ → ℝ := fun n _ => (4 / 5 : ℝ) ^ n
  let rhs : ℝ → ℂ := fun t =>
    ((-t / (1 + t ^ 2) : ℝ) : ℂ) + ((1 / (1 + t ^ 2) : ℝ) : ℂ) * Complex.I
  have hbound_summ : Summable fun n : ℕ => (4 / 5 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Set.uIoc 0 u)) := fun n =>
    (by unfold F zPath; fun_prop : Continuous (F n)).aestronglyMeasurable
  have hbound : ∀ n : ℕ, ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 u → ‖F n t‖ ≤ bound n t := fun n =>
    Filter.Eventually.of_forall fun t ht => by
      rw [Set.uIoc_of_le hu0, Set.mem_Ioc] at ht
      have hzn := norm_zPath_le ht.1.le (ht.2.trans hu1)
      dsimp only [F, bound]
      rw [norm_mul, norm_pow, norm_div, Complex.norm_I, Complex.norm_ofNat]
      have hle1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
      exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) n) hle1).trans
        (pow_le_pow_left₀ (norm_nonneg _) hzn n)
  have hlim : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 u → HasSum (fun n => F n t) (rhs t) :=
    Filter.Eventually.of_forall fun t ht => by
      rw [Set.uIoc_of_le hu0, Set.mem_Ioc] at ht
      have hzn : ‖zPath t‖ < 1 := (norm_zPath_le ht.1.le (ht.2.trans hu1)).trans_lt (by norm_num)
      have hgeom := (hasSum_geometric_of_norm_lt_one hzn).mul_right (Complex.I / 2)
      convert hgeom using 1
      have hden1 : (1 : ℂ) - zPath t ≠ 0 := fun h0 => by
        have h1 : zPath t = 1 := sub_eq_zero.mp h0 |>.symm
        rw [h1, norm_one] at hzn
        exact lt_irrefl 1 hzn
      have hden2 : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by
        have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
        exact_mod_cast hpos.ne'
      symm
      rw [inv_mul_eq_iff_eq_mul₀ hden1]
      dsimp only [rhs, zPath]
      push_cast
      apply mul_left_cancel₀ hden2
      have hR : (1 + (t : ℂ) ^ 2) *
          ((1 - (1 + (t : ℂ) * Complex.I) / 2) *
            (-(t : ℂ) / (1 + (t : ℂ) ^ 2) + 1 / (1 + (t : ℂ) ^ 2) * Complex.I)) =
          (1 - (1 + (t : ℂ) * Complex.I) / 2) * (-(t : ℂ) + Complex.I) := by
        field_simp [hden2]
      rw [hR]
      ring_nf
      simp only [Complex.I_sq]
      ring
  have hbound_int : IntervalIntegrable (fun t : ℝ => ∑' n : ℕ, bound n t) volume (0 : ℝ) u := by
    simpa only [bound] using
      (intervalIntegrable_const
        (c := ∑' n : ℕ, (4 / 5 : ℝ) ^ n) (μ := volume) (a := (0 : ℝ)) (b := u))
  have hmain := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := (0 : ℝ)) (b := u) (F := F) (f := rhs) bound
    hmeas hbound (Filter.Eventually.of_forall fun _ _ => hbound_summ) hbound_int hlim
  have hrhs_int : ∫ t in (0 : ℝ)..u, rhs t =
      (((-Real.log (1 + u ^ 2) / 2 : ℝ) : ℂ) + ((Real.arctan u : ℝ) : ℂ) * Complex.I) := by
    have hden_cont : Continuous fun t : ℝ => 1 + t ^ 2 := continuous_const.add (continuous_pow 2)
    have hden_ne : ∀ t : ℝ, 1 + t ^ 2 ≠ 0 := fun t => by positivity
    have hc1 : Continuous fun t : ℝ => -t / (1 + t ^ 2) :=
      continuous_neg.div hden_cont hden_ne
    have hc2 : Continuous fun t : ℝ => (1 : ℝ) / (1 + t ^ 2) :=
      continuous_const.div hden_cont hden_ne
    have hi1 : IntervalIntegrable (fun t : ℝ => ((-t / (1 + t ^ 2) : ℝ) : ℂ)) volume 0 u :=
      (Complex.continuous_ofReal.comp hc1).intervalIntegrable 0 u
    have hi2 : IntervalIntegrable
        (fun t : ℝ => ((1 / (1 + t ^ 2) : ℝ) : ℂ) * Complex.I) volume 0 u :=
      ((Complex.continuous_ofReal.comp hc2).mul continuous_const).intervalIntegrable 0 u
    dsimp only [rhs]
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
    have hI1 : ∫ t in (0 : ℝ)..u, -t / (1 + t ^ 2) = -Real.log (1 + u ^ 2) / 2 := by
      let G₁ : ℝ → ℝ := fun t => -Real.log (1 + t ^ 2) / 2
      have hd1 : ∀ t ∈ Set.uIcc (0 : ℝ) u, HasDerivAt G₁ (-t / (1 + t ^ 2)) t := by
        intro t _
        have hpos : 1 + t ^ 2 ≠ 0 := by positivity
        have hsq : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
          simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
        refine (((hsq.log hpos).neg).div_const 2).congr_deriv ?_
        field_simp [hpos]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 (hc1.intervalIntegrable 0 u)]
      simp [G₁]
    have hI2 : ∫ t in (0 : ℝ)..u, (1 : ℝ) / (1 + t ^ 2) = Real.arctan u := by
      have hd2 : ∀ t ∈ Set.uIcc (0 : ℝ) u, HasDerivAt Real.arctan ((1 : ℝ) / (1 + t ^ 2)) t := by
        intro t _
        simpa only [one_div] using Real.hasDerivAt_arctan t
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 (hc2.intervalIntegrable 0 u)]
      simp
    rw [hI1, hI2]
  rw [hrhs_int] at hmain
  have hbase :
      HasSum (fun n : ℕ => zPath 0 ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) ((Real.log 2 : ℝ) : ℂ) := by
    have h := hasSum_bbp_log_two.map Complex.ofRealCLM Complex.continuous_ofReal
    refine h.congr_fun fun n => ?_
    dsimp only [Function.comp_apply, Complex.ofRealCLM_apply]
    simp only [zPath, Complex.ofReal_zero, zero_mul, add_zero]
    push_cast
    rw [one_div_pow, div_div, mul_comm]
  have htot := hmain.add hbase
  have hterm : ∀ n : ℕ,
      zPath u ^ (n + 1) / ((n + 1 : ℕ) : ℂ) =
        (∫ t in (0 : ℝ)..u, F n t) + zPath 0 ^ (n + 1) / ((n + 1 : ℕ) : ℂ) := fun n => by
    dsimp only [F]
    rw [integral_zPath_pow_mul n u]
    ring
  convert htot.congr_fun hterm using 1
  have hlog_eq : -Real.log (1 + u ^ 2) / 2 + Real.log 2 = -Real.log ((1 + u ^ 2) / 4) / 2 := by
    have hpos : (0 : ℝ) < 1 + u ^ 2 := by positivity
    rw [Real.log_div hpos.ne' (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  rw [← hlog_eq, Complex.ofReal_add]
  ring

private lemma re_li2C_half_add_half_I :
    (li2C ((1 + Complex.I) / 2)).re = 5 * Real.pi ^ 2 / 96 - Real.log 2 ^ 2 / 8 := by
  let F : ℕ → ℝ → ℂ := fun n t => (zPath t ^ n / ((n + 1 : ℕ) : ℂ)) * (Complex.I / 2)
  let bound : ℕ → ℝ → ℝ := fun n _ => (4 / 5 : ℝ) ^ n
  let L : ℝ → ℂ := fun t =>
    ((-Real.log ((1 + t ^ 2) / 4) / 2 : ℝ) : ℂ) + ((Real.arctan t : ℝ) : ℂ) * Complex.I
  let f : ℝ → ℂ := fun t => L t * ((Complex.I / 2) / zPath t)
  have hbound_summ : Summable fun n : ℕ => (4 / 5 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Set.uIoc 0 1)) := fun n =>
    (by unfold F zPath; fun_prop : Continuous (F n)).aestronglyMeasurable
  have hbound : ∀ n : ℕ, ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 1 → ‖F n t‖ ≤ bound n t := fun n =>
    Filter.Eventually.of_forall fun t ht => by
      rw [Set.uIoc_of_le zero_le_one, Set.mem_Ioc] at ht
      have hzn := norm_zPath_le ht.1.le ht.2
      dsimp only [F, bound]
      rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, norm_div, Complex.norm_I,
        Complex.norm_ofNat]
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hdiv : ‖zPath t‖ ^ n / ((n + 1 : ℕ) : ℝ) ≤ ‖zPath t‖ ^ n :=
        div_le_self (pow_nonneg (norm_nonneg _) n) h1
      have hle1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
      exact (mul_le_of_le_one_right
          (div_nonneg (pow_nonneg (norm_nonneg _) n) (by positivity)) hle1).trans
        (hdiv.trans (pow_le_pow_left₀ (norm_nonneg _) hzn n))
  have hlim : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 1 → HasSum (fun n => F n t) (f t) :=
    Filter.Eventually.of_forall fun t ht => by
      rw [Set.uIoc_of_le zero_le_one, Set.mem_Ioc] at ht
      have hzt_ne : zPath t ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp [zPath] at this
      have hsum := (hasSum_log_zPath ht.1.le ht.2).mul_right ((Complex.I / 2) / zPath t)
      refine hsum.congr_fun fun n => ?_
      dsimp only [F]
      rw [pow_succ']
      field_simp [hzt_ne]
  have hbound_int : IntervalIntegrable (fun t : ℝ => ∑' n : ℕ, bound n t) volume (0 : ℝ) 1 := by
    simpa only [bound] using
      (intervalIntegrable_const
        (c := ∑' n : ℕ, (4 / 5 : ℝ) ^ n) (μ := volume) (a := (0 : ℝ)) (b := 1))
  have hmain := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := (0 : ℝ)) (b := 1) (F := F) (f := f) bound
    hmeas hbound (Filter.Eventually.of_forall fun _ _ => hbound_summ) hbound_int hlim
  have hpiece : ∀ n : ℕ,
      ∫ t in (0 : ℝ)..1, F n t =
        zPath 1 ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ 2 -
          zPath 0 ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ 2 := fun n => by
    dsimp only [F]
    have hrew : (fun t : ℝ => zPath t ^ n / ((n + 1 : ℕ) : ℂ) * (Complex.I / 2)) =
        fun t : ℝ => (zPath t ^ n * (Complex.I / 2)) / ((n + 1 : ℕ) : ℂ) := by
      funext t; ring
    rw [hrew, intervalIntegral.integral_div, integral_zPath_pow_mul n 1]
    ring
  simp_rw [hpiece] at hmain
  have hsum1 : Summable fun n : ℕ => zPath 1 ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ 2 := by
    refine Summable.of_norm_bounded summable_inv_succ_sq fun n => ?_
    rw [norm_div, norm_pow, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right
      (pow_le_one₀ (norm_nonneg _) ((norm_zPath_le zero_le_one le_rfl).trans (by norm_num)))
      (by positivity)
  have hsum0 : Summable fun n : ℕ => zPath 0 ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ 2 := by
    refine Summable.of_norm_bounded summable_inv_succ_sq fun n => ?_
    rw [norm_div, norm_pow, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right
      (pow_le_one₀ (norm_nonneg _) ((norm_zPath_le le_rfl zero_le_one).trans (by norm_num)))
      (by positivity)
  have hdiff_eq : li2C (zPath 1) - li2C (zPath 0) = ∫ t in (0 : ℝ)..1, f t :=
    (hsum1.hasSum.sub hsum0.hasSum).unique hmain
  have hquot : ∀ t : ℝ, (Complex.I / 2) / zPath t =
      ((t / (1 + t ^ 2) : ℝ) : ℂ) + ((1 / (1 + t ^ 2) : ℝ) : ℂ) * Complex.I := by
    intro t
    have hzt_ne : zPath t ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp [zPath] at this
    have hden : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by
      have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
      exact_mod_cast hpos.ne'
    rw [div_eq_iff hzt_ne]
    dsimp only [zPath]
    push_cast
    apply mul_left_cancel₀ hden
    have hR : (1 + (t : ℂ) ^ 2) *
        (((t : ℂ) / (1 + (t : ℂ) ^ 2) + 1 / (1 + (t : ℂ) ^ 2) * Complex.I) *
          ((1 + (t : ℂ) * Complex.I) / 2)) =
        ((t : ℂ) + Complex.I) * ((1 + (t : ℂ) * Complex.I) / 2) := by
      field_simp [hden]
    rw [hR]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hre_eq : (li2C (zPath 1)).re - (li2C (zPath 0)).re = ∫ t in (0 : ℝ)..1, (f t).re := by
    have hden_cont : Continuous fun t : ℝ => 1 + t ^ 2 := continuous_const.add (continuous_pow 2)
    have hden_ne : ∀ t : ℝ, 1 + t ^ 2 ≠ 0 := fun t => by positivity
    have hL_cont : Continuous L := by
      dsimp only [L]
      refine Continuous.add ?_ ?_
      · refine Complex.continuous_ofReal.comp ?_
        refine Continuous.div_const (Continuous.neg ?_) 2
        exact Continuous.log (hden_cont.div_const 4) fun t => by positivity
      · exact (Complex.continuous_ofReal.comp Real.continuous_arctan).mul continuous_const
    have hdiv_cont : Continuous fun t : ℝ => (Complex.I / 2) / zPath t := by
      simp_rw [hquot]
      refine Continuous.add ?_ ?_
      · exact Complex.continuous_ofReal.comp (continuous_id.div hden_cont hden_ne)
      · exact (Complex.continuous_ofReal.comp
          (continuous_const.div hden_cont hden_ne)).mul continuous_const
    have hcont_f : Continuous f := hL_cont.mul hdiv_cont
    have hcomm :=
      Complex.reCLM.intervalIntegral_comp_comm (hcont_f.intervalIntegrable (μ := volume) 0 1)
    have hre := congrArg Complex.re hdiff_eq
    simpa only [Complex.sub_re, Complex.reCLM_apply] using hre.trans hcomm.symm
  have hfre : ∀ t : ℝ, (f t).re =
      (-Real.log ((1 + t ^ 2) / 4) / 2) * (t / (1 + t ^ 2)) - Real.arctan t / (1 + t ^ 2) := by
    intro t
    dsimp only [f, L]
    rw [hquot t, Complex.mul_re]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, add_zero, zero_add]
    ring
  simp_rw [hfre] at hre_eq
  let G : ℝ → ℝ := fun t => -(Real.log ((1 + t ^ 2) / 4)) ^ 2 / 8 - Real.arctan t ^ 2 / 2
  have hGderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt G
        ((-Real.log ((1 + t ^ 2) / 4) / 2) * (t / (1 + t ^ 2)) -
          Real.arctan t / (1 + t ^ 2)) t := by
    intro t _
    have hpos : (1 + t ^ 2) / 4 ≠ 0 := by positivity
    have hpos2 : 1 + t ^ 2 ≠ 0 := by positivity
    have harg : HasDerivAt (fun x : ℝ => (1 + x ^ 2) / 4) (t / 2) t := by
      have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
      refine (h1.div_const 4).congr_deriv ?_
      ring
    have hlog : HasDerivAt (fun x : ℝ => Real.log ((1 + x ^ 2) / 4))
        ((t / 2) / ((1 + t ^ 2) / 4)) t := harg.log hpos
    have hsq1 : HasDerivAt (fun x : ℝ => -(Real.log ((1 + x ^ 2) / 4)) ^ 2 / 8)
        (-(2 * Real.log ((1 + t ^ 2) / 4) * ((t / 2) / ((1 + t ^ 2) / 4))) / 8) t := by
      have := ((hlog.pow 2).neg).div_const 8
      refine this.congr_deriv ?_
      ring
    have hsq2 : HasDerivAt (fun x : ℝ => Real.arctan x ^ 2 / 2)
        (2 * Real.arctan t * (1 + t ^ 2)⁻¹ / 2) t := by
      have := ((Real.hasDerivAt_arctan t).pow 2).div_const 2
      refine this.congr_deriv ?_
      ring
    refine (hsq1.sub hsq2).congr_deriv ?_
    field_simp [hpos, hpos2]
    ring
  have hcont_re : Continuous fun t : ℝ =>
      (-Real.log ((1 + t ^ 2) / 4) / 2) * (t / (1 + t ^ 2)) - Real.arctan t / (1 + t ^ 2) := by
    have hden_cont : Continuous fun t : ℝ => 1 + t ^ 2 := continuous_const.add (continuous_pow 2)
    have hden_ne : ∀ t : ℝ, 1 + t ^ 2 ≠ 0 := fun t => by positivity
    refine Continuous.sub ?_ (Real.continuous_arctan.div hden_cont hden_ne)
    refine Continuous.mul ?_ (continuous_id.div hden_cont hden_ne)
    refine Continuous.div_const (Continuous.neg ?_) 2
    exact Continuous.log (hden_cont.div_const 4) fun t => by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGderiv
    (hcont_re.intervalIntegrable 0 1)] at hre_eq
  have hz1 : zPath 1 = (1 + Complex.I) / 2 := by simp [zPath]
  have hz0 : (li2C (zPath 0)).re = li2R (1 / 2) := by
    have h0 : zPath 0 = ((1 / 2 : ℝ) : ℂ) := by simp [zPath]
    rw [h0]
    unfold li2C li2R
    have hcast : (fun n : ℕ => ((1 / 2 : ℝ) : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ 2) =
        fun n : ℕ => (((1 / 2 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) := by
      funext n; push_cast; rfl
    rw [hcast, ← Complex.ofReal_tsum, Complex.ofReal_re]
  rw [hz1, hz0, li2R_half] at hre_eq
  dsimp only [G] at hre_eq
  have hlog12 : Real.log ((1 + (1 : ℝ) ^ 2) / 4) = -Real.log 2 := by
    rw [show (1 + (1 : ℝ) ^ 2) / 4 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hlog14 : Real.log ((1 + (0 : ℝ) ^ 2) / 4) = -(2 * Real.log 2) := by
    rw [show (1 + (0 : ℝ) ^ 2) / 4 = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    push_cast; ring
  rw [hlog12, hlog14, Real.arctan_one, Real.arctan_zero] at hre_eq
  linarith

private lemma hasSum_group_blocks {m : ℕ} (hm : 1 ≤ m) {f : ℕ → ℝ} {S : ℝ}
    (hf : HasSum f S) (hblock_summ : Summable fun k : ℕ => ∑ r ∈ Finset.range m, f (m * k + r)) :
    HasSum (fun k : ℕ => ∑ r ∈ Finset.range m, f (m * k + r)) S := by
  rw [hblock_summ.hasSum_iff_tendsto_nat]
  have hpart : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, ∑ r ∈ Finset.range m, f (m * k + r) =
        ∑ n ∈ Finset.range (m * N), f n := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add]
  simp_rw [hpart]
  have hmul_top : Tendsto (fun N : ℕ => m * N) atTop atTop :=
    Filter.tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_left N (by omega)) tendsto_id
  exact hf.tendsto_sum_nat.comp hmul_top

private lemma zeta_pow_eight : (((1 : ℂ) + Complex.I) / 2) ^ 8 = ((16 : ℝ)⁻¹ : ℂ) := by
  have h2 : (((1 : ℂ) + Complex.I) / 2) ^ 2 = Complex.I / 2 := by
    ring_nf; simp only [Complex.I_sq]; ring
  have h4 : (((1 : ℂ) + Complex.I) / 2) ^ 4 = -(1 / 4 : ℂ) := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, h2]
    ring_nf; simp only [Complex.I_sq]; ring
  rw [show (8 : ℕ) = 4 * 2 by norm_num, pow_mul, h4]
  norm_num

private lemma zeta_pow_re_small :
    ((((1 : ℂ) + Complex.I) / 2) ^ 1).re = 1 / 2 ∧
    ((((1 : ℂ) + Complex.I) / 2) ^ 2).re = 0 ∧
    ((((1 : ℂ) + Complex.I) / 2) ^ 3).re = -(1 / 4) ∧
    ((((1 : ℂ) + Complex.I) / 2) ^ 4).re = -(1 / 4) ∧
    ((((1 : ℂ) + Complex.I) / 2) ^ 5).re = -(1 / 8) ∧
    ((((1 : ℂ) + Complex.I) / 2) ^ 6).re = 0 ∧
    ((((1 : ℂ) + Complex.I) / 2) ^ 7).re = 1 / 16 ∧
    ((((1 : ℂ) + Complex.I) / 2) ^ 8).re = 1 / 16 := by
  have h2 : (((1 : ℂ) + Complex.I) / 2) ^ 2 = Complex.I / 2 := by
    ring_nf; simp only [Complex.I_sq]; ring
  have h3 : (((1 : ℂ) + Complex.I) / 2) ^ 3 = (-1 + Complex.I) / 4 := by
    rw [pow_succ, h2]; ring_nf; simp only [Complex.I_sq]; ring
  have h4 : (((1 : ℂ) + Complex.I) / 2) ^ 4 = -(1 / 4 : ℂ) := by
    rw [pow_succ, h3]; ring_nf; simp only [Complex.I_sq]; ring
  have h5 : (((1 : ℂ) + Complex.I) / 2) ^ 5 = (-1 - Complex.I) / 8 := by
    rw [pow_succ, h4]; ring
  have h6 : (((1 : ℂ) + Complex.I) / 2) ^ 6 = -(Complex.I / 8) := by
    rw [pow_succ, h5]; ring_nf; simp only [Complex.I_sq]; ring
  have h7 : (((1 : ℂ) + Complex.I) / 2) ^ 7 = (1 - Complex.I) / 16 := by
    rw [pow_succ, h6]; ring_nf; simp only [Complex.I_sq]; ring
  have h8 : (((1 : ℂ) + Complex.I) / 2) ^ 8 = (1 / 16 : ℂ) := by
    rw [pow_succ, h7]; ring_nf; simp only [Complex.I_sq]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · rw [h2]; simp
  · rw [h3]; simp; norm_num
  · rw [h4]; simp
  · rw [h5]; simp; norm_num
  · rw [h6]; simp
  · rw [h7]; simp
  · rw [h8]; simp

theorem hasSum_bbp_pi_sq :
    HasSum (fun k : ℕ => (16 : ℝ) ^ (-(k : ℤ)) * piSqBbpTerm k) (Real.pi ^ 2) := by
  set ζ : ℂ := ((1 : ℂ) + Complex.I) / 2
  have hζ_eq : ζ = zPath 1 := by simp [ζ, zPath]
  have hζ_norm : ‖ζ‖ ≤ 4 / 5 := hζ_eq ▸ norm_zPath_le zero_le_one le_rfl
  have hsumC : Summable fun n : ℕ => ζ ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ 2 := by
    refine Summable.of_norm_bounded summable_inv_succ_sq fun n => ?_
    rw [norm_div, norm_pow, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) (hζ_norm.trans (by norm_num)))
      (by positivity)
  have hre_hasSum : HasSum (fun n : ℕ => (ζ ^ (n + 1)).re / ((n + 1 : ℕ) : ℝ) ^ 2) (li2C ζ).re := by
    have h := hsumC.hasSum.map Complex.reCLM Complex.continuous_re
    refine h.congr_fun fun n => ?_
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    symm
    have hcast : (((n + 1 : ℕ) : ℂ) ^ 2)⁻¹ = Complex.ofReal ((((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
      simp
    rw [div_eq_mul_inv, hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, div_eq_mul_inv]
  have hblock1_eq : ∀ k : ℕ,
      ∑ r ∈ Finset.range 8, 32 * ((ζ ^ (8 * k + r + 1)).re / ((8 * k + r + 1 : ℕ) : ℝ) ^ 2) =
        (16 : ℝ) ^ (-(k : ℤ)) *
          (16 / (8 * (k : ℝ) + 1) ^ 2 - 8 / (8 * (k : ℝ) + 3) ^ 2 - 8 / (8 * (k : ℝ) + 4) ^ 2 -
            4 / (8 * (k : ℝ) + 5) ^ 2 + 2 / (8 * (k : ℝ) + 7) ^ 2 + 2 / (8 * (k : ℝ) + 8) ^ 2) := by
    intro k
    have h16k : ((16 : ℝ)⁻¹ : ℂ) ^ k = (((16 : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ) := by
      rw [zpow_neg, zpow_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow]
    have hpow : ∀ j : ℕ, (ζ ^ (8 * k + j)).re = (16 : ℝ) ^ (-(k : ℤ)) * (ζ ^ j).re := fun j => by
      rw [pow_add, pow_mul, zeta_pow_eight, h16k, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    have h8 : ∀ r : ℕ, 8 * k + r + 1 = 8 * k + (r + 1) := fun r => by omega
    simp_rw [h8, hpow]
    rcases zeta_pow_re_small with ⟨h1, h2, h3, h4, h5, h6, h7, h8'⟩
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [h1, h2, h3, h4, h5, h6, h7, h8']
    push_cast
    ring
  have hgeom16 : Summable fun k : ℕ => (16 : ℝ) ^ (-(k : ℤ)) := by
    have h := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num)
    refine h.congr fun k => ?_
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  have hblock1_summ : Summable fun k : ℕ =>
      ∑ r ∈ Finset.range 8, 32 * ((ζ ^ (8 * k + r + 1)).re / ((8 * k + r + 1 : ℕ) : ℝ) ^ 2) := by
    simp_rw [hblock1_eq]
    refine Summable.of_norm_bounded (hgeom16.mul_right 46) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (16 : ℝ) ^ (-(k : ℤ)))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hbd : ∀ j : ℕ, 1 ≤ j → (1 : ℝ) / (8 * (k : ℝ) + (j : ℝ)) ^ 2 ≤ 1 := fun j hj => by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ 8 * (k : ℝ) + (j : ℝ) := by
        have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
    have b1 := hbd 1 le_rfl
    have b3 := hbd 3 (by norm_num)
    have b4 := hbd 4 (by norm_num)
    have b5 := hbd 5 (by norm_num)
    have b7 := hbd 7 (by norm_num)
    have b8 := hbd 8 (by norm_num)
    have nn1 : (0 : ℝ) ≤ 1 / (8 * (k : ℝ) + 1) ^ 2 := by positivity
    have nn3 : (0 : ℝ) ≤ 1 / (8 * (k : ℝ) + 3) ^ 2 := by positivity
    have nn4 : (0 : ℝ) ≤ 1 / (8 * (k : ℝ) + 4) ^ 2 := by positivity
    have nn5 : (0 : ℝ) ≤ 1 / (8 * (k : ℝ) + 5) ^ 2 := by positivity
    have nn7 : (0 : ℝ) ≤ 1 / (8 * (k : ℝ) + 7) ^ 2 := by positivity
    have nn8 : (0 : ℝ) ≤ 1 / (8 * (k : ℝ) + 8) ^ 2 := by positivity
    rw [abs_le]
    simp only [Nat.cast_one, Nat.cast_ofNat] at b1 b3 b4 b5 b7 b8
    constructor <;> linarith [
      show 16 / (8 * (k : ℝ) + 1) ^ 2 = 16 * (1 / (8 * (k : ℝ) + 1) ^ 2) by ring,
      show 8 / (8 * (k : ℝ) + 3) ^ 2 = 8 * (1 / (8 * (k : ℝ) + 3) ^ 2) by ring,
      show 8 / (8 * (k : ℝ) + 4) ^ 2 = 8 * (1 / (8 * (k : ℝ) + 4) ^ 2) by ring,
      show 4 / (8 * (k : ℝ) + 5) ^ 2 = 4 * (1 / (8 * (k : ℝ) + 5) ^ 2) by ring,
      show 2 / (8 * (k : ℝ) + 7) ^ 2 = 2 * (1 / (8 * (k : ℝ) + 7) ^ 2) by ring,
      show 2 / (8 * (k : ℝ) + 8) ^ 2 = 2 * (1 / (8 * (k : ℝ) + 8) ^ 2) by ring]
  have hS1 := hasSum_group_blocks (m := 8) (by norm_num) (hre_hasSum.mul_left 32) hblock1_summ
  simp_rw [hblock1_eq] at hS1
  have hhalf_hasSum : HasSum (fun n : ℕ => 8 * ((1 / 2 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2))
      (8 * li2R (1 / 2)) :=
    (summable_li2R (by norm_num)).hasSum.mul_left 8
  have hblock2_eq : ∀ k : ℕ,
      ∑ r ∈ Finset.range 4, 8 * ((1 / 2 : ℝ) ^ (4 * k + r + 1) / ((4 * k + r + 1 : ℕ) : ℝ) ^ 2) =
        (16 : ℝ) ^ (-(k : ℤ)) *
          (16 / (8 * (k : ℝ) + 2) ^ 2 + 8 / (8 * (k : ℝ) + 4) ^ 2 +
            4 / (8 * (k : ℝ) + 6) ^ 2 + 2 / (8 * (k : ℝ) + 8) ^ 2) := by
    intro k
    have hpow : ∀ j : ℕ,
        (1 / 2 : ℝ) ^ (4 * k + j) = (16 : ℝ) ^ (-(k : ℤ)) * (1 / 2 : ℝ) ^ j := fun j => by
      rw [pow_add, pow_mul, show (1 / 2 : ℝ) ^ 4 = (16 : ℝ)⁻¹ by norm_num, inv_pow, zpow_neg,
        zpow_natCast]
    have h4 : ∀ r : ℕ, 4 * k + r + 1 = 4 * k + (r + 1) := fun r => by omega
    have hscale : ∀ (j : ℕ), 1 ≤ j →
        (1 : ℝ) / (4 * (k : ℝ) + (j : ℝ)) ^ 2 =
          4 / (8 * (k : ℝ) + 2 * (j : ℝ)) ^ 2 := fun j hj => by
      have hne : 4 * (k : ℝ) + (j : ℝ) ≠ 0 := by
        have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have h2 : 8 * (k : ℝ) + 2 * (j : ℝ) = 2 * (4 * (k : ℝ) + (j : ℝ)) := by ring
      rw [h2, mul_pow]
      field_simp [hne]
      ring
    simp_rw [h4, hpow]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have s1 := hscale 1 le_rfl
    have s2 := hscale 2 (by norm_num)
    have s3 := hscale 3 (by norm_num)
    have s4 := hscale 4 (by norm_num)
    simp only [Nat.cast_one, Nat.cast_ofNat] at s1 s2 s3 s4
    push_cast
    have d1 : (1 : ℝ) / (4 * (k : ℝ) + 1) ^ 2 = 4 / (8 * (k : ℝ) + 2) ^ 2 := by simpa using s1
    have d2 : (1 : ℝ) / (4 * (k : ℝ) + 2) ^ 2 = 4 / (8 * (k : ℝ) + 4) ^ 2 := by
      simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using s2
    have d3 : (1 : ℝ) / (4 * (k : ℝ) + 3) ^ 2 = 4 / (8 * (k : ℝ) + 6) ^ 2 := by
      simpa only [show (2 : ℝ) * 3 = 6 by norm_num] using s3
    have d4 : (1 : ℝ) / (4 * (k : ℝ) + 4) ^ 2 = 4 / (8 * (k : ℝ) + 8) ^ 2 := by
      simpa only [show (2 : ℝ) * 4 = 8 by norm_num] using s4
    calc
      8 * ((16 : ℝ) ^ (-(k : ℤ)) * (1 / 2) ^ 1 / (4 * (k : ℝ) + 1) ^ 2) +
          8 * ((16 : ℝ) ^ (-(k : ℤ)) * (1 / 2) ^ 2 / (4 * (k : ℝ) + 2) ^ 2) +
          8 * ((16 : ℝ) ^ (-(k : ℤ)) * (1 / 2) ^ 3 / (4 * (k : ℝ) + 3) ^ 2) +
          8 * ((16 : ℝ) ^ (-(k : ℤ)) * (1 / 2) ^ 4 / (4 * (k : ℝ) + 4) ^ 2)
        = (16 : ℝ) ^ (-(k : ℤ)) *
            (4 * (1 / (4 * (k : ℝ) + 1) ^ 2) + 2 * (1 / (4 * (k : ℝ) + 2) ^ 2) +
              1 * (1 / (4 * (k : ℝ) + 3) ^ 2) + (1 / 2) * (1 / (4 * (k : ℝ) + 4) ^ 2)) := by ring
      _ = (16 : ℝ) ^ (-(k : ℤ)) *
            (4 * (4 / (8 * (k : ℝ) + 2) ^ 2) + 2 * (4 / (8 * (k : ℝ) + 4) ^ 2) +
              1 * (4 / (8 * (k : ℝ) + 6) ^ 2) + (1 / 2) * (4 / (8 * (k : ℝ) + 8) ^ 2)) := by
            rw [d1, d2, d3, d4]
      _ = (16 : ℝ) ^ (-(k : ℤ)) *
            (16 / (8 * (k : ℝ) + 2) ^ 2 + 8 / (8 * (k : ℝ) + 4) ^ 2 +
              4 / (8 * (k : ℝ) + 6) ^ 2 + 2 / (8 * (k : ℝ) + 8) ^ 2) := by ring
  have hblock2_summ : Summable fun k : ℕ =>
      ∑ r ∈ Finset.range 4,
        8 * ((1 / 2 : ℝ) ^ (4 * k + r + 1) / ((4 * k + r + 1 : ℕ) : ℝ) ^ 2) := by
    simp_rw [hblock2_eq]
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) (hgeom16.mul_right 30)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hbd : ∀ j : ℕ, 1 ≤ j → (1 : ℝ) / (8 * (k : ℝ) + (j : ℝ)) ^ 2 ≤ 1 := fun j hj => by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ 8 * (k : ℝ) + (j : ℝ) := by
        have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
    have b2 := hbd 2 (by norm_num)
    have b4 := hbd 4 (by norm_num)
    have b6 := hbd 6 (by norm_num)
    have b8 := hbd 8 (by norm_num)
    simp only [Nat.cast_ofNat] at b2 b4 b6 b8
    linarith [show 16 / (8 * (k : ℝ) + 2) ^ 2 = 16 * (1 / (8 * (k : ℝ) + 2) ^ 2) by ring,
      show 8 / (8 * (k : ℝ) + 4) ^ 2 = 8 * (1 / (8 * (k : ℝ) + 4) ^ 2) by ring,
      show 4 / (8 * (k : ℝ) + 6) ^ 2 = 4 * (1 / (8 * (k : ℝ) + 6) ^ 2) by ring,
      show 2 / (8 * (k : ℝ) + 8) ^ 2 = 2 * (1 / (8 * (k : ℝ) + 8) ^ 2) by ring]
  have hS2 := hasSum_group_blocks (m := 4) (by norm_num) hhalf_hasSum hblock2_summ
  simp_rw [hblock2_eq] at hS2
  have hsub := hS1.sub hS2
  have hval : 32 * (li2C ζ).re - 8 * li2R (1 / 2) = Real.pi ^ 2 := by
    rw [re_li2C_half_add_half_I, li2R_half]
    ring
  rw [hval] at hsub
  refine hsub.congr_fun fun k => ?_
  unfold piSqBbpTerm
  ring

theorem bbp_pi_sq_identity :
    Real.pi ^ 2 =
      ∑' k : ℕ, (16 : ℝ) ^ (-(k : ℤ)) *
        (16 / (8 * (k : ℝ) + 1) ^ 2 - 16 / (8 * (k : ℝ) + 2) ^ 2 -
          8 / (8 * (k : ℝ) + 3) ^ 2 - 16 / (8 * (k : ℝ) + 4) ^ 2 -
          4 / (8 * (k : ℝ) + 5) ^ 2 - 4 / (8 * (k : ℝ) + 6) ^ 2 +
          2 / (8 * (k : ℝ) + 7) ^ 2) :=
  hasSum_bbp_pi_sq.tsum_eq.symm

private lemma fract_sixteen_mul_fract_add_piSq (x y : ℝ) :
    Int.fract (16 * Int.fract x + y) = Int.fract (16 * x + y) := by
  rw [show 16 * Int.fract x + y = (16 * x + y) - (((16 * ⌊x⌋ : ℤ) : ℝ)) by
    rw [Int.fract]; push_cast; ring]
  exact Int.fract_sub_intCast _ _

theorem piSqOrbit_eq_fract_partialSum : ∀ n : ℕ,
    piSqOrbit n =
      Int.fract (∑ k ∈ Finset.range n, (16 : ℝ) ^ (n - 1 - k) * piSqBbpTerm k)
  | 0 => by simp [piSqOrbit]
  | n + 1 => by
    rw [piSqOrbit, piSqOrbit_eq_fract_partialSum n, fract_sixteen_mul_fract_add_piSq]
    congr 1
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hexp : n - k = (n - 1 - k) + 1 := by omega
    rw [hexp, pow_succ', mul_assoc]

private lemma abs_piSqBbpTerm_le {k : ℕ} (hk : 1 ≤ k) :
    |piSqBbpTerm k| ≤ 33 / (8 * ((k + 1 : ℕ) : ℝ) ^ 2) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h4 : ∀ j : ℕ, 1 ≤ j → 4 * ((k + 1 : ℕ) : ℝ) ≤ 8 * (k : ℝ) + (j : ℝ) := fun j hj => by
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    push_cast; linarith
  have hinv : ∀ j : ℕ, 1 ≤ j →
      (1 : ℝ) / (8 * (k : ℝ) + (j : ℝ)) ^ 2 ≤ 1 / (16 * ((k + 1 : ℕ) : ℝ) ^ 2) := fun j hj => by
    have h4j := h4 j hj
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hsq : (4 * ((k + 1 : ℕ) : ℝ)) ^ 2 ≤ (8 * (k : ℝ) + (j : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h4j 2
    linarith [show (4 * ((k + 1 : ℕ) : ℝ)) ^ 2 = 16 * ((k + 1 : ℕ) : ℝ) ^ 2 by ring]
  have b1 := hinv 1 le_rfl
  have b2 := hinv 2 (by norm_num)
  have b3 := hinv 3 (by norm_num)
  have b4 := hinv 4 (by norm_num)
  have b5 := hinv 5 (by norm_num)
  have b6 := hinv 6 (by norm_num)
  have b7 := hinv 7 (by norm_num)
  simp only [Nat.cast_one, Nat.cast_ofNat] at b1 b2 b3 b4 b5 b6 b7
  have nn1 : (0 : ℝ) ≤ 1 / (8 * (k : ℝ) + 1) ^ 2 := by positivity
  have nn2 : (0 : ℝ) ≤ 1 / (8 * (k : ℝ) + 2) ^ 2 := by positivity
  have nn3 : (0 : ℝ) ≤ 1 / (8 * (k : ℝ) + 3) ^ 2 := by positivity
  have nn4 : (0 : ℝ) ≤ 1 / (8 * (k : ℝ) + 4) ^ 2 := by positivity
  have nn5 : (0 : ℝ) ≤ 1 / (8 * (k : ℝ) + 5) ^ 2 := by positivity
  have nn6 : (0 : ℝ) ≤ 1 / (8 * (k : ℝ) + 6) ^ 2 := by positivity
  have nn7 : (0 : ℝ) ≤ 1 / (8 * (k : ℝ) + 7) ^ 2 := by positivity
  unfold piSqBbpTerm
  rw [abs_le]
  have heq : 66 * (1 / (16 * ((k + 1 : ℕ) : ℝ) ^ 2)) = 33 / (8 * ((k + 1 : ℕ) : ℝ) ^ 2) := by ring
  constructor <;> linarith [
    show 16 / (8 * (k : ℝ) + 1) ^ 2 = 16 * (1 / (8 * (k : ℝ) + 1) ^ 2) by ring,
    show 16 / (8 * (k : ℝ) + 2) ^ 2 = 16 * (1 / (8 * (k : ℝ) + 2) ^ 2) by ring,
    show 8 / (8 * (k : ℝ) + 3) ^ 2 = 8 * (1 / (8 * (k : ℝ) + 3) ^ 2) by ring,
    show 16 / (8 * (k : ℝ) + 4) ^ 2 = 16 * (1 / (8 * (k : ℝ) + 4) ^ 2) by ring,
    show 4 / (8 * (k : ℝ) + 5) ^ 2 = 4 * (1 / (8 * (k : ℝ) + 5) ^ 2) by ring,
    show 4 / (8 * (k : ℝ) + 6) ^ 2 = 4 * (1 / (8 * (k : ℝ) + 6) ^ 2) by ring,
    show 2 / (8 * (k : ℝ) + 7) ^ 2 = 2 * (1 / (8 * (k : ℝ) + 7) ^ 2) by ring]

private lemma summable_norm_piSqTail {n : ℕ} (hn : 1 ≤ n) :
    Summable fun m : ℕ => ‖(16 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * piSqBbpTerm (n + m)‖ := by
  have hgeom : Summable fun m : ℕ => (33 / (8 * ((n + 1 : ℕ) : ℝ) ^ 2)) * (1 / 16 : ℝ) ^ (m + 1) :=
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num)).comp_injective
      Nat.succ_injective).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hgeom
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (16 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)))]
  have hpow : (16 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) = (1 / 16 : ℝ) ^ (m + 1) := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [hpow, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (abs_piSqBbpTerm_le (k := n + m) (by omega)).trans ?_
  refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
  have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + m + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n + 1 ≤ n + m + 1)
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
  linarith

theorem abs_piSqTail_le {n : ℕ} (hn : 1 ≤ n) :
    |piSqTail n| ≤ 11 / (40 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
  have hgeom_sum : HasSum (fun m : ℕ => (1 / 16 : ℝ) ^ (m + 1)) (1 / 15 : ℝ) := by
    have h0 :=
      (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num)).mul_left
        (1 / 16 : ℝ)
    convert h0 using 1
    · funext m; rw [pow_succ']
    · norm_num
  have hmaj := hgeom_sum.mul_left (33 / (8 * ((n + 1 : ℕ) : ℝ) ^ 2))
  have hnorm_le : |piSqTail n| ≤
      ∑' m : ℕ, ‖(16 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * piSqBbpTerm (n + m)‖ := by
    unfold piSqTail
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (summable_norm_piSqTail hn)
  refine hnorm_le.trans
    ((Summable.tsum_le_tsum (fun m => ?_) (summable_norm_piSqTail hn) hmaj.summable).trans ?_)
  · rw [Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (16 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)))]
    have hpow : (16 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) = (1 / 16 : ℝ) ^ (m + 1) := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [hpow, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (abs_piSqBbpTerm_le (k := n + m) (by omega)).trans ?_
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n + 1 ≤ n + m + 1)
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
    linarith
  · rw [hmaj.tsum_eq]
    refine le_of_eq ?_
    ring

theorem pow_sixteen_mul_pi_sq_eq (n : ℕ) :
    (16 : ℝ) ^ n * Real.pi ^ 2 =
      (∑ k ∈ Finset.range (n + 1), (16 : ℝ) ^ (n - k) * piSqBbpTerm k) + piSqTail (n + 1) := by
  have hsumm := hasSum_bbp_pi_sq.summable
  rw [hasSum_bbp_pi_sq.tsum_eq.symm, ← hsumm.sum_add_tsum_nat_add (n + 1), mul_add, Finset.mul_sum,
    ← tsum_mul_left]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [← mul_assoc]
    congr 1
    have hne : (16 : ℝ) ≠ 0 := by norm_num
    rw [← zpow_natCast (16 : ℝ) n, ← zpow_add₀ hne,
      show (n : ℤ) + -(k : ℤ) = ((n - k : ℕ) : ℤ) by omega, zpow_natCast]
  · unfold piSqTail
    refine tsum_congr fun m => ?_
    rw [← mul_assoc, show m + (n + 1) = n + 1 + m by omega]
    congr 1
    have hne : (16 : ℝ) ≠ 0 := by norm_num
    rw [← zpow_natCast (16 : ℝ) n, ← zpow_add₀ hne]
    congr 1
    omega

theorem distInt_piSqOrbit_sub_pow_pi_sq_le (n : ℕ) :
    Real.distInt (piSqOrbit (n + 1) - (16 : ℝ) ^ n * Real.pi ^ 2) ≤
      11 / (40 * ((n + 2 : ℕ) : ℝ) ^ 2) := by
  set P : ℝ := ∑ k ∈ Finset.range (n + 1), (16 : ℝ) ^ (n - k) * piSqBbpTerm k
  have horb : piSqOrbit (n + 1) = Int.fract P := by
    simpa only [Nat.add_sub_cancel, P] using piSqOrbit_eq_fract_partialSum (n + 1)
  have hpi2 := pow_sixteen_mul_pi_sq_eq n
  have hsub : piSqOrbit (n + 1) - (16 : ℝ) ^ n * Real.pi ^ 2 = -piSqTail (n + 1) - (⌊P⌋ : ℝ) := by
    rw [horb, Int.fract, hpi2]
    dsimp only [P]
    ring
  rw [hsub, Real.distInt_sub_intCast, Real.distInt_neg]
  calc
    Real.distInt (piSqTail (n + 1)) ≤ |piSqTail (n + 1)| := Real.distInt_le_abs _
    _ ≤ 11 / (40 * ((n + 2 : ℕ) : ℝ) ^ 2) := by
      simpa only [Nat.add_assoc] using abs_piSqTail_le (n := n + 1) (Nat.succ_pos n)

private lemma sum_Icc_inv_add_two_sq_le_one_piSq (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 ≤ 1 := by
  have hle : ∀ n ∈ Finset.Icc 1 N,
      (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 ≤
        1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) := fun n _ => by
    have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrew : 1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) =
        1 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) := by
      field_simp [h1.ne', h2.ne']
      push_cast; ring
    rw [hrew]
    exact one_div_le_one_div_of_le (mul_pos h1 h2) (by
      have : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + 2)
      nlinarith)
  have htele : ∀ M : ℕ,
      ∑ n ∈ Finset.Icc 1 M, (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) =
        1 / 2 - 1 / ((M + 2 : ℕ) : ℝ) := fun M => by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 M), ih]
      push_cast; ring
  calc
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2
      ≤ 1 / 2 - 1 / ((N + 2 : ℕ) : ℝ) := (Finset.sum_le_sum hle).trans_eq (htele N)
    _ ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / ((N + 2 : ℕ) : ℝ) by positivity]

theorem piSqOrbit_weyl_sum_diff_le (h : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ‖(N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * piSqOrbit (n + 1))) -
      (N : ℂ)⁻¹ *
        (∑ n ∈ Finset.Icc 1 N,
          CircleMethod.stdExp ((h : ℝ) * ((16 : ℝ) ^ n * Real.pi ^ 2)))‖ ≤
      11 * Real.pi * (h : ℝ) / (20 * (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum_le :
      ‖∑ n ∈ Finset.Icc 1 N,
        (CircleMethod.stdExp ((h : ℝ) * piSqOrbit (n + 1)) -
          CircleMethod.stdExp ((h : ℝ) * ((16 : ℝ) ^ n * Real.pi ^ 2)))‖ ≤
      11 * Real.pi * (h : ℝ) / 20 := by
    calc
      ‖∑ n ∈ Finset.Icc 1 N,
          (CircleMethod.stdExp ((h : ℝ) * piSqOrbit (n + 1)) -
            CircleMethod.stdExp ((h : ℝ) * ((16 : ℝ) ^ n * Real.pi ^ 2)))‖
        ≤ ∑ n ∈ Finset.Icc 1 N,
            ‖CircleMethod.stdExp ((h : ℝ) * piSqOrbit (n + 1)) -
              CircleMethod.stdExp ((h : ℝ) * ((16 : ℝ) ^ n * Real.pi ^ 2))‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N,
            (11 * Real.pi * (h : ℝ) / 20) * ((1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun n _ => ?_
          calc
            ‖CircleMethod.stdExp ((h : ℝ) * piSqOrbit (n + 1)) -
                CircleMethod.stdExp ((h : ℝ) * ((16 : ℝ) ^ n * Real.pi ^ 2))‖
              ≤ 2 * Real.pi * Real.distInt ((h : ℝ) * piSqOrbit (n + 1) -
                  (h : ℝ) * ((16 : ℝ) ^ n * Real.pi ^ 2)) :=
                CircleMethod.norm_stdExp_sub_stdExp_le_two_pi_mul_distInt _ _
            _ = 2 * Real.pi *
                  Real.distInt ((h : ℝ) * (piSqOrbit (n + 1) - (16 : ℝ) ^ n * Real.pi ^ 2)) := by
                ring_nf
            _ ≤ 2 * Real.pi *
                  ((h : ℝ) * Real.distInt (piSqOrbit (n + 1) - (16 : ℝ) ^ n * Real.pi ^ 2)) := by
                gcongr; exact distInt_nat_mul_le_mul h _
            _ ≤ 2 * Real.pi * ((h : ℝ) * (11 / (40 * ((n + 2 : ℕ) : ℝ) ^ 2))) := by
                gcongr; exact distInt_piSqOrbit_sub_pow_pi_sq_le n
            _ = (11 * Real.pi * (h : ℝ) / 20) * ((1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) := by ring
      _ = (11 * Real.pi * (h : ℝ) / 20) * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (11 * Real.pi * (h : ℝ) / 20) * 1 :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_add_two_sq_le_one_piSq N) (by positivity)
      _ = 11 * Real.pi * (h : ℝ) / 20 := mul_one _
  calc
    (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N,
        (CircleMethod.stdExp ((h : ℝ) * piSqOrbit (n + 1)) -
          CircleMethod.stdExp ((h : ℝ) * ((16 : ℝ) ^ n * Real.pi ^ 2)))‖
      ≤ (N : ℝ)⁻¹ * (11 * Real.pi * (h : ℝ) / 20) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hNpos.le)
    _ = 11 * Real.pi * (h : ℝ) / (20 * (N : ℝ)) := by ring

theorem piSqOrbit_equidistributed_iff_pow_pi_sq :
    Real.IsEquidistributedModOne piSqOrbit ↔
      Real.IsEquidistributedModOne (fun n : ℕ => (16 : ℝ) ^ n * Real.pi ^ 2) := by
  rw [← Real.isEquidistributedModOne_shift_iff 1,
    Real.isEquidistributedModOne_iff_tendsto_stdExp,
    Real.isEquidistributedModOne_iff_tendsto_stdExp]
  have hdiff : ∀ h : ℕ,
      Tendsto
        (fun N : ℕ =>
          (N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * piSqOrbit (n + 1))) -
          (N : ℂ)⁻¹ *
            (∑ n ∈ Finset.Icc 1 N,
              CircleMethod.stdExp ((h : ℝ) * ((16 : ℝ) ^ n * Real.pi ^ 2))))
        atTop (nhds 0) := fun h => by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hupper : Tendsto (fun N : ℕ => (11 * Real.pi * (h : ℝ) / 20) * (1 / (N : ℝ)))
        atTop (nhds 0) := by
      simpa only [mul_zero] using
        tendsto_one_div_atTop_nhds_zero_nat.const_mul (11 * Real.pi * (h : ℝ) / 20)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact (piSqOrbit_weyl_sum_diff_le h hN).trans_eq (by ring)
  constructor
  · intro horb h hh
    have hsub := (horb h hh).sub (hdiff h)
    simp only [sub_zero] at hsub
    refine hsub.congr fun N => ?_
    ring
  · intro hpi2 h hh
    have hadd := (hpi2 h hh).add (hdiff h)
    simp only [zero_add] at hadd
    refine hadd.congr fun N => ?_
    ring

theorem piSqOrbit_equidistributed_iff_borelNormal_16 :
    Real.IsEquidistributedModOne piSqOrbit ↔ IsBorelNormal 16 (Real.pi ^ 2) :=
  piSqOrbit_equidistributed_iff_pow_pi_sq.trans
    (isBorelNormal_iff_isEquidistributedModOne_pow (b := 16) (by norm_num) (Real.pi ^ 2)).symm

theorem piSqOrbit_equidistributed_implies_borelNormal_2
    (h : Real.IsEquidistributedModOne piSqOrbit) :
    IsBorelNormal 2 (Real.pi ^ 2) := by
  have h16 : IsBorelNormal (2 ^ 4) (Real.pi ^ 2) := by
    simpa only [show (2 : ℕ) ^ 4 = 16 by norm_num] using
      piSqOrbit_equidistributed_iff_borelNormal_16.mp h
  exact isBorelNormal_of_pow (b := 2) (m := 4) (by norm_num) (by norm_num) h16

noncomputable def polyShiftOrbit (P : Polynomial ℤ) (s : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j : ℝ) * s (n + j)

private def bExp (j : ℕ) : ℕ := j ^ 2 + 3 * j + 3

private lemma bExp_strictMono : StrictMono bExp := fun a b hab => by
  unfold bExp; nlinarith

private lemma bExp_ge_sq (j : ℕ) : j ^ 2 ≤ bExp j := by
  unfold bExp; nlinarith

private lemma bExp_ge_self (j : ℕ) : j ≤ bExp j := by
  unfold bExp; nlinarith

private lemma barrierAlpha_term_eq (j : ℕ) :
    HypothesisABarrier.barrierKick (j + 1) / (16 : ℝ) ^ j = 1 / (16 : ℝ) ^ bExp j := by
  unfold HypothesisABarrier.barrierKick bExp
  simp only [Nat.succ_ne_zero, ↓reduceIte, div_div, ← pow_add]
  congr 2
  ring

private lemma summable_barrierAlpha_terms :
    Summable fun j : ℕ => 1 / (16 : ℝ) ^ bExp j := by
  have hgeom : Summable fun j : ℕ => (1 / 16 : ℝ) ^ j :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 16 : ℝ) < 1)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_) hgeom
  rw [one_div_pow, one_div, one_div]
  exact inv_anti₀ (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 16) (bExp_ge_self j))

private lemma barrierAlpha_fract_lt_of_gap {k n : ℕ}
    (hgap : ∀ j : ℕ, bExp j ≤ n ∨ n + k < bExp j) :
    Int.fract ((16 : ℝ) ^ n * HypothesisABarrier.barrierAlpha) < 1 / (16 : ℝ) ^ k := by
  have halpha : HypothesisABarrier.barrierAlpha = ∑' j : ℕ, 1 / (16 : ℝ) ^ bExp j := by
    unfold HypothesisABarrier.barrierAlpha
    exact tsum_congr barrierAlpha_term_eq
  obtain ⟨J, hJ_iff⟩ : ∃ J : ℕ, ∀ j : ℕ, bExp j ≤ n ↔ j < J := by
    refine ⟨((Finset.range (n + 1)).filter fun j => bExp j ≤ n).card, ?_⟩
    set J₀ : ℕ := ((Finset.range (n + 1)).filter fun j => bExp j ≤ n).card
    have hset : ((Finset.range (n + 1)).filter fun j => bExp j ≤ n) = Finset.range J₀ := by
      have hdown : ∀ a b : ℕ, a < b → b ∈ (Finset.range (n + 1)).filter (fun j => bExp j ≤ n) →
          a ∈ (Finset.range (n + 1)).filter (fun j => bExp j ≤ n) := by
        intro a b hab hb
        rw [Finset.mem_filter, Finset.mem_range] at hb ⊢
        exact ⟨by omega, (bExp_strictMono hab).le.trans hb.2⟩
      by_contra hne
      have hsub : ¬ ((Finset.range (n + 1)).filter (fun j => bExp j ≤ n) ⊆ Finset.range J₀) := by
        intro hs
        exact hne (Finset.eq_of_subset_of_card_le hs (by simp [J₀]))
      rw [Finset.not_subset] at hsub
      rcases hsub with ⟨b, hb_mem, hb_not⟩
      rw [Finset.mem_range, not_lt] at hb_not
      have hrange_sub :
          Finset.range (b + 1) ⊆ (Finset.range (n + 1)).filter (fun j => bExp j ≤ n) := by
        intro a ha
        rw [Finset.mem_range] at ha
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp ha) with rfl | hlt
        · exact hb_mem
        · exact hdown a b hlt hb_mem
      have hcard := Finset.card_le_card hrange_sub
      rw [Finset.card_range] at hcard
      omega
    intro j
    constructor
    · intro hle
      have hj_lt : j < n + 1 := by have := bExp_ge_self j; omega
      have hmem : j ∈ (Finset.range (n + 1)).filter (fun j => bExp j ≤ n) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, hle⟩
      rw [hset, Finset.mem_range] at hmem
      exact hmem
    · intro hj
      rw [← Finset.mem_range, ← hset, Finset.mem_filter] at hj
      exact hj.2
  rw [halpha, ← summable_barrierAlpha_terms.sum_add_tsum_nat_add J, mul_add, Finset.mul_sum,
    ← tsum_mul_left]
  have hint_part :
      ∑ j ∈ Finset.range J, (16 : ℝ) ^ n * (1 / (16 : ℝ) ^ bExp j) =
        ((∑ j ∈ Finset.range J, (16 : ℤ) ^ (n - bExp j) : ℤ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    have hle : bExp j ≤ n := (hJ_iff j).mpr (Finset.mem_range.mp hj)
    have hpow : (16 : ℝ) ^ n = (16 : ℝ) ^ (n - bExp j) * (16 : ℝ) ^ bExp j := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow]
    have hne : (16 : ℝ) ^ bExp j ≠ 0 := by positivity
    field_simp [hne]
  rw [hint_part, add_comm, Int.fract_add_intCast]
  set T : ℝ := ∑' m : ℕ, (16 : ℝ) ^ n * (1 / (16 : ℝ) ^ bExp (m + J))
  have hT_nn : 0 ≤ T := tsum_nonneg fun _ => by positivity
  have hT_lt : T < 1 / (16 : ℝ) ^ k := by
    have hgeom_sum : HasSum (fun m : ℕ => (1 / 16 : ℝ) ^ (m + 1)) (1 / 15 : ℝ) := by
      have h0 :=
        (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num)).mul_left
          (1 / 16 : ℝ)
      convert h0 using 1
      · funext m; rw [pow_succ']
      · norm_num
    have hmaj := hgeom_sum.mul_left (1 / (16 : ℝ) ^ k)
    have hT_summ : Summable fun m : ℕ => (16 : ℝ) ^ n * (1 / (16 : ℝ) ^ bExp (m + J)) :=
      (summable_barrierAlpha_terms.comp_injective (add_left_injective J)).mul_left _
    have hpt : ∀ m : ℕ,
        (16 : ℝ) ^ n * (1 / (16 : ℝ) ^ bExp (m + J)) ≤
          (1 / (16 : ℝ) ^ k) * (1 / 16 : ℝ) ^ (m + 1) := fun m => by
      have hge_J : n + k + 1 ≤ bExp J := by
        have hnot : ¬ bExp J ≤ n := fun hle => lt_irrefl J ((hJ_iff J).mp hle)
        rcases hgap J with h1 | h2
        · exact (hnot h1).elim
        · omega
      have hmono_step : bExp J + m ≤ bExp (m + J) := by
        induction m with
        | zero => simp
        | succ m ih =>
          have hlt : bExp (m + J) < bExp (m + 1 + J) := bExp_strictMono (by omega)
          omega
      have hexp : n + k + (m + 1) ≤ bExp (m + J) := by omega
      rw [one_div_pow, one_div, one_div, one_div, ← mul_inv, ← pow_add]
      have h16n : (16 : ℝ) ^ n * ((16 : ℝ) ^ bExp (m + J))⁻¹ =
          ((16 : ℝ) ^ (bExp (m + J) - n))⁻¹ := by
        have hpow : (16 : ℝ) ^ bExp (m + J) = (16 : ℝ) ^ n * (16 : ℝ) ^ (bExp (m + J) - n) := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hpow]
        have h1 : (16 : ℝ) ^ n ≠ 0 := by positivity
        have h2 : (16 : ℝ) ^ (bExp (m + J) - n) ≠ 0 := by positivity
        field_simp [h1, h2]
      rw [h16n]
      exact inv_anti₀ (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 16) (by omega))
    have hle := hT_summ.tsum_le_tsum hpt hmaj.summable
    rw [hmaj.tsum_eq] at hle
    have hpos : (0 : ℝ) < 1 / (16 : ℝ) ^ k := by positivity
    linarith
  have hT_lt1 : T < 1 :=
    hT_lt.trans_le (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
  rwa [Int.fract_eq_self.mpr ⟨hT_nn, hT_lt1⟩]

theorem barrierAlpha_allZero_density_tendsto_one (k : ℕ) :
    Tendsto
      (fun N : ℕ =>
        (wordCount 16 HypothesisABarrier.barrierAlpha
          (fun _ : Fin k => (⟨0, by norm_num⟩ : Fin 16)) N : ℝ) / (N : ℝ))
      atTop (nhds 1) := by
  classical
  let w0 : Fin k → Fin 16 := fun _ => ⟨0, by norm_num⟩
  have hw0_val : wordVal 16 w0 = 0 := by
    simp [wordVal, w0]
  have hlo : Tendsto
      (fun N : ℕ => 1 - (((Nat.sqrt (N + k) + 1) * k : ℕ) : ℝ) / (N : ℝ))
      atTop (nhds 1) := by
    have h0 : Tendsto (fun N : ℕ => (((Nat.sqrt (N + k) + 1) * k : ℕ) : ℝ) / (N : ℝ))
        atTop (nhds 0) := by
      have hup : Tendsto (fun N : ℕ => (k : ℝ) * (2 / Real.sqrt (N : ℝ) + 1 / (N : ℝ)))
          atTop (nhds 0) := by
        have hsq : Tendsto (fun N : ℕ => (2 : ℝ) / Real.sqrt (N : ℝ)) atTop (nhds 0) := by
          have hsqrt_top : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
            Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
          have h0 := (tendsto_inv_atTop_zero.comp hsqrt_top).const_mul (2 : ℝ)
          rw [mul_zero] at h0
          exact h0.congr fun N => by simp [div_eq_mul_inv]
        simpa only [add_zero, mul_zero] using
          (hsq.add tendsto_one_div_atTop_nhds_zero_nat).const_mul (k : ℝ)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
        (Filter.Eventually.of_forall fun _ => by positivity) ?_
      filter_upwards [Filter.eventually_ge_atTop (max k 1)] with N hN
      have hN_ge1 : 1 ≤ N := (le_max_right k 1).trans hN
      have hN_gek : k ≤ N := (le_max_left k 1).trans hN
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
      have hnsq_le : (Nat.sqrt (N + k) : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
        have h1 : (Nat.sqrt (N + k) : ℝ) ^ 2 ≤ ((N + k : ℕ) : ℝ) := by
          rw [sq]; exact_mod_cast Nat.sqrt_le (N + k)
        have h2 : ((N + k : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by
          push_cast; linarith [show (k : ℝ) ≤ (N : ℝ) by exact_mod_cast hN_gek]
        have h3 : (Nat.sqrt (N + k) : ℝ) ^ 2 ≤ (2 * Real.sqrt (N : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hNpos.le]; norm_num; linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt (N + k))]
      have hdiv_sq : 2 * Real.sqrt (N : ℝ) / (N : ℝ) = 2 / Real.sqrt (N : ℝ) := by
        have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
        field_simp [hNpos.ne', hsqN_pos.ne']
        nlinarith
      push_cast
      rw [mul_div_right_comm, mul_comm _ (k : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
      rw [add_div, ← hdiv_sq]
      exact add_le_add (div_le_div_of_nonneg_right hnsq_le hNpos.le) le_rfl
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_
    (Filter.Eventually.of_forall (wordCount_div_le_one 16 HypothesisABarrier.barrierAlpha w0))
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let Bad : Finset ℕ :=
    (Finset.range N).filter fun n => ¬ wordMatches 16 HypothesisABarrier.barrierAlpha w0 n
  have hsum_card : wordCount 16 HypothesisABarrier.barrierAlpha w0 N + Bad.card = N := by
    unfold wordCount Bad
    simpa only [Finset.card_range] using
      Finset.card_filter_add_card_filter_not (s := Finset.range N)
        (p := fun n => wordMatches 16 HypothesisABarrier.barrierAlpha w0 n)
  have hBad_sub : Bad ⊆
      (Finset.range (Nat.sqrt (N + k) + 1)).biUnion fun j => Finset.Ico (bExp j - k) (bExp j) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    have hnot_gap : ¬ ∀ j : ℕ, bExp j ≤ n ∨ n + k < bExp j := fun hgap => by
      apply hn.2
      rw [wordMatches_iff_fract_mem_Ico (by norm_num) HypothesisABarrier.barrierAlpha w0 n, hw0_val]
      simp only [Nat.cast_zero, zero_div, zero_add]
      exact ⟨Int.fract_nonneg _, barrierAlpha_fract_lt_of_gap hgap⟩
    push Not at hnot_gap
    rcases hnot_gap with ⟨j, hj_gt, hj_le⟩
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_range.mpr ?_, Finset.mem_Ico.mpr ⟨by omega, hj_gt⟩⟩
    have hj2 : j * j ≤ N + k := by
      have := bExp_ge_sq j
      have : j * j = j ^ 2 := (sq j).symm
      omega
    exact Nat.lt_succ_iff.mpr (Nat.le_sqrt.mpr hj2)
  have hBad_le : Bad.card ≤ (Nat.sqrt (N + k) + 1) * k := by
    calc
      Bad.card ≤ ((Finset.range (Nat.sqrt (N + k) + 1)).biUnion fun j =>
          Finset.Ico (bExp j - k) (bExp j)).card := Finset.card_le_card hBad_sub
      _ ≤ ∑ j ∈ Finset.range (Nat.sqrt (N + k) + 1), (Finset.Ico (bExp j - k) (bExp j)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ Finset.range (Nat.sqrt (N + k) + 1), k :=
        Finset.sum_le_sum fun j _ => by rw [Nat.card_Ico]; omega
      _ = (Nat.sqrt (N + k) + 1) * k := by simp
  have hN_eq :
      (wordCount 16 HypothesisABarrier.barrierAlpha w0 N : ℝ) + (Bad.card : ℝ) = (N : ℝ) := by
    exact_mod_cast hsum_card
  have hBadR : (Bad.card : ℝ) ≤ (((Nat.sqrt (N + k) + 1) * k : ℕ) : ℝ) := by exact_mod_cast hBad_le
  rw [sub_le_iff_le_add, ← add_div, one_le_div hNpos]
  linarith

theorem barrierAlpha_cylinderDensity_blowup (M : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ w : Fin k → Fin 16,
      M / (16 : ℝ) ^ k ≤
        Filter.limsup
          (fun N : ℕ => (wordCount 16 HypothesisABarrier.barrierAlpha w N : ℝ) / (N : ℝ))
          Filter.atTop := by
  have hpow_top : Tendsto (fun k : ℕ => (16 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨k₀, hk₀⟩ := (Filter.tendsto_atTop.mp hpow_top (max M 1)).exists
  set k : ℕ := max k₀ 1
  have hk1 : 1 ≤ k := le_max_right k₀ 1
  let w0 : Fin k → Fin 16 := fun _ => ⟨0, by norm_num⟩
  refine ⟨k, hk1, w0, ?_⟩
  have hlim := barrierAlpha_allZero_density_tendsto_one k
  have h1_le_limsup : (1 : ℝ) ≤
      Filter.limsup (fun N : ℕ => (wordCount 16 HypothesisABarrier.barrierAlpha w0 N : ℝ) / (N : ℝ))
        Filter.atTop := by
    rw [Filter.le_limsup_iff (isCoboundedUnder_wordCount_div 16 HypothesisABarrier.barrierAlpha w0)
      (isBoundedUnder_wordCount_div 16 HypothesisABarrier.barrierAlpha w0)]
    intro y hy
    exact ((tendsto_order.mp hlim).1 y hy).frequently
  have hM_le : M / (16 : ℝ) ^ k ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hmon : (16 : ℝ) ^ k₀ ≤ (16 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (le_max_left k₀ 1)
    exact (le_max_left M 1).trans (hk₀.trans hmon)
  exact hM_le.trans h1_le_limsup

theorem barrierAlpha_not_isBorelNormal_16 :
    ¬ IsBorelNormal 16 HypothesisABarrier.barrierAlpha := by
  intro hnorm
  let w0 : Fin 1 → Fin 16 := fun _ => ⟨0, by norm_num⟩
  have h1 := barrierAlpha_allZero_density_tendsto_one 1
  have h2 := hnorm.2 1 le_rfl w0
  have heq := tendsto_nhds_unique h1 h2
  norm_num at heq

theorem barrierAlpha_fails_hotSpot (C : ℝ) (hC : 0 < C) :
    ¬ HasBoundedCylinderDensity 16 HypothesisABarrier.barrierAlpha C := fun hbd =>
  barrierAlpha_not_isBorelNormal_16
    ((isBorelNormal_iff_exists_boundedCylinderDensity 16 (by norm_num)
      HypothesisABarrier.barrierAlpha).mpr ⟨C, hC, hbd⟩)

private lemma baileyCrandallR_eq_hypothesisABarrier (n : ℕ) :
    baileyCrandallR n = HypothesisABarrier.baileyCrandallR n := rfl

theorem decay_and_irrationality_insufficient_for_hotSpot :
    ∃ (α : ℝ) (ρ y : ℕ → ℝ),
      Irrational α ∧
      y 0 = 0 ∧
      (∀ n, y (n + 1) = Int.fract (16 * y n + ρ (n + 1))) ∧
      (∀ n, 1 ≤ n → 0 < ρ n ∧ ρ n < baileyCrandallR n) ∧
      (∀ n, Real.distInt (y (n + 1) - (16 : ℝ) ^ n * α) <
        1 / (64 * ((n + 1 : ℕ) : ℝ) ^ 2)) ∧
      (∀ C : ℝ, 0 < C → ¬ HasBoundedCylinderDensity 16 α C) ∧
      (∀ M : ℝ, ∃ k : ℕ, 1 ≤ k ∧ ∃ w : Fin k → Fin 16,
        M / (16 : ℝ) ^ k ≤
          Filter.limsup (fun N : ℕ => (wordCount 16 α w N : ℝ) / (N : ℝ)) Filter.atTop) :=
  ⟨HypothesisABarrier.barrierAlpha, HypothesisABarrier.barrierKick, HypothesisABarrier.barrierOrbit,
    HypothesisABarrier.irrational_barrierAlpha,
    rfl,
    fun _ => rfl,
    fun n hn => by
      simpa only [baileyCrandallR_eq_hypothesisABarrier] using
        HypothesisABarrier.barrierKick_pos_and_lt_baileyCrandallR hn,
    HypothesisABarrier.distInt_barrierOrbit_sub_pow_barrierAlpha_lt,
    barrierAlpha_fails_hotSpot,
    barrierAlpha_cylinderDensity_blowup⟩

private lemma distInt_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Real.distInt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.distInt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have htri := Real.distInt_sub_le (f a + ∑ i ∈ s, f i) (∑ i ∈ s, f i) 0
    simp only [sub_zero, add_sub_cancel_right] at htri
    exact htri.trans (add_le_add le_rfl ih)

private lemma distInt_int_mul_le (m : ℤ) (x : ℝ) :
    Real.distInt ((m : ℝ) * x) ≤ (m.natAbs : ℝ) * Real.distInt x := by
  obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq x
  calc
    Real.distInt ((m : ℝ) * x)
      ≤ |(m : ℝ) * x - ((m * k : ℤ) : ℝ)| := Real.distInt_le_abs_sub_int _ _
    _ = |(m : ℝ) * (x - k)| := by push_cast; ring_nf
    _ = |(m : ℝ)| * |x - k| := abs_mul _ _
    _ = (m.natAbs : ℝ) * Real.distInt x := by
      rw [hk, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

theorem baileyCrandallOrbit_polyShift_ratPerturb_not_tendsto_finite_set
    (P Q : Polynomial ℤ) (hP : P.eval 16 ≠ 0) {q : ℕ} (hq : 1 ≤ q)
    (F : Finset ℝ) (hF : F.Nonempty) :
    ¬ Tendsto
        (fun n : ℕ =>
          F.inf' hF fun c =>
            Real.distInt
              (polyShiftOrbit P baileyCrandallOrbit n +
                ((Q.eval ((16 : ℤ) ^ n) : ℤ) : ℝ) / (q : ℝ) - c))
        atTop (nhds 0) := by
  classical
  intro htend
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let qF : Finset ℝ := F.image fun c => (q : ℝ) * c
  have hqF : qF.Nonempty := hF.image _
  have hscaled : Tendsto
      (fun n : ℕ => qF.inf' hqF fun d =>
        Real.distInt ((q : ℝ) * polyShiftOrbit P baileyCrandallOrbit (n + 1) - d))
      atTop (nhds 0) := by
    have hshift := htend.comp (tendsto_add_atTop_nat 1)
    have hmul : Tendsto
        (fun n : ℕ => (q : ℝ) * F.inf' hF fun c =>
          Real.distInt
            (polyShiftOrbit P baileyCrandallOrbit (n + 1) +
              ((Q.eval ((16 : ℤ) ^ (n + 1)) : ℤ) : ℝ) / (q : ℝ) - c))
        atTop (nhds 0) := by
      simpa only [Function.comp_apply, mul_zero] using hshift.const_mul (q : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
      (fun _ => Finset.le_inf' hqF _ fun _ _ => Real.distInt_nonneg _) fun n => ?_
    obtain ⟨c, hcF, hceq⟩ := Finset.exists_mem_eq_inf' hF fun c =>
      Real.distInt
        (polyShiftOrbit P baileyCrandallOrbit (n + 1) +
          ((Q.eval ((16 : ℤ) ^ (n + 1)) : ℤ) : ℝ) / (q : ℝ) - c)
    rw [hceq]
    have hmem : (q : ℝ) * c ∈ qF := Finset.mem_image_of_mem _ hcF
    refine (Finset.inf'_le (fun d =>
      Real.distInt ((q : ℝ) * polyShiftOrbit P baileyCrandallOrbit (n + 1) - d)) hmem).trans ?_
    have hrew : (q : ℝ) * polyShiftOrbit P baileyCrandallOrbit (n + 1) - (q : ℝ) * c =
        (q : ℝ) * (polyShiftOrbit P baileyCrandallOrbit (n + 1) +
          ((Q.eval ((16 : ℤ) ^ (n + 1)) : ℤ) : ℝ) / (q : ℝ) - c) -
        ((Q.eval ((16 : ℤ) ^ (n + 1)) : ℤ) : ℝ) := by
      field_simp [hq0]
      ring
    rw [hrew, Real.distInt_sub_intCast]
    exact distInt_nat_mul_le_mul q _
  set K : ℤ := (q : ℤ) * P.eval 16
  have hK_ne : K ≠ 0 := mul_ne_zero (by exact_mod_cast (show q ≠ 0 by omega)) hP
  have hK_irr : Irrational ((K : ℝ) * Real.pi) := irrational_pi.intCast_mul hK_ne
  have hP16_eq : ((P.eval 16 : ℤ) : ℝ) =
      ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j : ℝ) * (16 : ℝ) ^ j := by
    rw [Polynomial.eval_eq_sum_range]
    push_cast
    rfl
  have hclose : Tendsto
      (fun n : ℕ =>
        Real.distInt
          ((q : ℝ) * polyShiftOrbit P baileyCrandallOrbit (n + 1) -
            (16 : ℝ) ^ n * ((K : ℝ) * Real.pi)))
      atTop (nhds 0) := by
    set Csum : ℝ := (q : ℝ) * ∑ j ∈ Finset.range (P.natDegree + 1), ((P.coeff j).natAbs : ℝ)
    have hup : Tendsto (fun n : ℕ => (Csum * (8 / 15)) * (1 / ((n + 2 : ℕ) : ℝ) ^ 2))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℕ) : ℝ)) atTop (nhds 0) :=
        tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)
      have h2 : Tendsto
          (fun n : ℕ =>
            (Csum * (8 / 15)) * ((1 / ((n + 2 : ℕ) : ℝ)) * (1 / ((n + 2 : ℕ) : ℝ))))
          atTop (nhds 0) := by
        simpa only [mul_zero] using (h1.mul h1).const_mul (Csum * (8 / 15))
      refine h2.congr fun n => ?_
      ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun _ => Real.distInt_nonneg _) fun n => ?_
    have hsub_eq :
        (q : ℝ) * polyShiftOrbit P baileyCrandallOrbit (n + 1) -
          (16 : ℝ) ^ n * ((K : ℝ) * Real.pi) =
        (q : ℝ) * ∑ j ∈ Finset.range (P.natDegree + 1),
          (P.coeff j : ℝ) * (baileyCrandallOrbit (n + j + 1) - (16 : ℝ) ^ (n + j) * Real.pi) := by
      unfold polyShiftOrbit
      have hKcast : (K : ℝ) = (q : ℝ) * ((P.eval 16 : ℤ) : ℝ) := by
        dsimp only [K]; push_cast; rfl
      rw [hKcast, hP16_eq, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hidx : n + 1 + j = n + j + 1 := by omega
      rw [hidx, pow_add]
      ring
    rw [hsub_eq]
    calc
      Real.distInt ((q : ℝ) * ∑ j ∈ Finset.range (P.natDegree + 1),
          (P.coeff j : ℝ) * (baileyCrandallOrbit (n + j + 1) - (16 : ℝ) ^ (n + j) * Real.pi))
        ≤ (q : ℝ) * Real.distInt (∑ j ∈ Finset.range (P.natDegree + 1),
            (P.coeff j : ℝ) * (baileyCrandallOrbit (n + j + 1) - (16 : ℝ) ^ (n + j) * Real.pi)) :=
          distInt_nat_mul_le_mul q _
      _ ≤ (q : ℝ) * ∑ j ∈ Finset.range (P.natDegree + 1),
            Real.distInt
              ((P.coeff j : ℝ) *
                (baileyCrandallOrbit (n + j + 1) - (16 : ℝ) ^ (n + j) * Real.pi)) :=
          mul_le_mul_of_nonneg_left (distInt_sum_le _ _) (Nat.cast_nonneg q)
      _ ≤ (q : ℝ) * ∑ j ∈ Finset.range (P.natDegree + 1),
            ((P.coeff j).natAbs : ℝ) * (8 / (15 * ((n + 2 : ℕ) : ℝ) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (Nat.cast_nonneg q)
          refine (distInt_int_mul_le (P.coeff j) _).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          refine (baileyCrandall_distInt_le (n + j)).trans ?_
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          have hle : ((n + 2 : ℕ) : ℝ) ≤ ((n + j + 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : n + 2 ≤ n + j + 2)
          have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
          linarith
      _ = (Csum * (8 / 15)) * (1 / ((n + 2 : ℕ) : ℝ) ^ 2) := by
          rw [← Finset.sum_mul]
          dsimp only [Csum]
          ring
  exact not_tendsto_finite_set_of_distInt_close hclose qF hqF
    (HypothesisABarrier.not_tendsto_finite_attractor_pow_mul_irrational (by norm_num) hK_irr qF hqF)
    hscaled

private lemma baileyCrandallOrbit_eq_hypothesisABarrier : ∀ n : ℕ,
    baileyCrandallOrbit n = HypothesisABarrier.baileyCrandallOrbit n
  | 0 => rfl
  | n + 1 => by
    rw [baileyCrandallOrbit, HypothesisABarrier.baileyCrandallOrbit,
      baileyCrandallOrbit_eq_hypothesisABarrier n, baileyCrandallR_eq_hypothesisABarrier]

theorem baileyCrandallOrbit_sub_eventually_periodic_not_tendsto_finite_set
    (s : ℕ → ℝ) {p : ℕ} (hp : 1 ≤ p)
    (hper : ∀ᶠ n : ℕ in atTop, Real.distInt (s (n + p) - s n) = 0)
    (F : Finset ℝ) (hF : F.Nonempty) :
    ¬ Tendsto
        (fun n : ℕ => F.inf' hF fun c => Real.distInt (baileyCrandallOrbit n - s n - c))
        atTop (nhds 0) := by
  classical
  intro htend
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hper
  have hmul : ∀ (k r : ℕ), Real.distInt (s (N₀ + r + p * k) - s (N₀ + r)) = 0 := by
    intro k
    induction k with
    | zero => intro r; simp
    | succ k ih =>
      intro r
      have h1 := hN₀ (N₀ + r + p * k) (by omega)
      have hidx : N₀ + r + p * (k + 1) = (N₀ + r + p * k) + p := by ring
      rw [hidx]
      have htri := Real.distInt_sub_le (s ((N₀ + r + p * k) + p)) (s (N₀ + r + p * k)) (s (N₀ + r))
      rw [h1, ih r, add_zero] at htri
      exact le_antisymm htri (Real.distInt_nonneg _)
  let S : Finset ℝ := (Finset.range p).image fun r => s (N₀ + r)
  have hS : S.Nonempty := (Finset.nonempty_range_iff.mpr (by omega)).image _
  let F' : Finset ℝ := (F ×ˢ S).image fun x => x.1 + x.2
  have hF' : F'.Nonempty := (hF.product hS).image _
  apply HypothesisABarrier.baileyCrandallOrbit_not_tendsto_finite_set F' hF'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (Filter.Eventually.of_forall fun _ => Finset.le_inf' hF' _ fun _ _ => Real.distInt_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
  obtain ⟨c, hcF, hceq⟩ := Finset.exists_mem_eq_inf' hF fun c =>
    Real.distInt (baileyCrandallOrbit n - s n - c)
  rw [hceq, ← baileyCrandallOrbit_eq_hypothesisABarrier n]
  set r : ℕ := (n - N₀) % p
  have hr_lt : r < p := Nat.mod_lt (n - N₀) hp
  have hs_mem : s (N₀ + r) ∈ S := Finset.mem_image_of_mem _ (Finset.mem_range.mpr hr_lt)
  have hc'_mem : c + s (N₀ + r) ∈ F' :=
    Finset.mem_image.mpr ⟨(c, s (N₀ + r)), Finset.mem_product.mpr ⟨hcF, hs_mem⟩, rfl⟩
  have hs_dist : Real.distInt (s n - s (N₀ + r)) = 0 := by
    have hEq : n = N₀ + r + p * ((n - N₀) / p) := by
      have := Nat.mod_add_div (n - N₀) p
      omega
    conv_lhs => rw [hEq]
    exact hmul ((n - N₀) / p) r
  refine (Finset.inf'_le (fun c' => Real.distInt (baileyCrandallOrbit n - c')) hc'_mem).trans ?_
  have htri := Real.distInt_sub_le (baileyCrandallOrbit n - c) (s n) (s (N₀ + r))
  rw [show baileyCrandallOrbit n - c - s (N₀ + r) =
        baileyCrandallOrbit n - (c + s (N₀ + r)) by ring,
    show baileyCrandallOrbit n - c - s n = baileyCrandallOrbit n - s n - c by ring,
    hs_dist, add_zero] at htri
  exact htri

theorem baileyCrandallOrbit_sub_pow_rat_not_tendsto_finite_set
    (r : ℚ) (F : Finset ℝ) (hF : F.Nonempty) :
    ¬ Tendsto
        (fun n : ℕ =>
          F.inf' hF fun c =>
            Real.distInt (baileyCrandallOrbit n - (16 : ℝ) ^ n * (r : ℝ) - c))
        atTop (nhds 0) := by
  intro htend
  have h1 : (1 : Polynomial ℤ).eval 16 ≠ 0 := by simp
  apply baileyCrandallOrbit_polyShift_ratPerturb_not_tendsto_finite_set
    (1 : Polynomial ℤ) (Polynomial.C (-r.num) * Polynomial.X) h1 r.pos F hF
  refine htend.congr fun n => ?_
  refine congrArg (F.inf' hF) ?_
  funext c
  congr 1
  have hpoly : polyShiftOrbit (1 : Polynomial ℤ) baileyCrandallOrbit n = baileyCrandallOrbit n := by
    simp [polyShiftOrbit]
  rw [hpoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Rat.cast_def]
  push_cast
  ring

assert_no_sorry hasBoundedCylinderDensity_iff_hasBoundedIntervalDensity
assert_no_sorry isBorelNormal_iff_exists_boundedCylinderDensity
assert_no_sorry isBorelNormal_iff_exists_boundedIntervalDensity
assert_no_sorry hasSum_bbp_log_two
assert_no_sorry bbp_log_two_identity
assert_no_sorry logTwoOrbit_eq_fract_partialSum
assert_no_sorry logTwoTail_pos
assert_no_sorry logTwoTail_lt
assert_no_sorry pow_two_mul_log_two_eq
assert_no_sorry distInt_logTwoOrbit_sub_pow_log_two_lt
assert_no_sorry logTwoOrbit_weyl_sum_diff_le
assert_no_sorry logTwoOrbit_equidistributed_iff_pow_log_two
assert_no_sorry logTwoOrbit_equidistributed_iff_borelNormal_2
assert_no_sorry irrational_log_two
assert_no_sorry logTwoOrbit_not_tendsto_finite_set
assert_no_sorry hasSum_bbp_pi_sq
assert_no_sorry bbp_pi_sq_identity
assert_no_sorry piSqOrbit_eq_fract_partialSum
assert_no_sorry abs_piSqTail_le
assert_no_sorry pow_sixteen_mul_pi_sq_eq
assert_no_sorry distInt_piSqOrbit_sub_pow_pi_sq_le
assert_no_sorry piSqOrbit_weyl_sum_diff_le
assert_no_sorry piSqOrbit_equidistributed_iff_pow_pi_sq
assert_no_sorry piSqOrbit_equidistributed_iff_borelNormal_16
assert_no_sorry piSqOrbit_equidistributed_implies_borelNormal_2
assert_no_sorry barrierAlpha_allZero_density_tendsto_one
assert_no_sorry barrierAlpha_cylinderDensity_blowup
assert_no_sorry barrierAlpha_not_isBorelNormal_16
assert_no_sorry barrierAlpha_fails_hotSpot
assert_no_sorry decay_and_irrationality_insufficient_for_hotSpot
assert_no_sorry baileyCrandallOrbit_polyShift_ratPerturb_not_tendsto_finite_set
assert_no_sorry baileyCrandallOrbit_sub_eventually_periodic_not_tendsto_finite_set
assert_no_sorry baileyCrandallOrbit_sub_pow_rat_not_tendsto_finite_set

end PhysProof.NumberTheory.Pi
