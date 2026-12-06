import PhysProof.Foundations.ItFromBit.ItFromBit
import PhysProof.Analysis.UnboundedOperator.PVMIntegration
import Mathlib.Util.AssertNoSorry
import PhysProof.Analysis.UnboundedOperator.ClampedIntegral
import PhysProof.Analysis.SpectralTheory.BorelSpectralMeasure
import PhysProof.Analysis.UnboundedOperator.BorelGradeUnbounded
import PhysProof.Analysis.UnboundedOperator.DiagonalOperatorSpectrum

/-! It<->Bit Bridge — Bridge connecting discrete FiniteSpectrumHasGap (from BF computation) to continuous HasMassGap (from spectral theory). -/

namespace PhysProof

open Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def FiniteSpectrumEmbedsInSpectrum (spec : FiniteSpectrum)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : UnboundedOperator H) : Prop :=
  ∀ e ∈ spec, ((e : Nat) : ℂ) ∈ T.spectrum

def SpectralMeasureSupportsSpectrum
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : UnboundedOperator H} {hsa : T.IsSelfAdjoint}
    (E : SpectralMeasure T hsa) : Prop :=
  ∀ (l : ℝ), (↑l : ℂ) ∈ T.spectrum →
    ∀ ε : ℝ, 0 < ε → E.pvm.proj (Ioo (l - ε) (l + ε)) ≠ OrthogonalProjection.zero

theorem spectralMeasure_supportsSpectrum {T : UnboundedOperator H} {hsa : T.IsSelfAdjoint}
    (E : SpectralMeasure T hsa) : SpectralMeasureSupportsSpectrum E := by
  intro l hl ε hε h0
  have hT : T = BorelPVM.unbOperatorB E.pvm.toBorelPVM idℂ idℂ_measurable :=
    eq_unbOperatorB_of_spectralMeasure T hsa E
  have h0' : E.pvm.toBorelPVM.proj (Set.Ioo (l - ε) (l + ε)) measurableSet_Ioo
      = OrthogonalProjection.zero := h0
  have hres := BorelPVM.mem_resolventSet_of_proj_Ioo_eq_zero E.pvm.toBorelPVM l ε hε h0'
  rw [← hT] at hres
  exact hl hres

theorem spectrum_avoids_gap (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint)
    (E : SpectralMeasure T hsa) (Δ : ℝ) (hgap : HasMassGap T hsa E Δ)
    (r : ℝ) (hr_pos : 0 < r) (hr_lt : r < Δ)
    (hr_spec : (r : ℂ) ∈ T.spectrum)
    (hE_support : SpectralMeasureSupportsSpectrum E) : False := by
  have hΔr : 0 < Δ - r := by linarith
  set ε := min r (Δ - r) / 2 with hε_def
  have hε_pos : 0 < ε := by positivity
  have hE_nonzero := hE_support r hr_spec ε hε_pos
  have hε_le_r : ε ≤ r := by
    simp only [hε_def]
    exact le_trans (div_le_div_of_nonneg_right (min_le_left r (Δ - r)) (by positivity))
      (div_le_self (le_of_lt hr_pos) (by norm_num))
  have hε_le_Δr : ε ≤ Δ - r := by
    simp only [hε_def]
    exact le_trans (div_le_div_of_nonneg_right (min_le_right r (Δ - r)) (by positivity))
      (div_le_self (le_of_lt hΔr) (by norm_num))
  have h_sub : Ioo (r - ε) (r + ε) ⊆ Ioo 0 Δ := by
    intro x ⟨hxl, hxr⟩
    exact ⟨by linarith, by linarith⟩
  have hE_zero := hgap.2.1 (Ioo (r - ε) (r + ε)) h_sub
  exact hE_nonzero hE_zero

theorem it_from_bit_bridge (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint)
    (E : SpectralMeasure T hsa) (spec : FiniteSpectrum)
    (hembed : FiniteSpectrumEmbedsInSpectrum spec T)
    (Δ : ℝ) (hgap : HasMassGap T hsa E Δ)
    (h0 : (0 : Nat) ∈ spec)
    (hexcited : ∃ e ∈ spec, 2 ≤ e)
    (hΔ_large : 1 < Δ)
    (hE_support : SpectralMeasureSupportsSpectrum E) :
    ∃ Δ_fin : Nat, FiniteSpectrumHasGap spec Δ_fin := by
  refine ⟨2, ?_⟩
  refine ⟨h0, le_refl 2, ?_, ?_⟩
  · intro e he
    by_cases he0 : e = 0
    · exact Or.inl he0
    · right
      have he_pos : 0 < e := Nat.pos_of_ne_zero he0
      by_contra h_lt
      push_neg at h_lt
      interval_cases e
      have h_spec : ((1 : ℝ) : ℂ) ∈ T.spectrum := by
        have := hembed 1 he
        simp only [Nat.cast_one] at this
        exact this
      exact spectrum_avoids_gap T hsa E Δ hgap 1 one_pos hΔ_large h_spec hE_support
  · exact hexcited

def SpectralMeasureSupportsSpectrumB
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : UnboundedOperator H} {hsa : T.IsSelfAdjoint}
    (E : SpectralMeasureB T hsa) : Prop :=
  ∀ (l : ℝ), (↑l : ℂ) ∈ T.spectrum →
    ∀ ε : ℝ, 0 < ε →
      E.pvm.proj (Ioo (l - ε) (l + ε)) measurableSet_Ioo ≠ OrthogonalProjection.zero

theorem spectralMeasureB_supportsSpectrumB {T : UnboundedOperator H} {hsa : T.IsSelfAdjoint}
    (E : SpectralMeasureB T hsa) : SpectralMeasureSupportsSpectrumB E := by
  intro l hl ε hε h0
  have hT : T = BorelPVM.unbOperatorB E.pvm idℂ idℂ_measurable :=
    BorelPVM.eq_unbOperatorB_of_representsBW T hsa E.pvm E.represents
  have hres := BorelPVM.mem_resolventSet_of_proj_Ioo_eq_zero E.pvm l ε hε h0
  rw [← hT] at hres
  exact hl hres

theorem spectrum_avoids_gapB (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint)
    (E : SpectralMeasureB T hsa) (Δ : ℝ) (hgap : HasMassGapB T hsa E Δ)
    (r : ℝ) (hr_pos : 0 < r) (hr_lt : r < Δ)
    (hr_spec : (r : ℂ) ∈ T.spectrum)
    (hE_support : SpectralMeasureSupportsSpectrumB E) : False := by
  have hΔr : 0 < Δ - r := by linarith
  set ε := min r (Δ - r) / 2 with hε_def
  have hε_pos : 0 < ε := by positivity
  have hE_nonzero := hE_support r hr_spec ε hε_pos
  have hε_le_r : ε ≤ r := by
    simp only [hε_def]
    exact le_trans (div_le_div_of_nonneg_right (min_le_left r (Δ - r)) (by positivity))
      (div_le_self (le_of_lt hr_pos) (by norm_num))
  have hε_le_Δr : ε ≤ Δ - r := by
    simp only [hε_def]
    exact le_trans (div_le_div_of_nonneg_right (min_le_right r (Δ - r)) (by positivity))
      (div_le_self (le_of_lt hΔr) (by norm_num))
  have h_sub : Ioo (r - ε) (r + ε) ⊆ Ioo 0 Δ := by
    intro x ⟨hxl, hxr⟩
    exact ⟨by linarith, by linarith⟩
  have hE_zero := hgap.2.1 (Ioo (r - ε) (r + ε)) measurableSet_Ioo h_sub
  exact hE_nonzero hE_zero

theorem it_from_bit_bridgeB (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint)
    (E : SpectralMeasureB T hsa) (spec : FiniteSpectrum)
    (hembed : FiniteSpectrumEmbedsInSpectrum spec T)
    (Δ : ℝ) (hgap : HasMassGapB T hsa E Δ)
    (h0 : (0 : Nat) ∈ spec)
    (hexcited : ∃ e ∈ spec, 2 ≤ e)
    (hΔ_large : 1 < Δ)
    (hE_support : SpectralMeasureSupportsSpectrumB E) :
    ∃ Δ_fin : Nat, FiniteSpectrumHasGap spec Δ_fin := by
  refine ⟨2, ?_⟩
  refine ⟨h0, le_refl 2, ?_, ?_⟩
  · intro e he
    by_cases he0 : e = 0
    · exact Or.inl he0
    · right
      have he_pos : 0 < e := Nat.pos_of_ne_zero he0
      by_contra h_lt
      push_neg at h_lt
      interval_cases e
      have h_spec : ((1 : ℝ) : ℂ) ∈ T.spectrum := by
        have := hembed 1 he
        simp only [Nat.cast_one] at this
        exact this
      exact spectrum_avoids_gapB T hsa E Δ hgap 1 one_pos hΔ_large h_spec hE_support
  · exact hexcited

abbrev RationalSpectrum := List ℚ

def RationalSpectrumEmbedsInSpectrum (spec : RationalSpectrum)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : UnboundedOperator H) : Prop :=
  ∀ e ∈ spec, ((e : ℝ) : ℂ) ∈ T.spectrum

def RationalSpectrumHasGap (spec : RationalSpectrum) (Δ : ℚ) : Prop :=
  (0 : ℚ) ∈ spec ∧ 0 < Δ ∧ (∀ e ∈ spec, e = 0 ∨ Δ ≤ e) ∧ (∃ e ∈ spec, Δ ≤ e)

theorem mathlib_debt_spectralMeasure_vanishes_off_spectrum
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint)
    (E : SpectralMeasure T hsa) (a b : ℝ) (_hab : a < b)
    (_hspec_empty : ∀ r : ℝ, r ∈ Set.Ioo a b → (↑r : ℂ) ∉ T.spectrum) :
    ∀ S : Set ℝ, S ⊆ Set.Ioo a b → E.pvm.proj S = OrthogonalProjection.zero := by
  have hT : T = BorelPVM.unbOperatorB E.pvm.toBorelPVM idℂ idℂ_measurable :=
    eq_unbOperatorB_of_spectralMeasure T hsa E
  have hres : ∀ r ∈ Set.Ioo a b,
      (r : ℂ) ∈ (BorelPVM.unbOperatorB E.pvm.toBorelPVM idℂ idℂ_measurable).resolventSet := by
    intro r hr
    have hnot := _hspec_empty r hr
    rw [hT] at hnot
    simpa [UnboundedOperator.spectrum] using hnot
  have hIoo :=
    BorelPVM.proj_Ioo_eq_zero_of_forall_mem_resolventSet E.pvm.toBorelPVM a b hres
  exact fun S hS =>
    ProjectionValuedMeasure.proj_eq_zero_of_subset_of_toBorelPVM E.pvm a b hIoo S hS

theorem mathlib_debt_spectralMeasure_Ici_nonzero_of_excited
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint)
    (E : SpectralMeasure T hsa) (Δ r : ℝ) (hΔ_pos : 0 < Δ) (hr_ge : Δ ≤ r)
    (hr_spec : (↑r : ℂ) ∈ T.spectrum)
    (hE_support : SpectralMeasureSupportsSpectrum E)
    (hgap_below : ∀ S : Set ℝ, S ⊆ Set.Ioo 0 Δ →
      E.pvm.proj S = OrthogonalProjection.zero)
    (hzero : E.pvm.proj (Set.Ici Δ) = OrthogonalProjection.zero) : False := by
  rcases lt_or_eq_of_le hr_ge with hr_strict | hr_eq
  ·
    set ε := (r - Δ) / 2 with hε_def
    have hε_pos : 0 < ε := by
      simp only [hε_def]; linarith
    have hsubset : Set.Ioo (r - ε) (r + ε) ⊆ Set.Ici Δ := by
      intro x hx
      simp only [Set.mem_Ioo] at hx
      simp only [Set.mem_Ici]
      have : Δ ≤ r - ε := by simp only [hε_def]; linarith
      linarith
    have hproj_zero : E.pvm.proj (Set.Ioo (r - ε) (r + ε)) =
        OrthogonalProjection.zero :=
      E.pvm.proj_subset_zero _ _ hsubset hzero
    exact hE_support r hr_spec ε hε_pos hproj_zero
  ·
    subst hr_eq
    set ε := Δ / 2 with hε_def
    have hε_pos : 0 < ε := by simp only [hε_def]; linarith
    have hne_zero := hE_support Δ hr_spec ε hε_pos
    apply hne_zero
    have hε_lt_Δ : ε < Δ := by simp only [hε_def]; linarith
    have hΔε_pos : 0 < Δ - ε := by linarith
    have hlow_sub : Set.Ioo (Δ - ε) Δ ⊆ Set.Ioo 0 Δ := by
      intro x hx
      simp only [Set.mem_Ioo] at hx ⊢
      exact ⟨by linarith, hx.2⟩
    have hhi_sub : Set.Ico Δ (Δ + ε) ⊆ Set.Ici Δ := by
      intro x hx
      simp only [Set.mem_Ico] at hx
      simp only [Set.mem_Ici]
      exact hx.1
    have hlow_zero : E.pvm.proj (Set.Ioo (Δ - ε) Δ) = OrthogonalProjection.zero :=
      hgap_below _ hlow_sub
    have hhi_zero : E.pvm.proj (Set.Ico Δ (Δ + ε)) = OrthogonalProjection.zero :=
      E.pvm.proj_subset_zero _ _ hhi_sub hzero
    let f : ℕ → Set ℝ := fun n =>
      if n = 0 then Set.Ioo (Δ - ε) Δ
      else if n = 1 then Set.Ico Δ (Δ + ε)
      else ∅
    have hf0 : f 0 = Set.Ioo (Δ - ε) Δ := by simp [f]
    have hf1 : f 1 = Set.Ico Δ (Δ + ε) := by simp [f]
    have hf_tail : ∀ k, 2 ≤ k → f k = ∅ := by
      intro k hk
      have hk0 : k ≠ 0 := by omega
      have hk1 : k ≠ 1 := by omega
      simp [f, hk0, hk1]
    have hf_disj : Pairwise (Function.onFun Disjoint f) := by
      intro i j hij
      simp only [Function.onFun]
      rcases Nat.lt_or_ge i 2 with hi2 | hi2
      · rcases Nat.lt_or_ge j 2 with hj2 | hj2
        ·
          interval_cases i <;> interval_cases j <;>
            (first | exact absurd rfl hij |
              · rw [hf0, hf1]
                rw [Set.disjoint_iff_inter_eq_empty]
                ext x
                simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ico,
                  Set.mem_empty_iff_false, iff_false]
                intro hx
                linarith [hx.1.2, hx.2.1] |
              · rw [hf0, hf1]
                rw [Set.disjoint_iff_inter_eq_empty]
                ext x
                simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioo,
                  Set.mem_empty_iff_false, iff_false]
                intro hx
                linarith [hx.1.1, hx.2.2])
        ·
          rw [hf_tail j hj2]
          exact Set.disjoint_empty _
      ·
        rw [hf_tail i hi2]
        exact Set.empty_disjoint _
    have hunion : (⋃ i, f i) = Set.Ioo (Δ - ε) (Δ + ε) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_Ioo]
      constructor
      · rintro ⟨i, hi⟩
        rcases Nat.lt_or_ge i 2 with hi2 | hi2
        · interval_cases i
          · rw [hf0] at hi
            simp only [Set.mem_Ioo] at hi
            exact ⟨hi.1, by linarith⟩
          · rw [hf1] at hi
            simp only [Set.mem_Ico] at hi
            exact ⟨by linarith, hi.2⟩
        · rw [hf_tail i hi2] at hi
          simp at hi
      · rintro ⟨hx1, hx2⟩
        by_cases h : x < Δ
        · exact ⟨0, by rw [hf0]; exact ⟨hx1, h⟩⟩
        · exact ⟨1, by rw [hf1]; exact ⟨not_lt.mp h, hx2⟩⟩
    have happly_zero : ∀ x : H,
        (E.pvm.proj (Set.Ioo (Δ - ε) (Δ + ε))).toClm x = 0 := by
      intro x
      have hfsum := E.pvm.proj_finite_sum (2 : ℕ) f hf_disj hf_tail x
      rw [hunion] at hfsum
      rw [← hfsum]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have h0eq : (E.pvm.proj (f 0)).toClm x = 0 := by
        rw [hf0, hlow_zero]; simp [OrthogonalProjection.zero]
      have h1eq : (E.pvm.proj (f 1)).toClm x = 0 := by
        rw [hf1, hhi_zero]; simp [OrthogonalProjection.zero]
      rw [h0eq, h1eq]; simp
    have hclm_zero : (E.pvm.proj (Set.Ioo (Δ - ε) (Δ + ε))).toClm = 0 := by
      ext x; exact happly_zero x
    cases h_eq : E.pvm.proj (Set.Ioo (Δ - ε) (Δ + ε))
    simp only [OrthogonalProjection.zero, OrthogonalProjection.mk.injEq]
    rw [h_eq] at hclm_zero
    exact hclm_zero

theorem bit_implies_it_unconditional (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint)
    (E : SpectralMeasure T hsa)
    (hgap : ∃ Δ₀ : ℚ, 0 < Δ₀ ∧
      ∀ (spec : RationalSpectrum),
        (0 : ℚ) ∈ spec →
        (∃ e ∈ spec, e ≠ 0) →
        RationalSpectrumEmbedsInSpectrum spec T →
        RationalSpectrumHasGap spec Δ₀)
    (h0_spec : ((0 : ℝ) : ℂ) ∈ T.spectrum)
    (hq_excited : ∃ q : ℚ, 0 < q ∧ ((↑q : ℝ) : ℂ) ∈ T.spectrum)
    (hE_support : SpectralMeasureSupportsSpectrum E)
    (hrat_in_spec : ∀ r : ℝ, 0 < r → (↑r : ℂ) ∈ T.spectrum →
      ∃ q : ℚ, 0 < q ∧ ((↑q : ℝ) : ℂ) ∈ T.spectrum ∧ (↑q : ℝ) ≤ r) :
    ∃ Δ : ℝ, 0 < Δ ∧ HasMassGap T hsa E Δ := by
  obtain ⟨Δ₀, hΔ₀_pos, hgap_uniform⟩ := hgap
  obtain ⟨qe, hqe_pos, hqe_spec⟩ := hq_excited
  have h0_mem_e : (0 : ℚ) ∈ ([0, qe] : List ℚ) := by simp
  have hqe_ne : qe ≠ 0 := ne_of_gt hqe_pos
  have hexc_e : ∃ e ∈ ([0, qe] : List ℚ), e ≠ 0 := ⟨qe, by simp, hqe_ne⟩
  have hembed_e : RationalSpectrumEmbedsInSpectrum [0, qe] T := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with h | h
    · subst h; simpa using h0_spec
    · subst h; exact hqe_spec
  have hgap_e := hgap_uniform [0, qe] h0_mem_e hexc_e hembed_e
  obtain ⟨_, _, hall_e, _⟩ := hgap_e
  have hΔ₀_le_qe : Δ₀ ≤ qe := by
    rcases hall_e qe (by simp) with h | h
    · exact absurd h hqe_ne
    · exact h
  have hΔ₀_real_pos : (0 : ℝ) < (Δ₀ : ℝ) := by exact_mod_cast hΔ₀_pos
  have hspec_empty : ∀ r : ℝ, r ∈ Set.Ioo (0 : ℝ) (Δ₀ : ℝ) → (↑r : ℂ) ∉ T.spectrum := by
    intro r hr hr_spec
    obtain ⟨hr_pos, hr_lt⟩ := hr
    obtain ⟨q, hq_pos, hq_spec, hq_le_r⟩ := hrat_in_spec r hr_pos hr_spec
    have h0_mem : (0 : ℚ) ∈ ([0, q] : List ℚ) := by simp
    have hq_ne : q ≠ 0 := ne_of_gt hq_pos
    have hexcited_spec : ∃ e ∈ ([0, q] : List ℚ), e ≠ 0 := ⟨q, by simp, hq_ne⟩
    have hembed : RationalSpectrumEmbedsInSpectrum [0, q] T := by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with h | h
      · subst h; simpa using h0_spec
      · subst h; exact hq_spec
    have hgap_q := hgap_uniform [0, q] h0_mem hexcited_spec hembed
    obtain ⟨_, _, hall, _⟩ := hgap_q
    have hΔ₀_le_q : Δ₀ ≤ q := by
      rcases hall q (by simp) with h | h
      · exact absurd h hq_ne
      · exact h
    have hq_real : (Δ₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hΔ₀_le_q
    linarith
  have hgap_below_proved : ∀ S : Set ℝ, S ⊆ Set.Ioo 0 (Δ₀ : ℝ) →
      E.pvm.proj S = OrthogonalProjection.zero :=
    mathlib_debt_spectralMeasure_vanishes_off_spectrum T hsa E 0 (Δ₀ : ℝ)
      hΔ₀_real_pos hspec_empty
  refine ⟨(Δ₀ : ℝ), hΔ₀_real_pos, hΔ₀_real_pos, ?_, ?_⟩
  ·
    exact hgap_below_proved
  ·
    intro hzero
    exact mathlib_debt_spectralMeasure_Ici_nonzero_of_excited T hsa E (Δ₀ : ℝ) (qe : ℝ)
      hΔ₀_real_pos (by exact_mod_cast hΔ₀_le_qe) hqe_spec hE_support
      hgap_below_proved hzero

theorem spectrum_avoids_gap_unconditional (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint)
    (E : SpectralMeasure T hsa) (Δ : ℝ) (hgap : HasMassGap T hsa E Δ)
    (r : ℝ) (hr_pos : 0 < r) (hr_lt : r < Δ)
    (hr_spec : (r : ℂ) ∈ T.spectrum) : False :=
  spectrum_avoids_gap T hsa E Δ hgap r hr_pos hr_lt hr_spec (spectralMeasure_supportsSpectrum E)

theorem it_from_bit_bridge_unconditional (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint)
    (E : SpectralMeasure T hsa) (spec : FiniteSpectrum)
    (hembed : FiniteSpectrumEmbedsInSpectrum spec T)
    (Δ : ℝ) (hgap : HasMassGap T hsa E Δ)
    (h0 : (0 : Nat) ∈ spec)
    (hexcited : ∃ e ∈ spec, 2 ≤ e)
    (hΔ_large : 1 < Δ) :
    ∃ Δ_fin : Nat, FiniteSpectrumHasGap spec Δ_fin :=
  it_from_bit_bridge T hsa E spec hembed Δ hgap h0 hexcited hΔ_large
    (spectralMeasure_supportsSpectrum E)

theorem spectrum_avoids_gapB_unconditional (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint)
    (E : SpectralMeasureB T hsa) (Δ : ℝ) (hgap : HasMassGapB T hsa E Δ)
    (r : ℝ) (hr_pos : 0 < r) (hr_lt : r < Δ)
    (hr_spec : (r : ℂ) ∈ T.spectrum) : False :=
  spectrum_avoids_gapB T hsa E Δ hgap r hr_pos hr_lt hr_spec
    (spectralMeasureB_supportsSpectrumB E)

theorem it_from_bit_bridgeB_unconditional (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint)
    (E : SpectralMeasureB T hsa) (spec : FiniteSpectrum)
    (hembed : FiniteSpectrumEmbedsInSpectrum spec T)
    (Δ : ℝ) (hgap : HasMassGapB T hsa E Δ)
    (h0 : (0 : Nat) ∈ spec)
    (hexcited : ∃ e ∈ spec, 2 ≤ e)
    (hΔ_large : 1 < Δ) :
    ∃ Δ_fin : Nat, FiniteSpectrumHasGap spec Δ_fin :=
  it_from_bit_bridgeB T hsa E spec hembed Δ hgap h0 hexcited hΔ_large
    (spectralMeasureB_supportsSpectrumB E)

theorem bit_implies_it_of_uniform_gap (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint)
    (E : SpectralMeasure T hsa)
    (hgap : ∃ Δ₀ : ℚ, 0 < Δ₀ ∧
      ∀ (spec : RationalSpectrum),
        (0 : ℚ) ∈ spec →
        (∃ e ∈ spec, e ≠ 0) →
        RationalSpectrumEmbedsInSpectrum spec T →
        RationalSpectrumHasGap spec Δ₀)
    (h0_spec : ((0 : ℝ) : ℂ) ∈ T.spectrum)
    (hq_excited : ∃ q : ℚ, 0 < q ∧ ((↑q : ℝ) : ℂ) ∈ T.spectrum)
    (hrat_in_spec : ∀ r : ℝ, 0 < r → (↑r : ℂ) ∈ T.spectrum →
      ∃ q : ℚ, 0 < q ∧ ((↑q : ℝ) : ℂ) ∈ T.spectrum ∧ (↑q : ℝ) ≤ r) :
    ∃ Δ : ℝ, 0 < Δ ∧ HasMassGap T hsa E Δ :=
  bit_implies_it_unconditional T hsa E hgap h0_spec hq_excited
    (spectralMeasure_supportsSpectrum E) hrat_in_spec

theorem spectralMeasureB_vanishes_off_spectrum_Ioo (T : UnboundedOperator H)
    (hsa : T.IsSelfAdjoint) (E : SpectralMeasureB T hsa) (a b : ℝ)
    (hspec_empty : ∀ r : ℝ, r ∈ Set.Ioo a b → (↑r : ℂ) ∉ T.spectrum) :
    E.pvm.proj (Set.Ioo a b) measurableSet_Ioo = OrthogonalProjection.zero := by
  have hT : T = BorelPVM.unbOperatorB E.pvm idℂ idℂ_measurable :=
    BorelPVM.eq_unbOperatorB_of_representsBW T hsa E.pvm E.represents
  have hres : ∀ r ∈ Set.Ioo a b,
      (r : ℂ) ∈ (BorelPVM.unbOperatorB E.pvm idℂ idℂ_measurable).resolventSet := by
    intro r hr
    have hnot := hspec_empty r hr
    rw [hT] at hnot
    simpa [UnboundedOperator.spectrum] using hnot
  exact BorelPVM.proj_Ioo_eq_zero_of_forall_mem_resolventSet E.pvm a b hres

theorem spectralMeasureB_vanishes_off_spectrum (T : UnboundedOperator H)
    (hsa : T.IsSelfAdjoint) (E : SpectralMeasureB T hsa) (a b : ℝ)
    (hspec_empty : ∀ r : ℝ, r ∈ Set.Ioo a b → (↑r : ℂ) ∉ T.spectrum) :
    ∀ (S : Set ℝ) (hS : MeasurableSet S), S ⊆ Set.Ioo a b →
      E.pvm.proj S hS = OrthogonalProjection.zero :=
  fun S hS hsub => BorelPVM.proj_subset_zero E.pvm hS measurableSet_Ioo hsub
    (spectralMeasureB_vanishes_off_spectrum_Ioo T hsa E a b hspec_empty)

open UnboundedOperator in
theorem numberOperatorMax_spectrum_empty_Ioo_zero_one :
    ∀ r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 → (↑r : ℂ) ∉ numberOperatorMax.spectrum := by
  intro r hr hz
  rcases numberOperatorMax_spectrum_gap hz with h | ⟨_, h⟩
  · have : r = 0 := by exact_mod_cast h
    linarith [hr.1]
  · rw [Complex.ofReal_re] at h
    linarith [hr.2]

open UnboundedOperator in
theorem numberOperatorMax_spectralMeasure_vanishes_Ioo_zero_one :
    ∀ S : Set ℝ, S ⊆ Set.Ioo 0 1 →
      (diagOpMaxSpectralMeasure (fun n : ℕ => (n : ℝ))
        (diagOpMax_isSelfAdjoint_direct _)).pvm.proj S = OrthogonalProjection.zero :=
  mathlib_debt_spectralMeasure_vanishes_off_spectrum numberOperatorMax
    (diagOpMax_isSelfAdjoint_direct _) (diagOpMaxSpectralMeasure _ _) 0 1 one_pos
    numberOperatorMax_spectrum_empty_Ioo_zero_one

open UnboundedOperator in
theorem numberOperatorMax_spectralMeasure_univ_ne_zero :
    (diagOpMaxSpectralMeasure (fun n : ℕ => (n : ℝ))
      (diagOpMax_isSelfAdjoint_direct _)).pvm.proj Set.univ ≠ OrthogonalProjection.zero := by
  intro h0
  rw [(diagOpMaxSpectralMeasure (fun n : ℕ => (n : ℝ))
      (diagOpMax_isSelfAdjoint_direct _)).pvm.proj_univ] at h0
  have h1 := congrArg (fun P : OrthogonalProjection DiagH => P.toClm (stdHilbertBasis 0)) h0
  simp [OrthogonalProjection.id, OrthogonalProjection.zero] at h1
  exact stdHilbertBasis.orthonormal.ne_zero 0 h1

end PhysProof

namespace PhysProof
assert_no_sorry spectrum_avoids_gap
assert_no_sorry it_from_bit_bridge
assert_no_sorry mathlib_debt_spectralMeasure_Ici_nonzero_of_excited
assert_no_sorry bit_implies_it_unconditional
assert_no_sorry mathlib_debt_spectralMeasure_vanishes_off_spectrum
assert_no_sorry spectralMeasure_supportsSpectrum
assert_no_sorry spectralMeasureB_supportsSpectrumB
assert_no_sorry spectrum_avoids_gap_unconditional
assert_no_sorry it_from_bit_bridge_unconditional
assert_no_sorry spectrum_avoids_gapB_unconditional
assert_no_sorry it_from_bit_bridgeB_unconditional
assert_no_sorry bit_implies_it_of_uniform_gap
assert_no_sorry spectralMeasureB_vanishes_off_spectrum
assert_no_sorry numberOperatorMax_spectralMeasure_vanishes_Ioo_zero_one
assert_no_sorry numberOperatorMax_spectralMeasure_univ_ne_zero
end PhysProof

assert_pure_kernel PhysProof.mathlib_debt_spectralMeasure_vanishes_off_spectrum
assert_pure_kernel PhysProof.bit_implies_it_unconditional
