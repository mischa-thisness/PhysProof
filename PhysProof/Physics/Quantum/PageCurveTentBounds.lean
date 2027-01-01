import PhysProof.Physics.Quantum.HaarRandomStatePurity
import PhysProof.QuantumInfo.VonNeumann

/-! Page Curve Tent Bounds — Unitary-invariant mean subsystem von Neumann entropy tent and small-subsystem deficit bounds for finite-dimensional bipartite pure states; no gravity or black-hole dynamics proved. -/

noncomputable section

namespace PhysProof.PageCurveTentBounds

open MeasureTheory PhysProof.HaarRandomStatePurity

attribute [local instance] ketTopologicalSpace ketMeasurableSpace ketBorelSpace

private lemma continuous_ket_apply {d : Type*} [Fintype d] (x : d) :
    Continuous (fun ψ : Ket d => ψ.vec x) :=
  (continuous_apply x).comp continuous_induced_dom

private lemma continuous_traceRight_pure {a b : Type*}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    Continuous (fun ψ : Ket (a × b) => (MState.pure ψ).traceRight) := by
  refine continuous_induced_rng.mpr ?_
  refine HermitianMat.continuous_of_continuous_mat (continuous_matrix fun i j => ?_)
  change Continuous (fun ψ : Ket (a × b) => ∑ k : b, ψ.vec (i, k) * star (ψ.vec (j, k)))
  have hsum : ∀ (s : Finset b),
      Continuous (fun ψ : Ket (a × b) => ∑ k ∈ s, ψ.vec (i, k) * star (ψ.vec (j, k))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert k s hk ih =>
      simp_rw [Finset.sum_insert hk]
      exact ((continuous_ket_apply (i, k)).mul
        (continuous_star.comp (continuous_ket_apply (j, k)))).add ih
  exact hsum Finset.univ

private lemma continuous_entropy_traceRight {a b : Type*}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    Continuous (fun ψ : Ket (a × b) => Sᵥₙ ((MState.pure ψ).traceRight)) :=
  Sᵥₙ_continuous.comp continuous_traceRight_pure

private lemma continuous_purity_traceRight {a b : Type*}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    Continuous (fun ψ : Ket (a × b) => (MState.pure ψ).traceRight.purity) := by
  have heq : (fun ψ : Ket (a × b) => (MState.pure ψ).traceRight.purity) =
      fun ψ : Ket (a × b) => ‖(MState.pure ψ).traceRight.M‖ ^ 2 := by
    funext ψ
    rw [MState.purity, real_inner_self_eq_norm_sq]
  rw [heq]
  exact ((continuous_induced_dom.comp continuous_traceRight_pure).norm).pow 2

private lemma purity_pos {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) :
    0 < ρ.purity := by
  have hpur : ρ.purity = ∑ i : d, ρ.M.H.eigenvalues i ^ 2 := by
    rw [MState.purity, real_inner_self_eq_norm_sq, HermitianMat.norm_eq_sum_eigenvalues_sq]
  have hsum : ∑ i : d, ρ.M.H.eigenvalues i = 1 := ρ.spectrum.normalized
  have hex : ∃ i₀ : d, 0 < ρ.M.H.eigenvalues i₀ := by
    by_contra h
    push Not at h
    have hall : ∀ i : d, ρ.M.H.eigenvalues i = 0 := fun i =>
      le_antisymm (h i) (ρ.eigenvalue_nonneg i)
    simp [hall] at hsum
  obtain ⟨i₀, hi₀⟩ := hex
  rw [hpur]
  exact lt_of_lt_of_le (sq_pos_of_pos hi₀)
    (Finset.single_le_sum (fun i _ => sq_nonneg (ρ.M.H.eigenvalues i)) (Finset.mem_univ i₀))

private lemma exp_neg_Sᵥₙ_le_purity {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) :
    Real.exp (-Sᵥₙ ρ) ≤ ρ.purity := by
  set q : ℝ := ρ.purity
  have hq : 0 < q := purity_pos ρ
  have hsum_sq : ∑ i : d, ρ.M.H.eigenvalues i ^ 2 = q := by
    dsimp [q]
    rw [MState.purity, real_inner_self_eq_norm_sq, HermitianMat.norm_eq_sum_eigenvalues_sq]
  have hsum : ∑ i : d, ρ.M.H.eigenvalues i = 1 := ρ.spectrum.normalized
  have hterm : ∀ i : d,
      ρ.M.H.eigenvalues i - ρ.M.H.eigenvalues i ^ 2 / q ≤
        Real.negMulLog (ρ.M.H.eigenvalues i) + ρ.M.H.eigenvalues i * Real.log q := by
    intro i
    set p : ℝ := ρ.M.H.eigenvalues i
    have hp : 0 ≤ p := ρ.eigenvalue_nonneg i
    by_cases hp0 : p = 0
    · simp [hp0]
    · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
      have hlog : Real.log (p / q) ≤ p / q - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hp_pos hq)
      rw [Real.log_div hp_pos.ne' hq.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hp
      have halg : p * (p / q - 1) = p ^ 2 / q - p := by ring
      rw [halg] at hmul
      unfold Real.negMulLog
      linarith
  have htot := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul,
    hsum, hsum_sq, div_self hq.ne', sub_self, one_mul] at htot
  have hS : ∑ i : d, Real.negMulLog (ρ.M.H.eigenvalues i) = Sᵥₙ ρ := rfl
  rw [hS] at htot
  exact (Real.le_log_iff_exp_le hq).mp (by linarith)

private lemma Sᵥₙ_fin1_eq_zero (ρ : MState (Fin 1)) : Sᵥₙ ρ = 0 := by
  refine le_antisymm ?_ (Sᵥₙ_nonneg ρ)
  simpa using Sᵥₙ_le_log_d ρ

private lemma measurableSingletonClass_ket {d : Type*} [Fintype d] :
    MeasurableSingletonClass (Ket d) :=
  ⟨fun ψ => IsClosed.measurableSet <| isClosed_induced_iff.mpr
    ⟨{ψ.vec}, isClosed_singleton, by
      ext φ
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h => Ket.ext (congrFun h), fun h => congrArg Ket.vec h⟩⟩⟩

theorem haar_average_entropy_tent_bounds.{u} {a b : Type u}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (μ : Measure (Ket (a × b))) [IsProbabilityMeasure μ]
    (hμ : IsUnitaryInvariant μ) :
    0 < Fintype.card a ∧
    0 < Fintype.card b ∧
    0 ≤ ((Fintype.card a : ℝ) ^ 2 - 1) /
      ((Fintype.card a : ℝ) * (Fintype.card b : ℝ) + 1) ∧
    Integrable (fun ψ : Ket (a × b) => Sᵥₙ ((MState.pure ψ).traceRight)) μ ∧
    min (Real.log (Fintype.card a : ℝ)) (Real.log (Fintype.card b : ℝ)) - Real.log 2 ≤
      ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ ∧
    ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ ≤
      min (Real.log (Fintype.card a : ℝ)) (Real.log (Fintype.card b : ℝ)) ∧
    Real.log (Fintype.card a : ℝ) -
        Real.log (1 + ((Fintype.card a : ℝ) ^ 2 - 1) /
          ((Fintype.card a : ℝ) * (Fintype.card b : ℝ) + 1)) ≤
      ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ := by
  have hne_ket : Nonempty (Ket (a × b)) := by
    by_contra h
    have : IsEmpty (Ket (a × b)) := not_nonempty_iff.mp h
    have hempty : (Set.univ : Set (Ket (a × b))) = ∅ := Set.eq_empty_of_isEmpty _
    have h0 : μ Set.univ = 0 := by rw [hempty, measure_empty]
    have h1 : μ Set.univ = 1 := measure_univ
    rw [h0] at h1
    exact zero_ne_one h1
  obtain ⟨ψ₀⟩ := hne_ket
  have hne_ab : Nonempty (a × b) := (MState.pure ψ₀).nonempty
  obtain ⟨⟨a₀, b₀⟩⟩ := hne_ab
  have : Nonempty a := ⟨a₀⟩
  have : Nonempty b := ⟨b₀⟩
  have ha_pos : 0 < Fintype.card a := Fintype.card_pos
  have hb_pos : 0 < Fintype.card b := Fintype.card_pos
  set m : ℝ := (Fintype.card a : ℝ)
  set n : ℝ := (Fintype.card b : ℝ)
  have hm1 : (1 : ℝ) ≤ m := by dsimp [m]; exact_mod_cast (show 1 ≤ Fintype.card a from ha_pos)
  have hn1 : (1 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast (show 1 ≤ Fintype.card b from hb_pos)
  have hm_pos : 0 < m := by linarith
  have hn_pos : 0 < n := by linarith
  have hmn1_pos : 0 < m * n + 1 := by positivity
  have hdef_nonneg : 0 ≤ (m ^ 2 - 1) / (m * n + 1) :=
    div_nonneg (by nlinarith) hmn1_pos.le
  have hf_int : Integrable (fun ψ : Ket (a × b) => Sᵥₙ ((MState.pure ψ).traceRight)) μ := by
    refine Integrable.of_bound continuous_entropy_traceRight.aestronglyMeasurable (Real.log m)
      (Filter.Eventually.of_forall fun ψ => ?_)
    rw [Real.norm_of_nonneg (Sᵥₙ_nonneg _)]
    simpa [m, Finset.card_univ] using Sᵥₙ_le_log_d ((MState.pure ψ).traceRight)
  have hupper : ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ ≤ min (Real.log m) (Real.log n) := by
    have hpt_up : ∀ ψ : Ket (a × b),
        Sᵥₙ ((MState.pure ψ).traceRight) ≤ min (Real.log m) (Real.log n) := fun ψ => by
      refine le_min ?_ ?_
      · simpa [m, Finset.card_univ] using Sᵥₙ_le_log_d ((MState.pure ψ).traceRight)
      · rw [← Sᵥₙ_of_partial_eq ψ]
        simpa [n, Finset.card_univ] using Sᵥₙ_le_log_d ((MState.pure ψ).traceLeft)
    calc ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ
        ≤ ∫ _ : Ket (a × b), min (Real.log m) (Real.log n) ∂μ :=
          integral_mono hf_int (integrable_const _) hpt_up
      _ = min (Real.log m) (Real.log n) := by
          rw [integral_const]
          simp
  have hP_int : Integrable (fun ψ : Ket (a × b) => (MState.pure ψ).traceRight.purity) μ := by
    refine Integrable.of_bound continuous_purity_traceRight.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ψ => ?_)
    rw [Real.norm_of_nonneg (purity_pos _).le]
    exact (MState.pure ψ).traceRight.purity_le_one
  set c : ℝ := (m + n) / (m * n + 1)
  have hc_pos : 0 < c := div_pos (by linarith) hmn1_pos
  have hcore : -Real.log c ≤ ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ := by
    have hpt : ∀ ψ : Ket (a × b),
        (-Real.log c + 1) - (MState.pure ψ).traceRight.purity / c ≤
          Sᵥₙ ((MState.pure ψ).traceRight) := fun ψ => by
      have hp_pos : 0 < (MState.pure ψ).traceRight.purity := purity_pos _
      have hlog : Real.log ((MState.pure ψ).traceRight.purity / c) ≤
          (MState.pure ψ).traceRight.purity / c - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hp_pos hc_pos)
      rw [Real.log_div hp_pos.ne' hc_pos.ne'] at hlog
      have hrenyi : -Real.log (MState.pure ψ).traceRight.purity ≤
          Sᵥₙ ((MState.pure ψ).traceRight) := by
        have hle := (Real.le_log_iff_exp_le hp_pos).mpr
          (exp_neg_Sᵥₙ_le_purity ((MState.pure ψ).traceRight))
        linarith
      linarith
    have hg_int : Integrable
        (fun ψ : Ket (a × b) => (-Real.log c + 1) - (MState.pure ψ).traceRight.purity / c) μ :=
      (integrable_const _).sub (hP_int.div_const c)
    have hmono := integral_mono hg_int hf_int hpt
    rw [integral_sub (integrable_const _) (hP_int.div_const c), integral_const, integral_div,
      haar_average_purity_eq μ hμ] at hmono
    have hconst : μ.real Set.univ • (-Real.log c + 1) = -Real.log c + 1 := by simp
    rw [hconst] at hmono
    have hdiv : ((m + n) / (m * n + 1)) / c = 1 := div_self hc_pos.ne'
    change (-Real.log c + 1) - ((m + n) / (m * n + 1)) / c ≤ _ at hmono
    rw [hdiv] at hmono
    linarith
  have hdef_eq : Real.log m - Real.log (1 + (m ^ 2 - 1) / (m * n + 1)) = -Real.log c := by
    have hfrac : 1 + (m ^ 2 - 1) / (m * n + 1) = m * c := by
      dsimp [c]
      field_simp [hmn1_pos.ne']
      ring
    rw [hfrac, Real.log_mul hm_pos.ne' hc_pos.ne']
    ring
  have hdef_low : Real.log m - Real.log (1 + (m ^ 2 - 1) / (m * n + 1)) ≤
      ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ := by
    rw [hdef_eq]
    exact hcore
  have htent_low : min (Real.log m) (Real.log n) - Real.log 2 ≤
      ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ := by
    have hneg_log_c : -Real.log c = Real.log ((m * n + 1) / (m + n)) := by
      rw [← Real.log_inv]
      dsimp [c]
      rw [inv_div]
    have hmin_le : min (Real.log m) (Real.log n) - Real.log 2 ≤ -Real.log c := by
      rw [hneg_log_c]
      rcases le_total m n with hmn | hnm
      · have h1 : min (Real.log m) (Real.log n) ≤ Real.log m := min_le_left _ _
        have h2 : Real.log m - Real.log 2 ≤ Real.log ((m * n + 1) / (m + n)) := by
          rw [← Real.log_div hm_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
          refine Real.log_le_log (by positivity) ?_
          rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by linarith)]
          nlinarith
        linarith
      · have h1 : min (Real.log m) (Real.log n) ≤ Real.log n := min_le_right _ _
        have h2 : Real.log n - Real.log 2 ≤ Real.log ((m * n + 1) / (m + n)) := by
          rw [← Real.log_div hn_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
          refine Real.log_le_log (by positivity) ?_
          rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by linarith)]
          nlinarith
        linarith
    exact hmin_le.trans hcore
  exact ⟨ha_pos, hb_pos, hdef_nonneg, hf_int, htent_low, hupper, hdef_low⟩

theorem page_tent_witnesses_and_controls :
    (∃ μ : Measure (Ket (Fin 2 × Fin 2)),
      IsProbabilityMeasure μ ∧ IsUnitaryInvariant μ ∧
      Real.log (5 / 4) ≤ ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ ∧
      ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ ≤ Real.log 2 ∧
      0 < ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ) ∧
    (∃ μ : Measure (Ket (Fin 2 × Fin 32)),
      IsProbabilityMeasure μ ∧ IsUnitaryInvariant μ ∧
      Real.log 2 - Real.log (1 + 3 / 65) ≤ ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ ∧
      ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ ≤ Real.log 2 ∧
      Real.log 2 - 46 / 1000 < ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ) ∧
    (∃ μ : Measure (Ket (Fin 8 × Fin 8)),
      IsProbabilityMeasure μ ∧ IsUnitaryInvariant μ ∧
      Real.log 8 - Real.log 2 ≤ ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ ∧
      ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ ≤ Real.log 8 ∧
      Real.log 2 < ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ) ∧
    (∃ μ : Measure (Ket (Fin 32 × Fin 2)),
      IsProbabilityMeasure μ ∧ IsUnitaryInvariant μ ∧
      Real.log 2 - Real.log (1 + 3 / 65) ≤ ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ ∧
      ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ ≤ Real.log 2) ∧
    (∀ (n : ℕ) (μ : Measure (Ket (Fin 1 × Fin n))),
      Integrable (fun ψ : Ket (Fin 1 × Fin n) => Sᵥₙ ((MState.pure ψ).traceRight)) μ ∧
      ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ = 0) ∧
    (∀ (m : ℕ) (μ : Measure (Ket (Fin m × Fin 1))),
      Integrable (fun ψ : Ket (Fin m × Fin 1) => Sᵥₙ ((MState.pure ψ).traceRight)) μ ∧
      ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ = 0) ∧
    (IsProbabilityMeasure (Measure.dirac (Ket.basis ((0 : Fin 2), (0 : Fin 2)))) ∧
      ¬ IsUnitaryInvariant (Measure.dirac (Ket.basis ((0 : Fin 2), (0 : Fin 2)))) ∧
      Integrable (fun ψ : Ket (Fin 2 × Fin 2) => Sᵥₙ ((MState.pure ψ).traceRight))
        (Measure.dirac (Ket.basis ((0 : Fin 2), (0 : Fin 2)))) ∧
      ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight)
        ∂(Measure.dirac (Ket.basis ((0 : Fin 2), (0 : Fin 2)))) = 0 ∧
      ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight)
        ∂(Measure.dirac (Ket.basis ((0 : Fin 2), (0 : Fin 2)))) < Real.log (5 / 4)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨μ, hprob, hinv⟩ := haar_purity_exists_measure_and_witnesses.1 (Fin 2) (Fin 2)
    have : IsProbabilityMeasure μ := hprob
    have hb := haar_average_entropy_tent_bounds μ hinv
    have hlow : Real.log (5 / 4) ≤ ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ := by
      have h7 := hb.2.2.2.2.2.2
      have hcard : Real.log (Fintype.card (Fin 2) : ℝ) -
          Real.log (1 + ((Fintype.card (Fin 2) : ℝ) ^ 2 - 1) /
            ((Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ) + 1)) =
          Real.log (5 / 4) := by
        simp only [Fintype.card_fin, Nat.cast_ofNat]
        rw [← Real.log_div (by norm_num) (by norm_num)]
        congr 1
        norm_num
      linarith
    have hup : ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ ≤ Real.log 2 := by
      have h6 := hb.2.2.2.2.2.1
      simpa using h6
    have hpos : 0 < ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ :=
      lt_of_lt_of_le (Real.log_pos (by norm_num)) hlow
    exact ⟨μ, hprob, hinv, hlow, hup, hpos⟩
  · obtain ⟨μ, hprob, hinv⟩ := haar_purity_exists_measure_and_witnesses.1 (Fin 2) (Fin 32)
    have : IsProbabilityMeasure μ := hprob
    have hb := haar_average_entropy_tent_bounds μ hinv
    have hlow : Real.log 2 - Real.log (1 + 3 / 65) ≤ ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ := by
      have h7 := hb.2.2.2.2.2.2
      have hcard : Real.log (Fintype.card (Fin 2) : ℝ) -
          Real.log (1 + ((Fintype.card (Fin 2) : ℝ) ^ 2 - 1) /
            ((Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 32) : ℝ) + 1)) =
          Real.log 2 - Real.log (1 + 3 / 65) := by
        simp only [Fintype.card_fin, Nat.cast_ofNat]
        norm_num
      linarith
    have hup : ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ ≤ Real.log 2 := by
      have h6 := hb.2.2.2.2.2.1
      have hle : min (Real.log (Fintype.card (Fin 2) : ℝ))
          (Real.log (Fintype.card (Fin 32) : ℝ)) ≤ Real.log 2 := by
        simp
      exact h6.trans hle
    have hstrict : Real.log 2 - 46 / 1000 < ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ := by
      have hexp : (1 : ℝ) + 3 / 65 < Real.exp (46 / 1000) :=
        lt_of_lt_of_le (by norm_num) (Real.quadratic_le_exp_of_nonneg (by norm_num))
      have hlog : Real.log (1 + 3 / 65) < 46 / 1000 :=
        (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
      linarith
    exact ⟨μ, hprob, hinv, hlow, hup, hstrict⟩
  · obtain ⟨μ, hprob, hinv⟩ := haar_purity_exists_measure_and_witnesses.1 (Fin 8) (Fin 8)
    have : IsProbabilityMeasure μ := hprob
    have hb := haar_average_entropy_tent_bounds μ hinv
    have hlow : Real.log 8 - Real.log 2 ≤ ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ := by
      have h5 := hb.2.2.2.2.1
      simpa using h5
    have hup : ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ ≤ Real.log 8 := by
      have h6 := hb.2.2.2.2.2.1
      simpa using h6
    have hstrict : Real.log 2 < ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ := by
      have hlt : Real.log 2 < Real.log 8 - Real.log 2 := by
        rw [← Real.log_div (by norm_num) (by norm_num)]
        exact Real.log_lt_log (by norm_num) (by norm_num)
      linarith
    exact ⟨μ, hprob, hinv, hlow, hup, hstrict⟩
  · obtain ⟨μ, hprob, hinv⟩ := haar_purity_exists_measure_and_witnesses.1 (Fin 32) (Fin 2)
    have : IsProbabilityMeasure μ := hprob
    have hb := haar_average_entropy_tent_bounds μ hinv
    have hlow : Real.log 2 - Real.log (1 + 3 / 65) ≤ ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ := by
      have h7 := hb.2.2.2.2.2.2
      have hcard : Real.log (Fintype.card (Fin 32) : ℝ) -
          Real.log (1 + ((Fintype.card (Fin 32) : ℝ) ^ 2 - 1) /
            ((Fintype.card (Fin 32) : ℝ) * (Fintype.card (Fin 2) : ℝ) + 1)) =
          Real.log 2 - Real.log (1 + 3 / 65) := by
        simp only [Fintype.card_fin, Nat.cast_ofNat]
        rw [← Real.log_div (by norm_num) (by norm_num),
          ← Real.log_div (by norm_num) (by norm_num)]
        congr 1
        norm_num
      linarith
    have hup : ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂μ ≤ Real.log 2 := by
      have h6 := hb.2.2.2.2.2.1
      have hle : min (Real.log (Fintype.card (Fin 32) : ℝ))
          (Real.log (Fintype.card (Fin 2) : ℝ)) ≤ Real.log 2 := by
        simp
      exact h6.trans hle
    exact ⟨μ, hprob, hinv, hlow, hup⟩
  · intro n μ
    have hzero : (fun ψ : Ket (Fin 1 × Fin n) => Sᵥₙ ((MState.pure ψ).traceRight)) = 0 := by
      funext ψ
      exact Sᵥₙ_fin1_eq_zero ((MState.pure ψ).traceRight)
    rw [hzero]
    exact ⟨integrable_zero _ _ μ, integral_zero _ _⟩
  · intro m μ
    have hzero : (fun ψ : Ket (Fin m × Fin 1) => Sᵥₙ ((MState.pure ψ).traceRight)) = 0 := by
      funext ψ
      rw [← Sᵥₙ_of_partial_eq ψ]
      exact Sᵥₙ_fin1_eq_zero ((MState.pure ψ).traceLeft)
    rw [hzero]
    exact ⟨integrable_zero _ _ μ, integral_zero _ _⟩
  · have : MeasurableSingletonClass (Ket (Fin 2 × Fin 2)) := measurableSingletonClass_ket
    set ψ₀ : Ket (Fin 2 × Fin 2) := Ket.basis ((0 : Fin 2), (0 : Fin 2))
    have hnot_inv : ¬ IsUnitaryInvariant (Measure.dirac ψ₀) := by
      intro hinv
      let σ : Equiv.Perm (Fin 2 × Fin 2) :=
        Equiv.swap ((0 : Fin 2), (0 : Fin 2)) ((0 : Fin 2), (1 : Fin 2))
      let Umat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
        fun p q => if p = σ q then 1 else 0
      have hσ_inv : ∀ p, σ (σ p) = p := Equiv.swap_apply_self _ _
      have hstar : star Umat = Umat := by
        ext p q
        change star (if q = σ p then (1 : ℂ) else 0) = if p = σ q then 1 else 0
        have hiff : q = σ p ↔ p = σ q := by
          constructor
          · intro h; rw [h, hσ_inv]
          · intro h; rw [h, hσ_inv]
        rw [ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)]
        split_ifs <;> simp
      have hmul : Umat * Umat = 1 := by
        ext p q
        rw [Matrix.mul_apply, Matrix.one_apply]
        simp only [Umat, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, hσ_inv]
      have hU : Umat ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
        rw [Unitary.mem_iff, hstar]
        exact ⟨hmul, hmul⟩
      let U : Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := ⟨Umat, hU⟩
      have hne : applyUnitary U ψ₀ ≠ ψ₀ := by
        intro heq
        have h00 := congrFun (congrArg Ket.vec heq) ((0 : Fin 2), (0 : Fin 2))
        have hL : (applyUnitary U ψ₀).vec ((0 : Fin 2), (0 : Fin 2)) = 0 := by
          change ∑ q : Fin 2 × Fin 2,
            (if ((0 : Fin 2), (0 : Fin 2)) = σ q then (1 : ℂ) else 0) *
              (if ((0 : Fin 2), (0 : Fin 2)) = q then (1 : ℂ) else 0) = 0
          have hterm : ∀ q : Fin 2 × Fin 2,
              (if ((0 : Fin 2), (0 : Fin 2)) = σ q then (1 : ℂ) else 0) *
                (if ((0 : Fin 2), (0 : Fin 2)) = q then (1 : ℂ) else 0) = 0 := by
            intro q
            by_cases hq : ((0 : Fin 2), (0 : Fin 2)) = q
            · subst hq
              have hneσ : ((0 : Fin 2), (0 : Fin 2)) ≠ σ ((0 : Fin 2), (0 : Fin 2)) := by
                simp [σ]
              simp [hneσ]
            · simp [hq]
          simp [hterm]
        have hR : ψ₀.vec ((0 : Fin 2), (0 : Fin 2)) = 1 := by
          simp [ψ₀, Ket.basis]
        rw [hL, hR] at h00
        exact zero_ne_one h00
      have hmap := hinv U
      rw [Measure.map_dirac] at hmap
      have heval := congrArg (fun m : Measure (Ket (Fin 2 × Fin 2)) => m {ψ₀}) hmap
      rw [Measure.dirac_apply, Measure.dirac_apply,
        Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hne),
        Set.indicator_of_mem (Set.mem_singleton ψ₀)] at heval
      exact zero_ne_one heval
    have hint : Integrable (fun ψ : Ket (Fin 2 × Fin 2) => Sᵥₙ ((MState.pure ψ).traceRight))
        (Measure.dirac ψ₀) :=
      integrable_dirac (by simp)
    have hval : ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂(Measure.dirac ψ₀) = 0 := by
      rw [integral_dirac]
      have hprod : ψ₀ = (Ket.basis (0 : Fin 2)).prod (Ket.basis (0 : Fin 2)) := by
        ext ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [ψ₀, Ket.apply, Ket.basis, Ket.prod]
      rw [hprod, MState.pure_prod_pure, MState.traceRight_prod_eq, Sᵥₙ_of_pure_zero]
    have hlt : ∫ ψ, Sᵥₙ ((MState.pure ψ).traceRight) ∂(Measure.dirac ψ₀) < Real.log (5 / 4) := by
      rw [hval]
      exact Real.log_pos (by norm_num)
    exact ⟨inferInstance, hnot_inv, hint, hval, hlt⟩

assert_no_sorry haar_average_entropy_tent_bounds
assert_no_sorry page_tent_witnesses_and_controls
assert_pure_kernel haar_average_entropy_tent_bounds
assert_pure_kernel page_tent_witnesses_and_controls
assert_statement_coupled haar_average_entropy_tent_bounds
  [IsUnitaryInvariant, MState.pure, MState.traceRight, Sᵥₙ]
assert_statement_coupled page_tent_witnesses_and_controls
  [IsUnitaryInvariant, MState.pure, MState.traceRight, Sᵥₙ]

end PhysProof.PageCurveTentBounds
