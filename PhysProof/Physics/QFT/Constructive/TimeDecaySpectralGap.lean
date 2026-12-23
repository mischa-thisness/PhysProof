import PhysProof.Analysis.SpectralGap.CorrelationDecay
import PhysProof.Physics.QFT.Constructive.SpectralCorrelationDecay
import PhysProof.Util.AssertPureKernel

/-! Spectral Gap from Decay in Imaginary Time — Exponential decay on a set with dense span is equivalent to a unique vacuum with no other energy below the gap. Decay of all correlations at every distance leaves only one state. -/

noncomputable section

namespace PhysProof.TimeDecaySpectralGap

section Decay

open MeasureTheory Set BorelPVM Filter SpectralCorrelationDecay
open ProjectionValuedMeasure (laplaceKernelC)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem correlation_self (E : BorelPVM H) (w : H) (τ : ℝ) (hτ : 0 ≤ τ) :
    correlation E w w τ hτ =
      ((∫ x, Real.exp (-τ * max x 0) ∂(scalarPVMMeasureB E w) : ℝ) : ℂ) := by
  unfold correlation laplaceOp
  rw [inner_offDiagOpB_self]
  exact integral_ofReal

theorem measure_Iio_eq_zero (E : BorelPVM H) {m : ℝ} (hm : 0 < m) (w : H) (C : ℝ)
    (h : ∀ (τ : ℝ) (hτ : 0 ≤ τ), ‖correlation E w w τ hτ‖ ≤ C * Real.exp (-m * τ)) :
    scalarPVMMeasureB E w (Iio m) = 0 := by
  set μ := scalarPVMMeasureB E w with hμ
  have key : ∀ a : ℝ, 0 ≤ a → a < m → μ (Iio a) = 0 := by
    intro a ha ham
    have hb : ∀ τ : ℝ, 0 ≤ τ → μ.real (Iio a) ≤ C * Real.exp (-(m - a) * τ) := by
      intro τ hτ
      have hcont : Continuous fun x : ℝ => Real.exp (-τ * max x 0) := by fun_prop
      have hint : Integrable (fun x => Real.exp (-τ * max x 0)) μ := by
        refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, Real.abs_exp]
        apply Real.exp_le_one_iff.mpr
        have := mul_nonneg hτ (le_max_right x 0)
        linarith
      have h1 : Real.exp (-τ * a) * μ.real (Iio a) ≤ ∫ x, Real.exp (-τ * max x 0) ∂μ := by
        calc Real.exp (-τ * a) * μ.real (Iio a)
            = ∫ _ in Iio a, Real.exp (-τ * a) ∂μ := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ x in Iio a, Real.exp (-τ * max x 0) ∂μ := by
              refine setIntegral_mono_on (integrable_const _).integrableOn hint.integrableOn
                measurableSet_Iio fun x hx => ?_
              apply Real.exp_le_exp.mpr
              have hx' : max x 0 ≤ a := max_le (le_of_lt hx) ha
              nlinarith
          _ ≤ ∫ x, Real.exp (-τ * max x 0) ∂μ :=
              setIntegral_le_integral hint (Eventually.of_forall fun x => (Real.exp_pos _).le)
      have h2 : ∫ x, Real.exp (-τ * max x 0) ∂μ ≤ C * Real.exp (-m * τ) := by
        have h3 := h τ hτ
        rw [correlation_self, Complex.norm_real, Real.norm_eq_abs] at h3
        exact (le_abs_self _).trans h3
      have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos (τ * a)).le
      rw [← mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add] at h4
      have e1 : τ * a + -τ * a = 0 := by ring
      have e2 : τ * a + -m * τ = -(m - a) * τ := by ring
      rwa [e1, e2, Real.exp_zero, one_mul] at h4
    have hlim : Tendsto (fun τ : ℝ => C * Real.exp (-(m - a) * τ)) atTop (nhds (C * 0)) :=
      (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)).const_mul C
    rw [mul_zero] at hlim
    have h6 : μ.real (Iio a) ≤ 0 := ge_of_tendsto hlim (eventually_atTop.2 ⟨0, hb⟩)
    exact (measureReal_eq_zero_iff (measure_ne_top μ _)).1 (le_antisymm h6 measureReal_nonneg)
  have hU : Iio m = ⋃ n : ℕ, Iio (m - m / (n + 2)) := by
    ext x
    simp only [mem_Iio, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt (m / (m - x))
      refine ⟨n, ?_⟩
      have hd : 0 < m - x := by linarith
      have hn' : m < n * (m - x) := by rwa [div_lt_iff₀ hd] at hn
      have hn2 : (0 : ℝ) < n + 2 := by positivity
      have h3 : m / (n + 2) < m - x := by
        rw [div_lt_iff₀ hn2]
        nlinarith
      linarith
    · rintro ⟨n, hn⟩
      have : 0 < m / ((n : ℝ) + 2) := by positivity
      linarith
  rw [hU]
  refine measure_iUnion_null fun n => key _ ?_ ?_
  · have h1 : (1 : ℝ) ≤ n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : m / (n + 2) ≤ m := div_le_self hm.le h1
    linarith
  · have : 0 < m / ((n : ℝ) + 2) := by positivity
    linarith

theorem proj_apply_eq_zero (E : BorelPVM H) {S : Set ℝ} (hS : MeasurableSet S) (w : H)
    (h : scalarPVMMeasureB E w S = 0) : (E.proj S hS).toClm w = 0 := by
  rw [scalarPVMMeasureB_apply E w S hS, ENNReal.ofReal_eq_zero] at h
  exact norm_eq_zero.1 (mul_self_eq_zero.1 (le_antisymm h (mul_self_nonneg _)))

theorem correlation_sub_vacuum (E : BorelPVM H) {Ω : H} (hΩnorm : ‖Ω‖ = 1)
    (hΩ : zeroProjection E Ω = Ω) (v : H) (τ : ℝ) (hτ : 0 ≤ τ) :
    correlation E v v τ hτ - inner ℂ v Ω * inner ℂ Ω v =
      correlation E (v - (inner ℂ Ω v : ℂ) • Ω) (v - (inner ℂ Ω v : ℂ) • Ω) τ hτ := by
  have hL : laplaceOp E τ hτ Ω = Ω := by
    have h := laplaceOp_zeroProjection E τ hτ Ω
    rwa [hΩ] at h
  have hsa : ∀ x : H, inner ℂ Ω (laplaceOp E τ hτ x) = (inner ℂ Ω x : ℂ) := by
    intro x
    have h := (laplaceOp_isSelfAdjoint E τ hτ).isSymmetric Ω x
    change inner ℂ (laplaceOp E τ hτ Ω) x = (inner ℂ Ω (laplaceOp E τ hτ x) : ℂ) at h
    rw [← h, hL]
  have hii : inner ℂ Ω Ω = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hΩnorm]; simp
  unfold correlation
  simp only [map_sub, map_smul, hL, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, hsa, hii]
  ring

theorem vacuum_and_gap_of_decay (E : BorelPVM H) {Ω : H} (hΩnorm : ‖Ω‖ = 1)
    (hΩ : zeroProjection E Ω = Ω) {m : ℝ} (hm : 0 < m)
    {D : Set H} (hD : Dense (Submodule.span ℂ D : Set H))
    (hdecay : ∀ v ∈ D, ∃ C : ℝ, ∀ (τ : ℝ) (hτ : 0 ≤ τ),
      ‖correlation E v v τ hτ - inner ℂ v Ω * inner ℂ Ω v‖ ≤ C * Real.exp (-m * τ)) :
    (∀ v, zeroProjection E v = (inner ℂ Ω v : ℂ) • Ω) ∧
      E.proj (Iio 0) measurableSet_Iio = OrthogonalProjection.zero ∧
      ∀ (S : Set ℝ) (hS : MeasurableSet S), S ⊆ Ioo 0 m →
        E.proj S hS = OrthogonalProjection.zero := by
  set P := (E.proj (Iio m) measurableSet_Iio).toClm with hPdef
  have hPΩ : P Ω = Ω := by
    have h := E.proj_inter (Iio m) {0} measurableSet_Iio (measurableSet_singleton 0)
    have hs : Iio m ∩ {0} = ({0} : Set ℝ) := inter_eq_right.2 (singleton_subset_iff.2 hm)
    rw [E.proj_congr hs _ (measurableSet_singleton 0)] at h
    have h' := congrArg (fun T : H →L[ℂ] H => T Ω) h
    change zeroProjection E Ω = P (zeroProjection E Ω) at h'
    rw [hΩ] at h'
    exact h'.symm
  have hPv : ∀ v ∈ D, P v = (inner ℂ Ω v : ℂ) • Ω := by
    intro v hv
    obtain ⟨C, hC⟩ := hdecay v hv
    have h0 : P (v - (inner ℂ Ω v : ℂ) • Ω) = 0 :=
      proj_apply_eq_zero E measurableSet_Iio _
        (measure_Iio_eq_zero E hm _ C fun τ hτ => by
          rw [← correlation_sub_vacuum E hΩnorm hΩ v τ hτ]
          exact hC τ hτ)
    rw [map_sub, map_smul, hPΩ, sub_eq_zero] at h0
    exact h0
  have hP : ∀ v, P v = (inner ℂ Ω v : ℂ) • Ω := by
    have h : P = InnerProductSpace.rankOne ℂ Ω Ω :=
      ContinuousLinearMap.ext_on hD fun v hv => by rw [hPv v hv]; rfl
    intro v
    rw [h]
    rfl
  have habs : ∀ (S : Set ℝ) (hS : MeasurableSet S), S ⊆ Iio m → ∀ v,
      (E.proj S hS).toClm v = (inner ℂ Ω v : ℂ) • (E.proj S hS).toClm Ω := by
    intro S hS hsub v
    have h := E.proj_inter S (Iio m) hS measurableSet_Iio
    rw [E.proj_congr (inter_eq_left.2 hsub) _ hS] at h
    have h' := congrArg (fun T : H →L[ℂ] H => T v) h
    change (E.proj S hS).toClm v = (E.proj S hS).toClm (P v) at h'
    rw [h', hP v, map_smul]
  have hzero : ∀ (S : Set ℝ) (hS : MeasurableSet S), S ⊆ Iio m → (0 : ℝ) ∉ S →
      E.proj S hS = OrthogonalProjection.zero := by
    intro S hS hsub h0
    have h := E.proj_inter S {0} hS (measurableSet_singleton 0)
    rw [E.proj_congr (inter_singleton_eq_empty.2 h0) _ MeasurableSet.empty, E.proj_empty] at h
    have hSΩ : (E.proj S hS).toClm Ω = 0 := by
      have h' := congrArg (fun T : H →L[ℂ] H => T Ω) h
      change (0 : H) = (E.proj S hS).toClm (zeroProjection E Ω) at h'
      rw [hΩ] at h'
      exact h'.symm
    apply OrthogonalProjection.ext_toClm
    ext v
    rw [habs S hS hsub v, hSΩ, smul_zero]
    rfl
  refine ⟨fun v => ?_, hzero _ _ (Iio_subset_Iio hm.le) (lt_irrefl (0 : ℝ)),
    fun S hS hsub => hzero S hS (fun x hx => (hsub hx).2) fun h => lt_irrefl (0 : ℝ) (hsub h).1⟩
  have h := habs {0} (measurableSet_singleton 0) (singleton_subset_iff.2 hm) v
  change zeroProjection E v = (inner ℂ Ω v : ℂ) • zeroProjection E Ω at h
  rw [h, hΩ]

theorem decay_iff_gap (E : BorelPVM H) {Ω : H} (hΩnorm : ‖Ω‖ = 1)
    (hΩ : zeroProjection E Ω = Ω) {m : ℝ} (hm : 0 < m) :
    (∃ D : Set H, Dense (Submodule.span ℂ D : Set H) ∧
      ∀ v ∈ D, ∃ C : ℝ, ∀ (τ : ℝ) (hτ : 0 ≤ τ),
        ‖correlation E v v τ hτ - inner ℂ v Ω * inner ℂ Ω v‖ ≤ C * Real.exp (-m * τ)) ↔
    (∀ v, zeroProjection E v = (inner ℂ Ω v : ℂ) • Ω) ∧
      E.proj (Iio 0) measurableSet_Iio = OrthogonalProjection.zero ∧
      E.proj (Ioo 0 m) measurableSet_Ioo = OrthogonalProjection.zero := by
  constructor
  · rintro ⟨D, hD, h⟩
    obtain ⟨h1, h2, h3⟩ := vacuum_and_gap_of_decay E hΩnorm hΩ hm hD h
    exact ⟨h1, h2, h3 _ _ Subset.rfl⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨univ, by simp, fun v _ =>
      ⟨‖v - (inner ℂ Ω v : ℂ) • Ω‖ * ‖v - (inner ℂ Ω v : ℂ) • Ω‖, fun τ hτ => ?_⟩⟩
    refine (norm_sub_vacuum_le E Ω hΩnorm h1 hm hτ h2 h3 v v).trans (le_of_eq ?_)
    ring

theorem hasGap_of_decay (E : BorelPVM H) {Ω : H} (hΩnorm : ‖Ω‖ = 1)
    (hΩ : zeroProjection E Ω = Ω) {m : ℝ} (hm : 0 < m)
    {D : Set H} (hD : Dense (Submodule.span ℂ D : Set H))
    (hdecay : ∀ v ∈ D, ∃ C : ℝ, ∀ (τ : ℝ) (hτ : 0 ≤ τ),
      ‖correlation E v v τ hτ - inner ℂ v Ω * inner ℂ Ω v‖ ≤ C * Real.exp (-m * τ))
    (hne : ∃ v : H, v ≠ (inner ℂ Ω v : ℂ) • Ω) : E.HasGap m := by
  obtain ⟨h1, h2, h3⟩ := vacuum_and_gap_of_decay E hΩnorm hΩ hm hD hdecay
  refine ⟨hm, h3, fun h => ?_⟩
  obtain ⟨v, hv⟩ := hne
  have h4 := proj_gap_eq_centered E hm h2 (h3 _ measurableSet_Ioo Subset.rfl) v
  rw [h] at h4
  change (0 : H) = v - zeroProjection E v at h4
  rw [h1] at h4
  exact hv (sub_eq_zero.1 h4.symm)

theorem zeroProjection_groundState {Ham : UnboundedOperator H} {hsa : Ham.IsSelfAdjoint}
    (E : SpectralMeasureB Ham hsa) {Omega : H} (hOmega : Ham.IsGroundState Omega) :
    zeroProjection E.pvm Omega = Omega := by
  obtain ⟨hd, h0, -⟩ := hOmega
  obtain ⟨⟨hdom, henergy⟩, -⟩ := E.represents
  have h1 : ∫ x, x ^ 2 ∂(scalarPVMMeasureB E.pvm Omega) = 0 := by
    have h := henergy ⟨Omega, hd⟩
    rw [h0, norm_zero] at h
    simpa using h
  have h2 := (integral_eq_zero_iff_of_nonneg (fun x : ℝ => sq_nonneg x) ((hdom Omega).1 hd)).1 h1
  have h3 : scalarPVMMeasureB E.pvm Omega {0}ᶜ = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h2)
    simpa using hx
  have h4 := proj_apply_eq_zero E.pvm (measurableSet_singleton 0).compl Omega h3
  have h := E.pvm.proj_compl (S := {0}ᶜ) (measurableSet_singleton 0).compl Omega
  rw [h4, sub_zero, E.pvm.proj_congr (compl_compl _) _ (measurableSet_singleton 0)] at h
  exact h

theorem time_decay_implies_massGapB
    (Ham : UnboundedOperator H) (hsa : Ham.IsSelfAdjoint)
    (E : SpectralMeasureB Ham hsa)
    (m : ℝ) (hm : 0 < m)
    (Omega : H) (hOmega : Ham.IsGroundState Omega)
    (hexcited : E.pvm.proj (Ioi 0) measurableSet_Ioi ≠ OrthogonalProjection.zero)
    (D : Set H) (hD : Dense (Submodule.span ℂ D : Set H))
    (hdecay : ∀ v ∈ D, ∃ C : ℝ, ∀ (τ : ℝ) (hτ : 0 ≤ τ),
      ‖correlation E.pvm v v τ hτ - inner ℂ v Omega * inner ℂ Omega v‖ ≤
        C * Real.exp (-m * τ)) :
    HasMassGapB Ham hsa E m := by
  obtain ⟨-, -, hgap⟩ := vacuum_and_gap_of_decay E.pvm hOmega.norm_eq
    (zeroProjection_groundState E hOmega) hm hD hdecay
  refine ⟨hm, hgap, fun h => hexcited ?_⟩
  have hdisj : Disjoint (Ioo 0 m) (Ici m) :=
    Set.disjoint_left.2 fun x hx hx' => absurd hx.2 (not_lt_of_ge hx')
  rw [E.pvm.proj_congr (Ioo_union_Ici_eq_Ioi hm).symm _ (measurableSet_Ioo.union measurableSet_Ici)]
  apply OrthogonalProjection.ext_toClm
  ext v
  rw [E.pvm.proj_pair_add measurableSet_Ioo measurableSet_Ici hdisj v,
    hgap _ measurableSet_Ioo Subset.rfl, h]
  simp [OrthogonalProjection.zero]

theorem time_decay_implies_spectral_gap
    (Ham : UnboundedOperator H) (hsa : Ham.IsSelfAdjoint)
    (E : SpectralMeasure Ham hsa)
    (m : ℝ) (hm : 0 < m)
    (Omega : H) (hOmega : Ham.IsGroundState Omega)
    (hexcited : E.pvm.proj (Set.Ioi 0) ≠ OrthogonalProjection.zero)
    (D : Set H) (hD : Dense (Submodule.span ℂ D : Set H))
    (hdecay : ∀ v ∈ D, ∃ C : ℝ, ∀ (τ : ℝ) (hτ : 0 ≤ τ),
      ‖correlation E.pvm.toBorelPVM v v τ hτ - inner ℂ v Omega * inner ℂ Omega v‖ ≤
        C * Real.exp (-m * τ)) :
    HasMassGap Ham hsa E m := by
  have h : HasMassGapB Ham hsa
      ⟨E.pvm.toBorelPVM, SpectralMeasure.representsBW_toBorelPVM Ham hsa E⟩ m :=
    time_decay_implies_massGapB Ham hsa _ m hm Omega hOmega hexcited D hD hdecay
  have hgap : E.pvm.proj (Ioo 0 m) = OrthogonalProjection.zero :=
    h.2.1 _ measurableSet_Ioo Subset.rfl
  refine ⟨hm, fun S hS => ?_, h.2.2⟩
  have h' := E.pvm.proj_inter S (Ioo 0 m)
  rw [inter_eq_left.2 hS, hgap] at h'
  exact OrthogonalProjection.ext_toClm (h'.trans (ContinuousLinearMap.comp_zero _))

theorem eq_smul_of_decay_for_all_operators
    {xi : ℝ} (hxi : 0 < xi) {Omega : H} (hΩnorm : ‖Omega‖ = 1)
    (hdecay : ∀ (A B : H →L[ℂ] H) (d : ℝ),
      SpatialSeparation A B d →
      ‖connectedCorrelation A B Omega‖ ≤
        ContinuousLinearMap.opNorm A * ContinuousLinearMap.opNorm B *
        Real.exp (-d / xi)) (v : H) :
    v = (inner ℂ Omega v : ℂ) • Omega := by
  have hΩΩ : inner ℂ Omega Omega = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hΩnorm]; simp
  have hcorr : ∀ A B : H →L[ℂ] H, connectedCorrelation A B Omega = 0 := by
    intro A B
    have hlim : Tendsto (fun d : ℝ => ContinuousLinearMap.opNorm A *
        ContinuousLinearMap.opNorm B * Real.exp (-d / xi)) atTop
        (nhds (ContinuousLinearMap.opNorm A * ContinuousLinearMap.opNorm B * 0)) :=
      (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.atBot_div_const hxi)).const_mul _
    rw [mul_zero] at hlim
    refine norm_eq_zero.1 (le_antisymm (ge_of_tendsto hlim ?_) (norm_nonneg _))
    filter_upwards [eventually_gt_atTop 0] with d hd
    exact hdecay A B d ⟨hd⟩
  set w : H := v - (inner ℂ Omega v : ℂ) • Omega with hw
  have hA : (InnerProductSpace.rankOne ℂ v Omega : H →L[ℂ] H) Omega = v := by
    simp only [InnerProductSpace.rankOne_apply, hΩΩ, one_smul]
  have h := hcorr (InnerProductSpace.rankOne ℂ v Omega) (InnerProductSpace.rankOne ℂ Omega w)
  rw [connectedCorrelation_excited_subspace _ _ Omega hΩnorm, hA, ← hw] at h
  simp only [InnerProductSpace.rankOne_apply, inner_smul_right] at h
  rw [hΩΩ, mul_one, inner_self_eq_zero] at h
  exact sub_eq_zero.1 h

theorem decay_for_all_operators_excludes_excitations
    (Ham : UnboundedOperator H) (hsa : Ham.IsSelfAdjoint)
    (E : SpectralMeasure Ham hsa)
    (xi : ℝ) (hxi : 0 < xi)
    (Omega : H) (hOmega : Ham.IsGroundState Omega)
    (hdecay : ∀ (A B : H →L[ℂ] H) (d : ℝ),
      SpatialSeparation A B d →
      ‖connectedCorrelation A B Omega‖ ≤
        ContinuousLinearMap.opNorm A * ContinuousLinearMap.opNorm B *
        Real.exp (-d / xi)) :
    E.pvm.proj (Set.Ioi 0) = OrthogonalProjection.zero := by
  have hzero : (E.pvm.proj {0}).toClm Omega = Omega :=
    zeroProjection_groundState
      ⟨E.pvm.toBorelPVM, SpectralMeasure.representsBW_toBorelPVM Ham hsa E⟩ hOmega
  have hP : (E.pvm.proj (Set.Ioi 0)).toClm Omega = 0 := by
    have h := congrArg (fun T : H →L[ℂ] H => T Omega) (E.pvm.proj_inter (Set.Ioi 0) {0})
    rw [Set.inter_singleton_eq_empty.2 (lt_irrefl (0 : ℝ)), E.pvm.proj_empty] at h
    change (0 : H) = (E.pvm.proj (Set.Ioi 0)).toClm ((E.pvm.proj {0}).toClm Omega) at h
    rw [hzero] at h
    exact h.symm
  apply OrthogonalProjection.ext_toClm
  ext v
  rw [eq_smul_of_decay_for_all_operators hxi hOmega.norm_eq hdecay v, map_smul, hP, smul_zero]
  simp [OrthogonalProjection.zero]

end Decay

section TwoLevelExample

open Set UnboundedOperator SpectralCorrelationDecay TwoLevel

theorem norm_energy_le (i : Fin 2) : ‖(energy i : ℂ)‖ ≤ 1 := by
  fin_cases i <;> simp [energy]

def twoLevelHam : UnboundedOperator Space := diagGapOperator basis energy 1 norm_energy_le

theorem twoLevelHam_selfAdjoint : twoLevelHam.IsSelfAdjoint :=
  diagGapOperator_isSelfAdjoint basis energy 1 norm_energy_le

def twoLevelMeasure : SpectralMeasure twoLevelHam twoLevelHam_selfAdjoint :=
  diagSpectralMeasure basis energy 1 norm_energy_le

def twoLevelMeasureB : SpectralMeasureB twoLevelHam twoLevelHam_selfAdjoint :=
  ⟨pvm, SpectralMeasure.representsBW_toBorelPVM _ _ twoLevelMeasure⟩

theorem twoLevel_groundState : twoLevelHam.IsGroundState vacuum := by
  refine ⟨trivial, ?_, vacuum_norm⟩
  change diagOnBasis basis (fun i => (energy i : ℂ)) 1 norm_energy_le (basis 0) = 0
  apply basis.repr.injective
  ext j
  rw [diagOnBasis_repr_apply, basis.repr_self, map_zero]
  by_cases hj : j = 0
  · subst hj
    simp [energy]
  · simp [lp.single_apply, hj]

theorem twoLevel_excited : pvm.proj (Ioi 0) measurableSet_Ioi ≠ OrthogonalProjection.zero := by
  intro h
  have h1 : (pvm.proj (Ioi 0) measurableSet_Ioi).toClm excited = excited := by
    change (pvm.proj (Ioi 0) _).toClm (basis 1) = basis 1
    rw [proj_basis, indSymbol_apply_mem (by norm_num [energy]), one_smul]
  rw [h] at h1
  exact excited_ne_zero h1.symm

theorem twoLevel_decay : ∃ D : Set Space, Dense (Submodule.span ℂ D : Set Space) ∧
    ∀ v ∈ D, ∃ C : ℝ, ∀ (τ : ℝ) (hτ : 0 ≤ τ),
      ‖correlation pvm v v τ hτ - inner ℂ v vacuum * inner ℂ vacuum v‖ ≤
        C * Real.exp (-1 * τ) := by
  refine ⟨Set.range basis, Submodule.dense_iff_topologicalClosure_eq_top.2 basis.dense_span, ?_⟩
  have hon := orthonormal_iff_ite.mp basis.orthonormal
  rintro _ ⟨i, rfl⟩
  refine ⟨1, fun τ hτ => ?_⟩
  rw [one_mul, neg_one_mul]
  fin_cases i
  · change ‖correlation pvm vacuum vacuum τ hτ - inner ℂ (basis 0) (basis 0) *
      inner ℂ (basis 0) (basis 0)‖ ≤ _
    rw [correlation_vacuum, hon 0 0]
    simpa using (Real.exp_pos (-τ)).le
  · change ‖correlation pvm excited excited τ hτ - inner ℂ (basis 1) (basis 0) *
      inner ℂ (basis 0) (basis 1)‖ ≤ _
    rw [correlation_excited, hon 1 0, if_neg (by decide), zero_mul, sub_zero, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem twoLevel_massGapB : HasMassGapB twoLevelHam twoLevelHam_selfAdjoint twoLevelMeasureB 1 := by
  obtain ⟨D, hD, h⟩ := twoLevel_decay
  exact time_decay_implies_massGapB _ _ twoLevelMeasureB 1 one_pos vacuum twoLevel_groundState
    twoLevel_excited D hD h

theorem twoLevel_massGap : HasMassGap twoLevelHam twoLevelHam_selfAdjoint twoLevelMeasure 1 := by
  obtain ⟨D, hD, h⟩ := twoLevel_decay
  exact time_decay_implies_spectral_gap _ _ twoLevelMeasure 1 one_pos vacuum twoLevel_groundState
    twoLevel_excited D hD h

end TwoLevelExample

assert_pure_kernel vacuum_and_gap_of_decay
assert_pure_kernel decay_iff_gap
assert_pure_kernel hasGap_of_decay
assert_pure_kernel zeroProjection_groundState
assert_pure_kernel time_decay_implies_massGapB
assert_pure_kernel time_decay_implies_spectral_gap
assert_pure_kernel decay_for_all_operators_excludes_excitations
assert_pure_kernel twoLevel_massGapB
assert_pure_kernel twoLevel_massGap

end PhysProof.TimeDecaySpectralGap
