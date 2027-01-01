import Mathlib.Analysis.SpecialFunctions.Log.Base
import PhysProof.Foundations.Complexity.QMA
import PhysProof.Foundations.InformationThermodynamics.SolarComputeSubstrate
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Metatheory.StatementCoupling

/-! Quantum State Codebook Lower Bound — Any finite 1/2-cover of all pure N-qubit states up to global phase requires at least 0.18*2^N - 2 bits; restricted basis families need only N bits, and physical reachability is not modelled. -/

namespace PhysProof.InformationThermodynamics.QuantumStateCodebookLowerBound

open PhysProof.Complexity.Quantum PhysProof.InformationThermodynamics

def CoversPureStatesUpToPhase (N K : ℕ) (ε : ℝ)
    (code : Fin K → EuclideanSpace ℂ (SourceSpinBasis N)) : Prop :=
  ∀ ψ : EuclideanSpace ℂ (SourceSpinBasis N),
    ‖ψ‖ = 1 →
    ∃ k : Fin K, ∃ θ : ℝ, ‖ψ - Complex.exp ((θ : ℂ) * Complex.I) • code k‖ < ε

private lemma card_sourceSpinBasis (N : ℕ) :
    Fintype.card (SourceSpinBasis N) = 2 ^ N := by
  simp [SourceSpinBasis]

private lemma inner_sq_gt_three_quarters_of_dist_lt_half (N : ℕ)
    (ψ c : EuclideanSpace ℂ (SourceSpinBasis N)) (θ : ℝ)
    (hψ : ‖ψ‖ = 1)
    (hdist : ‖ψ - Complex.exp ((θ : ℂ) * Complex.I) • c‖ < 1 / 2) :
    c ≠ 0 ∧ (3 / 4 : ℝ) * ‖c‖ ^ 2 < ‖@inner ℂ _ _ c ψ‖ ^ 2 := by
  have hc : c ≠ 0 := by
    intro hc0
    subst hc0
    simp only [smul_zero, sub_zero, hψ] at hdist
    norm_num at hdist
  refine ⟨hc, ?_⟩
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hc_ne : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)
  set u : EuclideanSpace ℂ (SourceSpinBasis N) := (‖c‖⁻¹ : ℂ) • c
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ (ne_of_gt hc_pos)]
  have hc_eq : c = (‖c‖ : ℂ) • u := by
    simp [u, smul_smul, mul_inv_cancel₀ hc_ne]
  set a : ℂ := @inner ℂ _ _ u ψ
  set w : ℂ := Complex.exp ((θ : ℂ) * Complex.I) * (‖c‖ : ℂ)
  have hcw : Complex.exp ((θ : ℂ) * Complex.I) • c = w • u := by
    rw [hc_eq, smul_smul]
  have horth : @inner ℂ _ _ (ψ - a • u) ((a - w) • u) = 0 := by
    rw [inner_smul_right, inner_sub_left, inner_smul_left]
    have huu : @inner ℂ _ _ u u = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hu]
      simp
    have hconj : (starRingEnd ℂ) a = @inner ℂ _ _ ψ u := inner_conj_symm ψ u
    rw [huu, hconj]
    ring
  have hdecomp : ψ - w • u = (ψ - a • u) + (a - w) • u := by
    rw [sub_smul]
    abel
  have hpyth : ‖ψ - w • u‖ ^ 2 = ‖ψ - a • u‖ ^ 2 + ‖(a - w) • u‖ ^ 2 := by
    rw [hdecomp, norm_add_sq (𝕜 := ℂ), horth]
    simp
  have hperp_sq : ‖ψ - a • u‖ ^ 2 = 1 - ‖a‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), hψ, norm_smul, hu, mul_one, inner_smul_right]
    have hconj : @inner ℂ _ _ ψ u = (starRingEnd ℂ) a := (inner_conj_symm ψ u).symm
    rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    ring
  have hdist_sq : ‖ψ - w • u‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    rw [← hcw]
    have hnn : 0 ≤ ‖ψ - Complex.exp ((θ : ℂ) * Complex.I) • c‖ := norm_nonneg _
    nlinarith
  have ha_sq : (3 / 4 : ℝ) < ‖a‖ ^ 2 := by
    have hnn : 0 ≤ ‖(a - w) • u‖ ^ 2 := sq_nonneg _
    linarith
  have hinner_c : ‖@inner ℂ _ _ c ψ‖ = ‖c‖ * ‖a‖ := by
    calc ‖@inner ℂ _ _ c ψ‖
        = ‖@inner ℂ _ _ ((‖c‖ : ℂ) • u) ψ‖ := by rw [← hc_eq]
      _ = ‖c‖ * ‖a‖ := by
          rw [inner_smul_left, Complex.conj_ofReal, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (le_of_lt hc_pos)]
  rw [hinner_c, mul_pow]
  have hc_sq_pos : 0 < ‖c‖ ^ 2 := sq_pos_of_pos hc_pos
  nlinarith

private lemma cone_volume_le_ball (N : ℕ)
    (u : EuclideanSpace ℂ (SourceSpinBasis N)) (hu : ‖u‖ = 1) :
    ENNReal.ofReal ((1 / 9 : ℝ) * (9 / 4 : ℝ) ^ (2 ^ N)) *
      MeasureTheory.volume
        {z : EuclideanSpace ℂ (SourceSpinBasis N) |
          z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (SourceSpinBasis N)) 1 ∧
          (3 / 4 : ℝ) * ‖z‖ ^ 2 < ‖@inner ℂ _ _ u z‖ ^ 2} ≤
      MeasureTheory.volume
        (Metric.closedBall (0 : EuclideanSpace ℂ (SourceSpinBasis N)) 1) := by
  let H := EuclideanSpace ℂ (SourceSpinBasis N)
  let T : H →ₗ[ℂ] H :=
    ((3 / 2 : ℂ) • LinearMap.id) - LinearMap.smulRight (innerSL ℂ u).toLinearMap u
  let Tℝ : H →ₗ[ℝ] H := T.restrictScalars ℝ
  let C : Set H :=
    {z : H | z ∈ Metric.closedBall (0 : H) 1 ∧ (3 / 4 : ℝ) * ‖z‖ ^ 2 < ‖@inner ℂ _ _ u z‖ ^ 2}
  have hT_apply : ∀ z : H, T z = (3 / 2 : ℂ) • z - (@inner ℂ _ _ u z) • u := by
    intro z
    simp [T]
  have hsub : Tℝ '' C ⊆ Metric.closedBall (0 : H) 1 := by
    rintro _ ⟨z, ⟨hzB, hzC⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hzB ⊢
    change ‖T z‖ ≤ 1
    have hnorm_sq : ‖T z‖ ^ 2 = (9 / 4 : ℝ) * ‖z‖ ^ 2 - 2 * ‖@inner ℂ _ _ u z‖ ^ 2 := by
      rw [hT_apply z, norm_sub_sq (𝕜 := ℂ), norm_smul, norm_smul, hu, mul_one]
      have h32 : ‖(3 / 2 : ℂ)‖ = (3 / 2 : ℝ) := by norm_num
      rw [h32, inner_smul_left, inner_smul_right]
      have hstar : (starRingEnd ℂ) (3 / 2 : ℂ) = (3 / 2 : ℂ) := by
        rw [map_div₀, map_ofNat, map_ofNat]
      have hconj : @inner ℂ _ _ z u = (starRingEnd ℂ) (@inner ℂ _ _ u z) :=
        (inner_conj_symm z u).symm
      rw [hstar, hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      norm_num
      ring
    have hz_sq : ‖z‖ ^ 2 ≤ 1 := by
      have hnn : 0 ≤ ‖z‖ := norm_nonneg z
      nlinarith
    have hT_sq : ‖T z‖ ^ 2 ≤ 1 := by linarith
    have hT_nn : 0 ≤ ‖T z‖ := norm_nonneg (T z)
    nlinarith
  let s₀ : SourceSpinBasis N := fun _ => 0
  have hfinrank : Module.finrank ℂ H = Fintype.card (SourceSpinBasis N) :=
    finrank_euclideanSpace
  have horth_s₀ : Orthonormal ℂ (({s₀} : Set (SourceSpinBasis N)).domRestrict (fun _ => u)) := by
    refine ⟨fun _ => hu, ?_⟩
    intro i j hij
    exact False.elim (hij (Subtype.ext (i.property.trans j.property.symm)))
  obtain ⟨b, hb⟩ := horth_s₀.exists_orthonormalBasis_extension_of_card_eq hfinrank
  have hb₀ : b s₀ = u := hb s₀ rfl
  let B : Module.Basis (Fin 2 × SourceSpinBasis N) ℝ H := Complex.basisOneI.smulTower b.toBasis
  let d : Fin 2 × SourceSpinBasis N → ℝ := fun p => if p.2 = s₀ then (1 / 2 : ℝ) else 3 / 2
  have hT_basis : ∀ p : Fin 2 × SourceSpinBasis N, Tℝ (B p) = d p • B p := by
    intro p
    change T (B p) = d p • B p
    rw [Module.Basis.smulTower_apply]
    change T (Complex.basisOneI p.1 • b p.2) = d p • (Complex.basisOneI p.1 • b p.2)
    rw [LinearMap.map_smul, hT_apply]
    by_cases hp : p.2 = s₀
    · have hbu : b p.2 = u := by rw [hp, hb₀]
      have huu : @inner ℂ _ _ u u = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hu]
        simp
      rw [hbu, huu, one_smul]
      have hsub_u : (3 / 2 : ℂ) • u - u = ((1 / 2 : ℝ) : ℂ) • u := by
        calc (3 / 2 : ℂ) • u - u = (3 / 2 : ℂ) • u - (1 : ℂ) • u := by rw [one_smul]
          _ = ((3 / 2 : ℂ) - 1) • u := (sub_smul _ _ _).symm
          _ = ((1 / 2 : ℝ) : ℂ) • u := by norm_num
      rw [hsub_u, smul_comm, ← Complex.coe_smul]
      simp [d, hp]
    · have hub : @inner ℂ _ _ u (b p.2) = 0 := by
        rw [← hb₀]
        exact b.orthonormal.2 (Ne.symm hp)
      rw [hub, zero_smul, sub_zero]
      have h32_c : (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by norm_num
      rw [h32_c, smul_comm, ← Complex.coe_smul]
      simp [d, hp]
  have hmat : LinearMap.toMatrix B B Tℝ = Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply, hT_basis j, map_smul, Module.Basis.repr_self,
      smul_apply, smul_eq_mul, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hdet : LinearMap.det Tℝ = (1 / 9 : ℝ) * (9 / 4 : ℝ) ^ (2 ^ N) := by
    rw [← LinearMap.det_toMatrix B Tℝ, hmat, Matrix.det_diagonal]
    have hprod_fin2 :
        (∏ p : Fin 2 × SourceSpinBasis N, d p) =
          ∏ s : SourceSpinBasis N, (if s = s₀ then (1 / 4 : ℝ) else 9 / 4) := by
      rw [Fintype.prod_prod_type]
      simp only [d, Fin.prod_univ_two, ← sq, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun s _ => ?_
      split_ifs <;> norm_num
    rw [hprod_fin2]
    have h9 :
        (9 : ℝ) * (∏ s : SourceSpinBasis N, (if s = s₀ then (1 / 4 : ℝ) else 9 / 4)) =
          (9 / 4 : ℝ) ^ (2 ^ N) := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun s : SourceSpinBasis N => if s = s₀ then (1 / 4 : ℝ) else 9 / 4) (Finset.mem_univ s₀)]
      simp only [↓reduceIte]
      have herase :
          (∏ s ∈ Finset.univ.erase s₀, (if s = s₀ then (1 / 4 : ℝ) else 9 / 4)) =
            ∏ s ∈ Finset.univ.erase s₀, (9 / 4 : ℝ) := by
        refine Finset.prod_congr rfl fun s hs => ?_
        simp [Finset.ne_of_mem_erase hs]
      rw [herase, ← mul_assoc]
      have h94 : (9 : ℝ) * (1 / 4 : ℝ) = (9 / 4 : ℝ) := by norm_num
      rw [h94, Finset.mul_prod_erase Finset.univ (fun _ : SourceSpinBasis N => (9 / 4 : ℝ))
        (Finset.mem_univ s₀), Finset.prod_const, Finset.card_univ, card_sourceSpinBasis]
    linarith
  have hdet_nonneg : 0 ≤ (1 / 9 : ℝ) * (9 / 4 : ℝ) ^ (2 ^ N) := by positivity
  have hdet_abs : |LinearMap.det Tℝ| = (1 / 9 : ℝ) * (9 / 4 : ℝ) ^ (2 ^ N) := by
    rw [hdet, abs_of_nonneg hdet_nonneg]
  calc ENNReal.ofReal ((1 / 9 : ℝ) * (9 / 4 : ℝ) ^ (2 ^ N)) * MeasureTheory.volume C
      = ENNReal.ofReal |LinearMap.det Tℝ| * MeasureTheory.volume C := by rw [hdet_abs]
    _ = MeasureTheory.volume (Tℝ '' C) :=
        (MeasureTheory.Measure.addHaar_image_linearMap MeasureTheory.volume Tℝ C).symm
    _ ≤ MeasureTheory.volume (Metric.closedBall (0 : H) 1) := MeasureTheory.measure_mono hsub

theorem pure_quantum_state_codebook_bits_lower_bound (N K : ℕ)
    (code : Fin K → EuclideanSpace ℂ (SourceSpinBasis N))
    (hcover : CoversPureStatesUpToPhase N K (1 / 2) code) :
    1 ≤ K ∧ ((18 : ℝ) / 100) * (2 : ℝ) ^ N - 2 ≤ Real.logb 2 (K : ℝ) := by
  let H := EuclideanSpace ℂ (SourceSpinBasis N)
  let s₀ : SourceSpinBasis N := fun _ => 0
  have he₀ : ‖EuclideanSpace.single s₀ (1 : ℂ)‖ = 1 := by
    simp [PiLp.norm_single]
  obtain ⟨k₀, _, _⟩ := hcover (EuclideanSpace.single s₀ (1 : ℂ)) he₀
  have hK_pos : 0 < K := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 k₀)
  have h1K : 1 ≤ K := hK_pos
  refine ⟨h1K, ?_⟩
  have hK_ge_one : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast h1K
  have hK_pos_real : (0 : ℝ) < (K : ℝ) := by linarith
  by_cases hN : N ≤ 3
  · have hlog_nonneg : 0 ≤ Real.logb 2 (K : ℝ) :=
      Real.logb_nonneg (by norm_num) hK_ge_one
    have hsmall : ((18 : ℝ) / 100) * (2 : ℝ) ^ N - 2 ≤ 0 := by
      interval_cases N <;> norm_num
    linarith
  · have h4N : 4 ≤ N := Nat.lt_of_not_ge hN
    let B : Set H := Metric.closedBall (0 : H) 1
    let C : Fin K → Set H := fun k =>
      {z : H | z ∈ B ∧ code k ≠ 0 ∧
        (3 / 4 : ℝ) * ‖code k‖ ^ 2 * ‖z‖ ^ 2 < ‖@inner ℂ _ _ (code k) z‖ ^ 2}
    have hB_sub : B \ ({0} : Set H) ⊆ ⋃ k : Fin K, C k := by
      intro z ⟨hzB, hz0⟩
      have hz_ne : z ≠ 0 := by simpa using hz0
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
      set ψ : H := (‖z‖⁻¹ : ℂ) • z
      have hψ : ‖ψ‖ = 1 := by
        simp [ψ, norm_smul, inv_mul_cancel₀ (ne_of_gt hz_pos)]
      obtain ⟨k, θ, hdist⟩ := hcover ψ hψ
      obtain ⟨hck, hinner_ψ⟩ := inner_sq_gt_three_quarters_of_dist_lt_half N ψ (code k) θ hψ hdist
      refine Set.mem_iUnion.mpr ⟨k, hzB, hck, ?_⟩
      have hz_eq : z = (‖z‖ : ℂ) • ψ := by
        have hzne_c : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hz_pos)
        simp [ψ, smul_smul, mul_inv_cancel₀ hzne_c]
      have hinner_z : ‖@inner ℂ _ _ (code k) z‖ = ‖z‖ * ‖@inner ℂ _ _ (code k) ψ‖ := by
        calc ‖@inner ℂ _ _ (code k) z‖
            = ‖@inner ℂ _ _ (code k) ((‖z‖ : ℂ) • ψ)‖ := by rw [← hz_eq]
          _ = ‖z‖ * ‖@inner ℂ _ _ (code k) ψ‖ := by
              rw [inner_smul_right, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (le_of_lt hz_pos)]
      rw [hinner_z, mul_pow]
      have hz_sq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hz_pos
      nlinarith
    let α : ENNReal := ENNReal.ofReal ((1 / 9 : ℝ) * (9 / 4 : ℝ) ^ (2 ^ N))
    have hCk_le : ∀ k : Fin K, α * MeasureTheory.volume (C k) ≤ MeasureTheory.volume B := by
      intro k
      by_cases hck : code k = 0
      · have hCempty : C k = ∅ := by
          ext z
          simp [C, hck]
        simp [hCempty]
      · have hck_pos : 0 < ‖code k‖ := norm_pos_iff.mpr hck
        have hck_sq_pos : 0 < ‖code k‖ ^ 2 := sq_pos_of_pos hck_pos
        set u : H := (‖code k‖⁻¹ : ℂ) • code k
        have hu : ‖u‖ = 1 := by
          simp [u, norm_smul, inv_mul_cancel₀ (ne_of_gt hck_pos)]
        have hCk_eq :
            C k = {z : H | z ∈ B ∧ (3 / 4 : ℝ) * ‖z‖ ^ 2 < ‖@inner ℂ _ _ u z‖ ^ 2} := by
          ext z
          simp only [C, Set.mem_ofPred_eq, hck, ne_eq, not_false_eq_true, true_and]
          have hinner_u : ‖@inner ℂ _ _ u z‖ = ‖code k‖⁻¹ * ‖@inner ℂ _ _ (code k) z‖ := by
            simp [u, inner_smul_left]
          rw [hinner_u, mul_pow, inv_pow]
          constructor
          · intro ⟨hzB, hlt⟩
            refine ⟨hzB, ?_⟩
            have := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hck_sq_pos)
            have hcancel : (‖code k‖ ^ 2)⁻¹ * ((3 / 4 : ℝ) * ‖code k‖ ^ 2 * ‖z‖ ^ 2) =
                (3 / 4 : ℝ) * ‖z‖ ^ 2 := by
              field_simp [ne_of_gt hck_sq_pos]
            linarith
          · intro ⟨hzB, hlt⟩
            refine ⟨hzB, ?_⟩
            have := mul_lt_mul_of_pos_left hlt hck_sq_pos
            have hcancel : ‖code k‖ ^ 2 * ((‖code k‖ ^ 2)⁻¹ * ‖@inner ℂ _ _ (code k) z‖ ^ 2) =
                ‖@inner ℂ _ _ (code k) z‖ ^ 2 := by
              field_simp [ne_of_gt hck_sq_pos]
            linarith
        rw [hCk_eq]
        exact cone_volume_le_ball N u hu
    have hvol_B_eq : MeasureTheory.volume (B \ ({0} : Set H)) = MeasureTheory.volume B :=
      MeasureTheory.measure_sdiff_null (MeasureTheory.measure_singleton (0 : H))
    have hvol_B_le : MeasureTheory.volume B ≤ ∑ k : Fin K, MeasureTheory.volume (C k) := by
      calc MeasureTheory.volume B
          = MeasureTheory.volume (B \ ({0} : Set H)) := hvol_B_eq.symm
        _ ≤ MeasureTheory.volume (⋃ k : Fin K, C k) := MeasureTheory.measure_mono hB_sub
        _ ≤ ∑ k : Fin K, MeasureTheory.volume (C k) :=
            MeasureTheory.measure_iUnion_fintype_le MeasureTheory.volume C
    have hmul_le : α * MeasureTheory.volume B ≤ (K : ENNReal) * MeasureTheory.volume B := by
      calc α * MeasureTheory.volume B
          ≤ α * ∑ k : Fin K, MeasureTheory.volume (C k) :=
            mul_le_mul_of_nonneg_left hvol_B_le bot_le
        _ = ∑ k : Fin K, (α * MeasureTheory.volume (C k)) := Finset.mul_sum _ _ _
        _ ≤ ∑ _k : Fin K, MeasureTheory.volume B :=
            Finset.sum_le_sum fun k _ => hCk_le k
        _ = (K : ENNReal) * MeasureTheory.volume B := by simp
    have hvol_B_ne_zero : MeasureTheory.volume B ≠ 0 := by
      have hopen : MeasureTheory.volume (Metric.ball (0 : H) 1) ≠ 0 :=
        MeasureTheory.Measure.IsOpenPosMeasure.open_pos _ Metric.isOpen_ball
          ⟨0, Metric.mem_ball_self zero_lt_one⟩
      intro hzero
      apply hopen
      exact le_antisymm (hzero ▸ MeasureTheory.measure_mono Metric.ball_subset_closedBall) bot_le
    have hvol_B_ne_top : MeasureTheory.volume B ≠ ⊤ :=
      ne_of_lt MeasureTheory.measure_closedBall_lt_top
    have hα_le_K : α ≤ (K : ENNReal) := by
      have h :=
        mul_le_mul_of_nonneg_right hmul_le (bot_le : (0 : ENNReal) ≤ (MeasureTheory.volume B)⁻¹)
      rwa [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hvol_B_ne_zero hvol_B_ne_top,
        mul_one, mul_one] at h
    have hreal_bound : (1 / 9 : ℝ) * (9 / 4 : ℝ) ^ (2 ^ N) ≤ (K : ℝ) := by
      have hK_eq : (K : ENNReal) = ENNReal.ofReal (K : ℝ) :=
        (ENNReal.ofReal_natCast K).symm
      rw [hK_eq] at hα_le_K
      exact (ENNReal.ofReal_le_ofReal_iff (le_of_lt hK_pos_real)).mp hα_le_K
    have h2N_ge : (16 : ℝ) ≤ (2 : ℝ) ^ N := by
      have hpow : (2 : ℕ) ^ 4 ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) h4N
      have hpow_r : ((2 ^ 4 : ℕ) : ℝ) ≤ ((2 ^ N : ℕ) : ℝ) := by exact_mod_cast hpow
      norm_num at hpow_r
      exact hpow_r
    have hexp_le : ((18 : ℝ) / 100) * (2 : ℝ) ^ N - 2 ≤ (2 : ℝ) ^ N - 4 := by linarith
    have hrpow_le : (2 : ℝ) ^ (((18 : ℝ) / 100) * (2 : ℝ) ^ N - 2) ≤ (K : ℝ) := by
      calc (2 : ℝ) ^ (((18 : ℝ) / 100) * (2 : ℝ) ^ N - 2)
          ≤ (2 : ℝ) ^ ((2 : ℝ) ^ N - 4) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
        _ = (2 : ℝ) ^ ((2 : ℝ) ^ N) / (2 : ℝ) ^ (4 : ℝ) :=
            Real.rpow_sub (by norm_num) _ _
        _ = (2 : ℝ) ^ (2 ^ N) / 16 := by
            have hcast : ((2 ^ N : ℕ) : ℝ) = (2 : ℝ) ^ N := by push_cast; rfl
            rw [← hcast, Real.rpow_natCast]
            norm_num
        _ = (1 / 16 : ℝ) * (2 : ℝ) ^ (2 ^ N) := by ring
        _ ≤ (1 / 9 : ℝ) * (9 / 4 : ℝ) ^ (2 ^ N) := by
            have hbase : (2 : ℝ) ^ (2 ^ N) ≤ (9 / 4 : ℝ) ^ (2 ^ N) :=
              pow_le_pow_left₀ (by norm_num) (by norm_num) _
            have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (2 ^ N) := by positivity
            nlinarith
        _ ≤ (K : ℝ) := hreal_bound
    exact (Real.le_logb_iff_rpow_le (by norm_num) hK_pos_real).mpr hrpow_le

private lemma solar_lt_codebook_bits_pow (n : ℕ) (hn : 280 ≤ n) :
    (sunBekensteinCapacity_bits : ℝ) < ((18 : ℝ) / 100) * (2 : ℝ) ^ n - 2 := by
  have h10_1 : (10 : ℝ) ≤ (10 : ℝ) ^ 81 := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 1 ≤ 81)
    simpa using h
  have hsun_eq : (sunBekensteinCapacity_bits : ℝ) = 36 * (10 : ℝ) ^ 81 := by
    simp only [sunBekensteinCapacity_bits]
    push_cast
    rfl
  have h2_10 : (10 : ℝ) ^ 3 ≤ (2 : ℝ) ^ 10 := by norm_num
  have h2_280 : (10 : ℝ) ^ 3 * (10 : ℝ) ^ 81 ≤ (2 : ℝ) ^ n := by
    calc (10 : ℝ) ^ 3 * (10 : ℝ) ^ 81
        = (10 : ℝ) ^ (3 + 81) := (pow_add (10 : ℝ) 3 81).symm
      _ = ((10 : ℝ) ^ 3) ^ 28 := by rw [← pow_mul]
      _ ≤ ((2 : ℝ) ^ 10) ^ 28 := pow_le_pow_left₀ (by norm_num) h2_10 28
      _ = (2 : ℝ) ^ (10 * 28) := (pow_mul (2 : ℝ) 10 28).symm
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  have h1000 : (10 : ℝ) ^ 3 = 1000 := by norm_num
  rw [h1000] at h2_280
  rw [hsun_eq]
  generalize (10 : ℝ) ^ 81 = x at h10_1 h2_280 ⊢
  generalize (2 : ℝ) ^ n = y at h2_280 ⊢
  linarith

set_option maxRecDepth 4096 in
theorem codebook_lower_bound_solar_comparison_and_controls :
    ((sunBekensteinCapacity_bits : ℝ) < ((18 : ℝ) / 100) * (2 : ℝ) ^ (280 : ℕ) - 2) ∧
    (∀ (K : ℕ) (code : Fin K → EuclideanSpace ℂ (SourceSpinBasis 280)),
      CoversPureStatesUpToPhase 280 K (1 / 2) code →
      (sunBekensteinCapacity_bits : ℝ) < Real.logb 2 (K : ℝ)) ∧
    (∀ N : ℕ, ∃ (K : ℕ) (code : Fin K → EuclideanSpace ℂ (SourceSpinBasis N)),
      CoversPureStatesUpToPhase N K (1 / 2) code) ∧
    (∀ N : ℕ, ∃ code : Fin 1 → EuclideanSpace ℂ (SourceSpinBasis N),
      CoversPureStatesUpToPhase N 1 2 code) ∧
    (∀ N : ℕ, ∃ code : Fin (2 ^ N) → EuclideanSpace ℂ (SourceSpinBasis N),
      ∀ s : SourceSpinBasis N,
        ∃ k : Fin (2 ^ N), ∃ θ : ℝ,
          ‖(EuclideanSpace.single s (1 : ℂ)) -
            Complex.exp ((θ : ℂ) * Complex.I) • code k‖ < 1 / 2) ∧
    (Real.logb 2 (((2 ^ (280 : ℕ) : ℕ) : ℝ)) = 280 ∧
      (280 : ℝ) < (sunBekensteinCapacity_bits : ℝ)) := by
  have h1 : (sunBekensteinCapacity_bits : ℝ) < ((18 : ℝ) / 100) * (2 : ℝ) ^ (280 : ℕ) - 2 :=
    solar_lt_codebook_bits_pow 280 le_rfl
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩
  · intro K code hcover
    exact lt_of_lt_of_le h1 (pure_quantum_state_codebook_bits_lower_bound 280 K code hcover).2
  · intro N
    let H := EuclideanSpace ℂ (SourceSpinBasis N)
    have hcomp : IsCompact (Metric.sphere (0 : H) 1) := isCompact_sphere (0 : H) 1
    have hcov :
        Metric.sphere (0 : H) 1 ⊆ ⋃ x ∈ Metric.sphere (0 : H) 1, Metric.ball x (1 / 2) := by
      intro x hx
      exact Set.mem_biUnion hx (Metric.mem_ball_self (by norm_num))
    obtain ⟨s, _, hfin, hs⟩ :=
      hcomp.elim_finite_subcover_image (fun x _ => Metric.isOpen_ball (x := x) (ε := 1 / 2)) hcov
    let t : Finset H := hfin.toFinset
    refine ⟨t.card, fun k => ((t.equivFin).symm k : H), ?_⟩
    intro ψ hψ
    have hmem : ψ ∈ Metric.sphere (0 : H) 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hψ
    obtain ⟨x, hx, hball⟩ := Set.mem_iUnion₂.mp (hs hmem)
    have hxt : x ∈ t := hfin.mem_toFinset.mpr hx
    refine ⟨t.equivFin ⟨x, hxt⟩, 0, ?_⟩
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul,
      Equiv.symm_apply_apply]
    simpa [Metric.mem_ball, dist_eq_norm] using hball
  · intro N
    refine ⟨fun _ => 0, ?_⟩
    intro ψ hψ
    refine ⟨0, 0, ?_⟩
    simp [hψ]
  · intro N
    let e : SourceSpinBasis N ≃ Fin (2 ^ N) := Fintype.equivFinOfCardEq (card_sourceSpinBasis N)
    refine ⟨fun k => EuclideanSpace.single (e.symm k) (1 : ℂ), ?_⟩
    intro s
    refine ⟨e s, 0, ?_⟩
    simp
  · constructor
    · rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    · have h10_1 : (10 : ℝ) ≤ (10 : ℝ) ^ 81 := by
        have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 1 ≤ 81)
        simpa using h
      have hsun_eq : (sunBekensteinCapacity_bits : ℝ) = 36 * (10 : ℝ) ^ 81 := by
        simp only [sunBekensteinCapacity_bits]
        push_cast
        rfl
      rw [hsun_eq]
      generalize (10 : ℝ) ^ 81 = x at h10_1 ⊢
      linarith

assert_no_sorry pure_quantum_state_codebook_bits_lower_bound
assert_no_sorry codebook_lower_bound_solar_comparison_and_controls
assert_pure_kernel pure_quantum_state_codebook_bits_lower_bound
assert_pure_kernel codebook_lower_bound_solar_comparison_and_controls
assert_statement_coupled pure_quantum_state_codebook_bits_lower_bound
  [CoversPureStatesUpToPhase, SourceSpinBasis, Real.logb]
assert_statement_coupled codebook_lower_bound_solar_comparison_and_controls
  [CoversPureStatesUpToPhase, sunBekensteinCapacity_bits, SourceSpinBasis, Real.logb]

end PhysProof.InformationThermodynamics.QuantumStateCodebookLowerBound
