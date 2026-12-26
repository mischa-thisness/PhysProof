import PhysProof.QuantumInfo.ChannelAdjoint
import PhysProof.QuantumInfo.SSA
import PhysProof.QuantumInfo.TraceDistance
import PhysProof.QuantumInfo.Qubit
import PhysProof.ThirdParty.DeepMind.PaperLib.InformationTheory.QuantumEntropy.Gibbs
import PhysProof.ThirdParty.DeepMind.PaperLib.Analysis.Matrix.SpectralFunction
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import PhysProof.Util.AssertPureKernel

/-! Petz Recovery — A channel loses no relative entropy between two states exactly when the Petz map recovers the first; the loss is at least -2 log of the best root fidelity of the rotated Petz maps. Finite, full rank. -/

set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

noncomputable section

open Complex Filter Topology
open scoped BigOperators ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder RealInnerProductSpace

namespace PhysProof.QuantumInfo.PetzRecovery

open PhysProof.QuantumInfo.ChannelAdjoint

universe u

section ChannelAdjointAndKadisonSchwarz

variable {m n : Type u} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

theorem cptp_isPositiveMap (T : CPTPMap m n) : IsPositiveMap T.map :=
  fun _ hX => T.pos hX

theorem cptp_isTracePreservingMap (T : CPTPMap m n) : MatrixMap.IsTracePreserving T.map :=
  T.TP

theorem adjointMap_eq_of_kraus {ι : Type*} [Fintype ι] (T : CPTPMap m n)
    (K : ι → Matrix n m ℂ) (hK : T.map = MatrixMap.of_kraus K K) (Y : Matrix n n ℂ) :
    adjointMap T.map Y = ∑ r : ι, (K r)ᴴ * Y * K r := by
  ext i j
  rw [adjointMap_apply, hK, MatrixMap.of_kraus_apply, Matrix.mul_sum, Matrix.trace_sum,
    Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hcyc : (Y * (K r * Matrix.single j i (1 : ℂ) * (K r)ᴴ)).trace =
      ((K r)ᴴ * Y * K r * Matrix.single j i (1 : ℂ)).trace := by
    calc (Y * (K r * Matrix.single j i (1 : ℂ) * (K r)ᴴ)).trace
        = ((Y * K r * Matrix.single j i (1 : ℂ)) * (K r)ᴴ).trace := by
          congr 1; simp only [Matrix.mul_assoc]
      _ = ((K r)ᴴ * (Y * K r * Matrix.single j i (1 : ℂ))).trace := Matrix.trace_mul_comm _ _
      _ = ((K r)ᴴ * Y * K r * Matrix.single j i (1 : ℂ)).trace := by
          congr 1; simp only [Matrix.mul_assoc]
  rw [hcyc]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro k _ hki
    exact Finset.sum_eq_zero fun l _ => by simp [Ne.symm hki]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem exists_kraus_cptp (T : CPTPMap m n) :
    ∃ K : (n × m) → Matrix n m ℂ,
      T.map = MatrixMap.of_kraus K K ∧ ∑ r : n × m, (K r)ᴴ * K r = 1 := by
  obtain ⟨K, hK⟩ := MatrixMap.exists_kraus T.map T.cp
  refine ⟨K, hK, ?_⟩
  have h1 := adjointMap_one (cptp_isTracePreservingMap T)
  rw [adjointMap_eq_of_kraus T K hK 1] at h1
  simpa only [Matrix.mul_one] using h1

theorem adjointMap_conjTranspose (T : CPTPMap m n) (Y : Matrix n n ℂ) :
    (adjointMap T.map Y)ᴴ = adjointMap T.map Yᴴ := by
  obtain ⟨K, hK, _⟩ := exists_kraus_cptp T
  rw [adjointMap_eq_of_kraus T K hK Y, adjointMap_eq_of_kraus T K hK Yᴴ,
    Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

private lemma sum_re_star_mul_eq_norm_sq {α : Type*} [Fintype α] (v : α → ℂ) :
    (∑ a : α, RCLike.re (star (v a) * v a)) = ∑ a : α, ‖v a‖ ^ 2 :=
  Finset.sum_congr rfl fun a _ => by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, RCLike.re_eq_complex_re,
      Complex.ofReal_re]

theorem adjointMap_kadison_schwarz (T : CPTPMap m n) (Y : Matrix n n ℂ) :
    (adjointMap T.map (Yᴴ * Y) -
      (adjointMap T.map Y)ᴴ * adjointMap T.map Y).PosSemidef := by
  obtain ⟨K, hK, hsum⟩ := exists_kraus_cptp T
  let ΦY : Matrix m m ℂ := adjointMap T.map Y
  have hHerm : (adjointMap T.map (Yᴴ * Y) - ΦYᴴ * ΦY).IsHermitian := by
    have h1 : (adjointMap T.map (Yᴴ * Y)).IsHermitian := by
      rw [Matrix.IsHermitian, adjointMap_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    have h2 : (ΦYᴴ * ΦY).IsHermitian :=
      (Matrix.posSemidef_conjTranspose_mul_self ΦY).isHermitian
    exact h1.sub h2
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun x => ?_⟩
  rw [RCLike.nonneg_iff]
  refine ⟨?_, hHerm.im_star_dotProduct_mulVec_self x⟩
  let y : m → ℂ := ΦY *ᵥ x
  have hquad_rhs : RCLike.re (star x ⬝ᵥ (ΦYᴴ * ΦY) *ᵥ x) = ∑ i : m, ‖y i‖ ^ 2 := by
    have h1 : star x ⬝ᵥ (ΦYᴴ * ΦY) *ᵥ x = star y ⬝ᵥ y := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    rw [h1]
    simp only [dotProduct, Pi.star_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, RCLike.re_eq_complex_re,
      Complex.ofReal_re]
  have hquad_lhs : RCLike.re (star x ⬝ᵥ (adjointMap T.map (Yᴴ * Y)) *ᵥ x) =
      ∑ r : n × m, ∑ j : n, ‖((Y * K r) *ᵥ x) j‖ ^ 2 := by
    rw [adjointMap_eq_of_kraus T K hK (Yᴴ * Y)]
    simp only [Matrix.sum_mulVec, dotProduct_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h1 : star x ⬝ᵥ ((K r)ᴴ * (Yᴴ * Y) * K r) *ᵥ x =
        star ((Y * K r) *ᵥ x) ⬝ᵥ ((Y * K r) *ᵥ x) := by
      have ha : (K r)ᴴ * (Yᴴ * Y) * K r = (Y * K r)ᴴ * (Y * K r) := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [ha, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    rw [h1]
    simp only [dotProduct, Pi.star_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, RCLike.re_eq_complex_re,
      Complex.ofReal_re]
  have hy_norm : ∑ r : n × m, ∑ j : n, ‖(K r *ᵥ y) j‖ ^ 2 = ∑ i : m, ‖y i‖ ^ 2 := by
    have h1 : ∑ r : n × m, star (K r *ᵥ y) ⬝ᵥ (K r *ᵥ y) = star y ⬝ᵥ y := by
      have hterm : ∀ r : n × m, star (K r *ᵥ y) ⬝ᵥ (K r *ᵥ y) =
          star y ⬝ᵥ ((K r)ᴴ * K r) *ᵥ y := fun r => by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      simp_rw [hterm, ← dotProduct_sum, ← Matrix.sum_mulVec, hsum, Matrix.one_mulVec]
    have hre := congrArg RCLike.re h1
    simp only [dotProduct, Pi.star_apply, map_sum] at hre
    rw [← sum_re_star_mul_eq_norm_sq y]
    exact (Finset.sum_congr rfl fun r _ => (sum_re_star_mul_eq_norm_sq (K r *ᵥ y)).symm).trans hre
  have hinner_eq : (∑ i : m, ‖y i‖ ^ 2 : ℝ) =
      RCLike.re (∑ r : n × m, ∑ j : n, star ((K r *ᵥ y) j) * ((Y * K r) *ᵥ x) j) := by
    have h1 : star y ⬝ᵥ (ΦY *ᵥ x) =
        ∑ r : n × m, star (K r *ᵥ y) ⬝ᵥ ((Y * K r) *ᵥ x) := by
      simp only [ΦY, adjointMap_eq_of_kraus T K hK Y, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      symm
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hre := congrArg RCLike.re h1
    have hlhs : RCLike.re (star y ⬝ᵥ (ΦY *ᵥ x)) = ∑ i : m, ‖y i‖ ^ 2 := by
      change RCLike.re (star y ⬝ᵥ y) = _
      simp only [dotProduct, Pi.star_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, RCLike.re_eq_complex_re,
        Complex.ofReal_re]
    rw [← hlhs, hre]
    rfl
  have hcs : (∑ i : m, ‖y i‖ ^ 2) ^ 2 ≤
      (∑ i : m, ‖y i‖ ^ 2) * (∑ r : n × m, ∑ j : n, ‖((Y * K r) *ᵥ x) j‖ ^ 2) := by
    let u : (n × m) × n → ℝ := fun p => ‖(K p.1 *ᵥ y) p.2‖
    let v : (n × m) × n → ℝ := fun p => ‖((Y * K p.1) *ᵥ x) p.2‖
    have hle1 : ∑ i : m, ‖y i‖ ^ 2 ≤ ∑ p : (n × m) × n, u p * v p := by
      rw [hinner_eq]
      calc RCLike.re (∑ r : n × m, ∑ j : n, star ((K r *ᵥ y) j) * ((Y * K r) *ᵥ x) j)
          ≤ ‖∑ r : n × m, ∑ j : n, star ((K r *ᵥ y) j) * ((Y * K r) *ᵥ x) j‖ :=
            RCLike.re_le_norm _
        _ ≤ ∑ r : n × m, ‖∑ j : n, star ((K r *ᵥ y) j) * ((Y * K r) *ᵥ x) j‖ := norm_sum_le _ _
        _ ≤ ∑ r : n × m, ∑ j : n, ‖star ((K r *ᵥ y) j) * ((Y * K r) *ᵥ x) j‖ :=
            Finset.sum_le_sum fun r _ => norm_sum_le _ _
        _ = ∑ r : n × m, ∑ j : n, u (r, j) * v (r, j) := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
            simp [u, v]
        _ = ∑ p : (n × m) × n, u p * v p :=
            (Fintype.sum_prod_type (fun p : (n × m) × n => u p * v p)).symm
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ((n × m) × n)) u v
    have hu2 : ∑ p : (n × m) × n, u p ^ 2 = ∑ i : m, ‖y i‖ ^ 2 := by
      rw [Fintype.sum_prod_type]; exact hy_norm
    have hv2 : ∑ p : (n × m) × n, v p ^ 2 = ∑ r : n × m, ∑ j : n, ‖((Y * K r) *ᵥ x) j‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
    have hnn : 0 ≤ ∑ i : m, ‖y i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq1 := pow_le_pow_left₀ hnn hle1 2
    rw [hu2, hv2] at hcs2
    exact hsq1.trans hcs2
  have hmain : ∑ i : m, ‖y i‖ ^ 2 ≤ ∑ r : n × m, ∑ j : n, ‖((Y * K r) *ᵥ x) j‖ ^ 2 := by
    have hnn_y : 0 ≤ ∑ i : m, ‖y i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn_rhs : 0 ≤ ∑ r : n × m, ∑ j : n, ‖((Y * K r) *ᵥ x) j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rcases hnn_y.eq_or_lt with hy0 | hypos
    · rw [← hy0]; exact hnn_rhs
    · nlinarith
  rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, hquad_lhs, hquad_rhs]
  linarith

theorem adjointMap_kadison_schwarz_right (T : CPTPMap m n) (Y : Matrix n n ℂ) :
    (adjointMap T.map (Y * Yᴴ) -
      adjointMap T.map Y * (adjointMap T.map Y)ᴴ).PosSemidef := by
  have h := adjointMap_kadison_schwarz T Yᴴ
  rw [Matrix.conjTranspose_conjTranspose, ← adjointMap_conjTranspose T Y,
    Matrix.conjTranspose_conjTranspose] at h
  exact h

end ChannelAdjointAndKadisonSchwarz

section RotatedPetzChannel

variable {m n : Type u} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

def rotatedPetzMap (T : CPTPMap m n) {σ : MState m}
    (hσ : σ.m.PosDef) (hTσ : (T σ).m.PosDef) (t : ℝ) : MatrixMap n m ℂ where
  toFun Y :=
    posDefCpow hσ (((1 : ℂ) + Complex.I * (t : ℂ)) / 2) *
      adjointMap T.map
        (posDefCpow hTσ (-((1 : ℂ) + Complex.I * (t : ℂ)) / 2) * Y *
          posDefCpow hTσ (-((1 : ℂ) - Complex.I * (t : ℂ)) / 2)) *
      posDefCpow hσ (((1 : ℂ) - Complex.I * (t : ℂ)) / 2)
  map_add' Y₁ Y₂ := by
    simp only [Matrix.mul_add, Matrix.add_mul, map_add]
  map_smul' c Y := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, map_smul, RingHom.id_apply]

def petzRecoveryMap (T : CPTPMap m n) {σ : MState m}
    (hσ : σ.m.PosDef) (hTσ : (T σ).m.PosDef) : MatrixMap n m ℂ :=
  rotatedPetzMap T hσ hTσ 0

theorem rotatedPetzMap_eq_of_kraus {ι : Type*} [Fintype ι] (T : CPTPMap m n)
    {σ : MState m} (hσ : σ.m.PosDef) (hTσ : (T σ).m.PosDef) (t : ℝ)
    (K : ι → Matrix n m ℂ) (hK : T.map = MatrixMap.of_kraus K K) :
    let R : ι → Matrix m n ℂ := fun r =>
      posDefCpow hσ (((1 : ℂ) + Complex.I * (t : ℂ)) / 2) * (K r)ᴴ *
        posDefCpow hTσ (-((1 : ℂ) + Complex.I * (t : ℂ)) / 2)
    rotatedPetzMap T hσ hTσ t = MatrixMap.of_kraus R R ∧
    ∑ r : ι, (R r)ᴴ * R r = 1 := by
  intro R
  have hstar_plus : star (((1 : ℂ) + Complex.I * (t : ℂ)) / 2) =
      ((1 : ℂ) - Complex.I * (t : ℂ)) / 2 := by
    simp only [Complex.star_def, map_div₀, map_add, map_mul, map_one, map_ofNat,
      Complex.conj_I, Complex.conj_ofReal]
    ring
  have hstar_neg : star (-((1 : ℂ) + Complex.I * (t : ℂ)) / 2) =
      -((1 : ℂ) - Complex.I * (t : ℂ)) / 2 := by
    simp only [Complex.star_def, map_div₀, map_neg, map_add, map_mul, map_one, map_ofNat,
      Complex.conj_I, Complex.conj_ofReal]
    ring
  have hR_adj : ∀ r : ι, (R r)ᴴ =
      posDefCpow hTσ (-((1 : ℂ) - Complex.I * (t : ℂ)) / 2) * K r *
        posDefCpow hσ (((1 : ℂ) - Complex.I * (t : ℂ)) / 2) := fun r => by
    simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      conjTranspose_posDefCpow, hstar_plus, hstar_neg, Matrix.mul_assoc]
  constructor
  · apply LinearMap.ext
    intro Y
    simp only [rotatedPetzMap, LinearMap.coe_mk, AddHom.coe_mk, MatrixMap.of_kraus_apply,
      adjointMap_eq_of_kraus T K hK, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hR_adj r]
    simp only [R, Matrix.mul_assoc]
  · have hsum_mid : ∑ r : ι, (R r)ᴴ * R r =
        posDefCpow hTσ (-((1 : ℂ) - Complex.I * (t : ℂ)) / 2) * (T σ).m *
          posDefCpow hTσ (-((1 : ℂ) + Complex.I * (t : ℂ)) / 2) := by
      have hterm : ∀ r : ι, (R r)ᴴ * R r =
          posDefCpow hTσ (-((1 : ℂ) - Complex.I * (t : ℂ)) / 2) *
            (K r * σ.m * (K r)ᴴ) *
            posDefCpow hTσ (-((1 : ℂ) + Complex.I * (t : ℂ)) / 2) := fun r => by
        rw [hR_adj r]
        have hσ_mul : posDefCpow hσ (((1 : ℂ) - Complex.I * (t : ℂ)) / 2) *
            posDefCpow hσ (((1 : ℂ) + Complex.I * (t : ℂ)) / 2) = σ.m := by
          rw [← posDefCpow_add hσ,
            show ((1 : ℂ) - Complex.I * (t : ℂ)) / 2 + ((1 : ℂ) + Complex.I * (t : ℂ)) / 2 = 1 by
              ring,
            posDefCpow_one hσ]
        calc posDefCpow hTσ (-((1 : ℂ) - Complex.I * (t : ℂ)) / 2) * K r *
              posDefCpow hσ (((1 : ℂ) - Complex.I * (t : ℂ)) / 2) *
              (posDefCpow hσ (((1 : ℂ) + Complex.I * (t : ℂ)) / 2) * (K r)ᴴ *
                posDefCpow hTσ (-((1 : ℂ) + Complex.I * (t : ℂ)) / 2))
            = posDefCpow hTσ (-((1 : ℂ) - Complex.I * (t : ℂ)) / 2) * K r *
                (posDefCpow hσ (((1 : ℂ) - Complex.I * (t : ℂ)) / 2) *
                  posDefCpow hσ (((1 : ℂ) + Complex.I * (t : ℂ)) / 2)) *
                (K r)ᴴ * posDefCpow hTσ (-((1 : ℂ) + Complex.I * (t : ℂ)) / 2) := by
              simp only [Matrix.mul_assoc]
          _ = posDefCpow hTσ (-((1 : ℂ) - Complex.I * (t : ℂ)) / 2) * (K r * σ.m * (K r)ᴴ) *
                posDefCpow hTσ (-((1 : ℂ) + Complex.I * (t : ℂ)) / 2) := by
              rw [hσ_mul]; simp only [Matrix.mul_assoc]
      simp_rw [hterm]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum]
      have hTσ_eq : ∑ r : ι, K r * σ.m * (K r)ᴴ = (T σ).m := by
        change MatrixMap.of_kraus K K σ.m = T.map σ.m
        rw [hK]
      rw [hTσ_eq]
    rw [hsum_mid]
    conv_lhs => arg 1; arg 2; rw [← posDefCpow_one hTσ]
    rw [← posDefCpow_add hTσ, ← posDefCpow_add hTσ,
      show -((1 : ℂ) - Complex.I * (t : ℂ)) / 2 + 1 + -((1 : ℂ) + Complex.I * (t : ℂ)) / 2 = 0 by
        ring,
      posDefCpow_zero hTσ]

def rotatedPetzCPTP (T : CPTPMap m n) {σ : MState m}
    (hσ : σ.m.PosDef) (hTσ : (T σ).m.PosDef) (t : ℝ) : CPTPMap n m where
  map := rotatedPetzMap T hσ hTσ t
  cp := by
    obtain ⟨K, hK, _⟩ := exists_kraus_cptp T
    obtain ⟨hR, _⟩ := rotatedPetzMap_eq_of_kraus T hσ hTσ t K hK
    rw [hR]
    exact MatrixMap.of_kraus_isCompletelyPositive _
  TP := by
    obtain ⟨K, hK, _⟩ := exists_kraus_cptp T
    obtain ⟨hR, hsum⟩ := rotatedPetzMap_eq_of_kraus T hσ hTσ t K hK
    rw [hR]
    exact MatrixMap.IsTracePreserving.of_kraus_isTracePreserving _ _ hsum

def petzRecoveryCPTP (T : CPTPMap m n) {σ : MState m}
    (hσ : σ.m.PosDef) (hTσ : (T σ).m.PosDef) : CPTPMap n m :=
  rotatedPetzCPTP T hσ hTσ 0

theorem rotatedPetzCPTP_recover_reference (T : CPTPMap m n) {σ : MState m}
    (hσ : σ.m.PosDef) (hTσ : (T σ).m.PosDef) (t : ℝ) :
    rotatedPetzCPTP T hσ hTσ t (T σ) = σ := by
  apply MState.ext_m
  change rotatedPetzMap T hσ hTσ t (T σ).m = σ.m
  simp only [rotatedPetzMap, LinearMap.coe_mk, AddHom.coe_mk]
  have hmid : posDefCpow hTσ (-((1 : ℂ) + Complex.I * (t : ℂ)) / 2) * (T σ).m *
      posDefCpow hTσ (-((1 : ℂ) - Complex.I * (t : ℂ)) / 2) = 1 := by
    conv_lhs => arg 1; arg 2; rw [← posDefCpow_one hTσ]
    rw [← posDefCpow_add hTσ, ← posDefCpow_add hTσ,
      show -((1 : ℂ) + Complex.I * (t : ℂ)) / 2 + 1 + -((1 : ℂ) - Complex.I * (t : ℂ)) / 2 = 0 by
        ring,
      posDefCpow_zero hTσ]
  rw [hmid, adjointMap_one (cptp_isTracePreservingMap T), Matrix.mul_one, ← posDefCpow_add hσ,
    show ((1 : ℂ) + Complex.I * (t : ℂ)) / 2 + ((1 : ℂ) - Complex.I * (t : ℂ)) / 2 = 1 by ring,
    posDefCpow_one hσ]

theorem petzRecoveryCPTP_recover_reference (T : CPTPMap m n) {σ : MState m}
    (hσ : σ.m.PosDef) (hTσ : (T σ).m.PosDef) :
    petzRecoveryCPTP T hσ hTσ (T σ) = σ :=
  rotatedPetzCPTP_recover_reference T hσ hTσ 0

theorem rotatedPetzCPTP_eq_unitary_conj (T : CPTPMap m n) {σ : MState m}
    (hσ : σ.m.PosDef) (hTσ : (T σ).m.PosDef) (t : ℝ) (τ : MState n) :
    let U_in : 𝐔[m] := ⟨posDefCpow hσ (Complex.I * ((t / 2 : ℝ) : ℂ)),
      posDefCpow_I_mul_mem_unitaryGroup hσ (t / 2)⟩
    let U_out : 𝐔[n] := ⟨posDefCpow hTσ (Complex.I * ((-t / 2 : ℝ) : ℂ)),
      posDefCpow_I_mul_mem_unitaryGroup hTσ (-t / 2)⟩
    rotatedPetzCPTP T hσ hTσ t τ = (petzRecoveryCPTP T hσ hTσ (τ.U_conj U_out)).U_conj U_in := by
  intro U_in U_out
  apply MState.ext_m
  change rotatedPetzMap T hσ hTσ t τ.m =
    U_in.val * rotatedPetzMap T hσ hTσ 0 (U_out.val * τ.m * U_out.valᴴ) * U_in.valᴴ
  have hU_in_adj : U_in.valᴴ = posDefCpow hσ (-Complex.I * ((t / 2 : ℝ) : ℂ)) := by
    simp only [U_in, conjTranspose_posDefCpow]
    congr 1
    simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hU_out_adj : U_out.valᴴ = posDefCpow hTσ (Complex.I * ((t / 2 : ℝ) : ℂ)) := by
    simp only [U_out, conjTranspose_posDefCpow]
    congr 1
    simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  simp only [rotatedPetzMap, LinearMap.coe_mk, AddHom.coe_mk, Complex.ofReal_zero, mul_zero,
    add_zero, sub_zero, hU_in_adj, hU_out_adj]
  have hL : U_in.val * posDefCpow hσ ((1 : ℂ) / 2) = posDefCpow hσ (((1 : ℂ) + Complex.I * (t : ℂ)) / 2) := by
    dsimp only [U_in]
    rw [← posDefCpow_add hσ]
    congr 1
    push_cast
    ring
  have hR : posDefCpow hσ ((1 : ℂ) / 2) * posDefCpow hσ (-Complex.I * ((t / 2 : ℝ) : ℂ)) =
      posDefCpow hσ (((1 : ℂ) - Complex.I * (t : ℂ)) / 2) := by
    rw [← posDefCpow_add hσ]
    congr 1
    push_cast
    ring
  have hML : posDefCpow hTσ (-(1 : ℂ) / 2) * U_out.val =
      posDefCpow hTσ (-((1 : ℂ) + Complex.I * (t : ℂ)) / 2) := by
    dsimp only [U_out]
    rw [← posDefCpow_add hTσ]
    congr 1
    push_cast
    ring
  have hMR : posDefCpow hTσ (Complex.I * ((t / 2 : ℝ) : ℂ)) * posDefCpow hTσ (-(1 : ℂ) / 2) =
      posDefCpow hTσ (-((1 : ℂ) - Complex.I * (t : ℂ)) / 2) := by
    rw [← posDefCpow_add hTσ]
    congr 1
    push_cast
    ring
  calc posDefCpow hσ (((1 : ℂ) + Complex.I * (t : ℂ)) / 2) *
        adjointMap T.map
          (posDefCpow hTσ (-((1 : ℂ) + Complex.I * (t : ℂ)) / 2) * τ.m *
            posDefCpow hTσ (-((1 : ℂ) - Complex.I * (t : ℂ)) / 2)) *
        posDefCpow hσ (((1 : ℂ) - Complex.I * (t : ℂ)) / 2)
      = (U_in.val * posDefCpow hσ ((1 : ℂ) / 2)) *
          adjointMap T.map
            ((posDefCpow hTσ (-(1 : ℂ) / 2) * U_out.val) * τ.m *
              (posDefCpow hTσ (Complex.I * ((t / 2 : ℝ) : ℂ)) * posDefCpow hTσ (-(1 : ℂ) / 2))) *
          (posDefCpow hσ ((1 : ℂ) / 2) * posDefCpow hσ (-Complex.I * ((t / 2 : ℝ) : ℂ))) := by
        rw [hL, hR, hML, hMR]
    _ = U_in.val *
          (posDefCpow hσ ((1 : ℂ) / 2) *
            adjointMap T.map
              (posDefCpow hTσ (-(1 : ℂ) / 2) * (U_out.val * τ.m * posDefCpow hTσ (Complex.I * ((t / 2 : ℝ) : ℂ))) *
                posDefCpow hTσ (-(1 : ℂ) / 2)) *
            posDefCpow hσ ((1 : ℂ) / 2)) *
          posDefCpow hσ (-Complex.I * ((t / 2 : ℝ) : ℂ)) := by
        simp only [Matrix.mul_assoc]

def twirledPetzCPTP {ι : Type*} [Fintype ι] (T : CPTPMap m n) {σ : MState m}
    (hσ : σ.m.PosDef) (hTσ : (T σ).m.PosDef)
    (w : ProbDistribution ι) (θ : ι → ℝ) : CPTPMap n m where
  map := ∑ i : ι, ((w i : ℝ) : ℂ) • rotatedPetzMap T hσ hTσ (θ i)
  cp := by
    obtain ⟨K, hK, _⟩ := exists_kraus_cptp T
    let R : (ι × (n × m)) → Matrix m n ℂ := fun p =>
      ((Real.sqrt (w p.1 : ℝ) : ℝ) : ℂ) •
        (posDefCpow hσ (((1 : ℂ) + Complex.I * (θ p.1 : ℂ)) / 2) * (K p.2)ᴴ *
          posDefCpow hTσ (-((1 : ℂ) + Complex.I * (θ p.1 : ℂ)) / 2))
    have heq : (∑ i : ι, ((w i : ℝ) : ℂ) • rotatedPetzMap T hσ hTσ (θ i)) =
        MatrixMap.of_kraus R R := by
      apply LinearMap.ext
      intro Y
      rw [LinearMap.sum_apply, MatrixMap.of_kraus_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.smul_apply, (rotatedPetzMap_eq_of_kraus T hσ hTσ (θ i) K hK).1,
        MatrixMap.of_kraus_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [R, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (w i).2.1]
    rw [heq]
    exact MatrixMap.of_kraus_isCompletelyPositive R
  TP X := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul]
    have htp : ∀ i : ι, (rotatedPetzMap T hσ hTσ (θ i) X).trace = X.trace :=
      fun i => (rotatedPetzCPTP T hσ hTσ (θ i)).TP X
    simp_rw [htp, ← Finset.sum_mul]
    have hw : (∑ i : ι, ((w i : ℝ) : ℂ)) = 1 := by exact_mod_cast w.normalized
    rw [hw, one_mul]

theorem twirledPetzCPTP_recover_reference {ι : Type*} [Fintype ι] (T : CPTPMap m n)
    {σ : MState m} (hσ : σ.m.PosDef) (hTσ : (T σ).m.PosDef)
    (w : ProbDistribution ι) (θ : ι → ℝ) :
    twirledPetzCPTP T hσ hTσ w θ (T σ) = σ := by
  apply MState.ext_m
  change (∑ i : ι, ((w i : ℝ) : ℂ) • rotatedPetzMap T hσ hTσ (θ i)) (T σ).m = σ.m
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]
  have hrec : ∀ i : ι, rotatedPetzMap T hσ hTσ (θ i) (T σ).m = σ.m :=
    fun i => congrArg MState.m (rotatedPetzCPTP_recover_reference T hσ hTσ (θ i))
  simp_rw [hrec, ← Finset.sum_smul]
  have hw : (∑ i : ι, ((w i : ℝ) : ℂ)) = 1 := by exact_mod_cast w.normalized
  rw [hw, one_smul]

end RotatedPetzChannel

section ExactPetzRecovery

variable {m n : Type u} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private def hsInner (A B : Matrix m m ℂ) : ℂ := (Aᴴ * B).trace

private def modOp {σ ρ : Matrix m m ℂ} (hρ : ρ.PosDef) (A : Matrix m m ℂ) : Matrix m m ℂ :=
  σ * A * posDefCpow hρ (-1 : ℂ)

private def modBasis {σ ρ : Matrix m m ℂ} (hσ : σ.PosDef) (hρ : ρ.PosDef) (i j : m) :
    Matrix m m ℂ :=
  Matrix.vecMulVec (hσ.isHermitian.eigenvectorBasis i).ofLp
    (star (hρ.isHermitian.eigenvectorBasis j).ofLp)

private def modRes {σ ρ : Matrix m m ℂ} (hσ : σ.PosDef) (hρ : ρ.PosDef) (s : ℝ)
    (A : Matrix m m ℂ) : Matrix m m ℂ :=
  ∑ i : m, ∑ j : m,
    (((hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j + s)⁻¹ : ℝ) : ℂ) •
      (hsInner (modBasis hσ hρ i j) A) • modBasis hσ hρ i j

private lemma hsInner_conj_symm (A B : Matrix m m ℂ) :
    star (hsInner A B) = hsInner B A := by
  unfold hsInner
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

private lemma hsInner_re_symm (A B : Matrix m m ℂ) :
    (hsInner A B).re = (hsInner B A).re := by
  have h := congrArg Complex.re (hsInner_conj_symm A B)
  simpa only [Complex.star_def, Complex.conj_re] using h

private lemma hsInner_self_re_nonneg (A : Matrix m m ℂ) : 0 ≤ (hsInner A A).re := by
  have h1 : hsInner A A = ∑ i : m, ∑ j : m, ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [hsInner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [h1]
  simp only [Complex.re_sum, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma hsInner_self_re_eq_zero_iff (A : Matrix m m ℂ) :
    (hsInner A A).re = 0 ↔ A = 0 := by
  have h1 : (hsInner A A).re = ∑ i : m, ∑ j : m, ‖A i j‖ ^ 2 := by
    have hc : hsInner A A = ∑ i : m, ∑ j : m, ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
      simp only [hsInner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hc]; simp only [Complex.re_sum, Complex.ofReal_re]
  rw [h1]
  constructor
  · intro h
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _).mp h i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
  · rintro rfl; simp

private lemma modBasis_orthonormal {σ ρ : Matrix m m ℂ} (hσ : σ.PosDef) (hρ : ρ.PosDef)
    (i j i' j' : m) :
    hsInner (modBasis hσ hρ i j) (modBasis hσ hρ i' j') =
      if i = i' ∧ j = j' then 1 else 0 := by
  let u := hσ.isHermitian.eigenvectorBasis
  let v := hρ.isHermitian.eigenvectorBasis
  have hu : ∀ a b : m, star (u a).ofLp ⬝ᵥ (u b).ofLp = if a = b then 1 else 0 := fun a b => by
    have h := orthonormal_iff_ite.mp u.orthonormal a b
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h
  have hv : ∀ a b : m, (v a).ofLp ⬝ᵥ star (v b).ofLp = if a = b then 1 else 0 := fun a b => by
    have h := orthonormal_iff_ite.mp v.orthonormal b a
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, eq_comm] using h
  have hmul : hsInner (modBasis hσ hρ i j) (modBasis hσ hρ i' j') =
      (star (u i).ofLp ⬝ᵥ (u i').ofLp) * ((v j).ofLp ⬝ᵥ star (v j').ofLp) := by
    simp only [u, v, hsInner, modBasis, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_mul', star_star,
      dotProduct, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hmul, hu i i', hv j j']
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]

private lemma modBasis_expand {σ ρ : Matrix m m ℂ} (hσ : σ.PosDef) (hρ : ρ.PosDef)
    (A : Matrix m m ℂ) :
    A = ∑ i : m, ∑ j : m, hsInner (modBasis hσ hρ i j) A • modBasis hσ hρ i j := by
  let u := hσ.isHermitian.eigenvectorBasis
  let v := hρ.isHermitian.eigenvectorBasis
  have hsum_u : ∑ i : m, Matrix.vecMulVec (u i).ofLp (star (u i).ofLp) = 1 := by
    exact sum_vecMulVec_orthonormalBasis u
  have hsum_v : ∑ j : m, Matrix.vecMulVec (v j).ofLp (star (v j).ofLp) = 1 := by
    exact sum_vecMulVec_orthonormalBasis v
  have hterm : ∀ i j : m,
      Matrix.vecMulVec (u i).ofLp (star (u i).ofLp) * A *
        Matrix.vecMulVec (v j).ofLp (star (v j).ofLp) =
      hsInner (modBasis hσ hρ i j) A • modBasis hσ hρ i j := fun i j => by
    ext a b
    simp only [u, v, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
      smul_eq_mul, hsInner, modBasis, Matrix.trace, Matrix.diag_apply, Matrix.conjTranspose_apply,
      star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  calc A = 1 * A * 1 := by simp
    _ = (∑ i : m, Matrix.vecMulVec (u i).ofLp (star (u i).ofLp)) * A *
          (∑ j : m, Matrix.vecMulVec (v j).ofLp (star (v j).ofLp)) := by rw [hsum_u, hsum_v]
    _ = ∑ i : m, ∑ j : m,
          Matrix.vecMulVec (u i).ofLp (star (u i).ofLp) * A *
            Matrix.vecMulVec (v j).ofLp (star (v j).ofLp) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ i : m, ∑ j : m, hsInner (modBasis hσ hρ i j) A • modBasis hσ hρ i j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j

private lemma posDef_cpow_mulVec_eigenvector {k : Type*} [Fintype k] [DecidableEq k]
    {P : Matrix k k ℂ} (hP : P.PosDef) (z : ℂ) (j : k) :
    posDefCpow hP z *ᵥ (hP.isHermitian.eigenvectorBasis j).ofLp =
      ((hP.isHermitian.eigenvalues j : ℂ) ^ z) • (hP.isHermitian.eigenvectorBasis j).ofLp := by
  have hU : hP.isHermitian.eigenvectorUnitary.valᴴ *ᵥ (hP.isHermitian.eigenvectorBasis j).ofLp =
      Pi.single j 1 := by
    ext i
    have h1 := orthonormal_iff_ite.mp hP.isHermitian.eigenvectorBasis.orthonormal i j
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply, Pi.single_apply]
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm, eq_comm] using h1
  rw [posDefCpow_def hP]
  change (hP.isHermitian.eigenvectorUnitary.val *
    Matrix.diagonal (fun i => (hP.isHermitian.eigenvalues i : ℂ) ^ z) *
    hP.isHermitian.eigenvectorUnitary.valᴴ) *ᵥ (hP.isHermitian.eigenvectorBasis j).ofLp = _
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU]
  ext a
  simp only [Matrix.mulVec, dotProduct, Matrix.mulVec_diagonal, Matrix.diagonal_apply,
    Matrix.IsHermitian.eigenvectorUnitary_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  change (hP.isHermitian.eigenvectorBasis j).ofLp a * ((hP.isHermitian.eigenvalues j : ℂ) ^ z) =
    ((hP.isHermitian.eigenvalues j : ℂ) ^ z) * (hP.isHermitian.eigenvectorBasis j).ofLp a
  ring

private lemma modOp_modBasis {σ ρ : Matrix m m ℂ} (hσ : σ.PosDef) (hρ : ρ.PosDef) (i j : m) :
    modOp (σ := σ) hρ (modBasis hσ hρ i j) =
      (((hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j : ℝ) : ℂ)) •
        modBasis hσ hρ i j := by
  let u := hσ.isHermitian.eigenvectorBasis
  let v := hρ.isHermitian.eigenvectorBasis
  have hu : σ *ᵥ (u i).ofLp = (hσ.isHermitian.eigenvalues i : ℂ) • (u i).ofLp :=
    hσ.isHermitian.mulVec_eigenvectorBasis i
  have hv_inv : posDefCpow hρ (-1 : ℂ) *ᵥ (v j).ofLp =
      (((hρ.isHermitian.eigenvalues j)⁻¹ : ℝ) : ℂ) • (v j).ofLp := by
    simpa only [v, Complex.cpow_neg_one, Complex.ofReal_inv] using
      posDef_cpow_mulVec_eigenvector hρ (-1 : ℂ) j
  have hv_star : star (v j).ofLp ᵥ* posDefCpow hρ (-1 : ℂ) =
      (((hρ.isHermitian.eigenvalues j)⁻¹ : ℝ) : ℂ) • star (v j).ofLp := by
    have hH : (posDefCpow hρ (-1 : ℂ))ᴴ = posDefCpow hρ (-1 : ℂ) := by
      simp [conjTranspose_posDefCpow]
    have h1 := congrArg star hv_inv
    rw [Matrix.star_mulVec, hH] at h1
    simpa [star_smul, Complex.star_def, Complex.conj_ofReal] using h1
  ext a b
  calc (σ * modBasis hσ hρ i j * posDefCpow hρ (-1 : ℂ)) a b
      = (σ *ᵥ (u i).ofLp) a * (star (v j).ofLp ᵥ* posDefCpow hρ (-1 : ℂ)) b := by
        simp only [u, v, modBasis, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec,
          Matrix.vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    _ = ((hσ.isHermitian.eigenvalues i : ℂ) * (u i).ofLp a) *
          ((((hρ.isHermitian.eigenvalues j)⁻¹ : ℝ) : ℂ) * star (v j).ofLp b) := by
        rw [hu, hv_star]; simp
    _ = (((hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j : ℝ) : ℂ)) *
          modBasis hσ hρ i j a b := by
        simp only [u, v, modBasis, Matrix.vecMulVec_apply, Pi.star_apply, Complex.ofReal_div,
          Complex.ofReal_inv, div_eq_mul_inv]
        push_cast
        ring

private lemma modOp_add_smul_modRes {σ ρ : Matrix m m ℂ} (hσ : σ.PosDef) (hρ : ρ.PosDef)
    {s : ℝ} (hs : 0 < s) (A : Matrix m m ℂ) :
    modOp (σ := σ) hρ (modRes hσ hρ s A) + (s : ℂ) • modRes hσ hρ s A = A := by
  have hlin : modOp (σ := σ) hρ (modRes hσ hρ s A) =
      ∑ i : m, ∑ j : m,
        (((hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j) *
          (hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j + s)⁻¹ : ℝ) : ℂ) •
          (hsInner (modBasis hσ hρ i j) A • modBasis hσ hρ i j) := by
    simp only [modOp, modRes, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hm := modOp_modBasis hσ hρ i j
    change (((hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j + s)⁻¹ : ℝ) : ℂ) •
      (hsInner (modBasis hσ hρ i j) A • modOp (σ := σ) hρ (modBasis hσ hρ i j)) = _
    rw [hm, smul_smul, smul_smul, smul_smul, Complex.ofReal_mul]
    congr 1
    ring
  rw [hlin]
  simp only [modRes, Finset.smul_sum, ← Finset.sum_add_distrib]
  conv_rhs => rw [modBasis_expand hσ hρ A]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hpos : 0 < hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j + s :=
    add_pos (div_pos (hσ.eigenvalues_pos i) (hρ.eigenvalues_pos j)) hs
  rw [smul_smul, smul_smul, smul_smul, ← add_smul]
  have hc : (((hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j) *
        (hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j + s)⁻¹ : ℝ) : ℂ) +
      (s : ℂ) * (((hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j + s)⁻¹ : ℝ) : ℂ) =
      1 := by
    have hr : (hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j) *
        (hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j + s)⁻¹ +
        s * (hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j + s)⁻¹ = 1 := by
      rw [← add_mul, mul_inv_cancel₀ hpos.ne']
    exact_mod_cast hr
  have hscal : (((hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j) *
        (hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j + s)⁻¹ : ℝ) : ℂ) *
        hsInner (modBasis hσ hρ i j) A +
      (s : ℂ) * (((hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j + s)⁻¹ : ℝ) : ℂ) *
        hsInner (modBasis hσ hρ i j) A = hsInner (modBasis hσ hρ i j) A := by
    rw [← add_mul, hc, one_mul]
  rw [hscal]

private lemma trace_modOp_symm_aux {k : Type*} [Fintype k] [DecidableEq k]
    (A B S P : Matrix k k ℂ) (hS : Sᴴ = S) (hP : Pᴴ = P) :
    (Aᴴ * (S * B * P)).trace = ((S * A * P)ᴴ * B).trace := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS, hP]
  calc (Aᴴ * (S * B * P)).trace
      = ((Aᴴ * (S * B)) * P).trace := by congr 1; simp only [Matrix.mul_assoc]
    _ = (P * (Aᴴ * (S * B))).trace := Matrix.trace_mul_comm _ P
    _ = (P * (Aᴴ * S) * B).trace := by congr 1; simp only [Matrix.mul_assoc]

private lemma trace_modOp_quad_aux {k : Type*} [Fintype k] [DecidableEq k]
    (A R Q S P : Matrix k k ℂ) (hR : Rᴴ = R) (hQ : Qᴴ = Q) (hRR : R * R = S) (hQQ : Q * Q = P) :
    ((R * A * Q)ᴴ * (R * A * Q)).trace = (Aᴴ * (S * A * P)).trace := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hR, hQ]
  calc (Q * (Aᴴ * R) * (R * A * Q)).trace
      = (Q * (Aᴴ * (R * R) * A * Q)).trace := by congr 1; simp only [Matrix.mul_assoc]
    _ = (Aᴴ * S * A * Q * Q).trace := by
        rw [hRR, Matrix.trace_mul_comm Q]
    _ = (Aᴴ * (S * A * P)).trace := by
        rw [Matrix.mul_assoc (Aᴴ * S * A) Q Q, hQQ]; congr 1; simp only [Matrix.mul_assoc]

private lemma hsInner_modOp_symm {σ ρ : Matrix m m ℂ} (hσ : σ.PosDef) (hρ : ρ.PosDef)
    (A B : Matrix m m ℂ) :
    hsInner A (modOp (σ := σ) hρ B) = hsInner (modOp (σ := σ) hρ A) B :=
  trace_modOp_symm_aux A B σ (posDefCpow hρ (-1 : ℂ)) hσ.isHermitian.eq
    (by simp [conjTranspose_posDefCpow])

private lemma hsInner_modOp_add_smul_pos {σ ρ : Matrix m m ℂ} (hσ : σ.PosDef) (hρ : ρ.PosDef)
    {s : ℝ} (hs : 0 < s) (A : Matrix m m ℂ) :
    0 ≤ (hsInner A (modOp (σ := σ) hρ A + (s : ℂ) • A)).re ∧
    ((hsInner A (modOp (σ := σ) hρ A + (s : ℂ) • A)).re = 0 → A = 0) := by
  have hmod_nn : 0 ≤ (hsInner A (modOp (σ := σ) hρ A)).re := by
    let R : Matrix m m ℂ := posDefCpow hσ ((2⁻¹ : ℝ) : ℂ)
    let Q : Matrix m m ℂ := posDefCpow hρ ((-2⁻¹ : ℝ) : ℂ)
    let B : Matrix m m ℂ := R * A * Q
    have hR_H : Rᴴ = R := by simp [R, conjTranspose_posDefCpow]
    have hQ_H : Qᴴ = Q := by simp [Q, conjTranspose_posDefCpow]
    have hRR : R * R = σ := by
      simp only [R, ← posDefCpow_add hσ,
        show ((2⁻¹ : ℝ) : ℂ) + ((2⁻¹ : ℝ) : ℂ) = 1 by push_cast; norm_num, posDefCpow_one hσ]
    have hQQ : Q * Q = posDefCpow hρ (-1 : ℂ) := by
      simp only [Q, ← posDefCpow_add hρ,
        show ((-2⁻¹ : ℝ) : ℂ) + ((-2⁻¹ : ℝ) : ℂ) = (-1 : ℂ) by push_cast; norm_num]
    have hBB : hsInner B B = hsInner A (modOp (σ := σ) hρ A) :=
      trace_modOp_quad_aux A R Q σ (posDefCpow hρ (-1 : ℂ)) hR_H hQ_H hRR hQQ
    rw [← hBB]
    exact hsInner_self_re_nonneg B
  have hsplit : (hsInner A (modOp (σ := σ) hρ A + (s : ℂ) • A)).re =
      (hsInner A (modOp (σ := σ) hρ A)).re + s * (hsInner A A).re := by
    simp only [hsInner, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
  rw [hsplit]
  have hAA := hsInner_self_re_nonneg A
  refine ⟨by nlinarith, fun h0 => ?_⟩
  have hAA0 : (hsInner A A).re = 0 := by nlinarith
  exact (hsInner_self_re_eq_zero_iff A).mp hAA0

private lemma hsInner_vecMulVec_eq_dot {k : Type*} [Fintype k]
    (u v : k → ℂ) (Q : Matrix k k ℂ) :
    ((Matrix.vecMulVec u (star v))ᴴ * Q).trace = star u ⬝ᵥ (Q *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, star_mul', star_star, dotProduct, Matrix.mulVec,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private lemma hsInner_modBasis_sqrt {σ ρ : Matrix m m ℂ} (hσ : σ.PosDef) (hρ : ρ.PosDef)
    (i j : m) :
    hsInner (modBasis hσ hρ i j) (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ)) =
      ((Real.sqrt (hρ.isHermitian.eigenvalues j) : ℝ) : ℂ) *
        ⟪hσ.isHermitian.eigenvectorBasis i, hρ.isHermitian.eigenvectorBasis j⟫_ℂ := by
  let u := hσ.isHermitian.eigenvectorBasis
  let v := hρ.isHermitian.eigenvectorBasis
  have hv_sq : posDefCpow hρ ((2⁻¹ : ℝ) : ℂ) *ᵥ (v j).ofLp =
      ((Real.sqrt (hρ.isHermitian.eigenvalues j) : ℝ) : ℂ) • (v j).ofLp := by
    have hsc : ((hρ.isHermitian.eigenvalues j : ℂ) ^ ((2⁻¹ : ℝ) : ℂ)) =
        ((Real.sqrt (hρ.isHermitian.eigenvalues j) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cpow (hρ.eigenvalues_pos j).le (2⁻¹ : ℝ), Real.sqrt_eq_rpow, one_div]
    have h1 := posDef_cpow_mulVec_eigenvector hρ ((2⁻¹ : ℝ) : ℂ) j
    rw [hsc] at h1
    exact h1
  have htr : hsInner (modBasis hσ hρ i j) (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ)) =
      star (u i).ofLp ⬝ᵥ (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ) *ᵥ (v j).ofLp) :=
    hsInner_vecMulVec_eq_dot (u i).ofLp (v j).ofLp (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ))
  have hdot : star (u i).ofLp ⬝ᵥ (v j).ofLp = ⟪u i, v j⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [htr, hv_sq, dotProduct_smul, smul_eq_mul, hdot]

private lemma hsInner_sqrt_modOp_modRes {σ ρ : Matrix m m ℂ} (hσ : σ.PosDef) (hρ : ρ.PosDef)
    (s : ℝ) :
    (hsInner (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ)) (modOp (σ := σ) hρ (modRes hσ hρ s (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ))))).re =
      ∑ i : m, ∑ j : m,
        hρ.isHermitian.eigenvalues j *
          ‖⟪hσ.isHermitian.eigenvectorBasis i, hρ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 *
          ((hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j) /
            (hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j + s)) := by
  let A := posDefCpow hρ ((2⁻¹ : ℝ) : ℂ)
  have hmodRes : modOp (σ := σ) hρ (modRes hσ hρ s A) =
      ∑ i : m, ∑ j : m,
        ((((hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j) /
          (hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j + s) : ℝ) : ℂ) *
          hsInner (modBasis hσ hρ i j) A) • modBasis hσ hρ i j := by
    simp only [modOp, modRes, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hm := modOp_modBasis hσ hρ i j
    change (((hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j + s)⁻¹ : ℝ) : ℂ) •
      (hsInner (modBasis hσ hρ i j) A • modOp (σ := σ) hρ (modBasis hσ hρ i j)) = _
    rw [hm, smul_smul, smul_smul, Complex.ofReal_div, div_eq_mul_inv]
    congr 1
    push_cast
    ring
  rw [hmodRes]
  simp only [hsInner, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hconj : (Aᴴ * modBasis hσ hρ i j).trace = star (hsInner (modBasis hσ hρ i j) A) :=
    (hsInner_conj_symm (modBasis hσ hρ i j) A).symm
  rw [hconj, mul_assoc, Complex.re_ofReal_mul]
  have hnorm : (hsInner (modBasis hσ hρ i j) A * star (hsInner (modBasis hσ hρ i j) A)).re =
      hρ.isHermitian.eigenvalues j *
        ‖⟪hσ.isHermitian.eigenvectorBasis i, hρ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 := by
    rw [hsInner_modBasis_sqrt hσ hρ i j, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hρ.eigenvalues_pos j).le]
  change _ * (hsInner (modBasis hσ hρ i j) A * star (hsInner (modBasis hσ hρ i j) A)).re = _
  rw [hnorm]
  ring

private lemma relative_inner_eq_mod_log_sum {ρ σ : MState m}
    (hρ : ρ.m.PosDef) (hσ : σ.m.PosDef) :
    ⟪ρ.M, ρ.M.log - σ.M.log⟫ =
      ∑ i : m, ∑ j : m,
        hρ.isHermitian.eigenvalues j *
          ‖⟪hσ.isHermitian.eigenvectorBasis i, hρ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 *
          (-Real.log (hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j)) := by
  have hlog : ⟪ρ.M, ρ.M.log - σ.M.log⟫ =
      RCLike.re (ρ.m * cfc Real.log ρ.m).trace - RCLike.re (ρ.m * cfc Real.log σ.m).trace := by
    rw [HermitianMat.inner_sub_left, HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
    have h1 : ρ.M.log.mat = cfc Real.log ρ.m := by
      rw [HermitianMat.log, HermitianMat.cfc_mat_eq, hρ.isHermitian.cfc_eq,
        Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
      rfl
    have h2 : σ.M.log.mat = cfc Real.log σ.m := by
      rw [HermitianMat.log, HermitianMat.cfc_mat_eq, hσ.isHermitian.cfc_eq,
        Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
      rfl
    rw [h1, h2]
    rfl
  rw [hlog]
  have hA : RCLike.re (ρ.m * cfc Real.log ρ.m).trace =
      ∑ j : m, hρ.isHermitian.eigenvalues j * Real.log (hρ.isHermitian.eigenvalues j) := by
    have h1 := hρ.isHermitian.re_trace_cfc_mul_cfc hρ.isHermitian id Real.log
    rw [cfc_id ℝ ρ.m] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    have horth : ∀ k : m, ‖⟪hρ.isHermitian.eigenvectorBasis j,
        hρ.isHermitian.eigenvectorBasis k⟫_ℂ‖ ^ 2 = if k = j then 1 else 0 := fun k => by
      rw [orthonormal_iff_ite.mp hρ.isHermitian.eigenvectorBasis.orthonormal j k]
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    simp_rw [horth]
    simp
  have hB : RCLike.re (ρ.m * cfc Real.log σ.m).trace =
      ∑ i : m, ∑ j : m,
        hρ.isHermitian.eigenvalues j * Real.log (hσ.isHermitian.eigenvalues i) *
          ‖⟪hσ.isHermitian.eigenvectorBasis i, hρ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 := by
    have h1 := hρ.isHermitian.re_trace_cfc_mul_cfc hσ.isHermitian id Real.log
    rw [cfc_id ℝ ρ.m] at h1
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [norm_inner_symm]
    rfl
  have hsum_u : ∀ j : m,
      ∑ i : m, ‖⟪hσ.isHermitian.eigenvectorBasis i, hρ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 = 1 := by
    intro j
    have h1 := hσ.isHermitian.eigenvectorBasis.sum_sq_norm_inner_right
      (hρ.isHermitian.eigenvectorBasis j)
    rw [hρ.isHermitian.eigenvectorBasis.orthonormal.1 j, one_pow] at h1
    exact h1
  rw [hA, hB]
  have hA2 : ∑ j : m, hρ.isHermitian.eigenvalues j * Real.log (hρ.isHermitian.eigenvalues j) =
      ∑ i : m, ∑ j : m,
        hρ.isHermitian.eigenvalues j * Real.log (hρ.isHermitian.eigenvalues j) *
          ‖⟪hσ.isHermitian.eigenvectorBasis i, hρ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, hsum_u j, mul_one]
  rw [hA2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.log_div (hσ.eigenvalues_pos i).ne' (hρ.eigenvalues_pos j).ne']
  ring

private lemma sum_mod_weights_eq_one {ρ σ : MState m} (hρ : ρ.m.PosDef) (hσ : σ.m.PosDef) :
    ∑ i : m, ∑ j : m,
      hρ.isHermitian.eigenvalues j *
        ‖⟪hσ.isHermitian.eigenvectorBasis i, hρ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 = 1 := by
  rw [Finset.sum_comm]
  have h1 : ∀ j : m,
      ∑ i : m, hρ.isHermitian.eigenvalues j *
        ‖⟪hσ.isHermitian.eigenvectorBasis i, hρ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 =
      hρ.isHermitian.eigenvalues j := fun j => by
    rw [← Finset.mul_sum]
    have hu := hσ.isHermitian.eigenvectorBasis.sum_sq_norm_inner_right
      (hρ.isHermitian.eigenvectorBasis j)
    rw [hρ.isHermitian.eigenvectorBasis.orthonormal.1 j, one_pow] at hu
    rw [hu, mul_one]
  simp_rw [h1]
  have htr := hρ.isHermitian.trace_eq_sum_eigenvalues
  have hre := congrArg RCLike.re htr
  simp only [map_sum, RCLike.ofReal_re] at hre
  exact hre.symm.trans ρ.tr

private lemma intervalIntegral_log_kernel {α ε R : ℝ} (hα : 0 < α) (hε : 0 < ε) (hR : 0 < R) :
    ∫ s in ε..R, (α / (α + s) - 1 / (1 + s)) / s =
      Real.log ((R + 1) / (ε + 1) * ((ε + α) / (R + α))) := by
  have hfg : ∀ s ∈ Set.uIcc ε R,
      HasDerivAt (fun x => Real.log (x + 1) - Real.log (x + α))
        ((α / (α + s) - 1 / (1 + s)) / s) s := by
    intro s hs
    have hspos : 0 < s := lt_of_lt_of_le (lt_min hε hR) (by
      rcases le_total ε R with hle | hle
      · rw [Set.uIcc_of_le hle] at hs; exact (min_le_left _ _).trans hs.1
      · rw [Set.uIcc_of_ge hle] at hs; exact (min_le_right _ _).trans hs.1)
    have h1 := ((hasDerivAt_id s).add_const 1).log (show id s + 1 ≠ 0 by dsimp; linarith)
    have h2 := ((hasDerivAt_id s).add_const α).log (show id s + α ≠ 0 by dsimp; linarith)
    refine (h1.sub h2).congr_deriv ?_
    dsimp only [id_eq]
    have hne1 : s + 1 ≠ 0 := by linarith
    have hne2 : s + α ≠ 0 := by linarith
    have hne3 : α + s ≠ 0 := by linarith
    have hne4 : 1 + s ≠ 0 := by linarith
    field_simp [hspos.ne', hne1, hne2, hne3, hne4]
    ring
  have hcont : ContinuousOn (fun s => (α / (α + s) - 1 / (1 + s)) / s) (Set.uIcc ε R) := by
    intro s hs
    have hspos : 0 < s := lt_of_lt_of_le (lt_min hε hR) (by
      rcases le_total ε R with hle | hle
      · rw [Set.uIcc_of_le hle] at hs; exact (min_le_left _ _).trans hs.1
      · rw [Set.uIcc_of_ge hle] at hs; exact (min_le_right _ _).trans hs.1)
    exact ((((continuousAt_const.div (continuousAt_const.add continuousAt_id)
      (show α + id s ≠ 0 by dsimp; linarith)).sub
      (continuousAt_const.div (continuousAt_const.add continuousAt_id)
      (show 1 + id s ≠ 0 by dsimp; linarith))).div
      continuousAt_id hspos.ne').continuousWithinAt)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hfg hcont.intervalIntegrable]
  have hR1 : 0 < R + 1 := by linarith
  have hε1 : 0 < ε + 1 := by linarith
  have hRα : 0 < R + α := by linarith
  have hεα : 0 < ε + α := by linarith
  rw [Real.log_mul (div_pos hR1 hε1).ne' (div_pos hεα hRα).ne',
    Real.log_div hR1.ne' hε1.ne', Real.log_div hεα.ne' hRα.ne']
  ring

private lemma tendsto_log_kernel (α : ℝ) (hα : 0 < α) :
    Tendsto (fun k : ℕ =>
      Real.log ((((k : ℝ) + 1) + 1) / (((k : ℝ) + 1)⁻¹ + 1) *
        ((((k : ℝ) + 1)⁻¹ + α) / (((k : ℝ) + 1) + α))))
      atTop (𝓝 (Real.log α)) := by
  have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hratio : Tendsto (fun k : ℕ => (((k : ℝ) + 1) + 1) / (((k : ℝ) + 1) + α)) atTop (𝓝 1) := by
    have heq : ∀ k : ℕ, (((k : ℝ) + 1) + 1) / (((k : ℝ) + 1) + α) =
        (1 + ((k : ℝ) + 1)⁻¹) / (1 + α * ((k : ℝ) + 1)⁻¹) := fun k => by
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk]
    simp_rw [heq]
    have hnum : Tendsto (fun k : ℕ => 1 + ((k : ℝ) + 1)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hinv
    have hden : Tendsto (fun k : ℕ => 1 + α * ((k : ℝ) + 1)⁻¹) atTop (𝓝 (1 + α * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
    have hdiv_lim : Tendsto (fun k : ℕ => (1 + ((k : ℝ) + 1)⁻¹) / (1 + α * ((k : ℝ) + 1)⁻¹))
        atTop (𝓝 ((1 + 0) / (1 + α * 0))) := hnum.div hden (by norm_num)
    simpa only [add_zero, mul_zero, div_one] using hdiv_lim
  have hfrac2 : Tendsto (fun k : ℕ => (((k : ℝ) + 1)⁻¹ + α) / (((k : ℝ) + 1)⁻¹ + 1))
      atTop (𝓝 α) := by
    have hnum : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹ + α) atTop (𝓝 (0 + α)) :=
      hinv.add tendsto_const_nhds
    have hden : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹ + 1) atTop (𝓝 (0 + 1)) :=
      hinv.add tendsto_const_nhds
    have hdiv_lim : Tendsto (fun k : ℕ => (((k : ℝ) + 1)⁻¹ + α) / (((k : ℝ) + 1)⁻¹ + 1))
        atTop (𝓝 ((0 + α) / (0 + 1))) := hnum.div hden (by norm_num)
    simpa only [zero_add, div_one] using hdiv_lim
  have hprod : Tendsto (fun k : ℕ =>
      (((k : ℝ) + 1) + 1) / (((k : ℝ) + 1)⁻¹ + 1) *
        ((((k : ℝ) + 1)⁻¹ + α) / (((k : ℝ) + 1) + α))) atTop (𝓝 α) := by
    have hre : ∀ k : ℕ,
        (((k : ℝ) + 1) + 1) / (((k : ℝ) + 1)⁻¹ + 1) *
          ((((k : ℝ) + 1)⁻¹ + α) / (((k : ℝ) + 1) + α)) =
        ((((k : ℝ) + 1) + 1) / (((k : ℝ) + 1) + α)) *
          ((((k : ℝ) + 1)⁻¹ + α) / (((k : ℝ) + 1)⁻¹ + 1)) := fun k => by ring
    simp_rw [hre]
    simpa using hratio.mul hfrac2
  exact (Real.continuousAt_log hα.ne').tendsto.comp hprod

private lemma intervalIntegral_inv_sqrt_resolvent {α ε R : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hR : 0 < R) :
    ∫ s in ε..R, (Real.sqrt s)⁻¹ / (α + s) =
      2 / Real.sqrt α * (Real.arctan (Real.sqrt (R / α)) - Real.arctan (Real.sqrt (ε / α))) := by
  have hfg : ∀ s ∈ Set.uIcc ε R,
      HasDerivAt (fun x => 2 / Real.sqrt α * Real.arctan (Real.sqrt (x / α)))
        ((Real.sqrt s)⁻¹ / (α + s)) s := by
    intro s hs
    have hspos : 0 < s := lt_of_lt_of_le (lt_min hε hR) (by
      rcases le_total ε R with hle | hle
      · rw [Set.uIcc_of_le hle] at hs; exact (min_le_left _ _).trans hs.1
      · rw [Set.uIcc_of_ge hle] at hs; exact (min_le_right _ _).trans hs.1)
    have hdiv : HasDerivAt (fun x => x / α) (1 / α) s := (hasDerivAt_id s).div_const α
    have hsq := (Real.hasDerivAt_sqrt (div_pos hspos hα).ne').comp s hdiv
    have harc := (Real.hasDerivAt_arctan (Real.sqrt (s / α))).comp s hsq
    refine (harc.const_mul (2 / Real.sqrt α)).congr_deriv ?_
    rw [Real.sq_sqrt (div_pos hspos hα).le, Real.sqrt_div hspos.le]
    have hs_sq_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hspos).ne'
    have hα_sq_ne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    have hαs_ne : α + s ≠ 0 := by linarith
    have h1sa_ne : 1 + s / α ≠ 0 := by positivity
    have hα_sq : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα.le
    field_simp [hs_sq_ne, hα_sq_ne, hα.ne', hαs_ne, h1sa_ne]
  have hcont : ContinuousOn (fun s => (Real.sqrt s)⁻¹ / (α + s)) (Set.uIcc ε R) := by
    intro s hs
    have hspos : 0 < s := lt_of_lt_of_le (lt_min hε hR) (by
      rcases le_total ε R with hle | hle
      · rw [Set.uIcc_of_le hle] at hs; exact (min_le_left _ _).trans hs.1
      · rw [Set.uIcc_of_ge hle] at hs; exact (min_le_right _ _).trans hs.1)
    exact ((Real.continuous_sqrt.continuousAt.inv₀ (Real.sqrt_pos.mpr hspos).ne').div
      (continuousAt_const.add continuousAt_id) (show α + id s ≠ 0 by dsimp; linarith)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hfg hcont.intervalIntegrable]
  ring

private lemma tendsto_inv_sqrt_resolvent (α : ℝ) (hα : 0 < α) :
    Tendsto (fun k : ℕ =>
      2 / Real.sqrt α *
        (Real.arctan (Real.sqrt (((k : ℝ) + 1) / α)) -
         Real.arctan (Real.sqrt (((k : ℝ) + 1)⁻¹ / α))))
      atTop (𝓝 (Real.pi / Real.sqrt α)) := by
  have htop : Tendsto (fun k : ℕ => Real.sqrt (((k : ℝ) + 1) / α)) atTop atTop := by
    have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / α) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const hα
    exact Filter.tendsto_atTop_atTop.mpr fun b => by
      obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp h1) (max b 0 ^ 2)
      refine ⟨N, fun k hk => ?_⟩
      exact (le_max_left b 0).trans ((Real.le_sqrt (le_max_right b 0) (by positivity)).mpr (hN k hk))
  have hzero : Tendsto (fun k : ℕ => Real.sqrt (((k : ℝ) + 1)⁻¹ / α)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹ / α) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹ / α) atTop (𝓝 (0 / α)) :=
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).div_const α
      simpa only [zero_div] using h0
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    simpa only [Function.comp_def, Real.sqrt_zero] using h2
  have ha1 : Tendsto (fun k : ℕ => Real.arctan (Real.sqrt (((k : ℝ) + 1) / α)))
      atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp htop
  have ha2 : Tendsto (fun k : ℕ => Real.arctan (Real.sqrt (((k : ℝ) + 1)⁻¹ / α)))
      atTop (𝓝 0) := by
    have h2 := (Real.continuous_arctan.tendsto 0).comp hzero
    simpa only [Function.comp_def, Real.arctan_zero] using h2
  have hsub : Tendsto (fun k : ℕ =>
      2 / Real.sqrt α *
        (Real.arctan (Real.sqrt (((k : ℝ) + 1) / α)) -
         Real.arctan (Real.sqrt (((k : ℝ) + 1)⁻¹ / α))))
      atTop (𝓝 (2 / Real.sqrt α * (Real.pi / 2 - 0))) :=
    tendsto_const_nhds.mul (ha1.sub ha2)
  have hval : 2 / Real.sqrt α * (Real.pi / 2 - 0) = Real.pi / Real.sqrt α := by ring
  rwa [hval] at hsub

private lemma mod_inv_sqrt_apply_sqrt {σ ρ : Matrix m m ℂ} (hσ : σ.PosDef) (hρ : ρ.PosDef) :
    ∑ i : m, ∑ j : m,
      (((Real.sqrt (hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j))⁻¹ : ℝ) : ℂ) •
        (hsInner (modBasis hσ hρ i j) (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ)) • modBasis hσ hρ i j) =
      posDefCpow hσ ((-2⁻¹ : ℝ) : ℂ) * ρ := by
  let A := posDefCpow hρ ((2⁻¹ : ℝ) : ℂ)
  have hterm : ∀ i j : m,
      posDefCpow hσ ((-2⁻¹ : ℝ) : ℂ) * modBasis hσ hρ i j * posDefCpow hρ ((2⁻¹ : ℝ) : ℂ) =
      (((Real.sqrt (hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j))⁻¹ : ℝ) : ℂ) •
        modBasis hσ hρ i j := by
    intro i j
    let u := hσ.isHermitian.eigenvectorBasis
    let v := hρ.isHermitian.eigenvectorBasis
    have hu_sq : posDefCpow hσ ((-2⁻¹ : ℝ) : ℂ) *ᵥ (u i).ofLp =
        (((Real.sqrt (hσ.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ) • (u i).ofLp := by
      have hsc : ((hσ.isHermitian.eigenvalues i : ℂ) ^ ((-2⁻¹ : ℝ) : ℂ)) =
          (((Real.sqrt (hσ.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_cpow (hσ.eigenvalues_pos i).le (-2⁻¹ : ℝ),
          Real.rpow_neg (hσ.eigenvalues_pos i).le, Real.sqrt_eq_rpow, one_div]
      have h1 := posDef_cpow_mulVec_eigenvector hσ ((-2⁻¹ : ℝ) : ℂ) i
      rw [hsc] at h1
      exact h1
    have hv_sq : posDefCpow hρ ((2⁻¹ : ℝ) : ℂ) *ᵥ (v j).ofLp =
        ((Real.sqrt (hρ.isHermitian.eigenvalues j) : ℝ) : ℂ) • (v j).ofLp := by
      have hsc : ((hρ.isHermitian.eigenvalues j : ℂ) ^ ((2⁻¹ : ℝ) : ℂ)) =
          ((Real.sqrt (hρ.isHermitian.eigenvalues j) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_cpow (hρ.eigenvalues_pos j).le (2⁻¹ : ℝ), Real.sqrt_eq_rpow, one_div]
      have h1 := posDef_cpow_mulVec_eigenvector hρ ((2⁻¹ : ℝ) : ℂ) j
      rw [hsc] at h1
      exact h1
    have hv_star : star (v j).ofLp ᵥ* posDefCpow hρ ((2⁻¹ : ℝ) : ℂ) =
        ((Real.sqrt (hρ.isHermitian.eigenvalues j) : ℝ) : ℂ) • star (v j).ofLp := by
      have hH : (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ))ᴴ = posDefCpow hρ ((2⁻¹ : ℝ) : ℂ) := by
        simp [conjTranspose_posDefCpow]
      have h1 := congrArg star hv_sq
      rw [Matrix.star_mulVec, hH] at h1
      simpa [star_smul, Complex.star_def, Complex.conj_ofReal] using h1
    ext a b
    calc (posDefCpow hσ ((-2⁻¹ : ℝ) : ℂ) * modBasis hσ hρ i j * posDefCpow hρ ((2⁻¹ : ℝ) : ℂ)) a b
        = (posDefCpow hσ ((-2⁻¹ : ℝ) : ℂ) *ᵥ (u i).ofLp) a *
            (star (v j).ofLp ᵥ* posDefCpow hρ ((2⁻¹ : ℝ) : ℂ)) b := by
          simp only [u, v, modBasis, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec,
            Matrix.vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
      _ = (((Real.sqrt (hσ.isHermitian.eigenvalues i))⁻¹ : ℝ) : ℂ) * (u i).ofLp a *
            (((Real.sqrt (hρ.isHermitian.eigenvalues j) : ℝ) : ℂ) * star (v j).ofLp b) := by
          rw [hu_sq, hv_star]; simp
      _ = (((Real.sqrt (hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j))⁻¹ : ℝ) : ℂ) *
            modBasis hσ hρ i j a b := by
          rw [Real.sqrt_div (hσ.eigenvalues_pos i).le, inv_div, Complex.ofReal_div,
            Complex.ofReal_inv, div_eq_mul_inv]
          simp only [u, v, modBasis, Matrix.vecMulVec_apply, Pi.star_apply]
          ring
  have hprod : posDefCpow hσ ((-2⁻¹ : ℝ) : ℂ) * A * posDefCpow hρ ((2⁻¹ : ℝ) : ℂ) =
      posDefCpow hσ ((-2⁻¹ : ℝ) : ℂ) * ρ := by
    rw [Matrix.mul_assoc, ← posDefCpow_add hρ,
      show ((2⁻¹ : ℝ) : ℂ) + ((2⁻¹ : ℝ) : ℂ) = 1 by push_cast; norm_num, posDefCpow_one hρ]
  rw [← hprod]
  conv_rhs => rw [modBasis_expand hσ hρ A]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hterm i j, smul_comm]

private lemma posDef_trace_mul_posSemidef_re_nonneg {k : Type*} [Fintype k] [DecidableEq k]
    {A B : Matrix k k ℂ} (hA : A.PosDef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  let S : Matrix k k ℂ := posDefCpow hA ((2⁻¹ : ℝ) : ℂ)
  have hSH : Sᴴ = S := by simp [S, conjTranspose_posDefCpow]
  have hSS : S * S = A := by
    simp only [S, ← posDefCpow_add hA,
      show ((2⁻¹ : ℝ) : ℂ) + ((2⁻¹ : ℝ) : ℂ) = 1 by push_cast; norm_num, posDefCpow_one hA]
  have hpsd : (S * B * S).PosSemidef := by
    have h := hB.mul_mul_conjTranspose_same S
    rwa [hSH] at h
  have htr : (A * B).trace = (S * B * S).trace := by
    rw [← hSS, Matrix.mul_assoc, Matrix.trace_mul_comm S (S * B)]
  rw [htr]
  exact HermitianMat.trace_nonneg (A := ⟨_, hpsd.isHermitian⟩) (HermitianMat.zero_le_iff.mpr hpsd)

private lemma trace_vrho_contr_aux {k : Type*} [Fintype k] [DecidableEq k]
    (Rρ ρm AY : Matrix k k ℂ) (hR : Rρᴴ = Rρ) (hRR : Rρ * Rρ = ρm) :
    (ρm * (AYᴴ * AY)).trace = ((AY * Rρ)ᴴ * (AY * Rρ)).trace := by
  rw [Matrix.conjTranspose_mul, hR, ← hRR]
  calc (Rρ * Rρ * (AYᴴ * AY)).trace
      = (Rρ * (Rρ * (AYᴴ * AY))).trace := by rw [Matrix.mul_assoc]
    _ = (Rρ * (AYᴴ * AY) * Rρ).trace := Matrix.trace_mul_comm Rρ _
    _ = (Rρ * AYᴴ * (AY * Rρ)).trace := by congr 1; simp only [Matrix.mul_assoc]

private lemma trace_vrho_rhs_aux {k : Type*} [Fintype k] [DecidableEq k]
    (Qρ Tρm B : Matrix k k ℂ) (hQ : Qρᴴ = Qρ) (hQsq : Qρ * Tρm * Qρ = 1) :
    ((B * Qρ)ᴴ * (B * Qρ) * Tρm).trace = (Bᴴ * B).trace := by
  rw [Matrix.conjTranspose_mul, hQ]
  calc (Qρ * Bᴴ * (B * Qρ) * Tρm).trace
      = (Qρ * ((Bᴴ * B) * (Qρ * Tρm))).trace := by congr 1; simp only [Matrix.mul_assoc]
    _ = (((Bᴴ * B) * (Qρ * Tρm)) * Qρ).trace := Matrix.trace_mul_comm Qρ _
    _ = ((Bᴴ * B) * (Qρ * Tρm * Qρ)).trace := by congr 1; simp only [Matrix.mul_assoc]
    _ = (Bᴴ * B).trace := by rw [hQsq, Matrix.mul_one]

private lemma trace_vrho_mod_lhs_aux {k : Type*} [Fintype k] [DecidableEq k]
    (Rρ Pρ σm AY : Matrix k k ℂ) (hR : Rρᴴ = Rρ) (hinv : Rρ * Pρ * Rρ = 1) :
    (σm * (AY * AYᴴ)).trace = ((AY * Rρ)ᴴ * (σm * (AY * Rρ) * Pρ)).trace := by
  rw [Matrix.conjTranspose_mul, hR]
  calc (σm * (AY * AYᴴ)).trace
      = ((σm * AY) * (Rρ * Pρ * Rρ) * AYᴴ).trace := by
        rw [hinv, Matrix.mul_one, Matrix.mul_assoc]
    _ = ((σm * (AY * Rρ) * Pρ) * (Rρ * AYᴴ)).trace := by
        congr 1; simp only [Matrix.mul_assoc]
    _ = (Rρ * AYᴴ * (σm * (AY * Rρ) * Pρ)).trace := Matrix.trace_mul_comm _ _

private lemma trace_vrho_mod_rhs_aux {k : Type*} [Fintype k] [DecidableEq k]
    (Qρ Pρ Tσm B : Matrix k k ℂ) (hQ : Qρᴴ = Qρ) (hsq : Qρ * Qρ = Pρ) :
    ((B * Qρ) * (B * Qρ)ᴴ * Tσm).trace = (Bᴴ * (Tσm * B * Pρ)).trace := by
  rw [Matrix.conjTranspose_mul, hQ]
  calc (B * Qρ * (Qρ * Bᴴ) * Tσm).trace
      = ((B * (Qρ * Qρ)) * (Bᴴ * Tσm)).trace := by congr 1; simp only [Matrix.mul_assoc]
    _ = ((Bᴴ * Tσm) * (B * Pρ)).trace := by rw [hsq, Matrix.trace_mul_comm]
    _ = (Bᴴ * (Tσm * B * Pρ)).trace := by congr 1; simp only [Matrix.mul_assoc]

private lemma modOp_quad_identity {k : Type*} [Fintype k] [DecidableEq k]
    {P Q : Matrix k k ℂ} (hP : P.PosDef) (hQ : Q.PosDef) {s : ℝ} (hs : 0 < s) (W : Matrix k k ℂ) :
    let A := posDefCpow hQ ((2⁻¹ : ℝ) : ℂ)
    let W0 := (s : ℂ) • modRes hP hQ s A
    (hsInner W (modOp (σ := P) hQ W)).re + s * (hsInner (A - W) (A - W)).re =
      s * (hsInner A (modOp (σ := P) hQ (modRes hP hQ s A))).re +
        (hsInner (W - W0) (modOp (σ := P) hQ (W - W0) + (s : ℂ) • (W - W0))).re := by
  intro A W0
  have hW0_eq : modOp (σ := P) hQ W0 + (s : ℂ) • W0 = (s : ℂ) • A := by
    have h1 := modOp_add_smul_modRes hP hQ hs A
    have h2 : modOp (σ := P) hQ W0 = (s : ℂ) • modOp (σ := P) hQ (modRes hP hQ s A) := by
      simp only [W0, modOp, Matrix.mul_smul, Matrix.smul_mul]
    rw [h2, ← smul_add, h1]
  have hlin_mod : ∀ X Y : Matrix k k ℂ,
      modOp (σ := P) hQ (X - Y) = modOp (σ := P) hQ X - modOp (σ := P) hQ Y := fun X Y => by
    simp only [modOp, Matrix.mul_sub, Matrix.sub_mul]
  have hinner_add_r : ∀ X Y Z : Matrix k k ℂ, hsInner X (Y + Z) = hsInner X Y + hsInner X Z :=
    fun X Y Z => by simp only [hsInner, Matrix.mul_add, Matrix.trace_add]
  have hinner_sub_r : ∀ X Y Z : Matrix k k ℂ, hsInner X (Y - Z) = hsInner X Y - hsInner X Z :=
    fun X Y Z => by simp only [hsInner, Matrix.mul_sub, Matrix.trace_sub]
  have hinner_sub_l : ∀ X Y Z : Matrix k k ℂ, hsInner (X - Y) Z = hsInner X Z - hsInner Y Z :=
    fun X Y Z => by simp only [hsInner, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]
  have hinner_smul_r : ∀ (c : ℂ) (X Y : Matrix k k ℂ), hsInner X (c • Y) = c * hsInner X Y :=
    fun c X Y => by simp only [hsInner, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hW0_val : (hsInner W0 (modOp (σ := P) hQ W0 + (s : ℂ) • W0)).re =
      s * (hsInner W0 A).re := by
    rw [hW0_eq, hinner_smul_r (s : ℂ) W0 A, Complex.re_ofReal_mul]
  have hW0_val2 : (hsInner A (modOp (σ := P) hQ W0)).re =
      s * (hsInner A (modOp (σ := P) hQ (modRes hP hQ s A))).re := by
    have h2 : modOp (σ := P) hQ W0 = (s : ℂ) • modOp (σ := P) hQ (modRes hP hQ s A) := by
      simp only [W0, modOp, Matrix.mul_smul, Matrix.smul_mul]
    rw [h2, hinner_smul_r (s : ℂ) A _, Complex.re_ofReal_mul]
  have hA_val : (hsInner A (modOp (σ := P) hQ W0 + (s : ℂ) • W0)).re =
      s * (hsInner A A).re := by
    rw [hW0_eq, hinner_smul_r (s : ℂ) A A, Complex.re_ofReal_mul]
  have hexp_R : (hsInner (W - W0) (modOp (σ := P) hQ (W - W0) + (s : ℂ) • (W - W0))).re =
      (hsInner W (modOp (σ := P) hQ W)).re + s * (hsInner W W).re -
        2 * s * (hsInner W A).re + s * (hsInner W0 A).re := by
    have h1 : modOp (σ := P) hQ (W - W0) + (s : ℂ) • (W - W0) =
        (modOp (σ := P) hQ W + (s : ℂ) • W) - (s : ℂ) • A := by
      rw [hlin_mod, smul_sub, ← hW0_eq]; abel
    rw [h1, hinner_sub_r, hinner_sub_l, hinner_sub_l, Complex.sub_re, Complex.sub_re,
      Complex.sub_re, hinner_add_r, hinner_add_r, hinner_smul_r (s : ℂ) W W,
      hinner_smul_r (s : ℂ) W0 W, hinner_smul_r (s : ℂ) W A, hinner_smul_r (s : ℂ) W0 A,
      Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have hsym1 : (hsInner W0 (modOp (σ := P) hQ W)).re =
        (hsInner W (modOp (σ := P) hQ W0)).re := by
      rw [hsInner_modOp_symm hP hQ W0 W, hsInner_re_symm]
    have hsym2 : (hsInner W0 W).re = (hsInner W W0).re := hsInner_re_symm W0 W
    have hW_dot : (hsInner W (modOp (σ := P) hQ W0)).re + s * (hsInner W W0).re =
        s * (hsInner W A).re := by
      have h3 := congrArg Complex.re (congrArg (hsInner W) hW0_eq)
      rw [hinner_add_r, hinner_smul_r (s : ℂ) W W0, hinner_smul_r (s : ℂ) W A, Complex.add_re,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h3
      exact h3
    rw [hsym1, hsym2]
    linarith
  have hexp_L : (hsInner (A - W) (A - W)).re =
      (hsInner A A).re - 2 * (hsInner W A).re + (hsInner W W).re := by
    rw [hinner_sub_l, hinner_sub_r, hinner_sub_r, Complex.sub_re, Complex.sub_re,
      Complex.sub_re, hsInner_re_symm A W]
    ring
  have hA_split : (hsInner A (modOp (σ := P) hQ W0)).re + s * (hsInner A W0).re =
      s * (hsInner A A).re := by
    rw [← hA_val, hinner_add_r, hinner_smul_r (s : ℂ) A W0, Complex.add_re, Complex.re_ofReal_mul]
  rw [hexp_R, hexp_L, ← hW0_val2]
  rw [hsInner_re_symm W0 A]
  linarith

private lemma log_kernel_term_intervalIntegrable {k : Type*} [Fintype k]
    {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) (α w : k → k → ℝ)
    (hα : ∀ i j, 0 < α i j) (i j : k) :
    IntervalIntegrable
      (fun s => w i j * ((α i j / (α i j + s) - 1 / (1 + s)) / s))
      MeasureTheory.volume ε R := by
  refine ContinuousOn.intervalIntegrable fun s hs => ?_
  have hspos : 0 < s := lt_of_lt_of_le (lt_min hε hR) (by
    rcases le_total ε R with hle | hle
    · rw [Set.uIcc_of_le hle] at hs; exact (min_le_left _ _).trans hs.1
    · rw [Set.uIcc_of_ge hle] at hs; exact (min_le_right _ _).trans hs.1)
  exact (continuousAt_const.mul ((((continuousAt_const.div
    (continuousAt_const.add continuousAt_id) (show α i j + id s ≠ 0 by dsimp; linarith [hα i j])).sub
    (continuousAt_const.div (continuousAt_const.add continuousAt_id)
      (show (1 : ℝ) + id s ≠ 0 by dsimp; linarith))).div
    continuousAt_id hspos.ne'))).continuousWithinAt

private lemma tendsto_finset_sum_pr {ι α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} (s : Finset ι) {f : ι → α → E} {a : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_finset_sum_pr {ι α E : Type*} [TopologicalSpace α]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] {x : α} (s : Finset ι)
    {f : ι → α → E} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x :=
  tendsto_finset_sum_pr s hf

private lemma intervalIntegrable_finset_sum_pr {ι E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (s : Finset ι) {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact intervalIntegrable_const
  | @insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_pr {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (s : Finset ι) {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, intervalIntegral.integral_zero]
  | @insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    rw [intervalIntegral.integral_add (hf j (Finset.mem_insert_self j t))
      (intervalIntegrable_finset_sum_pr t fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem petz_exact_recovery_iff (T : CPTPMap m n) {ρ σ : MState m}
    (hρ : ρ.m.PosDef) (hσ : σ.m.PosDef) (hTρ : (T ρ).m.PosDef) (hTσ : (T σ).m.PosDef) :
    qRelativeEnt (T ρ) (T σ) = qRelativeEnt ρ σ ↔
      petzRecoveryCPTP T hσ hTσ (T ρ) = ρ := by
  constructor
  · intro heq
    have hker : σ.M.ker ≤ ρ.M.ker := by
      intro x hx
      rw [HermitianMat.ker, LinearMap.mem_ker] at hx ⊢
      have hx0 : x.ofLp = 0 := hσ.mulVec_injective ((congrArg WithLp.ofLp hx).trans (Matrix.mulVec_zero _).symm)
      apply WithLp.ofLp_injective 2
      change ρ.m *ᵥ x.ofLp = 0
      rw [hx0, Matrix.mulVec_zero]
    have hkerT : (T σ).M.ker ≤ (T ρ).M.ker := by
      intro x hx
      rw [HermitianMat.ker, LinearMap.mem_ker] at hx ⊢
      have hx0 : x.ofLp = 0 := hTσ.mulVec_injective ((congrArg WithLp.ofLp hx).trans (Matrix.mulVec_zero _).symm)
      apply WithLp.ofLp_injective 2
      change (T ρ).m *ᵥ x.ofLp = 0
      rw [hx0, Matrix.mulVec_zero]
    have hre_eq : ⟪(T ρ).M, (T ρ).M.log - (T σ).M.log⟫ = ⟪ρ.M, ρ.M.log - σ.M.log⟫ := by
      unfold qRelativeEnt at heq
      simp only [hker, hkerT, ↓reduceIte] at heq
      have hnn1 := relative_inner_nonneg (T ρ) (T σ) hkerT
      have hnn2 := relative_inner_nonneg ρ σ hker
      exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp heq
    let Vρ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ :=
      { toFun := fun B => adjointMap T.map (B * posDefCpow hTρ ((-2⁻¹ : ℝ) : ℂ)) *
          posDefCpow hρ ((2⁻¹ : ℝ) : ℂ)
        map_add' := fun B₁ B₂ => by simp only [Matrix.add_mul, map_add]
        map_smul' := fun c B => by simp only [Matrix.smul_mul, map_smul, RingHom.id_apply] }
    have hρ_half_H : (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ))ᴴ = posDefCpow hρ ((2⁻¹ : ℝ) : ℂ) := by
      simp [conjTranspose_posDefCpow]
    have hTρ_nhalf_H : (posDefCpow hTρ ((-2⁻¹ : ℝ) : ℂ))ᴴ = posDefCpow hTρ ((-2⁻¹ : ℝ) : ℂ) := by
      simp [conjTranspose_posDefCpow]
    have hVρ_unit : Vρ (posDefCpow hTρ ((2⁻¹ : ℝ) : ℂ)) = posDefCpow hρ ((2⁻¹ : ℝ) : ℂ) := by
      change adjointMap T.map (posDefCpow hTρ ((2⁻¹ : ℝ) : ℂ) * posDefCpow hTρ ((-2⁻¹ : ℝ) : ℂ)) *
        posDefCpow hρ ((2⁻¹ : ℝ) : ℂ) = _
      rw [← posDefCpow_add hTρ,
        show ((2⁻¹ : ℝ) : ℂ) + ((-2⁻¹ : ℝ) : ℂ) = 0 by push_cast; norm_num,
        posDefCpow_zero hTρ, adjointMap_one (cptp_isTracePreservingMap T), Matrix.one_mul]
    have hVρ_contr : ∀ B : Matrix n n ℂ,
        (hsInner (Vρ B) (Vρ B)).re ≤ (hsInner B B).re := fun B => by
      let Rρ : Matrix m m ℂ := posDefCpow hρ ((2⁻¹ : ℝ) : ℂ)
      let Qρ : Matrix n n ℂ := posDefCpow hTρ ((-2⁻¹ : ℝ) : ℂ)
      let Y : Matrix n n ℂ := B * Qρ
      let AY : Matrix m m ℂ := adjointMap T.map Y
      have hks := adjointMap_kadison_schwarz T Y
      have htr_nn : 0 ≤ (ρ.m * (adjointMap T.map (Yᴴ * Y) - AYᴴ * AY)).trace.re :=
        posDef_trace_mul_posSemidef_re_nonneg hρ hks
      have hRR : Rρ * Rρ = ρ.m := by
        simp only [Rρ, ← posDefCpow_add hρ,
          show ((2⁻¹ : ℝ) : ℂ) + ((2⁻¹ : ℝ) : ℂ) = 1 by push_cast; norm_num, posDefCpow_one hρ]
      have hQ_sq : Qρ * (T ρ).m * Qρ = 1 := by
        simp only [Qρ]
        conv_lhs => arg 1; arg 2; rw [← posDefCpow_one hTρ]
        rw [← posDefCpow_add hTρ, ← posDefCpow_add hTρ,
          show ((-2⁻¹ : ℝ) : ℂ) + 1 + ((-2⁻¹ : ℝ) : ℂ) = 0 by push_cast; norm_num, posDefCpow_zero hTρ]
      have h1 : (ρ.m * (AYᴴ * AY)).trace = hsInner (Vρ B) (Vρ B) :=
        trace_vrho_contr_aux Rρ ρ.m AY hρ_half_H hRR
      have h2 : (ρ.m * adjointMap T.map (Yᴴ * Y)).trace = hsInner B B := by
        rw [Matrix.trace_mul_comm, trace_adjointMap_mul]
        exact trace_vrho_rhs_aux Qρ (T ρ).m B hTρ_nhalf_H hQ_sq
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, h2, h1] at htr_nn
      linarith
    have hVρ_mod : ∀ B : Matrix n n ℂ,
        (hsInner (Vρ B) (modOp (σ := σ.m) hρ (Vρ B))).re ≤
          (hsInner B (modOp (σ := (T σ).m) hTρ B)).re := fun B => by
      let Rρ : Matrix m m ℂ := posDefCpow hρ ((2⁻¹ : ℝ) : ℂ)
      let Pρ : Matrix m m ℂ := posDefCpow hρ (-1 : ℂ)
      let Qρ : Matrix n n ℂ := posDefCpow hTρ ((-2⁻¹ : ℝ) : ℂ)
      let Y : Matrix n n ℂ := B * Qρ
      let AY : Matrix m m ℂ := adjointMap T.map Y
      have hks := adjointMap_kadison_schwarz_right T Y
      have htr_nn : 0 ≤ (σ.m * (adjointMap T.map (Y * Yᴴ) - AY * AYᴴ)).trace.re :=
        posDef_trace_mul_posSemidef_re_nonneg hσ hks
      have hinv : Rρ * Pρ * Rρ = 1 := by
        simp only [Rρ, Pρ, ← posDefCpow_add hρ,
          show ((2⁻¹ : ℝ) : ℂ) + (-1 : ℂ) + ((2⁻¹ : ℝ) : ℂ) = 0 by push_cast; norm_num,
          posDefCpow_zero hρ]
      have h1 : (σ.m * (AY * AYᴴ)).trace = hsInner (Vρ B) (modOp (σ := σ.m) hρ (Vρ B)) :=
        trace_vrho_mod_lhs_aux Rρ Pρ σ.m AY hρ_half_H hinv
      have h2 : (σ.m * adjointMap T.map (Y * Yᴴ)).trace =
          hsInner B (modOp (σ := (T σ).m) hTρ B) := by
        rw [Matrix.trace_mul_comm, trace_adjointMap_mul]
        have hsq : Qρ * Qρ = posDefCpow hTρ (-1 : ℂ) := by
          simp only [Qρ, ← posDefCpow_add hTρ, show ((-2⁻¹ : ℝ) : ℂ) + ((-2⁻¹ : ℝ) : ℂ) = (-1 : ℂ) by
            push_cast; norm_num]
        exact trace_vrho_mod_rhs_aux Qρ (posDefCpow hTρ (-1 : ℂ)) (T σ).m B hTρ_nhalf_H hsq
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, h2, h1] at htr_nn
      linarith
    let δ : ℝ → ℝ := fun s =>
      (hsInner (posDefCpow hTρ ((2⁻¹ : ℝ) : ℂ))
        (modOp (σ := (T σ).m) hTρ (modRes hTσ hTρ s (posDefCpow hTρ ((2⁻¹ : ℝ) : ℂ))))).re -
      (hsInner (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ))
        (modOp (σ := σ.m) hρ (modRes hσ hρ s (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ))))).re
    have hδ_quad : ∀ s : ℝ, 0 < s →
        let w := (s : ℂ) • modRes hσ hρ s (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ))
        let wT := (s : ℂ) • modRes hTσ hTρ s (posDefCpow hTρ ((2⁻¹ : ℝ) : ℂ))
        0 ≤ (hsInner (Vρ wT - w) (modOp (σ := σ.m) hρ (Vρ wT - w) + (s : ℂ) • (Vρ wT - w))).re ∧
        (hsInner (Vρ wT - w) (modOp (σ := σ.m) hρ (Vρ wT - w) + (s : ℂ) • (Vρ wT - w))).re ≤
          s * δ s := by
      intro s hs w wT
      have hL := modOp_quad_identity hσ hρ hs (Vρ wT)
      have hR := modOp_quad_identity hTσ hTρ hs wT
      dsimp only at hL hR
      have hR0 : (hsInner (wT - wT) (modOp (σ := (T σ).m) hTρ (wT - wT) + (s : ℂ) • (wT - wT))).re = 0 := by
        simp only [sub_self, hsInner, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.trace_zero,
          Complex.zero_re]
      change (hsInner wT (modOp (σ := (T σ).m) hTρ wT)).re +
          s * (hsInner (posDefCpow hTρ ((2⁻¹ : ℝ) : ℂ) - wT) (posDefCpow hTρ ((2⁻¹ : ℝ) : ℂ) - wT)).re =
          s * (hsInner (posDefCpow hTρ ((2⁻¹ : ℝ) : ℂ))
            (modOp (σ := (T σ).m) hTρ (modRes hTσ hTρ s (posDefCpow hTρ ((2⁻¹ : ℝ) : ℂ))))).re +
          (hsInner (wT - wT) (modOp (σ := (T σ).m) hTρ (wT - wT) + (s : ℂ) • (wT - wT))).re at hR
      rw [hR0, add_zero] at hR
      have hsub_V : posDefCpow hρ ((2⁻¹ : ℝ) : ℂ) - Vρ wT = Vρ (posDefCpow hTρ ((2⁻¹ : ℝ) : ℂ) - wT) := by
        rw [map_sub, hVρ_unit]
      have h1 : (hsInner (Vρ wT) (modOp (σ := σ.m) hρ (Vρ wT))).re ≤
          (hsInner wT (modOp (σ := (T σ).m) hTρ wT)).re := hVρ_mod wT
      have h2 : (hsInner (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ) - Vρ wT)
          (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ) - Vρ wT)).re ≤
          (hsInner (posDefCpow hTρ ((2⁻¹ : ℝ) : ℂ) - wT) (posDefCpow hTρ ((2⁻¹ : ℝ) : ℂ) - wT)).re := by
        rw [hsub_V]; exact hVρ_contr _
      refine ⟨(hsInner_modOp_add_smul_pos hσ hρ hs _).1, ?_⟩
      dsimp only [w, δ]
      nlinarith
    have hδ_nn : ∀ s : ℝ, 0 < s → 0 ≤ δ s := fun s hs => by
      have hq := hδ_quad s hs
      dsimp only at hq
      nlinarith
    have hδ_int : ∀ ε R : ℝ, 0 < ε → 0 < R →
        ∫ s in ε..R, δ s / s =
          (∑ i : n, ∑ j : n,
            hTρ.isHermitian.eigenvalues j *
              ‖⟪hTσ.isHermitian.eigenvectorBasis i, hTρ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 *
              Real.log ((R + 1) / (ε + 1) *
                ((ε + hTσ.isHermitian.eigenvalues i / hTρ.isHermitian.eigenvalues j) /
                 (R + hTσ.isHermitian.eigenvalues i / hTρ.isHermitian.eigenvalues j)))) -
          (∑ i : m, ∑ j : m,
            hρ.isHermitian.eigenvalues j *
              ‖⟪hσ.isHermitian.eigenvectorBasis i, hρ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 *
              Real.log ((R + 1) / (ε + 1) *
                ((ε + hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j) /
                 (R + hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j)))) := by
      intro ε R hε hR
      have hpt : ∀ s ∈ Set.uIcc ε R, δ s / s =
          (∑ i : n, ∑ j : n,
            hTρ.isHermitian.eigenvalues j *
              ‖⟪hTσ.isHermitian.eigenvectorBasis i, hTρ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 *
              (((hTσ.isHermitian.eigenvalues i / hTρ.isHermitian.eigenvalues j) /
                (hTσ.isHermitian.eigenvalues i / hTρ.isHermitian.eigenvalues j + s) -
                1 / (1 + s)) / s)) -
          (∑ i : m, ∑ j : m,
            hρ.isHermitian.eigenvalues j *
              ‖⟪hσ.isHermitian.eigenvectorBasis i, hρ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 *
              (((hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j) /
                (hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j + s) -
                1 / (1 + s)) / s)) := by
        intro s hs
        have hspos : 0 < s := lt_of_lt_of_le (lt_min hε hR) (by
          rcases le_total ε R with hle | hle
          · rw [Set.uIcc_of_le hle] at hs; exact (min_le_left _ _).trans hs.1
          · rw [Set.uIcc_of_ge hle] at hs; exact (min_le_right _ _).trans hs.1)
        have h1 := hsInner_sqrt_modOp_modRes hTσ hTρ s
        have h2 := hsInner_sqrt_modOp_modRes hσ hρ s
        have hw1 := sum_mod_weights_eq_one hTρ hTσ
        have hw2 := sum_mod_weights_eq_one hρ hσ
        dsimp only [δ]
        rw [h1, h2]
        simp_rw [sub_div, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, hw2, one_mul]
        simp_rw [← mul_div_assoc, ← Finset.sum_div]
        ring
      rw [intervalIntegral.integral_congr hpt]
      have hαT : ∀ i j : n, 0 < hTσ.isHermitian.eigenvalues i / hTρ.isHermitian.eigenvalues j :=
        fun i j => div_pos (hTσ.eigenvalues_pos i) (hTρ.eigenvalues_pos j)
      have hαM : ∀ i j : m, 0 < hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j :=
        fun i j => div_pos (hσ.eigenvalues_pos i) (hρ.eigenvalues_pos j)
      have hintT : ∀ i j : n, IntervalIntegrable
          (fun s => (hTρ.isHermitian.eigenvalues j *
            ‖⟪hTσ.isHermitian.eigenvectorBasis i, hTρ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2) *
            (((hTσ.isHermitian.eigenvalues i / hTρ.isHermitian.eigenvalues j) /
              (hTσ.isHermitian.eigenvalues i / hTρ.isHermitian.eigenvalues j + s) -
              1 / (1 + s)) / s)) MeasureTheory.volume ε R :=
        log_kernel_term_intervalIntegrable hε hR _ _ hαT
      have hintM : ∀ i j : m, IntervalIntegrable
          (fun s => (hρ.isHermitian.eigenvalues j *
            ‖⟪hσ.isHermitian.eigenvectorBasis i, hρ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2) *
            (((hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j) /
              (hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j + s) -
              1 / (1 + s)) / s)) MeasureTheory.volume ε R :=
        log_kernel_term_intervalIntegrable hε hR _ _ hαM
      rw [intervalIntegral.integral_sub
        (intervalIntegrable_finset_sum_pr Finset.univ fun i _ =>
          intervalIntegrable_finset_sum_pr Finset.univ fun j _ => hintT i j)
        (intervalIntegrable_finset_sum_pr Finset.univ fun i _ =>
          intervalIntegrable_finset_sum_pr Finset.univ fun j _ => hintM i j)]
      congr 1
      · rw [integral_finset_sum_pr Finset.univ fun i _ =>
          intervalIntegrable_finset_sum_pr Finset.univ fun j _ => hintT i j]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finset_sum_pr Finset.univ fun j _ => hintT i j]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral_log_kernel (hαT i j) hε hR]
      · rw [integral_finset_sum_pr Finset.univ fun i _ =>
          intervalIntegrable_finset_sum_pr Finset.univ fun j _ => hintM i j]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finset_sum_pr Finset.univ fun j _ => hintM i j]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral_log_kernel (hαM i j) hε hR]
    have hδ_tendsto : Tendsto (fun k : ℕ => ∫ s in (((k : ℝ) + 1)⁻¹)..((k : ℝ) + 1), δ s / s)
        atTop (𝓝 (⟪ρ.M, ρ.M.log - σ.M.log⟫ - ⟪(T ρ).M, (T ρ).M.log - (T σ).M.log⟫)) := by
      have hrew : ∀ k : ℕ, ∫ s in (((k : ℝ) + 1)⁻¹)..((k : ℝ) + 1), δ s / s =
          (∑ i : n, ∑ j : n,
            hTρ.isHermitian.eigenvalues j *
              ‖⟪hTσ.isHermitian.eigenvectorBasis i, hTρ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 *
              Real.log ((((k : ℝ) + 1) + 1) / (((k : ℝ) + 1)⁻¹ + 1) *
                ((((k : ℝ) + 1)⁻¹ + hTσ.isHermitian.eigenvalues i / hTρ.isHermitian.eigenvalues j) /
                 (((k : ℝ) + 1) + hTσ.isHermitian.eigenvalues i / hTρ.isHermitian.eigenvalues j)))) -
          (∑ i : m, ∑ j : m,
            hρ.isHermitian.eigenvalues j *
              ‖⟪hσ.isHermitian.eigenvectorBasis i, hρ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 *
              Real.log ((((k : ℝ) + 1) + 1) / (((k : ℝ) + 1)⁻¹ + 1) *
                ((((k : ℝ) + 1)⁻¹ + hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j) /
                 (((k : ℝ) + 1) + hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j)))) :=
        fun k => hδ_int (((k : ℝ) + 1)⁻¹) ((k : ℝ) + 1) (by positivity) (by positivity)
      simp_rw [hrew]
      have h1 : Tendsto (fun k : ℕ => ∑ i : n, ∑ j : n,
          hTρ.isHermitian.eigenvalues j *
            ‖⟪hTσ.isHermitian.eigenvectorBasis i, hTρ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 *
            Real.log ((((k : ℝ) + 1) + 1) / (((k : ℝ) + 1)⁻¹ + 1) *
              ((((k : ℝ) + 1)⁻¹ + hTσ.isHermitian.eigenvalues i / hTρ.isHermitian.eigenvalues j) /
               (((k : ℝ) + 1) + hTσ.isHermitian.eigenvalues i / hTρ.isHermitian.eigenvalues j))))
          atTop (𝓝 (-⟪(T ρ).M, (T ρ).M.log - (T σ).M.log⟫)) := by
        rw [relative_inner_eq_mod_log_sum hTρ hTσ]
        simp_rw [← Finset.sum_neg_distrib, ← mul_neg, neg_neg]
        exact tendsto_finset_sum_pr _ fun i _ => tendsto_finset_sum_pr _ fun j _ =>
          tendsto_const_nhds.mul (tendsto_log_kernel _ (div_pos (hTσ.eigenvalues_pos i) (hTρ.eigenvalues_pos j)))
      have h2 : Tendsto (fun k : ℕ => ∑ i : m, ∑ j : m,
          hρ.isHermitian.eigenvalues j *
            ‖⟪hσ.isHermitian.eigenvectorBasis i, hρ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 *
            Real.log ((((k : ℝ) + 1) + 1) / (((k : ℝ) + 1)⁻¹ + 1) *
              ((((k : ℝ) + 1)⁻¹ + hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j) /
               (((k : ℝ) + 1) + hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j))))
          atTop (𝓝 (-⟪ρ.M, ρ.M.log - σ.M.log⟫)) := by
        rw [relative_inner_eq_mod_log_sum hρ hσ]
        simp_rw [← Finset.sum_neg_distrib, ← mul_neg, neg_neg]
        exact tendsto_finset_sum_pr _ fun i _ => tendsto_finset_sum_pr _ fun j _ =>
          tendsto_const_nhds.mul (tendsto_log_kernel _ (div_pos (hσ.eigenvalues_pos i) (hρ.eigenvalues_pos j)))
      have hsub := h1.sub h2
      simpa only [sub_neg_eq_add, neg_add_eq_sub] using hsub
    have hδ_zero : ∀ s : ℝ, 0 < s → δ s = 0 := by
      have hcont : ContinuousOn (fun s => δ s / s) (Set.Ioi 0) := by
        intro s hs
        have h1 : ∀ u ∈ Set.Ioi (0 : ℝ), δ u / u =
            ((∑ i : n, ∑ j : n,
              hTρ.isHermitian.eigenvalues j *
                ‖⟪hTσ.isHermitian.eigenvectorBasis i, hTρ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 *
                ((hTσ.isHermitian.eigenvalues i / hTρ.isHermitian.eigenvalues j) /
                  (hTσ.isHermitian.eigenvalues i / hTρ.isHermitian.eigenvalues j + u))) -
            (∑ i : m, ∑ j : m,
              hρ.isHermitian.eigenvalues j *
                ‖⟪hσ.isHermitian.eigenvectorBasis i, hρ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 *
                ((hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j) /
                  (hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j + u)))) / u :=
          fun u _ => by dsimp only [δ]; rw [hsInner_sqrt_modOp_modRes hTσ hTρ u, hsInner_sqrt_modOp_modRes hσ hρ u]
        have hcd : ContinuousAt (fun u =>
            ((∑ i : n, ∑ j : n,
              hTρ.isHermitian.eigenvalues j *
                ‖⟪hTσ.isHermitian.eigenvectorBasis i, hTρ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 *
                ((hTσ.isHermitian.eigenvalues i / hTρ.isHermitian.eigenvalues j) /
                  (hTσ.isHermitian.eigenvalues i / hTρ.isHermitian.eigenvalues j + u))) -
            (∑ i : m, ∑ j : m,
              hρ.isHermitian.eigenvalues j *
                ‖⟪hσ.isHermitian.eigenvectorBasis i, hρ.isHermitian.eigenvectorBasis j⟫_ℂ‖ ^ 2 *
                ((hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j) /
                  (hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j + u)))) / u) s := by
          refine ((continuousAt_finset_sum_pr _ fun i _ => continuousAt_finset_sum_pr _ fun j _ =>
            continuousAt_const.mul (continuousAt_const.div (continuousAt_const.add continuousAt_id)
              (show _ + id s ≠ 0 by dsimp; linarith [div_pos (hTσ.eigenvalues_pos i) (hTρ.eigenvalues_pos j), Set.mem_Ioi.mp hs]))).sub
            (continuousAt_finset_sum_pr _ fun i _ => continuousAt_finset_sum_pr _ fun j _ =>
              continuousAt_const.mul (continuousAt_const.div (continuousAt_const.add continuousAt_id)
                (show _ + id s ≠ 0 by dsimp; linarith [div_pos (hσ.eigenvalues_pos i) (hρ.eigenvalues_pos j), Set.mem_Ioi.mp hs])))).div
            continuousAt_id (Set.mem_Ioi.mp hs).ne'
        exact (hcd.congr (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun u hu => (h1 u hu).symm)).continuousWithinAt
      intro s₀ hs₀
      by_contra hne
      have hpos : 0 < δ s₀ / s₀ := div_pos (lt_of_le_of_ne (hδ_nn s₀ hs₀) (Ne.symm hne)) hs₀
      have hca : ContinuousAt (fun s => δ s / s) s₀ := hcont.continuousAt (isOpen_Ioi.mem_nhds hs₀)
      obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hca (δ s₀ / s₀ / 2) (by positivity)
      let a : ℝ := max (s₀ / 2) (s₀ - r / 2)
      let b : ℝ := s₀ + r / 2
      have ha_pos : 0 < a := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hab : a < b := by
        have h1 : s₀ / 2 < s₀ + r / 2 := by linarith
        have h2 : s₀ - r / 2 < s₀ + r / 2 := by linarith
        exact max_lt h1 h2
      have hlow : ∀ s ∈ Set.Icc a b, δ s₀ / s₀ / 2 ≤ δ s / s := fun s hs => by
        have hdist : dist s s₀ < r := by
          rw [Real.dist_eq, abs_lt]
          have h1 : s₀ - r / 2 ≤ a := le_max_right _ _
          have h2 : s ≤ s₀ + r / 2 := hs.2
          constructor <;> linarith [hs.1, h1, h2]
        have hclose := hr hdist
        rw [Real.dist_eq] at hclose
        linarith [(abs_lt.mp hclose).1]
      have hint_pos : 0 < ∫ s in a..b, δ s / s := by
        have h1 : (b - a) * (δ s₀ / s₀ / 2) ≤ ∫ s in a..b, δ s / s := by
          have hci : IntervalIntegrable (fun s => δ s / s) MeasureTheory.volume a b :=
            (hcont.mono fun s hs => by
              rw [Set.uIcc_of_le hab.le] at hs; exact lt_of_lt_of_le ha_pos hs.1).intervalIntegrable
          have hle := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hci hlow
          simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
          exact hle
        exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hab) (by positivity)) h1
      have hint_le0 : ∫ s in a..b, δ s / s ≤ 0 := by
        have hev : ∀ᶠ k : ℕ in atTop,
            ∫ s in a..b, δ s / s ≤ ∫ s in (((k : ℝ) + 1)⁻¹)..((k : ℝ) + 1), δ s / s := by
          obtain ⟨N, hN⟩ := exists_nat_gt (max a⁻¹ b)
          refine Filter.eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
          have hk1 : max a⁻¹ b < (k : ℝ) + 1 := by
            have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
            linarith
          have ha_ge : ((k : ℝ) + 1)⁻¹ ≤ a := by
            have h1 : a⁻¹ < (k : ℝ) + 1 := lt_of_le_of_lt (le_max_left _ _) hk1
            exact (inv_le_comm₀ ha_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp h1.le
          have hb_le : b ≤ (k : ℝ) + 1 := (le_max_right _ _).trans hk1.le
          have hci_full : ∀ x y : ℝ, 0 < x → x ≤ y →
              IntervalIntegrable (fun s => δ s / s) MeasureTheory.volume x y := fun x y hx hxy =>
            (hcont.mono fun s hs => by
              rw [Set.uIcc_of_le hxy] at hs; exact lt_of_lt_of_le hx hs.1).intervalIntegrable
          have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
            (hci_full (((k : ℝ) + 1)⁻¹) a (by positivity) ha_ge)
            (hci_full a b ha_pos hab.le)).symm
          have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
            (hci_full (((k : ℝ) + 1)⁻¹) b (by positivity) (ha_ge.trans hab.le))
            (hci_full b ((k : ℝ) + 1) (ha_pos.trans hab) hb_le)).symm
          have hnn1 : 0 ≤ ∫ s in (((k : ℝ) + 1)⁻¹)..a, δ s / s :=
            intervalIntegral.integral_nonneg ha_ge fun s hs =>
              div_nonneg (hδ_nn s (lt_of_lt_of_le (by positivity) hs.1))
                (le_of_lt (lt_of_lt_of_le (by positivity) hs.1))
          have hnn2 : 0 ≤ ∫ s in b..((k : ℝ) + 1), δ s / s :=
            intervalIntegral.integral_nonneg hb_le fun s hs =>
              div_nonneg (hδ_nn s (lt_of_lt_of_le (ha_pos.trans hab) hs.1))
                (le_of_lt (lt_of_lt_of_le (ha_pos.trans hab) hs.1))
          linarith
        have hlim0 : Tendsto (fun k : ℕ => ∫ s in (((k : ℝ) + 1)⁻¹)..((k : ℝ) + 1), δ s / s)
            atTop (𝓝 0) := by
          rw [hre_eq, sub_self] at hδ_tendsto
          exact hδ_tendsto
        exact ge_of_tendsto hlim0 hev
      linarith
    have hres_eq : ∀ s : ℝ, 0 < s →
        Vρ (modRes hTσ hTρ s (posDefCpow hTρ ((2⁻¹ : ℝ) : ℂ))) =
          modRes hσ hρ s (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ)) := by
      intro s hs
      have hq := hδ_quad s hs
      rw [hδ_zero s hs, mul_zero] at hq
      have h0 : (hsInner (Vρ ((s : ℂ) • modRes hTσ hTρ s (posDefCpow hTρ ((2⁻¹ : ℝ) : ℂ))) -
          (s : ℂ) • modRes hσ hρ s (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ)))
          (modOp (σ := σ.m) hρ (Vρ ((s : ℂ) • modRes hTσ hTρ s (posDefCpow hTρ ((2⁻¹ : ℝ) : ℂ))) -
            (s : ℂ) • modRes hσ hρ s (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ))) +
          (s : ℂ) • (Vρ ((s : ℂ) • modRes hTσ hTρ s (posDefCpow hTρ ((2⁻¹ : ℝ) : ℂ))) -
            (s : ℂ) • modRes hσ hρ s (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ))))).re = 0 :=
        le_antisymm hq.2 hq.1
      have hsub0 := (hsInner_modOp_add_smul_pos hσ hρ hs _).2 h0
      have hsmul_eq : (s : ℂ) • Vρ (modRes hTσ hTρ s (posDefCpow hTρ ((2⁻¹ : ℝ) : ℂ))) =
          (s : ℂ) • modRes hσ hρ s (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ)) := by
        rw [← map_smul]
        exact sub_eq_zero.mp hsub0
      exact smul_right_injective (Matrix m m ℂ) (Complex.ofReal_ne_zero.mpr hs.ne') hsmul_eq
    have hsqrt_eq : Vρ (posDefCpow hTσ ((-2⁻¹ : ℝ) : ℂ) * (T ρ).m) =
        posDefCpow hσ ((-2⁻¹ : ℝ) : ℂ) * ρ.m := by
      have hcont_V : Continuous (Vρ : Matrix n n ℂ → Matrix m m ℂ) :=
        LinearMap.continuous_of_finiteDimensional Vρ
      have hseq_eq : ∀ k : ℕ,
          Vρ (∑ i : n, ∑ j : n,
            ((2 / Real.sqrt (hTσ.isHermitian.eigenvalues i / hTρ.isHermitian.eigenvalues j) *
              (Real.arctan (Real.sqrt (((k : ℝ) + 1) /
                (hTσ.isHermitian.eigenvalues i / hTρ.isHermitian.eigenvalues j))) -
               Real.arctan (Real.sqrt (((k : ℝ) + 1)⁻¹ /
                (hTσ.isHermitian.eigenvalues i / hTρ.isHermitian.eigenvalues j)))) : ℝ) : ℂ) •
              (hsInner (modBasis hTσ hTρ i j) (posDefCpow hTρ ((2⁻¹ : ℝ) : ℂ)) •
                modBasis hTσ hTρ i j)) =
          ∑ i : m, ∑ j : m,
            ((2 / Real.sqrt (hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j) *
              (Real.arctan (Real.sqrt (((k : ℝ) + 1) /
                (hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j))) -
               Real.arctan (Real.sqrt (((k : ℝ) + 1)⁻¹ /
                (hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j)))) : ℝ) : ℂ) •
              (hsInner (modBasis hσ hρ i j) (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ)) •
                modBasis hσ hρ i j) := by
        intro k
        let ε : ℝ := ((k : ℝ) + 1)⁻¹
        let R : ℝ := (k : ℝ) + 1
        have hε : 0 < ε := by positivity
        have hR : 0 < R := by positivity
        ext a b
        have hpt : ∀ s ∈ Set.uIcc ε R,
            ((Real.sqrt s)⁻¹ : ℂ) * (Vρ (modRes hTσ hTρ s (posDefCpow hTρ ((2⁻¹ : ℝ) : ℂ))) a b) =
            ((Real.sqrt s)⁻¹ : ℂ) * (modRes hσ hρ s (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ)) a b) := by
          intro s hs
          have hspos : 0 < s := lt_of_lt_of_le (lt_min hε hR) (by
            rcases le_total ε R with hle | hle
            · rw [Set.uIcc_of_le hle] at hs; exact (min_le_left _ _).trans hs.1
            · rw [Set.uIcc_of_ge hle] at hs; exact (min_le_right _ _).trans hs.1)
          rw [hres_eq s hspos]
        have hint := intervalIntegral.integral_congr (μ := MeasureTheory.volume) hpt
        have hci : ∀ {α : ℝ} (hα : 0 < α) (c : ℂ),
            IntervalIntegrable (fun s : ℝ => ((((Real.sqrt s)⁻¹ / (α + s) : ℝ) : ℂ)) * c)
              MeasureTheory.volume ε R := fun {α} hα c => by
          refine ContinuousOn.intervalIntegrable fun s hs => ?_
          have hspos : 0 < s := lt_of_lt_of_le (lt_min hε hR) (by
            rcases le_total ε R with hle | hle
            · rw [Set.uIcc_of_le hle] at hs; exact (min_le_left _ _).trans hs.1
            · rw [Set.uIcc_of_ge hle] at hs; exact (min_le_right _ _).trans hs.1)
          exact ((Complex.continuous_ofReal.continuousAt.comp
            ((Real.continuous_sqrt.continuousAt.inv₀ (Real.sqrt_pos.mpr hspos).ne').div
              (continuousAt_const.add continuousAt_id) (show α + id s ≠ 0 by dsimp; linarith))).mul
            continuousAt_const).continuousWithinAt
        have hL_eval : (∫ s in ε..R,
            ((Real.sqrt s)⁻¹ : ℂ) * (Vρ (modRes hTσ hTρ s (posDefCpow hTρ ((2⁻¹ : ℝ) : ℂ))) a b)) =
            (Vρ (∑ i : n, ∑ j : n,
              ((2 / Real.sqrt (hTσ.isHermitian.eigenvalues i / hTρ.isHermitian.eigenvalues j) *
                (Real.arctan (Real.sqrt (R /
                  (hTσ.isHermitian.eigenvalues i / hTρ.isHermitian.eigenvalues j))) -
                 Real.arctan (Real.sqrt (ε /
                  (hTσ.isHermitian.eigenvalues i / hTρ.isHermitian.eigenvalues j)))) : ℝ) : ℂ) •
                (hsInner (modBasis hTσ hTρ i j) (posDefCpow hTρ ((2⁻¹ : ℝ) : ℂ)) •
                  modBasis hTσ hTρ i j))) a b := by
          have hexp : ∀ s : ℝ, ((Real.sqrt s)⁻¹ : ℂ) *
              (Vρ (modRes hTσ hTρ s (posDefCpow hTρ ((2⁻¹ : ℝ) : ℂ))) a b) =
              ∑ i : n, ∑ j : n,
                ((((Real.sqrt s)⁻¹ / (hTσ.isHermitian.eigenvalues i / hTρ.isHermitian.eigenvalues j + s) : ℝ) : ℂ)) *
                  (Vρ (hsInner (modBasis hTσ hTρ i j) (posDefCpow hTρ ((2⁻¹ : ℝ) : ℂ)) •
                    modBasis hTσ hTρ i j) a b) := fun s => by
            simp only [modRes, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
              Finset.mul_sum, Complex.ofReal_div, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          simp_rw [hexp]
          rw [integral_finset_sum_pr Finset.univ fun i _ =>
            intervalIntegrable_finset_sum_pr Finset.univ fun j _ =>
              hci (div_pos (hTσ.eigenvalues_pos i) (hTρ.eigenvalues_pos j)) _]
          simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finset_sum_pr Finset.univ fun j _ =>
            hci (div_pos (hTσ.eigenvalues_pos i) (hTρ.eigenvalues_pos j)) _]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
            intervalIntegral_inv_sqrt_resolvent (div_pos (hTσ.eigenvalues_pos i) (hTρ.eigenvalues_pos j)) hε hR]
        have hR_eval : (∫ s in ε..R,
            ((Real.sqrt s)⁻¹ : ℂ) * (modRes hσ hρ s (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ)) a b)) =
            (∑ i : m, ∑ j : m,
              ((2 / Real.sqrt (hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j) *
                (Real.arctan (Real.sqrt (R /
                  (hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j))) -
                 Real.arctan (Real.sqrt (ε /
                  (hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j)))) : ℝ) : ℂ) •
                (hsInner (modBasis hσ hρ i j) (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ)) •
                  modBasis hσ hρ i j)) a b := by
          have hexp : ∀ s : ℝ, ((Real.sqrt s)⁻¹ : ℂ) *
              (modRes hσ hρ s (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ)) a b) =
              ∑ i : m, ∑ j : m,
                ((((Real.sqrt s)⁻¹ / (hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j + s) : ℝ) : ℂ)) *
                  ((hsInner (modBasis hσ hρ i j) (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ)) •
                    modBasis hσ hρ i j) a b) := fun s => by
            simp only [modRes, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
              Complex.ofReal_div, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          simp_rw [hexp]
          rw [integral_finset_sum_pr Finset.univ fun i _ =>
            intervalIntegrable_finset_sum_pr Finset.univ fun j _ =>
              hci (div_pos (hσ.eigenvalues_pos i) (hρ.eigenvalues_pos j)) _]
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finset_sum_pr Finset.univ fun j _ =>
            hci (div_pos (hσ.eigenvalues_pos i) (hρ.eigenvalues_pos j)) _]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
            intervalIntegral_inv_sqrt_resolvent (div_pos (hσ.eigenvalues_pos i) (hρ.eigenvalues_pos j)) hε hR]
        rw [← hL_eval, ← hR_eval]
        exact hint
      have hlimL : Tendsto (fun k : ℕ =>
          Vρ (∑ i : n, ∑ j : n,
            ((2 / Real.sqrt (hTσ.isHermitian.eigenvalues i / hTρ.isHermitian.eigenvalues j) *
              (Real.arctan (Real.sqrt (((k : ℝ) + 1) /
                (hTσ.isHermitian.eigenvalues i / hTρ.isHermitian.eigenvalues j))) -
               Real.arctan (Real.sqrt (((k : ℝ) + 1)⁻¹ /
                (hTσ.isHermitian.eigenvalues i / hTρ.isHermitian.eigenvalues j)))) : ℝ) : ℂ) •
              (hsInner (modBasis hTσ hTρ i j) (posDefCpow hTρ ((2⁻¹ : ℝ) : ℂ)) •
                modBasis hTσ hTρ i j)))
          atTop (𝓝 ((Real.pi : ℂ) • Vρ (posDefCpow hTσ ((-2⁻¹ : ℝ) : ℂ) * (T ρ).m))) := by
        rw [← map_smul, ← mod_inv_sqrt_apply_sqrt hTσ hTρ]
        refine (hcont_V.tendsto _).comp ?_
        have hsum_eq : (Real.pi : ℂ) •
            (∑ i : n, ∑ j : n,
              (((Real.sqrt (hTσ.isHermitian.eigenvalues i / hTρ.isHermitian.eigenvalues j))⁻¹ : ℝ) : ℂ) •
                (hsInner (modBasis hTσ hTρ i j) (posDefCpow hTρ ((2⁻¹ : ℝ) : ℂ)) •
                  modBasis hTσ hTρ i j)) =
            ∑ i : n, ∑ j : n,
              ((Real.pi / Real.sqrt (hTσ.isHermitian.eigenvalues i / hTρ.isHermitian.eigenvalues j) : ℝ) : ℂ) •
                (hsInner (modBasis hTσ hTρ i j) (posDefCpow hTρ ((2⁻¹ : ℝ) : ℂ)) •
                  modBasis hTσ hTρ i j) := by
          simp only [Finset.smul_sum, smul_smul, div_eq_mul_inv, Complex.ofReal_mul, mul_assoc]
        rw [hsum_eq]
        exact tendsto_finset_sum_pr _ fun i _ => tendsto_finset_sum_pr _ fun j _ =>
          ((Complex.continuous_ofReal.tendsto _).comp
            (tendsto_inv_sqrt_resolvent _ (div_pos (hTσ.eigenvalues_pos i) (hTρ.eigenvalues_pos j)))).smul_const _
      have hlimR : Tendsto (fun k : ℕ =>
          ∑ i : m, ∑ j : m,
            ((2 / Real.sqrt (hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j) *
              (Real.arctan (Real.sqrt (((k : ℝ) + 1) /
                (hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j))) -
               Real.arctan (Real.sqrt (((k : ℝ) + 1)⁻¹ /
                (hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j)))) : ℝ) : ℂ) •
              (hsInner (modBasis hσ hρ i j) (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ)) •
                modBasis hσ hρ i j))
          atTop (𝓝 ((Real.pi : ℂ) • (posDefCpow hσ ((-2⁻¹ : ℝ) : ℂ) * ρ.m))) := by
        rw [← mod_inv_sqrt_apply_sqrt hσ hρ]
        have hsum_eq : (Real.pi : ℂ) •
            (∑ i : m, ∑ j : m,
              (((Real.sqrt (hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j))⁻¹ : ℝ) : ℂ) •
                (hsInner (modBasis hσ hρ i j) (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ)) •
                  modBasis hσ hρ i j)) =
            ∑ i : m, ∑ j : m,
              ((Real.pi / Real.sqrt (hσ.isHermitian.eigenvalues i / hρ.isHermitian.eigenvalues j) : ℝ) : ℂ) •
                (hsInner (modBasis hσ hρ i j) (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ)) •
                  modBasis hσ hρ i j) := by
          simp only [Finset.smul_sum, smul_smul, div_eq_mul_inv, Complex.ofReal_mul, mul_assoc]
        rw [hsum_eq]
        exact tendsto_finset_sum_pr _ fun i _ => tendsto_finset_sum_pr _ fun j _ =>
          ((Complex.continuous_ofReal.tendsto _).comp
            (tendsto_inv_sqrt_resolvent _ (div_pos (hσ.eigenvalues_pos i) (hρ.eigenvalues_pos j)))).smul_const _
      have hpi_eq := tendsto_nhds_unique (hlimL.congr hseq_eq) hlimR
      exact smul_right_injective (Matrix m m ℂ) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hpi_eq
    have hY_eq : adjointMap T.map (posDefCpow hTσ ((-2⁻¹ : ℝ) : ℂ) * posDefCpow hTρ ((2⁻¹ : ℝ) : ℂ)) =
        posDefCpow hσ ((-2⁻¹ : ℝ) : ℂ) * posDefCpow hρ ((2⁻¹ : ℝ) : ℂ) := by
      have h1 : posDefCpow hTσ ((-2⁻¹ : ℝ) : ℂ) * (T ρ).m * posDefCpow hTρ ((-2⁻¹ : ℝ) : ℂ) =
          posDefCpow hTσ ((-2⁻¹ : ℝ) : ℂ) * posDefCpow hTρ ((2⁻¹ : ℝ) : ℂ) := by
        rw [Matrix.mul_assoc]
        conv_lhs => arg 2; arg 1; rw [← posDefCpow_one hTρ]
        rw [← posDefCpow_add hTρ, show (1 : ℂ) + ((-2⁻¹ : ℝ) : ℂ) = ((2⁻¹ : ℝ) : ℂ) by
          push_cast; norm_num]
      have h2 := congrArg (fun X : Matrix m m ℂ => X * posDefCpow hρ ((-2⁻¹ : ℝ) : ℂ)) hsqrt_eq
      dsimp only [Vρ, LinearMap.coe_mk, AddHom.coe_mk] at h2
      rw [h1, Matrix.mul_assoc, ← posDefCpow_add hρ,
        show ((2⁻¹ : ℝ) : ℂ) + ((-2⁻¹ : ℝ) : ℂ) = 0 by push_cast; norm_num, posDefCpow_zero hρ,
        Matrix.mul_one, Matrix.mul_assoc] at h2
      conv_rhs at h2 => arg 2; arg 1; rw [← posDefCpow_one hρ]
      rw [← posDefCpow_add hρ, show (1 : ℂ) + ((-2⁻¹ : ℝ) : ℂ) = ((2⁻¹ : ℝ) : ℂ) by
        push_cast; norm_num] at h2
      exact h2
    let Y : Matrix n n ℂ := posDefCpow hTσ ((-2⁻¹ : ℝ) : ℂ) * posDefCpow hTρ ((2⁻¹ : ℝ) : ℂ)
    have hks := adjointMap_kadison_schwarz_right T Y
    have hY_sq : Y * Yᴴ = posDefCpow hTσ ((-2⁻¹ : ℝ) : ℂ) * (T ρ).m * posDefCpow hTσ ((-2⁻¹ : ℝ) : ℂ) := by
      simp only [Y, Matrix.conjTranspose_mul, conjTranspose_posDefCpow, Complex.star_def,
        Complex.conj_ofReal, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (posDefCpow hTρ ((2⁻¹ : ℝ) : ℂ)), ← posDefCpow_add hTρ,
        show ((2⁻¹ : ℝ) : ℂ) + ((2⁻¹ : ℝ) : ℂ) = 1 by push_cast; norm_num, posDefCpow_one hTρ]
    have hAY_sq : adjointMap T.map Y * (adjointMap T.map Y)ᴴ =
        posDefCpow hσ ((-2⁻¹ : ℝ) : ℂ) * ρ.m * posDefCpow hσ ((-2⁻¹ : ℝ) : ℂ) := by
      rw [hY_eq]
      simp only [Matrix.conjTranspose_mul, conjTranspose_posDefCpow, Complex.star_def,
        Complex.conj_ofReal, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ)), ← posDefCpow_add hρ,
        show ((2⁻¹ : ℝ) : ℂ) + ((2⁻¹ : ℝ) : ℂ) = 1 by push_cast; norm_num, posDefCpow_one hρ]
    rw [hY_sq, hAY_sq] at hks
    have hdiff_psd : ((petzRecoveryCPTP T hσ hTσ (T ρ)).m - ρ.m).PosSemidef := by
      have hconj := hks.mul_mul_conjTranspose_same (posDefCpow hσ ((2⁻¹ : ℝ) : ℂ))
      have hσ_H : (posDefCpow hσ ((2⁻¹ : ℝ) : ℂ))ᴴ = posDefCpow hσ ((2⁻¹ : ℝ) : ℂ) := by
        simp [conjTranspose_posDefCpow]
      rw [hσ_H, Matrix.mul_sub, Matrix.sub_mul] at hconj
      have hleft_eq : posDefCpow hσ ((2⁻¹ : ℝ) : ℂ) *
          adjointMap T.map (posDefCpow hTσ ((-2⁻¹ : ℝ) : ℂ) * (T ρ).m * posDefCpow hTσ ((-2⁻¹ : ℝ) : ℂ)) *
          posDefCpow hσ ((2⁻¹ : ℝ) : ℂ) = (petzRecoveryCPTP T hσ hTσ (T ρ)).m := by
        have he_pos : ((1 : ℂ) / 2) = ((2⁻¹ : ℝ) : ℂ) := by push_cast; ring
        change _ = rotatedPetzMap T hσ hTσ 0 (T ρ).m
        simp only [rotatedPetzMap, LinearMap.coe_mk, AddHom.coe_mk, Complex.ofReal_zero, mul_zero,
          add_zero, sub_zero, neg_div, he_pos, Complex.ofReal_neg]
      have hright_eq : posDefCpow hσ ((2⁻¹ : ℝ) : ℂ) *
          (posDefCpow hσ ((-2⁻¹ : ℝ) : ℂ) * ρ.m * posDefCpow hσ ((-2⁻¹ : ℝ) : ℂ)) *
          posDefCpow hσ ((2⁻¹ : ℝ) : ℂ) = ρ.m := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (posDefCpow hσ ((2⁻¹ : ℝ) : ℂ)) (posDefCpow hσ ((-2⁻¹ : ℝ) : ℂ)),
          ← posDefCpow_add hσ, show ((2⁻¹ : ℝ) : ℂ) + ((-2⁻¹ : ℝ) : ℂ) = 0 by push_cast; norm_num,
          posDefCpow_zero hσ, Matrix.one_mul, ← posDefCpow_add hσ,
          show ((-2⁻¹ : ℝ) : ℂ) + ((2⁻¹ : ℝ) : ℂ) = 0 by push_cast; norm_num, posDefCpow_zero hσ,
          Matrix.mul_one]
      rwa [hleft_eq, hright_eq] at hconj
    have htr0 : ((petzRecoveryCPTP T hσ hTσ (T ρ)).m - ρ.m).trace.re = 0 := by
      rw [Matrix.trace_sub, Complex.sub_re]
      have h1 : (petzRecoveryCPTP T hσ hTσ (T ρ)).m.trace.re = 1 :=
        (petzRecoveryCPTP T hσ hTσ (T ρ)).tr
      have h2 : ρ.m.trace.re = 1 := ρ.tr
      linarith
    have hev0 : ∀ i : m, hdiff_psd.isHermitian.eigenvalues i = 0 := by
      have hsum : ∑ i : m, hdiff_psd.isHermitian.eigenvalues i = 0 := by
        have h := congrArg Complex.re hdiff_psd.isHermitian.trace_eq_sum_eigenvalues
        simp only [Complex.re_sum, Complex.ofReal_re] at h
        exact h.symm.trans htr0
      exact fun i => (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        hdiff_psd.eigenvalues_nonneg j).mp hsum i (Finset.mem_univ i)
    have hmat0 : (petzRecoveryCPTP T hσ hTσ (T ρ)).m - ρ.m = 0 :=
      hdiff_psd.isHermitian.eigenvalues_eq_zero_iff.mp (funext hev0)
    exact MState.ext_m (sub_eq_zero.mp hmat0)
  · intro hrec
    apply le_antisymm (qRelativeEnt_DPI T ρ σ)
    have h1 := qRelativeEnt_DPI (petzRecoveryCPTP T hσ hTσ) (T ρ) (T σ)
    rw [hrec, petzRecoveryCPTP_recover_reference T hσ hTσ] at h1
    exact h1

end ExactPetzRecovery

section UhlmannFidelityAndRotatedPetzBound

variable {m n : Type u} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

def uhlmannRootFidelity {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : MState d) : ℝ :=
  (CFC.sqrt (ρ.M.sqrt.mat * σ.m * ρ.M.sqrt.mat)).trace.re

def uhlmannFidelity {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : MState d) : ℝ :=
  uhlmannRootFidelity ρ σ ^ 2

theorem uhlmannRootFidelity_nonneg {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : MState d) :
    0 ≤ uhlmannRootFidelity ρ σ := by
  unfold uhlmannRootFidelity
  have hpsd : (CFC.sqrt (ρ.M.sqrt.mat * σ.m * ρ.M.sqrt.mat)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  exact HermitianMat.trace_nonneg (A := ⟨_, hpsd.isHermitian⟩) (HermitianMat.zero_le_iff.mpr hpsd)

private lemma conj_col_entry {k l : Type*} [Fintype k] [Fintype l]
    (U : Matrix l k ℂ) (M : Matrix l l ℂ) (i j : k) :
    (Uᴴ * M * U) i j = star (U.col i) ⬝ᵥ M *ᵥ U.col j := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
    Matrix.col_apply, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem mstate_sqrt_eq_cpow_half {d : Type*} [Fintype d] [DecidableEq d]
    {ρ : MState d} (hρ : ρ.m.PosDef) :
    ρ.M.sqrt.mat = posDefCpow hρ ((2⁻¹ : ℝ) : ℂ) := by
  have h1 : CFC.sqrt ρ.m = ρ.M.sqrt.mat := by
    apply CFC.sqrt_unique
    · simpa [HermitianMat.mat_pow, sq] using congrArg HermitianMat.mat (HermitianMat.sqrt_sq ρ.nonneg)
    · exact (HermitianMat.zero_le_iff.mp (HermitianMat.sqrt_nonneg ρ.M)).nonneg
  have h2 : CFC.sqrt ρ.m = posDefCpow hρ ((2⁻¹ : ℝ) : ℂ) := by
    apply CFC.sqrt_unique
    · rw [← posDefCpow_add hρ, show ((2⁻¹ : ℝ) : ℂ) + ((2⁻¹ : ℝ) : ℂ) = 1 by push_cast; norm_num,
        posDefCpow_one hρ]
    · exact (posDef_posDefCpow_ofReal hρ (2⁻¹ : ℝ)).posSemidef.nonneg
  exact h1.symm.trans h2

theorem uhlmannRootFidelity_self {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) :
    uhlmannRootFidelity ρ ρ = 1 := by
  unfold uhlmannRootFidelity
  have hsq : ρ.M.sqrt.mat * ρ.M.sqrt.mat = ρ.m := by
    simpa [HermitianMat.mat_pow, sq] using congrArg HermitianMat.mat (HermitianMat.sqrt_sq ρ.nonneg)
  have hprod : ρ.M.sqrt.mat * ρ.m * ρ.M.sqrt.mat = ρ.m * ρ.m := by
    calc ρ.M.sqrt.mat * ρ.m * ρ.M.sqrt.mat
        = ρ.M.sqrt.mat * (ρ.M.sqrt.mat * ρ.M.sqrt.mat) * ρ.M.sqrt.mat := by rw [← hsq]
      _ = (ρ.M.sqrt.mat * ρ.M.sqrt.mat) * (ρ.M.sqrt.mat * ρ.M.sqrt.mat) := by
          simp only [Matrix.mul_assoc]
      _ = ρ.m * ρ.m := by rw [hsq]
  have hsqrt : CFC.sqrt (ρ.M.sqrt.mat * ρ.m * ρ.M.sqrt.mat) = ρ.m := by
    apply CFC.sqrt_unique
    · exact hprod.symm
    · exact ρ.psd.nonneg
  rw [hsqrt]
  exact ρ.tr

private lemma trace_psd_sub_proj_eq {d : Type*} [Fintype d] [DecidableEq d]
    (Pσ σm V : Matrix d d ℂ) (hPσ_sq : Pσ * Pσ = σm) :
    (Pσ * (1 - V * Vᴴ) * Pσ).trace = σm.trace - (Vᴴ * σm * V).trace := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.trace_sub, hPσ_sq]
  congr 1
  calc (Pσ * (V * Vᴴ) * Pσ).trace
      = (Pσ * (Pσ * (V * Vᴴ))).trace := Matrix.trace_mul_comm _ Pσ
    _ = (σm * (V * Vᴴ)).trace := by rw [← Matrix.mul_assoc, hPσ_sq]
    _ = ((σm * V) * Vᴴ).trace := by rw [Matrix.mul_assoc]
    _ = (Vᴴ * (σm * V)).trace := Matrix.trace_mul_comm _ Vᴴ
    _ = (Vᴴ * σm * V).trace := by rw [Matrix.mul_assoc]

theorem uhlmannRootFidelity_le_one {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : MState d) :
    uhlmannRootFidelity ρ σ ≤ 1 := by
  let A : Matrix d d ℂ := ρ.M.sqrt.mat * σ.M.sqrt.mat
  have hρ_sq : ρ.M.sqrt.mat * ρ.M.sqrt.mat = ρ.m := by
    simpa [HermitianMat.mat_pow, sq] using congrArg HermitianMat.mat (HermitianMat.sqrt_sq ρ.nonneg)
  have hσ_sq : σ.M.sqrt.mat * σ.M.sqrt.mat = σ.m := by
    simpa [HermitianMat.mat_pow, sq] using congrArg HermitianMat.mat (HermitianMat.sqrt_sq σ.nonneg)
  have hAA : A * Aᴴ = ρ.M.sqrt.mat * σ.m * ρ.M.sqrt.mat := by
    simp only [A, Matrix.conjTranspose_mul, ρ.M.sqrt.H.eq, σ.M.sqrt.H.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc σ.M.sqrt.mat σ.M.sqrt.mat, hσ_sq]
  let M : Matrix d d ℂ := A * Aᴴ
  have hM_psd : M.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self Aᴴ
    simpa [M, Matrix.conjTranspose_conjTranspose] using h
  let S : Matrix d d ℂ := CFC.sqrt M
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hS_sq : S * S = M := CFC.sqrt_mul_sqrt_self M hM_psd.nonneg
  have hfid_eq : uhlmannRootFidelity ρ σ = S.trace.re := by
    unfold uhlmannRootFidelity
    rw [← hAA]
  let U := hS_psd.isHermitian.eigenvectorUnitary.val
  let ev := hS_psd.isHermitian.eigenvalues
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hS_psd.isHermitian.eigenvectorUnitary
  have hspec : S = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hS_psd.isHermitian.spectral_theorem
  have hUMU : Uᴴ * M * U = Matrix.diagonal (fun i => ((ev i ^ 2 : ℝ) : ℂ)) := by
    rw [← hS_sq]
    conv_lhs => rw [hspec]
    simp only [← Matrix.mul_assoc]
    rw [hUU, Matrix.one_mul, Matrix.mul_assoc _ Uᴴ U, hUU, Matrix.mul_one,
      Matrix.mul_assoc _ Uᴴ U, hUU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; push_cast; ring
  have hdot_AA : ∀ i j : d, star (U.col i) ⬝ᵥ M *ᵥ (U.col j) =
      if i = j then ((ev i ^ 2 : ℝ) : ℂ) else 0 := fun i j => by
    rw [← conj_col_entry U M i j, hUMU, Matrix.diagonal_apply]
  let v : d → d → ℂ := fun i =>
    if ev i = 0 then 0 else ((ev i : ℂ)⁻¹) • (Aᴴ *ᵥ U.col i)
  let V : Matrix d d ℂ := Matrix.of fun a i => v i a
  have hVV : Vᴴ * V = Matrix.diagonal (fun i => if ev i = 0 then (0 : ℂ) else 1) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply,
      Matrix.diagonal_apply]
    change star (v i) ⬝ᵥ v j = _
    by_cases hi : ev i = 0
    · simp [v, hi]
    · by_cases hj : ev j = 0
      · by_cases hij : i = j
        · subst hij; exact absurd hj hi
        · simp [v, hj, hij]
      · simp only [v, hi, hj, ↓reduceIte, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          star_inv₀, Complex.star_def, Complex.conj_ofReal]
        have hdot : star (Aᴴ *ᵥ U.col i) ⬝ᵥ (Aᴴ *ᵥ U.col j) =
            if i = j then ((ev i ^ 2 : ℝ) : ℂ) else 0 := by
          rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
            Matrix.mulVec_mulVec]
          exact hdot_AA i j
        rw [hdot]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, Complex.ofReal_pow]
          have hne : (ev i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi
          field_simp [hne]
        · simp [hij]
  have hV_proj : V * Vᴴ * (V * Vᴴ) = V * Vᴴ := by
    have hVP : V * (Vᴴ * V) = V := by
      rw [hVV]
      ext a j
      simp only [Matrix.mul_diagonal, V, Matrix.of_apply]
      by_cases hj : ev j = 0
      · simp [v, hj]
      · simp [hj]
    calc V * Vᴴ * (V * Vᴴ) = V * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * Vᴴ := by rw [hVP]
  have h1_sub_VV : (1 - V * Vᴴ).PosSemidef := by
    have hsq : (1 - V * Vᴴ)ᴴ * (1 - V * Vᴴ) = 1 - V * Vᴴ := by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, hV_proj]
      abel
    rw [← hsq]
    exact Matrix.posSemidef_conjTranspose_mul_self (1 - V * Vᴴ)
  have htr_V : (Vᴴ * σ.m * V).trace.re ≤ 1 := by
    let Pσ : Matrix d d ℂ := σ.M.sqrt.mat
    have hPσ_H : Pσᴴ = Pσ := σ.M.sqrt.H.eq
    have hPσ_sq : Pσ * Pσ = σ.m := hσ_sq
    have hpsd_sub : (Pσ * (1 - V * Vᴴ) * Pσ).PosSemidef := by
      have h := h1_sub_VV.mul_mul_conjTranspose_same Pσ
      rwa [hPσ_H] at h
    have hnn : 0 ≤ (Pσ * (1 - V * Vᴴ) * Pσ).trace.re :=
      HermitianMat.trace_nonneg (A := ⟨_, hpsd_sub.isHermitian⟩)
        (HermitianMat.zero_le_iff.mpr hpsd_sub)
    have htr_eq : (Pσ * (1 - V * Vᴴ) * Pσ).trace = σ.m.trace - (Vᴴ * σ.m * V).trace :=
      trace_psd_sub_proj_eq Pσ σ.m V hPσ_sq
    rw [htr_eq, Complex.sub_re] at hnn
    have hσtr : σ.m.trace.re = 1 := σ.tr
    linarith
  have htr_U : (Uᴴ * ρ.m * U).trace.re = 1 := by
    have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hS_psd.isHermitian.eigenvectorUnitary
    have h1 : (Uᴴ * ρ.m * U).trace = ρ.m.trace := by
      rw [Matrix.trace_mul_comm (Uᴴ * ρ.m) U, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
    rw [h1]
    exact ρ.tr
  have hstep : ∀ i : d,
      2 * ev i ≤ (star (U.col i) ⬝ᵥ ρ.m *ᵥ U.col i).re +
        (star (v i) ⬝ᵥ σ.m *ᵥ v i).re := fun i => by
    let x : d → ℂ := ρ.M.sqrt.mat *ᵥ U.col i
    let y : d → ℂ := σ.M.sqrt.mat *ᵥ v i
    have hx : (star x ⬝ᵥ x).re = (star (U.col i) ⬝ᵥ ρ.m *ᵥ U.col i).re := by
      congr 1
      simp only [x, Matrix.star_mulVec, ρ.M.sqrt.H.eq]
      rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hρ_sq]
    have hy : (star y ⬝ᵥ y).re = (star (v i) ⬝ᵥ σ.m *ᵥ v i).re := by
      congr 1
      simp only [y, Matrix.star_mulVec, σ.M.sqrt.H.eq]
      rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hσ_sq]
    by_cases hi : ev i = 0
    · rw [hi, mul_zero]
      have hxnn : 0 ≤ (star x ⬝ᵥ x).re := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        exact Finset.sum_nonneg fun k _ => by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
          exact sq_nonneg _
      have hynn : 0 ≤ (star y ⬝ᵥ y).re := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        exact Finset.sum_nonneg fun k _ => by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
          exact sq_nonneg _
      rw [← hx, ← hy]
      linarith
    · have hcross : star y ⬝ᵥ x = (ev i : ℂ) := by
        simp only [x, y, Matrix.star_mulVec, σ.M.sqrt.H.eq]
        rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        have hA_adj : σ.M.sqrt.mat * ρ.M.sqrt.mat = Aᴴ := by
          simp only [A, Matrix.conjTranspose_mul, ρ.M.sqrt.H.eq, σ.M.sqrt.H.eq]
        rw [hA_adj]
        simp only [v, hi, ↓reduceIte, star_smul, smul_dotProduct, smul_eq_mul, star_inv₀,
          Complex.star_def, Complex.conj_ofReal]
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec]
        change (ev i : ℂ)⁻¹ * (star (U.col i) ⬝ᵥ M *ᵥ U.col i) = (ev i : ℂ)
        rw [hdot_AA i i, if_pos rfl, Complex.ofReal_pow]
        have hne : (ev i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi
        field_simp [hne]
      have hcross' : (star x ⬝ᵥ y).re = ev i := by
        have hsym : star (star y ⬝ᵥ x) = star x ⬝ᵥ y := by
          simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
          refine Finset.sum_congr rfl fun k _ => mul_comm _ _
        rw [← hsym, hcross, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_re]
      have hdiff_nn : 0 ≤ (star (x - y) ⬝ᵥ (x - y)).re := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        exact Finset.sum_nonneg fun k _ => by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
          exact sq_nonneg _
      have hexp : (star (x - y) ⬝ᵥ (x - y)).re =
          (star x ⬝ᵥ x).re - (star x ⬝ᵥ y).re - (star y ⬝ᵥ x).re + (star y ⬝ᵥ y).re := by
        simp only [star_sub, sub_dotProduct, dotProduct_sub, Complex.sub_re, Complex.add_re]
        ring
      rw [hexp, hx, hy, hcross', hcross, Complex.ofReal_re] at hdiff_nn
      linarith
  have hsum_U : ∑ i : d, (star (U.col i) ⬝ᵥ ρ.m *ᵥ U.col i).re = (Uᴴ * ρ.m * U).trace.re := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => congrArg Complex.re (conj_col_entry U ρ.m i i).symm
  have hsum_V : ∑ i : d, (star (v i) ⬝ᵥ σ.m *ᵥ v i).re = (Vᴴ * σ.m * V).trace.re := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => congrArg Complex.re ?_
    have hcol : V.col i = v i := by funext a; rfl
    rw [← hcol]
    exact (conj_col_entry V σ.m i i).symm
  have htr_S : S.trace.re = ∑ i : d, ev i := by
    have h := congrArg Complex.re hS_psd.isHermitian.trace_eq_sum_eigenvalues
    simpa [ev, Complex.re_sum] using h
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep i
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum_U, hsum_V, htr_U, ← htr_S] at hsum
  rw [hfid_eq]
  linarith

theorem uhlmannRootFidelity_pos_of_posDef {d : Type*} [Fintype d] [DecidableEq d]
    {ρ : MState d} (hρ : ρ.m.PosDef) (σ : MState d) :
    0 < uhlmannRootFidelity ρ σ := by
  have hnn := uhlmannRootFidelity_nonneg ρ σ
  refine lt_of_le_of_ne hnn fun h0 => ?_
  let M : Matrix d d ℂ := ρ.M.sqrt.mat * σ.m * ρ.M.sqrt.mat
  let S : Matrix d d ℂ := CFC.sqrt M
  have hM_psd : M.PosSemidef := by
    have h := σ.psd.mul_mul_conjTranspose_same ρ.M.sqrt.mat
    rwa [ρ.M.sqrt.H.eq] at h
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hS_tr : S.trace.re = 0 := h0.symm
  have hev0 : ∀ i : d, hS_psd.isHermitian.eigenvalues i = 0 := by
    have hsum : ∑ i : d, hS_psd.isHermitian.eigenvalues i = 0 := by
      have h := congrArg Complex.re hS_psd.isHermitian.trace_eq_sum_eigenvalues
      simp only [Complex.re_sum, Complex.ofReal_re] at h
      exact h.symm.trans hS_tr
    exact fun i => (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      hS_psd.eigenvalues_nonneg j).mp hsum i (Finset.mem_univ i)
  have hS0 : S = 0 := hS_psd.isHermitian.eigenvalues_eq_zero_iff.mp (funext hev0)
  have hM0 : M = 0 := by
    have hsq := CFC.sqrt_mul_sqrt_self M hM_psd.nonneg
    change S * S = M at hsq
    rw [hS0, Matrix.zero_mul] at hsq
    exact hsq.symm
  have hρ_sqrt_eq : ρ.M.sqrt.mat = posDefCpow hρ ((2⁻¹ : ℝ) : ℂ) := mstate_sqrt_eq_cpow_half hρ
  have hσ0 : σ.m = 0 := by
    have h := congrArg (fun X => posDefCpow hρ ((-2⁻¹ : ℝ) : ℂ) * X * posDefCpow hρ ((-2⁻¹ : ℝ) : ℂ)) hM0
    simp only [M, hρ_sqrt_eq, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc] at h
    rw [← Matrix.mul_assoc (posDefCpow hρ ((-2⁻¹ : ℝ) : ℂ)) (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ)),
      ← posDefCpow_add hρ, show ((-2⁻¹ : ℝ) : ℂ) + ((2⁻¹ : ℝ) : ℂ) = 0 by push_cast; norm_num,
      posDefCpow_zero hρ, Matrix.one_mul, ← posDefCpow_add hρ,
      show ((2⁻¹ : ℝ) : ℂ) + ((-2⁻¹ : ℝ) : ℂ) = 0 by push_cast; norm_num,
      posDefCpow_zero hρ, Matrix.mul_one] at h
    exact h
  have htr : σ.m.trace.re = 1 := σ.tr
  rw [hσ0, Matrix.trace_zero, Complex.zero_re] at htr
  norm_num at htr

private lemma euclidean_norm_sq_eq_dot {r : Type*} [Fintype r] (u : EuclideanSpace ℂ r) :
    ‖u‖ ^ 2 = (star u.ofLp ⬝ᵥ u.ofLp).re := by
  rw [EuclideanSpace.norm_sq_eq]
  simpa only [dotProduct, Pi.star_apply, Complex.re_sum, RCLike.re_eq_complex_re] using
    (sum_re_star_mul_eq_norm_sq u.ofLp).symm

private lemma norm_trace_mul_rect_le {k l : Type*} [Fintype k] [DecidableEq k]
    [Fintype l] [DecidableEq l]
    (A : Matrix k l ℂ) (hA : A * Aᴴ = 1) (B : Matrix l k ℂ) :
    ‖(A * B).trace‖ ≤ (CFC.sqrt (Bᴴ * B)).trace.re := by
  open scoped Matrix.Norms.L2Operator in
  let G : Matrix k k ℂ := Bᴴ * B
  let S : Matrix k k ℂ := CFC.sqrt G
  have hBB_psd : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self B
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
  have hS_sq : S * S = G := CFC.sqrt_mul_sqrt_self G hBB_psd.nonneg
  let U := hS_psd.isHermitian.eigenvectorUnitary.val
  let ev := hS_psd.isHermitian.eigenvalues
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hS_psd.isHermitian.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hS_psd.isHermitian.eigenvectorUnitary
  have hspec : S = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hS_psd.isHermitian.spectral_theorem
  have hUBBU : Uᴴ * G * U = Matrix.diagonal (fun i => ((ev i ^ 2 : ℝ) : ℂ)) := by
    rw [← hS_sq]
    conv_lhs => rw [hspec]
    simp only [← Matrix.mul_assoc]
    rw [hUU, Matrix.one_mul, Matrix.mul_assoc _ Uᴴ U, hUU, Matrix.mul_one,
      Matrix.mul_assoc _ Uᴴ U, hUU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; push_cast; ring
  have hdot_B : ∀ i j : k, star (B *ᵥ U.col i) ⬝ᵥ (B *ᵥ U.col j) =
      if i = j then ((ev i ^ 2 : ℝ) : ℂ) else 0 := fun i j => by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    change star (U.col i) ⬝ᵥ G *ᵥ U.col j = _
    rw [← conj_col_entry U G i j, hUBBU, Matrix.diagonal_apply]
  let q : k → l → ℂ := fun i =>
    if ev i = 0 then 0 else ((ev i : ℂ)⁻¹) • (B *ᵥ U.col i)
  let Q₀ : Matrix l k ℂ := Matrix.of fun a i => q i a
  let Q : Matrix l k ℂ := Q₀ * Uᴴ
  have hQ₀_iso : Q₀ᴴ * Q₀ = Matrix.diagonal (fun i => if ev i = 0 then (0 : ℂ) else 1) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Q₀, Matrix.of_apply,
      Matrix.diagonal_apply]
    change star (q i) ⬝ᵥ q j = _
    by_cases hi : ev i = 0
    · simp [q, hi]
    · by_cases hj : ev j = 0
      · by_cases hij : i = j
        · subst hij; exact absurd hj hi
        · simp [q, hj, hij]
      · simp only [q, hi, hj, ↓reduceIte, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          star_inv₀, Complex.star_def, Complex.conj_ofReal, hdot_B i j]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, Complex.ofReal_pow]
          have hne : (ev i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi
          field_simp [hne]
        · simp [hij]
  have hB_eq : B = Q * S := by
    have hstep : Q₀ * Matrix.diagonal (fun i => (ev i : ℂ)) = B * U := by
      ext a j
      simp only [Matrix.mul_diagonal, Q₀, Matrix.of_apply]
      have hBU : (B * U) a j = (B *ᵥ U.col j) a := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply]
      rw [hBU]
      by_cases hj : ev j = 0
      · simp only [q, hj, ↓reduceIte, Pi.zero_apply, Complex.ofReal_zero, mul_zero]
        have hnorm0 : (star (B *ᵥ U.col j) ⬝ᵥ (B *ᵥ U.col j)).re = 0 := by
          rw [hdot_B j j, if_pos rfl, hj, zero_pow (by norm_num), Complex.ofReal_zero,
            Complex.zero_re]
        have hsum0 : ∑ r : l, ‖(B *ᵥ U.col j) r‖ ^ 2 = 0 := by
          simpa only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
            Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] using hnorm0
        have ha0 : ‖(B *ᵥ U.col j) a‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 a (Finset.mem_univ a)
        exact (norm_eq_zero.mp (sq_eq_zero_iff.mp ha0)).symm
      · simp only [q, hj, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
        have hne : (ev j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj
        field_simp [hne]
    symm
    calc Q * S = Q₀ * Uᴴ * (U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ) := by rw [← hspec]
      _ = Q₀ * (Uᴴ * U) * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (Q₀ * Matrix.diagonal (fun i => (ev i : ℂ))) * Uᴴ := by
          rw [hUU, Matrix.mul_one]
      _ = B * (U * Uᴴ) := by rw [hstep, Matrix.mul_assoc]
      _ = B := by rw [hUU', Matrix.mul_one]
  have hAQ_norm : ‖A * Q‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    change ‖(A * Q).toEuclideanLin v‖ ≤ ‖v‖
    have hsq : ‖(A * Q).toEuclideanLin v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have hQv : ‖Q.toEuclideanLin v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        let w : k → ℂ := Uᴴ *ᵥ v.ofLp
        have h1 : ‖Q.toEuclideanLin v‖ ^ 2 = (star w ⬝ᵥ (Q₀ᴴ * Q₀) *ᵥ w).re := by
          rw [euclidean_norm_sq_eq_dot (Q.toEuclideanLin v)]
          congr 1
          change star (Q *ᵥ v.ofLp) ⬝ᵥ (Q *ᵥ v.ofLp) = star w ⬝ᵥ (Q₀ᴴ * Q₀) *ᵥ w
          simp only [Q, w, ← Matrix.mulVec_mulVec, Matrix.star_mulVec]
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        have h2 : ‖v‖ ^ 2 = (star w ⬝ᵥ w).re := by
          rw [euclidean_norm_sq_eq_dot v]
          congr 1
          simp only [w, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hUU', Matrix.one_mulVec]
        rw [h1, h2, hQ₀_iso]
        simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : ev i = 0
        · simp only [hi, ↓reduceIte, zero_mul, mul_zero, Complex.zero_re]
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
          exact sq_nonneg _
        · simp [hi]
      have hAw : ∀ u : EuclideanSpace ℂ l, ‖A.toEuclideanLin u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        intro u
        let y : k → ℂ := A *ᵥ u.ofLp
        have hdiff : star (u.ofLp - Aᴴ *ᵥ y) ⬝ᵥ (u.ofLp - Aᴴ *ᵥ y) =
            star u.ofLp ⬝ᵥ u.ofLp - star y ⬝ᵥ y := by
          simp only [star_sub, sub_dotProduct, dotProduct_sub]
          have hc1 : star u.ofLp ⬝ᵥ (Aᴴ *ᵥ y) = star y ⬝ᵥ y := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
          have hc2 : star (Aᴴ *ᵥ y) ⬝ᵥ u.ofLp = star y ⬝ᵥ y := by
            rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec]
          have hc3 : star (Aᴴ *ᵥ y) ⬝ᵥ (Aᴴ *ᵥ y) = star y ⬝ᵥ y := by
            rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
              Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
          rw [hc1, hc2, hc3]; ring
        have hnn : 0 ≤ (star (u.ofLp - Aᴴ *ᵥ y) ⬝ᵥ (u.ofLp - Aᴴ *ᵥ y)).re := by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          exact Finset.sum_nonneg fun j _ => by
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
            exact sq_nonneg _
        rw [hdiff, Complex.sub_re] at hnn
        have h1 : (star y ⬝ᵥ y).re = ‖A.toEuclideanLin u‖ ^ 2 :=
          (euclidean_norm_sq_eq_dot (A.toEuclideanLin u)).symm
        have h2 : (star u.ofLp ⬝ᵥ u.ofLp).re = ‖u‖ ^ 2 := (euclidean_norm_sq_eq_dot u).symm
        linarith
      have hcomp : (A * Q).toEuclideanLin v = A.toEuclideanLin (Q.toEuclideanLin v) := by
        ext i; simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
      rw [hcomp]
      exact (hAw (Q.toEuclideanLin v)).trans hQv
    nlinarith [norm_nonneg ((A * Q).toEuclideanLin v), norm_nonneg v]
  conv_lhs => rw [hB_eq, ← Matrix.mul_assoc]
  have htr := norm_trace_mul_posSemidef_le (A * Q) hS_psd
  have hS_nn : 0 ≤ RCLike.re S.trace :=
    HermitianMat.trace_nonneg (A := ⟨_, hS_psd.isHermitian⟩) (HermitianMat.zero_le_iff.mpr hS_psd)
  exact htr.trans (mul_le_of_le_one_left hS_nn hAQ_norm)

private lemma hs_norm_trace_mul_le {k l : Type*} [Fintype k] [Fintype l]
    (P Q : Matrix l k ℂ) :
    ‖(Pᴴ * Q).trace‖ ^ 2 ≤ (Pᴴ * P).trace.re * (Qᴴ * Q).trace.re := by
  have htr : (Pᴴ * Q).trace = ∑ p : k × l, star (P p.2 p.1) * Q p.2 p.1 := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hP : (Pᴴ * P).trace.re = ∑ p : k × l, ‖P p.2 p.1‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hQ : (Qᴴ * Q).trace.re = ∑ p : k × l, ‖Q p.2 p.1‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [htr, hP, hQ]
  have htri : ‖∑ p : k × l, star (P p.2 p.1) * Q p.2 p.1‖ ≤
      ∑ p : k × l, ‖P p.2 p.1‖ * ‖Q p.2 p.1‖ := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun p _ => ?_)
    rw [norm_mul, norm_star]
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (k × l))
      (fun p => ‖P p.2 p.1‖) (fun p => ‖Q p.2 p.1‖))

private lemma kronecker_sum_left {α β γ δ ι : Type*} (s : Finset ι)
    (f : ι → Matrix α β ℂ) (B : Matrix γ δ ℂ) :
    (∑ i ∈ s, f i) ⊗ₖ B = ∑ i ∈ s, (f i ⊗ₖ B) := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [Matrix.kronecker_apply, Matrix.sum_apply, Finset.sum_mul]

private lemma posDef_adjointMap_of_posDef (T : CPTPMap m n)
    {P : Matrix n n ℂ} (hP : P.PosDef) : (adjointMap T.map P).PosDef := by
  rcases isEmpty_or_nonempty n with hn | hn
  · have h1 : (adjointMap T.map P) = 0 := by
      have hP0 : P = 0 := Matrix.ext fun i => hn.elim i
      rw [hP0, map_zero]
    rcases isEmpty_or_nonempty m with hm | hm
    · rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨by rw [h1]; exact Matrix.isHermitian_zero, fun x hx => ?_⟩
      exact absurd (funext fun i => hm.elim i) hx
    · exfalso
      have htp := T.TP (1 : Matrix m m ℂ)
      have h0 : (T.map 1).trace = 0 := by
        simp [Matrix.trace, Finset.univ_eq_empty]
      rw [h0] at htp
      have hcard : ((1 : Matrix m m ℂ).trace) = (Fintype.card m : ℂ) := by
        simp [Matrix.trace]
      rw [hcard] at htp
      have hpos : (0 : ℕ) < Fintype.card m := Fintype.card_pos
      exact (Nat.cast_ne_zero.mpr hpos.ne') htp.symm
  · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hP.isHermitian.eigenvalues
    let c : ℝ := hP.isHermitian.eigenvalues i₀
    have hc_pos : 0 < c := hP.eigenvalues_pos i₀
    have hsub_psd : (P - (c : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by
      let U : Matrix n n ℂ := hP.isHermitian.eigenvectorUnitary.val
      have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hP.isHermitian.eigenvectorUnitary
      have hspec : P = U * Matrix.diagonal (fun i => (hP.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
          hP.isHermitian.spectral_theorem
      have hdiff : P - (c : ℂ) • (1 : Matrix n n ℂ) =
          U * Matrix.diagonal (fun i => ((hP.isHermitian.eigenvalues i - c : ℝ) : ℂ)) * Uᴴ := by
        have hdiag_c : (c : ℂ) • (1 : Matrix n n ℂ) =
            U * Matrix.diagonal (fun _ : n => (c : ℂ)) * Uᴴ := by
          have hd1 : Matrix.diagonal (fun _ : n => (c : ℂ)) = (c : ℂ) • (1 : Matrix n n ℂ) := by
            ext i j; by_cases h : i = j <;> simp [h]
          rw [hd1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU']
        conv_lhs => rw [hspec, hdiag_c]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext i j
        simp only [Matrix.sub_apply, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; simp [Complex.ofReal_sub]
        · simp [hij]
      rw [hdiff]
      have hd : (Matrix.diagonal (fun i => ((hP.isHermitian.eigenvalues i - c : ℝ) : ℂ))).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro i
        rw [RCLike.nonneg_iff]
        refine ⟨?_, by simp [RCLike.im_eq_complex_im]⟩
        simp only [RCLike.re_eq_complex_re, Complex.ofReal_re]
        have hle : c ≤ hP.isHermitian.eigenvalues i := by
          dsimp only [c]; rw [← hi₀]; exact Finset.inf'_le hP.isHermitian.eigenvalues (Finset.mem_univ i)
        linarith
      exact hd.mul_mul_conjTranspose_same U
    have hadj_sub : (adjointMap T.map P - (c : ℂ) • (1 : Matrix m m ℂ)).PosSemidef := by
      have h1 := (cptp_isPositiveMap T).adjointMap hsub_psd
      rwa [map_sub, map_smul, adjointMap_one (cptp_isTracePreservingMap T)] at h1
    have hH : (adjointMap T.map P).IsHermitian :=
      ((cptp_isPositiveMap T).adjointMap hP.posSemidef).isHermitian
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hH, fun x hx => ?_⟩
    have hq := (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hadj_sub).2 x)).1
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, map_sub] at hq
    change 0 ≤ (star x ⬝ᵥ (adjointMap T.map P) *ᵥ x).re -
      ((c : ℂ) * (star x ⬝ᵥ x)).re at hq
    rw [Complex.re_ofReal_mul] at hq
    have hx_pos : 0 < (star x ⬝ᵥ x).re := by
      have hsum_pos : 0 < ∑ i : m, ‖x i‖ ^ 2 := by
        have hne : ∃ i : m, x i ≠ 0 := by
          by_contra h
          push_neg at h
          exact hx (funext h)
        rcases hne with ⟨i, hi⟩
        exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi)⟩
      have heq : (star x ⬝ᵥ x).re = ∑ i : m, ‖x i‖ ^ 2 := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      linarith
    rw [RCLike.pos_iff]
    refine ⟨?_, hH.im_star_dotProduct_mulVec_self x⟩
    have hcmul : 0 < c * (star x ⬝ᵥ x).re := mul_pos hc_pos hx_pos
    change 0 < (star x ⬝ᵥ (adjointMap T.map P) *ᵥ x).re
    change 0 ≤ (star x ⬝ᵥ (adjointMap T.map P) *ᵥ x).re - c * (star x ⬝ᵥ x).re at hq
    linarith

private lemma hasDerivAt_cpow_real {k : Type*} [Fintype k] [DecidableEq k]
    {M : Matrix k k ℂ} (hM : M.PosDef) (a : ℝ) :
    open scoped Matrix.Norms.L2Operator in
    let : NormedAlgebra ℝ (Matrix k k ℂ) := Matrix.l2OpNormedAlgebraReal
    HasDerivAt (fun s : ℝ => posDefCpow hM ((a * s : ℝ) : ℂ)) (a • cfc Real.log M) 0 := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix k k ℂ) := Matrix.l2OpNormedAlgebraReal
  let U : Matrix k k ℂ := hM.isHermitian.eigenvectorUnitary
  let P : k → Matrix k k ℂ := fun i => U * Matrix.single i i 1 * star U
  have hsum_fn (f : k → ℝ) :
      U * Matrix.diagonal (fun i => (f i : ℂ)) * star U = ∑ i : k, f i • P i := by
    have hdiag : Matrix.diagonal (fun i => (f i : ℂ)) =
        ∑ i : k, (f i : ℂ) • Matrix.single i i (1 : ℂ) := by
      ext r c
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      by_cases hrc : r = c
      · subst hrc; simp
      · simp [hrc, fun i : k => show ¬(i = r ∧ i = c) from fun ⟨h1, h2⟩ => hrc (h1.symm.trans h2)]
    rw [hdiag, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [P, Matrix.mul_smul, Matrix.smul_mul, Complex.coe_smul]
  have hlog : cfc Real.log M = ∑ i : k, Real.log (hM.isHermitian.eigenvalues i) • P i := by
    rw [hM.isHermitian.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    exact hsum_fn _
  have hcpow (s : ℝ) : posDefCpow hM ((a * s : ℝ) : ℂ) =
      ∑ i : k, Real.exp ((a * s) * Real.log (hM.isHermitian.eigenvalues i)) • P i := by
    rw [posDefCpow_def]
    have h1 : (fun i : k => ((hM.isHermitian.eigenvalues i : ℂ) ^ ((a * s : ℝ) : ℂ))) =
        fun i : k => ((Real.exp ((a * s) * Real.log (hM.isHermitian.eigenvalues i)) : ℝ) : ℂ) := by
      ext i
      rw [← Complex.ofReal_cpow (hM.eigenvalues_pos i).le (a * s),
        Real.rpow_def_of_pos (hM.eigenvalues_pos i) (a * s), mul_comm (a * s)]
    change U * Matrix.diagonal _ * star U = _
    rw [h1]
    exact hsum_fn _
  have hterm (i : k) :
      HasDerivAt (fun s : ℝ => Real.exp ((a * s) * Real.log (hM.isHermitian.eigenvalues i)) • P i)
        ((a * Real.log (hM.isHermitian.eigenvalues i)) • P i) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => Real.exp ((a * s) * Real.log (hM.isHermitian.eigenvalues i)))
        (a * Real.log (hM.isHermitian.eigenvalues i)) 0 := by
      convert (((hasDerivAt_id (0 : ℝ)).const_mul a).mul_const
        (Real.log (hM.isHermitian.eigenvalues i))).exp using 1
      · funext s; rfl
      · norm_num
    exact h1.smul_const (P i)
  have hsum := HasDerivAt.sum fun (i : k) (_ : i ∈ Finset.univ) => hterm i
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun s => by
    rw [hcpow s, Finset.sum_apply])).congr_deriv ?_
  rw [hlog, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]

private def spectralFunSA_pr {k : Type*} [Fintype k] [DecidableEq k] (f : ℝ → ℝ)
    (X : selfAdjoint (Matrix k k ℂ)) : selfAdjoint (Matrix k k ℂ) :=
  ⟨Matrix.spectralFun f X, Matrix.isHermitian_iff_isSelfAdjoint.mp (Matrix.isHermitian_spectralFun f X)⟩

private lemma exp_smul_cfc_log_eq_cpow_pr {k : Type*} [Fintype k] [DecidableEq k]
    {M : Matrix k k ℂ} (hM : M.PosDef) (q : ℝ) :
    NormedSpace.exp (q • cfc Real.log M) = posDefCpow hM (q : ℂ) := by
  have hsmul : q • cfc Real.log M = cfc (fun x : ℝ => q * Real.log x) M :=
    (cfc_const_mul q Real.log M (M.finite_real_spectrum.continuousOn Real.log)).symm
  have hHerm : (cfc (fun x : ℝ => q * Real.log x) M).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ M)
  rw [hsmul, ← hHerm.cfc_exp, ← cfc_comp' Real.exp (fun x : ℝ => q * Real.log x) M
    Real.continuous_exp.continuousOn (M.finite_real_spectrum.continuousOn _),
    hM.isHermitian.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, posDefCpow_def]
  congr 3; ext i; dsimp only [Function.comp_def]
  rw [← Complex.ofReal_cpow (hM.eigenvalues_pos i).le q,
    Real.rpow_def_of_pos (hM.eigenvalues_pos i) q, mul_comm q]; rfl

private lemma trace_mul_daleckiiKreinCLM_log_pr {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℂ} (hA : A.PosDef) (H : selfAdjoint (Matrix k k ℂ)) :
    (A * Matrix.daleckiiKreinCLM Real.log
      ⟨A, Matrix.isHermitian_iff_isSelfAdjoint.mpr hA.isHermitian⟩ H).trace =
      (H : Matrix k k ℂ).trace := by
  let U : Matrix k k ℂ := hA.isHermitian.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hA_spec : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hA.isHermitian.spectral_theorem
  rw [Matrix.daleckiiKreinCLM_apply Real.log
    ⟨A, Matrix.isHermitian_iff_isSelfAdjoint.mpr hA.isHermitian⟩ H]
  calc (A * (U * ((Matrix.dividedDiffMatrix Real.log A hA.isHermitian).map (algebraMap ℝ ℂ) ⊙
          (Uᴴ * (H : Matrix k k ℂ) * U)) * Uᴴ)).trace
      = (U * (Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) *
          ((Matrix.dividedDiffMatrix Real.log A hA.isHermitian).map (algebraMap ℝ ℂ) ⊙
            (Uᴴ * (H : Matrix k k ℂ) * U))) * Uᴴ).trace := by
          nth_rw 1 [hA_spec]; simp only [Matrix.mul_assoc]; congr 2
          rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
    _ = (Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) *
          ((Matrix.dividedDiffMatrix Real.log A hA.isHermitian).map (algebraMap ℝ ℂ) ⊙
            (Uᴴ * (H : Matrix k k ℂ) * U))).trace := by
          rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
    _ = (Uᴴ * (H : Matrix k k ℂ) * U).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Matrix.hadamard_apply,
            Matrix.map_apply, Matrix.dividedDiffMatrix_apply_diag, Function.comp_apply,
            RCLike.algebraMap_eq_ofReal, Real.deriv_log]
          exact Finset.sum_congr rfl fun i _ => by
            rw [← mul_assoc]; simp [(hA.eigenvalues_pos i).ne']
    _ = (H : Matrix k k ℂ).trace := by rw [Matrix.trace_mul_cycle, hUU', Matrix.one_mul]

private lemma spectral_cpow_sum {k : Type*} [Fintype k] [DecidableEq k]
    {M : Matrix k k ℂ} (hM : M.PosDef) (z : ℂ) :
    let U : Matrix k k ℂ := hM.isHermitian.eigenvectorUnitary
    posDefCpow hM z = ∑ i : k, ((hM.isHermitian.eigenvalues i : ℂ) ^ z) •
      (U * Matrix.single i i 1 * star U) := by
  intro U
  have hdiag : Matrix.diagonal (fun i => ((hM.isHermitian.eigenvalues i : ℂ) ^ z)) =
      ∑ i : k, ((hM.isHermitian.eigenvalues i : ℂ) ^ z) • Matrix.single i i (1 : ℂ) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, show ∀ i : k, ¬(i = a ∧ i = b) from fun i ⟨h1, h2⟩ => hab (h1.symm.trans h2)]
  rw [posDefCpow_def]
  change U * Matrix.diagonal (fun i => ((hM.isHermitian.eigenvalues i : ℂ) ^ z)) * star U = _
  rw [hdiag, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by simp only [Matrix.mul_smul, Matrix.smul_mul]

private lemma mul_gram_kron_aux {n E m : Type*} [Fintype n] [DecidableEq n]
    [Fintype E] [DecidableEq E] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℂ) (V : Matrix (n × E) m ℂ) (S R : Matrix m m ℂ) (hR : Rᴴ = R) :
    ((A ⊗ₖ (1 : Matrix E E ℂ)) * V * S * R)ᴴ * ((A ⊗ₖ (1 : Matrix E E ℂ)) * V * S * R) =
      R * Sᴴ * (Vᴴ * ((Aᴴ * A) ⊗ₖ (1 : Matrix E E ℂ)) * V) * S * R := by
  have hkron : ((A ⊗ₖ (1 : Matrix E E ℂ))ᴴ * (A ⊗ₖ (1 : Matrix E E ℂ))) =
      (Aᴴ * A) ⊗ₖ (1 : Matrix E E ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hR]
  calc R * (Sᴴ * (Vᴴ * (A ⊗ₖ (1 : Matrix E E ℂ))ᴴ)) * ((A ⊗ₖ (1 : Matrix E E ℂ)) * V * S * R)
      = R * Sᴴ * (Vᴴ * ((A ⊗ₖ (1 : Matrix E E ℂ))ᴴ * (A ⊗ₖ (1 : Matrix E E ℂ))) * V) * S * R := by
        simp only [Matrix.mul_assoc]
    _ = R * Sᴴ * (Vᴴ * ((Aᴴ * A) ⊗ₖ (1 : Matrix E E ℂ)) * V) * S * R := by rw [hkron]

private lemma qRelativeEnt_posDef_ne_top {d : Type*} [Fintype d] [DecidableEq d]
    {ρ σ : MState d} (hσ : σ.m.PosDef) :
    qRelativeEnt ρ σ ≠ ⊤ := by
  have hker : σ.M.ker ≤ ρ.M.ker := by
    intro x hx
    rw [HermitianMat.ker, LinearMap.mem_ker] at hx ⊢
    have hx0 : x.ofLp = 0 := hσ.mulVec_injective ((congrArg WithLp.ofLp hx).trans (Matrix.mulVec_zero _).symm)
    apply WithLp.ofLp_injective 2
    change ρ.m *ᵥ x.ofLp = 0
    rw [hx0, Matrix.mulVec_zero]
  unfold qRelativeEnt
  simp [hker]

private lemma qRelativeEnt_posDef_toReal {d : Type*} [Fintype d] [DecidableEq d]
    {ρ σ : MState d} (hσ : σ.m.PosDef) :
    (qRelativeEnt ρ σ).toReal = ⟪ρ.M, ρ.M.log - σ.M.log⟫ := by
  have hker : σ.M.ker ≤ ρ.M.ker := by
    intro x hx
    rw [HermitianMat.ker, LinearMap.mem_ker] at hx ⊢
    have hx0 : x.ofLp = 0 := hσ.mulVec_injective ((congrArg WithLp.ofLp hx).trans (Matrix.mulVec_zero _).symm)
    apply WithLp.ofLp_injective 2
    change ρ.m *ᵥ x.ofLp = 0
    rw [hx0, Matrix.mulVec_zero]
  unfold qRelativeEnt
  simp only [hker, ↓reduceIte]
  exact ENNReal.toReal_ofReal (relative_inner_nonneg ρ σ hker)

theorem rotated_petz_strip_family (T : CPTPMap m n) {ρ σ : MState m}
    (hρ : ρ.m.PosDef) (hσ : σ.m.PosDef)
    (hTρ : (T ρ).m.PosDef) (hTσ : (T σ).m.PosDef) :
    ∃ Mfun : ℝ → ℝ,
      Tendsto (fun θ : ℝ => Real.log (Mfun θ) / θ) (𝓝[>] 0)
        (𝓝 (-((qRelativeEnt ρ σ).toReal - (qRelativeEnt (T ρ) (T σ)).toReal))) ∧
      ∀ θ : ℝ, 0 < θ → θ < 1 →
        0 < Mfun θ ∧
        ∃ h : ℂ → ℂ,
          Differentiable ℂ h ∧
          BddAbove ((norm ∘ h) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) ∧
          ‖h (θ : ℂ)‖ = Mfun θ ∧
          (∀ t : ℝ, ‖h (Complex.I * (t : ℂ))‖ ≤ (Mfun θ) ^ (2⁻¹ : ℝ)) ∧
          (∀ t : ℝ, ‖h (1 + Complex.I * (t : ℂ))‖ ≤
            uhlmannRootFidelity ρ (rotatedPetzCPTP T hσ hTσ (-t) (T ρ))) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix m m ℂ) := Matrix.l2OpNormedAlgebraReal
  obtain ⟨Kr, hKr, hKr_sum⟩ := exists_kraus_cptp T
  let V : Matrix (n × (n × m)) m ℂ := Matrix.of fun p a => Kr p.2 p.1 a
  have hV_adj_kron : ∀ Y : Matrix n n ℂ,
      Vᴴ * (Y ⊗ₖ (1 : Matrix (n × m) (n × m) ℂ)) * V = adjointMap T.map Y := fun Y => by
    rw [adjointMap_eq_of_kraus T Kr hKr]
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker_apply,
      Matrix.one_apply, Matrix.sum_apply, V, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    calc ∑ y : n, ∑ r : n × m,
            (∑ p : n × (n × m), star (Kr p.2 p.1 a) * (Y p.1 y * if p.2 = r then 1 else 0)) *
              Kr r y b
        = ∑ y : n, ∑ r : n × m, (∑ y' : n, star (Kr r y' a) * Y y' y) * Kr r y b := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun r _ => ?_
          congr 1
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun y' _ => ?_
          have hr : ∀ r' : n × m, star (Kr r' y' a) * (Y y' y * if r' = r then 1 else 0) =
              if r' = r then star (Kr r y' a) * Y y' y else 0 := fun r' => by
            by_cases h : r' = r
            · subst h; simp
            · simp [h]
          simp_rw [hr]; simp
      _ = ∑ r : n × m, ∑ y : n, (∑ y' : n, star (Kr r y' a) * Y y' y) * Kr r y b :=
          Finset.sum_comm
  let Xfun : ℝ → Matrix m m ℂ := fun θ =>
    posDefCpow hρ ((2⁻¹ : ℝ) : ℂ) *
      (posDefCpow hσ ((θ / 2 : ℝ) : ℂ) *
        adjointMap T.map
          (posDefCpow hTσ ((-θ / 2 : ℝ) : ℂ) * posDefCpow hTρ (θ : ℂ) * posDefCpow hTσ ((-θ / 2 : ℝ) : ℂ)) *
        posDefCpow hσ ((θ / 2 : ℝ) : ℂ)) *
      posDefCpow hρ ((2⁻¹ : ℝ) : ℂ)
  have hXfun_pos : ∀ θ : ℝ, (Xfun θ).PosDef := fun θ => by
    have h1 : (posDefCpow hTσ ((-θ / 2 : ℝ) : ℂ) * posDefCpow hTρ (θ : ℂ) * posDefCpow hTσ ((-θ / 2 : ℝ) : ℂ)).PosDef :=
      posDef_conj_posDefCpow_ofReal (posDef_posDefCpow_ofReal hTρ θ) hTσ (-θ / 2)
    have h2 : (adjointMap T.map
        (posDefCpow hTσ ((-θ / 2 : ℝ) : ℂ) * posDefCpow hTρ (θ : ℂ) * posDefCpow hTσ ((-θ / 2 : ℝ) : ℂ))).PosDef :=
      posDef_adjointMap_of_posDef T h1
    have h3 : (posDefCpow hσ ((θ / 2 : ℝ) : ℂ) *
        adjointMap T.map
          (posDefCpow hTσ ((-θ / 2 : ℝ) : ℂ) * posDefCpow hTρ (θ : ℂ) * posDefCpow hTσ ((-θ / 2 : ℝ) : ℂ)) *
        posDefCpow hσ ((θ / 2 : ℝ) : ℂ)).PosDef :=
      posDef_conj_posDefCpow_ofReal h2 hσ (θ / 2)
    exact posDef_conj_posDefCpow_ofReal h3 hρ (2⁻¹ : ℝ)
  let Mfun : ℝ → ℝ := fun θ =>
    Matrix.reTraceExpFun ((1 + θ)⁻¹ • spectralFunSA_pr Real.log
      ⟨Xfun θ, Matrix.isHermitian_iff_isSelfAdjoint.mp (hXfun_pos θ).isHermitian⟩)
  have hMfun_eq : ∀ θ : ℝ, Mfun θ = RCLike.re ((posDefCpow (hXfun_pos θ) (((1 + θ)⁻¹ : ℝ) : ℂ)).trace) :=
    fun θ => by
      simp only [Mfun, Matrix.reTraceExpFun_apply, spectralFunSA_pr, Matrix.spectralFun_def]
      change RCLike.re (NormedSpace.exp ((1 + θ)⁻¹ • cfc Real.log (Xfun θ))).trace = _
      rw [exp_smul_cfc_log_eq_cpow_pr (hXfun_pos θ) (1 + θ)⁻¹]
  have hXfun_zero : Xfun 0 = ρ.m := by
    simp only [Xfun, zero_div, neg_zero, Complex.ofReal_zero, posDefCpow_zero hTρ, posDefCpow_zero hTσ,
      posDefCpow_zero hσ, Matrix.mul_one, Matrix.one_mul, adjointMap_one (cptp_isTracePreservingMap T),
      ← posDefCpow_add hρ, show ((2⁻¹ : ℝ) : ℂ) + ((2⁻¹ : ℝ) : ℂ) = 1 by push_cast; norm_num,
      posDefCpow_one hρ]
  have hMfun_zero : Mfun 0 = 1 := by
    rw [hMfun_eq 0]
    have h1 : posDefCpow (hXfun_pos 0) (((1 + (0 : ℝ))⁻¹ : ℝ) : ℂ) = ρ.m := by
      rw [show (((1 + (0 : ℝ))⁻¹ : ℝ) : ℂ) = 1 by push_cast; norm_num, posDefCpow_one]
      exact hXfun_zero
    rw [h1]
    exact ρ.tr
  have hMfun_pos : ∀ θ : ℝ, 0 < Mfun θ := fun θ => by
    rw [hMfun_eq θ]
    have hP := posDef_posDefCpow_ofReal (hXfun_pos θ) (1 + θ)⁻¹
    rw [hP.isHermitian.trace_eq_sum_eigenvalues, map_sum]
    have : Nonempty m := by
      by_contra h
      rw [not_nonempty_iff] at h
      have htr := ρ.tr
      rw [← HermitianMat.sum_eigenvalues_eq_trace, Finset.univ_eq_empty, Finset.sum_empty] at htr
      norm_num at htr
    exact Finset.sum_pos (fun i _ => by simpa using hP.eigenvalues_pos i) Finset.univ_nonempty
  have hfamily : ∀ θ : ℝ, 0 < θ → θ < 1 →
      0 < Mfun θ ∧
      ∃ h : ℂ → ℂ,
        Differentiable ℂ h ∧
        BddAbove ((norm ∘ h) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) ∧
        ‖h (θ : ℂ)‖ = Mfun θ ∧
        (∀ t : ℝ, ‖h (Complex.I * (t : ℂ))‖ ≤ (Mfun θ) ^ (2⁻¹ : ℝ)) ∧
        (∀ t : ℝ, ‖h (1 + Complex.I * (t : ℂ))‖ ≤
          uhlmannRootFidelity ρ (rotatedPetzCPTP T hσ hTσ (-t) (T ρ))) := by
    intro θ hθ_pos hθ_lt
    let X : Matrix m m ℂ := Xfun θ
    have hX : X.PosDef := hXfun_pos θ
    let K : ℂ → Matrix (n × (n × m)) m ℂ := fun z =>
      ((posDefCpow hTρ (z / 2) * posDefCpow hTσ (-z / 2)) ⊗ₖ (1 : Matrix (n × m) (n × m) ℂ)) * V *
        posDefCpow hσ (z / 2) * posDefCpow hρ ((2⁻¹ : ℝ) : ℂ)
    have hK_gram : ∀ z : ℂ, (K z)ᴴ * K z =
        posDefCpow hρ ((2⁻¹ : ℝ) : ℂ) * posDefCpow hσ (star z / 2) *
          adjointMap T.map
            (posDefCpow hTσ (-star z / 2) * posDefCpow hTρ ((star z + z) / 2) * posDefCpow hTσ (-z / 2)) *
          posDefCpow hσ (z / 2) * posDefCpow hρ ((2⁻¹ : ℝ) : ℂ) := fun z => by
      have hstar_half : star (z / 2) = star z / 2 := by
        simp [Complex.star_def, map_div₀]
      have hstar_neghalf : star (-z / 2) = -star z / 2 := by
        simp [Complex.star_def, map_div₀, map_neg]
      have hρ_H : (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ))ᴴ = posDefCpow hρ ((2⁻¹ : ℝ) : ℂ) := by
        simp [conjTranspose_posDefCpow]
      have hmid : (posDefCpow hTρ (z / 2) * posDefCpow hTσ (-z / 2))ᴴ *
          (posDefCpow hTρ (z / 2) * posDefCpow hTσ (-z / 2)) =
          posDefCpow hTσ (-star z / 2) * posDefCpow hTρ ((star z + z) / 2) * posDefCpow hTσ (-z / 2) := by
        rw [Matrix.conjTranspose_mul, conjTranspose_posDefCpow,
          conjTranspose_posDefCpow, hstar_half, hstar_neghalf]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (posDefCpow hTρ (star z / 2)) (posDefCpow hTρ (z / 2)), ← posDefCpow_add hTρ,
          show star z / 2 + z / 2 = (star z + z) / 2 by ring]
      have hσ_adj : (posDefCpow hσ (z / 2))ᴴ = posDefCpow hσ (star z / 2) := by
        rw [conjTranspose_posDefCpow, hstar_half]
      have h1 := mul_gram_kron_aux (posDefCpow hTρ (z / 2) * posDefCpow hTσ (-z / 2)) V
        (posDefCpow hσ (z / 2)) (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ)) hρ_H
      rw [hmid, hV_adj_kron, hσ_adj] at h1
      exact h1
    have hKθ_gram : (K (θ : ℂ))ᴴ * K (θ : ℂ) = X := by
      rw [hK_gram (θ : ℂ)]
      have hstarθ : star (θ : ℂ) = (θ : ℂ) := by simp [Complex.star_def]
      rw [hstarθ, show ((θ : ℂ) + (θ : ℂ)) / 2 = (θ : ℂ) by ring]
      have h1 : (θ : ℂ) / 2 = ((θ / 2 : ℝ) : ℂ) := by push_cast; ring
      have h2 : -(θ : ℂ) / 2 = ((-θ / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h1, h2]
      simp only [X, Xfun, Matrix.mul_assoc]
    let W : Matrix (n × (n × m)) m ℂ := K (θ : ℂ) * posDefCpow hX ((-2⁻¹ : ℝ) : ℂ)
    have hW_iso : Wᴴ * W = 1 := by
      simp only [W, Matrix.conjTranspose_mul, conjTranspose_posDefCpow, Complex.star_def,
        Complex.conj_ofReal]
      calc posDefCpow hX ((-2⁻¹ : ℝ) : ℂ) * (K (θ : ℂ))ᴴ * (K (θ : ℂ) * posDefCpow hX ((-2⁻¹ : ℝ) : ℂ))
          = posDefCpow hX ((-2⁻¹ : ℝ) : ℂ) * ((K (θ : ℂ))ᴴ * K (θ : ℂ)) * posDefCpow hX ((-2⁻¹ : ℝ) : ℂ) := by
            simp only [Matrix.mul_assoc]
        _ = posDefCpow hX ((-2⁻¹ : ℝ) : ℂ) * posDefCpow hX 1 * posDefCpow hX ((-2⁻¹ : ℝ) : ℂ) := by
            rw [hKθ_gram, posDefCpow_one hX]
        _ = 1 := by
            rw [← posDefCpow_add hX, ← posDefCpow_add hX,
              show ((-2⁻¹ : ℝ) : ℂ) + 1 + ((-2⁻¹ : ℝ) : ℂ) = 0 by push_cast; norm_num, posDefCpow_zero hX]
    let a : ℝ := (2 * (1 + θ))⁻¹
    have ha_pos : 0 < a := inv_pos.mpr (by linarith)
    let h : ℂ → ℂ := fun z => (posDefCpow hX ((a : ℂ) * (1 - z)) * Wᴴ * K z).trace
    let ι := (m × n) × (n × m)
    let UX : Matrix m m ℂ := hX.isHermitian.eigenvectorUnitary
    let U1 : Matrix n n ℂ := hTρ.isHermitian.eigenvectorUnitary
    let U2 : Matrix n n ℂ := hTσ.isHermitian.eigenvectorUnitary
    let U3 : Matrix m m ℂ := hσ.isHermitian.eigenvectorUnitary
    let PX : m → Matrix m m ℂ := fun p => UX * Matrix.single p p 1 * star UX
    let P1 : n → Matrix n n ℂ := fun i => U1 * Matrix.single i i 1 * star U1
    let P2 : n → Matrix n n ℂ := fun j => U2 * Matrix.single j j 1 * star U2
    let P3 : m → Matrix m m ℂ := fun q => U3 * Matrix.single q q 1 * star U3
    let c : ι → ℂ := fun u =>
      (PX u.1.1 * Wᴴ * ((((P1 u.1.2 * P2 u.2.1) ⊗ₖ (1 : Matrix (n × m) (n × m) ℂ)) * V) *
        P3 u.2.2 * posDefCpow hρ ((2⁻¹ : ℝ) : ℂ))).trace
    let lam1 : ι → ℝ := fun u => hX.isHermitian.eigenvalues u.1.1
    let lam2 : ι → ℝ := fun u => hTρ.isHermitian.eigenvalues u.1.2
    let lam3 : ι → ℝ := fun u => hTσ.isHermitian.eigenvalues u.2.1
    let lam4 : ι → ℝ := fun u => hσ.isHermitian.eigenvalues u.2.2
    have hlampos : ∀ u : ι, 0 < lam1 u ∧ 0 < lam2 u ∧ 0 < lam3 u ∧ 0 < lam4 u := fun u =>
      ⟨hX.eigenvalues_pos u.1.1, hTρ.eigenvalues_pos u.1.2,
        hTσ.eigenvalues_pos u.2.1, hσ.eigenvalues_pos u.2.2⟩
    have hh_eq : ∀ z : ℂ, h z = ∑ u : ι, c u *
        ((lam1 u : ℂ) ^ ((a : ℂ) * (1 - z))) *
        ((lam2 u : ℂ) ^ (z / 2)) *
        ((lam3 u : ℂ) ^ (-z / 2)) *
        ((lam4 u : ℂ) ^ (z / 2)) := fun z => by
      dsimp only [h, K, c, lam1, lam2, lam3, lam4]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [spectral_cpow_sum hX ((a : ℂ) * (1 - z))]
      simp only [Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [spectral_cpow_sum hTρ (z / 2)]
      simp only [Matrix.sum_mul, kronecker_sum_left, Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [spectral_cpow_sum hTσ (-z / 2)]
      simp only [Matrix.mul_sum, Matrix.sum_mul, kronecker_sum_left, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [spectral_cpow_sum hσ (z / 2)]
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_kronecker, Matrix.trace_smul,
        smul_eq_mul, PX, P1, P2, P3, UX, U1, U2, U3]
      ring
    have h_diff : Differentiable ℂ h := by
      have hfun : h = fun z => ∑ u : ι, c u *
          ((lam1 u : ℂ) ^ ((a : ℂ) * (1 - z))) *
          ((lam2 u : ℂ) ^ (z / 2)) *
          ((lam3 u : ℂ) ^ (-z / 2)) *
          ((lam4 u : ℂ) ^ (z / 2)) := funext hh_eq
      rw [hfun]
      refine Differentiable.fun_sum fun u _ => ?_
      have h1 : Differentiable ℂ (fun z : ℂ => (lam1 u : ℂ) ^ ((a : ℂ) * (1 - z))) :=
        (((differentiable_const (1 : ℂ)).sub differentiable_id).const_mul (a : ℂ)).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr (hlampos u).1.ne'))
      have h2 : Differentiable ℂ (fun z : ℂ => (lam2 u : ℂ) ^ (z / 2)) :=
        (differentiable_id.div_const 2).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr (hlampos u).2.1.ne'))
      have h3 : Differentiable ℂ (fun z : ℂ => (lam3 u : ℂ) ^ (-z / 2)) :=
        (differentiable_id.neg.div_const 2).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr (hlampos u).2.2.1.ne'))
      have h4 : Differentiable ℂ (fun z : ℂ => (lam4 u : ℂ) ^ (z / 2)) :=
        (differentiable_id.div_const 2).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr (hlampos u).2.2.2.ne'))
      exact ((((differentiable_const (c u)).mul h1).mul h2).mul h3).mul h4
    have h_bdd : BddAbove ((norm ∘ h) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
      have rpow_strip : ∀ {x lo hi t : ℝ}, 0 < x → lo ≤ t → t ≤ hi →
          x ^ t ≤ max (x ^ lo) (x ^ hi) := fun {x lo hi t} hx hlo hhi => by
        rcases le_total 1 x with hge1 | hle1
        · exact (Real.rpow_le_rpow_of_exponent_le hge1 hhi).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_exponent_ge hx hle1 hlo).trans (le_max_left _ _)
      refine ⟨∑ u : ι, ‖c u‖ *
        max ((lam1 u) ^ (0 : ℝ)) ((lam1 u) ^ a) *
        max ((lam2 u) ^ (0 : ℝ)) ((lam2 u) ^ (2⁻¹ : ℝ)) *
        max ((lam3 u) ^ (-2⁻¹ : ℝ)) ((lam3 u) ^ (0 : ℝ)) *
        max ((lam4 u) ^ (0 : ℝ)) ((lam4 u) ^ (2⁻¹ : ℝ)), ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      dsimp only [Function.comp_def]
      rw [hh_eq z]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
      simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hlampos u).1,
        Complex.norm_cpow_eq_rpow_re_of_pos (hlampos u).2.1,
        Complex.norm_cpow_eq_rpow_re_of_pos (hlampos u).2.2.1,
        Complex.norm_cpow_eq_rpow_re_of_pos (hlampos u).2.2.2]
      have hre1 : ((a : ℂ) * (1 - z)).re = a * (1 - z.re) := by simp
      have hre2 : (z / 2).re = z.re / 2 := by simp
      have hre3 : (-z / 2).re = -z.re / 2 := by simp
      rw [hre1, hre2, hre3]
      have hb1 : lam1 u ^ (a * (1 - z.re)) ≤ max (lam1 u ^ (0 : ℝ)) (lam1 u ^ a) :=
        rpow_strip (hlampos u).1 (mul_nonneg ha_pos.le (sub_nonneg.mpr hz.2))
          (mul_le_of_le_one_right ha_pos.le (by linarith [hz.1]))
      have hb2 : lam2 u ^ (z.re / 2) ≤ max (lam2 u ^ (0 : ℝ)) (lam2 u ^ (2⁻¹ : ℝ)) :=
        rpow_strip (hlampos u).2.1 (by linarith [hz.1]) (by linarith [hz.2])
      have hb3 : lam3 u ^ (-z.re / 2) ≤ max (lam3 u ^ (-2⁻¹ : ℝ)) (lam3 u ^ (0 : ℝ)) :=
        rpow_strip (hlampos u).2.2.1 (by linarith [hz.2]) (by linarith [hz.1])
      have hb4 : lam4 u ^ (z.re / 2) ≤ max (lam4 u ^ (0 : ℝ)) (lam4 u ^ (2⁻¹ : ℝ)) :=
        rpow_strip (hlampos u).2.2.2 (by linarith [hz.1]) (by linarith [hz.2])
      have hnn1 : 0 ≤ lam1 u ^ (a * (1 - z.re)) := Real.rpow_nonneg (hlampos u).1.le _
      have hnn2 : 0 ≤ lam2 u ^ (z.re / 2) := Real.rpow_nonneg (hlampos u).2.1.le _
      have hnn3 : 0 ≤ lam3 u ^ (-z.re / 2) := Real.rpow_nonneg (hlampos u).2.2.1.le _
      have hnn4 : 0 ≤ lam4 u ^ (z.re / 2) := Real.rpow_nonneg (hlampos u).2.2.2.le _
      gcongr
    let M : ℝ := Mfun θ
    have hM_pos : 0 < M := hMfun_pos θ
    have hM_eq : M = (posDefCpow hX (((1 + θ)⁻¹ : ℝ) : ℂ)).trace.re := hMfun_eq θ
    have ha_edge : ∀ z ∈ re ⁻¹' {0}, ‖h z‖ ≤ M ^ (2⁻¹ : ℝ) := by
      intro z hz
      set t : ℝ := z.im
      have hz_eq : z = Complex.I * (t : ℂ) :=
        Complex.ext (by simp [show z.re = 0 from hz]) (by simp [t])
      let P : Matrix (n × (n × m)) m ℂ := W * (posDefCpow hX ((a : ℂ) * (1 - z)))ᴴ
      have hP_adj : Pᴴ = posDefCpow hX ((a : ℂ) * (1 - z)) * Wᴴ := by
        simp [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      have hPP : (Pᴴ * P).trace.re = M := by
        have h1 : Pᴴ * P = posDefCpow hX ((a : ℂ) * (1 - z)) * (Wᴴ * W) * (posDefCpow hX ((a : ℂ) * (1 - z)))ᴴ := by
          simp only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [h1, hW_iso, Matrix.mul_one, conjTranspose_posDefCpow, ← posDefCpow_add hX]
        have hexp : (a : ℂ) * (1 - z) + star ((a : ℂ) * (1 - z)) = (((1 + θ)⁻¹ : ℝ) : ℂ) := by
          rw [hz_eq]
          simp only [Complex.star_def, map_mul, map_sub, map_one, Complex.conj_ofReal,
            Complex.conj_I, a]
          push_cast
          have hne : (1 : ℂ) + (θ : ℂ) ≠ 0 := by
            have : (0 : ℝ) < 1 + θ := by linarith
            exact_mod_cast this.ne'
          field_simp [hne]
          ring
        rw [hexp, hM_eq]
      have hKK : ((K z)ᴴ * K z).trace.re = 1 := by
        rw [hK_gram z]
        have hsum0 : star z + z = 0 := by
          rw [hz_eq]; simp [Complex.star_def, Complex.conj_I]
        rw [hsum0, zero_div, posDefCpow_zero hTρ, Matrix.mul_one, ← posDefCpow_add hTσ,
          show -star z / 2 + -z / 2 = -(star z + z) / 2 by ring, hsum0, neg_zero, zero_div,
          posDefCpow_zero hTσ, adjointMap_one (cptp_isTracePreservingMap T), Matrix.mul_one]
        have hσ_mul : posDefCpow hρ ((2⁻¹ : ℝ) : ℂ) * posDefCpow hσ (star z / 2) * posDefCpow hσ (z / 2) *
            posDefCpow hρ ((2⁻¹ : ℝ) : ℂ) = ρ.m := by
          calc posDefCpow hρ ((2⁻¹ : ℝ) : ℂ) * posDefCpow hσ (star z / 2) * posDefCpow hσ (z / 2) *
                posDefCpow hρ ((2⁻¹ : ℝ) : ℂ)
              = posDefCpow hρ ((2⁻¹ : ℝ) : ℂ) * (posDefCpow hσ (star z / 2) * posDefCpow hσ (z / 2)) *
                posDefCpow hρ ((2⁻¹ : ℝ) : ℂ) := by simp only [Matrix.mul_assoc]
            _ = posDefCpow hρ ((2⁻¹ : ℝ) : ℂ) * 1 * posDefCpow hρ ((2⁻¹ : ℝ) : ℂ) := by
                rw [← posDefCpow_add hσ, show star z / 2 + z / 2 = (star z + z) / 2 by ring, hsum0,
                  zero_div, posDefCpow_zero hσ]
            _ = ρ.m := by
                rw [Matrix.mul_one, ← posDefCpow_add hρ,
                  show ((2⁻¹ : ℝ) : ℂ) + ((2⁻¹ : ℝ) : ℂ) = 1 by push_cast; norm_num, posDefCpow_one hρ]
        rw [hσ_mul]
        exact ρ.tr
      have hcs := hs_norm_trace_mul_le P (K z)
      rw [hPP, hKK, mul_one, hP_adj] at hcs
      have hsq_eq : (M ^ (2⁻¹ : ℝ)) ^ 2 = M := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]
        norm_num
      change ‖(posDefCpow hX ((a : ℂ) * (1 - z)) * Wᴴ * K z).trace‖ ≤ M ^ (2⁻¹ : ℝ)
      nlinarith [norm_nonneg (posDefCpow hX ((a : ℂ) * (1 - z)) * Wᴴ * K z).trace,
        Real.rpow_nonneg hM_pos.le (2⁻¹ : ℝ), hsq_eq]
    have hb_edge : ∀ t : ℝ, ‖h (1 + Complex.I * (t : ℂ))‖ ≤
        uhlmannRootFidelity ρ (rotatedPetzCPTP T hσ hTσ (-t) (T ρ)) := by
      intro t
      set z : ℂ := 1 + Complex.I * (t : ℂ)
      have hz_eq : z = 1 + Complex.I * (t : ℂ) := rfl
      let U_t : Matrix m m ℂ := posDefCpow hX ((a : ℂ) * (1 - z))
      have hU_t : U_t * U_tᴴ = 1 := by
        simp only [U_t, conjTranspose_posDefCpow, ← posDefCpow_add hX]
        have h0 : (a : ℂ) * (1 - z) + star ((a : ℂ) * (1 - z)) = 0 := by
          rw [hz_eq]
          simp only [Complex.star_def, map_mul, map_sub, map_add, map_one, Complex.conj_ofReal,
            Complex.conj_I]
          ring
        rw [h0, posDefCpow_zero hX]
      have hA_iso : (U_t * Wᴴ) * (U_t * Wᴴ)ᴴ = 1 := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        calc U_t * Wᴴ * (W * U_tᴴ) = U_t * (Wᴴ * W) * U_tᴴ := by simp only [Matrix.mul_assoc]
          _ = U_t * U_tᴴ := by rw [hW_iso, Matrix.mul_one]
          _ = 1 := hU_t
      have hle := norm_trace_mul_rect_le (U_t * Wᴴ) hA_iso (K z)
      have hgram_eq : (K z)ᴴ * K z =
          ρ.M.sqrt.mat * (rotatedPetzCPTP T hσ hTσ (-t) (T ρ)).m * ρ.M.sqrt.mat := by
        rw [hK_gram z]
        have hρ_sqrt : ρ.M.sqrt.mat = posDefCpow hρ ((2⁻¹ : ℝ) : ℂ) := mstate_sqrt_eq_cpow_half hρ
        rw [hρ_sqrt]
        have hsum2 : (star z + z) / 2 = 1 := by
          rw [hz_eq]; simp [Complex.star_def, Complex.conj_I]; ring
        have he1 : star z / 2 = ((1 : ℂ) + Complex.I * ((-t : ℝ) : ℂ)) / 2 := by
          rw [hz_eq]; simp [Complex.star_def, Complex.conj_I]
        have he2 : z / 2 = ((1 : ℂ) - Complex.I * ((-t : ℝ) : ℂ)) / 2 := by
          rw [hz_eq]; push_cast; ring
        have he3 : -star z / 2 = -((1 : ℂ) + Complex.I * ((-t : ℝ) : ℂ)) / 2 := by
          rw [hz_eq]; simp [Complex.star_def, Complex.conj_I]
        have he4 : -z / 2 = -((1 : ℂ) - Complex.I * ((-t : ℝ) : ℂ)) / 2 := by
          rw [hz_eq]; push_cast; ring
        rw [hsum2, posDefCpow_one hTρ, he1, he2, he3, he4]
        change _ = posDefCpow hρ ((2⁻¹ : ℝ) : ℂ) * rotatedPetzMap T hσ hTσ (-t) (T ρ).m *
          posDefCpow hρ ((2⁻¹ : ℝ) : ℂ)
        simp only [rotatedPetzMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc]
      rw [hgram_eq] at hle
      exact hle
    have hθ_val : h (θ : ℂ) = (posDefCpow hX (((1 + θ)⁻¹ : ℝ) : ℂ)).trace := by
      dsimp only [h]
      have hWK : Wᴴ * K (θ : ℂ) = posDefCpow hX ((2⁻¹ : ℝ) : ℂ) := by
        simp only [W, Matrix.conjTranspose_mul, conjTranspose_posDefCpow, Complex.star_def,
          Complex.conj_ofReal]
        calc posDefCpow hX ((-2⁻¹ : ℝ) : ℂ) * (K (θ : ℂ))ᴴ * K (θ : ℂ)
            = posDefCpow hX ((-2⁻¹ : ℝ) : ℂ) * ((K (θ : ℂ))ᴴ * K (θ : ℂ)) := Matrix.mul_assoc _ _ _
          _ = posDefCpow hX ((-2⁻¹ : ℝ) : ℂ) * posDefCpow hX 1 := by rw [hKθ_gram, posDefCpow_one hX]
          _ = posDefCpow hX (((-2⁻¹ : ℝ) : ℂ) + 1) := (posDefCpow_add hX _ _).symm
          _ = posDefCpow hX ((2⁻¹ : ℝ) : ℂ) := by congr 1; push_cast; norm_num
      rw [Matrix.mul_assoc, hWK, ← posDefCpow_add hX]
      congr 2
      simp only [a]
      push_cast
      have hne : (1 : ℂ) + (θ : ℂ) ≠ 0 := by
        have : (0 : ℝ) < 1 + θ := by linarith
        exact_mod_cast this.ne'
      field_simp [hne]
      ring
    have hθ_norm : ‖h (θ : ℂ)‖ = M := by
      rw [hθ_val]
      have hP := posDef_posDefCpow_ofReal hX (1 + θ)⁻¹
      have hcoe : ((M : ℝ) : ℂ) = (posDefCpow hX (((1 + θ)⁻¹ : ℝ) : ℂ)).trace := by
        rw [hM_eq, hP.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => by simp
      rw [← hcoe, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos]
    refine ⟨hM_pos, h, h_diff, h_bdd, hθ_norm, ?_, hb_edge⟩
    intro t
    exact ha_edge (Complex.I * (t : ℂ)) (by simp)
  have hX_deriv : HasDerivAt Xfun
      (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ) *
        (cfc Real.log σ.m + adjointMap T.map (cfc Real.log (T ρ).m - cfc Real.log (T σ).m)) *
        posDefCpow hρ ((2⁻¹ : ℝ) : ℂ)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => posDefCpow hTσ ((-s / 2 : ℝ) : ℂ))
        (-(2⁻¹ : ℝ) • cfc Real.log (T σ).m) 0 := by
      simpa only [show ∀ s : ℝ, (-s / 2 : ℝ) = -(2⁻¹ : ℝ) * s from fun s => by ring] using
        hasDerivAt_cpow_real hTσ (-(2⁻¹ : ℝ))
    have h2 : HasDerivAt (fun s : ℝ => posDefCpow hTρ ((s : ℝ) : ℂ))
        ((1 : ℝ) • cfc Real.log (T ρ).m) 0 := by
      simpa only [one_mul] using hasDerivAt_cpow_real hTρ 1
    have h3 : HasDerivAt (fun s : ℝ => posDefCpow hσ ((s / 2 : ℝ) : ℂ))
        ((2⁻¹ : ℝ) • cfc Real.log σ.m) 0 := by
      simpa only [show ∀ s : ℝ, (s / 2 : ℝ) = (2⁻¹ : ℝ) * s from fun s => by ring] using
        hasDerivAt_cpow_real hσ (2⁻¹ : ℝ)
    have hG : HasDerivAt
        (fun s : ℝ => posDefCpow hTσ ((-s / 2 : ℝ) : ℂ) * posDefCpow hTρ (s : ℂ) * posDefCpow hTσ ((-s / 2 : ℝ) : ℂ))
        (cfc Real.log (T ρ).m - cfc Real.log (T σ).m) 0 := by
      refine ((h1.mul h2).mul h1).congr_deriv ?_
      simp only [Pi.mul_apply, neg_zero, zero_div, Complex.ofReal_zero, posDefCpow_zero hTσ,
        posDefCpow_zero hTρ, Matrix.one_mul, Matrix.mul_one, one_smul]
      rw [add_comm ((-(2⁻¹ : ℝ)) • cfc Real.log (T σ).m), add_assoc, ← add_smul]
      norm_num
      rw [sub_eq_add_neg]
    let adjCLM : Matrix n n ℂ →L[ℝ] Matrix m m ℂ :=
      ((adjointMap T.map).restrictScalars ℝ).toContinuousLinearMap
    have hA : HasDerivAt
        (fun s : ℝ => adjointMap T.map
          (posDefCpow hTσ ((-s / 2 : ℝ) : ℂ) * posDefCpow hTρ (s : ℂ) * posDefCpow hTσ ((-s / 2 : ℝ) : ℂ)))
        (adjointMap T.map (cfc Real.log (T ρ).m - cfc Real.log (T σ).m)) 0 :=
      adjCLM.hasFDerivAt.comp_hasDerivAt 0 hG
    have hY : HasDerivAt
        (fun s : ℝ => posDefCpow hσ ((s / 2 : ℝ) : ℂ) *
          adjointMap T.map
            (posDefCpow hTσ ((-s / 2 : ℝ) : ℂ) * posDefCpow hTρ (s : ℂ) * posDefCpow hTσ ((-s / 2 : ℝ) : ℂ)) *
          posDefCpow hσ ((s / 2 : ℝ) : ℂ))
        (cfc Real.log σ.m + adjointMap T.map (cfc Real.log (T ρ).m - cfc Real.log (T σ).m)) 0 := by
      refine ((h3.mul hA).mul h3).congr_deriv ?_
      simp only [Pi.mul_apply, zero_div, neg_zero, Complex.ofReal_zero, posDefCpow_zero hσ, posDefCpow_zero hTσ,
        posDefCpow_zero hTρ, Matrix.one_mul, Matrix.mul_one, adjointMap_one (cptp_isTracePreservingMap T)]
      rw [add_comm ((2⁻¹ : ℝ) • cfc Real.log σ.m), add_assoc, ← add_smul]
      norm_num
      rw [add_comm]
    have hX := ((hasDerivAt_const (0 : ℝ) (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ))).mul hY).mul
      (hasDerivAt_const (0 : ℝ) (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ)))
    refine hX.congr_deriv ?_
    simp only [Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero]
  let X' : Matrix m m ℂ :=
    posDefCpow hρ ((2⁻¹ : ℝ) : ℂ) *
      (cfc Real.log σ.m + adjointMap T.map (cfc Real.log (T ρ).m - cfc Real.log (T σ).m)) *
      posDefCpow hρ ((2⁻¹ : ℝ) : ℂ)
  have hX'_sa : IsSelfAdjoint X' := by
    have hlogσ : (cfc Real.log σ.m).IsHermitian :=
      Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ σ.m)
    have hlogTρ : (cfc Real.log (T ρ).m).IsHermitian :=
      Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ (T ρ).m)
    have hlogTσ : (cfc Real.log (T σ).m).IsHermitian :=
      Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ (T σ).m)
    have hadj_H : (adjointMap T.map (cfc Real.log (T ρ).m - cfc Real.log (T σ).m)).IsHermitian := by
      rw [Matrix.IsHermitian, adjointMap_conjTranspose, Matrix.conjTranspose_sub, hlogTρ.eq, hlogTσ.eq]
    have hmid_H : (cfc Real.log σ.m +
        adjointMap T.map (cfc Real.log (T ρ).m - cfc Real.log (T σ).m)).IsHermitian :=
      hlogσ.add hadj_H
    have hρ_H : (posDefCpow hρ ((2⁻¹ : ℝ) : ℂ))ᴴ = posDefCpow hρ ((2⁻¹ : ℝ) : ℂ) := by
      simp [conjTranspose_posDefCpow]
    rw [← Matrix.isHermitian_iff_isSelfAdjoint, Matrix.IsHermitian]
    simp only [X', Matrix.conjTranspose_mul, hρ_H, hmid_H.eq, Matrix.mul_assoc]
  let X_sa : ℝ → selfAdjoint (Matrix m m ℂ) := fun θ =>
    ⟨Xfun θ, Matrix.isHermitian_iff_isSelfAdjoint.mp (hXfun_pos θ).isHermitian⟩
  have hX_sa_deriv : HasDerivAt X_sa ⟨X', hX'_sa⟩ 0 := by
    rw [hasDerivAt_iff_tendsto_slope, Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    exact hasDerivAt_iff_tendsto_slope.mp hX_deriv
  have hX_sa_zero : X_sa 0 = ⟨ρ.m, Matrix.isHermitian_iff_isSelfAdjoint.mp hρ.isHermitian⟩ :=
    Subtype.ext hXfun_zero
  let ρ_sa : selfAdjoint (Matrix m m ℂ) :=
    ⟨ρ.m, Matrix.isHermitian_iff_isSelfAdjoint.mp hρ.isHermitian⟩
  have hdk_sa : IsSelfAdjoint (Matrix.daleckiiKreinCLM Real.log ρ_sa ⟨X', hX'_sa⟩) := by
    rw [← Matrix.isHermitian_iff_isSelfAdjoint, Matrix.daleckiiKreinCLM_apply]
    let hρ' : ρ.m.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr ρ_sa.2
    let U : Matrix m m ℂ := (hρ'.eigenvectorUnitary : Matrix m m ℂ)
    let Γ := Matrix.dividedDiffMatrix Real.log ρ.m hρ'
    have hX'_herm : X'.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr hX'_sa
    have hM : (Uᴴ * X' * U).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hX'_herm.eq, ← Matrix.mul_assoc]
    have hhad : (Γ.map (algebraMap ℝ ℂ) ⊙ (Uᴴ * X' * U)).IsHermitian := by
      ext i j
      have hMij : starRingEnd ℂ ((Uᴴ * X' * U) j i) = (Uᴴ * X' * U) i j := by
        simpa [Matrix.conjTranspose_apply, RCLike.star_def] using
          congrArg (fun M : Matrix m m ℂ => M i j) hM.eq
      have hΓij : Γ j i = Γ i j := by
        simpa [Γ] using congrArg (fun M : Matrix m m ℝ => M i j)
          (Matrix.dividedDiffMatrix_transpose Real.log ρ.m hρ')
      rw [Matrix.conjTranspose_apply, Matrix.hadamard_apply, Matrix.hadamard_apply,
        Matrix.map_apply, Matrix.map_apply, RCLike.algebraMap_eq_ofReal, star_mul',
        RCLike.star_def, RCLike.conj_ofReal, hΓij, hMij, mul_comm]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hhad.eq, ← Matrix.mul_assoc U]
  have hlog_deriv : HasDerivAt (fun s : ℝ => spectralFunSA_pr Real.log (X_sa s))
      ⟨Matrix.daleckiiKreinCLM Real.log ρ_sa ⟨X', hX'_sa⟩, hdk_sa⟩ 0 := by
    rw [hasDerivAt_iff_tendsto_slope, Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    have hlog_cd : ContDiffOn ℝ 1 Real.log (Set.Ioi 0) :=
      (Real.contDiffOn_log.mono fun _ hx => ne_of_gt hx).of_le le_top
    have hd := ((Matrix.hasFDerivAt_spectralFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0) hlog_cd
      (fun μ hμ => (Matrix.isStrictlyPositive_iff_posDef.2 hρ).spectrum_pos (by
        simpa [hX_sa_zero] using hμ))).comp 0 hX_sa_deriv.hasFDerivAt).hasDerivAt
    rw [hX_sa_zero, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul] at hd
    exact hasDerivAt_iff_tendsto_slope.mp hd
  have hinv_deriv : HasDerivAt (fun s : ℝ => (1 + s)⁻¹) (-1) 0 := by
    convert ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))).inv (by simp) using 1
    · funext s; simp
    · norm_num
  let dGap : ℝ := (qRelativeEnt ρ σ).toReal - (qRelativeEnt (T ρ) (T σ)).toReal
  have hM_deriv : HasDerivAt Mfun (-dGap) 0 := by
    let X₀ : selfAdjoint (Matrix m m ℂ) := (1 + (0 : ℝ))⁻¹ • spectralFunSA_pr Real.log (X_sa 0)
    refine (((Matrix.hasFDerivAt_reTraceExpFun X₀).comp 0
      (hinv_deriv.smul hlog_deriv).hasFDerivAt).hasDerivAt).congr_deriv ?_
    have hexp_X₀ : NormedSpace.exp (X₀ : Matrix m m ℂ) = ρ.m := by
      rw [show (X₀ : Matrix m m ℂ) = cfc Real.log ρ.m by simp [X₀, spectralFunSA_pr, hX_sa_zero]]
      simpa using (exp_smul_cfc_log_eq_cpow_pr hρ 1).trans (posDefCpow_one hρ)
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    rw [Matrix.reTraceExpGradCLM_apply, hexp_X₀]
    dsimp only [ρ_sa]
    simp only [AddSubgroup.coe_add, add_zero, inv_one, one_smul, neg_smul,
      AddSubgroup.coe_neg, spectralFunSA_pr, hX_sa_zero, Matrix.spectralFun_def,
      Matrix.mul_add, Matrix.mul_neg, Matrix.trace_add, Matrix.trace_neg, map_add, map_neg,
      trace_mul_daleckiiKreinCLM_log_pr hρ ⟨X', hX'_sa⟩]
    have hX'_tr : RCLike.re X'.trace =
        RCLike.re (ρ.m * cfc Real.log σ.m).trace +
          (RCLike.re ((T ρ).m * cfc Real.log (T ρ).m).trace -
            RCLike.re ((T ρ).m * cfc Real.log (T σ).m).trace) := by
      have h1 : X'.trace = (ρ.m * (cfc Real.log σ.m +
          adjointMap T.map (cfc Real.log (T ρ).m - cfc Real.log (T σ).m))).trace := by
        dsimp only [X']
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← posDefCpow_add hρ,
          show ((2⁻¹ : ℝ) : ℂ) + ((2⁻¹ : ℝ) : ℂ) = 1 by push_cast; norm_num, posDefCpow_one hρ]
      have h2 : (ρ.m * adjointMap T.map (cfc Real.log (T ρ).m - cfc Real.log (T σ).m)).trace =
          ((T ρ).m * cfc Real.log (T ρ).m).trace - ((T ρ).m * cfc Real.log (T σ).m).trace := by
        rw [Matrix.trace_mul_comm, trace_adjointMap_mul, Matrix.trace_mul_comm,
          Matrix.mul_sub, Matrix.trace_sub]
        rfl
      rw [h1, Matrix.mul_add, Matrix.trace_add, map_add, h2, map_sub]
    have hD1 : (qRelativeEnt ρ σ).toReal =
        RCLike.re (ρ.m * cfc Real.log ρ.m).trace - RCLike.re (ρ.m * cfc Real.log σ.m).trace := by
      rw [qRelativeEnt_posDef_toReal hσ, HermitianMat.inner_sub_left,
        HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
      have hl1 : ρ.M.log.mat = cfc Real.log ρ.m := by
        rw [HermitianMat.log, HermitianMat.cfc_mat_eq, hρ.isHermitian.cfc_eq,
          Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]; rfl
      have hl2 : σ.M.log.mat = cfc Real.log σ.m := by
        rw [HermitianMat.log, HermitianMat.cfc_mat_eq, hσ.isHermitian.cfc_eq,
          Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]; rfl
      rw [hl1, hl2]; rfl
    have hD2 : (qRelativeEnt (T ρ) (T σ)).toReal =
        RCLike.re ((T ρ).m * cfc Real.log (T ρ).m).trace -
          RCLike.re ((T ρ).m * cfc Real.log (T σ).m).trace := by
      rw [qRelativeEnt_posDef_toReal hTσ, HermitianMat.inner_sub_left,
        HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
      have hl1 : (T ρ).M.log.mat = cfc Real.log (T ρ).m := by
        rw [HermitianMat.log, HermitianMat.cfc_mat_eq, hTρ.isHermitian.cfc_eq,
          Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]; rfl
      have hl2 : (T σ).M.log.mat = cfc Real.log (T σ).m := by
        rw [HermitianMat.log, HermitianMat.cfc_mat_eq, hTσ.isHermitian.cfc_eq,
          Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]; rfl
      rw [hl1, hl2]; rfl
    rw [hX'_tr]
    dsimp only [dGap]
    rw [hD1, hD2]
    ring
  have hlogM_deriv : HasDerivAt (fun θ => Real.log (Mfun θ)) (-dGap) 0 := by
    have h1 := hM_deriv.log (by rw [hMfun_zero]; norm_num)
    simpa only [hMfun_zero, div_one] using h1
  have hlhs_lim : Tendsto (fun θ : ℝ => Real.log (Mfun θ) / θ) (𝓝[>] 0) (𝓝 (-dGap)) := by
    have hs := hlogM_deriv.tendsto_slope_zero_right
    refine hs.congr' (Filter.Eventually.of_forall fun θ => ?_)
    simp only [zero_add, hMfun_zero, Real.log_one, sub_zero, smul_eq_mul, div_eq_inv_mul]
  exact ⟨Mfun, hlhs_lim, hfamily⟩

theorem rotated_petz_recovery_bound (T : CPTPMap m n) {ρ σ : MState m}
    (hρ : ρ.m.PosDef) (hσ : σ.m.PosDef)
    (hTρ : (T ρ).m.PosDef) (hTσ : (T σ).m.PosDef)
    {F : ℝ} (hF_pos : 0 < F)
    (hF : ∀ t : ℝ, uhlmannRootFidelity ρ (rotatedPetzCPTP T hσ hTσ t (T ρ)) ≤ F) :
    -2 * Real.log F ≤ (qRelativeEnt ρ σ).toReal - (qRelativeEnt (T ρ) (T σ)).toReal := by
  obtain ⟨Mfun, hlhs_lim, hfamily⟩ := rotated_petz_strip_family T hρ hσ hTρ hTσ
  have hbound_strip : ∀ θ : ℝ, 0 < θ → θ < 1 →
      Real.log (Mfun θ) / θ ≤ (2 / (1 + θ)) * Real.log F := by
    intro θ hθ_pos hθ_lt
    obtain ⟨hM_pos, h, h_diff, h_bdd, hθ_norm, ha_edge, hb_edge⟩ := hfamily θ hθ_pos hθ_lt
    have hz_strip : (θ : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 :=
      ⟨by simp [hθ_pos.le], by simp [hθ_lt.le]⟩
    have ha' : ∀ z ∈ re ⁻¹' {0}, ‖h z‖ ≤ (Mfun θ) ^ (2⁻¹ : ℝ) := fun z hz => by
      have hz_eq : z = Complex.I * (z.im : ℂ) :=
        Complex.ext (by simp [show z.re = 0 from hz]) (by simp)
      rw [hz_eq]
      exact ha_edge z.im
    have hb' : ∀ z ∈ re ⁻¹' {1}, ‖h z‖ ≤ F := fun z hz => by
      have hz_eq : z = 1 + Complex.I * (z.im : ℂ) :=
        Complex.ext (by simp [show z.re = 1 from hz]) (by simp)
      rw [hz_eq]
      exact (hb_edge z.im).trans (hF (-z.im))
    have h3 := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
      zero_lt_one hz_strip h_diff.diffContOnCl h_bdd ha' hb'
    simp only [Complex.ofReal_re, sub_zero, div_one, hθ_norm] at h3
    rw [← Real.rpow_mul hM_pos.le] at h3
    have hlog3 := Real.log_le_log hM_pos (h3.trans_eq rfl)
    rw [Real.log_mul (Real.rpow_pos_of_pos hM_pos _).ne' (Real.rpow_pos_of_pos hF_pos _).ne',
      Real.log_rpow hM_pos, Real.log_rpow hF_pos] at hlog3
    have h1θ_pos : 0 < 1 + θ := by linarith
    have hlin : ((1 + θ) / 2) * Real.log (Mfun θ) ≤ θ * Real.log F := by linarith
    rw [div_le_iff₀ hθ_pos]
    have hmul := mul_le_mul_of_nonneg_left hlin (show 0 ≤ 2 / (1 + θ) by positivity)
    have hlhs : 2 / (1 + θ) * ((1 + θ) / 2 * Real.log (Mfun θ)) = Real.log (Mfun θ) := by
      field_simp [h1θ_pos.ne']
    have hrhs : 2 / (1 + θ) * (θ * Real.log F) = 2 / (1 + θ) * Real.log F * θ := by ring
    linarith
  have hrhs_lim : Tendsto (fun θ : ℝ => (2 / (1 + θ)) * Real.log F) (𝓝[>] 0) (𝓝 (2 * Real.log F)) := by
    have hcont : ContinuousAt (fun θ : ℝ => (2 / (1 + θ)) * Real.log F) 0 :=
      (continuousAt_const.div (continuousAt_const.add continuousAt_id)
        (show (1 : ℝ) + id 0 ≠ 0 by norm_num)).mul continuousAt_const
    have hlim : Tendsto (fun θ : ℝ => (2 / (1 + θ)) * Real.log F) (𝓝[>] 0)
        (𝓝 ((2 / (1 + 0)) * Real.log F)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [add_zero, div_one] using hlim
  have hev : ∀ᶠ θ : ℝ in 𝓝[>] 0, Real.log (Mfun θ) / θ ≤ (2 / (1 + θ)) * Real.log F := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with θ hθ
    exact hbound_strip θ hθ.1 hθ.2
  have hle := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hev
  linarith

theorem rotated_petz_recovery_iSup_bound (T : CPTPMap m n) {ρ σ : MState m}
    (hρ : ρ.m.PosDef) (hσ : σ.m.PosDef)
    (hTρ : (T ρ).m.PosDef) (hTσ : (T σ).m.PosDef) :
    let Fsup : ℝ := ⨆ t : ℝ, uhlmannRootFidelity ρ (rotatedPetzCPTP T hσ hTσ t (T ρ))
    0 < Fsup ∧ Fsup ≤ 1 ∧
    -2 * Real.log Fsup ≤ (qRelativeEnt ρ σ).toReal - (qRelativeEnt (T ρ) (T σ)).toReal ∧
    Real.exp (-((qRelativeEnt ρ σ).toReal - (qRelativeEnt (T ρ) (T σ)).toReal)) ≤ Fsup ^ 2 := by
  intro Fsup
  have hbdd : BddAbove (Set.range fun t : ℝ =>
      uhlmannRootFidelity ρ (rotatedPetzCPTP T hσ hTσ t (T ρ))) :=
    ⟨1, by rintro _ ⟨t, rfl⟩; exact uhlmannRootFidelity_le_one _ _⟩
  have hpos0 : 0 < uhlmannRootFidelity ρ (rotatedPetzCPTP T hσ hTσ 0 (T ρ)) :=
    uhlmannRootFidelity_pos_of_posDef hρ _
  have hF_pos : 0 < Fsup := lt_of_lt_of_le hpos0 (le_ciSup hbdd 0)
  have hF_le1 : Fsup ≤ 1 := ciSup_le fun t => uhlmannRootFidelity_le_one _ _
  have hbound : -2 * Real.log Fsup ≤
      (qRelativeEnt ρ σ).toReal - (qRelativeEnt (T ρ) (T σ)).toReal :=
    rotated_petz_recovery_bound T hρ hσ hTρ hTσ hF_pos fun t => le_ciSup hbdd t
  have hexp : Real.exp (-((qRelativeEnt ρ σ).toReal - (qRelativeEnt (T ρ) (T σ)).toReal)) ≤
      Fsup ^ 2 := by
    have h1 : -((qRelativeEnt ρ σ).toReal - (qRelativeEnt (T ρ) (T σ)).toReal) ≤
        Real.log (Fsup ^ 2) := by
      rw [Real.log_pow]
      push_cast
      linarith
    calc Real.exp (-((qRelativeEnt ρ σ).toReal - (qRelativeEnt (T ρ) (T σ)).toReal))
        ≤ Real.exp (Real.log (Fsup ^ 2)) := Real.exp_le_exp.mpr h1
      _ = Fsup ^ 2 := Real.exp_log (pow_pos hF_pos 2)
  exact ⟨hF_pos, hF_le1, hbound, hexp⟩

end UhlmannFidelityAndRotatedPetzBound

section FawziRennerAndControls

variable {d₁ d₂ d₃ : Type u}
  [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂] [Fintype d₃] [DecidableEq d₃]

theorem posDef_traceRight_of_posDef {ρ : MState (d₁ × d₂)} (hρ : ρ.m.PosDef) :
    ρ.traceRight.m.PosDef := by
  have : Nonempty d₂ := by
    by_contra h
    rw [not_nonempty_iff] at h
    have htr := ρ.tr
    rw [← HermitianMat.sum_eigenvalues_eq_trace, Finset.univ_eq_empty, Finset.sum_empty] at htr
    norm_num at htr
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨ρ.traceRight.M.H, fun x hx => ?_⟩
  have hsum : star x ⬝ᵥ ρ.traceRight.m *ᵥ x =
      ∑ k : d₂, star (fun p : d₁ × d₂ => if p.2 = k then x p.1 else 0) ⬝ᵥ
        ρ.m *ᵥ (fun p : d₁ × d₂ => if p.2 = k then x p.1 else 0) := by
    have hL : star x ⬝ᵥ ρ.traceRight.m *ᵥ x =
        ∑ k : d₂, ∑ i : d₁, ∑ i' : d₁, star (x i) * ρ.m (i, k) (i', k) * x i' := by
      simp only [dotProduct, Matrix.mulVec, MState.m, MState.traceRight_M, HermitianMat.traceRight_mat,
        Matrix.traceRight_apply, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      calc (∑ i : d₁, ∑ i' : d₁, ∑ k : d₂, star (x i) * (ρ.m (i, k) (i', k) * x i'))
          = ∑ i : d₁, ∑ k : d₂, ∑ i' : d₁, star (x i) * ρ.m (i, k) (i', k) * x i' := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans ?_
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i' _ => by ring
        _ = ∑ k : d₂, ∑ i : d₁, ∑ i' : d₁, star (x i) * ρ.m (i, k) (i', k) * x i' :=
              Finset.sum_comm
    rw [hL]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single k (fun b1 _ hb1 => by simp [hb1])
      (fun h => absurd (Finset.mem_univ k) h)]
    simp only [↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_eq_single k (fun b2 _ hb2 => by simp [hb2])
      (fun h => absurd (Finset.mem_univ k) h)]
    simp only [↓reduceIte]; ring
  rw [hsum, RCLike.pos_iff]
  refine ⟨?_, ?_⟩
  · rw [map_sum]
    have hne : ∀ k : d₂, (fun p : d₁ × d₂ => if p.2 = k then x p.1 else 0) ≠ 0 := by
      intro k h0
      apply hx
      funext i
      have hi := congrFun h0 (i, k)
      simpa using hi
    exact Finset.sum_pos (fun k _ =>
      (RCLike.pos_iff.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hρ).2 (hne k))).1)
      Finset.univ_nonempty
  · rw [map_sum]
    exact Finset.sum_eq_zero fun k _ => hρ.isHermitian.im_star_dotProduct_mulVec_self _

theorem posDef_traceLeft_of_posDef {ρ : MState (d₁ × d₂)} (hρ : ρ.m.PosDef) :
    ρ.traceLeft.m.PosDef := by
  have : Nonempty d₁ := by
    by_contra h
    rw [not_nonempty_iff] at h
    have htr := ρ.tr
    rw [← HermitianMat.sum_eigenvalues_eq_trace, Finset.univ_eq_empty, Finset.sum_empty] at htr
    norm_num at htr
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨ρ.traceLeft.M.H, fun x hx => ?_⟩
  have hsum : star x ⬝ᵥ ρ.traceLeft.m *ᵥ x =
      ∑ k : d₁, star (fun p : d₁ × d₂ => if p.1 = k then x p.2 else 0) ⬝ᵥ
        ρ.m *ᵥ (fun p : d₁ × d₂ => if p.1 = k then x p.2 else 0) := by
    have hL : star x ⬝ᵥ ρ.traceLeft.m *ᵥ x =
        ∑ k : d₁, ∑ y : d₂, ∑ y' : d₂, star (x y) * ρ.m (k, y) (k, y') * x y' := by
      simp only [dotProduct, Matrix.mulVec, MState.m, MState.traceLeft_M, HermitianMat.traceLeft_mat,
        Matrix.traceLeft_apply, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      calc (∑ y : d₂, ∑ y' : d₂, ∑ k : d₁, star (x y) * (ρ.m (k, y) (k, y') * x y'))
          = ∑ y : d₂, ∑ k : d₁, ∑ y' : d₂, star (x y) * ρ.m (k, y) (k, y') * x y' := by
              refine Finset.sum_congr rfl fun y _ => Finset.sum_comm.trans ?_
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y' _ => by ring
        _ = ∑ k : d₁, ∑ y : d₂, ∑ y' : d₂, star (x y) * ρ.m (k, y) (k, y') * x y' :=
              Finset.sum_comm
    rw [hL]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single k (fun a1 _ ha1 => Finset.sum_eq_zero fun y _ => by simp [ha1])
      (fun h => absurd (Finset.mem_univ k) h)]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [ite_true, Finset.mul_sum]
    rw [Finset.sum_eq_single k (fun a2 _ ha2 => Finset.sum_eq_zero fun y' _ => by simp [ha2])
      (fun h => absurd (Finset.mem_univ k) h)]
    refine Finset.sum_congr rfl fun y' _ => by simp only [ite_true]; ring
  rw [hsum, RCLike.pos_iff]
  refine ⟨?_, ?_⟩
  · rw [map_sum]
    have hne : ∀ k : d₁, (fun p : d₁ × d₂ => if p.1 = k then x p.2 else 0) ≠ 0 := by
      intro k h0
      apply hx
      funext y
      have hy := congrFun h0 (k, y)
      simpa using hy
    exact Finset.sum_pos (fun k _ =>
      (RCLike.pos_iff.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hρ).2 (hne k))).1)
      Finset.univ_nonempty
  · rw [map_sum]
    exact Finset.sum_eq_zero fun k _ => hρ.isHermitian.im_star_dotProduct_mulVec_self _

theorem posDef_relabel_of_posDef {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : MState a} (hρ : ρ.m.PosDef) (f : b ≃ a) :
    (ρ.relabel f).m.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(ρ.relabel f).M.H, fun x hx => ?_⟩
  have heq : star x ⬝ᵥ (ρ.relabel f).m *ᵥ x =
      star (x ∘ f.symm) ⬝ᵥ ρ.m *ᵥ (x ∘ f.symm) := by
    simp only [dotProduct, Matrix.mulVec, MState.relabel_m, Matrix.submatrix_apply,
      Pi.star_apply, Function.comp_apply]
    rw [← f.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Equiv.symm_apply_apply]
    congr 1
    rw [← f.sum_comp]
    refine Finset.sum_congr rfl fun j _ => by simp
  rw [heq]
  have hx' : x ∘ f.symm ≠ 0 := fun h0 => hx (funext fun i => by
    have := congrFun h0 (f i); simpa using this)
  exact (Matrix.posDef_iff_dotProduct_mulVec.mp hρ).2 hx'

theorem posDef_uniform_prod_of_posDef [Nonempty d₁] {τ : MState d₂} (hτ : τ.m.PosDef) :
    ((MState.uniform : MState d₁).prod τ).m.PosDef := by
  let n : ℝ := (Fintype.card d₁ : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨((MState.uniform : MState d₁).prod τ).M.H, fun x hx => ?_⟩
  have hsum : star x ⬝ᵥ ((MState.uniform : MState d₁).prod τ).m *ᵥ x =
      ((n⁻¹ : ℝ) : ℂ) * ∑ a : d₁, star (fun b => x (a, b)) ⬝ᵥ τ.m *ᵥ (fun b => x (a, b)) := by
    have hu : ∀ a a' : d₁, (MState.uniform : MState d₁).m a a' =
        if a = a' then ((n⁻¹ : ℝ) : ℂ) else 0 := fun a a' => by
      simp [MState.uniform, MState.coe_ofClassical, MState.m, HermitianMat.diagonal_mat,
        Matrix.diagonal_apply, ProbDistribution.uniform_def, n]
    simp only [dotProduct, Matrix.mulVec, MState.prod, MState.m, HermitianMat.kronecker_mat,
      Matrix.kronecker_apply, Pi.star_apply, Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    calc ∑ b : d₂, star (x (a, b)) *
            ∑ a' : d₁, ∑ b' : d₂, (MState.uniform : MState d₁).m a a' * τ.m b b' * x (a', b')
        = ∑ b : d₂, ((n⁻¹ : ℝ) : ℂ) * (star (x (a, b)) * ∑ b' : d₂, τ.m b b' * x (a, b')) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          have ha' : ∀ a' : d₁,
              ∑ b' : d₂, (MState.uniform : MState d₁).m a a' * τ.m b b' * x (a', b') =
              if a' = a then ((n⁻¹ : ℝ) : ℂ) * ∑ b' : d₂, τ.m b b' * x (a, b') else 0 := fun a' => by
            rw [hu a a']
            by_cases h : a' = a
            · subst h
              simp only [↓reduceIte, Finset.mul_sum]
              refine Finset.sum_congr rfl fun b' _ => by ring
            · simp [h, Ne.symm h]
          simp_rw [ha']
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
      _ = ((n⁻¹ : ℝ) : ℂ) * ∑ b : d₂, star (x (a, b)) * ∑ b' : d₂, τ.m b b' * x (a, b') := by
          rw [← Finset.mul_sum]
  rw [hsum, RCLike.pos_iff]
  have hne : ∃ a : d₁, (fun b : d₂ => x (a, b)) ≠ 0 := by
    by_contra h
    push_neg at h
    apply hx
    funext ⟨a, b⟩
    exact congrFun (h a) b
  refine ⟨?_, ?_⟩
  · rw [RCLike.re_eq_complex_re, Complex.re_ofReal_mul, Complex.re_sum]
    refine mul_pos (inv_pos.mpr hn) ?_
    rcases hne with ⟨a₀, ha₀⟩
    refine Finset.sum_pos' (fun a _ => ?_) ⟨a₀, Finset.mem_univ a₀,
      (RCLike.pos_iff.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hτ).2 ha₀)).1⟩
    by_cases ha : (fun b : d₂ => x (a, b)) = 0
    · simp [ha]
    · exact ((RCLike.pos_iff.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hτ).2 ha)).1).le
  · rw [RCLike.im_eq_complex_im, Complex.im_ofReal_mul, Complex.im_sum]
    have h0 : ∑ a : d₁, (star (fun b => x (a, b)) ⬝ᵥ τ.m *ᵥ (fun b => x (a, b))).im = 0 :=
      Finset.sum_eq_zero fun a _ => by
        simpa [RCLike.im_eq_complex_im] using hτ.isHermitian.im_star_dotProduct_mulVec_self (fun b => x (a, b))
    rw [h0, mul_zero]

private lemma qRelativeEnt_uniform_prod_traceLeft_toReal [Nonempty d₁]
    {ρ : MState (d₁ × d₂)} (hρ : ρ.m.PosDef) :
    (qRelativeEnt ρ ((MState.uniform : MState d₁).prod ρ.traceLeft)).toReal =
      Sᵥₙ ρ.traceLeft - Sᵥₙ ρ + Real.log (Fintype.card d₁ : ℝ) := by
  let n : ℝ := (Fintype.card d₁ : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hσ : ((MState.uniform : MState d₁).prod ρ.traceLeft).m.PosDef :=
    posDef_uniform_prod_of_posDef (posDef_traceLeft_of_posDef hρ)
  rw [qRelativeEnt_posDef_toReal hσ]
  let Ia : HermitianMat d₁ ℂ := n⁻¹ • 1
  have hIa : (MState.uniform : MState d₁).M = Ia := by
    apply HermitianMat.ext
    ext x y
    simp only [MState.uniform, MState.coe_ofClassical, HermitianMat.diagonal_mat,
      Matrix.diagonal_apply, Ia, HermitianMat.mat_smul, HermitianMat.mat_one,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ProbDistribution.uniform_def, n]
    by_cases h : x = y <;> simp [h]
  have hlog_prod : ((MState.uniform : MState d₁).prod ρ.traceLeft).M.log =
      ((1 : HermitianMat d₁ ℂ) ⊗ₖ ρ.traceLeft.M.log) +
      ((1 : HermitianMat d₁ ℂ) ⊗ₖ (ρ.traceLeft.M.cfc (fun x => if x = 0 then 0 else Real.log n⁻¹))) := by
    change ((MState.uniform : MState d₁).M ⊗ₖ ρ.traceLeft.M).log = _
    rw [hIa]
    let UB := ρ.traceLeft.M.H.eigenvectorUnitary
    let W : 𝐔[d₁ × d₂] := ⟨(1 : Matrix d₁ d₁ ℂ) ⊗ₖ UB.val,
      Matrix.kronecker_mem_unitary (one_mem _) UB.2⟩
    have hdiag : Ia ⊗ₖ ρ.traceLeft.M =
        (HermitianMat.diagonal ℂ (fun p : d₁ × d₂ => n⁻¹ * ρ.traceLeft.M.H.eigenvalues p.2)).conj W.val := by
      apply HermitianMat.ext
      rw [HermitianMat.kronecker_mat, HermitianMat.conj_apply_mat, HermitianMat.diagonal_mat]
      simp only [Ia, HermitianMat.mat_smul, HermitianMat.mat_one]
      have hsB : ρ.traceLeft.M.mat = UB.val * Matrix.diagonal (fun j => (ρ.traceLeft.M.H.eigenvalues j : ℂ)) * UB.valᴴ := by
        simpa [UB, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
          ρ.traceLeft.M.H.spectral_theorem
      have h1 : (1 : Matrix d₁ d₁ ℂ) = (1 : Matrix d₁ d₁ ℂ) * (1 : Matrix d₁ d₁ ℂ) * (1 : Matrix d₁ d₁ ℂ)ᴴ := by simp
      have hW : W.val = (1 : Matrix d₁ d₁ ℂ) ⊗ₖ UB.val := rfl
      rw [hW, Matrix.conjTranspose_kronecker, Matrix.smul_kronecker]
      conv_lhs => rw [h1]; rw [hsB]
      rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2
      ext ⟨i, x⟩ ⟨j, y⟩
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.kronecker_apply, Matrix.diagonal_apply,
        Matrix.one_apply, Prod.mk.injEq, Complex.ofReal_mul]
      by_cases h1' : i = j <;> by_cases h2' : x = y <;> simp [h1', h2']
    rw [hdiag, HermitianMat.log, HermitianMat.cfc_conj_unitary, HermitianMat.cfc_diagonal]
    apply HermitianMat.ext
    rw [HermitianMat.conj_apply_mat, HermitianMat.diagonal_mat, HermitianMat.mat_add,
      HermitianMat.kronecker_mat, HermitianMat.kronecker_mat, HermitianMat.log,
      HermitianMat.cfc_mat_eq, HermitianMat.cfc_mat_eq, HermitianMat.mat_one]
    have hW : W.val = (1 : Matrix d₁ d₁ ℂ) ⊗ₖ UB.val := rfl
    rw [hW, Matrix.conjTranspose_kronecker, ← Matrix.kronecker_add, ← Matrix.add_mul, ← Matrix.mul_add]
    have h1 : (1 : Matrix d₁ d₁ ℂ) = (1 : Matrix d₁ d₁ ℂ) * (1 : Matrix d₁ d₁ ℂ) * (1 : Matrix d₁ d₁ ℂ)ᴴ := by simp
    conv_rhs => rw [h1]
    rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
    congr 2
    ext ⟨i, x⟩ ⟨j, y⟩
    simp only [Matrix.kronecker_apply, Matrix.diagonal_apply, Matrix.add_apply, Matrix.one_apply,
      Prod.mk.injEq, Function.comp_apply]
    by_cases h1' : i = j <;> by_cases h2' : x = y
    · subst h1'; subst h2'
      simp only [true_and, ↓reduceIte, one_mul, ← Complex.ofReal_add]
      congr 1
      by_cases h0 : ρ.traceLeft.M.H.eigenvalues x = 0
      · rw [h0]; simp
      · simp only [h0, ↓reduceIte]
        rw [Real.log_mul (inv_ne_zero hn.ne') h0, add_comm]
    · simp [h1', h2']
    · simp [h1', h2']
    · simp [h1', h2']
  have htr_id : ∀ (X : HermitianMat d₂ ℂ),
      ⟪ρ.M, (1 : HermitianMat d₁ ℂ) ⊗ₖ X⟫ = ⟪ρ.traceLeft.M, X⟫ := fun X => by
    rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
    apply congrArg Complex.re
    simp only [HermitianMat.kronecker_mat, HermitianMat.mat_one, MState.traceLeft_M,
      HermitianMat.traceLeft_mat, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.kronecker_apply, Matrix.one_apply, Matrix.traceLeft_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [Finset.sum_mul]
    calc (∑ i : d₁, ∑ i' : d₁, ∑ j' : d₂,
          ρ.M.mat (i, j) (i', j') * ((if i' = i then (1 : ℂ) else 0) * X.mat j' j))
        = ∑ i : d₁, ∑ j' : d₂, ρ.M.mat (i, j) (i, j') * X.mat j' j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i
              (fun i' _ hi' => Finset.sum_eq_zero fun j' _ => by simp [hi'])
              (fun h => absurd (Finset.mem_univ i) h)]
            simp only [↓reduceIte, one_mul]
      _ = ∑ j' : d₂, ∑ i : d₁, ρ.M.mat (i, j) (i, j') * X.mat j' j := Finset.sum_comm
  have hlog_self : ⟪ρ.M, ρ.M.log⟫ = -Sᵥₙ ρ := by
    rw [Sᵥₙ_eq_neg_trace_log, HermitianMat.inner_comm]; ring
  have hlog_left : ⟪ρ.traceLeft.M, ρ.traceLeft.M.log⟫ = -Sᵥₙ ρ.traceLeft := by
    rw [Sᵥₙ_eq_neg_trace_log, HermitianMat.inner_comm]; ring
  have hsupp : ⟪ρ.traceLeft.M, ρ.traceLeft.M.cfc (fun x => if x = 0 then 0 else Real.log n⁻¹)⟫ =
      Real.log n⁻¹ := by
    rw [HermitianMat.inner_eq_re_trace, HermitianMat.trace_mul_cfc]
    have ht : ∀ j : d₂, ρ.traceLeft.M.H.eigenvalues j *
        (if ρ.traceLeft.M.H.eigenvalues j = 0 then 0 else Real.log n⁻¹) =
        ρ.traceLeft.M.H.eigenvalues j * Real.log n⁻¹ := fun j => by
      by_cases h0 : ρ.traceLeft.M.H.eigenvalues j = 0
      · simp only [h0, ↓reduceIte, zero_mul]
      · simp only [h0, ↓reduceIte]
    simp_rw [ht, ← Finset.sum_mul, HermitianMat.sum_eigenvalues_eq_trace, ρ.traceLeft.tr, one_mul]
  rw [HermitianMat.inner_sub_left, hlog_prod, HermitianMat.inner_add_right, htr_id, htr_id,
    hlog_self, hlog_left, hsupp, Real.log_inv]
  ring

private lemma qRelativeEnt_relabel_pr {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ σ : MState a) (f : b ≃ a) :
    qRelativeEnt (ρ.relabel f) (σ.relabel f) = qRelativeEnt ρ σ := by
  let P : Matrix b a ℂ := Matrix.of fun i j => if f i = j then 1 else 0
  have hP : Pᴴ * P = 1 := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    have h1 : ∀ k : b, star (if f k = i then (1 : ℂ) else 0) * (if f k = j then 1 else 0) =
        if k = f.symm i then (if i = j then 1 else 0) else 0 := fun k => by
      by_cases hk : k = f.symm i
      · subst hk
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      · have hne : f k ≠ i := fun h => hk (f.injective (by simp [h]))
        simp [hk, hne]
    simp_rw [h1]; simp
  have hconj : ∀ (τ : MState a), τ.relabel f = τ.conj_isometry P hP := fun τ => by
    apply MState.ext_m
    ext i j
    simp only [MState.relabel_m, Matrix.submatrix_apply, MState.conj_isometry, MState.m,
      HermitianMat.conj_apply_mat, Matrix.mul_apply, Matrix.conjTranspose_apply, P, Matrix.of_apply]
    have h1 : ∀ x : a,
        (∑ y : a, (if f i = y then (1 : ℂ) else 0) * τ.m y x) * star (if f j = x then (1 : ℂ) else 0) =
        if x = f j then τ.m (f i) (f j) else 0 := fun x => by
      have hy : ∀ y : a, (if f i = y then (1 : ℂ) else 0) * τ.m y x =
          if y = f i then τ.m (f i) x else 0 := fun y => by
        by_cases h : y = f i
        · subst h; simp
        · simp [h, Ne.symm h]
      simp_rw [hy]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      by_cases hx : x = f j
      · subst hx; simp
      · simp [hx, Ne.symm hx]
    simp_rw [h1]; simp
  rw [hconj ρ, hconj σ]
  exact qRelativeEnt_isometry ρ σ P hP

theorem cptpMap_traceRight_apply {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : MState (a × b)) :
    (CPTPMap.traceRight : CPTPMap (a × b) a) ρ = ρ.traceRight := by
  apply MState.ext_m
  ext i j
  change (∑ k : b,
    (Matrix.of fun (x : a) (p : a × b) => if p.1 = x ∧ p.2 = k then (1 : ℂ) else 0) * ρ.m *
    (Matrix.of fun (x : a) (p : a × b) => if p.1 = x ∧ p.2 = k then (1 : ℂ) else 0)ᴴ) i j =
    ∑ k : b, ρ.m (i, k) (j, k)
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ∀ x : a, ∀ y : b,
      (∑ p₁ : a, ∑ p₂ : b, (if p₁ = i ∧ p₂ = k then (1 : ℂ) else 0) * ρ.m (p₁, p₂) (x, y)) *
        star (if x = j ∧ y = k then (1 : ℂ) else 0) =
      if x = j ∧ y = k then ρ.m (i, k) (j, k) else 0 := fun x y => by
    have hinner : (∑ p₁ : a, ∑ p₂ : b, (if p₁ = i ∧ p₂ = k then (1 : ℂ) else 0) * ρ.m (p₁, p₂) (x, y)) =
        ρ.m (i, k) (x, y) := by
      rw [Finset.sum_eq_single i
        (fun p₁ _ hp₁ => Finset.sum_eq_zero fun p₂ _ => by simp [hp₁])
        (fun h => absurd (Finset.mem_univ i) h)]
      rw [Finset.sum_eq_single k
        (fun p₂ _ hp₂ => by simp [hp₂])
        (fun h => absurd (Finset.mem_univ k) h)]
      simp
    rw [hinner]
    by_cases hxy : x = j ∧ y = k
    · rcases hxy with ⟨rfl, rfl⟩; simp
    · simp [hxy]
  simp_rw [h1]
  rw [Finset.sum_eq_single j
    (fun x _ hx => Finset.sum_eq_zero fun y _ => by simp [hx])
    (fun h => absurd (Finset.mem_univ j) h)]
  rw [Finset.sum_eq_single k
    (fun y _ hy => by simp [hy])
    (fun h => absurd (Finset.mem_univ k) h)]
  simp

theorem qcmi_eq_relativeEntropy_diff [Nonempty d₁] {ρ : MState (d₁ × d₂ × d₃)} (hρ : ρ.m.PosDef) :
    let trC : CPTPMap ((d₁ × d₂) × d₃) (d₁ × d₂) := CPTPMap.traceRight
    let A : MState ((d₁ × d₂) × d₃) := ρ.assoc'
    let B : MState ((d₁ × d₂) × d₃) := ((MState.uniform : MState d₁).prod ρ.traceLeft).assoc'
    qcmi ρ = (qRelativeEnt A B).toReal - (qRelativeEnt (trC A) (trC B)).toReal := by
  intro trC A B
  have hB_tr : trC B = (MState.uniform : MState d₁).prod ρ.traceLeft.traceRight := by
    rw [show trC B = B.traceRight from cptpMap_traceRight_apply B]
    apply MState.ext_m
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [B, MState.traceRight_M, MState.m, MState.assoc', MState.relabel_m, MState.prod,
      HermitianMat.traceRight_mat, HermitianMat.kronecker_mat, Matrix.traceRight_apply,
      Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.kronecker_apply]
    rw [← Finset.mul_sum]
  have hA_tr_eq : trC A = A.traceRight := cptpMap_traceRight_apply A
  have hA_tr_left : A.traceRight.traceLeft = ρ.traceLeft.traceRight := MState.traceRight_left_assoc' ρ
  have hAB : (qRelativeEnt A B).toReal =
      Sᵥₙ ρ.traceLeft - Sᵥₙ ρ + Real.log (Fintype.card d₁ : ℝ) := by
    change (qRelativeEnt (ρ.relabel (Equiv.prodAssoc d₁ d₂ d₃))
      (((MState.uniform : MState d₁).prod ρ.traceLeft).relabel (Equiv.prodAssoc d₁ d₂ d₃))).toReal = _
    rw [qRelativeEnt_relabel_pr, qRelativeEnt_uniform_prod_traceLeft_toReal hρ]
  have hA_tr_pos : A.traceRight.m.PosDef :=
    posDef_traceRight_of_posDef (posDef_relabel_of_posDef hρ (Equiv.prodAssoc d₁ d₂ d₃))
  have hAB_tr : (qRelativeEnt (trC A) (trC B)).toReal =
      Sᵥₙ ρ.traceLeft.traceRight - Sᵥₙ ρ.assoc'.traceRight + Real.log (Fintype.card d₁ : ℝ) := by
    rw [hA_tr_eq, hB_tr, ← hA_tr_left, qRelativeEnt_uniform_prod_traceLeft_toReal hA_tr_pos,
      hA_tr_left]
  rw [hAB, hAB_tr]
  unfold qcmi
  ring

theorem ssa_exact_recovery_iff [Nonempty d₁] {ρ : MState (d₁ × d₂ × d₃)} (hρ : ρ.m.PosDef) :
    let trC : CPTPMap ((d₁ × d₂) × d₃) (d₁ × d₂) := CPTPMap.traceRight
    let A : MState ((d₁ × d₂) × d₃) := ρ.assoc'
    let B : MState ((d₁ × d₂) × d₃) := ((MState.uniform : MState d₁).prod ρ.traceLeft).assoc'
    let hB : B.m.PosDef := posDef_relabel_of_posDef
      (posDef_uniform_prod_of_posDef (posDef_traceLeft_of_posDef hρ)) (Equiv.prodAssoc d₁ d₂ d₃)
    let hTB : (trC B).m.PosDef := by
      rw [show trC B = B.traceRight from cptpMap_traceRight_apply B]
      exact posDef_traceRight_of_posDef hB
    qcmi ρ = 0 ↔ petzRecoveryCPTP trC hB hTB (trC A) = A := by
  intro trC A B hB hTB
  have hA : A.m.PosDef := posDef_relabel_of_posDef hρ (Equiv.prodAssoc d₁ d₂ d₃)
  have hTA : (trC A).m.PosDef := by
    rw [show trC A = A.traceRight from cptpMap_traceRight_apply A]
    exact posDef_traceRight_of_posDef hA
  have hdiff := qcmi_eq_relativeEntropy_diff hρ
  have hA_fin : qRelativeEnt A B ≠ ⊤ := qRelativeEnt_posDef_ne_top hB
  have hTA_fin : qRelativeEnt (trC A) (trC B) ≠ ⊤ := qRelativeEnt_posDef_ne_top hTB
  constructor
  · intro h0
    have heq_real : (qRelativeEnt (trC A) (trC B)).toReal = (qRelativeEnt A B).toReal := by
      linarith
    have heq : qRelativeEnt (trC A) (trC B) = qRelativeEnt A B :=
      (ENNReal.toReal_eq_toReal_iff' hTA_fin hA_fin).mp heq_real
    exact (petz_exact_recovery_iff trC hA hB hTA hTB).mp heq
  · intro hrec
    have heq := (petz_exact_recovery_iff trC hA hB hTA hTB).mpr hrec
    rw [hdiff, heq, sub_self]

theorem fawzi_renner_rotated_petz_bound [Nonempty d₁] {ρ : MState (d₁ × d₂ × d₃)}
    (hρ : ρ.m.PosDef) :
    let trC : CPTPMap ((d₁ × d₂) × d₃) (d₁ × d₂) := CPTPMap.traceRight
    let A : MState ((d₁ × d₂) × d₃) := ρ.assoc'
    let B : MState ((d₁ × d₂) × d₃) := ((MState.uniform : MState d₁).prod ρ.traceLeft).assoc'
    let hB : B.m.PosDef := posDef_relabel_of_posDef
      (posDef_uniform_prod_of_posDef (posDef_traceLeft_of_posDef hρ)) (Equiv.prodAssoc d₁ d₂ d₃)
    let hTB : (trC B).m.PosDef := by
      rw [show trC B = B.traceRight from cptpMap_traceRight_apply B]
      exact posDef_traceRight_of_posDef hB
    let Fsup : ℝ := ⨆ t : ℝ, uhlmannRootFidelity A (rotatedPetzCPTP trC hB hTB t (trC A))
    (-2) * Real.log Fsup ≤ qcmi ρ ∧ Real.exp (-(qcmi ρ)) ≤ Fsup ^ 2 := by
  intro trC A B hB hTB Fsup
  have hA : A.m.PosDef := posDef_relabel_of_posDef hρ (Equiv.prodAssoc d₁ d₂ d₃)
  have hTA : (trC A).m.PosDef := by
    rw [show trC A = A.traceRight from cptpMap_traceRight_apply A]
    exact posDef_traceRight_of_posDef hA
  have hrot := rotated_petz_recovery_iSup_bound trC hA hB hTA hTB
  have hdiff := qcmi_eq_relativeEntropy_diff hρ
  rw [← hdiff] at hrot
  exact ⟨hrot.2.2.1, hrot.2.2.2⟩

def qubitDiagThreeQuarter : MState (Fin 2) where
  M := ⟨Matrix.diagonal ![((3 / 4 : ℝ) : ℂ), ((1 / 4 : ℝ) : ℂ)], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]⟩
  nonneg := by
    have hpsd : (Matrix.diagonal ![((3 / 4 : ℝ) : ℂ), ((1 / 4 : ℝ) : ℂ)]).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      fin_cases i
      · rw [RCLike.nonneg_iff]; constructor <;> norm_num
      · rw [RCLike.nonneg_iff]; constructor <;> norm_num
    exact HermitianMat.zero_le_iff.mpr hpsd
  tr := by
    change (Matrix.diagonal ![((3 / 4 : ℝ) : ℂ), ((1 / 4 : ℝ) : ℂ)]).trace.re = 1
    simp [Matrix.trace, Fin.sum_univ_two]
    norm_num

theorem qubitDiagThreeQuarter_posDef : qubitDiagThreeQuarter.m.PosDef := by
  change (Matrix.diagonal ![((3 / 4 : ℝ) : ℂ), ((1 / 4 : ℝ) : ℂ)]).PosDef
  rw [Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i
  · rw [RCLike.pos_iff]; constructor <;> norm_num
  · rw [RCLike.pos_iff]; constructor <;> norm_num

theorem qubitUniform_posDef : (MState.uniform : MState (Fin 2)).m.PosDef := by
  have heq : (MState.uniform : MState (Fin 2)).m =
      Matrix.diagonal ![((2⁻¹ : ℝ) : ℂ), ((2⁻¹ : ℝ) : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [MState.uniform, MState.coe_ofClassical, MState.m, HermitianMat.diagonal_mat,
        ProbDistribution.uniform_def]
  rw [heq, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i
  · rw [RCLike.pos_iff]; constructor <;> norm_num
  · rw [RCLike.pos_iff]; constructor <;> norm_num

def qubitCoherentPosDef : MState (Fin 2) :=
  qubitDiagThreeQuarter.U_conj Qubit.H

theorem qubitCoherentPosDef_posDef : qubitCoherentPosDef.m.PosDef := by
  change (Qubit.H.val * qubitDiagThreeQuarter.m * Qubit.H.valᴴ).PosDef
  have hunit : IsUnit Qubit.H.valᴴ := by
    refine ⟨⟨Qubit.H.valᴴ, Qubit.H.val, ?_, ?_⟩, rfl⟩
    · exact Unitary.coe_star_mul_self Qubit.H
    · exact Unitary.coe_mul_star_self Qubit.H
  have h := (Matrix.IsUnit.posDef_star_left_conjugate_iff hunit).mpr qubitDiagThreeQuarter_posDef
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] using h

def qubitCompleteDephasing : CPTPMap (Fin 2) (Fin 2) where
  map := MatrixMap.of_kraus
    (fun r : Fin 2 => Matrix.single r r (1 : ℂ))
    (fun r : Fin 2 => Matrix.single r r (1 : ℂ))
  cp := MatrixMap.of_kraus_isCompletelyPositive _
  TP := MatrixMap.IsTracePreserving.of_kraus_isTracePreserving _ _ (by
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply,
      Matrix.one_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp)

theorem petz_exact_recovery_unitary_witness :
    let T := CPTPMap.ofUnitary Qubit.H
    let ρ := qubitDiagThreeQuarter
    let σ : MState (Fin 2) := MState.uniform
    have hρ : ρ.m.PosDef := qubitDiagThreeQuarter_posDef
    have hσ : σ.m.PosDef := qubitUniform_posDef
    have hTρ : (T ρ).m.PosDef := qubitCoherentPosDef_posDef
    have hTσ : (T σ).m.PosDef := by
      have heq : T σ = σ := by
        apply MState.ext_m
        have hU : (T σ).m = Qubit.H.val * σ.m * Qubit.H.valᴴ := rfl
        have hσI : σ.m = ((2⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [σ, MState.uniform, MState.coe_ofClassical, MState.m, HermitianMat.diagonal_mat,
              ProbDistribution.uniform_def]
        have hHH : Qubit.H.val * Qubit.H.valᴴ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self Qubit.H
        rw [hU, hσI, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hHH]
      rwa [heq]
    qRelativeEnt (T ρ) (T σ) = qRelativeEnt ρ σ ∧
    petzRecoveryCPTP T hσ hTσ (T ρ) = ρ ∧
    uhlmannRootFidelity ρ (petzRecoveryCPTP T hσ hTσ (T ρ)) = 1 := by
  intro T ρ σ hρ hσ hTρ hTσ
  have hD : qRelativeEnt (T ρ) (T σ) = qRelativeEnt ρ σ := by
    have hHiso : Qubit.H.valᴴ * Qubit.H.val = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self Qubit.H
    have h1 : T ρ = ρ.conj_isometry Qubit.H.val hHiso := by apply MState.ext_m; rfl
    have h2 : T σ = σ.conj_isometry Qubit.H.val hHiso := by apply MState.ext_m; rfl
    rw [h1, h2]
    exact qRelativeEnt_isometry ρ σ Qubit.H.val hHiso
  have hrec : petzRecoveryCPTP T hσ hTσ (T ρ) = ρ :=
    (petz_exact_recovery_iff T hρ hσ hTρ hTσ).mp hD
  refine ⟨hD, hrec, ?_⟩
  rw [hrec]
  exact uhlmannRootFidelity_self ρ

theorem qubitCoherentPosDef_entries :
    qubitCoherentPosDef.m 0 0 = ((2⁻¹ : ℝ) : ℂ) ∧
    qubitCoherentPosDef.m 1 1 = ((2⁻¹ : ℝ) : ℂ) ∧
    qubitCoherentPosDef.m 0 1 = ((4⁻¹ : ℝ) : ℂ) := by
  have hsqrt2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Complex.ofReal_inv, Complex.ofReal_ofNat]
  have hstar_s2 : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    simp
  have hmat : ∀ i j : Fin 2, qubitCoherentPosDef.m i j =
      (Qubit.H.val * qubitDiagThreeQuarter.m * Qubit.H.valᴴ) i j := fun _ _ => rfl
  have hdiag : ∀ i j : Fin 2, qubitDiagThreeQuarter.m i j =
      if i = j then (if i = 0 then ((3 / 4 : ℝ) : ℂ) else ((1 / 4 : ℝ) : ℂ)) else 0 := fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp [qubitDiagThreeQuarter, MState.m]
  have hsqrt2' : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq]
    push_cast at hsqrt2
    exact hsqrt2
  refine ⟨?_, ?_, ?_⟩
  · rw [hmat 0 0]
    simp only [Qubit.H, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hdiag, hstar_s2]
    push_cast
    norm_num
    linear_combination hsqrt2'
  · rw [hmat 1 1]
    simp only [Qubit.H, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hdiag, star_neg, hstar_s2]
    push_cast
    norm_num
    linear_combination hsqrt2'
  · rw [hmat 0 1]
    simp only [Qubit.H, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hdiag, star_neg, hstar_s2]
    push_cast
    norm_num
    linear_combination (2⁻¹ : ℂ) * hsqrt2'

theorem petz_dephasing_strict_dpi_negative_control :
    let T := qubitCompleteDephasing
    let ρ := qubitCoherentPosDef
    let σ : MState (Fin 2) := MState.uniform
    have hρ : ρ.m.PosDef := qubitCoherentPosDef_posDef
    have hσ : σ.m.PosDef := qubitUniform_posDef
    have hTρ_eq : T ρ = σ := by
      apply MState.ext_m
      ext i j
      have hH_diag : ∀ k : Fin 2, ρ.m k k = ((2⁻¹ : ℝ) : ℂ) := fun k => by
        fin_cases k
        · exact qubitCoherentPosDef_entries.1
        · exact qubitCoherentPosDef_entries.2.1
      have hσ_entry : σ.m i j = if i = j then ((2⁻¹ : ℝ) : ℂ) else 0 := by
        fin_cases i <;> fin_cases j <;>
          simp [σ, MState.uniform, MState.coe_ofClassical, MState.m, HermitianMat.diagonal_mat,
            ProbDistribution.uniform_def]
      rw [hσ_entry]
      change (∑ r : Fin 2, Matrix.single r r (1 : ℂ) * ρ.m * (Matrix.single r r (1 : ℂ))ᴴ) i j = _
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply,
        Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [hH_diag]
    have hTσ_eq : T σ = σ := by
      apply MState.ext_m
      ext i j
      change (∑ r : Fin 2, Matrix.single r r (1 : ℂ) * σ.m * (Matrix.single r r (1 : ℂ))ᴴ) i j =
        σ.m i j
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply,
        Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;>
        simp [σ, MState.uniform, MState.coe_ofClassical, MState.m, HermitianMat.diagonal_mat,
          ProbDistribution.uniform_def]
    have hTρ : (T ρ).m.PosDef := by rwa [hTρ_eq]
    have hTσ : (T σ).m.PosDef := by rwa [hTσ_eq]
    (∀ t : ℝ, rotatedPetzCPTP T hσ hTσ t (T ρ) = σ) ∧
    petzRecoveryCPTP T hσ hTσ (T ρ) ≠ ρ ∧
    qRelativeEnt (T ρ) (T σ) ≠ qRelativeEnt ρ σ := by
  intro T ρ σ hρ hσ hTρ_eq hTσ_eq hTρ hTσ
  have hall : ∀ t : ℝ, rotatedPetzCPTP T hσ hTσ t (T ρ) = σ := fun t => by
    have h1 : T ρ = T σ := hTρ_eq.trans hTσ_eq.symm
    rw [h1]
    exact rotatedPetzCPTP_recover_reference T hσ hTσ t
  have hσ_ne_ρ : σ ≠ ρ := by
    intro heq
    have h01 := congrArg (fun τ : MState (Fin 2) => τ.m 0 1) heq
    have hσ01 : σ.m 0 1 = 0 := by
      simp [σ, MState.uniform, MState.coe_ofClassical, MState.m, HermitianMat.diagonal_mat,
        Matrix.diagonal_apply]
    have hρ01 : ρ.m 0 1 = ((4⁻¹ : ℝ) : ℂ) := qubitCoherentPosDef_entries.2.2
    rw [hσ01, hρ01] at h01
    norm_num at h01
  have hne_rec : petzRecoveryCPTP T hσ hTσ (T ρ) ≠ ρ := by
    change rotatedPetzCPTP T hσ hTσ 0 (T ρ) ≠ ρ
    rw [hall 0]
    exact hσ_ne_ρ
  have hne_D : qRelativeEnt (T ρ) (T σ) ≠ qRelativeEnt ρ σ := fun hD =>
    hne_rec ((petz_exact_recovery_iff T hρ hσ hTρ hTσ).mp hD)
  exact ⟨hall, hne_rec, hne_D⟩

end FawziRennerAndControls

assert_pure_kernel PhysProof.QuantumInfo.PetzRecovery.adjointMap_kadison_schwarz
assert_pure_kernel PhysProof.QuantumInfo.PetzRecovery.rotatedPetzCPTP_recover_reference
assert_pure_kernel PhysProof.QuantumInfo.PetzRecovery.petzRecoveryCPTP_recover_reference
assert_pure_kernel PhysProof.QuantumInfo.PetzRecovery.twirledPetzCPTP_recover_reference
assert_pure_kernel PhysProof.QuantumInfo.PetzRecovery.petz_exact_recovery_iff
assert_pure_kernel PhysProof.QuantumInfo.PetzRecovery.uhlmannRootFidelity_le_one
assert_pure_kernel PhysProof.QuantumInfo.PetzRecovery.rotated_petz_recovery_bound
assert_pure_kernel PhysProof.QuantumInfo.PetzRecovery.rotated_petz_recovery_iSup_bound
assert_pure_kernel PhysProof.QuantumInfo.PetzRecovery.qcmi_eq_relativeEntropy_diff
assert_pure_kernel PhysProof.QuantumInfo.PetzRecovery.ssa_exact_recovery_iff
assert_pure_kernel PhysProof.QuantumInfo.PetzRecovery.fawzi_renner_rotated_petz_bound
assert_pure_kernel PhysProof.QuantumInfo.PetzRecovery.petz_exact_recovery_unitary_witness
assert_pure_kernel PhysProof.QuantumInfo.PetzRecovery.petz_dephasing_strict_dpi_negative_control

end PhysProof.QuantumInfo.PetzRecovery
