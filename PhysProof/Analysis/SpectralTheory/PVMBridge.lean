import PhysProof.Analysis.UnboundedOperator.SpectralMeasure
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Util.AssertNoSorry
import PhysProof.Linter

/-! PVM Bridge — Bridge between Mathlib CFC and projection-valued measures for the unbounded spectral theorem. -/

noncomputable section

namespace PhysProof

open MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable instance : CStarAlgebra (H →L[ℂ] H) := {}

structure BoundedSelfAdjoint (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  toClm : H →L[ℂ] H
  self_adjoint : ∀ x y : H, @inner ℂ H _ (toClm x) y = @inner ℂ H _ x (toClm y)

namespace BoundedSelfAdjoint

variable (T : BoundedSelfAdjoint H)

theorem isSelfAdjoint_toClm : IsSelfAdjoint T.toClm := by
  change star T.toClm = T.toClm
  ext x
  apply @ext_inner_right ℂ H
  intro y
  simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  exact (T.self_adjoint x y).symm

theorem spectrum_real : ∀ z ∈ spectrum ℂ T.toClm, z.im = 0 := by
  intro z hz
  exact T.isSelfAdjoint_toClm.im_eq_zero_of_mem_spectrum hz

theorem spectrum_bounded [Nontrivial H] : ∀ z ∈ spectrum ℂ T.toClm,
    ‖z‖ ≤ ‖T.toClm‖ := by
  intro z hz
  exact spectrum.norm_le_norm_of_mem hz

noncomputable def cfcApply (f : ℝ → ℝ) : BoundedSelfAdjoint H :=
  { toClm := cfc (R := ℝ) f T.toClm
    self_adjoint := by
      intro x y
      have hsa_fT : IsSelfAdjoint (cfc (R := ℝ) f T.toClm) := IsSelfAdjoint.cfc
      have h_star : star (cfc (R := ℝ) f T.toClm) = cfc (R := ℝ) f T.toClm := hsa_fT
      calc @inner ℂ H _ (cfc (R := ℝ) f T.toClm x) y
          = @inner ℂ H _ x (star (cfc (R := ℝ) f T.toClm) y) := by
            rw [ContinuousLinearMap.star_eq_adjoint,
                ContinuousLinearMap.adjoint_inner_right]
        _ = @inner ℂ H _ x (cfc (R := ℝ) f T.toClm y) := by
            rw [h_star] }

@[simp]
theorem cfcApply_toClm (f : ℝ → ℝ) :
    (T.cfcApply f).toClm = cfc (R := ℝ) f T.toClm := rfl

theorem cfcApply_id : (T.cfcApply id).toClm = T.toClm := by
  simp only [cfcApply_toClm]
  exact cfc_id ℝ T.toClm T.isSelfAdjoint_toClm

theorem cfcApply_const (r : ℝ) :
    (T.cfcApply (fun _ => r)).toClm = algebraMap ℝ (H →L[ℂ] H) r := by
  simp only [cfcApply_toClm]
  exact cfc_const r T.toClm T.isSelfAdjoint_toClm

theorem cfcApply_mul (f g : ℝ → ℝ)
    (hf : ContinuousOn f (spectrum ℝ T.toClm))
    (hg : ContinuousOn g (spectrum ℝ T.toClm)) :
    (T.cfcApply (fun x => f x * g x)).toClm =
      (T.cfcApply f).toClm * (T.cfcApply g).toClm := by
  simp only [cfcApply_toClm]
  exact cfc_mul f g T.toClm hf hg

theorem cfcApply_add (f g : ℝ → ℝ)
    (hf : ContinuousOn f (spectrum ℝ T.toClm))
    (hg : ContinuousOn g (spectrum ℝ T.toClm)) :
    (T.cfcApply (fun x => f x + g x)).toClm =
      (T.cfcApply f).toClm + (T.cfcApply g).toClm := by
  simp only [cfcApply_toClm]
  exact cfc_add T.toClm f g hf hg

theorem cfcApply_sub (f g : ℝ → ℝ)
    (hf : ContinuousOn f (spectrum ℝ T.toClm))
    (hg : ContinuousOn g (spectrum ℝ T.toClm)) :
    (T.cfcApply (fun x => f x - g x)).toClm =
      (T.cfcApply f).toClm - (T.cfcApply g).toClm := by
  simp only [cfcApply_toClm]
  exact cfc_sub f g T.toClm hf hg

theorem cfcApply_neg (f : ℝ → ℝ)
    (_hf : ContinuousOn f (spectrum ℝ T.toClm)) :
    (T.cfcApply (fun x => -f x)).toClm = -(T.cfcApply f).toClm := by
  simp only [cfcApply_toClm]
  exact cfc_neg (R := ℝ) (f := f) (a := T.toClm)

theorem cfcApply_pow (f : ℝ → ℝ) (n : ℕ)
    (hf : ContinuousOn f (spectrum ℝ T.toClm)) :
    (T.cfcApply (fun x => f x ^ n)).toClm = (T.cfcApply f).toClm ^ n := by
  simp only [cfcApply_toClm]
  exact cfc_pow f n T.toClm hf T.isSelfAdjoint_toClm

theorem cfcApply_smul (r : ℝ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (spectrum ℝ T.toClm)) :
    (T.cfcApply (fun x => r • f x)).toClm = r • (T.cfcApply f).toClm := by
  simp only [cfcApply_toClm]
  exact cfc_smul r f T.toClm hf

theorem cfcApply_congr {f g : ℝ → ℝ}
    (h : Set.EqOn f g (spectrum ℝ T.toClm)) :
    (T.cfcApply f).toClm = (T.cfcApply g).toClm := by
  simp only [cfcApply_toClm]
  exact cfc_congr h

theorem cfcApply_zero : (T.cfcApply (fun _ => (0 : ℝ))).toClm = 0 := by
  simp only [cfcApply_toClm]
  exact cfc_const_zero ℝ T.toClm

theorem cfcApply_one : (T.cfcApply (fun _ => (1 : ℝ))).toClm = 1 := by
  simp only [cfcApply_toClm]
  exact cfc_one ℝ T.toClm T.isSelfAdjoint_toClm

theorem cfcApply_spectrum [Nontrivial H]
    (f : ℝ → ℝ)
    (hf : ContinuousOn f (spectrum ℝ T.toClm)) :
    spectrum ℝ (T.cfcApply f).toClm = f '' (spectrum ℝ T.toClm) := by
  simp only [cfcApply_toClm]
  exact @cfc_map_spectrum ℝ (H →L[ℂ] H) IsSelfAdjoint _ _ _ _ _ _ _ _ _ _
    f T.toClm T.isSelfAdjoint_toClm hf

end BoundedSelfAdjoint

theorem selfAdjoint_imagUnit_in_resolventSet {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) : Complex.I ∈ T.resolventSet := by
  by_contra h_not_res
  have h_spec : Complex.I ∈ T.spectrum := h_not_res
  have h_real := UnboundedOperator.spectrum_real hsa h_spec
  simp [Complex.I_im] at h_real

noncomputable def resolventAtI (T : UnboundedOperator H)
    (hsa : T.IsSelfAdjoint) : H →L[ℂ] H :=
  T.resolvent Complex.I (selfAdjoint_imagUnit_in_resolventSet hsa)

theorem selfAdjoint_nonreal_in_resolventSet {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) {z : ℂ} (hz : z.im ≠ 0) : z ∈ T.resolventSet := by
  by_contra h_not_res
  have h_spec : z ∈ T.spectrum := h_not_res
  exact hz (UnboundedOperator.spectrum_real hsa h_spec)

noncomputable def resolventAtNegI (T : UnboundedOperator H)
    (hsa : T.IsSelfAdjoint) : H →L[ℂ] H :=
  T.resolvent (-Complex.I) (selfAdjoint_nonreal_in_resolventSet hsa (by simp [Complex.neg_im]))

theorem resolventAtI_norm_le_one {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) : ‖resolventAtI T hsa‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  simp only [one_mul]
  set R := resolventAtI T hsa with hR_def
  set hz := selfAdjoint_imagUnit_in_resolventSet hsa
  have hspec := hz.2.choose_spec y
  obtain ⟨x, hx_shift, hx_eq⟩ := hspec
  rw [hR_def, resolventAtI, UnboundedOperator.resolvent]
  rw [show (hz.2.choose : H →L[ℂ] H) y = (↑x : H) from hx_eq]
  have hest := hsa.isSymmetric.norm_shiftByScalar_le Complex.I x
  rw [Complex.I_im, abs_one, one_mul] at hest
  calc ‖(↑x : H)‖ ≤ ‖T.shiftByScalar Complex.I x‖ := hest
    _ = ‖y‖ := by rw [hx_shift]

noncomputable def gramResolvent (T : UnboundedOperator H)
    (hsa : T.IsSelfAdjoint) : H →L[ℂ] H :=
  (star (resolventAtI T hsa)) * (resolventAtI T hsa)

theorem gramResolvent_isSelfAdjoint {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) :
    IsSelfAdjoint (gramResolvent T hsa) := by
  unfold gramResolvent
  exact IsSelfAdjoint.star_mul_self (resolventAtI T hsa)

noncomputable def gramResolventSA (T : UnboundedOperator H)
    (hsa : T.IsSelfAdjoint) : BoundedSelfAdjoint H where
  toClm := gramResolvent T hsa
  self_adjoint := by
    intro x y
    have hsa_gram := gramResolvent_isSelfAdjoint hsa
    have h_star : star (gramResolvent T hsa) = gramResolvent T hsa := hsa_gram
    calc @inner ℂ H _ (gramResolvent T hsa x) y
        = @inner ℂ H _ x (star (gramResolvent T hsa) y) := by
          rw [ContinuousLinearMap.star_eq_adjoint,
              ContinuousLinearMap.adjoint_inner_right]
      _ = @inner ℂ H _ x (gramResolvent T hsa y) := by rw [h_star]

theorem gramResolvent_norm_le_one {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) : ‖gramResolvent T hsa‖ ≤ 1 := by
  unfold gramResolvent
  calc ‖star (resolventAtI T hsa) * resolventAtI T hsa‖
      = ‖resolventAtI T hsa‖ * ‖resolventAtI T hsa‖ :=
        CStarRing.norm_star_mul_self
    _ ≤ 1 * 1 := by
        apply mul_le_mul (resolventAtI_norm_le_one hsa) (resolventAtI_norm_le_one hsa)
          (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem gramResolvent_inner_nonneg {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) (x : H) :
    0 ≤ RCLike.re (@inner ℂ H _ x (gramResolvent T hsa x)) := by
  unfold gramResolvent
  simp only [ContinuousLinearMap.mul_apply]
  rw [ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  rw [inner_self_eq_norm_mul_norm]
  positivity

noncomputable instance instPartialOrderCLM :
    PartialOrder (H →L[ℂ] H) := CStarAlgebra.spectralOrder (H →L[ℂ] H)

noncomputable instance instStarOrderedRingCLM :
    StarOrderedRing (H →L[ℂ] H) := CStarAlgebra.spectralOrderedRing (H →L[ℂ] H)

theorem gramResolvent_nonneg {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) : 0 ≤ gramResolvent T hsa :=
  star_mul_self_nonneg (resolventAtI T hsa)

theorem resolventAtI_maps_to_domain {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) (y : H) :
    resolventAtI T hsa y ∈ (T.domain : Set H) := by
  set hz := selfAdjoint_imagUnit_in_resolventSet hsa
  obtain ⟨x, _, hx_eq⟩ := hz.2.choose_spec y
  rw [resolventAtI, UnboundedOperator.resolvent, hx_eq]
  exact x.2

theorem T_resolventAtI_eq {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) (y : H) :
    T.toFun ⟨resolventAtI T hsa y, resolventAtI_maps_to_domain hsa y⟩ =
      y + Complex.I • resolventAtI T hsa y := by
  set hz := selfAdjoint_imagUnit_in_resolventSet hsa
  obtain ⟨x, hx_shift, hx_eq⟩ := hz.2.choose_spec y
  have hT_eq : T.toFun x = y + Complex.I • (↑x : H) := by
    have := hx_shift
    simp only [UnboundedOperator.shiftByScalar, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [sub_eq_iff_eq_add] at this
    exact this
  have hcoe_eq : (⟨resolventAtI T hsa y, resolventAtI_maps_to_domain hsa y⟩ : T.domain) = x := by
    apply Subtype.ext
    change resolventAtI T hsa y = ↑x
    exact hx_eq
  rw [hcoe_eq, hT_eq]
  congr 1
  change Complex.I • (↑x : H) = Complex.I • resolventAtI T hsa y
  congr 1
  exact hx_eq.symm

noncomputable def gramSqrt (T : UnboundedOperator H)
    (hsa : T.IsSelfAdjoint) : H →L[ℂ] H :=
  CFC.sqrt (gramResolvent T hsa)

theorem gramSqrt_nonneg {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) : 0 ≤ gramSqrt T hsa :=
  CFC.sqrt_nonneg (gramResolvent T hsa)

theorem gramSqrt_isSelfAdjoint {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) : IsSelfAdjoint (gramSqrt T hsa) :=
  (gramSqrt_nonneg hsa).isSelfAdjoint

theorem gramSqrt_mul_self {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) :
    gramSqrt T hsa * gramSqrt T hsa = gramResolvent T hsa :=
  CFC.sqrt_mul_sqrt_self (gramResolvent T hsa) (gramResolvent_nonneg hsa)

theorem resolventAtNegI_maps_to_domain {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) (y : H) :
    resolventAtNegI T hsa y ∈ (T.domain : Set H) := by
  set hz := selfAdjoint_nonreal_in_resolventSet hsa (z := -Complex.I) (by simp [Complex.neg_im])
  obtain ⟨x, _, hx_eq⟩ := hz.2.choose_spec y
  rw [resolventAtNegI, UnboundedOperator.resolvent, hx_eq]
  exact x.2

theorem star_resolventAtI_eq_resolventAtNegI {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) :
    star (resolventAtI T hsa) = resolventAtNegI T hsa := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  ext x
  apply @ext_inner_left ℂ H
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  set u := (⟨resolventAtI T hsa y, resolventAtI_maps_to_domain hsa y⟩ : T.domain)
  set v := (⟨resolventAtNegI T hsa x, resolventAtNegI_maps_to_domain hsa x⟩ : T.domain)
  have hTu := T_resolventAtI_eq hsa y
  have hTv : T.toFun v = x - Complex.I • (↑v : H) := by
    set hz_neg := selfAdjoint_nonreal_in_resolventSet hsa
      (z := -Complex.I) (by simp [Complex.neg_im])
    obtain ⟨x', hx'_shift, hx'_eq⟩ := hz_neg.2.choose_spec x
    have hcoe_eq : v = x' := by
      apply Subtype.ext
      exact hx'_eq
    rw [hcoe_eq]
    simp only [UnboundedOperator.shiftByScalar, LinearMap.coe_mk, AddHom.coe_mk] at hx'_shift
    rw [neg_smul, sub_neg_eq_add] at hx'_shift
    rw [eq_sub_iff_add_eq]
    exact hx'_shift
  have hx_eq : x = T.toFun v + Complex.I • (↑v : H) := by
    rw [hTv]; abel
  conv_lhs => rw [hx_eq]
  rw [@inner_add_right ℂ H, @inner_smul_right ℂ H]
  rw [← hsa.isSymmetric u v, hTu]
  rw [@inner_add_left ℂ H, @inner_smul_left ℂ H]
  simp [Complex.conj_I]
  ring

theorem gramResolvent_maps_to_domain {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) (y : H) :
    gramResolvent T hsa y ∈ (T.domain : Set H) := by
  unfold gramResolvent
  simp only [ContinuousLinearMap.mul_apply]
  rw [star_resolventAtI_eq_resolventAtNegI hsa]
  exact resolventAtNegI_maps_to_domain hsa (resolventAtI T hsa y)

theorem T_gramResolvent_eq {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) (y : H) :
    T.toFun ⟨gramResolvent T hsa y, gramResolvent_maps_to_domain hsa y⟩ =
      resolventAtI T hsa y - Complex.I • gramResolvent T hsa y := by

  have hSy_eq : gramResolvent T hsa y = resolventAtNegI T hsa (resolventAtI T hsa y) := by
    unfold gramResolvent
    simp only [ContinuousLinearMap.mul_apply]
    rw [star_resolventAtI_eq_resolventAtNegI hsa]

  have hdom_eq : (⟨gramResolvent T hsa y, gramResolvent_maps_to_domain hsa y⟩ : T.domain) =
      ⟨resolventAtNegI T hsa (resolventAtI T hsa y),
       resolventAtNegI_maps_to_domain hsa (resolventAtI T hsa y)⟩ := by
    apply Subtype.ext
    exact hSy_eq

  rw [hdom_eq]

  set w := resolventAtI T hsa y
  set hz_neg := selfAdjoint_nonreal_in_resolventSet hsa
    (z := -Complex.I) (by simp [Complex.neg_im])
  obtain ⟨x', hx'_shift, hx'_eq⟩ := hz_neg.2.choose_spec w
  have hcoe_eq :
    (⟨resolventAtNegI T hsa w,
      resolventAtNegI_maps_to_domain hsa w⟩ : T.domain) = x' := by
    apply Subtype.ext
    exact hx'_eq

  rw [hcoe_eq]
  simp only [UnboundedOperator.shiftByScalar, LinearMap.coe_mk, AddHom.coe_mk] at hx'_shift
  rw [neg_smul, sub_neg_eq_add] at hx'_shift
  have hTx' : T.toFun x' = w - Complex.I • (↑x' : H) := by
    rw [eq_sub_iff_add_eq]; exact hx'_shift
  rw [hTx', hSy_eq]
  congr 1
  congr 1
  exact hx'_eq.symm

theorem gramResolvent_pow_maps_to_domain {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) (n : ℕ) (hn : 0 < n) (y : H) :
    ((gramResolvent T hsa) ^ n) y ∈ (T.domain : Set H) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [pow_succ']
    simp only [ContinuousLinearMap.mul_apply]
    exact gramResolvent_maps_to_domain hsa _

noncomputable def T_comp_gramResolvent_clm (T : UnboundedOperator H)
    (hsa : T.IsSelfAdjoint) : H →L[ℂ] H :=
  resolventAtI T hsa - Complex.I • gramResolvent T hsa

theorem T_comp_gramResolvent_eq {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) (y : H) :
    T.toFun ⟨gramResolvent T hsa y, gramResolvent_maps_to_domain hsa y⟩ =
      T_comp_gramResolvent_clm T hsa y := by
  rw [T_comp_gramResolvent_clm, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]
  exact T_gramResolvent_eq hsa y

theorem T_gramResolvent_pow_eq {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) (n : ℕ) (hn : 0 < n) (y : H) :
    T.toFun ⟨((gramResolvent T hsa) ^ n) y,
      gramResolvent_pow_maps_to_domain hsa n hn y⟩ =
    T_comp_gramResolvent_clm T hsa (((gramResolvent T hsa) ^ (n - 1)) y) := by
  induction n with
  | zero => omega
  | succ m _ =>
    simp only [Nat.succ_sub_one, pow_succ']
    simp only [ContinuousLinearMap.mul_apply]
    exact T_comp_gramResolvent_eq hsa _

theorem energy_identity {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) (x : T.domain) :
    ‖T.toFun x‖ * ‖T.toFun x‖ + ‖(↑x : H)‖ * ‖(↑x : H)‖ =
      ‖T.shiftByScalar Complex.I x‖ * ‖T.shiftByScalar Complex.I x‖ := by
  simp only [UnboundedOperator.shiftByScalar, LinearMap.coe_mk, AddHom.coe_mk]
  rw [@norm_sub_mul_self ℂ H]
  have hnorm_Ix : ‖Complex.I • (↑x : H)‖ = ‖(↑x : H)‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
  rw [hnorm_Ix]
  suffices h : RCLike.re (@inner ℂ H _ (T.toFun x) (Complex.I • (↑x : H))) = 0 by linarith
  rw [@inner_smul_right ℂ H]
  have hsym := hsa.isSymmetric x x
  have hconj : @inner ℂ H _ (T.toFun x) (↑x) =
      starRingEnd ℂ (@inner ℂ H _ (↑x) (T.toFun x)) := (inner_conj_symm _ _).symm
  rw [hsym] at hconj
  have hreal_xTx : (@inner ℂ H _ (↑x) (T.toFun x)).im = 0 := by
    have h := hconj
    rw [starRingEnd_apply] at h
    have him : (@inner ℂ H _ (↑x) (T.toFun x)).im =
      (star (@inner ℂ H _ (↑x) (T.toFun x))).im := congr_arg Complex.im h
    rw [Complex.star_def, Complex.conj_im] at him
    linarith
  have hreal : (@inner ℂ H _ (T.toFun x) (↑x)).im = 0 := by
    rw [hsym]; exact hreal_xTx
  change RCLike.re ((RCLike.I : ℂ) * @inner ℂ H _ (T.toFun x) (↑x)) = 0
  rw [RCLike.I_mul_re]
  rw [neg_eq_zero]
  exact_mod_cast hreal

theorem gramResolvent_comm_resolventAtI {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) :
    gramResolvent T hsa * resolventAtI T hsa =
      resolventAtI T hsa * gramResolvent T hsa := by
  have hcomm : resolventAtNegI T hsa * resolventAtI T hsa =
      resolventAtI T hsa * resolventAtNegI T hsa := by
    ext y
    simp only [ContinuousLinearMap.mul_apply]
    unfold resolventAtI resolventAtNegI
    set hz_i := selfAdjoint_imagUnit_in_resolventSet hsa
    set hz_ni := selfAdjoint_nonreal_in_resolventSet hsa
      (z := -Complex.I) (by simp [Complex.neg_im])
    have hri_y : T.resolvent (-Complex.I) hz_ni y -
        T.resolvent Complex.I hz_i y =
        (-Complex.I - Complex.I) •
        T.resolvent (-Complex.I) hz_ni
          (T.resolvent Complex.I hz_i y) := by
      have := congr_fun (congr_arg DFunLike.coe
        (UnboundedOperator.resolvent_identity hz_ni hz_i)) y
      simpa [ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply] using this
    have hri'_y : T.resolvent Complex.I hz_i y -
        T.resolvent (-Complex.I) hz_ni y =
        (Complex.I - (-Complex.I)) •
        T.resolvent Complex.I hz_i
          (T.resolvent (-Complex.I) hz_ni y) := by
      have := congr_fun (congr_arg DFunLike.coe
        (UnboundedOperator.resolvent_identity hz_i hz_ni)) y
      simpa [ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply] using this
    have h2i_ne : (Complex.I - (-Complex.I) : ℂ) ≠ 0 := by
      simp [Complex.ext_iff, Complex.I_re, Complex.I_im]
    rw [show (-Complex.I - Complex.I : ℂ) =
      -(Complex.I - (-Complex.I)) from by ring] at hri_y
    rw [show T.resolvent (-Complex.I) hz_ni y -
      T.resolvent Complex.I hz_i y =
      -(T.resolvent Complex.I hz_i y -
        T.resolvent (-Complex.I) hz_ni y) from by
      simp [neg_sub]] at hri_y
    rw [hri'_y, neg_smul] at hri_y
    exact (smul_right_injective H h2i_ne
      (neg_inj.mp hri_y)).symm
  unfold gramResolvent
  rw [star_resolventAtI_eq_resolventAtNegI hsa]
  set R := resolventAtI T hsa
  set Rn := resolventAtNegI T hsa
  change Rn * R * R = R * (Rn * R)
  calc Rn * R * R = (Rn * R) * R := by rfl
    _ = (R * Rn) * R := by rw [hcomm]
    _ = R * (Rn * R) := by rw [mul_assoc]

theorem gramSqrt_comm_resolventAtI {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) :
    gramSqrt T hsa * resolventAtI T hsa =
      resolventAtI T hsa * gramSqrt T hsa := by
  have hcomm : Commute (gramResolvent T hsa) (resolventAtI T hsa) := by
    exact gramResolvent_comm_resolventAtI hsa
  unfold gramSqrt
  exact hcomm.cfcₙ_nnreal NNReal.sqrt

theorem gramSqrt_comm_gramResolvent {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) :
    gramSqrt T hsa * gramResolvent T hsa =
      gramResolvent T hsa * gramSqrt T hsa := by
  unfold gramSqrt
  exact Commute.cfcₙ_nnreal (Commute.refl (gramResolvent T hsa))
    NNReal.sqrt

theorem gramSqrt_gramResolvent_maps_to_domain {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) (y : H) :
    gramSqrt T hsa (gramResolvent T hsa y) ∈
      (T.domain : Set H) := by
  have hcomm := gramSqrt_comm_gramResolvent hsa
  have h_eq : gramSqrt T hsa (gramResolvent T hsa y) =
      gramResolvent T hsa (gramSqrt T hsa y) := by
    have := congr_fun (congr_arg DFunLike.coe hcomm) y
    simpa [ContinuousLinearMap.mul_apply] using this
  rw [h_eq]
  exact gramResolvent_maps_to_domain hsa (gramSqrt T hsa y)

theorem T_resolventAtNegI_eq {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) (y : H) :
    T.toFun ⟨resolventAtNegI T hsa y, resolventAtNegI_maps_to_domain hsa y⟩ =
      y - Complex.I • resolventAtNegI T hsa y := by
  set hz_neg := selfAdjoint_nonreal_in_resolventSet hsa
    (z := -Complex.I) (by simp [Complex.neg_im])
  obtain ⟨x', hx'_shift, hx'_eq⟩ := hz_neg.2.choose_spec y
  have hcoe_eq :
    (⟨resolventAtNegI T hsa y,
      resolventAtNegI_maps_to_domain hsa y⟩ : T.domain) = x' := by
    apply Subtype.ext
    exact hx'_eq
  rw [hcoe_eq]
  simp only [UnboundedOperator.shiftByScalar, LinearMap.coe_mk, AddHom.coe_mk] at hx'_shift
  rw [neg_smul, sub_neg_eq_add] at hx'_shift
  have hTx' : T.toFun x' = y - Complex.I • (↑x' : H) := by
    rw [eq_sub_iff_add_eq]; exact hx'_shift
  rw [hTx']
  congr 1; congr 1
  exact hx'_eq.symm

theorem resolventAtNegI_left_inverse {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) (x : T.domain) :
    resolventAtNegI T hsa (T.shiftByScalar (-Complex.I) x) = (↑x : H) := by
  set hz_neg := selfAdjoint_nonreal_in_resolventSet hsa
    (z := -Complex.I) (by simp [Complex.neg_im])
  set y := T.shiftByScalar (-Complex.I) x with hy_def
  obtain ⟨x', hx'_shift, hx'_eq⟩ := hz_neg.2.choose_spec y
  have hinj := hz_neg.1.1
  have hx_eq : x' = x := by
    apply hinj
    rw [hx'_shift]
  rw [resolventAtNegI, UnboundedOperator.resolvent, hx'_eq, hx_eq]

theorem resolventAtI_left_inverse {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) (x : T.domain) :
    resolventAtI T hsa (T.shiftByScalar Complex.I x) = (↑x : H) := by
  set hz := selfAdjoint_imagUnit_in_resolventSet hsa
  set y := T.shiftByScalar Complex.I x with hy_def
  obtain ⟨x', hx'_shift, hx'_eq⟩ := hz.2.choose_spec y
  have hinj := hz.1.1
  have hx_eq : x' = x := by
    apply hinj
    rw [hx'_shift]
  rw [resolventAtI, UnboundedOperator.resolvent, hx'_eq, hx_eq]

theorem gramSqrt_maps_domain_to_domain {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) (x : T.domain) :
    gramSqrt T hsa (↑x : H) ∈ (T.domain : Set H) := by
  set w := T.shiftByScalar Complex.I x
  have hx_eq : (↑x : H) = resolventAtI T hsa w := by
    exact (resolventAtI_left_inverse hsa x).symm
  rw [hx_eq]
  have hcomm_apply :
      gramSqrt T hsa (resolventAtI T hsa w) =
        resolventAtI T hsa (gramSqrt T hsa w) := by
    have h := gramSqrt_comm_resolventAtI hsa
    have := congr_fun (congr_arg DFunLike.coe h) w
    simpa [ContinuousLinearMap.mul_apply] using this
  rw [hcomm_apply]
  exact resolventAtI_maps_to_domain hsa (gramSqrt T hsa w)

theorem gramSqrt_comm_T_domain {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) (x : T.domain) :
    T.toFun ⟨gramSqrt T hsa (↑x : H),
      gramSqrt_maps_domain_to_domain hsa x⟩ =
      gramSqrt T hsa (T.toFun x) := by
  have hcomm_apply : ∀ z : H,
      gramSqrt T hsa (resolventAtI T hsa z) =
        resolventAtI T hsa (gramSqrt T hsa z) := by
    intro z
    have h := gramSqrt_comm_resolventAtI hsa
    have := congr_fun (congr_arg DFunLike.coe h) z
    simpa [ContinuousLinearMap.mul_apply] using this
  have hRi_inv := resolventAtI_left_inverse hsa x
  set w := T.shiftByScalar Complex.I x with hw_def
  have h_sqrtx_eq : gramSqrt T hsa (↑x : H) =
      resolventAtI T hsa (gramSqrt T hsa w) := by
    rw [← hcomm_apply w, hRi_inv]
  have h_T_eq := T_resolventAtI_eq hsa (gramSqrt T hsa w)
  have hdom_eq :
    (⟨gramSqrt T hsa (↑x : H),
      gramSqrt_maps_domain_to_domain hsa x⟩ : T.domain) =
    ⟨resolventAtI T hsa (gramSqrt T hsa w),
      resolventAtI_maps_to_domain hsa (gramSqrt T hsa w)⟩ := by
    apply Subtype.ext; exact h_sqrtx_eq
  rw [hdom_eq, h_T_eq]
  have h_Ri_sqrtw : resolventAtI T hsa (gramSqrt T hsa w) =
      gramSqrt T hsa (↑x : H) := h_sqrtx_eq.symm
  rw [h_Ri_sqrtw]
  have h_w_expand : w = T.toFun x - Complex.I • (↑x : H) := by
    simp only [hw_def, UnboundedOperator.shiftByScalar,
      LinearMap.coe_mk, AddHom.coe_mk]
  rw [h_w_expand, map_sub, map_smul]
  abel

theorem shift_gramSqrt_domain {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) (x : T.domain) :
    T.shiftByScalar Complex.I
      ⟨gramSqrt T hsa (↑x : H),
        gramSqrt_maps_domain_to_domain hsa x⟩ =
    gramSqrt T hsa (T.shiftByScalar Complex.I x) := by
  simp only [UnboundedOperator.shiftByScalar, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [map_sub, map_smul, ← gramSqrt_comm_T_domain hsa x]

theorem gramResolvent_shift_eq {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) (x : T.domain) :
    gramResolvent T hsa (T.shiftByScalar Complex.I x) =
      resolventAtNegI T hsa (↑x : H) := by
  unfold gramResolvent
  simp only [ContinuousLinearMap.mul_apply]
  rw [star_resolventAtI_eq_resolventAtNegI hsa]
  congr 1
  exact resolventAtI_left_inverse hsa x

theorem inner_shift_resolventAtNegI {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) (x : T.domain) :
    @inner ℂ H _ (T.shiftByScalar Complex.I x)
      (resolventAtNegI T hsa (↑x : H)) =
      ((‖(↑x : H)‖ : ℝ) * (‖(↑x : H)‖ : ℝ) : ℝ) := by
  simp only [UnboundedOperator.shiftByScalar, LinearMap.coe_mk,
    AddHom.coe_mk]
  set v : T.domain := ⟨resolventAtNegI T hsa (↑x : H),
    resolventAtNegI_maps_to_domain hsa (↑x : H)⟩
  have hTv := T_resolventAtNegI_eq hsa (↑x : H)
  rw [@inner_sub_left ℂ H, @inner_smul_left ℂ H]
  rw [hsa.isSymmetric x v]
  rw [hTv]
  rw [@inner_sub_right ℂ H, @inner_smul_right ℂ H]
  simp [Complex.conj_I, sq]

theorem inner_gramSqrt_self {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) (w : H) :
    @inner ℂ H _ (gramSqrt T hsa w) (gramSqrt T hsa w) =
      @inner ℂ H _ w (gramResolvent T hsa w) := by
  have hsa_sqrt := gramSqrt_isSelfAdjoint hsa
  conv_lhs =>
    rw [show @inner ℂ H _ (gramSqrt T hsa w)
        (gramSqrt T hsa w) =
      @inner ℂ H _ ((star (gramSqrt T hsa)) w)
        (gramSqrt T hsa w) from by
      rw [hsa_sqrt.star_eq]]
  rw [ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]
  congr 1
  have := congr_fun (congr_arg DFunLike.coe
    (gramSqrt_mul_self hsa)) w
  simpa [ContinuousLinearMap.mul_apply] using this

theorem norm_sq_energy_on_domain {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) (v : T.domain) :
    ‖T.toFun ⟨gramSqrt T hsa (↑v : H),
      gramSqrt_maps_domain_to_domain hsa v⟩‖ *
    ‖T.toFun ⟨gramSqrt T hsa (↑v : H),
      gramSqrt_maps_domain_to_domain hsa v⟩‖ +
    ‖gramSqrt T hsa (↑v : H)‖ *
      ‖gramSqrt T hsa (↑v : H)‖ =
    ‖(↑v : H)‖ * ‖(↑v : H)‖ := by
  set sqrtSv : T.domain := ⟨gramSqrt T hsa (↑v : H),
    gramSqrt_maps_domain_to_domain hsa v⟩
  have h_energy := energy_identity hsa sqrtSv
  rw [h_energy]
  have h_shift := shift_gramSqrt_domain hsa v
  rw [h_shift]
  set w := T.shiftByScalar Complex.I v
  rw [show ‖gramSqrt T hsa w‖ * ‖gramSqrt T hsa w‖ =
    RCLike.re (@inner ℂ H _ (gramSqrt T hsa w)
      (gramSqrt T hsa w)) from
    (inner_self_eq_norm_mul_norm (𝕜 := ℂ) _).symm]
  rw [inner_gramSqrt_self hsa w]
  rw [gramResolvent_shift_eq hsa v]
  rw [inner_shift_resolventAtNegI hsa v]
  simp

theorem norm_T_gramSqrt_le_on_domain {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) (v : T.domain) :
    ‖T.toFun ⟨gramSqrt T hsa (↑v : H),
      gramSqrt_maps_domain_to_domain hsa v⟩‖ ≤
      ‖(↑v : H)‖ := by
  have h_id := norm_sq_energy_on_domain hsa v
  apply nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
  linarith [mul_self_nonneg (‖gramSqrt T hsa (↑v : H)‖)]

theorem gramSqrt_maps_to_domain {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) (y : H) :
    gramSqrt T hsa y ∈ (T.domain : Set H) := by
  have hy_mem : y ∈ closure (T.domain : Set H) := by
    rw [T.domain_dense.closure_eq]; exact Set.mem_univ y
  rw [mem_closure_iff_seq_limit] at hy_mem
  obtain ⟨v, hv_mem, hv_lim⟩ := hy_mem
  set v_dom : ℕ → T.domain := fun n => ⟨v n, hv_mem n⟩
  have h_sqrt_lim : Filter.Tendsto (fun n => gramSqrt T hsa (v n))
      Filter.atTop (nhds (gramSqrt T hsa y)) :=
    (gramSqrt T hsa).continuous.continuousAt.tendsto.comp hv_lim
  have h_sqrt_dom : ∀ n, gramSqrt T hsa (v n) ∈ (T.domain : Set H) :=
    fun n => gramSqrt_maps_domain_to_domain hsa (v_dom n)
  have h_T_cauchy : CauchySeq (fun n => T.toFun
      ⟨gramSqrt T hsa (v n), h_sqrt_dom n⟩) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hv_cauchy := hv_lim.cauchySeq
    rw [Metric.cauchySeq_iff] at hv_cauchy
    obtain ⟨N, hN⟩ := hv_cauchy ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have h_lin : T.toFun ⟨gramSqrt T hsa (v m), h_sqrt_dom m⟩ -
        T.toFun ⟨gramSqrt T hsa (v n), h_sqrt_dom n⟩ =
        T.toFun ⟨gramSqrt T hsa (v m - v n),
          gramSqrt_maps_domain_to_domain hsa
            (⟨v m, hv_mem m⟩ - ⟨v n, hv_mem n⟩)⟩ := by
      have h_sqrt_sub : gramSqrt T hsa (v m - v n) =
          gramSqrt T hsa (v m) - gramSqrt T hsa (v n) :=
        map_sub (gramSqrt T hsa) (v m) (v n)
      have h_dom_sub :
        (⟨gramSqrt T hsa (v m - v n),
          gramSqrt_maps_domain_to_domain hsa
            (⟨v m, hv_mem m⟩ - ⟨v n, hv_mem n⟩)⟩ : T.domain) =
        ⟨gramSqrt T hsa (v m), h_sqrt_dom m⟩ -
          ⟨gramSqrt T hsa (v n), h_sqrt_dom n⟩ := by
        apply Subtype.ext
        simp [h_sqrt_sub]
      rw [h_dom_sub, map_sub]
    have h_bound := norm_T_gramSqrt_le_on_domain hsa
      (⟨v m, hv_mem m⟩ - ⟨v n, hv_mem n⟩)
    simp only [Submodule.coe_sub] at h_bound
    calc dist (T.toFun ⟨gramSqrt T hsa (v m), h_sqrt_dom m⟩)
            (T.toFun ⟨gramSqrt T hsa (v n), h_sqrt_dom n⟩)
        = ‖T.toFun ⟨gramSqrt T hsa (v m), h_sqrt_dom m⟩ -
            T.toFun ⟨gramSqrt T hsa (v n), h_sqrt_dom n⟩‖ := by
          rw [dist_eq_norm]
      _ = ‖T.toFun ⟨gramSqrt T hsa (v m - v n),
            gramSqrt_maps_domain_to_domain hsa
              (⟨v m, hv_mem m⟩ - ⟨v n, hv_mem n⟩)⟩‖ := by
          rw [h_lin]
      _ ≤ ‖v m - v n‖ := h_bound
      _ = dist (v m) (v n) := by rw [dist_eq_norm]
      _ < ε := hN m hm n hn
  obtain ⟨z, hz_lim⟩ := cauchySeq_tendsto_of_complete h_T_cauchy
  have hT_closed := hsa.isClosed
  have hgraph_closed : _root_.IsClosed (T.graph : Set (H × H)) := hT_closed
  have h_pair_lim : Filter.Tendsto
      (fun n => (gramSqrt T hsa (v n),
        T.toFun ⟨gramSqrt T hsa (v n), h_sqrt_dom n⟩))
      Filter.atTop (nhds (gramSqrt T hsa y, z)) := by
    rw [nhds_prod_eq, Filter.tendsto_prod_iff']
    exact ⟨h_sqrt_lim, hz_lim⟩
  have h_in_graph : ∀ n, (gramSqrt T hsa (v n),
      T.toFun ⟨gramSqrt T hsa (v n), h_sqrt_dom n⟩) ∈
      (T.graph : Set (H × H)) :=
    fun n => ⟨⟨gramSqrt T hsa (v n), h_sqrt_dom n⟩, rfl⟩
  have h_limit_in_graph : (gramSqrt T hsa y, z) ∈ (T.graph : Set (H × H)) :=
    hgraph_closed.mem_of_tendsto h_pair_lim (Filter.Eventually.of_forall h_in_graph)
  obtain ⟨w, hw⟩ := h_limit_in_graph
  have h_val : (↑w : H) = gramSqrt T hsa y := (Prod.ext_iff.mp hw).1
  rw [← h_val]
  exact w.property

noncomputable def boundedTransformClm (T : UnboundedOperator H)
    (hsa : T.IsSelfAdjoint) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun y => T.toFun ⟨gramSqrt T hsa y, gramSqrt_maps_to_domain hsa y⟩
      map_add' := by
        intro y₁ y₂
        have h1 : gramSqrt T hsa (y₁ + y₂) = gramSqrt T hsa y₁ + gramSqrt T hsa y₂ :=
          map_add (gramSqrt T hsa) y₁ y₂
        have h2 : (⟨gramSqrt T hsa (y₁ + y₂), gramSqrt_maps_to_domain hsa (y₁ + y₂)⟩ : T.domain) =
                  ⟨gramSqrt T hsa y₁, gramSqrt_maps_to_domain hsa y₁⟩ +
                  ⟨gramSqrt T hsa y₂, gramSqrt_maps_to_domain hsa y₂⟩ := by
          apply Subtype.ext
          simp [h1]
        rw [h2, map_add]
      map_smul' := by
        intro c y
        have h1 : gramSqrt T hsa (c • y) = c • gramSqrt T hsa y :=
          map_smul (gramSqrt T hsa) c y
        have h2 : (⟨gramSqrt T hsa (c • y), gramSqrt_maps_to_domain hsa (c • y)⟩ : T.domain) =
                  c • ⟨gramSqrt T hsa y, gramSqrt_maps_to_domain hsa y⟩ := by
          apply Subtype.ext
          simp [h1]
        rw [h2, map_smul]; rfl } 1 (by
    intro y
    simp only [one_mul, LinearMap.coe_mk, AddHom.coe_mk]
    have hy_mem : y ∈ closure (T.domain : Set H) := by
      rw [T.domain_dense.closure_eq]; exact Set.mem_univ y
    rw [mem_closure_iff_seq_limit] at hy_mem
    obtain ⟨u, hu_mem, hu_lim⟩ := hy_mem
    have h_eq_dom : ∀ n,
        (⟨gramSqrt T hsa (u n),
          gramSqrt_maps_to_domain hsa (u n)⟩ : T.domain) =
        ⟨gramSqrt T hsa (u n),
          gramSqrt_maps_domain_to_domain hsa ⟨u n, hu_mem n⟩⟩ := by
      intro n; apply Subtype.ext; rfl
    have h_bound_n : ∀ n,
        ‖T.toFun ⟨gramSqrt T hsa (u n),
          gramSqrt_maps_to_domain hsa (u n)⟩‖ ≤ ‖u n‖ := by
      intro n
      rw [show T.toFun ⟨gramSqrt T hsa (u n),
          gramSqrt_maps_to_domain hsa (u n)⟩ =
        T.toFun ⟨gramSqrt T hsa (u n),
          gramSqrt_maps_domain_to_domain hsa ⟨u n, hu_mem n⟩⟩ from
        congr_arg T.toFun (h_eq_dom n)]
      exact norm_T_gramSqrt_le_on_domain hsa ⟨u n, hu_mem n⟩
    have h_sqrt_lim : Filter.Tendsto (fun n => gramSqrt T hsa (u n))
        Filter.atTop (nhds (gramSqrt T hsa y)) :=
      (gramSqrt T hsa).continuous.continuousAt.tendsto.comp hu_lim
    have h_T_cauchy : CauchySeq (fun n => T.toFun
        ⟨gramSqrt T hsa (u n), gramSqrt_maps_to_domain hsa (u n)⟩) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hv_cauchy := hu_lim.cauchySeq
      rw [Metric.cauchySeq_iff] at hv_cauchy
      obtain ⟨N, hN⟩ := hv_cauchy ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      have h_lin : T.toFun ⟨gramSqrt T hsa (u m),
            gramSqrt_maps_to_domain hsa (u m)⟩ -
          T.toFun ⟨gramSqrt T hsa (u n),
            gramSqrt_maps_to_domain hsa (u n)⟩ =
          T.toFun ⟨gramSqrt T hsa (u m - u n),
            gramSqrt_maps_to_domain hsa (u m - u n)⟩ := by
        have h_sub : gramSqrt T hsa (u m - u n) =
            gramSqrt T hsa (u m) - gramSqrt T hsa (u n) :=
          map_sub (gramSqrt T hsa) (u m) (u n)
        have h_dom :
          (⟨gramSqrt T hsa (u m - u n),
            gramSqrt_maps_to_domain hsa (u m - u n)⟩ : T.domain) =
          ⟨gramSqrt T hsa (u m), gramSqrt_maps_to_domain hsa (u m)⟩ -
            ⟨gramSqrt T hsa (u n),
              gramSqrt_maps_to_domain hsa (u n)⟩ := by
          apply Subtype.ext; simp [h_sub]
        rw [h_dom, map_sub]
      have h_sub_mem : u m - u n ∈ (T.domain : Set H) :=
        T.domain.sub_mem (hu_mem m) (hu_mem n)
      have h_bound : ‖T.toFun ⟨gramSqrt T hsa (u m - u n),
            gramSqrt_maps_to_domain hsa (u m - u n)⟩‖ ≤
          ‖u m - u n‖ := by
        rw [show T.toFun ⟨gramSqrt T hsa (u m - u n),
              gramSqrt_maps_to_domain hsa (u m - u n)⟩ =
            T.toFun ⟨gramSqrt T hsa (u m - u n),
              gramSqrt_maps_domain_to_domain hsa
                ⟨u m - u n, h_sub_mem⟩⟩ from
          congr_arg T.toFun (Subtype.ext rfl)]
        exact norm_T_gramSqrt_le_on_domain hsa ⟨u m - u n, h_sub_mem⟩
      calc dist (T.toFun ⟨gramSqrt T hsa (u m),
              gramSqrt_maps_to_domain hsa (u m)⟩)
              (T.toFun ⟨gramSqrt T hsa (u n),
                gramSqrt_maps_to_domain hsa (u n)⟩)
          = ‖T.toFun ⟨gramSqrt T hsa (u m),
                gramSqrt_maps_to_domain hsa (u m)⟩ -
              T.toFun ⟨gramSqrt T hsa (u n),
                gramSqrt_maps_to_domain hsa (u n)⟩‖ := by
            rw [dist_eq_norm]
        _ = ‖T.toFun ⟨gramSqrt T hsa (u m - u n),
              gramSqrt_maps_to_domain hsa (u m - u n)⟩‖ := by
            rw [h_lin]
        _ ≤ ‖u m - u n‖ := h_bound
        _ = dist (u m) (u n) := by rw [dist_eq_norm]
        _ < ε := hN m hm n hn
    obtain ⟨z, hz_lim⟩ := cauchySeq_tendsto_of_complete h_T_cauchy
    have hgraph_closed := hsa.isClosed
    have h_pair_lim : Filter.Tendsto
        (fun n => (gramSqrt T hsa (u n),
          T.toFun ⟨gramSqrt T hsa (u n),
            gramSqrt_maps_to_domain hsa (u n)⟩))
        Filter.atTop (nhds (gramSqrt T hsa y, z)) := by
      rw [nhds_prod_eq, Filter.tendsto_prod_iff']
      exact ⟨h_sqrt_lim, hz_lim⟩
    have h_in_graph : ∀ n, (gramSqrt T hsa (u n),
        T.toFun ⟨gramSqrt T hsa (u n),
          gramSqrt_maps_to_domain hsa (u n)⟩) ∈
        (T.graph : Set (H × H)) :=
      fun n => ⟨⟨gramSqrt T hsa (u n),
        gramSqrt_maps_to_domain hsa (u n)⟩, rfl⟩
    have h_limit_in_graph := hgraph_closed.mem_of_tendsto h_pair_lim
      (Filter.Eventually.of_forall h_in_graph)
    obtain ⟨w, hw⟩ := h_limit_in_graph
    have h_w_val : (↑w : H) = gramSqrt T hsa y := (Prod.ext_iff.mp hw).1
    have h_w_Tval : T.toFun w = z := (Prod.ext_iff.mp hw).2
    have h_Ty_eq_z :
        T.toFun ⟨gramSqrt T hsa y,
          gramSqrt_maps_to_domain hsa y⟩ = z := by
      rw [← h_w_Tval]
      congr 1
      exact Subtype.ext h_w_val.symm
    rw [h_Ty_eq_z]
    exact le_of_tendsto_of_tendsto
      (hz_lim.norm) (hu_lim.norm)
      (Filter.Eventually.of_forall h_bound_n)
    )

theorem gramSqrt_comm_T_on_domain {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) (x : T.domain) :
    T.toFun ⟨gramSqrt T hsa (↑x : H),
      gramSqrt_maps_to_domain hsa (↑x)⟩ =
      gramSqrt T hsa (T.toFun x) := by
  have hcomm_apply : ∀ z : H,
      gramSqrt T hsa (resolventAtI T hsa z) =
        resolventAtI T hsa (gramSqrt T hsa z) := by
    intro z
    have h := gramSqrt_comm_resolventAtI hsa
    have := congr_fun (congr_arg DFunLike.coe h) z
    simpa [ContinuousLinearMap.mul_apply] using this
  have hRi_inv := resolventAtI_left_inverse hsa x
  set w := T.shiftByScalar Complex.I x with hw_def
  have h_sqrtx_eq : gramSqrt T hsa (↑x : H) =
      resolventAtI T hsa (gramSqrt T hsa w) := by
    rw [← hcomm_apply w, hRi_inv]
  have h_T_eq := T_resolventAtI_eq hsa (gramSqrt T hsa w)
  have hdom_eq :
    (⟨gramSqrt T hsa (↑x : H),
      gramSqrt_maps_to_domain hsa (↑x)⟩ : T.domain) =
    ⟨resolventAtI T hsa (gramSqrt T hsa w),
      resolventAtI_maps_to_domain hsa (gramSqrt T hsa w)⟩ := by
    apply Subtype.ext; exact h_sqrtx_eq
  rw [hdom_eq, h_T_eq]
  have h_w_expand : w = T.toFun x - Complex.I • (↑x : H) := by
    simp only [hw_def, UnboundedOperator.shiftByScalar,
      LinearMap.coe_mk, AddHom.coe_mk]
  have h_Ri_sqrtw : resolventAtI T hsa (gramSqrt T hsa w) =
      gramSqrt T hsa (↑x : H) := h_sqrtx_eq.symm
  rw [h_Ri_sqrtw]
  rw [h_w_expand, map_sub, map_smul]
  abel

theorem shift_gramSqrt_on_domain {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) (x : T.domain) :
    T.shiftByScalar Complex.I
      ⟨gramSqrt T hsa (↑x : H),
        gramSqrt_maps_to_domain hsa (↑x)⟩ =
    gramSqrt T hsa (T.shiftByScalar Complex.I x) := by
  simp only [UnboundedOperator.shiftByScalar, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [map_sub, map_smul, ← gramSqrt_comm_T_on_domain hsa x]

theorem boundedTransformClm_isSelfAdjoint {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) :
    IsSelfAdjoint (boundedTransformClm T hsa) := by
  change star (boundedTransformClm T hsa) = boundedTransformClm T hsa
  set B := boundedTransformClm T hsa with hB_def
  ext x
  have hsub : (star B) x - B x = 0 := by
    apply T.domain_dense.eq_zero_of_inner_right ℂ
    intro v hv
    set v_dom : T.domain := ⟨v, hv⟩
    set sqrtSx : T.domain := ⟨gramSqrt T hsa x,
      gramSqrt_maps_to_domain hsa x⟩
    rw [@inner_sub_right ℂ H]
    have h_star_inner : @inner ℂ H _ v ((star B) x) =
        @inner ℂ H _ (B v) x := by
      rw [ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    rw [h_star_inner]
    have h_sa : @inner ℂ H _ v (B x) =
        @inner ℂ H _ (T.toFun v_dom)
          (gramSqrt T hsa x) := by
      show @inner ℂ H _ v
        (T.toFun sqrtSx) =
        @inner ℂ H _ (T.toFun v_dom)
          (↑sqrtSx)
      exact (hsa.isSymmetric v_dom sqrtSx).symm
    have hsa_sqrt := gramSqrt_isSelfAdjoint hsa
    have h_sqrt_sa :
        @inner ℂ H _ (T.toFun v_dom) (gramSqrt T hsa x) =
        @inner ℂ H _
          (gramSqrt T hsa (T.toFun v_dom)) x := by
      conv_lhs =>
        rw [show gramSqrt T hsa x =
          (star (gramSqrt T hsa)) x from by
          rw [hsa_sqrt.star_eq]]
      rw [ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    have h_comm :
        @inner ℂ H _
          (gramSqrt T hsa (T.toFun v_dom)) x =
        @inner ℂ H _ (B v) x := by
      congr 1
      exact (gramSqrt_comm_T_on_domain hsa v_dom).symm
    rw [← h_comm, ← h_sqrt_sa, ← h_sa, sub_self]
  exact sub_eq_zero.mp hsub

noncomputable def boundedTransform (T : UnboundedOperator H)
    (hsa : T.IsSelfAdjoint) : BoundedSelfAdjoint H where
  toClm := boundedTransformClm T hsa
  self_adjoint := by
    intro x y
    have hsa_B := boundedTransformClm_isSelfAdjoint hsa
    have h_star : star (boundedTransformClm T hsa) = boundedTransformClm T hsa := hsa_B
    calc @inner ℂ H _ (boundedTransformClm T hsa x) y
        = @inner ℂ H _ x (star (boundedTransformClm T hsa) y) := by
          rw [ContinuousLinearMap.star_eq_adjoint,
              ContinuousLinearMap.adjoint_inner_right]
      _ = @inner ℂ H _ x (boundedTransformClm T hsa y) := by rw [h_star]

theorem boundedTransformClm_apply {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) (y : H) :
    boundedTransformClm T hsa y =
      T.toFun ⟨gramSqrt T hsa y, gramSqrt_maps_to_domain hsa y⟩ := rfl

theorem norm_sq_energy {T : UnboundedOperator H} (hsa : T.IsSelfAdjoint)
    (y : H) :
    ‖boundedTransformClm T hsa y‖ * ‖boundedTransformClm T hsa y‖
      + ‖gramSqrt T hsa y‖ * ‖gramSqrt T hsa y‖ = ‖y‖ * ‖y‖ := by
  have hcont1 : Continuous (fun z : H =>
      ‖boundedTransformClm T hsa z‖ * ‖boundedTransformClm T hsa z‖
        + ‖gramSqrt T hsa z‖ * ‖gramSqrt T hsa z‖) := by fun_prop
  have hcont2 : Continuous (fun z : H => ‖z‖ * ‖z‖) := by fun_prop
  have heq : Set.EqOn
      (fun z : H => ‖boundedTransformClm T hsa z‖ * ‖boundedTransformClm T hsa z‖
        + ‖gramSqrt T hsa z‖ * ‖gramSqrt T hsa z‖)
      (fun z : H => ‖z‖ * ‖z‖) (T.domain : Set H) := by
    intro z hz
    have h := norm_sq_energy_on_domain hsa ⟨z, hz⟩
    have hB : boundedTransformClm T hsa z
        = T.toFun ⟨gramSqrt T hsa z,
            gramSqrt_maps_domain_to_domain hsa ⟨z, hz⟩⟩ :=
      congr_arg T.toFun (Subtype.ext rfl)
    simpa [hB] using h
  exact congrFun (Continuous.ext_on T.domain_dense hcont1 hcont2 heq) y

theorem boundedTransformClm_norm_le_one {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) : ‖boundedTransformClm T hsa‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => ?_)
  rw [one_mul]
  refine nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) ?_
  have h := norm_sq_energy hsa y
  nlinarith [mul_self_nonneg ‖gramSqrt T hsa y‖]

theorem abs_le_one_of_mem_spectrum_boundedTransform [Nontrivial H]
    {T : UnboundedOperator H} (hsa : T.IsSelfAdjoint) {t : ℝ}
    (ht : t ∈ spectrum ℝ (boundedTransformClm T hsa)) : |t| ≤ 1 := by
  calc |t| = ‖t‖ := rfl
    _ ≤ ‖boundedTransformClm T hsa‖ := spectrum.norm_le_norm_of_mem ht
    _ ≤ 1 := boundedTransformClm_norm_le_one hsa

theorem gramResolvent_injective {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) {y : H} (hy : gramResolvent T hsa y = 0) :
    y = 0 := by
  have hinner : @inner ℂ H _ y (gramResolvent T hsa y)
      = @inner ℂ H _ (resolventAtI T hsa y) (resolventAtI T hsa y) := by
    unfold gramResolvent
    simp only [ContinuousLinearMap.mul_apply]
    rw [ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  rw [hy, inner_zero_right] at hinner
  have hR : resolventAtI T hsa y = 0 := inner_self_eq_zero.mp hinner.symm
  have h := T_resolventAtI_eq hsa y
  have hzero :
      (⟨resolventAtI T hsa y, resolventAtI_maps_to_domain hsa y⟩ : T.domain)
        = 0 := by
    apply Subtype.ext; simpa using hR
  rw [hzero, map_zero, hR] at h
  simpa using h.symm

theorem one_sub_boundedTransformClm_sq {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) :
    1 - boundedTransformClm T hsa * boundedTransformClm T hsa
      = gramResolvent T hsa := by
  have key : ∀ y : H, @inner ℂ H _
      ((1 - boundedTransformClm T hsa * boundedTransformClm T hsa) y) y
      = @inner ℂ H _ (gramResolvent T hsa y) y := by
    intro y
    have hBsa : IsSelfAdjoint (boundedTransformClm T hsa) :=
      boundedTransformClm_isSelfAdjoint hsa
    have hL : @inner ℂ H _
        ((1 - boundedTransformClm T hsa * boundedTransformClm T hsa) y) y
        = @inner ℂ H _ y y
          - @inner ℂ H _ (boundedTransformClm T hsa y)
              (boundedTransformClm T hsa y) := by
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
        ContinuousLinearMap.mul_apply, inner_sub_left]
      congr 1
      conv_lhs => rw [show boundedTransformClm T hsa
          (boundedTransformClm T hsa y)
          = (star (boundedTransformClm T hsa))
              (boundedTransformClm T hsa y) from by rw [hBsa.star_eq]]
      rw [ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left]
    have hR : @inner ℂ H _ (gramResolvent T hsa y) y
        = @inner ℂ H _ (gramSqrt T hsa y) (gramSqrt T hsa y) := by
      rw [inner_gramSqrt_self hsa y]
      have hSsa : IsSelfAdjoint (gramResolvent T hsa) :=
        gramResolvent_isSelfAdjoint hsa
      conv_lhs => rw [show gramResolvent T hsa y
          = (star (gramResolvent T hsa)) y from by rw [hSsa.star_eq]]
      rw [ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left]
    have he : ‖boundedTransformClm T hsa y‖ ^ 2
        + ‖gramSqrt T hsa y‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [sq, sq, sq]; exact norm_sq_energy hsa y
    rw [hL, hR]
    simp only [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    norm_cast
    linarith [he]
  have h := (ext_inner_map
    ((1 - boundedTransformClm T hsa * boundedTransformClm T hsa : H →L[ℂ] H)
      : H →ₗ[ℂ] H)
    ((gramResolvent T hsa : H →L[ℂ] H) : H →ₗ[ℂ] H)).mp key
  exact ContinuousLinearMap.coe_injective h

theorem one_sub_boundedTransformClm_sq_injective {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) {y : H}
    (hy : (1 - boundedTransformClm T hsa * boundedTransformClm T hsa) y = 0) :
    y = 0 := by
  rw [one_sub_boundedTransformClm_sq hsa] at hy
  exact gramResolvent_injective hsa hy

theorem boundedTransformClm_eq_self_imp_zero {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) {y : H} (hy : boundedTransformClm T hsa y = y) :
    y = 0 := by
  refine one_sub_boundedTransformClm_sq_injective hsa (y := y) ?_
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.mul_apply, hy, sub_self]

theorem boundedTransformClm_eq_neg_self_imp_zero {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) {y : H} (hy : boundedTransformClm T hsa y = -y) :
    y = 0 := by
  refine one_sub_boundedTransformClm_sq_injective hsa (y := y) ?_
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.mul_apply, hy, map_neg, neg_neg, sub_self]

theorem domain_eq_top_of_notMem_spectrum {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint)
    (h1 : (1 : ℝ) ∉ spectrum ℝ (boundedTransformClm T hsa))
    (h2 : (-1 : ℝ) ∉ spectrum ℝ (boundedTransformClm T hsa)) :
    T.domain = ⊤ := by
  set B := boundedTransformClm T hsa with hB
  have hu1 : IsUnit ((1 : H →L[ℂ] H) - B) := by
    have := (not_iff_not.mpr (spectrum.mem_iff (R := ℝ) (a := B) (r := 1))).mp h1
    simpa using this
  have hu2 : IsUnit ((1 : H →L[ℂ] H) + B) := by
    have := (not_iff_not.mpr
      (spectrum.mem_iff (R := ℝ) (a := B) (r := -1))).mp h2
    simp only [not_not, map_neg, map_one] at this
    have hneg : -(1 : H →L[ℂ] H) - B = -((1 : H →L[ℂ] H) + B) := by abel
    rw [hneg] at this
    exact (IsUnit.neg_iff _).mp this
  have hprod : ((1 : H →L[ℂ] H) - B) * ((1 : H →L[ℂ] H) + B)
      = 1 - B * B := by noncomm_ring
  have hu : IsUnit (gramResolvent T hsa) := by
    rw [← one_sub_boundedTransformClm_sq hsa, ← hprod]
    exact hu1.mul hu2
  ext y
  simp only [Submodule.mem_top, iff_true]
  obtain ⟨u, hu_eq⟩ := hu
  have hy : gramResolvent T hsa ((↑u⁻¹ : H →L[ℂ] H) y) = y := by
    have hone : (gramResolvent T hsa) * (↑u⁻¹ : H →L[ℂ] H) = 1 := by
      rw [← hu_eq]; exact u.mul_inv
    calc gramResolvent T hsa ((↑u⁻¹ : H →L[ℂ] H) y)
        = ((gramResolvent T hsa) * (↑u⁻¹ : H →L[ℂ] H)) y := rfl
      _ = y := by rw [hone]; rfl
  have hmem := gramResolvent_maps_to_domain hsa ((↑u⁻¹ : H →L[ℂ] H) y)
  rwa [hy] at hmem

theorem gramSqrt_eq_sqrt_one_sub_boundedTransform_sq {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) :
    gramSqrt T hsa
      = CFC.sqrt (1 - boundedTransformClm T hsa * boundedTransformClm T hsa) := by
  rw [one_sub_boundedTransformClm_sq hsa]
  rfl

theorem gramSqrt_eq_cfc_sqrt_one_sub_sq {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) :
    gramSqrt T hsa
      = cfc (R := ℝ) (fun t => Real.sqrt (1 - t * t))
          (boundedTransformClm T hsa) := by
  have hB : IsSelfAdjoint (boundedTransformClm T hsa) :=
    boundedTransformClm_isSelfAdjoint hsa
  have hnn : 0 ≤ 1 - boundedTransformClm T hsa * boundedTransformClm T hsa := by
    rw [one_sub_boundedTransformClm_sq hsa]; exact gramResolvent_nonneg hsa
  have hpoly : 1 - boundedTransformClm T hsa * boundedTransformClm T hsa
      = cfc (R := ℝ) (fun t => 1 - t * t) (boundedTransformClm T hsa) := by
    rw [cfc_sub (R := ℝ) _ _ (boundedTransformClm T hsa)
        (continuousOn_const) (by fun_prop),
      cfc_const (R := ℝ) (1 : ℝ) (boundedTransformClm T hsa),
      cfc_mul (R := ℝ) _ _ (boundedTransformClm T hsa) (by fun_prop) (by fun_prop),
      cfc_id' ℝ (boundedTransformClm T hsa)]
    simp
  rw [gramSqrt_eq_sqrt_one_sub_boundedTransform_sq hsa,
    CFC.sqrt_eq_real_sqrt _ hnn,
    cfcₙ_eq_cfc (R := ℝ) (by fun_prop) Real.sqrt_zero,
    hpoly,
    ← cfc_comp (R := ℝ) Real.sqrt (fun t => 1 - t * t)
      (boundedTransformClm T hsa) hB (by fun_prop) (by fun_prop)]
  rfl

theorem gramSqrt_eq_cfcApply {T : UnboundedOperator H} (hsa : T.IsSelfAdjoint) :
    ((boundedTransform T hsa).cfcApply
        (fun t => Real.sqrt (1 - t * t))).toClm = gramSqrt T hsa :=
  (gramSqrt_eq_cfc_sqrt_one_sub_sq hsa).symm

theorem boundedTransformClm_gramSqrt {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) (w : H) :
    boundedTransformClm T hsa (gramSqrt T hsa w)
      = T.toFun ⟨gramResolvent T hsa w, gramResolvent_maps_to_domain hsa w⟩ := by
  rw [boundedTransformClm_apply hsa (gramSqrt T hsa w)]
  congr 1
  apply Subtype.ext
  have := congr_fun (congr_arg DFunLike.coe (gramSqrt_mul_self hsa)) w
  simpa [ContinuousLinearMap.mul_apply] using this

theorem resolventAtI_eq_boundedTransform_gramSqrt {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) (w : H) :
    resolventAtI T hsa w
      = boundedTransformClm T hsa (gramSqrt T hsa w)
        + Complex.I • gramResolvent T hsa w := by
  rw [boundedTransformClm_gramSqrt hsa w, T_gramResolvent_eq hsa w]
  abel

theorem commute_gramSqrt_boundedTransformClm {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) :
    gramSqrt T hsa * boundedTransformClm T hsa
      = boundedTransformClm T hsa * gramSqrt T hsa := by
  rw [gramSqrt_eq_cfc_sqrt_one_sub_sq hsa]
  exact (Commute.cfc_real (Commute.refl _) _).eq

theorem mem_range_gramSqrt_of_mem_domain {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) (x : T.domain) :
    ∃ y : H, gramSqrt T hsa y = (↑x : H) := by
  set w : H := T.shiftByScalar Complex.I x with hw
  refine ⟨boundedTransformClm T hsa w + Complex.I • gramSqrt T hsa w, ?_⟩
  have hres : resolventAtI T hsa w = (↑x : H) := resolventAtI_left_inverse hsa x
  have hcomm : gramSqrt T hsa (boundedTransformClm T hsa w)
      = boundedTransformClm T hsa (gramSqrt T hsa w) := by
    have := congr_fun (congr_arg DFunLike.coe
      (commute_gramSqrt_boundedTransformClm hsa)) w
    simpa [ContinuousLinearMap.mul_apply] using this
  have hsq : gramSqrt T hsa (gramSqrt T hsa w) = gramResolvent T hsa w := by
    have := congr_fun (congr_arg DFunLike.coe (gramSqrt_mul_self hsa)) w
    simpa [ContinuousLinearMap.mul_apply] using this
  rw [map_add, map_smul, hcomm, hsq,
    ← resolventAtI_eq_boundedTransform_gramSqrt hsa w, hres]

theorem range_gramSqrt_eq_domain {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) :
    Set.range (gramSqrt T hsa) = (T.domain : Set H) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact gramSqrt_maps_to_domain hsa y
  · intro hx
    exact mem_range_gramSqrt_of_mem_domain hsa ⟨x, hx⟩

theorem one_or_neg_one_mem_spectrum_of_domain_ne_top {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) (hdom : T.domain ≠ ⊤) :
    (1 : ℝ) ∈ spectrum ℝ (boundedTransformClm T hsa) ∨
      (-1 : ℝ) ∈ spectrum ℝ (boundedTransformClm T hsa) := by
  by_contra hcon
  exact hdom (domain_eq_top_of_notMem_spectrum hsa
    (fun h => hcon (Or.inl h)) (fun h => hcon (Or.inr h)))

end PhysProof

namespace PhysProof
assert_no_sorry BoundedSelfAdjoint.spectrum_bounded
assert_no_sorry BoundedSelfAdjoint.spectrum_real
assert_no_sorry BoundedSelfAdjoint.isSelfAdjoint_toClm
assert_no_sorry BoundedSelfAdjoint.cfcApply
assert_no_sorry BoundedSelfAdjoint.cfcApply_toClm
assert_no_sorry BoundedSelfAdjoint.cfcApply_id
assert_no_sorry BoundedSelfAdjoint.cfcApply_const
assert_no_sorry BoundedSelfAdjoint.cfcApply_mul
assert_no_sorry BoundedSelfAdjoint.cfcApply_add
assert_no_sorry BoundedSelfAdjoint.cfcApply_sub
assert_no_sorry BoundedSelfAdjoint.cfcApply_neg
assert_no_sorry BoundedSelfAdjoint.cfcApply_pow
assert_no_sorry BoundedSelfAdjoint.cfcApply_spectrum
assert_no_sorry selfAdjoint_imagUnit_in_resolventSet
assert_no_sorry selfAdjoint_nonreal_in_resolventSet
assert_no_sorry resolventAtI
assert_no_sorry resolventAtNegI
assert_no_sorry resolventAtI_norm_le_one
assert_no_sorry gramResolvent
assert_no_sorry gramResolvent_isSelfAdjoint
assert_no_sorry gramResolventSA
assert_no_sorry gramResolvent_norm_le_one
assert_no_sorry gramResolvent_inner_nonneg
assert_no_sorry gramResolvent_nonneg
assert_no_sorry gramSqrt
assert_no_sorry gramSqrt_nonneg
assert_no_sorry gramSqrt_isSelfAdjoint
assert_no_sorry gramSqrt_mul_self
assert_no_sorry resolventAtI_maps_to_domain
assert_no_sorry T_resolventAtI_eq
assert_no_sorry resolventAtNegI_maps_to_domain
assert_no_sorry star_resolventAtI_eq_resolventAtNegI
assert_no_sorry gramResolvent_maps_to_domain
assert_no_sorry T_gramResolvent_eq
assert_no_sorry gramResolvent_pow_maps_to_domain
assert_no_sorry T_gramResolvent_pow_eq
assert_no_sorry energy_identity
assert_no_sorry gramResolvent_comm_resolventAtI
assert_no_sorry gramSqrt_comm_resolventAtI
assert_no_sorry gramSqrt_comm_gramResolvent
assert_no_sorry gramSqrt_gramResolvent_maps_to_domain
assert_no_sorry resolventAtI_left_inverse
assert_no_sorry gramSqrt_maps_to_domain
assert_no_sorry gramSqrt_maps_domain_to_domain
assert_no_sorry gramSqrt_comm_T_domain
assert_no_sorry shift_gramSqrt_domain
assert_no_sorry gramResolvent_shift_eq
assert_no_sorry inner_shift_resolventAtNegI
assert_no_sorry inner_gramSqrt_self
assert_no_sorry norm_sq_energy_on_domain
assert_no_sorry norm_T_gramSqrt_le_on_domain
assert_no_sorry boundedTransformClm
assert_no_sorry gramSqrt_comm_T_on_domain
assert_no_sorry shift_gramSqrt_on_domain
assert_no_sorry boundedTransformClm_isSelfAdjoint
assert_no_sorry boundedTransform
assert_no_sorry resolventAtNegI_left_inverse
assert_no_sorry T_resolventAtNegI_eq
assert_no_sorry boundedTransformClm_apply
assert_no_sorry norm_sq_energy
assert_no_sorry boundedTransformClm_norm_le_one
assert_no_sorry abs_le_one_of_mem_spectrum_boundedTransform
assert_no_sorry gramResolvent_injective
assert_no_sorry one_sub_boundedTransformClm_sq
assert_no_sorry one_sub_boundedTransformClm_sq_injective
assert_no_sorry boundedTransformClm_eq_self_imp_zero
assert_no_sorry boundedTransformClm_eq_neg_self_imp_zero
assert_no_sorry domain_eq_top_of_notMem_spectrum
assert_no_sorry gramSqrt_eq_sqrt_one_sub_boundedTransform_sq
assert_no_sorry gramSqrt_eq_cfc_sqrt_one_sub_sq
assert_no_sorry gramSqrt_eq_cfcApply
assert_no_sorry boundedTransformClm_gramSqrt
assert_no_sorry resolventAtI_eq_boundedTransform_gramSqrt
assert_no_sorry commute_gramSqrt_boundedTransformClm
assert_no_sorry mem_range_gramSqrt_of_mem_domain
assert_no_sorry range_gramSqrt_eq_domain
assert_no_sorry one_or_neg_one_mem_spectrum_of_domain_ne_top
end PhysProof
