import PhysProof.Physics.QFT.Axioms.WightmanAxioms
import GeneralResults.NuclearExtensionComplex
import OSReconstruction.Wightman.SchwartzTensorProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend

/-! Hilbert Space of a Family of Wightman Distributions — Positive tempered families for words of fields give a Hilbert space with a representation of the Poincaré cover and field operators. -/

noncomputable section

open scoped ComplexConjugate SchwartzMap Topology
open Filter

namespace PhysProof.GNS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem iteratedFDeriv_translate (f : 𝓢(E, ℂ)) (n : ℕ) (a x : E) :
    iteratedFDeriv ℝ n (SchwartzMap.compSubConstCLM ℂ a f) x = iteratedFDeriv ℝ n f (x - a) :=
  iteratedFDeriv_comp_sub n a x

theorem seminorm_translate_sub_le (f : 𝓢(E, ℂ)) (k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : E, ‖a‖ ≤ 1 →
      SchwartzMap.seminorm ℂ k n (SchwartzMap.compSubConstCLM ℂ a f - f) ≤ C * ‖a‖ := by
  set C : ℝ := 2 ^ k * (2 ^ k * ((Finset.Iic (k, n + 1)).sup
    fun m => SchwartzMap.seminorm ℂ m.1 m.2) f) with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun a ha => ?_⟩
  refine SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity) fun x => ?_
  have hsub : iteratedFDeriv ℝ n (⇑(SchwartzMap.compSubConstCLM ℂ a f - f)) x =
      iteratedFDeriv ℝ n f (x - a) - iteratedFDeriv ℝ n f x := by
    have h := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := n) (x := x)
      ((SchwartzMap.compSubConstCLM ℂ a f).smooth n).contDiffAt (f.smooth n).contDiffAt
    rw [iteratedFDeriv_translate] at h
    exact h
  have hd : ∀ y ∈ segment ℝ x (x - a), DifferentiableAt ℝ (iteratedFDeriv ℝ n f) y :=
    fun y _ => ((f.smooth (n + 1)).differentiable_iteratedFDeriv
      (by exact_mod_cast Nat.lt_succ_self n)) y
  have hseg : ∀ y ∈ segment ℝ x (x - a), ‖x‖ ≤ 1 + ‖y‖ := by
    intro y hy
    have h1 : ‖y - x‖ ≤ ‖x - a - x‖ := norm_sub_le_of_mem_segment hy
    have h2 : ‖x - a - x‖ = ‖a‖ := by rw [sub_sub_cancel_left, norm_neg]
    have h3 := norm_sub_norm_le x y
    rw [norm_sub_rev] at h3
    linarith
  have hbound : ∀ y ∈ segment ℝ x (x - a),
      ‖‖x‖ ^ k • fderiv ℝ (iteratedFDeriv ℝ n f) y‖ ≤ C := by
    intro y hy
    rw [norm_smul, norm_pow, norm_norm, norm_fderiv_iteratedFDeriv]
    have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, n + 1))
      (le_refl k) (le_refl (n + 1)) f y
    have h2 : ‖x‖ ^ k ≤ (1 + ‖y‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) (hseg y hy) k
    refine (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans (h1.trans ?_)
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
  have hmv := (convex_segment x (x - a)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := fun y => ‖x‖ ^ k • iteratedFDeriv ℝ n f y) (C := C)
    (fun y hy => (hd y hy).fun_const_smul _)
    (fun y hy => by
      rw [show (fun y => ‖x‖ ^ k • iteratedFDeriv ℝ n f y) =
        ‖x‖ ^ k • (iteratedFDeriv ℝ n f) from rfl, fderiv_const_smul (hd y hy)]
      exact hbound y hy)
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [← smul_sub, norm_smul, norm_pow, norm_norm, sub_sub_cancel_left, norm_neg] at hmv
  rw [hsub]
  exact hmv

theorem continuous_translate (f : 𝓢(E, ℂ)) :
    Continuous fun a : E => SchwartzMap.compSubConstCLM ℂ a f := by
  refine continuous_iff_continuousAt.mpr fun a₀ => ?_
  set f₀ := SchwartzMap.compSubConstCLM ℂ a₀ f with hf₀
  have hshift : ∀ a, SchwartzMap.compSubConstCLM ℂ a f - f₀ =
      SchwartzMap.compSubConstCLM ℂ (a - a₀) f₀ - f₀ := by
    intro a
    rw [hf₀, SchwartzMap.compSubConstCLM_comp, add_sub_cancel]
  refine ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ _).mpr ?_
  rintro ⟨k, n⟩ ε hε
  obtain ⟨C, hC0, hC⟩ := seminorm_translate_sub_le f₀ k n
  have hball : Metric.ball a₀ (min 1 (ε / (C + 1))) ∈ 𝓝 a₀ :=
    Metric.ball_mem_nhds _ (by positivity)
  filter_upwards [hball] with a ha
  rw [Metric.mem_ball, dist_eq_norm, lt_min_iff] at ha
  show SchwartzMap.seminorm ℂ k n _ < ε
  rw [hshift]
  refine (hC _ ha.1.le).trans_lt ?_
  have h1 := (lt_div_iff₀ (by linarith : 0 < C + 1)).mp ha.2
  nlinarith [norm_nonneg (a - a₀)]

def conjCLM : 𝓢(E, ℂ) →L[ℝ] 𝓢(E, ℂ) :=
  SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap

theorem conjCLM_apply (f : 𝓢(E, ℂ)) : conjCLM f = f.conj := SchwartzMap.ext fun _ => rfl

theorem continuous_conj : Continuous fun f : 𝓢(E, ℂ) => f.conj :=
  conjCLM.continuous.congr conjCLM_apply

def reverseCLM (n : ℕ) : 𝓢(Fin n → E, ℂ) →L[ℝ] 𝓢(Fin n → E, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    { LinearEquiv.funCongrLeft ℝ E Fin.revPerm with
      continuous_toFun := continuous_pi fun i => continuous_apply (Fin.rev i)
      continuous_invFun := continuous_pi fun i => continuous_apply (Fin.rev i) }

theorem reverseCLM_apply {n : ℕ} (f : 𝓢(Fin n → E, ℂ)) : reverseCLM n f = f.reverse :=
  SchwartzMap.ext fun _ => rfl

theorem continuous_borchersConj (n : ℕ) :
    Continuous fun f : 𝓢(Fin n → E, ℂ) => f.borchersConj :=
  continuous_conj.comp ((reverseCLM n).continuous.congr reverseCLM_apply)

theorem continuous_conjTensorProduct (m n : ℕ) :
    Continuous fun p : 𝓢(Fin m → E, ℂ) × 𝓢(Fin n → E, ℂ) => p.1.conjTensorProduct p.2 :=
  SchwartzMap.tensorProduct_continuous.comp
    (((continuous_borchersConj m).comp continuous_fst).prodMk continuous_snd)

def complexify : 𝓢(E, ℝ) →L[ℝ] 𝓢(E, ℂ) := SchwartzMap.postcompCLM Complex.ofRealCLM

theorem complexify_apply (f : 𝓢(E, ℝ)) (x : E) : complexify f x = (f x : ℂ) := rfl

def rePart : 𝓢(E, ℂ) →L[ℝ] 𝓢(E, ℝ) := SchwartzMap.postcompCLM Complex.reCLM

def imPart : 𝓢(E, ℂ) →L[ℝ] 𝓢(E, ℝ) := SchwartzMap.postcompCLM Complex.imCLM

theorem complexify_re_im (f : 𝓢(E, ℂ)) :
    complexify (rePart f) + Complex.I • complexify (imPart f) = f :=
  SchwartzMap.ext fun x => by
    show ((f x).re : ℂ) + Complex.I * ((f x).im : ℂ) = f x
    rw [mul_comm, Complex.re_add_im]

theorem conj_complexify (f : 𝓢(E, ℝ)) : (complexify f).conj = complexify f :=
  SchwartzMap.ext fun x => Complex.conj_ofReal (f x)

theorem separable_complex [TopologicalSpace.SeparableSpace 𝓢(E, ℝ)] :
    TopologicalSpace.SeparableSpace 𝓢(E, ℂ) := by
  have hc : Continuous fun p : 𝓢(E, ℝ) × 𝓢(E, ℝ) =>
      complexify p.1 + Complex.I • complexify p.2 :=
    (complexify.continuous.comp continuous_fst).add
      ((complexify.continuous.comp continuous_snd).const_smul Complex.I)
  have hs : Function.Surjective fun p : 𝓢(E, ℝ) × 𝓢(E, ℝ) =>
      complexify p.1 + Complex.I • complexify p.2 :=
    fun f => ⟨(rePart f, imPart f), complexify_re_im f⟩
  exact hs.denseRange.separableSpace hc

end PhysProof.GNS

end

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace PhysProof.GNS

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure PosForm (V : Type*) [AddCommGroup V] [Module ℂ V] where
  form : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ
  symm : ∀ x y, conj (form y x) = form x y
  nonneg : ∀ x, 0 ≤ (form x x).re

namespace PosForm

def Pre (_ : PosForm V) : Type _ := V

variable (B : PosForm V)

scoped instance : AddCommGroup B.Pre := inferInstanceAs (AddCommGroup V)
scoped instance : Module ℂ B.Pre := inferInstanceAs (Module ℂ V)

@[instance_reducible]
def core : PreInnerProductSpace.Core ℂ B.Pre where
  inner x y := B.form x y
  conj_inner_symm := B.symm
  re_inner_nonneg := B.nonneg
  add_left x y z := LinearMap.congr_fun (B.form.map_add (show V from x) y) z
  smul_left x y r := LinearMap.congr_fun (B.form.map_smulₛₗ r (show V from x)) y

scoped instance : SeminormedAddCommGroup B.Pre :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ B.Pre _ _ _ B.core

scoped instance : InnerProductSpace ℂ B.Pre := InnerProductSpace.ofCore B.core

abbrev Space : Type _ := UniformSpace.Completion B.Pre

def vec : V →ₗ[ℂ] B.Space where
  toFun x := UniformSpace.Completion.coe' (α := B.Pre) x
  map_add' x y := UniformSpace.Completion.coe_add (α := B.Pre) x y
  map_smul' c x := UniformSpace.Completion.coe_smul (X := B.Pre) c x

theorem inner_vec (x y : V) : ⟪B.vec x, B.vec y⟫_ℂ = B.form x y :=
  UniformSpace.Completion.inner_coe (𝕜 := ℂ) (E := B.Pre) x y

theorem denseRange_vec : DenseRange B.vec :=
  UniformSpace.Completion.denseRange_coe (α := B.Pre)

theorem vec_eq_zero {x : V} (h : ∀ z, B.form z x = 0) : B.vec x = 0 :=
  inner_self_eq_zero (𝕜 := ℂ).mp ((B.inner_vec x x).trans (h x))

theorem vec_congr {x y : V} (h : ∀ z, B.form z x = B.form z y) : B.vec x = B.vec y := by
  rw [← sub_eq_zero, ← map_sub]
  refine B.vec_eq_zero fun z => ?_
  rw [map_sub, h z, sub_self]

abbrev dom : Submodule ℂ B.Space := LinearMap.range B.vec

theorem vec_mem_dom (x : V) : B.vec x ∈ B.dom := ⟨x, rfl⟩

theorem dense_dom : Dense (B.dom : Set B.Space) := B.denseRange_vec

def toDom (x : V) : B.dom := ⟨B.vec x, B.vec_mem_dom x⟩

theorem exists_toDom (x : B.dom) : ∃ y, B.toDom y = x := by
  obtain ⟨_, y, rfl⟩ := x
  exact ⟨y, rfl⟩

def Adjointable (A A' : V →ₗ[ℂ] V) : Prop := ∀ x y, B.form (A x) y = B.form x (A' y)

variable {B}

theorem Adjointable.symm {A A' : V →ₗ[ℂ] V} (h : B.Adjointable A A') : B.Adjointable A' A :=
  fun x y => by rw [← B.symm, ← h, B.symm]

theorem Adjointable.ker_le {A A' : V →ₗ[ℂ] V} (h : B.Adjointable A A') :
    LinearMap.ker B.vec.rangeRestrict ≤ LinearMap.ker (B.vec.rangeRestrict ∘ₗ A) := by
  intro x hx
  have hx0 : B.vec x = 0 := congrArg Subtype.val hx
  refine Subtype.ext (B.vec_eq_zero fun z => ?_)
  rw [← h.symm, ← B.inner_vec, hx0, inner_zero_right]

def descend {A A' : V →ₗ[ℂ] V} (h : B.Adjointable A A') : B.dom →ₗ[ℂ] B.dom :=
  ((LinearMap.ker B.vec.rangeRestrict).liftQ (B.vec.rangeRestrict ∘ₗ A) h.ker_le) ∘ₗ
    (B.vec.rangeRestrict.quotKerEquivOfSurjective B.vec.surjective_rangeRestrict).symm.toLinearMap

theorem descend_toDom {A A' : V →ₗ[ℂ] V} (h : B.Adjointable A A') (x : V) :
    descend h (B.toDom x) = B.toDom (A x) := by
  have hx : (B.vec.rangeRestrict.quotKerEquivOfSurjective B.vec.surjective_rangeRestrict).symm
      (B.toDom x) = Submodule.Quotient.mk x :=
    (LinearEquiv.symm_apply_eq _).mpr rfl
  show (LinearMap.ker B.vec.rangeRestrict).liftQ (B.vec.rangeRestrict ∘ₗ A) h.ker_le _ = _
  exact (congrArg _ hx).trans rfl

theorem inner_descend {A A' : V →ₗ[ℂ] V} (h : B.Adjointable A A') (x y : B.dom) :
    ⟪(descend h x : B.Space), (y : B.Space)⟫_ℂ =
      ⟪(x : B.Space), (descend h.symm y : B.Space)⟫_ℂ := by
  obtain ⟨x, rfl⟩ := B.exists_toDom x
  obtain ⟨y, rfl⟩ := B.exists_toDom y
  rw [descend_toDom, descend_toDom]
  exact (B.inner_vec _ _).trans ((h x y).trans (B.inner_vec _ _).symm)

variable (B)

def Isometric (T : V →ₗ[ℂ] V) : Prop := ∀ x y, B.form (T x) (T y) = B.form x y

variable {B}

theorem Isometric.norm_vec {T : V →ₗ[ℂ] V} (h : B.Isometric T) (x : V) :
    ‖B.vec (T x)‖ = ‖B.vec x‖ := by
  have hsq : ‖B.vec (T x)‖ ^ 2 = ‖B.vec x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), B.inner_vec,
      B.inner_vec, h]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

def extend (B : PosForm V) (T : V →ₗ[ℂ] V) : B.Space →L[ℂ] B.Space :=
  (B.vec ∘ₗ T).extendOfNorm B.vec

theorem extend_vec {T : V →ₗ[ℂ] V} (h : B.Isometric T) (x : V) :
    B.extend T (B.vec x) = B.vec (T x) :=
  LinearMap.extendOfNorm_eq B.denseRange_vec
    ⟨1, fun y => by rw [one_mul]; exact (h.norm_vec y).le⟩ x

theorem extend_unique {T : V →ₗ[ℂ] V} (h : B.Isometric T) (F : B.Space →L[ℂ] B.Space)
    (hF : ∀ x, F (B.vec x) = B.vec (T x)) : B.extend T = F :=
  ContinuousLinearMap.coeFn_injective (B.denseRange_vec.equalizer (B.extend T).continuous
    F.continuous (funext fun x => (extend_vec h x).trans (hF x).symm))

theorem inner_extend {T : V →ₗ[ℂ] V} (h : B.Isometric T) (x y : B.Space) :
    ⟪B.extend T x, B.extend T y⟫_ℂ = ⟪x, y⟫_ℂ := by
  refine B.denseRange_vec.induction_on₂ (p := fun x y =>
    ⟪B.extend T x, B.extend T y⟫_ℂ = ⟪x, y⟫_ℂ) ?_ (fun x y => ?_) x y
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · rw [extend_vec h, extend_vec h, B.inner_vec, B.inner_vec, h]

theorem Isometric.comp {S T : V →ₗ[ℂ] V} (hS : B.Isometric S) (hT : B.Isometric T) :
    B.Isometric (S ∘ₗ T) := fun x y => (hS _ _).trans (hT x y)

theorem extend_comp {S T : V →ₗ[ℂ] V} (hS : B.Isometric S) (hT : B.Isometric T) :
    B.extend (S ∘ₗ T) = B.extend S * B.extend T :=
  extend_unique (hS.comp hT) _ fun x => by
    show B.extend S (B.extend T (B.vec x)) = _
    rw [extend_vec hT, extend_vec hS]
    rfl

theorem extend_id : B.extend LinearMap.id = 1 :=
  extend_unique (fun _ _ => rfl) _ fun _ => rfl

theorem continuous_extend_apply {X : Type*} [TopologicalSpace X] {T : X → V →ₗ[ℂ] V}
    (hT : ∀ t, B.Isometric (T t)) (hc : ∀ x y, Continuous fun t => B.form x (T t y))
    (y : B.Space) : Continuous fun t => B.extend (T t) y := by
  have hbase : ∀ v, Continuous fun t => B.extend (T t) (B.vec v) := by
    intro v
    refine continuous_iff_continuousAt.mpr fun t₀ => ?_
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hsq : ∀ t, ‖B.extend (T t) (B.vec v) - B.extend (T t₀) (B.vec v)‖ ^ 2 =
        2 * ‖B.vec v‖ ^ 2 - 2 * (B.form (T t₀ v) (T t v)).re := by
      intro t
      rw [@norm_sub_sq ℂ, ← inner_conj_symm, RCLike.conj_re, extend_vec (hT t),
        extend_vec (hT t₀), (hT t).norm_vec, (hT t₀).norm_vec, B.inner_vec]
      show _ - 2 * (B.form (T t₀ v) (T t v)).re + _ = _
      ring
    have hlim : Filter.Tendsto
        (fun t => ‖B.extend (T t) (B.vec v) - B.extend (T t₀) (B.vec v)‖ ^ 2) (nhds t₀)
        (nhds 0) := by
      have h0 : 2 * ‖B.vec v‖ ^ 2 - 2 * (B.form (T t₀ v) (T t₀ v)).re = 0 := by
        rw [← hsq t₀, sub_self, norm_zero, zero_pow two_ne_zero]
      rw [← h0]
      simp_rw [hsq]
      exact ((continuous_const.sub (continuous_const.mul
        (Complex.continuous_re.comp (hc (T t₀ v) v)))).tendsto t₀)
    have hs := (Real.continuous_sqrt.tendsto 0).comp hlim
    rw [Real.sqrt_zero] at hs
    refine hs.congr fun t => ?_
    exact Real.sqrt_sq (norm_nonneg _)
  refine continuous_iff_continuousAt.mpr fun t₀ => Metric.continuousAt_iff'.mpr fun ε hε => ?_
  obtain ⟨v, hv⟩ := Metric.denseRange_iff.mp B.denseRange_vec y (ε / 3) (by positivity)
  have hnorm : ∀ t z, ‖B.extend (T t) z‖ = ‖z‖ := fun t z => by
    have h := inner_extend (hT t) z z
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast h)
  filter_upwards [Metric.continuousAt_iff'.mp (hbase v).continuousAt (ε / 3) (by positivity)]
    with t ht
  have h1 : dist (B.extend (T t) y) (B.extend (T t) (B.vec v)) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub, hnorm, ← dist_eq_norm]
    exact hv
  have h2 : dist (B.extend (T t₀) (B.vec v)) (B.extend (T t₀) y) < ε / 3 := by
    rw [dist_comm, dist_eq_norm, ← map_sub, hnorm, ← dist_eq_norm]
    exact hv
  calc dist (B.extend (T t) y) (B.extend (T t₀) y)
      ≤ dist (B.extend (T t) y) (B.extend (T t) (B.vec v)) +
        dist (B.extend (T t) (B.vec v)) (B.extend (T t₀) (B.vec v)) +
        dist (B.extend (T t₀) (B.vec v)) (B.extend (T t₀) y) := dist_triangle4 _ _ _ _
    _ < ε := by linarith

end PosForm

end PhysProof.GNS

end

noncomputable section

open scoped ComplexConjugate SchwartzMap

namespace PhysProof.GNS

abbrev Pt : Type := Fin 4 → ℝ

abbrev NTest (n : ℕ) : Type := 𝓢(Fin n → Pt, ℂ)

abbrev Word (ι : Type) : Type := Σ n : ℕ, Fin n → ι

def lorentzEquiv (Λ : RestrictedLorentzGroup) : Pt ≃L[ℝ] Pt :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := lorentzAction Λ⁻¹
      invFun := lorentzAction Λ
      map_add' := fun x y => Matrix.mulVec_add _ x y
      map_smul' := fun c x => Matrix.mulVec_smul _ c x
      left_inv := fun x => by
        show Λ.val.mulVec (Λ⁻¹.val.mulVec x) = x
        rw [Matrix.mulVec_mulVec, ← RestrictedLorentzGroup.mul_val, mul_inv_cancel,
          RestrictedLorentzGroup.one_val, Matrix.one_mulVec]
      right_inv := fun x => by
        show Λ⁻¹.val.mulVec (Λ.val.mulVec x) = x
        rw [Matrix.mulVec_mulVec, ← RestrictedLorentzGroup.mul_val, inv_mul_cancel,
          RestrictedLorentzGroup.one_val, Matrix.one_mulVec] }

theorem lorentzEquiv_apply (Λ : RestrictedLorentzGroup) (x : Pt) :
    lorentzEquiv Λ x = lorentzAction Λ⁻¹ x := rfl

def actPt (g : PoincareCover) (x : Pt) : Pt := lorentzEquiv (sl2c_to_lorentz g.2) (x - g.1)

def act (g : PoincareCover) (n : ℕ) : NTest n →L[ℂ] NTest n :=
  SchwartzMap.compSubConstCLM ℂ (fun _ => g.1) ∘L
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.piCongrRight fun _ => lorentzEquiv (sl2c_to_lorentz g.2))

theorem act_apply (g : PoincareCover) {n : ℕ} (f : NTest n) (x : Fin n → Pt) :
    act g n f x = f fun i => actPt g (x i) := rfl

def Spacelike (x y : Pt) : Prop := 0 < lorentzInner (x - y) (x - y)

variable {ι : Type}

def revWord {n : ℕ} (α : Fin n → ι) : Fin n → ι := fun i => α (Fin.rev i)

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure WightmanData (ι : Type) [Fintype ι] [DecidableEq ι] where
  W : (n : ℕ) → (Fin n → ι) → NTest n →L[ℂ] ℂ
  spin : SL2C → Matrix ι ι ℂ
  spin_one : spin 1 = 1
  spin_mul : ∀ A B, spin (A * B) = spin B * spin A
  spin_real : ∀ A i j, conj (spin A i j) = spin A i j
  normalized : ∀ (α : Fin 0 → ι) (f : NTest 0), W 0 α f = f 0
  covariant : ∀ (n : ℕ) (α : Fin n → ι) (g : PoincareCover) (f : NTest n),
    W n α f = ∑ β : Fin n → ι, (∏ i, spin g.2 (α i) (β i)) * W n β (act g n f)
  hermitian : ∀ (n : ℕ) (α : Fin n → ι) (f : NTest n),
    conj (W n α f) = W n (revWord α) f.borchersConj
  positive : ∀ (N : ℕ) (F : (n : ℕ) → (Fin n → ι) → NTest n),
    0 ≤ (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ∑ α : Fin j → ι, ∑ β : Fin k → ι,
      W (j + k) (Fin.append (revWord α) β) ((F j α).conjTensorProduct (F k β))).re
  locality : ∀ (n : ℕ) (α : Fin n → ι) (i : ℕ) (hi : i + 1 < n) (f g : NTest n),
    (∀ x, f x ≠ 0 → Spacelike (x ⟨i, by omega⟩) (x ⟨i + 1, hi⟩)) →
      (∀ x, g x = f fun k => x (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ k)) →
        W n α f = W n (fun k => α (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ k)) g

abbrev Borchers (ι : Type) [DecidableEq ι] : Type := Π₀ s : Word ι, NTest s.1

theorem append_eq_dite {X : Type*} {m n : ℕ} (a : Fin m → X) (b : Fin n → X)
    (i : Fin (m + n)) :
    Fin.append a b i = if h : i.1 < m then a ⟨i.1, h⟩ else b ⟨i.1 - m, by omega⟩ := by
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left, dite_eq_left (show (Fin.castAdd n i).1 < m from i.2)]
    rfl
  | right i =>
    rw [Fin.append_right, dite_eq_right (show ¬ (Fin.natAdd m i).1 < m by simp)]
    exact congrArg b (Fin.ext (by simp))

namespace WightmanData

variable [Fintype ι] [DecidableEq ι] (D : WightmanData ι)

theorem W_cast {n m : ℕ} (h : n = m) (α : Fin n → ι) (β : Fin m → ι)
    (hα : ∀ i, α i = β (Fin.cast h i)) (f : NTest n) (g : NTest m)
    (hf : ∀ x : Fin m → Pt, g x = f fun i => x (Fin.cast h i)) : D.W n α f = D.W m β g := by
  subst h
  have h1 : α = β := funext hα
  have h2 : g = f := SchwartzMap.ext hf
  rw [h1, h2]

def pairing (s t : Word ι) (f : NTest s.1) (g : NTest t.1) : ℂ :=
  D.W (s.1 + t.1) (Fin.append (revWord s.2) t.2) (f.conjTensorProduct g)

def pairRight (s : Word ι) (f : NTest s.1) : Borchers ι →ₗ[ℂ] ℂ :=
  DFinsupp.lsum ℂ fun t =>
    { toFun := D.pairing s t f
      map_add' := fun g h => by
        rw [pairing, SchwartzMap.conjTensorProduct_add_right, map_add]; rfl
      map_smul' := fun c g => by
        rw [pairing, SchwartzMap.conjTensorProduct_smul_right, map_smul]; rfl }

theorem pairRight_single (s t : Word ι) (f : NTest s.1) (g : NTest t.1) :
    D.pairRight s f (DFinsupp.single t g) = D.pairing s t f g :=
  by
  refine (DFinsupp.lsum_single (R := ℂ) (M := fun s : Word ι => NTest s.1) ℂ _ t g).trans ?_
  rfl

def pairLeft (s : Word ι) : NTest s.1 →+ (Borchers ι →ₗ[ℂ] ℂ) where
  toFun := D.pairRight s
  map_zero' := by
    refine DFinsupp.lhom_ext fun t g => ?_
    rw [pairRight_single, pairing, SchwartzMap.conjTensorProduct_zero_left, map_zero]
    rfl
  map_add' f h := by
    refine DFinsupp.lhom_ext fun t g => ?_
    rw [LinearMap.add_apply, pairRight_single, pairRight_single, pairRight_single, pairing,
      SchwartzMap.conjTensorProduct_add_left, map_add]
    rfl

theorem pairRight_smul (s : Word ι) (c : ℂ) (f : NTest s.1) :
    D.pairRight s (c • f) = conj c • D.pairRight s f := by
  refine DFinsupp.lhom_ext fun t g => ?_
  rw [LinearMap.smul_apply, pairRight_single, pairRight_single, pairing,
    SchwartzMap.conjTensorProduct_smul_left, map_smul]
  rfl

def sesq : Borchers ι →ₗ⋆[ℂ] Borchers ι →ₗ[ℂ] ℂ where
  toFun := DFinsupp.sumAddHom D.pairLeft
  map_add' := map_add _
  map_smul' c x := by
    induction x using DFinsupp.induction with
    | h0 => rw [smul_zero, map_zero, smul_zero]
    | ha s f x _ _ ih =>
      rw [smul_add, map_add, map_add, ih, smul_add, ← DFinsupp.single_smul,
        DFinsupp.sumAddHom_single, DFinsupp.sumAddHom_single]
      exact congrArg (· + _) (D.pairRight_smul s c f)

theorem sesq_single (s t : Word ι) (f : NTest s.1) (g : NTest t.1) :
    D.sesq (DFinsupp.single s f) (DFinsupp.single t g) = D.pairing s t f g := by
  show DFinsupp.sumAddHom D.pairLeft (DFinsupp.single s f) _ = _
  rw [DFinsupp.sumAddHom_single]
  exact D.pairRight_single s t f g

end WightmanData

theorem borchers_induction₂ [DecidableEq ι] {P : Borchers ι → Borchers ι → Prop}
    (zero_left : ∀ y, P 0 y) (zero_right : ∀ x, P x 0)
    (add_left : ∀ x x' y, P x y → P x' y → P (x + x') y)
    (add_right : ∀ x y y', P x y → P x y' → P x (y + y'))
    (single : ∀ (s t : Word ι) (f : NTest s.1) (g : NTest t.1),
      P (DFinsupp.single s f) (DFinsupp.single t g)) (x y : Borchers ι) : P x y := by
  induction x using DFinsupp.induction with
  | h0 => exact zero_left y
  | ha s f x _ _ ih =>
    refine add_left _ _ _ ?_ ih
    clear ih
    induction y using DFinsupp.induction with
    | h0 => exact zero_right _
    | ha t g y _ _ ih => exact add_right _ _ _ (single s t f g) ih

namespace WightmanData

variable [Fintype ι] [DecidableEq ι] (D : WightmanData ι)

theorem pairing_symm (s t : Word ι) (f : NTest s.1) (g : NTest t.1) :
    conj (D.pairing t s g f) = D.pairing s t f g := by
  rw [pairing, D.hermitian, pairing]
  refine D.W_cast (Nat.add_comm _ _) _ _ (fun i => ?_) _ _ fun x => ?_
  · simp only [revWord, append_eq_dite, Fin.val_rev, Fin.val_cast]
    split_ifs <;> first | omega | (refine congrArg _ (Fin.ext ?_); simp only [Fin.val_rev]; omega)
  · simp only [SchwartzMap.conjTensorProduct_apply, SchwartzMap.borchersConj_apply, map_mul,
      Complex.conj_conj]
    rw [mul_comm]
    congr 3 <;> funext j <;> refine congrArg x (Fin.ext ?_) <;>
      simp only [Fin.val_rev, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd] <;> omega

theorem sesq_symm (x y : Borchers ι) : conj (D.sesq y x) = D.sesq x y := by
  refine borchers_induction₂ (P := fun x y => conj (D.sesq y x) = D.sesq x y) ?_ ?_ ?_ ?_ ?_ x y
  · intro y; simp only [map_zero, LinearMap.zero_apply]
  · intro x; simp only [map_zero, LinearMap.zero_apply]
  · intro x x' y h h'; simp only [map_add, LinearMap.add_apply, h, h']
  · intro x y y' h h'; simp only [map_add, LinearMap.add_apply, h, h']
  · intro s t f g; rw [sesq_single, sesq_single, pairing_symm]

open Classical in
theorem sesq_eq_sum (x y : Borchers ι) (S : Finset (Word ι)) (hx : x.support ⊆ S)
    (hy : y.support ⊆ S) :
    D.sesq x y = ∑ s ∈ S, ∑ t ∈ S, D.pairing s t (x s) (y t) := by
  have hx' : x = ∑ s ∈ S, DFinsupp.single s (x s) := by
    refine (DFinsupp.sum_single (f := x)).symm.trans ?_
    exact Finset.sum_subset hx fun s _ hs => by
      rw [DFinsupp.notMem_support_iff.mp hs, DFinsupp.single_zero]
  have hy' : y = ∑ s ∈ S, DFinsupp.single s (y s) := by
    refine (DFinsupp.sum_single (f := y)).symm.trans ?_
    exact Finset.sum_subset hy fun s _ hs => by
      rw [DFinsupp.notMem_support_iff.mp hs, DFinsupp.single_zero]
  conv_lhs => rw [hx', hy']
  simp only [map_sum, LinearMap.sum_apply, sesq_single]
  exact Finset.sum_comm

theorem sesq_nonneg (x : Borchers ι) : 0 ≤ (D.sesq x x).re := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, ∀ s ∈ x.support, s.1 < N := by
    refine ⟨x.support.sup (fun s => s.1) + 1, fun s hs => Nat.lt_succ_of_le ?_⟩
    exact Finset.le_sup (f := fun s : Word ι => s.1) hs
  have hsub : x.support ⊆ (Finset.range N).sigma fun n => (Finset.univ : Finset (Fin n → ι)) :=
    fun s hs => Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (hN s hs), Finset.mem_univ _⟩
  rw [D.sesq_eq_sum x x _ hsub hsub]
  refine (D.positive N fun n α => x ⟨n, α⟩).trans_eq ?_
  refine congrArg Complex.re ?_
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_sigma]
  rfl

def posForm : PosForm (Borchers ι) := ⟨D.sesq, D.sesq_symm, D.sesq_nonneg⟩

end WightmanData

end PhysProof.GNS

end

noncomputable section

open scoped ComplexConjugate SchwartzMap

namespace PhysProof.GNS

variable {ι : Type} [DecidableEq ι]

abbrev consWord (i : ι) (s : Word ι) : Word ι := ⟨s.1 + 1, Fin.cons i s.2⟩

def fieldOp (i : ι) (f : 𝓢(Pt, ℂ)) : Borchers ι →ₗ[ℂ] Borchers ι :=
  DFinsupp.lsum ℂ fun s => DFinsupp.lsingle (consWord i s) ∘ₗ
    (SchwartzMap.prependFieldCLMRight f).toLinearMap

theorem fieldOp_single (i : ι) (f : 𝓢(Pt, ℂ)) (s : Word ι) (h : NTest s.1) :
    fieldOp i f (DFinsupp.single s h) = DFinsupp.single (consWord i s) (f.prependField h) :=
  by
  refine (DFinsupp.lsum_single (R := ℂ) (M := fun s : Word ι => NTest s.1) ℂ _ s h).trans ?_
  rfl

def vacuumTest : NTest 0 := SchwartzMap.productTensor (E := Pt) (n := 0) Fin.elim0

theorem vacuumTest_apply (x : Fin 0 → Pt) : vacuumTest x = 1 := rfl

abbrev emptyWord : Word ι := ⟨0, Fin.elim0⟩

def vacuumB : Borchers ι := DFinsupp.single emptyWord vacuumTest

namespace WightmanData

variable [Fintype ι] (D : WightmanData ι)

theorem fieldOp_adjointable (i : ι) (f : 𝓢(Pt, ℂ)) :
    D.posForm.Adjointable (fieldOp i f) (fieldOp i f.conj) := by
  intro x y
  refine borchers_induction₂ (P := fun x y =>
    D.sesq (fieldOp i f x) y = D.sesq x (fieldOp i f.conj y)) ?_ ?_ ?_ ?_ ?_ x y
  · intro y; simp only [map_zero, LinearMap.zero_apply]
  · intro x; simp only [map_zero]
  · intro x x' y h h'; simp only [map_add, LinearMap.add_apply, h, h']
  · intro x y y' h h'; simp only [map_add, h, h']
  · rintro ⟨m, α⟩ ⟨n, β⟩ a b
    rw [fieldOp_single, fieldOp_single, sesq_single, sesq_single, pairing, pairing]
    refine D.W_cast (by show m + 1 + n = m + (n + 1); omega) _ _ (fun k => ?_) _ _
      fun x => ?_
    · have hk0 : k.1 < m + 1 + n := k.2
      simp only [consWord, revWord, append_eq_dite, Fin.val_cast]
      rcases lt_trichotomy k.1 m with hk | hk | hk
      · rw [dite_eq_left (by omega), dite_eq_left hk]
        have h1 : Fin.rev (⟨k.1, by omega⟩ : Fin (m + 1)) =
            Fin.succ (Fin.rev (⟨k.1, hk⟩ : Fin m)) := by
          apply Fin.ext; simp only [Fin.val_rev, Fin.val_succ]; omega
        rw [h1, Fin.cons_succ]
      · rw [dite_eq_left (by omega), dite_eq_right (by omega)]
        have h1 : Fin.rev (⟨k.1, by omega⟩ : Fin (m + 1)) = 0 := by
          apply Fin.ext; simp only [Fin.val_rev, Fin.val_zero]; omega
        have h2 : (⟨k.1 - m, by omega⟩ : Fin (n + 1)) = 0 := by
          apply Fin.ext; simp only [Fin.val_zero]; omega
        rw [h1, h2, Fin.cons_zero, Fin.cons_zero]
      · rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        have h1 : (⟨k.1 - m, by omega⟩ : Fin (n + 1)) =
            Fin.succ ⟨k.1 - (m + 1), by omega⟩ := by
          apply Fin.ext; simp only [Fin.val_succ]; omega
        rw [h1, Fin.cons_succ]
    · simp only [SchwartzMap.conjTensorProduct_apply, SchwartzMap.prependField_apply,
        SchwartzMap.conj_apply, map_mul]
      rw [mul_left_comm, mul_assoc]
      refine congrArg₂ (· * ·) (congrArg (fun z => conj (f (x z))) (Fin.ext ?_))
        (congrArg₂ (fun u v => conj (a u) * b v) (funext fun j => congrArg x (Fin.ext ?_))
          (funext fun j => congrArg x (Fin.ext ?_)))
      · show m + 0 = m + 1 - (0 + 1)
        omega
      · show m - (j.1 + 1) = m + 1 - (j.1 + 1 + 1)
        omega
      · show m + (j.1 + 1) = m + 1 + j.1
        omega

end WightmanData

end PhysProof.GNS

end

noncomputable section

open scoped ComplexConjugate SchwartzMap

namespace PhysProof.GNS

theorem actPt_mul (g h : PoincareCover) (x : Pt) :
    actPt (g * h) x = actPt h (actPt g x) := by
  obtain ⟨a, A⟩ := g
  obtain ⟨b, B⟩ := h
  show lorentzEquiv (sl2c_to_lorentz (A * B)) (x - (a + lorentzAction (sl2c_to_lorentz A) b)) =
    lorentzEquiv (sl2c_to_lorentz B) (lorentzEquiv (sl2c_to_lorentz A) (x - a) - b)
  have h1 : lorentzEquiv (sl2c_to_lorentz A) (lorentzAction (sl2c_to_lorentz A) b) = b :=
    (lorentzEquiv (sl2c_to_lorentz A)).apply_symm_apply b
  have h2 : ∀ y, lorentzEquiv (sl2c_to_lorentz (A * B)) y =
      lorentzEquiv (sl2c_to_lorentz B) (lorentzEquiv (sl2c_to_lorentz A) y) := by
    intro y
    simp only [lorentzEquiv_apply, lorentzAction]
    rw [map_mul, mul_inv_rev, RestrictedLorentzGroup.mul_val, Matrix.mulVec_mulVec]
  rw [h2]
  congr 1
  conv_rhs => rw [← h1]
  rw [← map_sub, sub_sub]

theorem actPt_one (x : Pt) : actPt 1 x = x := by
  show lorentzAction (sl2c_to_lorentz 1)⁻¹ (x - 0) = x
  rw [map_one, inv_one, sub_zero, lorentzAction, RestrictedLorentzGroup.one_val,
    Matrix.one_mulVec]

theorem act_mul (g h : PoincareCover) {n : ℕ} (f : NTest n) :
    act (g * h) n f = act g n (act h n f) :=
  SchwartzMap.ext fun x => by
    simp only [act_apply, actPt_mul]

theorem act_one {n : ℕ} (f : NTest n) : act 1 n f = f :=
  SchwartzMap.ext fun x => by
    simp only [act_apply, actPt_one]

variable {ι : Type} [DecidableEq ι] [Fintype ι]

namespace WightmanData

variable (D : WightmanData ι)

def spinWord (A : SL2C) {n : ℕ} (α β : Fin n → ι) : ℂ := ∏ i, D.spin A (α i) (β i)

theorem spinWord_real (A : SL2C) {n : ℕ} (α β : Fin n → ι) :
    conj (D.spinWord A α β) = D.spinWord A α β := by
  rw [spinWord, map_prod]
  exact Finset.prod_congr rfl fun i _ => D.spin_real A _ _

theorem spinWord_mul (A B : SL2C) {n : ℕ} (α γ : Fin n → ι) :
    D.spinWord (A * B) α γ = ∑ β : Fin n → ι, D.spinWord B α β * D.spinWord A β γ := by
  simp only [spinWord, D.spin_mul, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem spinWord_one {n : ℕ} (α β : Fin n → ι) :
    D.spinWord 1 α β = if α = β then 1 else 0 := by
  rw [spinWord, D.spin_one]
  split_ifs with h
  · subst h
    exact Finset.prod_eq_one fun i _ => Matrix.one_apply_eq _
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

def actB (g : PoincareCover) : Borchers ι →ₗ[ℂ] Borchers ι :=
  DFinsupp.lsum ℂ fun s => ∑ β : Fin s.1 → ι, D.spinWord g.2 s.2 β •
    (DFinsupp.lsingle (R := ℂ) (M := fun s : Word ι => NTest s.1) (⟨s.1, β⟩ : Word ι) ∘ₗ
      (act g s.1).toLinearMap)

theorem actB_single (g : PoincareCover) {n : ℕ} (α : Fin n → ι) (f : NTest n) :
    D.actB g (DFinsupp.single (⟨n, α⟩ : Word ι) f) =
      ∑ β : Fin n → ι, D.spinWord g.2 α β •
        (DFinsupp.single (⟨n, β⟩ : Word ι) (act g n f) : Borchers ι) := by
  refine (DFinsupp.lsum_single (R := ℂ) (M := fun s : Word ι => NTest s.1) ℂ _ (⟨n, α⟩ : Word ι) f).trans ?_
  show (∑ β : Fin n → ι, _ : NTest n →ₗ[ℂ] Borchers ι) f = _
  rw [LinearMap.sum_apply]
  rfl

theorem actB_mul (g h : PoincareCover) : D.actB (g * h) = D.actB g ∘ₗ D.actB h := by
  refine DFinsupp.lhom_ext ?_
  rintro ⟨n, α⟩ f
  rw [LinearMap.comp_apply, actB_single, actB_single, map_sum]
  simp only [map_smul, actB_single, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [← Finset.sum_smul, ← act_mul]
  exact congrArg (· • _) (D.spinWord_mul g.2 h.2 α γ)

theorem actB_one : D.actB 1 = LinearMap.id := by
  refine DFinsupp.lhom_ext ?_
  rintro ⟨n, α⟩ f
  rw [actB_single, act_one]
  show ∑ β : Fin n → ι, D.spinWord 1 α β • _ = _
  simp only [spinWord_one, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  rfl

theorem spinWord_append (A : SL2C) {m n : ℕ} (α β : Fin m → ι) (γ δ : Fin n → ι) :
    D.spinWord A (Fin.append (revWord α) γ) (Fin.append (revWord β) δ) =
      D.spinWord A α β * D.spinWord A γ δ := by
  rw [spinWord, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  congr 1
  exact Equiv.prod_comp Fin.revPerm fun i => D.spin A (α i) (β i)

theorem act_conjTensorProduct (g : PoincareCover) {m n : ℕ} (f : NTest m) (h : NTest n) :
    act g (m + n) (f.conjTensorProduct h) = (act g m f).conjTensorProduct (act g n h) :=
  SchwartzMap.ext fun _ => rfl

def appendRevEquiv (ι : Type) (m n : ℕ) : (Fin m → ι) × (Fin n → ι) ≃ (Fin (m + n) → ι) :=
  ((Equiv.arrowCongr Fin.revPerm (Equiv.refl ι)).prodCongr (Equiv.refl _)).trans
    (Fin.appendEquiv m n)

omit [DecidableEq ι] [Fintype ι] in
theorem appendRevEquiv_apply (m n : ℕ) (p : (Fin m → ι) × (Fin n → ι)) :
    appendRevEquiv ι m n p = Fin.append (revWord p.1) p.2 := rfl

theorem actB_isometric (g : PoincareCover) : D.posForm.Isometric (D.actB g) := by
  intro x y
  refine borchers_induction₂ (P := fun x y =>
    D.sesq (D.actB g x) (D.actB g y) = D.sesq x y) ?_ ?_ ?_ ?_ ?_ x y
  · intro y; simp only [map_zero, LinearMap.zero_apply]
  · intro x; simp only [map_zero]
  · intro x x' y h h'; simp only [map_add, LinearMap.add_apply, h, h']
  · intro x y y' h h'; simp only [map_add, h, h']
  · rintro ⟨m, α⟩ ⟨n, γ⟩ f h
    rw [sesq_single, pairing, D.covariant _ _ g, actB_single, actB_single]
    simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
      map_smul, sesq_single, spinWord_real, smul_eq_mul, Finset.mul_sum]
    rw [← (appendRevEquiv ι m n).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun δ _ => ?_
    rw [appendRevEquiv_apply, act_conjTensorProduct]
    show _ = D.spinWord g.2 (Fin.append (revWord α) γ) (Fin.append (revWord β) δ) * _
    rw [spinWord_append]
    show _ * (_ * D.pairing ⟨m, β⟩ ⟨n, δ⟩ _ _) = _ * D.pairing ⟨m, β⟩ ⟨n, δ⟩ _ _
    ring

theorem actB_vacuum (g : PoincareCover) : D.actB g vacuumB = vacuumB := by
  rw [vacuumB, actB_single, Fintype.sum_unique]
  have h1 : D.spinWord g.2 (Fin.elim0 : Fin 0 → ι) default = 1 := Finset.prod_empty
  rw [h1, one_smul, Subsingleton.elim (default : Fin 0 → ι) Fin.elim0]
  exact congrArg _ (SchwartzMap.ext fun x => by
    rw [act_apply, vacuumTest_apply, vacuumTest_apply])

end WightmanData

def actOne (g : PoincareCover) : 𝓢(Pt, ℂ) →L[ℂ] 𝓢(Pt, ℂ) :=
  SchwartzMap.compSubConstCLM ℂ g.1 ∘L
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (lorentzEquiv (sl2c_to_lorentz g.2))

theorem actOne_apply (g : PoincareCover) (f : 𝓢(Pt, ℂ)) (x : Pt) :
    actOne g f x = f (actPt g x) := rfl

theorem act_prependField (g : PoincareCover) {n : ℕ} (f : 𝓢(Pt, ℂ)) (h : NTest n) :
    act g (n + 1) (f.prependField h) = (actOne g f).prependField (act g n h) :=
  SchwartzMap.ext fun _ => rfl

namespace WightmanData

variable (D : WightmanData ι)

theorem actB_fieldOp (g : PoincareCover) (i : ι) (f : 𝓢(Pt, ℂ)) (x : Borchers ι) :
    D.actB g (fieldOp i f x) =
      ∑ j, D.spin g.2 i j • fieldOp j (actOne g f) (D.actB g x) := by
  induction x using DFinsupp.induction with
  | h0 => simp only [map_zero, smul_zero, Finset.sum_const_zero]
  | ha s h x _ _ ih =>
    simp only [map_add, smul_add, Finset.sum_add_distrib, ih]
    congr 1
    obtain ⟨n, α⟩ := s
    rw [fieldOp_single, actB_single, actB_single]
    simp only [map_sum, map_smul, fieldOp_single, Finset.smul_sum, smul_smul]
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ι).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => ?_
    rw [act_prependField]
    refine congrArg (· • _) ?_
    show ∏ k, D.spin g.2 ((Fin.cons i α : Fin (n + 1) → ι) k) ((Fin.cons j β : Fin (n + 1) → ι) k) = _
    rw [Fin.prod_univ_succ]
    rfl

theorem locality_vec (i j : ι) (f h : 𝓢(Pt, ℂ))
    (hfh : ∀ x y, f x ≠ 0 → h y ≠ 0 → Spacelike x y) (x : Borchers ι) :
    D.posForm.vec (fieldOp i f (fieldOp j h x)) = D.posForm.vec (fieldOp j h (fieldOp i f x)) := by
  refine D.posForm.vec_congr fun z => ?_
  refine borchers_induction₂ (P := fun z x =>
    D.sesq z (fieldOp i f (fieldOp j h x)) = D.sesq z (fieldOp j h (fieldOp i f x)))
      ?_ ?_ ?_ ?_ ?_ z x
  · intro y; simp only [map_zero, LinearMap.zero_apply]
  · intro x; simp only [map_zero]
  · intro x x' y h h'; simp only [map_add, LinearMap.add_apply, h, h']
  · intro x y y' h h'; simp only [map_add, h, h']
  · rintro ⟨m, α⟩ ⟨n, β⟩ a b
    rw [fieldOp_single, fieldOp_single, fieldOp_single, fieldOp_single, sesq_single, sesq_single,
      pairing, pairing]
    have hsw : ∀ (X : Type) (u : Fin m → X) (p q : X) (v : Fin n → X) (k : Fin (m + (n + 2))),
        Fin.append u (Fin.cons p (Fin.cons q v) : Fin (n + 2) → X)
          (Equiv.swap ⟨m, by omega⟩ ⟨m + 1, by omega⟩ k) =
        Fin.append u (Fin.cons q (Fin.cons p v) : Fin (n + 2) → X) k := by
      intro X u p q v k
      by_cases h1 : k = ⟨m, by omega⟩
      · subst h1
        rw [Equiv.swap_apply_left, append_eq_dite, append_eq_dite, dite_eq_right (by simp),
          dite_eq_right (by simp)]
        have e1 : (⟨m + 1 - m, by omega⟩ : Fin (n + 2)) = Fin.succ 0 := Fin.ext (by simp)
        have e2 : (⟨m - m, by omega⟩ : Fin (n + 2)) = 0 := Fin.ext (by simp)
        rw [e1, e2, Fin.cons_succ, Fin.cons_zero, Fin.cons_zero]
      · by_cases h2 : k = ⟨m + 1, by omega⟩
        · subst h2
          rw [Equiv.swap_apply_right, append_eq_dite, append_eq_dite, dite_eq_right (by simp),
            dite_eq_right (by simp)]
          have e1 : (⟨m + 1 - m, by omega⟩ : Fin (n + 2)) = Fin.succ 0 := Fin.ext (by simp)
          have e2 : (⟨m - m, by omega⟩ : Fin (n + 2)) = 0 := Fin.ext (by simp)
          rw [e1, e2, Fin.cons_succ, Fin.cons_zero, Fin.cons_zero]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, append_eq_dite, append_eq_dite]
          have h1' : k.1 ≠ m := fun h => h1 (Fin.ext h)
          have h2' : k.1 ≠ m + 1 := fun h => h2 (Fin.ext h)
          split_ifs with h3
          · rfl
          · have e : (⟨k.1 - m, by omega⟩ : Fin (n + 2)) =
                Fin.succ (Fin.succ ⟨k.1 - (m + 2), by omega⟩) := by
              apply Fin.ext; simp only [Fin.val_succ]; omega
            rw [e, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]
    rw [D.locality (m + (n + 2)) _ m (by omega) _
      (a.conjTensorProduct (h.prependField (f.prependField b))) ?_ ?_]
    · exact D.W_cast rfl _ _ (fun k => hsw ι _ i j β k) _ _ fun _ => rfl
    · intro x hx
      have h1 := right_ne_zero_of_mul hx
      have h2 := left_ne_zero_of_mul h1
      have h3 := left_ne_zero_of_mul (right_ne_zero_of_mul h1)
      exact hfh _ _ h2 h3
    · intro x
      have hx : (fun k => x (Equiv.swap ⟨m, by omega⟩ ⟨m + 1, by omega⟩ k)) =
          Fin.append (splitFirst m (n + 2) x) (Fin.cons (x (Fin.natAdd m 1))
            (Fin.cons (x (Fin.natAdd m 0)) fun k => x (Fin.natAdd m (Fin.succ (Fin.succ k))))) := by
        funext k
        have hx0 : x = Fin.append (splitFirst m (n + 2) x) (Fin.cons (x (Fin.natAdd m 0))
            (Fin.cons (x (Fin.natAdd m 1)) fun k => x (Fin.natAdd m (Fin.succ (Fin.succ k))))) := by
          funext l
          induction l using Fin.addCases with
          | left l => rw [Fin.append_left]; rfl
          | right l =>
            rw [Fin.append_right]
            refine Fin.cases rfl (fun l => ?_) l
            exact Fin.cases rfl (fun l => rfl) l
        conv_lhs => rw [hx0]
        exact hsw Pt _ _ _ _ k
      rw [hx]
      simp only [SchwartzMap.conjTensorProduct_apply, SchwartzMap.prependField_apply,
        splitFirst_fin_append, splitLast_fin_append, Fin.cons_zero, Fin.cons_succ]
      show _ * (h (x (Fin.natAdd m 0)) * (f (x (Fin.natAdd m 1)) * _)) = _
      rw [mul_left_comm (h _)]
      rfl

end WightmanData

end PhysProof.GNS

end

noncomputable section

open scoped SchwartzMap

namespace PhysProof.GNS

theorem functional_eq_zero (n : ℕ) (L : NTest n →L[ℂ] ℂ)
    (hL : ∀ fs : Fin n → 𝓢(Pt, ℂ), L (SchwartzMap.productTensor fs) = 0) : L = 0 := by
  have hprod : ∀ fs : Fin n → 𝓢(Pt, ℂ),
      GaussianField.complexProductTensor fs = SchwartzMap.productTensor fs := fun fs =>
    SchwartzMap.ext fun x => by
      rw [GaussianField.complexProductTensor_apply, SchwartzMap.productTensor_apply]
  obtain ⟨W, _, hW⟩ := GaussianField.schwartz_nuclear_extension 3 n 0
  exact (hW L fun fs => (congrArg L (hprod fs)).trans (hL fs)).trans
    (hW 0 fun _ => rfl).symm

theorem dense_productTensor (n : ℕ) :
    Dense (Submodule.span ℂ (Set.range
      (SchwartzMap.productTensor : (Fin n → 𝓢(Pt, ℂ)) → NTest n)) : Set (NTest n)) := by
  set M := Submodule.span ℂ (Set.range
    (SchwartzMap.productTensor : (Fin n → 𝓢(Pt, ℂ)) → NTest n))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.eq_top_iff']
  by_contra! hM
  obtain ⟨x, hx⟩ := hM
  have hconv : Convex ℝ (M.topologicalClosure : Set (NTest n)) :=
    (M.topologicalClosure.restrictScalars ℝ).convex
  obtain ⟨f, u, hleft, hright⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    hconv M.isClosed_topologicalClosure hx
  have hu : 0 < u := by
    have h := hleft 0 M.topologicalClosure.zero_mem
    rwa [map_zero, map_zero] at h
  have hzero : ∀ y ∈ M, f y = 0 := by
    intro y hy
    by_contra hne
    have h := hleft ((((u + 1 : ℝ) : ℂ) * (f y)⁻¹) • y)
      (M.topologicalClosure.smul_mem _ (subset_closure hy))
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hne, mul_one] at h
    have h2 : ((u + 1 : ℝ) : ℂ).re = u + 1 := Complex.ofReal_re _
    have h3 : u + 1 < u := h2 ▸ h
    linarith
  have hf : f = 0 := functional_eq_zero n f fun fs => hzero _ (Submodule.subset_span ⟨fs, rfl⟩)
  rw [hf] at hright
  have h : u < 0 := by simpa using hright
  linarith

theorem separable_ntest (n : ℕ) : TopologicalSpace.SeparableSpace (NTest n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hs : Function.Surjective fun c : ℂ =>
        c • (SchwartzMap.productTensor (E := Pt) (n := 0) Fin.elim0 : NTest 0) := by
      refine fun f => ⟨f Fin.elim0, SchwartzMap.ext fun x => ?_⟩
      rw [Subsingleton.elim x Fin.elim0]
      exact mul_one _
    exact hs.denseRange.separableSpace (continuous_id.smul continuous_const)
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have : Nontrivial (Fin n → Pt) := inferInstance
    exact separable_complex

end PhysProof.GNS

end
