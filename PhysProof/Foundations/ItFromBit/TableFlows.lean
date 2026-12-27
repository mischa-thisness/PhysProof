import PhysProof.Foundations.ItFromBit.ReversibleFlows
import PhysProof.Foundations.ItFromBit.OnlyThree
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.RingTheory.SimpleModule.Basic

/-! From flows to coupled balls — Flows keeping a closed set of chance tables, products included, have generators as OnlyThree needs. In odd dimension, skew maps with no common invariant subspace generate all linear maps as an algebra. -/

namespace PhysProof.ItFromBit

attribute [local simp] FourForm.swap_apply

open Finset NormedSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

def tens : Row n →ₗ[ℝ] Row n →ₗ[ℝ] Table n :=
  LinearMap.mk₂ ℝ (fun ξ η p => ξ p.1 * η p.2) (by intros; ext; simp [add_mul])
    (by intros; ext; simp [mul_assoc]) (by intros; ext; simp [mul_add])
    (by intros; ext; simp [mul_left_comm])

omit [Fintype n] [DecidableEq n] in
@[local simp]
theorem tens_apply (ξ η : Row n) (p : Option n × Option n) : tens ξ η p = ξ p.1 * η p.2 := rfl

noncomputable def ev : Row n →ₗ[ℝ] Row n →ₗ[ℝ] (Table n →L[ℝ] ℝ) :=
  LinearMap.mk₂ ℝ (fun ξ η => ∑ p : Option n × Option n, (ξ p.1 * η p.2) •
      (ContinuousLinearMap.proj p : Table n →L[ℝ] ℝ))
    (by intros; simp [add_mul, add_smul, sum_add_distrib])
    (by intros; simp [mul_assoc, smul_sum, mul_smul])
    (by intros; simp [mul_add, add_smul, sum_add_distrib])
    (by intros; simp [mul_left_comm, smul_sum, mul_smul])

omit [DecidableEq n] in
theorem ev_apply (ξ η : Row n) (w : Table n) :
    ev ξ η w = ∑ p : Option n × Option n, ξ p.1 * η p.2 * w p := by
  simp [ev]

noncomputable def dot (ξ ζ : Row n) : ℝ := ∑ o, ξ o * ζ o

omit [DecidableEq n] in
theorem ev_tens (ξ η ζ θ : Row n) : ev ξ η (tens ζ θ) = dot ξ ζ * dot η θ := by
  rw [ev_apply, dot, dot, Fintype.sum_prod_type, sum_mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [tens_apply]; ring

omit [DecidableEq n] in
theorem dot_state (a b : ℝ) (u x : EuclideanSpace ℝ n) :
    dot (a • one + hat u) (b • one + hat x) = a * b + inner ℝ u x := by
  rw [dot, Fintype.sum_option, PiLp.inner_apply]
  congr 1
  · simp [one, hat]
  · exact sum_congr rfl fun i _ => by simp [one, hat, mul_comm]

noncomputable def form (X : Table n →L[ℝ] Table n) : FourForm n :=
  LinearMap.mk₂ ℝ (fun ξ η => LinearMap.mk₂ ℝ (fun ζ θ => ev ξ η (X (tens ζ θ)))
      (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp))
    (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp)

@[local simp]
theorem form_apply (X : Table n →L[ℝ] Table n) (ξ η ζ θ : Row n) :
    form X ξ η ζ θ = ev ξ η (X (tens ζ θ)) := rfl

theorem table_eq (w : Table n) : w = ev one one w • tens one one +
    ∑ i, ev (hat (axis i)) one w • tens (hat (axis i)) one +
    ∑ j, ev one (hat (axis j)) w • tens one (hat (axis j)) +
    ∑ i, ∑ j, ev (hat (axis i)) (hat (axis j)) w • tens (hat (axis i)) (hat (axis j)) := by
  have h : ∀ ξ η : Row n, ev ξ η w = ∑ a, ∑ b, ξ a * η b * w (a, b) := fun ξ η => by
    rw [ev_apply, Fintype.sum_prod_type]
  ext ⟨a, b⟩
  simp only [h, Fintype.sum_option, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, tens_apply,
    smul_eq_mul]
  cases a <;> cases b <;> simp [one, hat, Finset.sum_ite_eq, PiLp.single_apply]

theorem form_mul (X Y : Table n →L[ℝ] Table n) (ξ η ζ θ : Row n) :
    form (X * Y) ξ η ζ θ = thenAt (form X) (form Y) ξ η ζ θ := by
  simp only [form_apply, thenAt, mul_apply_eq_comp]
  conv_lhs => rw [table_eq (Y (tens ζ θ))]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]
  simp only [mul_comm]

structure ChanceTables (K : Set (Table n)) : Prop where
  closed : IsClosed K
  product_mem : ∀ x y : EuclideanSpace ℝ n, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    tens (one + hat x) (one + hat y) ∈ K
  total : ∀ w ∈ K, ev one one w = 1
  chance : ∀ w ∈ K, ∀ u v : EuclideanSpace ℝ n, ‖u‖ = 1 → ‖v‖ = 1 →
    0 ≤ ev (one + hat u) (one + hat v) w

omit [DecidableEq n] in
theorem dot_state_one (u x : EuclideanSpace ℝ n) :
    dot (one + hat u) (one + hat x) = 1 + inner ℝ u x := by
  simpa using dot_state 1 1 u x

omit [DecidableEq n] in
theorem dot_self (x : EuclideanSpace ℝ n) (hx : ‖x‖ = 1) :
    dot (one + hat x) (one + hat x) = 2 := by
  rw [dot_state_one, real_inner_self_eq_norm_sq, hx]
  norm_num

omit [DecidableEq n] in
theorem dot_opposite (x : EuclideanSpace ℝ n) (hx : ‖x‖ = 1) :
    dot (one + hat (-x)) (one + hat x) = 0 := by
  rw [dot_state_one, inner_neg_left, real_inner_self_eq_norm_sq, hx]
  norm_num

namespace ChanceTables

variable {K : Set (Table n)}

omit [DecidableEq n] in
theorem hasDerivAt_ev (X : Table n →L[ℝ] Table n) (φ : Table n →L[ℝ] ℝ) (w : Table n) :
    HasDerivAt (fun t : ℝ => φ (exp (t • X) w)) (φ (X w)) 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  have h2 := ((φ.comp (ContinuousLinearMap.apply ℝ (Table n) w)).hasFDerivAt).comp_hasDerivAt
    (0 : ℝ) h
  simpa [Function.comp_def] using h2

omit [DecidableEq n] in
theorem curve (y z : EuclideanSpace ℝ n) (hy : ‖y‖ = 1) (hz : inner ℝ y z = 0) (t : ℝ) :
    ∃ v : EuclideanSpace ℝ n, ‖v‖ = 1 ∧ (one - hat y) + t • (2 : ℝ) • hat z +
      t ^ 2 • ‖z‖ ^ 2 • (one + hat y) = (1 + t ^ 2 * ‖z‖ ^ 2) • (one + hat v) := by
  set r := t ^ 2 * ‖z‖ ^ 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have h1 : (1 + r) ≠ 0 := by positivity
  refine ⟨(1 + r)⁻¹ • ((r - 1) • y + (2 * t) • z), ?_, ?_⟩
  · have h2 : ‖(r - 1) • y + (2 * t) • z‖ ^ 2 = (1 + r) ^ 2 := by
      rw [norm_add_sq_real, inner_smul_left, inner_smul_right, hz, norm_smul, norm_smul, hy,
        mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      simp only [mul_zero, add_zero, one_pow, mul_one]
      rw [hr]; ring
    have h3 : ‖(r - 1) • y + (2 * t) • z‖ = 1 + r := by
      rw [← abs_of_nonneg (by positivity : 0 ≤ 1 + r), ← Real.sqrt_sq_eq_abs, ← h2,
        Real.sqrt_sq (norm_nonneg _)]
    rw [norm_smul, h3, norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ h1]
  · rw [smul_add (1 + r) one, ← map_smul hat (1 + r), smul_smul (1 + r),
      mul_inv_cancel₀ h1, one_smul]
    simp only [map_add, map_smul]
    rw [hr]
    module

theorem keepsChances (hK : ChanceTables K) {X : Table n →L[ℝ] Table n} (hX : Keeps K X) :
    KeepsChances (form X) (form (X * X)) where
  total x y hx hy := by
    have hw := hK.product_mem x y hx.le hy.le
    have h1 := hasDerivAt_ev X (ev one one) (tens (one + hat x) (one + hat y))
    have h2 : (fun t : ℝ => ev one one (exp (t • X) (tens (one + hat x) (one + hat y)))) =
        fun _ => 1 := funext fun t => hK.total _ (hX t _ hw)
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const _ _)
  right u x y hu hx hy := by
    have hw := hK.product_mem x y hx.le hy.le
    have h := second_order_exp X (tens (one + hat x) (one + hat y))
      (ev (one + hat u) (one + hat (-y))) 0 0 (fun t => by
        simpa using hK.chance _ (hX t _ hw) u (-y) hu (by rwa [norm_neg])) (by
        rw [ev_tens, dot_opposite y hy]; ring)
    simpa [sub_eq_add_neg] using h.1
  left v x y hv hx hy := by
    have hw := hK.product_mem x y hx.le hy.le
    have h := second_order_exp X (tens (one + hat x) (one + hat y))
      (ev (one + hat (-x)) (one + hat v)) 0 0 (fun t => by
        simpa using hK.chance _ (hX t _ hw) (-x) v (by rwa [norm_neg]) hv) (by
        rw [ev_tens, dot_opposite x hx]; ring)
    simpa [sub_eq_add_neg] using h.1
  right₂ x y z hx hy hz := by
    have hw := hK.product_mem x y hx.le hy.le
    have h0 : ev (one + hat x) (one - hat y) (tens (one + hat x) (one + hat y)) = 0 := by
      rw [show (one - hat y : Row n) = one + hat (-y) by simp [sub_eq_add_neg], ev_tens,
        dot_opposite y hy]
      ring
    have h := (second_order_exp X (tens (one + hat x) (one + hat y))
      (ev (one + hat x) (one - hat y)) (ev (one + hat x) ((2 : ℝ) • hat z))
      (ev (one + hat x) (‖z‖ ^ 2 • (one + hat y))) (fun t => by
        obtain ⟨v, hv, e⟩ := curve y z hy hz t
        have h1 := congrArg (fun η => ev (one + hat x) η
          (exp (t • X) (tens (one + hat x) (one + hat y)))) e
        have h2 := mul_nonneg (by positivity : 0 ≤ 1 + t ^ 2 * ‖z‖ ^ 2)
          (hK.chance _ (hX t _ hw) x v hx hv)
        simp only [map_add, map_smul, LinearMap.add_apply, add_apply, smul_apply,
          smul_eq_mul] at h1 h2 ⊢
        linarith) h0).2
    have h1 : ev (one + hat x) (‖z‖ ^ 2 • (one + hat y)) (tens (one + hat x) (one + hat y)) =
        4 * ‖z‖ ^ 2 := by
      rw [map_smul, smul_apply, ev_tens, dot_self x hx, dot_self y hy,
        smul_eq_mul]
      ring
    rw [h1, map_smul, smul_apply, smul_eq_mul] at h
    exact h
  left₂ x y z hx hy hz := by
    have hw := hK.product_mem x y hx.le hy.le
    have h0 : ev (one - hat x) (one + hat y) (tens (one + hat x) (one + hat y)) = 0 := by
      rw [show (one - hat x : Row n) = one + hat (-x) by simp [sub_eq_add_neg], ev_tens,
        dot_opposite x hx]
      ring
    have h := (second_order_exp X (tens (one + hat x) (one + hat y))
      (ev (one - hat x) (one + hat y)) (ev ((2 : ℝ) • hat z) (one + hat y))
      (ev (‖z‖ ^ 2 • (one + hat x)) (one + hat y)) (fun t => by
        obtain ⟨v, hv, e⟩ := curve x z hx hz t
        have h1 := congrArg (fun ξ => ev ξ (one + hat y)
          (exp (t • X) (tens (one + hat x) (one + hat y)))) e
        have h2 := mul_nonneg (by positivity : 0 ≤ 1 + t ^ 2 * ‖z‖ ^ 2)
          (hK.chance _ (hX t _ hw) v y hv hy)
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, add_apply,
          smul_apply, smul_eq_mul] at h1 h2 ⊢
        linarith) h0).2
    have h1 : ev (‖z‖ ^ 2 • (one + hat x)) (one + hat y) (tens (one + hat x) (one + hat y)) =
        4 * ‖z‖ ^ 2 := by
      rw [map_smul, LinearMap.smul_apply, smul_apply, ev_tens, dot_self x hx, dot_self y hy,
        smul_eq_mul]
      ring
    rw [h1, map_smul, LinearMap.smul_apply, smul_apply, smul_eq_mul] at h
    exact h
  square := form_mul X X

def generators (K : Set (Table n)) : Set (FourForm n) := {q | ∃ X, Keeps K X ∧ form X = q}

theorem flowAlgebra (hK : ChanceTables K) : FlowAlgebra (generators K) where
  add := by
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
    exact ⟨X + Y, hX.add hK.closed hY, by ext; simp⟩
  smul := by
    rintro c _ ⟨X, hX, rfl⟩
    exact ⟨c • X, hX.smul c, by ext; simp⟩
  commutator := by
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
    refine ⟨_, ⟨X * Y - Y * X, hX.commutator hK.closed hY, rfl⟩, fun ξ η ζ θ => ?_⟩
    rw [← form_mul, ← form_mul]
    simp
  chances := by
    rintro _ ⟨X, hX, rfl⟩
    exact ⟨_, hK.keepsChances hX⟩

end ChanceTables

section Irreducible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem skew_ker_ne_bot (hodd : Odd (Module.finrank ℝ E)) (k : E →ₗ[ℝ] E)
    (hk : ∀ x y, inner ℝ (k x) y = -inner ℝ x (k y)) : LinearMap.ker k ≠ ⊥ := by
  intro h
  let b := stdOrthonormalBasis ℝ E
  have h1 : (LinearMap.toMatrix b.toBasis b.toBasis k).transpose =
      -LinearMap.toMatrix b.toBasis b.toBasis k := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    rw [real_inner_comm, hk]
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin, hodd.neg_one_pow,
    LinearMap.det_toMatrix] at h2
  have h3 : LinearMap.det k = 0 := by linarith
  exact (LinearMap.bot_lt_ker_of_det_eq_zero h3).ne' h

theorem adjoin_eq_top (hodd : Odd (Module.finrank ℝ E)) (S : Set (Module.End ℝ E))
    (hskew : ∀ A ∈ S, ∀ x y, inner ℝ (A x) y = -inner ℝ x (A y))
    (hirr : ∀ U : Submodule ℝ E, (∀ A ∈ S, ∀ x ∈ U, A x ∈ U) → U = ⊥ ∨ U = ⊤) :
    Algebra.adjoin ℝ S = ⊤ := by
  have hpos : 0 < Module.finrank ℝ E := hodd.pos
  have hnt : Nontrivial E := Module.finrank_pos_iff.1 hpos
  let R := Algebra.adjoin ℝ S
  have hsub : ∀ U : Submodule R E, U = ⊥ ∨ U = ⊤ := fun U => by
    have h := hirr (U.restrictScalars ℝ) fun A hA x hx =>
      U.smul_mem (⟨A, Algebra.subset_adjoin hA⟩ : R) hx
    refine h.imp (fun h => ?_) fun h => ?_
    · exact (Submodule.restrictScalars_eq_bot_iff ℝ R E).1 h
    · exact (Submodule.restrictScalars_eq_top_iff ℝ R E).1 h
  have hsimple : IsSimpleModule R E :=
    { toIsSimpleOrder := { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩, eq_bot_or_eq_top := hsub } }
  have hcomm : ∀ f : Module.End ℝ E, (∀ A ∈ S, ∀ x, f (A x) = A (f x)) →
      ∃ c : ℝ, ∀ x, f x = c • x := by
    intro f hf
    have hf' : ∀ A ∈ S, ∀ x, f.adjoint (A x) = A (f.adjoint x) := fun A hA x => by
      refine ext_inner_right ℝ fun y => ?_
      rw [LinearMap.adjoint_inner_left, hskew A hA, hskew A hA,
        LinearMap.adjoint_inner_left, hf A hA]
    have hsym : (f + f.adjoint).IsSymmetric := fun x y => by
      simp only [LinearMap.add_apply, inner_add_left, inner_add_right,
        LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
      ring
    obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, Module.End.HasEigenvalue (f + f.adjoint) μ :=
      ⟨_, hsym.hasEigenvalue_iSup_of_finiteDimensional⟩
    have h1 : Module.End.eigenspace (f + f.adjoint) μ = ⊤ := by
      refine (hirr _ fun A hA x hx => ?_).resolve_left hμ
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      rw [LinearMap.add_apply, hf A hA, hf' A hA, ← map_add, ← LinearMap.add_apply, hx, map_smul]
    have h2 : LinearMap.ker (f - f.adjoint) = ⊤ := by
      refine (hirr _ fun A hA x hx => ?_).resolve_left (skew_ker_ne_bot hodd _ fun x y => ?_)
      · rw [LinearMap.mem_ker] at hx ⊢
        rw [LinearMap.sub_apply, hf A hA, hf' A hA, ← map_sub, ← LinearMap.sub_apply, hx, map_zero]
      · simp only [LinearMap.sub_apply, inner_sub_left, inner_sub_right,
          LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
        ring
    refine ⟨μ / 2, fun x => ?_⟩
    have h3 : (f + f.adjoint) x = μ • x :=
      Module.End.mem_eigenspace_iff.1 (h1 ▸ Submodule.mem_top)
    have h4 : (f - f.adjoint) x = 0 := LinearMap.mem_ker.1 (h2 ▸ Submodule.mem_top)
    rw [LinearMap.sub_apply, sub_eq_zero] at h4
    rw [LinearMap.add_apply, ← h4, ← two_smul ℝ] at h3
    rw [div_eq_inv_mul, mul_smul, ← h3, smul_smul]
    norm_num
  rw [eq_top_iff]
  intro T _
  classical
  let b := Module.finBasis ℝ E
  let T' : Module.End (Module.End R E) E :=
    { toFun := T, map_add' := T.map_add, map_smul' := fun f x => by
        obtain ⟨c, hc⟩ := hcomm (f.restrictScalars ℝ) fun A hA x =>
          f.map_smul (⟨A, Algebra.subset_adjoin hA⟩ : R) x
        have hc' : ∀ x, f x = c • x := hc
        simp only [Module.End.smul_def, RingHom.id_apply, hc', map_smul] }
  obtain ⟨r, hr⟩ := jacobson_density T' (univ.image b)
  have : T = r := b.ext fun i => hr (b i) (mem_image_of_mem _ (mem_univ i))
  rw [this]
  exact r.property

end Irreducible

end PhysProof.ItFromBit
