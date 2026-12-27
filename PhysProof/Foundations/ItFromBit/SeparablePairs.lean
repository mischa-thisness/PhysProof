import PhysProof.Foundations.ItFromBit.QubitPairMotions

/-! Seven questions survive without interaction — One pair of 7-balls holding only mixtures of independent states can be read by parts and turned freely, but never interacts. No theory for all numbers of levels is built. -/

namespace PhysProof.ItFromBit

attribute [local simp] tens_apply form_apply dotWith_apply space_hat space_apply space_one

open Finset

variable {k : ℕ}

noncomputable def separable (k : ℕ) : StateSpace (Table (Fin k)) where
  states := convexHull ℝ {w | ∃ ω τ : (ball k).states, tens (stateRow ω) (stateRow τ) = w}
  convex := convex_convexHull ℝ _
  nonempty := by
    obtain ⟨o, ho⟩ := (ball k).nonempty
    exact ⟨_, subset_convexHull ℝ _ ⟨⟨o, ho⟩, ⟨o, ho⟩, rfl⟩⟩

theorem separable_induction {p : Table (Fin k) → Prop} (hp : Convex ℝ {w | p w})
    (h : ∀ ω τ : (ball k).states, p (tens (stateRow ω) (stateRow τ)))
    (ρ : (separable k).states) : p ρ :=
  convexHull_min (t := {w | p w}) (by rintro _ ⟨ω, τ, rfl⟩; exact h ω τ) hp ρ.2

theorem separable_eq {f g : Table (Fin k) →ₗ[ℝ] ℝ}
    (h : ∀ ω τ : (ball k).states, f (tens (stateRow ω) (stateRow τ)) =
      g (tens (stateRow ω) (stateRow τ))) (ρ : (separable k).states) :
    f (ρ : Table (Fin k)) = g (ρ : Table (Fin k)) :=
  separable_induction (p := fun w => f w = g w) (LinearMap.eqLocus f g).convex h ρ

noncomputable def rowOf (q : Question (ball k)) : Row (Fin k) := (exists_row q).choose

theorem rowOf_spec (q : Question (ball k)) (ω : (ball k).states) :
    q.yes ω = dot (rowOf q) (stateRow ω) := (exists_row q).choose_spec ω

theorem rowOf_eq [NeZero k] {q : Question (ball k)} {ξ : Row (Fin k)}
    (h : ∀ ω, q.yes ω = dot ξ (stateRow ω)) : rowOf q = ξ := by
  have h1 : ∀ ζ : Row (Fin k), dot (rowOf q) ζ = dot ξ ζ := by
    have := LinearMap.ext_on_range (f := (dotWith (rowOf q)).toLinearMap)
      (g := (dotWith ξ).toLinearMap) span_stateRow fun ω => by
        simp [← rowOf_spec, h]
    intro ζ
    simpa using LinearMap.congr_fun this ζ
  funext o
  have h2 := h1 (Pi.single o 1)
  simp only [dot, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at h2
  exact h2

noncomputable def separableBoth (q r : Question (ball k)) : Question (separable k) where
  yes ρ := ev (rowOf q) (rowOf r) ρ
  nonneg ρ := separable_induction (p := fun w => 0 ≤ ev (rowOf q) (rowOf r) w)
    (convex_halfSpace_ge (ev (rowOf q) (rowOf r)).toLinearMap.isLinear 0) (fun ω τ => by
      rw [ev_tens, ← rowOf_spec, ← rowOf_spec]
      exact mul_nonneg (q.nonneg ω) (r.nonneg τ)) ρ
  le_one ρ := separable_induction (p := fun w => ev (rowOf q) (rowOf r) w ≤ 1)
    (convex_halfSpace_le (ev (rowOf q) (rowOf r)).toLinearMap.isLinear 1) (fun ω τ => by
      rw [ev_tens, ← rowOf_spec, ← rowOf_spec]
      exact (mul_le_of_le_one_left (r.nonneg τ) (q.le_one ω)).trans (r.le_one τ)) ρ
  yes_mix ρ σ a b ha hb hab := by simp [StateSpace.mix]

theorem exists_given_part (f : Question (ball k) → Table (Fin k) →ₗ[ℝ] ℝ)
    (h : ∀ ω τ : (ball k).states, ∃ (c : ℝ) (ν : (ball k).states), 0 ≤ c ∧
      ∀ q, f q (tens (stateRow ω) (stateRow τ)) = c * q.yes ν) (ρ : (separable k).states) :
    ∃ (c : ℝ) (ν : (ball k).states), 0 ≤ c ∧ ∀ q, f q (ρ : Table (Fin k)) = c * q.yes ν := by
  refine separable_induction (p := fun w => ∃ (c : ℝ) (ν : (ball k).states), 0 ≤ c ∧
    ∀ q, f q w = c * q.yes ν) ?_ h ρ
  rintro w ⟨c, ν, hc, h1⟩ w' ⟨c', ν', hc', h2⟩ a b ha hb hab
  have hac := mul_nonneg ha hc
  have hbc := mul_nonneg hb hc'
  rcases (add_nonneg hac hbc).eq_or_lt with h0 | hpos
  · have e1 : a * c = 0 := by linarith
    have e2 : b * c' = 0 := by linarith
    refine ⟨0, ν, le_rfl, fun q => ?_⟩
    rw [map_add, map_smul, map_smul, h1, h2, smul_eq_mul, smul_eq_mul]
    linear_combination q.yes ν * e1 + q.yes ν' * e2
  · refine ⟨a * c + b * c', (ball k).mix ν ν' (a * c / (a * c + b * c'))
      (b * c' / (a * c + b * c')) (by positivity) (by positivity) (by field_simp), hpos.le,
      fun q => ?_⟩
    rw [map_add, map_smul, map_smul, h1, h2, q.yes_mix, smul_eq_mul, smul_eq_mul]
    field_simp

noncomputable def separablePair (k : ℕ) [NeZero k] :
    ReadByParts (ball k) (ball k) (separable k) where
  both := separableBoth
  prod ω τ := ⟨tens (stateRow ω) (stateRow τ), subset_convexHull ℝ _ ⟨ω, τ, rfl⟩⟩
  both_prod q r ω τ := by
    simp only [separableBoth]
    rw [ev_tens, ← rowOf_spec, ← rowOf_spec]
  both_always ρ := by
    simp only [separableBoth]
    rw [rowOf_eq ReadByParts.always_row]
    exact separable_induction (p := fun w => ev one one w = 1)
      (convex_hyperplane (ev one one).toLinearMap.isLinear 1) (fun ω τ => by
        rw [ev_tens, ← ReadByParts.always_row, ← ReadByParts.always_row]
        simp [Question.always]) ρ
  left_given ρ r := by
    obtain ⟨c, ν, -, h⟩ := exists_given_part (fun q => (ev (rowOf q) (rowOf r)).toLinearMap)
      (fun ω τ => ⟨r.yes τ, ω, r.nonneg τ, fun q => by
        change ev _ _ _ = _
        rw [ev_tens, ← rowOf_spec, ← rowOf_spec, mul_comm]⟩) ρ
    exact ⟨c, ν, h⟩
  right_given ρ q := by
    obtain ⟨c, ν, -, h⟩ := exists_given_part (fun r => (ev (rowOf q) (rowOf r)).toLinearMap)
      (fun ω τ => ⟨q.yes ω, τ, q.nonneg ω, fun r => by
        change ev _ _ _ = _
        rw [ev_tens, ← rowOf_spec, ← rowOf_spec]⟩) ρ
    exact ⟨c, ν, h⟩
  parts_suffice ρ ρ' h := by
    have ha : ∀ i : Fin k, rowOf (axisQuestion i) = (1 / 2 : ℝ) • (one + hat (axis i)) := fun i =>
      rowOf_eq fun ω => by
        rw [← ReadByParts.facing_row (axis i) (by simp)]
        simp [axisQuestion, ReadByParts.facing, inner_axis]
    have e1 := h (Question.always _) (Question.always _)
    have e2 := fun i => h (axisQuestion i) (Question.always _)
    have e3 := fun j => h (Question.always _) (axisQuestion j)
    have e4 := fun i j => h (axisQuestion i) (axisQuestion j)
    simp only [separableBoth, ha, rowOf_eq ReadByParts.always_row, map_smul, map_add,
      LinearMap.smul_apply, LinearMap.add_apply, smul_apply, add_apply, smul_eq_mul]
      at e1 e2 e3 e4
    have f2 : ∀ i, ev (hat (axis i)) one (ρ : Table (Fin k)) = ev (hat (axis i)) one ρ' :=
      fun i => by linarith [e2 i]
    have f3 : ∀ j, ev one (hat (axis j)) (ρ : Table (Fin k)) = ev one (hat (axis j)) ρ' :=
      fun j => by linarith [e3 j]
    have f4 : ∀ i j, ev (hat (axis i)) (hat (axis j)) (ρ : Table (Fin k)) =
        ev (hat (axis i)) (hat (axis j)) ρ' := fun i j => by linarith [e4 i j, f2 i, f3 j]
    refine Subtype.ext ?_
    rw [table_eq (ρ : Table (Fin k)), table_eq (ρ' : Table (Fin k))]
    simp only [e1, f2, f3, f4]

section Rotation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

noncomputable def linearMotion {S : StateSpace F} (L : ℝ → F →ₗ[ℝ] F)
    (hmem : ∀ t, ∀ x ∈ S.states, L t x ∈ S.states) (h0 : ∀ x, L 0 x = x)
    (hadd : ∀ s t x, L (s + t) x = L s (L t x)) (hc : ∀ x, Continuous fun t => L t x) :
    Motion S where
  flow t ω := ⟨L t ω, hmem t _ ω.2⟩
  flow_zero ω := Subtype.ext (h0 _)
  flow_add s t ω := Subtype.ext (hadd s t _)
  flow_mix t ω ω' a b ha hb hab := Subtype.ext (by simp [StateSpace.mix])
  continuous_yes q ω := by
    obtain ⟨A, hA⟩ := q.exists_affineMap
    simp only [hA]
    exact A.continuous_of_finiteDimensional.comp (hc _)

noncomputable def rotate (e f : E k) (t : ℝ) : E k →ₗ[ℝ] E k where
  toFun x := x + ((Real.cos t - 1) * inner ℝ e x - Real.sin t * inner ℝ f x) • e +
    ((Real.cos t - 1) * inner ℝ f x + Real.sin t * inner ℝ e x) • f
  map_add' x y := by simp only [inner_add_right]; module
  map_smul' c x := by simp only [inner_smul_right, RingHom.id_apply]; module

theorem rotate_apply (e f : E k) (t : ℝ) (x : E k) : rotate e f t x =
    x + ((Real.cos t - 1) * inner ℝ e x - Real.sin t * inner ℝ f x) • e +
      ((Real.cos t - 1) * inner ℝ f x + Real.sin t * inner ℝ e x) • f := rfl

variable {e f : E k} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 0)

include he hf hef

theorem inner_rotate (t : ℝ) (x : E k) :
    inner ℝ e (rotate e f t x) = Real.cos t * inner ℝ e x - Real.sin t * inner ℝ f x ∧
      inner ℝ f (rotate e f t x) = Real.cos t * inner ℝ f x + Real.sin t * inner ℝ e x := by
  have hfe : inner ℝ f e = 0 := by rw [real_inner_comm, hef]
  simp only [rotate_apply, inner_add_right, inner_smul_right, hef, hfe,
    real_inner_self_eq_norm_sq, he, hf]
  constructor <;> ring

theorem rotate_add (s t : ℝ) (x : E k) :
    rotate e f (s + t) x = rotate e f s (rotate e f t x) := by
  obtain ⟨h1, h2⟩ := inner_rotate he hf hef t x
  rw [rotate_apply e f s, h1, h2, rotate_apply, rotate_apply, Real.cos_add, Real.sin_add]
  module

theorem norm_rotate (t : ℝ) (x : E k) : ‖rotate e f t x‖ = ‖x‖ := by
  have hfe : inner ℝ f e = 0 := by rw [real_inner_comm, hef]
  have h : ‖rotate e f t x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [rotate_apply, inner_add_right, inner_add_left, inner_smul_right, inner_smul_left,
      hef, hfe, real_inner_self_eq_norm_sq, he, hf, conj_trivial, real_inner_comm e x,
      real_inner_comm f x]
    linear_combination (inner ℝ e x ^ 2 + inner ℝ f x ^ 2) * Real.sin_sq_add_cos_sq t
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

noncomputable def ballRotation : Motion (ball k) :=
  linearMotion (rotate e f)
    (fun t x hx => mem_closedBall_zero_iff.2 (by
      rw [norm_rotate he hf hef]; exact mem_closedBall_zero_iff.1 hx))
    (fun x => by simp [rotate_apply]) (rotate_add he hf hef) (fun x => by
      simp only [rotate_apply]; fun_prop)

omit he hf hef

noncomputable def turnRow (L : E k →ₗ[ℝ] E k) : Row (Fin k) →ₗ[ℝ] Row (Fin k) :=
  LinearMap.toSpanSingleton ℝ _ one ∘ₗ LinearMap.proj none + hat ∘ₗ L ∘ₗ space

theorem turnRow_apply (L : E k →ₗ[ℝ] E k) (ζ : Row (Fin k)) :
    turnRow L ζ = ζ none • one + hat (L (space ζ)) := by
  simp [turnRow]

noncomputable def turnFirst (L : E k →ₗ[ℝ] E k) : Table (Fin k) →ₗ[ℝ] Table (Fin k) where
  toFun w p := turnRow L (fun o => w (o, p.2)) p.1
  map_add' w w' := funext fun p => by
    rw [Pi.add_apply, ← Pi.add_apply, ← map_add]; rfl
  map_smul' c w := funext fun p => by
    rw [Pi.smul_apply, ← Pi.smul_apply, ← map_smul]; rfl

noncomputable def turnSecond (L : E k →ₗ[ℝ] E k) : Table (Fin k) →ₗ[ℝ] Table (Fin k) where
  toFun w p := turnRow L (fun o => w (p.1, o)) p.2
  map_add' w w' := funext fun p => by
    rw [Pi.add_apply, ← Pi.add_apply, ← map_add]; rfl
  map_smul' c w := funext fun p => by
    rw [Pi.smul_apply, ← Pi.smul_apply, ← map_smul]; rfl

theorem turnFirst_tens (L : E k →ₗ[ℝ] E k) (ζ θ : Row (Fin k)) :
    turnFirst L (tens ζ θ) = tens (turnRow L ζ) θ := by
  funext p
  change turnRow L (fun o => ζ o * θ p.2) p.1 = turnRow L ζ p.1 * θ p.2
  rw [show (fun o => ζ o * θ p.2) = θ p.2 • ζ from funext fun o => mul_comm _ _, map_smul,
    Pi.smul_apply, smul_eq_mul, mul_comm]

theorem turnSecond_tens (L : E k →ₗ[ℝ] E k) (ζ θ : Row (Fin k)) :
    turnSecond L (tens ζ θ) = tens ζ (turnRow L θ) := by
  funext p
  change turnRow L (fun o => ζ p.1 * θ o) p.2 = ζ p.1 * turnRow L θ p.2
  rw [show (fun o => ζ p.1 * θ o) = ζ p.1 • θ from rfl, map_smul, Pi.smul_apply, smul_eq_mul]

theorem turnRow_comp (L M : E k →ₗ[ℝ] E k) (ζ : Row (Fin k)) :
    turnRow L (turnRow M ζ) = turnRow (L ∘ₗ M) ζ := by
  have h1 : (ζ none • one + hat (M (space ζ)) : Row (Fin k)) none = ζ none := by simp [one, hat]
  have h2 : space (ζ none • one + hat (M (space ζ)) : Row (Fin k)) = M (space ζ) := by simp
  rw [turnRow_apply M, turnRow_apply, turnRow_apply, h1, h2, LinearMap.comp_apply]

theorem turnRow_id (ζ : Row (Fin k)) : turnRow LinearMap.id ζ = ζ := by
  rw [turnRow_apply]; exact (row_eq ζ).symm

theorem turnRow_state (L : E k →ₗ[ℝ] E k) (ω : (ball k).states) :
    turnRow L (stateRow ω) = one + hat (L (ω : E k)) := by
  rw [turnRow_apply, stateRow, map_add, space_one, space_hat, zero_add]
  simp [one, hat]

theorem continuous_turnRow (ζ : Row (Fin k)) : Continuous fun t => turnRow (rotate e f t) ζ := by
  simp only [turnRow_apply, rotate_apply]
  have h : Continuous (hat : E k →ₗ[ℝ] Row (Fin k)) := hat.continuous_of_finiteDimensional
  exact continuous_const.add (h.comp (by fun_prop))

theorem rotate_zero_eq : rotate e f 0 = LinearMap.id := by ext x; simp [rotate_apply]

theorem mapsTo_separable (M : Table (Fin k) →ₗ[ℝ] Table (Fin k))
    (h : ∀ ω τ : (ball k).states, M (tens (stateRow ω) (stateRow τ)) ∈ (separable k).states) :
    ∀ w ∈ (separable k).states, M w ∈ (separable k).states := fun w hw =>
  separable_induction (p := fun w => M w ∈ (separable k).states)
    ((separable k).convex.linear_preimage M) h ⟨w, hw⟩

include he hf hef

theorem turnRow_rotate (t : ℝ) (ω : (ball k).states) :
    turnRow (rotate e f t) (stateRow ω) = stateRow ((ballRotation he hf hef).flow t ω) :=
  turnRow_state _ _

theorem rotate_add_eq (s t : ℝ) : rotate e f (s + t) = rotate e f s ∘ₗ rotate e f t :=
  LinearMap.ext fun x => rotate_add he hf hef s t x

noncomputable def pairRotationFirst : Motion (separable k) :=
  linearMotion (fun t => turnFirst (rotate e f t))
    (fun t => mapsTo_separable _ fun ω τ => by
      rw [turnFirst_tens, turnRow_rotate he hf hef]
      exact subset_convexHull ℝ _ ⟨_, _, rfl⟩)
    (fun w => funext fun p => by
      change turnRow (rotate e f 0) _ _ = _
      rw [rotate_zero_eq, turnRow_id])
    (fun s t w => funext fun p => by
      change turnRow (rotate e f (s + t)) _ _ =
        turnRow (rotate e f s) (turnRow (rotate e f t) fun o => w (o, p.2)) p.1
      rw [rotate_add_eq he hf hef, turnRow_comp])
    (fun w => continuous_pi fun p =>
      (continuous_apply p.1).comp (continuous_turnRow fun o => w (o, p.2)))

noncomputable def pairRotationSecond : Motion (separable k) :=
  linearMotion (fun t => turnSecond (rotate e f t))
    (fun t => mapsTo_separable _ fun ω τ => by
      rw [turnSecond_tens, turnRow_rotate he hf hef]
      exact subset_convexHull ℝ _ ⟨_, _, rfl⟩)
    (fun w => funext fun p => by
      change turnRow (rotate e f 0) _ _ = _
      rw [rotate_zero_eq, turnRow_id])
    (fun s t w => funext fun p => by
      change turnRow (rotate e f (s + t)) _ _ =
        turnRow (rotate e f s) (turnRow (rotate e f t) fun o => w (p.1, o)) p.2
      rw [rotate_add_eq he hf hef, turnRow_comp])
    (fun w => continuous_pi fun p =>
      (continuous_apply p.2).comp (continuous_turnRow fun o => w (p.1, o)))

theorem movesFirst_rotation [NeZero k] : (separablePair k).MovesFirst (ballRotation he hf hef)
    (pairRotationFirst he hf hef) := by
  intro t ρ q r
  refine separable_eq (f := (ev (rowOf q) (rowOf r)).toLinearMap ∘ₗ turnFirst (rotate e f t))
    (g := (ev (rowOf ((ballRotation he hf hef).pull t q)) (rowOf r)).toLinearMap) (fun ω τ => ?_) ρ
  change ev _ _ (turnFirst _ _) = ev _ _ _
  rw [turnFirst_tens, ev_tens, ev_tens, turnRow_rotate he hf hef, ← rowOf_spec, ← rowOf_spec,
    ← rowOf_spec]
  rfl

theorem movesSecond_rotation [NeZero k] : (separablePair k).MovesSecond (ballRotation he hf hef)
    (pairRotationSecond he hf hef) := by
  intro t ρ q r
  refine separable_eq (f := (ev (rowOf q) (rowOf r)).toLinearMap ∘ₗ turnSecond (rotate e f t))
    (g := (ev (rowOf q) (rowOf ((ballRotation he hf hef).pull t r))).toLinearMap) (fun ω τ => ?_) ρ
  change ev _ _ (turnSecond _ _) = ev _ _ _
  rw [turnSecond_tens, ev_tens, ev_tens, turnRow_rotate he hf hef, ← rowOf_spec, ← rowOf_spec,
    ← rowOf_spec]
  rfl

end Rotation

theorem exists_rotation (hk : 2 ≤ k) {x y : E k} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ (f : E k) (t : ℝ), ‖f‖ = 1 ∧ inner ℝ x f = 0 ∧ rotate x f t x = y := by
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  set c := inner ℝ x y with hc
  have hz : inner ℝ x (y - c • x) = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx]; simp [hc]
  have hn : ‖y - c • x‖ ^ 2 = 1 - c ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm, ← hc, norm_smul, hx, hy,
      Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have hc1 : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖y - c • x‖]
  have hcos : Real.cos (Real.arccos c) = c :=
    Real.cos_arccos (abs_le.1 ((sq_le_one_iff_abs_le_one c).1 hc1)).1
      (abs_le.1 ((sq_le_one_iff_abs_le_one c).1 hc1)).2
  have hsin : Real.sin (Real.arccos c) = ‖y - c • x‖ := by
    rw [Real.sin_arccos, ← hn, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨f, hf, hxf, hyf⟩ : ∃ f : E k, ‖f‖ = 1 ∧ inner ℝ x f = 0 ∧
      ‖y - c • x‖ • f = y - c • x := by
    rcases eq_or_ne (y - c • x) 0 with h0 | h0
    · obtain ⟨z, hz, hz0⟩ := exists_orthogonal_one x
      exact ⟨‖z‖⁻¹ • z, norm_smul_inv_norm hz, by rw [inner_smul_right, hz0, mul_zero], by
        rw [h0, norm_zero, zero_smul]⟩
    · exact ⟨‖y - c • x‖⁻¹ • (y - c • x), norm_smul_inv_norm h0, by
        rw [inner_smul_right, hz, mul_zero], by
          rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]⟩
  refine ⟨f, Real.arccos c, hf, hxf, ?_⟩
  rw [rotate_apply, hcos, hsin, real_inner_self_eq_norm_sq, hx, real_inner_comm, hxf]
  have : y = c • x + ‖y - c • x‖ • f := by rw [hyf]; abel
  conv_rhs => rw [this]
  module

theorem separable_turnsFirst [NeZero k] (hk : 2 ≤ k) : (separablePair k).TurnsFirst :=
  fun ω ω' hω hω' => by
    have h := ball_norm_eq_one_of_pure (by omega) hω
    obtain ⟨f, t, hf, hef, ht⟩ := exists_rotation hk h (ball_norm_eq_one_of_pure (by omega) hω')
    exact ⟨_, _, t, Subtype.ext ht, movesFirst_rotation h hf hef⟩

theorem separable_turnsSecond [NeZero k] (hk : 2 ≤ k) : (separablePair k).TurnsSecond :=
  fun ω ω' hω hω' => by
    have h := ball_norm_eq_one_of_pure (by omega) hω
    obtain ⟨f, t, hf, hef, ht⟩ := exists_rotation hk h (ball_norm_eq_one_of_pure (by omega) hω')
    exact ⟨_, _, t, Subtype.ext ht, movesSecond_rotation h hf hef⟩

theorem seven_without_interaction :
    (separablePair 7).TurnsFirst ∧ (separablePair 7).TurnsSecond ∧ ¬(separablePair 7).Interacts :=
  ⟨separable_turnsFirst (by norm_num), separable_turnsSecond (by norm_num), fun h => by
    have := (separablePair 7).dimension_eq_three (by decide) (separable_turnsFirst (by norm_num))
      (separable_turnsSecond (by norm_num)) h
    omega⟩

end PhysProof.ItFromBit
