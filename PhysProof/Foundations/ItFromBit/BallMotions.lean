import PhysProof.Foundations.ItFromBit.PairsOfSystems
import PhysProof.Foundations.ItFromBit.TableFlows

/-! Reversible motion of a ball — A continuous reversible motion that respects mixing is a rotation about the centre. In odd dimension, if motions join any two pure states, sums and products of their generators give every linear map. -/

namespace PhysProof.ItFromBit

attribute [local simp] tens_apply form_apply

open Finset NormedSpace

section General

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Motion (S : StateSpace V) where
  flow : ℝ → S.states → S.states
  flow_zero : ∀ ω, flow 0 ω = ω
  flow_add : ∀ s t ω, flow (s + t) ω = flow s (flow t ω)
  flow_mix : ∀ t ω ω' a b (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
    flow t (S.mix ω ω' a b ha hb hab) = S.mix (flow t ω) (flow t ω') a b ha hb hab
  continuous_yes : ∀ (q : Question S) ω, Continuous fun t => q.yes (flow t ω)

def Motion.pull {S : StateSpace V} (φ : Motion S) (t : ℝ) (q : Question S) : Question S where
  yes ω := q.yes (φ.flow t ω)
  nonneg ω := q.nonneg _
  le_one ω := q.le_one _
  yes_mix ω ω' a b ha hb hab := by rw [φ.flow_mix, q.yes_mix]

def StateSpace.Pure (S : StateSpace V) (ω : S.states) : Prop :=
  ∀ ω₁ ω₂ a b (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1),
    ω = S.mix ω₁ ω₂ a b ha.le hb.le hab → ω₁ = ω₂

def SameStates.move {S : StateSpace V} {T : StateSpace W} (e : SameStates S T) (φ : Motion S) :
    Motion T where
  flow t τ := e.toEquiv (φ.flow t (e.toEquiv.symm τ))
  flow_zero τ := by simp [φ.flow_zero]
  flow_add s t τ := by simp [φ.flow_add]
  flow_mix t τ τ' a b ha hb hab := by
    have h1 := e.symm.map_mix τ τ' a b ha hb hab
    change e.toEquiv.symm _ = S.mix (e.toEquiv.symm τ) (e.toEquiv.symm τ') a b ha hb hab at h1
    rw [h1, φ.flow_mix]
    exact e.map_mix _ _ a b ha hb hab
  continuous_yes q τ := φ.continuous_yes (e.pull q) _

theorem SameStates.pure {S : StateSpace V} {T : StateSpace W} (e : SameStates S T) {ω : S.states}
    (h : S.Pure ω) : T.Pure (e.toEquiv ω) := by
  intro τ₁ τ₂ a b ha hb hab hm
  have h1 := e.symm.map_mix τ₁ τ₂ a b ha.le hb.le hab
  change e.toEquiv.symm _ = S.mix (e.toEquiv.symm τ₁) (e.toEquiv.symm τ₂) a b _ _ hab at h1
  rw [← hm, Equiv.symm_apply_apply] at h1
  exact e.toEquiv.symm.injective (h _ _ a b ha hb hab h1)

end General

section Chart

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem hasDerivAt_exp_apply [CompleteSpace F] (X : F →L[ℝ] F) (w : F) (t : ℝ) :
    HasDerivAt (fun t : ℝ => exp (t • X) w) (X (exp (t • X) w)) t := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) X t
  exact ((ContinuousLinearMap.apply ℝ F w).hasFDerivAt).comp_hasDerivAt t h

variable [FiniteDimensional ℝ F]

theorem exists_generator_of_chart {Ω : Type*} (c : Ω → F) (hc : Submodule.span ℝ (Set.range c) = ⊤)
    (flow : ℝ → Ω → Ω) (h0 : ∀ ω, flow 0 ω = ω) (hadd : ∀ s t ω, flow (s + t) ω = flow s (flow t ω))
    (hlin : ∀ t, ∃ L : F →ₗ[ℝ] F, ∀ ω, c (flow t ω) = L (c ω))
    (hcont : ∀ ω, Continuous fun t => c (flow t ω)) :
    ∃ X : F →L[ℝ] F, ∀ t ω, c (flow t ω) = exp (t • X) (c ω) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  choose L hL using hlin
  let T : ℝ → F →L[ℝ] F := fun t => LinearMap.toContinuousLinearMap (L t)
  have hT : ∀ t ω, T t (c ω) = c (flow t ω) := fun t ω => (hL t ω).symm
  have hext : ∀ A B : F →L[ℝ] F, (∀ ω, A (c ω) = B (c ω)) → A = B := fun A B h => by
    ext w
    have hw : w ∈ Submodule.span ℝ (Set.range c) := hc ▸ Submodule.mem_top
    induction hw using Submodule.span_induction with
    | mem x hx => obtain ⟨ω, rfl⟩ := hx; exact h ω
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul a x _ hx => rw [map_smul, map_smul, hx]
  have hTc : Continuous T := continuous_clm_apply.2 fun w => by
    have hw : w ∈ Submodule.span ℝ (Set.range c) := hc ▸ Submodule.mem_top
    induction hw using Submodule.span_induction with
    | mem x hx => obtain ⟨ω, rfl⟩ := hx; simpa only [hT] using hcont ω
    | zero => simpa using continuous_const
    | add x y _ _ hx hy => simp only [map_add]; exact Continuous.add hx hy
    | smul a x _ hx => simp only [map_smul]; exact Continuous.const_smul hx a
  obtain ⟨X, hX⟩ := exists_generator (F := T)
    (hext _ _ fun ω => by rw [hT, h0]; rfl)
    (fun s t => hext _ _ fun ω => by rw [mul_apply_eq_comp, hT, hT, hT, hadd]) hTc
  exact ⟨X, fun t ω => by rw [← hX, hT]⟩

end Chart

section Rows

variable {n : Type*} [Fintype n]

noncomputable def dotWith (ξ : Row n) : Row n →L[ℝ] ℝ :=
  ∑ o, ξ o • (ContinuousLinearMap.proj o : Row n →L[ℝ] ℝ)

@[local simp]
theorem dotWith_apply (ξ ζ : Row n) : dotWith ξ ζ = dot ξ ζ := by simp [dotWith, dot]

noncomputable def space : Row n →ₗ[ℝ] EuclideanSpace ℝ n where
  toFun ζ := WithLp.toLp 2 fun i => ζ (some i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype n] in
@[local simp]
theorem space_hat (x : EuclideanSpace ℝ n) : space (hat x) = x := rfl

omit [Fintype n] in
@[local simp]
theorem space_apply (ζ : Row n) (i : n) : space ζ i = ζ (some i) := rfl

omit [Fintype n] in
@[local simp]
theorem space_one : space (one : Row n) = 0 := rfl

omit [Fintype n] in
theorem row_eq (ζ : Row n) : ζ = ζ none • one + hat (space ζ) := by
  ext o; cases o <;> simp [one, hat]

theorem dot_one (ζ : Row n) : dot one ζ = ζ none := by
  simp [dot, one, Fintype.sum_option]

theorem dot_hat (u : EuclideanSpace ℝ n) (ζ : Row n) : dot (hat u) ζ = inner ℝ u (space ζ) := by
  rw [dot, Fintype.sum_option, PiLp.inner_apply]
  simp [hat, mul_comm]

theorem span_states [Nonempty n] :
    Submodule.span ℝ {ζ : Row n | ∃ x : EuclideanSpace ℝ n, ‖x‖ ≤ 1 ∧ one + hat x = ζ} = ⊤ := by
  classical
  refine eq_top_iff.2 fun ζ _ => ?_
  have h1 : (one : Row n) ∈
      Submodule.span ℝ {ζ : Row n | ∃ x : EuclideanSpace ℝ n, ‖x‖ ≤ 1 ∧ one + hat x = ζ} :=
    Submodule.subset_span ⟨0, by simp, by simp⟩
  rw [row_eq ζ]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ h1) ?_
  obtain ⟨c, e, he, h⟩ := exists_unit (space ζ)
  rw [h, map_smul, show (hat e : Row n) = (one + hat e) - one by simp]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨e, he.le, rfl⟩) h1)

theorem exp_tens (X : Table n →L[ℝ] Table n) (Y Z : Row n →L[ℝ] Row n)
    (h : ∀ ζ θ, X (tens ζ θ) = tens (Y ζ) θ + tens ζ (Z θ)) (t : ℝ) (ζ θ : Row n) :
    exp (t • X) (tens ζ θ) = tens (exp (t • Y) ζ) (exp (t • Z) θ) := by
  let _ : NormedAlgebra ℚ (Table n →L[ℝ] Table n) := NormedAlgebra.restrictScalars ℚ ℝ _
  let g : ℝ → Table n := fun t => tens (exp (t • Y) ζ) (exp (t • Z) θ)
  have hg : ∀ t, HasDerivAt g (X (g t)) t := fun t => by
    rw [h]
    refine hasDerivAt_pi.2 fun p => ?_
    have h1 := hasDerivAt_pi.1 (hasDerivAt_exp_apply Y ζ t) p.1
    have h2 := hasDerivAt_pi.1 (hasDerivAt_exp_apply Z θ t) p.2
    exact HasDerivAt.mul h1 h2
  let f : ℝ → Table n := fun t => exp (t • -X) (g t)
  have hf : ∀ t, HasDerivAt f 0 t := fun t => by
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X) t
    refine (HasDerivAt.clm_apply h1 (hg t)).congr_deriv ?_
    simp
  have hf0 : f t = f 0 := is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt)
    (fun t => (hf t).deriv) t 0
  have h2 : exp (t • X) * exp (t • -X) = 1 := by
    rw [smul_neg, ← exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel, exp_zero]
  have h3 : exp (t • X) (f t) = g t := by
    simp only [f]
    rw [← mul_apply_eq_comp, h2]
    rfl
  rw [hf0] at h3
  refine Eq.trans ?_ h3
  simp [f, g]

end Rows

section Ball

attribute [local simp] dotWith_apply space_hat space_apply space_one

variable {k : ℕ}

noncomputable def stateRow (ω : (ball k).states) : Row (Fin k) := one + hat (ω : E k)

theorem ball_norm_le (ω : (ball k).states) : ‖(ω : E k)‖ ≤ 1 := mem_closedBall_zero_iff.1 ω.property

theorem exists_row (q : Question (ball k)) :
    ∃ ξ : Row (Fin k), ∀ ω, q.yes ω = dot ξ (stateRow ω) := by
  obtain ⟨a, b, -, h⟩ := ball_question q
  refine ⟨a • one + hat b, fun ω => ?_⟩
  have := dot_state a 1 b (ω : E k)
  rw [one_smul, mul_one] at this
  rw [h, stateRow, this]

theorem span_stateRow [NeZero k] :
    Submodule.span ℝ (Set.range (stateRow (k := k))) = ⊤ := by
  rw [← span_states]
  congr 1
  ext ζ
  exact ⟨fun ⟨ω, h⟩ => ⟨ω, ball_norm_le ω, h⟩,
    fun ⟨x, hx, h⟩ => ⟨⟨x, mem_closedBall_zero_iff.2 hx⟩, h⟩⟩

theorem ball_pure {ω : (ball k).states} (h : ‖(ω : E k)‖ = 1) : (ball k).Pure ω := by
  have key : ∀ ω' : (ball k).states, inner ℝ (ω : E k) (ω' : E k) = 1 → ω' = ω := fun ω' hi => by
    refine Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 ?_))
    have h1 := norm_sub_sq_real (ω' : E k) (ω : E k)
    rw [real_inner_comm, hi, h] at h1
    have h2 := ball_norm_le ω'
    have h3 := norm_nonneg (ω' : E k)
    have h4 : ‖(ω' : E k) - ω‖ ^ 2 ≤ 0 := by nlinarith
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _))
  have hle : ∀ ω' : (ball k).states, inner ℝ (ω : E k) (ω' : E k) ≤ 1 := fun ω' => by
    have := real_inner_le_norm (ω : E k) (ω' : E k)
    rw [h, one_mul] at this
    exact this.trans (ball_norm_le ω')
  intro ω₁ ω₂ a b ha hb hab hm
  have h1 : inner ℝ (ω : E k) (ω : E k) = 1 := by rw [real_inner_self_eq_norm_sq, h, one_pow]
  have h2 : a * inner ℝ (ω : E k) (ω₁ : E k) + b * inner ℝ (ω : E k) (ω₂ : E k) = 1 := by
    rw [← h1]
    conv_rhs => rw [congrArg (fun x : (ball k).states => inner ℝ (ω : E k) (x : E k)) hm]
    simp only [StateSpace.mix, inner_add_right, inner_smul_right]
  have h3 := hle ω₁
  have h4 := hle ω₂
  rw [key ω₁ (by nlinarith), key ω₂ (by nlinarith)]

structure Turning (φ : Motion (ball k)) (Y : Row (Fin k) →L[ℝ] Row (Fin k))
    (A : Module.End ℝ (E k)) : Prop where
  flow : ∀ t ω, stateRow (φ.flow t ω) = exp (t • Y) (stateRow ω)
  one : Y one = 0
  hat : ∀ x, Y (hat x) = hat (A x)
  skew : ∀ x y, inner ℝ (A x) y = -inner ℝ x (A y)

theorem exists_turning [NeZero k] (φ : Motion (ball k)) : ∃ Y A, Turning φ Y A := by
  have hcoord : ∀ (o : Option (Fin k)), ∃ (c : ℝ) (q : Question (ball k)), ∀ ω,
      stateRow ω o = c * q.yes ω + (1 - c) := by
    rintro (_ | i)
    · exact ⟨0, Question.always _, fun ω => by simp [stateRow, one, ItFromBit.hat]⟩
    · exact ⟨2, axisQuestion i, fun ω => by
        simp only [stateRow, ItFromBit.one, ItFromBit.hat, axisQuestion, Pi.add_apply,
          LinearMap.coe_mk, AddHom.coe_mk, Option.elim]
        ring⟩
  obtain ⟨Y, hY⟩ := exists_generator_of_chart stateRow span_stateRow φ.flow φ.flow_zero φ.flow_add
    (fun t => by
      have : ∀ o, ∃ L : Row (Fin k) →ₗ[ℝ] ℝ, ∀ ω, stateRow (φ.flow t ω) o = L (stateRow ω) := by
        intro o
        obtain ⟨c, q, h⟩ := hcoord o
        obtain ⟨ξ, hξ⟩ := exists_row (φ.pull t q)
        refine ⟨(c • dotWith ξ + (1 - c) • dotWith one : Row (Fin k) →L[ℝ] ℝ).toLinearMap,
          fun ω => ?_⟩
        rw [h]
        change c * (φ.pull t q).yes ω + _ = _
        rw [hξ]
        simp [dot_one, stateRow, one, ItFromBit.hat]
      choose L hL using this
      exact ⟨LinearMap.pi L, fun ω => funext fun o => hL o ω⟩)
    (fun ω => continuous_pi fun o => by
      obtain ⟨c, q, h⟩ := hcoord o
      simp only [h]
      exact ((φ.continuous_yes q ω).const_smul c).add continuous_const)
  have hflow : ∀ t (x : E k) (hx : ‖x‖ ≤ 1), ∃ ω : (ball k).states,
      exp (t • Y) (one + ItFromBit.hat x) = stateRow ω := fun t x hx =>
    ⟨_, (hY t ⟨x, mem_closedBall_zero_iff.2 hx⟩).symm⟩
  have h1 : ∀ x : E k, ‖x‖ ≤ 1 → Y (one + ItFromBit.hat x) none = 0 := fun x hx => by
    have hd := hasDerivAt_pi.1 (hasDerivAt_exp_apply Y (one + ItFromBit.hat x) 0) none
    have hconst : (fun t : ℝ => exp (t • Y) (one + ItFromBit.hat x) none) = fun _ => 1 :=
      funext fun t => by
        obtain ⟨ω, h⟩ := hflow t x hx
        rw [h]; simp [stateRow, one, ItFromBit.hat]
    rw [hconst] at hd
    simpa using hd.unique (hasDerivAt_const _ _)
  have h2 : ∀ x : E k, ‖x‖ = 1 → inner ℝ x (space (Y (one + ItFromBit.hat x))) = 0 := by
    intro x hx
    have h := (second_order_exp Y (one + ItFromBit.hat x) (dotWith (one + ItFromBit.hat (-x))) 0 0
      (fun t => by
        obtain ⟨ω, h⟩ := hflow t x hx.le
        have h3 := real_inner_le_norm x (ω : E k)
        rw [hx, one_mul] at h3
        rw [h, dotWith_apply, stateRow, dot_state_one, inner_neg_left]
        have h4 := ball_norm_le ω
        have h5 : 0 ≤ 1 + -inner ℝ x (ω : E k) := by linarith
        simpa using h5) (by rw [dotWith_apply, dot_opposite x hx])).1
    have h4 := h1 x hx.le
    have e : ∀ ζ : Row (Fin k), dot (one + ItFromBit.hat (-x)) ζ =
        ζ none - inner ℝ x (space ζ) := fun ζ => by
      rw [← dot_one ζ, ← dot_hat]
      simp [dot, add_mul, sum_add_distrib, sub_eq_add_neg]
    rw [dotWith_apply, e, h4] at h
    simpa using h
  let A : Module.End ℝ (E k) := space ∘ₗ Y.toLinearMap ∘ₗ ItFromBit.hat
  have hA : ∀ x, A x = space (Y (ItFromBit.hat x)) := fun _ => rfl
  have h3 : ∀ x : E k, ‖x‖ = 1 → inner ℝ x (space (Y one)) = 0 ∧ inner ℝ x (A x) = 0 := by
    intro x hx
    have e1 := h2 x hx
    have e2 := h2 (-x) (by rwa [norm_neg])
    simp only [map_add, map_neg, inner_add_right, inner_neg_left, inner_neg_right, ← hA] at e1 e2
    exact ⟨by linarith, by linarith⟩
  have h4 : ∀ x : E k, inner ℝ x (space (Y one)) = 0 ∧ inner ℝ x (A x) = 0 := by
    intro x
    obtain ⟨c, e, he, rfl⟩ := exists_unit x
    simp [inner_smul_left, inner_smul_right, h3 e he]
  have h5 : Y one none = 0 := by simpa using h1 0 (by simp)
  have h6 : ∀ x : E k, Y (ItFromBit.hat x) none = 0 := fun x => by
    obtain ⟨c, e, he, rfl⟩ := exists_unit x
    have := h1 e he.le
    rw [map_add, Pi.add_apply, h5, zero_add] at this
    simp [this]
  refine ⟨Y, A, hY, ?_, fun x => ?_, fun x y => ?_⟩
  · rw [row_eq (Y one), h5, inner_self_eq_zero.1 (h4 (space (Y one))).1]
    simp
  · rw [row_eq (Y (ItFromBit.hat x)), h6, hA]
    simp
  · have := (h4 (x + y)).2
    simp only [map_add, inner_add_left, inner_add_right, (h4 x).2, (h4 y).2] at this
    rw [real_inner_comm]
    linarith

theorem adjoin_turnings_eq_top (hodd : Odd k) (𝒜 : Set (Module.End ℝ (E k)))
    (h𝒜 : ∀ A ∈ 𝒜, ∀ x y, inner ℝ (A x) y = -inner ℝ x (A y))
    (h : ∀ ω ω' : (ball k).states, ‖(ω : E k)‖ = 1 → ‖(ω' : E k)‖ = 1 →
      ∃ φ Y t, ∃ A ∈ 𝒜, Turning φ Y A ∧ φ.flow t ω = ω') :
    Algebra.adjoin ℝ 𝒜 = ⊤ := by
  refine adjoin_eq_top (by simpa using hodd) 𝒜 h𝒜 fun U hU => ?_
  rw [or_iff_not_imp_left]
  intro hne
  have : Nonempty (Fin k) := ⟨⟨0, hodd.pos⟩⟩
  obtain ⟨x, hx, hx0⟩ := U.ne_bot_iff.1 hne
  have hu := norm_smul_inv_norm (𝕜 := ℝ) hx0
  simp only [RCLike.ofReal_real_eq_id, id] at hu
  have huU : ‖x‖⁻¹ • x ∈ U := U.smul_mem _ hx
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨c, e, he, rfl⟩ := exists_unit y
  refine U.smul_mem c ?_
  obtain ⟨φ, Y, t, A, hA, hT, ht⟩ := h ⟨_, mem_closedBall_zero_iff.2 hu.le⟩
    ⟨e, mem_closedBall_zero_iff.2 he.le⟩ hu he
  let L : Submodule ℝ (Row (Fin k)) := U.comap space
  have hL := Submodule.isClosed_of_finiteDimensional L
  have h1 := exp_mem_of_mapsTo (X := Y) L hL (fun w hw => by
    change space (Y w) ∈ U
    rw [row_eq w, map_add, map_smul, hT.one, hT.hat, smul_zero, zero_add, space_hat]
    exact hU A hA _ hw) t (w := one + ItFromBit.hat (‖x‖⁻¹ • x)) (by
      change space (one + ItFromBit.hat (‖x‖⁻¹ • x)) ∈ U
      rw [map_add, space_one, zero_add, space_hat]
      exact huU)
  have h2 := hT.flow t ⟨_, mem_closedBall_zero_iff.2 hu.le⟩
  rw [ht] at h2
  have h3 : exp (t • Y) (one + ItFromBit.hat (‖x‖⁻¹ • x)) = one + ItFromBit.hat e := h2.symm
  rw [h3] at h1
  change space (one + ItFromBit.hat e) ∈ U at h1
  rwa [map_add, space_one, zero_add, space_hat] at h1

end Ball

end PhysProof.ItFromBit
