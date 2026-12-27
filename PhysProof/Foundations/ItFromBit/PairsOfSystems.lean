import PhysProof.Foundations.ItFromBit.Qubit
import PhysProof.Foundations.ItFromBit.QuestionCount

/-! Pairs read by their parts — If product states exist and local questions fix pair states, counts multiply. With one system per N, pairs at MN, growing counts: a ball at N = 2 has dimension 1, 3, 7, ... (after Hardy 2001), not only 3. -/

namespace PhysProof.ItFromBit

open Finset

variable {V W U : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup U] [Module ℝ U]

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure ReadByParts (S : StateSpace V) (T : StateSpace W) (P : StateSpace U) where
  both : Question S → Question T → Question P
  prod : S.states → T.states → P.states
  both_prod : ∀ q r ω τ, (both q r).yes (prod ω τ) = q.yes ω * r.yes τ
  both_always : ∀ ρ, (both (Question.always S) (Question.always T)).yes ρ = 1
  left_given : ∀ ρ r, ∃ (c : ℝ) (ω : S.states), ∀ q, (both q r).yes ρ = c * q.yes ω
  right_given : ∀ ρ q, ∃ (c : ℝ) (τ : T.states), ∀ r, (both q r).yes ρ = c * r.yes τ
  parts_suffice : ∀ ρ ρ', (∀ q r, (both q r).yes ρ = (both q r).yes ρ') → ρ = ρ'

def StateSpace.readings (S : StateSpace V) : Submodule ℝ (S.states → ℝ) :=
  Submodule.span ℝ (Set.range (Question.yes (S := S)))

noncomputable def StateSpace.count (S : StateSpace V) : ℕ := Module.finrank ℝ S.readings

theorem exists_states_of_sum_zero {S : StateSpace V} (s : Finset S.states) (w : S.states → ℝ)
    (hw : ∑ ω ∈ s, w ω = 0) : ∃ (ρ ρ' : S.states) (r : ℝ), 0 ≤ r ∧
      ∀ q : Question S, ∑ ω ∈ s, w ω * q.yes ω = r * (q.yes ρ - q.yes ρ') := by
  have hs : ∀ ω, w ω = max (w ω) 0 - max (-w ω) 0 := fun ω => by
    rcases le_total 0 (w ω) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have huv : ∑ ω ∈ s, max (w ω) 0 = ∑ ω ∈ s, max (-w ω) 0 := by
    rw [← sub_eq_zero, ← sum_sub_distrib]
    exact Eq.trans (sum_congr rfl fun ω _ => (hs ω).symm) hw
  have hu : ∀ ω ∈ s, 0 ≤ max (w ω) 0 := fun _ _ => le_max_right _ _
  have hv : ∀ ω ∈ s, 0 ≤ max (-w ω) 0 := fun _ _ => le_max_right _ _
  have hr : 0 ≤ ∑ ω ∈ s, max (w ω) 0 := sum_nonneg hu
  rcases hr.eq_or_lt with h0 | hpos
  · have hzu := (sum_eq_zero_iff_of_nonneg hu).1 h0.symm
    have hzv := (sum_eq_zero_iff_of_nonneg hv).1 (by rw [← huv, ← h0])
    obtain ⟨o, ho⟩ := S.nonempty
    refine ⟨⟨o, ho⟩, ⟨o, ho⟩, 0, le_rfl, fun q => ?_⟩
    rw [zero_mul]
    exact sum_eq_zero fun ω hω => by rw [hs, hzu ω hω, hzv ω hω, sub_zero, zero_mul]
  · set r := ∑ ω ∈ s, max (w ω) 0 with hrdef
    have hne : r ≠ 0 := hpos.ne'
    have hsu : ∑ ω ∈ s, max (w ω) 0 / r = 1 := by rw [← sum_div, ← hrdef, div_self hne]
    have hsv : ∑ ω ∈ s, max (-w ω) 0 / r = 1 := by rw [← sum_div, ← huv, div_self hne]
    have hnu : ∀ ω ∈ s, 0 ≤ max (w ω) 0 / r := fun ω hω => div_nonneg (hu ω hω) hr
    have hnv : ∀ ω ∈ s, 0 ≤ max (-w ω) 0 / r := fun ω hω => div_nonneg (hv ω hω) hr
    refine ⟨⟨_, S.convex.sum_mem hnu hsu fun ω _ => ω.2⟩,
      ⟨_, S.convex.sum_mem hnv hsv fun ω _ => ω.2⟩, r, hr, fun q => ?_⟩
    rw [q.yes_eq_sum s _ id hnu hsu _ rfl, q.yes_eq_sum s _ id hnv hsv _ rfl, ← sum_sub_distrib,
      mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    conv_lhs => rw [hs]
    simp only [id]
    field_simp

theorem mem_span_of_separates {S : StateSpace V} {ι : Type*} [Finite ι] (g : ι → S.states → ℝ)
    (h1 : (fun _ => 1) ∈ Submodule.span ℝ (Set.range g))
    (hg : ∀ i, g i ∈ S.readings)
    (hsep : ∀ ρ ρ', (∀ i, g i ρ = g i ρ') → ρ = ρ') (q : Question S) :
    q.yes ∈ Submodule.span ℝ (Set.range g) := by
  classical
  let L : (S.states → ℝ) →ₗ[ℝ] (S.states →₀ ℝ) →ₗ[ℝ] ℝ :=
    (Finsupp.llift ℝ ℝ ℝ S.states).toLinearMap
  have hL : ∀ f w, L f w = ∑ ω ∈ w.support, w ω * f ω := fun f w => by
    simp [L, Finsupp.sum]
  have hLs : ∀ f ω, L f (Finsupp.single ω 1) = f ω := fun f ω => by
    simp [L]
  have hmem : ∀ f, f ∈ Submodule.span ℝ (Set.range g) → ∀ w, (∀ i, L (g i) w = 0) →
      L f w = 0 := by
    intro f hf w hw
    induction hf using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hw i
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul a x _ hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]
  have key : L q.yes ∈ Submodule.span ℝ (Set.range fun i => L (g i)) := by
    refine mem_span_of_iInf_ker_le_ker fun w hw => ?_
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hw ⊢
    have h0 := hmem _ h1 w hw
    rw [hL] at h0
    simp only [mul_one] at h0
    obtain ⟨ρ, ρ', r, -, h⟩ := exists_states_of_sum_zero w.support w h0
    have hread : ∀ f ∈ S.readings, L f w = r * (f ρ - f ρ') := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem x hx => obtain ⟨p, rfl⟩ := hx; rw [hL, h]
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy]; simp; ring
      | smul a x _ hx => rw [map_smul, LinearMap.smul_apply, hx]; simp; ring
    rw [hread _ (Submodule.subset_span ⟨q, rfl⟩)]
    rcases eq_or_ne r 0 with hr | hr
    · rw [hr, zero_mul]
    · have : ρ = ρ' := hsep _ _ fun i => by
        have := hread _ (hg i)
        rw [hw i] at this
        exact sub_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left hr)
      rw [this, sub_self, mul_zero]
  rw [show (Set.range fun i => L (g i)) = L '' Set.range g by rw [← Set.range_comp]; rfl,
    ← Submodule.map_span] at key
  obtain ⟨f, hf, he⟩ := key
  have : f = q.yes := funext fun ω => by rw [← hLs f, he, hLs]
  exact this ▸ hf

theorem StateSpace.exists_basis (S : StateSpace V) [FiniteDimensional ℝ S.readings] :
    ∃ q : Fin S.count → Question S, LinearIndependent ℝ (fun i => (q i).yes) ∧
      Submodule.span ℝ (Set.range fun i => (q i).yes) = S.readings := by
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent ℝ (Set.range (Question.yes (S := S)))
  have hfin : b.Finite := by
    have : LinearIndependent ℝ fun x : b =>
        (⟨x, Submodule.subset_span (hb x.2)⟩ : S.readings) :=
      LinearIndependent.of_comp S.readings.subtype hli
    have := this.finite
    exact Set.toFinite b
  have := hfin.fintype
  have hcard : Fintype.card b = S.count := by
    rw [StateSpace.count, StateSpace.readings, ← hspan]
    have := finrank_span_eq_card hli
    rw [Subtype.range_coe] at this
    exact this.symm
  let e := (Fintype.equivFinOfCardEq hcard).symm
  choose q hq using fun x : b => hb x.2
  refine ⟨fun i => q (e i), ?_, ?_⟩
  · simp only [hq]
    exact hli.comp e e.injective
  · simp only [hq]
    rw [StateSpace.readings, ← hspan]
    congr 1
    ext x
    simp only [Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩

namespace ReadByParts

variable {S : StateSpace V} {T : StateSpace W} {P : StateSpace U}

theorem both_mem_span (R : ReadByParts S T P) {ι κ : Type*} (q : ι → Question S)
    (r : κ → Question T) (hq : Submodule.span ℝ (Set.range fun i => (q i).yes) = S.readings)
    (hr : Submodule.span ℝ (Set.range fun j => (r j).yes) = T.readings) (q' : Question S)
    (r' : Question T) : (R.both q' r').yes ∈
      Submodule.span ℝ (Set.range fun p : ι × κ => (R.both (q p.1) (r p.2)).yes) := by
  have step1 : ∀ i, (R.both (q i) r').yes ∈
      Submodule.span ℝ (Set.range fun p : ι × κ => (R.both (q p.1) (r p.2)).yes) := by
    intro i
    have h : r'.yes ∈ Submodule.span ℝ (Set.range fun j => (r j).yes) :=
      hr ▸ Submodule.subset_span ⟨r', rfl⟩
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 h
    have : (R.both (q i) r').yes = c.sum fun j a => a • (R.both (q i) (r j)).yes := by
      funext ρ
      obtain ⟨k, τ, hk⟩ := R.right_given ρ (q i)
      rw [hk, ← hc]
      simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, hk]
      exact sum_congr rfl fun j _ => by ring
    rw [this]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  have h : q'.yes ∈ Submodule.span ℝ (Set.range fun i => (q i).yes) :=
    hq ▸ Submodule.subset_span ⟨q', rfl⟩
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 h
  have : (R.both q' r').yes = c.sum fun i a => a • (R.both (q i) r').yes := by
    funext ρ
    obtain ⟨k, ω, hk⟩ := R.left_given ρ r'
    rw [hk, ← hc]
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, hk]
    exact sum_congr rfl fun j _ => by ring
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (step1 i)

theorem linearIndependent_both (R : ReadByParts S T P) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → Question S) (r : κ → Question T) (hq : LinearIndependent ℝ fun i => (q i).yes)
    (hr : LinearIndependent ℝ fun j => (r j).yes) :
    LinearIndependent ℝ fun p : ι × κ => (R.both (q p.1) (r p.2)).yes := by
  rw [Fintype.linearIndependent_iff] at hq hr ⊢
  intro c hc p
  have h1 : ∀ ω τ, ∑ i, ∑ j, c (i, j) * ((q i).yes ω * (r j).yes τ) = 0 := by
    intro ω τ
    have := congrFun hc (R.prod ω τ)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, R.both_prod, Pi.zero_apply] at this
    rwa [Fintype.sum_prod_type] at this
  have h2 : ∀ τ i, ∑ j, c (i, j) * (r j).yes τ = 0 := by
    intro τ
    refine hq _ (funext fun ω => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← h1 ω τ]
    exact sum_congr rfl fun i _ => by
      rw [sum_mul]
      exact sum_congr rfl fun j _ => by ring
  exact hr (fun j => c (p.1, j)) (funext fun τ => by simpa using h2 τ p.1) p.2

theorem readings_eq (R : ReadByParts S T P) {ι κ : Type*} [Finite ι] [Finite κ]
    (q : ι → Question S) (r : κ → Question T)
    (hq : Submodule.span ℝ (Set.range fun i => (q i).yes) = S.readings)
    (hr : Submodule.span ℝ (Set.range fun j => (r j).yes) = T.readings) :
    Submodule.span ℝ (Set.range fun p : ι × κ => (R.both (q p.1) (r p.2)).yes) = P.readings := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨p, rfl⟩
    exact Submodule.subset_span ⟨_, rfl⟩
  · rintro _ ⟨s, rfl⟩
    refine mem_span_of_separates _ ?_ (fun p => Submodule.subset_span ⟨_, rfl⟩) ?_ s
    · have := R.both_mem_span q r hq hr (Question.always S) (Question.always T)
      rwa [show (R.both (Question.always S) (Question.always T)).yes = fun _ => 1 from
        funext R.both_always] at this
    · refine fun ρ ρ' h => R.parts_suffice ρ ρ' fun q' r' => ?_
      have hf : ∀ f ∈ Submodule.span ℝ
          (Set.range fun p : ι × κ => (R.both (q p.1) (r p.2)).yes), f ρ = f ρ' := by
        intro f hf
        induction hf using Submodule.span_induction with
        | mem x hx => obtain ⟨p, rfl⟩ := hx; exact h p
        | zero => rfl
        | add x y _ _ hx hy => simp only [Pi.add_apply, hx, hy]
        | smul a x _ hx => simp only [Pi.smul_apply, hx]
      exact hf _ (R.both_mem_span q r hq hr q' r')

theorem count_eq (R : ReadByParts S T P) [FiniteDimensional ℝ S.readings]
    [FiniteDimensional ℝ T.readings] : P.count = S.count * T.count := by
  obtain ⟨q, hq, hq'⟩ := S.exists_basis
  obtain ⟨r, hr, hr'⟩ := T.exists_basis
  have h1 := R.linearIndependent_both q r hq hr
  rw [StateSpace.count, ← R.readings_eq q r hq' hr', finrank_span_eq_card h1]
  simp

end ReadByParts

theorem SameStates.count_eq {S : StateSpace V} {T : StateSpace W} (e : SameStates S T) :
    S.count = T.count := by
  let L : (T.states → ℝ) ≃ₗ[ℝ] (S.states → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e.toEquiv
  have h : S.readings = T.readings.map L.toLinearMap := by
    rw [StateSpace.readings, StateSpace.readings, Submodule.map_span, ← Set.range_comp]
    congr 1
    ext f
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨e.symm.pull q, funext fun ω => congrArg q.yes (e.toEquiv.symm_apply_apply ω)⟩
    · rintro ⟨q, rfl⟩
      exact ⟨e.pull q, rfl⟩
  rw [StateSpace.count, StateSpace.count, h]
  exact LinearEquiv.finrank_map_eq L _

noncomputable def ballReading (k : ℕ) : (E k × ℝ) →ₗ[ℝ] ((ball k).states → ℝ) where
  toFun p ω := p.2 + inner ℝ p.1 (ω : E k)
  map_add' p p' := funext fun ω => by simp [inner_add_left]; ring
  map_smul' c p := funext fun ω => by simp [real_inner_smul_left]; ring

theorem ballReading_injective (k : ℕ) : Function.Injective (ballReading k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨b, a⟩ h
  have h0 : a = 0 := by
    simpa [ballReading] using congrFun h ⟨0, mem_closedBall_zero_iff.2 (by simp)⟩
  subst h0
  rcases eq_or_ne b 0 with rfl | hb
  · rfl
  · have hn : 0 < ‖b‖ := norm_pos_iff.2 hb
    have h1 := congrFun h ⟨‖b‖⁻¹ • b, mem_closedBall_zero_iff.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])⟩
    simp only [ballReading, LinearMap.coe_mk, AddHom.coe_mk, real_inner_smul_right,
      real_inner_self_eq_norm_sq, zero_add, Pi.zero_apply] at h1
    have : ‖b‖⁻¹ * ‖b‖ ^ 2 = ‖b‖ := by field_simp
    rw [this] at h1
    exact absurd h1 hn.ne'

theorem ballReading_range (k : ℕ) : LinearMap.range (ballReading k) = (ball k).readings := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨⟨b, a⟩, rfl⟩
    have : ballReading k (b, a) = (a - ∑ i, b i) • (Question.always (ball k)).yes +
        ∑ i, (2 * b i) • (axisQuestion i).yes := by
      funext ω
      simp only [ballReading, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, Pi.add_apply,
        Pi.smul_apply, Finset.sum_apply, Question.always, axisQuestion, smul_eq_mul, mul_one]
      have : ∀ i, 2 * b i * ((1 + (ω : E k) i) / 2) = b i + b i * (ω : E k) i := fun i => by ring
      simp only [this, sum_add_distrib]
      simp [mul_comm]
      ring
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  · rintro _ ⟨q, rfl⟩
    obtain ⟨a, b, -, h⟩ := ball_question q
    exact ⟨(b, a), funext fun ω => (h ω).symm⟩

theorem ball_count (k : ℕ) : (ball k).count = k + 1 := by
  rw [StateSpace.count, ← ballReading_range,
    LinearMap.finrank_range_of_inj (ballReading_injective k)]
  simp

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure LevelTheory (V : ℕ → Type*) [∀ N, AddCommGroup (V N)] [∀ N, Module ℝ (V N)] where
  system : ∀ N [NeZero N], StateSpace (V N)
  finite : ∀ N [NeZero N], FiniteDimensional ℝ (system N).readings
  pair : ∀ M N [NeZero M] [NeZero N], ReadByParts (system M) (system N) (system (M * N))
  grows : ∀ M N [NeZero M] [NeZero N], M < N → (system M).count < (system N).count

namespace LevelTheory

variable {V : ℕ → Type*} [∀ N, AddCommGroup (V N)] [∀ N, Module ℝ (V N)]

noncomputable def levelCount (Θ : LevelTheory V) (N : ℕ) : ℕ :=
  if h : N = 0 then 0 else have : NeZero N := ⟨h⟩; (Θ.system N).count

theorem levelCount_eq (Θ : LevelTheory V) (N : ℕ) [h : NeZero N] :
    Θ.levelCount N = (Θ.system N).count := dite_eq_right h.out

theorem parameterCount (Θ : LevelTheory V) : ParameterCount Θ.levelCount where
  mul M N hM hN := by
    have : NeZero M := ⟨hM.ne'⟩
    have : NeZero N := ⟨hN.ne'⟩
    have := Θ.finite M
    have := Θ.finite N
    rw [Θ.levelCount_eq, Θ.levelCount_eq, Θ.levelCount_eq, (Θ.pair M N).count_eq]
  lt M N hM hMN := by
    have : NeZero M := ⟨hM.ne'⟩
    have : NeZero N := ⟨(hM.trans hMN).ne'⟩
    rw [Θ.levelCount_eq, Θ.levelCount_eq]
    exact Θ.grows M N hMN

theorem exists_count_eq_pow (Θ : LevelTheory V) :
    ∃ r : ℕ, 0 < r ∧ ∀ N [NeZero N], (Θ.system N).count = N ^ r := by
  obtain ⟨r, hr, h⟩ := Θ.parameterCount.exists_pow
  exact ⟨r, hr, fun N _ => by rw [← Θ.levelCount_eq, h N (Nat.pos_of_ne_zero (NeZero.ne N))]⟩

theorem ball_dimension (Θ : LevelTheory V) {k : ℕ} (e : SameStates (Θ.system 2) (ball k)) :
    ∃ r : ℕ, 0 < r ∧ k = 2 ^ r - 1 :=
  question_count Θ.parameterCount (by rw [Θ.levelCount_eq, e.count_eq, ball_count])

theorem no_four_ball (Θ : LevelTheory V) : IsEmpty (SameStates (Θ.system 2) (ball 4)) := by
  refine ⟨fun e => ?_⟩
  have := one_or_three_le Θ.parameterCount (k := 4)
    (by rw [Θ.levelCount_eq, e.count_eq, ball_count])
  omega

end LevelTheory

end PhysProof.ItFromBit
