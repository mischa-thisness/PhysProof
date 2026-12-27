import PhysProof.Foundations.ItFromBit.BallMotions

/-! Why three questions, not seven — Two k-balls (k odd, or in a LevelTheory), read by parts. If continuous reversible local motions join all pure states and one motion correlates the pair, k = 3. Assumed; known: Masanes et al. (2014). -/

namespace PhysProof.ItFromBit

attribute [local simp] FourForm.swap_apply tens_apply form_apply dotWith_apply space_hat
  space_apply space_one

open Finset NormedSpace

namespace ReadByParts

section General

variable {V W U V' W' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup V'] [Module ℝ V'] [AddCommGroup W'] [Module ℝ W']
  {S : StateSpace V} {T : StateSpace W} {P : StateSpace U} {S' : StateSpace V'}
  {T' : StateSpace W'}

def MovesFirst (R : ReadByParts S T P) (φ : Motion S) (Φ : Motion P) : Prop :=
  ∀ t ρ q r, (R.both q r).yes (Φ.flow t ρ) = (R.both (φ.pull t q) r).yes ρ

def MovesSecond (R : ReadByParts S T P) (φ : Motion T) (Φ : Motion P) : Prop :=
  ∀ t ρ q r, (R.both q r).yes (Φ.flow t ρ) = (R.both q (φ.pull t r)).yes ρ

def TurnsFirst (R : ReadByParts S T P) : Prop := ∀ ω ω', S.Pure ω → S.Pure ω' →
  ∃ φ Φ t, φ.flow t ω = ω' ∧ R.MovesFirst φ Φ

def TurnsSecond (R : ReadByParts S T P) : Prop := ∀ τ τ', T.Pure τ → T.Pure τ' →
  ∃ φ Φ t, φ.flow t τ = τ' ∧ R.MovesSecond φ Φ

def Uncorrelated (R : ReadByParts S T P) (ρ : P.states) : Prop :=
  ∀ q r, (R.both q r).yes ρ =
    (R.both q (Question.always T)).yes ρ * (R.both (Question.always S) r).yes ρ

def Interacts (R : ReadByParts S T P) : Prop :=
  ∃ (Φ : Motion P) (t : ℝ) (ω : S.states) (τ : T.states), ¬R.Uncorrelated (Φ.flow t (R.prod ω τ))

def parts (R : ReadByParts S T P) (e : SameStates S S') (f : SameStates T T') :
    ReadByParts S' T' P where
  both q r := R.both (e.pull q) (f.pull r)
  prod ω τ := R.prod (e.toEquiv.symm ω) (f.toEquiv.symm τ)
  both_prod q r ω τ := by simp [R.both_prod, SameStates.pull]
  both_always ρ := R.both_always ρ
  left_given ρ r := by
    obtain ⟨c, ω, h⟩ := R.left_given ρ (f.pull r)
    exact ⟨c, e.toEquiv ω, fun q => h _⟩
  right_given ρ q := by
    obtain ⟨c, τ, h⟩ := R.right_given ρ (e.pull q)
    exact ⟨c, f.toEquiv τ, fun r => h _⟩
  parts_suffice ρ ρ' h := R.parts_suffice ρ ρ' fun q r => by
    have := h (e.symm.pull q) (f.symm.pull r)
    have e1 : e.pull (e.symm.pull q) = q :=
      Question.ext (funext fun ω => congrArg q.yes (e.toEquiv.symm_apply_apply ω))
    have e2 : f.pull (f.symm.pull r) = r :=
      Question.ext (funext fun ω => congrArg r.yes (f.toEquiv.symm_apply_apply ω))
    rwa [e1, e2] at this

theorem TurnsFirst.parts {R : ReadByParts S T P} (h : R.TurnsFirst) (e : SameStates S S')
    (f : SameStates T T') : (R.parts e f).TurnsFirst := by
  intro ω ω' hω hω'
  obtain ⟨φ, Φ, t, h1, h2⟩ := h _ _ (e.symm.pure hω) (e.symm.pure hω')
  refine ⟨e.move φ, Φ, t, ?_, fun t ρ q r => ?_⟩
  · change φ.flow t (e.toEquiv.symm ω) = e.toEquiv.symm ω' at h1
    change e.toEquiv (φ.flow t (e.toEquiv.symm ω)) = ω'
    rw [h1, Equiv.apply_symm_apply]
  · refine (h2 t ρ (e.pull q) (f.pull r)).trans ?_
    change _ = (R.both (e.pull ((e.move φ).pull t q)) (f.pull r)).yes ρ
    congr 2
    ext ω
    simp [SameStates.pull, Motion.pull, SameStates.move]

theorem TurnsSecond.parts {R : ReadByParts S T P} (h : R.TurnsSecond) (e : SameStates S S')
    (f : SameStates T T') : (R.parts e f).TurnsSecond := by
  intro ω ω' hω hω'
  obtain ⟨φ, Φ, t, h1, h2⟩ := h _ _ (f.symm.pure hω) (f.symm.pure hω')
  refine ⟨f.move φ, Φ, t, ?_, fun t ρ q r => ?_⟩
  · change φ.flow t (f.toEquiv.symm ω) = f.toEquiv.symm ω' at h1
    change f.toEquiv (φ.flow t (f.toEquiv.symm ω)) = ω'
    rw [h1, Equiv.apply_symm_apply]
  · refine (h2 t ρ (e.pull q) (f.pull r)).trans ?_
    change _ = (R.both (e.pull q) (f.pull ((f.move φ).pull t r))).yes ρ
    congr 2
    ext ω
    simp [SameStates.pull, Motion.pull, SameStates.move]

theorem Interacts.parts {R : ReadByParts S T P} (h : R.Interacts) (e : SameStates S S')
    (f : SameStates T T') : (R.parts e f).Interacts := by
  obtain ⟨Φ, t, ω, τ, h⟩ := h
  refine ⟨Φ, t, e.toEquiv ω, f.toEquiv τ, fun h' => h fun q r => ?_⟩
  have h1 := h' (e.symm.pull q) (f.symm.pull r)
  have e1 : e.pull (e.symm.pull q) = q :=
    Question.ext (funext fun ω => congrArg q.yes (e.toEquiv.symm_apply_apply ω))
  have e2 : f.pull (f.symm.pull r) = r :=
    Question.ext (funext fun ω => congrArg r.yes (f.toEquiv.symm_apply_apply ω))
  change (R.both (e.pull (e.symm.pull q)) (f.pull (f.symm.pull r))).yes (Φ.flow t (R.prod
    (e.toEquiv.symm (e.toEquiv ω)) (f.toEquiv.symm (f.toEquiv τ)))) =
    (R.both (e.pull (e.symm.pull q)) _).yes (Φ.flow t (R.prod
    (e.toEquiv.symm (e.toEquiv ω)) (f.toEquiv.symm (f.toEquiv τ)))) *
    (R.both _ (f.pull (f.symm.pull r))).yes (Φ.flow t (R.prod
    (e.toEquiv.symm (e.toEquiv ω)) (f.toEquiv.symm (f.toEquiv τ)))) at h1
  rw [e1, e2, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h1
  exact h1

end General

section Balls

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {k : ℕ} {P : StateSpace U}
  (R : ReadByParts (ball k) (ball k) P)

noncomputable def pick (o : Option (Fin k)) (f : Question (ball k) → ℝ) : ℝ :=
  o.elim (f (Question.always _)) fun i => 2 * f (axisQuestion i) - f (Question.always _)

theorem pick_eq {f : Question (ball k) → ℝ} {c : ℝ} {ω : (ball k).states}
    (h : ∀ q, f q = c * q.yes ω) (o : Option (Fin k)) : pick o f = c * stateRow ω o := by
  cases o
  · simp [pick, h, Question.always, stateRow, one, hat]
  · simp only [pick, Option.elim, h, axisQuestion, Question.always, stateRow, one, hat,
      Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    ring

theorem sum_pick {f : Question (ball k) → ℝ} {c : ℝ} {ω : (ball k).states}
    (h : ∀ q, f q = c * q.yes ω) {q : Question (ball k)} {ξ : Row (Fin k)}
    (hq : ∀ ω, q.yes ω = dot ξ (stateRow ω)) : f q = ∑ o, ξ o * pick o f := by
  rw [h, hq, dot, mul_sum]
  exact sum_congr rfl fun o _ => by rw [pick_eq h]; ring

noncomputable def table (ρ : P.states) : Table (Fin k) := fun p =>
  pick p.1 fun q => pick p.2 fun r => (R.both q r).yes ρ

theorem both_eq {q r : Question (ball k)} {ξ η : Row (Fin k)}
    (hq : ∀ ω, q.yes ω = dot ξ (stateRow ω)) (hr : ∀ ω, r.yes ω = dot η (stateRow ω))
    (ρ : P.states) : (R.both q r).yes ρ = ev ξ η (R.table ρ) := by
  obtain ⟨c, ω, h⟩ := R.left_given ρ r
  have h1 : ∀ q', (R.both q' r).yes ρ = ∑ o, η o * pick o fun r' => (R.both q' r').yes ρ :=
    fun q' => by
      obtain ⟨c, τ, h⟩ := R.right_given ρ q'
      exact sum_pick (f := fun r' => (R.both q' r').yes ρ) h hr
  rw [sum_pick (f := fun q' => (R.both q' r).yes ρ) h hq, ev_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun o _ => ?_
  have h2 : pick o (fun q' => (R.both q' r).yes ρ) = ∑ o', η o' * R.table ρ (o, o') := by
    simp only [table]
    cases o
    · exact h1 _
    · simp only [pick, Option.elim]
      rw [h1, h1, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun o' _ => by rw [mul_sub, mul_left_comm]; rfl
  rw [h2, mul_sum]
  exact sum_congr rfl fun o' _ => by ring

theorem always_row (ω : (ball k).states) :
    (Question.always (ball k)).yes ω = dot one (stateRow ω) := by
  simp [Question.always, dot_one, stateRow, one, hat]

theorem table_injective {ρ ρ' : P.states} (h : R.table ρ = R.table ρ') : ρ = ρ' :=
  R.parts_suffice ρ ρ' fun q r => by
    obtain ⟨ξ, hξ⟩ := exists_row q
    obtain ⟨η, hη⟩ := exists_row r
    rw [R.both_eq hξ hη, R.both_eq hξ hη, h]

theorem table_prod (ω τ : (ball k).states) :
    R.table (R.prod ω τ) = tens (stateRow ω) (stateRow τ) := by
  funext p
  have h : ∀ q, (pick p.2 fun r => (R.both q r).yes (R.prod ω τ)) = stateRow τ p.2 * q.yes ω :=
    fun q => by rw [pick_eq (c := q.yes ω) (fun r => R.both_prod q r ω τ), mul_comm]
  rw [table, pick_eq h, tens_apply, mul_comm]

theorem table_total (ρ : P.states) : ev one one (R.table ρ) = 1 := by
  rw [← R.both_eq always_row always_row, R.both_always]

noncomputable def facing (u : E k) (hu : ‖u‖ = 1) : Question (ball k) where
  yes ω := (1 + inner ℝ u (ω : E k)) / 2
  nonneg ω := by
    have := (abs_le.1 (abs_real_inner_le_norm u (ω : E k))).1
    rw [hu, one_mul] at this
    linarith [ball_norm_le ω]
  le_one ω := by
    have := (abs_le.1 (abs_real_inner_le_norm u (ω : E k))).2
    rw [hu, one_mul] at this
    linarith [ball_norm_le ω]
  yes_mix ω ω' a b ha hb hab := by
    simp only [StateSpace.mix, inner_add_right, inner_smul_right]
    linear_combination -hab / 2

theorem facing_row (u : E k) (hu : ‖u‖ = 1) (ω : (ball k).states) :
    (facing u hu).yes ω = dot ((1 / 2 : ℝ) • (one + hat u)) (stateRow ω) := by
  have h := dot_state_one u (ω : E k)
  have h2 : dot ((1 / 2 : ℝ) • (one + hat u)) (stateRow ω) =
      1 / 2 * dot (one + hat u) (one + hat (ω : E k)) := by
    simp only [dot, mul_sum, stateRow, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [h2, h, facing]
  ring

theorem table_chance (ρ : P.states) (u v : E k) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    0 ≤ ev (one + hat u) (one + hat v) (R.table ρ) := by
  have h := (R.both (facing u hu) (facing v hv)).nonneg ρ
  rw [R.both_eq (facing_row u hu) (facing_row v hv), map_smul ev, LinearMap.smul_apply,
    map_smul (ev (one + hat u)), smul_apply, smul_apply, smul_eq_mul, smul_eq_mul] at h
  linarith

theorem chanceTables : ChanceTables (closure (Set.range R.table)) where
  closed := isClosed_closure
  product_mem x y hx hy := subset_closure ⟨R.prod ⟨x, mem_closedBall_zero_iff.2 hx⟩
    ⟨y, mem_closedBall_zero_iff.2 hy⟩, R.table_prod _ _⟩
  total w hw := by
    have hc : IsClosed {w : Table (Fin k) | ev one one w = 1} :=
      isClosed_eq (ev one one).continuous continuous_const
    exact closure_minimal (by rintro _ ⟨ρ, rfl⟩; exact R.table_total ρ) hc hw
  chance w hw u v hu hv := by
    have hc : IsClosed {w : Table (Fin k) | 0 ≤ ev (one + hat u) (one + hat v) w} :=
      isClosed_le continuous_const (ev (one + hat u) (one + hat v)).continuous
    exact closure_minimal (by rintro _ ⟨ρ, rfl⟩; exact R.table_chance ρ u v hu hv) hc hw

theorem table_entry (p : Option (Fin k) × Option (Fin k)) :
    ∃ (a : Fin 4 → ℝ) (s : Fin 4 → Question P), ∀ ρ, R.table ρ p = ∑ i, a i * (s i).yes ρ := by
  rcases p with ⟨_ | i, _ | j⟩
  · exact ⟨![1, 0, 0, 0], fun _ => R.both (Question.always _) (Question.always _), fun ρ => by
      simp [table, pick, Fin.sum_univ_four]⟩
  · exact ⟨![2, -1, 0, 0], ![R.both (Question.always _) (axisQuestion j),
      R.both (Question.always _) (Question.always _),
      R.both (Question.always _) (Question.always _),
      R.both (Question.always _) (Question.always _)], fun ρ => by
        simp [table, pick, Fin.sum_univ_four]; ring⟩
  · exact ⟨![2, -1, 0, 0], ![R.both (axisQuestion i) (Question.always _),
      R.both (Question.always _) (Question.always _),
      R.both (Question.always _) (Question.always _),
      R.both (Question.always _) (Question.always _)], fun ρ => by
        simp [table, pick, Fin.sum_univ_four]; ring⟩
  · exact ⟨![4, -2, -2, 1], ![R.both (axisQuestion i) (axisQuestion j),
      R.both (axisQuestion i) (Question.always _), R.both (Question.always _) (axisQuestion j),
      R.both (Question.always _) (Question.always _)], fun ρ => by
        simp [table, pick, Fin.sum_univ_four]; ring⟩

theorem exists_functional (s : Question P) :
    ∃ L : Table (Fin k) →ₗ[ℝ] ℝ, ∀ ρ, s.yes ρ = L (R.table ρ) := by
  have hmem := mem_span_of_separates (S := P) (fun p ρ => R.table ρ p)
    (Submodule.subset_span ⟨(none, none), funext fun ρ => R.both_always ρ⟩)
    (fun p => by
      obtain ⟨a, s, h⟩ := R.table_entry p
      rw [show (fun ρ => R.table ρ p) = ∑ i, a i • (s i).yes from funext fun ρ => by simp [h]]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨s i, rfl⟩))
    (fun ρ ρ' h => R.table_injective (funext h)) s
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
  refine ⟨∑ p, c p • LinearMap.proj p, fun ρ => ?_⟩
  rw [← hc]
  simp

theorem span_table [NeZero k] : Submodule.span ℝ (Set.range R.table) = ⊤ := by
  have h : ∀ ζ θ : Row (Fin k), tens ζ θ ∈ Submodule.span ℝ (Set.range R.table) := by
    intro ζ θ
    have hζ : ζ ∈ Submodule.span ℝ (Set.range (stateRow (k := k))) :=
      (span_stateRow (k := k)) ▸ Submodule.mem_top
    have hθ : θ ∈ Submodule.span ℝ (Set.range (stateRow (k := k))) :=
      (span_stateRow (k := k)) ▸ Submodule.mem_top
    induction hζ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ω, rfl⟩ := hx
      induction hθ using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨τ, rfl⟩ := hx
        exact Submodule.subset_span ⟨_, R.table_prod ω τ⟩
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx
  refine eq_top_iff.2 fun w _ => ?_
  rw [table_eq w]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
  · exact Submodule.smul_mem _ _ (h _ _)
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h _ _)
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h _ _)
  · exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (h _ _)

theorem exists_table_generator [NeZero k] (Φ : Motion P) :
    ∃ X : Table (Fin k) →L[ℝ] Table (Fin k),
      (∀ t ρ, R.table (Φ.flow t ρ) = exp (t • X) (R.table ρ)) ∧
        Keeps (closure (Set.range R.table)) X := by
  obtain ⟨X, hX⟩ := exists_generator_of_chart R.table R.span_table Φ.flow Φ.flow_zero Φ.flow_add
    (fun t => by
      have : ∀ p, ∃ L : Table (Fin k) →ₗ[ℝ] ℝ, ∀ ρ, R.table (Φ.flow t ρ) p = L (R.table ρ) := by
        intro p
        obtain ⟨a, s, h⟩ := R.table_entry p
        choose L hL using fun i => R.exists_functional (Φ.pull t (s i))
        refine ⟨∑ i, a i • L i, fun ρ => ?_⟩
        rw [h]
        simp [← hL, Motion.pull]
      choose L hL using this
      exact ⟨LinearMap.pi L, fun ρ => funext fun p => hL p ρ⟩)
    (fun ρ => continuous_pi fun p => by
      obtain ⟨a, s, h⟩ := R.table_entry p
      simp only [h]
      exact continuous_finsetSum _ fun i _ => continuous_const.mul (Φ.continuous_yes (s i) ρ))
  refine ⟨X, hX, fun t w hw => ?_⟩
  have h : Set.MapsTo (exp (t • X) : Table (Fin k) →L[ℝ] Table (Fin k))
      (Set.range R.table) (Set.range R.table) := by
    rintro _ ⟨ρ, rfl⟩
    exact ⟨_, hX t ρ⟩
  exact h.closure (exp (t • X) : Table (Fin k) →L[ℝ] Table (Fin k)).continuous hw

theorem tens_ext [NeZero k] {X : Table (Fin k) →L[ℝ] Table (Fin k)}
    {B : Row (Fin k) →ₗ[ℝ] Row (Fin k) →ₗ[ℝ] Table (Fin k)}
    (h : ∀ ω τ, X (tens (stateRow ω) (stateRow τ)) = B (stateRow ω) (stateRow τ))
    (ζ θ : Row (Fin k)) : X (tens ζ θ) = B ζ θ := by
  have hB : tens.compr₂ X.toLinearMap = B := by
    refine LinearMap.ext_on_range span_stateRow fun ω => ?_
    exact LinearMap.ext_on_range span_stateRow fun τ => h ω τ
  rw [← hB]
  rfl

theorem hasDerivAt_unique {X : Table (Fin k) →L[ℝ] Table (Fin k)} {w w' : Table (Fin k)}
    {f : ℝ → Table (Fin k)} (h : ∀ t, exp (t • X) w = f t) (hf : HasDerivAt f w' 0) : X w = w' := by
  have h1 := hasDerivAt_exp_apply X w 0
  rw [zero_smul, exp_zero, funext h] at h1
  exact h1.unique hf

theorem generator_first [NeZero k] {φ : Motion (ball k)} {Φ : Motion P} (h : R.MovesFirst φ Φ)
    {Y : Row (Fin k) →L[ℝ] Row (Fin k)} {A : Module.End ℝ (E k)} (hY : Turning φ Y A)
    {X : Table (Fin k) →L[ℝ] Table (Fin k)}
    (hX : ∀ t ρ, R.table (Φ.flow t ρ) = exp (t • X) (R.table ρ)) (ζ θ : Row (Fin k)) :
    X (tens ζ θ) = tens (Y ζ) θ := by
  refine tens_ext (B := tens.comp Y.toLinearMap) (fun ω τ => ?_) ζ θ
  refine hasDerivAt_unique (f := fun t => tens (exp (t • Y) (stateRow ω)) (stateRow τ))
    (fun t => ?_) ?_
  · have h1 : Φ.flow t (R.prod ω τ) = R.prod (φ.flow t ω) τ := R.parts_suffice _ _ fun q r => by
      rw [h, R.both_prod, R.both_prod]; rfl
    rw [← R.table_prod, ← hX, h1, R.table_prod, hY.flow]
  · have h1 := hasDerivAt_exp_apply Y (stateRow ω) 0
    refine hasDerivAt_pi.2 fun p => ?_
    simpa using HasDerivAt.mul_const (hasDerivAt_pi.1 h1 p.1) (stateRow τ p.2)

theorem generator_second [NeZero k] {φ : Motion (ball k)} {Φ : Motion P} (h : R.MovesSecond φ Φ)
    {Y : Row (Fin k) →L[ℝ] Row (Fin k)} {A : Module.End ℝ (E k)} (hY : Turning φ Y A)
    {X : Table (Fin k) →L[ℝ] Table (Fin k)}
    (hX : ∀ t ρ, R.table (Φ.flow t ρ) = exp (t • X) (R.table ρ)) (ζ θ : Row (Fin k)) :
    X (tens ζ θ) = tens ζ (Y θ) := by
  refine tens_ext (B := tens.compl₂ Y.toLinearMap) (fun ω τ => ?_) ζ θ
  refine hasDerivAt_unique (f := fun t => tens (stateRow ω) (exp (t • Y) (stateRow τ)))
    (fun t => ?_) ?_
  · have h1 : Φ.flow t (R.prod ω τ) = R.prod ω (φ.flow t τ) := R.parts_suffice _ _ fun q r => by
      rw [h, R.both_prod, R.both_prod]; rfl
    rw [← R.table_prod, ← hX, h1, R.table_prod, hY.flow]
  · have h1 := hasDerivAt_exp_apply Y (stateRow τ) 0
    refine hasDerivAt_pi.2 fun p => ?_
    simpa using HasDerivAt.const_mul (stateRow ω p.1) (hasDerivAt_pi.1 h1 p.2)

theorem turnsLeft_of {φ : Motion (ball k)} {Y : Row (Fin k) →L[ℝ] Row (Fin k)}
    {A : Module.End ℝ (E k)} (hY : Turning φ Y A) {h : FourForm (Fin k)}
    (e : ∀ ξ η ζ θ, h ξ η ζ θ = dot ξ (Y ζ) * dot η θ) : TurnsLeft h A := by
  have h1 : dot (one : Row (Fin k)) one = 1 := by simp [dot_one, one]
  have h2 : ∀ x : E k, dot one (hat x) = 0 := fun x => by simp [dot_one, hat]
  have h3 : ∀ x : E k, dot (hat x) one = 0 := fun x => by simp [dot_hat]
  have h4 : ∀ ζ, dot one (Y ζ) = 0 := fun ζ => by
    rw [row_eq ζ, map_add, map_smul, hY.one, hY.hat, smul_zero, zero_add, h2]
  have h5 : ∀ ξ : Row (Fin k), dot ξ 0 = 0 := fun ξ => by simp [dot]
  constructor <;> intros <;>
    simp [e, h1, h2, h3, h4, h5, hY.one, hY.hat, dot_hat]

theorem adjoin_first (hodd : Odd k) (h : R.TurnsFirst) :
    Algebra.adjoin ℝ (leftTurns (ChanceTables.generators (closure (Set.range R.table)))) = ⊤ := by
  have : NeZero k := ⟨hodd.pos.ne'⟩
  let 𝒜 : Set (Module.End ℝ (E k)) := {A | A ∈ leftTurns (ChanceTables.generators
    (closure (Set.range R.table))) ∧ ∀ x y, inner ℝ (A x) y = -inner ℝ x (A y)}
  refine eq_top_iff.2 (le_trans (ge_of_eq ?_) (Algebra.adjoin_mono (s := 𝒜) fun A hA => hA.1))
  refine adjoin_turnings_eq_top hodd 𝒜 (fun A hA => hA.2) fun ω ω' hω hω' => ?_
  obtain ⟨φ, Φ, t, ht, hm⟩ := h ω ω' (ball_pure hω) (ball_pure hω')
  obtain ⟨Y, A, hY⟩ := exists_turning φ
  obtain ⟨X, hX, hK⟩ := R.exists_table_generator Φ
  refine ⟨φ, Y, t, A, ⟨⟨form X, ⟨X, hK, rfl⟩, turnsLeft_of hY fun ξ η ζ θ => ?_⟩, hY.skew⟩, hY, ht⟩
  rw [form_apply, R.generator_first hm hY hX, ev_tens]

theorem adjoin_second (hodd : Odd k) (h : R.TurnsSecond) :
    Algebra.adjoin ℝ (leftTurns (FourForm.swap ⁻¹'
      ChanceTables.generators (closure (Set.range R.table)))) = ⊤ := by
  have : NeZero k := ⟨hodd.pos.ne'⟩
  let 𝒜 : Set (Module.End ℝ (E k)) := {A | A ∈ leftTurns (FourForm.swap ⁻¹'
    ChanceTables.generators (closure (Set.range R.table))) ∧
      ∀ x y, inner ℝ (A x) y = -inner ℝ x (A y)}
  refine eq_top_iff.2 (le_trans (ge_of_eq ?_) (Algebra.adjoin_mono (s := 𝒜) fun A hA => hA.1))
  refine adjoin_turnings_eq_top hodd 𝒜 (fun A hA => hA.2) fun ω ω' hω hω' => ?_
  obtain ⟨φ, Φ, t, ht, hm⟩ := h ω ω' (ball_pure hω) (ball_pure hω')
  obtain ⟨Y, A, hY⟩ := exists_turning φ
  obtain ⟨X, hX, hK⟩ := R.exists_table_generator Φ
  refine ⟨φ, Y, t, A, ⟨⟨(form X).swap, ⟨X, hK, (swap_swap _).symm⟩,
    turnsLeft_of hY fun ξ η ζ θ => ?_⟩, hY.skew⟩, hY, ht⟩
  rw [FourForm.swap_apply, form_apply, R.generator_second hm hY hX, ev_tens, mul_comm]

noncomputable def firstPart (q : FourForm (Fin k)) : Row (Fin k) →L[ℝ] Row (Fin k) :=
  LinearMap.toContinuousLinearMap (hat ∘ₗ ((WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toLinearMap ∘ₗ
    LinearMap.pi fun i => ((q (hat (axis i)) one).flip one) ∘ₗ hat) ∘ₗ space)

theorem dot_firstPart (q : FourForm (Fin k)) (ξ ζ : Row (Fin k)) :
    dot ξ (firstPart q ζ) = q (hat (space ξ)) one (hat (space ζ)) one := by
  rw [← FlowAlgebra.sum_first q one (hat (space ζ)) one (space ξ), dot, Fintype.sum_option]
  rw [show firstPart q ζ none = 0 from rfl, mul_zero, zero_add]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem dot_eq (ξ ζ : Row (Fin k)) :
    dot ξ ζ = ξ none * ζ none + inner ℝ (space ξ) (space ζ) := by
  rw [dot, Fintype.sum_option, PiLp.inner_apply]
  simp [mul_comm]

theorem eq_parts [NeZero k] {G : Set (FourForm (Fin k))} (hG : FlowAlgebra G) {q : FourForm (Fin k)}
    (hq : q ∈ G) (h1 : ∀ w x y, q (hat w) one (hat x) (hat y) = 0)
    (h2 : ∀ w x y, q one (hat w) (hat x) (hat y) = 0) (ξ η ζ θ : Row (Fin k)) :
    q ξ η ζ θ = dot ξ (firstPart q ζ) * dot η θ + dot ξ ζ * dot η (firstPart q.swap θ) := by
  obtain ⟨q₂, h⟩ := hG.chances q hq
  have a := h.total_zero (space ζ) (space θ)
  have b := h.right_all (space ξ) (space ζ) (space η)
  have b' := (h.right_all (space ξ) (space ζ) (space θ)).2.1
  have c := h.left_all (space η) (space ξ) (space θ)
  have d := hG.split hq (space ξ) (space η) (space ζ) (space θ)
  have c' := (h.left_all 0 (space ξ) (space η)).2.2.2.1
  rw [dot_firstPart, dot_firstPart, FourForm.swap_apply, dot_eq η θ, dot_eq ξ ζ]
  conv_lhs => rw [row_eq ξ, row_eq η, row_eq ζ, row_eq θ]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h1, h2, a,
    b.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2.2, c.2.1, c.2.2.2.1, c', c.2.2.2.2.2.2, d]
  ring

theorem coupling_of_interacts [NeZero k] (h : R.Interacts) :
    ∃ q ∈ ChanceTables.generators (closure (Set.range R.table)), ∃ w x y,
      q (hat w) one (hat x) (hat y) ≠ 0 ∨ q one (hat w) (hat x) (hat y) ≠ 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨Φ, t, ω, τ, h⟩ := h
  refine h fun q r => ?_
  obtain ⟨X, hX, hK⟩ := R.exists_table_generator Φ
  have hq := hne (form X) ⟨X, hK, rfl⟩
  have h1 : ∀ ζ θ, X (tens ζ θ) =
      tens (firstPart (form X) ζ) θ + tens ζ (firstPart (form X).swap θ) := fun ζ θ => by
    have h2 : ∀ ξ η, ev ξ η (X (tens ζ θ)) = ev ξ η (tens (firstPart (form X) ζ) θ +
        tens ζ (firstPart (form X).swap θ)) := fun ξ η => by
      rw [map_add, ev_tens, ev_tens, ← form_apply]
      exact eq_parts R.chanceTables.flowAlgebra ⟨X, hK, rfl⟩ (fun w x y => (hq w x y).1)
        (fun w x y => (hq w x y).2) ξ η ζ θ
    rw [table_eq (X (tens ζ θ)), table_eq (tens (firstPart (form X) ζ) θ + _)]
    simp only [h2]
  have h2 := hX t (R.prod ω τ)
  rw [R.table_prod, exp_tens X _ _ h1] at h2
  obtain ⟨ξ, hξ⟩ := exists_row q
  obtain ⟨η, hη⟩ := exists_row r
  have h3 := R.table_total (Φ.flow t (R.prod ω τ))
  rw [h2, ev_tens] at h3
  rw [R.both_eq hξ hη, R.both_eq hξ always_row, R.both_eq always_row hη, h2, ev_tens, ev_tens,
    ev_tens]
  linear_combination (-(dot ξ (exp (t • firstPart (form X)) (stateRow ω)) *
    dot η (exp (t • firstPart (form X).swap) (stateRow τ)))) * h3

theorem dimension_eq_three (hodd : Odd k) (h₁ : R.TurnsFirst) (h₂ : R.TurnsSecond)
    (h : R.Interacts) : k = 3 := by
  have : NeZero k := ⟨hodd.pos.ne'⟩
  obtain ⟨q, hq, w, x, y, hne⟩ := R.coupling_of_interacts h
  simpa using R.chanceTables.flowAlgebra.card_eq_three (R.adjoin_first hodd h₁)
    (R.adjoin_second hodd h₂) hq hne

end Balls

end ReadByParts

theorem LevelTheory.three_questions {V : ℕ → Type*} [∀ N, AddCommGroup (V N)]
    [∀ N, Module ℝ (V N)] (Θ : LevelTheory V) {k : ℕ} (e : SameStates (Θ.system 2) (ball k))
    (h₁ : (Θ.pair 2 2).TurnsFirst) (h₂ : (Θ.pair 2 2).TurnsSecond)
    (h : (Θ.pair 2 2).Interacts) : k = 3 := by
  obtain ⟨r, hr, hk⟩ := Θ.ball_dimension e
  have hodd : Odd k := by
    rw [hk]
    exact Nat.Even.sub_odd Nat.one_le_two_pow ((Nat.even_pow.2 ⟨even_two, hr.ne'⟩)) odd_one
  exact ((Θ.pair 2 2).parts e e).dimension_eq_three hodd (h₁.parts e e) (h₂.parts e e)
    (h.parts e e)

end PhysProof.ItFromBit
