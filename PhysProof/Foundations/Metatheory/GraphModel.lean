import PhysProof.ThirdParty.DeepMind.Lean4Lean.Metatheory
import PhysProof.Util.AssertPureKernel
import Mathlib.Logic.Equiv.Finset
import Mathlib.Topology.Constructions

/-! Graph Model — Scott's graph model validates every typing rule of the Lean4Lean fragment. -/

namespace PhysProof.GraphModel

open PhysProof.ThirdParty.DeepMind.Lean4Lean

abbrev Dom : Type := ℕ → Prop

def pr : Finset ℕ × ℕ ≃ ℕ := Denumerable.eqv (Finset ℕ × ℕ)

def app (F x : Dom) : Dom := fun m => ∃ s : Finset ℕ, (∀ t ∈ s, x t) ∧ F (pr (s, m))

def lam (f : Dom → Dom) : Dom := fun k => f (fun t => t ∈ (pr.symm k).1) (pr.symm k).2

theorem lam_pr (f : Dom → Dom) (s : Finset ℕ) (m : ℕ) :
    lam f (pr (s, m)) = f (fun t => t ∈ s) m := by
  simp only [lam, Equiv.symm_apply_apply]

theorem exists_finset_of_isOpen {U : Set Dom} (hU : IsOpen U) {x : Dom} (hx : x ∈ U) :
    ∃ s : Finset ℕ, (∀ t ∈ s, x t) ∧ ∀ y : Dom, (∀ t ∈ s, y t) → y ∈ U := by
  classical
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hU x hx
  refine ⟨I.filter x, fun t ht => (Finset.mem_filter.mp ht).2, fun y hy => hsub fun a ha => ?_⟩
  obtain ⟨hopen, hmem⟩ := hu a ha
  by_cases hxa : x a
  · have hya : y a := hy a (Finset.mem_filter.mpr ⟨ha, hxa⟩)
    rwa [show y a = x a from propext ⟨fun _ => hxa, fun _ => hya⟩]
  · have hF : False ∈ u a := by
      rwa [show x a = False from propext ⟨hxa, False.elim⟩] at hmem
    have huniv := hopen.mem_nhds hF
    rw [nhds_false, Filter.mem_top] at huniv
    rw [huniv]
    exact Set.mem_univ _

theorem app_lam {f : Dom → Dom} (hf : Continuous f) (x : Dom) : app (lam f) x = f x := by
  funext m
  have hopen : IsOpen {y : Dom | f y m} := continuous_Prop.mp ((continuous_apply m).comp hf)
  refine propext ⟨?_, fun h => ?_⟩
  · rintro ⟨s, hs, hF⟩
    rw [lam_pr] at hF
    obtain ⟨s', hs', hall⟩ := exists_finset_of_isOpen hopen hF
    exact hall x fun t ht => hs t (hs' t ht)
  · obtain ⟨s, hs, hall⟩ := exists_finset_of_isOpen hopen h
    refine ⟨s, hs, ?_⟩
    rw [lam_pr]
    exact hall _ fun t ht => ht

theorem app_mono (F : Dom) {x y : Dom} (h : x ≤ y) : app F x ≤ app F y :=
  fun _ ⟨s, hs, hF⟩ => ⟨s, fun t ht => h t (hs t ht), hF⟩

section Continuity

variable {α : Type*} [TopologicalSpace α]

theorem continuous_app {F x : α → Dom} (hF : Continuous F) (hx : Continuous x) :
    Continuous fun a => app (F a) (x a) := by
  refine continuous_pi fun m => continuous_Prop.mpr ?_
  have hset : {a | app (F a) (x a) m} =
      ⋃ s : Finset ℕ, (⋂ t ∈ s, {a | x a t}) ∩ {a | F a (pr (s, m))} := by
    ext a
    simp [app]
  rw [hset]
  refine isOpen_iUnion fun s => (isOpen_biInter_finset fun t _ => ?_).inter ?_
  · exact continuous_Prop.mp ((continuous_apply t).comp hx)
  · exact continuous_Prop.mp ((continuous_apply (pr (s, m))).comp hF)

theorem continuous_lam {f : α → Dom → Dom} (hf : ∀ x, Continuous fun a => f a x) :
    Continuous fun a => lam (f a) :=
  continuous_pi fun k => (continuous_apply (pr.symm k).2).comp (hf _)

def grow (d x : Dom) : ℕ → Dom
  | 0 => x
  | n + 1 => fun m => grow d x n m ∨ app d (grow d x n) m

def cl (d x : Dom) : Dom := fun m => ∃ n, grow d x n m

theorem continuous_grow {d x : α → Dom} (hd : Continuous d) (hx : Continuous x) (n : ℕ) :
    Continuous fun a => grow (d a) (x a) n := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    refine continuous_pi fun m => continuous_Prop.mpr ?_
    exact (continuous_Prop.mp ((continuous_apply m).comp ih)).union
      (continuous_Prop.mp ((continuous_apply m).comp (continuous_app hd ih)))

theorem continuous_cl {d x : α → Dom} (hd : Continuous d) (hx : Continuous x) :
    Continuous fun a => cl (d a) (x a) := by
  refine continuous_pi fun m => continuous_Prop.mpr ?_
  have hset : {a | cl (d a) (x a) m} = ⋃ n, {a | grow (d a) (x a) n m} := by
    ext a
    simp [cl]
  rw [hset]
  exact isOpen_iUnion fun n =>
    continuous_Prop.mp ((continuous_apply m).comp (continuous_grow hd hx n))

end Continuity

def Mem (x d : Dom) : Prop := app d x ≤ x

theorem le_cl (d x : Dom) : x ≤ cl d x := fun _ h => ⟨0, h⟩

theorem grow_mono (d x : Dom) {n k : ℕ} (h : n ≤ k) : grow d x n ≤ grow d x k := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact fun m hm => Or.inl (ih m hm)

theorem mem_cl (d x : Dom) : Mem (cl d x) d := by
  rintro m ⟨s, hs, hd⟩
  choose! n hn using hs
  refine ⟨s.sup n + 1, Or.inr ⟨s, fun t ht => ?_, hd⟩⟩
  exact grow_mono d x (Finset.le_sup ht) t (hn t ht)

theorem cl_eq {d x : Dom} (h : Mem x d) : cl d x = x := by
  refine le_antisymm ?_ (le_cl d x)
  rintro m ⟨n, hn⟩
  induction n generalizing m with
  | zero => exact hn
  | succ n ih =>
    rcases hn with hn | hn
    · exact ih m hn
    · exact h m (app_mono d (fun t ht => ih t ht) m hn)

def norm (A : Dom) (F : Dom → Dom) (f : Dom) : Dom :=
  lam fun x => cl (F (cl A x)) (app f (cl A x))

def pi (A : Dom) (F : Dom → Dom) : Dom := lam (norm A F)

theorem continuous_norm_body {F : Dom → Dom} (A f : Dom) (hF : Continuous F) :
    Continuous fun x => cl (F (cl A x)) (app f (cl A x)) := by
  have hA : Continuous fun x => cl A x := continuous_cl continuous_const continuous_id
  exact continuous_cl (hF.comp hA) (continuous_app continuous_const hA)

theorem continuous_norm (A : Dom) (F : Dom → Dom) : Continuous (norm A F) :=
  continuous_lam fun _ =>
    continuous_cl continuous_const (continuous_app continuous_id continuous_const)

theorem le_norm (A : Dom) (F : Dom → Dom) (f : Dom) : f ≤ norm A F f := by
  intro k hk
  obtain ⟨⟨s, m⟩, rfl⟩ := pr.surjective k
  rw [norm, lam_pr]
  exact le_cl _ _ m ⟨s, fun t ht => le_cl A _ t ht, hk⟩

theorem norm_eq {A : Dom} {F : Dom → Dom} {f : Dom} (hf : Mem f (pi A F)) : norm A F f = f := by
  refine le_antisymm ?_ (le_norm A F f)
  have h : app (pi A F) f ≤ f := hf
  rwa [pi, app_lam (continuous_norm A F)] at h

theorem mem_app {A a f : Dom} {F : Dom → Dom} (hF : Continuous F) (hf : Mem f (pi A F))
    (ha : Mem a A) : Mem (app f a) (F a) := by
  have h : app f a = cl (F a) (app f a) := by
    conv_lhs => rw [← norm_eq hf, norm, app_lam (continuous_norm_body A f hF), cl_eq ha]
  rw [h]
  exact mem_cl _ _

theorem lam_app_eq {A f : Dom} {F : Dom → Dom} (hF : Continuous F) (hf : Mem f (pi A F)) :
    lam (fun x => app f (cl A x)) = f := by
  conv_rhs => rw [← norm_eq hf, norm]
  congr 1
  funext x
  exact (cl_eq (mem_app hF hf (mem_cl A x))).symm

theorem mem_lam {A : Dom} {F g : Dom → Dom} (hg : Continuous g)
    (h : ∀ x, Mem x A → Mem (g x) (F x)) : Mem (lam fun x => g (cl A x)) (pi A F) := by
  have hA : Continuous fun x => cl A x := continuous_cl continuous_const continuous_id
  have hn : norm A F (lam fun x => g (cl A x)) = lam fun x => g (cl A x) := by
    rw [norm]
    congr 1
    funext x
    rw [app_lam (f := fun x => g (cl A x)) (hg.comp hA), cl_eq (mem_cl A x)]
    exact cl_eq (h _ (mem_cl A x))
  rw [Mem, pi, app_lam (continuous_norm A F), hn]

def srt : ℕ → Dom
  | 0 => fun j => (pr.symm j).1 = ∅
  | k + 1 => fun j => j = pr ({k}, k)

theorem mem_srt_succ (x : Dom) (k : ℕ) : Mem x (srt (k + 1)) := by
  rintro m ⟨s, hs, hd⟩
  have h : (s, m) = ({k}, k) := pr.injective hd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact hs m (Finset.mem_singleton_self m)

theorem mem_srt_zero {x : Dom} (h : Mem x (srt 0)) : x = ⊤ := by
  funext m
  refine propext ⟨fun _ => trivial, fun _ =>
    h m ⟨∅, fun t ht => absurd ht (Finset.notMem_empty t), ?_⟩⟩
  simp only [srt, Equiv.symm_apply_apply]

theorem cl_top (x : Dom) : cl ⊤ x = ⊤ := by
  funext m
  exact propext ⟨fun _ => trivial, fun _ => mem_cl ⊤ x m
    ⟨∅, fun t ht => absurd ht (Finset.notMem_empty t), trivial⟩⟩

theorem pi_congr {A : Dom} {F G : Dom → Dom} (h : ∀ x, Mem x A → cl (F x) = cl (G x)) :
    pi A F = pi A G := by
  have hn : norm A F = norm A G := by
    funext f
    exact congrArg lam (funext fun x => by rw [h _ (mem_cl A x)])
  rw [pi, pi, hn]

theorem pi_eq_top {A : Dom} {F : Dom → Dom} (h : ∀ x, Mem x A → F x = ⊤) : pi A F = ⊤ := by
  have hn : norm A F = fun _ => ⊤ := by
    funext f
    have hbody : (fun x => cl (F (cl A x)) (app f (cl A x))) = fun _ => ⊤ := by
      funext x
      rw [h _ (mem_cl A x), cl_top]
    rw [norm, hbody]
    rfl
  rw [pi, hn]
  rfl

theorem srt_injective : Function.Injective srt := by
  have h0 : ∀ k, srt 0 ≠ srt (k + 1) := by
    intro k h
    have hk : srt 0 (pr ({k}, k)) := by
      rw [h]
      rfl
    simp [srt] at hk
  intro a b h
  rcases a with - | a <;> rcases b with - | b
  · rfl
  · exact absurd h (h0 b)
  · exact absurd h.symm (h0 a)
  · have ha : srt (b + 1) (pr ({a}, a)) := by
      rw [← h]
      rfl
    have := (Prod.mk.inj (pr.injective ha)).2
    rw [this]

theorem srt_ne_pi (k : ℕ) (A : Dom) (F : Dom → Dom) : srt k ≠ pi A F := by
  intro h
  have hpi : ∀ j, srt k (pr ({j}, j)) := by
    intro j
    rw [h, pi, lam_pr]
    exact le_norm A F _ j (Finset.mem_singleton_self j)
  rcases k with - | k
  · have := hpi 0
    simp [srt] at this
  · have := (Prod.mk.inj (pr.injective (hpi (k + 1)))).2
    omega

def push (x : Dom) (ρ : ℕ → Dom) : ℕ → Dom
  | 0 => x
  | i + 1 => ρ i

theorem continuous_push {α : Type*} [TopologicalSpace α] {x : α → Dom} {ρ : α → ℕ → Dom}
    (hx : Continuous x) (hρ : Continuous ρ) : Continuous fun a => push (x a) (ρ a) :=
  continuous_pi fun i => by
    rcases i with - | i
    · exact hx
    · exact (continuous_apply i).comp hρ

def den (v : ℕ → ℕ) (C : Lean.Name → List ℕ → Dom) : VExpr → (ℕ → Dom) → Dom
  | .bvar i, ρ => ρ i
  | .sort l, _ => srt (l.eval v)
  | .const c ls, _ => C c (ls.map (·.eval v))
  | .app f a, ρ => app (den v C f ρ) (den v C a ρ)
  | .lam A e, ρ => lam fun x => den v C e (push (cl (den v C A ρ) x) ρ)
  | .forallE A B, ρ => pi (den v C A ρ) fun x => den v C B (push x ρ)

section Denotation

variable (v : ℕ → ℕ) (C : Lean.Name → List ℕ → Dom)

theorem continuous_den (e : VExpr) : Continuous (den v C e) := by
  induction e with
  | bvar i => exact continuous_apply i
  | sort l => exact continuous_const
  | const c ls => exact continuous_const
  | app f a hf ha => exact continuous_app hf ha
  | lam A e hA he =>
    exact continuous_lam fun x =>
      he.comp (continuous_push (continuous_cl hA continuous_const) continuous_id)
  | forallE A B hA hB =>
    refine continuous_lam fun f => continuous_lam fun x => ?_
    have hx : Continuous fun ρ => cl (den v C A ρ) x := continuous_cl hA continuous_const
    exact continuous_cl (hB.comp (continuous_push hx continuous_id))
      (continuous_app continuous_const hx)

theorem continuous_den_push (e : VExpr) (ρ : ℕ → Dom) :
    Continuous fun x => den v C e (push x ρ) :=
  (continuous_den v C e).comp (continuous_push continuous_id continuous_const)

theorem den_liftN (e : VExpr) (n k : ℕ) (ρ : ℕ → Dom) :
    den v C (e.liftN n k) ρ = den v C e fun i => if i < k then ρ i else ρ (i + n) := by
  have hpush : ∀ (k : ℕ) (ρ : ℕ → Dom) (x : Dom),
      (fun i => if i < k + 1 then push x ρ i else push x ρ (i + n)) =
        push x fun i => if i < k then ρ i else ρ (i + n) := by
    intro k ρ x
    funext i
    rcases i with - | i
    · rfl
    · simp only [push, Nat.add_lt_add_iff_right, Nat.add_right_comm i 1 n]
  induction e generalizing k ρ with
  | bvar i =>
    by_cases h : i < k <;> simp [VExpr.liftN, den, h]
  | sort l => rfl
  | const c ls => rfl
  | app f a hf ha => simp only [VExpr.liftN_app, den, hf, ha]
  | lam A e hA he => simp only [VExpr.liftN_lam, den, hA, he, hpush]
  | forallE A B hA hB => simp only [VExpr.liftN_forallE, den, hA, hB, hpush]

theorem den_lift (e : VExpr) (ρ : ℕ → Dom) :
    den v C e.lift ρ = den v C e fun i => ρ (i + 1) := by
  simp only [VExpr.lift, den_liftN, Nat.not_lt_zero, ite_false]

theorem den_inst (e a : VExpr) (k : ℕ) (ρ : ℕ → Dom) :
    den v C (e.inst a k) ρ = den v C e fun i =>
      if i < k then ρ i else if i = k then den v C a (fun j => ρ (j + k)) else ρ (i - 1) := by
  have hpush : ∀ (k : ℕ) (ρ : ℕ → Dom) (x : Dom),
      (fun i => if i < k + 1 then push x ρ i else
        if i = k + 1 then den v C a (fun j => push x ρ (j + (k + 1))) else push x ρ (i - 1)) =
        push x fun i => if i < k then ρ i else
          if i = k then den v C a (fun j => ρ (j + k)) else ρ (i - 1) := by
    intro k ρ x
    funext i
    rcases i with - | i
    · rfl
    · simp only [push, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff, Nat.add_sub_cancel]
      by_cases h1 : i < k
      · simp only [h1, ite_true]
      · by_cases h2 : i = k
        · subst h2
          simp only [h1, ite_false, ite_true]
          rfl
        · simp only [h1, h2, ite_false]
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          rfl
  induction e generalizing k ρ with
  | bvar i =>
    by_cases h1 : i < k
    · simp [VExpr.inst, den, h1]
    · by_cases h2 : i = k
      · simp [VExpr.inst, den, h2, den_liftN]
      · simp [VExpr.inst, den, h1, h2]
  | sort l => rfl
  | const c ls => rfl
  | app f b hf hb => simp only [VExpr.inst_app, den, hf, hb]
  | lam A e hA he => simp only [VExpr.inst_lam, den, hA, he, hpush]
  | forallE A B hA hB => simp only [VExpr.inst_forallE, den, hA, hB, hpush]

theorem den_inst_zero (e a : VExpr) (ρ : ℕ → Dom) :
    den v C (e.inst a 0) ρ = den v C e (push (den v C a ρ) ρ) := by
  rw [den_inst]
  congr 1
  funext i
  rcases i with - | i <;> simp [push]

def Ok : List VExpr → (ℕ → Dom) → Prop
  | [], _ => True
  | A :: Γ, ρ => Ok Γ (fun i => ρ (i + 1)) ∧ Mem (ρ 0) (den v C A fun i => ρ (i + 1))

theorem ok_top (Γ : List VExpr) : Ok v C Γ fun _ => ⊤ := by
  induction Γ with
  | nil => trivial
  | cons A Γ ih => exact ⟨ih, le_top⟩

theorem ok_push {Γ : List VExpr} {A : VExpr} {x : Dom} {ρ : ℕ → Dom} (hρ : Ok v C Γ ρ)
    (hx : Mem x (den v C A ρ)) : Ok v C (A :: Γ) (push x ρ) :=
  ⟨hρ, hx⟩

theorem mem_of_lookup {Γ : List VExpr} {i : ℕ} {A : VExpr} (h : Lookup Γ i A) (ρ : ℕ → Dom)
    (hρ : Ok v C Γ ρ) : Mem (ρ i) (den v C A ρ) := by
  induction h generalizing ρ with
  | zero =>
    rw [den_lift]
    exact hρ.2
  | succ _ ih =>
    rw [den_lift]
    exact ih _ hρ.1

def lv (ns : List ℕ) : ℕ → ℕ := fun i => ns.getD i 0

theorem lv_map (ls : List VLevel) (i : ℕ) :
    lv (ls.map (·.eval v)) i = (ls.getD i .zero).eval v := by
  simp only [lv, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases ls[i]? with - | l <;> rfl

theorem den_instL (e : VExpr) (ls : List VLevel) (ρ : ℕ → Dom) :
    den v C (e.instL ls) ρ = den (lv (ls.map (·.eval v))) C e ρ := by
  have hlv : lv (ls.map (·.eval v)) = fun i => (ls.getD i .zero).eval v := funext (lv_map v ls)
  induction e generalizing ρ with
  | bvar i => rfl
  | sort l => simp only [VExpr.instL_sort, den, VLevel.eval_inst, hlv]
  | const c us =>
    simp only [VExpr.instL_const, den, List.map_map, hlv]
    congr 1
    exact List.map_congr_left fun l _ => VLevel.eval_inst l ls v
  | app f a hf ha => simp only [VExpr.instL_app, den, hf, ha]
  | lam A e hA he => simp only [VExpr.instL_lam, den, hA, he]
  | forallE A B hA hB => simp only [VExpr.instL_forallE, den, hA, hB]

structure Models (E : VEnv) : Prop where
  const : ∀ {c : Lean.Name} {ci : VConstant}, E.constants c = some (some ci) →
    ∀ (ns : List ℕ) (ρ : ℕ → Dom), ns.length = ci.uvars → Mem (C c ns) (den (lv ns) C ci.type ρ)
  defeq : ∀ {df : VDefEq}, df ∈ E.defeqs →
    ∀ (ns : List ℕ) (ρ : ℕ → Dom), ns.length = df.uvars →
      den (lv ns) C df.lhs ρ = den (lv ns) C df.rhs ρ ∧
        Mem (den (lv ns) C df.lhs ρ) (den (lv ns) C df.type ρ)

theorem sound {E : VEnv} (hE : Models C E) {n : ℕ} {Γ : List VExpr} {e₁ e₂ A : VExpr}
    (h : E.IsDefEq n Γ e₁ e₂ A) (ρ : ℕ → Dom) (hρ : Ok v C Γ ρ) :
    den v C e₁ ρ = den v C e₂ ρ ∧ Mem (den v C e₁ ρ) (den v C A ρ) := by
  induction h generalizing ρ with
  | bvar hL => exact ⟨rfl, mem_of_lookup v C hL ρ hρ⟩
  | symm _ ih =>
    obtain ⟨h1, h2⟩ := ih ρ hρ
    exact ⟨h1.symm, h1 ▸ h2⟩
  | trans _ _ ih₁ ih₂ => exact ⟨(ih₁ ρ hρ).1.trans (ih₂ ρ hρ).1, (ih₁ ρ hρ).2⟩
  | sortDF _ _ heq => exact ⟨congrArg srt (heq v), mem_srt_succ _ _⟩
  | constDF hc _ _ hlen heq =>
    refine ⟨?_, ?_⟩
    · simp only [den]
      congr 1
      exact List.forall₂_eq_eq_eq ▸ (List.forall₂_map_left_iff.mpr
        (List.forall₂_map_right_iff.mpr (heq.imp fun _ _ h => h v)))
    · rw [den_instL]
      exact hE.const hc _ ρ (by rw [List.length_map, hlen])
  | @lamDF Γ A A' e₁ e₂ B l _ _ ihA ihe =>
    have hbody : ∀ x, Mem x (den v C A ρ) → _ := fun x hx => ihe _ (ok_push v C hρ hx)
    refine ⟨?_, ?_⟩
    · simp only [den]
      congr 1
      funext x
      rw [← (ihA ρ hρ).1]
      exact (hbody _ (mem_cl _ x)).1
    · exact mem_lam (g := fun x => den v C e₁ (push x ρ)) (continuous_den_push v C e₁ ρ)
        fun x hx => (hbody x hx).2
  | @forallEDF Γ A A' B B' l₁ l₂ _ _ ihA ihB =>
    have hbody : ∀ x, Mem x (den v C A ρ) → _ := fun x hx => ihB _ (ok_push v C hρ hx)
    refine ⟨?_, ?_⟩
    · simp only [den]
      rw [← (ihA ρ hρ).1]
      exact pi_congr fun x hx => congrArg cl (hbody x hx).1
    · by_cases hl : l₂.eval v = 0
      · have htop : den v C (.forallE A B) ρ = ⊤ := by
          refine pi_eq_top fun x hx => mem_srt_zero ?_
          have h := (hbody x hx).2
          rwa [den, hl] at h
        rw [htop]
        exact le_top
      · obtain ⟨k, hk⟩ : ∃ k, (VLevel.imax l₁ l₂).eval v = k + 1 := by
          refine ⟨(VLevel.imax l₁ l₂).eval v - 1, ?_⟩
          have : l₂.eval v ≤ Nat.max (l₁.eval v) (l₂.eval v) := Nat.le_max_right _ _
          simp only [VLevel.eval_imax, VLevel.natIMax, hl, ite_false]
          omega
        simp only [den, hk]
        exact mem_srt_succ _ _
  | @appDF Γ f₁ f₂ a₁ a₂ A B _ _ ihf iha =>
    refine ⟨by simp only [den, (ihf ρ hρ).1, (iha ρ hρ).1], ?_⟩
    rw [den_inst_zero]
    exact mem_app (continuous_den_push v C B ρ) (ihf ρ hρ).2 (iha ρ hρ).2
  | defeqDF _ _ ihA ihe => exact ⟨(ihe ρ hρ).1, (ihA ρ hρ).1 ▸ (ihe ρ hρ).2⟩
  | @beta Γ A e e' B _ _ ihe ihe' =>
    have hA : Continuous fun x => cl (den v C A ρ) x := continuous_cl continuous_const continuous_id
    have hval : den v C (.app (.lam A e) e') ρ = den v C e (push (den v C e' ρ) ρ) := by
      simp only [den]
      rw [app_lam (f := fun x => den v C e (push (cl (den v C A ρ) x) ρ))
        ((continuous_den_push v C e ρ).comp hA), cl_eq (ihe' ρ hρ).2]
    rw [hval, den_inst_zero, den_inst_zero]
    exact ⟨rfl, (ihe _ (ok_push v C hρ (ihe' ρ hρ).2)).2⟩
  | @eta Γ e A B _ ih =>
    have hval : den v C (.lam A (.app e.lift (.bvar 0))) ρ = den v C e ρ := by
      simp only [den, den_lift, push]
      exact lam_app_eq (continuous_den_push v C B ρ) (ih ρ hρ).2
    exact ⟨hval, hval ▸ (ih ρ hρ).2⟩
  | proofIrrel _ _ _ ihp ihh ihh' =>
    have hp := mem_srt_zero (ihp ρ hρ).2
    have htop : ∀ x, Mem x ⊤ → x = ⊤ := fun x hx => by rw [← cl_eq hx, cl_top]
    have h1 := (ihh ρ hρ).2
    have h2 := (ihh' ρ hρ).2
    rw [hp] at h1 h2
    refine ⟨(htop _ h1).trans (htop _ h2).symm, ?_⟩
    rw [hp]
    exact h1
  | extra hdf _ hlen =>
    simp only [den_instL]
    exact hE.defeq hdf _ ρ (by rw [List.length_map, hlen])

end Denotation

assert_pure_kernel sound

end PhysProof.GraphModel
