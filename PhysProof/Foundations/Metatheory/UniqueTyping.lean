import PhysProof.Foundations.Metatheory.GraphModel
import PhysProof.Foundations.Metatheory.Lean4LeanAdapter
import PhysProof.ThirdParty.DeepMind.Lean4Lean.Conjectures

/-! Unique Typing — Sort inversion for declared environments, and an ordered environment where unique typing fails. -/

namespace PhysProof.GraphModel

open PhysProof.ThirdParty.DeepMind.Lean4Lean

def Avoids (c : Lean.Name) : VExpr → Prop
  | .bvar _ => True
  | .sort _ => True
  | .const c' _ => c' ≠ c
  | .app f a => Avoids c f ∧ Avoids c a
  | .lam A e => Avoids c A ∧ Avoids c e
  | .forallE A B => Avoids c A ∧ Avoids c B

theorem Avoids.liftN {c : Lean.Name} {e : VExpr} (h : Avoids c e) (n k : ℕ) :
    Avoids c (e.liftN n k) := by
  induction e generalizing k with
  | bvar i => by_cases hi : i < k <;> simp [VExpr.liftN, Avoids, hi]
  | sort l => trivial
  | const c' ls => exact h
  | app f a hf ha => exact ⟨hf h.1 k, ha h.2 k⟩
  | lam A e hA he => exact ⟨hA h.1 k, he h.2 (k + 1)⟩
  | forallE A B hA hB => exact ⟨hA h.1 k, hB h.2 (k + 1)⟩

theorem Avoids.inst {c : Lean.Name} {e a : VExpr} (h : Avoids c e) (ha : Avoids c a) (k : ℕ) :
    Avoids c (e.inst a k) := by
  induction e generalizing k with
  | bvar i =>
    by_cases h1 : i < k
    · simp [VExpr.inst, Avoids, h1]
    · by_cases h2 : i = k
      · simpa [VExpr.inst, h2] using ha.liftN k 0
      · simp [VExpr.inst, Avoids, h1, h2]
  | sort l => trivial
  | const c' ls => exact h
  | app f b hf hb => exact ⟨hf h.1 k, hb h.2 k⟩
  | lam A e hA he => exact ⟨hA h.1 k, he h.2 (k + 1)⟩
  | forallE A B hA hB => exact ⟨hA h.1 k, hB h.2 (k + 1)⟩

theorem Avoids.instL {c : Lean.Name} {e : VExpr} (h : Avoids c e) (ls : List VLevel) :
    Avoids c (e.instL ls) := by
  induction e with
  | bvar i => trivial
  | sort l => trivial
  | const c' us => exact h
  | app f a hf ha => exact ⟨hf h.1, ha h.2⟩
  | lam A e hA he => exact ⟨hA h.1, he h.2⟩
  | forallE A B hA hB => exact ⟨hA h.1, hB h.2⟩

theorem avoids_of_lookup {c : Lean.Name} {Γ : List VExpr} {i : ℕ} {A : VExpr} (h : Lookup Γ i A)
    (hΓ : ∀ B ∈ Γ, Avoids c B) : Avoids c A := by
  induction h with
  | zero => exact (hΓ _ List.mem_cons_self).liftN 1 0
  | succ _ ih => exact (ih fun B hB => hΓ B (List.mem_cons_of_mem _ hB)).liftN 1 0

structure EnvAvoids (c : Lean.Name) (E : VEnv) : Prop where
  const : ∀ {c' : Lean.Name} {ci : VConstant}, E.constants c' = some (some ci) →
    c' ≠ c ∧ Avoids c ci.type
  defeq : ∀ {df : VDefEq}, df ∈ E.defeqs → Avoids c df.lhs ∧ Avoids c df.rhs ∧ Avoids c df.type

theorem avoids_of_isDefEq {c : Lean.Name} {E : VEnv} (hE : EnvAvoids c E) {n : ℕ}
    {Γ : List VExpr} {e₁ e₂ A : VExpr} (h : E.IsDefEq n Γ e₁ e₂ A) (hΓ : ∀ B ∈ Γ, Avoids c B) :
    Avoids c e₁ ∧ Avoids c e₂ ∧ Avoids c A := by
  have hcons : ∀ {Γ : List VExpr} {A : VExpr}, (∀ B ∈ Γ, Avoids c B) → Avoids c A →
      ∀ B ∈ A :: Γ, Avoids c B := by
    intro Γ A hΓ hA B hB
    rcases List.mem_cons.mp hB with rfl | hB
    · exact hA
    · exact hΓ B hB
  induction h with
  | bvar hL => exact ⟨trivial, trivial, avoids_of_lookup hL hΓ⟩
  | symm _ ih => exact ⟨(ih hΓ).2.1, (ih hΓ).1, (ih hΓ).2.2⟩
  | trans _ _ ih₁ ih₂ => exact ⟨(ih₁ hΓ).1, (ih₂ hΓ).2.1, (ih₁ hΓ).2.2⟩
  | sortDF _ _ _ => exact ⟨trivial, trivial, trivial⟩
  | constDF hc _ _ _ _ => exact ⟨(hE.const hc).1, (hE.const hc).1, (hE.const hc).2.instL _⟩
  | lamDF _ _ ihA ihe =>
    have h1 := ihA hΓ
    have h2 := ihe (hcons hΓ h1.1)
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2.1, h2.2.1⟩, ⟨h1.1, h2.2.2⟩⟩
  | forallEDF _ _ ihA ihB =>
    have h1 := ihA hΓ
    have h2 := ihB (hcons hΓ h1.1)
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2.1, h2.2.1⟩, trivial⟩
  | appDF _ _ ihf iha =>
    have h1 := ihf hΓ
    have h2 := iha hΓ
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2.1, h2.2.1⟩, h1.2.2.2.inst h2.1 0⟩
  | defeqDF _ _ ihA ihe => exact ⟨(ihe hΓ).1, (ihe hΓ).2.1, (ihA hΓ).2.1⟩
  | beta _ _ ihe ihe' =>
    have h1 := ihe' hΓ
    have h2 := ihe (hcons hΓ h1.2.2)
    exact ⟨⟨⟨h1.2.2, h2.1⟩, h1.1⟩, h2.1.inst h1.1 0, h2.2.2.inst h1.1 0⟩
  | eta _ ih =>
    have h1 := ih hΓ
    exact ⟨⟨h1.2.2.1, h1.1.liftN 1 0, trivial⟩, h1.1, h1.2.2⟩
  | proofIrrel _ _ _ _ ih₁ ih₂ => exact ⟨(ih₁ hΓ).1, (ih₂ hΓ).1, (ih₁ hΓ).2.2⟩
  | extra hdf _ _ =>
    have h1 := hE.defeq hdf
    exact ⟨h1.1.instL _, h1.2.1.instL _, h1.2.2.instL _⟩

theorem envAvoids_of_ordered {c : Lean.Name} {E : VEnv} (hE : E.Ordered)
    (hc : E.constants c = none) : EnvAvoids c E := by
  have hnil : ∀ B ∈ ([] : List VExpr), Avoids c B := fun _ h => absurd h List.not_mem_nil
  induction hE with
  | empty => exact ⟨fun h => by simp at h, fun h => h.elim⟩
  | @const E c' ci _ _ hty ih =>
    have hne : c ≠ c' := by
      rintro rfl
      simp at hc
    rw [VEnv.addConst_constants_ne E ci hne] at hc
    refine ⟨fun {d di} h => ?_, fun h => (ih hc).defeq h⟩
    by_cases hd : d = c'
    · subst hd
      rw [VEnv.addConst_constants_self] at h
      obtain rfl := Option.some.inj (Option.some.inj h)
      obtain ⟨l, hl⟩ := hty
      exact ⟨hne.symm, (avoids_of_isDefEq (ih hc) hl hnil).1⟩
    · rw [VEnv.addConst_constants_ne E ci hd] at h
      exact (ih hc).const h
  | @block E c' _ _ ih =>
    have hne : c ≠ c' := by
      rintro rfl
      simp at hc
    rw [VEnv.blockConst_constants_ne E hne] at hc
    refine ⟨fun {d di} h => ?_, fun h => (ih hc).defeq h⟩
    by_cases hd : d = c'
    · subst hd
      simp at h
    · rw [VEnv.blockConst_constants_ne E hd] at h
      exact (ih hc).const h
  | defeq _ hl hr ih =>
    refine ⟨fun h => (ih hc).const h, ?_⟩
    rintro df (h | rfl)
    · exact (ih hc).defeq h
    · exact ⟨(avoids_of_isDefEq (ih hc) hl hnil).1, (avoids_of_isDefEq (ih hc) hr hnil).1,
        (avoids_of_isDefEq (ih hc) hl hnil).2.2⟩

theorem den_avoids {c : Lean.Name} {C C' : Lean.Name → List ℕ → Dom}
    (hC : ∀ c', c' ≠ c → C' c' = C c') (v : ℕ → ℕ) {e : VExpr} (h : Avoids c e) (ρ : ℕ → Dom) :
    den v C' e ρ = den v C e ρ := by
  induction e generalizing ρ with
  | bvar i => rfl
  | sort l => rfl
  | const c' ls => simp only [den, hC c' h]
  | app f a hf ha => simp only [den, hf h.1, ha h.2]
  | lam A e hA he => simp only [den, hA h.1, he h.2]
  | forallE A B hA hB => simp only [den, hA h.1, hB h.2]

theorem den_closedN (v : ℕ → ℕ) (C : Lean.Name → List ℕ → Dom) {e : VExpr} {k : ℕ}
    (h : e.ClosedN k) {ρ ρ' : ℕ → Dom} (hρ : ∀ i < k, ρ i = ρ' i) : den v C e ρ = den v C e ρ' := by
  have hpush : ∀ {k : ℕ} {ρ ρ' : ℕ → Dom} (x : Dom), (∀ i < k, ρ i = ρ' i) →
      ∀ i < k + 1, push x ρ i = push x ρ' i := by
    intro k ρ ρ' x h i hi
    rcases i with - | i
    · rfl
    · exact h i (by omega)
  induction e generalizing k ρ ρ' with
  | bvar i => exact hρ i h
  | sort l => rfl
  | const c ls => rfl
  | app f a hf ha => simp only [den, hf h.1 hρ, ha h.2 hρ]
  | lam A e hA he =>
    simp only [den, hA h.1 hρ]
    exact congrArg lam (funext fun x => he h.2 (hpush _ hρ))
  | forallE A B hA hB =>
    simp only [den, hA h.1 hρ]
    exact congrArg (pi _) (funext fun x => hB h.2 (hpush _ hρ))

inductive Declared : VEnv → Prop
  | empty : Declared .empty
  | add {E : VEnv} {d : VDecl} : Declared E → d.WF E → Declared (d.add E)

theorem Declared.ordered {E : VEnv} (h : Declared E) : E.Ordered := by
  induction h with
  | empty => exact .empty
  | add _ hd ih => exact VDecl.add_ordered ih hd

theorem paramList_eval_lv {n : ℕ} {ns : List ℕ} (h : ns.length = n) :
    (VEnv.paramList n).map (·.eval (lv ns)) = ns := by
  subst h
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [VEnv.paramList, lv, h2]

theorem Declared.exists_models {E : VEnv} (h : Declared E) :
    ∃ C, Models C E ∧ ∀ c, E.constants c = none → ∀ ns, C c ns = ⊤ := by
  induction h with
  | empty =>
    exact ⟨fun _ _ => ⊤, ⟨fun h => by simp at h, fun h => h.elim⟩, fun _ _ _ => rfl⟩
  | @add E d hE hd ih =>
    obtain ⟨C, hC, htop⟩ := ih
    have haxiom : ∀ (c : Lean.Name) (ci : VConstant), E.constants c = none →
        Models C (E.addConst c ci) ∧ ∀ c', (E.addConst c ci).constants c' = none → ∀ ns,
          C c' ns = ⊤ := by
      intro c ci hc
      refine ⟨⟨fun {c' ci'} h ns ρ hlen => ?_, hC.defeq⟩, fun c' h => ?_⟩
      · by_cases hc' : c' = c
        · subst hc'
          rw [htop _ hc]
          exact le_top
        · rw [VEnv.addConst_constants_ne E ci hc'] at h
          exact hC.const h ns ρ hlen
      · by_cases hc' : c' = c
        · subst hc'
          exact htop _ hc
        · rw [VEnv.addConst_constants_ne E ci hc'] at h
          exact htop _ h
    cases d with
    | block c =>
      refine ⟨C, ⟨fun {c' ci'} h ns ρ hlen => ?_, hC.defeq⟩, fun c' h => ?_⟩
      · by_cases hc' : c' = c
        · subst hc'
          simp at h
        · rw [VDecl.add_block, VEnv.blockConst_constants_ne E hc'] at h
          exact hC.const h ns ρ hlen
      · by_cases hc' : c' = c
        · subst hc'
          simp at h
        · rw [VDecl.add_block, VEnv.blockConst_constants_ne E hc'] at h
          exact htop _ h
    | axiomDecl c n α => exact ⟨C, haxiom c ⟨n, α⟩ hd.1⟩
    | opaqueDecl c n α e => exact ⟨C, haxiom c ⟨n, α⟩ hd.1⟩
    | exampleDecl n α e => exact ⟨C, hC, htop⟩
    | defDecl c n α e =>
      obtain ⟨hnone, -, he, -⟩ := hd
      have hav := envAvoids_of_ordered hE.ordered hnone
      have hnil : ∀ B ∈ ([] : List VExpr), Avoids c B := fun _ h => absurd h List.not_mem_nil
      obtain ⟨hae, -, haα⟩ := avoids_of_isDefEq hav he hnil
      obtain ⟨hce, -, hcα⟩ := VEnv.IsDefEq.closedN hE.ordered .nil he
      let C' : Lean.Name → List ℕ → Dom := fun c' ns =>
        if c' = c then den (lv ns) C e fun _ => ⊤ else C c' ns
      have hself : ∀ ns, C' c ns = den (lv ns) C e fun _ => ⊤ := fun ns => ite_eq_left rfl
      have hother : ∀ c', c' ≠ c → C' c' = C c' := fun c' h => funext fun ns => ite_eq_right h
      have hmem : ∀ ns ρ, Mem (C' c ns) (den (lv ns) C' α ρ) := by
        intro ns ρ
        rw [hself, den_avoids hother _ haα,
          den_closedN (lv ns) C hcα (ρ' := fun _ => ⊤) fun i hi => absurd hi (Nat.not_lt_zero i)]
        exact (sound (lv ns) C hC he _ trivial).2
      refine ⟨C', ⟨fun {c' ci'} h ns ρ hlen => ?_, ?_⟩, fun c' h => ?_⟩
      · by_cases hc' : c' = c
        · subst hc'
          rw [VDecl.add_defDecl, VEnv.addDefEq_constants, VEnv.addConst_constants_self] at h
          obtain rfl := Option.some.inj (Option.some.inj h)
          exact hmem ns ρ
        · rw [VDecl.add_defDecl, VEnv.addDefEq_constants,
            VEnv.addConst_constants_ne E ⟨n, α⟩ hc'] at h
          rw [hother c' hc', den_avoids hother _ (hav.const h).2]
          exact hC.const h ns ρ hlen
      · rintro df (h | rfl) ns ρ hlen
        · obtain ⟨h1, h2, h3⟩ := hav.defeq h
          rw [den_avoids hother _ h1, den_avoids hother _ h2, den_avoids hother _ h3]
          exact hC.defeq h ns ρ hlen
        · have hlhs : den (lv ns) C' (.const c (VEnv.paramList n)) ρ = C' c ns := by
            simp only [den, paramList_eval_lv hlen]
          simp only [hlhs]
          refine ⟨?_, hmem ns ρ⟩
          rw [hself, den_avoids hother _ hae]
          exact den_closedN (lv ns) C hce fun i hi => absurd hi (Nat.not_lt_zero i)
      · by_cases hc' : c' = c
        · subst hc'
          simp at h
        · rw [VDecl.add_defDecl, VEnv.addDefEq_constants,
            VEnv.addConst_constants_ne E ⟨n, α⟩ hc'] at h
          rw [hother c' hc']
          exact htop _ h

theorem Declared.sortDefEqInv {E : VEnv} (hE : Declared E) : SortDefEqInvConjecture E := by
  intro n Γ l₁ l₂ _ h v
  obtain ⟨A, hA⟩ := h
  obtain ⟨C, hC, -⟩ := hE.exists_models
  exact srt_injective (sound v C hC hA _ (ok_top v C Γ)).1

theorem Declared.sortForallEDefEqInv {E : VEnv} (hE : Declared E) :
    SortForallEDefEqInvConjecture E := by
  intro n Γ l α β _ h
  obtain ⟨A, hA⟩ := h
  obtain ⟨C, hC, -⟩ := hE.exists_models
  exact srt_ne_pi _ _ _ (sound (fun _ => 0) C hC hA _ (ok_top _ C Γ)).1

def lvl : ℕ → VLevel
  | 0 => .zero
  | k + 1 => .succ (lvl k)

def ty (k : ℕ) : VExpr := .sort (lvl k)

theorem lvl_wf (n k : ℕ) : (lvl k).WF n := by
  induction k with
  | zero => trivial
  | succ k ih => exact ih

theorem lvl_eval (v : ℕ → ℕ) (k : ℕ) : (lvl k).eval v = k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (· + 1) ih

theorem hasType_ty (E : VEnv) (n : ℕ) (Γ : List VExpr) (k : ℕ) :
    E.HasType n Γ (ty k) (ty (k + 1)) :=
  .sortDF (lvl_wf n k) (lvl_wf n k) (.refl _)

theorem hasType_arrow (E : VEnv) (n : ℕ) (Γ : List VExpr) {k : ℕ} (hk : k ≤ 2) :
    E.HasType n Γ (.forallE (ty 2) (ty k)) (ty 3) := by
  have hwf : (VLevel.imax (lvl 3) (lvl (k + 1))).WF n := ⟨lvl_wf n 3, lvl_wf n (k + 1)⟩
  have heq : (VLevel.imax (lvl 3) (lvl (k + 1))).Equiv (lvl 3) := by
    intro v
    rw [VLevel.eval_imax, lvl_eval, lvl_eval, VLevel.natIMax]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
    exact Nat.max_eq_left (by omega)
  exact .defeqDF (.sortDF hwf (lvl_wf n 3) heq)
    (.forallEDF (hasType_ty E n Γ 2) (hasType_ty E n (ty 2 :: Γ) k))

theorem declared_definition (c : Lean.Name) :
    Declared (VDecl.add .empty (.defDecl c 0 (ty 1) (ty 0))) :=
  .add .empty ⟨rfl, ⟨lvl 2, hasType_ty _ 0 [] 1⟩, hasType_ty _ 0 [] 0, rfl⟩

def foldEq : VDefEq := ⟨0, .forallE (ty 2) (ty 1), .forallE (ty 2) (ty 2), ty 3⟩

def foldedEnv : VEnv := VEnv.empty.addDefEq foldEq

theorem foldedEnv_ordered : foldedEnv.Ordered :=
  .defeq .empty (hasType_arrow _ _ _ (by omega)) (hasType_arrow _ _ _ (by omega))

theorem foldedEnv_models : Models (fun _ _ => ⊤) foldedEnv where
  const hc := by
    simp [foldedEnv] at hc
  defeq {df} hdf := by
    intro ns ρ _
    obtain rfl : df = foldEq := by simpa [foldedEnv, VEnv.addDefEq_defeqs_iff] using hdf
    refine ⟨pi_congr fun x _ => ?_, mem_srt_succ _ _⟩
    funext y
    exact (cl_eq (mem_srt_succ y 0)).trans (cl_eq (mem_srt_succ y 1)).symm

def twoTyped : VExpr := .app (.lam (ty 2) (ty 0)) (ty 1)

theorem hasType_lam : foldedEnv.HasType 0 [] (.lam (ty 2) (ty 0)) (.forallE (ty 2) (ty 1)) :=
  .lamDF (hasType_ty _ 0 [] 2) (hasType_ty _ 0 [ty 2] 0)

theorem foldedEnv_fold :
    foldedEnv.IsDefEq 0 [] (.forallE (ty 2) (ty 1)) (.forallE (ty 2) (ty 2)) (ty 3) :=
  .extra (df := foldEq) (ls := []) (Or.inr rfl) (fun _ h => absurd h List.not_mem_nil) rfl

theorem twoTyped_one : foldedEnv.HasType 0 [] twoTyped (ty 1) :=
  .appDF hasType_lam (hasType_ty _ 0 [] 1)

theorem twoTyped_two : foldedEnv.HasType 0 [] twoTyped (ty 2) :=
  .appDF (B := ty 2) (.defeqDF foldedEnv_fold hasType_lam) (hasType_ty _ 0 [] 1)

theorem not_isDefEq_ty {n : ℕ} {Γ : List VExpr} {A : VExpr} {j k : ℕ} (hjk : j ≠ k) :
    ¬ foldedEnv.IsDefEq n Γ (ty j) (ty k) A := by
  intro h
  have hden := (sound (fun _ => 0) _ foldedEnv_models h _ (ok_top _ _ Γ)).1
  have hlvl := srt_injective hden
  rw [lvl_eval, lvl_eval] at hlvl
  exact hjk hlvl

theorem ordered_not_uniqueTyping : ∃ E : VEnv, E.Ordered ∧ ¬ UniqueTypingConjecture E := by
  refine ⟨foldedEnv, foldedEnv_ordered, fun h => ?_⟩
  obtain ⟨l, hl⟩ := h .nil twoTyped_one twoTyped_two
  exact not_isDefEq_ty (by omega) hl

theorem ordered_not_forallEDefEqInv : ∃ E : VEnv, E.Ordered ∧ ¬ ForallEDefEqInvConjecture E := by
  refine ⟨foldedEnv, foldedEnv_ordered, fun h => ?_⟩
  obtain ⟨_, A, hA⟩ := h .nil foldedEnv_fold.isDefEqU
  exact not_isDefEq_ty (by omega) hA

open PhysProof.Metatheory.Lean4LeanAdapter

def foldedLocalEnv : PhysProof.Metatheory.VEnv := ⟨fun _ => none, fun d => d = ofDmDefEq foldEq⟩

theorem ofDmDefEq_injective : Function.Injective ofDmDefEq := by
  intro a b h
  have hu := congrArg PhysProof.Metatheory.VDefEq.uvars h
  have hl := congrArg (fun d => toDmExpr d.lhs) h
  have hr := congrArg (fun d => toDmExpr d.rhs) h
  have ht := congrArg (fun d => toDmExpr d.type) h
  simp only [ofDmDefEq, toDmExpr_ofDmExpr] at hu hl hr ht
  exact VDefEq.ext hu hl hr ht

theorem toDmEnv_foldedLocalEnv : toDmEnv foldedLocalEnv = foldedEnv := by
  refine VEnv.ext rfl (Set.ext fun d => ⟨fun h => Or.inr (ofDmDefEq_injective h), ?_⟩)
  rintro (h | h)
  · exact h.elim
  · exact congrArg ofDmDefEq h

theorem not_uniq_through_adapter :
    ¬ ∀ (env : PhysProof.Metatheory.VEnv) (n : ℕ) (ctx : PhysProof.Metatheory.VCtx)
      (e α β : PhysProof.Metatheory.VExpr),
      WFEnv env → PhysProof.Metatheory.Lean4LeanAdapter.OnCtx env n (toVExprCtx ctx) →
      PhysProof.Metatheory.Lean4LeanAdapter.CtxClosed (toVExprCtx ctx) →
      AgreesWithLean4Lean env n ctx e e α →
      AgreesWithLean4Lean env n ctx e e β →
      ∃ u : PhysProof.Metatheory.VLevel, AgreesWithLean4Lean env n ctx α β (.sort u) := by
  intro h
  obtain ⟨u, hu⟩ := h foldedLocalEnv 0 [] (ofDmExpr twoTyped) (ofDmExpr (ty 1)) (ofDmExpr (ty 2))
    (by rw [WFEnv, toDmEnv_foldedLocalEnv]; exact foldedEnv_ordered) .nil .nil
    (by
      rw [AgreesWithLean4Lean, toDmEnv_foldedLocalEnv, toDmExpr_ofDmExpr, toDmExpr_ofDmExpr]
      exact twoTyped_one)
    (by
      rw [AgreesWithLean4Lean, toDmEnv_foldedLocalEnv, toDmExpr_ofDmExpr, toDmExpr_ofDmExpr]
      exact twoTyped_two)
  rw [AgreesWithLean4Lean, toDmEnv_foldedLocalEnv, toDmExpr_ofDmExpr, toDmExpr_ofDmExpr] at hu
  exact not_isDefEq_ty (by omega) hu

assert_pure_kernel Declared.sortDefEqInv
assert_pure_kernel Declared.sortForallEDefEqInv
assert_pure_kernel declared_definition
assert_pure_kernel ordered_not_uniqueTyping
assert_pure_kernel ordered_not_forallEDefEqInv
assert_pure_kernel not_uniq_through_adapter

end PhysProof.GraphModel
