import Mathlib.Computability.Halting
import Mathlib.Tactic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.AlgorithmicInfo.KolmogorovUncomputable
import PhysProof.Foundations.Complexity.PhysicalSearchBudget
import PhysProof.Targets.SpectralGapUndecidability

/-! Busy Beaver Dominance & Fuel-Settling Modulus — Pure-kernel Radó Busy Beaver theory over Mathlib's `Nat.Partrec.Code`. -/

set_option linter.style.longLine false

namespace PhysProof.BusyBeaver

open Nat.Partrec (Code)
open Nat.Partrec.Code
open Encodable Denumerable
open PhysProof.KolmogorovUncomputable
open PhysProof.Complexity

def codeSize : Code → ℕ
  | Code.zero => 1
  | Code.succ => 1
  | Code.left => 1
  | Code.right => 1
  | Code.pair c₁ c₂ => 1 + codeSize c₁ + codeSize c₂
  | Code.comp c₁ c₂ => 1 + codeSize c₁ + codeSize c₂
  | Code.prec c₁ c₂ => 1 + codeSize c₁ + codeSize c₂
  | Code.rfind' c => 1 + codeSize c

theorem codeSize_pos (c : Code) : 1 ≤ codeSize c := by
  cases c <;> simp [codeSize] <;> omega

def constCode : ℕ → Code
  | 0 => Code.zero
  | n + 1 => Code.comp Code.succ (constCode n)

theorem codeSize_constCode (n : ℕ) : codeSize (constCode n) = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [constCode, codeSize, ih]
    omega

theorem eval_constCode (n : ℕ) : eval (constCode n) 0 = Part.some n := by
  induction n with
  | zero =>
    exact Part.eq_some_iff.mpr (by change (0 : ℕ) ∈ Part.some 0; exact Part.mem_some 0)
  | succ n ih =>
    apply Part.eq_some_iff.mpr
    simp only [constCode, eval, ih]
    exact Part.mem_bind (Part.mem_some n) (Part.mem_some (n + 1))

def codesOfSizeLeList : ℕ → List Code
  | 0 => []
  | k + 1 =>
      let prev := codesOfSizeLeList k
      let binary := prev.flatMap fun c₁ =>
        (prev.filter fun c₂ => decide (codeSize c₁ + codeSize c₂ ≤ k)).flatMap fun c₂ =>
          [Code.pair c₁ c₂, Code.comp c₁ c₂, Code.prec c₁ c₂]
      let unary := prev.map Code.rfind'
      let base : List Code := [Code.zero, Code.succ, Code.left, Code.right]
      base ++ binary ++ unary

theorem mem_codesOfSizeLeList (c : Code) (k : ℕ) :
    c ∈ codesOfSizeLeList k ↔ codeSize c ≤ k := by
  induction k generalizing c with
  | zero =>
    have hpos := codeSize_pos c
    simp only [codesOfSizeLeList, List.not_mem_nil, false_iff]
    omega
  | succ k ih =>
    cases c with
    | zero =>
      simp [codesOfSizeLeList, codeSize]
    | succ =>
      simp [codesOfSizeLeList, codeSize]
    | left =>
      simp [codesOfSizeLeList, codeSize]
    | right =>
      simp [codesOfSizeLeList, codeSize]
    | pair c₁ c₂ =>
      simp only [codesOfSizeLeList, List.mem_append, List.mem_cons, List.not_mem_nil,
        List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq,
        reduceCtorEq, false_or, or_false, Code.pair.injEq, codeSize]
      constructor
      · rintro (⟨a, _, b, ⟨_, hsum⟩, rfl, rfl⟩ | ⟨a, _, h⟩)
        · omega
        · cases h
      · intro hle
        have h1 : 1 ≤ codeSize c₁ := codeSize_pos c₁
        have h2 : 1 ≤ codeSize c₂ := codeSize_pos c₂
        left
        exact ⟨c₁, (ih c₁).mpr (by omega), c₂, ⟨(ih c₂).mpr (by omega), by omega⟩, rfl, rfl⟩
    | comp c₁ c₂ =>
      simp only [codesOfSizeLeList, List.mem_append, List.mem_cons, List.not_mem_nil,
        List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq,
        reduceCtorEq, false_or, or_false, Code.comp.injEq, codeSize]
      constructor
      · rintro (⟨a, _, b, ⟨_, hsum⟩, rfl, rfl⟩ | ⟨a, _, h⟩)
        · omega
        · cases h
      · intro hle
        have h1 : 1 ≤ codeSize c₁ := codeSize_pos c₁
        have h2 : 1 ≤ codeSize c₂ := codeSize_pos c₂
        left
        exact ⟨c₁, (ih c₁).mpr (by omega), c₂, ⟨(ih c₂).mpr (by omega), by omega⟩, rfl, rfl⟩
    | prec c₁ c₂ =>
      simp only [codesOfSizeLeList, List.mem_append, List.mem_cons, List.not_mem_nil,
        List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq,
        reduceCtorEq, false_or, or_false, Code.prec.injEq, codeSize]
      constructor
      · rintro (⟨a, _, b, ⟨_, hsum⟩, rfl, rfl⟩ | ⟨a, _, h⟩)
        · omega
        · cases h
      · intro hle
        have h1 : 1 ≤ codeSize c₁ := codeSize_pos c₁
        have h2 : 1 ≤ codeSize c₂ := codeSize_pos c₂
        left
        exact ⟨c₁, (ih c₁).mpr (by omega), c₂, ⟨(ih c₂).mpr (by omega), by omega⟩, rfl, rfl⟩
    | rfind' c₁ =>
      simp only [codesOfSizeLeList, List.mem_append, List.mem_cons, List.not_mem_nil,
        List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq,
        reduceCtorEq, false_or, or_false, Code.rfind'.injEq, codeSize]
      constructor
      · rintro (⟨a, _, b, _, h⟩ | ⟨a, ha, rfl⟩)
        · cases h
        · have := (ih a).mp ha
          omega
      · intro hle
        right
        exact ⟨c₁, (ih c₁).mpr (by omega), rfl⟩

open Classical in
noncomputable def codesOfSizeLe (k : ℕ) : Finset Code :=
  (codesOfSizeLeList k).toFinset

open Classical in
theorem mem_codesOfSizeLe {c : Code} {k : ℕ} :
    c ∈ codesOfSizeLe k ↔ codeSize c ≤ k := by
  simp [codesOfSizeLe, mem_codesOfSizeLeList]

open Classical in
theorem exists_evaln_isSome_of_dom {c : Code} (h : (eval c 0).Dom) :
    ∃ t : ℕ, (evaln t c 0).isSome = true := by
  obtain ⟨t, ht⟩ := evaln_complete.mp (Part.get_mem h)
  rw [Option.mem_def] at ht
  exact ⟨t, by simp [ht]⟩

open Classical in
noncomputable def haltFuelCode (c : Code) : ℕ :=
  if h : (eval c 0).Dom then Nat.find (exists_evaln_isSome_of_dom h) else 0

open Classical in
noncomputable def outputOfCode (c : Code) : ℕ :=
  if h : (eval c 0).Dom then (eval c 0).get h else 0

open Classical in
theorem haltFuelCode_isSome {c : Code} (h : (eval c 0).Dom) :
    (evaln (haltFuelCode c) c 0).isSome = true := by
  simp only [haltFuelCode, h, ↓reduceDIte]
  exact Nat.find_spec (exists_evaln_isSome_of_dom h)

open Classical in
theorem evaln_haltFuelCode_eq_some {c : Code} {x : ℕ} (h : x ∈ eval c 0) :
    evaln (haltFuelCode c) c 0 = some x := by
  have hdom : (eval c 0).Dom := Part.dom_iff_mem.mpr ⟨x, h⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (haltFuelCode_isSome hdom)
  have hyx : y = x := Part.mem_unique (evaln_sound (Option.mem_def.mpr hy)) h
  simpa [hyx] using hy

open Classical in
theorem haltFuelCode_le_of_evaln {c : Code} {t x : ℕ} (h : evaln t c 0 = some x) :
    haltFuelCode c ≤ t := by
  have hdom : (eval c 0).Dom := Part.dom_iff_mem.mpr ⟨x, evaln_sound (Option.mem_def.mpr h)⟩
  simp only [haltFuelCode, hdom, ↓reduceDIte]
  exact Nat.find_min' (exists_evaln_isSome_of_dom hdom) (by simp [h])

open Classical in
theorem haltFuelCode_eq_zero_of_not_dom {c : Code} (h : ¬ (eval c 0).Dom) :
    haltFuelCode c = 0 := by
  simp only [haltFuelCode, h, ↓reduceDIte]

open Classical in
theorem outputOfCode_eq_of_mem {c : Code} {x : ℕ} (h : x ∈ eval c 0) :
    outputOfCode c = x := by
  have hdom : (eval c 0).Dom := Part.dom_iff_mem.mpr ⟨x, h⟩
  simp only [outputOfCode, hdom, ↓reduceDIte]
  exact Part.mem_unique (Part.get_mem hdom) h

open Classical in
theorem outputOfCode_eq_zero_of_not_dom {c : Code} (h : ¬ (eval c 0).Dom) :
    outputOfCode c = 0 := by
  simp only [outputOfCode, h, ↓reduceDIte]

open Classical in
noncomputable def BBOutSize (k : ℕ) : ℕ :=
  (codesOfSizeLe k).sup outputOfCode

open Classical in
noncomputable def BBFuelSize (k : ℕ) : ℕ :=
  (codesOfSizeLe k).sup haltFuelCode

open Classical in
theorem BBOutSize_mono : Monotone BBOutSize := fun _ _ h =>
  Finset.sup_mono (fun _ hc => mem_codesOfSizeLe.mpr ((mem_codesOfSizeLe.mp hc).trans h))

open Classical in
theorem BBFuelSize_mono : Monotone BBFuelSize := fun _ _ h =>
  Finset.sup_mono (fun _ hc => mem_codesOfSizeLe.mpr ((mem_codesOfSizeLe.mp hc).trans h))

open Classical in
theorem le_BBOutSize_of_mem {c : Code} {x k : ℕ} (hsize : codeSize c ≤ k)
    (heval : x ∈ eval c 0) : x ≤ BBOutSize k := by
  rw [← outputOfCode_eq_of_mem heval]
  exact Finset.le_sup (f := outputOfCode) (mem_codesOfSizeLe.mpr hsize)

open Classical in
theorem haltFuelCode_le_BBFuelSize {c : Code} {k : ℕ} (hsize : codeSize c ≤ k) :
    haltFuelCode c ≤ BBFuelSize k :=
  Finset.le_sup (f := haltFuelCode) (mem_codesOfSizeLe.mpr hsize)

theorem one_le_BBOutSize_one : 1 ≤ BBOutSize 1 :=
  le_BBOutSize_of_mem (c := Code.succ) (by simp [codeSize]) (by simp [eval])

theorem one_le_BBFuelSize_one : 1 ≤ BBFuelSize 1 := by
  have h1 : 1 ≤ haltFuelCode Code.zero := by
    have hz : (0 : ℕ) ∈ eval Code.zero 0 := by
      change (0 : ℕ) ∈ Part.some 0
      exact Part.mem_some 0
    have hspec := evaln_haltFuelCode_eq_some hz
    rcases Nat.eq_zero_or_pos (haltFuelCode Code.zero) with h0 | hpos
    · rw [h0] at hspec
      simp [evaln] at hspec
    · exact hpos
  exact h1.trans (haltFuelCode_le_BBFuelSize (c := Code.zero) (by simp [codeSize]))

theorem lt_of_evaln_zero {t y z : ℕ} (h : evaln t Code.zero y = some z) : y < t := by
  cases t with
  | zero =>
    simp [evaln] at h
  | succ k =>
    by_cases hy : y ≤ k
    · omega
    · exfalso
      simp [evaln, guard, Option.guard, hy] at h

theorem output_lt_haltFuel_comp_zero {c : Code} {y : ℕ} (hy : y ∈ eval c 0) :
    y < haltFuelCode (Code.comp Code.zero c) := by
  have h0 : (0 : ℕ) ∈ eval (Code.comp Code.zero c) 0 := by
    rw [eval]
    exact Part.mem_bind hy (Part.mem_some 0)
  have hspec := evaln_haltFuelCode_eq_some h0
  cases ht : haltFuelCode (Code.comp Code.zero c) with
  | zero =>
    rw [ht] at hspec
    simp [evaln] at hspec
  | succ k =>
    rw [ht] at hspec
    cases hw : evaln (k + 1) c 0 with
    | none =>
      simp [evaln, hw] at hspec
    | some w =>
      have hw' : w ∈ eval c 0 := evaln_sound (Option.mem_def.mpr hw)
      have hwy : w = y := Part.mem_unique hw' hy
      subst hwy
      have hz : evaln (k + 1) Code.zero w = some 0 := by
        simpa [evaln, hw] using hspec
      exact lt_of_evaln_zero hz

open Classical in
theorem BBOutSize_lt_BBFuelSize (k : ℕ) : BBOutSize k < BBFuelSize (k + 2) := by
  have hpos : 0 < BBFuelSize (k + 2) := by
    have h1 : 1 ≤ BBFuelSize 1 := one_le_BBFuelSize_one
    have h2 : BBFuelSize 1 ≤ BBFuelSize (k + 2) := BBFuelSize_mono (by omega)
    omega
  unfold BBOutSize
  rw [Finset.sup_lt_iff hpos]
  intro c hc
  have hsize : codeSize c ≤ k := mem_codesOfSizeLe.mp hc
  by_cases hdom : (eval c 0).Dom
  · have hmem : outputOfCode c ∈ eval c 0 := by
      simp only [outputOfCode, hdom, ↓reduceDIte]
      exact Part.get_mem hdom
    have hlt : outputOfCode c < haltFuelCode (Code.comp Code.zero c) :=
      output_lt_haltFuel_comp_zero hmem
    have hsize' : codeSize (Code.comp Code.zero c) ≤ k + 2 := by
      simp only [codeSize]
      omega
    exact lt_of_lt_of_le hlt (haltFuelCode_le_BBFuelSize hsize')
  · rw [outputOfCode_eq_zero_of_not_dom hdom]
    exact hpos

theorem BBOutSize_eventually_gt (f : ℕ → ℕ) (hf : Computable f) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → f k < BBOutSize k := by
  have hg : Computable (fun m : ℕ => runMax f (3 * m) + 1) := by
    have hmul : Computable (fun m : ℕ => 3 * m) :=
      (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id).to_comp
    exact Computable.succ.comp ((runMax_computable hf).comp hmul)
  obtain ⟨cg, hcg⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hg)
  refine ⟨3 * codeSize cg + 15, fun k hk => ?_⟩
  let m := (k + 2) / 3
  have hkm : k ≤ 3 * m := by omega
  have h3m : 3 * m ≤ k + 2 := by omega
  let prog : Code := Code.comp cg (constCode m)
  have hsize : codeSize prog ≤ k := by
    simp only [prog, codeSize, codeSize_constCode]
    omega
  have heval : runMax f (3 * m) + 1 ∈ eval prog 0 := by
    simp only [prog, eval, eval_constCode, hcg]
    exact Part.mem_bind (Part.mem_some m) (Part.mem_some _)
  have hbb : runMax f (3 * m) + 1 ≤ BBOutSize k := le_BBOutSize_of_mem hsize heval
  have hfk : f k ≤ runMax f (3 * m) := runMax_ge f (3 * m) k hkm
  omega

theorem BBFuelSize_eventually_gt (f : ℕ → ℕ) (hf : Computable f) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → f k < BBFuelSize k := by
  have hf2 : Computable (fun k : ℕ => f (k + 2)) :=
    hf.comp (Computable.succ.comp Computable.succ)
  obtain ⟨N, hN⟩ := BBOutSize_eventually_gt (fun k => f (k + 2)) hf2
  refine ⟨N + 2, fun k hk => ?_⟩
  have h1 : f k < BBOutSize (k - 2) := by
    have hsub : k - 2 + 2 = k := by omega
    simpa [hsub] using hN (k - 2) (by omega)
  have h2 : BBOutSize (k - 2) < BBFuelSize k := by
    have hsub : k - 2 + 2 = k := by omega
    simpa [hsub] using BBOutSize_lt_BBFuelSize (k - 2)
  omega

theorem BBOutSize_not_computable : ¬ Computable BBOutSize := by
  intro h
  obtain ⟨N, hN⟩ := BBOutSize_eventually_gt BBOutSize h
  exact lt_irrefl _ (hN N le_rfl)

theorem BBFuelSize_not_computable : ¬ Computable BBFuelSize := by
  intro h
  obtain ⟨N, hN⟩ := BBFuelSize_eventually_gt BBFuelSize h
  exact lt_irrefl _ (hN N le_rfl)

theorem BBFuelSize_not_bounded_by_computable (f : ℕ → ℕ) (hf : Computable f) :
    ¬ ∀ k : ℕ, BBFuelSize k ≤ f k := by
  intro hle
  obtain ⟨N, hN⟩ := BBFuelSize_eventually_gt f hf
  have h1 := hN N le_rfl
  have h2 := hle N
  omega

open Classical in
noncomputable def BBFuel (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup (fun e => haltFuelCode (ofNat Code e))

open Classical in
theorem BBFuel_mono : Monotone BBFuel := fun _ _ h =>
  Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))

open Classical in
theorem haltFuelCode_le_BBFuel {e n : ℕ} (he : e ≤ n) :
    haltFuelCode (ofNat Code e) ≤ BBFuel n :=
  Finset.le_sup (f := fun i => haltFuelCode (ofNat Code i))
    (Finset.mem_range.mpr (by omega))

open Classical in
theorem BBFuel_halts_iff {e n : ℕ} (he : e ≤ n) :
    (eval (ofNat Code e) 0).Dom ↔ (evaln (BBFuel n) (ofNat Code e) 0).isSome = true := by
  constructor
  · intro hdom
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (haltFuelCode_isSome hdom)
    have hmon := evaln_mono (haltFuelCode_le_BBFuel he) (Option.mem_def.mpr hy)
    rw [Option.mem_def] at hmon
    simp [hmon]
  · intro hsome
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
    exact Part.dom_iff_mem.mpr ⟨y, evaln_sound (Option.mem_def.mpr hy)⟩

private theorem primrec_mem_const_list (S : List ℕ) :
    Primrec (fun e : ℕ => decide (e ∈ S)) := by
  induction S with
  | nil =>
    exact (Primrec.const false).of_eq (fun _ => by simp)
  | cons a l ih =>
    have h1 : Primrec (fun e : ℕ => decide (e = a)) :=
      Primrec.eq.decide.comp Primrec.id (Primrec.const a)
    exact (Primrec.or.comp h1 ih).of_eq (fun e => by simp)

open Classical in
theorem BBFuel_not_eventually_le_computable (f : ℕ → ℕ) (hf : Computable f) :
    ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → BBFuel n ≤ f n := by
  rintro ⟨N, hN⟩
  let S : List ℕ := (List.range N).filter (fun e => decide ((eval (ofNat Code e) 0).Dom))
  let g : Code → Bool := fun c =>
    (decide (encode c < N) && decide (encode c ∈ S)) ||
      (!decide (encode c < N) && !decide (evaln (f (encode c)) c 0 = none))
  have hg : Computable g := by
    have henc : Computable (fun c : Code => encode c) := Computable.encode
    obtain ⟨_, hlt_p⟩ := Primrec.nat_lt
    have hlt : Computable (fun c : Code => decide (encode c < N)) :=
      (hlt_p.to_comp.comp (henc.pair (Computable.const N))).of_eq (fun c => by simp)
    have hmem : Computable (fun c : Code => decide (encode c ∈ S)) :=
      (primrec_mem_const_list S).to_comp.comp henc
    have hfenc : Computable (fun c : Code => f (encode c)) := hf.comp henc
    have hev : Computable (fun c : Code => evaln (f (encode c)) c 0) :=
      primrec_evaln.to_comp.comp ((hfenc.pair Computable.id).pair (Computable.const 0))
    have hne : Computable (fun c : Code => !decide (evaln (f (encode c)) c 0 = none)) :=
      Primrec.not.to_comp.comp
        (Primrec.eq.decide.to_comp.comp hev (Computable.const none))
    have hleft : Computable (fun c : Code => decide (encode c < N) && decide (encode c ∈ S)) :=
      Primrec.and.to_comp.comp hlt hmem
    have hright : Computable (fun c : Code =>
        !decide (encode c < N) && !decide (evaln (f (encode c)) c 0 = none)) :=
      Primrec.and.to_comp.comp (Primrec.not.to_comp.comp hlt) hne
    exact Primrec.or.to_comp.comp hleft hright
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_iff.mpr ⟨g, hg, ?_⟩
  funext c
  apply propext
  by_cases hlt : encode c < N
  · have hS : encode c ∈ S ↔ (eval c 0).Dom := by
      simp [S, List.mem_filter, List.mem_range, hlt, ofNat_encode]
    simp [g, hlt, hS]
  · have hge : N ≤ encode c := Nat.le_of_not_lt hlt
    have hbound : BBFuel (encode c) ≤ f (encode c) := hN (encode c) hge
    have hiff : evaln (f (encode c)) c 0 ≠ none ↔ (eval c 0).Dom := by
      constructor
      · intro hne
        obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
        exact Part.dom_iff_mem.mpr ⟨y, evaln_sound (Option.mem_def.mpr hy)⟩
      · intro hdom
        have hdom' : (eval (ofNat Code (encode c)) 0).Dom := by
          simpa [ofNat_encode] using hdom
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (haltFuelCode_isSome hdom')
        have hle : haltFuelCode (ofNat Code (encode c)) ≤ f (encode c) :=
          (haltFuelCode_le_BBFuel le_rfl).trans hbound
        have hy' := evaln_mono hle (Option.mem_def.mpr hy)
        rw [ofNat_encode, Option.mem_def] at hy'
        simp [hy']
    simp [g, hlt, hiff]

theorem BBFuel_exceeds_computable_io (f : ℕ → ℕ) (hf : Computable f) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ f n < BBFuel n := by
  by_contra h
  push Not at h
  exact BBFuel_not_eventually_le_computable f hf ⟨N, h⟩

theorem BBFuel_not_computable : ¬ Computable BBFuel := fun h =>
  BBFuel_not_eventually_le_computable BBFuel h ⟨0, fun _ _ => le_rfl⟩

open Classical in
noncomputable def KcSettle (x : ℕ) : ℕ :=
  Nat.find (KcFuel_eventually_eq x)

open Classical in
theorem KcFuel_eq_Kc_of_KcSettle_le {x t : ℕ} (ht : KcSettle x ≤ t) :
    KcFuel t x = Kc x :=
  Nat.find_spec (KcFuel_eventually_eq x) t ht

open Classical in
theorem KcSettle_le_BBFuel_Kc (x : ℕ) : KcSettle x ≤ BBFuel (Kc x) := by
  refine Nat.find_min' (KcFuel_eventually_eq x) (fun t ht => ?_)
  have h1 : Kc x ≤ KcFuel t x := Kc_le_KcFuel t x
  have h2 : evaln (haltFuelCode (ofNat Code (Kc x))) (ofNat Code (Kc x)) 0 = some x :=
    evaln_haltFuelCode_eq_some (Kc_spec x)
  have hle : haltFuelCode (ofNat Code (Kc x)) ≤ t :=
    (haltFuelCode_le_BBFuel le_rfl).trans ht
  have h3 : KcFuel t x ≤ Kc x := KcFuel_le_of t x (Kc x) (Or.inl (evaln_mono hle h2))
  exact le_antisymm h3 h1

theorem KcFuel_eq_Kc_of_BBFuel_le {x t : ℕ} (ht : BBFuel (Kc x) ≤ t) :
    KcFuel t x = Kc x :=
  KcFuel_eq_Kc_of_KcSettle_le ((KcSettle_le_BBFuel_Kc x).trans ht)

theorem KcFuel_eq_Kc_of_BBFuel_const_le {x t : ℕ}
    (ht : BBFuel (encode (Code.const x)) ≤ t) :
    KcFuel t x = Kc x :=
  KcFuel_eq_Kc_of_BBFuel_le ((BBFuel_mono (Kc_le_const x)).trans ht)

open Classical in
noncomputable def KcSettleMax (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup KcSettle

open Classical in
theorem KcSettle_le_KcSettleMax {x n : ℕ} (hx : x ≤ n) : KcSettle x ≤ KcSettleMax n :=
  Finset.le_sup (f := KcSettle) (Finset.mem_range.mpr (by omega))

theorem KcSettle_not_bounded_by_computable (B : ℕ → ℕ) (hB : Computable B) :
    ¬ ∀ x : ℕ, KcSettle x ≤ B x := by
  intro hle
  refine no_computable_boredom_time ⟨B, hB, fun x t ht => ?_⟩
  rw [KcFuel_eq_Kc_of_KcSettle_le ((hle x).trans ht),
    KcFuel_eq_Kc_of_KcSettle_le (hle x)]

theorem KcSettleMax_not_eventually_le_computable (f : ℕ → ℕ) (hf : Computable f) :
    ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → KcSettleMax n ≤ f n := by
  rintro ⟨N, hN⟩
  let M : ℕ := KcSettleMax N
  have hB : Computable (fun x : ℕ => max M (f x)) :=
    Primrec.nat_max.to_comp.comp (Computable.const M) hf
  refine KcSettle_not_bounded_by_computable (fun x => max M (f x)) hB (fun x => ?_)
  by_cases hx : x ≤ N
  · exact (KcSettle_le_KcSettleMax hx).trans (le_max_left _ _)
  · exact (KcSettle_le_KcSettleMax le_rfl).trans
      ((hN x (by omega)).trans (le_max_right _ _))

theorem BBFuel_uncomputable_while_KT_computable :
    ¬ Computable BBFuel ∧ Computable KT :=
  ⟨BBFuel_not_computable, KT_computable⟩

theorem BBFuelSize_uncomputable_while_KT_computable :
    ¬ Computable BBFuelSize ∧ Computable KT :=
  ⟨BBFuelSize_not_computable, KT_computable⟩

theorem BBFuelSize_eventually_gt_two_pow :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 2 ^ k < BBFuelSize k :=
  BBFuelSize_eventually_gt (fun k => 2 ^ k) primrec_two_pow.to_comp

theorem BBFuelSize_eventually_exceeds_universe :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → universeOps_lloyd2002 < (BBFuelSize k : ℚ) := by
  obtain ⟨N₀, hN₀⟩ := BBFuelSize_eventually_gt_two_pow
  refine ⟨max N₀ 399, fun k hk => ?_⟩
  have h1 : universeOps_lloyd2002 < (2 : ℚ) ^ k :=
    brute_force_exceeds_universe k (le_trans (le_max_right _ _) hk)
  have h2 : (2 : ℚ) ^ k < (BBFuelSize k : ℚ) := by
    exact_mod_cast hN₀ k (le_trans (le_max_left _ _) hk)
  exact lt_trans h1 h2

theorem BBFuelSize_eventually_exceeds_laptop :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → laptopLifetimeOps < (BBFuelSize k : ℚ) := by
  obtain ⟨N₀, hN₀⟩ := BBFuelSize_eventually_gt_two_pow
  refine ⟨max N₀ 228, fun k hk => ?_⟩
  have h1 : laptopLifetimeOps < (2 : ℚ) ^ k :=
    brute_force_exceeds_laptop_lifetime k (le_trans (le_max_right _ _) hk)
  have h2 : (2 : ℚ) ^ k < (BBFuelSize k : ℚ) := by
    exact_mod_cast hN₀ k (le_trans (le_max_left _ _) hk)
  exact lt_trans h1 h2

theorem BBFuelSize_eventually_exceeds_physical_budgets :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      universeOps_lloyd2002 < (BBFuelSize k : ℚ) ∧
      laptopLifetimeOps < (BBFuelSize k : ℚ) := by
  obtain ⟨N₁, hN₁⟩ := BBFuelSize_eventually_exceeds_universe
  obtain ⟨N₂, hN₂⟩ := BBFuelSize_eventually_exceeds_laptop
  exact ⟨max N₁ N₂, fun k hk =>
    ⟨hN₁ k (le_trans (le_max_left _ _) hk), hN₂ k (le_trans (le_max_right _ _) hk)⟩⟩

theorem no_computable_spectral_gap_stabilization_horizon
    (encode : Code → PhysProof.LatticeHamiltonianDesc)
    (h_comp : Computable encode)
    (h_halting : ∀ c : Code, (eval c 0).Dom ↔ (encode c).hasSpectralGap)
    (decideAt : ℕ → PhysProof.LatticeHamiltonianDesc → Bool)
    (h_dec : Computable₂ decideAt)
    (h_lim : ∀ c : Code,
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
        (decideAt L (encode c) = true ↔ (encode c).hasSpectralGap)) :
    ¬ ∃ M : PhysProof.LatticeHamiltonianDesc → ℕ, Computable M ∧
      ∀ (c : Code) (L : ℕ),
        M (encode c) ≤ L →
          decideAt L (encode c) = decideAt (M (encode c)) (encode c) := by
  rintro ⟨M, hM, hstab⟩
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_iff.mpr
    ⟨fun c => decideAt (M (encode c)) (encode c), ?_, ?_⟩
  · exact h_dec.comp (hM.comp h_comp) h_comp
  · funext c
    apply propext
    dsimp only
    obtain ⟨L₀, hL₀⟩ := h_lim c
    have h1 : decideAt (max L₀ (M (encode c))) (encode c) =
        decideAt (M (encode c)) (encode c) :=
      hstab c (max L₀ (M (encode c))) (le_max_right _ _)
    rw [← h1]
    exact (h_halting c).trans (hL₀ (max L₀ (M (encode c))) (le_max_left _ _)).symm

theorem no_computable_spectral_gap_horizon_of_thm1
    (hcpw : PhysProof.CubittPerezWolfTheorem1Property) :
    ∃ (encode : Code → PhysProof.LatticeHamiltonianDesc),
      Computable encode ∧
      (∀ c : Code, (eval c 0).Dom ↔ (encode c).hasSpectralGap) ∧
      ∀ (decideAt : ℕ → PhysProof.LatticeHamiltonianDesc → Bool),
        Computable₂ decideAt →
        (∀ c : Code, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
          (decideAt L (encode c) = true ↔ (encode c).hasSpectralGap)) →
        ¬ ∃ M : PhysProof.LatticeHamiltonianDesc → ℕ, Computable M ∧
          ∀ (c : Code) (L : ℕ),
            M (encode c) ≤ L →
              decideAt L (encode c) = decideAt (M (encode c)) (encode c) := by
  obtain ⟨encode, h_comp, h_halting⟩ := hcpw
  exact ⟨encode, h_comp, h_halting, fun decideAt h_dec h_lim =>
    no_computable_spectral_gap_stabilization_horizon
      encode h_comp h_halting decideAt h_dec h_lim⟩

theorem fixed_lattice_size_misses_cpw_code
    (encode : Code → PhysProof.LatticeHamiltonianDesc)
    (h_comp : Computable encode)
    (h_halting : ∀ c : Code, (eval c 0).Dom ↔ (encode c).hasSpectralGap)
    (L : ℕ) :
    ∃ c : Code, ¬ ((encode c).hasSpectralGap ↔ (encode c).finiteVolumeHasGap L) := by
  by_contra h
  push Not at h
  obtain ⟨f, hf, hfp⟩ :=
    ComputablePred.computable_iff.mp
      (PhysProof.LatticeHamiltonianDesc.computable_finiteVolumeHasGap L)
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_iff.mpr ⟨fun c => f (encode c), hf.comp h_comp, ?_⟩
  funext c
  apply propext
  dsimp only
  exact (h_halting c).trans ((h c).trans (congrFun hfp (encode c)).to_iff)

example :
    let decideAt : ℕ → PhysProof.LatticeHamiltonianDesc → Bool :=
      fun _ desc => decide (desc.localDim = 2)
    ∃ M : PhysProof.LatticeHamiltonianDesc → ℕ, Computable M ∧
      ∀ (desc : PhysProof.LatticeHamiltonianDesc) (L : ℕ),
        M desc ≤ L → decideAt L desc = decideAt (M desc) desc :=
  ⟨fun _ => 0, Computable.const 0, fun _ _ _ => rfl⟩

theorem finite_state_orbit_revisits {S : Type} [Fintype S] (step : S → S) (s₀ : S) :
    ∃ i j : ℕ, i < j ∧ j ≤ Fintype.card S ∧ step^[i] s₀ = step^[j] s₀ := by
  have hlt : Fintype.card S < Fintype.card (Fin (Fintype.card S + 1)) := by simp
  obtain ⟨a, b, hab, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card S + 1) => step^[k.val] s₀) hlt
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · exact ⟨a.val, b.val, h, Nat.lt_succ_iff.mp b.isLt, heq⟩
  · exact ⟨b.val, a.val, h, Nat.lt_succ_iff.mp a.isLt, heq.symm⟩

open Classical in
theorem finite_state_reachability_lt_card {S : Type} [Fintype S]
    (step : S → S) (s₀ : S) (P : S → Prop) (h : ∃ t : ℕ, P (step^[t] s₀)) :
    ∃ t : ℕ, t < Fintype.card S ∧ P (step^[t] s₀) := by
  let t₀ : ℕ := Nat.find h
  have ht₀ : P (step^[t₀] s₀) := Nat.find_spec h
  by_cases hlt : t₀ < Fintype.card S
  · exact ⟨t₀, hlt, ht₀⟩
  · exfalso
    obtain ⟨i, j, hij, hj, heq⟩ := finite_state_orbit_revisits step s₀
    have hj_le : j ≤ t₀ := hj.trans (Nat.le_of_not_lt hlt)
    let r : ℕ := t₀ - j
    have hjr : j + r = t₀ := by omega
    have hir_lt : i + r < t₀ := by omega
    have hstep : step^[i + r] s₀ = step^[t₀] s₀ := by
      rw [Nat.add_comm i r, Function.iterate_add_apply, heq,
        ← Function.iterate_add_apply, Nat.add_comm r j, hjr]
    have hP : P (step^[i + r] s₀) := by rwa [hstep]
    exact Nat.find_min h hir_lt hP

theorem bitvec_machine_reachability_lt_two_pow (B : ℕ)
    (step : (Fin B → Bool) → (Fin B → Bool)) (s₀ : Fin B → Bool)
    (P : (Fin B → Bool) → Prop) (h : ∃ t : ℕ, P (step^[t] s₀)) :
    ∃ t : ℕ, t < 2 ^ B ∧ P (step^[t] s₀) := by
  obtain ⟨t, ht, hP⟩ := finite_state_reachability_lt_card step s₀ P h
  have hcard : Fintype.card (Fin B → Bool) = 2 ^ B := by
    simp [Fintype.card_pi, Fintype.card_bool]
  exact ⟨t, hcard ▸ ht, hP⟩

theorem busy_beaver_exceeds_finite_bit_horizon :
    ∃ N : ℕ, ∀ B : ℕ, N ≤ B → 2 ^ B < BBFuelSize B :=
  BBFuelSize_eventually_gt_two_pow

theorem busy_beaver_exceeds_scaled_bit_horizon (c : ℕ) :
    ∃ N : ℕ, ∀ B : ℕ, N ≤ B → 2 ^ (c * B) < BBFuelSize B :=
  BBFuelSize_eventually_gt (fun B => 2 ^ (c * B))
    (primrec_two_pow.to_comp.comp
      ((Primrec.nat_mul.comp (Primrec.const c) Primrec.id).to_comp))

theorem two_bit_counter_tight :
    let step : (Fin 2 → Bool) → (Fin 2 → Bool) := fun s i =>
      if i.val = 0 then !s 0 else xor (s 1) (s 0)
    let s₀ : Fin 2 → Bool := fun _ => false
    (step^[3] s₀ 0 = true ∧ step^[3] s₀ 1 = true) ∧
    ∀ t < 3, ¬ (step^[t] s₀ 0 = true ∧ step^[t] s₀ 1 = true) := by
  refine ⟨by decide, fun t ht => ?_⟩
  interval_cases t <;> decide

assert_no_sorry codeSize
assert_no_sorry codeSize_pos
assert_no_sorry constCode
assert_no_sorry codeSize_constCode
assert_no_sorry eval_constCode
assert_no_sorry codesOfSizeLeList
assert_no_sorry mem_codesOfSizeLeList
assert_no_sorry codesOfSizeLe
assert_no_sorry mem_codesOfSizeLe
assert_no_sorry exists_evaln_isSome_of_dom
assert_no_sorry haltFuelCode
assert_no_sorry outputOfCode
assert_no_sorry haltFuelCode_isSome
assert_no_sorry evaln_haltFuelCode_eq_some
assert_no_sorry haltFuelCode_le_of_evaln
assert_no_sorry haltFuelCode_eq_zero_of_not_dom
assert_no_sorry outputOfCode_eq_of_mem
assert_no_sorry outputOfCode_eq_zero_of_not_dom
assert_no_sorry BBOutSize
assert_no_sorry BBFuelSize
assert_no_sorry BBOutSize_mono
assert_no_sorry BBFuelSize_mono
assert_no_sorry le_BBOutSize_of_mem
assert_no_sorry haltFuelCode_le_BBFuelSize
assert_no_sorry one_le_BBOutSize_one
assert_no_sorry one_le_BBFuelSize_one
assert_no_sorry lt_of_evaln_zero
assert_no_sorry output_lt_haltFuel_comp_zero
assert_no_sorry BBOutSize_lt_BBFuelSize
assert_no_sorry BBOutSize_eventually_gt
assert_no_sorry BBFuelSize_eventually_gt
assert_no_sorry BBOutSize_not_computable
assert_no_sorry BBFuelSize_not_computable
assert_no_sorry BBFuelSize_not_bounded_by_computable
assert_no_sorry BBFuel
assert_no_sorry BBFuel_mono
assert_no_sorry haltFuelCode_le_BBFuel
assert_no_sorry BBFuel_halts_iff
assert_no_sorry BBFuel_not_eventually_le_computable
assert_no_sorry BBFuel_exceeds_computable_io
assert_no_sorry BBFuel_not_computable
assert_no_sorry KcSettle
assert_no_sorry KcFuel_eq_Kc_of_KcSettle_le
assert_no_sorry KcSettle_le_BBFuel_Kc
assert_no_sorry KcFuel_eq_Kc_of_BBFuel_le
assert_no_sorry KcFuel_eq_Kc_of_BBFuel_const_le
assert_no_sorry KcSettleMax
assert_no_sorry KcSettle_le_KcSettleMax
assert_no_sorry KcSettle_not_bounded_by_computable
assert_no_sorry KcSettleMax_not_eventually_le_computable
assert_no_sorry BBFuel_uncomputable_while_KT_computable
assert_no_sorry BBFuelSize_uncomputable_while_KT_computable
assert_no_sorry BBFuelSize_eventually_gt_two_pow
assert_no_sorry BBFuelSize_eventually_exceeds_universe
assert_no_sorry BBFuelSize_eventually_exceeds_laptop
assert_no_sorry BBFuelSize_eventually_exceeds_physical_budgets
assert_no_sorry no_computable_spectral_gap_stabilization_horizon
assert_no_sorry no_computable_spectral_gap_horizon_of_thm1
assert_no_sorry fixed_lattice_size_misses_cpw_code
assert_no_sorry finite_state_orbit_revisits
assert_no_sorry finite_state_reachability_lt_card
assert_no_sorry bitvec_machine_reachability_lt_two_pow
assert_no_sorry busy_beaver_exceeds_finite_bit_horizon
assert_no_sorry busy_beaver_exceeds_scaled_bit_horizon
assert_no_sorry two_bit_counter_tight

assert_pure_kernel codeSize
assert_pure_kernel codeSize_pos
assert_pure_kernel constCode
assert_pure_kernel codeSize_constCode
assert_pure_kernel eval_constCode
assert_pure_kernel codesOfSizeLeList
assert_pure_kernel mem_codesOfSizeLeList
assert_pure_kernel codesOfSizeLe
assert_pure_kernel mem_codesOfSizeLe
assert_pure_kernel exists_evaln_isSome_of_dom
assert_pure_kernel haltFuelCode
assert_pure_kernel outputOfCode
assert_pure_kernel haltFuelCode_isSome
assert_pure_kernel evaln_haltFuelCode_eq_some
assert_pure_kernel haltFuelCode_le_of_evaln
assert_pure_kernel haltFuelCode_eq_zero_of_not_dom
assert_pure_kernel outputOfCode_eq_of_mem
assert_pure_kernel outputOfCode_eq_zero_of_not_dom
assert_pure_kernel BBOutSize
assert_pure_kernel BBFuelSize
assert_pure_kernel BBOutSize_mono
assert_pure_kernel BBFuelSize_mono
assert_pure_kernel le_BBOutSize_of_mem
assert_pure_kernel haltFuelCode_le_BBFuelSize
assert_pure_kernel one_le_BBOutSize_one
assert_pure_kernel one_le_BBFuelSize_one
assert_pure_kernel lt_of_evaln_zero
assert_pure_kernel output_lt_haltFuel_comp_zero
assert_pure_kernel BBOutSize_lt_BBFuelSize
assert_pure_kernel BBOutSize_eventually_gt
assert_pure_kernel BBFuelSize_eventually_gt
assert_pure_kernel BBOutSize_not_computable
assert_pure_kernel BBFuelSize_not_computable
assert_pure_kernel BBFuelSize_not_bounded_by_computable
assert_pure_kernel BBFuel
assert_pure_kernel BBFuel_mono
assert_pure_kernel haltFuelCode_le_BBFuel
assert_pure_kernel BBFuel_halts_iff
assert_pure_kernel BBFuel_not_eventually_le_computable
assert_pure_kernel BBFuel_exceeds_computable_io
assert_pure_kernel BBFuel_not_computable
assert_pure_kernel KcSettle
assert_pure_kernel KcFuel_eq_Kc_of_KcSettle_le
assert_pure_kernel KcSettle_le_BBFuel_Kc
assert_pure_kernel KcFuel_eq_Kc_of_BBFuel_le
assert_pure_kernel KcFuel_eq_Kc_of_BBFuel_const_le
assert_pure_kernel KcSettleMax
assert_pure_kernel KcSettle_le_KcSettleMax
assert_pure_kernel KcSettle_not_bounded_by_computable
assert_pure_kernel KcSettleMax_not_eventually_le_computable
assert_pure_kernel BBFuel_uncomputable_while_KT_computable
assert_pure_kernel BBFuelSize_uncomputable_while_KT_computable
assert_pure_kernel BBFuelSize_eventually_gt_two_pow
assert_pure_kernel BBFuelSize_eventually_exceeds_universe
assert_pure_kernel BBFuelSize_eventually_exceeds_laptop
assert_pure_kernel BBFuelSize_eventually_exceeds_physical_budgets
assert_pure_kernel no_computable_spectral_gap_stabilization_horizon
assert_pure_kernel no_computable_spectral_gap_horizon_of_thm1
assert_pure_kernel fixed_lattice_size_misses_cpw_code
assert_pure_kernel finite_state_orbit_revisits
assert_pure_kernel finite_state_reachability_lt_card
assert_pure_kernel bitvec_machine_reachability_lt_two_pow
assert_pure_kernel busy_beaver_exceeds_finite_bit_horizon
assert_pure_kernel busy_beaver_exceeds_scaled_bit_horizon
assert_pure_kernel two_bit_counter_tight

end PhysProof.BusyBeaver
