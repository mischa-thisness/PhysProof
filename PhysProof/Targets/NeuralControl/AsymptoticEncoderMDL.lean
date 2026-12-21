import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.InformationTheory.VariationalMDLCode
import PhysProof.Foundations.AlgorithmicInfo.AsymptoticTwoPartMDL

/-! Asymptotic Looped Encoder MDL — Clean-room CC0-1.0 self-delimiting `(R_t + 2)`-layer hard-attention fuel-bounded encoder, exact product-Rademacher Theorem 2 expectation, Kraft-valid Table 2 hierarchy, and Elias gamma header upgrade. -/

set_option linter.style.longLine false

namespace PhysProof.NeuralControl.AsymptoticEncoderMDL

open Real Finset
open Nat.Partrec (Code)
open PhysProof.InformationTheory PhysProof.InformationTheory.VariationalMDL
open PhysProof.AlgorithmicInfo.AsymptoticTwoPartMDL
open scoped BigOperators

def listMaxQ : List ℚ → ℚ
  | [] => 0
  | [a] => a
  | a :: b :: rest => max a (listMaxQ (b :: rest))

theorem listMaxQ_ge_mem : ∀ {l : List ℚ} {q : ℚ}, q ∈ l → q ≤ listMaxQ l
  | [], _, h => by cases h
  | [a], q, h => by
    simp only [List.mem_singleton] at h
    subst h
    exact le_rfl
  | a :: b :: rest, q, h => by
    cases h with
    | head => exact le_max_left a _
    | tail _ hrest => exact le_trans (listMaxQ_ge_mem hrest) (le_max_right a _)

def avgHardmaxAux (m : ℚ) : List ℚ → List ℚ → ℚ × ℕ
  | [], _ => (0, 0)
  | _, [] => (0, 0)
  | s :: ss, v :: vs =>
    let (acc, cnt) := avgHardmaxAux m ss vs
    if s = m then (v + acc, cnt + 1) else (acc, cnt)

def avgHardmax (scores values : List ℚ) : ℚ :=
  let m := listMaxQ scores
  let (total, cnt) := avgHardmaxAux m scores values
  if cnt = 0 then 0 else total / (cnt : ℚ)

theorem avgHardmax_two_unique_left {s₀ s₁ v₀ v₁ : ℚ} (h : s₁ < s₀) :
    avgHardmax [s₀, s₁] [v₀, v₁] = v₀ := by
  have hmax : max s₀ s₁ = s₀ := max_eq_left h.le
  have hne : s₁ ≠ s₀ := ne_of_lt h
  simp [avgHardmax, listMaxQ, avgHardmaxAux, hmax, hne]

theorem avgHardmax_two_unique_right {s₀ s₁ v₀ v₁ : ℚ} (h : s₀ < s₁) :
    avgHardmax [s₀, s₁] [v₀, v₁] = v₁ := by
  have hmax : max s₀ s₁ = s₁ := max_eq_right h.le
  have hne : s₀ ≠ s₁ := ne_of_lt h
  simp [avgHardmax, listMaxQ, avgHardmaxAux, hmax, hne]

theorem avgHardmax_two_tie_mean (s v₀ v₁ : ℚ) :
    avgHardmax [s, s] [v₀, v₁] = (v₀ + v₁) / 2 := by
  simp [avgHardmax, listMaxQ, avgHardmaxAux]

abbrev PromptTape (R_s : ℕ) : Type := Fin R_s → Ternary

def ternaryToBool? : Ternary → Option Bool
  | .neg => some false
  | .pos => some true
  | .zero => none

def encodeSelfDelimitingTape (R_s : ℕ) (z : List Bool) : PromptTape R_s :=
  let enc := prefixEncode z
  fun i =>
    if h : i.val < enc.length then
      boolToTernary (enc[i.val]'h)
    else
      .zero

def tapeToTernaryList (R_s : ℕ) (tape : PromptTape R_s) : List Ternary :=
  (List.finRange R_s).map tape

def parsePrefixUnary : List Ternary → ℕ → Option (ℕ × List Ternary)
  | [], _ => none
  | .neg :: rest, k => parsePrefixUnary rest (k + 1)
  | .pos :: rest, k => some (k, rest)
  | .zero :: _, _ => none

def parseExactBits : ℕ → List Ternary → Option (List Bool)
  | 0, _ => some []
  | _ + 1, [] => none
  | k + 1, .neg :: rest => (parseExactBits k rest).map (false :: ·)
  | k + 1, .pos :: rest => (parseExactBits k rest).map (true :: ·)
  | _ + 1, .zero :: _ => none

def decodeSelfDelimitingList (ts : List Ternary) : Option (List Bool) :=
  match parsePrefixUnary ts 0 with
  | none => none
  | some (k, rest) => parseExactBits k rest

def decodeSelfDelimitingTape (R_s : ℕ) (tape : PromptTape R_s) : Option (List Bool) :=
  decodeSelfDelimitingList (tapeToTernaryList R_s tape)

private theorem parsePrefixUnary_replicate_neg :
    ∀ (m k : ℕ) (rest : List Ternary),
      parsePrefixUnary (List.replicate m Ternary.neg ++ Ternary.pos :: rest) k =
        some (k + m, rest)
  | 0, k, rest => by simp [parsePrefixUnary]
  | m + 1, k, rest => by
    simp only [List.replicate_succ, List.cons_append, parsePrefixUnary]
    rw [parsePrefixUnary_replicate_neg m (k + 1) rest]
    congr 2
    omega

private theorem parseExactBits_boolToTernary_append :
    ∀ (z : List Bool) (tail : List Ternary),
      parseExactBits z.length (z.map boolToTernary ++ tail) = some z
  | [], tail => rfl
  | b :: bs, tail => by
    cases b <;> simp [boolToTernary, parseExactBits, parseExactBits_boolToTernary_append bs tail]

theorem decodeSelfDelimitingList_prefixEncode_append (z : List Bool) (tail : List Ternary) :
    decodeSelfDelimitingList ((prefixEncode z).map boolToTernary ++ tail) = some z := by
  unfold decodeSelfDelimitingList prefixEncode
  have hmap : ((List.replicate z.length false ++ [true] ++ z).map boolToTernary) ++ tail =
      List.replicate z.length Ternary.neg ++
        Ternary.pos :: (z.map boolToTernary ++ tail) := by
    simp [boolToTernary, List.map_append, List.map_replicate, List.append_assoc]
  rw [hmap, parsePrefixUnary_replicate_neg z.length 0]
  simp [parseExactBits_boolToTernary_append z tail]

theorem decodeSelfDelimitingTape_invariant_suffix (R_s : ℕ) (z : List Bool)
    (hlen : prefixCodeLength z ≤ R_s) (tape : PromptTape R_s)
    (hagree : ∀ (i : Fin R_s) (hi : i.val < (prefixEncode z).length),
      tape i = boolToTernary ((prefixEncode z)[i.val]'hi)) :
    decodeSelfDelimitingTape R_s tape = some z := by
  unfold decodeSelfDelimitingTape tapeToTernaryList
  set L : ℕ := (prefixEncode z).length
  have hL : L = prefixCodeLength z := prefixEncode_length z
  have hL_le : L ≤ R_s := hL ▸ hlen
  have hsplit : (List.finRange R_s).map tape =
      ((List.finRange R_s).map tape).take L ++ ((List.finRange R_s).map tape).drop L :=
    (List.take_append_drop L _).symm
  have htake : ((List.finRange R_s).map tape).take L = (prefixEncode z).map boolToTernary := by
    apply List.ext_getElem
    · simp [L, hL_le]
    · intro i h1 h2
      have hiL : i < L := by simpa [L, hL_le] using h1
      simp only [List.getElem_take, List.getElem_map, List.getElem_finRange]
      exact hagree ⟨i, lt_of_lt_of_le hiL hL_le⟩ hiL
  rw [hsplit, htake]
  exact decodeSelfDelimitingList_prefixEncode_append z _

theorem decodeSelfDelimitingTape_encode (R_s : ℕ) (z : List Bool)
    (hlen : prefixCodeLength z ≤ R_s) :
    decodeSelfDelimitingTape R_s (encodeSelfDelimitingTape R_s z) = some z := by
  refine decodeSelfDelimitingTape_invariant_suffix R_s z hlen _ fun i hi => ?_
  unfold encodeSelfDelimitingTape
  simp only [hi, ↓reduceDIte]

def tm2SymbolToTernaryPair : Turing.PartrecToTM2.Γ' → Ternary × Ternary
  | .consₗ => (.neg, .neg)
  | .cons => (.neg, .pos)
  | .bit0 => (.pos, .neg)
  | .bit1 => (.pos, .pos)

theorem tm2SymbolToTernaryPair_injective : Function.Injective tm2SymbolToTernaryPair := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

structure EncoderState (Y : Type*) where
  fuelUsed : ℕ
  programIndex : ℕ
  inputCode : ℕ
  halted : Bool
  logitSlots : Y → ℚ

structure LoopedHardAttentionEncoder (X Y : Type*) [Encodable X] [Fintype Y] [Nonempty Y] where
  R_t : ℕ
  R_s : ℕ
  decodeLogits : ℕ → Option (Y → ℚ)

def LoopedHardAttentionEncoder.numLayers {X Y : Type*} [Encodable X] [Fintype Y] [Nonempty Y]
    (E : LoopedHardAttentionEncoder X Y) : ℕ :=
  E.R_t + 2

def LoopedHardAttentionEncoder.loadLayer {X Y : Type*} [Encodable X] [Fintype Y] [Nonempty Y]
    (E : LoopedHardAttentionEncoder X Y) (tape : PromptTape E.R_s)
    (x : X) : Option (EncoderState Y) :=
  match decodeSelfDelimitingTape E.R_s tape with
  | none => none
  | some z =>
    some
      { fuelUsed := 0
        programIndex := bitsToNat z
        inputCode := Encodable.encode x
        halted := false
        logitSlots := fun _ => 0 }

def LoopedHardAttentionEncoder.sharedLoopLayer {X Y : Type*} [Encodable X] [Fintype Y] [Nonempty Y]
    (E : LoopedHardAttentionEncoder X Y) (st : EncoderState Y) : EncoderState Y :=
  let nextFuel := st.fuelUsed + 1
  match Code.evaln nextFuel (Denumerable.ofNat Code st.programIndex) st.inputCode with
  | some codeOut =>
    match E.decodeLogits codeOut with
    | some q =>
      { st with
        fuelUsed := nextFuel
        halted := true
        logitSlots := q }
    | none =>
      { st with
        fuelUsed := nextFuel }
  | none =>
    { st with
      fuelUsed := nextFuel }

def LoopedHardAttentionEncoder.readoutLayer {Y : Type*}
    (st : EncoderState Y) : Option (Y → ℚ) :=
  if st.halted then
    some (fun y => avgHardmax [1, 0] [st.logitSlots y, 0])
  else
    none

def LoopedHardAttentionEncoder.runOnInput {X Y : Type*} [Encodable X] [Fintype Y] [Nonempty Y]
    (E : LoopedHardAttentionEncoder X Y) (tape : PromptTape E.R_s) (x : X) : Option (Y → ℚ) :=
  match E.loadLayer tape x with
  | none => none
  | some st0 =>
    let stT := Nat.iterate E.sharedLoopLayer E.R_t st0
    LoopedHardAttentionEncoder.readoutLayer stT

open Classical in
noncomputable def LoopedHardAttentionEncoder.run {X Y : Type*}
    [Encodable X] [DecidableEq X] [Fintype Y] [Nonempty Y]
    (E : LoopedHardAttentionEncoder X Y) (S : Finset X) (tape : PromptTape E.R_s) :
    Option (RationalLogitModel X Y) :=
  if h : ∀ x ∈ S, (E.runOnInput tape x).isSome then
    some (fun x =>
      if hx : x ∈ S then
        (E.runOnInput tape x).get (h x hx)
      else
        fun _ => 0)
  else
    none

theorem LoopedHardAttentionEncoder.run_eq_some_of_all {X Y : Type*}
    [Encodable X] [DecidableEq X] [Fintype Y] [Nonempty Y]
    (E : LoopedHardAttentionEncoder X Y) (S : Finset X) (tape : PromptTape E.R_s)
    (hall : ∀ x ∈ S, (E.runOnInput tape x).isSome) :
    ∃ g, E.run S tape = some g ∧ ∀ (x : X) (hx : x ∈ S), g x = (E.runOnInput tape x).get (hall x hx) := by
  unfold LoopedHardAttentionEncoder.run
  split_ifs
  refine ⟨_, rfl, fun x hx => ?_⟩
  simp only [hx, ↓reduceDIte]

private theorem sharedLoopLayer_invariants {X Y : Type*}
    [Encodable X] [Fintype Y] [Nonempty Y]
    (E : LoopedHardAttentionEncoder X Y) (st : EncoderState Y) :
    (E.sharedLoopLayer st).fuelUsed = st.fuelUsed + 1 ∧
    (E.sharedLoopLayer st).programIndex = st.programIndex ∧
    (E.sharedLoopLayer st).inputCode = st.inputCode := by
  unfold LoopedHardAttentionEncoder.sharedLoopLayer
  dsimp only
  cases Code.evaln (st.fuelUsed + 1) (Denumerable.ofNat Code st.programIndex) st.inputCode with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some codeOut =>
    dsimp only
    cases E.decodeLogits codeOut with
    | none => exact ⟨rfl, rfl, rfl⟩
    | some _ => exact ⟨rfl, rfl, rfl⟩

private theorem sharedLoopLayer_evaln_some {X Y : Type*}
    [Encodable X] [Fintype Y] [Nonempty Y]
    (E : LoopedHardAttentionEncoder X Y) (st : EncoderState Y) (out : ℕ) (q : Y → ℚ)
    (hev : Code.evaln (st.fuelUsed + 1) (Denumerable.ofNat Code st.programIndex) st.inputCode =
      some out)
    (hdec : E.decodeLogits out = some q) :
    (E.sharedLoopLayer st).halted = true ∧ (E.sharedLoopLayer st).logitSlots = q := by
  unfold LoopedHardAttentionEncoder.sharedLoopLayer
  dsimp only
  rw [hev]
  dsimp only
  rw [hdec]
  exact ⟨rfl, rfl⟩

private theorem iterate_sharedLoopLayer_invariants {X Y : Type*}
    [Encodable X] [Fintype Y] [Nonempty Y]
    (E : LoopedHardAttentionEncoder X Y) (st0 : EncoderState Y) :
    ∀ k : ℕ,
      (Nat.iterate E.sharedLoopLayer k st0).fuelUsed = st0.fuelUsed + k ∧
      (Nat.iterate E.sharedLoopLayer k st0).programIndex = st0.programIndex ∧
      (Nat.iterate E.sharedLoopLayer k st0).inputCode = st0.inputCode
  | 0 => ⟨rfl, rfl, rfl⟩
  | k + 1 => by
    obtain ⟨hf, hp, hi⟩ := iterate_sharedLoopLayer_invariants E st0 k
    rw [Function.iterate_succ_apply']
    obtain ⟨sf, sp, si⟩ := sharedLoopLayer_invariants E (Nat.iterate E.sharedLoopLayer k st0)
    exact ⟨by omega, sp.trans hp, si.trans hi⟩

theorem loopedEncoder_simulates_evaln_on_tape {X Y : Type*} [Encodable X] [Fintype Y] [Nonempty Y]
    (E : LoopedHardAttentionEncoder X Y) (z : List Bool) (tape : PromptTape E.R_s)
    (hdecTape : decodeSelfDelimitingTape E.R_s tape = some z)
    (x : X) (out : ℕ) (q : Y → ℚ)
    (hev : Code.evaln E.R_t (Denumerable.ofNat Code (bitsToNat z)) (Encodable.encode x) = some out)
    (hdec : E.decodeLogits out = some q) :
    E.runOnInput tape x = some q := by
  unfold LoopedHardAttentionEncoder.runOnInput LoopedHardAttentionEncoder.loadLayer
  rw [hdecTape]
  dsimp only
  cases hRt : E.R_t with
  | zero =>
    rw [hRt] at hev
    simp [Code.evaln] at hev
  | succ k =>
    rw [Function.iterate_succ_apply']
    set st0 : EncoderState Y :=
      { fuelUsed := 0, programIndex := bitsToNat z, inputCode := Encodable.encode x,
        halted := false, logitSlots := fun _ => 0 }
    set stK := Nat.iterate E.sharedLoopLayer k st0
    obtain ⟨hf, hp, hi⟩ := iterate_sharedLoopLayer_invariants E st0 k
    have hst0_fuel : st0.fuelUsed = 0 := rfl
    have hfuel : stK.fuelUsed + 1 = k + 1 := by
      change (Nat.iterate E.sharedLoopLayer k st0).fuelUsed + 1 = k + 1
      omega
    have hprog : stK.programIndex = bitsToNat z := hp
    have hin : stK.inputCode = Encodable.encode x := hi
    rw [hRt] at hev
    have hev' : Code.evaln (stK.fuelUsed + 1) (Denumerable.ofNat Code stK.programIndex)
        stK.inputCode = some out := by
      rw [hfuel, hprog, hin]
      exact hev
    obtain ⟨hhalt, hlog⟩ := sharedLoopLayer_evaln_some E stK out q hev' hdec
    unfold LoopedHardAttentionEncoder.readoutLayer
    rw [hhalt, hlog]
    simp only [↓reduceIte]
    congr 1
    funext y
    exact avgHardmax_two_unique_left (by norm_num : (0 : ℚ) < 1)

theorem datasetProb_congr_on_set {X Y : Type*} [Fintype Y]
    (f g : RationalLogitModel X Y) (S : Finset X) (D : List (X × Y))
    (hD : ∀ p ∈ D, p.1 ∈ S) (heq : ∀ x ∈ S, f x = g x) :
    datasetProb f D = datasetProb g D := by
  induction D with
  | nil => rfl
  | cons p ps ih =>
    unfold datasetProb
    have hp : p.1 ∈ S := hD p (List.Mem.head _)
    have hps : ∀ r ∈ ps, r.1 ∈ S := fun r hr => hD r (List.Mem.tail _ hr)
    rw [heq p.1 hp, ih hps]

structure AsymptoticallyOptimalCompiler (X Y : Type*) [Encodable X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] (decodeLogits : ℕ → Option (Y → ℚ)) where
  overheadBits : ℝ
  compile : (S : Finset X) → (R_t R_s : ℕ) → List Bool → Option (RationalLogitModel X Y)
  promptCodeBits : List Bool → ℝ
  promptCodeBits_kraft_summable : Summable (fun z : List Bool => (2 : ℝ) ^ (-promptCodeBits z))
  promptCodeBits_kraft_le_one : ∑' z : List Bool, (2 : ℝ) ^ (-promptCodeBits z) ≤ 1
  simulates_bounded : ∀ (S : Finset X) (R_t R_s : ℕ) (e : ℕ),
    HaltsWithin S R_t R_s decodeLogits e →
    let z := natToBits e
    promptCodeBits z ≤ (natPrefixLen e : ℝ) + overheadBits ∧
    ∀ f, evalModelWithin S R_t R_s decodeLogits e = some f →
      ∃ g, compile S R_t R_s z = some g ∧ ∀ x ∈ S, g x = f x

def canonicalEncoder (X Y : Type*) [Encodable X] [Fintype Y] [Nonempty Y]
    (R_t R_s : ℕ) (decodeLogits : ℕ → Option (Y → ℚ)) :
    LoopedHardAttentionEncoder X Y where
  R_t := R_t
  R_s := R_s
  decodeLogits := decodeLogits

theorem canonicalEncoder_run_on_haltsWithin {X Y : Type*}
    [Encodable X] [DecidableEq X] [Fintype Y] [Nonempty Y]
    (S : Finset X) (R_t R_s : ℕ) (decodeLogits : ℕ → Option (Y → ℚ))
    (e : ℕ) (hw : HaltsWithin S R_t R_s decodeLogits e)
    (tape : PromptTape R_s) (hdecTape : decodeSelfDelimitingTape R_s tape = some (natToBits e))
    (f : RationalLogitModel X Y) (hf : evalModelWithin S R_t R_s decodeLogits e = some f) :
    ∃ g, (canonicalEncoder X Y R_t R_s decodeLogits).run S tape = some g ∧
      ∀ x ∈ S, g x = f x := by
  set E := canonicalEncoder X Y R_t R_s decodeLogits
  have hpoint : ∀ x ∈ S, E.runOnInput tape x = some (f x) := by
    intro x hx
    obtain ⟨out, q, hev, hdec⟩ := hw.2 x hx
    have hrun := loopedEncoder_simulates_evaln_on_tape E (natToBits e) tape hdecTape x out q
      (by
        change Code.evaln R_t (Denumerable.ofNat Code (bitsToNat (natToBits e))) (Encodable.encode x) = some out
        rwa [bitsToNat_natToBits]) hdec
    have hf_val : f x = q := by
      have hm := (evalModelWithin_eq_some_iff S R_t R_s decodeLogits e f).mp hf
      have hhal : HaltsOnSet S decodeLogits e := HaltsWithin.to_haltsOnSet hw
      have heval_eq : evalModelOnSet S decodeLogits e = some f := hm.2
      unfold evalModelOnSet at heval_eq
      simp only [hhal, ↓reduceDIte] at heval_eq
      have hfun := Option.some.inj heval_eq
      rw [← hfun]
      dsimp only
      simp only [hx, ↓reduceDIte]
      have hspec := (hhal x hx).choose_spec.choose_spec
      have hout_eq : (hhal x hx).choose = out :=
        Part.mem_unique hspec.1 (Code.evaln_sound hev)
      have hdec_eq : decodeLogits out = some (hhal x hx).choose_spec.choose :=
        (congrArg decodeLogits hout_eq).symm.trans hspec.2
      exact Option.some.inj (hdec_eq.symm.trans hdec)
    rw [hf_val]
    exact hrun
  have hall : ∀ x ∈ S, (E.runOnInput tape x).isSome := fun x hx => by
    rw [hpoint x hx]
    rfl
  obtain ⟨g, hrun, hg⟩ := E.run_eq_some_of_all S tape hall
  refine ⟨g, hrun, fun x hx => ?_⟩
  rw [hg x hx]
  exact Option.some.inj ((Option.some_get (hall x hx)).trans (hpoint x hx))

private lemma two_rpow_neg_eq_half_pow (n : ℕ) :
    (2 : ℝ) ^ (-(n : ℝ)) = (1 / 2 : ℝ) ^ n := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div, inv_pow]

noncomputable def loopedEncoderCompiler (X Y : Type*) [Encodable X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] (decodeLogits : ℕ → Option (Y → ℚ)) :
    AsymptoticallyOptimalCompiler X Y decodeLogits where
  overheadBits := 0
  compile := fun S R_t R_s z =>
    (canonicalEncoder X Y R_t R_s decodeLogits).run S (encodeSelfDelimitingTape R_s z)
  promptCodeBits := fun z => (prefixCodeLength z : ℝ)
  promptCodeBits_kraft_summable := by
    have heq : (fun z : List Bool => (2 : ℝ) ^ (-(prefixCodeLength z : ℝ))) =
        fun z => (1 / 2 : ℝ) ^ (prefixCodeLength z) := funext fun z => two_rpow_neg_eq_half_pow _
    rw [heq]
    have hcomp := natPrefixLen_kraft_summable.comp_injective bitsNatEquiv.injective
    refine hcomp.congr fun z => ?_
    change (1 / 2 : ℝ) ^ natPrefixLen (bitsToNat z) = (1 / 2 : ℝ) ^ prefixCodeLength z
    rw [prefixCodeLength_eq_natPrefixLen]
  promptCodeBits_kraft_le_one := by
    have heq : (fun z : List Bool => (2 : ℝ) ^ (-(prefixCodeLength z : ℝ))) =
        fun z => (1 / 2 : ℝ) ^ (prefixCodeLength z) := funext fun z => two_rpow_neg_eq_half_pow _
    rw [heq]
    exact prefixCodeLength_kraft_tsum_le_one
  simulates_bounded := by
    intro S R_t R_s e hw
    dsimp only
    have hcode_eq : (prefixCodeLength (natToBits e) : ℝ) = (natPrefixLen e : ℝ) := by
      rw [prefixCodeLength_eq_natPrefixLen, bitsToNat_natToBits]
    have hlen_le : prefixCodeLength (natToBits e) ≤ R_s := by
      have h1 : prefixCodeLength (natToBits e) = natPrefixLen e := by
        rw [prefixCodeLength_eq_natPrefixLen, bitsToNat_natToBits]
      rw [h1]
      exact hw.1
    refine ⟨by linarith, fun f hf => ?_⟩
    exact canonicalEncoder_run_on_haltsWithin S R_t R_s decodeLogits e hw
      (encodeSelfDelimitingTape R_s (natToBits e))
      (decodeSelfDelimitingTape_encode R_s (natToBits e) hlen_le) f hf

theorem repaired_theorem1_encoder_asymptotic_twoPart.{u} {X Y : Type u}
    [Encodable X] [DecidableEq X] [Fintype Y] [Nonempty Y]
    (S : Finset X) (decodeLogits : ℕ → Option (Y → ℚ)) (D : List (X × Y))
    (hD : ∀ p ∈ D, p.1 ∈ S) (hnonempty : ∃ e₀, HaltsOnSet S decodeLogits e₀) :
    ∃ R_t₀ R_s₀, ∀ R_t R_s, R_t₀ ≤ R_t → R_s₀ ≤ R_s →
      ∃ e_opt : ℕ,
        HaltsWithin S R_t R_s decodeLogits e_opt ∧
        let E := canonicalEncoder X Y R_t R_s decodeLogits
        let z := natToBits e_opt
        E.numLayers = R_t + 2 ∧
        ∃ g, E.run S (encodeSelfDelimitingTape R_s z) = some g ∧
          (((prefixCodeLength z : ℝ) + datasetNLL g D : ℝ) : EReal) =
            C_twoPart_T S decodeLogits D := by
  obtain ⟨e_opt, hhalts, hopt_eq⟩ := C_twoPart_T_attained S decodeLogits D hnonempty
  obtain ⟨R_t₀, R_s₀, hbounds⟩ := exists_bounds_of_haltsOnSet hhalts
  refine ⟨R_t₀, R_s₀, fun R_t R_s ht hs => ?_⟩
  have hw : HaltsWithin S R_t R_s decodeLogits e_opt := hbounds R_t R_s ht hs
  refine ⟨e_opt, hw, rfl, ?_⟩
  cases hf_opt : evalModelOnSet S decodeLogits e_opt with
  | none =>
    unfold evalModelOnSet at hf_opt
    simp only [hhalts, ↓reduceDIte] at hf_opt
    cases hf_opt
  | some f_opt =>
    have hwithin : evalModelWithin S R_t R_s decodeLogits e_opt = some f_opt :=
      (evalModelWithin_eq_some_iff S R_t R_s decodeLogits e_opt f_opt).mpr ⟨hw, hf_opt⟩
    have hsim := (loopedEncoderCompiler X Y decodeLogits).simulates_bounded S R_t R_s e_opt hw
    obtain ⟨g, hrun, hge⟩ := hsim.2 f_opt hwithin
    refine ⟨g, hrun, ?_⟩
    have hprob_eq : datasetProb g D = datasetProb f_opt D :=
      datasetProb_congr_on_set g f_opt S D hD hge
    have hnll_eq : datasetNLL g D = datasetNLL f_opt D := by
      unfold datasetNLL
      rw [hprob_eq]
    have hlen_eq : (prefixCodeLength (natToBits e_opt) : ℝ) = (natPrefixLen e_opt : ℝ) := by
      rw [prefixCodeLength_eq_natPrefixLen, bitsToNat_natToBits]
    rw [hnll_eq, hlen_eq, ← hopt_eq]
    unfold twoPartHypLength universalPrefixCode negLog2EReal
    dsimp only
    rw [hf_opt, neg_logb_sigma01PrefixPrior e_opt]
    simp only [sigma01PrefixPrior_pos e_opt, datasetProb_pos f_opt D, ↓reduceIte, ← EReal.coe_add]
    rfl

noncomputable def promptTapeProb {R_s : ℕ} (S_act : Finset (Fin R_s))
    (bits : Fin R_s → Bool) (tape : PromptTape R_s) : ℝ :=
  ∏ i : Fin R_s, (freeBitPromptCol S_act bits i).prob (tape i)

theorem promptTapeProb_sum_one {R_s : ℕ} (S_act : Finset (Fin R_s))
    (bits : Fin R_s → Bool) :
    ∑ tape : PromptTape R_s, promptTapeProb S_act bits tape = 1 := by
  unfold promptTapeProb
  rw [← Fintype.prod_sum]
  refine Finset.prod_eq_one fun i _ => (freeBitPromptCol S_act bits i).sum_one

theorem promptTapeProb_pos_agrees {R_s : ℕ} (S_act : Finset (Fin R_s))
    (bits : Fin R_s → Bool) (tape : PromptTape R_s)
    (hpos : 0 < promptTapeProb S_act bits tape) :
    ∀ i ∈ S_act, tape i = boolToTernary (bits i) := by
  intro i hi
  by_contra hne
  have hzero : (freeBitPromptCol S_act bits i).prob (tape i) = 0 := by
    unfold freeBitPromptCol
    simp only [hi, ↓reduceIte, dirac_prob, hne]
  have hprod0 : promptTapeProb S_act bits tape = 0 := by
    unfold promptTapeProb
    exact Finset.prod_eq_zero (Finset.mem_univ i) hzero
  linarith

theorem discrete_theorem2_variational_free_bit_mdl {X Y : Type*}
    [Encodable X] [DecidableEq X] [Fintype Y] [Nonempty Y]
    (S : Finset X) (R_t R_s : ℕ) (decodeLogits : ℕ → Option (Y → ℚ))
    (e : ℕ) (hw : HaltsWithin S R_t R_s decodeLogits e)
    (f : RationalLogitModel X Y) (hf : evalModelWithin S R_t R_s decodeLogits e = some f)
    (D : List (X × Y)) (hD : ∀ p ∈ D, p.1 ∈ S) :
    let E := canonicalEncoder X Y R_t R_s decodeLogits
    let z := natToBits e
    let enc := prefixEncode z
    let S_act : Finset (Fin R_s) := Finset.univ.filter (fun i : Fin R_s => i.val < enc.length)
    let bits : Fin R_s → Bool := fun i => if h : i.val < enc.length then enc[i.val]'h else false
    (∑ i : Fin R_s, klDivD (freeBitPromptCol S_act bits i) rademacherTernary / Real.log 2) +
      (∑ tape : PromptTape R_s, promptTapeProb S_act bits tape *
        match E.run S tape with
        | some g => datasetNLL g D
        | none => 0) =
    (prefixCodeLength z : ℝ) + datasetNLL f D := by
  intro E z enc S_act bits
  have hlen_enc : enc.length = prefixCodeLength z := prefixEncode_length z
  have hlen_le : enc.length ≤ R_s := by
    rw [hlen_enc, prefixCodeLength_eq_natPrefixLen, bitsToNat_natToBits]
    exact hw.1
  have hkl : (∑ i : Fin R_s, klDivD (freeBitPromptCol S_act bits i) rademacherTernary / Real.log 2) =
      (prefixCodeLength z : ℝ) := by
    rw [rademacher_free_bit_prompt_kl R_s S_act bits]
    have hcard : S_act.card = enc.length := by
      have hbij : S_act.card = (Finset.range enc.length).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro i₁ _ i₂ _ h
          exact Fin.ext h
        · intro n hn
          have hlt : n < enc.length := Finset.mem_range.mp hn
          exact ⟨⟨n, lt_of_lt_of_le hlt hlen_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      rw [hbij, Finset.card_range]
    rw [hcard, hlen_enc]
  have hexp : (∑ tape : PromptTape R_s, promptTapeProb S_act bits tape *
      match E.run S tape with
      | some g => datasetNLL g D
      | none => 0) = datasetNLL f D := by
    have hterm : ∀ tape ∈ (Finset.univ : Finset (PromptTape R_s)),
        promptTapeProb S_act bits tape *
          (match E.run S tape with
          | some g => datasetNLL g D
          | none => 0) =
        promptTapeProb S_act bits tape * datasetNLL f D := by
      intro tape _
      have hnn : 0 ≤ promptTapeProb S_act bits tape :=
        Finset.prod_nonneg fun i _ => (freeBitPromptCol S_act bits i).nonneg (tape i)
      rcases hnn.eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      · have hagree : ∀ (i : Fin R_s) (hi : i.val < enc.length),
            tape i = boolToTernary (enc[i.val]'hi) := by
          intro i hi
          have hiS : i ∈ S_act := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          have h1 := promptTapeProb_pos_agrees S_act bits tape hpos i hiS
          simpa only [bits, hi, ↓reduceDIte] using h1
        have hdecTape : decodeSelfDelimitingTape R_s tape = some z :=
          decodeSelfDelimitingTape_invariant_suffix R_s z (hlen_enc ▸ hlen_le) tape hagree
        obtain ⟨g, hrun, hge⟩ :=
          canonicalEncoder_run_on_haltsWithin S R_t R_s decodeLogits e hw tape hdecTape f hf
        rw [hrun]
        dsimp only
        have hprob_eq : datasetProb g D = datasetProb f D :=
          datasetProb_congr_on_set g f S D hD hge
        unfold datasetNLL
        rw [hprob_eq]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, promptTapeProb_sum_one, one_mul]
  rw [hkl, hexp]

noncomputable def row1FreeBitBits (z_len : ℕ) (c_T : ℝ) : ℝ :=
  (z_len : ℝ) + c_T

noncomputable def row2UniformHeaderBits (z_len R_s : ℕ) (c_T : ℝ) : ℝ :=
  (z_len : ℝ) + Real.logb 2 ((R_s + 1 : ℕ) : ℝ) + c_T

def row3MlpStorageDepth (R_t R_s : ℕ) : ℕ :=
  R_t + R_s + 2

noncomputable def row4UnsharedBits (R_t : ℕ) (W_layer : ℝ) : ℝ :=
  ((R_t + 2 : ℕ) : ℝ) * W_layer

theorem table2_ablation_hierarchy (z_len R_t R_s : ℕ) (c_T W_layer : ℝ)
    (hRs : 1 ≤ R_s) (hW : 0 < W_layer) :
    row1FreeBitBits z_len c_T < row2UniformHeaderBits z_len R_s c_T ∧
    row2UniformHeaderBits z_len R_s c_T - row1FreeBitBits z_len c_T =
      Real.logb 2 ((R_s + 1 : ℕ) : ℝ) ∧
    (∑ _k ∈ Finset.range (R_s + 1), (2 : ℝ) ^ (-Real.logb 2 ((R_s + 1 : ℕ) : ℝ))) = 1 ∧
    R_t + 2 < row3MlpStorageDepth R_t R_s ∧
    ∀ B : ℝ, ∃ R_t' : ℕ, B < row4UnsharedBits R_t' W_layer := by
  have hRs1_gt : (1 : ℝ) < ((R_s + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < R_s + 1)
  have hRs1_pos : (0 : ℝ) < ((R_s + 1 : ℕ) : ℝ) := by linarith
  have hlog_pos : 0 < Real.logb 2 ((R_s + 1 : ℕ) : ℝ) :=
    Real.logb_pos (by norm_num : (1 : ℝ) < 2) hRs1_gt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold row1FreeBitBits row2UniformHeaderBits
    linarith
  · unfold row1FreeBitBits row2UniformHeaderBits
    ring
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) hRs1_pos]
    exact mul_inv_cancel₀ hRs1_pos.ne'
  · unfold row3MlpStorageDepth
    omega
  · intro B
    obtain ⟨n, hn⟩ := exists_nat_gt (B / W_layer)
    refine ⟨n, ?_⟩
    unfold row4UnsharedBits
    have h1 : B < (n : ℝ) * W_layer := (div_lt_iff₀ hW).mp hn
    have h2 : (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ n + 2)
    have h3 : (n : ℝ) * W_layer ≤ ((n + 2 : ℕ) : ℝ) * W_layer :=
      mul_le_mul_of_nonneg_right h2 hW.le
    linarith

noncomputable def eliasGammaPromptBits (z_len : ℕ) (c_T : ℝ) : ℝ :=
  (z_len : ℝ) + (eliasGammaLen z_len : ℝ) + c_T

theorem elias_gamma_list_bool_kraft_le_one :
    (∑' w : List Bool, (1 / 2 : ℝ) ^ (w.length + eliasGammaLen w.length)) ≤ 1 := by
  have hfin : ∀ s : Finset (List Bool),
      (∑ w ∈ s, (1 / 2 : ℝ) ^ (w.length + eliasGammaLen w.length)) ≤ 1 := by
    intro s
    let N : ℕ := s.sup List.length + 1
    have hsub : s ⊆ (Finset.range N).biUnion (fun k =>
        (Finset.range (2 ^ k)).image (natToBitsOfLen k)) := by
      intro w hw
      refine Finset.mem_biUnion.mpr ⟨w.length, Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Finset.le_sup (f := List.length) hw)), ?_⟩
      refine Finset.mem_image.mpr ⟨bitsVal w, Finset.mem_range.mpr (bitsVal_lt_two_pow w),
        natToBitsOfLen_bitsVal w⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ)
        (fun k => (Finset.range (2 ^ k)).image (natToBitsOfLen k)) := by
      intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      rcases Finset.mem_image.mp hw₁ with ⟨n₁, _, rfl⟩
      rcases Finset.mem_image.mp hw₂ with ⟨n₂, _, heq⟩
      have hlen := congrArg List.length heq
      rw [natToBitsOfLen_length, natToBitsOfLen_length] at hlen
      exact hne hlen.symm
    have hstep : (∑ w ∈ s, (1 / 2 : ℝ) ^ (w.length + eliasGammaLen w.length)) ≤
        ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (eliasGammaLen k) := by
      calc (∑ w ∈ s, (1 / 2 : ℝ) ^ (w.length + eliasGammaLen w.length))
          ≤ ∑ w ∈ (Finset.range N).biUnion (fun k =>
              (Finset.range (2 ^ k)).image (natToBitsOfLen k)),
              (1 / 2 : ℝ) ^ (w.length + eliasGammaLen w.length) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = ∑ k ∈ Finset.range N,
              ∑ w ∈ (Finset.range (2 ^ k)).image (natToBitsOfLen k),
                (1 / 2 : ℝ) ^ (w.length + eliasGammaLen w.length) :=
            Finset.sum_biUnion hdisj
        _ ≤ ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (eliasGammaLen k) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hconst : ∀ w ∈ (Finset.range (2 ^ k)).image (natToBitsOfLen k),
                (1 / 2 : ℝ) ^ (w.length + eliasGammaLen w.length) =
                  (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (eliasGammaLen k) := by
              intro w hw
              rcases Finset.mem_image.mp hw with ⟨n, _, rfl⟩
              rw [natToBitsOfLen_length, pow_add]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
            have hcard_le : ((Finset.range (2 ^ k)).image (natToBitsOfLen k)).card ≤ 2 ^ k :=
              le_trans Finset.card_image_le (by simp)
            have hcard_r : (((Finset.range (2 ^ k)).image (natToBitsOfLen k)).card : ℝ) ≤
                (2 : ℝ) ^ k := by exact_mod_cast hcard_le
            have hmul := mul_le_mul_of_nonneg_right hcard_r
              (by positivity : 0 ≤ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (eliasGammaLen k))
            have hcancel : (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (eliasGammaLen k)) =
                (1 / 2 : ℝ) ^ (eliasGammaLen k) := by
              rw [← mul_assoc, ← mul_pow]
              norm_num
            linarith
    have hkraft_range : (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (eliasGammaLen k)) ≤ 1 := by
      have heq : (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (eliasGammaLen k)) =
          ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (natPrefixLen k) := rfl
      rw [heq]
      exact natPrefixLen_kraft_finset_le_one (Finset.range N)
    exact le_trans hstep hkraft_range
  have hsumm : Summable (fun w : List Bool => (1 / 2 : ℝ) ^ (w.length + eliasGammaLen w.length)) :=
    summable_of_sum_le (fun _ => by positivity) hfin
  exact hsumm.tsum_le_of_sum_le hfin

theorem elias_gamma_length_header_upgrade (z_len R_s : ℕ) (c_T : ℝ)
    (hRs : 2 * (z_len + 1) ^ 2 ≤ R_s) :
    eliasGammaPromptBits z_len c_T ≤
      (z_len : ℝ) + 2 * Real.logb 2 ((z_len + 1 : ℕ) : ℝ) + 1 + c_T ∧
    (∑' w : List Bool, (1 / 2 : ℝ) ^ (w.length + eliasGammaLen w.length)) ≤ 1 ∧
    eliasGammaPromptBits z_len c_T < row2UniformHeaderBits z_len R_s c_T := by
  have hlog_le : (Nat.log 2 (z_len + 1) : ℝ) ≤ Real.logb 2 ((z_len + 1 : ℕ) : ℝ) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 (z_len + 1)) ≤ ((z_len + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : z_len + 1 ≠ 0)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  have hbound : eliasGammaPromptBits z_len c_T ≤
      (z_len : ℝ) + 2 * Real.logb 2 ((z_len + 1 : ℕ) : ℝ) + 1 + c_T := by
    unfold eliasGammaPromptBits eliasGammaLen
    push_cast at hlog_le ⊢
    linarith
  have hbeat : eliasGammaPromptBits z_len c_T < row2UniformHeaderBits z_len R_s c_T := by
    have h1 : (2 : ℝ) * ((z_len + 1 : ℕ) : ℝ) ^ 2 < ((R_s + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * (z_len + 1) ^ 2 < R_s + 1)
    have hpos : (0 : ℝ) < 2 * ((z_len + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hlog_lt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hpos h1
    have hlhs : Real.logb 2 (2 * ((z_len + 1 : ℕ) : ℝ) ^ 2) =
        1 + 2 * Real.logb 2 ((z_len + 1 : ℕ) : ℝ) := by
      rw [Real.logb_mul (by norm_num) (by positivity),
        Real.logb_self_eq_one (by norm_num), Real.logb_pow]
      push_cast
      ring
    rw [hlhs] at hlog_lt
    unfold row2UniformHeaderBits
    linarith
  exact ⟨hbound, elias_gamma_list_bool_kraft_le_one, hbeat⟩

theorem encoder_prompt_roundtrip_certificate :
    (∀ (R_s : ℕ) (z : List Bool), prefixCodeLength z ≤ R_s →
      decodeSelfDelimitingTape R_s (encodeSelfDelimitingTape R_s z) = some z) ∧
    Function.Injective tm2SymbolToTernaryPair :=
  ⟨decodeSelfDelimitingTape_encode, tm2SymbolToTernaryPair_injective⟩

assert_no_sorry avgHardmax_two_unique_left
assert_no_sorry avgHardmax_two_unique_right
assert_no_sorry avgHardmax_two_tie_mean
assert_no_sorry decodeSelfDelimitingTape_invariant_suffix
assert_no_sorry decodeSelfDelimitingTape_encode
assert_no_sorry tm2SymbolToTernaryPair_injective
assert_no_sorry loopedEncoder_simulates_evaln_on_tape
assert_no_sorry canonicalEncoder_run_on_haltsWithin
assert_no_sorry repaired_theorem1_encoder_asymptotic_twoPart
assert_no_sorry promptTapeProb_sum_one
assert_no_sorry discrete_theorem2_variational_free_bit_mdl
assert_no_sorry table2_ablation_hierarchy
assert_no_sorry elias_gamma_list_bool_kraft_le_one
assert_no_sorry elias_gamma_length_header_upgrade
assert_no_sorry encoder_prompt_roundtrip_certificate

assert_zero_axioms tm2SymbolToTernaryPair_injective

assert_pure_kernel avgHardmax_two_unique_left
assert_pure_kernel avgHardmax_two_unique_right
assert_pure_kernel avgHardmax_two_tie_mean
assert_pure_kernel decodeSelfDelimitingTape_invariant_suffix
assert_pure_kernel decodeSelfDelimitingTape_encode
assert_pure_kernel loopedEncoder_simulates_evaln_on_tape
assert_pure_kernel canonicalEncoder_run_on_haltsWithin
assert_pure_kernel repaired_theorem1_encoder_asymptotic_twoPart
assert_pure_kernel promptTapeProb_sum_one
assert_pure_kernel discrete_theorem2_variational_free_bit_mdl
assert_pure_kernel table2_ablation_hierarchy
assert_pure_kernel elias_gamma_list_bool_kraft_le_one
assert_pure_kernel elias_gamma_length_header_upgrade
assert_pure_kernel encoder_prompt_roundtrip_certificate

end PhysProof.NeuralControl.AsymptoticEncoderMDL
