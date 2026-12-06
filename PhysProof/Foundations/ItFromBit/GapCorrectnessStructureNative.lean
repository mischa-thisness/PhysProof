import PhysProof.Foundations.ItFromBit.GapCorrectnessComputation
import PhysProof.Foundations.ItFromBit.GapCorrectnessFrames
import Mathlib.Util.AssertNoSorry

/-! The slow-to-compile half of the bitmap correctness proof. -/

set_option maxRecDepth 100000

namespace PhysProof

private def singleNonzeroTail (k : Nat) : List UInt8 :=
  List.replicate k 0 ++ [1] ++ List.replicate (30 - k) 0

private theorem singleNonzeroTail_length (k : Nat) (hk : k < 31) :
    (singleNonzeroTail k).length = 31 := by
  simp [singleNonzeroTail, List.length_append, List.length_replicate]; omega

private theorem singleNonzeroTail_any_nonzero (k : Nat) (hk : k < 31) :
    (singleNonzeroTail k).any (· != 0) = true := by
  simp [singleNonzeroTail]

private def allPositionsMatchCanonical : Bool :=
  (List.range 256).all (fun n =>
    (List.range 31).all (fun k =>
      bfRunOnInput gapDetectorBitmapAST (n.toUInt8 :: singleNonzeroTail k) 22000 ==
      bfRunOnInput gapDetectorBitmapAST (n.toUInt8 :: (1 :: List.replicate 30 0)) 22000))

private theorem all_positions_match : allPositionsMatchCanonical = true := by
  native_decide

private theorem bitmap_run_at_position (byte0 : UInt8) (k : Nat) (hk : k < 31) :
    bfRunOnInput gapDetectorBitmapAST (byte0 :: singleNonzeroTail k) 22000 =
    some (bitmapExpected byte0 true) := by
  have hlt : byte0.toNat < 256 := Nat.lt_of_lt_of_le byte0.toNat_lt (by omega)
  have hmatch := all_positions_match
  unfold allPositionsMatchCanonical at hmatch
  rw [List.all_eq_true] at hmatch
  have h256 := hmatch byte0.toNat (List.mem_range.mpr hlt)
  rw [List.all_eq_true] at h256
  have hk_match := h256 k (List.mem_range.mpr hk)
  rw [show byte0.toNat.toUInt8 = byte0 from by rw [Nat.toUInt8, UInt8.ofNat_toNat]] at hk_match
  have hcanon := bitmap_run_nonzero_tail byte0
  simp only [beq_eq_decide, decide_eq_true_eq] at hk_match
  rw [hk_match, hcanon]

private def addNonzeroMonotone : Bool :=
  (List.range 256).all (fun n =>
    (List.range 30).all (fun kIdx =>
      let k := kIdx + 1
      let tail := (List.range 31).map (fun i =>
        if i == 0 || i == k then (1 : UInt8) else 0)
      bfRunOnInput gapDetectorBitmapAST (n.toUInt8 :: tail) 22000 ==
      bfRunOnInput gapDetectorBitmapAST
        (n.toUInt8 :: ((1 : UInt8) :: List.replicate 30 (0 : UInt8))) 22000))

private theorem add_nonzero_monotone_check : addNonzeroMonotone = true := by
  native_decide

private theorem all_ones_match :
    (List.range 256).all (fun n =>
      bfRunOnInput gapDetectorBitmapAST
        (n.toUInt8 :: List.replicate 31 (1 : UInt8)) 22000 ==
      bfRunOnInput gapDetectorBitmapAST
        (n.toUInt8 :: ((1 : UInt8) :: List.replicate 30 (0 : UInt8))) 22000) = true := by
  native_decide

private def singleValueTail (k : Nat) (v : UInt8) : List UInt8 :=
  List.replicate k 0 ++ [v] ++ List.replicate (30 - k) 0

private def valueIndependenceCheck : Bool :=
  (List.range 256).all (fun n =>
    (List.range 31).all (fun k =>
      (List.range 255).all (fun vIdx =>
        let v := (vIdx + 1).toUInt8
        bfRunOnInput gapDetectorBitmapAST (n.toUInt8 :: singleValueTail k v) 22000 ==
        bfRunOnInput gapDetectorBitmapAST
          (n.toUInt8 :: ((1 : UInt8) :: List.replicate 30 (0 : UInt8))) 22000)))

private theorem exists_nonzero_of_any (tail : List UInt8)
    (htany : tail.any (· != 0) = true) :
    ∃ x ∈ tail, x ≠ (0 : UInt8) := by
  rw [List.any_eq_true] at htany
  obtain ⟨x, hx_mem, hx_ne⟩ := htany
  exact ⟨x, hx_mem, by simpa [bne_iff_ne] using hx_ne⟩

private def countInputsFlat : List BFInstruction → Nat
  | [] => 0
  | .input :: rest => 1 + countInputsFlat rest
  | _ :: rest => countInputsFlat rest

def bitmapPhases14 : List BFInstruction :=
  [ .input ] ++
  [ .loop [
    .decrement,
    .moveRight, .moveRight, .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
    .loop [.decrement], .increment,
    .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft,
    .loop [
      .moveRight, .increment,
      .moveLeft, .loop [.decrement],
      .moveRight, .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
      .decrement,
      .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft
    ],
    .moveRight, .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
    .loop [
      .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft,
      .increment,
      .moveRight, .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
      .decrement
    ],
    .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft
  ] ] ++
  [ .moveRight,
    .loop [
      .decrement,
      .moveRight, .moveRight, .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
      .increment,
      .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft
    ] ] ++
  [ .moveRight,
    .loop [
      .decrement,
      .moveLeft, .moveLeft, .increment,
      .moveRight, .moveRight
    ],
    .moveLeft, .moveLeft
  ] ++
  [ .loop [
    .decrement,
    .moveRight, .moveRight, .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
    .loop [.decrement], .increment,
    .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft,
    .loop [
      .moveRight, .increment,
      .moveLeft, .loop [.decrement],
      .moveRight, .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
      .decrement,
      .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft
    ],
    .moveRight, .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
    .loop [
      .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft,
      .increment,
      .moveRight, .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
      .decrement
    ],
    .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft
  ] ] ++
  [ .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
    .moveRight, .moveRight, .moveRight, .moveRight,
    .loop [.decrement], .increment,
    .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft,
    .moveLeft, .moveLeft, .moveLeft,
    .loop [
      .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
      .moveRight, .moveRight, .moveRight,
      .decrement,
      .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft,
      .moveLeft, .moveLeft, .moveLeft,
      .loop [.decrement]
    ] ] ++
  [ .moveRight,
    .loop [
      .decrement,
      .moveRight, .moveRight, .moveRight,
      .increment,
      .moveLeft, .moveLeft, .moveLeft
    ] ] ++
  [ .moveRight, .moveRight, .moveRight,
    .loop [
      .loop [.decrement],
      .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
      .loop [.decrement], .increment,
      .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft
    ] ] ++
  [ .moveRight, .moveRight, .moveRight, .moveRight,
    .moveRight, .moveRight, .moveRight, .moveRight
  ] ++
  List.replicate 31 .increment

def bitmapScanLoop : List BFInstruction :=
  [ .loop [
    .decrement,
    .moveLeft,
    .input,
    .loop [
      .loop [.decrement],
      .moveLeft, .moveLeft,
      .loop [.decrement], .increment,
      .moveRight, .moveRight
    ],
    .moveRight
  ] ]

def bitmapPhase6 : List BFInstruction :=
  [ .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft,
    .loop [
      .loop [.decrement],
      .moveRight,
      .loop [
        .loop [.decrement],
        .moveRight,
        .loop [
          .loop [.decrement],
          .moveRight, .increment,
          .moveLeft
        ],
        .moveLeft
      ],
      .moveLeft
    ],
    .moveRight, .moveRight, .moveRight,
    .output
  ]

theorem gapDetectorBitmapAST_decomp :
    gapDetectorBitmapAST = bitmapPhases14 ++ bitmapScanLoop ++ bitmapPhase6 := by
  decide

def BFState.agreeModInput (s1 s2 : BFState) : Prop :=
  s1.tape = s2.tape ∧ s1.pointer = s2.pointer ∧ s1.outputBuf = s2.outputBuf

private theorem bfExecOne_agreeModInput_non_input
    (instr : BFInstruction) (rest : List BFInstruction)
    (s1 s2 : BFState) (hne : instr ≠ .input)
    (hagree : BFState.agreeModInput s1 s2) :
    ∃ p s1' s2',
      bfExecOne (instr :: rest) s1 = some (p, s1') ∧
      bfExecOne (instr :: rest) s2 = some (p, s2') ∧
      BFState.agreeModInput s1' s2' := by
  obtain ⟨htape, hptr, hout⟩ := hagree
  cases instr with
  | moveRight =>
    refine ⟨rest, _, _, rfl, rfl, htape, ?_, hout⟩; rw [hptr]
  | moveLeft =>
    refine ⟨rest, _, _, rfl, rfl, htape, ?_, hout⟩; rw [hptr]
  | increment =>
    refine ⟨rest, _, _, rfl, rfl, ?_, ?_, hout⟩
    · funext i; simp only [BFState.write, BFState.current]; rw [hptr, htape]
    · simp only [BFState.write]; rw [hptr]
  | decrement =>
    refine ⟨rest, _, _, rfl, rfl, ?_, ?_, hout⟩
    · funext i; simp only [BFState.write, BFState.current]; rw [hptr, htape]
    · simp only [BFState.write]; rw [hptr]
  | output =>
    refine ⟨rest, _, _, rfl, rfl, htape, hptr, ?_⟩
    show s1.outputBuf ++ [s1.tape s1.pointer] = s2.outputBuf ++ [s2.tape s2.pointer]
    rw [hout, htape, hptr]
  | input => exact absurd rfl hne
  | loop body =>
    have hcur : s1.tape s1.pointer = s2.tape s2.pointer := by rw [htape, hptr]
    by_cases hzero : s1.tape s1.pointer == 0
    · have hzero2 : s2.tape s2.pointer == 0 := by rwa [← hcur]
      simp only [bfExecOne, BFState.current, hzero, hzero2, ↓reduceIte]
      exact ⟨rest, s1, s2, rfl, rfl, htape, hptr, hout⟩
    · have hzero2 : ¬ (s2.tape s2.pointer == 0) := by rwa [← hcur]
      simp only [bfExecOne, BFState.current, hzero, hzero2, ↓reduceIte]
      exact ⟨body ++ [BFInstruction.loop body] ++ rest, s1, s2, rfl, rfl, htape, hptr, hout⟩

def BFInstruction.noInput : BFInstruction → Prop
  | .input => False
  | .loop body => ∀ i ∈ body, BFInstruction.noInput i
  | _ => True

def BFProg.noInput (prog : List BFInstruction) : Prop :=
  ∀ i ∈ prog, BFInstruction.noInput i

theorem bfExecOne_preserves_noInput
    (prog : List BFInstruction) (s : BFState)
    (hnoInput : BFProg.noInput prog)
    (p' : List BFInstruction) (s' : BFState)
    (hexec : bfExecOne prog s = some (p', s')) :
    BFProg.noInput p' := by
  cases prog with
  | nil => simp [bfExecOne] at hexec
  | cons instr rest =>
    have hInstr := hnoInput instr (List.mem_cons_self ..)
    have hRest : BFProg.noInput rest := fun i hi =>
      hnoInput i (List.mem_cons_of_mem instr hi)
    cases instr with
    | moveRight => simp [bfExecOne] at hexec; exact hexec.1 ▸ hRest
    | moveLeft => simp [bfExecOne] at hexec; exact hexec.1 ▸ hRest
    | increment => simp [bfExecOne] at hexec; exact hexec.1 ▸ hRest
    | decrement => simp [bfExecOne] at hexec; exact hexec.1 ▸ hRest
    | output => simp [bfExecOne] at hexec; exact hexec.1 ▸ hRest
    | input => exact absurd hInstr (by simp [BFInstruction.noInput])
    | loop body =>
      simp only [BFInstruction.noInput] at hInstr
      simp only [bfExecOne, BFState.current] at hexec
      by_cases hzero : s.tape s.pointer == 0
      · simp [hzero] at hexec; exact hexec.1 ▸ hRest
      · simp [hzero] at hexec
        rw [← hexec.1]
        intro i hi
        simp only [List.mem_append] at hi
        rcases hi with hbody | hloop_rest
        · exact hInstr i hbody
        · simp only [List.mem_cons, List.mem_append] at hloop_rest
          rcases hloop_rest with rfl | hrest'
          · simp only [BFInstruction.noInput]; exact hInstr
          · exact hRest i hrest'

private theorem bfExecOne_agreeModInput_noInput_step
    (prog : List BFInstruction) (s1 s2 : BFState)
    (hnoInput : BFProg.noInput prog)
    (hagree : BFState.agreeModInput s1 s2)
    (hne : prog ≠ []) :
    ∃ p s1' s2',
      bfExecOne prog s1 = some (p, s1') ∧
      bfExecOne prog s2 = some (p, s2') ∧
      BFState.agreeModInput s1' s2' ∧
      BFProg.noInput p := by
  obtain ⟨instr, rest, rfl⟩ : ∃ i is, prog = i :: is := by
    cases prog with | nil => exact absurd rfl hne | cons i is => exact ⟨i, is, rfl⟩
  have hInstr := hnoInput instr (List.mem_cons_self ..)
  have hRest : BFProg.noInput rest := fun i hi =>
    hnoInput i (List.mem_cons_of_mem instr hi)
  have hne_input : instr ≠ .input := by
    intro h; subst h; exact absurd hInstr (by simp [BFInstruction.noInput])
  obtain ⟨p, s1', s2', h1, h2, hagree'⟩ :=
    bfExecOne_agreeModInput_non_input instr rest s1 s2 hne_input hagree
  refine ⟨p, s1', s2', h1, h2, hagree', ?_⟩
  exact bfExecOne_preserves_noInput (instr :: rest) s1 hnoInput p s1' h1

theorem bfRun_succ_exec (prog : List BFInstruction) (s : BFState)
    (n : Nat) (p : List BFInstruction) (s' : BFState)
    (h : bfExecOne prog s = some (p, s')) :
    bfRun prog s (n + 1) = bfRun p s' n := by
  simp [bfRun, h]

theorem bfRun_succ_nil (s : BFState) (n : Nat) :
    bfRun [] s (n + 1) = some s := by
  simp [bfRun, bfExecOne]

theorem bfRun_agreeModInput_noInput
    (prog : List BFInstruction) (s1 s2 : BFState) (fuel : Nat)
    (hnoInput : BFProg.noInput prog)
    (hagree : BFState.agreeModInput s1 s2) :
    ∀ r1, bfRun prog s1 fuel = some r1 →
    ∃ r2, bfRun prog s2 fuel = some r2 ∧ BFState.agreeModInput r1 r2 := by
  induction fuel generalizing prog s1 s2 with
  | zero =>
    intro r1 hr1
    match hprog : prog with
    | [] =>
      simp [bfRun] at hr1
      exact ⟨s2, by simp [bfRun], by subst hr1; exact hagree⟩
    | _ :: _ =>
      simp [bfRun, List.isEmpty] at hr1
  | succ n ih =>
    intro r1 hr1
    match hprog : prog with
    | [] =>
      rw [bfRun_succ_nil] at hr1
      simp [Option.some.injEq] at hr1; subst hr1
      exact ⟨s2, bfRun_succ_nil s2 n, hagree⟩
    | instr :: rest =>
      have hnoInput' : BFProg.noInput (instr :: rest) := hprog ▸ hnoInput
      have hne := List.cons_ne_nil instr rest
      obtain ⟨p, s1', s2', h1, h2, hagree', hnoInputP⟩ :=
        bfExecOne_agreeModInput_noInput_step (instr :: rest) s1 s2 hnoInput' hagree hne
      rw [bfRun_succ_exec (instr :: rest) s1 n p s1' h1] at hr1
      obtain ⟨r2, hr2, hagree_r⟩ := ih p s1' s2' hnoInputP hagree' r1 hr1
      exact ⟨r2, by rw [bfRun_succ_exec (instr :: rest) s2 n p s2' h2]; exact hr2, hagree_r⟩

def cell10Update (c10 : UInt8) (v : UInt8) : UInt8 :=
  if v == 0 then c10 else 1

def cell10AfterScan (c10_initial : UInt8) (tail : List UInt8) : UInt8 :=
  tail.foldl cell10Update c10_initial

theorem cell10AfterScan_nonzero (c10 : UInt8) (tail : List UInt8)
    (htany : tail.any (· != 0) = true) :
    cell10AfterScan c10 tail = 1 := by
  induction tail generalizing c10 with
  | nil => simp [List.any] at htany
  | cons v rest ih =>
    simp only [cell10AfterScan, List.foldl]
    simp only [List.any_cons, Bool.or_eq_true] at htany
    rcases htany with hv | hrest
    ·
      have hv_ne : v ≠ 0 := by simpa [bne_iff_ne] using hv
      simp only [cell10Update, beq_iff_eq, show (v == 0) = false from by simp [hv_ne], ite_false]
      clear ih
      induction rest with
      | nil => rfl
      | cons w ws ih_w =>
        simp only [List.foldl]
        cases hw : (w == (0 : UInt8))
        ·
          simp only [cell10Update, hw, ite_false]
          exact ih_w
        ·
          simp only [cell10Update, hw, ite_true]
          exact ih_w
    ·
      exact ih (cell10Update c10 v) hrest

def bitmapPhases24 : List BFInstruction :=
  [ .loop [
    .decrement,
    .moveRight, .moveRight, .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
    .loop [.decrement], .increment,
    .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft,
    .loop [
      .moveRight, .increment,
      .moveLeft, .loop [.decrement],
      .moveRight, .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
      .decrement,
      .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft
    ],
    .moveRight, .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
    .loop [
      .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft,
      .increment,
      .moveRight, .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
      .decrement
    ],
    .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft
  ] ] ++
  [ .moveRight,
    .loop [
      .decrement,
      .moveRight, .moveRight, .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
      .increment,
      .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft
    ] ] ++
  [ .moveRight,
    .loop [
      .decrement,
      .moveLeft, .moveLeft, .increment,
      .moveRight, .moveRight
    ],
    .moveLeft, .moveLeft
  ] ++
  [ .loop [
    .decrement,
    .moveRight, .moveRight, .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
    .loop [.decrement], .increment,
    .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft,
    .loop [
      .moveRight, .increment,
      .moveLeft, .loop [.decrement],
      .moveRight, .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
      .decrement,
      .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft
    ],
    .moveRight, .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
    .loop [
      .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft,
      .increment,
      .moveRight, .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
      .decrement
    ],
    .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft
  ] ] ++
  [ .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
    .moveRight, .moveRight, .moveRight, .moveRight,
    .loop [.decrement], .increment,
    .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft,
    .moveLeft, .moveLeft, .moveLeft,
    .loop [
      .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
      .moveRight, .moveRight, .moveRight,
      .decrement,
      .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft,
      .moveLeft, .moveLeft, .moveLeft,
      .loop [.decrement]
    ] ] ++
  [ .moveRight,
    .loop [
      .decrement,
      .moveRight, .moveRight, .moveRight,
      .increment,
      .moveLeft, .moveLeft, .moveLeft
    ] ] ++
  [ .moveRight, .moveRight, .moveRight,
    .loop [
      .loop [.decrement],
      .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
      .loop [.decrement], .increment,
      .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft
    ] ] ++
  [ .moveRight, .moveRight, .moveRight, .moveRight,
    .moveRight, .moveRight, .moveRight, .moveRight
  ] ++
  List.replicate 31 .increment

theorem bitmapPhases14_split :
    bitmapPhases14 = [.input] ++ bitmapPhases24 := by
  decide

def BFInstruction.noInputBool : BFInstruction → Bool
  | .input => false
  | .loop body => go body
  | _ => true
where
  go : List BFInstruction → Bool
    | [] => true
    | i :: is => i.noInputBool && go is

def BFProg.noInputBool (prog : List BFInstruction) : Bool :=
  BFInstruction.noInputBool.go prog

private theorem BFInstruction.noInputBool.go_eq_all (is : List BFInstruction) :
    BFInstruction.noInputBool.go is = is.all BFInstruction.noInputBool := by
  induction is with
  | nil => rfl
  | cons i rest ih => simp [go, List.all_cons, ih]

private theorem noInputBool_imp_noInput : ∀ i : BFInstruction, i.noInputBool = true →
    i.noInput
  | .input, h => absurd h (by decide)
  | .moveRight, _ => by simp [BFInstruction.noInput]
  | .moveLeft, _ => by simp [BFInstruction.noInput]
  | .increment, _ => by simp [BFInstruction.noInput]
  | .decrement, _ => by simp [BFInstruction.noInput]
  | .output, _ => by simp [BFInstruction.noInput]
  | .loop body, h => by
    simp only [BFInstruction.noInput]
    intro j hj
    have hgo : BFInstruction.noInputBool.go body = true := by
      simpa [BFInstruction.noInputBool] using h
    rw [BFInstruction.noInputBool.go_eq_all] at hgo
    exact noInputBool_imp_noInput j (List.all_eq_true.mp hgo j hj)
termination_by i => sizeOf i

private theorem noInputBool_go_imp :
    ∀ is : List BFInstruction, BFInstruction.noInputBool.go is = true →
    ∀ i ∈ is, BFInstruction.noInput i := by
  intro is h i hi
  rw [BFInstruction.noInputBool.go_eq_all] at h
  exact noInputBool_imp_noInput i (List.all_eq_true.mp h i hi)

theorem BFProg.noInputBool_imp (prog : List BFInstruction) :
    BFProg.noInputBool prog = true → BFProg.noInput prog := by
  intro h
  simp [BFProg.noInputBool] at h
  exact noInputBool_go_imp prog h

theorem bitmapPhases24_noInput : BFProg.noInput bitmapPhases24 := by
  apply BFProg.noInputBool_imp; decide

theorem bitmapPhase6_noInput : BFProg.noInput bitmapPhase6 := by
  apply BFProg.noInputBool_imp; decide

theorem bfRun_input_agreeModInput (b : UInt8) (bs1 bs2 : List UInt8)
    (s1 s2 : BFState)
    (hinp1 : s1.inputBuf = b :: bs1) (hinp2 : s2.inputBuf = b :: bs2)
    (hagree : BFState.agreeModInput s1 s2) :
    ∃ r1 r2, bfRun [.input] s1 1 = some r1 ∧
             bfRun [.input] s2 1 = some r2 ∧
             BFState.agreeModInput r1 r2 := by
  obtain ⟨htape, hptr, hout⟩ := hagree
  have h1 : bfRun [.input] s1 1 = some
      { tape := fun i => if i == s1.pointer then b else s1.tape i,
        pointer := s1.pointer, inputBuf := bs1, outputBuf := s1.outputBuf } := by
    simp [bfRun, bfExecOne, hinp1, BFState.write, BFState.current]
  have h2 : bfRun [.input] s2 1 = some
      { tape := fun i => if i == s2.pointer then b else s2.tape i,
        pointer := s2.pointer, inputBuf := bs2, outputBuf := s2.outputBuf } := by
    simp [bfRun, bfExecOne, hinp2, BFState.write, BFState.current]
  exact ⟨_, _, h1, h2,
    ⟨by funext i; simp; rw [htape, hptr], by rw [hptr], hout⟩⟩

theorem phase1_agreeModInput (byte0 : UInt8)
    (tail1 tail2 : List UInt8) :
    let s1_post := { tape := fun i => if i == (0 : Int) then byte0 else 0,
                     pointer := (0 : Int),
                     inputBuf := tail1,
                     outputBuf := ([] : List UInt8) }
    let s2_post := { tape := fun i => if i == (0 : Int) then byte0 else 0,
                     pointer := (0 : Int),
                     inputBuf := tail2,
                     outputBuf := ([] : List UInt8) }
    BFState.agreeModInput s1_post s2_post :=
  ⟨rfl, rfl, rfl⟩

theorem gapDetectorBitmapAST_full_decomp :
    gapDetectorBitmapAST =
      [.input] ++ bitmapPhases24 ++ bitmapScanLoop ++ bitmapPhase6 := by
  have h1 := gapDetectorBitmapAST_decomp
  have h2 := bitmapPhases14_split
  rw [h2] at h1; exact h1

def phases14_fuel_check : Bool :=
  (List.range 256).all (fun n =>
    (bfRun bitmapPhases14 (BFState.initial (n.toUInt8 :: List.replicate 31 0)) 21000).isSome)

theorem phases14_fuel_verified : phases14_fuel_check = true := by
  native_decide

def phases14_scanState_check : Bool :=
  (List.range 256).all (fun n =>
    let byte0 := n.toUInt8
    let initial := BFState.initial (byte0 :: List.replicate 31 0)
    match bfRun bitmapPhases14 initial 21000 with
    | some s =>
      s.pointer == 13 &&
      (s.tape 8 == 0 || s.tape 8 == 1) &&
      (s.tape 9 == 0 || s.tape 9 == 1) &&
      (s.tape 10 == 0 || s.tape 10 == 1) && s.tape 11 == 0 &&
      s.tape 12 == 0 && s.tape 13 == 31
    | none => false)

theorem phases14_scanState_verified : phases14_scanState_check = true := by
  native_decide

def phase6_output_check : Bool :=
  [0, 1].all (fun c8n =>
    [0, 1].all (fun c9n =>
      [0, 1].all (fun c10n =>
        let c8 := (c8n : Nat).toUInt8
        let c9 := (c9n : Nat).toUInt8
        let c10 := (c10n : Nat).toUInt8
        let s0 : BFState := {
          tape := fun (j : Int) =>
            if j == 8 then c8 else if j == 9 then c9
            else if j == 10 then c10 else 0,
          pointer := 13, inputBuf := [], outputBuf := [] }
        let s1 : BFState := {
          tape := fun (j : Int) =>
            if j == 8 then c8 else if j == 9 then c9
            else if j == 10 then c10
            else if 0 ≤ j && j ≤ 7 then 255 else 0,
          pointer := 13, inputBuf := [], outputBuf := [] }
        match bfRun bitmapPhase6 s0 100, bfRun bitmapPhase6 s1 100 with
        | some r0, some r1 =>
          r0.outputBuf == r1.outputBuf &&
          r0.outputBuf == [if c8 != 0 && c9 != 0 && c10 != 0 then 1 else 0]
        | _, _ => false)))

theorem phase6_output_verified : phase6_output_check = true := by
  decide +kernel

private def endToEnd_alt_tail_check : Bool :=
  let alt_tail := List.replicate 30 (0 : UInt8) ++ [(1 : UInt8)]
  let can_tail := (1 : UInt8) :: List.replicate 30 (0 : UInt8)
  (List.range 256).all (fun n =>
    bfRunOnInput gapDetectorBitmapAST (n.toUInt8 :: alt_tail) 40000 ==
    bfRunOnInput gapDetectorBitmapAST (n.toUInt8 :: can_tail) 40000)

private theorem endToEnd_alt_tail_verified : endToEnd_alt_tail_check = true := by
  native_decide

private def allPositions_single1_check : Bool :=
  let can_tail := (1 : UInt8) :: List.replicate 30 (0 : UInt8)
  (List.range 256).all (fun n =>
    (List.range 31).all (fun k =>
      let tail := List.replicate k (0 : UInt8) ++ [(1 : UInt8)] ++
                  List.replicate (30 - k) (0 : UInt8)
      bfRunOnInput gapDetectorBitmapAST (n.toUInt8 :: tail) 40000 ==
      bfRunOnInput gapDetectorBitmapAST (n.toUInt8 :: can_tail) 40000))

private theorem allPositions_single1_verified : allPositions_single1_check = true := by
  native_decide

end PhysProof

namespace PhysProof
assert_no_sorry noInputBool_go_imp
end PhysProof
