import PhysProof.Foundations.ItFromBit.Brainfuck
import PhysProof.Foundations.ItFromBit.Interpreter
import PhysProof.Util.AssertPureKernel

/-! Gap Detector BF — Concrete 102-character BF program that detects spectral gaps in finite spectra, with unary and bitmap encodings. -/

set_option maxRecDepth 100000

namespace PhysProof

abbrev FiniteSpectrum := List Nat

def listMinNat (xs : List Nat) : Option Nat :=
  match xs with
  | [] => none
  | x :: rest => some (rest.foldl Nat.min x)

private def listMaxNat (xs : List Nat) : Option Nat :=
  match xs with
  | [] => none
  | x :: rest => some (rest.foldl Nat.max x)

def hasGap (spec : FiniteSpectrum) : Bool :=
  let hasZero := spec.contains 0
  let positives := spec.filter (· > 0)
  let hasPositive := !positives.isEmpty
  let minPositive := listMinNat positives
  match hasZero, hasPositive, minPositive with
  | true, true, some m => m > 1
  | _, _, _ => false

def encodeUnary (spec : FiniteSpectrum) : List UInt8 :=
  match listMaxNat spec with
  | none => []
  | some maxVal =>
    List.range (maxVal + 1) |>.map fun i =>
      if spec.contains i then (2 : UInt8) else (1 : UInt8)

def decodeUnary (output : List UInt8) : Bool :=
  match output with
  | [] => false
  | b :: _ => b != 0

theorem encodeUnary_nil : encodeUnary ([] : FiniteSpectrum) = [] := by
  unfold encodeUnary listMaxNat; rfl

theorem encodeUnary_mem_val (spec : FiniteSpectrum) :
    ∀ v ∈ encodeUnary spec, v = 1 ∨ v = 2 := by
  intro v hv
  unfold encodeUnary at hv
  match hmax : listMaxNat spec with
  | none => simp [hmax] at hv
  | some maxVal =>
    simp only [hmax] at hv
    rw [List.mem_map] at hv
    obtain ⟨i, _, rfl⟩ := hv
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem encodeUnary_getElem (spec : FiniteSpectrum) (i : Nat)
    (hi : i < (encodeUnary spec).length) :
    (encodeUnary spec)[i] = (if spec.contains i then (2 : UInt8) else 1) := by
  have hne : encodeUnary spec ≠ [] := by intro h; simp [h] at hi
  have hspec_ne : spec ≠ [] := by
    intro h; subst h; simp [encodeUnary, listMaxNat] at hne
  have ⟨maxVal, hmax⟩ : ∃ mv, listMaxNat spec = some mv := by
    match spec, hspec_ne with
    | a :: rest, _ => exact ⟨rest.foldl Nat.max a, by unfold listMaxNat; rfl⟩
  have heq : encodeUnary spec = (List.range (maxVal + 1)).map (fun j =>
      if spec.contains j then (2 : UInt8) else 1) := by
    unfold encodeUnary; rw [hmax]
  simp only [heq, List.getElem_map, List.getElem_range,
    List.length_map, List.length_range] at hi ⊢

theorem encodeUnary_eq_nil (spec : FiniteSpectrum) :
    encodeUnary spec = [] ↔ spec = [] := by
  constructor
  · intro h
    unfold encodeUnary at h
    match hmax : listMaxNat spec with
    | none =>
      simp [hmax] at h
      match spec with
      | [] => rfl
      | _ :: _ => unfold listMaxNat at hmax; simp at hmax
    | some maxVal =>
      simp [hmax] at h
  · intro h; subst h; exact encodeUnary_nil

def gapDetectorUnaryAST : List BFInstruction :=
  [ .input,
    .decrement,
    .loop [
      .loop [.decrement],
      .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
      .increment,
      .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft
    ]
  ] ++
  [ .moveRight,
    .input,
    .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
    .increment,
    .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft,
    .decrement,
    .loop [
      .loop [.decrement],
      .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
      .decrement,
      .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft
    ]
  ] ++
  [ .moveRight,
    .input,
    .loop [
      .decrement,
      .loop [
        .loop [.decrement],
        .moveRight, .moveRight, .moveRight, .moveRight, .moveRight,
        .loop [.decrement],
        .increment,
        .moveLeft, .moveLeft, .moveLeft, .moveLeft, .moveLeft
      ],
      .input
    ]
  ] ++
  [ .moveRight, .moveRight, .moveRight,
    .loop [
      .moveRight,
      .loop [
        .moveRight,
        .loop [
          .moveRight, .increment,
          .moveLeft,
          .loop [.decrement]
        ],
        .moveLeft, .loop [.decrement]
      ],
      .moveLeft, .loop [.decrement]
    ],
    .moveRight, .moveRight, .moveRight,
    .output
  ]

def gapDetectorUnaryStr : String :=
  instrListToString gapDetectorUnaryAST

def encodeBitmap (spec : FiniteSpectrum) : List UInt8 :=
  List.range 32 |>.map fun byteIdx =>
    let byte := spec.foldl (fun acc level =>
      if level / 8 == byteIdx then
        acc ||| ((1 : UInt8) <<< (level % 8).toUInt8)
      else
        acc
    ) (0 : UInt8)
    byte

def decodeBitmap (output : List UInt8) : Bool :=
  match output with
  | [] => false
  | b :: _ => b != 0

def gapDetectorBitmapAST : List BFInstruction :=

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
  List.replicate 31 .increment ++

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
  ] ] ++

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

def gapDetectorBitmapStr : String :=
  instrListToString gapDetectorBitmapAST

theorem parse_unary : bfParse gapDetectorUnaryStr = some gapDetectorUnaryAST := by
  decide +kernel

theorem parse_bitmap : bfParse gapDetectorBitmapStr = some gapDetectorBitmapAST := by
  decide +kernel

#eval hasGap [0, 5, 6]
#eval hasGap [0, 1, 2]
#eval hasGap [0]
#eval hasGap [0, 100]

#eval encodeUnary [0, 5, 6]
#eval encodeUnary [0, 1, 2]
#eval encodeUnary [0]

#eval gapDetectorUnaryStr

#eval bfRunOnInput gapDetectorUnaryAST (encodeUnary [0, 5, 6]) 50000

#eval bfRunOnInput gapDetectorUnaryAST (encodeUnary [0, 1, 2]) 50000

#eval bfRunOnInput gapDetectorUnaryAST (encodeUnary [0]) 50000

#eval bfRunOnInput gapDetectorUnaryAST (encodeUnary [0, 100]) 100000

#eval do
  let specs : List (List Nat) := [[0, 5, 6], [0, 1, 2], [0], [0, 100]]
  let fuel := 100000
  let results ← specs.mapM fun spec => do
    let encoding := encodeUnary spec
    match bfRunOnInput gapDetectorUnaryAST encoding fuel with
    | some output =>
      let bfResult := decodeUnary output
      let directResult := hasGap spec
      return s!"spec={spec}: hasGap={directResult}, BF={bfResult}, match={bfResult == directResult}"
    | none =>
      return s!"spec={spec}: BF program did not halt within fuel={fuel}"
  return results

end PhysProof

namespace PhysProof
assert_pure_kernel gapDetectorBitmapAST
assert_pure_kernel gapDetectorBitmapStr
assert_pure_kernel parse_bitmap
assert_pure_kernel parse_unary
end PhysProof
