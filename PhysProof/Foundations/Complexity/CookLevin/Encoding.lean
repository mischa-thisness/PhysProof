import PhysProof.Foundations.Complexity.CookLevin.Model
import PhysProof.Foundations.Complexity.FiniteMachineTrace
import PhysProof.Util.AssertPureKernel

/-! Explicit certificate encodings — A decoder proves that the source's unary pair framing is injective. -/

namespace PhysProof.CookLevin

def readHeader : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: rest => some (0,rest)
  | true :: rest => (readHeader rest).map (fun p => (p.1 + 1,p.2))

theorem readHeader_natBits (n : ℕ) (rest : List Bool) :
    readHeader (natBits n ++ rest) = some (n,rest) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa [natBits, List.replicate_succ, readHeader, List.append_assoc] using
      (congrArg (Option.map (fun p : ℕ × List Bool => (p.1 + 1,p.2))) ih)

def unpairBits (bits : List Bool) : Option (List Bool × List Bool) := do
  let (n,rest) ← readHeader bits
  if n ≤ rest.length then some (rest.take n,rest.drop n) else none

theorem unpairBits_pairBits (p : List Bool × List Bool) :
    unpairBits (pairBits p) = some p := by
  rcases p with ⟨x,w⟩
  simp [unpairBits, pairBits, List.append_assoc, readHeader_natBits]

theorem pairBits_injective : Function.Injective pairBits := by
  intro p q h
  exact Option.some.inj (by simpa only [unpairBits_pairBits] using congrArg unpairBits h)

def exactLength (p : Polynomial ℕ) (n : ℕ) : ℕ := n + p.eval n

theorem exactLength_strictMono (p : Polynomial ℕ) : StrictMono (exactLength p) := by
  intro n m h
  have hp : p.eval n ≤ p.eval m := Complexity.Binary.polynomial_eval_mono p h.le
  exact Nat.add_lt_add_of_lt_of_le h hp

theorem exactConcatenation_injective (p : Polynomial ℕ)
    {x y u v : List Bool} (hu : u.length = p.eval x.length)
    (hv : v.length = p.eval y.length) (he : x ++ u = y ++ v) : x = y ∧ u = v := by
  have hl : x.length = y.length := (exactLength_strictMono p).injective (by
    have := congrArg List.length he
    simpa only [List.length_append, hu, hv, exactLength] using this)
  exact List.append_inj he hl

theorem pairBits_length_bound (p : Polynomial ℕ) (x w : List Bool)
    (hw : w.length ≤ p.eval x.length) :
    (pairBits (x,w)).length ≤ (p + 2 * Polynomial.X + 1).eval x.length := by
  simp only [pairBits, natBits, List.length_append, List.length_replicate,
    List.length_singleton, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
  omega

example : unpairBits (pairBits ([true,false],[false,true])) =
    some ([true,false],[false,true]) := unpairBits_pairBits _
example : unpairBits [true,true,false,true] = none := rfl
example : unpairBits [true,true] = none := rfl

assert_pure_kernel pairBits_injective
assert_pure_kernel exactConcatenation_injective
assert_pure_kernel pairBits_length_bound
end PhysProof.CookLevin
