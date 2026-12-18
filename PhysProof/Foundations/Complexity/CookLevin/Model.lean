/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI math adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: lean/ComparatorChallenges/DirectedFeedback.lean, verifier declarations only.
PhysProof changes: namespace and import. See LICENSES/Apache-2.0.txt.
-/

import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Tactic

/-! Model — This source verifier uses unary-framed input/certificate pairs, bounded certificate length and finite work alphabets. -/

namespace PhysProof.CookLevin
def natBits (n : ℕ) : List Bool := List.replicate n true ++ [false]

def pairBits (p : List Bool × List Bool) : List Bool :=
  natBits p.1.length ++ p.1 ++ p.2

def FiniteAlphabet (M : Turing.FinTM2) : Prop := ∀ k, Finite (M.Γ k)

structure NPVerifier where
  witnessBound : Polynomial ℕ
  verify : (List Bool × List Bool) → Bool
  computation : Turing.TM2ComputableInPolyTime pairBits (fun b : Bool => [b]) verify
  finiteAlphabet : FiniteAlphabet computation.tm

def NPVerifier.Accepts (V : NPVerifier) (input : List Bool) : Prop :=
  ∃ witness : List Bool, witness.length ≤ V.witnessBound.eval input.length ∧
    V.verify (input, witness) = true

def InNP (language : List Bool → Prop) : Prop :=
  ∃ V : NPVerifier, ∀ input, language input ↔ V.Accepts input

end PhysProof.CookLevin
