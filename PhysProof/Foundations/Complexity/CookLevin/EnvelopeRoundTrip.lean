import PhysProof.Foundations.Complexity.CookLevin.PaddingMachine
import PhysProof.Foundations.Complexity.CookLevin.FrameDecoderMachine
import PhysProof.Foundations.Complexity.FiniteComposition
import PhysProof.Foundations.Complexity.FiniteAlphabet

/-! Envelope Round Trip — Actual machine composition of envelope construction followed by total certificate decoding. -/

namespace PhysProof.CookLevin.Machines.EnvelopeRoundTrip
open Turing

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime PaddingMachine.inputBits FrameDecoderMachine.outputBits
      (fun p : ℕ × List Bool => some p.2) := by
  have run := Complexity.tm2PolyTimeComp PaddingMachine.computableInPolyTime
    FrameDecoderMachine.computableInPolyTime
  simpa only [Function.comp_def, CertificatePadding.decode_pad] using run

noncomputable def finiteComputation :
    TM2ComputableInPolyTime PaddingMachine.inputBits FrameDecoderMachine.outputBits
      (fun p : ℕ × List Bool => some p.2) :=
  TM2FiniteAlphabet.restrictPolyTime computableInPolyTime

theorem finiteAlphabet : FiniteAlphabet finiteComputation.tm :=
  TM2FiniteAlphabet.restrictPolyTime_finite computableInPolyTime

example : CertificatePadding.decode (CertificatePadding.pad 3 [false, true]) =
    some [false, true] := CertificatePadding.decode_pad _ _

assert_pure_kernel computableInPolyTime
assert_pure_kernel finiteComputation
end PhysProof.CookLevin.Machines.EnvelopeRoundTrip
