import PhysProof.Foundations.Pregeometry.CausalSet
import PhysProof.Foundations.QuantumDarwinism.ObjectivityBound
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! QD Causal Records — Records respect causal structure — the discrete twin of the objectivity bound. -/

namespace PhysProof

namespace QuantumDarwinism

open PhysProof.Pregeometry

def HoldsRecordOf {C : Type*} [CausalSet C] (s e : C) : Prop := e ≤ s

instance {C : Type*} [CausalSet C] [DecidableLE C] (s e : C) :
    Decidable (HoldsRecordOf s e) :=
  inferInstanceAs (Decidable (e ≤ s))

theorem records_in_causalFuture {C : Type*} [CausalSet C]
    [Fintype C] [DecidableLE C] {e s : C}
    (h : HoldsRecordOf s e) : s ∈ causalFuture e :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

theorem recordHolders_card_le_causalFuture_card {C : Type*} [CausalSet C]
    [Fintype C] [DecidableLE C] (e : C) (S : Finset C)
    (hrec : ∀ s ∈ S, HoldsRecordOf s e) :
    S.card ≤ (causalFuture e).card :=
  Finset.card_le_card (fun s hs => records_in_causalFuture (hrec s hs))

theorem spacelike_records_strict_common_cause {C : Type*} [CausalSet C]
    {e s t : C}
    (hst : ¬ s ≤ t) (hts : ¬ t ≤ s)
    (hs : HoldsRecordOf s e) (ht : HoldsRecordOf t e) :
    e < s ∧ e < t := by
  constructor
  · exact lt_of_le_of_ne hs (fun h => hst (h ▸ ht))
  · exact lt_of_le_of_ne ht (fun h => hts (h ▸ hs))

instance : CausalSet (Fin 2 × Fin 2) := { countable := inferInstance }

instance : DecidableLE (Fin 2 × Fin 2) :=
  fun a b => decidable_of_iff _ (Prod.le_def).symm

example :
    ((0, 0) : Fin 2 × Fin 2) < (1, 0) ∧ ((0, 0) : Fin 2 × Fin 2) < (0, 1) :=
  spacelike_records_strict_common_cause
    (by decide) (by decide) (by decide) (by decide)

example :
    ({((1, 0) : Fin 2 × Fin 2), ((0, 1) : Fin 2 × Fin 2)} : Finset (Fin 2 × Fin 2)).card ≤
      (causalFuture ((0, 0) : Fin 2 × Fin 2)).card :=
  recordHolders_card_le_causalFuture_card _ _ (by decide)

end QuantumDarwinism

end PhysProof

namespace PhysProof
assert_no_sorry QuantumDarwinism.records_in_causalFuture
assert_no_sorry QuantumDarwinism.recordHolders_card_le_causalFuture_card
assert_no_sorry QuantumDarwinism.spacelike_records_strict_common_cause
end PhysProof

namespace PhysProof.QuantumDarwinism
assert_pure_kernel records_in_causalFuture
assert_pure_kernel recordHolders_card_le_causalFuture_card
assert_pure_kernel spacelike_records_strict_common_cause
end PhysProof.QuantumDarwinism
