import PhysProof.Physics.Quantum.GridUnitaryGround

/-! Tracking support under local conjugation — Support can be enlarged by extending a local matrix with identity on the additional sites. -/

noncomputable section
open scoped BigOperators ComplexOrder
namespace PhysProof.GridQuantumState
variable {L q : ℕ} {S T : Finset (Vertex L)}

def restrictRegion (hST : S ⊆ T) (x : RegionConfiguration q T) :
    RegionConfiguration q S := fun v => x ⟨v.val, hST v.property⟩

def liftWithin (hST : S ⊆ T)
    (a : Matrix (RegionConfiguration q S) (RegionConfiguration q S) ℂ) :
    Matrix (RegionConfiguration q T) (RegionConfiguration q T) ℂ := fun x y =>
  if ∀ v : {v // v ∈ T}, v.val ∉ S → x v = y v then
    a (restrictRegion hST x) (restrictRegion hST y)
  else 0

theorem liftLocal_liftWithin (hST : S ⊆ T)
    (a : Matrix (RegionConfiguration q S) (RegionConfiguration q S) ℂ) :
    liftLocal T (liftWithin hST a) = liftLocal S a := by
  classical
  ext x y
  have hsplit : (∀ v, v ∉ S → x v = y v) ↔
      (∀ v, v ∉ T → x v = y v) ∧
      (∀ v : {v // v ∈ T}, v.val ∉ S → x v.val = y v.val) := by
    constructor
    · intro h
      exact ⟨fun v hv => h v (fun hs => hv (hST hs)), fun v hv => h v.val hv⟩
    · rintro ⟨hT, hwithin⟩ v hvS
      by_cases hvT : v ∈ T
      · exact hwithin ⟨v, hvT⟩ hvS
      · exact hT v hvT
  simp only [liftLocal, liftWithin, hsplit]
  split_ifs <;> simp_all
  rfl

theorem SupportedOn.mono {H : Operator L q} (hH : SupportedOn H S) (hST : S ⊆ T) :
    SupportedOn H T := by
  obtain ⟨a, rfl⟩ := hH
  exact ⟨liftWithin hST a, (liftLocal_liftWithin hST a).symm⟩

theorem SupportedOn.commute_of_disjoint {H K : Operator L q}
    (hH : SupportedOn H S) (hK : SupportedOn K T) (hST : Disjoint S T) :
    Commute H K := by
  classical
  apply hH.commute_compl (hK.mono _)
  intro v hv
  exact Finset.mem_compl.mpr (fun hs => Finset.disjoint_left.mp hST hs hv)

theorem SupportedOn.zero (A : Finset (Vertex L)) : SupportedOn (0 : Operator L q) A :=
  ⟨0, (liftLocal_zero A).symm⟩

theorem SupportedOn.add {H K : Operator L q}
    (hH : SupportedOn H S) (hK : SupportedOn K S) : SupportedOn (H + K) S := by
  obtain ⟨a, rfl⟩ := hH
  obtain ⟨b, rfl⟩ := hK
  exact ⟨a + b, (liftLocal_add S a b).symm⟩

theorem SupportedOn.mul_union {H K : Operator L q}
    (hH : SupportedOn H S) (hK : SupportedOn K T) : SupportedOn (H * K) (S ∪ T) := by
  classical
  exact (hH.mono Finset.subset_union_left).mul (hK.mono Finset.subset_union_right)

theorem SupportedOn.conjugateHamiltonian_union
    (U : Matrix.unitaryGroup (Configuration L q) ℂ) (H : Operator L q)
    (hH : SupportedOn H S) (hU : SupportedOn U.val T) :
    SupportedOn (GridQuantumState.conjugateHamiltonian U H) (S ∪ T) := by
  classical
  exact SupportedOn.conjugateHamiltonian U H (hU.mono Finset.subset_union_right)
    (hH.mono Finset.subset_union_left)

theorem conjugateHamiltonian_eq_of_disjoint
    (U : Matrix.unitaryGroup (Configuration L q) ℂ) (H : Operator L q)
    (hH : SupportedOn H S) (hU : SupportedOn U.val T) (hST : Disjoint S T) :
    conjugateHamiltonian U H = H := by
  have hc := hU.commute_of_disjoint hH hST.symm
  change U.val * H * star U.val = H
  rw [hc.eq, mul_assoc, U.property.2, mul_one]

open scoped Matrix.Norms.L2Operator in
theorem opNorm_conjugateHamiltonian
    (U : Matrix.unitaryGroup (Configuration L q) ℂ) (H : Operator L q) :
    opNorm (conjugateHamiltonian U H) = opNorm H := by
  change ‖U.val * H * star U.val‖ = ‖H‖
  rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem U.property),
    CStarRing.norm_mem_unitary_mul _ U.property]

example (H K : Operator 2 2)
    (hH : SupportedOn H {(0, 0)}) (hK : SupportedOn K {(1, 1)}) : Commute H K := by
  apply hH.commute_of_disjoint hK
  decide

assert_pure_kernel liftLocal_liftWithin
assert_pure_kernel SupportedOn.mono
assert_pure_kernel SupportedOn.commute_of_disjoint
assert_pure_kernel SupportedOn.zero
assert_pure_kernel SupportedOn.add
assert_pure_kernel SupportedOn.mul_union
assert_pure_kernel SupportedOn.conjugateHamiltonian_union
assert_pure_kernel conjugateHamiltonian_eq_of_disjoint
assert_pure_kernel opNorm_conjugateHamiltonian
end PhysProof.GridQuantumState
