import PhysProof.Targets.Grid.GridCircuitDepthLowerBound
import PhysProof.Physics.Quantum.GridLocalSupport

/-! A parallel layer has no preferred internal schedule — Disjoint local supports imply commutation of the actual extended operators. -/

noncomputable section

namespace PhysProof.GridQuantumState
variable {L q : ℕ}

theorem LocalGate.apply_comm_of_disjoint (g h : LocalGate L q)
    (hd : Disjoint g.support h.support) (Ω : State L q) :
    g.apply (h.apply Ω) = h.apply (g.apply Ω) := by
  have hc : Commute (liftLocal g.support g.unitary.val)
      (liftLocal h.support h.unitary.val) :=
    SupportedOn.commute_of_disjoint ⟨_, rfl⟩ ⟨_, rfl⟩ hd
  have he := congrArg (fun a : Operator L q => asMap a Ω) hc.eq
  simpa only [LocalGate.apply, asMap, map_mul, mul_apply_eq_comp] using he

theorem LocalGate.apply_identity (A : Finset (Vertex L)) (Ω : State L q) :
    (LocalGate.mk A 1).apply Ω = Ω := by
  simp [LocalGate.apply, liftLocal_one, asMap]

theorem runLocalGates_append (gs hs : List (LocalGate L q)) (Ω : State L q) :
    runLocalGates (gs ++ hs) Ω = runLocalGates hs (runLocalGates gs Ω) := by
  induction gs generalizing Ω with
  | nil => rfl
  | cons g gs ih => exact ih (g.apply Ω)

theorem runLocalGates_eq_of_perm_disjoint {gs hs : List (LocalGate L q)}
    (hp : gs.Perm hs)
    (hd : gs.Pairwise (fun g h => Disjoint g.support h.support))
    (Ω : State L q) : runLocalGates gs Ω = runLocalGates hs Ω := by
  induction hp generalizing Ω with
  | nil => rfl
  | cons g hp ih =>
      exact ih hd.tail (g.apply Ω)
  | swap g h gs =>
      have hgh := (List.pairwise_cons.mp hd).1 g (by simp)
      simpa only [runLocalGates] using
        congrArg (runLocalGates gs) (g.apply_comm_of_disjoint h hgh.symm Ω)
  | trans hp₁ hp₂ ih₁ ih₂ =>
      exact (ih₁ hd Ω).trans (ih₂ (hp₁.pairwise hd (fun h => h.symm)) Ω)

end PhysProof.GridQuantumState

namespace PhysProof.GridAreaLaw
open GridQuantumState
variable {L q : ℕ}

def EdgeLayer.reorder (layer : EdgeLayer L q) (gs : List (EdgeGate L q))
    (hp : layer.gates.Perm gs) : EdgeLayer L q :=
  ⟨gs, hp.pairwise layer.disjoint (fun h => h.symm)⟩

theorem EdgeLayer.run_eq_of_perm (a b : EdgeLayer L q) (hp : a.gates.Perm b.gates)
    (Ω : State L q) : runEdgeLayers [a] Ω = runEdgeLayers [b] Ω := by
  have hd : (a.gates.map EdgeGate.toLocalGate).Pairwise
      (fun g h => Disjoint g.support h.support) := by
    simpa only [List.pairwise_map, EdgeGate.toLocalGate] using a.disjoint
  simpa [runEdgeLayers] using
    runLocalGates_eq_of_perm_disjoint (hp.map EdgeGate.toLocalGate) hd Ω

theorem runEdgeLayers_append (as bs : List (EdgeLayer L q)) (Ω : State L q) :
    runEdgeLayers (as ++ bs) Ω = runEdgeLayers bs (runEdgeLayers as Ω) := by
  simp only [runEdgeLayers, List.map_append, List.flatten_append, runLocalGates_append]

theorem runEdgeLayers_eq_of_layerwise_perm {as bs : List (EdgeLayer L q)}
    (hp : List.Forall₂ (fun a b => a.gates.Perm b.gates) as bs) (Ω : State L q) :
    runEdgeLayers as Ω = runEdgeLayers bs Ω := by
  induction hp generalizing Ω with
  | nil => rfl
  | @cons a b as bs hab htail ih =>
      change runEdgeLayers ([a] ++ as) Ω = runEdgeLayers ([b] ++ bs) Ω
      rw [runEdgeLayers_append, runEdgeLayers_append, a.run_eq_of_perm b hab]
      exact ih _

example (layer : EdgeLayer L q) (Ω : State L q) :
    runEdgeLayers [layer] Ω =
      runEdgeLayers [layer.reorder layer.gates.reverse (List.reverse_perm _).symm] Ω := by
  exact layer.run_eq_of_perm _ (List.reverse_perm _).symm Ω

example (g h : LocalGate 2 2)
    (hg : g.support = {(0, 0)}) (hh : h.support = {(1, 1)}) (Ω : State 2 2) :
    runLocalGates [g, h] Ω = runLocalGates [h, g] Ω := by
  apply runLocalGates_eq_of_perm_disjoint (List.Perm.swap _ _ _)
  simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
    false_implies, implies_true, List.Pairwise.nil, and_true]
  rw [hg, hh]
  decide

example :
    let idle : LocalGate 2 2 := ⟨{(1, 1)}, 1⟩
    let Ω := productGround (fun _ : Vertex 2 => (0 : Fin 2))
    runLocalGates [bellLocalGate, idle] Ω = bellGridState ∧
      runLocalGates [idle, bellLocalGate] Ω = bellGridState := by
  dsimp
  have hb : bellLocalGate.apply
      (productGround (fun _ : Vertex 2 => (0 : Fin 2))) = bellGridState :=
    bellEdgeGate_prepares
  simp only [runLocalGates, LocalGate.apply_identity, hb, and_self]

example : ¬ Disjoint ({(0, 0)} : Finset (Vertex 2)) {(0, 0)} := by decide

assert_pure_kernel LocalGate.apply_comm_of_disjoint
assert_pure_kernel LocalGate.apply_identity
assert_pure_kernel runLocalGates_append
assert_pure_kernel runLocalGates_eq_of_perm_disjoint
assert_pure_kernel EdgeLayer.reorder
assert_pure_kernel EdgeLayer.run_eq_of_perm
assert_pure_kernel runEdgeLayers_append
assert_pure_kernel runEdgeLayers_eq_of_layerwise_perm
end PhysProof.GridAreaLaw
