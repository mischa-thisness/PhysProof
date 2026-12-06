import PhysProof.Algebra.LieGroup.E8GeckRootIdentification
import Mathlib.Algebra.Lie.Weights.IsSimple
import Mathlib.Algebra.Lie.Prod

/-! Simplicity of the actual split real E8 algebra — The earned root equivalence intertwines the actual reflections. -/

noncomputable section
namespace PhysProof.E8GeckSimplicity
open E8RootSystem E8SimpleBase E8GeckConstruction E8GeckRootIdentification
open LieAlgebra LieModule
local instance : DecidableEq Root := Classical.decEq _
local instance : LieAlgebra.IsKilling ℝ Algebra := E8GeckKillingForm.isKilling
local instance : IsTriangularizable ℝ Cartan Algebra := cartan_triangularizable
local notation "Q" => LieAlgebra.IsKilling.rootSystem Cartan

theorem reflection_intertwining (i : Root) (x : Fin 8 → ℝ) :
    rootEquivalence.toHom.weightMap (pairing.reflection i x) =
      (Q).reflection (rootEquivalence.toHom.indexEquiv i)
        (rootEquivalence.toHom.weightMap x) := by
  let F := rootEquivalence.toHom
  have hp : (Q).coroot' (F.indexEquiv i) (F.weightMap x) = pairing.coroot' i x := by
    have h := LinearMap.congr_fun
      (RootPairing.Hom.weight_coweight_transpose_apply pairing Q
        ((Q).coroot (F.indexEquiv i)) F) x
    change (Q).toLinearMap (F.weightMap x) ((Q).coroot (F.indexEquiv i)) =
      pairing.toLinearMap x (F.coweightMap ((Q).coroot (F.indexEquiv i))) at h
    rw [RootPairing.Hom.coroot_coweightMap_apply, Equiv.symm_apply_apply] at h
    exact h
  change F.weightMap (pairing.reflection i x) = (Q).reflection (F.indexEquiv i) (F.weightMap x)
  simp only [RootPairing.reflection_apply, map_sub, map_smul,
    RootPairing.Hom.root_weightMap_apply, hp]

theorem actual_root_irreducible : (Q).IsIrreducible := by
  let e := RootPairing.Equiv.weightEquiv rootEquivalence
  letI : Nontrivial (Module.Dual ℝ Cartan) := e.symm.nontrivial
  apply RootPairing.IsIrreducible.mk'
  intro q hstable hne
  let p := q.comap e.toLinearMap
  have hpstable : ∀ i, p ∈ Module.End.invtSubmodule (pairing.reflection i) := by
    intro i
    apply (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mpr
    intro x hx
    change e (pairing.reflection i x) ∈ q
    change e x ∈ q at hx
    have h := ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
      (hstable (rootEquivalence.toHom.indexEquiv i))) (e x) hx
    rw [show e (pairing.reflection i x) =
      (Q).reflection (rootEquivalence.toHom.indexEquiv i) (e x) from
        reflection_intertwining i x]
    exact h
  have hpne : p ≠ ⊥ := by
    intro hp
    apply hne
    apply bot_unique
    intro y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx : x ∈ p := hy
    rw [hp] at hx
    have hx0 : x = 0 := (Submodule.mem_bot ℝ).mp hx
    simpa only [Submodule.mem_bot, map_zero] using congrArg e hx0
  have hptop : p = ⊤ :=
    RootPairing.IsIrreducible.eq_top_of_invtSubmodule_reflection p hpstable hpne
  apply top_unique
  intro y _
  obtain ⟨x, rfl⟩ := e.surjective y
  have hx : x ∈ p := by rw [hptop]; exact Submodule.mem_top
  exact hx

theorem isSimple : LieAlgebra.IsSimple ℝ Algebra :=
  (LieAlgebra.IsKilling.isSimple_iff_isIrreducible (H := Cartan)).mp actual_root_irreducible

local instance : LieAlgebra.IsSimple ℝ Algebra := isSimple

theorem ideal_dichotomy (I : LieIdeal ℝ Algebra) : I = ⊥ ∨ I = ⊤ :=
  LieAlgebra.IsSimple.eq_bot_or_eq_top I

theorem ideal_eq_top_of_nonzero {I : LieIdeal ℝ Algebra} {x : Algebra}
    (hx : x ∈ I) (hne : x ≠ 0) : I = ⊤ := by
  rcases ideal_dichotomy I with hI | hI
  · rw [hI, LieSubmodule.mem_bot] at hx
    exact False.elim (hne hx)
  · exact hI

theorem lieSpan_singleton (x : Algebra) (hx : x ≠ 0) :
    LieSubmodule.lieSpan ℝ Algebra ({x} : Set Algebra) = ⊤ :=
  ideal_eq_top_of_nonzero (LieSubmodule.subset_lieSpan (Set.mem_singleton x)) hx

theorem cartan_generator_ideal_control :
    LieSubmodule.lieSpan ℝ Algebra ({generators.h (baseIndex 0)} : Set Algebra) = ⊤ :=
  lieSpan_singleton _ (generators.sl2 (baseIndex 0)).h_ne_zero

theorem nonabelian_control :
    ⁅generators.e (baseIndex 0), generators.f (baseIndex 0)⁆ =
      generators.h (baseIndex 0) ∧ generators.h (baseIndex 0) ≠ 0 :=
  ⟨(generators.sl2 (baseIndex 0)).lie_e_f, (generators.sl2 (baseIndex 0)).h_ne_zero⟩

theorem product_ideal_control :
    (LieHom.fst ℝ Algebra Algebra).ker ≠ ⊥ ∧
      (LieHom.fst ℝ Algebra Algebra).ker ≠ ⊤ := by
  have hh : generators.h (baseIndex 0) ≠ 0 := (generators.sl2 (baseIndex 0)).h_ne_zero
  constructor
  · intro he
    have hm : (0, generators.h (baseIndex 0)) ∈ (LieHom.fst ℝ Algebra Algebra).ker := by
      rw [LieHom.mem_ker]
      rfl
    rw [he, LieSubmodule.mem_bot] at hm
    exact hh (congrArg Prod.snd hm)
  · intro he
    have hm : (generators.h (baseIndex 0), 0) ∈ (LieHom.fst ℝ Algebra Algebra).ker := by
      rw [he]; exact LieSubmodule.mem_top _
    rw [LieHom.mem_ker] at hm
    exact hh hm

theorem product_not_simple : ¬ LieAlgebra.IsSimple ℝ (Algebra × Algebra) := by
  intro h
  letI := h
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top (LieHom.fst ℝ Algebra Algebra).ker with h | h
  · exact product_ideal_control.1 h
  · exact product_ideal_control.2 h

example : LieAlgebra.IsSimple ℝ Algebra := isSimple

assert_pure_kernel reflection_intertwining
assert_pure_kernel actual_root_irreducible
assert_pure_kernel isSimple
assert_pure_kernel ideal_dichotomy
assert_pure_kernel ideal_eq_top_of_nonzero
assert_pure_kernel lieSpan_singleton
assert_pure_kernel cartan_generator_ideal_control
assert_pure_kernel nonabelian_control
assert_pure_kernel product_ideal_control
assert_pure_kernel product_not_simple
end PhysProof.E8GeckSimplicity
