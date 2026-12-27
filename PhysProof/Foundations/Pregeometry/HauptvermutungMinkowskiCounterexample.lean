import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.FaithfulEmbedding
import PhysProof.Physics.QFT.Axioms.MinkowskiCausalRigidity
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Hauptvermutung Needs Density, Minkowski Counterexamples — An infinite chain embeds faithfully in four-dimensional Minkowski space in inequivalent ways, and also in a one-dimensional spacetime. -/

namespace PhysProof

namespace Pregeometry

open LCQFT MeasureTheory

noncomputable def minkowskiManifold : LorentzianManifold.{0} where
  carrier := MinkowskiSpace
  dim := 4
  causalOrder := MinkowskiPrecedes
  volume := fun S => (volume S).toReal
  causal_refl := minkowskiPrecedes_refl
  causal_antisymm := fun _ _ => minkowskiPrecedes_antisymm
  causal_trans := fun _ _ _ => minkowskiPrecedes_trans
  volume_nonneg := fun _ => ENNReal.toReal_nonneg

noncomputable def timeLineManifold : LorentzianManifold.{0} where
  carrier := ℝ
  dim := 1
  causalOrder := (· ≤ ·)
  volume := fun S => (volume S).toReal
  causal_refl := le_refl
  causal_antisymm := fun _ _ => le_antisymm
  causal_trans := fun _ _ _ => le_trans
  volume_nonneg := fun _ => ENNReal.toReal_nonneg

def timeEvent (t : ℝ) : MinkowskiSpace := t • Pi.single 0 1

theorem timeEvent_precedes_iff (s t : ℝ) :
    MinkowskiPrecedes (timeEvent s) (timeEvent t) ↔ s ≤ t := by
  refine ⟨fun h => by simpa [timeEvent] using h.1, fun h => ⟨by simpa [timeEvent] using h, ?_⟩⟩
  rw [lorentzInner_apply]
  simp [timeEvent]
  exact mul_self_nonneg _

theorem timeEvent_injective : Function.Injective timeEvent := fun s t h => by
  simpa [timeEvent] using congrFun h 0

noncomputable def chainEmbedding {C : Type} [CausalSet C] (g : C ↪o ℝ) :
    FaithfulEmbedding C minkowskiManifold where
  map := fun k => timeEvent (g k)
  injective := timeEvent_injective.comp g.injective
  order_preserving := fun k l =>
    (g.le_iff_le (x := k) (y := l)).symm.trans (timeEvent_precedes_iff (g k) (g l)).symm

noncomputable def lineEmbedding {C : Type} [CausalSet C] (g : C ↪o ℝ) :
    FaithfulEmbedding C timeLineManifold where
  map := g
  injective := g.injective
  order_preserving := fun _ _ => g.le_iff_le.symm

theorem no_causal_equiv_minkowski_timeLine :
    ¬ ∃ f : minkowskiManifold.carrier ≃ timeLineManifold.carrier, ∀ p q,
      minkowskiManifold.causalOrder p q ↔ timeLineManifold.causalOrder (f p) (f q) := by
  rintro ⟨f, hf⟩
  have h1 : ∀ p q : MinkowskiSpace, MinkowskiPrecedes p q ∨ MinkowskiPrecedes q p := fun p q =>
    (le_total (α := ℝ) (f p) (f q)).imp (hf p q).2 (hf q p).2
  rcases h1 0 (Pi.single 1 1) with h | h
  · have := abs_sub_le_of_minkowskiPrecedes h 1
    norm_num at this
  · have := abs_sub_le_of_minkowskiPrecedes h 1
    norm_num at this

@[reducible] def natCausalSet : CausalSet ℕ where

@[reducible] def finCausalSet (n : ℕ) : CausalSet (Fin n) where

attribute [local instance] natCausalSet finCausalSet

noncomputable def uniformClock : ℕ ↪o ℝ := Nat.castOrderEmbedding

noncomputable def acceleratingClock : ℕ ↪o ℝ :=
  OrderEmbedding.ofStrictMono (fun k : ℕ => (k : ℝ) ^ 2) fun k l h => by
    have : (k : ℝ) < l := Nat.cast_lt.2 h
    exact pow_lt_pow_left₀ this (Nat.cast_nonneg k) two_ne_zero

theorem no_causalIso_of_accelerating {F : MinkowskiSpace ≃ MinkowskiSpace} (hF : IsCausalIso F)
    (h : ∀ k : ℕ, k < 3 → F (timeEvent k) = timeEvent ((k : ℝ) ^ 2)) : False := by
  obtain ⟨G, hG⟩ := hF.exists_linear
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  have e2 : timeEvent ((2 : ℕ) : ℝ) = (2 : ℝ) • timeEvent ((1 : ℕ) : ℝ) := by
    simp [timeEvent]
  have e0 : timeEvent ((0 : ℕ) : ℝ) = 0 := by simp [timeEvent]
  rw [e0] at h0
  rw [hG] at h1 h2
  rw [e2, map_smul] at h2
  have k0 := congrFun h0 0
  have k1 := congrFun h1 0
  have k2 := congrFun h2 0
  simp [timeEvent] at k0 k1 k2
  linarith

theorem hauptvermutung_fails_without_density_minkowski :
    (∃ e₁ e₂ : FaithfulEmbedding ℕ minkowskiManifold,
      ¬ ∃ F : MinkowskiSpace ≃ MinkowskiSpace, IsCausalIso F ∧ ∀ k, F (e₁.map k) = e₂.map k) ∧
    Nonempty (FaithfulEmbedding ℕ minkowskiManifold) ∧
    Nonempty (FaithfulEmbedding ℕ timeLineManifold) ∧
    minkowskiManifold.dim ≠ timeLineManifold.dim ∧
    ¬ ∃ f : minkowskiManifold.carrier ≃ timeLineManifold.carrier, ∀ p q,
      minkowskiManifold.causalOrder p q ↔ timeLineManifold.causalOrder (f p) (f q) :=
  ⟨⟨chainEmbedding uniformClock, chainEmbedding acceleratingClock,
    fun ⟨_, hF, h⟩ => no_causalIso_of_accelerating hF fun k _ => h k⟩, ⟨chainEmbedding uniformClock⟩,
    ⟨lineEmbedding uniformClock⟩, by simp [minkowskiManifold, timeLineManifold],
    no_causal_equiv_minkowski_timeLine⟩

theorem hauptvermutung_fails_finite_chain_minkowski {n : ℕ} (hn : 3 ≤ n) :
    (∃ e₁ e₂ : FaithfulEmbedding (Fin n) minkowskiManifold,
      ¬ ∃ F : MinkowskiSpace ≃ MinkowskiSpace, IsCausalIso F ∧ ∀ k, F (e₁.map k) = e₂.map k) ∧
    Nonempty (FaithfulEmbedding (Fin n) timeLineManifold) :=
  ⟨⟨chainEmbedding ((Fin.valOrderEmb n).trans uniformClock),
    chainEmbedding ((Fin.valOrderEmb n).trans acceleratingClock),
    fun ⟨_, hF, h⟩ => no_causalIso_of_accelerating hF fun k hk => h ⟨k, hk.trans_le hn⟩⟩,
    ⟨lineEmbedding ((Fin.valOrderEmb n).trans uniformClock)⟩⟩

end Pregeometry

end PhysProof

assert_no_sorry PhysProof.Pregeometry.hauptvermutung_fails_without_density_minkowski
assert_pure_kernel PhysProof.Pregeometry.hauptvermutung_fails_without_density_minkowski
assert_no_sorry PhysProof.Pregeometry.hauptvermutung_fails_finite_chain_minkowski
assert_pure_kernel PhysProof.Pregeometry.hauptvermutung_fails_finite_chain_minkowski
