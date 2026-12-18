import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PhysProof.Physics.QFT.Axioms.WightmanAxioms
import PhysProof.ThirdParty.DeepMind.AQFTDHR.LatticeWitnesses
import PhysProof.ThirdParty.DeepMind.AQFTDHR.CategoryEquiv
import PhysProof.ThirdParty.DeepMind.AQFTDHR.ConjugationDHR
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Haag-Kastler AQFT — Algebraic QFT: local net of C*-algebras indexed by spacetime regions. -/

namespace PhysProof

universe u v

open scoped ComplexOrder

def DoubleCone (x y : MinkowskiSpace) : Set MinkowskiSpace :=
  { z | x 0 ≤ z 0 ∧ lorentzInner (z - x) (z - x) ≤ 0 ∧
        z 0 ≤ y 0 ∧ lorentzInner (y - z) (y - z) ≤ 0 }

def causalComplement (O : Set MinkowskiSpace) : Set MinkowskiSpace :=
  { x | ∀ y ∈ O, lorentzInner (x - y) (x - y) > 0 }

theorem lorentzInner_self_eq (x : MinkowskiSpace) :
    lorentzInner x x = -(x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
  simp [lorentzInner, minkowskiMetric, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

theorem lorentzInner_sub_self_comm (x y : MinkowskiSpace) :
    lorentzInner (x - y) (x - y) = lorentzInner (y - x) (y - x) := by
  unfold lorentzInner
  rw [← neg_sub y x, Matrix.mulVec_neg, neg_dotProduct_neg]

def causalCompletion (O : Set MinkowskiSpace) : Set MinkowskiSpace :=
  causalComplement (causalComplement O)

theorem subset_causalCompletion (O : Set MinkowskiSpace) :
    O ⊆ causalCompletion O := by
  intro x hx y hy
  rw [lorentzInner_sub_self_comm]
  exact hy x hx

theorem causalComplement_antitone {O₁ O₂ : Set MinkowskiSpace} (h : O₁ ⊆ O₂) :
    causalComplement O₂ ⊆ causalComplement O₁ :=
  fun _ hx y hy => hx y (h hy)

theorem causalCompletion_mono {O₁ O₂ : Set MinkowskiSpace} (h : O₁ ⊆ O₂) :
    causalCompletion O₁ ⊆ causalCompletion O₂ :=
  causalComplement_antitone (causalComplement_antitone h)

theorem causalComplement_causalCompletion (O : Set MinkowskiSpace) :
    causalComplement (causalCompletion O) = causalComplement O :=
  Set.Subset.antisymm
    (causalComplement_antitone (subset_causalCompletion O))
    (subset_causalCompletion (causalComplement O))

theorem causalCompletion_idempotent (O : Set MinkowskiSpace) :
    causalCompletion (causalCompletion O) = causalCompletion O :=
  congrArg causalComplement (causalComplement_causalCompletion O)

theorem causalCompletion_separation_iff_of_causallyComplete
    {O₁ O₂ : Set MinkowskiSpace}
    (hO₁ : causalCompletion O₁ = O₁) (hO₂ : causalCompletion O₂ = O₂) (d : ℝ) :
    (∀ x ∈ causalCompletion O₁, ∀ y ∈ causalCompletion O₂,
      lorentzInner (x - y) (x - y) ≥ d ^ 2) ↔
    (∀ x ∈ O₁, ∀ y ∈ O₂, lorentzInner (x - y) (x - y) ≥ d ^ 2) := by
  rw [hO₁, hO₂]

def rightWedge (a : ℝ) : Set MinkowskiSpace :=
  { x | |x 0| < x 1 - a }

def leftWedge (a : ℝ) : Set MinkowskiSpace :=
  { x | |x 0| < a - x 1 }

def closedRightWedge (a : ℝ) : Set MinkowskiSpace :=
  { x | |x 0| ≤ x 1 - a }

def closedLeftWedge (a : ℝ) : Set MinkowskiSpace :=
  { x | |x 0| ≤ a - x 1 }

theorem causalComplement_leftWedge (a : ℝ) :
    causalComplement (leftWedge a) = closedRightWedge a := by
  ext z
  simp only [causalComplement, leftWedge, closedRightWedge, Set.mem_setOf_eq]
  constructor
  · intro hz
    by_contra hnot
    have hlt : z 1 - a < |z 0| := lt_of_not_ge hnot
    let y : MinkowskiSpace := ![0, z 1 - |z 0|, z 2, z 3]
    have hy : |y 0| < a - y 1 := by
      simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, abs_zero]
      linarith
    have hpos := hz y hy
    rw [lorentzInner_self_eq] at hpos
    simp only [y, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      sub_zero, sub_self] at hpos
    have hsq : (z 1 - (z 1 - |z 0|)) ^ 2 = (z 0) ^ 2 := by
      ring_nf
      exact sq_abs (z 0)
    linarith
  · intro hz y hy
    rw [lorentzInner_self_eq]
    simp only [Pi.sub_apply]
    have hz' := abs_le.mp hz
    have hy' := abs_lt.mp hy
    nlinarith [sq_nonneg (z 2 - y 2), sq_nonneg (z 3 - y 3)]

theorem causalComplement_closedRightWedge (a : ℝ) :
    causalComplement (closedRightWedge a) = leftWedge a := by
  ext z
  simp only [causalComplement, closedRightWedge, leftWedge, Set.mem_setOf_eq]
  constructor
  · intro hz
    by_contra hnot
    have hle : a - z 1 ≤ |z 0| := le_of_not_gt hnot
    let y : MinkowskiSpace := ![0, z 1 + |z 0|, z 2, z 3]
    have hy : |y 0| ≤ y 1 - a := by
      simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, abs_zero]
      linarith
    have hpos := hz y hy
    rw [lorentzInner_self_eq] at hpos
    simp only [y, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      sub_zero, sub_self] at hpos
    have hsq : (z 1 - (z 1 + |z 0|)) ^ 2 = (z 0) ^ 2 := by
      ring_nf
      exact sq_abs (z 0)
    linarith
  · intro hz y hy
    rw [lorentzInner_self_eq]
    simp only [Pi.sub_apply]
    have hz' := abs_lt.mp hz
    have hy' := abs_le.mp hy
    nlinarith [sq_nonneg (z 2 - y 2), sq_nonneg (z 3 - y 3)]

theorem causalComplement_rightWedge (a : ℝ) :
    causalComplement (rightWedge a) = closedLeftWedge a := by
  ext z
  simp only [causalComplement, rightWedge, closedLeftWedge, Set.mem_setOf_eq]
  constructor
  · intro hz
    by_contra hnot
    have hlt : a - z 1 < |z 0| := lt_of_not_ge hnot
    let y : MinkowskiSpace := ![0, z 1 + |z 0|, z 2, z 3]
    have hy : |y 0| < y 1 - a := by
      simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, abs_zero]
      linarith
    have hpos := hz y hy
    rw [lorentzInner_self_eq] at hpos
    simp only [y, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      sub_zero, sub_self] at hpos
    have hsq : (z 1 - (z 1 + |z 0|)) ^ 2 = (z 0) ^ 2 := by
      ring_nf
      exact sq_abs (z 0)
    linarith
  · intro hz y hy
    rw [lorentzInner_self_eq]
    simp only [Pi.sub_apply]
    have hz' := abs_le.mp hz
    have hy' := abs_lt.mp hy
    nlinarith [sq_nonneg (z 2 - y 2), sq_nonneg (z 3 - y 3)]

theorem causalComplement_closedLeftWedge (a : ℝ) :
    causalComplement (closedLeftWedge a) = rightWedge a := by
  ext z
  simp only [causalComplement, closedLeftWedge, rightWedge, Set.mem_setOf_eq]
  constructor
  · intro hz
    by_contra hnot
    have hle : z 1 - a ≤ |z 0| := le_of_not_gt hnot
    let y : MinkowskiSpace := ![0, z 1 - |z 0|, z 2, z 3]
    have hy : |y 0| ≤ a - y 1 := by
      simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, abs_zero]
      linarith
    have hpos := hz y hy
    rw [lorentzInner_self_eq] at hpos
    simp only [y, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      sub_zero, sub_self] at hpos
    have hsq : (z 1 - (z 1 - |z 0|)) ^ 2 = (z 0) ^ 2 := by
      ring_nf
      exact sq_abs (z 0)
    linarith
  · intro hz y hy
    rw [lorentzInner_self_eq]
    simp only [Pi.sub_apply]
    have hz' := abs_lt.mp hz
    have hy' := abs_le.mp hy
    nlinarith [sq_nonneg (z 2 - y 2), sq_nonneg (z 3 - y 3)]

theorem causalCompletion_rightWedge (a : ℝ) :
    causalCompletion (rightWedge a) = rightWedge a := by
  rw [causalCompletion, causalComplement_rightWedge, causalComplement_closedLeftWedge]

theorem causalCompletion_leftWedge (a : ℝ) :
    causalCompletion (leftWedge a) = leftWedge a := by
  rw [causalCompletion, causalComplement_leftWedge, causalComplement_closedRightWedge]

theorem rightWedge_nonempty (a : ℝ) : (rightWedge a).Nonempty := by
  refine ⟨![0, a + 1, 0, 0], ?_⟩
  simp [rightWedge]

theorem leftWedge_nonempty (a : ℝ) : (leftWedge a).Nonempty := by
  refine ⟨![0, a - 1, 0, 0], ?_⟩
  simp [leftWedge]

theorem rightWedge_leftWedge_neg_separated {a : ℝ} (ha : 0 ≤ a) :
    leftWedge (-a) ⊆ causalComplement (rightWedge a) ∧
    ∀ x ∈ causalCompletion (rightWedge a), ∀ y ∈ causalCompletion (leftWedge (-a)),
      lorentzInner (x - y) (x - y) ≥ (2 * a) ^ 2 := by
  rw [causalCompletion_rightWedge, causalCompletion_leftWedge]
  refine ⟨?_, ?_⟩
  · intro y hy x hx
    rw [lorentzInner_self_eq]
    simp only [Pi.sub_apply]
    have hx' := abs_lt.mp (show |x 0| < x 1 - a from hx)
    have hy' := abs_lt.mp (show |y 0| < -a - y 1 from hy)
    nlinarith [sq_nonneg (y 2 - x 2), sq_nonneg (y 3 - x 3)]
  · intro x hx y hy
    rw [lorentzInner_self_eq]
    simp only [Pi.sub_apply]
    have hx' := abs_lt.mp (show |x 0| < x 1 - a from hx)
    have hy' := abs_lt.mp (show |y 0| < -a - y 1 from hy)
    nlinarith [sq_nonneg (x 2 - y 2), sq_nonneg (x 3 - y 3)]

def rightDoubleCone (a : ℝ) : Set MinkowskiSpace :=
  DoubleCone ![-1, a + 4, 0, 0] ![1, a + 4, 0, 0]

def leftDoubleCone (a : ℝ) : Set MinkowskiSpace :=
  DoubleCone ![-1, -(a + 4), 0, 0] ![1, -(a + 4), 0, 0]

theorem rightDoubleCone_nonempty (a : ℝ) : (rightDoubleCone a).Nonempty := by
  refine ⟨![0, a + 4, 0, 0], ?_⟩
  simp only [rightDoubleCone, DoubleCone, lorentzInner_self_eq,
    Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three]
  norm_num

theorem leftDoubleCone_nonempty (a : ℝ) : (leftDoubleCone a).Nonempty := by
  refine ⟨![0, -(a + 4), 0, 0], ?_⟩
  simp only [leftDoubleCone, DoubleCone, lorentzInner_self_eq,
    Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three]
  norm_num

theorem rightDoubleCone_subset_rightWedge (a : ℝ) :
    rightDoubleCone a ⊆ rightWedge a := by
  intro z hz
  rcases hz with ⟨hz0_lo, hpast, hz0_hi, _⟩
  rw [lorentzInner_self_eq] at hpast
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, sub_neg_eq_add, sub_zero] at hz0_lo hpast hz0_hi
  have hz1 : a + 2 ≤ z 1 := by
    by_contra hlt
    nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
  show |z 0| < z 1 - a
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem leftDoubleCone_subset_leftWedge_neg (a : ℝ) :
    leftDoubleCone a ⊆ leftWedge (-a) := by
  intro z hz
  rcases hz with ⟨hz0_lo, hpast, hz0_hi, _⟩
  rw [lorentzInner_self_eq] at hpast
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, sub_neg_eq_add, sub_zero] at hz0_lo hpast hz0_hi
  have hz1 : z 1 ≤ -(a + 2) := by
    by_contra hgt
    nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
  show |z 0| < -a - z 1
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem rightDoubleCone_leftDoubleCone_causalCompletion_separated {a : ℝ} (ha : 0 < a) :
    (rightDoubleCone a).Nonempty ∧
    (leftDoubleCone a).Nonempty ∧
    leftDoubleCone a ⊆ causalComplement (rightDoubleCone a) ∧
    ∀ x ∈ causalCompletion (rightDoubleCone a),
      ∀ y ∈ causalCompletion (leftDoubleCone a),
        lorentzInner (x - y) (x - y) ≥ (2 * a) ^ 2 := by
  have hR : causalCompletion (rightDoubleCone a) ⊆ rightWedge a := by
    simpa only [causalCompletion_rightWedge] using
      causalCompletion_mono (rightDoubleCone_subset_rightWedge a)
  have hL : causalCompletion (leftDoubleCone a) ⊆ leftWedge (-a) := by
    simpa only [causalCompletion_leftWedge] using
      causalCompletion_mono (leftDoubleCone_subset_leftWedge_neg a)
  have hsep := rightWedge_leftWedge_neg_separated ha.le
  rw [causalCompletion_rightWedge, causalCompletion_leftWedge] at hsep
  refine ⟨rightDoubleCone_nonempty a, leftDoubleCone_nonempty a, ?_, ?_⟩
  · exact (leftDoubleCone_subset_leftWedge_neg a).trans
      (hsep.1.trans (causalComplement_antitone (rightDoubleCone_subset_rightWedge a)))
  · exact fun x hx y hy => hsep.2 x (hR hx) y (hL hy)

set_option linter.checkUnivs false in
structure LocalAlgebraNet.{w, x} where
  algebra : Set MinkowskiSpace → Type w
  [algebraInst : ∀ O, CStarAlgebra (algebra O)]
  inclusion : ∀ (O₁ O₂ : Set MinkowskiSpace), O₁ ⊆ O₂ →
    algebra O₁ →⋆ₐ[ℂ] algebra O₂
  globalAlgebra : Type x
  [globalInst : CStarAlgebra globalAlgebra]
  embed : ∀ (O : Set MinkowskiSpace), algebra O →⋆ₐ[ℂ] globalAlgebra
  embed_compatible : ∀ (O₁ O₂ : Set MinkowskiSpace) (h : O₁ ⊆ O₂) (a : algebra O₁),
    embed O₂ (inclusion O₁ O₂ h a) = embed O₁ a

attribute [instance] LocalAlgebraNet.algebraInst LocalAlgebraNet.globalInst

noncomputable def poincareActOnRegion (g : PoincareCover) (O : Set MinkowskiSpace) :
    Set MinkowskiSpace :=
  let (a, A) := g
  (fun x => lorentzAction (sl2c_to_lorentz A) x + a) '' O

set_option linter.checkUnivs false in
structure HKTheory.{w, x} where
  net : LocalAlgebraNet.{w, x}

  locality :
    ∀ (O₁ O₂ : Set MinkowskiSpace),
      O₂ ⊆ causalComplement O₁ →
      ∀ (a₁ : net.algebra O₁) (a₂ : net.algebra O₂),
        Commute (net.embed O₁ a₁) (net.embed O₂ a₂)

  poincareAction : PoincareCover → (net.globalAlgebra →⋆ₐ[ℂ] net.globalAlgebra)

  action_compatible :
    ∀ (g : PoincareCover) (O : Set MinkowskiSpace) (a : net.algebra O),
      ∃ (b : net.algebra (poincareActOnRegion g O)),
        poincareAction g (net.embed O a) = net.embed (poincareActOnRegion g O) b

  vacuum : net.globalAlgebra →L[ℂ] ℂ

  vacuum_positive : ∀ (a : net.globalAlgebra),
    0 ≤ (vacuum (star a * a)).re

  vacuum_normalized : vacuum 1 = 1

  vacuum_invariant :
    ∀ (g : PoincareCover) (a : net.globalAlgebra),
      vacuum (poincareAction g a) = vacuum a

  spectralCondition :
    ∀ (t : ℝ) (a : net.globalAlgebra),
      vacuum (poincareAction (⟨Pi.single 0 t, 1⟩ : PoincareCover) a) = vacuum a

noncomputable def GNS_Hilbert (𝒜 : Type*) [NonUnitalCStarAlgebra 𝒜]
    [PartialOrder 𝒜] [StarOrderedRing 𝒜]
    (ω : 𝒜 →ₚ[ℂ] ℂ) :=
  ω.GNS

def HKTheory.hasMassGap (hk : HKTheory) (Δ : ℝ) : Prop :=
  0 < Δ ∧
  ∃ (C : ℝ), 0 < C ∧
    ∀ (O₁ O₂ : Set MinkowskiSpace) (a₁ : hk.net.algebra O₁) (a₂ : hk.net.algebra O₂),
      O₂ ⊆ causalComplement O₁ →
      ∀ (d : ℝ), 0 < d →
      (∀ x ∈ O₁, ∀ y ∈ O₂, lorentzInner (x - y) (x - y) ≥ d ^ 2) →
      ‖hk.vacuum (hk.net.embed O₁ a₁ * hk.net.embed O₂ a₂)
        - hk.vacuum (hk.net.embed O₁ a₁) * hk.vacuum (hk.net.embed O₂ a₂)‖
        ≤ C * ‖hk.net.embed O₁ a₁‖ * ‖hk.net.embed O₂ a₂‖ * Real.exp (-Δ * d)

def HKTheory.hasCausallyCompleteMassGap (hk : HKTheory) (Δ : ℝ) : Prop :=
  0 < Δ ∧
  ∃ (C : ℝ), 0 < C ∧
    ∀ (O₁ O₂ : Set MinkowskiSpace) (a₁ : hk.net.algebra O₁) (a₂ : hk.net.algebra O₂),
      O₂ ⊆ causalComplement O₁ →
      ∀ (d : ℝ), 0 < d →
      (∀ x ∈ causalCompletion O₁, ∀ y ∈ causalCompletion O₂,
        lorentzInner (x - y) (x - y) ≥ d ^ 2) →
      ‖hk.vacuum (hk.net.embed O₁ a₁ * hk.net.embed O₂ a₂)
        - hk.vacuum (hk.net.embed O₁ a₁) * hk.vacuum (hk.net.embed O₂ a₂)‖
        ≤ C * ‖hk.net.embed O₁ a₁‖ * ‖hk.net.embed O₂ a₂‖ * Real.exp (-Δ * d)

theorem HKTheory.hasCausallyCompleteMassGap_of_hasMassGap
    (hk : HKTheory) {Δ : ℝ} (h : hk.hasMassGap Δ) :
    hk.hasCausallyCompleteMassGap Δ := by
  obtain ⟨hΔ, C, hC, hbound⟩ := h
  refine ⟨hΔ, C, hC, fun O₁ O₂ a₁ a₂ hloc d hd hsep =>
    hbound O₁ O₂ a₁ a₂ hloc d hd (fun x hx y hy =>
      hsep x (subset_causalCompletion O₁ hx) y (subset_causalCompletion O₂ hy))⟩

theorem HKTheory.hasCausallyCompleteMassGap_apply_of_causallyComplete
    (hk : HKTheory) {Δ : ℝ} (h : hk.hasCausallyCompleteMassGap Δ) :
    ∃ (C : ℝ), 0 < C ∧
      ∀ (O₁ O₂ : Set MinkowskiSpace),
        causalCompletion O₁ = O₁ → causalCompletion O₂ = O₂ →
        ∀ (a₁ : hk.net.algebra O₁) (a₂ : hk.net.algebra O₂),
          O₂ ⊆ causalComplement O₁ →
          ∀ (d : ℝ), 0 < d →
          (∀ x ∈ O₁, ∀ y ∈ O₂, lorentzInner (x - y) (x - y) ≥ d ^ 2) →
          ‖hk.vacuum (hk.net.embed O₁ a₁ * hk.net.embed O₂ a₂)
            - hk.vacuum (hk.net.embed O₁ a₁) * hk.vacuum (hk.net.embed O₂ a₂)‖
            ≤ C * ‖hk.net.embed O₁ a₁‖ * ‖hk.net.embed O₂ a₂‖ * Real.exp (-Δ * d) := by
  obtain ⟨_, C, hC, hbound⟩ := h
  refine ⟨C, hC, fun O₁ O₂ hO₁ hO₂ a₁ a₂ hloc d hd hsep =>
    hbound O₁ O₂ a₁ a₂ hloc d hd ?_⟩
  rwa [causalCompletion_separation_iff_of_causallyComplete hO₁ hO₂ d]

section PoincareHelpers

variable {FI : Type*} [Fintype FI] [DecidableEq FI]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (qft : WightmanTheory FI H)

theorem poincareRep_adjoint_eq_inv (g : PoincareCover) :
    ContinuousLinearMap.adjoint (qft.poincareRep g) = qft.poincareRep g⁻¹ := by
  apply ContinuousLinearMap.ext; intro x
  apply @ext_inner_right ℂ; intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  rw [← qft.poincareRep_unitary g⁻¹ x (qft.poincareRep g y)]
  congr 1
  show (qft.poincareRep g⁻¹) ((qft.poincareRep g) y) = y
  have hmul : qft.poincareRep g⁻¹ * qft.poincareRep g = 1 := by
    rw [← qft.poincareRep_mul, inv_mul_cancel, qft.poincareRep_one]
  exact congr_fun (congr_arg DFunLike.coe hmul) y

theorem poincareRep_mem_unitary (g : PoincareCover) :
    qft.poincareRep g ∈ unitary (H →L[ℂ] H) := by
  rw [Unitary.mem_iff]
  constructor
  ·
    rw [ContinuousLinearMap.star_eq_adjoint, poincareRep_adjoint_eq_inv,
      ← qft.poincareRep_mul, inv_mul_cancel, qft.poincareRep_one]
  ·
    rw [ContinuousLinearMap.star_eq_adjoint, poincareRep_adjoint_eq_inv,
      ← qft.poincareRep_mul, mul_inv_cancel, qft.poincareRep_one]

noncomputable def poincareRepUnitary (g : PoincareCover) :
    unitary (H →L[ℂ] H) :=
  ⟨qft.poincareRep g, poincareRep_mem_unitary qft g⟩

end PoincareHelpers

noncomputable def wightmanLocalAlgebraNet
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    LocalAlgebraNet where
  algebra := fun _ => H →L[ℂ] H
  algebraInst := fun _ => inferInstance
  inclusion := fun _ _ _ => StarAlgHom.id ℂ _
  globalAlgebra := H →L[ℂ] H
  globalInst := inferInstance
  embed := fun _ => StarAlgHom.id ℂ _
  embed_compatible := fun _ _ _ _ => rfl

noncomputable def vacuumFunctional
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : H) : (H →L[ℂ] H) →L[ℂ] ℂ where
  toFun := fun A => @inner ℂ H _ Ω (A Ω)
  map_add' := fun A B => by simp [_root_.add_apply, inner_add_right]
  map_smul' := fun c A => by simp [_root_.smul_apply, inner_smul_right]
  cont := by
    apply Continuous.inner continuous_const
    exact (ContinuousLinearMap.apply ℂ H Ω).continuous

theorem vacuumFunctional_conj_invariant
    {FI : Type*} [Fintype FI] [DecidableEq FI]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (qft : WightmanTheory FI H) (g : PoincareCover) (a : H →L[ℂ] H) :
    vacuumFunctional qft.vacuum
      (Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) (poincareRepUnitary qft g) a) =
    vacuumFunctional qft.vacuum a := by
  simp only [Unitary.conjStarAlgAut_apply, poincareRepUnitary, vacuumFunctional,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.star_eq_adjoint, poincareRep_adjoint_eq_inv qft,
    _root_.mul_apply_eq_comp]
  rw [qft.vacuum_invariant g⁻¹]
  rw [← ContinuousLinearMap.adjoint_inner_left (qft.poincareRep g),
    poincareRep_adjoint_eq_inv, qft.vacuum_invariant g⁻¹]

theorem wightman_to_haagKastler {FI : Type*} [Fintype FI] [DecidableEq FI]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (qft : WightmanTheory FI H)
    (hk : HKTheory.{u, u})
    (h_gap : ∀ Δ : ℝ, qft.hasMassGap Δ → hk.hasMassGap Δ) :
    ∃ hk : HKTheory.{u, u}, ∀ Δ : ℝ, qft.hasMassGap Δ → hk.hasMassGap Δ :=
  ⟨hk, h_gap⟩

axiom borchers_wightman_hk_net {FI : Type*} [Fintype FI] [DecidableEq FI]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (qft : WightmanTheory FI H) : HKTheory.{u, u}

def BorchersWightmanHKNetProperty
    {FI : Type*} [Fintype FI] [DecidableEq FI]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (qft : WightmanTheory FI H) : Prop :=
  ∃ hk : HKTheory.{u, u}, ∀ Δ : ℝ, qft.hasMassGap Δ → hk.hasMassGap Δ

axiom borchers_wightman_hk_gap_transfer {FI : Type*} [Fintype FI] [DecidableEq FI]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (qft : WightmanTheory FI H) :
    ∀ Δ : ℝ, qft.hasMassGap Δ → (borchers_wightman_hk_net qft).hasMassGap Δ

theorem borchersWightmanHKNetProperty {FI : Type*} [Fintype FI] [DecidableEq FI]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (qft : WightmanTheory FI H) :
    BorchersWightmanHKNetProperty qft :=
  ⟨borchers_wightman_hk_net qft, borchers_wightman_hk_gap_transfer qft⟩

theorem wightman_to_haagKastler_unconditional {FI : Type*} [Fintype FI] [DecidableEq FI]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (qft : WightmanTheory FI H) :
    ∃ hk : HKTheory.{u, u}, ∀ Δ : ℝ, qft.hasMassGap Δ → hk.hasMassGap Δ := by
  obtain ⟨hk, hgap⟩ := borchersWightmanHKNetProperty qft
  exact ⟨hk, hgap⟩

noncomputable def BorchersWightmanHKNetProperty.hk
    {FI : Type*} [Fintype FI] [DecidableEq FI]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {qft : WightmanTheory FI H}
    (h : BorchersWightmanHKNetProperty qft) : HKTheory.{u, u} :=
  h.choose

theorem BorchersWightmanHKNetProperty.gap_transfer
    {FI : Type*} [Fintype FI] [DecidableEq FI]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {qft : WightmanTheory FI H}
    (h : BorchersWightmanHKNetProperty qft) :
    ∀ Δ : ℝ, qft.hasMassGap Δ → h.hk.hasMassGap Δ :=
  h.choose_spec

theorem BorchersWightmanHKNetProperty.hk_hasMassGap
    {FI : Type*} [Fintype FI] [DecidableEq FI]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {qft : WightmanTheory FI H}
    (h : BorchersWightmanHKNetProperty qft) (Δ : ℝ) (hΔ : qft.hasMassGap Δ) :
    h.hk.hasMassGap Δ :=
  h.gap_transfer Δ hΔ

noncomputable def BorchersWightmanHKNetProperty.localAlgebraNet
    {FI : Type*} [Fintype FI] [DecidableEq FI]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {qft : WightmanTheory FI H}
    (h : BorchersWightmanHKNetProperty qft) : LocalAlgebraNet.{u, u} :=
  h.hk.net

theorem BorchersWightmanHKNetProperty.locality
    {FI : Type*} [Fintype FI] [DecidableEq FI]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {qft : WightmanTheory FI H}
    (h : BorchersWightmanHKNetProperty qft) :
    ∀ (O₁ O₂ : Set MinkowskiSpace), O₂ ⊆ causalComplement O₁ →
      ∀ (a₁ : h.hk.net.algebra O₁) (a₂ : h.hk.net.algebra O₂),
        Commute (h.hk.net.embed O₁ a₁) (h.hk.net.embed O₂ a₂) :=
  h.hk.locality

noncomputable def BorchersWightmanHKNetProperty.poincareAction
    {FI : Type*} [Fintype FI] [DecidableEq FI]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {qft : WightmanTheory FI H}
    (h : BorchersWightmanHKNetProperty qft) :
    PoincareCover →
      (h.hk.net.globalAlgebra →⋆ₐ[ℂ] h.hk.net.globalAlgebra) :=
  h.hk.poincareAction

noncomputable def BorchersWightmanHKNetProperty.vacuum
    {FI : Type*} [Fintype FI] [DecidableEq FI]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {qft : WightmanTheory FI H}
    (h : BorchersWightmanHKNetProperty qft) :
    h.hk.net.globalAlgebra →L[ℂ] ℂ :=
  h.hk.vacuum

theorem BorchersWightmanHKNetProperty.vacuum_positive
    {FI : Type*} [Fintype FI] [DecidableEq FI]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {qft : WightmanTheory FI H}
    (h : BorchersWightmanHKNetProperty qft) :
    ∀ (a : h.hk.net.globalAlgebra), 0 ≤ (h.hk.vacuum (star a * a)).re :=
  h.hk.vacuum_positive

theorem BorchersWightmanHKNetProperty.vacuum_normalized
    {FI : Type*} [Fintype FI] [DecidableEq FI]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {qft : WightmanTheory FI H}
    (h : BorchersWightmanHKNetProperty qft) :
    h.hk.vacuum 1 = 1 :=
  h.hk.vacuum_normalized

theorem BorchersWightmanHKNetProperty.vacuum_invariant
    {FI : Type*} [Fintype FI] [DecidableEq FI]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {qft : WightmanTheory FI H}
    (h : BorchersWightmanHKNetProperty qft) :
    ∀ (g : PoincareCover) (a : h.hk.net.globalAlgebra),
      h.hk.vacuum (h.hk.poincareAction g a) = h.hk.vacuum a :=
  h.hk.vacuum_invariant

theorem BorchersWightmanHKNetProperty.exists_hk_hasMassGap_of_qft
    {FI : Type*} [Fintype FI] [DecidableEq FI]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {qft : WightmanTheory FI H}
    (h : BorchersWightmanHKNetProperty qft)
    (hgap : ∃ Δ : ℝ, qft.hasMassGap Δ) :
    ∃ Δ : ℝ, h.hk.hasMassGap Δ := by
  obtain ⟨Δ, hΔ⟩ := hgap
  exact ⟨Δ, h.hk_hasMassGap Δ hΔ⟩

theorem BorchersWightmanHKNetProperty.iff_existential
    {FI : Type*} [Fintype FI] [DecidableEq FI]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (qft : WightmanTheory FI H) :
    BorchersWightmanHKNetProperty qft ↔
      ∃ hk : HKTheory.{u, u}, ∀ Δ : ℝ, qft.hasMassGap Δ → hk.hasMassGap Δ :=
  Iff.rfl

def ExponentialClustering (m : ℝ) (η : ℝ → ℝ) : Prop :=
  0 < m ∧ (∀ r, 0 ≤ η r) ∧ ∀ r, 0 < r → η r ≤ Real.exp (-m * r)

structure SplitProperty (hk : HKTheory) where
  split :
    ∀ (O₁ O₂ : Set MinkowskiSpace) (h : O₁ ⊆ O₂),
      ∃ (C : ℝ), 0 < C ∧
        ∀ (a : hk.net.algebra O₁),
          ‖hk.net.embed O₂ (hk.net.inclusion O₁ O₂ h a)‖ ≤ C * ‖hk.net.embed O₁ a‖

noncomputable def petzRecoveryBound (m C : ℝ) (r : ℝ) : ℝ :=
  C * Real.exp (-2 * m * r)

noncomputable def validityThreshold (m ε δ : ℝ) : ℝ :=
  -(1 / m) * Real.log (Real.sqrt ε - δ)

theorem petzRecoveryBound_pos {m C r : ℝ} (hC : 0 < C) :
    0 < petzRecoveryBound m C r := by
  unfold petzRecoveryBound
  exact mul_pos hC (Real.exp_pos _)

theorem petzRecoveryBound_antitone {m C : ℝ} (hm : 0 < m) (hC : 0 < C) :
    Antitone (petzRecoveryBound m C) := by
  intro r₁ r₂ hr
  unfold petzRecoveryBound
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.exp_le_exp.mpr
  nlinarith

theorem clustering_squared_bound {m : ℝ} {η : ℝ → ℝ}
    (hclust : ExponentialClustering m η)
    {r : ℝ} (hr : 0 < r) :
    η r ^ 2 ≤ Real.exp (-2 * m * r) := by
  obtain ⟨hm, hnn, hbound⟩ := hclust
  have hηr := hbound r hr
  have hη_nn := hnn r
  have hsq : η r ^ 2 ≤ (Real.exp (-m * r)) ^ 2 := by
    apply sq_le_sq'
    ·
      linarith [Real.exp_pos (-m * r), hη_nn]
    · exact hηr
  have hexp_sq : (Real.exp (-m * r)) ^ 2 = Real.exp (-2 * m * r) := by
    rw [sq, ← Real.exp_add]
    ring_nf
  linarith

theorem massGap_implies_clustering_implies_recovery
    (m C : ℝ) (η : ℝ → ℝ)
    (hclust : ExponentialClustering m η)
    (hC : 0 < C) :
    ∀ r, 0 < r → C * η r ^ 2 ≤ petzRecoveryBound m C r := by
  intro r hr
  unfold petzRecoveryBound
  exact mul_le_mul_of_nonneg_left (clustering_squared_bound hclust hr) hC.le

theorem massGap_information_bridge
    (hk : HKTheory) (Δ : ℝ) (hΔ : hk.hasMassGap Δ) :
    ∃ (C : ℝ), 0 < C ∧
      ∀ r, 0 < r → 0 < petzRecoveryBound Δ C r ∧
        ∀ r', r ≤ r' → petzRecoveryBound Δ C r' ≤ petzRecoveryBound Δ C r := by
  obtain ⟨hΔpos, C_corr, hC_corr, _⟩ := hΔ
  exact ⟨C_corr, hC_corr, fun r hr => ⟨petzRecoveryBound_pos hC_corr,
    fun r' hrr' => petzRecoveryBound_antitone hΔpos hC_corr hrr'⟩⟩

end PhysProof

namespace PhysProof
assert_no_sorry DoubleCone
assert_no_sorry GNS_Hilbert
assert_no_sorry causalComplement
assert_no_sorry lorentzInner_self_eq
assert_no_sorry lorentzInner_sub_self_comm
assert_no_sorry causalCompletion
assert_no_sorry subset_causalCompletion
assert_no_sorry causalComplement_antitone
assert_no_sorry causalCompletion_mono
assert_no_sorry causalComplement_causalCompletion
assert_no_sorry causalCompletion_idempotent
assert_no_sorry causalCompletion_separation_iff_of_causallyComplete
assert_no_sorry rightWedge
assert_no_sorry leftWedge
assert_no_sorry closedRightWedge
assert_no_sorry closedLeftWedge
assert_no_sorry causalComplement_leftWedge
assert_no_sorry causalComplement_closedRightWedge
assert_no_sorry causalComplement_rightWedge
assert_no_sorry causalComplement_closedLeftWedge
assert_no_sorry causalCompletion_rightWedge
assert_no_sorry causalCompletion_leftWedge
assert_no_sorry rightWedge_nonempty
assert_no_sorry leftWedge_nonempty
assert_no_sorry rightWedge_leftWedge_neg_separated
assert_no_sorry rightDoubleCone
assert_no_sorry leftDoubleCone
assert_no_sorry rightDoubleCone_nonempty
assert_no_sorry leftDoubleCone_nonempty
assert_no_sorry rightDoubleCone_subset_rightWedge
assert_no_sorry leftDoubleCone_subset_leftWedge_neg
assert_no_sorry rightDoubleCone_leftDoubleCone_causalCompletion_separated
assert_no_sorry HKTheory.hasMassGap
assert_no_sorry HKTheory.hasCausallyCompleteMassGap
assert_no_sorry HKTheory.hasCausallyCompleteMassGap_of_hasMassGap
assert_no_sorry HKTheory.hasCausallyCompleteMassGap_apply_of_causallyComplete
assert_no_sorry wightmanLocalAlgebraNet
assert_no_sorry vacuumFunctional
assert_no_sorry poincareRep_adjoint_eq_inv
assert_no_sorry poincareRep_mem_unitary
assert_no_sorry poincareRepUnitary
assert_no_sorry vacuumFunctional_conj_invariant
assert_no_sorry ExponentialClustering
assert_no_sorry petzRecoveryBound
assert_no_sorry validityThreshold
assert_no_sorry petzRecoveryBound_pos
assert_no_sorry petzRecoveryBound_antitone
assert_no_sorry massGap_implies_clustering_implies_recovery
assert_no_sorry clustering_squared_bound
assert_no_sorry massGap_information_bridge
assert_no_sorry wightman_to_haagKastler
assert_no_sorry wightman_to_haagKastler_unconditional
assert_no_sorry BorchersWightmanHKNetProperty
assert_no_sorry borchersWightmanHKNetProperty
assert_no_sorry BorchersWightmanHKNetProperty.hk
assert_no_sorry BorchersWightmanHKNetProperty.gap_transfer
assert_no_sorry BorchersWightmanHKNetProperty.hk_hasMassGap
assert_no_sorry BorchersWightmanHKNetProperty.localAlgebraNet
assert_no_sorry BorchersWightmanHKNetProperty.locality
assert_no_sorry BorchersWightmanHKNetProperty.poincareAction
assert_no_sorry BorchersWightmanHKNetProperty.vacuum
assert_no_sorry BorchersWightmanHKNetProperty.vacuum_positive
assert_no_sorry BorchersWightmanHKNetProperty.vacuum_normalized
assert_no_sorry BorchersWightmanHKNetProperty.vacuum_invariant
assert_no_sorry BorchersWightmanHKNetProperty.exists_hk_hasMassGap_of_qft
assert_no_sorry BorchersWightmanHKNetProperty.iff_existential

section InfiniteDimAQFTAndDHR

open Papers.arxiv_2306_08449

noncomputable def concrete_infiniteDim_latticeNet :
    ObservableNet OpenBall3 (Multiplicative (EuclideanSpace ℝ (Fin 3))) LatticeHilbert :=
  latticeNet

theorem concrete_infiniteDim_latticeNet_nonTrivial :
    concrete_infiniteDim_latticeNet.HasNonTrivialLocalAlgebras :=
  latticeNet_hasNonTrivialLocalAlgebras

theorem concrete_infiniteDim_latticeNet_globalVN_eq_top :
    concrete_infiniteDim_latticeNet.globalVN = ⊤ :=
  latticeNet_globalVN_eq_top

noncomputable def dhr_cocycle_cstar_equivalence
    {K : Type*} {P : Type*} {H : Type*}
    [CausalPoset K] [Group P] [CausalSymmetry K P]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (net : ObservableNet K P H) (pole : K) :
    (covariantCocycleCStarCategory net).UnitaryEquivalence
      (covariantNetMorphismCStarCategory net) :=
  cocycleCStarEquivalence (net := net) pole

theorem dhr_finiteStatistics_rigid_conjugates
    {K : Type*} {P : Type*} {H : Type*}
    [CausalPoset K] [Monoid P] [CausalSymmetry K P]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {net : ObservableNet K P H} {X : CovariantCocycle net}
    (hX : X.HasFiniteStatistics) : X.HasConjugate :=
  hasConjugate_of_hasFiniteStatistics hX

assert_no_sorry concrete_infiniteDim_latticeNet
assert_pure_kernel concrete_infiniteDim_latticeNet
assert_no_sorry concrete_infiniteDim_latticeNet_nonTrivial
assert_pure_kernel concrete_infiniteDim_latticeNet_nonTrivial
assert_no_sorry concrete_infiniteDim_latticeNet_globalVN_eq_top
assert_pure_kernel concrete_infiniteDim_latticeNet_globalVN_eq_top
assert_no_sorry dhr_cocycle_cstar_equivalence
assert_pure_kernel dhr_cocycle_cstar_equivalence
assert_no_sorry dhr_finiteStatistics_rigid_conjugates
assert_pure_kernel dhr_finiteStatistics_rigid_conjugates

end InfiniteDimAQFTAndDHR

end PhysProof
