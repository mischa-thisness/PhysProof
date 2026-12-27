import PhysProof.Foundations.Pregeometry.SpinfoamGluing
import PhysProof.Foundations.Pregeometry.SpinNetworkFunction
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Spinfoam Boundary — Combinatorial 2-complexes with collared boundaries induce spin networks, with biconditional edge/boundary intertwiners, gauge invariance, and unitary dual, tensor, and full oriented boundaries. -/

open scoped BigOperators

namespace PhysProof.Pregeometry.SpinfoamBoundary

open PhysProof.Pregeometry
open PhysProof.Pregeometry.SpinNetworkFunction

def dualRep {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* Matrix (Fin n) (Fin n) ℂ) : G →* Matrix (Fin n) (Fin n) ℂ where
  toFun g := (ρ g⁻¹).transpose
  map_one' := by simp
  map_mul' g h := by
    change (ρ (g * h)⁻¹).transpose = (ρ g⁻¹).transpose * (ρ h⁻¹).transpose
    rw [mul_inv_rev, map_mul, Matrix.transpose_mul]

theorem dualRep_apply {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* Matrix (Fin n) (Fin n) ℂ) (g : G) (i j : Fin n) :
    dualRep ρ g i j = ρ g⁻¹ j i :=
  rfl

theorem dualRep_inv_apply {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* Matrix (Fin n) (Fin n) ℂ) (g : G) (i j : Fin n) :
    dualRep ρ g⁻¹ i j = ρ g j i := by
  simp [dualRep]

theorem dualRep_dualRep {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* Matrix (Fin n) (Fin n) ℂ) :
    dualRep (dualRep ρ) = ρ := by
  ext g i j
  simp [dualRep]

private lemma rep_cast_apply {G : Type*} [Group G] {F : Type*} (d : F → ℕ)
    (ρ : ∀ f, G →* Matrix (Fin (d f)) (Fin (d f)) ℂ) {f₁ f₂ : F} (h : f₁ = f₂)
    (g : G) (i j : Fin (d f₁)) :
    ρ f₂ g (Fin.cast (congrArg d h) i) (Fin.cast (congrArg d h) j) = ρ f₁ g i j := by
  subst h
  rfl

private lemma unitary_dualRep_apply {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* Matrix (Fin n) (Fin n) ℂ)
    (hU : ∀ g, ρ g ∈ Matrix.unitaryGroup (Fin n) ℂ) (g : G) (i j : Fin n) :
    dualRep ρ g i j = star (ρ g i j) := by
  have h1 : Matrix.conjTranspose (ρ g) * ρ g = 1 := (Matrix.mem_unitaryGroup_iff').mp (hU g)
  have h2 : ρ g⁻¹ = Matrix.conjTranspose (ρ g) := by
    calc
      ρ g⁻¹ = (1 : Matrix (Fin n) (Fin n) ℂ) * ρ g⁻¹ := (one_mul _).symm
      _ = (Matrix.conjTranspose (ρ g) * ρ g) * ρ g⁻¹ := by rw [h1]
      _ = Matrix.conjTranspose (ρ g) * (ρ g * ρ g⁻¹) := Matrix.mul_assoc _ _ _
      _ = Matrix.conjTranspose (ρ g) * 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      _ = Matrix.conjTranspose (ρ g) := Matrix.mul_one _
  change (ρ g⁻¹) j i = star (ρ g i j)
  rw [h2, Matrix.conjTranspose_apply]

private lemma mul4_rearr (a b c d : ℂ) : (a * b) * (c * d) = (a * d) * (c * b) := by ring

private lemma fin_val_congr {ι : Type*} {d : ι → ℕ} (a : ∀ i, Fin (d i))
    {i j : ι} (h : i = j) : (a i).val = (a j).val := by
  subst h
  rfl

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure SpinNetworkData (G : Type*) [Group G] where
  Vertex : Type
  Edge : Type
  [finV : Fintype Vertex]
  [decV : DecidableEq Vertex]
  [finE : Fintype Edge]
  [decE : DecidableEq Edge]
  src : Edge → Vertex
  tgt : Edge → Vertex
  dim : Edge → ℕ
  rep : ∀ e, G →* Matrix (Fin (dim e)) (Fin (dim e)) ℂ
  intertwiner : ∀ v, VertexTensor src tgt dim v
  isIntertwiner : ∀ v, IsIntertwiner src tgt dim rep v (intertwiner v)

attribute [instance] SpinNetworkData.finV SpinNetworkData.decV
  SpinNetworkData.finE SpinNetworkData.decE

namespace SpinNetworkData

variable {G : Type*} [Group G]

def eval (Ψ : SpinNetworkData G) (h : Ψ.Edge → G) : ℂ :=
  spinNetworkFunction Ψ.src Ψ.tgt Ψ.dim Ψ.rep Ψ.intertwiner h

theorem eval_gaugeTransform (Ψ : SpinNetworkData G) (g : Ψ.Vertex → G) (h : Ψ.Edge → G) :
    Ψ.eval (gaugeTransform Ψ.src Ψ.tgt g h) = Ψ.eval h :=
  spinNetworkFunction_gaugeTransform Ψ.src Ψ.tgt Ψ.dim Ψ.rep Ψ.intertwiner Ψ.isIntertwiner g h

private theorem dual_isIntertwiner (Ψ : SpinNetworkData G)
    (hU : ∀ e g, Ψ.rep e g ∈ Matrix.unitaryGroup (Fin (Ψ.dim e)) ℂ) (v : Ψ.Vertex) :
    IsIntertwiner Ψ.src Ψ.tgt Ψ.dim (fun e => dualRep (Ψ.rep e)) v
      (fun a b => star (Ψ.intertwiner v a b)) := by
  intro g a' b'
  dsimp only
  rw [← Ψ.isIntertwiner v g a' b', star_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [star_mul', star_mul', star_prod, star_prod]
  have h1 :
      (∏ e : {e : Ψ.Edge // Ψ.src e = v}, dualRep (Ψ.rep e) g (a e) (a' e)) =
        ∏ e : {e : Ψ.Edge // Ψ.src e = v}, star (Ψ.rep e g (a e) (a' e)) :=
    Finset.prod_congr rfl fun e _ => unitary_dualRep_apply (Ψ.rep e) (hU e) g (a e) (a' e)
  have h2 :
      (∏ e : {e : Ψ.Edge // Ψ.tgt e = v}, dualRep (Ψ.rep e) g⁻¹ (b' e) (b e)) =
        ∏ e : {e : Ψ.Edge // Ψ.tgt e = v}, star (Ψ.rep e g⁻¹ (b' e) (b e)) :=
    Finset.prod_congr rfl fun e _ => unitary_dualRep_apply (Ψ.rep e) (hU e) g⁻¹ (b' e) (b e)
  rw [h1, h2]

def dual (Ψ : SpinNetworkData G)
    (hU : ∀ e g, Ψ.rep e g ∈ Matrix.unitaryGroup (Fin (Ψ.dim e)) ℂ) :
    SpinNetworkData G where
  Vertex := Ψ.Vertex
  Edge := Ψ.Edge
  src := Ψ.src
  tgt := Ψ.tgt
  dim := Ψ.dim
  rep e := dualRep (Ψ.rep e)
  intertwiner v a b := star (Ψ.intertwiner v a b)
  isIntertwiner := Ψ.dual_isIntertwiner hU

theorem dual_eval (Ψ : SpinNetworkData G)
    (hU : ∀ e g, Ψ.rep e g ∈ Matrix.unitaryGroup (Fin (Ψ.dim e)) ℂ) (h : Ψ.Edge → G) :
    (Ψ.dual hU).eval h = star (Ψ.eval h) := by
  unfold eval spinNetworkFunction dual
  simp only [star_sum, star_mul', star_prod]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h1 : (∏ e : Ψ.Edge, dualRep (Ψ.rep e) (h e) (a e) (b e)) =
      ∏ e : Ψ.Edge, star (Ψ.rep e (h e) (a e) (b e)) :=
    Finset.prod_congr rfl fun e _ => unitary_dualRep_apply (Ψ.rep e) (hU e) (h e) (a e) (b e)
  rw [h1, mul_comm]

private def tensorOutEquivLeft (Ψ₁ Ψ₂ : SpinNetworkData G) (v : Ψ₁.Vertex) :
    {e : Ψ₁.Edge ⊕ Ψ₂.Edge // Sum.map Ψ₁.src Ψ₂.src e = Sum.inl v} ≃
      {e : Ψ₁.Edge // Ψ₁.src e = v} where
  toFun
    | ⟨Sum.inl e, h⟩ => ⟨e, Sum.inl.inj h⟩
    | ⟨Sum.inr _, h⟩ => absurd h (by simp)
  invFun e := ⟨Sum.inl e.1, congrArg Sum.inl e.2⟩
  left_inv
    | ⟨Sum.inl _, _⟩ => rfl
    | ⟨Sum.inr _, h⟩ => absurd h (by simp)
  right_inv _ := rfl

private def tensorInEquivLeft (Ψ₁ Ψ₂ : SpinNetworkData G) (v : Ψ₁.Vertex) :
    {e : Ψ₁.Edge ⊕ Ψ₂.Edge // Sum.map Ψ₁.tgt Ψ₂.tgt e = Sum.inl v} ≃
      {e : Ψ₁.Edge // Ψ₁.tgt e = v} where
  toFun
    | ⟨Sum.inl e, h⟩ => ⟨e, Sum.inl.inj h⟩
    | ⟨Sum.inr _, h⟩ => absurd h (by simp)
  invFun e := ⟨Sum.inl e.1, congrArg Sum.inl e.2⟩
  left_inv
    | ⟨Sum.inl _, _⟩ => rfl
    | ⟨Sum.inr _, h⟩ => absurd h (by simp)
  right_inv _ := rfl

private def tensorOutEquivRight (Ψ₁ Ψ₂ : SpinNetworkData G) (v : Ψ₂.Vertex) :
    {e : Ψ₁.Edge ⊕ Ψ₂.Edge // Sum.map Ψ₁.src Ψ₂.src e = Sum.inr v} ≃
      {e : Ψ₂.Edge // Ψ₂.src e = v} where
  toFun
    | ⟨Sum.inr e, h⟩ => ⟨e, Sum.inr.inj h⟩
    | ⟨Sum.inl _, h⟩ => absurd h (by simp)
  invFun e := ⟨Sum.inr e.1, congrArg Sum.inr e.2⟩
  left_inv
    | ⟨Sum.inr _, _⟩ => rfl
    | ⟨Sum.inl _, h⟩ => absurd h (by simp)
  right_inv _ := rfl

private def tensorInEquivRight (Ψ₁ Ψ₂ : SpinNetworkData G) (v : Ψ₂.Vertex) :
    {e : Ψ₁.Edge ⊕ Ψ₂.Edge // Sum.map Ψ₁.tgt Ψ₂.tgt e = Sum.inr v} ≃
      {e : Ψ₂.Edge // Ψ₂.tgt e = v} where
  toFun
    | ⟨Sum.inr e, h⟩ => ⟨e, Sum.inr.inj h⟩
    | ⟨Sum.inl _, h⟩ => absurd h (by simp)
  invFun e := ⟨Sum.inr e.1, congrArg Sum.inr e.2⟩
  left_inv
    | ⟨Sum.inr _, _⟩ => rfl
    | ⟨Sum.inl _, h⟩ => absurd h (by simp)
  right_inv _ := rfl

private def tensorOutIndexEquivLeft (Ψ₁ Ψ₂ : SpinNetworkData G) (v : Ψ₁.Vertex) :
    OutIndex (Sum.map Ψ₁.src Ψ₂.src) (Sum.elim Ψ₁.dim Ψ₂.dim) (Sum.inl v) ≃
      OutIndex Ψ₁.src Ψ₁.dim v where
  toFun a e := a ⟨Sum.inl e.1, congrArg Sum.inl e.2⟩
  invFun a
    | ⟨Sum.inl e, h⟩ => a ⟨e, Sum.inl.inj h⟩
    | ⟨Sum.inr _, h⟩ => absurd h (by simp)
  left_inv a := by
    funext e
    rcases e with ⟨e | e, h⟩
    · rfl
    · exact absurd h (by simp)
  right_inv _ := rfl

private def tensorInIndexEquivLeft (Ψ₁ Ψ₂ : SpinNetworkData G) (v : Ψ₁.Vertex) :
    InIndex (Sum.map Ψ₁.tgt Ψ₂.tgt) (Sum.elim Ψ₁.dim Ψ₂.dim) (Sum.inl v) ≃
      InIndex Ψ₁.tgt Ψ₁.dim v where
  toFun b e := b ⟨Sum.inl e.1, congrArg Sum.inl e.2⟩
  invFun b
    | ⟨Sum.inl e, h⟩ => b ⟨e, Sum.inl.inj h⟩
    | ⟨Sum.inr _, h⟩ => absurd h (by simp)
  left_inv b := by
    funext e
    rcases e with ⟨e | e, h⟩
    · rfl
    · exact absurd h (by simp)
  right_inv _ := rfl

private def tensorOutIndexEquivRight (Ψ₁ Ψ₂ : SpinNetworkData G) (v : Ψ₂.Vertex) :
    OutIndex (Sum.map Ψ₁.src Ψ₂.src) (Sum.elim Ψ₁.dim Ψ₂.dim) (Sum.inr v) ≃
      OutIndex Ψ₂.src Ψ₂.dim v where
  toFun a e := a ⟨Sum.inr e.1, congrArg Sum.inr e.2⟩
  invFun a
    | ⟨Sum.inr e, h⟩ => a ⟨e, Sum.inr.inj h⟩
    | ⟨Sum.inl _, h⟩ => absurd h (by simp)
  left_inv a := by
    funext e
    rcases e with ⟨e | e, h⟩
    · exact absurd h (by simp)
    · rfl
  right_inv _ := rfl

private def tensorInIndexEquivRight (Ψ₁ Ψ₂ : SpinNetworkData G) (v : Ψ₂.Vertex) :
    InIndex (Sum.map Ψ₁.tgt Ψ₂.tgt) (Sum.elim Ψ₁.dim Ψ₂.dim) (Sum.inr v) ≃
      InIndex Ψ₂.tgt Ψ₂.dim v where
  toFun b e := b ⟨Sum.inr e.1, congrArg Sum.inr e.2⟩
  invFun b
    | ⟨Sum.inr e, h⟩ => b ⟨e, Sum.inr.inj h⟩
    | ⟨Sum.inl _, h⟩ => absurd h (by simp)
  left_inv b := by
    funext e
    rcases e with ⟨e | e, h⟩
    · exact absurd h (by simp)
    · rfl
  right_inv _ := rfl

private def tensorRep (Ψ₁ Ψ₂ : SpinNetworkData G) :
    ∀ e : Ψ₁.Edge ⊕ Ψ₂.Edge,
      G →* Matrix (Fin (Sum.elim Ψ₁.dim Ψ₂.dim e)) (Fin (Sum.elim Ψ₁.dim Ψ₂.dim e)) ℂ
  | Sum.inl e => Ψ₁.rep e
  | Sum.inr e => Ψ₂.rep e

def tensor (Ψ₁ Ψ₂ : SpinNetworkData G) : SpinNetworkData G where
  Vertex := Ψ₁.Vertex ⊕ Ψ₂.Vertex
  Edge := Ψ₁.Edge ⊕ Ψ₂.Edge
  src := Sum.map Ψ₁.src Ψ₂.src
  tgt := Sum.map Ψ₁.tgt Ψ₂.tgt
  dim := Sum.elim Ψ₁.dim Ψ₂.dim
  rep := tensorRep Ψ₁ Ψ₂
  intertwiner
    | Sum.inl v => fun a b =>
        Ψ₁.intertwiner v (tensorOutIndexEquivLeft Ψ₁ Ψ₂ v a) (tensorInIndexEquivLeft Ψ₁ Ψ₂ v b)
    | Sum.inr v => fun a b =>
        Ψ₂.intertwiner v (tensorOutIndexEquivRight Ψ₁ Ψ₂ v a) (tensorInIndexEquivRight Ψ₁ Ψ₂ v b)
  isIntertwiner v g a' b' := by
    cases v with
    | inl v =>
      refine (Fintype.sum_equiv (tensorOutIndexEquivLeft Ψ₁ Ψ₂ v) _
        (fun a => ∑ b : InIndex Ψ₁.tgt Ψ₁.dim v,
          (∏ e : {e : Ψ₁.Edge // Ψ₁.src e = v},
              Ψ₁.rep e g (a e) (tensorOutIndexEquivLeft Ψ₁ Ψ₂ v a' e)) *
            (∏ e : {e : Ψ₁.Edge // Ψ₁.tgt e = v},
              Ψ₁.rep e g⁻¹ (tensorInIndexEquivLeft Ψ₁ Ψ₂ v b' e) (b e)) *
            Ψ₁.intertwiner v a b) ?_).trans
        (Ψ₁.isIntertwiner v g (tensorOutIndexEquivLeft Ψ₁ Ψ₂ v a')
          (tensorInIndexEquivLeft Ψ₁ Ψ₂ v b'))
      intro a
      refine Fintype.sum_equiv (tensorInIndexEquivLeft Ψ₁ Ψ₂ v) _ _ fun b => ?_
      have h1 :
          (∏ e : {e : Ψ₁.Edge ⊕ Ψ₂.Edge // Sum.map Ψ₁.src Ψ₂.src e = Sum.inl v},
              tensorRep Ψ₁ Ψ₂ e.1 g (a e) (a' e)) =
          ∏ e : {e : Ψ₁.Edge // Ψ₁.src e = v},
              Ψ₁.rep e g (tensorOutIndexEquivLeft Ψ₁ Ψ₂ v a e)
                (tensorOutIndexEquivLeft Ψ₁ Ψ₂ v a' e) := by
        refine Fintype.prod_equiv (tensorOutEquivLeft Ψ₁ Ψ₂ v) _ _ ?_
        rintro ⟨e | e, he⟩
        · rfl
        · exact absurd he (by simp)
      have h2 :
          (∏ e : {e : Ψ₁.Edge ⊕ Ψ₂.Edge // Sum.map Ψ₁.tgt Ψ₂.tgt e = Sum.inl v},
              tensorRep Ψ₁ Ψ₂ e.1 g⁻¹ (b' e) (b e)) =
          ∏ e : {e : Ψ₁.Edge // Ψ₁.tgt e = v},
              Ψ₁.rep e g⁻¹ (tensorInIndexEquivLeft Ψ₁ Ψ₂ v b' e)
                (tensorInIndexEquivLeft Ψ₁ Ψ₂ v b e) := by
        refine Fintype.prod_equiv (tensorInEquivLeft Ψ₁ Ψ₂ v) _ _ ?_
        rintro ⟨e | e, he⟩
        · rfl
        · exact absurd he (by simp)
      rw [h1, h2]
    | inr v =>
      refine (Fintype.sum_equiv (tensorOutIndexEquivRight Ψ₁ Ψ₂ v) _
        (fun a => ∑ b : InIndex Ψ₂.tgt Ψ₂.dim v,
          (∏ e : {e : Ψ₂.Edge // Ψ₂.src e = v},
              Ψ₂.rep e g (a e) (tensorOutIndexEquivRight Ψ₁ Ψ₂ v a' e)) *
            (∏ e : {e : Ψ₂.Edge // Ψ₂.tgt e = v},
              Ψ₂.rep e g⁻¹ (tensorInIndexEquivRight Ψ₁ Ψ₂ v b' e) (b e)) *
            Ψ₂.intertwiner v a b) ?_).trans
        (Ψ₂.isIntertwiner v g (tensorOutIndexEquivRight Ψ₁ Ψ₂ v a')
          (tensorInIndexEquivRight Ψ₁ Ψ₂ v b'))
      intro a
      refine Fintype.sum_equiv (tensorInIndexEquivRight Ψ₁ Ψ₂ v) _ _ fun b => ?_
      have h1 :
          (∏ e : {e : Ψ₁.Edge ⊕ Ψ₂.Edge // Sum.map Ψ₁.src Ψ₂.src e = Sum.inr v},
              tensorRep Ψ₁ Ψ₂ e.1 g (a e) (a' e)) =
          ∏ e : {e : Ψ₂.Edge // Ψ₂.src e = v},
              Ψ₂.rep e g (tensorOutIndexEquivRight Ψ₁ Ψ₂ v a e)
                (tensorOutIndexEquivRight Ψ₁ Ψ₂ v a' e) := by
        refine Fintype.prod_equiv (tensorOutEquivRight Ψ₁ Ψ₂ v) _ _ ?_
        rintro ⟨e | e, he⟩
        · exact absurd he (by simp)
        · rfl
      have h2 :
          (∏ e : {e : Ψ₁.Edge ⊕ Ψ₂.Edge // Sum.map Ψ₁.tgt Ψ₂.tgt e = Sum.inr v},
              tensorRep Ψ₁ Ψ₂ e.1 g⁻¹ (b' e) (b e)) =
          ∏ e : {e : Ψ₂.Edge // Ψ₂.tgt e = v},
              Ψ₂.rep e g⁻¹ (tensorInIndexEquivRight Ψ₁ Ψ₂ v b' e)
                (tensorInIndexEquivRight Ψ₁ Ψ₂ v b e) := by
        refine Fintype.prod_equiv (tensorInEquivRight Ψ₁ Ψ₂ v) _ _ ?_
        rintro ⟨e | e, he⟩
        · exact absurd he (by simp)
        · rfl
      rw [h1, h2]

theorem tensor_eval (Ψ₁ Ψ₂ : SpinNetworkData G) (h₁ : Ψ₁.Edge → G) (h₂ : Ψ₂.Edge → G) :
    (Ψ₁.tensor Ψ₂).eval (Sum.elim h₁ h₂) = Ψ₁.eval h₁ * Ψ₂.eval h₂ := by
  let splitIdx :
      (∀ e : Ψ₁.Edge ⊕ Ψ₂.Edge, Fin (Sum.elim Ψ₁.dim Ψ₂.dim e)) ≃
        (∀ e : Ψ₁.Edge, Fin (Ψ₁.dim e)) × (∀ e : Ψ₂.Edge, Fin (Ψ₂.dim e)) :=
    { toFun := fun a => (fun e => a (Sum.inl e), fun e => a (Sum.inr e))
      invFun := fun p e => match e with | Sum.inl e => p.1 e | Sum.inr e => p.2 e
      left_inv := fun a => by funext e; cases e <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  calc
    (Ψ₁.tensor Ψ₂).eval (Sum.elim h₁ h₂)
      = ∑ pa : (∀ e : Ψ₁.Edge, Fin (Ψ₁.dim e)) × (∀ e : Ψ₂.Edge, Fin (Ψ₂.dim e)),
        ∑ pb : (∀ e : Ψ₁.Edge, Fin (Ψ₁.dim e)) × (∀ e : Ψ₂.Edge, Fin (Ψ₂.dim e)),
          ((∏ e : Ψ₁.Edge, Ψ₁.rep e (h₁ e) (pa.1 e) (pb.1 e)) *
            ∏ v : Ψ₁.Vertex, Ψ₁.intertwiner v (fun e => pa.1 e) (fun e => pb.1 e)) *
          ((∏ e : Ψ₂.Edge, Ψ₂.rep e (h₂ e) (pa.2 e) (pb.2 e)) *
            ∏ v : Ψ₂.Vertex, Ψ₂.intertwiner v (fun e => pa.2 e) (fun e => pb.2 e)) := by
        unfold eval spinNetworkFunction tensor
        refine Fintype.sum_equiv splitIdx _ _ fun a => ?_
        refine Fintype.sum_equiv splitIdx _ _ fun b => ?_
        rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
        exact mul_mul_mul_comm _ _ _ _
    _ = Ψ₁.eval h₁ * Ψ₂.eval h₂ := by
        unfold eval spinNetworkFunction
        simp_rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm

end SpinNetworkData

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure SpinNetworkIso {G : Type*} [Group G] (Ψ₁ Ψ₂ : SpinNetworkData G) where
  eV : Ψ₁.Vertex ≃ Ψ₂.Vertex
  eE : Ψ₁.Edge ≃ Ψ₂.Edge
  map_src : ∀ e, Ψ₂.src (eE e) = eV (Ψ₁.src e)
  map_tgt : ∀ e, Ψ₂.tgt (eE e) = eV (Ψ₁.tgt e)
  map_dim : ∀ e, Ψ₂.dim (eE e) = Ψ₁.dim e
  map_rep : ∀ e g i j,
    Ψ₂.rep (eE e) g (Fin.cast (map_dim e).symm i) (Fin.cast (map_dim e).symm j) =
      Ψ₁.rep e g i j
  map_intertwiner : ∀ v (a : OutIndex Ψ₂.src Ψ₂.dim (eV v)) (b : InIndex Ψ₂.tgt Ψ₂.dim (eV v)),
    Ψ₂.intertwiner (eV v) a b =
      Ψ₁.intertwiner v
        (fun e => Fin.cast (map_dim e.1) (a ⟨eE e.1, (map_src e.1).trans (congrArg eV e.2)⟩))
        (fun e => Fin.cast (map_dim e.1) (b ⟨eE e.1, (map_tgt e.1).trans (congrArg eV e.2)⟩))

theorem SpinNetworkIso.eval_eq {G : Type*} [Group G] {Ψ₁ Ψ₂ : SpinNetworkData G}
    (φ : SpinNetworkIso Ψ₁ Ψ₂) (h : Ψ₂.Edge → G) :
    Ψ₂.eval h = Ψ₁.eval (fun e => h (φ.eE e)) := by
  let idxEquiv : (∀ e : Ψ₁.Edge, Fin (Ψ₁.dim e)) ≃ (∀ e : Ψ₂.Edge, Fin (Ψ₂.dim e)) :=
    { toFun := fun a e₂ =>
        Fin.cast (by rw [← φ.map_dim (φ.eE.symm e₂), φ.eE.apply_symm_apply])
          (a (φ.eE.symm e₂))
      invFun := fun a e₁ => Fin.cast (φ.map_dim e₁) (a (φ.eE e₁))
      left_inv := fun a => by
        funext e₁
        apply Fin.ext
        exact fin_val_congr a (φ.eE.symm_apply_apply e₁)
      right_inv := fun a => by
        funext e₂
        apply Fin.ext
        exact fin_val_congr a (φ.eE.apply_symm_apply e₂) }
  unfold SpinNetworkData.eval spinNetworkFunction
  refine (Fintype.sum_equiv idxEquiv _ _ fun a => ?_).symm
  refine (Fintype.sum_equiv idxEquiv _ _ fun b => ?_)
  have hrep :
      (∏ e₁ : Ψ₁.Edge, Ψ₁.rep e₁ (h (φ.eE e₁)) (a e₁) (b e₁)) =
      ∏ e₂ : Ψ₂.Edge, Ψ₂.rep e₂ (h e₂) (idxEquiv a e₂) (idxEquiv b e₂) := by
    refine Fintype.prod_equiv φ.eE _ _ fun e₁ => ?_
    have hidxA : idxEquiv a (φ.eE e₁) = Fin.cast (φ.map_dim e₁).symm (a e₁) := by
      apply Fin.ext
      exact fin_val_congr a (φ.eE.symm_apply_apply e₁)
    have hidxB : idxEquiv b (φ.eE e₁) = Fin.cast (φ.map_dim e₁).symm (b e₁) := by
      apply Fin.ext
      exact fin_val_congr b (φ.eE.symm_apply_apply e₁)
    rw [hidxA, hidxB, φ.map_rep]
  have hint :
      (∏ v₁ : Ψ₁.Vertex, Ψ₁.intertwiner v₁ (fun e => a e) (fun e => b e)) =
      ∏ v₂ : Ψ₂.Vertex, Ψ₂.intertwiner v₂ (fun e => idxEquiv a e) (fun e => idxEquiv b e) := by
    refine Fintype.prod_equiv φ.eV _ _ fun v₁ => ?_
    rw [φ.map_intertwiner]
    congr 1
    · funext e
      apply Fin.ext
      exact (fin_val_congr a (φ.eE.symm_apply_apply e.1)).symm
    · funext e
      apply Fin.ext
      exact (fin_val_congr b (φ.eE.symm_apply_apply e.1)).symm
  rw [hrep, hint]

private lemma spinNet_intertwiner_cast {G : Type*} [Group G] (Ψ : SpinNetworkData G)
    {v₁ v₂ : Ψ.Vertex} (hv : v₁ = v₂)
    (a₁ : OutIndex Ψ.src Ψ.dim v₁) (b₁ : InIndex Ψ.tgt Ψ.dim v₁)
    (a₂ : OutIndex Ψ.src Ψ.dim v₂) (b₂ : InIndex Ψ.tgt Ψ.dim v₂)
    (ha : ∀ e : {e : Ψ.Edge // Ψ.src e = v₁}, (a₁ e).val = (a₂ ⟨e.val, e.property.trans hv⟩).val)
    (hb : ∀ e : {e : Ψ.Edge // Ψ.tgt e = v₁}, (b₁ e).val = (b₂ ⟨e.val, e.property.trans hv⟩).val) :
    Ψ.intertwiner v₁ a₁ b₁ = Ψ.intertwiner v₂ a₂ b₂ := by
  subst hv
  congr 1
  · funext e
    exact Fin.ext (ha e)
  · funext e
    exact Fin.ext (hb e)

def SpinNetworkIso.symm {G : Type*} [Group G] {Ψ₁ Ψ₂ : SpinNetworkData G}
    (φ : SpinNetworkIso Ψ₁ Ψ₂) : SpinNetworkIso Ψ₂ Ψ₁ where
  eV := φ.eV.symm
  eE := φ.eE.symm
  map_src e := by
    have h := φ.map_src (φ.eE.symm e)
    rw [φ.eE.apply_symm_apply] at h
    rw [h, φ.eV.symm_apply_apply]
  map_tgt e := by
    have h := φ.map_tgt (φ.eE.symm e)
    rw [φ.eE.apply_symm_apply] at h
    rw [h, φ.eV.symm_apply_apply]
  map_dim e :=
    (φ.map_dim (φ.eE.symm e)).symm.trans (congrArg Ψ₂.dim (φ.eE.apply_symm_apply e))
  map_rep e g i j := by
    have he : φ.eE (φ.eE.symm e) = e := φ.eE.apply_symm_apply e
    have hr := φ.map_rep (φ.eE.symm e) g
      (Fin.cast ((φ.map_dim (φ.eE.symm e)).symm.trans (congrArg Ψ₂.dim he)).symm i)
      (Fin.cast ((φ.map_dim (φ.eE.symm e)).symm.trans (congrArg Ψ₂.dim he)).symm j)
    have hc := rep_cast_apply Ψ₂.dim Ψ₂.rep he g
      (Fin.cast (φ.map_dim (φ.eE.symm e)).symm
        (Fin.cast ((φ.map_dim (φ.eE.symm e)).symm.trans (congrArg Ψ₂.dim he)).symm i))
      (Fin.cast (φ.map_dim (φ.eE.symm e)).symm
        (Fin.cast ((φ.map_dim (φ.eE.symm e)).symm.trans (congrArg Ψ₂.dim he)).symm j))
    have hci : Fin.cast (congrArg Ψ₂.dim he)
        (Fin.cast (φ.map_dim (φ.eE.symm e)).symm
          (Fin.cast ((φ.map_dim (φ.eE.symm e)).symm.trans (congrArg Ψ₂.dim he)).symm i)) = i :=
      Fin.ext rfl
    have hcj : Fin.cast (congrArg Ψ₂.dim he)
        (Fin.cast (φ.map_dim (φ.eE.symm e)).symm
          (Fin.cast ((φ.map_dim (φ.eE.symm e)).symm.trans (congrArg Ψ₂.dim he)).symm j)) = j :=
      Fin.ext rfl
    rw [hci, hcj] at hc
    exact hr.symm.trans hc.symm
  map_intertwiner v a b := by
    have hv : φ.eV (φ.eV.symm v) = v := φ.eV.apply_symm_apply v
    let a₂ : OutIndex Ψ₂.src Ψ₂.dim (φ.eV (φ.eV.symm v)) := fun e =>
      Fin.cast ((φ.map_dim (φ.eE.symm e.val)).symm.trans (congrArg Ψ₂.dim (φ.eE.apply_symm_apply e.val)))
        (a ⟨φ.eE.symm e.val, by
          have h := φ.map_src (φ.eE.symm e.val)
          rw [φ.eE.apply_symm_apply] at h
          apply φ.eV.injective
          rw [← h, e.property]⟩)
    let b₂ : InIndex Ψ₂.tgt Ψ₂.dim (φ.eV (φ.eV.symm v)) := fun e =>
      Fin.cast ((φ.map_dim (φ.eE.symm e.val)).symm.trans (congrArg Ψ₂.dim (φ.eE.apply_symm_apply e.val)))
        (b ⟨φ.eE.symm e.val, by
          have h := φ.map_tgt (φ.eE.symm e.val)
          rw [φ.eE.apply_symm_apply] at h
          apply φ.eV.injective
          rw [← h, e.property]⟩)
    have h1 := φ.map_intertwiner (φ.eV.symm v) a₂ b₂
    have h2 : Ψ₁.intertwiner (φ.eV.symm v) a b =
        Ψ₁.intertwiner (φ.eV.symm v)
          (fun e => Fin.cast (φ.map_dim e.1)
            (a₂ ⟨φ.eE e.1, (φ.map_src e.1).trans (congrArg φ.eV e.2)⟩))
          (fun e => Fin.cast (φ.map_dim e.1)
            (b₂ ⟨φ.eE e.1, (φ.map_tgt e.1).trans (congrArg φ.eV e.2)⟩)) := by
      congr 1
      · funext e
        apply Fin.ext
        dsimp only [a₂, Fin.val_cast]
        exact (fin_val_congr a (Subtype.ext (φ.eE.symm_apply_apply e.val))).symm
      · funext e
        apply Fin.ext
        dsimp only [b₂, Fin.val_cast]
        exact (fin_val_congr b (Subtype.ext (φ.eE.symm_apply_apply e.val))).symm
    refine h2.trans (h1.symm.trans (spinNet_intertwiner_cast Ψ₂ hv a₂ b₂ _ _ ?_ ?_))
    · intro e
      rfl
    · intro e
      rfl

def SpinNetworkIso.trans {G : Type*} [Group G] {Ψ₁ Ψ₂ Ψ₃ : SpinNetworkData G}
    (φ₁ : SpinNetworkIso Ψ₁ Ψ₂) (φ₂ : SpinNetworkIso Ψ₂ Ψ₃) : SpinNetworkIso Ψ₁ Ψ₃ where
  eV := φ₁.eV.trans φ₂.eV
  eE := φ₁.eE.trans φ₂.eE
  map_src e := (φ₂.map_src (φ₁.eE e)).trans (congrArg φ₂.eV (φ₁.map_src e))
  map_tgt e := (φ₂.map_tgt (φ₁.eE e)).trans (congrArg φ₂.eV (φ₁.map_tgt e))
  map_dim e := (φ₂.map_dim (φ₁.eE e)).trans (φ₁.map_dim e)
  map_rep e g i j := by
    have h2 := φ₂.map_rep (φ₁.eE e) g (Fin.cast (φ₁.map_dim e).symm i) (Fin.cast (φ₁.map_dim e).symm j)
    have h1 := φ₁.map_rep e g i j
    have hci : Fin.cast (φ₂.map_dim (φ₁.eE e)).symm (Fin.cast (φ₁.map_dim e).symm i) =
        Fin.cast ((φ₂.map_dim (φ₁.eE e)).trans (φ₁.map_dim e)).symm i := Fin.ext rfl
    have hcj : Fin.cast (φ₂.map_dim (φ₁.eE e)).symm (Fin.cast (φ₁.map_dim e).symm j) =
        Fin.cast ((φ₂.map_dim (φ₁.eE e)).trans (φ₁.map_dim e)).symm j := Fin.ext rfl
    rw [hci, hcj] at h2
    exact h2.trans h1
  map_intertwiner v a b := by
    refine (φ₂.map_intertwiner (φ₁.eV v) a b).trans ((φ₁.map_intertwiner v _ _).trans ?_)
    congr 1

set_option genSizeOfSpec false in
inductive Orient : Type
  | incoming
  | outgoing
  deriving DecidableEq, Repr

def Orient.flip : Orient → Orient
  | .incoming => .outgoing
  | .outgoing => .incoming

theorem Orient.flip_flip (o : Orient) : o.flip.flip = o := by
  cases o <;> rfl

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure OrientedTwoComplex where
  Vertex : Type
  Edge : Type
  Face : Type
  [finV : Fintype Vertex]
  [decV : DecidableEq Vertex]
  [finE : Fintype Edge]
  [decE : DecidableEq Edge]
  [finF : Fintype Face]
  [decF : DecidableEq Face]
  edgeSrc : Edge → Vertex
  edgeTgt : Edge → Vertex
  faceLen : Face → ℕ
  faceLen_pos : ∀ f, 0 < faceLen f
  faceEdge : ∀ f, Fin (faceLen f) → Edge
  faceVert : ∀ f, Fin (faceLen f) → Vertex
  faceOrient : ∀ f, Fin (faceLen f) → Orient
  face_boundary_consistent : ∀ f (i : Fin (faceLen f)),
    let j : Fin (faceLen f) := ⟨(i.val + 1) % faceLen f, Nat.mod_lt _ (faceLen_pos f)⟩
    match faceOrient f i with
    | .incoming => edgeSrc (faceEdge f i) = faceVert f i ∧ edgeTgt (faceEdge f i) = faceVert f j
    | .outgoing => edgeTgt (faceEdge f i) = faceVert f i ∧ edgeSrc (faceEdge f i) = faceVert f j

attribute [instance] OrientedTwoComplex.finV OrientedTwoComplex.decV
  OrientedTwoComplex.finE OrientedTwoComplex.decE
  OrientedTwoComplex.finF OrientedTwoComplex.decF

namespace OrientedTwoComplex

abbrev FaceSide (K : OrientedTwoComplex) : Type := Σ f : K.Face, Fin (K.faceLen f)

def nextSide (K : OrientedTwoComplex) (s : K.FaceSide) : K.FaceSide :=
  ⟨s.1, ⟨(s.2.val + 1) % K.faceLen s.1, Nat.mod_lt _ (K.faceLen_pos s.1)⟩⟩

def prevSide (K : OrientedTwoComplex) (s : K.FaceSide) : K.FaceSide :=
  ⟨s.1, ⟨(s.2.val + (K.faceLen s.1 - 1)) % K.faceLen s.1, Nat.mod_lt _ (K.faceLen_pos s.1)⟩⟩

theorem nextSide_prevSide (K : OrientedTwoComplex) (s : K.FaceSide) :
    K.nextSide (K.prevSide s) = s := by
  rcases s with ⟨f, ⟨i, hi⟩⟩
  have hpos := K.faceLen_pos f
  refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
  change ((i + (K.faceLen f - 1)) % K.faceLen f + 1) % K.faceLen f = i
  have h1 : ((i + (K.faceLen f - 1)) % K.faceLen f + 1) % K.faceLen f =
      (i + (K.faceLen f - 1) + 1) % K.faceLen f := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  have h2 : i + (K.faceLen f - 1) + 1 = i + K.faceLen f := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

theorem prevSide_nextSide (K : OrientedTwoComplex) (s : K.FaceSide) :
    K.prevSide (K.nextSide s) = s := by
  rcases s with ⟨f, ⟨i, hi⟩⟩
  have hpos := K.faceLen_pos f
  refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
  change ((i + 1) % K.faceLen f + (K.faceLen f - 1)) % K.faceLen f = i
  have h1 : ((i + 1) % K.faceLen f + (K.faceLen f - 1)) % K.faceLen f =
      (i + 1 + (K.faceLen f - 1)) % K.faceLen f := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  have h2 : i + 1 + (K.faceLen f - 1) = i + K.faceLen f := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

def sideEdge (K : OrientedTwoComplex) (s : K.FaceSide) : K.Edge :=
  K.faceEdge s.1 s.2

def sideOrient (K : OrientedTwoComplex) (s : K.FaceSide) : Orient :=
  K.faceOrient s.1 s.2

def sideStartVert (K : OrientedTwoComplex) (s : K.FaceSide) : K.Vertex :=
  K.faceVert s.1 s.2

def sideEndVert (K : OrientedTwoComplex) (s : K.FaceSide) : K.Vertex :=
  K.faceVert s.1 (K.nextSide s).2

theorem sideEndVert_prevSide (K : OrientedTwoComplex) (s : K.FaceSide) :
    K.sideEndVert (K.prevSide s) = K.sideStartVert s := by
  unfold sideEndVert sideStartVert
  have h := K.nextSide_prevSide s
  have hi : (K.nextSide (K.prevSide s)).2 = s.2 := eq_of_heq (Sigma.ext_iff.mp h).2
  rw [hi]
  rfl

theorem sideStartVert_nextSide (K : OrientedTwoComplex) (s : K.FaceSide) :
    K.sideStartVert (K.nextSide s) = K.sideEndVert s :=
  rfl

theorem side_consistent_incoming (K : OrientedTwoComplex) (s : K.FaceSide)
    (ho : K.sideOrient s = .incoming) :
    K.edgeSrc (K.sideEdge s) = K.sideStartVert s ∧
      K.edgeTgt (K.sideEdge s) = K.sideEndVert s := by
  have h := K.face_boundary_consistent s.1 s.2
  change match K.sideOrient s with
    | .incoming => K.edgeSrc (K.sideEdge s) = K.sideStartVert s ∧
        K.edgeTgt (K.sideEdge s) = K.sideEndVert s
    | .outgoing => K.edgeTgt (K.sideEdge s) = K.sideStartVert s ∧
        K.edgeSrc (K.sideEdge s) = K.sideEndVert s at h
  rw [ho] at h
  exact h

theorem side_consistent_outgoing (K : OrientedTwoComplex) (s : K.FaceSide)
    (ho : K.sideOrient s = .outgoing) :
    K.edgeTgt (K.sideEdge s) = K.sideStartVert s ∧
      K.edgeSrc (K.sideEdge s) = K.sideEndVert s := by
  have h := K.face_boundary_consistent s.1 s.2
  change match K.sideOrient s with
    | .incoming => K.edgeSrc (K.sideEdge s) = K.sideStartVert s ∧
        K.edgeTgt (K.sideEdge s) = K.sideEndVert s
    | .outgoing => K.edgeTgt (K.sideEdge s) = K.sideStartVert s ∧
        K.edgeSrc (K.sideEdge s) = K.sideEndVert s at h
  rw [ho] at h
  exact h

theorem side_startVert_incident (K : OrientedTwoComplex) (s : K.FaceSide) :
    K.edgeSrc (K.sideEdge s) = K.sideStartVert s ∨
      K.edgeTgt (K.sideEdge s) = K.sideStartVert s := by
  cases ho : K.sideOrient s with
  | incoming => exact Or.inl (K.side_consistent_incoming s ho).1
  | outgoing => exact Or.inr (K.side_consistent_outgoing s ho).1

theorem side_endVert_incident (K : OrientedTwoComplex) (s : K.FaceSide) :
    K.edgeSrc (K.sideEdge s) = K.sideEndVert s ∨
      K.edgeTgt (K.sideEdge s) = K.sideEndVert s := by
  cases ho : K.sideOrient s with
  | incoming => exact Or.inr (K.side_consistent_incoming s ho).2
  | outgoing => exact Or.inl (K.side_consistent_outgoing s ho).2

abbrev OutSide (K : OrientedTwoComplex) (e : K.Edge) : Type :=
  {s : K.FaceSide // K.sideEdge s = e ∧ K.sideOrient s = .outgoing}

abbrev InSide (K : OrientedTwoComplex) (e : K.Edge) : Type :=
  {s : K.FaceSide // K.sideEdge s = e ∧ K.sideOrient s = .incoming}

def faceIncidenceCount (K : OrientedTwoComplex) (e : K.Edge) : ℕ :=
  (Finset.univ.filter (fun s : K.FaceSide => K.sideEdge s = e)).card

abbrev EdgeOutIndex (K : OrientedTwoComplex) (d : K.Face → ℕ) (e : K.Edge) : Type :=
  ∀ s : K.OutSide e, Fin (d s.1.1)

abbrev EdgeInIndex (K : OrientedTwoComplex) (d : K.Face → ℕ) (e : K.Edge) : Type :=
  ∀ s : K.InSide e, Fin (d s.1.1)

abbrev EdgeTensor (K : OrientedTwoComplex) (d : K.Face → ℕ) (e : K.Edge) : Type :=
  K.EdgeOutIndex d e → K.EdgeInIndex d e → ℂ

def IsEdgeIntertwiner {G : Type*} [Group G] (K : OrientedTwoComplex)
    (d : K.Face → ℕ) (ρ : ∀ f, G →* Matrix (Fin (d f)) (Fin (d f)) ℂ)
    (e : K.Edge) (ι : K.EdgeTensor d e) : Prop :=
  ∀ (g : G) (x' : K.EdgeOutIndex d e) (y' : K.EdgeInIndex d e),
    ∑ x : K.EdgeOutIndex d e, ∑ y : K.EdgeInIndex d e,
      (∏ s : K.OutSide e, ρ s.1.1 g (x s) (x' s)) *
        (∏ s : K.InSide e, ρ s.1.1 g⁻¹ (y' s) (y s)) * ι x y = ι x' y'

end OrientedTwoComplex

set_option genSizeOfSpec false in
inductive BdrySide : Type
  | source
  | target
  deriving DecidableEq, Repr

def BdrySide.matchOrient : BdrySide → Orient
  | .source => .incoming
  | .target => .outgoing

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure CollaredBoundary (K : OrientedTwoComplex) where
  isSourceEdge : K.Edge → Prop
  isTargetEdge : K.Edge → Prop
  isSourceVert : K.Vertex → Prop
  isTargetVert : K.Vertex → Prop
  [decSourceEdge : DecidablePred isSourceEdge]
  [decTargetEdge : DecidablePred isTargetEdge]
  [decSourceVert : DecidablePred isSourceVert]
  [decTargetVert : DecidablePred isTargetVert]
  edges_disjoint : ∀ e, ¬(isSourceEdge e ∧ isTargetEdge e)
  verts_disjoint : ∀ v, ¬(isSourceVert v ∧ isTargetVert v)
  source_edges_in_verts : ∀ e, isSourceEdge e →
    isSourceVert (K.edgeSrc e) ∧ isSourceVert (K.edgeTgt e)
  target_edges_in_verts : ∀ e, isTargetEdge e →
    isTargetVert (K.edgeSrc e) ∧ isTargetVert (K.edgeTgt e)
  free_unique_side : ∀ e, (isSourceEdge e ∨ isTargetEdge e) →
    ∃! s : K.FaceSide, K.sideEdge s = e
  source_unique_collar : ∀ v, isSourceVert v →
    ∃! e : K.Edge, ¬(isSourceEdge e ∨ isTargetEdge e) ∧
      (K.edgeSrc e = v ∨ K.edgeTgt e = v)
  target_unique_collar : ∀ v, isTargetVert v →
    ∃! e : K.Edge, ¬(isSourceEdge e ∨ isTargetEdge e) ∧
      (K.edgeSrc e = v ∨ K.edgeTgt e = v)
  source_collar_dir : ∀ v, isSourceVert v → ∀ e, ¬(isSourceEdge e ∨ isTargetEdge e) →
    (K.edgeSrc e = v ∨ K.edgeTgt e = v) → K.edgeSrc e = v ∧ K.edgeTgt e ≠ v
  target_collar_dir : ∀ v, isTargetVert v → ∀ e, ¬(isSourceEdge e ∨ isTargetEdge e) →
    (K.edgeSrc e = v ∨ K.edgeTgt e = v) → K.edgeTgt e = v ∧ K.edgeSrc e ≠ v
  free_side_neighbors_nonfree : ∀ s : K.FaceSide,
    (isSourceEdge (K.sideEdge s) ∨ isTargetEdge (K.sideEdge s)) →
    ¬(isSourceEdge (K.sideEdge (K.prevSide s)) ∨ isTargetEdge (K.sideEdge (K.prevSide s))) ∧
      ¬(isSourceEdge (K.sideEdge (K.nextSide s)) ∨ isTargetEdge (K.sideEdge (K.nextSide s)))
  collar_side_neighbor_free : ∀ v, (isSourceVert v ∨ isTargetVert v) →
    ∀ t : K.FaceSide, ¬(isSourceEdge (K.sideEdge t) ∨ isTargetEdge (K.sideEdge t)) →
      (K.sideStartVert t = v →
        (isSourceEdge (K.sideEdge (K.prevSide t)) ∨ isTargetEdge (K.sideEdge (K.prevSide t)))) ∧
      (K.sideEndVert t = v →
        (isSourceEdge (K.sideEdge (K.nextSide t)) ∨ isTargetEdge (K.sideEdge (K.nextSide t))))

attribute [instance] CollaredBoundary.decSourceEdge CollaredBoundary.decTargetEdge
  CollaredBoundary.decSourceVert CollaredBoundary.decTargetVert

namespace CollaredBoundary

variable {K : OrientedTwoComplex} (B : CollaredBoundary K)

def isFree (e : K.Edge) : Prop :=
  B.isSourceEdge e ∨ B.isTargetEdge e

instance : DecidablePred B.isFree := fun e =>
  inferInstanceAs (Decidable (B.isSourceEdge e ∨ B.isTargetEdge e))

def isSideEdge : BdrySide → K.Edge → Prop
  | .source => B.isSourceEdge
  | .target => B.isTargetEdge

def isSideVert : BdrySide → K.Vertex → Prop
  | .source => B.isSourceVert
  | .target => B.isTargetVert

instance (side : BdrySide) : DecidablePred (B.isSideEdge side) := by
  cases side <;> dsimp [isSideEdge] <;> infer_instance

instance (side : BdrySide) : DecidablePred (B.isSideVert side) := by
  cases side <;> dsimp [isSideVert] <;> infer_instance

theorem sideEdge_isFree {side : BdrySide} {e : K.Edge} (he : B.isSideEdge side e) :
    B.isFree e := by
  cases side
  · exact Or.inl he
  · exact Or.inr he

theorem sideEdge_endpoints {side : BdrySide} {e : K.Edge} (he : B.isSideEdge side e) :
    B.isSideVert side (K.edgeSrc e) ∧ B.isSideVert side (K.edgeTgt e) := by
  cases side
  · exact B.source_edges_in_verts e he
  · exact B.target_edges_in_verts e he

theorem freeEdge_of_sideVert {side : BdrySide} {v : K.Vertex} (hv : B.isSideVert side v)
    {e : K.Edge} (hf : B.isFree e) (hi : K.edgeSrc e = v ∨ K.edgeTgt e = v) :
    B.isSideEdge side e := by
  cases side
  · rcases hf with hs | ht
    · exact hs
    · have htv : B.isTargetVert v := by
        rcases hi with h | h <;> rw [← h]
        · exact (B.target_edges_in_verts e ht).1
        · exact (B.target_edges_in_verts e ht).2
      exact absurd ⟨hv, htv⟩ (B.verts_disjoint v)
  · rcases hf with hs | ht
    · have hsv : B.isSourceVert v := by
        rcases hi with h | h <;> rw [← h]
        · exact (B.source_edges_in_verts e hs).1
        · exact (B.source_edges_in_verts e hs).2
      exact absurd ⟨hsv, hv⟩ (B.verts_disjoint v)
    · exact ht

abbrev BdryVert (side : BdrySide) : Type :=
  {v : K.Vertex // B.isSideVert side v}

abbrev BdryEdge (side : BdrySide) : Type :=
  {e : K.Edge // B.isSideEdge side e}

def bdrySrc (side : BdrySide) (e : B.BdryEdge side) : B.BdryVert side :=
  ⟨K.edgeSrc e.1, (B.sideEdge_endpoints e.2).1⟩

def bdryTgt (side : BdrySide) (e : B.BdryEdge side) : B.BdryVert side :=
  ⟨K.edgeTgt e.1, (B.sideEdge_endpoints e.2).2⟩

noncomputable def uniqueFaceSide (e : K.Edge) (he : B.isFree e) : K.FaceSide :=
  (B.free_unique_side e he).choose

theorem uniqueFaceSide_edge (e : K.Edge) (he : B.isFree e) :
    K.sideEdge (B.uniqueFaceSide e he) = e :=
  (B.free_unique_side e he).choose_spec.1

theorem uniqueFaceSide_eq {e : K.Edge} (he : B.isFree e) {s : K.FaceSide}
    (hs : K.sideEdge s = e) :
    s = B.uniqueFaceSide e he :=
  (B.free_unique_side e he).choose_spec.2 s hs

noncomputable def uniqueFace (e : K.Edge) (he : B.isFree e) : K.Face :=
  (B.uniqueFaceSide e he).1

theorem freeEdge_faceIncidenceCount_eq_one (e : K.Edge) (he : B.isFree e) :
    K.faceIncidenceCount e = 1 := by
  unfold OrientedTwoComplex.faceIncidenceCount
  have hset :
      Finset.univ.filter (fun s : K.FaceSide => K.sideEdge s = e) =
        {B.uniqueFaceSide e he} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hs => B.uniqueFaceSide_eq he hs, fun hs => hs ▸ B.uniqueFaceSide_edge e he⟩
  rw [hset, Finset.card_singleton]

noncomputable def collarEdge (side : BdrySide) (v : B.BdryVert side) : K.Edge :=
  match side, v with
  | .source, v => (B.source_unique_collar v.1 v.2).choose
  | .target, v => (B.target_unique_collar v.1 v.2).choose

theorem collarEdge_nonfree (side : BdrySide) (v : B.BdryVert side) :
    ¬B.isFree (B.collarEdge side v) := by
  cases side
  · exact (B.source_unique_collar v.1 v.2).choose_spec.1.1
  · exact (B.target_unique_collar v.1 v.2).choose_spec.1.1

theorem collarEdge_incident (side : BdrySide) (v : B.BdryVert side) :
    K.edgeSrc (B.collarEdge side v) = v.1 ∨ K.edgeTgt (B.collarEdge side v) = v.1 := by
  cases side
  · exact (B.source_unique_collar v.1 v.2).choose_spec.1.2
  · exact (B.target_unique_collar v.1 v.2).choose_spec.1.2

theorem collarEdge_unique {side : BdrySide} {v : B.BdryVert side} {e : K.Edge}
    (hnf : ¬B.isFree e) (hi : K.edgeSrc e = v.1 ∨ K.edgeTgt e = v.1) :
    e = B.collarEdge side v := by
  cases side
  · exact (B.source_unique_collar v.1 v.2).choose_spec.2 e ⟨hnf, hi⟩
  · exact (B.target_unique_collar v.1 v.2).choose_spec.2 e ⟨hnf, hi⟩

theorem collarEdge_source_dir (v : B.BdryVert .source) :
    K.edgeSrc (B.collarEdge .source v) = v.1 ∧ K.edgeTgt (B.collarEdge .source v) ≠ v.1 :=
  B.source_collar_dir v.1 v.2 (B.collarEdge .source v)
    (B.collarEdge_nonfree .source v) (B.collarEdge_incident .source v)

theorem collarEdge_target_dir (v : B.BdryVert .target) :
    K.edgeTgt (B.collarEdge .target v) = v.1 ∧ K.edgeSrc (B.collarEdge .target v) ≠ v.1 :=
  B.target_collar_dir v.1 v.2 (B.collarEdge .target v)
    (B.collarEdge_nonfree .target v) (B.collarEdge_incident .target v)

noncomputable def matchesSide (side : BdrySide) (e : B.BdryEdge side) : Prop :=
  K.sideOrient (B.uniqueFaceSide e.1 (B.sideEdge_isFree e.2)) = side.matchOrient

noncomputable instance (side : BdrySide) : DecidablePred (B.matchesSide side) := by
  intro e
  unfold matchesSide
  infer_instance

private theorem collar_side_orient_of_start {side : BdrySide} {v : B.BdryVert side}
    {t : K.FaceSide} (he : K.sideEdge t = B.collarEdge side v) (hv : K.sideStartVert t = v.1) :
    K.sideOrient t = side.matchOrient := by
  cases side
  · have hdir := B.collarEdge_source_dir v
    cases ho : K.sideOrient t with
    | incoming => rfl
    | outgoing =>
      have h1 := (K.side_consistent_outgoing t ho).1
      rw [he, hv] at h1
      exact absurd h1 hdir.2
  · have hdir := B.collarEdge_target_dir v
    cases ho : K.sideOrient t with
    | outgoing => rfl
    | incoming =>
      have h1 := (K.side_consistent_incoming t ho).1
      rw [he, hv] at h1
      exact absurd h1 hdir.2

private theorem collar_side_orient_of_end {side : BdrySide} {v : B.BdryVert side}
    {t : K.FaceSide} (he : K.sideEdge t = B.collarEdge side v) (hv : K.sideEndVert t = v.1) :
    K.sideOrient t = side.matchOrient.flip := by
  cases side
  · have hdir := B.collarEdge_source_dir v
    cases ho : K.sideOrient t with
    | outgoing => rfl
    | incoming =>
      have h1 := (K.side_consistent_incoming t ho).2
      rw [he, hv] at h1
      exact absurd h1 hdir.2
  · have hdir := B.collarEdge_target_dir v
    cases ho : K.sideOrient t with
    | incoming => rfl
    | outgoing =>
      have h1 := (K.side_consistent_outgoing t ho).2
      rw [he, hv] at h1
      exact absurd h1 hdir.2

private theorem collar_side_vert_of_orient_match {side : BdrySide} {v : B.BdryVert side}
    {t : K.FaceSide} (he : K.sideEdge t = B.collarEdge side v)
    (ho : K.sideOrient t = side.matchOrient) :
    K.sideStartVert t = v.1 := by
  cases side
  · have hdir := B.collarEdge_source_dir v
    have h1 := (K.side_consistent_incoming t ho).1
    rw [he] at h1
    exact h1.symm.trans hdir.1
  · have hdir := B.collarEdge_target_dir v
    have h1 := (K.side_consistent_outgoing t ho).1
    rw [he] at h1
    exact h1.symm.trans hdir.1

private theorem collar_side_vert_of_orient_flip {side : BdrySide} {v : B.BdryVert side}
    {t : K.FaceSide} (he : K.sideEdge t = B.collarEdge side v)
    (ho : K.sideOrient t = side.matchOrient.flip) :
    K.sideEndVert t = v.1 := by
  cases side
  · have hdir := B.collarEdge_source_dir v
    have h1 := (K.side_consistent_outgoing t ho).2
    rw [he] at h1
    exact h1.symm.trans hdir.1
  · have hdir := B.collarEdge_target_dir v
    have h1 := (K.side_consistent_incoming t ho).2
    rw [he] at h1
    exact h1.symm.trans hdir.1

private theorem sideVert_or {side : BdrySide} (v : B.BdryVert side) :
    B.isSourceVert v.1 ∨ B.isTargetVert v.1 := by
  cases side
  · exact Or.inl v.2
  · exact Or.inr v.2

private lemma orient_eq_outgoing_of_ne_incoming {o : Orient} (h : o ≠ .incoming) :
    o = .outgoing := by
  cases o
  · exact absurd rfl h
  · rfl

private lemma orient_eq_incoming_of_ne_outgoing {o : Orient} (h : o ≠ .outgoing) :
    o = .incoming := by
  cases o
  · rfl
  · exact absurd rfl h

private noncomputable def outSideToBdry (side : BdrySide) (v : B.BdryVert side)
    (t : K.OutSide (B.collarEdge side v)) :
    {e : {e : B.BdryEdge side // B.bdrySrc side e = v} // B.matchesSide side e.1} ⊕
      {e : {e : B.BdryEdge side // B.bdryTgt side e = v} // ¬B.matchesSide side e.1} :=
  match side, v, t with
  | .source, v, t =>
    let hend : K.sideEndVert t.1 = v.1 :=
      B.collar_side_vert_of_orient_flip (side := .source) t.2.1 t.2.2
    let hfree : B.isFree (K.sideEdge (K.nextSide t.1)) :=
      (B.collar_side_neighbor_free v.1 (B.sideVert_or v) t.1
        (t.2.1.symm ▸ B.collarEdge_nonfree .source v)).2 hend
    let hstart : K.sideStartVert (K.nextSide t.1) = v.1 := hend
    let hinc := hstart ▸ K.side_startVert_incident (K.nextSide t.1)
    let hside : B.isSideEdge .source (K.sideEdge (K.nextSide t.1)) :=
      B.freeEdge_of_sideVert v.2 hfree hinc
    let e : B.BdryEdge .source := ⟨K.sideEdge (K.nextSide t.1), hside⟩
    let hu : K.nextSide t.1 = B.uniqueFaceSide e.1 (B.sideEdge_isFree e.2) :=
      B.uniqueFaceSide_eq (B.sideEdge_isFree e.2) rfl
    if ho : K.sideOrient (K.nextSide t.1) = .incoming then
      let hsrc : K.edgeSrc e.1 = v.1 := (K.side_consistent_incoming _ ho).1.trans hstart
      Sum.inl ⟨⟨e, Subtype.ext hsrc⟩, by unfold matchesSide; rw [← hu]; exact ho⟩
    else
      let ho' : K.sideOrient (K.nextSide t.1) = .outgoing := orient_eq_outgoing_of_ne_incoming ho
      let htgt : K.edgeTgt e.1 = v.1 := (K.side_consistent_outgoing _ ho').1.trans hstart
      Sum.inr ⟨⟨e, Subtype.ext htgt⟩, by unfold matchesSide; rw [← hu, ho']; decide⟩
  | .target, v, t =>
    let hstart : K.sideStartVert t.1 = v.1 :=
      B.collar_side_vert_of_orient_match (side := .target) t.2.1 t.2.2
    let hfree : B.isFree (K.sideEdge (K.prevSide t.1)) :=
      (B.collar_side_neighbor_free v.1 (B.sideVert_or v) t.1
        (t.2.1.symm ▸ B.collarEdge_nonfree .target v)).1 hstart
    let hend : K.sideEndVert (K.prevSide t.1) = v.1 :=
      (K.sideEndVert_prevSide t.1).trans hstart
    let hinc := hend ▸ K.side_endVert_incident (K.prevSide t.1)
    let hside : B.isSideEdge .target (K.sideEdge (K.prevSide t.1)) :=
      B.freeEdge_of_sideVert v.2 hfree hinc
    let e : B.BdryEdge .target := ⟨K.sideEdge (K.prevSide t.1), hside⟩
    let hu : K.prevSide t.1 = B.uniqueFaceSide e.1 (B.sideEdge_isFree e.2) :=
      B.uniqueFaceSide_eq (B.sideEdge_isFree e.2) rfl
    if ho : K.sideOrient (K.prevSide t.1) = .outgoing then
      let hsrc : K.edgeSrc e.1 = v.1 := (K.side_consistent_outgoing _ ho).2.trans hend
      Sum.inl ⟨⟨e, Subtype.ext hsrc⟩, by unfold matchesSide; rw [← hu]; exact ho⟩
    else
      let ho' : K.sideOrient (K.prevSide t.1) = .incoming := orient_eq_incoming_of_ne_outgoing ho
      let htgt : K.edgeTgt e.1 = v.1 := (K.side_consistent_incoming _ ho').2.trans hend
      Sum.inr ⟨⟨e, Subtype.ext htgt⟩, by unfold matchesSide; rw [← hu, ho']; decide⟩

private noncomputable def bdryToOutSide (side : BdrySide) (v : B.BdryVert side)
    (x : {e : {e : B.BdryEdge side // B.bdrySrc side e = v} // B.matchesSide side e.1} ⊕
      {e : {e : B.BdryEdge side // B.bdryTgt side e = v} // ¬B.matchesSide side e.1}) :
    K.OutSide (B.collarEdge side v) :=
  match side, v, x with
  | .source, v, Sum.inl ⟨⟨e, hsrc⟩, hm⟩ =>
    let s := B.uniqueFaceSide e.1 (B.sideEdge_isFree e.2)
    let ho : K.sideOrient s = .incoming := hm
    let hstart : K.sideStartVert s = v.1 := by
      have h1 := (K.side_consistent_incoming s ho).1
      rw [B.uniqueFaceSide_edge] at h1
      exact h1.symm.trans (congrArg Subtype.val hsrc)
    let hnf : ¬B.isFree (K.sideEdge (K.prevSide s)) :=
      (B.free_side_neighbors_nonfree s
        (B.uniqueFaceSide_edge e.1 (B.sideEdge_isFree e.2) ▸ B.sideEdge_isFree e.2)).1
    let hend : K.sideEndVert (K.prevSide s) = v.1 :=
      (K.sideEndVert_prevSide s).trans hstart
    let he : K.sideEdge (K.prevSide s) = B.collarEdge .source v :=
      B.collarEdge_unique hnf (hend ▸ K.side_endVert_incident (K.prevSide s))
    ⟨K.prevSide s, he, B.collar_side_orient_of_end (side := .source) he hend⟩
  | .source, v, Sum.inr ⟨⟨e, htgt⟩, hm⟩ =>
    let s := B.uniqueFaceSide e.1 (B.sideEdge_isFree e.2)
    let ho : K.sideOrient s = .outgoing := orient_eq_outgoing_of_ne_incoming hm
    let hstart : K.sideStartVert s = v.1 := by
      have h1 := (K.side_consistent_outgoing s ho).1
      rw [B.uniqueFaceSide_edge] at h1
      exact h1.symm.trans (congrArg Subtype.val htgt)
    let hnf : ¬B.isFree (K.sideEdge (K.prevSide s)) :=
      (B.free_side_neighbors_nonfree s
        (B.uniqueFaceSide_edge e.1 (B.sideEdge_isFree e.2) ▸ B.sideEdge_isFree e.2)).1
    let hend : K.sideEndVert (K.prevSide s) = v.1 :=
      (K.sideEndVert_prevSide s).trans hstart
    let he : K.sideEdge (K.prevSide s) = B.collarEdge .source v :=
      B.collarEdge_unique hnf (hend ▸ K.side_endVert_incident (K.prevSide s))
    ⟨K.prevSide s, he, B.collar_side_orient_of_end (side := .source) he hend⟩
  | .target, v, Sum.inl ⟨⟨e, hsrc⟩, hm⟩ =>
    let s := B.uniqueFaceSide e.1 (B.sideEdge_isFree e.2)
    let ho : K.sideOrient s = .outgoing := hm
    let hend : K.sideEndVert s = v.1 := by
      have h1 := (K.side_consistent_outgoing s ho).2
      rw [B.uniqueFaceSide_edge] at h1
      exact h1.symm.trans (congrArg Subtype.val hsrc)
    let hnf : ¬B.isFree (K.sideEdge (K.nextSide s)) :=
      (B.free_side_neighbors_nonfree s
        (B.uniqueFaceSide_edge e.1 (B.sideEdge_isFree e.2) ▸ B.sideEdge_isFree e.2)).2
    let hstart : K.sideStartVert (K.nextSide s) = v.1 := hend
    let he : K.sideEdge (K.nextSide s) = B.collarEdge .target v :=
      B.collarEdge_unique hnf (hstart ▸ K.side_startVert_incident (K.nextSide s))
    ⟨K.nextSide s, he, B.collar_side_orient_of_start (side := .target) he hstart⟩
  | .target, v, Sum.inr ⟨⟨e, htgt⟩, hm⟩ =>
    let s := B.uniqueFaceSide e.1 (B.sideEdge_isFree e.2)
    let ho : K.sideOrient s = .incoming := orient_eq_incoming_of_ne_outgoing hm
    let hend : K.sideEndVert s = v.1 := by
      have h1 := (K.side_consistent_incoming s ho).2
      rw [B.uniqueFaceSide_edge] at h1
      exact h1.symm.trans (congrArg Subtype.val htgt)
    let hnf : ¬B.isFree (K.sideEdge (K.nextSide s)) :=
      (B.free_side_neighbors_nonfree s
        (B.uniqueFaceSide_edge e.1 (B.sideEdge_isFree e.2) ▸ B.sideEdge_isFree e.2)).2
    let hstart : K.sideStartVert (K.nextSide s) = v.1 := hend
    let he : K.sideEdge (K.nextSide s) = B.collarEdge .target v :=
      B.collarEdge_unique hnf (hstart ▸ K.side_startVert_incident (K.nextSide s))
    ⟨K.nextSide s, he, B.collar_side_orient_of_start (side := .target) he hstart⟩

noncomputable def outSideEquiv (side : BdrySide) (v : B.BdryVert side) :
    K.OutSide (B.collarEdge side v) ≃
      {e : {e : B.BdryEdge side // B.bdrySrc side e = v} // B.matchesSide side e.1} ⊕
      {e : {e : B.BdryEdge side // B.bdryTgt side e = v} // ¬B.matchesSide side e.1} where
  toFun := B.outSideToBdry side v
  invFun := B.bdryToOutSide side v
  left_inv t := by
    cases side with
    | source =>
      apply Subtype.ext
      dsimp only [outSideToBdry]
      split_ifs <;> dsimp only [bdryToOutSide]
      · rw [← B.uniqueFaceSide_eq _ rfl, K.prevSide_nextSide]
      · rw [← B.uniqueFaceSide_eq _ rfl, K.prevSide_nextSide]
    | target =>
      apply Subtype.ext
      dsimp only [outSideToBdry]
      split_ifs <;> dsimp only [bdryToOutSide]
      · rw [← B.uniqueFaceSide_eq _ rfl, K.nextSide_prevSide]
      · rw [← B.uniqueFaceSide_eq _ rfl, K.nextSide_prevSide]
  right_inv x := by
    cases side with
    | source =>
      rcases x with ⟨⟨e, hsrc⟩, hm⟩ | ⟨⟨e, htgt⟩, hm⟩
      · dsimp only [bdryToOutSide, outSideToBdry]
        have hs : K.nextSide (K.prevSide (B.uniqueFaceSide e.1 (B.sideEdge_isFree e.2))) =
            B.uniqueFaceSide e.1 (B.sideEdge_isFree e.2) := K.nextSide_prevSide _
        split_ifs with ho
        · congr 1
          apply Subtype.ext
          apply Subtype.ext
          apply Subtype.ext
          simp only [hs, B.uniqueFaceSide_edge]
        · exact absurd (hs.symm ▸ hm) ho
      · dsimp only [bdryToOutSide, outSideToBdry]
        have hs : K.nextSide (K.prevSide (B.uniqueFaceSide e.1 (B.sideEdge_isFree e.2))) =
            B.uniqueFaceSide e.1 (B.sideEdge_isFree e.2) := K.nextSide_prevSide _
        split_ifs with ho
        · rw [hs] at ho
          exact absurd ho hm
        · congr 1
          apply Subtype.ext
          apply Subtype.ext
          apply Subtype.ext
          simp only [hs, B.uniqueFaceSide_edge]
    | target =>
      rcases x with ⟨⟨e, hsrc⟩, hm⟩ | ⟨⟨e, htgt⟩, hm⟩
      · dsimp only [bdryToOutSide, outSideToBdry]
        have hs : K.prevSide (K.nextSide (B.uniqueFaceSide e.1 (B.sideEdge_isFree e.2))) =
            B.uniqueFaceSide e.1 (B.sideEdge_isFree e.2) := K.prevSide_nextSide _
        split_ifs with ho
        · congr 1
          apply Subtype.ext
          apply Subtype.ext
          apply Subtype.ext
          simp only [hs, B.uniqueFaceSide_edge]
        · exact absurd (hs.symm ▸ hm) ho
      · dsimp only [bdryToOutSide, outSideToBdry]
        have hs : K.prevSide (K.nextSide (B.uniqueFaceSide e.1 (B.sideEdge_isFree e.2))) =
            B.uniqueFaceSide e.1 (B.sideEdge_isFree e.2) := K.prevSide_nextSide _
        split_ifs with ho
        · rw [hs] at ho
          exact absurd ho hm
        · congr 1
          apply Subtype.ext
          apply Subtype.ext
          apply Subtype.ext
          simp only [hs, B.uniqueFaceSide_edge]

private noncomputable def inSideToBdry (side : BdrySide) (v : B.BdryVert side)
    (t : K.InSide (B.collarEdge side v)) :
    {e : {e : B.BdryEdge side // B.bdryTgt side e = v} // B.matchesSide side e.1} ⊕
      {e : {e : B.BdryEdge side // B.bdrySrc side e = v} // ¬B.matchesSide side e.1} :=
  match side, v, t with
  | .source, v, t =>
    let hstart : K.sideStartVert t.1 = v.1 :=
      B.collar_side_vert_of_orient_match (side := .source) t.2.1 t.2.2
    let hfree : B.isFree (K.sideEdge (K.prevSide t.1)) :=
      (B.collar_side_neighbor_free v.1 (B.sideVert_or v) t.1
        (t.2.1.symm ▸ B.collarEdge_nonfree .source v)).1 hstart
    let hend : K.sideEndVert (K.prevSide t.1) = v.1 :=
      (K.sideEndVert_prevSide t.1).trans hstart
    let hinc := hend ▸ K.side_endVert_incident (K.prevSide t.1)
    let hside : B.isSideEdge .source (K.sideEdge (K.prevSide t.1)) :=
      B.freeEdge_of_sideVert v.2 hfree hinc
    let e : B.BdryEdge .source := ⟨K.sideEdge (K.prevSide t.1), hside⟩
    let hu : K.prevSide t.1 = B.uniqueFaceSide e.1 (B.sideEdge_isFree e.2) :=
      B.uniqueFaceSide_eq (B.sideEdge_isFree e.2) rfl
    if ho : K.sideOrient (K.prevSide t.1) = .incoming then
      let htgt : K.edgeTgt e.1 = v.1 := (K.side_consistent_incoming _ ho).2.trans hend
      Sum.inl ⟨⟨e, Subtype.ext htgt⟩, by unfold matchesSide; rw [← hu]; exact ho⟩
    else
      let ho' : K.sideOrient (K.prevSide t.1) = .outgoing := orient_eq_outgoing_of_ne_incoming ho
      let hsrc : K.edgeSrc e.1 = v.1 := (K.side_consistent_outgoing _ ho').2.trans hend
      Sum.inr ⟨⟨e, Subtype.ext hsrc⟩, by unfold matchesSide; rw [← hu, ho']; decide⟩
  | .target, v, t =>
    let hend : K.sideEndVert t.1 = v.1 :=
      B.collar_side_vert_of_orient_flip (side := .target) t.2.1 t.2.2
    let hfree : B.isFree (K.sideEdge (K.nextSide t.1)) :=
      (B.collar_side_neighbor_free v.1 (B.sideVert_or v) t.1
        (t.2.1.symm ▸ B.collarEdge_nonfree .target v)).2 hend
    let hstart : K.sideStartVert (K.nextSide t.1) = v.1 := hend
    let hinc := hstart ▸ K.side_startVert_incident (K.nextSide t.1)
    let hside : B.isSideEdge .target (K.sideEdge (K.nextSide t.1)) :=
      B.freeEdge_of_sideVert v.2 hfree hinc
    let e : B.BdryEdge .target := ⟨K.sideEdge (K.nextSide t.1), hside⟩
    let hu : K.nextSide t.1 = B.uniqueFaceSide e.1 (B.sideEdge_isFree e.2) :=
      B.uniqueFaceSide_eq (B.sideEdge_isFree e.2) rfl
    if ho : K.sideOrient (K.nextSide t.1) = .outgoing then
      let htgt : K.edgeTgt e.1 = v.1 := (K.side_consistent_outgoing _ ho).1.trans hstart
      Sum.inl ⟨⟨e, Subtype.ext htgt⟩, by unfold matchesSide; rw [← hu]; exact ho⟩
    else
      let ho' : K.sideOrient (K.nextSide t.1) = .incoming := orient_eq_incoming_of_ne_outgoing ho
      let hsrc : K.edgeSrc e.1 = v.1 := (K.side_consistent_incoming _ ho').1.trans hstart
      Sum.inr ⟨⟨e, Subtype.ext hsrc⟩, by unfold matchesSide; rw [← hu, ho']; decide⟩

private noncomputable def bdryToInSide (side : BdrySide) (v : B.BdryVert side)
    (x : {e : {e : B.BdryEdge side // B.bdryTgt side e = v} // B.matchesSide side e.1} ⊕
      {e : {e : B.BdryEdge side // B.bdrySrc side e = v} // ¬B.matchesSide side e.1}) :
    K.InSide (B.collarEdge side v) :=
  match side, v, x with
  | .source, v, Sum.inl ⟨⟨e, htgt⟩, hm⟩ =>
    let s := B.uniqueFaceSide e.1 (B.sideEdge_isFree e.2)
    let ho : K.sideOrient s = .incoming := hm
    let hend : K.sideEndVert s = v.1 := by
      have h1 := (K.side_consistent_incoming s ho).2
      rw [B.uniqueFaceSide_edge] at h1
      exact h1.symm.trans (congrArg Subtype.val htgt)
    let hnf : ¬B.isFree (K.sideEdge (K.nextSide s)) :=
      (B.free_side_neighbors_nonfree s
        (B.uniqueFaceSide_edge e.1 (B.sideEdge_isFree e.2) ▸ B.sideEdge_isFree e.2)).2
    let hstart : K.sideStartVert (K.nextSide s) = v.1 := hend
    let he : K.sideEdge (K.nextSide s) = B.collarEdge .source v :=
      B.collarEdge_unique hnf (hstart ▸ K.side_startVert_incident (K.nextSide s))
    ⟨K.nextSide s, he, B.collar_side_orient_of_start (side := .source) he hstart⟩
  | .source, v, Sum.inr ⟨⟨e, hsrc⟩, hm⟩ =>
    let s := B.uniqueFaceSide e.1 (B.sideEdge_isFree e.2)
    let ho : K.sideOrient s = .outgoing := orient_eq_outgoing_of_ne_incoming hm
    let hend : K.sideEndVert s = v.1 := by
      have h1 := (K.side_consistent_outgoing s ho).2
      rw [B.uniqueFaceSide_edge] at h1
      exact h1.symm.trans (congrArg Subtype.val hsrc)
    let hnf : ¬B.isFree (K.sideEdge (K.nextSide s)) :=
      (B.free_side_neighbors_nonfree s
        (B.uniqueFaceSide_edge e.1 (B.sideEdge_isFree e.2) ▸ B.sideEdge_isFree e.2)).2
    let hstart : K.sideStartVert (K.nextSide s) = v.1 := hend
    let he : K.sideEdge (K.nextSide s) = B.collarEdge .source v :=
      B.collarEdge_unique hnf (hstart ▸ K.side_startVert_incident (K.nextSide s))
    ⟨K.nextSide s, he, B.collar_side_orient_of_start (side := .source) he hstart⟩
  | .target, v, Sum.inl ⟨⟨e, htgt⟩, hm⟩ =>
    let s := B.uniqueFaceSide e.1 (B.sideEdge_isFree e.2)
    let ho : K.sideOrient s = .outgoing := hm
    let hstart : K.sideStartVert s = v.1 := by
      have h1 := (K.side_consistent_outgoing s ho).1
      rw [B.uniqueFaceSide_edge] at h1
      exact h1.symm.trans (congrArg Subtype.val htgt)
    let hnf : ¬B.isFree (K.sideEdge (K.prevSide s)) :=
      (B.free_side_neighbors_nonfree s
        (B.uniqueFaceSide_edge e.1 (B.sideEdge_isFree e.2) ▸ B.sideEdge_isFree e.2)).1
    let hend : K.sideEndVert (K.prevSide s) = v.1 :=
      (K.sideEndVert_prevSide s).trans hstart
    let he : K.sideEdge (K.prevSide s) = B.collarEdge .target v :=
      B.collarEdge_unique hnf (hend ▸ K.side_endVert_incident (K.prevSide s))
    ⟨K.prevSide s, he, B.collar_side_orient_of_end (side := .target) he hend⟩
  | .target, v, Sum.inr ⟨⟨e, hsrc⟩, hm⟩ =>
    let s := B.uniqueFaceSide e.1 (B.sideEdge_isFree e.2)
    let ho : K.sideOrient s = .incoming := orient_eq_incoming_of_ne_outgoing hm
    let hstart : K.sideStartVert s = v.1 := by
      have h1 := (K.side_consistent_incoming s ho).1
      rw [B.uniqueFaceSide_edge] at h1
      exact h1.symm.trans (congrArg Subtype.val hsrc)
    let hnf : ¬B.isFree (K.sideEdge (K.prevSide s)) :=
      (B.free_side_neighbors_nonfree s
        (B.uniqueFaceSide_edge e.1 (B.sideEdge_isFree e.2) ▸ B.sideEdge_isFree e.2)).1
    let hend : K.sideEndVert (K.prevSide s) = v.1 :=
      (K.sideEndVert_prevSide s).trans hstart
    let he : K.sideEdge (K.prevSide s) = B.collarEdge .target v :=
      B.collarEdge_unique hnf (hend ▸ K.side_endVert_incident (K.prevSide s))
    ⟨K.prevSide s, he, B.collar_side_orient_of_end (side := .target) he hend⟩

noncomputable def inSideEquiv (side : BdrySide) (v : B.BdryVert side) :
    K.InSide (B.collarEdge side v) ≃
      {e : {e : B.BdryEdge side // B.bdryTgt side e = v} // B.matchesSide side e.1} ⊕
      {e : {e : B.BdryEdge side // B.bdrySrc side e = v} // ¬B.matchesSide side e.1} where
  toFun := B.inSideToBdry side v
  invFun := B.bdryToInSide side v
  left_inv t := by
    cases side with
    | source =>
      apply Subtype.ext
      dsimp only [inSideToBdry]
      split_ifs <;> dsimp only [bdryToInSide]
      · rw [← B.uniqueFaceSide_eq _ rfl, K.nextSide_prevSide]
      · rw [← B.uniqueFaceSide_eq _ rfl, K.nextSide_prevSide]
    | target =>
      apply Subtype.ext
      dsimp only [inSideToBdry]
      split_ifs <;> dsimp only [bdryToInSide]
      · rw [← B.uniqueFaceSide_eq _ rfl, K.prevSide_nextSide]
      · rw [← B.uniqueFaceSide_eq _ rfl, K.prevSide_nextSide]
  right_inv x := by
    cases side with
    | source =>
      rcases x with ⟨⟨e, htgt⟩, hm⟩ | ⟨⟨e, hsrc⟩, hm⟩
      · dsimp only [bdryToInSide, inSideToBdry]
        have hs : K.prevSide (K.nextSide (B.uniqueFaceSide e.1 (B.sideEdge_isFree e.2))) =
            B.uniqueFaceSide e.1 (B.sideEdge_isFree e.2) := K.prevSide_nextSide _
        split_ifs with ho
        · congr 1
          apply Subtype.ext
          apply Subtype.ext
          apply Subtype.ext
          simp only [hs, B.uniqueFaceSide_edge]
        · exact absurd (hs.symm ▸ hm) ho
      · dsimp only [bdryToInSide, inSideToBdry]
        have hs : K.prevSide (K.nextSide (B.uniqueFaceSide e.1 (B.sideEdge_isFree e.2))) =
            B.uniqueFaceSide e.1 (B.sideEdge_isFree e.2) := K.prevSide_nextSide _
        split_ifs with ho
        · rw [hs] at ho
          exact absurd ho hm
        · congr 1
          apply Subtype.ext
          apply Subtype.ext
          apply Subtype.ext
          simp only [hs, B.uniqueFaceSide_edge]
    | target =>
      rcases x with ⟨⟨e, htgt⟩, hm⟩ | ⟨⟨e, hsrc⟩, hm⟩
      · dsimp only [bdryToInSide, inSideToBdry]
        have hs : K.nextSide (K.prevSide (B.uniqueFaceSide e.1 (B.sideEdge_isFree e.2))) =
            B.uniqueFaceSide e.1 (B.sideEdge_isFree e.2) := K.nextSide_prevSide _
        split_ifs with ho
        · congr 1
          apply Subtype.ext
          apply Subtype.ext
          apply Subtype.ext
          simp only [hs, B.uniqueFaceSide_edge]
        · exact absurd (hs.symm ▸ hm) ho
      · dsimp only [bdryToInSide, inSideToBdry]
        have hs : K.nextSide (K.prevSide (B.uniqueFaceSide e.1 (B.sideEdge_isFree e.2))) =
            B.uniqueFaceSide e.1 (B.sideEdge_isFree e.2) := K.nextSide_prevSide _
        split_ifs with ho
        · rw [hs] at ho
          exact absurd ho hm
        · congr 1
          apply Subtype.ext
          apply Subtype.ext
          apply Subtype.ext
          simp only [hs, B.uniqueFaceSide_edge]

theorem outSideEquiv_symm_face_inl (side : BdrySide) (v : B.BdryVert side)
    (e : {e : {e : B.BdryEdge side // B.bdrySrc side e = v} // B.matchesSide side e.1}) :
    ((B.outSideEquiv side v).symm (Sum.inl e)).1.1 =
      B.uniqueFace e.1.1.1 (B.sideEdge_isFree e.1.1.2) := by
  cases side <;> rfl

theorem outSideEquiv_symm_face_inr (side : BdrySide) (v : B.BdryVert side)
    (e : {e : {e : B.BdryEdge side // B.bdryTgt side e = v} // ¬B.matchesSide side e.1}) :
    ((B.outSideEquiv side v).symm (Sum.inr e)).1.1 =
      B.uniqueFace e.1.1.1 (B.sideEdge_isFree e.1.1.2) := by
  cases side <;> rfl

theorem inSideEquiv_symm_face_inl (side : BdrySide) (v : B.BdryVert side)
    (e : {e : {e : B.BdryEdge side // B.bdryTgt side e = v} // B.matchesSide side e.1}) :
    ((B.inSideEquiv side v).symm (Sum.inl e)).1.1 =
      B.uniqueFace e.1.1.1 (B.sideEdge_isFree e.1.1.2) := by
  cases side <;> rfl

theorem inSideEquiv_symm_face_inr (side : BdrySide) (v : B.BdryVert side)
    (e : {e : {e : B.BdryEdge side // B.bdrySrc side e = v} // ¬B.matchesSide side e.1}) :
    ((B.inSideEquiv side v).symm (Sum.inr e)).1.1 =
      B.uniqueFace e.1.1.1 (B.sideEdge_isFree e.1.1.2) := by
  cases side <;> rfl

theorem outSideEquiv_face (side : BdrySide) (v : B.BdryVert side)
    (t : K.OutSide (B.collarEdge side v)) :
    (match B.outSideEquiv side v t with
      | Sum.inl e => B.uniqueFace e.1.1.1 (B.sideEdge_isFree e.1.1.2)
      | Sum.inr e => B.uniqueFace e.1.1.1 (B.sideEdge_isFree e.1.1.2)) = t.1.1 := by
  cases h : B.outSideEquiv side v t with
  | inl e =>
    have ht := (B.outSideEquiv side v).symm_apply_apply t
    rw [h] at ht
    rw [← ht, B.outSideEquiv_symm_face_inl]
  | inr e =>
    have ht := (B.outSideEquiv side v).symm_apply_apply t
    rw [h] at ht
    rw [← ht, B.outSideEquiv_symm_face_inr]

theorem inSideEquiv_face (side : BdrySide) (v : B.BdryVert side)
    (t : K.InSide (B.collarEdge side v)) :
    (match B.inSideEquiv side v t with
      | Sum.inl e => B.uniqueFace e.1.1.1 (B.sideEdge_isFree e.1.1.2)
      | Sum.inr e => B.uniqueFace e.1.1.1 (B.sideEdge_isFree e.1.1.2)) = t.1.1 := by
  cases h : B.inSideEquiv side v t with
  | inl e =>
    have ht := (B.inSideEquiv side v).symm_apply_apply t
    rw [h] at ht
    rw [← ht, B.inSideEquiv_symm_face_inl]
  | inr e =>
    have ht := (B.inSideEquiv side v).symm_apply_apply t
    rw [h] at ht
    rw [← ht, B.inSideEquiv_symm_face_inr]

noncomputable abbrev bdryDim (d : K.Face → ℕ) (side : BdrySide) (e : B.BdryEdge side) : ℕ :=
  d (B.uniqueFace e.1 (B.sideEdge_isFree e.2))

noncomputable def bdryRep {G : Type*} [Group G] (d : K.Face → ℕ)
    (ρ : ∀ f, G →* Matrix (Fin (d f)) (Fin (d f)) ℂ) (side : BdrySide)
    (e : B.BdryEdge side) :
    G →* Matrix (Fin (B.bdryDim d side e)) (Fin (B.bdryDim d side e)) ℂ :=
  if B.matchesSide side e then
    ρ (B.uniqueFace e.1 (B.sideEdge_isFree e.2))
  else
    dualRep (ρ (B.uniqueFace e.1 (B.sideEdge_isFree e.2)))

private noncomputable def toEdgeOutIdx (d : K.Face → ℕ) (side : BdrySide) (v : B.BdryVert side)
    (a : OutIndex (B.bdrySrc side) (B.bdryDim d side) v)
    (b : InIndex (B.bdryTgt side) (B.bdryDim d side) v) :
    K.EdgeOutIndex d (B.collarEdge side v) :=
  fun t =>
    match h : B.outSideEquiv side v t with
    | Sum.inl e =>
      Fin.cast (congrArg d (by simpa [h] using B.outSideEquiv_face side v t)) (a e.1)
    | Sum.inr e =>
      Fin.cast (congrArg d (by simpa [h] using B.outSideEquiv_face side v t)) (b e.1)

private noncomputable def toEdgeInIdx (d : K.Face → ℕ) (side : BdrySide) (v : B.BdryVert side)
    (a : OutIndex (B.bdrySrc side) (B.bdryDim d side) v)
    (b : InIndex (B.bdryTgt side) (B.bdryDim d side) v) :
    K.EdgeInIndex d (B.collarEdge side v) :=
  fun t =>
    match h : B.inSideEquiv side v t with
    | Sum.inl e =>
      Fin.cast (congrArg d (by simpa [h] using B.inSideEquiv_face side v t)) (b e.1)
    | Sum.inr e =>
      Fin.cast (congrArg d (by simpa [h] using B.inSideEquiv_face side v t)) (a e.1)

private lemma toEdgeOutIdx_eq_inl (d : K.Face → ℕ) (side : BdrySide) (v : B.BdryVert side)
    (a : OutIndex (B.bdrySrc side) (B.bdryDim d side) v)
    (b : InIndex (B.bdryTgt side) (B.bdryDim d side) v)
    (t : K.OutSide (B.collarEdge side v))
    (e : {e : {e : B.BdryEdge side // B.bdrySrc side e = v} // B.matchesSide side e.1})
    (h : B.outSideEquiv side v t = Sum.inl e) :
    B.toEdgeOutIdx d side v a b t =
      Fin.cast (congrArg d (by simpa [h] using B.outSideEquiv_face side v t)) (a e.1) := by
  unfold toEdgeOutIdx
  split
  · rename_i e' h'
    have he : e' = e := Sum.inl.inj (h'.symm.trans h)
    subst he
    rfl
  · rename_i e' h'
    exact absurd (h'.symm.trans h) (by simp)

private lemma toEdgeOutIdx_eq_inr (d : K.Face → ℕ) (side : BdrySide) (v : B.BdryVert side)
    (a : OutIndex (B.bdrySrc side) (B.bdryDim d side) v)
    (b : InIndex (B.bdryTgt side) (B.bdryDim d side) v)
    (t : K.OutSide (B.collarEdge side v))
    (e : {e : {e : B.BdryEdge side // B.bdryTgt side e = v} // ¬B.matchesSide side e.1})
    (h : B.outSideEquiv side v t = Sum.inr e) :
    B.toEdgeOutIdx d side v a b t =
      Fin.cast (congrArg d (by simpa [h] using B.outSideEquiv_face side v t)) (b e.1) := by
  unfold toEdgeOutIdx
  split
  · rename_i e' h'
    exact absurd (h'.symm.trans h) (by simp)
  · rename_i e' h'
    have he : e' = e := Sum.inr.inj (h'.symm.trans h)
    subst he
    rfl

private lemma toEdgeInIdx_eq_inl (d : K.Face → ℕ) (side : BdrySide) (v : B.BdryVert side)
    (a : OutIndex (B.bdrySrc side) (B.bdryDim d side) v)
    (b : InIndex (B.bdryTgt side) (B.bdryDim d side) v)
    (t : K.InSide (B.collarEdge side v))
    (e : {e : {e : B.BdryEdge side // B.bdryTgt side e = v} // B.matchesSide side e.1})
    (h : B.inSideEquiv side v t = Sum.inl e) :
    B.toEdgeInIdx d side v a b t =
      Fin.cast (congrArg d (by simpa [h] using B.inSideEquiv_face side v t)) (b e.1) := by
  unfold toEdgeInIdx
  split
  · rename_i e' h'
    have he : e' = e := Sum.inl.inj (h'.symm.trans h)
    subst he
    rfl
  · rename_i e' h'
    exact absurd (h'.symm.trans h) (by simp)

private lemma toEdgeInIdx_eq_inr (d : K.Face → ℕ) (side : BdrySide) (v : B.BdryVert side)
    (a : OutIndex (B.bdrySrc side) (B.bdryDim d side) v)
    (b : InIndex (B.bdryTgt side) (B.bdryDim d side) v)
    (t : K.InSide (B.collarEdge side v))
    (e : {e : {e : B.BdryEdge side // B.bdrySrc side e = v} // ¬B.matchesSide side e.1})
    (h : B.inSideEquiv side v t = Sum.inr e) :
    B.toEdgeInIdx d side v a b t =
      Fin.cast (congrArg d (by simpa [h] using B.inSideEquiv_face side v t)) (a e.1) := by
  unfold toEdgeInIdx
  split
  · rename_i e' h'
    exact absurd (h'.symm.trans h) (by simp)
  · rename_i e' h'
    have he : e' = e := Sum.inr.inj (h'.symm.trans h)
    subst he
    rfl

noncomputable def boundaryIndexEquiv (d : K.Face → ℕ) (side : BdrySide) (v : B.BdryVert side) :
    (OutIndex (B.bdrySrc side) (B.bdryDim d side) v ×
      InIndex (B.bdryTgt side) (B.bdryDim d side) v) ≃
    (K.EdgeOutIndex d (B.collarEdge side v) × K.EdgeInIndex d (B.collarEdge side v)) where
  toFun p := (B.toEdgeOutIdx d side v p.1 p.2, B.toEdgeInIdx d side v p.1 p.2)
  invFun q :=
    (fun e =>
      if hm : B.matchesSide side e.1 then
        Fin.cast (congrArg d (B.outSideEquiv_symm_face_inl side v ⟨e, hm⟩))
          (q.1 ((B.outSideEquiv side v).symm (Sum.inl ⟨e, hm⟩)))
      else
        Fin.cast (congrArg d (B.inSideEquiv_symm_face_inr side v ⟨e, hm⟩))
          (q.2 ((B.inSideEquiv side v).symm (Sum.inr ⟨e, hm⟩))),
     fun e =>
      if hm : B.matchesSide side e.1 then
        Fin.cast (congrArg d (B.inSideEquiv_symm_face_inl side v ⟨e, hm⟩))
          (q.2 ((B.inSideEquiv side v).symm (Sum.inl ⟨e, hm⟩)))
      else
        Fin.cast (congrArg d (B.outSideEquiv_symm_face_inr side v ⟨e, hm⟩))
          (q.1 ((B.outSideEquiv side v).symm (Sum.inr ⟨e, hm⟩))))
  left_inv p := by
    rcases p with ⟨a, b⟩
    ext e
    · dsimp only
      split_ifs with hm
      · rw [B.toEdgeOutIdx_eq_inl d side v a b _ ⟨e, hm⟩
          ((B.outSideEquiv side v).apply_symm_apply (Sum.inl ⟨e, hm⟩))]
        rfl
      · rw [B.toEdgeInIdx_eq_inr d side v a b _ ⟨e, hm⟩
          ((B.inSideEquiv side v).apply_symm_apply (Sum.inr ⟨e, hm⟩))]
        rfl
    · dsimp only
      split_ifs with hm
      · rw [B.toEdgeInIdx_eq_inl d side v a b _ ⟨e, hm⟩
          ((B.inSideEquiv side v).apply_symm_apply (Sum.inl ⟨e, hm⟩))]
        rfl
      · rw [B.toEdgeOutIdx_eq_inr d side v a b _ ⟨e, hm⟩
          ((B.outSideEquiv side v).apply_symm_apply (Sum.inr ⟨e, hm⟩))]
        rfl
  right_inv q := by
    rcases q with ⟨x, y⟩
    ext t
    · dsimp only
      cases h : B.outSideEquiv side v t with
      | inl e =>
        rw [B.toEdgeOutIdx_eq_inl d side v _ _ t e h]
        have ht : (B.outSideEquiv side v).symm (Sum.inl e) = t := by
          rw [← h, Equiv.symm_apply_apply]
        simp only [Fin.val_cast, e.2, ↓reduceDIte]
        exact fin_val_congr x ht
      | inr e =>
        rw [B.toEdgeOutIdx_eq_inr d side v _ _ t e h]
        have ht : (B.outSideEquiv side v).symm (Sum.inr e) = t := by
          rw [← h, Equiv.symm_apply_apply]
        simp only [Fin.val_cast, e.2, ↓reduceDIte]
        exact fin_val_congr x ht
    · dsimp only
      cases h : B.inSideEquiv side v t with
      | inl e =>
        rw [B.toEdgeInIdx_eq_inl d side v _ _ t e h]
        have ht : (B.inSideEquiv side v).symm (Sum.inl e) = t := by
          rw [← h, Equiv.symm_apply_apply]
        simp only [Fin.val_cast, e.2, ↓reduceDIte]
        exact fin_val_congr y ht
      | inr e =>
        rw [B.toEdgeInIdx_eq_inr d side v _ _ t e h]
        have ht : (B.inSideEquiv side v).symm (Sum.inr e) = t := by
          rw [← h, Equiv.symm_apply_apply]
        simp only [Fin.val_cast, e.2, ↓reduceDIte]
        exact fin_val_congr y ht

noncomputable def inducedBdryTensor (d : K.Face → ℕ) (side : BdrySide) (v : B.BdryVert side)
    (ι : K.EdgeTensor d (B.collarEdge side v)) :
    VertexTensor (B.bdrySrc side) (B.bdryTgt side) (B.bdryDim d side) v :=
  fun a b => ι (B.boundaryIndexEquiv d side v (a, b)).1 (B.boundaryIndexEquiv d side v (a, b)).2

private lemma prod_split_pred {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f : α → ℂ) :
    (∏ a : α, f a) = (∏ a : {a : α // P a}, f a.1) * (∏ a : {a : α // ¬P a}, f a.1) := by
  let g : {a : α // P a} ⊕ {a : α // ¬P a} → ℂ := Sum.elim (fun a => f a.1) (fun a => f a.1)
  have h1 : (∏ x : {a : α // P a} ⊕ {a : α // ¬P a}, g x) = ∏ a : α, f a :=
    Fintype.prod_equiv (Equiv.sumCompl P) g f (fun x => by cases x <;> rfl)
  exact h1.symm.trans (Fintype.prod_sum_type g)

theorem boundary_factor_eq {G : Type*} [Group G] (d : K.Face → ℕ)
    (ρ : ∀ f, G →* Matrix (Fin (d f)) (Fin (d f)) ℂ) (side : BdrySide) (v : B.BdryVert side)
    (g : G) (a a' : OutIndex (B.bdrySrc side) (B.bdryDim d side) v)
    (b b' : InIndex (B.bdryTgt side) (B.bdryDim d side) v) :
    (∏ e : {e : B.BdryEdge side // B.bdrySrc side e = v}, B.bdryRep d ρ side e g (a e) (a' e)) *
      (∏ e : {e : B.BdryEdge side // B.bdryTgt side e = v},
        B.bdryRep d ρ side e g⁻¹ (b' e) (b e)) =
    (∏ t : K.OutSide (B.collarEdge side v),
        ρ t.1.1 g ((B.boundaryIndexEquiv d side v (a, b)).1 t)
          ((B.boundaryIndexEquiv d side v (a', b')).1 t)) *
      (∏ t : K.InSide (B.collarEdge side v),
        ρ t.1.1 g⁻¹ ((B.boundaryIndexEquiv d side v (a', b')).2 t)
          ((B.boundaryIndexEquiv d side v (a, b)).2 t)) := by
  have hout :
      (∏ t : K.OutSide (B.collarEdge side v),
          ρ t.1.1 g ((B.boundaryIndexEquiv d side v (a, b)).1 t)
            ((B.boundaryIndexEquiv d side v (a', b')).1 t)) =
      (∏ e : {e : {e : B.BdryEdge side // B.bdrySrc side e = v} // B.matchesSide side e.1},
          B.bdryRep d ρ side e.1.1 g (a e.1) (a' e.1)) *
        (∏ e : {e : {e : B.BdryEdge side // B.bdryTgt side e = v} // ¬B.matchesSide side e.1},
          B.bdryRep d ρ side e.1.1 g⁻¹ (b' e.1) (b e.1)) := by
    let fOut :
        {e : {e : B.BdryEdge side // B.bdrySrc side e = v} // B.matchesSide side e.1} ⊕
        {e : {e : B.BdryEdge side // B.bdryTgt side e = v} // ¬B.matchesSide side e.1} → ℂ :=
      Sum.elim
        (fun e => B.bdryRep d ρ side e.1.1 g (a e.1) (a' e.1))
        (fun e => B.bdryRep d ρ side e.1.1 g⁻¹ (b' e.1) (b e.1))
    refine (Fintype.prod_equiv (B.outSideEquiv side v) _ fOut fun t => ?_).trans
      (Fintype.prod_sum_type fOut)
    dsimp only [boundaryIndexEquiv, Equiv.coe_fn_mk, fOut]
    cases h : B.outSideEquiv side v t with
    | inl e =>
      have hf : B.uniqueFace e.1.1.1 (B.sideEdge_isFree e.1.1.2) = t.1.1 := by
        simpa [h] using B.outSideEquiv_face side v t
      rw [B.toEdgeOutIdx_eq_inl d side v a b t e h, B.toEdgeOutIdx_eq_inl d side v a' b' t e h]
      simp only [Sum.elim_inl]
      rw [rep_cast_apply d ρ hf g (a e.1) (a' e.1)]
      simp [bdryRep, e.2]
    | inr e =>
      have hf : B.uniqueFace e.1.1.1 (B.sideEdge_isFree e.1.1.2) = t.1.1 := by
        simpa [h] using B.outSideEquiv_face side v t
      rw [B.toEdgeOutIdx_eq_inr d side v a b t e h, B.toEdgeOutIdx_eq_inr d side v a' b' t e h]
      simp only [Sum.elim_inr]
      rw [rep_cast_apply d ρ hf g (b e.1) (b' e.1)]
      simp [bdryRep, e.2, dualRep_inv_apply]
  have hin :
      (∏ t : K.InSide (B.collarEdge side v),
          ρ t.1.1 g⁻¹ ((B.boundaryIndexEquiv d side v (a', b')).2 t)
            ((B.boundaryIndexEquiv d side v (a, b)).2 t)) =
      (∏ e : {e : {e : B.BdryEdge side // B.bdryTgt side e = v} // B.matchesSide side e.1},
          B.bdryRep d ρ side e.1.1 g⁻¹ (b' e.1) (b e.1)) *
        (∏ e : {e : {e : B.BdryEdge side // B.bdrySrc side e = v} // ¬B.matchesSide side e.1},
          B.bdryRep d ρ side e.1.1 g (a e.1) (a' e.1)) := by
    let fIn :
        {e : {e : B.BdryEdge side // B.bdryTgt side e = v} // B.matchesSide side e.1} ⊕
        {e : {e : B.BdryEdge side // B.bdrySrc side e = v} // ¬B.matchesSide side e.1} → ℂ :=
      Sum.elim
        (fun e => B.bdryRep d ρ side e.1.1 g⁻¹ (b' e.1) (b e.1))
        (fun e => B.bdryRep d ρ side e.1.1 g (a e.1) (a' e.1))
    refine (Fintype.prod_equiv (B.inSideEquiv side v) _ fIn fun t => ?_).trans
      (Fintype.prod_sum_type fIn)
    dsimp only [boundaryIndexEquiv, Equiv.coe_fn_mk, fIn]
    cases h : B.inSideEquiv side v t with
    | inl e =>
      have hf : B.uniqueFace e.1.1.1 (B.sideEdge_isFree e.1.1.2) = t.1.1 := by
        simpa [h] using B.inSideEquiv_face side v t
      rw [B.toEdgeInIdx_eq_inl d side v a' b' t e h, B.toEdgeInIdx_eq_inl d side v a b t e h]
      simp only [Sum.elim_inl]
      rw [rep_cast_apply d ρ hf g⁻¹ (b' e.1) (b e.1)]
      simp [bdryRep, e.2]
    | inr e =>
      have hf : B.uniqueFace e.1.1.1 (B.sideEdge_isFree e.1.1.2) = t.1.1 := by
        simpa [h] using B.inSideEquiv_face side v t
      rw [B.toEdgeInIdx_eq_inr d side v a' b' t e h, B.toEdgeInIdx_eq_inr d side v a b t e h]
      simp only [Sum.elim_inr]
      rw [rep_cast_apply d ρ hf g⁻¹ (a' e.1) (a e.1)]
      simp [bdryRep, e.2, dualRep_apply]
  rw [hout, hin,
    prod_split_pred (fun e : {e : B.BdryEdge side // B.bdrySrc side e = v} => B.matchesSide side e.1),
    prod_split_pred (fun e : {e : B.BdryEdge side // B.bdryTgt side e = v} => B.matchesSide side e.1)]
  exact mul4_rearr _ _ _ _

theorem inducedBdryTensor_isIntertwiner_iff {G : Type*} [Group G] (d : K.Face → ℕ)
    (ρ : ∀ f, G →* Matrix (Fin (d f)) (Fin (d f)) ℂ) (side : BdrySide) (v : B.BdryVert side)
    (ι : K.EdgeTensor d (B.collarEdge side v)) :
    IsIntertwiner (B.bdrySrc side) (B.bdryTgt side) (B.bdryDim d side)
        (B.bdryRep d ρ side) v (B.inducedBdryTensor d side v ι) ↔
      K.IsEdgeIntertwiner d ρ (B.collarEdge side v) ι := by
  constructor
  · intro hB g x' y'
    let p' := (B.boundaryIndexEquiv d side v).symm (x', y')
    have hp' : B.boundaryIndexEquiv d side v p' = (x', y') :=
      (B.boundaryIndexEquiv d side v).apply_symm_apply (x', y')
    have h1 := hB g p'.1 p'.2
    have hsum :
        (∑ x : K.EdgeOutIndex d (B.collarEdge side v),
          ∑ y : K.EdgeInIndex d (B.collarEdge side v),
            (∏ s : K.OutSide (B.collarEdge side v), ρ s.1.1 g (x s) (x' s)) *
              (∏ s : K.InSide (B.collarEdge side v), ρ s.1.1 g⁻¹ (y' s) (y s)) * ι x y) =
        ∑ a : OutIndex (B.bdrySrc side) (B.bdryDim d side) v,
          ∑ b : InIndex (B.bdryTgt side) (B.bdryDim d side) v,
            (∏ e : {e : B.BdryEdge side // B.bdrySrc side e = v},
                B.bdryRep d ρ side e g (a e) (p'.1 e)) *
              (∏ e : {e : B.BdryEdge side // B.bdryTgt side e = v},
                B.bdryRep d ρ side e g⁻¹ (p'.2 e) (b e)) *
              B.inducedBdryTensor d side v ι a b := by
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv (B.boundaryIndexEquiv d side v) _ _ fun p => ?_).symm
      rcases p with ⟨a, b⟩
      rw [B.boundary_factor_eq d ρ side v g a p'.1 b p'.2, hp']
      rfl
    rw [hsum, h1]
    unfold inducedBdryTensor
    rw [hp']
  · intro hE g a' b'
    have hsum :
        (∑ a : OutIndex (B.bdrySrc side) (B.bdryDim d side) v,
          ∑ b : InIndex (B.bdryTgt side) (B.bdryDim d side) v,
            (∏ e : {e : B.BdryEdge side // B.bdrySrc side e = v},
                B.bdryRep d ρ side e g (a e) (a' e)) *
              (∏ e : {e : B.BdryEdge side // B.bdryTgt side e = v},
                B.bdryRep d ρ side e g⁻¹ (b' e) (b e)) *
              B.inducedBdryTensor d side v ι a b) =
        ∑ x : K.EdgeOutIndex d (B.collarEdge side v),
          ∑ y : K.EdgeInIndex d (B.collarEdge side v),
            (∏ s : K.OutSide (B.collarEdge side v),
                ρ s.1.1 g (x s) ((B.boundaryIndexEquiv d side v (a', b')).1 s)) *
              (∏ s : K.InSide (B.collarEdge side v),
                ρ s.1.1 g⁻¹ ((B.boundaryIndexEquiv d side v (a', b')).2 s) (y s)) * ι x y := by
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (B.boundaryIndexEquiv d side v) _ _ fun p => ?_
      rcases p with ⟨a, b⟩
      rw [B.boundary_factor_eq d ρ side v g a a' b b']
      rfl
    rw [hsum]
    exact hE g (B.boundaryIndexEquiv d side v (a', b')).1
      (B.boundaryIndexEquiv d side v (a', b')).2

end CollaredBoundary

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure LabelledSpinFoam (G : Type*) [Group G] where
  complex : OrientedTwoComplex
  boundary : CollaredBoundary complex
  faceDim : complex.Face → ℕ
  faceRep : ∀ f, G →* Matrix (Fin (faceDim f)) (Fin (faceDim f)) ℂ
  edgeTensor : ∀ e, ¬boundary.isFree e → complex.EdgeTensor faceDim e
  edgeIntertwiner : ∀ e (he : ¬boundary.isFree e),
    complex.IsEdgeIntertwiner faceDim faceRep e (edgeTensor e he)

namespace LabelledSpinFoam

variable {G : Type*} [Group G]

noncomputable def bdryTensor (F : LabelledSpinFoam G) (side : BdrySide)
    (v : F.boundary.BdryVert side) :
    VertexTensor (F.boundary.bdrySrc side) (F.boundary.bdryTgt side)
      (F.boundary.bdryDim F.faceDim side) v :=
  F.boundary.inducedBdryTensor F.faceDim side v
    (F.edgeTensor (F.boundary.collarEdge side v) (F.boundary.collarEdge_nonfree side v))

theorem bdryTensor_isIntertwiner (F : LabelledSpinFoam G) (side : BdrySide)
    (v : F.boundary.BdryVert side) :
    IsIntertwiner (F.boundary.bdrySrc side) (F.boundary.bdryTgt side)
      (F.boundary.bdryDim F.faceDim side) (F.boundary.bdryRep F.faceDim F.faceRep side) v
      (F.bdryTensor side v) :=
  (F.boundary.inducedBdryTensor_isIntertwiner_iff F.faceDim F.faceRep side v _).mpr
    (F.edgeIntertwiner (F.boundary.collarEdge side v) (F.boundary.collarEdge_nonfree side v))

noncomputable def boundarySpinNetwork (F : LabelledSpinFoam G) (side : BdrySide) :
    SpinNetworkData G where
  Vertex := F.boundary.BdryVert side
  Edge := F.boundary.BdryEdge side
  src := F.boundary.bdrySrc side
  tgt := F.boundary.bdryTgt side
  dim := F.boundary.bdryDim F.faceDim side
  rep := F.boundary.bdryRep F.faceDim F.faceRep side
  intertwiner := F.bdryTensor side
  isIntertwiner := F.bdryTensor_isIntertwiner side

noncomputable abbrev sourceBoundary (F : LabelledSpinFoam G) : SpinNetworkData G :=
  F.boundarySpinNetwork .source

noncomputable abbrev targetBoundary (F : LabelledSpinFoam G) : SpinNetworkData G :=
  F.boundarySpinNetwork .target

theorem boundarySpinNetwork_gaugeTransform (F : LabelledSpinFoam G) (side : BdrySide)
    (g : F.boundary.BdryVert side → G) (h : F.boundary.BdryEdge side → G) :
    (F.boundarySpinNetwork side).eval
        (gaugeTransform (F.boundary.bdrySrc side) (F.boundary.bdryTgt side) g h) =
      (F.boundarySpinNetwork side).eval h :=
  (F.boundarySpinNetwork side).eval_gaugeTransform g h

private lemma dualRep_mem_unitaryGroup {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* Matrix (Fin n) (Fin n) ℂ)
    (hU : ∀ g, ρ g ∈ Matrix.unitaryGroup (Fin n) ℂ) (g : G) :
    dualRep ρ g ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hmul : Matrix.conjTranspose (ρ g⁻¹).transpose = (Matrix.conjTranspose (ρ g⁻¹)).transpose :=
    rfl
  change Matrix.conjTranspose (ρ g⁻¹).transpose * (ρ g⁻¹).transpose = 1
  rw [hmul, ← Matrix.transpose_mul]
  change (ρ g⁻¹ * star (ρ g⁻¹)).transpose = 1
  rw [(Matrix.mem_unitaryGroup_iff).mp (hU g⁻¹), Matrix.transpose_one]

theorem bdryRep_unitary (F : LabelledSpinFoam G)
    (hU : ∀ f g, F.faceRep f g ∈ Matrix.unitaryGroup (Fin (F.faceDim f)) ℂ)
    (side : BdrySide) (e : (F.boundarySpinNetwork side).Edge) (g : G) :
    (F.boundarySpinNetwork side).rep e g ∈
      Matrix.unitaryGroup (Fin ((F.boundarySpinNetwork side).dim e)) ℂ := by
  change F.boundary.bdryRep F.faceDim F.faceRep side e g ∈
    Matrix.unitaryGroup (Fin (F.faceDim (F.boundary.uniqueFace e.1 (F.boundary.sideEdge_isFree e.2)))) ℂ
  unfold CollaredBoundary.bdryRep
  split_ifs
  · exact hU _ g
  · exact dualRep_mem_unitaryGroup (F.faceRep _) (hU _) g

noncomputable def fullOrientedBoundary (F : LabelledSpinFoam G)
    (hU : ∀ f g, F.faceRep f g ∈ Matrix.unitaryGroup (Fin (F.faceDim f)) ℂ) :
    SpinNetworkData G :=
  (F.sourceBoundary.dual (F.bdryRep_unitary hU .source)).tensor F.targetBoundary

theorem fullOrientedBoundary_eval (F : LabelledSpinFoam G)
    (hU : ∀ f g, F.faceRep f g ∈ Matrix.unitaryGroup (Fin (F.faceDim f)) ℂ)
    (h₁ : F.sourceBoundary.Edge → G) (h₂ : F.targetBoundary.Edge → G) :
    (F.fullOrientedBoundary hU).eval (Sum.elim h₁ h₂) =
      star (F.sourceBoundary.eval h₁) * F.targetBoundary.eval h₂ := by
  unfold fullOrientedBoundary
  refine (SpinNetworkData.tensor_eval (F.sourceBoundary.dual (F.bdryRep_unitary hU .source))
    F.targetBoundary h₁ h₂).trans ?_
  rw [SpinNetworkData.dual_eval]

end LabelledSpinFoam

end PhysProof.Pregeometry.SpinfoamBoundary

assert_pure_kernel PhysProof.Pregeometry.SpinfoamBoundary.SpinNetworkData.eval_gaugeTransform
assert_pure_kernel PhysProof.Pregeometry.SpinfoamBoundary.SpinNetworkData.dual_eval
assert_pure_kernel PhysProof.Pregeometry.SpinfoamBoundary.SpinNetworkData.tensor_eval
assert_pure_kernel PhysProof.Pregeometry.SpinfoamBoundary.SpinNetworkIso.eval_eq
assert_pure_kernel PhysProof.Pregeometry.SpinfoamBoundary.CollaredBoundary.freeEdge_faceIncidenceCount_eq_one
assert_pure_kernel PhysProof.Pregeometry.SpinfoamBoundary.CollaredBoundary.boundary_factor_eq
assert_pure_kernel PhysProof.Pregeometry.SpinfoamBoundary.CollaredBoundary.inducedBdryTensor_isIntertwiner_iff
assert_pure_kernel PhysProof.Pregeometry.SpinfoamBoundary.LabelledSpinFoam.bdryTensor_isIntertwiner
assert_pure_kernel PhysProof.Pregeometry.SpinfoamBoundary.LabelledSpinFoam.boundarySpinNetwork_gaugeTransform
assert_pure_kernel PhysProof.Pregeometry.SpinfoamBoundary.LabelledSpinFoam.bdryRep_unitary
assert_pure_kernel PhysProof.Pregeometry.SpinfoamBoundary.LabelledSpinFoam.fullOrientedBoundary_eval
assert_no_sorry PhysProof.Pregeometry.SpinfoamBoundary.SpinNetworkData.eval_gaugeTransform
assert_no_sorry PhysProof.Pregeometry.SpinfoamBoundary.SpinNetworkData.dual_eval
assert_no_sorry PhysProof.Pregeometry.SpinfoamBoundary.SpinNetworkData.tensor_eval
assert_no_sorry PhysProof.Pregeometry.SpinfoamBoundary.SpinNetworkIso.eval_eq
assert_no_sorry PhysProof.Pregeometry.SpinfoamBoundary.CollaredBoundary.freeEdge_faceIncidenceCount_eq_one
assert_no_sorry PhysProof.Pregeometry.SpinfoamBoundary.CollaredBoundary.boundary_factor_eq
assert_no_sorry PhysProof.Pregeometry.SpinfoamBoundary.CollaredBoundary.inducedBdryTensor_isIntertwiner_iff
assert_no_sorry PhysProof.Pregeometry.SpinfoamBoundary.LabelledSpinFoam.bdryTensor_isIntertwiner
assert_no_sorry PhysProof.Pregeometry.SpinfoamBoundary.LabelledSpinFoam.boundarySpinNetwork_gaugeTransform
assert_no_sorry PhysProof.Pregeometry.SpinfoamBoundary.LabelledSpinFoam.bdryRep_unitary
assert_no_sorry PhysProof.Pregeometry.SpinfoamBoundary.LabelledSpinFoam.fullOrientedBoundary_eval
