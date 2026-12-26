import PhysProof.Foundations.Pregeometry.SpinfoamBoundary
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Spinfoam Cylinder and Gluing — Cylinder lifts, boundary-matched 2-complex gluing preserving outer boundary evaluations, and an unlabelled state-sum bridge to Foam cylinder and glue laws via seam-continuous amplitudes. -/

open scoped BigOperators

namespace PhysProof.Pregeometry.SpinfoamBoundary

open PhysProof.Pregeometry
open PhysProof.Pregeometry.SpinNetworkFunction

private lemma fin_val_eq_of_eq {ι : Type*} {d : ι → ℕ} (a : ∀ i, Fin (d i))
    {i j : ι} (h : i = j) : (a i).val = (a j).val := by
  subst h
  rfl

private lemma fintype_sum_eq {α : Type*} (i₁ i₂ : Fintype α) (f : α → ℂ) :
    @Finset.sum α ℂ _ (@Finset.univ α i₁) f = @Finset.sum α ℂ _ (@Finset.univ α i₂) f := by
  congr 1
  exact congrArg (@Finset.univ α) (Subsingleton.elim i₁ i₂)

private def cylFaceEdge {V E : Type} (src tgt : E → V) (e : E) : Fin 4 → (E ⊕ E) ⊕ V
  | ⟨0, _⟩ => Sum.inl (Sum.inl e)
  | ⟨1, _⟩ => Sum.inr (tgt e)
  | ⟨2, _⟩ => Sum.inl (Sum.inr e)
  | ⟨3, _⟩ => Sum.inr (src e)

private def cylFaceVert {V E : Type} (src tgt : E → V) (e : E) : Fin 4 → V ⊕ V
  | ⟨0, _⟩ => Sum.inl (src e)
  | ⟨1, _⟩ => Sum.inl (tgt e)
  | ⟨2, _⟩ => Sum.inr (tgt e)
  | ⟨3, _⟩ => Sum.inr (src e)

private def cylFaceOrient : Fin 4 → Orient
  | ⟨0, _⟩ => .incoming
  | ⟨1, _⟩ => .incoming
  | ⟨2, _⟩ => .outgoing
  | ⟨3, _⟩ => .outgoing

def cylinderComplex (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V) : OrientedTwoComplex where
  Vertex := V ⊕ V
  Edge := (E ⊕ E) ⊕ V
  Face := E
  edgeSrc
    | Sum.inl (Sum.inl e) => Sum.inl (src e)
    | Sum.inl (Sum.inr e) => Sum.inr (src e)
    | Sum.inr v => Sum.inl v
  edgeTgt
    | Sum.inl (Sum.inl e) => Sum.inl (tgt e)
    | Sum.inl (Sum.inr e) => Sum.inr (tgt e)
    | Sum.inr v => Sum.inr v
  faceLen _ := 4
  faceLen_pos _ := by decide
  faceEdge := cylFaceEdge src tgt
  faceVert := cylFaceVert src tgt
  faceOrient _ := cylFaceOrient
  face_boundary_consistent e i := by
    fin_cases i <;> exact ⟨rfl, rfl⟩

instance instDecCylSideEdge {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {src tgt : E → V} (s : (cylinderComplex V E src tgt).FaceSide) (e : (E ⊕ E) ⊕ V) :
    Decidable ((cylinderComplex V E src tgt).sideEdge s = e) :=
  (cylinderComplex V E src tgt).decE _ e

private def cylIsSourceEdge {V E : Type} : (E ⊕ E) ⊕ V → Prop
  | Sum.inl (Sum.inl _) => True
  | _ => False

private def cylIsTargetEdge {V E : Type} : (E ⊕ E) ⊕ V → Prop
  | Sum.inl (Sum.inr _) => True
  | _ => False

private def cylIsSourceVert {V : Type} : V ⊕ V → Prop
  | Sum.inl _ => True
  | Sum.inr _ => False

private def cylIsTargetVert {V : Type} : V ⊕ V → Prop
  | Sum.inl _ => False
  | Sum.inr _ => True

@[instance_reducible]
private def decCylSourceEdge {V E : Type} : DecidablePred (cylIsSourceEdge (V := V) (E := E))
  | Sum.inl (Sum.inl _) => isTrue trivial
  | Sum.inl (Sum.inr _) => isFalse id
  | Sum.inr _ => isFalse id

@[instance_reducible]
private def decCylTargetEdge {V E : Type} : DecidablePred (cylIsTargetEdge (V := V) (E := E))
  | Sum.inl (Sum.inl _) => isFalse id
  | Sum.inl (Sum.inr _) => isTrue trivial
  | Sum.inr _ => isFalse id

@[instance_reducible]
private def decCylSourceVert {V : Type} : DecidablePred (cylIsSourceVert (V := V))
  | Sum.inl _ => isTrue trivial
  | Sum.inr _ => isFalse id

@[instance_reducible]
private def decCylTargetVert {V : Type} : DecidablePred (cylIsTargetVert (V := V))
  | Sum.inl _ => isFalse id
  | Sum.inr _ => isTrue trivial

def cylinderBoundary (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V) : CollaredBoundary (cylinderComplex V E src tgt) where
  isSourceEdge := cylIsSourceEdge
  isTargetEdge := cylIsTargetEdge
  isSourceVert := cylIsSourceVert
  isTargetVert := cylIsTargetVert
  decSourceEdge := decCylSourceEdge
  decTargetEdge := decCylTargetEdge
  decSourceVert := decCylSourceVert
  decTargetVert := decCylTargetVert
  edges_disjoint e := by
    rcases e with (e | e) | v <;> simp [cylIsSourceEdge, cylIsTargetEdge]
  verts_disjoint v := by
    rcases v with v | v <;> simp [cylIsSourceVert, cylIsTargetVert]
  source_edges_in_verts e he := by
    rcases e with (e | e) | v
    · exact ⟨trivial, trivial⟩
    · exact False.elim he
    · exact False.elim he
  target_edges_in_verts e he := by
    rcases e with (e | e) | v
    · exact False.elim he
    · exact ⟨trivial, trivial⟩
    · exact False.elim he
  free_unique_side e he := by
    rcases e with (e | e) | v
    · refine ⟨⟨e, (0 : Fin 4)⟩, rfl, ?_⟩
      rintro ⟨e', i⟩ hi
      fin_cases i
      · have h1 : e' = e := Sum.inl.inj (Sum.inl.inj hi)
        subst h1
        rfl
      · exact absurd hi (by simp [OrientedTwoComplex.sideEdge, cylinderComplex, cylFaceEdge])
      · exact absurd hi (by simp [OrientedTwoComplex.sideEdge, cylinderComplex, cylFaceEdge])
      · exact absurd hi (by simp [OrientedTwoComplex.sideEdge, cylinderComplex, cylFaceEdge])
    · refine ⟨⟨e, (2 : Fin 4)⟩, rfl, ?_⟩
      rintro ⟨e', i⟩ hi
      fin_cases i
      · exact absurd hi (by simp [OrientedTwoComplex.sideEdge, cylinderComplex, cylFaceEdge])
      · exact absurd hi (by simp [OrientedTwoComplex.sideEdge, cylinderComplex, cylFaceEdge])
      · have h1 : e' = e := Sum.inr.inj (Sum.inl.inj hi)
        subst h1
        rfl
      · exact absurd hi (by simp [OrientedTwoComplex.sideEdge, cylinderComplex, cylFaceEdge])
    · exact absurd he (by simp [cylIsSourceEdge, cylIsTargetEdge])
  source_unique_collar v hv := by
    rcases v with v | v
    · refine ⟨Sum.inr v, ⟨by simp [cylIsSourceEdge, cylIsTargetEdge], Or.inl rfl⟩, ?_⟩
      rintro ((e | e) | w) ⟨hnf, hi⟩
      · exact absurd (Or.inl trivial) hnf
      · exact absurd (Or.inr trivial) hnf
      · rcases hi with h | h
        · exact congrArg Sum.inr (Sum.inl.inj h)
        · exact absurd h (by simp [cylinderComplex])
    · exact False.elim hv
  target_unique_collar v hv := by
    rcases v with v | v
    · exact False.elim hv
    · refine ⟨Sum.inr v, ⟨by simp [cylIsSourceEdge, cylIsTargetEdge], Or.inr rfl⟩, ?_⟩
      rintro ((e | e) | w) ⟨hnf, hi⟩
      · exact absurd (Or.inl trivial) hnf
      · exact absurd (Or.inr trivial) hnf
      · rcases hi with h | h
        · exact absurd h (by simp [cylinderComplex])
        · exact congrArg Sum.inr (Sum.inr.inj h)
  source_collar_dir v hv e hnf hi := by
    rcases v with v | v
    · rcases e with (e | e) | w
      · exact absurd (Or.inl trivial) hnf
      · exact absurd (Or.inr trivial) hnf
      · rcases hi with h | h
        · exact ⟨h, by simp [cylinderComplex]⟩
        · exact absurd h (by simp [cylinderComplex])
    · exact False.elim hv
  target_collar_dir v hv e hnf hi := by
    rcases v with v | v
    · exact False.elim hv
    · rcases e with (e | e) | w
      · exact absurd (Or.inl trivial) hnf
      · exact absurd (Or.inr trivial) hnf
      · rcases hi with h | h
        · exact absurd h (by simp [cylinderComplex])
        · exact ⟨h, by simp [cylinderComplex]⟩
  free_side_neighbors_nonfree s hs := by
    rcases s with ⟨e, i⟩
    fin_cases i
    · exact ⟨by simp [OrientedTwoComplex.prevSide, OrientedTwoComplex.sideEdge, cylinderComplex,
        cylFaceEdge, cylIsSourceEdge, cylIsTargetEdge],
        by simp [OrientedTwoComplex.nextSide, OrientedTwoComplex.sideEdge, cylinderComplex,
        cylFaceEdge, cylIsSourceEdge, cylIsTargetEdge]⟩
    · exact absurd hs (by simp [OrientedTwoComplex.sideEdge, cylinderComplex, cylFaceEdge,
        cylIsSourceEdge, cylIsTargetEdge])
    · exact ⟨by simp [OrientedTwoComplex.prevSide, OrientedTwoComplex.sideEdge, cylinderComplex,
        cylFaceEdge, cylIsSourceEdge, cylIsTargetEdge],
        by simp [OrientedTwoComplex.nextSide, OrientedTwoComplex.sideEdge, cylinderComplex,
        cylFaceEdge, cylIsSourceEdge, cylIsTargetEdge]⟩
    · exact absurd hs (by simp [OrientedTwoComplex.sideEdge, cylinderComplex, cylFaceEdge,
        cylIsSourceEdge, cylIsTargetEdge])
  collar_side_neighbor_free v _ t hnf := by
    rcases t with ⟨e, i⟩
    fin_cases i
    · exact absurd (Or.inl trivial) hnf
    · exact ⟨fun _ => Or.inl (by simp [OrientedTwoComplex.prevSide, OrientedTwoComplex.sideEdge,
        cylinderComplex, cylFaceEdge, cylIsSourceEdge]),
        fun _ => Or.inr (by simp [OrientedTwoComplex.nextSide, OrientedTwoComplex.sideEdge,
        cylinderComplex, cylFaceEdge, cylIsTargetEdge])⟩
    · exact absurd (Or.inr trivial) hnf
    · exact ⟨fun _ => Or.inr (by simp [OrientedTwoComplex.prevSide, OrientedTwoComplex.sideEdge,
        cylinderComplex, cylFaceEdge, cylIsTargetEdge]),
        fun _ => Or.inl (by simp [OrientedTwoComplex.nextSide, OrientedTwoComplex.sideEdge,
        cylinderComplex, cylFaceEdge, cylIsSourceEdge])⟩

private def cylOutSideEquiv {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V) (v : V) :
    (cylinderComplex V E src tgt).OutSide (Sum.inr v) ≃ {e : E // src e = v} where
  toFun t :=
    match t with
    | ⟨⟨_, ⟨0, _⟩⟩, h⟩ => absurd h.2 (by intro ho; cases ho)
    | ⟨⟨_, ⟨1, _⟩⟩, h⟩ => absurd h.2 (by intro ho; cases ho)
    | ⟨⟨_, ⟨2, _⟩⟩, h⟩ => absurd h.1 (by simp [OrientedTwoComplex.sideEdge, cylinderComplex, cylFaceEdge])
    | ⟨⟨e, ⟨3, _⟩⟩, h⟩ => ⟨e, Sum.inr.inj h.1⟩
  invFun e := ⟨⟨e.val, (3 : Fin 4)⟩, congrArg Sum.inr e.property, rfl⟩
  left_inv t := by
    rcases t with ⟨⟨e, i⟩, h1, h2⟩
    fin_cases i
    · exact absurd h2 (by intro ho; cases ho)
    · exact absurd h2 (by intro ho; cases ho)
    · exact absurd h1 (by simp [OrientedTwoComplex.sideEdge, cylinderComplex, cylFaceEdge])
    · rfl
  right_inv _ := rfl

private def cylInSideEquiv {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (src tgt : E → V) (v : V) :
    (cylinderComplex V E src tgt).InSide (Sum.inr v) ≃ {e : E // tgt e = v} where
  toFun t :=
    match t with
    | ⟨⟨_, ⟨0, _⟩⟩, h⟩ => absurd h.1 (by simp [OrientedTwoComplex.sideEdge, cylinderComplex, cylFaceEdge])
    | ⟨⟨e, ⟨1, _⟩⟩, h⟩ => ⟨e, Sum.inr.inj h.1⟩
    | ⟨⟨_, ⟨2, _⟩⟩, h⟩ => absurd h.2 (by intro ho; cases ho)
    | ⟨⟨_, ⟨3, _⟩⟩, h⟩ => absurd h.2 (by intro ho; cases ho)
  invFun e := ⟨⟨e.val, (1 : Fin 4)⟩, congrArg Sum.inr e.property, rfl⟩
  left_inv t := by
    rcases t with ⟨⟨e, i⟩, h1, h2⟩
    fin_cases i
    · exact absurd h1 (by simp [OrientedTwoComplex.sideEdge, cylinderComplex, cylFaceEdge])
    · rfl
    · exact absurd h2 (by intro ho; cases ho)
    · exact absurd h2 (by intro ho; cases ho)
  right_inv _ := rfl

private def cylOutIdxEquiv {G : Type*} [Group G] (Ψ : SpinNetworkData G) (v : Ψ.Vertex) :
    (cylinderComplex Ψ.Vertex Ψ.Edge Ψ.src Ψ.tgt).EdgeOutIndex Ψ.dim (Sum.inr v) ≃
      OutIndex Ψ.src Ψ.dim v where
  toFun x e := x ((cylOutSideEquiv Ψ.src Ψ.tgt v).symm e)
  invFun a t :=
    match t with
    | ⟨⟨_, ⟨0, _⟩⟩, h⟩ => absurd h.2 (by intro ho; cases ho)
    | ⟨⟨_, ⟨1, _⟩⟩, h⟩ => absurd h.2 (by intro ho; cases ho)
    | ⟨⟨_, ⟨2, _⟩⟩, h⟩ => absurd h.1 (by simp [OrientedTwoComplex.sideEdge, cylinderComplex, cylFaceEdge])
    | ⟨⟨e, ⟨3, _⟩⟩, h⟩ => a ⟨e, Sum.inr.inj h.1⟩
  left_inv x := by
    funext t
    rcases t with ⟨⟨e, i⟩, h1, h2⟩
    fin_cases i
    · exact absurd h2 (by intro ho; cases ho)
    · exact absurd h2 (by intro ho; cases ho)
    · exact absurd h1 (by simp [OrientedTwoComplex.sideEdge, cylinderComplex, cylFaceEdge])
    · rfl
  right_inv _ := rfl

private def cylInIdxEquiv {G : Type*} [Group G] (Ψ : SpinNetworkData G) (v : Ψ.Vertex) :
    (cylinderComplex Ψ.Vertex Ψ.Edge Ψ.src Ψ.tgt).EdgeInIndex Ψ.dim (Sum.inr v) ≃
      InIndex Ψ.tgt Ψ.dim v where
  toFun y e := y ((cylInSideEquiv Ψ.src Ψ.tgt v).symm e)
  invFun b t :=
    match t with
    | ⟨⟨_, ⟨0, _⟩⟩, h⟩ => absurd h.1 (by simp [OrientedTwoComplex.sideEdge, cylinderComplex, cylFaceEdge])
    | ⟨⟨e, ⟨1, _⟩⟩, h⟩ => b ⟨e, Sum.inr.inj h.1⟩
    | ⟨⟨_, ⟨2, _⟩⟩, h⟩ => absurd h.2 (by intro ho; cases ho)
    | ⟨⟨_, ⟨3, _⟩⟩, h⟩ => absurd h.2 (by intro ho; cases ho)
  left_inv y := by
    funext t
    rcases t with ⟨⟨e, i⟩, h1, h2⟩
    fin_cases i
    · exact absurd h1 (by simp [OrientedTwoComplex.sideEdge, cylinderComplex, cylFaceEdge])
    · rfl
    · exact absurd h2 (by intro ho; cases ho)
    · exact absurd h2 (by intro ho; cases ho)
  right_inv _ := rfl

def cylinderSpinFoam {G : Type*} [Group G] (Ψ : SpinNetworkData G) : LabelledSpinFoam G where
  complex := cylinderComplex Ψ.Vertex Ψ.Edge Ψ.src Ψ.tgt
  boundary := cylinderBoundary Ψ.Vertex Ψ.Edge Ψ.src Ψ.tgt
  faceDim := Ψ.dim
  faceRep := Ψ.rep
  edgeTensor e he :=
    match e, he with
    | Sum.inl (Sum.inl _), he => absurd (Or.inl trivial) he
    | Sum.inl (Sum.inr _), he => absurd (Or.inr trivial) he
    | Sum.inr v, _ => fun x y => Ψ.intertwiner v (cylOutIdxEquiv Ψ v x) (cylInIdxEquiv Ψ v y)
  edgeIntertwiner e he := by
    rcases e with (e | e) | v
    · exact absurd (Or.inl trivial) he
    · exact absurd (Or.inr trivial) he
    · intro g x' y'
      refine (Fintype.sum_equiv (cylOutIdxEquiv Ψ v) _
        (fun a => ∑ b : InIndex Ψ.tgt Ψ.dim v,
          (∏ e : {e : Ψ.Edge // Ψ.src e = v}, Ψ.rep e.val g (a e) (cylOutIdxEquiv Ψ v x' e)) *
            (∏ e : {e : Ψ.Edge // Ψ.tgt e = v}, Ψ.rep e.val g⁻¹ (cylInIdxEquiv Ψ v y' e) (b e)) *
            Ψ.intertwiner v a b) ?_).trans
        (Ψ.isIntertwiner v g (cylOutIdxEquiv Ψ v x') (cylInIdxEquiv Ψ v y'))
      intro x
      refine Fintype.sum_equiv (cylInIdxEquiv Ψ v) _ _ fun y => ?_
      have h1 :
          (∏ s : (cylinderComplex Ψ.Vertex Ψ.Edge Ψ.src Ψ.tgt).OutSide (Sum.inr v),
              Ψ.rep s.val.fst g (x s) (x' s)) =
          ∏ e : {e : Ψ.Edge // Ψ.src e = v},
              Ψ.rep e.val g (cylOutIdxEquiv Ψ v x e) (cylOutIdxEquiv Ψ v x' e) := by
        refine Fintype.prod_equiv (cylOutSideEquiv Ψ.src Ψ.tgt v) _ _ ?_
        rintro ⟨⟨e, i⟩, h1, h2⟩
        fin_cases i
        · exact absurd h2 (by intro ho; cases ho)
        · exact absurd h2 (by intro ho; cases ho)
        · exact absurd h1 (by simp [OrientedTwoComplex.sideEdge, cylinderComplex, cylFaceEdge])
        · rfl
      have h2 :
          (∏ s : (cylinderComplex Ψ.Vertex Ψ.Edge Ψ.src Ψ.tgt).InSide (Sum.inr v),
              Ψ.rep s.val.fst g⁻¹ (y' s) (y s)) =
          ∏ e : {e : Ψ.Edge // Ψ.tgt e = v},
              Ψ.rep e.val g⁻¹ (cylInIdxEquiv Ψ v y' e) (cylInIdxEquiv Ψ v y e) := by
        refine Fintype.prod_equiv (cylInSideEquiv Ψ.src Ψ.tgt v) _ _ ?_
        rintro ⟨⟨e, i⟩, h1, h2⟩
        fin_cases i
        · exact absurd h1 (by simp [OrientedTwoComplex.sideEdge, cylinderComplex, cylFaceEdge])
        · rfl
        · exact absurd h2 (by intro ho; cases ho)
        · exact absurd h2 (by intro ho; cases ho)
      rw [h1, h2]

private theorem cyl_uniqueFaceSide_source {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (src tgt : E → V) (e : E) :
    (cylinderBoundary V E src tgt).uniqueFaceSide (Sum.inl (Sum.inl e)) (Or.inl trivial) =
      ⟨e, (0 : Fin 4)⟩ :=
  ((cylinderBoundary V E src tgt).uniqueFaceSide_eq
    (e := Sum.inl (Sum.inl e)) (Or.inl trivial) rfl).symm

private theorem cyl_uniqueFaceSide_target {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (src tgt : E → V) (e : E) :
    (cylinderBoundary V E src tgt).uniqueFaceSide (Sum.inl (Sum.inr e)) (Or.inr trivial) =
      ⟨e, (2 : Fin 4)⟩ :=
  ((cylinderBoundary V E src tgt).uniqueFaceSide_eq
    (e := Sum.inl (Sum.inr e)) (Or.inr trivial) rfl).symm

private theorem cyl_collarEdge_source {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (src tgt : E → V) (v : V) :
    (cylinderBoundary V E src tgt).collarEdge .source ⟨Sum.inl v, trivial⟩ = Sum.inr v :=
  ((cylinderBoundary V E src tgt).collarEdge_unique (side := .source)
    (v := ⟨Sum.inl v, trivial⟩) (by simp [CollaredBoundary.isFree, cylinderBoundary,
      cylIsSourceEdge, cylIsTargetEdge]) (Or.inl rfl)).symm

private theorem cyl_collarEdge_target {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (src tgt : E → V) (v : V) :
    (cylinderBoundary V E src tgt).collarEdge .target ⟨Sum.inr v, trivial⟩ = Sum.inr v :=
  ((cylinderBoundary V E src tgt).collarEdge_unique (side := .target)
    (v := ⟨Sum.inr v, trivial⟩) (by simp [CollaredBoundary.isFree, cylinderBoundary,
      cylIsSourceEdge, cylIsTargetEdge]) (Or.inr rfl)).symm

private def cylSourceVertEquiv {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (src tgt : E → V) :
    V ≃ (cylinderBoundary V E src tgt).BdryVert .source where
  toFun v := ⟨Sum.inl v, trivial⟩
  invFun
    | ⟨Sum.inl v, _⟩ => v
    | ⟨Sum.inr _, h⟩ => False.elim h
  left_inv _ := rfl
  right_inv
    | ⟨Sum.inl _, _⟩ => rfl
    | ⟨Sum.inr _, h⟩ => False.elim h

private def cylSourceEdgeEquiv {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (src tgt : E → V) :
    E ≃ (cylinderBoundary V E src tgt).BdryEdge .source where
  toFun e := ⟨Sum.inl (Sum.inl e), trivial⟩
  invFun
    | ⟨Sum.inl (Sum.inl e), _⟩ => e
    | ⟨Sum.inl (Sum.inr _), h⟩ => False.elim h
    | ⟨Sum.inr _, h⟩ => False.elim h
  left_inv _ := rfl
  right_inv
    | ⟨Sum.inl (Sum.inl _), _⟩ => rfl
    | ⟨Sum.inl (Sum.inr _), h⟩ => False.elim h
    | ⟨Sum.inr _, h⟩ => False.elim h

private def cylTargetVertEquiv {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (src tgt : E → V) :
    V ≃ (cylinderBoundary V E src tgt).BdryVert .target where
  toFun v := ⟨Sum.inr v, trivial⟩
  invFun
    | ⟨Sum.inl _, h⟩ => False.elim h
    | ⟨Sum.inr v, _⟩ => v
  left_inv _ := rfl
  right_inv
    | ⟨Sum.inl _, h⟩ => False.elim h
    | ⟨Sum.inr _, _⟩ => rfl

private def cylTargetEdgeEquiv {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (src tgt : E → V) :
    E ≃ (cylinderBoundary V E src tgt).BdryEdge .target where
  toFun e := ⟨Sum.inl (Sum.inr e), trivial⟩
  invFun
    | ⟨Sum.inl (Sum.inl _), h⟩ => False.elim h
    | ⟨Sum.inl (Sum.inr e), _⟩ => e
    | ⟨Sum.inr _, h⟩ => False.elim h
  left_inv _ := rfl
  right_inv
    | ⟨Sum.inl (Sum.inl _), h⟩ => False.elim h
    | ⟨Sum.inl (Sum.inr _), _⟩ => rfl
    | ⟨Sum.inr _, h⟩ => False.elim h

private lemma rep_eq_cast {G : Type*} [Group G] {F : Type*} (d : F → ℕ)
    (ρ : ∀ f, G →* Matrix (Fin (d f)) (Fin (d f)) ℂ) {f₁ f₂ : F} (h : f₁ = f₂)
    (g : G) (i j : Fin (d f₂)) :
    ρ f₁ g (Fin.cast (congrArg d h).symm i) (Fin.cast (congrArg d h).symm j) = ρ f₂ g i j := by
  subst h
  rfl

private lemma cyl_edgeTensor_cast {G : Type*} [Group G] (Ψ : SpinNetworkData G)
    (v : Ψ.Vertex) (c : (cylinderComplex Ψ.Vertex Ψ.Edge Ψ.src Ψ.tgt).Edge)
    (hc : c = Sum.inr v) (hnf : ¬(cylinderBoundary Ψ.Vertex Ψ.Edge Ψ.src Ψ.tgt).isFree c)
    (x : (cylinderComplex Ψ.Vertex Ψ.Edge Ψ.src Ψ.tgt).EdgeOutIndex Ψ.dim c)
    (y : (cylinderComplex Ψ.Vertex Ψ.Edge Ψ.src Ψ.tgt).EdgeInIndex Ψ.dim c)
    (a : OutIndex Ψ.src Ψ.dim v) (b : InIndex Ψ.tgt Ψ.dim v)
    (hx : ∀ e : {e : Ψ.Edge // Ψ.src e = v},
      (x ⟨⟨e.val, (3 : Fin 4)⟩, by rw [hc]; exact congrArg Sum.inr e.property, rfl⟩).val =
        (a e).val)
    (hy : ∀ e : {e : Ψ.Edge // Ψ.tgt e = v},
      (y ⟨⟨e.val, (1 : Fin 4)⟩, by rw [hc]; exact congrArg Sum.inr e.property, rfl⟩).val =
        (b e).val) :
    (cylinderSpinFoam Ψ).edgeTensor c hnf x y = Ψ.intertwiner v a b := by
  subst hc
  change Ψ.intertwiner v (cylOutIdxEquiv Ψ v x) (cylInIdxEquiv Ψ v y) = Ψ.intertwiner v a b
  congr 1
  · funext e
    exact Fin.ext (hx e)
  · funext e
    exact Fin.ext (hy e)

noncomputable def cylinderSpinFoam_source_iso {G : Type*} [Group G] (Ψ : SpinNetworkData G) :
    SpinNetworkIso Ψ (cylinderSpinFoam Ψ).sourceBoundary where
  eV := cylSourceVertEquiv Ψ.src Ψ.tgt
  eE := cylSourceEdgeEquiv Ψ.src Ψ.tgt
  map_src _ := rfl
  map_tgt _ := rfl
  map_dim e := congrArg Ψ.dim (congrArg Sigma.fst (cyl_uniqueFaceSide_source Ψ.src Ψ.tgt e))
  map_rep e g i j := by
    have hside := cyl_uniqueFaceSide_source Ψ.src Ψ.tgt e
    have hmatch : (cylinderBoundary Ψ.Vertex Ψ.Edge Ψ.src Ψ.tgt).matchesSide .source
        ⟨Sum.inl (Sum.inl e), trivial⟩ := by
      unfold CollaredBoundary.matchesSide
      rw [hside]
      rfl
    change (cylinderBoundary Ψ.Vertex Ψ.Edge Ψ.src Ψ.tgt).bdryRep Ψ.dim Ψ.rep .source
      ⟨Sum.inl (Sum.inl e), trivial⟩ g _ _ = Ψ.rep e g i j
    unfold CollaredBoundary.bdryRep
    rw [ite_eq_left hmatch]
    exact rep_eq_cast Ψ.dim Ψ.rep (congrArg Sigma.fst hside) g i j
  map_intertwiner v a b := by
    let B := cylinderBoundary Ψ.Vertex Ψ.Edge Ψ.src Ψ.tgt
    let v' : B.BdryVert .source := ⟨Sum.inl v, trivial⟩
    have hc : B.collarEdge .source v' = Sum.inr v := cyl_collarEdge_source Ψ.src Ψ.tgt v
    refine cyl_edgeTensor_cast Ψ v (B.collarEdge .source v') hc
      (B.collarEdge_nonfree .source v') _ _ _ _ ?_ ?_
    · intro e
      let e' : {e : B.BdryEdge .source // B.bdrySrc .source e = v'} :=
        ⟨⟨Sum.inl (Sum.inl e.val), trivial⟩, Subtype.ext (congrArg Sum.inl e.property)⟩
      have hside := cyl_uniqueFaceSide_source Ψ.src Ψ.tgt e.val
      have hm : B.matchesSide .source e'.val := by
        unfold CollaredBoundary.matchesSide
        rw [hside]
        rfl
      let t : (cylinderComplex Ψ.Vertex Ψ.Edge Ψ.src Ψ.tgt).OutSide (B.collarEdge .source v') :=
        ⟨⟨e.val, (3 : Fin 4)⟩, by rw [hc]; exact congrArg Sum.inr e.property, rfl⟩
      have htsymm : (B.outSideEquiv .source v').symm (Sum.inl ⟨e', hm⟩) = t := by
        apply Subtype.ext
        change (cylinderComplex Ψ.Vertex Ψ.Edge Ψ.src Ψ.tgt).prevSide
          (B.uniqueFaceSide (Sum.inl (Sum.inl e.val)) (Or.inl trivial)) = ⟨e.val, (3 : Fin 4)⟩
        rw [hside]
        rfl
      have hli := (B.boundaryIndexEquiv Ψ.dim .source v').left_inv (a, b)
      have hae := congrFun (congrArg Prod.fst hli) e'
      have hval := congrArg Fin.val hae
      simp only [CollaredBoundary.boundaryIndexEquiv,
        hm, ↓reduceDIte, Fin.val_cast] at hval
      rw [htsymm] at hval
      exact hval
    · intro e
      let e' : {e : B.BdryEdge .source // B.bdryTgt .source e = v'} :=
        ⟨⟨Sum.inl (Sum.inl e.val), trivial⟩, Subtype.ext (congrArg Sum.inl e.property)⟩
      have hside := cyl_uniqueFaceSide_source Ψ.src Ψ.tgt e.val
      have hm : B.matchesSide .source e'.val := by
        unfold CollaredBoundary.matchesSide
        rw [hside]
        rfl
      let t : (cylinderComplex Ψ.Vertex Ψ.Edge Ψ.src Ψ.tgt).InSide (B.collarEdge .source v') :=
        ⟨⟨e.val, (1 : Fin 4)⟩, by rw [hc]; exact congrArg Sum.inr e.property, rfl⟩
      have htsymm : (B.inSideEquiv .source v').symm (Sum.inl ⟨e', hm⟩) = t := by
        apply Subtype.ext
        change (cylinderComplex Ψ.Vertex Ψ.Edge Ψ.src Ψ.tgt).nextSide
          (B.uniqueFaceSide (Sum.inl (Sum.inl e.val)) (Or.inl trivial)) = ⟨e.val, (1 : Fin 4)⟩
        rw [hside]
        rfl
      have hli := (B.boundaryIndexEquiv Ψ.dim .source v').left_inv (a, b)
      have hbe := congrFun (congrArg Prod.snd hli) e'
      have hval := congrArg Fin.val hbe
      simp only [CollaredBoundary.boundaryIndexEquiv,
        hm, ↓reduceDIte, Fin.val_cast] at hval
      rw [htsymm] at hval
      exact hval

noncomputable def cylinderSpinFoam_target_iso {G : Type*} [Group G] (Ψ : SpinNetworkData G) :
    SpinNetworkIso Ψ (cylinderSpinFoam Ψ).targetBoundary where
  eV := cylTargetVertEquiv Ψ.src Ψ.tgt
  eE := cylTargetEdgeEquiv Ψ.src Ψ.tgt
  map_src _ := rfl
  map_tgt _ := rfl
  map_dim e := congrArg Ψ.dim (congrArg Sigma.fst (cyl_uniqueFaceSide_target Ψ.src Ψ.tgt e))
  map_rep e g i j := by
    have hside := cyl_uniqueFaceSide_target Ψ.src Ψ.tgt e
    have hmatch : (cylinderBoundary Ψ.Vertex Ψ.Edge Ψ.src Ψ.tgt).matchesSide .target
        ⟨Sum.inl (Sum.inr e), trivial⟩ := by
      unfold CollaredBoundary.matchesSide
      rw [hside]
      rfl
    change (cylinderBoundary Ψ.Vertex Ψ.Edge Ψ.src Ψ.tgt).bdryRep Ψ.dim Ψ.rep .target
      ⟨Sum.inl (Sum.inr e), trivial⟩ g _ _ = Ψ.rep e g i j
    unfold CollaredBoundary.bdryRep
    rw [ite_eq_left hmatch]
    exact rep_eq_cast Ψ.dim Ψ.rep (congrArg Sigma.fst hside) g i j
  map_intertwiner v a b := by
    let B := cylinderBoundary Ψ.Vertex Ψ.Edge Ψ.src Ψ.tgt
    let v' : B.BdryVert .target := ⟨Sum.inr v, trivial⟩
    have hc : B.collarEdge .target v' = Sum.inr v := cyl_collarEdge_target Ψ.src Ψ.tgt v
    refine cyl_edgeTensor_cast Ψ v (B.collarEdge .target v') hc
      (B.collarEdge_nonfree .target v') _ _ _ _ ?_ ?_
    · intro e
      let e' : {e : B.BdryEdge .target // B.bdrySrc .target e = v'} :=
        ⟨⟨Sum.inl (Sum.inr e.val), trivial⟩, Subtype.ext (congrArg Sum.inr e.property)⟩
      have hside := cyl_uniqueFaceSide_target Ψ.src Ψ.tgt e.val
      have hm : B.matchesSide .target e'.val := by
        unfold CollaredBoundary.matchesSide
        rw [hside]
        rfl
      let t : (cylinderComplex Ψ.Vertex Ψ.Edge Ψ.src Ψ.tgt).OutSide (B.collarEdge .target v') :=
        ⟨⟨e.val, (3 : Fin 4)⟩, by rw [hc]; exact congrArg Sum.inr e.property, rfl⟩
      have htsymm : (B.outSideEquiv .target v').symm (Sum.inl ⟨e', hm⟩) = t := by
        apply Subtype.ext
        change (cylinderComplex Ψ.Vertex Ψ.Edge Ψ.src Ψ.tgt).nextSide
          (B.uniqueFaceSide (Sum.inl (Sum.inr e.val)) (Or.inr trivial)) = ⟨e.val, (3 : Fin 4)⟩
        rw [hside]
        rfl
      have hli := (B.boundaryIndexEquiv Ψ.dim .target v').left_inv (a, b)
      have hae := congrFun (congrArg Prod.fst hli) e'
      have hval := congrArg Fin.val hae
      simp only [CollaredBoundary.boundaryIndexEquiv,
        hm, ↓reduceDIte, Fin.val_cast] at hval
      rw [htsymm] at hval
      exact hval
    · intro e
      let e' : {e : B.BdryEdge .target // B.bdryTgt .target e = v'} :=
        ⟨⟨Sum.inl (Sum.inr e.val), trivial⟩, Subtype.ext (congrArg Sum.inr e.property)⟩
      have hside := cyl_uniqueFaceSide_target Ψ.src Ψ.tgt e.val
      have hm : B.matchesSide .target e'.val := by
        unfold CollaredBoundary.matchesSide
        rw [hside]
        rfl
      let t : (cylinderComplex Ψ.Vertex Ψ.Edge Ψ.src Ψ.tgt).InSide (B.collarEdge .target v') :=
        ⟨⟨e.val, (1 : Fin 4)⟩, by rw [hc]; exact congrArg Sum.inr e.property, rfl⟩
      have htsymm : (B.inSideEquiv .target v').symm (Sum.inl ⟨e', hm⟩) = t := by
        apply Subtype.ext
        change (cylinderComplex Ψ.Vertex Ψ.Edge Ψ.src Ψ.tgt).prevSide
          (B.uniqueFaceSide (Sum.inl (Sum.inr e.val)) (Or.inr trivial)) = ⟨e.val, (1 : Fin 4)⟩
        rw [hside]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by change (2 + (4 - 1)) % 4 = 1; decide)))
      have hli := (B.boundaryIndexEquiv Ψ.dim .target v').left_inv (a, b)
      have hbe := congrFun (congrArg Prod.snd hli) e'
      have hval := congrArg Fin.val hbe
      simp only [CollaredBoundary.boundaryIndexEquiv,
        hm, ↓reduceDIte, Fin.val_cast] at hval
      rw [htsymm] at hval
      exact hval

theorem cylinderSpinFoam_source_eval {G : Type*} [Group G] (Ψ : SpinNetworkData G)
    (h : (cylinderSpinFoam Ψ).sourceBoundary.Edge → G) :
    (cylinderSpinFoam Ψ).sourceBoundary.eval h =
      Ψ.eval (fun e => h ⟨Sum.inl (Sum.inl e), trivial⟩) :=
  (cylinderSpinFoam_source_iso Ψ).eval_eq h

theorem cylinderSpinFoam_target_eval {G : Type*} [Group G] (Ψ : SpinNetworkData G)
    (h : (cylinderSpinFoam Ψ).targetBoundary.Edge → G) :
    (cylinderSpinFoam Ψ).targetBoundary.eval h =
      Ψ.eval (fun e => h ⟨Sum.inl (Sum.inr e), trivial⟩) :=
  (cylinderSpinFoam_target_iso Ψ).eval_eq h

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure BoundaryMatch {G : Type*} [Group G] (F₁ F₂ : LabelledSpinFoam G) where
  eV : F₁.boundary.BdryVert .target ≃ F₂.boundary.BdryVert .source
  eE : F₁.boundary.BdryEdge .target ≃ F₂.boundary.BdryEdge .source
  map_src : ∀ e, F₂.boundary.bdrySrc .source (eE e) = eV (F₁.boundary.bdrySrc .target e)
  map_tgt : ∀ e, F₂.boundary.bdryTgt .source (eE e) = eV (F₁.boundary.bdryTgt .target e)
  map_dim : ∀ e,
    F₂.boundary.bdryDim F₂.faceDim .source (eE e) =
      F₁.boundary.bdryDim F₁.faceDim .target e
  map_rep : ∀ e g i j,
    F₂.boundary.bdryRep F₂.faceDim F₂.faceRep .source (eE e) g
        (Fin.cast (map_dim e).symm i) (Fin.cast (map_dim e).symm j) =
      F₁.boundary.bdryRep F₁.faceDim F₁.faceRep .target e g i j
  map_intertwiner : ∀ v
    (a : OutIndex (F₂.boundary.bdrySrc .source) (F₂.boundary.bdryDim F₂.faceDim .source) (eV v))
    (b : InIndex (F₂.boundary.bdryTgt .source) (F₂.boundary.bdryDim F₂.faceDim .source) (eV v)),
    F₂.bdryTensor .source (eV v) a b =
      F₁.bdryTensor .target v
        (fun e => Fin.cast (map_dim e.val) (a ⟨eE e.val, (map_src e.val).trans (congrArg eV e.property)⟩))
        (fun e => Fin.cast (map_dim e.val) (b ⟨eE e.val, (map_tgt e.val).trans (congrArg eV e.property)⟩))

def BoundaryMatch.ofIso {G : Type*} [Group G] {F₁ F₂ : LabelledSpinFoam G}
    (φ : SpinNetworkIso F₁.targetBoundary F₂.sourceBoundary) : BoundaryMatch F₁ F₂ where
  eV := φ.eV
  eE := φ.eE
  map_src := φ.map_src
  map_tgt := φ.map_tgt
  map_dim := φ.map_dim
  map_rep := φ.map_rep
  map_intertwiner := φ.map_intertwiner

def BoundaryMatch.toIso {G : Type*} [Group G] {F₁ F₂ : LabelledSpinFoam G}
    (φ : BoundaryMatch F₁ F₂) : SpinNetworkIso F₁.targetBoundary F₂.sourceBoundary where
  eV := φ.eV
  eE := φ.eE
  map_src := φ.map_src
  map_tgt := φ.map_tgt
  map_dim := φ.map_dim
  map_rep := φ.map_rep
  map_intertwiner := φ.map_intertwiner

theorem BoundaryMatch.eval_eq {G : Type*} [Group G] {F₁ F₂ : LabelledSpinFoam G}
    (φ : BoundaryMatch F₁ F₂) (h : F₂.sourceBoundary.Edge → G) :
    F₂.sourceBoundary.eval h = F₁.targetBoundary.eval (fun e => h (φ.eE e)) :=
  φ.toIso.eval_eq h

namespace Gluing

variable {G : Type*} [Group G] {F₁ F₂ : LabelledSpinFoam G} (φ : BoundaryMatch F₁ F₂)

abbrev GlueVert (F₁ F₂ : LabelledSpinFoam G) : Type :=
  F₁.complex.Vertex ⊕ {v : F₂.complex.Vertex // ¬F₂.boundary.isSourceVert v}

abbrev GlueEdge (F₁ F₂ : LabelledSpinFoam G) : Type :=
  F₁.complex.Edge ⊕ {e : F₂.complex.Edge // ¬F₂.boundary.isSourceEdge e}

def inrV (v : F₂.complex.Vertex) : GlueVert F₁ F₂ :=
  if hv : F₂.boundary.isSourceVert v then
    Sum.inl (φ.eV.symm ⟨v, hv⟩).val
  else
    Sum.inr ⟨v, hv⟩

def inrE (e : F₂.complex.Edge) : GlueEdge F₁ F₂ :=
  if he : F₂.boundary.isSourceEdge e then
    Sum.inl (φ.eE.symm ⟨e, he⟩).val
  else
    Sum.inr ⟨e, he⟩

theorem inrV_source (v : F₂.boundary.BdryVert .source) :
    inrV φ v.val = Sum.inl (φ.eV.symm v).val := by
  have hv : F₂.boundary.isSourceVert v.val := v.property
  exact dite_eq_left hv

theorem inrE_source (e : F₂.boundary.BdryEdge .source) :
    inrE φ e.val = Sum.inl (φ.eE.symm e).val := by
  have he : F₂.boundary.isSourceEdge e.val := e.property
  exact dite_eq_left he

theorem inrV_nonSource {v : F₂.complex.Vertex} (hv : ¬F₂.boundary.isSourceVert v) :
    inrV φ v = Sum.inr ⟨v, hv⟩ :=
  dite_eq_right hv

theorem inrE_nonSource {e : F₂.complex.Edge} (he : ¬F₂.boundary.isSourceEdge e) :
    inrE φ e = Sum.inr ⟨e, he⟩ :=
  dite_eq_right he

theorem inrV_injective : Function.Injective (inrV φ) := by
  intro v₁ v₂ h
  by_cases h1 : F₂.boundary.isSourceVert v₁ <;> by_cases h2 : F₂.boundary.isSourceVert v₂
  · rw [inrV_source φ ⟨v₁, h1⟩, inrV_source φ ⟨v₂, h2⟩] at h
    have h3 : φ.eV.symm ⟨v₁, h1⟩ = φ.eV.symm ⟨v₂, h2⟩ := Subtype.ext (Sum.inl.inj h)
    exact congrArg Subtype.val (φ.eV.symm.injective h3)
  · rw [inrV_source φ ⟨v₁, h1⟩, inrV_nonSource φ h2] at h
    exact absurd h (by simp)
  · rw [inrV_nonSource φ h1, inrV_source φ ⟨v₂, h2⟩] at h
    exact absurd h (by simp)
  · rw [inrV_nonSource φ h1, inrV_nonSource φ h2] at h
    exact congrArg Subtype.val (Sum.inr.inj h)

theorem inrE_injective : Function.Injective (inrE φ) := by
  intro e₁ e₂ h
  by_cases h1 : F₂.boundary.isSourceEdge e₁ <;> by_cases h2 : F₂.boundary.isSourceEdge e₂
  · rw [inrE_source φ ⟨e₁, h1⟩, inrE_source φ ⟨e₂, h2⟩] at h
    have h3 : φ.eE.symm ⟨e₁, h1⟩ = φ.eE.symm ⟨e₂, h2⟩ := Subtype.ext (Sum.inl.inj h)
    exact congrArg Subtype.val (φ.eE.symm.injective h3)
  · rw [inrE_source φ ⟨e₁, h1⟩, inrE_nonSource φ h2] at h
    exact absurd h (by simp)
  · rw [inrE_nonSource φ h1, inrE_source φ ⟨e₂, h2⟩] at h
    exact absurd h (by simp)
  · rw [inrE_nonSource φ h1, inrE_nonSource φ h2] at h
    exact congrArg Subtype.val (Sum.inr.inj h)

def glueEdgeSrc : GlueEdge F₁ F₂ → GlueVert F₁ F₂
  | Sum.inl e₁ => Sum.inl (F₁.complex.edgeSrc e₁)
  | Sum.inr e₂ => inrV φ (F₂.complex.edgeSrc e₂.val)

def glueEdgeTgt : GlueEdge F₁ F₂ → GlueVert F₁ F₂
  | Sum.inl e₁ => Sum.inl (F₁.complex.edgeTgt e₁)
  | Sum.inr e₂ => inrV φ (F₂.complex.edgeTgt e₂.val)

theorem glueEdgeSrc_inrE (e : F₂.complex.Edge) :
    glueEdgeSrc φ (inrE φ e) = inrV φ (F₂.complex.edgeSrc e) := by
  by_cases he : F₂.boundary.isSourceEdge e
  · rw [inrE_source φ ⟨e, he⟩]
    have hsrcV : F₂.boundary.isSourceVert (F₂.complex.edgeSrc e) :=
      (F₂.boundary.source_edges_in_verts e he).1
    rw [inrV_source φ ⟨F₂.complex.edgeSrc e, hsrcV⟩]
    change Sum.inl (F₁.boundary.bdrySrc .target (φ.eE.symm ⟨e, he⟩)).val =
      Sum.inl (φ.eV.symm (F₂.boundary.bdrySrc .source ⟨e, he⟩)).val
    congr 1
    apply congrArg Subtype.val
    apply φ.eV.injective
    rw [φ.eV.apply_symm_apply, ← φ.map_src, φ.eE.apply_symm_apply]
  · rw [inrE_nonSource φ he]
    rfl

theorem glueEdgeTgt_inrE (e : F₂.complex.Edge) :
    glueEdgeTgt φ (inrE φ e) = inrV φ (F₂.complex.edgeTgt e) := by
  by_cases he : F₂.boundary.isSourceEdge e
  · rw [inrE_source φ ⟨e, he⟩]
    have htgtV : F₂.boundary.isSourceVert (F₂.complex.edgeTgt e) :=
      (F₂.boundary.source_edges_in_verts e he).2
    rw [inrV_source φ ⟨F₂.complex.edgeTgt e, htgtV⟩]
    change Sum.inl (F₁.boundary.bdryTgt .target (φ.eE.symm ⟨e, he⟩)).val =
      Sum.inl (φ.eV.symm (F₂.boundary.bdryTgt .source ⟨e, he⟩)).val
    congr 1
    apply congrArg Subtype.val
    apply φ.eV.injective
    rw [φ.eV.apply_symm_apply, ← φ.map_tgt, φ.eE.apply_symm_apply]
  · rw [inrE_nonSource φ he]
    rfl

def glueComplex : OrientedTwoComplex where
  Vertex := GlueVert F₁ F₂
  Edge := GlueEdge F₁ F₂
  Face := F₁.complex.Face ⊕ F₂.complex.Face
  edgeSrc := glueEdgeSrc φ
  edgeTgt := glueEdgeTgt φ
  faceLen := Sum.elim F₁.complex.faceLen F₂.complex.faceLen
  faceLen_pos
    | Sum.inl f => F₁.complex.faceLen_pos f
    | Sum.inr f => F₂.complex.faceLen_pos f
  faceEdge
    | Sum.inl f => fun i => Sum.inl (F₁.complex.faceEdge f i)
    | Sum.inr f => fun i => inrE φ (F₂.complex.faceEdge f i)
  faceVert
    | Sum.inl f => fun i => Sum.inl (F₁.complex.faceVert f i)
    | Sum.inr f => fun i => inrV φ (F₂.complex.faceVert f i)
  faceOrient
    | Sum.inl f => F₁.complex.faceOrient f
    | Sum.inr f => F₂.complex.faceOrient f
  face_boundary_consistent f i := by
    cases f with
    | inl f =>
      dsimp only
      have h := F₁.complex.face_boundary_consistent f i
      cases ho : F₁.complex.faceOrient f i
      · rw [ho] at h
        exact ⟨congrArg Sum.inl h.1, congrArg Sum.inl h.2⟩
      · rw [ho] at h
        exact ⟨congrArg Sum.inl h.1, congrArg Sum.inl h.2⟩
    | inr f =>
      dsimp only
      have h := F₂.complex.face_boundary_consistent f i
      cases ho : F₂.complex.faceOrient f i
      · rw [ho] at h
        exact ⟨(glueEdgeSrc_inrE φ _).trans (congrArg (inrV φ) h.1),
          (glueEdgeTgt_inrE φ _).trans (congrArg (inrV φ) h.2)⟩
      · rw [ho] at h
        exact ⟨(glueEdgeTgt_inrE φ _).trans (congrArg (inrV φ) h.1),
          (glueEdgeSrc_inrE φ _).trans (congrArg (inrV φ) h.2)⟩

instance instDecGlueSideEdge (s : (glueComplex φ).FaceSide) (e : GlueEdge F₁ F₂) :
    Decidable ((glueComplex φ).sideEdge s = e) :=
  (glueComplex φ).decE _ e

private def glueIsSourceEdge : GlueEdge F₁ F₂ → Prop
  | Sum.inl e => F₁.boundary.isSourceEdge e
  | Sum.inr _ => False

private def glueIsTargetEdge : GlueEdge F₁ F₂ → Prop
  | Sum.inl _ => False
  | Sum.inr e => F₂.boundary.isTargetEdge e.val

private def glueIsSourceVert : GlueVert F₁ F₂ → Prop
  | Sum.inl v => F₁.boundary.isSourceVert v
  | Sum.inr _ => False

private def glueIsTargetVert : GlueVert F₁ F₂ → Prop
  | Sum.inl _ => False
  | Sum.inr v => F₂.boundary.isTargetVert v.val

@[instance_reducible]
private def decGlueSourceEdge : DecidablePred (glueIsSourceEdge (F₁ := F₁) (F₂ := F₂))
  | Sum.inl e => inferInstanceAs (Decidable (F₁.boundary.isSourceEdge e))
  | Sum.inr _ => isFalse id

@[instance_reducible]
private def decGlueTargetEdge : DecidablePred (glueIsTargetEdge (F₁ := F₁) (F₂ := F₂))
  | Sum.inl _ => isFalse id
  | Sum.inr e => inferInstanceAs (Decidable (F₂.boundary.isTargetEdge e.val))

@[instance_reducible]
private def decGlueSourceVert : DecidablePred (glueIsSourceVert (F₁ := F₁) (F₂ := F₂))
  | Sum.inl v => inferInstanceAs (Decidable (F₁.boundary.isSourceVert v))
  | Sum.inr _ => isFalse id

@[instance_reducible]
private def decGlueTargetVert : DecidablePred (glueIsTargetVert (F₁ := F₁) (F₂ := F₂))
  | Sum.inl _ => isFalse id
  | Sum.inr v => inferInstanceAs (Decidable (F₂.boundary.isTargetVert v.val))

private lemma inrE_ne_source (e₂ : F₂.complex.Edge) (e₁ : F₁.complex.Edge)
    (hs₁ : F₁.boundary.isSourceEdge e₁) :
    inrE φ e₂ ≠ Sum.inl e₁ := by
  intro h
  by_cases h2 : F₂.boundary.isSourceEdge e₂
  · rw [inrE_source φ ⟨e₂, h2⟩] at h
    have ht₁ : F₁.boundary.isTargetEdge e₁ := by
      rw [← Sum.inl.inj h]
      exact (φ.eE.symm ⟨e₂, h2⟩).property
    exact F₁.boundary.edges_disjoint e₁ ⟨hs₁, ht₁⟩
  · rw [inrE_nonSource φ h2] at h
    exact absurd h (by simp)

private lemma inrV_ne_source (v₂ : F₂.complex.Vertex) (v₁ : F₁.complex.Vertex)
    (hs₁ : F₁.boundary.isSourceVert v₁) :
    inrV φ v₂ ≠ Sum.inl v₁ := by
  intro h
  by_cases h2 : F₂.boundary.isSourceVert v₂
  · rw [inrV_source φ ⟨v₂, h2⟩] at h
    have ht₁ : F₁.boundary.isTargetVert v₁ := by
      rw [← Sum.inl.inj h]
      exact (φ.eV.symm ⟨v₂, h2⟩).property
    exact F₁.boundary.verts_disjoint v₁ ⟨hs₁, ht₁⟩
  · rw [inrV_nonSource φ h2] at h
    exact absurd h (by simp)

def glueBoundary : CollaredBoundary (glueComplex φ) where
  isSourceEdge := glueIsSourceEdge
  isTargetEdge := glueIsTargetEdge
  isSourceVert := glueIsSourceVert
  isTargetVert := glueIsTargetVert
  decSourceEdge := decGlueSourceEdge
  decTargetEdge := decGlueTargetEdge
  decSourceVert := decGlueSourceVert
  decTargetVert := decGlueTargetVert
  edges_disjoint e := by
    cases e <;> simp [glueIsSourceEdge, glueIsTargetEdge]
  verts_disjoint v := by
    cases v <;> simp [glueIsSourceVert, glueIsTargetVert]
  source_edges_in_verts e he := by
    cases e with
    | inl e₁ => exact F₁.boundary.source_edges_in_verts e₁ he
    | inr _ => exact False.elim he
  target_edges_in_verts e he := by
    cases e with
    | inl _ => exact False.elim he
    | inr e₂ =>
      have hvt := F₂.boundary.target_edges_in_verts e₂.val he
      have hns1 : ¬F₂.boundary.isSourceVert (F₂.complex.edgeSrc e₂.val) :=
        fun h => F₂.boundary.verts_disjoint _ ⟨h, hvt.1⟩
      have hns2 : ¬F₂.boundary.isSourceVert (F₂.complex.edgeTgt e₂.val) :=
        fun h => F₂.boundary.verts_disjoint _ ⟨h, hvt.2⟩
      change glueIsTargetVert (inrV φ (F₂.complex.edgeSrc e₂.val)) ∧
        glueIsTargetVert (inrV φ (F₂.complex.edgeTgt e₂.val))
      rw [inrV_nonSource φ hns1, inrV_nonSource φ hns2]
      exact hvt
  free_unique_side e he := by
    cases e with
    | inl e₁ =>
      have hs₁ : F₁.boundary.isSourceEdge e₁ := by
        rcases he with h | h
        · exact h
        · exact False.elim h
      obtain ⟨s₁, hs1e, hs1u⟩ := F₁.boundary.free_unique_side e₁ (Or.inl hs₁)
      refine ⟨⟨Sum.inl s₁.fst, s₁.snd⟩, congrArg Sum.inl hs1e, ?_⟩
      rintro ⟨f | f, i⟩ hi
      · have h1 := hs1u ⟨f, i⟩ (Sum.inl.inj hi)
        rcases h1 with rfl
        rfl
      · exact absurd hi (inrE_ne_source φ (F₂.complex.faceEdge f i) e₁ hs₁)
    | inr e₂ =>
      have ht₂ : F₂.boundary.isTargetEdge e₂.val := by
        rcases he with h | h
        · exact False.elim h
        · exact h
      obtain ⟨s₂, hs2e, hs2u⟩ := F₂.boundary.free_unique_side e₂.val (Or.inr ht₂)
      refine ⟨⟨Sum.inr s₂.fst, s₂.snd⟩, ?_, ?_⟩
      · change inrE φ (F₂.complex.sideEdge s₂) = Sum.inr e₂
        rw [hs2e, inrE_nonSource φ e₂.property]
      · rintro ⟨f | f, i⟩ hi
        · exact absurd hi (by simp [OrientedTwoComplex.sideEdge, glueComplex])
        · have h2e : F₂.complex.faceEdge f i = e₂.val :=
            inrE_injective φ (hi.trans (inrE_nonSource φ e₂.property).symm)
          have h1 := hs2u ⟨f, i⟩ h2e
          rcases h1 with rfl
          rfl
  source_unique_collar v hv := by
    cases v with
    | inl v₁ =>
      obtain ⟨c₁, ⟨hc1nf, hc1i⟩, hc1u⟩ := F₁.boundary.source_unique_collar v₁ hv
      refine ⟨Sum.inl c₁, ⟨?_, ?_⟩, ?_⟩
      · rintro (h | h)
        · exact hc1nf (Or.inl h)
        · exact False.elim h
      · rcases hc1i with h | h
        · exact Or.inl (congrArg Sum.inl h)
        · exact Or.inr (congrArg Sum.inl h)
      · rintro (e₁ | e₂) ⟨hnf, hi⟩
        · by_cases ht₁ : F₁.boundary.isTargetEdge e₁
          · have htv : F₁.boundary.isTargetVert v₁ := by
              rcases hi with h | h
              · rw [← Sum.inl.inj h]; exact (F₁.boundary.target_edges_in_verts e₁ ht₁).1
              · rw [← Sum.inl.inj h]; exact (F₁.boundary.target_edges_in_verts e₁ ht₁).2
            exact absurd ⟨hv, htv⟩ (F₁.boundary.verts_disjoint v₁)
          · have hnf₁ : ¬F₁.boundary.isFree e₁ := by
              rintro (h | h)
              · exact hnf (Or.inl h)
              · exact ht₁ h
            have hi₁ : F₁.complex.edgeSrc e₁ = v₁ ∨ F₁.complex.edgeTgt e₁ = v₁ := by
              rcases hi with h | h
              · exact Or.inl (Sum.inl.inj h)
              · exact Or.inr (Sum.inl.inj h)
            exact congrArg Sum.inl (hc1u e₁ ⟨hnf₁, hi₁⟩)
        · rcases hi with h | h
          · exact absurd h (inrV_ne_source φ _ v₁ hv)
          · exact absurd h (inrV_ne_source φ _ v₁ hv)
    | inr _ => exact False.elim hv
  target_unique_collar v hv := by
    cases v with
    | inl _ => exact False.elim hv
    | inr v₂ =>
      obtain ⟨c₂, ⟨hc2nf, hc2i⟩, hc2u⟩ := F₂.boundary.target_unique_collar v₂.val hv
      have hc2ns : ¬F₂.boundary.isSourceEdge c₂ := fun h => hc2nf (Or.inl h)
      refine ⟨Sum.inr ⟨c₂, hc2ns⟩, ⟨?_, ?_⟩, ?_⟩
      · rintro (h | h)
        · exact False.elim h
        · exact hc2nf (Or.inr h)
      · rcases hc2i with h | h
        · exact Or.inl (by change inrV φ (F₂.complex.edgeSrc c₂) = Sum.inr v₂; rw [h, inrV_nonSource φ v₂.property])
        · exact Or.inr (by change inrV φ (F₂.complex.edgeTgt c₂) = Sum.inr v₂; rw [h, inrV_nonSource φ v₂.property])
      · rintro (e₁ | e₂) ⟨hnf, hi⟩
        · rcases hi with h | h <;> exact absurd h (by simp [glueComplex, glueEdgeSrc, glueEdgeTgt])
        · have hnf₂ : ¬F₂.boundary.isFree e₂.val := by
            rintro (h | h)
            · exact e₂.property h
            · exact hnf (Or.inr h)
          have hi₂ : F₂.complex.edgeSrc e₂.val = v₂.val ∨ F₂.complex.edgeTgt e₂.val = v₂.val := by
            rcases hi with h | h
            · exact Or.inl (inrV_injective φ (h.trans (inrV_nonSource φ v₂.property).symm))
            · exact Or.inr (inrV_injective φ (h.trans (inrV_nonSource φ v₂.property).symm))
          exact congrArg Sum.inr (Subtype.ext (hc2u e₂.val ⟨hnf₂, hi₂⟩))
  source_collar_dir v hv e hnf hi := by
    cases v with
    | inl v₁ =>
      cases e with
      | inl e₁ =>
        by_cases ht₁ : F₁.boundary.isTargetEdge e₁
        · have htv : F₁.boundary.isTargetVert v₁ := by
            rcases hi with h | h
            · rw [← Sum.inl.inj h]; exact (F₁.boundary.target_edges_in_verts e₁ ht₁).1
            · rw [← Sum.inl.inj h]; exact (F₁.boundary.target_edges_in_verts e₁ ht₁).2
          exact absurd ⟨hv, htv⟩ (F₁.boundary.verts_disjoint v₁)
        · have hnf₁ : ¬F₁.boundary.isFree e₁ := fun h => h.elim (fun hs => hnf (Or.inl hs)) ht₁
          have hi₁ : F₁.complex.edgeSrc e₁ = v₁ ∨ F₁.complex.edgeTgt e₁ = v₁ :=
            hi.elim (fun h => Or.inl (Sum.inl.inj h)) (fun h => Or.inr (Sum.inl.inj h))
          have hd := F₁.boundary.source_collar_dir v₁ hv e₁ hnf₁ hi₁
          exact ⟨congrArg Sum.inl hd.1, fun h => hd.2 (Sum.inl.inj h)⟩
      | inr e₂ =>
        rcases hi with h | h
        · exact absurd h (inrV_ne_source φ _ v₁ hv)
        · exact absurd h (inrV_ne_source φ _ v₁ hv)
    | inr _ => exact False.elim hv
  target_collar_dir v hv e hnf hi := by
    cases v with
    | inl _ => exact False.elim hv
    | inr v₂ =>
      cases e with
      | inl _ =>
        rcases hi with h | h <;> exact absurd h (by simp [glueComplex, glueEdgeSrc, glueEdgeTgt])
      | inr e₂ =>
        have hnf₂ : ¬F₂.boundary.isFree e₂.val :=
          fun h => h.elim e₂.property (fun ht => hnf (Or.inr ht))
        have hi₂ : F₂.complex.edgeSrc e₂.val = v₂.val ∨ F₂.complex.edgeTgt e₂.val = v₂.val :=
          hi.elim
            (fun h => Or.inl (inrV_injective φ (h.trans (inrV_nonSource φ v₂.property).symm)))
            (fun h => Or.inr (inrV_injective φ (h.trans (inrV_nonSource φ v₂.property).symm)))
        have hd := F₂.boundary.target_collar_dir v₂.val hv e₂.val hnf₂ hi₂
        exact ⟨by change inrV φ (F₂.complex.edgeTgt e₂.val) = Sum.inr v₂
                  rw [hd.1, inrV_nonSource φ v₂.property],
          fun h => hd.2 (inrV_injective φ (h.trans (inrV_nonSource φ v₂.property).symm))⟩
  free_side_neighbors_nonfree s hs := by
    rcases s with ⟨f | f, i⟩
    · have hs₁ : F₁.boundary.isSourceEdge (F₁.complex.faceEdge f i) := by
        rcases hs with h | h
        · exact h
        · exact False.elim h
      have hnb := F₁.boundary.free_side_neighbors_nonfree ⟨f, i⟩ (Or.inl hs₁)
      exact ⟨fun h => h.elim (fun h1 => hnb.1 (Or.inl h1)) False.elim,
        fun h => h.elim (fun h1 => hnb.2 (Or.inl h1)) False.elim⟩
    · have ht₂ : F₂.boundary.isTargetEdge (F₂.complex.faceEdge f i) := by
        rcases hs with h | h
        · unfold OrientedTwoComplex.sideEdge glueComplex glueIsSourceEdge at h
          dsimp only at h
          unfold inrE at h
          split_ifs at h with hsrc
          · exact absurd ⟨h, (φ.eE.symm ⟨_, hsrc⟩).property⟩ (F₁.boundary.edges_disjoint _)
          · exact False.elim h
        · unfold OrientedTwoComplex.sideEdge glueComplex glueIsTargetEdge at h
          dsimp only at h
          unfold inrE at h
          split_ifs at h with hsrc
          · exact False.elim h
          · exact h
      have hnb := F₂.boundary.free_side_neighbors_nonfree ⟨f, i⟩ (Or.inr ht₂)
      constructor
      · intro h
        change glueIsSourceEdge (inrE φ (F₂.complex.sideEdge (F₂.complex.prevSide ⟨f, i⟩))) ∨
          glueIsTargetEdge (inrE φ (F₂.complex.sideEdge (F₂.complex.prevSide ⟨f, i⟩))) at h
        have hns : ¬F₂.boundary.isSourceEdge (F₂.complex.sideEdge (F₂.complex.prevSide ⟨f, i⟩)) :=
          fun h1 => hnb.1 (Or.inl h1)
        rw [inrE_nonSource φ hns] at h
        rcases h with h | h
        · exact False.elim h
        · exact hnb.1 (Or.inr h)
      · intro h
        change glueIsSourceEdge (inrE φ (F₂.complex.sideEdge (F₂.complex.nextSide ⟨f, i⟩))) ∨
          glueIsTargetEdge (inrE φ (F₂.complex.sideEdge (F₂.complex.nextSide ⟨f, i⟩))) at h
        have hns : ¬F₂.boundary.isSourceEdge (F₂.complex.sideEdge (F₂.complex.nextSide ⟨f, i⟩)) :=
          fun h1 => hnb.2 (Or.inl h1)
        rw [inrE_nonSource φ hns] at h
        rcases h with h | h
        · exact False.elim h
        · exact hnb.2 (Or.inr h)
  collar_side_neighbor_free v hv t hnf := by
    rcases t with ⟨f | f, i⟩
    · cases v with
      | inl v₁ =>
        have hsv₁ : F₁.boundary.isSourceVert v₁ := hv.elim id False.elim
        constructor
        · intro hstart
          have hst₁ : F₁.complex.sideStartVert ⟨f, i⟩ = v₁ := Sum.inl.inj hstart
          by_cases ht₁ : F₁.boundary.isTargetEdge (F₁.complex.faceEdge f i)
          · have htv : F₁.boundary.isTargetVert v₁ := by
              rcases hst₁ ▸ F₁.complex.side_startVert_incident ⟨f, i⟩ with h | h
              · rw [← h]; exact (F₁.boundary.target_edges_in_verts _ ht₁).1
              · rw [← h]; exact (F₁.boundary.target_edges_in_verts _ ht₁).2
            exact absurd ⟨hsv₁, htv⟩ (F₁.boundary.verts_disjoint v₁)
          · have hnf₁ : ¬F₁.boundary.isFree (F₁.complex.sideEdge ⟨f, i⟩) :=
              fun h => h.elim (fun h1 => hnf (Or.inl h1)) ht₁
            have hfree := (F₁.boundary.collar_side_neighbor_free v₁ (Or.inl hsv₁) ⟨f, i⟩ hnf₁).1 hst₁
            have hinc : F₁.complex.edgeSrc (F₁.complex.sideEdge (F₁.complex.prevSide ⟨f, i⟩)) = v₁ ∨
                F₁.complex.edgeTgt (F₁.complex.sideEdge (F₁.complex.prevSide ⟨f, i⟩)) = v₁ :=
              ((F₁.complex.sideEndVert_prevSide ⟨f, i⟩).trans hst₁) ▸
                F₁.complex.side_endVert_incident (F₁.complex.prevSide ⟨f, i⟩)
            exact Or.inl (F₁.boundary.freeEdge_of_sideVert (side := .source) hsv₁ hfree hinc)
        · intro hend
          have he₁ : F₁.complex.sideEndVert ⟨f, i⟩ = v₁ := Sum.inl.inj hend
          by_cases ht₁ : F₁.boundary.isTargetEdge (F₁.complex.faceEdge f i)
          · have htv : F₁.boundary.isTargetVert v₁ := by
              rcases he₁ ▸ F₁.complex.side_endVert_incident ⟨f, i⟩ with h | h
              · rw [← h]; exact (F₁.boundary.target_edges_in_verts _ ht₁).1
              · rw [← h]; exact (F₁.boundary.target_edges_in_verts _ ht₁).2
            exact absurd ⟨hsv₁, htv⟩ (F₁.boundary.verts_disjoint v₁)
          · have hnf₁ : ¬F₁.boundary.isFree (F₁.complex.sideEdge ⟨f, i⟩) :=
              fun h => h.elim (fun h1 => hnf (Or.inl h1)) ht₁
            have hfree := (F₁.boundary.collar_side_neighbor_free v₁ (Or.inl hsv₁) ⟨f, i⟩ hnf₁).2 he₁
            have hinc : F₁.complex.edgeSrc (F₁.complex.sideEdge (F₁.complex.nextSide ⟨f, i⟩)) = v₁ ∨
                F₁.complex.edgeTgt (F₁.complex.sideEdge (F₁.complex.nextSide ⟨f, i⟩)) = v₁ :=
              he₁ ▸ F₁.complex.side_startVert_incident (F₁.complex.nextSide ⟨f, i⟩)
            exact Or.inl (F₁.boundary.freeEdge_of_sideVert (side := .source) hsv₁ hfree hinc)
      | inr v₂ =>
        exact ⟨fun h => absurd h (by simp [OrientedTwoComplex.sideStartVert, glueComplex]),
          fun h => absurd h (by simp [OrientedTwoComplex.sideEndVert, glueComplex])⟩
    · cases v with
      | inl v₁ =>
        have hsv₁ : F₁.boundary.isSourceVert v₁ := hv.elim id False.elim
        exact ⟨fun h => absurd h (inrV_ne_source φ _ v₁ hsv₁),
          fun h => absurd h (inrV_ne_source φ _ v₁ hsv₁)⟩
      | inr v₂ =>
        have htv₂ : F₂.boundary.isTargetVert v₂.val := hv.elim False.elim id
        constructor
        · intro hstart
          have hst₂ : F₂.complex.sideStartVert ⟨f, i⟩ = v₂.val :=
            inrV_injective φ (hstart.trans (inrV_nonSource φ v₂.property).symm)
          by_cases hs₂ : F₂.boundary.isSourceEdge (F₂.complex.faceEdge f i)
          · have hsv : F₂.boundary.isSourceVert v₂.val := by
              rcases hst₂ ▸ F₂.complex.side_startVert_incident ⟨f, i⟩ with h | h
              · rw [← h]; exact (F₂.boundary.source_edges_in_verts _ hs₂).1
              · rw [← h]; exact (F₂.boundary.source_edges_in_verts _ hs₂).2
            exact absurd hsv v₂.property
          · have hnf₂ : ¬F₂.boundary.isFree (F₂.complex.sideEdge ⟨f, i⟩) := by
              rintro (h | h)
              · exact hs₂ h
              · apply hnf
                refine Or.inr ?_
                change glueIsTargetEdge (inrE φ (F₂.complex.faceEdge f i))
                rw [inrE_nonSource φ hs₂]
                exact h
            have hfree := (F₂.boundary.collar_side_neighbor_free v₂.val (Or.inr htv₂) ⟨f, i⟩ hnf₂).1 hst₂
            have hinc : F₂.complex.edgeSrc (F₂.complex.sideEdge (F₂.complex.prevSide ⟨f, i⟩)) = v₂.val ∨
                F₂.complex.edgeTgt (F₂.complex.sideEdge (F₂.complex.prevSide ⟨f, i⟩)) = v₂.val :=
              ((F₂.complex.sideEndVert_prevSide ⟨f, i⟩).trans hst₂) ▸
                F₂.complex.side_endVert_incident (F₂.complex.prevSide ⟨f, i⟩)
            have htprev : F₂.boundary.isTargetEdge (F₂.complex.sideEdge (F₂.complex.prevSide ⟨f, i⟩)) :=
              F₂.boundary.freeEdge_of_sideVert (side := .target) htv₂ hfree hinc
            have hns : ¬F₂.boundary.isSourceEdge (F₂.complex.sideEdge (F₂.complex.prevSide ⟨f, i⟩)) :=
              fun h => F₂.boundary.edges_disjoint _ ⟨h, htprev⟩
            refine Or.inr ?_
            change glueIsTargetEdge (inrE φ (F₂.complex.sideEdge (F₂.complex.prevSide ⟨f, i⟩)))
            rw [inrE_nonSource φ hns]
            exact htprev
        · intro hend
          have he₂ : F₂.complex.sideEndVert ⟨f, i⟩ = v₂.val :=
            inrV_injective φ (hend.trans (inrV_nonSource φ v₂.property).symm)
          by_cases hs₂ : F₂.boundary.isSourceEdge (F₂.complex.faceEdge f i)
          · have hsv : F₂.boundary.isSourceVert v₂.val := by
              rcases he₂ ▸ F₂.complex.side_endVert_incident ⟨f, i⟩ with h | h
              · rw [← h]; exact (F₂.boundary.source_edges_in_verts _ hs₂).1
              · rw [← h]; exact (F₂.boundary.source_edges_in_verts _ hs₂).2
            exact absurd hsv v₂.property
          · have hnf₂ : ¬F₂.boundary.isFree (F₂.complex.sideEdge ⟨f, i⟩) := by
              rintro (h | h)
              · exact hs₂ h
              · apply hnf
                refine Or.inr ?_
                change glueIsTargetEdge (inrE φ (F₂.complex.faceEdge f i))
                rw [inrE_nonSource φ hs₂]
                exact h
            have hfree := (F₂.boundary.collar_side_neighbor_free v₂.val (Or.inr htv₂) ⟨f, i⟩ hnf₂).2 he₂
            have hinc : F₂.complex.edgeSrc (F₂.complex.sideEdge (F₂.complex.nextSide ⟨f, i⟩)) = v₂.val ∨
                F₂.complex.edgeTgt (F₂.complex.sideEdge (F₂.complex.nextSide ⟨f, i⟩)) = v₂.val :=
              he₂ ▸ F₂.complex.side_startVert_incident (F₂.complex.nextSide ⟨f, i⟩)
            have htnext : F₂.boundary.isTargetEdge (F₂.complex.sideEdge (F₂.complex.nextSide ⟨f, i⟩)) :=
              F₂.boundary.freeEdge_of_sideVert (side := .target) htv₂ hfree hinc
            have hns : ¬F₂.boundary.isSourceEdge (F₂.complex.sideEdge (F₂.complex.nextSide ⟨f, i⟩)) :=
              fun h => F₂.boundary.edges_disjoint _ ⟨h, htnext⟩
            refine Or.inr ?_
            change glueIsTargetEdge (inrE φ (F₂.complex.sideEdge (F₂.complex.nextSide ⟨f, i⟩)))
            rw [inrE_nonSource φ hns]
            exact htnext

def glueFaceDim (F₁ F₂ : LabelledSpinFoam G) : (F₁.complex.Face ⊕ F₂.complex.Face) → ℕ :=
  Sum.elim F₁.faceDim F₂.faceDim

def glueFaceRep (F₁ F₂ : LabelledSpinFoam G) :
    ∀ f : F₁.complex.Face ⊕ F₂.complex.Face,
      G →* Matrix (Fin (glueFaceDim F₁ F₂ f)) (Fin (glueFaceDim F₁ F₂ f)) ℂ
  | Sum.inl f => F₁.faceRep f
  | Sum.inr f => F₂.faceRep f

private lemma inrE_ne_nonTarget {e₁ : F₁.complex.Edge} (hnt : ¬F₁.boundary.isTargetEdge e₁)
    (e₂ : F₂.complex.Edge) : inrE φ e₂ ≠ Sum.inl e₁ := by
  intro h
  by_cases hs : F₂.boundary.isSourceEdge e₂
  · rw [inrE_source φ ⟨e₂, hs⟩] at h
    exact hnt (Sum.inl.inj h ▸ (φ.eE.symm ⟨e₂, hs⟩).property)
  · rw [inrE_nonSource φ hs] at h
    exact absurd h (by simp)

private def leftOutSideEquiv {e₁ : F₁.complex.Edge} (hnt : ¬F₁.boundary.isTargetEdge e₁) :
    (glueComplex φ).OutSide (Sum.inl e₁) ≃ F₁.complex.OutSide e₁ where
  toFun
    | ⟨⟨Sum.inl f, i⟩, h1, h2⟩ => ⟨⟨f, i⟩, Sum.inl.inj h1, h2⟩
    | ⟨⟨Sum.inr f, i⟩, h1, _⟩ => absurd h1 (inrE_ne_nonTarget φ hnt (F₂.complex.faceEdge f i))
  invFun s := ⟨⟨Sum.inl s.val.fst, s.val.snd⟩, congrArg Sum.inl s.property.1, s.property.2⟩
  left_inv
    | ⟨⟨Sum.inl _, _⟩, _, _⟩ => rfl
    | ⟨⟨Sum.inr f, i⟩, h1, _⟩ => absurd h1 (inrE_ne_nonTarget φ hnt (F₂.complex.faceEdge f i))
  right_inv _ := rfl

private def leftInSideEquiv {e₁ : F₁.complex.Edge} (hnt : ¬F₁.boundary.isTargetEdge e₁) :
    (glueComplex φ).InSide (Sum.inl e₁) ≃ F₁.complex.InSide e₁ where
  toFun
    | ⟨⟨Sum.inl f, i⟩, h1, h2⟩ => ⟨⟨f, i⟩, Sum.inl.inj h1, h2⟩
    | ⟨⟨Sum.inr f, i⟩, h1, _⟩ => absurd h1 (inrE_ne_nonTarget φ hnt (F₂.complex.faceEdge f i))
  invFun s := ⟨⟨Sum.inl s.val.fst, s.val.snd⟩, congrArg Sum.inl s.property.1, s.property.2⟩
  left_inv
    | ⟨⟨Sum.inl _, _⟩, _, _⟩ => rfl
    | ⟨⟨Sum.inr f, i⟩, h1, _⟩ => absurd h1 (inrE_ne_nonTarget φ hnt (F₂.complex.faceEdge f i))
  right_inv _ := rfl

private def rightOutSideEquiv (e₂ : {e : F₂.complex.Edge // ¬F₂.boundary.isSourceEdge e}) :
    (glueComplex φ).OutSide (Sum.inr e₂) ≃ F₂.complex.OutSide e₂.val where
  toFun
    | ⟨⟨Sum.inl _, _⟩, h1, _⟩ => absurd h1 (by simp [OrientedTwoComplex.sideEdge, glueComplex])
    | ⟨⟨Sum.inr f, i⟩, h1, h2⟩ =>
      ⟨⟨f, i⟩, inrE_injective φ (h1.trans (inrE_nonSource φ e₂.property).symm), h2⟩
  invFun s :=
    ⟨⟨Sum.inr s.val.fst, s.val.snd⟩,
      by change inrE φ (F₂.complex.sideEdge s.val) = Sum.inr e₂
         rw [s.property.1, inrE_nonSource φ e₂.property], s.property.2⟩
  left_inv
    | ⟨⟨Sum.inl _, _⟩, h1, _⟩ => absurd h1 (by simp [OrientedTwoComplex.sideEdge, glueComplex])
    | ⟨⟨Sum.inr _, _⟩, _, _⟩ => rfl
  right_inv _ := rfl

private def rightInSideEquiv (e₂ : {e : F₂.complex.Edge // ¬F₂.boundary.isSourceEdge e}) :
    (glueComplex φ).InSide (Sum.inr e₂) ≃ F₂.complex.InSide e₂.val where
  toFun
    | ⟨⟨Sum.inl _, _⟩, h1, _⟩ => absurd h1 (by simp [OrientedTwoComplex.sideEdge, glueComplex])
    | ⟨⟨Sum.inr f, i⟩, h1, h2⟩ =>
      ⟨⟨f, i⟩, inrE_injective φ (h1.trans (inrE_nonSource φ e₂.property).symm), h2⟩
  invFun s :=
    ⟨⟨Sum.inr s.val.fst, s.val.snd⟩,
      by change inrE φ (F₂.complex.sideEdge s.val) = Sum.inr e₂
         rw [s.property.1, inrE_nonSource φ e₂.property], s.property.2⟩
  left_inv
    | ⟨⟨Sum.inl _, _⟩, h1, _⟩ => absurd h1 (by simp [OrientedTwoComplex.sideEdge, glueComplex])
    | ⟨⟨Sum.inr _, _⟩, _, _⟩ => rfl
  right_inv _ := rfl

private def leftOutIdxEquiv {e₁ : F₁.complex.Edge} (hnt : ¬F₁.boundary.isTargetEdge e₁) :
    (glueComplex φ).EdgeOutIndex (glueFaceDim F₁ F₂) (Sum.inl e₁) ≃
      F₁.complex.EdgeOutIndex F₁.faceDim e₁ where
  toFun x s := x ((leftOutSideEquiv φ hnt).symm s)
  invFun x
    | ⟨⟨Sum.inl f, i⟩, h1, h2⟩ => x ⟨⟨f, i⟩, Sum.inl.inj h1, h2⟩
    | ⟨⟨Sum.inr f, i⟩, h1, _⟩ => absurd h1 (inrE_ne_nonTarget φ hnt (F₂.complex.faceEdge f i))
  left_inv x := by
    funext t
    rcases t with ⟨⟨f | f, i⟩, h1, h2⟩
    · rfl
    · exact absurd h1 (inrE_ne_nonTarget φ hnt (F₂.complex.faceEdge f i))
  right_inv _ := rfl

private def leftInIdxEquiv {e₁ : F₁.complex.Edge} (hnt : ¬F₁.boundary.isTargetEdge e₁) :
    (glueComplex φ).EdgeInIndex (glueFaceDim F₁ F₂) (Sum.inl e₁) ≃
      F₁.complex.EdgeInIndex F₁.faceDim e₁ where
  toFun y s := y ((leftInSideEquiv φ hnt).symm s)
  invFun y
    | ⟨⟨Sum.inl f, i⟩, h1, h2⟩ => y ⟨⟨f, i⟩, Sum.inl.inj h1, h2⟩
    | ⟨⟨Sum.inr f, i⟩, h1, _⟩ => absurd h1 (inrE_ne_nonTarget φ hnt (F₂.complex.faceEdge f i))
  left_inv y := by
    funext t
    rcases t with ⟨⟨f | f, i⟩, h1, h2⟩
    · rfl
    · exact absurd h1 (inrE_ne_nonTarget φ hnt (F₂.complex.faceEdge f i))
  right_inv _ := rfl

private def rightOutIdxEquiv (e₂ : {e : F₂.complex.Edge // ¬F₂.boundary.isSourceEdge e}) :
    (glueComplex φ).EdgeOutIndex (glueFaceDim F₁ F₂) (Sum.inr e₂) ≃
      F₂.complex.EdgeOutIndex F₂.faceDim e₂.val where
  toFun x s := x ((rightOutSideEquiv φ e₂).symm s)
  invFun x
    | ⟨⟨Sum.inl _, _⟩, h1, _⟩ => absurd h1 (by simp [OrientedTwoComplex.sideEdge, glueComplex])
    | ⟨⟨Sum.inr f, i⟩, h1, h2⟩ =>
      x ⟨⟨f, i⟩, inrE_injective φ (h1.trans (inrE_nonSource φ e₂.property).symm), h2⟩
  left_inv x := by
    funext t
    rcases t with ⟨⟨f | f, i⟩, h1, h2⟩
    · exact absurd h1 (by simp [OrientedTwoComplex.sideEdge, glueComplex])
    · rfl
  right_inv _ := rfl

private def rightInIdxEquiv (e₂ : {e : F₂.complex.Edge // ¬F₂.boundary.isSourceEdge e}) :
    (glueComplex φ).EdgeInIndex (glueFaceDim F₁ F₂) (Sum.inr e₂) ≃
      F₂.complex.EdgeInIndex F₂.faceDim e₂.val where
  toFun y s := y ((rightInSideEquiv φ e₂).symm s)
  invFun y
    | ⟨⟨Sum.inl _, _⟩, h1, _⟩ => absurd h1 (by simp [OrientedTwoComplex.sideEdge, glueComplex])
    | ⟨⟨Sum.inr f, i⟩, h1, h2⟩ =>
      y ⟨⟨f, i⟩, inrE_injective φ (h1.trans (inrE_nonSource φ e₂.property).symm), h2⟩
  left_inv y := by
    funext t
    rcases t with ⟨⟨f | f, i⟩, h1, h2⟩
    · exact absurd h1 (by simp [OrientedTwoComplex.sideEdge, glueComplex])
    · rfl
  right_inv _ := rfl

noncomputable def seamSide1 (e₁ : F₁.boundary.BdryEdge .target) :
    (glueComplex φ).FaceSide :=
  ⟨Sum.inl (F₁.boundary.uniqueFaceSide e₁.val (F₁.boundary.sideEdge_isFree e₁.property)).fst,
    (F₁.boundary.uniqueFaceSide e₁.val (F₁.boundary.sideEdge_isFree e₁.property)).snd⟩

noncomputable def seamSide2 (e₁ : F₁.boundary.BdryEdge .target) :
    (glueComplex φ).FaceSide :=
  ⟨Sum.inr (F₂.boundary.uniqueFaceSide (φ.eE e₁).val (F₂.boundary.sideEdge_isFree (φ.eE e₁).property)).fst,
    (F₂.boundary.uniqueFaceSide (φ.eE e₁).val (F₂.boundary.sideEdge_isFree (φ.eE e₁).property)).snd⟩

private lemma seam_side_cases (e₁ : F₁.boundary.BdryEdge .target)
    (t : (glueComplex φ).FaceSide) (ht : (glueComplex φ).sideEdge t = Sum.inl e₁.val) :
    t = seamSide1 φ e₁ ∨ t = seamSide2 φ e₁ := by
  rcases t with ⟨f | f, i⟩
  · left
    have h1e : F₁.complex.sideEdge ⟨f, i⟩ = e₁.val := Sum.inl.inj ht
    have h1 := F₁.boundary.uniqueFaceSide_eq (F₁.boundary.sideEdge_isFree e₁.property) h1e
    unfold seamSide1
    generalize F₁.boundary.uniqueFaceSide e₁.val (F₁.boundary.sideEdge_isFree e₁.property) = u at h1 ⊢
    cases h1
    rfl
  · right
    change inrE φ (F₂.complex.sideEdge ⟨f, i⟩) = Sum.inl e₁.val at ht
    have h2e : F₂.complex.sideEdge ⟨f, i⟩ = (φ.eE e₁).val := by
      apply inrE_injective φ
      rw [ht, inrE_source φ (φ.eE e₁), Equiv.symm_apply_apply]
    have h2 := F₂.boundary.uniqueFaceSide_eq (F₂.boundary.sideEdge_isFree (φ.eE e₁).property) h2e
    unfold seamSide2
    generalize F₂.boundary.uniqueFaceSide (φ.eE e₁).val (F₂.boundary.sideEdge_isFree (φ.eE e₁).property) = u at h2 ⊢
    cases h2
    rfl

private theorem seamSide1_edge (e₁ : F₁.boundary.BdryEdge .target) :
    (glueComplex φ).sideEdge (seamSide1 φ e₁) = Sum.inl e₁.val :=
  congrArg Sum.inl (F₁.boundary.uniqueFaceSide_edge e₁.val (F₁.boundary.sideEdge_isFree e₁.property))

private theorem seamSide2_edge (e₁ : F₁.boundary.BdryEdge .target) :
    (glueComplex φ).sideEdge (seamSide2 φ e₁) = Sum.inl e₁.val := by
  have he := F₂.boundary.uniqueFaceSide_edge (φ.eE e₁).val (F₂.boundary.sideEdge_isFree (φ.eE e₁).property)
  change inrE φ (F₂.complex.sideEdge
    (F₂.boundary.uniqueFaceSide (φ.eE e₁).val (F₂.boundary.sideEdge_isFree (φ.eE e₁).property))) = Sum.inl e₁.val
  rw [he, inrE_source φ (φ.eE e₁), Equiv.symm_apply_apply]

private theorem seamSide1_ne_seamSide2 (e₁ : F₁.boundary.BdryEdge .target) :
    seamSide1 φ e₁ ≠ seamSide2 φ e₁ := by
  intro h
  have := congrArg Sigma.fst h
  simp [seamSide1, seamSide2] at this

private noncomputable def seamEdgeTensor (e₁ : F₁.boundary.BdryEdge .target) :
    (glueComplex φ).EdgeTensor (glueFaceDim F₁ F₂) (Sum.inl e₁.val) :=
  fun x y =>
    let i₁ : Fin (F₁.faceDim (F₁.boundary.uniqueFace e₁.val (F₁.boundary.sideEdge_isFree e₁.property))) :=
      if h₁ : (glueComplex φ).sideOrient (seamSide1 φ e₁) = .outgoing then
        x ⟨seamSide1 φ e₁, seamSide1_edge φ e₁, h₁⟩
      else
        y ⟨seamSide1 φ e₁, seamSide1_edge φ e₁,
          by cases ho : (glueComplex φ).sideOrient (seamSide1 φ e₁)
             · rfl
             · exact absurd ho h₁⟩
    let i₂ : Fin (F₂.faceDim (F₂.boundary.uniqueFace (φ.eE e₁).val (F₂.boundary.sideEdge_isFree (φ.eE e₁).property))) :=
      if h₂ : (glueComplex φ).sideOrient (seamSide2 φ e₁) = .outgoing then
        x ⟨seamSide2 φ e₁, seamSide2_edge φ e₁, h₂⟩
      else
        y ⟨seamSide2 φ e₁, seamSide2_edge φ e₁,
          by cases ho : (glueComplex φ).sideOrient (seamSide2 φ e₁)
             · rfl
             · exact absurd ho h₂⟩
    if Fin.cast (φ.map_dim e₁) i₂ = i₁ then 1 else 0

private lemma seamEdgeTensor_in_in (e₁ : F₁.boundary.BdryEdge .target)
    (ho1 : (glueComplex φ).sideOrient (seamSide1 φ e₁) = .incoming)
    (ho2 : (glueComplex φ).sideOrient (seamSide2 φ e₁) = .incoming)
    (x : (glueComplex φ).EdgeOutIndex (glueFaceDim F₁ F₂) (Sum.inl e₁.val))
    (y : (glueComplex φ).EdgeInIndex (glueFaceDim F₁ F₂) (Sum.inl e₁.val)) :
    seamEdgeTensor φ e₁ x y =
      if Fin.cast (φ.map_dim e₁) (y ⟨seamSide2 φ e₁, seamSide2_edge φ e₁, ho2⟩) =
          (id (α := Fin (F₁.faceDim (F₁.boundary.uniqueFace e₁.val (F₁.boundary.sideEdge_isFree e₁.property))))
            (y ⟨seamSide1 φ e₁, seamSide1_edge φ e₁, ho1⟩)) then 1 else 0 := by
  have h1 : ¬((glueComplex φ).sideOrient (seamSide1 φ e₁) = .outgoing) := by rw [ho1]; decide
  have h2 : ¬((glueComplex φ).sideOrient (seamSide2 φ e₁) = .outgoing) := by rw [ho2]; decide
  exact if_congr (iff_of_eq (congrArg₂ Eq (congrArg (Fin.cast (φ.map_dim e₁)) (dite_eq_right h2)) (dite_eq_right h1))) rfl rfl

private lemma seamEdgeTensor_in_out (e₁ : F₁.boundary.BdryEdge .target)
    (ho1 : (glueComplex φ).sideOrient (seamSide1 φ e₁) = .incoming)
    (ho2 : (glueComplex φ).sideOrient (seamSide2 φ e₁) = .outgoing)
    (x : (glueComplex φ).EdgeOutIndex (glueFaceDim F₁ F₂) (Sum.inl e₁.val))
    (y : (glueComplex φ).EdgeInIndex (glueFaceDim F₁ F₂) (Sum.inl e₁.val)) :
    seamEdgeTensor φ e₁ x y =
      if (id (α := Fin (F₁.faceDim (F₁.boundary.uniqueFace e₁.val (F₁.boundary.sideEdge_isFree e₁.property))))
            (y ⟨seamSide1 φ e₁, seamSide1_edge φ e₁, ho1⟩)) =
          Fin.cast (φ.map_dim e₁) (x ⟨seamSide2 φ e₁, seamSide2_edge φ e₁, ho2⟩) then 1 else 0 := by
  have h1 : ¬((glueComplex φ).sideOrient (seamSide1 φ e₁) = .outgoing) := by rw [ho1]; decide
  exact if_congr
    ((iff_of_eq (congrArg₂ Eq (congrArg (Fin.cast (φ.map_dim e₁)) (dite_eq_left ho2)) (dite_eq_right h1))).trans eq_comm)
    rfl rfl

private lemma seamEdgeTensor_out_in (e₁ : F₁.boundary.BdryEdge .target)
    (ho1 : (glueComplex φ).sideOrient (seamSide1 φ e₁) = .outgoing)
    (ho2 : (glueComplex φ).sideOrient (seamSide2 φ e₁) = .incoming)
    (x : (glueComplex φ).EdgeOutIndex (glueFaceDim F₁ F₂) (Sum.inl e₁.val))
    (y : (glueComplex φ).EdgeInIndex (glueFaceDim F₁ F₂) (Sum.inl e₁.val)) :
    seamEdgeTensor φ e₁ x y =
      if Fin.cast (φ.map_dim e₁) (y ⟨seamSide2 φ e₁, seamSide2_edge φ e₁, ho2⟩) =
          (id (α := Fin (F₁.faceDim (F₁.boundary.uniqueFace e₁.val (F₁.boundary.sideEdge_isFree e₁.property))))
            (x ⟨seamSide1 φ e₁, seamSide1_edge φ e₁, ho1⟩)) then 1 else 0 := by
  have h2 : ¬((glueComplex φ).sideOrient (seamSide2 φ e₁) = .outgoing) := by rw [ho2]; decide
  exact if_congr (iff_of_eq (congrArg₂ Eq (congrArg (Fin.cast (φ.map_dim e₁)) (dite_eq_right h2)) (dite_eq_left ho1))) rfl rfl

private lemma seamEdgeTensor_out_out (e₁ : F₁.boundary.BdryEdge .target)
    (ho1 : (glueComplex φ).sideOrient (seamSide1 φ e₁) = .outgoing)
    (ho2 : (glueComplex φ).sideOrient (seamSide2 φ e₁) = .outgoing)
    (x : (glueComplex φ).EdgeOutIndex (glueFaceDim F₁ F₂) (Sum.inl e₁.val))
    (y : (glueComplex φ).EdgeInIndex (glueFaceDim F₁ F₂) (Sum.inl e₁.val)) :
    seamEdgeTensor φ e₁ x y =
      if Fin.cast (φ.map_dim e₁) (x ⟨seamSide2 φ e₁, seamSide2_edge φ e₁, ho2⟩) =
          (id (α := Fin (F₁.faceDim (F₁.boundary.uniqueFace e₁.val (F₁.boundary.sideEdge_isFree e₁.property))))
            (x ⟨seamSide1 φ e₁, seamSide1_edge φ e₁, ho1⟩)) then 1 else 0 :=
  if_congr (iff_of_eq (congrArg₂ Eq (congrArg (Fin.cast (φ.map_dim e₁)) (dite_eq_left ho2)) (dite_eq_left ho1))) rfl rfl

private lemma kronecker_intertwine_out_in {n : ℕ}
    (ρ₁ ρ₂ : G →* Matrix (Fin n) (Fin n) ℂ) (hρ : ∀ g i j, ρ₂ g i j = ρ₁ g i j)
    (g : G) (a' b' : Fin n) :
    ∑ a : Fin n, ∑ b : Fin n,
      ρ₁ g a a' * ρ₂ g⁻¹ b' b * (if b = a then (1 : ℂ) else 0) =
      if b' = a' then 1 else 0 := by
  calc
    ∑ a : Fin n, ∑ b : Fin n, ρ₁ g a a' * ρ₂ g⁻¹ b' b * (if b = a then (1 : ℂ) else 0)
      = ∑ a : Fin n, ρ₁ g⁻¹ b' a * ρ₁ g a a' := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · simp [hρ, mul_comm]
        · intro b _ hba
          simp [hba]
        · intro h
          exact absurd (Finset.mem_univ a) h
    _ = (ρ₁ g⁻¹ * ρ₁ g) b' a' := Matrix.mul_apply.symm
    _ = (1 : Matrix (Fin n) (Fin n) ℂ) b' a' := by rw [← map_mul, inv_mul_cancel, map_one]
    _ = if b' = a' then 1 else 0 := Matrix.one_apply

private lemma seam_rep_cast (e₁ : F₁.boundary.BdryEdge .target) (g : G)
    (i j : Fin (F₁.faceDim (F₁.boundary.uniqueFace e₁.val (F₁.boundary.sideEdge_isFree e₁.property)))) :
    let d₁ := F₁.faceDim (F₁.boundary.uniqueFace e₁.val (F₁.boundary.sideEdge_isFree e₁.property))
    let d₂ := F₂.faceDim (F₂.boundary.uniqueFace (φ.eE e₁).val (F₂.boundary.sideEdge_isFree (φ.eE e₁).property))
    let ρ₁ := F₁.faceRep (F₁.boundary.uniqueFace e₁.val (F₁.boundary.sideEdge_isFree e₁.property))
    let ρ₂ := F₂.faceRep (F₂.boundary.uniqueFace (φ.eE e₁).val (F₂.boundary.sideEdge_isFree (φ.eE e₁).property))
    let hdim : d₂ = d₁ := φ.map_dim e₁
    match (glueComplex φ).sideOrient (seamSide1 φ e₁), (glueComplex φ).sideOrient (seamSide2 φ e₁) with
    | .outgoing, .incoming =>
      ρ₂ g (Fin.cast hdim.symm i) (Fin.cast hdim.symm j) = ρ₁ g i j
    | .incoming, .outgoing =>
      ρ₂ g (Fin.cast hdim.symm i) (Fin.cast hdim.symm j) = ρ₁ g i j
    | .outgoing, .outgoing =>
      ρ₂ g (Fin.cast hdim.symm i) (Fin.cast hdim.symm j) = dualRep ρ₁ g i j
    | .incoming, .incoming =>
      ρ₂ g (Fin.cast hdim.symm i) (Fin.cast hdim.symm j) = dualRep ρ₁ g i j := by
  have hrep := φ.map_rep e₁
  cases ho1 : (glueComplex φ).sideOrient (seamSide1 φ e₁) <;>
    cases ho2 : (glueComplex φ).sideOrient (seamSide2 φ e₁)
  · have hm1 : ¬F₁.boundary.matchesSide .target e₁ := by
      unfold CollaredBoundary.matchesSide; change (glueComplex φ).sideOrient (seamSide1 φ e₁) ≠ .outgoing
      rw [ho1]; decide
    have hm2 : F₂.boundary.matchesSide .source (φ.eE e₁) := by
      unfold CollaredBoundary.matchesSide; exact ho2
    have h := hrep g i j
    unfold CollaredBoundary.bdryRep at h
    rw [ite_eq_left hm2, ite_eq_right hm1] at h
    exact h
  · have hm1 : ¬F₁.boundary.matchesSide .target e₁ := by
      unfold CollaredBoundary.matchesSide; change (glueComplex φ).sideOrient (seamSide1 φ e₁) ≠ .outgoing
      rw [ho1]; decide
    have hm2 : ¬F₂.boundary.matchesSide .source (φ.eE e₁) := by
      unfold CollaredBoundary.matchesSide; change (glueComplex φ).sideOrient (seamSide2 φ e₁) ≠ .incoming
      rw [ho2]; decide
    have h := hrep g⁻¹ j i
    unfold CollaredBoundary.bdryRep at h
    rw [ite_eq_right hm2, ite_eq_right hm1, dualRep_inv_apply, dualRep_inv_apply] at h
    exact h
  · have hm1 : F₁.boundary.matchesSide .target e₁ := by
      unfold CollaredBoundary.matchesSide; exact ho1
    have hm2 : F₂.boundary.matchesSide .source (φ.eE e₁) := by
      unfold CollaredBoundary.matchesSide; exact ho2
    have h := hrep g i j
    unfold CollaredBoundary.bdryRep at h
    rw [ite_eq_left hm2, ite_eq_left hm1] at h
    exact h
  · have hm1 : F₁.boundary.matchesSide .target e₁ := by
      unfold CollaredBoundary.matchesSide; exact ho1
    have hm2 : ¬F₂.boundary.matchesSide .source (φ.eE e₁) := by
      unfold CollaredBoundary.matchesSide; change (glueComplex φ).sideOrient (seamSide2 φ e₁) ≠ .incoming
      rw [ho2]; decide
    have h := hrep g⁻¹ j i
    unfold CollaredBoundary.bdryRep at h
    rw [ite_eq_right hm2, ite_eq_left hm1, dualRep_inv_apply] at h
    exact h

private lemma seamEdgeTensor_isIntertwiner (e₁ : F₁.boundary.BdryEdge .target) :
    (glueComplex φ).IsEdgeIntertwiner (glueFaceDim F₁ F₂) (glueFaceRep F₁ F₂)
      (Sum.inl e₁.val) (seamEdgeTensor φ e₁) := by
  intro g x' y'
  let d₁ := F₁.faceDim (F₁.boundary.uniqueFace e₁.val (F₁.boundary.sideEdge_isFree e₁.property))
  let d₂ := F₂.faceDim (F₂.boundary.uniqueFace (φ.eE e₁).val (F₂.boundary.sideEdge_isFree (φ.eE e₁).property))
  let hdim : d₂ = d₁ := φ.map_dim e₁
  let ρ₁ := F₁.faceRep (F₁.boundary.uniqueFace e₁.val (F₁.boundary.sideEdge_isFree e₁.property))
  let ρ₂ := F₂.faceRep (F₂.boundary.uniqueFace (φ.eE e₁).val (F₂.boundary.sideEdge_isFree (φ.eE e₁).property))
  let ρ₂' : G →* Matrix (Fin d₁) (Fin d₁) ℂ :=
    { toFun := fun h i j => ρ₂ h (Fin.cast hdim.symm i) (Fin.cast hdim.symm j)
      map_one' := by ext i j; simp [Matrix.one_apply]
      map_mul' := fun g₁ g₂ => by
        ext i j
        simp only [map_mul, Matrix.mul_apply]
        exact Fintype.sum_equiv (Fin.castOrderIso hdim).toEquiv _ _ fun k => by
          simp [Fin.castOrderIso] }
  have hρ₂'_cast : ∀ (h : G) (i j : Fin d₂),
      ρ₂' h (Fin.cast hdim i) (Fin.cast hdim j) = ρ₂ h i j := by
    intro h i j
    exact congrArg₂ (ρ₂ h) (Fin.ext rfl) (Fin.ext rfl)
  have hrep := seam_rep_cast φ e₁
  cases ho1 : (glueComplex φ).sideOrient (seamSide1 φ e₁) <;>
    cases ho2 : (glueComplex φ).sideOrient (seamSide2 φ e₁)
  · have hout_empty : IsEmpty ((glueComplex φ).OutSide (Sum.inl e₁.val)) :=
      ⟨fun ⟨t, ht1, ht2⟩ => by
        rcases seam_side_cases φ e₁ t ht1 with rfl | rfl
        · exact absurd (ho1.symm.trans ht2) (by decide)
        · exact absurd (ho2.symm.trans ht2) (by decide)⟩
    let t₁ : (glueComplex φ).InSide (Sum.inl e₁.val) := ⟨seamSide1 φ e₁, seamSide1_edge φ e₁, ho1⟩
    let t₂ : (glueComplex φ).InSide (Sum.inl e₁.val) := ⟨seamSide2 φ e₁, seamSide2_edge φ e₁, ho2⟩
    let inE : (glueComplex φ).InSide (Sum.inl e₁.val) ≃ Bool :=
      { toFun := fun t => if t = t₁ then true else false
        invFun := fun b => if b then t₁ else t₂
        left_inv := fun ⟨t, ht1, ht2⟩ => by
          rcases seam_side_cases φ e₁ t ht1 with rfl | rfl
          · simp [t₁]
          · have hne : (⟨seamSide2 φ e₁, ht1, ht2⟩ : (glueComplex φ).InSide (Sum.inl e₁.val)) ≠ t₁ :=
              fun h => seamSide1_ne_seamSide2 φ e₁ (congrArg Subtype.val h).symm
            simp [hne, t₂]
        right_inv := fun b => by
          cases b
          · have hne : t₂ ≠ t₁ := fun h => seamSide1_ne_seamSide2 φ e₁ (congrArg Subtype.val h).symm
            simp [hne]
          · simp }
    let idxIn : (glueComplex φ).EdgeInIndex (glueFaceDim F₁ F₂) (Sum.inl e₁.val) ≃ Fin d₁ × Fin d₁ :=
      { toFun := fun y => (y t₁, Fin.cast hdim (y t₂))
        invFun := fun p t =>
          if h : t = t₁ then h ▸ p.1
          else
            have ht2 : t = t₂ := by
              rcases seam_side_cases φ e₁ t.val t.property.1 with h1 | h2
              · exact absurd (Subtype.ext h1) h
              · exact Subtype.ext h2
            ht2 ▸ Fin.cast hdim.symm p.2
        left_inv := fun y => by
          funext t
          dsimp only
          split_ifs with h
          · subst h; rfl
          · have ht2 : t = t₂ := by
              rcases seam_side_cases φ e₁ t.val t.property.1 with h1 | h2
              · exact absurd (Subtype.ext h1) h
              · exact Subtype.ext h2
            subst ht2
            exact Fin.ext rfl
        right_inv := fun ⟨a, b⟩ => by
          have hne : t₂ ≠ t₁ := fun h => seamSide1_ne_seamSide2 φ e₁ (congrArg Subtype.val h).symm
          ext
          · simp
          · simp only [hne, ↓reduceDIte]
            rfl }
    have hρeq : ∀ h i j, (dualRep ρ₂') h i j = ρ₁ h i j := by
      intro h i j
      have h1 := hrep h⁻¹ j i
      rw [ho1, ho2] at h1
      change ρ₂ h⁻¹ (Fin.cast hdim.symm j) (Fin.cast hdim.symm i) = ρ₁ h i j
      rw [h1, dualRep_inv_apply]
    rw [Fintype.sum_unique]
    let x₀ : (glueComplex φ).EdgeOutIndex (glueFaceDim F₁ F₂) (Sum.inl e₁.val) := default
    have hsum :
        (∑ y : (glueComplex φ).EdgeInIndex (glueFaceDim F₁ F₂) (Sum.inl e₁.val),
          (∏ s : (glueComplex φ).OutSide (Sum.inl e₁.val),
              glueFaceRep F₁ F₂ s.val.fst g (x₀ s) (x' s)) *
            (∏ s : (glueComplex φ).InSide (Sum.inl e₁.val),
              glueFaceRep F₁ F₂ s.val.fst g⁻¹ (y' s) (y s)) *
            seamEdgeTensor φ e₁ x₀ y) =
        ∑ p : Fin d₁ × Fin d₁,
          (dualRep ρ₂') g p.2 (idxIn y').2 * ρ₁ g⁻¹ (idxIn y').1 p.1 *
            (if p.2 = p.1 then (1 : ℂ) else 0) := by
      refine Fintype.sum_equiv idxIn _ _ fun y => ?_
      have hout1 : (∏ s : (glueComplex φ).OutSide (Sum.inl e₁.val),
          glueFaceRep F₁ F₂ s.val.fst g (x₀ s) (x' s)) = 1 :=
        Finset.prod_eq_one fun s _ => isEmptyElim s
      have hin1 : (∏ s : (glueComplex φ).InSide (Sum.inl e₁.val),
          glueFaceRep F₁ F₂ s.val.fst g⁻¹ (y' s) (y s)) =
          ρ₁ g⁻¹ (y' t₁) (y t₁) * (dualRep ρ₂') g (Fin.cast hdim (y t₂)) (Fin.cast hdim (y' t₂)) := by
        have hp := Fintype.prod_equiv inE
          (fun s : (glueComplex φ).InSide (Sum.inl e₁.val) =>
            glueFaceRep F₁ F₂ s.val.fst g⁻¹ (y' s) (y s))
          (fun b : Bool => if b then ρ₁ g⁻¹ (y' t₁) (y t₁)
            else ρ₂ g⁻¹ (y' t₂) (y t₂))
          (fun s => by
            by_cases hs : s = t₁
            · subst hs; simp [inE]; rfl
            · have hs2 : s = t₂ := by
                rcases seam_side_cases φ e₁ s.val s.property.1 with h1 | h2
                · exact absurd (Subtype.ext h1) hs
                · exact Subtype.ext h2
              subst hs2
              simp [inE, hs]; rfl)
        rw [hp, Fintype.prod_bool]
        simp only [↓reduceIte, Bool.false_eq_true]
        exact congrArg (ρ₁ g⁻¹ (y' t₁) (y t₁) * ·)
          ((hρ₂'_cast g⁻¹ (y' t₂) (y t₂)).symm.trans (dualRep_apply ρ₂' g _ _).symm)
      have ht : seamEdgeTensor φ e₁ x₀ y = if (idxIn y).2 = (idxIn y).1 then 1 else 0 :=
        seamEdgeTensor_in_in φ e₁ ho1 ho2 x₀ y
      rw [hout1, one_mul, hin1, ht]
      dsimp only [idxIn, Equiv.coe_fn_mk]
      rw [mul_comm (ρ₁ g⁻¹ (y' t₁) (y t₁))]
    rw [hsum, Fintype.sum_prod_type_right]
    dsimp only
    have hk := kronecker_intertwine_out_in (dualRep ρ₂') ρ₁ (fun h i j => (hρeq h i j).symm) g
      (idxIn y').2 (idxIn y').1
    have hk' :
        (∑ b : Fin d₁, ∑ a : Fin d₁,
          (dualRep ρ₂') g b (idxIn y').2 * ρ₁ g⁻¹ (idxIn y').1 a *
            (if b = a then (1 : ℂ) else 0)) =
        if (idxIn y').2 = (idxIn y').1 then 1 else 0 := by
      have heq :
          (∑ b : Fin d₁, ∑ a : Fin d₁,
            (dualRep ρ₂') g b (idxIn y').2 * ρ₁ g⁻¹ (idxIn y').1 a *
              (if b = a then (1 : ℂ) else 0)) =
          ∑ b : Fin d₁, ∑ a : Fin d₁,
            (dualRep ρ₂') g b (idxIn y').2 * ρ₁ g⁻¹ (idxIn y').1 a *
              (if a = b then (1 : ℂ) else 0) :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
          by_cases hab : a = b
          · rw [ite_eq_left hab, ite_eq_left hab.symm]
          · rw [ite_eq_right hab, ite_eq_right (Ne.symm hab)]
      rw [heq, hk]
      by_cases h' : (idxIn y').1 = (idxIn y').2
      · rw [ite_eq_left h', ite_eq_left h'.symm]
      · rw [ite_eq_right h', ite_eq_right (Ne.symm h')]
    rw [hk']
    exact (seamEdgeTensor_in_in φ e₁ ho1 ho2 x' y').symm
  · let t₁ : (glueComplex φ).InSide (Sum.inl e₁.val) := ⟨seamSide1 φ e₁, seamSide1_edge φ e₁, ho1⟩
    let t₂ : (glueComplex φ).OutSide (Sum.inl e₁.val) := ⟨seamSide2 φ e₁, seamSide2_edge φ e₁, ho2⟩
    have hout_u : ∀ s : (glueComplex φ).OutSide (Sum.inl e₁.val), s = t₂ := fun ⟨s, hs1, hs2⟩ => by
      rcases seam_side_cases φ e₁ s hs1 with rfl | rfl
      · exact absurd (ho1.symm.trans hs2) (by decide)
      · rfl
    have hin_u : ∀ s : (glueComplex φ).InSide (Sum.inl e₁.val), s = t₁ := fun ⟨s, hs1, hs2⟩ => by
      rcases seam_side_cases φ e₁ s hs1 with rfl | rfl
      · rfl
      · exact absurd (ho2.symm.trans hs2) (by decide)
    let idxOut : (glueComplex φ).EdgeOutIndex (glueFaceDim F₁ F₂) (Sum.inl e₁.val) ≃ Fin d₁ :=
      { toFun := fun x => Fin.cast hdim (x t₂)
        invFun := fun i s => (hout_u s).symm ▸ Fin.cast hdim.symm i
        left_inv := fun x => by funext s; rw [hout_u s]; exact Fin.ext rfl
        right_inv := fun _ => Fin.ext rfl }
    let idxIn : (glueComplex φ).EdgeInIndex (glueFaceDim F₁ F₂) (Sum.inl e₁.val) ≃ Fin d₁ :=
      { toFun := fun y => y t₁
        invFun := fun i s => (hin_u s).symm ▸ i
        left_inv := fun y => by funext s; rw [hin_u s]
        right_inv := fun _ => rfl }
    have hρeq : ∀ h i j, ρ₁ h i j = ρ₂' h i j := by
      intro h i j
      have h1 := hrep h i j
      rw [ho1, ho2] at h1
      exact h1.symm
    have hsum :
        (∑ x : (glueComplex φ).EdgeOutIndex (glueFaceDim F₁ F₂) (Sum.inl e₁.val),
          ∑ y : (glueComplex φ).EdgeInIndex (glueFaceDim F₁ F₂) (Sum.inl e₁.val),
            (∏ s : (glueComplex φ).OutSide (Sum.inl e₁.val),
                glueFaceRep F₁ F₂ s.val.fst g (x s) (x' s)) *
              (∏ s : (glueComplex φ).InSide (Sum.inl e₁.val),
                glueFaceRep F₁ F₂ s.val.fst g⁻¹ (y' s) (y s)) *
              seamEdgeTensor φ e₁ x y) =
        ∑ a : Fin d₁, ∑ b : Fin d₁,
          ρ₂' g a (idxOut x') * ρ₁ g⁻¹ (idxIn y') b *
            (if b = a then (1 : ℂ) else 0) := by
      refine Fintype.sum_equiv idxOut _ _ fun x => ?_
      refine Fintype.sum_equiv idxIn _ _ fun y => ?_
      have hout1 : (∏ s : (glueComplex φ).OutSide (Sum.inl e₁.val),
          glueFaceRep F₁ F₂ s.val.fst g (x s) (x' s)) =
          ρ₂' g (idxOut x) (idxOut x') := by
        rw [Finset.prod_eq_single t₂]
        · exact (hρ₂'_cast g (x t₂) (x' t₂)).symm
        · intro s _ hs; exact absurd (hout_u s) hs
        · intro h; exact absurd (Finset.mem_univ t₂) h
      have hin1 : (∏ s : (glueComplex φ).InSide (Sum.inl e₁.val),
          glueFaceRep F₁ F₂ s.val.fst g⁻¹ (y' s) (y s)) = ρ₁ g⁻¹ (idxIn y') (idxIn y) := by
        rw [Finset.prod_eq_single t₁]
        · rfl
        · intro s _ hs; exact absurd (hin_u s) hs
        · intro h; exact absurd (Finset.mem_univ t₁) h
      have ht : seamEdgeTensor φ e₁ x y = if idxIn y = idxOut x then 1 else 0 :=
        seamEdgeTensor_in_out φ e₁ ho1 ho2 x y
      rw [hout1, hin1, ht]
    rw [hsum, kronecker_intertwine_out_in ρ₂' ρ₁ hρeq g (idxOut x') (idxIn y')]
    exact (seamEdgeTensor_in_out φ e₁ ho1 ho2 x' y').symm
  · let t₁ : (glueComplex φ).OutSide (Sum.inl e₁.val) := ⟨seamSide1 φ e₁, seamSide1_edge φ e₁, ho1⟩
    let t₂ : (glueComplex φ).InSide (Sum.inl e₁.val) := ⟨seamSide2 φ e₁, seamSide2_edge φ e₁, ho2⟩
    have hout_u : ∀ s : (glueComplex φ).OutSide (Sum.inl e₁.val), s = t₁ := fun ⟨s, hs1, hs2⟩ => by
      rcases seam_side_cases φ e₁ s hs1 with rfl | rfl
      · rfl
      · exact absurd (ho2.symm.trans hs2) (by decide)
    have hin_u : ∀ s : (glueComplex φ).InSide (Sum.inl e₁.val), s = t₂ := fun ⟨s, hs1, hs2⟩ => by
      rcases seam_side_cases φ e₁ s hs1 with rfl | rfl
      · exact absurd (ho1.symm.trans hs2) (by decide)
      · rfl
    let idxOut : (glueComplex φ).EdgeOutIndex (glueFaceDim F₁ F₂) (Sum.inl e₁.val) ≃ Fin d₁ :=
      { toFun := fun x => x t₁
        invFun := fun i s => (hout_u s).symm ▸ i
        left_inv := fun x => by funext s; rw [hout_u s]
        right_inv := fun _ => rfl }
    let idxIn : (glueComplex φ).EdgeInIndex (glueFaceDim F₁ F₂) (Sum.inl e₁.val) ≃ Fin d₁ :=
      { toFun := fun y => Fin.cast hdim (y t₂)
        invFun := fun i s => (hin_u s).symm ▸ Fin.cast hdim.symm i
        left_inv := fun y => by funext s; rw [hin_u s]; exact Fin.ext rfl
        right_inv := fun _ => Fin.ext rfl }
    have hρeq : ∀ h i j, ρ₂' h i j = ρ₁ h i j := by
      intro h i j
      have h1 := hrep h i j
      rw [ho1, ho2] at h1
      exact h1
    have hsum :
        (∑ x : (glueComplex φ).EdgeOutIndex (glueFaceDim F₁ F₂) (Sum.inl e₁.val),
          ∑ y : (glueComplex φ).EdgeInIndex (glueFaceDim F₁ F₂) (Sum.inl e₁.val),
            (∏ s : (glueComplex φ).OutSide (Sum.inl e₁.val),
                glueFaceRep F₁ F₂ s.val.fst g (x s) (x' s)) *
              (∏ s : (glueComplex φ).InSide (Sum.inl e₁.val),
                glueFaceRep F₁ F₂ s.val.fst g⁻¹ (y' s) (y s)) *
              seamEdgeTensor φ e₁ x y) =
        ∑ a : Fin d₁, ∑ b : Fin d₁,
          ρ₁ g a (idxOut x') * ρ₂' g⁻¹ (idxIn y') b *
            (if b = a then (1 : ℂ) else 0) := by
      refine Fintype.sum_equiv idxOut _ _ fun x => ?_
      refine Fintype.sum_equiv idxIn _ _ fun y => ?_
      have hout1 : (∏ s : (glueComplex φ).OutSide (Sum.inl e₁.val),
          glueFaceRep F₁ F₂ s.val.fst g (x s) (x' s)) = ρ₁ g (idxOut x) (idxOut x') := by
        rw [Finset.prod_eq_single t₁]
        · rfl
        · intro s _ hs; exact absurd (hout_u s) hs
        · intro h; exact absurd (Finset.mem_univ t₁) h
      have hin1 : (∏ s : (glueComplex φ).InSide (Sum.inl e₁.val),
          glueFaceRep F₁ F₂ s.val.fst g⁻¹ (y' s) (y s)) =
          ρ₂' g⁻¹ (idxIn y') (idxIn y) := by
        rw [Finset.prod_eq_single t₂]
        · exact (hρ₂'_cast g⁻¹ (y' t₂) (y t₂)).symm
        · intro s _ hs; exact absurd (hin_u s) hs
        · intro h; exact absurd (Finset.mem_univ t₂) h
      have ht : seamEdgeTensor φ e₁ x y = if idxIn y = idxOut x then 1 else 0 :=
        seamEdgeTensor_out_in φ e₁ ho1 ho2 x y
      rw [hout1, hin1, ht]
    rw [hsum, kronecker_intertwine_out_in ρ₁ ρ₂' hρeq g (idxOut x') (idxIn y')]
    exact (seamEdgeTensor_out_in φ e₁ ho1 ho2 x' y').symm
  · have hin_empty : IsEmpty ((glueComplex φ).InSide (Sum.inl e₁.val)) :=
      ⟨fun ⟨t, ht1, ht2⟩ => by
        rcases seam_side_cases φ e₁ t ht1 with rfl | rfl
        · exact absurd (ho1.symm.trans ht2) (by decide)
        · exact absurd (ho2.symm.trans ht2) (by decide)⟩
    let t₁ : (glueComplex φ).OutSide (Sum.inl e₁.val) := ⟨seamSide1 φ e₁, seamSide1_edge φ e₁, ho1⟩
    let t₂ : (glueComplex φ).OutSide (Sum.inl e₁.val) := ⟨seamSide2 φ e₁, seamSide2_edge φ e₁, ho2⟩
    let outE : (glueComplex φ).OutSide (Sum.inl e₁.val) ≃ Bool :=
      { toFun := fun t => if t = t₁ then true else false
        invFun := fun b => if b then t₁ else t₂
        left_inv := fun ⟨t, ht1, ht2⟩ => by
          rcases seam_side_cases φ e₁ t ht1 with rfl | rfl
          · simp [t₁]
          · have hne : (⟨seamSide2 φ e₁, ht1, ht2⟩ : (glueComplex φ).OutSide (Sum.inl e₁.val)) ≠ t₁ :=
              fun h => seamSide1_ne_seamSide2 φ e₁ (congrArg Subtype.val h).symm
            simp [hne, t₂]
        right_inv := fun b => by
          cases b
          · have hne : t₂ ≠ t₁ := fun h => seamSide1_ne_seamSide2 φ e₁ (congrArg Subtype.val h).symm
            simp [hne]
          · simp }
    let idxOut : (glueComplex φ).EdgeOutIndex (glueFaceDim F₁ F₂) (Sum.inl e₁.val) ≃ Fin d₁ × Fin d₁ :=
      { toFun := fun x => (x t₁, Fin.cast hdim (x t₂))
        invFun := fun p t =>
          if h : t = t₁ then h ▸ p.1
          else
            have ht2 : t = t₂ := by
              rcases seam_side_cases φ e₁ t.val t.property.1 with h1 | h2
              · exact absurd (Subtype.ext h1) h
              · exact Subtype.ext h2
            ht2 ▸ Fin.cast hdim.symm p.2
        left_inv := fun x => by
          funext t
          dsimp only
          split_ifs with h
          · subst h; rfl
          · have ht2 : t = t₂ := by
              rcases seam_side_cases φ e₁ t.val t.property.1 with h1 | h2
              · exact absurd (Subtype.ext h1) h
              · exact Subtype.ext h2
            subst ht2
            exact Fin.ext rfl
        right_inv := fun ⟨a, b⟩ => by
          have hne : t₂ ≠ t₁ := fun h => seamSide1_ne_seamSide2 φ e₁ (congrArg Subtype.val h).symm
          ext
          · simp
          · simp only [hne, ↓reduceDIte]
            rfl }
    have hρeq : ∀ h i j, (dualRep ρ₂') h i j = ρ₁ h i j := by
      intro h i j
      have h1 := hrep h⁻¹ j i
      rw [ho1, ho2] at h1
      change ρ₂ h⁻¹ (Fin.cast hdim.symm j) (Fin.cast hdim.symm i) = ρ₁ h i j
      rw [h1, dualRep_inv_apply]
    have hsum :
        (∑ x : (glueComplex φ).EdgeOutIndex (glueFaceDim F₁ F₂) (Sum.inl e₁.val),
          ∑ y : (glueComplex φ).EdgeInIndex (glueFaceDim F₁ F₂) (Sum.inl e₁.val),
            (∏ s : (glueComplex φ).OutSide (Sum.inl e₁.val),
                glueFaceRep F₁ F₂ s.val.fst g (x s) (x' s)) *
              (∏ s : (glueComplex φ).InSide (Sum.inl e₁.val),
                glueFaceRep F₁ F₂ s.val.fst g⁻¹ (y' s) (y s)) *
              seamEdgeTensor φ e₁ x y) =
        ∑ p : Fin d₁ × Fin d₁,
          ρ₁ g p.1 (idxOut x').1 * (dualRep ρ₂') g⁻¹ (idxOut x').2 p.2 *
            (if p.2 = p.1 then (1 : ℂ) else 0) := by
      refine Fintype.sum_equiv idxOut _ _ fun x => ?_
      rw [Fintype.sum_unique]
      let y₀ : (glueComplex φ).EdgeInIndex (glueFaceDim F₁ F₂) (Sum.inl e₁.val) := default
      have hin1 : (∏ s : (glueComplex φ).InSide (Sum.inl e₁.val),
          glueFaceRep F₁ F₂ s.val.fst g⁻¹ (y' s) (y₀ s)) = 1 :=
        Finset.prod_eq_one fun s _ => isEmptyElim s
      have hout1 : (∏ s : (glueComplex φ).OutSide (Sum.inl e₁.val),
          glueFaceRep F₁ F₂ s.val.fst g (x s) (x' s)) =
          ρ₁ g (x t₁) (x' t₁) * (dualRep ρ₂') g⁻¹ (Fin.cast hdim (x' t₂)) (Fin.cast hdim (x t₂)) := by
        have hp := Fintype.prod_equiv outE
          (fun s : (glueComplex φ).OutSide (Sum.inl e₁.val) =>
            glueFaceRep F₁ F₂ s.val.fst g (x s) (x' s))
          (fun b : Bool => if b then ρ₁ g (x t₁) (x' t₁) else ρ₂ g (x t₂) (x' t₂))
          (fun s => by
            by_cases hs : s = t₁
            · subst hs; simp [outE]; rfl
            · have hs2 : s = t₂ := by
                rcases seam_side_cases φ e₁ s.val s.property.1 with h1 | h2
                · exact absurd (Subtype.ext h1) hs
                · exact Subtype.ext h2
              subst hs2
              simp [outE, hs]; rfl)
        rw [hp, Fintype.prod_bool]
        simp only [↓reduceIte, Bool.false_eq_true]
        exact congrArg (ρ₁ g (x t₁) (x' t₁) * ·)
          ((hρ₂'_cast g (x t₂) (x' t₂)).symm.trans (dualRep_inv_apply ρ₂' g _ _).symm)
      have ht : seamEdgeTensor φ e₁ x y₀ = if (idxOut x).2 = (idxOut x).1 then 1 else 0 :=
        seamEdgeTensor_out_out φ e₁ ho1 ho2 x y₀
      rw [hin1, mul_one, hout1, ht]
      rfl
    rw [hsum, Fintype.sum_prod_type]
    dsimp only
    rw [kronecker_intertwine_out_in ρ₁ (dualRep ρ₂') hρeq g (idxOut x').1 (idxOut x').2]
    exact (seamEdgeTensor_out_out φ e₁ ho1 ho2 x' y').symm

noncomputable def glueSpinFoam : LabelledSpinFoam G where
  complex := glueComplex φ
  boundary := glueBoundary φ
  faceDim := glueFaceDim F₁ F₂
  faceRep := glueFaceRep F₁ F₂
  edgeTensor e he :=
    match e, he with
    | Sum.inl e₁, he =>
      if ht₁ : F₁.boundary.isTargetEdge e₁ then
        seamEdgeTensor φ ⟨e₁, ht₁⟩
      else
        have hnf₁ : ¬F₁.boundary.isFree e₁ := fun h => h.elim (fun hs => he (Or.inl hs)) ht₁
        fun x y => F₁.edgeTensor e₁ hnf₁ (leftOutIdxEquiv φ ht₁ x) (leftInIdxEquiv φ ht₁ y)
    | Sum.inr e₂, he =>
      have hnf₂ : ¬F₂.boundary.isFree e₂.val :=
        fun h => h.elim e₂.property (fun ht => he (Or.inr ht))
      fun x y => F₂.edgeTensor e₂.val hnf₂ (rightOutIdxEquiv φ e₂ x) (rightInIdxEquiv φ e₂ y)
  edgeIntertwiner e he := by
    cases e with
    | inl e₁ =>
      dsimp only
      split_ifs with ht₁
      · exact seamEdgeTensor_isIntertwiner φ ⟨e₁, ht₁⟩
      · have hnf₁ : ¬F₁.boundary.isFree e₁ := fun h => h.elim (fun hs => he (Or.inl hs)) ht₁
        intro g x' y'
        refine (Fintype.sum_equiv (leftOutIdxEquiv φ ht₁) _
          (fun a => ∑ b : F₁.complex.EdgeInIndex F₁.faceDim e₁,
            (∏ s : F₁.complex.OutSide e₁,
                F₁.faceRep s.val.fst g (a s) (leftOutIdxEquiv φ ht₁ x' s)) *
              (∏ s : F₁.complex.InSide e₁,
                F₁.faceRep s.val.fst g⁻¹ (leftInIdxEquiv φ ht₁ y' s) (b s)) *
              F₁.edgeTensor e₁ hnf₁ a b) ?_).trans
          (F₁.edgeIntertwiner e₁ hnf₁ g (leftOutIdxEquiv φ ht₁ x') (leftInIdxEquiv φ ht₁ y'))
        intro x
        refine Fintype.sum_equiv (leftInIdxEquiv φ ht₁) _ _ fun y => ?_
        have h1 :
            (∏ s : (glueComplex φ).OutSide (Sum.inl e₁),
                glueFaceRep F₁ F₂ s.val.fst g (x s) (x' s)) =
            ∏ s : F₁.complex.OutSide e₁,
                F₁.faceRep s.val.fst g (leftOutIdxEquiv φ ht₁ x s) (leftOutIdxEquiv φ ht₁ x' s) := by
          refine Fintype.prod_equiv (leftOutSideEquiv φ ht₁) _ _ ?_
          rintro ⟨⟨f | f, i⟩, h1, h2⟩
          · rfl
          · exfalso
            change inrE φ (F₂.complex.faceEdge f i) = Sum.inl e₁ at h1
            unfold inrE at h1
            split_ifs at h1 with hs
            exact ht₁ (Sum.inl.inj h1 ▸ (φ.eE.symm ⟨_, hs⟩).property)
        have h2 :
            (∏ s : (glueComplex φ).InSide (Sum.inl e₁),
                glueFaceRep F₁ F₂ s.val.fst g⁻¹ (y' s) (y s)) =
            ∏ s : F₁.complex.InSide e₁,
                F₁.faceRep s.val.fst g⁻¹ (leftInIdxEquiv φ ht₁ y' s) (leftInIdxEquiv φ ht₁ y s) := by
          refine Fintype.prod_equiv (leftInSideEquiv φ ht₁) _ _ ?_
          rintro ⟨⟨f | f, i⟩, h1, h2⟩
          · rfl
          · exfalso
            change inrE φ (F₂.complex.faceEdge f i) = Sum.inl e₁ at h1
            unfold inrE at h1
            split_ifs at h1 with hs
            exact ht₁ (Sum.inl.inj h1 ▸ (φ.eE.symm ⟨_, hs⟩).property)
        rw [h1, h2]
    | inr e₂ =>
      have hnf₂ : ¬F₂.boundary.isFree e₂.val :=
        fun h => h.elim e₂.property (fun ht => he (Or.inr ht))
      intro g x' y'
      refine (Fintype.sum_equiv (rightOutIdxEquiv φ e₂) _
        (fun a => ∑ b : F₂.complex.EdgeInIndex F₂.faceDim e₂.val,
          (∏ s : F₂.complex.OutSide e₂.val,
              F₂.faceRep s.val.fst g (a s) (rightOutIdxEquiv φ e₂ x' s)) *
            (∏ s : F₂.complex.InSide e₂.val,
              F₂.faceRep s.val.fst g⁻¹ (rightInIdxEquiv φ e₂ y' s) (b s)) *
            F₂.edgeTensor e₂.val hnf₂ a b) ?_).trans
        (F₂.edgeIntertwiner e₂.val hnf₂ g (rightOutIdxEquiv φ e₂ x') (rightInIdxEquiv φ e₂ y'))
      intro x
      refine Fintype.sum_equiv (rightInIdxEquiv φ e₂) _ _ fun y => ?_
      have h1 :
          (∏ s : (glueComplex φ).OutSide (Sum.inr e₂),
              glueFaceRep F₁ F₂ s.val.fst g (x s) (x' s)) =
          ∏ s : F₂.complex.OutSide e₂.val,
              F₂.faceRep s.val.fst g (rightOutIdxEquiv φ e₂ x s) (rightOutIdxEquiv φ e₂ x' s) := by
        refine Fintype.prod_equiv (rightOutSideEquiv φ e₂) _ _ ?_
        rintro ⟨⟨f | f, i⟩, h1, h2⟩
        · exact absurd h1 (by simp [OrientedTwoComplex.sideEdge, glueComplex])
        · rfl
      have h2 :
          (∏ s : (glueComplex φ).InSide (Sum.inr e₂),
              glueFaceRep F₁ F₂ s.val.fst g⁻¹ (y' s) (y s)) =
          ∏ s : F₂.complex.InSide e₂.val,
              F₂.faceRep s.val.fst g⁻¹ (rightInIdxEquiv φ e₂ y' s) (rightInIdxEquiv φ e₂ y s) := by
        refine Fintype.prod_equiv (rightInSideEquiv φ e₂) _ _ ?_
        rintro ⟨⟨f | f, i⟩, h1, h2⟩
        · exact absurd h1 (by simp [OrientedTwoComplex.sideEdge, glueComplex])
        · rfl
      rw [h1, h2]

private def glueSourceVertEquiv :
    F₁.boundary.BdryVert .source ≃ (glueBoundary φ).BdryVert .source where
  toFun v := ⟨Sum.inl v.val, v.property⟩
  invFun
    | ⟨Sum.inl v, h⟩ => ⟨v, h⟩
    | ⟨Sum.inr _, h⟩ => False.elim h
  left_inv _ := rfl
  right_inv
    | ⟨Sum.inl _, _⟩ => rfl
    | ⟨Sum.inr _, h⟩ => False.elim h

private def glueSourceEdgeEquiv :
    F₁.boundary.BdryEdge .source ≃ (glueBoundary φ).BdryEdge .source where
  toFun e := ⟨Sum.inl e.val, e.property⟩
  invFun
    | ⟨Sum.inl e, h⟩ => ⟨e, h⟩
    | ⟨Sum.inr _, h⟩ => False.elim h
  left_inv _ := rfl
  right_inv
    | ⟨Sum.inl _, _⟩ => rfl
    | ⟨Sum.inr _, h⟩ => False.elim h

private def glueTargetVertEquiv :
    F₂.boundary.BdryVert .target ≃ (glueBoundary φ).BdryVert .target where
  toFun v := ⟨Sum.inr ⟨v.val, fun h => F₂.boundary.verts_disjoint v.val ⟨h, v.property⟩⟩, v.property⟩
  invFun
    | ⟨Sum.inl _, h⟩ => False.elim h
    | ⟨Sum.inr v, h⟩ => ⟨v.val, h⟩
  left_inv _ := rfl
  right_inv
    | ⟨Sum.inl _, h⟩ => False.elim h
    | ⟨Sum.inr _, _⟩ => rfl

private def glueTargetEdgeEquiv :
    F₂.boundary.BdryEdge .target ≃ (glueBoundary φ).BdryEdge .target where
  toFun e := ⟨Sum.inr ⟨e.val, fun h => F₂.boundary.edges_disjoint e.val ⟨h, e.property⟩⟩, e.property⟩
  invFun
    | ⟨Sum.inl _, h⟩ => False.elim h
    | ⟨Sum.inr e, h⟩ => ⟨e.val, h⟩
  left_inv _ := rfl
  right_inv
    | ⟨Sum.inl _, h⟩ => False.elim h
    | ⟨Sum.inr _, _⟩ => rfl

private theorem glue_uniqueFaceSide_source (e : F₁.boundary.BdryEdge .source) :
    (glueBoundary φ).uniqueFaceSide (Sum.inl e.val) (Or.inl e.property) =
      ⟨Sum.inl (F₁.boundary.uniqueFaceSide e.val (F₁.boundary.sideEdge_isFree e.property)).fst,
        (F₁.boundary.uniqueFaceSide e.val (F₁.boundary.sideEdge_isFree e.property)).snd⟩ := by
  refine ((glueBoundary φ).uniqueFaceSide_eq (e := Sum.inl e.val) (Or.inl e.property)
    (s := ⟨Sum.inl (F₁.boundary.uniqueFaceSide e.val (F₁.boundary.sideEdge_isFree e.property)).fst,
      (F₁.boundary.uniqueFaceSide e.val (F₁.boundary.sideEdge_isFree e.property)).snd⟩) ?_).symm
  exact congrArg Sum.inl (F₁.boundary.uniqueFaceSide_edge e.val (F₁.boundary.sideEdge_isFree e.property))

private theorem glue_uniqueFaceSide_target (e : F₂.boundary.BdryEdge .target) :
    (glueBoundary φ).uniqueFaceSide
        (Sum.inr ⟨e.val, fun h => F₂.boundary.edges_disjoint e.val ⟨h, e.property⟩⟩)
        (Or.inr e.property) =
      ⟨Sum.inr (F₂.boundary.uniqueFaceSide e.val (F₂.boundary.sideEdge_isFree e.property)).fst,
        (F₂.boundary.uniqueFaceSide e.val (F₂.boundary.sideEdge_isFree e.property)).snd⟩ := by
  refine ((glueBoundary φ).uniqueFaceSide_eq
    (e := Sum.inr ⟨e.val, fun h => F₂.boundary.edges_disjoint e.val ⟨h, e.property⟩⟩)
    (Or.inr e.property) ?_).symm
  have he := F₂.boundary.uniqueFaceSide_edge e.val (F₂.boundary.sideEdge_isFree e.property)
  change inrE φ (F₂.complex.sideEdge
    (F₂.boundary.uniqueFaceSide e.val (F₂.boundary.sideEdge_isFree e.property))) = _
  rw [he, inrE_nonSource φ]

private theorem glue_collarEdge_source (v : F₁.boundary.BdryVert .source) :
    (glueBoundary φ).collarEdge .source (glueSourceVertEquiv φ v) =
      Sum.inl (F₁.boundary.collarEdge .source v) := by
  refine ((glueBoundary φ).collarEdge_unique (v := glueSourceVertEquiv φ v) ?_ ?_).symm
  · rintro (h | h)
    · exact F₁.boundary.collarEdge_nonfree .source v (Or.inl h)
    · exact False.elim h
  · exact (F₁.boundary.collarEdge_incident .source v).elim
      (fun h => Or.inl (congrArg Sum.inl h)) (fun h => Or.inr (congrArg Sum.inl h))

private theorem glue_collarEdge_target (v : F₂.boundary.BdryVert .target) :
    (glueBoundary φ).collarEdge .target (glueTargetVertEquiv φ v) =
      Sum.inr ⟨F₂.boundary.collarEdge .target v,
        fun h => F₂.boundary.collarEdge_nonfree .target v (Or.inl h)⟩ := by
  refine ((glueBoundary φ).collarEdge_unique (v := glueTargetVertEquiv φ v) ?_ ?_).symm
  · rintro (h | h)
    · exact False.elim h
    · exact F₂.boundary.collarEdge_nonfree .target v (Or.inr h)
  · have hnsv : ¬F₂.boundary.isSourceVert v.val :=
      fun h => F₂.boundary.verts_disjoint v.val ⟨h, v.property⟩
    exact (F₂.boundary.collarEdge_incident .target v).elim
      (fun h => Or.inl (by change inrV φ (F₂.complex.edgeSrc _) = _; rw [h, inrV_nonSource φ hnsv]; rfl))
      (fun h => Or.inr (by change inrV φ (F₂.complex.edgeTgt _) = _; rw [h, inrV_nonSource φ hnsv]; rfl))

private lemma glue_source_edgeTensor_cast (v : F₁.boundary.BdryVert .source)
    (c : (glueComplex φ).Edge)
    (hc : c = Sum.inl (F₁.boundary.collarEdge .source v))
    (hnf : ¬(glueBoundary φ).isFree c)
    (x : (glueComplex φ).EdgeOutIndex (glueFaceDim F₁ F₂) c)
    (y : (glueComplex φ).EdgeInIndex (glueFaceDim F₁ F₂) c)
    (x₁ : F₁.complex.EdgeOutIndex F₁.faceDim (F₁.boundary.collarEdge .source v))
    (y₁ : F₁.complex.EdgeInIndex F₁.faceDim (F₁.boundary.collarEdge .source v))
    (hx : ∀ s : F₁.complex.OutSide (F₁.boundary.collarEdge .source v),
      (x ⟨⟨Sum.inl s.val.fst, s.val.snd⟩,
        by rw [hc]; exact congrArg Sum.inl s.property.1, s.property.2⟩).val = (x₁ s).val)
    (hy : ∀ s : F₁.complex.InSide (F₁.boundary.collarEdge .source v),
      (y ⟨⟨Sum.inl s.val.fst, s.val.snd⟩,
        by rw [hc]; exact congrArg Sum.inl s.property.1, s.property.2⟩).val = (y₁ s).val) :
    (glueSpinFoam φ).edgeTensor c hnf x y =
      F₁.edgeTensor (F₁.boundary.collarEdge .source v) (F₁.boundary.collarEdge_nonfree .source v) x₁ y₁ := by
  subst hc
  have hnt : ¬F₁.boundary.isTargetEdge (F₁.boundary.collarEdge .source v) :=
    fun h => F₁.boundary.collarEdge_nonfree .source v (Or.inr h)
  dsimp only [glueSpinFoam]
  rw [dite_eq_right hnt]
  congr 1
  · funext s
    exact Fin.ext (hx s)
  · funext s
    exact Fin.ext (hy s)

private lemma glue_target_edgeTensor_cast (v : F₂.boundary.BdryVert .target)
    (c : (glueComplex φ).Edge)
    (hc : c = Sum.inr ⟨F₂.boundary.collarEdge .target v,
      fun h => F₂.boundary.collarEdge_nonfree .target v (Or.inl h)⟩)
    (hnf : ¬(glueBoundary φ).isFree c)
    (x : (glueComplex φ).EdgeOutIndex (glueFaceDim F₁ F₂) c)
    (y : (glueComplex φ).EdgeInIndex (glueFaceDim F₁ F₂) c)
    (x₂ : F₂.complex.EdgeOutIndex F₂.faceDim (F₂.boundary.collarEdge .target v))
    (y₂ : F₂.complex.EdgeInIndex F₂.faceDim (F₂.boundary.collarEdge .target v))
    (hx : ∀ s : F₂.complex.OutSide (F₂.boundary.collarEdge .target v),
      (x ⟨⟨Sum.inr s.val.fst, s.val.snd⟩,
        by rw [hc]; change inrE φ (F₂.complex.sideEdge s.val) = _
           rw [s.property.1, inrE_nonSource φ], s.property.2⟩).val = (x₂ s).val)
    (hy : ∀ s : F₂.complex.InSide (F₂.boundary.collarEdge .target v),
      (y ⟨⟨Sum.inr s.val.fst, s.val.snd⟩,
        by rw [hc]; change inrE φ (F₂.complex.sideEdge s.val) = _
           rw [s.property.1, inrE_nonSource φ], s.property.2⟩).val = (y₂ s).val) :
    (glueSpinFoam φ).edgeTensor c hnf x y =
      F₂.edgeTensor (F₂.boundary.collarEdge .target v) (F₂.boundary.collarEdge_nonfree .target v) x₂ y₂ := by
  subst hc
  dsimp only [glueSpinFoam]
  congr 1
  · funext s
    exact Fin.ext (hx s)
  · funext s
    exact Fin.ext (hy s)

noncomputable def glue_source_iso :
    SpinNetworkIso F₁.sourceBoundary (glueSpinFoam φ).sourceBoundary where
  eV := glueSourceVertEquiv φ
  eE := glueSourceEdgeEquiv φ
  map_src _ := rfl
  map_tgt _ := rfl
  map_dim e := congrArg (glueFaceDim F₁ F₂) (congrArg Sigma.fst (glue_uniqueFaceSide_source φ e))
  map_rep e g i j := by
    have hside := glue_uniqueFaceSide_source φ e
    have hf : (glueBoundary φ).uniqueFace (Sum.inl e.val) (Or.inl e.property) =
        Sum.inl (F₁.boundary.uniqueFace e.val (Or.inl e.property)) := congrArg Sigma.fst hside
    have hmatch_iff :
        (glueBoundary φ).matchesSide .source (glueSourceEdgeEquiv φ e) ↔
          F₁.boundary.matchesSide .source e := by
      dsimp only [CollaredBoundary.matchesSide, glueSourceEdgeEquiv, Equiv.coe_fn_mk]
      rw [hside]
      rfl
    change (glueBoundary φ).bdryRep (glueFaceDim F₁ F₂) (glueFaceRep F₁ F₂) .source
        (glueSourceEdgeEquiv φ e) g _ _ =
      F₁.boundary.bdryRep F₁.faceDim F₁.faceRep .source e g i j
    unfold CollaredBoundary.bdryRep
    by_cases hm : F₁.boundary.matchesSide .source e
    · rw [ite_eq_left (hmatch_iff.mpr hm), ite_eq_left hm]
      exact rep_eq_cast (glueFaceDim F₁ F₂) (glueFaceRep F₁ F₂) hf g i j
    · rw [ite_eq_right (mt hmatch_iff.mp hm), ite_eq_right hm]
      exact rep_eq_cast (glueFaceDim F₁ F₂) (fun f => dualRep (glueFaceRep F₁ F₂ f)) hf g i j
  map_intertwiner v a b := by
    let Bg := glueBoundary φ
    let v' := glueSourceVertEquiv φ v
    have hc : Bg.collarEdge .source v' = Sum.inl (F₁.boundary.collarEdge .source v) :=
      glue_collarEdge_source φ v
    let a₁ : OutIndex (F₁.boundary.bdrySrc .source) (F₁.boundary.bdryDim F₁.faceDim .source) v :=
      fun e => Fin.cast (congrArg (glueFaceDim F₁ F₂) (congrArg Sigma.fst (glue_uniqueFaceSide_source φ e.val)))
        (a ⟨glueSourceEdgeEquiv φ e.val, congrArg (glueSourceVertEquiv φ) e.property⟩)
    let b₁ : InIndex (F₁.boundary.bdryTgt .source) (F₁.boundary.bdryDim F₁.faceDim .source) v :=
      fun e => Fin.cast (congrArg (glueFaceDim F₁ F₂) (congrArg Sigma.fst (glue_uniqueFaceSide_source φ e.val)))
        (b ⟨glueSourceEdgeEquiv φ e.val, congrArg (glueSourceVertEquiv φ) e.property⟩)
    refine glue_source_edgeTensor_cast φ v (Bg.collarEdge .source v') hc
      (Bg.collarEdge_nonfree .source v') _ _
      (F₁.boundary.boundaryIndexEquiv F₁.faceDim .source v (a₁, b₁)).1
      (F₁.boundary.boundaryIndexEquiv F₁.faceDim .source v (a₁, b₁)).2 ?_ ?_
    · intro s
      let t : (glueComplex φ).OutSide (Bg.collarEdge .source v') :=
        ⟨⟨Sum.inl s.val.fst, s.val.snd⟩, by rw [hc]; exact congrArg Sum.inl s.property.1, s.property.2⟩
      cases hs : F₁.boundary.outSideEquiv .source v s with
      | inl e =>
        let e' : {e : Bg.BdryEdge .source // Bg.bdrySrc .source e = v'} :=
          ⟨glueSourceEdgeEquiv φ e.val.val, congrArg (glueSourceVertEquiv φ) e.val.property⟩
        have hside := glue_uniqueFaceSide_source φ e.val.val
        have hm' : Bg.matchesSide .source e'.val := by
          dsimp only [CollaredBoundary.matchesSide, e', glueSourceEdgeEquiv, Equiv.coe_fn_mk, Bg]
          rw [hside]; exact e.property
        have htsymm : (Bg.outSideEquiv .source v').symm (Sum.inl ⟨e', hm'⟩) = t := by
          have hs1 : (F₁.boundary.outSideEquiv .source v).symm (Sum.inl e) = s := by
            rw [← hs, Equiv.symm_apply_apply]
          apply Subtype.ext
          change (glueComplex φ).prevSide (Bg.uniqueFaceSide (Sum.inl e.val.val.val) (Or.inl e.val.val.property)) = _
          rw [hside]
          have hprev : F₁.complex.prevSide (F₁.boundary.uniqueFaceSide e.val.val.val (Or.inl e.val.val.property)) = s.val :=
            congrArg Subtype.val hs1
          change (⟨Sum.inl (F₁.complex.prevSide _).fst, (F₁.complex.prevSide _).snd⟩ : (glueComplex φ).FaceSide) = _
          rw [hprev]
        have hli := (Bg.boundaryIndexEquiv (glueFaceDim F₁ F₂) .source v').left_inv (a, b)
        have hae := congrArg Fin.val (congrFun (congrArg Prod.fst hli) e')
        simp only [CollaredBoundary.boundaryIndexEquiv,
          hm', ↓reduceDIte, Fin.val_cast] at hae
        rw [htsymm] at hae
        have hli1 := (F₁.boundary.boundaryIndexEquiv F₁.faceDim .source v).left_inv (a₁, b₁)
        have hae1 := congrArg Fin.val (congrFun (congrArg Prod.fst hli1) e.val)
        simp only [CollaredBoundary.boundaryIndexEquiv,
          e.property, ↓reduceDIte, Fin.val_cast] at hae1
        have hs1 : (F₁.boundary.outSideEquiv .source v).symm (Sum.inl e) = s := by
          rw [← hs, Equiv.symm_apply_apply]
        rw [hs1] at hae1
        exact hae.trans hae1.symm
      | inr e =>
        let e' : {e : Bg.BdryEdge .source // Bg.bdryTgt .source e = v'} :=
          ⟨glueSourceEdgeEquiv φ e.val.val, congrArg (glueSourceVertEquiv φ) e.val.property⟩
        have hside := glue_uniqueFaceSide_source φ e.val.val
        have hm' : ¬Bg.matchesSide .source e'.val := by
          dsimp only [CollaredBoundary.matchesSide, e', glueSourceEdgeEquiv, Equiv.coe_fn_mk, Bg]
          rw [hside]; exact e.property
        have htsymm : (Bg.outSideEquiv .source v').symm (Sum.inr ⟨e', hm'⟩) = t := by
          have hs1 : (F₁.boundary.outSideEquiv .source v).symm (Sum.inr e) = s := by
            rw [← hs, Equiv.symm_apply_apply]
          apply Subtype.ext
          change (glueComplex φ).prevSide (Bg.uniqueFaceSide (Sum.inl e.val.val.val) (Or.inl e.val.val.property)) = _
          rw [hside]
          have hprev : F₁.complex.prevSide (F₁.boundary.uniqueFaceSide e.val.val.val (Or.inl e.val.val.property)) = s.val :=
            congrArg Subtype.val hs1
          change (⟨Sum.inl (F₁.complex.prevSide _).fst, (F₁.complex.prevSide _).snd⟩ : (glueComplex φ).FaceSide) = _
          rw [hprev]
        have hli := (Bg.boundaryIndexEquiv (glueFaceDim F₁ F₂) .source v').left_inv (a, b)
        have hbe := congrArg Fin.val (congrFun (congrArg Prod.snd hli) e')
        simp only [CollaredBoundary.boundaryIndexEquiv,
          hm', ↓reduceDIte, Fin.val_cast] at hbe
        rw [htsymm] at hbe
        have hli1 := (F₁.boundary.boundaryIndexEquiv F₁.faceDim .source v).left_inv (a₁, b₁)
        have hbe1 := congrArg Fin.val (congrFun (congrArg Prod.snd hli1) e.val)
        simp only [CollaredBoundary.boundaryIndexEquiv,
          e.property, ↓reduceDIte, Fin.val_cast] at hbe1
        have hs1 : (F₁.boundary.outSideEquiv .source v).symm (Sum.inr e) = s := by
          rw [← hs, Equiv.symm_apply_apply]
        rw [hs1] at hbe1
        exact hbe.trans hbe1.symm
    · intro s
      let t : (glueComplex φ).InSide (Bg.collarEdge .source v') :=
        ⟨⟨Sum.inl s.val.fst, s.val.snd⟩, by rw [hc]; exact congrArg Sum.inl s.property.1, s.property.2⟩
      cases hs : F₁.boundary.inSideEquiv .source v s with
      | inl e =>
        let e' : {e : Bg.BdryEdge .source // Bg.bdryTgt .source e = v'} :=
          ⟨glueSourceEdgeEquiv φ e.val.val, congrArg (glueSourceVertEquiv φ) e.val.property⟩
        have hside := glue_uniqueFaceSide_source φ e.val.val
        have hm' : Bg.matchesSide .source e'.val := by
          dsimp only [CollaredBoundary.matchesSide, e', glueSourceEdgeEquiv, Equiv.coe_fn_mk, Bg]
          rw [hside]; exact e.property
        have htsymm : (Bg.inSideEquiv .source v').symm (Sum.inl ⟨e', hm'⟩) = t := by
          have hs1 : (F₁.boundary.inSideEquiv .source v).symm (Sum.inl e) = s := by
            rw [← hs, Equiv.symm_apply_apply]
          apply Subtype.ext
          change (glueComplex φ).nextSide (Bg.uniqueFaceSide (Sum.inl e.val.val.val) (Or.inl e.val.val.property)) = _
          rw [hside]
          have hnext : F₁.complex.nextSide (F₁.boundary.uniqueFaceSide e.val.val.val (Or.inl e.val.val.property)) = s.val :=
            congrArg Subtype.val hs1
          change (⟨Sum.inl (F₁.complex.nextSide _).fst, (F₁.complex.nextSide _).snd⟩ : (glueComplex φ).FaceSide) = _
          rw [hnext]
        have hli := (Bg.boundaryIndexEquiv (glueFaceDim F₁ F₂) .source v').left_inv (a, b)
        have hbe := congrArg Fin.val (congrFun (congrArg Prod.snd hli) e')
        simp only [CollaredBoundary.boundaryIndexEquiv,
          hm', ↓reduceDIte, Fin.val_cast] at hbe
        rw [htsymm] at hbe
        have hli1 := (F₁.boundary.boundaryIndexEquiv F₁.faceDim .source v).left_inv (a₁, b₁)
        have hbe1 := congrArg Fin.val (congrFun (congrArg Prod.snd hli1) e.val)
        simp only [CollaredBoundary.boundaryIndexEquiv,
          e.property, ↓reduceDIte, Fin.val_cast] at hbe1
        have hs1 : (F₁.boundary.inSideEquiv .source v).symm (Sum.inl e) = s := by
          rw [← hs, Equiv.symm_apply_apply]
        rw [hs1] at hbe1
        exact hbe.trans hbe1.symm
      | inr e =>
        let e' : {e : Bg.BdryEdge .source // Bg.bdrySrc .source e = v'} :=
          ⟨glueSourceEdgeEquiv φ e.val.val, congrArg (glueSourceVertEquiv φ) e.val.property⟩
        have hside := glue_uniqueFaceSide_source φ e.val.val
        have hm' : ¬Bg.matchesSide .source e'.val := by
          dsimp only [CollaredBoundary.matchesSide, e', glueSourceEdgeEquiv, Equiv.coe_fn_mk, Bg]
          rw [hside]; exact e.property
        have htsymm : (Bg.inSideEquiv .source v').symm (Sum.inr ⟨e', hm'⟩) = t := by
          have hs1 : (F₁.boundary.inSideEquiv .source v).symm (Sum.inr e) = s := by
            rw [← hs, Equiv.symm_apply_apply]
          apply Subtype.ext
          change (glueComplex φ).nextSide (Bg.uniqueFaceSide (Sum.inl e.val.val.val) (Or.inl e.val.val.property)) = _
          rw [hside]
          have hnext : F₁.complex.nextSide (F₁.boundary.uniqueFaceSide e.val.val.val (Or.inl e.val.val.property)) = s.val :=
            congrArg Subtype.val hs1
          change (⟨Sum.inl (F₁.complex.nextSide _).fst, (F₁.complex.nextSide _).snd⟩ : (glueComplex φ).FaceSide) = _
          rw [hnext]
        have hli := (Bg.boundaryIndexEquiv (glueFaceDim F₁ F₂) .source v').left_inv (a, b)
        have hae := congrArg Fin.val (congrFun (congrArg Prod.fst hli) e')
        simp only [CollaredBoundary.boundaryIndexEquiv,
          hm', ↓reduceDIte, Fin.val_cast] at hae
        rw [htsymm] at hae
        have hli1 := (F₁.boundary.boundaryIndexEquiv F₁.faceDim .source v).left_inv (a₁, b₁)
        have hae1 := congrArg Fin.val (congrFun (congrArg Prod.fst hli1) e.val)
        simp only [CollaredBoundary.boundaryIndexEquiv,
          e.property, ↓reduceDIte, Fin.val_cast] at hae1
        have hs1 : (F₁.boundary.inSideEquiv .source v).symm (Sum.inr e) = s := by
          rw [← hs, Equiv.symm_apply_apply]
        rw [hs1] at hae1
        exact hae.trans hae1.symm

noncomputable def glue_target_iso :
    SpinNetworkIso F₂.targetBoundary (glueSpinFoam φ).targetBoundary where
  eV := glueTargetVertEquiv φ
  eE := glueTargetEdgeEquiv φ
  map_src e := by
    apply Subtype.ext
    have htv := (F₂.boundary.target_edges_in_verts e.val e.property).1
    have hns : ¬F₂.boundary.isSourceVert (F₂.complex.edgeSrc e.val) :=
      fun h => F₂.boundary.verts_disjoint _ ⟨h, htv⟩
    change inrV φ (F₂.complex.edgeSrc e.val) = _
    rw [inrV_nonSource φ hns]
    rfl
  map_tgt e := by
    apply Subtype.ext
    have htv := (F₂.boundary.target_edges_in_verts e.val e.property).2
    have hns : ¬F₂.boundary.isSourceVert (F₂.complex.edgeTgt e.val) :=
      fun h => F₂.boundary.verts_disjoint _ ⟨h, htv⟩
    change inrV φ (F₂.complex.edgeTgt e.val) = _
    rw [inrV_nonSource φ hns]
    rfl
  map_dim e := congrArg (glueFaceDim F₁ F₂) (congrArg Sigma.fst (glue_uniqueFaceSide_target φ e))
  map_rep e g i j := by
    have hside := glue_uniqueFaceSide_target φ e
    have hf : (glueBoundary φ).uniqueFace (glueTargetEdgeEquiv φ e).val (Or.inr e.property) =
        Sum.inr (F₂.boundary.uniqueFace e.val (Or.inr e.property)) := congrArg Sigma.fst hside
    have hmatch_iff :
        (glueBoundary φ).matchesSide .target (glueTargetEdgeEquiv φ e) ↔
          F₂.boundary.matchesSide .target e := by
      dsimp only [CollaredBoundary.matchesSide, glueTargetEdgeEquiv, Equiv.coe_fn_mk]
      rw [hside]
      rfl
    change (glueBoundary φ).bdryRep (glueFaceDim F₁ F₂) (glueFaceRep F₁ F₂) .target
        (glueTargetEdgeEquiv φ e) g _ _ =
      F₂.boundary.bdryRep F₂.faceDim F₂.faceRep .target e g i j
    unfold CollaredBoundary.bdryRep
    by_cases hm : F₂.boundary.matchesSide .target e
    · rw [ite_eq_left (hmatch_iff.mpr hm), ite_eq_left hm]
      exact rep_eq_cast (glueFaceDim F₁ F₂) (glueFaceRep F₁ F₂) hf g i j
    · rw [ite_eq_right (mt hmatch_iff.mp hm), ite_eq_right hm]
      exact rep_eq_cast (glueFaceDim F₁ F₂) (fun f => dualRep (glueFaceRep F₁ F₂ f)) hf g i j
  map_intertwiner v a b := by
    let Bg := glueBoundary φ
    let v' := glueTargetVertEquiv φ v
    have hc : Bg.collarEdge .target v' =
        Sum.inr ⟨F₂.boundary.collarEdge .target v,
          fun h => F₂.boundary.collarEdge_nonfree .target v (Or.inl h)⟩ :=
      glue_collarEdge_target φ v
    have hmsrc : ∀ e : F₂.boundary.BdryEdge .target,
        Bg.bdrySrc .target (glueTargetEdgeEquiv φ e) = glueTargetVertEquiv φ (F₂.boundary.bdrySrc .target e) := by
      intro e
      apply Subtype.ext
      have htv := (F₂.boundary.target_edges_in_verts e.val e.property).1
      have hns : ¬F₂.boundary.isSourceVert (F₂.complex.edgeSrc e.val) :=
        fun h => F₂.boundary.verts_disjoint _ ⟨h, htv⟩
      change inrV φ (F₂.complex.edgeSrc e.val) = _
      rw [inrV_nonSource φ hns]
      rfl
    have hmtgt : ∀ e : F₂.boundary.BdryEdge .target,
        Bg.bdryTgt .target (glueTargetEdgeEquiv φ e) = glueTargetVertEquiv φ (F₂.boundary.bdryTgt .target e) := by
      intro e
      apply Subtype.ext
      have htv := (F₂.boundary.target_edges_in_verts e.val e.property).2
      have hns : ¬F₂.boundary.isSourceVert (F₂.complex.edgeTgt e.val) :=
        fun h => F₂.boundary.verts_disjoint _ ⟨h, htv⟩
      change inrV φ (F₂.complex.edgeTgt e.val) = _
      rw [inrV_nonSource φ hns]
      rfl
    let a₂ : OutIndex (F₂.boundary.bdrySrc .target) (F₂.boundary.bdryDim F₂.faceDim .target) v :=
      fun e => Fin.cast (congrArg (glueFaceDim F₁ F₂) (congrArg Sigma.fst (glue_uniqueFaceSide_target φ e.val)))
        (a ⟨glueTargetEdgeEquiv φ e.val, (hmsrc e.val).trans (congrArg (glueTargetVertEquiv φ) e.property)⟩)
    let b₂ : InIndex (F₂.boundary.bdryTgt .target) (F₂.boundary.bdryDim F₂.faceDim .target) v :=
      fun e => Fin.cast (congrArg (glueFaceDim F₁ F₂) (congrArg Sigma.fst (glue_uniqueFaceSide_target φ e.val)))
        (b ⟨glueTargetEdgeEquiv φ e.val, (hmtgt e.val).trans (congrArg (glueTargetVertEquiv φ) e.property)⟩)
    refine glue_target_edgeTensor_cast φ v (Bg.collarEdge .target v') hc
      (Bg.collarEdge_nonfree .target v') _ _
      (F₂.boundary.boundaryIndexEquiv F₂.faceDim .target v (a₂, b₂)).1
      (F₂.boundary.boundaryIndexEquiv F₂.faceDim .target v (a₂, b₂)).2 ?_ ?_
    · intro s
      let t : (glueComplex φ).OutSide (Bg.collarEdge .target v') :=
        ⟨⟨Sum.inr s.val.fst, s.val.snd⟩,
          by rw [hc]; change inrE φ (F₂.complex.sideEdge s.val) = _
             rw [s.property.1, inrE_nonSource φ], s.property.2⟩
      cases hs : F₂.boundary.outSideEquiv .target v s with
      | inl e =>
        let e' : {e : Bg.BdryEdge .target // Bg.bdrySrc .target e = v'} :=
          ⟨glueTargetEdgeEquiv φ e.val.val,
            (hmsrc e.val.val).trans (congrArg (glueTargetVertEquiv φ) e.val.property)⟩
        have hside := glue_uniqueFaceSide_target φ e.val.val
        have hm' : Bg.matchesSide .target e'.val := by
          dsimp only [CollaredBoundary.matchesSide, e', glueTargetEdgeEquiv, Equiv.coe_fn_mk, Bg]
          rw [hside]; exact e.property
        have htsymm : (Bg.outSideEquiv .target v').symm (Sum.inl ⟨e', hm'⟩) = t := by
          have hs2 : (F₂.boundary.outSideEquiv .target v).symm (Sum.inl e) = s := by
            rw [← hs, Equiv.symm_apply_apply]
          apply Subtype.ext
          change (glueComplex φ).nextSide
            ((glueBoundary φ).uniqueFaceSide
              (Sum.inr ⟨e.val.val.val, fun h => F₂.boundary.edges_disjoint e.val.val.val ⟨h, e.val.val.property⟩⟩)
              (Or.inr e.val.val.property)) = _
          rw [hside]
          have hnext : F₂.complex.nextSide (F₂.boundary.uniqueFaceSide e.val.val.val (Or.inr e.val.val.property)) = s.val :=
            congrArg Subtype.val hs2
          change (⟨Sum.inr (F₂.complex.nextSide _).fst, (F₂.complex.nextSide _).snd⟩ : (glueComplex φ).FaceSide) = _
          rw [hnext]
        have hli := (Bg.boundaryIndexEquiv (glueFaceDim F₁ F₂) .target v').left_inv (a, b)
        have hae := congrArg Fin.val (congrFun (congrArg Prod.fst hli) e')
        simp only [CollaredBoundary.boundaryIndexEquiv,
          hm', ↓reduceDIte, Fin.val_cast] at hae
        rw [htsymm] at hae
        have hli2 := (F₂.boundary.boundaryIndexEquiv F₂.faceDim .target v).left_inv (a₂, b₂)
        have hae2 := congrArg Fin.val (congrFun (congrArg Prod.fst hli2) e.val)
        simp only [CollaredBoundary.boundaryIndexEquiv,
          e.property, ↓reduceDIte, Fin.val_cast] at hae2
        have hs2 : (F₂.boundary.outSideEquiv .target v).symm (Sum.inl e) = s := by
          rw [← hs, Equiv.symm_apply_apply]
        rw [hs2] at hae2
        exact hae.trans hae2.symm
      | inr e =>
        let e' : {e : Bg.BdryEdge .target // Bg.bdryTgt .target e = v'} :=
          ⟨glueTargetEdgeEquiv φ e.val.val,
            (hmtgt e.val.val).trans (congrArg (glueTargetVertEquiv φ) e.val.property)⟩
        have hside := glue_uniqueFaceSide_target φ e.val.val
        have hm' : ¬Bg.matchesSide .target e'.val := by
          dsimp only [CollaredBoundary.matchesSide, e', glueTargetEdgeEquiv, Equiv.coe_fn_mk, Bg]
          rw [hside]; exact e.property
        have htsymm : (Bg.outSideEquiv .target v').symm (Sum.inr ⟨e', hm'⟩) = t := by
          have hs2 : (F₂.boundary.outSideEquiv .target v).symm (Sum.inr e) = s := by
            rw [← hs, Equiv.symm_apply_apply]
          apply Subtype.ext
          change (glueComplex φ).nextSide
            ((glueBoundary φ).uniqueFaceSide
              (Sum.inr ⟨e.val.val.val, fun h => F₂.boundary.edges_disjoint e.val.val.val ⟨h, e.val.val.property⟩⟩)
              (Or.inr e.val.val.property)) = _
          rw [hside]
          have hnext : F₂.complex.nextSide (F₂.boundary.uniqueFaceSide e.val.val.val (Or.inr e.val.val.property)) = s.val :=
            congrArg Subtype.val hs2
          change (⟨Sum.inr (F₂.complex.nextSide _).fst, (F₂.complex.nextSide _).snd⟩ : (glueComplex φ).FaceSide) = _
          rw [hnext]
        have hli := (Bg.boundaryIndexEquiv (glueFaceDim F₁ F₂) .target v').left_inv (a, b)
        have hbe := congrArg Fin.val (congrFun (congrArg Prod.snd hli) e')
        simp only [CollaredBoundary.boundaryIndexEquiv,
          hm', ↓reduceDIte, Fin.val_cast] at hbe
        rw [htsymm] at hbe
        have hli2 := (F₂.boundary.boundaryIndexEquiv F₂.faceDim .target v).left_inv (a₂, b₂)
        have hbe2 := congrArg Fin.val (congrFun (congrArg Prod.snd hli2) e.val)
        simp only [CollaredBoundary.boundaryIndexEquiv,
          e.property, ↓reduceDIte, Fin.val_cast] at hbe2
        have hs2 : (F₂.boundary.outSideEquiv .target v).symm (Sum.inr e) = s := by
          rw [← hs, Equiv.symm_apply_apply]
        rw [hs2] at hbe2
        exact hbe.trans hbe2.symm
    · intro s
      let t : (glueComplex φ).InSide (Bg.collarEdge .target v') :=
        ⟨⟨Sum.inr s.val.fst, s.val.snd⟩,
          by rw [hc]; change inrE φ (F₂.complex.sideEdge s.val) = _
             rw [s.property.1, inrE_nonSource φ], s.property.2⟩
      cases hs : F₂.boundary.inSideEquiv .target v s with
      | inl e =>
        let e' : {e : Bg.BdryEdge .target // Bg.bdryTgt .target e = v'} :=
          ⟨glueTargetEdgeEquiv φ e.val.val,
            (hmtgt e.val.val).trans (congrArg (glueTargetVertEquiv φ) e.val.property)⟩
        have hside := glue_uniqueFaceSide_target φ e.val.val
        have hm' : Bg.matchesSide .target e'.val := by
          dsimp only [CollaredBoundary.matchesSide, e', glueTargetEdgeEquiv, Equiv.coe_fn_mk, Bg]
          rw [hside]; exact e.property
        have htsymm : (Bg.inSideEquiv .target v').symm (Sum.inl ⟨e', hm'⟩) = t := by
          have hs2 : (F₂.boundary.inSideEquiv .target v).symm (Sum.inl e) = s := by
            rw [← hs, Equiv.symm_apply_apply]
          apply Subtype.ext
          change (glueComplex φ).prevSide
            ((glueBoundary φ).uniqueFaceSide
              (Sum.inr ⟨e.val.val.val, fun h => F₂.boundary.edges_disjoint e.val.val.val ⟨h, e.val.val.property⟩⟩)
              (Or.inr e.val.val.property)) = _
          rw [hside]
          have hprev : F₂.complex.prevSide (F₂.boundary.uniqueFaceSide e.val.val.val (Or.inr e.val.val.property)) = s.val :=
            congrArg Subtype.val hs2
          change (⟨Sum.inr (F₂.complex.prevSide _).fst, (F₂.complex.prevSide _).snd⟩ : (glueComplex φ).FaceSide) = _
          rw [hprev]
        have hli := (Bg.boundaryIndexEquiv (glueFaceDim F₁ F₂) .target v').left_inv (a, b)
        have hbe := congrArg Fin.val (congrFun (congrArg Prod.snd hli) e')
        simp only [CollaredBoundary.boundaryIndexEquiv,
          hm', ↓reduceDIte, Fin.val_cast] at hbe
        rw [htsymm] at hbe
        have hli2 := (F₂.boundary.boundaryIndexEquiv F₂.faceDim .target v).left_inv (a₂, b₂)
        have hbe2 := congrArg Fin.val (congrFun (congrArg Prod.snd hli2) e.val)
        simp only [CollaredBoundary.boundaryIndexEquiv,
          e.property, ↓reduceDIte, Fin.val_cast] at hbe2
        have hs2 : (F₂.boundary.inSideEquiv .target v).symm (Sum.inl e) = s := by
          rw [← hs, Equiv.symm_apply_apply]
        rw [hs2] at hbe2
        exact hbe.trans hbe2.symm
      | inr e =>
        let e' : {e : Bg.BdryEdge .target // Bg.bdrySrc .target e = v'} :=
          ⟨glueTargetEdgeEquiv φ e.val.val,
            (hmsrc e.val.val).trans (congrArg (glueTargetVertEquiv φ) e.val.property)⟩
        have hside := glue_uniqueFaceSide_target φ e.val.val
        have hm' : ¬Bg.matchesSide .target e'.val := by
          dsimp only [CollaredBoundary.matchesSide, e', glueTargetEdgeEquiv, Equiv.coe_fn_mk, Bg]
          rw [hside]; exact e.property
        have htsymm : (Bg.inSideEquiv .target v').symm (Sum.inr ⟨e', hm'⟩) = t := by
          have hs2 : (F₂.boundary.inSideEquiv .target v).symm (Sum.inr e) = s := by
            rw [← hs, Equiv.symm_apply_apply]
          apply Subtype.ext
          change (glueComplex φ).prevSide
            ((glueBoundary φ).uniqueFaceSide
              (Sum.inr ⟨e.val.val.val, fun h => F₂.boundary.edges_disjoint e.val.val.val ⟨h, e.val.val.property⟩⟩)
              (Or.inr e.val.val.property)) = _
          rw [hside]
          have hprev : F₂.complex.prevSide (F₂.boundary.uniqueFaceSide e.val.val.val (Or.inr e.val.val.property)) = s.val :=
            congrArg Subtype.val hs2
          change (⟨Sum.inr (F₂.complex.prevSide _).fst, (F₂.complex.prevSide _).snd⟩ : (glueComplex φ).FaceSide) = _
          rw [hprev]
        have hli := (Bg.boundaryIndexEquiv (glueFaceDim F₁ F₂) .target v').left_inv (a, b)
        have hae := congrArg Fin.val (congrFun (congrArg Prod.fst hli) e')
        simp only [CollaredBoundary.boundaryIndexEquiv,
          hm', ↓reduceDIte, Fin.val_cast] at hae
        rw [htsymm] at hae
        have hli2 := (F₂.boundary.boundaryIndexEquiv F₂.faceDim .target v).left_inv (a₂, b₂)
        have hae2 := congrArg Fin.val (congrFun (congrArg Prod.fst hli2) e.val)
        simp only [CollaredBoundary.boundaryIndexEquiv,
          e.property, ↓reduceDIte, Fin.val_cast] at hae2
        have hs2 : (F₂.boundary.inSideEquiv .target v).symm (Sum.inr e) = s := by
          rw [← hs, Equiv.symm_apply_apply]
        rw [hs2] at hae2
        exact hae.trans hae2.symm

end Gluing

noncomputable def LabelledSpinFoam.glue {G : Type*} [Group G] (F₁ : LabelledSpinFoam G)
    {F₂ : LabelledSpinFoam G} (φ : BoundaryMatch F₁ F₂) : LabelledSpinFoam G :=
  Gluing.glueSpinFoam φ

theorem LabelledSpinFoam.glue_source_eval {G : Type*} [Group G] (F₁ : LabelledSpinFoam G)
    {F₂ : LabelledSpinFoam G} (φ : BoundaryMatch F₁ F₂)
    (h : (F₁.glue φ).sourceBoundary.Edge → G) :
    (F₁.glue φ).sourceBoundary.eval h =
      F₁.sourceBoundary.eval (fun e => h ⟨Sum.inl e.val, e.property⟩) :=
  (Gluing.glue_source_iso φ).eval_eq h

theorem LabelledSpinFoam.glue_target_eval {G : Type*} [Group G] (F₁ : LabelledSpinFoam G)
    {F₂ : LabelledSpinFoam G} (φ : BoundaryMatch F₁ F₂)
    (h : (F₁.glue φ).targetBoundary.Edge → G) :
    (F₁.glue φ).targetBoundary.eval h =
      F₂.targetBoundary.eval
        (fun e => h ⟨Sum.inr ⟨e.val, fun hs => F₂.boundary.edges_disjoint e.val ⟨hs, e.property⟩⟩,
          e.property⟩) :=
  (Gluing.glue_target_iso φ).eval_eq h

namespace StateSumBridge

abbrev InteriorVert {K : OrientedTwoComplex} (B : CollaredBoundary K) : Type :=
  {v : K.Vertex // ¬B.isSourceVert v ∧ ¬B.isTargetVert v}

abbrev InteriorCorner {K : OrientedTwoComplex} (B : CollaredBoundary K)
    (v : InteriorVert B) : Type :=
  {s : K.FaceSide // K.sideStartVert s = v.val}

noncomputable def toFoam {K : OrientedTwoComplex} (B : CollaredBoundary K) (L : Type)
    (faceAmp : K.Face → L → ℂ)
    (vertexAmp : ∀ v : InteriorVert B, (Fin (Fintype.card (InteriorCorner B v)) → L) → ℂ) :
    Foam L (B.BdryEdge .source) (B.BdryEdge .target) where
  Face := K.Face
  Vertex := InteriorVert B
  source e := B.uniqueFace e.val (Or.inl e.property)
  target e := B.uniqueFace e.val (Or.inr e.property)
  degree v := Fintype.card (InteriorCorner B v)
  corner v i := ((Fintype.equivFin (InteriorCorner B v)).symm i).val.fst
  faceAmp := faceAmp
  vertexAmp := vertexAmp

noncomputable def toUnitFoam {K : OrientedTwoComplex} (B : CollaredBoundary K) (L : Type) :
    Foam L (B.BdryEdge .source) (B.BdryEdge .target) :=
  toFoam B L (fun _ _ => 1) (fun _ _ => 1)

theorem cylinder_toUnitFoam_amplitude {G : Type*} [Group G] (Ψ : SpinNetworkData G)
    (L : Type) [Fintype L]
    (a : (cylinderSpinFoam Ψ).boundary.BdryEdge .source → L)
    (b : (cylinderSpinFoam Ψ).boundary.BdryEdge .target → L) :
    (toUnitFoam (cylinderSpinFoam Ψ).boundary L).amplitude a b =
      (Foam.cylinder L Ψ.Edge).amplitude
        (fun e => a ⟨Sum.inl (Sum.inl e), trivial⟩)
        (fun e => b ⟨Sum.inl (Sum.inr e), trivial⟩) := by
  have hint_empty : IsEmpty (InteriorVert (cylinderSpinFoam Ψ).boundary) :=
    ⟨fun ⟨v, h1, h2⟩ => by cases v with | inl _ => exact h1 trivial | inr _ => exact h2 trivial⟩
  have hweight : ∀ l : Ψ.Edge → L,
      (toUnitFoam (cylinderSpinFoam Ψ).boundary L).weight l = (Foam.cylinder L Ψ.Edge).weight l := by
    intro l
    unfold Foam.weight
    have h1 : (∏ v : InteriorVert (cylinderSpinFoam Ψ).boundary,
        (toUnitFoam (cylinderSpinFoam Ψ).boundary L).vertexAmp v
          (fun i => l ((toUnitFoam (cylinderSpinFoam Ψ).boundary L).corner v i))) = 1 :=
      Finset.prod_eq_one fun v _ => isEmptyElim v
    have h2 : (∏ v : Empty,
        (Foam.cylinder L Ψ.Edge).vertexAmp v
          (fun i => l ((Foam.cylinder L Ψ.Edge).corner v i))) = 1 :=
      Finset.prod_eq_one fun v _ => Empty.elim v
    change (∏ f : Ψ.Edge, (1 : ℂ)) * _ = (∏ f : Ψ.Edge, (1 : ℂ)) * _
    exact congrArg ((∏ f : Ψ.Edge, (1 : ℂ)) * ·) (h1.trans h2.symm)
  have hsrc : ∀ (l : Ψ.Edge → L),
      (fun x => l ((toUnitFoam (cylinderSpinFoam Ψ).boundary L).source x)) = a ↔
        l = fun e => a ⟨Sum.inl (Sum.inl e), trivial⟩ := by
    intro l
    constructor
    · intro h
      funext e
      have h1 := congrFun h ⟨Sum.inl (Sum.inl e), trivial⟩
      have hs := congrArg Sigma.fst (cyl_uniqueFaceSide_source Ψ.src Ψ.tgt e)
      change l ((cylinderBoundary Ψ.Vertex Ψ.Edge Ψ.src Ψ.tgt).uniqueFace
        (Sum.inl (Sum.inl e)) (Or.inl trivial)) = _ at h1
      rw [← h1]
      exact congrArg l hs.symm
    · intro h
      funext x
      rcases x with ⟨(e | e) | v, hx⟩
      · have hs := congrArg Sigma.fst (cyl_uniqueFaceSide_source Ψ.src Ψ.tgt e)
        rw [h]
        change a ⟨Sum.inl (Sum.inl ((cylinderBoundary Ψ.Vertex Ψ.Edge Ψ.src Ψ.tgt).uniqueFace
          (Sum.inl (Sum.inl e)) (Or.inl trivial))), trivial⟩ = a ⟨Sum.inl (Sum.inl e), trivial⟩
        have huf : (cylinderBoundary Ψ.Vertex Ψ.Edge Ψ.src Ψ.tgt).uniqueFace
            (Sum.inl (Sum.inl e)) (Or.inl trivial) = e := hs
        rw [huf]
      · exact False.elim hx
      · exact False.elim hx
  have htgt : ∀ (l : Ψ.Edge → L),
      (fun x => l ((toUnitFoam (cylinderSpinFoam Ψ).boundary L).target x)) = b ↔
        l = fun e => b ⟨Sum.inl (Sum.inr e), trivial⟩ := by
    intro l
    constructor
    · intro h
      funext e
      have h1 := congrFun h ⟨Sum.inl (Sum.inr e), trivial⟩
      have hs := congrArg Sigma.fst (cyl_uniqueFaceSide_target Ψ.src Ψ.tgt e)
      rw [← h1]
      exact congrArg l hs.symm
    · intro h
      funext x
      rcases x with ⟨(e | e) | v, hx⟩
      · exact False.elim hx
      · have hs := congrArg Sigma.fst (cyl_uniqueFaceSide_target Ψ.src Ψ.tgt e)
        rw [h]
        have huf : (cylinderBoundary Ψ.Vertex Ψ.Edge Ψ.src Ψ.tgt).uniqueFace
            (Sum.inl (Sum.inr e)) (Or.inr trivial) = e := hs
        change b ⟨Sum.inl (Sum.inr ((cylinderBoundary Ψ.Vertex Ψ.Edge Ψ.src Ψ.tgt).uniqueFace
          (Sum.inl (Sum.inr e)) (Or.inr trivial))), trivial⟩ = b ⟨Sum.inl (Sum.inr e), trivial⟩
        rw [huf]
      · exact False.elim hx
  unfold Foam.amplitude
  refine Finset.sum_congr rfl fun l _ => ?_
  have hiff :
      ((fun x => l ((toUnitFoam (cylinderSpinFoam Ψ).boundary L).source x)) = a ∧
        (fun x => l ((toUnitFoam (cylinderSpinFoam Ψ).boundary L).target x)) = b) ↔
      ((fun x => l ((Foam.cylinder L Ψ.Edge).source x)) =
          (fun e => a ⟨Sum.inl (Sum.inl e), trivial⟩) ∧
        (fun x => l ((Foam.cylinder L Ψ.Edge).target x)) =
          (fun e => b ⟨Sum.inl (Sum.inr e), trivial⟩)) :=
    and_congr (hsrc l) (htgt l)
  by_cases hp :
      (fun x => l ((toUnitFoam (cylinderSpinFoam Ψ).boundary L).source x)) = a ∧
        (fun x => l ((toUnitFoam (cylinderSpinFoam Ψ).boundary L).target x)) = b
  · rw [ite_eq_left hp, ite_eq_left (hiff.mp hp), hweight l]
  · rw [ite_eq_right hp, ite_eq_right (fun h => hp (hiff.mpr h))]

theorem cylinder_toUnitFoam_amplitude_eq_ite {G : Type*} [Group G] (Ψ : SpinNetworkData G)
    (L : Type) [Fintype L] [DecidableEq L]
    (a : (cylinderSpinFoam Ψ).boundary.BdryEdge .source → L)
    (b : (cylinderSpinFoam Ψ).boundary.BdryEdge .target → L) :
    (toUnitFoam (cylinderSpinFoam Ψ).boundary L).amplitude a b =
      if (fun e => a ⟨Sum.inl (Sum.inl e), trivial⟩) =
          (fun e => b ⟨Sum.inl (Sum.inr e), trivial⟩) then 1 else 0 := by
  refine (cylinder_toUnitFoam_amplitude Ψ L a b).trans ?_
  rw [Foam.amplitude_cylinder]
  by_cases h : (fun e => a ⟨Sum.inl (Sum.inl e), trivial⟩) =
      (fun e => b ⟨Sum.inl (Sum.inr e), trivial⟩)
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

noncomputable def toFoamReindexed {G : Type*} [Group G] {F₁ F₂ : LabelledSpinFoam G}
    (φ : BoundaryMatch F₁ F₂) (L : Type)
    (faceAmp₂ : F₂.complex.Face → L → ℂ)
    (vertexAmp₂ : ∀ v : InteriorVert F₂.boundary,
      (Fin (Fintype.card (InteriorCorner F₂.boundary v)) → L) → ℂ) :
    Foam L (F₁.boundary.BdryEdge .target) (F₂.boundary.BdryEdge .target) where
  Face := F₂.complex.Face
  Vertex := InteriorVert F₂.boundary
  source d := F₂.boundary.uniqueFace (φ.eE d).val (Or.inl (φ.eE d).property)
  target e := F₂.boundary.uniqueFace e.val (Or.inr e.property)
  degree v := Fintype.card (InteriorCorner F₂.boundary v)
  corner v i := ((Fintype.equivFin (InteriorCorner F₂.boundary v)).symm i).val.fst
  faceAmp := faceAmp₂
  vertexAmp := vertexAmp₂

noncomputable def seamContinuousAmplitude {G : Type*} [Group G] {F₁ F₂ : LabelledSpinFoam G}
    (φ : BoundaryMatch F₁ F₂) (L : Type) [Fintype L]
    (faceAmp₁ : F₁.complex.Face → L → ℂ)
    (vertexAmp₁ : ∀ v : InteriorVert F₁.boundary,
      (Fin (Fintype.card (InteriorCorner F₁.boundary v)) → L) → ℂ)
    (faceAmp₂ : F₂.complex.Face → L → ℂ)
    (vertexAmp₂ : ∀ v : InteriorVert F₂.boundary,
      (Fin (Fintype.card (InteriorCorner F₂.boundary v)) → L) → ℂ)
    (a : F₁.boundary.BdryEdge .source → L)
    (c : F₂.boundary.BdryEdge .target → L) : ℂ :=
  open Classical in
  ∑ l : (F₁.glue φ).complex.Face → L,
    if ((fun x : F₁.boundary.BdryEdge .source =>
            l (Sum.inl (F₁.boundary.uniqueFace x.val (Or.inl x.property)))) = a ∧
        (fun x : F₂.boundary.BdryEdge .target =>
            l (Sum.inr (F₂.boundary.uniqueFace x.val (Or.inr x.property)))) = c) ∧
        (∀ d : F₁.boundary.BdryEdge .target,
            l (Sum.inl (F₁.boundary.uniqueFace d.val (Or.inr d.property))) =
              l (Sum.inr (F₂.boundary.uniqueFace (φ.eE d).val (Or.inl (φ.eE d).property))))
    then
      (toFoam F₁.boundary L faceAmp₁ vertexAmp₁).weight (fun f => l (Sum.inl f)) *
        (toFoamReindexed φ L faceAmp₂ vertexAmp₂).weight (fun f => l (Sum.inr f))
    else 0

theorem seamContinuousAmplitude_eq_foam_glue {G : Type*} [Group G] {F₁ F₂ : LabelledSpinFoam G}
    (φ : BoundaryMatch F₁ F₂) (L : Type) [Fintype L]
    (faceAmp₁ : F₁.complex.Face → L → ℂ)
    (vertexAmp₁ : ∀ v : InteriorVert F₁.boundary,
      (Fin (Fintype.card (InteriorCorner F₁.boundary v)) → L) → ℂ)
    (faceAmp₂ : F₂.complex.Face → L → ℂ)
    (vertexAmp₂ : ∀ v : InteriorVert F₂.boundary,
      (Fin (Fintype.card (InteriorCorner F₂.boundary v)) → L) → ℂ)
    (a : F₁.boundary.BdryEdge .source → L)
    (c : F₂.boundary.BdryEdge .target → L) :
    seamContinuousAmplitude φ L faceAmp₁ vertexAmp₁ faceAmp₂ vertexAmp₂ a c =
      ((toFoam F₁.boundary L faceAmp₁ vertexAmp₁).glue
        (toFoamReindexed φ L faceAmp₂ vertexAmp₂)).amplitude a c := by
  classical
  let K₁ := toFoam F₁.boundary L faceAmp₁ vertexAmp₁
  let K₂ := toFoamReindexed φ L faceAmp₂ vertexAmp₂
  let splitL : ((F₁.glue φ).complex.Face → L) ≃ (F₁.complex.Face → L) × (F₂.complex.Face → L) :=
    { toFun := fun l => (fun f => l (Sum.inl f), fun f => l (Sum.inr f))
      invFun := fun p => Sum.elim p.1 p.2
      left_inv := fun l => by funext f; cases f <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have h1 :
      seamContinuousAmplitude φ L faceAmp₁ vertexAmp₁ faceAmp₂ vertexAmp₂ a c =
        ∑ b : F₁.boundary.BdryEdge .target → L, K₁.amplitude a b * K₂.amplitude b c := by
    calc
      seamContinuousAmplitude φ L faceAmp₁ vertexAmp₁ faceAmp₂ vertexAmp₂ a c
        = ∑ p : (F₁.complex.Face → L) × (F₂.complex.Face → L),
            if ((fun x => p.1 (K₁.source x)) = a ∧ (fun x => p.2 (K₂.target x)) = c) ∧
                (fun d => p.1 (K₁.target d)) = (fun d => p.2 (K₂.source d))
            then K₁.weight p.1 * K₂.weight p.2
            else 0 := by
          unfold seamContinuousAmplitude
          refine Fintype.sum_equiv splitL _ _ fun l => ?_
          have hiff :
              (((fun x : F₁.boundary.BdryEdge .source =>
                    l (Sum.inl (F₁.boundary.uniqueFace x.val (Or.inl x.property)))) = a ∧
                (fun x : F₂.boundary.BdryEdge .target =>
                    l (Sum.inr (F₂.boundary.uniqueFace x.val (Or.inr x.property)))) = c) ∧
                ∀ d : F₁.boundary.BdryEdge .target,
                    l (Sum.inl (F₁.boundary.uniqueFace d.val (Or.inr d.property))) =
                      l (Sum.inr (F₂.boundary.uniqueFace (φ.eE d).val (Or.inl (φ.eE d).property)))) ↔
              (((fun x => (splitL l).1 (K₁.source x)) = a ∧
                (fun x => (splitL l).2 (K₂.target x)) = c) ∧
                (fun d => (splitL l).1 (K₁.target d)) = (fun d => (splitL l).2 (K₂.source d))) := by
            constructor
            · rintro ⟨h1, h2⟩
              exact ⟨h1, funext h2⟩
            · rintro ⟨h1, h2⟩
              exact ⟨h1, fun d => congrFun h2 d⟩
          by_cases h :
              ((fun x : F₁.boundary.BdryEdge .source =>
                  l (Sum.inl (F₁.boundary.uniqueFace x.val (Or.inl x.property)))) = a ∧
                (fun x : F₂.boundary.BdryEdge .target =>
                  l (Sum.inr (F₂.boundary.uniqueFace x.val (Or.inr x.property)))) = c) ∧
              ∀ d : F₁.boundary.BdryEdge .target,
                l (Sum.inl (F₁.boundary.uniqueFace d.val (Or.inr d.property))) =
                  l (Sum.inr (F₂.boundary.uniqueFace (φ.eE d).val (Or.inl (φ.eE d).property)))
          · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
            rfl
          · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
      _ = ∑ p : (F₁.complex.Face → L) × (F₂.complex.Face → L),
            ∑ b : F₁.boundary.BdryEdge .target → L,
              (if (fun x => p.1 (K₁.source x)) = a ∧ (fun x => p.1 (K₁.target x)) = b
                then K₁.weight p.1 else 0) *
              (if (fun x => p.2 (K₂.source x)) = b ∧ (fun x => p.2 (K₂.target x)) = c
                then K₂.weight p.2 else 0) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single (fun d => p.1 (K₁.target d))]
          · by_cases h1 : (fun x => p.1 (K₁.source x)) = a
            · by_cases h2 : (fun x => p.2 (K₂.target x)) = c
              · by_cases h3 : (fun d => p.1 (K₁.target d)) = (fun d => p.2 (K₂.source d))
                · rw [ite_eq_left ⟨⟨h1, h2⟩, h3⟩, ite_eq_left ⟨h1, rfl⟩, ite_eq_left ⟨h3.symm, h2⟩]
                · rw [ite_eq_right (fun h => h3 h.2), ite_eq_left ⟨h1, rfl⟩,
                    ite_eq_right (fun h => h3 h.1.symm), mul_zero]
              · rw [ite_eq_right (fun h => h2 h.1.2), ite_eq_left ⟨h1, rfl⟩,
                  ite_eq_right (fun h => h2 h.2), mul_zero]
            · rw [ite_eq_right (fun h => h1 h.1.1), ite_eq_right (fun h => h1 h.1), zero_mul]
          · intro b _ hb
            rw [ite_eq_right (fun h => hb h.2.symm), zero_mul]
          · intro h
            exact absurd (Finset.mem_univ _) h
      _ = ∑ b : F₁.boundary.BdryEdge .target → L,
            ∑ p : (F₁.complex.Face → L) × (F₂.complex.Face → L),
              (if (fun x => p.1 (K₁.source x)) = a ∧ (fun x => p.1 (K₁.target x)) = b
                then K₁.weight p.1 else 0) *
              (if (fun x => p.2 (K₂.source x)) = b ∧ (fun x => p.2 (K₂.target x)) = c
                then K₂.weight p.2 else 0) := Finset.sum_comm
      _ = ∑ b : F₁.boundary.BdryEdge .target → L, K₁.amplitude a b * K₂.amplitude b c := by
          refine Finset.sum_congr rfl fun b _ => ?_
          unfold Foam.amplitude
          rw [Fintype.sum_prod_type]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine fintype_sum_eq _ _ _ |> Eq.trans (Finset.sum_congr rfl fun x _ => ?_)
          exact fintype_sum_eq _ _ _
  have h2 := (Foam.amplitude_glue K₁ K₂ a c).symm
  exact h1.trans ((fintype_sum_eq _ _ _).trans h2)

theorem seamContinuousAmplitude_comp {G : Type*} [Group G] {F₁ F₂ : LabelledSpinFoam G}
    (φ : BoundaryMatch F₁ F₂) (L : Type) [Fintype L]
    (faceAmp₁ : F₁.complex.Face → L → ℂ)
    (vertexAmp₁ : ∀ v : InteriorVert F₁.boundary,
      (Fin (Fintype.card (InteriorCorner F₁.boundary v)) → L) → ℂ)
    (faceAmp₂ : F₂.complex.Face → L → ℂ)
    (vertexAmp₂ : ∀ v : InteriorVert F₂.boundary,
      (Fin (Fintype.card (InteriorCorner F₂.boundary v)) → L) → ℂ)
    (a : F₁.boundary.BdryEdge .source → L)
    (c : F₂.boundary.BdryEdge .target → L) :
    seamContinuousAmplitude φ L faceAmp₁ vertexAmp₁ faceAmp₂ vertexAmp₂ a c =
      ∑ b : F₁.boundary.BdryEdge .target → L,
        (toFoam F₁.boundary L faceAmp₁ vertexAmp₁).amplitude a b *
          (toFoamReindexed φ L faceAmp₂ vertexAmp₂).amplitude b c := by
  refine (seamContinuousAmplitude_eq_foam_glue φ L faceAmp₁ vertexAmp₁ faceAmp₂ vertexAmp₂ a c).trans ?_
  exact (Foam.amplitude_glue _ _ a c).trans (fintype_sum_eq _ _ _)

end StateSumBridge

end PhysProof.Pregeometry.SpinfoamBoundary

assert_pure_kernel PhysProof.Pregeometry.SpinfoamBoundary.cylinderSpinFoam_source_eval
assert_pure_kernel PhysProof.Pregeometry.SpinfoamBoundary.cylinderSpinFoam_target_eval
assert_pure_kernel PhysProof.Pregeometry.SpinfoamBoundary.BoundaryMatch.eval_eq
assert_pure_kernel PhysProof.Pregeometry.SpinfoamBoundary.LabelledSpinFoam.glue_source_eval
assert_pure_kernel PhysProof.Pregeometry.SpinfoamBoundary.LabelledSpinFoam.glue_target_eval
assert_pure_kernel PhysProof.Pregeometry.SpinfoamBoundary.StateSumBridge.cylinder_toUnitFoam_amplitude
assert_pure_kernel PhysProof.Pregeometry.SpinfoamBoundary.StateSumBridge.cylinder_toUnitFoam_amplitude_eq_ite
assert_pure_kernel PhysProof.Pregeometry.SpinfoamBoundary.StateSumBridge.seamContinuousAmplitude_eq_foam_glue
assert_pure_kernel PhysProof.Pregeometry.SpinfoamBoundary.StateSumBridge.seamContinuousAmplitude_comp
assert_no_sorry PhysProof.Pregeometry.SpinfoamBoundary.cylinderSpinFoam_source_eval
assert_no_sorry PhysProof.Pregeometry.SpinfoamBoundary.cylinderSpinFoam_target_eval
assert_no_sorry PhysProof.Pregeometry.SpinfoamBoundary.BoundaryMatch.eval_eq
assert_no_sorry PhysProof.Pregeometry.SpinfoamBoundary.LabelledSpinFoam.glue_source_eval
assert_no_sorry PhysProof.Pregeometry.SpinfoamBoundary.LabelledSpinFoam.glue_target_eval
assert_no_sorry PhysProof.Pregeometry.SpinfoamBoundary.StateSumBridge.cylinder_toUnitFoam_amplitude
assert_no_sorry PhysProof.Pregeometry.SpinfoamBoundary.StateSumBridge.cylinder_toUnitFoam_amplitude_eq_ite
assert_no_sorry PhysProof.Pregeometry.SpinfoamBoundary.StateSumBridge.seamContinuousAmplitude_eq_foam_glue
assert_no_sorry PhysProof.Pregeometry.SpinfoamBoundary.StateSumBridge.seamContinuousAmplitude_comp
