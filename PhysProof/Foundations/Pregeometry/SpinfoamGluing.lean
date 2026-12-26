import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.Quotient
import PhysProof.Util.AssertPureKernel

/-! Gluing Law for State Sums — A 2-complex with labels on its faces has an amplitude per boundary labelling. Gluing is matrix multiplication. The cylinder with face amplitude 1 gives the identity. Finite labels, no intertwiners. -/

open scoped BigOperators Classical

namespace PhysProof.Pregeometry

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Foam (L Γ Δ : Type) where
  Face : Type
  Vertex : Type
  [finFace : Fintype Face]
  [finVertex : Fintype Vertex]
  source : Γ → Face
  target : Δ → Face
  degree : Vertex → ℕ
  corner : ∀ v, Fin (degree v) → Face
  faceAmp : Face → L → ℂ
  vertexAmp : ∀ v, (Fin (degree v) → L) → ℂ

attribute [instance] Foam.finFace Foam.finVertex

namespace Foam

variable {L Γ Δ Λ : Type} [Fintype L] [Fintype Γ] [Fintype Δ] [Fintype Λ]

noncomputable def weight (K : Foam L Γ Δ) (l : K.Face → L) : ℂ :=
  (∏ f, K.faceAmp f (l f)) * ∏ v, K.vertexAmp v (fun i => l (K.corner v i))

noncomputable def amplitude (K : Foam L Γ Δ) (a : Γ → L) (b : Δ → L) : ℂ :=
  ∑ l : K.Face → L,
    if (fun x => l (K.source x)) = a ∧ (fun x => l (K.target x)) = b then K.weight l else 0

inductive GlueRel (K : Foam L Γ Δ) (M : Foam L Δ Λ) : K.Face ⊕ M.Face → K.Face ⊕ M.Face → Prop
  | glue (d : Δ) : GlueRel K M (Sum.inl (K.target d)) (Sum.inr (M.source d))

noncomputable def glue (K : Foam L Γ Δ) (M : Foam L Δ Λ) : Foam L Γ Λ where
  Face := Quot (GlueRel K M)
  Vertex := K.Vertex ⊕ M.Vertex
  finFace := Fintype.ofSurjective (Quot.mk (GlueRel K M)) Quot.mk_surjective
  source x := Quot.mk _ (Sum.inl (K.source x))
  target x := Quot.mk _ (Sum.inr (M.target x))
  degree := Sum.elim K.degree M.degree
  corner v := match v with
    | Sum.inl v => fun i => Quot.mk _ (Sum.inl (K.corner v i))
    | Sum.inr v => fun i => Quot.mk _ (Sum.inr (M.corner v i))
  faceAmp q x := ∏ f : K.Face ⊕ M.Face,
    if Quot.mk (GlueRel K M) f = q then Sum.elim K.faceAmp M.faceAmp f x else 1
  vertexAmp v := match v with
    | Sum.inl v => K.vertexAmp v
    | Sum.inr v => M.vertexAmp v

private lemma sum_mul_sum_c {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → ℂ) (g : κ → ℂ) :
    (∑ i, f i) * (∑ j, g j) = ∑ i, ∑ j, f i * g j := by
  have h1 : ∀ (s : Finset ι) (a : ℂ), (∑ i ∈ s, f i) * a = ∑ i ∈ s, f i * a := fun s a => by
    induction s using Finset.cons_induction with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, zero_mul]
    | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons, add_mul, ih]
  have h2 : ∀ (t : Finset κ) (a : ℂ), a * (∑ j ∈ t, g j) = ∑ j ∈ t, a * g j := fun t a => by
    induction t using Finset.cons_induction with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, mul_zero]
    | cons x t hx ih => rw [Finset.sum_cons, Finset.sum_cons, mul_add, ih]
  rw [h1]
  exact Finset.sum_congr rfl fun i _ => h2 _ _

private lemma ite_zero_mul_ite_zero {P Q : Prop} [Decidable P] [Decidable Q] (x y : ℂ) :
    (if P then x else 0) * (if Q then y else 0) = if P ∧ Q then x * y else 0 := by
  by_cases hP : P
  · by_cases hQ : Q
    · rw [ite_eq_left hP, ite_eq_left hQ, ite_eq_left (And.intro hP hQ)]
    · rw [ite_eq_left hP, ite_eq_right hQ, mul_zero]
      exact (ite_eq_right fun h => hQ h.2).symm
  · rw [ite_eq_right hP, zero_mul]
    exact (ite_eq_right fun h => hP h.1).symm

private lemma ite_iff_congr {P Q : Prop} [Decidable P] [Decidable Q] {x y u v : ℂ}
    (h : P ↔ Q) (ht : x = u) (he : y = v) :
    (if P then x else y) = if Q then u else v := by
  by_cases hP : P
  · rw [ite_eq_left hP, ite_eq_left (h.mp hP), ht]
  · rw [ite_eq_right hP, ite_eq_right (fun hQ => hP (h.mpr hQ)), he]

omit [Fintype L] [Fintype Γ] [Fintype Δ] [Fintype Λ] in
private lemma weight_glue (K : Foam L Γ Δ) (M : Foam L Δ Λ) (l : (K.glue M).Face → L) :
    (K.glue M).weight l =
      K.weight (fun f => l (Quot.mk (GlueRel K M) (Sum.inl f))) *
      M.weight (fun f => l (Quot.mk (GlueRel K M) (Sum.inr f))) := by
  have hface :
      (∏ q : (K.glue M).Face, (K.glue M).faceAmp q (l q)) =
        (∏ f : K.Face, K.faceAmp f (l (Quot.mk (GlueRel K M) (Sum.inl f)))) *
        (∏ f : M.Face, M.faceAmp f (l (Quot.mk (GlueRel K M) (Sum.inr f)))) := by
    calc
      (∏ q : (K.glue M).Face, (K.glue M).faceAmp q (l q))
        = ∏ q : (K.glue M).Face, ∏ f : K.Face ⊕ M.Face,
            if Quot.mk (GlueRel K M) f = q
            then Sum.elim K.faceAmp M.faceAmp f (l q)
            else 1 := rfl
      _ = ∏ f : K.Face ⊕ M.Face, ∏ q : (K.glue M).Face,
            if Quot.mk (GlueRel K M) f = q
            then Sum.elim K.faceAmp M.faceAmp f (l q)
            else 1 := Finset.prod_comm
      _ = ∏ f : K.Face ⊕ M.Face,
            Sum.elim K.faceAmp M.faceAmp f (l (Quot.mk (GlueRel K M) f)) := by
          refine Finset.prod_congr rfl fun f _ => ?_
          refine (Fintype.prod_eq_single (α := (K.glue M).Face)
            (f := fun q : (K.glue M).Face =>
              if Quot.mk (GlueRel K M) f = q
              then Sum.elim K.faceAmp M.faceAmp f (l q)
              else 1)
            (Quot.mk (GlueRel K M) f) ?_).trans (ite_eq_left rfl)
          intro q hq
          exact ite_eq_right (Ne.symm hq)
      _ = (∏ f : K.Face, K.faceAmp f (l (Quot.mk (GlueRel K M) (Sum.inl f)))) *
          (∏ f : M.Face, M.faceAmp f (l (Quot.mk (GlueRel K M) (Sum.inr f)))) := by
          rw [Fintype.prod_sum_type]
          rfl
  have hvert :
      (∏ v : (K.glue M).Vertex, (K.glue M).vertexAmp v (fun i => l ((K.glue M).corner v i))) =
        (∏ v : K.Vertex,
          K.vertexAmp v (fun i => l (Quot.mk (GlueRel K M) (Sum.inl (K.corner v i))))) *
        (∏ v : M.Vertex,
          M.vertexAmp v (fun i => l (Quot.mk (GlueRel K M) (Sum.inr (M.corner v i))))) := by
    change (∏ v : K.Vertex ⊕ M.Vertex,
        (K.glue M).vertexAmp v (fun i => l ((K.glue M).corner v i))) = _
    rw [Fintype.prod_sum_type]
    rfl
  unfold weight
  rw [hface, hvert]
  exact mul_mul_mul_comm _ _ _ _

theorem amplitude_glue (K : Foam L Γ Δ) (M : Foam L Δ Λ) (a : Γ → L) (c : Λ → L) :
    (K.glue M).amplitude a c = ∑ b : Δ → L, K.amplitude a b * M.amplitude b c := by
  let e : ((K.glue M).Face → L) → (K.Face → L) × (M.Face → L) :=
    fun l => (fun f => l (Quot.mk (GlueRel K M) (Sum.inl f)),
              fun f => l (Quot.mk (GlueRel K M) (Sum.inr f)))
  have he_inj : Function.Injective e := by
    intro l₁ l₂ h
    have h₁ : (fun f => l₁ (Quot.mk (GlueRel K M) (Sum.inl f))) =
        (fun f => l₂ (Quot.mk (GlueRel K M) (Sum.inl f))) := congrArg Prod.fst h
    have h₂ : (fun f => l₁ (Quot.mk (GlueRel K M) (Sum.inr f))) =
        (fun f => l₂ (Quot.mk (GlueRel K M) (Sum.inr f))) := congrArg Prod.snd h
    funext q
    refine Quot.ind (β := fun q : Quot (GlueRel K M) => l₁ q = l₂ q) (fun f => ?_) q
    cases f with
    | inl f => exact congrFun h₁ f
    | inr f => exact congrFun h₂ f
  have he_range : ∀ p : (K.Face → L) × (M.Face → L),
      p ∈ Set.range e ↔ (fun d => p.1 (K.target d)) = (fun d => p.2 (M.source d)) := by
    intro ⟨l₁, l₂⟩
    constructor
    · rintro ⟨l, hl⟩
      have h1 : (fun f => l (Quot.mk (GlueRel K M) (Sum.inl f))) = l₁ := congrArg Prod.fst hl
      have h2 : (fun f => l (Quot.mk (GlueRel K M) (Sum.inr f))) = l₂ := congrArg Prod.snd hl
      funext d
      dsimp only
      rw [← congrFun h1 (K.target d), ← congrFun h2 (M.source d)]
      exact congrArg l (Quot.sound (GlueRel.glue d))
    · intro h
      let l : (K.glue M).Face → L := Quot.lift (Sum.elim l₁ l₂) fun x y r => by
        cases r with
        | glue d => exact congrFun h d
      exact ⟨l, rfl⟩
  let g : (K.Face → L) × (M.Face → L) → ℂ := fun p =>
    if ((fun x => p.1 (K.source x)) = a ∧ (fun x => p.2 (M.target x)) = c) ∧
        (fun d => p.1 (K.target d)) = (fun d => p.2 (M.source d))
    then K.weight p.1 * M.weight p.2
    else 0
  have hlhs : (K.glue M).amplitude a c = ∑ p : (K.Face → L) × (M.Face → L), g p := by
    unfold amplitude
    refine Fintype.sum_of_injective e he_inj _ g ?_ ?_
    · intro p hp
      have hne : (fun d => p.1 (K.target d)) ≠ (fun d => p.2 (M.source d)) :=
        fun h => hp ((he_range p).mpr h)
      exact ite_eq_right fun h => hne h.2
    · intro l
      have hglue : (fun d => (e l).1 (K.target d)) = (fun d => (e l).2 (M.source d)) :=
        (he_range (e l)).mp ⟨l, rfl⟩
      exact ite_iff_congr ⟨fun h => ⟨h, hglue⟩, fun h => h.1⟩ (weight_glue K M l) rfl
  have hrhs :
      (∑ b : Δ → L, K.amplitude a b * M.amplitude b c) =
        ∑ p : (K.Face → L) × (M.Face → L), g p := by
    calc
      (∑ b : Δ → L, K.amplitude a b * M.amplitude b c)
        = ∑ b : Δ → L, ∑ l₁ : K.Face → L, ∑ l₂ : M.Face → L,
            (if (fun x => l₁ (K.source x)) = a ∧ (fun x => l₁ (K.target x)) = b
              then K.weight l₁ else 0) *
            (if (fun x => l₂ (M.source x)) = b ∧ (fun x => l₂ (M.target x)) = c
              then M.weight l₂ else 0) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          unfold amplitude
          exact sum_mul_sum_c _ _
      _ = ∑ b : Δ → L, ∑ p : (K.Face → L) × (M.Face → L),
            (if (fun x => p.1 (K.source x)) = a ∧ (fun x => p.1 (K.target x)) = b
              then K.weight p.1 else 0) *
            (if (fun x => p.2 (M.source x)) = b ∧ (fun x => p.2 (M.target x)) = c
              then M.weight p.2 else 0) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          exact (Fintype.sum_prod_type (fun p : (K.Face → L) × (M.Face → L) =>
            (if (fun x => p.1 (K.source x)) = a ∧ (fun x => p.1 (K.target x)) = b
              then K.weight p.1 else 0) *
            (if (fun x => p.2 (M.source x)) = b ∧ (fun x => p.2 (M.target x)) = c
              then M.weight p.2 else 0))).symm
      _ = ∑ p : (K.Face → L) × (M.Face → L), ∑ b : Δ → L,
            (if (fun x => p.1 (K.source x)) = a ∧ (fun x => p.1 (K.target x)) = b
              then K.weight p.1 else 0) *
            (if (fun x => p.2 (M.source x)) = b ∧ (fun x => p.2 (M.target x)) = c
              then M.weight p.2 else 0) := Finset.sum_comm
      _ = ∑ p : (K.Face → L) × (M.Face → L), g p := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single (fun d => p.1 (K.target d))]
          · rw [ite_zero_mul_ite_zero]
            dsimp only [g]
            exact ite_iff_congr
              ⟨fun ⟨⟨h1, _⟩, h3, h2⟩ => ⟨⟨h1, h2⟩, h3.symm⟩,
               fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, rfl⟩, h3.symm, h2⟩⟩
              rfl rfl
          · intro b _ hb
            rw [ite_zero_mul_ite_zero]
            exact ite_eq_right fun ⟨⟨_, h1⟩, _⟩ => hb h1.symm
          · intro h
            exact absurd (Finset.mem_univ _) h
  exact hlhs.trans hrhs.symm

noncomputable def cylinder (L Γ : Type) [Fintype Γ] : Foam L Γ Γ where
  Face := Γ
  Vertex := Empty
  source := id
  target := id
  degree := Empty.elim
  corner := fun v => v.elim
  faceAmp := fun _ _ => 1
  vertexAmp := fun v => v.elim

theorem amplitude_cylinder (a b : Γ → L) :
    (cylinder L Γ).amplitude a b = if a = b then 1 else 0 := by
  have hweight : ∀ l : (cylinder L Γ).Face → L, (cylinder L Γ).weight l = 1 := fun l => by
    unfold weight
    have h1 : (∏ f : (cylinder L Γ).Face, (cylinder L Γ).faceAmp f (l f)) = 1 :=
      Finset.prod_eq_one fun _ _ => rfl
    have h2 : (∏ v : (cylinder L Γ).Vertex,
        (cylinder L Γ).vertexAmp v (fun i => l ((cylinder L Γ).corner v i))) = 1 :=
      Finset.prod_eq_one fun v _ => Empty.elim v
    rw [h1, h2, mul_one]
  unfold amplitude
  refine (Fintype.sum_eq_single (a : (cylinder L Γ).Face → L) ?_).trans ?_
  · intro l hla
    exact ite_eq_right fun h => hla h.1
  · exact ite_iff_congr ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩ (hweight a) rfl

end Foam

end PhysProof.Pregeometry

assert_pure_kernel PhysProof.Pregeometry.Foam.amplitude_glue
assert_pure_kernel PhysProof.Pregeometry.Foam.amplitude_cylinder
