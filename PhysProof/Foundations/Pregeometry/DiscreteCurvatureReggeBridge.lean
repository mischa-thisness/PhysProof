import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Pregeometry.DiscreteCurvatureOrbitBridge
import PhysProof.Foundations.Pregeometry.ReggeGaussBonnet

/-! Discrete Curvature Regge Bridge — If dart maps obey r^[10]=id, s^2=id, (r∘s)^[3]=id, every edge hits r^[5]=id (OpenAI finite-orbit), orbit has no loops & simple edges, then 2D Regge χ≥1 & for Euclidean EdgeLengths, total deficit≥2π. -/

open Finset

namespace PhysProof.Pregeometry.DiscreteCurvature

def dartOrbit {D : Type*} (r s : D → D) (x₀ : D) : Set D :=
  { y | Relation.ReflTransGen (fun a b => b = r a ∨ b = s a) x₀ y }

def SameVertex {D : Type*} (r : D → D) (x y : D) : Prop :=
  ∃ n : ℕ, r^[n] x = y

structure SimplicialPositiveCurvatureOrbit {D : Type*} (r s : D → D) (x₀ : D) : Prop where
  rotate_ten : ∀ x, r^[10] x = x
  edge_involution : Function.Involutive s
  triangle : ∀ x, (r ∘ s)^[3] x = x
  no_adjacent_centers : ∀ x, r^[5] x = x ∨ r^[5] (s x) = s x
  no_loops : ∀ x ∈ dartOrbit r s x₀, ¬ SameVertex r x (s x)
  simple_edges : ∀ x ∈ dartOrbit r s x₀, ∀ y ∈ dartOrbit r s x₀,
    SameVertex r x y → SameVertex r (s x) (s y) → y = x

def OrbitVertex {D : Type*} (r s : D → D) (x₀ : D) :=
  Quot (fun (a b : dartOrbit r s x₀) => SameVertex r a.val b.val)

def orbitVertexMk {D : Type*} (r s : D → D) (x₀ : D) (x : dartOrbit r s x₀) :
    OrbitVertex r s x₀ :=
  Quot.mk _ x

section OrbitStructure

variable {D : Type*} {r s : D → D} {x₀ : D}

private theorem mem_orbit_self : x₀ ∈ dartOrbit r s x₀ :=
  Relation.ReflTransGen.refl

private theorem mem_orbit_r {x : D} (hx : x ∈ dartOrbit r s x₀) :
    r x ∈ dartOrbit r s x₀ :=
  Relation.ReflTransGen.tail hx (Or.inl rfl)

private theorem mem_orbit_s {x : D} (hx : x ∈ dartOrbit r s x₀) :
    s x ∈ dartOrbit r s x₀ :=
  Relation.ReflTransGen.tail hx (Or.inr rfl)

private theorem mem_orbit_r_iter {x : D} (hx : x ∈ dartOrbit r s x₀) (n : ℕ) :
    r^[n] x ∈ dartOrbit r s x₀ := by
  induction n with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact mem_orbit_r ih

private theorem mem_orbit_of_sameVertex {x y : D} (hx : x ∈ dartOrbit r s x₀)
    (hxy : SameVertex r x y) : y ∈ dartOrbit r s x₀ := by
  obtain ⟨n, rfl⟩ := hxy
  exact mem_orbit_r_iter hx n

private theorem finite_of_simplicial (h : SimplicialPositiveCurvatureOrbit r s x₀) :
    Set.Finite (dartOrbit r s x₀) :=
  positive_curvature_triangulation_finite_orbit r s h.rotate_ten h.edge_involution
    h.triangle h.no_adjacent_centers x₀

private theorem l_r (h : SimplicialPositiveCurvatureOrbit r s x₀) (x : D) :
    r^[9] (r x) = x := by
  rw [← Function.iterate_succ_apply r 9 x]
  exact h.rotate_ten x

private theorem r_l (h : SimplicialPositiveCurvatureOrbit r s x₀) (x : D) :
    r (r^[9] x) = x := by
  rw [← Function.iterate_succ_apply' r 9 x]
  exact h.rotate_ten x

private theorem r_inj (h : SimplicialPositiveCurvatureOrbit r s x₀) : Function.Injective r := by
  intro a b hab
  have := congrArg (fun z => r^[9] z) hab
  rwa [l_r h a, l_r h b] at this

private theorem f_s (h : SimplicialPositiveCurvatureOrbit r s x₀) (x : D) :
    (r ∘ s) (s x) = r x := by
  simp only [Function.comp_apply, h.edge_involution x]

private theorem f_f (h : SimplicialPositiveCurvatureOrbit r s x₀) (x : D) :
    (r ∘ s) ((r ∘ s) x) = s (r^[9] x) := by
  have h3 : r (s ((r ∘ s) ((r ∘ s) x))) = x := h.triangle x
  have h1 : s ((r ∘ s) ((r ∘ s) x)) = r^[9] x := by
    have := congrArg (fun z => r^[9] z) h3
    rwa [l_r h] at this
  have h2 := congrArg s h1
  rwa [h.edge_involution] at h2

private theorem s_l_s (h : SimplicialPositiveCurvatureOrbit r s x₀) (x : D) :
    s (r^[9] (s x)) = r (s (r x)) := by
  rw [← f_f h (s x), f_s h x]
  rfl

private theorem sameVertex_refl (x : D) : SameVertex r x x :=
  ⟨0, rfl⟩

private theorem sameVertex_trans {x y z : D} (hxy : SameVertex r x y) (hyz : SameVertex r y z) :
    SameVertex r x z := by
  obtain ⟨i, rfl⟩ := hxy
  obtain ⟨j, rfl⟩ := hyz
  exact ⟨j + i, Function.iterate_add_apply r j i x⟩

private theorem r_iter_mod_ten (h : SimplicialPositiveCurvatureOrbit r s x₀) (n : ℕ) (x : D) :
    r^[n] x = r^[n % 10] x := by
  have hmul : ∀ q k : ℕ, r^[10 * q + k] x = r^[k] x := by
    intro q k
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 10 * (q + 1) + k = 10 + (10 * q + k) by omega,
        Function.iterate_add_apply, ih, h.rotate_ten]
  calc r^[n] x = r^[10 * (n / 10) + n % 10] x := by rw [Nat.div_add_mod]
    _ = r^[n % 10] x := hmul (n / 10) (n % 10)

private theorem sameVertex_symm (h : SimplicialPositiveCurvatureOrbit r s x₀) {x y : D}
    (hxy : SameVertex r x y) : SameVertex r y x := by
  obtain ⟨n, rfl⟩ := hxy
  refine ⟨10 - n % 10, ?_⟩
  rw [r_iter_mod_ten h n x, ← Function.iterate_add_apply]
  have hlt : n % 10 < 10 := Nat.mod_lt n (by decide)
  rw [Nat.sub_add_cancel (Nat.le_of_lt hlt), h.rotate_ten]

private theorem sameVertex_normal_iff (h : SimplicialPositiveCurvatureOrbit r s x₀) {x y : D}
    (hxy : SameVertex r x y) : r^[5] x = x ↔ r^[5] y = y := by
  have fwd : ∀ a b : D, SameVertex r a b → r^[5] a = a → r^[5] b = b := by
    intro a b hab ha
    obtain ⟨n, rfl⟩ := hab
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, ha]
  exact ⟨fwd x y hxy, fwd y x (sameVertex_symm h hxy)⟩

private theorem orbitVertexMk_eq_iff (h : SimplicialPositiveCurvatureOrbit r s x₀)
    (a b : dartOrbit r s x₀) :
    orbitVertexMk r s x₀ a = orbitVertexMk r s x₀ b ↔ SameVertex r a.val b.val := by
  constructor
  · intro heq
    let P : OrbitVertex r s x₀ → Prop :=
      Quot.lift (fun y : dartOrbit r s x₀ => SameVertex r a.val y.val) fun y z hyz =>
        propext ⟨fun hay => sameVertex_trans hay hyz,
          fun haz => sameVertex_trans haz (sameVertex_symm h hyz)⟩
    have hpa : P (orbitVertexMk r s x₀ a) := sameVertex_refl a.val
    rw [heq] at hpa
    exact hpa
  · intro hab
    exact Quot.sound hab

private theorem r_ne_self (h : SimplicialPositiveCurvatureOrbit r s x₀)
    {x : D} (hx : x ∈ dartOrbit r s x₀) : r x ≠ x := by
  intro hrx
  have h9 : r^[9] x = x := Function.iterate_fixed hrx 9
  have hff : (r ∘ s) ((r ∘ s) x) = s x := by
    rw [f_f h x, h9]
  have h1 : SameVertex r ((r ∘ s) x) (s x) :=
    sameVertex_symm h ⟨1, rfl⟩
  have h2 : SameVertex r (s x) (s ((r ∘ s) x)) := by
    rw [← hff]
    exact sameVertex_symm h ⟨1, rfl⟩
  exact h.no_loops ((r ∘ s) x) (mem_orbit_r (mem_orbit_s hx)) (sameVertex_trans h1 h2)

private theorem r_iter_of_sq {x : D} (h2 : r^[2] x = x) (n : ℕ) : r^[2 * n + 1] x = r x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by omega, Function.iterate_add_apply, ih,
      ← Function.iterate_succ_apply r 2 x, Function.iterate_succ_apply' r 2 x, h2]

private theorem r_sq_ne_self (h : SimplicialPositiveCurvatureOrbit r s x₀)
    {x : D} (hx : x ∈ dartOrbit r s x₀) : r^[2] x ≠ x := by
  intro hr2
  have h5x : r^[5] x ≠ x := by
    have h5eq : r^[5] x = r x := r_iter_of_sq hr2 2
    rw [h5eq]
    exact r_ne_self h hx
  have h9eq : r^[9] x = r x := r_iter_of_sq hr2 4
  let y₁ : D := r (s x)
  let y₂ : D := r^[9] (s x)
  have hy₁ : y₁ ∈ dartOrbit r s x₀ := mem_orbit_r (mem_orbit_s hx)
  have hy₂ : y₂ ∈ dartOrbit r s x₀ := mem_orbit_r_iter (mem_orbit_s hx) 9
  have hsame : SameVertex r y₁ y₂ :=
    sameVertex_trans (sameVertex_symm h ⟨1, rfl⟩) ⟨9, rfl⟩
  have hs1 : SameVertex r (s y₁) (s (r x)) := by
    refine ⟨1, ?_⟩
    change (r ∘ s) ((r ∘ s) x) = s (r x)
    rw [f_f h x, h9eq]
  have hs2 : SameVertex r (s (r x)) (s y₂) := by
    refine ⟨1, ?_⟩
    exact (s_l_s h x).symm
  have heq : y₂ = y₁ := h.simple_edges y₁ hy₁ y₂ hy₂ hsame (sameVertex_trans hs1 hs2)
  have hr2s : r^[2] (s x) = s x := by
    have := congrArg r heq.symm
    change r (r (s x)) = r (r^[9] (s x)) at this
    rw [r_l h] at this
    exact this
  have h5s : r^[5] (s x) ≠ s x := by
    have h5eq : r^[5] (s x) = r (s x) := r_iter_of_sq hr2s 2
    rw [h5eq]
    exact r_ne_self h (mem_orbit_s hx)
  rcases h.no_adjacent_centers x with hnx | hnsx
  · exact h5x hnx
  · exact h5s hnsx

private theorem r_iter_eq_self_of_lt_five (h : SimplicialPositiveCurvatureOrbit r s x₀)
    {x : D} (hx : x ∈ dartOrbit r s x₀) (h5 : r^[5] x = x) {d : ℕ} (hd : d < 5)
    (heq : r^[d] x = x) : d = 0 := by
  have h1 := r_ne_self h hx
  have h2 := r_sq_ne_self h hx
  interval_cases d
  · rfl
  · exact absurd heq h1
  · exact absurd heq h2
  · exfalso
    have : r^[2] x = x := by
      have h' := congrArg (fun z => r^[2] z) heq
      rw [← Function.iterate_add_apply] at h'
      simpa [h5] using h'.symm
    exact h2 this
  · exfalso
    have : r x = x := by
      have h' := congrArg r heq
      rw [← Function.iterate_succ_apply' r] at h'
      simpa [h5] using h'.symm
    exact h1 this

private theorem r_iter_eq_self_of_lt_ten (h : SimplicialPositiveCurvatureOrbit r s x₀)
    {x : D} (hx : x ∈ dartOrbit r s x₀) (h5 : r^[5] x ≠ x) {d : ℕ} (hd : d < 10)
    (heq : r^[d] x = x) : d = 0 := by
  have h1 := r_ne_self h hx
  have h2 := r_sq_ne_self h hx
  have h10 := h.rotate_ten x
  have h4_imp : r^[4] x = x → False := by
    intro h4
    have h8 : r^[8] x = x := by
      rw [show (8 : ℕ) = 4 + 4 by decide, Function.iterate_add_apply, h4, h4]
    have : r^[2] x = x := by
      have h' := congrArg (fun z => r^[2] z) h8
      rw [← Function.iterate_add_apply] at h'
      simpa [h10] using h'.symm
    exact h2 this
  have h3_imp : r^[3] x = x → False := by
    intro h3
    have h6 : r^[6] x = x := by
      rw [show (6 : ℕ) = 3 + 3 by decide, Function.iterate_add_apply, h3, h3]
    have h9 : r^[9] x = x := by
      rw [show (9 : ℕ) = 3 + 6 by decide, Function.iterate_add_apply, h6, h3]
    have : r x = x := by
      have h' := congrArg r h9
      rw [← Function.iterate_succ_apply' r] at h'
      simpa [h10] using h'.symm
    exact h1 this
  interval_cases d
  · rfl
  · exact absurd heq h1
  · exact absurd heq h2
  · exact absurd heq h3_imp
  · exact absurd heq h4_imp
  · exact absurd heq h5
  · exfalso
    have : r^[4] x = x := by
      have h' := congrArg (fun z => r^[4] z) heq
      rw [← Function.iterate_add_apply] at h'
      simpa [h10] using h'.symm
    exact h4_imp this
  · exfalso
    have : r^[3] x = x := by
      have h' := congrArg (fun z => r^[3] z) heq
      rw [← Function.iterate_add_apply] at h'
      simpa [h10] using h'.symm
    exact h3_imp this
  · exfalso
    have : r^[2] x = x := by
      have h' := congrArg (fun z => r^[2] z) heq
      rw [← Function.iterate_add_apply] at h'
      simpa [h10] using h'.symm
    exact h2 this
  · exfalso
    have : r x = x := by
      have h' := congrArg r heq
      rw [← Function.iterate_succ_apply' r] at h'
      simpa [h10] using h'.symm
    exact h1 this

private theorem r_iter_cancel (h : SimplicialPositiveCurvatureOrbit r s x₀)
    {x : D} {i j : ℕ} (hij : i ≤ j) (heq : r^[i] x = r^[j] x) :
    r^[j - i] x = x := by
  have h1 : r^[i] (r^[j - i] x) = r^[i] x := by
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hij]
    exact heq.symm
  exact (Function.Injective.iterate (r_inj h) i) h1

private theorem r_iter_mod_five {x : D} (h5 : r^[5] x = x) (n : ℕ) :
    r^[n] x = r^[n % 5] x := by
  have hmul : ∀ q k : ℕ, r^[5 * q + k] x = r^[k] x := by
    intro q k
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 5 * (q + 1) + k = 5 + (5 * q + k) by omega,
        Function.iterate_add_apply, ih, ← Function.iterate_add_apply,
        Nat.add_comm, Function.iterate_add_apply, h5]
  calc r^[n] x = r^[5 * (n / 5) + n % 5] x := by rw [Nat.div_add_mod]
    _ = r^[n % 5] x := hmul (n / 5) (n % 5)

private def orbR (x : dartOrbit r s x₀) : dartOrbit r s x₀ :=
  ⟨r x.val, mem_orbit_r x.property⟩

private def orbS (x : dartOrbit r s x₀) : dartOrbit r s x₀ :=
  ⟨s x.val, mem_orbit_s x.property⟩

private def orbL (x : dartOrbit r s x₀) : dartOrbit r s x₀ :=
  ⟨r^[9] x.val, mem_orbit_r_iter x.property 9⟩

private def orbF (x : dartOrbit r s x₀) : dartOrbit r s x₀ :=
  ⟨(r ∘ s) x.val, mem_orbit_r (mem_orbit_s x.property)⟩

private theorem orbR_iter_val (x : dartOrbit r s x₀) (n : ℕ) :
    (orbR^[n] x).val = r^[n] x.val := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congrArg r ih

private theorem orbS_invol (h : SimplicialPositiveCurvatureOrbit r s x₀)
    (x : dartOrbit r s x₀) : orbS (orbS x) = x :=
  Subtype.ext (h.edge_involution x.val)

private theorem orbF_three (h : SimplicialPositiveCurvatureOrbit r s x₀)
    (x : dartOrbit r s x₀) : orbF (orbF (orbF x)) = x :=
  Subtype.ext (h.triangle x.val)

private theorem orbF_s (h : SimplicialPositiveCurvatureOrbit r s x₀)
    (x : dartOrbit r s x₀) : orbF (orbS x) = orbR x :=
  Subtype.ext (f_s h x.val)

private theorem orbF_f (h : SimplicialPositiveCurvatureOrbit r s x₀)
    (x : dartOrbit r s x₀) : orbF (orbF x) = orbS (orbL x) :=
  Subtype.ext (f_f h x.val)

private theorem orbR_l (h : SimplicialPositiveCurvatureOrbit r s x₀)
    (x : dartOrbit r s x₀) : orbR (orbL x) = x :=
  Subtype.ext (r_l h x.val)

private theorem orbL_r (h : SimplicialPositiveCurvatureOrbit r s x₀)
    (x : dartOrbit r s x₀) : orbL (orbR x) = x :=
  Subtype.ext (l_r h x.val)

private theorem orbV_eq_r (h : SimplicialPositiveCurvatureOrbit r s x₀)
    (x : dartOrbit r s x₀) :
    orbitVertexMk r s x₀ (orbR x) = orbitVertexMk r s x₀ x :=
  (orbitVertexMk_eq_iff h _ _).2 (sameVertex_symm h ⟨1, rfl⟩)

private theorem orbV_eq_l (h : SimplicialPositiveCurvatureOrbit r s x₀)
    (x : dartOrbit r s x₀) :
    orbitVertexMk r s x₀ (orbL x) = orbitVertexMk r s x₀ x :=
  (orbitVertexMk_eq_iff h _ _).2 (sameVertex_symm h ⟨9, rfl⟩)

private theorem orbV_f_eq_s (h : SimplicialPositiveCurvatureOrbit r s x₀)
    (x : dartOrbit r s x₀) :
    orbitVertexMk r s x₀ (orbF x) = orbitVertexMk r s x₀ (orbS x) :=
  (orbitVertexMk_eq_iff h _ _).2 (sameVertex_symm h ⟨1, rfl⟩)

private theorem orbV_ne_s (h : SimplicialPositiveCurvatureOrbit r s x₀)
    (x : dartOrbit r s x₀) :
    orbitVertexMk r s x₀ x ≠ orbitVertexMk r s x₀ (orbS x) := by
  intro heq
  exact h.no_loops x.val x.property ((orbitVertexMk_eq_iff h _ _).1 heq)

private theorem orb_simple (h : SimplicialPositiveCurvatureOrbit r s x₀)
    {x y : dartOrbit r s x₀}
    (h1 : orbitVertexMk r s x₀ x = orbitVertexMk r s x₀ y)
    (h2 : orbitVertexMk r s x₀ (orbS x) = orbitVertexMk r s x₀ (orbS y)) :
    y = x :=
  Subtype.ext (h.simple_edges x.val x.property y.val y.property
    ((orbitVertexMk_eq_iff h _ _).1 h1) ((orbitVertexMk_eq_iff h _ _).1 h2))

open scoped Classical in
private noncomputable def orbEdge (x : dartOrbit r s x₀) : Finset (OrbitVertex r s x₀) :=
  {orbitVertexMk r s x₀ x, orbitVertexMk r s x₀ (orbS x)}

open scoped Classical in
private noncomputable def orbTri (x : dartOrbit r s x₀) : Finset (OrbitVertex r s x₀) :=
  {orbitVertexMk r s x₀ x, orbitVertexMk r s x₀ (orbF x), orbitVertexMk r s x₀ (orbF (orbF x))}

open scoped Classical in
private theorem orbTri_f (h : SimplicialPositiveCurvatureOrbit r s x₀)
    (x : dartOrbit r s x₀) : orbTri (orbF x) = orbTri x := by
  unfold orbTri
  rw [orbF_three h x]
  ext v
  simp only [mem_insert, mem_singleton]
  tauto

open scoped Classical in
private theorem orbTri_s_eq_r (h : SimplicialPositiveCurvatureOrbit r s x₀)
    (x : dartOrbit r s x₀) : orbTri (orbS x) = orbTri (orbR x) := by
  rw [← orbF_s h x, orbTri_f h (orbS x)]

open scoped Classical in
private theorem orbTri_card (h : SimplicialPositiveCurvatureOrbit r s x₀)
    (x : dartOrbit r s x₀) : #(orbTri x) = 3 := by
  have h12 : orbitVertexMk r s x₀ x ≠ orbitVertexMk r s x₀ (orbF x) := by
    rw [orbV_f_eq_s h]
    exact orbV_ne_s h x
  have h23 : orbitVertexMk r s x₀ (orbF x) ≠ orbitVertexMk r s x₀ (orbF (orbF x)) := by
    rw [orbV_f_eq_s h (orbF x)]
    exact orbV_ne_s h (orbF x)
  have h13 : orbitVertexMk r s x₀ x ≠ orbitVertexMk r s x₀ (orbF (orbF x)) := by
    intro heq
    have : orbitVertexMk r s x₀ (orbF (orbF x)) =
        orbitVertexMk r s x₀ (orbF (orbF (orbF x))) := by
      rw [orbF_three h x]
      exact heq.symm
    rw [orbV_f_eq_s h (orbF (orbF x))] at this
    exact orbV_ne_s h (orbF (orbF x)) this
  unfold orbTri
  rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]

open scoped Classical in
private theorem orbTri_eq_iff (h : SimplicialPositiveCurvatureOrbit r s x₀)
    (x y : dartOrbit r s x₀) :
    orbTri x = orbTri y ↔ y = x ∨ y = orbF x ∨ y = orbF (orbF x) := by
  constructor
  · intro heq
    have hx_mem : orbitVertexMk r s x₀ x ∈ orbTri y := by
      rw [← heq]
      simp [orbTri]
    have hshift : ∃ k : Fin 3, orbitVertexMk r s x₀ (orbF^[k.val] y) = orbitVertexMk r s x₀ x := by
      unfold orbTri at hx_mem
      simp only [mem_insert, mem_singleton] at hx_mem
      rcases hx_mem with h0 | h1 | h2
      · exact ⟨0, h0.symm⟩
      · exact ⟨1, h1.symm⟩
      · exact ⟨2, h2.symm⟩
    obtain ⟨k, hk⟩ := hshift
    let y' : dartOrbit r s x₀ := orbF^[k.val] y
    have hy'tri : orbTri y' = orbTri x := by
      have htri_iter : ∀ n : ℕ, orbTri (orbF^[n] y) = orbTri y := by
        intro n
        induction n with
        | zero => rfl
        | succ m ih =>
          rw [Function.iterate_succ_apply', orbTri_f h, ih]
      rw [htri_iter k.val, heq]
    have hfy'_mem : orbitVertexMk r s x₀ (orbF y') ∈ orbTri x := by
      rw [← hy'tri]
      simp [orbTri]
    have hfy'_ne : orbitVertexMk r s x₀ (orbF y') ≠ orbitVertexMk r s x₀ x := by
      rw [← hk, orbV_f_eq_s h]
      exact (orbV_ne_s h y').symm
    unfold orbTri at hfy'_mem
    simp only [mem_insert, mem_singleton] at hfy'_mem
    rcases hfy'_mem with hbad | hcase1 | hcase2
    · exact absurd hbad hfy'_ne
    · have hy'eq : y' = x := by
        apply orb_simple h hk.symm
        rw [← orbV_f_eq_s h x, ← orbV_f_eq_s h y']
        exact hcase1.symm
      fin_cases k
      · exact Or.inl hy'eq
      · refine Or.inr (Or.inr ?_)
        change orbF y = x at hy'eq
        have := congrArg (fun z => orbF (orbF z)) hy'eq
        rw [orbF_three h y] at this
        exact this
      · refine Or.inr (Or.inl ?_)
        change orbF (orbF y) = x at hy'eq
        have := congrArg orbF hy'eq
        rw [orbF_three h y] at this
        exact this
    · exfalso
      have hy'eq_l : y' = orbL x := by
        apply orb_simple h
        · rw [orbV_eq_l h x]
          exact hk.symm
        · rw [← orbF_f h x, ← orbV_f_eq_s h y']
          exact hcase2.symm
      have hffy'_mem : orbitVertexMk r s x₀ (orbF (orbF y')) ∈ orbTri x := by
        rw [← hy'tri]
        simp [orbTri]
      have hffy'_ne_x : orbitVertexMk r s x₀ (orbF (orbF y')) ≠ orbitVertexMk r s x₀ x := by
        rw [← hk]
        intro hcon
        have : orbitVertexMk r s x₀ (orbF (orbF y')) =
            orbitVertexMk r s x₀ (orbF (orbF (orbF y'))) := by
          rw [orbF_three h y']
          exact hcon
        rw [orbV_f_eq_s h (orbF (orbF y'))] at this
        exact orbV_ne_s h (orbF (orbF y')) this
      have hffy'_ne_ffx :
          orbitVertexMk r s x₀ (orbF (orbF y')) ≠ orbitVertexMk r s x₀ (orbF (orbF x)) := by
        rw [← hcase2]
        intro hcon
        rw [orbV_f_eq_s h (orbF y')] at hcon
        exact (orbV_ne_s h (orbF y')) hcon.symm
      unfold orbTri at hffy'_mem
      simp only [mem_insert, mem_singleton] at hffy'_mem
      have hffy'_eq_fx :
          orbitVertexMk r s x₀ (orbF (orbF y')) = orbitVertexMk r s x₀ (orbF x) := by
        rcases hffy'_mem with h0 | h1 | h2
        · exact absurd h0 hffy'_ne_x
        · exact h1
        · exact absurd h2 hffy'_ne_ffx
      have hly'_eq_x : orbL y' = x := by
        apply orb_simple h
        · rw [← hk, orbV_eq_l h y']
        · rw [← orbF_f h y', ← orbV_f_eq_s h x]
          exact hffy'_eq_fx.symm
      have hll : orbL (orbL x) = x := by
        rw [← hy'eq_l]
        exact hly'_eq_x
      have hr2 : r^[2] x.val = x.val := by
        have h1 := congrArg (fun z => orbR (orbR z)) hll
        rw [orbR_l h, orbR_l h] at h1
        exact congrArg Subtype.val h1.symm
      exact r_sq_ne_self h x.property hr2
  · rintro (rfl | rfl | rfl)
    · rfl
    · exact (orbTri_f h x).symm
    · rw [orbTri_f h (orbF x), orbTri_f h x]

open scoped Classical in
private theorem orbTri_ne_s (h : SimplicialPositiveCurvatureOrbit r s x₀)
    (x : dartOrbit r s x₀) : orbTri x ≠ orbTri (orbS x) := by
  intro heq
  rcases (orbTri_eq_iff h x (orbS x)).1 heq with h0 | h1 | h2
  · exact orbV_ne_s h x (congrArg (orbitVertexMk r s x₀) h0.symm)
  · exact r_ne_self h (mem_orbit_s x.property) (congrArg Subtype.val h1.symm)
  · have h3 : orbS (orbS x) = orbS (orbS (orbL x)) := by
      rw [← orbF_f h x]
      exact congrArg orbS h2
    rw [orbS_invol h, orbS_invol h] at h3
    have h4 := congrArg orbR h3
    rw [orbR_l h] at h4
    exact r_ne_self h x.property (congrArg Subtype.val h4)

open scoped Classical in
private theorem orbEdge_eq_iff (h : SimplicialPositiveCurvatureOrbit r s x₀)
    (x y : dartOrbit r s x₀) : orbEdge x = orbEdge y ↔ y = x ∨ y = orbS x := by
  constructor
  · intro heq
    have hy_mem : orbitVertexMk r s x₀ y ∈ orbEdge x := by
      rw [heq]; simp [orbEdge]
    have hsy_mem : orbitVertexMk r s x₀ (orbS y) ∈ orbEdge x := by
      rw [heq]; simp [orbEdge]
    unfold orbEdge at hy_mem hsy_mem
    simp only [mem_insert, mem_singleton] at hy_mem hsy_mem
    rcases hy_mem with h1 | h2
    · rcases hsy_mem with h3 | h4
      · exact absurd (h1.trans h3.symm) (orbV_ne_s h y)
      · exact Or.inl (orb_simple h h1.symm h4.symm)
    · rcases hsy_mem with h3 | h4
      · refine Or.inr (orb_simple h h2.symm ?_)
        rw [orbS_invol h]
        exact h3.symm
      · exact absurd (h2.trans h4.symm) (orbV_ne_s h y)
  · rintro (rfl | rfl)
    · rfl
    · unfold orbEdge
      rw [orbS_invol h]
      exact pair_comm _ _

open scoped Classical in
private theorem orbEdge_sub_tri (h : SimplicialPositiveCurvatureOrbit r s x₀)
    (x : dartOrbit r s x₀) : orbEdge x ∈ (orbTri x).powersetCard 2 := by
  rw [mem_powersetCard]
  refine ⟨?_, card_pair (orbV_ne_s h x)⟩
  intro v hv
  unfold orbEdge at hv
  unfold orbTri
  simp only [mem_insert, mem_singleton] at hv ⊢
  rcases hv with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (orbV_f_eq_s h x).symm)

open scoped Classical in
private theorem powersetCard_two_of_orbTri (h : SimplicialPositiveCurvatureOrbit r s x₀)
    (x : dartOrbit r s x₀) {e : Finset (OrbitVertex r s x₀)}
    (he : e ∈ (orbTri x).powersetCard 2) :
    e = orbEdge x ∨ e = orbEdge (orbF x) ∨ e = orbEdge (orbF (orbF x)) := by
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.1 he
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 hcard
  have hu : u ∈ orbTri x := hsub (by simp)
  have hv : v ∈ orbTri x := hsub (by simp)
  unfold orbTri at hu hv
  simp only [mem_insert, mem_singleton] at hu hv
  have hf1 : orbitVertexMk r s x₀ (orbF x) = orbitVertexMk r s x₀ (orbS x) := orbV_f_eq_s h x
  have hf2 : orbitVertexMk r s x₀ (orbF (orbF x)) = orbitVertexMk r s x₀ (orbS (orbF x)) :=
    orbV_f_eq_s h (orbF x)
  have hf3 : orbitVertexMk r s x₀ x = orbitVertexMk r s x₀ (orbS (orbF (orbF x))) := by
    rw [← orbV_f_eq_s h (orbF (orbF x)), orbF_three h x]
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact absurd rfl huv
  · left; unfold orbEdge; rw [hf1]
  · right; right; unfold orbEdge; rw [← hf3, pair_comm]
  · left; unfold orbEdge; rw [hf1, pair_comm]
  · exact absurd rfl huv
  · right; left; unfold orbEdge; rw [hf2]
  · right; right; unfold orbEdge; rw [← hf3]
  · right; left; unfold orbEdge; rw [hf2, pair_comm]
  · exact absurd rfl huv

open scoped Classical in
private theorem orbTri_containing_orbEdge (h : SimplicialPositiveCurvatureOrbit r s x₀)
    (x y : dartOrbit r s x₀) (hsub : orbEdge x ⊆ orbTri y) :
    orbTri y = orbTri x ∨ orbTri y = orbTri (orbS x) := by
  have hx_mem : orbitVertexMk r s x₀ x ∈ orbTri y := hsub (by simp [orbEdge])
  have hsx_mem : orbitVertexMk r s x₀ (orbS x) ∈ orbTri y := hsub (by simp [orbEdge])
  have hshift : ∃ k : Fin 3, orbitVertexMk r s x₀ (orbF^[k.val] y) = orbitVertexMk r s x₀ x := by
    unfold orbTri at hx_mem
    simp only [mem_insert, mem_singleton] at hx_mem
    rcases hx_mem with h0 | h1 | h2
    · exact ⟨0, h0.symm⟩
    · exact ⟨1, h1.symm⟩
    · exact ⟨2, h2.symm⟩
  obtain ⟨k, hk⟩ := hshift
  let y' : dartOrbit r s x₀ := orbF^[k.val] y
  have hy'tri : orbTri y' = orbTri y := by
    have htri_iter : ∀ n : ℕ, orbTri (orbF^[n] y) = orbTri y := by
      intro n
      induction n with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', orbTri_f h, ih]
    exact htri_iter k.val
  rw [← hy'tri] at hsx_mem ⊢
  unfold orbTri at hsx_mem
  simp only [mem_insert, mem_singleton] at hsx_mem
  rcases hsx_mem with h0 | h1 | h2
  · exact absurd (hk.symm.trans h0.symm) (orbV_ne_s h x)
  · left
    have hy'eq : y' = x := by
      apply orb_simple h hk.symm
      rw [← orbV_f_eq_s h y']
      exact h1
    rw [hy'eq]
  · right
    have hly'_eq : orbL y' = x := by
      apply orb_simple h
      · rw [← hk, orbV_eq_l h y']
      · rw [← orbF_f h y']
        exact h2
    have hy'eq : y' = orbR x := by
      rw [← hly'_eq, orbR_l h]
    rw [hy'eq, orbTri_s_eq_r h x]

private noncomputable def orbitUniv (h : SimplicialPositiveCurvatureOrbit r s x₀) :
    Finset (dartOrbit r s x₀) :=
  @Finset.univ (dartOrbit r s x₀) (finite_of_simplicial h).fintype

private theorem mem_orbitUniv (h : SimplicialPositiveCurvatureOrbit r s x₀)
    (x : dartOrbit r s x₀) : x ∈ orbitUniv h :=
  @Finset.mem_univ (dartOrbit r s x₀) (finite_of_simplicial h).fintype x

open scoped Classical in
noncomputable def orbitTriangulation (h : SimplicialPositiveCurvatureOrbit r s x₀) :
    ReggeSurface.ClosedTriangulation (OrbitVertex r s x₀) where
  triangles := (orbitUniv h).image orbTri
  card_triangle := by
    intro t ht
    obtain ⟨x, _, rfl⟩ := mem_image.1 ht
    exact orbTri_card h x
  two_triangles := by
    intro t ht e he
    obtain ⟨x, _, rfl⟩ := mem_image.1 ht
    have hedge : ∃ z : dartOrbit r s x₀, e = orbEdge z := by
      rcases powersetCard_two_of_orbTri h x he with rfl | rfl | rfl
      · exact ⟨x, rfl⟩
      · exact ⟨orbF x, rfl⟩
      · exact ⟨orbF (orbF x), rfl⟩
    obtain ⟨z, rfl⟩ := hedge
    have hset : ((orbitUniv h).image orbTri).filter (fun s => orbEdge z ⊆ s) =
        {orbTri z, orbTri (orbS z)} := by
      ext u
      simp only [mem_filter, mem_image, mem_orbitUniv h, true_and, mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨y, rfl⟩, hsub⟩
        exact orbTri_containing_orbEdge h z y hsub
      · rintro (rfl | rfl)
        · exact ⟨⟨z, rfl⟩, (mem_powersetCard.1 (orbEdge_sub_tri h z)).1⟩
        · refine ⟨⟨orbS z, rfl⟩, ?_⟩
          have hsub := (mem_powersetCard.1 (orbEdge_sub_tri h (orbS z))).1
          have heq : orbEdge (orbS z) = orbEdge z :=
            ((orbEdge_eq_iff h z (orbS z)).2 (Or.inr rfl)).symm
          rwa [heq] at hsub
    rw [hset, card_pair (orbTri_ne_s h z)]

open scoped Classical in
private theorem orbitTriangulation_edges_eq (h : SimplicialPositiveCurvatureOrbit r s x₀) :
    (orbitTriangulation h).edges = (orbitUniv h).image orbEdge := by
  ext e
  simp only [ReggeSurface.ClosedTriangulation.edges, orbitTriangulation, mem_biUnion, mem_image,
    mem_orbitUniv h, true_and]
  constructor
  · rintro ⟨t, ⟨x, rfl⟩, he⟩
    rcases powersetCard_two_of_orbTri h x he with rfl | rfl | rfl
    · exact ⟨x, rfl⟩
    · exact ⟨orbF x, rfl⟩
    · exact ⟨orbF (orbF x), rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨orbTri x, ⟨x, rfl⟩, orbEdge_sub_tri h x⟩

open scoped Classical in
private theorem orbitTriangulation_vertices_eq (h : SimplicialPositiveCurvatureOrbit r s x₀) :
    (orbitTriangulation h).vertices = (orbitUniv h).image (orbitVertexMk r s x₀) := by
  ext v
  simp only [ReggeSurface.ClosedTriangulation.vertices, orbitTriangulation, mem_biUnion, mem_image,
    mem_orbitUniv h, true_and, id_eq]
  constructor
  · rintro ⟨t, ⟨x, rfl⟩, hv⟩
    unfold orbTri at hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨x, rfl⟩
    · exact ⟨orbF x, rfl⟩
    · exact ⟨orbF (orbF x), rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨orbTri x, ⟨x, rfl⟩, by simp [orbTri]⟩

open scoped Classical in
private theorem card_darts_eq_three_mul_triangles (h : SimplicialPositiveCurvatureOrbit r s x₀) :
    3 * #(orbitTriangulation h).triangles = #(orbitUniv h) := by
  have hfib : ∀ t ∈ (orbitTriangulation h).triangles,
      #((orbitUniv h).filter fun y => orbTri y = t) = 3 := by
    intro t ht
    obtain ⟨x, _, rfl⟩ := mem_image.1 ht
    have hfset : (orbitUniv h).filter (fun y => orbTri y = orbTri x) =
        {x, orbF x, orbF (orbF x)} := by
      ext y
      simp only [mem_filter, mem_orbitUniv h, true_and, mem_insert, mem_singleton]
      rw [eq_comm]
      exact orbTri_eq_iff h x y
    have h12 : x ≠ orbF x := fun hEq =>
      orbV_ne_s h x (by rw [← orbV_f_eq_s h x]; exact congrArg (orbitVertexMk r s x₀) hEq)
    have h23 : orbF x ≠ orbF (orbF x) := fun hEq =>
      orbV_ne_s h (orbF x)
        (by rw [← orbV_f_eq_s h (orbF x)]; exact congrArg (orbitVertexMk r s x₀) hEq)
    have h13 : x ≠ orbF (orbF x) := fun hEq => by
      have h3 := congrArg orbF hEq
      rw [orbF_three h x] at h3
      exact h12 h3.symm
    rw [hfset, card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := orbTri) (s := orbitUniv h)
    (t := (orbitTriangulation h).triangles)
    (fun x hx => mem_image_of_mem orbTri hx)
  rw [hsum, sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]

open scoped Classical in
private theorem card_darts_eq_two_mul_edges (h : SimplicialPositiveCurvatureOrbit r s x₀) :
    2 * #(orbitTriangulation h).edges = #(orbitUniv h) := by
  have hedges := orbitTriangulation_edges_eq h
  have hfib : ∀ e ∈ (orbitTriangulation h).edges,
      #((orbitUniv h).filter fun y => orbEdge y = e) = 2 := by
    intro e he
    rw [hedges] at he
    obtain ⟨x, _, rfl⟩ := mem_image.1 he
    have hfset : (orbitUniv h).filter (fun y => orbEdge y = orbEdge x) =
        {x, orbS x} := by
      ext y
      simp only [mem_filter, mem_orbitUniv h, true_and, mem_insert, mem_singleton]
      rw [eq_comm]
      exact orbEdge_eq_iff h x y
    have hne : x ≠ orbS x := fun hEq =>
      orbV_ne_s h x (congrArg (orbitVertexMk r s x₀) hEq)
    rw [hfset, card_pair hne]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := orbEdge) (s := orbitUniv h)
    (t := (orbitTriangulation h).edges)
    (fun x hx => by rw [hedges]; exact mem_image_of_mem orbEdge hx)
  rw [hsum, sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]

open scoped Classical in
private theorem card_incident_triangles_eq_card_vertex_darts
    (h : SimplicialPositiveCurvatureOrbit r s x₀) (x : dartOrbit r s x₀) :
    #{t ∈ (orbitTriangulation h).triangles | orbitVertexMk r s x₀ x ∈ t} =
      #((orbitUniv h).filter fun y =>
        orbitVertexMk r s x₀ y = orbitVertexMk r s x₀ x) := by
  symm
  refine Finset.card_bij (fun y _ => orbTri y) ?_ ?_ ?_
  · intro y hy
    simp only [mem_filter, mem_orbitUniv h, true_and] at hy ⊢
    refine ⟨mem_image_of_mem orbTri (mem_orbitUniv h y), ?_⟩
    rw [← hy]
    simp [orbTri]
  · intro y₁ hy₁ y₂ hy₂ htri
    simp only [mem_filter, mem_orbitUniv h, true_and] at hy₁ hy₂
    have hvy : orbitVertexMk r s x₀ y₁ = orbitVertexMk r s x₀ y₂ := hy₁.trans hy₂.symm
    rcases (orbTri_eq_iff h y₁ y₂).1 htri with rfl | rfl | rfl
    · rfl
    · exfalso
      rw [orbV_f_eq_s h y₁] at hvy
      exact orbV_ne_s h y₁ hvy
    · exfalso
      have h1 : orbitVertexMk r s x₀ (orbL y₁) = orbitVertexMk r s x₀ (orbS (orbL y₁)) := by
        rw [orbV_eq_l h y₁, ← orbF_f h y₁]
        exact hvy
      exact orbV_ne_s h (orbL y₁) h1
  · intro t ht
    simp only [mem_filter] at ht
    obtain ⟨htK, hmem⟩ := ht
    obtain ⟨z, _, rfl⟩ := mem_image.1 htK
    unfold orbTri at hmem
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with h0 | h1 | h2
    · exact ⟨z, mem_filter.2 ⟨mem_orbitUniv h z, h0.symm⟩, rfl⟩
    · exact ⟨orbF z, mem_filter.2 ⟨mem_orbitUniv h _, h1.symm⟩, orbTri_f h z⟩
    · exact ⟨orbF (orbF z), mem_filter.2 ⟨mem_orbitUniv h _, h2.symm⟩,
        by rw [orbTri_f h (orbF z), orbTri_f h z]⟩

open scoped Classical in
private theorem card_vertex_darts_normal (h : SimplicialPositiveCurvatureOrbit r s x₀)
    (x : dartOrbit r s x₀) (h5 : r^[5] x.val = x.val) :
    #((orbitUniv h).filter fun y =>
        orbitVertexMk r s x₀ y = orbitVertexMk r s x₀ x) = 5 := by
  have hbij : #(univ : Finset (Fin 5)) =
      #((orbitUniv h).filter fun y =>
        orbitVertexMk r s x₀ y = orbitVertexMk r s x₀ x) := by
    refine Finset.card_bij (fun i _ => orbR^[i.val] x) ?_ ?_ ?_
    · intro i _
      simp only [mem_filter, mem_orbitUniv h, true_and]
      exact (orbitVertexMk_eq_iff h _ _).2 (sameVertex_symm h ⟨i.val, (orbR_iter_val x i.val).symm⟩)
    · intro i _ j _ hij
      have hval : r^[i.val] x.val = r^[j.val] x.val := by
        rw [← orbR_iter_val x i.val, ← orbR_iter_val x j.val]
        exact congrArg Subtype.val hij
      apply Fin.ext
      rcases le_total i.val j.val with hle | hle
      · have hd := r_iter_cancel h hle hval
        have h0 := r_iter_eq_self_of_lt_five h x.property h5 (by omega) hd
        omega
      · have hd := r_iter_cancel h hle hval.symm
        have h0 := r_iter_eq_self_of_lt_five h x.property h5 (by omega) hd
        omega
    · intro y hy
      simp only [mem_filter, mem_orbitUniv h, true_and] at hy
      obtain ⟨n, hn⟩ := sameVertex_symm h ((orbitVertexMk_eq_iff h _ _).1 hy)
      refine ⟨⟨n % 5, Nat.mod_lt n (by decide)⟩, mem_univ _, ?_⟩
      apply Subtype.ext
      rw [orbR_iter_val, ← r_iter_mod_five h5 n, hn]
  rw [← hbij, card_fin]

open scoped Classical in
private theorem card_vertex_darts_center (h : SimplicialPositiveCurvatureOrbit r s x₀)
    (x : dartOrbit r s x₀) (h5 : r^[5] x.val ≠ x.val) :
    #((orbitUniv h).filter fun y =>
        orbitVertexMk r s x₀ y = orbitVertexMk r s x₀ x) = 10 := by
  have hbij : #(univ : Finset (Fin 10)) =
      #((orbitUniv h).filter fun y =>
        orbitVertexMk r s x₀ y = orbitVertexMk r s x₀ x) := by
    refine Finset.card_bij (fun i _ => orbR^[i.val] x) ?_ ?_ ?_
    · intro i _
      simp only [mem_filter, mem_orbitUniv h, true_and]
      exact (orbitVertexMk_eq_iff h _ _).2 (sameVertex_symm h ⟨i.val, (orbR_iter_val x i.val).symm⟩)
    · intro i _ j _ hij
      have hval : r^[i.val] x.val = r^[j.val] x.val := by
        rw [← orbR_iter_val x i.val, ← orbR_iter_val x j.val]
        exact congrArg Subtype.val hij
      apply Fin.ext
      rcases le_total i.val j.val with hle | hle
      · have hd := r_iter_cancel h hle hval
        have h0 := r_iter_eq_self_of_lt_ten h x.property h5 (by omega) hd
        omega
      · have hd := r_iter_cancel h hle hval.symm
        have h0 := r_iter_eq_self_of_lt_ten h x.property h5 (by omega) hd
        omega
    · intro y hy
      simp only [mem_filter, mem_orbitUniv h, true_and] at hy
      obtain ⟨n, hn⟩ := sameVertex_symm h ((orbitVertexMk_eq_iff h _ _).1 hy)
      refine ⟨⟨n % 10, Nat.mod_lt n (by decide)⟩, mem_univ _, ?_⟩
      apply Subtype.ext
      rw [orbR_iter_val, ← r_iter_mod_ten h n x.val, hn]
  rw [← hbij, card_fin]

open scoped Classical in
private theorem deg_iff_normal (h : SimplicialPositiveCurvatureOrbit r s x₀)
    (x : dartOrbit r s x₀) :
    (#{t ∈ (orbitTriangulation h).triangles | orbitVertexMk r s x₀ x ∈ t} = 5 ↔
      r^[5] x.val = x.val) ∧
    (#{t ∈ (orbitTriangulation h).triangles | orbitVertexMk r s x₀ x ∈ t} = 10 ↔
      r^[5] x.val ≠ x.val) := by
  rw [card_incident_triangles_eq_card_vertex_darts h x]
  by_cases h5 : r^[5] x.val = x.val
  · have hc := card_vertex_darts_normal h x h5
    rw [hc]
    exact ⟨⟨fun _ => h5, fun _ => rfl⟩, ⟨fun h510 => by omega, fun hne => absurd h5 hne⟩⟩
  · have hc := card_vertex_darts_center h x h5
    rw [hc]
    exact ⟨⟨fun h105 => by omega, fun heq => absurd heq h5⟩, ⟨fun _ => h5, fun _ => rfl⟩⟩

open scoped Classical in
private theorem five_cycle_independent_bound (P : Fin 5 → Prop) [DecidablePred P]
    (hno : ∀ i : Fin 5, ¬ (P i ∧ P (i + 1))) :
    2 * #{i : Fin 5 | P i} ≤ 5 := by
  have h1 : ∀ i : Fin 5, (if P i then 1 else 0) + (if P (i + 1) then 1 else 0) ≤ 1 := by
    intro i
    by_cases hi : P i <;> by_cases hi1 : P (i + 1)
    · exact absurd ⟨hi, hi1⟩ (hno i)
    · simp [hi, hi1]
    · simp [hi, hi1]
    · simp [hi, hi1]
  have hsum : ∑ i : Fin 5, ((if P i then 1 else 0) + (if P (i + 1) then 1 else 0)) ≤
      ∑ _i : Fin 5, 1 := Finset.sum_le_sum fun i _ => h1 i
  have hshift : ∑ i : Fin 5, (if P (i + 1) then 1 else 0) =
      ∑ i : Fin 5, (if P i then 1 else 0) := by
    refine Fintype.sum_equiv (Equiv.addRight (1 : Fin 5)) _ _ fun i => rfl
  rw [Finset.sum_add_distrib, hshift, ← two_mul, Finset.sum_const, card_fin, smul_eq_mul,
    mul_one] at hsum
  have hcard : ∑ i : Fin 5, (if P i then 1 else 0) = #{i : Fin 5 | P i} := by
    rw [Finset.sum_boole]
    simp
  rwa [hcard] at hsum

open scoped Classical in
private theorem normal_link_center_bound (h : SimplicialPositiveCurvatureOrbit r s x₀)
    (x : dartOrbit r s x₀) (h5 : r^[5] x.val = x.val) :
    2 * #{u ∈ (orbitTriangulation h).vertices |
      ({orbitVertexMk r s x₀ x, u} : Finset _) ∈ (orbitTriangulation h).edges ∧
      #{t ∈ (orbitTriangulation h).triangles | u ∈ t} = 10} ≤ 5 := by
  let K := orbitTriangulation h
  let w := orbitVertexMk r s x₀ x
  let P : Fin 5 → Prop := fun i => r^[5] (s (r^[i.val] x.val)) ≠ s (r^[i.val] x.val)
  have hno : ∀ i : Fin 5, ¬ (P i ∧ P (i + 1)) := by
    intro i ⟨hi, hi1⟩
    let z : D := r^[i.val] x.val
    have hstep : r^[((i + 1 : Fin 5).val)] x.val = r z := by
      have hmod : (i + 1 : Fin 5).val = (i.val + 1) % 5 := Fin.val_add i 1
      rw [hmod, ← r_iter_mod_five h5 (i.val + 1), Function.iterate_succ_apply']
    have hz1 : r^[5] (s z) ≠ s z := hi
    have hz2 : r^[5] (s (r z)) ≠ s (r z) := by rwa [← hstep]
    rcases h.no_adjacent_centers (r^[9] (s z)) with hleft | hright
    · exact hz1 ((sameVertex_normal_iff h (sameVertex_symm h ⟨9, rfl⟩)).1 hleft)
    · rw [s_l_s h z] at hright
      exact hz2 ((sameVertex_normal_iff h (sameVertex_symm h ⟨1, rfl⟩)).1 hright)
  have hcard_eq :
      #{u ∈ K.vertices | ({w, u} : Finset _) ∈ K.edges ∧ #{t ∈ K.triangles | u ∈ t} = 10} =
        #{i : Fin 5 | P i} := by
    symm
    refine Finset.card_bij (fun i _ => orbitVertexMk r s x₀ (orbS (orbR^[i.val] x))) ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      have hv_eq : orbitVertexMk r s x₀ (orbR^[i.val] x) = w :=
        (orbitVertexMk_eq_iff h _ _).2 (sameVertex_symm h ⟨i.val, (orbR_iter_val x i.val).symm⟩)
      refine ⟨?_, ?_, ?_⟩
      · rw [orbitTriangulation_vertices_eq h]
        exact mem_image_of_mem _ (mem_orbitUniv h _)
      · rw [orbitTriangulation_edges_eq h]
        refine mem_image.2 ⟨orbR^[i.val] x, mem_orbitUniv h _, ?_⟩
        unfold orbEdge
        rw [hv_eq]
      · rw [(deg_iff_normal h (orbS (orbR^[i.val] x))).2]
        change r^[5] (s (orbR^[i.val] x).val) ≠ s (orbR^[i.val] x).val
        rw [orbR_iter_val]
        exact hi
    · intro i _ j _ hij
      have hvi : orbitVertexMk r s x₀ (orbR^[i.val] x) = orbitVertexMk r s x₀ (orbR^[j.val] x) := by
        have h1 := (orbitVertexMk_eq_iff h (orbR^[i.val] x) x).2
          (sameVertex_symm h ⟨i.val, (orbR_iter_val x i.val).symm⟩)
        have h2 := (orbitVertexMk_eq_iff h (orbR^[j.val] x) x).2
          (sameVertex_symm h ⟨j.val, (orbR_iter_val x j.val).symm⟩)
        exact h1.trans h2.symm
      have heq_dart : orbR^[j.val] x = orbR^[i.val] x := orb_simple h hvi hij
      have hval : r^[j.val] x.val = r^[i.val] x.val := by
        rw [← orbR_iter_val x j.val, ← orbR_iter_val x i.val]
        exact congrArg Subtype.val heq_dart
      apply Fin.ext
      rcases le_total i.val j.val with hle | hle
      · have hd := r_iter_cancel h hle hval.symm
        have h0 := r_iter_eq_self_of_lt_five h x.property h5 (by omega) hd
        omega
      · have hd := r_iter_cancel h hle hval
        have h0 := r_iter_eq_self_of_lt_five h x.property h5 (by omega) hd
        omega
    · intro u hu
      simp only [mem_filter] at hu
      obtain ⟨_, hedge, hdeg⟩ := hu
      rw [orbitTriangulation_edges_eq h] at hedge
      obtain ⟨y, _, hyedge⟩ := mem_image.1 hedge
      have hw_mem : w ∈ orbEdge y := by rw [hyedge]; simp
      have hu_mem : u ∈ orbEdge y := by rw [hyedge]; simp
      have hwu : w ≠ u := by
        intro hEq
        rw [hEq] at hyedge
        have hcard2 : #(orbEdge y) = 2 := card_pair (orbV_ne_s h y)
        rw [hyedge, pair_eq_singleton, card_singleton] at hcard2
        omega
      have hex_dart : ∃ z : dartOrbit r s x₀,
          orbitVertexMk r s x₀ z = w ∧ orbitVertexMk r s x₀ (orbS z) = u := by
        unfold orbEdge at hw_mem hu_mem
        simp only [mem_insert, mem_singleton] at hw_mem hu_mem
        rcases hw_mem with h1 | h2
        · rcases hu_mem with h3 | h4
          · exact absurd (h1.trans h3.symm) hwu
          · exact ⟨y, h1.symm, h4.symm⟩
        · rcases hu_mem with h3 | h4
          · exact ⟨orbS y, h2.symm, by rw [orbS_invol h]; exact h3.symm⟩
          · exact absurd (h2.trans h4.symm) hwu
      obtain ⟨z, hzw, hszu⟩ := hex_dart
      obtain ⟨n, hn⟩ := sameVertex_symm h ((orbitVertexMk_eq_iff h z x).1 hzw)
      let i : Fin 5 := ⟨n % 5, Nat.mod_lt n (by decide)⟩
      have hzi : orbR^[i.val] x = z := by
        apply Subtype.ext
        rw [orbR_iter_val, ← r_iter_mod_five h5 n, hn]
      refine ⟨i, mem_filter.2 ⟨mem_univ i, ?_⟩, ?_⟩
      · have hdeg_z : #{t ∈ K.triangles | orbitVertexMk r s x₀ (orbS z) ∈ t} = 10 := by
          rwa [hszu]
        have hne : r^[5] (orbS z).val ≠ (orbS z).val := (deg_iff_normal h (orbS z)).2.1 hdeg_z
        change r^[5] (s (r^[i.val] x.val)) ≠ s (r^[i.val] x.val)
        rw [← orbR_iter_val x i.val, hzi]
        exact hne
      · rw [hzi, hszu]
  change 2 * #{u ∈ K.vertices | ({w, u} : Finset _) ∈ K.edges ∧ #{t ∈ K.triangles | u ∈ t} = 10} ≤ 5
  rw [hcard_eq]
  exact five_cycle_independent_bound P hno

open scoped Classical in
noncomputable def orbitDartFinset (h : SimplicialPositiveCurvatureOrbit r s x₀) : Finset D :=
  (positive_curvature_triangulation_finite_orbit r s h.rotate_ten h.edge_involution
    h.triangle h.no_adjacent_centers x₀).toFinset

open scoped Classical in
noncomputable def orbitVerticesDeg5 (h : SimplicialPositiveCurvatureOrbit r s x₀) :
    Finset (OrbitVertex r s x₀) :=
  (orbitTriangulation h).vertices.filter fun v =>
    #{t ∈ (orbitTriangulation h).triangles | v ∈ t} = 5

open scoped Classical in
noncomputable def orbitVerticesDeg10 (h : SimplicialPositiveCurvatureOrbit r s x₀) :
    Finset (OrbitVertex r s x₀) :=
  (orbitTriangulation h).vertices.filter fun v =>
    #{t ∈ (orbitTriangulation h).triangles | v ∈ t} = 10

open scoped Classical in
theorem orbitTriangulation_orbit_counts (h : SimplicialPositiveCurvatureOrbit r s x₀) :
    2 * #(orbitTriangulation h).edges = #(orbitDartFinset h) ∧
    3 * #(orbitTriangulation h).triangles = #(orbitDartFinset h) ∧
    (∀ x : dartOrbit r s x₀,
      (#{t ∈ (orbitTriangulation h).triangles | orbitVertexMk r s x₀ x ∈ t} = 5 ↔
        r^[5] x.val = x.val) ∧
      (#{t ∈ (orbitTriangulation h).triangles | orbitVertexMk r s x₀ x ∈ t} = 10 ↔
        r^[5] x.val ≠ x.val)) := by
  have hcardO : #(orbitUniv h) = #(orbitDartFinset h) := by
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x _
      exact (Set.Finite.mem_toFinset _).2 x.property
    · intro x _ y _ hxy
      exact Subtype.ext hxy
    · intro d hd
      exact ⟨⟨d, (Set.Finite.mem_toFinset _).1 hd⟩, mem_orbitUniv h _, rfl⟩
  refine ⟨?_, ?_, fun x => deg_iff_normal h x⟩
  · rw [← hcardO]
    exact card_darts_eq_two_mul_edges h
  · rw [← hcardO]
    exact card_darts_eq_three_mul_triangles h

open scoped Classical in
theorem simplicial_positive_curvature_orbit_regge_deficit_pos
    (h : SimplicialPositiveCurvatureOrbit r s x₀) :
    Set.Finite (dartOrbit r s x₀) ∧
    (∀ v ∈ (orbitTriangulation h).vertices,
      #{t ∈ (orbitTriangulation h).triangles | v ∈ t} = 5 ∨
      #{t ∈ (orbitTriangulation h).triangles | v ∈ t} = 10) ∧
    (∀ e ∈ (orbitTriangulation h).edges, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
      #{t ∈ (orbitTriangulation h).triangles | u ∈ t} = 5 ∨
      #{t ∈ (orbitTriangulation h).triangles | v ∈ t} = 5) ∧
    (∀ w ∈ orbitVerticesDeg5 h,
      2 * #{u ∈ (orbitTriangulation h).vertices |
        ({w, u} : Finset _) ∈ (orbitTriangulation h).edges ∧
        #{t ∈ (orbitTriangulation h).triangles | u ∈ t} = 10} ≤ 5) ∧
    5 * #(orbitVerticesDeg10 h) ≤ #(orbitVerticesDeg5 h) ∧
    6 * (orbitTriangulation h).eulerChar =
      (#(orbitVerticesDeg5 h) : ℤ) - 4 * (#(orbitVerticesDeg10 h) : ℤ) ∧
    1 ≤ (orbitTriangulation h).eulerChar ∧
    (∀ l : ReggeSurface.EdgeLengths (orbitTriangulation h),
      ReggeSurface.totalDeficit l = 2 * Real.pi * (orbitTriangulation h).eulerChar ∧
      2 * Real.pi ≤ ReggeSurface.totalDeficit l) := by
  change
    let K := orbitTriangulation h
    let V₅ := K.vertices.filter fun v => #{t ∈ K.triangles | v ∈ t} = 5
    let V₁₀ := K.vertices.filter fun v => #{t ∈ K.triangles | v ∈ t} = 10
    Set.Finite (dartOrbit r s x₀) ∧
    (∀ v ∈ K.vertices, #{t ∈ K.triangles | v ∈ t} = 5 ∨ #{t ∈ K.triangles | v ∈ t} = 10) ∧
    (∀ e ∈ K.edges, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
      #{t ∈ K.triangles | u ∈ t} = 5 ∨ #{t ∈ K.triangles | v ∈ t} = 5) ∧
    (∀ w ∈ V₅, 2 * #{u ∈ K.vertices | ({w, u} : Finset _) ∈ K.edges ∧
      #{t ∈ K.triangles | u ∈ t} = 10} ≤ 5) ∧
    5 * #V₁₀ ≤ #V₅ ∧
    6 * K.eulerChar = (#V₅ : ℤ) - 4 * (#V₁₀ : ℤ) ∧
    1 ≤ K.eulerChar ∧
    (∀ l : ReggeSurface.EdgeLengths K,
      ReggeSurface.totalDeficit l = 2 * Real.pi * K.eulerChar ∧
      2 * Real.pi ≤ ReggeSurface.totalDeficit l)
  dsimp only
  let K := orbitTriangulation h
  let V₅ := K.vertices.filter fun v => #{t ∈ K.triangles | v ∈ t} = 5
  let V₁₀ := K.vertices.filter fun v => #{t ∈ K.triangles | v ∈ t} = 10
  have hfin : Set.Finite (dartOrbit r s x₀) := finite_of_simplicial h
  have hdeg : ∀ v ∈ K.vertices,
      #{t ∈ K.triangles | v ∈ t} = 5 ∨ #{t ∈ K.triangles | v ∈ t} = 10 := by
    intro v hv
    rw [orbitTriangulation_vertices_eq h] at hv
    obtain ⟨x, _, rfl⟩ := mem_image.1 hv
    by_cases h5 : r^[5] x.val = x.val
    · exact Or.inl ((deg_iff_normal h x).1.2 h5)
    · exact Or.inr ((deg_iff_normal h x).2.2 h5)
  have hno_adj_ten : ∀ e ∈ K.edges, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
      #{t ∈ K.triangles | u ∈ t} = 5 ∨ #{t ∈ K.triangles | v ∈ t} = 5 := by
    intro e he u hu v hv huv
    rw [orbitTriangulation_edges_eq h] at he
    obtain ⟨x, _, rfl⟩ := mem_image.1 he
    unfold orbEdge at hu hv
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · rcases h.no_adjacent_centers x.val with h1 | h2
      · exact Or.inl ((deg_iff_normal h x).1.2 h1)
      · exact Or.inr ((deg_iff_normal h (orbS x)).1.2 h2)
    · rcases h.no_adjacent_centers x.val with h1 | h2
      · exact Or.inr ((deg_iff_normal h x).1.2 h1)
      · exact Or.inl ((deg_iff_normal h (orbS x)).1.2 h2)
    · exact absurd rfl huv
  have hlink : ∀ w ∈ V₅, 2 * #{u ∈ K.vertices | ({w, u} : Finset _) ∈ K.edges ∧
      #{t ∈ K.triangles | u ∈ t} = 10} ≤ 5 := by
    intro w hw
    obtain ⟨hwK, hwdeg⟩ := mem_filter.1 hw
    rw [orbitTriangulation_vertices_eq h] at hwK
    obtain ⟨x, _, rfl⟩ := mem_image.1 hwK
    have h5 : r^[5] x.val = x.val := (deg_iff_normal h x).1.1 hwdeg
    exact normal_link_center_bound h x h5
  have hpart_disj : Disjoint V₅ V₁₀ := by
    rw [Finset.disjoint_filter]
    intro v _ h5 h10
    omega
  have hpart_union : V₅ ∪ V₁₀ = K.vertices := by
    ext v
    simp only [V₅, V₁₀, mem_union, mem_filter]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      rcases hdeg v hv with h5 | h10
      · exact Or.inl ⟨hv, h5⟩
      · exact Or.inr ⟨hv, h10⟩
  have hV_split : #K.vertices = #V₅ + #V₁₀ := by
    rw [← hpart_union, Finset.card_union_of_disjoint hpart_disj]
  have hA_sum : #(orbitUniv h) = 5 * #V₅ + 10 * #V₁₀ := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := orbitVertexMk r s x₀) (s := orbitUniv h)
      (t := K.vertices)
      (fun x hx => by rw [orbitTriangulation_vertices_eq h]; exact mem_image_of_mem _ hx)
    rw [hfib, ← hpart_union, Finset.sum_union hpart_disj]
    have hs5 : ∑ v ∈ V₅, #((orbitUniv h).filter fun y => orbitVertexMk r s x₀ y = v) =
        5 * #V₅ := by
      have hconst : ∀ v ∈ V₅,
          #((orbitUniv h).filter fun y => orbitVertexMk r s x₀ y = v) = 5 := by
        intro v hv
        obtain ⟨hvK, hvdeg⟩ := mem_filter.1 hv
        rw [orbitTriangulation_vertices_eq h] at hvK
        obtain ⟨x, _, rfl⟩ := mem_image.1 hvK
        rw [← card_incident_triangles_eq_card_vertex_darts h x]
        exact hvdeg
      rw [sum_congr rfl hconst, sum_const, smul_eq_mul, mul_comm]
    have hs10 : ∑ v ∈ V₁₀, #((orbitUniv h).filter fun y => orbitVertexMk r s x₀ y = v) =
        10 * #V₁₀ := by
      have hconst : ∀ v ∈ V₁₀,
          #((orbitUniv h).filter fun y => orbitVertexMk r s x₀ y = v) = 10 := by
        intro v hv
        obtain ⟨hvK, hvdeg⟩ := mem_filter.1 hv
        rw [orbitTriangulation_vertices_eq h] at hvK
        obtain ⟨x, _, rfl⟩ := mem_image.1 hvK
        rw [← card_incident_triangles_eq_card_vertex_darts h x]
        exact hvdeg
      rw [sum_congr rfl hconst, sum_const, smul_eq_mul, mul_comm]
    rw [hs5, hs10]
  have hB_card : 5 * #V₁₀ ≤ #V₅ := by
    let B : Finset (dartOrbit r s x₀) := (orbitUniv h).filter fun y => r^[5] y.val ≠ y.val
    let B' : Finset (dartOrbit r s x₀) :=
      (orbitUniv h).filter fun y => r^[5] y.val = y.val ∧ r^[5] (orbS y).val ≠ (orbS y).val
    have hBB' : #B = #B' := by
      refine Finset.card_bij (fun y _ => orbS y) ?_ ?_ ?_
      · intro y hy
        simp only [B, B', mem_filter, mem_orbitUniv h, true_and] at hy ⊢
        refine ⟨(h.no_adjacent_centers y.val).resolve_left hy, ?_⟩
        rw [orbS_invol h]
        exact hy
      · intro y₁ _ y₂ _ heq
        have := congrArg orbS heq
        rwa [orbS_invol h, orbS_invol h] at this
      · intro y hy
        simp only [B, B', mem_filter, mem_orbitUniv h, true_and] at hy ⊢
        exact ⟨orbS y, hy.2, orbS_invol h y⟩
    have hB_eq : #B = 10 * #V₁₀ := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := orbitVertexMk r s x₀) (s := B)
        (t := V₁₀) fun y hy => by
          simp only [B, mem_coe, mem_filter, mem_orbitUniv h, true_and] at hy
          refine mem_filter.2 ⟨?_, (deg_iff_normal h y).2.2 hy⟩
          rw [orbitTriangulation_vertices_eq h]
          exact mem_image_of_mem _ (mem_orbitUniv h y)
      have hconst : ∀ v ∈ V₁₀, #(B.filter fun y => orbitVertexMk r s x₀ y = v) = 10 := by
        intro v hv
        obtain ⟨hvK, hvdeg⟩ := mem_filter.1 hv
        rw [orbitTriangulation_vertices_eq h] at hvK
        obtain ⟨x, _, rfl⟩ := mem_image.1 hvK
        have hx10 : r^[5] x.val ≠ x.val := (deg_iff_normal h x).2.1 hvdeg
        have hfeq : B.filter (fun y => orbitVertexMk r s x₀ y = orbitVertexMk r s x₀ x) =
            (orbitUniv h).filter (fun y => orbitVertexMk r s x₀ y = orbitVertexMk r s x₀ x) := by
          ext y
          simp only [B, mem_filter, mem_orbitUniv h, true_and]
          constructor
          · exact fun hy => hy.2
          · intro hy
            refine ⟨?_, hy⟩
            have hsame := (orbitVertexMk_eq_iff h y x).1 hy
            intro h5y
            exact hx10 ((sameVertex_normal_iff h hsame).1 h5y)
        rw [hfeq, card_vertex_darts_center h x hx10]
      rw [hfib, sum_congr rfl hconst, sum_const, smul_eq_mul, mul_comm]
    have hB'_le : #B' ≤ 2 * #V₅ := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := orbitVertexMk r s x₀) (s := B')
        (t := V₅) fun y hy => by
          simp only [B', mem_coe, mem_filter, mem_orbitUniv h, true_and] at hy
          refine mem_filter.2 ⟨?_, (deg_iff_normal h y).1.2 hy.1⟩
          rw [orbitTriangulation_vertices_eq h]
          exact mem_image_of_mem _ (mem_orbitUniv h y)
      have hle2 : ∀ w ∈ V₅, #(B'.filter fun y => orbitVertexMk r s x₀ y = w) ≤ 2 := by
        intro w hw
        have hw5 := hlink w hw
        have hcard_le : #(B'.filter fun y => orbitVertexMk r s x₀ y = w) ≤
            #{u ∈ K.vertices |
              ({w, u} : Finset _) ∈ K.edges ∧ #{t ∈ K.triangles | u ∈ t} = 10} := by
          refine Finset.card_le_card_of_injOn (fun y => orbitVertexMk r s x₀ (orbS y)) ?_ ?_
          · intro y hy
            simp only [B', mem_coe, mem_filter, mem_orbitUniv h, true_and] at hy ⊢
            obtain ⟨⟨_, hsy10⟩, hyw⟩ := hy
            refine ⟨?_, ?_, (deg_iff_normal h (orbS y)).2.2 hsy10⟩
            · rw [orbitTriangulation_vertices_eq h]
              exact mem_image_of_mem _ (mem_orbitUniv h _)
            · rw [orbitTriangulation_edges_eq h]
              refine mem_image.2 ⟨y, mem_orbitUniv h y, ?_⟩
              unfold orbEdge
              rw [hyw]
          · intro y₁ hy₁ y₂ hy₂ heq
            simp only [mem_coe, mem_filter] at hy₁ hy₂
            exact (orb_simple h (hy₁.2.trans hy₂.2.symm) heq).symm
        omega
      calc #B' = ∑ w ∈ V₅, #(B'.filter fun y => orbitVertexMk r s x₀ y = w) := hfib
        _ ≤ ∑ _w ∈ V₅, 2 := Finset.sum_le_sum hle2
        _ = 2 * #V₅ := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  have h2E : 2 * #K.edges = 5 * #V₅ + 10 * #V₁₀ := by
    rw [card_darts_eq_two_mul_edges h, hA_sum]
  have h3F : 3 * #K.triangles = 5 * #V₅ + 10 * #V₁₀ := by
    rw [card_darts_eq_three_mul_triangles h, hA_sum]
  have h6chi : 6 * K.eulerChar = (#V₅ : ℤ) - 4 * (#V₁₀ : ℤ) := by
    unfold ReggeSurface.ClosedTriangulation.eulerChar
    omega
  have hV_pos : 1 ≤ #K.vertices := by
    have hmem : orbitVertexMk r s x₀ ⟨x₀, mem_orbit_self⟩ ∈ K.vertices := by
      rw [orbitTriangulation_vertices_eq h]
      exact mem_image_of_mem _ (mem_orbitUniv h _)
    exact Finset.card_pos.2 ⟨_, hmem⟩
  have hchi_pos : 1 ≤ K.eulerChar := by
    omega
  refine ⟨hfin, hdeg, hno_adj_ten, hlink, hB_card, h6chi, hchi_pos, ?_⟩
  intro l
  have hgb : ReggeSurface.totalDeficit l = 2 * Real.pi * K.eulerChar :=
    ReggeSurface.regge_gauss_bonnet l
  have hchiR : (1 : ℝ) ≤ (K.eulerChar : ℝ) := by exact_mod_cast hchi_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  exact ⟨hgb, by nlinarith⟩

end OrbitStructure

section IcosahedronWitness

def icoR (d : Fin 60) : Fin 60 :=
  ⟨(d.val / 5) * 5 + (d.val % 5 + 1) % 5, by have := d.isLt; omega⟩

def icoS (d : Fin 60) : Fin 60 :=
  let v := d.val / 5
  let j := d.val % 5
  if hv0 : v = 0 then
    ⟨(1 + (5 - j) % 5) * 5, by have := d.isLt; omega⟩
  else if hv5 : v ≤ 5 then
    let k := v - 1
    if j = 0 then ⟨(5 - k) % 5, by have := d.isLt; omega⟩
    else if j = 1 then ⟨(1 + (k + 1) % 5) * 5 + 4, by have := d.isLt; omega⟩
    else if j = 2 then ⟨(6 + k) * 5, by have := d.isLt; omega⟩
    else if j = 3 then ⟨(6 + (k + 4) % 5) * 5 + 1, by have := d.isLt; omega⟩
    else ⟨(1 + (k + 4) % 5) * 5 + 1, by have := d.isLt; omega⟩
  else if hv10 : v ≤ 10 then
    let k := v - 6
    if j = 0 then ⟨(1 + k) * 5 + 2, by have := d.isLt; omega⟩
    else if j = 1 then ⟨(1 + (k + 1) % 5) * 5 + 3, by have := d.isLt; omega⟩
    else if j = 2 then ⟨(6 + (k + 1) % 5) * 5 + 4, by have := d.isLt; omega⟩
    else if j = 3 then ⟨55 + k, by have := d.isLt; omega⟩
    else ⟨(6 + (k + 4) % 5) * 5 + 2, by have := d.isLt; omega⟩
  else
    ⟨(6 + j) * 5 + 3, by have := d.isLt; omega⟩

private theorem icoR_five (x : Fin 60) : icoR^[5] x = x := by
  revert x; decide

private theorem icoR_ten (x : Fin 60) : icoR^[10] x = x := by
  revert x; decide

private theorem icoS_invol : Function.Involutive icoS := by
  intro x; revert x; decide

private theorem ico_tri (x : Fin 60) : (icoR ∘ icoS)^[3] x = x := by
  revert x; decide

private theorem ico_sameVertex_iff (x y : Fin 60) :
    SameVertex icoR x y ↔ x.val / 5 = y.val / 5 := by
  have hdiv : ∀ n : ℕ, ∀ z : Fin 60, (icoR^[n] z).val / 5 = z.val / 5 := by
    intro n
    induction n with
    | zero => intro z; rfl
    | succ k ih =>
      intro z
      rw [Function.iterate_succ_apply']
      have h1 : (icoR (icoR^[k] z)).val / 5 = (icoR^[k] z).val / 5 := by
        unfold icoR
        dsimp
        omega
      exact h1.trans (ih z)
  constructor
  · rintro ⟨n, rfl⟩
    exact (hdiv n x).symm
  · intro hq
    have hstep : ∀ z : Fin 60, ∀ m : ℕ,
        (icoR^[m] z).val = (z.val / 5) * 5 + (z.val % 5 + m) % 5 := by
      have hvalR : ∀ w : Fin 60, (icoR w).val = (w.val / 5) * 5 + (w.val % 5 + 1) % 5 :=
        fun _ => rfl
      intro z m
      induction m with
      | zero =>
        simp only [Function.iterate_zero, id_eq, Nat.add_zero]
        omega
      | succ k ih =>
        rw [Function.iterate_succ_apply', hvalR, ih]
        have hlt : (z.val % 5 + k) % 5 < 5 := Nat.mod_lt _ (by decide)
        have hq' : ((z.val / 5) * 5 + (z.val % 5 + k) % 5) / 5 = z.val / 5 := by omega
        have hr' : ((z.val / 5) * 5 + (z.val % 5 + k) % 5) % 5 = (z.val % 5 + k) % 5 := by omega
        rw [hq', hr']
        omega
    refine ⟨(y.val % 5 + 5 - x.val % 5) % 5, ?_⟩
    apply Fin.ext
    rw [hstep x]
    omega

private theorem ico_no_loops_all : ∀ x : Fin 60, x.val / 5 ≠ (icoS x).val / 5 := by
  decide

private theorem ico_simple_all :
    ∀ x : Fin 60, ∀ j : Fin 5,
      (icoS x).val / 5 = (icoS (icoR^[j.val] x)).val / 5 → j.val = 0 := by
  decide

private theorem ico_orbit_univ (d : Fin 60) : d ∈ dartOrbit icoR icoS (0 : Fin 60) := by
  have hreach_same : ∀ x y : Fin 60, x ∈ dartOrbit icoR icoS 0 →
      x.val / 5 = y.val / 5 → y ∈ dartOrbit icoR icoS 0 := by
    intro x y hx hq
    exact mem_orbit_of_sameVertex hx ((ico_sameVertex_iff x y).2 hq)
  have h0 : (0 : Fin 60) ∈ dartOrbit icoR icoS 0 := mem_orbit_self
  have hnorth : ∀ j : Fin 5, (⟨j.val, by have := j.isLt; omega⟩ : Fin 60) ∈
      dartOrbit icoR icoS 0 := by
    intro j
    exact hreach_same 0 ⟨j.val, by have := j.isLt; omega⟩ h0
      (by have := j.isLt; simp; omega)
  have hupper_eq : ∀ k : Fin 5,
      icoS ⟨(5 - k.val) % 5, by omega⟩ =
        ⟨(1 + k.val) * 5, by have := k.isLt; omega⟩ := by
    decide
  have hupper : ∀ k : Fin 5, (⟨(1 + k.val) * 5, by have := k.isLt; omega⟩ : Fin 60) ∈
      dartOrbit icoR icoS 0 := by
    intro k
    let j : Fin 5 := ⟨(5 - k.val) % 5, Nat.mod_lt _ (by decide)⟩
    have hs := mem_orbit_s (hnorth j)
    have heq : icoS ⟨j.val, by have := j.isLt; omega⟩ =
        ⟨(1 + k.val) * 5, by have := k.isLt; omega⟩ := hupper_eq k
    rwa [heq] at hs
  have hlower_eq : ∀ k : Fin 5,
      icoS ⟨(1 + k.val) * 5 + 2, by have := k.isLt; omega⟩ =
        ⟨(6 + k.val) * 5, by have := k.isLt; omega⟩ := by
    decide
  have hlower : ∀ k : Fin 5, (⟨(6 + k.val) * 5, by have := k.isLt; omega⟩ : Fin 60) ∈
      dartOrbit icoR icoS 0 := by
    intro k
    have hu2 : (⟨(1 + k.val) * 5 + 2, by have := k.isLt; omega⟩ : Fin 60) ∈
        dartOrbit icoR icoS 0 :=
      hreach_same _ _ (hupper k) (by have := k.isLt; dsimp; omega)
    have hs := mem_orbit_s hu2
    have heq : icoS ⟨(1 + k.val) * 5 + 2, by have := k.isLt; omega⟩ =
        ⟨(6 + k.val) * 5, by have := k.isLt; omega⟩ := hlower_eq k
    rwa [heq] at hs
  have hsouth : (⟨55, by decide⟩ : Fin 60) ∈ dartOrbit icoR icoS 0 := by
    have hl3 : (⟨33, by decide⟩ : Fin 60) ∈ dartOrbit icoR icoS 0 :=
      hreach_same _ _ (hlower 0) (by decide)
    have hs := mem_orbit_s hl3
    have heq : icoS ⟨33, by decide⟩ = ⟨55, by decide⟩ := by decide
    rwa [heq] at hs
  have hd := d.isLt
  by_cases hv0 : d.val / 5 = 0
  · exact hreach_same 0 d h0 hv0.symm
  · by_cases hv5 : d.val / 5 ≤ 5
    · let k : Fin 5 := ⟨d.val / 5 - 1, by omega⟩
      exact hreach_same ⟨(1 + k.val) * 5, by have := k.isLt; omega⟩ d (hupper k)
        (by dsimp [k]; omega)
    · by_cases hv10 : d.val / 5 ≤ 10
      · let k : Fin 5 := ⟨d.val / 5 - 6, by omega⟩
        exact hreach_same ⟨(6 + k.val) * 5, by have := k.isLt; omega⟩ d (hlower k)
          (by dsimp [k]; omega)
      · exact hreach_same ⟨55, by decide⟩ d hsouth (by dsimp; omega)

theorem icosahedron_simplicial_orbit :
    SimplicialPositiveCurvatureOrbit icoR icoS (0 : Fin 60) where
  rotate_ten := icoR_ten
  edge_involution := icoS_invol
  triangle := ico_tri
  no_adjacent_centers := fun x => Or.inl (icoR_five x)
  no_loops := fun x _ hloop =>
    ico_no_loops_all x ((ico_sameVertex_iff x (icoS x)).1 hloop)
  simple_edges := fun x _ y _ hxy hsxy => by
    obtain ⟨n, hn⟩ := hxy
    let j : Fin 5 := ⟨n % 5, Nat.mod_lt n (by decide)⟩
    have hj_eq : icoR^[j.val] x = y := by
      rw [← r_iter_mod_five (icoR_five x) n]
      exact hn
    have hq : (icoS x).val / 5 = (icoS (icoR^[j.val] x)).val / 5 := by
      rw [hj_eq]
      exact (ico_sameVertex_iff (icoS x) (icoS y)).1 hsxy
    have hj0 : j.val = 0 := ico_simple_all x j hq
    rw [← hj_eq, hj0]
    rfl

end IcosahedronWitness

section CappedAntiprismWitness

/-- Turning about a corner. `0–9`: north cap, `10–59`: upper ring, `60–109`: lower ring,
`110–119`: south cap. -/
def capR (d : Fin 120) : Fin 120 :=
  if h : d.val < 10 then ⟨(d.val + 1) % 10, by omega⟩
  else if h' : d.val < 110 then ⟨(d.val / 5) * 5 + (d.val % 5 + 1) % 5, by omega⟩
  else ⟨110 + (d.val - 110 + 1) % 10, by omega⟩

/-- The same gluing as for the icosahedron, with rings of ten corners instead of five. -/
def capS (d : Fin 120) : Fin 120 :=
  let j := d.val % 5
  if hN : d.val < 10 then ⟨10 + 5 * ((10 - d.val) % 10), by omega⟩
  else if hU : d.val < 60 then
    let k := d.val / 5 - 2
    if j = 0 then ⟨(10 - k) % 10, by omega⟩
    else if j = 1 then ⟨10 + 5 * ((k + 1) % 10) + 4, by omega⟩
    else if j = 2 then ⟨60 + 5 * (k % 10), by omega⟩
    else if j = 3 then ⟨60 + 5 * ((k + 9) % 10) + 1, by omega⟩
    else ⟨10 + 5 * ((k + 9) % 10) + 1, by omega⟩
  else if hL : d.val < 110 then
    let k := d.val / 5 - 12
    if j = 0 then ⟨10 + 5 * (k % 10) + 2, by omega⟩
    else if j = 1 then ⟨10 + 5 * ((k + 1) % 10) + 3, by omega⟩
    else if j = 2 then ⟨60 + 5 * ((k + 1) % 10) + 4, by omega⟩
    else if j = 3 then ⟨110 + k % 10, by omega⟩
    else ⟨60 + 5 * ((k + 9) % 10) + 2, by omega⟩
  else ⟨60 + 5 * (d.val - 110) + 3, by omega⟩

private theorem capR_ten : ∀ x : Fin 120, capR^[10] x = x := by decide +kernel

private theorem cap_sameVertex_iff (x y : Fin 120) :
    SameVertex capR x y ↔ ∃ j : Fin 10, capR^[j.val] x = y := by
  constructor
  · rintro ⟨n, hn⟩
    have h10 : capR^[10] = id := funext capR_ten
    have hmod : capR^[n] x = capR^[n % 10] x := by
      conv_lhs => rw [← Nat.mod_add_div n 10]
      rw [Function.iterate_add_apply, Function.iterate_mul, h10, Function.iterate_id]
      rfl
    exact ⟨⟨n % 10, Nat.mod_lt n (by norm_num)⟩, hmod.symm.trans hn⟩
  · rintro ⟨j, hj⟩
    exact ⟨j.val, hj⟩

/-- The corner at which a half-edge starts. -/
private def capV (d : Fin 120) : ℕ :=
  if d.val < 10 then 0 else if d.val < 110 then d.val / 5 - 1 else 21

private theorem capV_capR : ∀ x : Fin 120, capV (capR x) = capV x := by decide +kernel

private theorem capV_of_sameVertex {x y : Fin 120} (h : SameVertex capR x y) : capV x = capV y := by
  obtain ⟨n, rfl⟩ := h
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', capV_capR, ih]

private theorem cap_no_loops_all : ∀ x : Fin 120, capV x ≠ capV (capS x) := by decide +kernel

private theorem cap_simple_all : ∀ x : Fin 120, ∀ j : Fin 10,
    capV (capS x) = capV (capS (capR^[j.val] x)) → capR^[j.val] x = x := by
  decide +kernel

/-- A half-edge with a smaller number, from which one step leads to `d`. -/
private def capPrev (d : Fin 120) : Fin 120 :=
  if d.val = 110 then 63
  else if 10 ≤ d.val ∧ d.val < 60 ∧ d.val % 5 = 0 then ⟨(10 - (d.val / 5 - 2)) % 10, by omega⟩
  else if 60 ≤ d.val ∧ d.val < 110 ∧ d.val % 5 = 0 then ⟨d.val - 48, by omega⟩
  else ⟨d.val - 1, by omega⟩

private theorem cap_step : ∀ d : Fin 120, d ≠ 0 →
    capPrev d < d ∧ (d = capR (capPrev d) ∨ d = capS (capPrev d)) := by
  decide +kernel

private theorem cap_orbit_univ (d : Fin 120) : d ∈ dartOrbit capR capS (0 : Fin 120) := by
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    by_cases h0 : d = 0
    · rw [h0]; exact mem_orbit_self
    · obtain ⟨he, h | h⟩ := cap_step d h0
      · rw [h]; exact mem_orbit_r (ih _ he)
      · rw [h]; exact mem_orbit_s (ih _ he)

/-- Two caps of ten triangles, joined by a band of twenty: two corners with ten triangles,
twenty with five. -/
theorem cappedAntiprism_simplicial_orbit :
    SimplicialPositiveCurvatureOrbit capR capS (0 : Fin 120) where
  rotate_ten := capR_ten
  edge_involution := by intro x; revert x; decide +kernel
  triangle := by decide +kernel
  no_adjacent_centers := by decide +kernel
  no_loops := fun x _ hloop => cap_no_loops_all x (capV_of_sameVertex hloop)
  simple_edges := fun x _ y _ hxy hsxy => by
    obtain ⟨j, hj⟩ := (cap_sameVertex_iff x y).1 hxy
    rw [← hj] at hsxy ⊢
    exact cap_simple_all x j (capV_of_sameVertex hsxy)

end CappedAntiprismWitness

section InfiniteHexPlane

def hexDx (k : Fin 6) : ℤ :=
  match k.val with
  | 0 => 1
  | 1 => 1
  | 2 => 0
  | 3 => -1
  | 4 => -1
  | _ => 0

def hexDy (k : Fin 6) : ℤ :=
  match k.val with
  | 0 => 0
  | 1 => -1
  | 2 => -1
  | 3 => 0
  | 4 => 1
  | _ => 1

def hexR (p : ℤ × ℤ × Fin 6) : ℤ × ℤ × Fin 6 :=
  (p.1, p.2.1, p.2.2 + 1)

def hexS (p : ℤ × ℤ × Fin 6) : ℤ × ℤ × Fin 6 :=
  (p.1 + hexDx p.2.2, p.2.1 + hexDy p.2.2, p.2.2 + 3)

private theorem hexR_six (p : ℤ × ℤ × Fin 6) : hexR^[6] p = p := by
  rcases p with ⟨a, b, k⟩
  have h6 : k + 1 + 1 + 1 + 1 + 1 + 1 = k := by revert k; decide
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, hexR, h6]

private theorem hexS_invol : Function.Involutive hexS := by
  have hx : ∀ k : Fin 6, hexDx k + hexDx (k + 3) = 0 := by decide
  have hy : ∀ k : Fin 6, hexDy k + hexDy (k + 3) = 0 := by decide
  have hk : ∀ k : Fin 6, k + 3 + 3 = k := by decide
  rintro ⟨a, b, k⟩
  simp only [hexS]
  refine Prod.ext (by linarith [hx k]) (Prod.ext (by linarith [hy k]) (hk k))

private theorem hex_tri (p : ℤ × ℤ × Fin 6) : (hexR ∘ hexS)^[3] p = p := by
  have hx : ∀ k : Fin 6, hexDx k + hexDx (k + 3 + 1) + hexDx (k + 3 + 1 + 3 + 1) = 0 := by decide
  have hy : ∀ k : Fin 6, hexDy k + hexDy (k + 3 + 1) + hexDy (k + 3 + 1 + 3 + 1) = 0 := by decide
  have hk : ∀ k : Fin 6, k + 3 + 1 + 3 + 1 + 3 + 1 = k := by decide
  rcases p with ⟨a, b, k⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, Function.comp_apply,
    hexR, hexS]
  refine Prod.ext (by linarith [hx k]) (Prod.ext (by linarith [hy k]) (hk k))

private theorem hex_sameVertex_iff (p q : ℤ × ℤ × Fin 6) :
    SameVertex hexR p q ↔ p.1 = q.1 ∧ p.2.1 = q.2.1 := by
  have hiter : ∀ n : ℕ, ∀ x : ℤ × ℤ × Fin 6,
      hexR^[n] x = (x.1, x.2.1, (fun k : Fin 6 => k + 1)^[n] x.2.2) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih x]
      rfl
  constructor
  · rintro ⟨n, rfl⟩
    rw [hiter n p]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    have hreach : ∀ kp kq : Fin 6, ∃ n : Fin 6, (fun k : Fin 6 => k + 1)^[n.val] kp = kq := by
      decide
    rcases p with ⟨a, b, kp⟩
    rcases q with ⟨c, d, kq⟩
    dsimp at h1 h2
    subst h1; subst h2
    obtain ⟨n, hn⟩ := hreach kp kq
    refine ⟨n.val, ?_⟩
    rw [hiter n.val (a, b, kp)]
    dsimp
    rw [hn]

private theorem hex_no_loops (p : ℤ × ℤ × Fin 6) : ¬ SameVertex hexR p (hexS p) := by
  have hne : ∀ k : Fin 6, hexDx k ≠ 0 ∨ hexDy k ≠ 0 := by decide
  rw [hex_sameVertex_iff]
  rcases p with ⟨a, b, k⟩
  simp only [hexS]
  rintro ⟨h1, h2⟩
  rcases hne k with hx | hy
  · exact hx (by omega)
  · exact hy (by omega)

private theorem hex_simple_edges (p q : ℤ × ℤ × Fin 6)
    (hpq : SameVertex hexR p q) (hspq : SameVertex hexR (hexS p) (hexS q)) : q = p := by
  have hinj : ∀ k₁ k₂ : Fin 6, hexDx k₁ = hexDx k₂ → hexDy k₁ = hexDy k₂ → k₁ = k₂ := by decide
  rw [hex_sameVertex_iff] at hpq hspq
  rcases p with ⟨a, b, kp⟩
  rcases q with ⟨c, d, kq⟩
  dsimp [hexS] at hpq hspq
  obtain ⟨rfl, rfl⟩ := hpq
  have hk : kq = kp := hinj kq kp (by omega) (by omega)
  rw [hk]

private theorem hex_orbit_infinite :
    Set.Infinite (dartOrbit hexR hexS ((0 : ℤ), (0 : ℤ), (0 : Fin 6))) := by
  let f : ℕ → ℤ × ℤ × Fin 6 := fun n => ((n : ℤ), (0 : ℤ), (0 : Fin 6))
  have hx0 : hexDx 0 = 1 := rfl
  have hy0 : hexDy 0 = 0 := rfl
  have hk0 : (0 : Fin 6) + 3 + 1 + 1 + 1 = 0 := by decide
  have hf_mem : ∀ n : ℕ, f n ∈ dartOrbit hexR hexS ((0 : ℤ), (0 : ℤ), (0 : Fin 6)) := by
    intro n
    induction n with
    | zero => exact mem_orbit_self
    | succ k ih =>
      have hs : hexS (f k) ∈ dartOrbit hexR hexS (0, 0, 0) := mem_orbit_s ih
      have hr3 : hexR^[3] (hexS (f k)) ∈ dartOrbit hexR hexS (0, 0, 0) :=
        mem_orbit_r_iter hs 3
      have heq : hexR^[3] (hexS (f k)) = f (k + 1) := by
        simp only [f, Function.iterate_succ_apply', Function.iterate_zero, id_eq, hexR, hexS,
          hx0, hy0, hk0]
        refine Prod.ext (by push_cast; ring) (Prod.ext (by ring) rfl)
      rwa [heq] at hr3
  have hf_inj : Function.Injective f := by
    intro m n hmn
    have h1 : (m : ℤ) = (n : ℤ) := congrArg Prod.fst hmn
    exact Int.ofNat.inj h1
  exact Set.infinite_of_injective_forall_mem hf_inj hf_mem

end InfiniteHexPlane

open scoped Classical in
noncomputable def icosahedronTriangulation :
    ReggeSurface.ClosedTriangulation (OrbitVertex icoR icoS (0 : Fin 60)) :=
  orbitTriangulation icosahedron_simplicial_orbit

open scoped Classical in
theorem positive_curvature_regge_witnesses_and_controls :
    (#icosahedronTriangulation.vertices = 12 ∧
      (∀ v ∈ icosahedronTriangulation.vertices,
        #{t ∈ icosahedronTriangulation.triangles | v ∈ t} = 5) ∧
      #icosahedronTriangulation.edges = 30 ∧
      #icosahedronTriangulation.triangles = 20 ∧
      icosahedronTriangulation.eulerChar = 2 ∧
      ∀ l : ReggeSurface.EdgeLengths icosahedronTriangulation,
        ReggeSurface.totalDeficit l = 4 * Real.pi) ∧
    (ReggeSurface.sevenVertexTorus.eulerChar = 0 ∧
      (∀ v : Fin 7, #{t ∈ ReggeSurface.sevenVertexTorus.triangles | v ∈ t} = 6) ∧
      ¬ (6 ∣ 10) ∧
      ∀ l : ReggeSurface.EdgeLengths ReggeSurface.sevenVertexTorus,
        ReggeSurface.totalDeficit l = 0 ∧ ReggeSurface.totalDeficit l < 2 * Real.pi) ∧
    ((∀ p, hexR^[6] p = p) ∧
      Function.Involutive hexS ∧
      (∀ p, (hexR ∘ hexS)^[3] p = p) ∧
      (∀ p ∈ dartOrbit hexR hexS (0, 0, 0), ¬ SameVertex hexR p (hexS p)) ∧
      (∀ p ∈ dartOrbit hexR hexS (0, 0, 0), ∀ q ∈ dartOrbit hexR hexS (0, 0, 0),
        SameVertex hexR p q → SameVertex hexR (hexS p) (hexS q) → q = p) ∧
      Set.Infinite (dartOrbit hexR hexS (0, 0, 0))) := by
  let K_ico := orbitTriangulation icosahedron_simplicial_orbit
  change
    (#K_ico.vertices = 12 ∧
      (∀ v ∈ K_ico.vertices, #{t ∈ K_ico.triangles | v ∈ t} = 5) ∧
      #K_ico.edges = 30 ∧
      #K_ico.triangles = 20 ∧
      K_ico.eulerChar = 2 ∧
      ∀ l : ReggeSurface.EdgeLengths K_ico, ReggeSurface.totalDeficit l = 4 * Real.pi) ∧
    (ReggeSurface.sevenVertexTorus.eulerChar = 0 ∧
      (∀ v : Fin 7, #{t ∈ ReggeSurface.sevenVertexTorus.triangles | v ∈ t} = 6) ∧
      ¬ (6 ∣ 10) ∧
      ∀ l : ReggeSurface.EdgeLengths ReggeSurface.sevenVertexTorus,
        ReggeSurface.totalDeficit l = 0 ∧ ReggeSurface.totalDeficit l < 2 * Real.pi) ∧
    ((∀ p, hexR^[6] p = p) ∧
      Function.Involutive hexS ∧
      (∀ p, (hexR ∘ hexS)^[3] p = p) ∧
      (∀ p ∈ dartOrbit hexR hexS (0, 0, 0), ¬ SameVertex hexR p (hexS p)) ∧
      (∀ p ∈ dartOrbit hexR hexS (0, 0, 0), ∀ q ∈ dartOrbit hexR hexS (0, 0, 0),
        SameVertex hexR p q → SameVertex hexR (hexS p) (hexS q) → q = p) ∧
      Set.Infinite (dartOrbit hexR hexS (0, 0, 0)))
  have hmain := simplicial_positive_curvature_orbit_regge_deficit_pos icosahedron_simplicial_orbit
  have hcounts := orbitTriangulation_orbit_counts icosahedron_simplicial_orbit
  have hO60 : #(positive_curvature_triangulation_finite_orbit icoR icoS
      icosahedron_simplicial_orbit.rotate_ten icosahedron_simplicial_orbit.edge_involution
      icosahedron_simplicial_orbit.triangle icosahedron_simplicial_orbit.no_adjacent_centers
      (0 : Fin 60)).toFinset = 60 := by
    have huniv : (positive_curvature_triangulation_finite_orbit icoR icoS
        icosahedron_simplicial_orbit.rotate_ten icosahedron_simplicial_orbit.edge_involution
        icosahedron_simplicial_orbit.triangle icosahedron_simplicial_orbit.no_adjacent_centers
        (0 : Fin 60)).toFinset = Finset.univ := by
      ext d
      simp only [Set.Finite.mem_toFinset, mem_univ, iff_true]
      exact ico_orbit_univ d
    rw [huniv, card_fin]
  have hE30 : #K_ico.edges = 30 := by
    have h2E : 2 * #K_ico.edges = #(positive_curvature_triangulation_finite_orbit icoR icoS
        icosahedron_simplicial_orbit.rotate_ten icosahedron_simplicial_orbit.edge_involution
        icosahedron_simplicial_orbit.triangle icosahedron_simplicial_orbit.no_adjacent_centers
        (0 : Fin 60)).toFinset := hcounts.1
    rw [hO60] at h2E
    omega
  have hF20 : #K_ico.triangles = 20 := by
    have h3F : 3 * #K_ico.triangles = #(positive_curvature_triangulation_finite_orbit icoR icoS
        icosahedron_simplicial_orbit.rotate_ten icosahedron_simplicial_orbit.edge_involution
        icosahedron_simplicial_orbit.triangle icosahedron_simplicial_orbit.no_adjacent_centers
        (0 : Fin 60)).toFinset := hcounts.2.1
    rw [hO60] at h3F
    omega
  have hall5 : ∀ v ∈ K_ico.vertices, #{t ∈ K_ico.triangles | v ∈ t} = 5 := by
    intro v hv
    rw [orbitTriangulation_vertices_eq icosahedron_simplicial_orbit] at hv
    obtain ⟨x, _, rfl⟩ := mem_image.1 hv
    exact (hcounts.2.2 x).1.2 (icoR_five x.val)
  have hV10_zero : #(K_ico.vertices.filter fun v => #{t ∈ K_ico.triangles | v ∈ t} = 10) = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv h10
    have h5 := hall5 v hv
    omega
  have hV5_eq : #(K_ico.vertices.filter fun v => #{t ∈ K_ico.triangles | v ∈ t} = 5) =
      #K_ico.vertices := by
    congr 1
    rw [Finset.filter_eq_self]
    exact hall5
  have hchi2 : K_ico.eulerChar = 2 := by
    have h6chi : 6 * K_ico.eulerChar =
        (#(K_ico.vertices.filter fun v => #{t ∈ K_ico.triangles | v ∈ t} = 5) : ℤ) -
        4 * (#(K_ico.vertices.filter fun v => #{t ∈ K_ico.triangles | v ∈ t} = 10) : ℤ) :=
      hmain.2.2.2.2.2.1
    rw [hV5_eq, hV10_zero] at h6chi
    unfold ReggeSurface.ClosedTriangulation.eulerChar at h6chi ⊢
    rw [hE30, hF20] at h6chi ⊢
    omega
  have hV12 : #K_ico.vertices = 12 := by
    unfold ReggeSurface.ClosedTriangulation.eulerChar at hchi2
    rw [hE30, hF20] at hchi2
    omega
  have hico_tot : ∀ l : ReggeSurface.EdgeLengths K_ico,
      ReggeSurface.totalDeficit l = 4 * Real.pi := by
    intro l
    rw [ReggeSurface.regge_gauss_bonnet l, hchi2]
    push_cast
    ring
  have htorus_deg : ∀ v : Fin 7, #{t ∈ ReggeSurface.sevenVertexTorus.triangles | v ∈ t} = 6 := by
    decide +kernel
  have htorus_tot : ∀ l : ReggeSurface.EdgeLengths ReggeSurface.sevenVertexTorus,
      ReggeSurface.totalDeficit l = 0 ∧ ReggeSurface.totalDeficit l < 2 * Real.pi := by
    intro l
    have h0 := ReggeSurface.sevenVertexTorus_total l
    exact ⟨h0, by rw [h0]; positivity⟩
  refine ⟨⟨hV12, hall5, hE30, hF20, hchi2, hico_tot⟩,
    ⟨ReggeSurface.sevenVertexTorus_eulerChar, htorus_deg, by decide, htorus_tot⟩,
    ⟨hexR_six, hexS_invol, hex_tri, fun p _ => hex_no_loops p,
      fun p _ q _ => hex_simple_edges p q, hex_orbit_infinite⟩⟩

open scoped Classical in
/-- The bound is met with corners of both kinds: 22 corners (two with ten triangles, twenty with five),
60 edges, 40 triangles, and angle deficits that add up to two full turns. -/
theorem cappedAntiprism_regge_witness :
    #(orbitVerticesDeg10 cappedAntiprism_simplicial_orbit) = 2 ∧
    #(orbitVerticesDeg5 cappedAntiprism_simplicial_orbit) = 20 ∧
    (orbitTriangulation cappedAntiprism_simplicial_orbit).eulerChar = 2 ∧
    ∀ l : ReggeSurface.EdgeLengths (orbitTriangulation cappedAntiprism_simplicial_orbit),
      ReggeSurface.totalDeficit l = 4 * Real.pi := by
  have H := cappedAntiprism_simplicial_orbit
  have hmain := simplicial_positive_curvature_orbit_regge_deficit_pos H
  have hcounts := orbitTriangulation_orbit_counts H
  have hcard : #(orbitDartFinset H) = 120 := by
    have huniv : orbitDartFinset H = Finset.univ := by
      ext d
      simp only [orbitDartFinset, Set.Finite.mem_toFinset, mem_univ, iff_true]
      exact cap_orbit_univ d
    rw [huniv, card_fin]
  let N : OrbitVertex capR capS (0 : Fin 120) := orbitVertexMk capR capS 0 ⟨0, cap_orbit_univ 0⟩
  let P : OrbitVertex capR capS (0 : Fin 120) := orbitVertexMk capR capS 0 ⟨110, cap_orbit_univ 110⟩
  have hten : ∀ x : Fin 120, capR^[5] x ≠ x ↔
      (∃ j : Fin 10, capR^[j.val] x = 0) ∨ ∃ j : Fin 10, capR^[j.val] x = 110 := by
    decide +kernel
  have hNP : N ≠ P := by
    intro h
    exact absurd (capV_of_sameVertex ((orbitVertexMk_eq_iff H _ _).1 h)) (by decide +kernel)
  have h10 : orbitVerticesDeg10 H = {N, P} := by
    ext v
    simp only [orbitVerticesDeg10, mem_filter, mem_insert, mem_singleton]
    rw [orbitTriangulation_vertices_eq H]
    constructor
    · rintro ⟨hv, hdeg⟩
      obtain ⟨x, _, rfl⟩ := mem_image.1 hv
      rcases (hten x.val).1 ((hcounts.2.2 x).2.1 hdeg) with h | h
      · exact Or.inl ((orbitVertexMk_eq_iff H _ _).2 ((cap_sameVertex_iff _ _).2 h))
      · exact Or.inr ((orbitVertexMk_eq_iff H _ _).2 ((cap_sameVertex_iff _ _).2 h))
    · rintro (rfl | rfl)
      · exact ⟨mem_image_of_mem _ (mem_orbitUniv H _), (hcounts.2.2 _).2.2 (by decide +kernel)⟩
      · exact ⟨mem_image_of_mem _ (mem_orbitUniv H _), (hcounts.2.2 _).2.2 (by decide +kernel)⟩
  have hV10 : #(orbitVerticesDeg10 H) = 2 := by rw [h10, card_pair hNP]
  have h2E : 2 * #(orbitTriangulation H).edges = 120 := hcounts.1.trans hcard
  have h3F : 3 * #(orbitTriangulation H).triangles = 120 := hcounts.2.1.trans hcard
  have hV : #(orbitTriangulation H).vertices =
      #(orbitVerticesDeg5 H) + #(orbitVerticesDeg10 H) := by
    have h := Finset.card_filter_add_card_filter_not (s := (orbitTriangulation H).vertices)
      (fun v => #{t ∈ (orbitTriangulation H).triangles | v ∈ t} = 5)
    rw [← h]
    congr 2
    refine Finset.filter_congr fun v hv => ?_
    rcases hmain.2.1 v hv with h5 | h5 <;> omega
  have h6 : 6 * (orbitTriangulation H).eulerChar =
      (#(orbitVerticesDeg5 H) : ℤ) - 4 * (#(orbitVerticesDeg10 H) : ℤ) := hmain.2.2.2.2.2.1
  have hchi : (orbitTriangulation H).eulerChar = (#(orbitTriangulation H).vertices : ℤ) -
      #(orbitTriangulation H).edges + #(orbitTriangulation H).triangles := rfl
  have hV5 : #(orbitVerticesDeg5 H) = 20 := by omega
  have hchi2 : (orbitTriangulation H).eulerChar = 2 := by omega
  refine ⟨hV10, hV5, hchi2, fun l => ?_⟩
  rw [ReggeSurface.regge_gauss_bonnet l, hchi2]
  push_cast
  ring

assert_pure_kernel orbitTriangulation_orbit_counts
assert_pure_kernel simplicial_positive_curvature_orbit_regge_deficit_pos
assert_pure_kernel icosahedron_simplicial_orbit
assert_pure_kernel positive_curvature_regge_witnesses_and_controls
assert_pure_kernel cappedAntiprism_simplicial_orbit
assert_pure_kernel cappedAntiprism_regge_witness

end PhysProof.Pregeometry.DiscreteCurvature
