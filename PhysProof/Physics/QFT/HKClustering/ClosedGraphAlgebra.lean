import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.Algebra.StarSubalgebra

/-! Closed Graph Algebra — Four projection entries of the closed graph of a linear map on a subspace; their star-commutant is the set of B with B and B* preserving that graph closure. Pure Hilbert space theory, no field theory. -/

noncomputable section

namespace PhysProof.ClosedGraphAlgebra

section Bicommutant

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

def bicommutant (S : Set A) : StarSubalgebra ℂ A :=
  StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ S : Set A)

theorem subset_bicommutant (S : Set A) : S ⊆ (bicommutant S : Set A) := by
  intro a ha
  apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
  intro z hz
  have hzc : z ∈ StarSubalgebra.centralizer ℂ S := hz
  have hz' := (StarSubalgebra.mem_centralizer_iff ℂ).mp hzc a ha
  have hs := (StarSubalgebra.mem_centralizer_iff ℂ).mp (star_mem hzc) a ha
  exact ⟨hz'.1.symm, hs.1.symm⟩

theorem bicommutant_mono {S T : Set A} (h : S ⊆ T) : bicommutant S ≤ bicommutant T :=
  StarSubalgebra.centralizer_le ℂ _ _ (StarSubalgebra.centralizer_le ℂ _ _ h)

theorem commute_of_mem_bicommutant {S : Set A} {X Z : A} (hX : X ∈ bicommutant S)
    (hZ : Z ∈ StarSubalgebra.centralizer ℂ S) : Commute X Z :=
  (((StarSubalgebra.mem_centralizer_iff ℂ).mp hX Z hZ).1).symm

theorem bicommutant_le_of_subset {S T : Set A} (h : S ⊆ (bicommutant T : Set A)) :
    bicommutant S ≤ bicommutant T := by
  apply StarSubalgebra.centralizer_le ℂ
  intro z hz
  apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
  intro a ha
  have hac : a ∈ bicommutant T := h ha
  have h1 := commute_of_mem_bicommutant hac hz
  have h2 := commute_of_mem_bicommutant (star_mem hac) hz
  exact ⟨h1.eq, h2.eq⟩

theorem bicommutant_commute {S T : Set A} (hS : ∀ a ∈ S, star a ∈ S)
    (h : ∀ a ∈ S, ∀ b ∈ T, Commute a b) {X Y : A}
    (hX : X ∈ bicommutant S) (hY : Y ∈ bicommutant T) : Commute X Y := by
  have hST : ∀ a ∈ S, a ∈ StarSubalgebra.centralizer ℂ T := by
    intro a ha
    apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
    intro b hb
    refine ⟨(h a ha b hb).eq.symm, ?_⟩
    have hc := congrArg star (h (star a) (hS a ha) b hb).eq
    rw [star_mul, star_mul, star_star] at hc
    exact hc
  apply commute_of_mem_bicommutant hX
  apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
  intro a ha
  exact ⟨(commute_of_mem_bicommutant hY (hST a ha)).eq.symm,
    (commute_of_mem_bicommutant hY (hST (star a) (hS a ha))).eq.symm⟩

theorem bicommutant_map (φ : A ≃⋆ₐ[ℂ] A) {S T : Set A} (h : ∀ a ∈ S, φ a ∈ T) {X : A}
    (hX : X ∈ bicommutant S) : φ X ∈ bicommutant T := by
  have key : ∀ z ∈ StarSubalgebra.centralizer ℂ T, Commute (φ X) z := by
    intro z hz
    have hz' : φ.symm z ∈ StarSubalgebra.centralizer ℂ S := by
      apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
      intro a ha
      have hc := (StarSubalgebra.mem_centralizer_iff ℂ).mp hz (φ a) (h a ha)
      constructor
      · apply EquivLike.injective φ
        rw [map_mul, map_mul, φ.apply_symm_apply]
        exact hc.1
      · apply EquivLike.injective φ
        rw [map_mul, map_mul, φ.apply_symm_apply, map_star]
        exact hc.2
    have hcomm := (commute_of_mem_bicommutant hX hz').eq
    have he := congrArg φ hcomm
    rw [map_mul, map_mul, φ.apply_symm_apply] at he
    exact he
  apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
  intro z hz
  have hzc : z ∈ StarSubalgebra.centralizer ℂ T := hz
  exact ⟨(key z hzc).eq.symm, (key (star z) (star_mem hzc)).eq.symm⟩

theorem bicommutant_isClosed [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] (S : Set A) :
    IsClosed (bicommutant S : Set A) := by
  rw [bicommutant, StarSubalgebra.coe_centralizer]
  exact Set.isClosed_centralizer _

end Bicommutant

section Graph

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (H) in
abbrev Pairs : Type _ := WithLp 2 (H × H)

def rawGraph (D : Submodule ℂ H) (T : D →ₗ[ℂ] H) : Submodule ℂ (Pairs H) where
  carrier := {p | ∃ x : D, p = WithLp.toLp 2 ((x : H), T x)}
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, WithLp.ofLp_injective 2 (Prod.ext rfl (map_add T x y).symm)⟩
  zero_mem' := ⟨0, WithLp.ofLp_injective 2 (Prod.ext rfl (map_zero T).symm)⟩
  smul_mem' := by
    rintro c _ ⟨x, rfl⟩
    exact ⟨c • x, WithLp.ofLp_injective 2 (Prod.ext rfl (map_smul T c x).symm)⟩

def closedGraph (D : Submodule ℂ H) (T : D →ₗ[ℂ] H) : Submodule ℂ (Pairs H) :=
  (rawGraph D T).topologicalClosure

instance closedGraph_complete (D : Submodule ℂ H) (T : D →ₗ[ℂ] H) :
    CompleteSpace (closedGraph D T) :=
  Submodule.topologicalClosure.completeSpace _

theorem mem_closedGraph (D : Submodule ℂ H) (T : D →ₗ[ℂ] H) (x : D) :
    WithLp.toLp 2 ((x : H), T x) ∈ closedGraph D T :=
  Submodule.le_topologicalClosure _ ⟨x, rfl⟩

def inj : Bool → H →L[ℂ] Pairs H
  | false => ((WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm : H × H →L[ℂ] Pairs H).comp
      (ContinuousLinearMap.inl ℂ H H)
  | true => ((WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm : H × H →L[ℂ] Pairs H).comp
      (ContinuousLinearMap.inr ℂ H H)

def prj : Bool → Pairs H →L[ℂ] H
  | false => (ContinuousLinearMap.fst ℂ H H).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℂ H H) : Pairs H →L[ℂ] H × H)
  | true => (ContinuousLinearMap.snd ℂ H H).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℂ H H) : Pairs H →L[ℂ] H × H)

def double (B : H →L[ℂ] H) : Pairs H →L[ℂ] Pairs H :=
  (inj false).comp (B.comp (prj false)) + (inj true).comp (B.comp (prj true))

omit [CompleteSpace H] in
theorem decompose (p : Pairs H) : inj false (prj false p) + inj true (prj true p) = p := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change p.ofLp.1 + 0 = p.ofLp.1
    exact add_zero _
  · change 0 + p.ofLp.2 = p.ofLp.2
    exact zero_add _

omit [CompleteSpace H] in
theorem pairs_ext {p q : Pairs H} (h : ∀ i, prj i p = prj i q) : p = q := by
  rw [← decompose p, ← decompose q, h false, h true]

omit [CompleteSpace H] in
theorem double_apply (B : H →L[ℂ] H) (p : Pairs H) :
    double B p = inj false (B (prj false p)) + inj true (B (prj true p)) := rfl

omit [CompleteSpace H] in
theorem prj_double (B : H →L[ℂ] H) (i : Bool) (p : Pairs H) :
    prj i (double B p) = B (prj i p) := by
  cases i
  · change B (prj false p) + 0 = _
    exact add_zero _
  · change 0 + B (prj true p) = _
    exact zero_add _

omit [CompleteSpace H] in
theorem double_inj (B : H →L[ℂ] H) (j : Bool) (x : H) : double B (inj j x) = inj j (B x) := by
  apply pairs_ext
  intro i
  rw [prj_double]
  cases i <;> cases j
  · rfl
  · exact map_zero B
  · exact map_zero B
  · rfl

omit [CompleteSpace H] in
theorem double_toLp (B : H →L[ℂ] H) (x y : H) :
    double B (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (B x, B y) := by
  apply pairs_ext
  intro i
  rw [prj_double]
  cases i <;> rfl

omit [CompleteSpace H] in
theorem inner_pairs (p q : Pairs H) :
    inner ℂ p q = inner ℂ (prj false p) (prj false q) + inner ℂ (prj true p) (prj true q) := rfl

omit [CompleteSpace H] in
theorem inner_inj (i : Bool) (p : Pairs H) (y : H) :
    inner ℂ p (inj i y) = inner ℂ (prj i p) y := by
  rw [inner_pairs]
  cases i
  · change inner ℂ (prj false p) y + inner ℂ (prj true p) (0 : H) = _
    rw [inner_zero_right, add_zero]
  · change inner ℂ (prj false p) (0 : H) + inner ℂ (prj true p) y = _
    rw [inner_zero_right, zero_add]

omit [CompleteSpace H] in
theorem inner_inj_left (i : Bool) (p : Pairs H) (y : H) :
    inner ℂ (inj i y) p = inner ℂ y (prj i p) := by
  rw [← inner_conj_symm, inner_inj, inner_conj_symm]

omit [CompleteSpace H] in
theorem inner_double {U V : H →L[ℂ] H} (h : ∀ x y : H, inner ℂ (U x) y = inner ℂ x (V y))
    (p q : Pairs H) : inner ℂ (double U p) q = inner ℂ p (double V q) := by
  rw [inner_pairs, inner_pairs, prj_double, prj_double, prj_double, prj_double, h, h]

def entry (G : Submodule ℂ (Pairs H)) [G.HasOrthogonalProjection] (i j : Bool) : H →L[ℂ] H :=
  (prj i).comp (G.starProjection.comp (inj j))

def entries (G : Submodule ℂ (Pairs H)) [G.HasOrthogonalProjection] : Set (H →L[ℂ] H) :=
  {A | ∃ i j : Bool, A = entry G i j}

omit [CompleteSpace H] in
theorem prj_projection (G : Submodule ℂ (Pairs H)) [G.HasOrthogonalProjection] (i : Bool)
    (p : Pairs H) :
    prj i (G.starProjection p) = entry G i false (prj false p) + entry G i true (prj true p) := by
  have h := congrArg (fun q => prj i (G.starProjection q)) (decompose p)
  simp only [map_add] at h
  exact h.symm

theorem star_entry (G : Submodule ℂ (Pairs H)) [G.HasOrthogonalProjection] (i j : Bool) :
    star (entry G i j) = entry G j i := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  change inner ℂ (prj j (G.starProjection (inj i x))) y =
    inner ℂ x (prj i (G.starProjection (inj j y)))
  rw [← inner_inj, ← inner_inj_left]
  exact Submodule.inner_starProjection_left_eq_right G _ _

theorem star_mem_entries (G : Submodule ℂ (Pairs H)) [G.HasOrthogonalProjection] :
    ∀ A ∈ entries G, star A ∈ entries G := by
  rintro _ ⟨i, j, rfl⟩
  exact ⟨j, i, star_entry G i j⟩

omit [CompleteSpace H] in
theorem commute_entries_iff (G : Submodule ℂ (Pairs H)) [G.HasOrthogonalProjection]
    (B : H →L[ℂ] H) :
    (∀ A ∈ entries G, Commute A B) ↔
      ∀ p : Pairs H, G.starProjection (double B p) = double B (G.starProjection p) := by
  constructor
  · intro h p
    apply pairs_ext
    intro i
    have hc : ∀ (j : Bool) (x : H), entry G i j (B x) = B (entry G i j x) := fun j x =>
      congrArg (fun T : H →L[ℂ] H => T x) (h _ ⟨i, j, rfl⟩).eq
    rw [prj_double, prj_projection, prj_projection, prj_double, prj_double, hc, hc, map_add]
  · rintro h _ ⟨i, j, rfl⟩
    apply ContinuousLinearMap.ext
    intro x
    change prj i (G.starProjection (inj j (B x))) = B (prj i (G.starProjection (inj j x)))
    rw [← double_inj B j x, h, prj_double]

omit [CompleteSpace H] in
theorem projection_intertwines {G K : Submodule ℂ (Pairs H)} [G.HasOrthogonalProjection]
    [K.HasOrthogonalProjection] {U V : H →L[ℂ] H}
    (hadj : ∀ x y : H, inner ℂ (U x) y = inner ℂ x (V y))
    (hU : ∀ p ∈ G, double U p ∈ K) (hV : ∀ p ∈ K, double V p ∈ G) (p : Pairs H) :
    K.starProjection (double U p) = double U (G.starProjection p) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact hU _ (Submodule.starProjection_apply_mem G p)
  · intro w hw
    rw [← map_sub, inner_double hadj]
    exact Submodule.starProjection_inner_eq_zero p _ (hV w hw)

theorem commute_entries_iff_preserves (G : Submodule ℂ (Pairs H)) [G.HasOrthogonalProjection]
    (B : H →L[ℂ] H) :
    (∀ A ∈ entries G, Commute A B) ↔
      (∀ p ∈ G, double B p ∈ G) ∧ ∀ p ∈ G, double (star B) p ∈ G := by
  constructor
  · intro h
    have hs : ∀ A ∈ entries G, Commute A (star B) := by
      intro A hA
      have hc := congrArg star (h (star A) (star_mem_entries G A hA)).eq
      rw [star_mul, star_mul, star_star] at hc
      exact hc.symm
    have key : ∀ C : H →L[ℂ] H, (∀ A ∈ entries G, Commute A C) → ∀ p ∈ G, double C p ∈ G := by
      intro C hC p hp
      have he := (commute_entries_iff G C).mp hC p
      rw [Submodule.starProjection_eq_self_iff.mpr hp] at he
      exact Submodule.starProjection_eq_self_iff.mp he
    exact ⟨key B h, key _ hs⟩
  · rintro ⟨h1, h2⟩
    rw [commute_entries_iff]
    refine projection_intertwines (V := star B) ?_ h1 h2
    intro x y
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

omit [CompleteSpace H] in
theorem conj_entries {G K : Submodule ℂ (Pairs H)} [G.HasOrthogonalProjection]
    [K.HasOrthogonalProjection] {U V : H →L[ℂ] H} (hUV : ∀ x : H, U (V x) = x)
    (hadj : ∀ x y : H, inner ℂ (U x) y = inner ℂ x (V y))
    (hU : ∀ p ∈ G, double U p ∈ K) (hV : ∀ p ∈ K, double V p ∈ G) :
    ∀ A ∈ entries G, U * A * V ∈ entries K := by
  rintro _ ⟨i, j, rfl⟩
  refine ⟨i, j, ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  change U (prj i (G.starProjection (inj j (V x)))) = prj i (K.starProjection (inj j x))
  have h := projection_intertwines hadj hU hV (inj j (V x))
  rw [double_inj, hUV] at h
  rw [h, prj_double]

omit [CompleteSpace H] in
theorem double_mem_closure {G K : Submodule ℂ (Pairs H)} {U : H →L[ℂ] H}
    (h : ∀ p ∈ G, double U p ∈ K) :
    ∀ p ∈ G.topologicalClosure, double U p ∈ K.topologicalClosure := by
  intro p hp
  have hp' : p ∈ closure (G : Set (Pairs H)) := hp
  change double U p ∈ closure (K : Set (Pairs H))
  exact map_mem_closure (double U).continuous hp' (fun q hq => h q hq)

theorem mem_centralizer_entries_iff (G : Submodule ℂ (Pairs H)) [G.HasOrthogonalProjection]
    (B : H →L[ℂ] H) :
    B ∈ StarSubalgebra.centralizer ℂ (entries G) ↔
      (∀ p ∈ G, double B p ∈ G) ∧ ∀ p ∈ G, double (star B) p ∈ G := by
  rw [← commute_entries_iff_preserves, StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro h A hA
    exact (h A hA).1
  · intro h A hA
    exact ⟨(h A hA).eq, (h (star A) (star_mem_entries G A hA)).eq⟩

end Graph

end PhysProof.ClosedGraphAlgebra

assert_no_sorry PhysProof.ClosedGraphAlgebra.bicommutant_commute
assert_no_sorry PhysProof.ClosedGraphAlgebra.mem_centralizer_entries_iff
assert_pure_kernel PhysProof.ClosedGraphAlgebra.bicommutant_commute
assert_pure_kernel PhysProof.ClosedGraphAlgebra.bicommutant_map
assert_pure_kernel PhysProof.ClosedGraphAlgebra.mem_centralizer_entries_iff
assert_pure_kernel PhysProof.ClosedGraphAlgebra.conj_entries
