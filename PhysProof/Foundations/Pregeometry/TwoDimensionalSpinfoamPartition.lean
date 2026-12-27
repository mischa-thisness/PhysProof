import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Two-Dimensional BF Spinfoam State Sum — On finite connected combinatorial maps with given SU(2) BF weights: Z sums n^χ, converges iff χ ≤ -2 (else the Lean value 0 has no meaning), is ζ(2g-2) if χ = 2-2g, g ≥ 2. Not 4D. -/

namespace PhysProof.Pregeometry.TwoDimensionalSpinfoam

open Equiv.Perm

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure CellularSurface (D : Type*) where
  rotation : Equiv.Perm D
  flip : Equiv.Perm D
  flip_flip : ∀ d, flip (flip d) = d
  flip_ne : ∀ d, flip d ≠ d
  connected : ∀ x y, ∃ g ∈ Subgroup.closure {rotation, flip}, g x = y

theorem invariant_of_sameCycle {D β : Type*} {f : Equiv.Perm D} {h : D → β}
    (hf : ∀ x, h (f x) = h x) {x y : D} (hxy : f.SameCycle x y) : h x = h y := by
  have key : ∀ (n : ℕ) (z : D), h ((f ^ n) z) = h z := by
    intro n
    induction n with
    | zero => intro z; rfl
    | succ n ih =>
      intro z
      rw [pow_succ', Equiv.Perm.mul_apply, hf, ih]
  obtain ⟨i, rfl⟩ := hxy
  cases i with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, key]
  | negSucc n =>
    rw [zpow_negSucc]
    have h1 := key (n + 1) ((f ^ (n + 1))⁻¹ x)
    have h2 : (f ^ (n + 1)) ((f ^ (n + 1))⁻¹ x) = x := Equiv.Perm.eq_inv_iff_eq.mp rfl
    rw [h2] at h1
    exact h1

namespace CellularSurface

variable {D : Type*} (M : CellularSurface D)

def facePerm : Equiv.Perm D := M.rotation * M.flip

def Vertex : Type _ := Quotient (SameCycle.setoid M.rotation)

def Edge : Type _ := Quotient (SameCycle.setoid M.flip)

def Face : Type _ := Quotient (SameCycle.setoid M.facePerm)

def vertexOf (d : D) : M.Vertex := Quotient.mk (SameCycle.setoid M.rotation) d

def edgeOf (d : D) : M.Edge := Quotient.mk (SameCycle.setoid M.flip) d

def faceOf (d : D) : M.Face := Quotient.mk (SameCycle.setoid M.facePerm) d

theorem vertexOf_eq_iff {a b : D} : M.vertexOf a = M.vertexOf b ↔ M.rotation.SameCycle a b :=
  Quotient.eq (r := SameCycle.setoid M.rotation)

theorem edgeOf_eq_iff {a b : D} : M.edgeOf a = M.edgeOf b ↔ M.flip.SameCycle a b :=
  Quotient.eq (r := SameCycle.setoid M.flip)

theorem faceOf_eq_iff {a b : D} : M.faceOf a = M.faceOf b ↔ M.facePerm.SameCycle a b :=
  Quotient.eq (r := SameCycle.setoid M.facePerm)

theorem vertexOf_surjective : Function.Surjective M.vertexOf := Quotient.mk_surjective

theorem edgeOf_surjective : Function.Surjective M.edgeOf := Quotient.mk_surjective

theorem faceOf_surjective : Function.Surjective M.faceOf := Quotient.mk_surjective

theorem faceOf_rotation (d : D) : M.faceOf (M.rotation d) = M.faceOf (M.flip d) := by
  refine (M.faceOf_eq_iff.mpr ⟨1, ?_⟩).symm
  rw [zpow_one, facePerm, Equiv.Perm.mul_apply, M.flip_flip]

noncomputable def corner (v : M.Vertex) : D := (M.vertexOf_surjective v).choose

theorem vertexOf_corner (v : M.Vertex) : M.vertexOf (M.corner v) = v :=
  (M.vertexOf_surjective v).choose_spec

section Counting

variable [Finite D]

noncomputable scoped instance : Fintype M.Vertex :=
  @Fintype.ofFinite _ (Finite.of_surjective _ M.vertexOf_surjective)

noncomputable scoped instance : Fintype M.Edge :=
  @Fintype.ofFinite _ (Finite.of_surjective _ M.edgeOf_surjective)

noncomputable scoped instance : Fintype M.Face :=
  @Fintype.ofFinite _ (Finite.of_surjective _ M.faceOf_surjective)

noncomputable def eulerChar : ℤ :=
  (Fintype.card M.Vertex : ℤ) - Fintype.card M.Edge + Fintype.card M.Face

end Counting

def EdgeCompatible (label : M.Face → ℕ+) : Prop :=
  ∀ d, label (M.faceOf d) = label (M.faceOf (M.flip d))

noncomputable def edgeAmplitude (label : M.Face → ℕ+) : M.Edge → ℝ :=
  Quotient.lift (s := SameCycle.setoid M.flip)
    (fun d => if label (M.faceOf d) = label (M.faceOf (M.flip d))
      then ((label (M.faceOf d) : ℕ) : ℝ)⁻¹ else 0)
    (fun _ _ hab => invariant_of_sameCycle
      (h := fun d => if label (M.faceOf d) = label (M.faceOf (M.flip d))
        then ((label (M.faceOf d) : ℕ) : ℝ)⁻¹ else 0)
      (by
        intro d
        rw [M.flip_flip]
        by_cases hd : label (M.faceOf d) = label (M.faceOf (M.flip d))
        · rw [if_pos hd, if_pos hd.symm, hd]
        · rw [if_neg hd, if_neg (Ne.symm hd)]) hab)

theorem edgeAmplitude_of_ne {label : M.Face → ℕ+} {d : D}
    (h : label (M.faceOf d) ≠ label (M.faceOf (M.flip d))) :
    M.edgeAmplitude label (M.edgeOf d) = 0 :=
  if_neg h

theorem edgeAmplitude_mul_label {label : M.Face → ℕ+} {d : D}
    (h : label (M.faceOf d) = label (M.faceOf (M.flip d))) :
    M.edgeAmplitude label (M.edgeOf d) * ((label (M.faceOf d) : ℕ) : ℝ) = 1 := by
  have h1 : M.edgeAmplitude label (M.edgeOf d) = ((label (M.faceOf d) : ℕ) : ℝ)⁻¹ := if_pos h
  rw [h1, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (label (M.faceOf d)).ne_zero)]

noncomputable def vertexAmplitude (label : M.Face → ℕ+) (v : M.Vertex) : ℝ :=
  ((label (M.faceOf (M.corner v)) : ℕ) : ℝ)

theorem EdgeCompatible.rotation {M : CellularSurface D} {label : M.Face → ℕ+}
    (h : M.EdgeCompatible label) (d : D) :
    label (M.faceOf (M.rotation d)) = label (M.faceOf d) := by
  rw [M.faceOf_rotation, h d]

theorem vertexAmplitude_vertexOf {label : M.Face → ℕ+} (h : M.EdgeCompatible label) (d : D) :
    M.vertexAmplitude label (M.vertexOf d) = ((label (M.faceOf d) : ℕ) : ℝ) := by
  have h1 : M.rotation.SameCycle (M.corner (M.vertexOf d)) d :=
    M.vertexOf_eq_iff.mp (M.vertexOf_corner _)
  have h2 := invariant_of_sameCycle (h := fun d => label (M.faceOf d)) h.rotation h1
  rw [vertexAmplitude, h2]

theorem edgeCompatible_iff_constant [Nonempty D] (label : M.Face → ℕ+) :
    M.EdgeCompatible label ↔ ∃ n : ℕ+, label = fun _ => n := by
  constructor
  · intro h
    obtain ⟨o⟩ := ‹Nonempty D›
    have key : ∀ g ∈ Subgroup.closure {M.rotation, M.flip},
        ∀ x, label (M.faceOf (g x)) = label (M.faceOf x) := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem g hg =>
        rcases hg with rfl | hg
        · exact h.rotation
        · rw [Set.mem_singleton_iff] at hg
          subst hg
          exact fun x => (h x).symm
      | one => exact fun x => rfl
      | mul a b _ _ ha hb =>
        intro x
        rw [Equiv.Perm.mul_apply, ha, hb]
      | inv a _ ha =>
        intro x
        have h1 := ha (a⁻¹ x)
        have h2 : a (a⁻¹ x) = x := Equiv.Perm.eq_inv_iff_eq.mp rfl
        rw [h2] at h1
        exact h1.symm
    refine ⟨label (M.faceOf o), funext fun f => ?_⟩
    obtain ⟨d, rfl⟩ := M.faceOf_surjective f
    obtain ⟨g, hg, hgd⟩ := M.connected o d
    rw [← hgd, key g hg]
  · rintro ⟨n, rfl⟩ d
    rfl

section StateSum

variable [Finite D]

noncomputable def weight (label : M.Face → ℕ+) : ℝ :=
  (∏ f, ((label f : ℕ) : ℝ)) * (∏ e, M.edgeAmplitude label e) * ∏ v, M.vertexAmplitude label v

noncomputable def partitionFunction : ℝ := ∑' label : M.Face → ℕ+, M.weight label

theorem weight_eq_zero {label : M.Face → ℕ+} (h : ¬ M.EdgeCompatible label) :
    M.weight label = 0 := by
  unfold EdgeCompatible at h
  obtain ⟨d, hd⟩ := not_forall.mp h
  have h0 : ∏ e, M.edgeAmplitude label e = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (M.edgeOf d))
      (M.edgeAmplitude_of_ne hd)
  rw [weight, h0, mul_zero, zero_mul]

theorem weight_constant (n : ℕ+) :
    M.weight (fun _ => n) = ((n : ℕ) : ℝ) ^ M.eulerChar := by
  have hn : ((n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
  have he : ∀ e, M.edgeAmplitude (fun _ => n) e = ((n : ℕ) : ℝ)⁻¹ := by
    intro e
    obtain ⟨d, rfl⟩ := M.edgeOf_surjective e
    exact if_pos rfl
  have hv : ∀ v, M.vertexAmplitude (fun _ => n) v = ((n : ℕ) : ℝ) := fun _ => rfl
  simp only [weight, he, hv, Finset.prod_const, Finset.card_univ]
  rw [eulerChar, zpow_add₀ hn, zpow_sub₀ hn, zpow_natCast, zpow_natCast, zpow_natCast, inv_pow]
  field_simp

theorem constant_injective [Nonempty D] :
    Function.Injective (fun (n : ℕ+) (_ : M.Face) => n) := by
  intro a b hab
  obtain ⟨o⟩ := ‹Nonempty D›
  exact congrFun hab (M.faceOf o)

theorem weight_eq_zero_of_notMem_range [Nonempty D] (label : M.Face → ℕ+)
    (h : label ∉ Set.range (fun (n : ℕ+) (_ : M.Face) => n)) : M.weight label = 0 := by
  refine M.weight_eq_zero fun hc => h ?_
  obtain ⟨n, hn⟩ := (M.edgeCompatible_iff_constant label).mp hc
  exact ⟨n, hn.symm⟩

theorem partitionFunction_eq_tsum_eulerChar [Nonempty D] :
    M.partitionFunction = ∑' n : ℕ+, ((n : ℕ) : ℝ) ^ M.eulerChar := by
  have h := M.constant_injective.tsum_eq (f := M.weight) (by
    intro label hl
    by_contra hr
    exact hl (M.weight_eq_zero_of_notMem_range label hr))
  rw [partitionFunction, ← h]
  exact tsum_congr fun n => M.weight_constant n

theorem summable_pnat_zpow_iff (k : ℤ) :
    Summable (fun n : ℕ+ => ((n : ℕ) : ℝ) ^ k) ↔ k ≤ -2 := by
  rw [summable_pnat_iff_summable_nat (f := fun n : ℕ => (n : ℝ) ^ k)]
  have h1 : (fun n : ℕ => (n : ℝ) ^ k) = fun n : ℕ => (n : ℝ) ^ (k : ℝ) :=
    funext fun n => (Real.rpow_intCast _ _).symm
  rw [h1, Real.summable_nat_rpow]
  constructor
  · intro h
    have h2 : k < -1 := by exact_mod_cast h
    lia
  · intro h
    have h2 : k < -1 := by lia
    exact_mod_cast h2

theorem summable_weight_iff [Nonempty D] : Summable M.weight ↔ M.eulerChar ≤ -2 := by
  rw [← M.constant_injective.summable_iff M.weight_eq_zero_of_notMem_range,
    ← summable_pnat_zpow_iff]
  exact summable_congr fun n => M.weight_constant n

theorem summable_weight_iff_two_le_genus [Nonempty D] {g : ℕ} (hg : M.eulerChar = 2 - 2 * g) :
    Summable M.weight ↔ 2 ≤ g := by
  rw [M.summable_weight_iff, hg]
  lia

theorem partitionFunction_eq_riemannZeta [Nonempty D] {k : ℕ} (hk : 2 ≤ k)
    (hM : M.eulerChar = -(k : ℤ)) : (M.partitionFunction : ℂ) = riemannZeta k := by
  have hk0 : k ≠ 0 := by lia
  have h1 : ∑' n : ℕ+, ((n : ℕ) : ℝ) ^ M.eulerChar = ∑' n : ℕ, 1 / (n : ℝ) ^ k := by
    rw [hM, ← PNat.coe_injective.tsum_eq (f := fun n : ℕ => 1 / (n : ℝ) ^ k) (by
      intro n hn
      have hn0 : n ≠ 0 := by
        rintro rfl
        exact hn (by simp [hk0])
      exact ⟨⟨n, Nat.pos_of_ne_zero hn0⟩, rfl⟩)]
    exact tsum_congr fun n => by rw [zpow_neg, zpow_natCast, one_div]
  rw [M.partitionFunction_eq_tsum_eulerChar, h1, zeta_nat_eq_tsum_of_gt_one (by lia),
    Complex.ofReal_tsum]
  exact tsum_congr fun n => by push_cast; rfl

theorem partitionFunction_eq_riemannZeta_genus [Nonempty D] {g : ℕ} (hg : 2 ≤ g)
    (hM : M.eulerChar = 2 - 2 * g) :
    (M.partitionFunction : ℂ) = riemannZeta (2 * g - 2) := by
  have h := M.partitionFunction_eq_riemannZeta (k := 2 * g - 2) (by lia) (by rw [hM]; lia)
  rw [h, Nat.cast_sub (by lia)]
  push_cast
  rfl

theorem partitionFunction_genus_two [Nonempty D] (hM : M.eulerChar = -2) :
    M.partitionFunction = Real.pi ^ 2 / 6 := by
  have h := M.partitionFunction_eq_riemannZeta (k := 2) le_rfl (by rw [hM]; rfl)
  rw [Nat.cast_ofNat, riemannZeta_two] at h
  exact_mod_cast h

theorem partitionFunction_eq_of_eulerChar_eq [Nonempty D] {D' : Type*} [Finite D'] [Nonempty D']
    (N : CellularSurface D') (h : M.eulerChar = N.eulerChar) :
    M.partitionFunction = N.partitionFunction := by
  rw [M.partitionFunction_eq_tsum_eulerChar, N.partitionFunction_eq_tsum_eulerChar, h]

end StateSum

theorem edgeOf_eq_iff_or {a d : D} : M.edgeOf a = M.edgeOf d ↔ a = d ∨ a = M.flip d := by
  rw [M.edgeOf_eq_iff]
  constructor
  · intro h
    have h1 := invariant_of_sameCycle (h := fun x => ({x, M.flip x} : Set D))
      (by intro x; rw [M.flip_flip, Set.pair_comm]) h
    have h2 : a ∈ ({d, M.flip d} : Set D) := by
      rw [← h1]
      exact Set.mem_insert _ _
    simpa using h2
  · rintro (rfl | rfl)
    · exact SameCycle.refl _ _
    · exact ⟨1, by rw [zpow_one, M.flip_flip]⟩

theorem two_mul_card_edge [Fintype D] : 2 * Fintype.card M.Edge = Fintype.card D := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset D))
    (t := (Finset.univ : Finset M.Edge)) (f := M.edgeOf)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  have h2 : ∀ e : M.Edge, (Finset.univ.filter fun a => M.edgeOf a = e).card = 2 := by
    intro e
    obtain ⟨d, rfl⟩ := M.edgeOf_surjective e
    have h3 : (Finset.univ.filter fun a => M.edgeOf a = M.edgeOf d) = {d, M.flip d} := by
      ext a
      simp [M.edgeOf_eq_iff_or]
    rw [h3, Finset.card_pair (M.flip_ne d).symm]
  rw [Finset.card_univ] at h
  rw [h, Finset.sum_congr rfl fun e _ => h2 e, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_comm]

end CellularSurface

open scoped CellularSurface

section Polygon

theorem addRight_pow_apply {R : Type*} [Ring R] (c x : R) (k : ℕ) :
    (Equiv.addRight c ^ k : Equiv.Perm R) x = x + k * c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.coe_addRight]
    push_cast
    rw [add_mul, one_mul, add_assoc]

theorem addRight_sameCycle {m : ℕ} [NeZero m] (c k x y : ZMod m) (h : x + k * c = y) :
    (Equiv.addRight c).SameCycle x y := by
  refine ⟨(k.val : ℤ), ?_⟩
  rw [zpow_natCast, addRight_pow_apply, ZMod.natCast_zmod_val, h]

variable (n : ℕ) [NeZero n]

theorem half_add_half : (n : ZMod (2 * n)) + n = 0 := by
  have h := ZMod.natCast_self (2 * n)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  exact (two_mul (n : ZMod (2 * n))).symm.trans h

def oppositeSidesPolygon : CellularSurface (ZMod (2 * n)) where
  rotation := Equiv.addRight 1
  flip := Equiv.addRight (n : ZMod (2 * n))
  flip_flip := fun d => by
    rw [Equiv.coe_addRight]
    dsimp only
    rw [add_assoc, half_add_half, add_zero]
  flip_ne := fun d h => by
    rw [Equiv.coe_addRight] at h
    have h1 : (n : ZMod (2 * n)) = 0 := by simpa using h
    rw [ZMod.natCast_eq_zero_iff] at h1
    have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) h1
    have h3 := Nat.pos_of_ne_zero (NeZero.ne n)
    lia
  connected := fun x y => by
    refine ⟨Equiv.addRight 1 ^ (y - x).val,
      Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_insert _ _)) _, ?_⟩
    rw [addRight_pow_apply, ZMod.natCast_zmod_val, mul_one, add_sub_cancel]

theorem facePerm_polygon :
    (oppositeSidesPolygon n).facePerm = Equiv.addRight ((n : ZMod (2 * n)) + 1) :=
  Equiv.ext fun x => add_assoc x (n : ZMod (2 * n)) 1

theorem card_vertex_polygon : Fintype.card (oppositeSidesPolygon n).Vertex = 1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨(oppositeSidesPolygon n).vertexOf 0, fun v => ?_⟩
  obtain ⟨d, rfl⟩ := (oppositeSidesPolygon n).vertexOf_surjective v
  exact (oppositeSidesPolygon n).vertexOf_eq_iff.mpr
    (addRight_sameCycle 1 (-d) d 0 (by rw [mul_one, add_neg_cancel]))

theorem card_edge_polygon : Fintype.card (oppositeSidesPolygon n).Edge = n := by
  have h := (oppositeSidesPolygon n).two_mul_card_edge
  rw [ZMod.card] at h
  exact Nat.eq_of_mul_eq_mul_left two_pos h

theorem card_face_polygon_of_even (hn : Even n) :
    Fintype.card (oppositeSidesPolygon n).Face = 1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨(oppositeSidesPolygon n).faceOf 0, fun f => ?_⟩
  obtain ⟨d, rfl⟩ := (oppositeSidesPolygon n).faceOf_surjective f
  refine (oppositeSidesPolygon n).faceOf_eq_iff.mpr ?_
  rw [facePerm_polygon]
  have h1 : (n : ZMod (2 * n)) * n = 0 := by
    obtain ⟨m, hm⟩ := hn
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact ⟨m, by
      calc n * n = n * (m + m) := congrArg (n * ·) hm
        _ = 2 * n * m := by ring⟩
  refine addRight_sameCycle _ (-d * ((n : ZMod (2 * n)) + 1)) d 0 ?_
  linear_combination (-d) * h1 + (-d) * half_add_half n

theorem card_face_polygon_of_odd (hn : Odd n) :
    Fintype.card (oppositeSidesPolygon n).Face = 2 := by
  set p : ZMod (2 * n) →+* ZMod 2 := ZMod.castHom (dvd_mul_right 2 n) (ZMod 2) with hp
  have hn1 : p ((n : ZMod (2 * n)) + 1) = 0 := by
    have h1 : ((n + 1 : ℕ) : ZMod 2) = 0 := ZMod.natCast_eq_zero_iff_even.mpr hn.add_one
    rw [map_add, map_natCast, map_one]
    exact_mod_cast h1
  have hinv : ∀ x, p ((oppositeSidesPolygon n).facePerm x) = p x := by
    intro x
    rw [facePerm_polygon, Equiv.coe_addRight]
    dsimp only
    rw [map_add, hn1, add_zero]
  let q : (oppositeSidesPolygon n).Face → ZMod 2 :=
    Quotient.lift (s := SameCycle.setoid (oppositeSidesPolygon n).facePerm) p
      (fun _ _ h => invariant_of_sameCycle (h := p) hinv h)
  have hq : ∀ d, q ((oppositeSidesPolygon n).faceOf d) = p d := fun _ => rfl
  have hbij : Function.Bijective q := by
    constructor
    · intro a b hab
      obtain ⟨x, rfl⟩ := (oppositeSidesPolygon n).faceOf_surjective a
      obtain ⟨y, rfl⟩ := (oppositeSidesPolygon n).faceOf_surjective b
      rw [hq, hq] at hab
      have h0 : p (y - x) = 0 := by rw [map_sub, hab, sub_self]
      have h1 : (((y - x).val : ℕ) : ZMod 2) = 0 := by
        rw [← map_natCast p, ZMod.natCast_zmod_val, h0]
      obtain ⟨m, hm⟩ := ZMod.natCast_eq_zero_iff_even.mp h1
      have h2 : y - x = m + m := by
        rw [← ZMod.natCast_zmod_val (y - x), hm, Nat.cast_add]
      refine (oppositeSidesPolygon n).faceOf_eq_iff.mpr ?_
      rw [facePerm_polygon]
      refine addRight_sameCycle _ (y - x) x y ?_
      linear_combination (n : ZMod (2 * n)) * h2 + (m : ZMod (2 * n)) * half_add_half n
    · intro t
      refine ⟨(oppositeSidesPolygon n).faceOf ((t.val : ℕ) : ZMod (2 * n)), ?_⟩
      rw [hq, map_natCast, ZMod.natCast_zmod_val]
  rw [Fintype.card_congr (Equiv.ofBijective q hbij), ZMod.card]

end Polygon

theorem eulerChar_even_polygon (g : ℕ) [NeZero g] :
    (oppositeSidesPolygon (2 * g)).eulerChar = 2 - 2 * g := by
  rw [CellularSurface.eulerChar, card_vertex_polygon, card_edge_polygon,
    card_face_polygon_of_even _ (even_two_mul g)]
  push_cast
  ring

theorem eulerChar_odd_polygon (g : ℕ) :
    (oppositeSidesPolygon (2 * g + 1)).eulerChar = 2 - 2 * g := by
  rw [CellularSurface.eulerChar, card_vertex_polygon, card_edge_polygon,
    card_face_polygon_of_odd _ (odd_two_mul_add_one g)]
  push_cast
  ring

theorem sphere_not_summable : ¬ Summable (oppositeSidesPolygon 1).weight := by
  rw [(oppositeSidesPolygon 1).summable_weight_iff_two_le_genus (eulerChar_odd_polygon 0)]
  decide

theorem torus_not_summable : ¬ Summable (oppositeSidesPolygon 2).weight := by
  rw [(oppositeSidesPolygon 2).summable_weight_iff_two_le_genus (eulerChar_even_polygon 1)]
  decide

theorem octagon_and_decagon_genus_two :
    (oppositeSidesPolygon 4).partitionFunction = Real.pi ^ 2 / 6 ∧
      (oppositeSidesPolygon 5).partitionFunction = Real.pi ^ 2 / 6 :=
  ⟨(oppositeSidesPolygon 4).partitionFunction_genus_two
      ((eulerChar_even_polygon 2).trans (by norm_num)),
    (oppositeSidesPolygon 5).partitionFunction_genus_two
      ((eulerChar_odd_polygon 2).trans (by norm_num))⟩

theorem exists_surface_of_genus (g : ℕ) :
    ∃ M : CellularSurface (ZMod (2 * (2 * g + 1))), M.eulerChar = 2 - 2 * g :=
  ⟨oppositeSidesPolygon (2 * g + 1), eulerChar_odd_polygon g⟩

assert_no_sorry CellularSurface.edgeCompatible_iff_constant
assert_no_sorry CellularSurface.vertexAmplitude_vertexOf
assert_no_sorry CellularSurface.partitionFunction_eq_tsum_eulerChar
assert_no_sorry CellularSurface.summable_weight_iff
assert_no_sorry CellularSurface.summable_weight_iff_two_le_genus
assert_no_sorry CellularSurface.partitionFunction_eq_riemannZeta_genus
assert_no_sorry CellularSurface.partitionFunction_genus_two
assert_no_sorry CellularSurface.partitionFunction_eq_of_eulerChar_eq
assert_no_sorry exists_surface_of_genus
assert_no_sorry sphere_not_summable
assert_no_sorry torus_not_summable
assert_no_sorry octagon_and_decagon_genus_two
assert_pure_kernel CellularSurface.edgeCompatible_iff_constant
assert_pure_kernel CellularSurface.vertexAmplitude_vertexOf
assert_pure_kernel CellularSurface.partitionFunction_eq_tsum_eulerChar
assert_pure_kernel CellularSurface.summable_weight_iff
assert_pure_kernel CellularSurface.summable_weight_iff_two_le_genus
assert_pure_kernel CellularSurface.partitionFunction_eq_riemannZeta_genus
assert_pure_kernel CellularSurface.partitionFunction_genus_two
assert_pure_kernel CellularSurface.partitionFunction_eq_of_eulerChar_eq
assert_pure_kernel exists_surface_of_genus
assert_pure_kernel sphere_not_summable
assert_pure_kernel torus_not_summable
assert_pure_kernel octagon_and_decagon_genus_two

end PhysProof.Pregeometry.TwoDimensionalSpinfoam
