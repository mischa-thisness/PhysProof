import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import PhysProof.Algebra.LieGroup.CompactSimple

/-! Dynkin Root Systems — For every Dynkin type an irreducible root system in Euclidean space of that rank with dim − rank roots. Existence of the root systems only: no Lie groups, no uniqueness, no classification. -/

noncomputable section

namespace PhysProof.DynkinRootSystems

theorem exists_rootSystem_of_finset {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {κ : Type*} {r : ℕ} (T : Finset E) (h : E) (b : κ → E)
    (hhT : h ∈ T) (hbT : ∀ i, b i ∈ T) (hbh : ∀ i, inner ℝ (b i) h ≠ (0 : ℝ))
    (hspan : ∀ v ∈ T, v ∈ Submodule.span ℝ (Set.range b))
    (hr : Module.finrank ℝ (Submodule.span ℝ (Set.range b)) = r)
    (h0 : ∀ v ∈ T, v ≠ 0) (h2 : ∀ v ∈ T, (2 : ℝ) • v ∉ T)
    (hrefl : ∀ a ∈ T, ∀ v ∈ T, ∃ n : ℤ,
      2 * inner ℝ v a = (n : ℝ) * inner ℝ a a ∧ v - (n : ℝ) • a ∈ T) :
    ∃ Φ : RootSystem (EuclideanSpace ℝ (Fin r)), Φ.IsIrreducible ∧ Φ.roots.card = T.card := by
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range b)
  let e : OrthonormalBasis (Fin r) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hr)
  let L : EuclideanSpace ℝ (Fin r) →ₗᵢ[ℝ] E := W.subtypeₗᵢ.comp e.repr.symm.toLinearIsometry
  have hL : ∀ v ∈ T, ∃ x, L x = v := fun v hv => ⟨e.repr ⟨v, hspan v hv⟩, by simp [L]⟩
  have hLW : ∀ x, L x ∈ Submodule.span ℝ (Set.range b) := fun x => (e.repr.symm x).2
  have hin : ∀ x y, inner ℝ (L x) (L y) = (inner ℝ x y : ℝ) := L.inner_map_map
  have hq : ∀ v ∈ T, (inner ℝ v v : ℝ) ≠ 0 := fun v hv => inner_self_ne_zero.mpr (h0 v hv)
  let R : Finset (EuclideanSpace ℝ (Fin r)) := T.preimage L L.injective.injOn
  have hR : ∀ x, x ∈ R ↔ L x ∈ T := fun x => Finset.mem_preimage
  have hcard : R.card = T.card := by
    refine Finset.card_nbij L (fun x hx => (hR x).1 hx) L.injective.injOn ?_
    intro v hv
    obtain ⟨x, hx⟩ := hL v hv
    exact ⟨x, (hR x).2 (by rw [hx]; exact hv), hx⟩
  have h2' : ∀ v ∈ T, (-2 : ℝ) • v ∉ T := by
    intro v hv hn
    obtain ⟨n, hn1, hn2⟩ := hrefl v hv _ hn
    rw [real_inner_smul_left] at hn1
    have hn3 : (n : ℝ) = -4 := by
      have := mul_right_cancel₀ (hq v hv) (show (2 * (-2) : ℝ) * inner ℝ v v = n * inner ℝ v v by
        rw [← hn1]; ring)
      linarith
    refine h2 v hv ?_
    have h3 : (-2 : ℝ) • v - (n : ℝ) • v = (2 : ℝ) • v := by
      rw [hn3, ← sub_smul]; norm_num
    rw [h3] at hn2
    exact hn2
  have hsolve : ∀ a ∈ R, ∀ v ∈ R, ∃ n : ℤ,
      (2 * inner ℝ v a / inner ℝ a a : ℝ) = n ∧ v - (n : ℝ) • a ∈ R := by
    intro a ha v hv
    obtain ⟨n, hn1, hn2⟩ := hrefl _ ((hR a).1 ha) _ ((hR v).1 hv)
    have hqa := hq _ ((hR a).1 ha)
    rw [hin] at hqa
    rw [hin, hin] at hn1
    refine ⟨n, (div_eq_iff hqa).2 hn1, (hR _).2 ?_⟩
    rw [map_sub, map_smul]
    exact hn2
  let Φ : RootSystem (EuclideanSpace ℝ (Fin r)) :=
    { roots := R
      roots_nonzero := by
        intro a ha h
        apply h0 _ ((hR a).1 ha)
        rw [h, map_zero]
      roots_span := by
        rw [eq_top_iff]
        intro x _
        have h1 : Submodule.span ℝ (Set.range b) ≤
            (Submodule.span ℝ (R : Set (EuclideanSpace ℝ (Fin r)))).map L.toLinearMap := by
          rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          obtain ⟨y, hy⟩ := hL _ (hbT i)
          exact Submodule.mem_map.2
            ⟨y, Submodule.subset_span ((hR y).2 (by rw [hy]; exact hbT i)), hy⟩
        obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.1 (h1 (hLW x))
        have : z = x := L.injective hzx
        rw [← this]
        exact hz
      reduced := by
        intro a ha c hc
        have ha' := (hR a).1 ha
        have hc' := (hR _).1 hc
        rw [map_smul] at hc'
        have hqa := hq _ ha'
        obtain ⟨n, hn, -⟩ := hrefl _ ha' _ hc'
        obtain ⟨m, hm, -⟩ := hrefl _ hc' _ ha'
        have hc0 : c ≠ 0 := by
          rintro rfl
          exact h0 _ hc' (zero_smul _ _)
        rw [real_inner_smul_left] at hn
        rw [real_inner_smul_left, real_inner_smul_right] at hm
        have e1 : 2 * c = n := mul_right_cancel₀ hqa (by linarith)
        have e2 : 2 = m * c := by
          apply mul_right_cancel₀ hqa
          apply mul_right_cancel₀ hc0
          linarith
        have e3 : n * m = 4 := by
          have : (n : ℝ) * m = 4 := by rw [← e1]; linarith
          exact_mod_cast this
        have hd : n ∣ 4 := ⟨m, e3.symm⟩
        have hle : n ≤ 4 := Int.le_of_dvd (by norm_num) hd
        have hge : -4 ≤ n := by
          have := Int.le_of_dvd (by norm_num) ((neg_dvd).2 hd)
          linarith
        interval_cases n
        · exfalso
          have : c = -2 := by push_cast at e1; linarith
          rw [this] at hc'
          exact h2' _ ha' hc'
        · omega
        · right; push_cast at e1; linarith
        · exfalso
          have : c = -(1 / 2) := by push_cast at e1; linarith
          apply h2' _ hc'
          rw [smul_smul, this]
          norm_num
          exact ha'
        · omega
        · exfalso
          have : c = 1 / 2 := by push_cast at e1; linarith
          apply h2 _ hc'
          rw [smul_smul, this]
          norm_num
          exact ha'
        · left; push_cast at e1; linarith
        · omega
        · exfalso
          have : c = 2 := by push_cast at e1; linarith
          rw [this] at hc'
          exact h2 _ ha' hc'
      reflection_stable := by
        intro a ha v hv
        obtain ⟨n, hn1, hn2⟩ := hsolve a ha v hv
        rw [hn1]
        exact hn2
      cartan_integers := by
        intro a ha v hv
        obtain ⟨n, hn1, -⟩ := hsolve a ha v hv
        exact ⟨n, hn1⟩ }
  refine ⟨Φ, ?_, hcard⟩
  obtain ⟨y0, hy0⟩ := hL h hhT
  choose y hy using fun i => hL _ (hbT i)
  have key : ∀ P Q : Finset (EuclideanSpace ℝ (Fin r)), (∀ x, x ∈ R ↔ x ∈ P ∨ x ∈ Q) →
      (∀ x ∈ P, ∀ z ∈ Q, inner ℝ x z = (0 : ℝ)) → y0 ∈ P → Q.Nonempty → False := by
    rintro P Q hPQ ho hyP ⟨q, hqQ⟩
    have h1 : ∀ i, y i ∈ P := by
      intro i
      rcases (hPQ (y i)).1 ((hR _).2 (by rw [hy]; exact hbT i)) with h | h
      · exact h
      · exfalso
        apply hbh i
        rw [← hy i, ← hy0, hin, real_inner_comm]
        exact ho _ hyP _ h
    have h3 : ∀ w ∈ Submodule.span ℝ (Set.range b), inner ℝ w (L q) = (0 : ℝ) := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        rw [← hy i, hin]
        exact ho _ (h1 i) _ hqQ
      | zero => exact inner_zero_left _
      | add x z _ _ hx hz => rw [inner_add_left, hx, hz, add_zero]
      | smul c x _ hx => rw [real_inner_smul_left, hx, mul_zero]
    exact hq _ ((hR q).1 ((hPQ q).2 (Or.inr hqQ))) (h3 _ (hLW q))
  unfold RootSystem.IsIrreducible
  rintro ⟨P, Q, hP, hQ, hU, -, ho⟩
  have hU2 : P ∪ Q = R := hU
  have hU' : ∀ x, x ∈ R ↔ x ∈ P ∨ x ∈ Q := by
    intro x
    rw [← Finset.mem_union, hU2]
  rcases (hU' y0).1 ((hR _).2 (by rw [hy0]; exact hhT)) with h | h
  · exact key P Q hU' ho h hQ
  · exact key Q P (fun x => (hU' x).trans or_comm)
      (fun x hx z hz => by rw [real_inner_comm]; exact ho z hz x hx) h hP

def ip {ι : Type*} [Fintype ι] (v w : ι → ℤ) : ℤ := ∑ i, v i * w i

section Pairing

variable {ι : Type*} [Fintype ι]

theorem ip_comm (v w : ι → ℤ) : ip v w = ip w v :=
  Finset.sum_congr rfl fun i _ => mul_comm (v i) (w i)

theorem ip_add_left (v w x : ι → ℤ) : ip (v + w) x = ip v x + ip w x := by
  simp only [ip, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem ip_sub_left (v w x : ι → ℤ) : ip (v - w) x = ip v x - ip w x := by
  simp only [ip, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem ip_smul_left (n : ℤ) (v x : ι → ℤ) : ip (n • v) x = n * ip v x := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem ip_smul_right (n : ℤ) (v x : ι → ℤ) : ip v (n • x) = n * ip v x := by
  rw [ip_comm, ip_smul_left, ip_comm]

theorem ip_sub_right (v w x : ι → ℤ) : ip x (v - w) = ip x v - ip x w := by
  rw [ip_comm, ip_sub_left, ip_comm v, ip_comm w]

theorem ip_add_right (v w x : ι → ℤ) : ip x (v + w) = ip x v + ip x w := by
  rw [ip_comm, ip_add_left, ip_comm v, ip_comm w]

theorem ip_single_left [DecidableEq ι] (i : ι) (s : ℤ) (x : ι → ℤ) :
    ip (Pi.single i s) x = s * x i := by
  unfold ip
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem ip_self_nonneg (v : ι → ℤ) : 0 ≤ ip v v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem eq_zero_of_ip_self (v : ι → ℤ) (h : ip v v = 0) : v = 0 := by
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (v i)).1 h i
    (Finset.mem_univ i)
  exact mul_self_eq_zero.1 this

theorem ip_reflect (a v : ι → ℤ) (n : ℤ) (h : 2 * ip v a = n * ip a a) :
    ip (v - n • a) (v - n • a) = ip v v := by
  rw [ip_sub_left, ip_sub_right, ip_sub_right, ip_smul_left, ip_smul_left, ip_smul_right,
    ip_smul_right, ip_comm a v]
  linear_combination (-n) * h

theorem ip_two_smul (v : ι → ℤ) : ip ((2 : ℤ) • v) ((2 : ℤ) • v) = 4 * ip v v := by
  rw [ip_smul_left, ip_smul_right]; ring

def toE (v : ι → ℤ) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => (v i : ℝ)

theorem toE_apply (v : ι → ℤ) (i : ι) : toE v i = (v i : ℝ) := rfl

theorem toE_injective : Function.Injective (toE : (ι → ℤ) → EuclideanSpace ℝ ι) := by
  intro v w h
  funext i
  have h1 : toE v i = toE w i := by rw [h]
  rw [toE_apply, toE_apply] at h1
  exact_mod_cast h1

theorem inner_toE (v w : ι → ℤ) : inner ℝ (toE v) (toE w) = (ip v w : ℝ) := by
  rw [PiLp.inner_apply]
  unfold ip
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toE_apply, toE_apply]
  simp [mul_comm]

theorem toE_smul (n : ℤ) (v : ι → ℤ) : toE (n • v) = (n : ℝ) • toE v := by
  ext i
  simp [toE_apply]

theorem toE_sub (v w : ι → ℤ) : toE (v - w) = toE v - toE w := by
  ext i
  simp [toE_apply]

theorem toE_add (v w : ι → ℤ) : toE (v + w) = toE v + toE w := by
  ext i
  simp [toE_apply]

theorem exists_rootSystem_of_int {κ : Type*} {r : ℕ} (S : Finset (ι → ℤ)) (h : ι → ℤ)
    (b : κ → ι → ℤ) (hh : h ∈ S) (hb : ∀ i, b i ∈ S) (hbh : ∀ i, ip (b i) h ≠ 0)
    (hspan : ∀ v ∈ S, toE v ∈ Submodule.span ℝ (Set.range fun i => toE (b i)))
    (hr : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => toE (b i))) = r)
    (h0 : ∀ v ∈ S, ip v v ≠ 0) (h2 : ∀ v ∈ S, (2 : ℤ) • v ∉ S)
    (hrefl : ∀ a ∈ S, ∀ v ∈ S, ∃ n : ℤ, 2 * ip v a = n * ip a a ∧ v - n • a ∈ S) :
    ∃ Φ : RootSystem (EuclideanSpace ℝ (Fin r)), Φ.IsIrreducible ∧ Φ.roots.card = S.card := by
  have hmem : ∀ v, toE v ∈ S.map ⟨toE, toE_injective⟩ ↔ v ∈ S := by
    intro v
    rw [Finset.mem_map]
    constructor
    · rintro ⟨w, hw, hwv⟩
      rw [← toE_injective hwv]
      exact hw
    · intro hv
      exact ⟨v, hv, rfl⟩
  have hall : ∀ p : EuclideanSpace ℝ ι → Prop, (∀ v ∈ S, p (toE v)) →
      ∀ x ∈ S.map ⟨toE, toE_injective⟩, p x := by
    intro p hp x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hx
    exact hp v hv
  have a1 : ∀ i, inner ℝ (toE (b i)) (toE h) ≠ (0 : ℝ) := by
    intro i
    rw [inner_toE]
    exact_mod_cast hbh i
  have a2 : ∀ x ∈ S.map ⟨toE, toE_injective⟩, x ≠ 0 := by
    refine hall (fun x => x ≠ 0) fun v hv hz => h0 v hv ?_
    have h4 : (ip v v : ℝ) = 0 := by rw [← inner_toE, hz, inner_zero_left]
    exact_mod_cast h4
  have a3 : ∀ x ∈ S.map ⟨toE, toE_injective⟩, (2 : ℝ) • x ∉ S.map ⟨toE, toE_injective⟩ := by
    refine hall (fun x => (2 : ℝ) • x ∉ S.map ⟨toE, toE_injective⟩) fun v hv hz => h2 v hv ?_
    have h4 : toE ((2 : ℤ) • v) = (2 : ℝ) • toE v := by
      rw [toE_smul]
      norm_num
    rw [← hmem, h4]
    exact hz
  have a4 : ∀ x ∈ S.map ⟨toE, toE_injective⟩, ∀ y ∈ S.map ⟨toE, toE_injective⟩, ∃ n : ℤ,
      2 * inner ℝ y x = (n : ℝ) * inner ℝ x x ∧
        y - (n : ℝ) • x ∈ S.map ⟨toE, toE_injective⟩ := by
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hy
    obtain ⟨n, hn1, hn2⟩ := hrefl a ha v hv
    refine ⟨n, ?_, ?_⟩
    · change 2 * inner ℝ (toE v) (toE a) = (n : ℝ) * inner ℝ (toE a) (toE a)
      rw [inner_toE, inner_toE]
      exact_mod_cast hn1
    · change toE v - (n : ℝ) • toE a ∈ S.map ⟨toE, toE_injective⟩
      rw [← toE_smul, ← toE_sub, hmem]
      exact hn2
  obtain ⟨Φ, h1, h3⟩ := exists_rootSystem_of_finset (S.map ⟨toE, toE_injective⟩) (toE h)
    (fun i => toE (b i)) ((hmem h).2 hh) (fun i => (hmem _).2 (hb i)) a1
    (hall (fun x => x ∈ Submodule.span ℝ (Set.range fun i => toE (b i))) hspan) hr a2 a3 a4
  exact ⟨Φ, h1, by rw [h3, Finset.card_map]⟩

theorem span_eq_top_of_single [DecidableEq ι] {κ : Type*} (b : κ → ι → ℤ)
    (h : ∀ i, toE (Pi.single i 1) ∈ Submodule.span ℝ (Set.range fun j => toE (b j))) :
    Submodule.span ℝ (Set.range fun j => toE (b j)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x = ∑ i, x i • toE (Pi.single i 1) := by
    ext j
    simp [toE_apply, Pi.single_apply, WithLp.ofLp_sum]
  rw [hx]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h i)

theorem span_two_smul {κ : Type*} (b : κ → ι → ℤ) :
    Submodule.span ℝ (Set.range fun j => toE ((2 : ℤ) • b j)) =
      Submodule.span ℝ (Set.range fun j => toE (b j)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [toE_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h1 : toE (b i) = (1 / 2 : ℝ) • toE ((2 : ℤ) • b i) := by
      rw [toE_smul, smul_smul]
      norm_num
    simp only [SetLike.mem_coe]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem exists_rootSystem_of_int_top [DecidableEq ι] {κ : Type*} {r : ℕ}
    (hι : Fintype.card ι = r) (S : Finset (ι → ℤ))
    (h : ι → ℤ) (b : κ → ι → ℤ) (hh : h ∈ S) (hb : ∀ i, b i ∈ S) (hbh : ∀ i, ip (b i) h ≠ 0)
    (htop : Submodule.span ℝ (Set.range fun i => toE (b i)) = ⊤)
    (h0 : ∀ v ∈ S, ip v v ≠ 0) (h2 : ∀ v ∈ S, (2 : ℤ) • v ∉ S)
    (hrefl : ∀ a ∈ S, ∀ v ∈ S, ∃ n : ℤ, 2 * ip v a = n * ip a a ∧ v - n • a ∈ S) :
    ∃ Φ : RootSystem (EuclideanSpace ℝ (Fin r)), Φ.IsIrreducible ∧ Φ.roots.card = S.card := by
  refine exists_rootSystem_of_int S h b hh hb hbh (fun v _ => ?_) ?_ h0 h2 hrefl
  · rw [htop]
    exact Submodule.mem_top
  · rw [htop, finrank_top, finrank_euclideanSpace, hι]

end Pairing

section Counting

theorem ip_peel {n : ℕ} (v : Fin n → ℤ) (i : Fin n) :
    ip (v - Pi.single i (v i)) (v - Pi.single i (v i)) = ip v v - v i * v i := by
  rw [ip_sub_left, ip_sub_right, ip_single_left, ip_comm v (Pi.single i (v i)), ip_single_left,
    Pi.sub_apply, Pi.single_eq_same]
  ring

theorem exists_ne_zero_of_ip {n : ℕ} (v : Fin n → ℤ) (h : ip v v ≠ 0) : ∃ i, v i ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  unfold ip
  exact Finset.sum_eq_zero fun i _ => by rw [hc i, zero_mul]

theorem eq_single_of_ip_one {n : ℕ} (v : Fin n → ℤ) (h : ip v v = 1) :
    ∃ i s, (s = 1 ∨ s = -1) ∧ v = Pi.single i s := by
  obtain ⟨i, hi⟩ := exists_ne_zero_of_ip v (by rw [h]; norm_num)
  have h1 : 0 < v i * v i := mul_self_pos.2 hi
  have h2 := ip_peel v i
  have h3 := ip_self_nonneg (v - Pi.single i (v i))
  have h4 : v i * v i = 1 := by omega
  refine ⟨i, v i, mul_self_eq_one_iff.1 h4, ?_⟩
  exact sub_eq_zero.1 (eq_zero_of_ip_self _ (by omega))

theorem eq_add_of_ip_two {n : ℕ} (v : Fin n → ℤ) (h : ip v v = 2) :
    ∃ i j s t, i ≠ j ∧ (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
      v = Pi.single i s + Pi.single j t := by
  obtain ⟨i, hi⟩ := exists_ne_zero_of_ip v (by rw [h]; norm_num)
  have h1 : 0 < v i * v i := mul_self_pos.2 hi
  have h2 := ip_peel v i
  have h3 := ip_self_nonneg (v - Pi.single i (v i))
  have h4 : v i * v i = 1 := by
    have h5 : v i < 2 := by nlinarith
    have h6 : -2 < v i := by nlinarith
    have h7 : v i = 1 ∨ v i = -1 := by omega
    rcases h7 with h7 | h7 <;> rw [h7] <;> norm_num
  obtain ⟨j, t, ht, hw⟩ := eq_single_of_ip_one _ (by rw [h2, h, h4]; norm_num)
  refine ⟨i, j, v i, t, ?_, mul_self_eq_one_iff.1 h4, ht, ?_⟩
  · rintro rfl
    have h8 := congrFun hw i
    rw [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_same, sub_self] at h8
    omega
  · rw [← hw]
    abel

@[irreducible] def unitVecs (n : ℕ) : Finset (Fin n → ℤ) :=
  (Finset.univ ×ˢ ({1, -1} : Finset ℤ)).image fun p : Fin n × ℤ => Pi.single p.1 p.2

theorem mem_unitVecs {n : ℕ} (v : Fin n → ℤ) : v ∈ unitVecs n ↔ ip v v = 1 := by
  unfold unitVecs
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨i, s⟩, hs, rfl⟩
    have hs' : s = 1 ∨ s = -1 := by simpa using hs
    rw [ip_single_left, Pi.single_eq_same]
    rcases hs' with rfl | rfl <;> norm_num
  · intro h
    obtain ⟨i, s, hs, rfl⟩ := eq_single_of_ip_one v h
    exact ⟨(i, s), by simpa using hs, rfl⟩

theorem card_unitVecs (n : ℕ) : (unitVecs n).card = 2 * n := by
  unfold unitVecs
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    Finset.card_pair (by norm_num), mul_comm]
  rintro ⟨i, s⟩ hs ⟨j, t⟩ ht h
  have hs' : s = 1 ∨ s = -1 := by simpa using hs
  have h1 := congrFun h i
  by_cases hij : i = j
  · subst hij
    simp only [Pi.single_eq_same] at h1
    rw [h1]
  · simp only [Pi.single_eq_same, Pi.single_eq_of_ne hij] at h1
    omega

def pairVec {n : ℕ} (p : (Fin n × Fin n) × ℤ) : Fin n → ℤ :=
  Pi.single p.1.1 p.2 + Pi.single p.1.2 (if p.1.1 < p.1.2 then p.2 else -p.2)

@[irreducible] def pairVecs (n : ℕ) : Finset (Fin n → ℤ) :=
  ((Finset.univ : Finset (Fin n)).offDiag ×ˢ ({1, -1} : Finset ℤ)).image pairVec

theorem ip_two_singles {n : ℕ} (i j : Fin n) (s t : ℤ) (hij : i ≠ j) :
    ip (Pi.single i s + Pi.single j t) (Pi.single i s + Pi.single j t) = s * s + t * t := by
  rw [ip_add_left, ip_single_left, ip_single_left, Pi.add_apply, Pi.add_apply, Pi.single_eq_same,
    Pi.single_eq_same, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm, add_zero, zero_add]

theorem mem_pairVecs {n : ℕ} (v : Fin n → ℤ) : v ∈ pairVecs n ↔ ip v v = 2 := by
  unfold pairVecs
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨i, j⟩, s⟩, hs, rfl⟩
    have hs' : i ≠ j ∧ (s = 1 ∨ s = -1) := by simpa using hs
    obtain ⟨hij, hs'⟩ := hs'
    unfold pairVec
    rw [ip_two_singles _ _ _ _ hij]
    rcases hs' with rfl | rfl <;> split_ifs <;> norm_num
  · intro h
    obtain ⟨i, j, s, t, hij, hs, ht, rfl⟩ := eq_add_of_ip_two v h
    have hmem : ∀ (k l : Fin n) (u : ℤ), k ≠ l → (u = 1 ∨ u = -1) →
        ((k, l), u) ∈ (Finset.univ : Finset (Fin n)).offDiag ×ˢ ({1, -1} : Finset ℤ) := by
      intro k l u hkl hu
      simpa using And.intro hkl hu
    by_cases hst : s = t
    · subst hst
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact ⟨((i, j), s), hmem _ _ _ hij hs, by unfold pairVec; rw [ite_eq_left hlt]⟩
      · exact ⟨((j, i), s), hmem _ _ _ hij.symm hs, by
          unfold pairVec; rw [ite_eq_left hgt]; exact add_comm _ _⟩
    · have hts : t = -s := by omega
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact ⟨((j, i), t), hmem _ _ _ hij.symm ht, by
          unfold pairVec
          rw [ite_eq_right (not_lt.2 hlt.le), hts, neg_neg]
          exact add_comm _ _⟩
      · exact ⟨((i, j), s), hmem _ _ _ hij hs, by
          unfold pairVec
          rw [ite_eq_right (not_lt.2 (le_of_lt hgt)), hts]⟩

theorem card_pairVecs (n : ℕ) : (pairVecs n).card = (n * n - n) * 2 := by
  unfold pairVecs
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.offDiag_card, Finset.card_univ,
    Fintype.card_fin, Finset.card_pair (by norm_num)]
  rintro ⟨⟨i, j⟩, s⟩ hs ⟨⟨k, l⟩, t⟩ ht h
  have hs' : i ≠ j ∧ (s = 1 ∨ s = -1) := by simpa using hs
  have ht' : k ≠ l ∧ (t = 1 ∨ t = -1) := by simpa using ht
  obtain ⟨hij, hs'⟩ := hs'
  obtain ⟨hkl, ht'⟩ := ht'
  have hi := congrFun h i
  have hj := congrFun h j
  simp only [pairVec, Pi.add_apply, Pi.single_apply, ite_eq_right hij, ite_eq_right hij.symm, ite_true] at hi hj
  have hik : i = k ∨ i = l := by
    by_contra hc
    push Not at hc
    rw [ite_eq_right hc.1, ite_eq_right hc.2] at hi
    omega
  have hjk : j = k ∨ j = l := by
    by_contra hc
    push Not at hc
    rw [ite_eq_right hc.1, ite_eq_right hc.2] at hj
    split_ifs at hj <;> omega
  rcases hik with rfl | rfl
  · rcases hjk with rfl | rfl
    · exact absurd rfl hij
    · rw [ite_eq_left rfl, ite_eq_right hij, add_zero, add_zero] at hi
      rw [hi]
  · rcases hjk with rfl | rfl
    · exfalso
      rw [ite_eq_right hij, ite_eq_left rfl, zero_add, add_zero] at hi
      rw [ite_eq_left rfl, ite_eq_right hij.symm, zero_add, add_zero] at hj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [ite_eq_right (not_lt.2 hlt.le)] at hi
        rw [ite_eq_left hlt] at hj
        omega
      · rw [ite_eq_left hgt] at hi
        rw [ite_eq_right (not_lt.2 (le_of_lt hgt))] at hj
        omega
    · exact absurd rfl hij

@[irreducible] def diffVecs (n : ℕ) : Finset (Fin n → ℤ) :=
  (Finset.univ : Finset (Fin n)).offDiag.image fun p => Pi.single p.1 1 - Pi.single p.2 1

theorem mem_diffVecs {n : ℕ} (v : Fin n → ℤ) :
    v ∈ diffVecs n ↔ ip v v = 2 ∧ ∑ i, v i = 0 := by
  unfold diffVecs
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨i, j⟩, hs, rfl⟩
    have hij : i ≠ j := by simpa using hs
    constructor
    · have h1 : (Pi.single i 1 - Pi.single j 1 : Fin n → ℤ) =
          Pi.single i 1 + Pi.single j (-1) := by
        rw [Pi.single_neg, sub_eq_add_neg]
      simp only [h1]
      rw [ip_two_singles _ _ _ _ hij]
      norm_num
    · simp [Finset.sum_sub_distrib]
  · rintro ⟨h, h0⟩
    obtain ⟨i, j, s, t, hij, hs, ht, rfl⟩ := eq_add_of_ip_two v h
    have hst : s + t = 0 := by
      simpa [Finset.sum_add_distrib] using h0
    rcases hs with rfl | rfl
    · refine ⟨(i, j), by simpa using hij, ?_⟩
      have : t = -1 := by omega
      rw [this, Pi.single_neg, ← sub_eq_add_neg]
    · refine ⟨(j, i), by simpa using hij.symm, ?_⟩
      have : t = 1 := by omega
      rw [this, Pi.single_neg, add_comm, ← sub_eq_add_neg]

theorem diffVecs_injOn (n : ℕ) :
    Set.InjOn (fun p : Fin n × Fin n => (Pi.single p.1 1 - Pi.single p.2 1 : Fin n → ℤ))
      ((Finset.univ : Finset (Fin n)).offDiag : Set (Fin n × Fin n)) := by
  rintro ⟨i, j⟩ hs ⟨k, l⟩ ht h
  have hij : i ≠ j := by simpa using hs
  have hi := congrFun h i
  have hj := congrFun h j
  simp only [Pi.sub_apply, Pi.single_apply, ite_eq_right hij, ite_eq_right hij.symm, ite_true] at hi hj
  have hik : i = k := by
    by_contra hc
    rw [ite_eq_right hc] at hi
    split_ifs at hi <;> omega
  have hjl : j = l := by
    by_contra hc
    rw [ite_eq_right hc] at hj
    split_ifs at hj <;> omega
  rw [hik, hjl]

theorem card_diffVecs (n : ℕ) : (diffVecs n).card = n * n - n := by
  unfold diffVecs
  rw [Finset.card_image_of_injOn (diffVecs_injOn n), Finset.offDiag_card, Finset.card_univ,
    Fintype.card_fin]

theorem two_smul_injective (n : ℕ) :
    Function.Injective fun v : Fin n → ℤ => (2 : ℤ) • v := by
  intro v w h
  funext i
  have h1 := congrFun h i
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  omega

def signVec {n : ℕ} (s : Finset (Fin n)) : Fin n → ℤ := fun i => if i ∈ s then 1 else -1

theorem signVec_injective (n : ℕ) : Function.Injective (signVec : Finset (Fin n) → Fin n → ℤ) := by
  intro s t h
  ext i
  have h1 := congrFun h i
  unfold signVec at h1
  split_ifs at h1 with h2 h3 h3 <;> simp_all

theorem signVec_mul_self {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    signVec s i * signVec s i = 1 := by
  unfold signVec
  split_ifs <;> norm_num

theorem signVec_eq {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    signVec s i = 1 ∨ signVec s i = -1 := mul_self_eq_one_iff.1 (signVec_mul_self s i)

theorem ip_signVec {n : ℕ} (s : Finset (Fin n)) : ip (signVec s) (signVec s) = n := by
  unfold ip
  simp [signVec_mul_self]

theorem sum_signVec {n : ℕ} (s : Finset (Fin n)) : ∑ i, signVec s i = 2 * s.card - n := by
  have h1 : ∀ i, signVec s i = 2 * (if i ∈ s then 1 else 0) - 1 := by
    intro i
    unfold signVec
    split_ifs <;> norm_num
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

theorem exists_signVec {n : ℕ} (v : Fin n → ℤ) (h : ∀ i, v i * v i = 1) :
    ∃ s, signVec s = v := by
  refine ⟨Finset.univ.filter fun i => v i = 1, ?_⟩
  funext i
  unfold signVec
  rcases mul_self_eq_one_iff.1 (h i) with h1 | h1 <;> simp [h1]

theorem ip_sub_smul_even {n : ℕ} (v a : Fin n → ℤ) (m : ℤ) (hv : ∀ i, 2 ∣ v i)
    (hm : 2 ∣ m) (i : Fin n) : 2 ∣ (v - m • a) i := by
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact dvd_sub (hv i) (Dvd.dvd.mul_right hm _)

end Counting

section Classical

theorem card_arith (n : ℕ) : n * n - n = n * (n - 1) := by
  rw [Nat.mul_sub, Nat.mul_one]

theorem card_arith_BC (n : ℕ) (hn : 1 ≤ n) :
    2 * n + n * (n - 1) * 2 + n = n * (2 * n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  ring

def hubFamily {n : ℕ} (z : Fin n) (u : Fin n → ℤ) (i : Fin n) : Fin n → ℤ :=
  if i = z then u else Pi.single z 1 + Pi.single i 1

theorem span_hubFamily {n : ℕ} (z : Fin n) (u : Fin n → ℤ)
    (hz : toE (Pi.single z 1) ∈ Submodule.span ℝ (Set.range fun i => toE (hubFamily z u i))) :
    Submodule.span ℝ (Set.range fun i => toE (hubFamily z u i)) = ⊤ := by
  apply span_eq_top_of_single
  intro i
  by_cases hi : i = z
  · rw [hi]
    exact hz
  · have h1 : toE (Pi.single i 1) = toE (hubFamily z u i) - toE (Pi.single z 1) := by
      unfold hubFamily
      rw [ite_eq_right hi, toE_add, add_sub_cancel_left]
    rw [h1]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨i, rfl⟩) hz

theorem span_hubB {n : ℕ} (z : Fin n) :
    Submodule.span ℝ (Set.range fun i => toE (hubFamily z (Pi.single z 1) i)) = ⊤ := by
  apply span_hubFamily
  exact Submodule.subset_span ⟨z, by simp [hubFamily]⟩

theorem span_hubC {n : ℕ} (z : Fin n) :
    Submodule.span ℝ (Set.range fun i => toE (hubFamily z ((2 : ℤ) • Pi.single z 1) i)) = ⊤ := by
  apply span_hubFamily
  have h1 : toE (Pi.single z 1) =
      (1 / 2 : ℝ) • toE (hubFamily z ((2 : ℤ) • Pi.single z 1) z) := by
    unfold hubFamily
    rw [ite_eq_left rfl, toE_smul, smul_smul]
    norm_num
  rw [h1]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, rfl⟩)

theorem span_hubD {n : ℕ} (z w : Fin n) (hwz : w ≠ z) :
    Submodule.span ℝ
      (Set.range fun i => toE (hubFamily z (Pi.single z 1 - Pi.single w 1) i)) = ⊤ := by
  apply span_hubFamily
  have h1 : toE (Pi.single z 1) =
      (1 / 2 : ℝ) • (toE (hubFamily z (Pi.single z 1 - Pi.single w 1) z) +
        toE (hubFamily z (Pi.single z 1 - Pi.single w 1) w)) := by
    unfold hubFamily
    rw [ite_eq_left rfl, ite_eq_right hwz, toE_sub, toE_add, sub_add_add_cancel, ← two_smul ℝ, smul_smul]
    norm_num
  rw [h1]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.subset_span ⟨z, rfl⟩)
    (Submodule.subset_span ⟨w, rfl⟩))

theorem ip_hubFamily {n : ℕ} (z i : Fin n) (u h : Fin n → ℤ) (hi : i ≠ z) :
    ip (hubFamily z u i) h = h z + h i := by
  unfold hubFamily
  rw [ite_eq_right hi, ip_add_left, ip_single_left, ip_single_left, one_mul, one_mul]

theorem ip_hubFamily_self {n : ℕ} (z i : Fin n) (u : Fin n → ℤ) (hi : i ≠ z) :
    ip (hubFamily z u i) (hubFamily z u i) = 2 := by
  unfold hubFamily
  rw [ite_eq_right hi, ip_two_singles _ _ _ _ hi.symm]
  norm_num

def rootsB (n : ℕ) : Finset (Fin n → ℤ) := unitVecs n ∪ pairVecs n

theorem mem_rootsB {n : ℕ} (v : Fin n → ℤ) : v ∈ rootsB n ↔ ip v v = 1 ∨ ip v v = 2 := by
  unfold rootsB
  rw [Finset.mem_union, mem_unitVecs, mem_pairVecs]

theorem card_rootsB (n : ℕ) : (rootsB n).card = 2 * n + (n * n - n) * 2 := by
  unfold rootsB
  rw [Finset.card_union_of_disjoint, card_unitVecs, card_pairVecs]
  rw [Finset.disjoint_left]
  intro v h1 h2
  rw [mem_unitVecs] at h1
  rw [mem_pairVecs] at h2
  omega

theorem exists_rootSystem_of_type_B (n : ℕ) (hn : 1 ≤ n) :
    ∃ Φ : RootSystem (EuclideanSpace ℝ (Fin n)),
      Φ.IsIrreducible ∧ Φ.roots.card + n = n * (2 * n + 1) := by
  let z : Fin n := ⟨0, hn⟩
  have hz : ip (Pi.single z 1) (Pi.single z 1) = 1 := by
    rw [ip_single_left, Pi.single_eq_same, one_mul]
  obtain ⟨Φ, h1, h2⟩ := exists_rootSystem_of_int_top (Fintype.card_fin n) (rootsB n)
    (Pi.single z 1) (hubFamily z (Pi.single z 1)) ((mem_rootsB _).2 (Or.inl hz))
    (by
      intro i
      rw [mem_rootsB]
      by_cases hi : i = z
      · left
        rw [hubFamily, ite_eq_left hi, hz]
      · right
        exact ip_hubFamily_self z i _ hi)
    (by
      intro i
      by_cases hi : i = z
      · rw [hubFamily, ite_eq_left hi, hz]
        norm_num
      · rw [ip_hubFamily z i _ _ hi, Pi.single_eq_same, Pi.single_eq_of_ne hi]
        norm_num)
    (span_hubB z)
    (by
      intro v hv
      rw [mem_rootsB] at hv
      omega)
    (by
      intro v hv h
      rw [mem_rootsB] at hv
      rw [mem_rootsB, ip_two_smul] at h
      omega)
    (by
      intro a ha v hv
      rw [mem_rootsB] at ha hv
      rcases ha with ha | ha
      · have h1 : 2 * ip v a = (2 * ip v a) * ip a a := by rw [ha, mul_one]
        exact ⟨2 * ip v a, h1, by rw [mem_rootsB, ip_reflect a v _ h1]; exact hv⟩
      · have h1 : 2 * ip v a = ip v a * ip a a := by rw [ha, mul_comm]
        exact ⟨ip v a, h1, by rw [mem_rootsB, ip_reflect a v _ h1]; exact hv⟩)
  refine ⟨Φ, h1, ?_⟩
  rw [h2, card_rootsB, card_arith n, card_arith_BC n hn]

def rootsC (n : ℕ) : Finset (Fin n → ℤ) :=
  (unitVecs n).image (fun v => (2 : ℤ) • v) ∪ pairVecs n

theorem exists_eq_two_smul {n : ℕ} (v : Fin n → ℤ) (h : ∀ i, 2 ∣ v i) :
    ∃ u : Fin n → ℤ, v = (2 : ℤ) • u := by
  choose u hu using h
  exact ⟨u, funext hu⟩

theorem mem_rootsC {n : ℕ} (v : Fin n → ℤ) :
    v ∈ rootsC n ↔ (ip v v = 4 ∧ ∀ i, 2 ∣ v i) ∨ ip v v = 2 := by
  unfold rootsC
  rw [Finset.mem_union, mem_pairVecs, Finset.mem_image]
  refine or_congr_left ?_
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_unitVecs] at hu
    refine ⟨by rw [ip_two_smul, hu]; norm_num, fun i => ⟨u i, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨u, rfl⟩ := exists_eq_two_smul v h2
    rw [ip_two_smul] at h1
    exact ⟨u, (mem_unitVecs u).2 (by omega), rfl⟩

theorem card_rootsC (n : ℕ) : (rootsC n).card = 2 * n + (n * n - n) * 2 := by
  unfold rootsC
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (two_smul_injective n),
    card_unitVecs, card_pairVecs]
  rw [Finset.disjoint_left]
  intro v h1 h2
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h1
  rw [mem_unitVecs] at hu
  rw [mem_pairVecs, ip_two_smul] at h2
  omega

theorem exists_rootSystem_of_type_C (n : ℕ) (hn : 1 ≤ n) :
    ∃ Φ : RootSystem (EuclideanSpace ℝ (Fin n)),
      Φ.IsIrreducible ∧ Φ.roots.card + n = n * (2 * n + 1) := by
  let z : Fin n := ⟨0, hn⟩
  have hz : ip ((2 : ℤ) • Pi.single z 1) ((2 : ℤ) • Pi.single z 1) = 4 := by
    rw [ip_two_smul, ip_single_left, Pi.single_eq_same]
    norm_num
  have hzm : (2 : ℤ) • Pi.single z 1 ∈ rootsC n :=
    (mem_rootsC _).2 (Or.inl ⟨hz, fun i => ⟨(Pi.single z 1 : Fin n → ℤ) i, rfl⟩⟩)
  obtain ⟨Φ, h1, h2⟩ := exists_rootSystem_of_int_top (Fintype.card_fin n) (rootsC n)
    ((2 : ℤ) • Pi.single z 1) (hubFamily z ((2 : ℤ) • Pi.single z 1)) hzm
    (by
      intro i
      by_cases hi : i = z
      · rw [hubFamily, ite_eq_left hi]
        exact hzm
      · rw [mem_rootsC]
        right
        exact ip_hubFamily_self z i _ hi)
    (by
      intro i
      by_cases hi : i = z
      · rw [hubFamily, ite_eq_left hi, hz]
        norm_num
      · rw [ip_hubFamily z i _ _ hi, Pi.smul_apply, Pi.smul_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne hi]
        norm_num)
    (span_hubC z)
    (by
      intro v hv
      rw [mem_rootsC] at hv
      omega)
    (by
      intro v hv h
      rw [mem_rootsC] at hv
      rw [mem_rootsC, ip_two_smul] at h
      omega)
    (by
      intro a ha v hv
      rw [mem_rootsC] at ha hv
      rcases ha with ⟨ha, ha2⟩ | ha
      · obtain ⟨u, rfl⟩ := exists_eq_two_smul a ha2
        have h1 : 2 * ip v ((2 : ℤ) • u) = ip v u * ip ((2 : ℤ) • u) ((2 : ℤ) • u) := by
          rw [ha, ip_smul_right]
          ring
        refine ⟨ip v u, h1, ?_⟩
        rw [mem_rootsC, ip_reflect _ v _ h1]
        refine hv.imp_left fun hv' => ⟨hv'.1, fun i => ?_⟩
        rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        exact dvd_sub (hv'.2 i) ⟨ip v u * u i, by ring⟩
      · have h1 : 2 * ip v a = ip v a * ip a a := by rw [ha, mul_comm]
        refine ⟨ip v a, h1, ?_⟩
        rw [mem_rootsC, ip_reflect a v _ h1]
        refine hv.imp_left fun hv' => ⟨hv'.1, ip_sub_smul_even v a _ hv'.2 ?_⟩
        exact Finset.dvd_sum fun i _ => Dvd.dvd.mul_right (hv'.2 i) _)
  refine ⟨Φ, h1, ?_⟩
  rw [h2, card_rootsC, card_arith n, card_arith_BC n hn]

theorem ip_hubD_ne_zero {n : ℕ} (z w x i : Fin n) (hwz : w ≠ z) (hxz : x ≠ z) (hwx : w ≠ x) :
    ip (hubFamily z (Pi.single z 1 - Pi.single w 1) i) (Pi.single z 1 + Pi.single x 1) ≠ 0 := by
  by_cases hi : i = z
  · rw [hubFamily, ite_eq_left hi, ip_sub_left, ip_single_left, ip_single_left, Pi.add_apply,
      Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hxz.symm, Pi.single_eq_of_ne hwz,
      Pi.single_eq_of_ne hwx]
    norm_num
  · rw [ip_hubFamily z i _ _ hi, Pi.add_apply, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hxz.symm, Pi.single_eq_of_ne hi, Pi.single_apply]
    split_ifs <;> norm_num

theorem ip_hubD_self {n : ℕ} (z w i : Fin n) (hwz : w ≠ z) :
    ip (hubFamily z (Pi.single z 1 - Pi.single w 1) i)
      (hubFamily z (Pi.single z 1 - Pi.single w 1) i) = 2 := by
  by_cases hi : i = z
  · have h1 : (Pi.single z 1 - Pi.single w 1 : Fin n → ℤ) =
        Pi.single z 1 + Pi.single w (-1) := by
      rw [Pi.single_neg, sub_eq_add_neg]
    rw [hubFamily, ite_eq_left hi, h1, ip_two_singles _ _ _ _ hwz.symm]
    norm_num
  · exact ip_hubFamily_self z i _ hi

theorem exists_rootSystem_of_type_D (n : ℕ) (hn : 3 ≤ n) :
    ∃ Φ : RootSystem (EuclideanSpace ℝ (Fin n)),
      Φ.IsIrreducible ∧ Φ.roots.card + n = n * (2 * n - 1) := by
  let z : Fin n := ⟨0, by omega⟩
  let w : Fin n := ⟨1, by omega⟩
  let x : Fin n := ⟨2, by omega⟩
  have hwz : w ≠ z := by simp [w, z]
  have hxz : x ≠ z := by simp [x, z]
  have hwx : w ≠ x := by simp [w, x]
  obtain ⟨Φ, h1, h2⟩ := exists_rootSystem_of_int_top (Fintype.card_fin n) (pairVecs n)
    (Pi.single z 1 + Pi.single x 1) (hubFamily z (Pi.single z 1 - Pi.single w 1))
    ((mem_pairVecs _).2 (by rw [ip_two_singles _ _ _ _ hxz.symm]; norm_num))
    (fun i => (mem_pairVecs _).2 (ip_hubD_self z w i hwz))
    (fun i => ip_hubD_ne_zero z w x i hwz hxz hwx)
    (span_hubD z w hwz)
    (by
      intro v hv
      rw [mem_pairVecs] at hv
      omega)
    (by
      intro v hv h
      rw [mem_pairVecs] at hv
      rw [mem_pairVecs, ip_two_smul] at h
      omega)
    (by
      intro a ha v hv
      rw [mem_pairVecs] at ha hv
      have h1 : 2 * ip v a = ip v a * ip a a := by rw [ha, mul_comm]
      exact ⟨ip v a, h1, by rw [mem_pairVecs, ip_reflect a v _ h1]; exact hv⟩)
  refine ⟨Φ, h1, ?_⟩
  rw [h2, card_pairVecs, card_arith n]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h4 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [h4, Nat.add_sub_cancel]
  ring

def diffFamily (n : ℕ) (i : Fin n) : Fin (n + 1) → ℤ :=
  Pi.single i.castSucc 1 - Pi.single (Fin.last n) 1

theorem diffFamily_castSucc {n : ℕ} (i j : Fin n) :
    diffFamily n i j.castSucc = if j = i then 1 else 0 := by
  unfold diffFamily
  rw [Pi.sub_apply, Pi.single_eq_of_ne (Fin.castSucc_lt_last j).ne, sub_zero, Pi.single_apply]
  simp only [Fin.castSucc_inj]

theorem diffFamily_last {n : ℕ} (i : Fin n) : diffFamily n i (Fin.last n) = -1 := by
  unfold diffFamily
  rw [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne', zero_sub]

theorem mem_span_diffFamily {n : ℕ} (v : Fin (n + 1) → ℤ) (hv : ∑ i, v i = 0) :
    toE v ∈ Submodule.span ℝ (Set.range fun i => toE (diffFamily n i)) := by
  have h1 : toE v = ∑ i, (v i.castSucc : ℝ) • toE (diffFamily n i) := by
    ext j
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      PiLp.smul_apply, toE_apply, smul_eq_mul]
    induction j using Fin.lastCases with
    | last =>
      simp only [diffFamily_last]
      rw [Fin.sum_univ_castSucc] at hv
      have h2 : (∑ i : Fin n, (v i.castSucc : ℝ)) + (v (Fin.last n) : ℝ) = 0 := by
        exact_mod_cast hv
      push_cast
      rw [← Finset.sum_mul]
      linarith
    | cast j =>
      simp only [diffFamily_castSucc]
      simp
  rw [h1]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem finrank_span_diffFamily (n : ℕ) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => toE (diffFamily n i))) = n := by
  have h1 : LinearIndependent ℝ fun i => toE (diffFamily n i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h2 : (∑ i, g i • toE (diffFamily n i)) j.castSucc =
        (0 : EuclideanSpace ℝ (Fin (n + 1))) j.castSucc := by rw [hg]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      PiLp.smul_apply, toE_apply, smul_eq_mul, diffFamily_castSucc] at h2
    simpa using h2
  rw [finrank_span_eq_card h1, Fintype.card_fin]

theorem ip_diffFamily {n : ℕ} (i j : Fin n) :
    ip (diffFamily n i) (diffFamily n j) = (if i = j then 1 else 0) + 1 := by
  conv_lhs => rw [diffFamily.eq_1 n i]
  rw [ip_sub_left, ip_single_left, ip_single_left, diffFamily_castSucc, diffFamily_last]
  ring

theorem ip_diffFamily_ne_zero {n : ℕ} (i j : Fin n) :
    ip (diffFamily n i) (diffFamily n j) ≠ 0 := by
  rw [ip_diffFamily]
  split_ifs <;> norm_num

theorem diffFamily_mem {n : ℕ} (i : Fin n) : diffFamily n i ∈ diffVecs (n + 1) := by
  rw [mem_diffVecs]
  refine ⟨by rw [ip_diffFamily, ite_eq_left rfl]; norm_num, ?_⟩
  rw [Fin.sum_univ_castSucc, diffFamily_last]
  simp [diffFamily_castSucc]

theorem sum_sub_smul_eq_zero {n : ℕ} (v a : Fin n → ℤ) (m : ℤ) (hv : ∑ i, v i = 0)
    (ha : ∑ i, a i = 0) : ∑ i, (v - m • a) i = 0 := by
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hv, ha, mul_zero, sub_zero]

theorem exists_rootSystem_of_type_A (n : ℕ) (hn : 1 ≤ n) :
    ∃ Φ : RootSystem (EuclideanSpace ℝ (Fin n)),
      Φ.IsIrreducible ∧ Φ.roots.card + n = n * (n + 2) := by
  let z : Fin n := ⟨0, hn⟩
  obtain ⟨Φ, h1, h2⟩ := exists_rootSystem_of_int (diffVecs (n + 1)) (diffFamily n z)
    (diffFamily n) (diffFamily_mem z) diffFamily_mem (fun i => ip_diffFamily_ne_zero i z)
    (fun v hv => mem_span_diffFamily v ((mem_diffVecs v).1 hv).2) (finrank_span_diffFamily n)
    (by
      intro v hv
      rw [mem_diffVecs] at hv
      omega)
    (by
      intro v hv h
      rw [mem_diffVecs] at hv
      rw [mem_diffVecs, ip_two_smul] at h
      omega)
    (by
      intro a ha v hv
      rw [mem_diffVecs] at ha hv
      have h1 : 2 * ip v a = ip v a * ip a a := by rw [ha.1, mul_comm]
      exact ⟨ip v a, h1, by
        rw [mem_diffVecs, ip_reflect a v _ h1]
        exact ⟨hv.1, sum_sub_smul_eq_zero v a _ hv.2 ha.2⟩⟩)
  refine ⟨Φ, h1, ?_⟩
  rw [h2, card_diffVecs, card_arith (n + 1), Nat.add_sub_cancel]
  ring

end Classical

section Exceptional

def IsParity {n : ℕ} (v : Fin n → ℤ) (x : ℤ) (p : Fin n → ℤ) : Prop := ∀ i, v i = x + 2 * p i

theorem isParity_two_smul {n : ℕ} (u : Fin n → ℤ) : IsParity ((2 : ℤ) • u) 0 u := by
  intro i
  rw [Pi.smul_apply, smul_eq_mul, zero_add]

theorem exists_isParity_signVec {n : ℕ} (s : Finset (Fin n)) : ∃ p, IsParity (signVec s) 1 p := by
  refine ⟨fun i => if i ∈ s then 0 else -1, fun i => ?_⟩
  unfold signVec
  dsimp only
  split_ifs <;> norm_num

theorem IsParity.sub_smul {n : ℕ} {v a : Fin n → ℤ} {x y : ℤ} {p q : Fin n → ℤ}
    (hv : IsParity v x p) (ha : IsParity a y q) (m : ℤ) :
    IsParity (v - m • a) (x - m * y) (p - m • q) := by
  intro i
  rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hv i,
    ha i]
  ring

theorem IsParity.ip_eq {n : ℕ} {v a : Fin n → ℤ} {x y : ℤ} {p q : Fin n → ℤ}
    (hv : IsParity v x p) (ha : IsParity a y q) :
    ip v a = n * (x * y) + 2 * x * ∑ i, q i + 2 * y * ∑ i, p i + 4 * ip p q := by
  have h1 : ∀ i, v i * a i = x * y + 2 * x * q i + 2 * y * p i + 4 * (p i * q i) := by
    intro i
    rw [hv i, ha i]
    ring
  unfold ip
  rw [Finset.sum_congr rfl fun i _ => h1 i]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

theorem IsParity.sum_eq {n : ℕ} {v : Fin n → ℤ} {x : ℤ} {p : Fin n → ℤ}
    (hv : IsParity v x p) : ∑ i, v i = n * x + 2 * ∑ i, p i := by
  rw [Finset.sum_congr rfl fun i _ => hv i]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

theorem two_dvd_ip_self_sub_sum {n : ℕ} (v : Fin n → ℤ) : 2 ∣ ip v v - ∑ i, v i := by
  unfold ip
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' (v i)
  · exact ⟨2 * k * k - k, by rw [hk]; ring⟩
  · exact ⟨2 * k * k + k, by rw [hk]; ring⟩

theorem exists_signVec_of_ip {n : ℕ} (v : Fin n → ℤ) (h0 : ∀ i, v i ≠ 0) (h : ip v v = n) :
    ∃ s, signVec s = v := by
  apply exists_signVec
  have h1 : ∑ i, (v i * v i - 1) = 0 := by
    rw [Finset.sum_sub_distrib]
    unfold ip at h
    rw [h]
    simp
  have h2 : ∀ i ∈ Finset.univ, 0 ≤ v i * v i - 1 := by
    intro i _
    have := mul_self_pos.2 (h0 i)
    omega
  intro i
  have := (Finset.sum_eq_zero_iff_of_nonneg h2).1 h1 i (Finset.mem_univ i)
  omega

theorem IsParity.ne_zero {n : ℕ} {v : Fin n → ℤ} {z : ℤ} {p : Fin n → ℤ}
    (hv : IsParity v (2 * z + 1) p) (i : Fin n) : v i ≠ 0 := by
  rw [hv i]
  omega

theorem IsParity.eq_two_smul {n : ℕ} {v : Fin n → ℤ} {z : ℤ} {p : Fin n → ℤ}
    (hv : IsParity v (2 * z) p) : ∃ u : Fin n → ℤ, v = (2 : ℤ) • u := by
  refine ⟨fun i => z + p i, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, hv i]
  ring

theorem disjoint_two_smul_signVec {n : ℕ} (hn : 0 < n) (S : Finset (Fin n → ℤ))
    (T : Finset (Finset (Fin n))) :
    Disjoint (S.image fun v => (2 : ℤ) • v) (T.image signVec) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 h1
  obtain ⟨s, -, hs⟩ := Finset.mem_image.1 h2
  have h3 := congrFun hs ⟨0, hn⟩
  rw [Pi.smul_apply, smul_eq_mul] at h3
  have h4 := signVec_eq s ⟨0, hn⟩
  omega

@[irreducible] def rootsF4 : Finset (Fin 4 → ℤ) :=
  (rootsB 4).image (fun v => (2 : ℤ) • v) ∪ Finset.univ.image signVec

theorem mem_rootsF4 (v : Fin 4 → ℤ) :
    v ∈ rootsF4 ↔ (∃ x p, IsParity v x p) ∧ (ip v v = 4 ∨ ip v v = 8) := by
  unfold rootsF4
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨s, -, rfl⟩)
    · rw [mem_rootsB] at hu
      refine ⟨⟨0, u, isParity_two_smul u⟩, ?_⟩
      rw [ip_two_smul]
      omega
    · obtain ⟨p, hp⟩ := exists_isParity_signVec s
      exact ⟨⟨1, p, hp⟩, Or.inl (by rw [ip_signVec]; norm_num)⟩
  · rintro ⟨⟨x, p, hp⟩, hv⟩
    obtain ⟨z, rfl | rfl⟩ := Int.even_or_odd' x
    · left
      obtain ⟨u, rfl⟩ := hp.eq_two_smul
      rw [ip_two_smul] at hv
      exact ⟨u, (mem_rootsB u).2 (by omega), rfl⟩
    · right
      have h4 : ip v v = 4 := by
        rcases hv with hv | hv
        · exact hv
        · exfalso
          have h1 := hp.ip_eq hp
          obtain ⟨w, hw⟩ := two_dvd_ip_self_sub_sum p
          have h2 : ip p p = ∑ i, p i + 2 * w := by linarith
          rw [hv, h2] at h1
          have h3 : 2 * (2 * z * z + 2 * z + (z + 1) * ∑ i, p i + w) + 1 = (2 : ℤ) := by
            push_cast at h1
            linarith
          omega
      obtain ⟨s, hs⟩ := exists_signVec_of_ip v hp.ne_zero (by rw [h4]; norm_num)
      exact ⟨s, Finset.mem_univ s, hs⟩

theorem card_rootsF4 : rootsF4.card = 48 := by
  unfold rootsF4
  rw [Finset.card_union_of_disjoint (disjoint_two_smul_signVec (by norm_num) _ _),
    Finset.card_image_of_injective _ (two_smul_injective 4),
    Finset.card_image_of_injective _ (signVec_injective 4), card_rootsB, Finset.card_univ,
    Fintype.card_finset, Fintype.card_fin]
  norm_num

theorem reflect_rootsF4 (a : Fin 4 → ℤ) (ha : a ∈ rootsF4) (v : Fin 4 → ℤ) (hv : v ∈ rootsF4) :
    ∃ n : ℤ, 2 * ip v a = n * ip a a ∧ v - n • a ∈ rootsF4 := by
  rw [mem_rootsF4] at ha hv
  obtain ⟨⟨y, q, hq⟩, ha⟩ := ha
  obtain ⟨⟨x, p, hp⟩, hv⟩ := hv
  suffices h : ∃ n : ℤ, 2 * ip v a = n * ip a a by
    obtain ⟨n, hn⟩ := h
    refine ⟨n, hn, (mem_rootsF4 _).2 ⟨⟨_, _, hp.sub_smul hq n⟩, ?_⟩⟩
    rw [ip_reflect a v n hn]
    exact hv
  rcases ha with ha | ha
  · refine ⟨2 * (x * y) + x * ∑ i, q i + y * ∑ i, p i + 2 * ip p q, ?_⟩
    rw [ha, hp.ip_eq hq]
    push_cast
    ring
  · obtain ⟨z, rfl | rfl⟩ := Int.even_or_odd' y
    · obtain ⟨u, rfl⟩ := hq.eq_two_smul
      rw [ip_two_smul] at ha
      have h1 : ip u u = 2 := by omega
      obtain ⟨w, hw⟩ := two_dvd_ip_self_sub_sum u
      have h2 : ∑ i, u i = 2 * (1 - w) := by linarith
      have h3 := hp.ip_eq (isParity_two_smul u)
      refine ⟨x * (1 - w) + ip p u, ?_⟩
      rw [ip_two_smul, h1, h3, h2]
      ring
    · exfalso
      have h1 := hq.ip_eq hq
      obtain ⟨w, hw⟩ := two_dvd_ip_self_sub_sum q
      have h2 : ip q q = ∑ i, q i + 2 * w := by linarith
      rw [ha, h2] at h1
      have h3 : 2 * (2 * z * z + 2 * z + (z + 1) * ∑ i, q i + w) + 1 = (2 : ℤ) := by
        push_cast at h1
        linarith
      omega

theorem exists_rootSystem_of_type_F4 :
    ∃ Φ : RootSystem (EuclideanSpace ℝ (Fin 4)), Φ.IsIrreducible ∧ Φ.roots.card = 48 := by
  have hz : ip (Pi.single 0 1 : Fin 4 → ℤ) (Pi.single 0 1) = 1 := by
    rw [ip_single_left, Pi.single_eq_same, one_mul]
  have hmem : ∀ u : Fin 4 → ℤ, u ∈ rootsB 4 → (2 : ℤ) • u ∈ rootsF4 := fun u hu =>
    by
      unfold rootsF4
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)
  rw [← card_rootsF4]
  refine exists_rootSystem_of_int_top (Fintype.card_fin 4) rootsF4
    ((2 : ℤ) • Pi.single 0 1) (fun i => (2 : ℤ) • hubFamily 0 (Pi.single 0 1) i)
    (hmem _ ((mem_rootsB _).2 (Or.inl hz))) ?_ ?_ ?_ ?_ ?_ reflect_rootsF4
  · intro i
    apply hmem
    rw [mem_rootsB]
    by_cases hi : i = 0
    · left
      rw [hubFamily, ite_eq_left hi, hz]
    · right
      exact ip_hubFamily_self 0 i _ hi
  · intro i
    rw [ip_smul_left, ip_smul_right]
    by_cases hi : i = 0
    · rw [hubFamily, ite_eq_left hi, hz]
      norm_num
    · rw [ip_hubFamily 0 i _ _ hi, Pi.single_eq_same, Pi.single_eq_of_ne hi]
      norm_num
  · rw [span_two_smul]
    exact span_hubB 0
  · intro v hv
    rw [mem_rootsF4] at hv
    omega
  · intro v hv h
    rw [mem_rootsF4] at hv
    rw [mem_rootsF4, ip_two_smul] at h
    omega

@[irreducible] def evenSubsets : Finset (Finset (Fin 8)) :=
  Finset.univ.filter fun s => 2 ∣ s.card

theorem mem_evenSubsets (s : Finset (Fin 8)) : s ∈ evenSubsets ↔ 2 ∣ s.card := by
  unfold evenSubsets
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ s)

@[irreducible] def fourSubsets : Finset (Finset (Fin 8)) :=
  Finset.univ.filter fun s => s.card = 4

theorem mem_fourSubsets (s : Finset (Fin 8)) : s ∈ fourSubsets ↔ s.card = 4 := by
  unfold fourSubsets
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ s)

@[irreducible] def rootsE8 : Finset (Fin 8 → ℤ) :=
  (pairVecs 8).image (fun v => (2 : ℤ) • v) ∪ evenSubsets.image signVec

theorem mem_rootsE8 (v : Fin 8 → ℤ) :
    v ∈ rootsE8 ↔ (∃ x p, IsParity v x p ∧ 2 ∣ ∑ i, p i) ∧ ip v v = 8 := by
  unfold rootsE8
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨s, hs, rfl⟩)
    · rw [mem_pairVecs] at hu
      obtain ⟨w, hw⟩ := two_dvd_ip_self_sub_sum u
      refine ⟨⟨0, u, isParity_two_smul u, ⟨1 - w, by linarith⟩⟩, ?_⟩
      rw [ip_two_smul, hu]
      norm_num
    · obtain ⟨c, hc⟩ := (mem_evenSubsets s).1 hs
      obtain ⟨p, hp⟩ := exists_isParity_signVec s
      have h1 := hp.sum_eq
      rw [sum_signVec, hc] at h1
      push_cast at h1
      exact ⟨⟨1, p, hp, ⟨(c : ℤ) - 4, by linarith⟩⟩, by rw [ip_signVec]; norm_num⟩
  · rintro ⟨⟨x, p, hp, hs⟩, hv⟩
    obtain ⟨z, rfl | rfl⟩ := Int.even_or_odd' x
    · left
      obtain ⟨u, rfl⟩ := hp.eq_two_smul
      rw [ip_two_smul] at hv
      exact ⟨u, (mem_pairVecs u).2 (by omega), rfl⟩
    · right
      obtain ⟨s, hs'⟩ := exists_signVec_of_ip v hp.ne_zero (by rw [hv]; norm_num)
      refine ⟨s, (mem_evenSubsets s).2 ?_, hs'⟩
      have h1 := hp.sum_eq
      rw [← hs', sum_signVec] at h1
      push_cast at h1
      omega

theorem card_evenSubsets : evenSubsets.card = 128 := by
  decide +kernel

theorem card_rootsE8 : rootsE8.card = 240 := by
  unfold rootsE8
  rw [Finset.card_union_of_disjoint (disjoint_two_smul_signVec (by norm_num) _ _),
    Finset.card_image_of_injective _ (two_smul_injective 8),
    Finset.card_image_of_injective _ (signVec_injective 8), card_pairVecs, card_evenSubsets]

theorem reflect_rootsE8 (a : Fin 8 → ℤ) (ha : a ∈ rootsE8) (v : Fin 8 → ℤ) (hv : v ∈ rootsE8) :
    ∃ n : ℤ, 2 * ip v a = n * ip a a ∧ v - n • a ∈ rootsE8 := by
  rw [mem_rootsE8] at ha hv
  obtain ⟨⟨y, q, hq, ⟨d, hd⟩⟩, ha⟩ := ha
  obtain ⟨⟨x, p, hp, ⟨c, hc⟩⟩, hv⟩ := hv
  have hn : 2 * ip v a = (2 * (x * y) + x * d + y * c + ip p q) * ip a a := by
    rw [ha, hp.ip_eq hq, hc, hd]
    push_cast
    ring
  refine ⟨_, hn, (mem_rootsE8 _).2 ⟨⟨_, _, hp.sub_smul hq _, ?_⟩, ?_⟩⟩
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hc, hd]
    exact dvd_sub ⟨c, rfl⟩ (Dvd.dvd.mul_left ⟨d, rfl⟩ _)
  · rw [ip_reflect a v _ hn]
    exact hv

theorem two_smul_mem_rootsE8 (u : Fin 8 → ℤ) (hu : ip u u = 2) : (2 : ℤ) • u ∈ rootsE8 := by
  unfold rootsE8
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ((mem_pairVecs u).2 hu))

theorem ip_self_rootsE8 (v : Fin 8 → ℤ) (hv : v ∈ rootsE8) : ip v v = 8 :=
  ((mem_rootsE8 v).1 hv).2

theorem two_smul_notMem_rootsE8 (v : Fin 8 → ℤ) (hv : v ∈ rootsE8) : (2 : ℤ) • v ∉ rootsE8 := by
  intro h
  have h1 := ip_self_rootsE8 v hv
  have h2 := ip_self_rootsE8 _ h
  rw [ip_two_smul] at h2
  omega

theorem exists_rootSystem_of_type_E8 :
    ∃ Φ : RootSystem (EuclideanSpace ℝ (Fin 8)), Φ.IsIrreducible ∧ Φ.roots.card = 240 := by
  rw [← card_rootsE8]
  refine exists_rootSystem_of_int_top (Fintype.card_fin 8) rootsE8
    ((2 : ℤ) • (Pi.single 0 1 + Pi.single 2 1))
    (fun i => (2 : ℤ) • hubFamily 0 (Pi.single 0 1 - Pi.single 1 1) i)
    (two_smul_mem_rootsE8 _ ?_) (fun i => two_smul_mem_rootsE8 _ (ip_hubD_self 0 1 i (by decide)))
    ?_ ?_ ?_ two_smul_notMem_rootsE8 reflect_rootsE8
  · rw [ip_two_singles _ _ _ _ (by decide)]
    norm_num
  · intro i
    rw [ip_smul_left, ip_smul_right]
    exact mul_ne_zero two_ne_zero (mul_ne_zero two_ne_zero
      (ip_hubD_ne_zero 0 1 2 i (by decide) (by decide) (by decide)))
  · rw [span_two_smul]
    exact span_hubD 0 1 (by decide)
  · intro v hv
    rw [ip_self_rootsE8 v hv]
    norm_num

@[irreducible] def rootsE7 : Finset (Fin 8 → ℤ) := rootsE8.filter fun v => ∑ i, v i = 0

theorem mem_rootsE7 (v : Fin 8 → ℤ) : v ∈ rootsE7 ↔ v ∈ rootsE8 ∧ ∑ i, v i = 0 := by
  unfold rootsE7
  exact Finset.mem_filter

theorem filter_two_smul_sum :
    ((pairVecs 8).filter fun v => ∑ i, ((2 : ℤ) • v) i = 0) = diffVecs 8 := by
  ext v
  rw [Finset.mem_filter, mem_pairVecs, mem_diffVecs]
  refine and_congr_right fun _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum]
  omega

theorem filter_signVec_sum :
    (evenSubsets.filter fun s => ∑ i, signVec s i = 0) = fourSubsets := by
  ext s
  rw [Finset.mem_filter, mem_evenSubsets, mem_fourSubsets, sum_signVec]
  push_cast
  omega

theorem rootsE7_eq : rootsE7 = (diffVecs 8).image (fun v => (2 : ℤ) • v) ∪
    fourSubsets.image signVec := by
  unfold rootsE7 rootsE8
  rw [Finset.filter_union, Finset.filter_image, Finset.filter_image, filter_two_smul_sum,
    filter_signVec_sum]

theorem card_fourSubsets : fourSubsets.card = 70 := by
  decide +kernel

theorem card_rootsE7 : rootsE7.card = 126 := by
  rw [rootsE7_eq, Finset.card_union_of_disjoint (disjoint_two_smul_signVec (by norm_num) _ _),
    Finset.card_image_of_injective _ (two_smul_injective 8),
    Finset.card_image_of_injective _ (signVec_injective 8), card_diffVecs, card_fourSubsets]

theorem two_smul_diffFamily_mem (i : Fin 7) : (2 : ℤ) • diffFamily 7 i ∈ rootsE7 := by
  rw [rootsE7_eq]
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (diffFamily_mem i))

theorem exists_rootSystem_of_type_E7 :
    ∃ Φ : RootSystem (EuclideanSpace ℝ (Fin 7)), Φ.IsIrreducible ∧ Φ.roots.card = 126 := by
  rw [← card_rootsE7]
  refine exists_rootSystem_of_int rootsE7 ((2 : ℤ) • diffFamily 7 0)
    (fun i => (2 : ℤ) • diffFamily 7 i) (two_smul_diffFamily_mem 0) two_smul_diffFamily_mem
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    rw [ip_smul_left, ip_smul_right]
    exact mul_ne_zero two_ne_zero (mul_ne_zero two_ne_zero (ip_diffFamily_ne_zero i 0))
  · intro v hv
    rw [span_two_smul]
    exact mem_span_diffFamily v ((mem_rootsE7 _).1 hv).2
  · rw [span_two_smul]
    exact finrank_span_diffFamily 7
  · intro v hv
    rw [ip_self_rootsE8 v ((mem_rootsE7 _).1 hv).1]
    norm_num
  · intro v hv h
    exact two_smul_notMem_rootsE8 v ((mem_rootsE7 _).1 hv).1 ((mem_rootsE7 _).1 h).1
  · intro a ha v hv
    obtain ⟨ha1, ha2⟩ := (mem_rootsE7 _).1 ha
    obtain ⟨hv1, hv2⟩ := (mem_rootsE7 _).1 hv
    obtain ⟨n, hn1, hn2⟩ := reflect_rootsE8 a ha1 v hv1
    exact ⟨n, hn1, (mem_rootsE7 _).2 ⟨hn2, sum_sub_smul_eq_zero v a n hv2 ha2⟩⟩

@[irreducible] def rootsE6 : Finset (Fin 8 → ℤ) := rootsE7.filter fun v => v 6 + v 7 = 0

theorem mem_rootsE6 (v : Fin 8 → ℤ) :
    v ∈ rootsE6 ↔ (v ∈ rootsE8 ∧ ∑ i, v i = 0) ∧ v 6 + v 7 = 0 := by
  unfold rootsE6
  rw [Finset.mem_filter, mem_rootsE7]

theorem card_diff_pairs :
    ((Finset.univ : Finset (Fin 8)).offDiag.filter fun p =>
      (2 : ℤ) * ((if (6 : Fin 8) = p.1 then 1 else 0) - (if (6 : Fin 8) = p.2 then 1 else 0)) +
        2 * ((if (7 : Fin 8) = p.1 then 1 else 0) - (if (7 : Fin 8) = p.2 then 1 else 0)) = 0).card =
      32 := by
  decide +kernel

theorem card_fourSubsets_split :
    (fourSubsets.filter fun s =>
      (if (6 : Fin 8) ∈ s then (1 : ℤ) else -1) + (if (7 : Fin 8) ∈ s then 1 else -1) = 0).card =
      40 := by
  decide +kernel

theorem card_rootsE6 : rootsE6.card = 72 := by
  have h1 : ((diffVecs 8).filter fun v => ((2 : ℤ) • v) 6 + ((2 : ℤ) • v) 7 = 0).card = 32 := by
    rw [← card_diff_pairs]
    unfold diffVecs
    rw [Finset.filter_image, Finset.card_image_of_injOn]
    · simp only [Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul]
    · exact (diffVecs_injOn 8).mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
  unfold rootsE6
  rw [rootsE7_eq, Finset.filter_union, Finset.filter_image, Finset.filter_image,
    Finset.card_union_of_disjoint (disjoint_two_smul_signVec (by norm_num) _ _),
    Finset.card_image_of_injective _ (two_smul_injective 8),
    Finset.card_image_of_injective _ (signVec_injective 8), h1]
  exact congrArg (32 + ·) card_fourSubsets_split

def basisE6 : Fin 6 → Fin 8 → ℤ :=
  ![![2, 0, 0, 0, 0, -2, 0, 0], ![0, 2, 0, 0, 0, -2, 0, 0], ![0, 0, 2, 0, 0, -2, 0, 0],
    ![0, 0, 0, 2, 0, -2, 0, 0], ![0, 0, 0, 0, 2, -2, 0, 0], ![1, 1, 1, -1, -1, -1, 1, -1]]

def halfE6 : Fin 6 → Fin 8 → ℤ :=
  ![![1, 0, 0, 0, 0, -1, 0, 0], ![0, 1, 0, 0, 0, -1, 0, 0], ![0, 0, 1, 0, 0, -1, 0, 0],
    ![0, 0, 0, 1, 0, -1, 0, 0], ![0, 0, 0, 0, 1, -1, 0, 0], ![0, 0, 0, -1, -1, -1, 0, -1]]

theorem basisE6_mem (i : Fin 6) : basisE6 i ∈ rootsE6 := by
  have h1 : ∀ i j, basisE6 i j = ![0, 0, 0, 0, 0, 1] i + 2 * halfE6 i j := by decide
  have h2 : ∀ i, 2 ∣ ∑ j, halfE6 i j := by decide
  have h3 : ∀ i, ∑ j, basisE6 i j * basisE6 i j = 8 := by decide
  have h4 : ∀ i, ∑ j, basisE6 i j = 0 := by decide
  have h5 : ∀ i, basisE6 i 6 + basisE6 i 7 = 0 := by decide
  exact (mem_rootsE6 _).2 ⟨
    ⟨(mem_rootsE8 _).2 ⟨⟨_, _, h1 i, h2 i⟩, h3 i⟩, h4 i⟩, h5 i⟩

theorem mem_span_basisE6 (v : Fin 8 → ℤ) (h1 : ∑ i, v i = 0) (h2 : v 6 + v 7 = 0) :
    toE v ∈ Submodule.span ℝ (Set.range fun i => toE (basisE6 i)) := by
  have h3 : toE v = (((v 0 : ℝ) - v 6) / 2) • toE (basisE6 0) +
      (((v 1 : ℝ) - v 6) / 2) • toE (basisE6 1) + (((v 2 : ℝ) - v 6) / 2) • toE (basisE6 2) +
      (((v 3 : ℝ) + v 6) / 2) • toE (basisE6 3) + (((v 4 : ℝ) + v 6) / 2) • toE (basisE6 4) +
      (v 6 : ℝ) • toE (basisE6 5) := by
    rw [Fin.sum_univ_eight] at h1
    have h1' : (v 0 : ℝ) + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 = 0 := by exact_mod_cast h1
    have h2' : (v 6 : ℝ) + v 7 = 0 := by exact_mod_cast h2
    ext j
    simp only [PiLp.add_apply, PiLp.smul_apply, toE_apply, smul_eq_mul]
    fin_cases j <;> simp [basisE6] <;> linarith
  have h4 : ∀ i, toE (basisE6 i) ∈
      Submodule.span ℝ (Set.range fun i => toE (basisE6 i)) := fun i =>
    Submodule.subset_span ⟨i, rfl⟩
  rw [h3]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ _ (h4 0)) (Submodule.smul_mem _ _ (h4 1)))
    (Submodule.smul_mem _ _ (h4 2))) (Submodule.smul_mem _ _ (h4 3)))
    (Submodule.smul_mem _ _ (h4 4))) (Submodule.smul_mem _ _ (h4 5))

theorem finrank_span_basisE6 :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => toE (basisE6 i))) = 6 := by
  have h1 : LinearIndependent ℝ fun i => toE (basisE6 i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_six] at hg
    have h2 : ∀ j, g 0 * (basisE6 0 j : ℝ) + g 1 * (basisE6 1 j : ℝ) + g 2 * (basisE6 2 j : ℝ) +
        g 3 * (basisE6 3 j : ℝ) + g 4 * (basisE6 4 j : ℝ) + g 5 * (basisE6 5 j : ℝ) = 0 := by
      intro j
      have h3 := congrArg (fun x : EuclideanSpace ℝ (Fin 8) => x j) hg
      simpa only [PiLp.add_apply, PiLp.smul_apply, toE_apply, smul_eq_mul, PiLp.zero_apply] using h3
    have e0 := h2 0
    have e1 := h2 1
    have e2 := h2 2
    have e3 := h2 3
    have e4 := h2 4
    have e6 := h2 6
    simp [basisE6] at e0 e1 e2 e3 e4 e6
    intro i
    fin_cases i <;> simp <;> linarith
  rw [finrank_span_eq_card h1, Fintype.card_fin]

theorem exists_rootSystem_of_type_E6 :
    ∃ Φ : RootSystem (EuclideanSpace ℝ (Fin 6)), Φ.IsIrreducible ∧ Φ.roots.card = 72 := by
  have h8 : ∀ v ∈ rootsE6, v ∈ rootsE8 := fun v hv => ((mem_rootsE6 v).1 hv).1.1
  have hs : ∀ v ∈ rootsE6, ∑ i, v i = 0 := fun v hv => ((mem_rootsE6 v).1 hv).1.2
  have ht : ∀ v ∈ rootsE6, v 6 + v 7 = 0 := fun v hv => ((mem_rootsE6 v).1 hv).2
  rw [← card_rootsE6]
  refine exists_rootSystem_of_int rootsE6 (basisE6 0) basisE6 (basisE6_mem 0) basisE6_mem
    ?_ (fun v hv => mem_span_basisE6 v (hs v hv) (ht v hv)) finrank_span_basisE6 ?_ ?_ ?_
  · unfold ip
    decide
  · intro v hv
    rw [ip_self_rootsE8 v (h8 v hv)]
    norm_num
  · intro v hv h
    exact two_smul_notMem_rootsE8 v (h8 v hv) (h8 _ h)
  · intro a ha v hv
    obtain ⟨n, hn1, hn2⟩ := reflect_rootsE8 a (h8 a ha) v (h8 v hv)
    refine ⟨n, hn1, (mem_rootsE6 _).2 ⟨
      ⟨hn2, sum_sub_smul_eq_zero v a n (hs v hv) (hs a ha)⟩, ?_⟩⟩
    have h1 := ht v hv
    have h2 := ht a ha
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination h1 - n * h2

@[irreducible] def rootsG2 : Finset (Fin 3 → ℤ) :=
  {![1, -1, 0], ![-1, 1, 0], ![1, 0, -1], ![-1, 0, 1], ![0, 1, -1], ![0, -1, 1],
    ![2, -1, -1], ![-2, 1, 1], ![-1, 2, -1], ![1, -2, 1], ![-1, -1, 2], ![1, 1, -2]}

theorem reflect_rootsG2 : ∀ a ∈ rootsG2, ∀ v ∈ rootsG2,
    2 * ip v a = 2 * ip v a / ip a a * ip a a ∧ v - (2 * ip v a / ip a a) • a ∈ rootsG2 := by
  decide +kernel

theorem exists_rootSystem_of_type_G2 :
    ∃ Φ : RootSystem (EuclideanSpace ℝ (Fin 2)), Φ.IsIrreducible ∧ Φ.roots.card = 12 := by
  have h1 : ∀ i, diffFamily 2 i ∈ rootsG2 := by decide +kernel
  have h2 : ∀ v ∈ rootsG2, ∑ i, v i = 0 := by decide +kernel
  have h3 : ∀ v ∈ rootsG2, ip v v ≠ 0 := by decide +kernel
  have h4 : ∀ v ∈ rootsG2, (2 : ℤ) • v ∉ rootsG2 := by decide +kernel
  have h5 : rootsG2.card = 12 := by decide +kernel
  rw [← h5]
  exact exists_rootSystem_of_int rootsG2 (diffFamily 2 0) (diffFamily 2) (h1 0) h1
    (fun i => ip_diffFamily_ne_zero i 0) (fun v hv => mem_span_diffFamily v (h2 v hv))
    (finrank_span_diffFamily 2) h3 h4
    (fun a ha v hv => ⟨_, (reflect_rootsG2 a ha v hv).1, (reflect_rootsG2 a ha v hv).2⟩)

end Exceptional

theorem exists_rootSystem_of_dynkinType (τ : DynkinType) :
    ∃ Φ : RootSystem (EuclideanSpace ℝ (Fin τ.rank)),
      Φ.IsIrreducible ∧ Φ.roots.card + τ.rank = τ.dim := by
  cases τ with
  | A n hn => exact exists_rootSystem_of_type_A n hn
  | B n hn => exact exists_rootSystem_of_type_B n (by omega)
  | C n hn => exact exists_rootSystem_of_type_C n (by omega)
  | D n hn =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨Φ, h1, h2⟩ := exists_rootSystem_of_type_D (k + 1) (by omega)
    have h3 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [h3] at h2
    exact ⟨Φ, h1, h2⟩
  | E₆ =>
    obtain ⟨Φ, h1, h2⟩ := exists_rootSystem_of_type_E6
    exact ⟨Φ, h1, congrArg (· + 6) h2⟩
  | E₇ =>
    obtain ⟨Φ, h1, h2⟩ := exists_rootSystem_of_type_E7
    exact ⟨Φ, h1, congrArg (· + 7) h2⟩
  | E₈ =>
    obtain ⟨Φ, h1, h2⟩ := exists_rootSystem_of_type_E8
    exact ⟨Φ, h1, congrArg (· + 8) h2⟩
  | F₄ =>
    obtain ⟨Φ, h1, h2⟩ := exists_rootSystem_of_type_F4
    exact ⟨Φ, h1, congrArg (· + 4) h2⟩
  | G₂ =>
    obtain ⟨Φ, h1, h2⟩ := exists_rootSystem_of_type_G2
    exact ⟨Φ, h1, congrArg (· + 2) h2⟩

assert_no_sorry exists_rootSystem_of_type_A
assert_no_sorry exists_rootSystem_of_type_B
assert_no_sorry exists_rootSystem_of_type_C
assert_no_sorry exists_rootSystem_of_type_D
assert_no_sorry exists_rootSystem_of_dynkinType
assert_pure_kernel exists_rootSystem_of_type_A
assert_pure_kernel exists_rootSystem_of_type_B
assert_pure_kernel exists_rootSystem_of_type_C
assert_pure_kernel exists_rootSystem_of_type_D
assert_pure_kernel exists_rootSystem_of_dynkinType

end PhysProof.DynkinRootSystems

end
