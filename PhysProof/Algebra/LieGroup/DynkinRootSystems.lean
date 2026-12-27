import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import PhysProof.Algebra.LieGroup.CompactSimple

/-! Dynkin Root Systems — For types A, B, C, D an irreducible root system in Euclidean space of that rank with dim − rank roots. Existence of the root systems only: no Lie groups, no uniqueness, no classification. -/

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
          exact ⟨y, Submodule.subset_span ((hR y).2 (by rw [hy]; exact hbT i)), hy⟩
        obtain ⟨z, hz, hzx⟩ := h1 (hLW x)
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
  rintro ⟨P, Q, hP, hQ, hU, -, ho⟩
  have hU' : ∀ x, x ∈ R ↔ x ∈ P ∨ x ∈ Q := by
    intro x
    rw [← Finset.mem_union, hU]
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
  obtain ⟨Φ, h1, h3⟩ := exists_rootSystem_of_finset (S.map ⟨toE, toE_injective⟩) (toE h)
    (fun i => toE (b i)) ((hmem h).2 hh) (fun i => (hmem _).2 (hb i))
    (fun i => by rw [inner_toE]; exact_mod_cast hbh i)
    (hall _ hspan) hr
    (hall _ fun v hv hz => h0 v hv (by
      have h4 : (ip v v : ℝ) = 0 := by rw [← inner_toE, hz, inner_zero_left]
      exact_mod_cast h4))
    (hall _ fun v hv hz => h2 v hv (by
      rw [← hmem, toE_smul]
      exact_mod_cast hz))
    (hall _ fun a ha => hall _ fun v hv => by
      obtain ⟨n, hn1, hn2⟩ := hrefl a ha v hv
      refine ⟨n, ?_, ?_⟩
      · rw [inner_toE, inner_toE]
        exact_mod_cast hn1
      · rw [← toE_smul, ← toE_sub, hmem]
        exact hn2)
  exact ⟨Φ, h1, by rw [h3, Finset.card_map]⟩

theorem span_eq_top_of_single [DecidableEq ι] {κ : Type*} (b : κ → ι → ℤ)
    (h : ∀ i, toE (Pi.single i 1) ∈ Submodule.span ℝ (Set.range fun j => toE (b j))) :
    Submodule.span ℝ (Set.range fun j => toE (b j)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x = ∑ i, x i • toE (Pi.single i 1) := by
    ext j
    simp [toE_apply, Pi.single_apply]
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

def unitVecs (n : ℕ) : Finset (Fin n → ℤ) :=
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

def pairVecs (n : ℕ) : Finset (Fin n → ℤ) :=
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
      · exact ⟨((i, j), s), hmem _ _ _ hij hs, by unfold pairVec; rw [if_pos hlt]⟩
      · exact ⟨((j, i), s), hmem _ _ _ hij.symm hs, by
          unfold pairVec; rw [if_pos hgt]; exact add_comm _ _⟩
    · have hts : t = -s := by omega
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact ⟨((j, i), t), hmem _ _ _ hij.symm ht, by
          unfold pairVec
          rw [if_neg (not_lt.2 hlt.le), hts, neg_neg]
          exact add_comm _ _⟩
      · exact ⟨((i, j), s), hmem _ _ _ hij hs, by
          unfold pairVec
          rw [if_neg (not_lt.2 (le_of_lt hgt)), hts]⟩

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
  simp only [pairVec, Pi.add_apply, Pi.single_apply, if_neg hij, if_neg hij.symm, if_true] at hi hj
  have hik : i = k ∨ i = l := by
    by_contra hc
    push Not at hc
    rw [if_neg hc.1, if_neg hc.2] at hi
    omega
  have hjk : j = k ∨ j = l := by
    by_contra hc
    push Not at hc
    rw [if_neg hc.1, if_neg hc.2] at hj
    split_ifs at hj <;> omega
  rcases hik with rfl | rfl
  · rcases hjk with rfl | rfl
    · exact absurd rfl hij
    · rw [if_true, if_neg hij, add_zero, add_zero] at hi
      rw [hi]
  · rcases hjk with rfl | rfl
    · exfalso
      rw [if_neg hij, if_true, zero_add, add_zero] at hi
      rw [if_true, if_neg hij.symm, zero_add, add_zero] at hj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [if_neg (not_lt.2 hlt.le)] at hi
        rw [if_pos hlt] at hj
        omega
      · rw [if_pos hgt] at hi
        rw [if_neg (not_lt.2 (le_of_lt hgt))] at hj
        omega
    · exact absurd rfl hij

def diffVecs (n : ℕ) : Finset (Fin n → ℤ) :=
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

theorem card_diffVecs (n : ℕ) : (diffVecs n).card = n * n - n := by
  unfold diffVecs
  rw [Finset.card_image_of_injOn, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  rintro ⟨i, j⟩ hs ⟨k, l⟩ ht h
  have hij : i ≠ j := by simpa using hs
  have hi := congrFun h i
  have hj := congrFun h j
  simp only [Pi.sub_apply, Pi.single_apply, if_neg hij, if_neg hij.symm, if_true] at hi hj
  have hik : i = k := by
    by_contra hc
    rw [if_neg hc] at hi
    split_ifs at hi <;> omega
  have hjl : j = l := by
    by_contra hc
    rw [if_neg hc] at hj
    split_ifs at hj <;> omega
  rw [hik, hjl]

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
      rw [if_neg hi, toE_add, add_sub_cancel_left]
    rw [h1]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨i, rfl⟩) hz

theorem span_hubB {n : ℕ} (z : Fin n) :
    Submodule.span ℝ (Set.range fun i => toE (hubFamily z (Pi.single z 1) i)) = ⊤ := by
  apply span_hubFamily
  exact Submodule.subset_span ⟨z, by simp only [hubFamily, if_true]⟩

theorem span_hubC {n : ℕ} (z : Fin n) :
    Submodule.span ℝ (Set.range fun i => toE (hubFamily z ((2 : ℤ) • Pi.single z 1) i)) = ⊤ := by
  apply span_hubFamily
  have h1 : toE (Pi.single z 1) =
      (1 / 2 : ℝ) • toE (hubFamily z ((2 : ℤ) • Pi.single z 1) z) := by
    unfold hubFamily
    rw [if_pos rfl, toE_smul, smul_smul]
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
    rw [if_pos rfl, if_neg hwz, toE_sub, toE_add, sub_add_add_cancel, ← two_smul ℝ, smul_smul]
    norm_num
  rw [h1]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.subset_span ⟨z, rfl⟩)
    (Submodule.subset_span ⟨w, rfl⟩))

theorem ip_hubFamily {n : ℕ} (z i : Fin n) (u h : Fin n → ℤ) (hi : i ≠ z) :
    ip (hubFamily z u i) h = h z + h i := by
  unfold hubFamily
  rw [if_neg hi, ip_add_left, ip_single_left, ip_single_left, one_mul, one_mul]

theorem ip_hubFamily_self {n : ℕ} (z i : Fin n) (u : Fin n → ℤ) (hi : i ≠ z) :
    ip (hubFamily z u i) (hubFamily z u i) = 2 := by
  unfold hubFamily
  rw [if_neg hi, ip_two_singles _ _ _ _ hi.symm]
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
        rw [hubFamily, if_pos hi, hz]
      · right
        exact ip_hubFamily_self z i _ hi)
    (by
      intro i
      by_cases hi : i = z
      · rw [hubFamily, if_pos hi, hz]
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
  rw [h2, card_rootsB]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h3 : (k + 1) * (k + 1) - (k + 1) = k * (k + 1) := by
    rw [Nat.sub_eq_iff_eq_add (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))]
    ring
  rw [h3]
  ring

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
      · rw [hubFamily, if_pos hi]
        exact hzm
      · rw [mem_rootsC]
        right
        exact ip_hubFamily_self z i _ hi)
    (by
      intro i
      by_cases hi : i = z
      · rw [hubFamily, if_pos hi, hz]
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
  rw [h2, card_rootsC]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h3 : (k + 1) * (k + 1) - (k + 1) = k * (k + 1) := by
    rw [Nat.sub_eq_iff_eq_add (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))]
    ring
  rw [h3]
  ring

theorem ip_hubD_ne_zero {n : ℕ} (z w x i : Fin n) (hwz : w ≠ z) (hxz : x ≠ z) (hwx : w ≠ x) :
    ip (hubFamily z (Pi.single z 1 - Pi.single w 1) i) (Pi.single z 1 + Pi.single x 1) ≠ 0 := by
  by_cases hi : i = z
  · rw [hubFamily, if_pos hi, ip_sub_left, ip_single_left, ip_single_left, Pi.add_apply,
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
    rw [hubFamily, if_pos hi, h1, ip_two_singles _ _ _ _ hwz.symm]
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
  rw [h2, card_pairVecs]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h3 : (k + 1) * (k + 1) - (k + 1) = k * (k + 1) := by
    rw [Nat.sub_eq_iff_eq_add (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))]
    ring
  have h4 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [h3, h4]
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
    simp only [PiLp.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      PiLp.smul_apply, toE_apply, smul_eq_mul]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [diffFamily_last]
      rw [Fin.sum_univ_castSucc] at hv
      have h2 : (∑ i : Fin n, (v i.castSucc : ℝ)) + (v (Fin.last n) : ℝ) = 0 := by
        exact_mod_cast hv
      push_cast
      rw [← Finset.sum_mul]
      linarith
    · simp only [diffFamily_castSucc]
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
    simp only [PiLp.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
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
  refine ⟨by rw [ip_diffFamily, if_pos rfl]; norm_num, ?_⟩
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
  have h3 : (n + 1) * (n + 1) - (n + 1) = n * (n + 1) := by
    rw [Nat.sub_eq_iff_eq_add (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))]
    ring
  rw [h2, card_diffVecs, h3]
  ring

end Classical

assert_no_sorry exists_rootSystem_of_type_A
assert_no_sorry exists_rootSystem_of_type_B
assert_no_sorry exists_rootSystem_of_type_C
assert_no_sorry exists_rootSystem_of_type_D
assert_pure_kernel exists_rootSystem_of_type_A
assert_pure_kernel exists_rootSystem_of_type_B
assert_pure_kernel exists_rootSystem_of_type_C
assert_pure_kernel exists_rootSystem_of_type_D

end PhysProof.DynkinRootSystems

end
