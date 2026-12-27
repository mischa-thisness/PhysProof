import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Pregeometry.PartialOrderCount
import Mathlib.Util.AssertNoSorry
import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.Basic

/-! Triangle-Free Graph Counting — Regularity-Mantel upper bound and n^2 / 4 limit. -/

namespace PhysProof.Pregeometry.KleitmanRothschild

open Finset SimpleGraph

theorem sum_choose_le_inv_pow (N K : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∑ k ∈ Finset.range (K + 1), (N.choose k : ℝ)) ≤ p⁻¹ ^ K * (1 - p)⁻¹ ^ N := by
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hden : 0 < p ^ K * (1 - p) ^ N := by positivity
  rw [inv_pow, inv_pow, ← mul_inv, ← mul_one (p ^ K * (1 - p) ^ N)⁻¹, le_inv_mul_iff₀ hden]
  have hsum_eq :
      (∑ k ∈ Finset.range (K + 1), (N.choose k : ℝ)) =
        ∑ k ∈ (Finset.range (N + 1)).filter (· ≤ K), (N.choose k : ℝ) := by
    rw [← Finset.sum_filter_of_ne (p := fun k => k ≤ N)]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · intro k _ hne
      by_contra hlt
      push Not at hlt
      exact hne (by rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero])
  rw [hsum_eq, Finset.mul_sum]
  calc
    ∑ k ∈ (Finset.range (N + 1)).filter (· ≤ K), p ^ K * (1 - p) ^ N * (N.choose k : ℝ)
        ≤ ∑ k ∈ (Finset.range (N + 1)).filter (· ≤ K),
            p ^ k * (1 - p) ^ (N - k) * (N.choose k : ℝ) := by
      refine Finset.sum_le_sum fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      have hp_le : p ^ K ≤ p ^ k := pow_le_pow_of_le_one hp0.le hp1.le hk.2
      have hq_le : (1 - p) ^ N ≤ (1 - p) ^ (N - k) :=
        pow_le_pow_of_le_one hq0.le (by linarith) (Nat.sub_le N k)
      have hmul : p ^ K * (1 - p) ^ N ≤ p ^ k * (1 - p) ^ (N - k) :=
        mul_le_mul hp_le hq_le (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg _)
    _ ≤ ∑ k ∈ Finset.range (N + 1), p ^ k * (1 - p) ^ (N - k) * (N.choose k : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
      intro k _ _
      positivity
    _ = (p + (1 - p)) ^ N := (add_pow p (1 - p) N).symm
    _ = 1 := by simp

private theorem card_subsets_card_le {α : Type*} (S : Finset α) (K : ℕ) :
    #(S.powerset.filter (fun A => #A ≤ K)) ≤ ∑ k ∈ Finset.range (K + 1), (#S).choose k := by
  classical
  have hsub : S.powerset.filter (fun A => #A ≤ K) ⊆
      (Finset.range (K + 1)).biUnion (fun k => S.powersetCard k) := by
    intro A hA
    simp only [Finset.mem_filter, Finset.mem_powerset] at hA
    rw [Finset.mem_biUnion]
    exact ⟨#A, Finset.mem_range.mpr (Nat.lt_succ_of_le hA.2),
      Finset.mem_powersetCard.mpr ⟨hA.1, rfl⟩⟩
  calc
    #(S.powerset.filter (fun A => #A ≤ K))
        ≤ #((Finset.range (K + 1)).biUnion (fun k => S.powersetCard k)) :=
      Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Finset.range (K + 1), #(S.powersetCard k) := Finset.card_biUnion_le
    _ = ∑ k ∈ Finset.range (K + 1), (#S).choose k := by
      refine Finset.sum_congr rfl fun k _ => Finset.card_powersetCard k S

private def hostGraph {n m : ℕ} (c : Fin n → Fin m) (R : SimpleGraph (Fin m)) :
    SimpleGraph (Fin n) where
  Adj u v := R.Adj (c u) (c v)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => R.ne_of_adj h rfl⟩

private theorem card_edgeFinset_hostGraph_le {n m q : ℕ} (c : Fin n → Fin m)
    (R : SimpleGraph (Fin m)) [DecidableRel R.Adj] [DecidableRel (hostGraph c R).Adj]
    (hq : ∀ i : Fin m, #(Finset.univ.filter fun u : Fin n => c u = i) ≤ q) :
    #(hostGraph c R).edgeFinset ≤ #R.edgeFinset * q ^ 2 := by
  have h2H : 2 * #(hostGraph c R).edgeFinset =
      #(Finset.univ.filter fun p : Fin n × Fin n => R.Adj (c p.1) (c p.2)) := by
    rw [(hostGraph c R).two_mul_card_edgeFinset]
    congr 1
    ext ⟨u, v⟩
    rw [Finset.mem_filter, Finset.mem_filter]
    rfl
  have h2R : 2 * #R.edgeFinset =
      #(Finset.univ.filter fun ij : Fin m × Fin m => R.Adj ij.1 ij.2) :=
    R.two_mul_card_edgeFinset
  let S : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n => R.Adj (c p.1) (c p.2)
  let T : Finset (Fin m × Fin m) :=
    Finset.univ.filter fun ij : Fin m × Fin m => R.Adj ij.1 ij.2
  have hmaps : ∀ p ∈ S, (c p.1, c p.2) ∈ T := by
    intro p hp
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  have hfib : #S = ∑ ij ∈ T, #{p ∈ S | (c p.1, c p.2) = ij} :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hle : #S ≤ #T * q ^ 2 := by
    rw [hfib]
    calc
      ∑ ij ∈ T, #{p ∈ S | (c p.1, c p.2) = ij} ≤ ∑ _ij ∈ T, q ^ 2 := by
        refine Finset.sum_le_sum fun ij _ => ?_
        have hsub : {p ∈ S | (c p.1, c p.2) = ij} ⊆
            (Finset.univ.filter fun u : Fin n => c u = ij.1) ×ˢ
              (Finset.univ.filter fun v : Fin n => c v = ij.2) := by
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨congrArg Prod.fst hp.2, congrArg Prod.snd hp.2⟩
        calc
          #{p ∈ S | (c p.1, c p.2) = ij}
              ≤ #((Finset.univ.filter fun u : Fin n => c u = ij.1) ×ˢ
                  (Finset.univ.filter fun v : Fin n => c v = ij.2)) :=
            Finset.card_le_card hsub
          _ = #(Finset.univ.filter fun u : Fin n => c u = ij.1) *
              #(Finset.univ.filter fun v : Fin n => c v = ij.2) :=
            Finset.card_product _ _
          _ ≤ q * q := Nat.mul_le_mul (hq ij.1) (hq ij.2)
          _ = q ^ 2 := (sq q).symm
      _ = #T * q ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
  have h2le : 2 * #(hostGraph c R).edgeFinset ≤ 2 * (#R.edgeFinset * q ^ 2) := by
    calc
      2 * #(hostGraph c R).edgeFinset = #S := h2H
      _ ≤ #T * q ^ 2 := hle
      _ = (2 * #R.edgeFinset) * q ^ 2 := by rw [h2R]
      _ = 2 * (#R.edgeFinset * q ^ 2) := by ring
  omega

private theorem card_simpleGraph_le (m : ℕ) :
    Nat.card (SimpleGraph (Fin m)) ≤ 2 ^ (m ^ 2) := by
  classical
  let f : SimpleGraph (Fin m) → (Fin m → Fin m → Bool) := fun G u v => decide (G.Adj u v)
  have hf : Function.Injective f := by
    intro G₁ G₂ h
    ext u v
    have huv : f G₁ u v = f G₂ u v := congrFun (congrFun h u) v
    simp only [f, decide_eq_decide] at huv
    exact huv
  calc
    Nat.card (SimpleGraph (Fin m)) ≤ Nat.card (Fin m → Fin m → Bool) :=
      Nat.card_le_card_of_injective f hf
    _ = 2 ^ (m ^ 2) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, ← pow_mul, sq]

private abbrev HostSpec (n M : ℕ) : Type :=
  Σ m : Fin (M + 1), (Fin n → Fin m.val) × SimpleGraph (Fin m.val)

private def hostOfSpec {n M : ℕ} (s : HostSpec n M) : SimpleGraph (Fin n) :=
  hostGraph s.2.1 s.2.2

private theorem card_hostSpec_le (n M : ℕ) :
    Nat.card (HostSpec n M) ≤ (M + 1) * (M + 1) ^ n * 2 ^ (M ^ 2) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  calc
    ∑ m : Fin (M + 1), Fintype.card ((Fin n → Fin m.val) × SimpleGraph (Fin m.val))
        ≤ ∑ _m : Fin (M + 1), (M + 1) ^ n * 2 ^ (M ^ 2) := by
      refine Finset.sum_le_sum fun m _ => ?_
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      have hm : m.val ≤ M := Nat.le_of_lt_succ m.isLt
      have h1 : m.val ^ n ≤ (M + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ_of_le hm) n
      have h2 : Fintype.card (SimpleGraph (Fin m.val)) ≤ 2 ^ (M ^ 2) := by
        rw [← Nat.card_eq_fintype_card]
        exact (card_simpleGraph_le m.val).trans
          (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left hm 2))
      exact Nat.mul_le_mul h1 h2
    _ = (M + 1) * ((M + 1) ^ n * 2 ^ (M ^ 2)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ = (M + 1) * (M + 1) ^ n * 2 ^ (M ^ 2) := by ring

private theorem exists_good_hostSpec {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    {n : ℕ} (hn : ⌈4 / ε⌉₊ ≤ n)
    (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 3) :
    let M := SzemerediRegularity.bound (ε / 8) ⌈4 / ε⌉₊
    ∃ s : HostSpec n M,
      letI : DecidableRel G.Adj := Classical.decRel G.Adj
      letI : DecidableRel (hostOfSpec s).Adj := Classical.decRel (hostOfSpec s).Adj
      #(hostOfSpec s).edgeFinset ≤ (n + M) ^ 2 / 4 ∧
      #(G.edgeFinset \ (hostOfSpec s).edgeFinset) ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
  classical
  intro M
  have hl_pos : 0 < ⌈4 / ε⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hn_pos : 0 < n := lt_of_lt_of_le hl_pos hn
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  have hl_card : ⌈4 / ε⌉₊ ≤ Fintype.card (Fin n) := by simpa using hn
  obtain ⟨P, hP₁, hP₂, hP₃, hP₄⟩ :=
    szemeredi_regularity G (by positivity : 0 < ε / 8) hl_card
  let m := #P.parts
  have hm_le : m ≤ M := hP₃
  have hm_lt : m < M + 1 := Nat.lt_succ_of_le hm_le
  let e : P.parts ≃ Fin m := Finset.equivFin P.parts
  let c : Fin n → Fin m := fun v => e ⟨P.part v, P.part_mem.2 (Finset.mem_univ v)⟩
  let R : SimpleGraph (Fin m) :=
    { Adj := fun i j =>
        let U := (e.symm i).val
        let V := (e.symm j).val
        U ≠ V ∧ G.IsUniform (ε / 8) U V ∧ ε / 4 ≤ G.edgeDensity U V
      symm := ⟨fun i j h => by
        refine ⟨h.1.symm, h.2.1.symm, ?_⟩
        rw [SimpleGraph.edgeDensity_comm]
        exact h.2.2⟩
      loopless := ⟨fun i h => h.1 rfl⟩ }
  have hR_cf : R.CliqueFree 3 := by
    intro t ht
    rw [SimpleGraph.is3Clique_iff] at ht
    obtain ⟨i, j, k, hij, hik, hjk, -⟩ := ht
    let U := (e.symm i).val
    let V := (e.symm j).val
    let W := (e.symm k).val
    have hU : U ∈ P.parts := (e.symm i).property
    have hV : V ∈ P.parts := (e.symm j).property
    have hW : W ∈ P.parts := (e.symm k).property
    have hUV : Disjoint U V := P.disjoint hU hV hij.1
    have hUW : Disjoint U W := P.disjoint hU hW hik.1
    have hVW : Disjoint V W := P.disjoint hV hW hjk.1
    have h2e : 2 * (ε / 8) = ε / 4 := by ring
    have hcnt := SimpleGraph.triangle_counting G
      (by rw [h2e]; exact hij.2.2) hij.2.1 hUV
      (by rw [h2e]; exact hik.2.2) hik.2.1 hUW
      (by rw [h2e]; exact hjk.2.2) hjk.2.1 hVW
    have hUpos : (0 : ℝ) < #U := Nat.cast_pos.mpr (P.nonempty_of_mem_parts hU).card_pos
    have hVpos : (0 : ℝ) < #V := Nat.cast_pos.mpr (P.nonempty_of_mem_parts hV).card_pos
    have hWpos : (0 : ℝ) < #W := Nat.cast_pos.mpr (P.nonempty_of_mem_parts hW).card_pos
    have h1m : (0 : ℝ) < 1 - 2 * (ε / 8) := by linarith
    have hlhs_pos : (0 : ℝ) < (1 - 2 * (ε / 8)) * (ε / 8) ^ 3 * #U * #V * #W := by positivity
    have hclq_empty : G.cliqueFinset 3 = ∅ := SimpleGraph.cliqueFinset_eq_empty_iff.mpr hG
    rw [hclq_empty, Finset.card_empty, Nat.cast_zero] at hcnt
    linarith
  have hR_edges : #R.edgeFinset ≤ m ^ 2 / 4 := by
    have h := hR_cf.card_edgeFinset_le
    rw [Fintype.card_fin, SimpleGraph.turanNumber_two] at h
    exact h
  have hfib_le : ∀ i : Fin m, #(Finset.univ.filter fun u : Fin n => c u = i) ≤ n / m + 1 := by
    intro i
    have hset : (Finset.univ.filter fun u : Fin n => c u = i) = (e.symm i).val := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, c]
      constructor
      · intro hu
        have heq : (⟨P.part u, P.part_mem.2 (Finset.mem_univ u)⟩ : P.parts) = e.symm i :=
          e.injective (by simpa using hu)
        have hpeq : P.part u = (e.symm i).val := congrArg Subtype.val heq
        rw [← hpeq]
        exact P.mem_part_self.mpr (Finset.mem_univ u)
      · intro hu
        have hpeq : P.part u = (e.symm i).val := P.part_eq_of_mem (e.symm i).property hu
        have heq : (⟨P.part u, P.part_mem.2 (Finset.mem_univ u)⟩ : P.parts) = e.symm i :=
          Subtype.ext hpeq
        rw [heq, e.apply_symm_apply]
    rw [hset]
    have hcard := hP₁.card_part_le_average_add_one (e.symm i).property
    simpa [m] using hcard
  let s : HostSpec n M := ⟨⟨m, hm_lt⟩, (c, R)⟩
  refine ⟨s, ?_, ?_⟩
  · have hH_edges : #(hostGraph c R).edgeFinset ≤ #R.edgeFinset * (n / m + 1) ^ 2 :=
      card_edgeFinset_hostGraph_le c R hfib_le
    have hmul : m * (n / m + 1) ≤ n + M := by
      calc
        m * (n / m + 1) = m * (n / m) + m := by ring
        _ ≤ n + m := Nat.add_le_add_right (Nat.mul_div_le n m) m
        _ ≤ n + M := Nat.add_le_add_left hm_le n
    have h4 : 4 * #(hostGraph c R).edgeFinset ≤ (n + M) ^ 2 := by
      calc
        4 * #(hostGraph c R).edgeFinset ≤ 4 * (#R.edgeFinset * (n / m + 1) ^ 2) :=
          Nat.mul_le_mul_left 4 hH_edges
        _ = (4 * #R.edgeFinset) * (n / m + 1) ^ 2 := by ring
        _ ≤ (4 * (m ^ 2 / 4)) * (n / m + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hR_edges)
        _ ≤ m ^ 2 * (n / m + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_div_le (m ^ 2) 4)
        _ = (m * (n / m + 1)) ^ 2 := by ring
        _ ≤ (n + M) ^ 2 := Nat.pow_le_pow_left hmul 2
    change #(hostGraph c R).edgeFinset ≤ (n + M) ^ 2 / 4
    omega
  · have hred_le_H : G.regularityReduced P (ε / 8) (ε / 4) ≤ hostOfSpec s := by
      intro u v huv
      obtain ⟨-, U, hU, V, hV, huU, hvV, hUV, hunif, hdens⟩ := huv
      have hpu : P.part u = U := P.part_eq_of_mem hU huU
      have hpv : P.part v = V := P.part_eq_of_mem hV hvV
      have heu : e.symm (c u) = ⟨U, hU⟩ := by
        simp only [c, e.symm_apply_apply]
        exact Subtype.ext hpu
      have hev : e.symm (c v) = ⟨V, hV⟩ := by
        simp only [c, e.symm_apply_apply]
        exact Subtype.ext hpv
      change (e.symm (c u)).val ≠ (e.symm (c v)).val ∧
        G.IsUniform (ε / 8) (e.symm (c u)).val (e.symm (c v)).val ∧
        ε / 4 ≤ G.edgeDensity (e.symm (c u)).val (e.symm (c v)).val
      rw [heu, hev]
      exact ⟨hUV, hunif, hdens⟩
    have h4_le : 4 / ε ≤ (#P.parts : ℝ) := (Nat.le_ceil (4 / ε)).trans (Nat.cast_le.mpr hP₂)
    have haux := SimpleGraph.regularityReduced_edges_card_aux (G := G) hε0 hP₁ hP₄ h4_le
    have hdiff_lt :
        (#G.edgeFinset - #(G.regularityReduced P (ε / 8) (ε / 4)).edgeFinset : ℝ) <
          ε * (n ^ 2 : ℕ) := by
      rw [Fintype.card_fin] at haux
      linarith
    have hred_sub_G : (G.regularityReduced P (ε / 8) (ε / 4)).edgeFinset ⊆ G.edgeFinset :=
      SimpleGraph.edgeFinset_mono SimpleGraph.regularityReduced_le
    have hsdiff_sub :
        G.edgeFinset \ (hostOfSpec s).edgeFinset ⊆
          G.edgeFinset \ (G.regularityReduced P (ε / 8) (ε / 4)).edgeFinset :=
      Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (SimpleGraph.edgeFinset_mono hred_le_H)
    have hcard_le_real :
        (#(G.edgeFinset \ (hostOfSpec s).edgeFinset) : ℝ) < ε * (n : ℝ) ^ 2 := by
      have h1 : #(G.edgeFinset \ (hostOfSpec s).edgeFinset) ≤
          #(G.edgeFinset \ (G.regularityReduced P (ε / 8) (ε / 4)).edgeFinset) :=
        Finset.card_le_card hsdiff_sub
      have h2 : (#(G.edgeFinset \ (G.regularityReduced P (ε / 8) (ε / 4)).edgeFinset) : ℝ) =
          (#G.edgeFinset - #(G.regularityReduced P (ε / 8) (ε / 4)).edgeFinset : ℝ) := by
        rw [Finset.card_sdiff_of_subset hred_sub_G, Nat.cast_sub (Finset.card_le_card hred_sub_G)]
      calc
        (#(G.edgeFinset \ (hostOfSpec s).edgeFinset) : ℝ)
            ≤ (#(G.edgeFinset \ (G.regularityReduced P (ε / 8) (ε / 4)).edgeFinset) : ℝ) :=
          Nat.cast_le.mpr h1
        _ = (#G.edgeFinset - #(G.regularityReduced P (ε / 8) (ε / 4)).edgeFinset : ℝ) := h2
        _ < ε * (n ^ 2 : ℕ) := hdiff_lt
        _ = ε * (n : ℝ) ^ 2 := by norm_cast
    exact Nat.le_floor hcard_le_real.le

theorem triangleFreeCount_le_regularity (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (n : ℕ) (hn : ⌈4 / ε⌉₊ ≤ n) :
    let M := SzemerediRegularity.bound (ε / 8) ⌈4 / ε⌉₊
    (triangleFreeCount n : ℝ) ≤
      (((M + 1) * (M + 1) ^ n * 2 ^ (M ^ 2) * 2 ^ ((n + M) ^ 2 / 4) : ℕ) : ℝ) *
        (∑ k ∈ Finset.range (⌊ε * (n : ℝ) ^ 2⌋₊ + 1), ((n.choose 2).choose k : ℝ)) := by
  classical
  intro M
  let K := ⌊ε * (n : ℝ) ^ 2⌋₊
  let GoodSpec := { s : HostSpec n M // #(hostOfSpec s).edgeFinset ≤ (n + M) ^ 2 / 4 }
  let OutSet :=
    ((⊤ : SimpleGraph (Fin n)).edgeFinset.powerset).filter (fun A => #A ≤ K)
  let Code := Σ s : GoodSpec,
    { E_in : Finset (Sym2 (Fin n)) // E_in ∈ (hostOfSpec s.val).edgeFinset.powerset } ×
    { E_out : Finset (Sym2 (Fin n)) // E_out ∈ OutSet }
  let pickSpec : { G : SimpleGraph (Fin n) // G.CliqueFree 3 } → HostSpec n M := fun G =>
    Classical.choose (exists_good_hostSpec hε0 hε1 hn G.val G.property)
  have hpick : ∀ G : { G : SimpleGraph (Fin n) // G.CliqueFree 3 },
      #(hostOfSpec (pickSpec G)).edgeFinset ≤ (n + M) ^ 2 / 4 ∧
      #(G.val.edgeFinset \ (hostOfSpec (pickSpec G)).edgeFinset) ≤ K := fun G =>
    Classical.choose_spec (exists_good_hostSpec hε0 hε1 hn G.val G.property)
  let enc : { G : SimpleGraph (Fin n) // G.CliqueFree 3 } → Code := fun G =>
    let s : GoodSpec := ⟨pickSpec G, (hpick G).1⟩
    let E_in := G.val.edgeFinset ∩ (hostOfSpec s.val).edgeFinset
    let E_out := G.val.edgeFinset \ (hostOfSpec s.val).edgeFinset
    have hE_in : E_in ∈ (hostOfSpec s.val).edgeFinset.powerset :=
      Finset.mem_powerset.mpr Finset.inter_subset_right
    have hE_out : E_out ∈ OutSet := by
      simp only [OutSet, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.sdiff_subset.trans (SimpleGraph.edgeFinset_mono le_top), (hpick G).2⟩
    ⟨s, ⟨E_in, hE_in⟩, ⟨E_out, hE_out⟩⟩
  have henc : Function.Injective enc := by
    intro G₁ G₂ h
    have hE_in :
        G₁.val.edgeFinset ∩ (hostOfSpec (pickSpec G₁)).edgeFinset =
          G₂.val.edgeFinset ∩ (hostOfSpec (pickSpec G₂)).edgeFinset := by
      have := congrArg (fun x : Code => x.2.1.val) h
      simpa [enc] using this
    have hE_out :
        G₁.val.edgeFinset \ (hostOfSpec (pickSpec G₁)).edgeFinset =
          G₂.val.edgeFinset \ (hostOfSpec (pickSpec G₂)).edgeFinset := by
      have := congrArg (fun x : Code => x.2.2.val) h
      simpa [enc] using this
    have hedge : G₁.val.edgeFinset = G₂.val.edgeFinset := by
      have hunion : ∀ A B : Finset (Sym2 (Fin n)), (A ∩ B) ∪ (A \ B) = A := fun A B =>
        (Finset.union_comm _ _).trans (Finset.sdiff_union_inter A B)
      rw [← hunion G₁.val.edgeFinset (hostOfSpec (pickSpec G₁)).edgeFinset,
        ← hunion G₂.val.edgeFinset (hostOfSpec (pickSpec G₂)).edgeFinset,
        hE_in, hE_out]
    exact Subtype.ext (SimpleGraph.edgeFinset_inj.mp hedge)
  have hOut_card : #OutSet ≤ ∑ k ∈ Finset.range (K + 1), (n.choose 2).choose k := by
    have htop : #(⊤ : SimpleGraph (Fin n)).edgeFinset = n.choose 2 := by
      simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
    have h := card_subsets_card_le (⊤ : SimpleGraph (Fin n)).edgeFinset K
    rwa [htop] at h
  have hGood_card : Fintype.card GoodSpec ≤ (M + 1) * (M + 1) ^ n * 2 ^ (M ^ 2) := by
    calc
      Fintype.card GoodSpec ≤ Fintype.card (HostSpec n M) := Fintype.card_subtype_le _
      _ = Nat.card (HostSpec n M) := (Nat.card_eq_fintype_card).symm
      _ ≤ (M + 1) * (M + 1) ^ n * 2 ^ (M ^ 2) := card_hostSpec_le n M
  have hCode_card :
      Fintype.card Code ≤
        (M + 1) * (M + 1) ^ n * 2 ^ (M ^ 2) * 2 ^ ((n + M) ^ 2 / 4) *
          (∑ k ∈ Finset.range (K + 1), (n.choose 2).choose k) := by
    rw [Fintype.card_sigma]
    calc
      ∑ s : GoodSpec,
          Fintype.card
            ({ E_in : Finset (Sym2 (Fin n)) // E_in ∈ (hostOfSpec s.val).edgeFinset.powerset } ×
              { E_out : Finset (Sym2 (Fin n)) // E_out ∈ OutSet })
          ≤ ∑ _s : GoodSpec,
              2 ^ ((n + M) ^ 2 / 4) * (∑ k ∈ Finset.range (K + 1), (n.choose 2).choose k) := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Finset.card_powerset]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) s.property) hOut_card
      _ = Fintype.card GoodSpec *
          (2 ^ ((n + M) ^ 2 / 4) * (∑ k ∈ Finset.range (K + 1), (n.choose 2).choose k)) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ ((M + 1) * (M + 1) ^ n * 2 ^ (M ^ 2)) *
          (2 ^ ((n + M) ^ 2 / 4) * (∑ k ∈ Finset.range (K + 1), (n.choose 2).choose k)) :=
        Nat.mul_le_mul_right _ hGood_card
      _ = (M + 1) * (M + 1) ^ n * 2 ^ (M ^ 2) * 2 ^ ((n + M) ^ 2 / 4) *
          (∑ k ∈ Finset.range (K + 1), (n.choose 2).choose k) := by ring
  have hnat :
      triangleFreeCount n ≤
        (M + 1) * (M + 1) ^ n * 2 ^ (M ^ 2) * 2 ^ ((n + M) ^ 2 / 4) *
          (∑ k ∈ Finset.range (K + 1), (n.choose 2).choose k) := by
    unfold triangleFreeCount
    calc
      Nat.card { G : SimpleGraph (Fin n) // G.CliqueFree 3 } ≤ Nat.card Code :=
        Nat.card_le_card_of_injective enc henc
      _ = Fintype.card Code := Nat.card_eq_fintype_card
      _ ≤ _ := hCode_card
  have hreal : (triangleFreeCount n : ℝ) ≤
      (((M + 1) * (M + 1) ^ n * 2 ^ (M ^ 2) * 2 ^ ((n + M) ^ 2 / 4) *
        (∑ k ∈ Finset.range (K + 1), (n.choose 2).choose k) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat
  simpa [Nat.cast_mul, Nat.cast_sum, K] using hreal

theorem triangleFreeCount_ge_pow_quarter (n : ℕ) :
    2 ^ (n ^ 2 / 4) ≤ triangleFreeCount n := by
  classical
  let T := SimpleGraph.turanGraph n 2
  have hT_cf : T.CliqueFree 3 := SimpleGraph.turanGraph_cliqueFree (by omega : 0 < 2)
  let f : { E : Finset (Sym2 (Fin n)) // E ∈ T.edgeFinset.powerset } →
      { G : SimpleGraph (Fin n) // G.CliqueFree 3 } := fun E =>
    let G := SimpleGraph.fromEdgeSet (E.val : Set (Sym2 (Fin n)))
    have hG_le : G ≤ T := by
      intro u v huv
      have hmem : s(u, v) ∈ E.val := by
        simpa [G, SimpleGraph.fromEdgeSet_adj] using huv.1
      have hmemT : s(u, v) ∈ T.edgeFinset := Finset.mem_powerset.mp E.property hmem
      exact SimpleGraph.mem_edgeFinset.mp hmemT
    ⟨G, hT_cf.anti hG_le⟩
  have hf : Function.Injective f := by
    intro E₁ E₂ h
    have hG : SimpleGraph.fromEdgeSet (E₁.val : Set (Sym2 (Fin n))) =
        SimpleGraph.fromEdgeSet (E₂.val : Set (Sym2 (Fin n))) := congrArg Subtype.val h
    apply Subtype.ext
    ext e
    refine Sym2.ind (fun u v => ?_) e
    by_cases huv : u = v
    · subst huv
      have h1 : s(u, u) ∉ E₁.val := fun hm =>
        T.loopless.irrefl u (SimpleGraph.mem_edgeFinset.mp (Finset.mem_powerset.mp E₁.property hm))
      have h2 : s(u, u) ∉ E₂.val := fun hm =>
        T.loopless.irrefl u (SimpleGraph.mem_edgeFinset.mp (Finset.mem_powerset.mp E₂.property hm))
      simp [h1, h2]
    · have hadj : (SimpleGraph.fromEdgeSet (E₁.val : Set (Sym2 (Fin n)))).Adj u v ↔
          (SimpleGraph.fromEdgeSet (E₂.val : Set (Sym2 (Fin n)))).Adj u v := by
        rw [hG]
      simpa [SimpleGraph.fromEdgeSet_adj, huv] using hadj
  have hT_card : #T.edgeFinset = n ^ 2 / 4 := by
    simpa [T, SimpleGraph.turanNumber] using SimpleGraph.turanNumber_two (n := n)
  unfold triangleFreeCount
  calc
    2 ^ (n ^ 2 / 4) = #T.edgeFinset.powerset := by rw [Finset.card_powerset, hT_card]
    _ = Fintype.card { E : Finset (Sym2 (Fin n)) // E ∈ T.edgeFinset.powerset } :=
      (Fintype.card_coe _).symm
    _ = Nat.card { E : Finset (Sym2 (Fin n)) // E ∈ T.edgeFinset.powerset } :=
      (Nat.card_eq_fintype_card).symm
    _ ≤ Nat.card { G : SimpleGraph (Fin n) // G.CliqueFree 3 } :=
      Nat.card_le_card_of_injective f hf

theorem triangleFreeCount_pos (n : ℕ) : 0 < triangleFreeCount n :=
  lt_of_lt_of_le (Nat.two_pow_pos _) (triangleFreeCount_ge_pow_quarter n)

theorem logb_triangleFreeCount_eventually_le (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      Real.logb 2 (triangleFreeCount n : ℝ) ≤ (1 / 4 + η) * (n : ℝ) ^ 2 := by
  let δ : ℝ := min (1 / 4) (η / 10)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ14 : δ ≤ 1 / 4 := min_le_left _ _
  have hδη : δ ≤ η / 10 := min_le_right _ _
  have hδ1 : δ < 1 := lt_of_le_of_lt hδ14 (by norm_num)
  let ε : ℝ := δ ^ 2
  have hε0 : 0 < ε := sq_pos_of_pos hδ0
  have hε1 : ε ≤ 1 / 4 := by nlinarith
  let l : ℕ := ⌈4 / ε⌉₊
  let M : ℕ := SzemerediRegularity.bound (ε / 8) l
  let A : ℝ := Real.logb 2 ((M + 1 : ℕ) : ℝ) + (M : ℝ) / 2
  let B : ℝ := Real.logb 2 ((M + 1 : ℕ) : ℝ) + (M : ℝ) ^ 2 + (M : ℝ) ^ 2 / 4
  have hlogM_nonneg : 0 ≤ Real.logb 2 ((M + 1 : ℕ) : ℝ) := by
    apply Real.logb_nonneg (by norm_num)
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le M)
  have hA_nonneg : 0 ≤ A := by positivity
  have hB_nonneg : 0 ≤ B := by positivity
  let N₀ : ℕ := max (max l 1) ⌈2 * (A + B) / η⌉₊
  refine ⟨N₀, fun n hn => ?_⟩
  have hnl : l ≤ n := le_trans (le_trans (le_max_left l 1) (le_max_left _ _)) hn
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right l 1) (le_max_left _ _)) hn
  have hnAB : ⌈2 * (A + B) / η⌉₊ ≤ n := le_trans (le_max_right _ _) hn
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hnr_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hreg := triangleFreeCount_le_regularity ε hε0 hε1 n hnl
  change (triangleFreeCount n : ℝ) ≤
    (((M + 1) * (M + 1) ^ n * 2 ^ (M ^ 2) * 2 ^ ((n + M) ^ 2 / 4) : ℕ) : ℝ) *
      (∑ k ∈ Finset.range (⌊ε * (n : ℝ) ^ 2⌋₊ + 1), ((n.choose 2).choose k : ℝ)) at hreg
  have htail := sum_choose_le_inv_pow (n.choose 2) ⌊ε * (n : ℝ) ^ 2⌋₊ hδ0 hδ1
  have hpref_pos :
      (0 : ℝ) < (((M + 1) * (M + 1) ^ n * 2 ^ (M ^ 2) * 2 ^ ((n + M) ^ 2 / 4) : ℕ) : ℝ) := by
    positivity
  have hbound : (triangleFreeCount n : ℝ) ≤
      (((M + 1) * (M + 1) ^ n * 2 ^ (M ^ 2) * 2 ^ ((n + M) ^ 2 / 4) : ℕ) : ℝ) *
        (δ⁻¹ ^ ⌊ε * (n : ℝ) ^ 2⌋₊ * (1 - δ)⁻¹ ^ (n.choose 2)) :=
    hreg.trans (mul_le_mul_of_nonneg_left htail hpref_pos.le)
  have htf_pos : (0 : ℝ) < (triangleFreeCount n : ℝ) :=
    Nat.cast_pos.mpr (triangleFreeCount_pos n)
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith
  have hlog_tf : Real.logb 2 (triangleFreeCount n : ℝ) ≤
      Real.logb 2 ((M + 1 : ℕ) : ℝ) + (n : ℝ) * Real.logb 2 ((M + 1 : ℕ) : ℝ) +
        (M : ℝ) ^ 2 + (((n + M) ^ 2 / 4 : ℕ) : ℝ) +
        (⌊ε * (n : ℝ) ^ 2⌋₊ : ℝ) * Real.logb 2 δ⁻¹ +
        ((n.choose 2 : ℕ) : ℝ) * Real.logb 2 (1 - δ)⁻¹ := by
    have hstep := Real.logb_le_logb_of_le h2 htf_pos hbound
    have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    have h1mδ_pos : (0 : ℝ) < 1 - δ := sub_pos.mpr hδ1
    have hrhs :
        Real.logb 2
          ((((M + 1) * (M + 1) ^ n * 2 ^ (M ^ 2) * 2 ^ ((n + M) ^ 2 / 4) : ℕ) : ℝ) *
            (δ⁻¹ ^ ⌊ε * (n : ℝ) ^ 2⌋₊ * (1 - δ)⁻¹ ^ (n.choose 2))) =
        Real.logb 2 ((M + 1 : ℕ) : ℝ) + (n : ℝ) * Real.logb 2 ((M + 1 : ℕ) : ℝ) +
          (M : ℝ) ^ 2 + (((n + M) ^ 2 / 4 : ℕ) : ℝ) +
          (⌊ε * (n : ℝ) ^ 2⌋₊ : ℝ) * Real.logb 2 δ⁻¹ +
          ((n.choose 2 : ℕ) : ℝ) * Real.logb 2 (1 - δ)⁻¹ := by
      have hcast :
          (((M + 1) * (M + 1) ^ n * 2 ^ (M ^ 2) * 2 ^ ((n + M) ^ 2 / 4) : ℕ) : ℝ) =
            ((M + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) ^ n * (2 : ℝ) ^ (M ^ 2) *
              (2 : ℝ) ^ ((n + M) ^ 2 / 4) := by
        push_cast
        rfl
      rw [hcast, Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_pow,
        Real.logb_self_eq_one h2, mul_one, mul_one]
      push_cast
      ring
    linarith
  have hquad_le : (((n + M) ^ 2 / 4 : ℕ) : ℝ) ≤
      (n : ℝ) ^ 2 / 4 + ((M : ℝ) / 2) * (n : ℝ) + (M : ℝ) ^ 2 / 4 := by
    have h4 : (4 * ((n + M) ^ 2 / 4) : ℕ) ≤ (n + M) ^ 2 := Nat.mul_div_le _ 4
    have h4r : (4 : ℝ) * (((n + M) ^ 2 / 4 : ℕ) : ℝ) ≤ ((n : ℝ) + (M : ℝ)) ^ 2 := by
      exact_mod_cast h4
    nlinarith
  have hlog_inv_δ : δ * Real.logb 2 δ⁻¹ ≤ 2 := by
    rw [Real.logb, ← mul_div_assoc, div_le_iff₀ hlog2_pos]
    have hln : Real.log δ⁻¹ ≤ δ⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hδ0)
    have hmul : δ * Real.log δ⁻¹ ≤ 1 := by
      calc
        δ * Real.log δ⁻¹ ≤ δ * (δ⁻¹ - 1) := mul_le_mul_of_nonneg_left hln hδ0.le
        _ = 1 - δ := by field_simp
        _ ≤ 1 := by linarith
    linarith
  have hlog_inv_δ_nonneg : 0 ≤ Real.logb 2 δ⁻¹ := by
    apply Real.logb_nonneg h2
    exact (one_le_inv₀ hδ0).mpr hδ1.le
  have hterm3 : (⌊ε * (n : ℝ) ^ 2⌋₊ : ℝ) * Real.logb 2 δ⁻¹ ≤ 2 * δ * (n : ℝ) ^ 2 := by
    have hfl : (⌊ε * (n : ℝ) ^ 2⌋₊ : ℝ) ≤ δ ^ 2 * (n : ℝ) ^ 2 :=
      Nat.floor_le (by positivity)
    calc
      (⌊ε * (n : ℝ) ^ 2⌋₊ : ℝ) * Real.logb 2 δ⁻¹
          ≤ (δ ^ 2 * (n : ℝ) ^ 2) * Real.logb 2 δ⁻¹ :=
        mul_le_mul_of_nonneg_right hfl hlog_inv_δ_nonneg
      _ = δ * (δ * Real.logb 2 δ⁻¹) * (n : ℝ) ^ 2 := by ring
      _ ≤ δ * 2 * (n : ℝ) ^ 2 := by
        gcongr
      _ = 2 * δ * (n : ℝ) ^ 2 := by ring
  have hlog_1mδ : Real.logb 2 (1 - δ)⁻¹ ≤ 4 * δ := by
    have h1mδ_pos : (0 : ℝ) < 1 - δ := sub_pos.mpr hδ1
    rw [Real.logb, div_le_iff₀ hlog2_pos]
    have hln : Real.log (1 - δ)⁻¹ ≤ (1 - δ)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1mδ_pos)
    have hfrac : (1 - δ)⁻¹ - 1 ≤ 2 * δ := by
      have h1 : (1 - δ)⁻¹ - 1 = δ / (1 - δ) := by field_simp; ring
      rw [h1, div_le_iff₀ h1mδ_pos]
      nlinarith
    have hln2 : Real.log (1 - δ)⁻¹ ≤ 2 * δ := hln.trans hfrac
    nlinarith
  have hlog_1mδ_nonneg : 0 ≤ Real.logb 2 (1 - δ)⁻¹ := by
    apply Real.logb_nonneg h2
    exact (one_le_inv₀ (sub_pos.mpr hδ1)).mpr (by linarith)
  have hchoose_le : ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    have hnat : 2 * n.choose 2 ≤ n ^ 2 := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
      calc
        n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
        _ = n ^ 2 := (sq n).symm
    have hr : (2 : ℝ) * ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hnat
    linarith
  have hterm4 : ((n.choose 2 : ℕ) : ℝ) * Real.logb 2 (1 - δ)⁻¹ ≤ 2 * δ * (n : ℝ) ^ 2 := by
    calc
      ((n.choose 2 : ℕ) : ℝ) * Real.logb 2 (1 - δ)⁻¹
          ≤ ((n : ℝ) ^ 2 / 2) * (4 * δ) :=
        mul_le_mul hchoose_le hlog_1mδ hlog_1mδ_nonneg (by positivity)
      _ = 2 * δ * (n : ℝ) ^ 2 := by ring
  have hlin : A * (n : ℝ) + B ≤ (η / 2) * (n : ℝ) ^ 2 := by
    have hceil : 2 * (A + B) / η ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hnAB)
    have hAB_le : A + B ≤ (η / 2) * (n : ℝ) := by
      rw [div_le_iff₀ hη] at hceil
      linarith
    calc
      A * (n : ℝ) + B ≤ A * (n : ℝ) + B * (n : ℝ) := by
        nlinarith
      _ = (A + B) * (n : ℝ) := by ring
      _ ≤ ((η / 2) * (n : ℝ)) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hAB_le hnr_pos.le
      _ = (η / 2) * (n : ℝ) ^ 2 := by ring
  have hmain : Real.logb 2 (triangleFreeCount n : ℝ) ≤
      (n : ℝ) ^ 2 / 4 + (A * (n : ℝ) + B) + 4 * δ * (n : ℝ) ^ 2 := by
    dsimp [A, B]
    linarith
  nlinarith

theorem erdos_kleitman_rothschild_leading_order :
    Filter.Tendsto
      (fun n : ℕ => Real.logb 2 (triangleFreeCount (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2)
      Filter.atTop (nhds (1 / 4 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := logb_triangleFreeCount_eventually_le (ε / 2) (by positivity)
  let N₂ : ℕ := ⌈1 / ε⌉₊ + 1
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  let m : ℕ := n + 1
  have hm1 : N₁ ≤ m := le_trans (le_trans (le_max_left _ _) hn) (Nat.le_succ n)
  have hm2 : N₂ ≤ m := le_trans (le_trans (le_max_right _ _) hn) (Nat.le_succ n)
  have hmr_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hmsq_pos : (0 : ℝ) < (m : ℝ) ^ 2 := sq_pos_of_pos hmr_pos
  have hup : Real.logb 2 (triangleFreeCount m : ℝ) / (m : ℝ) ^ 2 ≤ 1 / 4 + ε / 2 := by
    rw [div_le_iff₀ hmsq_pos]
    exact hN₁ m hm1
  have hlow_log : ((m ^ 2 / 4 : ℕ) : ℝ) ≤ Real.logb 2 (triangleFreeCount m : ℝ) := by
    have hpow : ((2 ^ (m ^ 2 / 4) : ℕ) : ℝ) ≤ (triangleFreeCount m : ℝ) :=
      Nat.cast_le.mpr (triangleFreeCount_ge_pow_quarter m)
    have h2 : (1 : ℝ) < 2 := by norm_num
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (m ^ 2 / 4) := by positivity
    calc
      ((m ^ 2 / 4 : ℕ) : ℝ) = Real.logb 2 ((2 : ℝ) ^ (m ^ 2 / 4)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one h2, mul_one]
      _ ≤ Real.logb 2 (triangleFreeCount m : ℝ) := by
        apply Real.logb_le_logb_of_le h2 hpos
        simpa [Nat.cast_pow] using hpow
  have hdiv_ge : ((m : ℝ) ^ 2 - 4) / 4 ≤ ((m ^ 2 / 4 : ℕ) : ℝ) := by
    have hnat : m ^ 2 ≤ 4 * (m ^ 2 / 4) + 3 := by omega
    have hr : (m : ℝ) ^ 2 ≤ 4 * ((m ^ 2 / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast hnat
    linarith
  have h1_div_msq : 1 / (m : ℝ) ^ 2 < ε := by
    have hge : 1 / ε < (m : ℝ) := by
      have hc : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have hlt : (⌈1 / ε⌉₊ : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : ⌈1 / ε⌉₊ < m)
      linarith
    have hge1 : (1 : ℝ) ≤ (m : ℝ) := by
      have : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le n)
      exact_mod_cast this
    have hsq_ge : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    rw [div_lt_iff₀ hmsq_pos]
    have hmul : 1 < ε * (m : ℝ) := by
      rwa [div_lt_iff₀ hε, mul_comm] at hge
    nlinarith
  have hlow : 1 / 4 - ε < Real.logb 2 (triangleFreeCount m : ℝ) / (m : ℝ) ^ 2 := by
    have h1 : 1 / 4 - 1 / (m : ℝ) ^ 2 ≤ Real.logb 2 (triangleFreeCount m : ℝ) / (m : ℝ) ^ 2 := by
      rw [le_div_iff₀ hmsq_pos]
      have hcalc : (1 / 4 - 1 / (m : ℝ) ^ 2) * (m : ℝ) ^ 2 = ((m : ℝ) ^ 2 - 4) / 4 := by
        field_simp
      rw [hcalc]
      exact hdiv_ge.trans hlow_log
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

assert_pure_kernel sum_choose_le_inv_pow
assert_pure_kernel triangleFreeCount_le_regularity
assert_pure_kernel triangleFreeCount_ge_pow_quarter
assert_pure_kernel triangleFreeCount_pos
assert_pure_kernel logb_triangleFreeCount_eventually_le
assert_pure_kernel erdos_kleitman_rothschild_leading_order

assert_no_sorry sum_choose_le_inv_pow
assert_no_sorry triangleFreeCount_le_regularity
assert_no_sorry triangleFreeCount_ge_pow_quarter
assert_no_sorry triangleFreeCount_pos
assert_no_sorry logb_triangleFreeCount_eventually_le
assert_no_sorry erdos_kleitman_rothschild_leading_order

end PhysProof.Pregeometry.KleitmanRothschild
