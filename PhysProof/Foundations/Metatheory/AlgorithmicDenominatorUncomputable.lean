import PhysProof.Foundations.AlgorithmicInfo.CanonicalKPlain
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Metatheory.StatementCoupling

/-! Plain Kolmogorov Complexity Barriers — In Mathlib's fixed numbering, no computable rational rule satisfies α(K_plain+1) ≤ est ≤ K_plain+1 (α > 0); if c₀ halts on finite S, fixed-length table K_plain is unbounded; KT is computable. -/

namespace PhysProof.Metatheory.AlgorithmicDenominatorUncomputable

open PhysProof.AlgorithmicInfo PhysProof.KolmogorovUncomputable
open Nat.Partrec (Code)

def encodesTable (c : Code) (M tbl : ℕ) : Prop :=
  ∃ ys : List ℕ,
    ys.length = M ∧
    (∀ (i : ℕ) (hi : i < ys.length), ys[i] ∈ c.eval i) ∧
    tbl = Encodable.encode ys

private lemma exists_computable_of_list (ys : List ℕ) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ (i : ℕ) (hi : i < ys.length), f i = ys[i] := by
  induction ys with
  | nil =>
    exact ⟨fun _ => 0, Computable.const 0, fun i hi => by simp at hi⟩
  | cons a tl ih =>
    obtain ⟨f, hf, hspec⟩ := ih
    have hh : Computable₂ (fun (_ : ℕ) (p : ℕ × ℕ) => f p.1) :=
      hf.comp (Computable.fst.comp Computable.snd)
    refine ⟨fun n => Nat.rec (motive := fun _ => ℕ) a (fun k _ => f k) n,
      (Computable.nat_rec Computable.id (Computable.const a) hh).of_eq (fun _ => rfl), ?_⟩
    intro i hi
    cases i with
    | zero => rfl
    | succ k => exact hspec k (Nat.lt_of_succ_lt_succ hi)

private lemma exists_kPlain_gt_on_injective {g : ℕ → ℕ} (hg : Function.Injective g) (B : ℕ) :
    ∃ y : ℕ, B < K_plain (g y) := by
  obtain ⟨y, hy⟩ := unbounded_of_injective (Kc_injective.comp hg) (2 ^ (B + 1))
  dsimp only [Function.comp_apply] at hy
  refine ⟨y, ?_⟩
  change B < bitLen (Kc (g y))
  unfold bitLen
  have h1 : 2 ^ (B + 1) ≤ Kc (g y) + 1 := by omega
  have h2 := Nat.log_mono_right (b := 2) h1
  rw [Nat.log_pow (by omega)] at h2
  omega

private lemma finite_probe_kPlain_table_unbounded_at
    (S : Finset ℕ) (c₀ : Code) (h₀ : ∀ n ∈ S, (c₀.eval n).Dom)
    (k : ℕ) (hk : ∀ n ∈ S, n < k) (B : ℕ) :
    ∃ (c₁ : Code) (tbl : ℕ),
      (∀ n ∈ S, c₁.eval n = c₀.eval n) ∧
      (∀ n < k + 1, (c₁.eval n).Dom) ∧
      encodesTable c₁ (k + 1) tbl ∧
      B < K_plain tbl := by
  let pref : List ℕ :=
    List.ofFn (fun i : Fin k => if hi : (i : ℕ) ∈ S then (c₀.eval i).get (h₀ i hi) else 0)
  have hpref_len : pref.length = k := List.length_ofFn
  have hinj : Function.Injective (fun y : ℕ => Encodable.encode (pref ++ [y])) := by
    intro y₁ y₂ h
    have hlist : pref ++ [y₁] = pref ++ [y₂] := Encodable.encode_injective h
    simpa using hlist
  obtain ⟨y, hy⟩ := exists_kPlain_gt_on_injective hinj B
  let ys : List ℕ := pref ++ [y]
  have hys_len : ys.length = k + 1 := by
    simp [ys, hpref_len]
  obtain ⟨f, hf, hf_spec⟩ := exists_computable_of_list ys
  obtain ⟨c₁, hc₁⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf)
  have heval : ∀ n : ℕ, c₁.eval n = Part.some (f n) := fun n => congrFun hc₁ n
  refine ⟨c₁, Encodable.encode ys, ?_, ?_, ?_, hy⟩
  · intro n hn
    have hnk : n < k := hk n hn
    have hny : n < ys.length := by omega
    have hfn : f n = ys[n] := hf_spec n hny
    have hysn : ys[n] = pref[n]'(by omega) := List.getElem_append_left (by omega)
    have hprefn : pref[n]'(by omega) = (c₀.eval n).get (h₀ n hn) := by
      simp [pref, hn]
    have hc0 : c₀.eval n = Part.some ((c₀.eval n).get (h₀ n hn)) :=
      Part.eq_some_iff.mpr (Part.get_mem (h₀ n hn))
    rw [heval n, hfn, hysn, hprefn]
    exact hc0.symm
  · intro n _
    rw [heval n]
    exact Part.some_dom (f n)
  · refine ⟨ys, hys_len, ?_, rfl⟩
    intro i hi
    rw [heval i, hf_spec i hi]
    exact Part.mem_some _

theorem kPlain_no_computable_factor_approx
    (αNum αDen : ℕ) (hαNum : 0 < αNum) (hαDen : 0 < αDen) :
    ¬ ∃ (estNum estDen : ℕ → ℕ),
      Computable estNum ∧ Computable estDen ∧
      ∀ x : ℕ,
        0 < estDen x ∧
        ((αNum : ℝ) / (αDen : ℝ)) * ((K_plain x + 1 : ℕ) : ℝ) ≤
          (estNum x : ℝ) / (estDen x : ℝ) ∧
        (estNum x : ℝ) / (estDen x : ℝ) ≤ ((K_plain x + 1 : ℕ) : ℝ) := by
  rintro ⟨estNum, estDen, hNum, hDen, hspec⟩
  let L : ℕ → ℕ := fun x => estNum x / estDen x - 1
  have hL_comp : Computable L :=
    Primrec.nat_sub.to_comp.comp (Primrec.nat_div.to_comp.comp hNum hDen) (Computable.const 1)
  have hL_le : ∀ x : ℕ, L x ≤ Kc x := by
    intro x
    obtain ⟨hpos, -, hhi⟩ := hspec x
    have hden_pos : (0 : ℝ) < (estDen x : ℝ) := Nat.cast_pos.mpr hpos
    have hmulR : (estNum x : ℝ) ≤ ((K_plain x + 1 : ℕ) : ℝ) * (estDen x : ℝ) :=
      (div_le_iff₀ hden_pos).mp hhi
    have hmulN : estNum x ≤ (K_plain x + 1) * estDen x := by
      exact_mod_cast hmulR
    have hdiv : estNum x / estDen x ≤ K_plain x + 1 :=
      Nat.div_le_of_le_mul (by rw [mul_comm]; exact hmulN)
    have hbit : K_plain x ≤ Kc x := bitLen_le_self (Kc x)
    change estNum x / estDen x - 1 ≤ Kc x
    omega
  have hL_unb : ∀ b : ℕ, ∃ x : ℕ, b < L x := by
    intro b
    obtain ⟨x, hx⟩ := K_plain_unbounded ((b + 2) * αDen)
    refine ⟨x, ?_⟩
    obtain ⟨hpos, hlo, -⟩ := hspec x
    have hαDenR : (0 : ℝ) < (αDen : ℝ) := Nat.cast_pos.mpr hαDen
    have hdenR : (0 : ℝ) < (estDen x : ℝ) := Nat.cast_pos.mpr hpos
    have hlo' : ((αNum : ℝ) * ((K_plain x + 1 : ℕ) : ℝ)) / (αDen : ℝ) ≤
        (estNum x : ℝ) / (estDen x : ℝ) := by
      simpa [div_mul_eq_mul_div] using hlo
    have hcrossR : ((αNum : ℝ) * ((K_plain x + 1 : ℕ) : ℝ)) * (estDen x : ℝ) ≤
        (estNum x : ℝ) * (αDen : ℝ) := by
      have h1 := (div_le_div_iff₀ hαDenR hdenR).mp hlo'
      exact h1
    have hcrossN : αNum * (K_plain x + 1) * estDen x ≤ estNum x * αDen := by
      exact_mod_cast hcrossR
    have hstep1 : (b + 2) * αDen ≤ K_plain x + 1 := by omega
    have hstep2 : (b + 2) * αDen ≤ αNum * (K_plain x + 1) := by
      have h1 : 1 * (K_plain x + 1) ≤ αNum * (K_plain x + 1) :=
        Nat.mul_le_mul_right (K_plain x + 1) hαNum
      omega
    have hstep3 : ((b + 2) * estDen x) * αDen ≤ estNum x * αDen := by
      calc
        ((b + 2) * estDen x) * αDen = ((b + 2) * αDen) * estDen x := by ring
        _ ≤ (αNum * (K_plain x + 1)) * estDen x := Nat.mul_le_mul_right (estDen x) hstep2
        _ ≤ estNum x * αDen := hcrossN
    have hstep4 : (b + 2) * estDen x ≤ estNum x := Nat.le_of_mul_le_mul_right hstep3 hαDen
    have hdiv : b + 2 ≤ estNum x / estDen x := (Nat.le_div_iff_mul_le hpos).mpr hstep4
    change b < estNum x / estDen x - 1
    omega
  exact no_computable_unbounded_lower_bound L hL_comp hL_le hL_unb

theorem finite_probe_kPlain_table_unbounded
    (S : Finset ℕ) (c₀ : Code) (h₀ : ∀ n ∈ S, (c₀.eval n).Dom) :
    ∃ M : ℕ,
      (∀ n ∈ S, n < M) ∧
      ∀ B : ℕ,
        ∃ (c₁ : Code) (tbl : ℕ),
          (∀ n ∈ S, c₁.eval n = c₀.eval n) ∧
          (∀ n < M, (c₁.eval n).Dom) ∧
          encodesTable c₁ M tbl ∧
          B < K_plain tbl := by
  have hbound : ∃ k : ℕ, ∀ n ∈ S, n < k := by
    clear h₀
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨0, fun n hn => by simp at hn⟩
    | @insert a s _ ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨max (a + 1) k, fun n hn => ?_⟩
      rcases Finset.mem_insert.mp hn with rfl | hns
      · exact lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _)
      · exact lt_of_lt_of_le (hk n hns) (le_max_right _ _)
  obtain ⟨k, hk⟩ := hbound
  refine ⟨k + 1, fun n hn => Nat.lt_succ_of_lt (hk n hn), ?_⟩
  intro B
  exact finite_probe_kPlain_table_unbounded_at S c₀ h₀ k hk B

theorem kPlain_examples_and_controls :
    ((¬ ∃ (estNum estDen : ℕ → ℕ),
      Computable estNum ∧ Computable estDen ∧
      ∀ x : ℕ,
        0 < estDen x ∧
        ((1 : ℝ) / (2 : ℝ)) * ((K_plain x + 1 : ℕ) : ℝ) ≤
          (estNum x : ℝ) / (estDen x : ℝ) ∧
        (estNum x : ℝ) / (estDen x : ℝ) ≤ ((K_plain x + 1 : ℕ) : ℝ)) ∧
    (∃ (estNum estDen : ℕ → ℕ),
      ∀ x : ℕ,
        0 < estDen x ∧
        ((1 : ℝ) / (1 : ℝ)) * ((K_plain x + 1 : ℕ) : ℝ) ≤
          (estNum x : ℝ) / (estDen x : ℝ) ∧
        (estNum x : ℝ) / (estDen x : ℝ) ≤ ((K_plain x + 1 : ℕ) : ℝ))) ∧
    (∃ (estNum estDen : ℕ → ℕ),
      Computable estNum ∧ Computable estDen ∧
      ∀ x : ℕ,
        0 < estDen x ∧
        ((1 : ℝ) / (1 : ℝ)) * ((KT x + 1 : ℕ) : ℝ) ≤
          (estNum x : ℝ) / (estDen x : ℝ) ∧
        (estNum x : ℝ) / (estDen x : ℝ) ≤ ((KT x + 1 : ℕ) : ℝ)) ∧
    (let S : Finset ℕ := {0, 1, 2};
      (∀ n ∈ S, (Code.succ.eval n).Dom) ∧
      encodesTable Code.succ 3 (Encodable.encode ([1, 2, 3] : List ℕ)) ∧
      (∀ n ∈ S, n < 4) ∧
      ∃ (c₁ : Code) (tbl : ℕ),
        (∀ n ∈ S, c₁.eval n = Code.succ.eval n) ∧
        (∀ n < 4, (c₁.eval n).Dom) ∧
        encodesTable c₁ 4 tbl ∧
        10 < K_plain tbl) ∧
    (∃ c_div : Code,
      ¬ (c_div.eval 0).Dom ∧
      ¬ ∃ (M : ℕ) (c₁ : Code),
        (0 < M ∧ c₁.eval 0 = c_div.eval 0) ∧
        (∀ n < M, (c₁.eval n).Dom)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa using kPlain_no_computable_factor_approx 1 2 (by omega) (by omega)
  · exact ⟨fun x => K_plain x + 1, fun _ => 1, fun x => ⟨Nat.zero_lt_one, by simp, by simp⟩⟩
  · exact ⟨fun x => KT x + 1, fun _ => 1, Computable.succ.comp KT_computable,
      Computable.const 1, fun x => ⟨Nat.zero_lt_one, by simp, by simp⟩⟩
  · dsimp only
    have hdom : ∀ n ∈ ({0, 1, 2} : Finset ℕ), (Code.succ.eval n).Dom := fun n _ =>
      Part.some_dom (n + 1)
    have hlt3 : ∀ n ∈ ({0, 1, 2} : Finset ℕ), n < 3 := by
      intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      omega
    refine ⟨hdom, ?_, fun n hn => Nat.lt_succ_of_lt (hlt3 n hn),
      finite_probe_kPlain_table_unbounded_at {0, 1, 2} Code.succ hdom 3 hlt3 10⟩
    refine ⟨[1, 2, 3], rfl, ?_, rfl⟩
    intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> exact Part.mem_some _
  · have hdiv : ¬ ((Code.rfind' Code.succ).eval 0).Dom := by
      intro hdom
      obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hdom
      simp only [Code.eval, Nat.unpaired, Nat.unpair_zero, Part.mem_map_iff] at hv
      obtain ⟨n, hn, -⟩ := hv
      have hspec := Nat.rfind_spec hn
      simp at hspec
    refine ⟨Code.rfind' Code.succ, hdiv, ?_⟩
    rintro ⟨M, c₁, ⟨hM, heq⟩, hdom⟩
    exact hdiv (heq ▸ hdom 0 hM)

assert_no_sorry kPlain_no_computable_factor_approx
assert_no_sorry finite_probe_kPlain_table_unbounded
assert_no_sorry kPlain_examples_and_controls

assert_pure_kernel kPlain_no_computable_factor_approx
assert_pure_kernel finite_probe_kPlain_table_unbounded
assert_pure_kernel kPlain_examples_and_controls

assert_statement_coupled kPlain_no_computable_factor_approx [K_plain, Computable]
assert_statement_coupled finite_probe_kPlain_table_unbounded
  [K_plain, encodesTable, Nat.Partrec.Code.eval]
assert_statement_coupled kPlain_examples_and_controls
  [K_plain, KT, Computable, encodesTable, Nat.Partrec.Code.eval]

end PhysProof.Metatheory.AlgorithmicDenominatorUncomputable
