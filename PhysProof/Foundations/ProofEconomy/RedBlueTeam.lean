import Mathlib.Data.Set.Lattice
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.MinMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Red Team / Blue Team (weakest link and additive review) — Tao's red-team/blue-team asymmetry (Mastodon, 2025-07-25) as set algebra. Companion paper: Math 2.0, Compiled. -/

set_option linter.style.longLine false

namespace PhysProof.ProofEconomy

open Set

variable {ι F : Type*}

def blueVuln (vuln : ι → Set F) (B : Set ι) : Set F := ⋃ i ∈ B, vuln i

def redFound (finds : ι → Set F) (R : Set ι) : Set F := ⋃ i ∈ R, finds i

def residual (vuln finds : ι → Set F) (B R : Set ι) : Set F :=
  blueVuln vuln B \ redFound finds R

theorem mem_blueVuln_iff {vuln : ι → Set F} {B : Set ι} {x : F} :
    x ∈ blueVuln vuln B ↔ ∃ i ∈ B, x ∈ vuln i := by
  simp [blueVuln]

theorem blue_secure_iff {vuln : ι → Set F} {B : Set ι} :
    blueVuln vuln B = ∅ ↔ ∀ i ∈ B, vuln i = ∅ := by
  simp [blueVuln]

theorem redFound_union (finds : ι → Set F) (R R' : Set ι) :
    redFound finds (R ∪ R') = redFound finds R ∪ redFound finds R' :=
  Set.biUnion_union R R' finds

theorem blueVuln_mono (vuln : ι → Set F) : Monotone (blueVuln vuln) :=
  fun _ _ h => Set.biUnion_subset_biUnion_left h

theorem redFound_mono (finds : ι → Set F) : Monotone (redFound finds) :=
  fun _ _ h => Set.biUnion_subset_biUnion_left h

theorem blueVuln_insert (vuln : ι → Set F) (B : Set ι) (x : ι) :
    blueVuln vuln (insert x B) = vuln x ∪ blueVuln vuln B := by
  simp [blueVuln]

theorem dual_of_monotone {α β : Type*} [Preorder α] [Preorder β]
    {b : α → Set F} {r : β → Set F} (hb : Monotone b) (hr : Monotone r)
    (B : α) (R : β) :
    Monotone (fun B' => b B' \ r R) ∧ Antitone (fun R' => b B \ r R') :=
  ⟨fun _ _ h => Set.diff_subset_diff_left (hb h),
   fun _ _ h => Set.diff_subset_diff_right (hr h)⟩

theorem red_blue_dual (vuln finds : ι → Set F) (B R : Set ι) :
    Monotone (fun B' => residual vuln finds B' R) ∧
    Antitone (fun R' => residual vuln finds B R') :=
  dual_of_monotone (blueVuln_mono vuln) (redFound_mono finds) B R

theorem blue_strength_eq_biInter (vuln : ι → Set F) (B : Set ι) :
    (blueVuln vuln B)ᶜ = ⋂ i ∈ B, (vuln i)ᶜ := by
  simp [blueVuln, Set.compl_iUnion]

theorem residual_antitone_red {vuln finds : ι → Set F} {B R R' : Set ι} (h : R ⊆ R') :
    residual vuln finds B R' ⊆ residual vuln finds B R :=
  (red_blue_dual vuln finds B R).2 h

theorem false_findings_absorbed {vuln finds : ι → Set F} {B R : Set ι} {j : ι}
    (hfalse : Disjoint (finds j) (blueVuln vuln B)) :
    residual vuln finds B (insert j R) = residual vuln finds B R := by
  ext y
  simp only [residual, redFound, mem_diff, mem_iUnion, mem_insert_iff, exists_prop]
  constructor
  · rintro ⟨hy, hn⟩
    exact ⟨hy, fun ⟨i, hi, hyi⟩ => hn ⟨i, Or.inr hi, hyi⟩⟩
  · rintro ⟨hy, hn⟩
    refine ⟨hy, ?_⟩
    rintro ⟨i, hi | hi, hyi⟩
    · subst hi
      exact hfalse.ne_of_mem hyi hy rfl
    · exact hn ⟨i, hi, hyi⟩

theorem blue_insert_residual_eq_iff {vuln finds : ι → Set F} {B R : Set ι} {x : ι} :
    residual vuln finds (insert x B) R = residual vuln finds B R ↔
      vuln x ⊆ blueVuln vuln B ∪ redFound finds R := by
  unfold residual
  rw [blueVuln_insert]
  constructor
  · intro h y hy
    by_cases hyF : y ∈ redFound finds R
    · exact Or.inr hyF
    · have hmem : y ∈ (vuln x ∪ blueVuln vuln B) \ redFound finds R := ⟨Or.inl hy, hyF⟩
      rw [h] at hmem
      exact Or.inl hmem.1
  · intro h
    ext y
    simp only [Set.mem_diff, Set.mem_union]
    constructor
    · rintro ⟨hy | hy, hyF⟩
      · rcases h hy with h' | h'
        · exact ⟨h', hyF⟩
        · exact absurd h' hyF
      · exact ⟨hy, hyF⟩
    · rintro ⟨hy, hyF⟩
      exact ⟨Or.inr hy, hyF⟩

theorem blue_insert_residual_eq_iff' {vuln finds : ι → Set F} {B R : Set ι} {x : ι} :
    residual vuln finds (insert x B) R = residual vuln finds B R ↔
      vuln x \ blueVuln vuln B ⊆ redFound finds R :=
  blue_insert_residual_eq_iff.trans Set.diff_subset_iff.symm

theorem blue_insert_safe_of_covered {vuln finds : ι → Set F} {B R : Set ι} {x : ι}
    (h : vuln x ⊆ redFound finds R) :
    residual vuln finds (insert x B) R = residual vuln finds B R :=
  blue_insert_residual_eq_iff.2 (h.trans Set.subset_union_right)

theorem blue_insert_residual_eq_iff_of_fresh {vuln finds : ι → Set F} {B R : Set ι} {x : ι}
    (hfresh : Disjoint (vuln x) (blueVuln vuln B)) :
    residual vuln finds (insert x B) R = residual vuln finds B R ↔
      vuln x ⊆ redFound finds R := by
  rw [blue_insert_residual_eq_iff]
  constructor
  · intro h y hy
    rcases h hy with h' | h'
    · exact absurd h' (Set.disjoint_left.1 hfresh hy)
    · exact h'
  · intro h
    exact h.trans Set.subset_union_right

theorem coverage_not_necessary :
    ¬ ∀ (vuln finds : Fin 2 → Set Unit) (B R : Set (Fin 2)) (x : Fin 2),
        residual vuln finds (insert x B) R = residual vuln finds B R →
        vuln x ⊆ redFound finds R := by
  intro h
  have hcov := h (fun _ => Set.univ) (fun _ => ∅) {0} ∅ 1
    (by ext u; simp [residual, blueVuln, redFound])
  have hu : (() : Unit) ∈ (Set.univ : Set Unit) := trivial
  simpa [redFound] using hcov hu

theorem residual_insert {vuln finds : ι → Set F} {B R : Set ι} {x : ι} :
    residual vuln finds (insert x B) R =
      residual vuln finds B R ∪ (vuln x \ redFound finds R) := by
  unfold residual
  rw [blueVuln_insert, Set.union_diff_distrib, Set.union_comm]

def cmVuln : Fin 3 → Set Unit := fun i => if i = 0 then Set.univ else ∅

def cmFinds : Fin 3 → Set Unit := fun i => if i = 1 then Set.univ else ∅

theorem replace_can_hurt :
    residual cmVuln cmFinds {0} {1} = ∅ ∧
    residual cmVuln cmFinds {0} {2} = Set.univ ∧
    residual cmVuln cmFinds {0} ({1} ∪ {2}) = ∅ := by
  refine ⟨?_, ?_, ?_⟩ <;>
    ext u <;> simp [residual, blueVuln, redFound, cmVuln, cmFinds]

noncomputable def triageYield (K t f : ℝ) : ℝ := min K (t + f) * (t / (t + f))

theorem triageYield_ample {K t f : ℝ} (hpos : 0 < t + f) (h : t + f ≤ K) :
    triageYield K t f = t := by
  unfold triageYield
  rw [min_eq_right h]
  field_simp

theorem dilution_iff_triage_binding {K t f f' : ℝ} (hK : 0 < K) (ht : 0 < t) (hf : 0 ≤ f)
    (hf' : 0 < f') :
    triageYield K t (f + f') < triageYield K t f ↔ K < t + (f + f') := by
  have hS : 0 < t + f := add_pos_of_pos_of_nonneg ht hf
  have hS' : 0 < t + (f + f') := by linarith
  constructor
  · intro h
    by_contra hle
    have hle' : t + (f + f') ≤ K := not_lt.1 hle
    rw [triageYield_ample hS' hle', triageYield_ample hS (by linarith)] at h
    exact lt_irrefl _ h
  · intro hlt
    unfold triageYield
    rw [min_eq_left hlt.le]
    rcases le_or_gt K (t + f) with hKS | hKS
    · rw [min_eq_left hKS]
      have hKt : 0 < K * t := mul_pos hK ht
      rw [mul_div_assoc', mul_div_assoc']
      exact div_lt_div_of_pos_left hKt hS (by linarith)
    · have hcancel : (t + f) * (t / (t + f)) = t := by field_simp
      rw [min_eq_right hKS.le, hcancel, mul_div_assoc', div_lt_iff₀ hS']
      nlinarith

noncomputable def filteredYield (K t _f : ℝ) : ℝ := min K t

theorem filteredYield_no_dilution (K t f f' : ℝ) :
    filteredYield K t (f + f') = filteredYield K t f :=
  rfl

theorem triageYield_le_filteredYield {K t f : ℝ} (hK : 0 ≤ K) (ht : 0 ≤ t) (hf : 0 ≤ f) :
    triageYield K t f ≤ filteredYield K t f := by
  rcases (add_nonneg ht hf).lt_or_eq with hpos | h0
  · unfold triageYield filteredYield
    rcases le_total K (t + f) with h | h
    · rw [min_eq_left h]
      refine le_min ?_ ?_
      · exact mul_le_of_le_one_right hK ((div_le_one hpos).2 (by linarith))
      · rw [mul_div_assoc', div_le_iff₀ hpos]
        nlinarith
    · have hcancel : (t + f) * (t / (t + f)) = t := by field_simp
      rw [min_eq_right h, hcancel]
      exact le_min (by linarith) le_rfl
  · have ht0 : t = 0 := by linarith
    have hf0 : f = 0 := by linarith
    subst ht0; subst hf0
    simp [triageYield, filteredYield, hK]

theorem triageYield_mono_true {K t f a : ℝ} (hK : 0 ≤ K) (ht : 0 ≤ t) (hf : 0 ≤ f)
    (ha : 0 ≤ a) :
    triageYield K t f ≤ triageYield K (t + a) f := by
  have hR : 0 ≤ triageYield K (t + a) f := by
    unfold triageYield
    exact mul_nonneg (le_min hK (by linarith)) (div_nonneg (by linarith) (by linarith))
  rcases (add_nonneg ht hf).lt_or_eq with hS | h0
  · have hS' : 0 < t + a + f := by linarith
    unfold triageYield
    rcases le_total K (t + f) with h | h
    · rw [min_eq_left h, min_eq_left (by linarith : K ≤ t + a + f), mul_div_assoc',
        mul_div_assoc', div_le_div_iff₀ hS hS']
      nlinarith [mul_nonneg hK (mul_nonneg ha hf)]
    · have hcancel : (t + f) * (t / (t + f)) = t := by field_simp
      rw [min_eq_right h, hcancel]
      rcases le_total K (t + a + f) with h' | h'
      · rw [min_eq_left h', mul_div_assoc', le_div_iff₀ hS']
        nlinarith [mul_nonneg ht ha, mul_nonneg ht hf]
      · have hcancel' : (t + a + f) * ((t + a) / (t + a + f)) = t + a := by field_simp
        rw [min_eq_right h', hcancel']
        linarith
  · have ht0 : t = 0 := by linarith
    have hf0 : f = 0 := by linarith
    subst ht0; subst hf0
    have hL : triageYield K 0 0 = 0 := by simp [triageYield]
    rw [hL]
    exact hR

theorem trivial_reports_two_readings :
    triageYield 10 5 5 = 5 ∧ triageYield 10 (5 + 15) 5 = 8 ∧
      triageYield 10 5 (5 + 15) = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [triageYield]

example : (blueVuln : (ι → Set F) → Set ι → Set F) = redFound := rfl

example :
    residual (fun i : Fin 2 => if i = 0 then (Set.univ : Set (Fin 100)) else ∅)
      (fun i : Fin 2 => if i = 1 then {k : Fin 100 | k ≠ 0} else ∅) (insert 0 ∅) {1} = {0} := by
  ext k
  simp [residual, blueVuln, redFound]

example : triageYield 10 5 5 = 5 ∧ triageYield 10 5 20 = 2 := by
  constructor <;> norm_num [triageYield]

example : triageYield 10 5 (2 + 3) = triageYield 10 5 2 := by
  norm_num [triageYield]

end PhysProof.ProofEconomy

namespace PhysProof.ProofEconomy
assert_no_sorry mem_blueVuln_iff
assert_no_sorry blue_secure_iff
assert_no_sorry redFound_union
assert_no_sorry blueVuln_mono
assert_no_sorry redFound_mono
assert_no_sorry blueVuln_insert
assert_no_sorry dual_of_monotone
assert_no_sorry red_blue_dual
assert_no_sorry blue_strength_eq_biInter
assert_no_sorry residual_antitone_red
assert_no_sorry false_findings_absorbed
assert_no_sorry blue_insert_residual_eq_iff
assert_no_sorry blue_insert_residual_eq_iff'
assert_no_sorry blue_insert_safe_of_covered
assert_no_sorry blue_insert_residual_eq_iff_of_fresh
assert_no_sorry coverage_not_necessary
assert_no_sorry residual_insert
assert_no_sorry replace_can_hurt
assert_no_sorry triageYield_ample
assert_no_sorry dilution_iff_triage_binding
assert_no_sorry filteredYield_no_dilution
assert_no_sorry triageYield_le_filteredYield
assert_no_sorry triageYield_mono_true
assert_no_sorry trivial_reports_two_readings
assert_pure_kernel mem_blueVuln_iff
assert_pure_kernel blue_secure_iff
assert_pure_kernel redFound_union
assert_pure_kernel blueVuln_mono
assert_pure_kernel redFound_mono
assert_pure_kernel blueVuln_insert
assert_pure_kernel dual_of_monotone
assert_pure_kernel red_blue_dual
assert_pure_kernel blue_strength_eq_biInter
assert_pure_kernel residual_antitone_red
assert_pure_kernel false_findings_absorbed
assert_pure_kernel blue_insert_residual_eq_iff
assert_pure_kernel blue_insert_residual_eq_iff'
assert_pure_kernel blue_insert_safe_of_covered
assert_pure_kernel blue_insert_residual_eq_iff_of_fresh
assert_pure_kernel coverage_not_necessary
assert_pure_kernel residual_insert
assert_pure_kernel replace_can_hurt
assert_pure_kernel triageYield_ample
assert_pure_kernel dilution_iff_triage_binding
assert_pure_kernel filteredYield_no_dilution
assert_pure_kernel triageYield_le_filteredYield
assert_pure_kernel triageYield_mono_true
assert_pure_kernel trivial_reports_two_readings
end PhysProof.ProofEconomy
