import PhysProof.Physics.QFT.Constructive.WilsonStrongCouplingDecay
import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Wilson Lattice Separation — claude-wilson-lattice-separation-2026-10-16. The cyclic distance on ZMod L and the sup (ℓ∞) site distance on the periodic lattice Site d L, to be a pseudometric. -/

noncomputable section

namespace PhysProof.WilsonLatticeSeparation

open MeasureTheory ProbabilityTheory WilsonConfiguration WilsonGibbs ActivatedPlaquette
open LatticeRectangle WilsonPlaquetteGraph WilsonActivatedConnectivity
open WilsonActivatedConnectionBound WilsonStrongCouplingDecay
open scoped ENNReal

def cyclicDist {L : ℕ} (a b : ZMod L) : ℕ :=
  min (b - a).val (a - b).val

theorem cyclicDist_comm {L : ℕ} (a b : ZMod L) : cyclicDist a b = cyclicDist b a := by
  unfold cyclicDist
  exact min_comm _ _

@[simp] theorem cyclicDist_self {L : ℕ} (a : ZMod L) : cyclicDist a a = 0 := by
  simp [cyclicDist]

theorem cyclicDist_le_val_sub {L : ℕ} (a b : ZMod L) : cyclicDist a b ≤ (b - a).val :=
  min_le_left _ _

theorem cyclicDist_eq_min_sub {L : ℕ} [NeZero L] (a b : ZMod L) :
    cyclicDist a b = min (b - a).val (L - (b - a).val) := by
  unfold cyclicDist
  have h : a - b = -(b - a) := by ring
  rw [h, ZMod.neg_val]
  split_ifs with h0
  · rw [h0, ZMod.val_zero]
    simp
  · rfl

theorem cyclicDist_le_half {L : ℕ} [NeZero L] (a b : ZMod L) : 2 * cyclicDist a b ≤ L := by
  rw [cyclicDist_eq_min_sub]
  have := ZMod.val_lt (b - a)
  omega

theorem cyclicDist_triangle {L : ℕ} [NeZero L] (a b c : ZMod L) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  rw [cyclicDist_eq_min_sub, cyclicDist_eq_min_sub, cyclicDist_eq_min_sub]
  have hsum : c - a = (b - a) + (c - b) := by ring
  rw [hsum, ZMod.val_add]
  have hu := ZMod.val_lt (b - a)
  have hv := ZMod.val_lt (c - b)
  rcases Nat.lt_or_ge ((b - a).val + (c - b).val) L with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt]
    omega
  · have hsub : (b - a).val + (c - b).val - L < L := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub]
    omega

theorem cyclicDist_succ_self_le {L : ℕ} (b : ZMod L) : cyclicDist b (b + 1) ≤ 1 := by
  calc cyclicDist b (b + 1) ≤ (b + 1 - b).val := cyclicDist_le_val_sub _ _
    _ = (1 : ZMod L).val := by congr 1; ring
    _ ≤ 1 := by rw [ZMod.val_one_eq_one_mod]; exact Nat.mod_le _ _

theorem cyclicDist_succ_le {L : ℕ} [NeZero L] (a b : ZMod L) :
    cyclicDist a (b + 1) ≤ cyclicDist a b + 1 :=
  (cyclicDist_triangle a b (b + 1)).trans
    (Nat.add_le_add_left (cyclicDist_succ_self_le b) _)

def siteDistSup {d L : ℕ} (x y : Site d L) : ℕ :=
  Finset.univ.sup fun i => cyclicDist (x i) (y i)

theorem cyclicDist_le_siteDistSup {d L : ℕ} (x y : Site d L) (i : Fin d) :
    cyclicDist (x i) (y i) ≤ siteDistSup x y :=
  Finset.le_sup (f := fun i => cyclicDist (x i) (y i)) (Finset.mem_univ i)

theorem siteDistSup_le {d L : ℕ} {x y : Site d L} {n : ℕ}
    (h : ∀ i, cyclicDist (x i) (y i) ≤ n) : siteDistSup x y ≤ n :=
  Finset.sup_le fun i _ => h i

theorem siteDistSup_comm {d L : ℕ} (x y : Site d L) : siteDistSup x y = siteDistSup y x := by
  unfold siteDistSup
  simp only [cyclicDist_comm]

@[simp] theorem siteDistSup_self {d L : ℕ} (x : Site d L) : siteDistSup x x = 0 :=
  Nat.le_zero.mp (siteDistSup_le fun i => by simp)

theorem siteDistSup_triangle {d L : ℕ} [NeZero L] (x y z : Site d L) :
    siteDistSup x z ≤ siteDistSup x y + siteDistSup y z :=
  siteDistSup_le fun i =>
    (cyclicDist_triangle (x i) (y i) (z i)).trans
      (Nat.add_le_add (cyclicDist_le_siteDistSup x y i) (cyclicDist_le_siteDistSup y z i))

theorem siteDistSup_shiftBy_le {d L : ℕ} [NeZero L] (x y : Site d L) (μ : Fin d) :
    siteDistSup x (shiftBy y μ 1) ≤ siteDistSup x y + 1 :=
  siteDistSup_le fun i => by
    by_cases h : i = μ
    · subst h
      simp only [shiftBy, Function.update_self, Nat.cast_one]
      exact (cyclicDist_succ_le (x i) (y i)).trans
        (Nat.add_le_add_right (cyclicDist_le_siteDistSup x y i) 1)
    · simp only [shiftBy, Function.update_of_ne h]
      exact (cyclicDist_le_siteDistSup x y i).trans (Nat.le_succ _)

theorem siteDistSup_shift_self_le {d L : ℕ} [NeZero L] (x : Site d L) (μ : Fin d) :
    siteDistSup (shift x μ) x ≤ 1 := by
  rw [siteDistSup_comm]
  simpa using siteDistSup_shiftBy_le x x μ

theorem siteDistSup_plaqEdge_le {d L : ℕ} [NeZero L] {e : Edge d L} {p : TorusPlaq d L}
    (h : e ∈ plaqEdges p) : siteDistSup e.1 p.1 ≤ 1 := by
  rcases mem_plaqEdges.mp h with rfl | rfl | rfl | rfl
  · simp
  · exact siteDistSup_shift_self_le _ _
  · exact siteDistSup_shift_self_le _ _
  · simp

theorem siteDistSup_adj_le {d L : ℕ} [NeZero L] {p r : TorusPlaq d L}
    (h : (plaqGraph d L).Adj p r) : siteDistSup p.1 r.1 ≤ 2 := by
  obtain ⟨-, e, hp, hr⟩ := h
  calc siteDistSup p.1 r.1 ≤ siteDistSup p.1 e.1 + siteDistSup e.1 r.1 :=
        siteDistSup_triangle _ _ _
    _ ≤ 1 + 1 := Nat.add_le_add
        (by rw [siteDistSup_comm]; exact siteDistSup_plaqEdge_le hp)
        (siteDistSup_plaqEdge_le hr)

theorem siteDistSup_le_walk_length {d L : ℕ} [NeZero L] {p r : TorusPlaq d L}
    (w : (plaqGraph d L).Walk p r) : siteDistSup p.1 r.1 ≤ 2 * w.length := by
  induction w with
  | nil => simp
  | cons hadj w ih =>
    rw [SimpleGraph.Walk.length_cons]
    calc siteDistSup _ _ ≤ siteDistSup _ _ + siteDistSup _ _ := siteDistSup_triangle _ _ _
      _ ≤ 2 + 2 * w.length := Nat.add_le_add (siteDistSup_adj_le hadj) ih
      _ = 2 * (w.length + 1) := by ring

theorem le_edist_of_siteDist {d L : ℕ} [NeZero L] (p r : TorusPlaq d L) (m : ℕ)
    (h : 2 * m ≤ siteDistSup p.1 r.1) : (m : ℕ∞) ≤ (plaqGraph d L).edist p r := by
  unfold SimpleGraph.edist
  refine le_iInf fun w => ?_
  have hw := siteDistSup_le_walk_length w
  exact_mod_cast (show m ≤ w.length by omega)

theorem edist_ge_siteDistSup {d L : ℕ} [NeZero L] (p r : TorusPlaq d L) :
    ((siteDistSup p.1 r.1 / 2 : ℕ) : ℕ∞) ≤ (plaqGraph d L).edist p r :=
  le_edist_of_siteDist p r _ (Nat.mul_div_le _ _)

theorem separatedAt_of_siteDist {d L : ℕ} [NeZero L] (S T : Finset (Edge d L)) (n : ℕ)
    (h : ∀ e ∈ S, ∀ f ∈ T, 2 * n + 2 ≤ siteDistSup e.1 f.1) : SeparatedAt S T n := by
  intro p hp r hr
  obtain ⟨e, he, hep⟩ := mem_touching.mp hp
  obtain ⟨f, hf, hfr⟩ := mem_touching.mp hr
  apply le_edist_of_siteDist
  have h1 := siteDistSup_plaqEdge_le hep
  have h2 := siteDistSup_plaqEdge_le hfr
  have h3 := siteDistSup_triangle e.1 p.1 f.1
  have h4 := siteDistSup_triangle p.1 r.1 f.1
  rw [siteDistSup_comm r.1 f.1] at h4
  have := h e he f hf
  omega

theorem abs_covariance_four_exponential_of_siteDist {N L : ℕ} [NeZero L]
    (S T : Finset (Edge 4 L)) (hST : Disjoint S T)
    (n : ℕ) (hsep : ∀ e ∈ S, ∀ f ∈ T, 2 * n + 2 ≤ siteDistSup e.1 f.1)
    {K : ℕ} (hK : S.card ≤ K)
    {β : ℝ} (hβ : 0 < β) (hβsmall : β < 1 / 80)
    {F G : ConfigSpace N (Edge 4 L) → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hFS : DependsOn F (S : Set _)) (hGT : DependsOn G (T : Set _))
    {MF MG : ℝ} (hMF : 0 ≤ MF) (hMG : 0 ≤ MG)
    (hFb : ∀ U, |F U| ≤ MF) (hGb : ∀ U, |G U| ≤ MG) :
    |covariance F G (wilsonGibbs (torusPlaquettes 4 L) β)| ≤
      MF * MG * (12 * K * activationBound (2 * β) /
        (1 - 20 * activationBound (2 * β))) * Real.exp (-decayRate β * (n : ℝ)) :=
  abs_covariance_four_exponential S T hST n (separatedAt_of_siteDist S T n hsep) hK
    hβ hβsmall hF hG hFS hGT hMF hMG hFb hGb

theorem abs_covariance_four_uniform_of_siteDist {N L : ℕ} [NeZero L]
    (S T : Finset (Edge 4 L)) (hST : Disjoint S T)
    (n : ℕ) (hsep : ∀ e ∈ S, ∀ f ∈ T, 2 * n + 2 ≤ siteDistSup e.1 f.1)
    {K : ℕ} (hK : S.card ≤ K)
    {β : ℝ} (hβ : 0 ≤ β) (hβsmall : β ≤ 1 / 160)
    {F G : ConfigSpace N (Edge 4 L) → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hFS : DependsOn F (S : Set _)) (hGT : DependsOn G (T : Set _))
    {MF MG : ℝ} (hMF : 0 ≤ MF) (hMG : 0 ≤ MG)
    (hFb : ∀ U, |F U| ≤ MF) (hGb : ∀ U, |G U| ≤ MG) :
    |covariance F G (wilsonGibbs (torusPlaquettes 4 L) β)| ≤
      MF * MG * (3 * K / 5) * Real.exp (-Real.log 2 * (n : ℝ)) :=
  abs_covariance_four_uniform S T hST n (separatedAt_of_siteDist S T n hsep) hK
    hβ hβsmall hF hG hFS hGT hMF hMG hFb hGb

theorem siteDistSup_eq_zero_of_L_one {d : ℕ} (x y : Site d 1) : siteDistSup x y = 0 :=
  Nat.le_zero.mp (siteDistSup_le fun i => by
    unfold cyclicDist
    have := ZMod.val_lt (y i - x i)
    omega)

theorem not_siteDist_hyp_of_L_one {d : ℕ} (S T : Finset (Edge d 1)) (hS : S.Nonempty)
    (hT : T.Nonempty) (n : ℕ) :
    ¬ (∀ e ∈ S, ∀ f ∈ T, 2 * n + 2 ≤ siteDistSup e.1 f.1) := by
  intro h
  obtain ⟨e, he⟩ := hS
  obtain ⟨f, hf⟩ := hT
  have := h e he f hf
  rw [siteDistSup_eq_zero_of_L_one] at this
  omega

example : cyclicDist (0 : ZMod 8) 5 = 3 := by decide

example : cyclicDist (0 : ZMod 8) 4 = 4 := by decide

example : cyclicDist (3 : ZMod 8) 3 = 0 := by decide

def originSite8 : Site 4 8 := fun _ => 0

def fourSite8 : Site 4 8 := ![4, 0, 0, 0]

def originLink8 : Edge 4 8 := (originSite8, 0)

def fourLink8 : Edge 4 8 := (fourSite8, 0)

theorem siteDistSup_origin_four : siteDistSup originSite8 fourSite8 = 4 := by
  apply le_antisymm
  · apply siteDistSup_le
    intro i
    fin_cases i <;> decide
  · have hdist : cyclicDist (0 : ZMod 8) 4 = 4 := by decide
    simpa [originSite8, fourSite8, hdist] using
      cyclicDist_le_siteDistSup originSite8 fourSite8 0

theorem separated_origin_four : SeparatedAt ({originLink8} : Finset (Edge 4 8)) {fourLink8} 1 :=
  separatedAt_of_siteDist _ _ 1 fun e he f hf => by
    rw [Finset.mem_singleton] at he hf
    subst he; subst hf
    rw [show (2 * 1 + 2 : ℕ) = 4 from rfl]
    exact siteDistSup_origin_four.ge

example : siteDistSup originSite8 (shiftBy originSite8 0 1) ≤ 1 := by
  simpa using siteDistSup_shiftBy_le originSite8 originSite8 0

assert_no_sorry cyclicDist_le_half
assert_no_sorry cyclicDist_triangle
assert_no_sorry cyclicDist_succ_le
assert_no_sorry siteDistSup_triangle
assert_no_sorry siteDistSup_shiftBy_le
assert_no_sorry siteDistSup_plaqEdge_le
assert_no_sorry siteDistSup_adj_le
assert_no_sorry siteDistSup_le_walk_length
assert_no_sorry le_edist_of_siteDist
assert_no_sorry edist_ge_siteDistSup
assert_no_sorry separatedAt_of_siteDist
assert_no_sorry abs_covariance_four_exponential_of_siteDist
assert_no_sorry abs_covariance_four_uniform_of_siteDist
assert_no_sorry siteDistSup_eq_zero_of_L_one
assert_no_sorry not_siteDist_hyp_of_L_one
assert_no_sorry siteDistSup_origin_four
assert_no_sorry separated_origin_four

assert_pure_kernel cyclicDist_comm
assert_pure_kernel cyclicDist_self
assert_pure_kernel cyclicDist_eq_min_sub
assert_pure_kernel cyclicDist_le_half
assert_pure_kernel cyclicDist_triangle
assert_pure_kernel cyclicDist_succ_self_le
assert_pure_kernel cyclicDist_succ_le
assert_pure_kernel siteDistSup_comm
assert_pure_kernel siteDistSup_self
assert_pure_kernel siteDistSup_triangle
assert_pure_kernel siteDistSup_shiftBy_le
assert_pure_kernel siteDistSup_shift_self_le
assert_pure_kernel siteDistSup_plaqEdge_le
assert_pure_kernel siteDistSup_adj_le
assert_pure_kernel siteDistSup_le_walk_length
assert_pure_kernel le_edist_of_siteDist
assert_pure_kernel edist_ge_siteDistSup
assert_pure_kernel separatedAt_of_siteDist
assert_pure_kernel abs_covariance_four_exponential_of_siteDist
assert_pure_kernel abs_covariance_four_uniform_of_siteDist
assert_pure_kernel siteDistSup_eq_zero_of_L_one
assert_pure_kernel not_siteDist_hyp_of_L_one
assert_pure_kernel siteDistSup_origin_four
assert_pure_kernel separated_origin_four

end PhysProof.WilsonLatticeSeparation
