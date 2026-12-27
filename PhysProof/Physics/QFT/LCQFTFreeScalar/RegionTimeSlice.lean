import PhysProof.Physics.QFT.LCQFTFreeScalar.ConformalRegion
import Batteries.Tactic.OpenPrivate

/-! Time slice for any Green-hyperbolic system on a flat 1+1D region that contains all smooth functions; the wave operator is arbitrary. The proof uses only causal supports and compactness. The region's causal order is that of the flat plane. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff
open scoped PhysProof.LCQFT.FreeScalar.GreenHyperbolicSystem
open scoped PhysProof.LCQFT.FreeScalar.GreenHyperbolicMorphism

namespace PhysProof.LCQFT.FreeScalar.Minkowski2

open private cauchySet_antichain isClosed_cauchyFuture_set isClosed_cauchyPast_set
  isCompact_causalPast_inter_cauchyFuture isCompact_causalFuture_inter_cauchyPast
  from PhysProof.Physics.QFT.LCQFTFreeScalar.Minkowski2LCQFT

def HasAllSmooth {V : Minkowski2Region} (G : GreenHyperbolicSystem V.toGlobHypSpacetime) : Prop :=
  ∀ φ : V.carrier → ℝ, ContDiffOn ℝ ∞ (extendZero V φ) V.carrier →
    ∃ u : G.SmoothFn, G.eval u = φ

theorem regionGreenSystem_hasAllSmooth (V : Minkowski2Region) :
    HasAllSmooth (regionGreenSystem V) :=
  fun φ hφ => ⟨⟨φ, hφ⟩, rfl⟩

theorem exists_pushTest_eq_of_tsupport_subset_range {M N : GlobHypSpacetime.{0}}
    {GM : GreenHyperbolicSystem M} {GN : GreenHyperbolicSystem N}
    (ψ : GreenHyperbolicMorphism GM GN) (h : GN.TestFn)
    (hsub : tsupport (GN.eval (GN.toSmooth h)) ⊆ Set.range ψ.loc.map) :
    ∃ g : GM.TestFn, ψ.pushTest g = h := by
  let u : GM.SmoothFn := ψ.pullSmooth (GN.toSmooth h)
  have hu : ∀ x, GM.eval u x = GN.eval (GN.toSmooth h) (ψ.loc.map x) :=
    fun x => ψ.eval_pullSmooth _ x
  have hK : IsCompact (ψ.loc.map ⁻¹' tsupport (GN.eval (GN.toSmooth h))) := by
    rw [ψ.loc.isOpenEmbedding.isInducing.isCompact_iff, Set.image_preimage_eq_of_subset hsub]
    exact GN.hasCompactSupport h
  have hcomp : HasCompactSupport (GM.eval u) := by
    refine hK.of_isClosed_subset isClosed_closure (closure_minimal (fun x hx => ?_)
      (isClosed_closure.preimage ψ.loc.isOpenEmbedding.continuous))
    rw [Function.mem_support, hu] at hx
    exact subset_tsupport _ hx
  obtain ⟨g, hg⟩ := GM.ofCompactSupport u hcomp
  refine ⟨g, GN.toSmooth_injective (GN.eval_injective (funext fun y => ?_))⟩
  by_cases hy : y ∈ Set.range ψ.loc.map
  · obtain ⟨x, rfl⟩ := hy
    rw [ψ.eval_pushTest_map, hg, hu]
  · rw [ψ.eval_pushTest_notMem g hy]
    exact (image_eq_zero_of_notMem_tsupport fun hm => hy (hsub hm)).symm

theorem regionSystem_exists_cutoffWitness {M : GlobHypSpacetime.{0}} {V : Minkowski2Region}
    {GM : GreenHyperbolicSystem M} {GV : GreenHyperbolicSystem V.toGlobHypSpacetime}
    (hall : HasAllSmooth GV) (ψ : GreenHyperbolicMorphism GM GV)
    (hCauchy : IsCauchyMorphism M V.toGlobHypSpacetime ψ.loc) (f : GV.TestFn) :
    Nonempty (GreenHyperbolicMorphism.TemporalCutoffWitness ψ f) := by
  obtain ⟨S, hSrange, hS⟩ := hCauchy
  let K : Set V.toGlobHypSpacetime.carrier := tsupport (GV.eval (GV.toSmooth f))
  have hK : IsCompact K := GV.hasCompactSupport f
  let R : Set V.carrier := Set.range ψ.loc.map
  have hR_open : IsOpen R := ψ.loc.isOpenEmbedding.isOpen_range
  have hRim_open : IsOpen (Subtype.val '' R : Set (ℝ × ℝ)) :=
    V.isOpen.isOpenMap_subtypeVal R hR_open
  let Vplus : Set V.carrier := {x | ∃ s ∈ S, PlanePrecedes s.val x.val}
  let Vminus : Set V.carrier := {x | ∃ s ∈ S, PlanePrecedes x.val s.val}
  have hV_union : Vplus ∪ Vminus = Set.univ := by
    ext x
    simp only [mem_union, mem_univ, iff_true]
    obtain ⟨s, hs, h | h⟩ := hS.exists_comparable x
    · exact Or.inl ⟨s, hs, h⟩
    · exact Or.inr ⟨s, hs, h⟩
  have hV_inter : Vplus ∩ Vminus = S := by
    ext x
    constructor
    · rintro ⟨⟨s₁, hs₁, h1⟩, ⟨s₂, hs₂, h2⟩⟩
      have hsEq := cauchySet_antichain hS hs₁ hs₂ (planePrecedes_trans h1 h2)
      subst hsEq
      have hxEq : x = s₁ := Subtype.ext (planePrecedes_antisymm h2 h1)
      rwa [hxEq]
    · intro hx
      exact ⟨⟨x, hx, planePrecedes_refl _⟩, ⟨x, hx, planePrecedes_refl _⟩⟩
  have hVplus_closed : IsClosed Vplus := isClosed_cauchyFuture_set hS
  have hVminus_closed : IsClosed Vminus := isClosed_cauchyPast_set hS
  have hK_past_plus : IsCompact ((causalPast V.toGlobHypSpacetime K : Set V.carrier) ∩ Vplus) :=
    isCompact_causalPast_inter_cauchyFuture hS hK
  have hK_fut_minus : IsCompact ((causalFuture V.toGlobHypSpacetime K : Set V.carrier) ∩ Vminus) :=
    isCompact_causalFuture_inter_cauchyPast hS hK
  let J_K : Set V.carrier :=
    causalFuture V.toGlobHypSpacetime K ∪ causalPast V.toGlobHypSpacetime K
  have hJK_closed : IsClosed J_K :=
    (GV.isClosed_causalFuture hK).union
      (GV.isClosed_causalPast hK)
  let SK : Set V.carrier := J_K ∩ S
  have hSK_comp : IsCompact SK := by
    have hsub : SK ⊆ (causalFuture V.toGlobHypSpacetime K ∩ Vminus) ∪
        (causalPast V.toGlobHypSpacetime K ∩ Vplus) := by
      rintro x ⟨hxJ, hxS⟩
      have hxpm : x ∈ Vplus ∩ Vminus := hV_inter.symm ▸ hxS
      rcases hxJ with hxF | hxP
      · exact Or.inl ⟨hxF, hxpm.2⟩
      · exact Or.inr ⟨hxP, hxpm.1⟩
    have hSK_cl : IsClosed SK :=
      hJK_closed.inter (hV_inter ▸ hVplus_closed.inter hVminus_closed)
    exact (hK_fut_minus.union hK_past_plus).of_isClosed_subset hSK_cl hsub
  have hSK_sub_im : Subtype.val '' SK ⊆ (Subtype.val '' R : Set (ℝ × ℝ)) := by
    rintro _ ⟨x, hxSK, rfl⟩
    exact ⟨x, hSrange hxSK.2, rfl⟩
  obtain ⟨ρ₀, W₁_amb, -, hρ₀_comp, hρ₀_ts, hW₁_amb_open, hSK_W₁, hρ₀_one⟩ :=
    exists_smooth_cutoff_on_compact_subset_open (hSK_comp.image continuous_subtypeVal)
      hRim_open hSK_sub_im
  let W₁ : Set V.carrier := Subtype.val ⁻¹' W₁_amb
  have hW₁_open : IsOpen W₁ := hW₁_amb_open.preimage continuous_subtypeVal
  have hSK_W₁' : SK ⊆ W₁ := fun x hx => hSK_W₁ ⟨x, hx, rfl⟩
  have hclW₁_sub_amb : closure W₁_amb ⊆ tsupport ρ₀ := by
    refine closure_minimal (fun p hp => subset_tsupport ρ₀ ?_) isClosed_closure
    rw [Function.mem_support, hρ₀_one p hp]; exact one_ne_zero
  have hclW₁_comp : IsCompact (closure W₁_amb) :=
    hρ₀_comp.of_isClosed_subset isClosed_closure hclW₁_sub_amb
  have hclW₁_im : closure W₁_amb ⊆ (Subtype.val '' R : Set (ℝ × ℝ)) := hclW₁_sub_amb.trans hρ₀_ts
  let Cplus : Set V.carrier := (J_K ∩ Vplus) \ W₁
  let Cminus : Set V.carrier := (J_K ∩ Vminus) \ W₁
  have hCp_cl : IsClosed Cplus := (hJK_closed.inter hVplus_closed).sdiff hW₁_open
  have hCm_cl : IsClosed Cminus := (hJK_closed.inter hVminus_closed).sdiff hW₁_open
  have hC_disj : Disjoint Cplus Cminus := by
    rw [Set.disjoint_left]
    rintro x ⟨⟨hxJ, hxp⟩, hxnot⟩ ⟨⟨-, hxm⟩, -⟩
    exact hxnot (hSK_W₁' ⟨hxJ, hV_inter ▸ ⟨hxp, hxm⟩⟩)
  obtain ⟨Gp, Gm, hGp_open, hGm_open, hCp_Gp, hCm_Gm, hG_disj⟩ :=
    normal_separation hCp_cl hCm_cl hC_disj
  obtain ⟨U₁, H₁, hU₁_open, hH₁_open, hCp_U₁, hGpc_H₁, hU₁H₁_disj⟩ :=
    normal_separation hCp_cl hGp_open.isClosed_compl
      (Set.disjoint_compl_right_iff_subset.2 hCp_Gp)
  obtain ⟨U₀, H₀, hU₀_open, hH₀_open, hCm_U₀, hGmc_H₀, hU₀H₀_disj⟩ :=
    normal_separation hCm_cl hGm_open.isClosed_compl
      (Set.disjoint_compl_right_iff_subset.2 hCm_Gm)
  have hclU₁_Gp : closure U₁ ⊆ Gp :=
    (closure_minimal (show U₁ ⊆ H₁ᶜ from Set.disjoint_left.1 hU₁H₁_disj)
      hH₁_open.isClosed_compl).trans fun _ hx => by by_contra hnot; exact hx (hGpc_H₁ hnot)
  have hclU₀_Gm : closure U₀ ⊆ Gm :=
    (closure_minimal (show U₀ ⊆ H₀ᶜ from Set.disjoint_left.1 hU₀H₀_disj)
      hH₀_open.isClosed_compl).trans fun _ hx => by by_contra hnot; exact hx (hGmc_H₀ hnot)
  let O₁ : Set (ℝ × ℝ) := Subtype.val '' (closure U₀)ᶜ
  let O₀ : Set (ℝ × ℝ) := Subtype.val '' (closure U₁)ᶜ
  have hO₁_open : IsOpen O₁ := V.isOpen.isOpenMap_subtypeVal _ isClosed_closure.isOpen_compl
  have hO₀_open : IsOpen O₀ := V.isOpen.isOpenMap_subtypeVal _ isClosed_closure.isOpen_compl
  obtain ⟨h₁, hh₁_supp, hh₁_sm, hh₁_ran⟩ := hO₁_open.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  obtain ⟨h₀, hh₀_supp, hh₀_sm, hh₀_ran⟩ := hO₀_open.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  have hsum_pos : ∀ x : V.carrier, 0 < h₁ x.val + h₀ x.val := by
    intro x
    have h1nn : 0 ≤ h₁ x.val := (hh₁_ran ⟨x.val, rfl⟩).1
    have h0nn : 0 ≤ h₀ x.val := (hh₀_ran ⟨x.val, rfl⟩).1
    by_cases hx : x ∈ closure U₀
    · have hxNot : x ∉ closure U₁ := fun h1 =>
        Set.disjoint_left.1 hG_disj (hclU₁_Gp h1) (hclU₀_Gm hx)
      have h0ne : h₀ x.val ≠ 0 := by rw [← Function.mem_support, hh₀_supp]; exact ⟨x, hxNot, rfl⟩
      linarith [lt_of_le_of_ne h0nn h0ne.symm]
    · have h1ne : h₁ x.val ≠ 0 := by rw [← Function.mem_support, hh₁_supp]; exact ⟨x, hx, rfl⟩
      linarith [lt_of_le_of_ne h1nn h1ne.symm]
  let χfn : V.carrier → ℝ := fun x => h₁ x.val / (h₁ x.val + h₀ x.val)
  let oneMinusχfn : V.carrier → ℝ := fun x => h₀ x.val / (h₁ x.val + h₀ x.val)
  obtain ⟨χ, hχ⟩ : ∃ u : GV.SmoothFn, GV.eval u = χfn :=
    hall χfn (((hh₁_sm.contDiffOn).div (hh₁_sm.contDiffOn.add hh₀_sm.contDiffOn)
      fun p hp => (hsum_pos ⟨p, hp⟩).ne').congr fun p hp => extendZero_val V χfn ⟨p, hp⟩)
  obtain ⟨oneMinusχ, hoχ⟩ : ∃ u : GV.SmoothFn, GV.eval u = oneMinusχfn :=
    hall oneMinusχfn (((hh₀_sm.contDiffOn).div (hh₁_sm.contDiffOn.add hh₀_sm.contDiffOn)
      fun p hp => (hsum_pos ⟨p, hp⟩).ne').congr fun p hp => extendZero_val V oneMinusχfn ⟨p, hp⟩)
  have hsum1 : ∀ x : V.carrier, GV.eval χ x + GV.eval oneMinusχ x = 1 := fun x => by
    rw [hχ, hoχ]
    change h₁ x.val / (h₁ x.val + h₀ x.val) + h₀ x.val / (h₁ x.val + h₀ x.val) = 1
    rw [← add_div, div_self (hsum_pos x).ne']
  have hχ₁ : ∀ x ∈ U₁, GV.eval χ x = 1 := fun x hx => by
    rw [hχ]
    change h₁ x.val / (h₁ x.val + h₀ x.val) = 1
    have h0 : h₀ x.val = 0 := by
      by_contra hne
      obtain ⟨y, hy, hyx⟩ : x.val ∈ O₀ := hh₀_supp ▸ hne
      exact hy ((Subtype.ext hyx : y = x) ▸ subset_closure hx)
    have h1pos : 0 < h₁ x.val := by linarith [hsum_pos x]
    rw [h0, add_zero, div_self h1pos.ne']
  have hχ₀ : ∀ x ∈ U₀, GV.eval χ x = 0 := fun x hx => by
    rw [hχ]
    change h₁ x.val / (h₁ x.val + h₀ x.val) = 0
    have h1 : h₁ x.val = 0 := by
      by_contra hne
      obtain ⟨y, hy, hyx⟩ : x.val ∈ O₁ := hh₁_supp ▸ hne
      exact hy ((Subtype.ext hyx : y = x) ▸ subset_closure hx)
    rw [h1, zero_div]
  have hW₁_cl_sub : IsCompact (Subtype.val ⁻¹' closure W₁_amb : Set V.carrier) := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    have him : Subtype.val '' (Subtype.val ⁻¹' closure W₁_amb : Set V.carrier) =
        closure W₁_amb := by
      ext p
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hp
        obtain ⟨u, -, rfl⟩ := hclW₁_im hp
        exact ⟨u, hp, rfl⟩
    rw [him]
    exact hclW₁_comp
  have hcomp_φ : HasCompactSupport (GV.eval
      (GV.mulSmooth χ (GV.E_adv f) +
        GV.mulSmooth oneMinusχ (GV.E_ret f))) := by
    let BigK : Set V.carrier :=
      (causalPast V.toGlobHypSpacetime K ∩ Vplus) ∪
      (causalFuture V.toGlobHypSpacetime K ∩ Vminus) ∪
      (Subtype.val ⁻¹' closure W₁_amb)
    have hBigK : IsCompact BigK := (hK_past_plus.union hK_fut_minus).union hW₁_cl_sub
    refine hBigK.of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx => ?_) hBigK.isClosed)
    rw [Function.mem_support, map_add, Pi.add_apply, GV.eval_mulSmooth,
      GV.eval_mulSmooth] at hx
    by_cases h1 : GV.eval χ x * GV.eval (GV.E_adv f) x ≠ 0
    · have hxP : x ∈ causalPast V.toGlobHypSpacetime K :=
        GV.tsupport_E_adv f (subset_tsupport _ (right_ne_zero_of_mul h1))
      rcases (hV_union ▸ mem_univ x : x ∈ Vplus ∪ Vminus) with hxp | hxm
      · exact Or.inl (Or.inl ⟨hxP, hxp⟩)
      · by_cases hxW₁ : x ∈ W₁
        · exact Or.inr (subset_closure hxW₁)
        · exact (left_ne_zero_of_mul h1 (hχ₀ x (hCm_U₀ ⟨⟨Or.inr hxP, hxm⟩, hxW₁⟩))).elim
    · push Not at h1
      have h2 : GV.eval oneMinusχ x * GV.eval (GV.E_ret f) x ≠ 0 :=
        fun h => hx (by rw [h1, h, add_zero])
      have hxF : x ∈ causalFuture V.toGlobHypSpacetime K :=
        GV.tsupport_E_ret f (subset_tsupport _ (right_ne_zero_of_mul h2))
      rcases (hV_union ▸ mem_univ x : x ∈ Vplus ∪ Vminus) with hxp | hxm
      · by_cases hxW₁ : x ∈ W₁
        · exact Or.inr (subset_closure hxW₁)
        · exact (left_ne_zero_of_mul h2 (by
            linarith [hsum1 x, hχ₁ x (hCp_U₁ ⟨⟨Or.inl hxF, hxp⟩, hxW₁⟩)])).elim
      · exact Or.inl (Or.inr ⟨hxF, hxm⟩)
  refine GreenHyperbolicMorphism.TemporalCutoffWitness.ofSmoothCutoff ψ f
    χ oneMinusχ hsum1 hcomp_φ U₁ U₀ hU₁_open hU₀_open hχ₁ hχ₀ fun h hzero => ?_
  have hclR : (Subtype.val ⁻¹' closure W₁_amb : Set V.carrier) ⊆ R := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hclW₁_im hx
    exact (Subtype.ext hyx : y = x) ▸ hy
  refine exists_pushTest_eq_of_tsupport_subset_range ψ h (Subset.trans ?_ hclR)
  refine closure_minimal (fun x hp => ?_)
    (isClosed_closure.preimage continuous_subtypeVal)
  have hxnot1 : x ∉ U₁ := fun hx1 => hp (hzero x (Or.inl hx1))
  have hxnot0 : x ∉ U₀ := fun hx0 => hp (hzero x (Or.inr (Or.inl hx0)))
  have hxJ : x ∈ J_K := by by_contra hnotJ; exact hp (hzero x (Or.inr (Or.inr hnotJ)))
  rcases (hV_union ▸ mem_univ x : x ∈ Vplus ∪ Vminus) with hxp | hxm
  · refine subset_closure ?_
    by_contra hnot
    exact hxnot1 (hCp_U₁ ⟨⟨hxJ, hxp⟩, hnot⟩)
  · refine subset_closure ?_
    by_contra hnot
    exact hxnot0 (hCm_U₀ ⟨⟨hxJ, hxm⟩, hnot⟩)

theorem regionSystem_timeSlice {M : GlobHypSpacetime.{0}} {V : Minkowski2Region}
    {GM : GreenHyperbolicSystem M} {GV : GreenHyperbolicSystem V.toGlobHypSpacetime}
    (hall : HasAllSmooth GV) (ψ : GreenHyperbolicMorphism GM GV)
    (hCauchy : IsCauchyMorphism M V.toGlobHypSpacetime ψ.loc) :
    Function.Surjective ψ.pushWeylCStar :=
  ψ.timeSlice_of_cutoffs (regionSystem_exists_cutoffWitness hall ψ hCauchy)

def regionSystemTimeSliceEquiv {M : GlobHypSpacetime.{0}} {V : Minkowski2Region}
    {GM : GreenHyperbolicSystem M} {GV : GreenHyperbolicSystem V.toGlobHypSpacetime}
    (hall : HasAllSmooth GV) (ψ : GreenHyperbolicMorphism GM GV)
    (hCauchy : IsCauchyMorphism M V.toGlobHypSpacetime ψ.loc) :
    GM.weylCStar ≃⋆ₐ[ℂ] GV.weylCStar :=
  StarAlgEquiv.ofBijective ψ.pushWeylCStar
    ⟨ψ.pushWeylCStar_injective, regionSystem_timeSlice hall ψ hCauchy⟩

theorem masslessFlat_timeSlice_of_regionSystem {U V : Minkowski2Region}
    (ψ : Minkowski2IsoMorphism U V)
    (hCauchy : IsCauchyMorphism U.toGlobHypSpacetime V.toGlobHypSpacetime ψ.toLocMorphism) :
    Function.Surjective ψ.toGreenMorphism.pushWeylCStar :=
  regionSystem_timeSlice (regionGreenSystem_hasAllSmooth V) ψ.toGreenMorphism hCauchy

end PhysProof.LCQFT.FreeScalar.Minkowski2

assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.regionSystem_timeSlice
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.regionSystem_timeSlice
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.regionSystemTimeSliceEquiv
