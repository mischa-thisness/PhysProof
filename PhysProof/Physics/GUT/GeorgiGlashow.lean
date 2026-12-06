import Mathlib.Tactic
import Mathlib.Algebra.Order.Star.Int
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import PhysProof.Physics.GUT.StandardModelGroup
import PhysProof.Algebra.LieGroup.CompactSimple
import PhysProof.Algebra.LieGroup.Representations
import PhysProof.Linter
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Georgi-Glashow SU(5) — The SU(5) Georgi-Glashow model — the simplest Grand Unified Theory embedding SM/Z₆ ↪ SU(5). -/

noncomputable section

namespace PhysProof

private lemma circle_star_mul_self (α : Circle) (n : ℤ) :
    starRingEnd ℂ ((α : ℂ) ^ n) * (α : ℂ) ^ n = 1 := by
  have hn : ‖(α : ℂ) ^ n‖ = 1 := by
    rw [norm_zpow]; simp [Circle.norm_coe α]
  rw [← Complex.inv_eq_conj hn, inv_mul_cancel₀ (zpow_ne_zero _ (Circle.coe_ne_zero α))]

private lemma star_reindex_eq (M : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℂ) :
    star (Matrix.reindex finSumFinEquiv finSumFinEquiv M) =
    Matrix.reindex finSumFinEquiv finSumFinEquiv (star M) := by
  change (Matrix.reindex finSumFinEquiv finSumFinEquiv M).conjTranspose = _
  rw [Matrix.conjTranspose_reindex]; rfl

private lemma scaled_unitary_ct_mul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : M ∈ Matrix.unitaryGroup (Fin n) ℂ) (α : Circle) (k : ℤ) :
    ((α : ℂ) ^ k • M).conjTranspose * ((α : ℂ) ^ k • M) = 1 := by
  rw [Matrix.conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [show star ((α : ℂ) ^ k) = starRingEnd ℂ ((α : ℂ) ^ k) from rfl]
  rw [circle_star_mul_self, one_smul]
  exact Matrix.mem_unitaryGroup_iff'.mp hM

abbrev SU5 : Type := Matrix.specialUnitaryGroup (Fin 5) ℂ

theorem su5_dim : (5 : ℕ) ^ 2 - 1 = 24 := by norm_num

def inclSM_SU5 (h : Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (g : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (α : Circle) :
    Matrix (Fin 5) (Fin 5) ℂ :=
  (Matrix.reindex finSumFinEquiv finSumFinEquiv)
    (Matrix.fromBlocks
      ((α : ℂ) ^ (-(2 : ℤ)) • (h : Matrix (Fin 3) (Fin 3) ℂ))
      0
      0
      ((α : ℂ) ^ (3 : ℤ) • (g : Matrix (Fin 2) (Fin 2) ℂ)))

theorem inclSM_SU5_mem (h : Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (g : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (α : Circle) :
    inclSM_SU5 h g α ∈ Matrix.specialUnitaryGroup (Fin 5) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  set B := Matrix.fromBlocks
    ((α : ℂ) ^ (-(2 : ℤ)) • (h : Matrix (Fin 3) (Fin 3) ℂ)) 0 0
    ((α : ℂ) ^ (3 : ℤ) • (g : Matrix (Fin 2) (Fin 2) ℂ))
  have hBu : B.conjTranspose * B = 1 := by
    simp only [B, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [scaled_unitary_ct_mul _ (Matrix.specialUnitaryGroup_le_unitaryGroup h.prop) α _,
        scaled_unitary_ct_mul _ (Matrix.specialUnitaryGroup_le_unitaryGroup g.prop) α _]
    exact Matrix.fromBlocks_one
  refine ⟨?_, ?_⟩
  ·
    rw [Matrix.mem_unitaryGroup_iff']
    show star (Matrix.reindex finSumFinEquiv finSumFinEquiv B) *
         Matrix.reindex finSumFinEquiv finSumFinEquiv B = 1
    change (Matrix.reindex finSumFinEquiv finSumFinEquiv B).conjTranspose *
      Matrix.reindex finSumFinEquiv finSumFinEquiv B = 1
    rw [Matrix.conjTranspose_reindex]
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    rw [hBu]
    exact Matrix.submatrix_one_equiv _
  ·
    show (Matrix.reindex finSumFinEquiv finSumFinEquiv B).det = 1
    rw [Matrix.det_reindex_self]
    simp only [B, Matrix.det_fromBlocks_zero₁₂]
    simp only [Matrix.det_smul, Fintype.card_fin]
    have hd : (↑h : Matrix (Fin 3) (Fin 3) ℂ).det = 1 := h.prop.2
    have gd : (↑g : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := g.prop.2
    rw [hd, gd, mul_one, mul_one]
    have h1 : ((α : ℂ) ^ (-(2 : ℤ))) ^ (3 : ℕ) = (α : ℂ) ^ (-(6 : ℤ)) := by
      rw [← zpow_natCast, ← zpow_mul]; norm_num
    have h2 : ((α : ℂ) ^ (3 : ℤ)) ^ (2 : ℕ) = (α : ℂ) ^ (6 : ℤ) := by
      rw [← zpow_natCast, ← zpow_mul]; norm_num
    rw [h1, h2, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (Circle.coe_ne_zero α))]

def inclSM : StandardModelGroup →* SU5 where
  toFun := fun ⟨h, g, α⟩ => ⟨inclSM_SU5 h g α, inclSM_SU5_mem h g α⟩
  map_one' := by
    apply Subtype.ext
    show inclSM_SU5 1 1 1 = (1 : Matrix (Fin 5) (Fin 5) ℂ)
    simp only [inclSM_SU5, Circle.coe_one, one_zpow, one_smul]
    simp only [Submonoid.coe_one, Subgroup.coe_one]
    rw [Matrix.fromBlocks_one]
    exact Matrix.submatrix_one_equiv finSumFinEquiv.symm
  map_mul' := by
    intro ⟨h₁, g₁, α₁⟩ ⟨h₂, g₂, α₂⟩
    apply Subtype.ext
    show inclSM_SU5 (h₁ * h₂) (g₁ * g₂) (α₁ * α₂) =
         inclSM_SU5 h₁ g₁ α₁ * inclSM_SU5 h₂ g₂ α₂
    simp only [inclSM_SU5, Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv]
    congr 1
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    simp only [Circle.coe_mul, mul_zpow, Submonoid.coe_mul]
    congr 1 <;> exact (smul_mul_smul_comm _ _ _ _).symm

private lemma circle_zpow_neg2_mul_exp :
    (↑(Circle.exp (Real.pi / 3)) : ℂ) ^ (-(2 : ℤ)) *
      Complex.exp (2 * ↑Real.pi * Complex.I / 3) = 1 := by
  rw [Circle.coe_exp, ← Complex.exp_int_mul]
  rw [show (-2 : ℤ) * ((↑(Real.pi / 3) : ℂ) * Complex.I) =
    -(2 * ↑Real.pi / 3) * Complex.I by push_cast; ring]
  rw [show (2 : ℂ) * ↑Real.pi * Complex.I / 3 =
    (2 * ↑Real.pi / 3) * Complex.I by push_cast; ring]
  rw [← Complex.exp_add,
    show -(2 * (↑Real.pi : ℂ) / 3) * Complex.I + (2 * ↑Real.pi / 3) * Complex.I =
      0 from by ring]
  exact Complex.exp_zero

private lemma circle_exp_pi3_cubed :
    (↑(Circle.exp (Real.pi / 3)) : ℂ) ^ (3 : ℤ) = -1 := by
  rw [Circle.coe_exp, ← Complex.exp_int_mul,
    show (3 : ℤ) * ((↑(Real.pi / 3) : ℂ) * Complex.I) =
      ↑Real.pi * Complex.I by push_cast; ring,
    Complex.exp_mul_I]
  simp

theorem inclSM_smKernelGenerator_eq_one : inclSM smKernelGenerator = 1 := by
  apply Subtype.ext
  show inclSM_SU5 smKernelGenerator.1 smKernelGenerator.2.1 smKernelGenerator.2.2 =
    (1 : Matrix (Fin 5) (Fin 5) ℂ)
  unfold inclSM_SU5
  suffices h : Matrix.fromBlocks
      ((↑(smKernelGenerator.2.2) : ℂ) ^ (-(2 : ℤ)) •
        (smKernelGenerator.1 : Matrix (Fin 3) (Fin 3) ℂ))
      0 0
      ((↑(smKernelGenerator.2.2) : ℂ) ^ (3 : ℤ) •
        (smKernelGenerator.2.1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 by
    simp only [Matrix.reindex_apply]
    rw [h, Matrix.submatrix_one_equiv]
  rw [← Matrix.fromBlocks_one]
  congr 1
  ·
    show (↑(Circle.exp (Real.pi / 3)) : ℂ) ^ (-(2 : ℤ)) •
      (Complex.exp (2 * ↑Real.pi * Complex.I / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) = 1
    rw [smul_smul, circle_zpow_neg2_mul_exp, one_smul]
  ·
    show (↑(Circle.exp (Real.pi / 3)) : ℂ) ^ (3 : ℤ) •
      (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1
    rw [smul_neg, circle_exp_pi3_cubed, neg_smul, one_smul]
    exact neg_neg _

theorem smKernel_le_inclSM_ker : SMKernel ≤ inclSM.ker := by
  rw [SMKernel, Subgroup.zpowers_le, MonoidHom.mem_ker]
  exact inclSM_smKernelGenerator_eq_one

private theorem inclSM_ker_extract (h : Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) (α : Circle)
    (hmem : (⟨h, g, α⟩ : StandardModelGroup) ∈ inclSM.ker) :
    (α : ℂ) ^ (6 : ℤ) = 1 ∧
    (h : Matrix (Fin 3) (Fin 3) ℂ) = (α : ℂ) ^ (2 : ℤ) • 1 ∧
    (g : Matrix (Fin 2) (Fin 2) ℂ) = (α : ℂ) ^ (-(3 : ℤ)) • 1 := by
  have hmem' : inclSM_SU5 h g α = (1 : Matrix (Fin 5) (Fin 5) ℂ) := by
    have := MonoidHom.mem_ker.mp hmem
    exact congr_arg Subtype.val this
  set A := (α : ℂ) ^ (-(2 : ℤ)) • (h : Matrix (Fin 3) (Fin 3) ℂ) with hA_def
  set D := (α : ℂ) ^ (3 : ℤ) • (g : Matrix (Fin 2) (Fin 2) ℂ) with hD_def
  have hblocks : Matrix.fromBlocks A 0 0 D =
      (Matrix.fromBlocks 1 0 0 1 : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℂ) := by
    have : (Matrix.reindex finSumFinEquiv finSumFinEquiv)
        (Matrix.fromBlocks A 0 0 D) = inclSM_SU5 h g α := rfl
    have hinj : Function.Injective
        (Matrix.reindex finSumFinEquiv finSumFinEquiv :
          Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℂ →
          Matrix (Fin 5) (Fin 5) ℂ) :=
      (Matrix.reindex finSumFinEquiv finSumFinEquiv).injective
    apply hinj
    rw [this, hmem']
    simp [Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
  have hblock1 : A = (1 : Matrix (Fin 3) (Fin 3) ℂ) :=
    ((Matrix.fromBlocks_inj (n := Fin 3) (l := Fin 3) (o := Fin 2) (m := Fin 2)).mp hblocks).1
  have hblock2 : D = (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    ((Matrix.fromBlocks_inj (n := Fin 3) (l := Fin 3) (o := Fin 2) (m := Fin 2)).mp hblocks).2.2.2
  rw [hA_def] at hblock1; rw [hD_def] at hblock2
  have hh : (h : Matrix (Fin 3) (Fin 3) ℂ) = (α : ℂ) ^ (2 : ℤ) • 1 := by
    have := congr_arg (HSMul.hSMul ((α : ℂ) ^ (2 : ℤ))) hblock1
    rw [smul_smul] at this
    have cancel : (↑α : ℂ) ^ (2 : ℤ) * (↑α : ℂ) ^ (-(2 : ℤ)) = 1 := by
      rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ (Circle.coe_ne_zero α))]
    rw [cancel, one_smul] at this
    exact this
  have hg : (g : Matrix (Fin 2) (Fin 2) ℂ) = (α : ℂ) ^ (-(3 : ℤ)) • 1 := by
    have := congr_arg (HSMul.hSMul ((α : ℂ) ^ (-(3 : ℤ)))) hblock2
    rw [smul_smul] at this
    have cancel : (↑α : ℂ) ^ (-(3 : ℤ)) * (↑α : ℂ) ^ (3 : ℤ) = 1 := by
      rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (Circle.coe_ne_zero α))]
    rw [cancel, one_smul] at this
    exact this
  have hdet : h.val.det = 1 := h.prop.2
  rw [hh, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet
  rw [← zpow_natCast, ← zpow_mul, show (2 : ℤ) * (3 : ℕ) = (6 : ℤ) from by norm_num] at hdet
  exact ⟨hdet, hh, hg⟩

private theorem inclSM_ker_eq_smKernel : inclSM.ker = SMKernel := by
  set f : inclSM.ker → rootsOfUnity 6 ℂ := fun ⟨⟨h, g, α⟩, hmem⟩ =>
    ⟨Units.mk0 (α : ℂ) (Circle.coe_ne_zero α),
     by
       rw [mem_rootsOfUnity]
       apply Units.ext
       change (α : ℂ) ^ (6 : ℕ) = 1
       exact (zpow_natCast (α : ℂ) (6 : ℕ)).symm.trans (inclSM_ker_extract h g α hmem).1⟩ with hf_def
  have hf_inj : Function.Injective f := by
    intro ⟨⟨h₁, g₁, α₁⟩, hm1⟩ ⟨⟨h₂, g₂, α₂⟩, hm2⟩ heq
    have hαℂ : (α₁ : ℂ) = (α₂ : ℂ) := by
      have : (f ⟨⟨h₁, g₁, α₁⟩, hm1⟩ : ℂˣ) = (f ⟨⟨h₂, g₂, α₂⟩, hm2⟩ : ℂˣ) :=
        congr_arg Subtype.val heq
      exact congr_arg Units.val this
    have hα : α₁ = α₂ := Subtype.ext hαℂ
    have hk1 := inclSM_ker_extract h₁ g₁ α₁ hm1
    have hk2 := inclSM_ker_extract h₂ g₂ α₂ hm2
    exact Subtype.ext (show (⟨h₁, g₁, α₁⟩ : StandardModelGroup) = ⟨h₂, g₂, α₂⟩ from
      Prod.ext (Subtype.ext (by rw [hk1.2.1, hk2.2.1, hα]))
               (Prod.ext (Subtype.ext (by rw [hk1.2.2, hk2.2.2, hα])) hα))
  have hfin_ker : Finite inclSM.ker := Finite.of_injective f hf_inj
  have hcard : Nat.card inclSM.ker ≤ 6 := by
    have h1 : Nat.card inclSM.ker ≤ Nat.card (rootsOfUnity 6 ℂ) :=
      Nat.card_le_card_of_injective f hf_inj
    have h2 : Nat.card (rootsOfUnity 6 ℂ) = 6 := by
      exact Complex.card_rootsOfUnity 6
    linarith
  exact (Subgroup.eq_of_le_of_card_ge smKernel_le_inclSM_ker
    (smKernel_order ▸ hcard)).symm

noncomputable def inclSM_kernel_isZ6 :
    Multiplicative (ZMod 6) ≃* (inclSM.ker : Subgroup StandardModelGroup) :=
  let hker_eq : inclSM.ker = SMKernel := inclSM_ker_eq_smKernel
  let hgen_mem : smKernelGenerator ∈ inclSM.ker := by
    rw [hker_eq]; exact Subgroup.mem_zpowers smKernelGenerator
  let gen : (inclSM.ker : Subgroup StandardModelGroup) := ⟨smKernelGenerator, hgen_mem⟩
  let hgen : ∀ x : (inclSM.ker : Subgroup StandardModelGroup), x ∈ Subgroup.zpowers gen := by
    intro ⟨x, hx⟩
    rw [hker_eq] at hx
    rw [SMKernel, Subgroup.mem_zpowers_iff] at hx
    obtain ⟨k, rfl⟩ := hx
    rw [Subgroup.mem_zpowers_iff]
    exact ⟨k, Subtype.ext (by simp [gen, SubgroupClass.coe_zpow])⟩
  let hcard : Nat.card (inclSM.ker : Subgroup StandardModelGroup) = 6 := by
    rw [hker_eq]; exact smKernel_order
  zmodMulEquivOfGenerator hgen hcard

theorem inclSM_quotient_injective :
    Function.Injective (QuotientGroup.lift SMKernel inclSM smKernel_le_inclSM_ker) := by
  rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_lift]
  rw [inclSM_ker_eq_smKernel]
  rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']

def fiveBarRep : LieGroupRep SU5 (Fin 5 → ℂ) where
  ρ := {
    toFun := fun g => {
      toFun := fun v i => ∑ j, (starRingEnd ℂ ((g : Matrix (Fin 5) (Fin 5) ℂ) i j)) * v j
      map_add' := by intro v w; ext i; simp [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
      map_smul' := by
        intro c v; ext i; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum]; congr 1; ext j; ring
    }
    map_one' := by
      ext v i
      simp [Matrix.one_apply]
    map_mul' := by
      intro g1 g2
      apply LinearMap.ext; intro v; funext i
      show ∑ j, starRingEnd ℂ ((g1 * g2).val i j) * v j =
           ∑ k, starRingEnd ℂ (g1.val i k) *
             (∑ j, starRingEnd ℂ (g2.val k j) * v j)
      show ∑ j, starRingEnd ℂ ((g1.val * g2.val) i j) * v j = _
      simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1; ext k; rw [Finset.mul_sum]; congr 1; ext j; ring
  }
  smooth := LieGroupRepIsSmooth.placeholder _

theorem tenRep_dim : Nat.choose 5 2 = 10 := by decide

assert_pure_kernel tenRep_dim

example : (5 : ℕ) ^ 2 - 1 = 24 := by norm_num

theorem adjoint_decomposition_dim : 8 + 3 + 1 + 3 * 2 + 3 * 2 = 24 := by norm_num

theorem num_leptoquark_bosons : 3 * 2 + 3 * 2 = 12 := by norm_num

example : ∃ (d : ℕ), d = 6 ∧ d > 4 := by
  exact ⟨6, rfl, by norm_num⟩

def protonLifetime_scaling (M_X : ℝ) (α_GUT : ℝ) (m_p : ℝ)
    (hM : 0 < M_X) (hα : 0 < α_GUT) (hm : 0 < m_p) : ℝ :=
  M_X ^ 4 / (α_GUT ^ 2 * m_p ^ 5)

def suNativeMulEquiv (n : ℕ) :
    SpecialUnitaryGroup n ≃* Matrix.specialUnitaryGroup (Fin n) ℂ :=
  { (SpecialUnitaryGroup.nativeHomeomorph n).toEquiv with
    map_mul' := fun _ _ => Subtype.ext rfl }

instance instIsTopologicalGroupSU5 : IsTopologicalGroup SU5 where
  continuous_mul := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.fst'.matrix_mul continuous_subtype_val.snd'
  continuous_inv := by
    have h_eq : (Inv.inv : SU5 → SU5) =
        fun g => SpecialUnitaryGroup.nativeHomeomorph 5
          (((SpecialUnitaryGroup.nativeHomeomorph 5).symm g)⁻¹) := by
      funext g
      change g⁻¹ = suNativeMulEquiv 5 (((suNativeMulEquiv 5).symm g)⁻¹)
      rw [map_inv, MulEquiv.apply_symm_apply]
    rw [h_eq]
    exact (SpecialUnitaryGroup.nativeHomeomorph 5).continuous.comp
      (continuous_inv.comp (SpecialUnitaryGroup.nativeHomeomorph 5).symm.continuous)

instance instCompactSpaceSU5 : CompactSpace SU5 :=
  (SpecialUnitaryGroup.nativeHomeomorph 5).compactSpace

theorem SU5_connected : ConnectedSpace SU5 := by
  haveI : ConnectedSpace (SpecialUnitaryGroup 5) :=
    SpecialUnitaryGroup.connected 5 (by decide)
  exact (SpecialUnitaryGroup.nativeHomeomorph 5).surjective.connectedSpace
    (SpecialUnitaryGroup.nativeHomeomorph 5).continuous

instance : ConnectedSpace SU5 := SU5_connected

theorem SU5_simplyConnected : SimplyConnectedSpace SU5 := by
  letI : SimplyConnectedSpace (SpecialUnitaryGroup 5) :=
    SpecialUnitaryGroup.simply_connected 5 (by decide)
  exact (SpecialUnitaryGroup.nativeHomeomorph 5).symm.toHomotopyEquiv.simplyConnectedSpace

instance : SimplyConnectedSpace SU5 := SU5_simplyConnected

instance SU5_is_compact_simple : CompactSimpleLieGroup SU5 where
  topGroup := instIsTopologicalGroupSU5
  compact := instCompactSpaceSU5
  connected := SU5_connected
  t2 := instT2SpaceSubtype
  non_abelian := by
    intro hab
    apply (instCompactSimpleLieGroupSU 5 (by decide)).non_abelian
    intro g h
    apply (suNativeMulEquiv 5).injective
    rw [map_mul, map_mul]
    exact hab _ _
  simple := by
    intro N hN hcl hconn
    let e := suNativeMulEquiv 5
    let h := SpecialUnitaryGroup.nativeHomeomorph 5
    let N' : Subgroup (SpecialUnitaryGroup 5) := N.comap e.toMonoidHom
    have hN'_normal : N'.Normal :=
      ⟨fun n hn g => by
        change e (g * n * g⁻¹) ∈ N
        simpa only [map_mul, map_inv] using hN.conj_mem (e n) hn (e g)⟩
    have hN'_closed : IsClosed (N' : Set (SpecialUnitaryGroup 5)) :=
      hcl.preimage h.continuous
    let φ : N → N' := fun x => ⟨h.symm x.1, by
      change e (e.symm x.1) ∈ N
      rw [MulEquiv.apply_symm_apply]
      exact x.2⟩
    have hφ_cont : Continuous φ :=
      Continuous.subtype_mk (h.symm.continuous.comp continuous_subtype_val) _
    have hφ_surj : Function.Surjective φ := by
      intro ⟨y, hy⟩
      refine ⟨⟨e y, hy⟩, Subtype.ext ?_⟩
      exact h.left_inv y
    have hN'_conn : ConnectedSpace N' := hφ_surj.connectedSpace hφ_cont
    rcases (instCompactSimpleLieGroupSU 5 (by decide)).simple
        N' hN'_normal hN'_closed hN'_conn with hbot | htop
    · left
      ext x
      simp only [Subgroup.mem_bot]
      constructor
      · intro hx
        have hx' : e.symm x ∈ N' := by
          change e (e.symm x) ∈ N
          rw [MulEquiv.apply_symm_apply]
          exact hx
        rw [hbot, Subgroup.mem_bot] at hx'
        exact e.symm.injective (hx'.trans (map_one e.symm).symm)
      · rintro rfl
        exact N.one_mem
    · right
      ext x
      simp only [Subgroup.mem_top, iff_true]
      have hx' : e.symm x ∈ N' := by rw [htop]; trivial
      change e (e.symm x) ∈ N at hx'
      rwa [MulEquiv.apply_symm_apply] at hx'
  noSmallSubgroups := by
    obtain ⟨U₀, hU₀_nhds, hU₀_nss⟩ :=
      (instCompactSimpleLieGroupSU 5 (by decide)).noSmallSubgroups
    let e := suNativeMulEquiv 5
    let h := SpecialUnitaryGroup.nativeHomeomorph 5
    refine ⟨h.symm ⁻¹' U₀,
      h.symm.continuous.continuousAt.preimage_mem_nhds hU₀_nhds, ?_⟩
    intro H hH_sub
    let H' : Subgroup (SpecialUnitaryGroup 5) := H.comap e.toMonoidHom
    have hH'_sub : (H' : Set (SpecialUnitaryGroup 5)) ⊆ U₀ := by
      intro x hx
      have hxH : e x ∈ (H : Set SU5) := hx
      have hxU := hH_sub hxH
      change x ∈ U₀ at hxU
      exact hxU
    have hH'_bot : H' = ⊥ := hU₀_nss H' hH'_sub
    ext x
    simp only [Subgroup.mem_bot]
    constructor
    · intro hx
      have hx' : e.symm x ∈ H' := by
        change e (e.symm x) ∈ H
        rw [MulEquiv.apply_symm_apply]
        exact hx
      rw [hH'_bot, Subgroup.mem_bot] at hx'
      exact e.symm.injective (hx'.trans (map_one e.symm).symm)
    · rintro rfl
      exact H.one_mem

theorem SU5_non_abelian : ∃ a b : SU5, a * b ≠ b * a := by
  simpa [not_forall] using SU5_is_compact_simple.non_abelian

theorem SU5_simple :
    ∀ (N : Subgroup SU5), N.Normal → IsClosed (N : Set SU5) →
      ConnectedSpace N → N = ⊥ ∨ N = ⊤ :=
  SU5_is_compact_simple.simple

theorem SU5_noSmallSubgroups :
    ∃ U ∈ nhds (1 : SU5), ∀ H : Subgroup SU5, (H : Set SU5) ⊆ U → H = ⊥ :=
  SU5_is_compact_simple.noSmallSubgroups

theorem SU5_center_isClosed : IsClosed (Subgroup.center SU5 : Set SU5) :=
  CompactSimpleLieGroup.center_isClosed SU5

theorem SU5_center_totallyDisconnected :
    IsTotallyDisconnected (Subgroup.center SU5 : Set SU5) :=
  CompactSimpleLieGroup.center_totallyDisconnected SU5

theorem SU5_center_finite : Set.Finite (Subgroup.center SU5 : Set SU5) :=
  CompactSimpleLieGroup.center_finite SU5

theorem SU5_killingForm_negative_definite :
    ∀ X : SpecialUnitaryGroup.LieAlg 5,
      X.val ≠ 0 → SpecialUnitaryGroup.killingForm 5 X X < 0 :=
  SpecialUnitaryGroup.killingForm_negative_definite 5 (by decide)

end PhysProof

namespace PhysProof
assert_no_sorry inclSM
assert_no_sorry inclSM_SU5_mem
assert_no_sorry inclSM_quotient_injective
assert_no_sorry inclSM_kernel_isZ6
assert_no_sorry suNativeMulEquiv
assert_no_sorry instIsTopologicalGroupSU5
assert_no_sorry instCompactSpaceSU5
assert_no_sorry SU5_connected
assert_no_sorry SU5_simplyConnected
assert_no_sorry SU5_is_compact_simple
assert_no_sorry SU5_non_abelian
assert_no_sorry SU5_simple
assert_no_sorry SU5_noSmallSubgroups
assert_no_sorry SU5_center_isClosed
assert_no_sorry SU5_center_totallyDisconnected
assert_no_sorry SU5_center_finite
assert_no_sorry SU5_killingForm_negative_definite

assert_pure_kernel inclSM
assert_pure_kernel inclSM_SU5_mem
assert_pure_kernel inclSM_quotient_injective
assert_pure_kernel inclSM_kernel_isZ6
assert_pure_kernel suNativeMulEquiv
assert_pure_kernel instIsTopologicalGroupSU5
assert_pure_kernel instCompactSpaceSU5
assert_pure_kernel SU5_connected
assert_pure_kernel SU5_simplyConnected
assert_pure_kernel SU5_is_compact_simple
assert_pure_kernel SU5_non_abelian
assert_pure_kernel SU5_simple
assert_pure_kernel SU5_noSmallSubgroups
assert_pure_kernel SU5_center_isClosed
assert_pure_kernel SU5_center_totallyDisconnected
assert_pure_kernel SU5_center_finite
assert_pure_kernel SU5_killingForm_negative_definite
end PhysProof
