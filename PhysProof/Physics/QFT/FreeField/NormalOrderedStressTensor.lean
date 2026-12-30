import PhysProof.Physics.QFT.FreeField.ClassicalWaveModularEnergy
import PhysProof.Physics.Gravity.CoherentEntropyAreaEinsteinEquiv
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.Util.AssertNoSorry

/-! Normal-Ordered Stress Tensor — Sesquilinear :T_ab(x): form on coherent-state span matching Wick-subtracted Segal fields, T(φ_f) on W(f)Ω, and conservation; flat 4D free massive scalar, coherent span only. -/

noncomputable section

open Filter MeasureTheory Matrix Set Topology
open PhysProof.Analysis.ModularTheory.ArakiRelativeEntropy
open PhysProof.Physics.QFT.FreeField.CoherentStatesWeyl
open PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar
open PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
open PhysProof.Physics.QFT.FreeField.ClassicalWaveModularEnergy
open scoped BigOperators ComplexConjugate ContDiff

namespace PhysProof.Physics.QFT.FreeField.NormalOrderedStressTensor

section CoherentSpanAndBasis

private theorem exists_inner_ne_zero_finset {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (P : Finset H) (hP : ∀ u ∈ P, u ≠ 0) :
    ∃ v : H, ∀ u ∈ P, inner ℂ v u ≠ 0 := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert a P ha ih =>
    obtain ⟨v, hv⟩ := ih fun u hu => hP u (Finset.mem_insert_of_mem hu)
    have ha_ne : a ≠ 0 := hP a (Finset.mem_insert_self a P)
    have huniq : ∀ u ∈ insert a P, ∀ k₁ k₂ : ℕ,
        inner ℂ (v + (k₁ : ℂ) • a) u = 0 →
        inner ℂ (v + (k₂ : ℂ) • a) u = 0 → k₁ = k₂ := by
      intro u hu k₁ k₂ h₁ h₂
      rw [inner_add_left, inner_smul_left, map_natCast] at h₁ h₂
      have hsub : (((k₁ : ℂ) - (k₂ : ℂ)) * inner ℂ a u) = 0 := by linear_combination h₁ - h₂
      rcases mul_eq_zero.mp hsub with hdiff | hzero
      · exact Nat.cast_injective (sub_eq_zero.mp hdiff)
      · exfalso
        rw [hzero, mul_zero, add_zero] at h₁
        rcases Finset.mem_insert.mp hu with rfl | huP
        · exact ha_ne ((inner_self_eq_zero (𝕜 := ℂ)).mp hzero)
        · exact hv u huP h₁
    let bad : H → ℕ := fun u =>
      if h : ∃ k : ℕ, inner ℂ (v + (k : ℂ) • a) u = 0 then h.choose else 0
    let K : ℕ := (insert a P).sup bad + 1
    refine ⟨v + (K : ℂ) • a, fun u hu h0 => ?_⟩
    have hex : ∃ k : ℕ, inner ℂ (v + (k : ℂ) • a) u = 0 := ⟨K, h0⟩
    have hbad : inner ℂ (v + (bad u : ℂ) • a) u = 0 := by
      dsimp only [bad]
      simp only [hex, ↓reduceDIte]
      exact hex.choose_spec
    have heq : K = bad u := huniq u hu K (bad u) h0 hbad
    have hle : bad u ≤ (insert a P).sup bad := Finset.le_sup hu
    omega

private theorem exists_separating_vec {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (s : Finset H) :
    ∃ v : H, ∀ w₁ ∈ s, ∀ w₂ ∈ s, w₁ ≠ w₂ → inner ℂ v w₁ ≠ inner ℂ v w₂ := by
  classical
  let P : Finset H := s.offDiag.image fun p => p.fst - p.snd
  have hP : ∀ u ∈ P, u ≠ 0 := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    exact sub_ne_zero.mpr (Finset.mem_offDiag.mp hp).2.2
  obtain ⟨v, hv⟩ := exists_inner_ne_zero_finset P hP
  refine ⟨v, fun w₁ hw₁ w₂ hw₂ hne heq => ?_⟩
  have hmem : w₁ - w₂ ∈ P :=
    Finset.mem_image.mpr ⟨(w₁, w₂), Finset.mem_offDiag.mpr ⟨hw₁, hw₂, hne⟩, rfl⟩
  apply hv (w₁ - w₂) hmem
  rw [inner_sub_right, heq, sub_self]

private theorem inner_lp_single_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (n : ℕ) (x : BosonNParticleSpace H n) (y : BoseFockSpace H) :
    @inner ℂ (BoseFockSpace H) _ (lp.single 2 n x) y = inner ℂ x (y.toFun n) := by
  have hs := lp.hasSum_inner (𝕜 := ℂ) (lp.single 2 n x) y
  have h1 : HasSum (fun k : ℕ => inner ℂ ((lp.single 2 n x).toFun k) (y.toFun k))
      (inner ℂ x (y.toFun n)) := by
    have h2 : HasSum (fun k : ℕ => inner ℂ ((lp.single 2 n x).toFun k) (y.toFun k))
        (inner ℂ ((lp.single 2 n x).toFun n) (y.toFun n)) :=
      hasSum_single n fun k hk => by
        change inner ℂ (lp.single 2 n x k) (y.toFun k) = 0
        rw [lp.single_apply_ne 2 n x hk, inner_zero_left]
    have hn : (lp.single 2 n x).toFun n = x := lp.single_apply_self 2 n x
    rwa [hn] at h2
  exact hs.unique h1

private theorem inner_pureFock_const_expVec {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (n : ℕ) (v w : H) :
    inner ℂ (BoseFockSpace.pureFock H n (fun _ => v)) (expVec w) = (inner ℂ v w) ^ n := by
  change @inner ℂ (BoseFockSpace H) _
    (lp.single 2 n (BoseFockSpace.pureTensor H n (fun _ => v))) (expVec w) = _
  rw [inner_lp_single_left]
  change inner ℂ (BoseFockSpace.pureTensor H n (fun _ => v))
    (((n.factorial : ℂ)⁻¹) • BoseFockSpace.pureTensor H n (fun _ => w)) = _
  rw [inner_smul_right, BoseFockSpace.inner_pureTensor]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_const, Fintype.card_perm, nsmul_eq_mul]
  have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hne]

private theorem sum_mul_pow_prod_eq_zero {ι : Type*} (s t : Finset ι) (c lam : ι → ℂ)
    (hpow : ∀ n : ℕ, ∑ i ∈ s, c i * (lam i) ^ n = 0) :
    ∀ m : ℕ, ∑ i ∈ s, c i * (lam i) ^ m * ∏ j ∈ t, (lam i - lam j) = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro m
    simpa only [Finset.prod_empty, mul_one] using hpow m
  | @insert a t ha ih =>
    intro m
    have hsplit : (∑ i ∈ s, c i * (lam i) ^ m * ∏ j ∈ insert a t, (lam i - lam j)) =
        (∑ i ∈ s, c i * (lam i) ^ (m + 1) * ∏ j ∈ t, (lam i - lam j)) -
        lam a * (∑ i ∈ s, c i * (lam i) ^ m * ∏ j ∈ t, (lam i - lam j)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.prod_insert ha, pow_succ]
      ring
    rw [hsplit, ih (m + 1), ih m, mul_zero, sub_zero]

theorem linearIndependent_expVec {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    LinearIndependent ℂ (expVec (h := H)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum w₀ hw₀
  obtain ⟨v, hv⟩ := exists_separating_vec s
  have hpow (n : ℕ) : ∑ w ∈ s, c w * (inner ℂ v w) ^ n = 0 := by
    have h0 := congrArg (fun Ψ : BoseFockSpace H =>
      inner ℂ (BoseFockSpace.pureFock H n (fun _ => v)) Ψ) hsum
    rw [inner_zero_right, inner_sum] at h0
    refine (Finset.sum_congr rfl fun w _ => ?_).symm.trans h0
    rw [inner_smul_right, inner_pureFock_const_expVec]
  have hlag := sum_mul_pow_prod_eq_zero s (s.erase w₀) c (fun w => inner ℂ v w) hpow 0
  have hsingle : (∑ w ∈ s, c w * (inner ℂ v w) ^ 0 *
      ∏ u ∈ s.erase w₀, (inner ℂ v w - inner ℂ v u)) =
      c w₀ * ∏ u ∈ s.erase w₀, (inner ℂ v w₀ - inner ℂ v u) := by
    rw [Finset.sum_eq_single w₀]
    · simp
    · intro w hw hne
      have hmem : w ∈ s.erase w₀ := Finset.mem_erase.mpr ⟨hne, hw⟩
      have hp0 : (∏ u ∈ s.erase w₀, (inner ℂ v w - inner ℂ v u)) = 0 :=
        Finset.prod_eq_zero hmem (sub_self _)
      rw [hp0, mul_zero]
    · intro hnot
      exact (hnot hw₀).elim
  rw [hsingle] at hlag
  have hprod_ne : (∏ u ∈ s.erase w₀, (inner ℂ v w₀ - inner ℂ v u)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro u hu
    obtain ⟨hne, hus⟩ := Finset.mem_erase.mp hu
    exact sub_ne_zero.mpr (hv w₀ hw₀ u hus hne.symm)
  exact (mul_eq_zero.mp hlag).resolve_right hprod_ne

def oneParticleSchwartzRange (m : ℝ) (hm : 0 < m) : Set (OneParticleSpace m hm) :=
  Set.range (massShellRestriction m hm)

def coherentStateSpan (m : ℝ) (hm : 0 < m) : Submodule ℂ (ScalarFockSpace m hm) :=
  Submodule.span ℂ (Set.range (wedgeWeylState m hm))

def wedgeWeylVec (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) : coherentStateSpan m hm :=
  ⟨wedgeWeylState m hm f, Submodule.subset_span ⟨f, rfl⟩⟩

theorem wedgeWeylState_zero_eq_vacuum (m : ℝ) (hm : 0 < m) :
    wedgeWeylState m hm 0 = BoseFockSpace.vacuum (OneParticleSpace m hm) := by
  rw [wedgeWeylState_eq_expVec, massShellRestriction_zero]
  simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div, neg_zero, Complex.ofReal_zero,
    Complex.exp_zero, one_smul, smul_zero]
  exact expVec_zero

def vacuumVec (m : ℝ) (hm : 0 < m) : coherentStateSpan m hm :=
  ⟨BoseFockSpace.vacuum (OneParticleSpace m hm),
    wedgeWeylState_zero_eq_vacuum m hm ▸ Submodule.subset_span ⟨0, rfl⟩⟩

theorem vacuumVec_eq_wedgeWeylVec_zero (m : ℝ) (hm : 0 < m) :
    vacuumVec m hm = wedgeWeylVec m hm 0 :=
  Subtype.ext (wedgeWeylState_zero_eq_vacuum m hm).symm

private def expVecS (m : ℝ) (hm : 0 < m) (w : OneParticleSpace m hm) : ScalarFockSpace m hm :=
  expVec w

private def toLp1 (m : ℝ) (hm : 0 < m) (w : OneParticleSpace m hm) :
    Lp ℂ 2 (massShellMeasure m hm) :=
  w

theorem coherentStateSpan_eq_expVec_span (m : ℝ) (hm : 0 < m) :
    coherentStateSpan m hm =
      Submodule.span ℂ (Set.range fun u : oneParticleSchwartzRange m hm =>
        expVecS m hm (Complex.I • u.val)) := by
  apply le_antisymm
  · rw [coherentStateSpan, Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    have hw : wedgeWeylState m hm f =
        Complex.exp ((-(‖massShellRestriction m hm f‖ ^ 2 / 2) : ℝ)) •
          expVecS m hm (Complex.I • massShellRestriction m hm f) :=
      wedgeWeylState_eq_expVec m hm f
    rw [hw]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨massShellRestriction m hm f, ⟨f, rfl⟩⟩, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨⟨_, ⟨f, rfl⟩⟩, rfl⟩
    have hw : wedgeWeylState m hm f =
        Complex.exp ((-(‖massShellRestriction m hm f‖ ^ 2 / 2) : ℝ)) •
          expVecS m hm (Complex.I • massShellRestriction m hm f) :=
      wedgeWeylState_eq_expVec m hm f
    have hmul : expVecS m hm (Complex.I • massShellRestriction m hm f) =
        Complex.exp ((‖massShellRestriction m hm f‖ ^ 2 / 2 : ℝ)) • wedgeWeylState m hm f := by
      rw [hw, smul_smul, ← Complex.exp_add]
      have h0 : ((‖massShellRestriction m hm f‖ ^ 2 / 2 : ℝ) : ℂ) +
          ((-(‖massShellRestriction m hm f‖ ^ 2 / 2) : ℝ) : ℂ) = 0 := by
        push_cast; ring
      rw [h0, Complex.exp_zero, one_smul]
    dsimp only
    rw [hmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, rfl⟩)

private theorem linearIndependent_coherentExpVec (m : ℝ) (hm : 0 < m) :
    LinearIndependent ℂ (fun u : oneParticleSchwartzRange m hm =>
      expVecS m hm (Complex.I • u.val)) := by
  have hinj : Function.Injective (fun u : oneParticleSchwartzRange m hm => Complex.I • u.val) := by
    intro u₁ u₂ h
    apply Subtype.ext
    exact smul_right_injective (OneParticleSpace m hm) Complex.I_ne_zero h
  exact (linearIndependent_expVec (H := OneParticleSpace m hm)).comp _ hinj

def coherentBasis (m : ℝ) (hm : 0 < m) :
    Module.Basis (oneParticleSchwartzRange m hm) ℂ (coherentStateSpan m hm) :=
  (Module.Basis.span (linearIndependent_coherentExpVec m hm)).map
    (LinearEquiv.ofEq _ _ (coherentStateSpan_eq_expVec_span m hm).symm)

theorem coherentBasis_apply_val (m : ℝ) (hm : 0 < m) (u : oneParticleSchwartzRange m hm) :
    (coherentBasis m hm u).val = expVec (Complex.I • u.val) := by
  change ((Module.Basis.span (linearIndependent_coherentExpVec m hm)) u).val = _
  rw [Module.Basis.span_apply]
  rfl

theorem wedgeWeylVec_eq_smul_coherentBasis (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    wedgeWeylVec m hm f =
      Complex.exp ((-(‖massShellRestriction m hm f‖ ^ 2 / 2) : ℝ)) •
        coherentBasis m hm ⟨massShellRestriction m hm f, ⟨f, rfl⟩⟩ := by
  apply Subtype.ext
  change wedgeWeylState m hm f =
    Complex.exp ((-(‖massShellRestriction m hm f‖ ^ 2 / 2) : ℝ)) •
      (coherentBasis m hm ⟨massShellRestriction m hm f, ⟨f, rfl⟩⟩).val
  rw [coherentBasis_apply_val, wedgeWeylState_eq_expVec]
  rfl

theorem poincare_wedgeWeylState (m : ℝ) (hm : 0 < m) (g : PoincareCover) (f : SchwartzSpace4) :
    FockAntiunitary.poincare m hm g (wedgeWeylState m hm f) =
      wedgeWeylState m hm (poincareActTestFn g f) := by
  have hw1 : wedgeWeylState m hm f =
      Complex.exp ((-(‖massShellRestriction m hm f‖ ^ 2 / 2) : ℝ)) •
        expVecS m hm (Complex.I • massShellRestriction m hm f) :=
    wedgeWeylState_eq_expVec m hm f
  have hw2 : wedgeWeylState m hm (poincareActTestFn g f) =
      Complex.exp ((-(‖massShellRestriction m hm (poincareActTestFn g f)‖ ^ 2 / 2) : ℝ)) •
        expVecS m hm (Complex.I • massShellRestriction m hm (poincareActTestFn g f)) :=
    wedgeWeylState_eq_expVec m hm (poincareActTestFn g f)
  rw [hw1, hw2, map_smul]
  have h2 : FockAntiunitary.poincare m hm g
      (expVecS m hm (Complex.I • massShellRestriction m hm f)) =
      expVecS m hm (Complex.I • massShellRestriction m hm (poincareActTestFn g f)) := by
    change BoseFockSpace.secondQuantization (OneParticleSpace m hm)
      (FockAntiunitary.poincareOneParticle m hm g)
      (expVec (Complex.I • massShellRestriction m hm f)) = _
    rw [secondQuantization_expVec, map_smul, FockAntiunitary.poincareOneParticle_restriction]
    rfl
  rw [h2]
  have hnorm : ‖massShellRestriction m hm (poincareActTestFn g f)‖ =
      ‖massShellRestriction m hm f‖ := by
    rw [← FockAntiunitary.poincareOneParticle_restriction m hm g f]
    exact (FockAntiunitary.poincareOneParticle m hm g).norm_map _
  rw [hnorm]

theorem poincare_mem_coherentStateSpan (m : ℝ) (hm : 0 < m) (g : PoincareCover)
    {Ψ : ScalarFockSpace m hm} (hΨ : Ψ ∈ coherentStateSpan m hm) :
    FockAntiunitary.poincare m hm g Ψ ∈ coherentStateSpan m hm := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hΨ
  · rintro _ ⟨f, rfl⟩
    rw [poincare_wedgeWeylState]
    exact Submodule.subset_span ⟨poincareActTestFn g f, rfl⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

def poincareCoherentOp (m : ℝ) (hm : 0 < m) (g : PoincareCover) :
    coherentStateSpan m hm →ₗ[ℂ] coherentStateSpan m hm where
  toFun Ψ :=
    ⟨FockAntiunitary.poincare m hm g Ψ.val, poincare_mem_coherentStateSpan m hm g Ψ.property⟩
  map_add' Ψ₁ Ψ₂ := Subtype.ext (map_add _ Ψ₁.val Ψ₂.val)
  map_smul' c Ψ := Subtype.ext (map_smul _ c Ψ.val)

end CoherentSpanAndBasis

section ModeOperatorsAndNormalOrderedForm

def modePlaneWave (m : ℝ) (hm : 0 < m) (x : MinkowskiSpace) (p : PauliJordan.Momentum) : ℂ :=
  Complex.exp ((-(2 * Real.pi *
    inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p)) : ℝ) * Complex.I)

def positiveFreqEval (m : ℝ) (hm : 0 < m) (x : MinkowskiSpace)
    (w : OneParticleSpace m hm) : ℂ :=
  (canonicalWaveScale : ℂ) *
    ∫ p : PauliJordan.Momentum,
      modePlaneWave m hm x p * (toLp1 m hm w) p
      ∂(massShellMeasure m hm)

def positiveFreqDerivEval (m : ℝ) (hm : 0 < m) (a : Fin 4) (x : MinkowskiSpace)
    (w : OneParticleSpace m hm) : ℂ :=
  (canonicalWaveScale : ℂ) *
    ∫ p : PauliJordan.Momentum,
      (-(2 * (Real.pi : ℂ) * Complex.I * (massShellEmbed m hm p a : ℂ))) *
        modePlaneWave m hm x p * (toLp1 m hm w) p
      ∂(massShellMeasure m hm)

def fieldAnnihilateOp (m : ℝ) (hm : 0 < m) (x : MinkowskiSpace) :
    coherentStateSpan m hm →ₗ[ℂ] coherentStateSpan m hm :=
  (coherentBasis m hm).constr ℂ fun u =>
    positiveFreqEval m hm x (Complex.I • u.val) • coherentBasis m hm u

def fieldDerivAnnihilateOp (m : ℝ) (hm : 0 < m) (a : Fin 4) (x : MinkowskiSpace) :
    coherentStateSpan m hm →ₗ[ℂ] coherentStateSpan m hm :=
  (coherentBasis m hm).constr ℂ fun u =>
    positiveFreqDerivEval m hm a x (Complex.I • u.val) • coherentBasis m hm u

def normalOrderedBilinear (m : ℝ) (hm : 0 < m)
    (A B : coherentStateSpan m hm →ₗ[ℂ] coherentStateSpan m hm) :
    coherentStateSpan m hm →ₗ⋆[ℂ] coherentStateSpan m hm →ₗ[ℂ] ℂ where
  toFun Ψ₁ :=
    { toFun := fun Ψ₂ =>
        @inner ℂ (ScalarFockSpace m hm) _ (B (A Ψ₁)).val Ψ₂.val +
          @inner ℂ (ScalarFockSpace m hm) _ (A Ψ₁).val (B Ψ₂).val +
          @inner ℂ (ScalarFockSpace m hm) _ (B Ψ₁).val (A Ψ₂).val +
          @inner ℂ (ScalarFockSpace m hm) _ Ψ₁.val (A (B Ψ₂)).val
      map_add' := fun Ψ₂ Ψ₃ => by
        simp only [Submodule.coe_add, map_add, inner_add_right]
        ring
      map_smul' := fun c Ψ₂ => by
        simp only [SetLike.val_smul, map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul]
        ring }
  map_add' Ψ₁ Ψ₂ := by
    ext Ψ₃
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Submodule.coe_add,
      map_add, inner_add_left]
    ring
  map_smul' c Ψ₁ := by
    ext Ψ₃
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, SetLike.val_smul,
      map_smul, inner_smul_left, smul_eq_mul]
    ring

def normalOrderedFieldProd (m : ℝ) (hm : 0 < m) (x y : MinkowskiSpace) :
    coherentStateSpan m hm →ₗ⋆[ℂ] coherentStateSpan m hm →ₗ[ℂ] ℂ :=
  normalOrderedBilinear m hm (fieldAnnihilateOp m hm x) (fieldAnnihilateOp m hm y)

def normalOrderedDerivProd (m : ℝ) (hm : 0 < m) (a b : Fin 4) (x y : MinkowskiSpace) :
    coherentStateSpan m hm →ₗ⋆[ℂ] coherentStateSpan m hm →ₗ[ℂ] ℂ :=
  normalOrderedBilinear m hm (fieldDerivAnnihilateOp m hm a x) (fieldDerivAnnihilateOp m hm b y)

def normalOrderedStressSplitForm (m : ℝ) (hm : 0 < m) (x y : MinkowskiSpace) (a b : Fin 4) :
    coherentStateSpan m hm →ₗ⋆[ℂ] coherentStateSpan m hm →ₗ[ℂ] ℂ :=
  normalOrderedDerivProd m hm a b x y -
    ((CurvedNullToTensor.minkowskiMat (d := 4) a b : ℝ) : ℂ) •
      (((1 / 2 : ℝ) : ℂ) •
          (∑ c : Fin 4, ∑ d : Fin 4,
            ((CurvedNullToTensor.minkowskiMat (d := 4) c d : ℝ) : ℂ) •
              normalOrderedDerivProd m hm c d x y) +
        (((2 * Real.pi * m) ^ 2 / 2 : ℝ) : ℂ) •
          normalOrderedFieldProd m hm x y)

def normalOrderedStressForm (m : ℝ) (hm : 0 < m) (x : MinkowskiSpace) (a b : Fin 4) :
    coherentStateSpan m hm →ₗ⋆[ℂ] coherentStateSpan m hm →ₗ[ℂ] ℂ :=
  normalOrderedStressSplitForm m hm x x a b

def normalOrderedStressAvg (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : MinkowskiSpace) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b =>
    (normalOrderedStressForm m hm x a b (wedgeWeylVec m hm f) (wedgeWeylVec m hm f)).re

def coherentTransitionField (m : ℝ) (hm : 0 < m) (f₁ f₂ : SchwartzSpace4)
    (x : MinkowskiSpace) : ℂ :=
  starRingEnd ℂ (positiveFreqEval m hm x (Complex.I • massShellRestriction m hm f₁)) +
    positiveFreqEval m hm x (Complex.I • massShellRestriction m hm f₂)

def coherentTransitionFieldDeriv (m : ℝ) (hm : 0 < m) (a : Fin 4) (f₁ f₂ : SchwartzSpace4)
    (x : MinkowskiSpace) : ℂ :=
  starRingEnd ℂ (positiveFreqDerivEval m hm a x (Complex.I • massShellRestriction m hm f₁)) +
    positiveFreqDerivEval m hm a x (Complex.I • massShellRestriction m hm f₂)

def wickSubtractedSegalForm (m : ℝ) (hm : 0 < m) (g₁ g₂ : SchwartzSpace4)
    (Ψ₁ Ψ₂ : ScalarFockSpace m hm) : ℂ :=
  let v₁ := canonicalWaveScale • massShellRestriction m hm g₁
  let v₂ := canonicalWaveScale • massShellRestriction m hm g₂
  @inner ℂ (ScalarFockSpace m hm) _
      (BoseFockSpace.segalField v₁ Ψ₁) (BoseFockSpace.segalField v₂ Ψ₂) -
    @inner ℂ (ScalarFockSpace m hm) _
      (BoseFockSpace.vacuum (OneParticleSpace m hm))
      (BoseFockSpace.segalField v₁
        (BoseFockSpace.segalField v₂ (BoseFockSpace.vacuum (OneParticleSpace m hm)))) *
      @inner ℂ (ScalarFockSpace m hm) _ Ψ₁ Ψ₂

end ModeOperatorsAndNormalOrderedForm

section ModeActionAndSegalWickAgreement

private def toFock (m : ℝ) (hm : 0 < m) (Ψ : ScalarFockSpace m hm) :
    BoseFockSpace (OneParticleSpace m hm) :=
  Ψ

private theorem fock_inner_eq_tsum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (F G : BoseFockSpace H) :
    inner ℂ F G = ∑' n : ℕ, inner ℂ (F.toFun n) (G.toFun n) :=
  lp.inner_eq_tsum F G

private theorem fock_summable_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (F G : BoseFockSpace H) :
    Summable (fun n : ℕ => inner ℂ (F.toFun n) (G.toFun n)) :=
  lp.summable_inner (𝕜 := ℂ) F G

private theorem integrable_sum {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun x => ∑ i ∈ (∅ : Finset ι), f i x) = 0 := by
      funext x
      exact Finset.sum_empty
    rw [h0]
    exact integrable_zero α E μ
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem integral_sum {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, integral_zero]
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x
      exact Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private def InFockOpDomain {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Ψ : BoseFockSpace H) : Prop :=
  Summable (fun n : ℕ => ((n + 1 : ℝ)) * ‖Ψ.toFun n‖ ^ 2)

private theorem inFockOpDomain_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    InFockOpDomain (0 : BoseFockSpace H) := by
  unfold InFockOpDomain
  have h0 : (fun n : ℕ => ((n + 1 : ℝ)) * ‖(0 : BoseFockSpace H).toFun n‖ ^ 2) = fun _ => 0 := by
    funext n
    change ((n + 1 : ℝ)) * ‖(0 : BosonNParticleSpace H n)‖ ^ 2 = 0
    simp
  rw [h0]
  exact summable_zero

private theorem inFockOpDomain_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (c : ℂ) {Ψ : BoseFockSpace H}
    (hΨ : InFockOpDomain Ψ) : InFockOpDomain (c • Ψ) := by
  unfold InFockOpDomain at hΨ ⊢
  refine (hΨ.mul_left (‖c‖ ^ 2)).congr fun n => ?_
  change ‖c‖ ^ 2 * (((n + 1 : ℝ)) * ‖Ψ.toFun n‖ ^ 2) =
    ((n + 1 : ℝ)) * ‖c • Ψ.toFun n‖ ^ 2
  rw [norm_smul, mul_pow]
  ring

private theorem inFockOpDomain_add {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {Ψ₁ Ψ₂ : BoseFockSpace H}
    (h₁ : InFockOpDomain Ψ₁) (h₂ : InFockOpDomain Ψ₂) :
    InFockOpDomain (Ψ₁ + Ψ₂) := by
  unfold InFockOpDomain at h₁ h₂ ⊢
  refine ((h₁.add h₂).mul_left (2 : ℝ)).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
  change ((n + 1 : ℝ)) * ‖Ψ₁.toFun n + Ψ₂.toFun n‖ ^ 2 ≤
    2 * (((n + 1 : ℝ)) * ‖Ψ₁.toFun n‖ ^ 2 + ((n + 1 : ℝ)) * ‖Ψ₂.toFun n‖ ^ 2)
  have htri : ‖Ψ₁.toFun n + Ψ₂.toFun n‖ ≤ ‖Ψ₁.toFun n‖ + ‖Ψ₂.toFun n‖ := norm_add_le _ _
  have hsq : ‖Ψ₁.toFun n + Ψ₂.toFun n‖ ^ 2 ≤
      2 * (‖Ψ₁.toFun n‖ ^ 2 + ‖Ψ₂.toFun n‖ ^ 2) := by
    nlinarith [norm_nonneg (Ψ₁.toFun n + Ψ₂.toFun n), norm_nonneg (Ψ₁.toFun n),
      norm_nonneg (Ψ₂.toFun n), sq_nonneg (‖Ψ₁.toFun n‖ - ‖Ψ₂.toFun n‖)]
  have hn : (0 : ℝ) ≤ (n + 1 : ℝ) := by positivity
  nlinarith

private theorem inFockOpDomain_expVec {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (w : H) :
    InFockOpDomain (expVec w) := by
  unfold InFockOpDomain
  have hnorm_sq (n : ℕ) : ‖(expVec w).toFun n‖ ^ 2 = (‖w‖ ^ 2) ^ n / (n.factorial : ℝ) := by
    change ‖(((n.factorial : ℂ)⁻¹) • BoseFockSpace.pureTensor H n (fun _ => w))‖ ^ 2 = _
    have hpt : ‖BoseFockSpace.pureTensor H n (fun _ => w)‖ ^ 2 =
        (n.factorial : ℝ) * (‖w‖ ^ 2) ^ n := by
      have hi : inner ℂ (BoseFockSpace.pureTensor H n (fun _ => w))
          (BoseFockSpace.pureTensor H n (fun _ => w)) =
          (n.factorial : ℂ) * (inner ℂ w w) ^ n := by
        rw [BoseFockSpace.inner_pureTensor]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.sum_const, Fintype.card_perm, nsmul_eq_mul]
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hi
      exact Complex.ofReal_injective (by push_cast; exact hi)
    rw [norm_smul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow, hpt]
    have hne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hne]
  simp_rw [hnorm_sq]
  have h1 : Summable (fun n : ℕ => (‖w‖ ^ 2) ^ n / (n.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (‖w‖ ^ 2)
  have h2 : Summable (fun n : ℕ => (n : ℝ) * ((‖w‖ ^ 2) ^ n / (n.factorial : ℝ))) := by
    rw [← summable_nat_add_iff 1]
    refine (h1.mul_left (‖w‖ ^ 2)).congr fun n => ?_
    rw [Nat.factorial_succ, pow_succ]
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
    ring
  refine (h2.add h1).congr fun n => ?_
  ring

private theorem coherentStateSpan_induction {m : ℝ} {hm : 0 < m}
    {P : coherentStateSpan m hm → Prop}
    (hbasis : ∀ f : SchwartzSpace4, P (wedgeWeylVec m hm f))
    (hzero : P 0)
    (hadd : ∀ Ψ₁ Ψ₂, P Ψ₁ → P Ψ₂ → P (Ψ₁ + Ψ₂))
    (hsmul : ∀ (c : ℂ) Ψ, P Ψ → P (c • Ψ))
    (Ψ : coherentStateSpan m hm) : P Ψ := by
  rcases Ψ with ⟨v, hv⟩
  refine Submodule.span_induction
    (p := fun v hv => P ⟨v, hv⟩)
    (fun _ hx => by rcases hx with ⟨f, rfl⟩; exact hbasis f)
    hzero
    (fun _ _ _ _ h1 h2 => hadd _ _ h1 h2)
    (fun c _ _ h1 => hsmul c _ h1) hv

private theorem inFockOpDomain_of_coherentStateSpan {m : ℝ} {hm : 0 < m}
    (Ψ : coherentStateSpan m hm) :
    InFockOpDomain (toFock m hm Ψ.val) := by
  refine coherentStateSpan_induction (P := fun Φ =>
    InFockOpDomain (toFock m hm Φ.val)) ?_ ?_ ?_ ?_ Ψ
  · intro f
    have hw : toFock m hm (wedgeWeylState m hm f) =
        Complex.exp ((-(‖massShellRestriction m hm f‖ ^ 2 / 2) : ℝ)) •
          expVec (Complex.I • massShellRestriction m hm f) :=
      wedgeWeylState_eq_expVec m hm f
    change InFockOpDomain (toFock m hm (wedgeWeylState m hm f))
    rw [hw]
    exact inFockOpDomain_smul _ (inFockOpDomain_expVec _)
  · exact inFockOpDomain_zero
  · intro Ψ₁ Ψ₂ h1 h2
    exact inFockOpDomain_add h1 h2
  · intro c Ψ₁ h1
    exact inFockOpDomain_smul c h1

private theorem creation_memLp_of_dom {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (v : H) {Ψ : BoseFockSpace H}
    (hΨ : InFockOpDomain Ψ) :
    Memℓp (fun n : ℕ => match n with
      | 0 => (0 : BosonNParticleSpace H 0)
      | k + 1 => BoseFockSpace.creationH H v k (Ψ.toFun k)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← summable_nat_add_iff 1]
  refine (hΨ.mul_left (‖v‖ ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _) fun k => ?_
  have hc := BoseFockSpace.creationH_norm_le v k (Ψ.toFun k)
  have hc2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k + 1 : ℝ))] at hc2
  nlinarith

private theorem annihilation_memLp_of_dom {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (v : H) {Ψ : BoseFockSpace H}
    (hΨ : InFockOpDomain Ψ) :
    Memℓp (fun n : ℕ => BoseFockSpace.annihilationH H v n (Ψ.toFun (n + 1))) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hshift : Summable (fun n : ℕ => (((n + 1 : ℕ) + 1 : ℝ)) * ‖Ψ.toFun (n + 1)‖ ^ 2) :=
    (summable_nat_add_iff 1).mpr hΨ
  refine (hshift.mul_left (‖v‖ ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _) fun n => ?_
  have ha := BoseFockSpace.annihilationH_norm_le v n (Ψ.toFun (n + 1))
  have ha2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ))] at ha2
  have hle : (n + 1 : ℝ) ≤ ((n + 1 : ℕ) + 1 : ℝ) := by push_cast; linarith
  have hmul : (n + 1 : ℝ) * ‖v‖ ^ 2 * ‖Ψ.toFun (n + 1)‖ ^ 2 ≤
      ‖v‖ ^ 2 * ((((n + 1 : ℕ) + 1 : ℝ)) * ‖Ψ.toFun (n + 1)‖ ^ 2) := by
    have hnn : 0 ≤ ‖v‖ ^ 2 * ‖Ψ.toFun (n + 1)‖ ^ 2 := by positivity
    nlinarith
  exact ha2.trans hmul

private theorem creation_toFun_succ_of_dom {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (v : H) {Ψ : BoseFockSpace H}
    (hΨ : InFockOpDomain Ψ) (n : ℕ) :
    (BoseFockSpace.creation H v Ψ).toFun (n + 1) =
      BoseFockSpace.creationH H v n (Ψ.toFun n) := by
  have hmem := creation_memLp_of_dom v hΨ
  have hcre : BoseFockSpace.creation H v Ψ =
      ⟨fun k : ℕ => match k with
        | 0 => (0 : BosonNParticleSpace H 0)
        | j + 1 => BoseFockSpace.creationH H v j (Ψ.toFun j), hmem⟩ := by
    unfold BoseFockSpace.creation
    dsimp only
    exact dite_eq_left hmem
  rw [hcre]

private theorem annihilation_toFun_of_dom {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (v : H) {Ψ : BoseFockSpace H}
    (hΨ : InFockOpDomain Ψ) (n : ℕ) :
    (BoseFockSpace.annihilation H v Ψ).toFun n =
      BoseFockSpace.annihilationH H v n (Ψ.toFun (n + 1)) := by
  have hmem := annihilation_memLp_of_dom v hΨ
  have hann : BoseFockSpace.annihilation H v Ψ =
      ⟨fun k : ℕ => BoseFockSpace.annihilationH H v k (Ψ.toFun (k + 1)), hmem⟩ := by
    unfold BoseFockSpace.annihilation
    dsimp only
    exact dite_eq_left hmem
  rw [hann]

private theorem annihilation_add_of_dom {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (v : H) {Ψ₁ Ψ₂ : BoseFockSpace H}
    (h₁ : InFockOpDomain Ψ₁) (h₂ : InFockOpDomain Ψ₂) :
    BoseFockSpace.annihilation H v (Ψ₁ + Ψ₂) =
      BoseFockSpace.annihilation H v Ψ₁ + BoseFockSpace.annihilation H v Ψ₂ := by
  apply lp.ext
  funext n
  change (BoseFockSpace.annihilation H v (Ψ₁ + Ψ₂)).toFun n =
    (BoseFockSpace.annihilation H v Ψ₁).toFun n + (BoseFockSpace.annihilation H v Ψ₂).toFun n
  rw [annihilation_toFun_of_dom v (inFockOpDomain_add h₁ h₂),
    annihilation_toFun_of_dom v h₁, annihilation_toFun_of_dom v h₂]
  exact map_add _ _ _

private theorem annihilation_smul_of_dom {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (v : H) (c : ℂ) {Ψ : BoseFockSpace H}
    (hΨ : InFockOpDomain Ψ) :
    BoseFockSpace.annihilation H v (c • Ψ) = c • BoseFockSpace.annihilation H v Ψ := by
  apply lp.ext
  funext n
  change (BoseFockSpace.annihilation H v (c • Ψ)).toFun n =
    c • (BoseFockSpace.annihilation H v Ψ).toFun n
  rw [annihilation_toFun_of_dom v (inFockOpDomain_smul c hΨ), annihilation_toFun_of_dom v hΨ]
  exact (BoseFockSpace.annihilationH H v n).map_smul c (Ψ.toFun (n + 1))

private theorem creation_add_of_dom {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (v : H) {Ψ₁ Ψ₂ : BoseFockSpace H}
    (h₁ : InFockOpDomain Ψ₁) (h₂ : InFockOpDomain Ψ₂) :
    BoseFockSpace.creation H v (Ψ₁ + Ψ₂) =
      BoseFockSpace.creation H v Ψ₁ + BoseFockSpace.creation H v Ψ₂ := by
  apply lp.ext
  funext n
  cases n with
  | zero =>
    change (BoseFockSpace.creation H v (Ψ₁ + Ψ₂)).toFun 0 =
      (BoseFockSpace.creation H v Ψ₁).toFun 0 + (BoseFockSpace.creation H v Ψ₂).toFun 0
    rw [BoseFockSpace.creation_sector0, BoseFockSpace.creation_sector0,
      BoseFockSpace.creation_sector0, add_zero]
  | succ k =>
    change (BoseFockSpace.creation H v (Ψ₁ + Ψ₂)).toFun (k + 1) =
      (BoseFockSpace.creation H v Ψ₁).toFun (k + 1) +
        (BoseFockSpace.creation H v Ψ₂).toFun (k + 1)
    rw [creation_toFun_succ_of_dom v (inFockOpDomain_add h₁ h₂),
      creation_toFun_succ_of_dom v h₁, creation_toFun_succ_of_dom v h₂]
    exact map_add _ _ _

private theorem creation_smul_of_dom {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (v : H) (c : ℂ) {Ψ : BoseFockSpace H}
    (hΨ : InFockOpDomain Ψ) :
    BoseFockSpace.creation H v (c • Ψ) = c • BoseFockSpace.creation H v Ψ := by
  apply lp.ext
  funext n
  cases n with
  | zero =>
    change (BoseFockSpace.creation H v (c • Ψ)).toFun 0 =
      c • (BoseFockSpace.creation H v Ψ).toFun 0
    rw [BoseFockSpace.creation_sector0, BoseFockSpace.creation_sector0, smul_zero]
  | succ k =>
    change (BoseFockSpace.creation H v (c • Ψ)).toFun (k + 1) =
      c • (BoseFockSpace.creation H v Ψ).toFun (k + 1)
    rw [creation_toFun_succ_of_dom v (inFockOpDomain_smul c hΨ), creation_toFun_succ_of_dom v hΨ]
    exact (BoseFockSpace.creationH H v k).map_smul c (Ψ.toFun k)

private theorem segalField_add_of_dom {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (v : H) {Ψ₁ Ψ₂ : BoseFockSpace H}
    (h₁ : InFockOpDomain Ψ₁) (h₂ : InFockOpDomain Ψ₂) :
    BoseFockSpace.segalField v (Ψ₁ + Ψ₂) =
      BoseFockSpace.segalField v Ψ₁ + BoseFockSpace.segalField v Ψ₂ := by
  unfold BoseFockSpace.segalField
  rw [annihilation_add_of_dom v h₁ h₂, creation_add_of_dom v h₁ h₂]
  abel

private theorem segalField_smul_of_dom {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (v : H) (c : ℂ) {Ψ : BoseFockSpace H}
    (hΨ : InFockOpDomain Ψ) :
    BoseFockSpace.segalField v (c • Ψ) = c • BoseFockSpace.segalField v Ψ := by
  unfold BoseFockSpace.segalField
  rw [annihilation_smul_of_dom v c hΨ, creation_smul_of_dom v c hΨ, smul_add]

private theorem creation_adjoint_of_dom {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (v : H) {Φ Ψ : BoseFockSpace H}
    (hΦ : InFockOpDomain Φ) (hΨ : InFockOpDomain Ψ) :
    inner ℂ (BoseFockSpace.creation H v Φ) Ψ = inner ℂ Φ (BoseFockSpace.annihilation H v Ψ) :=
  BoseFockSpace.creation_adjoint H v Φ Ψ
    (creation_memLp_of_dom v hΦ) (annihilation_memLp_of_dom v hΨ)

private theorem annihilation_adjoint_of_dom {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (v : H) {Φ Ψ : BoseFockSpace H}
    (hΦ : InFockOpDomain Φ) (hΨ : InFockOpDomain Ψ) :
    inner ℂ (BoseFockSpace.annihilation H v Φ) Ψ = inner ℂ Φ (BoseFockSpace.creation H v Ψ) := by
  rw [← inner_conj_symm (BoseFockSpace.annihilation H v Φ) Ψ,
    ← creation_adjoint_of_dom v hΨ hΦ, inner_conj_symm]

private theorem annihilationH_expVecSector {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (v w : H) (n : ℕ) :
    BoseFockSpace.annihilationH H v n ((expVec w).toFun (n + 1)) =
      (inner ℂ v w) • (expVec w).toFun n := by
  change BoseFockSpace.annihilationH H v n
    ((((n + 1).factorial : ℂ)⁻¹) • BoseFockSpace.pureTensor H (n + 1) (fun _ => w)) =
      (inner ℂ v w) • (((n.factorial : ℂ)⁻¹) • BoseFockSpace.pureTensor H n (fun _ => w))
  rw [map_smul, BoseFockSpace.annihilationH_pureTensor]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ (n + 1), smul_smul, smul_smul, smul_smul]
  congr 1
  rw [Nat.factorial_succ]
  have h1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := by positivity
  have h2 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  push_cast
  field_simp [h1, h2]

theorem annihilation_expVec {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (v w : H) :
    BoseFockSpace.annihilation H v (expVec w) = (inner ℂ v w) • expVec w := by
  apply lp.ext
  funext n
  change (BoseFockSpace.annihilation H v (expVec w)).toFun n =
    (inner ℂ v w) • (expVec w).toFun n
  rw [annihilation_toFun_of_dom v (inFockOpDomain_expVec w), annihilationH_expVecSector]

theorem annihilation_wedgeWeylState (m : ℝ) (hm : 0 < m) (v : OneParticleSpace m hm)
    (f : SchwartzSpace4) :
    BoseFockSpace.annihilation (OneParticleSpace m hm) v (wedgeWeylState m hm f) =
      (inner ℂ v (Complex.I • massShellRestriction m hm f)) • wedgeWeylState m hm f := by
  have hw : toFock m hm (wedgeWeylState m hm f) =
      Complex.exp ((-(‖massShellRestriction m hm f‖ ^ 2 / 2) : ℝ)) •
        expVec (Complex.I • massShellRestriction m hm f) :=
    wedgeWeylState_eq_expVec m hm f
  change BoseFockSpace.annihilation (OneParticleSpace m hm) v
      (toFock m hm (wedgeWeylState m hm f)) =
    (inner ℂ v (Complex.I • massShellRestriction m hm f)) •
      toFock m hm (wedgeWeylState m hm f)
  rw [hw, annihilation_smul_of_dom v _ (inFockOpDomain_expVec _), annihilation_expVec,
    smul_smul, smul_smul, mul_comm]

private theorem ccr_sectorH_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (v₁ v₂ : H) (x : BosonNParticleSpace H 0) :
    BoseFockSpace.annihilationH H v₁ 0 (BoseFockSpace.creationH H v₂ 0 x) =
      (inner ℂ v₁ v₂) • x := by
  let X : BoseFockSpace H := lp.single 2 0 x
  have hX : X ∈ BoseFockSpace.finiteParticle H := BoseFockSpace.single_mem_finiteParticle H 0 x
  have hc := congrArg (fun z : BoseFockSpace H => z.toFun 0) (BoseFockSpace.ccr H v₁ v₂ X hX)
  change (BoseFockSpace.annihilation H v₁ (BoseFockSpace.creation H v₂ X)).toFun 0 -
      (BoseFockSpace.creation H v₂ (BoseFockSpace.annihilation H v₁ X)).toFun 0 =
    (inner ℂ v₁ v₂) • X.toFun 0 at hc
  rw [BoseFockSpace.DomainEscaper.annihilation_coe v₁ _
      (BoseFockSpace.creation_mem_finiteParticle H v₂ hX),
    BoseFockSpace.DomainEscaper.creation_coe_succ v₂ X hX,
    BoseFockSpace.creation_sector0, sub_zero] at hc
  have hX0 : X.toFun 0 = x := lp.single_apply_self 2 0 x
  rwa [hX0] at hc

private theorem ccr_sectorH_succ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (v₁ v₂ : H) (k : ℕ)
    (x : BosonNParticleSpace H (k + 1)) :
    BoseFockSpace.annihilationH H v₁ (k + 1) (BoseFockSpace.creationH H v₂ (k + 1) x) =
      BoseFockSpace.creationH H v₂ k (BoseFockSpace.annihilationH H v₁ k x) +
        (inner ℂ v₁ v₂) • x := by
  let X : BoseFockSpace H := lp.single 2 (k + 1) x
  have hX : X ∈ BoseFockSpace.finiteParticle H :=
    BoseFockSpace.single_mem_finiteParticle H (k + 1) x
  have hc := congrArg (fun z : BoseFockSpace H => z.toFun (k + 1))
    (BoseFockSpace.ccr H v₁ v₂ X hX)
  change (BoseFockSpace.annihilation H v₁ (BoseFockSpace.creation H v₂ X)).toFun (k + 1) -
      (BoseFockSpace.creation H v₂ (BoseFockSpace.annihilation H v₁ X)).toFun (k + 1) =
    (inner ℂ v₁ v₂) • X.toFun (k + 1) at hc
  rw [BoseFockSpace.DomainEscaper.annihilation_coe v₁ _
      (BoseFockSpace.creation_mem_finiteParticle H v₂ hX),
    BoseFockSpace.DomainEscaper.creation_coe_succ v₂ X hX,
    BoseFockSpace.DomainEscaper.creation_coe_succ v₂ _
      (BoseFockSpace.annihilation_mem_finiteParticle H v₁ hX),
    BoseFockSpace.DomainEscaper.annihilation_coe v₁ X hX] at hc
  have hXk : X.toFun (k + 1) = x := lp.single_apply_self 2 (k + 1) x
  rw [hXk] at hc
  exact eq_add_of_sub_eq' hc

private theorem inner_creation_expVec {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (v₁ v₂ u₁ u₂ : H) :
    inner ℂ (BoseFockSpace.creation H v₁ (expVec u₁)) (BoseFockSpace.creation H v₂ (expVec u₂)) =
      (inner ℂ v₁ v₂ + starRingEnd ℂ (inner ℂ v₂ u₁) * inner ℂ v₁ u₂) *
        inner ℂ (expVec u₁) (expVec u₂) := by
  have hdom1 := inFockOpDomain_expVec u₁
  have hdom2 := inFockOpDomain_expVec u₂
  rw [fock_inner_eq_tsum (BoseFockSpace.creation H v₁ (expVec u₁))
    (BoseFockSpace.creation H v₂ (expVec u₂))]
  have hsumm := fock_summable_inner
    (BoseFockSpace.creation H v₁ (expVec u₁)) (BoseFockSpace.creation H v₂ (expVec u₂))
  rw [hsumm.tsum_eq_zero_add]
  have h0 : inner ℂ ((BoseFockSpace.creation H v₁ (expVec u₁)).toFun 0)
      ((BoseFockSpace.creation H v₂ (expVec u₂)).toFun 0) = 0 := by
    rw [BoseFockSpace.creation_sector0, inner_zero_left]
  rw [h0, zero_add]
  have hterm (n : ℕ) :
      inner ℂ ((BoseFockSpace.creation H v₁ (expVec u₁)).toFun (n + 1))
        ((BoseFockSpace.creation H v₂ (expVec u₂)).toFun (n + 1)) =
      inner ℂ v₁ v₂ * inner ℂ ((expVec u₁).toFun n) ((expVec u₂).toFun n) +
        match n with
        | 0 => 0
        | k + 1 =>
          (starRingEnd ℂ (inner ℂ v₂ u₁) * inner ℂ v₁ u₂) *
            inner ℂ ((expVec u₁).toFun k) ((expVec u₂).toFun k) := by
    rw [creation_toFun_succ_of_dom v₁ hdom1 n, creation_toFun_succ_of_dom v₂ hdom2 n,
      BoseFockSpace.creationH_adjoint]
    cases n with
    | zero =>
      rw [ccr_sectorH_zero, inner_smul_right, add_zero]
    | succ k =>
      let x₁ : BosonNParticleSpace H (k + 1) := (expVec u₁).toFun (k + 1)
      let x₀ : BosonNParticleSpace H k := (expVec u₁).toFun k
      let y₂ : BosonNParticleSpace H k := (expVec u₂).toFun k
      have hmid : inner ℂ x₁ (BoseFockSpace.creationH H v₂ k y₂) =
          starRingEnd ℂ (inner ℂ v₂ u₁) * inner ℂ x₀ y₂ := by
        rw [← inner_conj_symm x₁ _, BoseFockSpace.creationH_adjoint]
        have hann : BoseFockSpace.annihilationH H v₂ k x₁ = inner ℂ v₂ u₁ • x₀ :=
          annihilationH_expVecSector v₂ u₁ k
        rw [hann, inner_smul_right, map_mul, inner_conj_symm, inner_conj_symm]
      rw [ccr_sectorH_succ, inner_add_right, inner_smul_right, annihilationH_expVecSector,
        map_smul, inner_smul_right]
      change inner ℂ v₁ u₂ * inner ℂ x₁ (BoseFockSpace.creationH H v₂ k y₂) + _ = _
      rw [hmid]
      dsimp only [x₀, y₂]
      ring
  simp_rw [hterm]
  have hinner_summ : Summable (fun n : ℕ => inner ℂ ((expVec u₁).toFun n) ((expVec u₂).toFun n)) :=
    fock_summable_inner (expVec u₁) (expVec u₂)
  have hs1 : Summable (fun n : ℕ =>
      inner ℂ v₁ v₂ * inner ℂ ((expVec u₁).toFun n) ((expVec u₂).toFun n)) :=
    hinner_summ.mul_left _
  have hs2 : Summable (fun n : ℕ => match n with
      | 0 => (0 : ℂ)
      | k + 1 =>
        (starRingEnd ℂ (inner ℂ v₂ u₁) * inner ℂ v₁ u₂) *
          inner ℂ ((expVec u₁).toFun k) ((expVec u₂).toFun k)) := by
    rw [← summable_nat_add_iff 1]
    exact hinner_summ.mul_left _
  rw [hs1.tsum_add hs2, tsum_mul_left, hs2.tsum_eq_zero_add, zero_add, tsum_mul_left,
    ← fock_inner_eq_tsum (expVec u₁) (expVec u₂)]
  ring

private theorem wickSubtractedSegal_expVec {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (v₁ v₂ u₁ u₂ : H) :
    inner ℂ (BoseFockSpace.segalField v₁ (expVec u₁)) (BoseFockSpace.segalField v₂ (expVec u₂)) -
        inner ℂ (BoseFockSpace.vacuum H)
          (BoseFockSpace.segalField v₁ (BoseFockSpace.segalField v₂ (BoseFockSpace.vacuum H))) *
          inner ℂ (expVec u₁) (expVec u₂) =
      (starRingEnd ℂ (inner ℂ v₁ u₁) + inner ℂ v₁ u₂) *
        (starRingEnd ℂ (inner ℂ v₂ u₁) + inner ℂ v₂ u₂) *
        inner ℂ (expVec u₁) (expVec u₂) := by
  have hdom1 := inFockOpDomain_expVec u₁
  have hdom2 := inFockOpDomain_expVec u₂
  rw [BoseFockSpace.segalField_twoPoint_vacuum v₁ v₂]
  change inner ℂ (BoseFockSpace.annihilation H v₁ (expVec u₁) +
        BoseFockSpace.creation H v₁ (expVec u₁))
      (BoseFockSpace.annihilation H v₂ (expVec u₂) +
        BoseFockSpace.creation H v₂ (expVec u₂)) -
    inner ℂ v₁ v₂ * inner ℂ (expVec u₁) (expVec u₂) = _
  rw [inner_add_left, inner_add_right, inner_add_right]
  have h_aa : inner ℂ (BoseFockSpace.annihilation H v₁ (expVec u₁))
      (BoseFockSpace.annihilation H v₂ (expVec u₂)) =
      starRingEnd ℂ (inner ℂ v₁ u₁) * inner ℂ v₂ u₂ * inner ℂ (expVec u₁) (expVec u₂) := by
    rw [annihilation_expVec, annihilation_expVec, inner_smul_left, inner_smul_right]
    ring
  have h_ac : inner ℂ (BoseFockSpace.annihilation H v₁ (expVec u₁))
      (BoseFockSpace.creation H v₂ (expVec u₂)) =
      starRingEnd ℂ (inner ℂ v₁ u₁) * starRingEnd ℂ (inner ℂ v₂ u₁) *
        inner ℂ (expVec u₁) (expVec u₂) := by
    rw [annihilation_expVec, ← annihilation_adjoint_of_dom v₂ (inFockOpDomain_smul _ hdom1) hdom2,
      annihilation_smul_of_dom v₂ _ hdom1, annihilation_expVec, smul_smul, inner_smul_left, map_mul]
  have h_ca : inner ℂ (BoseFockSpace.creation H v₁ (expVec u₁))
      (BoseFockSpace.annihilation H v₂ (expVec u₂)) =
      inner ℂ v₁ u₂ * inner ℂ v₂ u₂ * inner ℂ (expVec u₁) (expVec u₂) := by
    rw [annihilation_expVec, creation_adjoint_of_dom v₁ hdom1 (inFockOpDomain_smul _ hdom2),
      annihilation_smul_of_dom v₁ _ hdom2, annihilation_expVec, smul_smul, inner_smul_right]
    ring
  rw [h_aa, h_ac, h_ca, inner_creation_expVec]
  ring

private theorem wickSubtractedSegalForm_wedgeWeylState (m : ℝ) (hm : 0 < m)
    (g₁ g₂ f₁ f₂ : SchwartzSpace4) :
    wickSubtractedSegalForm m hm g₁ g₂ (wedgeWeylState m hm f₁) (wedgeWeylState m hm f₂) =
      (starRingEnd ℂ (inner ℂ (canonicalWaveScale • massShellRestriction m hm g₁)
            (Complex.I • massShellRestriction m hm f₁)) +
          inner ℂ (canonicalWaveScale • massShellRestriction m hm g₁)
            (Complex.I • massShellRestriction m hm f₂)) *
        (starRingEnd ℂ (inner ℂ (canonicalWaveScale • massShellRestriction m hm g₂)
            (Complex.I • massShellRestriction m hm f₁)) +
          inner ℂ (canonicalWaveScale • massShellRestriction m hm g₂)
            (Complex.I • massShellRestriction m hm f₂)) *
        @inner ℂ (ScalarFockSpace m hm) _ (wedgeWeylState m hm f₁) (wedgeWeylState m hm f₂) := by
  unfold wickSubtractedSegalForm
  dsimp only
  let v₁ : OneParticleSpace m hm := canonicalWaveScale • massShellRestriction m hm g₁
  let v₂ : OneParticleSpace m hm := canonicalWaveScale • massShellRestriction m hm g₂
  let u₁ : OneParticleSpace m hm := Complex.I • massShellRestriction m hm f₁
  let u₂ : OneParticleSpace m hm := Complex.I • massShellRestriction m hm f₂
  let c₁ : ℂ := Complex.exp ((-(‖massShellRestriction m hm f₁‖ ^ 2 / 2) : ℝ))
  let c₂ : ℂ := Complex.exp ((-(‖massShellRestriction m hm f₂‖ ^ 2 / 2) : ℝ))
  have hw1 : wedgeWeylState m hm f₁ = c₁ • expVecS m hm u₁ := wedgeWeylState_eq_expVec m hm f₁
  have hw2 : wedgeWeylState m hm f₂ = c₂ • expVecS m hm u₂ := wedgeWeylState_eq_expVec m hm f₂
  rw [hw1, hw2]
  change @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _
        (BoseFockSpace.segalField v₁ (c₁ • expVec u₁))
        (BoseFockSpace.segalField v₂ (c₂ • expVec u₂)) -
      @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _
        (BoseFockSpace.vacuum (OneParticleSpace m hm))
        (BoseFockSpace.segalField v₁
          (BoseFockSpace.segalField v₂ (BoseFockSpace.vacuum (OneParticleSpace m hm)))) *
        @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _ (c₁ • expVec u₁) (c₂ • expVec u₂) =
    (starRingEnd ℂ (inner ℂ v₁ u₁) + inner ℂ v₁ u₂) *
      (starRingEnd ℂ (inner ℂ v₂ u₁) + inner ℂ v₂ u₂) *
      @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _ (c₁ • expVec u₁) (c₂ • expVec u₂)
  rw [segalField_smul_of_dom v₁ c₁ (inFockOpDomain_expVec u₁),
    segalField_smul_of_dom v₂ c₂ (inFockOpDomain_expVec u₂),
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  have hbase := wickSubtractedSegal_expVec v₁ v₂ u₁ u₂
  linear_combination starRingEnd ℂ c₁ * c₂ * hbase

private theorem positiveFreqEval_I_restriction (m : ℝ) (hm : 0 < m)
    (x : MinkowskiSpace) (f : SchwartzSpace4) :
    positiveFreqEval m hm x (Complex.I • massShellRestriction m hm f) =
      (canonicalWaveScale : ℂ) * Complex.I *
        starRingEnd ℂ (classicalWaveFourier m hm f x) := by
  unfold positiveFreqEval classicalWaveFourier
  rw [← integral_conj, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul Complex.I (toLp1 m hm (massShellRestriction m hm f)),
    (massShellRestrictionFn_memLp m hm f).coeFn_toLp] with p hsmul hf
  change modePlaneWave m hm x p * (toLp1 m hm (Complex.I • massShellRestriction m hm f)) p =
    Complex.I * starRingEnd ℂ (Complex.exp ((2 * Real.pi *
      inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p) : ℝ) * Complex.I) *
      starRingEnd ℂ (massShellRestrictionFn m hm f p))
  have hval : (toLp1 m hm (Complex.I • massShellRestriction m hm f)) p =
      Complex.I * massShellRestrictionFn m hm f p := by
    change (Complex.I • toLp1 m hm (massShellRestriction m hm f)) p = _
    rw [hsmul, Pi.smul_apply, smul_eq_mul]
    exact congrArg (Complex.I * ·) hf
  rw [hval, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, ← Complex.exp_conj]
  unfold modePlaneWave
  have hexp : starRingEnd ℂ (((2 * Real.pi *
      inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p) : ℝ) : ℂ) * Complex.I) =
      ((-(2 * Real.pi *
      inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p)) : ℝ) : ℂ) * Complex.I := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [hexp]
  ring

private theorem positiveFreqDerivEval_eq_positiveFreqEval_coordinateDeriv (m : ℝ) (hm : 0 < m)
    (a : Fin 4) (x : MinkowskiSpace) (f : SchwartzSpace4) :
    positiveFreqDerivEval m hm a x (Complex.I • massShellRestriction m hm f) =
      positiveFreqEval m hm x
        (Complex.I • massShellRestriction m hm (PauliJordan.coordinateDeriv a f)) := by
  unfold positiveFreqDerivEval positiveFreqEval
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul Complex.I (toLp1 m hm (massShellRestriction m hm f)),
    (massShellRestrictionFn_memLp m hm f).coeFn_toLp,
    Lp.coeFn_smul Complex.I
      (toLp1 m hm (massShellRestriction m hm (PauliJordan.coordinateDeriv a f))),
    (massShellRestrictionFn_memLp m hm (PauliJordan.coordinateDeriv a f)).coeFn_toLp]
    with p hs1 hf1 hs2 hf2
  have h1 : (toLp1 m hm (Complex.I • massShellRestriction m hm f)) p =
      Complex.I * massShellRestrictionFn m hm f p := by
    change (Complex.I • toLp1 m hm (massShellRestriction m hm f)) p = _
    rw [hs1, Pi.smul_apply, smul_eq_mul]
    exact congrArg (Complex.I * ·) hf1
  have h2 : (toLp1 m hm
      (Complex.I • massShellRestriction m hm (PauliJordan.coordinateDeriv a f))) p =
      Complex.I * massShellRestrictionFn m hm (PauliJordan.coordinateDeriv a f) p := by
    change (Complex.I •
      toLp1 m hm (massShellRestriction m hm (PauliJordan.coordinateDeriv a f))) p = _
    rw [hs2, Pi.smul_apply, smul_eq_mul]
    exact congrArg (Complex.I * ·) hf2
  rw [h1, h2, PauliJordan.restriction_coordinateDeriv]
  ring

private theorem positiveFreqDerivEval_I_restriction (m : ℝ) (hm : 0 < m)
    (a : Fin 4) (x : MinkowskiSpace) (f : SchwartzSpace4) :
    positiveFreqDerivEval m hm a x (Complex.I • massShellRestriction m hm f) =
      (canonicalWaveScale : ℂ) * Complex.I *
        starRingEnd ℂ (classicalWaveFourier m hm (PauliJordan.coordinateDeriv a f) x) := by
  rw [positiveFreqDerivEval_eq_positiveFreqEval_coordinateDeriv, positiveFreqEval_I_restriction]

private theorem fieldAnnihilateOp_coherentBasis (m : ℝ) (hm : 0 < m) (x : MinkowskiSpace)
    (u : oneParticleSchwartzRange m hm) :
    fieldAnnihilateOp m hm x (coherentBasis m hm u) =
      positiveFreqEval m hm x (Complex.I • u.val) • coherentBasis m hm u := by
  unfold fieldAnnihilateOp
  exact Module.Basis.constr_basis (coherentBasis m hm) ℂ _ u

private theorem fieldDerivAnnihilateOp_coherentBasis (m : ℝ) (hm : 0 < m) (a : Fin 4)
    (x : MinkowskiSpace) (u : oneParticleSchwartzRange m hm) :
    fieldDerivAnnihilateOp m hm a x (coherentBasis m hm u) =
      positiveFreqDerivEval m hm a x (Complex.I • u.val) • coherentBasis m hm u := by
  unfold fieldDerivAnnihilateOp
  exact Module.Basis.constr_basis (coherentBasis m hm) ℂ _ u

theorem fieldAnnihilateOp_wedgeWeylVec (m : ℝ) (hm : 0 < m) (x : MinkowskiSpace)
    (f : SchwartzSpace4) :
    fieldAnnihilateOp m hm x (wedgeWeylVec m hm f) =
      positiveFreqEval m hm x (Complex.I • massShellRestriction m hm f) •
        wedgeWeylVec m hm f := by
  rw [wedgeWeylVec_eq_smul_coherentBasis, map_smul, fieldAnnihilateOp_coherentBasis,
    smul_smul, smul_smul, mul_comm]

theorem fieldDerivAnnihilateOp_wedgeWeylVec (m : ℝ) (hm : 0 < m) (a : Fin 4)
    (x : MinkowskiSpace) (f : SchwartzSpace4) :
    fieldDerivAnnihilateOp m hm a x (wedgeWeylVec m hm f) =
      positiveFreqDerivEval m hm a x (Complex.I • massShellRestriction m hm f) •
        wedgeWeylVec m hm f := by
  rw [wedgeWeylVec_eq_smul_coherentBasis, map_smul, fieldDerivAnnihilateOp_coherentBasis,
    smul_smul, smul_smul, mul_comm]

private theorem norm_classicalWaveFourier_le (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x : MinkowskiSpace) :
    ‖classicalWaveFourier m hm f x‖ ≤
      ∫ p : PauliJordan.Momentum, ‖massShellRestrictionFn m hm f p‖ ∂(massShellMeasure m hm) := by
  unfold classicalWaveFourier
  calc ‖∫ p : PauliJordan.Momentum,
        Complex.exp ((2 * Real.pi *
          inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p) : ℝ) * Complex.I) *
          starRingEnd ℂ (massShellRestrictionFn m hm f p)
        ∂(massShellMeasure m hm)‖
      ≤ ∫ p : PauliJordan.Momentum,
          ‖Complex.exp ((2 * Real.pi *
            inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p) : ℝ) * Complex.I) *
            starRingEnd ℂ (massShellRestrictionFn m hm f p)‖
          ∂(massShellMeasure m hm) := norm_integral_le_integral_norm _
    _ = ∫ p : PauliJordan.Momentum, ‖massShellRestrictionFn m hm f p‖
          ∂(massShellMeasure m hm) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        dsimp only
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj]

private def fourierShellMeasure (m : ℝ) (hm : 0 < m) : Measure PauliJordan.Position :=
  Measure.map (massShellEmbed m hm) (massShellMeasure m hm)

private def fourierPairing : PauliJordan.Position →L[ℝ] PauliJordan.Position →L[ℝ] ℝ :=
  -(innerSL ℝ)

private def fourierWaveAmp (f : SchwartzSpace4) (q : PauliJordan.Position) : ℂ :=
  starRingEnd ℂ (FourierTransform.fourierInv (toComplexSchwartz f) q)

private theorem fourierWaveAmp_moment_integrable (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (n : ℕ) :
    Integrable (fun q : PauliJordan.Position => ‖q‖ ^ n * ‖fourierWaveAmp f q‖)
      (fourierShellMeasure m hm) := by
  have htg : Function.HasTemperateGrowth (fun p : PauliJordan.Momentum =>
      ((m + 2 * onShellEnergy m hm p : ℝ) : ℂ) ^ n) :=
    (Complex.ofRealCLM.hasTemperateGrowth.comp
      ((Function.HasTemperateGrowth.const m).add
        ((Function.HasTemperateGrowth.const (2 : ℝ)).mul
          (onShellEnergy_hasTemperateGrowth m hm)))).pow n
  let g : SchwartzMap PauliJordan.Momentum ℂ :=
    SchwartzMap.smulLeftCLM ℂ
      (fun p : PauliJordan.Momentum => ((m + 2 * onShellEnergy m hm p : ℝ) : ℂ) ^ n)
      (massShellRestrictionSchwartz m hm f)
  have hdom : Integrable (fun p : PauliJordan.Momentum =>
      (m + 2 * onShellEnergy m hm p) ^ n * ‖massShellRestrictionFn m hm f p‖)
      (massShellMeasure m hm) := by
    refine (g.integrable (μ := massShellMeasure m hm)).norm.congr
      (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [g]
    rw [SchwartzMap.smulLeftCLM_apply_apply htg, massShellRestrictionSchwartz_eq]
    have hpos : 0 ≤ m + 2 * onShellEnergy m hm p := by
      have := onShellEnergy_pos m hm p
      linarith
    simp only [smul_eq_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hpos]
  have hamp_cont : Continuous (fourierWaveAmp f) :=
    Complex.continuous_conj.comp (FourierTransform.fourierInv (toComplexSchwartz f)).continuous
  apply (integrable_map_measure
    ((continuous_norm.pow n).mul hamp_cont.norm).aestronglyMeasurable
    (massShellEmbed_continuous m hm).aemeasurable).2
  refine hdom.mono'
    (((continuous_norm.pow n).mul hamp_cont.norm).comp
      (massShellEmbed_continuous m hm)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  dsimp only [Function.comp_apply, Pi.mul_apply, Pi.pow_apply, fourierWaveAmp]
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)),
    Complex.norm_conj]
  change ‖massShellEmbed m hm p‖ ^ n * ‖massShellRestrictionFn m hm f p‖ ≤ _
  have hp_le : ‖p‖ ≤ onShellEnergy m hm p := by
    have hd := onShellEnergy_sq m hm p
    have he := onShellEnergy_pos m hm p
    nlinarith [sq_nonneg m, norm_nonneg p]
  have hle : ‖massShellEmbed m hm p‖ ≤ m + 2 * onShellEnergy m hm p :=
    (massShellEmbed_norm_le m hm p).trans (by linarith)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hle n) (norm_nonneg _)

private theorem contDiff_classicalWaveFourier (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    ContDiff ℝ ∞ (classicalWaveFourier m hm f) := by
  have hamp_cont : Continuous (fourierWaveAmp f) :=
    Complex.continuous_conj.comp (FourierTransform.fourierInv (toComplexSchwartz f)).continuous
  have heq : classicalWaveFourier m hm f =
      (VectorFourier.fourierIntegral Real.fourierChar (fourierShellMeasure m hm)
        fourierPairing.toLinearMap₁₂ (fourierWaveAmp f)) ∘
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm := by
    funext x
    unfold classicalWaveFourier VectorFourier.fourierIntegral fourierShellMeasure
    rw [Function.comp_apply, integral_map (massShellEmbed_continuous m hm).aemeasurable]
    · apply integral_congr_ae
      filter_upwards with p
      change Complex.exp ((2 * Real.pi *
        inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p) : ℝ) * Complex.I) *
          starRingEnd ℂ (massShellRestrictionFn m hm f p) =
        Real.fourierChar (-(fourierPairing (massShellEmbed m hm p) (WithLp.toLp 2 x))) •
          fourierWaveAmp f (massShellEmbed m hm p)
      change _ = Real.fourierChar (-(-inner ℝ (massShellEmbed m hm p) (WithLp.toLp 2 x))) •
        fourierWaveAmp f (massShellEmbed m hm p)
      rw [neg_neg, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
        real_inner_comm (massShellEmbed m hm p) (WithLp.toLp 2 x)]
      rfl
    · apply Continuous.aestronglyMeasurable
      exact (Real.continuous_fourierChar.comp
        ((fourierPairing.flip (WithLp.toLp 2 x)).continuous.neg)).smul hamp_cont
  rw [heq]
  exact (VectorFourier.contDiff_fourierIntegral fourierPairing
    (fun n _ => fourierWaveAmp_moment_integrable m hm f n)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff

private theorem contDiff_positiveFreqEval_I_restriction (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) :
    ContDiff ℝ ∞ (fun x : MinkowskiSpace =>
      positiveFreqEval m hm x (Complex.I • massShellRestriction m hm f)) := by
  have heq : (fun x : MinkowskiSpace =>
      positiveFreqEval m hm x (Complex.I • massShellRestriction m hm f)) =
      fun x => ((canonicalWaveScale : ℂ) * Complex.I) *
        Complex.conjCLE (classicalWaveFourier m hm f x) := by
    funext x
    exact positiveFreqEval_I_restriction m hm x f
  rw [heq]
  exact contDiff_const.mul (Complex.conjCLE.contDiff.comp (contDiff_classicalWaveFourier m hm f))

private theorem contDiff_positiveFreqDerivEval_I_restriction (m : ℝ) (hm : 0 < m)
    (a : Fin 4) (f : SchwartzSpace4) :
    ContDiff ℝ ∞ (fun x : MinkowskiSpace =>
      positiveFreqDerivEval m hm a x (Complex.I • massShellRestriction m hm f)) := by
  have heq : (fun x : MinkowskiSpace =>
      positiveFreqDerivEval m hm a x (Complex.I • massShellRestriction m hm f)) =
      fun x => positiveFreqEval m hm x
        (Complex.I • massShellRestriction m hm (PauliJordan.coordinateDeriv a f)) := by
    funext x
    exact positiveFreqDerivEval_eq_positiveFreqEval_coordinateDeriv m hm a x f
  rw [heq]
  exact contDiff_positiveFreqEval_I_restriction m hm (PauliJordan.coordinateDeriv a f)

private theorem bdd_positiveFreqEval_I_restriction (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    ∃ C : ℝ, ∀ x : MinkowskiSpace,
      ‖positiveFreqEval m hm x (Complex.I • massShellRestriction m hm f)‖ ≤ C := by
  refine ⟨|canonicalWaveScale| * ∫ p : PauliJordan.Momentum,
      ‖massShellRestrictionFn m hm f p‖ ∂(massShellMeasure m hm), fun x => ?_⟩
  rw [positiveFreqEval_I_restriction, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left (norm_classicalWaveFourier_le m hm f x) (abs_nonneg _)

private theorem bdd_positiveFreqDerivEval_I_restriction (m : ℝ) (hm : 0 < m)
    (a : Fin 4) (f : SchwartzSpace4) :
    ∃ C : ℝ, ∀ x : MinkowskiSpace,
      ‖positiveFreqDerivEval m hm a x (Complex.I • massShellRestriction m hm f)‖ ≤ C := by
  obtain ⟨C, hC⟩ := bdd_positiveFreqEval_I_restriction m hm (PauliJordan.coordinateDeriv a f)
  refine ⟨C, fun x => ?_⟩
  rw [positiveFreqDerivEval_eq_positiveFreqEval_coordinateDeriv]
  exact hC x

private theorem smear_positiveFreqEval (m : ℝ) (hm : 0 < m) (g f : SchwartzSpace4) :
    ∫ x : PauliJordan.Position,
        (g x : ℂ) * positiveFreqEval m hm (WithLp.ofLp x)
          (Complex.I • massShellRestriction m hm f) =
      inner ℂ (canonicalWaveScale • massShellRestriction m hm g)
        (Complex.I • massShellRestriction m hm f) := by
  let K : PauliJordan.Position → PauliJordan.Momentum → ℂ := fun x p =>
    (g x : ℂ) * modePlaneWave m hm (WithLp.ofLp x) p * massShellRestrictionFn m hm f p
  have hK_cont : Continuous (Function.uncurry K) := by
    have he : Continuous (fun z : PauliJordan.Position × PauliJordan.Momentum =>
        massShellEmbed m hm z.snd) := (massShellEmbed_continuous m hm).comp continuous_snd
    have hf : Continuous (fun z : PauliJordan.Position × PauliJordan.Momentum =>
        massShellRestrictionFn m hm f z.snd) :=
      (massShellRestrictionFn_continuous m hm f).comp continuous_snd
    have hg : Continuous (fun z : PauliJordan.Position × PauliJordan.Momentum => g z.fst) :=
      g.continuous.comp continuous_fst
    change Continuous (fun z : PauliJordan.Position × PauliJordan.Momentum =>
      (g z.fst : ℂ) * Complex.exp ((-(2 * Real.pi *
        inner ℝ z.fst (massShellEmbed m hm z.snd)) : ℝ) * Complex.I) *
        massShellRestrictionFn m hm f z.snd)
    fun_prop
  have hK_int : Integrable (Function.uncurry K) (volume.prod (massShellMeasure m hm)) := by
    have hprod : Integrable (fun z : PauliJordan.Position × PauliJordan.Momentum =>
        ‖g z.fst‖ * ‖massShellRestrictionFn m hm f z.snd‖)
        (volume.prod (massShellMeasure m hm)) :=
      (g.integrable.norm).mul_prod (PauliJordan.restriction_integrable m hm f).norm
    refine hprod.mono' hK_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [Function.uncurry, K, modePlaneWave]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hswap := integral_integral_swap hK_int
  have hx_eq (x : PauliJordan.Position) :
      (g x : ℂ) * positiveFreqEval m hm (WithLp.ofLp x)
        (Complex.I • massShellRestriction m hm f) =
      ((canonicalWaveScale : ℂ) * Complex.I) *
        ∫ p : PauliJordan.Momentum, K x p ∂(massShellMeasure m hm) := by
    rw [positiveFreqEval_I_restriction, classicalWaveFourier, ← integral_conj]
    rw [show (g x : ℂ) * ((canonicalWaveScale : ℂ) * Complex.I *
          ∫ p : PauliJordan.Momentum, starRingEnd ℂ (Complex.exp ((2 * Real.pi *
            inner ℝ (WithLp.toLp 2 (WithLp.ofLp x)) (massShellEmbed m hm p) : ℝ) * Complex.I) *
            starRingEnd ℂ (massShellRestrictionFn m hm f p)) ∂(massShellMeasure m hm)) =
        ((canonicalWaveScale : ℂ) * Complex.I) *
          ((g x : ℂ) * ∫ p : PauliJordan.Momentum, starRingEnd ℂ (Complex.exp ((2 * Real.pi *
            inner ℝ x (massShellEmbed m hm p) : ℝ) * Complex.I) *
            starRingEnd ℂ (massShellRestrictionFn m hm f p)) ∂(massShellMeasure m hm)) by ring]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [K, modePlaneWave]
    rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, ← Complex.exp_conj]
    have hexp : starRingEnd ℂ (((2 * Real.pi *
        inner ℝ x (massShellEmbed m hm p) : ℝ) : ℂ) * Complex.I) =
        ((-(2 * Real.pi * inner ℝ x (massShellEmbed m hm p)) : ℝ) : ℂ) * Complex.I := by
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    rw [hexp]
    ring
  have hp_eq (p : PauliJordan.Momentum) :
      (∫ x : PauliJordan.Position, K x p) =
        starRingEnd ℂ (massShellRestrictionFn m hm g p) * massShellRestrictionFn m hm f p := by
    have hg_conj : starRingEnd ℂ (massShellRestrictionFn m hm g p) =
        ∫ x : PauliJordan.Position, (g x : ℂ) * modePlaneWave m hm (WithLp.ofLp x) p := by
      unfold massShellRestrictionFn
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', ← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      change starRingEnd ℂ (Complex.exp ((2 * Real.pi *
        inner ℝ x (massShellEmbed m hm p) : ℝ) * Complex.I) * (g x : ℂ)) = _
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      unfold modePlaneWave
      have hexp : starRingEnd ℂ (((2 * Real.pi *
          inner ℝ x (massShellEmbed m hm p) : ℝ) : ℂ) * Complex.I) =
          ((-(2 * Real.pi * inner ℝ x (massShellEmbed m hm p)) : ℝ) : ℂ) * Complex.I := by
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast
        ring
      rw [hexp]
      ring
    rw [hg_conj, ← integral_mul_const]
  simp_rw [hx_eq]
  rw [integral_const_mul, hswap]
  simp_rw [hp_eq]
  rw [← PauliJordan.restriction_inner_eq_integral m hm g f,
    ← Complex.coe_smul canonicalWaveScale (massShellRestriction m hm g),
    inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  ring

private theorem smear_positiveFreqDerivEval (m : ℝ) (hm : 0 < m)
    (a : Fin 4) (g f : SchwartzSpace4) :
    ∫ x : PauliJordan.Position,
        (g x : ℂ) * positiveFreqDerivEval m hm a (WithLp.ofLp x)
          (Complex.I • massShellRestriction m hm f) =
      -(inner ℂ (canonicalWaveScale • massShellRestriction m hm (PauliJordan.coordinateDeriv a g))
        (Complex.I • massShellRestriction m hm f)) := by
  have heq : (fun x : PauliJordan.Position =>
      (g x : ℂ) * positiveFreqDerivEval m hm a (WithLp.ofLp x)
        (Complex.I • massShellRestriction m hm f)) =
      fun x => (g x : ℂ) * positiveFreqEval m hm (WithLp.ofLp x)
        (Complex.I • massShellRestriction m hm (PauliJordan.coordinateDeriv a f)) := by
    funext x
    rw [positiveFreqDerivEval_eq_positiveFreqEval_coordinateDeriv]
  rw [heq, smear_positiveFreqEval]
  rw [← Complex.coe_smul canonicalWaveScale (massShellRestriction m hm g),
    ← Complex.coe_smul canonicalWaveScale
      (massShellRestriction m hm (PauliJordan.coordinateDeriv a g)),
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    PauliJordan.restriction_inner_eq_integral, PauliJordan.restriction_inner_eq_integral,
    ← mul_neg, ← mul_neg, ← integral_neg]
  congr 2
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [PauliJordan.restriction_coordinateDeriv, PauliJordan.restriction_coordinateDeriv,
    map_mul, map_mul, map_neg, map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_ofReal]
  ring

private theorem integrable_smear_inner_fieldAnnihilateOp (m : ℝ) (hm : 0 < m)
    (g : SchwartzSpace4) (Ψ₁ Ψ₂ : coherentStateSpan m hm) :
    Integrable (fun x : PauliJordan.Position =>
      (g x : ℂ) * @inner ℂ (ScalarFockSpace m hm) _ Ψ₁.val
        (fieldAnnihilateOp m hm (WithLp.ofLp x) Ψ₂).val) := by
  refine coherentStateSpan_induction
    (P := fun Φ => Integrable (fun x : PauliJordan.Position =>
      (g x : ℂ) * @inner ℂ (ScalarFockSpace m hm) _ Ψ₁.val
        (fieldAnnihilateOp m hm (WithLp.ofLp x) Φ).val)) ?_ ?_ ?_ ?_ Ψ₂
  · intro f
    have hfun : (fun x : PauliJordan.Position =>
        (g x : ℂ) * @inner ℂ (ScalarFockSpace m hm) _ Ψ₁.val
          (fieldAnnihilateOp m hm (WithLp.ofLp x) (wedgeWeylVec m hm f)).val) =
        fun x => ((g x : ℂ) *
            positiveFreqEval m hm (WithLp.ofLp x) (Complex.I • massShellRestriction m hm f)) *
          @inner ℂ (ScalarFockSpace m hm) _ Ψ₁.val (wedgeWeylState m hm f) := by
      funext x
      rw [fieldAnnihilateOp_wedgeWeylVec]
      change (g x : ℂ) * @inner ℂ (ScalarFockSpace m hm) _ Ψ₁.val
        (positiveFreqEval m hm (WithLp.ofLp x) (Complex.I • massShellRestriction m hm f) •
          wedgeWeylState m hm f) = _
      rw [inner_smul_right]
      ring
    rw [hfun]
    obtain ⟨C, hC⟩ := bdd_positiveFreqEval_I_restriction m hm f
    have hcont : Continuous (fun x : PauliJordan.Position =>
        positiveFreqEval m hm (WithLp.ofLp x) (Complex.I • massShellRestriction m hm f)) :=
      (contDiff_positiveFreqEval_I_restriction m hm f).continuous.comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).continuous
    exact ((toComplexSchwartz g).integrable.bdd_mul hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hC (WithLp.ofLp x)) |>.congr
        (Filter.Eventually.of_forall fun x => mul_comm _ _)).mul_const _
  · have h0 : (fun x : PauliJordan.Position =>
        (g x : ℂ) * @inner ℂ (ScalarFockSpace m hm) _ Ψ₁.val
          (fieldAnnihilateOp m hm (WithLp.ofLp x) 0).val) = fun _ => 0 := by
      funext x
      rw [map_zero, ZeroMemClass.coe_zero, inner_zero_right, mul_zero]
    rw [h0]
    exact integrable_zero _ _ _
  · intro Φ₁ Φ₂ h1 h2
    have hadd : (fun x : PauliJordan.Position =>
        (g x : ℂ) * @inner ℂ (ScalarFockSpace m hm) _ Ψ₁.val
          (fieldAnnihilateOp m hm (WithLp.ofLp x) (Φ₁ + Φ₂)).val) =
        fun x =>
          (g x : ℂ) * @inner ℂ (ScalarFockSpace m hm) _ Ψ₁.val
            (fieldAnnihilateOp m hm (WithLp.ofLp x) Φ₁).val +
          (g x : ℂ) * @inner ℂ (ScalarFockSpace m hm) _ Ψ₁.val
            (fieldAnnihilateOp m hm (WithLp.ofLp x) Φ₂).val := by
      funext x
      rw [map_add, Submodule.coe_add, inner_add_right, mul_add]
    rw [hadd]
    exact h1.add h2
  · intro c Φ h1
    have hsm : (fun x : PauliJordan.Position =>
        (g x : ℂ) * @inner ℂ (ScalarFockSpace m hm) _ Ψ₁.val
          (fieldAnnihilateOp m hm (WithLp.ofLp x) (c • Φ)).val) =
        fun x => c * ((g x : ℂ) * @inner ℂ (ScalarFockSpace m hm) _ Ψ₁.val
          (fieldAnnihilateOp m hm (WithLp.ofLp x) Φ).val) := by
      funext x
      rw [map_smul, SetLike.val_smul, inner_smul_right]
      ring
    rw [hsm]
    exact h1.const_mul c

theorem smear_fieldAnnihilateOp_eq_annihilation (m : ℝ) (hm : 0 < m) (g : SchwartzSpace4)
    (Ψ₁ Ψ₂ : coherentStateSpan m hm) :
    ∫ x : PauliJordan.Position,
        (g x : ℂ) *
          @inner ℂ (ScalarFockSpace m hm) _ Ψ₁.val
            (fieldAnnihilateOp m hm (WithLp.ofLp x) Ψ₂).val =
      @inner ℂ (ScalarFockSpace m hm) _ Ψ₁.val
        (BoseFockSpace.annihilation (OneParticleSpace m hm)
          (canonicalWaveScale • massShellRestriction m hm g) Ψ₂.val) := by
  let v : OneParticleSpace m hm := canonicalWaveScale • massShellRestriction m hm g
  refine coherentStateSpan_induction
    (P := fun Φ =>
      ∫ x : PauliJordan.Position,
          (g x : ℂ) *
            @inner ℂ (ScalarFockSpace m hm) _ Ψ₁.val
              (fieldAnnihilateOp m hm (WithLp.ofLp x) Φ).val =
        @inner ℂ (ScalarFockSpace m hm) _ Ψ₁.val
          (BoseFockSpace.annihilation (OneParticleSpace m hm) v Φ.val)) ?_ ?_ ?_ ?_ Ψ₂
  · intro f
    have hfun : (fun x : PauliJordan.Position =>
        (g x : ℂ) * @inner ℂ (ScalarFockSpace m hm) _ Ψ₁.val
          (fieldAnnihilateOp m hm (WithLp.ofLp x) (wedgeWeylVec m hm f)).val) =
        fun x => ((g x : ℂ) *
            positiveFreqEval m hm (WithLp.ofLp x) (Complex.I • massShellRestriction m hm f)) *
          @inner ℂ (ScalarFockSpace m hm) _ Ψ₁.val (wedgeWeylState m hm f) := by
      funext x
      rw [fieldAnnihilateOp_wedgeWeylVec]
      change (g x : ℂ) * @inner ℂ (ScalarFockSpace m hm) _ Ψ₁.val
        (positiveFreqEval m hm (WithLp.ofLp x) (Complex.I • massShellRestriction m hm f) •
          wedgeWeylState m hm f) = _
      rw [inner_smul_right]
      ring
    rw [hfun, integral_mul_const, smear_positiveFreqEval]
    change inner ℂ v (Complex.I • massShellRestriction m hm f) *
        @inner ℂ (ScalarFockSpace m hm) _ Ψ₁.val (wedgeWeylState m hm f) =
      @inner ℂ (ScalarFockSpace m hm) _ Ψ₁.val
        (BoseFockSpace.annihilation (OneParticleSpace m hm) v (wedgeWeylState m hm f))
    rw [annihilation_wedgeWeylState]
    symm
    exact inner_smul_right _ _ _
  · change (∫ x : PauliJordan.Position, (g x : ℂ) *
        @inner ℂ (ScalarFockSpace m hm) _ Ψ₁.val (fieldAnnihilateOp m hm (WithLp.ofLp x) 0).val) =
      @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _ (toFock m hm Ψ₁.val)
        (BoseFockSpace.annihilation (OneParticleSpace m hm) v 0)
    rw [BoseFockSpace.annihilation_zero, inner_zero_right]
    simp
  · intro Φ₁ Φ₂ h1 h2
    have hadd : (fun x : PauliJordan.Position =>
        (g x : ℂ) * @inner ℂ (ScalarFockSpace m hm) _ Ψ₁.val
          (fieldAnnihilateOp m hm (WithLp.ofLp x) (Φ₁ + Φ₂)).val) =
        fun x =>
          (g x : ℂ) * @inner ℂ (ScalarFockSpace m hm) _ Ψ₁.val
            (fieldAnnihilateOp m hm (WithLp.ofLp x) Φ₁).val +
          (g x : ℂ) * @inner ℂ (ScalarFockSpace m hm) _ Ψ₁.val
            (fieldAnnihilateOp m hm (WithLp.ofLp x) Φ₂).val := by
      funext x
      rw [map_add, Submodule.coe_add, inner_add_right, mul_add]
    rw [hadd, integral_add (integrable_smear_inner_fieldAnnihilateOp m hm g Ψ₁ Φ₁)
      (integrable_smear_inner_fieldAnnihilateOp m hm g Ψ₁ Φ₂), h1, h2]
    change @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _ (toFock m hm Ψ₁.val)
          (BoseFockSpace.annihilation (OneParticleSpace m hm) v (toFock m hm Φ₁.val)) +
        @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _ (toFock m hm Ψ₁.val)
          (BoseFockSpace.annihilation (OneParticleSpace m hm) v (toFock m hm Φ₂.val)) =
      @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _ (toFock m hm Ψ₁.val)
        (BoseFockSpace.annihilation (OneParticleSpace m hm) v
          (toFock m hm Φ₁.val + toFock m hm Φ₂.val))
    rw [annihilation_add_of_dom v (inFockOpDomain_of_coherentStateSpan Φ₁)
      (inFockOpDomain_of_coherentStateSpan Φ₂), inner_add_right]
  · intro c Φ h1
    have hsm : (fun x : PauliJordan.Position =>
        (g x : ℂ) * @inner ℂ (ScalarFockSpace m hm) _ Ψ₁.val
          (fieldAnnihilateOp m hm (WithLp.ofLp x) (c • Φ)).val) =
        fun x => c * ((g x : ℂ) * @inner ℂ (ScalarFockSpace m hm) _ Ψ₁.val
          (fieldAnnihilateOp m hm (WithLp.ofLp x) Φ).val) := by
      funext x
      rw [map_smul, SetLike.val_smul, inner_smul_right]
      ring
    rw [hsm, integral_const_mul, h1]
    change c * @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _ (toFock m hm Ψ₁.val)
        (BoseFockSpace.annihilation (OneParticleSpace m hm) v (toFock m hm Φ.val)) =
      @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _ (toFock m hm Ψ₁.val)
        (BoseFockSpace.annihilation (OneParticleSpace m hm) v (c • toFock m hm Φ.val))
    rw [annihilation_smul_of_dom v c (inFockOpDomain_of_coherentStateSpan Φ), inner_smul_right]

theorem smear_fieldForm_eq_segalField (m : ℝ) (hm : 0 < m) (g : SchwartzSpace4)
    (Ψ₁ Ψ₂ : coherentStateSpan m hm) :
    ∫ x : PauliJordan.Position,
        (g x : ℂ) *
          (@inner ℂ (ScalarFockSpace m hm) _
              (fieldAnnihilateOp m hm (WithLp.ofLp x) Ψ₁).val Ψ₂.val +
            @inner ℂ (ScalarFockSpace m hm) _ Ψ₁.val
              (fieldAnnihilateOp m hm (WithLp.ofLp x) Ψ₂).val) =
      @inner ℂ (ScalarFockSpace m hm) _ Ψ₁.val
        (BoseFockSpace.segalField
          (canonicalWaveScale • massShellRestriction m hm g) Ψ₂.val) := by
  let v : OneParticleSpace m hm := canonicalWaveScale • massShellRestriction m hm g
  have h1_eq : (fun x : PauliJordan.Position =>
      (g x : ℂ) * @inner ℂ (ScalarFockSpace m hm) _
        (fieldAnnihilateOp m hm (WithLp.ofLp x) Ψ₁).val Ψ₂.val) =
      fun x => starRingEnd ℂ ((g x : ℂ) * @inner ℂ (ScalarFockSpace m hm) _ Ψ₂.val
        (fieldAnnihilateOp m hm (WithLp.ofLp x) Ψ₁).val) := by
    funext x
    rw [map_mul, Complex.conj_ofReal, inner_conj_symm]
  have hint1 : Integrable (fun x : PauliJordan.Position =>
      (g x : ℂ) * @inner ℂ (ScalarFockSpace m hm) _
        (fieldAnnihilateOp m hm (WithLp.ofLp x) Ψ₁).val Ψ₂.val) := by
    rw [h1_eq]
    exact Complex.conjCLE.toContinuousLinearMap.integrable_comp
      (integrable_smear_inner_fieldAnnihilateOp m hm g Ψ₂ Ψ₁)
  have hint2 := integrable_smear_inner_fieldAnnihilateOp m hm g Ψ₁ Ψ₂
  have hsplit : (fun x : PauliJordan.Position =>
      (g x : ℂ) *
        (@inner ℂ (ScalarFockSpace m hm) _
            (fieldAnnihilateOp m hm (WithLp.ofLp x) Ψ₁).val Ψ₂.val +
          @inner ℂ (ScalarFockSpace m hm) _ Ψ₁.val
            (fieldAnnihilateOp m hm (WithLp.ofLp x) Ψ₂).val)) =
      fun x =>
        (g x : ℂ) * @inner ℂ (ScalarFockSpace m hm) _
            (fieldAnnihilateOp m hm (WithLp.ofLp x) Ψ₁).val Ψ₂.val +
        (g x : ℂ) * @inner ℂ (ScalarFockSpace m hm) _ Ψ₁.val
            (fieldAnnihilateOp m hm (WithLp.ofLp x) Ψ₂).val := by
    funext x
    ring
  rw [hsplit, integral_add hint1 hint2, h1_eq, integral_conj,
    smear_fieldAnnihilateOp_eq_annihilation m hm g Ψ₂ Ψ₁,
    smear_fieldAnnihilateOp_eq_annihilation m hm g Ψ₁ Ψ₂]
  change starRingEnd ℂ (@inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _ (toFock m hm Ψ₂.val)
        (BoseFockSpace.annihilation (OneParticleSpace m hm) v (toFock m hm Ψ₁.val))) +
      @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _ (toFock m hm Ψ₁.val)
        (BoseFockSpace.annihilation (OneParticleSpace m hm) v (toFock m hm Ψ₂.val)) =
    @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _ (toFock m hm Ψ₁.val)
      (BoseFockSpace.annihilation (OneParticleSpace m hm) v (toFock m hm Ψ₂.val) +
        BoseFockSpace.creation (OneParticleSpace m hm) v (toFock m hm Ψ₂.val))
  rw [inner_conj_symm,
    annihilation_adjoint_of_dom v (inFockOpDomain_of_coherentStateSpan Ψ₁)
      (inFockOpDomain_of_coherentStateSpan Ψ₂),
    inner_add_right, add_comm]

private theorem normalOrderedFieldProd_wedgeWeylVec (m : ℝ) (hm : 0 < m)
    (x y : MinkowskiSpace) (f₁ f₂ : SchwartzSpace4) :
    normalOrderedFieldProd m hm x y (wedgeWeylVec m hm f₁) (wedgeWeylVec m hm f₂) =
      coherentTransitionField m hm f₁ f₂ x * coherentTransitionField m hm f₁ f₂ y *
        @inner ℂ (ScalarFockSpace m hm) _ (wedgeWeylState m hm f₁) (wedgeWeylState m hm f₂) := by
  unfold normalOrderedFieldProd normalOrderedBilinear coherentTransitionField
  simp only [LinearMap.coe_mk, AddHom.coe_mk, fieldAnnihilateOp_wedgeWeylVec, map_smul,
    SetLike.val_smul, inner_smul_left, inner_smul_right]
  dsimp only [wedgeWeylVec]
  ring

private theorem normalOrderedDerivProd_wedgeWeylVec (m : ℝ) (hm : 0 < m)
    (a b : Fin 4) (x y : MinkowskiSpace) (f₁ f₂ : SchwartzSpace4) :
    normalOrderedDerivProd m hm a b x y (wedgeWeylVec m hm f₁) (wedgeWeylVec m hm f₂) =
      coherentTransitionFieldDeriv m hm a f₁ f₂ x *
        coherentTransitionFieldDeriv m hm b f₁ f₂ y *
        @inner ℂ (ScalarFockSpace m hm) _ (wedgeWeylState m hm f₁) (wedgeWeylState m hm f₂) := by
  unfold normalOrderedDerivProd normalOrderedBilinear coherentTransitionFieldDeriv
  simp only [LinearMap.coe_mk, AddHom.coe_mk, fieldDerivAnnihilateOp_wedgeWeylVec, map_smul,
    SetLike.val_smul, inner_smul_left, inner_smul_right]
  dsimp only [wedgeWeylVec]
  ring

private theorem contDiff_and_bdd_normalOrderedFieldProd (m : ℝ) (hm : 0 < m)
    (Ψ₁ Ψ₂ : coherentStateSpan m hm) :
    ContDiff ℝ ∞ (fun p : MinkowskiSpace × MinkowskiSpace =>
      normalOrderedFieldProd m hm p.fst p.snd Ψ₁ Ψ₂) ∧
    ∃ C : ℝ, ∀ x y : MinkowskiSpace,
      ‖normalOrderedFieldProd m hm x y Ψ₁ Ψ₂‖ ≤ C := by
  refine coherentStateSpan_induction
    (P := fun Φ₁ =>
      ContDiff ℝ ∞ (fun p : MinkowskiSpace × MinkowskiSpace =>
        normalOrderedFieldProd m hm p.fst p.snd Φ₁ Ψ₂) ∧
      ∃ C : ℝ, ∀ x y : MinkowskiSpace,
        ‖normalOrderedFieldProd m hm x y Φ₁ Ψ₂‖ ≤ C) ?_ ?_ ?_ ?_ Ψ₁
  · intro f₁
    refine coherentStateSpan_induction
      (P := fun Φ₂ =>
        ContDiff ℝ ∞ (fun p : MinkowskiSpace × MinkowskiSpace =>
          normalOrderedFieldProd m hm p.fst p.snd (wedgeWeylVec m hm f₁) Φ₂) ∧
        ∃ C : ℝ, ∀ x y : MinkowskiSpace,
          ‖normalOrderedFieldProd m hm x y (wedgeWeylVec m hm f₁) Φ₂‖ ≤ C) ?_ ?_ ?_ ?_ Ψ₂
    · intro f₂
      have hfun : (fun p : MinkowskiSpace × MinkowskiSpace =>
          normalOrderedFieldProd m hm p.fst p.snd (wedgeWeylVec m hm f₁) (wedgeWeylVec m hm f₂)) =
          fun p => coherentTransitionField m hm f₁ f₂ p.fst *
            coherentTransitionField m hm f₁ f₂ p.snd *
            @inner ℂ (ScalarFockSpace m hm) _
              (wedgeWeylState m hm f₁) (wedgeWeylState m hm f₂) := by
        funext p
        exact normalOrderedFieldProd_wedgeWeylVec m hm p.fst p.snd f₁ f₂
      have hcd : ContDiff ℝ ∞ (coherentTransitionField m hm f₁ f₂) :=
        (Complex.conjCLE.contDiff.comp (contDiff_positiveFreqEval_I_restriction m hm f₁)).add
          (contDiff_positiveFreqEval_I_restriction m hm f₂)
      obtain ⟨C₁, hC₁⟩ := bdd_positiveFreqEval_I_restriction m hm f₁
      obtain ⟨C₂, hC₂⟩ := bdd_positiveFreqEval_I_restriction m hm f₂
      have hbd (z : MinkowskiSpace) :
          ‖coherentTransitionField m hm f₁ f₂ z‖ ≤ max C₁ 0 + max C₂ 0 := by
        unfold coherentTransitionField
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_conj]
        exact add_le_add ((hC₁ z).trans (le_max_left _ _)) ((hC₂ z).trans (le_max_left _ _))
      have hMnn : 0 ≤ max C₁ 0 + max C₂ 0 := add_nonneg (le_max_right _ _) (le_max_right _ _)
      refine ⟨?_, (max C₁ 0 + max C₂ 0) ^ 2 *
          ‖@inner ℂ (ScalarFockSpace m hm) _
            (wedgeWeylState m hm f₁) (wedgeWeylState m hm f₂)‖, fun x y => ?_⟩
      · rw [hfun]
        exact ((hcd.comp contDiff_fst).mul (hcd.comp contDiff_snd)).mul contDiff_const
      · rw [normalOrderedFieldProd_wedgeWeylVec, norm_mul, norm_mul]
        have hxy : ‖coherentTransitionField m hm f₁ f₂ x‖ *
            ‖coherentTransitionField m hm f₁ f₂ y‖ ≤ (max C₁ 0 + max C₂ 0) ^ 2 := by
          rw [sq]
          exact mul_le_mul (hbd x) (hbd y) (norm_nonneg _) hMnn
        exact mul_le_mul_of_nonneg_right hxy (norm_nonneg _)
    · refine ⟨by simp [contDiff_const], 0, fun x y => by simp⟩
    · intro Φ₂ Φ₂' ⟨hcd1, C₁, hC₁⟩ ⟨hcd2, C₂, hC₂⟩
      refine ⟨?_, C₁ + C₂, fun x y => ?_⟩
      · have hfun : (fun p : MinkowskiSpace × MinkowskiSpace =>
            normalOrderedFieldProd m hm p.fst p.snd (wedgeWeylVec m hm f₁) (Φ₂ + Φ₂')) =
            fun p => normalOrderedFieldProd m hm p.fst p.snd (wedgeWeylVec m hm f₁) Φ₂ +
              normalOrderedFieldProd m hm p.fst p.snd (wedgeWeylVec m hm f₁) Φ₂' := by
          funext p; rw [map_add]
        rw [hfun]
        exact hcd1.add hcd2
      · rw [map_add]
        exact (norm_add_le _ _).trans (add_le_add (hC₁ x y) (hC₂ x y))
    · intro c Φ₂ ⟨hcd, C, hC⟩
      refine ⟨?_, ‖c‖ * max C 0, fun x y => ?_⟩
      · have hfun : (fun p : MinkowskiSpace × MinkowskiSpace =>
            normalOrderedFieldProd m hm p.fst p.snd (wedgeWeylVec m hm f₁) (c • Φ₂)) =
            fun p => c * normalOrderedFieldProd m hm p.fst p.snd (wedgeWeylVec m hm f₁) Φ₂ := by
          funext p; rw [map_smul, smul_eq_mul]
        rw [hfun]
        exact contDiff_const.mul hcd
      · rw [map_smul, smul_eq_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left ((hC x y).trans (le_max_left _ _)) (norm_nonneg c)
  · refine ⟨by simp [contDiff_const], 0, fun x y => by simp⟩
  · intro Φ₁ Φ₁' ⟨hcd1, C₁, hC₁⟩ ⟨hcd2, C₂, hC₂⟩
    refine ⟨?_, C₁ + C₂, fun x y => ?_⟩
    · have hfun : (fun p : MinkowskiSpace × MinkowskiSpace =>
          normalOrderedFieldProd m hm p.fst p.snd (Φ₁ + Φ₁') Ψ₂) =
          fun p => normalOrderedFieldProd m hm p.fst p.snd Φ₁ Ψ₂ +
            normalOrderedFieldProd m hm p.fst p.snd Φ₁' Ψ₂ := by
        funext p; rw [map_add, LinearMap.add_apply]
      rw [hfun]
      exact hcd1.add hcd2
    · rw [map_add, LinearMap.add_apply]
      exact (norm_add_le _ _).trans (add_le_add (hC₁ x y) (hC₂ x y))
  · intro c Φ₁ ⟨hcd, C, hC⟩
    refine ⟨?_, ‖c‖ * max C 0, fun x y => ?_⟩
    · have hfun : (fun p : MinkowskiSpace × MinkowskiSpace =>
          normalOrderedFieldProd m hm p.fst p.snd (c • Φ₁) Ψ₂) =
          fun p => starRingEnd ℂ c * normalOrderedFieldProd m hm p.fst p.snd Φ₁ Ψ₂ := by
        funext p; rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
      rw [hfun]
      exact contDiff_const.mul hcd
    · rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left ((hC x y).trans (le_max_left _ _)) (norm_nonneg c)

private theorem contDiff_and_bdd_normalOrderedDerivProd (m : ℝ) (hm : 0 < m)
    (a b : Fin 4) (Ψ₁ Ψ₂ : coherentStateSpan m hm) :
    ContDiff ℝ ∞ (fun p : MinkowskiSpace × MinkowskiSpace =>
      normalOrderedDerivProd m hm a b p.fst p.snd Ψ₁ Ψ₂) ∧
    ∃ C : ℝ, ∀ x y : MinkowskiSpace,
      ‖normalOrderedDerivProd m hm a b x y Ψ₁ Ψ₂‖ ≤ C := by
  refine coherentStateSpan_induction
    (P := fun Φ₁ =>
      ContDiff ℝ ∞ (fun p : MinkowskiSpace × MinkowskiSpace =>
        normalOrderedDerivProd m hm a b p.fst p.snd Φ₁ Ψ₂) ∧
      ∃ C : ℝ, ∀ x y : MinkowskiSpace,
        ‖normalOrderedDerivProd m hm a b x y Φ₁ Ψ₂‖ ≤ C) ?_ ?_ ?_ ?_ Ψ₁
  · intro f₁
    refine coherentStateSpan_induction
      (P := fun Φ₂ =>
        ContDiff ℝ ∞ (fun p : MinkowskiSpace × MinkowskiSpace =>
          normalOrderedDerivProd m hm a b p.fst p.snd (wedgeWeylVec m hm f₁) Φ₂) ∧
        ∃ C : ℝ, ∀ x y : MinkowskiSpace,
          ‖normalOrderedDerivProd m hm a b x y (wedgeWeylVec m hm f₁) Φ₂‖ ≤ C) ?_ ?_ ?_ ?_ Ψ₂
    · intro f₂
      have hfun : (fun p : MinkowskiSpace × MinkowskiSpace =>
          normalOrderedDerivProd m hm a b p.fst p.snd
            (wedgeWeylVec m hm f₁) (wedgeWeylVec m hm f₂)) =
          fun p => coherentTransitionFieldDeriv m hm a f₁ f₂ p.fst *
            coherentTransitionFieldDeriv m hm b f₁ f₂ p.snd *
            @inner ℂ (ScalarFockSpace m hm) _
              (wedgeWeylState m hm f₁) (wedgeWeylState m hm f₂) := by
        funext p
        exact normalOrderedDerivProd_wedgeWeylVec m hm a b p.fst p.snd f₁ f₂
      have hcdA : ContDiff ℝ ∞ (coherentTransitionFieldDeriv m hm a f₁ f₂) :=
        (Complex.conjCLE.contDiff.comp (contDiff_positiveFreqDerivEval_I_restriction m hm a f₁)).add
          (contDiff_positiveFreqDerivEval_I_restriction m hm a f₂)
      have hcdB : ContDiff ℝ ∞ (coherentTransitionFieldDeriv m hm b f₁ f₂) :=
        (Complex.conjCLE.contDiff.comp (contDiff_positiveFreqDerivEval_I_restriction m hm b f₁)).add
          (contDiff_positiveFreqDerivEval_I_restriction m hm b f₂)
      obtain ⟨Ca1, hCa1⟩ := bdd_positiveFreqDerivEval_I_restriction m hm a f₁
      obtain ⟨Ca2, hCa2⟩ := bdd_positiveFreqDerivEval_I_restriction m hm a f₂
      obtain ⟨Cb1, hCb1⟩ := bdd_positiveFreqDerivEval_I_restriction m hm b f₁
      obtain ⟨Cb2, hCb2⟩ := bdd_positiveFreqDerivEval_I_restriction m hm b f₂
      let Ma : ℝ := max Ca1 0 + max Ca2 0
      let Mb : ℝ := max Cb1 0 + max Cb2 0
      have hMa_nn : 0 ≤ Ma := add_nonneg (le_max_right _ _) (le_max_right _ _)
      have hbdA (z : MinkowskiSpace) : ‖coherentTransitionFieldDeriv m hm a f₁ f₂ z‖ ≤ Ma := by
        unfold coherentTransitionFieldDeriv
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_conj]
        exact add_le_add ((hCa1 z).trans (le_max_left _ _)) ((hCa2 z).trans (le_max_left _ _))
      have hbdB (z : MinkowskiSpace) : ‖coherentTransitionFieldDeriv m hm b f₁ f₂ z‖ ≤ Mb := by
        unfold coherentTransitionFieldDeriv
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_conj]
        exact add_le_add ((hCb1 z).trans (le_max_left _ _)) ((hCb2 z).trans (le_max_left _ _))
      refine ⟨?_, (Ma * Mb) *
          ‖@inner ℂ (ScalarFockSpace m hm) _
            (wedgeWeylState m hm f₁) (wedgeWeylState m hm f₂)‖, fun x y => ?_⟩
      · rw [hfun]
        exact ((hcdA.comp contDiff_fst).mul (hcdB.comp contDiff_snd)).mul contDiff_const
      · rw [normalOrderedDerivProd_wedgeWeylVec, norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hbdA x) (hbdB y) (norm_nonneg _) hMa_nn) (norm_nonneg _)
    · refine ⟨by simp [contDiff_const], 0, fun x y => by simp⟩
    · intro Φ₂ Φ₂' ⟨hcd1, C₁, hC₁⟩ ⟨hcd2, C₂, hC₂⟩
      refine ⟨?_, C₁ + C₂, fun x y => ?_⟩
      · have hfun : (fun p : MinkowskiSpace × MinkowskiSpace =>
            normalOrderedDerivProd m hm a b p.fst p.snd (wedgeWeylVec m hm f₁) (Φ₂ + Φ₂')) =
            fun p => normalOrderedDerivProd m hm a b p.fst p.snd (wedgeWeylVec m hm f₁) Φ₂ +
              normalOrderedDerivProd m hm a b p.fst p.snd (wedgeWeylVec m hm f₁) Φ₂' := by
          funext p; rw [map_add]
        rw [hfun]
        exact hcd1.add hcd2
      · rw [map_add]
        exact (norm_add_le _ _).trans (add_le_add (hC₁ x y) (hC₂ x y))
    · intro c Φ₂ ⟨hcd, C, hC⟩
      refine ⟨?_, ‖c‖ * max C 0, fun x y => ?_⟩
      · have hfun : (fun p : MinkowskiSpace × MinkowskiSpace =>
            normalOrderedDerivProd m hm a b p.fst p.snd (wedgeWeylVec m hm f₁) (c • Φ₂)) =
            fun p => c * normalOrderedDerivProd m hm a b p.fst p.snd (wedgeWeylVec m hm f₁) Φ₂ := by
          funext p; rw [map_smul, smul_eq_mul]
        rw [hfun]
        exact contDiff_const.mul hcd
      · rw [map_smul, smul_eq_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left ((hC x y).trans (le_max_left _ _)) (norm_nonneg c)
  · refine ⟨by simp [contDiff_const], 0, fun x y => by simp⟩
  · intro Φ₁ Φ₁' ⟨hcd1, C₁, hC₁⟩ ⟨hcd2, C₂, hC₂⟩
    refine ⟨?_, C₁ + C₂, fun x y => ?_⟩
    · have hfun : (fun p : MinkowskiSpace × MinkowskiSpace =>
          normalOrderedDerivProd m hm a b p.fst p.snd (Φ₁ + Φ₁') Ψ₂) =
          fun p => normalOrderedDerivProd m hm a b p.fst p.snd Φ₁ Ψ₂ +
            normalOrderedDerivProd m hm a b p.fst p.snd Φ₁' Ψ₂ := by
        funext p; rw [map_add, LinearMap.add_apply]
      rw [hfun]
      exact hcd1.add hcd2
    · rw [map_add, LinearMap.add_apply]
      exact (norm_add_le _ _).trans (add_le_add (hC₁ x y) (hC₂ x y))
  · intro c Φ₁ ⟨hcd, C, hC⟩
    refine ⟨?_, ‖c‖ * max C 0, fun x y => ?_⟩
    · have hfun : (fun p : MinkowskiSpace × MinkowskiSpace =>
          normalOrderedDerivProd m hm a b p.fst p.snd (c • Φ₁) Ψ₂) =
          fun p => starRingEnd ℂ c * normalOrderedDerivProd m hm a b p.fst p.snd Φ₁ Ψ₂ := by
        funext p; rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
      rw [hfun]
      exact contDiff_const.mul hcd
    · rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left ((hC x y).trans (le_max_left _ _)) (norm_nonneg c)

private theorem integrable_smear_two_of_cont_bdd {K : MinkowskiSpace → MinkowskiSpace → ℂ}
    (hcont : Continuous (fun p : MinkowskiSpace × MinkowskiSpace => K p.fst p.snd))
    (hbdd : ∃ C : ℝ, ∀ x y : MinkowskiSpace, ‖K x y‖ ≤ C)
    (g₁ g₂ : SchwartzSpace4) :
    Integrable (fun p : PauliJordan.Position × PauliJordan.Position =>
      (g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) * K (WithLp.ofLp p.fst) (WithLp.ofLp p.snd)) := by
  obtain ⟨C, hC⟩ := hbdd
  have he : Continuous (fun p : PauliJordan.Position × PauliJordan.Position =>
      (WithLp.ofLp p.fst, WithLp.ofLp p.snd)) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).continuous.comp continuous_fst).prodMk
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).continuous.comp continuous_snd)
  have hKc : Continuous (fun p : PauliJordan.Position × PauliJordan.Position =>
      K (WithLp.ofLp p.fst) (WithLp.ofLp p.snd)) := hcont.comp he
  have hprod : Integrable (fun p : PauliJordan.Position × PauliJordan.Position =>
      (g₁ p.fst : ℂ) * (g₂ p.snd : ℂ)) :=
    (toComplexSchwartz g₁).integrable.mul_prod (toComplexSchwartz g₂).integrable
  exact (hprod.bdd_mul hKc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => hC (WithLp.ofLp p.fst) (WithLp.ofLp p.snd))).congr
    (Filter.Eventually.of_forall fun p => mul_comm _ _)

private theorem wickSubtractedSegalForm_zero_right (m : ℝ) (hm : 0 < m)
    (g₁ g₂ : SchwartzSpace4) (Ψ₁ : ScalarFockSpace m hm) :
    wickSubtractedSegalForm m hm g₁ g₂ Ψ₁ 0 = 0 := by
  unfold wickSubtractedSegalForm
  dsimp only
  change @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _
        (BoseFockSpace.segalField _ (toFock m hm Ψ₁)) (BoseFockSpace.segalField _ 0) -
      _ * @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _ (toFock m hm Ψ₁) 0 = 0
  rw [BoseFockSpace.segalField_map_zero, inner_zero_right, inner_zero_right, mul_zero, sub_self]

private theorem wickSubtractedSegalForm_zero_left (m : ℝ) (hm : 0 < m)
    (g₁ g₂ : SchwartzSpace4) (Ψ₂ : ScalarFockSpace m hm) :
    wickSubtractedSegalForm m hm g₁ g₂ 0 Ψ₂ = 0 := by
  unfold wickSubtractedSegalForm
  dsimp only
  change @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _
        (BoseFockSpace.segalField _ 0) (BoseFockSpace.segalField _ (toFock m hm Ψ₂)) -
      _ * @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _ 0 (toFock m hm Ψ₂) = 0
  rw [BoseFockSpace.segalField_map_zero, inner_zero_left, inner_zero_left, mul_zero, sub_self]

private theorem wickSubtractedSegalForm_add_right (m : ℝ) (hm : 0 < m)
    (g₁ g₂ : SchwartzSpace4) (Ψ₁ : ScalarFockSpace m hm)
    (Φ₂ Φ₂' : coherentStateSpan m hm) :
    wickSubtractedSegalForm m hm g₁ g₂ Ψ₁ (Φ₂.val + Φ₂'.val) =
      wickSubtractedSegalForm m hm g₁ g₂ Ψ₁ Φ₂.val +
        wickSubtractedSegalForm m hm g₁ g₂ Ψ₁ Φ₂'.val := by
  unfold wickSubtractedSegalForm
  dsimp only
  let v₁ : OneParticleSpace m hm := canonicalWaveScale • massShellRestriction m hm g₁
  let v₂ : OneParticleSpace m hm := canonicalWaveScale • massShellRestriction m hm g₂
  let vac2 : ℂ := @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _
    (BoseFockSpace.vacuum (OneParticleSpace m hm))
    (BoseFockSpace.segalField v₁
      (BoseFockSpace.segalField v₂ (BoseFockSpace.vacuum (OneParticleSpace m hm))))
  change @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _
        (BoseFockSpace.segalField v₁ (toFock m hm Ψ₁))
        (BoseFockSpace.segalField v₂ (toFock m hm Φ₂.val + toFock m hm Φ₂'.val)) -
      vac2 * @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _
        (toFock m hm Ψ₁) (toFock m hm Φ₂.val + toFock m hm Φ₂'.val) =
    (@inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _
        (BoseFockSpace.segalField v₁ (toFock m hm Ψ₁))
        (BoseFockSpace.segalField v₂ (toFock m hm Φ₂.val)) -
      vac2 * @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _
        (toFock m hm Ψ₁) (toFock m hm Φ₂.val)) +
    (@inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _
        (BoseFockSpace.segalField v₁ (toFock m hm Ψ₁))
        (BoseFockSpace.segalField v₂ (toFock m hm Φ₂'.val)) -
      vac2 * @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _
        (toFock m hm Ψ₁) (toFock m hm Φ₂'.val))
  rw [segalField_add_of_dom v₂ (inFockOpDomain_of_coherentStateSpan Φ₂)
      (inFockOpDomain_of_coherentStateSpan Φ₂'),
    inner_add_right, inner_add_right]
  ring

private theorem wickSubtractedSegalForm_smul_right (m : ℝ) (hm : 0 < m)
    (g₁ g₂ : SchwartzSpace4) (Ψ₁ : ScalarFockSpace m hm)
    (c : ℂ) (Φ₂ : coherentStateSpan m hm) :
    wickSubtractedSegalForm m hm g₁ g₂ Ψ₁ (c • Φ₂.val) =
      c * wickSubtractedSegalForm m hm g₁ g₂ Ψ₁ Φ₂.val := by
  unfold wickSubtractedSegalForm
  dsimp only
  let v₁ : OneParticleSpace m hm := canonicalWaveScale • massShellRestriction m hm g₁
  let v₂ : OneParticleSpace m hm := canonicalWaveScale • massShellRestriction m hm g₂
  let vac2 : ℂ := @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _
    (BoseFockSpace.vacuum (OneParticleSpace m hm))
    (BoseFockSpace.segalField v₁
      (BoseFockSpace.segalField v₂ (BoseFockSpace.vacuum (OneParticleSpace m hm))))
  change @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _
        (BoseFockSpace.segalField v₁ (toFock m hm Ψ₁))
        (BoseFockSpace.segalField v₂ (c • toFock m hm Φ₂.val)) -
      vac2 * @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _
        (toFock m hm Ψ₁) (c • toFock m hm Φ₂.val) =
    c * (@inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _
        (BoseFockSpace.segalField v₁ (toFock m hm Ψ₁))
        (BoseFockSpace.segalField v₂ (toFock m hm Φ₂.val)) -
      vac2 * @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _
        (toFock m hm Ψ₁) (toFock m hm Φ₂.val))
  rw [segalField_smul_of_dom v₂ c (inFockOpDomain_of_coherentStateSpan Φ₂),
    inner_smul_right, inner_smul_right]
  ring

private theorem wickSubtractedSegalForm_add_left (m : ℝ) (hm : 0 < m)
    (g₁ g₂ : SchwartzSpace4) (Φ₁ Φ₁' : coherentStateSpan m hm)
    (Ψ₂ : ScalarFockSpace m hm) :
    wickSubtractedSegalForm m hm g₁ g₂ (Φ₁.val + Φ₁'.val) Ψ₂ =
      wickSubtractedSegalForm m hm g₁ g₂ Φ₁.val Ψ₂ +
        wickSubtractedSegalForm m hm g₁ g₂ Φ₁'.val Ψ₂ := by
  unfold wickSubtractedSegalForm
  dsimp only
  let v₁ : OneParticleSpace m hm := canonicalWaveScale • massShellRestriction m hm g₁
  let v₂ : OneParticleSpace m hm := canonicalWaveScale • massShellRestriction m hm g₂
  let vac2 : ℂ := @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _
    (BoseFockSpace.vacuum (OneParticleSpace m hm))
    (BoseFockSpace.segalField v₁
      (BoseFockSpace.segalField v₂ (BoseFockSpace.vacuum (OneParticleSpace m hm))))
  change @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _
        (BoseFockSpace.segalField v₁ (toFock m hm Φ₁.val + toFock m hm Φ₁'.val))
        (BoseFockSpace.segalField v₂ (toFock m hm Ψ₂)) -
      vac2 * @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _
        (toFock m hm Φ₁.val + toFock m hm Φ₁'.val) (toFock m hm Ψ₂) =
    (@inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _
        (BoseFockSpace.segalField v₁ (toFock m hm Φ₁.val))
        (BoseFockSpace.segalField v₂ (toFock m hm Ψ₂)) -
      vac2 * @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _
        (toFock m hm Φ₁.val) (toFock m hm Ψ₂)) +
    (@inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _
        (BoseFockSpace.segalField v₁ (toFock m hm Φ₁'.val))
        (BoseFockSpace.segalField v₂ (toFock m hm Ψ₂)) -
      vac2 * @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _
        (toFock m hm Φ₁'.val) (toFock m hm Ψ₂))
  rw [segalField_add_of_dom v₁ (inFockOpDomain_of_coherentStateSpan Φ₁)
      (inFockOpDomain_of_coherentStateSpan Φ₁'),
    inner_add_left, inner_add_left]
  ring

private theorem wickSubtractedSegalForm_smul_left (m : ℝ) (hm : 0 < m)
    (g₁ g₂ : SchwartzSpace4) (c : ℂ) (Φ₁ : coherentStateSpan m hm)
    (Ψ₂ : ScalarFockSpace m hm) :
    wickSubtractedSegalForm m hm g₁ g₂ (c • Φ₁.val) Ψ₂ =
      starRingEnd ℂ c * wickSubtractedSegalForm m hm g₁ g₂ Φ₁.val Ψ₂ := by
  unfold wickSubtractedSegalForm
  dsimp only
  let v₁ : OneParticleSpace m hm := canonicalWaveScale • massShellRestriction m hm g₁
  let v₂ : OneParticleSpace m hm := canonicalWaveScale • massShellRestriction m hm g₂
  let vac2 : ℂ := @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _
    (BoseFockSpace.vacuum (OneParticleSpace m hm))
    (BoseFockSpace.segalField v₁
      (BoseFockSpace.segalField v₂ (BoseFockSpace.vacuum (OneParticleSpace m hm))))
  change @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _
        (BoseFockSpace.segalField v₁ (c • toFock m hm Φ₁.val))
        (BoseFockSpace.segalField v₂ (toFock m hm Ψ₂)) -
      vac2 * @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _
        (c • toFock m hm Φ₁.val) (toFock m hm Ψ₂) =
    starRingEnd ℂ c * (@inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _
        (BoseFockSpace.segalField v₁ (toFock m hm Φ₁.val))
        (BoseFockSpace.segalField v₂ (toFock m hm Ψ₂)) -
      vac2 * @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _
        (toFock m hm Φ₁.val) (toFock m hm Ψ₂))
  rw [segalField_smul_of_dom v₁ c (inFockOpDomain_of_coherentStateSpan Φ₁),
    inner_smul_left, inner_smul_left]
  ring

private theorem smear_sesquilinear_two (m : ℝ) (hm : 0 < m)
    (K : MinkowskiSpace → MinkowskiSpace →
      coherentStateSpan m hm →ₗ⋆[ℂ] coherentStateSpan m hm →ₗ[ℂ] ℂ)
    (W : coherentStateSpan m hm → coherentStateSpan m hm → ℂ)
    (g₁ g₂ : SchwartzSpace4)
    (hK_int : ∀ Φ₁ Φ₂ : coherentStateSpan m hm,
      Integrable (fun p : PauliJordan.Position × PauliJordan.Position =>
        (g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) * K (WithLp.ofLp p.fst) (WithLp.ofLp p.snd) Φ₁ Φ₂))
    (hW_zero_r : ∀ Φ₁, W Φ₁ 0 = 0)
    (hW_add_r : ∀ Φ₁ Φ₂ Φ₂', W Φ₁ (Φ₂ + Φ₂') = W Φ₁ Φ₂ + W Φ₁ Φ₂')
    (hW_smul_r : ∀ Φ₁ c Φ₂, W Φ₁ (c • Φ₂) = c * W Φ₁ Φ₂)
    (hW_zero_l : ∀ Φ₂, W 0 Φ₂ = 0)
    (hW_add_l : ∀ Φ₁ Φ₁' Φ₂, W (Φ₁ + Φ₁') Φ₂ = W Φ₁ Φ₂ + W Φ₁' Φ₂)
    (hW_smul_l : ∀ c Φ₁ Φ₂, W (c • Φ₁) Φ₂ = starRingEnd ℂ c * W Φ₁ Φ₂)
    (hbasis : ∀ f₁ f₂ : SchwartzSpace4,
      ∫ x : PauliJordan.Position, ∫ y : PauliJordan.Position,
          (g₁ x : ℂ) * (g₂ y : ℂ) *
            K (WithLp.ofLp x) (WithLp.ofLp y) (wedgeWeylVec m hm f₁) (wedgeWeylVec m hm f₂) =
        W (wedgeWeylVec m hm f₁) (wedgeWeylVec m hm f₂))
    (Ψ₁ Ψ₂ : coherentStateSpan m hm) :
    ∫ x : PauliJordan.Position, ∫ y : PauliJordan.Position,
        (g₁ x : ℂ) * (g₂ y : ℂ) * K (WithLp.ofLp x) (WithLp.ofLp y) Ψ₁ Ψ₂ = W Ψ₁ Ψ₂ := by
  have hprod_eq (Φ₁ Φ₂ : coherentStateSpan m hm) :
      (∫ x : PauliJordan.Position, ∫ y : PauliJordan.Position,
          (g₁ x : ℂ) * (g₂ y : ℂ) * K (WithLp.ofLp x) (WithLp.ofLp y) Φ₁ Φ₂) =
        ∫ p : PauliJordan.Position × PauliJordan.Position,
          (g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) * K (WithLp.ofLp p.fst) (WithLp.ofLp p.snd) Φ₁ Φ₂ :=
    (integral_prod _ (hK_int Φ₁ Φ₂)).symm
  rw [hprod_eq Ψ₁ Ψ₂]
  refine coherentStateSpan_induction
    (P := fun Φ₁ =>
      (∫ p : PauliJordan.Position × PauliJordan.Position,
          (g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) * K (WithLp.ofLp p.fst) (WithLp.ofLp p.snd) Φ₁ Ψ₂) =
        W Φ₁ Ψ₂) ?_ ?_ ?_ ?_ Ψ₁
  · intro f₁
    refine coherentStateSpan_induction
      (P := fun Φ₂ =>
        (∫ p : PauliJordan.Position × PauliJordan.Position,
            (g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) *
              K (WithLp.ofLp p.fst) (WithLp.ofLp p.snd) (wedgeWeylVec m hm f₁) Φ₂) =
          W (wedgeWeylVec m hm f₁) Φ₂) ?_ ?_ ?_ ?_ Ψ₂
    · intro f₂
      rw [← hprod_eq, hbasis f₁ f₂]
    · simp [hW_zero_r]
    · intro Φ₂ Φ₂' h1 h2
      have hfun : (fun p : PauliJordan.Position × PauliJordan.Position =>
          (g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) *
            K (WithLp.ofLp p.fst) (WithLp.ofLp p.snd) (wedgeWeylVec m hm f₁) (Φ₂ + Φ₂')) =
          fun p =>
            (g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) *
              K (WithLp.ofLp p.fst) (WithLp.ofLp p.snd) (wedgeWeylVec m hm f₁) Φ₂ +
            (g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) *
              K (WithLp.ofLp p.fst) (WithLp.ofLp p.snd) (wedgeWeylVec m hm f₁) Φ₂' := by
        funext p; rw [map_add, mul_add]
      rw [hfun, integral_add (hK_int _ Φ₂) (hK_int _ Φ₂'), h1, h2, hW_add_r]
    · intro c Φ₂ h1
      have hfun : (fun p : PauliJordan.Position × PauliJordan.Position =>
          (g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) *
            K (WithLp.ofLp p.fst) (WithLp.ofLp p.snd) (wedgeWeylVec m hm f₁) (c • Φ₂)) =
          fun p => c * ((g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) *
            K (WithLp.ofLp p.fst) (WithLp.ofLp p.snd) (wedgeWeylVec m hm f₁) Φ₂) := by
        funext p; rw [map_smul, smul_eq_mul]; ring
      rw [hfun, integral_const_mul, h1, hW_smul_r]
  · simp [hW_zero_l]
  · intro Φ₁ Φ₁' h1 h2
    have hfun : (fun p : PauliJordan.Position × PauliJordan.Position =>
        (g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) *
          K (WithLp.ofLp p.fst) (WithLp.ofLp p.snd) (Φ₁ + Φ₁') Ψ₂) =
        fun p =>
          (g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) *
            K (WithLp.ofLp p.fst) (WithLp.ofLp p.snd) Φ₁ Ψ₂ +
          (g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) *
            K (WithLp.ofLp p.fst) (WithLp.ofLp p.snd) Φ₁' Ψ₂ := by
      funext p; rw [map_add, LinearMap.add_apply, mul_add]
    rw [hfun, integral_add (hK_int Φ₁ Ψ₂) (hK_int Φ₁' Ψ₂), h1, h2, hW_add_l]
  · intro c Φ₁ h1
    have hfun : (fun p : PauliJordan.Position × PauliJordan.Position =>
        (g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) *
          K (WithLp.ofLp p.fst) (WithLp.ofLp p.snd) (c • Φ₁) Ψ₂) =
        fun p => starRingEnd ℂ c * ((g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) *
          K (WithLp.ofLp p.fst) (WithLp.ofLp p.snd) Φ₁ Ψ₂) := by
      funext p; rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]; ring
    rw [hfun, integral_const_mul, h1, hW_smul_l]

private theorem smear_coherentTransitionField (m : ℝ) (hm : 0 < m)
    (g f₁ f₂ : SchwartzSpace4) :
    ∫ x : PauliJordan.Position, (g x : ℂ) * coherentTransitionField m hm f₁ f₂ (WithLp.ofLp x) =
      starRingEnd ℂ (inner ℂ (canonicalWaveScale • massShellRestriction m hm g)
          (Complex.I • massShellRestriction m hm f₁)) +
        inner ℂ (canonicalWaveScale • massShellRestriction m hm g)
          (Complex.I • massShellRestriction m hm f₂) := by
  have hint (f : SchwartzSpace4) : Integrable (fun x : PauliJordan.Position =>
      (g x : ℂ) * positiveFreqEval m hm (WithLp.ofLp x)
        (Complex.I • massShellRestriction m hm f)) := by
    obtain ⟨C, hC⟩ := bdd_positiveFreqEval_I_restriction m hm f
    have hcont : Continuous (fun x : PauliJordan.Position =>
        positiveFreqEval m hm (WithLp.ofLp x) (Complex.I • massShellRestriction m hm f)) :=
      (contDiff_positiveFreqEval_I_restriction m hm f).continuous.comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).continuous
    exact ((toComplexSchwartz g).integrable.bdd_mul hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hC (WithLp.ofLp x))).congr
      (Filter.Eventually.of_forall fun x => mul_comm _ _)
  have hconj_eq : (fun x : PauliJordan.Position =>
      (g x : ℂ) * starRingEnd ℂ (positiveFreqEval m hm (WithLp.ofLp x)
        (Complex.I • massShellRestriction m hm f₁))) =
      fun x => starRingEnd ℂ ((g x : ℂ) * positiveFreqEval m hm (WithLp.ofLp x)
        (Complex.I • massShellRestriction m hm f₁)) := by
    funext x
    rw [map_mul, Complex.conj_ofReal]
  have hint_conj : Integrable (fun x : PauliJordan.Position =>
      (g x : ℂ) * starRingEnd ℂ (positiveFreqEval m hm (WithLp.ofLp x)
        (Complex.I • massShellRestriction m hm f₁))) := by
    rw [hconj_eq]
    exact Complex.conjCLE.toContinuousLinearMap.integrable_comp (hint f₁)
  have hsplit : (fun x : PauliJordan.Position =>
      (g x : ℂ) * coherentTransitionField m hm f₁ f₂ (WithLp.ofLp x)) =
      fun x =>
        (g x : ℂ) * starRingEnd ℂ (positiveFreqEval m hm (WithLp.ofLp x)
          (Complex.I • massShellRestriction m hm f₁)) +
        (g x : ℂ) * positiveFreqEval m hm (WithLp.ofLp x)
          (Complex.I • massShellRestriction m hm f₂) := by
    funext x
    unfold coherentTransitionField
    ring
  rw [hsplit, integral_add hint_conj (hint f₂), hconj_eq, integral_conj,
    smear_positiveFreqEval, smear_positiveFreqEval]

private theorem smear_coherentTransitionFieldDeriv (m : ℝ) (hm : 0 < m)
    (a : Fin 4) (g f₁ f₂ : SchwartzSpace4) :
    ∫ x : PauliJordan.Position,
        (g x : ℂ) * coherentTransitionFieldDeriv m hm a f₁ f₂ (WithLp.ofLp x) =
      -(starRingEnd ℂ (inner ℂ
            (canonicalWaveScale • massShellRestriction m hm (PauliJordan.coordinateDeriv a g))
            (Complex.I • massShellRestriction m hm f₁)) +
          inner ℂ
            (canonicalWaveScale • massShellRestriction m hm (PauliJordan.coordinateDeriv a g))
            (Complex.I • massShellRestriction m hm f₂)) := by
  have hint (f : SchwartzSpace4) : Integrable (fun x : PauliJordan.Position =>
      (g x : ℂ) * positiveFreqDerivEval m hm a (WithLp.ofLp x)
        (Complex.I • massShellRestriction m hm f)) := by
    obtain ⟨C, hC⟩ := bdd_positiveFreqDerivEval_I_restriction m hm a f
    have hcont : Continuous (fun x : PauliJordan.Position =>
        positiveFreqDerivEval m hm a (WithLp.ofLp x) (Complex.I • massShellRestriction m hm f)) :=
      (contDiff_positiveFreqDerivEval_I_restriction m hm a f).continuous.comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).continuous
    exact ((toComplexSchwartz g).integrable.bdd_mul hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hC (WithLp.ofLp x))).congr
      (Filter.Eventually.of_forall fun x => mul_comm _ _)
  have hconj_eq : (fun x : PauliJordan.Position =>
      (g x : ℂ) * starRingEnd ℂ (positiveFreqDerivEval m hm a (WithLp.ofLp x)
        (Complex.I • massShellRestriction m hm f₁))) =
      fun x => starRingEnd ℂ ((g x : ℂ) * positiveFreqDerivEval m hm a (WithLp.ofLp x)
        (Complex.I • massShellRestriction m hm f₁)) := by
    funext x
    rw [map_mul, Complex.conj_ofReal]
  have hint_conj : Integrable (fun x : PauliJordan.Position =>
      (g x : ℂ) * starRingEnd ℂ (positiveFreqDerivEval m hm a (WithLp.ofLp x)
        (Complex.I • massShellRestriction m hm f₁))) := by
    rw [hconj_eq]
    exact Complex.conjCLE.toContinuousLinearMap.integrable_comp (hint f₁)
  have hsplit : (fun x : PauliJordan.Position =>
      (g x : ℂ) * coherentTransitionFieldDeriv m hm a f₁ f₂ (WithLp.ofLp x)) =
      fun x =>
        (g x : ℂ) * starRingEnd ℂ (positiveFreqDerivEval m hm a (WithLp.ofLp x)
          (Complex.I • massShellRestriction m hm f₁)) +
        (g x : ℂ) * positiveFreqDerivEval m hm a (WithLp.ofLp x)
          (Complex.I • massShellRestriction m hm f₂) := by
    funext x
    unfold coherentTransitionFieldDeriv
    ring
  rw [hsplit, integral_add hint_conj (hint f₂), hconj_eq, integral_conj,
    smear_positiveFreqDerivEval, smear_positiveFreqDerivEval, map_neg]
  ring

theorem smear_normalOrderedFieldProd_eq_wickSubtractedSegal (m : ℝ) (hm : 0 < m)
    (g₁ g₂ : SchwartzSpace4) (Ψ₁ Ψ₂ : coherentStateSpan m hm) :
    ∫ x : PauliJordan.Position, ∫ y : PauliJordan.Position,
        (g₁ x : ℂ) * (g₂ y : ℂ) *
          normalOrderedFieldProd m hm (WithLp.ofLp x) (WithLp.ofLp y) Ψ₁ Ψ₂ =
      wickSubtractedSegalForm m hm g₁ g₂ Ψ₁.val Ψ₂.val := by
  refine smear_sesquilinear_two m hm (normalOrderedFieldProd m hm)
    (fun Φ₁ Φ₂ => wickSubtractedSegalForm m hm g₁ g₂ Φ₁.val Φ₂.val) g₁ g₂
    (fun Φ₁ Φ₂ =>
      let ⟨hcd, hbdd⟩ := contDiff_and_bdd_normalOrderedFieldProd m hm Φ₁ Φ₂
      integrable_smear_two_of_cont_bdd hcd.continuous hbdd g₁ g₂)
    (fun Φ₁ => wickSubtractedSegalForm_zero_right m hm g₁ g₂ Φ₁.val)
    (fun Φ₁ Φ₂ Φ₂' => wickSubtractedSegalForm_add_right m hm g₁ g₂ Φ₁.val Φ₂ Φ₂')
    (fun Φ₁ c Φ₂ => wickSubtractedSegalForm_smul_right m hm g₁ g₂ Φ₁.val c Φ₂)
    (fun Φ₂ => wickSubtractedSegalForm_zero_left m hm g₁ g₂ Φ₂.val)
    (fun Φ₁ Φ₁' Φ₂ => wickSubtractedSegalForm_add_left m hm g₁ g₂ Φ₁ Φ₁' Φ₂.val)
    (fun c Φ₁ Φ₂ => wickSubtractedSegalForm_smul_left m hm g₁ g₂ c Φ₁ Φ₂.val)
    (fun f₁ f₂ => ?_) Ψ₁ Ψ₂
  have hfun (x : PauliJordan.Position) :
      (∫ y : PauliJordan.Position,
        (g₁ x : ℂ) * (g₂ y : ℂ) *
          normalOrderedFieldProd m hm (WithLp.ofLp x) (WithLp.ofLp y)
            (wedgeWeylVec m hm f₁) (wedgeWeylVec m hm f₂)) =
      ((g₁ x : ℂ) * coherentTransitionField m hm f₁ f₂ (WithLp.ofLp x)) *
        ((∫ y : PauliJordan.Position,
          (g₂ y : ℂ) * coherentTransitionField m hm f₁ f₂ (WithLp.ofLp y)) *
          @inner ℂ (ScalarFockSpace m hm) _
            (wedgeWeylState m hm f₁) (wedgeWeylState m hm f₂)) := by
    have hpt (y : PauliJordan.Position) :
        (g₁ x : ℂ) * (g₂ y : ℂ) *
          normalOrderedFieldProd m hm (WithLp.ofLp x) (WithLp.ofLp y)
            (wedgeWeylVec m hm f₁) (wedgeWeylVec m hm f₂) =
        ((g₁ x : ℂ) * coherentTransitionField m hm f₁ f₂ (WithLp.ofLp x)) *
          (((g₂ y : ℂ) * coherentTransitionField m hm f₁ f₂ (WithLp.ofLp y)) *
            @inner ℂ (ScalarFockSpace m hm) _
              (wedgeWeylState m hm f₁) (wedgeWeylState m hm f₂)) := by
      rw [normalOrderedFieldProd_wedgeWeylVec]
      ring
    simp_rw [hpt]
    rw [integral_const_mul, integral_mul_const]
  simp_rw [hfun]
  rw [integral_mul_const, smear_coherentTransitionField, smear_coherentTransitionField]
  change _ = wickSubtractedSegalForm m hm g₁ g₂ (wedgeWeylState m hm f₁) (wedgeWeylState m hm f₂)
  rw [wickSubtractedSegalForm_wedgeWeylState]
  ring

theorem smear_normalOrderedDerivProd_eq_wickSubtractedSegal (m : ℝ) (hm : 0 < m)
    (a b : Fin 4) (g₁ g₂ : SchwartzSpace4) (Ψ₁ Ψ₂ : coherentStateSpan m hm) :
    ∫ x : PauliJordan.Position, ∫ y : PauliJordan.Position,
        (g₁ x : ℂ) * (g₂ y : ℂ) *
          normalOrderedDerivProd m hm a b (WithLp.ofLp x) (WithLp.ofLp y) Ψ₁ Ψ₂ =
      wickSubtractedSegalForm m hm
        (PauliJordan.coordinateDeriv a g₁) (PauliJordan.coordinateDeriv b g₂) Ψ₁.val Ψ₂.val := by
  refine smear_sesquilinear_two m hm (normalOrderedDerivProd m hm a b)
    (fun Φ₁ Φ₂ => wickSubtractedSegalForm m hm
      (PauliJordan.coordinateDeriv a g₁) (PauliJordan.coordinateDeriv b g₂) Φ₁.val Φ₂.val) g₁ g₂
    (fun Φ₁ Φ₂ =>
      let ⟨hcd, hbdd⟩ := contDiff_and_bdd_normalOrderedDerivProd m hm a b Φ₁ Φ₂
      integrable_smear_two_of_cont_bdd hcd.continuous hbdd g₁ g₂)
    (fun Φ₁ => wickSubtractedSegalForm_zero_right m hm _ _ Φ₁.val)
    (fun Φ₁ Φ₂ Φ₂' => wickSubtractedSegalForm_add_right m hm _ _ Φ₁.val Φ₂ Φ₂')
    (fun Φ₁ c Φ₂ => wickSubtractedSegalForm_smul_right m hm _ _ Φ₁.val c Φ₂)
    (fun Φ₂ => wickSubtractedSegalForm_zero_left m hm _ _ Φ₂.val)
    (fun Φ₁ Φ₁' Φ₂ => wickSubtractedSegalForm_add_left m hm _ _ Φ₁ Φ₁' Φ₂.val)
    (fun c Φ₁ Φ₂ => wickSubtractedSegalForm_smul_left m hm _ _ c Φ₁ Φ₂.val)
    (fun f₁ f₂ => ?_) Ψ₁ Ψ₂
  have hfun (x : PauliJordan.Position) :
      (∫ y : PauliJordan.Position,
        (g₁ x : ℂ) * (g₂ y : ℂ) *
          normalOrderedDerivProd m hm a b (WithLp.ofLp x) (WithLp.ofLp y)
            (wedgeWeylVec m hm f₁) (wedgeWeylVec m hm f₂)) =
      ((g₁ x : ℂ) * coherentTransitionFieldDeriv m hm a f₁ f₂ (WithLp.ofLp x)) *
        ((∫ y : PauliJordan.Position,
          (g₂ y : ℂ) * coherentTransitionFieldDeriv m hm b f₁ f₂ (WithLp.ofLp y)) *
          @inner ℂ (ScalarFockSpace m hm) _
            (wedgeWeylState m hm f₁) (wedgeWeylState m hm f₂)) := by
    have hpt (y : PauliJordan.Position) :
        (g₁ x : ℂ) * (g₂ y : ℂ) *
          normalOrderedDerivProd m hm a b (WithLp.ofLp x) (WithLp.ofLp y)
            (wedgeWeylVec m hm f₁) (wedgeWeylVec m hm f₂) =
        ((g₁ x : ℂ) * coherentTransitionFieldDeriv m hm a f₁ f₂ (WithLp.ofLp x)) *
          (((g₂ y : ℂ) * coherentTransitionFieldDeriv m hm b f₁ f₂ (WithLp.ofLp y)) *
            @inner ℂ (ScalarFockSpace m hm) _
              (wedgeWeylState m hm f₁) (wedgeWeylState m hm f₂)) := by
      rw [normalOrderedDerivProd_wedgeWeylVec]
      ring
    simp_rw [hpt]
    rw [integral_const_mul, integral_mul_const]
  simp_rw [hfun]
  rw [integral_mul_const, smear_coherentTransitionFieldDeriv, smear_coherentTransitionFieldDeriv]
  change _ = wickSubtractedSegalForm m hm
    (PauliJordan.coordinateDeriv a g₁) (PauliJordan.coordinateDeriv b g₂)
    (wedgeWeylState m hm f₁) (wedgeWeylState m hm f₂)
  rw [wickSubtractedSegalForm_wedgeWeylState]
  ring

private theorem normalOrderedStressSplitForm_apply (m : ℝ) (hm : 0 < m)
    (x y : MinkowskiSpace) (a b : Fin 4) (Ψ₁ Ψ₂ : coherentStateSpan m hm) :
    normalOrderedStressSplitForm m hm x y a b Ψ₁ Ψ₂ =
      normalOrderedDerivProd m hm a b x y Ψ₁ Ψ₂ -
        ((CurvedNullToTensor.minkowskiMat (d := 4) a b : ℝ) : ℂ) *
          (((1 / 2 : ℝ) : ℂ) *
              (∑ c : Fin 4, ∑ d : Fin 4,
                ((CurvedNullToTensor.minkowskiMat (d := 4) c d : ℝ) : ℂ) *
                  normalOrderedDerivProd m hm c d x y Ψ₁ Ψ₂) +
            (((2 * Real.pi * m) ^ 2 / 2 : ℝ) : ℂ) *
              normalOrderedFieldProd m hm x y Ψ₁ Ψ₂) := by
  unfold normalOrderedStressSplitForm
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sum_apply,
    smul_eq_mul]

private theorem integrable_smear_normalOrderedStressSplitForm (m : ℝ) (hm : 0 < m)
    (a b : Fin 4) (g₁ g₂ : SchwartzSpace4) (Ψ₁ Ψ₂ : coherentStateSpan m hm) :
    Integrable (fun p : PauliJordan.Position × PauliJordan.Position =>
      (g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) *
        normalOrderedStressSplitForm m hm (WithLp.ofLp p.fst) (WithLp.ofLp p.snd) a b Ψ₁ Ψ₂) := by
  have hD (c d : Fin 4) : Integrable (fun p : PauliJordan.Position × PauliJordan.Position =>
      (g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) *
        normalOrderedDerivProd m hm c d (WithLp.ofLp p.fst) (WithLp.ofLp p.snd) Ψ₁ Ψ₂) :=
    let ⟨hcd, hbdd⟩ := contDiff_and_bdd_normalOrderedDerivProd m hm c d Ψ₁ Ψ₂
    integrable_smear_two_of_cont_bdd hcd.continuous hbdd g₁ g₂
  have hF : Integrable (fun p : PauliJordan.Position × PauliJordan.Position =>
      (g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) *
        normalOrderedFieldProd m hm (WithLp.ofLp p.fst) (WithLp.ofLp p.snd) Ψ₁ Ψ₂) :=
    let ⟨hcd, hbdd⟩ := contDiff_and_bdd_normalOrderedFieldProd m hm Ψ₁ Ψ₂
    integrable_smear_two_of_cont_bdd hcd.continuous hbdd g₁ g₂
  have hfun : (fun p : PauliJordan.Position × PauliJordan.Position =>
      (g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) *
        normalOrderedStressSplitForm m hm (WithLp.ofLp p.fst) (WithLp.ofLp p.snd) a b Ψ₁ Ψ₂) =
      fun p =>
        (g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) *
          normalOrderedDerivProd m hm a b (WithLp.ofLp p.fst) (WithLp.ofLp p.snd) Ψ₁ Ψ₂ -
        ((CurvedNullToTensor.minkowskiMat (d := 4) a b : ℝ) : ℂ) *
          (((1 / 2 : ℝ) : ℂ) *
              (∑ c : Fin 4, ∑ d : Fin 4,
                ((CurvedNullToTensor.minkowskiMat (d := 4) c d : ℝ) : ℂ) *
                  ((g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) *
                    normalOrderedDerivProd m hm c d
                      (WithLp.ofLp p.fst) (WithLp.ofLp p.snd) Ψ₁ Ψ₂)) +
            (((2 * Real.pi * m) ^ 2 / 2 : ℝ) : ℂ) *
              ((g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) *
                normalOrderedFieldProd m hm (WithLp.ofLp p.fst) (WithLp.ofLp p.snd) Ψ₁ Ψ₂)) := by
    funext p
    rw [normalOrderedStressSplitForm_apply, mul_sub,
      mul_left_comm ((g₁ p.fst : ℂ) * (g₂ p.snd : ℂ)),
      mul_add, mul_left_comm ((g₁ p.fst : ℂ) * (g₂ p.snd : ℂ)), Finset.mul_sum]
    congr 2
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      ring
    · ring
  rw [hfun]
  refine (hD a b).sub ?_
  refine Integrable.const_mul ?_ _
  refine (Integrable.const_mul ?_ _).add (hF.const_mul _)
  exact integrable_sum Finset.univ _ fun c _ =>
    integrable_sum Finset.univ _ fun d _ => (hD c d).const_mul _

theorem smear_normalOrderedStressSplitForm_eq_wickSubtractedSegal (m : ℝ) (hm : 0 < m)
    (a b : Fin 4) (g₁ g₂ : SchwartzSpace4) (Ψ₁ Ψ₂ : coherentStateSpan m hm) :
    ∫ x : PauliJordan.Position, ∫ y : PauliJordan.Position,
        (g₁ x : ℂ) * (g₂ y : ℂ) *
          normalOrderedStressSplitForm m hm (WithLp.ofLp x) (WithLp.ofLp y) a b Ψ₁ Ψ₂ =
      wickSubtractedSegalForm m hm
          (PauliJordan.coordinateDeriv a g₁) (PauliJordan.coordinateDeriv b g₂) Ψ₁.val Ψ₂.val -
        ((CurvedNullToTensor.minkowskiMat (d := 4) a b : ℝ) : ℂ) *
          (((1 / 2 : ℝ) : ℂ) *
              (∑ c : Fin 4, ∑ d : Fin 4,
                ((CurvedNullToTensor.minkowskiMat (d := 4) c d : ℝ) : ℂ) *
                  wickSubtractedSegalForm m hm
                    (PauliJordan.coordinateDeriv c g₁)
                    (PauliJordan.coordinateDeriv d g₂) Ψ₁.val Ψ₂.val) +
            (((2 * Real.pi * m) ^ 2 / 2 : ℝ) : ℂ) *
              wickSubtractedSegalForm m hm g₁ g₂ Ψ₁.val Ψ₂.val) := by
  let FD : Fin 4 → Fin 4 → PauliJordan.Position × PauliJordan.Position → ℂ := fun c d p =>
    (g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) *
      normalOrderedDerivProd m hm c d (WithLp.ofLp p.fst) (WithLp.ofLp p.snd) Ψ₁ Ψ₂
  let FF : PauliJordan.Position × PauliJordan.Position → ℂ := fun p =>
    (g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) *
      normalOrderedFieldProd m hm (WithLp.ofLp p.fst) (WithLp.ofLp p.snd) Ψ₁ Ψ₂
  have hD (c d : Fin 4) : Integrable (FD c d) :=
    let ⟨hcd, hbdd⟩ := contDiff_and_bdd_normalOrderedDerivProd m hm c d Ψ₁ Ψ₂
    integrable_smear_two_of_cont_bdd hcd.continuous hbdd g₁ g₂
  have hF : Integrable FF :=
    let ⟨hcd, hbdd⟩ := contDiff_and_bdd_normalOrderedFieldProd m hm Ψ₁ Ψ₂
    integrable_smear_two_of_cont_bdd hcd.continuous hbdd g₁ g₂
  have hS := integrable_smear_normalOrderedStressSplitForm m hm a b g₁ g₂ Ψ₁ Ψ₂
  rw [← integral_prod _ hS, ← Measure.volume_eq_prod]
  let η : Fin 4 → Fin 4 → ℂ := fun c d => ((CurvedNullToTensor.minkowskiMat (d := 4) c d : ℝ) : ℂ)
  let Ssum : PauliJordan.Position × PauliJordan.Position → ℂ := fun p =>
    ∑ c : Fin 4, ∑ d : Fin 4, η c d * FD c d p
  let Kterm : PauliJordan.Position × PauliJordan.Position → ℂ := fun p =>
    ((1 / 2 : ℝ) : ℂ) * Ssum p + (((2 * Real.pi * m) ^ 2 / 2 : ℝ) : ℂ) * FF p
  have hsum_int : Integrable Ssum :=
    integrable_sum Finset.univ _ fun c _ =>
      integrable_sum Finset.univ _ fun d _ => (hD c d).const_mul (η c d)
  have hK_int : Integrable Kterm := (hsum_int.const_mul _).add (hF.const_mul _)
  have hfun : (fun p : PauliJordan.Position × PauliJordan.Position =>
      (g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) *
        normalOrderedStressSplitForm m hm (WithLp.ofLp p.fst) (WithLp.ofLp p.snd) a b Ψ₁ Ψ₂) =
      fun p => FD a b p - η a b * Kterm p := by
    funext p
    dsimp only [FD, FF, η, Ssum, Kterm]
    rw [normalOrderedStressSplitForm_apply, mul_sub,
      mul_left_comm ((g₁ p.fst : ℂ) * (g₂ p.snd : ℂ)),
      mul_add, mul_left_comm ((g₁ p.fst : ℂ) * (g₂ p.snd : ℂ)), Finset.mul_sum]
    congr 2
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      ring
    · ring
  rw [hfun, integral_sub (hD a b) (hK_int.const_mul (η a b)), integral_const_mul]
  have hK_eval : ∫ p, Kterm p =
      ((1 / 2 : ℝ) : ℂ) * (∑ c : Fin 4, ∑ d : Fin 4, η c d *
        wickSubtractedSegalForm m hm
          (PauliJordan.coordinateDeriv c g₁)
          (PauliJordan.coordinateDeriv d g₂) Ψ₁.val Ψ₂.val) +
      (((2 * Real.pi * m) ^ 2 / 2 : ℝ) : ℂ) *
        wickSubtractedSegalForm m hm g₁ g₂ Ψ₁.val Ψ₂.val := by
    change ∫ p, (((1 / 2 : ℝ) : ℂ) * Ssum p + (((2 * Real.pi * m) ^ 2 / 2 : ℝ) : ℂ) * FF p) = _
    rw [integral_add (hsum_int.const_mul _) (hF.const_mul _),
      integral_const_mul, integral_const_mul]
    congr 1
    · congr 1
      change ∫ p, (∑ c : Fin 4, ∑ d : Fin 4, η c d * FD c d p) = _
      rw [integral_sum Finset.univ _ fun c _ =>
        integrable_sum Finset.univ _ fun d _ => (hD c d).const_mul (η c d)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [integral_sum Finset.univ _ fun d _ => (hD c d).const_mul (η c d)]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [integral_const_mul, Measure.volume_eq_prod, integral_prod _ (hD c d)]
      exact congrArg (η c d * ·)
        (smear_normalOrderedDerivProd_eq_wickSubtractedSegal m hm c d g₁ g₂ Ψ₁ Ψ₂)
    · rw [Measure.volume_eq_prod, integral_prod _ hF]
      exact congrArg ((((2 * Real.pi * m) ^ 2 / 2 : ℝ) : ℂ) * ·)
        (smear_normalOrderedFieldProd_eq_wickSubtractedSegal m hm g₁ g₂ Ψ₁ Ψ₂)
  rw [hK_eval, Measure.volume_eq_prod, integral_prod _ (hD a b),
    smear_normalOrderedDerivProd_eq_wickSubtractedSegal]

theorem normalOrderedStressSplitForm_contDiff (m : ℝ) (hm : 0 < m) (a b : Fin 4)
    (Ψ₁ Ψ₂ : coherentStateSpan m hm) :
    ContDiff ℝ ∞ (fun p : MinkowskiSpace × MinkowskiSpace =>
      normalOrderedStressSplitForm m hm p.fst p.snd a b Ψ₁ Ψ₂) := by
  have hfun : (fun p : MinkowskiSpace × MinkowskiSpace =>
      normalOrderedStressSplitForm m hm p.fst p.snd a b Ψ₁ Ψ₂) =
      fun p =>
        normalOrderedDerivProd m hm a b p.fst p.snd Ψ₁ Ψ₂ -
          ((CurvedNullToTensor.minkowskiMat (d := 4) a b : ℝ) : ℂ) *
            (((1 / 2 : ℝ) : ℂ) *
                (∑ c : Fin 4, ∑ d : Fin 4,
                  ((CurvedNullToTensor.minkowskiMat (d := 4) c d : ℝ) : ℂ) *
                    normalOrderedDerivProd m hm c d p.fst p.snd Ψ₁ Ψ₂) +
              (((2 * Real.pi * m) ^ 2 / 2 : ℝ) : ℂ) *
                normalOrderedFieldProd m hm p.fst p.snd Ψ₁ Ψ₂) := by
    funext p
    exact normalOrderedStressSplitForm_apply m hm p.fst p.snd a b Ψ₁ Ψ₂
  rw [hfun]
  refine (contDiff_and_bdd_normalOrderedDerivProd m hm a b Ψ₁ Ψ₂).1.sub ?_
  refine contDiff_const.mul ?_
  refine (contDiff_const.mul ?_).add
    (contDiff_const.mul (contDiff_and_bdd_normalOrderedFieldProd m hm Ψ₁ Ψ₂).1)
  exact ContDiff.sum fun c _ => ContDiff.sum fun d _ =>
    contDiff_const.mul (contDiff_and_bdd_normalOrderedDerivProd m hm c d Ψ₁ Ψ₂).1

theorem normalOrderedStressSplitForm_tendsto_coincidence (m : ℝ) (hm : 0 < m)
    (x : MinkowskiSpace) (a b : Fin 4) (Ψ₁ Ψ₂ : coherentStateSpan m hm) :
    Tendsto (fun y : MinkowskiSpace => normalOrderedStressSplitForm m hm x y a b Ψ₁ Ψ₂)
      (𝓝 x) (𝓝 (normalOrderedStressForm m hm x a b Ψ₁ Ψ₂)) := by
  unfold normalOrderedStressForm
  set F : MinkowskiSpace × MinkowskiSpace → ℂ := fun p =>
    normalOrderedStressSplitForm m hm p.fst p.snd a b Ψ₁ Ψ₂
  have hF : Continuous F := (normalOrderedStressSplitForm_contDiff m hm a b Ψ₁ Ψ₂).continuous
  have hpair : Continuous (fun y : MinkowskiSpace => (x, y)) :=
    continuous_const.prodMk continuous_id
  exact (hF.comp hpair).tendsto x

private theorem continuous_two_eq_zero_of_smear_zero
    (D : MinkowskiSpace → MinkowskiSpace → ℂ)
    (hD_cont : Continuous (fun p : MinkowskiSpace × MinkowskiSpace => D p.fst p.snd))
    (hD_zero : ∀ g₁ g₂ : SchwartzSpace4,
      HasCompactSupport (g₁ : PauliJordan.Position → ℝ) →
      HasCompactSupport (g₂ : PauliJordan.Position → ℝ) →
      ∫ p : PauliJordan.Position × PauliJordan.Position,
        (g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) * D (WithLp.ofLp p.fst) (WithLp.ofLp p.snd) = 0) :
    ∀ x₀ y₀ : MinkowskiSpace, D x₀ y₀ = 0 := by
  intro x₀ y₀
  by_contra hne
  let z₀ : ℂ := D x₀ y₀
  let x₀P : PauliJordan.Position := WithLp.toLp 2 x₀
  let y₀P : PauliJordan.Position := WithLp.toLp 2 y₀
  have he : Continuous (fun p : PauliJordan.Position × PauliJordan.Position =>
      (WithLp.ofLp p.fst, WithLp.ofLp p.snd)) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).continuous.comp continuous_fst).prodMk
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).continuous.comp continuous_snd)
  have hD_pos_cont : Continuous (fun p : PauliJordan.Position × PauliJordan.Position =>
      D (WithLp.ofLp p.fst) (WithLp.ofLp p.snd)) := hD_cont.comp he
  let F : PauliJordan.Position × PauliJordan.Position → ℝ := fun p =>
    (starRingEnd ℂ z₀ * D (WithLp.ofLp p.fst) (WithLp.ofLp p.snd)).re
  have hF_cont : Continuous F :=
    Complex.continuous_re.comp (continuous_const.mul hD_pos_cont)
  have hF0 : 0 < F (x₀P, y₀P) := by
    change 0 < (starRingEnd ℂ z₀ * z₀).re
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
  have hopen : IsOpen {p : PauliJordan.Position × PauliJordan.Position | 0 < F p} :=
    isOpen_lt continuous_const hF_cont
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hopen (x₀P, y₀P) hF0
  let b₁ : ContDiffBump x₀P := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
  let b₂ : ContDiffBump y₀P := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
  let g₁ : SchwartzSpace4 := b₁.hasCompactSupport.toSchwartzMap b₁.contDiff
  let g₂ : SchwartzSpace4 := b₂.hasCompactSupport.toSchwartzMap b₂.contDiff
  have hD_prod_int : Integrable (fun p : PauliJordan.Position × PauliJordan.Position =>
      (g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) * D (WithLp.ofLp p.fst) (WithLp.ofLp p.snd)) := by
    have hcs : HasCompactSupport (fun p : PauliJordan.Position × PauliJordan.Position =>
        (g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) * D (WithLp.ofLp p.fst) (WithLp.ofLp p.snd)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (b₁.hasCompactSupport.isCompact.prod b₂.hasCompactSupport.isCompact) ?_
      intro p hp
      rw [Function.mem_support] at hp
      have hg1 : g₁ p.fst ≠ 0 := by intro h0; apply hp; simp [h0]
      have hg2 : g₂ p.snd ≠ 0 := by intro h0; apply hp; simp [h0]
      exact ⟨subset_tsupport _ hg1, subset_tsupport _ hg2⟩
    have hcont : Continuous (fun p : PauliJordan.Position × PauliJordan.Position =>
        (g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) * D (WithLp.ofLp p.fst) (WithLp.ofLp p.snd)) :=
      (((Complex.continuous_ofReal.comp (g₁.continuous.comp continuous_fst)).mul
        (Complex.continuous_ofReal.comp (g₂.continuous.comp continuous_snd))).mul hD_pos_cont)
    exact hcont.integrable_of_hasCompactSupport hcs
  have hzero := hD_zero g₁ g₂ b₁.hasCompactSupport b₂.hasCompactSupport
  have hreal_zero : ∫ p : PauliJordan.Position × PauliJordan.Position,
      g₁ p.fst * g₂ p.snd * F p = 0 := by
    have h1 := congrArg (fun w : ℂ => (starRingEnd ℂ z₀ * w).re) hzero
    rw [mul_zero, Complex.zero_re] at h1
    rw [← integral_const_mul] at h1
    change Complex.reCLM (∫ a : PauliJordan.Position × PauliJordan.Position,
      starRingEnd ℂ z₀ * ((g₁ a.fst : ℂ) * (g₂ a.snd : ℂ) *
        D (WithLp.ofLp a.fst) (WithLp.ofLp a.snd))) = 0 at h1
    rw [← Complex.reCLM.integral_comp_comm (hD_prod_int.const_mul _)] at h1
    refine (integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)).symm.trans h1
    change ((starRingEnd ℂ z₀) *
        ((g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) * D (WithLp.ofLp p.fst) (WithLp.ofLp p.snd))).re =
      g₁ p.fst * g₂ p.snd * F p
    have hmul : starRingEnd ℂ z₀ *
        ((g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) * D (WithLp.ofLp p.fst) (WithLp.ofLp p.snd)) =
        ((g₁ p.fst * g₂ p.snd : ℝ) : ℂ) *
          (starRingEnd ℂ z₀ * D (WithLp.ofLp p.fst) (WithLp.ofLp p.snd)) := by
      push_cast; ring
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hreal_pos : 0 < ∫ p : PauliJordan.Position × PauliJordan.Position,
      g₁ p.fst * g₂ p.snd * F p := by
    have hcont : Continuous (fun p : PauliJordan.Position × PauliJordan.Position =>
        g₁ p.fst * g₂ p.snd * F p) :=
      ((g₁.continuous.comp continuous_fst).mul (g₂.continuous.comp continuous_snd)).mul hF_cont
    have hint : Integrable (fun p : PauliJordan.Position × PauliJordan.Position =>
        g₁ p.fst * g₂ p.snd * F p) := by
      have hre := Complex.reCLM.integrable_comp (hD_prod_int.const_mul (starRingEnd ℂ z₀))
      refine hre.congr (Filter.Eventually.of_forall fun p => ?_)
      change (starRingEnd ℂ z₀ *
        ((g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) * D (WithLp.ofLp p.fst) (WithLp.ofLp p.snd))).re = _
      have hmul : starRingEnd ℂ z₀ *
          ((g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) * D (WithLp.ofLp p.fst) (WithLp.ofLp p.snd)) =
          ((g₁ p.fst * g₂ p.snd : ℝ) : ℂ) *
            (starRingEnd ℂ z₀ * D (WithLp.ofLp p.fst) (WithLp.ofLp p.snd)) := by
        push_cast; ring
      rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hnn : ∀ p : PauliJordan.Position × PauliJordan.Position,
        0 ≤ g₁ p.fst * g₂ p.snd * F p := by
      intro p
      by_cases h1 : g₁ p.fst = 0
      · simp [h1]
      · by_cases h2 : g₂ p.snd = 0
        · simp [h2]
        · have hb1 : p.fst ∈ Metric.ball x₀P r := by
            have hm : p.fst ∈ Function.support b₁ := h1
            rwa [b₁.support_eq] at hm
          have hb2 : p.snd ∈ Metric.ball y₀P r := by
            have hm : p.snd ∈ Function.support b₂ := h2
            rwa [b₂.support_eq] at hm
          have hball : p ∈ Metric.ball (x₀P, y₀P) r := by
            rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
            exact ⟨Metric.mem_ball.mp hb1, Metric.mem_ball.mp hb2⟩
          exact mul_nonneg (mul_nonneg (b₁.nonneg' p.fst) (b₂.nonneg' p.snd)) (hr_ball hball).le
    have hne0 : g₁ x₀P * g₂ y₀P * F (x₀P, y₀P) ≠ 0 := by
      have hg10 : g₁ x₀P = 1 :=
        b₁.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
      have hg20 : g₂ y₀P = 1 :=
        b₂.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
      rw [hg10, hg20, one_mul, one_mul]
      exact hF0.ne'
    exact integral_pos_of_integrable_nonneg_ne_zero (x := (x₀P, y₀P)) hcont hint hnn hne0
  linarith

theorem normalOrderedStressForm_unique_of_wickSubtractedSegal (m : ℝ) (hm : 0 < m)
    (a b : Fin 4) (Ψ₁ Ψ₂ : coherentStateSpan m hm)
    (Q : MinkowskiSpace → MinkowskiSpace → ℂ)
    (hQ_cont : Continuous (fun p : MinkowskiSpace × MinkowskiSpace => Q p.fst p.snd))
    (hQ_smear : ∀ g₁ g₂ : SchwartzSpace4,
      HasCompactSupport (g₁ : PauliJordan.Position → ℝ) →
      HasCompactSupport (g₂ : PauliJordan.Position → ℝ) →
      ∫ x : PauliJordan.Position, ∫ y : PauliJordan.Position,
          (g₁ x : ℂ) * (g₂ y : ℂ) * Q (WithLp.ofLp x) (WithLp.ofLp y) =
        wickSubtractedSegalForm m hm
            (PauliJordan.coordinateDeriv a g₁) (PauliJordan.coordinateDeriv b g₂) Ψ₁.val Ψ₂.val -
          ((CurvedNullToTensor.minkowskiMat (d := 4) a b : ℝ) : ℂ) *
            (((1 / 2 : ℝ) : ℂ) *
                (∑ c : Fin 4, ∑ d : Fin 4,
                  ((CurvedNullToTensor.minkowskiMat (d := 4) c d : ℝ) : ℂ) *
                    wickSubtractedSegalForm m hm
                      (PauliJordan.coordinateDeriv c g₁)
                      (PauliJordan.coordinateDeriv d g₂) Ψ₁.val Ψ₂.val) +
              (((2 * Real.pi * m) ^ 2 / 2 : ℝ) : ℂ) *
                wickSubtractedSegalForm m hm g₁ g₂ Ψ₁.val Ψ₂.val)) :
    (∀ x y : MinkowskiSpace, Q x y = normalOrderedStressSplitForm m hm x y a b Ψ₁ Ψ₂) ∧
    (∀ x : MinkowskiSpace, Q x x = normalOrderedStressForm m hm x a b Ψ₁ Ψ₂) := by
  set S : MinkowskiSpace → MinkowskiSpace → ℂ := fun x y =>
    normalOrderedStressSplitForm m hm x y a b Ψ₁ Ψ₂
  have hS_cont : Continuous (fun p : MinkowskiSpace × MinkowskiSpace => S p.fst p.snd) :=
    (normalOrderedStressSplitForm_contDiff m hm a b Ψ₁ Ψ₂).continuous
  have hD_zero := continuous_two_eq_zero_of_smear_zero (fun x y => Q x y - S x y)
    (hQ_cont.sub hS_cont) fun g₁ g₂ hg₁ hg₂ => by
      have he : Continuous (fun p : PauliJordan.Position × PauliJordan.Position =>
          (WithLp.ofLp p.fst, WithLp.ofLp p.snd)) :=
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).continuous.comp
          continuous_fst).prodMk
          ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).continuous.comp continuous_snd)
      have hQ_prod_int : Integrable (fun p : PauliJordan.Position × PauliJordan.Position =>
          (g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) * Q (WithLp.ofLp p.fst) (WithLp.ofLp p.snd)) := by
        have hcs : HasCompactSupport (fun p : PauliJordan.Position × PauliJordan.Position =>
            (g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) * Q (WithLp.ofLp p.fst) (WithLp.ofLp p.snd)) := by
          refine HasCompactSupport.of_support_subset_isCompact
            (hg₁.isCompact.prod hg₂.isCompact) ?_
          intro p hp
          rw [Function.mem_support] at hp
          have h1 : g₁ p.fst ≠ 0 := by intro h0; apply hp; simp [h0]
          have h2 : g₂ p.snd ≠ 0 := by intro h0; apply hp; simp [h0]
          exact ⟨subset_tsupport _ h1, subset_tsupport _ h2⟩
        have hcont : Continuous (fun p : PauliJordan.Position × PauliJordan.Position =>
            (g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) * Q (WithLp.ofLp p.fst) (WithLp.ofLp p.snd)) :=
          (((Complex.continuous_ofReal.comp (g₁.continuous.comp continuous_fst)).mul
            (Complex.continuous_ofReal.comp (g₂.continuous.comp continuous_snd))).mul
              (hQ_cont.comp he))
        exact hcont.integrable_of_hasCompactSupport hcs
      have hS_prod_int : Integrable (fun p : PauliJordan.Position × PauliJordan.Position =>
          (g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) * S (WithLp.ofLp p.fst) (WithLp.ofLp p.snd)) :=
        integrable_smear_normalOrderedStressSplitForm m hm a b g₁ g₂ Ψ₁ Ψ₂
      have hsub : (fun p : PauliJordan.Position × PauliJordan.Position =>
          (g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) *
            (Q (WithLp.ofLp p.fst) (WithLp.ofLp p.snd) -
              S (WithLp.ofLp p.fst) (WithLp.ofLp p.snd))) =
          fun p =>
            (g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) * Q (WithLp.ofLp p.fst) (WithLp.ofLp p.snd) -
            (g₁ p.fst : ℂ) * (g₂ p.snd : ℂ) * S (WithLp.ofLp p.fst) (WithLp.ofLp p.snd) := by
        funext p; ring
      rw [hsub, integral_sub hQ_prod_int hS_prod_int, Measure.volume_eq_prod,
        integral_prod _ hQ_prod_int, integral_prod _ hS_prod_int,
        hQ_smear g₁ g₂ hg₁ hg₂,
        smear_normalOrderedStressSplitForm_eq_wickSubtractedSegal, sub_self]
  exact ⟨fun x y => sub_eq_zero.mp (hD_zero x y), fun x => sub_eq_zero.mp (hD_zero x x)⟩

end ModeActionAndSegalWickAgreement

section StructuralAndPoincareProperties

private theorem coherentOp_comm_of_diag {m : ℝ} {hm : 0 < m}
    (A B : coherentStateSpan m hm →ₗ[ℂ] coherentStateSpan m hm)
    (α β : oneParticleSchwartzRange m hm → ℂ)
    (hA : ∀ u, A (coherentBasis m hm u) = α u • coherentBasis m hm u)
    (hB : ∀ u, B (coherentBasis m hm u) = β u • coherentBasis m hm u)
    (Ψ : coherentStateSpan m hm) :
    A (B Ψ) = B (A Ψ) := by
  have heq : A.comp B = B.comp A := by
    apply (coherentBasis m hm).ext
    intro u
    simp only [LinearMap.comp_apply, hA, hB, map_smul, smul_smul, mul_comm]
  exact congrArg (fun L : coherentStateSpan m hm →ₗ[ℂ] coherentStateSpan m hm => L Ψ) heq

private theorem normalOrderedBilinear_hermitian (m : ℝ) (hm : 0 < m)
    (A B : coherentStateSpan m hm →ₗ[ℂ] coherentStateSpan m hm)
    (hcomm : ∀ Ψ, A (B Ψ) = B (A Ψ))
    (Ψ₁ Ψ₂ : coherentStateSpan m hm) :
    starRingEnd ℂ (normalOrderedBilinear m hm A B Ψ₂ Ψ₁) =
      normalOrderedBilinear m hm A B Ψ₁ Ψ₂ := by
  unfold normalOrderedBilinear
  simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, inner_conj_symm, hcomm]
  ring

private theorem normalOrderedBilinear_comm (m : ℝ) (hm : 0 < m)
    (A B : coherentStateSpan m hm →ₗ[ℂ] coherentStateSpan m hm)
    (hcomm : ∀ Ψ, A (B Ψ) = B (A Ψ))
    (Ψ₁ Ψ₂ : coherentStateSpan m hm) :
    normalOrderedBilinear m hm A B Ψ₁ Ψ₂ = normalOrderedBilinear m hm B A Ψ₁ Ψ₂ := by
  unfold normalOrderedBilinear
  simp only [LinearMap.coe_mk, AddHom.coe_mk, hcomm]
  ring

theorem normalOrderedStressSplitForm_hermitian (m : ℝ) (hm : 0 < m)
    (x y : MinkowskiSpace) (a b : Fin 4) (Ψ₁ Ψ₂ : coherentStateSpan m hm) :
    starRingEnd ℂ (normalOrderedStressSplitForm m hm x y a b Ψ₂ Ψ₁) =
      normalOrderedStressSplitForm m hm x y a b Ψ₁ Ψ₂ := by
  have hF : starRingEnd ℂ (normalOrderedFieldProd m hm x y Ψ₂ Ψ₁) =
      normalOrderedFieldProd m hm x y Ψ₁ Ψ₂ :=
    normalOrderedBilinear_hermitian m hm _ _
      (coherentOp_comm_of_diag _ _ _ _
        (fieldAnnihilateOp_coherentBasis m hm x) (fieldAnnihilateOp_coherentBasis m hm y)) Ψ₁ Ψ₂
  have hD (c d : Fin 4) : starRingEnd ℂ (normalOrderedDerivProd m hm c d x y Ψ₂ Ψ₁) =
      normalOrderedDerivProd m hm c d x y Ψ₁ Ψ₂ :=
    normalOrderedBilinear_hermitian m hm _ _
      (coherentOp_comm_of_diag _ _ _ _
        (fieldDerivAnnihilateOp_coherentBasis m hm c x)
        (fieldDerivAnnihilateOp_coherentBasis m hm d y)) Ψ₁ Ψ₂
  rw [normalOrderedStressSplitForm_apply, normalOrderedStressSplitForm_apply]
  simp only [map_sub, map_mul, map_add, map_sum, Complex.conj_ofReal, hD, hF]

theorem normalOrderedStressForm_hermitian (m : ℝ) (hm : 0 < m)
    (x : MinkowskiSpace) (a b : Fin 4) (Ψ₁ Ψ₂ : coherentStateSpan m hm) :
    starRingEnd ℂ (normalOrderedStressForm m hm x a b Ψ₂ Ψ₁) =
      normalOrderedStressForm m hm x a b Ψ₁ Ψ₂ :=
  normalOrderedStressSplitForm_hermitian m hm x x a b Ψ₁ Ψ₂

theorem normalOrderedStressForm_diag_im_zero (m : ℝ) (hm : 0 < m)
    (x : MinkowskiSpace) (a b : Fin 4) (Ψ : coherentStateSpan m hm) :
    (normalOrderedStressForm m hm x a b Ψ Ψ).im = 0 := by
  have h := congrArg Complex.im (normalOrderedStressForm_hermitian m hm x a b Ψ Ψ)
  simp only [Complex.conj_im] at h
  linarith

theorem normalOrderedStressForm_symm_indices (m : ℝ) (hm : 0 < m)
    (x : MinkowskiSpace) (a b : Fin 4) (Ψ₁ Ψ₂ : coherentStateSpan m hm) :
    normalOrderedStressForm m hm x a b Ψ₁ Ψ₂ =
      normalOrderedStressForm m hm x b a Ψ₁ Ψ₂ := by
  unfold normalOrderedStressForm
  rw [normalOrderedStressSplitForm_apply, normalOrderedStressSplitForm_apply]
  have hD : normalOrderedDerivProd m hm a b x x Ψ₁ Ψ₂ =
      normalOrderedDerivProd m hm b a x x Ψ₁ Ψ₂ :=
    normalOrderedBilinear_comm m hm _ _
      (coherentOp_comm_of_diag _ _ _ _
        (fieldDerivAnnihilateOp_coherentBasis m hm a x)
        (fieldDerivAnnihilateOp_coherentBasis m hm b x)) Ψ₁ Ψ₂
  have hη : CurvedNullToTensor.minkowskiMat (d := 4) a b =
      CurvedNullToTensor.minkowskiMat (d := 4) b a := by
    fin_cases a <;> fin_cases b <;> rfl
  rw [hD, hη]

theorem normalOrderedStressForm_vacuum_eq_zero (m : ℝ) (hm : 0 < m)
    (x : MinkowskiSpace) (a b : Fin 4) :
    normalOrderedStressForm m hm x a b (vacuumVec m hm) (vacuumVec m hm) = 0 := by
  rw [vacuumVec_eq_wedgeWeylVec_zero]
  have hF0 : fieldAnnihilateOp m hm x (wedgeWeylVec m hm 0) = 0 := by
    rw [fieldAnnihilateOp_wedgeWeylVec, positiveFreqEval_I_restriction]
    have h0 : classicalWaveFourier m hm 0 x = 0 := by
      unfold classicalWaveFourier
      simp [massShellRestrictionFn_zero]
    rw [h0, map_zero, mul_zero, zero_smul]
  have hD0 (c : Fin 4) : fieldDerivAnnihilateOp m hm c x (wedgeWeylVec m hm 0) = 0 := by
    rw [fieldDerivAnnihilateOp_wedgeWeylVec, positiveFreqDerivEval_I_restriction, map_zero]
    have h0 : classicalWaveFourier m hm 0 x = 0 := by
      unfold classicalWaveFourier
      simp [massShellRestrictionFn_zero]
    rw [h0, map_zero, mul_zero, zero_smul]
  unfold normalOrderedStressForm
  rw [normalOrderedStressSplitForm_apply]
  have hFp : normalOrderedFieldProd m hm x x (wedgeWeylVec m hm 0) (wedgeWeylVec m hm 0) = 0 := by
    unfold normalOrderedFieldProd normalOrderedBilinear
    simp [hF0]
  have hDp (c d : Fin 4) :
      normalOrderedDerivProd m hm c d x x (wedgeWeylVec m hm 0) (wedgeWeylVec m hm 0) = 0 := by
    unfold normalOrderedDerivProd normalOrderedBilinear
    simp [hD0]
  simp [hFp, hDp]

private theorem massShellRestrictionFn_poincareActTestFn_aux (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (f : SchwartzSpace4) (p : PauliJordan.Momentum) :
    massShellRestrictionFn m hm (poincareActTestFn g f) p =
      Complex.exp ((2 * Real.pi *
        inner ℝ (WithLp.toLp 2 g.fst) (massShellEmbed m hm p) : ℝ) * Complex.I) *
        massShellRestrictionFn m hm f
          (FockAntiunitary.lorentzShellMap m (sl2c_to_lorentz g.snd) p) := by
  have hFourier (q : SchwartzSpace4) (z : PauliJordan.Position) :
      FourierTransform.fourierInv (toComplexSchwartz q) z =
        FourierTransform.fourierInv (fun y => (q y : ℂ)) z :=
    congrFun (SchwartzMap.fourierInv_coe (toComplexSchwartz q)) z
  unfold massShellRestrictionFn
  rw [hFourier, PoincareFourierAction.fourierInv_poincareActTestFn, hFourier,
    ← FockAntiunitary.embed_lorentzShellMap m hm (sl2c_to_lorentz g.snd) p]

private theorem classicalWaveFourier_poincareActTestFn_aux (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (f : SchwartzSpace4) (x : MinkowskiSpace) :
    classicalWaveFourier m hm (poincareActTestFn g f) x =
      classicalWaveFourier m hm f (((sl2c_to_lorentz g.snd)⁻¹).val.mulVec (x - g.fst)) := by
  let Λ : RestrictedLorentzGroup := sl2c_to_lorentz g.snd
  let φ : PauliJordan.Momentum → PauliJordan.Momentum := FockAntiunitary.lorentzShellMap m Λ
  have hφ_mp : MeasurePreserving φ (massShellMeasure m hm) (massShellMeasure m hm) :=
    FockAntiunitary.lorentzShellMap_measurePreserving m hm Λ
  have hφ_emb : MeasurableEmbedding φ :=
    (MassShellLorentz.shellHomeomorph m hm
      (MassShellLorentz.transposeLorentz Λ)).measurableEmbedding
  unfold classicalWaveFourier
  have hpoint (p : PauliJordan.Momentum) :
      Complex.exp ((2 * Real.pi *
        inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p) : ℝ) * Complex.I) *
        starRingEnd ℂ (massShellRestrictionFn m hm (poincareActTestFn g f) p) =
      Complex.exp ((2 * Real.pi *
        inner ℝ (WithLp.toLp 2 ((Λ⁻¹).val.mulVec (x - g.fst)))
          (massShellEmbed m hm (φ p)) : ℝ) * Complex.I) *
        starRingEnd ℂ (massShellRestrictionFn m hm f (φ p)) := by
    rw [massShellRestrictionFn_poincareActTestFn_aux, map_mul, ← Complex.exp_conj, ← mul_assoc,
      ← Complex.exp_add]
    congr 2
    have hinner :
        inner ℝ (WithLp.toLp 2 ((Λ⁻¹).val.mulVec (x - g.fst))) (massShellEmbed m hm (φ p)) =
          inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p) -
            inner ℝ (WithLp.toLp 2 g.fst) (massShellEmbed m hm p) := by
      have h1 : massShellEmbed m hm (φ p) =
          (PoincareFourierAction.lorentzEuclidean Λ).toContinuousLinearMap.adjoint
            (massShellEmbed m hm p) := by
        rw [FockAntiunitary.embed_lorentzShellMap,
          PoincareFourierAction.lorentzEuclidean_adjoint_apply]
      have h2 : WithLp.toLp 2 ((Λ⁻¹).val.mulVec (x - g.fst)) =
          (PoincareFourierAction.lorentzEuclidean Λ).symm
            (WithLp.toLp 2 x - WithLp.toLp 2 g.fst) := rfl
      rw [h1, h2, ContinuousLinearMap.adjoint_inner_right]
      change inner ℝ (PoincareFourierAction.lorentzEuclidean Λ
        ((PoincareFourierAction.lorentzEuclidean Λ).symm
          (WithLp.toLp 2 x - WithLp.toLp 2 g.fst))) (massShellEmbed m hm p) = _
      rw [(PoincareFourierAction.lorentzEuclidean Λ).apply_symm_apply, inner_sub_left]
    rw [hinner]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  simp_rw [hpoint]
  exact hφ_mp.integral_comp hφ_emb (fun q : PauliJordan.Momentum =>
    Complex.exp ((2 * Real.pi *
      inner ℝ (WithLp.toLp 2 ((Λ⁻¹).val.mulVec (x - g.fst)))
        (massShellEmbed m hm q) : ℝ) * Complex.I) *
      starRingEnd ℂ (massShellRestrictionFn m hm f q))

private theorem classicalWaveFourier_poincareActTestFn_inv (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (f : SchwartzSpace4) (x : MinkowskiSpace) :
    classicalWaveFourier m hm (poincareActTestFn g⁻¹ f) x =
      classicalWaveFourier m hm f ((sl2c_to_lorentz g.snd).val.mulVec x + g.fst) := by
  rw [classicalWaveFourier_poincareActTestFn_aux]
  congr 1
  have h1 : (sl2c_to_lorentz g⁻¹.snd)⁻¹ = sl2c_to_lorentz g.snd := by
    have hg2 : g⁻¹.snd = g.snd⁻¹ := rfl
    rw [hg2, map_inv, inv_inv]
  have h2 : g⁻¹.fst = -((sl2c_to_lorentz g.snd)⁻¹).val.mulVec g.fst := by
    have hg1 : g⁻¹.fst = -lorentzAction (sl2c_to_lorentz g.snd⁻¹) g.fst := rfl
    rw [hg1, map_inv]
    rfl
  rw [h1, h2, sub_neg_eq_add, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    ← RestrictedLorentzGroup.mul_val, mul_inv_cancel, RestrictedLorentzGroup.one_val,
    Matrix.one_mulVec]

private theorem fderiv_classicalWaveFourier_single (m : ℝ) (hm : 0 < m)
    (a : Fin 4) (f : SchwartzSpace4) (x : MinkowskiSpace) :
    fderiv ℝ (classicalWaveFourier m hm f) x (Pi.single a (1 : ℝ)) =
      classicalWaveFourier m hm (PauliJordan.coordinateDeriv a f) x := by
  let line : ℝ → MinkowskiSpace := fun s => x + s • Pi.single a (1 : ℝ)
  let wInt : SchwartzSpace4 → MinkowskiSpace → PauliJordan.Momentum → ℂ := fun q y p =>
    Complex.exp ((2 * Real.pi *
      inner ℝ (WithLp.toLp 2 y) (massShellEmbed m hm p) : ℝ) * Complex.I) *
      starRingEnd ℂ (massShellRestrictionFn m hm q p)
  have hwInt_int (q : SchwartzSpace4) (y : MinkowskiSpace) :
      Integrable (wInt q y) (massShellMeasure m hm) := by
    have hconj : Integrable (fun p : PauliJordan.Momentum =>
        starRingEnd ℂ (massShellRestrictionFn m hm q p)) (massShellMeasure m hm) :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp
        (PauliJordan.restriction_integrable m hm q)
    have hphase : Continuous (fun p : PauliJordan.Momentum =>
        Complex.exp ((2 * Real.pi *
          inner ℝ (WithLp.toLp 2 y) (massShellEmbed m hm p) : ℝ) * Complex.I)) := by
      have he := massShellEmbed_continuous m hm
      fun_prop
    exact hconj.bdd_mul hphase.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        simpa only [Complex.norm_exp_ofReal_mul_I] using (le_refl (1 : ℝ)))
  let F : ℝ → PauliJordan.Momentum → ℂ := fun s => wInt f (line s)
  let F' : ℝ → PauliJordan.Momentum → ℂ := fun s => wInt (PauliJordan.coordinateDeriv a f) (line s)
  have hinner_line (s : ℝ) (p : PauliJordan.Momentum) :
      inner ℝ (WithLp.toLp 2 (line s)) (massShellEmbed m hm p) =
        inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p) + s * massShellEmbed m hm p a := by
    have hsplit : WithLp.toLp 2 (line s) =
        WithLp.toLp 2 x + s • EuclideanSpace.single a (1 : ℝ) := by
      ext i
      by_cases hi : i = a <;> simp [line, hi]
    rw [hsplit, inner_add_left, inner_smul_left]
    simp only [conj_trivial]
    congr 2
    simpa only [one_mul, conj_trivial] using
      EuclideanSpace.inner_single_left a (1 : ℝ) (massShellEmbed m hm p)
  have hbound_int : Integrable (fun p : PauliJordan.Momentum =>
      ‖massShellRestrictionFn m hm (PauliJordan.coordinateDeriv a f) p‖)
      (massShellMeasure m hm) :=
    (PauliJordan.restriction_integrable m hm (PauliJordan.coordinateDeriv a f)).norm
  have hderiv_p (p : PauliJordan.Momentum) (s : ℝ) :
      HasDerivAt (fun r : ℝ => F r p) (F' s p) s := by
    have hlin : HasDerivAt (fun r : ℝ =>
        2 * Real.pi * (inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p) +
          r * massShellEmbed m hm p a))
        (2 * Real.pi * massShellEmbed m hm p a) s := by
      have h1 := ((hasDerivAt_id' s).mul_const (massShellEmbed m hm p a)).const_add
        (inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p))
      exact (h1.const_mul (2 * Real.pi)).congr_deriv (by ring)
    have hexp := ((hlin.ofReal_comp.mul_const Complex.I).cexp).mul_const
      (starRingEnd ℂ (massShellRestrictionFn m hm f p))
    refine (hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by
      dsimp only [F, wInt]
      rw [hinner_line r p])).congr_deriv ?_
    dsimp only [F', wInt]
    rw [hinner_line s p, PauliJordan.restriction_coordinateDeriv, map_mul, map_mul, map_neg,
      map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  have hderivF : HasDerivAt (fun s : ℝ => classicalWaveFourier m hm f (line s))
      (classicalWaveFourier m hm (PauliJordan.coordinateDeriv a f) x) 0 := by
    have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := massShellMeasure m hm) (F := F) (F' := F') (x₀ := (0 : ℝ)) (s := Set.univ)
      (bound := fun p => ‖massShellRestrictionFn m hm (PauliJordan.coordinateDeriv a f) p‖)
      Filter.univ_mem
      (Filter.Eventually.of_forall fun s => (hwInt_int f (line s)).aestronglyMeasurable)
      (hwInt_int f (line 0))
      (hwInt_int (PauliJordan.coordinateDeriv a f) (line 0)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p s _ => by
        dsimp only [F', wInt]
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj])
      hbound_int
      (Filter.Eventually.of_forall fun p s _ => hderiv_p p s)).2
    have hF0 : (fun s : ℝ => ∫ p : PauliJordan.Momentum, F s p ∂(massShellMeasure m hm)) =
        fun s : ℝ => classicalWaveFourier m hm f (line s) := rfl
    have hF'0 : (∫ p : PauliJordan.Momentum, F' 0 p ∂(massShellMeasure m hm)) =
        classicalWaveFourier m hm (PauliJordan.coordinateDeriv a f) x := by
      simp only [F', line, wInt, zero_smul, add_zero]
      rfl
    rw [hF0, hF'0] at h
    exact h
  have hpd_curve : HasDerivAt (fun s : ℝ => classicalWaveFourier m hm f (line s))
      (fderiv ℝ (classicalWaveFourier m hm f) x (Pi.single a (1 : ℝ))) 0 := by
    have hline0 : line 0 = x := by simp [line]
    have hf : HasFDerivAt (classicalWaveFourier m hm f)
        (fderiv ℝ (classicalWaveFourier m hm f) x) (line 0) := by
      rw [hline0]
      exact ((contDiff_classicalWaveFourier m hm f).differentiable (by simp) x).hasFDerivAt
    have hline := ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single a (1 : ℝ))).const_add x
    rw [one_smul] at hline
    exact hf.comp_hasDerivAt (0 : ℝ) hline
  exact hpd_curve.unique hderivF

private theorem classicalWaveFourier_coordinateDeriv_poincareActTestFn_inv (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (f : SchwartzSpace4) (a : Fin 4) (x : MinkowskiSpace) :
    classicalWaveFourier m hm (PauliJordan.coordinateDeriv a (poincareActTestFn g⁻¹ f)) x =
      ∑ r : Fin 4, ((sl2c_to_lorentz g.snd).val r a : ℂ) *
        classicalWaveFourier m hm (PauliJordan.coordinateDeriv r f)
          ((sl2c_to_lorentz g.snd).val.mulVec x + g.fst) := by
  let Λ : Matrix (Fin 4) (Fin 4) ℝ := (sl2c_to_lorentz g.snd).val
  let L : MinkowskiSpace →L[ℝ] MinkowskiSpace := Λ.mulVecLin.toContinuousLinearMap
  have hfun : classicalWaveFourier m hm (poincareActTestFn g⁻¹ f) =
      fun y : MinkowskiSpace => classicalWaveFourier m hm f (L y + g.fst) := by
    funext y
    exact classicalWaveFourier_poincareActTestFn_inv m hm g f y
  have hφ_diff : HasFDerivAt (classicalWaveFourier m hm f)
      (fderiv ℝ (classicalWaveFourier m hm f) (L x + g.fst)) (L x + g.fst) :=
    ((contDiff_classicalWaveFourier m hm f).differentiable (by simp) (L x + g.fst)).hasFDerivAt
  have haff : HasFDerivAt (fun y : MinkowskiSpace => L y + g.fst) L x :=
    L.hasFDerivAt.add_const g.fst
  have hcomp := hφ_diff.comp x haff
  rw [← fderiv_classicalWaveFourier_single, hfun]
  change (fderiv ℝ (classicalWaveFourier m hm f ∘ fun y : MinkowskiSpace => L y + g.fst) x)
      (Pi.single a (1 : ℝ)) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hvec : L (Pi.single a (1 : ℝ)) = ∑ r : Fin 4, Λ r a • Pi.single r (1 : ℝ) := by
    ext i
    simp [L, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hvec, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, Complex.real_smul, fderiv_classicalWaveFourier_single]
  rfl

private theorem quad_matrix_congr_complex (Λ η : Matrix (Fin 4) (Fin 4) ℝ)
    (hη : Λ * η * Λ.transpose = η) (u : Fin 4 → ℂ) :
    (∑ c : Fin 4, ∑ d : Fin 4,
      ((η c d : ℝ) : ℂ) *
        ((∑ r : Fin 4, ((Λ r c : ℝ) : ℂ) * u r) * (∑ s : Fin 4, ((Λ s d : ℝ) : ℂ) * u s))) =
    ∑ r : Fin 4, ∑ s : Fin 4, ((η r s : ℝ) : ℂ) * (u r * u s) := by
  have h1 : ∀ c d : Fin 4,
      ((η c d : ℝ) : ℂ) *
        ((∑ r : Fin 4, ((Λ r c : ℝ) : ℂ) * u r) * (∑ s : Fin 4, ((Λ s d : ℝ) : ℂ) * u s)) =
      ∑ r : Fin 4, ∑ s : Fin 4,
        (((Λ r c * η c d * Λ s d : ℝ) : ℂ)) * (u r * u s) := by
    intro c d
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    push_cast
    ring
  simp_rw [h1]
  trans (∑ r : Fin 4, ∑ s : Fin 4,
      (∑ c : Fin 4, ∑ d : Fin 4, ((Λ r c * η c d * Λ s d : ℝ) : ℂ)) * (u r * u s))
  · simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    trans (∑ d : Fin 4, ∑ r : Fin 4, ∑ c : Fin 4, ∑ s : Fin 4,
        ((Λ r c * η c d * Λ s d : ℝ) : ℂ) * (u r * u s))
    · refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    trans (∑ c : Fin 4, ∑ s : Fin 4, ∑ d : Fin 4,
        ((Λ r c * η c d * Λ s d : ℝ) : ℂ) * (u r * u s))
    · refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
    rw [Finset.sum_comm]
  · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    have h : (Λ * η * Λ.transpose) r s = η r s := by rw [hη]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] at h
    rw [Finset.sum_comm] at h
    have hC : (∑ c : Fin 4, ∑ d : Fin 4, ((Λ r c * η c d * Λ s d : ℝ) : ℂ)) =
        ((η r s : ℝ) : ℂ) := by
      exact_mod_cast h
    rw [hC]

private theorem poincareCoherentOp_wedgeWeylVec (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (f : SchwartzSpace4) :
    poincareCoherentOp m hm g (wedgeWeylVec m hm f) =
      wedgeWeylVec m hm (poincareActTestFn g f) :=
  Subtype.ext (poincare_wedgeWeylState m hm g f)

theorem normalOrderedStressForm_poincare_covariant (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (x : MinkowskiSpace) (a b : Fin 4)
    (Ψ₁ Ψ₂ : coherentStateSpan m hm) :
    normalOrderedStressForm m hm x a b
        (poincareCoherentOp m hm g⁻¹ Ψ₁) (poincareCoherentOp m hm g⁻¹ Ψ₂) =
      ∑ r : Fin 4, ∑ s : Fin 4,
        (((sl2c_to_lorentz g.snd).val r a * (sl2c_to_lorentz g.snd).val s b : ℝ) : ℂ) *
          normalOrderedStressForm m hm
            ((sl2c_to_lorentz g.snd).val.mulVec x + g.fst) r s Ψ₁ Ψ₂ := by
  let Λ : Matrix (Fin 4) (Fin 4) ℝ := (sl2c_to_lorentz g.snd).val
  let y : MinkowskiSpace := Λ.mulVec x + g.fst
  refine coherentStateSpan_induction
    (P := fun Φ₁ =>
      normalOrderedStressForm m hm x a b
          (poincareCoherentOp m hm g⁻¹ Φ₁) (poincareCoherentOp m hm g⁻¹ Ψ₂) =
        ∑ r : Fin 4, ∑ s : Fin 4,
          ((Λ r a * Λ s b : ℝ) : ℂ) * normalOrderedStressForm m hm y r s Φ₁ Ψ₂)
    ?_ ?_ ?_ ?_ Ψ₁
  · intro f₁
    refine coherentStateSpan_induction
      (P := fun Φ₂ =>
        normalOrderedStressForm m hm x a b
            (poincareCoherentOp m hm g⁻¹ (wedgeWeylVec m hm f₁))
            (poincareCoherentOp m hm g⁻¹ Φ₂) =
          ∑ r : Fin 4, ∑ s : Fin 4,
            ((Λ r a * Λ s b : ℝ) : ℂ) *
              normalOrderedStressForm m hm y r s (wedgeWeylVec m hm f₁) Φ₂)
      ?_ ?_ ?_ ?_ Ψ₂
    · intro f₂
      rw [poincareCoherentOp_wedgeWeylVec, poincareCoherentOp_wedgeWeylVec]
      let f₁' := poincareActTestFn g⁻¹ f₁
      let f₂' := poincareActTestFn g⁻¹ f₂
      have hinner : @inner ℂ (ScalarFockSpace m hm) _
          (wedgeWeylState m hm f₁') (wedgeWeylState m hm f₂') =
          @inner ℂ (ScalarFockSpace m hm) _
            (wedgeWeylState m hm f₁) (wedgeWeylState m hm f₂) := by
        dsimp only [f₁', f₂']
        rw [← poincare_wedgeWeylState, ← poincare_wedgeWeylState]
        exact BoseFockSpace.secondQuantization_inner (OneParticleSpace m hm)
          (FockAntiunitary.poincareOneParticle m hm g⁻¹)
          (wedgeWeylState m hm f₁) (wedgeWeylState m hm f₂)
      have hfield : coherentTransitionField m hm f₁' f₂' x =
          coherentTransitionField m hm f₁ f₂ y := by
        unfold coherentTransitionField
        rw [positiveFreqEval_I_restriction, positiveFreqEval_I_restriction,
          positiveFreqEval_I_restriction, positiveFreqEval_I_restriction,
          classicalWaveFourier_poincareActTestFn_inv, classicalWaveFourier_poincareActTestFn_inv]
      have hderiv (c : Fin 4) : coherentTransitionFieldDeriv m hm c f₁' f₂' x =
          ∑ r : Fin 4, ((Λ r c : ℝ) : ℂ) * coherentTransitionFieldDeriv m hm r f₁ f₂ y := by
        unfold coherentTransitionFieldDeriv
        dsimp only [f₁', f₂']
        rw [positiveFreqDerivEval_I_restriction, positiveFreqDerivEval_I_restriction,
          classicalWaveFourier_coordinateDeriv_poincareActTestFn_inv,
          classicalWaveFourier_coordinateDeriv_poincareActTestFn_inv]
        change starRingEnd ℂ ((canonicalWaveScale : ℂ) * Complex.I *
              starRingEnd ℂ (∑ r : Fin 4, ((Λ r c : ℝ) : ℂ) *
                classicalWaveFourier m hm (PauliJordan.coordinateDeriv r f₁) y)) +
            (canonicalWaveScale : ℂ) * Complex.I *
              starRingEnd ℂ (∑ r : Fin 4, ((Λ r c : ℝ) : ℂ) *
                classicalWaveFourier m hm (PauliJordan.coordinateDeriv r f₂) y) = _
        simp only [map_sum, map_mul, Complex.conj_ofReal, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [positiveFreqDerivEval_I_restriction, positiveFreqDerivEval_I_restriction]
        simp only [map_mul, Complex.conj_ofReal]
        ring
      have hmink_eq : CurvedNullToTensor.minkowskiMat (d := 4) = minkowskiMetric :=
        PlanesToLinearizedEinstein.minkowskiMat_four_eq_minkowskiMetric
      have hη1 : Λ.transpose * CurvedNullToTensor.minkowskiMat (d := 4) * Λ =
          CurvedNullToTensor.minkowskiMat (d := 4) := by
        rw [hmink_eq]
        exact (sl2c_to_lorentz g.snd).property.1
      have hη2 : Λ * CurvedNullToTensor.minkowskiMat (d := 4) * Λ.transpose =
          CurvedNullToTensor.minkowskiMat (d := 4) := by
        rw [hmink_eq]
        exact MassShellLorentz.lorentz_transpose_metric (sl2c_to_lorentz g.snd)
      have hηab : ((CurvedNullToTensor.minkowskiMat (d := 4) a b : ℝ) : ℂ) =
          ∑ r : Fin 4, ∑ s : Fin 4,
            ((Λ r a * Λ s b : ℝ) : ℂ) *
              ((CurvedNullToTensor.minkowskiMat (d := 4) r s : ℝ) : ℂ) := by
        have h : (Λ.transpose * CurvedNullToTensor.minkowskiMat (d := 4) * Λ) a b =
            CurvedNullToTensor.minkowskiMat (d := 4) a b := by rw [hη1]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] at h
        rw [Finset.sum_comm] at h
        have hC : (∑ r : Fin 4, ∑ s : Fin 4,
            ((Λ r a * CurvedNullToTensor.minkowskiMat (d := 4) r s * Λ s b : ℝ) : ℂ)) =
            ((CurvedNullToTensor.minkowskiMat (d := 4) a b : ℝ) : ℂ) := by
          exact_mod_cast h
        rw [← hC]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        push_cast; ring
      have hkin : (∑ c : Fin 4, ∑ d : Fin 4,
            ((CurvedNullToTensor.minkowskiMat (d := 4) c d : ℝ) : ℂ) *
              (coherentTransitionFieldDeriv m hm c f₁' f₂' x *
                coherentTransitionFieldDeriv m hm d f₁' f₂' x)) =
          ∑ r : Fin 4, ∑ s : Fin 4,
            ((CurvedNullToTensor.minkowskiMat (d := 4) r s : ℝ) : ℂ) *
              (coherentTransitionFieldDeriv m hm r f₁ f₂ y *
                coherentTransitionFieldDeriv m hm s f₁ f₂ y) := by
        simp_rw [hderiv]
        exact quad_matrix_congr_complex Λ (CurvedNullToTensor.minkowskiMat (d := 4)) hη2
          (fun r => coherentTransitionFieldDeriv m hm r f₁ f₂ y)
      have hpair (u₁ u₂ : SchwartzSpace4) (z : MinkowskiSpace) (i j : Fin 4) :
          normalOrderedStressForm m hm z i j (wedgeWeylVec m hm u₁) (wedgeWeylVec m hm u₂) =
          (coherentTransitionFieldDeriv m hm i u₁ u₂ z *
              coherentTransitionFieldDeriv m hm j u₁ u₂ z -
            ((CurvedNullToTensor.minkowskiMat (d := 4) i j : ℝ) : ℂ) *
              (((1 / 2 : ℝ) : ℂ) *
                  (∑ c : Fin 4, ∑ d : Fin 4,
                    ((CurvedNullToTensor.minkowskiMat (d := 4) c d : ℝ) : ℂ) *
                      (coherentTransitionFieldDeriv m hm c u₁ u₂ z *
                        coherentTransitionFieldDeriv m hm d u₁ u₂ z)) +
                (((2 * Real.pi * m) ^ 2 / 2 : ℝ) : ℂ) *
                  (coherentTransitionField m hm u₁ u₂ z *
                    coherentTransitionField m hm u₁ u₂ z))) *
          @inner ℂ (ScalarFockSpace m hm) _ (wedgeWeylState m hm u₁) (wedgeWeylState m hm u₂) := by
        unfold normalOrderedStressForm
        rw [normalOrderedStressSplitForm_apply]
        simp_rw [normalOrderedDerivProd_wedgeWeylVec, normalOrderedFieldProd_wedgeWeylVec]
        simp only [← Finset.sum_mul, ← mul_assoc]
        ring
      change normalOrderedStressForm m hm x a b (wedgeWeylVec m hm f₁') (wedgeWeylVec m hm f₂') = _
      rw [hpair f₁' f₂' x a b, hinner, hkin, hfield, hderiv a, hderiv b]
      simp_rw [hpair f₁ f₂ y]
      set K : ℂ := ((1 / 2 : ℝ) : ℂ) *
          (∑ c : Fin 4, ∑ d : Fin 4,
            ((CurvedNullToTensor.minkowskiMat (d := 4) c d : ℝ) : ℂ) *
              (coherentTransitionFieldDeriv m hm c f₁ f₂ y *
                coherentTransitionFieldDeriv m hm d f₁ f₂ y)) +
        (((2 * Real.pi * m) ^ 2 / 2 : ℝ) : ℂ) *
          (coherentTransitionField m hm f₁ f₂ y * coherentTransitionField m hm f₁ f₂ y)
      set ip : ℂ := @inner ℂ (ScalarFockSpace m hm) _
        (wedgeWeylState m hm f₁) (wedgeWeylState m hm f₂)
      have hprod :
          (∑ r : Fin 4, ((Λ r a : ℝ) : ℂ) * coherentTransitionFieldDeriv m hm r f₁ f₂ y) *
            (∑ s : Fin 4, ((Λ s b : ℝ) : ℂ) * coherentTransitionFieldDeriv m hm s f₁ f₂ y) =
          ∑ r : Fin 4, ∑ s : Fin 4,
            ((Λ r a * Λ s b : ℝ) : ℂ) *
              (coherentTransitionFieldDeriv m hm r f₁ f₂ y *
                coherentTransitionFieldDeriv m hm s f₁ f₂ y) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        push_cast; ring
      rw [hprod, hηab, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    · simp
    · intro Φ₂ Φ₂' h1 h2
      rw [map_add, map_add, h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_add, mul_add]
    · intro c Φ₂ h1
      rw [map_smul, map_smul, smul_eq_mul, h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul, smul_eq_mul]
      ring
  · simp
  · intro Φ₁ Φ₁' h1 h2
    rw [map_add, map_add, LinearMap.add_apply, h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_add, LinearMap.add_apply, mul_add]
  · intro c Φ₁ h1
    rw [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
    ring

end StructuralAndPoincareProperties

section CoherentExpectationAndConservation

theorem normalOrderedStressForm_wedgeWeylVec_pair (m : ℝ) (hm : 0 < m)
    (f₁ f₂ : SchwartzSpace4) (x : MinkowskiSpace) (a b : Fin 4) :
    normalOrderedStressForm m hm x a b (wedgeWeylVec m hm f₁) (wedgeWeylVec m hm f₂) =
      (coherentTransitionFieldDeriv m hm a f₁ f₂ x *
          coherentTransitionFieldDeriv m hm b f₁ f₂ x -
        ((CurvedNullToTensor.minkowskiMat (d := 4) a b : ℝ) : ℂ) *
          (((1 / 2 : ℝ) : ℂ) *
              (∑ c : Fin 4, ∑ d : Fin 4,
                ((CurvedNullToTensor.minkowskiMat (d := 4) c d : ℝ) : ℂ) *
                  (coherentTransitionFieldDeriv m hm c f₁ f₂ x *
                    coherentTransitionFieldDeriv m hm d f₁ f₂ x)) +
            (((2 * Real.pi * m) ^ 2 / 2 : ℝ) : ℂ) *
              (coherentTransitionField m hm f₁ f₂ x *
                coherentTransitionField m hm f₁ f₂ x))) *
      @inner ℂ (ScalarFockSpace m hm) _ (wedgeWeylState m hm f₁) (wedgeWeylState m hm f₂) := by
  unfold normalOrderedStressForm
  rw [normalOrderedStressSplitForm_apply]
  simp_rw [normalOrderedDerivProd_wedgeWeylVec, normalOrderedFieldProd_wedgeWeylVec]
  simp only [← Finset.sum_mul, ← mul_assoc]
  ring

private theorem wedgeWeylState_inner_self (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    @inner ℂ (ScalarFockSpace m hm) _ (wedgeWeylState m hm f) (wedgeWeylState m hm f) = 1 := by
  let u : OneParticleSpace m hm := massShellRestriction m hm f
  have hw : toFock m hm (wedgeWeylState m hm f) =
      Complex.exp ((-(‖u‖ ^ 2 / 2) : ℝ)) • expVec (Complex.I • u) :=
    wedgeWeylState_eq_expVec m hm f
  change @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _
    (toFock m hm (wedgeWeylState m hm f)) (toFock m hm (wedgeWeylState m hm f)) = 1
  rw [hw, inner_smul_left, inner_smul_right, inner_expVec, inner_smul_left, inner_smul_right,
    Complex.conj_I, inner_self_eq_norm_sq_to_K, ← Complex.exp_conj, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  push_cast
  linear_combination -((‖u‖ : ℂ) ^ 2) * Complex.I_sq

private theorem coherentTransitionField_diag (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x : MinkowskiSpace) :
    coherentTransitionField m hm f f x = (classicalWave m hm f x : ℂ) := by
  unfold coherentTransitionField classicalWave
  rw [positiveFreqEval_I_restriction]
  set z : ℂ := classicalWaveFourier m hm f x
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, RingHomCompTriple.comp_apply,
    RingHom.id_apply]
  have hsub : z - starRingEnd ℂ z = 2 * (z.im : ℂ) * Complex.I := by
    rw [Complex.sub_conj]
    push_cast
    ring
  push_cast
  linear_combination -Complex.I * (canonicalWaveScale : ℂ) * hsub -
    2 * (canonicalWaveScale : ℂ) * (z.im : ℂ) * Complex.I_sq

private theorem coherentTransitionFieldDeriv_diag (m : ℝ) (hm : 0 < m)
    (a : Fin 4) (f : SchwartzSpace4) (x : MinkowskiSpace) :
    coherentTransitionFieldDeriv m hm a f f x =
      (CoordinateCurvature.pd a (classicalWave m hm f) x : ℂ) := by
  unfold coherentTransitionFieldDeriv
  rw [positiveFreqDerivEval_eq_positiveFreqEval_coordinateDeriv]
  change coherentTransitionField m hm (PauliJordan.coordinateDeriv a f)
    (PauliJordan.coordinateDeriv a f) x = _
  rw [coherentTransitionField_diag, ClassicalWaveModularEnergy.pd_classicalWave]

theorem normalOrderedStressForm_wedgeWeylVec_diag (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x : MinkowskiSpace) (a b : Fin 4) :
    normalOrderedStressForm m hm x a b (wedgeWeylVec m hm f) (wedgeWeylVec m hm f) =
      (classicalWaveStressEnergy m hm f x a b : ℂ) := by
  rw [normalOrderedStressForm_wedgeWeylVec_pair, wedgeWeylState_inner_self, mul_one,
    coherentTransitionField_diag]
  simp_rw [coherentTransitionFieldDeriv_diag]
  unfold classicalWaveStressEnergy CurvedFieldConservation.scalarStressEnergy
    CurvedFieldConservation.scalarKinetic classicalMassPotential
  simp only [Matrix.of_apply]
  have hinv : (CurvedNullToTensor.minkowskiMat (d := 4))⁻¹ =
      CurvedNullToTensor.minkowskiMat (d := 4) :=
    Matrix.inv_eq_right_inv CurvedNullToTensor.minkowskiMat_mul_self
  rw [hinv]
  push_cast
  ring

theorem normalOrderedStressAvg_eq_classicalWaveStressEnergy (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x : MinkowskiSpace) :
    normalOrderedStressAvg m hm f x = classicalWaveStressEnergy m hm f x := by
  ext a b
  simp only [normalOrderedStressAvg, Matrix.of_apply, normalOrderedStressForm_wedgeWeylVec_diag,
    Complex.ofReal_re]

private theorem minkowskiMat_isMetricOn_aux :
    CoordinateCurvature.IsMetricOn
      (fun _ : MinkowskiSpace => CurvedNullToTensor.minkowskiMat (d := 4)) Set.univ where
  isOpen := isOpen_univ
  smooth _ _ := contDiffOn_const
  symm _ _ := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  det_ne_zero _ _ := by
    have h := congrArg Matrix.det (CurvedNullToTensor.minkowskiMat_mul_self (d := 4))
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact left_ne_zero_of_mul_eq_one h

private theorem classicalWaveFourier_add_aux (m : ℝ) (hm : 0 < m) (f g : SchwartzSpace4)
    (x : MinkowskiSpace) :
    classicalWaveFourier m hm (f + g) x =
      classicalWaveFourier m hm f x + classicalWaveFourier m hm g x := by
  have hint (q : SchwartzSpace4) : Integrable (fun p : PauliJordan.Momentum =>
      Complex.exp ((2 * Real.pi *
        inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p) : ℝ) * Complex.I) *
        starRingEnd ℂ (massShellRestrictionFn m hm q p)) (massShellMeasure m hm) := by
    have hconj : Integrable (fun p : PauliJordan.Momentum =>
        starRingEnd ℂ (massShellRestrictionFn m hm q p)) (massShellMeasure m hm) :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp
        (PauliJordan.restriction_integrable m hm q)
    have hphase : Continuous (fun p : PauliJordan.Momentum =>
        Complex.exp ((2 * Real.pi *
          inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p) : ℝ) * Complex.I)) := by
      have he := massShellEmbed_continuous m hm
      fun_prop
    exact hconj.bdd_mul hphase.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        simpa only [Complex.norm_exp_ofReal_mul_I] using (le_refl (1 : ℝ)))
  unfold classicalWaveFourier
  rw [← integral_add (hint f) (hint g)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [massShellRestrictionFn_add, Pi.add_apply, map_add, mul_add]

private theorem classicalWaveFourier_smul_aux (m : ℝ) (hm : 0 < m) (r : ℝ)
    (f : SchwartzSpace4) (x : MinkowskiSpace) :
    classicalWaveFourier m hm (r • f) x = (r : ℂ) * classicalWaveFourier m hm f x := by
  unfold classicalWaveFourier
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [massShellRestrictionFn_smul, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
  ring

private theorem classicalWaveFourier_sub_aux (m : ℝ) (hm : 0 < m) (f g : SchwartzSpace4)
    (x : MinkowskiSpace) :
    classicalWaveFourier m hm (f - g) x =
      classicalWaveFourier m hm f x - classicalWaveFourier m hm g x := by
  have hsub : f - g = f + (-1 : ℝ) • g := by rw [neg_one_smul, sub_eq_add_neg]
  rw [hsub, classicalWaveFourier_add_aux, classicalWaveFourier_smul_aux]
  push_cast
  ring

private theorem pd_re_and_im_coherentTransitionField (m : ℝ) (hm : 0 < m)
    (a : Fin 4) (f₁ f₂ : SchwartzSpace4) (x : MinkowskiSpace) :
    CoordinateCurvature.pd a (fun y => (coherentTransitionField m hm f₁ f₂ y).re) x =
        (coherentTransitionFieldDeriv m hm a f₁ f₂ x).re ∧
      CoordinateCurvature.pd a (fun y => (coherentTransitionField m hm f₁ f₂ y).im) x =
        (coherentTransitionFieldDeriv m hm a f₁ f₂ x).im := by
  have hF1 := ((contDiff_classicalWaveFourier m hm f₁).differentiable (by simp) x).hasFDerivAt
  have hF2 := ((contDiff_classicalWaveFourier m hm f₂).differentiable (by simp) x).hasFDerivAt
  have hP1 : HasFDerivAt
      (fun y => starRingEnd ℂ (positiveFreqEval m hm y (Complex.I • massShellRestriction m hm f₁)))
      (((-(canonicalWaveScale : ℂ) * Complex.I) : ℂ) •
        fderiv ℝ (classicalWaveFourier m hm f₁) x) x := by
    have hfun : (fun y => starRingEnd ℂ
          (positiveFreqEval m hm y (Complex.I • massShellRestriction m hm f₁))) =
        fun y => ((-(canonicalWaveScale : ℂ) * Complex.I) : ℂ) •
          classicalWaveFourier m hm f₁ y := by
      funext y
      rw [positiveFreqEval_I_restriction, smul_eq_mul]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, RingHomCompTriple.comp_apply,
        RingHom.id_apply]
      ring
    rw [hfun]
    exact hF1.const_smul (-(canonicalWaveScale : ℂ) * Complex.I)
  have hP2 : HasFDerivAt
      (fun y => positiveFreqEval m hm y (Complex.I • massShellRestriction m hm f₂))
      (((canonicalWaveScale : ℂ) * Complex.I) •
        (Complex.conjCLE.toContinuousLinearMap.comp
          (fderiv ℝ (classicalWaveFourier m hm f₂) x))) x := by
    have hfun : (fun y => positiveFreqEval m hm y (Complex.I • massShellRestriction m hm f₂)) =
        fun y => ((canonicalWaveScale : ℂ) * Complex.I) •
          Complex.conjCLE (classicalWaveFourier m hm f₂ y) := by
      funext y
      rw [positiveFreqEval_I_restriction, smul_eq_mul]
      rfl
    rw [hfun]
    exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x hF2).const_smul
      ((canonicalWaveScale : ℂ) * Complex.I)
  have hΦ : HasFDerivAt (coherentTransitionField m hm f₁ f₂)
      (((-(canonicalWaveScale : ℂ) * Complex.I) : ℂ) •
          fderiv ℝ (classicalWaveFourier m hm f₁) x +
        ((canonicalWaveScale : ℂ) * Complex.I) •
          (Complex.conjCLE.toContinuousLinearMap.comp
            (fderiv ℝ (classicalWaveFourier m hm f₂) x))) x :=
    hP1.add hP2
  have heval :
      ((((-(canonicalWaveScale : ℂ) * Complex.I) : ℂ) •
          fderiv ℝ (classicalWaveFourier m hm f₁) x +
        ((canonicalWaveScale : ℂ) * Complex.I) •
          (Complex.conjCLE.toContinuousLinearMap.comp
            (fderiv ℝ (classicalWaveFourier m hm f₂) x))) (Pi.single a (1 : ℝ))) =
      coherentTransitionFieldDeriv m hm a f₁ f₂ x := by
    change ((-(canonicalWaveScale : ℂ) * Complex.I) : ℂ) *
        fderiv ℝ (classicalWaveFourier m hm f₁) x (Pi.single a (1 : ℝ)) +
      ((canonicalWaveScale : ℂ) * Complex.I) *
        (starRingEnd ℂ) (fderiv ℝ (classicalWaveFourier m hm f₂) x (Pi.single a (1 : ℝ))) = _
    rw [fderiv_classicalWaveFourier_single, fderiv_classicalWaveFourier_single]
    unfold coherentTransitionFieldDeriv
    rw [positiveFreqDerivEval_I_restriction, positiveFreqDerivEval_I_restriction]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    ring
  constructor
  · have hre := Complex.reCLM.hasFDerivAt.comp x hΦ
    change (fderiv ℝ (⇑Complex.reCLM ∘ coherentTransitionField m hm f₁ f₂) x)
      (Pi.single a (1 : ℝ)) = _
    rw [hre.fderiv, ContinuousLinearMap.comp_apply, heval]
    rfl
  · have him := Complex.imCLM.hasFDerivAt.comp x hΦ
    change (fderiv ℝ (⇑Complex.imCLM ∘ coherentTransitionField m hm f₁ f₂) x)
      (Pi.single a (1 : ℝ)) = _
    rw [him.fderiv, ContinuousLinearMap.comp_apply, heval]
    rfl

private theorem coherentTransitionField_re_im_eom (m : ℝ) (hm : 0 < m)
    (f₁ f₂ : SchwartzSpace4) (x : MinkowskiSpace) :
    CurvedFieldConservation.covariantDalembertian
        (fun _ => CurvedNullToTensor.minkowskiMat (d := 4))
        (fun y => (coherentTransitionField m hm f₁ f₂ y).re) x =
      deriv (classicalMassPotential m) (coherentTransitionField m hm f₁ f₂ x).re ∧
    CurvedFieldConservation.covariantDalembertian
        (fun _ => CurvedNullToTensor.minkowskiMat (d := 4))
        (fun y => (coherentTransitionField m hm f₁ f₂ y).im) x =
      deriv (classicalMassPotential m) (coherentTransitionField m hm f₁ f₂ x).im := by
  have hderivV (u : ℝ) : deriv (classicalMassPotential m) u = (2 * Real.pi * m) ^ 2 * u := by
    have h : HasDerivAt (classicalMassPotential m) ((2 * Real.pi * m) ^ 2 * u) u := by
      have hp := (((hasDerivAt_pow 2 u).const_mul ((2 * Real.pi * m) ^ 2)).div_const 2)
      refine hp.congr_deriv ?_
      push_cast
      ring
    exact h.deriv
  have hmink_inv : (CurvedNullToTensor.minkowskiMat (d := 4))⁻¹ =
      CurvedNullToTensor.minkowskiMat (d := 4) :=
    Matrix.inv_eq_right_inv CurvedNullToTensor.minkowskiMat_mul_self
  have hchr (a b c : Fin 4) : CoordinateCurvature.christoffel
      (fun _ : MinkowskiSpace => CurvedNullToTensor.minkowskiMat (d := 4)) a b c x = 0 := by
    unfold CoordinateCurvature.christoffel
    simp [CoordinateCurvature.pd_const]
  have hpd2_re (a : Fin 4) :
      CoordinateCurvature.pd a
        (CoordinateCurvature.pd a (fun y => (coherentTransitionField m hm f₁ f₂ y).re)) x =
      (coherentTransitionField m hm
        (PauliJordan.coordinateDeriv a (PauliJordan.coordinateDeriv a f₁))
        (PauliJordan.coordinateDeriv a (PauliJordan.coordinateDeriv a f₂)) x).re := by
    have h1 : CoordinateCurvature.pd a (fun y => (coherentTransitionField m hm f₁ f₂ y).re) =
        fun y => (coherentTransitionField m hm
          (PauliJordan.coordinateDeriv a f₁) (PauliJordan.coordinateDeriv a f₂) y).re := by
      funext y
      rw [(pd_re_and_im_coherentTransitionField m hm a f₁ f₂ y).1]
      unfold coherentTransitionFieldDeriv coherentTransitionField
      rw [positiveFreqDerivEval_eq_positiveFreqEval_coordinateDeriv,
        positiveFreqDerivEval_eq_positiveFreqEval_coordinateDeriv]
    rw [h1, (pd_re_and_im_coherentTransitionField m hm a _ _ x).1]
    unfold coherentTransitionFieldDeriv coherentTransitionField
    rw [positiveFreqDerivEval_eq_positiveFreqEval_coordinateDeriv,
      positiveFreqDerivEval_eq_positiveFreqEval_coordinateDeriv]
  have hpd2_im (a : Fin 4) :
      CoordinateCurvature.pd a
        (CoordinateCurvature.pd a (fun y => (coherentTransitionField m hm f₁ f₂ y).im)) x =
      (coherentTransitionField m hm
        (PauliJordan.coordinateDeriv a (PauliJordan.coordinateDeriv a f₁))
        (PauliJordan.coordinateDeriv a (PauliJordan.coordinateDeriv a f₂)) x).im := by
    have h1 : CoordinateCurvature.pd a (fun y => (coherentTransitionField m hm f₁ f₂ y).im) =
        fun y => (coherentTransitionField m hm
          (PauliJordan.coordinateDeriv a f₁) (PauliJordan.coordinateDeriv a f₂) y).im := by
      funext y
      rw [(pd_re_and_im_coherentTransitionField m hm a f₁ f₂ y).2]
      unfold coherentTransitionFieldDeriv coherentTransitionField
      rw [positiveFreqDerivEval_eq_positiveFreqEval_coordinateDeriv,
        positiveFreqDerivEval_eq_positiveFreqEval_coordinateDeriv]
    rw [h1, (pd_re_and_im_coherentTransitionField m hm a _ _ x).2]
    unfold coherentTransitionFieldDeriv coherentTransitionField
    rw [positiveFreqDerivEval_eq_positiveFreqEval_coordinateDeriv,
      positiveFreqDerivEval_eq_positiveFreqEval_coordinateDeriv]
  have hkg_zero (f : SchwartzSpace4) :
      classicalWaveFourier m hm (PauliJordan.kleinGordon m f) x = 0 := by
    unfold classicalWaveFourier
    rw [PauliJordan.restriction_kleinGordon]
    simp
  have hkg_decomp (f : SchwartzSpace4) :
      classicalWaveFourier m hm
          (PauliJordan.coordinateDeriv 0 (PauliJordan.coordinateDeriv 0 f)) x -
        (classicalWaveFourier m hm
            (PauliJordan.coordinateDeriv 1 (PauliJordan.coordinateDeriv 1 f)) x +
          classicalWaveFourier m hm
            (PauliJordan.coordinateDeriv 2 (PauliJordan.coordinateDeriv 2 f)) x +
          classicalWaveFourier m hm
            (PauliJordan.coordinateDeriv 3 (PauliJordan.coordinateDeriv 3 f)) x) +
        (((2 * Real.pi * m) ^ 2 : ℝ) : ℂ) * classicalWaveFourier m hm f x = 0 := by
    have h0 := hkg_zero f
    have hd : PauliJordan.kleinGordon m f =
        PauliJordan.coordinateDeriv 0 (PauliJordan.coordinateDeriv 0 f) -
          (PauliJordan.coordinateDeriv 1 (PauliJordan.coordinateDeriv 1 f) +
            PauliJordan.coordinateDeriv 2 (PauliJordan.coordinateDeriv 2 f) +
            PauliJordan.coordinateDeriv 3 (PauliJordan.coordinateDeriv 3 f)) +
          (2 * Real.pi * m) ^ 2 • f := by
      simp only [PauliJordan.kleinGordon, Fin.sum_univ_three, _root_.add_apply, _root_.sub_apply,
        ContinuousLinearMap.comp_apply, _root_.smul_apply, ContinuousLinearMap.id_apply]
      rfl
    rw [hd, classicalWaveFourier_add_aux, classicalWaveFourier_sub_aux,
      classicalWaveFourier_add_aux, classicalWaveFourier_add_aux,
      classicalWaveFourier_smul_aux] at h0
    exact h0
  have hkg_complex :
      coherentTransitionField m hm
          (PauliJordan.coordinateDeriv 0 (PauliJordan.coordinateDeriv 0 f₁))
          (PauliJordan.coordinateDeriv 0 (PauliJordan.coordinateDeriv 0 f₂)) x -
        (coherentTransitionField m hm
            (PauliJordan.coordinateDeriv 1 (PauliJordan.coordinateDeriv 1 f₁))
            (PauliJordan.coordinateDeriv 1 (PauliJordan.coordinateDeriv 1 f₂)) x +
          coherentTransitionField m hm
            (PauliJordan.coordinateDeriv 2 (PauliJordan.coordinateDeriv 2 f₁))
            (PauliJordan.coordinateDeriv 2 (PauliJordan.coordinateDeriv 2 f₂)) x +
          coherentTransitionField m hm
            (PauliJordan.coordinateDeriv 3 (PauliJordan.coordinateDeriv 3 f₁))
            (PauliJordan.coordinateDeriv 3 (PauliJordan.coordinateDeriv 3 f₂)) x) +
        (((2 * Real.pi * m) ^ 2 : ℝ) : ℂ) * coherentTransitionField m hm f₁ f₂ x = 0 := by
    unfold coherentTransitionField
    simp_rw [positiveFreqEval_I_restriction]
    have h1 := hkg_decomp f₁
    have h2 := congrArg (starRingEnd ℂ) (hkg_decomp f₂)
    simp only [map_add, map_sub, map_mul, Complex.conj_ofReal, map_zero] at h2
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    linear_combination (-(canonicalWaveScale : ℂ) * Complex.I) * h1 +
      ((canonicalWaveScale : ℂ) * Complex.I) * h2
  have hbox (φ : MinkowskiSpace → ℝ) :
      CurvedFieldConservation.covariantDalembertian
          (fun _ => CurvedNullToTensor.minkowskiMat (d := 4)) φ x =
        -CoordinateCurvature.pd 0 (CoordinateCurvature.pd 0 φ) x +
          CoordinateCurvature.pd 1 (CoordinateCurvature.pd 1 φ) x +
          CoordinateCurvature.pd 2 (CoordinateCurvature.pd 2 φ) x +
          CoordinateCurvature.pd 3 (CoordinateCurvature.pd 3 φ) x := by
    rw [CurvedFieldConservation.covariantDalembertian]
    simp_rw [hmink_inv, hchr, zero_mul, Finset.sum_const_zero, sub_zero]
    simp only [Fin.sum_univ_four, CurvedNullToTensor.minkowskiMat, Matrix.of_apply,
      CurvedNullToTensor.minkowskiDiag, ↓reduceIte, Fin.isValue, Fin.reduceEq, zero_mul, add_zero,
      zero_add, one_mul, neg_one_mul]
  constructor
  · rw [hbox, hderivV, hpd2_re 0, hpd2_re 1, hpd2_re 2, hpd2_re 3]
    have hre := congrArg Complex.re hkg_complex
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re] at hre
    linarith
  · rw [hbox, hderivV, hpd2_im 0, hpd2_im 1, hpd2_im 2, hpd2_im 3]
    have him := congrArg Complex.im hkg_complex
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.zero_im] at him
    linarith

private theorem flatDiv_add_smooth {A B : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : CoordinateCurvature.Smooth Set.univ A) (hB : CoordinateCurvature.Smooth Set.univ B)
    (b : Fin 4) (x : MinkowskiSpace) :
    PlanesToLinearizedEinstein.flatDiv (fun y => A y + B y) b x =
      PlanesToLinearizedEinstein.flatDiv A b x + PlanesToLinearizedEinstein.flatDiv B b x := by
  unfold PlanesToLinearizedEinstein.flatDiv
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have h1 : DifferentiableAt ℝ (fun y => A y μ b) x :=
    (contDiffOn_univ.mp (hA μ b)).differentiable (by simp) x
  have h2 : DifferentiableAt ℝ (fun y => B y μ b) x :=
    (contDiffOn_univ.mp (hB μ b)).differentiable (by simp) x
  change CurvedNullToTensor.minkowskiMat (d := 4) μ μ *
      CoordinateCurvature.pd μ (fun y => A y μ b + B y μ b) x = _
  rw [CoordinateCurvature.pd_add h1 h2, mul_add]

private theorem flatDiv_sub_smooth {A B : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : CoordinateCurvature.Smooth Set.univ A) (hB : CoordinateCurvature.Smooth Set.univ B)
    (b : Fin 4) (x : MinkowskiSpace) :
    PlanesToLinearizedEinstein.flatDiv (fun y => A y - B y) b x =
      PlanesToLinearizedEinstein.flatDiv A b x - PlanesToLinearizedEinstein.flatDiv B b x := by
  unfold PlanesToLinearizedEinstein.flatDiv
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have h1 : DifferentiableAt ℝ (fun y => A y μ b) x :=
    (contDiffOn_univ.mp (hA μ b)).differentiable (by simp) x
  have h2 : DifferentiableAt ℝ (fun y => B y μ b) x :=
    (contDiffOn_univ.mp (hB μ b)).differentiable (by simp) x
  change CurvedNullToTensor.minkowskiMat (d := 4) μ μ *
      CoordinateCurvature.pd μ (fun y => A y μ b - B y μ b) x = _
  rw [CoordinateCurvature.pd_sub h1 h2, mul_sub]

private theorem flatDiv_smul_smooth (r : ℝ) {A : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : CoordinateCurvature.Smooth Set.univ A) (b : Fin 4) (x : MinkowskiSpace) :
    PlanesToLinearizedEinstein.flatDiv (fun y => r • A y) b x =
      r * PlanesToLinearizedEinstein.flatDiv A b x := by
  unfold PlanesToLinearizedEinstein.flatDiv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have h1 : DifferentiableAt ℝ (fun y => A y μ b) x :=
    (contDiffOn_univ.mp (hA μ b)).differentiable (by simp) x
  change CurvedNullToTensor.minkowskiMat (d := 4) μ μ *
      CoordinateCurvature.pd μ (fun y => r * A y μ b) x = _
  rw [CoordinateCurvature.pd_const_mul r h1]
  ring

private theorem smooth_smul_mat (r : ℝ) {A : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : CoordinateCurvature.Smooth Set.univ A) :
    CoordinateCurvature.Smooth Set.univ (fun y => r • A y) :=
  fun c d => contDiffOn_const.mul (hA c d)

private theorem smooth_sub_mat {A B : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : CoordinateCurvature.Smooth Set.univ A) (hB : CoordinateCurvature.Smooth Set.univ B) :
    CoordinateCurvature.Smooth Set.univ (fun y => A y - B y) :=
  fun c d => (hA c d).sub (hB c d)

private theorem contDiff_diag_of_prod (F : MinkowskiSpace × MinkowskiSpace → ℂ)
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (fun y : MinkowskiSpace => F (y, y)) :=
  hF.comp (contDiff_id.prodMk contDiff_id)

private theorem smooth_matrix_of_re_im (M : MinkowskiSpace → Fin 4 → Fin 4 → ℂ)
    (hM : ∀ c d, ContDiff ℝ ∞ (fun y => M y c d)) :
    CoordinateCurvature.Smooth Set.univ (fun y => Matrix.of fun c d => (M y c d).re) ∧
      CoordinateCurvature.Smooth Set.univ (fun y => Matrix.of fun c d => (M y c d).im) :=
  ⟨fun c d => (Complex.reCLM.contDiff.comp (hM c d)).contDiffOn,
   fun c d => (Complex.imCLM.contDiff.comp (hM c d)).contDiffOn⟩

private theorem normalOrderedStressForm_smooth_re_im (m : ℝ) (hm : 0 < m)
    (Ψ₁ Ψ₂ : coherentStateSpan m hm) :
    CoordinateCurvature.Smooth Set.univ (fun y => Matrix.of fun c d =>
        (normalOrderedStressForm m hm y c d Ψ₁ Ψ₂).re) ∧
      CoordinateCurvature.Smooth Set.univ (fun y => Matrix.of fun c d =>
        (normalOrderedStressForm m hm y c d Ψ₁ Ψ₂).im) := by
  refine smooth_matrix_of_re_im
    (fun y c d => normalOrderedStressForm m hm y c d Ψ₁ Ψ₂) fun c d => ?_
  have h1 : ContDiff ℝ ∞ (fun y : MinkowskiSpace =>
      normalOrderedStressSplitForm m hm y y c d Ψ₁ Ψ₂) :=
    contDiff_diag_of_prod
      (fun p => normalOrderedStressSplitForm m hm p.fst p.snd c d Ψ₁ Ψ₂)
      (normalOrderedStressSplitForm_contDiff m hm c d Ψ₁ Ψ₂)
  have heq : (fun y : MinkowskiSpace => normalOrderedStressForm m hm y c d Ψ₁ Ψ₂) =
      fun y : MinkowskiSpace => normalOrderedStressSplitForm m hm y y c d Ψ₁ Ψ₂ := by
    funext y; rfl
  rw [heq]
  exact h1

private theorem flatDiv_scalarStressEnergy_of_eom (m : ℝ) {φ : MinkowskiSpace → ℝ}
    (hφ : ContDiff ℝ ∞ φ)
    (heom : ∀ y : MinkowskiSpace,
      CurvedFieldConservation.covariantDalembertian
          (fun _ => CurvedNullToTensor.minkowskiMat (d := 4)) φ y =
        deriv (classicalMassPotential m) (φ y))
    (b : Fin 4) (x : MinkowskiSpace) :
    PlanesToLinearizedEinstein.flatDiv
      (CurvedFieldConservation.scalarStressEnergy
        (fun _ => CurvedNullToTensor.minkowskiMat (d := 4)) φ (classicalMassPotential m))
      b x = 0 := by
  have hV : ContDiff ℝ ∞ (classicalMassPotential m) := by
    unfold classicalMassPotential
    exact (contDiff_const.mul (contDiff_id.pow 2)).div_const 2
  have hsm := CurvedFieldConservation.scalarStressEnergy_smooth minkowskiMat_isMetricOn_aux
    hφ.contDiffOn hV
  rw [PlanesToLinearizedEinstein.flatDiv_eq_minkowski_divergence isOpen_univ hsm (mem_univ x) b]
  exact CurvedFieldConservation.scalarStressEnergy_conserved_on_shell minkowskiMat_isMetricOn_aux
    hφ.contDiffOn hV (fun y _ => heom y) x (mem_univ x) b

private theorem covariantDalembertian_minkowski_add_sub
    (φ₁ φ₂ : MinkowskiSpace → ℝ) (h1 : ContDiff ℝ ∞ φ₁) (h2 : ContDiff ℝ ∞ φ₂)
    (y : MinkowskiSpace) :
    CurvedFieldConservation.covariantDalembertian
        (fun _ => CurvedNullToTensor.minkowskiMat (d := 4)) (fun z => φ₁ z + φ₂ z) y =
      CurvedFieldConservation.covariantDalembertian
          (fun _ => CurvedNullToTensor.minkowskiMat (d := 4)) φ₁ y +
        CurvedFieldConservation.covariantDalembertian
          (fun _ => CurvedNullToTensor.minkowskiMat (d := 4)) φ₂ y ∧
    CurvedFieldConservation.covariantDalembertian
        (fun _ => CurvedNullToTensor.minkowskiMat (d := 4)) (fun z => φ₁ z - φ₂ z) y =
      CurvedFieldConservation.covariantDalembertian
          (fun _ => CurvedNullToTensor.minkowskiMat (d := 4)) φ₁ y -
        CurvedFieldConservation.covariantDalembertian
          (fun _ => CurvedNullToTensor.minkowskiMat (d := 4)) φ₂ y := by
  have hmink_inv : (CurvedNullToTensor.minkowskiMat (d := 4))⁻¹ =
      CurvedNullToTensor.minkowskiMat (d := 4) :=
    Matrix.inv_eq_right_inv CurvedNullToTensor.minkowskiMat_mul_self
  have hchr (c d e : Fin 4) (z : MinkowskiSpace) : CoordinateCurvature.christoffel
      (fun _ : MinkowskiSpace => CurvedNullToTensor.minkowskiMat (d := 4)) c d e z = 0 := by
    unfold CoordinateCurvature.christoffel
    simp [CoordinateCurvature.pd_const]
  constructor
  · rw [CurvedFieldConservation.covariantDalembertian,
      CurvedFieldConservation.covariantDalembertian,
      CurvedFieldConservation.covariantDalembertian]
    simp_rw [hmink_inv, hchr, zero_mul, Finset.sum_const_zero, sub_zero]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hd1 : CoordinateCurvature.pd d (fun z => φ₁ z + φ₂ z) =
        fun z => CoordinateCurvature.pd d φ₁ z + CoordinateCurvature.pd d φ₂ z := by
      funext z
      exact CoordinateCurvature.pd_add (h1.differentiable (by simp) z)
        (h2.differentiable (by simp) z) d
    have h1d := contDiffOn_univ.mp (CoordinateCurvature.smooth_pd isOpen_univ h1.contDiffOn d)
    have h2d := contDiffOn_univ.mp (CoordinateCurvature.smooth_pd isOpen_univ h2.contDiffOn d)
    rw [hd1, CoordinateCurvature.pd_add
      (h1d.differentiable (by simp) y) (h2d.differentiable (by simp) y), mul_add]
  · rw [CurvedFieldConservation.covariantDalembertian,
      CurvedFieldConservation.covariantDalembertian,
      CurvedFieldConservation.covariantDalembertian]
    simp_rw [hmink_inv, hchr, zero_mul, Finset.sum_const_zero, sub_zero]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hd1 : CoordinateCurvature.pd d (fun z => φ₁ z - φ₂ z) =
        fun z => CoordinateCurvature.pd d φ₁ z - CoordinateCurvature.pd d φ₂ z := by
      funext z
      exact CoordinateCurvature.pd_sub (h1.differentiable (by simp) z)
        (h2.differentiable (by simp) z) d
    have h1d := contDiffOn_univ.mp (CoordinateCurvature.smooth_pd isOpen_univ h1.contDiffOn d)
    have h2d := contDiffOn_univ.mp (CoordinateCurvature.smooth_pd isOpen_univ h2.contDiffOn d)
    rw [hd1, CoordinateCurvature.pd_sub
      (h1d.differentiable (by simp) y) (h2d.differentiable (by simp) y), mul_sub]

private theorem flatDiv_wedgeWeylVec_pair (m : ℝ) (hm : 0 < m)
    (f₁ f₂ : SchwartzSpace4) (b : Fin 4) (x : MinkowskiSpace) :
    PlanesToLinearizedEinstein.flatDiv
        (fun y => Matrix.of fun c d =>
          (normalOrderedStressForm m hm y c d
            (wedgeWeylVec m hm f₁) (wedgeWeylVec m hm f₂)).re) b x = 0 ∧
    PlanesToLinearizedEinstein.flatDiv
        (fun y => Matrix.of fun c d =>
          (normalOrderedStressForm m hm y c d
            (wedgeWeylVec m hm f₁) (wedgeWeylVec m hm f₂)).im) b x = 0 := by
  let u : MinkowskiSpace → ℝ := fun y => (coherentTransitionField m hm f₁ f₂ y).re
  let v : MinkowskiSpace → ℝ := fun y => (coherentTransitionField m hm f₁ f₂ y).im
  have hΦ_cd : ContDiff ℝ ∞ (coherentTransitionField m hm f₁ f₂) :=
    (Complex.conjCLE.contDiff.comp (contDiff_positiveFreqEval_I_restriction m hm f₁)).add
      (contDiff_positiveFreqEval_I_restriction m hm f₂)
  have hu_cd : ContDiff ℝ ∞ u := Complex.reCLM.contDiff.comp hΦ_cd
  have hv_cd : ContDiff ℝ ∞ v := Complex.imCLM.contDiff.comp hΦ_cd
  have hV : ContDiff ℝ ∞ (classicalMassPotential m) := by
    unfold classicalMassPotential
    exact (contDiff_const.mul (contDiff_id.pow 2)).div_const 2
  have hderivV (z : ℝ) : deriv (classicalMassPotential m) z = (2 * Real.pi * m) ^ 2 * z := by
    have h : HasDerivAt (classicalMassPotential m) ((2 * Real.pi * m) ^ 2 * z) z := by
      have hp := (((hasDerivAt_pow 2 z).const_mul ((2 * Real.pi * m) ^ 2)).div_const 2)
      refine hp.congr_deriv ?_
      push_cast; ring
    exact h.deriv
  have hmink_inv : (CurvedNullToTensor.minkowskiMat (d := 4))⁻¹ =
      CurvedNullToTensor.minkowskiMat (d := 4) :=
    Matrix.inv_eq_right_inv CurvedNullToTensor.minkowskiMat_mul_self
  have heom_u (y : MinkowskiSpace) := (coherentTransitionField_re_im_eom m hm f₁ f₂ y).1
  have heom_v (y : MinkowskiSpace) := (coherentTransitionField_re_im_eom m hm f₁ f₂ y).2
  have heom_add (y : MinkowskiSpace) :
      CurvedFieldConservation.covariantDalembertian
          (fun _ => CurvedNullToTensor.minkowskiMat (d := 4)) (fun z => u z + v z) y =
        deriv (classicalMassPotential m) (u y + v y) := by
    rw [(covariantDalembertian_minkowski_add_sub u v hu_cd hv_cd y).1, heom_u y, heom_v y,
      hderivV, hderivV, hderivV]
    ring
  have heom_sub (y : MinkowskiSpace) :
      CurvedFieldConservation.covariantDalembertian
          (fun _ => CurvedNullToTensor.minkowskiMat (d := 4)) (fun z => u z - v z) y =
        deriv (classicalMassPotential m) (u y - v y) := by
    rw [(covariantDalembertian_minkowski_add_sub u v hu_cd hv_cd y).2, heom_u y, heom_v y,
      hderivV, hderivV, hderivV]
    ring
  let Tu := CurvedFieldConservation.scalarStressEnergy
    (fun _ => CurvedNullToTensor.minkowskiMat (d := 4)) u (classicalMassPotential m)
  let Tv := CurvedFieldConservation.scalarStressEnergy
    (fun _ => CurvedNullToTensor.minkowskiMat (d := 4)) v (classicalMassPotential m)
  let Tadd := CurvedFieldConservation.scalarStressEnergy
    (fun _ => CurvedNullToTensor.minkowskiMat (d := 4)) (fun z => u z + v z)
    (classicalMassPotential m)
  let Tsub := CurvedFieldConservation.scalarStressEnergy
    (fun _ => CurvedNullToTensor.minkowskiMat (d := 4)) (fun z => u z - v z)
    (classicalMassPotential m)
  have hTu_sm := CurvedFieldConservation.scalarStressEnergy_smooth minkowskiMat_isMetricOn_aux
    hu_cd.contDiffOn hV
  have hTv_sm := CurvedFieldConservation.scalarStressEnergy_smooth minkowskiMat_isMetricOn_aux
    hv_cd.contDiffOn hV
  have hTadd_sm := CurvedFieldConservation.scalarStressEnergy_smooth minkowskiMat_isMetricOn_aux
    (hu_cd.add hv_cd).contDiffOn hV
  have hTsub_sm := CurvedFieldConservation.scalarStressEnergy_smooth minkowskiMat_isMetricOn_aux
    (hu_cd.sub hv_cd).contDiffOn hV
  let Tre : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ := fun y => Tu y - Tv y
  let Tim : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ := fun y => (1 / 2 : ℝ) • (Tadd y - Tsub y)
  have hTre_sm : CoordinateCurvature.Smooth Set.univ Tre := fun c d =>
    (hTu_sm c d).sub (hTv_sm c d)
  have hTim_sm : CoordinateCurvature.Smooth Set.univ Tim := fun c d =>
    contDiffOn_const.mul ((hTadd_sm c d).sub (hTsub_sm c d))
  have hTre_div : PlanesToLinearizedEinstein.flatDiv Tre b x = 0 := by
    rw [flatDiv_sub_smooth hTu_sm hTv_sm,
      flatDiv_scalarStressEnergy_of_eom m hu_cd heom_u b x,
      flatDiv_scalarStressEnergy_of_eom m hv_cd heom_v b x, sub_self]
  have hTim_div : PlanesToLinearizedEinstein.flatDiv Tim b x = 0 := by
    change PlanesToLinearizedEinstein.flatDiv (fun y => (1 / 2 : ℝ) • (Tadd y - Tsub y)) b x = 0
    rw [flatDiv_smul_smooth (1 / 2 : ℝ) (smooth_sub_mat hTadd_sm hTsub_sm),
      flatDiv_sub_smooth hTadd_sm hTsub_sm,
      flatDiv_scalarStressEnergy_of_eom m (hu_cd.add hv_cd) heom_add b x,
      flatDiv_scalarStressEnergy_of_eom m (hu_cd.sub hv_cd) heom_sub b x, sub_self, mul_zero]
  let ip : ℂ := @inner ℂ (ScalarFockSpace m hm) _
    (wedgeWeylState m hm f₁) (wedgeWeylState m hm f₂)
  have hbracket (y : MinkowskiSpace) (c d : Fin 4) :
      normalOrderedStressForm m hm y c d (wedgeWeylVec m hm f₁) (wedgeWeylVec m hm f₂) =
        ((Tre y c d : ℂ) + (Tim y c d : ℂ) * Complex.I) * ip := by
    rw [normalOrderedStressForm_wedgeWeylVec_pair]
    refine congrArg (· * ip) ?_
    have hpd_u (e : Fin 4) : CoordinateCurvature.pd e u y =
        (coherentTransitionFieldDeriv m hm e f₁ f₂ y).re :=
      (pd_re_and_im_coherentTransitionField m hm e f₁ f₂ y).1
    have hpd_v (e : Fin 4) : CoordinateCurvature.pd e v y =
        (coherentTransitionFieldDeriv m hm e f₁ f₂ y).im :=
      (pd_re_and_im_coherentTransitionField m hm e f₁ f₂ y).2
    have hpd_add (e : Fin 4) : CoordinateCurvature.pd e (fun z => u z + v z) y =
        CoordinateCurvature.pd e u y + CoordinateCurvature.pd e v y :=
      CoordinateCurvature.pd_add (hu_cd.differentiable (by simp) y)
        (hv_cd.differentiable (by simp) y) e
    have hpd_sub (e : Fin 4) : CoordinateCurvature.pd e (fun z => u z - v z) y =
        CoordinateCurvature.pd e u y - CoordinateCurvature.pd e v y :=
      CoordinateCurvature.pd_sub (hu_cd.differentiable (by simp) y)
        (hv_cd.differentiable (by simp) y) e
    dsimp only [Tre, Tim, Tu, Tv, Tadd, Tsub]
    unfold CurvedFieldConservation.scalarStressEnergy CurvedFieldConservation.scalarKinetic
      classicalMassPotential
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hmink_inv,
      hpd_add, hpd_sub, hpd_u, hpd_v]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero,
        Complex.re_sum, mul_one]
      change (coherentTransitionFieldDeriv m hm c f₁ f₂ y).re *
            (coherentTransitionFieldDeriv m hm d f₁ f₂ y).re -
          (coherentTransitionFieldDeriv m hm c f₁ f₂ y).im *
            (coherentTransitionFieldDeriv m hm d f₁ f₂ y).im -
        CurvedNullToTensor.minkowskiMat (d := 4) c d *
          (1 / 2 * (∑ r : Fin 4, ∑ s : Fin 4,
              CurvedNullToTensor.minkowskiMat (d := 4) r s *
                ((coherentTransitionFieldDeriv m hm r f₁ f₂ y).re *
                    (coherentTransitionFieldDeriv m hm s f₁ f₂ y).re -
                  (coherentTransitionFieldDeriv m hm r f₁ f₂ y).im *
                    (coherentTransitionFieldDeriv m hm s f₁ f₂ y).im)) +
            (2 * Real.pi * m) ^ 2 / 2 * (u y * u y - v y * v y)) = _
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    · simp only [Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero,
        Complex.im_sum, mul_one, zero_add]
      change (coherentTransitionFieldDeriv m hm c f₁ f₂ y).re *
            (coherentTransitionFieldDeriv m hm d f₁ f₂ y).im +
          (coherentTransitionFieldDeriv m hm c f₁ f₂ y).im *
            (coherentTransitionFieldDeriv m hm d f₁ f₂ y).re -
        CurvedNullToTensor.minkowskiMat (d := 4) c d *
          (1 / 2 * (∑ r : Fin 4, ∑ s : Fin 4,
              CurvedNullToTensor.minkowskiMat (d := 4) r s *
                ((coherentTransitionFieldDeriv m hm r f₁ f₂ y).re *
                    (coherentTransitionFieldDeriv m hm s f₁ f₂ y).im +
                  (coherentTransitionFieldDeriv m hm r f₁ f₂ y).im *
                    (coherentTransitionFieldDeriv m hm s f₁ f₂ y).re)) +
            (2 * Real.pi * m) ^ 2 / 2 * (u y * v y + v y * u y)) = _
      simp only [Fin.sum_univ_four]
      ring
  have hre_mat : (fun y => Matrix.of fun c d =>
        (normalOrderedStressForm m hm y c d
          (wedgeWeylVec m hm f₁) (wedgeWeylVec m hm f₂)).re) =
      fun y => ip.re • Tre y - ip.im • Tim y := by
    funext y
    ext c d
    simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hbracket]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
      zero_add]
    ring
  have him_mat : (fun y => Matrix.of fun c d =>
        (normalOrderedStressForm m hm y c d
          (wedgeWeylVec m hm f₁) (wedgeWeylVec m hm f₂)).im) =
      fun y => ip.re • Tim y + ip.im • Tre y := by
    funext y
    ext c d
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hbracket]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
      zero_add]
    ring
  constructor
  · rw [hre_mat, flatDiv_sub_smooth (smooth_smul_mat ip.re hTre_sm) (smooth_smul_mat ip.im hTim_sm),
      flatDiv_smul_smooth ip.re hTre_sm, flatDiv_smul_smooth ip.im hTim_sm,
      hTre_div, hTim_div, mul_zero, mul_zero, sub_self]
  · rw [him_mat, flatDiv_add_smooth (smooth_smul_mat ip.re hTim_sm) (smooth_smul_mat ip.im hTre_sm),
      flatDiv_smul_smooth ip.re hTim_sm, flatDiv_smul_smooth ip.im hTre_sm,
      hTim_div, hTre_div, mul_zero, mul_zero, add_zero]

theorem normalOrderedStressForm_conserved_span (m : ℝ) (hm : 0 < m)
    (Ψ₁ Ψ₂ : coherentStateSpan m hm) (b : Fin 4) (x : MinkowskiSpace) :
    PlanesToLinearizedEinstein.flatDiv
        (fun y => Matrix.of fun c d =>
          (normalOrderedStressForm m hm y c d Ψ₁ Ψ₂).re) b x = 0 ∧
    PlanesToLinearizedEinstein.flatDiv
        (fun y => Matrix.of fun c d =>
          (normalOrderedStressForm m hm y c d Ψ₁ Ψ₂).im) b x = 0 := by
  have hzero_mat : PlanesToLinearizedEinstein.flatDiv
      (fun _ : MinkowskiSpace => (0 : Matrix (Fin 4) (Fin 4) ℝ)) b x = 0 := by
    unfold PlanesToLinearizedEinstein.flatDiv
    simp [CoordinateCurvature.pd_const]
  refine coherentStateSpan_induction
    (P := fun Φ₁ =>
      PlanesToLinearizedEinstein.flatDiv
          (fun y => Matrix.of fun c d =>
            (normalOrderedStressForm m hm y c d Φ₁ Ψ₂).re) b x = 0 ∧
      PlanesToLinearizedEinstein.flatDiv
          (fun y => Matrix.of fun c d =>
            (normalOrderedStressForm m hm y c d Φ₁ Ψ₂).im) b x = 0)
    ?_ ?_ ?_ ?_ Ψ₁
  · intro f₁
    refine coherentStateSpan_induction
      (P := fun Φ₂ =>
        PlanesToLinearizedEinstein.flatDiv
            (fun y => Matrix.of fun c d =>
              (normalOrderedStressForm m hm y c d (wedgeWeylVec m hm f₁) Φ₂).re) b x = 0 ∧
        PlanesToLinearizedEinstein.flatDiv
            (fun y => Matrix.of fun c d =>
              (normalOrderedStressForm m hm y c d (wedgeWeylVec m hm f₁) Φ₂).im) b x = 0)
      ?_ ?_ ?_ ?_ Ψ₂
    · intro f₂
      exact flatDiv_wedgeWeylVec_pair m hm f₁ f₂ b x
    · have h0_re : (fun y : MinkowskiSpace => Matrix.of fun c d : Fin 4 =>
          (normalOrderedStressForm m hm y c d (wedgeWeylVec m hm f₁) 0).re) = fun _ => 0 := by
        funext y; ext c d; simp
      have h0_im : (fun y : MinkowskiSpace => Matrix.of fun c d : Fin 4 =>
          (normalOrderedStressForm m hm y c d (wedgeWeylVec m hm f₁) 0).im) = fun _ => 0 := by
        funext y; ext c d; simp
      rw [h0_re, h0_im]
      exact ⟨hzero_mat, hzero_mat⟩
    · intro Φ₂ Φ₂' h1 h2
      have hsm1 := normalOrderedStressForm_smooth_re_im m hm (wedgeWeylVec m hm f₁) Φ₂
      have hsm2 := normalOrderedStressForm_smooth_re_im m hm (wedgeWeylVec m hm f₁) Φ₂'
      have hre : (fun y => Matrix.of fun c d =>
            (normalOrderedStressForm m hm y c d (wedgeWeylVec m hm f₁) (Φ₂ + Φ₂')).re) =
          fun y => (Matrix.of fun c d =>
              (normalOrderedStressForm m hm y c d (wedgeWeylVec m hm f₁) Φ₂).re) +
            (Matrix.of fun c d =>
              (normalOrderedStressForm m hm y c d (wedgeWeylVec m hm f₁) Φ₂').re) := by
        funext y; ext c d; simp [map_add]
      have him : (fun y => Matrix.of fun c d =>
            (normalOrderedStressForm m hm y c d (wedgeWeylVec m hm f₁) (Φ₂ + Φ₂')).im) =
          fun y => (Matrix.of fun c d =>
              (normalOrderedStressForm m hm y c d (wedgeWeylVec m hm f₁) Φ₂).im) +
            (Matrix.of fun c d =>
              (normalOrderedStressForm m hm y c d (wedgeWeylVec m hm f₁) Φ₂').im) := by
        funext y; ext c d; simp [map_add]
      rw [hre, him, flatDiv_add_smooth hsm1.1 hsm2.1, flatDiv_add_smooth hsm1.2 hsm2.2,
        h1.1, h2.1, h1.2, h2.2, add_zero]
      exact ⟨rfl, rfl⟩
    · intro k Φ₂ h1
      have hsm := normalOrderedStressForm_smooth_re_im m hm (wedgeWeylVec m hm f₁) Φ₂
      have hre : (fun y => Matrix.of fun c d =>
            (normalOrderedStressForm m hm y c d (wedgeWeylVec m hm f₁) (k • Φ₂)).re) =
          fun y => k.re • (Matrix.of fun c d =>
              (normalOrderedStressForm m hm y c d (wedgeWeylVec m hm f₁) Φ₂).re) -
            k.im • (Matrix.of fun c d =>
              (normalOrderedStressForm m hm y c d (wedgeWeylVec m hm f₁) Φ₂).im) := by
        funext y; ext c d; simp [map_smul, Complex.mul_re]
      have him : (fun y => Matrix.of fun c d =>
            (normalOrderedStressForm m hm y c d (wedgeWeylVec m hm f₁) (k • Φ₂)).im) =
          fun y => k.re • (Matrix.of fun c d =>
              (normalOrderedStressForm m hm y c d (wedgeWeylVec m hm f₁) Φ₂).im) +
            k.im • (Matrix.of fun c d =>
              (normalOrderedStressForm m hm y c d (wedgeWeylVec m hm f₁) Φ₂).re) := by
        funext y; ext c d; simp [map_smul, Complex.mul_im]
      rw [hre, him,
        flatDiv_sub_smooth (smooth_smul_mat k.re hsm.1) (smooth_smul_mat k.im hsm.2),
        flatDiv_add_smooth (smooth_smul_mat k.re hsm.2) (smooth_smul_mat k.im hsm.1),
        flatDiv_smul_smooth k.re hsm.1, flatDiv_smul_smooth k.im hsm.2,
        flatDiv_smul_smooth k.re hsm.2, flatDiv_smul_smooth k.im hsm.1,
        h1.1, h1.2]
      simp
  · have h0_re : (fun y : MinkowskiSpace => Matrix.of fun c d : Fin 4 =>
        (normalOrderedStressForm m hm y c d 0 Ψ₂).re) = fun _ => 0 := by
      funext y; ext c d; simp
    have h0_im : (fun y : MinkowskiSpace => Matrix.of fun c d : Fin 4 =>
        (normalOrderedStressForm m hm y c d 0 Ψ₂).im) = fun _ => 0 := by
      funext y; ext c d; simp
    rw [h0_re, h0_im]
    exact ⟨hzero_mat, hzero_mat⟩
  · intro Φ₁ Φ₁' h1 h2
    have hsm1 := normalOrderedStressForm_smooth_re_im m hm Φ₁ Ψ₂
    have hsm2 := normalOrderedStressForm_smooth_re_im m hm Φ₁' Ψ₂
    have hre : (fun y => Matrix.of fun c d =>
          (normalOrderedStressForm m hm y c d (Φ₁ + Φ₁') Ψ₂).re) =
        fun y => (Matrix.of fun c d =>
            (normalOrderedStressForm m hm y c d Φ₁ Ψ₂).re) +
          (Matrix.of fun c d =>
            (normalOrderedStressForm m hm y c d Φ₁' Ψ₂).re) := by
      funext y; ext c d; simp [map_add]
    have him : (fun y => Matrix.of fun c d =>
          (normalOrderedStressForm m hm y c d (Φ₁ + Φ₁') Ψ₂).im) =
        fun y => (Matrix.of fun c d =>
            (normalOrderedStressForm m hm y c d Φ₁ Ψ₂).im) +
          (Matrix.of fun c d =>
            (normalOrderedStressForm m hm y c d Φ₁' Ψ₂).im) := by
      funext y; ext c d; simp [map_add]
    rw [hre, him, flatDiv_add_smooth hsm1.1 hsm2.1, flatDiv_add_smooth hsm1.2 hsm2.2,
      h1.1, h2.1, h1.2, h2.2, add_zero]
    exact ⟨rfl, rfl⟩
  · intro k Φ₁ h1
    have hsm := normalOrderedStressForm_smooth_re_im m hm Φ₁ Ψ₂
    have hre : (fun y => Matrix.of fun c d =>
          (normalOrderedStressForm m hm y c d (k • Φ₁) Ψ₂).re) =
        fun y => (starRingEnd ℂ k).re • (Matrix.of fun c d =>
            (normalOrderedStressForm m hm y c d Φ₁ Ψ₂).re) -
          (starRingEnd ℂ k).im • (Matrix.of fun c d =>
            (normalOrderedStressForm m hm y c d Φ₁ Ψ₂).im) := by
      funext y; ext c d; simp [map_smulₛₗ, Complex.mul_re]
    have him : (fun y => Matrix.of fun c d =>
          (normalOrderedStressForm m hm y c d (k • Φ₁) Ψ₂).im) =
        fun y => (starRingEnd ℂ k).re • (Matrix.of fun c d =>
            (normalOrderedStressForm m hm y c d Φ₁ Ψ₂).im) +
          (starRingEnd ℂ k).im • (Matrix.of fun c d =>
            (normalOrderedStressForm m hm y c d Φ₁ Ψ₂).re) := by
      funext y; ext c d; simp [map_smulₛₗ, Complex.mul_im]
    rw [hre, him,
      flatDiv_sub_smooth (smooth_smul_mat (starRingEnd ℂ k).re hsm.1)
        (smooth_smul_mat (starRingEnd ℂ k).im hsm.2),
      flatDiv_add_smooth (smooth_smul_mat (starRingEnd ℂ k).re hsm.2)
        (smooth_smul_mat (starRingEnd ℂ k).im hsm.1),
      flatDiv_smul_smooth (starRingEnd ℂ k).re hsm.1,
      flatDiv_smul_smooth (starRingEnd ℂ k).im hsm.2,
      flatDiv_smul_smooth (starRingEnd ℂ k).re hsm.2,
      flatDiv_smul_smooth (starRingEnd ℂ k).im hsm.1,
      h1.1, h1.2]
    simp

theorem normalOrderedStressAvg_flatDiv_eq_zero (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (b : Fin 4) (x : MinkowskiSpace) :
    PlanesToLinearizedEinstein.flatDiv (normalOrderedStressAvg m hm f) b x = 0 :=
  (normalOrderedStressForm_conserved_span m hm
    (wedgeWeylVec m hm f) (wedgeWeylVec m hm f) b x).1

theorem normalOrderedStressAvg_divergence_eq_zero (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (b : Fin 4) (x : MinkowskiSpace) :
    CoordinateCurvature.divergence
      (fun _ => CurvedNullToTensor.minkowskiMat (d := 4))
      (normalOrderedStressAvg m hm f) b x = 0 := by
  have heq : normalOrderedStressAvg m hm f = classicalWaveStressEnergy m hm f :=
    funext (normalOrderedStressAvg_eq_classicalWaveStressEnergy m hm f)
  rw [heq]
  exact classicalWaveStressEnergy_conserved m hm f x b

end CoherentExpectationAndConservation

section Section31EinsteinAndModularCoupling

theorem wedgeCoherentModularEnergy_eq_boost_normalOrderedStressAvg (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) :
    wedgeCoherentModularEnergy m hm f =
      2 * Real.pi *
        ∫ x : PauliJordan.Momentum,
          x 0 * normalOrderedStressAvg m hm f (spacetimePoint 0 x) 0 0 := by
  simp_rw [normalOrderedStressAvg_eq_classicalWaveStressEnergy]
  exact wedgeCoherentModularEnergy_eq_boost_stressEnergy_integral m hm f

theorem coherent_araki_entropy_areaAccel_iff_linearized_einstein_normalOrdered
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedAreaIdentity.AdmissiblePerturbation h) (f : SchwartzSpace4) :
    (∀ (g : PoincareCover) (s : ℝ),
      deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s +
        LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0) ↔
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      LinearizedGravitationalWaves.linEinstein h a b x =
        8 * Real.pi * G * normalOrderedStressAvg m hm f x a b) := by
  simp_rw [normalOrderedStressAvg_eq_classicalWaveStressEnergy]
  open CoherentEntropyAreaEinsteinEquiv in
  exact coherent_araki_entropy_areaAccel_secondDeriv_iff_linearized_einstein hm hG hh f

theorem coherent_araki_entropy_areaAccel_iff_linearized_einstein_normalOrderedForm
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedAreaIdentity.AdmissiblePerturbation h) (f : SchwartzSpace4) :
    (∀ (g : PoincareCover) (s : ℝ),
      let ts : PoincareCover := (![s, s, 0, 0], 1)
      arakiRelativeEntropy
          (CutWedgeRelativeEntropy.poincareWedgeCutRelativeData m hm (g * ts) f) < ⊤ ∧
      HasDerivAt (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g))
        (-(LinearizedAreaIdentity.areaAccel h g s / (4 * G))) s ∧
      deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s +
        LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0) ↔
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      (LinearizedGravitationalWaves.linEinstein h a b x : ℂ) =
        ((8 * Real.pi * G : ℝ) : ℂ) *
          normalOrderedStressForm m hm x a b (wedgeWeylVec m hm f) (wedgeWeylVec m hm f)) := by
  refine (CoherentEntropyAreaEinsteinEquiv.coherent_araki_entropy_areaAccel_iff_linearized_einstein
    hm hG hh f).trans ?_
  refine forall₃_congr fun x a b => ?_
  rw [normalOrderedStressForm_wedgeWeylVec_diag, ← Complex.ofReal_mul]
  exact ⟨fun heq => by rw [heq], fun heq => Complex.ofReal_injective heq⟩

end Section31EinsteinAndModularCoupling

section WitnessesAndControls

theorem vacuum_normalOrderedStress_zero_witness :
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      normalOrderedStressForm 1 one_pos x a b (vacuumVec 1 one_pos) (vacuumVec 1 one_pos) = 0) ∧
    (∀ x : MinkowskiSpace, normalOrderedStressAvg 1 one_pos 0 x = 0) := by
  refine ⟨fun x a b => normalOrderedStressForm_vacuum_eq_zero 1 one_pos x a b, fun x => ?_⟩
  ext a b
  simp only [normalOrderedStressAvg, Matrix.of_apply, Matrix.zero_apply,
    ← vacuumVec_eq_wedgeWeylVec_zero, normalOrderedStressForm_vacuum_eq_zero, Complex.zero_re]

private theorem exists_positive_correlated_bump :
    ∃ (h f : SchwartzSpace4),
      HasCompactSupport (f : PauliJordan.Position → ℝ) ∧
      massShellRestrictionFn 1 one_pos h 0 ≠ 0 ∧
      (∀ p : PauliJordan.Momentum,
        massShellRestrictionFn 1 one_pos f p =
          ((‖massShellRestrictionFn 1 one_pos h p‖ ^ 2 : ℝ) : ℂ)) := by
  let b : ContDiffBump (0 : PauliJordan.Position) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  let h : SchwartzSpace4 := b.hasCompactSupport.toSchwartzMap b.contDiff
  have hh0 : h 0 = 1 := b.one_of_mem_closedBall (by simp [b, Metric.mem_closedBall])
  have hh_nn (x : PauliJordan.Position) : 0 ≤ h x := b.nonneg' x
  have hre_pos : 0 < (massShellRestrictionFn 1 one_pos h 0).re := by
    have hre_eq : (massShellRestrictionFn 1 one_pos h 0).re =
        ∫ x : PauliJordan.Position, Real.cos (2 * Real.pi * x 0) * h x := by
      unfold massShellRestrictionFn
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
      have hint : Integrable (fun x : PauliJordan.Position =>
          Complex.exp ((2 * Real.pi * inner ℝ x (massShellEmbed 1 one_pos 0) : ℝ) * Complex.I) *
            (h x : ℂ)) :=
        (toComplexSchwartz h).integrable.bdd_mul
          (by fun_prop : Continuous fun x : PauliJordan.Position =>
            Complex.exp ((2 * Real.pi * inner ℝ x (massShellEmbed 1 one_pos 0) : ℝ) *
              Complex.I)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun _ => by
            simpa only [Complex.norm_exp_ofReal_mul_I] using (le_refl (1 : ℝ)))
      have hcomm := (Complex.reCLM.integral_comp_comm hint).symm
      refine hcomm.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
      dsimp only
      have hinner : inner ℝ x (massShellEmbed 1 one_pos 0) = x 0 := by
        simp only [PiLp.inner_apply, Fin.sum_univ_four, massShellEmbed, WithLp.equiv_symm_apply,
          WithLp.equiv_apply, onShellEnergy_zero, PiLp.zero_apply, RCLike.inner_apply,
          conj_trivial, zero_mul, add_zero, one_mul]
      rw [hinner]
      change (Complex.exp (((2 * Real.pi * x 0 : ℝ) : ℂ) * Complex.I) * (h x : ℂ)).re = _
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    rw [hre_eq]
    have hcont : Continuous (fun x : PauliJordan.Position =>
        Real.cos (2 * Real.pi * x 0) * h x) :=
      (Real.continuous_cos.comp
        (continuous_const.mul (PiLp.continuous_apply 2 _ 0))).mul h.continuous
    have hint : Integrable (fun x : PauliJordan.Position =>
        Real.cos (2 * Real.pi * x 0) * h x) :=
      h.integrable.bdd_mul
        (Real.continuous_cos.comp
          (continuous_const.mul (PiLp.continuous_apply 2 _ 0))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (2 * Real.pi * x 0))
    have hnn : ∀ x : PauliJordan.Position, 0 ≤ Real.cos (2 * Real.pi * x 0) * h x := by
      intro x
      by_cases hx : h x = 0
      · rw [hx, mul_zero]
      · have hmem : x ∈ Function.support b := hx
        rw [b.support_eq, Metric.mem_ball, dist_zero_right] at hmem
        have hx0 : |x 0| < 1 / 8 := by
          have := (PiLp.norm_apply_le (p := (2 : ENNReal)) x (0 : Fin 4)).trans_lt hmem
          simpa only [Real.norm_eq_abs] using this
        have hcos : 0 ≤ Real.cos (2 * Real.pi * x 0) := by
          apply Real.cos_nonneg_of_mem_Icc
          have hpi : 0 < Real.pi := Real.pi_pos
          have hb := abs_lt.mp hx0
          constructor <;> nlinarith
        exact mul_nonneg hcos (hh_nn x)
    exact integral_pos_of_integrable_nonneg_ne_zero (x := (0 : PauliJordan.Position))
      hcont hint hnn (by simp [hh0])
  have hh_ne0 : massShellRestrictionFn 1 one_pos h 0 ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hre_pos
    exact lt_irrefl 0 hre_pos
  let f : SchwartzSpace4 := PauliJordan.correlation h h
  have hf_cs : HasCompactSupport (f : PauliJordan.Position → ℝ) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : PauliJordan.Position) (1 / 4)) ?_
    intro z hz
    obtain ⟨x, hx, hzx⟩ := PauliJordan.correlation_ne_zero_support h h z hz
    have hx_ball : x ∈ Metric.ball (0 : PauliJordan.Position) (1 / 8) := by
      have hm : x ∈ Function.support b := hx
      rwa [b.support_eq] at hm
    have hzx_ball : z + x ∈ Metric.ball (0 : PauliJordan.Position) (1 / 8) := by
      have hm : z + x ∈ Function.support b := hzx
      rwa [b.support_eq] at hm
    rw [Metric.mem_ball, dist_zero_right] at hx_ball hzx_ball
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri : ‖z‖ ≤ ‖z + x‖ + ‖x‖ := by
      calc ‖z‖ = ‖(z + x) - x‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖z + x‖ + ‖x‖ := norm_sub_le (z + x) x
    linarith
  have hf_fn (p : PauliJordan.Momentum) :
      massShellRestrictionFn 1 one_pos f p =
        ((‖massShellRestrictionFn 1 one_pos h p‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [f]
    rw [PauliJordan.restriction_correlation, Complex.conj_mul', Complex.ofReal_pow]
  exact ⟨h, f, hf_cs, hh_ne0, hf_fn⟩

private theorem correlated_bump_moments_strict (h f : SchwartzSpace4)
    (hh_ne0 : massShellRestrictionFn 1 one_pos h 0 ≠ 0)
    (hf_fn : ∀ p : PauliJordan.Momentum,
      massShellRestrictionFn 1 one_pos f p =
        ((‖massShellRestrictionFn 1 one_pos h p‖ ^ 2 : ℝ) : ℂ)) :
    0 < ‖massShellRestriction 1 one_pos f‖ ^ 2 ∧
      0 < canonicalWaveScale *
        ∫ p : PauliJordan.Momentum, ‖massShellRestrictionFn 1 one_pos h p‖ ^ 2
          ∂(massShellMeasure 1 one_pos) ∧
      2 * Real.pi * (canonicalWaveScale *
        ∫ p : PauliJordan.Momentum, ‖massShellRestrictionFn 1 one_pos h p‖ ^ 2
          ∂(massShellMeasure 1 one_pos)) <
        2 * Real.pi * canonicalWaveScale *
          ∫ p : PauliJordan.Momentum, onShellEnergy 1 one_pos p *
              ‖massShellRestrictionFn 1 one_pos h p‖ ^ 2
            ∂(massShellMeasure 1 one_pos) := by
  have hf_ne0 : massShellRestrictionFn 1 one_pos f 0 ≠ 0 := by
    rw [hf_fn]
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hh_ne0))
  let R₀ : ℝ := canonicalWaveScale *
    ∫ p : PauliJordan.Momentum, ‖massShellRestrictionFn 1 one_pos h p‖ ^ 2
      ∂(massShellMeasure 1 one_pos)
  let R₁ : ℝ := 2 * Real.pi * canonicalWaveScale *
    ∫ p : PauliJordan.Momentum, onShellEnergy 1 one_pos p *
        ‖massShellRestrictionFn 1 one_pos h p‖ ^ 2
      ∂(massShellMeasure 1 one_pos)
  let N2 : ℝ := ‖massShellRestriction 1 one_pos f‖ ^ 2
  have hc_pos : 0 < canonicalWaveScale := by
    unfold canonicalWaveScale
    positivity
  have hN2_pos : 0 < N2 := by
    have hres_ne : massShellRestriction 1 one_pos f ≠ 0 := by
      intro h0
      have hnorm : ∫ p : PauliJordan.Momentum, ‖massShellRestrictionFn 1 one_pos f p‖ ^ 2
          ∂(massShellMeasure 1 one_pos) = 0 := by
        have hinner := PauliJordan.restriction_inner_eq_integral 1 one_pos f f
        rw [h0, inner_zero_left] at hinner
        have hre := congrArg Complex.re hinner.symm
        have heq : (fun p : PauliJordan.Momentum =>
            starRingEnd ℂ (massShellRestrictionFn 1 one_pos f p) *
              massShellRestrictionFn 1 one_pos f p) =
            fun p => ((‖massShellRestrictionFn 1 one_pos f p‖ ^ 2 : ℝ) : ℂ) := by
          funext p; rw [Complex.conj_mul', Complex.ofReal_pow]
        rw [heq, integral_complex_ofReal, Complex.ofReal_re, Complex.zero_re] at hre
        exact hre
      have hpos : 0 < ∫ p : PauliJordan.Momentum, ‖massShellRestrictionFn 1 one_pos f p‖ ^ 2
          ∂(massShellMeasure 1 one_pos) := by
        have hint : Integrable (fun p : PauliJordan.Momentum =>
            ‖massShellRestrictionFn 1 one_pos f p‖ ^ 2) (massShellMeasure 1 one_pos) := by
          have h1 := Complex.reCLM.integrable_comp
            (PauliJordan.restriction_product_integrable 1 one_pos f f)
          refine h1.congr (Filter.Eventually.of_forall fun p => ?_)
          change (starRingEnd ℂ (massShellRestrictionFn 1 one_pos f p) *
            massShellRestrictionFn 1 one_pos f p).re = _
          rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        exact integral_pos_of_integrable_nonneg_ne_zero (x := (0 : PauliJordan.Momentum))
          ((massShellRestrictionFn_continuous 1 one_pos f).norm.pow 2) hint
          (fun _ => sq_nonneg _) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hf_ne0))
      linarith
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hres_ne)
  have hint_sq : Integrable (fun p : PauliJordan.Momentum =>
      ‖massShellRestrictionFn 1 one_pos h p‖ ^ 2) (massShellMeasure 1 one_pos) := by
    have h1 := Complex.reCLM.integrable_comp (PauliJordan.restriction_integrable 1 one_pos f)
    refine h1.congr (Filter.Eventually.of_forall fun p => ?_)
    change (massShellRestrictionFn 1 one_pos f p).re = _
    rw [hf_fn, Complex.ofReal_re]
  have hint_embed (a : Fin 4) : Integrable (fun p : PauliJordan.Momentum =>
      massShellEmbed 1 one_pos p a * ‖massShellRestrictionFn 1 one_pos h p‖ ^ 2)
      (massShellMeasure 1 one_pos) := by
    have h1 := Complex.imCLM.integrable_comp
      (PauliJordan.restriction_integrable 1 one_pos (PauliJordan.coordinateDeriv a f))
    have h2 := h1.const_mul (-(1 / (2 * Real.pi)))
    refine h2.congr (Filter.Eventually.of_forall fun p => ?_)
    change -(1 / (2 * Real.pi)) *
      (massShellRestrictionFn 1 one_pos (PauliJordan.coordinateDeriv a f) p).im = _
    rw [PauliJordan.restriction_coordinateDeriv, hf_fn]
    have hmul : -(2 * (Real.pi : ℂ) * Complex.I) * (massShellEmbed 1 one_pos p a : ℂ) *
        ((‖massShellRestrictionFn 1 one_pos h p‖ ^ 2 : ℝ) : ℂ) =
        ((-(2 * Real.pi * massShellEmbed 1 one_pos p a *
          ‖massShellRestrictionFn 1 one_pos h p‖ ^ 2) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    field_simp [Real.pi_ne_zero]
    ring
  have hR0_pos : 0 < R₀ := by
    apply mul_pos hc_pos
    exact integral_pos_of_integrable_nonneg_ne_zero (x := (0 : PauliJordan.Momentum))
      ((massShellRestrictionFn_continuous 1 one_pos h).norm.pow 2) hint_sq
      (fun _ => sq_nonneg _) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hh_ne0))
  have hint_en : Integrable (fun p : PauliJordan.Momentum =>
      onShellEnergy 1 one_pos p * ‖massShellRestrictionFn 1 one_pos h p‖ ^ 2)
      (massShellMeasure 1 one_pos) := hint_embed 0
  have hR1_gt : 2 * Real.pi * R₀ < R₁ := by
    have hdiff : R₁ - 2 * Real.pi * R₀ =
        2 * Real.pi * canonicalWaveScale *
          ∫ p : PauliJordan.Momentum,
            (onShellEnergy 1 one_pos p - 1) * ‖massShellRestrictionFn 1 one_pos h p‖ ^ 2
            ∂(massShellMeasure 1 one_pos) := by
      dsimp only [R₁, R₀]
      have hsub : (fun p : PauliJordan.Momentum =>
          (onShellEnergy 1 one_pos p - 1) * ‖massShellRestrictionFn 1 one_pos h p‖ ^ 2) =
          fun p => onShellEnergy 1 one_pos p * ‖massShellRestrictionFn 1 one_pos h p‖ ^ 2 -
            ‖massShellRestrictionFn 1 one_pos h p‖ ^ 2 := by
        funext p; ring
      rw [hsub, integral_sub hint_en hint_sq]
      ring
    have hpos_int : 0 < ∫ p : PauliJordan.Momentum,
        (onShellEnergy 1 one_pos p - 1) * ‖massShellRestrictionFn 1 one_pos h p‖ ^ 2
        ∂(massShellMeasure 1 one_pos) := by
      have hopen : IsOpen {p : PauliJordan.Momentum | massShellRestrictionFn 1 one_pos h p ≠ 0} :=
        isOpen_ne_fun (massShellRestrictionFn_continuous 1 one_pos h) continuous_const
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hopen 0 hh_ne0
      let p₁ : PauliJordan.Momentum := WithLp.toLp 2 ![δ / 2, 0, 0]
      have hp₁_norm : ‖p₁‖ = δ / 2 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
        change Real.sqrt (‖δ / 2‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2) = δ / 2
        simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero, Real.norm_eq_abs, sq_abs,
          Real.sqrt_sq (by linarith : 0 ≤ δ / 2)]
      have hp₁_mem : p₁ ∈ Metric.ball (0 : PauliJordan.Momentum) δ := by
        rw [Metric.mem_ball, dist_zero_right, hp₁_norm]
        linarith
      have hp₁_ne : massShellRestrictionFn 1 one_pos h p₁ ≠ 0 := hδ_ball hp₁_mem
      have hω_gt : 1 < onShellEnergy 1 one_pos p₁ := by
        have hsq := onShellEnergy_sq 1 one_pos p₁
        have hpos := onShellEnergy_pos 1 one_pos p₁
        rw [hp₁_norm] at hsq
        nlinarith [sq_pos_of_pos (half_pos hδ_pos)]
      have hcont : Continuous (fun p : PauliJordan.Momentum =>
          (onShellEnergy 1 one_pos p - 1) * ‖massShellRestrictionFn 1 one_pos h p‖ ^ 2) :=
        (((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0).comp
          (massShellEmbed_continuous 1 one_pos)).sub continuous_const).mul
          ((massShellRestrictionFn_continuous 1 one_pos h).norm.pow 2)
      have hint : Integrable (fun p : PauliJordan.Momentum =>
          (onShellEnergy 1 one_pos p - 1) * ‖massShellRestrictionFn 1 one_pos h p‖ ^ 2)
          (massShellMeasure 1 one_pos) := by
        have hsub : (fun p : PauliJordan.Momentum =>
            (onShellEnergy 1 one_pos p - 1) * ‖massShellRestrictionFn 1 one_pos h p‖ ^ 2) =
            fun p => onShellEnergy 1 one_pos p * ‖massShellRestrictionFn 1 one_pos h p‖ ^ 2 -
              ‖massShellRestrictionFn 1 one_pos h p‖ ^ 2 := by
          funext p; ring
        rw [hsub]
        exact (hint_embed 0).sub hint_sq
      have hnn : ∀ p : PauliJordan.Momentum,
          0 ≤ (onShellEnergy 1 one_pos p - 1) * ‖massShellRestrictionFn 1 one_pos h p‖ ^ 2 := by
        intro p
        have hω_ge : 1 ≤ onShellEnergy 1 one_pos p := by
          have hsq := onShellEnergy_sq 1 one_pos p
          have hpos := onShellEnergy_pos 1 one_pos p
          nlinarith [sq_nonneg ‖p‖]
        exact mul_nonneg (by linarith) (sq_nonneg _)
      have hne_p₁ : (onShellEnergy 1 one_pos p₁ - 1) *
          ‖massShellRestrictionFn 1 one_pos h p₁‖ ^ 2 ≠ 0 :=
        mul_ne_zero (by linarith) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp₁_ne))
      exact integral_pos_of_integrable_nonneg_ne_zero (x := p₁) hcont hint hnn hne_p₁
    have hpref : 0 < 2 * Real.pi * canonicalWaveScale := by positivity
    linarith [mul_pos hpref hpos_int]
  exact ⟨hN2_pos, hR0_pos, hR1_gt⟩

private theorem exists_correlated_bump_witness :
    ∃ (f : SchwartzSpace4) (R₀ R₁ N2 : ℝ) (P : Fin 3 → ℝ),
      HasCompactSupport (f : PauliJordan.Position → ℝ) ∧
      0 < N2 ∧
      N2 = ‖massShellRestriction 1 one_pos f‖ ^ 2 ∧
      0 < R₀ ∧
      2 * Real.pi * R₀ < R₁ ∧
      (∀ r₁ r₂ : ℝ,
        normalOrderedStressForm 1 one_pos 0 0 0
            (wedgeWeylVec 1 one_pos (r₁ • f)) (wedgeWeylVec 1 one_pos (r₂ • f)) =
          (((1 / 2) *
              ((r₁ + r₂) ^ 2 * (R₁ ^ 2 + ∑ j : Fin 3, P j ^ 2) -
                (r₂ - r₁) ^ 2 * (2 * Real.pi * R₀) ^ 2) *
              Real.exp (-((r₁ - r₂) ^ 2 * N2 / 2)) : ℝ) : ℂ)) := by
  obtain ⟨h, f, hf_cs, hh_ne0, hf_fn⟩ := exists_positive_correlated_bump
  let R₀ : ℝ := canonicalWaveScale *
    ∫ p : PauliJordan.Momentum, ‖massShellRestrictionFn 1 one_pos h p‖ ^ 2
      ∂(massShellMeasure 1 one_pos)
  let R₁ : ℝ := 2 * Real.pi * canonicalWaveScale *
    ∫ p : PauliJordan.Momentum, onShellEnergy 1 one_pos p *
        ‖massShellRestrictionFn 1 one_pos h p‖ ^ 2
      ∂(massShellMeasure 1 one_pos)
  let P : Fin 3 → ℝ := fun j => 2 * Real.pi * canonicalWaveScale *
    ∫ p : PauliJordan.Momentum, p j * ‖massShellRestrictionFn 1 one_pos h p‖ ^ 2
      ∂(massShellMeasure 1 one_pos)
  let N2 : ℝ := ‖massShellRestriction 1 one_pos f‖ ^ 2
  obtain ⟨hN2_pos, hR0_pos, hR1_gt⟩ := correlated_bump_moments_strict h f hh_ne0 hf_fn
  have hpe (r : ℝ) :
      positiveFreqEval 1 one_pos 0 (Complex.I • massShellRestriction 1 one_pos (r • f)) =
        ((r * R₀ : ℝ) : ℂ) * Complex.I := by
    rw [positiveFreqEval_I_restriction, classicalWaveFourier_smul_aux]
    have hcf0 : classicalWaveFourier 1 one_pos f 0 =
        ((∫ p : PauliJordan.Momentum, ‖massShellRestrictionFn 1 one_pos h p‖ ^ 2
          ∂(massShellMeasure 1 one_pos) : ℝ) : ℂ) := by
      unfold classicalWaveFourier
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      have hzero : WithLp.toLp 2 (0 : MinkowskiSpace) = 0 := rfl
      rw [hzero, inner_zero_left, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        one_mul, hf_fn, Complex.conj_ofReal]
    rw [hcf0, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
    dsimp only [R₀]
    push_cast
    ring
  have hpd (a : Fin 4) (r : ℝ) :
      positiveFreqDerivEval 1 one_pos a 0 (Complex.I • massShellRestriction 1 one_pos (r • f)) =
        ((r * (2 * Real.pi * canonicalWaveScale *
          ∫ p : PauliJordan.Momentum,
            massShellEmbed 1 one_pos p a * ‖massShellRestrictionFn 1 one_pos h p‖ ^ 2
            ∂(massShellMeasure 1 one_pos)) : ℝ) : ℂ) := by
    rw [positiveFreqDerivEval_I_restriction, map_smul, classicalWaveFourier_smul_aux]
    have hcf0 : classicalWaveFourier 1 one_pos (PauliJordan.coordinateDeriv a f) 0 =
        (2 * (Real.pi : ℂ) * Complex.I) *
          ((∫ p : PauliJordan.Momentum,
            massShellEmbed 1 one_pos p a * ‖massShellRestrictionFn 1 one_pos h p‖ ^ 2
            ∂(massShellMeasure 1 one_pos) : ℝ) : ℂ) := by
      unfold classicalWaveFourier
      rw [← integral_complex_ofReal, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      have hzero : WithLp.toLp 2 (0 : MinkowskiSpace) = 0 := rfl
      rw [hzero, inner_zero_left, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        one_mul, PauliJordan.restriction_coordinateDeriv, hf_fn, map_mul, map_mul, map_neg,
        map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal,
        Complex.conj_ofReal]
      push_cast
      ring
    rw [hcf0, map_mul, map_mul, map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_ofReal, Complex.conj_ofReal]
    push_cast
    linear_combination -((canonicalWaveScale : ℂ) * (r : ℂ) * (2 * (Real.pi : ℂ)) *
      ((∫ p : PauliJordan.Momentum,
        massShellEmbed 1 one_pos p a * ‖massShellRestrictionFn 1 one_pos h p‖ ^ 2
        ∂(massShellMeasure 1 one_pos) : ℝ) : ℂ)) * Complex.I_sq
  have hinner_pair (r₁ r₂ : ℝ) :
      @inner ℂ (ScalarFockSpace 1 one_pos) _
        (wedgeWeylState 1 one_pos (r₁ • f)) (wedgeWeylState 1 one_pos (r₂ • f)) =
      ((Real.exp (-((r₁ - r₂) ^ 2 * N2 / 2)) : ℝ) : ℂ) := by
    let u : OneParticleSpace 1 one_pos := massShellRestriction 1 one_pos f
    have hsm1 : massShellRestriction 1 one_pos (r₁ • f) = (r₁ : ℂ) • u := by
      rw [massShellRestriction_smul, Complex.coe_smul]
    have hsm2 : massShellRestriction 1 one_pos (r₂ • f) = (r₂ : ℂ) • u := by
      rw [massShellRestriction_smul, Complex.coe_smul]
    have hw1 : toFock 1 one_pos (wedgeWeylState 1 one_pos (r₁ • f)) =
        Complex.exp ((-(‖(r₁ : ℂ) • u‖ ^ 2 / 2) : ℝ)) • expVec (Complex.I • ((r₁ : ℂ) • u)) := by
      rw [← hsm1]; exact wedgeWeylState_eq_expVec 1 one_pos (r₁ • f)
    have hw2 : toFock 1 one_pos (wedgeWeylState 1 one_pos (r₂ • f)) =
        Complex.exp ((-(‖(r₂ : ℂ) • u‖ ^ 2 / 2) : ℝ)) • expVec (Complex.I • ((r₂ : ℂ) • u)) := by
      rw [← hsm2]; exact wedgeWeylState_eq_expVec 1 one_pos (r₂ • f)
    change @inner ℂ (BoseFockSpace (OneParticleSpace 1 one_pos)) _
      (toFock 1 one_pos (wedgeWeylState 1 one_pos (r₁ • f)))
      (toFock 1 one_pos (wedgeWeylState 1 one_pos (r₂ • f))) = _
    rw [hw1, hw2, inner_smul_left, inner_smul_right, inner_expVec,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      Complex.conj_I, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
      ← Complex.exp_conj, Complex.conj_ofReal, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add,
      Complex.ofReal_exp]
    congr 1
    simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp only [N2, u]
    push_cast
    linear_combination -((r₁ : ℂ) * (r₂ : ℂ) * (‖massShellRestriction 1 one_pos f‖ : ℂ) ^ 2) *
      Complex.I_sq
  refine ⟨f, R₀, R₁, N2, P, hf_cs, hN2_pos, rfl, hR0_pos, hR1_gt, fun r₁ r₂ => ?_⟩
  rw [normalOrderedStressForm_wedgeWeylVec_pair, hinner_pair]
  have hF_pair : coherentTransitionField 1 one_pos (r₁ • f) (r₂ • f) 0 =
      (((r₂ - r₁) * R₀ : ℝ) : ℂ) * Complex.I := by
    unfold coherentTransitionField
    rw [hpe r₁, hpe r₂, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hD0_pair : coherentTransitionFieldDeriv 1 one_pos 0 (r₁ • f) (r₂ • f) 0 =
      (((r₁ + r₂) * R₁ : ℝ) : ℂ) := by
    unfold coherentTransitionFieldDeriv
    rw [hpd 0 r₁, hpd 0 r₂, Complex.conj_ofReal]
    change (((r₁ * R₁ : ℝ) : ℂ) + ((r₂ * R₁ : ℝ) : ℂ)) = _
    push_cast
    ring
  have hDj_pair (j : Fin 3) : coherentTransitionFieldDeriv 1 one_pos j.succ (r₁ • f) (r₂ • f) 0 =
      (((r₁ + r₂) * P j : ℝ) : ℂ) := by
    unfold coherentTransitionFieldDeriv
    rw [hpd j.succ r₁, hpd j.succ r₂, Complex.conj_ofReal]
    change (((r₁ * P j : ℝ) : ℂ) + ((r₂ * P j : ℝ) : ℂ)) = _
    push_cast
    ring
  have hsum4 :
      (∑ c : Fin 4, ∑ d : Fin 4,
        ((CurvedNullToTensor.minkowskiMat (d := 4) c d : ℝ) : ℂ) *
          (coherentTransitionFieldDeriv 1 one_pos c (r₁ • f) (r₂ • f) 0 *
            coherentTransitionFieldDeriv 1 one_pos d (r₁ • f) (r₂ • f) 0)) =
      -((((r₁ + r₂) * R₁ : ℝ) : ℂ) ^ 2) +
        ∑ j : Fin 3, ((((r₁ + r₂) * P j : ℝ) : ℂ) ^ 2) := by
    rw [Fin.sum_univ_four, Fin.sum_univ_three]
    have hs0 : (Fin.succ (0 : Fin 3) : Fin 4) = 1 := rfl
    have hs1 : (Fin.succ (1 : Fin 3) : Fin 4) = 2 := rfl
    have hs2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
    simp only [Fin.sum_univ_four, CurvedNullToTensor.minkowskiMat, Matrix.of_apply,
      CurvedNullToTensor.minkowskiDiag, ↓reduceIte, Fin.isValue, Fin.reduceEq,
      Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg, zero_mul, add_zero, zero_add,
      one_mul, neg_one_mul]
    rw [hD0_pair, ← hs0, ← hs1, ← hs2, hDj_pair 0, hDj_pair 1, hDj_pair 2]
    ring
  have hη00 : ((CurvedNullToTensor.minkowskiMat (d := 4) 0 0 : ℝ) : ℂ) = -1 := by
    simp [CurvedNullToTensor.minkowskiMat, CurvedNullToTensor.minkowskiDiag]
  rw [hsum4, hD0_pair, hF_pair, hη00,
    Complex.ofReal_mul (_ * _) (Real.exp (-((r₁ - r₂) ^ 2 * N2 / 2)))]
  refine congrArg (· * ((Real.exp (-((r₁ - r₂) ^ 2 * N2 / 2)) : ℝ) : ℂ)) ?_
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  push_cast
  linear_combination ((2 * (Real.pi : ℂ)) ^ 2 / 2 * ((((r₂ : ℂ) - (r₁ : ℂ)) * (R₀ : ℂ)) ^ 2)) *
    Complex.I_sq

theorem coherent_positive_energy_density_witness :
    ∃ f : SchwartzSpace4,
      HasCompactSupport (f : PauliJordan.Position → ℝ) ∧
      0 < normalOrderedStressAvg 1 one_pos f 0 0 0 ∧
      (normalOrderedStressForm 1 one_pos 0 0 0
        (wedgeWeylVec 1 one_pos f) (wedgeWeylVec 1 one_pos f)).im = 0 := by
  obtain ⟨f, R₀, R₁, N2, P, hf_cs, _, _, hR0_pos, hR1_gt, hmat⟩ := exists_correlated_bump_witness
  have h11 := hmat 1 1
  rw [one_smul] at h11
  refine ⟨f, hf_cs, ?_, normalOrderedStressForm_diag_im_zero 1 one_pos 0 0 0 _⟩
  simp only [normalOrderedStressAvg, Matrix.of_apply, h11, Complex.ofReal_re]
  have hP_nn : 0 ≤ ∑ j : Fin 3, P j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hR1_pos : 0 < R₁ := by nlinarith [Real.pi_pos]
  have hsq : 0 < R₁ ^ 2 + ∑ j : Fin 3, P j ^ 2 := by nlinarith
  norm_num
  positivity

theorem offDiagonal_vacuum_coherent_nonzero_witness :
    ∃ f : SchwartzSpace4,
      HasCompactSupport (f : PauliJordan.Position → ℝ) ∧
      wedgeWeylState 1 one_pos f ≠ BoseFockSpace.vacuum (OneParticleSpace 1 one_pos) ∧
      0 < (normalOrderedStressForm 1 one_pos 0 0 0
        (vacuumVec 1 one_pos) (wedgeWeylVec 1 one_pos f)).re ∧
      normalOrderedStressForm 1 one_pos 0 0 0
        (vacuumVec 1 one_pos) (wedgeWeylVec 1 one_pos f) ≠ 0 := by
  obtain ⟨f, R₀, R₁, N2, P, hf_cs, hN2_pos, hN2_eq, hR0_pos, hR1_gt, hmat⟩ :=
    exists_correlated_bump_witness
  have h01 := hmat 0 1
  rw [zero_smul, one_smul, ← vacuumVec_eq_wedgeWeylVec_zero] at h01
  have hpos : 0 < (normalOrderedStressForm 1 one_pos 0 0 0
      (vacuumVec 1 one_pos) (wedgeWeylVec 1 one_pos f)).re := by
    rw [h01, Complex.ofReal_re]
    have hP_nn : 0 ≤ ∑ j : Fin 3, P j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hR0_2pi_pos : 0 < 2 * Real.pi * R₀ := by nlinarith [Real.pi_pos]
    have hdiff : 0 < R₁ ^ 2 + ∑ j : Fin 3, P j ^ 2 - (2 * Real.pi * R₀) ^ 2 := by nlinarith
    have hexp : 0 < Real.exp (-((0 - 1) ^ 2 * N2 / 2)) := Real.exp_pos _
    nlinarith
  have hne_vac :
      wedgeWeylState 1 one_pos f ≠ BoseFockSpace.vacuum (OneParticleSpace 1 one_pos) := by
    rw [← wedgeWeylState_zero_eq_vacuum]
    intro heq
    have h00 := normalOrderedStressForm_vacuum_eq_zero 1 one_pos 0 0 0
    have hvec : wedgeWeylVec 1 one_pos f = vacuumVec 1 one_pos := by
      apply Subtype.ext
      simpa only [wedgeWeylVec, vacuumVec, wedgeWeylState_zero_eq_vacuum] using heq
    rw [hvec, h00, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨f, hf_cs, hne_vac, hpos, ?_⟩
  intro h0
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

theorem offDiagonal_distinct_nonvacuum_coherent_nonzero_witness :
    ∃ f₁ f₂ : SchwartzSpace4,
      HasCompactSupport (f₁ : PauliJordan.Position → ℝ) ∧
      HasCompactSupport (f₂ : PauliJordan.Position → ℝ) ∧
      wedgeWeylState 1 one_pos f₁ ≠ BoseFockSpace.vacuum (OneParticleSpace 1 one_pos) ∧
      wedgeWeylState 1 one_pos f₂ ≠ BoseFockSpace.vacuum (OneParticleSpace 1 one_pos) ∧
      wedgeWeylState 1 one_pos f₁ ≠ wedgeWeylState 1 one_pos f₂ ∧
      0 < (normalOrderedStressForm 1 one_pos 0 0 0
        (wedgeWeylVec 1 one_pos f₁) (wedgeWeylVec 1 one_pos f₂)).re ∧
      normalOrderedStressForm 1 one_pos 0 0 0
        (wedgeWeylVec 1 one_pos f₁) (wedgeWeylVec 1 one_pos f₂) ≠ 0 := by
  obtain ⟨f, R₀, R₁, N2, P, hf_cs, hN2_pos, hN2_eq, hR0_pos, hR1_gt, hmat⟩ :=
    exists_correlated_bump_witness
  let f₁ : SchwartzSpace4 := f
  let f₂ : SchwartzSpace4 := (2 : ℝ) • f
  have hf₂_cs : HasCompactSupport (f₂ : PauliJordan.Position → ℝ) := by
    have hfun : (f₂ : PauliJordan.Position → ℝ) = (2 : ℝ) • (f : PauliJordan.Position → ℝ) := rfl
    rw [hfun]
    exact hf_cs.smul_left
  have h12 := hmat 1 2
  rw [one_smul] at h12
  have hP_nn : 0 ≤ ∑ j : Fin 3, P j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hR0_2pi_pos : 0 < 2 * Real.pi * R₀ := by nlinarith [Real.pi_pos]
  have hpos : 0 < (normalOrderedStressForm 1 one_pos 0 0 0
      (wedgeWeylVec 1 one_pos f₁) (wedgeWeylVec 1 one_pos f₂)).re := by
    dsimp only [f₁, f₂]
    rw [h12, Complex.ofReal_re]
    have hbr : 0 < (1 + 2 : ℝ) ^ 2 * (R₁ ^ 2 + ∑ j : Fin 3, P j ^ 2) -
        (2 - 1 : ℝ) ^ 2 * (2 * Real.pi * R₀) ^ 2 := by nlinarith
    have hexp : 0 < Real.exp (-((1 - 2 : ℝ) ^ 2 * N2 / 2)) := Real.exp_pos _
    nlinarith
  have hne_vac (r : ℝ) (hr : r ≠ 0) :
      wedgeWeylState 1 one_pos (r • f) ≠ BoseFockSpace.vacuum (OneParticleSpace 1 one_pos) := by
    intro heq
    have hvec : wedgeWeylVec 1 one_pos (r • f) = vacuumVec 1 one_pos := Subtype.ext heq
    have hrr := hmat r r
    rw [hvec, normalOrderedStressForm_vacuum_eq_zero] at hrr
    have hre := congrArg Complex.re hrr.symm
    rw [Complex.ofReal_re, Complex.zero_re] at hre
    have hR1_pos : 0 < R₁ := by nlinarith
    have hval : 0 < (1 / 2 : ℝ) * ((r + r) ^ 2 * (R₁ ^ 2 + ∑ j : Fin 3, P j ^ 2) -
        (r - r) ^ 2 * (2 * Real.pi * R₀) ^ 2) * Real.exp (-((r - r) ^ 2 * N2 / 2)) := by
      have hr2 : 0 < (r + r) ^ 2 := sq_pos_of_ne_zero (fun h => hr (by linarith))
      have hsq : 0 < R₁ ^ 2 + ∑ j : Fin 3, P j ^ 2 := by nlinarith
      simp only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_div, neg_zero,
        Real.exp_zero, mul_one, sub_zero]
      positivity
    linarith
  have hne1 : wedgeWeylState 1 one_pos f₁ ≠ BoseFockSpace.vacuum (OneParticleSpace 1 one_pos) := by
    simpa only [f₁, one_smul] using hne_vac 1 one_ne_zero
  have hne2 : wedgeWeylState 1 one_pos f₂ ≠ BoseFockSpace.vacuum (OneParticleSpace 1 one_pos) :=
    hne_vac 2 two_ne_zero
  have hne12 : wedgeWeylState 1 one_pos f₁ ≠ wedgeWeylState 1 one_pos f₂ := by
    intro heq
    have hvec : wedgeWeylVec 1 one_pos f₁ = wedgeWeylVec 1 one_pos f₂ := Subtype.ext heq
    have h11 := hmat 1 1
    have h22 := hmat 2 2
    rw [one_smul] at h11
    change normalOrderedStressForm 1 one_pos 0 0 0
      (wedgeWeylVec 1 one_pos f₁) (wedgeWeylVec 1 one_pos f₁) = _ at h11
    change normalOrderedStressForm 1 one_pos 0 0 0
      (wedgeWeylVec 1 one_pos f₂) (wedgeWeylVec 1 one_pos f₂) = _ at h22
    rw [hvec, h22] at h11
    have hre := congrArg Complex.re h11
    simp only [Complex.ofReal_re, sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_div,
      neg_zero, Real.exp_zero, mul_one, sub_zero] at hre
    have hR1_pos : 0 < R₁ := by nlinarith
    have hsq : 0 < R₁ ^ 2 + ∑ j : Fin 3, P j ^ 2 := by nlinarith
    nlinarith
  refine ⟨f₁, f₂, hf_cs, hf₂_cs, hne1, hne2, hne12, hpos, ?_⟩
  intro h0
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

theorem coherent_superposition_negative_energy_density_witness :
    ∃ Ψ : coherentStateSpan 1 one_pos,
      Ψ ≠ 0 ∧
      (normalOrderedStressForm 1 one_pos 0 0 0 Ψ Ψ).re < 0 ∧
      (normalOrderedStressForm 1 one_pos 0 0 0 Ψ Ψ).im = 0 := by
  obtain ⟨f, R₀, R₁, N2, P, _, hN2_pos, hN2_eq, hR0_pos, hR1_gt, hmat⟩ :=
    exists_correlated_bump_witness
  have hP_nn : 0 ≤ ∑ j : Fin 3, P j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hR0_2pi_pos : 0 < 2 * Real.pi * R₀ := by nlinarith [Real.pi_pos]
  let E₁₁ : ℝ := (normalOrderedStressForm 1 one_pos 0 0 0
    (wedgeWeylVec 1 one_pos f) (wedgeWeylVec 1 one_pos f)).re
  let E₀₁ : ℝ := (normalOrderedStressForm 1 one_pos 0 0 0
    (vacuumVec 1 one_pos) (wedgeWeylVec 1 one_pos f)).re
  have h11 := hmat 1 1
  rw [one_smul] at h11
  have h01 := hmat 0 1
  rw [zero_smul, one_smul, ← vacuumVec_eq_wedgeWeylVec_zero] at h01
  have hE11_pos : 0 < E₁₁ := by
    dsimp only [E₁₁]
    rw [h11, Complex.ofReal_re]
    have hR1_pos : 0 < R₁ := by nlinarith
    have hsq : 0 < R₁ ^ 2 + ∑ j : Fin 3, P j ^ 2 := by nlinarith
    norm_num
    positivity
  have hE01_pos : 0 < E₀₁ := by
    dsimp only [E₀₁]
    rw [h01, Complex.ofReal_re]
    have hdiff : 0 < R₁ ^ 2 + ∑ j : Fin 3, P j ^ 2 - (2 * Real.pi * R₀) ^ 2 := by nlinarith
    have hexp : 0 < Real.exp (-((0 - 1) ^ 2 * N2 / 2)) := Real.exp_pos _
    nlinarith
  have h01_real : normalOrderedStressForm 1 one_pos 0 0 0
      (vacuumVec 1 one_pos) (wedgeWeylVec 1 one_pos f) = (E₀₁ : ℂ) := by
    dsimp only [E₀₁]
    rw [h01, Complex.ofReal_re]
  have h10_real : normalOrderedStressForm 1 one_pos 0 0 0
      (wedgeWeylVec 1 one_pos f) (vacuumVec 1 one_pos) = (E₀₁ : ℂ) := by
    rw [← normalOrderedStressForm_hermitian, h01_real, Complex.conj_ofReal]
  have h11_real : normalOrderedStressForm 1 one_pos 0 0 0
      (wedgeWeylVec 1 one_pos f) (wedgeWeylVec 1 one_pos f) = (E₁₁ : ℂ) := by
    dsimp only [E₁₁]
    rw [h11, Complex.ofReal_re]
  let c : ℝ := E₀₁ / (E₁₁ + 1)
  let Ψ : coherentStateSpan 1 one_pos :=
    vacuumVec 1 one_pos - (c : ℂ) • wedgeWeylVec 1 one_pos f
  have hval : normalOrderedStressForm 1 one_pos 0 0 0 Ψ Ψ =
      ((-2 * c * E₀₁ + c ^ 2 * E₁₁ : ℝ) : ℂ) := by
    dsimp only [Ψ]
    simp only [map_sub, LinearMap.sub_apply, map_smulₛₗ, LinearMap.smul_apply,
      smul_eq_mul, Complex.conj_ofReal, RingHom.id_apply, normalOrderedStressForm_vacuum_eq_zero,
      h01_real, h10_real, h11_real]
    push_cast
    ring
  have hneg : (normalOrderedStressForm 1 one_pos 0 0 0 Ψ Ψ).re < 0 := by
    rw [hval, Complex.ofReal_re]
    have hdenom : 0 < E₁₁ + 1 := by linarith
    have halg : -2 * c * E₀₁ + c ^ 2 * E₁₁ = -(E₀₁ ^ 2 * (E₁₁ + 2)) / (E₁₁ + 1) ^ 2 := by
      dsimp only [c]
      field_simp [hdenom.ne']
      ring
    rw [halg, div_lt_iff₀ (sq_pos_of_pos hdenom), zero_mul]
    nlinarith [sq_pos_of_pos hE01_pos]
  have hΨ_ne : Ψ ≠ 0 := by
    intro h0
    rw [h0, map_zero, Complex.zero_re] at hneg
    exact lt_irrefl 0 hneg
  exact ⟨Ψ, hΨ_ne, hneg, normalOrderedStressForm_diag_im_zero 1 one_pos 0 0 0 Ψ⟩

theorem exists_nonzero_wave_admissible_araki_einstein_normalOrdered_witness
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
    ∃ (f : SchwartzSpace4) (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ),
      f ≠ 0 ∧
      (∃ x, 0 < normalOrderedStressAvg m hm f x 0 0) ∧
      LinearizedAreaIdentity.AdmissiblePerturbation h ∧
      (∀ (x : MinkowskiSpace) (a b : Fin 4),
        (LinearizedGravitationalWaves.linEinstein h a b x : ℂ) =
          ((8 * Real.pi * G : ℝ) : ℂ) *
            normalOrderedStressForm m hm x a b (wedgeWeylVec m hm f) (wedgeWeylVec m hm f)) ∧
      (∀ (g : PoincareCover) (s : ℝ),
        let ts : PoincareCover := (![s, s, 0, 0], 1)
        arakiRelativeEntropy
            (CutWedgeRelativeEntropy.poincareWedgeCutRelativeData m hm (g * ts) f) < ⊤ ∧
        HasDerivAt (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g))
          (-(LinearizedAreaIdentity.areaAccel h g s / (4 * G))) s ∧
        deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s +
          LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0) := by
  obtain ⟨f, h, hf_ne, _, hT00, hadm, _, _, _, hEin, haraki, _⟩ :=
    CoherentEntropyAreaEinsteinEquiv.exists_nonzero_wave_admissible_araki_einstein_witness hm hG
  refine ⟨f, h, hf_ne, ?_, hadm, ?_, haraki⟩
  · obtain ⟨x, hx⟩ := hT00
    refine ⟨x, ?_⟩
    rwa [normalOrderedStressAvg_eq_classicalWaveStressEnergy]
  · intro x a b
    rw [normalOrderedStressForm_wedgeWeylVec_diag, ← Complex.ofReal_mul, hEin x a b]

end WitnessesAndControls

assert_no_sorry linearIndependent_expVec
assert_no_sorry wedgeWeylState_zero_eq_vacuum
assert_no_sorry vacuumVec_eq_wedgeWeylVec_zero
assert_no_sorry coherentStateSpan_eq_expVec_span
assert_no_sorry coherentBasis_apply_val
assert_no_sorry wedgeWeylVec_eq_smul_coherentBasis
assert_no_sorry poincare_wedgeWeylState
assert_no_sorry poincare_mem_coherentStateSpan
assert_no_sorry annihilation_expVec
assert_no_sorry annihilation_wedgeWeylState
assert_no_sorry fieldAnnihilateOp_wedgeWeylVec
assert_no_sorry fieldDerivAnnihilateOp_wedgeWeylVec
assert_no_sorry smear_fieldAnnihilateOp_eq_annihilation
assert_no_sorry smear_fieldForm_eq_segalField
assert_no_sorry smear_normalOrderedFieldProd_eq_wickSubtractedSegal
assert_no_sorry smear_normalOrderedDerivProd_eq_wickSubtractedSegal
assert_no_sorry smear_normalOrderedStressSplitForm_eq_wickSubtractedSegal
assert_no_sorry normalOrderedStressSplitForm_contDiff
assert_no_sorry normalOrderedStressSplitForm_tendsto_coincidence
assert_no_sorry normalOrderedStressForm_unique_of_wickSubtractedSegal
assert_no_sorry normalOrderedStressSplitForm_hermitian
assert_no_sorry normalOrderedStressForm_hermitian
assert_no_sorry normalOrderedStressForm_diag_im_zero
assert_no_sorry normalOrderedStressForm_symm_indices
assert_no_sorry normalOrderedStressForm_vacuum_eq_zero
assert_no_sorry normalOrderedStressForm_poincare_covariant
assert_no_sorry normalOrderedStressForm_wedgeWeylVec_pair
assert_no_sorry normalOrderedStressForm_wedgeWeylVec_diag
assert_no_sorry normalOrderedStressAvg_eq_classicalWaveStressEnergy
assert_no_sorry normalOrderedStressForm_conserved_span
assert_no_sorry normalOrderedStressAvg_flatDiv_eq_zero
assert_no_sorry normalOrderedStressAvg_divergence_eq_zero
assert_no_sorry wedgeCoherentModularEnergy_eq_boost_normalOrderedStressAvg
assert_no_sorry coherent_araki_entropy_areaAccel_iff_linearized_einstein_normalOrdered
assert_no_sorry coherent_araki_entropy_areaAccel_iff_linearized_einstein_normalOrderedForm
assert_no_sorry vacuum_normalOrderedStress_zero_witness
assert_no_sorry coherent_positive_energy_density_witness
assert_no_sorry offDiagonal_vacuum_coherent_nonzero_witness
assert_no_sorry offDiagonal_distinct_nonvacuum_coherent_nonzero_witness
assert_no_sorry coherent_superposition_negative_energy_density_witness
assert_no_sorry exists_nonzero_wave_admissible_araki_einstein_normalOrdered_witness

assert_pure_kernel linearIndependent_expVec
assert_pure_kernel oneParticleSchwartzRange
assert_pure_kernel coherentStateSpan
assert_pure_kernel wedgeWeylVec
assert_pure_kernel wedgeWeylState_zero_eq_vacuum
assert_pure_kernel vacuumVec
assert_pure_kernel vacuumVec_eq_wedgeWeylVec_zero
assert_pure_kernel coherentStateSpan_eq_expVec_span
assert_pure_kernel coherentBasis
assert_pure_kernel coherentBasis_apply_val
assert_pure_kernel wedgeWeylVec_eq_smul_coherentBasis
assert_pure_kernel poincare_wedgeWeylState
assert_pure_kernel poincare_mem_coherentStateSpan
assert_pure_kernel poincareCoherentOp
assert_pure_kernel modePlaneWave
assert_pure_kernel positiveFreqEval
assert_pure_kernel positiveFreqDerivEval
assert_pure_kernel fieldAnnihilateOp
assert_pure_kernel fieldDerivAnnihilateOp
assert_pure_kernel normalOrderedBilinear
assert_pure_kernel normalOrderedFieldProd
assert_pure_kernel normalOrderedDerivProd
assert_pure_kernel normalOrderedStressSplitForm
assert_pure_kernel normalOrderedStressForm
assert_pure_kernel normalOrderedStressAvg
assert_pure_kernel coherentTransitionField
assert_pure_kernel coherentTransitionFieldDeriv
assert_pure_kernel wickSubtractedSegalForm
assert_pure_kernel annihilation_expVec
assert_pure_kernel annihilation_wedgeWeylState
assert_pure_kernel fieldAnnihilateOp_wedgeWeylVec
assert_pure_kernel fieldDerivAnnihilateOp_wedgeWeylVec
assert_pure_kernel smear_fieldAnnihilateOp_eq_annihilation
assert_pure_kernel smear_fieldForm_eq_segalField
assert_pure_kernel smear_normalOrderedFieldProd_eq_wickSubtractedSegal
assert_pure_kernel smear_normalOrderedDerivProd_eq_wickSubtractedSegal
assert_pure_kernel smear_normalOrderedStressSplitForm_eq_wickSubtractedSegal
assert_pure_kernel normalOrderedStressSplitForm_contDiff
assert_pure_kernel normalOrderedStressSplitForm_tendsto_coincidence
assert_pure_kernel normalOrderedStressForm_unique_of_wickSubtractedSegal
assert_pure_kernel normalOrderedStressSplitForm_hermitian
assert_pure_kernel normalOrderedStressForm_hermitian
assert_pure_kernel normalOrderedStressForm_diag_im_zero
assert_pure_kernel normalOrderedStressForm_symm_indices
assert_pure_kernel normalOrderedStressForm_vacuum_eq_zero
assert_pure_kernel normalOrderedStressForm_poincare_covariant
assert_pure_kernel normalOrderedStressForm_wedgeWeylVec_pair
assert_pure_kernel normalOrderedStressForm_wedgeWeylVec_diag
assert_pure_kernel normalOrderedStressAvg_eq_classicalWaveStressEnergy
assert_pure_kernel normalOrderedStressForm_conserved_span
assert_pure_kernel normalOrderedStressAvg_flatDiv_eq_zero
assert_pure_kernel normalOrderedStressAvg_divergence_eq_zero
assert_pure_kernel wedgeCoherentModularEnergy_eq_boost_normalOrderedStressAvg
assert_pure_kernel coherent_araki_entropy_areaAccel_iff_linearized_einstein_normalOrdered
assert_pure_kernel coherent_araki_entropy_areaAccel_iff_linearized_einstein_normalOrderedForm
assert_pure_kernel vacuum_normalOrderedStress_zero_witness
assert_pure_kernel coherent_positive_energy_density_witness
assert_pure_kernel offDiagonal_vacuum_coherent_nonzero_witness
assert_pure_kernel offDiagonal_distinct_nonvacuum_coherent_nonzero_witness
assert_pure_kernel coherent_superposition_negative_energy_density_witness
assert_pure_kernel exists_nonzero_wave_admissible_araki_einstein_normalOrdered_witness

assert_statement_coupled smear_fieldAnnihilateOp_eq_annihilation
  [fieldAnnihilateOp, BoseFockSpace.annihilation, canonicalWaveScale, massShellRestriction]
assert_statement_coupled smear_fieldForm_eq_segalField
  [fieldAnnihilateOp, BoseFockSpace.segalField, canonicalWaveScale, massShellRestriction]
assert_statement_coupled smear_normalOrderedFieldProd_eq_wickSubtractedSegal
  [normalOrderedFieldProd, wickSubtractedSegalForm]
assert_statement_coupled smear_normalOrderedDerivProd_eq_wickSubtractedSegal
  [normalOrderedDerivProd, wickSubtractedSegalForm, PauliJordan.coordinateDeriv]
assert_statement_coupled smear_normalOrderedStressSplitForm_eq_wickSubtractedSegal
  [normalOrderedStressSplitForm, wickSubtractedSegalForm, PauliJordan.coordinateDeriv,
    CurvedNullToTensor.minkowskiMat]
assert_statement_coupled normalOrderedStressForm_unique_of_wickSubtractedSegal
  [normalOrderedStressSplitForm, normalOrderedStressForm, wickSubtractedSegalForm,
    PauliJordan.coordinateDeriv, CurvedNullToTensor.minkowskiMat]
assert_statement_coupled normalOrderedStressForm_poincare_covariant
  [normalOrderedStressForm, poincareCoherentOp, sl2c_to_lorentz]
assert_statement_coupled normalOrderedStressForm_wedgeWeylVec_diag
  [normalOrderedStressForm, wedgeWeylVec, classicalWaveStressEnergy]
assert_statement_coupled normalOrderedStressAvg_eq_classicalWaveStressEnergy
  [normalOrderedStressAvg, classicalWaveStressEnergy]
assert_statement_coupled normalOrderedStressForm_conserved_span
  [PlanesToLinearizedEinstein.flatDiv, normalOrderedStressForm]
assert_statement_coupled normalOrderedStressAvg_flatDiv_eq_zero
  [PlanesToLinearizedEinstein.flatDiv, normalOrderedStressAvg]
assert_statement_coupled normalOrderedStressAvg_divergence_eq_zero
  [CoordinateCurvature.divergence, CurvedNullToTensor.minkowskiMat, normalOrderedStressAvg]
assert_statement_coupled wedgeCoherentModularEnergy_eq_boost_normalOrderedStressAvg
  [wedgeCoherentModularEnergy, normalOrderedStressAvg, spacetimePoint]
assert_statement_coupled coherent_araki_entropy_areaAccel_iff_linearized_einstein_normalOrdered
  [LinearizedAreaIdentity.AdmissiblePerturbation,
    CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy, LinearizedAreaIdentity.areaAccel,
    LinearizedGravitationalWaves.linEinstein, normalOrderedStressAvg]
assert_statement_coupled coherent_araki_entropy_areaAccel_iff_linearized_einstein_normalOrderedForm
  [LinearizedAreaIdentity.AdmissiblePerturbation, arakiRelativeEntropy,
    CutWedgeRelativeEntropy.poincareWedgeCutRelativeData,
    CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy, LinearizedAreaIdentity.areaAccel,
    LinearizedGravitationalWaves.linEinstein, normalOrderedStressForm, wedgeWeylVec]
assert_statement_coupled offDiagonal_vacuum_coherent_nonzero_witness
  [normalOrderedStressForm, vacuumVec, wedgeWeylVec, wedgeWeylState, BoseFockSpace.vacuum]
assert_statement_coupled coherent_superposition_negative_energy_density_witness
  [coherentStateSpan, normalOrderedStressForm]
assert_statement_coupled exists_nonzero_wave_admissible_araki_einstein_normalOrdered_witness
  [normalOrderedStressAvg, LinearizedAreaIdentity.AdmissiblePerturbation,
    LinearizedGravitationalWaves.linEinstein, normalOrderedStressForm, wedgeWeylVec,
    arakiRelativeEntropy, CutWedgeRelativeEntropy.poincareWedgeCutRelativeData,
    CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy, LinearizedAreaIdentity.areaAccel]

end PhysProof.Physics.QFT.FreeField.NormalOrderedStressTensor
