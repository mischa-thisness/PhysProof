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

theorem annihilation_expVec {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (v w : H) :
    BoseFockSpace.annihilation H v (expVec w) = (inner ℂ v w) • expVec w := by
  sorry

theorem annihilation_wedgeWeylState (m : ℝ) (hm : 0 < m) (v : OneParticleSpace m hm)
    (f : SchwartzSpace4) :
    BoseFockSpace.annihilation (OneParticleSpace m hm) v (wedgeWeylState m hm f) =
      (inner ℂ v (Complex.I • massShellRestriction m hm f)) • wedgeWeylState m hm f := by
  sorry

theorem fieldAnnihilateOp_wedgeWeylVec (m : ℝ) (hm : 0 < m) (x : MinkowskiSpace)
    (f : SchwartzSpace4) :
    fieldAnnihilateOp m hm x (wedgeWeylVec m hm f) =
      positiveFreqEval m hm x (Complex.I • massShellRestriction m hm f) •
        wedgeWeylVec m hm f := by
  sorry

theorem fieldDerivAnnihilateOp_wedgeWeylVec (m : ℝ) (hm : 0 < m) (a : Fin 4)
    (x : MinkowskiSpace) (f : SchwartzSpace4) :
    fieldDerivAnnihilateOp m hm a x (wedgeWeylVec m hm f) =
      positiveFreqDerivEval m hm a x (Complex.I • massShellRestriction m hm f) •
        wedgeWeylVec m hm f := by
  sorry

theorem smear_fieldAnnihilateOp_eq_annihilation (m : ℝ) (hm : 0 < m) (g : SchwartzSpace4)
    (Ψ₁ Ψ₂ : coherentStateSpan m hm) :
    ∫ x : PauliJordan.Position,
        (g x : ℂ) *
          @inner ℂ (ScalarFockSpace m hm) _ Ψ₁.val
            (fieldAnnihilateOp m hm (WithLp.ofLp x) Ψ₂).val =
      @inner ℂ (ScalarFockSpace m hm) _ Ψ₁.val
        (BoseFockSpace.annihilation (OneParticleSpace m hm)
          (canonicalWaveScale • massShellRestriction m hm g) Ψ₂.val) := by
  sorry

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
  sorry

theorem smear_normalOrderedFieldProd_eq_wickSubtractedSegal (m : ℝ) (hm : 0 < m)
    (g₁ g₂ : SchwartzSpace4) (Ψ₁ Ψ₂ : coherentStateSpan m hm) :
    ∫ x : PauliJordan.Position, ∫ y : PauliJordan.Position,
        (g₁ x : ℂ) * (g₂ y : ℂ) *
          normalOrderedFieldProd m hm (WithLp.ofLp x) (WithLp.ofLp y) Ψ₁ Ψ₂ =
      wickSubtractedSegalForm m hm g₁ g₂ Ψ₁.val Ψ₂.val := by
  sorry

theorem smear_normalOrderedDerivProd_eq_wickSubtractedSegal (m : ℝ) (hm : 0 < m)
    (a b : Fin 4) (g₁ g₂ : SchwartzSpace4) (Ψ₁ Ψ₂ : coherentStateSpan m hm) :
    ∫ x : PauliJordan.Position, ∫ y : PauliJordan.Position,
        (g₁ x : ℂ) * (g₂ y : ℂ) *
          normalOrderedDerivProd m hm a b (WithLp.ofLp x) (WithLp.ofLp y) Ψ₁ Ψ₂ =
      wickSubtractedSegalForm m hm
        (PauliJordan.coordinateDeriv a g₁) (PauliJordan.coordinateDeriv b g₂) Ψ₁.val Ψ₂.val := by
  sorry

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
  sorry

theorem normalOrderedStressSplitForm_contDiff (m : ℝ) (hm : 0 < m) (a b : Fin 4)
    (Ψ₁ Ψ₂ : coherentStateSpan m hm) :
    ContDiff ℝ ∞ (fun p : MinkowskiSpace × MinkowskiSpace =>
      normalOrderedStressSplitForm m hm p.fst p.snd a b Ψ₁ Ψ₂) := by
  sorry

theorem normalOrderedStressSplitForm_tendsto_coincidence (m : ℝ) (hm : 0 < m)
    (x : MinkowskiSpace) (a b : Fin 4) (Ψ₁ Ψ₂ : coherentStateSpan m hm) :
    Tendsto (fun y : MinkowskiSpace => normalOrderedStressSplitForm m hm x y a b Ψ₁ Ψ₂)
      (𝓝 x) (𝓝 (normalOrderedStressForm m hm x a b Ψ₁ Ψ₂)) := by
  sorry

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
  sorry

end ModeActionAndSegalWickAgreement

section StructuralAndPoincareProperties

theorem normalOrderedStressSplitForm_hermitian (m : ℝ) (hm : 0 < m)
    (x y : MinkowskiSpace) (a b : Fin 4) (Ψ₁ Ψ₂ : coherentStateSpan m hm) :
    starRingEnd ℂ (normalOrderedStressSplitForm m hm x y a b Ψ₂ Ψ₁) =
      normalOrderedStressSplitForm m hm x y a b Ψ₁ Ψ₂ := by
  sorry

theorem normalOrderedStressForm_hermitian (m : ℝ) (hm : 0 < m)
    (x : MinkowskiSpace) (a b : Fin 4) (Ψ₁ Ψ₂ : coherentStateSpan m hm) :
    starRingEnd ℂ (normalOrderedStressForm m hm x a b Ψ₂ Ψ₁) =
      normalOrderedStressForm m hm x a b Ψ₁ Ψ₂ := by
  sorry

theorem normalOrderedStressForm_diag_im_zero (m : ℝ) (hm : 0 < m)
    (x : MinkowskiSpace) (a b : Fin 4) (Ψ : coherentStateSpan m hm) :
    (normalOrderedStressForm m hm x a b Ψ Ψ).im = 0 := by
  sorry

theorem normalOrderedStressForm_symm_indices (m : ℝ) (hm : 0 < m)
    (x : MinkowskiSpace) (a b : Fin 4) (Ψ₁ Ψ₂ : coherentStateSpan m hm) :
    normalOrderedStressForm m hm x a b Ψ₁ Ψ₂ =
      normalOrderedStressForm m hm x b a Ψ₁ Ψ₂ := by
  sorry

theorem normalOrderedStressForm_vacuum_eq_zero (m : ℝ) (hm : 0 < m)
    (x : MinkowskiSpace) (a b : Fin 4) :
    normalOrderedStressForm m hm x a b (vacuumVec m hm) (vacuumVec m hm) = 0 := by
  sorry

theorem normalOrderedStressForm_poincare_covariant (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (x : MinkowskiSpace) (a b : Fin 4)
    (Ψ₁ Ψ₂ : coherentStateSpan m hm) :
    normalOrderedStressForm m hm x a b
        (poincareCoherentOp m hm g⁻¹ Ψ₁) (poincareCoherentOp m hm g⁻¹ Ψ₂) =
      ∑ r : Fin 4, ∑ s : Fin 4,
        (((sl2c_to_lorentz g.snd).val r a * (sl2c_to_lorentz g.snd).val s b : ℝ) : ℂ) *
          normalOrderedStressForm m hm
            ((sl2c_to_lorentz g.snd).val.mulVec x + g.fst) r s Ψ₁ Ψ₂ := by
  sorry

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
  sorry

theorem normalOrderedStressForm_wedgeWeylVec_diag (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x : MinkowskiSpace) (a b : Fin 4) :
    normalOrderedStressForm m hm x a b (wedgeWeylVec m hm f) (wedgeWeylVec m hm f) =
      (classicalWaveStressEnergy m hm f x a b : ℂ) := by
  sorry

theorem normalOrderedStressAvg_eq_classicalWaveStressEnergy (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x : MinkowskiSpace) :
    normalOrderedStressAvg m hm f x = classicalWaveStressEnergy m hm f x := by
  sorry

theorem normalOrderedStressForm_conserved_span (m : ℝ) (hm : 0 < m)
    (Ψ₁ Ψ₂ : coherentStateSpan m hm) (b : Fin 4) (x : MinkowskiSpace) :
    PlanesToLinearizedEinstein.flatDiv
        (fun y => Matrix.of fun c d =>
          (normalOrderedStressForm m hm y c d Ψ₁ Ψ₂).re) b x = 0 ∧
    PlanesToLinearizedEinstein.flatDiv
        (fun y => Matrix.of fun c d =>
          (normalOrderedStressForm m hm y c d Ψ₁ Ψ₂).im) b x = 0 := by
  sorry

theorem normalOrderedStressAvg_flatDiv_eq_zero (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (b : Fin 4) (x : MinkowskiSpace) :
    PlanesToLinearizedEinstein.flatDiv (normalOrderedStressAvg m hm f) b x = 0 := by
  sorry

theorem normalOrderedStressAvg_divergence_eq_zero (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (b : Fin 4) (x : MinkowskiSpace) :
    CoordinateCurvature.divergence
      (fun _ => CurvedNullToTensor.minkowskiMat (d := 4))
      (normalOrderedStressAvg m hm f) b x = 0 := by
  sorry

end CoherentExpectationAndConservation

section Section31EinsteinAndModularCoupling

theorem wedgeCoherentModularEnergy_eq_boost_normalOrderedStressAvg (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) :
    wedgeCoherentModularEnergy m hm f =
      2 * Real.pi *
        ∫ x : PauliJordan.Momentum,
          x 0 * normalOrderedStressAvg m hm f (spacetimePoint 0 x) 0 0 := by
  sorry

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
  sorry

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
  sorry

end Section31EinsteinAndModularCoupling

section WitnessesAndControls

theorem vacuum_normalOrderedStress_zero_witness :
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      normalOrderedStressForm 1 one_pos x a b (vacuumVec 1 one_pos) (vacuumVec 1 one_pos) = 0) ∧
    (∀ x : MinkowskiSpace, normalOrderedStressAvg 1 one_pos 0 x = 0) := by
  sorry

theorem coherent_positive_energy_density_witness :
    ∃ f : SchwartzSpace4,
      HasCompactSupport (f : PauliJordan.Position → ℝ) ∧
      0 < normalOrderedStressAvg 1 one_pos f 0 0 0 ∧
      (normalOrderedStressForm 1 one_pos 0 0 0
        (wedgeWeylVec 1 one_pos f) (wedgeWeylVec 1 one_pos f)).im = 0 := by
  sorry

theorem offDiagonal_vacuum_coherent_nonzero_witness :
    ∃ f : SchwartzSpace4,
      HasCompactSupport (f : PauliJordan.Position → ℝ) ∧
      wedgeWeylState 1 one_pos f ≠ BoseFockSpace.vacuum (OneParticleSpace 1 one_pos) ∧
      0 < (normalOrderedStressForm 1 one_pos 0 0 0
        (vacuumVec 1 one_pos) (wedgeWeylVec 1 one_pos f)).re ∧
      normalOrderedStressForm 1 one_pos 0 0 0
        (vacuumVec 1 one_pos) (wedgeWeylVec 1 one_pos f) ≠ 0 := by
  sorry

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
  sorry

theorem coherent_superposition_negative_energy_density_witness :
    ∃ Ψ : coherentStateSpan 1 one_pos,
      Ψ ≠ 0 ∧
      (normalOrderedStressForm 1 one_pos 0 0 0 Ψ Ψ).re < 0 ∧
      (normalOrderedStressForm 1 one_pos 0 0 0 Ψ Ψ).im = 0 := by
  sorry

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
  sorry

end WitnessesAndControls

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

end PhysProof.Physics.QFT.FreeField.NormalOrderedStressTensor
