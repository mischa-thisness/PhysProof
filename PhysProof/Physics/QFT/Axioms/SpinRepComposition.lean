import PhysProof.Physics.QFT.Axioms.TemperedWightman
import PhysProof.Physics.QFT.FreeField.PoincareActionLaw
import PhysProof.Util.AssertPureKernel
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! Spin Representation Composition — Covariance makes the spin matrices of a Wightman theory with independent fields compose in reversed order, and composing in both orders would make them trivial. -/

noncomputable section

namespace PhysProof

theorem eq_one_of_map_mul_both_orders {R : Type*} [Monoid R] {S : SL2C → R} (hone : S 1 = 1)
    (hmul : ∀ A B : SL2C, S (A * B) = S A * S B) (hrev : ∀ A B : SL2C, S (A * B) = S B * S A)
    (A : SL2C) : S A = 1 := by
  let φ : SL2C →* R := { toFun := S, map_one' := hone, map_mul' := hmul }
  have hker : _root_.commutator SL2C ≤ φ.toHomUnits.ker := by
    rw [_root_.commutator_def, Subgroup.commutator_le]
    intro B _ C _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    apply Units.ext
    change S B * S C = S C * S B
    rw [← hmul, hrev]
  have htop : _root_.commutator SL2C = ⊤ :=
    Matrix.SL2.commutator_eq_top (a := (2 : ℂ)) two_ne_zero (by norm_num)
  have hA : A ∈ φ.toHomUnits.ker := hker (by
    rw [htop]
    exact Subgroup.mem_top A)
  exact congrArg Units.val (MonoidHom.mem_ker.mp hA)

namespace WightmanTheory

variable {FI : Type*} [Fintype FI] [DecidableEq FI]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem sum_spinRep_mul_smul_fieldMap (qft : WightmanTheory FI H) (g₁ g₂ : PoincareCover) (α : FI)
    (f : SchwartzSpace4) (x : qft.commonDomain) :
    ∑ γ : FI, qft.spinRep (g₁ * g₂).2 α γ • (qft.fieldMap γ f x : H) =
      ∑ γ : FI, (∑ β : FI, qft.spinRep g₂.2 α β * qft.spinRep g₁.2 β γ) •
        (qft.fieldMap γ f x : H) := by
  obtain ⟨f', hf⟩ : ∃ f', poincareActTestFn (g₁ * g₂) f' = f :=
    ⟨_, poincareActTestFn_act_inv (g₁ * g₂) f⟩
  obtain ⟨x', hx⟩ : ∃ x' : qft.commonDomain, qft.poincareRep (g₁ * g₂) (x' : H) = x := by
    refine ⟨⟨qft.poincareRep (g₁ * g₂)⁻¹ (x : H), qft.poincareRep_domain _ x⟩, ?_⟩
    change (qft.poincareRep (g₁ * g₂) * qft.poincareRep (g₁ * g₂)⁻¹) (x : H) = x
    rw [← qft.poincareRep_mul, mul_inv_cancel, qft.poincareRep_one]
    rfl
  have hU : ∀ y : H, qft.poincareRep (g₁ * g₂) y = qft.poincareRep g₁ (qft.poincareRep g₂ y) :=
    fun y => by
      rw [qft.poincareRep_mul]
      rfl
  have h₁₂ := qft.covariance (g₁ * g₂) α f' x'
  have h₂ := qft.covariance g₂ α f' x'
  have h₁ := fun β : FI => qft.covariance g₁ β (poincareActTestFn g₂ f')
    ⟨qft.poincareRep g₂ (x' : H), qft.poincareRep_domain g₂ x'⟩
  have e₁₂ : (⟨qft.poincareRep (g₁ * g₂) (x' : H), qft.poincareRep_domain (g₁ * g₂) x'⟩ :
      qft.commonDomain) = x := Subtype.ext hx
  have e₁ : (⟨qft.poincareRep g₁ (qft.poincareRep g₂ (x' : H)), qft.poincareRep_domain g₁
      ⟨qft.poincareRep g₂ (x' : H), qft.poincareRep_domain g₂ x'⟩⟩ : qft.commonDomain) = x :=
    Subtype.ext ((hU _).symm.trans hx)
  rw [e₁₂, hf] at h₁₂
  simp only [← poincareActTestFn_mul, hf, e₁] at h₁
  rw [← h₁₂, hU, h₂, map_sum]
  simp only [map_smul, h₁, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]

theorem eq_of_sum_smul_fieldMap_eq {qft : WightmanTheory FI H}
    (hind : LinearIndependent ℂ qft.fieldMap) {a b : FI → ℂ}
    (h : ∀ (f : SchwartzSpace4) (x : qft.commonDomain),
      ∑ γ : FI, a γ • (qft.fieldMap γ f x : H) = ∑ γ : FI, b γ • (qft.fieldMap γ f x : H)) :
    a = b := by
  have hzero : ∑ γ : FI, (a γ - b γ) • qft.fieldMap γ = 0 := by
    funext f
    refine LinearMap.ext fun x => Subtype.ext ?_
    simpa [sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using h f x
  exact funext fun γ => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hind _ hzero γ)

theorem spinRep_mul_of_linearIndependent {qft : WightmanTheory FI H}
    (hind : LinearIndependent ℂ qft.fieldMap) (A B : SL2C) (α γ : FI) :
    qft.spinRep (A * B) α γ = ∑ β : FI, qft.spinRep B α β * qft.spinRep A β γ :=
  congrFun (eq_of_sum_smul_fieldMap_eq hind (a := qft.spinRep (A * B) α)
    (b := fun γ => ∑ β : FI, qft.spinRep B α β * qft.spinRep A β γ) fun f x =>
      qft.sum_spinRep_mul_smul_fieldMap ((0 : MinkowskiSpace), A) ((0 : MinkowskiSpace), B) α f x) γ

theorem spinRep_one_of_linearIndependent {qft : WightmanTheory FI H}
    (hind : LinearIndependent ℂ qft.fieldMap) (α β : FI) :
    qft.spinRep 1 α β = if α = β then 1 else 0 := by
  refine congrFun (eq_of_sum_smul_fieldMap_eq hind (a := qft.spinRep 1 α)
    (b := fun β => if α = β then 1 else 0) fun f x => ?_) β
  have hx : (⟨qft.poincareRep 1 (x : H), qft.poincareRep_domain 1 x⟩ : qft.commonDomain) = x :=
    Subtype.ext (by
      change qft.poincareRep 1 (x : H) = x
      rw [qft.poincareRep_one]
      rfl)
  have h : (qft.fieldMap α f x : H) =
      ∑ γ : FI, qft.spinRep 1 α γ • (qft.fieldMap γ f x : H) := by
    have h := qft.covariance 1 α f x
    rw [hx, poincareActTestFn_one, qft.poincareRep_one] at h
    exact h
  rw [← h]
  simp

theorem spinRep_eq_one_of_direct_order {qft : WightmanTheory FI H}
    (hind : LinearIndependent ℂ qft.fieldMap)
    (hdirect : ∀ (A B : SL2C) (α γ : FI),
      qft.spinRep (A * B) α γ = ∑ β : FI, qft.spinRep A α β * qft.spinRep B β γ)
    (A : SL2C) (α β : FI) : qft.spinRep A α β = if α = β then 1 else 0 := by
  have h : (Matrix.of (qft.spinRep A) : Matrix FI FI ℂ) = 1 :=
    eq_one_of_map_mul_both_orders (S := fun B => (Matrix.of (qft.spinRep B) : Matrix FI FI ℂ))
      (by
        ext γ δ
        change qft.spinRep 1 γ δ = (1 : Matrix FI FI ℂ) γ δ
        rw [spinRep_one_of_linearIndependent hind, Matrix.one_apply])
      (fun B C => by
        ext γ δ
        change qft.spinRep (B * C) γ δ = ∑ β : FI, qft.spinRep B γ β * qft.spinRep C β δ
        exact hdirect B C γ δ)
      (fun B C => by
        ext γ δ
        change qft.spinRep (B * C) γ δ = ∑ β : FI, qft.spinRep C γ β * qft.spinRep B β δ
        exact spinRep_mul_of_linearIndependent hind B C γ δ) A
  have hentry : qft.spinRep A α β = (1 : Matrix FI FI ℂ) α β := congrFun (congrFun h α) β
  rw [hentry, Matrix.one_apply]

example {qft : WightmanTheory FI H} (hind : LinearIndependent ℂ qft.fieldMap)
    (enh : Physics.QFT.Axioms.TemperedWightmanEnhancement qft) :
    Physics.QFT.Axioms.TemperedWightmanEnhancement qft :=
  { enh with
    spinRep_one := spinRep_one_of_linearIndependent hind
    spinRep_mul := spinRep_mul_of_linearIndependent hind }

end WightmanTheory

assert_pure_kernel eq_one_of_map_mul_both_orders
assert_pure_kernel WightmanTheory.sum_spinRep_mul_smul_fieldMap
assert_pure_kernel WightmanTheory.eq_of_sum_smul_fieldMap_eq
assert_pure_kernel WightmanTheory.spinRep_mul_of_linearIndependent
assert_pure_kernel WightmanTheory.spinRep_one_of_linearIndependent
assert_pure_kernel WightmanTheory.spinRep_eq_one_of_direct_order

end PhysProof
